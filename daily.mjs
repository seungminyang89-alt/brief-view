// Public data refresh and one-recipient Telegram delivery. No third-party packages.
import fs from 'node:fs'
import assert from 'node:assert/strict'
import {isIP} from 'node:net'
import {createHash} from 'node:crypto'
import {setTimeout as wait} from 'node:timers/promises'
import {pathToFileURL} from 'node:url'

// press
const press=(()=>{
'use strict';

// This feed collects dated headlines only. An article is not a confirmed investment.
const sources = Object.freeze([
  {id:'nbim', lp:'NBIM', url:'https://www.nbim.no/en/news-and-insights/the-press/press-releases/'},
  {id:'gic', lp:'GIC', url:'https://www.gic.com.sg/newsroom/'},
  {id:'otp', lp:'OTPP', url:'https://www.otpp.com/en-ca/about-us/news-and-insights/'},
  {id:'adia', lp:'ADIA', url:'https://www.adia.ae/en/publications'},
  {id:'mubadala', lp:'Mubadala', url:'https://www.mubadala.com/en/media'},
  {id:'calstrs', lp:'CalSTRS', url:'https://www.calstrs.com/news-releases'},
  {id:'calpers', lp:'CalPERS', url:'https://www.calpers.ca.gov/newsroom/calpers-news'}
].map(Object.freeze));

const entities = {amp:'&', apos:"'", quot:'"', lt:'<', gt:'>', nbsp:' ', ndash:'–',
  mdash:'—', rsquo:'’', lsquo:'‘', rdquo:'”', ldquo:'“', hellip:'…', middot:'·'};
function decode(value) {
  return value.replace(/&(#x[0-9a-f]+|#\d+|\w+);/gi, (raw, code) => {
    if (code[0] !== '#') return Object.hasOwn(entities,code) ? entities[code] : raw;
    const point = code[1].toLowerCase() === 'x' ? parseInt(code.slice(2),16) : Number(code.slice(1));
    return point > 0 && point <= 0x10ffff ? String.fromCodePoint(point) : '';
  });
}
function plain(text = '') {
  return decode(text.replace(/<[^>]*>/g,' ')).replace(/[\x00-\x1f\s]+/gu,' ').trim();
}

function articleUrl(source, href) {
  try {
    const base = new URL(source.url);
    const raw = decode(href);
    if (/[\\\x00-\x1f]/.test(raw) || /(?:^|\/)(?:\.|%2e){1,2}(?:\/|$)/i.test(raw)) return null;
    const link = new URL(raw, base);
    if (link.protocol !== 'https:' || link.origin !== base.origin ||
        link.username || link.password) return null;
    if(source.id==='calstrs')return /^\/[a-z0-9-]+\/?$/i.test(link.pathname)&&link.pathname!=='/news-releases'?link.origin+link.pathname.replace(/\/$/,''):null;
    const prefix = {adia:'/en/publications/news/',mubadala:'/en/news/',calpers:'/newsroom/calpers-news/'}[source.id];
    if (prefix) {
      if (!link.pathname.startsWith(prefix)) return null;
      const suffix=link.pathname.slice(prefix.length).replace(/\/$/,'');
      const pieces=suffix.split('/');
      if (source.id==='calpers' ? pieces.length!==2 || !/^20\d{2}$/.test(pieces[0]) : pieces.length!==1) return null;
      const slug=decodeURIComponent(pieces.pop());
      if (!/^[a-z0-9][a-z0-9_$.-]{0,399}$/i.test(slug)) return null;
      return link.origin + prefix + [...pieces,encodeURIComponent(slug)].join('/');
    }
    if (!link.pathname.startsWith(base.pathname)) return null;
    const path = link.pathname.slice(base.pathname.length);
    const valid = source.id === 'gic'
      ? /^(all|reports|news|articles|speeches)\/[^/]+\/?$/
      : /^\d{4}\/[^/]+\/?$/;
    if (!valid.test(path) || /[\\/\x00-\x1f]/.test(decodeURIComponent(path.split('/')[1]))) return null;
    return link.origin + link.pathname.replace(/\/?$/, '/');
  } catch { return null; }
}

const months = ['january','february','march','april','may','june','july','august','september','october','november','december'];
const koreaDay = (ms = Date.now()) => new Date(ms + 9 * 3600000).toISOString().slice(0,10);
function validReleaseDate(date, today) {
  if (typeof date !== 'string' || !/^\d{4}-\d{2}-\d{2}$/.test(date) ||
      date < '2026-01-01' || date > today) return false;
  const time = Date.parse(date);
  return Number.isFinite(time) && new Date(time).toISOString().startsWith(date);
}
function dateOf(raw) {
  const s = plain(raw);
  const dmy = /^(\d{1,2})\s+([a-z]+)[.,]?\s+(\d{4})\b/i.exec(s);
  const mdy = /^([a-z]+)\s+(\d{1,2}),\s+(\d{4})\b/i.exec(s);
  if (!dmy && !mdy) return null;
  const [,day,month,year] = dmy || [null,mdy[2],mdy[1],mdy[3]];
  const token = month.toLowerCase().replace(/^sept$/, 'sep');
  const monthNum = months.findIndex(m => m === token || m.slice(0,3) === token) + 1;
  if (!monthNum || Number(year) < 2026) return null;
  const iso = year + '-' + String(monthNum).padStart(2,'0') + '-' + day.padStart(2,'0');
  const ms = Date.parse(iso);
  return Number.isFinite(ms) && new Date(ms).toISOString().startsWith(iso) ? iso : null;
}
const byDate = (a,b) => b.date.localeCompare(a.date);

// The CalPERS newsroom also publishes benefits, elections and personnel notices.
function investmentHeadline(title) {
  return /\b(?:invest(?:s|ed|ing|ment|ments)?|portfolio|asset allocation|private (?:equity|credit|debt|markets|assets)|fixed income|real estate|infrastructure|commits?|commitments?|capital deployment|acquires?|acquisition|divestment|shareholder)\b/i.test(title) &&
    !/\b(?:promotes?|hires?|appoints?|names new|elections?|health premiums?|benefits?|retirees?|working after retirement)\b/i.test(title);
}

function parse(id,html,today = koreaDay()) {
  const source = sources.find(s => s.id === id);
  if (!source) throw new Error('Unknown news source');
  const clean = html.replace(/<!--[\s\S]*?-->|<(script|style)\b[^>]*>[\s\S]*?<\/\1\s*>/gi,' ');
  const items = new Map();
  if (id === 'calstrs') {
    for(const [,body] of clean.matchAll(/<article\b[^>]*>([\s\S]*?)<\/article>/gi)){
      const path=body.match(/<a\s+href="(\/[a-z0-9-]+)\/?"/i)?.[1];
      const title=plain(body.match(/<h3\b[^>]*>([\s\S]*?)<\/h3>/i)?.[1]);
      const teaser=plain(body.match(/<p class="teaser">([\s\S]*?)<\/p>/i)?.[1]);
      const stamp=/^WEST SACRAMENTO,\s+Calif\.\s*\(([A-Za-z]+ \d{1,2}, 20\d\d)\)/i.exec(teaser);
      const url=path&&articleUrl(source,path),date=stamp&&dateOf(stamp[1]);
      if (url && title && validReleaseDate(date,today) && !items.has(url)) items.set(url,{lp:source.lp,url,date,title});
    }
    return [...items.values()].sort(byDate);
  }
  const anchors = /<a\s+([^>]*?)>([\s\S]*?)<\/a\s*>/gi;
  for (const match of clean.matchAll(anchors)) {
    const [,attrs,body] = match;
    const href = /(?:^|\s)href\s*=\s*(["'])(.*?)\1/i.exec(attrs)?.[2];
    if (!href) continue;
    const url = articleUrl(source,href);
    if (!url || items.has(url)) continue;
    let title,date;
    if (id === 'adia') {
      const prev=clean.slice(Math.max(0,match.index-1800),match.index);
      const block=prev.slice(prev.lastIndexOf('<li'));
      if (!/\bnews__item\b/.test(block) || /<\/li>/i.test(block)) continue;
      title=plain(/<h3\b[^>]*\bnews__title\b[^>]*>([\s\S]*?)<\/h3>/i.exec(block)?.[1]);
      date=dateOf(/<time\b[^>]*>([^<]+)<\/time>/i.exec(block)?.[1]);
    } else if (id === 'mubadala') {
      if (!/<p\b[^>]*\bvar-9\b/i.test(body)) continue;
      const prev=clean.slice(Math.max(0,match.index-1400),match.index);
      // Featured article and list entries each carry a different date element.
      const local=prev.split(/<a\s|<\/a>/i).pop();
      const when=/(?:<div\b[^>]*\bmedia-list__date\b[^>]*>|<p\b[^>]*class=["']date["'][^>]*>)([^<]+)/i.exec(local);
      title=plain(body);
      date=dateOf(when?.[1]);
    } else if (id === 'calpers') {
      title=plain(body);
      if (!investmentHeadline(title)) continue;
      const next=clean.slice(match.index+match[0].length,match.index+match[0].length+120);
      date=dateOf(/^\s*<br\s*\/?>\s*([^<]+)<\/li>/i.exec(next)?.[1]);
      if (!date || !url.includes('/calpers-news/'+date.slice(0,4)+'/')) continue;
    } else if (id === 'nbim') {
      const span = /<span\b[^>]*\bclass=["']date["'][^>]*>([\s\S]*?)<\/span>/i.exec(body);
      if (!span) continue;
      title = plain(body.slice(0,span.index));
      date = dateOf(span[1]);
    } else if (id === 'gic') {
      // Limit the search to the immediately adjacent date paragraph.
      const next = clean.slice(match.index + match[0].length, match.index + match[0].length + 512);
      title = plain(body);
      date = dateOf(/^\s*<\/p>\s*<p\b[^>]*>([^<]+)/i.exec(next)?.[1]);
    } else {
      title = plain(/<p\b[^>]*\bop-news-card__title\b[^>]*>([\s\S]*?)<\/p>/i.exec(body)?.[1]);
      date = dateOf(/<time\b[^>]*>([\s\S]*?)<\/time>/i.exec(body)?.[1]);
    }
    if (title && validReleaseDate(date,today)) items.set(url,{lp:source.lp,url,date,title});
  }
  return Array.from(items.values()).sort(byDate);
}

async function readList(source) {
  const response = await fetch(source.url, {
    redirect:'error', signal:AbortSignal.timeout(20000), headers:{Accept:'text/html'}
  });
  if (!response.ok || !response.body) throw new Error('News list unavailable');
  const parts = [];
  let size = 0;
  for await (const part of response.body) {
    size += part.byteLength;
    if (size > 5 * 1024 * 1024) throw new Error('News list too large');
    parts.push(part);
  }
  return Buffer.concat(parts).toString('utf8');
}

async function update(previous = {}, read = readList, today = koreaDay()) {
  const history = new Map();
  for (const item of previous.items || []) {
    const source = sources.find(s => s.lp === item.lp);
    const url = source && articleUrl(source,item.url);
    if (url && item.date >= '2026-01-01') history.set(url,{...item,url});
  }
  const checks = await Promise.all(sources.map(async source => {
    const lp = source.lp;
    const prior = previous.checks?.find(c => c.lp === lp);
    let rows = [];
    try {
      rows = parse(source.id,await read(source),today);
    } catch {
      // Preserve prior rows for network errors and changed page layouts.
    }
    const checked = new Date().toISOString();
    const ok = rows.length > 0;
    let newCount = 0;
    for (const item of rows) {
      const old=history.get(item.url);
      if (!old) newCount++;
      // Avoid labeling archived articles from pre-firstSeen snapshots as new.
      history.set(item.url,old ? {...old,...item} : {...item,firstSeen:checked});
    }
    return {lp,ok,checked,lastSuccess:ok ? checked : (prior?.lastSuccess || null),
      count:rows.length,newCount};
  }));
  return {items:Array.from(history.values()).sort(byDate),checks};
}



return {sources,update}
})()


// funds
const funds=(()=>{
// Official European Investment Fund newsroom. Only a direct attribution in the
// original release can produce an amount. The RSS headlines select candidates.
const rss='https://www.eif.org/press/release/index.rss';
const allowed=/^https:\/\/www\.eif\.org\/press\/all\/[a-z0-9][a-z0-9-]*$/i;
const text=s=>s.replace(/<[^>]*>/g,' ').replace(/&(?:nbsp|#160);/gi,' ')
  .replace(/&(?:euro|#8364);/gi,'€').replace(/&amp;/gi,'&').replace(/\s+/g,' ').trim();
function day(s){
  const n=Date.parse(s.replace('Sept ','Sep ')+(/20\d\d$/.test(s)?' 00:00:00 GMT':''));
  return Number.isFinite(n)?new Date(n).toISOString().slice(0,10):'';
}
function parseEIF(html){
  const url=html.match(/<link\b[^>]*rel="canonical"[^>]*href="([^"]+)"/i)?.[1];
  const date=day(html.match(/class="eif-inner-date"[^>]*>(\d{1,2} [a-z]+ 20\d\d)</i)?.[1]||'');
  const main=html.match(/<main\b[^>]*>([\s\S]*?)<\/main>/i)?.[1];
  if(!url||!allowed.test(url)||!date||!main)return [];
  // Omit caps, guarantees, multi-party totals and indirect or uncertain phrasing.
  const hit=/^(?:The )?(?:European Investment Fund(?: \(EIF\))?|EIF) (?:(?:has )?committed|commits|has made a commitment of) (?:€|EUR\s*)(\d{1,4}(?:\.\d{1,3})?)\s*(?:million|m) (?:to|in) ([A-ZÀ-Ž][\wÀ-ž &’'\-]{1,95}?\bFund(?: [IVX]+| \d{1,2})?(?: SCSp| LP)?)(?=\.(?:\s|$)| as part of (?:its|the fund[’']s|the) (?:first|final|initial) clos)/i;
  const rows=[];
  for(const [,p] of main.matchAll(/<p\b[^>]*>([\s\S]*?)<\/p>/gi)){
    const m=text(p).match(hit);
    if(!m||+m[1]<=0||/\b(?:and|or|via|several|multiple|funds|two|three|guarantee)\b/i.test(m[2]))continue;
    const name=m[2];
    const asset=/\b(?:private credit|private debt|direct lending)\b/i.test(name)?'사모대출'
      :/\b(?:venture|ventures|venture capital)\b/i.test(name)?'성장·벤처'
      :/\bprivate equity\b/i.test(name)?'사모주식'
      :/\binfrastructure\b/i.test(name)?'인프라'
      :/\breal estate\b/i.test(name)?'부동산':'기타';
    rows.push({date,lp:'EIF',kind:'펀드 약정',asset,name,region:'미분류',amount:+m[1],
      currency:'EUR',stage:'약정',note:'EIF 공식 발표에서 자동 추출한 출자 약정입니다. 세부 조건은 원문에서 확인하세요.',
      url,basis:'발표일',auto:true});
  }
  return rows.length===1?rows:[];
}
async function read(url){
  if(url!==rss&&!allowed.test(url))throw Error('Invalid source');
  const res=await fetch(url,{redirect:'error',signal:AbortSignal.timeout(15000)});
  if(!res.ok)throw Error('EIF unavailable');
  return res.text();
}
async function collectFunds(){
  let ok=false;
  const rows=[];
  try{
    const xml=await read(rss);
    const entries=new Map();
    for(const [,item] of xml.matchAll(/<item>([\s\S]*?)<\/item>/gi)){
      const url=item.match(/<link>([^<]+)<\/link>/i)?.[1];
      const date=day(item.match(/<pubDate>([^<]+)<\/pubDate>/i)?.[1]||'');
      const title=text(item.match(/<title>([^<]+)<\/title>/i)?.[1]||'');
      if(url&&allowed.test(url)&&date&&title)entries.set(url,{url,title,date});
    }
    ok=entries.size>0;
    const hits=[...entries.values()].filter(({title})=>/\bEIF\b/i.test(title)
      &&/(?:commits?|commitment|supports?|backs?|invests?|investment|anchors?)\b/i.test(title)
      &&/(?:€|EUR|fund\b)/i.test(title)&&!/(guarantee|mobilise|securitisation)/i.test(title)).slice(0,4);
    for(const {url,date} of hits){
      try{
        const page=await read(url);
        if(!page.includes('eif-inner-date')||!page.includes('<main'))ok=false;
        const [row]=parseEIF(page);
        if(row&&row.date===date&&row.url===url)rows.push(row);
      }catch{ok=false}
    }
  }catch{ok=false}
  return {rows,lp:'EIF',ok,checked:new Date().toISOString(),count:rows.length};
}

return {collectFunds}
})()


// lists
const lists=(()=>{
// Public newsrooms, including CPP Investments' issuer feed. Only article publication
// dates count. Sitemap modification dates are just hints for selecting pages to read.
const DAY=86400000
const sources=Object.freeze([
  ['CPP Investments','https://www.newswire.ca/news/canada-pension-plan-investment-board/','wire',/^\/news-releases\/[a-z\d-]+-\d{7,12}\.html$/i],
  ['Temasek','https://www.temasek.com.sg/en.sitemap.xml','temasek',/^\/en\/news-and-resources\/news-room\/news\/20\d{2}\/[\w-]+\/?$/i],
  ['QIA','https://www.qia.qa/en/Newsroom/Pages/default.aspx','qia',/^\/en\/Newsroom\/Pages\/(?!default\.aspx)[\p{L}\d_$.’()',%-]+\.aspx$/iu],
  ['PIF','https://www.pif.gov.sa/en/news-and-insights/press-releases/','pif',/^\/en\/news-and-insights\/press-releases\/20\d{2}\/[\w-]+\/?$/i],
  ['NYSCRF','https://www.osc.ny.gov/press/releases','ny',/^\/press\/releases\/20\d{2}\/\d\d\/[a-z\d-]+\/?$/i],
  ['PSP Investments','https://www.investpsp.com/en/news/','psp',/^\/en\/news\/[\w-]+\/?$/i],
  ['La Caisse','https://www.lacaisse.com/en/news','caisse',/^\/en\/news\/pressreleases\/[\w-]+\/?$/i],
  ['NZ Super Fund','https://nzsuperfund.nz/news-and-media/','nz',/^\/news-and-media\/[\w-]+\/?$/i],
  ['IFSWF','https://www.ifswf.org/news','ifs',/^\/(?:[\w-]+\/){0,3}[\w-]+\/?$/i],
  ['TAI','https://www.thinkingaheadinstitute.org/news/','tai',/^\/news\/article\/[\w-]+\/?$/i],
].map(([lp,url,id,path])=>Object.freeze({lp,url,id,path})))

const named={amp:'&',quot:'"',apos:"'",nbsp:' ',rsquo:'’',lsquo:'‘',ndash:'–',mdash:'—',euro:'€',pound:'£',middot:'·',rdquo:'”',ldquo:'“',hellip:'…'}
function clean(s=''){
  return s.replace(/<[^>]*>/g,' ').replace(/&(#x[0-9a-f]+|#\d+|[a-z]+);/ig,(all,key)=>{
    if(key[0]!=='#')return Object.hasOwn(named,key)?named[key]:all
    const n=Number(key.slice(1).replace(/^x/i,'0x'))
    return Number.isInteger(n)&&n>0&&n<=0x10ffff?String.fromCodePoint(n):' '
  }).replace(/[\s\p{C}]+/gu,' ').trim()
}
const strip=html=>html.replace(/<!--[\s\S]*?-->|<(script|style|noscript)\b[^>]*>[\s\S]*?<\/\1\s*>/gi,' ')
const months='january february march april may june july august september october november december'.split(' ')
function isoDay(s){
  return /^\d{4}-\d\d-\d\d$/.test(s)&&Number.isFinite(Date.parse(s))&&new Date(s).toISOString().startsWith(s)
}
function dateOf(raw){
  const s=clean(raw)
  if(/^\d{4}-\d\d-\d\d(?:T[\d:.+-]+Z?)?$/.test(s))return s.slice(0,10)
  const numeric=/^(\d\d?)\/(\d\d?)\/(20\d\d)$/.exec(s)
  const match=/^(\d\d?)\s+([a-z]+)\.?,?\s+(20\d\d)$/i.exec(s)
  const alt=/^([a-z]+)\.?\s+(\d\d?),?\s+(20\d\d)(?:,\s+\d\d?:\d\d\s+[A-Z]{2,4})?$/i.exec(s)
  if(!numeric&&!match&&!alt)return ''
  const [,d,m,y]=numeric||match||[null,alt[2],alt[1],alt[3]]
  const token=m.toLowerCase().replace(/^sept$/,'sep')
  const month=numeric?+m:1+months.findIndex(x=>x===token||x.slice(0,3)===token)
  return y+'-'+String(month).padStart(2,'0')+'-'+d.padStart(2,'0')
}
function canonical(source,path){
  try{
    if(!path||path.length>660||/[\s\\#@\p{C}]|(?:^|\/)\.{1,2}\/|%(?:00|23|25|2e|2f|5c)/iu.test(path))return
    const u=new URL(path,source.url)
    if(u.origin!==new URL(source.url).origin||u.username||u.password||!source.path.test(decodeURIComponent(u.pathname)))return
    if(u.search&&!(source.id==='ifs'&&u.search==='?context=public-news'))return
    return u.origin+u.pathname
  }catch{return}
}
function* anchors(src,html){
  for(const [,attrs,body] of html.matchAll(/<a\s+([^>]+)>([\s\S]*?)<\/a\s*>/gi)){
    const href=/(?:^|\s)href\s*=\s*("[^"]+"|'[^']+'|[^\s"'<>]+)/i.exec(attrs)?.[1]
    const url=canonical(src,href?.replace(/^["']|["']$/g,''))
    if(url)yield {attrs,body,url}
  }
}
function make(src,url,headline,rawDate,today){
  const title=clean(headline),date=dateOf(rawDate)
  if(!url||!isoDay(date)||date>today||title.length<8||title.length>320||
     /<|>|https?:|www\.|[\w.+-]+@[\w.-]+\.|[\da-f]{48,}|&\w+;|[□]|^[-=+@]/i.test(title))return
  return {lp:src.lp,title,date,url}
}
function cards(src,html,today){
  const items=[]
  if(src.id==='tai'){
    for(const card of html.split(/<div\s+class=["']card__title["'][^>]*>/i).slice(1)){
      const body=card.split(/<div\s+class=["']card__excerpt["']/i)[0].slice(0,2500)
      const anchor=anchors(src,body).next().value
      if(!anchor)continue
      const meta=body.match(/<div\s+class=["']card__meta["'][^>]*>([\s\S]*?)<\/div>/i)?.[1]||''
      const dates=[...meta.matchAll(/<li\b[^>]*>([\s\S]*?)<\/li>/gi)].map(m=>dateOf(m[1])).filter(Boolean)
      if(dates.length===1)items.push(make(src,anchor.url,anchor.body,dates[0],today))
    }
    return items.filter(Boolean)
  }
  for(const {attrs,body,url} of anchors(src,html)){
    let title,raw
    if(src.id==='wire'&&/\bnewsreleaseconsolidatelink\b/.test(attrs)){
      const match=/<h[23]\b[^>]*>\s*<(?:small|time)\b[^>]*>([^<]+)<\/(?:small|time)>([\s\S]*?)<\/h[23]>/i.exec(body)
      if(!match)continue
      raw=match[1];title=match[2]
    }else if(src.id==='psp'){
      title=/<h3\b[^>]*tsmcc-subtitle[^>]*>([\s\S]*?)<\/h3>/i.exec(body)?.[1]
      raw=/<div\b[^>]*tsmcc-text[^>]*>\s*<p>([^<]+)<\/p>/i.exec(body)?.[1]
    }else if(src.id==='caisse'){
      title=/<h3\b[^>]*t__title[^>]*>([\s\S]*?)<\/h3>/i.exec(body)?.[1]
      raw=/<time\b[^>]*datetime=["']([^"']+)["']/i.exec(body)?.[1]
    }else if(src.id==='nz'){
      title=/<h3\b[^>]*blogResultItem__content__body__title[^>]*>([\s\S]*?)<\/h3>/i.exec(body)?.[1]
      raw=/<span\b[^>]*blogResultItem__content__date__text[^>]*>([^<]+)<\/span>/i.exec(body)?.[1]
    }else if(src.id==='ifs'&&/\bnews-article-card\b/.test(attrs)){
      title=/<p\b[^>]*news-article-title[^>]*>([\s\S]*?)<\/p>/i.exec(body)?.[1]
      raw=clean(/<p\b[^>]*news-article-meta[^>]*>([\s\S]*?)<\/p>/i.exec(body)?.[1]).split('·').at(-1)
    }
    const item=make(src,url,title,raw,today)
    if(item)items.push(item)
  }
  return items
}

// This public JSON index is the one used by Temasek's own newsroom.
const temasekArchive='https://www.temasek.com.sg/bin/public/temasek-commons/articles/list.json?'+new URLSearchParams({
  resource:'/content/temasek-corporate/en/news-and-resources/news-room/jcr:content/article-filter-list',
  pagePath:'/content/temasek-corporate/en/news-and-resources/news-room',
  style:'/etc/designs/temasek-corporate/jcr:content/news-overview-page/article-filter-list',
  start:'0','filter[]':'',selectedYear:'',selectedMonth:''
})
async function request(url){
  const json=url===temasekArchive
  let r
  for(let attempt=0;attempt<2;attempt++){
    try{
      r=await fetch(url,{redirect:'error',signal:AbortSignal.timeout(14000),headers:{Accept:json?'application/json':'text/html,application/xml,text/xml'}})
      if(![408,500,502,503,504].includes(r.status)||attempt)break
      await r.body?.cancel()
    }catch(e){
      if(attempt||!(e.name==='TimeoutError'||/^(?:ECONNRESET|ETIMEDOUT|EAI_AGAIN|UND_ERR_CONNECT_TIMEOUT|UND_ERR_SOCKET)$/.test(e.cause?.code||'')))throw e
    }
    await new Promise(resolve=>setTimeout(resolve,1000))
  }
  const acceptable=json?/json/i:/(?:html|xml)/i
  if(r.status!==200||!r.body||!acceptable.test(r.headers.get('content-type')||''))throw Error('No article list')
  const chunks=[];let bytes=0
  for await(const chunk of r.body){
    bytes+=chunk.byteLength
    if(bytes>5*1024*1024)throw Error('Response too large')
    chunks.push(chunk)
  }
  return Buffer.concat(chunks).toString('utf8')
}
const since=today=>new Date(Date.parse(today)-29*DAY).toISOString().slice(0,10)
function detail(src,url,html,today){
  const h1=[...html.matchAll(/<h1\b[^>]*>([\s\S]{1,1200}?)<\/h1>/gi)].find(x=>clean(x[1]).length>=8&&!/^(?:Newsroom|Press Releases?|News & Insights|News Releases?|News and Media|News & Media)$/i.test(clean(x[1])))
  if(!h1)return
  const title=clean(h1[1])
  const after=html.slice(h1.index+h1[0].length,h1.index+h1[0].length+1800)
  const meta=/<meta\b[^>]*(?:property|name)=["'](?:article:published_time|datePublished)["'][^>]*content=["']([^"']+)["']/i.exec(html)?.[1]
  const stamp=/<time\b[^>]*datetime=["']([^"']+)["']/i.exec(after)?.[1]
  const displayed=/^(\d\d?\/\d\d?\/20\d\d|[a-z]{3,9}\s+\d\d?,?\s+20\d\d|\d\d?\s+[a-z]{3,9}\s+20\d\d)\b/i.exec(clean(after))?.[1]
  const item=make(src,url,title,stamp||displayed||meta,today)
  if(!item||src.id!=='qia'&&!new URL(url).pathname.includes('/'+item.date.slice(0,4)+'/'))return
  if(src.id==='ny'&&(!url.includes('/'+item.date.slice(0,7).replace('-','/')+'/')||!/(?:retirement fund|pension fund|pension assets)/i.test(title)))return
  return item
}
async function pages(src,html,today,read){
  const links=new Set()
  if(src.id==='temasek'){
    const candidates=[]
    for(const [,body] of html.matchAll(/<url\b[^>]*>([\s\S]*?)<\/url>/gi)){
      const url=canonical(src,clean(/<loc>([^<]+)<\/loc>/i.exec(body)?.[1]))
      const modified=dateOf(/<lastmod>([^<]+)<\/lastmod>/i.exec(body)?.[1])
      if(url&&isoDay(modified))candidates.push({url,modified})
    }
    for(const x of candidates.sort((a,b)=>b.modified.localeCompare(a.modified))){
      if(x.modified>=since(today)||!links.size)links.add(x.url)
    }
  }else{
    for(const a of anchors(src,html)){
      if(src.id==='ny'&&!/(?:retirement.fund|pension.fund|pension.assets)/i.test(a.url+' '+clean(a.body)))continue
      links.add(a.url)
    }
  }
  const pick=[...links].slice(0,5)
  const items=await Promise.all(pick.map(async url=>{
    try{return detail(src,url,strip(await read(url)),today)}catch{return null}
  }))
  return items.filter(Boolean)
}
async function extra(today,read=request){
  if(!isoDay(today))throw Error('Invalid KST date')
  const results=await Promise.all(sources.map(async src=>{
    let all=[]
    try{
      const input=strip(await read(src.url))
      all=['temasek','qia','pif','ny'].includes(src.id)?await pages(src,input,today,read):cards(src,input,today)
    }catch{/* Unavailable or changed source. Do not redate earlier records. */}
    if(src.id==='temasek'&&!all.length){
      try{
        const {articles}=JSON.parse(await read(temasekArchive))
        for(const row of articles){
          if(row?.categoryId!=='news'||typeof row.link!=='string'||typeof row.title!=='string'||typeof row.date!=='string')continue
          const entry=make(src,canonical(src,row.link),row.title,row.date,today)
          if(entry&&entry.url.includes('/news/'+entry.date.slice(0,4)+'/'))all.push(entry)
        }
      }catch{/* Both primary and secondary lists are unavailable. */}
    }
    const items=[...new Map(all.filter(x=>x.date>=since(today)).map(x=>[x.url,x])).values()]
    return {items,check:{lp:src.lp,ok:all.length>0,count:items.length}}
  }))
  const items=results.flatMap(x=>x.items).sort((a,b)=>b.date.localeCompare(a.date)||a.url.localeCompare(b.url))
  return {items,checks:results.map(x=>x.check)}
}

return {sources,extra}
})()


// larger
const larger=(()=>{
// Dated cards on investment managers' own newsrooms. Railpen renders its
// latest cards on its home page, not the JS-dependent archive page.
const sources = Object.freeze([
  {lp:'APG',url:'https://assetmanagement.apg.nl/news-insights/',meta:['네덜란드','연기금 운용사','APG 자산운용']},
  {lp:'ISIF',url:'https://www.isif.ie/news',meta:['아일랜드','국부펀드','아일랜드 전략투자펀드']},
  {lp:'Railpen',url:'https://www.railpen.com/',meta:['영국','연기금 운용사','영국 철도연금 운용사']},
  {lp:'Aware Super',url:'https://aware.com.au/member/about-us/newsroom',meta:['호주','연기금','어웨어 슈퍼']}
].map(Object.freeze))
const months='january february march april may june july august september october november december'.split(' ')
const clean=(s='')=>s.replace(/<[^>]+>/g,' ').replace(/&(?:amp|#38);/ig,'&').replace(/&#x20ac;/ig,'€').replace(/&#xa3;/ig,'£')
 .replace(/&(?:rsquo|#x2019|#8217|#39);/ig,'’').replace(/&(?:nbsp|#xa0|#160);/ig,' ').replace(/\s+/g,' ').trim()
function stamp(raw){
  const m=clean(raw).match(/^(\d{1,2}) ([a-z]{3,9}) (20\d\d)$/i)
  if(!m)return ''
  const month=months.findIndex(t=>t===m[2].toLowerCase()||t.slice(0,3)===m[2].toLowerCase())+1
  const iso=m[3]+'-'+String(month).padStart(2,'0')+'-'+m[1].padStart(2,'0')
  return Number.isFinite(Date.parse(iso))&&new Date(iso).toISOString().slice(0,10)===iso?iso:''
}
const amount=s=>s.replace(/ (million|billion)|m$/i,a=>a.trim().toLowerCase()==='billion'?'bn':'mn')
function summarize(lp,en,excerpt){
  const result=(ko,kind='news')=>({ko,en,kind})
  let m
  if(lp==='APG'){
    m=en.match(/^APG invests ([$€£][\d,.]+ (?:million|billion)) with ([A-Z][a-zA-Z &-]{1,45}) in (US student housing|European infrastructure|US real estate)$/)
    if(m)return result('APG, '+m[2]+'와 '+({'US student housing':'미국 학생주택','European infrastructure':'유럽 인프라','US real estate':'미국 부동산'})[m[3]]+'에 '+amount(m[1])+' 투자')
    m=en.match(/^APG and ([A-Z][a-zA-Z &-]{1,45}) expand Dutch residential portfolio with ([$€£][\d,.]+ (?:million|billion)) investment$/)
    if(m)return result('APG·'+m[1]+', 총 '+amount(m[2])+' 투자로 네덜란드 주거용 부동산 포트폴리오 확대','coinvest')
    m=en.match(/^APG commits ([$€£][\d,.]+ (?:million|billion)) to ([A-Z][a-zA-Z &-]{1,45})[’']s North American data center strategy$/)
    if(m)return result('APG, '+m[2]+'의 북미 데이터센터 투자 전략에 '+amount(m[1])+' 출자 약정')
    m=en.match(/^APG acquires ([$€£][\d,.]+ (?:million|billion)) Dutch mortgage portfolio on behalf of ABP$/)
    if(m)return result('APG, ABP를 대신해 네덜란드 주택담보대출 포트폴리오 '+amount(m[1])+' 인수')
  }
  if(lp==='ISIF'){
    m=en.match(/^ISIF commits (up to )?(€[\d,.]+m) into two energy transition vehicles managed by ([A-Z][a-zA-Z &-]{1,45})$/)
    if(m)return result('ISIF, '+m[3].replace(' and ','·')+'의 에너지 전환 투자기구 2곳에 '+(m[1]?'최대 ':'')+amount(m[2])+' 출자 약정')
    m=en.match(/^ISIF announces (€[\d,.]+m) commitment to (€[\d,.]+m) housing joint venture(?: to support .+)?$/)
    if(m)return result('ISIF, '+amount(m[2])+' 규모 주택 합작법인에 '+amount(m[1])+' 출자 약정','coinvest')
  }
  if(lp==='Railpen'){
    m=en.match(/^Railpen invests in (?:quantum computing leader )?([A-Z][a-zA-Z0-9 -]{1,42}) as part of ([$€£][\d,.]+ (?:million|billion)) Series ([A-F]) round$/)
    if(m)return result('Railpen, '+m[1]+'의 총 '+amount(m[2])+' 규모 시리즈 '+m[3]+' 투자 라운드 참여')
  }
  if(lp==='Aware Super'&&en==='Super savings help fuel Brisbane Olympic boost'&&/superannuation sector is playing an increasingly important role in financing/.test(excerpt)){
    return result('호주 연기금, 브리즈번 올림픽을 앞두고 도시 개발 자금 조달에서 역할 확대','market')
  }
  return {}
}
function parse(src,html,today){
  const found=new Map()
  const add=(href,raw,title,path,excerpt='')=>{
    const date=stamp(raw),en=clean(title)
    if(!date||date>today||!href||en.length<8||en.length>300||/[<>@\p{C}]|&(?:#\w+|\w+);|https?:|www\.|□/iu.test(en))return
    const origin=new URL(src.url).origin
    const route=href.startsWith(origin+'/')?href.slice(origin.length):href
    if(!path.test(route))return
    const url=origin+route
    found.set(url,{lp:src.lp,url,date,title:en,...summarize(src.lp,en,excerpt)})
  }
  const page=html.replace(/<!--[\s\S]*?-->|<(script|style|noscript)\b[^>]*>[\s\S]*?<\/\1\s*>/gi,' ')
  if(src.lp==='APG'||src.lp==='ISIF'){
    for(const [,attrs,card] of page.matchAll(/<a\b([^>]+)>([\s\S]*?)<\/a\s*>/gi)){
      const url=attrs.match(/\bhref="([^"]+)"/i)?.[1]
      if(src.lp==='APG'){
        const raw=card.match(/class="latest-publication-card__date">\s*<span>([^<]+)<\/span>/i)?.[1]
        const title=card.match(/<h3\b[^>]*class="latest-publication-card__title\b[^>]*>([\s\S]*?)<\/h3>/i)?.[1]
        add(url,raw,title,/^\/publications\/[a-z0-9-]+\/?$/)
      }else{
        const m=card.match(/<time\b[^>]*datetime="([^"]+)"[^>]*>([^<]+)<\/time>/i)
        if(!m||stamp(m[2])!==m[1])continue
        add(url,m[2],card.match(/<p class="block__name">([\s\S]*?)<\/p>/i)?.[1],/^\/news\/[a-z0-9-]+\/?$/)
      }
    }
  }else if(src.lp==='Railpen'){
    for(const card of page.split(/<p class="card__date\b[^>]*>/i).slice(1)){
      const raw=card.split('<')[0],date=stamp(raw)
      const url=card.match(/<a\b[^>]* href="([^"]+)"/i)?.[1]
      const title=card.match(/<h3 class="card__title\b[^>]*>([\s\S]*?)<\/h3>/i)?.[1]
      const byline=card.match(/<\/h3>\s*<div\b[^>]*>\s*<p>\s*(\d\d? [a-z]+ 20\d\d)\b/i)?.[1]
      if(byline&&stamp(byline)!==date)continue
      if(date&&url?.includes('/'+date.slice(0,4)+'/'))add(url,raw,title,/^\/news-media\/20\d\d\/[a-z0-9-]+\/?$/)
    }
  }else{
    for(const card of page.split(/<div class="contenttile">/i).slice(1)){
      const title=card.match(/<h3 class="contenttile-textimage__content-title">([\s\S]*?)<\/h3>/i)?.[1]
      const raw=card.match(/<p>([^<]+)<\/p>/i)?.[1]
      const url=card.match(/<a\b[^>]* href="([^"]+)"/i)?.[1]
      const date=stamp(raw)
      if(date&&url?.includes('/'+months[+date.slice(5,7)-1]+'-'+date.slice(0,4)+'/'))add(url,raw,title,/^\/member\/about-us\/newsroom\/[a-z]+-20\d\d\/[a-z0-9-]+\/?$/,clean(card))
    }
  }
  return [...found.values()]
}
async function request(url){
  const res=await fetch(url,{signal:AbortSignal.timeout(12500),redirect:'error',headers:{Accept:'text/html'}})
  if(!res.ok||!res.headers.get('content-type')?.includes('text/html'))throw Error('Newsroom unavailable')
  const chunks=[]
  let size=0
  for await(const b of res.body){
    if((size+=b.byteLength)>3000000)throw Error('Response too large')
    chunks.push(b)
  }
  return Buffer.concat(chunks).toString('utf8')
}
async function collect(today,read=request){
  const cutoff=new Date(Date.parse(today)-34*86400000).toISOString().slice(0,10)
  const result=await Promise.all(sources.map(async src=>{
    let rows=[]
    try{rows=parse(src,await read(src.url),today)}catch{}
    const items=rows.filter(x=>x.date>=cutoff&&(
      x.ko||/\b(?:invests?|investments?|commits?|commitments?|partners? with|joint venture|portfolio|acquires?|acquisition|stake|infrastructure|asset allocation|pension funds?|real estate|private (?:credit|equity|markets)|funding|returns?|divests?|sells?)\b/i.test(x.title)
    )&&!/\b(?:appoints?|appointed|interview|award|careers?|retirement|payments?|scam|savings advice)\b/i.test(x.title))
    return {items,check:{lp:src.lp,ok:rows.length>0,count:items.length}}
  }))
  return {checks:result.map(x=>x.check),items:result.flatMap(x=>x.items).sort((a,b)=>b.date.localeCompare(a.date))}
}

return {sources,collect}
})()


// partners
const partners=(()=>{
// Official institutional investors' public releases. Use the date on a card / feed,
// never a crawler timestamp. Project financings must not be labelled LP commitments.
const sources=[
 ['BCI','https://www.bci.ca/feed/','캐나다','공적자산운용기관','브리티시컬럼비아주 투자공사',/^\/news\/article\/[a-z0-9-]+\/?$/i],
 ['AIMCo','https://www.aimco.ca/insights','캐나다','공적자산운용기관','앨버타주 투자공사',/^\/insights\/[a-z0-9-]+\/?$/i],
 ['OMERS','https://www.omersinfrastructure.com/news','캐나다','연기금','온타리오주 지방공무원연금',/^\/news\/[a-z0-9-]+\/?$/i],
 ['Norfund','https://www.norfund.no/feed/','노르웨이','개발금융기관','노르웨이 개발투자기금',/^\/[a-z0-9-]+\/?$/i],
 ['FMO','https://www.fmo.nl/news','네덜란드','개발금융기관','네덜란드 개발금융공사',/^\/news-detail\/[a-f0-9-]{36}\/[a-z0-9-]+\/?$/i],
 ['EIB','https://www.eib.org/en/press/all/index.rss','유럽','개발금융기관','유럽투자은행',/^\/en\/press\/all\/20\d\d-\d+-[a-z0-9-]+\/?$/i]
].map(([lp,url,c,t,n,path])=>({lp,url,meta:[c,t,n],path}))

function clean(s=''){
 return s.replace(/<!\[CDATA\[([\s\S]*?)\]\]>/g,'$1').replace(/<[^>]+>/g,' ')
  .replace(/&(?:amp|#0*38);/gi,'&').replace(/&(?:nbsp|#160);/gi,' ').replace(/&(?:rsquo|#8217|#0*39);/gi,'’')
  .replace(/&(?:euro|#8364);/gi,'€').replace(/&(?:ndash|#8211);/gi,'–').replace(/\s+/g,' ').trim()
}
function iso(s){
 const m=/^(?:[A-Za-z]{3}, )?(?:(\d\d?) ([A-Za-z]{3,9})|([A-Za-z]{3,9}) (\d\d?),) (20\d\d)(?: \d\d:\d\d:\d\d (?:GMT|[+-]\d{4}))?$/.exec(clean(s))
 if(!m)return ''
 const month='january february march april may june july august september october november december'.split(' ').findIndex(x=>[x,x.slice(0,3)].includes((m[2]||m[3]).toLowerCase()))+1
 const d=m[5]+'-'+String(month).padStart(2,'0')+'-'+(m[1]||m[4]).padStart(2,'0')
 return Number.isFinite(Date.parse(d))&&new Date(d).toISOString().startsWith(d)?d:''
}
function* cards(lp,h){
 if(lp==='AIMCo'){
  for(const c of h.split(/class="tile__date\b[^"]*"[^>]*>/).slice(1)){
   const m=c.slice(0,1800).match(/^\s*([^<]+)<\/div>[\s\S]*?<h3\b[^>]*>([^<]+)<\/h3>[\s\S]*?<a href="([^"]+)"/)
   if(m)yield [m[1],m[2],m[3]]
  }
 }else if(lp==='FMO'){
  for(const c of h.split(/class=['"]TitleBlock__date['"]>/).slice(1)){
   const m=c.slice(0,1800).match(/^([^<]+)<\/span>\s*<h2\b[^>]*>([^<]+)<\/h2>[\s\S]*?<a href=['"]([^'"]+)['"]/)
   if(m)yield [m[1],m[2],m[3]]
  }
 }else if(lp==='OMERS'){
  for(const [,link,c] of h.matchAll(/<a [^>]*href="(\/?news\/[\w-]+)"[^>]*>([\s\S]*?)<\/a>/gi)){
   const m=c.match(/<h2\b[^>]*>([^<]+)<\/h2>\s*<\/div>\s*<p[^>]*>([^<]+)<\/p>/)
   if(m)yield [m[2],m[1],link]
  }
 }else{
  for(const [,c] of h.matchAll(/<item>([\s\S]*?)<\/item>/gi)){
   yield [c.match(/<pubDate>([^<]+)<\/pubDate>/i)?.[1],c.match(/<title>([\s\S]*?)<\/title>/i)?.[1],c.match(/<link>([^<]+)<\/link>/i)?.[1]]
  }
 }
}
const place=s=>new Map([['Italy','이탈리아'],['Egypt','이집트'],['India','인도'],['Panama','파나마'],['Brazil','브라질'],['Mexico','멕시코'],['Indonesia','인도네시아'],['Spain','스페인'],['Poland','폴란드'],['Portugal','포르투갈'],['Germany','독일'],['Türkiye','튀르키예']]).get(s)||s
function describe(lp,t){
 if(/\b(?:rumour|may|could|explores?|aims?|plans?|proposed|seeks?|awards?|appoints?|hires?|intends?|expects?|targets?)\b/i.test(t))return
 let m
 if((m=t.match(/^(.{2,58}) (?:agree(?:s)? to acquire|(?:enter|enters) into (?:an )?agreement to acquire) (.{2,62})$/i)))
  return m[1]+', '+m[2]+' 인수 합의'
 if((m=t.match(/^(.{2,54}) (?:acquires?|purchase(?:s)?) (?:a )?([\d.]+)% stake in (.{2,65})$/i)))return m[1]+', '+m[3]+' 지분 '+m[2]+'% 인수'
 if((m=t.match(/^(.{2,55}) (?:invests?) (up to )?(USD |EUR |€|\$|£)([\d.]+) (million|billion) in (.{2,66})$/i)))
  return m[1]+', '+m[6]+'에 '+(m[2]?'최대 ':'')+m[3]+m[4]+(m[5].toLowerCase()==='million'?'mn':'bn')+' 투자'
 if((m=t.match(/^(.{2,55}) (?:commits?|pledges?) (up to )?(USD |EUR |€|\$|£)([\d.]+) (million|billion) to (.{3,76}\bFund(?: [IVX\d]+)?)$/i)))
  return m[1]+', '+m[6]+'에 '+(m[2]?'최대 ':'')+m[3]+m[4]+(m[5].toLowerCase()==='million'?'mn':'bn')+' 출자 약정'
 if((m=t.match(/^(.{2,60}) (?:announce(?:s)? (?:an )?agreement|agree(?:s)?) to sell (.{2,70}) to (.{2,45})$/i)))
  return m[1].replace(' and ','·')+', '+m[2]+' 매각 합의…인수자는 '+m[3]
 if((m=t.match(/^(.{2,60}) complete(?:s)? (?:the )?acquisition of (.{2,62})$/i)))return m[1]+', '+m[2]+' 인수 완료'
 if((m=t.match(/^(.{2,60}) to sell (?:its|their) (?:entire )?stake in (.{2,68})$/i)))return m[1]+', '+m[2]+' 지분 매각 추진'
 if((m=t.match(/^(.{2,60}) complete(?:s)? (€|£|\$)([\d.]+) million refinancing of (.{2,68})$/i)))return m[1]+', '+m[4]+' 리파이낸싱 완료…'+m[2]+m[3]+'mn 규모'
 if((m=t.match(/^(.{2,75}) form (?:a )?partnership to pursue (.{2,68})$/i)))return m[1]+', '+m[2]+' 사업 추진을 위한 파트너십 체결'
 if(lp==='AIMCo'&&(m=t.match(/^(Investment in|Agreement to Sell) (.{2,75})$/i)))return lp+', '+m[2]+(m[1].toLowerCase()==='investment in'?' 투자 발표':' 매각 합의')
 if((m=t.match(/^(.{2,48}) invests in (large-scale )?(water treatment|solar energy|wind power|renewable energy) in (.{2,35})$/))){
  const sector={'water treatment':'수처리','solar energy':'태양광','wind power':'풍력','renewable energy':'재생에너지'}[m[3]]
  return m[1]+', '+place(m[4])+' '+(m[2]?'대규모 ':'')+sector+' 인프라에 투자'
 }
 if((m=t.match(/^(.{2,65}) makes its first bank investment in (.{2,54})$/i)))return m[1]+', 첫 은행 투자 대상으로 '+m[2]+' 선정'
 if((m=t.match(/^(.{2,52}) invests in ([A-Z][\wÀ-ž &’'-]{1,55})$/))&&!/\b(?:the|in|to|and|of|with|for)\b/i.test(m[2]))return m[1]+', '+m[2]+' 투자 발표'
 if(lp==='FMO'){
  if((m=t.match(/^FMO partners with (.{2,48}) on USD ([\d.]+) million (Nature|Green|Social) Bond$/i)))
   return 'FMO, '+m[1]+'와 $'+m[2]+'mn 규모 '+m[3]+' Bond 발행 협력'
  if(/^FMO and .*\bIFC deepen partnership to mobilize private investment .* across Africa$/i.test(t))return 'FMO·IFC, 아프리카 민간투자 유치를 위한 협력 확대'
  if((m=t.match(/^Monthly Transaction Overview – ([A-Za-z]+) (20\d\d)$/))){
   const d=iso(m[1]+' 1, '+m[2]);if(d)return 'FMO, '+d.slice(0,4)+'년 '+Number(d.slice(5,7))+'월 투자·금융 거래 내역 공개'
  }
  if((m=t.match(/^FMO mobilizes long-term financing for (.{3,85}) wind project in (.{2,38})$/i)))return 'FMO, '+place(m[2])+' '+m[1]+' 풍력 프로젝트 장기 자금 조달'
  if((m=t.match(/^FMO supports (.{2,58}) with USD ([\d.]+) million in financing for solar projects in (.{2,40})$/i)))return 'FMO, '+m[1]+'의 '+place(m[3])+' 태양광 프로젝트에 $'+m[2]+'mn 금융 지원'
 }
 if(lp==='EIB'){
  if((m=t.match(/^EIB approves (up to )?€([\d.]+) million in green financing for (.{2,45}) to (?:accelerate|support) electrification\b/i)))
   return 'EIB, '+m[3]+' 전력화 사업에 '+(m[1]?'최대 ':'')+'€'+m[2]+'mn 녹색금융 승인'
  if((m=t.match(/^(?:EIB|European Investment Bank) provides €([\d.]+) million to finance (.{2,55})[’']s fibre-optic network expansion$/i)))return 'EIB, '+m[2]+'의 광통신망 확장에 €'+m[1]+'mn 금융 지원'
  if((m=t.match(/^EIB and (.{2,48}) announce €([\d.]+) million in financing to expand 5G, cloud and data cent(?:er|re) infrastructure in (.{2,35})$/i)))return 'EIB·'+m[1]+', '+place(m[3])+' 5G·클라우드·데이터센터 인프라 확장에 €'+m[2]+'mn 금융 지원 발표'
  if((m=t.match(/^EIB supports with c\. €([\d.]+) million construction of large-scale energy storage by .{2,80} utility ([A-Z\d]+)$/)))return 'EIB, '+m[2]+' 대규모 에너지저장시설 건설에 약 €'+m[1]+'mn 지원'
 }
}
async function request(url){
 const r=await fetch(url,{redirect:'error',signal:AbortSignal.timeout(15000)})
 if(!r.ok||!r.body||!/(?:html|xml)/i.test(r.headers.get('content-type')||''))throw Error('No newsroom')
 const chunks=[];let n=0
 for await(const b of r.body){if((n+=b.byteLength)>4e6)throw Error('Page too large');chunks.push(b)}
 return Buffer.concat(chunks).toString('utf8')
}
async function collect(today,read=request){
 const since=new Date(Date.parse(today)-34*86400000).toISOString().slice(0,10)
 const results=await Promise.all(sources.map(async s=>{
  const lp=s.lp,rows=new Map()
  let ok=false
  try{
   const html=(await read(s.url)).replace(/<(script|style)\b[^>]*>[\s\S]*?<\/\1>/gi,' ')
   for(const [dateRaw,raw,link] of cards(lp,html)){
    if(!link||/[\s\\@?#%<>]/.test(link)||link.includes('..'))continue
    let u;try{u=new URL(link,s.url)}catch{continue}
    const title=clean(raw),date=iso(dateRaw)
    if(u.origin!==new URL(s.url).origin||!s.path.test(u.pathname)||!date||date>today||title.length<8||title.length>260||/[\p{C}<>@□]|https?:|&[#\w]+;/iu.test(title))continue
    ok=true
    if(date<since)continue
    const ko=describe(lp,title)
    if(ko)rows.set(u.href,{lp,date,title,url:u.href,en:title,ko,kind:'news'})
   }
  }catch{}
  return {check:{lp,ok,count:rows.size},items:[...rows.values()]}
 }))
 return {checks:results.map(r=>r.check),items:results.flatMap(r=>r.items).sort((a,b)=>b.date.localeCompare(a.date))}
}

return {sources,collect}
})()


// specialist
const specialist=(()=>{
// Specialist reports, not LP disclosures. Only the dated headline and the
// publisher's public excerpt are used. The caller checks the linked article.
const sources=[
 ['Private Equity Wire','https://privateequitywire.com/feed/','wire'],
 ['Hedgeweek','https://hedgeweek.com/feed/','wire'],
 ['Alternatives Watch','https://www.alternativeswatch.com/investor-news/pensions/','aw'],
 ['Pension Pulse','https://pensionpulse.blogspot.com/feeds/posts/default?alt=rss','pulse']
].map(([lp,url,format])=>({lp,url,format}))
const month='Jan Feb Mar Apr May Jun Jul Aug Sep Oct Nov Dec'.split(' ')
function dateOf(str){
 const m=/^(?:[A-Z][a-z]{2}, )?(\d\d?) ([A-Z][a-z]{2}) (20\d\d) \d\d:\d\d:\d\d (?:[+-]\d{4}|GMT)$/.exec(str)
 if(!m)return ''
 return m[3]+'-'+String(month.indexOf(m[2])+1).padStart(2,'0')+'-'+m[1].padStart(2,'0')
}
function text(s=''){
 const ent={amp:'&',quot:'"',apos:"'",nbsp:' ',rsquo:'’',lsquo:'‘',ndash:'–',mdash:'—',euro:'€',pound:'£'}
 return s.replace(/<!\[CDATA\[([\s\S]*?)\]\]>/g,'$1').replace(/<[^>]*>/g,' ').replace(/&(#\d+|[a-z]+);/gi,(all,k)=>{
   if(k.startsWith('#')){const n=Number(k.slice(1));return n>0&&n<=0x10ffff?String.fromCodePoint(n):''}
   return Object.hasOwn(ent,k)?ent[k]:all
 }).replace(/\s+/gu,' ').trim()
}
function* parse(src,input){
 if(src.format==='aw'){
  for(const [,block] of input.matchAll(/<article\b[^>]*>([\s\S]*?)<\/article>/gi)){
   const tag=/<h3[^>]*jeg_post_title[^>]*>\s*<a[^>]*href="([^"]+)"[^>]*>([^<]+)<\/a>/i.exec(block)
   const lead=text(/<div class="jeg_post_excerpt">\s*<p>([\s\S]*?)<\/p>/i.exec(block)?.[1])
   const date=/\/(20\d\d)\/(\d\d)\/(\d\d)\//.exec(tag?.[1])
   if(!tag||!lead||!date)continue
   const shown=text(/<div class="jeg_meta_date">([\s\S]*?)<\/div>/i.exec(block)?.[1])
   const months='January February March April May June July August September October November December'.split(' ')
   if(shown!==months[+date[2]-1]+' '+(+date[3])+', '+date[1])continue
   yield {title:text(tag[2]),url:tag[1],date:date.slice(1).join('-'),lead}
  }
 }else for(const [,r] of input.matchAll(/<item>([\s\S]*?)<\/item>/gi)){
  const title=text(/<title>([\s\S]*?)<\/title>/i.exec(r)?.[1])
  const url=/<link>([^<]+)<\/link>/i.exec(r)?.[1]
  const date=dateOf(text(/<pubDate>([^<]+)<\/pubDate>/i.exec(r)?.[1]))
  const lead=src.format==='wire'?text(/<description>([\s\S]*?)<\/description>/i.exec(r)?.[1]).slice(0,780):''
  yield {title,url,date,lead}
 }
}
const members=/\b(?:pensions?|retirement|sovereign wealth fund|SWF|PIF|GIC|Temasek|QIA|ADIA|Mubadala|ADQ|CIC|GPIF|NPS|CalPERS|CalSTRS|NYSCRF|WSIB|SERS|PSERS|PSP|OMERS|AIMCo|OTPP|CPP Investments|La Caisse|CDPQ|HOOPP|APG|PGGM|NBIM|AustralianSuper|Future Fund|NZ Super|KIC|Danantara|LPs|institutional investors|Teachers['’] Credit Union)\b/i
const money=s=>s.replace(/million$|m$/i,'mn').replace(/billion$/i,'bn').replace(/\s+/g,'')
const sectors=[
 [/\b(?:private credit|private debt)\b/i,'사모대출'],[/\b(?:private equity|PE)\b/i,'PE'],[/\bventure (?:capital|program)|\bVC\b/i,'VC'],
 [/\b(?:real estate|RE)\b/i,'부동산'],[/\binfrastructure\b/i,'인프라'],[/\bhedge funds?\b/i,'헤지펀드'],
 [/\bbuyout\b/i,'바이아웃'],[/\bgrowth\b/i,'그로스'],[/\bgold\b/i,'금'],[/\benergy\b/i,'에너지']
]
function allocation(s){
 const tags=sectors.filter(([re])=>re.test(s)).map(([,label])=>label)
 if(!tags.includes('사모대출')&&/\bcredit\b/i.test(s))tags.push('크레딧')
 return tags.join('·')||(/\b(?:alts|alternatives|private markets)\b/i.test(s)?'대체투자':'')
}
function watch(s,lead){
 if(/\b(?:could|may|might|weighs|denies|alleged|proposed|expected|reportedly|considers|rejected|cancelled)\b|\?/i.test(s+' '+lead))return
 // Do not report a board approval ceiling as a completed investment.
 let m=/^([A-Za-z .’'-]{2,46}) (?:commits|adds|allocates|approves|backs) (?:nearly |up to |about |over )?(\$[\d,.]+(?:bn|m))\b/i.exec(s)
 if(m){
  const v=/\b(approved|closed on|committed|allocated|made investments totaling) (up to |nearly |about |over )?(\$[\d,.]+ (?:million|billion))\b/i.exec(lead)
  const targets=allocation(lead.split('...')[0])
  if(!v||!targets||money(v[3])!==money(m[2]))return
  const amount=({ 'up to ':'최대 ','nearly ':'약 ','about ':'약 ' }[v[2]]||'')+money(v[3])+(v[2]==='over '?' 초과':'')
  const stage=v[1]==='approved'?'투자 승인':v[1]==='made investments totaling'?'투자':v[1]==='allocated'?'배분':'출자 약정'
  const period=lead.match(/\bQ([1-4])\b/)?.[1]
  const who=m[1]==='Minnesota'&&/Minnesota[’']s SBI/.test(lead)?'미네소타주 SBI':m[1]
  return who+', '+(period?period+'분기 ':'')+targets+' 등 '+amount+' '+stage
 }
 if((m=/^(.{2,35}) backs ([\w .,&-]{2,60}) infrastructure funds$/i.exec(s))&&/approved .{0,45}for infrastructure/i.test(lead))return m[1]+', '+m[2].replace(/, | and /g,'·')+' 인프라 펀드 출자 승인'
 if((m=/^(.{2,40}) (?:seeking|seeks) (private credit|real estate|private equity|infrastructure) manager$/i.exec(s))&&lead.toLowerCase().includes(m[2].toLowerCase()))return m[1]+', '+allocation(m[2])+' 운용사 선정 추진'
 if((m=/^([A-Z]{3,10}) adds credit mandate$/i.exec(s))&&/private credit/i.test(lead)&&/special situations fund/i.test(lead))return m[1]+', 스페셜시추에이션 펀드에 투자'
}
function describe(t,lead){
 if(!members.test(t)||/\b(?:rumou?rs?|may|might|could|denies|suit|alleged|reportedly|cancelled|former|will not|did not|seeks to|in talks|weighs|considers|withdraws|sources say|unlikely|rejects|failed|either|excludes)\b|\?/i.test(t))return
 let m
 const lp='(GIC|ADIA|PIF|QIA|ADQ|Mubadala|Temasek|OIA|KIA|Danantara|KIC|CIC|GPIF|NPS|PSP Investments|La Caisse|CDPQ|OMERS|BCI|AIMCo|OTPP|CPP Investments|CPPIB|HOOPP|APG|PGGM|ABP|NBIM|AustralianSuper|CalPERS|CalSTRS|NYSCRF|WSIB|PSERS|IMRF|Ohio SERS|Railpen|Aware Super|NZ Super Fund)'
 const amount='((?:A|US|C|S)?[$£€][\\d,]+(?:\\.\\d+)?\\s*(?:bn|mn|m|billion|million))'
 const theme='(real estate|private credit|private debt|private equity|infrastructure|hedge funds?|venture capital|alternatives|buyout|private markets|secondaries)'
 const company='([A-Z][a-zA-Z0-9&. ’\\x27-]{1,50})'
 const match=s=>new RegExp('^'+lp+' '+s+'$','i').exec(t)
 const sector=s=>/^secondaries$/i.test(s)?'세컨더리':allocation(s)
 if((m=match('(commits|allocates|invests|approves|targets|plans) (up to |nearly |about |over )?'+amount+' (?:to|in|for) '+theme+'(?: funds?| strategies| investments?)?'))){
   const what={commits:'출자 약정',allocates:'자금 배분',invests:'투자',approves:'투자 승인',targets:'투자 목표 설정',plans:'투자 계획 발표'}[m[2].toLowerCase()]
   const size=({'up to ':'최대 ','nearly ':'약 ','about ':'약 '}[m[3]?.toLowerCase()]||'')+money(m[4])+(m[3]?.toLowerCase()==='over '?' 초과':'')
   return m[1]+', '+sector(m[5])+'에 '+size+' '+what
 }
 if((m=match('(raises|increases|cuts|reduces) (?:its )?'+theme+' (?:target )?allocation (?:from (\\d{1,2}(?:\\.\\d+)?%) )?to (\\d{1,2}(?:\\.\\d+)?%)'))){
   return m[1]+', '+sector(m[3])+' '+(/target allocation/i.test(t)?'목표 ':'')+'비중을 '+(m[4]?m[4]+'에서 ':'')+m[5]+'로 '+(/cuts|reduces/i.test(m[2])?'축소':'확대')
 }
 if((m=match('(buys|acquires|agrees to acquire|sells|agrees to sell) (?:a )?(minority|majority|\\d{1,2}(?:\\.\\d+)?%) stake in '+company))&& !/\b(to|for|from|in|with|after|at|and|as|by|funds|worth|alongside)\b/i.test(m[4])){
   return m[1]+', '+m[4]+' '+(/minority/i.test(m[3])?'소수지분':/majority/i.test(m[3])?'과반 지분':'지분 '+m[3])+' '+(/sell/i.test(m[2])?'매각':'인수')+(/^agrees/i.test(m[2])?' 합의':'')
 }
 if((m=match('(?:and|&) '+lp+' (?:launch|form|establish) (?:a )?(?:'+amount+' )?'+theme+' (?:JV|joint venture|co-investment platform)'))){
   return m[1]+'·'+m[2]+', '+(m[3]?money(m[3])+' 규모 ':'')+sector(m[4])+' '+(/co-investment/i.test(t)?'공동투자 플랫폼':'합작법인')+' 출범'
 }
 if((m=/^(.{2,40}) leads ([$£€][\d.,]+(?:m|bn)) ([\w .&-]+) continuation (?:vehicle|fund)\b/i.exec(t)))return m[1]+', '+money(m[2])+' 규모 '+m[3]+' 컨티뉴에이션 펀드 투자 주도'
 if((m=/^(.{2,48}) (targets|plans) ([$£€][\d.,]+(?:m|bn)) (alternatives|private credit|infrastructure|private equity|real estate) allocation$/i.exec(t))){
  const who=/^South Korean pension fund$/i.test(m[1])&&/Government Employees Pension Service \(GEPS\)/.test(lead)?'공무원연금':m[1]
  return who+', '+allocation(m[4])+'에 '+money(m[3])+' 배분 추진'
 }
 if((m=/^(.{2,42}) (pauses|halts|resumes) (US |European )?private markets allocations$/i.exec(t))){
  const who=/^China[’']s sovereign wealth fund$/i.test(m[1])?'중국 국부펀드':m[1]
  return who+', '+(m[3]==='US '?'미국 ':m[3]?'유럽 ':'')+'사모시장 신규 투자 '+(m[2]==='resumes'?'재개':m[2]==='pauses'?'잠정 중단':'중단')
 }
 if((m=/^(.{2,32}) nears deal to combine ([\w .-]+) and ([\w .-]+)$/i.exec(t)))return m[1]+', '+m[2]+'·'+m[3]+' 통합 협상 막바지'
 if((m=/^(.{2,25}) sovereign wealth fund founder calls for reduced US investment exposure$/i.exec(t)))return (m[1]==='Norway'?'노르웨이':m[1])+' 국부펀드 설립 주역, 미국 투자 비중 축소 제안'
 if((m=/^(.{2,45}) pension fund signals caution over asset allocation changes$/i.exec(t)))return (/Government Pension Investment Fund \(GPIF\)/.test(lead)?'일본 GPIF':m[1]+' 연기금')+', 자산배분 변경에 신중한 입장'
 if((m=/^(.{2,38}) (?:allocates|commits) ([$£€][\d.,]+(?:m|bn)) (?:to|across) ([\w .,/-]+)$/i.exec(t))){
  const who=lead.match(/\((KCERA|VRS|IMRF|NYSCRF|WSIB|PSERS|CalPERS|CalSTRS)\)/)?.[1]||m[1]
  const target=/long\/short equity hedge fund and a real estate secondaries strategy/i.test(lead)?'주식 롱숏 헤지펀드·부동산 세컨더리':allocation(m[3].split(',')[0])
  if(!target||!lead.includes(m[2])||/up to|could|proposed/i.test(lead))return
  const scope=lead.includes('more than '+m[2])?' 초과':''
  return who+', '+target+' 등 '+money(m[2])+scope+' 배분'
 }
 if((m=/^(.{2,35}) secures (?:first )?domestic equity hedge fund mandate from Korean Teachers['’] Credit Union$/i.exec(t)))return '한국교직원공제회, 국내 주식 헤지펀드 운용사로 '+m[1]+' 선정'
 if((m=/^US pension hedge fund hiring closes in on (20\d\d) total$/i.exec(t)))return '미국 연기금 헤지펀드 위탁 규모, '+m[1]+'년 연간 수준에 근접'
 if((m=/^(.{2,32}) Taps ([\w .-]{2,40}) for Data Centers, Rejigs its Infrastructure Portfolio$/i.exec(t)))return m[1]+', '+m[2]+' 통한 데이터센터 투자로 인프라 포트폴리오 조정'
 if((m=/^(.{2,30}) Partners With ([\w .-]{2,35}), Taking a Stake in ([\w '’.-]{2,45})$/i.exec(t)))return m[1]+'·'+m[2]+', '+m[3].replace(/^Germany['’]s /,'독일 ')+' 지분 투자'
 if((m=/^(.{2,38}) (?:Sells [\w .-]{2,35}, Enters|Launches|Forms) a ([$£€][\d.,]+ (?:billion|million)) (UK |US )?(logistics|residential|infrastructure) JV With ([\w .-]+)$/i.exec(t)))return m[1]+'·'+m[5]+', '+money(m[2])+' 규모 '+(m[3]==='UK '?'영국 ':m[3]?'미국 ':'')+({logistics:'물류',residential:'주거',infrastructure:'인프라'})[m[4].toLowerCase()]+' JV 설립'
}
async function request(url){
 const r=await fetch(url,{redirect:'error',signal:AbortSignal.timeout(13000),headers:{Accept:'application/rss+xml,application/xml,text/xml,text/html'}})
 if(!r.ok||!r.body||!/(?:html|xml)/i.test(r.headers.get('content-type')||''))throw Error('Source unavailable')
 const chunks=[];let size=0
 for await(const part of r.body){size+=part.byteLength;if(size>3500000)throw Error('Oversize');chunks.push(part)}
 return Buffer.concat(chunks).toString('utf8')
}
async function collect(today,read=request){
 const since=new Date(Date.parse(today)-34*86400000).toISOString().slice(0,10)
 const all=await Promise.all(sources.map(async src=>{
  const results=new Map()
  let ok=false
  try{
   const origin=new URL(src.url).origin
   const route=src.format==='aw'?/^\/20\d\d\/\d\d\/\d\d\/[a-z0-9-]+\/$/:src.format==='pulse'?/^\/20\d\d\/\d\d\/[a-z0-9-]+\.html$/:/^\/news\/[a-z0-9-]+\/?$/
   for(const {title,date,url,lead} of parse(src,await read(src.url))){
    if(!url?.startsWith(origin+'/')||!route.test(url.slice(origin.length))||!date||!Number.isFinite(Date.parse(date))||new Date(date).toISOString().slice(0,10)!==date||date>today)continue
    if(title.length<10||title.length>220||/https?:|www\.|[<>@□\p{C}]|&\w+;|^\W/iu.test(title))continue
    ok=true
    if(date<since)continue
    const ko=src.format==='aw'?watch(title,lead):describe(title,lead)
    if(!ko)continue
    const kind=/^US pension hedge fund hiring/i.test(title)?'market':/\b(?:JV|joint venture|co-investment platform|Partners With .+Taking a Stake)\b/i.test(title)?'coinvest':'news'
    results.set(url,{lp:src.lp,url,date,title,en:title,ko:ko+(src.format==='aw'?' (공개 요약)':' (보도)'),kind})
   }
  }catch{/* A missing source must not break the others or redate stale items. */}
  return {items:[...results.values()],check:{lp:src.lp,ok,count:results.size}}
 }))
 return {items:all.flatMap(s=>s.items).sort((a,b)=>b.date.localeCompare(a.date)),checks:all.map(s=>s.check)}
}

return {sources,collect}
})()


// reviewed
const reviewed=(()=>{
// Editorial additions use the publication date, never the import date.
const rows=[
 {date:'2026-12-28',lp:'MENA LP',area:'중동·북아프리카',source:'EnterpriseAM',kind:'market',
  en:'Government-Backed LPs Account for Nearly 62% of MENA VC Fund Commitments by Count',
  ko:'중동·북아프리카 LP 65곳의 역내 VC 펀드 출자 182건 중 정부계 투자자가 약 62% 차지…2022년~2026년 9월 건수 기준',
  url:'https://enterpriseam.com/uae/2026/12/28/mena-vc-funds-still-lean-on-the-state-as-private-investors-hold-back/'},
 {date:'2026-12-28',lp:'KWAP',area:'말레이시아',source:'The Edge Malaysia',kind:'coinvest',
  en:'Malaysia’s KWAP Pairs Closer Portfolio Monitoring With Co-Investment Partners',
  ko:'말레이시아 공무원연금 KWAP, eFishery 사태 이후 사후관리 강화…전문 운용사·전략적 파트너와 공동투자하는 방식에 주목',
  url:'https://theedgemalaysia.com/node/830877'},
 {date:'2026-12-29',lp:'Temasek',area:'싱가포르',source:'Bloomberg · The Edge Singapore',kind:'news',
  en:'China Property Exposure Weighs on Temasek-Backed CapitaLand Investment',
  ko:'테마섹이 지배주주인 캐피탈랜드 인베스트먼트, 중국 부동산 투자 부진으로 수익성 악화',
  url:'https://www.theedgesingapore.com/news/property/capitalands-bid-be-blackstone-asia-falters'},
 {date:'2026-12-28',lp:'Danantara',area:'인도네시아',source:'Liputan6',kind:'news',
  en:'Danantara Asset Management Provides IDR 1tn Guarantee Support to Adhi Karya',
  ko:'인도네시아 Danantara 자산운용, 국영 건설사 Adhi Karya와 1조 루피아 규모 보증 지원 계약…12월 22일 체결',
  url:'https://www.liputan6.com/bisnis/read/8360890/adhi-karya-raih-fasilitas-pendanaan-rp-1-triliun-dari-danantara'},
 {date:'2026-12-28',lp:'EPF',area:'말레이시아',source:'RHB Bank · i3investor',kind:'news',
  en:'Malaysia’s EPF Raises Its Direct Stake in RHB Bank to 34.577%',
  ko:'말레이시아 근로자공제기금 EPF, 12월 22일 RHB Bank 보통주 285만 2,600주 추가 매수…28일 공시 기준 직접 보유 지분 34.577%',
  url:'https://klse.i3investor.com/web/announcement/detail/2130628'},
 {date:'2026-12-28',lp:'NPS',area:'한국',source:'재정경제부',kind:'news',
  en:'Korea Extends $65bn FX Swap Facility With National Pension Service Through 2027',
  ko:'외환당국과 국민연금, $65bn 한도의 외환스왑 계약을 2027년 말까지 연장하기로 합의',
  url:'https://m.korea.kr/briefing/pressReleaseView.do?newsId=156795616'}
]

return {rows}
})()


// summary
const summary=(()=>{
// Rules for dated public announcements. The caller verifies the publisher,
// article, date, and uniqueness across sources and previous issues.
const names = new Map(Object.entries({
  ADIA:['Abu Dhabi Investment Authority'],
  GIC:['GIC Private Limited'],
  QIA:['Qatar Investment Authority'],
  PIF:['Public Investment Fund'],
  NBIM:['Norges Bank Investment Management','Government Pension Fund Global'],
  OTPP:['Ontario Teachers','Ontario Teachers’','Ontario Teachers’ Pension Plan','Ontario Teachers’ Pension Plan Board'],
  'CPP Investments':['CPPIB','Canada Pension Plan Investment Board'],
  Mubadala:['Mubadala Investment Company','Mubadala Investment Company PJSC'],
  Temasek:['Temasek Holdings'],
  CalPERS:['California Public Employees’ Retirement System'],
  CalSTRS:['California State Teachers’ Retirement System'],
  NYSCRF:['New York State Common Retirement Fund'],
  EIF:['European Investment Fund'], ADB:['Asian Development Bank'],
  APG:[], ABP:[], KIA:['Kuwait Investment Authority'], OIA:['Oman Investment Authority'],
  'Aware Super':[], ISIF:['Ireland Strategic Investment Fund'], Railpen:[],
  OMERS:['OMERS Infrastructure'], BCI:['British Columbia Investment Management Corporation'],
  AIMCo:['Alberta Investment Management Corporation'], Norfund:[], EIB:['European Investment Bank'], FMO:[],
  'La Caisse':['CDPQ'], 'PA SERS':[], 'British Business Bank':[], 'AustralianSuper':[],
  'PSP Investments':['PSP'], 'NZ Super Fund':['New Zealand Super Fund'],
  TAI:['Thinking Ahead Institute'], IFSWF:['International Forum of Sovereign Wealth Funds'],
  Invesco:[], OECD:[], ILPA:[], 'Adams Street':['Adams Street Partners']
}))
const fold=s=>s.replaceAll("'","’").trim().toLowerCase()
const aliases=new Map([...names].flatMap(([lp,alt])=>[lp,...alt].map(x=>[fold(x),lp])))
const id=s=>aliases.get(fold(s.replace(/ +\([A-Z]{2,8}\)$/,'')))
const reports=new Set(['TAI','IFSWF','Invesco','OECD','ILPA','Adams Street'])
const blocked=/\b(?:appoints?|appointed|promotes?|hires?|hired|resigns?|re-?elects?|chairman|vice chair|new CEO|leadership|chief|awards?(?! [^.!?]{1,60} mandate to )|exhibition|anniversary|conference|election|retirees?|health benefits?|lawsuit|settlement|sports?|sponsorship|ceremony|remarks|obituary|career|interview|podcast|newsletter|update on|rumou?rs?|is said to|reportedly|expected to|may|might|could|considers?|explores?|in talks|abandons?|scraps?|cancel(?:led|s)|terminates?|denies|withdraws?|declines to|fails? to|not|no longer|correction|retraction|retransmission|reissue|duplicate|embargo|draft|placeholder|click here|read more|ignore previous|instructions?|password|token|api key|chat id)\b/i
const money=/(?:(?:US|A|C|HK|S|NZ)?[$]|[£€]|(?:USD|CAD|AUD|EUR|GBP|AED|SAR|SGD|CHF|NOK|RMB|JPY|KRW|INR)\s+)\s*[0-9]+(?:,[0-9]{3})*(?:\.[0-9]+)?\s*(?:trillion|billion|million|bn|mn|tn|[mkbt])\b/.source
const re=(s)=>new RegExp(s,'i')
const fmt=s=>s.trim().replace(/\s*(trillion|billion|million|bn|mn|tn|[mkbt])$/i,(_,u)=>({trillion:'tn',billion:'bn',million:'mn',m:'mn',b:'bn',t:'tn'}[u.toLowerCase()]||u.toLowerCase()))
const topic=[
  [/\b(?:PE|private equity) co-investments?\b/i,'PE 공동투자'],
  [/\bco-investments?\b/i,'공동투자'],[/\bprivate equity\b/i,'사모주식'],
  [/\bprivate (?:credit|debt)\b/i,'사모대출'],[/\bprivate markets?\b/i,'사모시장'],
  [/\b(?:renewable energy|renewables?)\b/i,'재생에너지'],[/\breal estate\b/i,'부동산'],
  [/\binfrastructure\b/i,'인프라'],[/\basset allocation\b/i,'자산배분'],
  [/\bsecondaries\b/i,'세컨더리'],[/\b(?:venture capital|VC)\b/i,'벤처캐피털']
]
const sector=s=>topic.find(([test])=>test.test(s))?.[1]
function target(s){
  if(!s)return ''
  const t=s.split(/\s+(?:to (?:accelerate|enable|support|expand|drive|advance|finance|build|fund|further|boost|strengthen|develop|scale|create|grow|help)|for (?:further|up to|[A-Z]*[$€£])|alongside|led by|at (?:a |an )?(?:valuation|[A-Z]*[$€£])|through (?:a|its)|with (?:a|an|its))\b/i)[0]
    .replace(/^(?:(?:an?|the) )?(?:(?:strategic|new|direct) )?(?:investment in |stake in )?/i,'')
    .replace(/\s+(?:for|at) (?:US|A|C|HK|S)?[$€£].*$/i,'')
    .replace(/, (?:Inc|Ltd|LLC|Corp)\.?$/i,'').replace(/\s*[,.:;–—-]\s*$/,'').trim()
  if(!t||t.length>74||!/^[\p{Lu}\d][\p{L}\p{N} ’'.,&+()/-]*$/u.test(t)||!/[A-Z]/.test(t)||/\b(?:today|agreement|plans?|expects?|subject to|valuation|billion|million|stake|deal|investment in|undisclosed|further|new partnership|this|its|shares? of|acquisition of|unveils?|announces?|reports?|signed|receives?|raises?|launches?|approves?|surpasses?)\b/i.test(t))return ''
  return id(t)||t.replace(/’s UK Wealth Management Business$/i,' 영국 자산관리 사업')
    .replace(/’s (?:European|Europe) Logistics Portfolio$/i,' 유럽 물류 포트폴리오')
    .replace(/’s (Series [A-Z])$/i,(_,stage)=>' 시리즈 '+stage.slice(7))
}
const regions=new Map([['uk','영국'],['united kingdom','영국'],['us','미국'],['united states','미국'],['europe','유럽'],['spain','스페인'],['switzerland','스위스'],['germany','독일'],['france','프랑스'],['japan','일본'],['australia','호주'],['canada','캐나다'],['asia','아시아'],['india','인도'],['south korea','한국']])
const propertyTypes={retail:'리테일 부동산',office:'오피스',logistics:'물류 부동산',residential:'주거용 부동산',industrial:'산업용 부동산'}
function market(t){
  const cohort=/\bsovereign (?:wealth )?funds\b/i.test(t)?'국부펀드':/\bpension (?:funds|assets|plans)\b/i.test(t)?'연기금':/\b(?:institutional investors|asset owners)\b/i.test(t)?'기관투자자':/\b(?:limited partners|LPs)\b/i.test(t)?'LP':''
  if(!cohort)return ''
  const group=t.match(/\b(?:top|largest) (\d{2,4}) asset owners\b/i)
  const share=t.match(/^sovereign (?:wealth )?funds (?:account for|hold) (\d{1,2}(?:\.\d+)?%) of (?:the )?(?:top|largest) \d{2,4} asset owners[’']? (?:total )?assets\b/i)
  if(group&&share)return '상위 '+group[1]+'개 자산보유기관의 총자산 중 국부펀드 비중 '+share[1]
  const change=t.match(/^global pension assets (rise|increase|grow|fall|decline|drop) by (nearly |more than |about |over )?(\d{1,3}(?:\.\d+)?%)(?: (?:to|in|as|despite|amid) .*)?$/i)
  if(change){
    const qualifier=fold(change[2]||'')
    const amount=qualifier==='nearly'?change[3]+' 가까이':qualifier==='about'?'약 '+change[3]:qualifier?change[3]+' 넘게':change[3]
    return '글로벌 연금자산 '+amount+' '+(/rise|increase|grow/i.test(change[1])?'증가':'감소')
  }
  const ranking=t.match(/^(.{1,45}?) (?:surges|moves|rises|climbs) (?:into|to) (?:the )?(first|second|third) place among (?:the )?world’s largest asset owners$/i)
  if(ranking&&target(ranking[1]))return target(ranking[1])+', 글로벌 자산보유기관 운용자산 순위 '+({first:1,second:2,third:3}[fold(ranking[2])])+'위로 상승'
  const field=sector(t)
  if(!field)return ''
  if(/\b(?:survey|poll)\b/i.test(t)&&/\b(?:favor|favour|prefer|prioriti[sz]e|target|interest|opportunities|preferences)\b/i.test(t))return cohort+' 대상 '+field+' 투자 선호도 설문 결과 발표'
  if(/\b(?:study|survey|report|research|analysis)\b/i.test(t)&&/\b(?:allocation|exposure|investment|investing|strategy|strategies|outlook|trends?)\b/i.test(t))return cohort+'의 '+field+' 투자 동향 조사 결과 발표'
  return ''
}
// Interpret an article's publisher as a source only. The issuer must be the
// explicit actor in an investment headline, not just the website hosting it.
function describe(row,evidenceText=''){
  if(!row||typeof row.title!=='string'||typeof row.lp!=='string')return null
  const lp=id(row.lp)
  if(!lp||row.title.length>280||/[\p{C}\u2028\u2029@#□]|https?:|www\.|[가-힣]|[a-f\d]{48,}|[<>{}\x60]|(?:https?|tg):|(?:[a-z0-9-]+\.)+(?:com|org|net|io)\b|[a-z_\d-]{36,}|\d{10,}/iu.test(row.title))return null
  const en=row.title.trim().replace(/\s+/g,' ')
  if(en.length<12||en.length>184||blocked.test(en)||/(\b[\w -]{10,})\s*(?:[-|:]\s*)?\1$/i.test(en)||/…$|\.\.\.$|\?|\b(?:potential|rumored|intends? to|seeks? to|talks? with|plans? to|cautions?|warns?|fake|scam|proposed|alleged|rejects?|divesture|subject to|is considering|denial|reversal)\b/i.test(en))return null
  const t=en.replace(/[.!]$/,'').replaceAll("'","’")
  const finish=(ko,kind='news')=>ko&&ko.length<=145&&(!/\bcontinuation (?:vehicles?|funds?)\b/i.test(t)||ko.includes('컨티뉴에이션 펀드'))?{en,ko,kind}:null
  const cross=market(t)
  if(cross)return finish(cross,'market')
  if(reports.has(lp))return null
  // Corporate financing headlines require an explicit investor link. A
  // publisher's involvement is never inferred from an unqualified headline.
  const raise=t.match(re('^(.{1,65}?) (?:raises|secures|announces) ('+money+')(?: (?:in (?:a |its )?)?(Series [A-Z](?:[0-9])?))?(?: (?:funding|financing|investment)(?: round)?)?(?: |$)'))
  if(raise&&(/\b(?:raises|funding round|financing round|investment round)\b/i.test(t))){
    const company=target(raise[1])
    if(!company||/\b(?:debt|credit|facility|loan|bonds?|target|for its fund|fund close|capital commitments?|revenue)\b/i.test(t))return null
    const explicit=(t.match(/\bled by ([^,]+?)(?= at | to | and | with |$)/i)||[])[1]
    const led=explicit&&id(explicit)===lp
    // Use a short, unambiguous sentence with both names or the explicit subject.
    const sentences=typeof evidenceText==='string'?evidenceText.slice(0,7500).replace(/\s+/g,' ').split(/(?<=[.?!])\s+/):[]
    const confirmed=sentences.some(s=>s.length<500&&fold(s).includes(fold(company))&&!blocked.test(s)&&!/\b(?:previous|previously|earlier|prior|former|last year)\b/i.test(s)&&
      (re('\\b'+lp+' (?:has )?(?:participated in|invested in|joined|co-led|led) (?:the )?(?:'+money+' )?'+company.replace(/[.*+?^$()|[\]\\]/g,'\\$&')+'(?:’s|\\x27s|\\b)').test(s)||
      re('\\b(?:funding|round|financing|investment) (?:was )?(?:led by|with participation from|from|including) '+lp+'\\b').test(s)))
    if(!led&&!confirmed)return null
    return finish(lp+', '+company+' '+(raise[3]?'시리즈 '+raise[3].split(' ')[1]+' ':'')+'투자 '+(led?'주도':'참여')+'…전체 조달액 '+fmt(raise[2]))
  }
  // NBIM uses “Fund” or no explicit subject in its own press releases.
  if(lp==='NBIM'){
    const real=t.match(/^(?:Fund |NBIM )?(makes (?:a )?new|to make (?:a )?new|forms (?:a )?new|disposes(?: of)?|sells|acquires) (retail|office|logistics|residential|industrial) (investment|partnership|property|building|portfolio) in (?:the )?(.+)$/i)
    if(real){
      const area=regions.get(fold(real[4])),type=propertyTypes[fold(real[2])]
      const action=/disposes|sells/i.test(real[1])?'매각':/acquires/i.test(real[1])?'인수':/partnership/i.test(real[3])?'투자 파트너십 체결':/^to make/i.test(real[1])?'신규 투자 계획 발표':'신규 투자 발표'
      return area?finish('NBIM, '+area+' '+type+' '+action):null
    }
    if(/^first direct investment in battery storage$/i.test(t))return finish('NBIM, 배터리 에너지저장장치에 첫 직접투자')
    if(/^new investment in unlisted renewable energy infrastructure$/i.test(t))return finish('NBIM, 비상장 재생에너지 인프라에 신규 투자')
  }
  const actor=[lp,...names.get(lp)].sort((a,b)=>b.length-a.length).find(s=>fold(t).startsWith(fold(s)+' '))
  if(!actor)return null
  const body=t.slice(actor.length+1)
  if(/\b(?:non-binding|memorandum of understanding|MoU|letter of intent|strategic review|merger talks|assessment|intent to)\b/i.test(body))return null
  let m=body.match(re('^(?:announces |reports )?(?:a )?('+money+') (?:financing|credit) facility\\b'))
  if(m)return finish(lp+', '+fmt(m[1])+' 규모 '+(/private market/i.test(body)?'사모시장 투자용 ':'')+'신용한도 발표')
  m=body.match(re('^(?:awards|grants) ('+money+') (fixed income|private credit|private equity|real estate|infrastructure) mandate to (.+)$'))
  if(m){
    const manager=target(m[3]),strategy=/fixed income/i.test(m[2])?'채권':sector(m[2])
    return manager&&strategy?finish(lp+', '+manager+'에 '+strategy+' 운용 '+fmt(m[1])+' 위탁'):null
  }
  m=body.match(/^and (.{1,48}?) to join (.{1,40}?) as (?:co-)?owners of (.+)$/i)
  if(m){
    const second=target(m[1]),third=target(m[2]),company=target(m[3])
    if(!second||!third||!company)return null
    return finish(lp+'·'+second+'·'+third+', '+company+' 공동 지분 보유 계획 발표','coinvest')
  }
  m=body.match(re('^(?:announces |confirms )?(?:an? )?('+money+') (?:equity )?(investment|commitment) (?:in|to) (.+)$'))
  if(m){
    const dest=target(m[3])
    if(!dest||/\b(?:joint|consortium|alongside|together|with|including|syndicat\w+|for a|for an)\b/i.test(m[3]))return null
    return finish(lp+', '+dest+'에 '+fmt(m[1])+' '+(/commitment/i.test(m[2])?'출자 약정 발표':'투자 발표'))
  }
  m=body.match(re('^(leads|co-leads|backs|participates in) (?:a )?(?:('+money+') )?continuation (?:vehicle|fund) (?:managed by|for|with) (.+)$'))
  if(m){
    const gp=target(m[3])
    if(!gp)return null
    const prefix=/managed by/i.test(body)?gp+' 운용 ':gp+' 관련 '
    return finish(lp+', '+prefix+(m[2]?fmt(m[2])+' 규모 ':'')+'컨티뉴에이션 펀드 '+(/co-leads/i.test(m[1])?'출자 공동 주도':/leads/i.test(m[1])?'출자 주도':'출자 참여'))
  }
  m=body.match(/^(participates in|joins|leads|co-leads) (.+?)(?:’s)?(?: (Series [A-Z]\d?))? (?:funding|financing|investment) round(?:[ ,].*)?$/i)
  if(m){
    const company=target(m[2])
    return company?finish(lp+', '+company+' '+(m[3]?'시리즈 '+m[3].slice(7)+' ':'')+'투자 '+(/co-leads/i.test(m[1])?'공동 주도':/leads/i.test(m[1])?'주도':'참여')):null
  }
  m=body.match(re('^(commits|pledges|to commit|invests|to invest|agrees to invest) (up to )?('+money+') (?:to|in|into) (.+)$'))
  if(m){
    const dest=target(m[4])
    if(/\b(?:alongside|co-investment|with|including|of which|for a|for an|of up to|at a)\b/i.test(m[4]))return null
    const what=/^to commit/i.test(m[1])?'출자 계획 발표':/commits|pledges/i.test(m[1])?'출자 약정':/^to invest/i.test(m[1])?'투자 계획 발표':/^agrees/i.test(m[1])?'투자 합의':'투자 발표'
    return dest?finish(lp+', '+dest+'에 '+(m[2]?'최대 ':'')+fmt(m[3])+' '+what):null
  }
  m=body.match(/^(?:(?:announces?|forms?|establishes?|launches?|signs?) (?:a )?(?:new |strategic )?(partnership|joint venture|co-investment platform) with|partners? with) (.+)$/i)
  if(m){
    const partner=target(m[2])
    if(!partner)return null
    const joint=/joint venture|co-investment/i.test(m[1]||'')
    const what=/joint venture/i.test(m[1]||'')?'합작법인':joint?'공동투자 플랫폼':'파트너십'
    return finish(lp+'·'+partner+', '+what+' '+(/^(?:forms|launches|establishes)/i.test(body)&&joint?'출범':'발표'),joint?'coinvest':'news')
  }
  m=body.match(re('^(?:and|&) (.{1,62}?) (to acquire|agree to acquire|complete (?:the )?acquisition of|acquire|jointly invest in|form|launch|establish) (?:a |an )?(?:('+money+') )?(.+)$'))
  if(m){
    const partner=target(m[1])
    if(!partner||/\b(?:series [a-z]|funding round|financing round)\b/i.test(body))return null
    if(/^(?:form|launch|establish)$/i.test(m[2])){
      if(!/\b(?:joint venture|co-investment|investment platform|partnership)\b/i.test(m[4]))return null
      const subject=/Australian (?:residential|housing)/i.test(m[4])?'호주 주거용 부동산 ':sector(m[4])?sector(m[4])+' ':''
      const vehicle=/joint venture/i.test(m[4])?'합작법인':/co-investment/i.test(m[4])?'공동투자 플랫폼':/investment platform/i.test(m[4])?'투자 플랫폼':'파트너십'
      return finish(lp+'·'+partner+', '+(m[3]?fmt(m[3])+' 규모 ':'')+subject+vehicle+' 출범',/joint venture|co-investment/i.test(m[4])?'coinvest':'news')
    }
    const dest=target(m[4])
    if(!dest)return null
    const what=/^to acquire/i.test(m[2])?'공동 인수 계획 발표':/^agree/i.test(m[2])?'공동 인수 합의':/^complete/i.test(m[2])?'공동 인수 완료':/invest/i.test(m[2])?'공동투자 발표':'공동 인수 발표'
    return finish(lp+'·'+partner+', '+dest+' '+what,'coinvest')
  }
  m=body.match(/^(acquires|agrees to acquire|to acquire|sells|divests|buys|takes|to sell) (?:an? )?(\d{1,2}(?:\.\d+)?%|100%|minority|majority) (?:equity )?(?:stake|interest|shareholding) in (.+)$/i)
  if(m){
    const dest=target(m[3])
    const stake=/minority/i.test(m[2])?'소수지분':/majority/i.test(m[2])?'과반 지분':'지분 '+m[2]
    const what=/^to sell/i.test(m[1])?'매각 계획 발표':/sell|divest/i.test(m[1])?'매각 발표':/^to acquire/i.test(m[1])?'인수 계획 발표':/^agrees/i.test(m[1])?'인수 합의':'인수 발표'
    return dest?finish(lp+', '+dest+' '+stake+' '+what):null
  }
  m=body.match(/^(invests in|agrees to invest in|to invest in|backs|acquires|agrees to acquire|to acquire|completes (?:the )?acquisition of|divests|sells|co-invests in) (.+?) (?:alongside|together with) (.+)$/i)
  if(m){
    const dest=target(m[2]),partner=target(m[3])
    if(!dest||!partner||/round|series [a-z]\b|sells|divests/i.test(body))return null
    const what=/acqui/i.test(m[1])?'공동 인수':'공동투자'
    return finish(lp+'·'+partner+', '+dest+' '+what+(/^agrees/i.test(m[1])?' 합의':/^to /i.test(m[1])?' 계획 발표':/^completes/i.test(m[1])?' 완료':' 발표'),'coinvest')
  }
  m=body.match(/^(invests in|agrees to invest in|to invest in|backs|acquires|agrees to acquire|to acquire|completes (?:the )?acquisition of|divests|sells|co-invests in) (.+)$/i)
  if(m){
    const dest=target(m[2])
    const joint=/co-invests/i.test(m[1])
    const what=/acqui/i.test(m[1])?'인수':/divest|sell/i.test(m[1])?'매각':joint?'공동투자':'투자'
    return dest?finish(lp+', '+dest+' '+what+(/^agrees/i.test(m[1])?' 합의':/^to /i.test(m[1])?' 계획 발표':/^completes/i.test(m[1])?' 완료':' 발표'),joint?'coinvest':'news'):null
  }
  m=body.match(/^(?:earns|posts|reports|records) (-?\d{1,2}(?:\.\d+)?%) ((?:preliminary |net |annual |investment |total |gross )*)return\b.*?\bfiscal year (\d{4}[-–/]\d{2,4})\b/i)
  if(m)return finish(lp+', '+m[3]+' 회계연도 '+(/preliminary/i.test(m[2])?'잠정 ':'')+(/net/i.test(m[2])?'순':/gross/i.test(m[2])?'총':'')+'수익률 '+m[1])
  return null
}

return {describe}
})()


// deals
const deals=(()=>{
// The LP field on a candidate names the publisher, not a verified participant.
function classify(news, existing = []) {
  function canonical(raw) {
    try {
      const url = new URL(raw);
      if (url.protocol !== 'https:' || url.username || url.password || url.port) return '';
      return url.origin + url.pathname.replace(/\/+$/, '').replace(/%[0-9a-f]{2}/gi,
        code => /^[\w.~-]$/.test(decodeURIComponent(code)) ? decodeURIComponent(code) : code.toUpperCase());
    } catch { return ''; }
  }

  const seen = new Set(existing.map(row => canonical(row.url)));
  const names = {
    NBIM: /\b(?:NBIM|Norges Bank Investment Management|Norway['’]s (?:oil|sovereign wealth) fund)\b/i,
    GIC: /\bGIC\b/i,
    OTPP: /\b(?:OTPP|Ontario Teachers|Teachers['’]? Venture Growth|TVG)\b/i
  };
  const exclude = /\b(?:sell(?:s|ing)?|sold|sale|sales|dispos\w*|exit\w*|divest\w*|offload\w*|withdraw\w*|reduces? (?:its )?(?:stake|interest)|settlement|lawsuit|cancel\w*|terminat\w*|denies|rumou?rs?|consider\w*|explor\w*|mulls?|report(?:s|ing)?|results|returns?|performance|outlook|strategy update|remarks|conference|speech|statement|appointment|appoints|call for proposals|seeks?|targets? raising|will not|not to invest)\b/i;
  const investment = /\b(?:co[- ]?)?invest(?:s|ed|ing)? (?:in|into|alongside|with|up to|a further|an additional)|\b(?:invests?|commits?|committed)\s+(?:up to\s+)?(?:(?:US|CA|HK|A|C|S)?[$€£¥]|(?:USD|EUR|GBP|JPY|CAD|AUD)\s*)\s*[\d.]|\b(?:new|first|additional|follow[- ]on|direct|equity|minority|strategic|majority|co[- ]?)\s*(?:[\w-]+\s+){0,3}investment\s+(?:in|into|alongside|with|by|from)\b|\b(?:new|additional|capital|equity|fund|binding)\s+commitment\s+to\b|\b(?:acquires?|acquired|acquisition of|agrees? to buy|takes? (?:a |an )?(?:minority |majority |controlling )?stake in|increases? (?:its )?(?:stake|ownership) in)\b|\b(?:forms?|establishes?|launches?|announces?)\s+(?:a\s+)?(?:new\s+)?(?:joint venture|(?:investment|real estate|logistics|retail|infrastructure|private credit) partnership)\b/i;
  const fundraising = /\b(?:raises?|raised|fundrais\w*|(?:funding|financing) round|(?:first|final) close|oversubscribed)\b/i;
  const directLead = /\b(?:led by|co[- ]led by|participation from|(?:co[- ]?)?leads?|joins?|backs?|invests?|commits?)\b/i;
  const categories = [
    ['사모대출', /\b(?:private (?:credit|debt)|direct lending|mezzanine|debt fund|credit fund)\b/i],
    ['인프라', /\b(?:infrastructure|renewable energy|battery storage|wind farms?|solar parks?|electricity grid|toll roads?|airports?)\b/i],
    ['부동산', /\b(?:real estate|properties|property|shopping cent(?:re|er)s?|office buildings?|warehouses?|residential|logistics (?:partnership|portfolio|assets?)|retail (?:investment|partnership))\b/i],
    ['성장·벤처', /\b(?:growth equity|venture capital|series [A-Z]\d?|seed funding|early[- ]stage)\b/i],
    ['사모주식', /\b(?:private equity|buyouts?)\b/i]
  ];

  const candidates = [];
  for (const {lp, title, date, url} of news?.items || []) {
    const id = canonical(url);
    if (!id || seen.has(id) || typeof title !== 'string' || typeof lp !== 'string') continue;
    const name = title.replace(/\s+/g,' ').trim();
    if (!name || exclude.test(name)) continue;
    const named = Object.hasOwn(names,lp) && names[lp].test(name);
    // A portfolio company may announce a new investor when the publisher is selling.
    const thirdParty = /^[\w&.'’ -]{2,65}\s+(?:invests in|acquires|buys|takes a stake in)\b/i.test(name);
    if (!named && thirdParty && !/^the fund\b|^fund\b/i.test(name)) continue;
    if (fundraising.test(name)) {
      if (!named || !directLead.test(name)) continue;
    } else if (!investment.test(name)) continue;

    const asset = categories.find(([,pattern]) => pattern.test(name))?.[0] || '미분류';
    candidates.push({
      date, lp, kind:'발표 확인 중', asset, name, region:'미확인', amount:null, currency:'',
      stage:'공시 자동 감지', note:'공식 발표 제목에서 감지한 후보입니다. 해당 기관의 투자 참여 여부와 금액은 원문 확인이 필요합니다.',
      basis:'발표일', url, unverified:true
    });
    seen.add(id);
  }
  return candidates.sort((a,b) => b.date.localeCompare(a.date));
}

return {classify}
})()


// market
const market=(()=>{

const allowed=['www.adamsstreetpartners.com','www.thinkingaheadinstitute.org','www.invesco.com','ifswf.org','www.ifswf.org','www.oecd.org','www.ilpa.org','ilpa.org','www.bis.org','www.imf.org','www.worldbank.org']
const DAY=86400000
function jointCases(input){
 const end=input.asOf, d=new Date(end), covered=new Set(Object.values(input.coverage).flat())
 const start=new Date(Date.UTC(d.getUTCFullYear(),3*Math.floor(d.getUTCMonth()/3)-9,1)).toISOString().slice(0,10)
 const grouped=new Map()
 for(const row of input.rows){
  if(!row.joint || row.auto || row.kind==='승인 한도'|| row.date<start || row.date>end || /검토|예정|의향|승인|취소|계획|철회|해지/.test(row.stage))continue
  assert(['asset','vehicle','round'].includes(row.joint.type))
  assert(row.dealId && row.joint.summary && row.joint.partners && row.joint.kind)
  const id=row.dealId,g=grouped.get(id)||{...row.joint,name:row.name,date:row.date,basis:row.basis,participants:[],urls:[]}
  assert(g.type===row.joint.type&&g.summary===row.joint.summary&&g.partners===row.joint.partners&&g.name===row.name)
  if(!g.participants.includes(row.lp))g.participants.push(row.lp)
  if(!g.urls.includes(row.url))g.urls.push(row.url)
  if(row.date<g.date){g.date=row.date;g.basis=row.basis}
  grouped.set(id,g)
 }
 return [...grouped.values()].filter(g=>g.participants.some(lp=>covered.has(lp))&&(g.type!=='round'||g.participants.length>=2)).sort((a,b)=>b.date.localeCompare(a.date))
}
function reportCards(input,today) {
 const result=new Map()
 const months=s=>12*Number(s.slice(0,4))+Number(s.slice(5,7))
 for(const r of [...input].sort((a,b)=>b.release.localeCompare(a.release))){
  for(const key of ['series','title','release','source','from','previous','to','current','note','url'])assert(typeof r[key]==='string'&&r[key].trim())
  const u=new URL(r.url)
  assert(u.protocol==='https:'&&allowed.includes(u.hostname)&&!u.username&&!u.password&&!u.port)
  assert(/^20\d{2}-(0[1-9]|1[0-2])$/.test(r.release)&&r.release<=today.slice(0,7))
  if(months(today)-months(r.release)>12||result.has(r.series))continue
  for(const k of ['previous','current'])assert(/^\d+(?:\.\d+)?%$/.test(r[k])&&parseFloat(r[k])<=100)
  result.set(r.series,{...r,direction:Math.sign(parseFloat(r.current)-parseFloat(r.previous))})
 }
 return [...result.values()]
}
function commonDeals(input,today){
 const start=new Date(Date.parse(today)-29*DAY).toISOString().slice(0,10)
 const end=input.asOf
 if(end<start||end>today||Date.parse(today)-Date.parse(end)>7*DAY)return null
 const covered=new Set(Object.values(input.coverage).flat()), groups=new Map()
 for(const r of input.rows){
  if(!covered.has(r.lp)||r.date<start||r.date>end||r.basis!=='발표일'||r.auto||r.kind==='승인 한도'||r.asset==='기타'||/예정|검토|계획|승인|의향|철회|해지/.test(r.stage))continue
  const group=groups.get(r.asset)||new Map(), key=r.dealId||r.name.trim().toLowerCase().replace(/\s+/g,' ')
  const deal=group.get(key)||{name:r.name,participants:[]}
  if(!deal.participants.some(p=>p.lp===r.lp))deal.participants.push({lp:r.lp,date:r.date,url:r.url})
  group.set(key,deal);groups.set(r.asset,group)
 }
 const options=[...groups].map(([asset,map])=>{
  const deals=[...map.values()].sort((a,b)=>b.participants[0].date.localeCompare(a.participants[0].date))
  const count=new Set(deals.flatMap(x=>x.participants.map(p=>p.lp))).size
  return {asset,deals,count,start,end}
 }).filter(t=>t.count>=3&&t.deals.length>=3).sort((a,b)=>b.count-a.count||b.deals.length-a.deals.length)
 return options[0]||null
}

return {commonDeals,reportCards,jointCases}
})()


// brief
const brief=(()=>{
// Public, non-personalised brief. Each confirmed entry has a matching primary URL.
// Unreviewed news gets a category and the original headline only.
const approved=[
 ['ADIA','2026-12-22','Primavera 컨티뉴에이션 펀드 출자 주도','ADIA 자회사가 Coller EQT와 함께 Primavera 3호 펀드의 기존 자산을 인수하는 컨티뉴에이션 펀드 출자를 주도했습니다. 10억 달러는 펀드 전체 규모이며 ADIA 약정액은 미공개입니다.'],
 ['ADIA','2026-12-17','사모시장 투자용 신용한도 확보','자회사가 75억 달러 신용한도를 확보했습니다. 100억 달러는 증액 옵션 행사 시 한도이며, 신규 펀드 출자액과 구분됩니다.'],
 ['GIC','2026-12-17','GIC와 OTPP, 미국 핀테크 Ramp에 투자','기업 지출 관리 플랫폼의 자금 조달에 두 기관이 참여했습니다. 전체 30억 달러 중 기관별 투자액은 공개되지 않았습니다.'],
 ['GIC','2026-12-16','Databricks의 AI 투자 라운드에 3개 주요 기관 참여','GIC, 테마섹, CPP Investments가 참여했습니다. 40억 달러는 전체 라운드 금액입니다.'],
 ['GIC','2026-12-14','영국 디지털은행 Monzo 후속투자','기존 주주 GIC가 추가 자금 조달에 참여했습니다. 발표에는 신주와 예정된 구주 거래가 포함됩니다.']
];
const tags=[
 [/continuation (?:fund|vehicle)|secondaries/i,'세컨더리·컨티뉴에이션 펀드'],
 [/financing facility|credit line|subscription line/i,'자금 조달'],
 [/private (?:debt|credit)|lending/i,'사모대출'],
 [/data cent(?:er|re)|chipmaker|artificial intelligence|\bAI\b/i,'AI·디지털 인프라'],
 [/energy|battery|renewable|wind farm|power grid/i,'에너지·전력'],
 [/real estate|retail|logistics|property|industrial park/i,'부동산'],
 [/infrastructure|transport/i,'인프라'],
 [/venture|series [A-Z]|funding round|raises? (?:US)?[$£€]/i,'기업 자금 조달'],
 [/fund\b|commitment|buyout/i,'펀드·사모투자'],
 [/portfolio|allocation|private markets/i,'포트폴리오 운용'],
 [/acquisition|acquir|merger|stake|invest|joint venture|partnership/i,'투자·파트너십']
];
const relevant=/invest|commits?|acqui|subscription line|financing facility|partnership|funding|raises? (?:US)?[$£€]|venture|allocation|co-invest|portfolio|strategic fund|to buy|to sell|stake|takes? private|joins? .+fund|lead[s]? .+vehicle/i;
const ignore=/award|appoint|retirement benefits|court|legal|conference|view[s]? expressed|ceo to|opening remarks|statement regarding|sports?|tennis|masters partnership|sponsorship|exhibition|management change|climate report|health plan/i;
function makeBrief(news,rows,focus,today){
 const cut=Date.parse(today)-13*86400000;
 const seen=new Set(),items=[];
 for(const n of [...news.items,...rows.filter(r=>r.auto).map(r=>({...r,title:r.name}))]){
  if(seen.has(n.url))continue;
  const tip=approved.find(a=>a[0]===n.lp&&a[1]===n.date&&
    ((a[0]==='ADIA'?(a[1].endsWith('22')?/primavera/i:/financing facility/i):a[1].endsWith('17')?/ramp/i:a[1].endsWith('16')?/databricks/i:/monzo/i).test(n.title)));
  const row=rows.find(r=>r.url===n.url&&r.lp===n.lp);
  const label=tags.find(t=>t[0].test(n.title))?.[1];
  if(!tip&&!row&&(!label||!relevant.test(n.title)||ignore.test(n.title)))continue;
  const subject=tip?.[2]||(row?row.name:label+' 관련 공시');
  const summary=tip?.[3]||(row?row.note:'제목 자동 분류 · '+n.title.slice(0,220));
  items.push({lp:n.lp,date:n.date,url:n.url,subject,summary,verified:Boolean(tip||row&&!row.auto),firstSeen:n.firstSeen||''});seen.add(n.url)
 }
 items.sort((a,b)=>b.date.localeCompare(a.date)||Number(b.verified)-Number(a.verified));
 const targets=items.filter(n=>focus.includes(n.lp)&&Date.parse(n.date)>=cut&&n.date<=today);
 return {alertItems:items,highlights:selectThree(targets)};
}
function selectThree(rows){
 const selected=[],lps=new Set(),titles=new Set();
 for(const diverse of [true,false])for(const row of rows){
  const key=row.verified?row.subject:row.summary;
  if(selected.length>=3||titles.has(key)||diverse&&lps.has(row.lp))continue
  selected.push(row);titles.add(key);lps.add(row.lp)
 }
 return selected;
}
function compose(rows,date,url){
 const e=x=>String(x).replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;');
 const pieces=rows.slice(0,3).map(r=>'<b>'+e(r.lp)+' · '+e(r.subject.slice(0,110))+'</b>\n'+e(r.summary.slice(0,255))+'\n<a href="'+e(r.url)+'">'+e(r.date)+' 원문</a>');
 return ['<b>글로벌 LP 브리핑</b>  '+e(date),...pieces,'<a href="'+e(url)+'">LP별 분기 동향 보기</a>'].join('\n\n')
}

return {makeBrief,selectThree}
})()


// digest
const digest=(()=>{
// A local formatter for already verified reports. No network, accounts or delivery.






const dashboard='https://seungminyang89-alt.github.io/brief-view/'
const day=86400000
const groups=[['market','시장 동향'],['coinvest','LP 공동투자'],['news','주요 소식']]
const check=(ok,reason)=>{if(!ok)throw new Error(reason)}
const md=s=>s.slice(5).replace('-','/')
const issueTitle=date=>'▷ 주간 글로벌 LP 동향 ('+md(date)+')'
const escape=s=>s.replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;')
const fold=s=>s.normalize('NFKC').toLowerCase().replace(/[^\p{L}\p{N}]/gu,'')
const kstDate=(now=Date.now())=>new Date(now+9*3600000).toISOString().slice(0,10)
function stamp(date){
  check(typeof date==='string'&&/^\d{4}-\d\d-\d\d$/.test(date),'YYYY-MM-DD 날짜가 필요합니다.')
  const t=Date.parse(date)
  check(Number.isFinite(t)&&new Date(t).toISOString().slice(0,10)===date,'유효하지 않은 날짜입니다.')
  return t
}
function sourceId(raw){
  let u
  try{u=new URL(raw)}catch{throw new Error('원문 URL 오류')}
  const host=u.hostname.toLowerCase().replace(/^www\./,'')
  // This is a local check, not proof that the URL or claim is correct.
  check(u.protocol==='https:'&&!u.username&&!u.password&&!u.port&&!isIP(host)&&
    /^[a-z0-9.-]+\.[a-z]{2,}$/.test(host)&&!host.split('.').some(x=>!x||x.startsWith('-')||x.endsWith('-'))&&
    !/(^|\.)(?:localhost|local|lan|home|corp|internal|invalid|onion|example|test|example\.(?:com|org|net)|github\.io|t\.me|telegram\.me|bit\.ly|tinyurl\.com)$/.test(host),'공개 HTTPS 원문 주소가 필요합니다.')
  let route
  try{route=decodeURIComponent(u.pathname)}catch{throw new Error('원문 URL 인코딩 오류')}
  const params=new URLSearchParams(u.search)
  for(const key of [...params.keys()])if(/^(?:utm_|fbclid|gclid|lang$|language$|action$)/i.test(key))params.delete(key)
  params.sort()
  return host+route.replace(/\/+$/,'').toLowerCase()+'?'+params.toString()
}
const sensitive=/(?:[a-f0-9]{48,}|\b(?:password|passwd|secret|bearer|access[_-]?token|api[_-]?key|token|signature|sig|key)\s*[:=]\s*\S|\b(?:ghp_|github_pat_|sk-)[a-z0-9_-]{16,}|\b\d{6,12}:[\w-]{30,}|-----BEGIN [A-Z ]*PRIVATE KEY)/i
function publicUrl(raw){
  check(typeof raw==='string'&&raw.length<=3900&&/^https:\/\/[a-z0-9.-]+\//i.test(raw)&&!/[\s\\#<>"@\p{C}]/u.test(raw)&&!/%(?:23|25|00|0a|0d|40)/i.test(raw),'URL에는 조각 주소, 사용자 정보, 공백을 넣지 마세요.')
  const id=sourceId(raw)
  const u=new URL(raw)
  const route=decodeURIComponent(u.pathname)
  check(!sensitive.test(raw)&&!sensitive.test(route)&&!/(?:^|\/)(?:access_token|token|auth|secret|password|api[_-]?key|signin|login|private|invite|redirect)(?:\/|$)/i.test(route)&&
    !/[:?#@\\\p{C}]/u.test(route)&&!/[A-Za-z\d_]{42,}/.test(route),'원문에 인증 정보 또는 비공개 경로가 포함될 수 있습니다.')
  for(const [k,v] of u.searchParams){
    check(/^(?:id|contentId|articleId|newsId|documentId|page|lang|language|no|seq|idx|articleNo|boardNo|action|p|itemId)$/i.test(k)&&
      /^[a-z0-9._-]{1,32}$/i.test(v)&&!sensitive.test(v)&&(!/^action$/i.test(k)||v==='download'),'불필요한 쿼리를 제거한 공개 원문 URL을 입력하세요.')
  }
  return id
}
function line(s){
  check(typeof s==='string'&&s.length&&s===s.trim()&&!/[\p{C}\u2028\u2029]/u.test(s),'빈 제목, 빈 요약 또는 여러 줄은 허용하지 않습니다.')
  check(!sensitive.test(s)&&!/(?:https?:|www\.|[a-z0-9]+\.(?:com|org|net|io)\/|[\w.+-]+@[\w.-]+\.|□|(?:^|\s)(?:TBD|TODO|Lorem ipsum|placeholder)(?:$|\s)|^(?:test|sample|dummy|example|예시|테스트|가상|미정|미입력|샘플)(?:$|[:\s]))/i.test(s),'제목과 요약에는 실제 기사 문구만 입력하세요.')
  return s
}
function validateItem(item,issued){
  check(item&&typeof item==='object'&&Object.keys(item).sort().join(',')==='date,en,kind,ko,url','기사 필드는 date, en, ko, url, kind입니다.')
  const {date,url,kind}=item
  check(groups.some(([k])=>k===kind),'종류는 market, coinvest, news 중 하나입니다.')
  const age=stamp(issued)-stamp(date)
  check(age>=0&&age<7*day,'발표일이 발행일 포함 최근 7일을 벗어납니다.')
  const en=line(item.en), ko=line(item.ko).replace(/(?:계속\s*투자\s*(?:펀드|기구)|컨티뉴에이션\s*(?:기구|펀드))/g,'컨티뉴에이션 펀드')
  check(/[a-z]/i.test(en)&&!/[가-힣]/.test(en)&&/[가-힣]/.test(ko),'영문 제목과 한국어 요약을 확인하세요.')
  check(!/\bcontinuation (?:fund|vehicle)s?\b/i.test(en)||ko.includes('컨티뉴에이션 펀드'),'한국어 요약에 컨티뉴에이션 펀드 표기를 사용하세요.')
  publicUrl(url)
  return {date,en,ko,url,kind}
}
function articleList(input,issued,history){
  stamp(issued)
  check(input&&Object.keys(input).join(',')==='items'&&Array.isArray(input.items)&&input.items.length,'검증된 기사가 없습니다. 빈 소식은 전송하지 않습니다.')
  const seen=new Set()
  function add({url,en,ko},current){
    const ids=['u:'+sourceId(url)]
    if(en)ids.push('e:'+fold(en))
    if(ko)ids.push('k:'+fold(ko))
    if(current)check(!ids.some(x=>seen.has(x)),'현 발행분 또는 최근 발송 이력과 중복된 기사입니다.')
    ids.forEach(x=>seen.add(x))
  }
  for(const record of history){
    const age=stamp(issued)-stamp(record.issued)
    if(age<0||age>30*day)continue
    check(age!==0,'이 날짜의 발송 내역이 이미 있습니다.')
    check(Array.isArray(record.items)&&record.items.length,'발송 이력을 읽을 수 없습니다.')
    record.items.forEach(r=>add(r,false))
  }
  const items=input.items.map((x,i)=>{
    try{const r=validateItem(x,issued);add(r,true);return r}
    catch(error){throw new Error((i+1)+'번째 기사 오류. '+error.message)}
  })
  return items.sort((a,b)=>groups.findIndex(([k])=>k===a.kind)-groups.findIndex(([k])=>k===b.kind)||b.date.localeCompare(a.date))
}
function prepare(input,issued=kstDate(),history=[]){
  const items=articleList(input,issued,history)
  const heading=issueTitle(issued)
  const link='글로벌 LP 투자 동향 대시보드 바로가기 ↗'
  const intro='ADIA·GIC·CalPERS 등 주요 LP 11곳의 분기별 출자·투자 사례를 로그인 없이 비교해 보세요.'
  const plain=[heading,'📊 '+link+'\n'+dashboard+'\n'+intro]
  const html=['<b>'+heading+'</b>','📊 <a href="'+dashboard+'"><b>'+link+'</b></a><br>'+intro]
  for(const [kind,label] of groups){
    const rows=items.filter(x=>x.kind===kind)
    if(!rows.length)continue
    const dates=rows.map(x=>x.date).sort()
    const range=dates[0]===dates.at(-1)?md(dates[0]):md(dates[0])+'–'+md(dates.at(-1))
    const section=label+' '+rows.length+'건 | '+range+' 발표·보도 기준'
    plain.push(section)
    html.push('<b>'+section+'</b>')
    for(const {en,ko,url} of rows){
      const lines=['□ '+en,ko,url]
      plain.push(lines.join('\n'))
      html.push(lines.map(escape).join('<br>'))
    }
  }
  const result={plain:plain.join('\n\n'),html:html.join('<br><br>'),urls:[dashboard,...items.map(x=>x.url)]}
  check(result.plain.length<=3900,'3,900자를 초과합니다. 원문을 검토하고 기사 수나 문장 길이를 조정하세요.')
  return result
}

return {prepare,dashboard,kstDate,issueTitle,validateItem,escape,md}
})()

// KST calendar dates. A weekly issue covers seven completed calendar days,
// even when a delayed job has to pick it up on the next run.
const weeklyDay=1, activated='2026-12-30'
function weekEnding(today){
 return shift(today,-1-(new Date(today).getUTCDay()-weeklyDay+7)%7)
}
function pendingWeek(today,ledger){
 const end=weekEnding(today)
 return shift(end,1)>=activated&&!ledger.some(r=>r.weekEnding===end)?end:null
}
function eventKeys(x){
 const text=x.en.toLowerCase()
 const names=['primavera','fiera capital','tractian','digital realty','harrison street','greystar','databricks','aikido security','investa','cary group','canaccord genuity','adhi karya','efishery','capitaland investment']
 const key=names.find(s=>text.includes(s))
 const omit=new Set('with from will fund funds equity billion million capital pension investment investments private announces investors assets partnership asset management venture finance joint global stake deal plans canada infrastructure group portfolio real estate'.split(' '))
 const terms=[...new Set(text.match(/[a-z0-9]{4,}/g)||[])].filter(s=>!omit.has(s)).sort()
 return [...(key?[hash('subject '+key)]:[]),...(terms.length>=3?[hash('terms '+terms.join(' '))]:[])]
}
const sectionLabels={market:'시장 동향',coinvest:'LP 공동투자',news:'주요 LP 소식'}
const supporting=new Set(['EIB','FMO','Norfund'])
const media=new Set(specialist.sources.map(x=>x.lp))
function weeklySection(r,from){
 if(r.caseStudy)return '공동투자 사례 복기'
 const old=r.date<from
 return supporting.has(r.lp)?(old?'이전 개발금융 동향':'개발금융 동향'):old?'이전 발표 중 추가 선별':sectionLabels[r.kind]
}
function renderWeek(q){
 const {today,weekEnding:end,items}=q,start=shift(end,-6)
 assert.equal(weekEnding(today),end)
 assert(items.length&&items.length<=14)
 assert.equal(unique(items).length,items.length)
 const title=digest.issueTitle(today),link='글로벌 LP 투자 동향 대시보드 바로가기 ↗'
 const main=items.filter(x=>x.date>=start&&!x.caseStudy)
 const period=start+' ~ '+end+' 발표·보도 기준'
 const extra=items.length-main.length
 const line=period+(main.length?' · 주간 '+main.length+'건':'')+(extra?' · 별도 참고 '+extra+'건':'')
 const plain=[title,'📊 '+link+'\n'+digest.dashboard,line]
 const html=['<b>'+title+'</b>','📊 <a href="'+digest.dashboard+'"><b>'+link+'</b></a>',line]
 let previous=''
 for(const r of items){
  assert(r.date<=end&&(r.caseStudy||r.date>=shift(end,-27)))
  const {en,ko,url}=digest.validateItem(article(r),r.date)
  const label=weeklySection(r,start)
  if(previous!==label){plain.push(label);html.push('<b>'+label+'</b>');previous=label}
  const date=r.date<start?r.date.replaceAll('-','.') :digest.md(r.date)
  const lines=['□ '+en,ko+' ('+date+')',url]
  plain.push(lines.join('\n'))
  html.push(lines.map(digest.escape).join('<br>'))
 }
 const result={plain:plain.join('\n\n'),html:html.join('<br><br>')}
 assert(result.plain.length<=3900)
 return result
}
function weeklySelection(d,today,end,ledger){
 const start=shift(end,-6)
 // Daily trials and weekly recaps have different purposes. The complete
 // week is eligible, including stories already seen in the daily trial.
 const past=ledger.filter(x=>x.weekEnding&&x.weekEnding<end).flatMap(x=>x.keys)
 if(d.previousBrief)past.push(...d.previousBrief.flatMap(identity))
 if(d.weekly.to<start)past.push(...d.weekly.items.flatMap(identity))
 const candidates=d.pulseArchive.filter(r=>r.date<=end&&r.date>=shift(end,-27))
 const primary=r=>Number(supporting.has(r.lp))
 const order=(a,b)=>primary(a)-primary(b)||priority(a,b)
 const latest=unique(candidates.filter(r=>r.date>=start).sort(order),past)
 const previous=unique(candidates.filter(r=>r.date<start)
    .sort((a,b)=>primary(a)-primary(b)||b.date.localeCompare(a.date)||priority(a,b)),
    [...past,...latest.flatMap(identity),...ledger.flatMap(x=>x.keys)])
 const items=[]
 function take(r){
  if(items.length>=14)return
  try{renderWeek({today,weekEnding:end,items:[...items,r]});items.push(r)}catch{}
 }
 for(const r of latest)take(r)
 for(const r of previous){if(items.length>=10)break;take(r)}
 // If every feed fails or all eligible releases are exhausted, put a
 // dated, cited co-investment case in the issue, never new-date old news.
 if(!items.length){
  const cases=d.joint.filter(x=>x.basis==='발표일'&&x.date<start&&x.urls.length&&/^[a-z0-9 .-]+$/i.test(x.name))
    .map(x=>({lp:x.participants.join(' · '),source:'투자 발표',area:'공동투자',caseStudy:true,
      en:x.participants.join(' and ')+' | '+x.name,ko:x.partners+' — '+x.summary,
      kind:'coinvest',date:x.date,url:x.urls[0]}))
  const offset=Math.abs(Math.floor(Date.parse(end)/(7*day)))%Math.max(cases.length,1)
  const cycle=cases.slice(offset).concat(cases.slice(0,offset))
  for(const r of [...unique(cycle,past),...cycle]){if(items.length)break;take(r)}
 }
 assert(items.length,'No verified case for weekly edition')
 return items
}
function weeklyView(d,today,ledger){
 const end=weekEnding(today),start=shift(end,-6)
 if(d.weekly.to===end&&d.weekly.edition&&ledger.some(x=>x.weekEnding===end))return d.weekly.edition
 if(shift(end,1)<activated||d.weekly.to>end)return null
 const edition=weeklySelection(d,today,end,ledger)
 const rendered=renderWeek({today,weekEnding:end,items:edition})
 const items=edition.map(r=>({...r,title:r.en,note:r.ko,area:r.area||d.institutions[r.lp]?.[0]||'글로벌',
   source:r.source||r.lp,group:weeklySection(r,start)}))
 const n=items.filter(r=>r.date>=start).length
 const intro=(n?'해당 주의 발표·보도 '+n+'건을 선별했습니다. ':'')+
  (n<items.length?'이전 자료는 원래 날짜와 함께 참고로 구분했습니다.':'원문에서 발표일과 투자 단계를 확인할 수 있습니다.')
 const message=[digest.issueTitle(today),...rendered.plain.split('\n\n').slice(2)].join('\n\n')
 if(!d.weekly.edition)d.previousBrief=d.weekly.items.map(article)
 if(d.previousBrief)d.previousBrief=d.previousBrief.filter(x=>x.date>=shift(end,-27))
 d.weekly={from:start,to:end,issued:today,headline:items[0].ko,intro,items,groups:[...new Set(items.map(x=>x.group))],message,edition}
 return edition
}
function composeIssue(q){
 if(q.weekEnding)return renderWeek(q)
 return digest.prepare({items:q.items},q.today)
}

const day=86400000, shift=(d,k)=>new Date(Date.parse(d)+day*k).toISOString().slice(0,10)
const read=f=>fs.readFileSync(f,'utf8')
const hash=t=>createHash('sha256').update(t).digest('hex')
const dataRx=/(<script id="dataset" type="application\/json">)([^<]+)<\/script>/
const dateNow=()=>digest.kstDate()
const safeJson=o=>JSON.stringify(o).replaceAll('<','\\u003c').replaceAll('>','\\u003e').replaceAll('&','\\u0026')
const orgs={
 'PSP Investments':['캐나다','연기금','캐나다 공공부문연금투자위원회'],
 'La Caisse':['캐나다','연기금','퀘벡주 예탁투자공사'],
 'NZ Super Fund':['뉴질랜드','국부펀드','뉴질랜드 슈퍼펀드'],
 'TAI':['글로벌','연구기관','Thinking Ahead Institute'],
 'IFSWF':['글로벌','국제기구','국제국부펀드포럼']
}
const newSources=[...larger.sources,...partners.sources,...specialist.sources]
const origins=new Map([...press.sources,...lists.sources,...newSources,{lp:'EIF',url:'https://www.eif.org/'}].map(s=>[s.lp,new URL(s.url).origin]))
const fold=s=>s.normalize('NFKC').toLowerCase().replace(/[^\p{L}\p{N}]/gu,'')
function good(x,today){
 try{
  const u=new URL(x.url)
  return origins.get(x.lp)===u.origin&&!u.username&&!u.password&&!u.hash&&!u.port&&u.pathname.length>1&&
   !/[\s\\<>@"\p{C}]|(?:token|secret|auth|key|pass)=/iu.test(x.url)&&x.url.length<650&&
   x.title.length>=8&&x.title.length<=340&&!/[\p{C}]|https?:|@|<[a-z/]/iu.test(x.title)&&
   shift(x.date,0)===x.date&&x.date<=today
 }catch{return false}
}
async function evidence(row){
 const res=await fetch(row.url,{redirect:'error',signal:AbortSignal.timeout(12500),headers:{Accept:'text/html'}})
 if(!res.ok||!(res.headers.get('content-type')||'').includes('text/html'))return ''
 const parts=[];let size=0
 for await(const p of res.body){size+=p.byteLength;if(size>5e6)return '';parts.push(p)}
 const body=Buffer.concat(parts).toString('utf8').replace(/<(script|style|nav|footer|noscript)\b[^>]*>[\s\S]*?<\/\1\s*>/gi,' ').replace(/<[^>]+>|&\w+;|&#\d+;/g,' ').replace(/\s+/g,' ')
 const words=[...new Set(row.title.toLowerCase().match(/[a-z0-9]{4,}/g)||[])]
 if(words.length<2||words.filter(w=>body.toLowerCase().includes(w)).length<words.length*.65)return ''
 return body.slice(0,45000)
}
function identity(x){
 return [hash(x.url.split('#')[0].replace(/\/$/,'').toLowerCase()),hash(fold(x.en)),hash(fold(x.ko)),...eventKeys(x)]
}
const article=({date,en,ko,url,kind})=>({date,en,ko,url,kind})
function single(x,today){
 try{digest.prepare({items:[article(x)]},today);return true}catch{return false}
}
function unique(rows,blocked=[]){
 const seen=new Set(blocked)
 return rows.filter(r=>{const keys=identity(r);if(keys.some(k=>seen.has(k)))return false;keys.forEach(k=>seen.add(k));return true})
}
function chosen(rows,dayKey,blocked){
 const items=[]
 for(const r of unique(rows,blocked)){
  if(items.length===14)break
  try{digest.prepare({items:[...items,article(r)]},dayKey);items.push(article(r))}catch{}
 }
 return items
}
function priority(a,b){
 const order={market:0,coinvest:1,news:2}
 return order[a.kind]-order[b.kind]||b.date.localeCompare(a.date)||a.url.localeCompare(b.url)
}
const history=()=>fs.existsSync('ledger.json')?JSON.parse(read('ledger.json')):[]
async function refresh(){
 const today=dateNow(),page=read('index.html'),d=JSON.parse(page.match(dataRx)[2])
 assert(d.today<=today)
 const prev=d.news
 const [core,more,fund,...additional]=await Promise.all([press.update(prev,undefined,today),lists.extra(today),funds.collectFunds(),
   ...[larger,partners,specialist].map(src=>src.collect(today).catch(()=>({items:[],checks:src.sources.map(s=>({lp:s.lp,ok:false,count:0}))})))])
 const now=new Date(Date.now()).toISOString()
 const additionalByUrl=new Map(additional.flatMap(x=>x.items).map(r=>[r.url,r]))
 const map=new Map(prev.items.filter(r=>good(r,today)&&r.date>=shift(today,-400)).map(r=>[r.url,r]))
 for(const r of [...core.items,...more.items,...additionalByUrl.values()]){
  if(!good(r,today)||r.date<shift(today,-400))continue
  map.set(r.url,{lp:r.lp,title:r.title,url:r.url,date:r.date,firstSeen:map.get(r.url)?.firstSeen||now})
 }
 for(const s of lists.sources)if(orgs[s.lp])d.institutions[s.lp]=[...orgs[s.lp],s.url]
 for(const s of newSources)d.institutions[s.lp]=[...(s.meta||['글로벌','전문 매체',s.lp]),s.url.split('?')[0]]
 const items=[...map.values()].sort((a,b)=>b.date.localeCompare(a.date))
 const checks=core.checks.concat([more,...additional].flatMap(group=>group.checks).map(c=>({...c,media:media.has(c.lp),checked:now,lastSuccess:c.ok?now:prev.checks.find(p=>p.lp===c.lp)?.lastSuccess||null})))
 const ok=checks.filter(s=>s.ok)
 console.log('Source lists',ok.length,'of',checks.length,'EIF',fund.ok,'unavailable:',checks.filter(c=>!c.ok).map(c=>c.lp).join(', '))
 if(!ok.length&&!fund.ok)console.log('Source outage: using only dated material already verified')
 d.news={items,checks}
 d.today=today
 for(const r of fund.ok?fund.rows:[]){
  if(r.lp==='EIF'&&r.date<=today&&r.amount>0&&r.currency==='EUR'&&!d.rows.some(x=>x.url===r.url||x.lp===r.lp&&x.name===r.name&&x.date===r.date))d.rows.push(r)
 }
 d.fundStatus={lp:'EIF',checked:fund.checked,ok:fund.ok,count:fund.count,lastSuccess:fund.ok?fund.checked:d.fundStatus?.lastSuccess||null}
 // Collect beyond the latest week. Previously verified items retain their original dates.
 const pool=items.filter(r=>r.date>=shift(today,-34)&&ok.some(s=>s.lp===r.lp)).slice(0,160)
 const archive=new Map((d.pulseArchive||[]).filter(x=>x.date>=shift(today,-35)&&x.date<=today&&single(x,x.date)).map(x=>[x.url,x]))
 for(const r of reviewed.rows)if(r.date<=today&&r.date>=shift(today,-35)&&single(r,r.date))archive.set(r.url,r)
 for(const r of fund.ok?fund.rows:[]){
  if(r.date<shift(today,-34)||r.date>today||!r.auto||r.lp!=='EIF'||r.currency!=='EUR'||!(r.amount>0))continue
  const x={lp:r.lp,url:r.url,date:r.date,kind:'news',en:'EIF Commits €'+r.amount+' Million to '+r.name,ko:'EIF, '+r.name+'에 €'+r.amount+'mn 출자 약정'}
  if(single(x,x.date))archive.set(x.url,x)
 }
 for(let i=0;i<pool.length;i+=6)await Promise.all(pool.slice(i,i+6).map(async r=>{
  if(archive.has(r.url))return
  const body=await evidence(r).catch(()=>'')
  if(!body)return
  const prevetted=additionalByUrl.get(r.url)
  const info=prevetted?.ko?article(prevetted):summary.describe(r,body)
  if(!info)return
  const x={lp:r.lp,url:r.url,date:r.date,...info}
  if(single(x,x.date))archive.set(x.url,x)
 }))
 d.pulseArchive=[...archive.values()].sort(priority)
 d.newsPulse=unique(d.pulseArchive.filter(r=>r.date>=shift(today,-6)&&r.date>='2026-12-28'&&!supporting.has(r.lp)))
 d.pending=deals.classify(d.news,d.rows)
 const focus=Object.values(d.coverage).flat()
 Object.assign(d,brief.makeBrief(d.news,d.rows,focus,today))
 for(const r of reviewed.rows){
  if(r.date>today||r.date<shift(today,-35))continue
  d.institutions[r.source]=[r.area,'원문 출처',r.source,r.url]
  if(!d.news.items.some(x=>x.url===r.url))d.news.items.push({lp:r.source,url:r.url,date:r.date,title:r.en,firstSeen:now})
 }
 d.news.items.sort((a,b)=>b.date.localeCompare(a.date))
 for(const x of d.newsPulse){
  if(d.alertItems.some(a=>a.url===x.url))continue
  d.alertItems.push({lp:x.lp,date:x.date,url:x.url,subject:x.en,summary:x.ko,verified:false})
 }
 d.highlights=brief.selectThree([...d.newsPulse.map(x=>({lp:x.lp,date:x.date,url:x.url,subject:x.en,summary:x.ko,verified:!!x.source})),...d.highlights])
 d.common=market.commonDeals(d,today)
 d.joint=market.jointCases(d)
 d.reports=market.reportCards(d.reports,today)
 d.weekly.message=d.weekly.message.replace(/^[^\r\n]+/,digest.issueTitle(d.weekly.issued))
 const ledger=history().filter(x=>x.date>=shift(today,-62))
 const week=pendingWeek(today,ledger)
 const edition=weeklyView(d,today,ledger)
 const recent=ledger.flatMap(x=>x.keys)
 const selection=ledger.some(x=>x.date===today)?[]:week?edition:chosen(d.newsPulse,today,recent)
 const next=page.replace(dataRx,(_,tag)=>tag+safeJson(d)+'</script>')
   .replace('공식 발표 목록과 발행기관의 배포 자료를 확인합니다.','기관의 공식 자료와 투자 전문 매체의 공개 보도를 확인합니다. 보도는 보도일을 기준으로 하며 거래 통계에는 합산하지 않습니다.')
   .replace("c.lp==='EIF'?'약정 추출':'공시 목록'","c.lp==='EIF'?'약정 추출':c.media?'보도 목록':'공시 목록'")
   .replace('>공시 목록</button>','>공시·보도</button>')
   .replace("news:'기관 공시 목록'","news:'기관 공시·보도 목록'")
   .replace('주요 공시 브리핑','주요 공시·보도 브리핑')
   .replace('최근 14일 공시 중','최근 14일 공시·보도 중')
   .replace('공시 목록 기간','공시·보도 기간')
   .replaceAll('공시 제목','공시·보도 제목')
   .replace('전체 공시 보기','전체 공시·보도 보기')
   .replace('투자 관련 공시만 보기','투자 관련 공시·보도만 보기')
   .replace("'일반 공시'","'일반 공시·보도'")
   .replace("해당 기간 주요 소식　'+w.items.length+'건","주간 소식　'+w.items.filter(x=>x.date>=w.from).length+'건'+(w.items.some(x=>x.date<w.from)?'　·　별도 참고 '+w.items.filter(x=>x.date<w.from).length+'건':'')+'")
   .replace("script-src 'sha256-ahq9iDrgiJ1prW43Qi0HmTuFLXOu+F2O35w0KSXAzH8='","script-src 'sha256-jDy4I12r2IH3nRB3FoeHUK0ze88qvFjebvC08ksLxxE='")
 const scripts=[...next.matchAll(/<script>([\s\S]*?)<\/script>/g)]
 assert.equal(scripts.length,1)
 const codeDigest=createHash('sha256').update(scripts[0][1].replace(/\r\n/g,'\n')).digest('base64')
 assert(next.includes("script-src 'sha256-"+codeDigest+"'"),'Page script no longer matches its approved content policy')
 assert(JSON.parse(next.match(dataRx)[2]).today===today)
 assert(!/brief-view\/#|[0-9]{7,}:[A-Za-z0-9_-]{30,}|[a-z]:\\Users\\|ghp_|github_pat_|-----BEGIN|[a-z\d_.+-]+@[\w.-]+\.[a-z]{2,}/i.test(next))
 assert(next.includes(digest.dashboard)&&next.includes('Content-Security-Policy'))
 fs.mkdirSync('public',{recursive:true})
 for(const file of ['index.html','public/index.html'])fs.writeFileSync(file,next)
 fs.writeFileSync('.issue.json',JSON.stringify({today,weekEnding:week,items:selection}))
 console.log('Published-source inventory',items.length,'available newsletter items',selection.length,'confirmed cases as of',d.asOf)
}
const deadline=date=>Date.parse(date+'T08:00:00+09:00')
async function hold(until){
 const left=until-Date.now()
 if(left>0){assert(left<40*60*1000);await wait(left)}
}
async function verify(){
 const expected=read('index.html').replace(/\r\n/g,'\n')
 for(let i=0;i<12;i++){
  try{
   const u=new URL(digest.dashboard)
   if(i)u.searchParams.set('v',hash(expected).slice(0,12))
   const res=await fetch(u,{headers:{'Cache-Control':'no-cache'},cache:'no-store',redirect:'error',signal:AbortSignal.timeout(8500)})
   if(res.ok&&(await res.text()).replace(/\r\n/g,'\n')===expected){console.log('Public page verified');return}
  }catch{}
  await wait(4000)
 }
 throw Error('Published page unavailable or old')
}
function issue(){
 const q=JSON.parse(read('.issue.json'))
 assert(q.today===dateNow()&&Array.isArray(q.items))
 return q
}
function output(k,v){fs.appendFileSync(process.env.GITHUB_OUTPUT,k+'='+v+'\n')}
function gate(){
 const today=dateNow(),now=Date.now()
 const scheduled=process.env.GITHUB_EVENT_NAME==='schedule'
 const inTime=now>=deadline(today)-40*60000&&now<deadline(today)+(pendingWeek(today,history())?6:1)*3600000
 const d=JSON.parse(read('index.html').match(dataRx)[2])
 const complete=fs.existsSync('published.json')&&JSON.parse(read('published.json')).day===today&&d.today===today
 const run=!scheduled||inTime&&!complete&&!history().some(l=>l.date===today)
 output('run',run?'true':'false')
 console.log(run?'Ready for publication':'Outside slot or already processed')
}
function claim(){
 const q=issue(),{today,items}=q,ledger=history().filter(x=>x.date>=shift(today,-62))
 assert(process.env.GITHUB_EVENT_NAME==='schedule'&&process.env.GITHUB_REF==='refs/heads/main')
 assert.equal(q.weekEnding||null,pendingWeek(today,ledger))
 fs.writeFileSync('published.json',JSON.stringify({day:today})+'\n')
 if(!items.length&&!q.weekEnding){output('send','false');console.log('No new daily trial items. Weekly edition unaffected.');return}
 assert(!ledger.some(h=>h.date===today))
 composeIssue(q)
 ledger.push({date:today,weekEnding:q.weekEnding||null,keys:[...new Set(items.flatMap(identity))]})
 fs.writeFileSync('ledger.json',JSON.stringify(ledger,null,2)+'\n')
 output('send','true')
}
// Never log request URLs, replies, secret values, identities or third-party exception messages.
async function deliver(action){
 const key=process.env.LP_BOT_TOKEN||'',owner=process.env.LP_OWNER_CHAT_ID||''
 assert(/^\d{6,15}:[\w-]{32,}$/.test(key)&&/^[1-9]\d{4,14}$/.test(owner))
 const api=async(method,payload)=>{
  const response=await fetch('https://api.telegram.org/bot'+key+'/'+method,{method:'POST',headers:{'content-type':'application/json'},body:JSON.stringify(payload),redirect:'error',signal:AbortSignal.timeout(15000)})
  const result=await response.json()
  if(!response.ok||!result.ok)throw Error('Telegram API rejected request')
  return result.result
 }
 const bot=await api('getMe',{})
 assert(bot.is_bot&&bot.username.toLowerCase()==='globallp_desk_5602719_bot')
 const chat=await api('getChat',{chat_id:owner})
 assert(chat.type==='private'&&String(chat.id)===owner)
 if(action==='check'){console.log('Private recipient and sender validated. No test message sent.');return}
 assert(action==='send'&&process.env.GITHUB_EVENT_NAME==='schedule'&&process.env.GITHUB_REF==='refs/heads/main')
 const q=issue(),{today,items}=q
 const record=history().find(x=>x.date===today)
 assert(record&&items.length&&items.flatMap(identity).every(k=>record.keys.includes(k)))
 assert.equal(q.weekEnding||null,record.weekEnding)
 const msg=composeIssue(q)
 await hold(deadline(today))
 assert(Date.now()>=deadline(today)&&Date.now()<deadline(today)+(q.weekEnding?6:1)*3600000)
 const sent=await api('sendMessage',{chat_id:owner,text:msg.html.replaceAll('<br>','\n'),parse_mode:'HTML',link_preview_options:{is_disabled:true}})
 assert(String(sent.chat.id)===owner&&sent.chat.type==='private'&&sent.message_id>0&&sent.entities.some(e=>e.url===digest.dashboard))
 console.log(q.weekEnding?'Weekly delivery confirmed':'Daily trial confirmed',today,items.length)
}
function test(){
 const x={date:'2026-12-29',en:'Private market co-investments',ko:'기관투자자 공동투자 동향',url:'https://www.gic.com.sg/newsroom/fixture/',kind:'news'}
 const msg=digest.prepare({items:[x]},x.date)
 assert(msg.html.includes(digest.dashboard)&&!msg.html.includes('#'))
 assert.equal(chosen([x,x],x.date,[]).length,1)
 assert.equal(chosen([x],x.date,identity(x)).length,0)
 assert.equal(chosen([x],'2027-01-05',[]).length,0)
 assert.equal(new Date(deadline('2026-12-30')).toISOString(),'2026-12-29T23:00:00.000Z')
 console.log('Formatting, duplicate, freshness and clock checks passed')
}
const commands={refresh,verify,gate,claim,test,check:()=>deliver('check'),send:()=>deliver('send')}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const action=process.argv[2]
 try{assert(Object.hasOwn(commands,action));await commands[action]()}
 catch(e){console.error('Failed stage:',action,'Check configuration and availability.');if(!['check','send'].includes(action))console.error(e.name,String(e.stack).split('\n').find(l=>l.includes('daily.mjs'))?.slice(-96));process.exitCode=1}
}
