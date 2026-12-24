/**
 * What a translated page runs in the browser, before its first paint: scripts/build_i18n.mjs writes this function and one
 * language's sentences into one static file. Not a module, no imports. TAG: "fr"; D: sentence mark -> translation (a text, or
 * {one, other} chosen by the number {n}); G: sentence mark -> its elements in the English order ("b a1 a2"), for those that have some.
 * Only text and whole elements that are already on the page are moved: nothing here is ever read as HTML.
 */
export function i18nClient(TAG, CODE, D, G) {
  var doc = document, root = doc.documentElement;
  var SEL = "[data-t],[data-ta],[data-tl],[data-e],[data-n],[data-ago],[data-d],a[href^='/p/']";
  var nf = new Intl.NumberFormat(TAG), pr = new Intl.PluralRules(TAG), rt = new Intl.RelativeTimeFormat(TAG, { style: "short" });
  var done = new WeakMap(), waiting = new Set(), lastTitle = "", asked = false;
  root.lang = TAG;
  root.setAttribute("data-lang", CODE);

  function id(s) {
    for (var h = 2166136261, i = 0; i < s.length; i++) h = Math.imul(h ^ s.charCodeAt(i), 16777619) >>> 0;
    return h.toString(36);
  }
  function has(o, k) { return Object.prototype.hasOwnProperty.call(o, k); }
  function pick(v, vars) { return typeof v === "string" ? v : v[pr.select(Number(vars.n))] || v.other; }
  function fill(s, vars) {
    return s.replace(/\{(\w+)\}/g, function (all, k) { return !has(vars, k) ? all : typeof vars[k] === "number" ? nf.format(vars[k]) : text(k, vars[k]); });
  }
  // A value that is not a number: its name says what it is (lib/i18n.ts en()).
  function text(k, x) {
    if (/^day/.test(k) && /^\d{4}-\d\d-\d\d$/.test(x)) return new Date(x).toLocaleDateString(TAG, { day: "numeric", month: "long", timeZone: "UTC" });
    if (/^dur/.test(k)) return x.replace(/(\d+) (minute|hour|day|min|h|d)s?(?![a-z])/g, function (all, n, u) {
      var short = { min: "minute", h: "hour", d: "day" }[u];
      return new Intl.NumberFormat(TAG, { style: "unit", unit: short || u, unitDisplay: short ? "short" : "long" }).format(n);
    });
    if (/^country/.test(k)) return new Intl.DisplayNames(TAG, { type: "region" }).of(x);
    if (/^list/.test(k)) return new Intl.ListFormat(TAG).format(x.split(/, | and /)).replace(/(\w)([\u4e00-\u9fff])/g, "$1 $2").replace(/([\u4e00-\u9fff])(\w)/g, "$1 $2");
    return /^word/.test(k) && typeof D[id(x)] === "string" && has(D, id(x)) ? D[id(x)] : x;
  }
  function put(el, s) { if (el.textContent !== s) el.textContent = s; }

  // The elements of the English sentence, in the places the translation gives them.
  function rich(el, s, vars, names) {
    var els = Array.prototype.slice.call(el.querySelectorAll("*")), by = {}, i;
    if (els.length !== names.length) return;
    for (i = 0; i < names.length; i++) by[names[i]] = els[i];
    var frag = doc.createDocumentFragment(), stack = [frag];
    for (i = 0; i < els.length; i++) els[i].textContent = "";
    s.split(/(<\/?[a-z]+\d*>)/).forEach(function (part) {
      var m = /^<(\/?)([a-z]+\d*)>$/.exec(part), top = stack[stack.length - 1];
      if (!m) { if (part) top.appendChild(doc.createTextNode(fill(part, vars))); }
      else if (m[1]) stack.pop();
      else { top.appendChild(by[m[2]]); if (m[2].slice(0, 2) !== "br") stack.push(by[m[2]]); }
    });
    el.textContent = "";
    el.appendChild(frag);
  }

  // Several sentences in one element (trs() of lib/i18n.ts), each with its own elements and values: {n_1} and <b001> are those of the second.
  function known(k) { return k.split(" ").every(function (x) { return has(D, x); }); }
  function several(el, k, vars) {
    var names = [];
    rich(el, k.split(" ").map(function (x, i) {
      if (has(G, x)) G[x].split(" ").forEach(function (t) { names.push(t + "00" + i); });
      return pick(D[x], { n: vars["n_" + i] }).replace(/\{(\w+)\}/g, "{$1_" + i + "}").replace(/<(\/?[a-z]+\d*)>/g, "<$100" + i + ">");
    }).join(CODE === "zh" ? "" : " "), vars, names);
  }

  // The texts of an element that also holds other elements (texts() of lib/i18n.ts): they change where they stand, nothing moves.
  function own(el, ids, vars) {
    for (var n = el.firstChild, i = 0, s; n && i < ids.length; n = n.nextSibling) if (n.nodeType === 3 && /\p{L}/u.test(n.nodeValue)) {
      if (has(D, ids[i])) {
        s = /^[\s·]*/.exec(n.nodeValue)[0] + fill(pick(D[ids[i]], vars), vars) + /\s*$/.exec(n.nodeValue)[0];
        if (n.nodeValue !== s) n.nodeValue = s;
      }
      i++;
    }
  }

  // Read whole: while the page is still arriving, an element is complete once something follows it.
  function whole(el) {
    if (doc.readyState !== "loading") return true;
    for (var e = el; e && e !== doc.body; e = e.parentElement) if (e.nextSibling) return true;
    return false;
  }

  function apply(el) {
    if (!whole(el)) { waiting.add(el); return; }
    var k = el.getAttribute("data-t"), a = el.getAttribute("data-ta"), l = el.getAttribute("data-tl"), v = el.getAttribute("data-v"), vars = v ? JSON.parse(v) : {}, was = done.get(el), m, t;
    if (k && known(k)) {
      if (has(G, k) || !has(D, k)) {
        if (!was || was.s !== k + v || was.f !== el.firstChild) {
          if (has(G, k)) rich(el, pick(D[k], vars), vars, G[k].split(" ")); else several(el, k, vars);
          done.set(el, { s: k + v, f: el.firstChild });
        }
      } else put(el, fill(pick(D[k], vars), vars));
    } else if (!k && a === null && el.tagName === "A") {
      el.lang = "en"; // a link to a problem: its title stays as it was written
    }
    if (l !== null) own(el, l.split(" "), vars);
    if (el.hasAttribute("data-e")) el.lang = "en";
    else if (k && known(k) && el.parentElement && el.parentElement.closest("[data-e]")) el.lang = TAG;
    if (a) a.split(";").forEach(function (one) {
      var p = one.split(":"), s;
      if (has(D, p[1]) && el.getAttribute(p[0]) !== (s = fill(pick(D[p[1]], vars), vars))) el.setAttribute(p[0], s);
    });
    if (el.hasAttribute("data-n") || el.hasAttribute("data-ago")) {
      t = el.textContent;
      if (was && was.o === t) return;
      if (el.hasAttribute("data-n")) { if (/^\d[\d,]*$/.test(t)) t = nf.format(Number(t.replace(/,/g, ""))); }
      else if ((m = /^(\d+) (min|h|d) ago$/.exec(t))) t = rt.format(-m[1], { min: "minute", h: "hour", d: "day" }[m[2]]);
      else if (has(D, id(t))) t = D[id(t)];
      put(el, t);
      done.set(el, { o: t });
    }
    if ((m = /^(\d{4}-\d\d-\d\d)(y?)$/.exec(el.getAttribute("data-d") || "")))
      put(el, new Date(m[1]).toLocaleDateString(TAG, { day: "numeric", month: "short", year: m[2] ? "numeric" : undefined, timeZone: "UTC" }));
  }
  // One sentence that cannot be shown must not stop the others.
  function safe(el) { try { apply(el); } catch (e) { /* stays in English */ } }
  function scan(n) {
    if (n.nodeType !== 1) return;
    if (n.matches(SEL)) safe(n);
    for (var l = n.querySelectorAll(SEL), i = 0; i < l.length; i++) safe(l[i]);
  }

  // The tab's title ("About · Left to Solve"), and which language the page's own text is in: one that is not translated says so.
  function page() {
    asked = false;
    var t = doc.title, cut = t.lastIndexOf(" · "), head = cut < 0 ? t : t.slice(0, cut), n = /\d[\d,]*/.exec(head), key = id(head), s;
    if (t !== lastTitle) {
      if (has(D, key)) s = D[key];
      else if (n && has(D, id(head.replace(n[0], "{n}")))) s = fill(pick(D[id(head.replace(n[0], "{n}"))], { n: Number(n[0].replace(/,/g, "")) }), { n: Number(n[0].replace(/,/g, "")) });
      if (s) doc.title = lastTitle = s + (cut < 0 ? "" : t.slice(cut)); else lastTitle = t;
    }
    var main = doc.getElementById("main");
    if (!main || !main.querySelector("main")) return;
    var own = main.querySelector("h1[data-t],[data-tp]") && !main.querySelector("main[lang=en]"), lang = own ? null : "en";
    if (main.getAttribute("lang") === lang) return;
    if (own) main.removeAttribute("lang");
    else { main.lang = "en"; main.querySelectorAll("[data-t]").forEach(function (e) { if (known(e.getAttribute("data-t"))) e.lang = TAG; }); }
  }

  function flush() { waiting.forEach(function (el) { if (whole(el)) { waiting.delete(el); if (el.isConnected) safe(el); } }); }
  new MutationObserver(function (list) {
    for (var i = 0; i < list.length; i++) {
      var r = list[i], t = r.type === "characterData" ? r.target.parentElement : r.target;
      for (var j = 0; j < r.addedNodes.length; j++) scan(r.addedNodes[j]);
      if (t && t.nodeType === 1 && t.matches(SEL)) safe(t);
    }
    if (waiting.size) flush();
    if (!asked) { asked = true; requestAnimationFrame(page); }
  }).observe(root, { subtree: true, childList: true, characterData: true, attributes: true, attributeFilter: ["data-t", "data-ta", "data-tl", "data-v", "data-d", "title", "placeholder", "aria-label"] });
  doc.addEventListener("DOMContentLoaded", function () { flush(); page(); });
}
