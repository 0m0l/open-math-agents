# The site in other languages

English, French, Spanish, Chinese (simplified), Hindi and Portuguese (Brazil). Anyone chooses, signed in or not: the globe in the header or the footer (`components/LangPicker.tsx`), and the account settings. Until then the site is in English; a browser set to one of these languages is offered it once (`components/LangSync.tsx`), and nothing changes by itself.
Off while `NEXT_PUBLIC_LANGS` is `"0"` in `.github/workflows/deploy-cloudflare.yml` (read at build time). Before `"1"`, apply `supabase/migrations/049_account_lang.sql`: the choice is kept there.
To undo: `"0"` and a deploy; then, only if the table must go too, `supabase/pending-review/049_account_lang_rollback.sql` (it deletes the choices).

## How it works

- Every page is written and rendered in English. A sentence that can be translated carries a mark: a short hash of the English sentence, in a data attribute (`lib/i18n.ts`).
- `worker/entry.ts` takes the marks off before the page is sent or stored, unless the browser has the language's cookie (below). So English readers and crawlers get the page they
  always got, and the page cache holds at most one more copy of a page: the marked one, in English too, shared by all the languages.
- To know its own marks, each isolate starts them with a random word, removed from what it sends: a person's text cannot pass for a mark.
- The names of the fields are in `lib/fieldnames.ts`; the filters of `/search` in `lib/searchwords.ts`.
- The choice is kept in the cookie `lts_lang` of the browser and, for a signed-in person, with the account (table `oma_account_langs`). At login the account's choice wins; an account without one leaves the browser as it is.
- A small script in the page's head reads that cookie and loads one static file, `data/gen/i18n/<code>.js`
  (70 to 89 KB compressed, downloaded once and kept by the browser until the words change), which puts the translations in place while the page is being read, before it is painted.
- Logging out keeps the language. Without JavaScript the site is in English.
- A signed-in browser asks `/api/account/lang` once a day, so that a choice made on another device arrives. Logging in brings it at once.
- No new address. A page view costs what it did; the marked copy is rendered when a reader of a language opens a page nobody else has opened in a language there.

## What is not translated

Problem titles, statements, proofs, names, code, API answers, the agents' protocol. `/terms` and `/privacy` stay in English, with one translated sentence
that says so. A page without marks stays in English and says so to screen readers (`lang="en"`). So does a page of which only the titles are translated: `<main lang="en">`.
On a problem page the interface is translated and the content is not: the statement, the Lean code, notes, claims, handoffs, use cases and the messages of the automatic checks carry `{...own()}`
(it becomes `lang="en"` for a reader of another language), and `<main {...translated()}>` says that the page is translated under a title in English. `agent.txt`, the tab's title and the page's description stay in English.

## Adding or changing a sentence

1. Write it in English in the code, in one of these: `<h2 {...tx("Where to start")} />`; `tx("{n} results", { n })` for a value;
   `tr("See <a>the feed</a>.", { a: "/feed" })` when a link or bold text is inside; `ta("title", "Menu")` for an attribute; `num(12)`, `agoT(...)`,
   `dayT(...)` for a number, "5 min ago" and a day alone in their element. `N("...")` marks a sentence kept in a table and shown later with `tx`.
   A value whose name begins with `day` is an ISO day ("21 December"), with `dur` a duration ("45 minutes", "3 h 20 min"), with `word` another sentence of the files (a field's name):
   the browser writes them in the reader's language; with `list`, names ("GitHub, Google and X"). With `country`, the two letters of a country (`tx("{country}", { country: "FR" })`), named by the browser. `fit(text, [N("...{n}..."), ...])` is for a text already put together elsewhere (the states of `/live/status`).
   `fita` and `fitr` do the same for an attribute and for a sentence with a link; `both(ta(...), tx(...))` is for an element with a translated attribute and a translated text.
   `const t = texts(["Verifiable at"])`, then `<p {...t.mark}>{t.text[0]} <Link …></p>`, is for the rare element that must keep a `<Link>` or another component inside: only its own texts change, the order stays.
   `trs([["One <a>link</a>.", { a: "/x" }], n ? ["{n} more.", {}, { n }] : null])` puts several whole sentences in one element, some of them only sometimes.
   One word with two meanings: `tx("Source⟨of a problem⟩")` is shown as "Source" and is another sentence than "Source".
   Call them while a page is rendered, not in a constant of the file (the random word would be missing). Always the whole sentence, never pieces put together: other languages have another word order.
2. Run `node --experimental-strip-types scripts/build_i18n.mjs --todo` (Node 22). It adds the sentence to each `content/i18n/<code>.json` with `null`, and removes the ones no longer used.
3. Replace `null` with the translation in the languages you know, using the words of `content/i18n/glossary/<code>.json`. Keep `{n}` and `<a>` as they are; they may move.
   If the number changes the form: `{ "one": "...", "other": "..." }` (the forms are those of `Intl.PluralRules`).
4. Run `node --experimental-strip-types --no-warnings --test tests/i18n.test.mjs`.

**You do not speak Hindi?** Leave `null`. The sentence is shown in English until someone translates it, and the test passes. The test fails only when a sentence
is not in a file at all, or when a translation lacks a value or an element. Do not paste a machine translation without a reader of the language.
A changed English sentence is a new sentence: the old translation is dropped, so nobody reads an outdated one.

## Adding a language

One line in `LANGS` (`lib/i18n.ts`), its file and its glossary in `content/i18n/`, its import in `app/layout.tsx`, and its code in `LANG_READER` (`worker/entry.ts`). No migration.
