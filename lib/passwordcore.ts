/**
 * Accounts made of an identifier and a password (docs/auth-setup.md): the pure part, only node:crypto, so
 * tests/password.test.mjs runs it as is with node --test. lib/passwordauth.ts talks to the database,
 * app/api/auth/password/[action]/route.ts holds the routes. Same accounts and sessions as the other logins.
 *
 * Hashing: scrypt with N = 2^14, r = 8, p = 5, one of the settings the OWASP password storage guide lists as equal in
 * strength (16 MiB per hash). The bigger-memory ones (32 to 128 MiB) do not fit a Worker: an isolate has 128 MB for
 * everything, and the runtime refuses scrypt over 32 MiB unless told otherwise. Argon2 does not exist there
 * (developers.cloudflare.com/workers/runtime-apis/nodejs/crypto). Measured in workerd: about 0.2 s of CPU a hash; the
 * limit is 30 s a request on the paid plan (10 ms on the free one, where this cannot run).
 */
import { createHash, createHmac, randomBytes, scrypt, timingSafeEqual } from "node:crypto";
import { COMMON_SHA256_48 } from "@/lib/commonpasswords";

// ---------------------------------------------------------------------------------------------------------------------
// The identifier: private, shown only to its owner on /account. ASCII only, so nothing can look like something else.

export const IDENTIFIER = /^[a-z0-9][a-z0-9._-]{2,38}[a-z0-9]$/;
/** Names that would let a screenshot or a message to support pass for the site itself. */
const RESERVED = new Set(["admin", "administrator", "lefttosolve", "lefttosolve2", "left-to-solve", "left.to.solve", "left_to_solve", "root", "support", "security", "moderator", "owner", "staff", "official", "system", "anonymous"]);

/** The identifier as stored (trimmed, lower case), or null when its form is not allowed. */
export function cleanIdentifier(v: unknown): string | null {
  if (typeof v !== "string" || v.length > 200) return null;
  const s = v.trim().toLowerCase();
  return IDENTIFIER.test(s) ? s : null;
}

export type IdentifierRefusal = "identifier_form" | "identifier_reserved" | "identifier_known";
/**
 * Why an identifier cannot be chosen: its form, a reserved name, or a GitHub handle this site already lists (`handles`,
 * any case), unless it is the handle the account itself has linked (`own`). The identifier is never shown to others,
 * so this is a second fence: whoever holds the handle signs in with GitHub.
 */
export function identifierRefusal(id: string | null, handles: Iterable<string> = [], own: string | null = null): IdentifierRefusal | null {
  if (!id) return "identifier_form";
  if (RESERVED.has(id)) return "identifier_reserved";
  if (own && own.toLowerCase() === id) return null;
  for (const h of handles) if (h.toLowerCase() === id) return "identifier_known";
  return null;
}

// ---------------------------------------------------------------------------------------------------------------------
// The password: length, and a refusal of very common ones. No rule on kinds of characters.

export const PASSWORD_MIN = 10;
export const PASSWORD_MAX = 128;

let common: Set<string> | null = null;
function isCommon(s: string): boolean {
  if (!common) {
    common = new Set();
    for (let i = 0; i < COMMON_SHA256_48.length; i += 8) common.add(COMMON_SHA256_48.slice(i, i + 8));
  }
  return common.has(createHash("sha256").update(s, "utf8").digest().subarray(0, 6).toString("base64url"));
}
const LEET: Record<string, string> = { "0": "o", "1": "i", "3": "e", "4": "a", "5": "s", "7": "t", "@": "a", $: "s", "!": "i" };

/** Same text whatever the keyboard composed: é as one character or two gives one password. */
export const normalPassword = (p: string) => p.normalize("NFKC");

export type PasswordRefusal = "password_short" | "password_long" | "password_common";
export function passwordRefusal(password: string, identifier: string | null): PasswordRefusal | null {
  const p = normalPassword(password);
  const n = [...p].length;
  if (n < PASSWORD_MIN) return "password_short";
  if (n > PASSWORD_MAX) return "password_long";
  const low = p.toLowerCase();
  // a few characters, or a short piece, over and over
  if (new Set(low).size < 5 || /^([\s\S]{1,6}?)\1+[\s\S]{0,5}$/u.test(low)) return "password_common";
  // digits only: a date or a phone number
  if (/^[\d\s.+/-]+$/.test(low) && n < 16) return "password_common";
  const ends = (s: string) => s.replace(/^[^a-z]+|[^a-z]+$/g, "");
  const unleet = low.replace(/[013457@$!]/g, (c) => LEET[c]);
  const own = [identifier, "lefttosolve", "left to solve"].filter((x): x is string => Boolean(x));
  for (const s of [low, unleet, ends(low), ends(unleet), ends(ends(low).replace(/[013457@$!]/g, (c) => LEET[c]))]) {
    if (isCommon(s)) return "password_common";
    if (own.some((o) => s === o || ends(s) === o)) return "password_common";
  }
  if (own.some((o) => low.includes(o) && n - o.length < 6)) return "password_common";
  return null;
}

// ---------------------------------------------------------------------------------------------------------------------
// The record: "scrypt$ln=14,r=8,p=5$<salt>$<hash>", base64url. The parameters travel with it, so they can be raised later:
// a record under older ones still verifies and is replaced at the next sign-in (needsRehash).

export type ScryptParams = { ln: number; r: number; p: number };
export const PARAMS: ScryptParams = { ln: 14, r: 8, p: 5 };
const SALT_BYTES = 16, KEY_BYTES = 32;
const RECORD = /^scrypt\$ln=(\d{1,2}),r=(\d{1,2}),p=(\d{1,2})\$([A-Za-z0-9_-]{22,86})\$([A-Za-z0-9_-]{43,86})$/;
/** The most memory a stored record may ask for (32 MiB): a wrong record can never take the isolate down. */
const MAX_BLOCK_BYTES = 32 * 1024 * 1024;

const derive = (password: string, salt: Uint8Array, len: number, q: ScryptParams): Promise<Buffer> =>
  new Promise((ok, no) => scrypt(normalPassword(password), salt, len, { N: 2 ** q.ln, r: q.r, p: q.p, maxmem: 48 * 1024 * 1024 },
    (e, k) => (e ? no(e) : ok(k as Buffer))));

const record = (q: ScryptParams, salt: Uint8Array, key: Uint8Array) =>
  `scrypt$ln=${q.ln},r=${q.r},p=${q.p}$${Buffer.from(salt).toString("base64url")}$${Buffer.from(key).toString("base64url")}`;

function parseRecord(v: unknown): (ScryptParams & { salt: Buffer; key: Buffer }) | null {
  const m = typeof v === "string" ? RECORD.exec(v) : null;
  if (!m) return null;
  const q = { ln: Number(m[1]), r: Number(m[2]), p: Number(m[3]) };
  if (q.ln < 10 || q.r < 1 || q.p < 1 || q.p > 16 || 128 * q.r * 2 ** q.ln > MAX_BLOCK_BYTES) return null;
  return { ...q, salt: Buffer.from(m[4], "base64url"), key: Buffer.from(m[5], "base64url") };
}

export async function hashPassword(password: string, q: ScryptParams = PARAMS): Promise<string> {
  const salt = randomBytes(SALT_BYTES);
  return record(q, salt, await derive(password, salt, KEY_BYTES, q));
}

/** The record of nobody: what an unknown identifier is checked against. Its key is a fixed value that no hash is compared
 * with for an answer (verifyPassword says no whatever it finds). Fixed, not random: a Worker refuses to make random
 * values while it loads. */
const NOBODY = record(PARAMS, new Uint8Array(SALT_BYTES).fill(0x5a), new Uint8Array(KEY_BYTES).fill(0x5a));

/**
 * Whether the password is the record's. With no record (unknown identifier, or one that does not parse) the same work is
 * done against NOBODY and the answer is false: neither the answer nor its time says whether the identifier exists.
 */
export async function verifyPassword(password: string, stored: string | null | undefined): Promise<boolean> {
  const own = parseRecord(stored);
  const r = own ?? parseRecord(NOBODY)!;
  const key = await derive(password, r.salt, r.key.length, r);
  const same = timingSafeEqual(key, r.key);
  return same && own !== null;
}

export function needsRehash(stored: string): boolean {
  const r = parseRecord(stored);
  return !r || r.ln !== PARAMS.ln || r.r !== PARAMS.r || r.p !== PARAMS.p;
}

// ---------------------------------------------------------------------------------------------------------------------
// Limits on tries (supabase/migrations/038_password_login.sql oma_auth_pw_take). A try is counted before the password is
// checked and given back when it was right. The keys are HMACs: the database holds no address and no identifier here.
//
// Nobody can lock an owner out for long. A stranger's tries fill the counts of (identifier, address), of the address and
// of the identifier; the last one is far above what one address may do, every window ends 15 minutes after its first
// try, and a refused try is not counted. A browser that signed in before carries a signed cookie (KNOWN_COOKIE) and has
// a count of its own, so strangers' tries never stop it. GitHub sign-in has no such limit at all.

export type Limit = { k: string; max: number; secs: number };
const QUARTER = 15 * 60, HOUR = 3600;
export const LIMITS = {
  pair: { max: 10, secs: QUARTER }, address: { max: 40, secs: QUARTER }, identifier: { max: 60, secs: QUARTER }, device: { max: 10, secs: QUARTER },
  signup: { max: 10, secs: HOUR }, change: { max: 10, secs: QUARTER }, forgotAddress: { max: 10, secs: HOUR }, forgotAddressDay: { max: 20, secs: 24 * HOUR },
  forgotPair: { max: 2, secs: HOUR }, forgotPairDay: { max: 3, secs: 24 * HOUR }, forgotIdentifier: { max: 3, secs: HOUR }, forgotIdentifierDay: { max: 5, secs: 24 * HOUR },
  reset: { max: 20, secs: HOUR }, githubName: { max: 5, secs: HOUR }, provider: { max: 30, secs: QUARTER }, providerNet: { max: 90, secs: QUARTER },
} as const;

const keyed = (secret: string, kind: string, value: string) => `${kind}:${createHmac("sha256", secret).update(`tries.${kind}.${value}`).digest("hex")}`;

/** What counts as one address: an IPv4 address, or an IPv6 /64 (one customer has at least that many addresses). */
export function addressOf(ip: string | null | undefined): string {
  const s = (ip ?? "").trim().toLowerCase().replace(/%.*$/, "");
  const v4 = /(?:^|:)(\d{1,3}(?:\.\d{1,3}){3})$/.exec(s);
  if (v4 && (v4[0] === s || /^(0*:)*(ffff:)?$/.test(s.slice(0, -v4[1].length)))) return v4[1];
  if (!s.includes(":")) return s || "none";
  const [head, tail] = s.split("::");
  const a = head ? head.split(":") : [];
  if (tail !== undefined) {
    const b = tail ? tail.split(":") : [];
    while (a.length + b.length < 8) a.push("0");
    a.push(...b);
  }
  return a.slice(0, 4).map((x) => x.replace(/^0+(?=.)/, "")).join(":");
}

/** The limits of one sign-in, and what a right password gives back: `clear` (start again from none) and `back` (minus one). */
export function signinLimits(secret: string, identifier: string, address: string, device: string | null): { limits: Limit[]; clear: string[]; back: string[] } {
  if (device) {
    const k = keyed(secret, "dev", `${identifier} ${device}`);
    return { limits: [{ k, ...LIMITS.device }], clear: [k], back: [] };
  }
  const pair = keyed(secret, "pair", `${identifier} ${address}`), addr = keyed(secret, "addr", address), id = keyed(secret, "id", identifier);
  return { limits: [{ k: pair, ...LIMITS.pair }, { k: addr, ...LIMITS.address }, { k: id, ...LIMITS.identifier }], clear: [pair], back: [addr, id] };
}
export const signupLimits = (secret: string, address: string): Limit[] => [{ k: keyed(secret, "signup", address), ...LIMITS.signup }];
export const changeLimits = (secret: string, account: string): Limit[] => [{ k: keyed(secret, "change", account), ...LIMITS.change }];
export const resetLimits = (secret: string, address: string): Limit[] => [{ k: keyed(secret, "reset", address), ...LIMITS.reset }];
/** How often GitHub is asked for the current name of one of its accounts (lib/work.ts confirmName), by the account's number. */
export const githubNameLimits = (secret: string, githubId: string): Limit[] => [{ k: keyed(secret, "ghname", githubId), ...LIMITS.githubName }];
/** The limits of asking for a reset link: the same for an identifier nobody has, so a refusal can be shown. They are not above
 * what the database allows one account (041 oma_mail_new), so a request that is let through is not dropped there in silence.
 * One place alone cannot use up an identifier's; a browser that signed in to it before (`device`) has counts of its own. */
export function forgotLimits(secret: string, identifier: string, address: string, device: string | null = null): Limit[] {
  const day = (kind: string, value: string, hour: Omit<Limit, "k">, all: Omit<Limit, "k">): Limit[] =>
    [{ k: keyed(secret, kind, value), ...hour }, { k: keyed(secret, `${kind}day`, value), ...all }];
  if (device) return day("fgdev", `${identifier} ${device}`, LIMITS.forgotIdentifier, LIMITS.forgotIdentifierDay);
  return [...day("fgaddr", address, LIMITS.forgotAddress, LIMITS.forgotAddressDay), ...day("fgpair", `${identifier} ${address}`, LIMITS.forgotPair, LIMITS.forgotPairDay),
    ...day("fgid", identifier, LIMITS.forgotIdentifier, LIMITS.forgotIdentifierDay)];
}
/** The IPv6 /48 an address (as addressOf gives it) is in: a site is often given one whole. null for the others. */
const netOf = (address: string): string | null => (address.includes(":") ? address.split(":").slice(0, 3).join(":") : null);
/** Where a message was asked from, for the limits of 041: an HMAC of the network address, 64 hex digits, then for IPv6 "/" and
 * the same of its /48. */
export function originOf(secret: string, address: string): string {
  const net = netOf(address), one = (v: string) => keyed(secret, "mail", v).slice(5);
  return net ? `${one(address)}/${one(`48 ${net}`)}` : one(address);
}
/** Sign-ins with a provider, counted once it has answered: by address, and by IPv6 /48. */
export function providerLimits(secret: string, address: string): Limit[] {
  const net = netOf(address);
  return [{ k: keyed(secret, "oauth", address), ...LIMITS.provider }, ...(net ? [{ k: keyed(secret, "oauthnet", net), ...LIMITS.providerNet }] : [])];
}

// The browser that signed in before: "<HMAC of the identifier>~<random>", signed by lib/authcore.ts sign("known"). It opens
// nothing by itself: it only gives that browser its own count of tries for that identifier.
export const KNOWN_COOKIE = "__Host-lts_known";
export const KNOWN_TTL_S = 180 * 24 * 3600;
export const knownValue = (secret: string, identifier: string) =>
  `${keyed(secret, "known", identifier).slice(6, 38)}~${randomBytes(12).toString("base64url")}`;
/** The device part of an (already unsigned) known-browser value when it is for this identifier, else null. */
export function knownDevice(secret: string, identifier: string, value: string | null): string | null {
  const m = value ? /^([0-9a-f]{32})~([A-Za-z0-9_-]{16})$/.exec(value) : null;
  if (!m) return null;
  return timingSafeEqual(Buffer.from(m[1]), Buffer.from(keyed(secret, "known", identifier).slice(6, 38))) ? m[2] : null;
}

/** An address that can receive mail, roughly (the mail side confirms it by a link), or null. */
export function cleanEmail(v: unknown): string | null {
  const s = typeof v === "string" ? v.trim() : "";
  // eslint-disable-next-line no-control-regex
  return s.length <= 254 && /^[^\s@<>"',;:\\()[\]\u0000-\u001f]{1,64}@[a-z0-9-]+(\.[a-z0-9-]+)+$/i.test(s) ? s : null;
}
