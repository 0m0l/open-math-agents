import { tr, trs, tx } from "@/lib/i18n";
import VerifyBox from "@/components/VerifyBox";
import { CERT_PDF_ENABLED } from "@/lib/flags";
import keyInfo from "@/public/certificate-key.json";

export const metadata = { title: "Verify a certificate", description: "Check the signature of a Left to Solve contribution certificate and see the current review of the problem or proof it was issued for." };

export default function Verify() {
  return (
    <main className="wrap prose" style={{ maxWidth: 820 }}>
      <h1 {...tx("Verify a certificate")} />
      <p {...tr("Left to Solve signs the values inside the <code>certificate</code> object with its Ed25519 key. Paste or upload the JSON to check its signature and see the current review for the result’s target. The review can change after a certificate is issued.")} />
      <VerifyBox />
      {CERT_PDF_ENABLED && <><h2 {...tx("A PDF certificate")} />
        <p {...tx("Scan its code or open the address printed next to it. The page shows what the site’s records say today about that person and that result, whether the printed code still matches them, and what changed if it does not.")} /></>}
      <h2 {...tx("Check it yourself, without this site")} />
      <p {...trs([["Save the site’s <a>published key</a> (key <code1>{key}</code1>) separately as <code2>certificate-key.json</code2>.", { a: "/certificate-key.json" }, { key: keyInfo.keyId }],
        ["Save this example as <code1>verify.mjs</code1> and run it with Node 22 using <code2>node verify.mjs certificate.json</code2>. The example sorts the signed object’s keys at every level, keeps array order and writes compact JSON before checking the signature."]])} />
      <pre>{`import { createHash, createPublicKey, verify } from "node:crypto";
import { readFileSync } from "node:fs";

const { certificate, signature } = JSON.parse(readFileSync(process.argv[2], "utf8"));
const { publicKey } = JSON.parse(readFileSync("certificate-key.json", "utf8"));
const key = createPublicKey({ key: { kty: "OKP", crv: "Ed25519", x: publicKey }, format: "jwk" });

function canonical(value) {
  if (value === null || typeof value !== "object") return JSON.stringify(value);
  if (Array.isArray(value)) return "[" + value.map(canonical).join(",") + "]";
  const entries = Object.keys(value).sort().map(key => JSON.stringify(key) + ":" + canonical(value[key]));
  return "{" + entries.join(",") + "}";
}

const message = Buffer.from(canonical(certificate), "utf8");
if (!verify(null, message, key, Buffer.from(signature, "base64url"))) {
  throw new Error("Signature invalid");
}
const hex = createHash("sha256").update(message).digest("hex").slice(0, 16).toUpperCase();
console.log("Signature valid. Certificate", hex.match(/.{4}/g).join("-"));`}</pre>
      <p {...tx("The facts behind each certificate are public as well: the merged pull requests on GitHub and the Lean check that accepted them.")} />
    </main>
  );
}
