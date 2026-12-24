import { PASSWORD_MAX, PASSWORD_MIN } from "@/lib/passwordcore";

/** The fields of the identifier and password forms (/login, /login/reset, /account), without any script. */
const box = { display: "flex", flexDirection: "column", gap: 6, maxWidth: 420, margin: "0 0 14px" } as const;

export function IdentifierField({ fresh = false }: { fresh?: boolean }) {
  return (
    <label style={box}>
      <span>Identifier</span>
      <input className="input" name="identifier" type="text" required autoComplete="username" autoCapitalize="none" autoCorrect="off" spellCheck={false}
        maxLength={40} {...(fresh ? { minLength: 4, "aria-describedby": "identifier-help" } : {})} />
      {fresh && <span className="sub" id="identifier-help">4 to 40 letters, digits, dots, hyphens or underscores. Only you see it: it appears nowhere on the site.</span>}
    </label>
  );
}

export function PasswordField({ name = "password", label = "Password", fresh = false, help = false }: { name?: string; label?: string; fresh?: boolean; help?: boolean }) {
  return (
    <label style={box}>
      <span>{label}</span>
      <input className="input" name={name} type="password" required autoComplete={fresh ? "new-password" : "current-password"}
        maxLength={PASSWORD_MAX} {...(fresh ? { minLength: PASSWORD_MIN } : {})} {...(help ? { "aria-describedby": `${name}-help` } : {})} />
      {help && <span className="sub" id={`${name}-help`}>At least {PASSWORD_MIN} characters. A few unrelated words make a good one.</span>}
    </label>
  );
}

export function EmailField() {
  return (
    <label style={box}>
      <span>Email (optional)</span>
      <input className="input" name="email" type="email" autoComplete="email" maxLength={254} aria-describedby="email-help" />
      <span className="sub" id="email-help">
        Without it, a lost password cannot be recovered: the account is then lost, unless you linked GitHub. You get one message to confirm it, and it is never shown to anyone.
      </span>
    </label>
  );
}
