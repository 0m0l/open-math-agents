import Link from "@/components/Link";
import { tr, tx } from "@/lib/i18n";
import { PasswordField } from "@/components/PasswordFields";

/**
 * No GitHub name for this login: nothing can be shown as theirs. `linked`: a GitHub account is linked, but the name it had
 * when it last logged in is held here by another one (038 oma_github_names), or changed.
 * Linking asks for the password or a recent login (lib/auth.ts linkState): `proof` says which this login needs ("now": nothing
 * more; null: it could not be read).
 */
export default function WorkUnlinked({ canLink, linked, proof }: { canLink: boolean; linked: boolean; proof: "now" | "password" | "again" | null }) {
  return (
    <div className="prose account-note">
      {linked ? <>
        <p {...tx("Your GitHub account is linked, but it holds no name here: its name changed, or was first used here by another GitHub account. Everything on this page is kept by GitHub name, so nothing can be shown.")} />
        <p {...tr("Log out and log in with GitHub again. If this stays, ask us to check it: see <a>About</a>.", { a: "/about" })} />
      </> : <>
        <p {...tx("Link your GitHub account to see your points, your place and your pull requests here.")} />
        {!canLink ? <p className="callout" {...tx("Linking GitHub is not available right now.")} /> : proof === "now" || proof === "password" ? (
          <form method="post" action="/api/auth/github/start">
            <input type="hidden" name="mode" value="link" />
            {proof === "password" && <PasswordField />}
            <button type="submit" className="btn primary" {...tx("Link GitHub")} />
          </form>
        ) : proof === "again" ? <p className="callout" {...tx("To link GitHub, log out and log in again first: it must be done within 15 minutes of logging in. The button is then here.")} />
          : <p className="callout" {...tx("GitHub cannot be linked just now. Please try again in a few minutes.")} />}
        <details><summary {...tx("What linking brings here, and what it does not")} /><ul>
          <li {...tr("<b>Files sent with the desk's script, yes:</b> each one is signed with a key of the sender's GitHub account. Linking that account proves they are yours, and they appear at once.")} />
          <li {...tr("<b>Proposals sent with the form on the site, no:</b> the name and email typed there are not checked, so we cannot say whose they are. The private status link you were given when sending one still opens it.")} />
        </ul></details>
      </>}
    </div>
  );
}
