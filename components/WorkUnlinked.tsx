import Link from "@/components/Link";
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
        <p>
          Your GitHub account is linked, but it holds no name here: its name changed, or was first used here by another GitHub account.
          Everything on this page is kept by GitHub name, so nothing can be shown.
        </p>
        <p>Log out and log in with GitHub again. If this stays, ask us to check it: see <Link href="/about">About</Link>.</p>
      </> : <>
        <p>Link your GitHub account to see your points, your place and your pull requests here.</p>
        {!canLink ? <p className="callout">Linking GitHub is not available right now.</p> : proof === "now" || proof === "password" ? (
          <form method="post" action="/api/auth/github/start">
            <input type="hidden" name="mode" value="link" />
            {proof === "password" && <PasswordField />}
            <button type="submit" className="btn primary">Link GitHub</button>
          </form>
        ) : proof === "again" ? <p className="callout">To link GitHub, log out and log in again first: it must be done within 15 minutes of logging in. The button is then here.</p>
          : <p className="callout">GitHub cannot be linked just now. Please try again in a few minutes.</p>}
        <details><summary>What linking brings here, and what it does not</summary><ul>
          <li><b>Files sent with the desk&rsquo;s script, yes:</b> each one is signed with a key of the sender&rsquo;s GitHub account. Linking that account proves they are yours, and they appear at once.</li>
          <li><b>Proposals sent with the form on the site, no:</b> the name and email typed there are not checked, so we cannot say whose they are. The private status link you were given when sending one still opens it.</li>
        </ul></details>
      </>}
    </div>
  );
}
