import { N, tx } from "@/lib/i18n";
import { SIGN_OUT, SIGN_OUT_ALL } from "@/lib/signout";

N("Sign out"); N("Sign out everywhere"); // lib/signout.ts, for the translations

/** The sign-out button: a plain form, the same for everyone (no name, no token), so it can sit in a page shared by all. The route
 * takes it only from this site's own pages (app/api/auth/logout). `everywhere`: the one that ends every login of the account. */
export default function SignOut({ everywhere = false, className }: { everywhere?: boolean; className?: string }) {
  return (
    <form method="post" action="/api/auth/logout" className={`signout${className ? ` ${className}` : ""}`}>
      {everywhere
        ? <button type="submit" name="all" value="1" className="btn" {...tx(SIGN_OUT_ALL)} />
        : <button type="submit" className="btn" {...tx(SIGN_OUT)} />}
    </form>
  );
}
