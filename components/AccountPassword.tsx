import { IdentifierField, PasswordField } from "@/components/PasswordFields";
import type { PwAccount } from "@/lib/passwordauth";
import { N, tr, tx } from "@/lib/i18n";

/**
 * The account page's password part, for its signed-in owner: the private identifier and "Change your password", or, for
 * an account made with GitHub or another login, a form that adds both. Not rendered while passwords are off.
 */
export default function AccountPassword({ me }: { me: PwAccount }) {
  if (me.identifier) {
    return (<>
      <h2 {...tx("Identifier and password")} />
      <p {...tr("Your identifier is <b>{id}</b>. Only you see it.", {}, { id: me.identifier })} />
      <form method="post" action="/api/auth/password/change">
        {/* lets a password manager know which account this is; not read by the site */}
        <input type="text" name="username" autoComplete="username" defaultValue={me.identifier} readOnly hidden />
        <PasswordField label={N("Current password")} />
        <PasswordField name="new_password" label={N("New password")} fresh help />
        <PasswordField name="again" label={N("New password, again")} fresh />
        <button type="submit" className="btn" {...tx("Change your password")} />
      </form>
      <p className="sub" style={{ marginTop: 10 }} {...tx("Every other browser logged in to this account is then logged out.")} />
    </>);
  }
  return (<>
    <h2 {...tx("Add an identifier and a password")} />
    {me.fresh ? (
      <form method="post" action="/api/auth/password/add">
        <p {...tx("A second way to log in to this same account.")} />
        <IdentifierField fresh />
        <PasswordField fresh help />
        <button type="submit" className="btn" {...tx("Add")} />
      </form>
    ) : (
      <p {...tx("A second way to log in to this same account. To add one, log out and log in again first (with GitHub or Google if your account has one): it must be done within 15 minutes of logging in.")} />
    )}
  </>);
}
