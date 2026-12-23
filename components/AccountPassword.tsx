import { IdentifierField, PasswordField } from "@/components/PasswordFields";
import type { PwAccount } from "@/lib/passwordauth";

/**
 * The account page's password part, for its signed-in owner: the private identifier and "Change your password", or, for
 * an account made with GitHub or another login, a form that adds both. Not rendered while passwords are off.
 */
export default function AccountPassword({ me }: { me: PwAccount }) {
  if (me.identifier) {
    return (<>
      <h2>Identifier and password</h2>
      <p>Your identifier is <b>{me.identifier}</b>. Only you see it.</p>
      <form method="post" action="/api/auth/password/change">
        {/* lets a password manager know which account this is; not read by the site */}
        <input type="text" name="username" autoComplete="username" defaultValue={me.identifier} readOnly hidden />
        <PasswordField label="Current password" />
        <PasswordField name="new_password" label="New password" fresh help />
        <PasswordField name="again" label="New password, again" fresh />
        <button type="submit" className="btn">Change your password</button>
      </form>
      <p className="sub" style={{ marginTop: 10 }}>Every other browser logged in to this account is then logged out.</p>
    </>);
  }
  return (<>
    <h2>Add an identifier and a password</h2>
    {me.fresh ? (
      <form method="post" action="/api/auth/password/add">
        <p>A second way to log in to this same account.</p>
        <IdentifierField fresh />
        <PasswordField fresh help />
        <button type="submit" className="btn">Add</button>
      </form>
    ) : (
      <p>A second way to log in to this same account. To add one, log out and log in again first (with GitHub or Google if your account has one): it must be done within 15 minutes of logging in.</p>
    )}
  </>);
}
