import OMAStatements.S_oeis_a328078

/-!
# Reduction of OEIS A328078

The target combines a **geometric** identity, a **generating-function** equation, and a **recurrence**:

1. `∀ n, drawing (n+1) ∩ {p | p.1 ≤ 1/2} = (fun p => (p.2/2, p.1)) '' drawing n` — the next drawing, restricted to the left
   half-plane, is a **rotated/scaled copy** of the previous one. A self-similarity identity between point sets.
2. A **polynomial functional equation**: multiplying `∑ a n X^n` by an explicit polynomial yields another explicit
   polynomial — determining the generating function.
3. `∀ n > 12, recurrenceAt n` — a **linear recurrence** holds beyond index `12`.

These are independent in kind: (1) is a statement about nested point sets, (2) about formal power series, and (3) about the
sequence's recurrence. The recurrence could in principle be derived from (2), but it is a separate assertion with its own
index bound, and (1) is independent of both — geometry versus algebra. Splitting gives three separately attackable claims;
`main` regroups them.
-/

namespace OMA.R_oeis_a328078_R1

open PowerSeries
open scoped PowerSeries

open OMA.S_oeis_a328078

/-- Each drawing contains a scaled copy of the previous one. -/
def H1 : Prop :=
  ∀ n : ℕ, drawing (n+1) ∩ {p | p.1 ≤ 1/2} = (fun p : ℝ × ℝ => (p.2/2,p.1)) '' drawing n

/-- The polynomial functional equation for the generating function. -/
def H2 : Prop :=
  (1-X)*(1+X^2)*(1-2*X^2)*(1-X-2*X^2+2*X^3-4*X^4+4*X^6-4*X^7) *
      (PowerSeries.mk (fun n => (a n : ℤ)) : ℤ⟦X⟧) =
    1-3*X^2+X^3-2*X^4-5*X^5+8*X^6-X^7-4*X^8+8*X^9-4*X^10+4*X^12

/-- The sequence satisfies a recurrence beyond index `12`. -/
def H3 : Prop := ∀ n : ℕ, 12 < n → recurrenceAt n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a328078.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a328078_R1
