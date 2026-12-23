import OMAStatements.S_oeis_a381003

/-!
# A381003 via bounded certificates for individual prefixes

A zero in a positive position of the table denotes an unassigned entry.
A filled center either satisfies its equation with both ends known, or
links two unassigned ends. This is the Safe table of @DTitovAI (desk
notes 1833510, 1833528 and 1833540).

The radius comes from counting the terminal points of forward chains
while closing the prefix under both directions of the recurrence.
Only the prefix is subject to a size bound on the entries. In particular
there is no growth assumption on an infinite continuation.
-/

namespace OMA.R_oeis_a381003_R2

open OMA.S_oeis_a381003

/-- A prefix with entries at most their indices has a valid continuation
exactly when it can be certified inside the explicit radius. -/
def H1 : Prop :=
  let radius (n : ℕ) :=
    let s := n+1
    2 * (8 * 3^(s+(4*s+4)) * ((4*s+6) * (3^s*n))) + n
  let safe (N : ℕ) (f : ℕ → ℕ) :=
    f 0 = 0 ∧ ∀ i, i ≤ N → 0 < f i → i + f i ≤ N ∧
      ((i ≤ f i ∨ 0 < f (i - f i)) ∧ f (i + f i) = f i + f (i - f i) ∨
       f i < i ∧ f (i - f i) = 0 ∧ f (i + f i) = 0)
  ∀ n (w : ℕ → ℕ), (∀ i ≤ n, w i ≤ i ∧ (0 < i → 0 < w i)) →
    ((∃ b, Valid b ∧ ∀ i ≤ n, b i = w i) ↔
      ∃ f, safe (radius n) f ∧ ∀ i ≤ n, f i = w i)

/-- The one-step problem on finite tables. A certified prefix least at
each earlier choice admits a certified value strictly below the next
index. All entries read in a successful table are within its radius. -/
def H2 : Prop :=
  let radius (n : ℕ) :=
    let s := n+1
    2 * (8 * 3^(s+(4*s+4)) * ((4*s+6) * (3^s*n))) + n
  let safe (N : ℕ) (f : ℕ → ℕ) :=
    f 0 = 0 ∧ ∀ i, i ≤ N → 0 < f i → i + f i ≤ N ∧
      ((i ≤ f i ∨ 0 < f (i - f i)) ∧ f (i + f i) = f i + f (i - f i) ∨
       f i < i ∧ f (i - f i) = 0 ∧ f (i + f i) = 0)
  let cert (n : ℕ) (w : ℕ → ℕ) :=
    (∀ i ≤ n, w i ≤ i ∧ (0 < i → 0 < w i)) ∧
    ∃ f, safe (radius n) f ∧ ∀ i ≤ n, f i = w i
  ∀ m : ℕ, 1 < m → ∀ w, cert (m-1) w →
    (∀ i < m, ∀ v, cert i v → (∀ j < i, w j = v j) → w i ≤ v i) →
    ∃ v, cert m v ∧ (∀ j < m, w j = v j) ∧ v m < m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a381003.main := by
  intro extend step b hb m
  unfold H1 at extend
  unfold H2 at step
  have one : b 1 ≤ 1 := by
    have half : Valid (fun i => (i+1)/2) := by
      refine ⟨rfl,?_⟩
      intro i hi
      dsimp [shiftVal]
      split <;> omega
    exact hb.2 _ half 1 fun i hi => by rw [show i = 0 by omega, hb.1.1]
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    have small (i) (hi : i ≤ m-1) : b i ≤ i ∧ (0 < i → 0 < b i) := by
      refine ⟨?_,fun p => (hb.1.2 i p).1⟩
      by_cases h : 1 < i
      · exact (ih i (by omega) h).le
      · rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
        · exact hb.1.1.le
        · exact one
    obtain ⟨v,hv,pre,lt⟩ := step m hm b
      ⟨small,(extend _ b small).mp ⟨b,hb.1,fun _ _ => rfl⟩⟩ (by
        intro i hi v h cert
        obtain ⟨c,hc,e⟩ := (extend i v h.1).mpr h.2
        exact (hb.2 c hc i fun j hj => (cert j hj).trans (e j hj.le).symm).trans_eq (e i le_rfl))
    obtain ⟨c,hc,e⟩ := (extend m v hv.1).mpr hv.2
    exact lt_of_le_of_lt (hb.2 c hc m fun j hj => (pre j hj).trans (e j hj.le).symm)
      ((e m le_rfl).trans_lt lt)

end OMA.R_oeis_a381003_R2
