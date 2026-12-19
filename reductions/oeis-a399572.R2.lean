import OMAStatements.S_oeis_a399572

-- Reduction oeis-a399572.R2 of A399572
-- Credit: @icypeppers

namespace OMA.R_oeis_a399572_R2

open OMA.S_oeis_a399572

/-! In the cubic ring with t³ = t + 1, write tⁿ = a + bt + ct².
The coefficients are respectively P(n), P(n+2), P(n+1). The constant terms
of its square and of t times its square give the two quadratic forms below.
The common cubic equation says the norm is one. The descent below shows that
every nonnegative solution of this cubic actually comes from a power of t. -/

/-- The integral-point exclusion for even Padovan indices. -/
def H1 : Prop :=
  ∀ a b c k : ℕ,
    a^3 + 2*a^2*c + a*c^2 + b^3 + c^3 = 1 + a*b^2 + 3*a*b*c + b*c^2 →
    2*(a^2 + 2*b*c) = k*(k+1) →
    a^2 + 2*b*c ∈ ({0, 1, 3, 21, 28, 351, 465, 1081} : Set ℕ)

/-- The integral-point exclusion for odd Padovan indices. -/
def H2 : Prop :=
  ∀ a b c k : ℕ,
    a^3 + 2*a^2*c + a*c^2 + b^3 + c^3 = 1 + a*b^2 + 3*a*b*c + b*c^2 →
    2*(b^2 + 2*a*c + c^2) = k*(k+1) →
    b^2 + 2*a*c + c^2 ∈ ({0, 1, 3, 21, 28, 351, 465, 1081} : Set ℕ)

theorem norm_at (n : ℕ) :
    let a := padovan n
    let b := padovan (n+2)
    let c := padovan (n+1)
    a^3 + 2*a^2*c + a*c^2 + b^3 + c^3 = 1 + a*b^2 + 3*a*b*c + b*c^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    dsimp only at ih ⊢
    simp only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.reduceAdd, padovan] at *
    linear_combination ih

/-- The only nonnegative solution at which the inverse step would leave the
nonnegative orthant is the initial coefficient triple (1,0,0). -/
theorem boundary {a b c : ℕ} (h : a^3 + 2*a^2*c + a*c^2 + b^3 + c^3 = 1 + a*b^2 + 3*a*b*c + b*c^2) (stop : b < a) :
    a = 1 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show b+1 ≤ a by omega)
  subst a
  rcases le_total b c with hbc | hcb
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hbc
    ring_nf at h
    omega
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hcb
    ring_nf at h
    omega

/-- Descent by (a,b,c) ↦ (b-a,c,a) enumerates the whole nonnegative norm-one
surface, so the integral systems introduce no extraneous coefficient triples. -/
theorem norm_one_orbit (a b c : ℕ) (h : a^3 + 2*a^2*c + a*c^2 + b^3 + c^3 = 1 + a*b^2 + 3*a*b*c + b*c^2) :
    ∃ n : ℕ, padovan n = a ∧ padovan (n+2) = b ∧ padovan (n+1) = c := by
  by_cases stop : b < a
  · obtain ⟨rfl,rfl,rfl⟩ := boundary h stop
    exact ⟨0, by decide⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ b by omega)
    have pos : 0 < a+d+c := by
      by_contra! zero
      obtain ⟨rfl,rfl,rfl⟩ : a = 0 ∧ d = 0 ∧ c = 0 := by omega
      norm_num at h
    obtain ⟨n, ha, hb, hc⟩ := norm_one_orbit d c a (by linear_combination h)
    exact ⟨n+1, hc, by change padovan (n+1) + padovan n = a+d; rw [hc, ha], hb⟩
termination_by 4*a+5*b+7*c
decreasing_by omega

theorem doubled (n : ℕ) :
    let a := padovan n
    let b := padovan (n+2)
    let c := padovan (n+1)
    padovan (2*n) = a^2 + 2*b*c ∧
    padovan (2*n+1) = b^2 + 2*a*c + c^2 ∧
    padovan (2*n+2) = 2*a*b + 2*b*c + c^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨h0,h1,h2⟩ := ih
    dsimp only at *
    simp only [Nat.mul_succ, Nat.add_assoc, Nat.reduceAdd, padovan, h0, h1, h2]
    constructor
    · ring
    constructor <;> ring

theorem known_values (m : ℕ) (hm : m ∈ ({0, 1, 3, 21, 28, 351, 465, 1081} : Set ℕ)) :
    (∃ n : ℕ, m = padovan n) ∧ ∃ k : ℕ, m = k*(k+1)/2 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨1, by decide +kernel⟩, ⟨0, by decide⟩⟩
  · exact ⟨⟨0, by decide +kernel⟩, ⟨1, by decide⟩⟩
  · exact ⟨⟨10, by decide +kernel⟩, ⟨2, by decide⟩⟩
  · exact ⟨⟨17, by decide +kernel⟩, ⟨6, by decide⟩⟩
  · exact ⟨⟨18, by decide +kernel⟩, ⟨7, by decide⟩⟩
  · exact ⟨⟨27, by decide +kernel⟩, ⟨26, by decide⟩⟩
  · exact ⟨⟨28, by decide +kernel⟩, ⟨30, by decide⟩⟩
  · exact ⟨⟨31, by decide +kernel⟩, ⟨46, by decide⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399572.main := by
  intro he ho
  ext m
  constructor
  · rintro ⟨⟨n, rfl⟩, k, hk⟩
    have eqn : 2 * padovan n = k*(k+1) := by
      rw [hk, Nat.mul_comm 2, Nat.div_mul_cancel (Nat.two_dvd_mul_add_one k)]
    let j := n / 2
    have split : n = 2*j ∨ n = 2*j+1 := by dsimp [j]; omega
    obtain ⟨e,o,_⟩ := doubled j
    rcases split with en | on
    · rw [en, e] at eqn ⊢
      exact he _ _ _ k (norm_at j) eqn
    · rw [on, o] at eqn ⊢
      exact ho _ _ _ k (norm_at j) eqn
  · exact known_values m

/-- Conversely, a solution of either system gives a triangular Padovan number.
Thus classifying the integral points is equivalent to the original conjecture. -/
theorem converse (classification : type_of% @OMA.S_oeis_a399572.main) : H1 ∧ H2 := by
  have member (v j k : ℕ) (hv : v = padovan j) (tri : 2*v = k*(k+1)) :
      v ∈ ({0, 1, 3, 21, 28, 351, 465, 1081} : Set ℕ) := by
    rw [← classification]
    exact ⟨⟨j, hv⟩, k, by omega⟩
  constructor
  · intro a b c k hn hk
    obtain ⟨j, rfl, rfl, rfl⟩ := norm_one_orbit a b c hn
    exact member _ (2*j) k (doubled j).1.symm hk
  · intro a b c k hn hk
    obtain ⟨j, rfl, rfl, rfl⟩ := norm_one_orbit a b c hn
    exact member _ (2*j+1) k (doubled j).2.1.symm hk

end OMA.R_oeis_a399572_R2
