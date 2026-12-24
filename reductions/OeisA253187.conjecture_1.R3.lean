import FormalConjectures.OEIS.«253187»

/-!
# Squarefree norms for Sun's mixed polygonal representation conjecture

Squarefree norms are left to H1. H2 asserts a strict representation on every
prime-square multiple of an unrestricted norm in the progression 7 modulo 24.
The conversion back to the counting function is from @julianibarz's merged R2.
Source: https://oeis.org/A253187
Credit: @vubui
-/

namespace OMA.R_OeisA253187_conjecture_1_R3

private theorem first_pentagonal {a : ℕ} (ha : a % 6 = 5 ∨ a = 1) :
    ∃ x : ℕ, x ≤ Nat.polygonalNumber 5 x ∧ a ^ 2 = 24 * Nat.polygonalNumber 5 x + 1 := by
  rcases ha with ha | rfl
  · let t := a / 6
    have ha' : a = 6 * t + 5 := by dsimp [t]; omega
    have hEven : 2 ∣ 3 * (t + 1) * t := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.mul_mod (3 * (t + 1)) t, Nat.mul_mod 3 (t + 1)]
      rcases Nat.mod_two_eq_zero_or_one t with h | h
      · simp [h]
      · have h' : (t + 1) % 2 = 0 := by omega
        simp [h']
    have hDiv := Nat.mul_div_cancel' hEven
    refine ⟨t + 1, ?_, ?_⟩
    · unfold Nat.polygonalNumber
      exact Nat.le_add_left _ _
    · unfold Nat.polygonalNumber
      change a ^ 2 = 24 * (3 * (t + 1) * t / 2 + (t + 1)) + 1
      rw [ha']
      nlinarith only [hDiv]
  · exact ⟨0, Nat.zero_le _, by simp⟩

private theorem second_pentagonal {b : ℕ} (hb : b % 6 = 1) :
    ∃ y : ℕ, y ≤ Nat.generalizedPolygonalNumber 5 (-(y : ℤ)) ∧
      b ^ 2 = 24 * Nat.generalizedPolygonalNumber 5 (-(y : ℤ)) + 1 := by
  let y := b / 6
  have hb' : b = 6 * y + 1 := by dsimp [y]; omega
  have hForm : Nat.generalizedPolygonalNumber 5 (-(y : ℤ)) = (3 * y ^ 2 + y) / 2 := by
    unfold Nat.generalizedPolygonalNumber
    rw [if_pos (by norm_num : 3 ≤ (5 : ℕ))]
    have hCast : ((5 : ℕ) : ℤ) - 2 = 3 := by norm_num
    have hCast' : ((5 : ℕ) : ℤ) - 4 = 1 := by norm_num
    rw [hCast, hCast']
    have hNum : 3 * (-(y : ℤ)) ^ 2 - 1 * (-(y : ℤ)) = ((3 * y ^ 2 + y : ℕ) : ℤ) := by
      push_cast
      ring
    have hDivCast := Int.natCast_ediv (3 * y ^ 2 + y) 2
    norm_num only [Nat.cast_ofNat] at hDivCast
    rw [hNum, ← hDivCast, Int.toNat_natCast]
  have hEven : 2 ∣ 3 * y ^ 2 + y := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.mul_mod 3 (y ^ 2), Nat.pow_mod y 2]
    rcases Nat.mod_two_eq_zero_or_one y with h | h <;> simp [h]
  have hDiv := Nat.mul_div_cancel' hEven
  refine ⟨y, ?_, ?_⟩ <;> rw [hForm]
  · nlinarith only [hDiv, Nat.le_self_pow (by norm_num : (2 : ℕ) ≠ 0) y]
  · rw [hb']
    nlinarith only [hDiv]

private theorem positive_of_rep (n : ℕ) {a b c : ℕ}
    (ha : a % 6 = 5 ∨ a = 1) (hb : b % 6 = 1)
    (h : 2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 = 48 * n + 31) : 0 < OeisA253187.a n := by
  obtain ⟨x, hx, ha'⟩ := first_pentagonal ha
  obtain ⟨y, hy, hb'⟩ := second_pentagonal hb
  let s := Nat.polygonalNumber 5 x + Nat.generalizedPolygonalNumber 5 (-(y : ℤ))
  have hsum : 48 * s + 3 * c ^ 2 + 4 = 48 * n + 31 := by dsimp [s]; omega
  have hs : s ≤ n := by omega
  have hxs : x ≤ s := le_trans hx (Nat.le_add_right _ _)
  have hys : y ≤ s := le_trans hy (Nat.le_add_left _ _)
  have hsq : c ^ 2 = 16 * (n - s) + 9 := by omega
  have hcount : OeisA253187.countGeneralizedDecagonalIndex (n - s) = 1 := by
    unfold OeisA253187.countGeneralizedDecagonalIndex
    rw [← hsq, Nat.sqrt_eq', ← pow_two, if_pos rfl]
  unfold OeisA253187.a
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨x, Finset.mem_range.mpr (by omega), ?_⟩
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨y, Finset.mem_range.mpr (by omega), ?_⟩
  change 0 < (if s ≤ n then OeisA253187.countGeneralizedDecagonalIndex (n - s) else 0)
  rw [if_pos hs, hcount]
  exact Nat.one_pos

private theorem six_residue {d k : ℕ} (h : (d * k^2)%24=7) :
    k%6=1 ∨ k%6=5 := by
  have hmod : (d*k^2)%6=1 := by omega
  rw [Nat.mul_mod d (k^2), Nat.pow_mod k 2] at hmod
  have hbound : k%6<6 := Nat.mod_lt _ (by decide)
  interval_cases k%6 <;> norm_num at hmod <;> omega

private theorem square_mod_24 {k : ℕ} (hk : k%6=1 ∨ k%6=5) : k^2%24=1 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_mod_of_dvd k (show 6 ∣ 24 by decide)
  rw [← h] at hk
  have hb : k%24<24 := Nat.mod_lt _ (by decide)
  interval_cases k%24 <;> norm_num <;> norm_num at hk


/-- Sun's conjecture on squarefree norms in the original progression. -/
def H1 : Prop := ∀ n : ℕ, Squarefree (48*n+31) → 0 < OeisA253187.a n

/-- Every prime-square multiple of a norm 7 modulo 24 has a strict
representation. In particular this covers smaller norms with no strict seed. -/
def H2 : Prop := ∀ m p : ℕ, m%24=7 → Nat.Prime p → 5 ≤ p →
  ∃ a b c : ℕ, a%6=5 ∧ b%6=1 ∧ 2*a^2+2*b^2+3*c^2=m*p^2

theorem main : H1 → H2 → type_of% @OeisA253187.conjecture_1 := by
  intro h1 h2 n
  by_cases hs : Squarefree (48*n+31)
  · exact h1 n hs
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p,hp,m,heq⟩ := hs
  have he : m*p^2 = 48*n+31 := by simpa [pow_two, mul_comm m] using heq.symm
  have hmod : (m*p^2)%24=7 := by rw [he]; omega
  have hp6 := six_residue hmod
  have hm : m%24=7 := by
    rw [Nat.mul_mod, square_mod_24 hp6, mul_one, Nat.mod_mod] at hmod
    exact hmod
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  obtain ⟨a,b,c,ha,hb,h⟩ := h2 m p hm hp hp5
  exact positive_of_rep n (Or.inl ha) hb (h.trans he)

end OMA.R_OeisA253187_conjecture_1_R3
