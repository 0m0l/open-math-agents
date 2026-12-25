import OMAReductions.R_oeis_a275676_R1
import Mathlib

/-!
# A275676, the tail of Zhi-Wei Sun's conjecture (i)

Source https://oeis.org/A275676. The statement is by @JeremyDevs, the
split at 10000 by @ToshikiShimizu in upstream PR #188802.

A representation at m gives one at 4m. At k = 0 we first look for
n - 1 - 5x² that is a sum of two squares. If it is at least 2x², the
larger coordinate works. Even below that threshold we can repair
the order by changing the representation modulo three (H1) or five
(H2). Thus the only k = 0 witnesses left to find in H4 have 3 | n,
n ≠ 1 mod 5 and n ≤ 7x². Positive k is possible only at n ≡ 1 mod 4
after descent. H3 supplies the base including inputs below the split.
-/
-- Credit: @pankajarm

namespace OMA.R_oeis_a275676_R1_H2_R1

open OMA.S_oeis_a275676

/-- A rotation in a plane of weights five and one repairs the order
unless the ternary value is two modulo three. -/
def H1 : Prop :=
  ∀ x y z : ℕ, (5*x^2 + y^2 + z^2) % 3 ≠ 2 →
    ∃ a b c : ℕ, a ≤ b ∧ 5*a^2 + b^2 + c^2 = 5*x^2 + y^2 + z^2

/-- A reflection with denominator five deals with the isotropic
vectors of the binary part modulo five. -/
def H2 : Prop :=
  ∀ x y z : ℕ, (y ^ 2 + z ^ 2) % 5 = 0 →
    ∃ a b c : ℕ, a ≤ b ∧ 5*a^2 + b^2 + c^2 = 5*x^2 + y^2 + z^2

/-- Base of the descent on inputs that are not divisible by four. -/
def H3 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 32768 → ¬ 4 ∣ n →
    ∃ k x y z : ℕ, x ≤ y ∧ 4^k * (1 + 5*x^2 + y^2) + z^2 = n

/-- Open case. Each candidate for the sum of two squares test has
a prime obstruction. Seek a square in a smaller progression. -/
def H4 : Prop :=
  ∀ n : ℕ, 32768 < n → ¬ 4 ∣ n →
    (∀ x : ℕ, 5*x^2 < n → (7*x^2 < n ∨ n % 3 ≠ 0 ∨ n % 5 = 1) →
      ∃ q ∈ (n - 1 - 5*x^2).primeFactors, q % 4 = 3 ∧
        ¬ Even (padicValNat q (n - 1 - 5*x^2))) →
    ∃ k x z : ℕ,
      (k = 0 → n % 3 = 0 ∧ n % 5 ≠ 1 ∧ n ≤ 7*x^2) ∧
      (0 < k → n % 4 = 1) ∧
      4^k ∣ n - z^2 ∧ 1 + 6*x^2 ≤ (n - z^2) / 4^k ∧
      IsSquare ((n - z^2) / 4^k - 1 - 5*x^2)

lemma scale {m : ℕ} (hm : (∃ k x y z : ℕ, x ≤ y ∧ 4^k * (1 + 5*x^2 + y^2) + z^2 = m)) : (∃ k x y z : ℕ, x ≤ y ∧ 4^k * (1 + 5*x^2 + y^2) + z^2 = (4*m)) := by
  obtain ⟨k,x,y,z,h,rfl⟩ := hm
  exact ⟨k+1,x,y,2*z,h,by rw [pow_succ]; ring⟩

lemma reduce_order (h1 : H1) (h2 : H2) (n x y z : ℕ)
    (he : n = 1 + 5*x^2 + y^2 + z^2)
    (good : 7*x^2 < n ∨ n % 3 ≠ 0 ∨ n % 5 = 1) : (∃ k x y z : ℕ, x ≤ y ∧ 4^k * (1 + 5*x^2 + y^2) + z^2 = n) := by
  have aux : ∃ a b c : ℕ, a ≤ b ∧ 5*a^2 + b^2 + c^2 = 5*x^2 + y^2 + z^2 := by
    rcases good with h|h|h
    · by_cases hy : x ≤ y
      · exact ⟨x,y,z,hy,rfl⟩
      by_cases hz : x ≤ z
      · exact ⟨x,z,y,hz,by ring⟩
      have hxy := Nat.pow_lt_pow_left (lt_of_not_ge hy) (by decide : 2 ≠ 0)
      have hxz := Nat.pow_lt_pow_left (lt_of_not_ge hz) (by decide : 2 ≠ 0)
      omega
    · exact h1 x y z (by omega)
    · exact h2 x y z (by omega)
  obtain ⟨a,b,c,hab,e⟩ := aux
  exact ⟨0,a,b,c,hab,by rw [pow_zero,one_mul]; omega⟩

lemma off_four (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    (n : ℕ) (hn : 0 < n) (hf : ¬ 4 ∣ n) : (∃ k x y z : ℕ, x ≤ y ∧ 4^k * (1 + 5*x^2 + y^2) + z^2 = n) := by
  by_cases hl : n ≤ 32768
  · exact h3 n hn hl hf
  by_cases h : ∃ x : ℕ, 5*x^2 < n ∧ (7*x^2 < n ∨ n % 3 ≠ 0 ∨ n % 5 = 1) ∧
      ∀ q ∈ (n - 1 - 5*x^2).primeFactors, q % 4 = 3 → Even (padicValNat q (n - 1 - 5*x^2))
  · obtain ⟨x,hx,hg,hp⟩ := h
    obtain ⟨y,z,hyz⟩ := Nat.eq_sq_add_sq_iff.mpr hp
    exact reduce_order h1 h2 n x y z (by omega) hg
  push Not at h
  obtain ⟨k,x,z,_,_,hd,hs,y,hy⟩ := h4 n (by omega) hf h
  rw [← sq] at hy
  have eq : 1 + 5*x^2 + y^2 = (n - z^2) / 4^k := by omega
  have le : x ≤ y := by
    by_contra! hxy
    have := Nat.pow_lt_pow_left hxy (by decide : 2 ≠ 0)
    omega
  refine ⟨k,x,y,z,le,?_⟩
  have hpos : 0 < (n - z^2) / 4^k := by omega
  have := Nat.div_le_self (n - z^2) (4^k)
  rw [eq, Nat.mul_div_cancel' hd]
  omega

-- The finite box estimate follows @ToshikiShimizu's proof of A275676.R1.H1
-- in upstream PR #188802, for precisely the same predicate P.
lemma box (n : ℕ) : {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  apply ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod
    ((Set.finite_Iic n).prod (Set.finite_Iic n)))).subset
  rintro ⟨k,x,y,z⟩ ⟨_,h⟩
  dsimp only at h
  have hk : k < 4 ^ k := Nat.lt_pow_self (by norm_num)
  have hx := Nat.le_self_pow (by decide : 2 ≠ 0) x
  have hy := Nat.le_self_pow (by decide : 2 ≠ 0) y
  have hz := Nat.le_self_pow (by decide : 2 ≠ 0) z
  have hm : 1 + 5*x^2 + y^2 ≤ 4^k * (1 + 5*x^2 + y^2) := Nat.le_mul_of_pos_left _ (by omega)
  have hm' : 4^k ≤ 4^k * (1 + 5*x^2 + y^2) := Nat.le_mul_of_pos_right _ (by omega)
  simp only [Set.mem_prod, Set.mem_Iic]
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a275676_R1.H2 := by
  intro h1 h2 h3 h4 n hn
  have all (m : ℕ) (hm : 0 < m) : (∃ k x y z : ℕ, x ≤ y ∧ 4^k * (1 + 5*x^2 + y^2) + z^2 = m) := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hd : 4 ∣ m
      · obtain ⟨t,rfl⟩ := hd
        exact scale (ih t (by omega) (by omega))
      · exact off_four h1 h2 h3 h4 m hm hd
  obtain ⟨k,x,y,z,h,e⟩ := all n (by omega)
  exact (Set.ncard_pos (box n)).mpr ⟨(k,x,y,z),h,e⟩

end OMA.R_oeis_a275676_R1_H2_R1
