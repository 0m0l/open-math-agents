import OMAReductions.R_Erdos313_erdos_313_variants_primary_pseudoperfect_are_infinite_R1

/-!
For a prefix of product D and reciprocal deficit a/D, completing with
two primes x,y requires a*x*y = D*(x+y)+1. Factoring gives
(a*x-D)*(a*y-D) = D^2+a. Thus each prefix has a finite divisor
search, with no local congruence tests on its individual primes.
-/

open Finset

namespace OMA.R_Erdos313_erdos_313_variants_primary_pseudoperfect_are_infinite_R1_H2_R2

def H1 : Prop :=
  ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
    (∑ p ∈ P, (1 : ℚ) / p) + 1 / (∏ p ∈ P, (p : ℚ)) = 1 →
    ∀ p ∈ P, p ∣ (∏ q ∈ P.erase p, q) + 1

def H2 : Prop :=
  ∀ k : ℕ, ∃ S : Finset ℕ, k ≤ S.card ∧ (∀ p ∈ S, p.Prime) ∧
    let D := ∏ p ∈ S, p
    ∃ a u v : ℕ, 0 < a ∧
      (∑ p ∈ S, (1 : ℚ) / p) * D + a = (D : ℚ) ∧
      u * v = D ^ 2 + a ∧ u < v ∧ a ∣ D + u ∧ a ∣ D + v ∧
      ((D + u) / a).Prime ∧ ((D + v) / a).Prime ∧
      (D + u) / a ∉ S ∧ (D + v) / a ∉ S

theorem main : H1 → H2 →
    OMA.R_Erdos313_erdos_313_variants_primary_pseudoperfect_are_infinite_R1.H2 := by
  intro hlocal hsearch k
  obtain ⟨S, hk, hp, a, u, v, ha, hs, huv, hlt, hu, hv, hx, hy, hxs, hys⟩ :=
    hsearch k
  let D := ∏ p ∈ S, p
  let x := (D + u) / a
  let y := (D + v) / a
  have ex : a * x = D + u := Nat.mul_div_cancel' hu
  have ey : a * y = D + v := Nat.mul_div_cancel' hv
  have hxy : x ≠ y := by
    intro e
    rw [e, ey] at ex
    omega
  have he : a * x * y = D * (x + y) + 1 := by
    apply Nat.eq_of_mul_eq_mul_left ha
    calc
      a * (a * x * y) = (a * x) * (a * y) := by ring
      _ = (D + u) * (D + v) := by rw [ex, ey]
      _ = D * ((D + u) + (D + v)) + a := by
        change u * v = D ^ 2 + a at huv
        nlinarith
      _ = a * (D * (x + y) + 1) := by rw [← ex, ← ey]; ring
  let P := insert x (insert y S)
  have hxi : x ∉ insert y S := by simp [hxy, show x ∉ S from hxs]
  have hp' : ∀ p ∈ P, p.Prime := by
    intro p hm
    simp only [P, mem_insert] at hm
    rcases hm with rfl | rfl | hm
    · exact hx
    · exact hy
    · exact hp p hm
  have hD : 0 < D := prod_pos fun p hm => (hp p hm).pos
  have hd : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hxn : (x : ℚ) ≠ 0 := by exact_mod_cast hx.ne_zero
  have hyn : (y : ℚ) ≠ 0 := by exact_mod_cast hy.ne_zero
  have eq : (∑ p ∈ P, (1 : ℚ) / p) + 1 / (∏ p ∈ P, (p : ℚ)) = 1 := by
    have heq : (a : ℚ) * x * y = (D : ℚ) * (x + (y : ℚ)) + 1 := by
      exact_mod_cast he
    change (∑ p ∈ S, (1 : ℚ) / p) * D + a = (D : ℚ) at hs
    unfold P
    rw [sum_insert hxi, sum_insert hys, prod_insert hxi, prod_insert hys,
      ← Nat.cast_prod]
    change 1 / (x : ℚ) + (1 / (y : ℚ) + _) + 1 / ((x : ℚ) * (y * (D : ℚ))) = 1
    field_simp
    linear_combination (x : ℚ) * y * hs - heq
  refine ⟨P, ?_, insert_nonempty _ _, hp', hlocal P hp' eq, ?_⟩
  · exact hk.trans (card_le_card fun p hm => mem_insert_of_mem (mem_insert_of_mem hm))
  · have hpos : 0 < ∏ p ∈ P, (p : ℚ) :=
      prod_pos fun p hm => by exact_mod_cast (hp' p hm).pos
    linarith [one_div_pos.mpr hpos]

end OMA.R_Erdos313_erdos_313_variants_primary_pseudoperfect_are_infinite_R1_H2_R2
