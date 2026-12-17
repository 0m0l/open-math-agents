import OMAReductions.R_Hall_weak_hall_conjecture_R2

-- Step Hall.weak_hall_conjecture.R2.H2: hypothesis H2 of reduction Hall.weak_hall_conjecture.R2
-- Credit: @tox5tox5

/-!
Let `g = gcd (x³, y²)`. If `y² < x³` take `a = y²/g`, `b = (x³ - y²)/g`, `c = x³/g`; otherwise swap the
roles of `x³` and `y²`. Then `a, c` are coprime, `a + b = c`, and `g c ≥ x³`. Since `a ∣ y²` and
`c ∣ x³` (or the other way round), `rad a ≤ y` and `rad c ≤ x`, while `rad b ≤ b`; so
`g · rad (a b c) ≤ g · x · y · b = x · y · |y² - x³|`.
-/

namespace OMA.Hall_weak_hall_conjecture_R2_H2

lemma rad_mul_le (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∏ p ∈ (x * y).primeFactors, p ≤ (∏ p ∈ x.primeFactors, p) * ∏ p ∈ y.primeFactors, p := by
  rw [Nat.primeFactors_mul hx hy, ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos)

lemma rad_le_self (n : ℕ) (hn : n ≠ 0) : ∏ p ∈ n.primeFactors, p ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)

lemma rad_le_of_dvd_pow {a x k : ℕ} (hx : x ≠ 0) (_ha0 : a ≠ 0) (ha : a ∣ x ^ k) :
    ∏ p ∈ a.primeFactors, p ≤ x := by
  have hsub : a.primeFactors ⊆ x.primeFactors := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    exact Nat.mem_primeFactors.mpr
      ⟨hpr, hpr.dvd_of_dvd_pow ((Nat.dvd_of_mem_primeFactors hp).trans ha), hx⟩
  calc ∏ p ∈ a.primeFactors, p ≤ ∏ p ∈ x.primeFactors, p :=
        Finset.prod_le_prod_of_subset_of_one_le' hsub
          (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_le)
    _ ≤ x := rad_le_self x hx

lemma pairwise_of_sum (A B : ℕ) (hAB : A.Coprime B) :
    ({A, B, A + B} : Set ℕ).Pairwise Nat.Coprime := by
  have h1 : A.Coprime (A + B) := Nat.coprime_self_add_right.mpr hAB
  have h2 : B.Coprime (A + B) := Nat.coprime_add_self_right.mpr hAB.symm
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | assumption
    | exact Nat.Coprime.symm (by assumption)

/-- The common step: `U < V`, both divisible by `g`, `U ∣ u^i`, `V ∣ v^j` style bounds. -/
lemma triple {U V g u v : ℕ} (hU : 0 < U) (hlt : U < V) (hg0 : 0 < g) (hgU : g ∣ U)
    (hgV : g ∣ V) (hcop : Nat.Coprime (U / g) (V / g)) (hu : u ≠ 0) (hv : v ≠ 0)
    (hUu : U / g ∣ u ^ 3 ∨ U / g ∣ u ^ 2) (hVv : V / g ∣ v ^ 3 ∨ V / g ∣ v ^ 2) :
    0 < U / g ∧ 0 < (V - U) / g ∧ 0 < V / g ∧
      ({U / g, (V - U) / g, V / g} : Set ℕ).Pairwise Nat.Coprime ∧
      U / g + (V - U) / g = V / g ∧ V ≤ g * (V / g) ∧
      g * ∏ p ∈ (U / g * ((V - U) / g) * (V / g)).primeFactors, p ≤ u * v * (V - U) := by
  have hd : g ∣ V - U := Nat.dvd_sub hgV hgU
  have ha : 0 < U / g := Nat.div_pos (Nat.le_of_dvd hU hgU) hg0
  have hb : 0 < (V - U) / g := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hg0
  have hc : 0 < V / g := Nat.div_pos (Nat.le_of_dvd (by omega) hgV) hg0
  have hsum : U / g + (V - U) / g = V / g := by
    rw [← Nat.add_div_of_dvd_right hgU, Nat.add_sub_cancel' hlt.le]
  have hab : Nat.Coprime (U / g) ((V - U) / g) := by
    have := hcop
    rw [← hsum] at this
    exact Nat.coprime_self_add_right.mp this
  refine ⟨ha, hb, hc, ?_, hsum, (Nat.mul_div_cancel' hgV).symm.le, ?_⟩
  · have := pairwise_of_sum _ _ hab
    rwa [hsum] at this
  · have hra : ∏ p ∈ (U / g).primeFactors, p ≤ u := by
      rcases hUu with h | h
      · exact rad_le_of_dvd_pow hu ha.ne' h
      · exact rad_le_of_dvd_pow hu ha.ne' h
    have hrc : ∏ p ∈ (V / g).primeFactors, p ≤ v := by
      rcases hVv with h | h
      · exact rad_le_of_dvd_pow hv hc.ne' h
      · exact rad_le_of_dvd_pow hv hc.ne' h
    have hrb : ∏ p ∈ ((V - U) / g).primeFactors, p ≤ (V - U) / g := rad_le_self _ hb.ne'
    calc g * ∏ p ∈ (U / g * ((V - U) / g) * (V / g)).primeFactors, p
        ≤ g * ((∏ p ∈ (U / g).primeFactors, p) * (∏ p ∈ ((V - U) / g).primeFactors, p) *
            ∏ p ∈ (V / g).primeFactors, p) := by
          apply Nat.mul_le_mul_left
          calc _ ≤ (∏ p ∈ (U / g * ((V - U) / g)).primeFactors, p) *
                ∏ p ∈ (V / g).primeFactors, p :=
                rad_mul_le _ _ (Nat.mul_ne_zero ha.ne' hb.ne') hc.ne'
            _ ≤ _ := Nat.mul_le_mul_right _ (rad_mul_le _ _ ha.ne' hb.ne')
      _ ≤ g * (u * ((V - U) / g) * v) := by
          apply Nat.mul_le_mul_left
          exact Nat.mul_le_mul (Nat.mul_le_mul hra hrb) hrc
      _ = u * v * (g * ((V - U) / g)) := by ring
      _ = u * v * (V - U) := by rw [Nat.mul_div_cancel' hd]

end OMA.Hall_weak_hall_conjecture_R2_H2

open OMA.Hall_weak_hall_conjecture_R2_H2 in
theorem OMA.solution : OMA.R_Hall_weak_hall_conjecture_R2.H2 := by
  intro x y hx hy hne
  have hX : 0 < x ^ 3 := by positivity
  have hY : 0 < y ^ 2 := by positivity
  have hg0 : 0 < Nat.gcd (x ^ 3) (y ^ 2) := Nat.gcd_pos_of_pos_left _ hX
  have hgX : Nat.gcd (x ^ 3) (y ^ 2) ∣ x ^ 3 := Nat.gcd_dvd_left _ _
  have hgY : Nat.gcd (x ^ 3) (y ^ 2) ∣ y ^ 2 := Nat.gcd_dvd_right _ _
  have hcop := Nat.coprime_div_gcd_div_gcd hg0
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- `y² < x³`
    obtain ⟨ha, hb, hc, hpw, hsum, hle, hrad⟩ :=
      triple (u := y) (v := x) hY hlt hg0 hgY hgX hcop.symm hy.ne' hx.ne'
        (Or.inr (Nat.div_dvd_of_dvd hgY)) (Or.inl (Nat.div_dvd_of_dvd hgX))
    refine ⟨_, _, _, _, ha, hb, hc, hg0, hpw, hsum, hle, ?_⟩
    have habs : ((y : ℤ) ^ 2 - (x : ℤ) ^ 3).natAbs = x ^ 3 - y ^ 2 := by
      have e : (y : ℤ) ^ 2 - (x : ℤ) ^ 3 = -((x ^ 3 - y ^ 2 : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub hlt.le]
        ring
      rw [e, Int.natAbs_neg, Int.natAbs_natCast]
    rw [habs, mul_comm x y]
    exact hrad
  · -- `x³ < y²`
    obtain ⟨ha, hb, hc, hpw, hsum, hle, hrad⟩ :=
      triple (u := x) (v := y) hX hgt hg0 hgX hgY hcop hx.ne' hy.ne'
        (Or.inl (Nat.div_dvd_of_dvd hgX)) (Or.inr (Nat.div_dvd_of_dvd hgY))
    refine ⟨_, _, _, _, ha, hb, hc, hg0, hpw, hsum, hgt.le.trans hle, ?_⟩
    have habs : ((y : ℤ) ^ 2 - (x : ℤ) ^ 3).natAbs = y ^ 2 - x ^ 3 := by
      have e : (y : ℤ) ^ 2 - (x : ℤ) ^ 3 = ((y ^ 2 - x ^ 3 : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub hgt.le]
        ring
      rw [e, Int.natAbs_natCast]
    rw [habs]
    exact hrad
