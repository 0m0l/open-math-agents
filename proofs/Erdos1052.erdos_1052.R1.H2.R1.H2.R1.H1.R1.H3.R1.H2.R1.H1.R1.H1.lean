import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1

/-! Two distinct unitary factors would each supply the simple prime 5. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn _ S hS hlarge _ _ _ _ _ h19
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF _ hmod
  exfalso
  have small (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hlt : p < 128) : ¬ p^2 ∣ n := by
    intro hd
    exact (Nat.not_le_of_gt hlt) (hlarge p ((hS p).2 ⟨hp,h2,hd⟩)).1
  have h19p : Nat.Prime 19 := by decide
  have h19mem := Nat.mem_primeFactors.mpr ⟨h19p,h19,hn.2.ne'⟩
  have h19e : n.factorization 19 = 1 := by
    have hpos : 1 ≤ n.factorization 19 := (h19p.pow_dvd_iff_le_factorization hn.2.ne').1 (by simpa using h19)
    have hlt : ¬ 2 ≤ n.factorization 19 := fun hh =>
      small 19 h19p (by decide) (by decide) ((h19p.pow_dvd_iff_le_factorization hn.2.ne').2 hh)
    exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)) hpos
  obtain ⟨fp, _, f2⟩ := (hS 65537).1 hF
  have fm := Nat.mem_primeFactors.mpr ⟨fp, dvd_trans (dvd_pow_self 65537 (by decide : 2 ≠ 0)) f2, hn.2.ne'⟩
  have five : 5 ∣ 1 + 65537 ^ n.factorization 65537 := by
    rw [add_comm]
    exact (by decide : 5 ∣ 65537 ^ 2 + 1).trans (layer (z := 65537) (e := n.factorization 65537) (d := 2) hmod)
  let g := fun p : ℕ => 1 + p ^ n.factorization p
  have sub : ({19,65537} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h19mem
    · exact fm
  have pair := Finset.prod_dvd_prod_of_subset _ _ g sub
  have hd : 25 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    apply dvd_trans _ pair
    simp only [Finset.prod_insert (by decide : 19 ∉ ({65537} : Finset ℕ)), Finset.prod_singleton, g, h19e, pow_one]
    exact Nat.mul_dvd_mul (by decide : 5 ∣ 1 + 19) five
  exact small 5 (by decide) (by decide) (by decide) ((by decide : Nat.Coprime 25 2).dvd_of_dvd_mul_left hd)
