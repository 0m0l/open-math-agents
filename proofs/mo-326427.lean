import OMAStatements.S_mo_326427

open MvPolynomial OMA.S_mo_326427

namespace OMA.P_mo_326427

theorem one_mem_values {n : ℕ} (m H : ℕ) (hH : 1 ≤ H) (a : Fin n → ℂ) :
    (1 : ℝ) ∈ Values m H a := by
  refine ⟨1, ⟨one_ne_zero, ?_, fun d => ?_⟩, ?_⟩
  · rw [totalDegree_one]; exact Nat.zero_le _
  · rw [coeff_one]
    split_ifs <;> simp [hH]
  · simp

theorem admissible_finite {n : ℕ} (m H : ℕ) :
    {p : MvPolynomial (Fin n) ℤ | Admissible m H p}.Finite := by
  let T : Finset (Fin n →₀ ℕ) := Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => m)
  have hsupp : ∀ p : MvPolynomial (Fin n) ℤ, Admissible m H p → ∀ d, d ∉ T → p.coeff d = 0 := by
    intro p hp d hd
    by_contra hne
    apply hd
    rw [Finset.mem_Iic, Finsupp.le_iff]
    intro i hi
    have h1 : (d.sum fun _ e => e) ≤ m := (le_totalDegree (mem_support_iff.mpr hne)).trans hp.2.1
    have h2 : d i ≤ d.sum (fun _ e => e) :=
      Finset.single_le_sum (f := fun j => d j) (fun _ _ => Nat.zero_le _) hi
    change d i ≤ m
    omega
  refine Set.Finite.of_finite_image (f := fun p : MvPolynomial (Fin n) ℤ => fun d : T => p.coeff d)
    ?_ ?_
  · apply (Set.Finite.pi (t := fun _ : T => Set.Icc (-(H : ℤ)) H) (fun _ => Set.finite_Icc _ _)).subset
    rintro f ⟨p, hp, rfl⟩
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
    intro d
    have := hp.2.2 d
    omega
  · intro p hp q hq hpq
    ext d
    by_cases hd : d ∈ T
    · exact congrFun hpq ⟨d, hd⟩
    · rw [hsupp p hp d hd, hsupp q hq d hd]

end OMA.P_mo_326427

open OMA.P_mo_326427 in
theorem OMA.solution : type_of% @OMA.S_mo_326427.main := by
  classical
  intro n m H hH
  refine ⟨?_, ?_⟩
  · -- attainment
    obtain hfin := admissible_finite (n := n) m H
    let Q : MvPolynomial (Fin n) ℤ := ∏ p ∈ hfin.toFinset, p
    have hQ : Q ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro p hp
      exact ((Set.Finite.mem_toFinset hfin).mp hp).1
    obtain ⟨x, hx⟩ : ∃ x : Fin n → ℤ, eval x Q ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hQ (MvPolynomial.funext fun x => by rw [hcon x, map_zero])
    refine ⟨fun i => (x i : ℂ), one_mem_values m H hH _, ?_⟩
    rintro v ⟨p, hp, rfl⟩
    have hpx : eval x p ≠ 0 := by
      have hmem : p ∈ hfin.toFinset := (Set.Finite.mem_toFinset hfin).mpr hp
      have : eval x Q = ∏ q ∈ hfin.toFinset, eval x q := by
        simp only [Q, map_prod]
      rw [this, Finset.prod_ne_zero_iff] at hx
      exact hx p hmem
    have heq : p.eval₂ (Int.castRingHom ℂ) (fun i => (x i : ℂ)) = ((eval x p : ℤ) : ℂ) := by
      rw [eval, coe_eval₂Hom, ← eq_intCast (Int.castRingHom ℂ), eval₂_comp_left]
      simp <;> rfl
    rw [heq, Complex.norm_intCast]
    have := Int.one_le_abs hpx
    exact_mod_cast this
  · rintro v ⟨a, ha⟩
    exact ha.2 (one_mem_values m H hH a)
