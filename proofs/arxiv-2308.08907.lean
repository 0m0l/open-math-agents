import OMAStatements.S_arxiv_2308_08907
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2308_08907.main := by
  intro K _ f hf
  by_contra hfin
  rw [Set.not_infinite] at hfin
  set S := {p : Polynomial K | p.Monic ∧ Irreducible p ∧ ∃ a : Polynomial K, p ∣ f.eval a} with hS
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  obtain ⟨b, hb⟩ : ∃ b : Polynomial K, f.eval b ≠ 0 := by
    by_contra h
    push Not at h
    apply hf0
    apply Polynomial.eq_zero_of_infinite_isRoot f
    have : {x | IsRoot f x} = Set.univ := Set.eq_univ_of_forall (fun x => h x)
    rw [this]
    exact Set.infinite_univ
  set c := f.eval b with hcdef
  set P := ∏ p ∈ hfin.toFinset, p with hPdef
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun p hp => ((hfin.mem_toFinset.mp hp).1).ne_zero)
  have hdvdP : ∀ p ∈ S, p ∣ P := fun p hp => Finset.dvd_prod_of_mem _ (hfin.mem_toFinset.mpr hp)
  have key : ∀ a : Polynomial K, a ≠ 0 → ¬ IsUnit a → f.eval (b + c * P * a) = c := by
    intro a ha0 hau
    obtain ⟨w, hw⟩ := Polynomial.sub_dvd_eval_sub (b + c * P * a) b f
    have hw' : f.eval (b + c * P * a) = c * (1 + P * a * w) := by
      have : b + c * P * a - b = c * P * a := by ring
      rw [this] at hw
      linear_combination hw
    set u := 1 + P * a * w with hudef
    by_cases hu : IsUnit u
    · obtain ⟨k, hk, hku⟩ := Polynomial.isUnit_iff.mp hu
      have h1 : P * a * w = C (k - 1) := by
        rw [map_sub, hku, map_one, hudef]; ring
      by_cases hk1 : k - 1 = 0
      · rw [hk1, map_zero] at h1
        have : w = 0 := by
          rcases mul_eq_zero.mp h1 with h | h
          · rcases mul_eq_zero.mp h with h | h
            · exact absurd h hP0
            · exact absurd h ha0
          · exact h
        rw [hw', hudef, this]
        simp
      · exfalso
        apply hau
        have : IsUnit (P * a * w) := by
          rw [h1]; exact Polynomial.isUnit_C.mpr (Ne.isUnit hk1)
        exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left this)
    · exfalso
      have hu0 : u ≠ 0 := by
        intro h0
        apply hau
        have h2 : P * a * w = -1 := by linear_combination h0
        have : IsUnit (P * a * w) := by rw [h2]; exact isUnit_one.neg
        exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left this)
      obtain ⟨q, hq, hqu⟩ := WfDvdMonoid.exists_irreducible_factor hu hu0
      have hq0 : q ≠ 0 := hq.ne_zero
      set q' := q * C (q.leadingCoeff)⁻¹ with hq'def
      have hq'm : q'.Monic := Polynomial.monic_mul_leadingCoeff_inv hq0
      have hq'irr : Irreducible q' := Polynomial.irreducible_mul_leadingCoeff_inv.mpr hq
      have hq'q : q' ∣ q := Dvd.intro (C q.leadingCoeff) (by
        rw [hq'def, mul_assoc, ← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hq0), C_1,
          mul_one])
      have hq'u : q' ∣ u := hq'q.trans hqu
      have hq'S : q' ∈ S := ⟨hq'm, hq'irr, b + c * P * a, by
        rw [hw']; exact dvd_mul_of_dvd_right hq'u c⟩
      have h1 : q' ∣ P * a * w := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hdvdP q' hq'S) a) w
      have h2 : q' ∣ 1 := by
        have := dvd_sub hq'u h1
        rwa [hudef, add_sub_cancel_right] at this
      exact hq'irr.not_isUnit (isUnit_of_dvd_one h2)
  have hc0 : c ≠ 0 := hb
  have hlin : (C (c * P) * X + C b : Polynomial (Polynomial K)).natDegree = 1 :=
    natDegree_linear (by simpa using And.intro hc0 hP0)
  set g := f.comp (C (c * P) * X + C b) with hgdef
  have hg : g - C c = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (X : Polynomial K) ^ (k + 1))
    · intro i j h
      have := congrArg Polynomial.natDegree h
      simp at this
      exact this
    · intro k
      have hne : (X : Polynomial K) ^ (k + 1) ≠ 0 := pow_ne_zero _ X_ne_zero
      have hnu : ¬ IsUnit ((X : Polynomial K) ^ (k + 1)) := by
        intro h
        have := Polynomial.natDegree_eq_zero_of_isUnit h
        simp at this
      have := key _ hne hnu
      simp only [Set.mem_ofPred_eq, IsRoot, hgdef, eval_sub, eval_comp, eval_add, eval_mul,
        eval_C, eval_X]
      rw [add_comm, this, sub_self]
  have h3 : g.natDegree = 0 := by rw [sub_eq_zero.mp hg, natDegree_C]
  rw [hgdef, natDegree_comp, hlin, mul_one] at h3
  omega
