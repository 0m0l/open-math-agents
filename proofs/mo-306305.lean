import OMAStatements.S_mo_306305
import Mathlib

namespace OMA.W216

theorem exists_form {K : Type} [Field K] (a b : Fin 3 → K)
    (hab : ∀ t : K, a ≠ t • b) :
    ∃ c : Fin 3 → K, (∑ k, c k * b k = 0) ∧ (∑ k, c k * a k ≠ 0) := by
  have hx : a ∉ Submodule.span K {b} := by
    intro h
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp h
    exact hab t ht.symm
  obtain ⟨f, hf1, hf2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  have hb : f b = 0 := by
    have : f b ∈ (Submodule.span K {b}).map f :=
      Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self b)
    rw [hf2] at this
    simpa using this
  refine ⟨fun k => f (fun j => if k = j then 1 else 0), ?_, ?_⟩
  · rw [LinearMap.pi_apply_eq_sum_univ f b] at hb
    simpa [smul_eq_mul, mul_comm] using hb
  · rw [LinearMap.pi_apply_eq_sum_univ f a] at hf1
    convert hf1 using 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp [smul_eq_mul, mul_comm]

noncomputable def lin {K : Type} [Field K] (c : Fin 3 → K) : MvPolynomial (Fin 3) K :=
  ∑ k, MvPolynomial.C (c k) * MvPolynomial.X k

theorem lin_hom {K : Type} [Field K] (c : Fin 3 → K) : (lin c).IsHomogeneous 1 := by
  unfold lin
  exact MvPolynomial.IsHomogeneous.sum _ _ _
    (fun k _ => MvPolynomial.isHomogeneous_C_mul_X (c k) k)

theorem lin_eval {K : Type} [Field K] (c q : Fin 3 → K) :
    MvPolynomial.eval q (lin c) = ∑ k, c k * q k := by
  simp [lin, map_sum]

end OMA.W216

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_306305.main := by
  intro K _ s p hp hd v
  have hc : ∀ i j : Fin s, ∃ c : Fin 3 → K, i ≠ j →
      (∑ k, c k * p j k = 0) ∧ (∑ k, c k * p i k ≠ 0) := by
    intro i j
    by_cases hij : i = j
    · exact ⟨0, fun h => (h hij).elim⟩
    · obtain ⟨c, h1, h2⟩ := OMA.W216.exists_form (p i) (p j) (hd i j hij)
      exact ⟨c, fun _ => ⟨h1, h2⟩⟩
  choose c hc using hc
  let P : Fin s → MvPolynomial (Fin 3) K := fun i =>
    ∏ j ∈ Finset.univ.erase i, OMA.W216.lin (c i j)
  have hPhom : ∀ i, (P i).IsHomogeneous (s - 1) := by
    intro i
    have := MvPolynomial.IsHomogeneous.prod (Finset.univ.erase i)
      (fun j => OMA.W216.lin (c i j)) (fun _ => 1) (fun j _ => OMA.W216.lin_hom (c i j))
    simpa [Finset.card_erase_of_mem, Finset.mem_univ] using this
  have hPeval : ∀ i m, MvPolynomial.eval (p m) (P i) =
      ∏ j ∈ Finset.univ.erase i, ∑ k, c i j k * p m k := by
    intro i m
    simp only [P, map_prod, OMA.W216.lin_eval]
  have hPne : ∀ i, MvPolynomial.eval (p i) (P i) ≠ 0 := by
    intro i
    rw [hPeval, Finset.prod_ne_zero_iff]
    intro j hj
    exact ((hc i j) (Finset.ne_of_mem_erase hj).symm).2
  have hPz : ∀ i m, i ≠ m → MvPolynomial.eval (p m) (P i) = 0 := by
    intro i m him
    rw [hPeval]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨him.symm, Finset.mem_univ m⟩)
      ((hc i m) him).1
  refine ⟨∑ i, MvPolynomial.C (v i / MvPolynomial.eval (p i) (P i)) * P i, ?_, ?_⟩
  · exact MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => (hPhom i).C_mul _)
  · intro m
    rw [map_sum, Finset.sum_eq_single m]
    · rw [map_mul, MvPolynomial.eval_C]
      exact div_mul_cancel₀ _ (hPne m)
    · intro i _ him
      rw [map_mul, hPz i m him, mul_zero]
    · intro h; exact (h (Finset.mem_univ m)).elim
