import OMAStatements.S_mo_299860

open OMA.S_mo_299860

namespace OMA.P_mo_299860

open Polynomial Submodule
open scoped Pointwise TensorProduct

set_option maxHeartbeats 1200000 in
theorem roots_span (d : ℕ) (R B : Type) [CommRing R] [CommRing B]
    [Nontrivial B] [Algebra R B] (x : Fin d → B) (p : R[X])
    (hp : p.Monic) (he : p.map (algebraMap R B) = ∏ i, (X - C (x i))) :
    ∃ v : Fin d.factorial → B, span R (Set.range v) =
      (Algebra.adjoin R (Set.range x)).toSubmodule := by
  classical
  induction d generalizing R with
  | zero =>
    refine ⟨fun _ => 1, ?_⟩
    simp [Set.range_const, ← Submodule.one_eq_span, Algebra.toSubmodule_bot]
  | succ d ih =>
    let A := Algebra.adjoin R {x 0}
    let a : A := ⟨x 0, Algebra.subset_adjoin (Set.mem_singleton _)⟩
    have hdeg : p.natDegree = d + 1 := by
      rw [← hp.natDegree_map (algebraMap R B), he, natDegree_finsetProd_X_sub_C_eq_card]
      simp
    have hroot : aeval (x 0) p = 0 := by
      rw [aeval_def, eval₂_eq_eval_map, he, Fin.prod_univ_succ]
      simp
    let u : Fin (d+1) → A := fun i => a ^ (i : ℕ)
    have hu : span R (Set.range u) = ⊤ := by
      apply Submodule.map_injective_of_injective (f := A.toSubmodule.subtype) Subtype.coe_injective
      rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
      have h := Submodule.span_range_natDegree_eq_adjoin hp hroot
      rw [hdeg] at h
      convert h using 1
      congr 1
      ext y
      simp [u, a, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨i, hi⟩ => ⟨i, by omega, hi⟩, fun ⟨i, hi, hy⟩ => ⟨⟨i, by omega⟩, hy⟩⟩
    let q : A[X] := p.map (algebraMap R A) /ₘ (X - C a)
    have hq : q.map (algebraMap A B) = ∏ i : Fin d, (X - C (x i.succ)) := by
      simp only [q, map_divByMonic _ (monic_X_sub_C _), Polynomial.map_map,
        ← IsScalarTower.algebraMap_eq R A B, he, Fin.prod_univ_succ,
        Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      change ((X - C (x 0)) * _) /ₘ (X - C (x 0)) = _
      exact mul_divByMonic_cancel_left _ (monic_X_sub_C _)
    have hqm : q.Monic := by
      apply Polynomial.monic_of_injective (f := algebraMap A B) Subtype.coe_injective
      rw [hq]
      exact monic_prod_X_sub_C _ _
    obtain ⟨w, hw⟩ := ih A (fun i => x i.succ) q hqm hq
    let v : Fin (d+1) × Fin d.factorial → B := fun i => u i.1 • w i.2
    have hv : Set.range v = Set.range u • Set.range w := by
      ext z
      constructor
      · rintro ⟨⟨i,j⟩, rfl⟩
        exact ⟨u i, ⟨i,rfl⟩, w j, ⟨j,rfl⟩, rfl⟩
      · rintro ⟨_, ⟨i,rfl⟩, _, ⟨j,rfl⟩, rfl⟩
        exact ⟨(i,j), rfl⟩
    have hs := Submodule.span_smul_of_span_eq_top hu (Set.range w)
    rw [← hv, hw] at hs
    rw [Fin.range_fin_succ, ← Set.singleton_union, Algebra.adjoin_union_eq_adjoin_adjoin]
    rw [Nat.factorial_succ]
    refine ⟨v ∘ finProdFinEquiv.symm, ?_⟩
    rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
    exact hs

set_option maxHeartbeats 1200000 in
theorem columns_span (n d : ℕ) (R B : Type) [CommRing R] [CommRing B]
    [Nontrivial B] [Algebra R B] (x : Fin d → Fin n → B)
    (h : ∀ j, ∃ p : R[X], p.Monic ∧
      p.map (algebraMap R B) = ∏ i, (X - C (x i j))) :
    ∃ v : Fin (d.factorial ^ n) → B, span R (Set.range v) =
      (Algebra.adjoin R (Set.range fun ij : Fin d × Fin n => x ij.1 ij.2)).toSubmodule := by
  classical
  induction n with
  | zero =>
    refine ⟨fun _ => 1, ?_⟩
    simp [Set.range_const, Set.range_eq_empty, ← Submodule.one_eq_span, Algebra.toSubmodule_bot]
  | succ n ih =>
    obtain ⟨p, hp, he⟩ := h 0
    obtain ⟨u, hu⟩ := roots_span d R B (fun i => x i 0) p hp he
    obtain ⟨w, hw⟩ := ih (fun i j => x i j.succ) (fun j => h j.succ)
    let v : Fin (d.factorial ^ n) × Fin d.factorial → B := fun i => w i.1 * u i.2
    have hv : Set.range v = Set.range w * Set.range u := by
      ext z
      simp only [Set.mem_range, Set.mem_mul, v, Prod.exists]
      aesop
    have hsplit : (Set.range fun ij : Fin d × Fin (n+1) => x ij.1 ij.2) =
        (Set.range fun ij : Fin d × Fin n => x ij.1 ij.2.succ) ∪ Set.range (fun i => x i 0) := by
      ext z
      simp only [Set.mem_range, Prod.exists, Set.mem_union]
      constructor
      · rintro ⟨i, j, rfl⟩
        refine Fin.cases (Or.inr ⟨i, rfl⟩) (fun j => Or.inl ⟨i, j, rfl⟩) j
      · rintro (⟨i,j,rfl⟩ | ⟨i,rfl⟩)
        · exact ⟨i,j.succ,rfl⟩
        · exact ⟨i,0,rfl⟩
    rw [hsplit, Algebra.adjoin_union_coe_submodule, ← hu, ← hw, Submodule.span_mul_span, ← hv, pow_succ]
    refine ⟨v ∘ finProdFinEquiv.symm, ?_⟩
    rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]

end OMA.P_mo_299860

open OMA.P_mo_299860 Polynomial TensorProduct Submodule

theorem OMA.solution : type_of% @OMA.S_mo_299860.main := by
  classical
  intro k _ n d p
  let B : Type := MvPolynomial (Fin d × Fin n) k
  let R : Type := Invariants k n d
  let K : Type := p.asIdeal.ResidueField
  let x : Fin d → Fin n → B := fun i j => MvPolynomial.X (i,j)
  have h : ∀ j, ∃ q : R[X], q.Monic ∧
      q.map (algebraMap R B) = ∏ i, (X - C (x i j)) := by
    intro j
    let f : B[X] := ∏ i, (X - C (x i j))
    have hf : f ∈ (Polynomial.mapRingHom (algebraMap R B)).rangeS := by
      rw [Polynomial.mem_map_rangeS]
      intro m
      refine ⟨⟨f.coeff m, ?_⟩, rfl⟩
      intro σ
      have hs : f.map (permAction σ).toRingHom = f := by
        simp only [f, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        simp only [x, permAction, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.rename_X,
          Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
        exact Equiv.prod_comp σ (fun i : Fin d => X - C (x i j))
      have := congrArg (fun g : B[X] => g.coeff m) hs
      simpa using this
    obtain ⟨q, hq⟩ := hf
    change q.map (algebraMap R B) = f at hq
    refine ⟨q, Polynomial.monic_of_injective (f := algebraMap R B) Subtype.coe_injective ?_, hq⟩
    rw [hq]
    exact monic_prod_X_sub_C _ _
  obtain ⟨v, hv⟩ := columns_span n d R B x h
  have ht : Algebra.adjoin R (Set.range fun ij : Fin d × Fin n => x ij.1 ij.2) = ⊤ := by
    apply top_unique
    intro f _
    clear ‹f ∈ (⊤ : Subalgebra R B)›
    induction f using MvPolynomial.induction_on with
    | C a => exact (Algebra.adjoin R _).algebraMap_mem ⟨MvPolynomial.C a, by intro σ; simp [permAction]⟩
    | add f g hf hg => exact (Algebra.adjoin R _).add_mem hf hg
    | mul_X f i hf => exact (Algebra.adjoin R _).mul_mem hf (Algebra.subset_adjoin ⟨i, rfl⟩)
  rw [ht, Algebra.top_toSubmodule] at hv
  let w : Fin (d.factorial ^ n) → Fiber k n d p := fun i => (1 : K) ⊗ₜ[R] v i
  have hw : span K (Set.range w) = ⊤ := by
    have hh := congrArg (Submodule.baseChange K) hv
    rw [Submodule.baseChange_span, Submodule.baseChange_top] at hh
    rw [← Set.range_comp] at hh
    exact hh
  haveI : Module.Finite K (Fiber k n d p) := ⟨hw ▸ Submodule.fg_span (Set.finite_range w)⟩
  have hdim : Module.finrank K (Fiber k n d p) ≤ d.factorial ^ n := by
    have hh := finrank_range_le_card (R := K) w
    unfold Set.finrank at hh
    rw [hw, finrank_top, Fintype.card_fin] at hh
    exact hh
  refine ⟨inferInstance, hdim, ?_⟩
  have hl := Submodule.length_le_length_restrictScalars K (⊤ : Submodule (Fiber k n d p) (Fiber k n d p))
  rw [Submodule.restrictScalars_top, Module.length_top, Module.length_top, Module.length_eq_finrank] at hl
  exact hl.trans (by exact_mod_cast hdim)
