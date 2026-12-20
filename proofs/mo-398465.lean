import OMAStatements.S_mo_398465
import Mathlib

open OMA.S_mo_398465 in
noncomputable abbrev X398465_sph (n : ℕ) : ManifoldData where
  carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1
  topology := inferInstance
  dimension := n + 1
  compact := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  connected := by
    have h : IsConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) := by
      apply isConnected_sphere _ _ zero_le_one
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (show 1 < n + 2 by omega)
    exact isConnected_iff_connectedSpace.mp h
  hausdorff := inferInstance
  secondCountable := inferInstance
  charted := inferInstance

open OMA.S_mo_398465 in
theorem X398465_symm (n : ℕ) : Symmetric (Quotient.mk manifoldSetoid (X398465_sph n)) := by
  refine ⟨X398465_sph n, rfl, ?_⟩
  let g : (X398465_sph n).carrier ≃ₜ (X398465_sph n).carrier :=
    Homeomorph.neg (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)
  have hg2 : g ^ 2 = 1 := by
    ext x
    rw [pow_two, Homeomorph.mul_apply]
    simp [g]
  refine ⟨Subgroup.zpowers g, ?_, g, Subgroup.mem_zpowers g, ?_⟩
  · rw [finite_zpowers, isOfFinOrder_iff_pow_eq_one]
    exact ⟨2, by norm_num, hg2⟩
  · intro h
    let v : EuclideanSpace ℝ (Fin (n + 2)) := EuclideanSpace.single 0 1
    have hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 := by
      simp [v]
    have hx := DFunLike.congr_fun h (⟨v, hv⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)
    change (-(⟨v, hv⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) = ⟨v, hv⟩) at hx
    have := congrArg (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 =>
      (y : EuclideanSpace ℝ (Fin (n + 2))) 0) hx
    simp [v] at this
    norm_num at this

open OMA.S_mo_398465 in
theorem X398465_inj : Function.Injective (fun n => Quotient.mk manifoldSetoid (X398465_sph n)) := by
  intro a b h
  have := Quotient.exact h
  have h2 : (X398465_sph a).dimension = (X398465_sph b).dimension := this.1
  simp [X398465_sph] at h2
  exact h2

open OMA.S_mo_398465 in
theorem OMA.solution : type_of% @OMA.S_mo_398465.main := by
  classical
  intro base N
  let f : ℕ → Classes := fun n => Quotient.mk manifoldSetoid (X398465_sph n)
  let S : Finset Classes := (Finset.range (N * base.card + 1)).image f
  have hS : S.card = N * base.card + 1 := by
    rw [Finset.card_image_of_injective _ X398465_inj, Finset.card_range]
  refine ⟨base ∪ S, Finset.subset_union_left, ?_, ?_⟩
  · exact ⟨f 0, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simp))⟩
  · have hsub : (base ∪ S).filter (fun c => ¬ Symmetric c) ⊆ base := by
      intro c hc
      rw [Finset.mem_filter, Finset.mem_union] at hc
      rcases hc with ⟨h | h, hns⟩
      · exact h
      · exfalso
        obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 h
        exact hns (X398465_symm n)
    have h1 := Finset.card_le_card hsub
    have h2 : S.card ≤ (base ∪ S).card := Finset.card_le_card Finset.subset_union_right
    calc N * ((base ∪ S).filter (fun c => ¬ Symmetric c)).card ≤ N * base.card :=
          Nat.mul_le_mul_left _ h1
      _ ≤ (base ∪ S).card := by omega
