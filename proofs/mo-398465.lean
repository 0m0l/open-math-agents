import OMAStatements.S_mo_398465

open Metric OMA.S_mo_398465

private abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1 + 1))
private abbrev UnitSphere (n : ℕ) := sphere (0 : Model n) 1

private noncomputable def sphereManifold (n : ℕ) : ManifoldData where
  carrier := UnitSphere n
  topology := inferInstance
  dimension := n + 1
  compact := inferInstance
  connected := isConnected_iff_connectedSpace.mp (isConnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (show 1 < n + 1 + 1 by omega)) (0 : Model n) zero_le_one)
  hausdorff := inferInstance
  secondCountable := inferInstance
  charted := inferInstance

theorem OMA.solution : type_of% @OMA.S_mo_398465.main := by
  classical
  intro base N
  let cls : ℕ → Classes := fun n => Quotient.mk manifoldSetoid (sphereManifold n)
  have hInj : Function.Injective cls := by
    intro n k h
    have hh : (sphereManifold n).dimension = (sphereManifold k).dimension :=
      (Quotient.exact h).1
    change n + 1 = k + 1 at hh
    omega
  have hSymm (n : ℕ) : Symmetric (cls n) := by
    let e : UnitSphere n ≃ₜ UnitSphere n :=
      { toFun := fun x => -x
        invFun := fun x => -x
        left_inv := neg_neg
        right_inv := neg_neg
        continuous_toFun := continuous_neg
        continuous_invFun := continuous_neg }
    have hTwo : e ^ 2 = 1 := by
      rw [pow_two]
      apply Homeomorph.ext
      intro x
      change -(-x) = x
      exact neg_neg x
    letI : ConnectedSpace (UnitSphere n) := (sphereManifold n).connected
    have he : e ≠ 1 := by
      intro h
      obtain ⟨x⟩ := (inferInstance : Nonempty (UnitSphere n))
      exact ne_neg_of_mem_unit_sphere ℝ x (congrArg (fun f : UnitSphere n ≃ₜ UnitSphere n => f x) h).symm
    refine ⟨sphereManifold n, rfl, Subgroup.zpowers e, ?_, e, Subgroup.mem_zpowers e, he⟩
    exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, hTwo⟩).finite_zpowers
  let batch := (Finset.range (N * base.card + 1)).image cls
  let sample := base ∪ batch
  have hCard : batch.card = N * base.card + 1 := by
    simp [batch, Finset.card_image_of_injective _ hInj]
  have hBig : N * base.card + 1 ≤ sample.card :=
    hCard ▸ Finset.card_le_card (Finset.subset_union_right : batch ⊆ sample)
  refine ⟨sample, Finset.subset_union_left, Finset.card_pos.mp (by omega), ?_⟩
  have hFew : (sample.filter fun c => ¬ Symmetric c).card ≤ base.card := by
    apply Finset.card_le_card
    intro c hc
    obtain ⟨hm, hn⟩ := Finset.mem_filter.mp hc
    rcases Finset.mem_union.mp hm with hb | hs
    · exact hb
    · obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hs
      exact (hn (hSymm n)).elim
  exact le_trans (Nat.mul_le_mul_left N hFew) (Nat.le_of_lt (lt_of_lt_of_le (by omega) hBig))
