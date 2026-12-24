import OMAStatements.S_mo_488946

theorem OMA.solution : type_of% @OMA.S_mo_488946.main := by
  intro N _ x hx φ hφ
  set H : Subgroup (N ⋊[φ] Multiplicative ℤ) :=
    Subgroup.closure
      ({SemidirectProduct.inl (x 0),
        SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))} :
        Set (N ⋊[φ] Multiplicative ℤ))
  have hinl0 : SemidirectProduct.inl (x 0) ∈ H :=
    Subgroup.subset_closure (by simp)
  have hinr1 : SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) ∈ H :=
    Subgroup.subset_closure (by simp)
  have hinr : ∀ k : ℤ, SemidirectProduct.inr (Multiplicative.ofAdd k) ∈ H := by
    intro k
    have hk : SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) ^ k ∈ H :=
      H.zpow_mem hinr1 k
    simpa [← map_zpow, ← ofAdd_zsmul] using hk
  have hshift : ∀ n : ℤ, φ (Multiplicative.ofAdd n) (x 0) = x n := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have hadd : Multiplicative.ofAdd ((k : ℤ) + 1) =
          Multiplicative.ofAdd (1 : ℤ) * Multiplicative.ofAdd (k : ℤ) := by
        rw [← ofAdd_add, add_comm]
      rw [hadd, map_mul, MulAut.mul_apply, ih, hφ]
    | pred k ih =>
      have hsub : Multiplicative.ofAdd (-(k : ℤ) - 1) =
          (Multiplicative.ofAdd (1 : ℤ))⁻¹ * Multiplicative.ofAdd (-(k : ℤ)) := by
        rw [← ofAdd_neg, ← ofAdd_add, sub_eq_add_neg, add_comm]
      rw [hsub, map_mul, map_inv, MulAut.mul_apply, ih]
      have h1 := hφ (-(k : ℤ) - 1)
      rw [sub_add_cancel] at h1
      rw [← h1]
      exact MulEquiv.symm_apply_apply (φ (Multiplicative.ofAdd (1 : ℤ))) (x (-(k : ℤ) - 1))
  have hinlx : ∀ n : ℤ, SemidirectProduct.inl (x n) ∈ H := by
    intro n
    rw [← hshift n, SemidirectProduct.inl_aut, map_inv]
    exact H.mul_mem (H.mul_mem (hinr n) hinl0) (H.inv_mem (hinr n))
  have hinlN : ∀ y : N, SemidirectProduct.inl y ∈ H := by
    have hle : Subgroup.closure (Set.range x) ≤ H.comap SemidirectProduct.inl := by
      rw [Subgroup.closure_le]
      rintro y ⟨n, rfl⟩
      exact hinlx n
    rw [hx] at hle
    exact fun y => hle trivial
  rw [eq_top_iff]
  intro p _
  have hp : p = SemidirectProduct.inl p.left * SemidirectProduct.inr p.right := by
    ext <;> simp
  rw [hp]
  exact H.mul_mem (hinlN p.left) (hinr (Multiplicative.toAdd p.right))
