import OMAStatements.S_mo_262823

theorem OMA.solution : type_of% @OMA.S_mo_262823.main := by
  let a : (Zsqrtd 2)ˣ := ⟨⟨1, 1⟩, ⟨-1, 1⟩, rfl, rfl⟩
  let b : (Zsqrtd 2)ˣ := ⟨⟨1, -1⟩, ⟨-1, -1⟩, rfl, rfl⟩
  refine ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ?_⟩
  intro u v hu hv
  have hua : u = a := Units.ext hu
  have hvb : v = b := Units.ext hv
  subst u
  subst v
  have hab : a * b = -1 := Units.ext rfl
  constructor
  · -- Both a and its inverse are positive in the order with √2 > 0.
    have pow_nonneg (x : Zsqrtd 2) (hx : Zsqrtd.Nonneg (d := 2) x) (n : ℕ) :
        Zsqrtd.Nonneg (d := 2) (x ^ n) := by
      induction n with
      | zero =>
        rw [pow_zero]
        decide
      | succ n ih =>
        rw [pow_succ]
        exact Zsqrtd.nonneg_mul ih hx
    have ha : Zsqrtd.Nonneg (d := 2) (a : Zsqrtd 2) := by decide
    have hai : Zsqrtd.Nonneg (d := 2) (↑a⁻¹ : Zsqrtd 2) := by decide
    have hb : ¬ Zsqrtd.Nonneg (d := 2) (b : Zsqrtd 2) := by decide
    intro h
    have hmem : b ∈ Subgroup.zpowers a := h.symm ▸ Subgroup.mem_zpowers b
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    apply hb
    rw [← hk]
    cases k with
    | ofNat n =>
      change Zsqrtd.Nonneg (d := 2) (↑(a ^ (n : ℤ)) : Zsqrtd 2)
      rw [zpow_natCast, Units.val_pow_eq_pow_val]
      exact pow_nonneg _ ha n
    | negSucc n =>
      rw [zpow_negSucc, Units.inv_pow_eq_pow_inv]
      exact pow_nonneg _ hai (n + 1)
  · -- The product ab = -1 expresses each generator using the other and -1.
    have inclusion (x y : (Zsqrtd 2)ˣ) (hxy : x * y = -1) :
        Subgroup.closure {-1, x} ≤ Subgroup.closure {-1, y} := by
      rw [Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      have hn : -1 ∈ Subgroup.closure ({-1, y} : Set (Zsqrtd 2)ˣ) :=
        Subgroup.subset_closure (by simp)
      have hy : y ∈ Subgroup.closure ({-1, y} : Set (Zsqrtd 2)ˣ) :=
        Subgroup.subset_closure (by simp)
      have hx : x = -1 * y⁻¹ := by rw [← hxy, mul_assoc, mul_inv_cancel, mul_one]
      exact ⟨hn, hx ▸ Subgroup.mul_mem _ hn (Subgroup.inv_mem _ hy)⟩
    exact le_antisymm (inclusion a b hab) (inclusion b a (by rwa [mul_comm]))
