import OMAStatements.S_mo_75395

theorem OMA.solution : type_of% @OMA.S_mo_75395.main := by
  classical
  intro n E _ _ L b S
  let φ : L → (Fin n → ZMod 2) := fun x i => ((b.repr x i : ℤ) : ZMod 2)
  have hadd : ∀ x y, φ (x + y) = φ x + φ y := by
    intro x y
    funext i
    simp [φ]
  have hsub : ∀ x y, φ (x - y) = φ x - φ y := by
    intro x y
    funext i
    simp [φ]
  have hhalf : ∀ x : L, φ x = 0 → ∃ z : L, x = z + z := by
    intro x hx
    have hdvd : ∀ i, (2 : ℤ) ∣ b.repr x i := fun i =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (congrFun hx i)
    refine ⟨∑ i, (b.repr x i / 2) • b i, ?_⟩
    rw [← Finset.sum_add_distrib]
    conv_lhs => rw [← b.sum_repr x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_smul]
    congr 1
    obtain ⟨k, hk⟩ := hdvd i
    rw [hk]
    omega
  have hnz : ∀ x : L, x ≠ 0 → (x : E) ≠ 0 := fun x hx => by simpa using hx
  have hn2 : ∀ z : L, ‖((z + z : L) : E)‖ = 2 * ‖(z : E)‖ := by
    intro z
    rw [Submodule.coe_add, ← two_smul ℝ, norm_smul]
    norm_num
  have hmin : ∀ x y : S, ‖(x.1 : E)‖ = ‖(y.1 : E)‖ := fun x y =>
    le_antisymm (x.2.2 _ y.2.1) (y.2.2 _ x.2.1)
  have key : ∀ x y : S, φ x.1 = φ y.1 → y.1 = x.1 ∨ y.1 = -x.1 := by
    intro x y hxy
    obtain ⟨z, hz⟩ := hhalf (x.1 - y.1) (by rw [hsub, hxy, sub_self])
    obtain ⟨w, hw⟩ := hhalf (x.1 + y.1) (by
      rw [hadd, hxy]
      funext i
      exact CharTwo.add_self_eq_zero _)
    by_cases hz0 : z = 0
    · left
      rw [hz0, add_zero] at hz
      exact (sub_eq_zero.1 hz).symm
    by_cases hw0 : w = 0
    · right
      rw [hw0, add_zero] at hw
      rw [← sub_eq_zero, sub_neg_eq_add, add_comm]
      exact hw
    exfalso
    have h1 := x.2.2 z hz0
    have h2 := x.2.2 w hw0
    have hp : 0 < ‖(x.1 : E)‖ := norm_pos_iff.2 (hnz _ x.2.1)
    have hzz : ‖(x.1 : E) - y.1‖ = 2 * ‖(z : E)‖ := by rw [← hn2, ← hz, Submodule.coe_sub]
    have hww : ‖(x.1 : E) + y.1‖ = 2 * ‖(w : E)‖ := by rw [← hn2, ← hw, Submodule.coe_add]
    have hpar := norm_add_sq_real (x.1 : E) (y.1 : E)
    have hpar2 := norm_sub_sq_real (x.1 : E) (y.1 : E)
    have hxy' := hmin x y
    rw [hzz] at hpar2
    rw [hww] at hpar
    rw [← hxy'] at hpar hpar2
    nlinarith [mul_le_mul h1 h1 (norm_nonneg _) (norm_nonneg _),
      mul_le_mul h2 h2 (norm_nonneg _) (norm_nonneg _), mul_pos hp hp]
  have hne0 : ∀ x : S, φ x.1 ≠ 0 := by
    intro x hx
    obtain ⟨z, hz⟩ := hhalf _ hx
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact x.2.1 (by simpa using hz)
    have h1 := x.2.2 z hz0
    have hp := norm_pos_iff.2 (hnz _ hz0)
    have : ‖(x.1 : E)‖ = 2 * ‖(z : E)‖ := by rw [← hn2, ← hz]
    linarith
  let r : (Fin n → ZMod 2) → L := fun v => if h : ∃ s : S, φ s.1 = v then h.choose.1 else 0
  let ψ : S → {v : Fin n → ZMod 2 // v ≠ 0} × Bool := fun x =>
    (⟨φ x.1, hne0 x⟩, decide (x.1 = r (φ x.1)))
  have hinj : Function.Injective ψ := by
    intro x y h
    simp only [ψ, Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [← h1] at h2
    have hr : ∃ s : S, φ s.1 = φ x.1 := ⟨x, rfl⟩
    have hR : r (φ x.1) = hr.choose.1 := dif_pos hr
    have hiff : x.1 = r (φ x.1) ↔ y.1 = r (φ x.1) := by simpa using h2
    apply Subtype.ext
    rcases key x y h1 with h | h
    · exact h.symm
    rcases key x hr.choose hr.choose_spec.symm with h' | h'
    · rw [← hR] at h'
      exact h'.symm.trans (hiff.1 h'.symm).symm
    · rw [← hR] at h'
      have hy : y.1 = r (φ x.1) := h.trans h'.symm
      exact (hiff.2 hy).trans hy.symm
  have hfin : Finite S := Finite.of_injective ψ hinj
  refine ⟨hfin, ?_⟩
  calc Nat.card S ≤ Nat.card ({v : Fin n → ZMod 2 // v ≠ 0} × Bool) :=
        Nat.card_le_card_of_injective ψ hinj
    _ = 2 * (2 ^ n - 1) := by
      simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, ZMod.card]
      ring
