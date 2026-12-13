import OMAStatements.S_mo_509066

open OMA.S_mo_509066 Finset
namespace Surgery509066

private theorem outside_empty {n : ℕ} (r : Fin n) (τ : P n) :
    outside r τ = ∅ ↔ Long r τ := by
  classical
  simp [outside, Long, Finset.filter_eq_empty_iff]

private theorem fiber_value {n : ℕ} (r : Fin n) (pick : P n → CutPair n)
    (W : P n → ℤ) (τ : P n) : fiber r pick W τ =
    @ite ℤ (Long r τ) (Classical.propDecidable _) (W τ) 0 := by
  classical
  by_cases h : Long r τ
  · have ho := (outside_empty r τ).2 h
    simp [fiber, allowed, h, ho]
  · have ho := mt (outside_empty r τ).1 h
    simp [fiber, allowed, h, ← Finset.sum_mul, Finset.sum_powerset_neg_one_pow_card, ho]

private theorem long_sign {n : ℕ} (r : Fin n) (τ : P n) (h : Long r τ)
    (e : CutPair n) : Equiv.Perm.sign τ = -(-1 : ℤˣ)^n := by
  classical
  have hn : (Set.univ : Set (Fin n)).Nontrivial :=
    ⟨e.val.1, Set.mem_univ _, e.val.2, Set.mem_univ _, e.property⟩
  have hc : τ.IsCycleOn Set.univ :=
    ⟨τ.bijective.bijOn_univ, fun x _ y _ => (h x).symm.trans (h y)⟩
  have hcycle : τ.IsCycle :=
    Equiv.Perm.isCycle_iff_exists_isCycleOn.mpr
      ⟨Set.univ, hn, hc, fun _ _ => Set.mem_univ _⟩
  have hs : τ.support = univ := by
    ext x
    simp [Equiv.Perm.mem_support, hc.apply_ne hn (Set.mem_univ x)]
  simpa [hs] using hcycle.sign

private theorem cut_not_long {n : ℕ} (r : Fin n) (τ : P n) (e : CutPair n)
    (h : Long r τ) : ¬ Long r (cut τ e) := by
  intro hc
  have he := (long_sign r (cut τ e) hc e).trans (long_sign r τ h e).symm
  rw [cut, map_mul, Equiv.Perm.sign_swap e.property] at he
  have hu : (-1 : ℤˣ) = 1 := mul_left_cancel (a := Equiv.Perm.sign τ) (by simp at he)
  norm_num at hu

private def canMove {n : ℕ} (r : Fin n) (pick : P n → CutPair n)
    (F : P n → ℤ) (e : CutPair n) (M : Finset (Fin n)) (τ : P n) : Prop :=
  valid r pick τ e M ∧ valid r pick (cut τ e) e M ∧ F (cut τ e) = -F τ

private noncomputable def step {n : ℕ} (r : Fin n) (pick : P n → CutPair n)
    (F : P n → ℤ) (e : CutPair n) (M : Finset (Fin n)) (τ : P n) : P n := by
  classical
  exact if canMove r pick F e M τ then cut τ e else τ

private theorem cut_twice {n : ℕ} (e : CutPair n) (τ : P n) :
    cut (cut τ e) e = τ := Equiv.mul_swap_mul_self _ _ _

private theorem solution : type_of% @OMA.S_mo_509066.main := by
  classical
  intro n r pick F
  refine ⟨fiber_value r pick, step r pick F, ?_, ?_, ?_, ?_, ?_⟩
  · intro e M τ
    by_cases h : canMove r pick F e M τ
    · have h' : canMove r pick F e M (cut τ e) := by
        obtain ⟨ha, hb, hs⟩ := h
        exact ⟨hb, by simpa [cut_twice] using ha,
          by simp [cut_twice, hs]⟩
      simp [step, h, h', cut_twice]
    · simp [step, h]
  · intro e M τ h
    by_cases hc : canMove r pick F e M τ
    · simpa [step, hc] using hc.2.1
    · simpa [step, hc] using h
  · intro e M τ ha hb hs
    have hc : canMove r pick F e M τ := ⟨ha, hb, hs⟩
    simp [step, hc]
  · intro e M τ h
    by_cases hc : canMove r pick F e M τ
    · simp [step, hc, weight, hc.2.2]
    · simp [step, hc] at h
  · intro τ h hs
    have hc : canMove r pick F (pick τ) ∅ τ :=
      ⟨⟨Or.inr rfl, empty_subset _⟩,
       ⟨Or.inl (cut_not_long r τ (pick τ) h), empty_subset _⟩, hs⟩
    simp [step, hc]

end Surgery509066

theorem OMA.solution : type_of% @OMA.S_mo_509066.main := Surgery509066.solution
