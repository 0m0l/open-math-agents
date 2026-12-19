import OMAStatements.S_mo_146245
import Mathlib
-- Credit: @pankajarm

theorem OMA.x217_root (x : ℝ) (n : ℕ) (hn : n ≠ 0) (h : x ^ n = 1) : x = 1 ∨ x = -1 := by
  have h1 : |x| ^ n = 1 := by rw [← abs_pow, h, abs_one]
  have h2 : |x| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg x) hn).mp h1
  rcases abs_eq (zero_le_one) |>.mp h2 with h | h
  · exact Or.inl h
  · exact Or.inr h

theorem OMA.solution : type_of% @OMA.S_mo_146245.main := by
  refine ⟨OMA.x217_root, ?_⟩
  intro V _ _ hV f n hn hf
  obtain ⟨e, he⟩ : ∃ e : V, e ≠ 0 := by
    have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
    exact exists_ne 0
  have hspan : ∀ v : V, ∃ a : ℝ, a • e = v := by
    have := (finrank_eq_one_iff_of_nonzero' e he).mp hV
    exact this
  obtain ⟨c, hc⟩ := hspan (f e)
  have hfv : ∀ v : V, f v = c • v := by
    intro v
    obtain ⟨a, rfl⟩ := hspan v
    rw [map_smul, ← hc, smul_comm]
  have hpow : ∀ m : ℕ, ∀ v : V, (f ^ m) v = c ^ m • v := by
    intro m
    induction m with
    | zero => intro v; simp
    | succ m ih => intro v; rw [pow_succ, LinearEquiv.mul_apply, hfv, ih, smul_smul, pow_succ, mul_comm]
  have hce : c ^ n • e = e := by rw [← hpow, hf]; rfl
  have hcn : c ^ n = 1 := by
    have : (c ^ n - 1) • e = 0 := by rw [sub_smul, hce, one_smul, sub_self]
    rcases smul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h he
  rcases OMA.x217_root c n hn hcn with h | h
  · left; intro v; rw [hfv, h, one_smul]
  · right; intro v; rw [hfv, h, neg_one_smul]
