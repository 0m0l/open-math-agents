import OMAStatements.S_mo_270436
import Mathlib

open OMA.S_mo_270436 Filter

theorem OMA.solution : type_of% @OMA.S_mo_270436.main := by
  intro G _ _ w hw
  have key : LO G ↔ ∀ n, ∃ r, Good w n r := by
    constructor
    · rintro ⟨o, ho⟩ n
      letI : LinearOrder G := o
      have inv : ∀ a b : G, a ≤ b ↔ 1 ≤ a⁻¹ * b := by
        intro a b
        constructor
        · intro h
          have h' : a⁻¹ * a ≤ a⁻¹ * b := ho a⁻¹ a b h
          rwa [inv_mul_cancel] at h'
        · intro h
          have h' : a * 1 ≤ a * (a⁻¹ * b) := ho a 1 (a⁻¹ * b) h
          rwa [mul_one, mul_inv_cancel_left] at h'
      refine ⟨fun i j => decide (w i ≤ w j), ?_, ?_, ?_, ?_⟩
      · intro i j
        simp only [decide_eq_true_eq]
        constructor
        · intro h
          exact le_antisymm h.1 h.2
        · intro h
          rw [h]
          exact ⟨le_refl _, le_refl _⟩
      · intro i j
        simp only [decide_eq_true_eq]
        exact le_total _ _
      · intro i j k h1 h2
        simp only [decide_eq_true_eq] at h1 h2 ⊢
        exact le_trans h1 h2
      · intro i j k l h
        apply decide_eq_decide.mpr
        rw [inv (w i) (w j), inv (w k) (w l), h]
    · intro h
      choose r hr using h
      let U : Ultrafilter ℕ := Ultrafilter.of atTop
      have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
      have big : ∀ i : ℕ, ∀ᶠ n in (U : Filter ℕ), i < n :=
        fun i => hU (eventually_gt_atTop i)
      let R : ℕ → ℕ → Prop := fun i j =>
        ∀ᶠ n in (U : Filter ℕ), ∃ (hi : i < n) (hj : j < n), r n ⟨i, hi⟩ ⟨j, hj⟩ = true
      have total : ∀ i j, R i j ∨ R j i := by
        intro i j
        apply Ultrafilter.eventually_or.mp
        filter_upwards [big i, big j] with n hi hj
        rcases (hr n).2.1 ⟨i, hi⟩ ⟨j, hj⟩ with h | h
        · exact Or.inl ⟨hi, hj, h⟩
        · exact Or.inr ⟨hj, hi, h⟩
      have trans : ∀ i j k, R i j → R j k → R i k := by
        intro i j k h1 h2
        filter_upwards [h1, h2] with n a b
        obtain ⟨hi, hj, a⟩ := a
        obtain ⟨_, hk, b⟩ := b
        exact ⟨hi, hk, (hr n).2.2.1 _ _ _ a b⟩
      have antisymm : ∀ i j, R i j → R j i → w i = w j := by
        intro i j h1 h2
        have h3 : ∀ᶠ n in (U : Filter ℕ), w i = w j := by
          filter_upwards [h1, h2] with n a b
          obtain ⟨hi, hj, a⟩ := a
          obtain ⟨_, _, b⟩ := b
          exact ((hr n).1 ⟨i, hi⟩ ⟨j, hj⟩).mp ⟨a, b⟩
        obtain ⟨_, h4⟩ := h3.exists
        exact h4
      have refl : ∀ i, R i i := by
        intro i
        rcases total i i with h | h <;> exact h
      have invar : ∀ i j k l, (w i)⁻¹ * w j = (w k)⁻¹ * w l → R i j → R k l := by
        intro i j k l e h1
        filter_upwards [h1, big k, big l] with n a hk hl
        obtain ⟨hi, hj, a⟩ := a
        refine ⟨hk, hl, ?_⟩
        rw [← (hr n).2.2.2 ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ ⟨l, hl⟩ e]
        exact a
      choose s hs using hw
      let o : LinearOrder G :=
        { le := fun a b => R (s a) (s b)
          le_refl := fun a => refl _
          le_trans := fun a b c h1 h2 => trans _ _ _ h1 h2
          le_antisymm := fun a b h1 h2 => by
            have h := antisymm _ _ h1 h2
            rwa [hs, hs] at h
          le_total := fun a b => total _ _
          toDecidableLE := Classical.decRel _ }
      refine ⟨o, ?_⟩
      intro a b c hbc
      show R (s (a * b)) (s (a * c))
      refine invar (s b) (s c) _ _ ?_ hbc
      simp only [hs]
      group
  rw [key, not_forall]
  apply exists_congr
  intro n
  simp [rejects]
