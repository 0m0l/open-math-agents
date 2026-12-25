import OMAStatements.S_mo_195716
import Mathlib

open OMA.S_mo_195716

theorem OMA.solution : type_of% @OMA.S_mo_195716.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro τ him
    have hiff : ∀ a b : ℤ, (a : ℂ) + (b : ℂ) * τ = 0 ↔ a = 0 ∧ b = 0 := by
      intro a b
      constructor
      · intro h
        have hre := congrArg Complex.re h
        have him' := congrArg Complex.im h
        simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.intCast_im,
          zero_mul, sub_zero, Complex.zero_re, Complex.add_im, Complex.mul_im, add_zero,
          Complex.zero_im] at hre him'
        rw [zero_add] at him'
        have hb0 : (b : ℝ) = 0 := (mul_eq_zero.mp him').resolve_right him.ne'
        have hb : b = 0 := by exact_mod_cast hb0
        subst hb
        simp only [Int.cast_zero, zero_mul, add_zero] at hre
        have ha : a = 0 := by exact_mod_cast hre
        exact ⟨ha, rfl⟩
      · rintro ⟨rfl, rfl⟩; simp
    refine ⟨hiff, ?_⟩
    rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h
    have hsub : ((a1 - a2 : ℤ) : ℂ) + ((b1 - b2 : ℤ) : ℂ) * τ = 0 := by
      push_cast; linear_combination h
    obtain ⟨ha, hb⟩ := (hiff (a1 - a2) (b1 - b2)).mp hsub
    exact Prod.ext (sub_eq_zero.mp ha) (sub_eq_zero.mp hb)
  · intro n hn τ
    refine ⟨{
      toFun := fun ⟨z, hz⟩ =>
        (⟨fun i => z i - z ⟨0, by omega⟩, ⟨sub_self _, fun i j hij => by
          have : (z i - z ⟨0, by omega⟩) - (z j - z ⟨0, by omega⟩) = z i - z j := by ring
          rw [this]; exact hz i j hij⟩⟩, z ⟨0, by omega⟩)
      invFun := fun ⟨⟨w, _, hw⟩, c⟩ =>
        ⟨fun i => w i + c, fun i j hij => by
          have : (w i + c) - (w j + c) = w i - w j := by ring
          rw [this]; exact hw i j hij⟩
      left_inv := fun ⟨z, _⟩ => Subtype.ext (funext fun i => by dsimp only; ring)
      right_inv := fun ⟨⟨w, hw0, _⟩, c⟩ => by
        apply Prod.ext
        · apply Subtype.ext; funext i; change (w i + c) - (w ⟨0, by omega⟩ + c) = w i
          rw [hw0]; ring
        · change w ⟨0, by omega⟩ + c = c; rw [hw0, zero_add] }⟩
  · intro τ
    constructor
    · ext z
      simp only [tor1nFiber, configN, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hz0, _⟩; funext i
        have hi : i = ⟨0, by omega⟩ := Subsingleton.elim i _
        rw [hi]; exact hz0
      · rintro rfl
        exact ⟨rfl, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
    · refine ⟨{
        toFun := fun ⟨z, hz0, hz⟩ => ⟨z 1, by
          have h := hz 1 0 (by decide)
          have h0 : z 0 = 0 := hz0
          rwa [h0, sub_zero] at h⟩
        invFun := fun ⟨w, hw⟩ => ⟨![0, w], rfl, fun i j hij => by
          fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · change (0 : ℂ) - w ∉ periodLattice τ
            rw [zero_sub]
            exact fun hneg => hw (by
              have := (periodLattice τ).neg_mem hneg
              rwa [neg_neg] at this)
          · change w - 0 ∉ periodLattice τ; rwa [sub_zero]
          · exact absurd rfl hij⟩
        left_inv := fun ⟨z, hz0, _⟩ => Subtype.ext (funext fun i => by
          fin_cases i
          · exact hz0.symm
          · rfl)
        right_inv := fun ⟨_, _⟩ => rfl }⟩
  · intro g n hg hn
    unfold dimTor
    refine ⟨fun hg1 => by simp [hg1], fun hg2 => by rw [if_neg (by omega)],
      by norm_num, ?_⟩
    by_cases hg1 : g = 1
    · simp [hg1]
    · simp [hg1]; omega
  · exact ⟨1, -1, Or.inl (by decide), by push_cast; ring⟩
