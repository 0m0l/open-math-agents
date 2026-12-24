import OMAStatements.S_mo_222107
import Mathlib
-- Credit: @pankajarm

namespace OMA.X222107

open OMA.S_mo_222107

theorem part1 {Λ I : Type} (D : BGGReciprocityData Λ I) :
    (∀ lam : Λ, VermaIsProjective D lam → IsDominant D lam) ∧
      (∀ lam : Λ, VermaIsProjective D lam ↔ ∀ μ : Λ, μ ≠ lam → D.jhMult μ lam = 0) ∧
      ((∀ μ lam : Λ, 0 < D.jhMult μ lam → μ ≠ lam → ¬ IsDominant D lam) →
        ∀ lam : Λ, VermaIsProjective D lam ↔ IsDominant D lam) := by
  have A : ∀ lam : Λ, VermaIsProjective D lam → IsDominant D lam := by
    intro lam h i hi
    have h1 := h (D.dotRefl i lam) (D.dotRefl_ne_of_neg lam i hi)
    rw [D.bgg_reciprocity] at h1
    have := D.verma_embed lam i hi
    omega
  refine ⟨A, ?_, ?_⟩
  · intro lam
    unfold VermaIsProjective
    simp only [D.bgg_reciprocity]
  · intro hU lam
    refine ⟨A lam, fun hd μ hμ => ?_⟩
    rw [D.bgg_reciprocity]
    by_contra hc
    exact hU μ lam (Nat.pos_of_ne_zero hc) hμ hd

theorem part2 (μ : Int) (v : Nat → Int) :
    seqBracket (sl2H μ) (sl2E μ) v = seqSmul 2 (sl2E μ v) ∧
      seqBracket (sl2H μ) sl2F v = seqSmul (-2) (sl2F v) ∧
      seqBracket (sl2E μ) sl2F v = sl2H μ v := by
  refine ⟨?_, ?_, ?_⟩
  · funext k
    simp only [seqBracket, seqSmul, sl2H, sl2E]
    simp only [Int.ofNat_eq_natCast]
    push_cast
    ring
  · funext k
    cases k with
    | zero => simp [seqBracket, seqSmul, sl2H, sl2F]
    | succ j =>
      simp only [seqBracket, seqSmul, sl2H, sl2F]
      simp only [Int.ofNat_eq_natCast]
      push_cast
      ring
  · funext k
    cases k with
    | zero => simp [seqBracket, sl2H, sl2E, sl2F]
    | succ j =>
      simp only [seqBracket, sl2H, sl2E, sl2F]
      simp only [Int.ofNat_eq_natCast]
      push_cast
      ring

theorem part3 (lam : Int) (hl : lam ≤ -2) :
    (∀ v₁ v₂ : Nat → Int, vermaEmbed lam v₁ = vermaEmbed lam v₂ → v₁ = v₂) ∧
      vermaEmbed lam (pbwBasis 0) = pbwBasis (-(lam + 1)).toNat ∧
      (∀ v : Nat → Int,
        vermaEmbed lam (sl2H lam v) = sl2H (-lam - 2) (vermaEmbed lam v) ∧
        vermaEmbed lam (sl2F v) = sl2F (vermaEmbed lam v) ∧
        vermaEmbed lam (sl2E lam v) = sl2E (-lam - 2) (vermaEmbed lam v)) := by
  set m := (-(lam + 1)).toNat with hm
  have hm' : (m : Int) = -lam - 1 := by rw [hm]; omega
  have hm1 : 1 ≤ m := by omega
  have E : ∀ v : Nat → Int, ∀ k, vermaEmbed lam v k = if k < m then 0 else v (k - m) := by
    intro v k; rfl
  refine ⟨?_, ?_, ?_⟩
  · intro v₁ v₂ h
    funext k
    have := congrFun h (k + m)
    rw [E, E] at this
    simpa using this
  · funext k
    rw [E]
    simp only [pbwBasis]
    split_ifs <;> omega
  · intro v
    refine ⟨?_, ?_, ?_⟩
    · funext k
      rw [E]
      simp only [sl2H]
      rw [E]
      split_ifs with h1
      · simp
      · congr 1
        simp only [Int.ofNat_eq_natCast]
        push_cast [Nat.cast_sub (not_lt.mp h1)]
        omega
    · funext k
      rw [E]
      cases k with
      | zero => simp [sl2F]
      | succ j =>
        simp only [sl2F]
        rw [E]
        by_cases h1 : j + 1 < m
        · rw [if_pos h1, if_pos (by omega)]
        · rw [if_neg h1]
          by_cases h2 : j + 1 = m
          · rw [if_pos (by omega), show j + 1 - m = 0 by omega]
          · rw [if_neg (by omega), show j + 1 - m = (j - m) + 1 by omega]
    · funext k
      rw [E]
      simp only [sl2E]
      rw [E]
      by_cases h1 : k < m
      · rw [if_pos h1]
        by_cases h2 : k + 1 < m
        · rw [if_pos h2]; ring
        · have : ((-lam - 2) - Int.ofNat k) = 0 := by
            simp only [Int.ofNat_eq_natCast]; omega
          rw [this]; ring
      · rw [if_neg h1, if_neg (by omega), show k + 1 - m = k - m + 1 by omega]
        simp only [Int.ofNat_eq_natCast]
        push_cast [Nat.cast_sub (not_lt.mp h1)]
        rw [hm']
        ring

theorem part3b (lam μ : Int) (k : Nat) (hl : -1 ≤ lam) (hk : 1 ≤ k)
    (h : sl2E μ (pbwBasis k) = (fun _ => 0)) : μ - 2 * Int.ofNat k ≠ lam := by
  have := congrFun h (k - 1)
  simp only [sl2E, pbwBasis, show k - 1 + 1 = k by omega, if_true, mul_one] at this
  simp only [Int.ofNat_eq_natCast] at this ⊢
  rcases mul_eq_zero.mp this with h1 | h1
  · push_cast [Nat.cast_sub hk] at h1; omega
  · push_cast [Nat.cast_sub hk] at h1; omega

theorem part4 :
    (∀ lam : Int, IsDominant sl2BGGData lam ↔ -1 ≤ lam) ∧
      (∀ lam : Int, VermaIsProjective sl2BGGData lam ↔ -1 ≤ lam) ∧
      VermaIsProjective sl2BGGData 0 ∧
      VermaIsProjective sl2BGGData (-1) ∧
      ¬ VermaIsProjective sl2BGGData (-2) := by
  have A : ∀ lam : Int, IsDominant sl2BGGData lam ↔ -1 ≤ lam := by
    intro lam
    simp only [IsDominant, sl2BGGData]
    constructor
    · intro h; have := h (); omega
    · intro h _; omega
  have B : ∀ lam : Int, VermaIsProjective sl2BGGData lam ↔ -1 ≤ lam := by
    intro lam
    simp only [VermaIsProjective, sl2BGGData]
    constructor
    · intro h
      by_contra hc
      have := h (-lam - 2) (by omega)
      rw [if_pos (Or.inr ⟨by omega, by omega⟩)] at this
      exact one_ne_zero this
    · intro h μ hμ
      rw [if_neg]
      omega
  exact ⟨A, B, (B 0).2 (by norm_num), (B (-1)).2 (by norm_num),
    fun h => absurd ((B (-2)).1 h) (by norm_num)⟩

theorem solution' : type_of% @OMA.S_mo_222107.main :=
  ⟨fun D => part1 D, part2, part3, part3b, part4⟩

end OMA.X222107

theorem OMA.solution : type_of% @OMA.S_mo_222107.main := OMA.X222107.solution'
