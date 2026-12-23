import OMAStatements.S_mo_295336
import Mathlib

namespace OMA.Helper295336
open OMA.S_mo_295336

lemma pell_inv (n : Nat) : (pellSeq n).1 * (pellSeq n).1 - 2 * ((pellSeq n).2 * (pellSeq n).2) = 1 ∧
    1 ≤ (pellSeq n).1 ∧ 0 ≤ (pellSeq n).2 := by
  induction n with
  | zero => simp [pellSeq]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [pellSeq]
    refine ⟨by linear_combination h1, by nlinarith, by nlinarith⟩

lemma sq_two {k : Type} [Field k] (s u v : k) (hs : s * s = 2) (h : u * u - 2 * (v * v) = 0) :
    u * 1 = s * v ∨ u * 1 = -s * v := by
  have : (u - s * v) * (u + s * v) = 0 := by linear_combination h - (v*v) * hs
  rcases mul_eq_zero.mp this with h | h
  · left; linear_combination h
  · right; linear_combination h

lemma s_ne {k : Type} [Field k] (s : k) (h2 : (2 : k) ≠ 0) (hs : s * s = 2) : ¬ (s * 1 = -s * 1) := by
  intro h
  have : 2 * s = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h' | h'
  · exact h2 h'
  · rw [h'] at hs; simp at hs; exact h2 hs.symm

end OMA.Helper295336

open OMA.S_mo_295336 OMA.Helper295336 in
theorem OMA.solution : type_of% @OMA.S_mo_295336.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro R _ u v
    simp only [pellParam, pellHom]; ring
  · intro k _ s h2 hs
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; exact s_ne s h2 hs h.1
    · intro X Y _ h
      simp only [pellHom] at h
      rcases sq_two s X Y hs (by linear_combination h) with h' | h'
      · left; exact ⟨h', by ring, by ring⟩
      · right; exact ⟨h', by ring, by ring⟩
    · intro h; exact s_ne s h2 hs h
    · intro u v _ h
      simp only [pellParam] at h
      exact sq_two s u v hs h
  · intro n
    obtain ⟨h1, h2, h3⟩ := pell_inv n
    refine ⟨h1, ?_⟩
    simp only [pellSeq]; nlinarith
  · intro R _ u v
    simp only [tacParam, tacHom]; ring
  · intro k _ u v h2 hu hv hA
    simp only [tacParam]
    have hinv : (u ^ 2 - v ^ 2 * 2) * (u ^ 2 - v ^ 2 * 2)⁻¹ = 1 :=
      mul_inv_cancel₀ (by intro h; apply hA; linear_combination h)
    field_simp
    linear_combination (2 * u ^ 2) * hinv
  · intro k _ h2
    refine ⟨by simp [tacHom], ?_⟩
    intro X Y _ h
    simp only [tacHom] at h
    have : X = 0 := by
      have : 2 * (X * X * X * X) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' h2
      · simpa using h'
    subst this
    exact ⟨by ring, by ring, by ring⟩
  · intro k _ s h2 hs
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [tacParam]; rw [hs]; ring
    · simp only [tacParam]; rw [neg_mul_neg, hs]; ring
    · intro h; exact s_ne s h2 hs h
    · intro u v _ h
      simp only [tacParam] at h
      exact sq_two s u v hs (mul_self_eq_zero.mp h)
  · intro n
    obtain ⟨h1, h2, h3⟩ := pell_inv n
    simp only [tacIntSeq]
    refine ⟨by linear_combination ((pellSeq n).2 * (pellSeq n).2) * h1, ?_⟩
    simp only [pellSeq]; nlinarith
