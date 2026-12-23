import OMAReductions.R_Erdos101_erdos_101_R20_H2_R3_H2_R1_H1_R2_H1_R1
import Mathlib

-- Credit: @longvvy

/-!
# Encoding a local sign condition by one rational polynomial

Add rational interval tests to the given family and sum the squares of the
equations that enforce the resulting signs.
-/

open MvPolynomial
open scoped Classical

-- For a nonzero target sign, the signed value must be a reciprocal square.
private noncomputable def signEqn {R : Type} [Ring R] (b : ℝ) (x t : R) : R :=
  if b = 0 then x else (if b < 0 then -x else x) * t ^ 2 - 1

private lemma signEqn_witness (b : ℝ) : ∃ t : ℝ, signEqn b b t = 0 := by
  by_cases hb : b = 0
  · exact ⟨0, by simp [signEqn, hb]⟩
  refine ⟨(Real.sqrt |b|)⁻¹, ?_⟩
  have h : (if b < 0 then -b else b) = |b| := by
    split
    · exact (abs_of_neg ‹b < 0›).symm
    · exact (abs_of_nonneg (le_of_not_gt ‹¬ b < 0›)).symm
  rw [signEqn, if_neg hb, h, inv_pow, Real.sq_sqrt (abs_nonneg b),
    mul_inv_cancel₀ (abs_ne_zero.mpr hb), sub_self]

private lemma signEqn_sound {b x t : ℝ} (h : signEqn b x t = 0) :
    SignType.sign x = SignType.sign b := by
  by_cases hb : b = 0
  · simp [signEqn, hb] at h
    rw [h, hb]
  rw [signEqn, if_neg hb, sub_eq_zero] at h
  have hp := pos_of_mul_pos_left (h.symm ▸ zero_lt_one : 0 < (if b < 0 then -x else x) * t ^ 2)
    (sq_nonneg t)
  split at hp
  · rw [sign_neg (neg_pos.mp hp), sign_neg ‹b < 0›]
  · rw [sign_pos hp, sign_pos (lt_of_le_of_ne (le_of_not_gt ‹¬ b < 0›) (Ne.symm hb))]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20_H2_R3_H2_R1_H1_R2_H1_R1.H1 := by
  classical
  intro n P a ε hε
  choose l hla hl using fun i => exists_rat_btwn (sub_lt_self (a i) hε)
  choose r hr hra using fun i => exists_rat_btwn (lt_add_of_pos_right (a i) hε)
  -- Include both endpoints of each rational interval in the sign tests.
  let I := Fin n ⊕ Fin n ⊕ ↥P
  let f : I → MvPolynomial (Fin n) ℚ :=
    Sum.elim (fun i => X i - C (l i)) (Sum.elim (fun i => C (r i) - X i) Subtype.val)
  let b (i : I) := aeval a (f i)
  let e := Fintype.equivFin (Fin n ⊕ I)
  let j (i : Fin n) := e (.inl i)
  let k (i : I) := e (.inr i)
  let q := ∑ i : I, signEqn (b i) (rename j (f i)) (X (k i)) ^ 2
  have zeros (u : Fin (Fintype.card (Fin n ⊕ I)) → ℝ) :
      aeval u q = 0 ↔ ∀ i, signEqn (b i) (aeval (u ∘ j) (f i)) (u (k i)) = 0 := by
    simp only [q, map_sum, map_pow, signEqn, apply_ite (aeval u), map_sub, map_mul,
      map_neg, map_one, aeval_rename, aeval_X]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
    simp only [Finset.mem_univ, forall_const, sq_eq_zero_iff]
  refine ⟨_, q, j, ?_, fun u hu => ?_⟩
  · choose t ht using fun i => signEqn_witness (b i)
    let u := Sum.elim a t ∘ e.symm
    refine ⟨u, (zeros u).mpr fun i => ?_⟩
    have ha : u ∘ j = a := by ext i; simp [u, j]
    rw [ha]
    simpa [u, k, b] using ht i
  have hs := fun i => signEqn_sound ((zeros u).mp hu i)
  refine ⟨fun i => ?_, fun p hp => hs (.inr (.inr ⟨p, hp⟩))⟩
  have h₁ := hs (.inl i)
  have h₂ := hs (.inr (.inl i))
  simp [b, f, sub_pos.mpr (hl i), sub_pos.mpr (hr i), sign_eq_one_iff] at h₁ h₂
  rw [abs_lt]
  constructor <;> linarith [hla i, hra i]
