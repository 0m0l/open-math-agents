import OMAStatements.S_mo_289524
import Mathlib

open OMA.S_mo_289524

namespace WeierstrassProof

variable {R : Type} [CommRing R]

private lemma weights
    (h2 : ∀ a b : R, 2 * a = 2 * b → a = b)
    (h3 : ∀ a b : R, 3 * a = 3 * b → a = b)
    {l m r s t a b c d : R} (hl : l * m = 1)
    (h : IsWeierstrassTransform l r s t a b c d) :
    r = 0 ∧ s = 0 ∧ t = 0 ∧ c = l ^ 4 * a ∧ d = l ^ 6 * b := by
  obtain ⟨hs, ht, hr, hc, hd⟩ := h
  have hu := IsUnit.of_mul_eq_one m hl
  have kill (x : R) (hx : 2 * l ^ 3 * x = 0) : x = 0 := by
    apply (hu.pow 3).mul_left_cancel
    apply h2
    rw [← mul_assoc, hx, mul_zero, mul_zero]
  have es := kill s hs
  have et := kill t ht
  subst s t
  have er : r = 0 := by
    apply (hu.pow 4).mul_left_cancel
    apply h3
    rw [← mul_assoc, mul_zero, mul_zero]
    simpa using hr
  subst r
  refine ⟨rfl, rfl, rfl, ?_, by simpa using hd⟩
  apply (hu.pow 2).mul_left_cancel
  calc
    l ^ 2 * c = l ^ 6 * a := by simpa using hc
    _ = l ^ 2 * (l ^ 4 * a) := by ring

private lemma disc (l a b : R) :
    weierstrassDisc (l ^ 4 * a) (l ^ 6 * b) = l ^ 12 * weierstrassDisc a b := by
  unfold weierstrassDisc
  ring

private lemma scalar (k : ℕ) (c : R) (f : R → R) (M : Fin 2 → Fin 2 → R)
    (z q : R) (hc : ∀ a b : R, c * a = c * b → a = b) :
    IsWeightSection k (fun x => c * f x) M z q ↔ IsWeightSection k f M z q := by
  unfold IsWeightSection
  rw [mul_left_comm _ c (f z)]
  exact ⟨hc _ _, congrArg (c * ·)⟩

end WeierstrassProof

open WeierstrassProof

theorem OMA.solution : type_of% @OMA.S_mo_289524.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ h2 h3 l m r s t a b c d hl h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := weights h2 h3 hl h
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, disc l a b, ?_, ?_⟩
    · intro x y
      unfold weierstrassPoly
      ring
    · rw [pow_succ m 2, ← mul_assoc, ← mul_pow, hl, one_pow, one_mul]
    · intro f g
      constructor
      · rintro rfl
        rw [mul_left_comm, hl, mul_one]
      · rintro rfl
        rw [mul_right_comm, hl, one_mul]
  · intro R _ I u v hu
    obtain ⟨inv, diag, comp⟩ := hu
    have unit (i j : I) := IsUnit.of_mul_eq_one (v i j) (inv i j)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      refine ⟨?_, ?_, ?_⟩
      · intro i j
        simp only [cocyclePow, ← mul_pow, inv, one_pow]
      · intro i
        simp [cocyclePow, diag]
      · intro i j n
        simp only [cocyclePow, ← mul_pow, comp]
    · refine ⟨fun i j => (mul_comm _ _).trans (inv i j), ?_, ?_⟩
      · intro i
        simpa [diag] using inv i i
      · intro i j k
        apply (unit i k).mul_left_cancel
        rw [inv, ← comp i j k, mul_mul_mul_comm, inv, inv, one_mul]
    · intro s
      simp [IsSection, cocyclePow]
    · intro s t hs ht i j
      dsimp [cocyclePow]
      rw [hs i j, ht i j, mul_mul_mul_comm, inv, pow_zero]
    · intro a b s t hs ht i j
      dsimp only
      rw [hs i j, ht i j, mul_mul_mul_comm]
      simp only [cocyclePow, pow_add]
    · intro k c s t hs ht i j
      dsimp only
      rw [hs i j, ht i j]
      ring
    · intro h2 h3 r s t a b h
      have hw (i j : I) := (weights h2 h3 (inv i j) (h i j)).2.2.2
      refine ⟨fun i j => (hw i j).1, fun i j => (hw i j).2, ?_⟩
      intro i j
      dsimp only
      rw [(hw i j).1, (hw i j).2]
      exact disc _ _ _
  · intro R _
    refine ⟨?_, ?_, ?_⟩
    · intro M N z q h
      unfold autFactor at h ⊢
      unfold mat2Mul mobiusAct
      rw [add_mul (M 1 0 * _) (M 1 1), mul_assoc (M 1 0),
        mul_assoc _ q, mul_comm q, h, mul_one]
      ring
    · intro k l m w v h
      rw [mul_pow, mul_mul_mul_comm, ← mul_pow, mul_comm m l, h, one_pow, one_mul]
    · intro M z q f g
      exact ⟨scalar 4 60 f M z q, scalar 6 140 g M z q⟩
