import OMAStatements.S_mo_403119
import Mathlib.GroupTheory.OrderOfElement

namespace OMA.QuadraticRefinementProof

open OMA.S_mo_403119

variable {A : Type} [AddCommGroup A]

private lemma map_zero_one (f : A → Circle)
    (hf : ∀ x y, f (x + y) = f x * f y) : f 0 = 1 := by
  have h := hf 0 0
  rw [zero_add] at h
  exact mul_left_cancel (show f 0 * f 0 = f 0 * 1 by simpa only [mul_one] using h.symm)

private lemma map_neg_inv (f : A → Circle)
    (hf : ∀ x y, f (x + y) = f x * f y) (x : A) : f (-x) = (f x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← hf, add_neg_cancel, map_zero_one f hf]

private lemma map_nsmul_pow (f : A → Circle)
    (hf : ∀ x y, f (x + y) = f x * f y) (x : A) (n : ℕ) :
    f (n • x) = f x ^ n := by
  induction n with
  | zero => simp [map_zero_one f hf]
  | succ n ih => rw [succ_nsmul, hf, ih, pow_succ]

private lemma pow_card_one [Fintype A] (f : A → Circle)
    (hf : ∀ x y, f (x + y) = f x * f y) (x : A) : f x ^ Fintype.card A = 1 := by
  rw [← map_nsmul_pow f hf, card_nsmul_eq_zero, map_zero_one f hf]

private lemma quad_add {b : A → A → Circle} {q : A → Circle}
    (hq : IsQuadRefinement b q) (x y : A) :
    q (x + y) = b x y * q y * q x := by
  rw [← mul_inv_eq_iff_eq_mul, ← mul_inv_eq_iff_eq_mul]
  exact hq.2.2 x y

private lemma ratio {b : A → A → Circle} {p q : A → Circle}
    (hp : IsQuadRefinement b p) (hq : IsQuadRefinement b q) :
    (∀ x y, p (x + y) * (q (x + y))⁻¹ =
      (p x * (q x)⁻¹) * (p y * (q y)⁻¹)) ∧
    (∀ x, (p x * (q x)⁻¹) ^ 2 = 1) := by
  have hadd (x y : A) : p (x + y) * (q (x + y))⁻¹ =
      (p x * (q x)⁻¹) * (p y * (q y)⁻¹) := by
    rw [quad_add hp, quad_add hq]
    simp only [mul_inv_rev]
    calc
      _ = (b x y * (b x y)⁻¹) * ((p x * (q x)⁻¹) * (p y * (q y)⁻¹)) := by
        ac_rfl
      _ = _ := by simp
  refine ⟨hadd, fun x => ?_⟩
  have h := hadd x (-x)
  rw [add_neg_cancel, hp.1, hq.1, hp.2.1, hq.2.1, inv_one, mul_one] at h
  exact (pow_two _).trans h.symm

private lemma twist {b : A → A → Circle} {q χ : A → Circle}
    (hq : IsQuadRefinement b q) (hm : ∀ x y, χ (x + y) = χ x * χ y)
    (hs : ∀ x, χ x ^ 2 = 1) : IsQuadRefinement b (fun x => q x * χ x) := by
  refine ⟨?_, ?_, ?_⟩
  · change q 0 * χ 0 = 1
    rw [hq.1, map_zero_one χ hm, mul_one]
  · intro x
    have h : χ x = (χ x)⁻¹ :=
      eq_inv_of_mul_eq_one_right (by simpa only [pow_two] using hs x)
    dsimp only
    rw [hq.2.1, map_neg_inv χ hm, ← h]
  · intro x y
    dsimp only
    rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, quad_add hq, hm]
    ac_rfl

private lemma odd_refinement [Fintype A] {b : A → A → Circle}
    (hb : IsSymmBicharacter b) (ho : Odd (Fintype.card A)) :
    ∃! q : A → Circle, IsQuadRefinement b q := by
  obtain ⟨k, hk⟩ := odd_iff_exists_bit1.mp ho
  have hright (x y z : A) : b x (y + z) = b x y * b x z := by
    rw [hb.2 x (y + z), hb.1, hb.2 y x, hb.2 z x]
  have hzero (y : A) : b 0 y = 1 := map_zero_one (fun x => b x y) (fun x z => hb.1 x z y)
  have hneg (x y : A) : b (-x) y = (b x y)⁻¹ :=
    map_neg_inv (fun z => b z y) (fun z w => hb.1 z w y) x
  let q (x : A) : Circle := b x x ^ (k + 1)
  have hq : IsQuadRefinement b q := by
    refine ⟨by simp [q, hzero], ?_, ?_⟩
    · intro x
      dsimp only [q]
      rw [hneg, hb.2 x (-x), hneg, inv_inv]
    · intro x y
      have hcard := pow_card_one (fun z => b z y) (fun z w => hb.1 z w y) x
      have hcross : b x y ^ (k + 1) * b x y ^ (k + 1) = b x y := by
        rw [← pow_add, show (k + 1) + (k + 1) = Fintype.card A + 1 by omega,
          pow_succ, hcard, one_mul]
      dsimp only [q]
      rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul,
        hb.1, hright x, hright y, hb.2 y x]
      simp only [mul_pow]
      calc
        _ = (b x y ^ (k + 1) * b x y ^ (k + 1)) *
            b y y ^ (k + 1) * b x x ^ (k + 1) := by ac_rfl
        _ = _ := by rw [hcross]
  refine ⟨q, hq, fun p hp => ?_⟩
  funext x
  obtain ⟨hm, hs⟩ := ratio hp hq
  have h := pow_card_one (fun z => p z * (q z)⁻¹) hm x
  rw [hk, pow_add, pow_mul, hs, one_pow, one_mul, pow_one] at h
  exact eq_of_mul_inv_eq_one h

end OMA.QuadraticRefinementProof

theorem OMA.solution : type_of% @OMA.S_mo_403119.main := by
  intro A _ _ b hb
  refine ⟨?_, ?_, OMA.QuadraticRefinementProof.odd_refinement hb⟩
  · intro p q hp hq
    exact OMA.QuadraticRefinementProof.ratio hp hq
  · intro q χ hq hm hs
    exact OMA.QuadraticRefinementProof.twist hq hm hs
