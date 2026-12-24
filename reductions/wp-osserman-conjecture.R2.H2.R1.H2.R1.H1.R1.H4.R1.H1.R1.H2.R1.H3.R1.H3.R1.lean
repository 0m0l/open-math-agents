import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-
Stunted projective spaces: from a homotopy section of the pinch to complex K-theory.

Write n = 2^k m with m odd, L for the complexified tautological line bundle of RP^(2k+2) and
nu = L - 1. Proved here: a homotopy section of the pinch gives 2k+3 orthonormal vectors in R^n that
depend continuously on a point of the unit sphere, with the first vector homotopic to the identity
(compose the section with the reflection frames). Also proved: if n = 2 j, then (3^j - 1)/2 is an odd
multiple of 2^k. So the two hypotheses contradict each other.

Remaining hypotheses:
* H1: the Adams operation part. Such a frame field makes n times the tautological bundle fibre
  homotopy trivial, and the cannibalistic class of psi^3 gives (3^j - 1)/2 * nu = 0 in the K-group
  of the projective space. The conclusion is written as an odd clutching matrix.
* H2: the order of nu. An odd multiple of 2^k nu is not zero in the K-group of RP^(2k+2). It follows
  from an index: an even invertible symbol on S^(2k+1) has even index, a Clifford symbol has index 1.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1

open scoped BigOperators ContinuousMap

noncomputable section

/-- Adams operation part: if r + 1 orthonormal vectors of R^(2j) depend continuously on a point of
the unit sphere and the first one is homotopic to the identity, then (3^j - 1)/2 copies of the
complexified tautological line bundle on RP^r are stably trivial. -/
def H1 : Prop :=
  ∀ r n j : ℕ, 1 ≤ j → n = 2 * j →
    let U := {u : Fin n → ℝ // dotProduct u u = 1}
    let S := {a : Fin (r + 1) → ℝ // dotProduct a a = 1}
    ∀ g : Fin (r + 1) → C(U, Fin n → ℝ),
      (∀ a b u, dotProduct (g a u) (g b u) = if a = b then 1 else 0) →
      (∃ e : C(U, U), (∀ u, (e u).val = g 0 u) ∧ (ContinuousMap.id U).Homotopic e) →
      ∃ q : ℕ, ∃ F : C(S, Matrix (Fin ((3 ^ j - 1) / 2) ⊕ Fin q) (Fin ((3 ^ j - 1) / 2) ⊕ Fin q) ℂ),
        (∀ a, IsUnit (F a).det) ∧
        ∀ a b : S, b.val = -a.val → F b = F a * Matrix.fromBlocks (-1) 0 0 1

/-- Order of the reduced line bundle: an odd multiple of 2^k copies of the complexified tautological
line bundle on RP^(2k+2) is not stably trivial. -/
def H2 : Prop :=
  ∀ k m q : ℕ, Odd m →
    let S := {a : Fin (2 * k + 3) → ℝ // dotProduct a a = 1}
    ¬ ∃ F : C(S, Matrix (Fin (2 ^ k * m) ⊕ Fin q) (Fin (2 ^ k * m) ⊕ Fin q) ℂ),
      (∀ a, IsUnit (F a).det) ∧
      ∀ a b : S, b.val = -a.val → F b = F a * Matrix.fromBlocks (-1) 0 0 1

/-- The 2-adic size of 3^j - 1 for j = 2^(i+1) m with m odd. -/
lemma three_pow (m : ℕ) (hm : Odd m) (i : ℕ) :
    ∃ c, Odd c ∧ 3 ^ (2 ^ (i + 1) * m) = 2 ^ (i + 3) * c + 1 := by
  induction i with
  | zero =>
    obtain ⟨t, rfl⟩ := hm
    have h : ∀ t : ℕ, ∃ s, 81 ^ t = 16 * s + 1 := by
      intro t
      induction t with
      | zero => exact ⟨0, by norm_num⟩
      | succ t ih =>
        obtain ⟨s, hs⟩ := ih
        exact ⟨81 * s + 5, by rw [pow_succ, hs]; ring⟩
    obtain ⟨s, hs⟩ := h t
    refine ⟨18 * s + 1, ⟨9 * s, by ring⟩, ?_⟩
    have : 3 ^ (2 ^ (0 + 1) * (2 * t + 1)) = 81 ^ t * 9 := by
      rw [show 2 ^ (0 + 1) * (2 * t + 1) = 4 * t + 2 by ring, pow_add, pow_mul]
      norm_num
    rw [this, hs]
    ring
  | succ i ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨c * (2 ^ (i + 2) * c + 1), hc.mul ?_, ?_⟩
    · exact Even.add_one ⟨2 ^ (i + 1) * c, by ring⟩
    · rw [show 2 ^ (i + 1 + 1) * m = 2 ^ (i + 1) * m * 2 by ring, pow_mul, h]
      ring

theorem main : H1 → H2 →
    OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 k m hk hm hn
  intro U W p hp b hb
  have hlt : 2 * k + 3 ≤ 2 ^ k * m := by omega
  let i0 : Fin (2 * k + 2 + 1) → Fin (2 ^ k * m) := fun a => ⟨a, by omega⟩
  let A : Fin (2 * k + 2 + 1) → U → Fin (2 ^ k * m) → ℝ := fun a x j =>
    (if j = i0 a then 1 else 0) - 2 * x.val j * x.val (i0 a)
  have hAc : ∀ a, Continuous (A a) := by
    intro a
    refine continuous_pi fun j => ?_
    exact continuous_const.sub
      ((continuous_const.mul ((continuous_apply j).comp continuous_subtype_val)).mul
        ((continuous_apply _).comp continuous_subtype_val))
  have hAr : ∀ a, ∀ x y : U, (x.val = y.val ∨ x.val = -y.val ∨
      ∀ j : Fin (2 ^ k * m), (j : ℕ) < 2 * k + 3 → x.val j = 0 ∧ y.val j = 0) → A a x = A a y := by
    intro a x y h
    funext j
    simp only [A]
    rcases h with h | h | h
    · rw [h]
    · rw [h]; simp only [Pi.neg_apply]; ring
    · obtain ⟨h1, h2⟩ := h (i0 a) a.isLt
      rw [h1, h2]; ring
  let L : Fin (2 * k + 2 + 1) → C(W, Fin (2 ^ k * m) → ℝ) := fun a =>
    ⟨Quot.lift (A a) (hAr a), continuous_quot_lift (hAr a) (hAc a)⟩
  have hLo : ∀ a c, ∀ w : W, dotProduct (L a w) (L c w) = if a = c then 1 else 0 := by
    intro a c w
    induction w using Quot.inductionOn with
    | _ x =>
      change dotProduct (A a x) (A c x) = _
      have hx : ∑ j, x.val j * x.val j = 1 := x.property
      have e : ∀ j, A a x j * A c x j =
          (if j = i0 a then (if j = i0 c then 1 else 0) else 0)
          - (if j = i0 a then 2 * x.val j * x.val (i0 c) else 0)
          - (if j = i0 c then 2 * x.val j * x.val (i0 a) else 0)
          + 4 * x.val (i0 a) * x.val (i0 c) * (x.val j * x.val j) := by
        intro j
        simp only [A]
        split_ifs <;> ring
      have hi : i0 a = i0 c ↔ a = c := by simp [i0, Fin.ext_iff]
      simp only [dotProduct, e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hx,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, hi]
      ring
  have hodd := three_pow m hm (k - 2)
  obtain ⟨c, hc, h3⟩ := hodd
  have e1 : k - 2 + 1 = k - 1 := by omega
  have e2 : 2 ^ (k - 2 + 3) = 2 * 2 ^ k := by
    rw [show k - 2 + 3 = k + 1 by omega, pow_succ]; ring
  rw [e1, e2] at h3
  have hj : 2 ^ k * m = 2 * (2 ^ (k - 1) * m) := by
    conv_lhs => rw [show k = k - 1 + 1 by omega, pow_succ]
    ring
  have hM : (3 ^ (2 ^ (k - 1) * m) - 1) / 2 = 2 ^ k * c := by
    rw [h3, Nat.add_sub_cancel, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
  have hpos : 1 ≤ 2 ^ (k - 1) * m := Nat.mul_pos (by positivity) hm.pos
  have key := h1 (2 * k + 2) (2 ^ k * m) (2 ^ (k - 1) * m) hpos hj (fun a => (L a).comp b)
    (fun a c u => hLo a c (b u)) ⟨p.comp b, fun u => ?_, hb⟩
  · rw [hM] at key
    obtain ⟨q, F, hF⟩ := key
    exact h2 k c q hc ⟨F, hF⟩
  · change (p (b u)).val = L 0 (b u)
    generalize b u = w
    induction w using Quot.inductionOn with
    | _ x =>
      rw [hp x]
      change _ = A 0 x
      funext j
      have hv : (fun i : Fin (2 ^ k * m) => if (i : ℕ) = 0 then (1 : ℝ) else 0) =
          Pi.single (i0 0) 1 := by
        funext i
        simp [Pi.single_apply, i0, Fin.ext_iff]
      rw [hv, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
        dotProduct_single_one]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_mul, Pi.single_apply, A]
      ring

end

end OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
