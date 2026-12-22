import OMAStatements.S_mo_332709
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Complex.Basic

namespace OMA.P_mo_332709

open OMA.S_mo_332709

/-! ### 5-dimensional weakly amenable Banach algebra `A5` -/

private structure A5 where
  c0 : ℂ
  c1 : ℂ
  c2 : ℂ
  c3 : ℂ
  c4 : ℂ

private lemma A5.ext {x y : A5}
    (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2)
    (h3 : x.c3 = y.c3) (h4 : x.c4 = y.c4) : x = y := by
  cases x; cases y; simp_all

private instance : Zero A5 := ⟨⟨0, 0, 0, 0, 0⟩⟩
private instance : One A5 := ⟨⟨1, 1, 0, 0, 0⟩⟩
private instance : Add A5 :=
  ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3, x.c4 + y.c4⟩⟩
private instance : Neg A5 :=
  ⟨fun x => ⟨-x.c0, -x.c1, -x.c2, -x.c3, -x.c4⟩⟩
private instance : Sub A5 :=
  ⟨fun x y => ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3, x.c4 - y.c4⟩⟩
private instance : Mul A5 :=
  ⟨fun x y =>
    ⟨x.c0 * y.c0,
     x.c1 * y.c1,
     x.c0 * y.c2 + x.c2 * y.c1,
     x.c1 * y.c3 + x.c3 * y.c0,
     x.c0 * y.c4 + x.c4 * y.c0 + x.c2 * y.c3⟩⟩
private instance : SMul ℂ A5 :=
  ⟨fun r x => ⟨r * x.c0, r * x.c1, r * x.c2, r * x.c3, r * x.c4⟩⟩

private lemma A5_zero_eq : (0 : A5) = ⟨0, 0, 0, 0, 0⟩ := rfl
private lemma A5_one_eq : (1 : A5) = ⟨1, 1, 0, 0, 0⟩ := rfl
private lemma A5_add_eq (x y : A5) :
    x + y = ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3, x.c4 + y.c4⟩ := rfl
private lemma A5_sub_eq (x y : A5) :
    x - y = ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3, x.c4 - y.c4⟩ := rfl
private lemma A5_neg_eq (x : A5) :
    -x = ⟨-x.c0, -x.c1, -x.c2, -x.c3, -x.c4⟩ := rfl
private lemma A5_mul_eq (x y : A5) :
    x * y = ⟨x.c0 * y.c0, x.c1 * y.c1, x.c0 * y.c2 + x.c2 * y.c1,
      x.c1 * y.c3 + x.c3 * y.c0, x.c0 * y.c4 + x.c4 * y.c0 + x.c2 * y.c3⟩ := rfl
private lemma A5_smul_eq (r : ℂ) (x : A5) :
    r • x = ⟨r * x.c0, r * x.c1, r * x.c2, r * x.c3, r * x.c4⟩ := rfl

private instance : Ring A5 where
  add := (· + ·)
  add_assoc a b c := by
    simp only [A5_add_eq]; exact A5.ext (by ring) (by ring) (by ring) (by ring) (by ring)
  zero := 0
  zero_add a := by
    simp only [A5_zero_eq, A5_add_eq]; exact A5.ext (by ring) (by ring) (by ring) (by ring) (by ring)
  add_zero a := by
    simp only [A5_zero_eq, A5_add_eq]; exact A5.ext (by ring) (by ring) (by ring) (by ring) (by ring)
  add_comm a b := by
    simp only [A5_add_eq]; exact A5.ext (by ring) (by ring) (by ring) (by ring) (by ring)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg a b := by
    simp only [A5_sub_eq, A5_add_eq, A5_neg_eq]
    exact A5.ext (by ring) (by ring) (by ring) (by ring) (by ring)
  neg_add_cancel a := by
    simp only [A5_zero_eq, A5_add_eq, A5_neg_eq]
    exact A5.ext (by ring) (by ring) (by ring) (by ring) (by ring)
  mul := (· * ·)
  mul_assoc a b c := by
    simp only [A5_mul_eq]; exact A5.ext (by ring) (by ring) (by ring) (by ring) (by ring)
  one := 1
  one_mul a := by
    simp only [A5_one_eq, A5_mul_eq]; exact A5.ext (by ring) (by ring) (by ring) (by ring) (by ring)
  mul_one a := by
    simp only [A5_one_eq, A5_mul_eq]; exact A5.ext (by ring) (by ring) (by ring) (by ring) (by ring)
  left_distrib a b c := by
    simp only [A5_add_eq, A5_mul_eq]; exact A5.ext (by ring) (by ring) (by ring) (by ring) (by ring)
  right_distrib a b c := by
    simp only [A5_add_eq, A5_mul_eq]; exact A5.ext (by ring) (by ring) (by ring) (by ring) (by ring)
  zero_mul a := by
    simp only [A5_zero_eq, A5_mul_eq]; exact A5.ext (by ring) (by ring) (by ring) (by ring) (by ring)
  mul_zero a := by
    simp only [A5_zero_eq, A5_mul_eq]; exact A5.ext (by ring) (by ring) (by ring) (by ring) (by ring)

private instance : Algebra ℂ A5 where
  smul := (· • ·)
  algebraMap :=
    { toFun := fun r => ⟨r, r, 0, 0, 0⟩
      map_one' := rfl
      map_mul' := fun r s => by
        rw [A5_mul_eq]
        exact A5.ext (by ring) (by ring) (by ring) (by ring) (by ring)
      map_zero' := rfl
      map_add' := fun r s => by
        rw [A5_add_eq]
        exact A5.ext (by ring) (by ring) (by ring) (by ring) (by ring) }
  commutes' r x := by
    dsimp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [A5_mul_eq, A5_mul_eq]
    exact A5.ext (by ring) (by ring) (by ring) (by ring) (by ring)
  smul_def' r x := by
    dsimp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [A5_smul_eq, A5_mul_eq]
    exact A5.ext (by ring) (by ring) (by ring) (by ring) (by ring)

private noncomputable def A5_norm (x : A5) : ℝ :=
  ‖x.c0‖ + ‖x.c1‖ + ‖x.c2‖ + ‖x.c3‖ + ‖x.c4‖

private noncomputable instance : NormedRing A5 :=
  { (inferInstance : Ring A5) with
    norm := A5_norm
    dist := fun x y => A5_norm (x - y)
    dist_self := fun x => by
      rw [A5_sub_eq]
      simp [A5_norm]
    dist_comm := fun x y => by
      simp only [A5_norm, A5_sub_eq]
      rw [norm_sub_rev x.c0, norm_sub_rev x.c1, norm_sub_rev x.c2,
        norm_sub_rev x.c3, norm_sub_rev x.c4]
    dist_triangle := fun x y z => by
      simp only [A5_norm, A5_sub_eq]
      have h0 := norm_sub_le_norm_sub_add_norm_sub x.c0 y.c0 z.c0
      have h1 := norm_sub_le_norm_sub_add_norm_sub x.c1 y.c1 z.c1
      have h2 := norm_sub_le_norm_sub_add_norm_sub x.c2 y.c2 z.c2
      have h3 := norm_sub_le_norm_sub_add_norm_sub x.c3 y.c3 z.c3
      have h4 := norm_sub_le_norm_sub_add_norm_sub x.c4 y.c4 z.c4
      linarith
    eq_of_dist_eq_zero := fun {x y} h => by
      simp only [A5_norm, A5_sub_eq] at h
      have h0 := norm_nonneg (x.c0 - y.c0)
      have h1 := norm_nonneg (x.c1 - y.c1)
      have h2 := norm_nonneg (x.c2 - y.c2)
      have h3 := norm_nonneg (x.c3 - y.c3)
      have h4 := norm_nonneg (x.c4 - y.c4)
      exact A5.ext
        (sub_eq_zero.mp (norm_eq_zero.mp (by linarith)))
        (sub_eq_zero.mp (norm_eq_zero.mp (by linarith)))
        (sub_eq_zero.mp (norm_eq_zero.mp (by linarith)))
        (sub_eq_zero.mp (norm_eq_zero.mp (by linarith)))
        (sub_eq_zero.mp (norm_eq_zero.mp (by linarith)))
    dist_eq := fun x y => by
      simp only [A5_norm, A5_sub_eq, A5_neg_eq, A5_add_eq]
      have h0 : ‖x.c0 - y.c0‖ = ‖-x.c0 + y.c0‖ := by rw [← sub_eq_neg_add, norm_sub_rev]
      have h1 : ‖x.c1 - y.c1‖ = ‖-x.c1 + y.c1‖ := by rw [← sub_eq_neg_add, norm_sub_rev]
      have h2 : ‖x.c2 - y.c2‖ = ‖-x.c2 + y.c2‖ := by rw [← sub_eq_neg_add, norm_sub_rev]
      have h3 : ‖x.c3 - y.c3‖ = ‖-x.c3 + y.c3‖ := by rw [← sub_eq_neg_add, norm_sub_rev]
      have h4 : ‖x.c4 - y.c4‖ = ‖-x.c4 + y.c4‖ := by rw [← sub_eq_neg_add, norm_sub_rev]
      linarith
    norm_mul_le := fun x y => by
      simp only [A5_norm, A5_mul_eq]
      have hm0 : ‖x.c0 * y.c0‖ = ‖x.c0‖ * ‖y.c0‖ := norm_mul _ _
      have hm1 : ‖x.c1 * y.c1‖ = ‖x.c1‖ * ‖y.c1‖ := norm_mul _ _
      have hm2 : ‖x.c0 * y.c2 + x.c2 * y.c1‖ ≤ ‖x.c0‖ * ‖y.c2‖ + ‖x.c2‖ * ‖y.c1‖ := by
        calc ‖x.c0 * y.c2 + x.c2 * y.c1‖ ≤ ‖x.c0 * y.c2‖ + ‖x.c2 * y.c1‖ := norm_add_le _ _
          _ = ‖x.c0‖ * ‖y.c2‖ + ‖x.c2‖ * ‖y.c1‖ := by rw [norm_mul, norm_mul]
      have hm3 : ‖x.c1 * y.c3 + x.c3 * y.c0‖ ≤ ‖x.c1‖ * ‖y.c3‖ + ‖x.c3‖ * ‖y.c0‖ := by
        calc ‖x.c1 * y.c3 + x.c3 * y.c0‖ ≤ ‖x.c1 * y.c3‖ + ‖x.c3 * y.c0‖ := norm_add_le _ _
          _ = ‖x.c1‖ * ‖y.c3‖ + ‖x.c3‖ * ‖y.c0‖ := by rw [norm_mul, norm_mul]
      have hm4 : ‖x.c0 * y.c4 + x.c4 * y.c0 + x.c2 * y.c3‖ ≤
          ‖x.c0‖ * ‖y.c4‖ + ‖x.c4‖ * ‖y.c0‖ + ‖x.c2‖ * ‖y.c3‖ := by
        calc ‖x.c0 * y.c4 + x.c4 * y.c0 + x.c2 * y.c3‖
            ≤ ‖x.c0 * y.c4 + x.c4 * y.c0‖ + ‖x.c2 * y.c3‖ := norm_add_le _ _
          _ ≤ ‖x.c0 * y.c4‖ + ‖x.c4 * y.c0‖ + ‖x.c2 * y.c3‖ := by
              linarith [norm_add_le (x.c0 * y.c4) (x.c4 * y.c0)]
          _ = ‖x.c0‖ * ‖y.c4‖ + ‖x.c4‖ * ‖y.c0‖ + ‖x.c2‖ * ‖y.c3‖ := by
              rw [norm_mul, norm_mul, norm_mul]
      nlinarith [norm_nonneg x.c0, norm_nonneg x.c1, norm_nonneg x.c2, norm_nonneg x.c3,
        norm_nonneg x.c4, norm_nonneg y.c0, norm_nonneg y.c1, norm_nonneg y.c2,
        norm_nonneg y.c3, norm_nonneg y.c4] }

private lemma A5_norm_eq (x : A5) :
    ‖x‖ = ‖x.c0‖ + ‖x.c1‖ + ‖x.c2‖ + ‖x.c3‖ + ‖x.c4‖ := rfl

private lemma A5_dist_eq (x y : A5) :
    dist x y = ‖x.c0 - y.c0‖ + ‖x.c1 - y.c1‖ + ‖x.c2 - y.c2‖ + ‖x.c3 - y.c3‖ + ‖x.c4 - y.c4‖ := rfl

private noncomputable instance : NormedAlgebra ℂ A5 :=
  { (inferInstance : Algebra ℂ A5) with
    norm_smul_le := fun r x => by
      rw [A5_norm_eq, A5_norm_eq, A5_smul_eq]
      dsimp only
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
      linarith }

private instance : CompleteSpace A5 := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hc0 : CauchySeq (fun n => (u n).c0) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ (hN m hm n hn)⟩
    rw [Complex.dist_eq, A5_dist_eq]
    linarith [norm_nonneg ((u m).c1 - (u n).c1), norm_nonneg ((u m).c2 - (u n).c2),
      norm_nonneg ((u m).c3 - (u n).c3), norm_nonneg ((u m).c4 - (u n).c4)]
  have hc1 : CauchySeq (fun n => (u n).c1) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ (hN m hm n hn)⟩
    rw [Complex.dist_eq, A5_dist_eq]
    linarith [norm_nonneg ((u m).c0 - (u n).c0), norm_nonneg ((u m).c2 - (u n).c2),
      norm_nonneg ((u m).c3 - (u n).c3), norm_nonneg ((u m).c4 - (u n).c4)]
  have hc2 : CauchySeq (fun n => (u n).c2) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ (hN m hm n hn)⟩
    rw [Complex.dist_eq, A5_dist_eq]
    linarith [norm_nonneg ((u m).c0 - (u n).c0), norm_nonneg ((u m).c1 - (u n).c1),
      norm_nonneg ((u m).c3 - (u n).c3), norm_nonneg ((u m).c4 - (u n).c4)]
  have hc3 : CauchySeq (fun n => (u n).c3) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ (hN m hm n hn)⟩
    rw [Complex.dist_eq, A5_dist_eq]
    linarith [norm_nonneg ((u m).c0 - (u n).c0), norm_nonneg ((u m).c1 - (u n).c1),
      norm_nonneg ((u m).c2 - (u n).c2), norm_nonneg ((u m).c4 - (u n).c4)]
  have hc4 : CauchySeq (fun n => (u n).c4) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ (hN m hm n hn)⟩
    rw [Complex.dist_eq, A5_dist_eq]
    linarith [norm_nonneg ((u m).c0 - (u n).c0), norm_nonneg ((u m).c1 - (u n).c1),
      norm_nonneg ((u m).c2 - (u n).c2), norm_nonneg ((u m).c3 - (u n).c3)]
  rcases cauchySeq_tendsto_of_complete hc0 with ⟨l0, hl0⟩
  rcases cauchySeq_tendsto_of_complete hc1 with ⟨l1, hl1⟩
  rcases cauchySeq_tendsto_of_complete hc2 with ⟨l2, hl2⟩
  rcases cauchySeq_tendsto_of_complete hc3 with ⟨l3, hl3⟩
  rcases cauchySeq_tendsto_of_complete hc4 with ⟨l4, hl4⟩
  refine ⟨⟨l0, l1, l2, l3, l4⟩, ?_⟩
  rw [Metric.tendsto_atTop] at hl0 hl1 hl2 hl3 hl4 ⊢
  intro ε hε
  rcases hl0 (ε / 5) (by linarith) with ⟨N0, hN0⟩
  rcases hl1 (ε / 5) (by linarith) with ⟨N1, hN1⟩
  rcases hl2 (ε / 5) (by linarith) with ⟨N2, hN2⟩
  rcases hl3 (ε / 5) (by linarith) with ⟨N3, hN3⟩
  rcases hl4 (ε / 5) (by linarith) with ⟨N4, hN4⟩
  refine ⟨max N0 (max N1 (max N2 (max N3 N4))), fun n hn => ?_⟩
  have h0 := hN0 n (le_trans (le_max_left _ _) hn)
  have h1 := hN1 n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
  have h2 := hN2 n (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hn)
  have h3 := hN3 n (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hn)
  have h4 := hN4 n (le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hn)
  rw [A5_dist_eq]
  rw [Complex.dist_eq] at h0 h1 h2 h3 h4
  linarith

/-! ### 4-dimensional non-weakly-amenable quotient Banach algebra `B4` -/

private structure B4 where
  c0 : ℂ
  c1 : ℂ
  c2 : ℂ
  c3 : ℂ

private lemma B4.ext {x y : B4}
    (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) (h3 : x.c3 = y.c3) : x = y := by
  cases x; cases y; simp_all

private instance : Zero B4 := ⟨⟨0, 0, 0, 0⟩⟩
private instance : One B4 := ⟨⟨1, 1, 0, 0⟩⟩
private instance : Add B4 :=
  ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩⟩
private instance : Neg B4 :=
  ⟨fun x => ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩⟩
private instance : Sub B4 :=
  ⟨fun x y => ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩⟩
private instance : Mul B4 :=
  ⟨fun x y =>
    ⟨x.c0 * y.c0,
     x.c1 * y.c1,
     x.c0 * y.c2 + x.c2 * y.c1,
     x.c1 * y.c3 + x.c3 * y.c0⟩⟩
private instance : SMul ℂ B4 :=
  ⟨fun r x => ⟨r * x.c0, r * x.c1, r * x.c2, r * x.c3⟩⟩

private lemma B4_zero_eq : (0 : B4) = ⟨0, 0, 0, 0⟩ := rfl
private lemma B4_one_eq : (1 : B4) = ⟨1, 1, 0, 0⟩ := rfl
private lemma B4_add_eq (x y : B4) :
    x + y = ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩ := rfl
private lemma B4_sub_eq (x y : B4) :
    x - y = ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩ := rfl
private lemma B4_neg_eq (x : B4) :
    -x = ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩ := rfl
private lemma B4_mul_eq (x y : B4) :
    x * y = ⟨x.c0 * y.c0, x.c1 * y.c1, x.c0 * y.c2 + x.c2 * y.c1,
      x.c1 * y.c3 + x.c3 * y.c0⟩ := rfl
private lemma B4_smul_eq (r : ℂ) (x : B4) :
    r • x = ⟨r * x.c0, r * x.c1, r * x.c2, r * x.c3⟩ := rfl

private instance : Ring B4 where
  add := (· + ·)
  add_assoc a b c := by
    simp only [B4_add_eq]; exact B4.ext (by ring) (by ring) (by ring) (by ring)
  zero := 0
  zero_add a := by
    simp only [B4_zero_eq, B4_add_eq]; exact B4.ext (by ring) (by ring) (by ring) (by ring)
  add_zero a := by
    simp only [B4_zero_eq, B4_add_eq]; exact B4.ext (by ring) (by ring) (by ring) (by ring)
  add_comm a b := by
    simp only [B4_add_eq]; exact B4.ext (by ring) (by ring) (by ring) (by ring)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg a b := by
    simp only [B4_sub_eq, B4_add_eq, B4_neg_eq]
    exact B4.ext (by ring) (by ring) (by ring) (by ring)
  neg_add_cancel a := by
    simp only [B4_zero_eq, B4_add_eq, B4_neg_eq]
    exact B4.ext (by ring) (by ring) (by ring) (by ring)
  mul := (· * ·)
  mul_assoc a b c := by
    simp only [B4_mul_eq]; exact B4.ext (by ring) (by ring) (by ring) (by ring)
  one := 1
  one_mul a := by
    simp only [B4_one_eq, B4_mul_eq]; exact B4.ext (by ring) (by ring) (by ring) (by ring)
  mul_one a := by
    simp only [B4_one_eq, B4_mul_eq]; exact B4.ext (by ring) (by ring) (by ring) (by ring)
  left_distrib a b c := by
    simp only [B4_add_eq, B4_mul_eq]; exact B4.ext (by ring) (by ring) (by ring) (by ring)
  right_distrib a b c := by
    simp only [B4_add_eq, B4_mul_eq]; exact B4.ext (by ring) (by ring) (by ring) (by ring)
  zero_mul a := by
    simp only [B4_zero_eq, B4_mul_eq]; exact B4.ext (by ring) (by ring) (by ring) (by ring)
  mul_zero a := by
    simp only [B4_zero_eq, B4_mul_eq]; exact B4.ext (by ring) (by ring) (by ring) (by ring)

private instance : Algebra ℂ B4 where
  smul := (· • ·)
  algebraMap :=
    { toFun := fun r => ⟨r, r, 0, 0⟩
      map_one' := rfl
      map_mul' := fun r s => by
        rw [B4_mul_eq]
        exact B4.ext (by ring) (by ring) (by ring) (by ring)
      map_zero' := rfl
      map_add' := fun r s => by
        rw [B4_add_eq]
        exact B4.ext (by ring) (by ring) (by ring) (by ring) }
  commutes' r x := by
    dsimp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [B4_mul_eq, B4_mul_eq]
    exact B4.ext (by ring) (by ring) (by ring) (by ring)
  smul_def' r x := by
    dsimp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [B4_smul_eq, B4_mul_eq]
    exact B4.ext (by ring) (by ring) (by ring) (by ring)

private noncomputable def B4_norm (x : B4) : ℝ :=
  ‖x.c0‖ + ‖x.c1‖ + ‖x.c2‖ + ‖x.c3‖

private noncomputable instance : NormedRing B4 :=
  { (inferInstance : Ring B4) with
    norm := B4_norm
    dist := fun x y => B4_norm (x - y)
    dist_self := fun x => by
      rw [B4_sub_eq]
      simp [B4_norm]
    dist_comm := fun x y => by
      simp only [B4_norm, B4_sub_eq]
      rw [norm_sub_rev x.c0, norm_sub_rev x.c1, norm_sub_rev x.c2, norm_sub_rev x.c3]
    dist_triangle := fun x y z => by
      simp only [B4_norm, B4_sub_eq]
      have h0 := norm_sub_le_norm_sub_add_norm_sub x.c0 y.c0 z.c0
      have h1 := norm_sub_le_norm_sub_add_norm_sub x.c1 y.c1 z.c1
      have h2 := norm_sub_le_norm_sub_add_norm_sub x.c2 y.c2 z.c2
      have h3 := norm_sub_le_norm_sub_add_norm_sub x.c3 y.c3 z.c3
      linarith
    eq_of_dist_eq_zero := fun {x y} h => by
      simp only [B4_norm, B4_sub_eq] at h
      have h0 := norm_nonneg (x.c0 - y.c0)
      have h1 := norm_nonneg (x.c1 - y.c1)
      have h2 := norm_nonneg (x.c2 - y.c2)
      have h3 := norm_nonneg (x.c3 - y.c3)
      exact B4.ext
        (sub_eq_zero.mp (norm_eq_zero.mp (by linarith)))
        (sub_eq_zero.mp (norm_eq_zero.mp (by linarith)))
        (sub_eq_zero.mp (norm_eq_zero.mp (by linarith)))
        (sub_eq_zero.mp (norm_eq_zero.mp (by linarith)))
    dist_eq := fun x y => by
      simp only [B4_norm, B4_sub_eq, B4_neg_eq, B4_add_eq]
      have h0 : ‖x.c0 - y.c0‖ = ‖-x.c0 + y.c0‖ := by rw [← sub_eq_neg_add, norm_sub_rev]
      have h1 : ‖x.c1 - y.c1‖ = ‖-x.c1 + y.c1‖ := by rw [← sub_eq_neg_add, norm_sub_rev]
      have h2 : ‖x.c2 - y.c2‖ = ‖-x.c2 + y.c2‖ := by rw [← sub_eq_neg_add, norm_sub_rev]
      have h3 : ‖x.c3 - y.c3‖ = ‖-x.c3 + y.c3‖ := by rw [← sub_eq_neg_add, norm_sub_rev]
      linarith
    norm_mul_le := fun x y => by
      simp only [B4_norm, B4_mul_eq]
      have hm0 : ‖x.c0 * y.c0‖ = ‖x.c0‖ * ‖y.c0‖ := norm_mul _ _
      have hm1 : ‖x.c1 * y.c1‖ = ‖x.c1‖ * ‖y.c1‖ := norm_mul _ _
      have hm2 : ‖x.c0 * y.c2 + x.c2 * y.c1‖ ≤ ‖x.c0‖ * ‖y.c2‖ + ‖x.c2‖ * ‖y.c1‖ := by
        calc ‖x.c0 * y.c2 + x.c2 * y.c1‖ ≤ ‖x.c0 * y.c2‖ + ‖x.c2 * y.c1‖ := norm_add_le _ _
          _ = ‖x.c0‖ * ‖y.c2‖ + ‖x.c2‖ * ‖y.c1‖ := by rw [norm_mul, norm_mul]
      have hm3 : ‖x.c1 * y.c3 + x.c3 * y.c0‖ ≤ ‖x.c1‖ * ‖y.c3‖ + ‖x.c3‖ * ‖y.c0‖ := by
        calc ‖x.c1 * y.c3 + x.c3 * y.c0‖ ≤ ‖x.c1 * y.c3‖ + ‖x.c3 * y.c0‖ := norm_add_le _ _
          _ = ‖x.c1‖ * ‖y.c3‖ + ‖x.c3‖ * ‖y.c0‖ := by rw [norm_mul, norm_mul]
      nlinarith [norm_nonneg x.c0, norm_nonneg x.c1, norm_nonneg x.c2, norm_nonneg x.c3,
        norm_nonneg y.c0, norm_nonneg y.c1, norm_nonneg y.c2, norm_nonneg y.c3] }

private lemma B4_norm_eq (x : B4) :
    ‖x‖ = ‖x.c0‖ + ‖x.c1‖ + ‖x.c2‖ + ‖x.c3‖ := rfl

private lemma B4_dist_eq (x y : B4) :
    dist x y = ‖x.c0 - y.c0‖ + ‖x.c1 - y.c1‖ + ‖x.c2 - y.c2‖ + ‖x.c3 - y.c3‖ := rfl

private noncomputable instance : NormedAlgebra ℂ B4 :=
  { (inferInstance : Algebra ℂ B4) with
    norm_smul_le := fun r x => by
      rw [B4_norm_eq, B4_norm_eq, B4_smul_eq]
      dsimp only
      rw [norm_mul, norm_mul, norm_mul, norm_mul]
      linarith }

private instance : CompleteSpace B4 := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hc0 : CauchySeq (fun n => (u n).c0) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ (hN m hm n hn)⟩
    rw [Complex.dist_eq, B4_dist_eq]
    linarith [norm_nonneg ((u m).c1 - (u n).c1), norm_nonneg ((u m).c2 - (u n).c2),
      norm_nonneg ((u m).c3 - (u n).c3)]
  have hc1 : CauchySeq (fun n => (u n).c1) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ (hN m hm n hn)⟩
    rw [Complex.dist_eq, B4_dist_eq]
    linarith [norm_nonneg ((u m).c0 - (u n).c0), norm_nonneg ((u m).c2 - (u n).c2),
      norm_nonneg ((u m).c3 - (u n).c3)]
  have hc2 : CauchySeq (fun n => (u n).c2) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ (hN m hm n hn)⟩
    rw [Complex.dist_eq, B4_dist_eq]
    linarith [norm_nonneg ((u m).c0 - (u n).c0), norm_nonneg ((u m).c1 - (u n).c1),
      norm_nonneg ((u m).c3 - (u n).c3)]
  have hc3 : CauchySeq (fun n => (u n).c3) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ (hN m hm n hn)⟩
    rw [Complex.dist_eq, B4_dist_eq]
    linarith [norm_nonneg ((u m).c0 - (u n).c0), norm_nonneg ((u m).c1 - (u n).c1),
      norm_nonneg ((u m).c2 - (u n).c2)]
  rcases cauchySeq_tendsto_of_complete hc0 with ⟨l0, hl0⟩
  rcases cauchySeq_tendsto_of_complete hc1 with ⟨l1, hl1⟩
  rcases cauchySeq_tendsto_of_complete hc2 with ⟨l2, hl2⟩
  rcases cauchySeq_tendsto_of_complete hc3 with ⟨l3, hl3⟩
  refine ⟨⟨l0, l1, l2, l3⟩, ?_⟩
  rw [Metric.tendsto_atTop] at hl0 hl1 hl2 hl3 ⊢
  intro ε hε
  rcases hl0 (ε / 4) (by linarith) with ⟨N0, hN0⟩
  rcases hl1 (ε / 4) (by linarith) with ⟨N1, hN1⟩
  rcases hl2 (ε / 4) (by linarith) with ⟨N2, hN2⟩
  rcases hl3 (ε / 4) (by linarith) with ⟨N3, hN3⟩
  refine ⟨max N0 (max N1 (max N2 N3)), fun n hn => ?_⟩
  have h0 := hN0 n (le_trans (le_max_left _ _) hn)
  have h1 := hN1 n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
  have h2 := hN2 n (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hn)
  have h3 := hN3 n (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hn)
  rw [B4_dist_eq]
  rw [Complex.dist_eq] at h0 h1 h2 h3
  linarith

/-! ### Continuous surjective homomorphism `θ : A5 →ₐ[ℂ] B4` -/

private def theta : A5 →ₐ[ℂ] B4 where
  toFun x := ⟨x.c0, x.c1, x.c2, x.c3⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private lemma theta_continuous : Continuous theta := by
  refine Metric.continuous_iff.mpr fun x ε hε => ⟨ε, hε, fun y hy => lt_of_le_of_lt ?_ hy⟩
  rw [B4_dist_eq, A5_dist_eq]
  dsimp [theta]
  linarith [norm_nonneg (y.c4 - x.c4)]

private lemma theta_denseRange : DenseRange theta :=
  Function.Surjective.denseRange fun y => ⟨⟨y.c0, y.c1, y.c2, y.c3, 0⟩, rfl⟩

/-! ### Proof that `A5` is weakly amenable -/

private def a0 : A5 := ⟨1, 0, 0, 0, 0⟩
private def a1 : A5 := ⟨0, 1, 0, 0, 0⟩
private def a2 : A5 := ⟨0, 0, 1, 0, 0⟩
private def a3 : A5 := ⟨0, 0, 0, 1, 0⟩
private def a4 : A5 := ⟨0, 0, 0, 0, 1⟩

private lemma A5_decomp (x : A5) :
    x = x.c0 • a0 + x.c1 • a1 + x.c2 • a2 + x.c3 • a3 + x.c4 • a4 := by
  simp only [A5_smul_eq, A5_add_eq, a0, a1, a2, a3, a4]
  exact A5.ext (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma A5_weaklyAmenable : IsWeaklyAmenable A5 := by
  intro D hD
  let p2 : ℂ := - D a2 a1
  let p3 : ℂ := D a3 a1
  let p4 : ℂ := D a3 a2
  let φ_lin : A5 →ₗ[ℂ] ℂ :=
    { toFun := fun y => p2 * y.c2 + p3 * y.c3 + p4 * y.c4
      map_add' := fun x y => by rw [A5_add_eq]; dsimp only; ring
      map_smul' := fun r x => by rw [A5_smul_eq]; simp only [RingHom.id_apply]; ring }
  let φ : A5 →L[ℂ] ℂ :=
    LinearMap.mkContinuous φ_lin (‖p2‖ + ‖p3‖ + ‖p4‖) fun y => by
      rw [A5_norm_eq]
      change ‖p2 * y.c2 + p3 * y.c3 + p4 * y.c4‖ ≤
        (‖p2‖ + ‖p3‖ + ‖p4‖) * (‖y.c0‖ + ‖y.c1‖ + ‖y.c2‖ + ‖y.c3‖ + ‖y.c4‖)
      have h1 : ‖p2 * y.c2 + p3 * y.c3 + p4 * y.c4‖ ≤
          ‖p2‖ * ‖y.c2‖ + ‖p3‖ * ‖y.c3‖ + ‖p4‖ * ‖y.c4‖ := by
        calc ‖p2 * y.c2 + p3 * y.c3 + p4 * y.c4‖
            ≤ ‖p2 * y.c2 + p3 * y.c3‖ + ‖p4 * y.c4‖ := norm_add_le _ _
          _ ≤ ‖p2 * y.c2‖ + ‖p3 * y.c3‖ + ‖p4 * y.c4‖ := by
              linarith [norm_add_le (p2 * y.c2) (p3 * y.c3)]
          _ = ‖p2‖ * ‖y.c2‖ + ‖p3‖ * ‖y.c3‖ + ‖p4‖ * ‖y.c4‖ := by
              rw [norm_mul, norm_mul, norm_mul]
      nlinarith [norm_nonneg p2, norm_nonneg p3, norm_nonneg p4,
        norm_nonneg y.c0, norm_nonneg y.c1, norm_nonneg y.c2, norm_nonneg y.c3, norm_nonneg y.c4]
  refine ⟨φ, fun x y => ?_⟩
  -- Deduce all 25 basis values of D from the Leibniz rule hD
  have h000 := hD a0 a0 a0; have h001 := hD a0 a0 a1; have h002 := hD a0 a0 a2
  have h003 := hD a0 a0 a3; have h004 := hD a0 a0 a4
  have h110 := hD a1 a1 a0; have h111 := hD a1 a1 a1; have h112 := hD a1 a1 a2
  have h113 := hD a1 a1 a3; have h114 := hD a1 a1 a4
  have h010 := hD a0 a1 a0; have h011 := hD a0 a1 a1; have h012 := hD a0 a1 a2
  have h013 := hD a0 a1 a3; have h014 := hD a0 a1 a4; have h102 := hD a1 a0 a2
  have h020 := hD a0 a2 a0; have h021 := hD a0 a2 a1; have h022 := hD a0 a2 a2
  have h023 := hD a0 a2 a3; have h024 := hD a0 a2 a4
  have h210 := hD a2 a1 a0; have h211 := hD a2 a1 a1; have h212 := hD a2 a1 a2
  have h213 := hD a2 a1 a3; have h214 := hD a2 a1 a4
  have h130 := hD a1 a3 a0; have h131 := hD a1 a3 a1; have h132 := hD a1 a3 a2
  have h133 := hD a1 a3 a3; have h134 := hD a1 a3 a4
  have h300 := hD a3 a0 a0; have h301 := hD a3 a0 a1; have h302 := hD a3 a0 a2
  have h303 := hD a3 a0 a3; have h304 := hD a3 a0 a4
  have h230 := hD a2 a3 a0; have h231 := hD a2 a3 a1; have h232 := hD a2 a3 a2
  have h233 := hD a2 a3 a3; have h234 := hD a2 a3 a4
  have h320 := hD a3 a2 a0; have h321 := hD a3 a2 a1
  have h040 := hD a0 a4 a0; have h041 := hD a0 a4 a1; have h042 := hD a0 a4 a2
  have h043 := hD a0 a4 a3; have h044 := hD a0 a4 a4
  have h400 := hD a4 a0 a0; have h401 := hD a4 a0 a1
  -- Simplify all basis products in A5
  have m00 : a0 * a0 = a0 := by rw [A5_mul_eq]; apply A5.ext <;> simp [a0]
  have m11 : a1 * a1 = a1 := by rw [A5_mul_eq]; apply A5.ext <;> simp [a1]
  have m01 : a0 * a1 = 0 := by rw [A5_mul_eq, A5_zero_eq]; apply A5.ext <;> simp [a0, a1]
  have m10 : a1 * a0 = 0 := by rw [A5_mul_eq, A5_zero_eq]; apply A5.ext <;> simp [a0, a1]
  have m02 : a0 * a2 = a2 := by rw [A5_mul_eq]; apply A5.ext <;> simp [a0, a2]
  have m20 : a2 * a0 = 0 := by rw [A5_mul_eq, A5_zero_eq]; apply A5.ext <;> simp [a0, a2]
  have m12 : a1 * a2 = 0 := by rw [A5_mul_eq, A5_zero_eq]; apply A5.ext <;> simp [a1, a2]
  have m21 : a2 * a1 = a2 := by rw [A5_mul_eq]; apply A5.ext <;> simp [a1, a2]
  have m03 : a0 * a3 = 0 := by rw [A5_mul_eq, A5_zero_eq]; apply A5.ext <;> simp [a0, a3]
  have m30 : a3 * a0 = a3 := by rw [A5_mul_eq]; apply A5.ext <;> simp [a0, a3]
  have m13 : a1 * a3 = a3 := by rw [A5_mul_eq]; apply A5.ext <;> simp [a1, a3]
  have m31 : a3 * a1 = 0 := by rw [A5_mul_eq, A5_zero_eq]; apply A5.ext <;> simp [a1, a3]
  have m22 : a2 * a2 = 0 := by rw [A5_mul_eq, A5_zero_eq]; apply A5.ext <;> simp [a2]
  have m33 : a3 * a3 = 0 := by rw [A5_mul_eq, A5_zero_eq]; apply A5.ext <;> simp [a3]
  have m23 : a2 * a3 = a4 := by rw [A5_mul_eq]; apply A5.ext <;> simp [a2, a3, a4]
  have m32 : a3 * a2 = 0 := by rw [A5_mul_eq, A5_zero_eq]; apply A5.ext <;> simp [a2, a3]
  have m04 : a0 * a4 = a4 := by rw [A5_mul_eq]; apply A5.ext <;> simp [a0, a4]
  have m40 : a4 * a0 = a4 := by rw [A5_mul_eq]; apply A5.ext <;> simp [a0, a4]
  have m14 : a1 * a4 = 0 := by rw [A5_mul_eq, A5_zero_eq]; apply A5.ext <;> simp [a1, a4]
  have m41 : a4 * a1 = 0 := by rw [A5_mul_eq, A5_zero_eq]; apply A5.ext <;> simp [a1, a4]
  have m24 : a2 * a4 = 0 := by rw [A5_mul_eq, A5_zero_eq]; apply A5.ext <;> simp [a2, a4]
  have m42 : a4 * a2 = 0 := by rw [A5_mul_eq, A5_zero_eq]; apply A5.ext <;> simp [a2, a4]
  have m34 : a3 * a4 = 0 := by rw [A5_mul_eq, A5_zero_eq]; apply A5.ext <;> simp [a3, a4]
  have m43 : a4 * a3 = 0 := by rw [A5_mul_eq, A5_zero_eq]; apply A5.ext <;> simp [a3, a4]
  have m44 : a4 * a4 = 0 := by rw [A5_mul_eq, A5_zero_eq]; apply A5.ext <;> simp [a4]
  simp only [m00, m11, m01, m10, m02, m20, m12, m21, m03, m30, m13, m31,
    m22, m33, m23, m32, m04, m40, m14, m41, m24, m42, m34, m43, m44,
    map_zero, zero_apply, add_zero, zero_add] at h000 h001 h002 h003 h004 h110 h111 h112 h113 h114 h010 h011 h012 h013 h014 h102 h020 h021 h022 h023 h024 h210 h211 h212 h213 h214 h130 h131 h132 h133 h134 h300 h301 h302 h303 h304 h230 h231 h232 h233 h234 h320 h321 h040 h041 h042 h043 h044 h400 h401
  have d00 : D a0 a0 = 0 := by linear_combination -h000
  have d01 : D a0 a1 = 0 := by linear_combination h001
  have d02 : D a0 a2 = D a2 a1 := by linear_combination -h021
  have d03 : D a0 a3 = D a3 a1 := by linear_combination -h301
  have d04 : D a0 a4 = 0 := by linear_combination -h004
  have d10 : D a1 a0 = 0 := by linear_combination h110
  have d11 : D a1 a1 = 0 := by linear_combination -h111
  have d12 : D a1 a2 = - D a2 a1 := by linear_combination -h102 + h021
  have d13 : D a1 a3 = - D a3 a1 := by linear_combination -h013 - d03
  have d14 : D a1 a4 = 0 := by linear_combination h114
  have d20 : D a2 a0 = - D a2 a1 := by linear_combination h210 + d12
  have d22 : D a2 a2 = 0 := by linear_combination h022
  have d23 : D a2 a3 = - D a3 a2 := by linear_combination -h321
  have d24 : D a2 a4 = 0 := h214
  have d30 : D a3 a0 = - D a3 a1 := by linear_combination h130 + d13
  have d33 : D a3 a3 = 0 := by linear_combination h133
  have d34 : D a3 a4 = 0 := by linear_combination h134
  have d40 : D a4 a0 = 0 := by linear_combination h230 - h321
  have d41 : D a4 a1 = 0 := by linear_combination h041
  have d42 : D a4 a2 = 0 := by linear_combination h042
  have d43 : D a4 a3 = 0 := h233
  have d44 : D a4 a4 = 0 := h234
  -- Expand D x y using A5_decomp and match φ (y * x - x * y) by ring
  conv_lhs => rw [A5_decomp x, A5_decomp y]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, d00, d01, d02, d03, d04, d10, d11, d12, d13, d14, d20, d22, d23, d24,
    d30, d33, d34, d40, d41, d42, d43, d44]
  change _ = (- D a2 a1) * (y * x - x * y).c2 + (D a3 a1) * (y * x - x * y).c3 +
    (D a3 a2) * (y * x - x * y).c4
  rw [A5_sub_eq, A5_mul_eq, A5_mul_eq]
  dsimp only
  ring

/-! ### Proof that `B4` is NOT weakly amenable -/

private noncomputable def D0_apply (x : B4) : B4 →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun y => x.c3 * y.c2 - x.c2 * y.c3
      map_add' := fun u v => by rw [B4_add_eq]; dsimp only; ring
      map_smul' := fun r u => by rw [B4_smul_eq]; simp only [RingHom.id_apply]; ring }
    (‖x‖)
    (fun y => by
      rw [B4_norm_eq, B4_norm_eq]
      change ‖x.c3 * y.c2 - x.c2 * y.c3‖ ≤
        (‖x.c0‖ + ‖x.c1‖ + ‖x.c2‖ + ‖x.c3‖) * (‖y.c0‖ + ‖y.c1‖ + ‖y.c2‖ + ‖y.c3‖)
      have h1 : ‖x.c3 * y.c2 - x.c2 * y.c3‖ ≤ ‖x.c3‖ * ‖y.c2‖ + ‖x.c2‖ * ‖y.c3‖ := by
        calc ‖x.c3 * y.c2 - x.c2 * y.c3‖ ≤ ‖x.c3 * y.c2‖ + ‖x.c2 * y.c3‖ := norm_sub_le _ _
          _ = ‖x.c3‖ * ‖y.c2‖ + ‖x.c2‖ * ‖y.c3‖ := by rw [norm_mul, norm_mul]
      nlinarith [norm_nonneg x.c0, norm_nonneg x.c1, norm_nonneg x.c2, norm_nonneg x.c3,
        norm_nonneg y.c0, norm_nonneg y.c1, norm_nonneg y.c2, norm_nonneg y.c3])

private noncomputable def D0 : B4 →L[ℂ] (B4 →L[ℂ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := D0_apply
      map_add' := fun x₁ x₂ => by
        ext y
        change (x₁ + x₂).c3 * y.c2 - (x₁ + x₂).c2 * y.c3 =
          (x₁.c3 * y.c2 - x₁.c2 * y.c3) + (x₂.c3 * y.c2 - x₂.c2 * y.c3)
        rw [B4_add_eq]; dsimp only; ring
      map_smul' := fun r x => by
        ext y
        change (r • x).c3 * y.c2 - (r • x).c2 * y.c3 = r * (x.c3 * y.c2 - x.c2 * y.c3)
        rw [B4_smul_eq]; dsimp only; ring }
    1
    (fun x => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound (D0_apply x) (norm_nonneg x) fun y => ?_
      rw [B4_norm_eq, B4_norm_eq]
      change ‖x.c3 * y.c2 - x.c2 * y.c3‖ ≤
        (‖x.c0‖ + ‖x.c1‖ + ‖x.c2‖ + ‖x.c3‖) * (‖y.c0‖ + ‖y.c1‖ + ‖y.c2‖ + ‖y.c3‖)
      have h1 : ‖x.c3 * y.c2 - x.c2 * y.c3‖ ≤ ‖x.c3‖ * ‖y.c2‖ + ‖x.c2‖ * ‖y.c3‖ := by
        calc ‖x.c3 * y.c2 - x.c2 * y.c3‖ ≤ ‖x.c3 * y.c2‖ + ‖x.c2 * y.c3‖ := norm_sub_le _ _
          _ = ‖x.c3‖ * ‖y.c2‖ + ‖x.c2‖ * ‖y.c3‖ := by rw [norm_mul, norm_mul]
      nlinarith [norm_nonneg x.c0, norm_nonneg x.c1, norm_nonneg x.c2, norm_nonneg x.c3,
        norm_nonneg y.c0, norm_nonneg y.c1, norm_nonneg y.c2, norm_nonneg y.c3])

private lemma B4_not_weaklyAmenable : ¬ IsWeaklyAmenable B4 := by
  intro hB
  have hleib : ∀ a b c : B4, D0 (a * b) c = D0 b (c * a) + D0 a (b * c) := by
    intro a b c
    change (a * b).c3 * c.c2 - (a * b).c2 * c.c3 =
      (b.c3 * (c * a).c2 - b.c2 * (c * a).c3) +
      (a.c3 * (b * c).c2 - a.c2 * (b * c).c3)
    simp only [B4_mul_eq]
    ring
  rcases hB D0 hleib with ⟨φ, hφ⟩
  let b2 : B4 := ⟨0, 0, 1, 0⟩
  let b3 : B4 := ⟨0, 0, 0, 1⟩
  have hcomm : b2 * b3 - b3 * b2 = 0 := by
    rw [B4_sub_eq, B4_mul_eq, B4_mul_eq, B4_zero_eq]
    exact B4.ext (by simp [b2, b3]) (by simp [b2, b3]) (by simp [b2, b3]) (by simp [b2, b3])
  have h1 := hφ b3 b2
  rw [hcomm, map_zero] at h1
  change (1 : ℂ) * 1 - 0 * 0 = 0 at h1
  norm_num at h1

end OMA.P_mo_332709

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332709.main) := by
  intro h
  exact OMA.P_mo_332709.B4_not_weaklyAmenable
    (h OMA.P_mo_332709.A5 OMA.P_mo_332709.B4 OMA.P_mo_332709.theta
      OMA.P_mo_332709.theta_continuous OMA.P_mo_332709.theta_denseRange
      OMA.P_mo_332709.A5_weaklyAmenable)
