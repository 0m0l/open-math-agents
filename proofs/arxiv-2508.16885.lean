import OMAStatements.S_arxiv_2508_16885
import Mathlib

open Polynomial Complex
open scoped ComplexConjugate

namespace OMA.P_arxiv_2508_16885

/-! A field with nine elements: `ZMod 3` with a square root `i` of `-1`. -/

structure F9 where
  a : ZMod 3
  b : ZMod 3
deriving DecidableEq

namespace F9

theorem ext2 {x y : F9} (h1 : x.a = y.a) (h2 : x.b = y.b) : x = y := by
  cases x; cases y; cases h1; cases h2; rfl

def equivProd : F9 ≃ ZMod 3 × ZMod 3 :=
  ⟨fun x => (x.a, x.b), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩

instance : Fintype F9 := Fintype.ofEquiv _ equivProd.symm

instance : Zero F9 := ⟨⟨0, 0⟩⟩
instance : One F9 := ⟨⟨1, 0⟩⟩
instance : Add F9 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg F9 := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Mul F9 := ⟨fun x y => ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a⟩⟩

theorem zero_def : (0 : F9) = ⟨0, 0⟩ := rfl
theorem one_def : (1 : F9) = ⟨1, 0⟩ := rfl
theorem add_def (x y : F9) : x + y = ⟨x.a + y.a, x.b + y.b⟩ := rfl
theorem neg_def (x : F9) : -x = ⟨-x.a, -x.b⟩ := rfl
theorem mul_def (x y : F9) : x * y = ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a⟩ := rfl

instance commRing : CommRing F9 where
  add_assoc x y z := by apply ext2 <;> simp only [add_def] <;> ring
  zero_add x := by apply ext2 <;> simp only [add_def, zero_def] <;> ring
  add_zero x := by apply ext2 <;> simp only [add_def, zero_def] <;> ring
  add_comm x y := by apply ext2 <;> simp only [add_def] <;> ring
  mul_assoc x y z := by apply ext2 <;> simp only [mul_def] <;> ring
  one_mul x := by apply ext2 <;> simp only [mul_def, one_def] <;> ring
  mul_one x := by apply ext2 <;> simp only [mul_def, one_def] <;> ring
  zero_mul x := by apply ext2 <;> simp only [mul_def, zero_def] <;> ring
  mul_zero x := by apply ext2 <;> simp only [mul_def, zero_def] <;> ring
  left_distrib x y z := by apply ext2 <;> simp only [mul_def, add_def] <;> ring
  right_distrib x y z := by apply ext2 <;> simp only [mul_def, add_def] <;> ring
  neg_add_cancel x := by apply ext2 <;> simp only [add_def, neg_def, zero_def] <;> ring
  mul_comm x y := by apply ext2 <;> simp only [mul_def] <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec

theorem isField : IsField F9 where
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_comm := mul_comm
  mul_inv_cancel := by
    have h : ∀ x : F9, x ≠ 0 → ∃ y, x * y = 1 := by decide
    exact h

noncomputable instance : Field F9 := isField.toField

end F9

/-! A field with twenty-seven elements: `ZMod 3` with a root `x` of `x^3 - x - 1`. -/

structure F27 where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
deriving DecidableEq

namespace F27

theorem ext3 {x y : F27} (h1 : x.a = y.a) (h2 : x.b = y.b) (h3 : x.c = y.c) : x = y := by
  cases x; cases y; cases h1; cases h2; cases h3; rfl

def equivProd : F27 ≃ ZMod 3 × ZMod 3 × ZMod 3 :=
  ⟨fun x => (x.a, x.b, x.c), fun p => ⟨p.1, p.2.1, p.2.2⟩, fun _ => rfl, fun _ => rfl⟩

instance : Fintype F27 := Fintype.ofEquiv _ equivProd.symm

instance : Zero F27 := ⟨⟨0, 0, 0⟩⟩
instance : One F27 := ⟨⟨1, 0, 0⟩⟩
instance : Add F27 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
instance : Neg F27 := ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩
instance : Mul F27 := ⟨fun x y =>
  ⟨x.a * y.a + (x.b * y.c + x.c * y.b),
   (x.a * y.b + x.b * y.a) + (x.b * y.c + x.c * y.b) + x.c * y.c,
   (x.a * y.c + x.b * y.b + x.c * y.a) + x.c * y.c⟩⟩

theorem zero_def : (0 : F27) = ⟨0, 0, 0⟩ := rfl
theorem one_def : (1 : F27) = ⟨1, 0, 0⟩ := rfl
theorem add_def (x y : F27) : x + y = ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩ := rfl
theorem neg_def (x : F27) : -x = ⟨-x.a, -x.b, -x.c⟩ := rfl
theorem mul_def (x y : F27) : x * y =
  ⟨x.a * y.a + (x.b * y.c + x.c * y.b),
   (x.a * y.b + x.b * y.a) + (x.b * y.c + x.c * y.b) + x.c * y.c,
   (x.a * y.c + x.b * y.b + x.c * y.a) + x.c * y.c⟩ := rfl

instance commRing : CommRing F27 where
  add_assoc x y z := by apply ext3 <;> simp only [add_def] <;> ring
  zero_add x := by apply ext3 <;> simp only [add_def, zero_def] <;> ring
  add_zero x := by apply ext3 <;> simp only [add_def, zero_def] <;> ring
  add_comm x y := by apply ext3 <;> simp only [add_def] <;> ring
  mul_assoc x y z := by apply ext3 <;> simp only [mul_def] <;> ring
  one_mul x := by apply ext3 <;> simp only [mul_def, one_def] <;> ring
  mul_one x := by apply ext3 <;> simp only [mul_def, one_def] <;> ring
  zero_mul x := by apply ext3 <;> simp only [mul_def, zero_def] <;> ring
  mul_zero x := by apply ext3 <;> simp only [mul_def, zero_def] <;> ring
  left_distrib x y z := by apply ext3 <;> simp only [mul_def, add_def] <;> ring
  right_distrib x y z := by apply ext3 <;> simp only [mul_def, add_def] <;> ring
  neg_add_cancel x := by apply ext3 <;> simp only [add_def, neg_def, zero_def] <;> ring
  mul_comm x y := by apply ext3 <;> simp only [mul_def] <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec

theorem isField : IsField F27 where
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_comm := mul_comm
  mul_inv_cancel := by
    have h : ∀ x : F27, x ≠ 0 → ∃ y, x * y = 1 := by decide +kernel
    exact h

noncomputable instance : Field F27 := isField.toField

end F27

noncomputable def fpoly : (ZMod 3)[X] := X ^ 7 + X + 2

theorem count9 : Fintype.card {pt : F9 × F9 // pt.2 ^ 2 = pt.1 ^ 7 + pt.1 + 2} = 9 := by
  decide +kernel

theorem count27 : Fintype.card {pt : F27 × F27 // pt.2 ^ 2 = pt.1 ^ 7 + pt.1 + 2} = 9 := by
  decide +kernel

theorem count3 : Fintype.card {pt : ZMod 3 × ZMod 3 // pt.2 ^ 2 = pt.1 ^ 7 + pt.1 + 2} = 3 := by
  decide +kernel


noncomputable def emb9 : ZMod 3 →+* F9 where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' := by decide
  map_zero' := rfl
  map_add' := by decide

noncomputable instance : Algebra (ZMod 3) F9 := emb9.toAlgebra

noncomputable def emb27 : ZMod 3 →+* F27 where
  toFun r := ⟨r, 0, 0⟩
  map_one' := rfl
  map_mul' := by decide
  map_zero' := rfl
  map_add' := by decide

noncomputable instance : Algebra (ZMod 3) F27 := emb27.toAlgebra

theorem heval (E : Type) [Field E] [Algebra (ZMod 3) E] (x : E) :
    (fpoly.map (algebraMap (ZMod 3) E)).eval x = x ^ 7 + x + 2 := by
  simp [fpoly]

theorem hdeg : fpoly.natDegree = 7 := by
  unfold fpoly
  compute_degree!

theorem hsep : fpoly.Separable := by
  unfold Polynomial.Separable fpoly
  refine ⟨C 2, X, ?_⟩
  have h3 : (3 : (ZMod 3)[X]) = 0 := by
    have : ((3 : ℕ) : (ZMod 3)[X]) = 0 := CharP.cast_eq_zero _ 3
    exact_mod_cast this
  have hd : derivative (X ^ 7 + X + 2 : (ZMod 3)[X]) = 7 * X ^ 6 + 1 := by
    simp
    rw [map_ofNat C 6]
    norm_num
  rw [hd]
  have hc : (C 2 : (ZMod 3)[X]) = 2 := rfl
  rw [hc]
  linear_combination (3 * X ^ 7 + X + 1) * h3

theorem pc (E : Type) [Field E] [Algebra (ZMod 3) E] [Fintype E] [DecidableEq E] (n : ℕ)
    (hn : Fintype.card {pt : E × E // pt.2 ^ 2 = pt.1 ^ 7 + pt.1 + 2} = n) :
    OMA.S_arxiv_2508_16885.pointCount (ZMod 3) E fpoly = n + 1 := by
  unfold OMA.S_arxiv_2508_16885.pointCount
  rw [if_pos hdeg]
  congr 1
  rw [← hn, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun pt => by rw [heval]))

noncomputable def zz (t : ℝ) : ℂ := ⟨t / 2, Real.sqrt (12 - t ^ 2) / 2⟩

theorem zfacts (t : ℝ) (ht : t ^ 2 ≤ 12) :
    normSq (zz t) = 3 ∧ zz t + conj (zz t) = (t : ℂ) ∧ zz t * conj (zz t) = 3 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 12 - t ^ 2 by linarith)
  have hn : normSq (zz t) = 3 := by
    simp only [zz, normSq_mk]
    linear_combination h / 4
  refine ⟨hn, ?_, ?_⟩
  · apply Complex.ext <;> simp [zz]
  · rw [mul_conj, hn]
    norm_num

theorem psum (z w t : ℂ) (hs : z + w = t) (hp : z * w = 3) :
    z ^ 1 + w ^ 1 = t ∧ z ^ 2 + w ^ 2 = t ^ 2 - 6 ∧ z ^ 3 + w ^ 3 = t ^ 3 - 9 * t ∧
      z ^ 6 + w ^ 6 = (t ^ 3 - 9 * t) ^ 2 - 54 := by
  have h3 : z ^ 3 + w ^ 3 = t ^ 3 - 9 * t := by
    linear_combination ((z + w) ^ 2 + (z + w) * t + t ^ 2 - 9) * hs - 3 * (z + w) * hp
  refine ⟨by simpa using hs, ?_, h3, ?_⟩
  · linear_combination (z + w + t) * hs - 2 * hp
  · linear_combination (z ^ 3 + w ^ 3 + t ^ 3 - 9 * t) * h3 -
      2 * ((z * w) ^ 2 + 3 * (z * w) + 9) * hp

end OMA.P_arxiv_2508_16885

open OMA.P_arxiv_2508_16885 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2508_16885.main) := by
  intro h
  have hcont : Continuous (fun t : ℝ => t ^ 3 - 9 * t - 6) := by fun_prop
  obtain ⟨t0, ⟨h0a, h0b⟩, h0⟩ := intermediate_value_Icc (show (16 / 5 : ℝ) ≤ 33 / 10 by norm_num)
    hcont.continuousOn (show (0 : ℝ) ∈ Set.Icc ((16 / 5 : ℝ) ^ 3 - 9 * (16 / 5) - 6)
      ((33 / 10 : ℝ) ^ 3 - 9 * (33 / 10) - 6) by norm_num)
  obtain ⟨t1, ⟨h1a, h1b⟩, h1⟩ := intermediate_value_Icc' (show (-4 / 5 : ℝ) ≤ -7 / 10 by norm_num)
    hcont.continuousOn (show (0 : ℝ) ∈ Set.Icc ((-7 / 10 : ℝ) ^ 3 - 9 * (-7 / 10) - 6)
      ((-4 / 5 : ℝ) ^ 3 - 9 * (-4 / 5) - 6) by norm_num)
  simp only at h0 h1
  have hC : t0 ^ 2 + t0 * t1 + t1 ^ 2 - 9 = 0 := by
    have hne : t0 - t1 ≠ 0 := by intro hh; linarith
    have : (t0 - t1) * (t0 ^ 2 + t0 * t1 + t1 ^ 2 - 9) = 0 := by linear_combination h0 - h1
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hne
    · exact h'
  set t2 := -(t0 + t1) with ht2
  have h2 : t2 ^ 3 - 9 * t2 - 6 = 0 := by
    rw [ht2]
    linear_combination (1 / 2 : ℝ) * h0 + (1 / 2 : ℝ) * h1 - (3 / 2 : ℝ) * (t0 + t1) * hC
  have b0 : t0 ^ 2 ≤ 12 := by nlinarith
  have b1 : t1 ^ 2 ≤ 12 := by nlinarith
  have b2 : t2 ^ 2 ≤ 12 := by rw [ht2]; nlinarith
  obtain ⟨n0, s0, p0⟩ := zfacts t0 b0
  obtain ⟨n1, s1, p1⟩ := zfacts t1 b1
  obtain ⟨n2, s2, p2⟩ := zfacts t2 b2
  obtain ⟨q01, q02, q03, q06⟩ := psum _ _ _ s0 p0
  obtain ⟨q11, q12, q13, q16⟩ := psum _ _ _ s1 p1
  obtain ⟨q21, q22, q23, q26⟩ := psum _ _ _ s2 p2
  have c0 : ((t0 : ℂ) ^ 3 - 9 * t0) = 6 := by
    have : t0 ^ 3 - 9 * t0 = 6 := by linarith
    exact_mod_cast this
  have c1 : ((t1 : ℂ) ^ 3 - 9 * t1) = 6 := by
    have : t1 ^ 3 - 9 * t1 = 6 := by linarith
    exact_mod_cast this
  have c2 : ((t2 : ℂ) ^ 3 - 9 * t2) = 6 := by
    have : t2 ^ 3 - 9 * t2 = 6 := by linarith
    exact_mod_cast this
  let w : Fin 3 → ℂ := ![zz t0, zz t1, zz t2]
  have hpc3 : OMA.S_arxiv_2508_16885.pointCount (ZMod 3) (ZMod 3) fpoly = 4 :=
    pc (ZMod 3) 3 count3
  have hpc9 : OMA.S_arxiv_2508_16885.pointCount (ZMod 3) F9 fpoly = 10 :=
    pc F9 9 count9
  have hpc27 : OMA.S_arxiv_2508_16885.pointCount (ZMod 3) F27 fpoly = 10 :=
    pc F27 9 count27
  have hF : Nat.card (ZMod 3) = 3 ^ 1 := by rw [Nat.card_zmod]; rfl
  have hE2 : Nat.card F9 = Nat.card (ZMod 3) ^ 2 := by
    rw [Nat.card_zmod, Nat.card_eq_fintype_card]; rfl
  have hE3 : Nat.card F27 = Nat.card (ZMod 3) ^ 3 := by
    rw [Nat.card_zmod, Nat.card_eq_fintype_card]; rfl
  have hw : ∀ i, normSq (w i) = (Nat.card (ZMod 3) : ℝ) := by
    intro i
    rw [Nat.card_zmod]
    fin_cases i
    · show normSq (zz t0) = ((3 : ℕ) : ℝ)
      rw [n0]; norm_num
    · show normSq (zz t1) = ((3 : ℕ) : ℝ)
      rw [n1]; norm_num
    · show normSq (zz t2) = ((3 : ℕ) : ℝ)
      rw [n2]; norm_num
  have hsum2 : (t0 : ℂ) ^ 2 + (t1 : ℂ) ^ 2 + (t2 : ℂ) ^ 2 = 18 := by
    have : t0 ^ 2 + t1 ^ 2 + t2 ^ 2 = 18 := by rw [ht2]; linear_combination 2 * hC
    exact_mod_cast this
  have hP1 : OMA.S_arxiv_2508_16885.powerSum w 1 =
      (Nat.card (ZMod 3) : ℂ) + 1 - (OMA.S_arxiv_2508_16885.pointCount (ZMod 3) (ZMod 3) fpoly : ℂ) := by
    rw [hpc3, Nat.card_zmod]
    simp only [OMA.S_arxiv_2508_16885.powerSum, Fin.sum_univ_three, w, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [q01, q11, q21, ht2]
    push_cast
    ring
  have hP2 : OMA.S_arxiv_2508_16885.powerSum w 2 =
      (Nat.card (ZMod 3) : ℂ) ^ 2 + 1 - (OMA.S_arxiv_2508_16885.pointCount (ZMod 3) F9 fpoly : ℂ) := by
    rw [hpc9, Nat.card_zmod]
    simp only [OMA.S_arxiv_2508_16885.powerSum, Fin.sum_univ_three, w, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [q02, q12, q22]
    linear_combination hsum2
  have hP3 : OMA.S_arxiv_2508_16885.powerSum w 3 =
      (Nat.card (ZMod 3) : ℂ) ^ 3 + 1 - (OMA.S_arxiv_2508_16885.pointCount (ZMod 3) F27 fpoly : ℂ) := by
    rw [hpc27, Nat.card_zmod]
    simp only [OMA.S_arxiv_2508_16885.powerSum, Fin.sum_univ_three, w, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [q03, q13, q23, c0, c1, c2]
    norm_num
  have ha : ∀ i, (((fun _ : Fin 3 => (18 : ℤ)) i : ℤ) : ℂ) = -(w i ^ 6 + conj (w i) ^ 6) := by
    intro i
    fin_cases i
    · show ((18 : ℤ) : ℂ) = -(zz t0 ^ 6 + conj (zz t0) ^ 6)
      rw [q06, c0]; norm_num
    · show ((18 : ℤ) : ℂ) = -(zz t1 ^ 6 + conj (zz t1) ^ 6)
      rw [q16, c1]; norm_num
    · show ((18 : ℤ) : ℂ) = -(zz t2 ^ 6 + conj (zz t2) ^ 6)
      rw [q26, c2]; norm_num
  have := h (ZMod 3) F9 F27 3 1 6 Nat.prime_three ⟨1, rfl⟩ one_pos (by norm_num) hF hE2 hE3
    fpoly hsep (Or.inl hdeg) w hw hP1 hP2 hP3 (fun _ => 18) monotone_const ha
    (fun _ => by norm_num)
  exact this (Or.inr ⟨by norm_num, by norm_num⟩)
