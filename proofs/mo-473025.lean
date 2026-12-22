import OMAStatements.S_mo_473025
import Mathlib.Tactic.Ring

open OMA.S_mo_473025

namespace OMA.P_mo_473025

lemma mat2_ext {A : Type} {M N : Mat2 A}
    (ha : M.a = N.a) (hb : M.b = N.b) (hc : M.c = N.c) (hd : M.d = N.d) : M = N := by
  cases M; cases N; congr

lemma mat2_mul_assoc {A : Type} [CommRing A] (M N K : Mat2 A) :
    (M.mul N).mul K = M.mul (N.mul K) := by
  apply mat2_ext <;> dsimp [Mat2.mul] <;> ring

lemma mat2_one_mul {A : Type} [CommRing A] (M : Mat2 A) :
    Mat2.one.mul M = M := by
  apply mat2_ext <;> dsimp [Mat2.one, Mat2.mul] <;> ring

lemma mat2_mul_one {A : Type} [CommRing A] (M : Mat2 A) :
    M.mul Mat2.one = M := by
  apply mat2_ext <;> dsimp [Mat2.one, Mat2.mul] <;> ring

lemma mat2_det_mul {A : Type} [CommRing A] (M N : Mat2 A) :
    (M.mul N).det = M.det * N.det := by
  dsimp [Mat2.det, Mat2.mul]; ring

lemma mat2_det_one {A : Type} [CommRing A] :
    (Mat2.one : Mat2 A).det = 1 := by
  dsimp [Mat2.det, Mat2.one]; ring

lemma mat2_mulVec_mul {A : Type} [CommRing A] (M N : Mat2 A) (v : A × A) :
    (M.mul N).mulVec v = M.mulVec (N.mulVec v) := by
  ext <;> dsimp [Mat2.mul, Mat2.mulVec] <;> ring

lemma mat2_mulVec_one {A : Type} [CommRing A] (v : A × A) :
    Mat2.one.mulVec v = v := by
  ext <;> dsimp [Mat2.one, Mat2.mulVec] <;> ring

lemma gl2_inv_mul_mat {A : Type} [CommRing A] (P : GL2 A) :
    P.inv.mat.mul P.mat = Mat2.one := by
  have hdet : P.mat.a * P.mat.d - P.mat.b * P.mat.c = P.detUnit.1 := P.det_eq
  have hinv : P.detUnit.inv * P.detUnit.1 = 1 := P.detUnit.inv_val
  apply mat2_ext <;> dsimp [GL2.inv, Mat2.mul, Mat2.one]
  · calc P.detUnit.inv * P.mat.d * P.mat.a + -(P.detUnit.inv * P.mat.b) * P.mat.c
        = P.detUnit.inv * (P.mat.a * P.mat.d - P.mat.b * P.mat.c) := by ring
      _ = P.detUnit.inv * P.detUnit.1 := by rw [hdet]
      _ = 1 := hinv
  · ring
  · ring
  · calc -(P.detUnit.inv * P.mat.c) * P.mat.b + P.detUnit.inv * P.mat.a * P.mat.d
        = P.detUnit.inv * (P.mat.a * P.mat.d - P.mat.b * P.mat.c) := by ring
      _ = P.detUnit.inv * P.detUnit.1 := by rw [hdet]
      _ = 1 := hinv

lemma gl2_mul_inv_mat {A : Type} [CommRing A] (P : GL2 A) :
    P.mat.mul P.inv.mat = Mat2.one := by
  have hdet : P.mat.a * P.mat.d - P.mat.b * P.mat.c = P.detUnit.1 := P.det_eq
  have hinv : P.detUnit.inv * P.detUnit.1 = 1 := P.detUnit.inv_val
  apply mat2_ext <;> dsimp [GL2.inv, Mat2.mul, Mat2.one]
  · calc P.mat.a * (P.detUnit.inv * P.mat.d) + P.mat.b * -(P.detUnit.inv * P.mat.c)
        = P.detUnit.inv * (P.mat.a * P.mat.d - P.mat.b * P.mat.c) := by ring
      _ = P.detUnit.inv * P.detUnit.1 := by rw [hdet]
      _ = 1 := hinv
  · ring
  · ring
  · calc P.mat.c * -(P.detUnit.inv * P.mat.b) + P.mat.d * (P.detUnit.inv * P.mat.a)
        = P.detUnit.inv * (P.mat.a * P.mat.d - P.mat.b * P.mat.c) := by ring
      _ = P.detUnit.inv * P.detUnit.1 := by rw [hdet]
      _ = 1 := hinv

lemma gl2_det_conj {A : Type} [CommRing A] (P : GL2 A) (M : Mat2 A) :
    ((P.inv.mat.mul M).mul P.mat).det = M.det := by
  rw [mat2_det_mul, mat2_det_mul, mul_right_comm, ← mat2_det_mul, gl2_inv_mul_mat,
      mat2_det_one, one_mul]

lemma conj_mulVec_e1 {A : Type} [CommRing A] (P : GL2 A) (M : Mat2 A) (x : A)
    (ha : ((P.inv.mat.mul M).mul P.mat).a = x)
    (hc : ((P.inv.mat.mul M).mul P.mat).c = 0) :
    M.mulVec (P.mat.a, P.mat.c) = (x * P.mat.a, x * P.mat.c) := by
  have h1 : ((P.inv.mat.mul M).mul P.mat).mulVec (1, 0) = (x, 0) := by
    ext <;> dsimp [Mat2.mulVec] <;> simp [ha, hc]
  have h2 : P.mat.mulVec (((P.inv.mat.mul M).mul P.mat).mulVec (1, 0)) =
      M.mulVec (P.mat.mulVec (1, 0)) := by
    rw [← mat2_mulVec_mul, ← mat2_mul_assoc, ← mat2_mul_assoc, gl2_mul_inv_mat, mat2_one_mul,
        mat2_mulVec_mul]
  rw [h1] at h2
  have h3 : P.mat.mulVec (1, 0) = (P.mat.a, P.mat.c) := by
    ext <;> dsimp [Mat2.mulVec] <;> ring
  have h4 : P.mat.mulVec (x, 0) = (x * P.mat.a, x * P.mat.c) := by
    ext <;> dsimp [Mat2.mulVec] <;> ring
  rw [h3, h4] at h2
  exact h2.symm

lemma part1_fwd {I : Type} [Group I] {A : Type} [CommRing A] (hloc : IsLocalCommRing A)
    (ρ : Rep2 I A) (χ : I → Aˣ) (hord : IsOrdinary ρ χ) :
    ∃ v : A × A, IsUnimodular v ∧
      ∀ g : I, (ρ.toFun g).mat.mulVec v = ((χ g).1 * v.1, (χ g).1 * v.2) ∧
        (ρ.toFun g).mat.det = (χ g).1 := by
  rcases hord with ⟨P, hP⟩
  refine ⟨(P.mat.a, P.mat.c), ?_, ?_⟩
  · have hdet_u : IsUnit (P.mat.a * P.mat.d + -(P.mat.b * P.mat.c)) := by
      have : P.mat.a * P.mat.d + -(P.mat.b * P.mat.c) = P.detUnit.1 := by
        rw [← sub_eq_add_neg]; exact P.det_eq
      rw [this]
      exact P.detUnit.isUnit
    rcases hloc.2 _ _ hdet_u with h1 | h2
    · left; exact isUnit_of_mul_isUnit_left h1
    · right
      have h3 : IsUnit (P.mat.b * P.mat.c) := by simpa [neg_neg] using h2.neg
      exact isUnit_of_mul_isUnit_right h3
  · intro g
    rcases hP g with ⟨ha, hc, hd⟩
    refine ⟨conj_mulVec_e1 P (ρ.toFun g).mat (χ g).1 ha hc, ?_⟩
    rw [← gl2_det_conj P (ρ.toFun g).mat]
    dsimp [Mat2.det]
    rw [ha, hc, hd]; ring

lemma part1_bwd {I : Type} [Group I] {A : Type} [CommRing A]
    (ρ : Rep2 I A) (χ : I → Aˣ)
    (h : ∃ v : A × A, IsUnimodular v ∧
      ∀ g : I, (ρ.toFun g).mat.mulVec v = ((χ g).1 * v.1, (χ g).1 * v.2) ∧
        (ρ.toFun g).mat.det = (χ g).1) :
    IsOrdinary ρ χ := by
  rcases h with ⟨v, hv, hg⟩
  have hP_exists : ∃ P : GL2 A, P.mat.a = v.1 ∧ P.mat.c = v.2 := by
    rcases hv with h1 | h2
    · rcases h1 with ⟨u, hu⟩
      refine ⟨⟨⟨v.1, 0, v.2, 1⟩, u, ?_⟩, rfl, rfl⟩
      dsimp [Mat2.det]; rw [← hu]; ring
    · rcases h2 with ⟨u, hu⟩
      refine ⟨⟨⟨v.1, 1, v.2, 0⟩, -u, ?_⟩, rfl, rfl⟩
      dsimp [Mat2.det, Units.val_neg]; rw [← hu]; ring
  rcases hP_exists with ⟨P, hPa, hPc⟩
  refine ⟨P, fun g => ?_⟩
  rcases hg g with ⟨hvec, hdet⟩
  have hP1 : P.mat.mulVec (1, 0) = v := by
    ext <;> dsimp [Mat2.mulVec] <;> simp [hPa, hPc]
  have hPinv_v : P.inv.mat.mulVec v = (1, 0) := by
    rw [← hP1, ← mat2_mulVec_mul, gl2_inv_mul_mat, mat2_mulVec_one]
  have hMe1 : ((P.inv.mat.mul (ρ.toFun g).mat).mul P.mat).mulVec (1, 0) = ((χ g).1, 0) := by
    rw [mat2_mulVec_mul, mat2_mulVec_mul, hP1, hvec]
    have hscale : ∀ (N : Mat2 A) (x : A) (w : A × A),
        N.mulVec (x * w.1, x * w.2) = (x * (N.mulVec w).1, x * (N.mulVec w).2) := by
      intro N x w; ext <;> dsimp [Mat2.mulVec] <;> ring
    rw [hscale, hPinv_v]; ext <;> ring
  have ha : ((P.inv.mat.mul (ρ.toFun g).mat).mul P.mat).a = (χ g).1 := by
    have := congrArg Prod.fst hMe1
    dsimp [Mat2.mulVec] at this
    simpa using this
  have hc : ((P.inv.mat.mul (ρ.toFun g).mat).mul P.mat).c = 0 := by
    have := congrArg Prod.snd hMe1
    dsimp [Mat2.mulVec] at this
    simpa using this
  have hd : ((P.inv.mat.mul (ρ.toFun g).mat).mul P.mat).d = 1 := by
    have hd1 : ((P.inv.mat.mul (ρ.toFun g).mat).mul P.mat).det = (χ g).1 := by
      rw [gl2_det_conj, hdet]
    dsimp [Mat2.det] at hd1
    rw [ha, hc] at hd1
    have hd2 : (χ g).1 * ((P.inv.mat.mul (ρ.toFun g).mat).mul P.mat).d = (χ g).1 * 1 := by
      rw [mul_one]; simpa using hd1
    exact (χ g).isUnit.mul_left_cancel hd2
  exact ⟨ha, hc, hd⟩

lemma part2 {I : Type} [Group I] {A : Type} [CommRing A]
    (ρ : Rep2 I A) (χ : I → Aˣ) (P : GL2 A)
    (hP : ∀ g : I,
      let M := (P.inv.mat.mul (ρ.toFun g).mat).mul P.mat
      M.a = (χ g).1 ∧ M.c = 0 ∧ M.d = 1)
    (hg0 : ∃ g₀ : I, IsUnit ((χ g₀).1 - 1))
    (w : A × A)
    (hw : ∀ g : I, (ρ.toFun g).mat.mulVec w = ((χ g).1 * w.1, (χ g).1 * w.2)) :
    ∃ t : A, w = (t * P.mat.a, t * P.mat.c) := by
  rcases hg0 with ⟨g₀, hu⟩
  rcases hP g₀ with ⟨_, hc, hd⟩
  let u := P.inv.mat.mulVec w
  have hPu : P.mat.mulVec u = w := by
    dsimp [u]; rw [← mat2_mulVec_mul, gl2_mul_inv_mat, mat2_mulVec_one]
  have hscale : ∀ (N : Mat2 A) (x : A) (z : A × A),
      N.mulVec (x * z.1, x * z.2) = (x * (N.mulVec z).1, x * (N.mulVec z).2) := by
    intro N x z; ext <;> dsimp [Mat2.mulVec] <;> ring
  have hMu : ((P.inv.mat.mul (ρ.toFun g₀).mat).mul P.mat).mulVec u =
      ((χ g₀).1 * u.1, (χ g₀).1 * u.2) := by
    rw [mat2_mulVec_mul, mat2_mulVec_mul, hPu, hw g₀, hscale]
  have hsnd := congrArg Prod.snd hMu
  dsimp [Mat2.mulVec] at hsnd
  rw [hc, hd] at hsnd
  have hzero : ((χ g₀).1 - 1) * u.2 = 0 := by
    have : u.2 = (χ g₀).1 * u.2 := by simpa using hsnd
    calc ((χ g₀).1 - 1) * u.2 = (χ g₀).1 * u.2 - u.2 := by ring
      _ = 0 := sub_eq_zero.mpr this.symm
  have hu2 : u.2 = 0 := by
    rw [← mul_zero ((χ g₀).1 - 1)] at hzero
    exact hu.mul_left_cancel hzero
  refine ⟨u.1, ?_⟩
  rw [← hPu]
  ext <;> dsimp [Mat2.mulVec] <;> rw [hu2] <;> ring

lemma part3 {A : Type} [CommRing A] (hloc : IsLocalCommRing A)
    (M : GL2 A) (χ₀ : Aˣ)
    (hdet : M.mat.det = χ₀.1)
    (htr : M.mat.trace = χ₀.1 + 1)
    (ha1 : IsUnit (M.mat.a - 1))
    (hdχ : IsUnit (χ₀.1 - M.mat.d))
    (hc : ¬ IsUnit M.mat.c) :
    ∃ P : GL2 A, (P.inv.mat.mul M.mat).mul P.mat = ⟨χ₀.1, 0, 0, 1⟩ := by
  rcases ha1 with ⟨ua, hua⟩
  rcases hdχ with ⟨ud, hud⟩
  let r : A := M.mat.c * ud.inv
  let q : A := -(M.mat.b * ua.inv)
  let Pmat : Mat2 A := ⟨1, q, r, 1⟩
  have hdetP_unit : IsUnit Pmat.det := by
    have hsum : IsUnit (Pmat.det + q * r) := by
      have : Pmat.det + q * r = 1 := by dsimp [Mat2.det, Pmat]; ring
      rw [this]; exact isUnit_one
    rcases hloc.2 _ _ hsum with h1 | h2
    · exact h1
    · exfalso
      have h4 : IsUnit r := isUnit_of_mul_isUnit_right h2
      exact hc (isUnit_of_mul_isUnit_left h4)
  rcases hdetP_unit with ⟨uP, huP⟩
  let P : GL2 A := ⟨Pmat, uP, huP.symm⟩
  refine ⟨P, ?_⟩
  have hbc1 : (M.mat.a - 1) * (M.mat.d - 1) = M.mat.b * M.mat.c := by
    dsimp [Mat2.det] at hdet; dsimp [Mat2.trace] at htr
    calc (M.mat.a - 1) * (M.mat.d - 1)
        = (M.mat.a * M.mat.d - M.mat.b * M.mat.c) - (M.mat.a + M.mat.d) + 1 + M.mat.b * M.mat.c := by ring
      _ = χ₀.1 - (χ₀.1 + 1) + 1 + M.mat.b * M.mat.c := by rw [hdet, htr]
      _ = M.mat.b * M.mat.c := by ring
  have hbc2 : (M.mat.a - χ₀.1) * (χ₀.1 - M.mat.d) = -(M.mat.b * M.mat.c) := by
    dsimp [Mat2.det] at hdet; dsimp [Mat2.trace] at htr
    calc (M.mat.a - χ₀.1) * (χ₀.1 - M.mat.d)
        = -(M.mat.a * M.mat.d - M.mat.b * M.mat.c) + χ₀.1 * (M.mat.a + M.mat.d) - χ₀.1 * χ₀.1 - M.mat.b * M.mat.c := by ring
      _ = -χ₀.1 + χ₀.1 * (χ₀.1 + 1) - χ₀.1 * χ₀.1 - M.mat.b * M.mat.c := by rw [hdet, htr]
      _ = -(M.mat.b * M.mat.c) := by ring
  have hua_mul : (M.mat.a - 1) * ua.inv = 1 := by rw [← hua]; exact ua.val_inv
  have hud_mul : (χ₀.1 - M.mat.d) * ud.inv = 1 := by rw [← hud]; exact ud.val_inv
  have hMP : M.mat.mul Pmat = Pmat.mul ⟨χ₀.1, 0, 0, 1⟩ := by
    apply mat2_ext <;> dsimp [Mat2.mul, Pmat, q, r]
    · calc M.mat.a * 1 + M.mat.b * (M.mat.c * ud.inv)
          = M.mat.a + (M.mat.b * M.mat.c) * ud.inv := by ring
        _ = M.mat.a - (-(M.mat.b * M.mat.c)) * ud.inv := by ring
        _ = M.mat.a - ((M.mat.a - χ₀.1) * (χ₀.1 - M.mat.d)) * ud.inv := by rw [← hbc2]
        _ = M.mat.a - (M.mat.a - χ₀.1) * ((χ₀.1 - M.mat.d) * ud.inv) := by ring
        _ = M.mat.a - (M.mat.a - χ₀.1) * 1 := by rw [hud_mul]
        _ = 1 * χ₀.1 + -(M.mat.b * ua.inv) * 0 := by ring
    · calc M.mat.a * -(M.mat.b * ua.inv) + M.mat.b * 1
          = -((M.mat.a - 1) * ua.inv) * M.mat.b + M.mat.b + -(M.mat.b * ua.inv) := by ring
        _ = -1 * M.mat.b + M.mat.b + -(M.mat.b * ua.inv) := by rw [hua_mul]
        _ = 1 * 0 + -(M.mat.b * ua.inv) * 1 := by ring
    · calc M.mat.c * 1 + M.mat.d * (M.mat.c * ud.inv)
          = M.mat.c * 1 + M.mat.c * (M.mat.d * ud.inv) := by ring
        _ = M.mat.c * ((χ₀.1 - M.mat.d) * ud.inv) + M.mat.c * (M.mat.d * ud.inv) := by rw [hud_mul]
        _ = M.mat.c * ud.inv * χ₀.1 + 1 * 0 := by ring
    · calc M.mat.c * -(M.mat.b * ua.inv) + M.mat.d * 1
          = -(M.mat.b * M.mat.c) * ua.inv + M.mat.d := by ring
        _ = -((M.mat.a - 1) * (M.mat.d - 1)) * ua.inv + M.mat.d := by rw [← hbc1]
        _ = -(((M.mat.a - 1) * ua.inv) * (M.mat.d - 1)) + M.mat.d := by ring
        _ = -(1 * (M.mat.d - 1)) + M.mat.d := by rw [hua_mul]
        _ = M.mat.c * ud.inv * 0 + 1 * 1 := by ring
  rw [mat2_mul_assoc, hMP, ← mat2_mul_assoc, gl2_inv_mul_mat, mat2_one_mul]

lemma dual_ext {k : Type} {x y : DualNum k} (hre : x.re = y.re) (heps : x.eps = y.eps) :
    x = y := by
  cases x; cases y; congr

lemma dual_zero_re {k : Type} [Zero k] : (0 : DualNum k).re = 0 := rfl
lemma dual_zero_eps {k : Type} [Zero k] : (0 : DualNum k).eps = 0 := rfl
lemma dual_one_re {k : Type} [Zero k] [One k] : (1 : DualNum k).re = 1 := rfl
lemma dual_one_eps {k : Type} [Zero k] [One k] : (1 : DualNum k).eps = 0 := rfl
lemma dual_add_re {k : Type} [Add k] (x y : DualNum k) : (x + y).re = x.re + y.re := rfl
lemma dual_add_eps {k : Type} [Add k] (x y : DualNum k) : (x + y).eps = x.eps + y.eps := rfl
lemma dual_neg_re {k : Type} [Neg k] (x : DualNum k) : (-x).re = -x.re := rfl
lemma dual_neg_eps {k : Type} [Neg k] (x : DualNum k) : (-x).eps = -x.eps := rfl
lemma dual_mul_re {k : Type} [Add k] [Mul k] (x y : DualNum k) :
    (x * y).re = x.re * y.re := rfl
lemma dual_mul_eps {k : Type} [Add k] [Mul k] (x y : DualNum k) :
    (x * y).eps = x.re * y.eps + x.eps * y.re := rfl
lemma dual_sub_re {k : Type} [CommRing k] (x y : DualNum k) :
    (x - y).re = x.re - y.re := by
  rw [sub_eq_add_neg, dual_add_re, dual_neg_re, ← sub_eq_add_neg]
lemma dual_sub_eps {k : Type} [CommRing k] (x y : DualNum k) :
    (x - y).eps = x.eps - y.eps := by
  rw [sub_eq_add_neg, dual_add_eps, dual_neg_eps, ← sub_eq_add_neg]

def rhoMat {k : Type} [CommRing k] (g : ZGroup) : Mat2 (DualNum k) :=
  ⟨⟨1, 0⟩, ⟨0, -(g.val : k)⟩, ⟨0, (g.val : k)⟩, ⟨1, 0⟩⟩

lemma rhoMat_det {k : Type} [CommRing k] (g : ZGroup) :
    (rhoMat g : Mat2 (DualNum k)).det = 1 := by
  apply dual_ext
  · simp [Mat2.det, rhoMat, dual_sub_re, dual_mul_re, dual_one_re]
  · simp [Mat2.det, rhoMat, dual_sub_eps, dual_mul_eps, dual_one_eps]

def rho {k : Type} [CommRing k] : Rep2 ZGroup (DualNum k) where
  toFun g := ⟨rhoMat g, 1, rhoMat_det g⟩
  map_one := by
    apply mat2_ext <;> apply dual_ext <;>
      simp [rhoMat, Mat2.one, dual_one_re, dual_one_eps, dual_zero_re, dual_zero_eps]
    · exact show ((0 : ℤ) : k) = 0 by simp
    · exact show ((0 : ℤ) : k) = 0 by simp
  map_mul g h := by
    have hval : (g * h).val = g.val + h.val := rfl
    apply mat2_ext <;> apply dual_ext <;>
      simp [rhoMat, Mat2.mul, dual_add_re, dual_add_eps, dual_mul_re, dual_mul_eps, hval] <;>
      ring

lemma part4 (k : Type) [CommRing k] (hk : (1 : k) ≠ 0) :
    ∃ ρ : Rep2 ZGroup (DualNum k),
      (∀ g : ZGroup, matRed (ρ.toFun g).mat = Mat2.one) ∧
      (∀ g : ZGroup, (ρ.toFun g).mat.det = 1) ∧
      ¬ IsOrdinary ρ (fun _ => 1) := by
  refine ⟨rho, ?_, ?_, ?_⟩
  · intro g
    apply mat2_ext <;> rfl
  · intro g
    exact rhoMat_det g
  · intro ⟨P, hP⟩
    rcases hP ⟨1⟩ with ⟨ha, hc, _⟩
    have hv := conj_mulVec_e1 P (rho.toFun ⟨1⟩).mat 1 ha hc
    have h1 : (rho.toFun ⟨1⟩).mat.mulVec (P.mat.a, P.mat.c) =
        (P.mat.a, P.mat.c) := by
      simpa using hv
    have hfst := congrArg (fun p : DualNum k × DualNum k => p.1.eps) h1
    have hsnd := congrArg (fun p : DualNum k × DualNum k => p.2.eps) h1
    dsimp [rho, rhoMat, Mat2.mulVec] at hfst hsnd
    simp [dual_add_eps, dual_mul_eps] at hfst hsnd
    have hc_re : P.mat.c.re = 0 := hfst
    have ha_re : P.mat.a.re = 0 := hsnd
    have hdet_re : P.mat.det.re = 0 := by
      simp [Mat2.det, dual_sub_re, dual_mul_re, ha_re, hc_re]
    have hinv : (P.mat.det * P.detUnit.inv).re = (1 : k) := by
      rw [P.det_eq, P.detUnit.val_inv]; rfl
    have hzero : (P.mat.det * P.detUnit.inv).re = 0 := by
      rw [dual_mul_re, hdet_re, zero_mul]
    exact hk (hinv.symm.trans hzero)

end OMA.P_mo_473025

theorem OMA.solution : type_of% @OMA.S_mo_473025.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro I _ A _ hloc ρ χ
    exact ⟨OMA.P_mo_473025.part1_fwd hloc ρ χ, OMA.P_mo_473025.part1_bwd ρ χ⟩
  · intro I _ A _ ρ χ P hP hg0 w hw
    exact OMA.P_mo_473025.part2 ρ χ P hP hg0 w hw
  · intro A _ hloc M χ₀ hdet htr ha1 hdχ hc
    exact OMA.P_mo_473025.part3 hloc M χ₀ hdet htr ha1 hdχ hc
  · intro k _ hk
    exact OMA.P_mo_473025.part4 k hk
