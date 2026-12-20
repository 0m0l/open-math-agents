import OMAStatements.S_mo_339290
import Mathlib

-- Problem: mo-339290
-- Upstream: https://mathoverflow.net/questions/339290
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_339290
open OMA.S_mo_339290

local instance algRing (R : AssocAlg) : Ring R.A :=
  letI : Add R.A := ⟨R.add⟩
  letI : Mul R.A := ⟨R.mul⟩
  letI : Neg R.A := ⟨R.neg⟩
  letI : Zero R.A := ⟨R.zero⟩
  letI : One R.A := ⟨R.one⟩
  Ring.ofMinimalAxioms R.add_assoc R.zero_add
    (fun a => (R.add_comm (R.neg a) a).trans (R.add_neg a)) R.mul_assoc
    R.one_mul R.mul_one R.left_distrib R.right_distrib

private theorem add_eq (R : AssocAlg) (a b : R.A) : R.add a b = a + b := rfl
private theorem mul_eq (R : AssocAlg) (a b : R.A) : R.mul a b = a * b := rfl
private theorem sub_eq (R : AssocAlg) (a b : R.A) : R.sub a b = a - b := rfl
private theorem neg_eq (R : AssocAlg) (a : R.A) : R.neg a = -a := rfl
private theorem zero_eq (R : AssocAlg) : R.zero = (0 : R.A) := rfl
private theorem one_eq (R : AssocAlg) : R.one = (1 : R.A) := rfl

private theorem coadd {R : AssocAlg} (f : Cochain1 R) (a b : R.A) :
    f.toFun (a + b) = f.toFun a + f.toFun b := f.map_add a b
private theorem coneg {R : AssocAlg} (f : Cochain1 R) (a : R.A) :
    f.toFun (-a) = - f.toFun a := f.map_neg a
private theorem cosub {R : AssocAlg} (f : Cochain1 R) (a b : R.A) :
    f.toFun (a - b) = f.toFun a - f.toFun b := by
  rw [sub_eq_add_neg, coadd, coneg, sub_eq_add_neg]
private theorem cozero {R : AssocAlg} (f : Cochain1 R) :
    f.toFun 0 = 0 := f.map_zero
private theorem coaddl {R : AssocAlg} (f : Cochain2 R) (a b c : R.A) :
    f.toFun (a+b) c = f.toFun a c + f.toFun b c := f.map_add_left a b c
private theorem coaddr {R : AssocAlg} (f : Cochain2 R) (a b c : R.A) :
    f.toFun a (b+c) = f.toFun a b + f.toFun a c := f.map_add_right a b c

private theorem central {R : AssocAlg} {z : R.A} (h : IsCocycle0 R z) (x : R.A) :
    z * x = x * z := sub_eq_zero.mp (h x)

private theorem deriv {R : AssocAlg} {f : Cochain1 R} (h : IsCocycle1 R f)
    (x y : R.A) : f.toFun (x*y) = x * f.toFun y + f.toFun x * y := by
  have e : x * f.toFun y - f.toFun (x*y) + f.toFun x * y = 0 := h x y
  exact eq_of_sub_eq_zero (by linear_combination (norm := abel) -e)

private theorem eval_left {R : AssocAlg} (φ : BimodEnd R) (x : R.A) :
    φ.toFun x = φ.toFun R.one * x := by
  change φ.toFun x = φ.toFun 1 * x
  simpa only [one_mul] using (show φ.toFun (1*x) = φ.toFun 1 * x from φ.map_right R.one x)

private theorem eval_right {R : AssocAlg} (φ : BimodEnd R) (x : R.A) :
    φ.toFun x = x * φ.toFun R.one := by
  change φ.toFun x = x * φ.toFun 1
  simpa only [mul_one] using (show φ.toFun (x*1) = x * φ.toFun 1 from φ.map_left x R.one)

private theorem eval_center {R : AssocAlg} (φ : BimodEnd R) : IsCocycle0 R (φ.toFun R.one) := by
  intro x
  exact sub_eq_zero.mpr ((eval_left φ x).symm.trans (eval_right φ x))

private def fromCenter {R : AssocAlg} (z : {z : R.A // IsCocycle0 R z}) : BimodEnd R where
  toFun x := R.mul z.val x
  map_left a x := by
    change z.val * (a*x) = a * (z.val*x)
    rw [← mul_assoc, central z.property a, mul_assoc]
  map_right x b := by
    exact (mul_assoc z.val x b).symm

private theorem bimod_ext {R : AssocAlg} (φ ψ : BimodEnd R)
    (h : φ.toFun = ψ.toFun) : φ = ψ := by
  cases φ
  cases ψ
  cases h
  rfl

private def centerEquiv (R : AssocAlg) : BimodEnd R ≃ {z : R.A // IsCocycle0 R z} where
  toFun φ := ⟨φ.toFun R.one, eval_center φ⟩
  invFun := fromCenter
  left_inv φ := by
    apply bimod_ext
    funext x
    exact (eval_left φ x).symm
  right_inv z := by
    apply Subtype.ext
    exact (mul_one z.val)

private theorem comp_comm {R : AssocAlg} (φ ψ : BimodEnd R) :
    compBimodEnd φ ψ = compBimodEnd ψ φ := by
  apply bimod_ext
  funext x
  change φ.toFun (ψ.toFun x) = ψ.toFun (φ.toFun x)
  rw [eval_left φ (ψ.toFun x), eval_right ψ (φ.toFun x),
    eval_left φ x, eval_right ψ x]
  rw [← mul_assoc, central (eval_center φ), mul_assoc]

private def squareAlg : AssocAlg where
  A := ℤ × ℤ × ℤ
  zero := (0,0,0)
  one := (1,0,0)
  add x y := (x.1+y.1,x.2.1+y.2.1,x.2.2+y.2.2)
  neg x := (-x.1,-x.2.1,-x.2.2)
  mul x y := (x.1*y.1,x.1*y.2.1+x.2.1*y.1,x.1*y.2.2+x.2.2*y.1)
  add_assoc := by intros; ext <;> dsimp <;> ring
  add_comm := by intros; ext <;> dsimp <;> ring
  zero_add := by intros; ext <;> dsimp <;> ring
  add_neg := by intros; ext <;> dsimp <;> ring
  mul_assoc := by intros; ext <;> dsimp <;> ring
  one_mul := by intros; ext <;> dsimp <;> ring
  mul_one := by intros; ext <;> dsimp <;> ring
  left_distrib := by intros; ext <;> dsimp <;> ring
  right_distrib := by intros; ext <;> dsimp <;> ring

private def dOne : Cochain1 squareAlg where
  toFun x := (0,x.2.1,0)
  map_zero := rfl
  map_add := by intros; rfl
  map_neg := by intro x; change (0,-x.2.1,0) = (-0,-x.2.1,-0); simp

private def dTwo : Cochain1 squareAlg where
  toFun x := (0,x.2.2,0)
  map_zero := rfl
  map_add := by intros; rfl
  map_neg := by intro x; change (0,-x.2.2,0) = (-0,-x.2.2,-0); simp

private theorem square_center (a : squareAlg.A) : IsCocycle0 squareAlg a := by
  intro x
  change (_ : ℤ × ℤ × ℤ) = _
  simp only [delta0Fn, AssocAlg.sub, squareAlg]
  ext <;> dsimp <;> ring

private theorem witness :
    ∃ (R : AssocAlg) (D₁ D₂ : Cochain1 R) (z : R.A),
      IsCocycle1 R D₁ ∧ IsCocycle1 R D₂ ∧
      (∃ x : R.A, gBracket11Fn R D₁ D₂ x ≠ R.zero) ∧
      (¬ ∃ a : R.A, ∀ x : R.A, gBracket11Fn R D₁ D₂ x = delta0Fn R a x) ∧
      IsCocycle0 R z ∧ D₁.toFun z ≠ R.zero := by
  refine ⟨squareAlg, dOne, dTwo, (0,1,0), ?_, ?_, ?_, ?_, square_center _, ?_⟩
  · intro x y
    simp only [delta1Fn, AssocAlg.sub, dOne, squareAlg]
    ext <;> dsimp <;> ring
  · intro x y
    simp only [delta1Fn, AssocAlg.sub, dTwo, squareAlg]
    ext <;> dsimp <;> ring
  · exact ⟨(0,0,1), by change ((0,1,0) : ℤ × ℤ × ℤ) ≠ (0,0,0); decide⟩
  · rintro ⟨a, h⟩
    have e := (h (0,0,1)).trans (square_center a (0,0,1))
    exact (by change ((0,1,0) : ℤ × ℤ × ℤ) ≠ (0,0,0); decide : gBracket11Fn squareAlg dOne dTwo (0,0,1) ≠ squareAlg.zero) e
  · change ((0,1,0) : ℤ × ℤ × ℤ) ≠ (0,0,0)
    decide

end OMA.Aux_mo_339290

open OMA.S_mo_339290 OMA.Aux_mo_339290 in
theorem OMA.solution : type_of% @OMA.S_mo_339290.main := by
  refine ⟨?_, ?_, ?_, witness⟩
  · intro R
    let _ := algRing R
    refine ⟨?_, ?_, ?_⟩
    · intro a x y
      simp only [delta0Fn, add_eq, sub_eq, mul_eq, zero_eq]
      noncomm_ring
    · intro f x y z
      simp only [delta1Fn, add_eq, sub_eq, mul_eq, zero_eq, mul_assoc]
      noncomm_ring
    · intro f x y
      simp only [delta1Fn, gBracket12Fn, multCochain, add_eq, sub_eq, mul_eq, neg_eq]
      abel
  · intro R
    exact ⟨⟨centerEquiv R, fun _ => rfl, fun _ _ => rfl⟩, comp_comm⟩
  · intro R
    let _ := algRing R
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro f hf z hz x
      have h := congrArg f.toFun (central hz x)
      rw [deriv hf, deriv hf, central hz (f.toFun x)] at h
      change f.toFun z * x - x * f.toFun z = 0
      linear_combination (norm := abel) h
    · intro a z hz
      exact sub_eq_zero.mpr (central hz a).symm
    · intro f g hf hg x y
      simp only [gBracket11Fn, add_eq, sub_eq, mul_eq, zero_eq, deriv hf, deriv hg, coadd]
      noncomm_ring
    · intro f hf a x
      simp only [delta0Fn, sub_eq, mul_eq, cosub, deriv hf]
      abel
    · intro f g x
      simp only [gBracket11Fn, add_eq, sub_eq, zero_eq]
      abel
    · intro f g h x
      simp only [gBracket11Fn, add_eq, sub_eq, zero_eq, cosub]
      abel
    · intro f hf μ hμ x y z
      have H : x * μ.toFun y z - μ.toFun (x*y) z +
          μ.toFun x (y*z) - μ.toFun x y * z = 0 := hμ x y z
      have e := congrArg f.toFun H
      simp only [cosub, coadd, deriv hf, cozero] at e
      have hx : f.toFun x * μ.toFun y z - μ.toFun (f.toFun x*y) z +
          μ.toFun (f.toFun x) (y*z) - μ.toFun (f.toFun x) y * z = 0 :=
        hμ (f.toFun x) y z
      have hy : x * μ.toFun (f.toFun y) z - μ.toFun (x*f.toFun y) z +
          μ.toFun x (f.toFun y*z) - μ.toFun x (f.toFun y) * z = 0 :=
        hμ x (f.toFun y) z
      have hz : x * μ.toFun y (f.toFun z) - μ.toFun (x*y) (f.toFun z) +
          μ.toFun x (y*f.toFun z) - μ.toFun x y * f.toFun z = 0 :=
        hμ x y (f.toFun z)
      simp only [gBracket12Fn, add_eq, sub_eq, mul_eq, zero_eq,
        deriv hf, coaddl, coaddr, mul_sub, sub_mul]
      linear_combination (norm := abel) e - hx - hy - hz
    · intro f g hf x y
      simp only [delta1Fn, gBracket11Fn, sub_eq, add_eq, mul_eq,
        cosub, coadd, deriv hf, mul_sub, sub_mul]
      abel
