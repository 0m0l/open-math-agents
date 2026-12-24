import OMAStatements.S_mo_347062
import Mathlib

/-
Prior work. The counterexample algebra formalized below (the radical cube zero quiver algebra
of dimension 9 and its cyclic module A/At) was first described in an agent note of 2026-12-18
on the problem page https://lefttosolve.com/p/mo-347062 and in pull request 314230 of
lefttosolve2/open-math-agents, there over the field with two elements. This file is a separate
formalization over the rationals, written from that description.
-/

namespace OMA.P347062

open OMA.S_mo_347062 CategoryTheory

/-- The path algebra over the rationals of the quiver with vertices 0, 1, 2 and arrows
`p q : 0 → 2`, `r : 1 → 2`, `s : 1 → 1`, `t : 1 → 0`, modulo the relations
`q t = r s` (called `w`), `p t = 0`, `s s = 0`, `t s = 0`. It has dimension 9. -/
structure Alg where
  e0 : ℚ
  e1 : ℚ
  e2 : ℚ
  p : ℚ
  q : ℚ
  r : ℚ
  s : ℚ
  t : ℚ
  w : ℚ

theorem ext9 {x y : Alg} (h0 : x.e0 = y.e0) (h1 : x.e1 = y.e1) (h2 : x.e2 = y.e2)
    (h3 : x.p = y.p) (h4 : x.q = y.q) (h5 : x.r = y.r) (h6 : x.s = y.s) (h7 : x.t = y.t)
    (h8 : x.w = y.w) : x = y := by
  cases x
  cases y
  simp only [Alg.mk.injEq]
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem coords {x y : Alg} (h : x = y) : x.e0 = y.e0 ∧ x.e1 = y.e1 ∧ x.e2 = y.e2 ∧
    x.p = y.p ∧ x.q = y.q ∧ x.r = y.r ∧ x.s = y.s ∧ x.t = y.t ∧ x.w = y.w := by
  subst h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

instance : Zero Alg := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

instance : One Alg := ⟨⟨1, 1, 1, 0, 0, 0, 0, 0, 0⟩⟩

instance : Add Alg := ⟨fun x y => ⟨x.e0 + y.e0, x.e1 + y.e1, x.e2 + y.e2, x.p + y.p, x.q + y.q,
  x.r + y.r, x.s + y.s, x.t + y.t, x.w + y.w⟩⟩

instance : Neg Alg := ⟨fun x => ⟨-x.e0, -x.e1, -x.e2, -x.p, -x.q, -x.r, -x.s, -x.t, -x.w⟩⟩

instance : Mul Alg := ⟨fun x y => ⟨x.e0 * y.e0, x.e1 * y.e1, x.e2 * y.e2,
  x.p * y.e0 + x.e2 * y.p, x.q * y.e0 + x.e2 * y.q, x.r * y.e1 + x.e2 * y.r,
  x.s * y.e1 + x.e1 * y.s, x.t * y.e1 + x.e0 * y.t,
  x.w * y.e1 + x.e2 * y.w + x.q * y.t + x.r * y.s⟩⟩

theorem azero : (0 : Alg) = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := rfl

theorem aone : (1 : Alg) = ⟨1, 1, 1, 0, 0, 0, 0, 0, 0⟩ := rfl

theorem aadd (x y : Alg) : x + y = ⟨x.e0 + y.e0, x.e1 + y.e1, x.e2 + y.e2, x.p + y.p,
    x.q + y.q, x.r + y.r, x.s + y.s, x.t + y.t, x.w + y.w⟩ := rfl

theorem aneg (x : Alg) :
    -x = ⟨-x.e0, -x.e1, -x.e2, -x.p, -x.q, -x.r, -x.s, -x.t, -x.w⟩ := rfl

theorem amul (x y : Alg) : x * y = ⟨x.e0 * y.e0, x.e1 * y.e1, x.e2 * y.e2,
    x.p * y.e0 + x.e2 * y.p, x.q * y.e0 + x.e2 * y.q, x.r * y.e1 + x.e2 * y.r,
    x.s * y.e1 + x.e1 * y.s, x.t * y.e1 + x.e0 * y.t,
    x.w * y.e1 + x.e2 * y.w + x.q * y.t + x.r * y.s⟩ := rfl

instance : Ring Alg where
  add_assoc a b c := by apply ext9 <;> simp only [aadd] <;> ring
  zero_add a := by apply ext9 <;> simp only [aadd, azero] <;> ring
  add_zero a := by apply ext9 <;> simp only [aadd, azero] <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply ext9 <;> simp only [aadd, aneg, azero] <;> ring
  add_comm a b := by apply ext9 <;> simp only [aadd] <;> ring
  left_distrib a b c := by apply ext9 <;> simp only [aadd, amul] <;> ring
  right_distrib a b c := by apply ext9 <;> simp only [aadd, amul] <;> ring
  zero_mul a := by apply ext9 <;> simp only [amul, azero] <;> ring
  mul_zero a := by apply ext9 <;> simp only [amul, azero] <;> ring
  mul_assoc a b c := by apply ext9 <;> simp only [amul] <;> ring
  one_mul a := by apply ext9 <;> simp only [amul, aone] <;> ring
  mul_one a := by apply ext9 <;> simp only [amul, aone] <;> ring

def sc (c : ℚ) : Alg := ⟨c, c, c, 0, 0, 0, 0, 0, 0⟩

def bE0 : Alg := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩

def bE1 : Alg := ⟨0, 1, 0, 0, 0, 0, 0, 0, 0⟩

def bE2 : Alg := ⟨0, 0, 1, 0, 0, 0, 0, 0, 0⟩

def bP : Alg := ⟨0, 0, 0, 1, 0, 0, 0, 0, 0⟩

def bQ : Alg := ⟨0, 0, 0, 0, 1, 0, 0, 0, 0⟩

def bR : Alg := ⟨0, 0, 0, 0, 0, 1, 0, 0, 0⟩

def bS : Alg := ⟨0, 0, 0, 0, 0, 0, 1, 0, 0⟩

def bT : Alg := ⟨0, 0, 0, 0, 0, 0, 0, 1, 0⟩

def bW : Alg := ⟨0, 0, 0, 0, 0, 0, 0, 0, 1⟩

/-! ### The algebra structure over the rationals -/

def scHom : ℚ →+* Alg where
  toFun c := ⟨c, c, c, 0, 0, 0, 0, 0, 0⟩
  map_one' := rfl
  map_mul' a b := by apply ext9 <;> simp only [amul] <;> ring
  map_zero' := rfl
  map_add' a b := by apply ext9 <;> simp only [aadd] <;> ring

theorem scHom_apply (c : ℚ) : scHom c = ⟨c, c, c, 0, 0, 0, 0, 0, 0⟩ := rfl

instance : Algebra ℚ Alg := scHom.toAlgebra' (fun c x => by
  apply ext9 <;> simp only [scHom_apply, amul] <;> ring)

theorem smul_def9 (c : ℚ) (x : Alg) : c • x = ⟨c * x.e0, c * x.e1, c * x.e2, c * x.p,
    c * x.q, c * x.r, c * x.s, c * x.t, c * x.w⟩ := by
  have h : c • x = scHom c * x := Algebra.smul_def c x
  rw [h]
  apply ext9 <;> simp only [scHom_apply, amul] <;> ring

instance : Module.Finite ℚ Alg := by
  let f : (Fin 9 → ℚ) →ₗ[ℚ] Alg :=
    { toFun := fun v => ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8⟩
      map_add' := fun a b => rfl
      map_smul' := fun c v => by
        rw [smul_def9]
        rfl }
  refine Module.Finite.of_surjective f (fun x => ?_)
  refine ⟨![x.e0, x.e1, x.e2, x.p, x.q, x.r, x.s, x.t, x.w], ?_⟩
  cases x
  rfl

/-! ### The Jacobson radical -/

def Jx : Ideal Alg where
  carrier := {x | x.e0 = 0 ∧ x.e1 = 0 ∧ x.e2 = 0}
  add_mem' := by
    rintro a b ⟨a0, a1, a2⟩ ⟨b0, b1, b2⟩
    show (a + b).e0 = 0 ∧ (a + b).e1 = 0 ∧ (a + b).e2 = 0
    refine ⟨?_, ?_, ?_⟩ <;> simp only [aadd, a0, a1, a2, b0, b1, b2] <;> ring
  zero_mem' := ⟨rfl, rfl, rfl⟩
  smul_mem' := by
    rintro c x ⟨x0, x1, x2⟩
    show (c * x).e0 = 0 ∧ (c * x).e1 = 0 ∧ (c * x).e2 = 0
    refine ⟨?_, ?_, ?_⟩ <;> simp only [amul, x0, x1, x2] <;> ring

theorem mem_Jx {x : Alg} : x ∈ Jx ↔ x.e0 = 0 ∧ x.e1 = 0 ∧ x.e2 = 0 := Iff.rfl

def pr0 : Alg →+* ℚ where
  toFun := Alg.e0
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def pr1 : Alg →+* ℚ where
  toFun := Alg.e1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def pr2 : Alg →+* ℚ where
  toFun := Alg.e2
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem jac_eq : Ring.jacobson Alg = Jx := by
  apply le_antisymm
  · intro x hx
    have m0 : (RingHom.ker pr0).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective pr0 (fun c => ⟨⟨c, 0, 0, 0, 0, 0, 0, 0, 0⟩, rfl⟩)
    have m1 : (RingHom.ker pr1).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective pr1 (fun c => ⟨⟨0, c, 0, 0, 0, 0, 0, 0, 0⟩, rfl⟩)
    have m2 : (RingHom.ker pr2).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective pr2 (fun c => ⟨⟨0, 0, c, 0, 0, 0, 0, 0, 0⟩, rfl⟩)
    have a0 : x ∈ RingHom.ker pr0 := Ring.jacobson_le_of_isMaximal _ hx
    have a1 : x ∈ RingHom.ker pr1 := Ring.jacobson_le_of_isMaximal _ hx
    have a2 : x ∈ RingHom.ker pr2 := Ring.jacobson_le_of_isMaximal _ hx
    exact mem_Jx.mpr ⟨RingHom.mem_ker.mp a0, RingHom.mem_ker.mp a1, RingHom.mem_ker.mp a2⟩
  · intro x hx
    rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
    intro m hm
    have hm2 : Ideal.IsMaximal m := hm
    by_contra hxm
    obtain ⟨y, i, hi, hyi⟩ := hm2.exists_inv hxm
    have hn : y * x ∈ Jx := Jx.mul_mem_left y hx
    obtain ⟨n, hnd⟩ : ∃ n, n = y * x := ⟨_, rfl⟩
    rw [← hnd] at hn hyi
    obtain ⟨n0, n1, n2⟩ := mem_Jx.mp hn
    have hi2 : i = 1 - n := by
      rw [← hyi]
      abel
    have key : (1 + n + n * n) * (1 - n) = 1 := by
      apply ext9 <;> simp only [amul, aadd, aneg, aone, sub_eq_add_neg, n0, n1, n2] <;> ring
    have h1m : (1 : Alg) ∈ m := by
      rw [← key, ← hi2]
      exact Ideal.mul_mem_left m _ hi
    exact hm2.ne_top ((Ideal.eq_top_iff_one m).mpr h1m)

/-! ### The radical is reflexive -/

def gP : Jx := ⟨bP, mem_Jx.mpr ⟨rfl, rfl, rfl⟩⟩

def gQ : Jx := ⟨bQ, mem_Jx.mpr ⟨rfl, rfl, rfl⟩⟩

def gR : Jx := ⟨bR, mem_Jx.mpr ⟨rfl, rfl, rfl⟩⟩

def gS : Jx := ⟨bS, mem_Jx.mpr ⟨rfl, rfl, rfl⟩⟩

def gT : Jx := ⟨bT, mem_Jx.mpr ⟨rfl, rfl, rfl⟩⟩

def gW : Jx := ⟨bW, mem_Jx.mpr ⟨rfl, rfl, rfl⟩⟩

def phiP : Jx →ₗ[Alg] Alg where
  toFun x := ⟨0, 0, x.1.p, 0, 0, 0, 0, 0, 0⟩
  map_add' x y := by
    apply ext9 <;> simp only [Submodule.coe_add, aadd] <;> ring
  map_smul' c x := by
    obtain ⟨x0, x1, x2⟩ := mem_Jx.mp x.2
    apply ext9 <;>
      simp only [Submodule.coe_smul, smul_eq_mul, RingHom.id_apply, amul, x0, x1, x2] <;> ring

def phiQ : Jx →ₗ[Alg] Alg where
  toFun x := ⟨0, 0, x.1.q, 0, 0, 0, 0, 0, 0⟩
  map_add' x y := by
    apply ext9 <;> simp only [Submodule.coe_add, aadd] <;> ring
  map_smul' c x := by
    obtain ⟨x0, x1, x2⟩ := mem_Jx.mp x.2
    apply ext9 <;>
      simp only [Submodule.coe_smul, smul_eq_mul, RingHom.id_apply, amul, x0, x1, x2] <;> ring

def phiR : Jx →ₗ[Alg] Alg where
  toFun x := ⟨0, 0, x.1.r, 0, 0, 0, 0, 0, 0⟩
  map_add' x y := by
    apply ext9 <;> simp only [Submodule.coe_add, aadd] <;> ring
  map_smul' c x := by
    obtain ⟨x0, x1, x2⟩ := mem_Jx.mp x.2
    apply ext9 <;>
      simp only [Submodule.coe_smul, smul_eq_mul, RingHom.id_apply, amul, x0, x1, x2] <;> ring

def iotaN : Jx →ₗ[Alg] Alg where
  toFun x := ⟨0, 0, 0, 0, 0, 0, x.1.s, x.1.t, x.1.w⟩
  map_add' x y := by
    apply ext9 <;> simp only [Submodule.coe_add, aadd] <;> ring
  map_smul' c x := by
    obtain ⟨x0, x1, x2⟩ := mem_Jx.mp x.2
    apply ext9 <;>
      simp only [Submodule.coe_smul, smul_eq_mul, RingHom.id_apply, amul, x0, x1, x2] <;> ring

theorem phiP_apply (x : Jx) : phiP x = ⟨0, 0, x.1.p, 0, 0, 0, 0, 0, 0⟩ := rfl

theorem phiQ_apply (x : Jx) : phiQ x = ⟨0, 0, x.1.q, 0, 0, 0, 0, 0, 0⟩ := rfl

theorem phiR_apply (x : Jx) : phiR x = ⟨0, 0, x.1.r, 0, 0, 0, 0, 0, 0⟩ := rfl

theorem iotaN_apply (x : Jx) : iotaN x = ⟨0, 0, 0, 0, 0, 0, x.1.s, x.1.t, x.1.w⟩ := rfl

theorem smul_fun (a : Alg) (φ : Jx →ₗ[Alg] Alg) (x : Jx) :
    (MulOpposite.op a • φ) x = φ x * a := rfl

theorem F_smul (F : (Jx →ₗ[Alg] Alg) →ₗ[Algᵐᵒᵖ] Algᵐᵒᵖ) (a : Alg) (φ : Jx →ₗ[Alg] Alg) :
    (F (MulOpposite.op a • φ)).unop = (F φ).unop * a := by
  rw [map_smul, smul_eq_mul, MulOpposite.unop_mul, MulOpposite.unop_op]

theorem prods : bE2 * bP = bP ∧ bE2 * bQ = bQ ∧ bE2 * bR = bR ∧ bE1 * bS = bS ∧ bS * bS = 0 ∧
    bE0 * bT = bT ∧ bP * bT = 0 ∧ bR * bS = bW ∧ bQ * bT = bW := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply ext9 <;>
    simp [amul, azero, bE0, bE1, bE2, bP, bQ, bR, bS, bT, bW]

theorem e2_left (u : Alg) (h : bE2 * u = u) : u.e0 = 0 ∧ u.e1 = 0 ∧ u.s = 0 ∧ u.t = 0 := by
  have c := coords h
  simp only [amul, bE2] at c
  obtain ⟨c0, c1, -, -, -, -, c6, c7, -⟩ := c
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem shape_r2 (a : Alg) (h : a = a * bE2) : a = ⟨0, 0, a.e2, 0, 0, 0, 0, 0, 0⟩ := by
  have c := coords h
  simp only [amul, bE2] at c
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := c
  apply ext9 <;> dsimp only <;> linarith

theorem shape_z (z : Alg) (h1 : z = z * bE1) (h2 : 0 = z * bS) :
    z = ⟨0, 0, 0, 0, 0, 0, z.s, z.t, z.w⟩ := by
  have c := coords h1
  have d := coords h2
  simp only [amul, azero, bE1, bS] at c d
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := c
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8⟩ := d
  apply ext9 <;> dsimp only <;> linarith

theorem facts_calc (vS vT vW : Alg) (h4 : bE1 * vS = vS) (h5 : bS * vS = 0)
    (h6 : bE0 * vT = vT) (h7 : bP * vT = 0) (h8 : bR * vS = vW) (h9 : bQ * vT = vW) :
    vS = ⟨0, 0, 0, 0, 0, 0, vS.s, 0, 0⟩ ∧ vT = ⟨0, 0, 0, 0, 0, 0, 0, vS.s, 0⟩ ∧
    vW = ⟨0, 0, 0, 0, 0, 0, 0, 0, vS.s⟩ := by
  have c4 := coords h4
  have c5 := coords h5
  have c6 := coords h6
  have c7 := coords h7
  have c8 := coords h8
  have c9 := coords h9
  simp only [amul, azero, bE0, bE1, bP, bQ, bR, bS] at c4 c5 c6 c7 c8 c9
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ := c4
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩ := c5
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8⟩ := c6
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8⟩ := c7
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ := c8
  obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7, k8⟩ := c9
  refine ⟨?_, ?_, ?_⟩ <;> apply ext9 <;> dsimp only <;> linarith

theorem facts (h : Jx →ₗ[Alg] Alg) :
    bE2 * h gP = h gP ∧ bE2 * h gQ = h gQ ∧ bE2 * h gR = h gR ∧
    h gS = ⟨0, 0, 0, 0, 0, 0, (h gS).s, 0, 0⟩ ∧ h gT = ⟨0, 0, 0, 0, 0, 0, 0, (h gS).s, 0⟩ ∧
    h gW = ⟨0, 0, 0, 0, 0, 0, 0, 0, (h gS).s⟩ := by
  have hv : ∀ (c : Alg) (g g2 : Jx), c • g = g2 → c * h g = h g2 := by
    intro c g g2 e
    rw [← e, map_smul, smul_eq_mul]
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := prods
  have a1 := hv bE2 gP gP (Subtype.ext q1)
  have a2 := hv bE2 gQ gQ (Subtype.ext q2)
  have a3 := hv bE2 gR gR (Subtype.ext q3)
  have a4 := hv bE1 gS gS (Subtype.ext q4)
  have a5 := hv bS gS 0 (Subtype.ext q5)
  have a6 := hv bE0 gT gT (Subtype.ext q6)
  have a7 := hv bP gT 0 (Subtype.ext q7)
  have a8 := hv bR gS gW (Subtype.ext q8)
  have a9 := hv bQ gT gW (Subtype.ext q9)
  rw [map_zero] at a5 a7
  exact ⟨a1, a2, a3, facts_calc (h gS) (h gT) (h gW) a4 a5 a6 a7 a8 a9⟩

theorem h_formula (h : Jx →ₗ[Alg] Alg) (x : Jx) :
    h x = sc x.1.p * h gP + sc x.1.q * h gQ + sc x.1.r * h gR + sc x.1.s * h gS
      + sc x.1.t * h gT + sc x.1.w * h gW := by
  have hx : x = sc x.1.p • gP + sc x.1.q • gQ + sc x.1.r • gR + sc x.1.s • gS
      + sc x.1.t • gT + sc x.1.w • gW := by
    obtain ⟨x0, x1, x2⟩ := mem_Jx.mp x.2
    apply Subtype.ext
    show x.1 = sc x.1.p * bP + sc x.1.q * bQ + sc x.1.r * bR + sc x.1.s * bS
      + sc x.1.t * bT + sc x.1.w * bW
    apply ext9 <;> simp only [amul, aadd, sc, bP, bQ, bR, bS, bT, bW, x0, x1, x2] <;> ring
  conv_lhs => rw [hx]
  simp only [map_add, map_smul, smul_eq_mul]

theorem calc9 (xp xq xr xs xt xw b : ℚ) (uP uQ uR vS vT vW : Alg)
    (hP : bE2 * uP = uP) (hQ : bE2 * uQ = uQ) (hR : bE2 * uR = uR)
    (hS : vS = ⟨0, 0, 0, 0, 0, 0, b, 0, 0⟩) (hT : vT = ⟨0, 0, 0, 0, 0, 0, 0, b, 0⟩)
    (hW : vW = ⟨0, 0, 0, 0, 0, 0, 0, 0, b⟩) :
    sc xp * uP + sc xq * uQ + sc xr * uR + sc xs * vS + sc xt * vT + sc xw * vW
    = (⟨0, 0, xp, 0, 0, 0, 0, 0, 0⟩ : Alg) * uP + (⟨0, 0, xq, 0, 0, 0, 0, 0, 0⟩ : Alg) * uQ
      + (⟨0, 0, xr, 0, 0, 0, 0, 0, 0⟩ : Alg) * uR
      + (⟨0, 0, 0, 0, 0, 0, xs, xt, xw⟩ : Alg) * sc b := by
  subst hS hT hW
  obtain ⟨p0, p1, p6, p7⟩ := e2_left uP hP
  obtain ⟨q0, q1, q6, q7⟩ := e2_left uQ hQ
  obtain ⟨r0, r1, r6, r7⟩ := e2_left uR hR
  apply ext9 <;>
    simp only [amul, aadd, sc, p0, p1, p6, p7, q0, q1, q6, q7, r0, r1, r6, r7] <;> ring

theorem surj_Jx (F : (Jx →ₗ[Alg] Alg) →ₗ[Algᵐᵒᵖ] Algᵐᵒᵖ) :
    ∃ m : Jx, ∀ h : Jx →ₗ[Alg] Alg, MulOpposite.op (h m) = F h := by
  have fixP : MulOpposite.op bE2 • phiP = phiP := by
    apply LinearMap.ext
    intro x
    rw [smul_fun, phiP_apply]
    apply ext9 <;> simp only [amul, bE2] <;> ring
  have fixQ : MulOpposite.op bE2 • phiQ = phiQ := by
    apply LinearMap.ext
    intro x
    rw [smul_fun, phiQ_apply]
    apply ext9 <;> simp only [amul, bE2] <;> ring
  have fixR : MulOpposite.op bE2 • phiR = phiR := by
    apply LinearMap.ext
    intro x
    rw [smul_fun, phiR_apply]
    apply ext9 <;> simp only [amul, bE2] <;> ring
  have fixN : MulOpposite.op bE1 • iotaN = iotaN := by
    apply LinearMap.ext
    intro x
    rw [smul_fun, iotaN_apply]
    apply ext9 <;> simp only [amul, bE1] <;> ring
  have killN : MulOpposite.op bS • iotaN = 0 := by
    apply LinearMap.ext
    intro x
    rw [smul_fun, iotaN_apply, LinearMap.zero_apply]
    apply ext9 <;> simp only [amul, bS, azero] <;> ring
  have hP := F_smul F bE2 phiP
  have hQ := F_smul F bE2 phiQ
  have hR := F_smul F bE2 phiR
  have hN1 := F_smul F bE1 iotaN
  have hN2 := F_smul F bS iotaN
  rw [fixP] at hP
  rw [fixQ] at hQ
  rw [fixR] at hR
  rw [fixN] at hN1
  rw [killN, map_zero, MulOpposite.unop_zero] at hN2
  obtain ⟨aP, haP⟩ : ∃ a, a = (F phiP).unop := ⟨_, rfl⟩
  obtain ⟨aQ, haQ⟩ : ∃ a, a = (F phiQ).unop := ⟨_, rfl⟩
  obtain ⟨aR, haR⟩ : ∃ a, a = (F phiR).unop := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ a, a = (F iotaN).unop := ⟨_, rfl⟩
  rw [← haP] at hP
  rw [← haQ] at hQ
  rw [← haR] at hR
  rw [← hz] at hN1 hN2
  have sP := shape_r2 aP hP
  have sQ := shape_r2 aQ hQ
  have sR := shape_r2 aR hR
  have sZ := shape_z z hN1 hN2
  refine ⟨⟨⟨0, 0, 0, aP.e2, aQ.e2, aR.e2, z.s, z.t, z.w⟩, mem_Jx.mpr ⟨rfl, rfl, rfl⟩⟩,
    fun h => ?_⟩
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := facts h
  have D : ∀ x : Jx, h x = (⟨0, 0, x.1.p, 0, 0, 0, 0, 0, 0⟩ : Alg) * h gP
      + (⟨0, 0, x.1.q, 0, 0, 0, 0, 0, 0⟩ : Alg) * h gQ
      + (⟨0, 0, x.1.r, 0, 0, 0, 0, 0, 0⟩ : Alg) * h gR
      + (⟨0, 0, 0, 0, 0, 0, x.1.s, x.1.t, x.1.w⟩ : Alg) * sc (h gS).s := by
    intro x
    rw [h_formula h x]
    exact calc9 _ _ _ _ _ _ (h gS).s _ _ _ _ _ _ f1 f2 f3 f4 f5 f6
  have dec : h = MulOpposite.op (h gP) • phiP + MulOpposite.op (h gQ) • phiQ
      + MulOpposite.op (h gR) • phiR + MulOpposite.op (sc (h gS).s) • iotaN := by
    apply LinearMap.ext
    intro x
    rw [D x]
    rfl
  have hF : (F h).unop = aP * h gP + aQ * h gQ + aR * h gR + z * sc (h gS).s := by
    conv_lhs => rw [dec]
    rw [map_add, map_add, map_add, MulOpposite.unop_add, MulOpposite.unop_add,
      MulOpposite.unop_add, F_smul, F_smul, F_smul, F_smul, ← haP, ← haQ, ← haR, ← hz]
  apply MulOpposite.unop_injective
  rw [MulOpposite.unop_op, hF]
  refine (D _).trans ?_
  conv_rhs => rw [sP, sQ, sR, sZ]

theorem refl_Jx : IsReflexive Alg Jx := by
  constructor
  · intro m m2 hmm
    have h1 := LinearMap.congr_fun hmm (Submodule.subtype Jx)
    exact Subtype.ext (MulOpposite.op_injective h1)
  · intro F
    obtain ⟨m, hm⟩ := surj_Jx F
    exact ⟨m, LinearMap.ext hm⟩

theorem refl_jac : IsReflexive Alg (Ring.jacobson Alg) := by
  rw [jac_eq]
  exact refl_Jx

/-! ### A module of projective dimension exactly two -/

def IT : Submodule Alg Alg := LinearMap.range (LinearMap.toSpanSingleton Alg Alg bT)

theorem mem_IT {y : Alg} : y ∈ IT ↔ ∃ x : Alg, x * bT = y := Iff.rfl

abbrev KQ : Submodule Alg Alg := LinearMap.ker IT.mkQ

theorem mem_KQ {y : Alg} : y ∈ KQ ↔ ∃ x : Alg, x * bT = y := by
  rw [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact mem_IT

def f1 : Alg →ₗ[Alg] KQ where
  toFun x := ⟨x * bT, mem_KQ.mpr ⟨x, rfl⟩⟩
  map_add' x y := Subtype.ext (add_mul x y bT)
  map_smul' c x := Subtype.ext (mul_assoc c x bT)

theorem f1_surj : Function.Surjective f1 := by
  rintro ⟨y, hy⟩
  obtain ⟨x, hx⟩ := mem_KQ.mp hy
  exact ⟨x, Subtype.ext hx⟩

theorem ker_f1 {k : Alg} (hk : k ∈ LinearMap.ker f1) : k.e0 = 0 ∧ k.q = 0 := by
  have h : k * bT = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hk)
  have c := coords h
  simp only [amul, bT, azero] at c
  obtain ⟨-, -, -, -, -, -, -, c7, c8⟩ := c
  constructor <;> linarith

def iK : LinearMap.ker f1 →ₗ[Alg] Alg × Alg where
  toFun k := (k.1, ⟨0, 0, k.1.p, 0, 0, 0, 0, 0, 0⟩)
  map_add' a b := by
    refine Prod.ext rfl ?_
    apply ext9 <;> simp only [Prod.snd_add, Submodule.coe_add, aadd] <;> ring
  map_smul' c k := by
    obtain ⟨k0, -⟩ := ker_f1 k.2
    refine Prod.ext rfl ?_
    apply ext9 <;>
      simp only [Prod.smul_snd, Submodule.coe_smul, smul_eq_mul, RingHom.id_apply, amul, k0] <;>
      ring

def sK : Alg × Alg →ₗ[Alg] LinearMap.ker f1 where
  toFun z := ⟨z.1 * (bE1 + bE2) + z.2 * bP, by
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    show (z.1 * (bE1 + bE2) + z.2 * bP) * bT = 0
    apply ext9 <;> simp only [amul, aadd, azero, bE1, bE2, bP, bT] <;> ring⟩
  map_add' a b := by
    apply Subtype.ext
    show (a + b).1 * (bE1 + bE2) + (a + b).2 * bP
      = (a.1 * (bE1 + bE2) + a.2 * bP) + (b.1 * (bE1 + bE2) + b.2 * bP)
    apply ext9 <;> simp only [Prod.fst_add, Prod.snd_add, amul, aadd] <;> ring
  map_smul' c z := by
    apply Subtype.ext
    show (c • z).1 * (bE1 + bE2) + (c • z).2 * bP = c * (z.1 * (bE1 + bE2) + z.2 * bP)
    apply ext9 <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, amul, aadd] <;> ring

theorem K_proj : Module.Projective Alg (LinearMap.ker f1) := by
  apply Module.Projective.of_split iK sK
  apply LinearMap.ext
  intro k
  obtain ⟨k0, k4⟩ := ker_f1 k.2
  apply Subtype.ext
  show k.1 * (bE1 + bE2) + (⟨0, 0, k.1.p, 0, 0, 0, 0, 0, 0⟩ : Alg) * bP = k.1
  apply ext9 <;> simp only [amul, aadd, bE1, bE2, bP, k0, k4] <;> ring

theorem KQ_not_proj : ¬ Module.Projective Alg KQ := by
  intro hproj
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property f1 (LinearMap.id : KQ →ₗ[Alg] KQ) f1_surj
  have hT : bT ∈ KQ := mem_KQ.mpr ⟨1, one_mul bT⟩
  have h1 : σ ⟨bT, hT⟩ * bT = bT := congrArg Subtype.val (LinearMap.congr_fun hσ ⟨bT, hT⟩)
  have h0 : bP • (⟨bT, hT⟩ : KQ) = 0 := Subtype.ext prods.2.2.2.2.2.2.1
  have h2 : bP * σ ⟨bT, hT⟩ = 0 := by
    rw [← smul_eq_mul, ← map_smul, h0, map_zero]
  have c1 := coords h1
  have c2 := coords h2
  simp only [amul, bT, bP, azero] at c1 c2
  obtain ⟨-, -, -, -, -, -, -, c17, -⟩ := c1
  obtain ⟨-, -, -, c23, -, -, -, -, -⟩ := c2
  linarith

theorem not_findim : ¬ FinDimLE Alg 1 := by
  intro hfd
  have projA : Projective (ModuleCat.of Alg Alg) :=
    (IsProjective.iff_projective (R := Alg) Alg).mp inferInstance
  have hS2 := LinearMap.shortExact_shortComplexKer (f := IT.mkQ) IT.mkQ_surjective
  have hS1 := LinearMap.shortExact_shortComplexKer (f := f1) f1_surj
  have hK : HasProjectiveDimensionLT (ModuleCat.of Alg (LinearMap.ker f1)) 1 := by
    have hp : Projective (ModuleCat.of Alg (LinearMap.ker f1)) :=
      (IsProjective.iff_projective (R := Alg) (LinearMap.ker f1)).mp K_proj
    infer_instance
  have h1 : HasProjectiveDimensionLT (ModuleCat.of Alg KQ) 2 :=
    (hS1.hasProjectiveDimensionLT_X₃_iff 0 projA).mpr hK
  have h2 : HasProjectiveDimensionLT (ModuleCat.of Alg (Alg ⧸ IT)) 3 :=
    (hS2.hasProjectiveDimensionLT_X₃_iff 1 projA).mpr h1
  have h3 : HasProjectiveDimensionLT (ModuleCat.of Alg (Alg ⧸ IT)) 2 := hfd (Alg ⧸ IT) ⟨2, h2⟩
  have h4 : HasProjectiveDimensionLT (ModuleCat.of Alg KQ) 1 :=
    (hS2.hasProjectiveDimensionLT_X₃_iff 0 projA).mp h3
  have h5 : Projective (ModuleCat.of Alg KQ) := projective_iff_hasProjectiveDimensionLT_one.mpr h4
  exact KQ_not_proj ((IsProjective.iff_projective (R := Alg) KQ).mpr h5)

end OMA.P347062

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_347062.main) := by
  intro hmain
  exact OMA.P347062.not_findim (hmain ℚ OMA.P347062.Alg OMA.P347062.refl_jac)
