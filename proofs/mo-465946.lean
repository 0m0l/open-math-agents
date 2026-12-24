import OMAStatements.S_mo_465946

open scoped TensorProduct
open OMA.S_mo_465946

namespace OMA_mo_465946_Proof

noncomputable section

private lemma cdgaHom_ext {R S : ConnectiveCDGA ℂ} {f g : CDGAHom R S}
    (h : ∀ x, f.toAlgHom x = g.toAlgHom x) : f = g := by
  cases f
  cases g
  congr 1
  ext x
  exact h x

private lemma degZero_comm {B : ConnectiveCDGA ℂ} (u : B.degZeroSubalgebra) (x : B.carrier) :
    u.1 * x = x * u.1 := Algebra.commutes u x

/-! ## Section 1: The affine elliptic curve ring `ℂ[x, y] / (y² - x³ - x)` -/

/-- Elements of `ℂ[x, y] / (y² - x³ - x)` represented uniquely as `p(x) + y * q(x)`. -/
structure EllRing where
  p : Polynomial ℂ
  q : Polynomial ℂ

namespace EllRing

private lemma ext {a b : EllRing} (hp : a.p = b.p) (hq : a.q = b.q) : a = b := by
  cases a; cases b; congr

private def cub : Polynomial ℂ := Polynomial.X ^ 3 + Polynomial.X

private lemma cub_ne_zero : cub ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : Polynomial ℂ => f.coeff 3) h
  simp [cub, Polynomial.coeff_X] at h1

private lemma cub_natDegree : cub.natDegree = 3 := by
  have hlt : (Polynomial.X : Polynomial ℂ).natDegree < (Polynomial.X ^ 3 : Polynomial ℂ).natDegree := by
    simp
  rw [cub, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt]
  simp

instance : Zero EllRing := ⟨⟨0, 0⟩⟩
instance : One EllRing := ⟨⟨1, 0⟩⟩
instance : Add EllRing := ⟨fun a b => ⟨a.p + b.p, a.q + b.q⟩⟩
instance : Neg EllRing := ⟨fun a => ⟨-a.p, -a.q⟩⟩
instance : Sub EllRing := ⟨fun a b => ⟨a.p - b.p, a.q - b.q⟩⟩
instance : Mul EllRing := ⟨fun a b => ⟨a.p * b.p + cub * a.q * b.q, a.p * b.q + a.q * b.p⟩⟩

private lemma zero_p : (0 : EllRing).p = 0 := rfl
private lemma zero_q : (0 : EllRing).q = 0 := rfl
private lemma one_p : (1 : EllRing).p = 1 := rfl
private lemma one_q : (1 : EllRing).q = 0 := rfl
private lemma add_p (a b : EllRing) : (a + b).p = a.p + b.p := rfl
private lemma add_q (a b : EllRing) : (a + b).q = a.q + b.q := rfl
private lemma mul_p (a b : EllRing) : (a * b).p = a.p * b.p + cub * a.q * b.q := rfl
private lemma mul_q (a b : EllRing) : (a * b).q = a.p * b.q + a.q * b.p := rfl

instance : CommRing EllRing where
  add := (· + ·)
  zero := 0
  neg := Neg.neg
  sub := (· - ·)
  mul := (· * ·)
  one := 1
  add_assoc a b c := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := ext (zero_add _) (zero_add _)
  add_zero a := ext (add_zero _) (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg a b := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  mul_assoc a b c := ext (by simp only [mul_p, mul_q]; ring) (by simp only [mul_p, mul_q]; ring)
  one_mul a := ext (by simp only [mul_p, one_p, one_q]; ring) (by simp only [mul_q, one_p, one_q]; ring)
  mul_one a := ext (by simp only [mul_p, one_p, one_q]; ring) (by simp only [mul_q, one_p, one_q]; ring)
  left_distrib a b c := ext (by simp only [mul_p, add_p, add_q]; ring) (by simp only [mul_q, add_p, add_q]; ring)
  right_distrib a b c := ext (by simp only [mul_p, add_p, add_q]; ring) (by simp only [mul_q, add_p, add_q]; ring)
  zero_mul a := ext (by simp only [mul_p, zero_p, zero_q]; ring) (by simp only [mul_q, zero_p, zero_q]; ring)
  mul_zero a := ext (by simp only [mul_p, zero_p, zero_q]; ring) (by simp only [mul_q, zero_p, zero_q]; ring)
  mul_comm a b := ext (by simp only [mul_p]; ring) (by simp only [mul_q]; ring)

instance : Algebra ℂ EllRing where
  algebraMap :=
    { toFun := fun c => ⟨Polynomial.C c, 0⟩
      map_one' := ext (map_one Polynomial.C) rfl
      map_mul' := fun c₁ c₂ => ext (by simp [mul_p]) (by simp [mul_q])
      map_zero' := ext (map_zero Polynomial.C) rfl
      map_add' := fun c₁ c₂ => ext (by simp [add_p]) (by simp [add_q]) }
  smul c a := ⟨Polynomial.C c * a.p, Polynomial.C c * a.q⟩
  commutes' _ _ := mul_comm _ _
  smul_def' c a := ext
    (by change Polynomial.C c * a.p = Polynomial.C c * a.p + cub * 0 * a.q; ring)
    (by change Polynomial.C c * a.q = Polynomial.C c * a.q + 0 * a.p; ring)

private def xElem : EllRing := ⟨Polynomial.X, 0⟩
private def yElem : EllRing := ⟨0, 1⟩
private def x2p1Elem : EllRing := xElem ^ 2 + 1

private lemma x2p1_sub_x_sq : x2p1Elem - xElem * xElem = 1 := by
  simp only [x2p1Elem, sq]
  ring

private lemma x2p1_eq : x2p1Elem = ⟨Polynomial.X ^ 2 + 1, 0⟩ := by
  rw [x2p1Elem, sq]
  apply ext
  · simp [xElem, mul_p, add_p, one_p, sq]
  · simp [xElem, mul_q, add_q, one_q]

private lemma yElem_ne_zero : yElem ≠ 0 := by
  intro h
  have h1 := congrArg EllRing.q h
  exact one_ne_zero h1

private lemma xElem_ne_zero : xElem ≠ 0 := by
  intro h
  have h1 := congrArg EllRing.p h
  exact Polynomial.X_ne_zero h1

/-- Quadratic norm `N(p + y q) = p² - (x³ + x) q² ∈ ℂ[x]`. -/
private def ellNorm (a : EllRing) : Polynomial ℂ :=
  a.p ^ 2 - cub * a.q ^ 2

private lemma ellNorm_mul (a b : EllRing) : ellNorm (a * b) = ellNorm a * ellNorm b := by
  simp only [ellNorm, mul_p, mul_q]
  ring

private lemma ellNorm_xElem : ellNorm xElem = Polynomial.X ^ 2 := by
  simp [ellNorm, xElem]

private lemma ellNorm_yElem : ellNorm yElem = -cub := by
  simp [ellNorm, yElem]

private lemma ellNorm_eq_zero_iff (a : EllRing) : ellNorm a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have heq : a.p ^ 2 = cub * a.q ^ 2 := sub_eq_zero.mp h
    have hq : a.q = 0 := by
      by_contra hq0
      have hq2 : a.q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
      have hrhs_ne : cub * a.q ^ 2 ≠ 0 := mul_ne_zero cub_ne_zero hq2
      have hp0 : a.p ≠ 0 := by
        intro hp
        rw [hp, zero_pow (by decide : 2 ≠ 0)] at heq
        exact hrhs_ne heq.symm
      have hdegL : (a.p ^ 2).natDegree = 2 * a.p.natDegree := Polynomial.natDegree_pow a.p 2
      have hdegR : (cub * a.q ^ 2).natDegree = 3 + 2 * a.q.natDegree := by
        rw [Polynomial.natDegree_mul cub_ne_zero hq2, cub_natDegree, Polynomial.natDegree_pow]
      have hdeg := congrArg Polynomial.natDegree heq
      rw [hdegL, hdegR] at hdeg
      omega
    have hp : a.p = 0 := by
      rw [hq, zero_pow (by decide : 2 ≠ 0), mul_zero] at heq
      exact eq_zero_of_pow_eq_zero heq
    exact ext hp hq
  · rintro rfl
    simp [ellNorm, zero_p, zero_q]

instance : Nontrivial EllRing :=
  ⟨⟨0, 1, fun h => zero_ne_one (congrArg EllRing.p h)⟩⟩

instance : NoZeroDivisors EllRing where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    have h := congrArg ellNorm hab
    rw [ellNorm_mul, (ellNorm_eq_zero_iff 0).mpr rfl] at h
    rcases mul_eq_zero.mp h with ha | hb
    · exact Or.inl ((ellNorm_eq_zero_iff a).mp ha)
    · exact Or.inr ((ellNorm_eq_zero_iff b).mp hb)

instance : IsDomain EllRing := NoZeroDivisors.to_isDomain EllRing

/-- Evaluation at the origin `(0, 0)` on `y² = x³ + x`. -/
private def evalZero : EllRing →+* ℂ where
  toFun a := a.p.eval 0
  map_one' := by simp [one_p]
  map_mul' a b := by
    simp only [mul_p, Polynomial.eval_add, Polynomial.eval_mul, cub, Polynomial.eval_pow,
      Polynomial.eval_X]
    ring
  map_zero' := by simp [zero_p]
  map_add' a b := by simp [add_p]

/-- The maximal ideal `(x, y)` of `ℂ[x, y] / (y² - x³ - x)`, which is locally principal but not
principal. -/
private def ellIdeal : Ideal EllRing := RingHom.ker evalZero

private lemma mem_ellIdeal_iff (a : EllRing) : a ∈ ellIdeal ↔ a.p.eval 0 = 0 := Iff.rfl

private lemma xElem_mem_ellIdeal : xElem ∈ ellIdeal := by
  simp [mem_ellIdeal_iff, xElem]

private lemma yElem_mem_ellIdeal : yElem ∈ ellIdeal := by
  simp [mem_ellIdeal_iff, yElem]

/-- `ellIdeal` is not principal. -/
private lemma ellIdeal_not_principal :
    ¬ ∃ f : ellIdeal, ∀ m : ellIdeal, ∃ a : EllRing, a * f.1 = m.1 := by
  rintro ⟨⟨f, hf⟩, hgen⟩
  obtain ⟨a, ha⟩ := hgen ⟨xElem, xElem_mem_ellIdeal⟩
  obtain ⟨b, hb⟩ := hgen ⟨yElem, yElem_mem_ellIdeal⟩
  change a * f = xElem at ha
  change b * f = yElem at hb
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at ha
    exact xElem_ne_zero ha.symm
  have hNf_ne : ellNorm f ≠ 0 := fun h => hf_ne ((ellNorm_eq_zero_iff f).mp h)
  have hdvd_x2 : ellNorm f ∣ Polynomial.X ^ 2 := by
    refine ⟨ellNorm a, ?_⟩
    rw [← ellNorm_xElem, ← ha, ellNorm_mul, mul_comm]
  have hdvd_cub : ellNorm f ∣ -cub := by
    refine ⟨ellNorm b, ?_⟩
    rw [← ellNorm_yElem, ← hb, ellNorm_mul, mul_comm]
  have hdvd_cub_pos : ellNorm f ∣ cub := dvd_neg.mp hdvd_cub
  have hdvd_X : ellNorm f ∣ Polynomial.X := by
    have hX : Polynomial.X = cub - Polynomial.X * Polynomial.X ^ 2 := by
      simp only [cub]
      ring
    rw [hX]
    exact dvd_sub hdvd_cub_pos (dvd_mul_of_dvd_right hdvd_x2 Polynomial.X)
  have hX_dvd : Polynomial.X ∣ ellNorm f := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
    have hfp : f.p.eval 0 = 0 := hf
    simp [ellNorm, cub, hfp]
  have hdeg_le : (ellNorm f).natDegree ≤ 1 := by
    have h := Polynomial.natDegree_le_of_dvd hdvd_X Polynomial.X_ne_zero
    simpa using h
  have hdeg_ge : 1 ≤ (ellNorm f).natDegree := by
    have h := Polynomial.natDegree_le_of_dvd hX_dvd hNf_ne
    simpa using h
  have hdeg1 : (ellNorm f).natDegree = 1 := le_antisymm hdeg_le hdeg_ge
  by_cases hq : f.q = 0
  · have hN : ellNorm f = f.p ^ 2 := by simp [ellNorm, hq]
    rw [hN, Polynomial.natDegree_pow] at hdeg1
    omega
  · have hq2 : f.q ^ 2 ≠ 0 := pow_ne_zero 2 hq
    have hdegR : (cub * f.q ^ 2).natDegree = 3 + 2 * f.q.natDegree := by
      rw [Polynomial.natDegree_mul cub_ne_zero hq2, cub_natDegree, Polynomial.natDegree_pow]
    by_cases hp : f.p = 0
    · have hN : ellNorm f = -(cub * f.q ^ 2) := by simp [ellNorm, hp]
      rw [hN, Polynomial.natDegree_neg, hdegR] at hdeg1
      omega
    · have hdegL : (f.p ^ 2).natDegree = 2 * f.p.natDegree := Polynomial.natDegree_pow f.p 2
      rcases lt_or_gt_of_ne (by omega : (f.p ^ 2).natDegree ≠ (cub * f.q ^ 2).natDegree) with
        hlt | hgt
      · have hdeg : (ellNorm f).natDegree = (cub * f.q ^ 2).natDegree := by
          rw [ellNorm, sub_eq_add_neg,
            Polynomial.natDegree_add_eq_right_of_natDegree_lt (by simpa using hlt),
            Polynomial.natDegree_neg]
        rw [hdeg, hdegR] at hdeg1
        omega
      · have hdeg : (ellNorm f).natDegree = (f.p ^ 2).natDegree := by
          rw [ellNorm, sub_eq_add_neg,
            Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using hgt)]
        rw [hdeg, hdegL] at hdeg1
        omega

/-- Explicit `EllRing`-linear map `divY : ellIdeal → EllRing` satisfying
`yElem * divY m = (xElem² + 1) * m`. -/
private def divYFun (m : ellIdeal) : EllRing :=
  ⟨(Polynomial.X ^ 2 + 1) * m.1.q, m.1.p.divX⟩

private lemma yElem_mul_divY (m : ellIdeal) : yElem * divYFun m = x2p1Elem * m.1 := by
  have hXdiv : Polynomial.X * m.1.p.divX = m.1.p := by
    have h := Polynomial.X_mul_divX_add m.1.p
    have h0 : m.1.p.coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      exact m.2
    rw [h0, map_zero, add_zero] at h
    exact h
  apply ext
  · rw [x2p1_eq]
    simp only [mul_p, yElem, divYFun, cub]
    calc 0 * ((Polynomial.X ^ 2 + 1) * m.1.q) + (Polynomial.X ^ 3 + Polynomial.X) * 1 * m.1.p.divX
        = (Polynomial.X ^ 2 + 1) * (Polynomial.X * m.1.p.divX) := by ring
      _ = (Polynomial.X ^ 2 + 1) * m.1.p := by rw [hXdiv]
      _ = (Polynomial.X ^ 2 + 1) * m.1.p + (Polynomial.X ^ 3 + Polynomial.X) * 0 * m.1.q := by ring
  · rw [x2p1_eq]
    simp only [mul_q, yElem, divYFun]
    ring

private lemma divY_zero : divYFun (0 : ellIdeal) = 0 := by
  apply mul_left_cancel₀ yElem_ne_zero
  rw [yElem_mul_divY]
  change x2p1Elem * 0 = yElem * 0
  simp

private lemma divY_add (m₁ m₂ : ellIdeal) : divYFun (m₁ + m₂) = divYFun m₁ + divYFun m₂ := by
  apply mul_left_cancel₀ yElem_ne_zero
  rw [mul_add, yElem_mul_divY, yElem_mul_divY, yElem_mul_divY, ← mul_add]
  rfl

private lemma divY_smul (a : EllRing) (m : ellIdeal) : divYFun (a • m) = a * divYFun m := by
  apply mul_left_cancel₀ yElem_ne_zero
  rw [yElem_mul_divY]
  have h1 : yElem * (a * divYFun m) = a * (yElem * divYFun m) := by ring
  rw [h1, yElem_mul_divY]
  change x2p1Elem * (a * m.1) = a * (x2p1Elem * m.1)
  ring

private lemma divY_mul_yElem (b : EllRing) :
    divYFun ⟨yElem * b, ellIdeal.mul_mem_right b yElem_mem_ellIdeal⟩ = x2p1Elem * b := by
  apply mul_left_cancel₀ yElem_ne_zero
  rw [yElem_mul_divY]
  ring

end EllRing

/-! ## Section 2: Trivial square-zero connective cdga `A ⊕ M[1]` -/

/-- Elements of the trivial square-zero extension `A ⊕ M[1]` with `A` in degree 0 and `M` in
degree 1. -/
structure SqZero (A M : Type) where
  fst : A
  snd : M

namespace SqZero

private lemma ext {A M : Type} {x y : SqZero A M} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) :
    x = y := by
  cases x; cases y; congr

section RingStruct

variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]

instance : Zero (SqZero A M) := ⟨⟨0, 0⟩⟩
instance : One (SqZero A M) := ⟨⟨1, 0⟩⟩
instance : Add (SqZero A M) := ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance : Neg (SqZero A M) := ⟨fun x => ⟨-x.fst, -x.snd⟩⟩
instance : Sub (SqZero A M) := ⟨fun x y => ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
instance : Mul (SqZero A M) := ⟨fun x y => ⟨x.fst * y.fst, x.fst • y.snd + y.fst • x.snd⟩⟩

instance : CommRing (SqZero A M) where
  add := (· + ·)
  zero := 0
  neg := Neg.neg
  sub := (· - ·)
  mul := (· * ·)
  one := 1
  add_assoc x y z := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add x := ext (zero_add _) (zero_add _)
  add_zero x := ext (add_zero _) (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm x y := ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg x y := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  mul_assoc x y z := ext (mul_assoc _ _ _) <| by
    change (x.fst * y.fst) • z.snd + z.fst • (x.fst • y.snd + y.fst • x.snd) =
      x.fst • (y.fst • z.snd + z.fst • y.snd) + (y.fst * z.fst) • x.snd
    simp only [smul_add, mul_smul]
    rw [smul_comm z.fst x.fst y.snd, smul_comm z.fst y.fst x.snd]
    abel
  one_mul x := ext (one_mul _) (by change (1 : A) • x.snd + x.fst • (0 : M) = x.snd; simp)
  mul_one x := ext (mul_one _) (by change x.fst • (0 : M) + (1 : A) • x.snd = x.snd; simp)
  left_distrib x y z := ext (left_distrib _ _ _) <| by
    change x.fst • (y.snd + z.snd) + (y.fst + z.fst) • x.snd =
      (x.fst • y.snd + y.fst • x.snd) + (x.fst • z.snd + z.fst • x.snd)
    rw [smul_add, add_smul]
    abel
  right_distrib x y z := ext (right_distrib _ _ _) <| by
    change (x.fst + y.fst) • z.snd + z.fst • (x.snd + y.snd) =
      (x.fst • z.snd + z.fst • x.snd) + (y.fst • z.snd + z.fst • y.snd)
    rw [add_smul, smul_add]
    abel
  zero_mul x := ext (zero_mul _) (by change (0 : A) • x.snd + x.fst • (0 : M) = 0; simp)
  mul_zero x := ext (mul_zero _) (by change x.fst • (0 : M) + (0 : A) • x.snd = 0; simp)
  mul_comm x y := ext (mul_comm _ _) (add_comm _ _)

instance [Algebra ℂ A] [Module ℂ M] [IsScalarTower ℂ A M] : Algebra ℂ (SqZero A M) where
  algebraMap :=
    { toFun := fun c => ⟨algebraMap ℂ A c, 0⟩
      map_one' := ext (map_one _) rfl
      map_mul' := fun c₁ c₂ => ext (map_mul _ _ _) (by
        change (0 : M) = (algebraMap ℂ A c₁) • (0 : M) + (algebraMap ℂ A c₂) • (0 : M); simp)
      map_zero' := ext (map_zero _) rfl
      map_add' := fun c₁ c₂ => ext (map_add _ _ _) (by
        change (0 : M) = (0 : M) + 0; simp) }
  smul c x := ⟨c • x.fst, c • x.snd⟩
  commutes' _ _ := mul_comm _ _
  smul_def' c x := ext (Algebra.smul_def c x.fst) <| by
    change c • x.snd = (algebraMap ℂ A c) • x.snd + x.fst • (0 : M)
    rw [smul_zero, add_zero, algebraMap_smul]

end RingStruct

/-- The trivial square-zero connective cdga `A ⊕ M[1]` over `ℂ`, with `d = 0`. -/
def sqZeroCDGA (A M : Type) [CommRing A] [Algebra ℂ A]
    [AddCommGroup M] [Module A M] [Module ℂ M] [IsScalarTower ℂ A M] : ConnectiveCDGA ℂ :=
  let degFun : ℕ → Submodule ℂ (SqZero A M) := fun n =>
    match n with
    | 0 =>
      { carrier := { x | x.snd = 0 }
        zero_mem' := rfl
        add_mem' := fun hx hy => by change _ + _ = 0; rw [hx, hy, add_zero]
        smul_mem' := fun c x hx => by change c • x.snd = 0; rw [hx, smul_zero] }
    | 1 =>
      { carrier := { x | x.fst = 0 }
        zero_mem' := rfl
        add_mem' := fun hx hy => by change _ + _ = 0; rw [hx, hy, add_zero]
        smul_mem' := fun c x hx => by change c • x.fst = 0; rw [hx, smul_zero] }
    | _ + 2 => ⊥
  { carrier := SqZero A M
    ring := inferInstance
    alg := inferInstance
    deg := degFun
    isInternal := by
      have hcoe_fst : ∀ u : DirectSum ℕ (fun i => degFun i),
          (DirectSum.coeAddMonoidHom degFun u).fst = (u 0 : SqZero A M).fst := by
        intro u
        refine DirectSum.induction_on u ?_ ?_ ?_
        · rfl
        · intro i z
          cases i with
          | zero => simp [DirectSum.coeAddMonoidHom_of]
          | succ n =>
            cases n with
            | zero =>
              have hz : (z : SqZero A M).fst = 0 := z.2
              have h0 : DirectSum.of (fun i => degFun i) 1 z 0 = 0 :=
                DirectSum.of_eq_of_ne 1 0 z (by decide)
              rw [DirectSum.coeAddMonoidHom_of, h0, hz]
              rfl
            | succ m =>
              have hz : (z : SqZero A M) = 0 := z.2
              have h0 : DirectSum.of (fun i => degFun i) (m + 2) z 0 = 0 :=
                DirectSum.of_eq_of_ne (m + 2) 0 z (Nat.succ_ne_zero _).symm
              rw [DirectSum.coeAddMonoidHom_of, h0, hz]
              rfl
        · intro u₁ u₂ hu₁ hu₂
          rw [map_add, DirectSum.add_apply]
          change (DirectSum.coeAddMonoidHom degFun u₁).fst +
            (DirectSum.coeAddMonoidHom degFun u₂).fst =
            (u₁ 0 : SqZero A M).fst + (u₂ 0 : SqZero A M).fst
          rw [hu₁, hu₂]
      have hcoe_snd : ∀ u : DirectSum ℕ (fun i => degFun i),
          (DirectSum.coeAddMonoidHom degFun u).snd = (u 1 : SqZero A M).snd := by
        intro u
        refine DirectSum.induction_on u ?_ ?_ ?_
        · rfl
        · intro i z
          cases i with
          | zero =>
            have hz : (z : SqZero A M).snd = 0 := z.2
            have h1 : DirectSum.of (fun i => degFun i) 0 z 1 = 0 :=
              DirectSum.of_eq_of_ne 0 1 z (by decide)
            rw [DirectSum.coeAddMonoidHom_of, h1, hz]
            rfl
          | succ n =>
            cases n with
            | zero => simp [DirectSum.coeAddMonoidHom_of]
            | succ m =>
              have hz : (z : SqZero A M) = 0 := z.2
              have h1 : DirectSum.of (fun i => degFun i) (m + 2) z 1 = 0 :=
                DirectSum.of_eq_of_ne (m + 2) 1 z (by omega)
              rw [DirectSum.coeAddMonoidHom_of, h1, hz]
              rfl
        · intro u₁ u₂ hu₁ hu₂
          rw [map_add, DirectSum.add_apply]
          change (DirectSum.coeAddMonoidHom degFun u₁).snd +
            (DirectSum.coeAddMonoidHom degFun u₂).snd =
            (u₁ 1 : SqZero A M).snd + (u₂ 1 : SqZero A M).snd
          rw [hu₁, hu₂]
      constructor
      · intro u v huv
        ext n
        cases n with
        | zero =>
          apply ext
          · rw [← hcoe_fst u, ← hcoe_fst v, huv]
          · exact ((u 0).2).trans ((v 0).2).symm
        | succ n =>
          cases n with
          | zero =>
            apply ext
            · exact ((u 1).2).trans ((v 1).2).symm
            · rw [← hcoe_snd u, ← hcoe_snd v, huv]
          | succ m =>
            have hu : (u (m + 2) : SqZero A M) = 0 := (u (m + 2)).2
            have hv : (v (m + 2) : SqZero A M) = 0 := (v (m + 2)).2
            exact hu.trans hv.symm
      · intro x
        refine ⟨DirectSum.of (fun i => degFun i) 0 ⟨⟨x.fst, 0⟩, rfl⟩ +
          DirectSum.of (fun i => degFun i) 1 ⟨⟨0, x.snd⟩, rfl⟩, ?_⟩
        rw [map_add, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
        exact ext (add_zero _) (zero_add _)
    one_mem := rfl
    mul_mem := by
      intro i j x y hx hy
      cases i with
      | zero =>
        cases j with
        | zero =>
          change x.fst • y.snd + y.fst • x.snd = 0
          have hx' : x.snd = 0 := hx
          have hy' : y.snd = 0 := hy
          rw [hx', hy', smul_zero, smul_zero, add_zero]
        | succ j' =>
          cases j' with
          | zero =>
            change x.fst * y.fst = 0
            have hy' : y.fst = 0 := hy
            rw [hy', mul_zero]
          | succ m =>
            have hy' : y = 0 := hy
            rw [hy', mul_zero]
            exact Submodule.zero_mem _
      | succ i' =>
        cases i' with
        | zero =>
          cases j with
          | zero =>
            change x.fst * y.fst = 0
            have hx' : x.fst = 0 := hx
            rw [hx', zero_mul]
          | succ j' =>
            cases j' with
            | zero =>
              have hx' : x.fst = 0 := hx
              have hy' : y.fst = 0 := hy
              change x * y = 0
              apply ext
              · change x.fst * y.fst = 0; rw [hx', zero_mul]
              · change x.fst • y.snd + y.fst • x.snd = 0; rw [hx', hy', zero_smul, zero_smul, add_zero]
            | succ m =>
              have hy' : y = 0 := hy
              rw [hy', mul_zero]
              exact Submodule.zero_mem _
        | succ m =>
          have hx' : x = 0 := hx
          rw [hx', zero_mul]
          exact Submodule.zero_mem _
    mul_comm_graded := by
      intro i j x y hx hy
      cases i with
      | zero =>
        simp [mul_comm]
      | succ i' =>
        cases i' with
        | zero =>
          cases j with
          | zero => simp [mul_comm]
          | succ j' =>
            cases j' with
            | zero =>
              have hx' : x.fst = 0 := hx
              have hy' : y.fst = 0 := hy
              have hxy : x * y = 0 := ext
                (by change x.fst * y.fst = 0; rw [hx', zero_mul])
                (by change x.fst • y.snd + y.fst • x.snd = 0; rw [hx', hy', zero_smul, zero_smul, add_zero])
              rw [mul_comm, hxy, smul_zero]
            | succ m =>
              have hy' : y = 0 := hy
              simp [hy']
        | succ m =>
          have hx' : x = 0 := hx
          simp [hx']
    d := 0
    d_zero _ := rfl
    d_mem _ := Submodule.zero_mem _
    d_comp_d _ := rfl
    d_mul _ := by simp }

end SqZero

/-! ## Section 3: The two derived affine schemes `R₁ = A ⊕ A[1]` and `R₂ = A ⊕ I[1]` -/

private def R₁ : ConnectiveCDGA ℂ := SqZero.sqZeroCDGA EllRing EllRing
private def R₂ : ConnectiveCDGA ℂ := SqZero.sqZeroCDGA EllRing EllRing.ellIdeal

private def mkR₁ (a b : EllRing) : R₁.carrier := (⟨a, b⟩ : SqZero EllRing EllRing)
private def fstR₁ (x : R₁.carrier) : EllRing := (x : SqZero EllRing EllRing).fst
private def sndR₁ (x : R₁.carrier) : EllRing := (x : SqZero EllRing EllRing).snd

private def mkR₂ (a : EllRing) (m : EllRing.ellIdeal) : R₂.carrier :=
  (⟨a, m⟩ : SqZero EllRing EllRing.ellIdeal)
private def fstR₂ (x : R₂.carrier) : EllRing := (x : SqZero EllRing EllRing.ellIdeal).fst
private def sndR₂ (x : R₂.carrier) : EllRing.ellIdeal := (x : SqZero EllRing EllRing.ellIdeal).snd

private lemma R₁_ext {x y : R₁.carrier} (h1 : fstR₁ x = fstR₁ y) (h2 : sndR₁ x = sndR₁ y) :
    x = y := SqZero.ext h1 h2

private lemma R₂_ext {x y : R₂.carrier} (h1 : fstR₂ x = fstR₂ y) (h2 : sndR₂ x = sndR₂ y) :
    x = y := SqZero.ext h1 h2

private lemma mkR₁_zero : mkR₁ 0 0 = (0 : R₁.carrier) := rfl
private lemma mkR₁_one : mkR₁ 1 0 = (1 : R₁.carrier) := rfl
private lemma mkR₁_add (a₁ b₁ a₂ b₂ : EllRing) :
    mkR₁ a₁ b₁ + mkR₁ a₂ b₂ = mkR₁ (a₁ + a₂) (b₁ + b₂) := rfl
private lemma mkR₁_mul (a₁ b₁ a₂ b₂ : EllRing) :
    mkR₁ a₁ b₁ * mkR₁ a₂ b₂ = mkR₁ (a₁ * a₂) (a₁ * b₂ + a₂ * b₁) := rfl
private lemma mkR₁_eta (x : R₁.carrier) : mkR₁ (fstR₁ x) (sndR₁ x) = x := R₁_ext rfl rfl
private lemma mkR₁_split (x : R₁.carrier) : x = mkR₁ (fstR₁ x) 0 + mkR₁ 0 (sndR₁ x) :=
  R₁_ext (add_zero _).symm (zero_add _).symm

private lemma mkR₂_zero : mkR₂ 0 0 = (0 : R₂.carrier) := rfl
private lemma mkR₂_one : mkR₂ 1 0 = (1 : R₂.carrier) := rfl
private lemma mkR₂_add (a₁ a₂ : EllRing) (m₁ m₂ : EllRing.ellIdeal) :
    mkR₂ a₁ m₁ + mkR₂ a₂ m₂ = mkR₂ (a₁ + a₂) (m₁ + m₂) := rfl
private lemma mkR₂_mul (a₁ a₂ : EllRing) (m₁ m₂ : EllRing.ellIdeal) :
    mkR₂ a₁ m₁ * mkR₂ a₂ m₂ = mkR₂ (a₁ * a₂) (a₁ • m₂ + a₂ • m₁) := rfl
private lemma mkR₂_eta (x : R₂.carrier) : mkR₂ (fstR₂ x) (sndR₂ x) = x := R₂_ext rfl rfl
private lemma mkR₂_split (x : R₂.carrier) : x = mkR₂ (fstR₂ x) 0 + mkR₂ 0 (sndR₂ x) :=
  R₂_ext (add_zero _).symm (zero_add _).symm

private lemma fstR₁_add (x y : R₁.carrier) : fstR₁ (x + y) = fstR₁ x + fstR₁ y := rfl
private lemma sndR₁_add (x y : R₁.carrier) : sndR₁ (x + y) = sndR₁ x + sndR₁ y := rfl
private lemma fstR₁_mul (x y : R₁.carrier) : fstR₁ (x * y) = fstR₁ x * fstR₁ y := rfl
private lemma sndR₁_mul (x y : R₁.carrier) :
    sndR₁ (x * y) = fstR₁ x * sndR₁ y + fstR₁ y * sndR₁ x := rfl

private lemma fstR₂_add (x y : R₂.carrier) : fstR₂ (x + y) = fstR₂ x + fstR₂ y := rfl
private lemma sndR₂_add (x y : R₂.carrier) : sndR₂ (x + y) = sndR₂ x + sndR₂ y := rfl
private lemma fstR₂_mul (x y : R₂.carrier) : fstR₂ (x * y) = fstR₂ x * fstR₂ y := rfl
private lemma sndR₂_mul (x y : R₂.carrier) :
    sndR₂ (x * y) = fstR₂ x • sndR₂ y + fstR₂ y • sndR₂ x := rfl

private lemma mkR₁_mem_deg0 (a : EllRing) : mkR₁ a 0 ∈ R₁.deg 0 := rfl
private lemma mkR₁_mem_deg1 (b : EllRing) : mkR₁ 0 b ∈ R₁.deg 1 := rfl
private lemma mkR₂_mem_deg0 (a : EllRing) : mkR₂ a 0 ∈ R₂.deg 0 := rfl
private lemma mkR₂_mem_deg1 (m : EllRing.ellIdeal) : mkR₂ 0 m ∈ R₂.deg 1 := rfl

private def mulXIdeal (b : EllRing) : EllRing.ellIdeal :=
  ⟨EllRing.xElem * b, EllRing.ellIdeal.mul_mem_right b EllRing.xElem_mem_ellIdeal⟩

private def mulYIdeal (b : EllRing) : EllRing.ellIdeal :=
  ⟨EllRing.yElem * b, EllRing.ellIdeal.mul_mem_right b EllRing.yElem_mem_ellIdeal⟩

private lemma mulXIdeal_zero : mulXIdeal 0 = 0 := Subtype.ext (mul_zero _)
private lemma mulXIdeal_add (a b : EllRing) : mulXIdeal (a + b) = mulXIdeal a + mulXIdeal b :=
  Subtype.ext (mul_add _ _ _)
private lemma mulXIdeal_smul (a b : EllRing) : mulXIdeal (a * b) = a • mulXIdeal b :=
  Subtype.ext (by change EllRing.xElem * (a * b) = a * (EllRing.xElem * b); ring)

private lemma mulYIdeal_zero : mulYIdeal 0 = 0 := Subtype.ext (mul_zero _)
private lemma mulYIdeal_add (a b : EllRing) : mulYIdeal (a + b) = mulYIdeal a + mulYIdeal b :=
  Subtype.ext (mul_add _ _ _)
private lemma mulYIdeal_smul (a b : EllRing) : mulYIdeal (a * b) = a • mulYIdeal b :=
  Subtype.ext (by change EllRing.yElem * (a * b) = a * (EllRing.yElem * b); ring)

private def eDeg0 : R₁.degZeroSubalgebra ≃ₐ[ℂ] R₂.degZeroSubalgebra where
  toFun a := ⟨mkR₂ (fstR₁ a.1) 0, rfl⟩
  invFun b := ⟨mkR₁ (fstR₂ b.1) 0, rfl⟩
  left_inv a := Subtype.ext (R₁_ext rfl a.2.symm)
  right_inv b := Subtype.ext (R₂_ext rfl b.2.symm)
  map_mul' a b := Subtype.ext (R₂_ext rfl (by
    change (0 : EllRing.ellIdeal) = fstR₁ a.1 • (0 : EllRing.ellIdeal) + fstR₁ b.1 • (0 : EllRing.ellIdeal)
    simp))
  map_add' a b := Subtype.ext (R₂_ext rfl (add_zero (0 : EllRing.ellIdeal)).symm)
  commutes' _ := Subtype.ext (R₂_ext rfl rfl)

private lemma R₁_boundaryIdeal_eq_bot : R₁.boundaryIdeal = ⊥ := by
  ext a
  constructor
  · rintro ⟨y, _, hy⟩
    exact Subtype.ext hy.symm
  · intro ha
    rw [Ideal.mem_bot] at ha
    rw [ha]
    exact R₁.boundaryIdeal.zero_mem

private lemma R₂_boundaryIdeal_eq_bot : R₂.boundaryIdeal = ⊥ := by
  ext a
  constructor
  · rintro ⟨y, _, hy⟩
    exact Subtype.ext hy.symm
  · intro ha
    rw [Ideal.mem_bot] at ha
    rw [ha]
    exact R₂.boundaryIdeal.zero_mem

private def e₀ : R₁.H0Ring ≃ₐ[ℂ] R₂.H0Ring :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ R₁.boundaryIdeal (R₂.h0Mk.comp eDeg0.toAlgHom) (by
      intro a ha
      rw [R₁_boundaryIdeal_eq_bot, Ideal.mem_bot] at ha
      rw [ha, map_zero]))
    (Ideal.Quotient.liftₐ R₂.boundaryIdeal (R₁.h0Mk.comp eDeg0.symm.toAlgHom) (by
      intro b hb
      rw [R₂_boundaryIdeal_eq_bot, Ideal.mem_bot] at hb
      rw [hb, map_zero]))
    (by
      apply Ideal.Quotient.algHom_ext
      ext b
      change R₂.h0Mk (eDeg0 (eDeg0.symm b)) = R₂.h0Mk b
      simp)
    (by
      apply Ideal.Quotient.algHom_ext
      ext a
      change R₁.h0Mk (eDeg0.symm (eDeg0 a)) = R₁.h0Mk a
      simp)

private lemma e₀_h0Mk (a : R₁.degZeroSubalgebra) : e₀ (R₁.h0Mk a) = R₂.h0Mk (eDeg0 a) := rfl

private def mkDeg0₁ (a : EllRing) : R₁.degZeroSubalgebra := ⟨mkR₁ a 0, rfl⟩
private def xDeg0 : R₁.degZeroSubalgebra := mkDeg0₁ EllRing.xElem
private def x2p1Deg0 : R₁.degZeroSubalgebra := mkDeg0₁ EllRing.x2p1Elem

private lemma x2p1Deg0_sub_sq : x2p1Deg0 - xDeg0 * xDeg0 = 1 :=
  Subtype.ext (R₁_ext EllRing.x2p1_sub_x_sq (by
    change (0 : EllRing) - (EllRing.xElem * 0 + EllRing.xElem * 0) = 0
    ring))

private lemma span_xDeg0_x2p1Deg0 :
    Ideal.span ({xDeg0, x2p1Deg0} : Set R₁.degZeroSubalgebra) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have hx : xDeg0 ∈ Ideal.span ({xDeg0, x2p1Deg0} : Set R₁.degZeroSubalgebra) :=
    Ideal.subset_span (by simp)
  have hx2 : x2p1Deg0 ∈ Ideal.span ({xDeg0, x2p1Deg0} : Set R₁.degZeroSubalgebra) :=
    Ideal.subset_span (by simp)
  rw [← x2p1Deg0_sub_sq]
  exact Ideal.sub_mem _ hx2 (Ideal.mul_mem_left _ xDeg0 hx)

/-! ## Section 4: Part (1) — Classical truncation agrees on all discrete `ℂ`-algebras -/

private lemma part1_classical :
    ∀ (B : Type) [CommRing B] [Algebra ℂ B],
      ∃ eB : CDGAHom R₁ (discreteCDGA ℂ B) ≃ CDGAHom R₂ (discreteCDGA ℂ B),
        ∀ φ : CDGAHom R₁ (discreteCDGA ℂ B),
          h0AlgHom R₂ (eB φ) = (h0AlgHom R₁ φ).comp e₀.symm.toAlgHom := by
  intro B _ _
  have hkill₁ : ∀ (φ : CDGAHom R₁ (discreteCDGA ℂ B)) (x : R₁.carrier),
      φ.toAlgHom x = φ.toAlgHom (mkR₁ (fstR₁ x) 0) := by
    intro φ x
    have h1 : φ.toAlgHom (mkR₁ 0 (sndR₁ x)) = 0 := φ.map_deg 1 (mkR₁ 0 (sndR₁ x)) rfl
    conv_lhs => rw [mkR₁_split x, map_add, h1, add_zero]
  have hkill₂ : ∀ (ψ : CDGAHom R₂ (discreteCDGA ℂ B)) (x : R₂.carrier),
      ψ.toAlgHom x = ψ.toAlgHom (mkR₂ (fstR₂ x) 0) := by
    intro ψ x
    have h1 : ψ.toAlgHom (mkR₂ 0 (sndR₂ x)) = 0 := ψ.map_deg 1 (mkR₂ 0 (sndR₂ x)) rfl
    conv_lhs => rw [mkR₂_split x, map_add, h1, add_zero]
  let toFun : CDGAHom R₁ (discreteCDGA ℂ B) → CDGAHom R₂ (discreteCDGA ℂ B) := fun φ =>
    { toAlgHom :=
        { toFun := fun x => φ.toAlgHom (mkR₁ (fstR₂ x) 0)
          map_one' := φ.toAlgHom.map_one
          map_mul' := fun x y => by
            have h : mkR₁ (fstR₂ (x * y)) 0 = mkR₁ (fstR₂ x) 0 * mkR₁ (fstR₂ y) 0 := by
              rw [fstR₂_mul, mkR₁_mul]; simp
            rw [h, map_mul]
          map_zero' := φ.toAlgHom.map_zero
          map_add' := fun x y => by
            have h : mkR₁ (fstR₂ (x + y)) 0 = mkR₁ (fstR₂ x) 0 + mkR₁ (fstR₂ y) 0 := by
              rw [fstR₂_add, mkR₁_add, add_zero]
            rw [h, map_add]
          commutes' := fun c => φ.toAlgHom.commutes c }
      map_deg := fun n x hx => by
        cases n with
        | zero => trivial
        | succ m =>
          cases m with
          | zero =>
            have hx0 : fstR₂ x = 0 := hx
            change φ.toAlgHom (mkR₁ (fstR₂ x) 0) = 0
            rw [hx0, mkR₁_zero, map_zero]
          | succ m' =>
            have hx0 : x = 0 := hx
            change φ.toAlgHom (mkR₁ (fstR₂ x) 0) = 0
            rw [hx0]
            exact map_zero φ.toAlgHom
      map_d := fun _ => map_zero φ.toAlgHom }
  let invFun : CDGAHom R₂ (discreteCDGA ℂ B) → CDGAHom R₁ (discreteCDGA ℂ B) := fun ψ =>
    { toAlgHom :=
        { toFun := fun x => ψ.toAlgHom (mkR₂ (fstR₁ x) 0)
          map_one' := ψ.toAlgHom.map_one
          map_mul' := fun x y => by
            have h : mkR₂ (fstR₁ (x * y)) 0 = mkR₂ (fstR₁ x) 0 * mkR₂ (fstR₁ y) 0 := by
              rw [fstR₁_mul, mkR₂_mul]; simp
            rw [h, map_mul]
          map_zero' := ψ.toAlgHom.map_zero
          map_add' := fun x y => by
            have h : mkR₂ (fstR₁ (x + y)) 0 = mkR₂ (fstR₁ x) 0 + mkR₂ (fstR₁ y) 0 := by
              rw [fstR₁_add, mkR₂_add, add_zero]
            rw [h, map_add]
          commutes' := fun c => ψ.toAlgHom.commutes c }
      map_deg := fun n x hx => by
        cases n with
        | zero => trivial
        | succ m =>
          cases m with
          | zero =>
            have hx0 : fstR₁ x = 0 := hx
            change ψ.toAlgHom (mkR₂ (fstR₁ x) 0) = 0
            rw [hx0, mkR₂_zero, map_zero]
          | succ m' =>
            have hx0 : x = 0 := hx
            change ψ.toAlgHom (mkR₂ (fstR₁ x) 0) = 0
            rw [hx0]
            exact map_zero ψ.toAlgHom
      map_d := fun _ => map_zero ψ.toAlgHom }
  refine ⟨⟨toFun, invFun, ?_, ?_⟩, ?_⟩
  · intro φ
    apply cdgaHom_ext
    intro x
    exact (hkill₁ φ x).symm
  · intro ψ
    apply cdgaHom_ext
    intro x
    exact (hkill₂ ψ x).symm
  · intro φ
    apply Ideal.Quotient.algHom_ext
    ext b
    rfl

/-! ## Section 5: Master base-change isomorphism lemma (Parts 2, 3, 4) -/

section BaseChangeIso

variable {T₁ T₂ : Type} [CommRing T₁] [CommRing T₂]
  [Algebra R₁.degZeroSubalgebra T₁] [Algebra R₂.degZeroSubalgebra T₂]

local instance : Module R₁.degZeroSubalgebra (T₂ ⊗[R₂.degZeroSubalgebra] R₂.carrier) :=
  Module.compHom (T₂ ⊗[R₂.degZeroSubalgebra] R₂.carrier) eDeg0.toRingHom

local instance : Module R₂.degZeroSubalgebra (T₁ ⊗[R₁.degZeroSubalgebra] R₁.carrier) :=
  Module.compHom (T₁ ⊗[R₁.degZeroSubalgebra] R₁.carrier) eDeg0.symm.toRingHom

private lemma baseChange_d_eq_zero₁ (z : (baseChangeCDGA R₁ T₁).carrier) :
    (baseChangeCDGA R₁ T₁).d z = 0 := by
  change (R₁.dOverZero.lTensor T₁) z = 0
  induction z using TensorProduct.induction_on with
  | zero => exact map_zero (R₁.dOverZero.lTensor T₁)
  | tmul t r => change t ⊗ₜ[R₁.degZeroSubalgebra] (0 : R₁.carrier) = 0; exact TensorProduct.tmul_zero _ _
  | add z₁ z₂ h₁ h₂ =>
    rw [map_add, h₁, h₂, add_zero]

private lemma baseChange_d_eq_zero₂ (z : (baseChangeCDGA R₂ T₂).carrier) :
    (baseChangeCDGA R₂ T₂).d z = 0 := by
  change (R₂.dOverZero.lTensor T₂) z = 0
  induction z using TensorProduct.induction_on with
  | zero => exact map_zero (R₂.dOverZero.lTensor T₂)
  | tmul t r => change t ⊗ₜ[R₂.degZeroSubalgebra] (0 : R₂.carrier) = 0; exact TensorProduct.tmul_zero _ _
  | add z₁ z₂ h₁ h₂ =>
    rw [map_add, h₁, h₂, add_zero]

/-- Forward linear map for Case A (`xElem` invertible in `T₁`). -/
private def fwdLinA
    (eT : T₁ ≃+* T₂)
    (heT : ∀ a : R₁.degZeroSubalgebra,
      eT (algebraMap R₁.degZeroSubalgebra T₁ a) = algebraMap R₂.degZeroSubalgebra T₂ (eDeg0 a))
    (u₂ : T₂) :
    (T₁ ⊗[R₁.degZeroSubalgebra] R₁.carrier) →ₗ[R₁.degZeroSubalgebra]
      (T₂ ⊗[R₂.degZeroSubalgebra] R₂.carrier) :=
  TensorProduct.lift
    { toFun := fun t =>
        { toFun := fun x =>
            (eT t) ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ (fstR₁ x) 0 +
            (eT t * u₂) ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ 0 (mulXIdeal (sndR₁ x))
          map_add' := fun x y => by
            rw [fstR₁_add, sndR₁_add, mulXIdeal_add]
            have h1 : mkR₂ (fstR₁ x + fstR₁ y) 0 = mkR₂ (fstR₁ x) 0 + mkR₂ (fstR₁ y) 0 := by
              rw [mkR₂_add, add_zero]
            have h2 : mkR₂ 0 (mulXIdeal (sndR₁ x) + mulXIdeal (sndR₁ y)) =
                mkR₂ 0 (mulXIdeal (sndR₁ x)) + mkR₂ 0 (mulXIdeal (sndR₁ y)) := by
              rw [mkR₂_add, add_zero]
            rw [h1, h2, TensorProduct.tmul_add, TensorProduct.tmul_add]
            abel
          map_smul' := fun c x => by
            have hcs : sndR₁ c.1 = 0 := c.2
            have hsnd : sndR₁ (c.1 * x) = fstR₁ c.1 * sndR₁ x := by
              rw [sndR₁_mul, hcs, mul_zero, add_zero]
            have h1 : mkR₂ (fstR₁ (c.1 * x)) 0 = (eDeg0 c) • mkR₂ (fstR₁ x) 0 := by
              change mkR₂ (fstR₁ c.1 * fstR₁ x) 0 = mkR₂ (fstR₁ c.1) 0 * mkR₂ (fstR₁ x) 0
              rw [mkR₂_mul]; simp
            have h2 : mkR₂ 0 (mulXIdeal (sndR₁ (c.1 * x))) =
                (eDeg0 c) • mkR₂ 0 (mulXIdeal (sndR₁ x)) := by
              change mkR₂ 0 (mulXIdeal (sndR₁ (c.1 * x))) =
                mkR₂ (fstR₁ c.1) 0 * mkR₂ 0 (mulXIdeal (sndR₁ x))
              rw [hsnd, mulXIdeal_smul, mkR₂_mul, mul_zero, zero_smul, add_zero]
            change (eT t) ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ (fstR₁ (c.1 * x)) 0 +
              (eT t * u₂) ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ 0 (mulXIdeal (sndR₁ (c.1 * x))) =
              (eDeg0 c) • ((eT t) ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ (fstR₁ x) 0 +
                (eT t * u₂) ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ 0 (mulXIdeal (sndR₁ x)))
            rw [h1, h2, TensorProduct.tmul_smul, TensorProduct.tmul_smul, smul_add] }
      map_add' := fun t₁ t₂ => by
        ext x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, add_mul,
          TensorProduct.add_tmul]
        abel
      map_smul' := fun c t => by
        ext x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply]
        change (eT (c • t)) ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ (fstR₁ x) 0 +
            (eT (c • t) * u₂) ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ 0 (mulXIdeal (sndR₁ x)) =
          (eDeg0 c) • ((eT t) ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ (fstR₁ x) 0 +
            (eT t * u₂) ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ 0 (mulXIdeal (sndR₁ x)))
        rw [Algebra.smul_def, map_mul, heT c, smul_add, TensorProduct.smul_tmul',
          TensorProduct.smul_tmul', Algebra.smul_def, Algebra.smul_def, mul_assoc] }

/-- Backward linear map for Case A (`xElem` invertible in `T₁`). -/
private def bwdLinA
    (eT : T₁ ≃+* T₂)
    (heT : ∀ a : R₁.degZeroSubalgebra,
      eT (algebraMap R₁.degZeroSubalgebra T₁ a) = algebraMap R₂.degZeroSubalgebra T₂ (eDeg0 a)) :
    (T₂ ⊗[R₂.degZeroSubalgebra] R₂.carrier) →ₗ[R₂.degZeroSubalgebra]
      (T₁ ⊗[R₁.degZeroSubalgebra] R₁.carrier) := by
  have heT_symm : ∀ b : R₂.degZeroSubalgebra,
      eT.symm (algebraMap R₂.degZeroSubalgebra T₂ b) =
        algebraMap R₁.degZeroSubalgebra T₁ (eDeg0.symm b) := by
    intro b
    apply eT.injective
    rw [eT.apply_symm_apply, heT, AlgEquiv.apply_symm_apply]
  refine TensorProduct.lift
    { toFun := fun t =>
        { toFun := fun y => (eT.symm t) ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ (fstR₂ y) (sndR₂ y).1
          map_add' := fun y₁ y₂ => by
            have h : mkR₁ (fstR₂ (y₁ + y₂)) (sndR₂ (y₁ + y₂)).1 =
                mkR₁ (fstR₂ y₁) (sndR₂ y₁).1 + mkR₁ (fstR₂ y₂) (sndR₂ y₂).1 := rfl
            rw [h, TensorProduct.tmul_add]
          map_smul' := fun c y => by
            have hcs : sndR₂ c.1 = 0 := c.2
            have h1 : mkR₁ (fstR₂ (c.1 * y)) (sndR₂ (c.1 * y)).1 =
                (eDeg0.symm c) • mkR₁ (fstR₂ y) (sndR₂ y).1 := by
              change mkR₁ (fstR₂ (c.1 * y)) (sndR₂ (c.1 * y)).1 =
                mkR₁ (fstR₂ c.1) 0 * mkR₁ (fstR₂ y) (sndR₂ y).1
              rw [fstR₂_mul, sndR₂_mul, hcs, smul_zero, add_zero, mkR₁_mul, mul_zero, add_zero]
              rfl
            change (eT.symm t) ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ (fstR₂ (c.1 * y)) (sndR₂ (c.1 * y)).1 =
              (eDeg0.symm c) • ((eT.symm t) ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ (fstR₂ y) (sndR₂ y).1)
            rw [h1, TensorProduct.tmul_smul] }
      map_add' := fun t₁ t₂ => by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
          TensorProduct.add_tmul]
      map_smul' := fun c t => by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply]
        change (eT.symm (c • t)) ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ (fstR₂ y) (sndR₂ y).1 =
          (eDeg0.symm c) • ((eT.symm t) ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ (fstR₂ y) (sndR₂ y).1)
        rw [Algebra.smul_def, map_mul, heT_symm c, TensorProduct.smul_tmul', Algebra.smul_def] }

private lemma fwdLinA_tmul (eT : T₁ ≃+* T₂)
    (heT : ∀ a : R₁.degZeroSubalgebra,
      eT (algebraMap R₁.degZeroSubalgebra T₁ a) = algebraMap R₂.degZeroSubalgebra T₂ (eDeg0 a))
    (u₂ : T₂) (t : T₁) (x : R₁.carrier) :
    fwdLinA eT heT u₂ (t ⊗ₜ[R₁.degZeroSubalgebra] x) =
      (eT t) ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ (fstR₁ x) 0 +
      (eT t * u₂) ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ 0 (mulXIdeal (sndR₁ x)) := rfl

private lemma bwdLinA_tmul (eT : T₁ ≃+* T₂)
    (heT : ∀ a : R₁.degZeroSubalgebra,
      eT (algebraMap R₁.degZeroSubalgebra T₁ a) = algebraMap R₂.degZeroSubalgebra T₂ (eDeg0 a))
    (t : T₂) (y : R₂.carrier) :
    bwdLinA eT heT (t ⊗ₜ[R₂.degZeroSubalgebra] y) =
      (eT.symm t) ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ (fstR₂ y) (sndR₂ y).1 := rfl

private lemma fwdLinA_mul (eT : T₁ ≃+* T₂)
    (heT : ∀ a : R₁.degZeroSubalgebra,
      eT (algebraMap R₁.degZeroSubalgebra T₁ a) = algebraMap R₂.degZeroSubalgebra T₂ (eDeg0 a))
    (u₂ : T₂) (x y : T₁ ⊗[R₁.degZeroSubalgebra] R₁.carrier) :
    fwdLinA eT heT u₂ (x * y) = fwdLinA eT heT u₂ x * fwdLinA eT heT u₂ y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul t₁ r₁ =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul t₂ r₂ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, fwdLinA_tmul, fwdLinA_tmul, fwdLinA_tmul]
      rw [add_mul, mul_add, mul_add]
      simp only [Algebra.TensorProduct.tmul_mul_tmul, map_mul, fstR₁_mul, sndR₁_mul]
      have h00 : mkR₂ (fstR₁ r₁) 0 * mkR₂ (fstR₁ r₂) 0 = mkR₂ (fstR₁ r₁ * fstR₁ r₂) 0 := by
        rw [mkR₂_mul]; simp
      have h01 : mkR₂ (fstR₁ r₁) 0 * mkR₂ 0 (mulXIdeal (sndR₁ r₂)) =
          mkR₂ 0 (mulXIdeal (fstR₁ r₁ * sndR₁ r₂)) := by
        rw [mkR₂_mul, mul_zero, zero_smul, add_zero, mulXIdeal_smul]
      have h10 : mkR₂ 0 (mulXIdeal (sndR₁ r₁)) * mkR₂ (fstR₁ r₂) 0 =
          mkR₂ 0 (mulXIdeal (fstR₁ r₂ * sndR₁ r₁)) := by
        rw [mkR₂_mul, zero_mul, smul_zero, zero_add, mulXIdeal_smul]
      have h11 : mkR₂ 0 (mulXIdeal (sndR₁ r₁)) * mkR₂ 0 (mulXIdeal (sndR₁ r₂)) = 0 := by
        rw [mkR₂_mul, mul_zero, zero_smul, zero_smul, add_zero, mkR₂_zero]
      have hsum : mkR₂ 0 (mulXIdeal (fstR₁ r₁ * sndR₁ r₂ + fstR₁ r₂ * sndR₁ r₁)) =
          mkR₂ 0 (mulXIdeal (fstR₁ r₁ * sndR₁ r₂)) +
          mkR₂ 0 (mulXIdeal (fstR₁ r₂ * sndR₁ r₁)) := by
        rw [mulXIdeal_add, mkR₂_add, add_zero]
      rw [h00, h01, h10, h11, TensorProduct.tmul_zero, add_zero, hsum, TensorProduct.tmul_add]
      have hm1 : eT t₁ * (eT t₂ * u₂) = eT t₁ * eT t₂ * u₂ := (mul_assoc _ _ _).symm
      have hm2 : eT t₁ * u₂ * eT t₂ = eT t₁ * eT t₂ * u₂ := by ring
      rw [hm1, hm2]
      abel
    | add y₁ y₂ ih₁ ih₂ =>
      rw [mul_add, map_add, ih₁, ih₂, map_add, mul_add]
  | add x₁ x₂ ih₁ ih₂ =>
    rw [add_mul, map_add, ih₁, ih₂, map_add, add_mul]

private lemma bwdLinA_mul (eT : T₁ ≃+* T₂)
    (heT : ∀ a : R₁.degZeroSubalgebra,
      eT (algebraMap R₁.degZeroSubalgebra T₁ a) = algebraMap R₂.degZeroSubalgebra T₂ (eDeg0 a))
    (x y : T₂ ⊗[R₂.degZeroSubalgebra] R₂.carrier) :
    bwdLinA eT heT (x * y) = bwdLinA eT heT x * bwdLinA eT heT y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul t₁ r₁ =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul t₂ r₂ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, bwdLinA_tmul, bwdLinA_tmul, bwdLinA_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, map_mul]
      rfl
    | add y₁ y₂ ih₁ ih₂ =>
      rw [mul_add, map_add, ih₁, ih₂, map_add, mul_add]
  | add x₁ x₂ ih₁ ih₂ =>
    rw [add_mul, map_add, ih₁, ih₂, map_add, add_mul]

private lemma fwdLinA_map_deg (eT : T₁ ≃+* T₂)
    (heT : ∀ a : R₁.degZeroSubalgebra,
      eT (algebraMap R₁.degZeroSubalgebra T₁ a) = algebraMap R₂.degZeroSubalgebra T₂ (eDeg0 a))
    (u₂ : T₂) (n : ℕ) (x : (baseChangeCDGA R₁ T₁).carrier)
    (hx : x ∈ (baseChangeCDGA R₁ T₁).deg n) :
    fwdLinA eT heT u₂ x ∈ (baseChangeCDGA R₂ T₂).deg n := by
  change x ∈ LinearMap.range ((R₁.degOverZero n).subtype.lTensor T₁) at hx
  change fwdLinA eT heT u₂ x ∈ LinearMap.range ((R₂.degOverZero n).subtype.lTensor T₂)
  rcases hx with ⟨v, rfl⟩
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul t r =>
    simp only [LinearMap.lTensor_tmul, Submodule.coe_subtype, fwdLinA_tmul]
    cases n with
    | zero =>
      have hr0 : sndR₁ r.1 = 0 := r.2
      rw [hr0, mulXIdeal_zero, mkR₂_zero, TensorProduct.tmul_zero, add_zero]
      exact ⟨eT t ⊗ₜ ⟨mkR₂ (fstR₁ r.1) 0, rfl⟩, rfl⟩
    | succ n' =>
      cases n' with
      | zero =>
        have hr0 : fstR₁ r.1 = 0 := r.2
        rw [hr0, mkR₂_zero, TensorProduct.tmul_zero]
        have hz : (0 : T₂ ⊗[R₂.degZeroSubalgebra] R₂.carrier) +
            (eT t * u₂) ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ 0 (mulXIdeal (sndR₁ r.1)) =
            (eT t * u₂) ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ 0 (mulXIdeal (sndR₁ r.1)) := zero_add _
        rw [hz]
        exact ⟨(eT t * u₂) ⊗ₜ ⟨mkR₂ 0 (mulXIdeal (sndR₁ r.1)), rfl⟩, rfl⟩
      | succ m =>
        have hr0 : r.1 = 0 := r.2
        rw [hr0]
        change eT t ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ 0 0 +
          (eT t * u₂) ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ 0 (mulXIdeal 0) ∈ _
        rw [mulXIdeal_zero, mkR₂_zero, TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero]
        exact ⟨0, rfl⟩
  | add v₁ v₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨w₁, hw₁⟩
    rcases ih₂ with ⟨w₂, hw₂⟩
    exact ⟨w₁ + w₂, by rw [map_add, map_add, map_add, hw₁, hw₂]⟩

private def fwdHomA (eT : T₁ ≃+* T₂)
    (heT : ∀ a : R₁.degZeroSubalgebra,
      eT (algebraMap R₁.degZeroSubalgebra T₁ a) = algebraMap R₂.degZeroSubalgebra T₂ (eDeg0 a))
    (u₂ : T₂) : CDGAHom (baseChangeCDGA R₁ T₁) (baseChangeCDGA R₂ T₂) :=
  { toAlgHom :=
      { toFun := fwdLinA eT heT u₂
        map_one' := by
          change fwdLinA eT heT u₂ (1 ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ 1 0) =
            1 ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ 1 0
          rw [fwdLinA_tmul, map_one]
          change 1 ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ 1 0 +
            (1 * u₂) ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ 0 (mulXIdeal 0) =
            1 ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ 1 0
          rw [mulXIdeal_zero, mkR₂_zero, TensorProduct.tmul_zero, add_zero]
        map_mul' := fwdLinA_mul eT heT u₂
        map_zero' := (fwdLinA eT heT u₂).map_zero
        map_add' := (fwdLinA eT heT u₂).map_add
        commutes' := fun c => by
          change fwdLinA eT heT u₂ ((algebraMap R₁.degZeroSubalgebra T₁ (algebraMap ℂ R₁.degZeroSubalgebra c)) ⊗ₜ[R₁.degZeroSubalgebra] (1 : R₁.carrier)) =
            (algebraMap R₂.degZeroSubalgebra T₂ (algebraMap ℂ R₂.degZeroSubalgebra c)) ⊗ₜ[R₂.degZeroSubalgebra] (1 : R₂.carrier)
          rw [fwdLinA_tmul, heT, eDeg0.commutes]
          change _ ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ 1 0 + _ ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ 0 (mulXIdeal 0) = _
          rw [mulXIdeal_zero, mkR₂_zero, TensorProduct.tmul_zero, add_zero]
          rfl }
    map_deg := fwdLinA_map_deg eT heT u₂
    map_d := fun x => by
      rw [baseChange_d_eq_zero₁, baseChange_d_eq_zero₂]
      exact (fwdLinA eT heT u₂).map_zero }

private def bwdHomA (eT : T₁ ≃+* T₂)
    (heT : ∀ a : R₁.degZeroSubalgebra,
      eT (algebraMap R₁.degZeroSubalgebra T₁ a) = algebraMap R₂.degZeroSubalgebra T₂ (eDeg0 a)) :
    CDGAHom (baseChangeCDGA R₂ T₂) (baseChangeCDGA R₁ T₁) := by
  have heT_symm : ∀ b : R₂.degZeroSubalgebra,
      eT.symm (algebraMap R₂.degZeroSubalgebra T₂ b) =
        algebraMap R₁.degZeroSubalgebra T₁ (eDeg0.symm b) := by
    intro b
    apply eT.injective
    rw [eT.apply_symm_apply, heT, AlgEquiv.apply_symm_apply]
  exact
    { toAlgHom :=
        { toFun := bwdLinA eT heT
          map_one' := by
            change bwdLinA eT heT (1 ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ 1 0) =
              1 ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ 1 0
            rw [bwdLinA_tmul, map_one]
            rfl
          map_mul' := bwdLinA_mul eT heT
          map_zero' := (bwdLinA eT heT).map_zero
          map_add' := (bwdLinA eT heT).map_add
          commutes' := fun c => by
            change bwdLinA eT heT ((algebraMap R₂.degZeroSubalgebra T₂ (algebraMap ℂ R₂.degZeroSubalgebra c)) ⊗ₜ[R₂.degZeroSubalgebra] (1 : R₂.carrier)) =
              (algebraMap R₁.degZeroSubalgebra T₁ (algebraMap ℂ R₁.degZeroSubalgebra c)) ⊗ₜ[R₁.degZeroSubalgebra] (1 : R₁.carrier)
            rw [bwdLinA_tmul, heT_symm, eDeg0.symm.commutes]
            rfl }
      map_deg := fun n y hy => by
        change y ∈ LinearMap.range ((R₂.degOverZero n).subtype.lTensor T₂) at hy
        change bwdLinA eT heT y ∈ LinearMap.range ((R₁.degOverZero n).subtype.lTensor T₁)
        rcases hy with ⟨v, rfl⟩
        induction v using TensorProduct.induction_on with
        | zero => simp
        | tmul t r =>
          simp only [LinearMap.lTensor_tmul, Submodule.coe_subtype, bwdLinA_tmul]
          cases n with
          | zero =>
            have hr0 : sndR₂ r.1 = 0 := r.2
            exact ⟨eT.symm t ⊗ₜ ⟨mkR₁ (fstR₂ r.1) (sndR₂ r.1).1, by rw [hr0]; rfl⟩, rfl⟩
          | succ n' =>
            cases n' with
            | zero =>
              have hr0 : fstR₂ r.1 = 0 := r.2
              exact ⟨eT.symm t ⊗ₜ ⟨mkR₁ (fstR₂ r.1) (sndR₂ r.1).1, hr0⟩, rfl⟩
            | succ m =>
              have hr0 : r.1 = 0 := r.2
              rw [hr0]
              change eT.symm t ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ 0 0 ∈ _
              rw [mkR₁_zero, TensorProduct.tmul_zero]
              exact ⟨0, rfl⟩
        | add v₁ v₂ ih₁ ih₂ =>
          rcases ih₁ with ⟨w₁, hw₁⟩
          rcases ih₂ with ⟨w₂, hw₂⟩
          exact ⟨w₁ + w₂, by rw [map_add, map_add, map_add, hw₁, hw₂]⟩
      map_d := fun y => by
        rw [baseChange_d_eq_zero₁, baseChange_d_eq_zero₂]
        exact (bwdLinA eT heT).map_zero }

/-- Base-change isomorphism when `xElem` becomes a unit in `T₁`. -/
private def baseChangeIsoCaseA
    (eT : T₁ ≃+* T₂)
    (heT : ∀ a : R₁.degZeroSubalgebra,
      eT (algebraMap R₁.degZeroSubalgebra T₁ a) = algebraMap R₂.degZeroSubalgebra T₂ (eDeg0 a))
    (u₁ : T₁) (hu₁ : u₁ * algebraMap R₁.degZeroSubalgebra T₁ xDeg0 = 1) :
    CDGAIso (baseChangeCDGA R₁ T₁) (baseChangeCDGA R₂ T₂) := by
  let u₂ : T₂ := eT u₁
  have hu₂ : u₂ * algebraMap R₂.degZeroSubalgebra T₂ (eDeg0 xDeg0) = 1 := by
    rw [← heT xDeg0, ← map_mul, hu₁, map_one]
  refine ⟨fwdHomA eT heT u₂, bwdHomA eT heT, ?_, ?_⟩
  · intro x
    change bwdLinA eT heT (fwdLinA eT heT u₂ x) = x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul t r =>
      rw [fwdLinA_tmul, map_add, bwdLinA_tmul, bwdLinA_tmul, eT.symm_apply_apply, map_mul,
        eT.symm_apply_apply, eT.symm_apply_apply]
      have hx_push : (t * u₁) ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ 0 (EllRing.xElem * sndR₁ r) =
          t ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ 0 (sndR₁ r) := by
        have hxs : mkR₁ 0 (EllRing.xElem * sndR₁ r) = xDeg0 • mkR₁ 0 (sndR₁ r) := by
          change mkR₁ 0 (EllRing.xElem * sndR₁ r) = mkR₁ EllRing.xElem 0 * mkR₁ 0 (sndR₁ r)
          rw [mkR₁_mul, mul_zero, zero_mul, add_zero]
        rw [hxs, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm (algebraMap _ _ xDeg0),
          mul_assoc, mul_comm u₁, mul_comm (algebraMap _ _ xDeg0) u₁, hu₁, mul_one]
      change t ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ (fstR₁ r) 0 +
        (t * u₁) ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ 0 (EllRing.xElem * sndR₁ r) =
        t ⊗ₜ[R₁.degZeroSubalgebra] r
      rw [hx_push, ← TensorProduct.tmul_add, ← mkR₁_split r]
    | add x₁ x₂ ih₁ ih₂ =>
      rw [map_add, map_add, ih₁, ih₂]
  · intro y
    change fwdLinA eT heT u₂ (bwdLinA eT heT y) = y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul t r =>
      rw [bwdLinA_tmul, fwdLinA_tmul, eT.apply_symm_apply]
      have hx_push : (t * u₂) ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ 0 (mulXIdeal (sndR₂ r).1) =
          t ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ 0 (sndR₂ r) := by
        have hxs : mkR₂ 0 (mulXIdeal (sndR₂ r).1) = (eDeg0 xDeg0) • mkR₂ 0 (sndR₂ r) := by
          change mkR₂ 0 (mulXIdeal (sndR₂ r).1) = mkR₂ EllRing.xElem 0 * mkR₂ 0 (sndR₂ r)
          rw [mkR₂_mul, mul_zero, zero_smul, add_zero]
          rfl
        rw [hxs, ← TensorProduct.smul_tmul, Algebra.smul_def,
          mul_comm (algebraMap _ _ (eDeg0 xDeg0)), mul_assoc,
          mul_comm u₂, mul_comm (algebraMap _ _ (eDeg0 xDeg0)) u₂, hu₂, mul_one]
      change t ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ (fstR₂ r) 0 +
        (t * u₂) ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ 0 (mulXIdeal (sndR₂ r).1) =
        t ⊗ₜ[R₂.degZeroSubalgebra] r
      rw [hx_push, ← TensorProduct.tmul_add, ← mkR₂_split r]
    | add y₁ y₂ ih₁ ih₂ =>
      rw [map_add, map_add, ih₁, ih₂]

/-- Forward linear map for Case B (`xElem² + 1` invertible in `T₁`). -/
private def fwdLinB
    (eT : T₁ ≃+* T₂)
    (heT : ∀ a : R₁.degZeroSubalgebra,
      eT (algebraMap R₁.degZeroSubalgebra T₁ a) = algebraMap R₂.degZeroSubalgebra T₂ (eDeg0 a)) :
    (T₁ ⊗[R₁.degZeroSubalgebra] R₁.carrier) →ₗ[R₁.degZeroSubalgebra]
      (T₂ ⊗[R₂.degZeroSubalgebra] R₂.carrier) :=
  TensorProduct.lift
    { toFun := fun t =>
        { toFun := fun x => (eT t) ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ (fstR₁ x) (mulYIdeal (sndR₁ x))
          map_add' := fun x y => by
            have h : mkR₂ (fstR₁ (x + y)) (mulYIdeal (sndR₁ (x + y))) =
                mkR₂ (fstR₁ x) (mulYIdeal (sndR₁ x)) + mkR₂ (fstR₁ y) (mulYIdeal (sndR₁ y)) := by
              rw [fstR₁_add, sndR₁_add, mulYIdeal_add, mkR₂_add]
            rw [h, TensorProduct.tmul_add]
          map_smul' := fun c x => by
            have hcs : sndR₁ c.1 = 0 := c.2
            have h1 : mkR₂ (fstR₁ (c.1 * x)) (mulYIdeal (sndR₁ (c.1 * x))) =
                (eDeg0 c) • mkR₂ (fstR₁ x) (mulYIdeal (sndR₁ x)) := by
              change mkR₂ (fstR₁ (c.1 * x)) (mulYIdeal (sndR₁ (c.1 * x))) =
                mkR₂ (fstR₁ c.1) 0 * mkR₂ (fstR₁ x) (mulYIdeal (sndR₁ x))
              rw [fstR₁_mul, sndR₁_mul, hcs, mul_zero, add_zero, mulYIdeal_smul, mkR₂_mul,
                smul_zero, add_zero]
            change (eT t) ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ (fstR₁ (c.1 * x)) (mulYIdeal (sndR₁ (c.1 * x))) =
              (eDeg0 c) • ((eT t) ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ (fstR₁ x) (mulYIdeal (sndR₁ x)))
            rw [h1, TensorProduct.tmul_smul] }
      map_add' := fun t₁ t₂ => by
        ext x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
          TensorProduct.add_tmul]
      map_smul' := fun c t => by
        ext x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply]
        change (eT (c • t)) ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ (fstR₁ x) (mulYIdeal (sndR₁ x)) =
          (eDeg0 c) • ((eT t) ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ (fstR₁ x) (mulYIdeal (sndR₁ x)))
        rw [Algebra.smul_def, map_mul, heT c, TensorProduct.smul_tmul', Algebra.smul_def] }

/-- Backward linear map for Case B (`xElem² + 1` invertible in `T₁`). -/
private def bwdLinB
    (eT : T₁ ≃+* T₂)
    (heT : ∀ a : R₁.degZeroSubalgebra,
      eT (algebraMap R₁.degZeroSubalgebra T₁ a) = algebraMap R₂.degZeroSubalgebra T₂ (eDeg0 a))
    (u₁ : T₁) :
    (T₂ ⊗[R₂.degZeroSubalgebra] R₂.carrier) →ₗ[R₂.degZeroSubalgebra]
      (T₁ ⊗[R₁.degZeroSubalgebra] R₁.carrier) := by
  have heT_symm : ∀ b : R₂.degZeroSubalgebra,
      eT.symm (algebraMap R₂.degZeroSubalgebra T₂ b) =
        algebraMap R₁.degZeroSubalgebra T₁ (eDeg0.symm b) := by
    intro b
    apply eT.injective
    rw [eT.apply_symm_apply, heT, AlgEquiv.apply_symm_apply]
  refine TensorProduct.lift
    { toFun := fun t =>
        { toFun := fun y =>
            (eT.symm t) ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ (fstR₂ y) 0 +
            (eT.symm t * u₁) ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ 0 (EllRing.divYFun (sndR₂ y))
          map_add' := fun y₁ y₂ => by
            rw [fstR₂_add, sndR₂_add, EllRing.divY_add]
            have h1 : mkR₁ (fstR₂ y₁ + fstR₂ y₂) 0 = mkR₁ (fstR₂ y₁) 0 + mkR₁ (fstR₂ y₂) 0 := by
              rw [mkR₁_add, add_zero]
            have h2 : mkR₁ 0 (EllRing.divYFun (sndR₂ y₁) + EllRing.divYFun (sndR₂ y₂)) =
                mkR₁ 0 (EllRing.divYFun (sndR₂ y₁)) + mkR₁ 0 (EllRing.divYFun (sndR₂ y₂)) := by
              rw [mkR₁_add, add_zero]
            rw [h1, h2, TensorProduct.tmul_add, TensorProduct.tmul_add]
            abel
          map_smul' := fun c y => by
            have hcs : sndR₂ c.1 = 0 := c.2
            have hsnd : sndR₂ (c.1 * y) = fstR₂ c.1 • sndR₂ y := by
              rw [sndR₂_mul, hcs, smul_zero, add_zero]
            have h1 : mkR₁ (fstR₂ (c.1 * y)) 0 = (eDeg0.symm c) • mkR₁ (fstR₂ y) 0 := by
              change mkR₁ (fstR₂ (c.1 * y)) 0 = mkR₁ (fstR₂ c.1) 0 * mkR₁ (fstR₂ y) 0
              rw [fstR₂_mul, mkR₁_mul]; simp
            have h2 : mkR₁ 0 (EllRing.divYFun (sndR₂ (c.1 * y))) =
                (eDeg0.symm c) • mkR₁ 0 (EllRing.divYFun (sndR₂ y)) := by
              change mkR₁ 0 (EllRing.divYFun (sndR₂ (c.1 * y))) =
                mkR₁ (fstR₂ c.1) 0 * mkR₁ 0 (EllRing.divYFun (sndR₂ y))
              rw [hsnd, EllRing.divY_smul, mkR₁_mul, mul_zero, zero_mul, add_zero]
            change (eT.symm t) ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ (fstR₂ (c.1 * y)) 0 +
              (eT.symm t * u₁) ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ 0 (EllRing.divYFun (sndR₂ (c.1 * y))) =
              (eDeg0.symm c) • ((eT.symm t) ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ (fstR₂ y) 0 +
                (eT.symm t * u₁) ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ 0 (EllRing.divYFun (sndR₂ y)))
            rw [h1, h2, TensorProduct.tmul_smul, TensorProduct.tmul_smul, smul_add] }
      map_add' := fun t₁ t₂ => by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, add_mul,
          TensorProduct.add_tmul]
        abel
      map_smul' := fun c t => by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply]
        change (eT.symm (c • t)) ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ (fstR₂ y) 0 +
            (eT.symm (c • t) * u₁) ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ 0 (EllRing.divYFun (sndR₂ y)) =
          (eDeg0.symm c) • ((eT.symm t) ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ (fstR₂ y) 0 +
            (eT.symm t * u₁) ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ 0 (EllRing.divYFun (sndR₂ y)))
        rw [Algebra.smul_def, map_mul, heT_symm c, smul_add, TensorProduct.smul_tmul',
          TensorProduct.smul_tmul', Algebra.smul_def, Algebra.smul_def, mul_assoc] }

private lemma fwdLinB_tmul (eT : T₁ ≃+* T₂)
    (heT : ∀ a : R₁.degZeroSubalgebra,
      eT (algebraMap R₁.degZeroSubalgebra T₁ a) = algebraMap R₂.degZeroSubalgebra T₂ (eDeg0 a))
    (t : T₁) (x : R₁.carrier) :
    fwdLinB eT heT (t ⊗ₜ[R₁.degZeroSubalgebra] x) =
      (eT t) ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ (fstR₁ x) (mulYIdeal (sndR₁ x)) := rfl

private lemma bwdLinB_tmul (eT : T₁ ≃+* T₂)
    (heT : ∀ a : R₁.degZeroSubalgebra,
      eT (algebraMap R₁.degZeroSubalgebra T₁ a) = algebraMap R₂.degZeroSubalgebra T₂ (eDeg0 a))
    (u₁ : T₁) (t : T₂) (y : R₂.carrier) :
    bwdLinB eT heT u₁ (t ⊗ₜ[R₂.degZeroSubalgebra] y) =
      (eT.symm t) ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ (fstR₂ y) 0 +
      (eT.symm t * u₁) ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ 0 (EllRing.divYFun (sndR₂ y)) := rfl

private lemma fwdLinB_mul (eT : T₁ ≃+* T₂)
    (heT : ∀ a : R₁.degZeroSubalgebra,
      eT (algebraMap R₁.degZeroSubalgebra T₁ a) = algebraMap R₂.degZeroSubalgebra T₂ (eDeg0 a))
    (x y : T₁ ⊗[R₁.degZeroSubalgebra] R₁.carrier) :
    fwdLinB eT heT (x * y) = fwdLinB eT heT x * fwdLinB eT heT y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul t₁ r₁ =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul t₂ r₂ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, fwdLinB_tmul, fwdLinB_tmul, fwdLinB_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, map_mul]
      congr 1
      rw [fstR₁_mul, sndR₁_mul, mulYIdeal_add, mulYIdeal_smul, mulYIdeal_smul, mkR₂_mul]
    | add y₁ y₂ ih₁ ih₂ =>
      rw [mul_add, map_add, ih₁, ih₂, map_add, mul_add]
  | add x₁ x₂ ih₁ ih₂ =>
    rw [add_mul, map_add, ih₁, ih₂, map_add, add_mul]

private lemma bwdLinB_mul (eT : T₁ ≃+* T₂)
    (heT : ∀ a : R₁.degZeroSubalgebra,
      eT (algebraMap R₁.degZeroSubalgebra T₁ a) = algebraMap R₂.degZeroSubalgebra T₂ (eDeg0 a))
    (u₁ : T₁) (x y : T₂ ⊗[R₂.degZeroSubalgebra] R₂.carrier) :
    bwdLinB eT heT u₁ (x * y) = bwdLinB eT heT u₁ x * bwdLinB eT heT u₁ y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul t₁ r₁ =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul t₂ r₂ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, bwdLinB_tmul, bwdLinB_tmul, bwdLinB_tmul]
      rw [add_mul, mul_add, mul_add]
      simp only [Algebra.TensorProduct.tmul_mul_tmul, map_mul, fstR₂_mul, sndR₂_mul]
      have h00 : mkR₁ (fstR₂ r₁) 0 * mkR₁ (fstR₂ r₂) 0 = mkR₁ (fstR₂ r₁ * fstR₂ r₂) 0 := by
        rw [mkR₁_mul]; simp
      have h01 : mkR₁ (fstR₂ r₁) 0 * mkR₁ 0 (EllRing.divYFun (sndR₂ r₂)) =
          mkR₁ 0 (fstR₂ r₁ * EllRing.divYFun (sndR₂ r₂)) := by
        rw [mkR₁_mul, mul_zero, zero_mul, add_zero]
      have h10 : mkR₁ 0 (EllRing.divYFun (sndR₂ r₁)) * mkR₁ (fstR₂ r₂) 0 =
          mkR₁ 0 (fstR₂ r₂ * EllRing.divYFun (sndR₂ r₁)) := by
        rw [mkR₁_mul, zero_mul, mul_zero, zero_add]
      have h11 : mkR₁ 0 (EllRing.divYFun (sndR₂ r₁)) * mkR₁ 0 (EllRing.divYFun (sndR₂ r₂)) = 0 := by
        rw [mkR₁_mul, mul_zero, zero_mul, zero_mul, add_zero, mkR₁_zero]
      have hsum : mkR₁ 0 (EllRing.divYFun (fstR₂ r₁ • sndR₂ r₂ + fstR₂ r₂ • sndR₂ r₁)) =
          mkR₁ 0 (fstR₂ r₁ * EllRing.divYFun (sndR₂ r₂)) +
          mkR₁ 0 (fstR₂ r₂ * EllRing.divYFun (sndR₂ r₁)) := by
        rw [EllRing.divY_add, EllRing.divY_smul, EllRing.divY_smul, mkR₁_add, add_zero]
      rw [h00, h01, h10, h11, TensorProduct.tmul_zero, add_zero, hsum, TensorProduct.tmul_add]
      have hm1 : eT.symm t₁ * (eT.symm t₂ * u₁) = eT.symm t₁ * eT.symm t₂ * u₁ :=
        (mul_assoc _ _ _).symm
      have hm2 : eT.symm t₁ * u₁ * eT.symm t₂ = eT.symm t₁ * eT.symm t₂ * u₁ := by ring
      rw [hm1, hm2]
      abel
    | add y₁ y₂ ih₁ ih₂ =>
      rw [mul_add, map_add, ih₁, ih₂, map_add, mul_add]
  | add x₁ x₂ ih₁ ih₂ =>
    rw [add_mul, map_add, ih₁, ih₂, map_add, add_mul]

private def fwdHomB (eT : T₁ ≃+* T₂)
    (heT : ∀ a : R₁.degZeroSubalgebra,
      eT (algebraMap R₁.degZeroSubalgebra T₁ a) = algebraMap R₂.degZeroSubalgebra T₂ (eDeg0 a)) :
    CDGAHom (baseChangeCDGA R₁ T₁) (baseChangeCDGA R₂ T₂) :=
  { toAlgHom :=
      { toFun := fwdLinB eT heT
        map_one' := by
          change fwdLinB eT heT (1 ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ 1 0) =
            1 ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ 1 0
          rw [fwdLinB_tmul, map_one]
          change 1 ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ 1 (mulYIdeal 0) =
            1 ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ 1 0
          rw [mulYIdeal_zero]
        map_mul' := fwdLinB_mul eT heT
        map_zero' := (fwdLinB eT heT).map_zero
        map_add' := (fwdLinB eT heT).map_add
        commutes' := fun c => by
          change fwdLinB eT heT ((algebraMap R₁.degZeroSubalgebra T₁ (algebraMap ℂ R₁.degZeroSubalgebra c)) ⊗ₜ[R₁.degZeroSubalgebra] (1 : R₁.carrier)) =
            (algebraMap R₂.degZeroSubalgebra T₂ (algebraMap ℂ R₂.degZeroSubalgebra c)) ⊗ₜ[R₂.degZeroSubalgebra] (1 : R₂.carrier)
          rw [fwdLinB_tmul, heT, eDeg0.commutes]
          change _ ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ 1 (mulYIdeal 0) = _
          rw [mulYIdeal_zero]
          rfl }
    map_deg := fun n x hx => by
      change x ∈ LinearMap.range ((R₁.degOverZero n).subtype.lTensor T₁) at hx
      change fwdLinB eT heT x ∈ LinearMap.range ((R₂.degOverZero n).subtype.lTensor T₂)
      rcases hx with ⟨v, rfl⟩
      induction v using TensorProduct.induction_on with
      | zero => simp
      | tmul t r =>
        simp only [LinearMap.lTensor_tmul, Submodule.coe_subtype, fwdLinB_tmul]
        cases n with
        | zero =>
          have hr0 : sndR₁ r.1 = 0 := r.2
          exact ⟨eT t ⊗ₜ ⟨mkR₂ (fstR₁ r.1) (mulYIdeal (sndR₁ r.1)), by rw [hr0, mulYIdeal_zero]; rfl⟩, rfl⟩
        | succ n' =>
          cases n' with
          | zero =>
            have hr0 : fstR₁ r.1 = 0 := r.2
            exact ⟨eT t ⊗ₜ ⟨mkR₂ (fstR₁ r.1) (mulYIdeal (sndR₁ r.1)), hr0⟩, rfl⟩
          | succ m =>
            have hr0 : r.1 = 0 := r.2
            rw [hr0]
            change eT t ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ 0 (mulYIdeal 0) ∈ _
            rw [mulYIdeal_zero, mkR₂_zero, TensorProduct.tmul_zero]
            exact ⟨0, rfl⟩
      | add v₁ v₂ ih₁ ih₂ =>
        rcases ih₁ with ⟨w₁, hw₁⟩
        rcases ih₂ with ⟨w₂, hw₂⟩
        exact ⟨w₁ + w₂, by rw [map_add, map_add, map_add, hw₁, hw₂]⟩
    map_d := fun x => by
      rw [baseChange_d_eq_zero₁, baseChange_d_eq_zero₂]
      exact (fwdLinB eT heT).map_zero }

private def bwdHomB (eT : T₁ ≃+* T₂)
    (heT : ∀ a : R₁.degZeroSubalgebra,
      eT (algebraMap R₁.degZeroSubalgebra T₁ a) = algebraMap R₂.degZeroSubalgebra T₂ (eDeg0 a))
    (u₁ : T₁) : CDGAHom (baseChangeCDGA R₂ T₂) (baseChangeCDGA R₁ T₁) := by
  have heT_symm : ∀ b : R₂.degZeroSubalgebra,
      eT.symm (algebraMap R₂.degZeroSubalgebra T₂ b) =
        algebraMap R₁.degZeroSubalgebra T₁ (eDeg0.symm b) := by
    intro b
    apply eT.injective
    rw [eT.apply_symm_apply, heT, AlgEquiv.apply_symm_apply]
  exact
    { toAlgHom :=
        { toFun := bwdLinB eT heT u₁
          map_one' := by
            change bwdLinB eT heT u₁ (1 ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ 1 0) =
              1 ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ 1 0
            rw [bwdLinB_tmul, map_one]
            change 1 ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ 1 0 +
              (1 * u₁) ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ 0 (EllRing.divYFun 0) =
              1 ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ 1 0
            rw [EllRing.divY_zero, mkR₁_zero, TensorProduct.tmul_zero, add_zero]
          map_mul' := bwdLinB_mul eT heT u₁
          map_zero' := (bwdLinB eT heT u₁).map_zero
          map_add' := (bwdLinB eT heT u₁).map_add
          commutes' := fun c => by
            change bwdLinB eT heT u₁ ((algebraMap R₂.degZeroSubalgebra T₂ (algebraMap ℂ R₂.degZeroSubalgebra c)) ⊗ₜ[R₂.degZeroSubalgebra] (1 : R₂.carrier)) =
              (algebraMap R₁.degZeroSubalgebra T₁ (algebraMap ℂ R₁.degZeroSubalgebra c)) ⊗ₜ[R₁.degZeroSubalgebra] (1 : R₁.carrier)
            rw [bwdLinB_tmul, heT_symm, eDeg0.symm.commutes]
            change _ ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ 1 0 + _ ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ 0 (EllRing.divYFun 0) = _
            rw [EllRing.divY_zero, mkR₁_zero, TensorProduct.tmul_zero, add_zero]
            rfl }
      map_deg := fun n y hy => by
        change y ∈ LinearMap.range ((R₂.degOverZero n).subtype.lTensor T₂) at hy
        change bwdLinB eT heT u₁ y ∈ LinearMap.range ((R₁.degOverZero n).subtype.lTensor T₁)
        rcases hy with ⟨v, rfl⟩
        induction v using TensorProduct.induction_on with
        | zero => simp
        | tmul t r =>
          simp only [LinearMap.lTensor_tmul, Submodule.coe_subtype, bwdLinB_tmul]
          cases n with
          | zero =>
            have hr0 : sndR₂ r.1 = 0 := r.2
            rw [hr0, EllRing.divY_zero, mkR₁_zero, TensorProduct.tmul_zero, add_zero]
            exact ⟨eT.symm t ⊗ₜ ⟨mkR₁ (fstR₂ r.1) 0, rfl⟩, rfl⟩
          | succ n' =>
            cases n' with
            | zero =>
              have hr0 : fstR₂ r.1 = 0 := r.2
              rw [hr0, mkR₁_zero, TensorProduct.tmul_zero]
              have hz : (0 : T₁ ⊗[R₁.degZeroSubalgebra] R₁.carrier) +
                  (eT.symm t * u₁) ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ 0 (EllRing.divYFun (sndR₂ r.1)) =
                  (eT.symm t * u₁) ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ 0 (EllRing.divYFun (sndR₂ r.1)) := zero_add _
              rw [hz]
              exact ⟨(eT.symm t * u₁) ⊗ₜ ⟨mkR₁ 0 (EllRing.divYFun (sndR₂ r.1)), rfl⟩, rfl⟩
            | succ m =>
              have hr0 : r.1 = 0 := r.2
              rw [hr0]
              change eT.symm t ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ 0 0 +
                (eT.symm t * u₁) ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ 0 (EllRing.divYFun 0) ∈ _
              rw [EllRing.divY_zero, mkR₁_zero, TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero]
              exact ⟨0, rfl⟩
        | add v₁ v₂ ih₁ ih₂ =>
          rcases ih₁ with ⟨w₁, hw₁⟩
          rcases ih₂ with ⟨w₂, hw₂⟩
          exact ⟨w₁ + w₂, by rw [map_add, map_add, map_add, hw₁, hw₂]⟩
      map_d := fun y => by
        rw [baseChange_d_eq_zero₁, baseChange_d_eq_zero₂]
        exact (bwdLinB eT heT u₁).map_zero }

/-- Base-change isomorphism when `xElem² + 1` becomes a unit in `T₁`. -/
private def baseChangeIsoCaseB
    (eT : T₁ ≃+* T₂)
    (heT : ∀ a : R₁.degZeroSubalgebra,
      eT (algebraMap R₁.degZeroSubalgebra T₁ a) = algebraMap R₂.degZeroSubalgebra T₂ (eDeg0 a))
    (u₁ : T₁) (hu₁ : u₁ * algebraMap R₁.degZeroSubalgebra T₁ x2p1Deg0 = 1) :
    CDGAIso (baseChangeCDGA R₁ T₁) (baseChangeCDGA R₂ T₂) := by
  let u₂ : T₂ := eT u₁
  have hu₂ : u₂ * algebraMap R₂.degZeroSubalgebra T₂ (eDeg0 x2p1Deg0) = 1 := by
    rw [← heT x2p1Deg0, ← map_mul, hu₁, map_one]
  refine ⟨fwdHomB eT heT, bwdHomB eT heT u₁, ?_, ?_⟩
  · intro x
    change bwdLinB eT heT u₁ (fwdLinB eT heT x) = x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul t r =>
      rw [fwdLinB_tmul, bwdLinB_tmul, eT.symm_apply_apply]
      change t ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ (fstR₁ r) 0 +
        (t * u₁) ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ 0 (EllRing.divYFun (mulYIdeal (sndR₁ r))) =
        t ⊗ₜ[R₁.degZeroSubalgebra] r
      rw [mulYIdeal, EllRing.divY_mul_yElem]
      have hx_push : (t * u₁) ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ 0 (EllRing.x2p1Elem * sndR₁ r) =
          t ⊗ₜ[R₁.degZeroSubalgebra] mkR₁ 0 (sndR₁ r) := by
        have hxs : mkR₁ 0 (EllRing.x2p1Elem * sndR₁ r) = x2p1Deg0 • mkR₁ 0 (sndR₁ r) := by
          change mkR₁ 0 (EllRing.x2p1Elem * sndR₁ r) = mkR₁ EllRing.x2p1Elem 0 * mkR₁ 0 (sndR₁ r)
          rw [mkR₁_mul, mul_zero, zero_mul, add_zero]
        rw [hxs, ← TensorProduct.smul_tmul, Algebra.smul_def,
          mul_comm (algebraMap _ _ x2p1Deg0), mul_assoc,
          mul_comm u₁, mul_comm (algebraMap _ _ x2p1Deg0) u₁, hu₁, mul_one]
      rw [hx_push, ← TensorProduct.tmul_add, ← mkR₁_split r]
    | add x₁ x₂ ih₁ ih₂ =>
      rw [map_add, map_add, ih₁, ih₂]
  · intro y
    change fwdLinB eT heT (bwdLinB eT heT u₁ y) = y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul t r =>
      rw [bwdLinB_tmul, map_add, fwdLinB_tmul, fwdLinB_tmul, eT.apply_symm_apply, map_mul,
        eT.apply_symm_apply]
      change t ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ (fstR₂ r) (mulYIdeal 0) +
        (t * u₂) ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ 0 (mulYIdeal (EllRing.divYFun (sndR₂ r))) =
        t ⊗ₜ[R₂.degZeroSubalgebra] r
      rw [mulYIdeal_zero]
      have hx_push : (t * u₂) ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ 0 (mulYIdeal (EllRing.divYFun (sndR₂ r))) =
          t ⊗ₜ[R₂.degZeroSubalgebra] mkR₂ 0 (sndR₂ r) := by
        have hxs : mkR₂ 0 (mulYIdeal (EllRing.divYFun (sndR₂ r))) =
            (eDeg0 x2p1Deg0) • mkR₂ 0 (sndR₂ r) := by
          change mkR₂ 0 (mulYIdeal (EllRing.divYFun (sndR₂ r))) =
            mkR₂ EllRing.x2p1Elem 0 * mkR₂ 0 (sndR₂ r)
          rw [mkR₂_mul, mul_zero, zero_smul, add_zero]
          congr 1
          exact Subtype.ext (EllRing.yElem_mul_divY (sndR₂ r))
        rw [hxs, ← TensorProduct.smul_tmul, Algebra.smul_def,
          mul_comm (algebraMap _ _ (eDeg0 x2p1Deg0)), mul_assoc,
          mul_comm u₂, mul_comm (algebraMap _ _ (eDeg0 x2p1Deg0)) u₂, hu₂, mul_one]
      rw [hx_push, ← TensorProduct.tmul_add, ← mkR₂_split r]
    | add y₁ y₂ ih₁ ih₂ =>
      rw [map_add, map_add, ih₁, ih₂]

private lemma baseChangeIso_of_unit
    (eT : T₁ ≃+* T₂)
    (heT : ∀ a : R₁.degZeroSubalgebra,
      eT (algebraMap R₁.degZeroSubalgebra T₁ a) = algebraMap R₂.degZeroSubalgebra T₂ (eDeg0 a))
    (hu : IsUnit (algebraMap R₁.degZeroSubalgebra T₁ xDeg0) ∨
      IsUnit (algebraMap R₁.degZeroSubalgebra T₁ x2p1Deg0)) :
    Nonempty (CDGAIso (baseChangeCDGA R₁ T₁) (baseChangeCDGA R₂ T₂)) := by
  rcases hu with ⟨u, hu⟩ | ⟨u, hu⟩
  · refine ⟨baseChangeIsoCaseA eT heT (u⁻¹ : T₁ˣ) ?_⟩
    rw [← hu]
    exact Units.inv_mul u
  · refine ⟨baseChangeIsoCaseB eT heT (u⁻¹ : T₁ˣ) ?_⟩
    rw [← hu]
    exact Units.inv_mul u

end BaseChangeIso

/-! ## Section 6: Parts (2), (3), (4) — Zariski opens, stalks, and infinitesimal neighborhoods -/

private lemma part2_zariski_cover :
    ∃ f₁ f₂ : R₁.degZeroSubalgebra,
      Ideal.span ({f₁, f₂} : Set R₁.degZeroSubalgebra) = ⊤ ∧
      Nonempty (CDGAIso
        (baseChangeCDGA R₁ (Localization.Away f₁))
        (baseChangeCDGA R₂ (Localization.Away (eDeg0 f₁)))) ∧
      Nonempty (CDGAIso
        (baseChangeCDGA R₁ (Localization.Away f₂))
        (baseChangeCDGA R₂ (Localization.Away (eDeg0 f₂)))) := by
  refine ⟨xDeg0, x2p1Deg0, span_xDeg0_x2p1Deg0, ?_, ?_⟩
  · let hsub : (Submonoid.powers xDeg0).map eDeg0.toRingEquiv.toMonoidHom =
        Submonoid.powers (eDeg0 xDeg0) := by
      ext y
      simp only [Submonoid.mem_map, Submonoid.mem_powers_iff]
      constructor
      · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
        exact ⟨n, (map_pow eDeg0 xDeg0 n).symm⟩
      · rintro ⟨n, rfl⟩
        exact ⟨xDeg0 ^ n, ⟨n, rfl⟩, map_pow eDeg0 xDeg0 n⟩
    let eT : Localization.Away xDeg0 ≃+* Localization.Away (eDeg0 xDeg0) :=
      IsLocalization.ringEquivOfRingEquiv (Localization.Away xDeg0)
        (Localization.Away (eDeg0 xDeg0)) eDeg0.toRingEquiv hsub
    refine baseChangeIso_of_unit eT (fun a => ?_) (Or.inl (IsLocalization.Away.algebraMap_isUnit xDeg0))
    exact IsLocalization.ringEquivOfRingEquiv_eq hsub a
  · let hsub : (Submonoid.powers x2p1Deg0).map eDeg0.toRingEquiv.toMonoidHom =
        Submonoid.powers (eDeg0 x2p1Deg0) := by
      ext y
      simp only [Submonoid.mem_map, Submonoid.mem_powers_iff]
      constructor
      · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
        exact ⟨n, (map_pow eDeg0 x2p1Deg0 n).symm⟩
      · rintro ⟨n, rfl⟩
        exact ⟨x2p1Deg0 ^ n, ⟨n, rfl⟩, map_pow eDeg0 x2p1Deg0 n⟩
    let eT : Localization.Away x2p1Deg0 ≃+* Localization.Away (eDeg0 x2p1Deg0) :=
      IsLocalization.ringEquivOfRingEquiv (Localization.Away x2p1Deg0)
        (Localization.Away (eDeg0 x2p1Deg0)) eDeg0.toRingEquiv hsub
    refine baseChangeIso_of_unit eT (fun a => ?_) (Or.inr (IsLocalization.Away.algebraMap_isUnit x2p1Deg0))
    exact IsLocalization.ringEquivOfRingEquiv_eq hsub a

private lemma not_both_mem_proper_ideal {I : Ideal R₁.degZeroSubalgebra} (hI : I ≠ ⊤) :
    xDeg0 ∉ I ∨ x2p1Deg0 ∉ I := by
  by_contra h
  push Not at h
  have hle : Ideal.span ({xDeg0, x2p1Deg0} : Set R₁.degZeroSubalgebra) ≤ I := by
    rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · exact h.1
    · exact h.2
  rw [span_xDeg0_x2p1Deg0] at hle
  exact hI (top_unique hle)

private lemma part3_stalks :
    ∀ (p : Ideal R₁.degZeroSubalgebra) [p.IsPrime],
      letI : (Ideal.comap eDeg0.symm.toRingHom p).IsPrime :=
        Ideal.IsPrime.comap eDeg0.symm.toRingHom
      Nonempty (CDGAIso
        (baseChangeCDGA R₁ (Localization.AtPrime p))
        (baseChangeCDGA R₂ (Localization.AtPrime (Ideal.comap eDeg0.symm.toRingHom p)))) := by
  intro p hp
  let : (Ideal.comap eDeg0.symm.toRingHom p).IsPrime :=
    Ideal.IsPrime.comap eDeg0.symm.toRingHom
  let hsub : p.primeCompl.map eDeg0.toRingEquiv.toMonoidHom =
      (Ideal.comap eDeg0.symm.toRingHom p).primeCompl := by
    ext y
    simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff, Ideal.mem_comap]
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa using ha
    · intro hy
      refine ⟨eDeg0.symm y, hy, eDeg0.apply_symm_apply y⟩
  let eT : Localization.AtPrime p ≃+* Localization.AtPrime (Ideal.comap eDeg0.symm.toRingHom p) :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime p)
      (Localization.AtPrime (Ideal.comap eDeg0.symm.toRingHom p)) eDeg0.toRingEquiv hsub
  refine baseChangeIso_of_unit eT (fun a => IsLocalization.ringEquivOfRingEquiv_eq hsub a) ?_
  rcases not_both_mem_proper_ideal hp.ne_top with hx | hx2
  · exact Or.inl (IsLocalization.map_units (Localization.AtPrime p) (⟨xDeg0, hx⟩ : p.primeCompl))
  · exact Or.inr (IsLocalization.map_units (Localization.AtPrime p) (⟨x2p1Deg0, hx2⟩ : p.primeCompl))

private lemma isUnit_of_one_sub_nilpotent {R : Type} [CommRing R] {z : R} (hz : IsNilpotent z) :
    IsUnit (1 - z) := by
  rcases hz with ⟨n, hn⟩
  have h := geom_sum_mul z n
  have h' : (1 - z) * (∑ i ∈ Finset.range n, z ^ i) = 1 := by
    calc (1 - z) * (∑ i ∈ Finset.range n, z ^ i)
        = -((∑ i ∈ Finset.range n, z ^ i) * (z - 1)) := by ring
      _ = -(z ^ n - 1) := by rw [h]
      _ = 1 - z ^ n := by ring
      _ = 1 := by rw [hn, sub_zero]
  exact ⟨Units.mkOfMulEqOne (1 - z) (∑ i ∈ Finset.range n, z ^ i) h', rfl⟩

private lemma part4_infinitesimal :
    ∀ (m : Ideal R₁.degZeroSubalgebra) [m.IsMaximal] (n : ℕ),
      Nonempty (CDGAIso
        (baseChangeCDGA R₁ (R₁.degZeroSubalgebra ⧸ (m ^ n)))
        (baseChangeCDGA R₂
          (R₂.degZeroSubalgebra ⧸ ((Ideal.comap eDeg0.symm.toRingHom m) ^ n)))) := by
  intro m hm n
  have hmap_m : Ideal.map eDeg0.toRingEquiv.toRingHom m = Ideal.comap eDeg0.symm.toRingHom m := by
    ext y
    rw [Ideal.mem_map_iff_of_surjective eDeg0.toRingEquiv.toRingHom eDeg0.surjective, Ideal.mem_comap]
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa using ha
    · intro hy
      exact ⟨eDeg0.symm y, hy, eDeg0.apply_symm_apply y⟩
  have hmap_pow : (Ideal.comap eDeg0.symm.toRingHom m) ^ n =
      Ideal.map eDeg0.toRingEquiv.toRingHom (m ^ n) := by
    rw [Ideal.map_pow, hmap_m]
  let eT : (R₁.degZeroSubalgebra ⧸ (m ^ n)) ≃+*
      (R₂.degZeroSubalgebra ⧸ ((Ideal.comap eDeg0.symm.toRingHom m) ^ n)) :=
    Ideal.quotientEquiv (m ^ n) ((Ideal.comap eDeg0.symm.toRingHom m) ^ n) eDeg0.toRingEquiv hmap_pow
  have hunit_of_not_mem : ∀ f : R₁.degZeroSubalgebra, f ∉ m →
      IsUnit (algebraMap R₁.degZeroSubalgebra (R₁.degZeroSubalgebra ⧸ (m ^ n)) f) := by
    intro f hf
    have htop : m ⊔ Ideal.span {f} = ⊤ := by
      by_contra hne
      have heq : m = m ⊔ Ideal.span {f} := hm.eq_of_le hne le_sup_left
      have hfm : f ∈ m := by
        rw [heq]
        exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton f))
      exact hf hfm
    have h1 : (1 : R₁.degZeroSubalgebra) ∈ m ⊔ Ideal.span {f} := by
      rw [htop]; trivial
    rw [Submodule.mem_sup] at h1
    rcases h1 with ⟨z, hz, w, hw, hzw⟩
    rw [Ideal.mem_span_singleton] at hw
    rcases hw with ⟨r, rfl⟩
    have hquot : algebraMap R₁.degZeroSubalgebra (R₁.degZeroSubalgebra ⧸ (m ^ n)) (f * r) =
        1 - algebraMap R₁.degZeroSubalgebra (R₁.degZeroSubalgebra ⧸ (m ^ n)) z := by
      have hfr : f * r = 1 - z := eq_sub_of_add_eq' hzw
      rw [hfr, map_sub, map_one]
    have hnil : IsNilpotent (algebraMap R₁.degZeroSubalgebra (R₁.degZeroSubalgebra ⧸ (m ^ n)) z) := by
      refine ⟨n, ?_⟩
      rw [← map_pow]
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.pow_mem_pow hz n)
    have hu : IsUnit (algebraMap R₁.degZeroSubalgebra (R₁.degZeroSubalgebra ⧸ (m ^ n)) f *
        algebraMap R₁.degZeroSubalgebra (R₁.degZeroSubalgebra ⧸ (m ^ n)) r) := by
      rw [← map_mul, hquot]
      exact isUnit_of_one_sub_nilpotent hnil
    exact isUnit_of_mul_isUnit_left hu
  refine baseChangeIso_of_unit eT (fun a => ?_) ?_
  · exact Ideal.quotientEquiv_mk (m ^ n) ((Ideal.comap eDeg0.symm.toRingHom m) ^ n)
      eDeg0.toRingEquiv hmap_pow a
  · rcases not_both_mem_proper_ideal hm.ne_top with hx | hx2
    · exact Or.inl (hunit_of_not_mem xDeg0 hx)
    · exact Or.inr (hunit_of_not_mem x2p1Deg0 hx2)

/-! ## Section 7: Part (5) — Formal neighborhood functor at every geometric point -/

private lemma isUnit_of_surj_nil_ker {R Ω : Type} [CommRing R] [Field Ω]
    (ψ : R →+* Ω) (hsurj : Function.Surjective ψ)
    (hnil : ∀ b ∈ RingHom.ker ψ, IsNilpotent b) {b : R} (hb : ψ b ≠ 0) :
    IsUnit b := by
  obtain ⟨c, hc⟩ := hsurj (ψ b)⁻¹
  have hker : 1 - c * b ∈ RingHom.ker ψ := by
    rw [RingHom.mem_ker, map_sub, map_one, map_mul, hc, inv_mul_cancel₀ hb, sub_self]
  have hu : IsUnit (c * b) := by
    have h := isUnit_of_one_sub_nilpotent (hnil _ hker)
    simpa [sub_sub_cancel] using h
  exact isUnit_of_mul_isUnit_right hu

private lemma unit_inv_mul_eq_one {R : Type} [CommRing R] {a : R} (h : IsUnit a) :
    (h.unit⁻¹ : Rˣ).1 * a = 1 := by
  have h1 : (h.unit⁻¹ : Rˣ).1 * (h.unit : Rˣ).1 = 1 := Units.inv_mul h.unit
  rwa [h.unit_spec] at h1

private lemma unit_inv_mul_val {B : ConnectiveCDGA ℂ} {a : B.degZeroSubalgebra} (h : IsUnit a) :
    ((h.unit⁻¹ : B.degZeroSubalgebraˣ) : B.degZeroSubalgebra).1 * a.1 = 1 :=
  congrArg Subtype.val (unit_inv_mul_eq_one h)

private lemma unit_inv_map_degZero {B B' : ConnectiveCDGA ℂ} (g : CDGAHom B B')
    {a : B.degZeroSubalgebra} (hB : IsUnit a) (hB' : IsUnit (g.degZeroMap a)) :
    ((hB'.unit⁻¹ : B'.degZeroSubalgebraˣ) : B'.degZeroSubalgebra) =
      g.degZeroMap ((hB.unit⁻¹ : B.degZeroSubalgebraˣ) : B.degZeroSubalgebra) := by
  have h1 : g.degZeroMap ((hB.unit⁻¹ : B.degZeroSubalgebraˣ) : B.degZeroSubalgebra) *
      g.degZeroMap a = 1 := by
    rw [← map_mul, unit_inv_mul_eq_one hB, map_one]
  have h2 : ((hB'.unit⁻¹ : B'.degZeroSubalgebraˣ) : B'.degZeroSubalgebra) *
      g.degZeroMap a = 1 := unit_inv_mul_eq_one hB'
  calc ((hB'.unit⁻¹ : B'.degZeroSubalgebraˣ) : B'.degZeroSubalgebra)
      = ((hB'.unit⁻¹ : B'.degZeroSubalgebraˣ) : B'.degZeroSubalgebra) * 1 := (mul_one _).symm
    _ = ((hB'.unit⁻¹ : B'.degZeroSubalgebraˣ) : B'.degZeroSubalgebra) *
          (g.degZeroMap a *
            g.degZeroMap ((hB.unit⁻¹ : B.degZeroSubalgebraˣ) : B.degZeroSubalgebra)) := by
        rw [mul_comm (g.degZeroMap a), h1]
    _ = (((hB'.unit⁻¹ : B'.degZeroSubalgebraˣ) : B'.degZeroSubalgebra) * g.degZeroMap a) *
          g.degZeroMap ((hB.unit⁻¹ : B.degZeroSubalgebraˣ) : B.degZeroSubalgebra) :=
        (mul_assoc _ _ _).symm
    _ = g.degZeroMap ((hB.unit⁻¹ : B.degZeroSubalgebraˣ) : B.degZeroSubalgebra) := by
        rw [h2, one_mul]

private lemma part5_formal_nbhd_caseA
    (Ω : Type) [Field Ω] [Algebra ℂ Ω]
    (x : R₁.H0Ring →ₐ[ℂ] Ω) (hx_ne : x (R₁.h0Mk xDeg0) ≠ 0) :
    let x' : R₂.H0Ring →ₐ[ℂ] Ω := x.comp e₀.symm.toAlgHom
    ∃ (eFormal : ∀ (B : ConnectiveCDGA ℂ) (ψ : B.degZeroSubalgebra →ₐ[ℂ] Ω),
        Function.Surjective ψ →
        (∀ b ∈ RingHom.ker ψ.toRingHom, IsNilpotent b) →
        FormalPoints R₁ x B ψ ≃ FormalPoints R₂ x' B ψ),
      ∀ (B B' : ConnectiveCDGA ℂ)
        (ψ : B.degZeroSubalgebra →ₐ[ℂ] Ω) (ψ' : B'.degZeroSubalgebra →ₐ[ℂ] Ω)
        (hsurj : Function.Surjective ψ)
        (hsurj' : Function.Surjective ψ')
        (hψ : ∀ b ∈ RingHom.ker ψ.toRingHom, IsNilpotent b)
        (hψ' : ∀ b ∈ RingHom.ker ψ'.toRingHom, IsNilpotent b)
        (g : CDGAHom B B')
        (hg : ∀ b : B.degZeroSubalgebra, ψ' (g.degZeroMap b) = ψ b)
        (p : FormalPoints R₁ x B ψ),
        (eFormal B' ψ' hsurj' hψ' (FormalPoints.map g hg p)).1 =
          g.comp (eFormal B ψ hsurj hψ p).1 := by
  dsimp only
  · -- Case A: `x` does not vanish on `xElem`.
    let fwd : ∀ (B : ConnectiveCDGA ℂ) (ψ : B.degZeroSubalgebra →ₐ[ℂ] Ω),
        Function.Surjective ψ →
        (∀ b ∈ RingHom.ker ψ.toRingHom, IsNilpotent b) →
        FormalPoints R₁ x B ψ → FormalPoints R₂ (x.comp e₀.symm.toAlgHom) B ψ :=
      fun B ψ _ _ ⟨φ, hφ⟩ =>
        ⟨{ toAlgHom :=
            { toFun := fun y => φ.toAlgHom (mkR₁ (fstR₂ y) (sndR₂ y).1)
              map_one' := φ.toAlgHom.map_one
              map_mul' := fun y₁ y₂ => by
                have h : mkR₁ (fstR₂ (y₁ * y₂)) (sndR₂ (y₁ * y₂)).1 =
                    mkR₁ (fstR₂ y₁) (sndR₂ y₁).1 * mkR₁ (fstR₂ y₂) (sndR₂ y₂).1 := rfl
                rw [h, map_mul]
              map_zero' := φ.toAlgHom.map_zero
              map_add' := fun y₁ y₂ => by
                have h : mkR₁ (fstR₂ (y₁ + y₂)) (sndR₂ (y₁ + y₂)).1 =
                    mkR₁ (fstR₂ y₁) (sndR₂ y₁).1 + mkR₁ (fstR₂ y₂) (sndR₂ y₂).1 := rfl
                rw [h, map_add]
              commutes' := fun c => φ.toAlgHom.commutes c }
           map_deg := fun n y hy => by
             cases n with
             | zero =>
               have hy0 : sndR₂ y = 0 := hy
               exact φ.map_deg 0 (mkR₁ (fstR₂ y) (sndR₂ y).1) (by rw [hy0]; rfl)
             | succ n' =>
               cases n' with
               | zero =>
                 have hy0 : fstR₂ y = 0 := hy
                 exact φ.map_deg 1 (mkR₁ (fstR₂ y) (sndR₂ y).1) hy0
               | succ m =>
                 have hy0 : y = 0 := hy
                 have h0 : mkR₁ (fstR₂ y) (sndR₂ y).1 = 0 := by rw [hy0]; rfl
                 change φ.toAlgHom (mkR₁ (fstR₂ y) (sndR₂ y).1) ∈ B.deg (m + 2)
                 rw [h0, map_zero]
                 exact (B.deg (m + 2)).zero_mem
           map_d := fun y => by
             change φ.toAlgHom 0 = B.d (φ.toAlgHom (mkR₁ (fstR₂ y) (sndR₂ y).1))
             rw [← φ.map_d]
             rfl },
         fun a => by
           have ha0 : sndR₂ a.1 = 0 := a.2
           have ha : φ.degZeroMap (eDeg0.symm a) =
               ⟨φ.toAlgHom (mkR₁ (fstR₂ a.1) (sndR₂ a.1).1),
                 φ.map_deg 0 (mkR₁ (fstR₂ a.1) (sndR₂ a.1).1) (by rw [ha0]; rfl)⟩ :=
             Subtype.ext (congrArg φ.toAlgHom (R₁_ext rfl (by rw [ha0]; rfl)))
           change ψ ⟨φ.toAlgHom (mkR₁ (fstR₂ a.1) (sndR₂ a.1).1), _⟩ = x (e₀.symm (R₂.h0Mk a))
           rw [← ha, hφ (eDeg0.symm a)]
           rfl⟩
    let bwd : ∀ (B : ConnectiveCDGA ℂ) (ψ : B.degZeroSubalgebra →ₐ[ℂ] Ω),
        Function.Surjective ψ →
        (∀ b ∈ RingHom.ker ψ.toRingHom, IsNilpotent b) →
        FormalPoints R₂ (x.comp e₀.symm.toAlgHom) B ψ → FormalPoints R₁ x B ψ :=
      fun B ψ hsurj hnil ⟨φ, hφ⟩ => by
        have hunit : IsUnit (φ.degZeroMap (eDeg0 xDeg0)) := by
          apply isUnit_of_surj_nil_ker ψ.toRingHom hsurj hnil
          change ψ (φ.degZeroMap (eDeg0 xDeg0)) ≠ 0
          rw [hφ (eDeg0 xDeg0)]
          change x (e₀.symm (R₂.h0Mk (eDeg0 xDeg0))) ≠ 0
          rw [← e₀_h0Mk, AlgEquiv.symm_apply_apply]
          exact hx_ne
        let u : B.degZeroSubalgebra := (hunit.unit⁻¹ : B.degZeroSubalgebraˣ)
        let F : CDGAHom R₁ B :=
          { toAlgHom :=
            { toFun := fun y =>
                φ.toAlgHom (mkR₂ (fstR₁ y) 0) + u.1 * φ.toAlgHom (mkR₂ 0 (mulXIdeal (sndR₁ y)))
              map_one' := by
                change φ.toAlgHom (mkR₂ 1 0) + u.1 * φ.toAlgHom (mkR₂ 0 (mulXIdeal 0)) = 1
                rw [mkR₂_one, mulXIdeal_zero, mkR₂_zero, map_zero, mul_zero, add_zero, map_one]
              map_mul' := fun y₁ y₂ => by
                rw [fstR₁_mul, sndR₁_mul]
                have h00 : mkR₂ (fstR₁ y₁ * fstR₁ y₂) 0 = mkR₂ (fstR₁ y₁) 0 * mkR₂ (fstR₁ y₂) 0 := by
                  rw [mkR₂_mul]; simp
                have h01 : mkR₂ 0 (mulXIdeal (fstR₁ y₁ * sndR₁ y₂)) =
                    mkR₂ (fstR₁ y₁) 0 * mkR₂ 0 (mulXIdeal (sndR₁ y₂)) := by
                  rw [mkR₂_mul, mul_zero, zero_smul, add_zero, mulXIdeal_smul]
                have h10 : mkR₂ 0 (mulXIdeal (fstR₁ y₂ * sndR₁ y₁)) =
                    mkR₂ 0 (mulXIdeal (sndR₁ y₁)) * mkR₂ (fstR₁ y₂) 0 := by
                  rw [mkR₂_mul, zero_mul, smul_zero, zero_add, mulXIdeal_smul]
                have h11 : mkR₂ 0 (mulXIdeal (sndR₁ y₁)) * mkR₂ 0 (mulXIdeal (sndR₁ y₂)) = 0 := by
                  rw [mkR₂_mul, mul_zero, zero_smul, zero_smul, add_zero, mkR₂_zero]
                have hsum : mkR₂ 0 (mulXIdeal (fstR₁ y₁ * sndR₁ y₂ + fstR₁ y₂ * sndR₁ y₁)) =
                    mkR₂ 0 (mulXIdeal (fstR₁ y₁ * sndR₁ y₂)) +
                    mkR₂ 0 (mulXIdeal (fstR₁ y₂ * sndR₁ y₁)) := by
                  rw [mulXIdeal_add, mkR₂_add, add_zero]
                rw [h00, hsum, map_add, map_mul, mul_add, h01, h10, map_mul, map_mul]
                rw [add_mul, mul_add, mul_add]
                have hcomm1 : φ.toAlgHom (mkR₂ (fstR₁ y₁) 0) * (u.1 * φ.toAlgHom (mkR₂ 0 (mulXIdeal (sndR₁ y₂)))) =
                    u.1 * (φ.toAlgHom (mkR₂ (fstR₁ y₁) 0) * φ.toAlgHom (mkR₂ 0 (mulXIdeal (sndR₁ y₂)))) := by
                  rw [← mul_assoc, ← degZero_comm u (φ.toAlgHom (mkR₂ (fstR₁ y₁) 0)), mul_assoc]
                have hcomm2 : u.1 * φ.toAlgHom (mkR₂ 0 (mulXIdeal (sndR₁ y₁))) *
                    (u.1 * φ.toAlgHom (mkR₂ 0 (mulXIdeal (sndR₁ y₂)))) = 0 := by
                  rw [mul_assoc, ← mul_assoc (φ.toAlgHom _), ← degZero_comm u (φ.toAlgHom _),
                    mul_assoc u.1, ← map_mul, h11, map_zero, mul_zero, mul_zero]
                rw [hcomm1, hcomm2, add_zero, mul_assoc]
                abel
              map_zero' := by
                change φ.toAlgHom (mkR₂ 0 0) + u.1 * φ.toAlgHom (mkR₂ 0 (mulXIdeal 0)) = 0
                rw [mulXIdeal_zero, mkR₂_zero, map_zero, mul_zero, add_zero]
              map_add' := fun y₁ y₂ => by
                rw [fstR₁_add, sndR₁_add, mulXIdeal_add]
                have h1 : mkR₂ (fstR₁ y₁ + fstR₁ y₂) 0 = mkR₂ (fstR₁ y₁) 0 + mkR₂ (fstR₁ y₂) 0 := by
                  rw [mkR₂_add, add_zero]
                have h2 : mkR₂ 0 (mulXIdeal (sndR₁ y₁) + mulXIdeal (sndR₁ y₂)) =
                    mkR₂ 0 (mulXIdeal (sndR₁ y₁)) + mkR₂ 0 (mulXIdeal (sndR₁ y₂)) := by
                  rw [mkR₂_add, add_zero]
                rw [h1, h2, map_add, map_add, mul_add]
                abel
              commutes' := fun c => by
                change φ.toAlgHom (algebraMap ℂ R₂.carrier c) +
                  u.1 * φ.toAlgHom (mkR₂ 0 (mulXIdeal 0)) = algebraMap ℂ B.carrier c
                rw [mulXIdeal_zero, mkR₂_zero, map_zero, mul_zero, add_zero]
                exact φ.toAlgHom.commutes c }
            map_deg := fun n y hy => by
              cases n with
              | zero =>
                have hy0 : sndR₁ y = 0 := hy
                change φ.toAlgHom (mkR₂ (fstR₁ y) 0) + u.1 * φ.toAlgHom (mkR₂ 0 (mulXIdeal (sndR₁ y))) ∈ B.deg 0
                rw [hy0, mulXIdeal_zero, mkR₂_zero, map_zero, mul_zero, add_zero]
                exact φ.map_deg 0 (mkR₂ (fstR₁ y) 0) rfl
              | succ n' =>
                cases n' with
                | zero =>
                  have hy0 : fstR₁ y = 0 := hy
                  change φ.toAlgHom (mkR₂ (fstR₁ y) 0) + u.1 * φ.toAlgHom (mkR₂ 0 (mulXIdeal (sndR₁ y))) ∈ B.deg 1
                  rw [hy0, mkR₂_zero, map_zero, zero_add]
                  simpa using B.mul_mem u.2 (φ.map_deg 1 (mkR₂ 0 (mulXIdeal (sndR₁ y))) rfl)
                | succ m =>
                  have hy0 : y = 0 := hy
                  change φ.toAlgHom (mkR₂ (fstR₁ y) 0) + u.1 * φ.toAlgHom (mkR₂ 0 (mulXIdeal (sndR₁ y))) ∈ B.deg (m + 2)
                  rw [hy0]
                  change φ.toAlgHom (mkR₂ 0 0) + u.1 * φ.toAlgHom (mkR₂ 0 (mulXIdeal 0)) ∈ B.deg (m + 2)
                  rw [mulXIdeal_zero, mkR₂_zero, map_zero, mul_zero, add_zero]
                  exact (B.deg (m + 2)).zero_mem
            map_d := fun y => by
              change φ.toAlgHom (mkR₂ 0 0) + u.1 * φ.toAlgHom (mkR₂ 0 (mulXIdeal 0)) =
                B.d (φ.toAlgHom (mkR₂ (fstR₁ y) 0) + u.1 * φ.toAlgHom (mkR₂ 0 (mulXIdeal (sndR₁ y))))
              rw [mulXIdeal_zero, mkR₂_zero, map_zero, mul_zero, add_zero, map_add,
                B.d_mul u.2, B.d_zero u.2, zero_mul, zero_add, ← φ.map_d, ← φ.map_d]
              change 0 = φ.toAlgHom 0 + ((-1 : ℤ) ^ 0) • (u.1 * φ.toAlgHom 0)
              simp }
        refine ⟨F, fun a => ?_⟩
        have ha : sndR₁ a.1 = 0 := a.2
        have hdeg : F.degZeroMap a = φ.degZeroMap (eDeg0 a) := by
          apply Subtype.ext
          change φ.toAlgHom (mkR₂ (fstR₁ a.1) 0) + u.1 * φ.toAlgHom (mkR₂ 0 (mulXIdeal (sndR₁ a.1))) =
            φ.toAlgHom (mkR₂ (fstR₁ a.1) 0)
          rw [ha, mulXIdeal_zero, mkR₂_zero, map_zero, mul_zero, add_zero]
        rw [hdeg, hφ (eDeg0 a)]
        change x (e₀.symm (R₂.h0Mk (eDeg0 a))) = x (R₁.h0Mk a)
        rw [← e₀_h0Mk, AlgEquiv.symm_apply_apply]
    refine ⟨fun B ψ hsurj hnil => ⟨fwd B ψ hsurj hnil, bwd B ψ hsurj hnil, ?_, ?_⟩, ?_⟩
    · rintro ⟨φ, hφ⟩
      apply Subtype.ext
      apply cdgaHom_ext
      intro y
      dsimp only [fwd, bwd]
      have hunit : IsUnit ((fwd B ψ hsurj hnil ⟨φ, hφ⟩).1.degZeroMap (eDeg0 xDeg0)) := by
        apply isUnit_of_surj_nil_ker ψ.toRingHom hsurj hnil
        change ψ ((fwd B ψ hsurj hnil ⟨φ, hφ⟩).1.degZeroMap (eDeg0 xDeg0)) ≠ 0
        rw [(fwd B ψ hsurj hnil ⟨φ, hφ⟩).2 (eDeg0 xDeg0)]
        change x (e₀.symm (R₂.h0Mk (eDeg0 xDeg0))) ≠ 0
        rw [← e₀_h0Mk, AlgEquiv.symm_apply_apply]
        exact hx_ne
      have hu : ((hunit.unit⁻¹ : B.degZeroSubalgebraˣ) : B.degZeroSubalgebra).1 *
          φ.toAlgHom (mkR₁ EllRing.xElem 0) = 1 := unit_inv_mul_val hunit
      have hxs : mkR₁ 0 (EllRing.xElem * sndR₁ y) = mkR₁ EllRing.xElem 0 * mkR₁ 0 (sndR₁ y) := by
        rw [mkR₁_mul, mul_zero, zero_mul, add_zero]
      change φ.toAlgHom (mkR₁ (fstR₁ y) 0) +
          ((hunit.unit⁻¹ : B.degZeroSubalgebraˣ) : B.degZeroSubalgebra).1 *
          φ.toAlgHom (mkR₁ 0 (EllRing.xElem * sndR₁ y)) = φ.toAlgHom y
      rw [hxs, map_mul, ← mul_assoc, hu, one_mul, ← map_add, ← mkR₁_split y]
    · rintro ⟨φ, hφ⟩
      apply Subtype.ext
      apply cdgaHom_ext
      intro y
      dsimp only [fwd, bwd]
      have hunit : IsUnit (φ.degZeroMap (eDeg0 xDeg0)) := by
        apply isUnit_of_surj_nil_ker ψ.toRingHom hsurj hnil
        change ψ (φ.degZeroMap (eDeg0 xDeg0)) ≠ 0
        rw [hφ (eDeg0 xDeg0)]
        change x (e₀.symm (R₂.h0Mk (eDeg0 xDeg0))) ≠ 0
        rw [← e₀_h0Mk, AlgEquiv.symm_apply_apply]
        exact hx_ne
      have hu : ((hunit.unit⁻¹ : B.degZeroSubalgebraˣ) : B.degZeroSubalgebra).1 *
          φ.toAlgHom (mkR₂ EllRing.xElem 0) = 1 := unit_inv_mul_val hunit
      have hxs : mkR₂ 0 (mulXIdeal (sndR₂ y).1) = mkR₂ EllRing.xElem 0 * mkR₂ 0 (sndR₂ y) := by
        rw [mkR₂_mul, mul_zero, zero_smul, add_zero]; rfl
      change φ.toAlgHom (mkR₂ (fstR₂ y) 0) +
          ((hunit.unit⁻¹ : B.degZeroSubalgebraˣ) : B.degZeroSubalgebra).1 *
          φ.toAlgHom (mkR₂ 0 (mulXIdeal (sndR₂ y).1)) = φ.toAlgHom y
      rw [hxs, map_mul, ← mul_assoc, hu, one_mul, ← map_add, ← mkR₂_split y]
    · intro B B' ψ ψ' hsurj hsurj' hψ hψ' g hg p
      rfl

private lemma part5_formal_nbhd_caseB
    (Ω : Type) [Field Ω] [Algebra ℂ Ω]
    (x : R₁.H0Ring →ₐ[ℂ] Ω) (hx2_ne : x (R₁.h0Mk x2p1Deg0) ≠ 0) :
    let x' : R₂.H0Ring →ₐ[ℂ] Ω := x.comp e₀.symm.toAlgHom
    ∃ (eFormal : ∀ (B : ConnectiveCDGA ℂ) (ψ : B.degZeroSubalgebra →ₐ[ℂ] Ω),
        Function.Surjective ψ →
        (∀ b ∈ RingHom.ker ψ.toRingHom, IsNilpotent b) →
        FormalPoints R₁ x B ψ ≃ FormalPoints R₂ x' B ψ),
      ∀ (B B' : ConnectiveCDGA ℂ)
        (ψ : B.degZeroSubalgebra →ₐ[ℂ] Ω) (ψ' : B'.degZeroSubalgebra →ₐ[ℂ] Ω)
        (hsurj : Function.Surjective ψ)
        (hsurj' : Function.Surjective ψ')
        (hψ : ∀ b ∈ RingHom.ker ψ.toRingHom, IsNilpotent b)
        (hψ' : ∀ b ∈ RingHom.ker ψ'.toRingHom, IsNilpotent b)
        (g : CDGAHom B B')
        (hg : ∀ b : B.degZeroSubalgebra, ψ' (g.degZeroMap b) = ψ b)
        (p : FormalPoints R₁ x B ψ),
        (eFormal B' ψ' hsurj' hψ' (FormalPoints.map g hg p)).1 =
          g.comp (eFormal B ψ hsurj hψ p).1 := by
  dsimp only
  · -- Case B: `x` does not vanish on `xElem² + 1`.
    let fwd : ∀ (B : ConnectiveCDGA ℂ) (ψ : B.degZeroSubalgebra →ₐ[ℂ] Ω),
        Function.Surjective ψ →
        (∀ b ∈ RingHom.ker ψ.toRingHom, IsNilpotent b) →
        FormalPoints R₁ x B ψ → FormalPoints R₂ (x.comp e₀.symm.toAlgHom) B ψ :=
      fun B ψ hsurj hnil ⟨φ, hφ⟩ => by
        have hunit : IsUnit (φ.degZeroMap x2p1Deg0) := by
          apply isUnit_of_surj_nil_ker ψ.toRingHom hsurj hnil
          change ψ (φ.degZeroMap x2p1Deg0) ≠ 0
          rw [hφ x2p1Deg0]
          exact hx2_ne
        let u : B.degZeroSubalgebra := (hunit.unit⁻¹ : B.degZeroSubalgebraˣ)
        let F : CDGAHom R₂ B :=
          { toAlgHom :=
            { toFun := fun y =>
                φ.toAlgHom (mkR₁ (fstR₂ y) 0) + u.1 * φ.toAlgHom (mkR₁ 0 (EllRing.divYFun (sndR₂ y)))
              map_one' := by
                change φ.toAlgHom (mkR₁ 1 0) + u.1 * φ.toAlgHom (mkR₁ 0 (EllRing.divYFun 0)) = 1
                rw [mkR₁_one, EllRing.divY_zero, mkR₁_zero, map_zero, mul_zero, add_zero, map_one]
              map_mul' := fun y₁ y₂ => by
                rw [fstR₂_mul, sndR₂_mul]
                have h00 : mkR₁ (fstR₂ y₁ * fstR₂ y₂) 0 = mkR₁ (fstR₂ y₁) 0 * mkR₁ (fstR₂ y₂) 0 := by
                  rw [mkR₁_mul]; simp
                have h01 : mkR₁ 0 (fstR₂ y₁ * EllRing.divYFun (sndR₂ y₂)) =
                    mkR₁ (fstR₂ y₁) 0 * mkR₁ 0 (EllRing.divYFun (sndR₂ y₂)) := by
                  rw [mkR₁_mul, mul_zero, zero_mul, add_zero]
                have h10 : mkR₁ 0 (fstR₂ y₂ * EllRing.divYFun (sndR₂ y₁)) =
                    mkR₁ 0 (EllRing.divYFun (sndR₂ y₁)) * mkR₁ (fstR₂ y₂) 0 := by
                  rw [mkR₁_mul, zero_mul, mul_zero, zero_add]
                have h11 : mkR₁ 0 (EllRing.divYFun (sndR₂ y₁)) *
                    mkR₁ 0 (EllRing.divYFun (sndR₂ y₂)) = 0 := by
                  rw [mkR₁_mul, mul_zero, zero_mul, zero_mul, add_zero, mkR₁_zero]
                have hsum : mkR₁ 0 (EllRing.divYFun (fstR₂ y₁ • sndR₂ y₂ + fstR₂ y₂ • sndR₂ y₁)) =
                    mkR₁ 0 (fstR₂ y₁ * EllRing.divYFun (sndR₂ y₂)) +
                    mkR₁ 0 (fstR₂ y₂ * EllRing.divYFun (sndR₂ y₁)) := by
                  rw [EllRing.divY_add, EllRing.divY_smul, EllRing.divY_smul, mkR₁_add, add_zero]
                rw [h00, hsum, map_add, map_mul, mul_add, h01, h10, map_mul, map_mul]
                rw [add_mul, mul_add, mul_add]
                have hcomm1 : φ.toAlgHom (mkR₁ (fstR₂ y₁) 0) * (u.1 * φ.toAlgHom (mkR₁ 0 (EllRing.divYFun (sndR₂ y₂)))) =
                    u.1 * (φ.toAlgHom (mkR₁ (fstR₂ y₁) 0) * φ.toAlgHom (mkR₁ 0 (EllRing.divYFun (sndR₂ y₂)))) := by
                  rw [← mul_assoc, ← degZero_comm u (φ.toAlgHom (mkR₁ (fstR₂ y₁) 0)), mul_assoc]
                have hcomm2 : u.1 * φ.toAlgHom (mkR₁ 0 (EllRing.divYFun (sndR₂ y₁))) *
                    (u.1 * φ.toAlgHom (mkR₁ 0 (EllRing.divYFun (sndR₂ y₂)))) = 0 := by
                  rw [mul_assoc, ← mul_assoc (φ.toAlgHom _), ← degZero_comm u (φ.toAlgHom _),
                    mul_assoc u.1, ← map_mul, h11, map_zero, mul_zero, mul_zero]
                rw [hcomm1, hcomm2, add_zero, mul_assoc]
                abel
              map_zero' := by
                change φ.toAlgHom (mkR₁ 0 0) + u.1 * φ.toAlgHom (mkR₁ 0 (EllRing.divYFun 0)) = 0
                rw [EllRing.divY_zero, mkR₁_zero, map_zero, mul_zero, add_zero]
              map_add' := fun y₁ y₂ => by
                rw [fstR₂_add, sndR₂_add, EllRing.divY_add]
                have h1 : mkR₁ (fstR₂ y₁ + fstR₂ y₂) 0 = mkR₁ (fstR₂ y₁) 0 + mkR₁ (fstR₂ y₂) 0 := by
                  rw [mkR₁_add, add_zero]
                have h2 : mkR₁ 0 (EllRing.divYFun (sndR₂ y₁) + EllRing.divYFun (sndR₂ y₂)) =
                    mkR₁ 0 (EllRing.divYFun (sndR₂ y₁)) + mkR₁ 0 (EllRing.divYFun (sndR₂ y₂)) := by
                  rw [mkR₁_add, add_zero]
                rw [h1, h2, map_add, map_add, mul_add]
                abel
              commutes' := fun c => by
                change φ.toAlgHom (algebraMap ℂ R₁.carrier c) +
                  u.1 * φ.toAlgHom (mkR₁ 0 (EllRing.divYFun 0)) = algebraMap ℂ B.carrier c
                rw [EllRing.divY_zero, mkR₁_zero, map_zero, mul_zero, add_zero]
                exact φ.toAlgHom.commutes c }
            map_deg := fun n y hy => by
              cases n with
              | zero =>
                have hy0 : sndR₂ y = 0 := hy
                change φ.toAlgHom (mkR₁ (fstR₂ y) 0) + u.1 * φ.toAlgHom (mkR₁ 0 (EllRing.divYFun (sndR₂ y))) ∈ B.deg 0
                rw [hy0, EllRing.divY_zero, mkR₁_zero, map_zero, mul_zero, add_zero]
                exact φ.map_deg 0 (mkR₁ (fstR₂ y) 0) rfl
              | succ n' =>
                cases n' with
                | zero =>
                  have hy0 : fstR₂ y = 0 := hy
                  change φ.toAlgHom (mkR₁ (fstR₂ y) 0) + u.1 * φ.toAlgHom (mkR₁ 0 (EllRing.divYFun (sndR₂ y))) ∈ B.deg 1
                  rw [hy0, mkR₁_zero, map_zero, zero_add]
                  simpa using B.mul_mem u.2 (φ.map_deg 1 (mkR₁ 0 (EllRing.divYFun (sndR₂ y))) rfl)
                | succ m =>
                  have hy0 : y = 0 := hy
                  change φ.toAlgHom (mkR₁ (fstR₂ y) 0) + u.1 * φ.toAlgHom (mkR₁ 0 (EllRing.divYFun (sndR₂ y))) ∈ B.deg (m + 2)
                  rw [hy0]
                  change φ.toAlgHom (mkR₁ 0 0) + u.1 * φ.toAlgHom (mkR₁ 0 (EllRing.divYFun 0)) ∈ B.deg (m + 2)
                  rw [EllRing.divY_zero, mkR₁_zero, map_zero, mul_zero, add_zero]
                  exact (B.deg (m + 2)).zero_mem
            map_d := fun y => by
              change φ.toAlgHom (mkR₁ 0 0) + u.1 * φ.toAlgHom (mkR₁ 0 (EllRing.divYFun 0)) =
                B.d (φ.toAlgHom (mkR₁ (fstR₂ y) 0) + u.1 * φ.toAlgHom (mkR₁ 0 (EllRing.divYFun (sndR₂ y))))
              rw [EllRing.divY_zero, mkR₁_zero, map_zero, mul_zero, add_zero, map_add,
                B.d_mul u.2, B.d_zero u.2, zero_mul, zero_add, ← φ.map_d, ← φ.map_d]
              change 0 = φ.toAlgHom 0 + ((-1 : ℤ) ^ 0) • (u.1 * φ.toAlgHom 0)
              simp }
        refine ⟨F, fun a => ?_⟩
        have ha : sndR₂ a.1 = 0 := a.2
        have hdeg : F.degZeroMap a = φ.degZeroMap (eDeg0.symm a) := by
          apply Subtype.ext
          change φ.toAlgHom (mkR₁ (fstR₂ a.1) 0) + u.1 * φ.toAlgHom (mkR₁ 0 (EllRing.divYFun (sndR₂ a.1))) =
            φ.toAlgHom (mkR₁ (fstR₂ a.1) 0)
          rw [ha, EllRing.divY_zero, mkR₁_zero, map_zero, mul_zero, add_zero]
        rw [hdeg, hφ (eDeg0.symm a)]
        rfl
    let bwd : ∀ (B : ConnectiveCDGA ℂ) (ψ : B.degZeroSubalgebra →ₐ[ℂ] Ω),
        Function.Surjective ψ →
        (∀ b ∈ RingHom.ker ψ.toRingHom, IsNilpotent b) →
        FormalPoints R₂ (x.comp e₀.symm.toAlgHom) B ψ → FormalPoints R₁ x B ψ :=
      fun B ψ _ _ ⟨φ, hφ⟩ =>
        ⟨{ toAlgHom :=
            { toFun := fun y => φ.toAlgHom (mkR₂ (fstR₁ y) (mulYIdeal (sndR₁ y)))
              map_one' := by
                change φ.toAlgHom (mkR₂ 1 (mulYIdeal 0)) = 1
                rw [mulYIdeal_zero, mkR₂_one, map_one]
              map_mul' := fun y₁ y₂ => by
                have h : mkR₂ (fstR₁ (y₁ * y₂)) (mulYIdeal (sndR₁ (y₁ * y₂))) =
                    mkR₂ (fstR₁ y₁) (mulYIdeal (sndR₁ y₁)) *
                    mkR₂ (fstR₁ y₂) (mulYIdeal (sndR₁ y₂)) := by
                  rw [fstR₁_mul, sndR₁_mul, mulYIdeal_add, mulYIdeal_smul, mulYIdeal_smul, mkR₂_mul]
                rw [h, map_mul]
              map_zero' := by
                change φ.toAlgHom (mkR₂ 0 (mulYIdeal 0)) = 0
                rw [mulYIdeal_zero, mkR₂_zero, map_zero]
              map_add' := fun y₁ y₂ => by
                have h : mkR₂ (fstR₁ (y₁ + y₂)) (mulYIdeal (sndR₁ (y₁ + y₂))) =
                    mkR₂ (fstR₁ y₁) (mulYIdeal (sndR₁ y₁)) +
                    mkR₂ (fstR₁ y₂) (mulYIdeal (sndR₁ y₂)) := by
                  rw [fstR₁_add, sndR₁_add, mulYIdeal_add, mkR₂_add]
                rw [h, map_add]
              commutes' := fun c => by
                change φ.toAlgHom (mkR₂ (algebraMap ℂ EllRing c) (mulYIdeal 0)) =
                  algebraMap ℂ B.carrier c
                rw [mulYIdeal_zero]
                exact φ.toAlgHom.commutes c }
           map_deg := fun n y hy => by
             cases n with
             | zero =>
               have hy0 : sndR₁ y = 0 := hy
               exact φ.map_deg 0 (mkR₂ (fstR₁ y) (mulYIdeal (sndR₁ y))) (by rw [hy0, mulYIdeal_zero]; rfl)
             | succ n' =>
               cases n' with
               | zero =>
                 have hy0 : fstR₁ y = 0 := hy
                 exact φ.map_deg 1 (mkR₂ (fstR₁ y) (mulYIdeal (sndR₁ y))) hy0
               | succ m =>
                 have hy0 : y = 0 := hy
                 change φ.toAlgHom (mkR₂ (fstR₁ y) (mulYIdeal (sndR₁ y))) ∈ B.deg (m + 2)
                 rw [hy0]
                 change φ.toAlgHom (mkR₂ 0 (mulYIdeal 0)) ∈ B.deg (m + 2)
                 rw [mulYIdeal_zero, mkR₂_zero, map_zero]
                 exact (B.deg (m + 2)).zero_mem
           map_d := fun y => by
             change φ.toAlgHom (mkR₂ 0 (mulYIdeal 0)) = B.d (φ.toAlgHom _)
             rw [mulYIdeal_zero, mkR₂_zero, ← φ.map_d]
             rfl },
         fun a => by
           have ha0 : sndR₁ a.1 = 0 := a.2
           have ha : φ.degZeroMap (eDeg0 a) =
               ⟨φ.toAlgHom (mkR₂ (fstR₁ a.1) (mulYIdeal (sndR₁ a.1))),
                 φ.map_deg 0 _ (by rw [ha0, mulYIdeal_zero]; rfl)⟩ :=
             Subtype.ext (congrArg φ.toAlgHom (R₂_ext rfl (by rw [ha0, mulYIdeal_zero]; rfl)))
           change ψ ⟨φ.toAlgHom (mkR₂ (fstR₁ a.1) (mulYIdeal (sndR₁ a.1))), _⟩ = x (R₁.h0Mk a)
           rw [← ha, hφ (eDeg0 a)]
           change x (e₀.symm (R₂.h0Mk (eDeg0 a))) = x (R₁.h0Mk a)
           rw [← e₀_h0Mk, AlgEquiv.symm_apply_apply]⟩
    refine ⟨fun B ψ hsurj hnil => ⟨fwd B ψ hsurj hnil, bwd B ψ hsurj hnil, ?_, ?_⟩, ?_⟩
    · rintro ⟨φ, hφ⟩
      apply Subtype.ext
      apply cdgaHom_ext
      intro y
      dsimp only [fwd, bwd]
      have hunit : IsUnit (φ.degZeroMap x2p1Deg0) := by
        apply isUnit_of_surj_nil_ker ψ.toRingHom hsurj hnil
        change ψ (φ.degZeroMap x2p1Deg0) ≠ 0
        rw [hφ x2p1Deg0]
        exact hx2_ne
      have hu : ((hunit.unit⁻¹ : B.degZeroSubalgebraˣ) : B.degZeroSubalgebra).1 *
          φ.toAlgHom (mkR₁ EllRing.x2p1Elem 0) = 1 := unit_inv_mul_val hunit
      change φ.toAlgHom (mkR₁ (fstR₁ y) 0) +
          ((hunit.unit⁻¹ : B.degZeroSubalgebraˣ) : B.degZeroSubalgebra).1 *
          φ.toAlgHom (mkR₁ 0 (EllRing.divYFun (mulYIdeal (sndR₁ y)))) = φ.toAlgHom y
      rw [mulYIdeal, EllRing.divY_mul_yElem]
      have hxs : mkR₁ 0 (EllRing.x2p1Elem * sndR₁ y) = mkR₁ EllRing.x2p1Elem 0 * mkR₁ 0 (sndR₁ y) := by
        rw [mkR₁_mul, mul_zero, zero_mul, add_zero]
      rw [hxs, map_mul, ← mul_assoc, hu, one_mul, ← map_add, ← mkR₁_split y]
    · rintro ⟨φ, hφ⟩
      apply Subtype.ext
      apply cdgaHom_ext
      intro y
      dsimp only [fwd, bwd]
      have hunit : IsUnit ((bwd B ψ hsurj hnil ⟨φ, hφ⟩).1.degZeroMap x2p1Deg0) := by
        apply isUnit_of_surj_nil_ker ψ.toRingHom hsurj hnil
        change ψ ((bwd B ψ hsurj hnil ⟨φ, hφ⟩).1.degZeroMap x2p1Deg0) ≠ 0
        rw [(bwd B ψ hsurj hnil ⟨φ, hφ⟩).2 x2p1Deg0]
        exact hx2_ne
      have hu : ((hunit.unit⁻¹ : B.degZeroSubalgebraˣ) : B.degZeroSubalgebra).1 *
          φ.toAlgHom (mkR₂ EllRing.x2p1Elem 0) = 1 := by
        have h := unit_inv_mul_val hunit
        change ((hunit.unit⁻¹ : B.degZeroSubalgebraˣ) : B.degZeroSubalgebra).1 *
          φ.toAlgHom (mkR₂ EllRing.x2p1Elem (mulYIdeal 0)) = 1 at h
        rwa [mulYIdeal_zero] at h
      have hxs : mkR₂ 0 (mulYIdeal (EllRing.divYFun (sndR₂ y))) =
          mkR₂ EllRing.x2p1Elem 0 * mkR₂ 0 (sndR₂ y) := by
        rw [mkR₂_mul, mul_zero, zero_smul, add_zero]
        congr 1
        exact Subtype.ext (EllRing.yElem_mul_divY (sndR₂ y))
      change φ.toAlgHom (mkR₂ (fstR₂ y) (mulYIdeal 0)) +
          ((hunit.unit⁻¹ : B.degZeroSubalgebraˣ) : B.degZeroSubalgebra).1 *
          φ.toAlgHom (mkR₂ 0 (mulYIdeal (EllRing.divYFun (sndR₂ y)))) = φ.toAlgHom y
      rw [mulYIdeal_zero, hxs, map_mul, ← mul_assoc, hu, one_mul, ← map_add, ← mkR₂_split y]
    · intro B B' ψ ψ' hsurj hsurj' hψ hψ' g hg p
      rcases p with ⟨φ, hφ⟩
      apply cdgaHom_ext
      intro y
      dsimp only [fwd, FormalPoints.map, CDGAHom.comp]
      have hunitB : IsUnit (φ.degZeroMap x2p1Deg0) := by
        apply isUnit_of_surj_nil_ker ψ.toRingHom hsurj hψ
        change ψ (φ.degZeroMap x2p1Deg0) ≠ 0
        rw [hφ x2p1Deg0]
        exact hx2_ne
      have hunitB' : IsUnit ((g.comp φ).degZeroMap x2p1Deg0) := by
        apply isUnit_of_surj_nil_ker ψ'.toRingHom hsurj' hψ'
        change ψ' ((g.comp φ).degZeroMap x2p1Deg0) ≠ 0
        have h1 : (g.comp φ).degZeroMap x2p1Deg0 = g.degZeroMap (φ.degZeroMap x2p1Deg0) := rfl
        rw [h1, hg, hφ x2p1Deg0]
        exact hx2_ne
      have hu_eq : ((hunitB'.unit⁻¹ : B'.degZeroSubalgebraˣ) : B'.degZeroSubalgebra) =
          g.degZeroMap ((hunitB.unit⁻¹ : B.degZeroSubalgebraˣ) : B.degZeroSubalgebra) :=
        unit_inv_map_degZero g hunitB hunitB'
      change g.toAlgHom (φ.toAlgHom (mkR₁ (fstR₂ y) 0)) +
          ((hunitB'.unit⁻¹ : B'.degZeroSubalgebraˣ) : B'.degZeroSubalgebra).1 *
            g.toAlgHom (φ.toAlgHom (mkR₁ 0 (EllRing.divYFun (sndR₂ y)))) =
        g.toAlgHom (φ.toAlgHom (mkR₁ (fstR₂ y) 0) +
          ((hunitB.unit⁻¹ : B.degZeroSubalgebraˣ) : B.degZeroSubalgebra).1 *
            φ.toAlgHom (mkR₁ 0 (EllRing.divYFun (sndR₂ y))))
      rw [map_add, map_mul, hu_eq]
      rfl

private lemma part5_formal_nbhd :
    ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra ℂ Ω]
      (x : R₁.H0Ring →ₐ[ℂ] Ω),
      let x' : R₂.H0Ring →ₐ[ℂ] Ω := x.comp e₀.symm.toAlgHom
      ∃ (eFormal : ∀ (B : ConnectiveCDGA ℂ) (ψ : B.degZeroSubalgebra →ₐ[ℂ] Ω),
          Function.Surjective ψ →
          (∀ b ∈ RingHom.ker ψ.toRingHom, IsNilpotent b) →
          FormalPoints R₁ x B ψ ≃ FormalPoints R₂ x' B ψ),
        ∀ (B B' : ConnectiveCDGA ℂ)
          (ψ : B.degZeroSubalgebra →ₐ[ℂ] Ω) (ψ' : B'.degZeroSubalgebra →ₐ[ℂ] Ω)
          (hsurj : Function.Surjective ψ)
          (hsurj' : Function.Surjective ψ')
          (hψ : ∀ b ∈ RingHom.ker ψ.toRingHom, IsNilpotent b)
          (hψ' : ∀ b ∈ RingHom.ker ψ'.toRingHom, IsNilpotent b)
          (g : CDGAHom B B')
          (hg : ∀ b : B.degZeroSubalgebra, ψ' (g.degZeroMap b) = ψ b)
          (p : FormalPoints R₁ x B ψ),
          (eFormal B' ψ' hsurj' hψ' (FormalPoints.map g hg p)).1 =
            g.comp (eFormal B ψ hsurj hψ p).1 := by
  intro Ω _ _ _ x
  have hne : x (R₁.h0Mk xDeg0) ≠ 0 ∨ x (R₁.h0Mk x2p1Deg0) ≠ 0 := by
    by_contra h
    push Not at h
    have h0 := congrArg (fun a => x (R₁.h0Mk a)) x2p1Deg0_sub_sq
    simp only [map_sub, map_mul, map_one, h.1, h.2, mul_zero, sub_self] at h0
    exact zero_ne_one h0
  rcases hne with hx_ne | hx2_ne
  · exact part5_formal_nbhd_caseA Ω x hx_ne
  · exact part5_formal_nbhd_caseB Ω x hx2_ne

/-! ## Section 8: Part (6) — `R₁` and `R₂` are not weakly equivalent -/

/-- The `H₀(R)`-action on `H₁(R)` induced by multiplication `R₀ × R₁ → R₁`. -/
private def hmul01 (R : ConnectiveCDGA ℂ) : R.Homology 0 → R.Homology 1 → R.Homology 1 :=
  Quotient.lift₂
    (fun a x => Submodule.Quotient.mk
      ⟨a.1 * x.1, by simpa using R.mul_mem a.2.1 x.2.1, by
        rw [R.d_mul a.2.1, a.2.2, x.2.2, zero_mul, mul_zero, smul_zero, add_zero]⟩)
    (by
      intro a₁ x₁ a₂ x₂ ha hx
      have ha' : a₁ - a₂ ∈ R.boundaries 0 :=
        (Submodule.Quotient.eq (p := R.boundaries 0)).mp (Quotient.sound ha)
      have hx' : x₁ - x₂ ∈ R.boundaries 1 :=
        (Submodule.Quotient.eq (p := R.boundaries 1)).mp (Quotient.sound hx)
      rw [Submodule.Quotient.eq]
      rcases ha' with ⟨⟨b, hb⟩, hba⟩
      rcases hx' with ⟨⟨c, hc⟩, hcx⟩
      have hba' : R.d b = a₁.1 - a₂.1 := congrArg Subtype.val hba
      have hcx' : R.d c = x₁.1 - x₂.1 := congrArg Subtype.val hcx
      refine ⟨⟨b * x₁.1 + a₂.1 * c, (R.deg 2).add_mem (R.mul_mem hb x₁.2.1)
        (by simpa using R.mul_mem a₂.2.1 hc)⟩, ?_⟩
      apply Subtype.ext
      change R.d (b * x₁.1 + a₂.1 * c) = a₁.1 * x₁.1 - a₂.1 * x₂.1
      rw [R.d.map_add, R.d_mul hb, R.d_mul a₂.2.1, hba', hcx', x₁.2.2, a₂.2.2]
      simp only [mul_zero, zero_mul, smul_zero, add_zero, zero_add, pow_zero, one_zsmul]
      rw [sub_mul, mul_sub]
      abel)

private lemma homologyMap_hmul01 {A B : ConnectiveCDGA ℂ} (f : CDGAHom A B)
    (a : A.Homology 0) (x : A.Homology 1) :
    f.homologyMap 1 (hmul01 A a x) = hmul01 B (f.homologyMap 0 a) (f.homologyMap 1 x) := by
  refine Quotient.inductionOn₂ a x fun a₀ x₀ => ?_
  apply congrArg Submodule.Quotient.mk
  exact Subtype.ext (map_mul f.toAlgHom a₀.1 x₀.1)

/-- Quasi-isomorphism invariant: `H₁(R)` is generated by a single element over `H₀(R)`. -/
private def IsCyclicH1 (R : ConnectiveCDGA ℂ) : Prop :=
  ∃ g : R.Homology 1, ∀ x : R.Homology 1, ∃ a : R.Homology 0, hmul01 R a g = x

private lemma isCyclicH1_iff_of_quasiIso {A B : ConnectiveCDGA ℂ}
    (f : CDGAHom A B) (hf : f.IsQuasiIso) :
    IsCyclicH1 A ↔ IsCyclicH1 B := by
  have hf0 := hf 0
  have hf1 := hf 1
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨f.homologyMap 1 g, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := hf1.2 y
    obtain ⟨a, rfl⟩ := hg x
    exact ⟨f.homologyMap 0 a, (homologyMap_hmul01 f a g).symm⟩
  · rintro ⟨g', hg'⟩
    obtain ⟨g, rfl⟩ := hf1.2 g'
    refine ⟨g, fun x => ?_⟩
    obtain ⟨b, hb⟩ := hg' (f.homologyMap 1 x)
    obtain ⟨a, rfl⟩ := hf0.2 b
    refine ⟨a, hf1.1 ?_⟩
    rw [homologyMap_hmul01, hb]

private lemma isCyclicH1_iff_of_weakEquiv {A B : ConnectiveCDGA ℂ} (h : WeakEquiv A B) :
    IsCyclicH1 A ↔ IsCyclicH1 B := by
  induction h with
  | rel A B hab =>
    rcases hab with ⟨f, hf⟩
    exact isCyclicH1_iff_of_quasiIso f hf
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma isCyclicH1_R₁ : IsCyclicH1 R₁ := by
  refine ⟨Submodule.Quotient.mk ⟨mkR₁ 0 1, rfl, rfl⟩, fun x => ?_⟩
  refine Quotient.inductionOn x fun x₀ => ?_
  refine ⟨Submodule.Quotient.mk ⟨mkR₁ (sndR₁ x₀.1) 0, rfl, rfl⟩, ?_⟩
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  apply R₁_ext
  · change sndR₁ x₀.1 * 0 = fstR₁ x₀.1
    rw [mul_zero]
    exact x₀.2.1.symm
  · change sndR₁ x₀.1 * 1 + 0 * 0 = sndR₁ x₀.1
    ring

private lemma not_isCyclicH1_R₂ : ¬ IsCyclicH1 R₂ := by
  rintro ⟨g, hg⟩
  refine Quotient.inductionOn g (fun g₀ hg' => ?_) hg
  apply EllRing.ellIdeal_not_principal
  refine ⟨sndR₂ g₀.1, fun m => ?_⟩
  obtain ⟨a, ha⟩ := hg' (Submodule.Quotient.mk ⟨mkR₂ 0 m, rfl, rfl⟩)
  refine Quotient.inductionOn a (fun a₀ ha' => ?_) ha
  have hrel : (⟨a₀.1 * g₀.1, by simpa using R₂.mul_mem a₀.2.1 g₀.2.1, rfl⟩ : R₂.cycles 1) -
      ⟨mkR₂ 0 m, rfl, rfl⟩ ∈ R₂.boundaries 1 :=
    (Submodule.Quotient.eq (p := R₂.boundaries 1)).mp ha'
  rcases hrel with ⟨⟨y, _⟩, hy⟩
  have h0 : a₀.1 * g₀.1 - mkR₂ 0 m = 0 := (congrArg Subtype.val hy).symm
  have hsnd := congrArg sndR₂ h0
  have ha0 : sndR₂ a₀.1 = 0 := a₀.2.1
  refine ⟨fstR₂ a₀.1, ?_⟩
  have heq : fstR₂ a₀.1 • sndR₂ g₀.1 - m = 0 := by
    have h1 : sndR₂ (a₀.1 * g₀.1) = fstR₂ a₀.1 • sndR₂ g₀.1 := by
      rw [sndR₂_mul, ha0, smul_zero, add_zero]
    change sndR₂ (a₀.1 * g₀.1) - m = 0 at hsnd
    rwa [h1] at hsnd
  exact congrArg Subtype.val (sub_eq_zero.mp heq)

private lemma part6_not_weakEquiv : ¬ WeakEquiv R₁ R₂ := fun h =>
  not_isCyclicH1_R₂ ((isCyclicH1_iff_of_weakEquiv h).mp isCyclicH1_R₁)

/-! ## Section 9: Main theorem proof -/

theorem main_proof : type_of% @OMA.S_mo_465946.main :=
  ⟨ℂ, inferInstance, inferInstance, inferInstance, R₁, R₂, eDeg0, e₀, e₀_h0Mk,
    part1_classical, part2_zariski_cover, part3_stalks, part4_infinitesimal,
    part5_formal_nbhd, part6_not_weakEquiv⟩

end

end OMA_mo_465946_Proof

theorem OMA.solution : type_of% @OMA.S_mo_465946.main :=
  OMA_mo_465946_Proof.main_proof
