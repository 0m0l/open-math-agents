import OMAStatements.S_mo_40544

namespace OMA.S_mo_40544

open Polynomial MulOpposite

noncomputable section

private def qi : H := ⟨0, 1, 0, 0⟩
private def qj : H := ⟨0, 0, 1, 0⟩

private theorem quaternion_center (z : H) (hi : qi * z = z * qi) (hj : qj * z = z * qj) :
    z = (z.re : H) := by
  have hI := congrArg (fun z : H => z.imK) hj
  have hJ := congrArg (fun z : H => z.imK) hi
  have hK := congrArg (fun z : H => z.imJ) hi
  change (qj * z).imK = (z * qj).imK at hI
  change (qi * z).imK = (z * qi).imK at hJ
  change (qi * z).imJ = (z * qi).imJ at hK
  rw [Quaternion.imK_mul, Quaternion.imK_mul] at hI hJ
  rw [Quaternion.imJ_mul, Quaternion.imJ_mul] at hK
  simp [qi, qj] at hI hJ hK
  apply QuaternionAlgebra.ext
  · rfl
  · change z.imI = 0
    linarith
  · change z.imJ = 0
    linarith
  · change z.imK = 0
    linarith

/-- A monic polynomial of minimal degree generates a nonzero ideal and commutes with every coefficient. -/
private theorem central_ideal (I : TwoSidedIdeal R) :
    ∃ g : R, (∀ p : R, Commute g p) ∧ ∀ p : R, p ∈ I ↔ ∃ q : R, p = g * q := by
  classical
  by_cases h : ∃ f : R, f ∈ I ∧ f ≠ 0
  · let S : ℕ → Prop := fun n => ∃ f : R, f ∈ I ∧ f ≠ 0 ∧ f.natDegree = n
    have hS : ∃ n, S n := by
      rcases h with ⟨f, hf, hn⟩
      exact ⟨f.natDegree, f, hf, hn, rfl⟩
    obtain ⟨f, hf, hf0, hfdeg⟩ := Nat.find_spec hS
    have hfunit : IsUnit f.leadingCoeff⁻¹ := isUnit_iff_ne_zero.mpr
      (inv_ne_zero (mt leadingCoeff_eq_zero.mp hf0))
    let g := C f.leadingCoeff⁻¹ * f
    have hg : g ∈ I := I.mul_mem_left _ _ hf
    have hgm : g.Monic := by
      show leadingCoeff (C f.leadingCoeff⁻¹ * f) = 1
      rw [leadingCoeff_C_mul_of_isUnit hfunit, inv_mul_cancel₀ (mt leadingCoeff_eq_zero.mp hf0)]
    have hmin : ∀ p : R, p ∈ I → p.degree < g.degree → p = 0 := by
      intro p hp hd
      by_contra hp0
      have hn := Nat.find_min' hS
        (show S p.natDegree from ⟨p, hp, hp0, rfl⟩)
      have hgd : g.degree = f.degree := degree_C_mul_of_isUnit hfunit _
      rw [hgd, degree_eq_natDegree hp0, degree_eq_natDegree hf0] at hd
      exact (not_lt_of_ge (hfdeg.symm ▸ hn)) (WithBot.coe_lt_coe.mp hd)
    have hgen : ∀ p : R, p ∈ I ↔ ∃ q : R, p = g * q := by
      intro p
      constructor
      · intro hp
        have hrem : p %ₘ g = 0 := hmin _ (by
          rw [modByMonic_eq_sub_mul_div]
          exact I.sub_mem hp (I.mul_mem_right _ _ hg)) (degree_modByMonic_lt p hgm)
        exact ⟨p /ₘ g, by simpa [hrem] using (modByMonic_add_div p g).symm⟩
      · rintro ⟨q, rfl⟩
        exact I.mul_mem_right _ _ hg
    have hC (a : H) : Commute g (C a) := by
      show g * C a = C a * g
      apply sub_eq_zero.mp
      have hmem := I.sub_mem (I.mul_mem_right g (C a) hg) (I.mul_mem_left (C a) g hg)
      apply hmin _ hmem
      rw [degree_eq_natDegree hgm.ne_zero]
      apply (degree_lt_iff_coeff_zero _ _).mpr
      intro k hk
      have hc₁ : (g * C a).coeff k = g.coeff k * a := coeff_mul_C _ _ _
      have hc₂ : (C a * g).coeff k = a * g.coeff k := coeff_C_mul _
      rw [coeff_sub, hc₁, hc₂]
      rcases eq_or_lt_of_le hk with rfl | hlt
      · change g.leadingCoeff * a - a * g.leadingCoeff = 0
        rw [hgm.leadingCoeff, one_mul, mul_one, sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt hlt, zero_mul, mul_zero, sub_self]
    refine ⟨g, fun p => ?_, hgen⟩
    induction p using Polynomial.induction_on' with
    | add p q hp hq => exact hp.add_right hq
    | monomial k a =>
      rw [← C_mul_X_pow_eq_monomial]
      exact (hC a).mul_right ((show Commute g X from X_mul.symm).pow_right k)
  · refine ⟨0, fun p => Commute.zero_left p, fun p => ?_⟩
    constructor
    · intro hp
      have hz : p = 0 := by by_contra hp0; exact h ⟨p, hp, hp0⟩
      exact ⟨0, by simp [hz]⟩
    · rintro ⟨q, rfl⟩
      simp [I.zero_mem]

private abbrev End (E : Type) [AddCommMonoid E] [Module ℝ E] := Module.End ℝ E

private def lin4 {E F : Type} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (f : E →ₗ[ℝ] F) : Four E →ₗ[ℝ] Four F :=
  f.prodMap (f.prodMap (f.prodMap f))

private theorem end_mul_apply {E : Type} [AddCommMonoid E] [Module ℝ E]
    (f g : End E) (v : E) : (f * g) v = f (g v) := rfl

private def coords (n : ℕ) : Q n ≃ₗ[ℝ] Four (V n) where
  toFun v := (fun i => (v i).re, fun i => (v i).imI, fun i => (v i).imJ, fun i => (v i).imK)
  invFun v i := ⟨v.1 i, v.2.1 i, v.2.2.1 i, v.2.2.2 i⟩
  left_inv v := by funext i; exact QuaternionAlgebra.ext rfl rfl rfl rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def liftQ {n : ℕ} (f : End (V n)) : End (Q n) :=
  (coords n).symm.toLinearMap.comp ((lin4 f).comp (coords n).toLinearMap)

private def constL (n : ℕ) : H →+* End (Q n) where
  toFun a := {
    toFun := fun v i => a * v i
    map_add' := by intro u v; funext i; exact mul_add a (u i) (v i)
    map_smul' := by intro t v; funext i; exact Algebra.mul_smul_comm t a (v i) }
  map_zero' := by apply LinearMap.ext; intro v; funext i; exact zero_mul (v i)
  map_one' := by apply LinearMap.ext; intro v; funext i; exact one_mul (v i)
  map_add' a b := by apply LinearMap.ext; intro v; funext i; exact add_mul a b (v i)
  map_mul' a b := by apply LinearMap.ext; intro v; funext i; exact mul_assoc a b (v i)

private def constR (n : ℕ) : H →+* (End (Q n))ᵐᵒᵖ where
  toFun a := op {
    toFun := fun v i => v i * a
    map_add' := by intro u v; funext i; exact add_mul (u i) (v i) a
    map_smul' := by intro t v; funext i; exact Algebra.smul_mul_assoc t (v i) a }
  map_zero' := by apply unop_injective; apply LinearMap.ext; intro v; funext i; exact mul_zero (v i)
  map_one' := by apply unop_injective; apply LinearMap.ext; intro v; funext i; exact mul_one (v i)
  map_add' a b := by apply unop_injective; apply LinearMap.ext; intro v; funext i; exact mul_add (v i) a b
  map_mul' a b := by apply unop_injective; apply LinearMap.ext; intro v; funext i; exact (mul_assoc (v i) a b).symm

private def diag {E : Type} [AddCommMonoid E] [Module ℝ E] : End E →+* End (Four E) where
  toFun := lin4
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp] private theorem diag_apply {E : Type} [AddCommMonoid E] [Module ℝ E]
    (f : End E) (w : Four E) : diag f w = (f w.1, f w.2.1, f w.2.2.1, f w.2.2.2) := rfl

private def lc (n : ℕ) : H →+* End (W n) := diag.comp (constL n)
private def rc (n : ℕ) : H →+* (End (W n))ᵐᵒᵖ where
  toFun a := op (diag (unop (constR n a)))
  map_zero' := by simp
  map_one' := by simp
  map_add' a b := by simp
  map_mul' a b := by simp

private theorem liftQ_point {n : ℕ} (f : End (V n)) (v : Q n) (i : Fin n) :
    liftQ f v i = ⟨f (fun j => (v j).re) i, f (fun j => (v j).imI) i,
      f (fun j => (v j).imJ) i, f (fun j => (v j).imK) i⟩ := rfl

private theorem constL_point {n : ℕ} (a : H) (v : Q n) (i : Fin n) :
    constL n a v i = a * v i := rfl

private theorem constR_point {n : ℕ} (a : H) (v : Q n) (i : Fin n) :
    unop (constR n a) v i = v i * a := rfl

private theorem lift_left {n : ℕ} (f : End (V n)) (a : H) :
    Commute (constL n a) (liftQ f) := by
  show constL n a * liftQ f = liftQ f * constL n a
  apply LinearMap.ext
  intro v
  funext i
  simp only [end_mul_apply, constL_point, liftQ_point]
  let r : V n := fun j => (v j).re
  let x : V n := fun j => (v j).imI
  let y : V n := fun j => (v j).imJ
  let z : V n := fun j => (v j).imK
  let b : H := ⟨f r i, f x i, f y i, f z i⟩
  apply QuaternionAlgebra.ext
  · change (a * b).re = f (fun j => (a * v j).re) i
    rw [Quaternion.re_mul]
    simp only [Quaternion.re_mul]
    change (a.re • f r - a.imI • f x - a.imJ • f y - a.imK • f z) i = f (a.re • r - a.imI • x - a.imJ • y - a.imK • z) i
    simp only [map_add, map_sub, map_smul]
  · change (a * b).imI = f (fun j => (a * v j).imI) i
    rw [Quaternion.imI_mul]
    simp only [Quaternion.imI_mul]
    change (a.re • f x + a.imI • f r + a.imJ • f z - a.imK • f y) i = f (a.re • x + a.imI • r + a.imJ • z - a.imK • y) i
    simp only [map_add, map_sub, map_smul]
  · change (a * b).imJ = f (fun j => (a * v j).imJ) i
    rw [Quaternion.imJ_mul]
    simp only [Quaternion.imJ_mul]
    change (a.re • f y - a.imI • f z + a.imJ • f r + a.imK • f x) i = f (a.re • y - a.imI • z + a.imJ • r + a.imK • x) i
    simp only [map_add, map_sub, map_smul]
  · change (a * b).imK = f (fun j => (a * v j).imK) i
    rw [Quaternion.imK_mul]
    simp only [Quaternion.imK_mul]
    change (a.re • f z + a.imI • f y - a.imJ • f x + a.imK • f r) i = f (a.re • z + a.imI • y - a.imJ • x + a.imK • r) i
    simp only [map_add, map_sub, map_smul]

private theorem lift_right {n : ℕ} (f : End (V n)) (a : H) :
    Commute (unop (constR n a)) (liftQ f) := by
  show unop (constR n a) * liftQ f = liftQ f * unop (constR n a)
  apply LinearMap.ext
  intro v
  funext i
  simp only [end_mul_apply, constR_point, liftQ_point]
  let r : V n := fun j => (v j).re
  let x : V n := fun j => (v j).imI
  let y : V n := fun j => (v j).imJ
  let z : V n := fun j => (v j).imK
  let b : H := ⟨f r i, f x i, f y i, f z i⟩
  apply QuaternionAlgebra.ext
  · change (b * a).re = f (fun j => (v j * a).re) i
    rw [Quaternion.re_mul]
    simp only [Quaternion.re_mul]
    simp only [mul_comm _ a.re, mul_comm _ a.imI, mul_comm _ a.imJ, mul_comm _ a.imK]
    change (a.re • f r - a.imI • f x - a.imJ • f y - a.imK • f z) i = f (a.re • r - a.imI • x - a.imJ • y - a.imK • z) i
    simp only [map_add, map_sub, map_smul]
  · change (b * a).imI = f (fun j => (v j * a).imI) i
    rw [Quaternion.imI_mul]
    simp only [Quaternion.imI_mul]
    simp only [mul_comm _ a.re, mul_comm _ a.imI, mul_comm _ a.imJ, mul_comm _ a.imK]
    change (a.imI • f r + a.re • f x + a.imK • f y - a.imJ • f z) i = f (a.imI • r + a.re • x + a.imK • y - a.imJ • z) i
    simp only [map_add, map_sub, map_smul]
  · change (b * a).imJ = f (fun j => (v j * a).imJ) i
    rw [Quaternion.imJ_mul]
    simp only [Quaternion.imJ_mul]
    simp only [mul_comm _ a.re, mul_comm _ a.imI, mul_comm _ a.imJ, mul_comm _ a.imK]
    change (a.imJ • f r - a.imK • f x + a.re • f y + a.imI • f z) i = f (a.imJ • r - a.imK • x + a.re • y + a.imI • z) i
    simp only [map_add, map_sub, map_smul]
  · change (b * a).imK = f (fun j => (v j * a).imK) i
    rw [Quaternion.imK_mul]
    simp only [Quaternion.imK_mul]
    simp only [mul_comm _ a.re, mul_comm _ a.imI, mul_comm _ a.imJ, mul_comm _ a.imK]
    change (a.imK • f r + a.imJ • f x - a.imI • f y + a.re • f z) i = f (a.imK • r + a.imJ • x - a.imI • y + a.re • z) i
    simp only [map_add, map_sub, map_smul]

/-- In four blocks, the composites of the two actions recover the identity and the two input maps. -/
private def xOp {n : ℕ} (A : End (V n)) : End (W n) where
  toFun w := (0, w.1, 0, w.2.1 + liftQ A w.2.2.1)
  map_add' := by intro u v; simp [add_add_add_comm]
  map_smul' := by intro t v; simp [smul_add]

private def yOp {n : ℕ} (A B : End (V n)) : End (W n) where
  toFun w := (0, 0, w.1, liftQ A w.2.1 + liftQ B w.2.2.1)
  map_add' := by intro u v; simp [add_add_add_comm]
  map_smul' := by intro t v; simp [smul_add]

private theorem x_y {n : ℕ} (A B : End (V n)) : Commute (xOp A) (yOp A B) := by
  change xOp A * yOp A B = yOp A B * xOp A
  apply LinearMap.ext
  intro w
  simp [xOp, yOp, end_mul_apply]

private theorem commute_diag_x {n : ℕ} (f : End (Q n)) (A : End (V n))
    (h : Commute f (liftQ A)) : Commute (diag f) (xOp A) := by
  change diag f * xOp A = xOp A * diag f
  apply LinearMap.ext
  intro w
  have he := LinearMap.congr_fun h.eq w.2.2.1
  simp only [end_mul_apply] at he
  simp [xOp, end_mul_apply, he]

private theorem commute_diag_y {n : ℕ} (f : End (Q n)) (A B : End (V n))
    (hA : Commute f (liftQ A)) (hB : Commute f (liftQ B)) : Commute (diag f) (yOp A B) := by
  change diag f * yOp A B = yOp A B * diag f
  apply LinearMap.ext
  intro w
  have ha := LinearMap.congr_fun hA.eq w.2.1
  have hb := LinearMap.congr_fun hB.eq w.2.2.1
  simp only [end_mul_apply] at ha hb
  simp [yOp, end_mul_apply, ha, hb]

private theorem commute_hom {S : Type} [Ring S] (f : R →+* S) (z : S)
    (hc : ∀ a, Commute (f (C a)) z) (hx : Commute (f X) z) (p : R) : Commute (f p) z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using hp.add_left hq
  | monomial k a =>
    simpa only [← C_mul_X_pow_eq_monomial, map_mul, map_pow] using (hc a).mul_left (hx.pow_left k)

private def leftAct {n : ℕ} (A : End (V n)) : R →+* End (W n) :=
  eval₂RingHom' (lc n) (xOp A) fun a => commute_diag_x _ A (lift_left A a)

private theorem rc_unop (n : ℕ) (a : H) :
    unop (rc n a) = diag (unop (constR n a)) := rfl

private def rightAct {n : ℕ} (A B : End (V n)) : R →+* (End (W n))ᵐᵒᵖ :=
  eval₂RingHom' (rc n) (op (yOp A B)) fun a => by
    apply unop_injective
    simpa only [unop_mul, unop_op, rc_unop] using
      (commute_diag_y _ A B (lift_right A a) (lift_right B a)).eq.symm

private theorem left_C {n : ℕ} (A : End (V n)) (a : H) : leftAct A (C a) = lc n a :=
  eval₂_C _ _

private theorem right_C {n : ℕ} (A B : End (V n)) (a : H) : rightAct A B (C a) = rc n a :=
  eval₂_C _ _

private theorem left_X {n : ℕ} (A : End (V n)) : leftAct A X = xOp A := eval₂_X _ _

private theorem right_X {n : ℕ} (A B : End (V n)) : rightAct A B X = op (yOp A B) :=
  eval₂_X _ _

private def make {n : ℕ} (A B : End (V n)) : Bimodule n where
  left := leftAct A
  right := rightAct A B
  commute p q := by
    have lcR (a : H) : Commute (rightAct A B q) (op (lc n a)) := by
      apply commute_hom
      · intro b
        rw [right_C]
        apply unop_injective
        simp only [unop_mul, unop_op, rc_unop]
        rw [lc, RingHom.comp_apply, ← map_mul, ← map_mul]
        congr 1
        apply LinearMap.ext
        intro v
        funext i
        exact (mul_assoc a (v i) b).symm
      · rw [right_X]
        apply unop_injective
        simpa only [unop_mul, unop_op, lc, RingHom.comp_apply] using
          (commute_diag_y _ A B (lift_left A a) (lift_left B a)).eq
    have xR : Commute (rightAct A B q) (op (xOp A)) := by
      apply commute_hom
      · intro b
        rw [right_C]
        apply unop_injective
        simpa only [unop_mul, unop_op, rc_unop] using
          (commute_diag_x _ A (lift_right A b)).eq.symm
      · rw [right_X]
        apply unop_injective
        simpa only [unop_mul, unop_op] using (x_y A B).eq
    apply commute_hom (leftAct A)
    · intro a
      rw [left_C]
      simpa only [commute_iff_eq, unop_mul, unop_op] using congrArg unop (lcR a).eq
    · rw [left_X]
      simpa only [commute_iff_eq, unop_mul, unop_op] using congrArg unop xR.eq
  leftReal t w := by
    rw [left_C]
    simp only [lc, RingHom.comp_apply]
    change ((fun i => (t : H) * w.1 i), (fun i => (t : H) * w.2.1 i),
      (fun i => (t : H) * w.2.2.1 i), (fun i => (t : H) * w.2.2.2 i)) = _
    simp only [Quaternion.coe_mul_eq_smul]
    rfl
  rightReal t w := by
    rw [right_C]
    change ((fun i => w.1 i * (t : H)), (fun i => w.2.1 i * (t : H)),
      (fun i => w.2.2.1 i * (t : H)), (fun i => w.2.2.2 i * (t : H))) = _
    simp only [Quaternion.mul_coe_eq_smul]
    rfl

private def fourEquiv {E : Type} [AddCommMonoid E] [Module ℝ E] (e : E ≃ₗ[ℝ] E) :
    Four E ≃ₗ[ℝ] Four E :=
  e.prodCongr (e.prodCongr (e.prodCongr e))

private theorem extend_equiv {n : ℕ} (e : V n ≃ₗ[ℝ] V n)
    (A A' : End (V n)) (ha : ∀ v, e (A v) = A' (e v)) (v : Q n) :
    liftQ (e : End (V n)) (liftQ A v) =
      liftQ A' (liftQ (e : End (V n)) v) := by
  simp [liftQ, LinearMap.comp_apply, lin4, ha]

private theorem intertwine_left {n : ℕ} (f : End (W n)) (A A' : End (V n))
    (hc : ∀ a w, f (lc n a w) = lc n a (f w))
    (hx : ∀ w, f (xOp A w) = xOp A' (f w)) (p : R) (w : W n) :
    f (leftAct A p w) = leftAct A' p (f w) := by
  have hp (k : ℕ) (w : W n) : f ((xOp A ^ k) w) = (xOp A' ^ k) (f w) := by
    induction k generalizing w with
    | zero => simp
    | succ k ih => simp [pow_succ, end_mul_apply, ih, hx]
  induction p using Polynomial.induction_on' with
  | add p q h₁ h₂ => simpa [LinearMap.add_apply, map_add, h₁, h₂]
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
      left_C, left_C, left_X, left_X]
    simp only [end_mul_apply, hc, hp]

private theorem intertwine_right {n : ℕ} (f : End (W n)) (A A' B B' : End (V n))
    (hc : ∀ a w, f (unop (rc n a) w) = unop (rc n a) (f w))
    (hy : ∀ w, f (yOp A B w) = yOp A' B' (f w)) (p : R) (w : W n) :
    f (unop (rightAct A B p) w) = unop (rightAct A' B' p) (f w) := by
  have hp (k : ℕ) (w : W n) : f ((yOp A B ^ k) w) = (yOp A' B' ^ k) (f w) := by
    induction k generalizing w with
    | zero => simp
    | succ k ih => simp [pow_succ, end_mul_apply, ih, hy]
  induction p using Polynomial.induction_on' with
  | add p q h₁ h₂ => simpa [LinearMap.add_apply, map_add, h₁, h₂]
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
      right_C, right_C, right_X, right_X]
    simp only [unop_mul, unop_pow, unop_op, end_mul_apply, hp, hc]

private theorem similar_iso {n : ℕ} (A B A' B' : End (V n))
    (h : SimultaneouslySimilar A B A' B') : Isomorphic (make A B) (make A' B') := by
  obtain ⟨e, ha, hb⟩ := h
  let g := liftQ (e : End (V n))
  let F := fourEquiv ((coords n).trans ((fourEquiv e).trans (coords n).symm))
  refine ⟨F, ?_, ?_⟩
  · change ∀ p w, (diag g) (leftAct A p w) = leftAct A' p ((diag g) w)
    apply intertwine_left
    · intro a w
      have hc : ∀ v, g (constL n a v) = constL n a (g v) :=
        fun v => (LinearMap.congr_fun (lift_left (e : End (V n)) a).eq v).symm
      simp [lc, hc]
    · intro w
      simp [xOp, g, extend_equiv e A A' ha]
  · change ∀ p w, (diag g) (unop (rightAct A B p) w) =
        unop (rightAct A' B' p) ((diag g) w)
    apply intertwine_right
    · intro a w
      have hc : ∀ v, g (unop (constR n a) v) = unop (constR n a) (g v) :=
        fun v => (LinearMap.congr_fun (lift_right (e : End (V n)) a).eq v).symm
      simp [rc_unop, hc]
    · intro w
      simp [yOp, g, extend_equiv e A A' ha, extend_equiv e B B' hb]

private def top {n : ℕ} : Q n →ₗ[ℝ] W n where
  toFun v := (v, 0, 0, 0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

private def bottom {n : ℕ} (v : Q n) : W n := (0, 0, 0, v)

private theorem bottom_inj {n : ℕ} : Function.Injective (@bottom n) :=
  fun _ _ h => congrArg (fun w => w.2.2.2) h

private def topMap {n : ℕ} (F : W n →ₗ[ℝ] W n) : End (Q n) :=
  (LinearMap.fst ℝ (Q n) ((Q n) × (Q n) × (Q n))).comp (F.comp top)

/-- The square of the left action identifies the first coordinate with the last one. -/
private theorem bottom_map {n : ℕ} (F : W n →ₗ[ℝ] W n) (A A' : End (V n))
    (hx : ∀ w, F (xOp A w) = xOp A' (F w)) (v : Q n) :
    F (bottom v) = bottom (topMap F v) := by
  simpa [xOp, top, bottom, topMap] using (hx (xOp A (top v))).trans (congrArg (xOp A') (hx (top v)))

private def realPart {n : ℕ} : Q n →ₗ[ℝ] V n :=
  (LinearMap.fst ℝ (V n) ((V n) × (V n) × (V n))).comp (coords n).toLinearMap

private def realEmbed {n : ℕ} : V n →ₗ[ℝ] Q n where
  toFun v i := (v i : H)
  map_add' u v := by
    funext i
    change ((u i + v i : ℝ) : H) = (u i : H) + (v i : H)
    exact Quaternion.coe_add _ _
  map_smul' t v := by
    funext i
    change ((t * v i : ℝ) : H) = t • (v i : H)
    exact (Quaternion.smul_coe t (v i)).symm

private theorem realEmbed_point {n : ℕ} (v : V n) (i : Fin n) :
    realEmbed v i = (v i : H) := rfl

private theorem realPart_point {n : ℕ} (v : Q n) (i : Fin n) :
    realPart v i = (v i).re := rfl

private theorem realPart_embed {n : ℕ} (v : V n) : realPart (realEmbed v) = v := by
  funext i
  simp only [realPart_point, realEmbed_point, Quaternion.re_coe]

private theorem liftQ_embed {n : ℕ} (A : End (V n)) (v : V n) :
    liftQ A (realEmbed v) = realEmbed (A v) := by
  funext i
  simp only [liftQ_point, realEmbed_point, Quaternion.re_coe, Quaternion.imI_coe,
    Quaternion.imJ_coe, Quaternion.imK_coe]
  change (⟨A v i, A 0 i, A 0 i, A 0 i⟩ : H) = _
  rw [map_zero]
  rfl

private theorem realPart_liftQ {n : ℕ} (A : End (V n)) (v : Q n) :
    realPart (liftQ A v) = A (realPart v) := rfl

private theorem real_restrict {n : ℕ} (g : End (Q n))
    (hc : ∀ a v, g (constL n a v) = constL n a (g v))
    (hd : ∀ a v, g (unop (constR n a) v) = unop (constR n a) (g v)) (v : V n) :
    realEmbed (realPart (g (realEmbed v))) = g (realEmbed v) := by
  funext i
  have h (a : H) : a * g (realEmbed v) i = g (realEmbed v) i * a := by
    have he : constL n a (realEmbed v) = unop (constR n a) (realEmbed v) := by
      funext j
      simp only [constL_point, constR_point, realEmbed_point]
      exact (Quaternion.coe_commutes (r := v j) (a := a)).symm
    change constL n a (g (realEmbed v)) i = unop (constR n a) (g (realEmbed v)) i
    rw [← hc, ← hd, he]
  simpa only [realEmbed_point, realPart_point] using (quaternion_center _ (h qi) (h qj)).symm

private theorem iso_similar {n : ℕ} (A B A' B' : End (V n))
    (h : Isomorphic (make A B) (make A' B')) : SimultaneouslySimilar A B A' B' := by
  obtain ⟨F, hL, hR⟩ := h
  change (∀ p w, F (leftAct A p w) = leftAct A' p (F w)) at hL
  change (∀ p w, F (unop (rightAct A B p) w) = unop (rightAct A' B' p) (F w)) at hR
  have hx (w) : F (xOp A w) = xOp A' (F w) := by simpa only [left_X] using hL X w
  have hy (w) : F (yOp A B w) = yOp A' B' (F w) := by simpa only [right_X, unop_op] using hR X w
  have hxi (w) : F.symm (xOp A' w) = xOp A (F.symm w) := by
    apply F.injective
    simpa using (hx (F.symm w)).symm
  let g := topMap F.toLinearMap
  let gi := topMap F.symm.toLinearMap
  have hleft (a v) : g (constL n a v) = constL n a (g v) := by
    have h := congrArg (fun w : W n => w.1) (hL (C a) (top v))
    simpa [g, topMap, top, left_C, lc] using h
  have hright (a v) : g (unop (constR n a) v) = unop (constR n a) (g v) := by
    have h := congrArg (fun w : W n => w.1) (hR (C a) (top v))
    simpa [g, topMap, top, right_C, rc_unop] using h
  have hgi (v) : gi (g v) = v := by
    apply bottom_inj
    rw [← bottom_map F.symm.toLinearMap A' A hxi, ← bottom_map F.toLinearMap A A' hx]
    exact F.symm_apply_apply (bottom v)
  have hig (v) : g (gi v) = v := by
    apply bottom_inj
    rw [← bottom_map F.toLinearMap A A' hx, ← bottom_map F.symm.toLinearMap A' A hxi]
    exact F.apply_symm_apply (bottom v)
  have hli (a v) : gi (constL n a v) = constL n a (gi v) := by
    have hinj : Function.Injective g := Function.LeftInverse.injective hgi
    apply hinj
    rw [hig, hleft, hig]
  have hri (a v) : gi (unop (constR n a) v) = unop (constR n a) (gi v) := by
    have hinj : Function.Injective g := Function.LeftInverse.injective hgi
    apply hinj
    rw [hig, hright, hig]
  have ha (v) : g (liftQ A v) = liftQ A' (g v) := by
    apply bottom_inj
    rw [← bottom_map F.toLinearMap A A' hx]
    simpa [xOp, yOp, top, bottom, g, topMap] using
      (hx (yOp A B (top v))).trans (congrArg (xOp A') (hy (top v)))
  have hb (v) : g (liftQ B v) = liftQ B' (g v) := by
    apply bottom_inj
    rw [← bottom_map F.toLinearMap A A' hx]
    simpa [yOp, top, bottom, g, topMap] using
      (hy (yOp A B (top v))).trans (congrArg (yOp A' B') (hy (top v)))
  let e : V n ≃ₗ[ℝ] V n := {
    toLinearMap := realPart.comp (g.comp realEmbed)
    invFun := fun v => realPart (gi (realEmbed v))
    left_inv := fun v => by
      change realPart (gi (realEmbed (realPart (g (realEmbed v))))) = v
      rw [real_restrict g hleft hright, hgi]
      exact realPart_embed v
    right_inv := fun v => by
      change realPart (g (realEmbed (realPart (gi (realEmbed v))))) = v
      rw [real_restrict gi hli hri, hig]
      exact realPart_embed v }
  refine ⟨e, ?_, ?_⟩
  · intro v
    change realPart (g (realEmbed (A v))) = A' (realPart (g (realEmbed v)))
    rw [← liftQ_embed, ha, realPart_liftQ]
  · intro v
    change realPart (g (realEmbed (B v))) = B' (realPart (g (realEmbed v)))
    rw [← liftQ_embed, hb, realPart_liftQ]

end

end OMA.S_mo_40544

open OMA.S_mo_40544 in
theorem OMA.solution : type_of% @OMA.S_mo_40544.main := by
  refine ⟨inferInstance, ⟨Polynomial.C qi, Polynomial.C qj, ?_⟩, central_ideal, ?_⟩
  · intro h
    rw [← Polynomial.C_mul, ← Polynomial.C_mul] at h
    have hk := congrArg (fun z : H => z.imK) (Polynomial.C_injective h)
    change (qi * qj).imK = (qj * qi).imK at hk
    rw [Quaternion.imK_mul, Quaternion.imK_mul] at hk
    norm_num [qi, qj] at hk
  · intro n
    exact ⟨inferInstance, make, fun A B A' B' =>
      ⟨iso_similar A B A' B', similar_iso A B A' B'⟩⟩
