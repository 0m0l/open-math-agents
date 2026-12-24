import OMAStatements.S_mo_265395
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_mo_265395

namespace Mathoverflow265395

section A3Family

/-- Carrier of the 20-dimensional symmetric bound-quiver algebra `A_3(K, lam)` on `Q_3` of Loewy
length `5`, indexed by a path basis of degrees `0` (`0..2`), `1` (`3..6`), `2` (`7..12`),
`3` (`13..16`), and `4` (`17..19`). -/
structure A3 (K : Type) (lam : K) : Type where
  fn : Fin 20 → K

private lemma A3.ext {K : Type} {lam : K} {x y : A3 K lam} (h : ∀ i, x.fn i = y.fn i) : x = y := by
  cases x; cases y; exact congrArg A3.mk (funext h)

private def mulFn {K : Type} [CommRing K] (lam : K) (x y : Fin 20 → K) : Fin 20 → K
  | ⟨0, _⟩ => x 0 * y 0
  | ⟨1, _⟩ => x 1 * y 1
  | ⟨2, _⟩ => x 2 * y 2
  | ⟨3, _⟩ => x 0 * y 3 + x 3 * y 1
  | ⟨4, _⟩ => x 1 * y 4 + x 4 * y 0
  | ⟨5, _⟩ => x 1 * y 5 + x 5 * y 2
  | ⟨6, _⟩ => x 2 * y 6 + x 6 * y 1
  | ⟨7, _⟩ => x 0 * y 7 + x 7 * y 0 + x 3 * y 4
  | ⟨8, _⟩ => x 0 * y 8 + x 8 * y 2 + x 3 * y 5
  | ⟨9, _⟩ => x 1 * y 9 + x 9 * y 1 + x 4 * y 3
  | ⟨10, _⟩ => x 1 * y 10 + x 10 * y 1 + x 5 * y 6
  | ⟨11, _⟩ => x 2 * y 11 + x 11 * y 0 + x 6 * y 4
  | ⟨12, _⟩ => x 2 * y 12 + x 12 * y 2 + x 6 * y 5
  | ⟨13, _⟩ => x 0 * y 13 + x 13 * y 1 + x 3 * y 9 + lam * x 3 * y 10 + x 7 * y 3 + lam * x 8 * y 6
  | ⟨14, _⟩ => x 1 * y 14 + x 14 * y 0 + x 4 * y 7 + lam * x 5 * y 11 + x 9 * y 4 + lam * x 10 * y 4
  | ⟨15, _⟩ => x 1 * y 15 + x 15 * y 2 + lam * x 4 * y 8 + x 5 * y 12 + lam * x 9 * y 5 + x 10 * y 5
  | ⟨16, _⟩ => x 2 * y 16 + x 16 * y 1 + lam * x 6 * y 9 + x 6 * y 10 + lam * x 11 * y 3 + x 12 * y 6
  | ⟨17, _⟩ => x 0 * y 17 + x 17 * y 0 + x 3 * y 14 + x 13 * y 4 + x 7 * y 7 + lam * x 8 * y 11
  | ⟨18, _⟩ => x 1 * y 18 + x 18 * y 1 + x 4 * y 13 + x 14 * y 3 + x 5 * y 16 + x 15 * y 6 +
      x 9 * y 9 + lam * x 9 * y 10 + lam * x 10 * y 9 + x 10 * y 10
  | ⟨19, _⟩ => x 2 * y 19 + x 19 * y 2 + x 6 * y 15 + x 16 * y 5 + lam * x 11 * y 8 + x 12 * y 12
  | ⟨_ + 20, h⟩ => absurd h (by omega)

private def oneFn {K : Type} [CommRing K] : Fin 20 → K
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 1 | ⟨_ + 3, _⟩ => 0

instance instRingA3 (K : Type) [CommRing K] (lam : K) : Ring (A3 K lam) where
  zero := ⟨0⟩
  one := ⟨oneFn⟩
  add x y := ⟨x.fn + y.fn⟩
  neg x := ⟨-x.fn⟩
  sub x y := ⟨x.fn - y.fn⟩
  nsmul n x := ⟨n • x.fn⟩
  zsmul n x := ⟨n • x.fn⟩
  mul x y := ⟨mulFn lam x.fn y.fn⟩
  add_assoc _ _ _ := A3.ext fun _ => add_assoc _ _ _
  zero_add _ := A3.ext fun _ => zero_add _
  add_zero _ := A3.ext fun _ => add_zero _
  add_comm _ _ := A3.ext fun _ => add_comm _ _
  neg_add_cancel _ := A3.ext fun _ => neg_add_cancel _
  sub_eq_add_neg _ _ := A3.ext fun _ => sub_eq_add_neg _ _
  nsmul_zero x := A3.ext fun i => zero_smul ℕ (x.fn i)
  nsmul_succ n x := A3.ext fun i => succ_nsmul (x.fn i) n
  zsmul_zero' x := A3.ext fun i => zero_smul ℤ (x.fn i)
  zsmul_succ' n x := A3.ext fun i => by change ((n.succ : ℕ) : ℤ) • x.fn i = (n : ℤ) • x.fn i + x.fn i; push_cast; rw [add_smul, one_smul]
  zsmul_neg' n x := A3.ext fun i => by change (Int.negSucc n) • x.fn i = -(((n.succ : ℕ) : ℤ) • x.fn i); rw [Int.negSucc_eq, neg_smul]; rfl
  mul_assoc x y z := A3.ext fun i => by
    change mulFn lam (mulFn lam x.fn y.fn) z.fn i = mulFn lam x.fn (mulFn lam y.fn z.fn) i
    fin_cases i <;> dsimp [mulFn] <;> ring
  one_mul x := A3.ext fun i => by
    change mulFn lam oneFn x.fn i = x.fn i; fin_cases i <;> dsimp [mulFn, oneFn] <;> ring
  mul_one x := A3.ext fun i => by
    change mulFn lam x.fn oneFn i = x.fn i; fin_cases i <;> dsimp [mulFn, oneFn] <;> ring
  left_distrib x y z := A3.ext fun i => by
    change mulFn lam x.fn (y.fn + z.fn) i = mulFn lam x.fn y.fn i + mulFn lam x.fn z.fn i
    fin_cases i <;> dsimp [mulFn] <;> ring
  right_distrib x y z := A3.ext fun i => by
    change mulFn lam (x.fn + y.fn) z.fn i = mulFn lam x.fn z.fn i + mulFn lam y.fn z.fn i
    fin_cases i <;> dsimp [mulFn] <;> ring
  zero_mul x := A3.ext fun i => by
    change mulFn lam 0 x.fn i = 0; fin_cases i <;> dsimp [mulFn] <;> ring
  mul_zero x := A3.ext fun i => by
    change mulFn lam x.fn 0 i = 0; fin_cases i <;> dsimp [mulFn] <;> ring

instance instAlgebraA3 (K : Type) [CommRing K] (lam : K) : Algebra K (A3 K lam) where
  smul c x := ⟨c • x.fn⟩
  algebraMap :=
    { toFun := fun c => ⟨c • oneFn⟩
      map_one' := A3.ext fun i => one_smul K (oneFn i)
      map_mul' := fun a b => A3.ext fun i => by
        change (a * b) * oneFn i = mulFn lam (a • oneFn) (b • oneFn) i
        fin_cases i <;> dsimp [mulFn, oneFn] <;> ring
      map_zero' := A3.ext fun i => zero_smul K (oneFn i)
      map_add' := fun a b => A3.ext fun i => add_smul a b (oneFn i) }
  commutes' c x := A3.ext fun i => by
    change mulFn lam (c • oneFn) x.fn i = mulFn lam x.fn (c • oneFn) i
    fin_cases i <;> dsimp [mulFn, oneFn] <;> ring
  smul_def' c x := A3.ext fun i => by
    change c * x.fn i = mulFn lam (c • oneFn) x.fn i
    fin_cases i <;> dsimp [mulFn, oneFn] <;> ring

@[simp] private lemma A3_mul_fn {K : Type} [CommRing K] {lam : K} (x y : A3 K lam) (i : Fin 20) :
    (x * y).fn i = mulFn lam x.fn y.fn i := rfl
@[simp] private lemma A3_zero_fn {K : Type} [CommRing K] {lam : K} (i : Fin 20) :
    (0 : A3 K lam).fn i = 0 := rfl
@[simp] private lemma A3_one_fn {K : Type} [CommRing K] {lam : K} (i : Fin 20) :
    (1 : A3 K lam).fn i = oneFn i := rfl
@[simp] private lemma A3_add_fn {K : Type} [CommRing K] {lam : K} (x y : A3 K lam) (i : Fin 20) :
    (x + y).fn i = x.fn i + y.fn i := rfl
@[simp] private lemma A3_sub_fn {K : Type} [CommRing K] {lam : K} (x y : A3 K lam) (i : Fin 20) :
    (x - y).fn i = x.fn i - y.fn i := rfl
@[simp] private lemma A3_smul_fn {K : Type} [CommRing K] {lam : K} (c : K) (x : A3 K lam) (i : Fin 20) :
    (c • x).fn i = c * x.fn i := rfl

private def eb {K : Type} [CommRing K] {lam : K} (i : Fin 20) : A3 K lam :=
  ⟨fun j => if j = i then 1 else 0⟩

private lemma A3_eq_sum {K : Type} [CommRing K] {lam : K} (x : A3 K lam) :
    x = ∑ i : Fin 20, x.fn i • eb i := by
  refine A3.ext fun j => ?_
  have hfn : ∀ s : Finset (Fin 20), (∑ i ∈ s, x.fn i • (eb i : A3 K lam)).fn j = ∑ i ∈ s, x.fn i * (eb i : A3 K lam).fn j := by
    intro s; refine Finset.induction_on s rfl fun a s ha ih => ?_
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (_ + ·) ih
  rw [hfn]; simp [eb]

private def traceA3 {K : Type} [CommRing K] {lam : K} : A3 K lam →ₗ[K] K where
  toFun x := x.fn 17 + x.fn 18 + x.fn 19
  map_add' x y := by change (x.fn 17 + y.fn 17) + (x.fn 18 + y.fn 18) + (x.fn 19 + y.fn 19) = _; ring
  map_smul' c x := by change c * x.fn 17 + c * x.fn 18 + c * x.fn 19 = c * _; ring

private lemma traceA3_mul_comm {K : Type} [CommRing K] {lam : K} (x y : A3 K lam) :
    traceA3 (x * y) = traceA3 (y * x) := by
  change mulFn lam x.fn y.fn 17 + mulFn lam x.fn y.fn 18 + mulFn lam x.fn y.fn 19 =
    mulFn lam y.fn x.fn 17 + mulFn lam y.fn x.fn 18 + mulFn lam y.fn x.fn 19
  simp only [mulFn]; ring

private noncomputable def dualA3 {K : Type} [Field K] {lam : K}
    (φ : A3 K lam →ₗ[K] K) : A3 K lam :=
  ⟨fun i => match i with
    | ⟨0, _⟩ => φ (eb 17) | ⟨1, _⟩ => φ (eb 18) | ⟨2, _⟩ => φ (eb 19)
    | ⟨3, _⟩ => φ (eb 14) | ⟨4, _⟩ => φ (eb 13) | ⟨5, _⟩ => φ (eb 16) | ⟨6, _⟩ => φ (eb 15)
    | ⟨7, _⟩ => φ (eb 7) | ⟨8, _⟩ => lam⁻¹ * φ (eb 11)
    | ⟨9, _⟩ => (1 - lam ^ 2)⁻¹ * (φ (eb 9) - lam * φ (eb 10))
    | ⟨10, _⟩ => (1 - lam ^ 2)⁻¹ * (φ (eb 10) - lam * φ (eb 9))
    | ⟨11, _⟩ => lam⁻¹ * φ (eb 8) | ⟨12, _⟩ => φ (eb 12)
    | ⟨13, _⟩ => φ (eb 4) | ⟨14, _⟩ => φ (eb 3) | ⟨15, _⟩ => φ (eb 6) | ⟨16, _⟩ => φ (eb 5)
    | ⟨17, _⟩ => φ (eb 0) | ⟨18, _⟩ => φ (eb 1) | ⟨19, _⟩ => φ (eb 2)
    | ⟨_ + 20, h⟩ => absurd h (by omega)⟩

private lemma traceA3_dualA3_mul {K : Type} [Field K] {lam : K}
    (h0 : lam ≠ 0) (h1 : 1 - lam ^ 2 ≠ 0) (φ : A3 K lam →ₗ[K] K) (y : A3 K lam) :
    traceA3 (dualA3 φ * y) = φ y := by
  have hbas : ∀ j : Fin 20, traceA3 (dualA3 φ * eb j) = φ (eb j) := fun j => by
    change mulFn lam (dualA3 φ).fn (eb j).fn 17 + mulFn lam (dualA3 φ).fn (eb j).fn 18 +
      mulFn lam (dualA3 φ).fn (eb j).fn 19 = φ (eb j)
    fin_cases j <;> simp [mulFn, dualA3, eb]
    · rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
    · field_simp [h1]; ring
    · field_simp [h1]; ring
    · rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
  conv_lhs => rw [A3_eq_sum y]
  conv_rhs => rw [A3_eq_sum y]
  simp [Finset.mul_sum, hbas]

private lemma eq_of_traceA3_mul_eq {K : Type} [Field K] {lam : K}
    (h0 : lam ≠ 0) (h1 : 1 - lam ^ 2 ≠ 0) {x y : A3 K lam}
    (h : ∀ z : A3 K lam, traceA3 (x * z) = traceA3 (y * z)) : x = y := by
  have hz : ∀ z : A3 K lam, traceA3 ((x - y) * z) = 0 := fun z => by
    rw [sub_mul, map_sub, h z, sub_self]
  suffices hd : x - y = 0 from sub_eq_zero.mp hd
  let d := x - y
  have hdb : ∀ j : Fin 20, traceA3 (d * eb j) = 0 := fun j => hz (eb j)
  refine A3.ext fun i => ?_
  change d.fn i = 0
  have hlin : ∀ j : Fin 20,
      mulFn lam d.fn (eb j).fn 17 + mulFn lam d.fn (eb j).fn 18 +
      mulFn lam d.fn (eb j).fn 19 = 0 := hdb
  have h9 := hlin 9; simp [mulFn, eb] at h9
  have h10 := hlin 10; simp [mulFn, eb] at h10
  fin_cases i
  · simpa [mulFn, eb] using hlin 17
  · simpa [mulFn, eb] using hlin 18
  · simpa [mulFn, eb] using hlin 19
  · simpa [mulFn, eb] using hlin 14
  · simpa [mulFn, eb] using hlin 13
  · simpa [mulFn, eb] using hlin 16
  · simpa [mulFn, eb] using hlin 15
  · simpa [mulFn, eb] using hlin 7
  · exact (mul_eq_zero.mp (by simpa [mulFn, eb] using hlin 11)).resolve_left h0
  · have : (1 - lam ^ 2) * d.fn 9 = 0 := by
      calc (1 - lam ^ 2) * d.fn 9 = (d.fn 9 + lam * d.fn 10) - lam * (lam * d.fn 9 + d.fn 10) := by
            ring
        _ = 0 - lam * 0 := by rw [h9, h10]
        _ = 0 := by ring
    exact (mul_eq_zero.mp this).resolve_left h1
  · have : (1 - lam ^ 2) * d.fn 10 = 0 := by
      calc (1 - lam ^ 2) * d.fn 10 =
            (lam * d.fn 9 + d.fn 10) - lam * (d.fn 9 + lam * d.fn 10) := by ring
        _ = 0 - lam * 0 := by rw [h9, h10]
        _ = 0 := by ring
    exact (mul_eq_zero.mp this).resolve_left h1
  · exact (mul_eq_zero.mp (by simpa [mulFn, eb] using hlin 8)).resolve_left h0
  · simpa [mulFn, eb] using hlin 12
  · simpa [mulFn, eb] using hlin 4
  · simpa [mulFn, eb] using hlin 3
  · simpa [mulFn, eb] using hlin 6
  · simpa [mulFn, eb] using hlin 5
  · simpa [mulFn, eb] using hlin 0
  · simpa [mulFn, eb] using hlin 1
  · simpa [mulFn, eb] using hlin 2

private lemma selfInjective_A3 {K : Type} [Field K] {lam : K}
    (h0 : lam ≠ 0) (h1 : 1 - lam ^ 2 ≠ 0) :
    Module.Injective (A3 K lam) (A3 K lam) where
  out X Y _ _ _ _ f hf g := by
    let _ : Module K X := Module.compHom X (algebraMap K (A3 K lam))
    let _ : Module K Y := Module.compHom Y (algebraMap K (A3 K lam))
    have hsmulX : ∀ (c : K) (x : X), c • x = algebraMap K (A3 K lam) c • x := fun _ _ => rfl
    have hsmulY : ∀ (c : K) (y : Y), c • y = algebraMap K (A3 K lam) c • y := fun _ _ => rfl
    let fK : X →ₗ[K] Y :=
      { toFun := f
        map_add' := f.map_add
        map_smul' := fun c x => by rw [hsmulX, hsmulY]; exact f.map_smul _ x }
    let ℓ : X →ₗ[K] K :=
      { toFun := fun x => traceA3 (g x)
        map_add' := fun x y => by rw [g.map_add, traceA3.map_add]
        map_smul' := fun c x => by
          rw [hsmulX, g.map_smul, show algebraMap K (A3 K lam) c • g x = c • g x from (Algebra.smul_def c (g x)).symm, traceA3.map_smul]; rfl }
    obtain ⟨L, hL⟩ : ∃ L : Y →ₗ[K] K, L.comp fK = ℓ := by
      let S : Submodule K Y := LinearMap.range fK
      let e : X ≃ₗ[K] S := LinearEquiv.ofInjective fK hf
      obtain ⟨C, hC⟩ := S.exists_isCompl
      refine ⟨(ℓ.comp e.symm.toLinearMap).comp (S.projectionOnto C hC), LinearMap.ext fun x => by
        have hx : fK x ∈ S := ⟨x, rfl⟩
        change ℓ (e.symm ((S.projectionOnto C hC) (⟨fK x, hx⟩ : S))) = ℓ x
        rw [Submodule.projectionOnto_apply_left]; exact congrArg ℓ (e.symm_apply_apply x)⟩
    let φY : Y → (A3 K lam →ₗ[K] K) := fun y =>
      { toFun := fun a => L (a • y)
        map_add' := fun a b => by rw [add_smul, L.map_add]
        map_smul' := fun c a => by
          rw [Algebra.smul_def, mul_smul, ← hsmulY, L.map_smul]; rfl }
    refine ⟨{
      toFun := fun y => dualA3 (φY y)
      map_add' := fun y₁ y₂ => eq_of_traceA3_mul_eq h0 h1 fun z => by
        rw [add_mul, map_add, traceA3_dualA3_mul h0 h1, traceA3_dualA3_mul h0 h1,
          traceA3_dualA3_mul h0 h1]
        change L (z • (y₁ + y₂)) = L (z • y₁) + L (z • y₂)
        rw [smul_add, L.map_add]
      map_smul' := fun b y => eq_of_traceA3_mul_eq h0 h1 fun z => by
        change traceA3 (dualA3 (φY (b • y)) * z) = traceA3 ((b * dualA3 (φY y)) * z)
        rw [traceA3_dualA3_mul h0 h1, mul_assoc b, traceA3_mul_comm b, mul_assoc,
          traceA3_dualA3_mul h0 h1]
        change L (z • (b • y)) = L ((z * b) • y)
        rw [mul_smul] }, fun x => eq_of_traceA3_mul_eq h0 h1 fun z => ?_⟩
    change traceA3 (dualA3 (φY (f x)) * z) = traceA3 (g x * z)
    rw [traceA3_dualA3_mul h0 h1, traceA3_mul_comm (g x) z]
    change L (z • f x) = traceA3 (z * g x)
    rw [← f.map_smul]
    exact (LinearMap.congr_fun hL (z • x)).trans (by change traceA3 (g (z • x)) = _; rw [g.map_smul]; rfl)

private def degA3 : Fin 20 → ℕ
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => 0
  | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => 1
  | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ | ⟨10, _⟩ | ⟨11, _⟩ | ⟨12, _⟩ => 2
  | ⟨13, _⟩ | ⟨14, _⟩ | ⟨15, _⟩ | ⟨16, _⟩ => 3
  | ⟨17, _⟩ | ⟨18, _⟩ | ⟨19, _⟩ => 4
  | ⟨_ + 20, h⟩ => absurd h (by omega)

private def HasDegGE {K : Type} [CommRing K] {lam : K} (d : ℕ) (x : A3 K lam) : Prop :=
  ∀ i : Fin 20, degA3 i < d → x.fn i = 0

private lemma hasDegGE_mul {K : Type} [CommRing K] {lam : K} {d₁ d₂ : ℕ} {x y : A3 K lam}
    (hx : HasDegGE d₁ x) (hy : HasDegGE d₂ y) : HasDegGE (d₁ + d₂) (x * y) := by
  have term : ∀ (i j : Fin 20), degA3 i + degA3 j < d₁ + d₂ →
      x.fn i * y.fn j = 0 := fun i j hlt => by
    by_cases hi : degA3 i < d₁
    · rw [hx i hi, zero_mul]
    · rw [hy j (by omega), mul_zero]
  have lterm : ∀ (i j : Fin 20), degA3 i + degA3 j < d₁ + d₂ →
      lam * x.fn i * y.fn j = 0 := fun i j hlt => by
    rw [mul_assoc, term i j hlt, mul_zero]
  have az : ∀ {a b : K}, a = 0 → b = 0 → a + b = 0 := fun ha hb => by rw [ha, hb, add_zero]
  intro k hk
  change mulFn lam x.fn y.fn k = 0
  fin_cases k <;> dsimp [degA3] at hk <;> dsimp [mulFn] <;>
    repeat first
      | refine az ?_ ?_
      | exact term _ _ (by dsimp [degA3]; omega)
      | exact lterm _ _ (by dsimp [degA3]; omega)

private lemma eq_zero_of_hasDegGE_five {K : Type} [CommRing K] {lam : K} {x : A3 K lam}
    (hx : HasDegGE 5 x) : x = 0 :=
  A3.ext fun i => hx i (by fin_cases i <;> simp [degA3])

private def eA3 {K : Type} [CommRing K] {lam : K} : Fin 3 → A3 K lam
  | ⟨0, _⟩ => eb 0 | ⟨1, _⟩ => eb 1 | ⟨2, _⟩ => eb 2 | ⟨_ + 3, h⟩ => absurd h (by omega)

private def arrA3 {K : Type} [CommRing K] {lam : K} {u v : Fin 3} (a : u ⟶ v) : A3 K lam :=
  match a with
  | DoubleTypeAArrow.fwd _ _ _ => if u.val = 0 then eb 3 else eb 5
  | DoubleTypeAArrow.bwd _ _ _ => if v.val = 0 then eb 4 else eb 6

private lemma evalPath_hasDegGE {K : Type} [CommRing K] {lam : K} {u v : Fin 3}
    (p : Quiver.Path u v) : HasDegGE p.length (evalPath (eA3 (K := K) (lam := lam)) arrA3 p) := by
  induction p with
  | nil => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | @cons w t q a ih =>
    change HasDegGE (q.length + 1) (evalPath eA3 arrA3 q * arrA3 a)
    refine hasDegGE_mul ih ?_
    cases a with
    | fwd h =>
      by_cases hi : w.val = 0 <;> (intro k hk; fin_cases k <;> simp [arrA3, hi, eb, degA3] at hk ⊢)
    | bwd h =>
      by_cases hj : t.val = 0 <;> (intro k hk; fin_cases k <;> simp [arrA3, hj, eb, degA3] at hk ⊢)

private lemma span_evalPath_A3 (K : Type) [Field K] (lam : K) :
    Submodule.span K
      {x : A3 K lam | ∃ (u v : Fin 3) (p : Quiver.Path u v), x = evalPath eA3 arrA3 p} = ⊤ := by
  let a0 : (0 : Fin 3) ⟶ 1 := DoubleTypeAArrow.fwd 0 1 rfl
  let b0 : (1 : Fin 3) ⟶ 0 := DoubleTypeAArrow.bwd 1 0 rfl
  let a1 : (1 : Fin 3) ⟶ 2 := DoubleTypeAArrow.fwd 1 2 rfl
  let b1 : (2 : Fin 3) ⟶ 1 := DoubleTypeAArrow.bwd 2 1 rfl
  let S : Set (A3 K lam) :=
    {x | ∃ (u v : Fin 3) (p : Quiver.Path u v), x = evalPath eA3 arrA3 p}
  have mkP : ∀ {u v : Fin 3} (p : Quiver.Path u v) (k : Fin 20),
      evalPath eA3 arrA3 p = eb k → (eb k : A3 K lam) ∈ Submodule.span K S :=
    fun p k hk => Submodule.subset_span ⟨_, _, p, hk.symm⟩
  let P : ∀ {u v : Fin 3}, Quiver.Path u v → A3 K lam := evalPath eA3 arrA3
  have pc : ∀ {u v w : Fin 3} (q : Quiver.Path u v) (a : v ⟶ w),
      P (q.cons a) = P q * arrA3 a := fun _ _ => rfl
  have bm : ∀ j k m : Fin 20, (∀ i : Fin 20, mulFn lam (eb j).fn (eb k).fn i = (eb m).fn i) →
      (eb j : A3 K lam) * eb k = eb m := fun _ _ _ h => A3.ext h
  let p3 := (Quiver.Path.nil (a := 0)).cons a0
  let p4 := (Quiver.Path.nil (a := 1)).cons b0
  let p5 := (Quiver.Path.nil (a := 1)).cons a1
  let p6 := (Quiver.Path.nil (a := 2)).cons b1
  have h3 : P p3 = eb 3 := bm 0 3 3 fun i => by fin_cases i <;> simp [eb, mulFn]
  have h4 : P p4 = eb 4 := bm 1 4 4 fun i => by fin_cases i <;> simp [eb, mulFn]
  have h5 : P p5 = eb 5 := bm 1 5 5 fun i => by fin_cases i <;> simp [eb, mulFn]
  have h6 : P p6 = eb 6 := bm 2 6 6 fun i => by fin_cases i <;> simp [eb, mulFn]
  have h7 : P (p3.cons b0) = eb 7 := by
    rw [pc, h3]; exact bm 3 4 7 fun i => by fin_cases i <;> simp [eb, mulFn]
  have h8 : P (p3.cons a1) = eb 8 := by
    rw [pc, h3]; exact bm 3 5 8 fun i => by fin_cases i <;> simp [eb, mulFn]
  have h9 : P (p4.cons a0) = eb 9 := by
    rw [pc, h4]; exact bm 4 3 9 fun i => by fin_cases i <;> simp [eb, mulFn]
  have h10 : P (p5.cons b1) = eb 10 := by
    rw [pc, h5]; exact bm 5 6 10 fun i => by fin_cases i <;> simp [eb, mulFn]
  have h11 : P (p6.cons b0) = eb 11 := by
    rw [pc, h6]; exact bm 6 4 11 fun i => by fin_cases i <;> simp [eb, mulFn]
  have h12 : P (p6.cons a1) = eb 12 := by
    rw [pc, h6]; exact bm 6 5 12 fun i => by fin_cases i <;> simp [eb, mulFn]
  have h13 : P ((p3.cons b0).cons a0) = eb 13 := by
    rw [pc, h7]; exact bm 7 3 13 fun i => by fin_cases i <;> simp [eb, mulFn]
  have h14 : P ((p4.cons a0).cons b0) = eb 14 := by
    rw [pc, h9]; exact bm 9 4 14 fun i => by fin_cases i <;> simp [eb, mulFn]
  have h15 : P ((p5.cons b1).cons a1) = eb 15 := by
    rw [pc, h10]; exact bm 10 5 15 fun i => by fin_cases i <;> simp [eb, mulFn]
  have h16 : P ((p6.cons a1).cons b1) = eb 16 := by
    rw [pc, h12]; exact bm 12 6 16 fun i => by fin_cases i <;> simp [eb, mulFn]
  have h17 : P (((p3.cons b0).cons a0).cons b0) = eb 17 := by
    rw [pc, h13]; exact bm 13 4 17 fun i => by fin_cases i <;> simp [eb, mulFn]
  have h18 : P (((p4.cons a0).cons b0).cons a0) = eb 18 := by
    rw [pc, h14]; exact bm 14 3 18 fun i => by fin_cases i <;> simp [eb, mulFn]
  have h19 : P (((p6.cons a1).cons b1).cons a1) = eb 19 := by
    rw [pc, h16]; exact bm 16 5 19 fun i => by fin_cases i <;> simp [eb, mulFn]
  have heb : ∀ k : Fin 20, (eb k : A3 K lam) ∈ Submodule.span K S := fun k => by
    fin_cases k
    exacts [mkP (Quiver.Path.nil (a := 0)) 0 rfl, mkP (Quiver.Path.nil (a := 1)) 1 rfl,
      mkP (Quiver.Path.nil (a := 2)) 2 rfl, mkP p3 3 h3, mkP p4 4 h4, mkP p5 5 h5, mkP p6 6 h6,
      mkP _ 7 h7, mkP _ 8 h8, mkP _ 9 h9, mkP _ 10 h10, mkP _ 11 h11, mkP _ 12 h12,
      mkP _ 13 h13, mkP _ 14 h14, mkP _ 15 h15, mkP _ 16 h16, mkP _ 17 h17, mkP _ 18 h18,
      mkP _ 19 h19]
  rw [eq_top_iff]
  intro x _
  rw [A3_eq_sum x]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (heb k)

private lemma admissible_A3 (K : Type) [Field K] (lam : K) :
    IsAdmissibleDoubleTypeAAlgebra K 3 (A3 K lam) := by
  refine ⟨eA3, arrA3, ?_, ?_, ?_, ?_, ⟨5, by omega, fun u v p hp =>
      eq_zero_of_hasDegGE_five fun i hi => evalPath_hasDegGE p i (lt_of_lt_of_le hi hp)⟩,
    ?_, ?_⟩
  · intro v; fin_cases v <;> exact A3.ext fun i => by change mulFn lam (eA3 _).fn (eA3 _).fn i = _; fin_cases i <;> simp [eA3, eb, mulFn]
  · intro u v huv
    fin_cases u <;> fin_cases v <;> (try exact absurd rfl huv) <;>
      exact A3.ext fun i => by change mulFn lam (eA3 _).fn (eA3 _).fn i = 0; fin_cases i <;> simp [eA3, eb, mulFn]
  · refine A3.ext fun i => ?_
    rw [Fin.sum_univ_three]
    change (eA3 (K := K) (lam := lam) 0).fn i + (eA3 1).fn i + (eA3 2).fn i = oneFn i
    fin_cases i <;> simp [eA3, eb, oneFn]
  · intro u v a
    cases a with
    | fwd h =>
      fin_cases u <;> fin_cases v <;> simp at h <;>
        exact ⟨A3.ext fun k => by change mulFn lam (eA3 _).fn (arrA3 _).fn k = _; fin_cases k <;> simp [eA3, arrA3, eb, mulFn],
               A3.ext fun k => by change mulFn lam (arrA3 _).fn (eA3 _).fn k = _; fin_cases k <;> simp [eA3, arrA3, eb, mulFn]⟩
    | bwd h =>
      fin_cases u <;> fin_cases v <;> simp at h <;>
        exact ⟨A3.ext fun k => by change mulFn lam (eA3 _).fn (arrA3 _).fn k = _; fin_cases k <;> simp [eA3, arrA3, eb, mulFn],
               A3.ext fun k => by change mulFn lam (arrA3 _).fn (eA3 _).fn k = _; fin_cases k <;> simp [eA3, arrA3, eb, mulFn]⟩
  · exact span_evalPath_A3 K lam
  · have hrad : ∀ x ∈ Submodule.span K
        {x : A3 K lam | ∃ (u v : Fin 3) (p : Quiver.Path u v),
          2 ≤ p.length ∧ x = evalPath eA3 arrA3 p}, HasDegGE 2 x := fun x hx => by
      refine Submodule.span_induction ?_ (fun _ _ => rfl)
        (fun a b _ _ ha hb i hi => by change a.fn i + b.fn i = 0; rw [ha i hi, hb i hi, add_zero])
        (fun c a _ ha i hi => by change c * a.fn i = 0; rw [ha i hi, mul_zero]) hx
      rintro _ ⟨u, v, p, hp, rfl⟩ i hi
      exact evalPath_hasDegGE p i (lt_of_lt_of_le hi hp)
    refine ⟨fun v hv => ?_, fun {u v} a ha => ?_⟩
    · fin_cases v
      · exact one_ne_zero (hrad _ hv 0 (by simp [degA3]))
      · exact one_ne_zero (hrad _ hv 1 (by simp [degA3]))
      · exact one_ne_zero (hrad _ hv 2 (by simp [degA3]))
    · cases a with
      | fwd h =>
        fin_cases u <;> fin_cases v <;> simp at h
        · exact one_ne_zero (hrad _ ha 3 (by simp [degA3]))
        · exact one_ne_zero (hrad _ ha 5 (by simp [degA3]))
      | bwd h =>
        fin_cases u <;> fin_cases v <;> simp at h
        · exact one_ne_zero (hrad _ ha 4 (by simp [degA3]))
        · exact one_ne_zero (hrad _ ha 6 (by simp [degA3]))

private lemma mem_ring_jacobson_iff {R : Type} [Ring R] {x : R} :
    x ∈ Ring.jacobson R ↔ ∀ y : R, ∃ z : R, z * y * x + z - 1 = 0 := by
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
  refine ⟨fun hx y => ?_, fun hx m hm => ?_⟩
  · let I : Ideal R := Ideal.span {y * x + 1}
    have htop : I = ⊤ := by
      by_contra hne
      obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hne
      have h1 : y * x + 1 ∈ m := hIm (Ideal.subset_span rfl)
      have h2 : y * x ∈ m := m.smul_mem y (hx m hm)
      have h3 : (1 : R) ∈ m := by simpa using m.sub_mem h1 h2
      exact hm.ne_top ((Ideal.eq_top_of_isUnit_mem m h3 isUnit_one))
    have h1 : (1 : R) ∈ Ideal.span {y * x + 1} := by change 1 ∈ I; rw [htop]; trivial
    obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp h1
    change z * (y * x + 1) = 1 at hz
    refine ⟨z, ?_⟩
    rw [mul_add, mul_one, ← mul_assoc] at hz
    exact sub_eq_zero.mpr hz
  · by_contra hxm
    have hlt : m < m ⊔ Ideal.span {x} :=
      lt_of_le_of_ne le_sup_left fun heq =>
        hxm ((heq ▸ le_sup_right : Ideal.span {x} ≤ m) (Submodule.subset_span rfl))
    have htop : m ⊔ Ideal.span {x} = ⊤ := hm.1.2 _ hlt
    have h1 : (1 : R) ∈ m ⊔ Ideal.span {x} := by rw [htop]; trivial
    rw [Submodule.mem_sup] at h1
    obtain ⟨a, ha, b, hb, hab⟩ := h1
    obtain ⟨w, rfl⟩ := Submodule.mem_span_singleton.mp hb
    change a + w * x = 1 at hab
    obtain ⟨z, hz⟩ := hx (-w)
    have ha_eq : a = (-w) * x + 1 := by
      calc a = a + w * x - w * x := by abel
        _ = 1 - w * x := by rw [hab]
        _ = (-w) * x + 1 := by rw [neg_mul]; abel
    have hza : z * a = 1 := by
      rw [ha_eq, mul_add, mul_one, ← mul_assoc]
      exact sub_eq_zero.mp hz
    have h1m : (1 : R) ∈ m := hza ▸ m.smul_mem z ha
    exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m h1m isUnit_one)

private lemma loewyLengthLE_A3 (K : Type) [Field K] (lam : K) :
    Ring.jacobson (A3 K lam) ^ 5 = ⊥ := by
  have hjac : ∀ x ∈ Ring.jacobson (A3 K lam), HasDegGE 1 x := fun x hx => by
    rw [mem_ring_jacobson_iff] at hx
    have hv : ∀ (i : Fin 20), i = 0 ∨ i = 1 ∨ i = 2 → x.fn i = 0 := fun i hi => by
      by_contra hne
      obtain ⟨z, hz⟩ := hx (-(x.fn i)⁻¹ • eb i)
      have hcoord : (z * (-(x.fn i)⁻¹ • eb i) * x + z - 1).fn i = 0 := by rw [hz]; rfl
      rcases hi with rfl | rfl | rfl <;>
        (simp [show ∀ a : A3 K lam, ∀ j, (-a).fn j = -a.fn j from fun _ _ => rfl,
           mulFn, eb, oneFn] at hcoord
         field_simp [hne] at hcoord
         exact one_ne_zero (by linear_combination -hcoord))
    intro i hi
    fin_cases i <;> simp [degA3] at hi
    · exact hv 0 (Or.inl rfl)
    · exact hv 1 (Or.inr (Or.inl rfl))
    · exact hv 2 (Or.inr (Or.inr rfl))
  have hpow : ∀ d : ℕ, d ≤ 5 → ∀ x ∈ Ring.jacobson (A3 K lam) ^ d, HasDegGE d x := by
    intro d _
    induction d with
    | zero => intro _ _ i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ d ih =>
      intro x hx
      exact Submodule.mul_induction_on (hx : x ∈ Ring.jacobson (A3 K lam) ^ d * Ring.jacobson (A3 K lam))
        (fun a ha b hb => hasDegGE_mul (ih (by omega) a ha) (hjac b hb))
        (fun a b ha hb i hi => by simp [ha i hi, hb i hi])
      -- note: mul_induction_on closes all goals
  rw [eq_bot_iff]
  intro x hx
  exact eq_zero_of_hasDegGE_five (hpow 5 le_rfl x hx)

private lemma isNilpotent_A3_iff {K : Type} [Field K] {lam : K} (x : A3 K lam) :
    IsNilpotent x ↔ HasDegGE 1 x := by
  refine ⟨fun ⟨k, hk⟩ i hi => ?_, fun hx => ⟨5, eq_zero_of_hasDegGE_five ?_⟩⟩
  · have hpk : ∀ m : ℕ, (x ^ m).fn 0 = x.fn 0 ^ m ∧ (x ^ m).fn 1 = x.fn 1 ^ m ∧
        (x ^ m).fn 2 = x.fn 2 ^ m := fun m => by
      induction m with
      | zero => simp [oneFn]
      | succ m ih =>
        simp only [pow_succ]
        exact ⟨by change (x ^ m).fn 0 * x.fn 0 = _; rw [ih.1],
               by change (x ^ m).fn 1 * x.fn 1 = _; rw [ih.2.1],
               by change (x ^ m).fn 2 * x.fn 2 = _; rw [ih.2.2]⟩
    fin_cases i <;> simp [degA3] at hi
    · exact eq_zero_of_pow_eq_zero ((hpk k).1.symm.trans (by rw [hk]; rfl))
    · exact eq_zero_of_pow_eq_zero ((hpk k).2.1.symm.trans (by rw [hk]; rfl))
    · exact eq_zero_of_pow_eq_zero ((hpk k).2.2.symm.trans (by rw [hk]; rfl))
  · have : ∀ m : ℕ, HasDegGE m (x ^ m) := fun m => by
      induction m with
      | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
      | succ m ih => rw [pow_succ]; exact hasDegGE_mul ih hx
    exact this 5

private lemma map_nilp {K : Type} [Field K] {lam mu : K} (f : A3 K lam ≃ₐ[K] A3 K mu)
    {x : A3 K lam} (hx : HasDegGE 1 x) : HasDegGE 1 (f x) :=
  (isNilpotent_A3_iff (f x)).mp <| by
    obtain ⟨k, hk⟩ := (isNilpotent_A3_iff x).mpr hx
    exact ⟨k, by rw [← map_pow, hk, map_zero]⟩

private lemma eb1_idem {K : Type} [Field K] {lam : K} :
    (eb 1 : A3 K lam) * eb 1 = eb 1 :=
  A3.ext fun i => by fin_cases i <;> simp [eb, mulFn]

private lemma eb9_fac {K : Type} [Field K] {lam : K} :
    (eb 4 : A3 K lam) * eb 3 = eb 9 ∧ (eb 1 : A3 K lam) * eb 9 * eb 1 = eb 9 :=
  ⟨A3.ext fun i => by fin_cases i <;> simp [eb, mulFn],
   A3.ext fun i => by fin_cases i <;> simp [eb, mulFn]⟩

private lemma eb10_fac {K : Type} [Field K] {lam : K} :
    (eb 5 : A3 K lam) * eb 6 = eb 10 ∧ (eb 1 : A3 K lam) * eb 10 * eb 1 = eb 10 :=
  ⟨A3.ext fun i => by fin_cases i <;> simp [eb, mulFn],
   A3.ext fun i => by fin_cases i <;> simp [eb, mulFn]⟩

private lemma iso_A3_central {K : Type} [Field K] {lam mu : K}
    (h1 : 1 - lam ^ 2 ≠ 0) (f : A3 K lam ≃ₐ[K] A3 K mu) :
    (f (eb 1)).fn 0 = 0 ∧ (f (eb 1)).fn 1 = 1 ∧ (f (eb 1)).fn 2 = 0 := by
  let u : A3 K mu := f (eb 1)
  have hu_idem : u * u = u := by
    simp only [u, ← map_mul, eb1_idem]
  have hu01 : ∀ v : Fin 20, v = 0 ∨ v = 1 ∨ v = 2 → u.fn v = 0 ∨ u.fn v = 1 := fun v hv => by
    have hc : (u * u).fn v = u.fn v := by rw [hu_idem]
    have hsq : u.fn v * (u.fn v - 1) = 0 := by
      rcases hv with rfl | rfl | rfl <;>
        (change u.fn _ * u.fn _ = u.fn _ at hc; linear_combination hc)
    exact (mul_eq_zero.mp hsq).imp id sub_eq_zero.mp
  have hlocal : ∀ w : A3 K mu, ∃ c : K, HasDegGE 1 (u * w * u - c • u) := fun w => by
    let z := f.symm w
    refine ⟨z.fn 1, ?_⟩
    have hz : HasDegGE 1 ((eb 1 : A3 K lam) * z * eb 1 - z.fn 1 • eb 1) := by
      intro i hi; fin_cases i <;> simp [degA3] at hi <;> simp [mulFn, eb]
    have hmap := map_nilp f hz
    simpa [u, z, map_sub, map_mul, map_smul] using hmap
  have hnot2 : ∀ v₁ v₂ : Fin 20, v₁ ≠ v₂ →
      (v₁ = 0 ∨ v₁ = 1 ∨ v₁ = 2) → (v₂ = 0 ∨ v₂ = 1 ∨ v₂ = 2) →
      ¬ (u.fn v₁ = 1 ∧ u.fn v₂ = 1) := fun v₁ v₂ hne hv₁ hv₂ ⟨h₁, h₂⟩ => by
    obtain ⟨c, hc⟩ := hlocal (eb v₁)
    have hc1 : c = 1 := by
      rcases hv₁ with rfl | rfl | rfl
      · have := hc 0 (by simp [degA3]); simp [mulFn, eb, h₁] at this; linear_combination -this
      · have := hc 1 (by simp [degA3]); simp [mulFn, eb, h₁] at this; linear_combination -this
      · have := hc 2 (by simp [degA3]); simp [mulFn, eb, h₁] at this; linear_combination -this
    rcases hv₂ with rfl | rfl | rfl
    · have := hc 0 (by simp [degA3]); simp [mulFn, eb, h₂, hc1, Ne.symm hne] at this
    · have := hc 1 (by simp [degA3]); simp [mulFn, eb, h₂, hc1, Ne.symm hne] at this
    · have := hc 2 (by simp [degA3]); simp [mulFn, eb, h₂, hc1, Ne.symm hne] at this
  have hne000 : ¬ (u.fn 0 = 0 ∧ u.fn 1 = 0 ∧ u.fn 2 = 0) := fun ⟨a0, a1, a2⟩ => by
    have hnil : HasDegGE 1 u := fun i hi => by
      fin_cases i <;> simp [degA3] at hi; exacts [a0, a1, a2]
    obtain ⟨k, hk⟩ := (isNilpotent_A3_iff u).mpr hnil
    have hup : ∀ m : ℕ, 1 ≤ m → u ^ m = u := fun m hm => by
      induction m with
      | zero => omega
      | succ m ih =>
        rcases m with _ | m
        · exact pow_one u
        · rw [pow_succ, ih (by omega), hu_idem]
    have hu0 : u = 0 := by
      rcases k with _ | k
      · have h10 : (1 : K) = 0 := by
          change (1 : A3 K mu).fn 0 = 0; rw [← pow_zero u, hk]; rfl
        exact (one_ne_zero h10).elim
      · rw [← hup (k + 1) (by omega), hk]
    have heb1 : (eb 1 : A3 K lam) = 0 := f.injective (hu0.trans (map_zero f).symm)
    exact one_ne_zero (show (eb 1 : A3 K lam).fn 1 = 0 by rw [heb1]; rfl)
  have hf9_deg2 : HasDegGE 2 (f (eb 9)) := by
    have : f (eb 9) = f (eb 4) * f (eb 3) := by rw [← map_mul, eb9_fac.1]
    rw [this]
    exact hasDegGE_mul (map_nilp f fun i hi => by fin_cases i <;> simp [degA3, eb] at hi ⊢)
      (map_nilp f fun i hi => by fin_cases i <;> simp [degA3, eb] at hi ⊢)
  have hf10_deg2 : HasDegGE 2 (f (eb 10)) := by
    have : f (eb 10) = f (eb 5) * f (eb 6) := by rw [← map_mul, eb10_fac.1]
    rw [this]
    exact hasDegGE_mul (map_nilp f fun i hi => by fin_cases i <;> simp [degA3, eb] at hi ⊢)
      (map_nilp f fun i hi => by fin_cases i <;> simp [degA3, eb] at hi ⊢)
  have hf9_u : f (eb 9) = u * f (eb 9) * u := by
    simp only [u, ← map_mul, eb9_fac.2]
  have hf10_u : f (eb 10) = u * f (eb 10) * u := by
    simp only [u, ← map_mul, eb10_fac.2]
  have hno_lin : ∀ a d : K, (a ≠ 0 ∨ d ≠ 0) →
      ¬ ((a • (eb 9 : A3 K lam) + d • eb 10) * eb 9 = 0 ∧
         (a • (eb 9 : A3 K lam) + d • eb 10) * eb 10 = 0) := fun a d had ⟨e1, e2⟩ => by
    have c1 : a + lam * d = 0 := by
      have : ((a • (eb 9 : A3 K lam) + d • eb 10) * eb 9).fn 18 = 0 := by rw [e1]; rfl
      change mulFn lam (a • (eb 9 : A3 K lam).fn + d • (eb 10 : A3 K lam).fn) (eb 9).fn 18 = 0
        at this
      simpa [mulFn, eb, mul_comm lam d] using this
    have c2 : lam * a + d = 0 := by
      have : ((a • (eb 9 : A3 K lam) + d • eb 10) * eb 10).fn 18 = 0 := by rw [e2]; rfl
      change mulFn lam (a • (eb 9 : A3 K lam).fn + d • (eb 10 : A3 K lam).fn) (eb 10).fn 18 = 0
        at this
      simpa [mulFn, eb] using this
    have ha : a = 0 := (mul_eq_zero.mp (show (1 - lam ^ 2) * a = 0 by
      linear_combination c1 - lam * c2)).resolve_left h1
    have hd : d = 0 := by rw [ha, mul_zero, zero_add] at c2; exact c2
    exact had.elim (fun h => h ha) (fun h => h hd)
  have hnot100 : ¬ (u.fn 0 = 1 ∧ u.fn 1 = 0 ∧ u.fn 2 = 0) := fun ⟨a0, a1, a2⟩ => by
    have hsupp : ∀ w : A3 K mu, HasDegGE 2 w → w = u * w * u →
        ∀ i : Fin 20, degA3 i < 3 → i ≠ 7 → w.fn i = 0 := fun w hw hwu i hi hne => by
      by_cases h2 : degA3 i < 2
      · exact hw i h2
      · rw [hwu]
        change mulFn mu (mulFn mu u.fn w.fn) u.fn i = 0
        have hw0 := hw 0 (by simp [degA3]); have hw1 := hw 1 (by simp [degA3])
        have hw2 := hw 2 (by simp [degA3]); have hw3 := hw 3 (by simp [degA3])
        have hw4 := hw 4 (by simp [degA3]); have hw5 := hw 5 (by simp [degA3])
        have hw6 := hw 6 (by simp [degA3])
        fin_cases i <;> simp [degA3] at h2 hi hne <;>
          simp [mulFn, a0, a1, a2, hw0, hw1, hw2, hw3, hw4, hw5, hw6]
    let x := f (eb 9); let y := f (eb 10)
    obtain ⟨a, d, had, h7⟩ : ∃ a d : K, (a ≠ 0 ∨ d ≠ 0) ∧ a * x.fn 7 + d * y.fn 7 = 0 := by
      by_cases hx7 : x.fn 7 = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hx7]⟩
      · exact ⟨y.fn 7, -x.fn 7, Or.inr (neg_ne_zero.mpr hx7), by ring⟩
    have hz3 : HasDegGE 3 (a • x + d • y) := fun i hi => by
      change a * x.fn i + d * y.fn i = 0
      by_cases h : i = 7
      · subst h; exact h7
      · rw [hsupp x hf9_deg2 hf9_u i hi h, hsupp y hf10_deg2 hf10_u i hi h]; ring
    refine hno_lin a d had ⟨f.injective ?_, f.injective ?_⟩
    · simp only [map_mul, map_add, map_smul, map_zero]
      exact eq_zero_of_hasDegGE_five (hasDegGE_mul hz3 hf9_deg2)
    · simp only [map_mul, map_add, map_smul, map_zero]
      exact eq_zero_of_hasDegGE_five (hasDegGE_mul hz3 hf10_deg2)
  have hnot001 : ¬ (u.fn 0 = 0 ∧ u.fn 1 = 0 ∧ u.fn 2 = 1) := fun ⟨a0, a1, a2⟩ => by
    have hsupp : ∀ w : A3 K mu, HasDegGE 2 w → w = u * w * u →
        ∀ i : Fin 20, degA3 i < 3 → i ≠ 12 → w.fn i = 0 := fun w hw hwu i hi hne => by
      by_cases h2 : degA3 i < 2
      · exact hw i h2
      · rw [hwu]
        change mulFn mu (mulFn mu u.fn w.fn) u.fn i = 0
        have hw0 := hw 0 (by simp [degA3]); have hw1 := hw 1 (by simp [degA3])
        have hw2 := hw 2 (by simp [degA3]); have hw3 := hw 3 (by simp [degA3])
        have hw4 := hw 4 (by simp [degA3]); have hw5 := hw 5 (by simp [degA3])
        have hw6 := hw 6 (by simp [degA3])
        fin_cases i <;> simp [degA3] at h2 hi hne <;>
          simp [mulFn, a0, a1, a2, hw0, hw1, hw2, hw3, hw4, hw5, hw6]
    let x := f (eb 9); let y := f (eb 10)
    obtain ⟨a, d, had, h12⟩ : ∃ a d : K, (a ≠ 0 ∨ d ≠ 0) ∧ a * x.fn 12 + d * y.fn 12 = 0 := by
      by_cases hx12 : x.fn 12 = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hx12]⟩
      · exact ⟨y.fn 12, -x.fn 12, Or.inr (neg_ne_zero.mpr hx12), by ring⟩
    have hz3 : HasDegGE 3 (a • x + d • y) := fun i hi => by
      change a * x.fn i + d * y.fn i = 0
      by_cases h : i = 12
      · subst h; exact h12
      · rw [hsupp x hf9_deg2 hf9_u i hi h, hsupp y hf10_deg2 hf10_u i hi h]; ring
    refine hno_lin a d had ⟨f.injective ?_, f.injective ?_⟩
    · simp only [map_mul, map_add, map_smul, map_zero]
      exact eq_zero_of_hasDegGE_five (hasDegGE_mul hz3 hf9_deg2)
    · simp only [map_mul, map_add, map_smul, map_zero]
      exact eq_zero_of_hasDegGE_five (hasDegGE_mul hz3 hf10_deg2)
  rcases hu01 0 (Or.inl rfl) with a0 | a0 <;>
    rcases hu01 1 (Or.inr (Or.inl rfl)) with a1 | a1 <;>
    rcases hu01 2 (Or.inr (Or.inr rfl)) with a2 | a2
  · exact (hne000 ⟨a0, a1, a2⟩).elim
  · exact (hnot001 ⟨a0, a1, a2⟩).elim
  · exact ⟨a0, a1, a2⟩
  · exact (hnot2 1 2 (by omega) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) ⟨a1, a2⟩).elim
  · exact (hnot100 ⟨a0, a1, a2⟩).elim
  · exact (hnot2 0 2 (by omega) (Or.inl rfl) (Or.inr (Or.inr rfl)) ⟨a0, a2⟩).elim
  · exact (hnot2 0 1 (by omega) (Or.inl rfl) (Or.inr (Or.inl rfl)) ⟨a0, a1⟩).elim
  · exact (hnot2 0 1 (by omega) (Or.inl rfl) (Or.inr (Or.inl rfl)) ⟨a0, a1⟩).elim

private lemma iso_A3_sq_eq {K : Type} [Field K] {lam mu : K}
    (h1 : 1 - lam ^ 2 ≠ 0) (g1 : 1 - mu ^ 2 ≠ 0) (f : A3 K lam ≃ₐ[K] A3 K mu) :
    lam ^ 2 = mu ^ 2 := by
  let u : A3 K mu := f (eb 1)
  have hu010 : u.fn 0 = 0 ∧ u.fn 1 = 1 ∧ u.fn 2 = 0 := iso_A3_central h1 f
  have hf9_deg2 : HasDegGE 2 (f (eb 9)) := by
    rw [show f (eb 9) = f (eb 4) * f (eb 3) by rw [← map_mul, eb9_fac.1]]
    exact hasDegGE_mul (map_nilp f fun i hi => by fin_cases i <;> simp [degA3, eb] at hi ⊢)
      (map_nilp f fun i hi => by fin_cases i <;> simp [degA3, eb] at hi ⊢)
  have hf10_deg2 : HasDegGE 2 (f (eb 10)) := by
    rw [show f (eb 10) = f (eb 5) * f (eb 6) by rw [← map_mul, eb10_fac.1]]
    exact hasDegGE_mul (map_nilp f fun i hi => by fin_cases i <;> simp [degA3, eb] at hi ⊢)
      (map_nilp f fun i hi => by fin_cases i <;> simp [degA3, eb] at hi ⊢)
  have hf9_u : f (eb 9) = u * f (eb 9) * u := by simp only [u, ← map_mul, eb9_fac.2]
  have hf10_u : f (eb 10) = u * f (eb 10) * u := by simp only [u, ← map_mul, eb10_fac.2]
  -- Intrinsic pair vp = lam * b9 - b10 and vm = b9 - lam * b10.
  have hsupp010 : ∀ w : A3 K mu, HasDegGE 2 w → w = u * w * u →
      ∀ i : Fin 20, degA3 i < 3 → i ≠ 9 → i ≠ 10 → w.fn i = 0 := fun w hw hwu i hi h9 h10 => by
    by_cases h2 : degA3 i < 2
    · exact hw i h2
    · rw [hwu]
      change mulFn mu (mulFn mu u.fn w.fn) u.fn i = 0
      have hw0 := hw 0 (by simp [degA3]); have hw1 := hw 1 (by simp [degA3])
      have hw2 := hw 2 (by simp [degA3]); have hw3 := hw 3 (by simp [degA3])
      have hw4 := hw 4 (by simp [degA3]); have hw5 := hw 5 (by simp [degA3])
      have hw6 := hw 6 (by simp [degA3])
      fin_cases i <;> simp [degA3] at h2 hi h9 h10 <;>
        simp [mulFn, hu010.1, hu010.2.2, hw0, hw1, hw2, hw3, hw4, hw5, hw6]
  let vp : A3 K lam := lam • eb 9 - eb 10
  let vm : A3 K lam := eb 9 - lam • eb 10
  let xp : A3 K mu := f vp
  let xm : A3 K mu := f vm
  have hlin_comb : ∀ (c d : K),
      ∀ i : Fin 20, degA3 i < 3 → i ≠ 9 → i ≠ 10 →
        (f (c • eb 9 - d • eb 10)).fn i = 0 := fun c d i hi h9 h10 => by
    simp only [map_sub, map_smul]
    change c * (f (eb 9)).fn i - d * (f (eb 10)).fn i = 0
    rw [hsupp010 _ hf9_deg2 hf9_u i hi h9 h10, hsupp010 _ hf10_deg2 hf10_u i hi h9 h10]; ring
  have hxp0 : ∀ i : Fin 20, degA3 i < 3 → i ≠ 9 → i ≠ 10 → xp.fn i = 0 := by
    simpa [xp, vp] using hlin_comb lam 1
  have hxm0 : ∀ i : Fin 20, degA3 i < 3 → i ≠ 9 → i ≠ 10 → xm.fn i = 0 := by
    simpa [xm, vm] using hlin_comb 1 lam
  have hrank1 : ∀ (v : A3 K lam) (k : Fin 20),
      (∀ i : Fin 20, degA3 i < 3 → i ≠ 9 → i ≠ 10 → (f v).fn i = 0) →
      (∀ y : A3 K lam, HasDegGE 1 y →
        ∀ i : Fin 20, degA3 i < 4 → i ≠ k → (v * y).fn i = 0) →
      (f v).fn 9 + mu * (f v).fn 10 = 0 ∨ mu * (f v).fn 9 + (f v).fn 10 = 0 :=
    fun v k hfv0 hvk => by
      let y₁ := f.symm (eb 4); let y₂ := f.symm (eb 5)
      have hy₁ : HasDegGE 1 y₁ :=
        map_nilp f.symm fun i hi => by fin_cases i <;> simp [degA3, eb] at hi ⊢
      have hy₂ : HasDegGE 1 y₂ :=
        map_nilp f.symm fun i hi => by fin_cases i <;> simp [degA3, eb] at hi ⊢
      obtain ⟨a₁, a₂, ha, hkill⟩ :
          ∃ a₁ a₂ : K, (a₁ ≠ 0 ∨ a₂ ≠ 0) ∧ a₁ * (v * y₁).fn k + a₂ * (v * y₂).fn k = 0 := by
        by_cases h : (v * y₁).fn k = 0
        · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h]⟩
        · exact ⟨(v * y₂).fn k, -(v * y₁).fn k, Or.inr (neg_ne_zero.mpr h), by ring⟩
      have hz4 : HasDegGE 4 (a₁ • (v * y₁) + a₂ • (v * y₂)) := fun i hi => by
        change a₁ * (v * y₁).fn i + a₂ * (v * y₂).fn i = 0
        by_cases hik : i = k
        · subst hik; exact hkill
        · rw [hvk y₁ hy₁ i hi hik, hvk y₂ hy₂ i hi hik]; ring
      let w : A3 K mu := a₁ • (f v * eb 4) + a₂ • (f v * eb 5)
      have hw_eq : w = f (a₁ • (v * y₁) + a₂ • (v * y₂)) := by
        simp [w, y₁, y₂, map_add, map_smul, map_mul]
      have hw_ann : ∀ t : A3 K mu, HasDegGE 1 t → w * t = 0 := fun t ht => by
        rw [hw_eq, show t = f (f.symm t) from (f.apply_symm_apply t).symm, ← map_mul]
        rw [eq_zero_of_hasDegGE_five (hasDegGE_mul hz4 (map_nilp f.symm ht)), map_zero]
      have hb3 := hw_ann (eb 3) fun i hi => by fin_cases i <;> simp [degA3, eb] at hi ⊢
      have hb6 := hw_ann (eb 6) fun i hi => by fin_cases i <;> simp [degA3, eb] at hi ⊢
      have heq1 : w.fn 14 = 0 := by
        have : (w * eb 3).fn 18 = 0 := by rw [hb3]; rfl
        change mulFn mu w.fn (eb 3).fn 18 = 0 at this; simpa [mulFn, eb] using this
      have heq2 : w.fn 15 = 0 := by
        have : (w * eb 6).fn 18 = 0 := by rw [hb6]; rfl
        change mulFn mu w.fn (eb 6).fn 18 = 0 at this; simpa [mulFn, eb] using this
      have hw14 : w.fn 14 = a₁ * ((f v).fn 9 + mu * (f v).fn 10) := by
        change a₁ * mulFn mu (f v).fn (eb 4).fn 14 + a₂ * mulFn mu (f v).fn (eb 5).fn 14 = _
        simp [mulFn, eb]
      have hw15 : w.fn 15 = a₂ * (mu * (f v).fn 9 + (f v).fn 10) := by
        change a₁ * mulFn mu (f v).fn (eb 4).fn 15 + a₂ * mulFn mu (f v).fn (eb 5).fn 15 = _
        simp [mulFn, eb]
      rcases ha with ha₁ | ha₂
      · exact Or.inl ((mul_eq_zero.mp (hw14.symm.trans heq1)).resolve_left ha₁)
      · exact Or.inr ((mul_eq_zero.mp (hw15.symm.trans heq2)).resolve_left ha₂)
  have hxp_line : xp.fn 9 + mu * xp.fn 10 = 0 ∨ mu * xp.fn 9 + xp.fn 10 = 0 := by
    refine hrank1 vp 15 hxp0 fun y hy i hi hik => ?_
    change mulFn lam (lam • (eb 9 : A3 K lam).fn - (eb 10 : A3 K lam).fn) y.fn i = 0
    have hy0 := hy 0 (by simp [degA3]); have hy1 := hy 1 (by simp [degA3])
    have hy2 := hy 2 (by simp [degA3])
    fin_cases i <;> dsimp [degA3] at hi <;> (try omega) <;> (try exact absurd rfl hik) <;>
      simp [mulFn, eb, hy0, hy1, hy2]
  have hxm_line : xm.fn 9 + mu * xm.fn 10 = 0 ∨ mu * xm.fn 9 + xm.fn 10 = 0 := by
    refine hrank1 vm 14 hxm0 fun y hy i hi hik => ?_
    change mulFn lam ((eb 9 : A3 K lam).fn - lam • (eb 10 : A3 K lam).fn) y.fn i = 0
    have hy0 := hy 0 (by simp [degA3]); have hy1 := hy 1 (by simp [degA3])
    have hy2 := hy 2 (by simp [degA3])
    fin_cases i <;> dsimp [degA3] at hi <;> (try omega) <;> (try exact absurd rfl hik) <;>
      simp [mulFn, eb, hy0, hy1, hy2]
  -- Quadratic identities in A3 K lam transported to A3 K mu.
  have hvp_eq_vm : xp * xp = xm * xm := by
    simp only [xp, xm, ← map_mul]
    refine congrArg f (A3.ext fun i => ?_)
    change mulFn lam vp.fn vp.fn i = mulFn lam vm.fn vm.fn i
    fin_cases i <;> simp [vp, vm, mulFn, eb]; ring
  have hvp_vm : xp * xm = lam • (xp * xp) := by
    simp only [xp, xm, ← map_mul, ← map_smul]
    refine congrArg f (A3.ext fun i => ?_)
    change mulFn lam vp.fn vm.fn i = lam * mulFn lam vp.fn vp.fn i
    fin_cases i <;> simp [vp, vm, mulFn, eb]; ring
  have hxp_sq_ne : xp * xp ≠ 0 := fun h0 => by
    have hv0 : vp * vp = 0 := f.injective (by rw [map_mul, h0, map_zero])
    have : (vp * vp).fn 18 = 0 := by rw [hv0]; rfl
    change mulFn lam vp.fn vp.fn 18 = 0 at this
    simp [vp, mulFn, eb] at this
    exact h1 (by linear_combination this)
  have hprod18 : ∀ a b : A3 K mu,
      (∀ i : Fin 20, degA3 i < 3 → i ≠ 9 → i ≠ 10 → a.fn i = 0) →
      (∀ i : Fin 20, degA3 i < 3 → i ≠ 9 → i ≠ 10 → b.fn i = 0) →
      (a * b).fn 18 =
        a.fn 9 * b.fn 9 + mu * a.fn 9 * b.fn 10 + mu * a.fn 10 * b.fn 9 + a.fn 10 * b.fn 10 :=
    fun a b ha hb => by
      change mulFn mu a.fn b.fn 18 = _
      simp [mulFn, ha 1 (by simp [degA3]) (by omega) (by omega),
        ha 4 (by simp [degA3]) (by omega) (by omega),
        ha 5 (by simp [degA3]) (by omega) (by omega),
        hb 1 (by simp [degA3]) (by omega) (by omega),
        hb 3 (by simp [degA3]) (by omega) (by omega),
        hb 6 (by simp [degA3]) (by omega) (by omega)]
  have hxp18_ne : (xp * xp).fn 18 ≠ 0 := fun h18 => hxp_sq_ne <| A3.ext fun i => by
    by_cases hi : i = 18
    · subst hi; exact h18
    · change mulFn mu xp.fn xp.fn i = 0
      have z : ∀ j : Fin 20, degA3 j < 3 → j ≠ 9 → j ≠ 10 → xp.fn j = 0 := hxp0
      fin_cases i <;> (try exact absurd rfl hi) <;>
        simp [mulFn, z 0 (by simp [degA3]) nofun nofun, z 1 (by simp [degA3]) nofun nofun,
          z 2 (by simp [degA3]) nofun nofun, z 3 (by simp [degA3]) nofun nofun,
          z 4 (by simp [degA3]) nofun nofun, z 5 (by simp [degA3]) nofun nofun,
          z 6 (by simp [degA3]) nofun nofun, z 7 (by simp [degA3]) nofun nofun,
          z 8 (by simp [degA3]) nofun nofun, z 11 (by simp [degA3]) nofun nofun,
          z 12 (by simp [degA3]) nofun nofun]
  have eq_sq : (xp * xp).fn 18 = (xm * xm).fn 18 := by rw [hvp_eq_vm]
  have eq_cr : (xp * xm).fn 18 = lam * (xp * xp).fn 18 := by rw [hvp_vm]; rfl
  rw [hprod18 xp xp hxp0 hxp0] at hxp18_ne eq_sq eq_cr
  rw [hprod18 xm xm hxm0 hxm0] at eq_sq
  rw [hprod18 xp xm hxp0 hxm0] at eq_cr
  rcases hxp_line with hp | hp <;> rcases hxm_line with hm | hm
  · have hp' : xp.fn 9 = -mu * xp.fn 10 := by linear_combination hp
    have hm' : xm.fn 9 = -mu * xm.fn 10 := by linear_combination hm
    rw [hp'] at hxp18_ne eq_sq eq_cr; rw [hm'] at eq_sq eq_cr
    have hne10 : xp.fn 10 ≠ 0 := fun h => hxp18_ne (by rw [h]; ring)
    have hq : xm.fn 10 ^ 2 = xp.fn 10 ^ 2 :=
      mul_right_cancel₀ g1 (by linear_combination -eq_sq)
    have hcr : xm.fn 10 = lam * xp.fn 10 :=
      mul_right_cancel₀ (mul_ne_zero hne10 g1) (by linear_combination eq_cr)
    rw [hcr] at hq
    exact (h1 (mul_right_cancel₀ (pow_ne_zero 2 hne10) (by linear_combination -hq))).elim
  · have hp' : xp.fn 9 = -mu * xp.fn 10 := by linear_combination hp
    have hm' : xm.fn 10 = -mu * xm.fn 9 := by linear_combination hm
    rw [hp'] at hxp18_ne eq_sq eq_cr; rw [hm'] at eq_sq eq_cr
    have hne10 : xp.fn 10 ≠ 0 := fun h => hxp18_ne (by rw [h]; ring)
    have hq : xm.fn 9 ^ 2 = xp.fn 10 ^ 2 :=
      mul_right_cancel₀ g1 (by linear_combination -eq_sq)
    have hcr : lam * xp.fn 10 = -mu * xm.fn 9 :=
      mul_right_cancel₀ (mul_ne_zero hne10 g1) (by linear_combination -eq_cr)
    refine mul_right_cancel₀ (pow_ne_zero 2 hne10) ?_
    calc lam ^ 2 * xp.fn 10 ^ 2 = (lam * xp.fn 10) ^ 2 := by ring
      _ = (-mu * xm.fn 9) ^ 2 := by rw [hcr]
      _ = mu ^ 2 * xm.fn 9 ^ 2 := by ring
      _ = mu ^ 2 * xp.fn 10 ^ 2 := by rw [hq]
  · have hp' : xp.fn 10 = -mu * xp.fn 9 := by linear_combination hp
    have hm' : xm.fn 9 = -mu * xm.fn 10 := by linear_combination hm
    rw [hp'] at hxp18_ne eq_sq eq_cr; rw [hm'] at eq_sq eq_cr
    have hne9 : xp.fn 9 ≠ 0 := fun h => hxp18_ne (by rw [h]; ring)
    have hq : xm.fn 10 ^ 2 = xp.fn 9 ^ 2 :=
      mul_right_cancel₀ g1 (by linear_combination -eq_sq)
    have hcr : lam * xp.fn 9 = -mu * xm.fn 10 :=
      mul_right_cancel₀ (mul_ne_zero hne9 g1) (by linear_combination -eq_cr)
    refine mul_right_cancel₀ (pow_ne_zero 2 hne9) ?_
    calc lam ^ 2 * xp.fn 9 ^ 2 = (lam * xp.fn 9) ^ 2 := by ring
      _ = (-mu * xm.fn 10) ^ 2 := by rw [hcr]
      _ = mu ^ 2 * xm.fn 10 ^ 2 := by ring
      _ = mu ^ 2 * xp.fn 9 ^ 2 := by rw [hq]
  · have hp' : xp.fn 10 = -mu * xp.fn 9 := by linear_combination hp
    have hm' : xm.fn 10 = -mu * xm.fn 9 := by linear_combination hm
    rw [hp'] at hxp18_ne eq_sq eq_cr; rw [hm'] at eq_sq eq_cr
    have hne9 : xp.fn 9 ≠ 0 := fun h => hxp18_ne (by rw [h]; ring)
    have hq : xm.fn 9 ^ 2 = xp.fn 9 ^ 2 :=
      mul_right_cancel₀ g1 (by linear_combination -eq_sq)
    have hcr : xm.fn 9 = lam * xp.fn 9 :=
      mul_right_cancel₀ (mul_ne_zero hne9 g1) (by linear_combination eq_cr)
    rw [hcr] at hq
    exact (h1 (mul_right_cancel₀ (pow_ne_zero 2 hne9) (by linear_combination -hq))).elim

private def bundledA3 (K : Type) [Field K] (lam : K)
    (h0 : lam ≠ 0) (h1 : 1 - lam ^ 2 ≠ 0) :
    SelfInjectiveDoubleTypeAAlgebra K 3 5 where
  carrier := A3 K lam
  instRing := instRingA3 K lam
  instAlgebra := instAlgebraA3 K lam
  admissible := admissible_A3 K lam
  selfInjective := selfInjective_A3 h0 h1
  loewyLengthLE := loewyLengthLE_A3 K lam

end A3Family

section FiniteFieldBound

private lemma evalPath_comp {A : Type} [Ring A] (e : Fin 3 → A)
    (arr : ∀ {u v : Fin 3}, (u ⟶ v) → A)
    (he_idem : ∀ v, e v * e v = e v)
    (ha_comp : ∀ {u v : Fin 3} (a : u ⟶ v), e u * arr a = arr a ∧ arr a * e v = arr a)
    {u v w : Fin 3} (p : Quiver.Path u v) (q : Quiver.Path v w) :
    evalPath e arr p * evalPath e arr q = evalPath e arr (p.comp q) := by
  induction q with
  | nil =>
    cases p with
    | nil => exact he_idem u
    | cons p' a =>
      change (evalPath e arr p' * arr a) * e _ = evalPath e arr p' * arr a
      rw [mul_assoc, (ha_comp a).2]
  | cons q' a ih =>
    change evalPath e arr p * (evalPath e arr q' * arr a) =
      evalPath e arr (p.comp q') * arr a
    rw [← mul_assoc, ih]

private abbrev PathIdx : Type :=
  Fin 3 ⊕ Fin 4 ⊕ (Fin 4 × Fin 4) ⊕ (Fin 4 × Fin 4 × Fin 4) ⊕ (Fin 4 × Fin 4 × Fin 4 × Fin 4)

private lemma ideal_mem_pow_zero {R : Type} [Ring R] {J : Ideal R} (x : R) : x ∈ J ^ 0 := by
  change x ∈ (1 : Ideal R); rw [Ideal.one_eq_top]; trivial

private lemma ideal_mul_mem_pow {R : Type} [Ring R] {J : Ideal R} {n : ℕ} {x y : R}
    (hx : x ∈ J ^ n) (hy : y ∈ J) : x * y ∈ J ^ (n + 1) :=
  Submodule.mul_mem_mul hx hy

private lemma card_bound_zmod2 (B : SelfInjectiveDoubleTypeAAlgebra (ZMod 2) 3 5) :
    Finite B.carrier ∧ Nat.card B.carrier ≤ Nat.card (PathIdx → ZMod 2) := by
  let _ : Ring B.carrier := B.instRing
  let _ : Algebra (ZMod 2) B.carrier := B.instAlgebra
  obtain ⟨e, arr, he_idem, he_orth, _, ha_comp, ⟨r, _, hr⟩, hspan, _⟩ := B.admissible
  have hpe : ∀ {u v : Fin 3} (p : Quiver.Path u v), evalPath e arr p * e v = evalPath e arr p := by
    intro u v p; cases p with
    | nil => exact he_idem u
    | cons p' a => exact (mul_assoc (evalPath e arr p') (arr a) (e v)).trans (congrArg _ (ha_comp a).2)
  have heq : ∀ {u v : Fin 3} (p : Quiver.Path u v), e u * evalPath e arr p = evalPath e arr p := by
    intro u v p; induction p with
    | nil => exact he_idem u
    | cons p' a ih => exact (mul_assoc (e u) (evalPath e arr p') (arr a)).symm.trans (congrArg (· * arr a) ih)
  have hpmul : ∀ {u v v' w : Fin 3} (p : Quiver.Path u v) (q : Quiver.Path v' w),
      (∃ t : Quiver.Path u w, t.length = p.length + q.length ∧
        evalPath e arr p * evalPath e arr q = evalPath e arr t) ∨
      evalPath e arr p * evalPath e arr q = 0 := fun {u v v' w} p q => by
    by_cases h : v = v'
    · subst h
      exact Or.inl ⟨p.comp q, Quiver.Path.length_comp p q,
        evalPath_comp e arr he_idem ha_comp p q⟩
    · right
      rw [← hpe p, ← heq q, mul_assoc (evalPath e arr p), ← mul_assoc (e v), he_orth v v' h,
        zero_mul, mul_zero]
  let Jk : ℕ → Submodule (ZMod 2) B.carrier := fun k =>
    Submodule.span (ZMod 2)
      {x | ∃ (u v : Fin 3) (p : Quiver.Path u v), k ≤ p.length ∧ x = evalPath e arr p}
  have hJmul : ∀ {k₁ k₂ : ℕ} {x y : B.carrier},
      x ∈ Jk k₁ → y ∈ Jk k₂ → x * y ∈ Jk (k₁ + k₂) := fun {k₁ k₂ x y} hx hy => by
    refine Submodule.span_induction ?_ (by rw [zero_mul]; exact Submodule.zero_mem _)
      (fun a b _ _ ha hb => by rw [add_mul]; exact Submodule.add_mem _ ha hb)
      (fun c a _ ha => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha) hx
    rintro _ ⟨u, v, p, hp, rfl⟩
    refine Submodule.span_induction ?_ (by rw [mul_zero]; exact Submodule.zero_mem _)
      (fun a b _ _ ha hb => by rw [mul_add]; exact Submodule.add_mem _ ha hb)
      (fun c a _ ha => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha) hy
    rintro _ ⟨v', w, q, hq, rfl⟩
    rcases hpmul p q with ⟨t, hlen, hev⟩ | hz
    · rw [hev]; exact Submodule.subset_span ⟨u, w, t, by omega, rfl⟩
    · rw [hz]; exact Submodule.zero_mem _
  have hJ0 : ∀ y : B.carrier, y ∈ Jk 0 := fun y => by
    have : Jk 0 = ⊤ := by
      convert hspan using 2; ext x; simp
    rw [this]; trivial
  have hpowJ : ∀ {x : B.carrier}, x ∈ Jk 1 → ∀ m : ℕ, x ^ m ∈ Jk m := fun hx m => by
    induction m with
    | zero => rw [pow_zero]; exact hJ0 1
    | succ m ih => rw [pow_succ]; exact hJmul ih hx
  have hJr0 : ∀ {x : B.carrier}, x ∈ Jk r → x = 0 := fun hx => by
    refine Submodule.span_induction ?_ rfl
      (fun _ _ _ _ ha hb => by rw [ha, hb, add_zero])
      (fun c _ _ ha => by rw [ha, smul_zero]) hx
    rintro _ ⟨u, v, p, hp, rfl⟩; exact hr u v p hp
  have harr_jac : ∀ {u v : Fin 3} (a : u ⟶ v), arr a ∈ Ring.jacobson B.carrier := fun a => by
    rw [mem_ring_jacobson_iff]
    intro y
    have hyx : y * arr a ∈ Jk 1 := by
      have ha1 : arr a ∈ Jk 1 := Submodule.subset_span
        ⟨_, _, Quiver.Path.nil.cons a, le_rfl, by
          change arr a = e _ * arr a; exact (ha_comp a).1.symm⟩
      simpa using hJmul (hJ0 y) ha1
    have hpow0 : (-(y * arr a)) ^ r = 0 := by rw [neg_pow, hJr0 (hpowJ hyx r), mul_zero]
    let z : B.carrier := ∑ k ∈ Finset.range r, (-(y * arr a)) ^ k
    have hgeom : ∀ m : ℕ, (∑ k ∈ Finset.range m, (-(y * arr a)) ^ k) * (1 + y * arr a) =
        1 - (-(y * arr a)) ^ m := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
        have : (-(y * arr a)) ^ m * (1 + y * arr a) =
            (-(y * arr a)) ^ m + (-(y * arr a)) ^ m * (y * arr a) := by
          rw [mul_add, mul_one]
        rw [this, mul_neg]; abel
    refine ⟨z, ?_⟩
    have hz1 : z * (1 + y * arr a) = 1 := by rw [hgeom r, hpow0, sub_zero]
    rw [mul_add, mul_one, add_comm z, ← mul_assoc] at hz1
    exact sub_eq_zero.mpr hz1
  have hpath5 : ∀ (u v : Fin 3) (p : Quiver.Path u v),
      5 ≤ p.length → evalPath e arr p = 0 := by
    let JB : Submodule B.carrier B.carrier := Ring.jacobson B.carrier
    have hmem : ∀ {u v : Fin 3} (p : Quiver.Path u v),
        evalPath e arr p ∈ JB ^ p.length := by
      intro u v p
      induction p with
      | nil => exact ideal_mem_pow_zero (e u)
      | cons q a ih =>
        exact ideal_mul_mem_pow ih (harr_jac a)
    intro u v p hp
    induction p with
    | nil => cases hp
    | cons q a ih =>
      by_cases hq : 5 ≤ q.length
      · change evalPath e arr q * arr a = 0; rw [ih hq, zero_mul]
      · have hlen : (q.cons a).length = 5 := by
          rw [Quiver.Path.length_cons] at hp ⊢; omega
        have := hlen ▸ hmem (q.cons a)
        rw [B.loewyLengthLE] at this
        exact Ideal.mem_bot.mp this
  -- List the 4 arrows of Q_3 and cover all paths of length <= 4 by a 343-element index type.
  let edge : Fin 4 → B.carrier
    | ⟨0, _⟩ => arr (DoubleTypeAArrow.fwd (0 : Fin 3) 1 rfl)
    | ⟨1, _⟩ => arr (DoubleTypeAArrow.bwd (1 : Fin 3) 0 rfl)
    | ⟨2, _⟩ => arr (DoubleTypeAArrow.fwd (1 : Fin 3) 2 rfl)
    | ⟨3, _⟩ => arr (DoubleTypeAArrow.bwd (2 : Fin 3) 1 rfl)
    | ⟨_ + 4, h⟩ => absurd h (by omega)
  have harr_mem : ∀ {u v : Fin 3} (a : u ⟶ v), ∃ i : Fin 4, arr a = edge i := fun {u v} a => by
    cases a with
    | fwd h =>
      fin_cases u <;> fin_cases v <;> simp at h
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
    | bwd h =>
      fin_cases u <;> fin_cases v <;> simp at h
      · exact ⟨1, rfl⟩
      · exact ⟨3, rfl⟩
  let gen : PathIdx → B.carrier
    | Sum.inl v => e v
    | Sum.inr (Sum.inl i) => edge i
    | Sum.inr (Sum.inr (Sum.inl (i, j))) => edge i * edge j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j, k)))) => edge i * edge j * edge k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j, k, l)))) => edge i * edge j * edge k * edge l
  have hpath_gen : ∀ {u v : Fin 3} (p : Quiver.Path u v), p.length ≤ 4 →
      ∃ s : PathIdx, evalPath e arr p = gen s := by
    intro u v p hp
    cases p with
    | nil => exact ⟨Sum.inl u, rfl⟩
    | cons p1 a1 =>
      obtain ⟨i1, hi1⟩ := harr_mem a1
      cases p1 with
      | nil =>
        exact ⟨Sum.inr (Sum.inl i1), by
          change e u * arr a1 = edge i1; rw [(ha_comp a1).1, hi1]⟩
      | cons p2 a2 =>
        obtain ⟨i2, hi2⟩ := harr_mem a2
        cases p2 with
        | nil =>
          exact ⟨Sum.inr (Sum.inr (Sum.inl (i2, i1))), by
            change (e u * arr a2) * arr a1 = edge i2 * edge i1
            rw [(ha_comp a2).1, hi2, hi1]⟩
        | cons p3 a3 =>
          obtain ⟨i3, hi3⟩ := harr_mem a3
          cases p3 with
          | nil =>
            exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl (i3, i2, i1)))), by
              change ((e u * arr a3) * arr a2) * arr a1 = edge i3 * edge i2 * edge i1
              rw [(ha_comp a3).1, hi3, hi2, hi1]⟩
          | cons p4 a4 =>
            obtain ⟨i4, hi4⟩ := harr_mem a4
            cases p4 with
            | nil =>
              exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (i4, i3, i2, i1)))), by
                change (((e u * arr a4) * arr a3) * arr a2) * arr a1 =
                  edge i4 * edge i3 * edge i2 * edge i1
                rw [(ha_comp a4).1, hi4, hi3, hi2, hi1]⟩
            | cons p5 a5 =>
              exfalso; change p5.length + 5 ≤ 4 at hp; omega
  have hsurj : Function.Surjective (fun c : PathIdx → ZMod 2 => ∑ s : PathIdx, c s • gen s) := by
    let T : Submodule (ZMod 2) B.carrier := Submodule.span (ZMod 2) (Set.range gen)
    have htop : T = ⊤ := by
      rw [eq_top_iff, ← hspan]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨u, v, p, rfl⟩
      by_cases hp : p.length ≤ 4
      · obtain ⟨s, hs⟩ := hpath_gen p hp
        rw [hs]; exact Submodule.subset_span ⟨s, rfl⟩
      · rw [hpath5 u v p (by omega)]; exact Submodule.zero_mem _
    intro x
    have hx : x ∈ Submodule.span (ZMod 2) (Set.range gen) := by change x ∈ T; rw [htop]; trivial
    refine Submodule.span_induction ?_ ⟨0, by simp⟩
      (fun a b _ _ ⟨ca, hca⟩ ⟨cb, hcb⟩ => ⟨ca + cb, by simp [add_smul, Finset.sum_add_distrib, hca, hcb]⟩)
      (fun r a _ ⟨ca, hca⟩ => ⟨r • ca, by
        rw [← hca, Finset.smul_sum]
        exact Finset.sum_congr rfl fun s _ => mul_smul r (ca s) (gen s)⟩) hx
    rintro _ ⟨s, rfl⟩
    refine ⟨fun t => if t = s then 1 else 0, by simp⟩
  exact ⟨Finite.of_surjective _ hsurj, Nat.card_le_card_of_surjective _ hsurj⟩

private noncomputable abbrev RingCode : Type :=
  Σ d : Fin (Nat.card (PathIdx → ZMod 2) + 1),
    Fin d.val × Fin d.val × (Fin d.val → Fin d.val → Fin d.val) ×
      (Fin d.val → Fin d.val → Fin d.val)

private lemma finite_quotient_zmod2 :
    Finite (Quotient (selfInjectiveIsoSetoid (ZMod 2) 3 5)) := by
  let encode : Quotient (selfInjectiveIsoSetoid (ZMod 2) 3 5) → RingCode := fun q =>
    let B := q.out
    letI : Ring B.carrier := B.instRing
    have hB := card_bound_zmod2 B
    letI : Finite B.carrier := hB.1
    let d : Fin (Nat.card (PathIdx → ZMod 2) + 1) := ⟨Nat.card B.carrier, Nat.lt_succ_of_le hB.2⟩
    let φ : B.carrier ≃ Fin d.val := Finite.equivFinOfCardEq rfl
    ⟨d, φ 0, φ 1, fun i j => φ (φ.symm i + φ.symm j), fun i j => φ (φ.symm i * φ.symm j)⟩
  refine Finite.of_injective encode fun q₁ q₂ heq => ?_
  have hop : ∀ {c₁ c₂ : RingCode} (hc : c₁ = c₂) (i j : Fin c₁.1.val),
      let cf : Fin c₁.1.val ≃ Fin c₂.1.val := finCongr (congrArg (fun c => c.1.val) hc)
      cf (c₁.2.2.2.1 i j) = c₂.2.2.2.1 (cf i) (cf j) ∧
      cf (c₁.2.2.2.2 i j) = c₂.2.2.2.2 (cf i) (cf j) := by
    intro c₁ c₂ hc i j; subst hc; exact ⟨rfl, rfl⟩
  let B₁ := q₁.out; let B₂ := q₂.out
  let _ : Ring B₁.carrier := B₁.instRing
  let _ : Algebra (ZMod 2) B₁.carrier := B₁.instAlgebra
  let _ : Ring B₂.carrier := B₂.instRing
  let _ : Algebra (ZMod 2) B₂.carrier := B₂.instAlgebra
  let _ : Finite B₁.carrier := (card_bound_zmod2 B₁).1
  let _ : Finite B₂.carrier := (card_bound_zmod2 B₂).1
  let φ₁ : B₁.carrier ≃ Fin (encode q₁).1.val := Finite.equivFinOfCardEq rfl
  let φ₂ : B₂.carrier ≃ Fin (encode q₂).1.val := Finite.equivFinOfCardEq rfl
  let castF : Fin (encode q₁).1.val ≃ Fin (encode q₂).1.val :=
    finCongr (congrArg (fun c => c.1.val) heq)
  let ψ : B₁.carrier ≃ B₂.carrier := (φ₁.trans castF).trans φ₂.symm
  have hadd : ∀ x y : B₁.carrier, ψ (x + y) = ψ x + ψ y := fun x y => by
    have hxy : castF (φ₁ (φ₁.symm (φ₁ x) + φ₁.symm (φ₁ y))) =
        φ₂ (φ₂.symm (castF (φ₁ x)) + φ₂.symm (castF (φ₁ y))) := (hop heq (φ₁ x) (φ₁ y)).1
    simp only [Equiv.symm_apply_apply] at hxy
    exact φ₂.injective (by simpa [ψ] using hxy)
  have hmul : ∀ x y : B₁.carrier, ψ (x * y) = ψ x * ψ y := fun x y => by
    have hxy : castF (φ₁ (φ₁.symm (φ₁ x) * φ₁.symm (φ₁ y))) =
        φ₂ (φ₂.symm (castF (φ₁ x)) * φ₂.symm (castF (φ₁ y))) := (hop heq (φ₁ x) (φ₁ y)).2
    simp only [Equiv.symm_apply_apply] at hxy
    exact φ₂.injective (by simpa [ψ] using hxy)
  have hring : B₁.carrier ≃+* B₂.carrier :=
    { ψ with
      map_mul' := hmul
      map_add' := hadd }
  have halg : B₁.carrier ≃ₐ[ZMod 2] B₂.carrier :=
    { hring with
      commutes' := fun r => by
        fin_cases r
        · change hring ((algebraMap (ZMod 2) B₁.carrier) 0) = (algebraMap (ZMod 2) B₂.carrier) 0
          rw [map_zero, map_zero, map_zero]
        · change hring ((algebraMap (ZMod 2) B₁.carrier) 1) = (algebraMap (ZMod 2) B₂.carrier) 1
          rw [map_one, map_one, map_one] }
  rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
  exact Quotient.sound ⟨halg⟩

end FiniteFieldBound

/-- Disproof of the field-independence question for `a_{n, m}(K)` at `(n, m) = (3, 5)`: over
`ZMod 2` there are only finitely many isomorphism classes, while over `ℚ` the continuous symmetric
modulus family `A_3(ℚ, lam)` yields infinitely many pairwise non-isomorphic self-injective
admissible bound-quiver algebras of Loewy length `5`. -/
theorem mathoverflow_265395_disproof :
    ¬ (∀ (n m : ℕ), 2 ≤ n → 2 ≤ m →
      ∀ (K L : Type) [Field K] [Field L],
        selfInjectiveIsoCount K n m = selfInjectiveIsoCount L n m) := by
  intro H
  obtain ⟨e⟩ := Cardinal.eq.mp (H 3 5 (by omega) (by omega) (ZMod 2) ℚ)
  let lamOf : ℕ → ℚ := fun k => (k : ℚ) + 2
  have h0 : ∀ k : ℕ, lamOf k ≠ 0 := fun k => by positivity
  have h1 : ∀ k : ℕ, 1 - lamOf k ^ 2 ≠ 0 := fun k => by
    have hk : (2 : ℚ) ≤ lamOf k := by simp [lamOf]
    intro heq
    have : (4 : ℚ) ≤ lamOf k ^ 2 := by nlinarith
    linarith
  let ι : ℕ → Quotient (selfInjectiveIsoSetoid ℚ 3 5) := fun k =>
    Quotient.mk _ (bundledA3 ℚ (lamOf k) (h0 k) (h1 k))
  have hinj : Function.Injective (e.symm ∘ ι) := fun k₁ k₂ h => by
    obtain ⟨f⟩ := Quotient.exact (e.symm.injective h)
    have hsq : lamOf k₁ ^ 2 = lamOf k₂ ^ 2 := iso_A3_sq_eq (h1 k₁) (h1 k₂) f
    have hp₁ : 0 < lamOf k₁ := by positivity
    have hp₂ : 0 < lamOf k₂ := by positivity
    have heq : lamOf k₁ = lamOf k₂ := by nlinarith
    exact Nat.cast_injective (R := ℚ) (add_right_cancel heq)
  have : Finite (Quotient (selfInjectiveIsoSetoid (ZMod 2) 3 5)) := finite_quotient_zmod2
  exact not_injective_infinite_finite (e.symm ∘ ι) hinj

end Mathoverflow265395

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_265395.main) :=
  Mathoverflow265395.mathoverflow_265395_disproof
