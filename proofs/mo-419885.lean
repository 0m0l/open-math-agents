import OMAStatements.S_mo_419885
import Mathlib

/-!
# Disproof of MathOverflow 419885 (Lifting dg-algebras to characteristic zero)

Constructs the 75-dimensional 4-layer Fano-plane quiver algebra `FanoAlg` over `F₂ = ZMod 2`
(16 vertices `s`, `u(p)` for `p ∈ ℙ²(F₂)`, `m`, `w(l)` for `l ∈ (ℙ²(F₂))^*`, and exact Fano
incidence relations), equipped with zero differential as a finite-dimensional cochain
dg-algebra `fanoDG`.

1. Proves `IsSmoothDGAlgebra F2 fanoDG` by building an explicit 4-term bounded finitely
   generated projective dg-bimodule resolution `fanoRes` over `FanoAlg ⊗[F₂] FanoAlgᵐᵒᵖ`
   together with a contracting homotopy proving `IsBimoduleQuasiIso fanoRes fanoEps`.
2. Reduces any flat DVR characteristic-zero dg-lift `B` to a uniformizer-torsion-free
   degree-0 `R`-algebra `M = H⁰(B)` with `M / πM ≃ FanoAlg`.
3. Passes to the `π`-adic completions `Rhat` (a characteristic-zero domain) and `Mhat`,
   lifts all 16 orthogonal vertex idempotents via Newton iteration, and proves a universal
   `π`-adic Corner Rank Lemma for corners `e_b * Mhat * e_a`.
4. Extracts `Rhat`-linear Fano incidence vectors and functionals in the corners `s → m → w(l)`
   and pushes them to `K = FractionRing Rhat` (`CharZero K`), deriving `2 = 0` in `K`.
-/

open scoped TensorProduct

namespace MO419885

noncomputable section

open OMA.S_mo_419885

-- ============================================================
-- Section 1: The 75-dimensional Fano-plane 4-layer quiver algebra
-- ============================================================

abbrev F2 := ZMod 2
abbrev Pt := { v : Fin 3 → F2 // v ≠ 0 }
abbrev Ln := { l : Fin 3 → F2 // l ≠ 0 }

def fanoDot (l : Ln) (p : Pt) : F2 := ∑ i : Fin 3, l.1 i * p.1 i

inductive Vert : Type
  | s : Vert
  | u : Pt → Vert
  | m : Vert
  | w : Ln → Vert
  deriving DecidableEq

def vertEquiv : Vert ≃ Unit ⊕ Pt ⊕ Unit ⊕ Ln where
  toFun
    | .s => Sum.inl ()
    | .u p => Sum.inr (Sum.inl p)
    | .m => Sum.inr (Sum.inr (Sum.inl ()))
    | .w l => Sum.inr (Sum.inr (Sum.inr l))
  invFun
    | Sum.inl () => .s
    | Sum.inr (Sum.inl p) => .u p
    | Sum.inr (Sum.inr (Sum.inl ())) => .m
    | Sum.inr (Sum.inr (Sum.inr l)) => .w l
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with ⟨⟩ | p | ⟨⟩ | l <;> rfl

instance : Finite Vert := Finite.of_equiv _ vertEquiv.symm
noncomputable instance : Fintype Vert := Fintype.ofFinite Vert

def layer : Vert → ℕ
  | .s => 0
  | .u _ => 1
  | .m => 2
  | .w _ => 3

abbrev NonInc := { pl : Pt × Ln // fanoDot pl.2 pl.1 ≠ 0 }

inductive BIdx : Type
  | idemp : Vert → BIdx
  | alpha : Pt → BIdx
  | beta : Pt → BIdx
  | gamma : Ln → BIdx
  | sm : Fin 3 → BIdx
  | uw : NonInc → BIdx
  | sw : Ln → BIdx
  deriving DecidableEq

def bidxEquiv : BIdx ≃ Vert ⊕ Pt ⊕ Pt ⊕ Ln ⊕ Fin 3 ⊕ NonInc ⊕ Ln where
  toFun
    | .idemp v => Sum.inl v
    | .alpha p => Sum.inr (Sum.inl p)
    | .beta p => Sum.inr (Sum.inr (Sum.inl p))
    | .gamma l => Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))
    | .sm i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
    | .uw pl => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl pl)))))
    | .sw l => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr l)))))
  invFun
    | Sum.inl v => .idemp v
    | Sum.inr (Sum.inl p) => .alpha p
    | Sum.inr (Sum.inr (Sum.inl p)) => .beta p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl l))) => .gamma l
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => .sm i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl pl))))) => .uw pl
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr l))))) => .sw l
  left_inv b := by cases b <;> rfl
  right_inv x := by rcases x with v | p | p | l | i | pl | l <;> rfl

instance : Finite BIdx := Finite.of_equiv _ bidxEquiv.symm
noncomputable instance : Fintype BIdx := Fintype.ofFinite BIdx

def src : BIdx → Vert
  | .idemp v => v
  | .alpha _ => .s
  | .beta p => .u p
  | .gamma _ => .m
  | .sm _ => .s
  | .uw pl => .u pl.1.1
  | .sw _ => .s

def tgt : BIdx → Vert
  | .idemp v => v
  | .alpha p => .u p
  | .beta _ => .m
  | .gamma l => .w l
  | .sm _ => .m
  | .uw pl => .w pl.1.2
  | .sw l => .w l

structure FanoAlg : Type where
  coeff : BIdx → F2

lemma FanoAlg.ext {x y : FanoAlg} (h : ∀ b, x.coeff b = y.coeff b) : x = y := by
  cases x; cases y; congr; funext b; exact h b

instance : AddCommGroup FanoAlg where
  add x y := ⟨fun b => x.coeff b + y.coeff b⟩
  zero := ⟨fun _ => 0⟩
  neg x := ⟨fun b => -x.coeff b⟩
  sub x y := ⟨fun b => x.coeff b - y.coeff b⟩
  nsmul n x := ⟨fun b => n • x.coeff b⟩
  zsmul n x := ⟨fun b => n • x.coeff b⟩
  add_assoc _ _ _ := FanoAlg.ext fun _ => add_assoc _ _ _
  zero_add _ := FanoAlg.ext fun _ => zero_add _
  add_zero _ := FanoAlg.ext fun _ => add_zero _
  add_comm _ _ := FanoAlg.ext fun _ => add_comm _ _
  neg_add_cancel _ := FanoAlg.ext fun _ => neg_add_cancel _
  sub_eq_add_neg _ _ := FanoAlg.ext fun _ => sub_eq_add_neg _ _
  nsmul_zero _ := FanoAlg.ext fun _ => zero_nsmul _
  nsmul_succ n _ := FanoAlg.ext fun _ => succ_nsmul _ n
  zsmul_zero' _ := FanoAlg.ext fun _ => zero_zsmul _
  zsmul_succ' n x := FanoAlg.ext fun b => by
    change ((n : ℤ) + 1) • x.coeff b = (n : ℤ) • x.coeff b + x.coeff b
    rw [add_zsmul, one_zsmul]
  zsmul_neg' n x := FanoAlg.ext fun b => by
    change Int.negSucc n • x.coeff b = -(((n : ℤ) + 1) • x.coeff b)
    rw [negSucc_zsmul, ← Int.natCast_succ, natCast_zsmul]

instance : Module F2 FanoAlg where
  smul c x := ⟨fun b => c * x.coeff b⟩
  one_smul _ := FanoAlg.ext fun _ => one_mul _
  mul_smul _ _ _ := FanoAlg.ext fun _ => mul_assoc _ _ _
  smul_zero _ := FanoAlg.ext fun _ => mul_zero _
  smul_add _ _ _ := FanoAlg.ext fun _ => mul_add _ _ _
  add_smul _ _ _ := FanoAlg.ext fun _ => add_mul _ _ _
  zero_smul _ := FanoAlg.ext fun _ => zero_mul _

def fanoAlgEquivPi : FanoAlg ≃ₗ[F2] (BIdx → F2) where
  toFun := FanoAlg.coeff
  invFun := FanoAlg.mk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

instance : FiniteDimensional F2 FanoAlg :=
  Module.Finite.equiv fanoAlgEquivPi.symm

def eb (b : BIdx) : FanoAlg := ⟨Pi.single b 1⟩

lemma eb_coeff (b c : BIdx) : (eb b).coeff c = if c = b then 1 else 0 := by
  simp [eb, Pi.single_apply]

lemma coeff_zero (c : BIdx) : (0 : FanoAlg).coeff c = 0 := rfl
lemma coeff_add (x y : FanoAlg) (c : BIdx) : (x + y).coeff c = x.coeff c + y.coeff c := rfl
lemma coeff_smul (r : F2) (x : FanoAlg) (c : BIdx) : (r • x).coeff c = r * x.coeff c := rfl

lemma coeff_sum {ι : Type*} (s : Finset ι) (f : ι → FanoAlg) (c : BIdx) :
    (∑ i ∈ s, f i).coeff c = ∑ i ∈ s, (f i).coeff c := by
  have h := map_sum fanoAlgEquivPi f s
  exact (congrFun h c).trans (Finset.sum_apply c s _)

lemma fanoAlg_eq_sum_eb (x : FanoAlg) : x = ∑ b : BIdx, x.coeff b • eb b := by
  apply FanoAlg.ext; intro c
  rw [coeff_sum]
  simp [coeff_smul, eb_coeff]

def bmul : BIdx → BIdx → FanoAlg
  | .idemp v, x => if tgt x = v then eb x else 0
  | x, .idemp v => if src x = v then eb x else 0
  | .beta p, .alpha p' => if p = p' then ∑ i : Fin 3, (p.1 i) • eb (.sm i) else 0
  | .gamma l, .beta p => if h : fanoDot l p ≠ 0 then eb (.uw ⟨(p, l), h⟩) else 0
  | .gamma l, .sm i => (l.1 i) • eb (.sw l)
  | .uw pl, .alpha p' => if pl.1.1 = p' then eb (.sw pl.1.2) else 0
  | _, _ => 0

def fmul (x y : FanoAlg) : FanoAlg :=
  ⟨fun c => ∑ b2 : BIdx, ∑ b1 : BIdx, x.coeff b2 * y.coeff b1 * (bmul b2 b1).coeff c⟩

def fone : FanoAlg := ∑ v : Vert, eb (.idemp v)

lemma fmul_eb (b2 b1 : BIdx) : fmul (eb b2) (eb b1) = bmul b2 b1 := by
  apply FanoAlg.ext; intro c
  simp [fmul, eb_coeff]

lemma fmul_add_left (x y z : FanoAlg) : fmul (x + y) z = fmul x z + fmul y z := by
  apply FanoAlg.ext; intro c
  change ∑ b2, ∑ b1, (x.coeff b2 + y.coeff b2) * z.coeff b1 * (bmul b2 b1).coeff c = _
  simp only [add_mul, Finset.sum_add_distrib]
  rfl

lemma fmul_add_right (x y z : FanoAlg) : fmul x (y + z) = fmul x y + fmul x z := by
  apply FanoAlg.ext; intro c
  change ∑ b2, ∑ b1, x.coeff b2 * (y.coeff b1 + z.coeff b1) * (bmul b2 b1).coeff c = _
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  rfl

lemma fmul_zero_left (y : FanoAlg) : fmul 0 y = 0 := by
  apply FanoAlg.ext; intro c
  change ∑ b2, ∑ b1, (0 : F2) * y.coeff b1 * (bmul b2 b1).coeff c = 0
  simp

lemma fmul_zero_right (x : FanoAlg) : fmul x 0 = 0 := by
  apply FanoAlg.ext; intro c
  change ∑ b2, ∑ b1, x.coeff b2 * (0 : F2) * (bmul b2 b1).coeff c = 0
  simp

lemma fmul_smul_left (r : F2) (x y : FanoAlg) : fmul (r • x) y = r • fmul x y := by
  apply FanoAlg.ext; intro c
  change ∑ b2, ∑ b1, (r * x.coeff b2) * y.coeff b1 * (bmul b2 b1).coeff c =
    r * ∑ b2, ∑ b1, x.coeff b2 * y.coeff b1 * (bmul b2 b1).coeff c
  simp only [Finset.mul_sum, mul_assoc]

lemma fmul_smul_right (r : F2) (x y : FanoAlg) : fmul x (r • y) = r • fmul x y := by
  apply FanoAlg.ext; intro c
  change ∑ b2, ∑ b1, x.coeff b2 * (r * y.coeff b1) * (bmul b2 b1).coeff c =
    r * ∑ b2, ∑ b1, x.coeff b2 * y.coeff b1 * (bmul b2 b1).coeff c
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun b1 _ => ?_
  ring

lemma fmul_sum_left {ι : Type*} (s : Finset ι) (f : ι → FanoAlg) (y : FanoAlg) :
    fmul (∑ i ∈ s, f i) y = ∑ i ∈ s, fmul (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fmul_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, fmul_add_left, ih, Finset.sum_insert ha]

lemma fmul_sum_right {ι : Type*} (x : FanoAlg) (s : Finset ι) (f : ι → FanoAlg) :
    fmul x (∑ i ∈ s, f i) = ∑ i ∈ s, fmul x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fmul_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, fmul_add_right, ih, Finset.sum_insert ha]

lemma bmul_idemp_left (v : Vert) (b : BIdx) :
    bmul (.idemp v) b = if tgt b = v then eb b else 0 := by
  cases b <;> rfl

lemma bmul_idemp_right (b : BIdx) (v : Vert) :
    bmul b (.idemp v) = if src b = v then eb b else 0 := by
  cases b with
  | idemp w =>
    simp only [bmul, src, tgt]
    by_cases h : w = v
    · subst h; simp
    · simp [h, Ne.symm h]
  | alpha _ | beta _ | gamma _ | sm _ | uw _ | sw _ => rfl

lemma bmul_eq_zero_of_src_ne_tgt {b2 b1 : BIdx} (h : src b2 ≠ tgt b1) :
    bmul b2 b1 = 0 := by
  cases b2 with
  | idemp v =>
    rw [bmul_idemp_left]
    exact if_neg (Ne.symm h)
  | alpha _ | sm _ | sw _ =>
    cases b1 with
    | idemp v => rw [bmul_idemp_right]; exact if_neg h
    | alpha _ | beta _ | gamma _ | sm _ | uw _ | sw _ => rfl
  | beta p =>
    cases b1 with
    | idemp v => rw [bmul_idemp_right]; exact if_neg h
    | alpha p' =>
      change (if p = p' then _ else 0) = 0
      exact if_neg (fun hp => h (by subst hp; rfl))
    | beta _ | gamma _ | sm _ | uw _ | sw _ => rfl
  | gamma l =>
    cases b1 with
    | idemp v => rw [bmul_idemp_right]; exact if_neg h
    | beta _ => exact absurd rfl h
    | sm _ => exact absurd rfl h
    | alpha _ | gamma _ | uw _ | sw _ => rfl
  | uw pl =>
    cases b1 with
    | idemp v => rw [bmul_idemp_right]; exact if_neg h
    | alpha p' =>
      change (if pl.1.1 = p' then _ else 0) = 0
      exact if_neg (fun hp => h (by simp [src, tgt, hp]))
    | beta _ | gamma _ | sm _ | uw _ | sw _ => rfl

lemma fmul_idemp_left_bmul (v : Vert) (b2 b1 : BIdx) :
    fmul (eb (.idemp v)) (bmul b2 b1) = if tgt b2 = v then bmul b2 b1 else 0 := by
  cases b2 with
  | idemp w =>
    rw [bmul_idemp_left]
    by_cases h1 : tgt b1 = w <;> by_cases h2 : w = v
    · subst h2; rw [if_pos h1, fmul_eb, bmul_idemp_left, if_pos h1]; simp [tgt]
    · rw [if_pos h1, fmul_eb, bmul_idemp_left, if_neg (by rw [h1]; exact h2)]; simp [tgt, h2]
    · subst h2; rw [if_neg h1, fmul_zero_right]; simp [tgt]
    · rw [if_neg h1, fmul_zero_right]; simp [tgt, h2]
  | alpha p =>
    cases b1 with
    | idemp w =>
      rw [bmul_idemp_right]
      by_cases h1 : src (.alpha p) = w <;> by_cases h2 : tgt (.alpha p) = v <;>
        simp [h1, h2, fmul_eb, bmul_idemp_left, fmul_zero_right]
    | alpha _ | beta _ | gamma _ | sm _ | uw _ | sw _ =>
      change fmul _ 0 = if _ then 0 else 0; rw [fmul_zero_right]; split_ifs <;> rfl
  | beta p =>
    cases b1 with
    | idemp w =>
      rw [bmul_idemp_right]
      by_cases h1 : src (.beta p) = w <;> by_cases h2 : tgt (.beta p) = v <;>
        simp [h1, h2, fmul_eb, bmul_idemp_left, fmul_zero_right]
    | alpha p' =>
      change fmul (eb (.idemp v)) (if p = p' then ∑ i : Fin 3, p.1 i • eb (.sm i) else 0) =
        if Vert.m = v then (if p = p' then ∑ i : Fin 3, p.1 i • eb (.sm i) else 0) else 0
      by_cases hp : p = p' <;> by_cases hv : Vert.m = v
      · simp [hp, hv, fmul_sum_right, fmul_smul_right, fmul_eb, bmul_idemp_left, tgt]
      · simp [hp, hv, fmul_sum_right, fmul_smul_right, fmul_eb, bmul_idemp_left, tgt]
      · simp [hp, hv, fmul_zero_right]
      · simp [hp, hv, fmul_zero_right]
    | beta _ | gamma _ | sm _ | uw _ | sw _ =>
      change fmul _ 0 = if _ then 0 else 0; rw [fmul_zero_right]; split_ifs <;> rfl
  | gamma l =>
    cases b1 with
    | idemp w =>
      rw [bmul_idemp_right]
      by_cases h1 : src (.gamma l) = w <;> by_cases h2 : tgt (.gamma l) = v <;>
        simp [h1, h2, fmul_eb, bmul_idemp_left, fmul_zero_right]
    | beta p =>
      change fmul (eb (.idemp v))
          (if h : fanoDot l p ≠ 0 then eb (.uw ⟨(p, l), h⟩) else 0) =
        if Vert.w l = v then
          (if h : fanoDot l p ≠ 0 then eb (.uw ⟨(p, l), h⟩) else 0) else 0
      by_cases hd : fanoDot l p ≠ 0 <;> by_cases hv : Vert.w l = v <;>
        simp [hd, hv, fmul_eb, bmul_idemp_left, tgt, fmul_zero_right]
    | sm i =>
      change fmul (eb (.idemp v)) (l.1 i • eb (.sw l)) =
        if Vert.w l = v then l.1 i • eb (.sw l) else 0
      by_cases hv : Vert.w l = v <;>
        simp [hv, fmul_smul_right, fmul_eb, bmul_idemp_left, tgt]
    | alpha _ | gamma _ | uw _ | sw _ =>
      change fmul _ 0 = if _ then 0 else 0; rw [fmul_zero_right]; split_ifs <;> rfl
  | sm i =>
    cases b1 with
    | idemp w =>
      rw [bmul_idemp_right]
      by_cases h1 : src (.sm i) = w <;> by_cases h2 : tgt (.sm i) = v <;>
        simp [h1, h2, fmul_eb, bmul_idemp_left, fmul_zero_right]
    | alpha _ | beta _ | gamma _ | sm _ | uw _ | sw _ =>
      change fmul _ 0 = if _ then 0 else 0; rw [fmul_zero_right]; split_ifs <;> rfl
  | uw pl =>
    cases b1 with
    | idemp w =>
      rw [bmul_idemp_right]
      by_cases h1 : src (.uw pl) = w <;> by_cases h2 : tgt (.uw pl) = v <;>
        simp [h1, h2, fmul_eb, bmul_idemp_left, fmul_zero_right]
    | alpha p' =>
      change fmul (eb (.idemp v)) (if pl.1.1 = p' then eb (.sw pl.1.2) else 0) =
        if Vert.w pl.1.2 = v then (if pl.1.1 = p' then eb (.sw pl.1.2) else 0) else 0
      by_cases hp : pl.1.1 = p' <;> by_cases hv : Vert.w pl.1.2 = v <;>
        simp [hp, hv, fmul_eb, bmul_idemp_left, tgt, fmul_zero_right]
    | beta _ | gamma _ | sm _ | uw _ | sw _ =>
      change fmul _ 0 = if _ then 0 else 0; rw [fmul_zero_right]; split_ifs <;> rfl
  | sw l =>
    cases b1 with
    | idemp w =>
      rw [bmul_idemp_right]
      by_cases h1 : src (.sw l) = w <;> by_cases h2 : tgt (.sw l) = v <;>
        simp [h1, h2, fmul_eb, bmul_idemp_left, fmul_zero_right]
    | alpha _ | beta _ | gamma _ | sm _ | uw _ | sw _ =>
      change fmul _ 0 = if _ then 0 else 0; rw [fmul_zero_right]; split_ifs <;> rfl

lemma fmul_bmul_idemp_right (b2 b1 : BIdx) (v : Vert) :
    fmul (bmul b2 b1) (eb (.idemp v)) = if src b1 = v then bmul b2 b1 else 0 := by
  cases b1 with
  | idemp w =>
    rw [bmul_idemp_right]
    by_cases h1 : src b2 = w <;> by_cases h2 : w = v
    · subst h2; rw [if_pos h1, fmul_eb, bmul_idemp_right, if_pos h1]; simp [src]
    · rw [if_pos h1, fmul_eb, bmul_idemp_right, if_neg (by rw [h1]; exact h2)]; simp [src, h2]
    · subst h2; rw [if_neg h1, fmul_zero_left]; simp [src]
    · rw [if_neg h1, fmul_zero_left]; simp [src, h2]
  | alpha p' =>
    cases b2 with
    | idemp w =>
      rw [bmul_idemp_left]
      by_cases h1 : tgt (.alpha p') = w <;> by_cases h2 : src (.alpha p') = v <;>
        simp [h1, h2, fmul_eb, bmul_idemp_right, fmul_zero_left]
    | beta p =>
      change fmul (if p = p' then ∑ i : Fin 3, p.1 i • eb (.sm i) else 0) (eb (.idemp v)) =
        if Vert.s = v then (if p = p' then ∑ i : Fin 3, p.1 i • eb (.sm i) else 0) else 0
      by_cases hp : p = p' <;> by_cases hv : Vert.s = v
      · simp [hp, hv, fmul_sum_left, fmul_smul_left, fmul_eb, bmul_idemp_right, src]
      · simp [hp, hv, fmul_sum_left, fmul_smul_left, fmul_eb, bmul_idemp_right, src]
      · simp [hp, hv, fmul_zero_left]
      · simp [hp, hv, fmul_zero_left]
    | uw pl =>
      change fmul (if pl.1.1 = p' then eb (.sw pl.1.2) else 0) (eb (.idemp v)) =
        if Vert.s = v then (if pl.1.1 = p' then eb (.sw pl.1.2) else 0) else 0
      by_cases hp : pl.1.1 = p' <;> by_cases hv : Vert.s = v <;>
        simp [hp, hv, fmul_eb, bmul_idemp_right, src, fmul_zero_left]
    | alpha _ | gamma _ | sm _ | sw _ =>
      change fmul 0 _ = if _ then 0 else 0; rw [fmul_zero_left]; split_ifs <;> rfl
  | beta p =>
    cases b2 with
    | idemp w =>
      rw [bmul_idemp_left]
      by_cases h1 : tgt (.beta p) = w <;> by_cases h2 : src (.beta p) = v <;>
        simp [h1, h2, fmul_eb, bmul_idemp_right, fmul_zero_left]
    | gamma l =>
      change fmul (if h : fanoDot l p ≠ 0 then eb (.uw ⟨(p, l), h⟩) else 0) (eb (.idemp v)) =
        if Vert.u p = v then
          (if h : fanoDot l p ≠ 0 then eb (.uw ⟨(p, l), h⟩) else 0) else 0
      by_cases hd : fanoDot l p ≠ 0 <;> by_cases hv : Vert.u p = v <;>
        simp [hd, hv, fmul_eb, bmul_idemp_right, src, fmul_zero_left]
    | alpha _ | beta _ | sm _ | uw _ | sw _ =>
      change fmul 0 _ = if _ then 0 else 0; rw [fmul_zero_left]; split_ifs <;> rfl
  | sm i =>
    cases b2 with
    | idemp w =>
      rw [bmul_idemp_left]
      by_cases h1 : tgt (.sm i) = w <;> by_cases h2 : src (.sm i) = v <;>
        simp [h1, h2, fmul_eb, bmul_idemp_right, fmul_zero_left]
    | gamma l =>
      change fmul (l.1 i • eb (.sw l)) (eb (.idemp v)) =
        if Vert.s = v then l.1 i • eb (.sw l) else 0
      by_cases hv : Vert.s = v <;>
        simp [hv, fmul_smul_left, fmul_eb, bmul_idemp_right, src]
    | alpha _ | beta _ | sm _ | uw _ | sw _ =>
      change fmul 0 _ = if _ then 0 else 0; rw [fmul_zero_left]; split_ifs <;> rfl
  | gamma l =>
    cases b2 with
    | idemp w =>
      rw [bmul_idemp_left]
      by_cases h1 : tgt (.gamma l) = w <;> by_cases h2 : src (.gamma l) = v <;>
        simp [h1, h2, fmul_eb, bmul_idemp_right, fmul_zero_left]
    | alpha _ | beta _ | gamma _ | sm _ | uw _ | sw _ =>
      change fmul 0 _ = if _ then 0 else 0; rw [fmul_zero_left]; split_ifs <;> rfl
  | uw pl =>
    cases b2 with
    | idemp w =>
      rw [bmul_idemp_left]
      by_cases h1 : tgt (.uw pl) = w <;> by_cases h2 : src (.uw pl) = v <;>
        simp [h1, h2, fmul_eb, bmul_idemp_right, fmul_zero_left]
    | alpha _ | beta _ | gamma _ | sm _ | uw _ | sw _ =>
      change fmul 0 _ = if _ then 0 else 0; rw [fmul_zero_left]; split_ifs <;> rfl
  | sw l =>
    cases b2 with
    | idemp w =>
      rw [bmul_idemp_left]
      by_cases h1 : tgt (.sw l) = w <;> by_cases h2 : src (.sw l) = v <;>
        simp [h1, h2, fmul_eb, bmul_idemp_right, fmul_zero_left]
    | alpha _ | beta _ | gamma _ | sm _ | uw _ | sw _ =>
      change fmul 0 _ = if _ then 0 else 0; rw [fmul_zero_left]; split_ifs <;> rfl

lemma zmod2_eq_zero_or_one (x : F2) : x = 0 ∨ x = 1 :=
  match x with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

lemma layer_le_three (v : Vert) : layer v ≤ 3 := by
  cases v <;> simp [layer]

lemma layer_lt_of_nonidemp {b : BIdx} (hb : ∀ v, b ≠ .idemp v) :
    layer (src b) < layer (tgt b) := by
  cases b with
  | idemp v => exact absurd rfl (hb v)
  | alpha _ | beta _ | gamma _ | sm _ | uw _ | sw _ => simp [src, tgt, layer]

lemma fmul_eq_zero_of_src_ne_tgt_bmul_left {b3 b2 b1 : BIdx} (h : src b2 ≠ tgt b1) :
    fmul (bmul b3 b2) (eb b1) = 0 := by
  have h1 : fmul (bmul b3 b2) (eb (.idemp (src b2))) = bmul b3 b2 := by
    rw [fmul_bmul_idemp_right]; simp
  rw [← h1]
  rw [fanoAlg_eq_sum_eb (bmul b3 b2), fmul_sum_left, fmul_sum_left]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [fmul_smul_left, fmul_smul_left, fmul_eb, bmul_idemp_right]
  split_ifs with hc
  · have hcb : bmul c b1 = 0 := bmul_eq_zero_of_src_ne_tgt (by rw [hc]; exact h)
    rw [fmul_eb, hcb, smul_zero]
  · rw [fmul_zero_left, smul_zero]

lemma fmul_eq_zero_of_src_ne_tgt_bmul_right {b3 b2 b1 : BIdx} (h : src b3 ≠ tgt b2) :
    fmul (eb b3) (bmul b2 b1) = 0 := by
  have h1 : fmul (eb (.idemp (tgt b2))) (bmul b2 b1) = bmul b2 b1 := by
    rw [fmul_idemp_left_bmul]; simp
  rw [← h1, fanoAlg_eq_sum_eb (bmul b2 b1), fmul_sum_right, fmul_sum_right]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [fmul_smul_right, fmul_smul_right, fmul_eb, bmul_idemp_left]
  split_ifs with hc
  · have hcb : bmul b3 c = 0 := bmul_eq_zero_of_src_ne_tgt (by rw [hc]; exact h)
    rw [fmul_eb, hcb, smul_zero]
  · rw [fmul_zero_right, smul_zero]

lemma fmul_bmul_assoc_nonidemp {b3 b2 b1 : BIdx}
    (h3 : ∀ v, b3 ≠ .idemp v) (h2 : ∀ v, b2 ≠ .idemp v) (h1 : ∀ v, b1 ≠ .idemp v) :
    fmul (bmul b3 b2) (eb b1) = fmul (eb b3) (bmul b2 b1) := by
  by_cases hs32 : src b3 = tgt b2
  · by_cases hs21 : src b2 = tgt b1
    · have hl1 := layer_lt_of_nonidemp h1
      have hl2 := layer_lt_of_nonidemp h2
      have hl3 := layer_lt_of_nonidemp h3
      have hle := layer_le_three (tgt b3)
      have heq32 : layer (src b3) = layer (tgt b2) := congrArg layer hs32
      have heq21 : layer (src b2) = layer (tgt b1) := congrArg layer hs21
      have hb3 : ∃ l, b3 = .gamma l := by
        cases b3 with
        | idemp v => exact absurd rfl (h3 v)
        | gamma l => exact ⟨l, rfl⟩
        | alpha _ | beta _ | sm _ | uw _ | sw _ =>
          simp [src, tgt, layer] at hl1 hl2 hl3 hle heq32 heq21; omega
      have hb2 : ∃ p, b2 = .beta p := by
        cases b2 with
        | idemp v => exact absurd rfl (h2 v)
        | beta p => exact ⟨p, rfl⟩
        | alpha _ | gamma _ | sm _ | uw _ | sw _ =>
          simp [src, tgt, layer] at hl1 hl2 hl3 hle heq32 heq21; omega
      have hb1 : ∃ p', b1 = .alpha p' := by
        cases b1 with
        | idemp v => exact absurd rfl (h1 v)
        | alpha p' => exact ⟨p', rfl⟩
        | beta _ | gamma _ | sm _ | uw _ | sw _ =>
          simp [src, tgt, layer] at hl1 hl2 hl3 hle heq32 heq21; omega
      rcases hb3 with ⟨l, rfl⟩; rcases hb2 with ⟨p, rfl⟩; rcases hb1 with ⟨p', rfl⟩
      simp only [bmul]
      by_cases hp : p = p'
      · subst hp
        simp only [↓reduceIte, fmul_sum_right, fmul_smul_right, fmul_eb, bmul, smul_smul,
          ← Finset.sum_smul]
        have hsum : (∑ i : Fin 3, p.1 i * l.1 i) = fanoDot l p := by
          unfold fanoDot; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [hsum]
        split_ifs with hd
        · rcases zmod2_eq_zero_or_one (fanoDot l p) with h0 | h1'
          · exact absurd h0 hd
          · simp [h1', fmul_eb, bmul]
        · simp [not_not.mp hd, fmul_zero_left]
      · simp only [hp, ↓reduceIte, fmul_zero_right]
        split_ifs <;> simp [fmul_eb, bmul, hp, fmul_zero_left]
    · rw [fmul_eq_zero_of_src_ne_tgt_bmul_left hs21, bmul_eq_zero_of_src_ne_tgt hs21,
        fmul_zero_right]
  · rw [bmul_eq_zero_of_src_ne_tgt hs32, fmul_zero_left,
      fmul_eq_zero_of_src_ne_tgt_bmul_right hs32]

lemma fmul_bmul_assoc (b3 b2 b1 : BIdx) :
    fmul (bmul b3 b2) (eb b1) = fmul (eb b3) (bmul b2 b1) := by
  by_cases h3 : ∃ v, b3 = .idemp v
  · rcases h3 with ⟨v, rfl⟩
    rw [bmul_idemp_left, fmul_idemp_left_bmul]
    split_ifs <;> simp [fmul_eb, fmul_zero_left]
  · by_cases h1 : ∃ v, b1 = .idemp v
    · rcases h1 with ⟨v, rfl⟩
      rw [bmul_idemp_right, fmul_bmul_idemp_right]
      split_ifs <;> simp [fmul_eb, fmul_zero_right]
    · by_cases h2 : ∃ v, b2 = .idemp v
      · rcases h2 with ⟨v, rfl⟩
        rw [bmul_idemp_right, bmul_idemp_left]
        by_cases hs : src b3 = v <;> by_cases ht : tgt b1 = v
        · simp [hs, ht, fmul_eb]
        · simp [hs, ht, fmul_eb, fmul_zero_right,
            bmul_eq_zero_of_src_ne_tgt (by rw [hs]; exact Ne.symm ht)]
        · simp [hs, ht, fmul_eb, fmul_zero_left,
            bmul_eq_zero_of_src_ne_tgt (by rw [ht]; exact hs)]
        · simp [hs, ht, fmul_zero_left, fmul_zero_right]
      · exact fmul_bmul_assoc_nonidemp (by simpa using h3) (by simpa using h2) (by simpa using h1)

lemma fmul_assoc (x y z : FanoAlg) : fmul (fmul x y) z = fmul x (fmul y z) := by
  conv_lhs => rw [fanoAlg_eq_sum_eb x, fanoAlg_eq_sum_eb y, fanoAlg_eq_sum_eb z]
  conv_rhs => rw [fanoAlg_eq_sum_eb x, fanoAlg_eq_sum_eb y, fanoAlg_eq_sum_eb z]
  simp only [fmul_sum_left, fmul_sum_right, fmul_smul_left, fmul_smul_right, fmul_eb]
  refine Finset.sum_congr rfl fun b1 _ => congrArg (_ • ·) ?_
  refine Finset.sum_congr rfl fun b2 _ => congrArg (_ • ·) ?_
  refine Finset.sum_congr rfl fun b3 _ => congrArg (_ • ·) ?_
  exact fmul_bmul_assoc b3 b2 b1

lemma fone_mul (x : FanoAlg) : fmul fone x = x := by
  rw [fanoAlg_eq_sum_eb x, fone, fmul_sum_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [fmul_smul_right, fmul_sum_left]
  simp only [fmul_eb, bmul_idemp_left, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma mul_fone (x : FanoAlg) : fmul x fone = x := by
  rw [fanoAlg_eq_sum_eb x, fone, fmul_sum_left]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [fmul_smul_left, fmul_sum_right]
  simp only [fmul_eb, bmul_idemp_right, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

instance : Ring FanoAlg where
  mul := fmul
  one := fone
  mul_assoc := fmul_assoc
  one_mul := fone_mul
  mul_one := mul_fone
  left_distrib := fmul_add_right
  right_distrib := fmul_add_left
  zero_mul := fmul_zero_left
  mul_zero := fmul_zero_right

instance : Algebra F2 FanoAlg where
  algebraMap :=
    { toFun := fun r => r • fone
      map_one' := one_smul F2 fone
      map_mul' := fun r s => by
        change (r * s) • fone = fmul (r • fone) (s • fone)
        rw [fmul_smul_left, fmul_smul_right, fone_mul, smul_smul]
      map_zero' := zero_smul F2 fone
      map_add' := fun r s => add_smul r s fone }
  commutes' := fun r x => by
    change fmul (r • fone) x = fmul x (r • fone)
    rw [fmul_smul_left, fmul_smul_right, fone_mul, mul_fone]
  smul_def' := fun r x => by
    change r • x = fmul (r • fone) x
    rw [fmul_smul_left, fone_mul]

def fanoGrading (n : ℤ) : Submodule F2 FanoAlg := if n = 0 then ⊤ else ⊥

lemma fanoGrading_isInternal : DirectSum.IsInternal fanoGrading := by
  constructor
  · intro x y hxy
    have h0 : ∀ i : ℤ, i ≠ 0 → x i = 0 ∧ y i = 0 := by
      intro i hi
      have hx := (x i).2
      have hy := (y i).2
      simp only [fanoGrading, hi, ↓reduceIte, Submodule.mem_bot] at hx hy
      exact ⟨Subtype.ext hx, Subtype.ext hy⟩
    have hx_eq : x = DirectSum.of (fun i => fanoGrading i) 0 (x 0) := by
      apply DFinsupp.ext; intro i
      by_cases hi : i = 0
      · subst hi; simp
      · rw [(h0 i hi).1]
        exact (DirectSum.of_eq_of_ne (β := fun i => fanoGrading i) 0 i (x 0) hi).symm
    have hy_eq : y = DirectSum.of (fun i => fanoGrading i) 0 (y 0) := by
      apply DFinsupp.ext; intro i
      by_cases hi : i = 0
      · subst hi; simp
      · rw [(h0 i hi).2]
        exact (DirectSum.of_eq_of_ne (β := fun i => fanoGrading i) 0 i (y 0) hi).symm
    rw [hx_eq, hy_eq] at hxy ⊢
    simp only [DirectSum.coeAddMonoidHom_of] at hxy
    exact congrArg (DirectSum.of (fun i => fanoGrading i) 0) (Subtype.ext hxy)
  · intro a
    refine ⟨DirectSum.of (fun i => fanoGrading i) 0 ⟨a, by simp [fanoGrading]⟩, ?_⟩
    simp

def fanoDG : DGAlgebra F2 where
  carrier := FanoAlg
  grading := fanoGrading
  isInternal := fanoGrading_isInternal
  one_mem := by simp [fanoGrading]
  mul_mem := by
    intro p q x y hx hy
    by_cases hp : p = 0 <;> by_cases hq : q = 0
    · subst hp; subst hq; simp [fanoGrading]
    · simp [fanoGrading, hq] at hy; subst hy; simp
    · simp [fanoGrading, hp] at hx; subst hx; simp
    · simp [fanoGrading, hp] at hx; subst hx; simp
  d := 0
  d_mem := fun _ => Submodule.zero_mem _
  d_comp := fun _ => rfl
  d_mul := fun _ _ => by simp

-- ============================================================
-- Section 2: Homological smoothness of fanoDG (length-3 bar resolution)
-- ============================================================

abbrev Ae := FanoAlg ⊗[F2] FanoAlgᵐᵒᵖ

lemma eb_mul_eb (b2 b1 : BIdx) : eb b2 * eb b1 = bmul b2 b1 := fmul_eb b2 b1

lemma eb_idemp_mul (v : Vert) (b : BIdx) :
    eb (.idemp v) * eb b = if tgt b = v then eb b else 0 := by
  rw [eb_mul_eb, bmul_idemp_left]

lemma eb_mul_idemp (b : BIdx) (v : Vert) :
    eb b * eb (.idemp v) = if src b = v then eb b else 0 := by
  rw [eb_mul_eb, bmul_idemp_right]

lemma eb_idemp_mul_self (v : Vert) : eb (.idemp v) * eb (.idemp v) = eb (.idemp v) := by
  simp [eb_idemp_mul, tgt]

lemma eb_idemp_mul_ne {v w : Vert} (h : v ≠ w) : eb (.idemp v) * eb (.idemp w) = 0 := by
  simp [eb_idemp_mul, tgt, h.symm]

lemma fano_mul_idemp_coeff (a : FanoAlg) (v : Vert) (b : BIdx) :
    (a * eb (.idemp v)).coeff b = if src b = v then a.coeff b else 0 := by
  conv_lhs => rw [fanoAlg_eq_sum_eb a]
  rw [Finset.sum_mul, coeff_sum]
  have hterm : ∀ c : BIdx, (a.coeff c • eb c * eb (.idemp v)).coeff b =
      if c = b ∧ src c = v then a.coeff c else 0 := by
    intro c
    rw [Algebra.smul_mul_assoc, eb_mul_idemp]
    split_ifs with h1 h2 h3
    · rw [coeff_smul, eb_coeff, if_pos h2.1.symm, mul_one]
    · rw [coeff_smul, eb_coeff, if_neg (fun heq => h2 ⟨heq.symm, h1⟩), mul_zero]
    · exact absurd h3.2 h1
    · rw [smul_zero, coeff_zero]
  simp_rw [hterm]
  by_cases hv : src b = v
  · rw [if_pos hv, Finset.sum_eq_single b]
    · simp [hv]
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ b) h
  · simp only [hv, ↓reduceIte]
    refine Finset.sum_eq_zero fun c _ => ?_
    split_ifs with h
    · exact absurd (h.1 ▸ h.2) hv
    · rfl

def idempAe (v u : Vert) : Ae :=
  eb (.idemp v) ⊗ₜ[F2] MulOpposite.op (eb (.idemp u))

lemma idempAe_mul_self (v u : Vert) : idempAe v u * idempAe v u = idempAe v u := by
  simp [idempAe, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, eb_idemp_mul_self]

def rightMulAe (e : Ae) : Ae →ₗ[Ae] Ae where
  toFun x := x * e
  map_add' x y := add_mul x y e
  map_smul' r x := mul_assoc r x e

abbrev LeftIdealAe (v u : Vert) : Type := LinearMap.range (rightMulAe (idempAe v u))

lemma leftIdealAe_mul_idemp {v u : Vert} (x : LeftIdealAe v u) :
    x.1 * idempAe v u = x.1 := by
  rcases x.2 with ⟨y, hy⟩
  rw [← hy, rightMulAe, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc, idempAe_mul_self]

lemma leftIdealAe_mem {v u : Vert} {x : Ae} (hx : x * idempAe v u = x) :
    x ∈ LinearMap.range (rightMulAe (idempAe v u)) :=
  ⟨x, hx⟩

def rmulMap (v u v' u' : Vert) (y : Ae) (hy : y * idempAe v' u' = y) :
    LeftIdealAe v u →ₗ[Ae] LeftIdealAe v' u' where
  toFun x := ⟨x.1 * y, leftIdealAe_mem (by rw [mul_assoc, hy])⟩
  map_add' x z := Subtype.ext (add_mul x.1 z.1 y)
  map_smul' r x := Subtype.ext (mul_assoc r x.1 y)

def isNonIdemp : BIdx → Bool
  | .idemp _ => false
  | _ => true

lemma isNonIdemp_iff (b : BIdx) : isNonIdemp b = true ↔ ∀ v, b ≠ .idemp v := by
  cases b <;> simp [isNonIdemp]

structure JIdx : Type where
  val : BIdx
  nonidemp : isNonIdemp val = true
  deriving DecidableEq

lemma JIdx.ne_idemp (j : JIdx) (v : Vert) : j.val ≠ .idemp v :=
  (isNonIdemp_iff j.val).mp j.nonidemp v

lemma JIdx.ext {a b : JIdx} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

instance : Finite JIdx :=
  Finite.of_injective JIdx.val (fun a b h => by cases a; cases b; simp_all)
noncomputable instance : Fintype JIdx := Fintype.ofFinite JIdx

lemma layer_lt_of_jidx (j : JIdx) : layer (src j.val) < layer (tgt j.val) :=
  layer_lt_of_nonidemp j.ne_idemp

lemma jidx_mul_coeff_idemp (j1 j2 : JIdx) (v : Vert) :
    (eb j1.val * eb j2.val).coeff (.idemp v) = 0 := by
  rcases j1 with ⟨b1, h1⟩; rcases j2 with ⟨b2, h2⟩
  have h1' := (isNonIdemp_iff b1).mp h1
  have h2' := (isNonIdemp_iff b2).mp h2
  rw [eb_mul_eb]
  cases b1 with
  | idemp w => exact absurd rfl (h1' w)
  | alpha _ | sm _ | sw _ =>
    cases b2 with
    | idemp w => exact absurd rfl (h2' w)
    | alpha _ | beta _ | gamma _ | sm _ | uw _ | sw _ => rfl
  | beta p =>
    cases b2 with
    | idemp w => exact absurd rfl (h2' w)
    | alpha p' =>
      change (if p = p' then ∑ i : Fin 3, p.1 i • eb (.sm i) else 0).coeff _ = 0
      split_ifs
      · rw [coeff_sum]; refine Finset.sum_eq_zero fun i _ => ?_
        rw [coeff_smul, eb_coeff]; simp
      · rfl
    | beta _ | gamma _ | sm _ | uw _ | sw _ => rfl
  | gamma l =>
    cases b2 with
    | idemp w => exact absurd rfl (h2' w)
    | beta p =>
      change (if h : fanoDot l p ≠ 0 then eb (.uw ⟨(p, l), h⟩) else 0).coeff _ = 0
      split_ifs
      · rw [eb_coeff]; simp
      · rfl
    | sm i =>
      change (l.1 i • eb (.sw l)).coeff (.idemp v) = 0
      rw [coeff_smul, eb_coeff]; simp
    | alpha _ | gamma _ | uw _ | sw _ => rfl
  | uw pl =>
    cases b2 with
    | idemp w => exact absurd rfl (h2' w)
    | alpha p' =>
      change (if pl.1.1 = p' then eb (.sw pl.1.2) else 0).coeff _ = 0
      split_ifs
      · rw [eb_coeff]; simp
      · rfl
    | beta _ | gamma _ | sm _ | uw _ | sw _ => rfl

lemma jidx_mul_coeff_eq_zero_of_ne (j1 j2 k : JIdx)
    (h : tgt k.val ≠ tgt j1.val ∨ src k.val ≠ src j2.val) :
    (eb j1.val * eb j2.val).coeff k.val = 0 := by
  rcases j1 with ⟨b1, h1⟩; rcases j2 with ⟨b2, h2⟩; rcases k with ⟨bk, hk⟩
  have h1' := (isNonIdemp_iff b1).mp h1
  have h2' := (isNonIdemp_iff b2).mp h2
  cases b1 with
  | idemp w => exact absurd rfl (h1' w)
  | alpha _ | beta _ | gamma _ | sm _ | uw _ | sw _ =>
    cases b2 with
    | idemp w => exact absurd rfl (h2' w)
    | alpha _ | beta _ | gamma _ | sm _ | uw _ | sw _ =>
      simp only [eb_mul_eb, bmul]
      all_goals
        first
        | rfl
        | (split_ifs with hs
           · rw [coeff_sum]; refine Finset.sum_eq_zero fun i _ => ?_
             rw [coeff_smul, eb_coeff]; split_ifs with hbk
             · subst hbk; subst hs; simp [src, tgt] at h
             · simp
           · rfl)
        | (split_ifs with hs
           · rw [eb_coeff]; split_ifs with hbk
             · subst hbk; simp [src, tgt] at h
             · rfl
           · rfl)
        | (rw [coeff_smul, eb_coeff]; split_ifs with hbk
           · subst hbk; simp [src, tgt] at h
           · simp)

lemma sum_bidx_eq_idemp_add_jidx {M : Type*} [AddCommMonoid M] (f : BIdx → M) :
    (∑ b : BIdx, f b) = (∑ v : Vert, f (.idemp v)) + ∑ j : JIdx, f j.val := by
  classical
  have hsplit : (∑ b : BIdx, f b) =
      (∑ b ∈ Finset.univ.filter (fun b => isNonIdemp b = false), f b) +
      (∑ b ∈ Finset.univ.filter (fun b => isNonIdemp b = true), f b) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b => isNonIdemp b = false)]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext b; simp
  rw [hsplit]
  congr 1
  · symm
    refine Finset.sum_bij (fun (v : Vert) _ => BIdx.idemp v)
      (fun v _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl)
      (fun v1 _ v2 _ h => BIdx.idemp.inj h)
      (fun b hb => ?_)
      (fun _ _ => rfl)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    cases b with
    | idemp v => exact ⟨v, Finset.mem_univ v, rfl⟩
    | alpha _ | beta _ | gamma _ | sm _ | uw _ | sw _ => simp [isNonIdemp] at hb
  · symm
    refine Finset.sum_bij (fun (j : JIdx) _ => j.val)
      (fun j _ => by simp [j.nonidemp])
      (fun j1 _ j2 _ h => by cases j1; cases j2; simp_all)
      (fun b hb => ?_)
      (fun _ _ => rfl)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact ⟨⟨b, hb⟩, Finset.mem_univ _, rfl⟩

lemma eb_jidx_mul_eq_sum_jidx (j1 j2 : JIdx) :
    eb j1.val * eb j2.val = ∑ k : JIdx, (eb j1.val * eb j2.val).coeff k.val • eb k.val := by
  conv_lhs => rw [fanoAlg_eq_sum_eb (eb j1.val * eb j2.val), sum_bidx_eq_idemp_add_jidx]
  have h0 : (∑ v : Vert, (eb j1.val * eb j2.val).coeff (.idemp v) • eb (.idemp v)) = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [jidx_mul_coeff_idemp, zero_smul]
  rw [h0, zero_add]

abbrev Path0 := Vert
abbrev Path1 := JIdx

structure Path2 : Type where
  j1 : JIdx
  j2 : JIdx
  h : src j1.val = tgt j2.val
  deriving DecidableEq

instance : Finite Path2 :=
  Finite.of_injective (fun p : Path2 => (p.j1, p.j2))
    (fun a b h => by cases a; cases b; simp_all)
noncomputable instance : Fintype Path2 := Fintype.ofFinite Path2

structure Path3 : Type where
  j1 : JIdx
  j2 : JIdx
  j3 : JIdx
  h12 : src j1.val = tgt j2.val
  h23 : src j2.val = tgt j3.val
  deriving DecidableEq

instance : Finite Path3 :=
  Finite.of_injective (fun p : Path3 => (p.j1, p.j2, p.j3))
    (fun a b h => by cases a; cases b; simp_all)
noncomputable instance : Fintype Path3 := Fintype.ofFinite Path3

lemma path3_layer_tgt (p : Path3) : layer (tgt p.j1.val) = 3 := by
  have hl1 := layer_lt_of_jidx p.j1
  have hl2 := layer_lt_of_jidx p.j2
  have hl3 := layer_lt_of_jidx p.j3
  have h12 : layer (src p.j1.val) = layer (tgt p.j2.val) := congrArg layer p.h12
  have h23 : layer (src p.j2.val) = layer (tgt p.j3.val) := congrArg layer p.h23
  have hle := layer_le_three (tgt p.j1.val)
  omega

abbrev P0 := ∀ v : Path0, LeftIdealAe v v
abbrev P1 := ∀ j : Path1, LeftIdealAe (tgt j.val) (src j.val)
abbrev P2 := ∀ p : Path2, LeftIdealAe (tgt p.j1.val) (src p.j2.val)
abbrev P3 := ∀ p : Path3, LeftIdealAe (tgt p.j1.val) (src p.j3.val)

structure Ptotal : Type where
  p0 : P0
  p1 : P1
  p2 : P2
  p3 : P3

lemma Ptotal.ext {x y : Ptotal} (h0 : x.p0 = y.p0) (h1 : x.p1 = y.p1)
    (h2 : x.p2 = y.p2) (h3 : x.p3 = y.p3) : x = y := by
  cases x; cases y; subst h0; subst h1; subst h2; subst h3; rfl

instance : Add Ptotal := ⟨fun x y => ⟨x.p0 + y.p0, x.p1 + y.p1, x.p2 + y.p2, x.p3 + y.p3⟩⟩
instance : Zero Ptotal := ⟨⟨0, 0, 0, 0⟩⟩
instance : Neg Ptotal := ⟨fun x => ⟨-x.p0, -x.p1, -x.p2, -x.p3⟩⟩
instance : Sub Ptotal := ⟨fun x y => ⟨x.p0 - y.p0, x.p1 - y.p1, x.p2 - y.p2, x.p3 - y.p3⟩⟩

instance : AddCommGroup Ptotal where
  add_assoc x y z := Ptotal.ext (add_assoc x.p0 y.p0 z.p0) (add_assoc x.p1 y.p1 z.p1)
    (add_assoc x.p2 y.p2 z.p2) (add_assoc x.p3 y.p3 z.p3)
  zero_add x := Ptotal.ext (zero_add x.p0) (zero_add x.p1) (zero_add x.p2) (zero_add x.p3)
  add_zero x := Ptotal.ext (add_zero x.p0) (add_zero x.p1) (add_zero x.p2) (add_zero x.p3)
  add_comm x y := Ptotal.ext (add_comm x.p0 y.p0) (add_comm x.p1 y.p1)
    (add_comm x.p2 y.p2) (add_comm x.p3 y.p3)
  neg_add_cancel x := Ptotal.ext (neg_add_cancel x.p0) (neg_add_cancel x.p1)
    (neg_add_cancel x.p2) (neg_add_cancel x.p3)
  sub_eq_add_neg x y := Ptotal.ext (sub_eq_add_neg x.p0 y.p0) (sub_eq_add_neg x.p1 y.p1)
    (sub_eq_add_neg x.p2 y.p2) (sub_eq_add_neg x.p3 y.p3)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : SMul Ae Ptotal := ⟨fun r x => ⟨r • x.p0, r • x.p1, r • x.p2, r • x.p3⟩⟩

instance : Module Ae Ptotal where
  one_smul x := Ptotal.ext (one_smul Ae x.p0) (one_smul Ae x.p1)
    (one_smul Ae x.p2) (one_smul Ae x.p3)
  mul_smul r s x := Ptotal.ext (mul_smul r s x.p0) (mul_smul r s x.p1)
    (mul_smul r s x.p2) (mul_smul r s x.p3)
  smul_zero r := Ptotal.ext (smul_zero r) (smul_zero r) (smul_zero r) (smul_zero r)
  smul_add r x y := Ptotal.ext (smul_add r x.p0 y.p0) (smul_add r x.p1 y.p1)
    (smul_add r x.p2 y.p2) (smul_add r x.p3 y.p3)
  add_smul r s x := Ptotal.ext (add_smul r s x.p0) (add_smul r s x.p1)
    (add_smul r s x.p2) (add_smul r s x.p3)
  zero_smul x := Ptotal.ext (zero_smul Ae x.p0) (zero_smul Ae x.p1)
    (zero_smul Ae x.p2) (zero_smul Ae x.p3)

instance : Module F2 Ptotal where
  smul r x := (r • (1 : Ae)) • x
  one_smul x := by change ((1 : F2) • (1 : Ae)) • x = x; rw [one_smul, one_smul]
  mul_smul r s x := by
    change ((r * s) • (1 : Ae)) • x = (r • (1 : Ae)) • ((s • (1 : Ae)) • x)
    rw [← mul_smul (r • (1 : Ae)) (s • (1 : Ae)) x, smul_mul_assoc, mul_smul_comm, one_mul,
      smul_smul]
  smul_zero r := smul_zero (r • (1 : Ae))
  smul_add r x y := smul_add (r • (1 : Ae)) x y
  add_smul r s x := by
    change ((r + s) • (1 : Ae)) • x = (r • (1 : Ae)) • x + (s • (1 : Ae)) • x
    rw [add_smul, add_smul]
  zero_smul x := by change ((0 : F2) • (1 : Ae)) • x = 0; rw [zero_smul F2 (1 : Ae), zero_smul Ae x]

instance : IsScalarTower F2 Ae Ptotal where
  smul_assoc r a x := by
    change (r • a) • x = (r • (1 : Ae)) • (a • x)
    rw [← mul_smul (r • (1 : Ae)) a x, smul_mul_assoc, one_mul]

abbrev PathSum := Path0 ⊕ Path1 ⊕ Path2 ⊕ Path3

def retractPtotal : (PathSum → Ae) →ₗ[Ae] Ptotal where
  toFun f :=
    ⟨ fun v => LinearMap.rangeRestrict (rightMulAe (idempAe v v)) (f (Sum.inl v)),
      fun j => LinearMap.rangeRestrict (rightMulAe (idempAe (tgt j.val) (src j.val)))
        (f (Sum.inr (Sum.inl j))),
      fun p => LinearMap.rangeRestrict (rightMulAe (idempAe (tgt p.j1.val) (src p.j2.val)))
        (f (Sum.inr (Sum.inr (Sum.inl p)))),
      fun p => LinearMap.rangeRestrict (rightMulAe (idempAe (tgt p.j1.val) (src p.j3.val)))
        (f (Sum.inr (Sum.inr (Sum.inr p)))) ⟩
  map_add' f g := Ptotal.ext
    (by ext v; exact add_mul (f _) (g _) _)
    (by ext j; exact add_mul (f _) (g _) _)
    (by ext p; exact add_mul (f _) (g _) _)
    (by ext p; exact add_mul (f _) (g _) _)
  map_smul' r f := Ptotal.ext
    (by ext v; exact mul_assoc r (f _) _)
    (by ext j; exact mul_assoc r (f _) _)
    (by ext p; exact mul_assoc r (f _) _)
    (by ext p; exact mul_assoc r (f _) _)

def sectionPtotal : Ptotal →ₗ[Ae] (PathSum → Ae) where
  toFun x
    | Sum.inl v => (x.p0 v).1
    | Sum.inr (Sum.inl j) => (x.p1 j).1
    | Sum.inr (Sum.inr (Sum.inl p)) => (x.p2 p).1
    | Sum.inr (Sum.inr (Sum.inr p)) => (x.p3 p).1
  map_add' _ _ := by funext s; rcases s with v | j | p | p <;> rfl
  map_smul' _ _ := by funext s; rcases s with v | j | p | p <;> rfl

lemma retract_comp_section : retractPtotal.comp sectionPtotal = LinearMap.id := by
  apply LinearMap.ext; intro x
  exact Ptotal.ext
    (by ext v; exact leftIdealAe_mul_idemp (x.p0 v))
    (by ext j; exact leftIdealAe_mul_idemp (x.p1 j))
    (by ext p; exact leftIdealAe_mul_idemp (x.p2 p))
    (by ext p; exact leftIdealAe_mul_idemp (x.p3 p))

lemma ptotal_finite : Module.Finite Ae Ptotal := by
  have hsurj : Function.Surjective retractPtotal :=
    Function.RightInverse.surjective (fun x => LinearMap.congr_fun retract_comp_section x)
  exact Module.Finite.of_surjective retractPtotal hsurj

lemma ptotal_projective : Module.Projective Ae Ptotal :=
  Module.Projective.of_split sectionPtotal retractPtotal retract_comp_section

lemma tmul_left_jidx_mul_idemp (j : JIdx) (u : Vert) :
    (eb j.val ⊗ₜ[F2] MulOpposite.op (eb (.idemp u))) * idempAe (src j.val) u =
      eb j.val ⊗ₜ[F2] MulOpposite.op (eb (.idemp u)) := by
  simp [idempAe, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
    eb_mul_idemp, src]

lemma tmul_right_jidx_mul_idemp (v : Vert) (j : JIdx) :
    (eb (.idemp v) ⊗ₜ[F2] MulOpposite.op (eb j.val)) * idempAe v (tgt j.val) =
      eb (.idemp v) ⊗ₜ[F2] MulOpposite.op (eb j.val) := by
  simp [idempAe, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
    eb_idemp_mul, tgt]

lemma smul_idempAe_mul_self (c : F2) (v u : Vert) :
    (c • idempAe v u) * idempAe v u = c • idempAe v u := by
  rw [smul_mul_assoc, idempAe_mul_self]

lemma dite_rmulMap_add {P : Prop} [Decidable P] {v u v' u' : Vert}
    (y : P → Ae) (hy : ∀ h : P, y h * idempAe v' u' = y h) (a b : LeftIdealAe v u) :
    (if h : P then (rmulMap v u v' u' (y h) (hy h) (a + b)).1 else (0 : Ae)) =
    (if h : P then (rmulMap v u v' u' (y h) (hy h) a).1 else 0) +
    (if h : P then (rmulMap v u v' u' (y h) (hy h) b).1 else 0) := by
  split_ifs <;> simp [rmulMap, add_mul]

lemma ite_rmulMap_add {P : Prop} [Decidable P] {v u v' u' : Vert}
    (y : Ae) (hy : y * idempAe v' u' = y) (a b : LeftIdealAe v u) :
    (if P then (rmulMap v u v' u' y hy (a + b)).1 else (0 : Ae)) =
    (if P then (rmulMap v u v' u' y hy a).1 else 0) +
    (if P then (rmulMap v u v' u' y hy b).1 else 0) := by
  split_ifs <;> simp [rmulMap, add_mul]

def d1 : P1 →ₗ[Ae] P0 where
  toFun x v :=
    (∑ j : Path1, if h : src j.val = v then
      rmulMap (tgt j.val) (src j.val) v v
        (eb j.val ⊗ₜ[F2] MulOpposite.op (eb (.idemp v)))
        (by rw [← h]; exact tmul_left_jidx_mul_idemp j (src j.val)) (x j) else 0) -
    (∑ j : Path1, if h : tgt j.val = v then
      rmulMap (tgt j.val) (src j.val) v v
        (eb (.idemp v) ⊗ₜ[F2] MulOpposite.op (eb j.val))
        (by rw [← h]; exact tmul_right_jidx_mul_idemp (tgt j.val) j) (x j) else 0)
  map_add' x y := by
    ext v
    simp only [Pi.add_apply, Submodule.coe_add, Submodule.coe_sub, AddSubmonoidClass.coe_finsetSum,
      apply_dite Subtype.val, ZeroMemClass.coe_zero, dite_rmulMap_add, Finset.sum_add_distrib]
    abel
  map_smul' r x := by
    ext v
    simp only [Pi.smul_apply, RingHom.id_apply, SetLike.val_smul, Submodule.coe_sub,
      AddSubmonoidClass.coe_finsetSum, apply_dite Subtype.val, ZeroMemClass.coe_zero,
      smul_sub, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_; split_ifs <;> simp [rmulMap]
    · refine Finset.sum_congr rfl fun j _ => ?_; split_ifs <;> simp [rmulMap]

def d2 : P2 →ₗ[Ae] P1 where
  toFun x k :=
    (∑ p : Path2, if h : p.j2 = k then
      rmulMap (tgt p.j1.val) (src p.j2.val) (tgt k.val) (src k.val)
        (eb p.j1.val ⊗ₜ[F2] MulOpposite.op (eb (.idemp (src k.val))))
        (by rw [← h, ← p.h]; exact tmul_left_jidx_mul_idemp p.j1 (src p.j2.val)) (x p) else 0) -
    (∑ p : Path2,
      rmulMap (tgt p.j1.val) (src p.j2.val) (tgt k.val) (src k.val)
        (((eb p.j1.val * eb p.j2.val).coeff k.val) • idempAe (tgt k.val) (src k.val))
        (smul_idempAe_mul_self _ _ _) (x p)) +
    (∑ p : Path2, if h : p.j1 = k then
      rmulMap (tgt p.j1.val) (src p.j2.val) (tgt k.val) (src k.val)
        (eb (.idemp (tgt k.val)) ⊗ₜ[F2] MulOpposite.op (eb p.j2.val))
        (by rw [← h, p.h]; exact tmul_right_jidx_mul_idemp (tgt p.j1.val) p.j2) (x p) else 0)
  map_add' x y := by
    ext k
    simp only [Pi.add_apply, Submodule.coe_add, Submodule.coe_sub, AddSubmonoidClass.coe_finsetSum,
      apply_dite Subtype.val, ZeroMemClass.coe_zero, dite_rmulMap_add]
    simp only [map_add, Submodule.coe_add, Finset.sum_add_distrib]
    abel
  map_smul' r x := by
    ext k
    simp only [Pi.smul_apply, RingHom.id_apply, SetLike.val_smul, Submodule.coe_add,
      Submodule.coe_sub, AddSubmonoidClass.coe_finsetSum, apply_dite Subtype.val,
      ZeroMemClass.coe_zero, smul_add, smul_sub, Finset.smul_sum]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun p _ => ?_; split_ifs <;> simp [rmulMap]
      · refine Finset.sum_congr rfl fun p _ => ?_; simp [rmulMap]
    · refine Finset.sum_congr rfl fun p _ => ?_; split_ifs <;> simp [rmulMap]

def d3 : P3 →ₗ[Ae] P2 where
  toFun x q :=
    (∑ p : Path3, if h : p.j2 = q.j1 ∧ p.j3 = q.j2 then
      rmulMap (tgt p.j1.val) (src p.j3.val) (tgt q.j1.val) (src q.j2.val)
        (eb p.j1.val ⊗ₜ[F2] MulOpposite.op (eb (.idemp (src q.j2.val))))
        (by rw [← h.1, ← h.2, ← p.h12]; exact tmul_left_jidx_mul_idemp p.j1 (src p.j3.val))
        (x p) else 0) -
    (∑ p : Path3, if p.j3 = q.j2 then
      rmulMap (tgt p.j1.val) (src p.j3.val) (tgt q.j1.val) (src q.j2.val)
        (((eb p.j1.val * eb p.j2.val).coeff q.j1.val) • idempAe (tgt q.j1.val) (src q.j2.val))
        (smul_idempAe_mul_self _ _ _) (x p) else 0) +
    (∑ p : Path3, if p.j1 = q.j1 then
      rmulMap (tgt p.j1.val) (src p.j3.val) (tgt q.j1.val) (src q.j2.val)
        (((eb p.j2.val * eb p.j3.val).coeff q.j2.val) • idempAe (tgt q.j1.val) (src q.j2.val))
        (smul_idempAe_mul_self _ _ _) (x p) else 0) -
    (∑ p : Path3, if h : p.j1 = q.j1 ∧ p.j2 = q.j2 then
      rmulMap (tgt p.j1.val) (src p.j3.val) (tgt q.j1.val) (src q.j2.val)
        (eb (.idemp (tgt q.j1.val)) ⊗ₜ[F2] MulOpposite.op (eb p.j3.val))
        (by rw [← h.1, ← h.2, p.h23]; exact tmul_right_jidx_mul_idemp (tgt p.j1.val) p.j3)
        (x p) else 0)
  map_add' x y := by
    ext q
    simp only [Pi.add_apply, Submodule.coe_add, Submodule.coe_sub, AddSubmonoidClass.coe_finsetSum,
      apply_dite Subtype.val, apply_ite Subtype.val, ZeroMemClass.coe_zero, dite_rmulMap_add,
      ite_rmulMap_add, Finset.sum_add_distrib]
    abel
  map_smul' r x := by
    ext q
    simp only [Pi.smul_apply, RingHom.id_apply, SetLike.val_smul, Submodule.coe_add,
      Submodule.coe_sub, AddSubmonoidClass.coe_finsetSum, apply_dite Subtype.val,
      apply_ite Subtype.val, ZeroMemClass.coe_zero, smul_add, smul_sub, Finset.smul_sum]
    congr 1
    · congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun p _ => ?_; split_ifs <;> simp [rmulMap]
        · refine Finset.sum_congr rfl fun p _ => ?_; split_ifs <;> simp [rmulMap]
      · refine Finset.sum_congr rfl fun p _ => ?_; split_ifs <;> simp [rmulMap]
    · refine Finset.sum_congr rfl fun p _ => ?_; split_ifs <;> simp [rmulMap]

def multAe : Ae →ₗ[F2] FanoAlg :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun b => a * MulOpposite.unop b
          map_add' := fun _ _ => mul_add a _ _
          map_smul' := fun r b => by simp [Algebra.mul_smul_comm] }
      map_add' := fun a1 a2 => by ext b; exact add_mul a1 a2 _
      map_smul' := fun r a => by ext b; simp [Algebra.smul_mul_assoc] }

lemma multAe_tmul (a b : FanoAlg) : multAe (a ⊗ₜ[F2] MulOpposite.op b) = a * b := rfl

lemma multAe_smul_ae (a b : FanoAlg) (x : Ae) :
    multAe ((a ⊗ₜ[F2] MulOpposite.op b) * x) = a * multAe x * b := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c d =>
    induction d using MulOpposite.rec' with
    | h d =>
      simp [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, multAe_tmul, mul_assoc]
  | add x y hx hy => simp [mul_add, map_add, hx, hy, add_mul]

def eps0 : P0 →ₗ[F2] FanoAlg where
  toFun x := ∑ v : Vert, multAe (x v).1
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.smul_sum]

lemma eps0_smul_ae (a b : FanoAlg) (x : P0) :
    eps0 ((a ⊗ₜ[F2] MulOpposite.op b) • x) = a * eps0 x * b := by
  simp only [eps0, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  exact multAe_smul_ae a b (x v).1

-- ============================================================
-- Section 2b: Contracting homotopy & homological smoothness
-- ============================================================

lemma op_sum {ι : Type*} (s : Finset ι) (f : ι → FanoAlg) :
    MulOpposite.op (∑ i ∈ s, f i) = ∑ i ∈ s, MulOpposite.op (f i) :=
  map_sum (MulOpposite.opAddEquiv : FanoAlg ≃+ FanoAlgᵐᵒᵖ) f s

def leftCoeff (b : BIdx) : Ae →ₗ[F2] FanoAlg :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun c => a.coeff b • MulOpposite.unop c
          map_add' := fun _ _ => smul_add _ _ _
          map_smul' := fun r c => by
            change a.coeff b • (r • MulOpposite.unop c) = r • (a.coeff b • MulOpposite.unop c)
            rw [smul_comm] }
      map_add' := fun a1 a2 => by ext c; exact add_smul (a1.coeff b) (a2.coeff b) _
      map_smul' := fun r a => by
        ext c
        change (r * a.coeff b) • MulOpposite.unop c = r • (a.coeff b • MulOpposite.unop c)
        rw [mul_smul] }

lemma leftCoeff_tmul (b : BIdx) (a c : FanoAlg) :
    leftCoeff b (a ⊗ₜ[F2] MulOpposite.op c) = a.coeff b • c := rfl

lemma ae_eq_sum_leftCoeff (x : Ae) :
    x = ∑ b : BIdx, eb b ⊗ₜ[F2] MulOpposite.op (leftCoeff b x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a c =>
    induction c using MulOpposite.rec' with
    | h c =>
      conv_lhs => rw [fanoAlg_eq_sum_eb a]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [leftCoeff_tmul, MulOpposite.op_smul, TensorProduct.smul_tmul]
  | add x y hx hy =>
    conv_lhs => rw [hx, hy]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_add, MulOpposite.op_add, TensorProduct.tmul_add]

lemma multAe_eq_sum_leftCoeff (x : Ae) :
    multAe x = ∑ b : BIdx, eb b * leftCoeff b x := by
  conv_lhs => rw [ae_eq_sum_leftCoeff x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun b _ => multAe_tmul _ _

lemma leftCoeff_mul_idempAe (b : BIdx) (v u : Vert) (x : Ae) :
    leftCoeff b (x * idempAe v u) =
      if src b = v then eb (.idemp u) * leftCoeff b x else 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a c =>
    induction c using MulOpposite.rec' with
    | h c =>
      rw [idempAe, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
        leftCoeff_tmul, leftCoeff_tmul, fano_mul_idemp_coeff]
      split_ifs
      · rw [Algebra.mul_smul_comm]
      · rw [zero_smul]
  | add x y hx hy =>
    rw [add_mul, map_add, map_add, hx, hy]
    split_ifs <;> simp [mul_add]

lemma leftCoeff_of_leftIdeal_ne {v u : Vert} (x : LeftIdealAe v u) {b : BIdx} (hb : src b ≠ v) :
    leftCoeff b x.1 = 0 := by
  rw [← leftIdealAe_mul_idemp x, leftCoeff_mul_idempAe, if_neg hb]

lemma idemp_mul_leftCoeff_of_leftIdeal {v u : Vert} (x : LeftIdealAe v u) (b : BIdx) :
    eb (.idemp u) * leftCoeff b x.1 = leftCoeff b x.1 := by
  rw [← leftIdealAe_mul_idemp x, leftCoeff_mul_idempAe]
  split_ifs
  · rw [← mul_assoc, eb_idemp_mul_self]
  · rw [mul_zero]

lemma leftIdeal_eq_sum_src {v u : Vert} (x : LeftIdealAe v u) :
    x.1 = eb (.idemp v) ⊗ₜ[F2] MulOpposite.op (leftCoeff (.idemp v) x.1) +
      ∑ j : JIdx, if src j.val = v then
        eb j.val ⊗ₜ[F2] MulOpposite.op (leftCoeff j.val x.1) else 0 := by
  conv_lhs => rw [ae_eq_sum_leftCoeff x.1, sum_bidx_eq_idemp_add_jidx]
  congr 1
  · rw [Finset.sum_eq_single v]
    · intro w _ hw
      rw [leftCoeff_of_leftIdeal_ne x (by simpa [src] using hw), MulOpposite.op_zero,
        TensorProduct.tmul_zero]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  · refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rfl
    · rw [leftCoeff_of_leftIdeal_ne x hj, MulOpposite.op_zero, TensorProduct.tmul_zero]

lemma leftIdeal_of_layer_three {v u : Vert} (hv : layer v = 3) (x : LeftIdealAe v u) :
    x.1 = eb (.idemp v) ⊗ₜ[F2] MulOpposite.op (leftCoeff (.idemp v) x.1) := by
  conv_lhs => rw [leftIdeal_eq_sum_src x]
  have h0 : (∑ j : JIdx, if src j.val = v then
      eb j.val ⊗ₜ[F2] MulOpposite.op (leftCoeff j.val x.1) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hj
    · have hl := layer_lt_of_jidx j
      have hle := layer_le_three (tgt j.val)
      rw [hj, hv] at hl
      omega
    · rfl
  rw [h0, add_zero]

lemma leftCoeff_mul_tmul_left (k : JIdx) {u : Vert} (j : JIdx) (x : LeftIdealAe (tgt j.val) u) :
    leftCoeff k.val (x.1 * (eb j.val ⊗ₜ[F2] MulOpposite.op (eb (.idemp u)))) =
      (if j = k then leftCoeff (.idemp (tgt k.val)) x.1 else 0) +
      ∑ p : Path2, if p.j2 = j then
        ((eb p.j1.val * eb p.j2.val).coeff k.val) • leftCoeff p.j1.val x.1 else 0 := by
  conv_lhs => rw [leftIdeal_eq_sum_src x]
  rw [add_mul, map_add, Finset.sum_mul, map_sum]
  congr 1
  · rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
      eb_idemp_mul, if_pos rfl, idemp_mul_leftCoeff_of_leftIdeal, leftCoeff_tmul, eb_coeff]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne : k.val ≠ j.val := fun heq => hjk (by cases j; cases k; simp_all)
      simp [hjk, hne]
  · have hsum1 :
        (∑ j1 : JIdx, leftCoeff k.val
          ((if src j1.val = tgt j.val then
              eb j1.val ⊗ₜ[F2] MulOpposite.op (leftCoeff j1.val x.1) else 0) *
            (eb j.val ⊗ₜ[F2] MulOpposite.op (eb (.idemp u))))) =
        ∑ j1 : JIdx, if src j1.val = tgt j.val then
          ((eb j1.val * eb j.val).coeff k.val) • leftCoeff j1.val x.1 else 0 := by
      refine Finset.sum_congr rfl fun j1 _ => ?_
      split_ifs with hs
      · rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
          idemp_mul_leftCoeff_of_leftIdeal, leftCoeff_tmul]
      · rw [zero_mul, map_zero]
    rw [hsum1]
    symm
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun (p : Path2) _ => p.j1)
      (fun p hp => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [← hp]; exact p.h)
      (fun p1 hp1 p2 hp2 heq => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        cases p1; cases p2; simp_all)
      (fun j1 hj1 => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1
        exact ⟨⟨j1, j, hj1⟩, by simp, rfl⟩)
      (fun p hp => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [hp])

lemma leftCoeff_mul_tmul_right (k : JIdx) (v : Vert) (j : JIdx) (y : Ae) (hv : src k.val = v) :
    leftCoeff k.val (y * (eb (.idemp v) ⊗ₜ[F2] MulOpposite.op (eb j.val))) =
      eb j.val * leftCoeff k.val y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a c =>
    induction c using MulOpposite.rec' with
    | h c =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, leftCoeff_tmul,
        leftCoeff_tmul, fano_mul_idemp_coeff, if_pos hv, Algebra.mul_smul_comm]
  | add y1 y2 h1 h2 => rw [add_mul, map_add, map_add, h1, h2, mul_add]

lemma leftCoeff_mul_smul_idempAe (k : JIdx) (c : F2) (v u : Vert) (y : Ae) :
    leftCoeff k.val (y * (c • idempAe v u)) =
      if src k.val = v then c • (eb (.idemp u) * leftCoeff k.val y) else 0 := by
  rw [mul_smul_comm, map_smul, leftCoeff_mul_idempAe]
  split_ifs <;> simp

-- Contracting homotopy maps hneg1, h0, h1, h2
def hneg1 : FanoAlg →ₗ[F2] P0 where
  toFun a v :=
    ⟨eb (.idemp v) ⊗ₜ[F2] MulOpposite.op (eb (.idemp v) * a),
     leftIdealAe_mem (by
       simp [idempAe, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
         ← mul_assoc, eb_idemp_mul_self])⟩
  map_add' a b := by
    ext v
    dsimp only [Pi.add_apply, Submodule.coe_add]
    rw [mul_add, MulOpposite.op_add, TensorProduct.tmul_add]
  map_smul' r a := by
    ext v
    simp only [Pi.smul_apply, RingHom.id_apply]
    change eb (.idemp v) ⊗ₜ[F2] MulOpposite.op (eb (.idemp v) * (r • a)) =
      r • (eb (.idemp v) ⊗ₜ[F2] MulOpposite.op (eb (.idemp v) * a))
    rw [Algebra.mul_smul_comm, MulOpposite.op_smul, TensorProduct.tmul_smul]

def h0 : P0 →ₗ[F2] P1 where
  toFun x j :=
    ⟨eb (.idemp (tgt j.val)) ⊗ₜ[F2] MulOpposite.op (leftCoeff j.val (x (src j.val)).1),
     leftIdealAe_mem (by
       simp [idempAe, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
         eb_idemp_mul_self, idemp_mul_leftCoeff_of_leftIdeal])⟩
  map_add' x y := by
    ext j
    change eb (.idemp (tgt j.val)) ⊗ₜ[F2] MulOpposite.op (leftCoeff j.val ((x _).1 + (y _).1)) = _
    rw [map_add, MulOpposite.op_add, TensorProduct.tmul_add]; rfl
  map_smul' r x := by
    ext j
    change eb (.idemp (tgt j.val)) ⊗ₜ[F2] MulOpposite.op (leftCoeff j.val (r • (x _).1)) = _
    rw [map_smul, MulOpposite.op_smul, TensorProduct.tmul_smul]; rfl

def h1 : P1 →ₗ[F2] P2 where
  toFun x p :=
    ⟨eb (.idemp (tgt p.j1.val)) ⊗ₜ[F2] MulOpposite.op (leftCoeff p.j1.val (x p.j2).1),
     leftIdealAe_mem (by
       simp [idempAe, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
         eb_idemp_mul_self, idemp_mul_leftCoeff_of_leftIdeal])⟩
  map_add' x y := by
    ext p
    change eb (.idemp (tgt p.j1.val)) ⊗ₜ[F2]
      MulOpposite.op (leftCoeff p.j1.val ((x p.j2).1 + (y p.j2).1)) = _
    rw [map_add, MulOpposite.op_add, TensorProduct.tmul_add]; rfl
  map_smul' r x := by
    ext p
    change eb (.idemp (tgt p.j1.val)) ⊗ₜ[F2]
      MulOpposite.op (leftCoeff p.j1.val (r • (x p.j2).1)) = _
    rw [map_smul, MulOpposite.op_smul, TensorProduct.tmul_smul]; rfl

def h2 : P2 →ₗ[F2] P3 where
  toFun x p :=
    ⟨eb (.idemp (tgt p.j1.val)) ⊗ₜ[F2]
        MulOpposite.op (leftCoeff p.j1.val (x ⟨p.j2, p.j3, p.h23⟩).1),
     leftIdealAe_mem (by
       simp [idempAe, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
         eb_idemp_mul_self, idemp_mul_leftCoeff_of_leftIdeal])⟩
  map_add' x y := by
    ext p
    change eb (.idemp (tgt p.j1.val)) ⊗ₜ[F2]
      MulOpposite.op (leftCoeff p.j1.val ((x _).1 + (y _).1)) = _
    rw [map_add, MulOpposite.op_add, TensorProduct.tmul_add]; rfl
  map_smul' r x := by
    ext p
    change eb (.idemp (tgt p.j1.val)) ⊗ₜ[F2]
      MulOpposite.op (leftCoeff p.j1.val (r • (x _).1)) = _
    rw [map_smul, MulOpposite.op_smul, TensorProduct.tmul_smul]; rfl

lemma eps0_d1 (x : P1) : eps0 (d1 x) = 0 := by
  simp only [eps0, d1, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sub,
    AddSubmonoidClass.coe_finsetSum, map_sub, map_sum, Finset.sum_sub_distrib,
    apply_dite Subtype.val, ZeroMemClass.coe_zero]
  rw [sub_eq_zero]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (src j.val), Finset.sum_eq_single (tgt j.val)]
  · simp only [↓reduceDIte, rmulMap, LinearMap.coe_mk, AddHom.coe_mk]
    have hmul : ∀ y : Ae,
        multAe (y * (eb j.val ⊗ₜ[F2] MulOpposite.op (eb (.idemp (src j.val))))) =
        multAe (y * (eb (.idemp (tgt j.val)) ⊗ₜ[F2] MulOpposite.op (eb j.val))) := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul a c =>
        induction c using MulOpposite.rec' with
        | h c =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, multAe_tmul,
            mul_assoc]
          rw [← mul_assoc (eb j.val) (eb (.idemp (src j.val))), eb_mul_idemp, if_pos rfl,
            ← mul_assoc (eb (.idemp (tgt j.val))) (eb j.val), eb_idemp_mul, if_pos rfl]
      | add y1 y2 h1 h2 => simp [add_mul, map_add, h1, h2]
    exact hmul (x j).1
  · intro v _ hv; rw [dif_neg (Ne.symm hv), map_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro v _ hv; rw [dif_neg (Ne.symm hv), map_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma eps0_hneg1 (a : FanoAlg) : eps0 (hneg1 a) = a := by
  simp only [eps0, hneg1, LinearMap.coe_mk, AddHom.coe_mk, multAe_tmul, ← mul_assoc,
    eb_idemp_mul_self, ← Finset.sum_mul]
  exact fone_mul a

lemma d1_h0_add_hneg1_eps0 (x : P0) : d1 (h0 x) + hneg1 (eps0 x) = x := by
  ext v
  simp only [Pi.add_apply, Submodule.coe_add, d1, h0, hneg1, eps0, LinearMap.coe_mk, AddHom.coe_mk,
    Submodule.coe_sub, AddSubmonoidClass.coe_finsetSum, apply_dite Subtype.val,
    ZeroMemClass.coe_zero, rmulMap]
  have hs1 :
      (∑ j : JIdx, if h : src j.val = v then
        (eb (.idemp (tgt j.val)) ⊗ₜ[F2] MulOpposite.op (leftCoeff j.val (x (src j.val)).1)) *
        (eb j.val ⊗ₜ[F2] MulOpposite.op (eb (.idemp v))) else 0) =
      ∑ j : JIdx, if src j.val = v then
        eb j.val ⊗ₜ[F2] MulOpposite.op (leftCoeff j.val (x v).1) else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · subst hj
      rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, eb_idemp_mul, if_pos rfl,
        idemp_mul_leftCoeff_of_leftIdeal]
    · rfl
  have hs2 :
      (∑ j : JIdx, if h : tgt j.val = v then
        (eb (.idemp (tgt j.val)) ⊗ₜ[F2] MulOpposite.op (leftCoeff j.val (x (src j.val)).1)) *
        (eb (.idemp v) ⊗ₜ[F2] MulOpposite.op (eb j.val)) else 0) =
      eb (.idemp v) ⊗ₜ[F2] MulOpposite.op
        (∑ j : JIdx, if tgt j.val = v then
          eb j.val * leftCoeff j.val (x (src j.val)).1 else 0) := by
    rw [op_sum, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · subst hj
      rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, eb_idemp_mul_self]
    · rw [MulOpposite.op_zero, TensorProduct.tmul_zero]
  have hs3 :
      eb (.idemp v) * (∑ u : Vert, multAe (x u).1) =
      leftCoeff (.idemp v) (x v).1 +
        ∑ j : JIdx, if tgt j.val = v then
          eb j.val * leftCoeff j.val (x (src j.val)).1 else 0 := by
    rw [Finset.mul_sum]
    simp_rw [multAe_eq_sum_leftCoeff, Finset.mul_sum, ← mul_assoc, eb_idemp_mul]
    rw [Finset.sum_comm, sum_bidx_eq_idemp_add_jidx]
    congr 1
    · rw [Finset.sum_eq_single v]
      · rw [Finset.sum_eq_single v]
        · simp [tgt, idemp_mul_leftCoeff_of_leftIdeal]
        · intro u _ hu
          rw [leftCoeff_of_leftIdeal_ne (x u) (by simpa [src] using Ne.symm hu), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro w _ hw
        refine Finset.sum_eq_zero fun u _ => ?_
        simp [tgt, hw]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hj
      · rw [Finset.sum_eq_single (src j.val)]
        · intro u _ hu
          rw [leftCoeff_of_leftIdeal_ne (x u) (Ne.symm hu), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp
  rw [hs1, hs2, hs3, MulOpposite.op_add, TensorProduct.tmul_add]
  conv_rhs => rw [leftIdeal_eq_sum_src (x v)]
  abel

lemma d2_h1_add_h0_d1 (x : P1) : d2 (h1 x) + h0 (d1 x) = x := by
  ext k
  simp only [Pi.add_apply, Submodule.coe_add, d2, h1, h0, d1, LinearMap.coe_mk, AddHom.coe_mk,
    Submodule.coe_sub, AddSubmonoidClass.coe_finsetSum, apply_dite Subtype.val,
    ZeroMemClass.coe_zero, rmulMap]
  have hs1 :
      (∑ p : Path2, if h : p.j2 = k then
        (eb (.idemp (tgt p.j1.val)) ⊗ₜ[F2] MulOpposite.op (leftCoeff p.j1.val (x p.j2).1)) *
        (eb p.j1.val ⊗ₜ[F2] MulOpposite.op (eb (.idemp (src k.val)))) else 0) =
      ∑ j1 : JIdx, if src j1.val = tgt k.val then
        eb j1.val ⊗ₜ[F2] MulOpposite.op (leftCoeff j1.val (x k).1) else 0 := by
    simp only [dite_eq_ite]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun (p : Path2) _ => p.j1)
      (fun p hp => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [← hp]; exact p.h)
      (fun p1 hp1 p2 hp2 heq => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        cases p1; cases p2; simp_all)
      (fun j1 hj1 => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1
        exact ⟨⟨j1, k, hj1⟩, by simp, rfl⟩)
      (fun p hp => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [hp, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
          eb_idemp_mul, if_pos rfl, idemp_mul_leftCoeff_of_leftIdeal])
  have hs2 :
      (∑ p : Path2,
        (eb (.idemp (tgt p.j1.val)) ⊗ₜ[F2] MulOpposite.op (leftCoeff p.j1.val (x p.j2).1)) *
        (((eb p.j1.val * eb p.j2.val).coeff k.val) • idempAe (tgt k.val) (src k.val))) =
      eb (.idemp (tgt k.val)) ⊗ₜ[F2] MulOpposite.op
        (∑ p : Path2, if src p.j2.val = src k.val then
          ((eb p.j1.val * eb p.j2.val).coeff k.val) • leftCoeff p.j1.val (x p.j2).1 else 0) := by
    rw [op_sum, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hc : tgt k.val = tgt p.j1.val ∧ src k.val = src p.j2.val
    · rcases hc with ⟨ht, hs⟩
      rw [if_pos hs.symm, mul_smul_comm]
      have hid : idempAe (tgt k.val) (src k.val) =
          eb (.idemp (tgt k.val)) ⊗ₜ[F2] MulOpposite.op (eb (.idemp (src k.val))) := rfl
      rw [hid, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, ht, eb_idemp_mul_self, hs,
        idemp_mul_leftCoeff_of_leftIdeal, MulOpposite.op_smul, TensorProduct.tmul_smul]
    · have h0 : (eb p.j1.val * eb p.j2.val).coeff k.val = 0 := by
        apply jidx_mul_coeff_eq_zero_of_ne
        tauto
      rw [h0, zero_smul, mul_zero]
      split_ifs <;> simp
  have hs3 :
      (∑ p : Path2, if h : p.j1 = k then
        (eb (.idemp (tgt p.j1.val)) ⊗ₜ[F2] MulOpposite.op (leftCoeff p.j1.val (x p.j2).1)) *
        (eb (.idemp (tgt k.val)) ⊗ₜ[F2] MulOpposite.op (eb p.j2.val)) else 0) =
      eb (.idemp (tgt k.val)) ⊗ₜ[F2] MulOpposite.op
        (∑ j : JIdx, if tgt j.val = src k.val then
          eb j.val * leftCoeff k.val (x j).1 else 0) := by
    have hpull : ∀ j : JIdx,
        eb (.idemp (tgt k.val)) ⊗ₜ[F2] MulOpposite.op
          (if tgt j.val = src k.val then eb j.val * leftCoeff k.val (x j).1 else 0) =
        if tgt j.val = src k.val then
          eb (.idemp (tgt k.val)) ⊗ₜ[F2] MulOpposite.op (eb j.val * leftCoeff k.val (x j).1)
        else 0 := fun j => by split_ifs <;> simp
    rw [op_sum, TensorProduct.tmul_sum]
    simp_rw [hpull]
    simp only [dite_eq_ite]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun (p : Path2) _ => p.j2)
      (fun p hp => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [← hp]; exact p.h.symm)
      (fun p1 hp1 p2 hp2 heq => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        cases p1; cases p2; simp_all)
      (fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨k, j, hj.symm⟩, by simp, rfl⟩)
      (fun p hp => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [hp, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, eb_idemp_mul_self])
  have hs4 :
      leftCoeff k.val
        ((∑ j : JIdx, if h : src j.val = src k.val then
            (x j).1 * (eb j.val ⊗ₜ[F2] MulOpposite.op (eb (.idemp (src k.val)))) else 0) -
         (∑ j : JIdx, if h : tgt j.val = src k.val then
            (x j).1 * (eb (.idemp (src k.val)) ⊗ₜ[F2] MulOpposite.op (eb j.val)) else 0)) =
      (leftCoeff (.idemp (tgt k.val)) (x k).1 +
        ∑ p : Path2, if src p.j2.val = src k.val then
          ((eb p.j1.val * eb p.j2.val).coeff k.val) • leftCoeff p.j1.val (x p.j2).1 else 0) -
      (∑ j : JIdx, if tgt j.val = src k.val then
        eb j.val * leftCoeff k.val (x j).1 else 0) := by
    rw [map_sub, map_sum, map_sum]
    congr 1
    · have hterm : ∀ j : JIdx,
          leftCoeff k.val (if src j.val = src k.val then
            (x j).1 * (eb j.val ⊗ₜ[F2] MulOpposite.op (eb (.idemp (src k.val)))) else 0) =
          (if j = k then leftCoeff (.idemp (tgt k.val)) (x k).1 else 0) +
          ∑ p : Path2, if p.j2 = j ∧ src j.val = src k.val then
            ((eb p.j1.val * eb p.j2.val).coeff k.val) • leftCoeff p.j1.val (x p.j2).1 else 0 := by
        intro j
        by_cases hj : src j.val = src k.val
        · rw [if_pos hj]
          have hlc' : leftCoeff k.val
              ((x j).1 * (eb j.val ⊗ₜ[F2] MulOpposite.op (eb (.idemp (src k.val))))) =
              (if j = k then leftCoeff (.idemp (tgt k.val)) (x j).1 else 0) +
              ∑ p : Path2, if p.j2 = j then
                ((eb p.j1.val * eb p.j2.val).coeff k.val) • leftCoeff p.j1.val (x j).1 else 0 := by
            rw [← hj]; exact leftCoeff_mul_tmul_left k j (x j)
          rw [hlc']
          congr 1
          · split_ifs with hjk
            · subst hjk; rfl
            · rfl
          · refine Finset.sum_congr rfl fun p _ => ?_
            by_cases hp : p.j2 = j
            · subst hp; simp [hj]
            · simp [hp]
        · rw [if_neg hj, map_zero]
          have hjk : j ≠ k := fun h => hj (congrArg (fun z : JIdx => src z.val) h)
          simp [hjk, hj]
      simp only [dite_eq_ite]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ k)]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single p.j2]
        · simp only [true_and]
        · intro j _ hne; rw [if_neg (fun h => hne h.1.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · exact leftCoeff_mul_tmul_right k (src k.val) j (x j).1 rfl
      · exact map_zero _
  rw [hs1, hs2, hs3, hs4, MulOpposite.op_sub, TensorProduct.tmul_sub,
    MulOpposite.op_add, TensorProduct.tmul_add]
  conv_rhs => rw [leftIdeal_eq_sum_src (x k)]
  abel

def gen1 (p : Path2) : P1 := fun j =>
  if h : j = p.j2 then
    ⟨eb p.j1.val ⊗ₜ[F2] MulOpposite.op (eb (.idemp (src j.val))),
     leftIdealAe_mem (by rw [h, ← p.h]; exact tmul_left_jidx_mul_idemp p.j1 (src p.j2.val))⟩
  else 0

lemma h1_gen1 (p q : Path2) :
    (h1 (gen1 p) q).1 = if q = p then idempAe (tgt p.j1.val) (src p.j2.val) else 0 := by
  simp only [h1, gen1, LinearMap.coe_mk, AddHom.coe_mk, apply_dite Subtype.val,
    ZeroMemClass.coe_zero]
  by_cases h2 : q.j2 = p.j2
  · rw [dif_pos h2, leftCoeff_tmul, eb_coeff]
    by_cases h1' : q.j1 = p.j1
    · have hqp : q = p := by cases q; cases p; simp_all
      subst hqp; simp [idempAe]
    · have hne : q.j1.val ≠ p.j1.val := fun heq => h1' (JIdx.ext heq)
      have hqp : q ≠ p := fun heq => h1' (congrArg Path2.j1 heq)
      simp [hne, hqp]
  · have hqp : q ≠ p := fun heq => h2 (congrArg Path2.j2 heq)
    rw [dif_neg h2, map_zero, MulOpposite.op_zero, TensorProduct.tmul_zero, if_neg hqp]

lemma p2_eq_sum_h1_gen1 (x : P2) : x = ∑ p : Path2, (x p).1 • h1 (gen1 p) := by
  ext q
  simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Pi.smul_apply, SetLike.val_smul,
    h1_gen1]
  rw [Finset.sum_eq_single q]
  · simp [leftIdealAe_mul_idemp]
  · intro p _ hp; rw [if_neg hp.symm, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma d1_d2 (x : P2) : d1 (d2 x) = 0 := by
  have hgen : ∀ y : P1, d1 (d2 (h1 y)) = 0 := by
    intro y
    have h1y := congrArg d1 (d2_h1_add_h0_d1 y)
    rw [map_add] at h1y
    have h0d := d1_h0_add_hneg1_eps0 (d1 y)
    rw [eps0_d1, map_zero, add_zero] at h0d
    rw [h0d] at h1y
    exact add_right_cancel (h1y.trans (zero_add (d1 y)).symm)
  rw [p2_eq_sum_h1_gen1 x, map_sum, map_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [map_smul, map_smul, hgen, smul_zero]

lemma d3_h2_add_h1_d2 (x : P2) : d3 (h2 x) + h1 (d2 x) = x := by
  ext q
  simp only [Pi.add_apply, Submodule.coe_add, d3, h2, h1, d2, LinearMap.coe_mk, AddHom.coe_mk,
    Submodule.coe_sub, AddSubmonoidClass.coe_finsetSum, apply_dite Subtype.val,
    apply_ite Subtype.val, ZeroMemClass.coe_zero, rmulMap]
  have hs1 :
      (∑ p : Path3, if h : p.j2 = q.j1 ∧ p.j3 = q.j2 then
        (eb (.idemp (tgt p.j1.val)) ⊗ₜ[F2]
          MulOpposite.op (leftCoeff p.j1.val (x ⟨p.j2, p.j3, p.h23⟩).1)) *
        (eb p.j1.val ⊗ₜ[F2] MulOpposite.op (eb (.idemp (src q.j2.val)))) else 0) =
      ∑ j1 : JIdx, if src j1.val = tgt q.j1.val then
        eb j1.val ⊗ₜ[F2] MulOpposite.op (leftCoeff j1.val (x q).1) else 0 := by
    simp only [dite_eq_ite]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun (p : Path3) _ => p.j1)
      (fun p hp => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [← hp.1]; exact p.h12)
      (fun p1 hp1 p2 hp2 heq => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        cases p1; cases p2; simp_all)
      (fun j1 hj1 => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1
        exact ⟨⟨j1, q.j1, q.j2, hj1, q.h⟩, by simp, rfl⟩)
      (fun p hp => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp with ⟨h1', h2'⟩
        cases p; cases q; dsimp only at h1' h2' ⊢; subst h1'; subst h2'
        rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
          eb_idemp_mul, if_pos rfl, idemp_mul_leftCoeff_of_leftIdeal])
  have hs2 :
      (∑ p : Path3, if p.j3 = q.j2 then
        (eb (.idemp (tgt p.j1.val)) ⊗ₜ[F2]
          MulOpposite.op (leftCoeff p.j1.val (x ⟨p.j2, p.j3, p.h23⟩).1)) *
        (((eb p.j1.val * eb p.j2.val).coeff q.j1.val) • idempAe (tgt q.j1.val) (src q.j2.val))
        else 0) =
      eb (.idemp (tgt q.j1.val)) ⊗ₜ[F2] MulOpposite.op
        (∑ p : Path3, if p.j3 = q.j2 then
          ((eb p.j1.val * eb p.j2.val).coeff q.j1.val) •
            leftCoeff p.j1.val (x ⟨p.j2, p.j3, p.h23⟩).1 else 0) := by
    rw [op_sum, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with hp3
    · by_cases hc : tgt q.j1.val = tgt p.j1.val ∧ src q.j1.val = src p.j2.val
      · rcases hc with ⟨ht, _⟩
        rw [mul_smul_comm]
        have hid : idempAe (tgt q.j1.val) (src q.j2.val) =
            eb (.idemp (tgt q.j1.val)) ⊗ₜ[F2] MulOpposite.op (eb (.idemp (src q.j2.val))) := rfl
        rw [hid, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
          ht, eb_idemp_mul_self, ← hp3, idemp_mul_leftCoeff_of_leftIdeal,
          MulOpposite.op_smul, TensorProduct.tmul_smul]
      · have h0 : (eb p.j1.val * eb p.j2.val).coeff q.j1.val = 0 := by
          apply jidx_mul_coeff_eq_zero_of_ne; tauto
        rw [h0, zero_smul, mul_zero, zero_smul, MulOpposite.op_zero, TensorProduct.tmul_zero]
    · rw [MulOpposite.op_zero, TensorProduct.tmul_zero]
  have hs3 :
      (∑ p : Path3, if p.j1 = q.j1 then
        (eb (.idemp (tgt p.j1.val)) ⊗ₜ[F2]
          MulOpposite.op (leftCoeff p.j1.val (x ⟨p.j2, p.j3, p.h23⟩).1)) *
        (((eb p.j2.val * eb p.j3.val).coeff q.j2.val) • idempAe (tgt q.j1.val) (src q.j2.val))
        else 0) =
      eb (.idemp (tgt q.j1.val)) ⊗ₜ[F2] MulOpposite.op
        (∑ p : Path2,
          ((eb p.j1.val * eb p.j2.val).coeff q.j2.val) • leftCoeff q.j1.val (x p).1) := by
    rw [op_sum, TensorProduct.tmul_sum]
    have hfilt :
        (∑ p : Path2,
          eb (.idemp (tgt q.j1.val)) ⊗ₜ[F2] MulOpposite.op
            (((eb p.j1.val * eb p.j2.val).coeff q.j2.val) • leftCoeff q.j1.val (x p).1)) =
        ∑ p : Path2, if tgt p.j1.val = src q.j1.val then
          eb (.idemp (tgt q.j1.val)) ⊗ₜ[F2] MulOpposite.op
            (((eb p.j1.val * eb p.j2.val).coeff q.j2.val) • leftCoeff q.j1.val (x p).1) else 0 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs with hp
      · rfl
      · rw [leftCoeff_of_leftIdeal_ne (x p) (Ne.symm hp), smul_zero, MulOpposite.op_zero,
          TensorProduct.tmul_zero]
    rw [hfilt, ← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun (p : Path3) _ => (⟨p.j2, p.j3, p.h23⟩ : Path2))
      (fun p hp => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [← hp]; exact p.h12.symm)
      (fun p1 hp1 p2 hp2 heq => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        have h2 : p1.j2 = p2.j2 := congrArg Path2.j1 heq
        have h3 : p1.j3 = p2.j3 := congrArg Path2.j2 heq
        cases p1; cases p2; simp_all)
      (fun p hp => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨⟨q.j1, p.j1, p.j2, hp.symm, p.h⟩, by simp, rfl⟩)
      (fun p hp => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        by_cases hc : tgt q.j2.val = tgt p.j2.val ∧ src q.j2.val = src p.j3.val
        · rcases hc with ⟨_, hs⟩
          rw [hp, mul_smul_comm]
          have hid : idempAe (tgt q.j1.val) (src q.j2.val) =
              eb (.idemp (tgt q.j1.val)) ⊗ₜ[F2] MulOpposite.op (eb (.idemp (src q.j2.val))) := rfl
          rw [hid, Algebra.TensorProduct.tmul_mul_tmul,
            ← MulOpposite.op_mul, eb_idemp_mul_self, hs, idemp_mul_leftCoeff_of_leftIdeal,
            MulOpposite.op_smul, TensorProduct.tmul_smul]
        · have h0 : (eb p.j2.val * eb p.j3.val).coeff q.j2.val = 0 := by
            apply jidx_mul_coeff_eq_zero_of_ne; tauto
          rw [h0, zero_smul, mul_zero, zero_smul, MulOpposite.op_zero, TensorProduct.tmul_zero])
  have hs4 :
      (∑ p : Path3, if h : p.j1 = q.j1 ∧ p.j2 = q.j2 then
        (eb (.idemp (tgt p.j1.val)) ⊗ₜ[F2]
          MulOpposite.op (leftCoeff p.j1.val (x ⟨p.j2, p.j3, p.h23⟩).1)) *
        (eb (.idemp (tgt q.j1.val)) ⊗ₜ[F2] MulOpposite.op (eb p.j3.val)) else 0) =
      eb (.idemp (tgt q.j1.val)) ⊗ₜ[F2] MulOpposite.op
        (∑ p : Path2, if p.j1 = q.j2 then
          eb p.j2.val * leftCoeff q.j1.val (x p).1 else 0) := by
    have hpull : ∀ p : Path2,
        eb (.idemp (tgt q.j1.val)) ⊗ₜ[F2] MulOpposite.op
          (if p.j1 = q.j2 then eb p.j2.val * leftCoeff q.j1.val (x p).1 else 0) =
        if p.j1 = q.j2 then
          eb (.idemp (tgt q.j1.val)) ⊗ₜ[F2]
            MulOpposite.op (eb p.j2.val * leftCoeff q.j1.val (x p).1)
        else 0 := fun p => by split_ifs <;> simp
    rw [op_sum, TensorProduct.tmul_sum]
    simp_rw [hpull]
    simp only [dite_eq_ite]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun (p : Path3) _ => (⟨p.j2, p.j3, p.h23⟩ : Path2))
      (fun p hp => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp.2)
      (fun p1 hp1 p2 hp2 heq => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        have h3 : p1.j3 = p2.j3 := congrArg Path2.j2 heq
        cases p1; cases p2; simp_all)
      (fun p hp => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨⟨q.j1, p.j1, p.j2, by rw [hp]; exact q.h, p.h⟩, by simp [hp], rfl⟩)
      (fun p hp => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [hp.1, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, eb_idemp_mul_self])
  have hs5 :
      leftCoeff q.j1.val
        ((∑ p : Path2, if h : p.j2 = q.j2 then
            (x p).1 * (eb p.j1.val ⊗ₜ[F2] MulOpposite.op (eb (.idemp (src q.j2.val)))) else 0) -
         (∑ p : Path2,
            (x p).1 * (((eb p.j1.val * eb p.j2.val).coeff q.j2.val) •
              idempAe (tgt q.j2.val) (src q.j2.val))) +
         (∑ p : Path2, if h : p.j1 = q.j2 then
            (x p).1 * (eb (.idemp (tgt q.j2.val)) ⊗ₜ[F2] MulOpposite.op (eb p.j2.val)) else 0)) =
      (leftCoeff (.idemp (tgt q.j1.val)) (x q).1 +
        ∑ p : Path3, if p.j3 = q.j2 then
          ((eb p.j1.val * eb p.j2.val).coeff q.j1.val) •
            leftCoeff p.j1.val (x ⟨p.j2, p.j3, p.h23⟩).1 else 0) -
      (∑ p : Path2,
        ((eb p.j1.val * eb p.j2.val).coeff q.j2.val) • leftCoeff q.j1.val (x p).1) +
      (∑ p : Path2, if p.j1 = q.j2 then
        eb p.j2.val * leftCoeff q.j1.val (x p).1 else 0) := by
    rw [map_add, map_sub, map_sum, map_sum, map_sum]
    congr 1
    · congr 1
      · have hterm : ∀ p : Path2,
            leftCoeff q.j1.val (if p.j2 = q.j2 then
              (x p).1 * (eb p.j1.val ⊗ₜ[F2] MulOpposite.op (eb (.idemp (src q.j2.val)))) else 0) =
            (if p = q then leftCoeff (.idemp (tgt q.j1.val)) (x q).1 else 0) +
            ∑ r : Path3, if r.j2 = p.j1 ∧ r.j3 = p.j2 ∧ p.j2 = q.j2 then
              ((eb r.j1.val * eb r.j2.val).coeff q.j1.val) •
                leftCoeff r.j1.val (x ⟨r.j2, r.j3, r.h23⟩).1 else 0 := by
          intro p
          by_cases hp2 : p.j2 = q.j2
          · cases p with
            | mk pj1 pj2 ph =>
              cases q with
              | mk qj1 qj2 qh =>
                dsimp only at hp2 ⊢
                subst hp2
                rw [if_pos rfl, leftCoeff_mul_tmul_left qj1 pj1 (x ⟨pj1, pj2, ph⟩)]
                congr 1
                · by_cases hp1 : pj1 = qj1
                  · subst hp1; simp
                  · have hpq : (⟨pj1, pj2, ph⟩ : Path2) ≠ ⟨qj1, pj2, qh⟩ :=
                      fun h => hp1 (congrArg Path2.j1 h)
                    rw [if_neg hp1, if_neg hpq]
                · rw [← Finset.sum_filter, ← Finset.sum_filter]
                  refine Finset.sum_bij (fun (s : Path2) hs =>
                      (⟨s.j1, pj1, pj2, by
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
                        rw [← hs]; exact s.h, ph⟩ : Path3))
                    (fun _ _ => by simp)
                    (fun s1 hs1 s2 hs2 heq => by
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2
                      have hj1 : s1.j1 = s2.j1 := congrArg Path3.j1 heq
                      cases s1; cases s2; simp_all)
                    (fun r hr => by
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
                      refine ⟨⟨r.j1, r.j2, r.h12⟩, by simp [hr.1], ?_⟩
                      cases r; dsimp only at hr ⊢; rcases hr with ⟨rfl, rfl, _⟩; rfl)
                    (fun s hs => by
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
                      cases s; dsimp only at hs ⊢; subst hs; rfl)
          · have hpq : p ≠ q := fun h => hp2 (congrArg Path2.j2 h)
            rw [if_neg hp2, map_zero, if_neg hpq, zero_add]
            symm
            exact Finset.sum_eq_zero fun r _ => if_neg (fun h => hp2 h.2.2)
        simp only [dite_eq_ite]
        simp_rw [hterm, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ q)]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_eq_single (⟨r.j2, r.j3, r.h23⟩ : Path2)]
          · simp only [true_and]
          · intro p _ hne
            rw [if_neg (fun h => hne (by cases p; simp_all))]
          · intro h; exact absurd (Finset.mem_univ _) h
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [leftCoeff_mul_smul_idempAe, if_pos q.h]
        by_cases hs : src p.j2.val = src q.j2.val
        · rw [← hs, idemp_mul_leftCoeff_of_leftIdeal]
        · have h0 : (eb p.j1.val * eb p.j2.val).coeff q.j2.val = 0 :=
            jidx_mul_coeff_eq_zero_of_ne p.j1 p.j2 q.j2 (Or.inr (Ne.symm hs))
          rw [h0, zero_smul, zero_smul]
    · refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs
      · exact leftCoeff_mul_tmul_right q.j1 (tgt q.j2.val) p.j2 (x p).1 q.h
      · exact map_zero _
  rw [hs1, hs2, hs3, hs4, hs5, MulOpposite.op_add, TensorProduct.tmul_add,
    MulOpposite.op_sub, TensorProduct.tmul_sub, MulOpposite.op_add, TensorProduct.tmul_add]
  conv_rhs => rw [leftIdeal_eq_sum_src (x q)]
  abel

def gen2 (p : Path3) : P2 := fun q =>
  if h : q = ⟨p.j2, p.j3, p.h23⟩ then
    ⟨eb p.j1.val ⊗ₜ[F2] MulOpposite.op (eb (.idemp (src q.j2.val))),
     leftIdealAe_mem (by rw [h, ← p.h12]; exact tmul_left_jidx_mul_idemp p.j1 (src p.j3.val))⟩
  else 0

lemma h2_gen2 (p r : Path3) :
    (h2 (gen2 p) r).1 = if r = p then idempAe (tgt p.j1.val) (src p.j3.val) else 0 := by
  simp only [h2, gen2, LinearMap.coe_mk, AddHom.coe_mk, apply_dite Subtype.val,
    ZeroMemClass.coe_zero]
  by_cases h23 : (⟨r.j2, r.j3, r.h23⟩ : Path2) = ⟨p.j2, p.j3, p.h23⟩
  · rw [dif_pos h23, leftCoeff_tmul, eb_coeff]
    have hj2 : r.j2 = p.j2 := congrArg Path2.j1 h23
    have hj3 : r.j3 = p.j3 := congrArg Path2.j2 h23
    by_cases h1' : r.j1 = p.j1
    · have hrp : r = p := by cases r; cases p; simp_all
      subst hrp; simp [idempAe]
    · have hne : r.j1.val ≠ p.j1.val := fun heq => h1' (JIdx.ext heq)
      have hrp : r ≠ p := fun heq => h1' (congrArg Path3.j1 heq)
      simp [hne, hrp]
  · have hrp : r ≠ p := fun heq => h23 (by subst heq; rfl)
    rw [dif_neg h23, map_zero, MulOpposite.op_zero, TensorProduct.tmul_zero, if_neg hrp]

lemma p3_eq_sum_h2_gen2 (x : P3) : x = ∑ p : Path3, (x p).1 • h2 (gen2 p) := by
  ext r
  simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Pi.smul_apply, SetLike.val_smul,
    h2_gen2]
  rw [Finset.sum_eq_single r]
  · simp [leftIdealAe_mul_idemp]
  · intro p _ hp; rw [if_neg hp.symm, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma d2_d3 (x : P3) : d2 (d3 x) = 0 := by
  have hgen : ∀ y : P2, d2 (d3 (h2 y)) = 0 := by
    intro y
    have h2y := congrArg d2 (d3_h2_add_h1_d2 y)
    rw [map_add] at h2y
    have h1d := d2_h1_add_h0_d1 (d2 y)
    rw [d1_d2, map_zero, add_zero] at h1d
    rw [h1d] at h2y
    exact add_right_cancel (h2y.trans (zero_add (d2 y)).symm)
  rw [p3_eq_sum_h2_gen2 x, map_sum, map_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [map_smul, map_smul, hgen, smul_zero]

lemma h2_d3 (x : P3) : h2 (d3 x) = x := by
  ext p
  simp only [h2, d3, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, Submodule.coe_sub,
    AddSubmonoidClass.coe_finsetSum, apply_dite Subtype.val, apply_ite Subtype.val,
    ZeroMemClass.coe_zero, rmulMap]
  rw [map_sub, map_add, map_sub, map_sum, map_sum, map_sum, map_sum]
  have hu1 :
      (∑ r : Path3, leftCoeff p.j1.val (if r.j2 = p.j2 ∧ r.j3 = p.j3 then
        (x r).1 * (eb r.j1.val ⊗ₜ[F2] MulOpposite.op (eb (.idemp (src p.j3.val)))) else 0)) =
      leftCoeff (.idemp (tgt p.j1.val)) (x p).1 := by
    rw [Finset.sum_eq_single p]
    · rw [if_pos ⟨rfl, rfl⟩]
      conv_lhs => rw [leftIdeal_of_layer_three (path3_layer_tgt p) (x p)]
      rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, eb_idemp_mul, if_pos rfl,
        idemp_mul_leftCoeff_of_leftIdeal, leftCoeff_tmul, eb_coeff, if_pos rfl, one_smul]
    · intro r _ hr
      split_ifs with h23
      · rw [leftIdeal_of_layer_three (path3_layer_tgt r) (x r),
          Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, eb_idemp_mul, if_pos rfl,
          leftCoeff_tmul, eb_coeff]
        have hne : p.j1.val ≠ r.j1.val := fun heq => hr (by
          have h1 : r.j1 = p.j1 := (JIdx.ext heq).symm
          cases r; cases p; simp_all)
        rw [if_neg hne, zero_smul]
      · exact map_zero _
    · intro h; exact absurd (Finset.mem_univ _) h
  have hu2 :
      (∑ r : Path3, leftCoeff p.j1.val (if r.j3 = p.j3 then
        (x r).1 * (((eb r.j1.val * eb r.j2.val).coeff p.j2.val) •
          idempAe (tgt p.j2.val) (src p.j3.val)) else 0)) = 0 := by
    refine Finset.sum_eq_zero fun r _ => ?_
    split_ifs
    · rw [leftCoeff_mul_smul_idempAe, if_pos p.h12,
        leftIdeal_of_layer_three (path3_layer_tgt r) (x r), leftCoeff_tmul, eb_coeff,
        if_neg (p.j1.ne_idemp _), zero_smul, mul_zero, smul_zero]
    · exact map_zero _
  have hu3 :
      (∑ r : Path3, leftCoeff p.j1.val (if r.j1 = p.j2 then
        (x r).1 * (((eb r.j2.val * eb r.j3.val).coeff p.j3.val) •
          idempAe (tgt p.j2.val) (src p.j3.val)) else 0)) = 0 := by
    refine Finset.sum_eq_zero fun r _ => ?_
    split_ifs
    · rw [leftCoeff_mul_smul_idempAe, if_pos p.h12,
        leftIdeal_of_layer_three (path3_layer_tgt r) (x r), leftCoeff_tmul, eb_coeff,
        if_neg (p.j1.ne_idemp _), zero_smul, mul_zero, smul_zero]
    · exact map_zero _
  have hu4 :
      (∑ r : Path3, leftCoeff p.j1.val (if r.j1 = p.j2 ∧ r.j2 = p.j3 then
        (x r).1 * (eb (.idemp (tgt p.j2.val)) ⊗ₜ[F2] MulOpposite.op (eb r.j3.val))
        else 0)) = 0 := by
    refine Finset.sum_eq_zero fun r _ => ?_
    split_ifs
    · rw [leftCoeff_mul_tmul_right p.j1 (tgt p.j2.val) r.j3 (x r).1 p.h12,
        leftIdeal_of_layer_three (path3_layer_tgt r) (x r), leftCoeff_tmul, eb_coeff,
        if_neg (p.j1.ne_idemp _), zero_smul, mul_zero]
    · exact map_zero _
  simp only [dite_eq_ite]
  rw [hu1, hu2, hu3, hu4, sub_zero, add_zero, sub_zero]
  exact (leftIdeal_of_layer_three (path3_layer_tgt p) (x p)).symm

-- Assemble DGBimodule F2 fanoDG on Ptotal
def ptotalGrading : ℤ → Submodule F2 Ptotal
  | 0 =>
    { carrier := { x | x.p1 = 0 ∧ x.p2 = 0 ∧ x.p3 = 0 }
      add_mem' := fun {a b} hx hy =>
        ⟨by show a.p1 + b.p1 = 0; rw [hx.1, hy.1, add_zero],
         by show a.p2 + b.p2 = 0; rw [hx.2.1, hy.2.1, add_zero],
         by show a.p3 + b.p3 = 0; rw [hx.2.2, hy.2.2, add_zero]⟩
      zero_mem' := ⟨rfl, rfl, rfl⟩
      smul_mem' := fun r {x} hx =>
        ⟨by show (r • (1 : Ae)) • x.p1 = 0; rw [hx.1, smul_zero],
         by show (r • (1 : Ae)) • x.p2 = 0; rw [hx.2.1, smul_zero],
         by show (r • (1 : Ae)) • x.p3 = 0; rw [hx.2.2, smul_zero]⟩ }
  | -1 =>
    { carrier := { x | x.p0 = 0 ∧ x.p2 = 0 ∧ x.p3 = 0 }
      add_mem' := fun {a b} hx hy =>
        ⟨by show a.p0 + b.p0 = 0; rw [hx.1, hy.1, add_zero],
         by show a.p2 + b.p2 = 0; rw [hx.2.1, hy.2.1, add_zero],
         by show a.p3 + b.p3 = 0; rw [hx.2.2, hy.2.2, add_zero]⟩
      zero_mem' := ⟨rfl, rfl, rfl⟩
      smul_mem' := fun r {x} hx =>
        ⟨by show (r • (1 : Ae)) • x.p0 = 0; rw [hx.1, smul_zero],
         by show (r • (1 : Ae)) • x.p2 = 0; rw [hx.2.1, smul_zero],
         by show (r • (1 : Ae)) • x.p3 = 0; rw [hx.2.2, smul_zero]⟩ }
  | -2 =>
    { carrier := { x | x.p0 = 0 ∧ x.p1 = 0 ∧ x.p3 = 0 }
      add_mem' := fun {a b} hx hy =>
        ⟨by show a.p0 + b.p0 = 0; rw [hx.1, hy.1, add_zero],
         by show a.p1 + b.p1 = 0; rw [hx.2.1, hy.2.1, add_zero],
         by show a.p3 + b.p3 = 0; rw [hx.2.2, hy.2.2, add_zero]⟩
      zero_mem' := ⟨rfl, rfl, rfl⟩
      smul_mem' := fun r {x} hx =>
        ⟨by show (r • (1 : Ae)) • x.p0 = 0; rw [hx.1, smul_zero],
         by show (r • (1 : Ae)) • x.p1 = 0; rw [hx.2.1, smul_zero],
         by show (r • (1 : Ae)) • x.p3 = 0; rw [hx.2.2, smul_zero]⟩ }
  | -3 =>
    { carrier := { x | x.p0 = 0 ∧ x.p1 = 0 ∧ x.p2 = 0 }
      add_mem' := fun {a b} hx hy =>
        ⟨by show a.p0 + b.p0 = 0; rw [hx.1, hy.1, add_zero],
         by show a.p1 + b.p1 = 0; rw [hx.2.1, hy.2.1, add_zero],
         by show a.p2 + b.p2 = 0; rw [hx.2.2, hy.2.2, add_zero]⟩
      zero_mem' := ⟨rfl, rfl, rfl⟩
      smul_mem' := fun r {x} hx =>
        ⟨by show (r • (1 : Ae)) • x.p0 = 0; rw [hx.1, smul_zero],
         by show (r • (1 : Ae)) • x.p1 = 0; rw [hx.2.1, smul_zero],
         by show (r • (1 : Ae)) • x.p2 = 0; rw [hx.2.2, smul_zero]⟩ }
  | _ => ⊥

lemma ptotalGrading_eq_bot {n : ℤ} (h0 : n ≠ 0) (h1 : n ≠ -1) (h2 : n ≠ -2) (h3 : n ≠ -3) :
    ptotalGrading n = ⊥ := by
  match n with
  | (0 : ℕ) => exact absurd rfl h0
  | (k + 1 : ℕ) => rfl
  | Int.negSucc 0 => exact absurd rfl h1
  | Int.negSucc 1 => exact absurd rfl h2
  | Int.negSucc 2 => exact absurd rfl h3
  | Int.negSucc (k + 3) => rfl

lemma ptotalGrading_isInternal : DirectSum.IsInternal ptotalGrading := by
  constructor
  · intro x y hxy
    have hdecomp : ∀ z : DirectSum ℤ (fun i => ptotalGrading i),
        z = DirectSum.of (fun i => ptotalGrading i) 0 (z 0) +
            DirectSum.of (fun i => ptotalGrading i) (-1) (z (-1)) +
            DirectSum.of (fun i => ptotalGrading i) (-2) (z (-2)) +
            DirectSum.of (fun i => ptotalGrading i) (-3) (z (-3)) := by
      intro z
      apply DFinsupp.ext; intro i
      by_cases h0 : i = 0
      · subst h0; simp [DirectSum.of_eq_of_ne]
      · by_cases h1 : i = -1
        · subst h1; simp [DirectSum.of_eq_of_ne]
        · by_cases h2 : i = -2
          · subst h2; simp [DirectSum.of_eq_of_ne]
          · by_cases h3 : i = -3
            · subst h3; simp [DirectSum.of_eq_of_ne]
            · have hzmem : (z i).1 ∈ (⊥ : Submodule F2 Ptotal) := by
                rw [← ptotalGrading_eq_bot h0 h1 h2 h3]; exact (z i).2
              rw [Submodule.mem_bot] at hzmem
              have hz0 : z i = 0 := Subtype.ext hzmem
              rw [hz0, DirectSum.add_apply, DirectSum.add_apply, DirectSum.add_apply,
                DirectSum.of_eq_of_ne (β := fun j => ptotalGrading j) 0 i _ h0,
                DirectSum.of_eq_of_ne (β := fun j => ptotalGrading j) (-1) i _ h1,
                DirectSum.of_eq_of_ne (β := fun j => ptotalGrading j) (-2) i _ h2,
                DirectSum.of_eq_of_ne (β := fun j => ptotalGrading j) (-3) i _ h3,
                add_zero, add_zero, add_zero]
    rw [hdecomp x, hdecomp y] at hxy ⊢
    simp only [map_add, DirectSum.coeAddMonoidHom_of] at hxy
    have hx0 := (x 0).2; have hy0 := (y 0).2
    have hx1 := (x (-1)).2; have hy1 := (y (-1)).2
    have hx2 := (x (-2)).2; have hy2 := (y (-2)).2
    have hx3 := (x (-3)).2; have hy3 := (y (-3)).2
    change (x 0).1.p1 = 0 ∧ (x 0).1.p2 = 0 ∧ (x 0).1.p3 = 0 at hx0
    change (y 0).1.p1 = 0 ∧ (y 0).1.p2 = 0 ∧ (y 0).1.p3 = 0 at hy0
    change (x (-1)).1.p0 = 0 ∧ (x (-1)).1.p2 = 0 ∧ (x (-1)).1.p3 = 0 at hx1
    change (y (-1)).1.p0 = 0 ∧ (y (-1)).1.p2 = 0 ∧ (y (-1)).1.p3 = 0 at hy1
    change (x (-2)).1.p0 = 0 ∧ (x (-2)).1.p1 = 0 ∧ (x (-2)).1.p3 = 0 at hx2
    change (y (-2)).1.p0 = 0 ∧ (y (-2)).1.p1 = 0 ∧ (y (-2)).1.p3 = 0 at hy2
    change (x (-3)).1.p0 = 0 ∧ (x (-3)).1.p1 = 0 ∧ (x (-3)).1.p2 = 0 at hx3
    change (y (-3)).1.p0 = 0 ∧ (y (-3)).1.p1 = 0 ∧ (y (-3)).1.p2 = 0 at hy3
    have e0 : x 0 = y 0 := Subtype.ext (Ptotal.ext
      (by
        have h := congrArg Ptotal.p0 hxy
        change (((x 0).1.p0 + (x (-1)).1.p0) + (x (-2)).1.p0) + (x (-3)).1.p0 =
               (((y 0).1.p0 + (y (-1)).1.p0) + (y (-2)).1.p0) + (y (-3)).1.p0 at h
        rw [hx1.1, hx2.1, hx3.1, hy1.1, hy2.1, hy3.1, add_zero, add_zero, add_zero,
          add_zero, add_zero, add_zero] at h
        exact h)
      (by rw [hx0.1, hy0.1]) (by rw [hx0.2.1, hy0.2.1]) (by rw [hx0.2.2, hy0.2.2]))
    have e1 : x (-1) = y (-1) := Subtype.ext (Ptotal.ext
      (by rw [hx1.1, hy1.1])
      (by
        have h := congrArg Ptotal.p1 hxy
        change (((x 0).1.p1 + (x (-1)).1.p1) + (x (-2)).1.p1) + (x (-3)).1.p1 =
               (((y 0).1.p1 + (y (-1)).1.p1) + (y (-2)).1.p1) + (y (-3)).1.p1 at h
        rw [hx0.1, hx2.2.1, hx3.2.1, hy0.1, hy2.2.1, hy3.2.1, zero_add, add_zero, add_zero,
          zero_add, add_zero, add_zero] at h
        exact h)
      (by rw [hx1.2.1, hy1.2.1]) (by rw [hx1.2.2, hy1.2.2]))
    have e2 : x (-2) = y (-2) := Subtype.ext (Ptotal.ext
      (by rw [hx2.1, hy2.1]) (by rw [hx2.2.1, hy2.2.1])
      (by
        have h := congrArg Ptotal.p2 hxy
        change (((x 0).1.p2 + (x (-1)).1.p2) + (x (-2)).1.p2) + (x (-3)).1.p2 =
               (((y 0).1.p2 + (y (-1)).1.p2) + (y (-2)).1.p2) + (y (-3)).1.p2 at h
        rw [hx0.2.1, hx1.2.1, hx3.2.2, hy0.2.1, hy1.2.1, hy3.2.2, zero_add, zero_add, add_zero,
          zero_add, add_zero] at h
        exact h)
      (by rw [hx2.2.2, hy2.2.2]))
    have e3 : x (-3) = y (-3) := Subtype.ext (Ptotal.ext
      (by rw [hx3.1, hy3.1]) (by rw [hx3.2.1, hy3.2.1]) (by rw [hx3.2.2, hy3.2.2])
      (by
        have h := congrArg Ptotal.p3 hxy
        change (((x 0).1.p3 + (x (-1)).1.p3) + (x (-2)).1.p3) + (x (-3)).1.p3 =
               (((y 0).1.p3 + (y (-1)).1.p3) + (y (-2)).1.p3) + (y (-3)).1.p3 at h
        rw [hx0.2.2, hx1.2.2, hx2.2.2, hy0.2.2, hy1.2.2, hy2.2.2, zero_add, zero_add, zero_add,
          zero_add] at h
        exact h))
    rw [e0, e1, e2, e3]
  · intro x
    refine ⟨DirectSum.of (fun i => ptotalGrading i) 0 ⟨⟨x.p0, 0, 0, 0⟩, ⟨rfl, rfl, rfl⟩⟩ +
            DirectSum.of (fun i => ptotalGrading i) (-1) ⟨⟨0, x.p1, 0, 0⟩, ⟨rfl, rfl, rfl⟩⟩ +
            DirectSum.of (fun i => ptotalGrading i) (-2) ⟨⟨0, 0, x.p2, 0⟩, ⟨rfl, rfl, rfl⟩⟩ +
            DirectSum.of (fun i => ptotalGrading i) (-3) ⟨⟨0, 0, 0, x.p3⟩, ⟨rfl, rfl, rfl⟩⟩, ?_⟩
    simp only [map_add, DirectSum.coeAddMonoidHom_of]
    exact Ptotal.ext
      (by change (((x.p0 + 0) + 0) + 0) = x.p0; rw [add_zero, add_zero, add_zero])
      (by change (((0 + x.p1) + 0) + 0) = x.p1; rw [zero_add, add_zero, add_zero])
      (by change (((0 + 0) + x.p2) + 0) = x.p2; rw [zero_add, zero_add, add_zero])
      (by change (((0 + 0) + 0) + x.p3) = x.p3; rw [zero_add, zero_add, zero_add])

def ptotalDiffAe : Ptotal →ₗ[Ae] Ptotal where
  toFun x := ⟨d1 x.p1, d2 x.p2, d3 x.p3, 0⟩
  map_add' _ _ := Ptotal.ext (map_add d1 _ _) (map_add d2 _ _) (map_add d3 _ _) (add_zero 0).symm
  map_smul' r _ := Ptotal.ext (map_smul d1 r _) (map_smul d2 r _) (map_smul d3 r _)
    (smul_zero r).symm

def fanoRes : DGBimodule F2 fanoDG where
  carrier := Ptotal
  addCommGroup := inferInstance
  moduleK := inferInstance
  moduleAe := (inferInstance : Module Ae Ptotal)
  isScalarTower := (inferInstance : IsScalarTower F2 Ae Ptotal)
  grading := ptotalGrading
  isInternal := ptotalGrading_isInternal
  smul_mem := by
    intro p q r a b x ha hb hx
    let a' : FanoAlg := a
    let b' : FanoAlg := b
    let c : Ae := a' ⊗ₜ[F2] MulOpposite.op b'
    change c • x ∈ ptotalGrading (p + q + r)
    by_cases hp : p = 0
    · subst hp
      by_cases hr : r = 0
      · subst hr
        simp only [zero_add, add_zero]
        match q with
        | (0 : ℕ) =>
          change c • x.p1 = 0 ∧ c • x.p2 = 0 ∧ c • x.p3 = 0
          change x.p1 = 0 ∧ x.p2 = 0 ∧ x.p3 = 0 at hx
          exact ⟨by rw [hx.1, smul_zero], by rw [hx.2.1, smul_zero], by rw [hx.2.2, smul_zero]⟩
        | Int.negSucc 0 =>
          change c • x.p0 = 0 ∧ c • x.p2 = 0 ∧ c • x.p3 = 0
          change x.p0 = 0 ∧ x.p2 = 0 ∧ x.p3 = 0 at hx
          exact ⟨by rw [hx.1, smul_zero], by rw [hx.2.1, smul_zero], by rw [hx.2.2, smul_zero]⟩
        | Int.negSucc 1 =>
          change c • x.p0 = 0 ∧ c • x.p1 = 0 ∧ c • x.p3 = 0
          change x.p0 = 0 ∧ x.p1 = 0 ∧ x.p3 = 0 at hx
          exact ⟨by rw [hx.1, smul_zero], by rw [hx.2.1, smul_zero], by rw [hx.2.2, smul_zero]⟩
        | Int.negSucc 2 =>
          change c • x.p0 = 0 ∧ c • x.p1 = 0 ∧ c • x.p2 = 0
          change x.p0 = 0 ∧ x.p1 = 0 ∧ x.p2 = 0 at hx
          exact ⟨by rw [hx.1, smul_zero], by rw [hx.2.1, smul_zero], by rw [hx.2.2, smul_zero]⟩
        | (k + 1 : ℕ) =>
          change x ∈ (⊥ : Submodule F2 Ptotal) at hx
          rw [Submodule.mem_bot] at hx; subst hx
          rw [smul_zero]; exact Submodule.zero_mem _
        | Int.negSucc (k + 3) =>
          change x ∈ (⊥ : Submodule F2 Ptotal) at hx
          rw [Submodule.mem_bot] at hx; subst hx
          rw [smul_zero]; exact Submodule.zero_mem _
      · have hb0 : b' = 0 := by
          have h : b' ∈ fanoGrading r := hb
          simp only [fanoGrading, hr, ↓reduceIte, Submodule.mem_bot] at h
          exact h
        have hc0 : c = 0 := by
          dsimp only [c]; rw [hb0, MulOpposite.op_zero, TensorProduct.tmul_zero]
        rw [hc0, zero_smul Ae x]; exact Submodule.zero_mem _
    · have ha0 : a' = 0 := by
        have h : a' ∈ fanoGrading p := ha
        simp only [fanoGrading, hp, ↓reduceIte, Submodule.mem_bot] at h
        exact h
      have hc0 : c = 0 := by
        dsimp only [c]; rw [ha0, TensorProduct.zero_tmul]
      rw [hc0, zero_smul Ae x]; exact Submodule.zero_mem _
  d := ptotalDiffAe.restrictScalars F2
  d_mem := by
    intro n x hx
    match n with
    | (0 : ℕ) =>
      change x.p1 = 0 ∧ x.p2 = 0 ∧ x.p3 = 0 at hx
      change (⟨d1 x.p1, d2 x.p2, d3 x.p3, 0⟩ : Ptotal) ∈ (⊥ : Submodule F2 Ptotal)
      rw [Submodule.mem_bot]
      exact Ptotal.ext (by change d1 x.p1 = 0; rw [hx.1, map_zero])
        (by change d2 x.p2 = 0; rw [hx.2.1, map_zero])
        (by change d3 x.p3 = 0; rw [hx.2.2, map_zero]) rfl
    | Int.negSucc 0 =>
      change x.p0 = 0 ∧ x.p2 = 0 ∧ x.p3 = 0 at hx
      change d2 x.p2 = 0 ∧ d3 x.p3 = 0 ∧ (0 : P3) = 0
      exact ⟨by rw [hx.2.1, map_zero], by rw [hx.2.2, map_zero], rfl⟩
    | Int.negSucc 1 =>
      change x.p0 = 0 ∧ x.p1 = 0 ∧ x.p3 = 0 at hx
      change d1 x.p1 = 0 ∧ d3 x.p3 = 0 ∧ (0 : P3) = 0
      exact ⟨by rw [hx.2.1, map_zero], by rw [hx.2.2, map_zero], rfl⟩
    | Int.negSucc 2 =>
      change x.p0 = 0 ∧ x.p1 = 0 ∧ x.p2 = 0 at hx
      change d1 x.p1 = 0 ∧ d2 x.p2 = 0 ∧ (0 : P3) = 0
      exact ⟨by rw [hx.2.1, map_zero], by rw [hx.2.2, map_zero], rfl⟩
    | (k + 1 : ℕ) =>
      change x ∈ (⊥ : Submodule F2 Ptotal) at hx
      rw [Submodule.mem_bot] at hx; subst hx
      rw [map_zero]; exact Submodule.zero_mem _
    | Int.negSucc (k + 3) =>
      change x ∈ (⊥ : Submodule F2 Ptotal) at hx
      rw [Submodule.mem_bot] at hx; subst hx
      rw [map_zero]; exact Submodule.zero_mem _
  d_comp := fun x =>
    Ptotal.ext (d1_d2 x.p2) (d2_d3 x.p3) (map_zero d3) rfl
  d_smul := by
    intro p q r a b x ha _ _
    let a' : FanoAlg := a
    let b' : FanoAlg := b
    let c : Ae := a' ⊗ₜ[F2] MulOpposite.op b'
    by_cases hp : p = 0
    · subst hp
      have he0 : Even (0 : ℤ) := ⟨0, rfl⟩
      change ptotalDiffAe (c • x) =
        ((0 : FanoAlg) ⊗ₜ[F2] MulOpposite.op b') • x +
        (if Even (0 : ℤ) then c • ptotalDiffAe x else -(c • ptotalDiffAe x)) +
        (if Even (0 + q) then (a' ⊗ₜ[F2] MulOpposite.op (0 : FanoAlg)) • x
          else -((a' ⊗ₜ[F2] MulOpposite.op (0 : FanoAlg)) • x))
      rw [if_pos he0, TensorProduct.zero_tmul, zero_smul Ae x, zero_add,
        MulOpposite.op_zero, TensorProduct.tmul_zero, zero_smul Ae x, neg_zero, ite_self, add_zero]
      exact ptotalDiffAe.map_smul c x
    · have ha0 : a' = 0 := by
        have h : a' ∈ fanoGrading p := ha
        simp only [fanoGrading, hp, ↓reduceIte, Submodule.mem_bot] at h
        exact h
      have hc0 : c = 0 := by dsimp only [c]; rw [ha0, TensorProduct.zero_tmul]
      change ptotalDiffAe (c • x) =
        ((0 : FanoAlg) ⊗ₜ[F2] MulOpposite.op b') • x +
        (if Even p then c • ptotalDiffAe x else -(c • ptotalDiffAe x)) +
        (if Even (p + q) then (a' ⊗ₜ[F2] MulOpposite.op (0 : FanoAlg)) • x
          else -((a' ⊗ₜ[F2] MulOpposite.op (0 : FanoAlg)) • x))
      rw [hc0, TensorProduct.zero_tmul, zero_smul Ae x, map_zero, zero_smul Ae (ptotalDiffAe x),
        neg_zero, ite_self, zero_add, MulOpposite.op_zero, TensorProduct.tmul_zero,
        zero_smul Ae x, neg_zero, ite_self, add_zero]

def fanoEps : Ptotal →ₗ[F2] FanoAlg where
  toFun x := eps0 x.p0
  map_add' x y := map_add eps0 x.p0 y.p0
  map_smul' r x := by
    change eps0 ((r • (1 : Ae)) • x.p0) = r • eps0 x.p0
    have h1 : (r • (1 : Ae)) = (r • (1 : FanoAlg)) ⊗ₜ[F2] MulOpposite.op (1 : FanoAlg) := by
      change r • ((1 : FanoAlg) ⊗ₜ[F2] MulOpposite.op (1 : FanoAlg)) = _
      rw [TensorProduct.smul_tmul']
    rw [h1, eps0_smul_ae, mul_one, Algebra.smul_mul_assoc, one_mul]

lemma fanoDG_smooth : IsSmoothDGAlgebra F2 fanoDG := by
  refine ⟨fanoRes, ⟨3, fun n hn => ?_⟩, ptotal_finite, ptotal_projective, fanoEps, ?_⟩
  · apply ptotalGrading_eq_bot <;> omega
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro n (x : Ptotal) hx
      change fanoEps x ∈ fanoGrading n
      by_cases h0 : n = 0
      · subst h0; simp [fanoGrading]
      · simp only [fanoGrading, h0, ↓reduceIte, Submodule.mem_bot]
        have hx0 : x.p0 = 0 := by
          match n with
          | (0 : ℕ) => exact absurd rfl h0
          | Int.negSucc 0 => exact hx.1
          | Int.negSucc 1 => exact hx.1
          | Int.negSucc 2 => exact hx.1
          | (k + 1 : ℕ) =>
            have h' : x ∈ (⊥ : Submodule F2 Ptotal) := hx
            rw [Submodule.mem_bot] at h'; rw [h']; rfl
          | Int.negSucc (k + 3) =>
            have h' : x ∈ (⊥ : Submodule F2 Ptotal) := hx
            rw [Submodule.mem_bot] at h'; rw [h']; rfl
        change eps0 x.p0 = 0
        rw [hx0, map_zero]
    · intro (x : Ptotal)
      exact eps0_d1 x.p1
    · intro (a : FanoAlg) (b : FanoAlg) (x : Ptotal)
      exact eps0_smul_ae a b x.p0
    · intro n (y : FanoAlg) hy _
      have hy' : y ∈ fanoGrading n := hy
      by_cases h0 : n = 0
      · subst h0
        refine ⟨(⟨hneg1 y, 0, 0, 0⟩ : Ptotal), ⟨rfl, rfl, rfl⟩, ?_, (0 : FanoAlg),
          Submodule.zero_mem _, ?_⟩
        · exact Ptotal.ext (map_zero d1) (map_zero d2) (map_zero d3) rfl
        · change y - eps0 (hneg1 y) = 0; rw [eps0_hneg1, sub_self]
      · simp only [fanoGrading, h0, ↓reduceIte, Submodule.mem_bot] at hy'
        subst hy'
        refine ⟨(0 : Ptotal), Submodule.zero_mem _, map_zero _, (0 : FanoAlg),
          Submodule.zero_mem _, ?_⟩
        change (0 : FanoAlg) - eps0 0 = 0
        rw [map_zero, sub_zero]
    · intro n (x : Ptotal) hx hdx hε
      rcases hε with ⟨z, _, hz⟩
      have hz0 : eps0 x.p0 = 0 := hz
      have hdx' : (⟨d1 x.p1, d2 x.p2, d3 x.p3, 0⟩ : Ptotal) = 0 := hdx
      match n with
      | (0 : ℕ) =>
        have hx' : x.p1 = 0 ∧ x.p2 = 0 ∧ x.p3 = 0 := hx
        refine ⟨(⟨0, h0 x.p0, 0, 0⟩ : Ptotal), ⟨rfl, rfl, rfl⟩, ?_⟩
        have hh := d1_h0_add_hneg1_eps0 x.p0
        rw [hz0, map_zero, add_zero] at hh
        change x = ⟨d1 (h0 x.p0), d2 0, d3 0, 0⟩
        exact Ptotal.ext hh.symm
          (by change x.p1 = d2 0; rw [hx'.1, map_zero])
          (by change x.p2 = d3 0; rw [hx'.2.1, map_zero]) hx'.2.2
      | Int.negSucc 0 =>
        have hx' : x.p0 = 0 ∧ x.p2 = 0 ∧ x.p3 = 0 := hx
        have hd1 : d1 x.p1 = 0 := congrArg Ptotal.p0 hdx'
        refine ⟨(⟨0, 0, h1 x.p1, 0⟩ : Ptotal), ⟨rfl, rfl, rfl⟩, ?_⟩
        have hh := d2_h1_add_h0_d1 x.p1
        rw [hd1, map_zero, add_zero] at hh
        change x = ⟨d1 0, d2 (h1 x.p1), d3 0, 0⟩
        exact Ptotal.ext
          (by change x.p0 = d1 0; rw [hx'.1, map_zero]) hh.symm
          (by change x.p2 = d3 0; rw [hx'.2.1, map_zero]) hx'.2.2
      | Int.negSucc 1 =>
        have hx' : x.p0 = 0 ∧ x.p1 = 0 ∧ x.p3 = 0 := hx
        have hd2 : d2 x.p2 = 0 := congrArg Ptotal.p1 hdx'
        refine ⟨(⟨0, 0, 0, h2 x.p2⟩ : Ptotal), ⟨rfl, rfl, rfl⟩, ?_⟩
        have hh := d3_h2_add_h1_d2 x.p2
        rw [hd2, map_zero, add_zero] at hh
        change x = ⟨d1 0, d2 0, d3 (h2 x.p2), 0⟩
        exact Ptotal.ext
          (by change x.p0 = d1 0; rw [hx'.1, map_zero])
          (by change x.p1 = d2 0; rw [hx'.2.1, map_zero]) hh.symm hx'.2.2
      | Int.negSucc 2 =>
        have hx' : x.p0 = 0 ∧ x.p1 = 0 ∧ x.p2 = 0 := hx
        have hd3 : d3 x.p3 = 0 := congrArg Ptotal.p2 hdx'
        have hx3 : x.p3 = 0 := by rw [← h2_d3 x.p3, hd3, map_zero]
        refine ⟨(0 : Ptotal), Submodule.zero_mem _, ?_⟩
        exact (Ptotal.ext hx'.1 hx'.2.1 hx'.2.2 hx3).trans (map_zero fanoRes.d).symm
      | (k + 1 : ℕ) =>
        have hx' : x ∈ (⊥ : Submodule F2 Ptotal) := hx
        rw [Submodule.mem_bot] at hx'
        refine ⟨(0 : Ptotal), Submodule.zero_mem _, ?_⟩
        exact hx'.trans (map_zero fanoRes.d).symm
      | Int.negSucc (k + 3) =>
        have hx' : x ∈ (⊥ : Submodule F2 Ptotal) := hx
        rw [Submodule.mem_bot] at hx'
        refine ⟨(0 : Ptotal), Submodule.zero_mem _, ?_⟩
        exact hx'.trans (map_zero fanoRes.d).symm


-- ============================================================
-- Section 3: DG-lift reduction to degree-0 pi-torsion-free R-algebra M
-- ============================================================

structure LiftData : Type 1 where
  R : Type
  [commRing : CommRing R]
  [isDomain : IsDomain R]
  [isDVR : IsDiscreteValuationRing R]
  [charZero : CharZero R]
  pi : R
  hpi_irr : Irreducible pi
  res : R →+* F2
  hres_surj : Function.Surjective res
  hker_res : RingHom.ker res = Ideal.span {pi}
  M : Type
  [ringM : Ring M]
  [algM : Algebra R M]
  hM_tf : ∀ m : M, pi • m = 0 → m = 0
  redM : M →+* FanoAlg
  hredM_surj : Function.Surjective redM
  hredM_ker : ∀ m : M, redM m = 0 ↔ ∃ m' : M, m = pi • m'
  hredM_smul : ∀ (r : R) (m : M), redM (r • m) = res r • redM m

instance (L : LiftData) : CommRing L.R := L.commRing
instance (L : LiftData) : IsDomain L.R := L.isDomain
instance (L : LiftData) : IsDiscreteValuationRing L.R := L.isDVR
instance (L : LiftData) : CharZero L.R := L.charZero
instance (L : LiftData) : Ring L.M := L.ringM
instance (L : LiftData) : Algebra L.R L.M := L.algM

lemma dvr_maximalIdeal_eq_span {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {pi : R} (hpi : Irreducible pi) :
    IsLocalRing.maximalIdeal R = Ideal.span {pi} := by
  apply le_antisymm
  · let a := Submodule.IsPrincipal.generator (IsLocalRing.maximalIdeal R)
    have ha : IsLocalRing.maximalIdeal R = Ideal.span {a} :=
      (Submodule.IsPrincipal.span_singleton_generator (IsLocalRing.maximalIdeal R)).symm
    have hpi_mem : pi ∈ Ideal.span {a} := by
      rw [← ha, IsLocalRing.mem_maximalIdeal]
      exact hpi.not_isUnit
    rcases Ideal.mem_span_singleton.mp hpi_mem with ⟨b, hb⟩
    have ha_not_unit : ¬ IsUnit a := by
      have hamem : a ∈ IsLocalRing.maximalIdeal R := by rw [ha]; exact Ideal.subset_span rfl
      rw [IsLocalRing.mem_maximalIdeal] at hamem
      exact hamem
    have hb_unit : IsUnit b := (hpi.isUnit_or_isUnit hb).resolve_left ha_not_unit
    rcases hb_unit with ⟨u, rfl⟩
    have ha_in : a ∈ Ideal.span {pi} := by
      rw [Ideal.mem_span_singleton]
      exact ⟨(u⁻¹ : Rˣ), by rw [hb, mul_assoc, Units.mul_inv, mul_one]⟩
    rw [ha, Ideal.span_singleton_le_iff_mem]
    exact ha_in
  · rw [Ideal.span_singleton_le_iff_mem, IsLocalRing.mem_maximalIdeal]
    exact hpi.not_isUnit

lemma liftData_of_hasCharZeroLift (hLift : HasCharZeroLift F2 fanoDG) :
    Nonempty LiftData := by
  rcases hLift with ⟨R, hCR, hDom, hDVR, hCZ, res, hres_surj, B, hFlat, hH1, hCoh, e0, he0⟩
  let : CommRing R := hCR
  let : IsDomain R := hDom
  let : IsDiscreteValuationRing R := hDVR
  let : CharZero R := hCZ
  let : Algebra R F2 := res.toAlgebra
  obtain ⟨pi, hpi_irr⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hpi_ne : pi ≠ 0 := hpi_irr.ne_zero
  have hker_max : (RingHom.ker res).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective res hres_surj
  have hker_eq_max : RingHom.ker res = IsLocalRing.maximalIdeal R :=
    IsLocalRing.eq_maximalIdeal hker_max
  have hmax_span : IsLocalRing.maximalIdeal R = Ideal.span {pi} :=
    dvr_maximalIdeal_eq_span hpi_irr
  have hker_res : RingHom.ker res = Ideal.span {pi} := hker_eq_max.trans hmax_span
  have hres_pi : res pi = 0 := by
    have hmem : pi ∈ RingHom.ker res := by rw [hker_res]; exact Ideal.subset_span rfl
    exact RingHom.mem_ker.mp hmem
  -- B.carrier is pi-torsion-free via flatness
  have hB_tf : ∀ x : B.carrier, pi • x = 0 → x = 0 := by
    intro x hx
    have hmul_inj : Function.Injective (LinearMap.mulLeft R pi) :=
      fun a b hab => mul_left_cancel₀ hpi_ne hab
    have hrt := Module.Flat.rTensor_preserves_injective_linearMap
      (M := B.carrier) (LinearMap.mulLeft R pi) hmul_inj
    have h0 : LinearMap.rTensor B.carrier (LinearMap.mulLeft R pi) ((1 : R) ⊗ₜ[R] x) = 0 := by
      apply (TensorProduct.lid R B.carrier).injective
      simp [hx]
    have h1 : ((1 : R) ⊗ₜ[R] x) = 0 := hrt (h0.trans (map_zero _).symm)
    have h2 := congrArg (TensorProduct.lid R B.carrier) h1
    simpa using h2
  -- Graded pi-division in B.carrier
  have hB_graded_div : ∀ {n : ℤ} {x y : B.carrier},
      x ∈ B.grading n → x = pi • y → y ∈ B.grading n := by
    intro n x y hx hxy
    rcases B.isInternal.2 y with ⟨dec_y, hy_sum⟩
    have hpi_y : DirectSum.coeAddMonoidHom B.grading (pi • dec_y) =
        DirectSum.coeAddMonoidHom B.grading
          (DirectSum.of (fun i => B.grading i) n ⟨x, hx⟩) := by
      have hsmul : ∀ z : DirectSum ℤ (fun i => B.grading i),
          DirectSum.coeAddMonoidHom B.grading (pi • z) =
            pi • DirectSum.coeAddMonoidHom B.grading z := by
        intro z
        exact (DirectSum.coeLinearMap B.grading).map_smul pi z
      rw [hsmul, hy_sum, ← hxy, DirectSum.coeAddMonoidHom_of]
    have hdec_eq : pi • dec_y = DirectSum.of (fun i => B.grading i) n ⟨x, hx⟩ :=
      B.isInternal.1 hpi_y
    have hzero : ∀ i : ℤ, i ≠ n → dec_y i = 0 := by
      intro i hi
      have hci := congrArg (fun z : DirectSum ℤ (fun j => B.grading j) => (z i).1) hdec_eq
      rw [DirectSum.of_eq_of_ne (β := fun j => B.grading j) n i ⟨x, hx⟩ hi] at hci
      exact Subtype.ext (hB_tf (dec_y i).1 hci)
    have hdec_single : dec_y = DirectSum.of (fun i => B.grading i) n (dec_y n) := by
      apply DFinsupp.ext; intro i
      by_cases hi : i = n
      · subst hi; simp
      · rw [hzero i hi]
        exact (DirectSum.of_eq_of_ne (β := fun j => B.grading j) n i (dec_y n) hi).symm
    rw [← hy_sum, hdec_single, DirectSum.coeAddMonoidHom_of]
    exact (dec_y n).2
  -- Base-change map qB : B.carrier →ₗ[R] F2 ⊗[R] B.carrier
  let qB : B.carrier →ₗ[R] F2 ⊗[R] B.carrier :=
    { toFun := fun x => (1 : F2) ⊗ₜ[R] x
      map_add' := fun x y => TensorProduct.tmul_add (1 : F2) x y
      map_smul' := fun r x => by
        change (1 : F2) ⊗ₜ[R] (r • x) = r • ((1 : F2) ⊗ₜ[R] x)
        rw [TensorProduct.tmul_smul] }
  have hqB_pi : ∀ x : B.carrier, qB (pi • x) = 0 := by
    intro x
    change (1 : F2) ⊗ₜ[R] (pi • x) = 0
    rw [← TensorProduct.smul_tmul]
    have h1 : pi • (1 : F2) = 0 := by
      change res pi * (1 : F2) = 0; rw [hres_pi, zero_mul]
    rw [h1, TensorProduct.zero_tmul]
  have hqB_d : ∀ x : B.carrier, qB (B.d x) = bcDiff B res (qB x) := fun x => rfl
  have hqB_mul : ∀ x y : B.carrier, qB (x * y) = qB x * qB y := by
    intro x y
    change (1 : F2) ⊗ₜ[R] (x * y) = ((1 : F2) ⊗ₜ[R] x) * ((1 : F2) ⊗ₜ[R] y)
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have hqB_one : qB 1 = (1 : F2 ⊗[R] B.carrier) := rfl
  -- Kernel of qB is exactly pi • B.carrier
  have hqB_ker : ∀ x : B.carrier, qB x = 0 → ∃ y : B.carrier, x = pi • y := by
    let eR_fun : (R ⧸ Ideal.span {pi}) →+* F2 :=
      Ideal.Quotient.lift (Ideal.span {pi}) res (fun r hr => by
        rw [← hker_res] at hr; exact RingHom.mem_ker.mp hr)
    have heR_inj : Function.Injective eR_fun := by
      intro a b hab
      induction a using Submodule.Quotient.induction_on with
      | H r =>
        induction b using Submodule.Quotient.induction_on with
        | H s =>
          have hsub : res (r - s) = 0 := by rw [map_sub, sub_eq_zero]; exact hab
          have hmem : r - s ∈ Ideal.span {pi} := by
            rw [← hker_res]; exact RingHom.mem_ker.mpr hsub
          exact (Ideal.Quotient.eq (I := Ideal.span {pi})).mpr hmem
    have heR_surj : Function.Surjective eR_fun := fun a => by
      rcases hres_surj a with ⟨r, rfl⟩
      exact ⟨Ideal.Quotient.mk _ r, rfl⟩
    let eR : (R ⧸ Ideal.span {pi}) ≃+* F2 := RingEquiv.ofBijective eR_fun ⟨heR_inj, heR_surj⟩
    have heR_mk : ∀ r : R, eR (Ideal.Quotient.mk (Ideal.span {pi}) r) = res r := fun _ => rfl
    let eF2 : (R ⧸ Ideal.span {pi}) ≃ₗ[R] F2 :=
      { toFun := eR
        invFun := eR.symm
        left_inv := eR.left_inv
        right_inv := eR.right_inv
        map_add' := eR.map_add
        map_smul' := fun r a => by
          induction a using Submodule.Quotient.induction_on with
          | H s =>
            change eR (Ideal.Quotient.mk _ (r * s)) = res r * eR (Ideal.Quotient.mk _ s)
            rw [heR_mk, heR_mk, map_mul] }
    let eQuot := TensorProduct.quotTensorEquivQuotSMul B.carrier (Ideal.span {pi})
    let eBC : (B.carrier ⧸ (Ideal.span {pi} • (⊤ : Submodule R B.carrier))) ≃ₗ[R]
        F2 ⊗[R] B.carrier :=
      eQuot.symm.trans (LinearEquiv.rTensor B.carrier eF2)
    have heBC_mk : ∀ x : B.carrier, eBC (Submodule.Quotient.mk x) = qB x := by
      intro x
      change LinearEquiv.rTensor B.carrier eF2 (Ideal.Quotient.mk (Ideal.span {pi}) 1 ⊗ₜ[R] x) =
        (1 : F2) ⊗ₜ[R] x
      simp only [LinearEquiv.rTensor_tmul]
      change eR (Ideal.Quotient.mk (Ideal.span {pi}) 1) ⊗ₜ[R] x = (1 : F2) ⊗ₜ[R] x
      rw [heR_mk, map_one]
    intro x hx
    have hmk0 : (Submodule.Quotient.mk x :
        B.carrier ⧸ (Ideal.span {pi} • (⊤ : Submodule R B.carrier))) = 0 := by
      apply eBC.injective
      rw [heBC_mk, hx, map_zero]
    have hmem : x ∈ Ideal.span {pi} • (⊤ : Submodule R B.carrier) :=
      (Submodule.Quotient.mk_eq_zero _).mp hmk0
    refine Submodule.smul_induction_on hmem ?_ ?_
    · intro r hr b _
      rcases Ideal.mem_span_singleton.mp hr with ⟨s, rfl⟩
      exact ⟨s • b, by rw [mul_smul]⟩
    · intro x1 x2 h1 h2
      rcases h1 with ⟨y1, rfl⟩; rcases h2 with ⟨y2, rfl⟩
      exact ⟨y1 + y2, (smul_add pi y1 y2).symm⟩
  -- Characterization of bcGrading B res n via qB
  have hbcGr_iff : ∀ (n : ℤ) (u : F2 ⊗[R] B.carrier),
      u ∈ bcGrading B res n ↔ ∃ x ∈ B.grading n, qB x = u := by
    intro n u
    constructor
    · rintro ⟨t, rfl⟩
      induction t using TensorProduct.induction_on with
      | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
      | tmul a v =>
        rcases hres_surj a with ⟨r, rfl⟩
        refine ⟨r • v.1, Submodule.smul_mem _ r v.2, ?_⟩
        change (1 : F2) ⊗ₜ[R] (r • v.1) = (res r) ⊗ₜ[R] v.1
        rw [← TensorProduct.smul_tmul]
        change (res r * (1 : F2)) ⊗ₜ[R] v.1 = (res r) ⊗ₜ[R] v.1
        rw [mul_one]
      | add t1 t2 h1 h2 =>
        rcases h1 with ⟨x1, hx1, hq1⟩; rcases h2 with ⟨x2, hx2, hq2⟩
        exact ⟨x1 + x2, Submodule.add_mem _ hx1 hx2, by rw [map_add, map_add, hq1, hq2]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(1 : F2) ⊗ₜ[R] ⟨x, hx⟩, rfl⟩
  -- Helper: bcCohomology B res n is subsingleton for n ≠ 0
  have hbcCoh_subsingleton : ∀ n : ℤ, n ≠ 0 →
      ∀ u : bcCocycles B res n, u ∈ bcCoboundaries B res n := by
    intro n hn u
    obtain ⟨en⟩ := hCoh n
    have hsub : ∀ v : cohomology fanoDG n, v = 0 := by
      intro v
      induction v using Submodule.Quotient.induction_on with
      | H w =>
        have hw : (w.1 : FanoAlg) = 0 := by
          have h0 : (w.1 : FanoAlg) ∈ fanoGrading n := w.2.1
          change (w.1 : FanoAlg) ∈ (if n = 0 then (⊤ : Submodule F2 FanoAlg) else ⊥) at h0
          rw [if_neg hn] at h0
          exact h0
        have hw0 : w = 0 := Subtype.ext hw
        rw [hw0]; rfl
    have hu0 : (Submodule.Quotient.mk u : bcCohomology B res n) = 0 := by
      apply en.injective
      rw [map_zero]; exact hsub _
    exact (Submodule.Quotient.mk_eq_zero _).mp hu0
  -- Step 3.3: cohomology B 1 is pi-torsion-free
  have hH1_tf : ∀ c : cohomology B 1, pi • c = 0 → c = 0 := by
    rcases hH1 with hfin | htf
    · -- Divisibility of H^1(B) by pi, then Nakayama
      have hdiv : ∀ c : cohomology B 1, ∃ c' : cohomology B 1, c = pi • c' := by
        intro c
        induction c using Submodule.Quotient.induction_on with
        | H x =>
          have hqx_gr : qB x.1 ∈ bcGrading B res 1 := (hbcGr_iff 1 _).mpr ⟨x.1, x.2.1, rfl⟩
          have hqx_d : bcDiff B res (qB x.1) = 0 := by
            rw [← hqB_d, LinearMap.mem_ker.mp x.2.2, map_zero]
          have hmem_cb :=
            hbcCoh_subsingleton 1 (by norm_num) ⟨qB x.1, hqx_gr, LinearMap.mem_ker.mpr hqx_d⟩
          rcases hmem_cb with ⟨u0, hu0_gr, hu0_eq⟩
          rcases (hbcGr_iff (1 - 1) u0).mp hu0_gr with ⟨w, hw_gr, rfl⟩
          have hu0_eq' : bcDiff B res (qB w) = qB x.1 := hu0_eq
          have hqw : qB (x.1 - B.d w) = 0 := by
            rw [map_sub, hqB_d, hu0_eq', sub_self]
          rcases hqB_ker (x.1 - B.d w) hqw with ⟨y, hy⟩
          have hdw_gr : B.d w ∈ B.grading 1 := by
            have h := B.d_mem hw_gr; norm_num at h; exact h
          have hy_gr : y ∈ B.grading 1 :=
            hB_graded_div (Submodule.sub_mem _ x.2.1 hdw_gr) hy
          have hdy : B.d y = 0 := by
            apply hB_tf
            rw [← map_smul, ← hy, map_sub, LinearMap.mem_ker.mp x.2.2, B.d_comp, sub_zero]
          refine ⟨Submodule.Quotient.mk ⟨y, hy_gr, hdy⟩, ?_⟩
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
          change (x.1 - pi • y) ∈ Submodule.map B.d (B.grading (1 - 1))
          refine ⟨w, hw_gr, ?_⟩
          have : x.1 - pi • y = B.d w := by rw [← hy]; abel
          exact this.symm
      have hle : (⊤ : Submodule R (cohomology B 1)) ≤
          IsLocalRing.maximalIdeal R • (⊤ : Submodule R (cohomology B 1)) := by
        intro c _
        rcases hdiv c with ⟨c', rfl⟩
        exact Submodule.smul_mem_smul
          (by rw [hmax_span]; exact Ideal.subset_span rfl) Submodule.mem_top
      have hjac : IsLocalRing.maximalIdeal R ≤ Ideal.jacobson (⊥ : Ideal R) := by
        rw [Ideal.jacobson]
        refine le_sInf fun J hJ => ?_
        rw [IsLocalRing.eq_maximalIdeal hJ.2]
      have htop_bot : (⊤ : Submodule R (cohomology B 1)) = ⊥ :=
        Submodule.eq_bot_of_le_smul_of_le_jacobson_bot
          (IsLocalRing.maximalIdeal R) ⊤ (Module.Finite.fg_top) hle hjac
      intro c _
      have hc : c ∈ (⊥ : Submodule R (cohomology B 1)) := by rw [← htop_bot]; trivial
      rw [Submodule.mem_bot] at hc
      exact hc
    · exact htf pi hpi_irr
  -- Step 3.4: Ring & Algebra structure on M := cohomology B 0
  let M := cohomology B 0
  have hmul_cocycles : ∀ (x y : cocycles B 0), x.1 * y.1 ∈ cocycles B 0 := by
    intro x y
    refine ⟨?_, ?_⟩
    · have h := B.mul_mem x.2.1 y.2.1; norm_num at h; exact h
    · change B.d (x.1 * y.1) = 0
      rw [B.d_mul x.2.1 y.2.1, LinearMap.mem_ker.mp x.2.2,
        LinearMap.mem_ker.mp y.2.2, zero_mul, mul_zero, neg_zero, ite_self, add_zero]
  have hone_cocycles : (1 : B.carrier) ∈ cocycles B 0 := by
    refine ⟨B.one_mem, ?_⟩
    change B.d 1 = 0
    have h1 := B.d_mul B.one_mem B.one_mem
    have he0 : Even (0 : ℤ) := ⟨0, rfl⟩
    rw [if_pos he0, one_mul, mul_one, one_mul] at h1
    have h2 : B.d 1 = 0 := by
      have := congrArg (fun t => t - B.d 1) h1
      simpa using this.symm
    exact h2
  have hcb_mul_left : ∀ (x : cocycles B 0) (y : cocycles B 0),
      y ∈ coboundaries B 0 →
      (⟨x.1 * y.1, hmul_cocycles x y⟩ : cocycles B 0) ∈ coboundaries B 0 := by
    rintro x y ⟨w, hw_gr, hdw⟩
    change B.d w = y.1 at hdw
    refine ⟨x.1 * w, ?_, ?_⟩
    · have h := B.mul_mem x.2.1 hw_gr; norm_num at h ⊢; exact h
    · change B.d (x.1 * w) = x.1 * y.1
      have he0 : Even (0 : ℤ) := ⟨0, rfl⟩
      rw [B.d_mul x.2.1 hw_gr, if_pos he0, LinearMap.mem_ker.mp x.2.2, zero_mul, zero_add, hdw]
  have hcb_mul_right : ∀ (x : cocycles B 0) (y : cocycles B 0),
      x ∈ coboundaries B 0 →
      (⟨x.1 * y.1, hmul_cocycles x y⟩ : cocycles B 0) ∈ coboundaries B 0 := by
    rintro x y ⟨w, hw_gr, hdw⟩
    change B.d w = x.1 at hdw
    refine ⟨w * y.1, ?_, ?_⟩
    · have h := B.mul_mem hw_gr y.2.1; norm_num at h ⊢; exact h
    · change B.d (w * y.1) = x.1 * y.1
      rw [B.d_mul hw_gr y.2.1, LinearMap.mem_ker.mp y.2.2, mul_zero, neg_zero, ite_self,
        add_zero, hdw]
  let mulM : M → M → M :=
    Quotient.lift₂ (fun x y => Submodule.Quotient.mk ⟨x.1 * y.1, hmul_cocycles x y⟩)
      (fun x1 y1 x2 y2 hx hy => by
        have hx' : x1 - x2 ∈ coboundaries B 0 := by
          have h : (Submodule.Quotient.mk x1 : M) = Submodule.Quotient.mk x2 := Quotient.sound hx
          rwa [Submodule.Quotient.eq] at h
        have hy' : y1 - y2 ∈ coboundaries B 0 := by
          have h : (Submodule.Quotient.mk y1 : M) = Submodule.Quotient.mk y2 := Quotient.sound hy
          rwa [Submodule.Quotient.eq] at h
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        rw [Submodule.Quotient.eq]
        have h1 : (⟨(x1.1 - x2.1) * y1.1, hmul_cocycles (x1 - x2) y1⟩ : cocycles B 0) ∈
            coboundaries B 0 := hcb_mul_right (x1 - x2) y1 hx'
        have h2 : (⟨x2.1 * (y1.1 - y2.1), hmul_cocycles x2 (y1 - y2)⟩ : cocycles B 0) ∈
            coboundaries B 0 := hcb_mul_left x2 (y1 - y2) hy'
        have hsum := Submodule.add_mem (coboundaries B 0) h1 h2
        convert hsum using 1
        apply Subtype.ext
        change x1.1 * y1.1 - x2.1 * y2.1 = (x1.1 - x2.1) * y1.1 + x2.1 * (y1.1 - y2.1)
        noncomm_ring)
  let oneM : M := Submodule.Quotient.mk ⟨1, hone_cocycles⟩
  let ringM : Ring M :=
    { (inferInstance : AddCommGroup M) with
      mul := mulM
      one := oneM
      mul_assoc := fun a b c => by
        induction a using Submodule.Quotient.induction_on with
        | H x =>
          induction b using Submodule.Quotient.induction_on with
          | H y =>
            induction c using Submodule.Quotient.induction_on with
            | H z =>
              exact congrArg Submodule.Quotient.mk (Subtype.ext (mul_assoc x.1 y.1 z.1))
      one_mul := fun a => by
        induction a using Submodule.Quotient.induction_on with
        | H x => exact congrArg Submodule.Quotient.mk (Subtype.ext (one_mul x.1))
      mul_one := fun a => by
        induction a using Submodule.Quotient.induction_on with
        | H x => exact congrArg Submodule.Quotient.mk (Subtype.ext (mul_one x.1))
      left_distrib := fun a b c => by
        induction a using Submodule.Quotient.induction_on with
        | H x =>
          induction b using Submodule.Quotient.induction_on with
          | H y =>
            induction c using Submodule.Quotient.induction_on with
            | H z =>
              exact congrArg Submodule.Quotient.mk (Subtype.ext (mul_add x.1 y.1 z.1))
      right_distrib := fun a b c => by
        induction a using Submodule.Quotient.induction_on with
        | H x =>
          induction b using Submodule.Quotient.induction_on with
          | H y =>
            induction c using Submodule.Quotient.induction_on with
            | H z =>
              exact congrArg Submodule.Quotient.mk (Subtype.ext (add_mul x.1 y.1 z.1))
      zero_mul := fun a => by
        induction a using Submodule.Quotient.induction_on with
        | H x => exact congrArg Submodule.Quotient.mk (Subtype.ext (zero_mul x.1))
      mul_zero := fun a => by
        induction a using Submodule.Quotient.induction_on with
        | H x => exact congrArg Submodule.Quotient.mk (Subtype.ext (mul_zero x.1)) }
  let algM : Algebra R M :=
    { algebraMap :=
        { toFun := fun r => r • (1 : M)
          map_one' := one_smul R (1 : M)
          map_mul' := fun r s => by
            change (r * s) • oneM = mulM (r • oneM) (s • oneM)
            exact congrArg Submodule.Quotient.mk (Subtype.ext (by
              change (r * s) • (1 : B.carrier) = (r • (1 : B.carrier)) * (s • (1 : B.carrier))
              rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_smul]))
          map_zero' := zero_smul R (1 : M)
          map_add' := fun r s => add_smul r s (1 : M) }
      commutes' := fun r a => by
        induction a using Submodule.Quotient.induction_on with
        | H x =>
          exact congrArg Submodule.Quotient.mk (Subtype.ext (by
            change (r • (1 : B.carrier)) * x.1 = x.1 * (r • (1 : B.carrier))
            rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one]))
      smul_def' := fun r a => by
        induction a using Submodule.Quotient.induction_on with
        | H x =>
          exact congrArg Submodule.Quotient.mk (Subtype.ext (by
            change r • x.1 = (r • (1 : B.carrier)) * x.1
            rw [Algebra.smul_mul_assoc, one_mul])) }
  -- M is pi-torsion-free
  have hM_tf : ∀ m : M, pi • m = 0 → m = 0 := by
    intro m hm
    induction m using Submodule.Quotient.induction_on with
    | H x =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hm
      rcases hm with ⟨w, hw_gr, hdw⟩
      change B.d w = pi • x.1 at hdw
      have hqw_gr : qB w ∈ bcGrading B res (0 - 1) := (hbcGr_iff (0 - 1) _).mpr ⟨w, hw_gr, rfl⟩
      have hqw_d : bcDiff B res (qB w) = 0 := by
        rw [← hqB_d, hdw, hqB_pi]
      have hmem_cb :=
        hbcCoh_subsingleton (0 - 1) (by norm_num) ⟨qB w, hqw_gr, LinearMap.mem_ker.mpr hqw_d⟩
      rcases hmem_cb with ⟨u, hu_gr, hu_eq⟩
      rcases (hbcGr_iff (0 - 1 - 1) u).mp hu_gr with ⟨t, ht_gr, rfl⟩
      have hu_eq' : bcDiff B res (qB t) = qB w := hu_eq
      have hqwt : qB (w - B.d t) = 0 := by rw [map_sub, hqB_d, hu_eq', sub_self]
      rcases hqB_ker (w - B.d t) hqwt with ⟨v, hv⟩
      have hdt_gr : B.d t ∈ B.grading (0 - 1) := by
        have h := B.d_mem ht_gr; norm_num at h ⊢; exact h
      have hv_gr : v ∈ B.grading (0 - 1) :=
        hB_graded_div (Submodule.sub_mem _ hw_gr hdt_gr) hv
      have hdv : B.d v = x.1 := by
        rw [← sub_eq_zero]
        apply hB_tf
        rw [smul_sub, ← map_smul, ← hv, map_sub, B.d_comp, sub_zero, hdw, sub_self]
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨v, hv_gr, hdv⟩
  -- Construct q0 : M →ₗ[R] bcCohomology B res 0
  let q0_coc : cocycles B 0 →ₗ[R] bcCocycles B res 0 :=
    { toFun := fun x =>
        ⟨qB x.1, (hbcGr_iff 0 _).mpr ⟨x.1, x.2.1, rfl⟩,
          by
            change bcDiff B res (qB x.1) = 0
            rw [← hqB_d, LinearMap.mem_ker.mp x.2.2, map_zero]⟩
      map_add' := fun x y => Subtype.ext (map_add qB x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul qB r x.1) }
  let q0 : M →ₗ[R] bcCohomology B res 0 :=
    Submodule.liftQ (coboundaries B 0)
      (((Submodule.mkQ (bcCoboundaries B res 0)).restrictScalars R).comp q0_coc)
      (by
        rintro x ⟨w, hw_gr, hdw⟩
        change B.d w = x.1 at hdw
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        refine ⟨qB w, (hbcGr_iff (0 - 1) _).mpr ⟨w, hw_gr, rfl⟩, ?_⟩
        change bcDiff B res (qB w) = qB x.1
        rw [← hqB_d, hdw])
  -- Construct c0 : cohomology fanoDG 0 ≃ₗ[F2] FanoAlg
  let c0_to : cohomology fanoDG 0 →ₗ[F2] FanoAlg :=
    Submodule.liftQ (coboundaries fanoDG 0) (cocycles fanoDG 0).subtype
      (by
        rintro x ⟨w, _, hdw⟩
        change fanoDG.d w = x.1 at hdw
        change (x.1 : FanoAlg) = 0
        exact hdw.symm)
  have hc0_inj : Function.Injective c0_to := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    induction v using Submodule.Quotient.induction_on with
    | H x =>
      have hx0 : x.1 = 0 := LinearMap.mem_ker.mp hv
      have h0 : x = 0 := Subtype.ext hx0
      rw [h0]; rfl
  have hc0_surj : Function.Surjective c0_to := fun a =>
    ⟨Submodule.Quotient.mk ⟨a, by change a ∈ (⊤ : Submodule F2 FanoAlg); trivial, rfl⟩, rfl⟩
  let c0 : cohomology fanoDG 0 ≃ₗ[F2] FanoAlg := LinearEquiv.ofBijective c0_to ⟨hc0_inj, hc0_surj⟩
  -- Composite map redM_fun : M → FanoAlg
  let redM_fun : M → FanoAlg := fun m => c0 (e0 (q0 m))
  have hsm_bc : ∀ (r : R) (v : bcCohomology B res 0), r • v = res r • v := by
    intro r v
    induction v using Submodule.Quotient.induction_on with
    | H u =>
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext
      change r • u.1 = res r • u.1
      induction u.1 using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul']
        rfl
      | add x y hx hy => rw [smul_add, smul_add, hx, hy]
  have hredM_smul : ∀ (r : R) (m : M), redM_fun (r • m) = res r • redM_fun m := by
    intro r m
    change c0 (e0 (q0 (r • m))) = res r • c0 (e0 (q0 m))
    rw [map_smul, hsm_bc, map_smul, map_smul]
  -- redM_fun is a RingHom
  let redM : M →+* FanoAlg :=
    { toFun := redM_fun
      map_zero' := by simp only [redM_fun, map_zero]
      map_add' := fun a b => by simp only [redM_fun, map_add]
      map_one' := by
        have h1 := he0.1 (q0_coc ⟨1, hone_cocycles⟩) hqB_one
        rcases h1 with ⟨y, hy1, hy_eq⟩
        change c0 (e0 (Submodule.Quotient.mk (q0_coc ⟨1, hone_cocycles⟩))) = 1
        rw [hy_eq]
        exact hy1
      map_mul' := fun a b => by
        induction a using Submodule.Quotient.induction_on with
        | H x =>
          induction b using Submodule.Quotient.induction_on with
          | H y =>
            let z : cocycles B 0 := ⟨x.1 * y.1, hmul_cocycles x y⟩
            let x' : cocycles fanoDG 0 :=
              ⟨redM_fun (Submodule.Quotient.mk x),
                by change _ ∈ (⊤ : Submodule F2 FanoAlg); trivial, rfl⟩
            let y' : cocycles fanoDG 0 :=
              ⟨redM_fun (Submodule.Quotient.mk y),
                by change _ ∈ (⊤ : Submodule F2 FanoAlg); trivial, rfl⟩
            let z' : cocycles fanoDG 0 :=
              ⟨x'.1 * y'.1,
                by change _ ∈ (⊤ : Submodule F2 FanoAlg); trivial, rfl⟩
            have hex : e0 (Submodule.Quotient.mk (q0_coc x)) = Submodule.Quotient.mk x' := by
              apply c0.injective; rfl
            have hey : e0 (Submodule.Quotient.mk (q0_coc y)) = Submodule.Quotient.mk y' := by
              apply c0.injective; rfl
            have hez := he0.2 (q0_coc x) (q0_coc y) (q0_coc z) (hqB_mul x.1 y.1)
              x' y' z' hex hey rfl
            change c0 (e0 (Submodule.Quotient.mk (q0_coc z))) = x'.1 * y'.1
            rw [hez]; rfl }
  -- Surjectivity of q0 (and hence redM) using hH1_tf
  have hq0_surj : Function.Surjective q0 := by
    intro u
    induction u using Submodule.Quotient.induction_on with
    | H v =>
      rcases (hbcGr_iff 0 v.1).mp v.2.1 with ⟨x, hx_gr, hqx⟩
      have hqdx : qB (B.d x) = 0 := by rw [hqB_d, hqx, LinearMap.mem_ker.mp v.2.2]
      rcases hqB_ker (B.d x) hqdx with ⟨z, hz⟩
      have hdx_gr : B.d x ∈ B.grading 1 := by
        have h := B.d_mem hx_gr; norm_num at h; exact h
      have hz_gr : z ∈ B.grading 1 := hB_graded_div hdx_gr hz
      have hdz : B.d z = 0 := by
        apply hB_tf; rw [← map_smul, ← hz, B.d_comp]
      have hpi_z0 : pi • (Submodule.Quotient.mk ⟨z, hz_gr, hdz⟩ : cohomology B 1) = 0 := by
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        exact ⟨x, by simpa using hx_gr, hz⟩
      have hz0 : (Submodule.Quotient.mk ⟨z, hz_gr, hdz⟩ : cohomology B 1) = 0 :=
        hH1_tf _ hpi_z0
      rcases (Submodule.Quotient.mk_eq_zero _).mp hz0 with ⟨w, hw_gr, hdw⟩
      change B.d w = z at hdw
      have hw_gr0 : w ∈ B.grading 0 := by norm_num at hw_gr; exact hw_gr
      let x' : B.carrier := x - pi • w
      have hx'_gr : x' ∈ B.grading 0 := Submodule.sub_mem _ hx_gr (Submodule.smul_mem _ pi hw_gr0)
      have hdx' : B.d x' = 0 := by
        dsimp only [x']; rw [map_sub, map_smul, hdw, hz, sub_self]
      refine ⟨Submodule.Quotient.mk ⟨x', hx'_gr, hdx'⟩, ?_⟩
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext
      change qB (x - pi • w) = v.1
      rw [map_sub, hqB_pi, sub_zero, hqx]
  have hredM_surj : Function.Surjective redM :=
    c0.surjective.comp (e0.surjective.comp hq0_surj)
  -- Kernel of redM is pi • M
  have hredM_ker : ∀ m : M, redM m = 0 ↔ ∃ m' : M, m = pi • m' := by
    intro m
    constructor
    · intro hm
      have hq0m : q0 m = 0 := e0.injective (c0.injective (by rw [map_zero, map_zero]; exact hm))
      induction m using Submodule.Quotient.induction_on with
      | H x =>
        rcases (Submodule.Quotient.mk_eq_zero _).mp hq0m with ⟨u, hu_gr, hu_eq⟩
        rcases (hbcGr_iff (0 - 1) u).mp hu_gr with ⟨w, hw_gr, rfl⟩
        have hu_eq' : bcDiff B res (qB w) = qB x.1 := hu_eq
        have hq : qB (x.1 - B.d w) = 0 := by rw [map_sub, hqB_d, hu_eq', sub_self]
        rcases hqB_ker (x.1 - B.d w) hq with ⟨y, hy⟩
        have hdw_gr : B.d w ∈ B.grading 0 := by
          have h := B.d_mem hw_gr; norm_num at h; exact h
        have hy_gr : y ∈ B.grading 0 := hB_graded_div (Submodule.sub_mem _ x.2.1 hdw_gr) hy
        have hdy : B.d y = 0 := by
          apply hB_tf
          rw [← map_smul, ← hy, map_sub, LinearMap.mem_ker.mp x.2.2, B.d_comp, sub_zero]
        refine ⟨Submodule.Quotient.mk ⟨y, hy_gr, hdy⟩, ?_⟩
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
        refine ⟨w, hw_gr, ?_⟩
        change B.d w = x.1 - pi • y
        have : x.1 - pi • y = B.d w := by rw [← hy]; abel
        exact this.symm
    · rintro ⟨m', rfl⟩
      change redM_fun (pi • m') = 0
      rw [hredM_smul, hres_pi, zero_smul]
  exact ⟨{
    R := R
    pi := pi
    hpi_irr := hpi_irr
    res := res
    hres_surj := hres_surj
    hker_res := hker_res
    M := M
    hM_tf := hM_tf
    redM := redM
    hredM_surj := hredM_surj
    hredM_ker := hredM_ker
    hredM_smul := hredM_smul
  }⟩

-- ============================================================
-- Section 4: pi-adic completion, Newton idempotent lifting, corner rank
-- ============================================================

section Completion

variable (L : LiftData)

lemma lpi_ne_zero : L.pi ≠ 0 := L.hpi_irr.ne_zero

lemma lpi_prime : Prime L.pi := by
  refine ⟨lpi_ne_zero L, L.hpi_irr.not_isUnit, fun a b hab => ?_⟩
  have hmax : (Ideal.span {L.pi} : Ideal L.R).IsPrime := by
    rw [← dvr_maximalIdeal_eq_span L.hpi_irr]
    exact (IsLocalRing.maximalIdeal.isMaximal L.R).isPrime
  have hmem : a * b ∈ Ideal.span {L.pi} := Ideal.mem_span_singleton.mpr hab
  exact (hmax.mem_or_mem hmem).imp Ideal.mem_span_singleton.mp Ideal.mem_span_singleton.mp

lemma lres_pi : L.res L.pi = 0 :=
  RingHom.mem_ker.mp (by rw [L.hker_res]; exact Ideal.subset_span rfl)

lemma lpi_dvd_iff_res_eq_zero (r : L.R) : L.pi ∣ r ↔ L.res r = 0 := by
  rw [← Ideal.mem_span_singleton, ← L.hker_res, RingHom.mem_ker]

lemma lr_eq_zero_of_all_pow_dvd {r : L.R} (h : ∀ n : ℕ, L.pi ^ (n + 1) ∣ r) : r = 0 := by
  have hmax : IsLocalRing.maximalIdeal L.R = Ideal.span {L.pi} :=
    dvr_maximalIdeal_eq_span L.hpi_irr
  have hbot : (⨅ n : ℕ, (IsLocalRing.maximalIdeal L.R) ^ n) = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal L.R).ne_top
  have hmem : r ∈ (⨅ n : ℕ, (IsLocalRing.maximalIdeal L.R) ^ n) := by
    rw [Ideal.mem_iInf]
    intro n
    cases n with
    | zero => rw [pow_zero, Ideal.one_eq_top]; trivial
    | succ k =>
      rw [hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact h k
  rw [hbot, Submodule.mem_bot] at hmem
  exact hmem

-- Coherent sequences in L.R (pi-adic completion Rhat)
structure RSeq where
  val : ℕ → L.R
  coh : ∀ n : ℕ, L.pi ^ (n + 1) ∣ val (n + 1) - val n

lemma RSeq.coh_le (f : RSeq L) {m n : ℕ} (hmn : m ≤ n) :
    L.pi ^ (m + 1) ∣ f.val n - f.val m := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
    subst hm; simp
  | succ k ih =>
    by_cases hmk : m ≤ k
    · have h1 := ih hmk
      have h2 := dvd_trans (pow_dvd_pow L.pi (Nat.succ_le_succ hmk)) (f.coh k)
      have heq : f.val (k + 1) - f.val m = (f.val (k + 1) - f.val k) + (f.val k - f.val m) := by
        ring
      rw [heq]
      exact dvd_add h2 h1
    · have hm : m = k + 1 := by omega
      subst hm; simp

def rSetoid : Setoid (RSeq L) where
  r f g := ∀ n : ℕ, L.pi ^ (n + 1) ∣ f.val n - g.val n
  iseqv :=
    ⟨fun _ _ => by simp,
     fun h n => by simpa [neg_sub] using (h n).neg_right,
     fun {f g k} h1 h2 n => by
       have heq : f.val n - k.val n = (f.val n - g.val n) + (g.val n - k.val n) := by ring
       rw [heq]; exact dvd_add (h1 n) (h2 n)⟩

def Rhat : Type := Quotient (rSetoid L)

def RSeq.add (f g : RSeq L) : RSeq L where
  val n := f.val n + g.val n
  coh n := by
    have heq : (f.val (n + 1) + g.val (n + 1)) - (f.val n + g.val n) =
        (f.val (n + 1) - f.val n) + (g.val (n + 1) - g.val n) := by ring
    rw [heq]; exact dvd_add (f.coh n) (g.coh n)

def RSeq.neg (f : RSeq L) : RSeq L where
  val n := -f.val n
  coh n := by
    have heq : -f.val (n + 1) - -f.val n = -(f.val (n + 1) - f.val n) := by ring
    rw [heq]; exact (f.coh n).neg_right

def RSeq.sub (f g : RSeq L) : RSeq L where
  val n := f.val n - g.val n
  coh n := by
    have heq : (f.val (n + 1) - g.val (n + 1)) - (f.val n - g.val n) =
        (f.val (n + 1) - f.val n) - (g.val (n + 1) - g.val n) := by ring
    rw [heq]; exact dvd_sub (f.coh n) (g.coh n)

def RSeq.mul (f g : RSeq L) : RSeq L where
  val n := f.val n * g.val n
  coh n := by
    have heq : f.val (n + 1) * g.val (n + 1) - f.val n * g.val n =
        (f.val (n + 1) - f.val n) * g.val (n + 1) + f.val n * (g.val (n + 1) - g.val n) := by ring
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_left (f.coh n) _) (dvd_mul_of_dvd_right (g.coh n) _)

def RSeq.const (r : L.R) : RSeq L where
  val _ := r
  coh _ := by simp

def rhatZero : Rhat L := Quotient.mk _ (RSeq.const L 0)
def rhatOne : Rhat L := Quotient.mk _ (RSeq.const L 1)

def rhatAdd : Rhat L → Rhat L → Rhat L :=
  Quotient.lift₂ (fun f g => Quotient.mk _ (RSeq.add L f g))
    (fun f1 g1 f2 g2 hf hg => Quotient.sound fun n => by
      change L.pi ^ (n + 1) ∣ (f1.val n + g1.val n) - (f2.val n + g2.val n)
      have heq : (f1.val n + g1.val n) - (f2.val n + g2.val n) =
          (f1.val n - f2.val n) + (g1.val n - g2.val n) := by ring
      rw [heq]; exact dvd_add (hf n) (hg n))

def rhatNeg : Rhat L → Rhat L :=
  Quotient.lift (fun f => Quotient.mk _ (RSeq.neg L f))
    (fun f1 f2 hf => Quotient.sound fun n => by
      change L.pi ^ (n + 1) ∣ -f1.val n - -f2.val n
      have heq : -f1.val n - -f2.val n = -(f1.val n - f2.val n) := by ring
      rw [heq]; exact (hf n).neg_right)

def rhatSub : Rhat L → Rhat L → Rhat L :=
  Quotient.lift₂ (fun f g => Quotient.mk _ (RSeq.sub L f g))
    (fun f1 g1 f2 g2 hf hg => Quotient.sound fun n => by
      change L.pi ^ (n + 1) ∣ (f1.val n - g1.val n) - (f2.val n - g2.val n)
      have heq : (f1.val n - g1.val n) - (f2.val n - g2.val n) =
          (f1.val n - f2.val n) - (g1.val n - g2.val n) := by ring
      rw [heq]; exact dvd_sub (hf n) (hg n))

def rhatMul : Rhat L → Rhat L → Rhat L :=
  Quotient.lift₂ (fun f g => Quotient.mk _ (RSeq.mul L f g))
    (fun f1 g1 f2 g2 hf hg => Quotient.sound fun n => by
      change L.pi ^ (n + 1) ∣ f1.val n * g1.val n - f2.val n * g2.val n
      have heq : f1.val n * g1.val n - f2.val n * g2.val n =
          (f1.val n - f2.val n) * g1.val n + f2.val n * (g1.val n - g2.val n) := by ring
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_left (hf n) _) (dvd_mul_of_dvd_right (hg n) _))

def rhatNsmul : ℕ → Rhat L → Rhat L
  | 0, _ => rhatZero L
  | n + 1, x => rhatAdd L (rhatNsmul n x) x

def rhatZsmul : ℤ → Rhat L → Rhat L
  | Int.ofNat n, x => rhatNsmul L n x
  | Int.negSucc n, x => rhatNeg L (rhatNsmul L (n + 1) x)

instance : CommRing (Rhat L) where
  add := rhatAdd L
  zero := rhatZero L
  neg := rhatNeg L
  sub := rhatSub L
  mul := rhatMul L
  one := rhatOne L
  sub_eq_add_neg a b := by
    induction a using Quotient.inductionOn with
    | h f =>
      induction b using Quotient.inductionOn with
      | h g => exact Quotient.sound fun n => by simp [RSeq.sub, RSeq.add, RSeq.neg, sub_eq_add_neg]
  add_assoc a b c := by
    induction a using Quotient.inductionOn with
    | h f =>
      induction b using Quotient.inductionOn with
      | h g =>
        induction c using Quotient.inductionOn with
        | h k => exact Quotient.sound fun n => by simp [RSeq.add, add_assoc]
  zero_add a := by
    induction a using Quotient.inductionOn with
    | h f => exact Quotient.sound fun n => by simp [RSeq.add, RSeq.const]
  add_zero a := by
    induction a using Quotient.inductionOn with
    | h f => exact Quotient.sound fun n => by simp [RSeq.add, RSeq.const]
  add_comm a b := by
    induction a using Quotient.inductionOn with
    | h f =>
      induction b using Quotient.inductionOn with
      | h g => exact Quotient.sound fun n => by simp [RSeq.add, add_comm]
  neg_add_cancel a := by
    induction a using Quotient.inductionOn with
    | h f => exact Quotient.sound fun n => by simp [RSeq.add, RSeq.neg, RSeq.const]
  mul_assoc a b c := by
    induction a using Quotient.inductionOn with
    | h f =>
      induction b using Quotient.inductionOn with
      | h g =>
        induction c using Quotient.inductionOn with
        | h k => exact Quotient.sound fun n => by simp [RSeq.mul, mul_assoc]
  one_mul a := by
    induction a using Quotient.inductionOn with
    | h f => exact Quotient.sound fun n => by simp [RSeq.mul, RSeq.const]
  mul_one a := by
    induction a using Quotient.inductionOn with
    | h f => exact Quotient.sound fun n => by simp [RSeq.mul, RSeq.const]
  mul_comm a b := by
    induction a using Quotient.inductionOn with
    | h f =>
      induction b using Quotient.inductionOn with
      | h g => exact Quotient.sound fun n => by simp [RSeq.mul, mul_comm]
  left_distrib a b c := by
    induction a using Quotient.inductionOn with
    | h f =>
      induction b using Quotient.inductionOn with
      | h g =>
        induction c using Quotient.inductionOn with
        | h k => exact Quotient.sound fun n => by simp [RSeq.mul, RSeq.add, mul_add]
  right_distrib a b c := by
    induction a using Quotient.inductionOn with
    | h f =>
      induction b using Quotient.inductionOn with
      | h g =>
        induction c using Quotient.inductionOn with
        | h k => exact Quotient.sound fun n => by simp [RSeq.mul, RSeq.add, add_mul]
  zero_mul a := by
    induction a using Quotient.inductionOn with
    | h f => exact Quotient.sound fun n => by simp [RSeq.mul, RSeq.const]
  mul_zero a := by
    induction a using Quotient.inductionOn with
    | h f => exact Quotient.sound fun n => by simp [RSeq.mul, RSeq.const]
  nsmul := rhatNsmul L
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := rhatZsmul L
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

def rToRhat : L.R →+* Rhat L where
  toFun r := Quotient.mk _ (RSeq.const L r)
  map_one' := rfl
  map_mul' _ _ := Quotient.sound fun _ => by simp [RSeq.mul, RSeq.const]
  map_zero' := rfl
  map_add' _ _ := Quotient.sound fun _ => by simp [RSeq.add, RSeq.const]

lemma rToRhat_injective : Function.Injective (rToRhat L) := by
  intro a b hab
  have h : ∀ n : ℕ, L.pi ^ (n + 1) ∣ a - b := Quotient.exact hab
  exact sub_eq_zero.mp (lr_eq_zero_of_all_pow_dvd L h)

instance : CharZero (Rhat L) :=
  ⟨fun m n h =>
    Nat.cast_injective (R := L.R) (rToRhat_injective L (by simpa [map_natCast] using h))⟩

def piHat : Rhat L := rToRhat L L.pi

lemma piHat_pow (k : ℕ) : (piHat L) ^ k = rToRhat L (L.pi ^ k) :=
  (map_pow (rToRhat L) L.pi k).symm

instance : Nontrivial (Rhat L) :=
  ⟨⟨0, 1, fun h => zero_ne_one (rToRhat_injective L h)⟩⟩

instance : NoZeroDivisors (Rhat L) := by
  classical
  refine ⟨fun {x y} hxy => ?_⟩
  induction x using Quotient.inductionOn with
  | h f =>
    induction y using Quotient.inductionOn with
    | h g =>
      by_contra hne
      push Not at hne
      rcases hne with ⟨hf0, hg0⟩
      have hex_f : ∃ n : ℕ, ¬ (L.pi ^ (n + 1) ∣ f.val n) := by
        by_contra hall; push Not at hall
        exact hf0 (Quotient.sound fun n => by simpa [RSeq.const] using hall n)
      have hex_g : ∃ n : ℕ, ¬ (L.pi ^ (n + 1) ∣ g.val n) := by
        by_contra hall; push Not at hall
        exact hg0 (Quotient.sound fun n => by simpa [RSeq.const] using hall n)
      let a := Nat.find hex_f
      let b := Nat.find hex_g
      have ha_ndvd : ¬ (L.pi ^ (a + 1) ∣ f.val a) := Nat.find_spec hex_f
      have hb_ndvd : ¬ (L.pi ^ (b + 1) ∣ g.val b) := Nat.find_spec hex_g
      have ha_dvd : L.pi ^ a ∣ f.val a := by
        cases ha_eq : a with
        | zero => simp
        | succ a' =>
          have hmin : L.pi ^ (a' + 1) ∣ f.val a' := by
            have := Nat.find_min hex_f (show a' < a by omega)
            push Not at this; exact this
          have hc := f.coh a'
          have heq : f.val (a' + 1) = (f.val (a' + 1) - f.val a') + f.val a' := by ring
          rw [heq]; exact dvd_add hc hmin
      have hb_dvd : L.pi ^ b ∣ g.val b := by
        cases hb_eq : b with
        | zero => simp
        | succ b' =>
          have hmin : L.pi ^ (b' + 1) ∣ g.val b' := by
            have := Nat.find_min hex_g (show b' < b by omega)
            push Not at this; exact this
          have hc := g.coh b'
          have heq : g.val (b' + 1) = (g.val (b' + 1) - g.val b') + g.val b' := by ring
          rw [heq]; exact dvd_add hc hmin
      let n := a + b
      have hfn_sub : L.pi ^ (a + 1) ∣ f.val n - f.val a := f.coh_le L (Nat.le_add_right a b)
      have hgn_sub : L.pi ^ (b + 1) ∣ g.val n - g.val b := g.coh_le L (Nat.le_add_left b a)
      have hfn_dvd : L.pi ^ a ∣ f.val n := by
        have h1 := dvd_trans (pow_dvd_pow L.pi (Nat.le_succ a)) hfn_sub
        have heq : f.val n = (f.val n - f.val a) + f.val a := by ring
        rw [heq]; exact dvd_add h1 ha_dvd
      have hgn_dvd : L.pi ^ b ∣ g.val n := by
        have h1 := dvd_trans (pow_dvd_pow L.pi (Nat.le_succ b)) hgn_sub
        have heq : g.val n = (g.val n - g.val b) + g.val b := by ring
        rw [heq]; exact dvd_add h1 hb_dvd
      have hfn_ndvd : ¬ (L.pi ^ (a + 1) ∣ f.val n) := fun h => by
        have heq : f.val a = f.val n - (f.val n - f.val a) := by ring
        exact ha_ndvd (by rw [heq]; exact dvd_sub h hfn_sub)
      have hgn_ndvd : ¬ (L.pi ^ (b + 1) ∣ g.val n) := fun h => by
        have heq : g.val b = g.val n - (g.val n - g.val b) := by ring
        exact hb_ndvd (by rw [heq]; exact dvd_sub h hgn_sub)
      rcases hfn_dvd with ⟨u, hu⟩
      rcases hgn_dvd with ⟨v, hv⟩
      have hu_ndvd : ¬ (L.pi ∣ u) := by
        rintro ⟨u', rfl⟩
        exact hfn_ndvd ⟨u', by rw [hu, pow_succ]; ring⟩
      have hv_ndvd : ¬ (L.pi ∣ v) := by
        rintro ⟨v', rfl⟩
        exact hgn_ndvd ⟨v', by rw [hv, pow_succ]; ring⟩
      have huv_ndvd : ¬ (L.pi ∣ u * v) := fun h =>
        ((lpi_prime L).dvd_or_dvd h).elim hu_ndvd hv_ndvd
      have hfg_dvd : L.pi ^ (n + 1) ∣ f.val n * g.val n := by
        have := Quotient.exact hxy n
        simpa [RSeq.mul, RSeq.const] using this
      rcases hfg_dvd with ⟨w, hw⟩
      rw [hu, hv] at hw
      have hw' : L.pi ^ (a + b) * (u * v) = L.pi ^ (a + b) * (L.pi * w) := by
        calc L.pi ^ (a + b) * (u * v) = (L.pi ^ a * u) * (L.pi ^ b * v) := by rw [pow_add]; ring
          _ = L.pi ^ (a + b + 1) * w := hw
          _ = L.pi ^ (a + b) * (L.pi * w) := by rw [pow_succ]; ring
      have hcancel := mul_left_cancel₀ (pow_ne_zero (a + b) (lpi_ne_zero L)) hw'
      exact huv_ndvd ⟨w, hcancel⟩

instance : IsDomain (Rhat L) := NoZeroDivisors.to_isDomain (Rhat L)

def resHat : Rhat L →+* F2 where
  toFun := Quotient.lift (fun f => L.res (f.val 0))
    (fun f g h => by
      have h0 : L.pi ∣ f.val 0 - g.val 0 := by simpa using h 0
      have hres0 := (lpi_dvd_iff_res_eq_zero L _).mp h0
      rw [map_sub, sub_eq_zero] at hres0
      exact hres0)
  map_one' := map_one L.res
  map_mul' a b := by
    induction a using Quotient.inductionOn with
    | h f =>
      induction b using Quotient.inductionOn with
      | h g => exact map_mul L.res (f.val 0) (g.val 0)
  map_zero' := map_zero L.res
  map_add' a b := by
    induction a using Quotient.inductionOn with
    | h f =>
      induction b using Quotient.inductionOn with
      | h g => exact map_add L.res (f.val 0) (g.val 0)

lemma resHat_surjective : Function.Surjective (resHat L) := fun a => by
  rcases L.hres_surj a with ⟨r, rfl⟩
  exact ⟨rToRhat L r, rfl⟩

lemma resHat_eq_zero_iff (x : Rhat L) :
    resHat L x = 0 ↔ ∃ y : Rhat L, x = piHat L * y := by
  induction x using Quotient.inductionOn with
  | h f =>
    constructor
    · intro h0
      have hd0 : L.pi ∣ f.val 0 := (lpi_dvd_iff_res_eq_zero L _).mpr h0
      have hdn : ∀ n : ℕ, L.pi ∣ f.val (n + 1) := by
        intro n
        have hc : L.pi ∣ f.val (n + 1) - f.val 0 :=
          dvd_trans (by simp) (f.coh_le L (Nat.zero_le (n + 1)))
        have heq : f.val (n + 1) = (f.val (n + 1) - f.val 0) + f.val 0 := by ring
        rw [heq]; exact dvd_add hc hd0
      let gval : ℕ → L.R := fun n => Classical.choose (hdn n)
      have hgval : ∀ n : ℕ, f.val (n + 1) = L.pi * gval n := fun n =>
        Classical.choose_spec (hdn n)
      let g : RSeq L :=
        { val := gval
          coh := fun n => by
            rcases f.coh (n + 1) with ⟨w, hw⟩
            refine ⟨w, ?_⟩
            apply mul_left_cancel₀ (lpi_ne_zero L)
            calc L.pi * (gval (n + 1) - gval n)
                = L.pi * gval (n + 1) - L.pi * gval n := by ring
              _ = f.val (n + 2) - f.val (n + 1) := by rw [← hgval, ← hgval]
              _ = L.pi ^ (n + 2) * w := hw
              _ = L.pi * (L.pi ^ (n + 1) * w) := by rw [pow_succ]; ring }
      refine ⟨Quotient.mk _ g, Quotient.sound fun n => ?_⟩
      change L.pi ^ (n + 1) ∣ f.val n - L.pi * gval n
      rw [← hgval n]
      simpa [neg_sub] using (f.coh n).neg_right
    · rintro ⟨y, hy⟩
      rw [hy, map_mul]
      change L.res L.pi * resHat L y = 0
      rw [lres_pi, zero_mul]

lemma rhat_eq_zero_of_all_pow_dvd {x : Rhat L} (h : ∀ k : ℕ, ∃ y : Rhat L, x = (piHat L) ^ k * y) :
    x = 0 := by
  induction x using Quotient.inductionOn with
  | h f =>
    apply Quotient.sound
    intro n
    change L.pi ^ (n + 1) ∣ f.val n - 0
    rw [sub_zero]
    rcases h (n + 1) with ⟨y, hy⟩
    induction y using Quotient.inductionOn with
    | h g =>
      rw [piHat_pow] at hy
      have hdiff : L.pi ^ (n + 1) ∣ f.val n - L.pi ^ (n + 1) * g.val n := Quotient.exact hy n
      have heq : f.val n = (f.val n - L.pi ^ (n + 1) * g.val n) + L.pi ^ (n + 1) * g.val n := by
        ring
      rw [heq]
      exact dvd_add hdiff (dvd_mul_right _ _)

lemma rhat_complete (x : ℕ → Rhat L)
    (hx : ∀ k : ℕ, ∃ y : Rhat L, x (k + 1) - x k = (piHat L) ^ (k + 1) * y) :
    ∃ x_inf : Rhat L, ∀ k : ℕ, ∃ y : Rhat L, x_inf - x k = (piHat L) ^ (k + 1) * y := by
  let f : ℕ → RSeq L := fun k => Quotient.out (x k)
  have hf : ∀ k : ℕ, Quotient.mk (rSetoid L) (f k) = x k := fun k => Quotient.out_eq (x k)
  have hstep : ∀ k : ℕ, ∀ n : ℕ,
      L.pi ^ (min (n + 1) (k + 1)) ∣ (f (k + 1)).val n - (f k).val n := by
    intro k n
    rcases hx k with ⟨y, hy⟩
    induction y using Quotient.inductionOn with
    | h g =>
      rw [← hf (k + 1), ← hf k, piHat_pow] at hy
      have hdiff : L.pi ^ (n + 1) ∣
          ((f (k + 1)).val n - (f k).val n) - L.pi ^ (k + 1) * g.val n := Quotient.exact hy n
      have heq : (f (k + 1)).val n - (f k).val n =
          (((f (k + 1)).val n - (f k).val n) - L.pi ^ (k + 1) * g.val n) +
          L.pi ^ (k + 1) * g.val n := by ring
      rw [heq]
      exact dvd_add
        (dvd_trans (pow_dvd_pow L.pi (min_le_left _ _)) hdiff)
        (dvd_trans (pow_dvd_pow L.pi (min_le_right _ _)) (dvd_mul_right _ _))
  let diag : RSeq L :=
    { val := fun n => (f n).val n
      coh := fun n => by
        have h1 : L.pi ^ (n + 1) ∣ (f (n + 1)).val (n + 1) - (f (n + 1)).val n := (f (n + 1)).coh n
        have h2 : L.pi ^ (n + 1) ∣ (f (n + 1)).val n - (f n).val n := by
          simpa using hstep n n
        have heq : (f (n + 1)).val (n + 1) - (f n).val n =
            ((f (n + 1)).val (n + 1) - (f (n + 1)).val n) +
            ((f (n + 1)).val n - (f n).val n) := by ring
        rw [heq]; exact dvd_add h1 h2 }
  refine ⟨Quotient.mk _ diag, fun k => ?_⟩
  have hdiv : ∀ m : ℕ, k ≤ m → L.pi ^ (k + 1) ∣ diag.val m - (f k).val m := by
    intro m hkm
    induction m with
    | zero =>
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkm
      subst hk0; simp [diag]
    | succ j ih =>
      by_cases hkj : k ≤ j
      · have h1 := ih hkj
        have h2 : L.pi ^ (k + 1) ∣ (f (j + 1)).val (j + 1) - (f j).val j :=
          dvd_trans (pow_dvd_pow L.pi (Nat.succ_le_succ hkj)) (diag.coh j)
        have h3 : L.pi ^ (k + 1) ∣ (f k).val (j + 1) - (f k).val j :=
          dvd_trans (pow_dvd_pow L.pi (Nat.succ_le_succ hkj)) ((f k).coh j)
        have heq : diag.val (j + 1) - (f k).val (j + 1) =
            ((f (j + 1)).val (j + 1) - (f j).val j) + (diag.val j - (f k).val j) -
            ((f k).val (j + 1) - (f k).val j) := by dsimp [diag]; ring
        rw [heq]; exact dvd_sub (dvd_add h2 h1) h3
      · have hk : k = j + 1 := by omega
        subst hk; simp [diag]
  let yval : ℕ → L.R := fun n => Classical.choose (hdiv (n + k + 1) (by omega))
  have hyval : ∀ n : ℕ, diag.val (n + k + 1) - (f k).val (n + k + 1) = L.pi ^ (k + 1) * yval n :=
    fun n => Classical.choose_spec (hdiv (n + k + 1) (by omega))
  let y : RSeq L :=
    { val := yval
      coh := fun n => by
        have hc1 := diag.coh (n + k + 1)
        have hc2 := (f k).coh (n + k + 1)
        have hsub : L.pi ^ (n + k + 2) ∣
            (diag.val (n + k + 2) - (f k).val (n + k + 2)) -
            (diag.val (n + k + 1) - (f k).val (n + k + 1)) := by
          have heq : (diag.val (n + k + 2) - (f k).val (n + k + 2)) -
              (diag.val (n + k + 1) - (f k).val (n + k + 1)) =
              (diag.val (n + k + 2) - diag.val (n + k + 1)) -
              ((f k).val (n + k + 2) - (f k).val (n + k + 1)) := by ring
          rw [heq]; exact dvd_sub hc1 hc2
        rcases hsub with ⟨w, hw⟩
        refine ⟨w, ?_⟩
        apply mul_left_cancel₀ (pow_ne_zero (k + 1) (lpi_ne_zero L))
        calc L.pi ^ (k + 1) * (yval (n + 1) - yval n)
            = L.pi ^ (k + 1) * yval (n + 1) - L.pi ^ (k + 1) * yval n := by ring
          _ = (diag.val (n + k + 2) - (f k).val (n + k + 2)) -
              (diag.val (n + k + 1) - (f k).val (n + k + 1)) := by
              have hn : n + 1 + k + 1 = n + k + 2 := by omega
              rw [← hyval (n + 1), ← hyval n, hn]
          _ = L.pi ^ (n + k + 2) * w := hw
          _ = L.pi ^ (k + 1) * (L.pi ^ (n + 1) * w) := by
              rw [← mul_assoc, ← pow_add]; congr 2; omega }
  refine ⟨Quotient.mk _ y, ?_⟩
  rw [← hf k, piHat_pow]
  apply Quotient.sound; intro n
  change L.pi ^ (n + 1) ∣ (diag.val n - (f k).val n) - L.pi ^ (k + 1) * yval n
  rw [← hyval n]
  have hc1 := diag.coh_le L (show n ≤ n + k + 1 by omega)
  have hc2 := (f k).coh_le L (show n ≤ n + k + 1 by omega)
  have heq : (diag.val n - (f k).val n) - (diag.val (n + k + 1) - (f k).val (n + k + 1)) =
      ((f k).val (n + k + 1) - (f k).val n) - (diag.val (n + k + 1) - diag.val n) := by ring
  rw [heq]; exact dvd_sub hc2 hc1

-- Coherent sequences in L.M (pi-adic completion Mhat)
def piPowDiv (k : ℕ) (m : L.M) : Prop := ∃ m' : L.M, m = (L.pi ^ k) • m'

lemma lM_pow_tf (k : ℕ) {m : L.M} (h : (L.pi ^ k) • m = 0) : m = 0 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply ih
    apply L.hM_tf
    rw [← mul_smul, ← pow_succ']
    exact h

lemma piPowDiv_zero (m : L.M) : piPowDiv L 0 m := ⟨m, by simp⟩
lemma piPowDiv_self_zero (k : ℕ) : piPowDiv L k 0 := ⟨0, by simp⟩

lemma piPowDiv_add {k : ℕ} {a b : L.M} (ha : piPowDiv L k a) (hb : piPowDiv L k b) :
    piPowDiv L k (a + b) := by
  rcases ha with ⟨a', rfl⟩; rcases hb with ⟨b', rfl⟩
  exact ⟨a' + b', (smul_add _ _ _).symm⟩

lemma piPowDiv_neg {k : ℕ} {a : L.M} (ha : piPowDiv L k a) : piPowDiv L k (-a) := by
  rcases ha with ⟨a', rfl⟩
  exact ⟨-a', (smul_neg _ _).symm⟩

lemma piPowDiv_sub {k : ℕ} {a b : L.M} (ha : piPowDiv L k a) (hb : piPowDiv L k b) :
    piPowDiv L k (a - b) := by
  rw [sub_eq_add_neg]; exact piPowDiv_add L ha (piPowDiv_neg L hb)

lemma piPowDiv_mono {j k : ℕ} (hjk : j ≤ k) {a : L.M} (ha : piPowDiv L k a) :
    piPowDiv L j a := by
  rcases ha with ⟨a', rfl⟩
  refine ⟨(L.pi ^ (k - j)) • a', ?_⟩
  rw [← mul_smul, ← pow_add, Nat.add_sub_cancel' hjk]

lemma piPowDiv_mul_left {k : ℕ} {a : L.M} (ha : piPowDiv L k a) (b : L.M) :
    piPowDiv L k (a * b) := by
  rcases ha with ⟨a', rfl⟩
  exact ⟨a' * b, Algebra.smul_mul_assoc _ _ _⟩

lemma piPowDiv_mul_right {k : ℕ} (a : L.M) {b : L.M} (hb : piPowDiv L k b) :
    piPowDiv L k (a * b) := by
  rcases hb with ⟨b', rfl⟩
  exact ⟨a * b', Algebra.mul_smul_comm _ _ _⟩

lemma piPowDiv_smul_left {k : ℕ} {r : L.R} (hr : L.pi ^ k ∣ r) (a : L.M) :
    piPowDiv L k (r • a) := by
  rcases hr with ⟨s, rfl⟩
  exact ⟨s • a, mul_smul _ _ _⟩

lemma piPowDiv_smul_right {k : ℕ} (r : L.R) {a : L.M} (ha : piPowDiv L k a) :
    piPowDiv L k (r • a) := by
  rcases ha with ⟨a', rfl⟩
  exact ⟨r • a', by rw [← mul_smul, mul_comm, mul_smul]⟩

structure MSeq where
  val : ℕ → L.M
  coh : ∀ n : ℕ, piPowDiv L (n + 1) (val (n + 1) - val n)

lemma MSeq.coh_le (f : MSeq L) {m n : ℕ} (hmn : m ≤ n) :
    piPowDiv L (m + 1) (f.val n - f.val m) := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
    subst hm; simp [piPowDiv_self_zero]
  | succ k ih =>
    by_cases hmk : m ≤ k
    · have h1 := ih hmk
      have h2 := piPowDiv_mono L (Nat.succ_le_succ hmk) (f.coh k)
      have heq : f.val (k + 1) - f.val m = (f.val (k + 1) - f.val k) + (f.val k - f.val m) := by
        abel
      rw [heq]; exact piPowDiv_add L h2 h1
    · have hm : m = k + 1 := by omega
      subst hm; simp [piPowDiv_self_zero]

def mSetoid : Setoid (MSeq L) where
  r f g := ∀ n : ℕ, piPowDiv L (n + 1) (f.val n - g.val n)
  iseqv :=
    ⟨fun _ _ => by simp [piPowDiv_self_zero],
     fun h n => by simpa [neg_sub] using piPowDiv_neg L (h n),
     fun {f g k} h1 h2 n => by
       have heq : f.val n - k.val n = (f.val n - g.val n) + (g.val n - k.val n) := by abel
       rw [heq]; exact piPowDiv_add L (h1 n) (h2 n)⟩

def Mhat : Type := Quotient (mSetoid L)

def MSeq.add (f g : MSeq L) : MSeq L where
  val n := f.val n + g.val n
  coh n := by
    have heq : (f.val (n + 1) + g.val (n + 1)) - (f.val n + g.val n) =
        (f.val (n + 1) - f.val n) + (g.val (n + 1) - g.val n) := by abel
    rw [heq]; exact piPowDiv_add L (f.coh n) (g.coh n)

def MSeq.neg (f : MSeq L) : MSeq L where
  val n := -f.val n
  coh n := by
    have heq : -f.val (n + 1) - -f.val n = -(f.val (n + 1) - f.val n) := by abel
    rw [heq]; exact piPowDiv_neg L (f.coh n)

def MSeq.sub (f g : MSeq L) : MSeq L where
  val n := f.val n - g.val n
  coh n := by
    have heq : (f.val (n + 1) - g.val (n + 1)) - (f.val n - g.val n) =
        (f.val (n + 1) - f.val n) - (g.val (n + 1) - g.val n) := by abel
    rw [heq]; exact piPowDiv_sub L (f.coh n) (g.coh n)

def MSeq.mul (f g : MSeq L) : MSeq L where
  val n := f.val n * g.val n
  coh n := by
    have heq : f.val (n + 1) * g.val (n + 1) - f.val n * g.val n =
        (f.val (n + 1) - f.val n) * g.val (n + 1) + f.val n * (g.val (n + 1) - g.val n) := by
      noncomm_ring
    rw [heq]
    exact piPowDiv_add L (piPowDiv_mul_left L (f.coh n) _) (piPowDiv_mul_right L _ (g.coh n))

def MSeq.smul (r : RSeq L) (f : MSeq L) : MSeq L where
  val n := r.val n • f.val n
  coh n := by
    have heq : r.val (n + 1) • f.val (n + 1) - r.val n • f.val n =
        (r.val (n + 1) - r.val n) • f.val (n + 1) + r.val n • (f.val (n + 1) - f.val n) := by
      rw [sub_smul, smul_sub]; abel
    rw [heq]
    exact piPowDiv_add L (piPowDiv_smul_left L (r.coh n) _) (piPowDiv_smul_right L _ (f.coh n))

def MSeq.const (m : L.M) : MSeq L where
  val _ := m
  coh _ := by simp [piPowDiv_self_zero]

def mhatZero : Mhat L := Quotient.mk _ (MSeq.const L 0)
def mhatOne : Mhat L := Quotient.mk _ (MSeq.const L 1)

def mhatAdd : Mhat L → Mhat L → Mhat L :=
  Quotient.lift₂ (fun f g => Quotient.mk _ (MSeq.add L f g))
    (fun f1 g1 f2 g2 hf hg => Quotient.sound fun n => by
      change piPowDiv L (n + 1) ((f1.val n + g1.val n) - (f2.val n + g2.val n))
      have heq : (f1.val n + g1.val n) - (f2.val n + g2.val n) =
          (f1.val n - f2.val n) + (g1.val n - g2.val n) := by abel
      rw [heq]; exact piPowDiv_add L (hf n) (hg n))

def mhatNeg : Mhat L → Mhat L :=
  Quotient.lift (fun f => Quotient.mk _ (MSeq.neg L f))
    (fun f1 f2 hf => Quotient.sound fun n => by
      change piPowDiv L (n + 1) (-f1.val n - -f2.val n)
      have heq : -f1.val n - -f2.val n = -(f1.val n - f2.val n) := by abel
      rw [heq]; exact piPowDiv_neg L (hf n))

def mhatSub : Mhat L → Mhat L → Mhat L :=
  Quotient.lift₂ (fun f g => Quotient.mk _ (MSeq.sub L f g))
    (fun f1 g1 f2 g2 hf hg => Quotient.sound fun n => by
      change piPowDiv L (n + 1) ((f1.val n - g1.val n) - (f2.val n - g2.val n))
      have heq : (f1.val n - g1.val n) - (f2.val n - g2.val n) =
          (f1.val n - f2.val n) - (g1.val n - g2.val n) := by abel
      rw [heq]; exact piPowDiv_sub L (hf n) (hg n))

def mhatMul : Mhat L → Mhat L → Mhat L :=
  Quotient.lift₂ (fun f g => Quotient.mk _ (MSeq.mul L f g))
    (fun f1 g1 f2 g2 hf hg => Quotient.sound fun n => by
      change piPowDiv L (n + 1) (f1.val n * g1.val n - f2.val n * g2.val n)
      have heq : f1.val n * g1.val n - f2.val n * g2.val n =
          (f1.val n - f2.val n) * g1.val n + f2.val n * (g1.val n - g2.val n) := by noncomm_ring
      rw [heq]
      exact piPowDiv_add L (piPowDiv_mul_left L (hf n) _) (piPowDiv_mul_right L _ (hg n)))

def mhatNsmul : ℕ → Mhat L → Mhat L
  | 0, _ => mhatZero L
  | n + 1, x => mhatAdd L (mhatNsmul n x) x

def mhatZsmul : ℤ → Mhat L → Mhat L
  | Int.ofNat n, x => mhatNsmul L n x
  | Int.negSucc n, x => mhatNeg L (mhatNsmul L (n + 1) x)

instance : Ring (Mhat L) where
  add := mhatAdd L
  zero := mhatZero L
  neg := mhatNeg L
  sub := mhatSub L
  mul := mhatMul L
  one := mhatOne L
  sub_eq_add_neg a b := by
    induction a using Quotient.inductionOn with
    | h f =>
      induction b using Quotient.inductionOn with
      | h g =>
        exact Quotient.sound fun n => by
          simp [MSeq.sub, MSeq.add, MSeq.neg, sub_eq_add_neg, piPowDiv_self_zero]
  add_assoc a b c := by
    induction a using Quotient.inductionOn with
    | h f =>
      induction b using Quotient.inductionOn with
      | h g =>
        induction c using Quotient.inductionOn with
        | h k => exact Quotient.sound fun n => by simp [MSeq.add, add_assoc, piPowDiv_self_zero]
  zero_add a := by
    induction a using Quotient.inductionOn with
    | h f => exact Quotient.sound fun n => by simp [MSeq.add, MSeq.const, piPowDiv_self_zero]
  add_zero a := by
    induction a using Quotient.inductionOn with
    | h f => exact Quotient.sound fun n => by simp [MSeq.add, MSeq.const, piPowDiv_self_zero]
  add_comm a b := by
    induction a using Quotient.inductionOn with
    | h f =>
      induction b using Quotient.inductionOn with
      | h g => exact Quotient.sound fun n => by simp [MSeq.add, add_comm, piPowDiv_self_zero]
  neg_add_cancel a := by
    induction a using Quotient.inductionOn with
    | h f =>
      exact Quotient.sound fun n => by simp [MSeq.add, MSeq.neg, MSeq.const, piPowDiv_self_zero]
  mul_assoc a b c := by
    induction a using Quotient.inductionOn with
    | h f =>
      induction b using Quotient.inductionOn with
      | h g =>
        induction c using Quotient.inductionOn with
        | h k => exact Quotient.sound fun n => by simp [MSeq.mul, mul_assoc, piPowDiv_self_zero]
  one_mul a := by
    induction a using Quotient.inductionOn with
    | h f => exact Quotient.sound fun n => by simp [MSeq.mul, MSeq.const, piPowDiv_self_zero]
  mul_one a := by
    induction a using Quotient.inductionOn with
    | h f => exact Quotient.sound fun n => by simp [MSeq.mul, MSeq.const, piPowDiv_self_zero]
  left_distrib a b c := by
    induction a using Quotient.inductionOn with
    | h f =>
      induction b using Quotient.inductionOn with
      | h g =>
        induction c using Quotient.inductionOn with
        | h k =>
          exact Quotient.sound fun n => by simp [MSeq.mul, MSeq.add, mul_add, piPowDiv_self_zero]
  right_distrib a b c := by
    induction a using Quotient.inductionOn with
    | h f =>
      induction b using Quotient.inductionOn with
      | h g =>
        induction c using Quotient.inductionOn with
        | h k =>
          exact Quotient.sound fun n => by simp [MSeq.mul, MSeq.add, add_mul, piPowDiv_self_zero]
  zero_mul a := by
    induction a using Quotient.inductionOn with
    | h f => exact Quotient.sound fun n => by simp [MSeq.mul, MSeq.const, piPowDiv_self_zero]
  mul_zero a := by
    induction a using Quotient.inductionOn with
    | h f => exact Quotient.sound fun n => by simp [MSeq.mul, MSeq.const, piPowDiv_self_zero]
  nsmul := mhatNsmul L
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := mhatZsmul L
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

instance : SMul (Rhat L) (Mhat L) where
  smul := Quotient.lift₂ (fun r f => Quotient.mk _ (MSeq.smul L r f))
    (fun r1 f1 r2 f2 hr hf => Quotient.sound fun n => by
      change piPowDiv L (n + 1) (r1.val n • f1.val n - r2.val n • f2.val n)
      have heq : r1.val n • f1.val n - r2.val n • f2.val n =
          (r1.val n - r2.val n) • f1.val n + r2.val n • (f1.val n - f2.val n) := by
        rw [sub_smul, smul_sub]; abel
      rw [heq]
      exact piPowDiv_add L (piPowDiv_smul_left L (hr n) _) (piPowDiv_smul_right L _ (hf n)))

instance : Algebra (Rhat L) (Mhat L) where
  algebraMap :=
    { toFun := fun r => r • (1 : Mhat L)
      map_one' :=
        Quotient.sound fun _ => by simp [MSeq.smul, MSeq.const, RSeq.const, piPowDiv_self_zero]
      map_mul' := fun r s => by
        induction r using Quotient.inductionOn with
        | h rf =>
          induction s using Quotient.inductionOn with
          | h sf =>
            exact Quotient.sound fun n => by
              change piPowDiv L (n + 1)
                ((rf.val n * sf.val n) • (1 : L.M) - (rf.val n • (1 : L.M)) * (sf.val n • 1))
              rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_smul, sub_self]
              exact piPowDiv_self_zero L _
      map_zero' :=
        Quotient.sound fun _ => by simp [MSeq.smul, MSeq.const, RSeq.const, piPowDiv_self_zero]
      map_add' := fun r s => by
        induction r using Quotient.inductionOn with
        | h rf =>
          induction s using Quotient.inductionOn with
          | h sf =>
            exact Quotient.sound fun n => by
              change piPowDiv L (n + 1)
                ((rf.val n + sf.val n) • (1 : L.M) - (rf.val n • 1 + sf.val n • 1))
              rw [add_smul, sub_self]; exact piPowDiv_self_zero L _ }
  commutes' := fun r x => by
    induction r using Quotient.inductionOn with
    | h rf =>
      induction x using Quotient.inductionOn with
      | h xf =>
        exact Quotient.sound fun n => by
          change piPowDiv L (n + 1)
            ((rf.val n • (1 : L.M)) * xf.val n - xf.val n * (rf.val n • (1 : L.M)))
          rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one, sub_self]
          exact piPowDiv_self_zero L _
  smul_def' := fun r x => by
    induction r using Quotient.inductionOn with
    | h rf =>
      induction x using Quotient.inductionOn with
      | h xf =>
        exact Quotient.sound fun n => by
          change piPowDiv L (n + 1) (rf.val n • xf.val n - (rf.val n • (1 : L.M)) * xf.val n)
          rw [Algebra.smul_mul_assoc, one_mul, sub_self]; exact piPowDiv_self_zero L _

lemma mhat_pi_tf {x : Mhat L} (hx : piHat L • x = 0) : x = 0 := by
  induction x using Quotient.inductionOn with
  | h f =>
    apply Quotient.sound; intro n
    change piPowDiv L (n + 1) (f.val n - 0)
    rw [sub_zero]
    have h1 : piPowDiv L (n + 2) (L.pi • f.val (n + 1) - 0) := Quotient.exact hx (n + 1)
    rw [sub_zero] at h1
    rcases h1 with ⟨m', hm'⟩
    have hf1 : f.val (n + 1) = (L.pi ^ (n + 1)) • m' := by
      rw [← sub_eq_zero]
      apply L.hM_tf
      rw [smul_sub, hm', ← mul_smul, ← pow_succ', sub_self]
    have hdiv1 : piPowDiv L (n + 1) (f.val (n + 1)) := ⟨m', hf1⟩
    have heq : f.val n = f.val (n + 1) - (f.val (n + 1) - f.val n) := by abel
    rw [heq]; exact piPowDiv_sub L hdiv1 (f.coh n)

lemma mhat_pow_tf (k : ℕ) {x : Mhat L} (hx : (piHat L ^ k) • x = 0) : x = 0 := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    apply ih
    apply mhat_pi_tf L
    rw [← mul_smul, ← pow_succ']
    exact hx

def redHat : Mhat L →+* FanoAlg where
  toFun := Quotient.lift (fun f => L.redM (f.val 0))
    (fun f g h => by
      have h0 : piPowDiv L 1 (f.val 0 - g.val 0) := h 0
      rcases h0 with ⟨m', hm'⟩
      simp only [pow_one] at hm'
      have hker := (L.hredM_ker (f.val 0 - g.val 0)).mpr ⟨m', hm'⟩
      rw [map_sub, sub_eq_zero] at hker
      exact hker)
  map_one' := map_one L.redM
  map_mul' a b := by
    induction a using Quotient.inductionOn with
    | h f =>
      induction b using Quotient.inductionOn with
      | h g => exact map_mul L.redM (f.val 0) (g.val 0)
  map_zero' := map_zero L.redM
  map_add' a b := by
    induction a using Quotient.inductionOn with
    | h f =>
      induction b using Quotient.inductionOn with
      | h g => exact map_add L.redM (f.val 0) (g.val 0)

lemma redHat_surjective : Function.Surjective (redHat L) := fun a => by
  rcases L.hredM_surj a with ⟨m, rfl⟩
  exact ⟨Quotient.mk _ (MSeq.const L m), rfl⟩

lemma redHat_smul (r : Rhat L) (x : Mhat L) :
    redHat L (r • x) = resHat L r • redHat L x := by
  induction r using Quotient.inductionOn with
  | h rf =>
    induction x using Quotient.inductionOn with
    | h xf => exact L.hredM_smul (rf.val 0) (xf.val 0)

lemma redHat_eq_zero_iff (x : Mhat L) :
    redHat L x = 0 ↔ ∃ y : Mhat L, x = piHat L • y := by
  induction x using Quotient.inductionOn with
  | h f =>
    constructor
    · intro h0
      have hd0 : piPowDiv L 1 (f.val 0) := by
        rcases (L.hredM_ker (f.val 0)).mp h0 with ⟨m', hm'⟩
        exact ⟨m', by simpa using hm'⟩
      have hdn : ∀ n : ℕ, ∃ m' : L.M, f.val (n + 1) = L.pi • m' := by
        intro n
        have hc := piPowDiv_mono L (Nat.one_le_iff_ne_zero.mpr (by omega))
          (f.coh_le L (Nat.zero_le (n + 1)))
        have hsum := piPowDiv_add L hc hd0
        have heq : f.val (n + 1) = (f.val (n + 1) - f.val 0) + f.val 0 := by abel
        rw [← heq] at hsum
        rcases hsum with ⟨m', hm'⟩
        exact ⟨m', by simpa using hm'⟩
      let gval : ℕ → L.M := fun n => Classical.choose (hdn n)
      have hgval : ∀ n : ℕ, f.val (n + 1) = L.pi • gval n := fun n =>
        Classical.choose_spec (hdn n)
      let g : MSeq L :=
        { val := gval
          coh := fun n => by
            rcases f.coh (n + 1) with ⟨w, hw⟩
            refine ⟨w, ?_⟩
            rw [← sub_eq_zero]
            apply L.hM_tf
            rw [smul_sub]
            have h1 : L.pi • (gval (n + 1) - gval n) = L.pi • ((L.pi ^ (n + 1)) • w) := by
              calc L.pi • (gval (n + 1) - gval n)
                  = L.pi • gval (n + 1) - L.pi • gval n := smul_sub _ _ _
                _ = f.val (n + 2) - f.val (n + 1) := by rw [← hgval, ← hgval]
                _ = (L.pi ^ (n + 2)) • w := hw
                _ = L.pi • ((L.pi ^ (n + 1)) • w) := by rw [← mul_smul, ← pow_succ']
            rw [h1, sub_self] }
      refine ⟨Quotient.mk _ g, Quotient.sound fun n => ?_⟩
      change piPowDiv L (n + 1) (f.val n - L.pi • gval n)
      rw [← hgval n]
      simpa [neg_sub] using piPowDiv_neg L (f.coh n)
    · rintro ⟨y, hy⟩
      rw [hy, redHat_smul]
      change L.res L.pi • redHat L y = 0
      rw [lres_pi, zero_smul]

lemma mhat_eq_zero_of_all_pow_div {x : Mhat L}
    (h : ∀ k : ℕ, ∃ y : Mhat L, x = (piHat L ^ k) • y) : x = 0 := by
  induction x using Quotient.inductionOn with
  | h f =>
    apply Quotient.sound; intro n
    change piPowDiv L (n + 1) (f.val n - 0)
    rw [sub_zero]
    rcases h (n + 1) with ⟨y, hy⟩
    induction y using Quotient.inductionOn with
    | h g =>
      rw [piHat_pow] at hy
      have hdiff : piPowDiv L (n + 1) (f.val n - (L.pi ^ (n + 1)) • g.val n) :=
        Quotient.exact hy n
      have heq : f.val n =
          (f.val n - (L.pi ^ (n + 1)) • g.val n) + (L.pi ^ (n + 1)) • g.val n := by abel
      rw [heq]
      exact piPowDiv_add L hdiff ⟨g.val n, rfl⟩

lemma mhat_complete (x : ℕ → Mhat L)
    (hx : ∀ k : ℕ, ∃ y : Mhat L, x (k + 1) - x k = (piHat L ^ (k + 1)) • y) :
    ∃ x_inf : Mhat L, ∀ k : ℕ, ∃ y : Mhat L, x_inf - x k = (piHat L ^ (k + 1)) • y := by
  let f : ℕ → MSeq L := fun k => Quotient.out (x k)
  have hf : ∀ k : ℕ, Quotient.mk (mSetoid L) (f k) = x k := fun k => Quotient.out_eq (x k)
  have hstep : ∀ k : ℕ, ∀ n : ℕ,
      piPowDiv L (min (n + 1) (k + 1)) ((f (k + 1)).val n - (f k).val n) := by
    intro k n
    rcases hx k with ⟨y, hy⟩
    induction y using Quotient.inductionOn with
    | h g =>
      rw [← hf (k + 1), ← hf k, piHat_pow] at hy
      have hdiff : piPowDiv L (n + 1)
          (((f (k + 1)).val n - (f k).val n) - (L.pi ^ (k + 1)) • g.val n) :=
        Quotient.exact hy n
      have heq : (f (k + 1)).val n - (f k).val n =
          (((f (k + 1)).val n - (f k).val n) - (L.pi ^ (k + 1)) • g.val n) +
          (L.pi ^ (k + 1)) • g.val n := by abel
      rw [heq]
      exact piPowDiv_add L
        (piPowDiv_mono L (min_le_left _ _) hdiff)
        (piPowDiv_mono L (min_le_right _ _) ⟨g.val n, rfl⟩)
  let diag : MSeq L :=
    { val := fun n => (f n).val n
      coh := fun n => by
        have h1 := (f (n + 1)).coh n
        have h2 : piPowDiv L (n + 1) ((f (n + 1)).val n - (f n).val n) := by
          simpa using hstep n n
        have heq : (f (n + 1)).val (n + 1) - (f n).val n =
            ((f (n + 1)).val (n + 1) - (f (n + 1)).val n) +
            ((f (n + 1)).val n - (f n).val n) := by abel
        rw [heq]; exact piPowDiv_add L h1 h2 }
  refine ⟨Quotient.mk _ diag, fun k => ?_⟩
  have hdiv : ∀ m : ℕ, k ≤ m → piPowDiv L (k + 1) (diag.val m - (f k).val m) := by
    intro m hkm
    induction m with
    | zero =>
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkm
      subst hk0; simp [diag, piPowDiv_self_zero]
    | succ j ih =>
      by_cases hkj : k ≤ j
      · have h1 := ih hkj
        have h2 := piPowDiv_mono L (Nat.succ_le_succ hkj) (diag.coh j)
        have h3 := piPowDiv_mono L (Nat.succ_le_succ hkj) ((f k).coh j)
        have heq : diag.val (j + 1) - (f k).val (j + 1) =
            (diag.val (j + 1) - diag.val j) + (diag.val j - (f k).val j) -
            ((f k).val (j + 1) - (f k).val j) := by abel
        rw [heq]; exact piPowDiv_sub L (piPowDiv_add L h2 h1) h3
      · have hk : k = j + 1 := by omega
        subst hk; simp [diag, piPowDiv_self_zero]
  let yval : ℕ → L.M := fun n => Classical.choose (hdiv (n + k + 1) (by omega))
  have hyval : ∀ n : ℕ,
      diag.val (n + k + 1) - (f k).val (n + k + 1) = (L.pi ^ (k + 1)) • yval n :=
    fun n => Classical.choose_spec (hdiv (n + k + 1) (by omega))
  let y : MSeq L :=
    { val := yval
      coh := fun n => by
        have hc1 := diag.coh (n + k + 1)
        have hc2 := (f k).coh (n + k + 1)
        have hsub : piPowDiv L (n + k + 2)
            ((diag.val (n + k + 2) - (f k).val (n + k + 2)) -
             (diag.val (n + k + 1) - (f k).val (n + k + 1))) := by
          have heq : (diag.val (n + k + 2) - (f k).val (n + k + 2)) -
              (diag.val (n + k + 1) - (f k).val (n + k + 1)) =
              (diag.val (n + k + 2) - diag.val (n + k + 1)) -
              ((f k).val (n + k + 2) - (f k).val (n + k + 1)) := by abel
          rw [heq]; exact piPowDiv_sub L hc1 hc2
        rcases hsub with ⟨w, hw⟩
        refine ⟨w, ?_⟩
        rw [← sub_eq_zero]
        apply lM_pow_tf L (k + 1)
        rw [smul_sub, smul_sub, ← hyval (n + 1), ← hyval n]
        have hn : n + 1 + k + 1 = n + k + 2 := by omega
        rw [hn, hw, ← mul_smul, ← pow_add]
        have he : k + 1 + (n + 1) = n + k + 2 := by omega
        rw [he, sub_self] }
  refine ⟨Quotient.mk _ y, ?_⟩
  rw [← hf k, piHat_pow]
  apply Quotient.sound; intro n
  change piPowDiv L (n + 1) ((diag.val n - (f k).val n) - (L.pi ^ (k + 1)) • yval n)
  rw [← hyval n]
  have hc1 := diag.coh_le L (show n ≤ n + k + 1 by omega)
  have hc2 := (f k).coh_le L (show n ≤ n + k + 1 by omega)
  have heq : (diag.val n - (f k).val n) - (diag.val (n + k + 1) - (f k).val (n + k + 1)) =
      ((f k).val (n + k + 1) - (f k).val n) - (diag.val (n + k + 1) - diag.val n) := by abel
  rw [heq]; exact piPowDiv_sub L hc2 hc1

-- Newton idempotent lifting in a corner f * Mhat * f
lemma lift_idemp_in_corner {f x0 : Mhat L}
    (_hf : f * f = f) (hfl : f * x0 = x0) (hfr : x0 * f = x0)
    (hid : redHat L x0 * redHat L x0 = redHat L x0) :
    ∃ e : Mhat L, e * e = e ∧ f * e = e ∧ e * f = e ∧ redHat L e = redHat L x0 := by
  let step : Mhat L → Mhat L := fun x => 3 * x * x - 2 * x * x * x
  let iter : ℕ → Mhat L := fun k => Nat.rec x0 (fun _ acc => step acc) k
  have hle : ∀ m : ℕ, m + 1 ≤ 2 ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ']; omega
  have hcorner : ∀ k : ℕ, f * iter k = iter k ∧ iter k * f = iter k := by
    intro k
    induction k with
    | zero => exact ⟨hfl, hfr⟩
    | succ k ih =>
      rcases ih with ⟨hl, hr⟩
      constructor
      · change f * (3 * iter k * iter k - 2 * iter k * iter k * iter k) =
          3 * iter k * iter k - 2 * iter k * iter k * iter k
        have h3 : f * (3 : Mhat L) = 3 * f := by
          simpa using (Nat.cast_commute (3 : ℕ) f).symm.eq
        have h2c : f * (2 : Mhat L) = 2 * f := by
          simpa using (Nat.cast_commute (2 : ℕ) f).symm.eq
        have h1 : f * (3 * iter k * iter k) = 3 * (f * iter k) * iter k := by
          simp only [← mul_assoc, h3]
        have h2 : f * (2 * iter k * iter k * iter k) = 2 * (f * iter k) * iter k * iter k := by
          simp only [← mul_assoc, h2c]
        rw [mul_sub, h1, h2, hl]
      · change (3 * iter k * iter k - 2 * iter k * iter k * iter k) * f =
          3 * iter k * iter k - 2 * iter k * iter k * iter k
        rw [sub_mul, mul_assoc (3 * iter k), hr, mul_assoc (2 * iter k * iter k), hr]
  have hd_pow : ∀ k : ℕ, ∃ y : Mhat L, iter k * iter k - iter k = (piHat L ^ (2 ^ k)) • y := by
    intro k
    induction k with
    | zero =>
      have h0 : redHat L (x0 * x0 - x0) = 0 := by rw [map_sub, map_mul, hid, sub_self]
      rcases (redHat_eq_zero_iff L _).mp h0 with ⟨y, hy⟩
      exact ⟨y, by change x0 * x0 - x0 = (piHat L ^ 1) • y; simpa using hy⟩
    | succ k ih =>
      rcases ih with ⟨y, hy⟩
      have hid_poly : step (iter k) * step (iter k) - step (iter k) =
          (iter k * iter k - iter k) * (iter k * iter k - iter k) *
            (4 * (iter k * iter k - iter k) - 3) := by
        dsimp only [step]; noncomm_ring
      refine ⟨y * y * (4 * ((piHat L ^ 2 ^ k) • y) - 3), ?_⟩
      change step (iter k) * step (iter k) - step (iter k) = _
      rw [hid_poly, hy, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        Algebra.smul_mul_assoc, smul_smul, ← pow_add]
      have h2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by ring
      rw [h2]
  have hstep_div : ∀ k : ℕ, ∃ y : Mhat L, iter (k + 1) - iter k = (piHat L ^ (k + 1)) • y := by
    intro k
    rcases hd_pow k with ⟨y, hy⟩
    have hpoly : step (iter k) - iter k = (iter k * iter k - iter k) * (1 - 2 * iter k) := by
      dsimp only [step]; noncomm_ring
    refine ⟨(piHat L ^ (2 ^ k - (k + 1))) • (y * (1 - 2 * iter k)), ?_⟩
    change step (iter k) - iter k = _
    rw [hpoly, hy, Algebra.smul_mul_assoc, smul_smul, ← pow_add, Nat.add_sub_cancel' (hle k)]
  rcases mhat_complete L iter hstep_div with ⟨e, he⟩
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · -- e * e = e
    rw [← sub_eq_zero]
    apply mhat_eq_zero_of_all_pow_div L; intro k
    cases k with
    | zero => exact ⟨e * e - e, by simp⟩
    | succ k =>
      rcases he k with ⟨z, hz⟩
      rcases hd_pow k with ⟨w, hw⟩
      have he_eq : e = iter k + (piHat L ^ (k + 1)) • z := eq_add_of_sub_eq' hz
      have hdiff : e * e - e =
          (iter k * iter k - iter k) +
          (piHat L ^ (k + 1)) • (z * iter k + iter k * z + (piHat L ^ (k + 1)) • (z * z) - z) := by
        rw [he_eq]
        simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
          smul_add, smul_sub]
        abel
      rw [hdiff, hw]
      have hpow : piHat L ^ (2 ^ k) = piHat L ^ (k + 1) * piHat L ^ (2 ^ k - (k + 1)) := by
        rw [← pow_add, Nat.add_sub_cancel' (hle k)]
      rw [hpow, mul_smul, ← smul_add]
      exact ⟨_, rfl⟩
  · -- f * e = e
    rw [← sub_eq_zero]
    apply mhat_eq_zero_of_all_pow_div L; intro k
    cases k with
    | zero => exact ⟨f * e - e, by simp⟩
    | succ k =>
      rcases he k with ⟨z, hz⟩
      have he_eq : e = iter k + (piHat L ^ (k + 1)) • z := eq_add_of_sub_eq' hz
      rw [he_eq, mul_add, (hcorner k).1, Algebra.mul_smul_comm]
      have : iter k + (piHat L ^ (k + 1)) • (f * z) - (iter k + (piHat L ^ (k + 1)) • z) =
          (piHat L ^ (k + 1)) • (f * z - z) := by rw [smul_sub]; abel
      exact ⟨f * z - z, this⟩
  · -- e * f = e
    rw [← sub_eq_zero]
    apply mhat_eq_zero_of_all_pow_div L; intro k
    cases k with
    | zero => exact ⟨e * f - e, by simp⟩
    | succ k =>
      rcases he k with ⟨z, hz⟩
      have he_eq : e = iter k + (piHat L ^ (k + 1)) • z := eq_add_of_sub_eq' hz
      rw [he_eq, add_mul, (hcorner k).2, Algebra.smul_mul_assoc]
      have : iter k + (piHat L ^ (k + 1)) • (z * f) - (iter k + (piHat L ^ (k + 1)) • z) =
          (piHat L ^ (k + 1)) • (z * f - z) := by rw [smul_sub]; abel
      exact ⟨z * f - z, this⟩
  · -- redHat e = redHat x0
    rcases he 0 with ⟨z, hz⟩
    rw [pow_one] at hz
    have h0 : redHat L (e - x0) = 0 := (redHat_eq_zero_iff L _).mpr ⟨z, hz⟩
    exact sub_eq_zero.mp (by rw [← map_sub]; exact h0)

-- Lift all 16 orthogonal idempotents eb (.idemp v)
lemma exists_lifted_idemps :
    ∃ e : Vert → Mhat L,
      (∀ v, e v * e v = e v) ∧
      (∀ v w, v ≠ w → e v * e w = 0) ∧
      (∀ v, redHat L (e v) = eb (.idemp v)) := by
  let N := Fintype.card Vert
  let eqv : Fin N ≃ Vert := (Fintype.equivFin Vert).symm
  have hind : ∀ (k : ℕ) (hk : k ≤ N),
      ∃ e : Fin k → Mhat L,
        (∀ i, e i * e i = e i) ∧
        (∀ i j, i ≠ j → e i * e j = 0) ∧
        (∀ i, redHat L (e i) = eb (.idemp (eqv ⟨i.1, lt_of_lt_of_le i.2 hk⟩))) := by
    intro k hk
    induction k with
    | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ k ih =>
      rcases ih (Nat.le_of_succ_le hk) with ⟨e, he_id, he_orth, he_red⟩
      let S : Mhat L := ∑ i : Fin k, e i
      have hS_id : S * S = S := by
        dsimp only [S]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_eq_single i]
        · exact he_id i
        · intro j _ hji; exact he_orth i j hji.symm
        · intro h; exact absurd (Finset.mem_univ _) h
      have hSe : ∀ i : Fin k, S * e i = e i ∧ e i * S = e i := by
        intro i
        constructor
        · dsimp only [S]; rw [Finset.sum_mul, Finset.sum_eq_single i]
          · exact he_id i
          · intro j _ hji; exact he_orth j i hji
          · intro h; exact absurd (Finset.mem_univ _) h
        · dsimp only [S]; rw [Finset.mul_sum, Finset.sum_eq_single i]
          · exact he_id i
          · intro j _ hji; exact he_orth i j hji.symm
          · intro h; exact absurd (Finset.mem_univ _) h
      let f : Mhat L := 1 - S
      have hf_id : f * f = f := by
        dsimp only [f]
        calc (1 - S) * (1 - S) = 1 - S - S + S * S := by noncomm_ring
          _ = 1 - S := by rw [hS_id]; abel
      have hfe : ∀ i : Fin k, f * e i = 0 ∧ e i * f = 0 := by
        intro i
        dsimp only [f]
        exact ⟨by rw [sub_mul, one_mul, (hSe i).1, sub_self],
               by rw [mul_sub, mul_one, (hSe i).2, sub_self]⟩
      let vk : Vert := eqv ⟨k, hk⟩
      rcases redHat_surjective L (eb (.idemp vk)) with ⟨x0, hx0⟩
      let y0 : Mhat L := f * x0 * f
      have hfy0 : f * y0 = y0 := by dsimp only [y0]; rw [← mul_assoc, ← mul_assoc, hf_id]
      have hy0f : y0 * f = y0 := by dsimp only [y0]; rw [mul_assoc, hf_id]
      have hred_y0 : redHat L y0 = eb (.idemp vk) := by
        dsimp only [y0, f, S]
        rw [map_mul, map_mul, map_sub, map_one, map_sum, hx0]
        have hsum_mul : (∑ i : Fin k, redHat L (e i)) * eb (.idemp vk) = 0 := by
          rw [Finset.sum_mul]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [he_red i, eb_idemp_mul_ne]
          intro heq
          have hinj := eqv.injective heq
          have : i.1 = k := congrArg Fin.val hinj
          omega
        have hmul_sum : eb (.idemp vk) * (∑ i : Fin k, redHat L (e i)) = 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [he_red i, eb_idemp_mul_ne]
          intro heq
          have hinj := eqv.injective heq
          have : k = i.1 := congrArg Fin.val hinj
          omega
        rw [sub_mul, one_mul, hsum_mul, sub_zero, mul_sub, mul_one, hmul_sum, sub_zero]
      have hid_y0 : redHat L y0 * redHat L y0 = redHat L y0 := by
        rw [hred_y0, eb_idemp_mul_self]
      rcases lift_idemp_in_corner L hf_id hfy0 hy0f hid_y0 with ⟨ek, hek_id, hfek, hekf, hek_red⟩
      let e' : Fin (k + 1) → Mhat L := Fin.snoc e ek
      refine ⟨e', ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa [e'] using hek_id
        · intro j; simpa [e'] using he_id j
      · intro i j hij
        revert hij
        refine Fin.lastCases ?_ ?_ i
        · refine Fin.lastCases (fun h => absurd rfl h) (fun j' _ => ?_) j
          simp only [e', Fin.snoc_last, Fin.snoc_castSucc]
          rw [← hekf, mul_assoc, (hfe j').1, mul_zero]
        · intro i'
          refine Fin.lastCases (fun _ => ?_) (fun j' hij' => ?_) j
          · simp only [e', Fin.snoc_last, Fin.snoc_castSucc]
            rw [← hfek, ← mul_assoc, (hfe i').2, zero_mul]
          · simp only [e', Fin.snoc_castSucc]
            exact he_orth i' j' (fun h => hij' (congrArg Fin.castSucc h))
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp only [e', Fin.snoc_last, hek_red, hred_y0]; rfl
        · intro j; simp only [e', Fin.snoc_castSucc]; exact he_red j
  rcases hind N (le_refl N) with ⟨e, he_id, he_orth, he_red⟩
  refine ⟨fun v => e (eqv.symm v),
    fun v => he_id _,
    fun v w hvw => he_orth _ _ (fun h => hvw (eqv.symm.injective h)),
    fun v => ?_⟩
  simpa using he_red (eqv.symm v)

-- Universal Corner Rank Lemma
lemma corner_basis_unique {e : Vert → Mhat L}
    (he_red : ∀ v, redHat L (e v) = eb (.idemp v))
    {a b : Vert} {d : ℕ} (g : Fin d → Mhat L)
    (hg_corner : ∀ i, e b * g i * e a = g i)
    (hg_basis : ∀ y : FanoAlg, eb (.idemp b) * y * eb (.idemp a) = y →
      ∃! c : Fin d → F2, y = ∑ i : Fin d, c i • redHat L (g i)) :
    ∀ x : Mhat L, e b * x * e a = x →
      ∃! c : Fin d → Rhat L, x = ∑ i : Fin d, c i • g i := by
  have huniq : ∀ c : Fin d → Rhat L, (∑ i : Fin d, c i • g i) = 0 → ∀ i, c i = 0 := by
    intro c hc i
    apply rhat_eq_zero_of_all_pow_dvd L
    have hall : ∀ k : ℕ, ∀ j : Fin d, ∃ y : Rhat L, c j = (piHat L) ^ k * y := by
      intro k
      induction k with
      | zero => intro j; exact ⟨c j, by simp⟩
      | succ k ih =>
        let r : Fin d → Rhat L := fun j => Classical.choose (ih j)
        have hr : ∀ j : Fin d, c j = (piHat L) ^ k * r j := fun j =>
          Classical.choose_spec (ih j)
        have hsum0 : (piHat L ^ k) • (∑ j : Fin d, r j • g j) = 0 := by
          rw [Finset.smul_sum]
          have : (∑ j : Fin d, (piHat L ^ k) • (r j • g j)) = ∑ j : Fin d, c j • g j :=
            Finset.sum_congr rfl fun j _ => by rw [← mul_smul, ← hr j]
          rw [this, hc]
        have hsum_r : (∑ j : Fin d, r j • g j) = 0 := mhat_pow_tf L k hsum0
        have hred0 : (0 : FanoAlg) = ∑ j : Fin d, resHat L (r j) • redHat L (g j) := by
          have := congrArg (redHat L) hsum_r
          rw [map_sum, map_zero] at this
          simpa [redHat_smul] using this.symm
        have h0_corner : eb (.idemp b) * (0 : FanoAlg) * eb (.idemp a) = 0 := by simp
        rcases hg_basis 0 h0_corner with ⟨c0, _, hc0_u⟩
        have hres_eq : (fun j => resHat L (r j)) = (fun _ => (0 : F2)) := by
          rw [hc0_u _ hred0, hc0_u (fun _ => 0) (by simp)]
        intro j
        have hres0 : resHat L (r j) = 0 := congrFun hres_eq j
        rcases (resHat_eq_zero_iff L (r j)).mp hres0 with ⟨s, hs⟩
        exact ⟨s, by rw [hr j, hs, ← mul_assoc, ← pow_succ]⟩
    exact fun k => hall k i
  intro x hx
  -- Existence by pi-adic recursion
  have hstep_ex : ∀ rem : Mhat L, e b * rem * e a = rem →
      ∃ (r : Fin d → Rhat L) (rem' : Mhat L),
        e b * rem' * e a = rem' ∧ rem - ∑ i : Fin d, r i • g i = piHat L • rem' := by
    intro rem hrem
    have hred_corner : eb (.idemp b) * redHat L rem * eb (.idemp a) = redHat L rem := by
      rw [← he_red b, ← he_red a, ← map_mul, ← map_mul, hrem]
    rcases (hg_basis (redHat L rem) hred_corner).exists with ⟨a0, ha0⟩
    let r : Fin d → Rhat L := fun i => Classical.choose (resHat_surjective L (a0 i))
    have hr : ∀ i, resHat L (r i) = a0 i := fun i =>
      Classical.choose_spec (resHat_surjective L (a0 i))
    have hred_diff : redHat L (rem - ∑ i : Fin d, r i • g i) = 0 := by
      rw [map_sub, map_sum, ha0]
      simp_rw [redHat_smul, hr]
      exact sub_self _
    rcases (redHat_eq_zero_iff L _).mp hred_diff with ⟨rem', hrem'⟩
    have hrem'_corner : e b * rem' * e a = rem' := by
      rw [← sub_eq_zero]
      apply mhat_pi_tf L
      rw [smul_sub, ← Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm, ← hrem',
        mul_sub, sub_mul, hrem, Finset.mul_sum, Finset.sum_mul]
      have hsum_c : (∑ i : Fin d, e b * (r i • g i) * e a) = ∑ i : Fin d, r i • g i :=
        Finset.sum_congr rfl fun i _ => by
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hg_corner i]
      rw [hsum_c, sub_self]
    exact ⟨r, rem', hrem'_corner, hrem'⟩
  -- Build the sequence of partial sums (c_seq k, rem k)
  let State := { p : (Fin d → Rhat L) × Mhat L // e b * p.2 * e a = p.2 }
  let nextState : ℕ → State → State := fun k st =>
    let r := Classical.choose (hstep_ex st.1.2 st.2)
    let rem' := Classical.choose (Classical.choose_spec (hstep_ex st.1.2 st.2))
    let hspec := Classical.choose_spec (Classical.choose_spec (hstep_ex st.1.2 st.2))
    ⟨(fun i => st.1.1 i + (piHat L ^ k) * r i, rem'), hspec.1⟩
  let seq : ℕ → State := fun k => Nat.rec ⟨(fun _ => 0, x), hx⟩ nextState k
  have hseq_eq : ∀ k : ℕ, x - ∑ i : Fin d, (seq k).1.1 i • g i = (piHat L ^ k) • (seq k).1.2 := by
    intro k
    induction k with
    | zero => simp [seq]
    | succ k ih =>
      let st := seq k
      let r := Classical.choose (hstep_ex st.1.2 st.2)
      let rem' := Classical.choose (Classical.choose_spec (hstep_ex st.1.2 st.2))
      have hspec := Classical.choose_spec (Classical.choose_spec (hstep_ex st.1.2 st.2))
      have hsum : (∑ i : Fin d, (st.1.1 i + (piHat L ^ k) * r i) • g i) =
          (∑ i : Fin d, st.1.1 i • g i) + (piHat L ^ k) • (∑ i : Fin d, r i • g i) := by
        simp_rw [add_smul, mul_smul]
        rw [Finset.sum_add_distrib, ← Finset.smul_sum]
      change x - ∑ i : Fin d, (st.1.1 i + (piHat L ^ k) * r i) • g i =
        (piHat L ^ (k + 1)) • rem'
      rw [hsum, ← sub_sub, ih, ← smul_sub, hspec.2, smul_smul, ← pow_succ]
  have hseq_step : ∀ i : Fin d, ∀ k : ℕ,
      ∃ y : Rhat L, (seq (k + 2)).1.1 i - (seq (k + 1)).1.1 i = (piHat L ^ (k + 1)) * y := by
    intro i k
    let st := seq (k + 1)
    let r := Classical.choose (hstep_ex st.1.2 st.2)
    refine ⟨r i, ?_⟩
    change (st.1.1 i + (piHat L ^ (k + 1)) * r i) - st.1.1 i = (piHat L ^ (k + 1)) * r i
    ring
  let c : Fin d → Rhat L := fun i =>
    Classical.choose (rhat_complete L (fun k => (seq (k + 1)).1.1 i) (hseq_step i))
  have hc_approx : ∀ (i : Fin d) (k : ℕ),
      ∃ y : Rhat L, c i - (seq (k + 1)).1.1 i = (piHat L ^ (k + 1)) * y := fun i =>
    Classical.choose_spec (rhat_complete L (fun k => (seq (k + 1)).1.1 i) (hseq_step i))
  have hcx : x = ∑ i : Fin d, c i • g i := by
    rw [← sub_eq_zero]
    apply mhat_eq_zero_of_all_pow_div L; intro k
    cases k with
    | zero => exact ⟨x - ∑ i : Fin d, c i • g i, by simp⟩
    | succ k =>
      let y : Fin d → Rhat L := fun i => Classical.choose (hc_approx i k)
      have hy : ∀ i : Fin d, c i - (seq (k + 1)).1.1 i = (piHat L ^ (k + 1)) * y i := fun i =>
        Classical.choose_spec (hc_approx i k)
      have hdiff : x - ∑ i : Fin d, c i • g i =
          (x - ∑ i : Fin d, (seq (k + 1)).1.1 i • g i) -
          ∑ i : Fin d, (c i - (seq (k + 1)).1.1 i) • g i := by
        simp_rw [sub_smul, Finset.sum_sub_distrib]; abel
      rw [hdiff, hseq_eq (k + 1)]
      have hsum_y : (∑ i : Fin d, (c i - (seq (k + 1)).1.1 i) • g i) =
          (piHat L ^ (k + 1)) • ∑ i : Fin d, y i • g i := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [hy i, mul_smul]
      rw [hsum_y, ← smul_sub]
      exact ⟨_, rfl⟩
  refine ⟨c, hcx, fun c' hc' => ?_⟩
  funext i
  have h0 : (∑ j : Fin d, (c' j - c j) • g j) = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, ← hc', ← hcx, sub_self]
  exact sub_eq_zero.mp (huniq (fun j => c' j - c j) h0 i)

-- ============================================================
-- Section 5: Fano-plane contradiction in K := FractionRing (Rhat L)
-- ============================================================

lemma fano_corner_coeff_zero {a b : Vert} {y : FanoAlg}
    (hy : eb (.idemp b) * y * eb (.idemp a) = y) {idx : BIdx}
    (hidx : tgt idx ≠ b ∨ src idx ≠ a) : y.coeff idx = 0 := by
  have h1 : (eb (.idemp b) * y * eb (.idemp a)).coeff idx =
      if tgt idx = b ∧ src idx = a then y.coeff idx else 0 := by
    rw [fano_mul_idemp_coeff]
    have hleft : ∀ z : FanoAlg, (eb (.idemp b) * z).coeff idx =
        if tgt idx = b then z.coeff idx else 0 := by
      intro z
      conv_lhs => rw [fanoAlg_eq_sum_eb z]
      rw [Finset.mul_sum, coeff_sum]
      have ht : ∀ d : BIdx, (eb (.idemp b) * (z.coeff d • eb d)).coeff idx =
          if d = idx ∧ tgt d = b then z.coeff d else 0 := by
        intro d
        rw [Algebra.mul_smul_comm, eb_idemp_mul]
        split_ifs with h1 h2 h3
        · rw [coeff_smul, eb_coeff, if_pos h2.1.symm, mul_one]
        · rw [coeff_smul, eb_coeff, if_neg (fun heq => h2 ⟨heq.symm, h1⟩), mul_zero]
        · exact absurd h3.2 h1
        · rw [smul_zero, coeff_zero]
      simp_rw [ht]
      by_cases hb : tgt idx = b
      · rw [if_pos hb, Finset.sum_eq_single idx]
        · simp [hb]
        · intro d _ hd; simp [hd]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hb]
        refine Finset.sum_eq_zero fun d _ => ?_
        split_ifs with h
        · exact absurd (h.1 ▸ h.2) hb
        · rfl
    rw [hleft]
    by_cases hb : tgt idx = b <;> by_cases ha : src idx = a <;> simp [hb, ha]
  rw [← hy, h1]
  split_ifs with h
  · rcases hidx with h1 | h2
    · exact absurd h.1 h1
    · exact absurd h.2 h2
  · rfl

lemma fano_corner_uw_zero (p : Pt) (l : Ln) (hdot : fanoDot l p = 0) (y : FanoAlg)
    (hy : eb (.idemp (.w l)) * y * eb (.idemp (.u p)) = y) : y = 0 := by
  apply FanoAlg.ext; intro idx
  rw [coeff_zero]
  cases idx with
  | idemp v =>
    apply fano_corner_coeff_zero hy
    by_cases hv : v = .w l
    · subst hv; exact Or.inr (by simp [src])
    · exact Or.inl (by simpa [tgt] using hv)
  | alpha _ => exact fano_corner_coeff_zero hy (Or.inr (by simp [src]))
  | beta _ => exact fano_corner_coeff_zero hy (Or.inl (by simp [tgt]))
  | gamma _ => exact fano_corner_coeff_zero hy (Or.inr (by simp [src]))
  | sm _ => exact fano_corner_coeff_zero hy (Or.inr (by simp [src]))
  | sw _ => exact fano_corner_coeff_zero hy (Or.inr (by simp [src]))
  | uw pl =>
    apply fano_corner_coeff_zero hy
    by_cases hp : pl.1.1 = p
    · by_cases hl : pl.1.2 = l
      · exfalso; apply pl.2; rw [hp, hl]; exact hdot
      · exact Or.inl (by simp [tgt, hl])
    · exact Or.inr (by simp [src, hp])

lemma fano_corner_sm_basis (y : FanoAlg)
    (hy : eb (.idemp .m) * y * eb (.idemp .s) = y) :
    ∃! c : Fin 3 → F2, y = ∑ i : Fin 3, c i • eb (.sm i) := by
  refine ⟨fun i => y.coeff (.sm i), ?_, ?_⟩
  · apply FanoAlg.ext; intro idx
    rw [coeff_sum]
    cases idx with
    | sm j =>
      rw [Finset.sum_eq_single j]
      · rw [coeff_smul, eb_coeff, if_pos rfl, mul_one]
      · intro i _ hi; rw [coeff_smul, eb_coeff, if_neg (by intro h; exact hi (BIdx.sm.inj h).symm),
          mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    | idemp v =>
      rw [fano_corner_coeff_zero hy (by
        by_cases hv : v = .m
        · subst hv; exact Or.inr (by simp [src])
        · exact Or.inl (by simpa [tgt] using hv))]
      symm; refine Finset.sum_eq_zero fun i _ => by rw [coeff_smul, eb_coeff]; simp
    | alpha _ =>
      rw [fano_corner_coeff_zero hy (Or.inl (by simp [tgt]))]
      symm; refine Finset.sum_eq_zero fun i _ => by rw [coeff_smul, eb_coeff]; simp
    | beta _ =>
      rw [fano_corner_coeff_zero hy (Or.inr (by simp [src]))]
      symm; refine Finset.sum_eq_zero fun i _ => by rw [coeff_smul, eb_coeff]; simp
    | gamma _ =>
      rw [fano_corner_coeff_zero hy (Or.inl (by simp [tgt]))]
      symm; refine Finset.sum_eq_zero fun i _ => by rw [coeff_smul, eb_coeff]; simp
    | uw _ =>
      rw [fano_corner_coeff_zero hy (Or.inl (by simp [tgt]))]
      symm; refine Finset.sum_eq_zero fun i _ => by rw [coeff_smul, eb_coeff]; simp
    | sw _ =>
      rw [fano_corner_coeff_zero hy (Or.inl (by simp [tgt]))]
      symm; refine Finset.sum_eq_zero fun i _ => by rw [coeff_smul, eb_coeff]; simp
  · intro c hc
    funext j
    rw [hc, coeff_sum, Finset.sum_eq_single j]
    · rw [coeff_smul, eb_coeff, if_pos rfl, mul_one]
    · intro i _ hi; rw [coeff_smul, eb_coeff, if_neg (by intro h; exact hi (BIdx.sm.inj h).symm),
        mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma fano_corner_sw_basis (l : Ln) (y : FanoAlg)
    (hy : eb (.idemp (.w l)) * y * eb (.idemp .s) = y) :
    ∃! c : Fin 1 → F2, y = ∑ _i : Fin 1, c _i • eb (.sw l) := by
  refine ⟨fun _ => y.coeff (.sw l), ?_, ?_⟩
  · apply FanoAlg.ext; intro idx
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, coeff_smul, eb_coeff]
    cases idx with
    | sw l' =>
      by_cases hl : l' = l
      · subst hl; simp
      · rw [if_neg (by intro h; exact hl (BIdx.sw.inj h)), mul_zero]
        exact fano_corner_coeff_zero hy (Or.inl (by simp [tgt, hl]))
    | idemp v =>
      rw [if_neg (by simp), mul_zero]
      exact fano_corner_coeff_zero hy (by
        by_cases hv : v = .w l
        · subst hv; exact Or.inr (by simp [src])
        · exact Or.inl (by simpa [tgt] using hv))
    | alpha _ =>
      rw [if_neg (by simp), mul_zero]
      exact fano_corner_coeff_zero hy (Or.inl (by simp [tgt]))
    | beta _ =>
      rw [if_neg (by simp), mul_zero]
      exact fano_corner_coeff_zero hy (Or.inl (by simp [tgt]))
    | gamma _ =>
      rw [if_neg (by simp), mul_zero]
      exact fano_corner_coeff_zero hy (Or.inr (by simp [src]))
    | sm _ =>
      rw [if_neg (by simp), mul_zero]
      exact fano_corner_coeff_zero hy (Or.inl (by simp [tgt]))
    | uw _ =>
      rw [if_neg (by simp), mul_zero]
      exact fano_corner_coeff_zero hy (Or.inr (by simp [src]))
  · intro c hc
    funext i
    fin_cases i
    have h0 := congrArg (fun a : FanoAlg => a.coeff (.sw l)) hc
    rw [Fin.sum_univ_one, coeff_smul, eb_coeff, if_pos rfl, mul_one] at h0
    exact h0.symm

-- Explicit Fano incidence realization contradiction over any CharZero Field K
lemma fano_realization_impossible {K : Type} [Field K] [CharZero K]
    (v : Pt → Fin 3 → K) (phi : Ln → Fin 3 → K)
    (hinc : ∀ (l : Ln) (p : Pt), (∑ i : Fin 3, phi l i * v p i = 0) ↔ fanoDot l p = 0) :
    False := by
  let dot : (Fin 3 → K) → (Fin 3 → K) → K := fun a b => ∑ i : Fin 3, a i * b i
  let p1 : Pt := ⟨![1, 0, 0], by intro h; have := congrFun h 0; simp at this⟩
  let p2 : Pt := ⟨![0, 1, 0], by intro h; have := congrFun h 1; simp at this⟩
  let p3 : Pt := ⟨![0, 0, 1], by intro h; have := congrFun h 2; simp at this⟩
  let p4 : Pt := ⟨![1, 1, 0], by intro h; have := congrFun h 0; simp at this⟩
  let p5 : Pt := ⟨![0, 1, 1], by intro h; have := congrFun h 1; simp at this⟩
  let p6 : Pt := ⟨![1, 0, 1], by intro h; have := congrFun h 0; simp at this⟩
  let p7 : Pt := ⟨![1, 1, 1], by intro h; have := congrFun h 0; simp at this⟩
  let l23 : Ln := ⟨![1, 0, 0], by intro h; have := congrFun h 0; simp at this⟩
  let l13 : Ln := ⟨![0, 1, 0], by intro h; have := congrFun h 1; simp at this⟩
  let l12 : Ln := ⟨![0, 0, 1], by intro h; have := congrFun h 2; simp at this⟩
  let l34 : Ln := ⟨![1, 1, 0], by intro h; have := congrFun h 0; simp at this⟩
  let l15 : Ln := ⟨![0, 1, 1], by intro h; have := congrFun h 1; simp at this⟩
  let l26 : Ln := ⟨![1, 0, 1], by intro h; have := congrFun h 0; simp at this⟩
  let l456 : Ln := ⟨![1, 1, 1], by intro h; have := congrFun h 0; simp at this⟩
  have hzero : ∀ (l : Ln) (p : Pt), fanoDot l p = 0 → dot (phi l) (v p) = 0 :=
    fun l p h => (hinc l p).mpr h
  have hnz : ∀ (l : Ln) (p : Pt), fanoDot l p ≠ 0 → dot (phi l) (v p) ≠ 0 :=
    fun l p h h0 => h ((hinc l p).mp h0)
  -- Invert the 3x3 incidence matrix on (l23, l13, l12) x (p1, p2, p3)
  have hx1_ne : dot (phi l23) (v p1) ≠ 0 := hnz l23 p1 (by dsimp [fanoDot, l23, p1]; decide)
  have hy2_ne : dot (phi l13) (v p2) ≠ 0 := hnz l13 p2 (by dsimp [fanoDot, l13, p2]; decide)
  have hz3_ne : dot (phi l12) (v p3) ≠ 0 := hnz l12 p3 (by dsimp [fanoDot, l12, p3]; decide)
  have h23_2 : dot (phi l23) (v p2) = 0 := hzero l23 p2 (by dsimp [fanoDot, l23, p2]; decide)
  have h23_3 : dot (phi l23) (v p3) = 0 := hzero l23 p3 (by dsimp [fanoDot, l23, p3]; decide)
  have h13_1 : dot (phi l13) (v p1) = 0 := hzero l13 p1 (by dsimp [fanoDot, l13, p1]; decide)
  have h13_3 : dot (phi l13) (v p3) = 0 := hzero l13 p3 (by dsimp [fanoDot, l13, p3]; decide)
  have h12_1 : dot (phi l12) (v p1) = 0 := hzero l12 p1 (by dsimp [fanoDot, l12, p1]; decide)
  have h12_2 : dot (phi l12) (v p2) = 0 := hzero l12 p2 (by dsimp [fanoDot, l12, p2]; decide)
  let d0 : K := dot (phi l23) (v p1)
  let d1 : K := dot (phi l13) (v p2)
  let d2 : K := dot (phi l12) (v p3)
  let Lmat : Matrix (Fin 3) (Fin 3) K := Matrix.of fun r c =>
    match r with
    | 0 => phi l23 c / d0
    | 1 => phi l13 c / d1
    | 2 => phi l12 c / d2
  let Vmat : Matrix (Fin 3) (Fin 3) K := Matrix.of fun r c =>
    match c with
    | 0 => v p1 r
    | 1 => v p2 r
    | 2 => v p3 r
  have hrow_dot : ∀ (u w : Fin 3 → K) (d : K),
      (∑ k : Fin 3, (u k / d) * w k) = dot u w / d := by
    intro u w d
    simp only [dot, Fin.sum_univ_three]; ring
  have hLV : Lmat * Vmat = 1 := by
    ext r c
    rw [Matrix.mul_apply]
    fin_cases r <;> fin_cases c
    · change ∑ k : Fin 3, (phi l23 k / d0) * v p1 k = 1
      rw [hrow_dot, div_self hx1_ne]
    · change ∑ k : Fin 3, (phi l23 k / d0) * v p2 k = 0
      rw [hrow_dot, h23_2, zero_div]
    · change ∑ k : Fin 3, (phi l23 k / d0) * v p3 k = 0
      rw [hrow_dot, h23_3, zero_div]
    · change ∑ k : Fin 3, (phi l13 k / d1) * v p1 k = 0
      rw [hrow_dot, h13_1, zero_div]
    · change ∑ k : Fin 3, (phi l13 k / d1) * v p2 k = 1
      rw [hrow_dot, div_self hy2_ne]
    · change ∑ k : Fin 3, (phi l13 k / d1) * v p3 k = 0
      rw [hrow_dot, h13_3, zero_div]
    · change ∑ k : Fin 3, (phi l12 k / d2) * v p1 k = 0
      rw [hrow_dot, h12_1, zero_div]
    · change ∑ k : Fin 3, (phi l12 k / d2) * v p2 k = 0
      rw [hrow_dot, h12_2, zero_div]
    · change ∑ k : Fin 3, (phi l12 k / d2) * v p3 k = 1
      rw [hrow_dot, div_self hz3_ne]
  have hdet : Lmat.det * Vmat.det = 1 := by
    rw [← Matrix.det_mul, hLV, Matrix.det_one]
  have hV_unit : IsUnit Vmat.det :=
    isUnit_iff_ne_zero.mpr (fun h => by rw [h, mul_zero] at hdet; exact zero_ne_one hdet)
  have hVL : Vmat * Lmat = 1 := by
    calc Vmat * Lmat
        = Vmat * Lmat * (Vmat * Vmat⁻¹) := by rw [Matrix.mul_nonsing_inv Vmat hV_unit, mul_one]
      _ = Vmat * (Lmat * Vmat) * Vmat⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Vmat * Vmat⁻¹ := by rw [hLV, mul_one]
      _ = 1 := Matrix.mul_nonsing_inv Vmat hV_unit
  have hcoords : ∀ (l : Ln) (p : Pt),
      dot (phi l) (v p) =
        (dot (phi l) (v p1) / dot (phi l23) (v p1)) * dot (phi l23) (v p) +
        (dot (phi l) (v p2) / dot (phi l13) (v p2)) * dot (phi l13) (v p) +
        (dot (phi l) (v p3) / dot (phi l12) (v p3)) * dot (phi l12) (v p) := by
    intro l p
    have hmul : ∀ c : Fin 3,
        ∑ k : Fin 3, Vmat c k * (∑ j : Fin 3, Lmat k j * v p j) = v p c := by
      intro c
      calc ∑ k : Fin 3, Vmat c k * (∑ j : Fin 3, Lmat k j * v p j)
          = ∑ j : Fin 3, (∑ k : Fin 3, Vmat c k * Lmat k j) * v p j := by
            simp only [Fin.sum_univ_three]; ring
        _ = ∑ j : Fin 3, (1 : Matrix (Fin 3) (Fin 3) K) c j * v p j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have h := congrFun (congrFun hVL c) j
            simpa [Matrix.mul_apply] using congrArg (· * v p j) h
        _ = v p c := by fin_cases c <;> simp [Matrix.one_apply]
    have hdot_eq : dot (phi l) (v p) =
        ∑ c : Fin 3, phi l c * (∑ k : Fin 3, Vmat c k * (∑ j : Fin 3, Lmat k j * v p j)) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hmul c]
    rw [hdot_eq]
    simp only [Fin.sum_univ_three, dot, Vmat, Lmat, Matrix.of_apply, d0, d1, d2]
    ring
  -- Coordinates of p4, p5, p6, p7
  let x4 := dot (phi l23) (v p4); let y4 := dot (phi l13) (v p4)
  let y5 := dot (phi l13) (v p5); let z5 := dot (phi l12) (v p5)
  let x6 := dot (phi l23) (v p6); let z6 := dot (phi l12) (v p6)
  let x7 := dot (phi l23) (v p7); let y7 := dot (phi l13) (v p7); let z7 := dot (phi l12) (v p7)
  have hy4_ne : y4 ≠ 0 := hnz l13 p4 (by dsimp [fanoDot, l13, p4]; decide)
  have hz4_eq : dot (phi l12) (v p4) = 0 := hzero l12 p4 (by dsimp [fanoDot, l12, p4]; decide)
  have hx5_eq : dot (phi l23) (v p5) = 0 := hzero l23 p5 (by dsimp [fanoDot, l23, p5]; decide)
  have hz5_ne : z5 ≠ 0 := hnz l12 p5 (by dsimp [fanoDot, l12, p5]; decide)
  have hx6_ne : x6 ≠ 0 := hnz l23 p6 (by dsimp [fanoDot, l23, p6]; decide)
  have hy6_eq : dot (phi l13) (v p6) = 0 := hzero l13 p6 (by dsimp [fanoDot, l13, p6]; decide)
  have hx7_ne : x7 ≠ 0 := hnz l23 p7 (by dsimp [fanoDot, l23, p7]; decide)
  have hy7_ne : y7 ≠ 0 := hnz l13 p7 (by dsimp [fanoDot, l13, p7]; decide)
  have hz7_ne : z7 ≠ 0 := hnz l12 p7 (by dsimp [fanoDot, l12, p7]; decide)
  -- Line l34: contains p3, p4, p7; misses p1, p2
  have hE1 : x4 * y7 = y4 * x7 := by
    let A34 := dot (phi l34) (v p1) / dot (phi l23) (v p1)
    let B34 := dot (phi l34) (v p2) / dot (phi l13) (v p2)
    have hA34 : A34 ≠ 0 := div_ne_zero (hnz l34 p1 (by dsimp [fanoDot, l34, p1]; decide)) hx1_ne
    have hC34 : dot (phi l34) (v p3) = 0 := hzero l34 p3 (by dsimp [fanoDot, l34, p3]; decide)
    have h4 : A34 * x4 + B34 * y4 = 0 := by
      have h := hcoords l34 p4
      rw [hzero l34 p4 (by dsimp [fanoDot, l34, p4]; decide), hC34, zero_div, zero_mul, add_zero]
        at h
      exact h.symm
    have h7 : A34 * x7 + B34 * y7 = 0 := by
      have h := hcoords l34 p7
      rw [hzero l34 p7 (by dsimp [fanoDot, l34, p7]; decide), hC34, zero_div, zero_mul, add_zero]
        at h
      exact h.symm
    have hprod : A34 * (x4 * y7 - y4 * x7) = 0 := by linear_combination y7 * h4 - y4 * h7
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hA34)
  -- Line l15: contains p1, p5, p7; misses p2, p3
  have hE2 : y5 * z7 = z5 * y7 := by
    let B15 := dot (phi l15) (v p2) / dot (phi l13) (v p2)
    let C15 := dot (phi l15) (v p3) / dot (phi l12) (v p3)
    have hB15 : B15 ≠ 0 := div_ne_zero (hnz l15 p2 (by dsimp [fanoDot, l15, p2]; decide)) hy2_ne
    have hA15 : dot (phi l15) (v p1) = 0 := hzero l15 p1 (by dsimp [fanoDot, l15, p1]; decide)
    have h5 : B15 * y5 + C15 * z5 = 0 := by
      have h := hcoords l15 p5
      rw [hzero l15 p5 (by dsimp [fanoDot, l15, p5]; decide), hA15, zero_div, zero_mul, zero_add]
        at h
      exact h.symm
    have h7 : B15 * y7 + C15 * z7 = 0 := by
      have h := hcoords l15 p7
      rw [hzero l15 p7 (by dsimp [fanoDot, l15, p7]; decide), hA15, zero_div, zero_mul, zero_add]
        at h
      exact h.symm
    have hprod : B15 * (y5 * z7 - z5 * y7) = 0 := by linear_combination z7 * h5 - z5 * h7
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hB15)
  -- Line l26: contains p2, p6, p7; misses p1, p3
  have hE3 : x6 * z7 = z6 * x7 := by
    let A26 := dot (phi l26) (v p1) / dot (phi l23) (v p1)
    let C26 := dot (phi l26) (v p3) / dot (phi l12) (v p3)
    have hA26 : A26 ≠ 0 := div_ne_zero (hnz l26 p1 (by dsimp [fanoDot, l26, p1]; decide)) hx1_ne
    have hB26 : dot (phi l26) (v p2) = 0 := hzero l26 p2 (by dsimp [fanoDot, l26, p2]; decide)
    have h6 : A26 * x6 + C26 * z6 = 0 := by
      have h := hcoords l26 p6
      rw [hzero l26 p6 (by dsimp [fanoDot, l26, p6]; decide), hB26, zero_div, zero_mul, add_zero]
        at h
      exact h.symm
    have h7 : A26 * x7 + C26 * z7 = 0 := by
      have h := hcoords l26 p7
      rw [hzero l26 p7 (by dsimp [fanoDot, l26, p7]; decide), hB26, zero_div, zero_mul, add_zero]
        at h
      exact h.symm
    have hprod : A26 * (x6 * z7 - z6 * x7) = 0 := by linear_combination z7 * h6 - z6 * h7
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hA26)
  -- Line l456: contains p4, p5, p6; misses p1, p2, p3
  let A := dot (phi l456) (v p1) / dot (phi l23) (v p1)
  let B := dot (phi l456) (v p2) / dot (phi l13) (v p2)
  let C := dot (phi l456) (v p3) / dot (phi l12) (v p3)
  have hA : A ≠ 0 := div_ne_zero (hnz l456 p1 (by dsimp [fanoDot, l456, p1]; decide)) hx1_ne
  have hE4 : A * x4 + B * y4 = 0 := by
    have h := hcoords l456 p4
    rw [hzero l456 p4 (by dsimp [fanoDot, l456, p4]; decide), hz4_eq, mul_zero, add_zero] at h
    exact h.symm
  have hE5 : B * y5 + C * z5 = 0 := by
    have h := hcoords l456 p5
    rw [hzero l456 p5 (by dsimp [fanoDot, l456, p5]; decide), hx5_eq, mul_zero, zero_add] at h
    exact h.symm
  have hE6 : A * x6 + C * z6 = 0 := by
    have h := hcoords l456 p6
    rw [hzero l456 p6 (by dsimp [fanoDot, l456, p6]; decide), hy6_eq, mul_zero, add_zero] at h
    exact h.symm
  have hcomb : A * (x4 * y5 * z6 + x6 * y4 * z5) = 0 := by
    linear_combination y5 * z6 * hE4 - y4 * z6 * hE5 + y4 * z5 * hE6
  have hsum0 : x4 * y5 * z6 + x6 * y4 * z5 = 0 := (mul_eq_zero.mp hcomb).resolve_left hA
  have htwo_prod : (2 : K) * x6 * y4 * z5 * x7 * y7 * z7 = 0 := by
    linear_combination
      x7 * y7 * z7 * hsum0 - y5 * z6 * x7 * z7 * hE1 - y4 * z6 * x7 * x7 * hE2 +
      y4 * z5 * y7 * x7 * hE3
  have h20 : (2 : K) = 0 := by
    have h1 := (mul_eq_zero.mp htwo_prod).resolve_right hz7_ne
    have h2 := (mul_eq_zero.mp h1).resolve_right hy7_ne
    have h3 := (mul_eq_zero.mp h2).resolve_right hx7_ne
    have h4 := (mul_eq_zero.mp h3).resolve_right hz5_ne
    have h5 := (mul_eq_zero.mp h4).resolve_right hy4_ne
    exact (mul_eq_zero.mp h5).resolve_right hx6_ne
  exact two_ne_zero h20

lemma liftData_impossible (L : LiftData) : False := by
  rcases exists_lifted_idemps L with ⟨e, he_id, _, he_red⟩
  -- Lift basis elements in corners
  have hlift_corner : ∀ (b a : Vert) (x : FanoAlg),
      eb (.idemp b) * x * eb (.idemp a) = x →
      ∃ y : Mhat L, e b * y * e a = y ∧ redHat L y = x := by
    intro b a x hx
    rcases redHat_surjective L x with ⟨y0, hy0⟩
    refine ⟨e b * y0 * e a, ?_, ?_⟩
    · rw [mul_assoc, mul_assoc, he_id a, ← mul_assoc, ← mul_assoc, he_id b]
    · rw [map_mul, map_mul, he_red b, he_red a, hy0, hx]
  have halpha_ex : ∀ p : Pt, ∃ y : Mhat L, e (.u p) * y * e .s = y ∧ redHat L y = eb (.alpha p) :=
    fun p => hlift_corner (.u p) .s (eb (.alpha p)) (by
      simp only [eb_idemp_mul, eb_mul_idemp, src, tgt, ↓reduceIte])
  have hbeta_ex : ∀ p : Pt, ∃ y : Mhat L, e .m * y * e (.u p) = y ∧ redHat L y = eb (.beta p) :=
    fun p => hlift_corner .m (.u p) (eb (.beta p)) (by
      simp only [eb_idemp_mul, eb_mul_idemp, src, tgt, ↓reduceIte])
  have hgamma_ex : ∀ l : Ln, ∃ y : Mhat L, e (.w l) * y * e .m = y ∧ redHat L y = eb (.gamma l) :=
    fun l => hlift_corner (.w l) .m (eb (.gamma l)) (by
      simp only [eb_idemp_mul, eb_mul_idemp, src, tgt, ↓reduceIte])
  have hsm_ex : ∀ i : Fin 3, ∃ y : Mhat L, e .m * y * e .s = y ∧ redHat L y = eb (.sm i) :=
    fun i => hlift_corner .m .s (eb (.sm i)) (by
      simp only [eb_idemp_mul, eb_mul_idemp, src, tgt, ↓reduceIte])
  have hsw_ex : ∀ l : Ln, ∃ y : Mhat L, e (.w l) * y * e .s = y ∧ redHat L y = eb (.sw l) :=
    fun l => hlift_corner (.w l) .s (eb (.sw l)) (by
      simp only [eb_idemp_mul, eb_mul_idemp, src, tgt, ↓reduceIte])
  let alphaH : Pt → Mhat L := fun p => Classical.choose (halpha_ex p)
  let betaH : Pt → Mhat L := fun p => Classical.choose (hbeta_ex p)
  let gammaH : Ln → Mhat L := fun l => Classical.choose (hgamma_ex l)
  let smH : Fin 3 → Mhat L := fun i => Classical.choose (hsm_ex i)
  let swH : Ln → Mhat L := fun l => Classical.choose (hsw_ex l)
  have halphaH : ∀ p, e (.u p) * alphaH p * e .s = alphaH p ∧ redHat L (alphaH p) = eb (.alpha p) :=
    fun p => Classical.choose_spec (halpha_ex p)
  have hbetaH : ∀ p, e .m * betaH p * e (.u p) = betaH p ∧ redHat L (betaH p) = eb (.beta p) :=
    fun p => Classical.choose_spec (hbeta_ex p)
  have hgammaH : ∀ l, e (.w l) * gammaH l * e .m = gammaH l ∧ redHat L (gammaH l) = eb (.gamma l) :=
    fun l => Classical.choose_spec (hgamma_ex l)
  have hsmH : ∀ i, e .m * smH i * e .s = smH i ∧ redHat L (smH i) = eb (.sm i) :=
    fun i => Classical.choose_spec (hsm_ex i)
  have hswH : ∀ l, e (.w l) * swH l * e .s = swH l ∧ redHat L (swH l) = eb (.sw l) :=
    fun l => Classical.choose_spec (hsw_ex l)
  -- Apply Corner Rank Lemma with d = 0: gammaH l * betaH p = 0 whenever fanoDot l p = 0
  have hgb_zero : ∀ (l : Ln) (p : Pt), fanoDot l p = 0 → gammaH l * betaH p = 0 := by
    intro l p hdot
    have hcorner : e (.w l) * (gammaH l * betaH p) * e (.u p) = gammaH l * betaH p := by
      have h1 := (hgammaH l).1
      have h2 := (hbetaH p).1
      calc e (.w l) * (gammaH l * betaH p) * e (.u p)
          = (e (.w l) * gammaH l) * (betaH p * e (.u p)) := by simp only [mul_assoc]
        _ = (e (.w l) * (e (.w l) * gammaH l * e .m)) *
            ((e .m * betaH p * e (.u p)) * e (.u p)) := by
            rw [h1, h2]
        _ = (e (.w l) * gammaH l * e .m) * (e .m * betaH p * e (.u p)) := by
            simp only [← mul_assoc, he_id (.w l)]
            simp only [mul_assoc, he_id (.u p)]
        _ = gammaH l * betaH p := by rw [h1, h2]
    have hbasis0 : ∀ y : FanoAlg, eb (.idemp (.w l)) * y * eb (.idemp (.u p)) = y →
        ∃! c : Fin 0 → F2, y = ∑ i : Fin 0, c i • redHat L (Fin.elim0 i) := by
      intro y hy
      refine ⟨Fin.elim0, ?_, fun c _ => funext fun i => Fin.elim0 i⟩
      simpa using fano_corner_uw_zero p l hdot y hy
    rcases (corner_basis_unique L he_red (a := .u p) (b := .w l) (d := 0) Fin.elim0
      (fun i => Fin.elim0 i) hbasis0 (gammaH l * betaH p) hcorner).exists with ⟨_, hc⟩
    simpa using hc
  -- Apply Corner Rank Lemma with d = 3: betaH p * alphaH p = ∑ i, vR p i • smH i
  have hsm_red : ∀ i : Fin 3, redHat L (smH i) = eb (.sm i) := fun i => (hsmH i).2
  have hsm_uniq := corner_basis_unique L he_red (a := .s) (b := .m) (d := 3) smH
    (fun i => (hsmH i).1)
    (fun y hy => by simp_rw [hsm_red]; exact fano_corner_sm_basis y hy)
  have hba_ex : ∀ p : Pt, ∃ c : Fin 3 → Rhat L, betaH p * alphaH p = ∑ i : Fin 3, c i • smH i := by
    intro p
    have hcorner : e .m * (betaH p * alphaH p) * e .s = betaH p * alphaH p := by
      have h1 := (hbetaH p).1; have h2 := (halphaH p).1
      calc e .m * (betaH p * alphaH p) * e .s
          = (e .m * (e .m * betaH p * e (.u p))) * ((e (.u p) * alphaH p * e .s) * e .s) := by
            rw [h1, h2]; simp only [mul_assoc]
        _ = (e .m * betaH p * e (.u p)) * (e (.u p) * alphaH p * e .s) := by
            simp only [← mul_assoc, he_id .m]
            simp only [mul_assoc, he_id .s]
        _ = betaH p * alphaH p := by rw [h1, h2]
    exact (hsm_uniq (betaH p * alphaH p) hcorner).exists
  let vR : Pt → Fin 3 → Rhat L := fun p => Classical.choose (hba_ex p)
  have hvR : ∀ p : Pt, betaH p * alphaH p = ∑ i : Fin 3, vR p i • smH i :=
    fun p => Classical.choose_spec (hba_ex p)
  -- Apply Corner Rank Lemma with d = 1: gammaH l * smH i = phiR l i • swH l
  have hsw_uniq : ∀ l : Ln, ∀ x : Mhat L, e (.w l) * x * e .s = x →
      ∃! c : Fin 1 → Rhat L, x = ∑ _i : Fin 1, c _i • swH l := fun l =>
    corner_basis_unique L he_red (a := .s) (b := .w l) (d := 1) (fun _ => swH l)
      (fun _ => (hswH l).1)
      (fun y hy => by rw [(hswH l).2]; exact fano_corner_sw_basis l y hy)
  have hgs_ex : ∀ (l : Ln) (i : Fin 3), ∃ r : Rhat L, gammaH l * smH i = r • swH l := by
    intro l i
    have hcorner : e (.w l) * (gammaH l * smH i) * e .s = gammaH l * smH i := by
      have h1 := (hgammaH l).1; have h2 := (hsmH i).1
      calc e (.w l) * (gammaH l * smH i) * e .s
          = (e (.w l) * (e (.w l) * gammaH l * e .m)) * ((e .m * smH i * e .s) * e .s) := by
            rw [h1, h2]; simp only [mul_assoc]
        _ = (e (.w l) * gammaH l * e .m) * (e .m * smH i * e .s) := by
            simp only [← mul_assoc, he_id (.w l)]
            simp only [mul_assoc, he_id .s]
        _ = gammaH l * smH i := by rw [h1, h2]
    rcases (hsw_uniq l (gammaH l * smH i) hcorner).exists with ⟨c, hc⟩
    rw [Fin.sum_univ_one] at hc
    exact ⟨c 0, hc⟩
  let phiR : Ln → Fin 3 → Rhat L := fun l i => Classical.choose (hgs_ex l i)
  have hphiR : ∀ (l : Ln) (i : Fin 3), gammaH l * smH i = phiR l i • swH l :=
    fun l i => Classical.choose_spec (hgs_ex l i)
  -- Associativity of gammaH l * betaH p * alphaH p gives exact Fano incidence in Rhat L
  have hincR : ∀ (l : Ln) (p : Pt), (∑ i : Fin 3, phiR l i * vR p i = 0) ↔ fanoDot l p = 0 := by
    intro l p
    have hprod : gammaH l * (betaH p * alphaH p) = (∑ i : Fin 3, phiR l i * vR p i) • swH l := by
      rw [hvR p, Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.mul_smul_comm, hphiR l i, smul_smul, mul_comm]
    constructor
    · intro hsum0
      by_contra hdot_ne
      have hred_lhs : redHat L (gammaH l * (betaH p * alphaH p)) = eb (.sw l) := by
        rw [← mul_assoc, map_mul, map_mul, (hgammaH l).2, (hbetaH p).2, (halphaH p).2,
          eb_mul_eb]
        change (if h : fanoDot l p ≠ 0 then eb (.uw ⟨(p, l), h⟩) else 0) * eb (.alpha p) =
          eb (.sw l)
        rw [dif_pos hdot_ne, eb_mul_eb]
        change (if p = p then eb (.sw l) else 0) = eb (.sw l)
        simp
      rw [hprod, hsum0, zero_smul, map_zero] at hred_lhs
      have hc := congrArg (fun a : FanoAlg => a.coeff (.sw l)) hred_lhs
      rw [coeff_zero, eb_coeff, if_pos rfl] at hc
      exact zero_ne_one hc
    · intro hdot0
      rw [← mul_assoc, hgb_zero l p hdot0, zero_mul] at hprod
      have h0_corner : e (.w l) * (0 : Mhat L) * e .s = 0 := by simp
      rcases hsw_uniq l 0 h0_corner with ⟨c0, _, hc0_u⟩
      have heq : (fun _ : Fin 1 => ∑ i : Fin 3, phiR l i * vR p i) =
          (fun _ : Fin 1 => (0 : Rhat L)) := by
        have h1 : (fun _ : Fin 1 => ∑ i : Fin 3, phiR l i * vR p i) = c0 :=
          hc0_u (fun _ : Fin 1 => ∑ i : Fin 3, phiR l i * vR p i)
            (by dsimp only; rw [Fin.sum_univ_one]; exact hprod)
        have h2 : (fun _ : Fin 1 => (0 : Rhat L)) = c0 :=
          hc0_u (fun _ : Fin 1 => (0 : Rhat L)) (by simp)
        exact h1.trans h2.symm
      exact congrFun heq 0
  -- Push into K := FractionRing (Rhat L)
  let K := FractionRing (Rhat L)
  have hinj : Function.Injective (algebraMap (Rhat L) K) :=
    IsFractionRing.injective (Rhat L) K
  let : CharZero K := charZero_of_injective_algebraMap hinj
  apply fano_realization_impossible (K := K)
    (fun p i => algebraMap (Rhat L) K (vR p i))
    (fun l i => algebraMap (Rhat L) K (phiR l i))
  intro l p
  rw [← hincR l p]
  have hmap : (∑ i : Fin 3, algebraMap (Rhat L) K (phiR l i) * algebraMap (Rhat L) K (vR p i)) =
      algebraMap (Rhat L) K (∑ i : Fin 3, phiR l i * vR p i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_mul _ _ _).symm
  rw [hmap]
  exact ⟨fun h => hinj (h.trans (map_zero _).symm), fun h => by rw [h, map_zero]⟩

end Completion

lemma fanoDG_not_liftable : ¬ HasCharZeroLift F2 fanoDG := by
  intro hLift
  obtain ⟨L⟩ := liftData_of_hasCharZeroLift hLift
  exact liftData_impossible L

end

end MO419885

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_419885.main) := by
  intro h
  exact MO419885.fanoDG_not_liftable
    (h (ZMod 2) MO419885.fanoDG (inferInstance : FiniteDimensional (ZMod 2) MO419885.FanoAlg)
      MO419885.fanoDG_smooth)
