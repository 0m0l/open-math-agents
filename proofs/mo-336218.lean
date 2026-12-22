import OMAStatements.S_mo_336218
import Mathlib.RingTheory.Invariant.Profinite

/-
Crux. For each universe u, let k = ULift.{u} (ZMod 2), R = WittVector 2 k,
K = Frac(R), and L = AlgebraicClosure K. There exists a K-algebra automorphism σ of L
such that for every x : L integral over R there exist m : ℕ and y : L with 0 < m,
y integral over R, and (σ x - x ^ 2) ^ m = 2 * y, and such that for every n : ℕ
and z : L satisfying z ^ (2 ^ n) = 1, σ z = z.
-/

open scoped Padic NNReal
open OMA.S_mo_336218
open WeierstrassCurve

namespace Mo336218

universe u

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
private abbrev F2 := ULift.{u} (ZMod 2)
private abbrev W2 := WittVector 2 F2

private abbrev L2 := AlgebraicClosure (WittFraction 2 F2)
noncomputable local instance : DecidableEq (AlgebraicClosure (WittFraction 2 F2)) :=
  Classical.decEq _

private noncomputable def exampleCurve : WeierstrassCurve W2 := ⟨1, -4, 0, -1, 0⟩
private noncomputable abbrev C2 := (exampleCurve.baseChange L2).toAffine
private noncomputable abbrev E2 := (exampleCurve.map (WittVector.constantCoeff (p := 2) (R := F2))).toAffine

private noncomputable def wittDown : W2 ≃+* WittVector 2 (ZMod 2) where
  __ := WittVector.map (p := 2) (ULift.ringEquiv : F2 ≃+* ZMod 2).toRingHom
  invFun := WittVector.map (p := 2) (ULift.ringEquiv : F2 ≃+* ZMod 2).symm.toRingHom
  left_inv x := by ext n; rfl
  right_inv x := by ext n; rfl

private noncomputable def wittPadic : W2 ≃+* ℤ_[2] := wittDown.trans (WittVector.equiv 2)

private noncomputable def fractionPadic : WittFraction 2 F2 ≃+* ℚ_[2] :=
  IsFractionRing.ringEquivOfRingEquiv wittPadic

local instance : CharZero L2 := by
  letI : CharZero (WittFraction 2 F2) := fractionPadic.toRingHom.charZero
  exact (RingHom.charZero_iff (algebraMap (WittFraction 2 F2) L2).injective).mp inferInstance

private noncomputable def residualCurve : WeierstrassCurve F2 := ⟨1, 0, 0, 1, 0⟩

private theorem residual_eq : exampleCurve.map (WittVector.constantCoeff (p := 2) (R := F2)) =
    residualCurve := by
  let f := WittVector.constantCoeff (p := 2) (R := F2)
  change WeierstrassCurve.mk (f 1) (f (-4)) (f 0) (f (-1)) (f 0) = _
  simp only [map_one, map_neg, map_ofNat, map_zero]
  rfl

private instance : exampleCurve.IsElliptic := by
  constructor
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  change WittVector.constantCoeff exampleCurve.Δ ≠ (0 : F2)
  rw [← WeierstrassCurve.map_Δ, residual_eq]
  decide

private theorem special_equation (x y : F2) : E2.Equation x y ↔
    y ^ 2 + x * y = x ^ 3 + x := by
  change (exampleCurve.map _).toAffine.Equation x y ↔ _
  rw [residual_eq, Affine.equation_iff]
  simp [residualCurve]

private theorem special_card : Nat.card E2.Point = 4 := by
  let e : {xy : F2 × F2 // E2.Equation xy.1 xy.2} ≃
      {xy : F2 × F2 // xy.2 ^ 2 + xy.1 * xy.2 = xy.1 ^ 3 + xy.1} :=
    Equiv.subtypeEquivProp (funext fun xy => propext (special_equation xy.1 xy.2))
  rw [Nat.card_congr (E2.pointEquiv.trans e.optionCongr)]
  rw [Nat.card_eq_fintype_card]
  decide

private theorem generic_equation (x y : L2) : C2.Equation x y ↔
    y ^ 2 + x * y = x ^ 3 - 4 * x ^ 2 - x := by
  rw [Affine.equation_iff]
  have hl : y ^ 2 + (algebraMap W2 L2 1) * x * y + (algebraMap W2 L2 0) * y =
      y ^ 2 + x * y := by simp
  change _ + _ * y = _ + _ * x ^ 2 + _ * x + _ ↔ _
  simp only [exampleCurve, baseChange, map, toAffine, map_one, map_zero, map_neg, map_ofNat]
  constructor <;> intro h <;> linear_combination h

private theorem generic_negY (x y : L2) : C2.negY x y = -y - x := by
  simp [Affine.negY, exampleCurve]

private theorem generic_point (x : L2) (hx : x = 0 ∨ x = 4 ∨ x = -(1 / 4)) :
    C2.Nonsingular x (-x / 2) := by
  haveI : C2.IsElliptic := (inferInstance : (exampleCurve.map (algebraMap W2 L2)).IsElliptic)
  apply Affine.equation_iff_nonsingular.mp
  rw [generic_equation]
  rcases hx with rfl | rfl | rfl <;> norm_num

private theorem coords_two_torsion {x y : L2} {h : C2.Nonsingular x y}
    (ht : 2 • (Affine.Point.some x y h) = 0) :
    y = -x / 2 ∧ (x = 0 ∨ x = 4 ∨ x = -(1 / 4)) := by
  have heq : (Affine.Point.some x y h) = -Affine.Point.some x y h := by
    rw [two_nsmul, add_eq_zero_iff_eq_neg] at ht
    exact ht
  rw [Affine.Point.neg_some] at heq
  have hy : y = -y - x := by
    simpa only [Affine.Point.some.injEq, true_and, generic_negY] using heq
  have hy' : y = -x / 2 := by linear_combination (1 / 2 : L2) * hy
  have hx' := (generic_equation x y).1 h.1
  rw [hy'] at hx'
  have prod : x * (x - 4) * (x + 1 / 4) = 0 := by
    linear_combination -hx'
  exact ⟨hy', by
    rcases mul_eq_zero.mp prod with h' | h'
    · rcases mul_eq_zero.mp h' with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl (sub_eq_zero.mp h'))
    · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h'))⟩

private noncomputable def pointTwo (x : L2) (hx : x = 0 ∨ x = 4 ∨ x = -(1 / 4)) :
    torsionPoints C2.Point 2 := by
  let h := generic_point x hx
  refine ⟨.some x (-x / 2) h, ?_⟩
  change 2 • (Affine.Point.some x (-x / 2) h) = 0
  rw [two_nsmul]
  exact Affine.Point.add_self_of_Y_eq (by rw [generic_negY]; ring)

private noncomputable def enumerateTwo : Fin 4 → torsionPoints C2.Point 2 :=
  ![0, pointTwo 0 (Or.inl rfl), pointTwo 4 (Or.inr (Or.inl rfl)),
    pointTwo (-(1 / 4)) (Or.inr (Or.inr rfl))]

private theorem enumerateTwo_bijective : Function.Bijective enumerateTwo := by
  constructor
  · intro i j hij
    have h := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> simp [enumerateTwo, pointTwo, Affine.Point.zero_def] at h ⊢ <;>
      norm_num at h
  · intro P
    rcases P with ⟨P, hp⟩
    change 2 • P = 0 at hp
    cases P with
    | zero => exact ⟨0, rfl⟩
    | some x y h =>
      obtain ⟨rfl, hx⟩ := coords_two_torsion hp
      rcases hx with rfl | rfl | rfl
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩

private noncomputable def basisTwo : (Fin 2 → ZMod 2) ≃+ torsionPoints C2.Point 2 := by
  let e := Equiv.ofBijective enumerateTwo enumerateTwo_bijective
  letI : Finite (torsionPoints C2.Point 2) := Finite.of_equiv _ e
  letI : Module (ZMod 2) (torsionPoints C2.Point 2) :=
    AddCommGroup.zmodModule (fun x => Subtype.ext x.property)
  have h := Nat.card_congr e
  rw [Nat.card_fin, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod] at h
  have hd : Module.finrank (ZMod 2) (torsionPoints C2.Point 2) = 2 :=
    (Nat.pow_right_injective (by decide : 1 < 2)) (h.symm.trans (by decide : 4 = 2 ^ 2))
  exact (Module.finBasisOfFinrankEq (ZMod 2) (torsionPoints C2.Point 2) hd).equivFun.symm.toAddEquiv

private theorem actionTwo
    (σ : L2 ≃ₐ[WittFraction 2 F2] L2) (P : torsionPoints C2.Point 2) :
    torsionAction 2 (Affine.Point.map (W' := exampleCurve.toAffine) σ.toAlgHom) P = P := by
  obtain ⟨i, rfl⟩ := enumerateTwo_bijective.surjective P
  apply Subtype.ext
  fin_cases i <;>
    simp [enumerateTwo, pointTwo, torsionAction, Affine.Point.map_some, map_ofNat]

private theorem traceTwo (σ : L2 ≃ₐ[WittFraction 2 F2] L2) :
    torsionTrace 2 (Affine.Point.map (W' := exampleCurve.toAffine) σ.toAlgHom) basisTwo = 0 := by
  simp [torsionTrace, Matrix.trace, Matrix.diag, actionTwo, Fin.sum_univ_two]
  decide

private abbrev PadicBaseRing := ℤ_[2]
private abbrev PadicBase := ℚ_[2]
private abbrev PadicClosure := PadicAlgCl 2
private noncomputable abbrev PadicIntegersClosure := integralClosure PadicBaseRing PadicClosure

open Polynomial in
private theorem integral_iff_norm (x : PadicClosure) : _root_.IsIntegral PadicBaseRing x ↔ ‖x‖ ≤ 1 := by
  have hK (a : PadicBase) : ‖a‖ ≤ 1 ↔ ∃ b : PadicBaseRing, algebraMap PadicBaseRing PadicBase b = a :=
    ⟨fun h => ⟨⟨a, h⟩, rfl⟩, by rintro ⟨b, rfl⟩; exact b.property⟩
  constructor
  · rintro ⟨f, hf, hx⟩
    let g := f.map (algebraMap PadicBaseRing PadicBase)
    have hg : g.Monic := hf.map _
    have hx' : aeval x g = 0 := by
      change aeval x (f.map (algebraMap PadicBaseRing PadicBase)) = 0
      rw [aeval_map_algebraMap PadicBase]
      exact hx
    have hcoeff (n : ℕ) : ‖g.coeff n‖ ≤ 1 := by
      change ‖(f.map (algebraMap PadicBaseRing PadicBase)).coeff n‖ ≤ 1
      rw [coeff_map]
      exact (hK _).2 ⟨_, rfl⟩
    exact (norm_root_le_spectralValue
      (f := spectralAlgNorm PadicBase PadicClosure) (spectralAlgNorm_isPowMul)
      (PadicAlgCl.isNonarchimedean 2) hg hx').trans
      ((spectralValue_le_one_iff hg).2 hcoeff)
  · intro hx
    let g := minpoly PadicBase x
    have hg : g.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
    have hxg : spectralValue g ≤ 1 := hx
    choose c hc using fun n => (hK _).1 ((spectralValue_le_one_iff hg).1 hxg n)
    let f : PadicBaseRing[X] := ∑ n ∈ g.support, C (c n) * X ^ n
    have hf : f.map (algebraMap PadicBaseRing PadicBase) = g := by
      simp only [f, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, hc]
      simpa only [Polynomial.sum] using g.sum_C_mul_X_pow_eq
    refine ⟨f, ?_, ?_⟩
    · exact Polynomial.monic_of_injective (IsFractionRing.injective PadicBaseRing PadicBase) (hf.symm ▸ hg)
    · change aeval x f = 0
      rw [← aeval_map_algebraMap PadicBase, hf]
      exact minpoly.aeval PadicBase x

private theorem norm_two : ‖(2 : PadicClosure)‖ = 1 / 2 := by
  simpa using congrArg (fun a : ℝ≥0 => (a : ℝ)) (PadicAlgCl.valuation_p 2)

private theorem divides_pow_of_norm_lt_one (x : PadicClosure) (hx : ‖x‖ < 1) :
    ∃ m : ℕ, 0 < m ∧ ∃ y : PadicClosure, _root_.IsIntegral PadicBaseRing y ∧ x ^ m = (2 : PadicClosure) * y := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hx
  refine ⟨n + 1, Nat.succ_pos _, x ^ (n + 1) / 2, (integral_iff_norm _).2 ?_, ?_⟩
  · rw [norm_div, norm_pow, norm_two, div_le_one (by norm_num : (0 : ℝ) < 1 / 2)]
    calc
      ‖x‖ ^ (n + 1) ≤ ‖x‖ ^ n := by
        rw [pow_succ]
        exact mul_le_of_le_one_right (by positivity) hx.le
      _ ≤ 1 / 2 := hn.le
  · field_simp

private theorem norm_eq_zpow (x : PadicBase) (hx : x ≠ 0) :
    ∃ z : ℤ, ‖x‖ = (2 : ℝ) ^ z := by
  exact ⟨-Padic.valuation x, by simpa using (Padic.norm_eq_zpow_neg_valuation hx)⟩

private theorem padic_norm_max {x y : PadicClosure} (h : ‖x‖ ≠ ‖y‖) :
    ‖x + y‖ = max ‖x‖ ‖y‖ :=
  IsNonarchimedean.add_eq_max_of_ne' _ (PadicAlgCl.isNonarchimedean 2)
    (fun a => (norm_neg a).symm) h

private theorem padic_norm_of_int (a : PadicBaseRing) :
    ‖algebraMap PadicBaseRing PadicClosure a‖ = ‖(a : PadicBase)‖ := by
  rw [IsScalarTower.algebraMap_apply PadicBaseRing PadicBase PadicClosure]
  exact PadicAlgCl.norm_extends 2 _

private theorem quadratic_decomposition (ζ x : PadicClosure)
    (hx : x ∈ IntermediateField.adjoin PadicBase {ζ}) :
    ∃ a ∈ IntermediateField.adjoin PadicBase {ζ ^ 2},
      ∃ b ∈ IntermediateField.adjoin PadicBase {ζ ^ 2},
        x = a + b * (ζ - 1) := by
  let F := IntermediateField.adjoin PadicBase ({ζ ^ 2} : Set PadicClosure)
  have hζ : ζ ^ 2 ∈ F := IntermediateField.subset_adjoin _ _ rfl
  change x ∈ (IntermediateField.adjoin PadicBase {ζ}).toSubalgebra at hx
  rw [IntermediateField.adjoin_toSubalgebra] at hx
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    rw [Set.mem_singleton_iff.mp hz]
    exact ⟨1, F.one_mem, 1, F.one_mem, by ring⟩
  | algebraMap c =>
    exact ⟨_, F.algebraMap_mem c, 0, F.zero_mem, by ring⟩
  | add _ _ _ _ ih ih' =>
    obtain ⟨a, ha, b, hb, rfl⟩ := ih
    obtain ⟨c, hc, d, hd, rfl⟩ := ih'
    exact ⟨a + c, F.add_mem ha hc, b + d, F.add_mem hb hd, by ring⟩
  | mul _ _ _ _ ih ih' =>
    obtain ⟨a, ha, b, hb, rfl⟩ := ih
    obtain ⟨c, hc, d, hd, rfl⟩ := ih'
    refine ⟨a * c + b * d * (ζ ^ 2 - 1), F.add_mem (F.mul_mem ha hc)
      (F.mul_mem (F.mul_mem hb hd) (F.sub_mem hζ F.one_mem)),
      a * d + b * c - 2 * (b * d), F.sub_mem (F.add_mem (F.mul_mem ha hd)
      (F.mul_mem hb hc)) (F.mul_mem (F.natCast_mem 2) (F.mul_mem hb hd)), ?_⟩
    ring

private theorem combine_norms (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (a b : PadicClosure)
    (ha : a ≠ 0 → ∃ m : ℤ, ‖a‖ = r ^ (2 * m))
    (hb : b ≠ 0 → ∃ n : ℤ, ‖b‖ = r ^ (2 * n + 1)) :
    ‖a + b‖ = max ‖a‖ ‖b‖ ∧
    (a + b ≠ 0 → ∃ j : ℤ, ‖a + b‖ = r ^ j) ∧
    (‖a + b‖ ≤ 1 → ‖a‖ ≤ 1 ∧ ‖b‖ < 1) := by
  have hmax : ‖a + b‖ = max ‖a‖ ‖b‖ := by
    by_cases ha' : a = 0
    · simp [ha', norm_nonneg]
    by_cases hb' : b = 0
    · simp [hb', norm_nonneg]
    obtain ⟨m, hm⟩ := ha ha'
    obtain ⟨n, hn⟩ := hb hb'
    apply padic_norm_max
    rw [hm, hn]
    intro he
    have hp := (zpow_right_inj₀ hr0 hr1.ne).mp he
    omega
  refine ⟨hmax, ?_, ?_⟩
  · intro h
    rw [hmax]
    rcases le_total ‖a‖ ‖b‖ with hle | hle
    · rw [max_eq_right hle]
      have hb' : b ≠ 0 := by
        intro he
        have ha' : a = 0 := norm_eq_zero.mp (le_antisymm (by simpa [he] using hle) (norm_nonneg _))
        exact h (by simp [he, ha'])
      obtain ⟨n, hn⟩ := hb hb'
      exact ⟨2 * n + 1, hn⟩
    · rw [max_eq_left hle]
      have ha' : a ≠ 0 := by
        intro he
        have hb' : b = 0 := norm_eq_zero.mp (le_antisymm (by simpa [he] using hle) (norm_nonneg _))
        exact h (by simp [he, hb'])
      obtain ⟨m, hm⟩ := ha ha'
      exact ⟨2 * m, hm⟩
  · rw [hmax, max_le_iff]
    intro h
    refine ⟨h.1, ?_⟩
    by_cases hb' : b = 0
    · simp [hb']
    obtain ⟨n, hn⟩ := hb hb'
    have hs := zpow_right_strictAnti₀ hr0 hr1
    have hn' : (0 : ℤ) ≤ 2 * n + 1 := hs.le_iff_ge.mp (by simpa [hn] using h.2)
    rw [hn]
    simpa using hs (show 0 < 2 * n + 1 by omega)

/-- At each cyclotomic level, nonzero norms are integral powers of the norm of
the primitive root minus one. Integral elements reduce to elements of the base ring. -/
private theorem cyclotomic_invariant (n : ℕ) (ζ : PadicClosure)
    (hζ : IsPrimitiveRoot ζ (2 ^ (n + 1))) :
    1 / 2 ≤ ‖ζ - 1‖ ∧ ‖ζ - 1‖ < 1 ∧
    ∀ x ∈ IntermediateField.adjoin PadicBase {ζ},
      (x ≠ 0 → ∃ m : ℤ, ‖x‖ = ‖ζ - 1‖ ^ m) ∧
      (‖x‖ ≤ 1 → ∃ a : PadicBaseRing, ‖x - algebraMap PadicBaseRing PadicClosure a‖ < 1) := by
  induction n generalizing ζ with
  | zero =>
    have hζ' : IsPrimitiveRoot ζ 2 := by simpa using hζ
    have he : ζ = -1 := (sq_eq_one_iff.mp hζ'.pow_eq_one).resolve_left (hζ'.ne_one (by decide))
    have hnorm : ‖ζ - 1‖ = 1 / 2 := by
      rw [he, show (-1 : PadicClosure) - 1 = -2 by ring, norm_neg, norm_two]
    refine ⟨hnorm.ge, hnorm.trans_lt (by norm_num), ?_⟩
    intro x hx
    have hle : IntermediateField.adjoin PadicBase ({ζ} : Set PadicClosure) ≤ ⊥ :=
      IntermediateField.adjoin_le_iff.mpr (fun y hy => by
        rw [Set.mem_singleton_iff.mp hy, he]
        exact (⊥ : IntermediateField PadicBase PadicClosure).neg_mem (one_mem _))
    obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.mp (hle hx)
    refine ⟨?_, ?_⟩
    · intro hy
      obtain ⟨m, hm⟩ := norm_eq_zpow y (fun e => hy (by simp [e]))
      refine ⟨-m, ?_⟩
      change ‖(y : PadicClosure)‖ = _
      rw [PadicAlgCl.norm_extends, hm, hnorm, one_div, inv_zpow, zpow_neg, inv_inv]
    · intro hy
      change ‖(y : PadicClosure)‖ ≤ 1 at hy
      rw [PadicAlgCl.norm_extends] at hy
      exact ⟨⟨y, hy⟩, by change ‖(y : PadicClosure) - (y : PadicClosure)‖ < 1; simp⟩
  | succ n ih =>
    have hζ' : IsPrimitiveRoot (ζ ^ 2) (2 ^ (n + 1)) :=
      hζ.pow (by positivity) (by rw [pow_succ, mul_comm])
    obtain ⟨hprev, hprev', hfield⟩ := ih (ζ ^ 2) hζ'
    have hfactor : ζ ^ 2 - 1 = (ζ - 1) * ((ζ - 1) + 2) := by ring
    have hhalf : (1 / 2 : ℝ) < ‖ζ - 1‖ := by
      by_contra! h
      have h' := (PadicAlgCl.isNonarchimedean 2) (ζ - 1) 2
      rw [norm_two, max_eq_right h] at h'
      rw [hfactor, norm_mul] at hprev
      have hh := mul_le_mul h h' (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      norm_num at hh
      linarith
    have hsquare : ‖ζ ^ 2 - 1‖ = ‖ζ - 1‖ ^ 2 := by
      rw [hfactor, norm_mul, padic_norm_max (by rw [norm_two]; exact hhalf.ne'),
        norm_two, max_eq_left hhalf.le, pow_two]
    have hlt : ‖ζ - 1‖ < 1 := by
      rw [hsquare] at hprev'
      nlinarith
    have hpos : 0 < ‖ζ - 1‖ := by linarith
    refine ⟨hhalf.le, hlt, ?_⟩
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := quadratic_decomposition ζ x hx
    have hn (x : PadicClosure) (hx : x ∈ IntermediateField.adjoin PadicBase {ζ ^ 2})
        (hx0 : x ≠ 0) : ∃ m : ℤ, ‖x‖ = ‖ζ - 1‖ ^ (2 * m) := by
      obtain ⟨m, hm⟩ := (hfield x hx).1 hx0
      refine ⟨m, ?_⟩
      rw [hm, hsquare, zpow_mul]
      norm_num
    have hb' : b * (ζ - 1) ≠ 0 → ∃ m : ℤ, ‖b * (ζ - 1)‖ = ‖ζ - 1‖ ^ (2 * m + 1) := by
      intro hh
      obtain ⟨m, hm⟩ := hn b hb (fun e => hh (by simp [e]))
      exact ⟨m, by rw [norm_mul, hm, zpow_add₀ hpos.ne', zpow_one]⟩
    obtain ⟨_, hv, hi⟩ := combine_norms _ hpos hlt a (b * (ζ - 1)) (hn a ha) hb'
    refine ⟨hv, fun h => ?_⟩
    obtain ⟨ha', hb''⟩ := hi h
    obtain ⟨c, hc⟩ := (hfield a ha).2 ha'
    refine ⟨c, ?_⟩
    rw [show a + b * (ζ - 1) - algebraMap PadicBaseRing PadicClosure c =
      (a - algebraMap PadicBaseRing PadicClosure c) + b * (ζ - 1) by ring]
    exact ((PadicAlgCl.isNonarchimedean 2) _ _).trans_lt (max_lt hc hb'')

private noncomputable def cyclotomicLevel (n : ℕ) : IntermediateField PadicBase PadicClosure :=
  IntermediateField.adjoin PadicBase {z | z ^ (2 ^ (n + 1)) = 1}

private theorem cyclotomicLevel_mono : Monotone cyclotomicLevel := by
  apply monotone_nat_of_le_succ
  intro n
  refine IntermediateField.adjoin_le_iff.mpr fun z hz => IntermediateField.subset_adjoin _ _ ?_
  change z ^ (2 ^ (n + 1) * 2) = 1
  rw [pow_mul, show z ^ (2 ^ (n + 1)) = 1 from hz, one_pow]

private noncomputable def cyclotomicField : IntermediateField PadicBase PadicClosure :=
  ⨆ n, cyclotomicLevel n

private theorem root_mem_cyclotomicField (n : ℕ) (z : PadicClosure)
    (hz : z ^ (2 ^ n) = 1) : z ∈ cyclotomicField := by
  cases n with
  | zero =>
    have hz' : z = 1 := by simpa using hz
    exact hz' ▸ one_mem _
  | succ n => exact (le_iSup cyclotomicLevel n) (IntermediateField.subset_adjoin _ _ hz)

set_option maxHeartbeats 1000000 in
private theorem cyclotomic_residue (x : PadicClosure) (hx : x ∈ cyclotomicField)
    (hn : ‖x‖ ≤ 1) :
    ∃ a : PadicBaseRing, ‖x - algebraMap PadicBaseRing PadicClosure a‖ < 1 := by
  change x ∈ ((⨆ n, cyclotomicLevel n : IntermediateField PadicBase PadicClosure) :
    Set PadicClosure) at hx
  rw [IntermediateField.coe_iSup_of_directed cyclotomicLevel_mono.directed_le, Set.mem_iUnion] at hx
  obtain ⟨n, hx⟩ := hx
  haveI : NeZero (2 ^ (n + 1) : ℕ) := ⟨by positivity⟩
  haveI : NeZero ((2 ^ (n + 1) : ℕ) : PadicClosure) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne _)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot PadicClosure (2 ^ (n + 1))
  have hle : cyclotomicLevel n ≤ IntermediateField.adjoin PadicBase {ζ} := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro y hy
    obtain ⟨m, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one hy
    have hz : ζ ∈ IntermediateField.adjoin PadicBase ({ζ} : Set PadicClosure) :=
      IntermediateField.subset_adjoin PadicBase _ (Set.mem_singleton ζ)
    exact pow_mem hz m
  exact (cyclotomic_invariant n ζ hζ).2.2 x (hle hx) |>.2 hn

private noncomputable def residueIdeal : Ideal PadicIntegersClosure where
  carrier := {x | ‖(x : PadicClosure)‖ < 1}
  zero_mem' := by change ‖(0 : PadicClosure)‖ < 1; simp
  add_mem' {a b} ha hb := ((PadicAlgCl.isNonarchimedean 2) (a : PadicClosure) b).trans_lt
    (max_lt ha hb)
  smul_mem' a b hb := by
    change ‖(a : PadicClosure) * (b : PadicClosure)‖ < 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((integral_iff_norm _).mp a.property)).trans_lt hb

local instance : residueIdeal.IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨?_, ?_⟩
  · intro h
    have h1 : (1 : PadicIntegersClosure) ∈ residueIdeal := h ▸ Submodule.mem_top
    change ‖(1 : PadicClosure)‖ < 1 at h1
    simpa using h1
  · intro a b hab
    contrapose! hab
    change ¬ ‖(a : PadicClosure) * (b : PadicClosure)‖ < 1
    rw [norm_mul]
    exact not_lt_of_ge (one_le_mul_of_one_le_of_one_le (not_lt.mp hab.1) (not_lt.mp hab.2))

local instance : CharP (PadicIntegersClosure ⧸ residueIdeal) 2 := by
  apply (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 2)).mpr
  rw [← map_natCast (Ideal.Quotient.mk residueIdeal), Ideal.Quotient.eq_zero_iff_mem]
  change ‖(2 : PadicClosure)‖ < 1
  rw [norm_two]
  norm_num

private theorem residue_sq_base (a : PadicBaseRing) :
    (Ideal.Quotient.mk residueIdeal (algebraMap PadicBaseRing PadicIntegersClosure a)) ^ 2 =
      Ideal.Quotient.mk residueIdeal (algebraMap PadicBaseRing PadicIntegersClosure a) := by
  rw [← map_pow, ← sub_eq_zero, ← map_sub, ← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  change ‖algebraMap PadicBaseRing PadicClosure (a ^ 2 - a)‖ < 1
  rw [padic_norm_of_int]
  change ‖a ^ 2 - a‖ < 1
  apply (PadicInt.norm_lt_one_iff_dvd _).2
  rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
  change PadicInt.toZMod (a ^ 2 - a) = 0
  rw [map_sub, map_pow]
  generalize PadicInt.toZMod a = b
  fin_cases b <;> decide

local instance : IsAlgClosure cyclotomicField PadicClosure := ⟨inferInstance, inferInstance⟩

private noncomputable abbrev CyclotomicGal := Gal(PadicClosure/cyclotomicField)

noncomputable local instance : MulSemiringAction CyclotomicGal PadicIntegersClosure :=
  MulSemiringAction.compHom PadicIntegersClosure
    ((galRestrict PadicBaseRing PadicBase PadicClosure PadicIntegersClosure).toMonoidHom.comp
      (AlgEquiv.restrictScalarsHom PadicBase : CyclotomicGal →* Gal(PadicClosure/PadicBase)))

private theorem coe_cyclotomic_smul (g : CyclotomicGal) (x : PadicIntegersClosure) :
    ((g • x : PadicIntegersClosure) : PadicClosure) = g (x : PadicClosure) := by
  exact algebraMap_galRestrict_apply PadicBaseRing (g.restrictScalars PadicBase) x

local instance : SMulCommClass CyclotomicGal PadicBaseRing PadicIntegersClosure where
  smul_comm g r x := by
    apply Subtype.ext
    rw [Algebra.smul_def, Algebra.smul_def, coe_cyclotomic_smul]
    change g (algebraMap PadicBaseRing PadicClosure r * (x : PadicClosure)) =
      algebraMap PadicBaseRing PadicClosure r * ((g • x : PadicIntegersClosure) : PadicClosure)
    rw [map_mul, coe_cyclotomic_smul, IsScalarTower.algebraMap_apply PadicBaseRing PadicBase PadicClosure]
    congr 1
    exact (g.restrictScalars PadicBase).commutes _

private noncomputable abbrev CyclotomicIntegers := FixedPoints.subalgebra PadicBaseRing
  PadicIntegersClosure CyclotomicGal

local instance : Algebra.IsInvariant CyclotomicIntegers PadicIntegersClosure CyclotomicGal where
  isInvariant x hx := ⟨⟨x, hx⟩, rfl⟩

local instance : TopologicalSpace PadicIntegersClosure := ⊥
local instance : DiscreteTopology PadicIntegersClosure := ⟨rfl⟩

local instance : ContinuousSMul CyclotomicGal PadicIntegersClosure := by
  rw [continuousSMul_iff_stabilizer_isOpen]
  intro x
  convert stabilizer_isOpen_of_isIntegral (K := cyclotomicField) (x : PadicClosure) using 1
  ext g
  change g • x = x ↔ g (x : PadicClosure) = (x : PadicClosure)
  rw [← coe_cyclotomic_smul]
  exact ⟨congrArg Subtype.val, Subtype.ext⟩

private theorem residue_sq_fixed (a : CyclotomicIntegers) :
    (Ideal.Quotient.mk residueIdeal (a : PadicIntegersClosure)) ^ 2 =
      Ideal.Quotient.mk residueIdeal (a : PadicIntegersClosure) := by
  let x : PadicClosure := ((a : PadicIntegersClosure) : PadicClosure)
  have hx : x ∈ cyclotomicField := by
    obtain ⟨y, hy⟩ :=
      (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := cyclotomicField) x).mpr
        (fun g => by simpa only [coe_cyclotomic_smul] using congrArg Subtype.val (a.property g))
    exact hy ▸ y.property
  obtain ⟨b, hb⟩ := cyclotomic_residue x hx ((integral_iff_norm _).mp (a : PadicIntegersClosure).property)
  have he : Ideal.Quotient.mk residueIdeal (a : PadicIntegersClosure) =
      Ideal.Quotient.mk residueIdeal (algebraMap PadicBaseRing PadicIntegersClosure b) := by
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact hb
  rw [he]
  exact residue_sq_base b

/-- Squaring is an automorphism of the residue ring and fixes the residue of the
cyclotomic field, so the profinite lifting theorem applies to it. -/
private noncomputable def residueFrobenius :
    (PadicIntegersClosure ⧸ residueIdeal) ≃ₐ[CyclotomicIntegers ⧸ residueIdeal.under CyclotomicIntegers]
      (PadicIntegersClosure ⧸ residueIdeal) := by
  let f : (PadicIntegersClosure ⧸ residueIdeal) →ₐ[CyclotomicIntegers ⧸
      residueIdeal.under CyclotomicIntegers] (PadicIntegersClosure ⧸ residueIdeal) :=
    { __ := frobenius (PadicIntegersClosure ⧸ residueIdeal) 2
      commutes' := by
        intro a
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        exact residue_sq_fixed a }
  apply AlgEquiv.ofBijective f
  refine ⟨frobenius_inj _ _, ?_⟩
  intro y
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (y : PadicClosure) (by decide : 0 < 2)
  have hz' : ‖z‖ ≤ 1 := by
    have h := (integral_iff_norm _).mp y.property
    rw [← hz, norm_pow] at h
    nlinarith
  let s : PadicIntegersClosure := ⟨z, (integral_iff_norm _).2 hz'⟩
  exact ⟨Ideal.Quotient.mk residueIdeal s, by
    change (Ideal.Quotient.mk residueIdeal s) ^ 2 = _
    rw [← map_pow]
    exact congrArg (Ideal.Quotient.mk residueIdeal) (Subtype.ext hz)⟩

set_option maxHeartbeats 1000000 in
private theorem padic_cyclotomic_frobenius :
    ∃ σ : Gal(PadicClosure/PadicBase),
      IsArithmeticFrobenius (R := PadicBaseRing) 2 2 σ ∧ FixesCyclotomicRoots 2 σ := by
  obtain ⟨g, hg⟩ :=
    Ideal.Quotient.stabilizerHom_surjective_of_profinite
      (G := CyclotomicGal) (residueIdeal.under CyclotomicIntegers) residueIdeal residueFrobenius
  let σ : CyclotomicGal := g
  refine ⟨σ.restrictScalars PadicBase, ?_, ?_⟩
  · intro x hx
    let a : PadicIntegersClosure := ⟨x, hx⟩
    have hg' := congrArg (fun e => e (Ideal.Quotient.mk residueIdeal a)) hg
    have he : Ideal.Quotient.mk residueIdeal (σ • a - a ^ 2) = 0 := by
      rw [map_sub, map_pow, sub_eq_zero]
      exact hg'
    have hm := (Ideal.Quotient.eq_zero_iff_mem).mp he
    change ‖((σ • a : PadicIntegersClosure) : PadicClosure) - x ^ 2‖ < 1 at hm
    rw [coe_cyclotomic_smul] at hm
    exact divides_pow_of_norm_lt_one _ hm
  · intro n z hz
    let zz : cyclotomicField := ⟨z, root_mem_cyclotomicField n z hz⟩
    exact σ.commutes zz

private noncomputable def algebraicClosureCongr {F K : Type*} [Field F] [Field K]
    (e : F ≃+* K) : AlgebraicClosure F ≃+* AlgebraicClosure K :=
  IsAlgClosure.equivOfEquiv (S := F) (R := K) (AlgebraicClosure F) (AlgebraicClosure K) e

private theorem algebraicClosureCongr_apply {F K : Type*} [Field F] [Field K]
    (e : F ≃+* K) (a : F) :
    algebraicClosureCongr e (algebraMap F (AlgebraicClosure F) a) =
      algebraMap K (AlgebraicClosure K) (e a) :=
  IsAlgClosure.equivOfEquiv_algebraMap (S := F) (R := K) (AlgebraicClosure F) (AlgebraicClosure K) e a

private noncomputable def closurePadic : L2 ≃+* PadicClosure :=
  algebraicClosureCongr fractionPadic

private theorem closurePadic_algebraMap (x : WittFraction 2 F2) :
    closurePadic (algebraMap (WittFraction 2 F2) L2 x) = algebraMap PadicBase PadicClosure (fractionPadic x) :=
  algebraicClosureCongr_apply fractionPadic x

private theorem integral_iff_comp_equiv {A B C : Type*} [CommRing A] [CommRing B] [Ring C]
    (e : A ≃+* B) (f : B →+* C) {x : C} :
    (f.comp e.toRingHom).IsIntegralElem x ↔ f.IsIntegralElem x := by
  constructor
  · exact RingHom.IsIntegralElem.of_comp (f := e.toRingHom)
  · intro h
    have he : (f.comp e.toRingHom).comp e.symm.toRingHom = f := by
      ext a
      simp
    rw [← he] at h
    exact RingHom.IsIntegralElem.of_comp (f := e.symm.toRingHom) h

private theorem closurePadic_integral (x : L2) :
    _root_.IsIntegral PadicBaseRing (closurePadic x) ↔ _root_.IsIntegral W2 x := by
  have hs : closurePadic.toRingHom.comp (algebraMap W2 L2) =
      (algebraMap PadicBaseRing PadicClosure).comp wittPadic.toRingHom := by
    ext a
    change closurePadic (algebraMap W2 L2 a) = algebraMap PadicBaseRing PadicClosure (wittPadic a)
    rw [IsScalarTower.algebraMap_apply W2 (WittFraction 2 F2) L2, closurePadic_algebraMap]
    rw [fractionPadic, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    exact (IsScalarTower.algebraMap_apply PadicBaseRing PadicBase PadicClosure _).symm
  have h := RingHom.IsIntegralElem.map_iff (f := algebraMap W2 L2) (g := closurePadic.toRingHom)
    closurePadic.injective (x := x)
  rw [hs] at h
  exact (integral_iff_comp_equiv _ _).symm.trans h

private theorem cyclotomicFrobenius :
    ∃ σ : L2 ≃ₐ[WittFraction 2 F2] L2,
      IsArithmeticFrobenius (R := W2) 2 2 σ ∧ FixesCyclotomicRoots 2 σ := by
  obtain ⟨τ, hτ, hfix⟩ := padic_cyclotomic_frobenius
  let σ : L2 ≃ₐ[WittFraction 2 F2] L2 :=
    { __ := (closurePadic.trans τ.toRingEquiv).trans closurePadic.symm
      commutes' := fun x => closurePadic.injective (by
        change closurePadic (closurePadic.symm (τ (closurePadic (algebraMap _ _ x)))) =
          closurePadic (algebraMap _ _ x)
        rw [RingEquiv.apply_symm_apply, closurePadic_algebraMap, AlgEquiv.commutes]) }
  have hσ (x : L2) : closurePadic (σ x) = τ (closurePadic x) :=
    closurePadic.apply_symm_apply _
  refine ⟨σ, ?_, ?_⟩
  · intro x hx
    obtain ⟨m, hm, y, hy, he⟩ := hτ (closurePadic x) ((closurePadic_integral x).2 hx)
    refine ⟨m, hm, closurePadic.symm y, (closurePadic_integral _).1 ?_, ?_⟩
    · simpa using hy
    · apply closurePadic.injective
      simpa only [map_mul, map_natCast, map_pow, map_sub, RingEquiv.apply_symm_apply, hσ] using he
  · intro n z hz
    apply closurePadic.injective
    rw [hσ]
    exact hfix n (closurePadic z) (by simpa only [map_pow, map_one] using congrArg closurePadic hz)

private theorem cardF2 : Nat.card F2 = 2 :=
  (Nat.card_congr (Equiv.ulift : F2 ≃ ZMod 2)).trans (Nat.card_zmod 2)

end Mo336218

open Mo336218

set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336218.main) := by
  classical
  intro h
  obtain ⟨σ, hF, hC⟩ := cyclotomicFrobenius
  have hσ := h 2 F2 exampleCurve σ (by simpa only [cardF2] using hF) hC 1 Nat.one_pos basisTwo
  change torsionTrace 2 (Affine.Point.map (W' := exampleCurve.toAffine) σ.toAlgHom) basisTwo = _ at hσ
  rw [traceTwo, cardF2, special_card] at hσ
  norm_num at hσ

