import OMAStatements.S_mo_227207

/-
Crux. For every d : ℕ with 12 ≤ d, let m = Fintype.card (Exponents d) − 9
and let counterEquation (z : AffinePoint) = z.1 ^ 2 − z.2 ^ 6. Then
Dense {p : Fin m → AffinePoint |
  inPlane (d := d) counterEquation p ⊆ onBlowup (d := d) counterEquation p}.

The extra curves have cubic initial form (y − r x)³ at the center.
The exceptional divisor is a component of the zero locus of the stated
blowup equation. Contact with the residual curve gives type A₅ at (0,r).
The residual is smooth elsewhere on an open set of marked configurations.
-/

namespace OMA.Mo227207
open OMA.S_mo_227207
open Filter Set
open scoped Topology LinearAlgebra.Projectivization

noncomputable section

private lemma eval_ne_zero_in_open {σ : Type*} [Finite σ]
    {q : MvPolynomial σ ℂ} (hq : q ≠ 0) {U : Set (σ → ℂ)}
    (ho : IsOpen U) (hn : U.Nonempty) : ∃ x ∈ U, MvPolynomial.eval x q ≠ 0 := by
  classical
  by_contra! he
  obtain ⟨x, hx⟩ := hn
  obtain ⟨s, hs, hsub⟩ := isOpen_pi_iff'.mp ho x hx
  apply hq
  refine MvPolynomial.funext_set s ?_ (q := 0) fun y hy => ?_
  · intro i hf
    have hu := IsClopen.eq_univ ⟨hf.isClosed, (hs i).1⟩ ⟨x i, (hs i).2⟩
    exact Set.infinite_univ (hu ▸ hf)
  · simpa using he y (hsub hy)

private def decodePoints {n : ℕ} (f : Fin n × Fin 2 → ℂ) : Fin n → AffinePoint :=
  fun i => (f (i, 0), f (i, 1))

private lemma continuous_decodePoints {n : ℕ} :
    Continuous (decodePoints (n := n)) := by
  exact continuous_pi (fun i => (continuous_apply (i, 0)).prodMk (continuous_apply (i, 1)))

private lemma coordinates_decodePoints {n : ℕ} (x : Fin n × Fin 2 → ℂ) :
    pointCoordinates (decodePoints x) = x := by
  funext ⟨i,j⟩
  fin_cases j <;> simp [pointCoordinates, decodePoints]

private lemma decodePoints_coordinates {n : ℕ} (p : Fin n → AffinePoint) :
    decodePoints (pointCoordinates p) = p := by
  funext i
  simp [decodePoints, pointCoordinates]

private lemma point_eval_in_open {n : ℕ} {g : MvPolynomial (Fin n × Fin 2) ℂ}
    (hg : g ≠ 0) {U : Set (Fin n → AffinePoint)} (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ p ∈ U, MvPolynomial.eval (pointCoordinates p) g ≠ 0 := by
  obtain ⟨p, hp⟩ := hn
  obtain ⟨f, hf, hgf⟩ := eval_ne_zero_in_open hg (ho.preimage continuous_decodePoints)
    ⟨pointCoordinates p, by simpa [decodePoints_coordinates] using hp⟩
  exact ⟨decodePoints f, hf, by rwa [coordinates_decodePoints]⟩

private def exponentVector {d : ℕ} (ij : Exponents d) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 ij.val.1.val + Finsupp.single 1 ij.val.2.val

private lemma exponentVector_injective {d : ℕ} :
    Function.Injective (exponentVector (d := d)) := by
  intro a b h
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext
  · simpa [exponentVector] using DFunLike.congr_fun h 0
  · simpa [exponentVector] using DFunLike.congr_fun h 1

private def affinePolynomial {d : ℕ} (a : Coefficients d) : MvPolynomial (Fin 2) ℂ :=
  ∑ ij : Exponents d, MvPolynomial.monomial (exponentVector ij) (a ij)

private lemma affinePolynomial_coeff {d : ℕ} (a : Coefficients d) (ij : Exponents d) :
    MvPolynomial.coeff (exponentVector ij) (affinePolynomial a) = a ij := by
  classical
  unfold affinePolynomial
  rw [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single ij]
  · simp
  · intro b _ hb
    simpa [MvPolynomial.coeff_monomial, (exponentVector_injective.ne hb)]
  · simp

private lemma affinePolynomial_ne_zero {d : ℕ} {a : Coefficients d} (ha : a ≠ 0) :
    affinePolynomial a ≠ 0 := by
  intro he
  apply ha
  funext ij
  rw [← affinePolynomial_coeff a ij, he, MvPolynomial.coeff_zero]
  rfl

private lemma affinePolynomial_eval {d : ℕ} (a : Coefficients d) (x : Fin 2 → ℂ) :
    MvPolynomial.eval x (affinePolynomial a) = planeEquation a .affine (x 0, x 1) := by
  classical
  simp only [affinePolynomial, planeEquation, homogeneousEquation, map_sum, one_pow, mul_one]
  apply Finset.sum_congr rfl
  intro ij _
  rw [MvPolynomial.eval_monomial]
  have hprod : (exponentVector ij).prod (fun j e => x j ^ e) =
      x 0 ^ ij.val.1.val * x 1 ^ ij.val.2.val := by
    rw [exponentVector, Finsupp.prod_add_index' (fun j : Fin 2 => pow_zero (x j))
      (fun j a b => pow_add (x j) a b)]
    simp
  rw [hprod, mul_assoc]

private lemma affineEquation_smul {d : ℕ} (a : Coefficients d) (c : ℂ) (z : AffinePoint) :
    planeEquation (c • a) .affine z = c * planeEquation a .affine z := by
  simp only [planeEquation, homogeneousEquation, one_pow, mul_one, Finset.mul_sum, Pi.smul_apply,
    smul_eq_mul, mul_assoc]

private lemma exists_avoiding_finite_curves {d : ℕ} {U : Set AffinePoint}
    (ho : IsOpen U) (hn : U.Nonempty) (S : Set (Curve d)) (hs : S.Finite) :
    ∃ z ∈ U, ∀ a : Coefficients d, ∀ ha : a ≠ 0,
      Projectivization.mk ℂ a ha ∈ S → planeEquation a .affine z ≠ 0 := by
  classical
  let q : MvPolynomial (Fin 2) ℂ :=
    ∏ C ∈ hs.toFinset, affinePolynomial C.rep
  have hq : q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun C _ =>
    affinePolynomial_ne_zero C.rep_nonzero
  have hcont : Continuous (fun x : Fin 2 → ℂ => (x 0, x 1)) :=
    (continuous_apply 0).prodMk (continuous_apply 1)
  obtain ⟨z, hz⟩ := hn
  have hnon : ((fun x : Fin 2 → ℂ => (x 0, x 1)) ⁻¹' U).Nonempty := by
    refine ⟨![z.1, z.2], ?_⟩
    simpa using hz
  obtain ⟨x, hx, hqx⟩ := eval_ne_zero_in_open hq (ho.preimage hcont) hnon
  refine ⟨(x 0, x 1), hx, fun a ha hmem he => hqx ?_⟩
  let C := Projectivization.mk ℂ a ha
  have hC : C ∈ hs.toFinset := hs.mem_toFinset.mpr hmem
  have hrep : planeEquation C.rep .affine (x 0, x 1) = 0 := by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ C.rep a C.rep_nonzero ha).mp
      (Projectivization.mk_rep C)
    rw [← hc, affineEquation_smul, he, mul_zero]
  change MvPolynomial.eval x (∏ C ∈ hs.toFinset, affinePolynomial C.rep) = 0
  rw [map_prod]
  exact Finset.prod_eq_zero hC (by rwa [affinePolynomial_eval])

private def markCount (d : ℕ) : ℕ := Fintype.card (Exponents d) - 9

private lemma continuous_pointCoordinates (n : ℕ) :
    Continuous (pointCoordinates (n := n)) := by
  apply continuous_pi
  intro ⟨i, j⟩
  fin_cases j
  · simpa [pointCoordinates] using (continuous_apply i).fst
  · simpa [pointCoordinates] using (continuous_apply i).snd

private lemma choose_extended_points {n m : ℕ} (hnm : n ≤ m)
    {g : MvPolynomial (Fin n × Fin 2) ℂ} (hg : g ≠ 0)
    {U : Set (Fin m → AffinePoint)} (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ p ∈ U, MvPolynomial.eval (pointCoordinates (p ∘ Fin.castLE hnm)) g ≠ 0 := by
  classical
  let incl : Fin n × Fin 2 → Fin m × Fin 2 := fun x => (Fin.castLE hnm x.1, x.2)
  have hi : Function.Injective incl := by
    intro x y h
    exact Prod.ext (Fin.castLE_injective hnm (congrArg Prod.fst h)) (congrArg (fun z : Fin m × Fin 2 => z.2) h)
  have hq : MvPolynomial.rename incl g ≠ 0 := by
    intro he
    exact hg ((MvPolynomial.rename_injective incl hi) (by simpa using he))
  obtain ⟨p, hp, hpg⟩ := point_eval_in_open hq ho hn
  rw [MvPolynomial.eval_rename] at hpg
  exact ⟨p, hp, hpg⟩

private lemma shorter_count_infinite {d n m : ℕ} {χ : AffinePoint → ℂ} (hlt : n < m)
    {U : Set (Fin m → AffinePoint)} (ho : IsOpen U) (p : Fin m → AffinePoint) (hp : p ∈ U)
    (hex : ∀ q ∈ U, (onBlowup (d := d) χ q).Nonempty) :
    (onBlowup (d := d) χ (p ∘ Fin.castLE hlt.le)).Infinite := by
  classical
  intro hfin
  let j : Fin m := ⟨n, hlt⟩
  let extend : AffinePoint → Fin m → AffinePoint := fun z => Function.update p j z
  have hc : Continuous extend := by
    apply continuous_pi
    intro i
    by_cases he : i = j
    · subst i
      rw [show (fun z => extend z j) = id by funext z; simp [extend]]
      exact continuous_id
    · simpa [extend, Function.update_of_ne he] using
        (continuous_const : Continuous (fun _ : AffinePoint => p i))
  have hu : (extend ⁻¹' U).Nonempty :=
    ⟨p j, by simpa [extend] using hp⟩
  obtain ⟨z, hz, ha⟩ :=
    exists_avoiding_finite_curves (ho.preimage hc) hu _ hfin
  obtain ⟨C, a, hane, hC, hdouble, ht, hsing⟩ := hex (extend z) hz
  have hsub : C ∈ onBlowup (d := d) χ (p ∘ Fin.castLE hlt.le) := by
    refine ⟨a, hane, hC, hdouble, ?_, hsing⟩
    intro i
    have hij : Fin.castLE hlt.le i ≠ j := by
      intro he
      have hv : i.val = n := congrArg Fin.val he
      exact i.isLt.ne hv
    simpa [extend, Function.update_of_ne hij] using ht (Fin.castLE hlt.le i)
  apply ha a hane (hC.symm ▸ hsub)
  simpa [extend] using ht j

private lemma count_distinct_of_extra {α : Type*} {S T : Set α} (hsub : S ⊆ T)
    (hex : ∃ a ∈ T, a ∉ S) (c : ℕ) (hS : S.encard = c) (hT : T.encard = c) : False := by
  have hfin : T.Finite := Set.encard_lt_top_iff.mp (hT ▸ ENat.coe_lt_top c)
  have he := hfin.eq_of_subset_of_encard_le' hsub (hT.trans hS.symm).le
  obtain ⟨a, ha, han⟩ := hex
  exact han (he ▸ ha)

private def counterEquation (z : AffinePoint) : ℂ := z.1 ^ 2 - z.2 ^ 6

private lemma counter_deriv (z : AffinePoint) :
    HasFDerivAt counterEquation
      ((2 * z.1) • ContinuousLinearMap.fst ℂ ℂ ℂ -
        (6 * z.2 ^ 5) • ContinuousLinearMap.snd ℂ ℂ ℂ) z := by
  have h := ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt (x := z)).pow 2
  have k := ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt (x := z)).pow 6
  refine (h.sub k).congr_fderiv ?_
  simp

private lemma counter_isolated : IsolatedSingularity counterEquation := by
  have hana : AnalyticAt ℂ counterEquation (0 : AffinePoint) := by
    exact ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (0 : AffinePoint) |>.pow 2).sub
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (0 : AffinePoint) |>.pow 6)
  refine ⟨hana, ⟨by simp [counterEquation], ?_⟩, Eventually.of_forall ?_⟩
  · rw [(counter_deriv 0).fderiv]
    apply ContinuousLinearMap.ext
    intro w
    simp
  · intro z hz
    have he := (counter_deriv z).fderiv.symm.trans hz.2
    have h₁ := DFunLike.congr_fun he (1, 0)
    have h₂ := DFunLike.congr_fun he (0, 1)
    simp at h₁ h₂
    exact Prod.ext h₁ h₂

private lemma exceptional_type (b : AffinePoint → ℂ) (p : ℂ)
    (hb : AnalyticAt ℂ b (0, p)) (hb0 : b (0, p) ≠ 0) :
    hasTypeAt counterEquation (fun z : AffinePoint =>
      z.1 * ((z.2 - p)^3 + z.1 * b z)) (0, p) := by
  let change : AffinePoint → AffinePoint := fun z =>
    (2 * b z * z.1 + (z.2 - p)^3, z.2 - p)
  have hchange : AnalyticAt ℂ change (0, p) := by
    have hx := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (x := (0, p))
    have hy := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (x := (0, p))
    have hshift : AnalyticAt ℂ (fun z : AffinePoint => z.2 - p) (0, p) :=
      hy.sub analyticAt_const
    exact (((analyticAt_const.mul hb).mul hx).add (hshift.pow 3)).prod hshift
  have h₂ : HasFDerivAt (fun z : AffinePoint => z.2 - p)
      (ContinuousLinearMap.snd ℂ ℂ ℂ) (0, p) :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.sub_const p
  have h₁ : HasFDerivAt (fun z : AffinePoint => z.1)
      (ContinuousLinearMap.fst ℂ ℂ ℂ) (0, p) :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt
  have hleft : HasFDerivAt (fun z : AffinePoint =>
      2 * b z * z.1 + (z.2 - p)^3)
      ((2 * b (0, p)) • ContinuousLinearMap.fst ℂ ℂ ℂ) (0, p) := by
    have hh := ((hb.differentiableAt.hasFDerivAt.const_mul 2).mul h₁).add (h₂.pow 3)
    refine hh.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro w
    simp
  have hder := (hleft.prodMk h₂).fderiv
  refine ⟨change, fun z => (4 * b z)⁻¹, hchange, by simp [change], ?_, ?_, ?_, ?_⟩
  · change Function.Bijective (fderiv ℂ (fun z : AffinePoint =>
      (2 * b z * z.1 + (z.2 - p)^3, z.2 - p)) (0, p))
    rw [hder]
    have hcoeff : (2 * b (0, p) : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hb0
    constructor
    · intro x y hxy
      have hx := congrArg Prod.fst hxy
      have hy := congrArg Prod.snd hxy
      simp at hx hy
      exact Prod.ext (hx.resolve_right hb0) hy
    · intro x
      refine ⟨(x.1 / (2 * b (0, p)), x.2), ?_⟩
      apply Prod.ext
      · change (2 * b (0, p)) * (x.1 / (2 * b (0, p))) = x.1
        field_simp
      · rfl
  · exact (analyticAt_const.mul hb).inv (mul_ne_zero (by norm_num) hb0)
  · exact inv_ne_zero (mul_ne_zero (by norm_num) hb0)
  · filter_upwards [hb.continuousAt.eventually_ne hb0] with z hz
    dsimp [counterEquation, change]
    have h4 : (4 * b z : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hz
    field_simp
    ring


private def expDegree {d : ℕ} (ij : Exponents d) : ℕ := ij.val.1.val + ij.val.2.val

private abbrev High (d : ℕ) := {ij : Exponents d // 4 ≤ expDegree ij}

private def cubicIndex {d : ℕ} (hd : 3 ≤ d) (i : Fin 4) : Exponents d :=
  ⟨(⟨i, by omega⟩, ⟨3 - i, by omega⟩), by
    change (i : ℕ) + (3 - (i : ℕ)) ≤ d
    omega⟩

private lemma cubicIndex_degree {d : ℕ} (hd : 3 ≤ d) (i : Fin 4) :
    expDegree (cubicIndex hd i) = 3 := by
  unfold expDegree cubicIndex
  dsimp
  omega

private lemma cubicIndex_injective {d : ℕ} (hd : 3 ≤ d) :
    Function.Injective (cubicIndex hd) := by
  intro i j hij
  apply Fin.ext
  exact congrArg (fun (k : Exponents d) => k.val.1.val) hij

private def cubicCoefficient (r : ℂ) (i : Fin 4) : ℂ :=
  (Nat.choose 3 i : ℂ) * (-r) ^ (i : ℕ)

private def familyCoefficients {d : ℕ} (r : ℂ) (b : High d → ℂ) : Coefficients d :=
  fun ij =>
    if h : 4 ≤ expDegree ij then b ⟨ij, h⟩
    else if expDegree ij = 3 then (Nat.choose 3 ij.val.1.val : ℂ) * (-r)^ij.val.1.val
    else 0

private lemma family_low_zero {d : ℕ} (r : ℂ) (b : High d → ℂ) {ij : Exponents d}
    (hi : expDegree ij < 3) : familyCoefficients r b ij = 0 := by
  simp [familyCoefficients, show ¬4 ≤ expDegree ij by omega,
    show expDegree ij ≠ 3 by omega]

private lemma family_normalized {d : ℕ} (hd : 3 ≤ d) (r : ℂ) (b : High d → ℂ) :
    familyCoefficients r b (cubicIndex hd 0) = 1 := by
  unfold familyCoefficients
  rw [dif_neg (by rw [cubicIndex_degree]; decide), if_pos (cubicIndex_degree hd 0)]
  simp [cubicIndex]

private lemma family_nonzero {d : ℕ} (hd : 3 ≤ d) (r : ℂ) (b : High d → ℂ) :
    familyCoefficients r b ≠ 0 := by
  intro hh
  have he := congrFun hh (cubicIndex hd 0)
  simp [family_normalized hd] at he

private lemma family_double {d : ℕ} (r : ℂ) (b : High d → ℂ) :
    doubleAtCenter (familyCoefficients r b) := by
  intro ij h
  apply family_low_zero
  unfold expDegree
  omega

private lemma family_sum {d : ℕ} (hd : 3 ≤ d) (r : ℂ) (b : High d → ℂ)
    (w : Exponents d → ℂ) :
    (∑ ij, familyCoefficients r b ij * w ij) =
      (∑ i : Fin 4, cubicCoefficient r i * w (cubicIndex hd i)) +
      ∑ ij : High d, b ij * w ij.val := by
  classical
  let high := Finset.univ.filter (fun ij : Exponents d => 4 ≤ expDegree ij)
  have high_mem (ij : Exponents d) : ij ∈ high ↔ 4 ≤ expDegree ij := by simp [high]
  have hi (ij : Exponents d) : ij ∈ Finset.univ.image (cubicIndex hd) ↔ expDegree ij = 3 := by
    constructor
    · intro hh
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hh
      exact cubicIndex_degree hd i
    · intro hh
      have hh' : ij.val.1.val + ij.val.2.val = 3 := hh
      let i : Fin 4 := ⟨ij.val.1.val, by omega⟩
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · apply Fin.ext
        change 3 - ij.val.1.val = ij.val.2.val
        omega
  rw [← Finset.sum_compl_add_sum (s := high)]
  congr 1
  · calc
      _ = ∑ ij ∈ Finset.univ.image (cubicIndex hd), familyCoefficients r b ij * w ij := by
        symm
        apply Finset.sum_subset
        · intro ij hj
          rw [Finset.mem_compl, high_mem, hi ij |>.mp hj]
          decide
        · intro ij hj hn
          rw [Finset.mem_compl, high_mem] at hj
          have hn' := mt (hi ij).mpr hn
          rw [family_low_zero r b (by omega), zero_mul]
      _ = _ := by
        rw [Finset.sum_image (fun _ _ _ _ hh => cubicIndex_injective hd hh)]
        apply Finset.sum_congr rfl
        intro i _
        unfold familyCoefficients cubicCoefficient
        rw [dif_neg (by rw [cubicIndex_degree]; decide), if_pos (cubicIndex_degree hd i)]
        rfl
  · rw [Finset.sum_subtype high high_mem (fun i => familyCoefficients r b i * w i)]
    apply Finset.sum_congr rfl
    intro ij _
    simp [familyCoefficients, ij.property]

private def residualFirst {d : ℕ} (b : High d → ℂ) (z : AffinePoint) : ℂ :=
  ∑ ij : High d, b ij * z.1 ^ (expDegree ij.val - 4) * z.2 ^ ij.val.val.2.val

private def residualSecond {d : ℕ} (b : High d → ℂ) (z : AffinePoint) : ℂ :=
  ∑ ij : High d, b ij * z.1 ^ (expDegree ij.val - 4) * z.2 ^ ij.val.val.1.val

private lemma family_overFirst {d : ℕ} (hd : 3 ≤ d) (r : ℂ) (b : High d → ℂ)
    (z : AffinePoint) :
    blowupEquation (familyCoefficients r b) .overFirst z =
      z.1 * ((z.2 - r)^3 + z.1 * residualFirst b z) := by
  simp only [blowupEquation, mul_assoc]
  change (∑ ij : Exponents d, familyCoefficients r b ij *
    (z.1 ^ (expDegree ij - 2) * z.2 ^ ij.val.2.val)) = _
  rw [family_sum hd]
  rw [show (∑ i : Fin 4, cubicCoefficient r i *
      (z.1 ^ (expDegree (cubicIndex hd i) - 2) *
        z.2 ^ (cubicIndex hd i).val.2.val)) = z.1 * (z.2 - r)^3 by
    simp only [cubicIndex_degree]
    norm_num [cubicCoefficient, cubicIndex, Fin.sum_univ_succ]
    ring]
  unfold residualFirst
  rw [mul_add, add_right_inj, ← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij _
  have h := ij.property
  rw [show expDegree ij.val - 2 = (expDegree ij.val - 4) + 2 by omega, pow_add]
  ring

private lemma family_overSecond {d : ℕ} (hd : 3 ≤ d) (r : ℂ) (b : High d → ℂ)
    (z : AffinePoint) :
    blowupEquation (familyCoefficients r b) .overSecond z =
      z.1 * ((1 - r * z.2)^3 + z.1 * residualSecond b z) := by
  simp only [blowupEquation, mul_assoc]
  change (∑ ij : Exponents d, familyCoefficients r b ij *
    (z.1 ^ (expDegree ij - 2) * z.2 ^ ij.val.1.val)) = _
  rw [family_sum hd]
  rw [show (∑ i : Fin 4, cubicCoefficient r i *
      (z.1 ^ (expDegree (cubicIndex hd i) - 2) *
        z.2 ^ (cubicIndex hd i).val.1.val)) = z.1 * (1 - r * z.2)^3 by
    simp only [cubicIndex_degree]
    norm_num [cubicCoefficient, cubicIndex, Fin.sum_univ_succ]
    ring]
  unfold residualSecond
  rw [mul_add, add_right_inj, ← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij _
  have h := ij.property
  rw [show expDegree ij.val - 2 = (expDegree ij.val - 4) + 2 by omega, pow_add]
  ring


private lemma node_has_order_two_on_line {f : AffinePoint → ℂ}
    (hf : hasTypeAt nodeEquation f 0) :
    ∃ v : AffinePoint, analyticOrderAt (fun t : ℂ => f (t • v)) 0 = 2 := by
  obtain ⟨c, u, hc, hc0, hci, hu, hu0, he⟩ := hf
  obtain ⟨v, hv⟩ := hci.2 (1, 0)
  refine ⟨v, ?_⟩
  let L : ℂ →L[ℂ] AffinePoint := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  have hL0 : L 0 = 0 := by simp [L]
  have hL1 : L 1 = v := by simp [L]
  let a : ℂ → ℂ := fun t => (c (L t)).1
  let b : ℂ → ℂ := fun t => (c (L t)).2
  let e : ℂ → ℂ := fun t => u (L t)
  have ha : AnalyticAt ℂ a 0 := by
    have hc' : AnalyticAt ℂ c (L 0) := hL0 ▸ hc
    exact ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp
      (hc'.comp (L.analyticAt 0))
  have hb : AnalyticAt ℂ b 0 := by
    have hc' : AnalyticAt ℂ c (L 0) := hL0 ▸ hc
    exact ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp
      (hc'.comp (L.analyticAt 0))
  have heA : AnalyticAt ℂ e 0 := by
    have hu' : AnalyticAt ℂ u (L 0) := hL0 ▸ hu
    exact hu'.comp (L.analyticAt 0)
  have hdc : HasFDerivAt (c ∘ L) ((fderiv ℂ c 0).comp L) 0 := by
    have hc' : HasFDerivAt c (fderiv ℂ c 0) (L 0) :=
      hL0 ▸ hc.differentiableAt.hasFDerivAt
    exact hc'.comp 0 L.hasFDerivAt
  have hda : deriv a 0 = 1 := by
    have h := ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp 0 hdc).hasDerivAt.deriv
    change deriv a 0 = _ at h
    simpa [hL1, hv] using h
  have hdb : deriv b 0 = 0 := by
    have h := ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp 0 hdc).hasDerivAt.deriv
    change deriv b 0 = _ at h
    simpa [hL1, hv] using h
  have hoA := ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    (by simp [a, hL0, hc0]) (by simp [hda])
  have hoB : (2 : ℕ∞) ≤ analyticOrderAt b 0 := by
    rw [show (2 : ℕ∞) = (1 : ℕ) + 1 by rfl,
      ← analyticOrderAt_deriv_ge_iff hb (by simp [b, hL0, hc0])]
    exact ENat.one_le_iff_ne_zero.mpr (hb.deriv.analyticOrderAt_ne_zero.mpr hdb)
  have hoE : analyticOrderAt e 0 = 0 := heA.analyticOrderAt_eq_zero.mpr (by simpa [e, hL0])
  have hlt : analyticOrderAt (a ^ 2) 0 < analyticOrderAt (b ^ 2) 0 := by
    rw [analyticOrderAt_pow ha, analyticOrderAt_pow hb, hoA, two_nsmul, two_nsmul]
    exact lt_of_lt_of_le (by decide : (1 : ℕ∞) + 1 < 2 + 2) (add_le_add hoB hoB)
  have hL : Tendsto L (𝓝 0) (𝓝 0) := by
    simpa [hL0] using (L.continuous.continuousAt (x := 0)).tendsto
  have hfe : (fun t : ℂ => f (t • v)) =ᶠ[𝓝 0] e * (a ^ 2 + b ^ 2) := by
    filter_upwards [hL.eventually he] with t ht
    exact ht
  rw [analyticOrderAt_congr hfe, analyticOrderAt_mul heA ((ha.pow 2).add (hb.pow 2)),
    hoE, zero_add, analyticOrderAt_add_eq_left_of_lt hlt, analyticOrderAt_pow ha, hoA]
  decide

private lemma order_ge_three_of_cube_factor (f : AffinePoint → ℂ)
    (hf : ∀ v : AffinePoint, ∃ q : ℂ → ℂ, AnalyticAt ℂ q 0 ∧
      ∀ t : ℂ, f (t • v) = t ^ 3 * q t) : ¬ hasTypeAt nodeEquation f 0 := by
  intro hn
  obtain ⟨v, hv⟩ := node_has_order_two_on_line hn
  obtain ⟨q, hq, hqf⟩ := hf v
  have hEq : (fun t : ℂ => f (t • v)) =ᶠ[𝓝 0] id ^ 3 * q :=
    Eventually.of_forall hqf
  rw [analyticOrderAt_congr hEq, analyticOrderAt_mul (analyticAt_id.pow 3) hq,
    analyticOrderAt_pow analyticAt_id, analyticOrderAt_id] at hv
  have hh := le_add_of_nonneg_right (a := (3 : ℕ∞)) (zero_le (a := analyticOrderAt q 0))
  change (3 : ℕ∞) + analyticOrderAt q 0 = 2 at hv
  rw [hv] at hh
  exact (by decide : ¬ (3 : ℕ∞) ≤ 2) hh


private lemma family_scalar_not_node {d : ℕ} (r : ℂ) (b : High d → ℂ) (k : ℂ) :
    ¬ hasTypeAt nodeEquation (planeEquation (k • familyCoefficients r b) .affine) 0 := by
  apply order_ge_three_of_cube_factor
  intro v
  let q : ℂ → ℂ := fun t =>
    ∑ ij : Exponents d, k * familyCoefficients r b ij *
      v.1 ^ ij.val.1.val * v.2 ^ ij.val.2.val * t ^ (expDegree ij - 3)
  have hana : AnalyticAt ℂ q 0 := by
    dsimp only [q]
    apply Finset.analyticAt_fun_sum
    intro ij _
    exact analyticAt_const.mul (analyticAt_id.pow _)
  refine ⟨q, hana, fun t => ?_⟩
  simp only [planeEquation, homogeneousEquation, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    one_pow, mul_one, Pi.smul_apply, q, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij _
  by_cases hi : expDegree ij < 3
  · simp [family_low_zero r b hi]
  · have he : 3 + (expDegree ij - 3) = expDegree ij := by omega
    simp only [mul_pow]
    calc
      _ = (k * familyCoefficients r b ij) * v.1 ^ ij.val.1.val * v.2 ^ ij.val.2.val *
          (t ^ ij.val.1.val * t ^ ij.val.2.val) := by ring
      _ = _ := by
        rw [← pow_add]
        change _ * t ^ expDegree ij = _
        rw [show t ^ expDegree ij = t ^ 3 * t ^ (expDegree ij - 3) by rw [← pow_add, he]]
        ring

private lemma family_not_inPlane {d n : ℕ} (hd : 3 ≤ d) (r : ℂ)
    (b : High d → ℂ) (p : Fin n → AffinePoint) :
    Projectivization.mk ℂ (familyCoefficients r b) (family_nonzero hd r b) ∉
      inPlane (d := d) counterEquation p := by
  rintro ⟨a, ha, he, _, hnode, _⟩
  obtain ⟨k, hk⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ ha (family_nonzero hd r b)).mp he
  exact family_scalar_not_node r b k (hk ▸ hnode)

private lemma residualFirst_analytic {d : ℕ} (b : High d → ℂ) (z : AffinePoint) :
    AnalyticAt ℂ (residualFirst b) z := by
  unfold residualFirst
  apply Finset.analyticAt_fun_sum
  intro ij _
  exact (analyticAt_const.mul ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt z |>.pow _)).mul
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt z |>.pow _)

private lemma residualSecond_analytic {d : ℕ} (b : High d → ℂ) (z : AffinePoint) :
    AnalyticAt ℂ (residualSecond b) z := by
  unfold residualSecond
  apply Finset.analyticAt_fun_sum
  intro ij _
  exact (analyticAt_const.mul ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt z |>.pow _)).mul
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt z |>.pow _)

private lemma family_exceptional_type {d : ℕ} (hd : 3 ≤ d) (r : ℂ) (b : High d → ℂ)
    (hb : residualFirst b (0, r) ≠ 0) :
    hasTypeAt counterEquation (blowupEquation (familyCoefficients r b) .overFirst) (0, r) := by
  rw [funext (family_overFirst hd r b)]
  exact exceptional_type _ _ (residualFirst_analytic b _) hb

private lemma singular_on_axis {g : AffinePoint → ℂ} {t : ℂ}
    (hg : DifferentiableAt ℂ g (0, t))
    (hs : singularAt (fun z => z.1 * g z) (0, t)) : g (0, t) = 0 := by
  have hd := ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.mul hg.hasFDerivAt).fderiv
  change fderiv ℂ (fun z : AffinePoint => z.1 * g z) (0, t) = _ at hd
  have he := hd.symm.trans hs.2
  have h := DFunLike.congr_fun he (1, 0)
  simpa using h

private lemma family_exceptional_first {d : ℕ} (hd : 3 ≤ d) (r : ℂ) (b : High d → ℂ)
    (t : ℂ) (hs : singularAt (blowupEquation (familyCoefficients r b) .overFirst) (0, t)) :
    t = r := by
  rw [funext (family_overFirst hd r b)] at hs
  have hg : DifferentiableAt ℂ
      (fun z : AffinePoint => (z.2 - r)^3 + z.1 * residualFirst b z) (0, t) := by
    refine DifferentiableAt.add ?_ ?_
    · exact (((ContinuousLinearMap.snd ℂ ℂ ℂ).differentiableAt.sub_const r).pow 3)
    · exact (ContinuousLinearMap.fst ℂ ℂ ℂ).differentiableAt.mul
        (residualFirst_analytic b _).differentiableAt
  have he := singular_on_axis hg hs
  simpa [sub_eq_zero] using he

private lemma family_exceptional_second {d : ℕ} (hd : 3 ≤ d) (r : ℂ) (b : High d → ℂ)
    (t : ℂ) (hs : singularAt (blowupEquation (familyCoefficients r b) .overSecond) (0, t)) :
    BlowupChart.overSecond.point (0, t) = BlowupChart.overFirst.point (0, r) := by
  rw [funext (family_overSecond hd r b)] at hs
  have hg : DifferentiableAt ℂ
      (fun z : AffinePoint => (1 - r * z.2)^3 + z.1 * residualSecond b z) (0, t) := by
    refine DifferentiableAt.add ?_ ?_
    · have hc : DifferentiableAt ℂ (fun _ : AffinePoint => (1 : ℂ)) (0, t) := by fun_prop
      exact (hc.sub ((ContinuousLinearMap.snd ℂ ℂ ℂ).differentiableAt.const_mul r)).pow 3
    · exact (ContinuousLinearMap.fst ℂ ℂ ℂ).differentiableAt.mul
        (residualSecond_analytic b _).differentiableAt
  have he : 1 - r * t = 0 := by simpa using singular_on_axis hg hs
  have ht := sub_eq_zero.mp he
  apply Prod.ext
  · simp [BlowupChart.point]
  · change secondDirection t = firstDirection r
    unfold secondDirection firstDirection
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨t, ?_⟩
    ext i
    fin_cases i
    · simp
    · simpa [mul_comm] using ht.symm


private lemma hasType_mul_comp {χ f : AffinePoint → ℂ} {z : AffinePoint}
    (h : hasTypeAt χ f z) {A : AffinePoint → AffinePoint} {b : AffinePoint → ℂ}
    {w : AffinePoint} (hAw : A w = z)
    (hA : AnalyticAt ℂ A w) (hAi : Function.Bijective (fderiv ℂ A w))
    (hb : AnalyticAt ℂ b w) (hb0 : b w ≠ 0) :
    hasTypeAt χ (fun q => b q * f (A q)) w := by
  obtain ⟨C, u, hC, hC0, hCi, hu, hu0, he⟩ := h
  have hC' : AnalyticAt ℂ C (A w) := hAw ▸ hC
  have hCi' : Function.Bijective (fderiv ℂ C (A w)) := hAw ▸ hCi
  have hu' : AnalyticAt ℂ u (A w) := hAw ▸ hu
  refine ⟨C ∘ A, fun q => b q * u (A q), hC'.comp hA, by simpa only [Function.comp_apply, hAw] using hC0, ?_,
    hb.mul (hu'.comp hA), mul_ne_zero hb0 (hAw ▸ hu0), ?_⟩
  · change Function.Bijective (fderiv ℂ (C ∘ A) w)
    have hd := hC'.differentiableAt.hasFDerivAt.comp w hA.differentiableAt.hasFDerivAt
    rw [hd.fderiv]
    exact hCi'.comp hAi
  · have ha' := hA.continuousAt.tendsto
    rw [hAw] at ha'
    filter_upwards [ha'.eventually he] with q hq
    change f (A q) = _ at hq
    simp [hq, mul_assoc]

private lemma singular_mul_comp_iff {f : AffinePoint → ℂ} {z : AffinePoint}
    (hf : DifferentiableAt ℂ f z) {A : AffinePoint → AffinePoint} {b : AffinePoint → ℂ}
    {w : AffinePoint} (hAw : A w = z)
    (hA : DifferentiableAt ℂ A w) (hAi : Function.Surjective (fderiv ℂ A w))
    (hb : DifferentiableAt ℂ b w) (hb0 : b w ≠ 0) :
    singularAt (fun q => b q * f (A q)) w ↔ singularAt f z := by
  have hf' : DifferentiableAt ℂ f (A w) := hAw ▸ hf
  have hder := (hb.hasFDerivAt.mul (hf'.hasFDerivAt.comp w hA.hasFDerivAt)).fderiv
  change fderiv ℂ (fun q => b q * f (A q)) w =
    b w • (fderiv ℂ f (A w)).comp (fderiv ℂ A w) + f (A w) • fderiv ℂ b w at hder
  have hfv : b w * f (A w) = 0 ↔ f z = 0 := by simp [hb0, hAw]
  constructor
  · rintro ⟨hz, hd⟩
    have hz' := hfv.mp hz
    refine ⟨hz', ?_⟩
    rw [hder, hAw, hz'] at hd
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ := hAi v
    have hx := DFunLike.congr_fun hd x
    simpa [hb0] using hx
  · rintro ⟨hz, hd⟩
    refine ⟨hfv.mpr hz, ?_⟩
    rw [hder, hAw, hz, hd]
    apply ContinuousLinearMap.ext
    intro v
    change b w * 0 + 0 * (fderiv ℂ b w) v = 0
    ring

private def firstAffineMap (z : AffinePoint) : AffinePoint := (z.1, z.1 * z.2)
private def secondAffineMap (z : AffinePoint) : AffinePoint := (z.1 * z.2, z.1)

private lemma firstAffineMap_analytic (w : AffinePoint) : AnalyticAt ℂ firstAffineMap w :=
  ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt w).prod
    (((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt w).mul
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt w))

private lemma secondAffineMap_analytic (w : AffinePoint) : AnalyticAt ℂ secondAffineMap w :=
    (((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt w).mul
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt w)).prod
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt w)

private lemma firstAffineMap_bijective {w : AffinePoint} (hw : w.1 ≠ 0) :
    Function.Bijective (fderiv ℂ firstAffineMap w) := by
  have h₁ := (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt (x := w)
  have h₂ := (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt (x := w)
  have h := (h₁.prodMk (h₁.mul h₂)).fderiv
  change Function.Bijective (fderiv ℂ (fun x : AffinePoint => (x.1, x.1 * x.2)) w)
  change fderiv ℂ (fun x : AffinePoint => (x.1, x.1 * x.2)) w = _ at h
  rw [h]
  constructor
  · intro x y hxy
    have hx : x.1 = y.1 := by
      have hh := congrArg Prod.fst hxy
      exact hh
    have hy : w.1 * x.2 + w.2 * x.1 = w.1 * y.2 + w.2 * y.1 :=
      congrArg Prod.snd hxy
    rw [hx, add_left_inj, mul_right_inj' hw] at hy
    exact Prod.ext hx hy
  · intro y
    refine ⟨(y.1, (y.2 - w.2 * y.1) / w.1), ?_⟩
    refine Prod.ext ?_ ?_
    · rfl
    · change w.1 * ((y.2 - w.2 * y.1) / w.1) + w.2 * y.1 = y.2
      field_simp
      ring

private lemma secondAffineMap_bijective {w : AffinePoint} (hw : w.1 ≠ 0) :
    Function.Bijective (fderiv ℂ secondAffineMap w) := by
  have h₁ := (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt (x := w)
  have h₂ := (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt (x := w)
  have h := ((h₁.mul h₂).prodMk h₁).fderiv
  change Function.Bijective (fderiv ℂ (fun x : AffinePoint => (x.1 * x.2, x.1)) w)
  change fderiv ℂ (fun x : AffinePoint => (x.1 * x.2, x.1)) w = _ at h
  rw [h]
  constructor
  · intro x y hxy
    have hx : x.1 = y.1 := by
      have hh := congrArg Prod.snd hxy
      exact hh
    have hy : w.1 * x.2 + w.2 * x.1 = w.1 * y.2 + w.2 * y.1 :=
      congrArg Prod.fst hxy
    rw [hx, add_left_inj, mul_right_inj' hw] at hy
    exact Prod.ext hx hy
  · intro y
    refine ⟨(y.2, (y.1 - w.2 * y.2) / w.1), ?_⟩
    refine Prod.ext ?_ rfl
    change w.1 * ((y.1 - w.2 * y.2) / w.1) + w.2 * y.2 = y.1
    field_simp
    ring

private lemma first_pullback {d : ℕ} {a : Coefficients d} (ha : doubleAtCenter a)
    (w : AffinePoint) : w.1 ^ 2 * blowupEquation a .overFirst w =
      planeEquation a .affine (firstAffineMap w) := by
  simp only [blowupEquation, planeEquation, homogeneousEquation, firstAffineMap,
    one_pow, mul_one, Finset.mul_sum, mul_pow]
  apply Finset.sum_congr rfl
  intro ij _
  by_cases hij : ij.val.1.val + ij.val.2.val < 2
  · simp [ha ij hij]
  · calc
      _ = a ij * (w.1 ^ 2 * w.1 ^ (ij.val.1.val + ij.val.2.val - 2)) * w.2 ^ ij.val.2.val := by ring
      _ = _ := by rw [← pow_add, show 2 + (ij.val.1.val + ij.val.2.val - 2) =
        ij.val.1.val + ij.val.2.val by omega, pow_add]; ring

private lemma second_pullback {d : ℕ} {a : Coefficients d} (ha : doubleAtCenter a)
    (w : AffinePoint) : w.1 ^ 2 * blowupEquation a .overSecond w =
      planeEquation a .affine (secondAffineMap w) := by
  simp only [blowupEquation, planeEquation, homogeneousEquation, secondAffineMap,
    one_pow, mul_one, Finset.mul_sum, mul_pow]
  apply Finset.sum_congr rfl
  intro ij _
  by_cases hij : ij.val.1.val + ij.val.2.val < 2
  · simp [ha ij hij]
  · calc
      _ = a ij * (w.1 ^ 2 * w.1 ^ (ij.val.1.val + ij.val.2.val - 2)) * w.2 ^ ij.val.1.val := by ring
      _ = _ := by rw [← pow_add, show 2 + (ij.val.1.val + ij.val.2.val - 2) =
        ij.val.1.val + ij.val.2.val by omega, pow_add]; ring


private lemma homogeneous_analytic {d : ℕ} (a : Coefficients d)
    {x y z : AffinePoint → ℂ} {w : AffinePoint}
    (hx : AnalyticAt ℂ x w) (hy : AnalyticAt ℂ y w) (hz : AnalyticAt ℂ z w) :
    AnalyticAt ℂ (fun q => homogeneousEquation a (x q) (y q) (z q)) w := by
  unfold homogeneousEquation
  apply Finset.analyticAt_fun_sum
  intro ij _
  exact ((analyticAt_const.mul (hx.pow _)).mul (hy.pow _)).mul (hz.pow _)

private lemma planeEquation_analytic {d : ℕ} (a : Coefficients d) (c : PlaneChart)
    (w : AffinePoint) : AnalyticAt ℂ (planeEquation a c) w := by
  have h₁ : AnalyticAt ℂ (fun z : AffinePoint => z.1) w :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt w
  have h₂ : AnalyticAt ℂ (fun z : AffinePoint => z.2) w :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt w
  cases c
  · exact homogeneous_analytic a h₁ h₂ analyticAt_const
  · exact homogeneous_analytic a analyticAt_const h₁ h₂
  · exact homogeneous_analytic a h₁ analyticAt_const h₂

private lemma off_axis_pullback {χ f g : AffinePoint → ℂ} {w : AffinePoint}
    {A : AffinePoint → AffinePoint} (hw : w.1 ≠ 0) (hA : AnalyticAt ℂ A w)
    (hAi : Function.Bijective (fderiv ℂ A w)) (hf : AnalyticAt ℂ f (A w))
    (he : ∀ v, v.1 ^ 2 * g v = f (A v)) :
    (singularAt g w ↔ singularAt f (A w)) ∧
      (hasTypeAt χ f (A w) → hasTypeAt χ g w) := by
  let b : AffinePoint → ℂ := fun v => (v.1 ^ 2)⁻¹
  have hb : AnalyticAt ℂ b w :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt w |>.pow 2).inv (pow_ne_zero 2 hw)
  have hb0 : b w ≠ 0 := inv_ne_zero (pow_ne_zero 2 hw)
  have hEq : g =ᶠ[𝓝 w] fun v => b v * f (A v) := by
    filter_upwards [((ContinuousLinearMap.fst ℂ ℂ ℂ).continuous.continuousAt (x := w)).eventually_ne hw]
      with v hv
    change v.1 ≠ 0 at hv
    change g v = (v.1 ^ 2)⁻¹ * f (A v)
    rw [← he, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hv), one_mul]
  constructor
  · have hc := singular_mul_comp_iff hf.differentiableAt rfl hA.differentiableAt hAi.2
      hb.differentiableAt hb0
    unfold singularAt at hc ⊢
    rw [hEq.fderiv_eq, hEq.eq_of_nhds]
    exact hc
  · intro ht
    obtain ⟨c, u, hca, hc0, hc, hua, hu0, hu⟩ := hasType_mul_comp ht rfl hA hAi hb hb0
    exact ⟨c, u, hca, hc0, hc, hua, hu0, hEq.trans hu⟩

private lemma off_first {χ : AffinePoint → ℂ} {d : ℕ} {a : Coefficients d}
    (ha : doubleAtCenter a) {w : AffinePoint} (hw : w.1 ≠ 0) :
    (singularAt (blowupEquation a .overFirst) w ↔
      singularAt (planeEquation a .affine) (firstAffineMap w)) ∧
      (hasTypeAt χ (planeEquation a .affine) (firstAffineMap w) →
        hasTypeAt χ (blowupEquation a .overFirst) w) :=
  off_axis_pullback hw (firstAffineMap_analytic w) (firstAffineMap_bijective hw)
    (planeEquation_analytic a .affine _) (first_pullback ha)

private lemma off_second {χ : AffinePoint → ℂ} {d : ℕ} {a : Coefficients d}
    (ha : doubleAtCenter a) {w : AffinePoint} (hw : w.1 ≠ 0) :
    (singularAt (blowupEquation a .overSecond) w ↔
      singularAt (planeEquation a .affine) (secondAffineMap w)) ∧
      (hasTypeAt χ (planeEquation a .affine) (secondAffineMap w) →
        hasTypeAt χ (blowupEquation a .overSecond) w) :=
  off_axis_pullback hw (secondAffineMap_analytic w) (secondAffineMap_bijective hw)
    (planeEquation_analytic a .affine _) (second_pullback ha)


private def axis (i : Fin 2) : AffinePoint := if i = 0 then (1, 0) else (0, 1)

private def coord (z : AffinePoint) (i : Fin 2) : ℂ := if i = 0 then z.1 else z.2

private lemma multilinear_diagonal {n : ℕ} (p : ContinuousMultilinearMap ℂ
    (fun _ : Fin n => AffinePoint) ℂ) :
    ∃ a : Fin (n+1) → ℂ, ∀ z : AffinePoint,
      p (fun _ => z) = ∑ j : Fin (n+1), a j * z.1 ^ (j : ℕ) * z.2 ^ (n - (j : ℕ)) := by
  classical
  let count (v : Fin n → Fin 2) : Fin (n+1) :=
    ⟨(Finset.univ.filter fun i => v i = 0).card,
      Nat.lt_succ_of_le (by simpa using Finset.card_filter_le Finset.univ (fun i => v i = 0))⟩
  refine ⟨fun j => ∑ v with count v = j, p (fun i => axis (v i)), fun z => ?_⟩
  have hz : (∑ j : Fin 2, coord z j • axis j) = z := by
    simp [Fin.sum_univ_two, coord, axis]
  calc
    p (fun _ => z) = ∑ v : Fin n → Fin 2, p (fun i => coord z (v i) • axis (v i)) := by
      exact (congrArg (fun q : AffinePoint => p (fun _ => q)) hz).symm.trans
        (p.toMultilinearMap.map_sum (fun _ j => coord z j • axis j))
    _ = ∑ v : Fin n → Fin 2, p (fun i => axis (v i)) *
        z.1 ^ (count v : ℕ) * z.2 ^ (n - (count v : ℕ)) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [show p (fun i => coord z (v i) • axis (v i)) =
          (∏ i, coord z (v i)) * p (fun i => axis (v i)) from
        p.toMultilinearMap.map_smul_univ (fun i => coord z (v i)) (fun i => axis (v i))]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => v i = 0)]
      have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => v i = 0)
      have h₁ : (∏ i with v i = 0, coord z (v i)) = z.1 ^ (count v : ℕ) := by
        rw [← Finset.prod_const]
        apply Finset.prod_congr rfl
        intro i hi
        simp [coord, (Finset.mem_filter.mp hi).2]
      have h₂ : (∏ i with ¬ v i = 0, coord z (v i)) = z.2 ^ (n - (count v : ℕ)) := by
        have he : (Finset.univ.filter fun i => ¬ v i = 0).card = n - (count v : ℕ) := by
          simp only [Finset.card_univ, Fintype.card_fin] at hc
          change _ = n - (Finset.univ.filter fun i => v i = 0).card
          omega
        rw [← he, ← Finset.prod_const]
        apply Finset.prod_congr rfl
        intro i hi
        simp [coord, (Finset.mem_filter.mp hi).2]
      rw [h₁, h₂]
      ring
    _ = _ := by
      rw [← Finset.sum_fiberwise Finset.univ count]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Finset.mem_univ, Finset.filter_true]
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v hv
      rw [(Finset.mem_filter.mp hv).2]

private lemma analytic_square_root_normalized {u : AffinePoint → ℂ} {z : AffinePoint}
    (hu : AnalyticAt ℂ u z) (hu0 : u z ≠ 0) :
    ∃ v : AffinePoint → ℂ, AnalyticAt ℂ v z ∧ ∀ w, v w ^ 2 = u w := by
  let c := (u z) ^ ((2 : ℂ)⁻¹)
  let v := fun w => c * (u w / u z) ^ ((2 : ℂ)⁻¹)
  refine ⟨v, ?_, ?_⟩
  · have hquot : AnalyticAt ℂ (fun w => u w / u z) z := hu.div analyticAt_const hu0
    have hbranch : u z / u z ∈ Complex.slitPlane := by simp [hu0]
    exact analyticAt_const.mul (hquot.cpow analyticAt_const hbranch)
  · intro w
    simp only [v, mul_pow, Complex.cpow_ofNat_inv_pow, c]
    field_simp


private lemma dimension_le_of_poly_product {ι : Type} [Fintype ι]
    {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] [Nontrivial R] {k : ℕ}
    (φ : R →ₐ[ℂ] (ι → MvPolynomial (Fin k) ℂ)) (hφ : Function.Injective φ) :
    ringKrullDim R ≤ (k : WithBot ℕ∞) := by
  classical
  obtain ⟨s, e, he, hint⟩ := exists_integral_inj_algHom_of_fg ℂ R
  let f := φ.comp e
  have hf : Function.Injective f := hφ.comp he
  have hcomponent : ∃ i : ι, Function.Injective
      ((Pi.evalAlgHom ℂ (fun _ : ι => MvPolynomial (Fin k) ℂ) i).comp f) := by
    by_contra! h
    have hp : ∀ i : ι, ∃ p : MvPolynomial (Fin s) ℂ, p ≠ 0 ∧ f p i = 0 := by
      intro i
      let fi := (Pi.evalAlgHom ℂ (fun _ : ι => MvPolynomial (Fin k) ℂ) i).comp f
      have hn : ¬ Function.Injective fi := h i
      simp only [Function.Injective, not_forall, _root_.not_imp] at hn
      obtain ⟨p, q, heq, hne⟩ := hn
      exact ⟨p - q, sub_ne_zero.mpr hne, by
        change fi (p - q) = 0
        rw [map_sub, heq, sub_self]⟩
    choose p hp₀ hp₁ using hp
    have hz : f (∏ i, p i) = 0 := by
      funext i
      rw [map_prod, Finset.prod_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (hp₁ i)
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => hp₀ i) (hf (hz.trans (map_zero f).symm))
  obtain ⟨i, hi⟩ := hcomponent
  have hs := trdeg_le_of_injective _ hi
  have hsk : s ≤ k := by
    simpa [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id] using hs
  have hdim : ringKrullDim R ≤ ringKrullDim (MvPolynomial (Fin s) ℂ) := by
    letI : Algebra (MvPolynomial (Fin s) ℂ) R := e.toRingHom.toAlgebra
    refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap e.toRingHom) ?_
    intro I J hij
    have hlt : I.asIdeal < J.asIdeal := hij
    letI : I.asIdeal.IsPrime := I.isPrime
    obtain ⟨hle, x, hxJ, hxI⟩ := SetLike.lt_iff_le_and_exists.mp hlt
    exact Ideal.comap_lt_comap_of_integral_mem_sdiff hle ⟨hxJ, hxI⟩ (hint x)
  exact hdim.trans (by simpa [ringKrullDim_eq_zero_of_field] using
    (show (s : WithBot ℕ∞) ≤ (k : WithBot ℕ∞) by exact_mod_cast hsk))

private lemma dimension_le_of_polynomial_cover {σ ι : Type} [Finite σ] [Fintype ι] [Nonempty ι]
    {k : ℕ} {S : Set (σ → ℂ)} (P : ι → σ → MvPolynomial (Fin k) ℂ)
    (hS : ∀ a ∈ S, ∃ i : ι, ∃ v : Fin k → ℂ, ∀ j : σ, a j = MvPolynomial.eval v (P i j)) :
    ringKrullDim (MvPolynomial σ ℂ ⧸ MvPolynomial.vanishingIdeal ℂ S) ≤ (k : WithBot ℕ∞) := by
  classical
  let f : MvPolynomial σ ℂ →ₐ[ℂ] (ι → MvPolynomial (Fin k) ℂ) :=
    AlgHom.pi fun i => MvPolynomial.aeval (P i)
  have hker : RingHom.ker f ≤ MvPolynomial.vanishingIdeal ℂ S := by
    intro q hq
    change f q = 0 at hq
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro a ha
    obtain ⟨i, v, hv⟩ := hS a ha
    have he : MvPolynomial.aeval a =
        (MvPolynomial.aeval v).comp (MvPolynomial.aeval (P i)) := by
      ext j
      simpa [MvPolynomial.aeval_eq_eval] using hv j
    rw [he]
    change MvPolynomial.eval v (f q i) = 0
    rw [hq]
    simp
  letI : Nontrivial (MvPolynomial σ ℂ ⧸ RingHom.ker f) :=
    Ideal.Quotient.nontrivial_iff.mpr (RingHom.ker_ne_top f)
  exact (ringKrullDim_le_of_surjective (Ideal.Quotient.factor hker)
    (Ideal.Quotient.factor_surjective hker)).trans
    (dimension_le_of_poly_product (Ideal.kerLiftAlg f) (Ideal.kerLiftAlg_injective f))


private lemma family_onBlowup {d n : ℕ} (hd : 3 ≤ d) (r : ℂ) (b : High d → ℂ)
    (p : Fin n → AffinePoint) (hb : residualFirst b (0, r) ≠ 0)
    (hp : throughPoints (familyCoefficients r b) p)
    (hs : ∀ c w, singularAt (planeEquation (familyCoefficients r b) c) w →
      c = .affine ∧ w = 0) :
    Projectivization.mk ℂ (familyCoefficients r b) (family_nonzero hd r b) ∈
      onBlowup (d := d) counterEquation p := by
  refine ⟨_, family_nonzero hd r b, rfl, family_double r b, hp, .overFirst, (0, r),
    family_exceptional_type hd r b hb, ?_⟩
  intro c w hc
  cases c
  · obtain ⟨u,t⟩ := w
    by_cases hu : u = 0
    · subst u
      rw [family_exceptional_first hd r b t hc]
    · have hs' := (off_first (χ := counterEquation) (family_double r b) hu).1.mp hc
      exact (hu (congrArg Prod.fst (hs .affine _ hs').2)).elim
  · obtain ⟨u,t⟩ := w
    by_cases hu : u = 0
    · subst u
      exact family_exceptional_second hd r b t hc
    · have hs' := (off_second (χ := counterEquation) (family_double r b) hu).1.mp hc
      exact (hu (congrArg Prod.snd (hs .affine _ hs').2)).elim
  · exact PlaneChart.noConfusion (hs .first w hc).1
  · exact PlaneChart.noConfusion (hs .second w hc).1


private lemma open_solutions_of_parameter_derivative
    {P A V : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {F : P × A → V} {p₀ : P} {a₀ : A}
    (hs : ContDiffAt ℂ 1 F (p₀, a₀)) (hz : F (p₀, a₀) = 0)
    (hi : Function.Bijective (fderiv ℂ (fun a => F (p₀, a)) a₀))
    {G : Set A} (hG : G ∈ 𝓝 a₀) :
    ∃ U : Set P, IsOpen U ∧ p₀ ∈ U ∧ ∀ p ∈ U, ∃ a ∈ G, F (p, a) = 0 := by
  let D := (fderiv ℂ F (p₀, a₀)).comp (ContinuousLinearMap.inr ℂ P A)
  have hd : fderiv ℂ (fun a => F (p₀, a)) a₀ = D := by
    have H : HasFDerivAt (fun a : A => (p₀, a)) (ContinuousLinearMap.inr ℂ P A) a₀ :=
      (hasFDerivAt_const p₀ a₀).prodMk (hasFDerivAt_id a₀)
    exact (hs.differentiableAt one_ne_zero |>.hasFDerivAt.comp a₀ H).fderiv
  have hD : Function.Bijective D := hd ▸ hi
  let e := ContinuousLinearEquiv.ofBijective D
    (LinearMap.ker_eq_bot.mpr hD.1) (LinearMap.range_eq_top.mpr hD.2)
  have hinv : D.IsInvertible := by
    have he : (e : A →L[ℂ] V) = D := ContinuousLinearEquiv.coe_ofBijective ..
    rw [← he]
    exact ContinuousLinearMap.isInvertible_equiv
  let ψ := hs.implicitFunction one_ne_zero hinv
  have hψ : Tendsto ψ (𝓝 p₀) (𝓝 a₀) := by
    have hC := hs.hasStrictFDerivAt_implicitFunction one_ne_zero hinv
    have hE := hs.implicitFunction_apply_self one_ne_zero hinv
    change ψ p₀ = a₀ at hE
    have ht : Tendsto ψ (𝓝 p₀) (𝓝 (ψ p₀)) := hC.continuousAt.tendsto
    rwa [hE] at ht
  have hp := hs.eventually_apply_implicitFunction one_ne_zero hinv
  have hh : ∀ᶠ p in 𝓝 p₀, ∃ a ∈ G, F (p,a) = 0 := by
    filter_upwards [hψ.eventually hG, hp] with p hg hzero
    exact ⟨ψ p, hg, hzero.trans hz⟩
  obtain ⟨U, hU, ho, hmem⟩ := eventually_nhds_iff.mp hh
  exact ⟨U, ho, hmem, hU⟩


private abbrev FamilyParameters (d : ℕ) := ℂ × (High d → ℂ)

private def familyGood (d : ℕ) : Set (FamilyParameters d) :=
  { a | residualFirst a.2 (0, a.1) ≠ 0 ∧
    ∀ c w, singularAt (planeEquation (familyCoefficients a.1 a.2) c) w →
      c = .affine ∧ w = 0 }

private def familyIncidence {d n : ℕ} (u : (Fin n → AffinePoint) × FamilyParameters d) :
    Fin n → ℂ :=
  fun i => planeEquation (familyCoefficients u.2.1 u.2.2) .affine (u.1 i)

private lemma familyIncidence_smooth {d n : ℕ}
    (u : (Fin n → AffinePoint) × FamilyParameters d) :
    ContDiffAt ℂ 1 familyIncidence u := by
  apply contDiffAt_pi.mpr
  intro i
  simp only [familyIncidence, planeEquation, homogeneousEquation, one_pow, mul_one]
  apply ContDiffAt.sum
  intro ij _
  unfold familyCoefficients
  by_cases h₁ : 4 ≤ expDegree ij
  · simp only [dif_pos h₁]
    fun_prop
  · simp only [dif_neg h₁]
    by_cases h₂ : expDegree ij = 3
    · simp only [if_pos h₂]
      fun_prop
    · simp only [if_neg h₂]
      fun_prop

private lemma extra_open_of_regular_fiber (d : ℕ) (hd : 3 ≤ d)
    (p₀ : Fin (markCount d) → AffinePoint) (a₀ : FamilyParameters d)
    (hg : familyGood d ∈ 𝓝 a₀) (he : familyIncidence (p₀, a₀) = 0)
    (hi : Function.Bijective (fderiv ℂ (fun a => familyIncidence (p₀, a)) a₀)) :
    ∃ U : Set (Fin (markCount d) → AffinePoint),
      IsOpen U ∧ U.Nonempty ∧ ∀ p ∈ U,
        ∃ C ∈ onBlowup (d := d) counterEquation p, C ∉ inPlane (d := d) counterEquation p := by
  obtain ⟨U, ho, hp₀, hg'⟩ := open_solutions_of_parameter_derivative
    (familyIncidence_smooth (p₀, a₀)) he hi hg
  refine ⟨U, ho, ⟨p₀, hp₀⟩, fun p hp => ?_⟩
  obtain ⟨a, ha, hzero⟩ := hg' p hp
  exact ⟨_, family_onBlowup hd a.1 a.2 p ha.1 (congrFun hzero) ha.2,
    family_not_inPlane hd a.1 a.2 p⟩

private lemma finite_power_critical (k d : ℕ) (hk : 0 < k) (hd : k < d) :
    ({z : ℂ | (d : ℂ) * z^(d-1) + (k : ℂ) * z^(k-1) = 0}).Finite := by
  let p : Polynomial ℂ := Polynomial.C (d : ℂ) * Polynomial.X^(d-1) +
    Polynomial.C (k : ℂ) * Polynomial.X^(k-1)
  have hp : p ≠ 0 := by
    intro h
    have h' := congrArg (fun q : Polynomial ℂ => q.coeff (d-1)) h
    have hn : d-1 ≠ k-1 := by omega
    have hdn : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    simpa [p, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hn, Ne.symm hn, hdn] using h'
  simpa [p, Polynomial.IsRoot] using Polynomial.finite_setOfPred_isRoot hp

private lemma power_critical_nonzero_value {k d : ℕ} (hk : 0 < k) (hd : k < d)
    {z : ℂ} (hz : z ≠ 0)
    (h : (d : ℂ) * z^(d-1) + (k : ℂ) * z^(k-1) = 0) :
    z^d + z^k ≠ 0 := by
  intro hzero
  have h₁ : (d : ℂ) * z^d + (k : ℂ) * z^k = 0 := by
    have H := congrArg (fun w : ℂ => w * z) h
    rw [add_mul, mul_assoc, mul_assoc, ← pow_succ, ← pow_succ,
      show d-1+1 = d by omega, show k-1+1 = k by omega, zero_mul] at H
    exact H
  have he : ((d : ℂ) - k) * z^k = 0 := by linear_combination (d : ℂ) * hzero - h₁
  have hdk : (d : ℂ) ≠ (k : ℂ) := by exact_mod_cast (ne_of_gt hd)
  exact (mul_ne_zero (sub_ne_zero.mpr hdk) (pow_ne_zero _ hz)) he

private lemma separated_powers_base (d : ℕ) (hd : 4 < d) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x y : ℂ,
      y^d + y^3 + c * (x^d + x^4) = 0 →
      (d : ℂ) * x^(d-1) + 4 * x^3 = 0 →
      (d : ℂ) * y^(d-1) + 3 * y^2 = 0 →
      x = 0 ∧ y = 0 := by
  let Sx := {x : ℂ | (d : ℂ) * x^(d-1) + 4 * x^3 = 0}
  let Sy := {y : ℂ | (d : ℂ) * y^(d-1) + 3 * y^2 = 0}
  have hx : Sx.Finite := finite_power_critical 4 d (by decide) hd
  have hy : Sy.Finite := finite_power_critical 3 d (by decide) (by omega)
  let B := (fun z : ℂ × ℂ => -(z.2^d + z.2^3) / (z.1^d + z.1^4)) '' (Sx ×ˢ Sy)
  have hb : B.Finite := (hx.prod hy).image _
  obtain ⟨c, hc⟩ := (hb.insert 0).exists_notMem
  have hn : c ≠ 0 := fun he => hc (he ▸ mem_insert 0 B)
  refine ⟨c, hn, fun x y hzero hx' hy' => ?_⟩
  have hx0 : x = 0 := by
    by_contra hx0
    have hxn := power_critical_nonzero_value (k := 4) (d := d) (by decide) hd hx0 hx'
    have hl : c = -(y^d + y^3) / (x^d + x^4) := by
      apply (eq_div_iff hxn).mpr
      linear_combination hzero
    exact hc (mem_insert_of_mem _ ⟨(x,y), ⟨hx', hy'⟩, hl.symm⟩)
  refine ⟨hx0, ?_⟩
  by_contra hy0
  have hyn := power_critical_nonzero_value (k := 3) (d := d) (by decide) (by omega) hy0 hy'
  exact hyn (by simpa [hx0, zero_pow (show d ≠ 0 by omega)] using hzero)

private def smallExponentEquiv {d : ℕ} (hd : 3 ≤ d) :
    {ij : Exponents d // expDegree ij < 4} ≃ Exponents 3 where
  toFun ij := by
    have h := ij.property
    unfold expDegree at h
    exact ⟨(⟨ij.val.val.1.val, by omega⟩, ⟨ij.val.val.2.val, by omega⟩), by
      change ij.val.val.1.val + ij.val.val.2.val ≤ 3
      omega⟩
  invFun ij := by
    have h := ij.property
    exact ⟨⟨(⟨ij.val.1.val, by omega⟩, ⟨ij.val.2.val, by omega⟩), by
      change ij.val.1.val + ij.val.2.val ≤ d
      omega⟩, by unfold expDegree; dsimp; omega⟩
  left_inv ij := by rcases ij with ⟨⟨⟨⟨i, _⟩, ⟨j, _⟩⟩, _⟩, _⟩; rfl
  right_inv ij := by rcases ij with ⟨⟨⟨i, _⟩, ⟨j, _⟩⟩, _⟩; rfl

private lemma familyParameters_finrank (d : ℕ) (hd : 3 ≤ d) :
    Module.finrank ℂ (FamilyParameters d) = markCount d := by
  classical
  have hsmall : Fintype.card {ij : Exponents d // expDegree ij < 4} = 10 :=
    (Fintype.card_congr (smallExponentEquiv hd)).trans (by decide)
  have hH : Fintype.card (High d) = Fintype.card (Exponents d) - 10 := by
    rw [← hsmall, ← Fintype.card_subtype_compl]
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun ij => by omega)
  have hle : 10 ≤ Fintype.card (Exponents d) := by
    rw [← hsmall]
    exact Fintype.card_le_of_injective _ Subtype.val_injective
  rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card, hH]
  unfold markCount
  omega

private lemma family_affine {d : ℕ} (hd : 3 ≤ d) (r : ℂ) (b : High d → ℂ) (z : AffinePoint) :
    planeEquation (familyCoefficients r b) .affine z =
      (z.2 - r * z.1)^3 +
      ∑ ij : High d, b ij * (z.1 ^ ij.val.val.1.val * z.2 ^ ij.val.val.2.val) := by
  simp only [planeEquation, homogeneousEquation, one_pow, mul_one]
  simp_rw [mul_assoc]
  rw [family_sum hd]
  congr 1
  norm_num [cubicCoefficient, cubicIndex, Fin.sum_univ_succ]
  ring

private def tangentEvaluation {d : ℕ} (z : AffinePoint) : FamilyParameters d →L[ℂ] ℂ :=
  (-3 * z.1 * z.2^2) • ContinuousLinearMap.fst ℂ ℂ (High d → ℂ) +
  ∑ ij : High d, (z.1 ^ ij.val.val.1.val * z.2 ^ ij.val.val.2.val) •
    ((ContinuousLinearMap.proj ij : (High d → ℂ) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.snd ℂ ℂ (High d → ℂ)))

private lemma family_fderiv_at_zero {d n : ℕ} (hd : 3 ≤ d) (p : Fin n → AffinePoint)
    (b : High d → ℂ) (v : FamilyParameters d) (i : Fin n) :
    fderiv ℂ (fun a => familyIncidence (p,a)) (0,b) v i = tangentEvaluation (p i) v := by
  have h (j : Fin n) :
      HasFDerivAt (fun a : FamilyParameters d => familyIncidence (p,a) j)
        (tangentEvaluation (p j)) (0,b) := by
    let z := p j
    simp only [familyIncidence, family_affine hd]
    have H : HasFDerivAt (fun a : FamilyParameters d => (z.2 - a.1 * z.1)^3)
        ((-3 * z.1 * z.2^2) • ContinuousLinearMap.fst ℂ ℂ (High d → ℂ)) (0,b) := by
      have h₁ := (hasFDerivAt_fst (𝕜 := ℂ) (p := ((0 : ℂ), b))).mul_const z.1
      have h₂ := (hasFDerivAt_const z.2 ((0 : ℂ),b)).sub h₁
      refine (h₂.pow 3).congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro v
      simp <;> ring
    have H' : HasFDerivAt (fun a : FamilyParameters d => ∑ ij : High d,
        a.2 ij * (z.1 ^ ij.val.val.1.val * z.2 ^ ij.val.val.2.val))
        (∑ ij : High d, (z.1 ^ ij.val.val.1.val * z.2 ^ ij.val.val.2.val) •
          ((ContinuousLinearMap.proj ij : (High d → ℂ) →L[ℂ] ℂ).comp
            (ContinuousLinearMap.snd ℂ ℂ (High d → ℂ)))) (0,b) := by
      apply HasFDerivAt.fun_sum
      intro ij _
      let T := (ContinuousLinearMap.proj ij : (High d → ℂ) →L[ℂ] ℂ).comp
        (ContinuousLinearMap.snd ℂ ℂ (High d → ℂ))
      exact T.hasFDerivAt.mul_const _
    exact H.add H'
  rw [(hasFDerivAt_pi.mpr h).fderiv]
  rfl

private lemma finite_separating_evaluations {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {α : Type} (l : α → Module.Dual ℂ V)
    (h : ∀ v, (∀ a, l a v = 0) → v = 0) :
    ∃ p : Fin (Module.finrank ℂ V) → α, Function.Bijective (fun v i => l (p i) v) := by
  classical
  let W := Submodule.span ℂ (range l)
  have hw : W.dualCoannihilator = ⊥ := by
    refine le_antisymm (fun v hv => ?_) bot_le
    change v = 0
    apply h
    intro a
    exact (Submodule.mem_dualCoannihilator v).mp hv (l a) (Submodule.subset_span (mem_range_self a))
  have hd := Subspace.finrank_add_finrank_dualCoannihilator_eq W
  rw [hw, finrank_bot, add_zero] at hd
  have htop : W = ⊤ := Submodule.eq_top_of_finrank_eq
    (hd.trans (Subspace.dual_finrank_eq : Module.finrank ℂ (Module.Dual ℂ V) = _).symm)
  let b := Module.Basis.ofSpan (s := range l) htop.ge
  letI := b.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 ℂ (Module.Dual ℂ V))
  have hcard := (Module.finrank_eq_card_basis b).symm.trans
    (Subspace.dual_finrank_eq : Module.finrank ℂ (Module.Dual ℂ V) = _)
  let e := Fintype.equivFinOfCardEq hcard
  have hr : ∀ i, b (e.symm i) ∈ range l :=
    fun i => Module.Basis.ofSpan_subset htop.ge (mem_range_self (e.symm i))
  choose p hp using hr
  let L := LinearMap.pi (fun i => l (p i))
  have hinj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    refine le_antisymm (fun v hv => ?_) bot_le
    change v = 0
    apply h
    intro a
    let E : Module.Dual ℂ V →ₗ[ℂ] ℂ := Module.Dual.eval ℂ V v
    change l a ∈ LinearMap.ker E
    have hb : Submodule.span ℂ (range b) ≤ LinearMap.ker E := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      rw [← show l (p (e i)) = b i by simpa using hp (e i)]
      exact congrFun (LinearMap.mem_ker.mp hv) (e i)
    rw [b.span_eq] at hb
    exact hb Submodule.mem_top
  have hf : Module.finrank ℂ V = Module.finrank ℂ (Fin (Module.finrank ℂ V) → ℂ) := by
    simp [Module.finrank_fintype_fun_eq_card]
  exact ⟨p, hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hf).mp hinj⟩

private lemma regular_family_fiber_of_separation (d : ℕ) (hd : 3 ≤ d)
    (b : High d → ℂ) (hg : familyGood d ∈ 𝓝 (0,b))
    (hs : ∀ v : FamilyParameters d,
      (∀ z : AffinePoint, planeEquation (familyCoefficients 0 b) .affine z = 0 →
        tangentEvaluation z v = 0) → v = 0) :
    ∃ (p₀ : Fin (markCount d) → AffinePoint) (a₀ : FamilyParameters d),
      familyGood d ∈ 𝓝 a₀ ∧ familyIncidence (p₀, a₀) = 0 ∧
      Function.Bijective (fderiv ℂ (fun a => familyIncidence (p₀, a)) a₀) := by
  let Z := {z : AffinePoint // planeEquation (familyCoefficients 0 b) .affine z = 0}
  obtain ⟨q, hq⟩ := finite_separating_evaluations
    (fun z : Z => (tangentEvaluation z.val).toLinearMap)
    (fun v hv => hs v (fun z hz => hv ⟨z,hz⟩))
  let e : Fin (markCount d) ≃ Fin (Module.finrank ℂ (FamilyParameters d)) :=
    finCongr (familyParameters_finrank d hd).symm
  let p₀ : Fin (markCount d) → AffinePoint := fun i => (q (e i)).val
  refine ⟨p₀, (0,b), hg, funext (fun i => (q (e i)).property), ?_⟩
  have hqt : Function.Bijective (fun (v : FamilyParameters d) i => tangentEvaluation (q i).val v) := by
    simpa only [ContinuousLinearMap.coe_coe] using hq
  have hb := (e.symm.arrowCongr (Equiv.refl ℂ)).bijective.comp hqt
  have he : (fun v => fderiv ℂ (fun a => familyIncidence (p₀, a)) (0,b) v) =
      (e.symm.arrowCongr (Equiv.refl ℂ)) ∘ (fun v i => tangentEvaluation (q i).val v) := by
    funext v i
    rw [family_fderiv_at_zero hd]
    simp [p₀, Equiv.arrowCongr]
  change Function.Bijective (fun v => fderiv ℂ (fun a => familyIncidence (p₀, a)) (0,b) v)
  rw [he]
  exact hb


private def highIndex {d i j : ℕ} (h₁ : 4 ≤ i+j) (h₂ : i+j ≤ d) : High d :=
  ⟨⟨(⟨i, by omega⟩, ⟨j, by omega⟩), h₂⟩, h₁⟩

private def baseHigh (d : ℕ) (hd : 4 ≤ d) (c : ℂ) : High d → ℂ :=
  Pi.single (highIndex (i := 0) (j := d) (by omega) (by omega)) 1 +
  Pi.single (highIndex (i := d) (j := 0) (by omega) (by omega)) c +
  Pi.single (highIndex (i := 4) (j := 0) (by omega) (by omega)) c

private lemma baseHigh_sum {d : ℕ} (hd : 4 ≤ d) (c : ℂ) (w : High d → ℂ) :
    (∑ ij, baseHigh d hd c ij * w ij) =
      w (highIndex (i := 0) (j := d) (by omega) (by omega)) +
      c * w (highIndex (i := d) (j := 0) (by omega) (by omega)) +
      c * w (highIndex (i := 4) (j := 0) (by omega) (by omega)) := by
  classical
  simp [baseHigh, Pi.single_apply, add_mul, Finset.sum_add_distrib, ite_mul]

private lemma base_homogeneous {d : ℕ} (hd : 4 ≤ d) (c x y z : ℂ) :
    homogeneousEquation (familyCoefficients 0 (baseHigh d hd c)) x y z =
      y^d + y^3 * z^(d-3) + c * (x^d + x^4 * z^(d-4)) := by
  unfold homogeneousEquation
  simp_rw [mul_assoc]
  rw [family_sum (by omega), baseHigh_sum]
  norm_num [highIndex, cubicCoefficient, cubicIndex, Fin.sum_univ_succ]
  ring

private lemma base_affine {d : ℕ} (hd : 4 ≤ d) (c : ℂ) (z : AffinePoint) :
    planeEquation (familyCoefficients 0 (baseHigh d hd c)) .affine z =
      z.2^d + z.2^3 + c * (z.1^d + z.1^4) := by
  simp [planeEquation, base_homogeneous hd]

private lemma base_residualFirst {d : ℕ} (hd : 4 ≤ d) (c : ℂ) (z : AffinePoint) :
    residualFirst (baseHigh d hd c) z = z.1^(d-4) * (z.2^d + c) + c := by
  unfold residualFirst
  simp_rw [mul_assoc]
  rw [baseHigh_sum]
  simp [highIndex, expDegree]
  ring

private lemma tangentEvaluation_apply {d : ℕ} (z : AffinePoint) (v : FamilyParameters d) :
    tangentEvaluation z v = -3 * z.1 * z.2^2 * v.1 +
      ∑ ij : High d, (z.1 ^ ij.val.val.1.val * z.2 ^ ij.val.val.2.val) * v.2 ij := by
  simp [tangentEvaluation]

private def tangentCoefficients {d : ℕ} (hd : 3 ≤ d) (v : FamilyParameters d) :
    Coefficients d := fun ij =>
  if h : 4 ≤ expDegree ij then v.2 ⟨ij,h⟩
  else if ij = cubicIndex hd 1 then -3 * v.1 else 0

private lemma tangentCoefficients_affine {d : ℕ} (hd : 3 ≤ d) (v : FamilyParameters d)
    (z : AffinePoint) : planeEquation (tangentCoefficients hd v) .affine z =
      tangentEvaluation z v := by
  classical
  rw [tangentEvaluation_apply]
  let high := Finset.univ.filter (fun ij : Exponents d => 4 ≤ expDegree ij)
  have hm (ij : Exponents d) : ij ∈ high ↔ 4 ≤ expDegree ij := by simp [high]
  simp only [planeEquation, homogeneousEquation, one_pow, mul_one, mul_assoc]
  rw [← Finset.sum_compl_add_sum (s := high)]
  congr 1
  · have hc : ¬ 4 ≤ expDegree (cubicIndex hd 1) := by rw [cubicIndex_degree]; decide
    rw [Finset.sum_eq_single (cubicIndex hd 1)]
    · have hi : (cubicIndex hd 1).val.1.val = 1 := rfl
      have hj : (cubicIndex hd 1).val.2.val = 2 := rfl
      simp only [tangentCoefficients, dif_neg hc, if_pos rfl, if_true, hi, hj, pow_one]
      ring
    · intro ij hij hne
      rw [Finset.mem_compl, hm] at hij
      simp [tangentCoefficients, hij, hne]
    · simp [hm, hc]
  · rw [Finset.sum_subtype high hm]
    apply Finset.sum_congr rfl
    intro ij _
    simp [tangentCoefficients, ij.property, mul_comm, mul_left_comm, mul_assoc]

private def zeroJet {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → ℂ) (x : E) : Prop := f x = 0 ∧ fderiv ℂ f x = 0

private lemma zeroJet_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {x : E} (h : f =ᶠ[𝓝 x] g) : zeroJet f x ↔ zeroJet g x := by
  simp only [zeroJet, h.fderiv_eq, h.eq_of_nhds]

private lemma zeroJet_mul_comp {E V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {f : V → ℂ} {A : E → V} {b : E → ℂ}
    {x : E} (hf : DifferentiableAt ℂ f (A x)) (hA : DifferentiableAt ℂ A x)
    (hb : DifferentiableAt ℂ b x) (hz : zeroJet f (A x)) :
    zeroJet (fun u => b u * f (A u)) x := by
  refine ⟨by change b x * f (A x) = 0; rw [hz.1, mul_zero], ?_⟩
  change fderiv ℂ (b * (f ∘ A)) x = 0
  rw [(hb.hasFDerivAt.mul (hf.hasFDerivAt.comp x hA.hasFDerivAt)).fderiv]
  ext u
  simp [hz.1, hz.2]

private lemma zeroJet_comp {E V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {f : V → ℂ} {A : E → V} {x : E}
    (hf : DifferentiableAt ℂ f (A x)) (hA : DifferentiableAt ℂ A x) (hz : zeroJet f (A x)) :
    zeroJet (f ∘ A) x := by
  refine ⟨hz.1, ?_⟩
  rw [(hf.hasFDerivAt.comp x hA.hasFDerivAt).fderiv, hz.2]
  simp

private lemma eventually_no_zeroJet {A E : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {F : A × E → ℂ} {a : A} {K : Set E}
    (hs : ContDiff ℂ 1 F) (hk : IsCompact K) (h : ∀ w ∈ K, ¬ zeroJet (fun u => F (a,u)) w) :
    ∀ᶠ b in 𝓝 a, ∀ w ∈ K, ¬ zeroJet (fun u => F (b,u)) w := by
  let T := ContinuousLinearMap.inr ℂ A E
  have he (u : A × E) : fderiv ℂ (fun w => F (u.1,w)) u.2 = (fderiv ℂ F u).comp T := by
    have H : HasFDerivAt (fun w : E => (u.1,w)) T u.2 :=
      (hasFDerivAt_const u.1 u.2).prodMk (hasFDerivAt_id u.2)
    exact ((hs.differentiable one_ne_zero u).hasFDerivAt.comp u.2 H).fderiv
  have hcont : Continuous (fun u : A × E => (fderiv ℂ F u).comp T) := by
    exact (ContinuousLinearMap.compL ℂ E (A × E) ℂ |>.flip T).continuous.comp
      (hs.continuous_fderiv one_ne_zero)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let B : Set (A × K) := {u | zeroJet (fun w => F (u.1,w)) u.2.val}
  have hB : IsClosed B := by
    let L : A × K → A × E := fun u => (u.1,u.2.val)
    have hL : Continuous L := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    have h₁ : IsClosed {u : A × E | F u = 0} := isClosed_eq hs.continuous continuous_const
    have h₂ : IsClosed {u : A × E | (fderiv ℂ F u).comp T = 0} :=
      isClosed_eq hcont continuous_const
    convert (h₁.inter h₂).preimage hL using 1
    ext u
    change (F (u.1, u.2.val) = 0 ∧ fderiv ℂ (fun w => F (u.1,w)) u.2.val = 0) ↔ _
    rw [he (u.1,u.2.val)]
    rfl
  have ho : IsOpen (Prod.fst '' B)ᶜ := (isClosedMap_fst_of_compactSpace _ hB).isOpen_compl
  have ha : a ∈ (Prod.fst '' B)ᶜ := by
    rintro ⟨⟨_,w⟩, hb, rfl⟩
    exact h w.val w.property hb
  filter_upwards [ho.mem_nhds ha] with b hb w hw hz
  exact hb ⟨(b,⟨w,hw⟩), hz, rfl⟩

private abbrev HomPoint := ℂ × (ℂ × ℂ)

private def homFun {d : ℕ} (a : Coefficients d) (v : HomPoint) : ℂ :=
  homogeneousEquation a v.1 v.2.1 v.2.2

private lemma homFun_scale {d : ℕ} (a : Coefficients d) (k : ℂ) (v : HomPoint) :
    homFun a (k • v) = k^d * homFun a v := by
  simp only [homFun, homogeneousEquation, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Finset.mul_sum, mul_pow]
  apply Finset.sum_congr rfl
  intro ij _
  have hi := ij.property
  change ij.val.1.val + ij.val.2.val ≤ d at hi
  rw [show k ^ d = k ^ ij.val.1.val * k ^ ij.val.2.val *
      k ^ (d - (ij.val.1.val + ij.val.2.val)) by rw [← pow_add, ← pow_add, Nat.add_sub_of_le hi]]
  ring

private lemma homFamily_smooth {d : ℕ} :
    ContDiff ℂ 1 (fun u : FamilyParameters d × HomPoint =>
      homFun (familyCoefficients u.1.1 u.1.2) u.2) := by
  simp only [homFun, homogeneousEquation]
  apply ContDiff.sum
  intro ij _
  unfold familyCoefficients
  by_cases h₁ : 4 ≤ expDegree ij
  · simp only [dif_pos h₁]
    fun_prop
  · simp only [dif_neg h₁]
    by_cases h₂ : expDegree ij = 3
    · simp only [if_pos h₂]
      fun_prop
    · simp only [if_neg h₂]
      fun_prop

private lemma homFamily_diff {d : ℕ} (a : FamilyParameters d) (v : HomPoint) :
    DifferentiableAt ℂ (homFun (familyCoefficients a.1 a.2)) v := by
  exact (homFamily_smooth (d := d)).differentiable one_ne_zero (a,v) |>.comp v
    ((differentiableAt_const a).prodMk differentiableAt_id)

private def chartDenom (c : PlaneChart) (v : HomPoint) : ℂ :=
  match c with
  | .affine => v.2.2
  | .first => v.1
  | .second => v.2.1

private def chartEmbed (c : PlaneChart) (w : AffinePoint) : HomPoint :=
  match c with
  | .affine => (w.1, w.2, 1)
  | .first => (1, w.1, w.2)
  | .second => (w.1, 1, w.2)

private def chartProject (c : PlaneChart) (v : HomPoint) : AffinePoint :=
  match c with
  | .affine => (v.1 / v.2.2, v.2.1 / v.2.2)
  | .first => (v.2.1 / v.1, v.2.2 / v.1)
  | .second => (v.1 / v.2.1, v.2.2 / v.2.1)

private lemma chartProject_diff (c : PlaneChart) (v : HomPoint) (h : chartDenom c v ≠ 0) :
    DifferentiableAt ℂ (chartProject c) v := by
  cases c <;> simp only [chartDenom] at h <;> unfold chartProject <;> fun_prop

private lemma chartDenom_diff (c : PlaneChart) (v : HomPoint) :
    DifferentiableAt ℂ (chartDenom c) v := by
  cases c <;> unfold chartDenom <;> fun_prop

private lemma chartEmbed_diff (c : PlaneChart) (w : AffinePoint) :
    DifferentiableAt ℂ (chartEmbed c) w := by
  cases c <;> unfold chartEmbed <;> fun_prop

private lemma homFun_embed {d : ℕ} (a : Coefficients d) (c : PlaneChart) :
    homFun a ∘ chartEmbed c = planeEquation a c := by
  cases c <;> rfl

private lemma homFun_chart {d : ℕ} (a : Coefficients d) (c : PlaneChart) (v : HomPoint)
    (h : chartDenom c v ≠ 0) : homFun a v =
      chartDenom c v ^ d * planeEquation a c (chartProject c v) := by
  simp only [← homFun_embed, Function.comp_apply, ← homFun_scale]
  congr 1
  cases c <;> simp [chartDenom] at h <;>
    simp [chartDenom, chartProject, chartEmbed, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, mul_div_cancel₀, h] <;> field_simp

private lemma zeroJet_hom_of_chart {d : ℕ} (a : Coefficients d) (c : PlaneChart)
    (v : HomPoint) (h : chartDenom c v ≠ 0)
    (hz : singularAt (planeEquation a c) (chartProject c v)) : zeroJet (homFun a) v := by
  have he : homFun a =ᶠ[𝓝 v] fun u => chartDenom c u ^ d * planeEquation a c (chartProject c u) := by
    filter_upwards [(chartDenom_diff c v).continuousAt.eventually_ne h] with u hu
    exact homFun_chart a c u hu
  exact (zeroJet_congr he).mpr (zeroJet_mul_comp
    (planeEquation_analytic a c _).differentiableAt (chartProject_diff c v h)
    ((chartDenom_diff c v).pow d) hz)

private lemma zeroJet_chart_of_hom {d : ℕ} (a : FamilyParameters d) (c : PlaneChart)
    (w : AffinePoint) (hz : zeroJet (homFun (familyCoefficients a.1 a.2)) (chartEmbed c w)) :
    singularAt (planeEquation (familyCoefficients a.1 a.2) c) w := by
  have H := zeroJet_comp (homFamily_diff a _) (chartEmbed_diff c w) hz
  rwa [homFun_embed] at H

private lemma zeroJet_hom_scale {d : ℕ} (a : FamilyParameters d) (v : HomPoint)
    (k : ℂ) (hk : k ≠ 0) (h : zeroJet (homFun (familyCoefficients a.1 a.2)) v) :
    zeroJet (homFun (familyCoefficients a.1 a.2)) (k • v) := by
  let f := homFun (familyCoefficients a.1 a.2)
  let A : HomPoint → HomPoint := fun p => k⁻¹ • p
  have hAv : A (k • v) = v := by simp [A, smul_smul, inv_mul_cancel₀ hk]
  have he : f = (fun p => k^d * f (A p)) := by
    funext p
    rw [← homFun_scale]
    simp [f, A, smul_smul, mul_inv_cancel₀ hk]
  have hd : DifferentiableAt ℂ A (k • v) := by unfold A; fun_prop
  have hz : zeroJet f (A (k • v)) := by rw [hAv]; exact h
  exact (zeroJet_congr (Filter.EventuallyEq.of_eq he)).mpr
    (zeroJet_mul_comp (homFamily_diff a _) hd (differentiableAt_const _) hz)

private lemma base_affine_nonsing {d : ℕ} (hd : 4 < d) {c : ℂ} (hc : c ≠ 0)
    (hcrit : ∀ x y : ℂ, y^d + y^3 + c * (x^d + x^4) = 0 →
      (d : ℂ) * x^(d-1) + 4 * x^3 = 0 → (d : ℂ) * y^(d-1) + 3 * y^2 = 0 →
      x = 0 ∧ y = 0)
    (w : AffinePoint) (h : singularAt
      (planeEquation (familyCoefficients 0 (baseHigh d hd.le c)) .affine) w) : w = 0 := by
  let f (z : AffinePoint) := z.2^d + z.2^3 + c * (z.1^d + z.1^4)
  have hEq : planeEquation (familyCoefficients 0 (baseHigh d hd.le c)) .affine = f :=
    funext (base_affine hd.le c)
  rw [hEq] at h
  let D₁ := ContinuousLinearMap.fst ℂ ℂ ℂ
  let D₂ := ContinuousLinearMap.snd ℂ ℂ ℂ
  have H : HasFDerivAt f _ w :=
    ((D₂.hasFDerivAt.pow d).add (D₂.hasFDerivAt.pow 3)).add
      (((D₁.hasFDerivAt.pow d).add (D₁.hasFDerivAt.pow 4)).const_mul c)
  have he := H.fderiv.symm.trans h.2
  have hx := DFunLike.congr_fun he (1, 0)
  have hy := DFunLike.congr_fun he (0, 1)
  simp [D₁,D₂] at hx hy
  have hcx : c * ((d : ℂ) * w.1^(d-1) + 4*w.1^3) = 0 := by rw [mul_add]; exact hx
  have hxy := hcrit w.1 w.2 h.1 ((mul_eq_zero.mp hcx).resolve_left hc) hy
  exact Prod.ext hxy.1 hxy.2

private lemma base_hom_nonsing {d : ℕ} (hd : 4 < d) {c : ℂ} (hc : c ≠ 0)
    (haff : ∀ w, singularAt
      (planeEquation (familyCoefficients 0 (baseHigh d hd.le c)) .affine) w → w = 0)
    (v : HomPoint) (hv : v.1 ≠ 0 ∨ v.2.1 ≠ 0) :
    ¬ zeroJet (homFun (familyCoefficients 0 (baseHigh d hd.le c))) v := by
  let a : FamilyParameters d := (0,baseHigh d hd.le c)
  let F := homFun (familyCoefficients a.1 a.2)
  intro hzero
  by_cases hz : v.2.2 = 0
  · have hD : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    rcases hv with hx | hy
    · let A : ℂ → HomPoint := fun x => (x,v.2.1,0)
      have hav : A v.1 = v := Prod.ext rfl (Prod.ext rfl hz.symm)
      have hA : DifferentiableAt ℂ A v.1 := by unfold A; fun_prop
      have hZ := zeroJet_comp (homFamily_diff a (A v.1)) hA (hav ▸ hzero)
      have hEq : F ∘ A = fun x => v.2.1^d + c*x^d := by
        funext x
        simp [F, A, a, homFun, base_homogeneous hd.le, zero_pow (show d-3 ≠ 0 by omega),
          zero_pow (show d-4 ≠ 0 by omega)]
      rw [hEq] at hZ
      have hh := ((hasDerivAt_pow d v.1).const_mul c).const_add (v.2.1^d)
      have hder := hh.deriv.symm.trans (show deriv (fun x : ℂ => v.2.1^d + c*x^d) v.1 = 0 by
        simp [deriv, hZ.2])
      exact (mul_ne_zero hc (mul_ne_zero hD (pow_ne_zero _ hx))) hder
    · let A : ℂ → HomPoint := fun y => (v.1,y,0)
      have hav : A v.2.1 = v := Prod.ext rfl (Prod.ext rfl hz.symm)
      have hA : DifferentiableAt ℂ A v.2.1 := by unfold A; fun_prop
      have hZ := zeroJet_comp (homFamily_diff a (A v.2.1)) hA (hav ▸ hzero)
      have hEq : F ∘ A = fun y => y^d + c*v.1^d := by
        funext y
        simp [F, A, a, homFun, base_homogeneous hd.le, zero_pow (show d-3 ≠ 0 by omega),
          zero_pow (show d-4 ≠ 0 by omega)]
      rw [hEq] at hZ
      have hh := (hasDerivAt_pow d v.2.1).add_const (c*v.1^d)
      have hder := hh.deriv.symm.trans (show deriv (fun y : ℂ => y^d + c*v.1^d) v.2.1 = 0 by
        simp [deriv, hZ.2])
      exact (mul_ne_zero hD (pow_ne_zero _ hy)) hder
  · let w := chartProject .affine v
    have hw : chartEmbed .affine w = v.2.2⁻¹ • v := by
      simp [chartEmbed, w, chartProject, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, div_eq_mul_inv, mul_comm, mul_inv_cancel₀ hz]
    have h := zeroJet_hom_scale a v v.2.2⁻¹ (inv_ne_zero hz) hzero
    rw [← hw] at h
    have hwz := haff w (zeroJet_chart_of_hom a .affine w h)
    have hx : v.1 = 0 := (div_eq_zero_iff.mp (congrArg Prod.fst hwz)).resolve_right hz
    have hy : v.2.1 = 0 := (div_eq_zero_iff.mp (congrArg Prod.snd hwz)).resolve_right hz
    exact hv.elim (fun hn => hn hx) (fun hn => hn hy)

private def strictFirst {d : ℕ} (a : FamilyParameters d) (w : AffinePoint) : ℂ :=
  (w.2 - a.1)^3 + w.1 * residualFirst a.2 w

private def strictSecond {d : ℕ} (a : FamilyParameters d) (w : AffinePoint) : ℂ :=
  (1 - a.1*w.2)^3 + w.1 * residualSecond a.2 w

private lemma strictFirst_smooth {d : ℕ} :
    ContDiff ℂ 1 (fun u : FamilyParameters d × AffinePoint => strictFirst u.1 u.2) := by
  unfold strictFirst residualFirst
  apply ContDiff.add (by fun_prop)
  apply ContDiff.mul (by fun_prop)
  apply ContDiff.sum
  intro ij _
  fun_prop

private lemma strictSecond_smooth {d : ℕ} :
    ContDiff ℂ 1 (fun u : FamilyParameters d × AffinePoint => strictSecond u.1 u.2) := by
  unfold strictSecond residualSecond
  apply ContDiff.add (by fun_prop)
  apply ContDiff.mul (by fun_prop)
  apply ContDiff.sum
  intro ij _
  fun_prop

private lemma strictFirst_sing_iff {d : ℕ} (hd : 3 ≤ d) (a : FamilyParameters d)
    (w : AffinePoint) (hw : w.1 ≠ 0) : singularAt (strictFirst a) w ↔
      singularAt (planeEquation (familyCoefficients a.1 a.2) .affine) (firstAffineMap w) := by
  have h := (off_first (χ := counterEquation) (family_double a.1 a.2) hw).1
  have he : blowupEquation (familyCoefficients a.1 a.2) .overFirst =
      fun w => w.1 * strictFirst a w := funext (family_overFirst hd a.1 a.2)
  rw [he] at h
  have hs : DifferentiableAt ℂ (strictFirst a) w := by
    exact strictFirst_smooth.differentiable one_ne_zero (a,w) |>.comp w
      ((differentiableAt_const a).prodMk differentiableAt_id)
  have hmul := singular_mul_comp_iff (f := strictFirst a) (b := Prod.fst) (A := id)
    hs rfl differentiableAt_id (by rw [fderiv_id]; exact fun x => ⟨x, rfl⟩)
    differentiableAt_fst hw
  exact hmul.symm.trans h

private lemma strictSecond_sing_iff {d : ℕ} (hd : 3 ≤ d) (a : FamilyParameters d)
    (w : AffinePoint) (hw : w.1 ≠ 0) : singularAt (strictSecond a) w ↔
      singularAt (planeEquation (familyCoefficients a.1 a.2) .affine) (secondAffineMap w) := by
  have h := (off_second (χ := counterEquation) (family_double a.1 a.2) hw).1
  have he : blowupEquation (familyCoefficients a.1 a.2) .overSecond =
      fun w => w.1 * strictSecond a w := funext (family_overSecond hd a.1 a.2)
  rw [he] at h
  have hs : DifferentiableAt ℂ (strictSecond a) w := by
    exact strictSecond_smooth.differentiable one_ne_zero (a,w) |>.comp w
      ((differentiableAt_const a).prodMk differentiableAt_id)
  have hmul := singular_mul_comp_iff (f := strictSecond a) (b := Prod.fst) (A := id)
    hs rfl differentiableAt_id (by rw [fderiv_id]; exact fun x => ⟨x, rfl⟩)
    differentiableAt_fst hw
  exact hmul.symm.trans h

private lemma base_strictFirst_nonsing {d : ℕ} (hd : 4 < d) {c : ℂ} (hc : c ≠ 0)
    (haff : ∀ w, singularAt
      (planeEquation (familyCoefficients 0 (baseHigh d hd.le c)) .affine) w → w = 0)
    (w : AffinePoint) : ¬ singularAt (strictFirst (0,baseHigh d hd.le c)) w := by
  intro h
  by_cases hw : w.1 = 0
  · have h2 : w.2 = 0 := by
      have H := h.1
      simpa [strictFirst, hw] using H
    have hEq : strictFirst (0,baseHigh d hd.le c) = fun z =>
        z.2^3 + z.1 * residualFirst (baseHigh d hd.le c) z := by
      funext z
      simp [strictFirst]
    rw [hEq] at h
    let D₁ := ContinuousLinearMap.fst ℂ ℂ ℂ
    let D₂ := ContinuousLinearMap.snd ℂ ℂ ℂ
    have H := ((D₂.hasFDerivAt (x := w)).pow 3).add
      ((D₁.hasFDerivAt (x := w)).mul
        (residualFirst_analytic (baseHigh d hd.le c) w).differentiableAt.hasFDerivAt)
    have he := H.fderiv.symm.trans h.2
    have hx := DFunLike.congr_fun he (1,0)
    have hd4 : d - 4 ≠ 0 := by omega
    apply hc
    simpa [D₁, D₂, hw, h2, base_residualFirst hd.le, zero_pow hd4] using hx
  · exact hw (congrArg Prod.fst (haff _ ((strictFirst_sing_iff (d := d) (by omega) (0, baseHigh d hd.le c) w hw).mp h)))

private lemma base_strictSecond_nonsing {d : ℕ} (hd : 4 < d) {c : ℂ}
    (haff : ∀ w, singularAt
      (planeEquation (familyCoefficients 0 (baseHigh d hd.le c)) .affine) w → w = 0)
    (w : AffinePoint) : ¬ singularAt (strictSecond (0,baseHigh d hd.le c)) w := by
  intro h
  by_cases hw : w.1 = 0
  · have H := h.1
    simp [strictSecond, hw] at H
  · exact hw (congrArg Prod.snd (haff _ ((strictSecond_sing_iff (d := d) (by omega) (0, baseHigh d hd.le c) w hw).mp h)))

private def exteriorChart : Set HomPoint :=
  Metric.closedBall 0 1 ∩ {v | max ‖v.1‖ ‖v.2.1‖ = 1}

private lemma exteriorChart_compact : IsCompact exteriorChart := by
  apply (isCompact_closedBall (0 : HomPoint) 1).of_isClosed_subset _ Set.inter_subset_left
  exact Metric.isClosed_closedBall.inter (isClosed_eq
    (continuous_fst.norm.max (continuous_fst.comp continuous_snd).norm) continuous_const)

private lemma divided_norm_le_one {x y : ℂ} (hy : y ≠ 0) (h : ‖x‖ ≤ ‖y‖) :
    ‖x / y‖ ≤ 1 := by
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hy), one_mul]
  exact h

private lemma exterior_normalize (v : HomPoint) (hne : v.1 ≠ 0 ∨ v.2.1 ≠ 0)
    (hz : ‖v.2.2‖ ≤ max ‖v.1‖ ‖v.2.1‖) : ∃ k : ℂ, k ≠ 0 ∧ k • v ∈ exteriorChart := by
  have hm : 0 < max ‖v.1‖ ‖v.2.1‖ := by
    rcases hne with h | h
    · exact (norm_pos_iff.mpr h).trans_le (le_max_left _ _)
    · exact (norm_pos_iff.mpr h).trans_le (le_max_right _ _)
  have hnorm : ‖v‖ = max ‖v.1‖ ‖v.2.1‖ := by
    rw [Prod.norm_def, Prod.norm_def, ← max_assoc, max_eq_left hz]
  obtain ⟨z, hzm⟩ : ∃ z : ℂ, ‖z‖ = max ‖v.1‖ ‖v.2.1‖ := by
    rcases le_total ‖v.1‖ ‖v.2.1‖ with h | h
    · exact ⟨v.2.1, (max_eq_right h).symm⟩
    · exact ⟨v.1, (max_eq_left h).symm⟩
  have hzp : 0 < ‖z‖ := hzm ▸ hm
  refine ⟨z⁻¹, inv_ne_zero (norm_pos_iff.mp hzp), ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, hnorm, ← hzm,
      inv_mul_cancel₀ hzp.ne']
  · change max ‖z⁻¹ * v.1‖ ‖z⁻¹ * v.2.1‖ = 1
    simp only [norm_mul, norm_inv]
    rw [← mul_max_of_nonneg _ _ (inv_nonneg.mpr (norm_nonneg z)), ← hzm,
      inv_mul_cancel₀ hzp.ne']

private lemma regular_affine_small {d : ℕ} (hd : 3 ≤ d) (a : FamilyParameters d)
    (h₁ : ∀ w ∈ Metric.closedBall (0 : AffinePoint) 1, ¬ singularAt (strictFirst a) w)
    (h₂ : ∀ w ∈ Metric.closedBall (0 : AffinePoint) 1, ¬ singularAt (strictSecond a) w)
    (w : AffinePoint) (hw : w ≠ 0) (hx : ‖w.1‖ ≤ 1) (hy : ‖w.2‖ ≤ 1) :
    ¬ singularAt (planeEquation (familyCoefficients a.1 a.2) .affine) w := by
  intro hz
  rcases le_total ‖w.2‖ ‖w.1‖ with h | h
  · have hn : w.1 ≠ 0 := by
      intro he
      have hy0 : w.2 = 0 := norm_le_zero_iff.mp (by simpa [he] using h)
      exact hw (Prod.ext he hy0)
    let q : AffinePoint := (w.1, w.2 / w.1)
    have he : firstAffineMap q = w := by simp [firstAffineMap, q, mul_div_cancel₀, hn]
    have hq : q ∈ Metric.closedBall (0 : AffinePoint) 1 := by
      simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
      exact ⟨hx, divided_norm_le_one hn h⟩
    exact h₁ q hq ((strictFirst_sing_iff hd a q hn).mpr (he ▸ hz))
  · have hn : w.2 ≠ 0 := by
      intro he
      have hx0 : w.1 = 0 := norm_le_zero_iff.mp (by simpa [he] using h)
      exact hw (Prod.ext hx0 he)
    let q : AffinePoint := (w.2, w.1 / w.2)
    have he : secondAffineMap q = w := by simp [secondAffineMap, q, mul_div_cancel₀, hn]
    have hq : q ∈ Metric.closedBall (0 : AffinePoint) 1 := by
      simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
      exact ⟨hy, divided_norm_le_one hn h⟩
    exact h₂ q hq ((strictSecond_sing_iff hd a q hn).mpr (he ▸ hz))

private lemma regular_hom_of_compact {d : ℕ} (hd : 3 ≤ d) (a : FamilyParameters d)
    (hH : ∀ v ∈ exteriorChart, ¬ zeroJet (homFun (familyCoefficients a.1 a.2)) v)
    (h₁ : ∀ w ∈ Metric.closedBall (0 : AffinePoint) 1, ¬ singularAt (strictFirst a) w)
    (h₂ : ∀ w ∈ Metric.closedBall (0 : AffinePoint) 1, ¬ singularAt (strictSecond a) w)
    (v : HomPoint) (hne : v.1 ≠ 0 ∨ v.2.1 ≠ 0) :
    ¬ zeroJet (homFun (familyCoefficients a.1 a.2)) v := by
  intro hs
  by_cases he : ‖v.2.2‖ ≤ max ‖v.1‖ ‖v.2.1‖
  · obtain ⟨k, hk, hkv⟩ := exterior_normalize v hne he
    exact hH _ hkv (zeroJet_hom_scale a v k hk hs)
  · have hlt := lt_of_not_ge he
    have hz : v.2.2 ≠ 0 := norm_pos_iff.mp ((norm_nonneg v.1).trans_lt
      ((le_max_left ‖v.1‖ ‖v.2.1‖).trans_lt hlt))
    let w := chartProject .affine v
    have hw : chartEmbed .affine w = v.2.2⁻¹ • v := by
      simp [chartEmbed, w, chartProject, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, div_eq_mul_inv, mul_comm, mul_inv_cancel₀ hz]
    have hwne : w ≠ 0 := by
      intro h
      have hx : v.1 = 0 := (div_eq_zero_iff.mp (congrArg Prod.fst h)).resolve_right hz
      have hy : v.2.1 = 0 := (div_eq_zero_iff.mp (congrArg Prod.snd h)).resolve_right hz
      exact hne.elim (fun hn => hn hx) (fun hn => hn hy)
    have hx : ‖w.1‖ ≤ 1 := divided_norm_le_one hz ((le_max_left _ _).trans hlt.le)
    have hy : ‖w.2‖ ≤ 1 := divided_norm_le_one hz ((le_max_right _ _).trans hlt.le)
    have h := zeroJet_hom_scale a v v.2.2⁻¹ (inv_ne_zero hz) hs
    rw [← hw] at h
    exact regular_affine_small hd a h₁ h₂ w hwne hx hy (zeroJet_chart_of_hom a .affine w h)

private lemma base_familyGood {d : ℕ} (hd : 4 < d) {c : ℂ} (hc : c ≠ 0)
    (hcrit : ∀ x y : ℂ, y^d + y^3 + c * (x^d + x^4) = 0 →
      (d : ℂ) * x^(d-1) + 4 * x^3 = 0 → (d : ℂ) * y^(d-1) + 3 * y^2 = 0 →
      x = 0 ∧ y = 0) :
    familyGood d ∈ 𝓝 (0,baseHigh d hd.le c) := by
  let a₀ : FamilyParameters d := (0,baseHigh d hd.le c)
  have haff := base_affine_nonsing hd hc hcrit
  have hH := eventually_no_zeroJet homFamily_smooth exteriorChart_compact
    (a := a₀) (fun v hv => base_hom_nonsing hd hc haff v (by
      by_contra! he
      have h := hv.2
      change max ‖v.1‖ ‖v.2.1‖ = 1 at h
      simp [he.1, he.2] at h))
  have h₁ := eventually_no_zeroJet strictFirst_smooth (isCompact_closedBall (0 : AffinePoint) 1)
    (a := a₀) (fun w _ => base_strictFirst_nonsing hd hc haff w)
  have h₂ := eventually_no_zeroJet strictSecond_smooth (isCompact_closedBall (0 : AffinePoint) 1)
    (a := a₀) (fun w _ => base_strictSecond_nonsing hd haff w)
  have hU : Continuous (fun a : FamilyParameters d => residualFirst a.2 (0,a.1)) := by
    unfold residualFirst
    apply continuous_finset_sum
    intro ij _
    fun_prop
  have hU0 : residualFirst a₀.2 (0,a₀.1) ≠ 0 := by
    simpa [a₀, base_residualFirst hd.le, zero_pow (show d-4 ≠ 0 by omega)] using hc
  filter_upwards [hU.continuousAt.eventually_ne hU0, hH, h₁, h₂] with a hunit hHv h₁v h₂v
  refine ⟨hunit, fun C w hw => ?_⟩
  have hr := regular_hom_of_compact (by omega : 3 ≤ d) a hHv h₁v h₂v
  have hproj : chartProject C (chartEmbed C w) = w := by
    cases C <;> simp [chartProject, chartEmbed]
  have hden : chartDenom C (chartEmbed C w) ≠ 0 := by
    cases C <;> exact one_ne_zero
  have hs := zeroJet_hom_of_chart _ C _ hden (hproj ▸ hw)
  cases C with
  | affine =>
    refine ⟨rfl, ?_⟩
    by_contra hn
    apply hr (chartEmbed .affine w) _ hs
    change w.1 ≠ 0 ∨ w.2 ≠ 0
    by_contra! hz
    exact hn (Prod.ext hz.1 hz.2)
  | first => exact (hr (chartEmbed .first w) (Or.inl one_ne_zero) hs).elim
  | second => exact (hr (chartEmbed .second w) (Or.inr one_ne_zero) hs).elim

private def affineSlice {d : ℕ} (a : Coefficients d) (x : ℂ) : Polynomial ℂ :=
  ∑ ij : Exponents d, Polynomial.C (a ij * x ^ ij.val.1.val) * Polynomial.X ^ ij.val.2.val

private lemma affineSlice_eval {d : ℕ} (a : Coefficients d) (x y : ℂ) :
    (affineSlice a x).eval y = planeEquation a .affine (x,y) := by
  simp only [affineSlice, planeEquation, homogeneousEquation, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]

private lemma affineSlice_coeff_high {d : ℕ} (a : Coefficients d) (x : ℂ) {j : ℕ}
    (hj : d < j) : (affineSlice a x).coeff j = 0 := by
  classical
  rw [affineSlice, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro ij _
  have hi := ij.property
  change ij.val.1.val + ij.val.2.val ≤ d at hi
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (show j ≠ ij.val.2.val by omega), mul_zero]

private lemma affineSlice_coeff_top {d : ℕ} (hd : 4 ≤ d) (a : Coefficients d) (x : ℂ) :
    (affineSlice a x).coeff d =
      a (highIndex (i := 0) (j := d) (by omega) (by omega)).val := by
  classical
  let idy : Exponents d := (highIndex (i := 0) (j := d) (by omega) (by omega)).val
  rw [affineSlice, Polynomial.finsetSum_coeff, Finset.sum_eq_single idy]
  · simp [idy, highIndex, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  · intro ij _ hne
    have hj : ij.val.2.val ≠ d := by
      intro hh
      apply hne
      have h := ij.property
      change ij.val.1.val + ij.val.2.val ≤ d at h
      apply Subtype.ext
      apply Prod.ext <;> apply Fin.ext
      · change ij.val.1.val = 0
        omega
      · exact hh
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hj), mul_zero]
  · simp

private def powerFiber (d : ℕ) (a : ℂ) : Polynomial ℂ :=
  Polynomial.X^d + Polynomial.X^3 + Polynomial.C a

private lemma powerFiber_top (d : ℕ) (hd : 4 < d) (a : ℂ) :
    (powerFiber d a).coeff d = 1 := by
  simp [powerFiber, Polynomial.coeff_X_pow, Polynomial.coeff_C, show d ≠ 3 by omega,
    show d ≠ 0 by omega]

private lemma powerFiber_large (d : ℕ) (hd : 4 < d) (a : ℂ) {j : ℕ} (hj : d < j) :
    (powerFiber d a).coeff j = 0 := by
  simp [powerFiber, Polynomial.coeff_X_pow, Polynomial.coeff_C, show j ≠ d by omega,
    show j ≠ 3 by omega, show j ≠ 0 by omega]

private lemma powerFiber_distinct_roots (d : ℕ) (hd : 4 < d) (a : ℂ)
    (hs : ∀ y : ℂ, y^d + y^3 + a = 0 → (d : ℂ)*y^(d-1) + 3*y^2 ≠ 0) :
    (powerFiber d a).roots.toFinset.card = d := by
  classical
  let P := powerFiber d a
  have ht : P.coeff d = 1 := powerFiber_top d hd a
  have hn : P ≠ 0 := by intro hz; simpa [hz] using ht
  have hdeg : P.natDegree = d := le_antisymm
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => powerFiber_large d hd a hj))
    (Polynomial.le_natDegree_of_ne_zero (by rw [ht]; exact one_ne_zero))
  have hcard := (IsAlgClosed.splits P).natDegree_eq_card_roots
  have hnod : P.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro y
    rw [Polynomial.count_roots]
    by_contra! hm
    obtain ⟨hr, hder⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hn).mp hm
    have hy : y^d + y^3 + a = 0 := by simpa [P, powerFiber, Polynomial.IsRoot] using hr
    apply hs y hy
    have H : (d : ℂ) * y^(d-1) + (2+1)*y^2 = 0 := by
      simpa [P, powerFiber, Polynomial.IsRoot, Polynomial.derivative_X_pow,
        Polynomial.derivative_add] using hder
    linear_combination H
  rwa [Multiset.toFinset_card_of_nodup hnod, ← hcard]

private lemma finite_bad_fibers {d : ℕ} (hd : 4 < d) {c : ℂ} (hc : c ≠ 0) :
    ({x : ℂ | ∃ y : ℂ, (d : ℂ)*y^(d-1) + 3*y^2 = 0 ∧
      y^d + y^3 + c * (x^d + x^4) = 0}).Finite := by
  let Y := {y : ℂ | (d : ℂ)*y^(d-1) + 3*y^2 = 0}
  have hY : Y.Finite := finite_power_critical 3 d (by decide) (by omega)
  let f (y : ℂ) : Polynomial ℂ :=
    Polynomial.C c * (Polynomial.X^d + Polynomial.X^4) + Polynomial.C (y^d + y^3)
  have hf (y : ℂ) : f y ≠ 0 := by
    intro h
    have h' := congrArg (fun p : Polynomial ℂ => p.coeff d) h
    simpa only [f, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_C, Polynomial.coeff_zero, if_pos rfl, if_neg (show d ≠ 4 by omega),
      if_neg (show d ≠ 0 by omega), add_zero, mul_one, hc, if_true] using h'
  have HU : (⋃ y ∈ Y, {x : ℂ | (f y).IsRoot x}).Finite :=
    hY.biUnion (fun y _ => Polynomial.finite_setOfPred_isRoot (hf y))
  apply HU.subset
  rintro x ⟨y, hy, hx⟩
  apply Set.mem_iUnion₂.mpr
  refine ⟨y, hy, ?_⟩
  change (f y).eval x = 0
  simpa [f, add_comm] using hx

private lemma tangent_separation {d : ℕ} (hd : 4 < d) {c : ℂ} (hc : c ≠ 0)
    (v : FamilyParameters d)
    (hv : ∀ z : AffinePoint, planeEquation (familyCoefficients 0 (baseHigh d hd.le c))
      .affine z = 0 → tangentEvaluation z v = 0) : v = 0 := by
  classical
  let A := tangentCoefficients (by omega : 3 ≤ d) v
  let B := familyCoefficients 0 (baseHigh d hd.le c)
  let e : High d := highIndex (i := 0) (j := d) (by omega) (by omega)
  let α := A e.val
  let S := {x : ℂ | ∃ y : ℂ, (d : ℂ)*y^(d-1) + 3*y^2 = 0 ∧
    y^d + y^3 + c * (x^d + x^4) = 0}
  have hS : S.Finite := finite_bad_fibers hd hc
  have hslice (x : ℂ) (hx : x ∉ S) : affineSlice A x =
      Polynomial.C α * powerFiber d (c * (x^d + x^4)) := by
    let P := powerFiber d (c * (x^d + x^4))
    let Q := affineSlice A x - Polynomial.C α * P
    suffices hq : Q = 0 by exact sub_eq_zero.mp hq
    by_contra hn
    have hdeg : Q.natDegree < d := by
      apply (Polynomial.natDegree_lt_iff_degree_lt hn).mpr
      apply (Polynomial.degree_lt_iff_coeff_zero Q d).mpr
      intro j hj
      rcases hj.eq_or_lt with he | hlt
      · subst j
        simp [Q, P, affineSlice_coeff_top hd.le, Polynomial.coeff_C_mul, powerFiber_top d hd,
          α, e]
      · simp [Q, P, affineSlice_coeff_high A x hlt, Polynomial.coeff_C_mul, powerFiber_large d hd _ hlt]
    have hcard : P.roots.toFinset.card = d := powerFiber_distinct_roots d hd _
      (fun y hy hdy => hx ⟨y, hdy, hy⟩)
    have hsub : P.roots.toFinset ⊆ Q.roots.toFinset := by
      intro y hy
      have hy' := Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hy)
      change P.eval y = 0 at hy'
      have hb : planeEquation B .affine (x,y) = 0 := by
        rw [base_affine hd.le]
        simpa [P, powerFiber] using hy'
      have ha : (affineSlice A x).eval y = 0 := by
        rw [affineSlice_eval, tangentCoefficients_affine]
        exact hv _ hb
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_roots hn).mpr
      simp [Polynomial.IsRoot, Q, hy', ha]
    have hh := (Finset.card_le_card hsub).trans
      (Multiset.toFinset_card_le (m := Q.roots))
    exact (not_lt_of_ge (hcard ▸ hh.trans (Polynomial.card_roots' Q))) hdeg
  let sides : Fin 2 → Set ℂ := fun i => if i = 0 then Sᶜ else Set.univ
  have hpol : affinePolynomial A = MvPolynomial.C α * affinePolynomial B := by
    apply MvPolynomial.funext_set sides
    · intro i
      fin_cases i
      · simpa [sides] using hS.infinite_compl
      · simpa [sides] using (Set.infinite_univ : (Set.univ : Set ℂ).Infinite)
    · intro u hu
      have hx : u 0 ∉ S := by simpa [sides] using hu 0 (Set.mem_univ 0)
      have h := congrArg (Polynomial.eval (u 1)) (hslice (u 0) hx)
      simpa [affinePolynomial_eval, affineSlice_eval, powerFiber, B, base_affine hd.le] using h
  have hcoeff (ij : Exponents d) : A ij = α * B ij := by
    have H := congrArg (MvPolynomial.coeff (exponentVector ij)) hpol
    simpa [affinePolynomial_coeff, MvPolynomial.coeff_C_mul] using H
  have hα : α = 0 := by
    have H := hcoeff (cubicIndex (by omega : 3 ≤ d) 0)
    have ha : A (cubicIndex (by omega : 3 ≤ d) 0) = 0 := by
      have hne : cubicIndex (by omega : 3 ≤ d) 0 ≠ cubicIndex (by omega : 3 ≤ d) 1 :=
        (cubicIndex_injective _).ne (by decide)
      simp [A, tangentCoefficients, cubicIndex_degree, hne]
    rw [ha, show B (cubicIndex (by omega : 3 ≤ d) 0) = 1 from family_normalized _ _ _, mul_one] at H
    exact H.symm
  have ha (ij : Exponents d) : A ij = 0 := by simp [hcoeff ij, hα]
  apply Prod.ext
  · have H := ha (cubicIndex (by omega : 3 ≤ d) 1)
    have h : -3 * v.1 = 0 := by simpa [A, tangentCoefficients, cubicIndex_degree] using H
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  · funext ij
    simpa [A, tangentCoefficients, ij.property] using ha ij.val

private lemma regular_family_fiber (d : ℕ) (hd : 12 ≤ d) :
    ∃ (p₀ : Fin (markCount d) → AffinePoint) (a₀ : FamilyParameters d),
      familyGood d ∈ 𝓝 a₀ ∧ familyIncidence (p₀, a₀) = 0 ∧
      Function.Bijective (fderiv ℂ (fun a => familyIncidence (p₀, a)) a₀) := by
  obtain ⟨c, hc, hcrit⟩ := separated_powers_base d (by omega)
  apply regular_family_fiber_of_separation d (by omega) (baseHigh d (by omega) c)
  · exact base_familyGood (show 4 < d by omega) hc hcrit
  · exact tangent_separation (show 4 < d by omega) hc


private def scalarJet (n : ℕ) (f : ℂ → ℂ) : ℂ :=
  iteratedDeriv n f 0 / (n.factorial : ℂ)

private lemma scalarJet_mul (n : ℕ) {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    scalarJet n (fun t => f t * g t) =
      ∑ i ∈ Finset.range (n + 1), scalarJet i f * scalarJet (n - i) g := by
  unfold scalarJet
  rw [iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hle : i ≤ n := by simpa using (Finset.mem_range.mp hi)
  have hchoose : (n.choose i : ℂ) * i.factorial * (n - i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hn (j : ℕ) : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hn]
  linear_combination (iteratedDeriv i f 0 * iteratedDeriv (n-i) g 0) * hchoose

private lemma scalarJet_eq_of_error {f g r : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (hr : AnalyticAt ℂ r 0)
    {k n : ℕ} (hn : n < k)
    (h : ∀ᶠ t in 𝓝 0, f t = g t + t^k * r t) :
    scalarJet n f = scalarJet n g := by
  have he : (k : ℕ∞) ≤ analyticOrderAt (fun t => f t - g t) 0 := (natCast_le_analyticOrderAt (hf.fun_sub hg)).mpr
    ⟨r, hr, by filter_upwards [h] with t ht; rw [ht]; simp⟩
  have hz := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf.fun_sub hg)).mp he n hn
  rw [iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_eq_zero] at hz
  simp [scalarJet, hz]

private def jetRay (x : ℂ) : ℂ →L[ℂ] AffinePoint :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (x, 1)

private lemma jetRay_apply (x t : ℂ) : jetRay x t = (t * x, t) := by
  simp [jetRay, Prod.smul_mk, smul_eq_mul]

private lemma scalarJet_of_series {f : AffinePoint → ℂ}
    {p : FormalMultilinearSeries ℂ AffinePoint ℂ} (hp : HasFPowerSeriesAt f p 0)
    (n : ℕ) (x : ℂ) :
    scalarJet n (f ∘ jetRay x) = p n (fun _ => (x,1)) := by
  have h : HasFPowerSeriesAt (f ∘ jetRay x) (p.compContinuousLinearMap (jetRay x)) 0 :=
    (show HasFPowerSeriesAt f p (jetRay x 0) by simpa using hp).compContinuousLinearMap
  obtain ⟨r, hr⟩ := h
  rw [scalarJet, iteratedDeriv_eq_iteratedFDeriv, hr.iteratedFDeriv_eq_sum_of_completeSpace]
  simp only [FormalMultilinearSeries.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, jetRay_apply, one_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  change (n.factorial : ℂ) * p n (fun _ => jetRay x 1) / n.factorial = _
  rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), jetRay_apply, one_mul]

private lemma scalarJet_analytic_polynomial {f : AffinePoint → ℂ}
    (hf : AnalyticAt ℂ f 0) :
    ∃ q : ℕ → Polynomial ℂ, ∀ n x, (q n).eval x = scalarJet n (f ∘ jetRay x) := by
  obtain ⟨p, hp⟩ := hf
  choose a ha using fun n => multilinear_diagonal (p n)
  refine ⟨fun n => ∑ i : Fin (n+1), Polynomial.C (a n i) * Polynomial.X^(i : ℕ), ?_⟩
  intro n x
  rw [scalarJet_of_series hp]
  simpa [Polynomial.eval_finsetSum] using (ha n (x, 1)).symm

private def homogeneousSlice {d : ℕ} (a : Coefficients d) (n : ℕ) : Polynomial ℂ :=
  ∑ ij : Exponents d with ij.val.1.val + ij.val.2.val = n,
    Polynomial.C (a ij) * Polynomial.X ^ ij.val.1.val

private lemma homogeneousSlice_eval {d : ℕ} (a : Coefficients d) (n : ℕ) (x : ℂ) :
    (homogeneousSlice a n).eval x = scalarJet n (planeEquation a .affine ∘ jetRay x) := by
  have h : planeEquation a .affine ∘ jetRay x =
      fun t => ∑ ij : Exponents d, (a ij * x ^ ij.val.1.val) * t^(ij.val.1.val + ij.val.2.val) := by
    funext t
    simp only [Function.comp_apply, jetRay_apply, planeEquation, homogeneousEquation, one_pow, mul_one]
    apply Finset.sum_congr rfl
    intro ij _
    rw [mul_pow, pow_add]
    ring
  rw [h, scalarJet, iteratedDeriv_fun_sum (fun ij _ => by fun_prop), Finset.sum_div]
  simp only [homogeneousSlice, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ij _
  change _ = iteratedDeriv n ((a ij * x ^ ij.val.1.val) • (fun t : ℂ => t^(ij.val.1.val + ij.val.2.val))) 0 / _
  rw [iteratedDeriv_const_smul (by fun_prop), iteratedDeriv_fun_pow_zero]
  by_cases he : ij.val.1.val + ij.val.2.val = n
  · simp [he, Nat.factorial_ne_zero]
  · simp [he, Ne.symm he]

private def expAt {d i j : ℕ} (h : i + j ≤ d) : Exponents d :=
  ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), h⟩

private lemma homogeneousSlice_coeff {d i j : ℕ} (a : Coefficients d) (h : i + j ≤ d) :
    (homogeneousSlice a (i+j)).coeff i = a (expAt h) := by
  classical
  let e := expAt h
  rw [homogeneousSlice, Polynomial.finsetSum_coeff, Finset.sum_eq_single e]
  · simp [e, expAt, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  · intro b hb hne
    have hi : i ≠ b.val.1.val := by
      intro hi
      have hadd := (Finset.mem_filter.mp hb).2
      apply hne
      apply Subtype.ext
      apply Prod.ext <;> apply Fin.ext
      · exact hi.symm
      · change b.val.2.val = j
        omega
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hi, mul_zero]
  · simp [e, expAt]

private lemma polynomial_eq_of_eval_eq {p q : Polynomial ℂ}
    (h : ∀ x, p.eval x = q.eval x) : p = q :=
  p.eq_of_infinite_eval_eq q (Set.infinite_univ.mono fun x _ => h x)

private def lowCoeff {d : ℕ} (hd : 5 ≤ d) (i j : ℕ) (a : Coefficients d) : ℂ :=
  if h : i + j ≤ 5 then a (expAt (h.trans hd)) else 0

private lemma lowCoeff_eq_slice {d : ℕ} (hd : 5 ≤ d) (a : Coefficients d) (i j : ℕ)
    (h : i+j ≤ 5) : lowCoeff hd i j a = (homogeneousSlice a (i+j)).coeff i := by
  exact (dif_pos h).trans (homogeneousSlice_coeff a (h.trans hd)).symm

private def constrainedJets {d : ℕ} (hd : 5 ≤ d) (a : Coefficients d) (s : ℂ) : Prop :=
  lowCoeff hd 0 0 a = 0 ∧ lowCoeff hd 1 0 a = 0 ∧ lowCoeff hd 0 1 a = 0 ∧
  lowCoeff hd 1 1 a = 0 ∧ lowCoeff hd 0 2 a = 0 ∧ lowCoeff hd 0 3 a = 0 ∧
  lowCoeff hd 1 2 a = 2 * lowCoeff hd 2 0 a * s ∧
  lowCoeff hd 0 4 a = lowCoeff hd 2 0 a * s^2 ∧
  lowCoeff hd 0 5 a = s * lowCoeff hd 1 3 a - s^2 * lowCoeff hd 2 1 a

private lemma constrainedJets_of_slice {d : ℕ} (hd : 5 ≤ d) (a : Coefficients d)
    (q : ℕ → Polynomial ℂ) {l : ℂ} (hl : l ≠ 0)
    (h₀ : q 0 = 0) (h₁ : q 1 = Polynomial.C l * Polynomial.X)
    (h : ∀ n < 6, homogeneousSlice a n =
      ∑ i ∈ Finset.range (n+1), q i * q (n-i)) :
    constrainedJets hd a ((q 2).coeff 0 / l) := by
  have e₀ : homogeneousSlice a 0 = 0 := by simpa [h₀] using h 0 (by decide)
  have e₁ : homogeneousSlice a 1 = 0 := by simpa [Finset.sum_range_succ, h₀] using h 1 (by decide)
  have e₂ : homogeneousSlice a 2 = q 1 * q 1 := by
    simpa [Finset.sum_range_succ, h₀] using h 2 (by decide)
  have e₃ : homogeneousSlice a 3 = q 1 * q 2 + q 1 * q 2 := by
    simpa [Finset.sum_range_succ, h₀, mul_comm] using h 3 (by decide)
  have e₄ : homogeneousSlice a 4 = q 1 * q 3 + q 1 * q 3 + q 2 * q 2 := by
    simpa [Finset.sum_range_succ, h₀, mul_comm, add_comm, add_left_comm] using h 4 (by decide)
  have e₅ : homogeneousSlice a 5 = q 1 * q 4 + q 1 * q 4 + (q 2 * q 3 + q 2 * q 3) := by
    simpa [Finset.sum_range_succ, h₀, mul_comm, add_comm, add_left_comm, add_assoc] using h 5 (by decide)
  have hq (Q : Polynomial ℂ) (j : ℕ) : (q 1 * Q).coeff (j+1) = l * Q.coeff j := by
    rw [h₁, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
  have hz (Q : Polynomial ℂ) : (q 1 * Q).coeff 0 = 0 := by
    rw [h₁, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero, mul_zero]
  have hq0 (Q R : Polynomial ℂ) : (Q * R).coeff 0 = Q.coeff 0 * R.coeff 0 := by
    simpa using map_mul Polynomial.constantCoeff Q R
  have hq1 (Q R : Polynomial ℂ) :
      (Q * R).coeff 1 = Q.coeff 0 * R.coeff 1 + Q.coeff 1 * R.coeff 0 := by
    rw [Polynomial.coeff_mul]
    simp [Finset.Nat.antidiagonal_succ]
  have hlin : (q 1).coeff 1 = l := by simp [h₁, Polynomial.coeff_C_mul]
  have hconst : (q 1).coeff 0 = 0 := by simp [h₁, Polynomial.coeff_C_mul]
  unfold constrainedJets
  rw [lowCoeff_eq_slice hd a 0 0 (by decide), lowCoeff_eq_slice hd a 1 0 (by decide),
    lowCoeff_eq_slice hd a 0 1 (by decide), lowCoeff_eq_slice hd a 1 1 (by decide),
    lowCoeff_eq_slice hd a 0 2 (by decide), lowCoeff_eq_slice hd a 0 3 (by decide),
    lowCoeff_eq_slice hd a 1 2 (by decide), lowCoeff_eq_slice hd a 2 0 (by decide),
    lowCoeff_eq_slice hd a 0 4 (by decide), lowCoeff_eq_slice hd a 0 5 (by decide),
    lowCoeff_eq_slice hd a 1 3 (by decide), lowCoeff_eq_slice hd a 2 1 (by decide)]
  norm_num only at *
  simp only [e₀, e₁, e₂, e₃, e₄, e₅, Polynomial.coeff_zero,
    Polynomial.coeff_add, hq, hz, hq0, hq1, hlin, hconst, mul_zero, add_zero, zero_add,
    eq_self, true_and]
  exact ⟨by field_simp <;> ring, by field_simp <;> ring, by field_simp <;> ring⟩

private lemma constrainedJets_of_analytic {d : ℕ} (hd : 5 ≤ d) (a : Coefficients d)
    {H K U : AffinePoint → ℂ} (hH : AnalyticAt ℂ H 0) (hK : AnalyticAt ℂ K 0)
    (hU : AnalyticAt ℂ U 0) (hH0 : H 0 = 0) (hK0 : K 0 = 0)
    {l : ℂ} (hl : l ≠ 0) (hlin : ∀ x : ℂ, fderiv ℂ H 0 (x,1) = l*x)
    (hEq : ∀ᶠ w in 𝓝 0, planeEquation a .affine w = H w ^ 2 - U w * K w ^ 6) :
    ∃ s : ℂ, constrainedJets hd a s := by
  obtain ⟨q, hq⟩ := scalarJet_analytic_polynomial hH
  have h₀ : q 0 = 0 := by
    apply polynomial_eq_of_eval_eq
    intro x
    simp [hq, scalarJet, hH0]
  have h₁ : q 1 = Polynomial.C l * Polynomial.X := by
    apply polynomial_eq_of_eval_eq
    intro x
    have hR : HasDerivAt (H ∘ jetRay x) (fderiv ℂ H 0 (x,1)) 0 := by
      have he : jetRay x 0 = 0 := map_zero _
      have hD := hH.differentiableAt.hasFDerivAt
      rw [← he] at hD
      simpa only [he, ContinuousLinearMap.comp_apply, jetRay_apply, one_mul] using
        (hD.comp 0 (jetRay x).hasFDerivAt).hasDerivAt
    simp [hq, scalarJet, hR.deriv, hlin]
  refine ⟨_, constrainedJets_of_slice hd a q hl h₀ h₁ ?_⟩
  intro n hn
  apply polynomial_eq_of_eval_eq
  intro x
  let R := jetRay x
  have hRa : AnalyticAt ℂ R 0 := R.analyticAt _
  have hR0 : R 0 = 0 := map_zero _
  have hcomp {f : AffinePoint → ℂ} (hf : AnalyticAt ℂ f 0) :
      AnalyticAt ℂ (f ∘ R) 0 := (hR0 ▸ hf).comp hRa
  have hKa := hcomp hK
  have hKz : (K ∘ R) 0 = 0 := by simp [hR0, hK0]
  have hord : (1 : ℕ) ≤ analyticOrderAt (K ∘ R) 0 :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hKa).mpr fun i hi => by
      have : i = 0 := by omega
      simpa [this] using hKz
  obtain ⟨V, hV, hKV⟩ := (natCast_le_analyticOrderAt hKa).mp hord
  have he := (show Tendsto R (𝓝 0) (𝓝 0) by simpa [R] using R.continuous.tendsto 0).eventually hEq
  have hError : ∀ᶠ t in 𝓝 0, (planeEquation a .affine ∘ R) t =
      (H ∘ R) t * (H ∘ R) t + t^6 * (-(U ∘ R) t * (V t)^6) := by
    filter_upwards [he,hKV] with t ht hv
    change planeEquation a .affine (R t) = _
    simp only [sub_zero, pow_one, smul_eq_mul] at hv
    change K (R t) = _ at hv
    rw [ht, hv]
    simp only [Function.comp_apply]
    ring
  rw [homogeneousSlice_eval, scalarJet_eq_of_error
      (hcomp (planeEquation_analytic a .affine 0))
      ((hcomp hH).fun_mul (hcomp hH)) ((hcomp hU).neg.fun_mul (hV.pow 6)) hn hError,
    scalarJet_mul n (hcomp hH) (hcomp hH)]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, hq, R]

private def adaptPair {R : Type*} [CommRing R] (flip : Bool) (z : R × R) (r : R)
    (w : R × R) : R × R :=
  if flip then (z.1 + w.2, z.2 + (w.1 - r*w.2)) else
    (z.1 + (w.1 - r*w.2), z.2 + w.2)

private def unadaptPair {R : Type*} [CommRing R] (flip : Bool) (z : R × R) (r : R)
    (w : R × R) : R × R :=
  if flip then ((w.2 - z.2) + r*(w.1 - z.1), w.1 - z.1) else
    ((w.1 - z.1) + r*(w.2 - z.2), w.2 - z.2)

private lemma adapt_unadapt (flip : Bool) (z : AffinePoint) (r : ℂ) (w : AffinePoint) :
    adaptPair flip z r (unadaptPair flip z r w) = w := by
  cases flip <;> simp [adaptPair, unadaptPair, Prod.ext_iff] <;> constructor <;> ring

private def adaptLinear (flip : Bool) (r : ℂ) : AffinePoint →L[ℂ] AffinePoint :=
  let L := ContinuousLinearMap.fst ℂ ℂ ℂ - r • ContinuousLinearMap.snd ℂ ℂ ℂ
  let M := ContinuousLinearMap.snd ℂ ℂ ℂ
  if flip then M.prod L else L.prod M

private lemma adaptLinear_apply (flip : Bool) (r : ℂ) (w : AffinePoint) :
    adaptLinear flip r w = adaptPair flip 0 r w := by
  cases flip <;> simp [adaptLinear, adaptPair, smul_eq_mul]

private lemma adapt_eq (flip : Bool) (z : AffinePoint) (r : ℂ) :
    adaptPair flip z r = fun w => z + adaptLinear flip r w := by
  funext w
  rw [adaptLinear_apply]
  cases flip <;> simp [adaptPair, Prod.ext_iff, Prod.fst_add, Prod.snd_add]

private lemma adapt_analytic (flip : Bool) (z : AffinePoint) (r : ℂ) :
    AnalyticAt ℂ (adaptPair flip z r) 0 := by
  rw [adapt_eq]
  exact analyticAt_const.fun_add ((adaptLinear flip r).analyticAt 0)

private lemma adapt_zero (flip : Bool) (z : AffinePoint) (r : ℂ) :
    adaptPair flip z r 0 = z := by cases flip <;> simp [adaptPair]

private lemma adapt_hasFDeriv (flip : Bool) (z : AffinePoint) (r : ℂ) :
    HasFDerivAt (adaptPair flip z r) (adaptLinear flip r) 0 := by
  rw [adapt_eq]
  exact (adaptLinear flip r).hasFDerivAt.const_add z

private lemma linear_apply_coordinates (L : AffinePoint →L[ℂ] ℂ) (w : AffinePoint) :
    L w = w.1 * L (1,0) + w.2 * L (0,1) := by
  have h : w.1 • ((1,0) : AffinePoint) + w.2 • ((0,1) : AffinePoint) = w := by simp
  calc
    L w = L (w.1 • ((1,0) : AffinePoint) + w.2 • ((0,1) : AffinePoint)) :=
      congrArg L h.symm
    _ = _ := by rw [map_add, map_smul, map_smul]; rfl

private lemma adapt_linear_exists (L : AffinePoint →L[ℂ] ℂ) (hL : L ≠ 0) :
    ∃ flip : Bool, ∃ r l : ℂ, l ≠ 0 ∧
      ∀ w : AffinePoint, L (adaptLinear flip r w) = l * w.1 := by
  let x := L (1,0)
  let y := L (0,1)
  by_cases hx : x = 0
  · have hy : y ≠ 0 := by
      intro hy
      apply hL
      apply ContinuousLinearMap.ext
      intro w
      rw [linear_apply_coordinates L w]
      change w.1 * x + w.2 * y = 0
      simp [hx, hy]
    refine ⟨true, 0, y, hy, fun w => ?_⟩
    rw [adaptLinear_apply, linear_apply_coordinates]
    simp only [adaptPair, ↓reduceIte, Prod.fst_zero, Prod.snd_zero, zero_add, zero_mul, sub_zero]
    change w.2 * x + w.1 * y = y * w.1
    simp [hx, mul_comm]
  · refine ⟨false, y / x, x, hx, fun w => ?_⟩
    rw [adaptLinear_apply, linear_apply_coordinates]
    simp only [adaptPair, Bool.false_eq_true, ↓reduceIte, Prod.fst_zero, Prod.snd_zero, zero_add]
    change (w.1 - y / x * w.2) * x + w.2 * y = x * w.1
    field_simp
    ring

private lemma adapt_analytic_square {f : AffinePoint → ℂ} {z : AffinePoint}
    (h : hasTypeAt counterEquation f z) :
    ∃ (flip : Bool) (r : ℂ) (H K U : AffinePoint → ℂ) (l : ℂ),
      AnalyticAt ℂ H 0 ∧ AnalyticAt ℂ K 0 ∧ AnalyticAt ℂ U 0 ∧ H 0 = 0 ∧
      K 0 = 0 ∧ l ≠ 0 ∧ (∀ x : ℂ, fderiv ℂ H 0 (x,1) = l*x) ∧
      ∀ᶠ w in 𝓝 0, f (adaptPair flip z r w) = H w ^ 2 - U w * K w ^ 6 := by
  obtain ⟨C, u, hC, hCz, hCb, hu, huz, hEq⟩ := h
  obtain ⟨v, hv, hvEq⟩ := analytic_square_root_normalized hu huz
  let D : AffinePoint → ℂ := fun w => v w * (C w).1
  have hC1 : AnalyticAt ℂ (fun w => (C w).1) z :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (C z)).comp hC
  have hC2 : AnalyticAt ℂ (fun w => (C w).2) z :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (C z)).comp hC
  have hD : AnalyticAt ℂ D z := hv.fun_mul hC1
  have hDz : D z = 0 := by simp [D, hCz]
  have hvz : v z ≠ 0 := by
    intro he
    exact huz (by simpa [he] using (hvEq z).symm)
  have hDder : fderiv ℂ D z =
      v z • ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (fderiv ℂ C z)) := by
    have hF := (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp z
      hC.differentiableAt.hasFDerivAt
    have hm := hv.differentiableAt.hasFDerivAt.mul hF
    have he := hm.fderiv
    change fderiv ℂ D z = v z • ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (fderiv ℂ C z)) +
      (C z).1 • fderiv ℂ v z at he
    apply ContinuousLinearMap.ext
    intro w
    have hwe := DFunLike.congr_fun he w
    simpa [hCz, smul_eq_mul] using hwe
  have hL : fderiv ℂ D z ≠ 0 := by
    obtain ⟨q, hq⟩ := hCb.2 (1,0)
    intro he
    have H := DFunLike.congr_fun (hDder.symm.trans he) q
    exact hvz (by simpa [hq] using H)
  obtain ⟨flip,r,l,hl,hlin⟩ := adapt_linear_exists _ hL
  let A := adaptPair flip z r
  have hA := adapt_analytic flip z r
  have hA0 : A 0 = z := adapt_zero flip z r
  have hcomp {g : AffinePoint → ℂ} (hg : AnalyticAt ℂ g z) : AnalyticAt ℂ (g ∘ A) 0 :=
    (show AnalyticAt ℂ g (A 0) by rwa [hA0]).comp hA
  refine ⟨flip, r, D ∘ A, Prod.snd ∘ C ∘ A, u ∘ A, l, hcomp hD, hcomp hC2, hcomp hu,
    by simp [hA0, hDz], by simp [hA0, hCz], hl, ?_, ?_⟩
  · intro x
    have hm : HasFDerivAt D (fderiv ℂ D z) (A 0) := by rw [hA0]; exact hD.differentiableAt.hasFDerivAt
    rw [(hm.comp 0 (adapt_hasFDeriv flip z r)).fderiv]
    exact hlin (x,1)
  · have ht : Tendsto A (𝓝 0) (𝓝 z) := by rw [← hA0]; exact hA.continuousAt
    filter_upwards [ht.eventually hEq] with w hw
    change f (A w) = _
    rw [hw]
    simp only [Function.comp_apply, D, mul_pow, hvEq, counterEquation]
    ring

private def chartExponents {d : ℕ} (c : PlaneChart) (ij : Exponents d) : Exponents d :=
  match c with
  | .affine => ij
  | .first => expAt (i := ij.val.2.val) (j := d - (ij.val.1.val + ij.val.2.val))
      (by have h := ij.property; change ij.val.1.val + ij.val.2.val ≤ d at h; omega)
  | .second => expAt (i := ij.val.1.val) (j := d - (ij.val.1.val + ij.val.2.val))
      (by have h := ij.property; change ij.val.1.val + ij.val.2.val ≤ d at h; omega)

private lemma chartExponents_injective {d : ℕ} (c : PlaneChart) :
    Function.Injective (chartExponents (d := d) c) := by
  cases c
  · exact fun _ _ h => h
  all_goals
    intro a b h
    have ha := a.property
    have hb := b.property
    change a.val.1.val + a.val.2.val ≤ d at ha
    change b.val.1.val + b.val.2.val ≤ d at hb
    have h₁ := congrArg (fun ij : Exponents d => ij.val.1.val) h
    have h₂ := congrArg (fun ij : Exponents d => ij.val.2.val) h
    simp only [chartExponents, expAt] at h₁ h₂
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;> omega

private def chartPolynomial {R : Type*} [CommRing R] {d : ℕ}
    (a : Exponents d → R) (c : PlaneChart) (w : MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R) :
    MvPolynomial (Fin 2) R :=
  ∑ ij : Exponents d, MvPolynomial.C (a ij) *
    w.1 ^ (chartExponents c ij).val.1.val * w.2 ^ (chartExponents c ij).val.2.val

private def identityPolyPair (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R :=
  (MvPolynomial.X 0, MvPolynomial.X 1)

private lemma chartPolynomial_coeff {d : ℕ} (a : Coefficients d) (c : PlaneChart)
    (ij : Exponents d) :
    MvPolynomial.coeff (exponentVector (chartExponents c ij))
      (chartPolynomial a c (identityPolyPair ℂ)) = a ij := by
  have h (ij : Exponents d) : MvPolynomial.C (a ij) *
      (MvPolynomial.X (0 : Fin 2)) ^ (chartExponents c ij).val.1.val *
      (MvPolynomial.X (1 : Fin 2)) ^ (chartExponents c ij).val.2.val =
      MvPolynomial.monomial (exponentVector (chartExponents c ij)) (a ij) := by
    simp only [exponentVector, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
      mul_one, MvPolynomial.monomial_mul]
  simp only [chartPolynomial, identityPolyPair, h, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single ij]
  · simp
  · intro b _ hb
    rw [MvPolynomial.coeff_monomial, if_neg]
    exact fun h => hb (chartExponents_injective c (exponentVector_injective h))
  · simp

private lemma chartPolynomial_eval {d : ℕ} (a : Coefficients d) (c : PlaneChart)
    (w : MvPolynomial (Fin 2) ℂ × MvPolynomial (Fin 2) ℂ) (x : Fin 2 → ℂ) :
    MvPolynomial.eval x (chartPolynomial a c w) =
      planeEquation a c (MvPolynomial.eval x w.1, MvPolynomial.eval x w.2) := by
  cases c <;> simp [chartPolynomial, chartExponents, planeEquation, homogeneousEquation, expAt]

private lemma chartPolynomial_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {d : ℕ} (a : Exponents d → R) (c : PlaneChart)
    (w : MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R) :
    MvPolynomial.map f (chartPolynomial a c w) =
      chartPolynomial (f ∘ a) c (MvPolynomial.map f w.1, MvPolynomial.map f w.2) := by
  simp [chartPolynomial]

private lemma chartPolynomial_degree {R : Type*} [CommRing R] {d : ℕ}
    (a : Exponents d → R) (c : PlaneChart)
    (w : MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R)
    (h₁ : w.1.totalDegree ≤ 1) (h₂ : w.2.totalDegree ≤ 1) :
    (chartPolynomial a c w).totalDegree ≤ d := by
  apply (MvPolynomial.totalDegree_finsetSum _ _).trans
  rw [Finset.sup_le_iff]
  intro ij _
  let j := chartExponents c ij
  have h₁' := (MvPolynomial.totalDegree_pow w.1 j.val.1.val).trans
    (Nat.mul_le_mul_left _ h₁)
  have h₂' := (MvPolynomial.totalDegree_pow w.2 j.val.2.val).trans
    (Nat.mul_le_mul_left _ h₂)
  have h := MvPolynomial.totalDegree_mul
    (MvPolynomial.C (a ij) * w.1 ^ j.val.1.val) (w.2 ^ j.val.2.val)
  have h' := MvPolynomial.totalDegree_mul (MvPolynomial.C (a ij)) (w.1 ^ j.val.1.val)
  simp only [MvPolynomial.totalDegree_C, zero_add, mul_one] at h' h₁' h₂'
  exact h.trans ((Nat.add_le_add (h'.trans h₁') h₂').trans j.property)

private lemma fsum_fin_two (v : Fin 2 →₀ ℕ) :
    (∑ i ∈ v.support, v i) = v 0 + v 1 := by
  change v.sum (fun _ e => e) = _
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

private lemma affinePolynomial_of_degree {d : ℕ} (P : MvPolynomial (Fin 2) ℂ)
    (h : P.totalDegree ≤ d) :
    affinePolynomial (d := d) (fun ij => P.coeff (exponentVector ij)) = P := by
  classical
  apply MvPolynomial.ext
  intro v
  by_cases hv : v 0 + v 1 ≤ d
  · have he : exponentVector (expAt hv) = v := by
      ext i
      fin_cases i <;> simp [exponentVector, expAt]
    rw [← he, affinePolynomial_coeff]
  · have hz : P.coeff v = 0 := MvPolynomial.coeff_eq_zero_of_totalDegree_lt (by
      rw [fsum_fin_two]; omega)
    rw [hz, affinePolynomial, MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero
    intro ij _
    have hij : v ≠ exponentVector ij := by
      intro he
      apply hv
      rw [he]
      simpa [exponentVector] using ij.property
    simp [MvPolynomial.coeff_monomial, Ne.symm hij]

private def adaptPolyPair (flip : Bool) (z : AffinePoint) (r : ℂ) :
    MvPolynomial (Fin 2) ℂ × MvPolynomial (Fin 2) ℂ :=
  adaptPair flip (MvPolynomial.C z.1, MvPolynomial.C z.2) (MvPolynomial.C r) (identityPolyPair ℂ)

private lemma adaptPolyPair_eval (flip : Bool) (z : AffinePoint) (r : ℂ) (x : Fin 2 → ℂ) :
    (MvPolynomial.eval x (adaptPolyPair flip z r).1, MvPolynomial.eval x (adaptPolyPair flip z r).2) =
      adaptPair flip z r (x 0,x 1) := by
  cases flip <;> simp [adaptPolyPair, adaptPair, identityPolyPair]

private lemma affinePoly_add_degree {f g : MvPolynomial (Fin 2) ℂ}
    (hf : f.totalDegree ≤ 1) (hg : g.totalDegree ≤ 1) : (f+g).totalDegree ≤ 1 :=
  (MvPolynomial.totalDegree_add f g).trans (max_le hf hg)

private lemma affinePoly_sub_degree {f g : MvPolynomial (Fin 2) ℂ}
    (hf : f.totalDegree ≤ 1) (hg : g.totalDegree ≤ 1) : (f-g).totalDegree ≤ 1 :=
  (MvPolynomial.totalDegree_sub f g).trans (max_le hf hg)

private lemma affinePoly_mul_degree (c : ℂ) {f : MvPolynomial (Fin 2) ℂ}
    (h : f.totalDegree ≤ 1) : (MvPolynomial.C c * f).totalDegree ≤ 1 := by
  apply (MvPolynomial.totalDegree_mul _ _).trans
  simpa using h

private lemma adaptPolyPair_degree (flip : Bool) (z : AffinePoint) (r : ℂ) :
    (adaptPolyPair flip z r).1.totalDegree ≤ 1 ∧ (adaptPolyPair flip z r).2.totalDegree ≤ 1 := by
  have hC (x : ℂ) : (MvPolynomial.C x : MvPolynomial (Fin 2) ℂ).totalDegree ≤ 1 := by simp
  have hX (i : Fin 2) : (MvPolynomial.X i : MvPolynomial (Fin 2) ℂ).totalDegree ≤ 1 := by simp
  have hh := affinePoly_sub_degree (hX 0) (affinePoly_mul_degree r (hX 1))
  cases flip
  · exact ⟨affinePoly_add_degree (hC z.1) hh, affinePoly_add_degree (hC z.2) (hX 1)⟩
  · exact ⟨affinePoly_add_degree (hC z.1) (hX 1), affinePoly_add_degree (hC z.2) hh⟩

set_option maxHeartbeats 800000 in
private lemma exists_adapted_coefficients {d : ℕ} (c : PlaneChart)
    (a : Coefficients d) (flip : Bool) (z : AffinePoint) (r : ℂ) :
    ∃ b : Coefficients d, ∀ w, planeEquation b .affine w = planeEquation a c (adaptPair flip z r w) := by
  let p := chartPolynomial a c (adaptPolyPair flip z r)
  obtain ⟨h₁, h₂⟩ := adaptPolyPair_degree flip z r
  have hp : p.totalDegree ≤ d := chartPolynomial_degree a c _ h₁ h₂
  refine ⟨fun ij => p.coeff (exponentVector ij), ?_⟩
  intro w
  have he := congrArg (MvPolynomial.eval ![w.1,w.2]) (affinePolynomial_of_degree p hp)
  rw [affinePolynomial_eval, chartPolynomial_eval, adaptPolyPair_eval] at he
  simpa using he

private lemma adapted_recover {d : ℕ} (a b : Coefficients d) (c : PlaneChart)
    (flip : Bool) (z : AffinePoint) (r : ℂ)
    (h : ∀ w, planeEquation b .affine w = planeEquation a c (adaptPair flip z r w)) :
    ∀ ij, a ij = MvPolynomial.coeff (exponentVector (chartExponents c ij))
      (chartPolynomial b .affine (unadaptPair flip (MvPolynomial.C z.1, MvPolynomial.C z.2)
        (MvPolynomial.C r) (identityPolyPair ℂ))) := by
  have he : chartPolynomial a c (identityPolyPair ℂ) =
      chartPolynomial b .affine (unadaptPair flip (MvPolynomial.C z.1, MvPolynomial.C z.2)
        (MvPolynomial.C r) (identityPolyPair ℂ)) := by
    apply MvPolynomial.funext
    intro x
    rw [chartPolynomial_eval, chartPolynomial_eval, h]
    have hEval :
        (MvPolynomial.eval x (unadaptPair flip (MvPolynomial.C z.1, MvPolynomial.C z.2)
           (MvPolynomial.C r) (identityPolyPair ℂ)).1,
         MvPolynomial.eval x (unadaptPair flip (MvPolynomial.C z.1, MvPolynomial.C z.2)
           (MvPolynomial.C r) (identityPolyPair ℂ)).2) =
        unadaptPair flip z r (x 0, x 1) := by
      cases flip <;> simp [unadaptPair, identityPolyPair]
    rw [hEval, adapt_unadapt]
    simp [identityPolyPair]
  intro ij
  rw [← he, chartPolynomial_coeff]

private def jetLabels : Fin 9 ↪ ℕ × ℕ :=
  ⟨![(0,0),(1,0),(0,1),(1,1),(0,2),(0,3),(1,2),(0,4),(0,5)], by decide⟩

private def jetIndices {d : ℕ} (hd : 5 ≤ d) : Fin 9 ↪ Exponents d where
  toFun k := expAt (i := (jetLabels k).1) (j := (jetLabels k).2)
    ((show (jetLabels k).1 + (jetLabels k).2 ≤ 5 from by decide +revert).trans hd)
  inj' := by
    intro a b h
    apply jetLabels.injective
    exact congrArg (fun ij : Exponents d => (ij.val.1.val,ij.val.2.val)) h

private def jetIndicesSet {d : ℕ} (hd : 5 ≤ d) : Finset (Exponents d) :=
  Finset.univ.map (jetIndices hd)

private abbrev FreeJets {d : ℕ} (hd : 5 ≤ d) :=
  {ij : Exponents d // ij ∉ jetIndicesSet hd}

private abbrev CoverVars {d : ℕ} (hd : 5 ≤ d) := FreeJets hd ⊕ Fin 4

private lemma coverVars_card {d : ℕ} (hd : 5 ≤ d) :
    Fintype.card (CoverVars hd) = markCount d + 4 := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype_compl]
  change Fintype.card (Exponents d) - Fintype.card ↑(jetIndicesSet hd) + 4 = _
  rw [Fintype.card_coe, jetIndicesSet, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rfl

private def freeLowIndex {d i j : ℕ} (hd : 5 ≤ d) (h : i + j ≤ 5)
    (hg : ∀ k, jetLabels k ≠ (i,j)) : FreeJets hd :=
  ⟨expAt (h.trans hd), by
    intro hm
    obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hm
    apply hg k
    exact congrArg (fun ij : Exponents d => (ij.val.1.val, ij.val.2.val)) hk⟩

private def jetValue {R : Type*} [CommRing R] {d : ℕ} (hd : 5 ≤ d)
    (b : FreeJets hd → R) (s : R) (k : Fin 9) : R :=
  let b20 := b (freeLowIndex (i := 2) (j := 0) hd (by decide) (by decide))
  let b13 := b (freeLowIndex (i := 1) (j := 3) hd (by decide) (by decide))
  let b21 := b (freeLowIndex (i := 2) (j := 1) hd (by decide) (by decide))
  (![0,0,0,0,0,0,2*b20*s,b20*s^2,s*b13-s^2*b21] : Fin 9 → R) k

private def completeJets {R : Type*} [CommRing R] {d : ℕ} (hd : 5 ≤ d)
    (b : FreeJets hd → R) (s : R) (ij : Exponents d) : R :=
  if h : ij ∈ jetIndicesSet hd then
    jetValue hd b s (Finset.mem_map.mp h).choose
  else b ⟨ij,h⟩

private lemma completeJets_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {d : ℕ} (hd : 5 ≤ d) (b : FreeJets hd → R) (s : R) (ij : Exponents d) :
    f (completeJets hd b s ij) = completeJets hd (f ∘ b) (f s) ij := by
  by_cases h : ij ∈ jetIndicesSet hd
  · simp only [completeJets, dif_pos h]
    generalize (Finset.mem_map.mp h).choose = k
    fin_cases k <;> simp [jetValue, map_ofNat]
  · simp [completeJets, h]

private lemma completeJets_eq {d : ℕ} (hd : 5 ≤ d) (b : Coefficients d) (s : ℂ)
    (hs : constrainedJets hd b s) : completeJets hd (fun ij => b ij.val) s = b := by
  have hjet (k : Fin 9) : jetValue hd (fun u => b u.val) s k = b (jetIndices hd k) := by
    rcases hs with ⟨h00,h10,h01,h11,h02,h03,h12,h04,h05⟩
    fin_cases k
    · simpa [jetValue, jetIndices, jetLabels, lowCoeff, freeLowIndex] using h00.symm
    · simpa [jetValue, jetIndices, jetLabels, lowCoeff, freeLowIndex] using h10.symm
    · simpa [jetValue, jetIndices, jetLabels, lowCoeff, freeLowIndex] using h01.symm
    · simpa [jetValue, jetIndices, jetLabels, lowCoeff, freeLowIndex] using h11.symm
    · simpa [jetValue, jetIndices, jetLabels, lowCoeff, freeLowIndex] using h02.symm
    · simpa [jetValue, jetIndices, jetLabels, lowCoeff, freeLowIndex] using h03.symm
    · simpa [jetValue, jetIndices, jetLabels, lowCoeff, freeLowIndex] using h12.symm
    · simpa [jetValue, jetIndices, jetLabels, lowCoeff, freeLowIndex] using h04.symm
    · simpa [jetValue, jetIndices, jetLabels, lowCoeff, freeLowIndex] using h05.symm
  funext ij
  by_cases h : ij ∈ jetIndicesSet hd
  · let k := (Finset.mem_map.mp h).choose
    have hk : jetIndices hd k = ij := (Finset.mem_map.mp h).choose_spec.2
    simp only [completeJets, dif_pos h]
    change jetValue hd (fun u => b u.val) s k = b ij
    rw [hjet, hk]
  · simp [completeJets, h]

private def chartChoices : Fin 3 → PlaneChart := ![.affine,.first,.second]

private lemma chartChoices_surj : Function.Surjective chartChoices := by
  intro c
  cases c
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

private def locusCover {d : ℕ} (hd : 5 ≤ d) (c : PlaneChart) (flip : Bool)
    (ij : Exponents d) : MvPolynomial (CoverVars hd) ℂ :=
  let R := MvPolynomial (CoverVars hd) ℂ
  let z : R × R := (MvPolynomial.X (Sum.inr 0), MvPolynomial.X (Sum.inr 1))
  let r : R := MvPolynomial.X (Sum.inr 2)
  let s : R := MvPolynomial.X (Sum.inr 3)
  let b := completeJets hd (fun u => MvPolynomial.X (Sum.inl u)) s
  MvPolynomial.coeff (exponentVector (chartExponents c ij))
    (chartPolynomial b .affine (unadaptPair flip (MvPolynomial.C z.1, MvPolynomial.C z.2)
      (MvPolynomial.C r) (identityPolyPair R)))

private lemma locusCover_eval {d : ℕ} (hd : 5 ≤ d) (c : PlaneChart) (flip : Bool)
    (v : CoverVars hd → ℂ) (ij : Exponents d) :
    MvPolynomial.eval v (locusCover hd c flip ij) =
      MvPolynomial.coeff (exponentVector (chartExponents c ij))
        (chartPolynomial (completeJets hd (fun u => v (Sum.inl u)) (v (Sum.inr 3))) .affine
          (unadaptPair flip (MvPolynomial.C (v (Sum.inr 0)), MvPolynomial.C (v (Sum.inr 1)))
            (MvPolynomial.C (v (Sum.inr 2))) (identityPolyPair ℂ))) := by
  unfold locusCover
  rw [← MvPolynomial.coeff_map (MvPolynomial.eval v), chartPolynomial_map]
  congr 2
  · funext ij
    simp [completeJets_map, Function.comp_def]
  · cases flip <;> simp [unadaptPair, identityPolyPair]

private lemma locusCover_complete {d : ℕ} (hd : 5 ≤ d)
    (a : Coefficients d) (ha : a ∈ planeTypeLocus d counterEquation) :
    ∃ (c : PlaneChart) (flip : Bool) (v : CoverVars hd → ℂ),
      ∀ ij, a ij = MvPolynomial.eval v (locusCover hd c flip ij) := by
  obtain ⟨_, c, z, ha⟩ := ha
  obtain ⟨flip, r, H, K, U, l, hH, hK, hU, hH0, hK0, hl, hlin, hEq⟩ :=
    adapt_analytic_square ha
  obtain ⟨b, hb⟩ := exists_adapted_coefficients c a flip z r
  obtain ⟨s, hs⟩ := constrainedJets_of_analytic hd b hH hK hU hH0 hK0 hl hlin (by
    filter_upwards [hEq] with w hw
    rw [hb, hw])
  refine ⟨c, flip, Sum.elim (fun u => b u.val) ![z.1,z.2,r,s], fun ij => ?_⟩
  rw [locusCover_eval]
  change a ij = MvPolynomial.coeff (exponentVector (chartExponents c ij))
      (chartPolynomial (completeJets hd (fun u => b u.val) s) .affine
        (unadaptPair flip (MvPolynomial.C z.1, MvPolynomial.C z.2)
          (MvPolynomial.C r) (identityPolyPair ℂ)))
  rw [completeJets_eq hd b s hs]
  exact adapted_recover a b c flip z r hb ij

private lemma plane_dimension_bound (d : ℕ) (hd : 12 ≤ d) :
    ringKrullDim
      (MvPolynomial (Exponents d) ℂ ⧸
        MvPolynomial.vanishingIdeal ℂ (planeTypeLocus d counterEquation)) ≤
      (markCount d + 4 : ℕ) := by
  have h5 : 5 ≤ d := by omega
  let e : CoverVars h5 ≃ Fin (markCount d + 4) :=
    (Fintype.equivFin _).trans (finCongr (coverVars_card h5))
  apply dimension_le_of_polynomial_cover
    (ι := Fin 3 × Bool) (fun i j => MvPolynomial.rename e (locusCover h5 (chartChoices i.1) i.2 j))
  intro a ha
  obtain ⟨c, flip, v, hv⟩ := locusCover_complete h5 a ha
  obtain ⟨i, hi⟩ := chartChoices_surj c
  refine ⟨(i, flip), v ∘ e.symm, fun j => ?_⟩
  rw [MvPolynomial.eval_rename, show (v ∘ e.symm) ∘ e = v from funext fun x => by simp, hi]
  exact hv j
private lemma extra_open (d : ℕ) (hd : 12 ≤ d) :
    ∃ U : Set (Fin (markCount d) → AffinePoint),
      IsOpen U ∧ U.Nonempty ∧ ∀ p ∈ U,
        ∃ C ∈ onBlowup (d := d) counterEquation p, C ∉ inPlane (d := d) counterEquation p := by
  obtain ⟨p₀, a₀, hg, he, hi⟩ := regular_family_fiber d hd
  exact extra_open_of_regular_fiber d (by omega) p₀ a₀ hg he hi


private lemma dense_independent_coordinates (n : ℕ) :
    Dense {p : Fin n → AffinePoint | AlgebraicIndependent ℚ (pointCoordinates p)} := by
  classical
  haveI : Countable (MvPolynomial (Fin n × Fin 2) ℚ) :=
    (AddMonoidAlgebra.coeff_injective (R := ℚ) (M := ((Fin n × Fin 2) →₀ ℕ))).countable
  let Q := {q : MvPolynomial (Fin n × Fin 2) ℚ // q ≠ 0}
  let V (q : Q) : Set (Fin n → AffinePoint) :=
    {p | MvPolynomial.eval (pointCoordinates p) (MvPolynomial.map (algebraMap ℚ ℂ) q.val) ≠ 0}
  have ho (q : Q) : IsOpen (V q) :=
    isOpen_ne_fun ((MvPolynomial.continuous_eval _).comp (continuous_pointCoordinates n))
      continuous_const
  have hd (q : Q) : Dense (V q) := by
    rw [dense_iff_inter_open]
    intro U hU hUn
    have hq : MvPolynomial.map (algebraMap ℚ ℂ) q.val ≠ 0 :=
      fun h => q.property ((MvPolynomial.map_injective _ (algebraMap ℚ ℂ).injective)
        (h.trans (map_zero _).symm))
    obtain ⟨p, hp, h⟩ := point_eval_in_open hq hU hUn
    exact ⟨p, hp, h⟩
  apply (dense_iInter_of_isOpen ho hd).mono
  intro p hp
  apply algebraicIndependent_iff.2
  intro q hq
  by_contra hqn
  exact (Set.mem_iInter.mp hp ⟨q,hqn⟩) (by simpa [MvPolynomial.eval_map, MvPolynomial.aeval_def] using hq)

private lemma singular_of_type {χ f : AffinePoint → ℂ} {z : AffinePoint}
    (hχ : DifferentiableAt ℂ χ 0) (hs : singularAt χ 0) (h : hasTypeAt χ f z) :
    singularAt f z := by
  rcases h with ⟨c, u, hc, hc0, _, hu, _, he⟩
  apply (zeroJet_congr he).mpr
  exact zeroJet_mul_comp (hc0 ▸ hχ) hc.differentiableAt hu.differentiableAt (hc0 ▸ hs)

private lemma node_singular : singularAt nodeEquation 0 := by
  refine ⟨by simp [nodeEquation], ?_⟩
  have h₁ := ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt (x := (0 : AffinePoint))).pow 2
  have h₂ := ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt (x := (0 : AffinePoint))).pow 2
  change fderiv ℂ ((fun x : AffinePoint => (ContinuousLinearMap.fst ℂ ℂ ℂ) x ^ 2) +
    fun x => (ContinuousLinearMap.snd ℂ ℂ ℂ) x ^ 2) 0 = 0
  rw [(h₁.add h₂).fderiv]
  apply ContinuousLinearMap.ext
  intro v
  simp

private lemma doubleAtCenter_of_singular {d : ℕ} {a : Coefficients d}
    (h : singularAt (planeEquation a .affine) 0) : doubleAtCenter a := by
  have hpoly (k : ℕ) (hk : k < 2) : homogeneousSlice a k = 0 := by
    apply Polynomial.funext
    intro x
    rw [homogeneousSlice_eval, Polynomial.eval_zero]
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · simp only [scalarJet, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, Function.comp_apply]
      rw [show jetRay x 0 = 0 by simp [jetRay_apply]]
      exact h.1
    · have hr : jetRay x 0 = 0 := by simp [jetRay_apply]
      have hd := (planeEquation_analytic a .affine (jetRay x 0)).differentiableAt.hasFDerivAt
      have hz := (hd.comp 0 (jetRay x).hasFDerivAt).hasDerivAt.deriv
      change deriv (planeEquation a .affine ∘ jetRay x) 0 = _ at hz
      rw [hr, h.2] at hz
      simp [scalarJet, iteratedDeriv_one, hz]
  intro ij hij
  have hco := homogeneousSlice_coeff a ij.property
  rw [hpoly _ hij, Polynomial.coeff_zero] at hco
  exact hco.symm


private def scalarLine (v : AffinePoint) : ℂ →L[ℂ] AffinePoint :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight v

private lemma scalarJet_two_on_line {d : ℕ} (a : Coefficients d) (v : AffinePoint) :
    scalarJet 2 (planeEquation a .affine ∘ scalarLine v) =
      ∑ ij : Exponents d with ij.val.1.val + ij.val.2.val = 2,
        a ij * v.1 ^ ij.val.1.val * v.2 ^ ij.val.2.val := by
  have hx : planeEquation a .affine ∘ scalarLine v =
      fun t => ∑ ij : Exponents d, (a ij * v.1 ^ ij.val.1.val * v.2 ^ ij.val.2.val) *
        t ^ (ij.val.1.val + ij.val.2.val) := by
    funext t
    simp only [Function.comp_apply, scalarLine, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, planeEquation, homogeneousEquation,
      one_pow, mul_one]
    apply Finset.sum_congr rfl
    intro ij _
    rw [mul_pow, mul_pow, pow_add]
    ring
  rw [hx, scalarJet, iteratedDeriv_fun_sum (fun ij _ => by fun_prop), Finset.sum_div, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ij _
  change iteratedDeriv 2 ((a ij * v.1 ^ ij.val.1.val * v.2 ^ ij.val.2.val) •
    (fun t : ℂ => t^(ij.val.1.val + ij.val.2.val))) 0 / _ = _
  rw [iteratedDeriv_const_smul (by fun_prop), iteratedDeriv_fun_pow_zero]
  by_cases h : ij.val.1.val + ij.val.2.val = 2
  · norm_num [h]
  · simp [h, Ne.symm h]

private lemma scalarJet_node_product {e f g : ℂ → ℂ} (he : AnalyticAt ℂ e 0)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    scalarJet 2 (fun t => e t * (f t * g t)) = e 0 * (deriv f 0 * deriv g 0) := by
  rw [scalarJet_mul (g := fun t => f t * g t) 2 he (hf.mul hg)]
  norm_num [Finset.sum_range_succ]
  rw [scalarJet_mul 2 hf hg, scalarJet_mul 1 hf hg]
  norm_num [Finset.sum_range_succ, scalarJet, iteratedDeriv_one, iteratedDeriv_zero, hf0, hg0]

private def nodeForm (ε : ℂ) : AffinePoint →L[ℂ] ℂ :=
  ContinuousLinearMap.fst ℂ ℂ ℂ + ε • ContinuousLinearMap.snd ℂ ℂ ℂ

private lemma nodeForm_apply (ε : ℂ) (v : AffinePoint) :
    nodeForm ε v = v.1 + ε * v.2 := rfl

private lemma node_forms {d : ℕ} {a : Coefficients d}
    (hn : hasTypeAt nodeEquation (planeEquation a .affine) 0) :
    ∃ (u : ℂ) (D : AffinePoint →L[ℂ] AffinePoint), u ≠ 0 ∧ Function.Bijective D ∧
      ∀ v : AffinePoint, scalarJet 2 (planeEquation a .affine ∘ scalarLine v) =
        u * (nodeForm Complex.I (D v) * nodeForm (-Complex.I) (D v)) := by
  obtain ⟨c, u, hc, hc0, hcD, hu, hu0, he⟩ := hn
  refine ⟨u 0, fderiv ℂ c 0, hu0, hcD, fun v => ?_⟩
  let L := scalarLine v
  have hL0 : L 0 = 0 := map_zero L
  have hL1 : L 1 = v := by simp [L, scalarLine]
  let f (ε : ℂ) := nodeForm ε ∘ c ∘ L
  let e := u ∘ L
  have hf (ε : ℂ) : AnalyticAt ℂ (f ε) 0 :=
    ((nodeForm ε).analyticAt _).comp ((hL0 ▸ hc).comp (L.analyticAt 0))
  have heA : AnalyticAt ℂ e 0 := (hL0 ▸ hu).comp (L.analyticAt 0)
  have hf0 (ε : ℂ) : f ε 0 = 0 := by simp [f, hL0, hc0]
  have hD (ε : ℂ) : deriv (f ε) 0 = nodeForm ε (fderiv ℂ c 0 v) := by
    have hC : HasFDerivAt c (fderiv ℂ c 0) (L 0) := hL0 ▸ hc.differentiableAt.hasFDerivAt
    have h := ((nodeForm ε).hasFDerivAt.comp 0 (hC.comp 0 L.hasFDerivAt)).hasDerivAt.deriv
    simpa [f, Function.comp_assoc, hL1] using h
  have hLp : Tendsto L (𝓝 0) (𝓝 0) := by
    simpa only [hL0] using (L.continuous.continuousAt (x := 0)).tendsto
  have hE : (planeEquation a .affine ∘ L) =ᶠ[𝓝 0]
      (fun t => e t * (f Complex.I t * f (-Complex.I) t)) := by
    filter_upwards [hLp.eventually he] with t ht
    change planeEquation a .affine (L t) = _
    rw [ht]
    congr 1
    simp only [f, Function.comp_apply, nodeForm_apply, nodeEquation]
    calc
      _ = (c (L t)).1 ^ 2 - Complex.I ^ 2 * (c (L t)).2 ^ 2 := by rw [Complex.I_sq]; ring
      _ = _ := by ring
  change scalarJet 2 (planeEquation a .affine ∘ L) = _
  unfold scalarJet
  rw [hE.iteratedDeriv_eq 2]
  change scalarJet 2 (fun t => e t * (f Complex.I t * f (-Complex.I) t)) = _
  rw [scalarJet_node_product heA (hf _) (hf _) (hf0 _) (hf0 _), hD, hD]
  simp [e, hL0]

private lemma nodeForm_joint_zero {v : AffinePoint}
    (hp : nodeForm Complex.I v = 0) (hm : nodeForm (-Complex.I) v = 0) : v = 0 := by
  rw [nodeForm_apply] at hp hm
  have h : (2 * Complex.I) * v.2 = 0 := by linear_combination hp - hm
  have hi : 2 * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have h₂ : v.2 = 0 := (mul_eq_zero.mp h).resolve_left hi
  have h₁ : v.1 = 0 := by simpa [h₂] using hp
  exact Prod.ext h₁ h₂

private lemma linear_zero_on_chart {L : AffinePoint →L[ℂ] ℂ} {t : ℂ} (flip : Bool)
    (hv : L (if flip then (t, 1) else (1, t)) = 0)
    (hw : L (if flip then (1, 0) else (0, 1)) = 0) : L = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  cases flip
  · simp only [Bool.false_eq_true, ↓reduceIte] at hv hw
    have h : x = x.1 • ((1, t) : AffinePoint) + (x.2 - x.1 * t) • ((0, 1) : AffinePoint) := by
      ext <;> simp [smul_eq_mul]
    rw [h, map_add, map_smul, map_smul, hv, hw]
    simp
  · simp only [↓reduceIte] at hv hw
    have h : x = x.2 • ((t, 1) : AffinePoint) + (x.1 - x.2 * t) • ((1, 0) : AffinePoint) := by
      ext <;> simp [smul_eq_mul]
    rw [h, map_add, map_smul, map_smul, hv, hw]
    simp

private lemma node_quadratic_chart {d : ℕ} {a : Coefficients d} (ha : doubleAtCenter a)
    (flip : Bool) (t : ℂ) :
    blowupEquation a (if flip then .overSecond else .overFirst) (0,t) =
    scalarJet 2 (planeEquation a .affine ∘ scalarLine (if flip then (t, 1) else (1, t))) := by
  rw [scalarJet_two_on_line, Finset.sum_filter]
  cases flip <;> change (∑ ij : Exponents d, _) = _
  all_goals
    apply Finset.sum_congr rfl
    intro ij _
    by_cases he : ij.val.1.val + ij.val.2.val = 2
    · simp [he]
    · by_cases hl : ij.val.1.val + ij.val.2.val < 2
      · simp [he, ha ij hl]
      · have hn : ij.val.1.val + ij.val.2.val - 2 ≠ 0 := by omega
        simp [he, hn]

private lemma node_forms_not_singular {u : ℂ} (hu : u ≠ 0)
    {D : AffinePoint →L[ℂ] AffinePoint} (hD : Function.Bijective D) (flip : Bool) (t : ℂ) :
    ¬ zeroJet (fun s : ℂ =>
      u * (nodeForm Complex.I (D (if flip then (s, 1) else (1, s))) *
        nodeForm (-Complex.I) (D (if flip then (s, 1) else (1, s))))) t := by
  let A (s : ℂ) : AffinePoint := if flip then (s, 1) else (1, s)
  let W : AffinePoint := if flip then (1, 0) else (0, 1)
  let B : ℂ →L[ℂ] AffinePoint := scalarLine W
  have hA : HasFDerivAt A B t := by
    cases flip
    · have hB : B = (0 : ℂ →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ ℂ) := by
        apply ContinuousLinearMap.ext
        intro s
        simp [B, W, scalarLine, Prod.smul_mk]
      rw [hB]
      exact (hasFDerivAt_const (1 : ℂ) t).prodMk (ContinuousLinearMap.id ℂ ℂ).hasFDerivAt
    · have hB : B = (ContinuousLinearMap.id ℂ ℂ).prod (0 : ℂ →L[ℂ] ℂ) := by
        apply ContinuousLinearMap.ext
        intro s
        simp [B, W, scalarLine, Prod.smul_mk]
      rw [hB]
      exact (ContinuousLinearMap.id ℂ ℂ).hasFDerivAt.prodMk (hasFDerivAt_const (1 : ℂ) t)
  let P := (nodeForm Complex.I).comp D
  let M := (nodeForm (-Complex.I)).comp D
  have hs₁ : P ≠ 0 := by
    obtain ⟨v, hv⟩ := hD.2 (1, 0)
    intro h
    simpa [P, hv, nodeForm_apply] using DFunLike.congr_fun h v
  have hs₂ : M ≠ 0 := by
    obtain ⟨v, hv⟩ := hD.2 (1, 0)
    intro h
    simpa [M, hv, nodeForm_apply] using DFunLike.congr_fun h v
  have hA0 : A t ≠ 0 := by cases flip <;> simp [A]
  rintro ⟨hz, hd⟩
  change u * (P (A t) * M (A t)) = 0 at hz
  change fderiv ℂ (fun s => u * ((⇑P ∘ A) * (⇑M ∘ A)) s) t = 0 at hd
  have hp := P.hasFDerivAt.comp t hA
  have hm := M.hasFDerivAt.comp t hA
  rw [((hp.mul hm).const_mul u).fderiv] at hd
  have hwd := DFunLike.congr_fun hd 1
  have hB1 : B 1 = W := by simp [B, scalarLine]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, Function.comp_apply, hB1, ContinuousLinearMap.zero_apply] at hwd
  have hne (hp0 : P (A t) = 0) (hm0 : M (A t) = 0) : False := by
    have h := nodeForm_joint_zero hp0 hm0
    exact hA0 (hD.1 (h.trans (map_zero D).symm))
  rcases (mul_eq_zero.mp hz).resolve_left hu |> mul_eq_zero.mp with hp0 | hm0
  · have hm0 : M (A t) ≠ 0 := fun h => hne hp0 h
    simp only [hp0, zero_mul, zero_add] at hwd
    exact hs₁ (linear_zero_on_chart flip hp0
      ((mul_eq_zero.mp ((mul_eq_zero.mp hwd).resolve_left hu)).resolve_left hm0))
  · have hp0 : P (A t) ≠ 0 := fun h => hne h hm0
    simp only [hm0, zero_mul, add_zero] at hwd
    exact hs₂ (linear_zero_on_chart flip hm0
      ((mul_eq_zero.mp ((mul_eq_zero.mp hwd).resolve_left hu)).resolve_left hp0))

private lemma node_exceptional_smooth {d : ℕ} {a : Coefficients d} (ha : doubleAtCenter a)
    (hn : hasTypeAt nodeEquation (planeEquation a .affine) 0) (flip : Bool) (t : ℂ) :
    ¬ singularAt (blowupEquation a (if flip then .overSecond else .overFirst)) (0,t) := by
  intro hs
  obtain ⟨u, D, hu, hD, h⟩ := node_forms hn
  let F := blowupEquation a (if flip then .overSecond else .overFirst)
  have hF : DifferentiableAt ℂ F (0,t) := by
    cases flip
    · change DifferentiableAt ℂ (blowupEquation a .overFirst) (0,t)
      unfold blowupEquation
      apply DifferentiableAt.fun_sum
      intro ij _
      fun_prop
    · change DifferentiableAt ℂ (blowupEquation a .overSecond) (0,t)
      unfold blowupEquation
      apply DifferentiableAt.fun_sum
      intro ij _
      fun_prop
  let A : ℂ → AffinePoint := fun s => (0,s)
  have hA : DifferentiableAt ℂ A t := by unfold A; fun_prop
  have hz : zeroJet (F ∘ A) t := zeroJet_comp hF hA hs
  have he : F ∘ A =
      fun s => u * (nodeForm Complex.I (D (if flip then (s, 1) else (1, s))) *
        nodeForm (-Complex.I) (D (if flip then (s, 1) else (1, s)))) := by
    funext s
    exact (node_quadratic_chart ha flip s).trans (h _)
  rw [he] at hz
  exact node_forms_not_singular hu hD flip t hz


private lemma lifted_plane_type {χ : AffinePoint → ℂ} {d : ℕ} {a : Coefficients d}
    (ha : doubleAtCenter a) (c : PlaneChart) (z : AffinePoint) (hz : c.point z ≠ OMA.S_mo_227207.center)
    (ht : hasTypeAt χ (planeEquation a c) z) :
    ∃ (b : BlowupChart) (w : AffinePoint),
      (b.point w).1 = c.point z ∧ hasTypeAt χ (blowupEquation a b) w := by
  cases c with
  | first => exact ⟨.first, z, rfl, ht⟩
  | second => exact ⟨.second, z, rfl, ht⟩
  | affine =>
    by_cases hx : z.1 = 0
    · have hy : z.2 ≠ 0 := by
        intro hy
        exact hz (by rw [show z = 0 from Prod.ext hx hy]; rfl)
      let w : AffinePoint := (z.2, z.1 / z.2)
      have h : secondAffineMap w = z := by
        apply Prod.ext
        · change z.2 * (z.1 / z.2) = z.1
          rw [hx, zero_div, mul_zero]
        · rfl
      exact ⟨.overSecond, w, congrArg (PlaneChart.affine.point) h,
        (off_second (w := w) ha hy).2 (h.symm ▸ ht)⟩
    · let w : AffinePoint := (z.1, z.2 / z.1)
      have h : firstAffineMap w = z := by
        apply Prod.ext
        · rfl
        · change z.1 * (z.2 / z.1) = z.2
          field_simp
      exact ⟨.overFirst, w, congrArg (PlaneChart.affine.point) h,
        (off_first (w := w) ha hx).2 (h.symm ▸ ht)⟩


private def blowupRep (b : BlowupChart) (w : AffinePoint) : Fin 3 → ℂ :=
  match b with
  | .overFirst => ![w.1, w.1 * w.2, 1]
  | .overSecond => ![w.1 * w.2, w.1, 1]
  | .first => ![1, w.1, w.2]
  | .second => ![w.1, 1, w.2]

private def directionRep (b : BlowupChart) (w : AffinePoint) : Fin 2 → ℂ :=
  match b with
  | .overFirst => ![1, w.2]
  | .overSecond => ![w.2, 1]
  | .first => ![1, w.1]
  | .second => ![w.1, 1]

private def directionFactor (b : BlowupChart) (w : AffinePoint) : ℂ :=
  match b with
  | .overFirst | .overSecond => w.1
  | .first | .second => 1

private lemma blowupRep_ne_zero (b : BlowupChart) (w : AffinePoint) : blowupRep b w ≠ 0 := by
  intro h
  cases b
  · simpa [blowupRep] using congrFun h (2 : Fin 3)
  · simpa [blowupRep] using congrFun h (2 : Fin 3)
  · simpa [blowupRep] using congrFun h (0 : Fin 3)
  · simpa [blowupRep] using congrFun h (1 : Fin 3)

private lemma directionRep_ne_zero (b : BlowupChart) (w : AffinePoint) : directionRep b w ≠ 0 := by
  intro h
  cases b
  · simpa [directionRep] using congrFun h (0 : Fin 2)
  · simpa [directionRep] using congrFun h (1 : Fin 2)
  · simpa [directionRep] using congrFun h (0 : Fin 2)
  · simpa [directionRep] using congrFun h (1 : Fin 2)

private lemma directionFactor_ne_zero (b : BlowupChart) (w : AffinePoint)
    (h : (b.point w).1 ≠ OMA.S_mo_227207.center) : directionFactor b w ≠ 0 := by
  intro hz
  cases b
  · apply h
    have hw : w.1 = 0 := hz
    simp [BlowupChart.point, OMA.S_mo_227207.center, hw]
    rfl
  · apply h
    have hw : w.1 = 0 := hz
    simp [BlowupChart.point, OMA.S_mo_227207.center, hw]
    rfl
  · exact one_ne_zero hz
  · exact one_ne_zero hz

private lemma blowupRep_xy (b : BlowupChart) (w : AffinePoint) (i : Fin 2) :
    blowupRep b w (Fin.castSucc i) = directionFactor b w * directionRep b w i := by
  cases b <;> fin_cases i <;> simp [blowupRep, directionRep, directionFactor]

private lemma blowup_eq_of_base_eq {b c : BlowupChart} {v w : AffinePoint}
    (h : (b.point v).1 = (c.point w).1) (hz : (b.point v).1 ≠ OMA.S_mo_227207.center) :
    b.point v = c.point w := by
  have hb : Projectivization.mk ℂ (blowupRep b v) (blowupRep_ne_zero b v) = (b.point v).1 := by
    cases b <;> rfl
  have hc : Projectivization.mk ℂ (blowupRep c w) (blowupRep_ne_zero c w) = (c.point w).1 := by
    cases c <;> rfl
  have hd : Projectivization.mk ℂ (directionRep b v) (directionRep_ne_zero b v) = (b.point v).2 := by
    cases b <;> rfl
  have he : Projectivization.mk ℂ (directionRep c w) (directionRep_ne_zero c w) = (c.point w).2 := by
    cases c <;> rfl
  obtain ⟨k, hk⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp
    (hb.trans (h.trans hc.symm))
  refine Prod.ext h ?_
  rw [← hd, ← he, Projectivization.mk_eq_mk_iff']
  refine ⟨k * directionFactor c w / directionFactor b v, ?_⟩
  funext i
  have hi := congrFun hk (Fin.castSucc i)
  simp only [Pi.smul_apply, smul_eq_mul, blowupRep_xy] at hi ⊢
  have hf := directionFactor_ne_zero b v hz
  field_simp [hf]
  linear_combination hi


private lemma lift_singular_off_node {d : ℕ} {a : Coefficients d} (ha : doubleAtCenter a)
    (hn : hasTypeAt nodeEquation (planeEquation a .affine) 0) (b : BlowupChart) (w : AffinePoint)
    (hs : singularAt (blowupEquation a b) w) :
    ∃ (c : PlaneChart) (z : AffinePoint), (b.point w).1 = c.point z ∧
      c.point z ≠ OMA.S_mo_227207.center ∧ singularAt (planeEquation a c) z := by
  cases b with
  | first =>
    refine ⟨.first, w, rfl, ?_, hs⟩
    intro h
    unfold PlaneChart.point OMA.S_mo_227207.center at h
    obtain ⟨k, hk⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
    simpa using congrFun hk (0 : Fin 3)
  | second =>
    refine ⟨.second, w, rfl, ?_, hs⟩
    intro h
    unfold PlaneChart.point OMA.S_mo_227207.center at h
    obtain ⟨k, hk⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
    simpa using congrFun hk (1 : Fin 3)
  | overFirst =>
    have hw : w.1 ≠ 0 := by
      intro h
      exact node_exceptional_smooth ha hn false w.2 (show singularAt (blowupEquation a .overFirst) (0,w.2) from
        (show w = (0,w.2) from Prod.ext h rfl) ▸ hs)
    refine ⟨.affine, firstAffineMap w, rfl, ?_, (off_first (χ := counterEquation) ha hw).1.mp hs⟩
    intro h
    unfold PlaneChart.point OMA.S_mo_227207.center at h
    obtain ⟨k, hk⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
    exact hw (by simpa [firstAffineMap] using (congrFun hk (0 : Fin 3)).symm)
  | overSecond =>
    have hw : w.1 ≠ 0 := by
      intro h
      exact node_exceptional_smooth ha hn true w.2 (show singularAt (blowupEquation a .overSecond) (0,w.2) from
        (show w = (0,w.2) from Prod.ext h rfl) ▸ hs)
    refine ⟨.affine, secondAffineMap w, rfl, ?_, (off_second (χ := counterEquation) ha hw).1.mp hs⟩
    intro h
    unfold PlaneChart.point OMA.S_mo_227207.center at h
    obtain ⟨k, hk⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
    exact hw (by simpa [secondAffineMap] using (congrFun hk (1 : Fin 3)).symm)

private lemma one_plane_singularity_lifts {χ : AffinePoint → ℂ} {d n : ℕ}
    {a : Coefficients d} (ha : a ≠ 0) {p : Fin n → AffinePoint} (hp : throughPoints a p)
    (hn : hasTypeAt nodeEquation (planeEquation a .affine) 0)
    (c : PlaneChart) (z : AffinePoint) (hz : c.point z ≠ OMA.S_mo_227207.center)
    (ht : hasTypeAt χ (planeEquation a c) z)
    (hs : ∀ (b : PlaneChart) (w : AffinePoint), singularAt (planeEquation a b) w →
      b.point w ≠ OMA.S_mo_227207.center → b.point w = c.point z) :
    Projectivization.mk ℂ a ha ∈ onBlowup χ p := by
  have hd := doubleAtCenter_of_singular (singular_of_type (by unfold nodeEquation; fun_prop)
    node_singular hn)
  obtain ⟨B, W, hBW, hT⟩ := lifted_plane_type hd c z hz ht
  refine ⟨a, ha, rfl, hd, hp, B, W, hT, fun other w ho => ?_⟩
  obtain ⟨c', z', he, hne, hS⟩ := lift_singular_off_node hd hn other w ho
  exact blowup_eq_of_base_eq (he.trans ((hs c' z' hS hne).trans hBW.symm)) (he.symm ▸ hne)

section

private def rowEvaluation {K : Type} [Field K] [Algebra K ℂ] {ι : Type} [Fintype ι]
    (x : ι → ℂ) : (ι → K) →ₗ[K] ℂ where
  toFun r := ∑ i, algebraMap K ℂ (r i) * x i
  map_add' a b := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a b := by
    simp [Algebra.smul_def, Finset.mul_sum, mul_assoc]

private lemma independent_rows_of_surj {K : Type} [Field K] [Algebra K ℂ]
    {ι κ : Type} [Fintype ι] [Fintype κ] (r : κ → ι → K)
    (h : Function.Surjective (fun x : ι → ℂ => fun j => rowEvaluation x (r j))) :
    LinearIndependent K r := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  obtain ⟨x,hx⟩ := h (Pi.single j 1)
  have e := congrArg (rowEvaluation x) ha
  simp only [map_sum, map_smul, map_zero] at e
  have hx' (i : κ) : rowEvaluation x (r i) = (Pi.single (M := fun _ : κ => ℂ) j 1) i := by simpa only using congrFun hx i
  simp only [hx'] at e
  rw [Finset.sum_eq_single j] at e
  · exact (algebraMap K ℂ).injective (by simpa [Algebra.smul_def] using e)
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp

set_option maxHeartbeats 450000 in
private lemma field_from_rows {ι κ : Type} [Fintype ι] [Fintype κ]
    {k : ℕ} (v : Fin k → ℂ) (x : ι → ℂ)
    (r : κ → ι → IntermediateField.adjoin ℚ (range v))
    (hi : LinearIndependent (IntermediateField.adjoin ℚ (range v)) r)
    (h : ∀ j, rowEvaluation x (r j) ∈ IntermediateField.adjoin ℚ (range v)) :
    ∃ w : Fin (k + (Fintype.card ι - Fintype.card κ)) → ℂ,
      IntermediateField.adjoin ℚ (range v) ≤ IntermediateField.adjoin ℚ (range w) ∧
      ∀ i, x i ∈ IntermediateField.adjoin ℚ (range w) := by
  classical
  let K := IntermediateField.adjoin ℚ (range v)
  let L : (ι → K) →ₗ[K] ℂ := rowEvaluation x
  -- Extend the independent rows to a basis and adjoin the evaluations of the complementary rows.
  let B := hi.linearIndepOn_id.extend (Set.subset_univ _)
  let b : Module.Basis B K (ι → K) := Module.Basis.extend hi.linearIndepOn_id
  letI := b.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 K (ι → K))
  have hbcard := (Module.finrank_eq_card_basis b).symm.trans
    (Module.finrank_fintype_fun_eq_card (η := ι) K)
  let incl : κ → B := fun j =>
    ⟨r j, Module.Basis.subset_extend hi.linearIndepOn_id (mem_range_self j)⟩
  have hincl : Function.Injective incl := fun i j h => hi.injective (congrArg Subtype.val h)
  let S := (range incl)ᶜ
  letI : Fintype S := Fintype.ofFinite _
  letI : Fintype (range incl) := Fintype.ofFinite _
  have hc : Fintype.card S = Fintype.card ι - Fintype.card κ := by
    rw [Fintype.card_compl_set, hbcard, ← Fintype.card_congr (Equiv.ofInjective incl hincl)]
  let e : Fin k ⊕ S ≃ Fin (k + (Fintype.card ι - Fintype.card κ)) :=
    Fintype.equivFinOfCardEq (by simp [hc])
  let w : Fin (k + (Fintype.card ι - Fintype.card κ)) → ℂ :=
    Sum.elim v (fun j : S => L (b j.val)) ∘ e.symm
  let E := IntermediateField.adjoin ℚ (range w)
  have hv : K ≤ E := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨j,rfl⟩
    exact IntermediateField.subset_adjoin _ _ ⟨e (Sum.inl j), by simp [w]⟩
  have hm (j : B) : L (b j) ∈ E := by
    by_cases hj : j ∈ range incl
    · obtain ⟨i,rfl⟩ := hj
      change L (Module.Basis.extend hi.linearIndepOn_id (incl i)) ∈ E
      rw [Module.Basis.extend_apply_self]
      exact hv (h i)
    · exact IntermediateField.subset_adjoin _ _ ⟨e (Sum.inr ⟨j,hj⟩), by simp [w]⟩
  refine ⟨w, hv, fun i => ?_⟩
  have he : x i = L (Pi.single i 1) := by
    simp [L, rowEvaluation, Pi.single_apply, apply_ite]
  rw [he, ← b.sum_repr (Pi.single i 1), map_sum]
  apply E.sum_mem
  intro j _
  rw [map_smul, Algebra.smul_def]
  exact E.mul_mem (hv (b.repr (Pi.single i 1) j).property) (hm j)

private lemma dependent_pair {K : Type*} [Field K] [Algebra K ℂ] (x : Fin 2 → ℂ)
    (h : ¬ AlgebraicIndependent K x) :
    ∃ k : Fin 2, ∀ i, IsAlgebraic (IntermediateField.adjoin K {x k}) (x i) := by
  by_cases hx : IsAlgebraic K (x 0)
  · refine ⟨1, fun i => ?_⟩
    fin_cases i
    · exact hx.extendScalars (algebraMap K (IntermediateField.adjoin K {x 1})).injective
    · exact isAlgebraic_algebraMap
        (⟨x 1, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _ )⟩ :
          IntermediateField.adjoin K {x 1})
  · refine ⟨0, fun i => ?_⟩
    fin_cases i
    · exact isAlgebraic_algebraMap
        (⟨x 0, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩ :
          IntermediateField.adjoin K {x 0})
    · rw [IntermediateField.isAlgebraic_adjoin_iff]
      apply not_not.mp
      intro h1
      apply h
      rw [AlgebraicIndependent.iff_transcendental_adjoin_image 1]
      constructor
      · let z : {j : Fin 2 // j ≠ 1} := ⟨0, by decide⟩
        haveI : Unique {j : Fin 2 // j ≠ 1} :=
          ⟨⟨z⟩, fun ⟨j,hj⟩ => Subtype.ext (by
            change j = 0
            have he : j = 0 ∨ j = 1 := by omega
            exact he.resolve_right hj)⟩
        have hdef : (default : {j : Fin 2 // j ≠ 1}) = z := Subsingleton.elim _ _
        apply algebraicIndependent_unique_type_iff.mpr
        rw [hdef]
        exact hx
      · have he : x '' ({1} : Set (Fin 2))ᶜ = {x 0} := by
          have he' : ({1} : Set (Fin 2))ᶜ = {0} := by
            ext j
            fin_cases j <;> decide
          simp [he']
        rw [he]
        exact h1

private lemma trdeg_adjoin_bound {F A ι : Type} [Field F] [Field A] [Algebra F A]
    [Fintype ι] (v : ι → A) :
    Algebra.trdeg F (IntermediateField.adjoin F (range v)) ≤ (Fintype.card ι : Cardinal) := by
  let E := IntermediateField.adjoin F (range v)
  let w : ι → E := fun i => ⟨v i, IntermediateField.subset_adjoin _ _ (mem_range_self i)⟩
  have ht : IntermediateField.adjoin F (range w) = ⊤ := by
    apply IntermediateField.lift_injective E
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← range_comp]
    change IntermediateField.adjoin F (range v) = _
    rfl
  haveI : Algebra.IsAlgebraic (Algebra.adjoin F (range w)) E := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, ht]
    infer_instance
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk F (range w)).trans (by
    simpa only [Cardinal.mk_fintype] using (Cardinal.mk_range_le (f := w)))

set_option maxHeartbeats 450000 in
private lemma independent_pairs_bound {m n : ℕ} (v : Fin m → ℂ)
    (x : Fin n × Fin 2 → ℂ) (hx : AlgebraicIndependent ℚ x)
    (h : ∀ i, ¬ AlgebraicIndependent (IntermediateField.adjoin ℚ (range v)) (fun j => x (i,j))) :
    n ≤ m := by
  classical
  let K := IntermediateField.adjoin ℚ (range v)
  choose k hk using fun i => dependent_pair (K := K) (fun j => x (i,j)) (h i)
  -- Each marked pair contributes at most one generator up to algebraic extension.
  let w : Fin m ⊕ Fin n → ℂ := Sum.elim v (fun i => x (i,k i))
  let E := IntermediateField.adjoin ℚ (range w)
  have hKE : K ≤ E := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin _ _ (mem_range_self (Sum.inl i))
  let E' := IntermediateField.extendScalars hKE
  have H (i : Fin n) (j : Fin 2) : IsAlgebraic E (x (i,j)) := by
    let Ei := IntermediateField.adjoin K {x (i,k i)}
    have hi : Ei ≤ E' := by
      apply IntermediateField.adjoin_le_iff.mpr
      intro a ha
      rw [Set.mem_singleton_iff] at ha
      subst a
      change x (i,k i) ∈ E
      exact IntermediateField.subset_adjoin ℚ (range w) ⟨Sum.inr i,rfl⟩
    letI : Algebra Ei E' := (IntermediateField.inclusion hi).toRingHom.toAlgebra
    letI : IsScalarTower Ei E' ℂ := IsScalarTower.of_algebraMap_eq fun x => rfl
    exact (hk i j).extendScalars (algebraMap Ei E').injective
  let L := algebraicClosure E ℂ
  let y : Fin n × Fin 2 → L := fun ⟨i,j⟩ => ⟨x (i,j), mem_algebraicClosure_iff.mpr (H i j)⟩
  have hy : AlgebraicIndependent ℚ y := by
    rw [algebraicIndependent_iff] at hx ⊢
    intro p hp
    apply hx p
    have he : MvPolynomial.aeval x =
        (IsScalarTower.toAlgHom ℚ L ℂ).comp (MvPolynomial.aeval y) := by
      ext i
      simp only [MvPolynomial.aeval_X, AlgHom.comp_apply]
      rcases i with ⟨i,j⟩
      rfl
    rw [he, AlgHom.comp_apply, hp, map_zero]
  letI : Algebra.IsAlgebraic E L := algebraicClosure.isAlgebraic E ℂ
  letI : FaithfulSMul E L := (faithfulSMul_iff_algebraMap_injective E L).mpr (algebraMap E L).injective
  letI : IsScalarTower ℚ E L := IsScalarTower.of_algebraMap_eq fun q => Subtype.ext rfl
  have ht : Algebra.trdeg ℚ L = Algebra.trdeg ℚ E := by
    rw [← trdeg_add_eq ℚ E (A := L), trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic E L), add_zero]
  have hf := hy.cardinalMk_le_trdeg.trans (ht.le.trans (trdeg_adjoin_bound w))
  have hn : n * 2 ≤ m + n := by exact_mod_cast (by simpa [Cardinal.mk_fintype] using hf :
    (↑(n * 2) : Cardinal) ≤ ↑(m + n))
  omega

private def homCoordinates (v : HomPoint) : Fin 3 → ℂ := ![v.1,v.2.1,v.2.2]

private def homogeneousExponent {d : ℕ} (ij : Exponents d) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm
    ![ij.val.1.val,ij.val.2.val,d - (ij.val.1.val + ij.val.2.val)]

private lemma homogeneousExponent_injective {d : ℕ} :
    Function.Injective (homogeneousExponent (d := d)) := by
  intro a b h
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext
  · simpa [homogeneousExponent] using DFunLike.congr_fun h (0 : Fin 3)
  · simpa [homogeneousExponent] using DFunLike.congr_fun h (1 : Fin 3)

set_option maxHeartbeats 450000 in
private lemma homogeneous_polynomial_coefficients {d : ℕ} (P : MvPolynomial (Fin 3) ℂ)
    (hP : P.IsHomogeneous d) :
    ∃ a : Coefficients d, ∀ v : HomPoint, homFun a v = MvPolynomial.eval (homCoordinates v) P := by
  classical
  refine ⟨fun ij => P.coeff (homogeneousExponent ij), fun v => ?_⟩
  rw [MvPolynomial.eval_eq']
  have hs : P.support ⊆ Finset.univ.image (homogeneousExponent (d := d)) := by
    intro e he
    have hd : e 0 + e 1 + e 2 = d := by
      have H := hP (MvPolynomial.mem_support_iff.mp he)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_three] at H
      simp at H
      omega
    refine Finset.mem_image.mpr ⟨expAt (i := e 0) (j := e 1) (by omega), Finset.mem_univ _, ?_⟩
    ext i
    fin_cases i <;> simp [homogeneousExponent, expAt]
    omega
  have hsum : (∑ e ∈ P.support, P.coeff e * ∏ i, homCoordinates v i ^ e i) =
      ∑ e ∈ Finset.univ.image (homogeneousExponent (d := d)),
        P.coeff e * ∏ i, homCoordinates v i ^ e i :=
    Finset.sum_subset hs (fun e _ he => by rw [MvPolynomial.notMem_support_iff.mp he, zero_mul])
  rw [hsum]
  rw [Finset.sum_image (fun a _ b _ h => homogeneousExponent_injective h)]
  unfold homFun homogeneousEquation
  apply Finset.sum_congr rfl
  intro ij _
  simp [homCoordinates, homogeneousExponent, Fin.prod_univ_three, mul_assoc]

private def homLinear (q : Fin 3 → ℂ) : MvPolynomial (Fin 3) ℂ :=
  ∑ i, MvPolynomial.C (q i) * MvPolynomial.X i

private lemma homLinear_degree (q : Fin 3 → ℂ) : (homLinear q).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_C_mul_X _ i

private lemma homLinear_eval (q : Fin 3 → ℂ) (v : HomPoint) :
    MvPolynomial.eval (homCoordinates v) (homLinear q) =
      q 0 * v.1 + q 1 * v.2.1 + q 2 * v.2.2 := by
  simp [homLinear, homCoordinates, Fin.sum_univ_three, add_assoc]

set_option maxHeartbeats 450000 in
private lemma separating_homLinear (c o : PlaneChart) (z w : AffinePoint)
    (hne : c.point z ≠ o.point w) :
    ∃ q : Fin 3 → ℂ,
      MvPolynomial.eval (homCoordinates (chartEmbed c z)) (homLinear q) = 0 ∧
      MvPolynomial.eval (homCoordinates (chartEmbed o w)) (homLinear q) ≠ 0 := by
  classical
  let V := homCoordinates (chartEmbed c z)
  let W := homCoordinates (chartEmbed o w)
  let i : Fin 3 := match c with | .affine => 2 | .first => 0 | .second => 1
  have hi : V i = 1 := by cases c <;> rfl
  have hne' : ¬ ∀ j, W j = W i * V j := by
    intro h
    have he : W = W i • V := funext h
    apply hne
    symm
    cases c <;> cases o <;>
      exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨W i, he.symm⟩
  obtain ⟨j,hj⟩ := not_forall.mp hne'
  let q : Fin 3 → ℂ := Pi.single j 1 - Pi.single i (V j)
  have hEval (v : HomPoint) :
      MvPolynomial.eval (homCoordinates v) (homLinear q) =
      homCoordinates v j - V j * homCoordinates v i := by
    simp only [homLinear, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, q,
      Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single j, Finset.sum_eq_single i]
    · simp
    all_goals simp +contextual [Pi.single_eq_of_ne, Ne.symm]
  exact ⟨q, by rw [hEval]; change V j - V j * V i = 0; rw [hi, mul_one, sub_self],
    by rw [hEval, sub_ne_zero]; simpa [V, W, mul_comm] using hj⟩

private def chartHomLinear (c : PlaneChart) (b x y : ℂ) : MvPolynomial (Fin 3) ℂ :=
  homLinear (match c with | .affine => ![x,y,b] | .first => ![b,x,y] | .second => ![x,b,y])

private lemma chartHomLinear_eval (c : PlaneChart) (b x y : ℂ) (w : AffinePoint) :
    MvPolynomial.eval (homCoordinates (chartEmbed c w)) (chartHomLinear c b x y) =
      b + x*w.1 + y*w.2 := by
  cases c <;> simp [chartHomLinear, homLinear_eval, chartEmbed] <;> ring

private lemma homLinear_along_chart (q : Fin 3 → ℂ) (c : PlaneChart) (z : AffinePoint)
    (flip : Bool) (r x : ℂ)
    (hz : MvPolynomial.eval (homCoordinates (chartEmbed c z)) (homLinear q) = 0) :
    ∃ k : ℂ, ∀ t : ℂ,
      MvPolynomial.eval (homCoordinates (chartEmbed c (adaptPair flip z r (jetRay x t)))) (homLinear q) = t*k := by
  rw [homLinear_eval] at hz
  cases c <;> cases flip <;>
    simp [chartEmbed] at hz <;>
    simp only [chartEmbed, jetRay_apply, adaptPair, homLinear_eval, Bool.false_eq_true,
      if_false, if_true, Prod.fst, Prod.snd] 
  · exact ⟨q 0 * (x-r) + q 1, fun t => by linear_combination hz⟩
  · exact ⟨q 0 + q 1*(x-r), fun t => by linear_combination hz⟩
  · exact ⟨q 1 * (x-r) + q 2, fun t => by linear_combination hz⟩
  · exact ⟨q 1 + q 2*(x-r), fun t => by linear_combination hz⟩
  · exact ⟨q 0 * (x-r) + q 2, fun t => by linear_combination hz⟩
  · exact ⟨q 0 + q 2*(x-r), fun t => by linear_combination hz⟩

private def firstJet (f : AffinePoint → ℂ) (z : AffinePoint) : Fin 3 → ℂ :=
  ![f z, fderiv ℂ f z (1,0), fderiv ℂ f z (0,1)]

private lemma firstJet_zero {f : AffinePoint → ℂ} {z : AffinePoint} (h : singularAt f z) :
    firstJet f z = 0 := by
  ext i
  fin_cases i <;> simp [firstJet, h.1, h.2]

private lemma firstJet_congr {f g : AffinePoint → ℂ} {z : AffinePoint} (h : f = g) :
    firstJet f z = firstJet g z := by rw [h]

set_option maxHeartbeats 450000 in
private lemma firstJet_mul_adjust (H : AffinePoint → ℂ) (z : AffinePoint)
    (hH : DifferentiableAt ℂ H z) (hne : H z ≠ 0) (v : Fin 3 → ℂ) :
    ∃ b x y : ℂ, firstJet (fun w => H w * (b+x*w.1+y*w.2)) z = v := by
  let q := v 0 / H z
  let x := (v 1 - fderiv ℂ H z (1,0) * q) / H z
  let y := (v 2 - fderiv ℂ H z (0,1) * q) / H z
  let b := q - x*z.1-y*z.2
  have he : b+x*z.1+y*z.2 = q := by dsimp [b]; ring
  have hL : HasFDerivAt (fun w : AffinePoint => b+x*w.1+y*w.2)
      (x • ContinuousLinearMap.fst ℂ ℂ ℂ + y • ContinuousLinearMap.snd ℂ ℂ ℂ) z := by
    have h := (((hasFDerivAt_const b z).fun_add
      (((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt (x := z)).const_mul x)).fun_add
        (((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt (x := z)).const_mul y))
    rw [zero_add] at h
    exact h
  have hF := (hH.hasFDerivAt.fun_mul hL).fderiv
  refine ⟨b,x,y, ?_⟩
  funext i
  fin_cases i <;> simp [firstJet, hF, he, smul_eq_mul, q, x, y] <;>
    field_simp [hne] <;> ring

private def monomialJet {K : Type*} [CommRing K] (z : K × K) (u v : ℕ) : Fin 3 → K :=
  ![z.1^u*z.2^v, (u:K)*z.1^(u-1)*z.2^v, (v:K)*z.1^u*z.2^(v-1)]

private lemma monomialJet_map {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (z : K × K) (u v : ℕ) (j : Fin 3) :
    f (monomialJet z u v j) = monomialJet (f z.1,f z.2) u v j := by
  fin_cases j <;> simp [monomialJet]

private lemma firstJet_monomial (z : AffinePoint) (u v : ℕ) :
    firstJet (fun w : AffinePoint => w.1^u*w.2^v) z = monomialJet z u v := by
  have h₁ := ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt (x := z)).pow u
  have h₂ := ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt (x := z)).pow v
  have hd := (h₁.fun_mul h₂).fderiv
  change fderiv ℂ (fun w : AffinePoint => w.1 ^ u * w.2 ^ v) z = _ at hd
  funext j
  fin_cases j <;> simp [firstJet, monomialJet, hd, smul_eq_mul, nsmul_eq_mul] <;> ring

private def equationJet {K : Type*} [CommRing K] {d : ℕ} (a : Exponents d → K)
    (c : PlaneChart) (z : K × K) (j : Fin 3) : K :=
  ∑ ij, a ij * monomialJet z (chartExponents c ij).val.1.val (chartExponents c ij).val.2.val j

private lemma equationJet_map {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) {d : ℕ} (a : Exponents d → K) (c : PlaneChart) (z : K × K) (j : Fin 3) :
    f (equationJet a c z j) = equationJet (f ∘ a) c (f z.1,f z.2) j := by
  simp [equationJet, monomialJet_map]

set_option maxHeartbeats 450000 in
private lemma equationJet_eq {d : ℕ} (a : Coefficients d) (c : PlaneChart) (z : AffinePoint) :
    equationJet a c z = firstJet (planeEquation a c) z := by
  let f (ij : Exponents d) (w : AffinePoint) :=
    w.1^(chartExponents c ij).val.1.val*w.2^(chartExponents c ij).val.2.val
  have he : planeEquation a c = fun w => ∑ ij : Exponents d, a ij * f ij w := by
    funext w
    cases c <;> simp [planeEquation, homogeneousEquation, f, chartExponents, expAt, mul_assoc]
  have hd (ij : Exponents d) : DifferentiableAt ℂ (f ij) z := by unfold f; fun_prop
  have hder := (HasFDerivAt.fun_sum (u := Finset.univ)
    (fun ij _ => (hd ij).hasFDerivAt.const_mul (a ij))).fderiv
  have h (ij : Exponents d) := firstJet_monomial z
    (chartExponents c ij).val.1.val (chartExponents c ij).val.2.val
  change ∀ ij, firstJet (f ij) z = _ at h
  funext j
  rw [equationJet, he]
  simp_rw [← h]
  fin_cases j <;> simp [firstJet, hder, smul_eq_mul]

private def jetRecover {K : Type*} [CommRing K] {d : ℕ} (hd : 5 ≤ d)
    (c : PlaneChart) (flip : Bool) (z : K × K) (r s : K) (b : FreeJets hd → K)
    (ij : Exponents d) : K :=
  MvPolynomial.coeff (exponentVector (chartExponents c ij))
    (chartPolynomial (completeJets hd b s) .affine
      (unadaptPair flip (MvPolynomial.C z.1,MvPolynomial.C z.2)
        (MvPolynomial.C r) (identityPolyPair K)))

private lemma jetRecover_map {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L)
    {d : ℕ} (hd : 5 ≤ d) (c : PlaneChart) (flip : Bool) (z : K × K) (r s : K)
    (b : FreeJets hd → K) (ij : Exponents d) :
    f (jetRecover hd c flip z r s b ij) =
      jetRecover hd c flip (f z.1,f z.2) (f r) (f s) (f ∘ b) ij := by
  unfold jetRecover
  rw [← MvPolynomial.coeff_map f, chartPolynomial_map]
  congr 2
  · funext i
    exact completeJets_map f hd b s i
  · cases flip <;> simp [unadaptPair, identityPolyPair]

private lemma jetRecover_eq {d : ℕ} (hd : 5 ≤ d) {a b : Coefficients d}
    (c : PlaneChart) (flip : Bool) (z : AffinePoint) (r s : ℂ)
    (he : ∀ w, planeEquation b .affine w = planeEquation a c (adaptPair flip z r w))
    (hs : constrainedJets hd b s) : jetRecover hd c flip z r s (fun i => b i.val) = a := by
  funext ij
  unfold jetRecover
  rw [completeJets_eq hd b s hs]
  exact (adapted_recover a b c flip z r he ij).symm

private def completeJetsLinear {K : Type*} [CommRing K] {d : ℕ} (hd : 5 ≤ d) (s : K) :
    (FreeJets hd → K) →ₗ[K] (Exponents d → K) where
  toFun b := completeJets hd b s
  map_add' a b := by
    ext ij
    by_cases h : ij ∈ jetIndicesSet hd
    · simp only [completeJets, dif_pos h, Pi.add_apply]
      generalize (Finset.mem_map.mp h).choose = k
      fin_cases k <;> simp [jetValue] <;> ring
    · simp [completeJets, h]
  map_smul' k b := by
    ext ij
    by_cases h : ij ∈ jetIndicesSet hd
    · simp only [completeJets, dif_pos h, Pi.smul_apply]
      generalize (Finset.mem_map.mp h).choose = t
      fin_cases t <;> simp [jetValue, smul_eq_mul] <;> ring
    · simp [completeJets, h]

private def restoreCoefficients {K : Type*} [CommRing K] {d : ℕ}
    (c : PlaneChart) (v : MvPolynomial (Fin 2) K × MvPolynomial (Fin 2) K) :
    (Exponents d → K) →ₗ[K] (Exponents d → K) where
  toFun a ij := MvPolynomial.coeff (exponentVector (chartExponents c ij))
    (chartPolynomial a .affine v)
  map_add' a b := by
    ext ij
    simp only [Pi.add_apply, chartPolynomial, map_add, add_mul, Finset.sum_add_distrib,
      MvPolynomial.coeff_add]
  map_smul' k b := by
    ext ij
    simp only [RingHom.id_apply, Pi.smul_apply, chartPolynomial, smul_eq_mul, map_mul, mul_assoc,
      ← Finset.mul_sum, MvPolynomial.coeff_C_mul]

private def jetRecoverLinear {K : Type*} [CommRing K] {d : ℕ} (hd : 5 ≤ d)
    (c : PlaneChart) (flip : Bool) (z : K × K) (r s : K) :
    (FreeJets hd → K) →ₗ[K] (Exponents d → K) :=
  (restoreCoefficients c (unadaptPair flip (MvPolynomial.C z.1,MvPolynomial.C z.2)
    (MvPolynomial.C r) (identityPolyPair K))).comp (completeJetsLinear hd s)

private lemma jetRecoverLinear_apply {K : Type*} [CommRing K] {d : ℕ} (hd : 5 ≤ d)
    (c : PlaneChart) (flip : Bool) (z : K × K) (r s : K) (b : FreeJets hd → K) :
    jetRecoverLinear hd c flip z r s b = jetRecover hd c flip z r s b := rfl

private lemma recover_of_type {d : ℕ} (hd : 5 ≤ d) (a : Coefficients d)
    (c : PlaneChart) (z : AffinePoint) (ht : hasTypeAt counterEquation (planeEquation a c) z) :
    ∃ (flip : Bool) (r s : ℂ) (b : FreeJets hd → ℂ), jetRecover hd c flip z r s b = a := by
  obtain ⟨flip, r, H, K, U, l, hH, hK, hU, hH0, hK0, hl, hlin, hEq⟩ :=
    adapt_analytic_square ht
  obtain ⟨b, hb⟩ := exists_adapted_coefficients c a flip z r
  obtain ⟨s, hs⟩ := constrainedJets_of_analytic hd b hH hK hU hH0 hK0 hl hlin (by
    filter_upwards [hEq] with w hw
    rw [hb, hw])
  exact ⟨flip, r, s, _, jetRecover_eq hd c flip z r s hb hs⟩


set_option maxHeartbeats 450000 in
private lemma homogeneous_firstJet {d : ℕ} {P : MvPolynomial (Fin 3) ℂ}
    (hP : P.IsHomogeneous d) (A : PlaneChart) (z : AffinePoint)
    (flip : Bool) (r s : ℂ) (hd : 5 ≤ d) (q : Fin 3 → ℂ)
    (hq : MvPolynomial.eval (homCoordinates (chartEmbed A z)) (homLinear q) = 0)
    (G : MvPolynomial (Fin 3) ℂ) (hPG : P = (homLinear q)^6 * G) :
    ∃ b : FreeJets hd → ℂ, ∀ c u,
      planeEquation (jetRecover hd A flip z r s b) c u =
        MvPolynomial.eval (homCoordinates (chartEmbed c u)) P := by
  obtain ⟨a, ha⟩ := homogeneous_polynomial_coefficients P hP
  have hae (c : PlaneChart) (u : AffinePoint) : planeEquation a c u =
      MvPolynomial.eval (homCoordinates (chartEmbed c u)) P := by
    rw [← ha]
    exact (congrFun (homFun_embed a c) u).symm
  obtain ⟨b, hb⟩ := exists_adapted_coefficients A a flip z r
  have hslice (k : ℕ) (hk : k ≤ 5) : homogeneousSlice b k = 0 := by
    apply Polynomial.funext
    intro x
    rw [homogeneousSlice_eval, Polynomial.eval_zero]
    obtain ⟨l, hl⟩ := homLinear_along_chart q A z flip r x hq
    let R : ℂ → ℂ := fun t =>
      l^6 * MvPolynomial.eval (homCoordinates (chartEmbed A (adaptPair flip z r (jetRay x t)))) G
    have hR : AnalyticAt ℂ R 0 := by
      let coord (t : ℂ) := homCoordinates (chartEmbed A (adaptPair flip z r (jetRay x t)))
      have hc (i : Fin 3) : AnalyticAt ℂ (fun t => coord t i) 0 := by
        cases A <;> cases flip <;> fin_cases i <;>
          dsimp [coord, homCoordinates, chartEmbed, adaptPair] <;>
          (try simp only [jetRay_apply]) <;> fun_prop
      exact analyticAt_const.mul (AnalyticAt.aeval_mvPolynomial (f := coord) hc G)
    have hf : AnalyticAt ℂ (planeEquation b .affine ∘ jetRay x) 0 :=
      (planeEquation_analytic b .affine _).comp ((jetRay x).analyticAt 0)
    rw [scalarJet_eq_of_error hf (analyticAt_const (v := (0 : ℂ))) hR (n := k) (k := 6)
      (by omega) (Filter.Eventually.of_forall fun t => by
        simp only [Function.comp_apply, hb, hae, hPG, map_mul, map_pow, hl, R, zero_add]
        ring)]
    simp [scalarJet]
  have hlow (i j : ℕ) (h : i+j ≤ 5) : lowCoeff hd i j b = 0 := by
    rw [lowCoeff_eq_slice hd b i j h, hslice _ h, Polynomial.coeff_zero]
  have hcon : constrainedJets hd b s := by
    unfold constrainedJets
    simp (disch := decide) [hlow]
  refine ⟨fun ij => b ij.val, ?_⟩
  rw [jetRecover_eq hd A flip z r s hb hcon]
  exact hae

private lemma homLinear_diff (q : Fin 3 → ℂ) (c : PlaneChart) (z : AffinePoint) :
    DifferentiableAt ℂ (fun w => MvPolynomial.eval (homCoordinates (chartEmbed c w)) (homLinear q)) z := by
  simp only [homLinear_eval]
  cases c <;> simp only [chartEmbed] <;> fun_prop

private lemma chartHomLinear_diff (c c' : PlaneChart) (b x y : ℂ) (z : AffinePoint) :
    DifferentiableAt ℂ (fun w => MvPolynomial.eval
      (homCoordinates (chartEmbed c' w)) (chartHomLinear c b x y)) z :=
  homLinear_diff _ _ _

set_option maxHeartbeats 450000 in
private lemma single_prescribed_jet {d : ℕ} (hd : 12 ≤ d) (h5 : 5 ≤ d)
    (A O T : PlaneChart) (z w v : AffinePoint) (flip : Bool) (r s : ℂ)
    (ha : A.point z ≠ T.point v) (ho : O.point w ≠ T.point v) (j : Fin 3 → ℂ) :
    ∃ x : FreeJets h5 → ℂ,
      equationJet (jetRecover h5 A flip z r s x) T v = j ∧
      equationJet (jetRecover h5 A flip z r s x) O w = 0 := by
  obtain ⟨q, hq, hqt⟩ := separating_homLinear A T z v ha
  obtain ⟨u, hu, hut⟩ := separating_homLinear O T w v ho
  -- The sixth power preserves the adapted jet and the square kills the first jet at O.
  let P₀ := (homLinear q)^6
  let P₁ := (homLinear u)^2
  let P₂ := (chartHomLinear T 1 0 0)^(d-9)
  let ev (c : PlaneChart) (y : AffinePoint) := MvPolynomial.eval (homCoordinates (chartEmbed c y))
  let H : AffinePoint → ℂ := fun y => ev T y (P₀ * P₁ * P₂)
  have hH : DifferentiableAt ℂ H v := by
    simp only [H, ev, P₀, P₁, P₂, map_mul, map_pow]
    exact (((homLinear_diff q T v).pow 6).mul
      ((homLinear_diff u T v).pow 2)).mul ((chartHomLinear_diff T T 1 0 0 v).pow _)
  have hne : H v ≠ 0 := by
    simp only [H, ev, P₀, P₁, P₂, map_mul, map_pow, chartHomLinear_eval,
      zero_mul, add_zero, one_pow, mul_one]
    exact mul_ne_zero (pow_ne_zero _ hqt) (pow_ne_zero _ hut)
  obtain ⟨b,x,y,hj⟩ := firstJet_mul_adjust H v hH hne j
  let L := chartHomLinear T b x y
  let P := P₀ * P₁ * P₂ * L
  have hP : P.IsHomogeneous d := by
    have he : 1*6 + 1*2 + 1*(d-9) + 1 = d := by omega
    rw [← he]
    exact ((((homLinear_degree q).pow 6).mul ((homLinear_degree u).pow 2)).mul
      ((homLinear_degree _).pow (d-9))).mul (homLinear_degree _)
  have hPG : P = (homLinear q)^6 * (P₁ * P₂ * L) := by dsimp [P, P₀]; ring
  obtain ⟨a, ha⟩ := homogeneous_firstJet hP A z flip r s h5 q hq _ hPG
  refine ⟨a, ?_, ?_⟩
  · rw [equationJet_eq, firstJet_congr (funext (ha T))]
    have he : (fun w => ev T w P) = fun w => H w * (b+x*w.1+y*w.2) := by
      funext w
      simp [ev, P, H, L, chartHomLinear_eval]
    exact (firstJet_congr he).trans hj
  · rw [equationJet_eq, firstJet_congr (funext (ha O))]
    have he : (fun y => ev O y P) =
        fun y => (ev O y P₀ * ev O y P₂ * ev O y L) * (ev O y (homLinear u))^2 := by
      funext v
      simp [P, P₁, ev]
      ring
    apply Eq.trans (firstJet_congr he)
    apply firstJet_zero
    have ht : zeroJet (fun t : ℂ => t^2) (ev O w (homLinear u)) := by
      change zeroJet (fun t : ℂ => t^2) (MvPolynomial.eval _ (homLinear u))
      rw [hu]
      refine ⟨by simp, ?_⟩
      have hd := ((hasFDerivAt_id (𝕜 := ℂ) (0 : ℂ)).pow 2).fderiv
      change fderiv ℂ (fun t : ℂ => t^2) 0 = _ at hd
      rw [hd]
      simp
    have hsq (t : ℂ) : DifferentiableAt ℂ (fun s : ℂ => s^2) t :=
      (differentiableAt_id (𝕜 := ℂ) (x := t)).fun_pow 2
    have hU : DifferentiableAt ℂ (fun y => ev O y (homLinear u)) w := homLinear_diff u O w
    have hV : DifferentiableAt ℂ (fun y => ev O y P₀ * ev O y P₂ * ev O y L) w := by
      simp only [P₀, P₂, L, ev, map_pow]
      exact ((((homLinear_diff q O w).pow 6).mul
        ((chartHomLinear_diff T O 1 0 0 w).pow _)).mul (chartHomLinear_diff T O b x y w))
    exact zeroJet_mul_comp (f := fun t : ℂ => t^2) (A := fun y => ev O y (homLinear u))
      (b := fun y => ev O y P₀ * ev O y P₂ * ev O y L) (hsq _) hU hV ht

private def doubleJetLinear {K : Type*} [CommRing K] {d : ℕ} (hd : 5 ≤ d)
    (A O T : PlaneChart) (z w v : K × K) (flip : Bool) (r s : K) :
    (FreeJets hd → K) →ₗ[K] ((Fin 3 ⊕ Fin 3) → K) :=
  { toFun := fun x => Sum.elim
      (equationJet (jetRecover hd A flip z r s x) O w)
      (equationJet (jetRecover hd A flip z r s x) T v)
    map_add' := fun x y => funext fun i => by
      cases i <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
        ← jetRecoverLinear_apply, map_add, equationJet, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    map_smul' := fun k x => funext fun i => by
      cases i <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, RingHom.id_apply,
        ← jetRecoverLinear_apply, map_smul, equationJet, Pi.smul_apply, smul_eq_mul,
        mul_assoc, Finset.mul_sum] }

private lemma doubleJetLinear_map {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) {d : ℕ} (hd : 5 ≤ d) (A O T : PlaneChart) (z w v : K × K)
    (flip : Bool) (r s : K) (x : FreeJets hd → K) (i : Fin 3 ⊕ Fin 3) :
    f (doubleJetLinear hd A O T z w v flip r s x i) =
      doubleJetLinear hd A O T (f z.1,f z.2) (f w.1,f w.2) (f v.1,f v.2)
        flip (f r) (f s) (f ∘ x) i := by
  cases i <;> simp only [doubleJetLinear, LinearMap.coe_mk, AddHom.coe_mk,
    Sum.elim_inl, Sum.elim_inr, equationJet_map] <;>
    congr 1 <;> funext ij <;> exact jetRecover_map f hd A flip z r s x ij

private lemma doubleJetLinear_surj {d : ℕ} (hd : 12 ≤ d) (h5 : 5 ≤ d)
    (A O T : PlaneChart) (z w v : AffinePoint) (flip : Bool) (r s : ℂ)
    (haw : A.point z ≠ O.point w) (hav : A.point z ≠ T.point v)
    (ho : O.point w ≠ T.point v) :
    Function.Surjective (doubleJetLinear h5 A O T z w v flip r s) := by
  intro y
  obtain ⟨x₁,h₁,h₁'⟩ := single_prescribed_jet hd h5 A T O z v w flip r s haw
    (Ne.symm ho) (y ∘ Sum.inl)
  obtain ⟨x₂,h₂,h₂'⟩ := single_prescribed_jet hd h5 A O T z w v flip r s hav ho (y ∘ Sum.inr)
  refine ⟨x₁+x₂, ?_⟩
  rw [map_add]
  funext i
  cases i with
  | inl i => change equationJet _ O w i + equationJet _ O w i = y (.inl i)
             rw [h₁,h₂',Pi.zero_apply,add_zero]; rfl
  | inr i => change equationJet _ T v i + equationJet _ T v i = y (.inr i)
             rw [h₁',h₂,Pi.zero_apply,zero_add]; rfl

end

private def augmentedJet {K : Type*} [CommRing K] {ι σ : Type*}
    (L : (ι → K) →ₗ[K] (σ → K)) (j : ι) :
    (ι → K) →ₗ[K] ((σ ⊕ Unit) → K) where
  toFun x := Sum.elim (L x) (fun _ => x j)
  map_add' x y := by funext i; cases i <;> simp
  map_smul' k x := by funext i; cases i <;> simp

private lemma augmentedJet_surj {ι σ : Type*} (L : (ι → ℂ) →ₗ[ℂ] (σ → ℂ)) (j : ι)
    (hL : Function.Surjective L) (x : ι → ℂ) (hx : L x = 0) (hj : x j ≠ 0) :
    Function.Surjective (augmentedJet L j) := by
  intro y
  obtain ⟨z, hz⟩ := hL (y ∘ Sum.inl)
  let k := (y (Sum.inr ()) - z j) / x j
  refine ⟨z + k • x, ?_⟩
  funext i
  cases i with
  | inl i => change L (z + k • x) i = y (.inl i)
             simp [hz, hx]
  | inr i => cases i
             change z j + k * x j = _
             simp [k, hj]

private lemma rows_apply_eq {K : Type} [Field K] [Algebra K ℂ]
    {ι σ : Type} [Fintype ι] [DecidableEq ι]
    (LK : (ι → K) →ₗ[K] (σ → K)) (L : (ι → ℂ) →ₗ[ℂ] (σ → ℂ))
    (hL : ∀ x i, algebraMap K ℂ (LK x i) = L (algebraMap K ℂ ∘ x) i)
    (x : ι → ℂ) (i : σ) :
    rowEvaluation x (fun j => LK (Pi.single j 1) i) = L x i := by
  have hx : x = ∑ j : ι, x j • Pi.single j (1 : ℂ) := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [Pi.single_eq_of_ne hb.symm]
    · simp
  have hc (j : ι) : (algebraMap K ℂ ∘ Pi.single j (1 : K)) = Pi.single j (1 : ℂ) := by
    funext k
    by_cases h : k = j <;> simp [Function.comp_apply, h]
  unfold rowEvaluation
  simp only [LinearMap.coe_mk, AddHom.coe_mk, hL, hc]
  conv_rhs => rw [hx, map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

private lemma marked_pair_dependent {d n : ℕ} (E : IntermediateField ℚ ℂ)
    (a : Coefficients d) (ha : a ≠ 0) (hE : ∀ ij, a ij ∈ E)
    (p : Fin n → AffinePoint) (hp : throughPoints a p) (i : Fin n) :
    ¬ AlgebraicIndependent E (fun j => pointCoordinates p (i,j)) := by
  intro hind
  let Q : MvPolynomial (Fin 2) E :=
    ∑ ij : Exponents d, MvPolynomial.monomial (exponentVector ij) (⟨a ij,hE ij⟩ : E)
  have hM : MvPolynomial.map (algebraMap E ℂ) Q = affinePolynomial a := by
    simp [Q, affinePolynomial]
  have hQ : Q ≠ 0 := by
    intro hz
    exact affinePolynomial_ne_zero ha (by rw [← hM, hz, map_zero])
  apply hQ
  apply algebraicIndependent_iff.mp hind
  rw [MvPolynomial.aeval_def, ← MvPolynomial.eval_map, hM, affinePolynomial_eval]
  simpa [pointCoordinates] using hp i

set_option maxHeartbeats 500000 in
private lemma no_third_singularity (d : ℕ) (hd : 12 ≤ d)
    (p : Fin (markCount d) → AffinePoint) (hp : AlgebraicIndependent ℚ (pointCoordinates p))
    (a : Coefficients d) (ha : a ≠ 0) (hap : throughPoints a p)
    (hc : singularAt (planeEquation a .affine) 0) (A T : PlaneChart) (z v : AffinePoint)
    (hz : A.point z ≠ OMA.S_mo_227207.center)
    (ht : hasTypeAt counterEquation (planeEquation a A) z)
    (hv : T.point v ≠ OMA.S_mo_227207.center) (hs : singularAt (planeEquation a T) v) :
    T.point v = A.point z := by
  classical
  by_contra hne
  let h5 : 5 ≤ d := by omega
  obtain ⟨flip,r,s,b,hb⟩ := recover_of_type h5 a A z ht
  let L := doubleJetLinear h5 A .affine T z 0 v flip r s
  have hLb : L b = 0 := by
    funext i
    cases i with
    | inl i => change equationJet (jetRecover h5 A flip z r s b) .affine 0 i = _
               rw [hb, equationJet_eq, firstJet_zero hc]; rfl
    | inr i => change equationJet (jetRecover h5 A flip z r s b) T v i = _
               rw [hb, equationJet_eq, firstJet_zero hs]; rfl
  have hbne : b ≠ 0 := by
    intro hb0
    apply ha
    rw [← hb, ← jetRecoverLinear_apply, hb0, map_zero]
  obtain ⟨j,hj⟩ : ∃ j, b j ≠ 0 := by
    contrapose! hbne
    exact funext hbne
  have hsurj : Function.Surjective L :=
    doubleJetLinear_surj hd h5 A .affine T z 0 v flip r s hz (Ne.symm hne) hv.symm
  let u : Fin 6 → ℂ := ![z.1,z.2,r,s,v.1,v.2]
  let K := IntermediateField.adjoin ℚ (range u)
  let U (i : Fin 6) : K := ⟨u i, IntermediateField.subset_adjoin ℚ _ (mem_range_self i)⟩
  let zK : K × K := (U 0,U 1)
  let vK : K × K := (U 4,U 5)
  let rK := U 2
  let sK := U 3
  let LK := doubleJetLinear h5 A .affine T zK 0 vK flip rK sK
  let M := augmentedJet L j
  let MK := augmentedJet LK j
  have hmap (x : FreeJets h5 → K) (i : (Fin 3 ⊕ Fin 3) ⊕ Unit) :
      algebraMap K ℂ (MK x i) = M (algebraMap K ℂ ∘ x) i := by
    cases i with
    | inl i =>
      change algebraMap K ℂ (LK x i) = L (algebraMap K ℂ ∘ x) i
      unfold LK L
      rw [doubleJetLinear_map]
      simp only [Prod.fst_zero, Prod.snd_zero, map_zero]
      rfl
    | inr i => rfl
  let rows (i : (Fin 3 ⊕ Fin 3) ⊕ Unit) (k : FreeJets h5) : K := MK (Pi.single k 1) i
  have hrow (x : FreeJets h5 → ℂ) (i : (Fin 3 ⊕ Fin 3) ⊕ Unit) :
      rowEvaluation x (rows i) = M x i :=
    rows_apply_eq MK M hmap x i
  have hind : LinearIndependent K rows :=
    independent_rows_of_surj rows (by simpa only [hrow] using augmentedJet_surj L j hsurj b hLb hj)
  -- Normalize one nonzero coordinate so the seventh row has prescribed value one.
  let b' : FreeJets h5 → ℂ := (b j)⁻¹ • b
  have hval (i : (Fin 3 ⊕ Fin 3) ⊕ Unit) : rowEvaluation b' (rows i) ∈ K := by
    rw [hrow]
    cases i with
    | inl i => change L ((b j)⁻¹ • b) i ∈ K
               rw [map_smul, hLb, smul_zero, Pi.zero_apply]
               exact K.zero_mem
    | inr i => change (b j)⁻¹ * b j ∈ K
               rw [inv_mul_cancel₀ hj]
               exact K.one_mem
  obtain ⟨w,hKw,hw⟩ := field_from_rows u b' rows hind hval
  let E := IntermediateField.adjoin ℚ (range w)
  let B (i : FreeJets h5) : E := ⟨b' i,hw i⟩
  let f : K →+* E := (IntermediateField.inclusion hKw).toRingHom
  let a' := jetRecover h5 A flip z r s b'
  have ha' : a' = (b j)⁻¹ • a := by
    unfold a' b'
    rw [← jetRecoverLinear_apply, map_smul, jetRecoverLinear_apply, hb]
  have ha'E (ij : Exponents d) : a' ij ∈ E := by
    have he := jetRecover_map (algebraMap E ℂ) h5 A flip (f zK.1,f zK.2) (f rK) (f sK) B ij
    change algebraMap E ℂ _ = a' ij at he
    exact he ▸ (jetRecover h5 A flip (f zK.1,f zK.2) (f rK) (f sK) B ij).property
  have ha'ne : a' ≠ 0 := by
    rw [ha']
    exact smul_ne_zero (inv_ne_zero hj) ha
  have hthrough : throughPoints a' p := by
    intro i
    rw [ha']
    rw [affineEquation_smul]
    rw [hap i, mul_zero]
  have hbound := independent_pairs_bound w (pointCoordinates p) hp
    (marked_pair_dependent E a' ha'ne ha'E p hthrough)
  have hcard : Fintype.card (FreeJets h5) = markCount d := by
    have h := coverVars_card h5
    rw [Fintype.card_sum, Fintype.card_fin] at h
    omega
  have hrows := hind.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, hcard] at hrows
  have h7 : Fintype.card ((Fin 3 ⊕ Fin 3) ⊕ Unit) = 7 := by decide
  rw [h7] at hrows
  rw [hcard,h7] at hbound
  omega

private lemma dense_plane_subset (d : ℕ) (hd : 12 ≤ d) :
    Dense {p : Fin (markCount d) → AffinePoint |
      inPlane (d := d) counterEquation p ⊆ onBlowup (d := d) counterEquation p} := by
  apply (dense_independent_coordinates (markCount d)).mono
  intro p hp C hC
  obtain ⟨a,ha,rfl,hap,hn,A,z,hz,ht⟩ := hC
  have hc := singular_of_type (by unfold nodeEquation; fun_prop) node_singular hn
  apply one_plane_singularity_lifts ha hap hn A z hz ht
  intro T v hs hv
  exact no_third_singularity d hd p hp a ha hap hc A T z v hz ht hv hs

end
end OMA.Mo227207

open OMA.S_mo_227207 OMA.Mo227207

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_227207.main) := by
  intro h
  obtain ⟨D, hD⟩ := h counterEquation counter_isolated
  let d := max D 12
  have hd : 12 ≤ d := le_max_right _ _
  obtain ⟨n, c, g, hg, hdim, hcount⟩ := hD d (le_max_left _ _)
  have hle := plane_dimension_bound d hd
  rw [hdim] at hle
  have hle' : n + 4 ≤ markCount d + 4 := by exact_mod_cast hle
  have hnm : n ≤ markCount d := Nat.le_of_add_le_add_right hle'
  obtain ⟨U, hUo, hUn, hU⟩ := extra_open d hd
  rcases hnm.lt_or_eq with hlt | he
  · obtain ⟨p, hp, hgp⟩ := choose_extended_points hlt.le hg hUo hUn
    have hi := shorter_count_infinite hlt hUo p hp (fun q hq => by
      obtain ⟨C, hC, _⟩ := hU q hq
      exact ⟨C, hC⟩)
    have hc := (hcount (p ∘ Fin.castLE hlt.le) hgp).2.2.1
    exact (ENat.coe_ne_top c) (hc.symm.trans hi.encard_eq)
  · subst n
    let V : Set (Fin (markCount d) → AffinePoint) :=
      {p | MvPolynomial.eval (pointCoordinates p) g ≠ 0}
    have hVo : IsOpen V :=
      isOpen_ne_fun (g.continuous_eval.comp (continuous_pointCoordinates _)) continuous_const
    obtain ⟨p, hp, hpg⟩ := point_eval_in_open hg hUo hUn
    obtain ⟨q, hq, hs⟩ := (dense_plane_subset d hd).inter_open_nonempty (U ∩ V)
      (hUo.inter hVo) ⟨p, hp, hpg⟩
    have hc := hcount q hq.2
    exact count_distinct_of_extra hs (hU q hq.1) c hc.2.2.2 hc.2.2.1

