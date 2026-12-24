import OMAStatements.S_mo_507056

/-!
# Disproof of MO 507056

We disprove the claimed splitting of the normal bundle sequence
`0 → N_{Y/E} → N_{Y/X} → N_{E/X}|_Y → 0` for `Y = ℙ(F) ⊂ E = Bl_Z(ℙⁿ)` by exhibiting
an explicit smooth counterexample: the twisted cubic `Z ⊂ ℙ³_ℂ` with a rank-1
subbundle `F ≅ O_{ℙ¹}(5) ⊆ N_{Z/ℙ³} ≅ O_{ℙ¹}(5) ⊕ O_{ℙ¹}(5)` defined by the
conormal subbundle `G* = span(Y₀)` on `U₀` and `span(Y₁)` on `U₃`.

On the blowup overlap `W₀ ∩ W₁`, the exact polynomial relation
`D · u₁ = (w · u) · u₀ - w · X₀` (with `D = X₀(u + u₀)² + v²`, `D / w³ ≡ a⁵ (mod I_Y)`)
forces any global `O_Y`-linear splitting applied to the global section
`v₀(X₀) = 1`, `v₁ = a⁵ · v₁_unit` to satisfy the Laurent polynomial identity
`T⁻¹ · ev_Z(h₁) = T⁴ · ev_Z(g₀) - T³` in `ℂ[T, T⁻¹]`, where `ev_Z(h₁) ∈ ℂ[T⁻¹]`
and `ev_Z(g₀) ∈ ℂ[T]`. Comparing the coefficient of `T³` yields `0 = -1`.
-/

namespace MO507056Disproof

noncomputable section

open OMA.S_mo_507056 MvPolynomial

/-! ### 1. Coordinates and defining polynomials of the twisted cubic in `ℙ³_ℂ` -/

private abbrev T0 : HomogRing 3 := X 0
private abbrev T1 : HomogRing 3 := X 1
private abbrev T2 : HomogRing 3 := X 2
private abbrev T3 : HomogRing 3 := X 3

private abbrev Q1 : HomogRing 3 := T0 * T2 - T1 ^ 2
private abbrev Q2 : HomogRing 3 := T0 * T3 - T1 * T2
private abbrev Q3 : HomogRing 3 := T1 * T3 - T2 ^ 2

private lemma uC_ne : (1 : Fin 4) ≠ 0 := by decide
private lemma vC_ne : (2 : Fin 4) ≠ 0 := by decide
private lemma wC_ne : (3 : Fin 4) ≠ 0 := by decide

private def uC : AffineCoord 3 0 := ⟨1, uC_ne⟩
private def vC : AffineCoord 3 0 := ⟨2, vC_ne⟩
private def wC : AffineCoord 3 0 := ⟨3, wC_ne⟩

private lemma vC_ne_uC : vC ≠ uC := by decide
private lemma wC_ne_uC : wC ≠ uC := by decide
private lemma wC_ne_vC : wC ≠ vC := by decide

private abbrev uP : AffineRing 3 0 := X uC
private abbrev vP : AffineRing 3 0 := X vC
private abbrev wP : AffineRing 3 0 := X wC

private abbrev x0Poly : AffineRing 3 0 := vP - uP ^ 2
private abbrev y0Poly : AffineRing 3 0 := wP - 2 * uP * vP + uP ^ 3

private lemma aC_ne : (2 : Fin 4) ≠ 3 := by decide
private lemma bC_ne : (1 : Fin 4) ≠ 3 := by decide
private lemma cC_ne : (0 : Fin 4) ≠ 3 := by decide

private def aC : AffineCoord 3 3 := ⟨2, aC_ne⟩
private def bC : AffineCoord 3 3 := ⟨1, bC_ne⟩
private def cC : AffineCoord 3 3 := ⟨0, cC_ne⟩

private lemma bC_ne_aC : bC ≠ aC := by decide
private lemma cC_ne_aC : cC ≠ aC := by decide
private lemma cC_ne_bC : cC ≠ bC := by decide

private abbrev aP : AffineRing 3 3 := X aC
private abbrev bP : AffineRing 3 3 := X bC
private abbrev cP : AffineRing 3 3 := X cC

private abbrev x1Poly : AffineRing 3 3 := cP - 2 * aP * bP + aP ^ 3
private abbrev y1Poly : AffineRing 3 3 := bP - aP ^ 2

private lemma coord0_cases (k : AffineCoord 3 0) : k = uC ∨ k = vC ∨ k = wC := by
  rcases k with ⟨j, hj⟩
  fin_cases j
  · exact absurd rfl hj
  · left; rfl
  · right; left; rfl
  · right; right; rfl

private lemma coord3_cases (k : AffineCoord 3 3) : k = aC ∨ k = bC ∨ k = cC := by
  rcases k with ⟨j, hj⟩
  fin_cases j
  · right; right; rfl
  · right; left; rfl
  · left; rfl
  · exact absurd rfl hj

/-! ### 2. Homogeneous prime ideal of the twisted cubic -/

private def tcParam : HomogRing 3 →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  aeval ![X 0 ^ 3, X 0 ^ 2 * X 1, X 0 * X 1 ^ 2, X 1 ^ 3]

private def I_tc : Ideal (HomogRing 3) :=
  RingHom.ker tcParam.toRingHom

private lemma I_tc_prime : I_tc.IsPrime :=
  RingHom.ker_isPrime tcParam.toRingHom

private lemma tcParam_X_homog (i : Fin 4) : (tcParam (X i)).IsHomogeneous 3 := by
  fin_cases i
  · simp only [tcParam, aeval_X, Fin.zero_eta, Matrix.cons_val_zero]
    simpa using (isHomogeneous_X ℂ (0 : Fin 2)).pow 3
  · simp only [tcParam, aeval_X, Fin.mk_one, Matrix.cons_val_one]
    simpa using ((isHomogeneous_X ℂ (0 : Fin 2)).pow 2).mul (isHomogeneous_X ℂ (1 : Fin 2))
  · simp only [tcParam, aeval_X]
    change ((X 0 : MvPolynomial (Fin 2) ℂ) * X 1 ^ 2).IsHomogeneous 3
    simpa using (isHomogeneous_X ℂ (0 : Fin 2)).mul ((isHomogeneous_X ℂ (1 : Fin 2)).pow 2)
  · simp only [tcParam, aeval_X]
    change ((X 1 : MvPolynomial (Fin 2) ℂ) ^ 3).IsHomogeneous 3
    simpa using (isHomogeneous_X ℂ (1 : Fin 2)).pow 3

private lemma tcParam_monomial_homog (m : Fin 4 →₀ ℕ) (c : ℂ) (d : ℕ)
    (hd : Finsupp.weight 1 m = d) :
    (tcParam (monomial m c)).IsHomogeneous (3 * d) := by
  rw [monomial_eq, map_mul, algHom_C, map_finsuppProd]
  have hprod : (m.prod fun i e => tcParam (X i) ^ e).IsHomogeneous (3 * d) := by
    rw [Finsupp.prod]
    have hsum : ∑ i ∈ m.support, 3 * m i = 3 * d := by
      rw [← Finset.mul_sum]
      congr 1
      simpa [Finsupp.weight_apply, Finsupp.sum] using hd
    rw [← hsum]
    refine IsHomogeneous.prod m.support (fun i => tcParam (X i) ^ m i) (fun i => 3 * m i) ?_
    intro i _
    convert (tcParam_X_homog i).pow (m i) using 1
  simpa using (isHomogeneous_C (Fin 2) c).mul hprod

private lemma tcParam_isHomogeneous {g : HomogRing 3} {d : ℕ} (hg : g.IsHomogeneous d) :
    (tcParam g).IsHomogeneous (3 * d) := by
  rw [g.as_sum, map_sum]
  refine IsHomogeneous.sum g.support _ (3 * d) ?_
  intro m hm
  exact tcParam_monomial_homog m (coeff m g) d (hg (mem_support_iff.mp hm))

private lemma I_tc_homog :
    ∀ f ∈ I_tc, ∀ d : ℕ, homogeneousComponent d f ∈ I_tc := by
  intro f hf d
  change tcParam (homogeneousComponent d f) = 0
  have hf0 : tcParam f = 0 := hf
  have hsum : f = ∑ k ∈ Finset.range (f.totalDegree + 1), homogeneousComponent k f :=
    (sum_homogeneousComponent f).symm
  have h0 : homogeneousComponent (3 * d) (tcParam f) = 0 := by
    rw [hf0, map_zero]
  rw [hsum, map_sum, map_sum] at h0
  by_cases hd : d < f.totalDegree + 1
  · have hsingle :
        ∑ k ∈ Finset.range (f.totalDegree + 1),
          homogeneousComponent (3 * d) (tcParam (homogeneousComponent k f)) =
        tcParam (homogeneousComponent d f) := by
      rw [Finset.sum_eq_single d]
      · exact homogeneousComponent_eq_self
          (tcParam_isHomogeneous (homogeneousComponent_isHomogeneous d f))
      · intro k _ hkd
        have hne : 3 * d ≠ 3 * k := by omega
        have hmem : tcParam (homogeneousComponent k f) ∈ homogeneousSubmodule (Fin 2) ℂ (3 * k) :=
          tcParam_isHomogeneous (homogeneousComponent_isHomogeneous k f)
        rw [homogeneousComponent_of_mem hmem, if_neg hne]
      · intro hmem; exact absurd (Finset.mem_range.mpr hd) hmem
    rw [hsingle] at h0
    exact h0
  · have hlt : f.totalDegree < d := by omega
    rw [homogeneousComponent_eq_zero d f hlt, map_zero]

private lemma Q1_mem_I_tc : Q1 ∈ I_tc := by
  change tcParam (T0 * T2 - T1 ^ 2) = 0
  simp [tcParam]; ring

private lemma Q2_mem_I_tc : Q2 ∈ I_tc := by
  change tcParam (T0 * T3 - T1 * T2) = 0
  simp [tcParam]; ring

private lemma Q3_mem_I_tc : Q3 ∈ I_tc := by
  change tcParam (T1 * T3 - T2 ^ 2) = 0
  simp [tcParam]; ring

private lemma eval_eq_tcParam (s t : ℂ) (f : HomogRing 3) :
    eval ![s ^ 3, s ^ 2 * t, s * t ^ 2, t ^ 3] f = eval ![s, t] (tcParam f) := by
  have h : (aeval ![s ^ 3, s ^ 2 * t, s * t ^ 2, t ^ 3] : HomogRing 3 →ₐ[ℂ] ℂ) =
      (aeval ![s, t]).comp tcParam := by
    apply algHom_ext
    intro i; fin_cases i <;> simp [tcParam]
  simpa [aeval_def] using AlgHom.congr_fun h f

private lemma I_tc_nonempty :
    ∃ pt : Fin 4 → ℂ, pt ≠ 0 ∧ ∀ f ∈ I_tc, eval pt f = 0 := by
  refine ⟨![1, 0, 0, 0], ?_, ?_⟩
  · intro h
    have h0 := congr_fun h 0
    simp at h0
  · intro f hf
    have hf0 : tcParam f = 0 := hf
    have hpt : (![1, 0, 0, 0] : Fin 4 → ℂ) = ![(1 : ℂ) ^ 3, 1 ^ 2 * 0, 1 * 0 ^ 2, 0 ^ 3] := by
      ext i; fin_cases i <;> simp
    rw [hpt, eval_eq_tcParam, hf0, map_zero]

/-! ### 3. Injectivity of `chartToFuncField` and chart isomorphism -/

private lemma T_ne_zero (i : Fin 4) :
    algebraMap (HomogRing 3) (FuncField 3) (X i) ≠ 0 := by
  intro h
  have h0 : (X i : HomogRing 3) = 0 :=
    IsFractionRing.injective (HomogRing 3) (FuncField 3) (h.trans (map_zero _).symm)
  exact X_ne_zero i h0

private lemma chartToFuncField_clear (i : Fin 4) (p : AffineRing 3 i) :
    ∃ (d : ℕ) (H : HomogRing 3),
      chartToFuncField 3 i p =
        algebraMap (HomogRing 3) (FuncField 3) H /
          algebraMap (HomogRing 3) (FuncField 3) (X i ^ d) ∧
      dehomog 3 i H = p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, C c, ?_, ?_⟩
    · simp only [chartToFuncField, aeval_C, pow_zero, map_one, div_one]
      rw [IsScalarTower.algebraMap_apply ℂ (HomogRing 3) (FuncField 3)]; rfl
    · simp [dehomog]
  | add p q hp hq =>
    rcases hp with ⟨d1, H1, h1, hd1⟩
    rcases hq with ⟨d2, H2, h2, hd2⟩
    refine ⟨d1 + d2, X i ^ d2 * H1 + X i ^ d1 * H2, ?_, ?_⟩
    · have hXi := T_ne_zero i
      rw [map_add, h1, h2]
      simp only [map_add, map_mul, map_pow, pow_add]
      field_simp [hXi]
    · have hXi : dehomog 3 i (X i) = 1 := by simp [dehomog]
      rw [map_add, map_mul, map_mul, map_pow, map_pow, hXi, one_pow, one_pow,
        one_mul, one_mul, hd1, hd2]
  | mul_X p k hp =>
    rcases hp with ⟨d1, H1, h1, hd1⟩
    refine ⟨d1 + 1, H1 * X k.1, ?_, ?_⟩
    · have hXi := T_ne_zero i
      rw [map_mul, h1]
      simp only [chartToFuncField, aeval_X, map_mul, map_pow, pow_succ]
      field_simp [hXi]
    · have hXk : dehomog 3 i (X k.1) = X k := by simp [dehomog, k.2]
      rw [map_mul, hd1, hXk]

private lemma chartToFuncField_injective (i : Fin 4) :
    Function.Injective (chartToFuncField 3 i) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  rcases chartToFuncField_clear i p with ⟨d, H, hH, hd⟩
  have hXi : algebraMap (HomogRing 3) (FuncField 3) (X i ^ d) ≠ 0 := by
    rw [map_pow]; exact pow_ne_zero d (T_ne_zero i)
  rw [hH, div_eq_zero_iff] at hp
  rcases hp with hH0 | hbad
  · have h0 : H = 0 :=
      IsFractionRing.injective (HomogRing 3) (FuncField 3) (hH0.trans (map_zero _).symm)
    rw [← hd, h0, map_zero]
  · exact absurd hbad hXi

private lemma chartHom_bijective_one (i : Fin 4) :
    Function.Bijective (chartHom 3 i 1) := by
  constructor
  · intro a b hab
    exact chartToFuncField_injective i (congr_arg Subtype.val hab)
  · rintro ⟨x, hx⟩
    have hsub : chartSubalg 3 i 1 ≤ (chartToFuncField 3 i).range := by
      rw [chartSubalg, Algebra.adjoin_le_iff]
      rintro y (⟨a, rfl⟩ | hy)
      · exact ⟨a, rfl⟩
      · simp only [Set.mem_singleton_iff, map_one, inv_one] at hy
        exact ⟨1, by simp [hy]⟩
    rcases hsub hx with ⟨a, ha⟩
    exact ⟨a, Subtype.ext ha⟩

private def chartEquivOne (i : Fin 4) :
    AffineRing 3 i ≃ₐ[ℂ] chartSubalg 3 i 1 :=
  AlgEquiv.ofBijective (chartHom 3 i 1) (chartHom_bijective_one i)

/-! ### 4. Dehomogenization of `I_tc` on charts `U₀` and `U₃`, and smoothness -/

private def ev0 : AffineRing 3 0 →ₐ[ℂ] Polynomial ℂ :=
  aeval (fun k : AffineCoord 3 0 =>
    if k = uC then Polynomial.X
    else if k = vC then Polynomial.X ^ 2
    else Polynomial.X ^ 3)

private lemma ev0_u : ev0 uP = Polynomial.X := by simp [ev0]
private lemma ev0_v : ev0 vP = Polynomial.X ^ 2 := by simp [ev0, vC_ne_uC]
private lemma ev0_w : ev0 wP = Polynomial.X ^ 3 := by simp [ev0, wC_ne_uC, wC_ne_vC]

private lemma ev0_dehomog (f : HomogRing 3) :
    ev0 (dehomog 3 0 f) = aeval ![1, Polynomial.X] (tcParam f) := by
  let g1 : HomogRing 3 →ₐ[ℂ] Polynomial ℂ :=
    ev0.comp (aeval (fun k : Fin 4 => if h : k = 0 then (1 : AffineRing 3 0) else X ⟨k, h⟩))
  have h1 : ∀ x, ev0 (dehomog 3 0 x) = g1 x := fun _ => rfl
  rw [h1]
  have heq : g1 = (aeval ![1, Polynomial.X]).comp tcParam := by
    apply algHom_ext
    intro i; fin_cases i
    · simp [g1, tcParam]
    · simp [g1, tcParam, ev0, uC]
    · simp [g1, tcParam, ev0, uC, vC]
    · simp [g1, tcParam, ev0, uC, vC]
  exact AlgHom.congr_fun heq f

private def phi0 : AffineRing 3 0 →ₐ[ℂ] AffineRing 3 0 :=
  aeval (fun k : AffineCoord 3 0 =>
    if k = uC then uP
    else if k = vC then uP ^ 2 + vP
    else uP ^ 3 + 2 * uP * vP + wP)

private def psi0 : AffineRing 3 0 →ₐ[ℂ] AffineRing 3 0 :=
  aeval (fun k : AffineCoord 3 0 =>
    if k = uC then uP
    else if k = vC then x0Poly
    else y0Poly)

private lemma psi0_u : psi0 uP = uP := by simp [psi0]
private lemma psi0_v : psi0 vP = x0Poly := by simp [psi0, vC_ne_uC]
private lemma psi0_w : psi0 wP = y0Poly := by simp [psi0, wC_ne_uC, wC_ne_vC]

private lemma psi0_comp_phi0 : psi0.comp phi0 = AlgHom.id ℂ (AffineRing 3 0) := by
  apply algHom_ext
  intro k
  rcases coord0_cases k with rfl | rfl | rfl
  · simp [phi0, psi0_u]
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, phi0, aeval_X, vC_ne_uC, ↓reduceIte,
      map_add, map_pow, psi0_u, psi0_v]
    ring
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, phi0, aeval_X, wC_ne_uC, wC_ne_vC, ↓reduceIte,
      map_add, map_mul, map_pow, map_ofNat, psi0_u, psi0_v, psi0_w]
    ring

private def projU0 : AffineRing 3 0 →ₐ[ℂ] AffineRing 3 0 :=
  aeval (fun k : AffineCoord 3 0 => if k = uC then uP else 0)

private def evalU0 : AffineRing 3 0 →ₐ[ℂ] Polynomial ℂ :=
  aeval (fun k : AffineCoord 3 0 => if k = uC then Polynomial.X else 0)

private lemma sub_projU0_mem (g : AffineRing 3 0) :
    g - projU0 g ∈ Ideal.span ({vP, wP} : Set (AffineRing 3 0)) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [projU0]
  | add p q hp hq =>
    have : p + q - projU0 (p + q) = (p - projU0 p) + (q - projU0 q) := by
      rw [map_add]; ring
    rw [this]; exact Ideal.add_mem _ hp hq
  | mul_X p k hp =>
    rcases coord0_cases k with rfl | rfl | rfl
    · have : p * uP - projU0 (p * uP) = (p - projU0 p) * uP := by
        simp [projU0]; ring
      rw [this]; exact Ideal.mul_mem_right _ _ hp
    · have : p * vP - projU0 (p * vP) = p * vP := by simp [projU0, vC_ne_uC]
      rw [this]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · have : p * wP - projU0 (p * wP) = p * wP := by simp [projU0, wC_ne_uC]
      rw [this]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))

private lemma ker_ev0_eq :
    RingHom.ker ev0.toRingHom = Ideal.span ({x0Poly, y0Poly} : Set (AffineRing 3 0)) := by
  apply le_antisymm
  · intro f hf
    let g := phi0 f
    have hfg : psi0 g = f := AlgHom.congr_fun psi0_comp_phi0 f
    have hev : evalU0 g = 0 := by
      have hcomp : ev0.comp psi0 = evalU0 := by
        apply algHom_ext; intro k
        rcases coord0_cases k with rfl | rfl | rfl
        · simp [psi0_u, ev0_u, evalU0]
        · simp only [AlgHom.comp_apply, psi0_v, map_sub, map_pow, ev0_u, ev0_v,
            evalU0, aeval_X, vC_ne_uC, ↓reduceIte]
          ring
        · simp only [AlgHom.comp_apply, psi0_w, map_add, map_sub, map_mul, map_pow,
            map_ofNat, ev0_u, ev0_v, ev0_w, evalU0, aeval_X, wC_ne_uC, ↓reduceIte]
          ring
      have := AlgHom.congr_fun hcomp g
      rw [AlgHom.comp_apply, hfg] at this
      exact this.symm.trans hf
    have hproj : projU0 g = 0 := by
      have hcomp : (Polynomial.aeval uP).comp evalU0 = projU0 := by
        apply algHom_ext; intro k
        rcases coord0_cases k with rfl | rfl | rfl <;>
          simp [evalU0, projU0, vC_ne_uC, wC_ne_uC]
      rw [← AlgHom.congr_fun hcomp g, AlgHom.comp_apply, hev, map_zero]
    have hg : g ∈ Ideal.span ({vP, wP} : Set (AffineRing 3 0)) := by
      have := sub_projU0_mem g
      rwa [hproj, sub_zero] at this
    have hmap : psi0 g ∈ (Ideal.span ({vP, wP} : Set (AffineRing 3 0))).map psi0.toRingHom :=
      Ideal.mem_map_of_mem psi0.toRingHom hg
    rw [hfg, Ideal.map_span] at hmap
    convert hmap using 1
    congr 1; ext z
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨vP, Or.inl rfl, psi0_v⟩
      · exact ⟨wP, Or.inr rfl, psi0_w⟩
    · rintro ⟨_, rfl | rfl, rfl⟩
      · exact Or.inl psi0_v
      · exact Or.inr psi0_w
  · rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · change ev0 x0Poly = 0
      simp only [map_sub, map_pow, ev0_u, ev0_v]; ring
    · change ev0 y0Poly = 0
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, ev0_u, ev0_v, ev0_w]; ring

private lemma I_tc_dehomog0 :
    I_tc.map (dehomog 3 0) = Ideal.span ({x0Poly, y0Poly} : Set (AffineRing 3 0)) := by
  apply le_antisymm
  · rw [← ker_ev0_eq, Ideal.map_le_iff_le_comap]
    intro f hf
    have hf0 : tcParam f = 0 := hf
    change ev0 (dehomog 3 0 f) = 0
    rw [ev0_dehomog, hf0, map_zero]
  · rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · have h : dehomog 3 0 Q1 = x0Poly := by simp [dehomog, Q1]; rfl
      rw [← h]; exact Ideal.mem_map_of_mem _ Q1_mem_I_tc
    · have hmem : Q2 - T1 * Q1 ∈ I_tc :=
        I_tc.sub_mem Q2_mem_I_tc (I_tc.mul_mem_left T1 Q1_mem_I_tc)
      have h : dehomog 3 0 (Q2 - T1 * Q1) = y0Poly := by
        simp only [dehomog, Q1, Q2, map_sub, map_mul, map_pow, eval₂Hom_X']
        change (1 : AffineRing 3 0) * wP - uP * vP - uP * (1 * vP - uP ^ 2) = y0Poly
        ring
      rw [← h]; exact Ideal.mem_map_of_mem _ hmem

-- Symmetric calculation on chart U₃
private def ev3 : AffineRing 3 3 →ₐ[ℂ] Polynomial ℂ :=
  aeval (fun k : AffineCoord 3 3 =>
    if k = aC then Polynomial.X
    else if k = bC then Polynomial.X ^ 2
    else Polynomial.X ^ 3)

private lemma ev3_a : ev3 aP = Polynomial.X := by simp [ev3]
private lemma ev3_b : ev3 bP = Polynomial.X ^ 2 := by simp [ev3, bC_ne_aC]
private lemma ev3_c : ev3 cP = Polynomial.X ^ 3 := by simp [ev3, cC_ne_aC, cC_ne_bC]

private lemma ev3_dehomog (f : HomogRing 3) :
    ev3 (dehomog 3 3 f) = aeval ![Polynomial.X, 1] (tcParam f) := by
  let g1 : HomogRing 3 →ₐ[ℂ] Polynomial ℂ :=
    ev3.comp (aeval (fun k : Fin 4 => if h : k = 3 then (1 : AffineRing 3 3) else X ⟨k, h⟩))
  have h1 : ∀ x, ev3 (dehomog 3 3 x) = g1 x := fun _ => rfl
  rw [h1]
  have heq : g1 = (aeval ![Polynomial.X, 1]).comp tcParam := by
    apply algHom_ext
    intro i; fin_cases i
    · simp [g1, tcParam, ev3, aC, bC]
    · simp [g1, tcParam, ev3, aC, bC]
    · simp [g1, tcParam, ev3, aC]
    · simp [g1, tcParam]
  exact AlgHom.congr_fun heq f

private def phi3 : AffineRing 3 3 →ₐ[ℂ] AffineRing 3 3 :=
  aeval (fun k : AffineCoord 3 3 =>
    if k = aC then aP
    else if k = bC then aP ^ 2 + bP
    else aP ^ 3 + 2 * aP * bP + cP)

private def psi3 : AffineRing 3 3 →ₐ[ℂ] AffineRing 3 3 :=
  aeval (fun k : AffineCoord 3 3 =>
    if k = aC then aP
    else if k = bC then y1Poly
    else x1Poly)

private lemma psi3_a : psi3 aP = aP := by simp [psi3]
private lemma psi3_b : psi3 bP = y1Poly := by simp [psi3, bC_ne_aC]
private lemma psi3_c : psi3 cP = x1Poly := by simp [psi3, cC_ne_aC, cC_ne_bC]

private lemma psi3_comp_phi3 : psi3.comp phi3 = AlgHom.id ℂ (AffineRing 3 3) := by
  apply algHom_ext
  intro k
  rcases coord3_cases k with rfl | rfl | rfl
  · simp [phi3, psi3_a]
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, phi3, aeval_X, bC_ne_aC, ↓reduceIte,
      map_add, map_pow, psi3_a, psi3_b]
    ring
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, phi3, aeval_X, cC_ne_aC, cC_ne_bC, ↓reduceIte,
      map_add, map_mul, map_pow, map_ofNat, psi3_a, psi3_b, psi3_c]
    ring

private def projA3 : AffineRing 3 3 →ₐ[ℂ] AffineRing 3 3 :=
  aeval (fun k : AffineCoord 3 3 => if k = aC then aP else 0)

private def evalA3 : AffineRing 3 3 →ₐ[ℂ] Polynomial ℂ :=
  aeval (fun k : AffineCoord 3 3 => if k = aC then Polynomial.X else 0)

private lemma sub_projA3_mem (g : AffineRing 3 3) :
    g - projA3 g ∈ Ideal.span ({bP, cP} : Set (AffineRing 3 3)) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [projA3]
  | add p q hp hq =>
    have : p + q - projA3 (p + q) = (p - projA3 p) + (q - projA3 q) := by
      rw [map_add]; ring
    rw [this]; exact Ideal.add_mem _ hp hq
  | mul_X p k hp =>
    rcases coord3_cases k with rfl | rfl | rfl
    · have : p * aP - projA3 (p * aP) = (p - projA3 p) * aP := by
        simp [projA3]; ring
      rw [this]; exact Ideal.mul_mem_right _ _ hp
    · have : p * bP - projA3 (p * bP) = p * bP := by simp [projA3, bC_ne_aC]
      rw [this]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · have : p * cP - projA3 (p * cP) = p * cP := by simp [projA3, cC_ne_aC]
      rw [this]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))

private lemma ker_ev3_eq :
    RingHom.ker ev3.toRingHom = Ideal.span ({x1Poly, y1Poly} : Set (AffineRing 3 3)) := by
  apply le_antisymm
  · intro f hf
    let g := phi3 f
    have hfg : psi3 g = f := AlgHom.congr_fun psi3_comp_phi3 f
    have hev : evalA3 g = 0 := by
      have hcomp : ev3.comp psi3 = evalA3 := by
        apply algHom_ext; intro k
        rcases coord3_cases k with rfl | rfl | rfl
        · simp [psi3_a, ev3_a, evalA3]
        · simp only [AlgHom.comp_apply, psi3_b, map_sub, map_pow, ev3_a, ev3_b,
            evalA3, aeval_X, bC_ne_aC, ↓reduceIte]
          ring
        · simp only [AlgHom.comp_apply, psi3_c, map_add, map_sub, map_mul, map_pow,
            map_ofNat, ev3_a, ev3_b, ev3_c, evalA3, aeval_X, cC_ne_aC, ↓reduceIte]
          ring
      have := AlgHom.congr_fun hcomp g
      rw [AlgHom.comp_apply, hfg] at this
      exact this.symm.trans hf
    have hproj : projA3 g = 0 := by
      have hcomp : (Polynomial.aeval aP).comp evalA3 = projA3 := by
        apply algHom_ext; intro k
        rcases coord3_cases k with rfl | rfl | rfl <;>
          simp [evalA3, projA3, bC_ne_aC, cC_ne_aC]
      rw [← AlgHom.congr_fun hcomp g, AlgHom.comp_apply, hev, map_zero]
    have hg : g ∈ Ideal.span ({bP, cP} : Set (AffineRing 3 3)) := by
      have := sub_projA3_mem g
      rwa [hproj, sub_zero] at this
    have hmap : psi3 g ∈ (Ideal.span ({bP, cP} : Set (AffineRing 3 3))).map psi3.toRingHom :=
      Ideal.mem_map_of_mem psi3.toRingHom hg
    rw [hfg, Ideal.map_span] at hmap
    convert hmap using 1
    congr 1; ext z
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨cP, Or.inr rfl, psi3_c⟩
      · exact ⟨bP, Or.inl rfl, psi3_b⟩
    · rintro ⟨_, rfl | rfl, rfl⟩
      · exact Or.inr psi3_b
      · exact Or.inl psi3_c
  · rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · change ev3 x1Poly = 0
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, ev3_a, ev3_b, ev3_c]; ring
    · change ev3 y1Poly = 0
      simp only [map_sub, map_pow, ev3_a, ev3_b]; ring

private lemma I_tc_dehomog3 :
    I_tc.map (dehomog 3 3) = Ideal.span ({x1Poly, y1Poly} : Set (AffineRing 3 3)) := by
  apply le_antisymm
  · rw [← ker_ev3_eq, Ideal.map_le_iff_le_comap]
    intro f hf
    have hf0 : tcParam f = 0 := hf
    change ev3 (dehomog 3 3 f) = 0
    rw [ev3_dehomog, hf0, map_zero]
  · rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · have hmem : Q2 - T2 * Q3 ∈ I_tc :=
        I_tc.sub_mem Q2_mem_I_tc (I_tc.mul_mem_left T2 Q3_mem_I_tc)
      have h : dehomog 3 3 (Q2 - T2 * Q3) = x1Poly := by
        simp only [dehomog, Q2, Q3, map_sub, map_mul, map_pow, eval₂Hom_X']
        change cP * (1 : AffineRing 3 3) - bP * aP - aP * (bP * 1 - aP ^ 2) = x1Poly
        ring
      rw [← h]; exact Ideal.mem_map_of_mem _ hmem
    · have h : dehomog 3 3 Q3 = y1Poly := by simp [dehomog, Q3]; rfl
      rw [← h]; exact Ideal.mem_map_of_mem _ Q3_mem_I_tc

private lemma smooth_of_ev (i : Fin 4) (ev : AffineRing 3 i →ₐ[ℂ] Polynomial ℂ)
    (gen : AffineRing 3 i) (hgen : ev gen = Polynomial.X)
    (hker_ev : RingHom.ker ev.toRingHom = I_tc.map (dehomog 3 i)) :
    Algebra.Smooth ℂ (chartSubalg 3 i 1 ⧸ chartIdeal 3 i 1 I_tc) := by
  let eC := chartEquivOne i
  let f : chartSubalg 3 i 1 →ₐ[ℂ] Polynomial ℂ := ev.comp eC.symm.toAlgHom
  have hsurj : Function.Surjective f := by
    intro p
    refine ⟨eC (Polynomial.aeval gen p), ?_⟩
    simp only [f, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
    have hcomp : ev.comp (Polynomial.aeval gen) = AlgHom.id ℂ (Polynomial ℂ) := by
      apply Polynomial.algHom_ext; simp [hgen]
    exact AlgHom.congr_fun hcomp p
  have hker : RingHom.ker f.toRingHom = chartIdeal 3 i 1 I_tc := by
    ext x
    change ev (eC.symm x) = 0 ↔ x ∈ (I_tc.map (dehomog 3 i)).map (chartHom 3 i 1).toRingHom
    have hx_eq : chartHom 3 i 1 (eC.symm x) = x := eC.apply_symm_apply x
    constructor
    · intro hx
      have hmem : eC.symm x ∈ I_tc.map (dehomog 3 i) := by
        rw [← hker_ev]; exact hx
      rw [← hx_eq]
      exact Ideal.mem_map_of_mem (chartHom 3 i 1).toRingHom hmem
    · intro hx
      have hmap : (eC.symm : chartSubalg 3 i 1 →+* AffineRing 3 i) x ∈
          ((I_tc.map (dehomog 3 i)).map (chartHom 3 i 1).toRingHom).map
            (eC.symm : chartSubalg 3 i 1 →+* AffineRing 3 i) :=
        Ideal.mem_map_of_mem _ hx
      rw [Ideal.map_map] at hmap
      have hcomp : (eC.symm : chartSubalg 3 i 1 →+* AffineRing 3 i).comp
          (chartHom 3 i 1).toRingHom = RingHom.id _ :=
        RingHom.ext fun a => eC.symm_apply_apply a
      rw [hcomp, Ideal.map_id, ← hker_ev] at hmap
      exact hmap
  let e : (chartSubalg 3 i 1 ⧸ chartIdeal 3 i 1 I_tc) ≃ₐ[ℂ] Polynomial ℂ :=
    (Ideal.quotientEquivAlgOfEq ℂ hker.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hsurj)
  have : Algebra.Smooth ℂ (Polynomial ℂ) := ⟨inferInstance, inferInstance⟩
  exact Algebra.Smooth.of_equiv e.symm

/-! ### 5. Blowup coordinate embedding `phiField` and Jacobian rank -/

private lemma pderiv_two {σ : Type*} (k : σ) :
    pderiv k (2 : MvPolynomial σ ℂ) = 0 := by
  rw [← map_ofNat C 2, pderiv_C]

private lemma jacobian0_full_rank (pt : AffineCoord 3 0 → ℂ) :
    LinearIndependent ℂ
      (fun idx : Fin 1 ⊕ Fin 1 => fun k : AffineCoord 3 0 =>
        eval pt (pderiv k (Sum.elim (fun _ => x0Poly) (fun _ => y0Poly) idx))) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hw := congr_fun hg wC
  have hv := congr_fun hg vC
  have hxw : pderiv wC x0Poly = 0 := by simp [wC_ne_vC.symm, wC_ne_uC.symm]
  have hyw : pderiv wC y0Poly = 1 := by simp [pderiv_two, wC_ne_vC.symm, wC_ne_uC.symm]
  have hxv : pderiv vC x0Poly = 1 := by simp [vC_ne_uC.symm]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Sum.elim_inl, Sum.elim_inr,
    Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hxw, hyw, hxv, map_zero, map_one,
    mul_zero, zero_add, mul_one] at hw hv
  intro idx
  rcases idx with i | j
  · fin_cases i; rw [hw, zero_mul, add_zero] at hv; exact hv
  · fin_cases j; exact hw

private lemma jacobian3_full_rank (pt : AffineCoord 3 3 → ℂ) :
    LinearIndependent ℂ
      (fun idx : Fin 1 ⊕ Fin 1 => fun k : AffineCoord 3 3 =>
        eval pt (pderiv k (Sum.elim (fun _ => x1Poly) (fun _ => y1Poly) idx))) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hc := congr_fun hg cC
  have hb := congr_fun hg bC
  have hxc : pderiv cC x1Poly = 1 := by simp [pderiv_two, cC_ne_bC.symm, cC_ne_aC.symm]
  have hyc : pderiv cC y1Poly = 0 := by simp [cC_ne_bC.symm, cC_ne_aC.symm]
  have hyb : pderiv bC y1Poly = 1 := by simp [bC_ne_aC.symm]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Sum.elim_inl, Sum.elim_inr,
    Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hxc, hyc, hyb, map_zero, map_one,
    mul_zero, add_zero, mul_one] at hc hb
  intro idx
  rcases idx with i | j
  · fin_cases i; exact hc
  · fin_cases j; rw [hc, zero_mul, zero_add] at hb; exact hb

private lemma x0Poly_ne : x0Poly ≠ 0 := by
  intro h
  have := congr_arg (eval (fun k => if k = vC then (1 : ℂ) else 0)) h
  simp [vC_ne_uC.symm] at this

private lemma x1Poly_ne : x1Poly ≠ 0 := by
  intro h
  have := congr_arg (eval (fun k => if k = cC then (1 : ℂ) else 0)) h
  simp [cC_ne_bC.symm, cC_ne_aC.symm] at this

private lemma x0_func_ne : chartToFuncField 3 0 x0Poly ≠ 0 := by
  intro h
  exact x0Poly_ne (chartToFuncField_injective 0 (h.trans (map_zero _).symm))

private lemma x1_func_ne : chartToFuncField 3 3 x1Poly ≠ 0 := by
  intro h
  exact x1Poly_ne (chartToFuncField_injective 3 (h.trans (map_zero _).symm))

private abbrev Poly4 := MvPolynomial (Fin 4) ℂ
private abbrev Frac4 := FractionRing Poly4

private abbrev U4 : Poly4 := X 0
private abbrev X4 : Poly4 := X 1
private abbrev Z4 : Poly4 := X 2
private abbrev S4 : Poly4 := X 3

private def W4 : Poly4 := U4 ^ 3 + 2 * U4 * X4 + X4 * Z4
private def D4 : Poly4 := X4 * (U4 + Z4) ^ 2 + (U4 ^ 2 + X4) ^ 2

private def phiHom : HomogRing 3 →ₐ[ℂ] Poly4 :=
  aeval ![S4, S4 * U4, S4 * (U4 ^ 2 + X4), S4 * W4]

private lemma phiHom_injective : Function.Injective phiHom.toRingHom := by
  let inv : Poly4 →ₐ[ℂ] FuncField 3 :=
    aeval ![
      chartToFuncField 3 0 uP,
      chartToFuncField 3 0 x0Poly,
      chartToFuncField 3 0 y0Poly / chartToFuncField 3 0 x0Poly,
      algebraMap (HomogRing 3) (FuncField 3) (X 0)]
  have hU : inv U4 = chartToFuncField 3 0 uP := by simp [inv, U4]
  have hX : inv X4 = chartToFuncField 3 0 x0Poly := by simp [inv, X4]
  have hZ : inv Z4 = chartToFuncField 3 0 y0Poly / chartToFuncField 3 0 x0Poly := by
    simp [inv, Z4]
  have hS : inv S4 = algebraMap (HomogRing 3) (FuncField 3) (X 0) := by simp [inv, S4]
  have hphi0 : phiHom (X 0) = S4 := by simp [phiHom]
  have hphi1 : phiHom (X 1) = S4 * U4 := by simp [phiHom]
  have hphi2 : phiHom (X 2) = S4 * (U4 ^ 2 + X4) := by simp [phiHom]
  have hphi3 : phiHom (X 3) = S4 * W4 := by simp [phiHom]
  have heq : inv.comp phiHom = IsScalarTower.toAlgHom ℂ (HomogRing 3) (FuncField 3) := by
    have h0 := T_ne_zero 0
    have hx0 := x0_func_ne
    apply algHom_ext
    intro i
    simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
    fin_cases i
    · change inv (phiHom (X 0)) = algebraMap (HomogRing 3) (FuncField 3) (X 0)
      rw [hphi0, hS]
    · change inv (phiHom (X 1)) = algebraMap (HomogRing 3) (FuncField 3) (X 1)
      rw [hphi1, map_mul, hS, hU]
      simp only [chartToFuncField, aeval_X, uC]
      exact mul_div_cancel₀ _ h0
    · change inv (phiHom (X 2)) = algebraMap (HomogRing 3) (FuncField 3) (X 2)
      rw [hphi2, map_mul, map_add, map_pow, hS, hU, hX]
      have hv : chartToFuncField 3 0 uP ^ 2 + chartToFuncField 3 0 x0Poly =
          chartToFuncField 3 0 vP := by
        simp only [map_sub, map_pow]; ring
      rw [hv]
      simp only [chartToFuncField, aeval_X, vC]
      exact mul_div_cancel₀ _ h0
    · change inv (phiHom (X 3)) = algebraMap (HomogRing 3) (FuncField 3) (X 3)
      rw [hphi3, map_mul, W4, map_add, map_add, map_mul, map_mul, map_mul, map_pow, map_ofNat,
        hS, hU, hX, hZ]
      have hw : chartToFuncField 3 0 uP ^ 3 +
          2 * chartToFuncField 3 0 uP * chartToFuncField 3 0 x0Poly +
          chartToFuncField 3 0 x0Poly *
            (chartToFuncField 3 0 y0Poly / chartToFuncField 3 0 x0Poly) =
          chartToFuncField 3 0 wP := by
        rw [mul_div_cancel₀ _ hx0]
        simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
        ring
      rw [hw]
      simp only [chartToFuncField, aeval_X, wC]
      exact mul_div_cancel₀ _ h0
  intro f g hfg
  have h1 : algebraMap (HomogRing 3) (FuncField 3) f =
      algebraMap (HomogRing 3) (FuncField 3) g := by
    have hf := AlgHom.congr_fun heq f
    have hg := AlgHom.congr_fun heq g
    simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom'] at hf hg
    rw [← hf, ← hg]
    exact congr_arg inv hfg
  exact IsFractionRing.injective (HomogRing 3) (FuncField 3) h1

private def phiField : FuncField 3 →+* Frac4 :=
  IsFractionRing.lift (g := (algebraMap Poly4 Frac4).comp phiHom.toRingHom)
    ((IsFractionRing.injective Poly4 Frac4).comp phiHom_injective)

private lemma phiField_alg (f : HomogRing 3) :
    phiField (algebraMap (HomogRing 3) (FuncField 3) f) =
      algebraMap Poly4 Frac4 (phiHom f) :=
  IsFractionRing.lift_algebraMap _ f

private lemma phiField_commutes (c : ℂ) :
    phiField (algebraMap ℂ (FuncField 3) c) = algebraMap ℂ Frac4 c := by
  change phiField (algebraMap (HomogRing 3) (FuncField 3) (C c)) =
    algebraMap Poly4 Frac4 (C c)
  rw [phiField_alg]
  simp [phiHom]

private def phiFieldAlg : FuncField 3 →ₐ[ℂ] Frac4 where
  toRingHom := phiField
  commutes' := phiField_commutes

private lemma S4_ne : algebraMap Poly4 Frac4 S4 ≠ 0 := by
  intro h
  exact X_ne_zero 3 (IsFractionRing.injective Poly4 Frac4 (h.trans (map_zero _).symm))

private lemma X4_ne : algebraMap Poly4 Frac4 X4 ≠ 0 := by
  intro h
  exact X_ne_zero 1 (IsFractionRing.injective Poly4 Frac4 (h.trans (map_zero _).symm))

private lemma W4_ne : algebraMap Poly4 Frac4 W4 ≠ 0 := by
  intro h
  have hw : W4 = 0 := IsFractionRing.injective Poly4 Frac4 (h.trans (map_zero _).symm)
  have := congr_arg (eval ![1, 0, 0, 0]) hw
  simp [W4, U4, X4, Z4] at this

private lemma D4_ne : algebraMap Poly4 Frac4 D4 ≠ 0 := by
  intro h
  have hd : D4 = 0 := IsFractionRing.injective Poly4 Frac4 (h.trans (map_zero _).symm)
  have := congr_arg (eval ![1, 0, 0, 0]) hd
  simp [D4, U4, X4, Z4] at this

private lemma phiField_u : phiField (chartToFuncField 3 0 uP) = algebraMap Poly4 Frac4 U4 := by
  simp only [chartToFuncField, aeval_X, map_div₀, phiField_alg, phiHom, uC,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_mul]
  exact mul_div_cancel_left₀ _ S4_ne

private lemma phiField_v :
    phiField (chartToFuncField 3 0 vP) = algebraMap Poly4 Frac4 (U4 ^ 2 + X4) := by
  simp only [chartToFuncField, aeval_X, map_div₀, phiField_alg, phiHom, vC]
  change (algebraMap Poly4 Frac4 (S4 * (U4 ^ 2 + X4))) / algebraMap Poly4 Frac4 S4 = _
  rw [map_mul]
  exact mul_div_cancel_left₀ _ S4_ne

private lemma phiField_w :
    phiField (chartToFuncField 3 0 wP) = algebraMap Poly4 Frac4 W4 := by
  simp only [chartToFuncField, aeval_X, map_div₀, phiField_alg, phiHom, wC]
  change (algebraMap Poly4 Frac4 (S4 * W4)) / algebraMap Poly4 Frac4 S4 = _
  rw [map_mul]
  exact mul_div_cancel_left₀ _ S4_ne

private lemma phiField_x0 :
    phiField (chartToFuncField 3 0 x0Poly) = algebraMap Poly4 Frac4 X4 := by
  simp only [map_sub, map_pow, phiField_v, phiField_u, map_add]
  ring

private lemma phiField_y0 :
    phiField (chartToFuncField 3 0 y0Poly) = algebraMap Poly4 Frac4 (X4 * Z4) := by
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat,
    phiField_w, phiField_u, phiField_v]
  rw [W4]
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

private lemma phiField_u0 :
    phiField (chartToFuncField 3 0 y0Poly / chartToFuncField 3 0 x0Poly) =
      algebraMap Poly4 Frac4 Z4 := by
  rw [map_div₀, phiField_y0, phiField_x0, map_mul]
  exact mul_div_cancel_left₀ _ X4_ne

private lemma phiField_a :
    phiField (chartToFuncField 3 3 aP) =
      algebraMap Poly4 Frac4 (U4 ^ 2 + X4) / algebraMap Poly4 Frac4 W4 := by
  simp only [chartToFuncField, aeval_X, map_div₀, phiField_alg, phiHom, aC]
  change (algebraMap Poly4 Frac4 (S4 * (U4 ^ 2 + X4))) / algebraMap Poly4 Frac4 (S4 * W4) = _
  rw [map_mul, map_mul]
  exact mul_div_mul_left _ _ S4_ne

private lemma phiField_b :
    phiField (chartToFuncField 3 3 bP) =
      algebraMap Poly4 Frac4 U4 / algebraMap Poly4 Frac4 W4 := by
  simp only [chartToFuncField, aeval_X, map_div₀, phiField_alg, phiHom, bC]
  change (algebraMap Poly4 Frac4 (S4 * U4)) / algebraMap Poly4 Frac4 (S4 * W4) = _
  rw [map_mul, map_mul]
  exact mul_div_mul_left _ _ S4_ne

private lemma phiField_c :
    phiField (chartToFuncField 3 3 cP) =
      1 / algebraMap Poly4 Frac4 W4 := by
  simp only [chartToFuncField, aeval_X, map_div₀, phiField_alg, phiHom, cC]
  change (algebraMap Poly4 Frac4 S4) / algebraMap Poly4 Frac4 (S4 * W4) = _
  rw [map_mul, div_eq_div_iff (mul_ne_zero S4_ne W4_ne) W4_ne]
  ring

private lemma frac_clear_cube {K : Type*} [Field K] (u v w : K) (hw : w ≠ 0) :
    (1 / w - 2 * (v / w) * (u / w) + (v / w) ^ 3) * w ^ 3 =
      w ^ 2 - 2 * v * u * w + v ^ 3 := by
  have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw
  have hw3 : w ^ 3 ≠ 0 := pow_ne_zero 3 hw
  rw [add_mul, sub_mul, div_pow, div_mul_cancel₀ _ hw3, one_div,
    show w ^ 3 = w * w ^ 2 by ring, ← mul_assoc, inv_mul_cancel₀ hw, one_mul,
    show 2 * (v / w) * (u / w) * (w * w ^ 2) = 2 * v * u * (w ^ 2 / w ^ 2) * w by ring,
    div_self hw2, mul_one]

private lemma frac_clear_sq {K : Type*} [Field K] (u v w : K) (hw : w ≠ 0) :
    (u / w - (v / w) ^ 2) * w ^ 2 = u * w - v ^ 2 := by
  have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw
  rw [sub_mul, div_pow, div_mul_cancel₀ _ hw2,
    show u / w * w ^ 2 = u * (w / w) * w by ring, div_self hw, mul_one]

private lemma phiField_x1 :
    phiField (chartToFuncField 3 3 x1Poly) =
      algebraMap Poly4 Frac4 (X4 * D4) / algebraMap Poly4 Frac4 (W4 ^ 3) := by
  rw [map_add, map_sub, map_mul, map_mul, map_ofNat, map_pow,
    map_add, map_sub, map_mul, map_mul, map_ofNat, map_pow,
    phiField_a, phiField_b, phiField_c, map_pow, eq_div_iff (pow_ne_zero 3 W4_ne),
    frac_clear_cube _ _ _ W4_ne]
  have hpoly : W4 ^ 2 - 2 * (U4 ^ 2 + X4) * U4 * W4 + (U4 ^ 2 + X4) ^ 3 = X4 * D4 := by
    rw [W4, D4]; ring
  have hpoly' := congr_arg (algebraMap Poly4 Frac4) hpoly
  simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat] using hpoly'

private lemma phiField_y1 :
    phiField (chartToFuncField 3 3 y1Poly) =
      algebraMap Poly4 Frac4 (X4 * (U4 * Z4 - X4)) / algebraMap Poly4 Frac4 (W4 ^ 2) := by
  rw [map_sub, map_pow, map_sub, map_pow,
    phiField_a, phiField_b, map_pow, eq_div_iff (pow_ne_zero 2 W4_ne),
    frac_clear_sq _ _ _ W4_ne]
  have hpoly : U4 * W4 - (U4 ^ 2 + X4) ^ 2 = X4 * (U4 * Z4 - X4) := by
    rw [W4]; ring
  have hpoly' := congr_arg (algebraMap Poly4 Frac4) hpoly
  simpa only [map_sub, map_mul, map_pow] using hpoly'

private lemma phiField_u1 :
    phiField (chartToFuncField 3 3 y1Poly / chartToFuncField 3 3 x1Poly) =
      algebraMap Poly4 Frac4 (W4 * (U4 * Z4 - X4)) / algebraMap Poly4 Frac4 D4 := by
  rw [map_div₀, phiField_y1, phiField_x1]
  simp only [map_mul, map_pow]
  rw [div_div_div_eq,
    div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 W4_ne) (mul_ne_zero X4_ne D4_ne)) D4_ne]
  ring

/-! ### 6. Subbundle gluing and assembly of `twistedCubic : SmoothSubvarietySubbundle 3 1 1` -/

private def tcChart (α : Bool) : Fin 4 := if α then 3 else 0

private def tcXGen (α : Bool) : Fin 1 → AffineRing 3 (tcChart α) :=
  Bool.rec (motive := fun b => Fin 1 → AffineRing 3 (tcChart b))
    (fun _ => x0Poly) (fun _ => x1Poly) α

private def tcYGen (α : Bool) : Fin 1 → AffineRing 3 (tcChart α) :=
  Bool.rec (motive := fun b => Fin 1 → AffineRing 3 (tcChart b))
    (fun _ => y0Poly) (fun _ => y1Poly) α

private lemma tc_subbundle_glue_03 :
    let I03 :=
      (chartIdeal 3 0 1 I_tc).map (Subalgebra.inclusion le_sup_left).toRingHom ⊔
      (chartIdeal 3 3 1 I_tc).map (Subalgebra.inclusion le_sup_right).toRingHom
    Subalgebra.inclusion le_sup_right (chartHom 3 3 1 y1Poly) ∈
      Ideal.span (Set.range fun _ : Fin 1 =>
        Subalgebra.inclusion le_sup_left (chartHom 3 0 1 y0Poly)) ⊔ I03 ^ 2 := by
  intro I03
  set uR := Subalgebra.inclusion
    (le_sup_left : chartSubalg 3 0 1 ≤ chartSubalg 3 0 1 ⊔ chartSubalg 3 3 1)
    (chartHom 3 0 1 uP)
  set cR := Subalgebra.inclusion
    (le_sup_right : chartSubalg 3 3 1 ≤ chartSubalg 3 0 1 ⊔ chartSubalg 3 3 1)
    (chartHom 3 3 1 cP)
  set x0R := Subalgebra.inclusion
    (le_sup_left : chartSubalg 3 0 1 ≤ chartSubalg 3 0 1 ⊔ chartSubalg 3 3 1)
    (chartHom 3 0 1 x0Poly)
  set y0R := Subalgebra.inclusion
    (le_sup_left : chartSubalg 3 0 1 ≤ chartSubalg 3 0 1 ⊔ chartSubalg 3 3 1)
    (chartHom 3 0 1 y0Poly)
  set y1R := Subalgebra.inclusion
    (le_sup_right : chartSubalg 3 3 1 ≤ chartSubalg 3 0 1 ⊔ chartSubalg 3 3 1)
    (chartHom 3 3 1 y1Poly)
  have hid : y1R = (uR * cR ^ 2) * y0R + (-(cR ^ 2)) * (x0R * x0R) := by
    apply Subtype.ext
    apply phiField.injective
    change phiField (chartToFuncField 3 3 y1Poly) =
      phiField ((chartToFuncField 3 0 uP * chartToFuncField 3 3 cP ^ 2) *
        chartToFuncField 3 0 y0Poly +
        (-(chartToFuncField 3 3 cP ^ 2)) *
        (chartToFuncField 3 0 x0Poly * chartToFuncField 3 0 x0Poly))
    have hmap : ∀ u c y0 x0 : FuncField 3,
        phiField ((u * c ^ 2) * y0 + (-(c ^ 2)) * (x0 * x0)) =
          (phiField u * phiField c ^ 2) * phiField y0 +
            (-(phiField c ^ 2)) * (phiField x0 * phiField x0) := by
      intros; simp only [map_add, map_mul, map_pow, map_neg]
    rw [phiField_y1, hmap, phiField_u, phiField_c, phiField_y0, phiField_x0]
    simp only [map_mul, map_sub, map_pow, div_eq_mul_inv]
    ring
  rw [hid]
  refine Ideal.add_mem _ ?_ ?_
  · exact Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
  · refine Ideal.mem_sup_right (Ideal.mul_mem_left _ _ ?_)
    rw [sq]
    have hx0 : x0R ∈ I03 := by
      refine Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ?_)
      rw [chartIdeal, I_tc_dehomog0]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp))
    exact Ideal.mul_mem_mul hx0 hx0

private lemma tc_subbundle_glue_30 :
    let I30 :=
      (chartIdeal 3 3 1 I_tc).map (Subalgebra.inclusion le_sup_left).toRingHom ⊔
      (chartIdeal 3 0 1 I_tc).map (Subalgebra.inclusion le_sup_right).toRingHom
    Subalgebra.inclusion le_sup_right (chartHom 3 0 1 y0Poly) ∈
      Ideal.span (Set.range fun _ : Fin 1 =>
        Subalgebra.inclusion le_sup_left (chartHom 3 3 1 y1Poly)) ⊔ I30 ^ 2 := by
  intro I30
  set aR := Subalgebra.inclusion
    (le_sup_left : chartSubalg 3 3 1 ≤ chartSubalg 3 3 1 ⊔ chartSubalg 3 0 1)
    (chartHom 3 3 1 aP)
  set wR := Subalgebra.inclusion
    (le_sup_right : chartSubalg 3 0 1 ≤ chartSubalg 3 3 1 ⊔ chartSubalg 3 0 1)
    (chartHom 3 0 1 wP)
  set x1R := Subalgebra.inclusion
    (le_sup_left : chartSubalg 3 3 1 ≤ chartSubalg 3 3 1 ⊔ chartSubalg 3 0 1)
    (chartHom 3 3 1 x1Poly)
  set y1R := Subalgebra.inclusion
    (le_sup_left : chartSubalg 3 3 1 ≤ chartSubalg 3 3 1 ⊔ chartSubalg 3 0 1)
    (chartHom 3 3 1 y1Poly)
  set y0R := Subalgebra.inclusion
    (le_sup_right : chartSubalg 3 0 1 ≤ chartSubalg 3 3 1 ⊔ chartSubalg 3 0 1)
    (chartHom 3 0 1 y0Poly)
  set bR := Subalgebra.inclusion
    (le_sup_left : chartSubalg 3 3 1 ≤ chartSubalg 3 3 1 ⊔ chartSubalg 3 0 1)
    (chartHom 3 3 1 bP)
  set cR := Subalgebra.inclusion
    (le_sup_left : chartSubalg 3 3 1 ≤ chartSubalg 3 3 1 ⊔ chartSubalg 3 0 1)
    (chartHom 3 3 1 cP)
  have hb_eq : bR = aR ^ 2 + y1R := by
    have h : bP = aP ^ 2 + y1Poly := by ring
    change Subalgebra.inclusion _ (chartHom 3 3 1 bP) = _
    rw [h, map_add, map_pow, map_add, map_pow]
  have hc_eq : cR = x1R + aR ^ 3 + (1 + 1) * aR * y1R := by
    have h : cP = x1Poly + aP ^ 3 + (1 + 1) * aP * y1Poly := by ring
    have hmap : ∀ f : AffineRing 3 3 →ₐ[ℂ] ↥(chartSubalg 3 3 1 ⊔ chartSubalg 3 0 1),
        ∀ x a y : AffineRing 3 3,
          f (x + a ^ 3 + (1 + 1) * a * y) = f x + f a ^ 3 + (1 + 1) * f a * f y := by
      intros; simp only [map_add, map_mul, map_pow, map_one]
    change ((Subalgebra.inclusion le_sup_left).comp (chartHom 3 3 1)) cP = _
    rw [h, hmap]
    rfl
  have hy0_eq : y0R = wR ^ 3 * (cR ^ 2 - (1 + 1) * aR * bR * cR + bR ^ 3) := by
    apply Subtype.ext
    apply phiField.injective
    change phiField (chartToFuncField 3 0 y0Poly) =
      phiField (chartToFuncField 3 0 wP ^ 3 *
        (chartToFuncField 3 3 cP ^ 2 -
          (1 + 1) * chartToFuncField 3 3 aP * chartToFuncField 3 3 bP *
            chartToFuncField 3 3 cP +
          chartToFuncField 3 3 bP ^ 3))
    have hmap : ∀ w a b c : FuncField 3,
        phiField (w ^ 3 * (c ^ 2 - (1 + 1) * a * b * c + b ^ 3)) =
          phiField w ^ 3 * (phiField c ^ 2 -
            (1 + 1) * phiField a * phiField b * phiField c + phiField b ^ 3) := by
      intros; simp only [map_add, map_sub, map_mul, map_pow, map_one]
    rw [phiField_y0, hmap, phiField_w, phiField_c, phiField_a, phiField_b]
    have hcl : ∀ u v w : Frac4, w ≠ 0 →
        w ^ 3 * ((1 / w) ^ 2 - (1 + 1) * (v / w) * (u / w) * (1 / w) + (u / w) ^ 3) =
          w - 2 * v * u + u ^ 3 := by
      intro u v w hw
      have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw
      have hw3 : w ^ 3 ≠ 0 := pow_ne_zero 3 hw
      rw [mul_add, mul_sub, div_pow, div_pow, one_pow,
        show w ^ 3 * (1 / w ^ 2) = w * (w ^ 2 / w ^ 2) by ring, div_self hw2, mul_one,
        show w ^ 3 * ((1 + 1) * (v / w) * (u / w) * (1 / w)) = 2 * v * u * (w ^ 3 / w ^ 3) by ring,
        div_self hw3, mul_one,
        show w ^ 3 * (u ^ 3 / w ^ 3) = u ^ 3 * (w ^ 3 / w ^ 3) by ring, div_self hw3, mul_one]
    rw [hcl _ _ _ W4_ne]
    have hpoly : X4 * Z4 = W4 - 2 * (U4 ^ 2 + X4) * U4 + U4 ^ 3 := by rw [W4]; ring
    have hpoly' := congr_arg (algebraMap Poly4 Frac4) hpoly
    simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat] using hpoly'
  have hid : y0R = (aR ^ 4 * wR ^ 3) * y1R +
      wR ^ 3 * (x1R * x1R + ((1 + 1) * aR) * (x1R * y1R) +
        ((1 + 1 + 1) * aR ^ 2 + y1R) * (y1R * y1R)) := by
    rw [hy0_eq, hc_eq, hb_eq]
    ring
  rw [hid]
  refine Ideal.add_mem _ ?_ ?_
  · exact Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
  · refine Ideal.mem_sup_right (Ideal.mul_mem_left _ _ ?_)
    have hx1 : x1R ∈ I30 := by
      refine Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ?_)
      rw [chartIdeal, I_tc_dehomog3]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp))
    have hy1 : y1R ∈ I30 := by
      refine Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ?_)
      rw [chartIdeal, I_tc_dehomog3]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp))
    rw [sq]
    exact Ideal.add_mem _
      (Ideal.add_mem _ (Ideal.mul_mem_mul hx1 hx1)
        (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hx1 hy1)))
      (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hy1 hy1))

private lemma tc_openDenom_homog (_ : Bool) : ∃ d : ℕ, (1 : HomogRing 3).IsHomogeneous d :=
  ⟨0, by simpa using isHomogeneous_C (Fin 4) (1 : ℂ)⟩

private lemma tc_openDenom_ne (α : Bool) :
    dehomog 3 (tcChart α) (1 : HomogRing 3) ≠ 0 := by
  cases α <;> (rw [map_one]; exact one_ne_zero)

private lemma tc_cover_scheme (k : Fin 4) :
    ∃ N : ℕ, (X k : HomogRing 3) ^ N ∈
      I_tc ⊔ Ideal.span (Set.range fun α : Bool =>
        X (tcChart α) * (1 : HomogRing 3)) := by
  have hT0 : T0 ∈ I_tc ⊔ Ideal.span (Set.range fun α : Bool =>
      X (tcChart α) * (1 : HomogRing 3)) :=
    Ideal.mem_sup_right (Ideal.subset_span ⟨false, by simp [tcChart]⟩)
  have hT3 : T3 ∈ I_tc ⊔ Ideal.span (Set.range fun α : Bool =>
      X (tcChart α) * (1 : HomogRing 3)) :=
    Ideal.mem_sup_right (Ideal.subset_span ⟨true, by simp [tcChart]⟩)
  fin_cases k
  · exact ⟨1, by simpa using hT0⟩
  · refine ⟨2, ?_⟩
    change T1 ^ 2 ∈ _
    have h1 : T1 ^ 2 = T0 * T2 - Q1 := by ring
    rw [h1]
    exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ hT0) (Ideal.mem_sup_left Q1_mem_I_tc)
  · refine ⟨2, ?_⟩
    change T2 ^ 2 ∈ _
    have h2 : T2 ^ 2 = T1 * T3 - Q3 := by ring
    rw [h2]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hT3) (Ideal.mem_sup_left Q3_mem_I_tc)
  · exact ⟨1, by simpa using hT3⟩

private lemma tc_cover_points (pt : Fin 4 → ℂ) (hne : pt ≠ 0)
    (hI : ∀ f ∈ I_tc, eval pt f = 0) :
    ∃ α : Bool, pt (tcChart α) ≠ 0 ∧
      eval (fun k : AffineCoord 3 (tcChart α) => pt k.1 / pt (tcChart α))
        (dehomog 3 (tcChart α) (1 : HomogRing 3)) ≠ 0 := by
  by_cases h0 : pt 0 ≠ 0
  · refine ⟨false, h0, ?_⟩; rw [map_one, map_one]; exact one_ne_zero
  · by_cases h3 : pt 3 ≠ 0
    · refine ⟨true, h3, ?_⟩; rw [map_one, map_one]; exact one_ne_zero
    · push Not at h0 h3
      have hq1 := hI Q1 Q1_mem_I_tc
      have hq3 := hI Q3 Q3_mem_I_tc
      simp [Q1, Q3, h0, h3] at hq1 hq3
      exfalso; apply hne; ext i; fin_cases i <;> assumption

private lemma tc_xGen_ne (α : Bool) (m : Fin 1) : tcXGen α m ≠ 0 := by
  cases α
  · exact x0Poly_ne
  · exact x1Poly_ne

private lemma tc_ideal_eq_false :
    chartIdeal 3 0 (dehomog 3 0 1) I_tc =
      Ideal.span
        (Set.range (fun _ : Fin 1 => chartHom 3 0 (dehomog 3 0 1) x0Poly) ∪
         Set.range (fun _ : Fin 1 => chartHom 3 0 (dehomog 3 0 1) y0Poly)) := by
  generalize hg : dehomog 3 0 (1 : HomogRing 3) = g
  rw [map_one] at hg; subst hg
  rw [chartIdeal, I_tc_dehomog0, Ideal.map_span]
  congr 1; ext z; simp [Set.range_const]; tauto

private lemma tc_ideal_eq_true :
    chartIdeal 3 3 (dehomog 3 3 1) I_tc =
      Ideal.span
        (Set.range (fun _ : Fin 1 => chartHom 3 3 (dehomog 3 3 1) x1Poly) ∪
         Set.range (fun _ : Fin 1 => chartHom 3 3 (dehomog 3 3 1) y1Poly)) := by
  generalize hg : dehomog 3 3 (1 : HomogRing 3) = g
  rw [map_one] at hg; subst hg
  rw [chartIdeal, I_tc_dehomog3, Ideal.map_span]
  congr 1; ext z; simp [Set.range_const]; tauto

private lemma tc_ideal_eq (α : Bool) :
    chartIdeal 3 (tcChart α) (dehomog 3 (tcChart α) 1) I_tc =
      Ideal.span
        (Set.range (fun k : Fin 1 =>
          chartHom 3 (tcChart α) (dehomog 3 (tcChart α) 1) (tcXGen α k)) ∪
         Set.range (fun l : Fin 1 =>
          chartHom 3 (tcChart α) (dehomog 3 (tcChart α) 1) (tcYGen α l))) := by
  cases α
  · exact tc_ideal_eq_false
  · exact tc_ideal_eq_true

private lemma tc_smooth_chart (α : Bool) :
    Algebra.Smooth ℂ
      (chartSubalg 3 (tcChart α) (dehomog 3 (tcChart α) 1) ⧸
        chartIdeal 3 (tcChart α) (dehomog 3 (tcChart α) 1) I_tc) := by
  cases α
  · change Algebra.Smooth ℂ (chartSubalg 3 0 (dehomog 3 0 1) ⧸ chartIdeal 3 0 (dehomog 3 0 1) I_tc)
    generalize hg : dehomog 3 0 (1 : HomogRing 3) = g
    rw [map_one] at hg; subst hg
    exact smooth_of_ev 0 ev0 uP ev0_u (ker_ev0_eq.trans I_tc_dehomog0.symm)
  · change Algebra.Smooth ℂ (chartSubalg 3 3 (dehomog 3 3 1) ⧸ chartIdeal 3 3 (dehomog 3 3 1) I_tc)
    generalize hg : dehomog 3 3 (1 : HomogRing 3) = g
    rw [map_one] at hg; subst hg
    exact smooth_of_ev 3 ev3 aP ev3_a (ker_ev3_eq.trans I_tc_dehomog3.symm)

private lemma tc_jacobian (α : Bool) (pt : AffineCoord 3 (tcChart α) → ℂ) :
    LinearIndependent ℂ
      (fun idx : Fin 1 ⊕ Fin 1 => fun k : AffineCoord 3 (tcChart α) =>
        eval pt (pderiv k (Sum.elim (tcXGen α) (tcYGen α) idx))) := by
  cases α
  · exact jacobian0_full_rank pt
  · exact jacobian3_full_rank pt

private lemma tc_subbundle_glue_ff :
    let g0 := dehomog 3 0 (1 : HomogRing 3)
    let I00 :=
      (chartIdeal 3 0 g0 I_tc).map (Subalgebra.inclusion le_sup_left).toRingHom ⊔
      (chartIdeal 3 0 g0 I_tc).map (Subalgebra.inclusion le_sup_right).toRingHom
    Ideal.span (Set.range fun _ : Fin 1 =>
      Subalgebra.inclusion le_sup_right (chartHom 3 0 g0 y0Poly)) ≤
    Ideal.span (Set.range fun _ : Fin 1 =>
      Subalgebra.inclusion le_sup_left (chartHom 3 0 g0 y0Poly)) ⊔ I00 ^ 2 := by
  dsimp only
  rw [Ideal.span_le]
  rintro z ⟨l, rfl⟩
  exact Ideal.mem_sup_left (Ideal.subset_span ⟨l, rfl⟩)

private lemma tc_subbundle_glue_ft :
    let g0 := dehomog 3 0 (1 : HomogRing 3)
    let g3 := dehomog 3 3 (1 : HomogRing 3)
    let I03 :=
      (chartIdeal 3 0 g0 I_tc).map (Subalgebra.inclusion le_sup_left).toRingHom ⊔
      (chartIdeal 3 3 g3 I_tc).map (Subalgebra.inclusion le_sup_right).toRingHom
    Ideal.span (Set.range fun _ : Fin 1 =>
      Subalgebra.inclusion le_sup_right (chartHom 3 3 g3 y1Poly)) ≤
    Ideal.span (Set.range fun _ : Fin 1 =>
      Subalgebra.inclusion le_sup_left (chartHom 3 0 g0 y0Poly)) ⊔ I03 ^ 2 := by
  dsimp only
  generalize hg0 : dehomog 3 0 (1 : HomogRing 3) = g0
  generalize hg3 : dehomog 3 3 (1 : HomogRing 3) = g3
  rw [map_one] at hg0 hg3; subst hg0; subst hg3
  rw [Ideal.span_le]
  rintro z ⟨l, rfl⟩
  exact tc_subbundle_glue_03

private lemma tc_subbundle_glue_tf :
    let g3 := dehomog 3 3 (1 : HomogRing 3)
    let g0 := dehomog 3 0 (1 : HomogRing 3)
    let I30 :=
      (chartIdeal 3 3 g3 I_tc).map (Subalgebra.inclusion le_sup_left).toRingHom ⊔
      (chartIdeal 3 0 g0 I_tc).map (Subalgebra.inclusion le_sup_right).toRingHom
    Ideal.span (Set.range fun _ : Fin 1 =>
      Subalgebra.inclusion le_sup_right (chartHom 3 0 g0 y0Poly)) ≤
    Ideal.span (Set.range fun _ : Fin 1 =>
      Subalgebra.inclusion le_sup_left (chartHom 3 3 g3 y1Poly)) ⊔ I30 ^ 2 := by
  dsimp only
  generalize hg3 : dehomog 3 3 (1 : HomogRing 3) = g3
  generalize hg0 : dehomog 3 0 (1 : HomogRing 3) = g0
  rw [map_one] at hg3 hg0; subst hg3; subst hg0
  rw [Ideal.span_le]
  rintro z ⟨l, rfl⟩
  exact tc_subbundle_glue_30

private lemma tc_subbundle_glue_tt :
    let g3 := dehomog 3 3 (1 : HomogRing 3)
    let I33 :=
      (chartIdeal 3 3 g3 I_tc).map (Subalgebra.inclusion le_sup_left).toRingHom ⊔
      (chartIdeal 3 3 g3 I_tc).map (Subalgebra.inclusion le_sup_right).toRingHom
    Ideal.span (Set.range fun _ : Fin 1 =>
      Subalgebra.inclusion le_sup_right (chartHom 3 3 g3 y1Poly)) ≤
    Ideal.span (Set.range fun _ : Fin 1 =>
      Subalgebra.inclusion le_sup_left (chartHom 3 3 g3 y1Poly)) ⊔ I33 ^ 2 := by
  dsimp only
  rw [Ideal.span_le]
  rintro z ⟨l, rfl⟩
  exact Ideal.mem_sup_left (Ideal.subset_span ⟨l, rfl⟩)

private lemma tc_subbundle_glue (α β : Bool) :
    let gα := dehomog 3 (tcChart α) (1 : HomogRing 3)
    let gβ := dehomog 3 (tcChart β) (1 : HomogRing 3)
    let Iαβ :=
      (chartIdeal 3 (tcChart α) gα I_tc).map (Subalgebra.inclusion le_sup_left).toRingHom ⊔
      (chartIdeal 3 (tcChart β) gβ I_tc).map (Subalgebra.inclusion le_sup_right).toRingHom
    Ideal.span
      (Set.range fun l : Fin 1 =>
        Subalgebra.inclusion le_sup_right (chartHom 3 (tcChart β) gβ (tcYGen β l))) ≤
    Ideal.span
      (Set.range fun l : Fin 1 =>
        Subalgebra.inclusion le_sup_left (chartHom 3 (tcChart α) gα (tcYGen α l))) ⊔ Iαβ ^ 2 := by
  cases α <;> cases β
  · exact tc_subbundle_glue_ff
  · exact tc_subbundle_glue_ft
  · exact tc_subbundle_glue_tf
  · exact tc_subbundle_glue_tt

private def twistedCubic : SmoothSubvarietySubbundle 3 1 1 where
  hp := le_rfl
  hq := le_rfl
  I := I_tc
  I_homog := I_tc_homog
  I_prime := I_tc_prime
  nonempty := I_tc_nonempty
  ι := Bool
  fintypeι := inferInstance
  chart := tcChart
  openDenomHomog := fun _ => 1
  openDenomHomog_homog := tc_openDenom_homog
  openDenom_ne := tc_openDenom_ne
  cover_scheme := tc_cover_scheme
  cover_points := tc_cover_points
  xGen := tcXGen
  yGen := tcYGen
  xGen_ne := tc_xGen_ne
  ideal_eq := tc_ideal_eq
  smooth_chart := tc_smooth_chart
  jacobian_full_rank := fun α pt _ _ => tc_jacobian α pt
  subbundle_glue := tc_subbundle_glue

/-! ### 7. Evaluation `evZ : overlapAlg →+* ℂ[T;T⁻¹]` along the curve `Y` -/

private def evalPoly4ToPoly : Poly4 →ₐ[ℂ] Polynomial ℂ :=
  aeval ![Polynomial.X, 0, 0, 1]

private def evalPoly4 : Poly4 →+* LaurentPolynomial ℂ :=
  Polynomial.toLaurent.comp evalPoly4ToPoly.toRingHom

private lemma evalPoly4_U4 : evalPoly4 U4 = LaurentPolynomial.T 1 := by
  simp [evalPoly4, evalPoly4ToPoly, U4]

private lemma evalPoly4_X4 : evalPoly4 X4 = 0 := by
  simp [evalPoly4, evalPoly4ToPoly, X4]

private lemma evalPoly4_Z4 : evalPoly4 Z4 = 0 := by
  simp [evalPoly4, evalPoly4ToPoly, Z4]

private lemma evalPoly4_W4 : evalPoly4 W4 = LaurentPolynomial.T 3 := by
  simp only [W4, map_add, map_mul, map_pow, evalPoly4_U4, evalPoly4_X4, evalPoly4_Z4,
    mul_zero, add_zero]
  rw [LaurentPolynomial.T_pow]; norm_num

private lemma evalPoly4_D4 : evalPoly4 D4 = LaurentPolynomial.T 4 := by
  simp only [D4, map_add, map_mul, map_pow, evalPoly4_U4, evalPoly4_X4, evalPoly4_Z4,
    zero_mul, add_zero, zero_add]
  rw [LaurentPolynomial.T_pow, LaurentPolynomial.T_pow]; norm_num

private lemma evalPoly4_WD_unit : IsUnit (evalPoly4 (W4 * D4)) := by
  rw [map_mul, evalPoly4_W4, evalPoly4_D4, ← LaurentPolynomial.T_add]
  exact LaurentPolynomial.isUnit_T (3 + 4)

private lemma alg_WD_unit : IsUnit (algebraMap Poly4 Frac4 (W4 * D4)) :=
  isUnit_iff_ne_zero.mpr (by rw [map_mul]; exact mul_ne_zero W4_ne D4_ne)

private def evalLocWD : Localization.Away (W4 * D4) →+* LaurentPolynomial ℂ :=
  IsLocalization.Away.lift (W4 * D4) evalPoly4_WD_unit

private def locWDToFrac : Localization.Away (W4 * D4) →+* Frac4 :=
  IsLocalization.Away.lift (W4 * D4) alg_WD_unit

private def locWDToFracAlg : Localization.Away (W4 * D4) →ₐ[ℂ] Frac4 where
  toRingHom := locWDToFrac
  commutes' c :=
    IsLocalization.Away.lift_eq (W4 * D4) alg_WD_unit (C c)

private lemma locWDToFrac_mk (a : Poly4) (s : Submonoid.powers (W4 * D4)) :
    locWDToFrac (Localization.mk a s) =
      algebraMap Poly4 Frac4 a / algebraMap Poly4 Frac4 s.1 := by
  have hs : algebraMap Poly4 Frac4 s.1 ≠ 0 := by
    rcases s.2 with ⟨k, hk⟩
    rw [← hk, map_pow, map_mul]
    exact pow_ne_zero k (mul_ne_zero W4_ne D4_ne)
  rw [Localization.mk_eq_mk', eq_div_iff hs]
  have h1 : locWDToFrac (IsLocalization.mk' (Localization.Away (W4 * D4)) a s) *
      locWDToFrac (algebraMap Poly4 _ s.1) = locWDToFrac (algebraMap Poly4 _ a) := by
    rw [← map_mul, IsLocalization.mk'_spec]
  simpa only [locWDToFrac, IsLocalization.Away.lift_eq] using h1

private lemma evalLocWD_mk (a : Poly4) (s : Submonoid.powers (W4 * D4)) :
    evalLocWD (Localization.mk a s) * evalPoly4 s.1 = evalPoly4 a := by
  rw [Localization.mk_eq_mk']
  have h1 : evalLocWD (IsLocalization.mk' (Localization.Away (W4 * D4)) a s) *
      evalLocWD (algebraMap Poly4 _ s.1) = evalLocWD (algebraMap Poly4 _ a) := by
    rw [← map_mul, IsLocalization.mk'_spec]
  simpa only [evalLocWD, IsLocalization.Away.lift_eq] using h1

private lemma locWDToFrac_injective : Function.Injective locWDToFrac := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  induction z using Localization.induction_on with
  | H p =>
    rcases p with ⟨a, s⟩
    rw [locWDToFrac_mk, div_eq_zero_iff] at hz
    rcases hz with ha | hs0
    · have ha0 : a = 0 := IsFractionRing.injective Poly4 Frac4 (ha.trans (map_zero _).symm)
      rw [ha0]; exact Localization.mk_zero s
    · exfalso
      rcases s.2 with ⟨k, hk⟩
      rw [← hk, map_pow, map_mul] at hs0
      exact pow_ne_zero k (mul_ne_zero W4_ne D4_ne) hs0

private lemma mem_range_locWD_poly (p : Poly4) :
    algebraMap Poly4 Frac4 p ∈ locWDToFracAlg.range :=
  ⟨algebraMap Poly4 (Localization.Away (W4 * D4)) p,
    IsLocalization.Away.lift_eq (W4 * D4) alg_WD_unit p⟩

private lemma inv_W4_mem_locWD :
    (algebraMap Poly4 Frac4 W4)⁻¹ ∈ locWDToFracAlg.range := by
  refine ⟨Localization.mk D4 ⟨W4 * D4, ⟨1, pow_one _⟩⟩, ?_⟩
  change locWDToFrac (Localization.mk D4 ⟨W4 * D4, ⟨1, pow_one _⟩⟩) = _
  rw [locWDToFrac_mk, map_mul, div_eq_iff (mul_ne_zero W4_ne D4_ne),
    ← mul_assoc, inv_mul_cancel₀ W4_ne, one_mul]

private lemma inv_D4_mem_locWD :
    (algebraMap Poly4 Frac4 D4)⁻¹ ∈ locWDToFracAlg.range := by
  refine ⟨Localization.mk W4 ⟨W4 * D4, ⟨1, pow_one _⟩⟩, ?_⟩
  change locWDToFrac (Localization.mk W4 ⟨W4 * D4, ⟨1, pow_one _⟩⟩) = _
  rw [locWDToFrac_mk, map_mul, mul_comm (algebraMap Poly4 Frac4 W4),
    div_eq_iff (mul_ne_zero D4_ne W4_ne), ← mul_assoc, inv_mul_cancel₀ D4_ne, one_mul]

private lemma phiField_blowup0_poly :
    ∀ x ∈ blowupAlg twistedCubic false 0, phiField x ∈ Set.range (algebraMap Poly4 Frac4) := by
  have hle : blowupAlg twistedCubic false 0 ≤
      (IsScalarTower.toAlgHom ℂ Poly4 Frac4).range.comap phiFieldAlg := by
    dsimp only [blowupAlg]
    rw [Algebra.adjoin_le_iff]
    rintro y ((hy | ⟨k, rfl⟩) | ⟨l, rfl⟩)
    · have hsub : chartSubalg 3 0 (openDenom twistedCubic false) ≤
          (chartToFuncField 3 0).range := by
        change chartSubalg 3 0 (dehomog 3 0 1) ≤ _
        rw [map_one, chartSubalg, Algebra.adjoin_le_iff]
        rintro z (⟨a, rfl⟩ | hz)
        · exact ⟨a, rfl⟩
        · simp only [Set.mem_singleton_iff, map_one, inv_one] at hz
          exact ⟨1, by simp [hz]⟩
      rcases hsub hy with ⟨p, rfl⟩
      clear hy hsub
      change phiField (chartToFuncField 3 0 p) ∈ Set.range (algebraMap Poly4 Frac4)
      induction p using MvPolynomial.induction_on with
      | C c =>
        exact ⟨C c, by
          have hC : chartToFuncField 3 0 (C c) =
              algebraMap (HomogRing 3) (FuncField 3) (C c) := by
            simp only [chartToFuncField, aeval_C]
            rw [IsScalarTower.algebraMap_apply ℂ (HomogRing 3) (FuncField 3)]; rfl
          rw [hC, phiField_alg]; simp [phiHom]⟩
      | add a b ha hb =>
        rcases ha with ⟨pa, hpa⟩; rcases hb with ⟨pb, hpb⟩
        exact ⟨pa + pb, by rw [map_add, map_add, map_add, hpa, hpb]⟩
      | mul_X a k ha =>
        rcases ha with ⟨pa, hpa⟩
        rcases coord0_cases k with rfl | rfl | rfl
        · exact ⟨pa * U4, by rw [map_mul, map_mul, map_mul, hpa, phiField_u]⟩
        · exact ⟨pa * (U4 ^ 2 + X4), by rw [map_mul, map_mul, map_mul, hpa, phiField_v]⟩
        · exact ⟨pa * W4, by rw [map_mul, map_mul, map_mul, hpa, phiField_w]⟩
    · fin_cases k
      dsimp only
      change phiField (chartToFuncField 3 0 x0Poly / chartToFuncField 3 0 x0Poly) ∈
        Set.range (algebraMap Poly4 Frac4)
      rw [div_self x0_func_ne, map_one]
      exact ⟨1, map_one _⟩
    · fin_cases l
      dsimp only
      change phiField (chartToFuncField 3 0 y0Poly / chartToFuncField 3 0 x0Poly) ∈
        Set.range (algebraMap Poly4 Frac4)
      rw [phiField_u0]
      exact ⟨Z4, rfl⟩
  intro x hx
  exact hle hx

private lemma phiField_blowup1_locWD :
    ∀ x ∈ blowupAlg twistedCubic true 0, phiField x ∈ locWDToFracAlg.range := by
  have hle : blowupAlg twistedCubic true 0 ≤ locWDToFracAlg.range.comap phiFieldAlg := by
    dsimp only [blowupAlg]
    rw [Algebra.adjoin_le_iff]
    rintro y ((hy | ⟨k, rfl⟩) | ⟨l, rfl⟩)
    · have hsub : chartSubalg 3 3 (openDenom twistedCubic true) ≤
          (chartToFuncField 3 3).range := by
        change chartSubalg 3 3 (dehomog 3 3 1) ≤ _
        rw [map_one, chartSubalg, Algebra.adjoin_le_iff]
        rintro z (⟨a, rfl⟩ | hz)
        · exact ⟨a, rfl⟩
        · simp only [Set.mem_singleton_iff, map_one, inv_one] at hz
          exact ⟨1, by simp [hz]⟩
      rcases hsub hy with ⟨p, rfl⟩
      clear hy hsub
      change phiField (chartToFuncField 3 3 p) ∈ locWDToFracAlg.range
      induction p using MvPolynomial.induction_on with
      | C c =>
        have hC : chartToFuncField 3 3 (C c) =
            algebraMap (HomogRing 3) (FuncField 3) (C c) := by
          simp only [chartToFuncField, aeval_C]
          rw [IsScalarTower.algebraMap_apply ℂ (HomogRing 3) (FuncField 3)]; rfl
        rw [hC, phiField_alg]
        exact mem_range_locWD_poly _
      | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
      | mul_X a k ha =>
        rw [map_mul, map_mul]
        refine mul_mem ha ?_
        rcases coord3_cases k with rfl | rfl | rfl
        · rw [phiField_a, div_eq_mul_inv]
          exact mul_mem (mem_range_locWD_poly _) inv_W4_mem_locWD
        · rw [phiField_b, div_eq_mul_inv]
          exact mul_mem (mem_range_locWD_poly _) inv_W4_mem_locWD
        · rw [phiField_c, one_div]
          exact inv_W4_mem_locWD
    · fin_cases k
      dsimp only
      change phiField (chartToFuncField 3 3 x1Poly / chartToFuncField 3 3 x1Poly) ∈
        locWDToFracAlg.range
      rw [div_self x1_func_ne, map_one]
      exact one_mem _
    · fin_cases l
      dsimp only
      change phiField (chartToFuncField 3 3 y1Poly / chartToFuncField 3 3 x1Poly) ∈
        locWDToFracAlg.range
      rw [phiField_u1, div_eq_mul_inv]
      exact mul_mem (mem_range_locWD_poly _) inv_D4_mem_locWD
  intro x hx
  exact hle hx

private abbrev c0 : twistedCubic.ι × Fin 1 := (false, 0)
private abbrev c1 : twistedCubic.ι × Fin 1 := (true, 0)
private abbrev R0 := blowupAlg twistedCubic false 0
private abbrev R1 := blowupAlg twistedCubic true 0
private abbrev Rov := overlapAlg twistedCubic c0 c1

private lemma overlapInl_val_gen {n p q : ℕ} (d : SmoothSubvarietySubbundle n p q)
    (c c' : d.ι × Fin p) (x : blowupAlg d c.1 c.2) :
    (overlapInl d c c' x).1 = x.1 := by
  unfold overlapInl
  exact Subalgebra.coe_inclusion (le_sup_left : blowupAlg d c.1 c.2 ≤ overlapAlg d c c') x

private lemma overlapInr_val_gen {n p q : ℕ} (d : SmoothSubvarietySubbundle n p q)
    (c c' : d.ι × Fin p) (x : blowupAlg d c'.1 c'.2) :
    (overlapInr d c c' x).1 = x.1 := by
  unfold overlapInr
  exact Subalgebra.coe_inclusion (le_sup_right : blowupAlg d c'.1 c'.2 ≤ overlapAlg d c c') x

private lemma overlapInl_val (x : blowupAlg twistedCubic c0.1 c0.2) :
    ((overlapInl twistedCubic c0 c1 x : Rov) : FuncField 3) = (x : FuncField 3) :=
  overlapInl_val_gen twistedCubic c0 c1 x

private lemma overlapInr_val (x : blowupAlg twistedCubic c1.1 c1.2) :
    ((overlapInr twistedCubic c0 c1 x : Rov) : FuncField 3) = (x : FuncField 3) :=
  overlapInr_val_gen twistedCubic c0 c1 x
private lemma xElem0_val : (xElem twistedCubic false 0).1 = chartToFuncField 3 0 x0Poly := rfl
private lemma xElem1_val : (xElem twistedCubic true 0).1 = chartToFuncField 3 3 x1Poly := rfl
private lemma yRatio0_val :
    (yRatio twistedCubic false 0 0).1 =
      chartToFuncField 3 0 y0Poly / chartToFuncField 3 0 x0Poly := rfl
private lemma yRatio1_val :
    (yRatio twistedCubic true 0 0).1 =
      chartToFuncField 3 3 y1Poly / chartToFuncField 3 3 x1Poly := rfl

private lemma phiField_overlap_locWD (x : Rov) :
    phiField x.1 ∈ Set.range locWDToFrac := by
  have hle : Rov ≤ locWDToFracAlg.range.comap phiFieldAlg :=
    sup_le
      (fun y hy => by
        rcases phiField_blowup0_poly y hy with ⟨p, hp⟩
        change phiField y ∈ locWDToFracAlg.range
        rw [← hp]; exact mem_range_locWD_poly p)
      phiField_blowup1_locWD
  exact hle x.2

private lemma evZ_map_one :
    evalLocWD (Classical.choose (phiField_overlap_locWD 1)) = 1 := by
  have h := Classical.choose_spec (phiField_overlap_locWD 1)
  have h1 : Classical.choose (phiField_overlap_locWD 1) = 1 :=
    locWDToFrac_injective (by simpa using h)
  rw [h1, map_one]

private lemma evZ_map_mul (x y : Rov) :
    evalLocWD (Classical.choose (phiField_overlap_locWD (x * y))) =
      evalLocWD (Classical.choose (phiField_overlap_locWD x)) *
        evalLocWD (Classical.choose (phiField_overlap_locWD y)) := by
  have hx := Classical.choose_spec (phiField_overlap_locWD x)
  have hy := Classical.choose_spec (phiField_overlap_locWD y)
  have hxy := Classical.choose_spec (phiField_overlap_locWD (x * y))
  have heq : Classical.choose (phiField_overlap_locWD (x * y)) =
      Classical.choose (phiField_overlap_locWD x) *
        Classical.choose (phiField_overlap_locWD y) :=
    locWDToFrac_injective (by rw [map_mul, hx, hy, hxy]; exact map_mul phiField x.1 y.1)
  rw [heq, map_mul]

private lemma evZ_map_zero :
    evalLocWD (Classical.choose (phiField_overlap_locWD 0)) = 0 := by
  have h := Classical.choose_spec (phiField_overlap_locWD 0)
  have h0 : Classical.choose (phiField_overlap_locWD 0) = 0 :=
    locWDToFrac_injective (by simpa using h)
  rw [h0, map_zero]

private lemma evZ_map_add (x y : Rov) :
    evalLocWD (Classical.choose (phiField_overlap_locWD (x + y))) =
      evalLocWD (Classical.choose (phiField_overlap_locWD x)) +
        evalLocWD (Classical.choose (phiField_overlap_locWD y)) := by
  have hx := Classical.choose_spec (phiField_overlap_locWD x)
  have hy := Classical.choose_spec (phiField_overlap_locWD y)
  have hxy := Classical.choose_spec (phiField_overlap_locWD (x + y))
  have heq : Classical.choose (phiField_overlap_locWD (x + y)) =
      Classical.choose (phiField_overlap_locWD x) +
        Classical.choose (phiField_overlap_locWD y) :=
    locWDToFrac_injective (by rw [map_add, hx, hy, hxy]; exact map_add phiField x.1 y.1)
  rw [heq, map_add]

private def evZ : Rov →+* LaurentPolynomial ℂ where
  toFun x := evalLocWD (Classical.choose (phiField_overlap_locWD x))
  map_one' := evZ_map_one
  map_mul' := evZ_map_mul
  map_zero' := evZ_map_zero
  map_add' := evZ_map_add

private lemma evZ_eq_of_loc (x : Rov) (z : Localization.Away (W4 * D4))
    (hz : locWDToFrac z = phiField x.1) :
    evZ x = evalLocWD z := by
  have heq : Classical.choose (phiField_overlap_locWD x) = z :=
    locWDToFrac_injective ((Classical.choose_spec (phiField_overlap_locWD x)).trans hz.symm)
  exact congr_arg evalLocWD heq

private lemma evZ_eq_of_poly (x : Rov) (p : Poly4)
    (hp : phiField x.1 = algebraMap Poly4 Frac4 p) :
    evZ x = evalPoly4 p := by
  rw [evZ_eq_of_loc x (algebraMap Poly4 _ p)
    (by rw [hp]; exact IsLocalization.Away.lift_eq (W4 * D4) alg_WD_unit p)]
  exact IsLocalization.Away.lift_eq (W4 * D4) evalPoly4_WD_unit p

private lemma evZ_eq_of_div (x : Rov) (p : Poly4) (s : Submonoid.powers (W4 * D4))
    (hdiv : phiField x.1 = algebraMap Poly4 Frac4 p / algebraMap Poly4 Frac4 s.1)
    (res : LaurentPolynomial ℂ) (hres : res * evalPoly4 s.1 = evalPoly4 p) :
    evZ x = res := by
  rw [evZ_eq_of_loc x (Localization.mk p s) (by rw [locWDToFrac_mk, hdiv])]
  have h1 := evalLocWD_mk p s
  have hu : IsUnit (evalPoly4 s.1) := by
    rcases s.2 with ⟨k, hk⟩
    rw [← hk, map_pow]
    exact evalPoly4_WD_unit.pow k
  exact hu.mul_right_cancel (h1.trans hres.symm)

/-! ### 8. Support properties of `evZ`, abstract normal helpers, and the contradiction -/

private lemma coeff_evalPoly4_neg (p : Poly4) (k : ℤ) (hk : k < 0) :
    (evalPoly4 p).coeff k = 0 := by
  change (Polynomial.toLaurent (evalPoly4ToPoly p)).coeff k = 0
  rw [← Finsupp.notMem_support_iff, LaurentPolynomial.support_coeff_toLaurent]
  intro hmem
  rw [Finset.mem_map] at hmem
  rcases hmem with ⟨n, _, hn⟩
  change (n : ℤ) = k at hn
  omega

private lemma evZ_R0_coeff_neg (x : R0) (k : ℤ) (hk : k < 0) :
    (evZ (overlapInl twistedCubic c0 c1 x)).coeff k = 0 := by
  rcases phiField_blowup0_poly x.1 x.2 with ⟨p, hp⟩
  rw [evZ_eq_of_poly _ p (by rw [overlapInl_val, ← hp])]
  exact coeff_evalPoly4_neg p k hk

private def revLaurent : Polynomial ℂ →ₐ[ℂ] LaurentPolynomial ℂ :=
  Polynomial.aeval (LaurentPolynomial.T (-1 : ℤ))

private lemma coeff_revLaurent_pos (q : Polynomial ℂ) (k : ℤ) (hk : 0 < k) :
    (revLaurent q).coeff k = 0 := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add]
    change (revLaurent a).coeff k + (revLaurent b).coeff k = 0
    rw [ha, hb, add_zero]
  | monomial n c =>
    rw [revLaurent, Polynomial.aeval_monomial, LaurentPolynomial.T_pow]
    have hmul : (algebraMap ℂ (LaurentPolynomial ℂ) c) * LaurentPolynomial.T (n * -1) =
        LaurentPolynomial.C c * LaurentPolynomial.T (-(n : ℤ)) := by
      simp [mul_neg, mul_one]
    rw [hmul, ← LaurentPolynomial.single_eq_C_mul_T]
    change Finsupp.single (-(n : ℤ)) c k = 0
    rw [Finsupp.single_apply, if_neg (by omega)]

private lemma evZR1Alg_commutes (c : ℂ) :
    evZ (overlapInr twistedCubic c0 c1 (algebraMap ℂ R1 c)) = algebraMap ℂ _ c := by
  have hpoly : phiField (overlapInr twistedCubic c0 c1 (algebraMap ℂ R1 c)).1 =
      algebraMap Poly4 Frac4 (C c) := by
    rw [overlapInr_val]
    change phiField (algebraMap ℂ (FuncField 3) c) = _
    have hC : algebraMap ℂ (FuncField 3) c =
        algebraMap (HomogRing 3) (FuncField 3) (C c) := by
      rw [IsScalarTower.algebraMap_apply ℂ (HomogRing 3) (FuncField 3)]; rfl
    rw [hC, phiField_alg]; simp [phiHom]
  rw [evZ_eq_of_poly _ (C c) hpoly]
  simp [evalPoly4, evalPoly4ToPoly]

private def evZR1Alg : R1 →ₐ[ℂ] LaurentPolynomial ℂ where
  toRingHom := evZ.comp (overlapInr twistedCubic c0 c1)
  commutes' := evZR1Alg_commutes

private def mkR1 (p : AffineRing 3 3) : R1 :=
  ⟨chartToFuncField 3 3 p,
    Algebra.subset_adjoin (Or.inl (Or.inl (Algebra.subset_adjoin (Or.inl ⟨p, rfl⟩))))⟩

private lemma evZ_a_R1 :
    evZ (overlapInr twistedCubic c0 c1 (mkR1 aP)) = LaurentPolynomial.T (-1) := by
  refine evZ_eq_of_div _ ((U4 ^ 2 + X4) * D4) ⟨W4 * D4, ⟨1, pow_one _⟩⟩ ?_ _ ?_
  · rw [overlapInr_val]
    change phiField (chartToFuncField 3 3 aP) = _
    rw [phiField_a, map_mul, map_mul, mul_div_mul_right _ _ D4_ne]
  · rw [map_mul, map_mul, evalPoly4_W4, evalPoly4_D4, map_add, map_pow,
      evalPoly4_U4, evalPoly4_X4, add_zero, LaurentPolynomial.T_pow,
      ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
    norm_num

private lemma evZ_b_R1 :
    evZ (overlapInr twistedCubic c0 c1 (mkR1 bP)) = LaurentPolynomial.T (-2) := by
  refine evZ_eq_of_div _ (U4 * D4) ⟨W4 * D4, ⟨1, pow_one _⟩⟩ ?_ _ ?_
  · rw [overlapInr_val]
    change phiField (chartToFuncField 3 3 bP) = _
    rw [phiField_b, map_mul, map_mul, mul_div_mul_right _ _ D4_ne]
  · rw [map_mul, map_mul, evalPoly4_W4, evalPoly4_D4, evalPoly4_U4,
      ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
    norm_num

private lemma evZ_c_R1 :
    evZ (overlapInr twistedCubic c0 c1 (mkR1 cP)) = LaurentPolynomial.T (-3) := by
  refine evZ_eq_of_div _ D4 ⟨W4 * D4, ⟨1, pow_one _⟩⟩ ?_ _ ?_
  · rw [overlapInr_val]
    change phiField (chartToFuncField 3 3 cP) = _
    rw [phiField_c, map_mul, div_eq_div_iff W4_ne (mul_ne_zero W4_ne D4_ne)]
    ring
  · rw [map_mul, evalPoly4_W4, evalPoly4_D4, ← LaurentPolynomial.T_add,
      ← LaurentPolynomial.T_add]
    norm_num

private lemma evZ_u1 :
    evZ (overlapInr twistedCubic c0 c1 (yRatio twistedCubic true 0 0)) = 0 := by
  refine evZ_eq_of_div _ (W4 * (U4 * Z4 - X4) * W4) ⟨W4 * D4, ⟨1, pow_one _⟩⟩ ?_ 0 ?_
  · dsimp only
    rw [overlapInr_val, yRatio1_val, phiField_u1]
    simp only [map_mul]
    rw [div_eq_div_iff D4_ne (mul_ne_zero W4_ne D4_ne)]
    ring
  · simp [evalPoly4_X4, evalPoly4_Z4]

private lemma evZ_R1_mem_revLaurent (x : R1) :
    evZ (overlapInr twistedCubic c0 c1 x) ∈ revLaurent.range := by
  have h1 : ∀ p : AffineRing 3 3, evZR1Alg (mkR1 p) ∈ revLaurent.range := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      have hEq : mkR1 (C c) = algebraMap ℂ R1 c := Subtype.ext (by simp [mkR1, chartToFuncField])
      rw [hEq, AlgHom.commutes]
      exact ⟨Polynomial.C c, by simp [revLaurent]⟩
    | add a b ha hb =>
      have hEq : mkR1 (a + b) = mkR1 a + mkR1 b := Subtype.ext (map_add _ a b)
      rw [hEq, map_add]; exact add_mem ha hb
    | mul_X a k ha =>
      have hEq : mkR1 (a * X k) = mkR1 a * mkR1 (X k) := Subtype.ext (map_mul _ a (X k))
      rw [hEq, map_mul]
      refine mul_mem ha ?_
      rcases coord3_cases k with rfl | rfl | rfl
      · refine ⟨Polynomial.X, ?_⟩
        change revLaurent Polynomial.X = evZ (overlapInr twistedCubic c0 c1 (mkR1 aP))
        rw [evZ_a_R1, revLaurent, Polynomial.aeval_X]
      · refine ⟨Polynomial.X ^ 2, ?_⟩
        change revLaurent (Polynomial.X ^ 2) = evZ (overlapInr twistedCubic c0 c1 (mkR1 bP))
        rw [evZ_b_R1, revLaurent, map_pow, Polynomial.aeval_X, LaurentPolynomial.T_pow]
        norm_num
      · refine ⟨Polynomial.X ^ 3, ?_⟩
        change revLaurent (Polynomial.X ^ 3) = evZ (overlapInr twistedCubic c0 c1 (mkR1 cP))
        rw [evZ_c_R1, revLaurent, map_pow, Polynomial.aeval_X, LaurentPolynomial.T_pow]
        norm_num
  have hle : R1 ≤ Subalgebra.map (Subalgebra.val R1) (revLaurent.range.comap evZR1Alg) := by
    dsimp only [R1, blowupAlg]
    rw [Algebra.adjoin_le_iff]
    rintro y ((hy | ⟨k, rfl⟩) | ⟨l, rfl⟩)
    · have hsub : chartSubalg 3 3 (openDenom twistedCubic true) ≤
          (chartToFuncField 3 3).range := by
        change chartSubalg 3 3 (dehomog 3 3 1) ≤ _
        rw [map_one, chartSubalg, Algebra.adjoin_le_iff]
        rintro z (⟨a, rfl⟩ | hz)
        · exact ⟨a, rfl⟩
        · simp only [Set.mem_singleton_iff, map_one, inv_one] at hz
          exact ⟨1, by simp [hz]⟩
      rcases hsub hy with ⟨p, rfl⟩
      exact ⟨mkR1 p, h1 p, rfl⟩
    · fin_cases k
      refine ⟨1, ?_, ?_⟩
      · change evZR1Alg 1 ∈ revLaurent.range; rw [map_one]; exact one_mem _
      · change (1 : FuncField 3) = chartToFuncField 3 3 x1Poly / chartToFuncField 3 3 x1Poly
        exact (div_self x1_func_ne).symm
    · fin_cases l
      refine ⟨yRatio twistedCubic true 0 0, ?_, rfl⟩
      change evZ (overlapInr twistedCubic c0 c1 (yRatio twistedCubic true 0 0)) ∈ revLaurent.range
      rw [evZ_u1]; exact zero_mem _
  rcases hle x.2 with ⟨x', hx', hxx'⟩
  have hEq : x' = x := Subtype.ext hxx'
  rw [← hEq]
  exact hx'

private lemma evZ_R1_coeff_pos (x : R1) (k : ℤ) (hk : 0 < k) :
    (evZ (overlapInr twistedCubic c0 c1 x)).coeff k = 0 := by
  rcases evZ_R1_mem_revLaurent x with ⟨q, hq⟩
  rw [← hq]
  exact coeff_revLaurent_pos q k hk

private lemma evZ_x0 :
    evZ (overlapInl twistedCubic c0 c1 (xElem twistedCubic false 0)) = 0 := by
  rw [evZ_eq_of_poly _ X4 (by rw [overlapInl_val, xElem0_val, phiField_x0]), evalPoly4_X4]

private lemma evZ_u0 :
    evZ (overlapInl twistedCubic c0 c1 (yRatio twistedCubic false 0 0)) = 0 := by
  rw [evZ_eq_of_poly _ Z4 (by rw [overlapInl_val, yRatio0_val, phiField_u0]), evalPoly4_Z4]

private lemma evZ_x1 :
    evZ (overlapInr twistedCubic c0 c1 (xElem twistedCubic true 0)) = 0 := by
  refine evZ_eq_of_div _ (X4 * D4 * D4 ^ 3) ⟨(W4 * D4) ^ 3, ⟨3, rfl⟩⟩ ?_ 0 ?_
  · dsimp only
    rw [overlapInr_val, xElem1_val, phiField_x1]
    simp only [map_mul, map_pow]
    rw [div_eq_div_iff (pow_ne_zero 3 W4_ne) (pow_ne_zero 3 (mul_ne_zero W4_ne D4_ne))]
    ring
  · simp [evalPoly4_X4]

private lemma idealYOv_le_ker_evZ :
    idealYOv twistedCubic c0 c1 ≤ RingHom.ker evZ := by
  rw [idealYOv, sup_le_iff]
  constructor
  · rw [Ideal.map_le_iff_le_comap, idealY, Ideal.span_le]
    rintro z (rfl | ⟨l, rfl⟩)
    · exact evZ_x0
    · fin_cases l; exact evZ_u0
  · rw [Ideal.map_le_iff_le_comap, idealY, Ideal.span_le]
    rintro z (rfl | ⟨l, rfl⟩)
    · exact evZ_x1
    · fin_cases l; exact evZ_u1

private def evZBar : (Rov ⧸ idealYOv twistedCubic c0 c1) →+* LaurentPolynomial ℂ :=
  Ideal.Quotient.lift (idealYOv twistedCubic c0 c1) evZ (fun _ ha => idealYOv_le_ker_evZ ha)

-- Explicit elements of R0, R1, Rov
private def u_R0 : R0 :=
  ⟨chartToFuncField 3 0 uP,
    Algebra.subset_adjoin (Or.inl (Or.inl (Algebra.subset_adjoin (Or.inl ⟨uP, rfl⟩))))⟩

private def v_R0 : R0 :=
  ⟨chartToFuncField 3 0 vP,
    Algebra.subset_adjoin (Or.inl (Or.inl (Algebra.subset_adjoin (Or.inl ⟨vP, rfl⟩))))⟩

private def w_R0 : R0 :=
  ⟨chartToFuncField 3 0 wP,
    Algebra.subset_adjoin (Or.inl (Or.inl (Algebra.subset_adjoin (Or.inl ⟨wP, rfl⟩))))⟩

private def a_R1 : R1 := mkR1 aP
private def c_R1 : R1 := mkR1 cP

private lemma u_R0_val : u_R0.1 = chartToFuncField 3 0 uP := rfl
private lemma v_R0_val : v_R0.1 = chartToFuncField 3 0 vP := rfl
private lemma w_R0_val : w_R0.1 = chartToFuncField 3 0 wP := rfl
private lemma a_R1_val : a_R1.1 = chartToFuncField 3 3 aP := rfl
private lemma c_R1_val : c_R1.1 = chartToFuncField 3 3 cP := rfl

private lemma evZBar_mk (x : Rov) :
    evZBar (Ideal.Quotient.mk (idealYOv twistedCubic c0 c1) x) = evZ x := rfl

private lemma resLeft_mk (x : R0) :
    resLeft twistedCubic c0 c1 (Ideal.Quotient.mk (idealY twistedCubic false 0) x) =
      Ideal.Quotient.mk (idealYOv twistedCubic c0 c1) (overlapInl twistedCubic c0 c1 x) :=
  Ideal.quotientMap_mk

private lemma resRight_mk (x : R1) :
    resRight twistedCubic c0 c1 (Ideal.Quotient.mk (idealY twistedCubic true 0) x) =
      Ideal.Quotient.mk (idealYOv twistedCubic c0 c1) (overlapInr twistedCubic c0 c1 x) :=
  Ideal.quotientMap_mk

private lemma resRight_mul (x y) :
    resRight twistedCubic c0 c1 (x * y) =
      resRight twistedCubic c0 c1 x * resRight twistedCubic c0 c1 y :=
  (resRight twistedCubic c0 c1).map_mul x y

private lemma evZBar_mul (x y) : evZBar (x * y) = evZBar x * evZBar y :=
  evZBar.map_mul x y

private lemma evZBar_sub (x y) : evZBar (x - y) = evZBar x - evZBar y :=
  evZBar.map_sub x y

private lemma evZ_mul (x y : Rov) : evZ (x * y) = evZ x * evZ y :=
  evZ.map_mul x y

private lemma evZ_pow (x : Rov) (n : ℕ) : evZ (x ^ n) = evZ x ^ n :=
  evZ.map_pow x n

private lemma overlapInr_pow (x : R1) (n : ℕ) :
    overlapInr twistedCubic c0 c1 (x ^ n) = overlapInr twistedCubic c0 c1 x ^ n :=
  (overlapInr twistedCubic c0 c1).map_pow x n

private def D_R0 : R0 :=
  xElem twistedCubic false 0 * (u_R0 + yRatio twistedCubic false 0 0) ^ 2 + v_R0 ^ 2

private lemma D_R0_phi : phiField D_R0.1 = algebraMap Poly4 Frac4 D4 := by
  have h1 : D_R0.1 = (xElem twistedCubic false 0).1 *
      (u_R0.1 + (yRatio twistedCubic false 0 0).1) ^ 2 + v_R0.1 ^ 2 := rfl
  rw [h1, map_add, map_mul, map_pow, map_add, map_pow, xElem0_val, yRatio0_val]
  change phiField (chartToFuncField 3 0 x0Poly) *
      (phiField (chartToFuncField 3 0 uP) +
        phiField (chartToFuncField 3 0 y0Poly / chartToFuncField 3 0 x0Poly)) ^ 2 +
      phiField (chartToFuncField 3 0 vP) ^ 2 = _
  rw [phiField_x0, phiField_u, phiField_u0, phiField_v, D4]
  simp only [map_add, map_mul, map_pow]

-- Polymorphic abstract helpers avoiding typeclass searches on concrete Subalgebra subtypes
private lemma mkNormalEX_map_add {R : Type*} [CommRing R] {IE IY : Ideal R}
    (f : ∀ x : R, x ∈ IE → R)
    (hadd : ∀ x hx y hy, f (x + y) (IE.add_mem hx hy) = f x hx + f y hy)
    (r1 r2 : IE) :
    Ideal.Quotient.mk IY (f (r1 + r2).1 (r1 + r2).2) =
      Ideal.Quotient.mk IY (f r1.1 r1.2) + Ideal.Quotient.mk IY (f r2.1 r2.2) := by
  rw [← map_add]; congr 1; exact hadd r1.1 r1.2 r2.1 r2.2

private lemma mkNormalEX_map_smul {R : Type*} [CommRing R] {IE IY : Ideal R}
    (f : ∀ x : R, x ∈ IE → R)
    (hsmul : ∀ (a x : R) (hx : x ∈ IE), f (a * x) (IE.mul_mem_left a hx) = a * f x hx)
    (a : R) (r : IE) :
    Ideal.Quotient.mk IY (f (a • r).1 (a • r).2) =
      a • Ideal.Quotient.mk IY (f r.1 r.2) := by
  change Ideal.Quotient.mk IY (f (a * r.1) (IE.mul_mem_left a r.2)) =
    a • Ideal.Quotient.mk IY (f r.1 r.2)
  rw [hsmul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul]

private def mkNormalEX {R : Type*} [CommRing R] {IE IY : Ideal R}
    (f : ∀ x : R, x ∈ IE → R)
    (hadd : ∀ x hx y hy, f (x + y) (IE.add_mem hx hy) = f x hx + f y hy)
    (hsmul : ∀ (a x : R) (hx : x ∈ IE), f (a * x) (IE.mul_mem_left a hx) = a * f x hx) :
    NormalEX R IE IY where
  toFun r := Ideal.Quotient.mk IY (f r.1 r.2)
  map_add' := mkNormalEX_map_add f hadd
  map_smul' := mkNormalEX_map_smul f hsmul

private lemma mkNormalEX_apply {R : Type*} [CommRing R] {IE IY : Ideal R}
    (f : ∀ x : R, x ∈ IE → R) (hadd) (hsmul) (r : IE) :
    mkNormalEX (IY := IY) f hadd hsmul r = Ideal.Quotient.mk IY (f r.1 r.2) := rfl

private def smulNormalEX {R : Type*} [CommRing R] {IE IY : Ideal R}
    (r : R) (v : NormalEX R IE IY) : NormalEX R IE IY :=
  r • v

private lemma smulNormalEX_apply {R : Type*} [CommRing R] {IE IY : Ideal R}
    (r : R) (v : NormalEX R IE IY) (a : IE) :
    smulNormalEX r v a = Ideal.Quotient.mk IY r * v a := by
  change (r • v) a = _
  rw [LinearMap.smul_apply, Algebra.smul_def, Ideal.Quotient.algebraMap_eq]

private lemma normalSection_smul_apply {R : Type*} [CommRing R] {IE IY : Ideal R}
    (sec : NormalSection R IE IY) (r : R) (v : NormalEX R IE IY) (b : IY) :
    sec.toFun (smulNormalEX r v) b = Ideal.Quotient.mk IY r * sec.toFun v b := by
  dsimp only [smulNormalEX]
  have hsm := sec.map_smul r v
  have happ := congr_fun (congr_arg DFunLike.coe hsm) b
  change sec.toFun (r • v) b = (r • sec.toFun v) b at happ
  rw [happ, LinearMap.smul_apply, Algebra.smul_def, Ideal.Quotient.algebraMap_eq]

private lemma normalYX_linear_comb {R : Type*} [CommRing R] {I : Ideal R}
    (w : NormalYX R I) (r1 r2 r3 : R) (y1 y2 y3 : I)
    (h : r1 * y1.1 = r2 * y2.1 - r3 * y3.1) :
    Ideal.Quotient.mk I r1 * w y1 =
      Ideal.Quotient.mk I r2 * w y2 - Ideal.Quotient.mk I r3 * w y3 := by
  have hsub : r1 • y1 = r2 • y2 - r3 • y3 := Subtype.ext h
  have hw := congr_arg w hsub
  rw [map_sub, map_smul, map_smul, map_smul] at hw
  simpa only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq] using hw

private lemma localSplitting_apply {R : Type*} [CommRing R] {IE IY : Ideal R} {hle : IE ≤ IY}
    {sec : NormalSection R IE IY} (hsec : IsLocalSplitting R IE IY hle sec)
    (v : NormalEX R IE IY) (a : IE) :
    sec.toFun v ⟨a.1, hle a.2⟩ = v a :=
  congr_fun (congr_arg DFunLike.coe (hsec v)) a

-- Construct the normal sections v0, v1_unit, v1 = a^5 • v1_unit, and v_ov
private lemma divX0_mem (x : R0) (hx : x ∈ idealE twistedCubic false 0) :
    x.1 / (xElem twistedCubic false 0).1 ∈ R0 := by
  dsimp only [idealE] at hx
  rw [Ideal.mem_span_singleton] at hx
  rcases hx with ⟨q, hq⟩
  have hne : (xElem twistedCubic false 0).1 ≠ 0 := x0_func_ne
  have hEq : x.1 / (xElem twistedCubic false 0).1 = q.1 := by
    rw [hq, Subalgebra.coe_mul, mul_div_cancel_left₀ _ hne]
  rw [hEq]; exact q.2

private def divX0 (x : R0) (hx : x ∈ idealE twistedCubic false 0) : R0 :=
  ⟨x.1 / (xElem twistedCubic false 0).1, divX0_mem x hx⟩

private lemma divX0_add (x : R0) (hx : x ∈ idealE twistedCubic false 0)
    (y : R0) (hy : y ∈ idealE twistedCubic false 0) :
    divX0 (x + y) ((idealE twistedCubic false 0).add_mem hx hy) =
      divX0 x hx + divX0 y hy :=
  Subtype.ext (add_div x.1 y.1 _)

private lemma divX0_smul (a x : R0) (hx : x ∈ idealE twistedCubic false 0) :
    divX0 (a * x) ((idealE twistedCubic false 0).mul_mem_left a hx) =
      a * divX0 x hx :=
  Subtype.ext (mul_div_assoc a.1 x.1 _)

private def v0Sec :
    NormalEX R0 (idealE twistedCubic false 0) (idealY twistedCubic false 0) :=
  mkNormalEX divX0 divX0_add divX0_smul

private lemma v0Sec_x0 :
    v0Sec ⟨xElem twistedCubic false 0, Ideal.subset_span rfl⟩ = 1 := by
  rw [v0Sec, mkNormalEX_apply]
  have h1 : divX0 (xElem twistedCubic false 0) (Ideal.subset_span rfl) = 1 := by
    apply Subtype.ext; exact div_self x0_func_ne
  rw [h1, map_one]

private lemma divX1_mem (x : R1) (hx : x ∈ idealE twistedCubic true 0) :
    x.1 / (xElem twistedCubic true 0).1 ∈ R1 := by
  dsimp only [idealE] at hx
  rw [Ideal.mem_span_singleton] at hx
  rcases hx with ⟨q, hq⟩
  have hne : (xElem twistedCubic true 0).1 ≠ 0 := x1_func_ne
  have hEq : x.1 / (xElem twistedCubic true 0).1 = q.1 := by
    rw [hq, Subalgebra.coe_mul, mul_div_cancel_left₀ _ hne]
  rw [hEq]; exact q.2

private def divX1 (x : R1) (hx : x ∈ idealE twistedCubic true 0) : R1 :=
  ⟨x.1 / (xElem twistedCubic true 0).1, divX1_mem x hx⟩

private lemma divX1_add (x : R1) (hx : x ∈ idealE twistedCubic true 0)
    (y : R1) (hy : y ∈ idealE twistedCubic true 0) :
    divX1 (x + y) ((idealE twistedCubic true 0).add_mem hx hy) =
      divX1 x hx + divX1 y hy :=
  Subtype.ext (add_div x.1 y.1 _)

private lemma divX1_smul (a x : R1) (hx : x ∈ idealE twistedCubic true 0) :
    divX1 (a * x) ((idealE twistedCubic true 0).mul_mem_left a hx) =
      a * divX1 x hx :=
  Subtype.ext (mul_div_assoc a.1 x.1 _)

private def v1UnitSec :
    NormalEX R1 (idealE twistedCubic true 0) (idealY twistedCubic true 0) :=
  mkNormalEX divX1 divX1_add divX1_smul

private def v1Sec :
    NormalEX R1 (idealE twistedCubic true 0) (idealY twistedCubic true 0) :=
  smulNormalEX (a_R1 ^ 5) v1UnitSec

private lemma x1_eq_x0_mul_ratio :
    overlapInr twistedCubic c0 c1 (xElem twistedCubic true 0) =
      overlapInl twistedCubic c0 c1 (xElem twistedCubic false 0) *
        (overlapInl twistedCubic c0 c1 D_R0 * (overlapInr twistedCubic c0 c1 c_R1) ^ 3) := by
  apply Subtype.ext
  apply phiField.injective
  rw [overlapInr_val, Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_pow,
    overlapInl_val, overlapInl_val, overlapInr_val, xElem0_val, xElem1_val,
    map_mul, map_mul, map_pow, D_R0_phi, phiField_x1, phiField_x0]
  change algebraMap Poly4 Frac4 (X4 * D4) / algebraMap Poly4 Frac4 (W4 ^ 3) =
    algebraMap Poly4 Frac4 X4 *
      (algebraMap Poly4 Frac4 D4 * phiField (chartToFuncField 3 3 cP) ^ 3)
  rw [phiField_c, map_mul, map_pow, div_pow, one_pow, mul_one_div, mul_div_assoc]

private lemma idealEOv_eq_span_x0 :
    idealEOv twistedCubic c0 c1 =
      Ideal.span {overlapInl twistedCubic c0 c1 (xElem twistedCubic false 0)} := by
  apply le_antisymm
  · rw [idealEOv, sup_le_iff]
    constructor
    · rw [idealE, Ideal.map_span, Set.image_singleton]
    · rw [idealE, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem,
        x1_eq_x0_mul_ratio]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  · rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (Ideal.subset_span rfl))

private lemma divX0Ov_mem (x : Rov) (hx : x ∈ idealEOv twistedCubic c0 c1) :
    x.1 / (xElem twistedCubic false 0).1 ∈ Rov := by
  rw [idealEOv_eq_span_x0, Ideal.mem_span_singleton] at hx
  rcases hx with ⟨q, hq⟩
  have hne : (xElem twistedCubic false 0).1 ≠ 0 := x0_func_ne
  have hEq : x.1 / (xElem twistedCubic false 0).1 = q.1 := by
    rw [hq, Subalgebra.coe_mul, overlapInl_val, mul_div_cancel_left₀ _ hne]
  rw [hEq]; exact q.2

private def divX0Ov (x : Rov) (hx : x ∈ idealEOv twistedCubic c0 c1) : Rov :=
  ⟨x.1 / (xElem twistedCubic false 0).1, divX0Ov_mem x hx⟩

private lemma divX0Ov_add (x : Rov) (hx : x ∈ idealEOv twistedCubic c0 c1)
    (y : Rov) (hy : y ∈ idealEOv twistedCubic c0 c1) :
    divX0Ov (x + y) ((idealEOv twistedCubic c0 c1).add_mem hx hy) =
      divX0Ov x hx + divX0Ov y hy :=
  Subtype.ext (add_div x.1 y.1 _)

private lemma divX0Ov_smul (a x : Rov) (hx : x ∈ idealEOv twistedCubic c0 c1) :
    divX0Ov (a * x) ((idealEOv twistedCubic c0 c1).mul_mem_left a hx) =
      a * divX0Ov x hx :=
  Subtype.ext (mul_div_assoc a.1 x.1 _)

private def vOvSec :
    NormalEX Rov (idealEOv twistedCubic c0 c1) (idealYOv twistedCubic c0 c1) :=
  mkNormalEX divX0Ov divX0Ov_add divX0Ov_smul

private lemma ratio_sub_a5_mem_idealYOv :
    overlapInl twistedCubic c0 c1 D_R0 * (overlapInr twistedCubic c0 c1 c_R1) ^ 3 -
      (overlapInr twistedCubic c0 c1 a_R1) ^ 5 ∈ idealYOv twistedCubic c0 c1 := by
  set x0 := xElem twistedCubic false 0
  set u0 := yRatio twistedCubic false 0 0
  let two : R0 := 1 + 1
  let four : R0 := two + two
  set P : R0 :=
    (u_R0 + u0) ^ 2 * w_R0 ^ 2 +
    v_R0 ^ 2 * (u_R0 ^ 4 + two * u_R0 ^ 3 * u0 + u_R0 ^ 2 * x0 +
      four * u_R0 * x0 * u0 + x0 * u0 ^ 2 - x0 ^ 2)
  have hP : D_R0 * w_R0 ^ 2 - v_R0 ^ 5 = x0 * P := by
    apply Subtype.ext
    apply phiField.injective
    have hL : phiField (D_R0 * w_R0 ^ 2 - v_R0 ^ 5 : R0).1 =
        algebraMap Poly4 Frac4 (D4 * W4 ^ 2 - (U4 ^ 2 + X4) ^ 5) := by
      simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_pow,
        map_sub, map_mul, map_pow, D_R0_phi, w_R0_val, v_R0_val, phiField_w, phiField_v]
    have hR : phiField (x0 * P : R0).1 =
        algebraMap Poly4 Frac4 (X4 * ((U4 + Z4) ^ 2 * W4 ^ 2 +
          (U4 ^ 2 + X4) ^ 2 * (U4 ^ 4 + 2 * U4 ^ 3 * Z4 + U4 ^ 2 * X4 +
            4 * U4 * X4 * Z4 + X4 * Z4 ^ 2 - X4 ^ 2))) := by
      simp only [P, two, four, Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_mul,
        Subalgebra.coe_pow, Subalgebra.coe_one, x0, u0, xElem0_val, yRatio0_val,
        u_R0_val, v_R0_val, w_R0_val]
      have hmap : ∀ x u z w v : FuncField 3,
          phiField (x * ((u + z) ^ 2 * w ^ 2 +
            v ^ 2 * (u ^ 4 + (1 + 1) * u ^ 3 * z + u ^ 2 * x +
              (1 + 1 + (1 + 1)) * u * x * z + x * z ^ 2 - x ^ 2))) =
          phiField x * ((phiField u + phiField z) ^ 2 * phiField w ^ 2 +
            phiField v ^ 2 * (phiField u ^ 4 + (1 + 1) * phiField u ^ 3 * phiField z +
              phiField u ^ 2 * phiField x +
              (1 + 1 + (1 + 1)) * phiField u * phiField x * phiField z +
              phiField x * phiField z ^ 2 - phiField x ^ 2)) := by
        intros; simp only [map_add, map_sub, map_mul, map_pow, map_one]
      rw [hmap, phiField_x0, phiField_u, phiField_u0, phiField_w, phiField_v]
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
      ring
    rw [hL, hR]
    congr 1
    have hW : W4 ^ 2 - (U4 ^ 2 + X4) ^ 3 =
        X4 * (U4 ^ 4 + 2 * U4 ^ 3 * Z4 + U4 ^ 2 * X4 +
          4 * U4 * X4 * Z4 + X4 * Z4 ^ 2 - X4 ^ 2) := by
      rw [W4]; ring
    rw [D4]
    linear_combination (U4 ^ 2 + X4) ^ 2 * hW
  have hEq :
      overlapInl twistedCubic c0 c1 D_R0 * (overlapInr twistedCubic c0 c1 c_R1) ^ 3 -
        (overlapInr twistedCubic c0 c1 a_R1) ^ 5 =
      overlapInl twistedCubic c0 c1 x0 *
        (overlapInl twistedCubic c0 c1 P * (overlapInr twistedCubic c0 c1 c_R1) ^ 5) := by
    apply Subtype.ext
    have hP' := congr_arg Subtype.val hP
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_pow] at hP'
    have hc : (c_R1 : FuncField 3) * (w_R0 : FuncField 3) = 1 := by
      apply phiField.injective
      rw [map_mul, map_one, c_R1_val, w_R0_val, phiField_c, phiField_w, one_div,
        inv_mul_cancel₀ W4_ne]
    have ha : (a_R1 : FuncField 3) = (v_R0 : FuncField 3) * (c_R1 : FuncField 3) := by
      apply phiField.injective
      rw [map_mul, a_R1_val, v_R0_val, c_R1_val, phiField_a, phiField_v, phiField_c, mul_one_div]
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_pow]
    rw [overlapInl_val, overlapInl_val, overlapInl_val, overlapInr_val, overlapInr_val]
    rw [ha]
    have h1 : (D_R0 : FuncField 3) * (c_R1 : FuncField 3) ^ 3 =
        ((D_R0 : FuncField 3) * (w_R0 : FuncField 3) ^ 2) * (c_R1 : FuncField 3) ^ 5 := by
      calc (D_R0 : FuncField 3) * (c_R1 : FuncField 3) ^ 3
          = (D_R0 : FuncField 3) * ((c_R1 : FuncField 3) * (w_R0 : FuncField 3)) ^ 2 *
              (c_R1 : FuncField 3) ^ 3 := by rw [hc, one_pow, mul_one]
        _ = ((D_R0 : FuncField 3) * (w_R0 : FuncField 3) ^ 2) *
              (c_R1 : FuncField 3) ^ 5 := by ring
    rw [h1, mul_pow, ← sub_mul, hP']
    ring
  rw [hEq]
  exact Ideal.mul_mem_right _ _
    (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inl rfl))))

private lemma vOvSec_left (a : idealE twistedCubic false 0) :
    vOvSec (mapIELeft twistedCubic c0 c1 a) = resLeft twistedCubic c0 c1 (v0Sec a) := by
  rw [vOvSec, mkNormalEX_apply, v0Sec, mkNormalEX_apply, resLeft_mk]
  congr 1

private lemma vOvSec_right (a' : idealE twistedCubic true 0) :
    vOvSec (mapIERight twistedCubic c0 c1 a') = resRight twistedCubic c0 c1 (v1Sec a') := by
  have hEq :
      divX0Ov (mapIERight twistedCubic c0 c1 a').1 (mapIERight twistedCubic c0 c1 a').2 =
      overlapInr twistedCubic c0 c1 (divX1 a'.1 a'.2) *
        (overlapInl twistedCubic c0 c1 D_R0 * (overlapInr twistedCubic c0 c1 c_R1) ^ 3) := by
    apply Subtype.ext
    have hmul : (xElem twistedCubic true 0).1 =
        (xElem twistedCubic false 0).1 * (D_R0.1 * c_R1.1 ^ 3) := by
      have h := congr_arg Subtype.val x1_eq_x0_mul_ratio
      simp only [Subalgebra.coe_mul, Subalgebra.coe_pow] at h
      rw [overlapInr_val, overlapInl_val, overlapInl_val, overlapInr_val] at h
      exact h
    change a'.1.1 / (xElem twistedCubic false 0).1 =
      (a'.1.1 / (xElem twistedCubic true 0).1) * (D_R0.1 * c_R1.1 ^ 3)
    rw [hmul]
    have hDc : D_R0.1 * c_R1.1 ^ 3 ≠ 0 := by
      intro h
      rw [h, mul_zero] at hmul
      exact x1_func_ne hmul
    rw [div_mul_eq_div_div, div_mul_cancel₀ _ hDc]
  rw [vOvSec, mkNormalEX_apply, v1Sec, smulNormalEX_apply, v1UnitSec, mkNormalEX_apply, hEq,
    resRight_mul, resRight_mk, resRight_mk,
    ← (Ideal.Quotient.mk (idealYOv twistedCubic c0 c1)).map_mul, overlapInr_pow,
    mul_comm (overlapInr twistedCubic c0 c1 a_R1 ^ 5), Ideal.Quotient.eq, ← mul_sub]
  exact Ideal.mul_mem_left _ _ ratio_sub_a5_mem_idealYOv

private lemma key_blowup_identity :
    overlapInl twistedCubic c0 c1 D_R0 *
        overlapInr twistedCubic c0 c1 (yRatio twistedCubic true 0 0) =
      (overlapInl twistedCubic c0 c1 w_R0 * overlapInl twistedCubic c0 c1 u_R0) *
        overlapInl twistedCubic c0 c1 (yRatio twistedCubic false 0 0) -
      overlapInl twistedCubic c0 c1 w_R0 *
        overlapInl twistedCubic c0 c1 (xElem twistedCubic false 0) := by
  apply Subtype.ext
  apply phiField.injective
  simp only [Subalgebra.coe_mul, Subalgebra.coe_sub]
  rw [overlapInl_val, overlapInl_val, overlapInl_val, overlapInl_val, overlapInl_val,
    overlapInr_val, xElem0_val, yRatio0_val, yRatio1_val, w_R0_val, u_R0_val]
  have hmap : ∀ d u1 w u u0 x0 : FuncField 3,
      phiField (d * u1) = phiField (w * u * u0 - w * x0) ↔
        phiField d * phiField u1 =
          phiField w * phiField u * phiField u0 - phiField w * phiField x0 := by
    intros; simp only [map_mul, map_sub]
  rw [hmap, D_R0_phi, phiField_u1, phiField_w, phiField_u, phiField_u0, phiField_x0,
    mul_div_cancel₀ _ D4_ne]
  simp only [map_mul, map_sub]
  ring

private lemma coeff_T_mul (m k : ℤ) (f : LaurentPolynomial ℂ) :
    (LaurentPolynomial.T m * f).coeff k = f.coeff (k - m) := by
  induction f using LaurentPolynomial.induction_on' with
  | add a b ha hb =>
    rw [mul_add]
    change (LaurentPolynomial.T m * a).coeff k + (LaurentPolynomial.T m * b).coeff k =
      a.coeff (k - m) + b.coeff (k - m)
    rw [ha, hb]
  | C_mul_T n c =>
    rw [← mul_assoc, mul_comm (LaurentPolynomial.T m), mul_assoc, ← LaurentPolynomial.T_add,
      ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
    change Finsupp.single (m + n) c k = Finsupp.single n c (k - m)
    simp only [Finsupp.single_apply]
    have hiff : m + n = k ↔ n = k - m := by omega
    simp [hiff]

private lemma not_normalSequenceSplits_twistedCubic : ¬ NormalSequenceSplits twistedCubic := by
  rintro ⟨s, hlocal, hglue⟩
  rcases hglue c0 c1 v0Sec v1Sec vOvSec vOvSec_left vOvSec_right with ⟨w_ov, hwL, hwR⟩
  let bx0 : idealY twistedCubic false 0 :=
    ⟨xElem twistedCubic false 0, Ideal.subset_span (Or.inl rfl)⟩
  let bu0 : idealY twistedCubic false 0 :=
    ⟨yRatio twistedCubic false 0 0, Ideal.subset_span (Or.inr ⟨0, rfl⟩)⟩
  let bu1 : idealY twistedCubic true 0 :=
    ⟨yRatio twistedCubic true 0 0, Ideal.subset_span (Or.inr ⟨0, rfl⟩)⟩
  have hw_eq := normalYX_linear_comb w_ov
    (overlapInl twistedCubic c0 c1 D_R0)
    (overlapInl twistedCubic c0 c1 w_R0 * overlapInl twistedCubic c0 c1 u_R0)
    (overlapInl twistedCubic c0 c1 w_R0)
    (mapIYRight twistedCubic c0 c1 bu1)
    (mapIYLeft twistedCubic c0 c1 bu0)
    (mapIYLeft twistedCubic c0 c1 bx0)
    key_blowup_identity
  rw [hwR bu1, hwL bu0, hwL bx0] at hw_eq
  have hs0_x0 : (s c0).toFun v0Sec bx0 = 1 :=
    (localSplitting_apply (hlocal c0) v0Sec
      ⟨xElem twistedCubic false 0, Ideal.subset_span rfl⟩).trans v0Sec_x0
  rw [hs0_x0, map_one, mul_one] at hw_eq
  have hs1_v1 : (s c1).toFun v1Sec bu1 =
      Ideal.Quotient.mk (idealY twistedCubic true 0) (a_R1 ^ 5) *
        (s c1).toFun v1UnitSec bu1 :=
    normalSection_smul_apply (s c1) (a_R1 ^ 5) v1UnitSec bu1
  rw [hs1_v1] at hw_eq
  obtain ⟨g0, hg0⟩ :=
    Ideal.Quotient.mk_surjective (I := idealY twistedCubic false 0) ((s c0).toFun v0Sec bu0)
  obtain ⟨h1, hh1⟩ :=
    Ideal.Quotient.mk_surjective (I := idealY twistedCubic true 0) ((s c1).toFun v1UnitSec bu1)
  rw [← hg0, ← hh1] at hw_eq
  have hev := congr_arg evZBar hw_eq
  have hD : evZ (overlapInl twistedCubic c0 c1 D_R0) = LaurentPolynomial.T 4 := by
    rw [evZ_eq_of_poly _ D4 (by rw [overlapInl_val, D_R0_phi]), evalPoly4_D4]
  have hw : evZ (overlapInl twistedCubic c0 c1 w_R0) = LaurentPolynomial.T 3 := by
    rw [evZ_eq_of_poly _ W4 (by rw [overlapInl_val, w_R0_val, phiField_w]), evalPoly4_W4]
  have hu : evZ (overlapInl twistedCubic c0 c1 u_R0) = LaurentPolynomial.T 1 := by
    rw [evZ_eq_of_poly _ U4 (by rw [overlapInl_val, u_R0_val, phiField_u]), evalPoly4_U4]
  have ha : evZ (overlapInr twistedCubic c0 c1 a_R1) = LaurentPolynomial.T (-1) := evZ_a_R1
  have hL : evZBar (Ideal.Quotient.mk (idealYOv twistedCubic c0 c1)
        (overlapInl twistedCubic c0 c1 D_R0) *
      resRight twistedCubic c0 c1
        (Ideal.Quotient.mk (idealY twistedCubic true 0) (a_R1 ^ 5) *
          Ideal.Quotient.mk (idealY twistedCubic true 0) h1)) =
      LaurentPolynomial.T (-1) * evZ (overlapInr twistedCubic c0 c1 h1) := by
    rw [evZBar_mul, resRight_mul, resRight_mk, resRight_mk, evZBar_mul,
      evZBar_mk, evZBar_mk, evZBar_mk, overlapInr_pow, evZ_pow,
      hD, ha, LaurentPolynomial.T_pow, ← mul_assoc, ← LaurentPolynomial.T_add]
    norm_num
  have hR : evZBar (Ideal.Quotient.mk (idealYOv twistedCubic c0 c1)
        (overlapInl twistedCubic c0 c1 w_R0 * overlapInl twistedCubic c0 c1 u_R0) *
      resLeft twistedCubic c0 c1 (Ideal.Quotient.mk (idealY twistedCubic false 0) g0) -
      Ideal.Quotient.mk (idealYOv twistedCubic c0 c1) (overlapInl twistedCubic c0 c1 w_R0)) =
      LaurentPolynomial.T 4 * evZ (overlapInl twistedCubic c0 c1 g0) - LaurentPolynomial.T 3 := by
    rw [evZBar_sub, evZBar_mul, resLeft_mk, evZBar_mk, evZBar_mk, evZBar_mk,
      evZ_mul, hw, hu, ← LaurentPolynomial.T_add]
    norm_num
  rw [hL, hR] at hev
  have hc3 := congr_arg (fun f : LaurentPolynomial ℂ => f.coeff 3) hev
  change (LaurentPolynomial.T (-1) * evZ (overlapInr twistedCubic c0 c1 h1)).coeff 3 =
    (LaurentPolynomial.T 4 * evZ (overlapInl twistedCubic c0 c1 g0)).coeff 3 -
      (LaurentPolynomial.T 3 : LaurentPolynomial ℂ).coeff 3 at hc3
  have hT3 : (LaurentPolynomial.T 3 : LaurentPolynomial ℂ).coeff 3 = 1 := Finsupp.single_eq_same
  rw [coeff_T_mul, coeff_T_mul, hT3] at hc3
  have hLHS : (evZ (overlapInr twistedCubic c0 c1 h1)).coeff (3 - (-1)) = 0 :=
    evZ_R1_coeff_pos h1 4 (by omega)
  have hRHS : (evZ (overlapInl twistedCubic c0 c1 g0)).coeff (3 - 4) = 0 :=
    evZ_R0_coeff_neg g0 (3 - 4) (by omega)
  rw [hLHS, hRHS] at hc3
  norm_num at hc3

theorem disproof_body :
    ¬ (∀ (n p q : ℕ) (d : SmoothSubvarietySubbundle n p q), NormalSequenceSplits d) := by
  intro h
  exact not_normalSequenceSplits_twistedCubic (h 3 1 1 twistedCubic)

end

end MO507056Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507056.main) :=
  MO507056Disproof.disproof_body
