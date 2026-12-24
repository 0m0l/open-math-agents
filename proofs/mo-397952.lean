import OMAStatements.S_mo_397952

/-!
# Disproof of MathOverflow 397952: Non-invariance by deformation of `H¹(dlog)`

Constructs the projective cuspidal cubic `X = Proj ℂ[v³, v u², u³] ⊂ ℙ²_ℂ` over `ℂ`,
the smooth affine curve `S = Spec ℂ[s] = 𝔸¹_ℂ`, and a family of line bundles `ℒ` on
`X ×_ℂ S` given by transition function `g₀₁ = 1 + s t` on a two-open affine cover.
At `s = 0` the fiber `ℒ₀` is trivial (`c(ℒ₀) = 0`), while at `s = 1` the fiber `ℒ₁`
has `c(ℒ₁) ≠ 0` in `H¹(X, Ω¹_{X/ℂ})`, proved via a Kähler-differential evaluation
invariant `IsTrivialH1` and the algebraic obstruction `no_splitting_one_div_one_add_X`.
-/

namespace MO397952Proof

open OMA.S_mo_397952 AlgebraicGeometry CategoryTheory Limits
open scoped DirectSum

/-! ## Section 1: The projective cuspidal cubic `X_cusp = Proj cuspGraded` over `ℂ` -/

abbrev Poly2 := MvPolynomial (Fin 2) ℂ

noncomputable def gZ : Poly2 := MvPolynomial.X 0 ^ 3
noncomputable def gX : Poly2 := MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2
noncomputable def gY : Poly2 := MvPolynomial.X 1 ^ 3

lemma gZ_eq_monomial : gZ = MvPolynomial.monomial (Finsupp.single 0 3) (1 : ℂ) := by
  simp [gZ, MvPolynomial.X_pow_eq_monomial]

lemma gX_eq_monomial :
    gX = MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 2) (1 : ℂ) := by
  rw [gX, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]

lemma gY_eq_monomial : gY = MvPolynomial.monomial (Finsupp.single 1 3) (1 : ℂ) := by
  simp [gY, MvPolynomial.X_pow_eq_monomial]

lemma eq_zero_of_mem_support_C {c : ℂ} {m : Fin 2 →₀ ℕ}
    (hm : m ∈ (MvPolynomial.C c : Poly2).support) : m = 0 := by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
  by_contra h
  exact hm (if_neg (Ne.symm h))

/-- The homogeneous coordinate ring `ℂ[v³, v u², u³] ⊂ ℂ[v, u]` of the projective cuspidal cubic
`Y² Z = X³`, characterized by monomial support `3 ∣ (a + b) ∧ b ≠ 1`. -/
def CuspSubalg : Subalgebra ℂ Poly2 where
  carrier := {p : Poly2 | ∀ m ∈ p.support, 3 ∣ (m 0 + m 1) ∧ m 1 ≠ 1}
  mul_mem' {p q} hp hq m hm := by
    obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hm)
    obtain ⟨hd1, hb1⟩ := hp m1 hm1
    obtain ⟨hd2, hb2⟩ := hq m2 hm2
    simp only [Finsupp.coe_add, Pi.add_apply]
    exact ⟨by omega, by omega⟩
  add_mem' {p q} hp hq m hm := by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact hp m h
    · exact hq m h
  algebraMap_mem' c m hm := by
    have hm0 : m = 0 := eq_zero_of_mem_support_C hm
    subst hm0; simp

abbrev CuspRing : Type := CuspSubalg

noncomputable def cZ : CuspRing :=
  ⟨gZ, fun m hm => by
    rw [gZ_eq_monomial] at hm
    have hm' := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
    subst hm'; simp⟩

noncomputable def cX : CuspRing :=
  ⟨gX, fun m hm => by
    rw [gX_eq_monomial] at hm
    have hm' := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
    subst hm'; simp⟩

noncomputable def cY : CuspRing :=
  ⟨gY, fun m hm => by
    rw [gY_eq_monomial] at hm
    have hm' := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
    subst hm'; simp⟩

lemma cX_cube : cX ^ 3 = cZ * cY ^ 2 := by
  apply Subtype.ext
  change gX ^ 3 = gZ * gY ^ 2
  dsimp [gX, gY, gZ]
  ring

/-- Degree-`d` homogeneous component of `CuspRing` (total degree `3 * d` in `v, u`). -/
def cuspGraded (d : ℕ) : Submodule ℂ CuspRing where
  carrier := {p : CuspRing | ∀ m ∈ p.val.support, m 0 + m 1 = 3 * d}
  add_mem' {p q} hp hq m hm := by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact hp m h
    · exact hq m h
  zero_mem' m hm := by simp at hm
  smul_mem' c p hp m hm := by
    have hsub : (c • p.val).support ⊆ p.val.support := MvPolynomial.support_smul
    exact hp m (hsub hm)

lemma cZ_mem : cZ ∈ cuspGraded 1 := by
  intro m hm
  change m ∈ gZ.support at hm
  rw [gZ_eq_monomial] at hm
  have hm' := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
  subst hm'; simp

lemma cX_mem : cX ∈ cuspGraded 1 := by
  intro m hm
  change m ∈ gX.support at hm
  rw [gX_eq_monomial] at hm
  have hm' := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
  subst hm'; simp

lemma cY_mem : cY ∈ cuspGraded 1 := by
  intro m hm
  change m ∈ gY.support at hm
  rw [gY_eq_monomial] at hm
  have hm' := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
  subst hm'; simp

instance instGradedMonoidCusp : SetLike.GradedMonoid cuspGraded where
  one_mem m hm := by
    have hm0 : m = 0 := eq_zero_of_mem_support_C (c := (1 : ℂ)) hm
    subst hm0; simp
  mul_mem i j p q hp hq m hm := by
    obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p.val q.val hm)
    have h1 := hp m1 hm1
    have h2 := hq m2 hm2
    simp only [Finsupp.coe_add, Pi.add_apply]
    omega

lemma support_homogeneousComponent_subset (n : ℕ) (p : Poly2) :
    (MvPolynomial.homogeneousComponent n p).support ⊆ p.support := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hm
  rw [MvPolynomial.mem_support_iff]
  split_ifs at hm with h
  · exact hm
  · exact absurd rfl hm

lemma m_degree_eq (m : Fin 2 →₀ ℕ) : Finsupp.degree m = m 0 + m 1 := by
  change (m.sum fun _ a => a) = m 0 + m 1
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

noncomputable def cuspComp (d : ℕ) (p : CuspRing) : cuspGraded d :=
  ⟨⟨MvPolynomial.homogeneousComponent (3 * d) p.val, fun m hm =>
      p.property m (support_homogeneousComponent_subset (3 * d) p.val hm)⟩,
   fun m hm => by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hm
    split_ifs at hm with h
    · rwa [← m_degree_eq]
    · exact absurd rfl hm⟩

noncomputable def cuspDecompose (p : CuspRing) : ⨁ d : ℕ, cuspGraded d :=
  ∑ d ∈ Finset.range (p.val.totalDegree + 1), DirectSum.of (fun d => cuspGraded d) d (cuspComp d p)

lemma cuspComp_eq_zero_of_gt (p : CuspRing) {d : ℕ} (hd : p.val.totalDegree < d) :
    cuspComp d p = 0 := by
  apply Subtype.ext; apply Subtype.ext
  ext m
  change MvPolynomial.coeff m (MvPolynomial.homogeneousComponent (3 * d) p.val) = 0
  rw [MvPolynomial.coeff_homogeneousComponent]
  split_ifs with h
  · by_contra hne
    have hmem : m ∈ p.val.support := MvPolynomial.mem_support_iff.mpr hne
    have hle : m.sum (fun _ e => e) ≤ p.val.totalDegree := MvPolynomial.le_totalDegree hmem
    have hsum : m.sum (fun _ e => e) = m 0 + m 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    rw [m_degree_eq] at h
    omega
  · rfl

lemma cuspDecompose_left_inv (p : CuspRing) :
    DirectSum.coeAddMonoidHom cuspGraded (cuspDecompose p) = p := by
  apply Subtype.ext
  have hcoe : (DirectSum.coeAddMonoidHom cuspGraded (cuspDecompose p)).val =
      ∑ d ∈ Finset.range (p.val.totalDegree + 1),
        MvPolynomial.homogeneousComponent (3 * d) p.val := by
    simp only [cuspDecompose, map_sum, DirectSum.coeAddMonoidHom_of]
    change (∑ d ∈ Finset.range (p.val.totalDegree + 1), (cuspComp d p : CuspRing)).val = _
    rw [AddSubmonoidClass.coe_finsetSum]
    rfl
  rw [hcoe]
  ext m
  rw [MvPolynomial.coeff_sum]
  by_cases hm : m ∈ p.val.support
  · obtain ⟨⟨k, hk⟩, _⟩ := p.property m hm
    have hk_lt : k < p.val.totalDegree + 1 := by
      have hle : m.sum (fun _ e => e) ≤ p.val.totalDegree := MvPolynomial.le_totalDegree hm
      have hsum : m.sum (fun _ e => e) = m 0 + m 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      omega
    rw [Finset.sum_eq_single k]
    · rw [MvPolynomial.coeff_homogeneousComponent, m_degree_eq, if_pos hk]
    · intro d _ hdk
      rw [MvPolynomial.coeff_homogeneousComponent, m_degree_eq, if_neg (by omega)]
    · intro h; exact absurd (Finset.mem_range.mpr hk_lt) h
  · rw [MvPolynomial.notMem_support_iff.mp hm, Finset.sum_eq_zero]
    intro d _
    rw [MvPolynomial.coeff_homogeneousComponent]
    split_ifs
    · exact MvPolynomial.notMem_support_iff.mp hm
    · rfl

lemma cuspDecompose_right_inv (x : ⨁ d : ℕ, cuspGraded d) :
    cuspDecompose (DirectSum.coeAddMonoidHom cuspGraded x) = x := by
  have hadd : ∀ p q : CuspRing, cuspDecompose (p + q) = cuspDecompose p + cuspDecompose q := by
    intro p q
    let N := max (p + q).val.totalDegree (max p.val.totalDegree q.val.totalDegree) + 1
    have hsum : ∀ r : CuspRing, r.val.totalDegree < N →
        cuspDecompose r =
          ∑ d ∈ Finset.range N, DirectSum.of (fun d => cuspGraded d) d (cuspComp d r) := by
      intro r hr
      dsimp [cuspDecompose]
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro d _ hd
      rw [Finset.mem_range, not_lt] at hd
      rw [cuspComp_eq_zero_of_gt r (by omega), map_zero]
    rw [hsum (p + q) (by omega), hsum p (by omega), hsum q (by omega), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    rw [← map_add]
    congr 1
    apply Subtype.ext; apply Subtype.ext
    exact map_add (MvPolynomial.homogeneousComponent (3 * d)) p.val q.val
  have hzero : cuspDecompose 0 = 0 := by
    dsimp [cuspDecompose]
    apply Finset.sum_eq_zero
    intro d _
    have : cuspComp d 0 = 0 := by
      apply Subtype.ext; apply Subtype.ext
      exact map_zero (MvPolynomial.homogeneousComponent (3 * d))
    rw [this, map_zero]
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, hzero]
  | add a b ha hb => rw [map_add, hadd, ha, hb]
  | of d y =>
    rw [DirectSum.coeAddMonoidHom_of]
    by_cases hy : (y : CuspRing) = 0
    · have hy0 : y = 0 := Subtype.ext hy
      rw [hy, hzero, hy0, map_zero]
    · have hd_le : d < (y : CuspRing).val.totalDegree + 1 := by
        have hne : (y : CuspRing).val ≠ 0 := fun h => hy (Subtype.ext h)
        obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hne
        have hdeg := y.property m hm
        have hle := MvPolynomial.le_totalDegree hm
        have hsum : m.sum (fun _ e => e) = m 0 + m 1 := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
        omega
      dsimp [cuspDecompose]
      rw [Finset.sum_eq_single d]
      · congr 1
        apply Subtype.ext; apply Subtype.ext; ext m
        change MvPolynomial.coeff m
            (MvPolynomial.homogeneousComponent (3 * d) (y : CuspRing).val) =
          MvPolynomial.coeff m (y : CuspRing).val
        rw [MvPolynomial.coeff_homogeneousComponent, m_degree_eq]
        split_ifs with h
        · rfl
        · by_contra hne
          exact h (y.property m (MvPolynomial.mem_support_iff.mpr (Ne.symm hne)))
      · intro k _ hkd
        have h0 : cuspComp k (y : CuspRing) = 0 := by
          apply Subtype.ext; apply Subtype.ext; ext m
          change MvPolynomial.coeff m
              (MvPolynomial.homogeneousComponent (3 * k) (y : CuspRing).val) = 0
          rw [MvPolynomial.coeff_homogeneousComponent, m_degree_eq]
          split_ifs with h
          · by_contra hne
            have := y.property m (MvPolynomial.mem_support_iff.mpr hne)
            omega
          · rfl
        rw [h0, map_zero]
      · intro h; exact absurd (Finset.mem_range.mpr hd_le) h

noncomputable instance instDecompCusp : DirectSum.Decomposition cuspGraded where
  decompose' := cuspDecompose
  left_inv := cuspDecompose_left_inv
  right_inv := cuspDecompose_right_inv

noncomputable instance instGradedRingCusp : GradedRing cuspGraded where

/-- Ring hom `cuspGraded 0 ⟶ ℂ` in `CommRingCat`. -/
noncomputable def cuspZeroToC : CommRingCat.of (cuspGraded 0 : Type) ⟶ CommRingCat.of ℂ :=
  CommRingCat.ofHom
    { toFun := fun p => MvPolynomial.constantCoeff (p : CuspRing).val
      map_one' := map_one MvPolynomial.constantCoeff
      map_mul' := fun p q =>
        map_mul MvPolynomial.constantCoeff (p : CuspRing).val (q : CuspRing).val
      map_zero' := map_zero MvPolynomial.constantCoeff
      map_add' := fun p q =>
        map_add MvPolynomial.constantCoeff (p : CuspRing).val (q : CuspRing).val }

noncomputable def cToCuspZero : CommRingCat.of ℂ ⟶ CommRingCat.of (cuspGraded 0 : Type) :=
  CommRingCat.ofHom
    { toFun := fun c => ⟨algebraMap ℂ CuspRing c, fun m hm => by
        have hm0 := eq_zero_of_mem_support_C (c := c) hm
        subst hm0; simp⟩
      map_one' := by apply Subtype.ext; exact map_one (algebraMap ℂ CuspRing)
      map_mul' := fun a b => by apply Subtype.ext; exact map_mul (algebraMap ℂ CuspRing) a b
      map_zero' := by apply Subtype.ext; exact map_zero (algebraMap ℂ CuspRing)
      map_add' := fun a b => by apply Subtype.ext; exact map_add (algebraMap ℂ CuspRing) a b }

lemma cToCuspZero_comp_cuspZeroToC : cToCuspZero ≫ cuspZeroToC = 𝟙 (CommRingCat.of ℂ) := by
  ext c
  exact MvPolynomial.constantCoeff_C (σ := Fin 2) c

lemma cuspZeroToC_comp_cToCuspZero :
    cuspZeroToC ≫ cToCuspZero = 𝟙 (CommRingCat.of (cuspGraded 0 : Type)) := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro p
  apply Subtype.ext; apply Subtype.ext; ext m
  change MvPolynomial.coeff m (MvPolynomial.C (MvPolynomial.constantCoeff (p : CuspRing).val)) =
    MvPolynomial.coeff m (p : CuspRing).val
  rw [MvPolynomial.coeff_C]
  split_ifs with h
  · subst h; rfl
  · by_contra hne
    have h0 := p.property m (MvPolynomial.mem_support_iff.mpr (Ne.symm hne))
    apply h; ext i; fin_cases i <;> simp <;> omega

lemma monomial_eq_cZ_cX_cY (m : Fin 2 →₀ ℕ) (eZ eX eY : ℕ)
    (ha : 3 * eZ + eX = m 0) (hb : 2 * eX + 3 * eY = m 1) (c : ℂ) :
    MvPolynomial.monomial m c = MvPolynomial.C c * gZ ^ eZ * gX ^ eX * gY ^ eY := by
  have hm : m = eZ • Finsupp.single (0 : Fin 2) 3 +
      eX • (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 2) +
      eY • Finsupp.single (1 : Fin 2) 3 := by
    ext i
    fin_cases i <;> simp <;> omega
  rw [gZ_eq_monomial, gX_eq_monomial, gY_eq_monomial, MvPolynomial.monomial_pow,
    MvPolynomial.monomial_pow, MvPolynomial.monomial_pow, MvPolynomial.C_mul_monomial,
    MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, one_pow, one_pow, one_pow,
    mul_one, mul_one, mul_one, ← hm]

lemma cuspRing_monomial_mem_adjoin (m : Fin 2 →₀ ℕ) (hd : 3 ∣ (m 0 + m 1)) (hb : m 1 ≠ 1)
    (c : ℂ) :
    (⟨MvPolynomial.monomial m c, fun n hn => by
      have hnm := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hn)
      subst hnm; exact ⟨hd, hb⟩⟩ : CuspRing) ∈
      Algebra.adjoin (cuspGraded 0) ({cZ, cX, cY} : Set CuspRing) := by
  have hc_mem : (algebraMap ℂ CuspRing c) ∈
      Algebra.adjoin (cuspGraded 0) ({cZ, cX, cY} : Set CuspRing) := by
    have h0 : algebraMap ℂ CuspRing c =
        algebraMap (cuspGraded 0) CuspRing (cToCuspZero.hom c) := rfl
    rw [h0]
    exact Subalgebra.algebraMap_mem _ _
  have hZ : cZ ∈ Algebra.adjoin (cuspGraded 0) ({cZ, cX, cY} : Set CuspRing) :=
    Algebra.subset_adjoin (by simp)
  have hX : cX ∈ Algebra.adjoin (cuspGraded 0) ({cZ, cX, cY} : Set CuspRing) :=
    Algebra.subset_adjoin (by simp)
  have hY : cY ∈ Algebra.adjoin (cuspGraded 0) ({cZ, cX, cY} : Set CuspRing) :=
    Algebra.subset_adjoin (by simp)
  have hmon : ∀ a b : ℕ, 3 ∣ (a + b) → b ≠ 1 →
      ∃ eZ eX eY : ℕ, 3 * eZ + eX = a ∧ 2 * eX + 3 * eY = b := by
    intro a b h3 hne1
    have hmod : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · exact ⟨a / 3, 0, b / 3, by omega, by omega⟩
    · exact ⟨(a - 2) / 3, 2, (b - 4) / 3, by omega, by omega⟩
    · exact ⟨(a - 1) / 3, 1, b / 3, by omega, by omega⟩
  obtain ⟨eZ, eX, eY, ha, hb'⟩ := hmon (m 0) (m 1) hd hb
  have heq : (⟨MvPolynomial.monomial m c, fun n hn => by
      have hnm := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hn)
      subst hnm; exact ⟨hd, hb⟩⟩ : CuspRing) =
      algebraMap ℂ CuspRing c * cZ ^ eZ * cX ^ eX * cY ^ eY := by
    apply Subtype.ext
    exact monomial_eq_cZ_cX_cY m eZ eX eY ha hb' c
  rw [heq]
  exact mul_mem (mul_mem (mul_mem hc_mem (pow_mem hZ _)) (pow_mem hX _)) (pow_mem hY _)

noncomputable def cuspMonomial (p : CuspRing) (m : Fin 2 →₀ ℕ) : CuspRing :=
  ⟨MvPolynomial.monomial m (MvPolynomial.coeff m p.val), fun n hn => by
    have hnm : n = m := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hn)
    have hne : MvPolynomial.coeff m p.val ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hn
      simp at hn
    rw [hnm]
    exact p.property m (MvPolynomial.mem_support_iff.mpr hne)⟩

lemma cuspRing_as_sum (p : CuspRing) : p = ∑ m ∈ p.val.support, cuspMonomial p m := by
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum]
  exact MvPolynomial.as_sum p.val

instance instFiniteTypeCusp : Algebra.FiniteType (cuspGraded 0) CuspRing := by
  refine ⟨⟨{cZ, cX, cY}, ?_⟩⟩
  rw [eq_top_iff]
  intro p _
  rw [cuspRing_as_sum p]
  refine Subalgebra.sum_mem _ (fun m hm => ?_)
  obtain ⟨hd, hb⟩ := p.property m hm
  have hmem := cuspRing_monomial_mem_adjoin m hd hb (MvPolynomial.coeff m p.val)
  simpa [cuspMonomial] using hmem

/-- The projective cuspidal cubic `X_cusp = Proj cuspGraded` over `Spec ℂ`. -/
noncomputable abbrev Xcusp : Scheme.{0} := Proj cuspGraded

noncomputable def fXcusp : Xcusp ⟶ Spec (CommRingCat.of ℂ) :=
  Proj.toSpecZero cuspGraded ≫ Spec.map cToCuspZero

instance instIsProperFXcusp : IsProper fXcusp := by
  dsimp [fXcusp]
  have : IsIso (Spec.map cToCuspZero) := by
    refine ⟨⟨Spec.map cuspZeroToC, ?_, ?_⟩⟩
    · rw [← Spec.map_comp, cuspZeroToC_comp_cToCuspZero, Spec.map_id]
    · rw [← Spec.map_comp, cToCuspZero_comp_cuspZeroToC, Spec.map_id]
  exact inferInstance

lemma cZ_ne_zero : cZ ≠ 0 := by
  intro h
  have := congrArg (fun p : CuspRing => MvPolynomial.coeff (Finsupp.single 0 3) p.val) h
  simp [cZ, gZ_eq_monomial] at this

lemma cY_ne_zero : cY ≠ 0 := by
  intro h
  have := congrArg (fun p : CuspRing => MvPolynomial.coeff (Finsupp.single 1 3) p.val) h
  simp [cY, gY_eq_monomial] at this

lemma away_isDomain {f : CuspRing} (hf : f ≠ 0) :
    IsDomain (HomogeneousLocalization.Away cuspGraded f) := by
  have hnt : Nontrivial (HomogeneousLocalization.Away cuspGraded f) := by
    refine ⟨⟨1, 0, fun h => ?_⟩⟩
    have hval := congrArg HomogeneousLocalization.val h
    rw [HomogeneousLocalization.val_one, HomogeneousLocalization.val_zero,
      ← Localization.mk_one, ← Localization.mk_zero (1 : Submonoid.powers f),
      Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hval
    rcases hval with ⟨⟨_, k, rfl⟩, hk⟩
    exact pow_ne_zero k hf (by simpa using hk)
  have hnz : NoZeroDivisors (HomogeneousLocalization.Away cuspGraded f) := by
    refine ⟨fun {a b} hab => ?_⟩
    have hv := congrArg HomogeneousLocalization.val hab
    rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_zero] at hv
    have : IsDomain (Localization.Away f) :=
      IsLocalization.isDomain_localization
        (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hf))
    rcases mul_eq_zero.mp hv with ha | hb
    · left; exact HomogeneousLocalization.val_injective _
        (ha.trans HomogeneousLocalization.val_zero.symm)
    · right; exact HomogeneousLocalization.val_injective _
        (hb.trans HomogeneousLocalization.val_zero.symm)
  exact NoZeroDivisors.to_isDomain _

lemma decompose_zero_eq_cuspComp (p : CuspRing) :
    DirectSum.decompose cuspGraded p 0 = cuspComp 0 p := by
  change cuspDecompose p 0 = cuspComp 0 p
  dsimp [cuspDecompose]
  rw [DirectSum.sum_apply, Finset.sum_eq_single 0]
  · exact DirectSum.of_eq_same _ _
  · intro d _ hd0
    exact DirectSum.of_eq_of_ne _ _ _ hd0.symm
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h

lemma basicOpen_cZ_sup_cY :
    Proj.basicOpen cuspGraded cZ ⊔ Proj.basicOpen cuspGraded cY = ⊤ := by
  apply TopologicalSpace.Opens.ext
  ext x
  simp only [TopologicalSpace.Opens.coe_sup, TopologicalSpace.Opens.coe_top, Set.mem_union,
    Set.mem_univ, iff_true]
  by_contra h
  push Not at h
  have hZ : cZ ∈ x.asHomogeneousIdeal := by
    by_contra hnot; exact h.1 ((Proj.mem_basicOpen cuspGraded cZ x).mpr hnot)
  have hY : cY ∈ x.asHomogeneousIdeal := by
    by_contra hnot; exact h.2 ((Proj.mem_basicOpen cuspGraded cY x).mpr hnot)
  have hX3 : cX ^ 3 ∈ x.asHomogeneousIdeal := by
    rw [cX_cube]
    exact x.asHomogeneousIdeal.toIdeal.mul_mem_right _ hZ
  have hX : cX ∈ x.asHomogeneousIdeal := x.isPrime.mem_of_pow_mem 3 hX3
  have hirr : HomogeneousIdeal.irrelevant cuspGraded ≤ x.asHomogeneousIdeal := by
    intro p hp
    have hcoeff0 : MvPolynomial.coeff 0 p.val = 0 := by
      have h0 : DirectSum.decompose cuspGraded p 0 = 0 := by
        have := (HomogeneousIdeal.mem_irrelevant_iff cuspGraded p).mp hp
        exact Subtype.ext this
      rw [decompose_zero_eq_cuspComp] at h0
      have h1 : (cuspComp 0 p : CuspRing) = 0 := congrArg Subtype.val h0
      have h2 := congrArg (fun r : CuspRing => MvPolynomial.coeff 0 r.val) h1
      change MvPolynomial.coeff 0 (MvPolynomial.homogeneousComponent 0 p.val) = 0 at h2
      rwa [MvPolynomial.coeff_homogeneousComponent, m_degree_eq, if_pos (by simp)] at h2
    have hspan : Ideal.span ({cZ, cX, cY} : Set CuspRing) ≤ x.asHomogeneousIdeal.toIdeal := by
      rw [Ideal.span_le]
      intro r hr
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl | rfl <;> assumption
    apply hspan
    rw [cuspRing_as_sum p]
    refine Ideal.sum_mem _ (fun m hm => ?_)
    have hm_ne0 : m ≠ 0 := by
      intro h0; subst h0
      exact (MvPolynomial.mem_support_iff.mp hm) hcoeff0
    obtain ⟨hd, hb⟩ := p.property m hm
    have hpos : 0 < m 0 + m 1 := by
      by_contra hle; apply hm_ne0; ext i; fin_cases i <;> simp <;> omega
    have hmod : m 1 % 3 = 0 ∨ m 1 % 3 = 1 ∨ m 1 % 3 = 2 := by omega
    have hex : ∃ eZ eX eY : ℕ, 3 * eZ + eX = m 0 ∧ 2 * eX + 3 * eY = m 1 ∧
        0 < eZ + eX + eY := by
      rcases hmod with h0 | h1 | h2
      · exact ⟨m 0 / 3, 0, m 1 / 3, by omega, by omega, by omega⟩
      · exact ⟨(m 0 - 2) / 3, 2, (m 1 - 4) / 3, by omega, by omega, by omega⟩
      · exact ⟨(m 0 - 1) / 3, 1, m 1 / 3, by omega, by omega, by omega⟩
    obtain ⟨eZ, eX, eY, ha, hb', hsum_pos⟩ := hex
    have heq : cuspMonomial p m =
        algebraMap ℂ CuspRing (MvPolynomial.coeff m p.val) * cZ ^ eZ * cX ^ eX * cY ^ eY := by
      apply Subtype.ext
      exact monomial_eq_cZ_cX_cY m eZ eX eY ha hb' (MvPolynomial.coeff m p.val)
    rw [heq]
    by_cases h1 : 0 < eZ
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : eZ ≠ 0)
      rw [pow_succ]
      have : algebraMap ℂ CuspRing (MvPolynomial.coeff m p.val) *
            (cZ ^ k * cZ) * cX ^ eX * cY ^ eY =
          (algebraMap ℂ CuspRing (MvPolynomial.coeff m p.val) *
            cZ ^ k * cX ^ eX * cY ^ eY) * cZ := by ring
      rw [this]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · by_cases h2 : 0 < eX
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : eX ≠ 0)
        rw [pow_succ]
        have : algebraMap ℂ CuspRing (MvPolynomial.coeff m p.val) *
              cZ ^ eZ * (cX ^ k * cX) * cY ^ eY =
            (algebraMap ℂ CuspRing (MvPolynomial.coeff m p.val) *
              cZ ^ eZ * cX ^ k * cY ^ eY) * cX := by ring
        rw [this]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : eY ≠ 0)
        rw [pow_succ]
        have : algebraMap ℂ CuspRing (MvPolynomial.coeff m p.val) *
              cZ ^ eZ * cX ^ eX * (cY ^ k * cY) =
            (algebraMap ℂ CuspRing (MvPolynomial.coeff m p.val) *
              cZ ^ eZ * cX ^ eX * cY ^ k) * cY := by ring
        rw [this]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  exact x.not_irrelevant_le hirr

lemma isIntegral_Xcusp : IsIntegral Xcusp := by
  have hDZ : IsDomain (HomogeneousLocalization.Away cuspGraded cZ) := away_isDomain cZ_ne_zero
  have hDY : IsDomain (HomogeneousLocalization.Away cuspGraded cY) := away_isDomain cY_ne_zero
  have hIZ : IsIntegral (Proj.basicOpen cuspGraded cZ).toScheme :=
    IsIntegral.of_isIso (Proj.basicOpenIsoSpec cuspGraded cZ cZ_mem Nat.one_pos).inv
  have hIY : IsIntegral (Proj.basicOpen cuspGraded cY).toScheme :=
    IsIntegral.of_isIso (Proj.basicOpenIsoSpec cuspGraded cY cY_mem Nat.one_pos).inv
  have hred : AlgebraicGeometry.IsReduced Xcusp := by
    refine ⟨fun U => ⟨fun s hs => ?_⟩⟩
    have hcov : (U ⊓ Proj.basicOpen cuspGraded cZ) ⊔ (U ⊓ Proj.basicOpen cuspGraded cY) = U := by
      rw [← inf_sup_left, basicOpen_cZ_sup_cY, inf_top_eq]
    have hsub_red : ∀ (V : Xcusp.Opens) [IsIntegral V.toScheme],
        Xcusp.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op s = 0 := by
      intro V hIV
      have hmap_iso : IsIso (V.ι.app (U ⊓ V)) :=
        V.ι.isIso_app (U ⊓ V) (by rw [V.opensRange_ι]; exact inf_le_right)
      have hsW : IsNilpotent ((V.ι.app (U ⊓ V)) (Xcusp.presheaf.map
          (homOfLE (inf_le_left : U ⊓ V ≤ U)).op s)) :=
        (hs.map (Xcusp.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom).map
          (V.ι.app (U ⊓ V)).hom
      have h0W : (V.ι.app (U ⊓ V)) (Xcusp.presheaf.map
          (homOfLE (inf_le_left : U ⊓ V ≤ U)).op s) = 0 :=
        IsReduced.eq_zero _ hsW
      exact (ConcreteCategory.bijective_of_isIso (V.ι.app (U ⊓ V))).1
        (h0W.trans (map_zero _).symm)
    have hZ0 := hsub_red (Proj.basicOpen cuspGraded cZ)
    have hY0 := hsub_red (Proj.basicOpen cuspGraded cY)
    apply TopCat.Sheaf.eq_of_locally_eq₂ Xcusp.sheaf
      (homOfLE (inf_le_left : U ⊓ Proj.basicOpen cuspGraded cZ ≤ U))
      (homOfLE (inf_le_left : U ⊓ Proj.basicOpen cuspGraded cY ≤ U))
      hcov.ge
    · exact hZ0.trans (map_zero _).symm
    · exact hY0.trans (map_zero _).symm
  have hgen : ∃ x0 : Xcusp, x0 ∈ Proj.basicOpen cuspGraded cZ ∧
      x0 ∈ Proj.basicOpen cuspGraded cY := by
    let p0 : Xcusp :=
      { asHomogeneousIdeal := ⊥
        isPrime := Ideal.isPrime_bot
        not_irrelevant_le := fun h => cZ_ne_zero (h (by
          rw [HomogeneousIdeal.mem_irrelevant_iff]
          change (DirectSum.decompose cuspGraded cZ 0 : CuspRing) = 0
          rw [decompose_zero_eq_cuspComp]
          apply Subtype.ext; ext m
          change MvPolynomial.coeff m (MvPolynomial.homogeneousComponent 0 cZ.val) = 0
          rw [MvPolynomial.coeff_homogeneousComponent, m_degree_eq]
          split_ifs with h0
          · by_contra hne
            have := cZ_mem m (MvPolynomial.mem_support_iff.mpr hne)
            omega
          · rfl)) }
    refine ⟨p0, ?_, ?_⟩
    · exact (Proj.mem_basicOpen cuspGraded cZ p0).mpr cZ_ne_zero
    · exact (Proj.mem_basicOpen cuspGraded cY p0).mpr cY_ne_zero
  have hirr : IrreducibleSpace Xcusp := by
    refine { toNonempty := ⟨hgen.choose⟩, isPreirreducible_univ := ?_ }
    rw [isPreirreducible_iff_isClosed_union_isClosed]
    intro Z₁ Z₂ hZ₁ hZ₂ hunion
    have hU : ∀ (U : Xcusp.Opens), IrreducibleSpace U →
        (U : Set Xcusp) ⊆ Z₁ ∨ (U : Set Xcusp) ⊆ Z₂ := by
      intro U hIU
      have hpre := hIU.isPreirreducible_univ
      rw [isPreirreducible_iff_isClosed_union_isClosed] at hpre
      have h1 : IsClosed ((Subtype.val : U → Xcusp) ⁻¹' Z₁) :=
        hZ₁.preimage continuous_subtype_val
      have h2 : IsClosed ((Subtype.val : U → Xcusp) ⁻¹' Z₂) :=
        hZ₂.preimage continuous_subtype_val
      have hu : Set.univ ⊆
          (Subtype.val : U → Xcusp) ⁻¹' Z₁ ∪ (Subtype.val : U → Xcusp) ⁻¹' Z₂ := by
        intro u _; exact hunion (Set.mem_univ (u : Xcusp))
      rcases hpre _ _ h1 h2 hu with hsub | hsub
      · left; intro x hx; exact hsub (Set.mem_univ ⟨x, hx⟩)
      · right; intro x hx; exact hsub (Set.mem_univ ⟨x, hx⟩)
    have hUZ : IrreducibleSpace (Proj.basicOpen cuspGraded cZ) :=
      show IrreducibleSpace (Proj.basicOpen cuspGraded cZ).toScheme from inferInstance
    have hUY : IrreducibleSpace (Proj.basicOpen cuspGraded cY) :=
      show IrreducibleSpace (Proj.basicOpen cuspGraded cY).toScheme from inferInstance
    have hcov : (Proj.basicOpen cuspGraded cZ : Set Xcusp) ∪
        (Proj.basicOpen cuspGraded cY : Set Xcusp) = Set.univ :=
      congrArg (fun o : Xcusp.Opens => (o : Set Xcusp)) basicOpen_cZ_sup_cY
    have hdZ : Dense ((Proj.basicOpen cuspGraded cZ ⊓
        Proj.basicOpen cuspGraded cY : Xcusp.Opens) : Set Xcusp) := by
      have hclZ : (Proj.basicOpen cuspGraded cZ : Set Xcusp) ⊆
          closure ((Proj.basicOpen cuspGraded cZ ⊓
            Proj.basicOpen cuspGraded cY : Xcusp.Opens) : Set Xcusp) := by
        intro x hx; rw [mem_closure_iff]; intro V hVo hxV
        obtain ⟨⟨y, hyZ⟩, _, hyV, hyY⟩ := hUZ.isPreirreducible_univ _ _
          (hVo.preimage continuous_subtype_val)
          ((Proj.basicOpen cuspGraded cY).isOpen.preimage continuous_subtype_val)
          ⟨⟨x, hx⟩, trivial, hxV⟩
          ⟨⟨hgen.choose, hgen.choose_spec.1⟩, trivial, hgen.choose_spec.2⟩
        exact ⟨y, hyV, hyZ, hyY⟩
      have hclY : (Proj.basicOpen cuspGraded cY : Set Xcusp) ⊆
          closure ((Proj.basicOpen cuspGraded cZ ⊓
            Proj.basicOpen cuspGraded cY : Xcusp.Opens) : Set Xcusp) := by
        intro x hx; rw [mem_closure_iff]; intro V hVo hxV
        obtain ⟨⟨y, hyY⟩, _, hyV, hyZ⟩ := hUY.isPreirreducible_univ _ _
          (hVo.preimage continuous_subtype_val)
          ((Proj.basicOpen cuspGraded cZ).isOpen.preimage continuous_subtype_val)
          ⟨⟨x, hx⟩, trivial, hxV⟩
          ⟨⟨hgen.choose, hgen.choose_spec.2⟩, trivial, hgen.choose_spec.1⟩
        exact ⟨y, hyV, hyZ, hyY⟩
      intro x
      have hx : x ∈ (Proj.basicOpen cuspGraded cZ : Set Xcusp) ∪
          (Proj.basicOpen cuspGraded cY : Set Xcusp) := by rw [hcov]; trivial
      rcases hx with h | h <;> [exact hclZ h; exact hclY h]
    rcases hU _ hUZ with h1Z | h2Z <;> rcases hU _ hUY with h1Y | h2Y
    · left; rw [← hcov]; exact Set.union_subset h1Z h1Y
    · left; intro x _
      exact (closure_minimal (Set.inter_subset_left.trans h1Z) hZ₁) (hdZ x)
    · right; intro x _
      exact (closure_minimal (Set.inter_subset_left.trans h2Z) hZ₂) (hdZ x)
    · right; rw [← hcov]; exact Set.union_subset h2Z h2Y
  exact isIntegral_of_irreducibleSpace_of_isReduced Xcusp

/-! ## Section 2: The smooth affine curve `S = Spec ℂ[s]` and points `s₀ = 0`, `s₁ = 1` -/

noncomputable abbrev Scurve : Scheme.{0} := Spec (CommRingCat.of (Polynomial ℂ))

noncomputable def fScurve : Scurve ⟶ Spec (CommRingCat.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))

instance instSmooth1FScurve : SmoothOfRelativeDimension 1 fScurve := by
  have hstd : Algebra.IsStandardSmoothOfRelativeDimension 1 ℂ (Polynomial ℂ) := by
    let P0 : Algebra.SubmersivePresentation ℂ (MvPolynomial (Fin 1) ℂ) (Fin 1) PEmpty.{1} :=
      { toGenerators := Algebra.Generators.mvPolynomial ℂ (Fin 1)
        relation := PEmpty.elim
        span_range_relation_eq_ker := by
          rw [Set.range_eq_empty, Ideal.span_empty, Algebra.Generators.ker_eq_ker_aeval_val]
          ext p
          rw [Ideal.mem_bot, RingHom.mem_ker]
          dsimp [Algebra.Generators.mvPolynomial]
          have hbind : (MvPolynomial.bind₁ (MvPolynomial.X : Fin 1 → MvPolynomial (Fin 1) ℂ)) p =
              p := by
            rw [MvPolynomial.bind₁_X_left, AlgHom.id_apply]
          rw [hbind]
        map := PEmpty.elim
        map_inj := fun (a : PEmpty.{1}) => PEmpty.elim a
        jacobian_isUnit := by
          rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_isEmpty,
            map_one]
          exact isUnit_one }
    let P : Algebra.SubmersivePresentation ℂ (Polynomial ℂ) (Fin 1) PEmpty.{1} :=
      P0.ofAlgEquiv (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1))
    exact P.isStandardSmoothOfRelativeDimension (by
      show Nat.card (Fin 1) - Nat.card PEmpty.{1} = 1
      simp)
  have hloc : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)
      (algebraMap ℂ (Polynomial ℂ)) := by
    refine ⟨{1}, Ideal.span_singleton_one, fun t ht => ?_⟩
    rcases Set.mem_singleton_iff.mp ht with rfl
    let e : Polynomial ℂ ≃+* Localization.Away (1 : Polynomial ℂ) :=
      (IsLocalization.atUnits (Polynomial ℂ) (Submonoid.powers (1 : Polynomial ℂ))
        (S := Localization.Away (1 : Polynomial ℂ))
        (fun x hx => by rcases hx with ⟨k, rfl⟩; simp)).toRingEquiv
    have heq : (algebraMap (Polynomial ℂ) (Localization.Away (1 : Polynomial ℂ))).comp
        (algebraMap ℂ (Polynomial ℂ)) = e.toRingHom.comp (algebraMap ℂ (Polynomial ℂ)) := rfl
    rw [heq]
    exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.left _ e (by
      rw [RingHom.IsStandardSmoothOfRelativeDimension]
      convert hstd
      exact Algebra.algebra_ext _ _ (fun _ => rfl))
  exact (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr hloc

noncomputable def ptS (c : ℂ) : Spec (CommRingCat.of ℂ) ⟶ Scurve :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom c))

lemma ptS_comp (c : ℂ) : ptS c ≫ fScurve = 𝟙 _ := by
  dsimp [ptS, fScurve]
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have h : (Polynomial.evalRingHom c).comp Polynomial.C = RingHom.id ℂ := by
    ext x; simp
  change Spec.map (CommRingCat.ofHom ((Polynomial.evalRingHom c).comp Polynomial.C)) = _
  rw [h, CommRingCat.ofHom_id, Spec.map_id]

/-! ## Section 3: Rational function derivative, `CuspVanishing`, `RegularAt`, and obstruction -/

/-- The `ℂ`-derivation `d/dt : RatFunc ℂ → RatFunc ℂ`. -/
noncomputable def ratDerivFun (f : RatFunc ℂ) : RatFunc ℂ :=
  (algebraMap (Polynomial ℂ) (RatFunc ℂ) f.num.derivative *
      algebraMap (Polynomial ℂ) (RatFunc ℂ) f.denom -
    algebraMap (Polynomial ℂ) (RatFunc ℂ) f.num *
      algebraMap (Polynomial ℂ) (RatFunc ℂ) f.denom.derivative) /
    (algebraMap (Polynomial ℂ) (RatFunc ℂ) f.denom) ^ 2

lemma ratDerivFun_div (p q : Polynomial ℂ) (hq : q ≠ 0) :
    ratDerivFun (algebraMap (Polynomial ℂ) (RatFunc ℂ) p /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) q) =
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) p.derivative *
          algebraMap (Polynomial ℂ) (RatFunc ℂ) q -
        algebraMap (Polynomial ℂ) (RatFunc ℂ) p *
          algebraMap (Polynomial ℂ) (RatFunc ℂ) q.derivative) /
        (algebraMap (Polynomial ℂ) (RatFunc ℂ) q) ^ 2 := by
  set f := algebraMap (Polynomial ℂ) (RatFunc ℂ) p / algebraMap (Polynomial ℂ) (RatFunc ℂ) q
  have hq0 : algebraMap (Polynomial ℂ) (RatFunc ℂ) q ≠ 0 := by
    intro h
    exact hq (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ) (h.trans (map_zero _).symm))
  have hd0 : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hd0' : algebraMap (Polynomial ℂ) (RatFunc ℂ) f.denom ≠ 0 := by
    intro h
    exact hd0 (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ) (h.trans (map_zero _).symm))
  have heq : f.num * q = p * f.denom := by
    apply IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)
    rw [map_mul, map_mul]
    have hnd := RatFunc.num_div_denom f
    dsimp only [f] at hnd
    exact (div_eq_div_iff hd0' hq0).mp hnd
  have hder := congrArg Polynomial.derivative heq
  simp only [Polynomial.derivative_mul] at hder
  have hder' := congrArg (algebraMap (Polynomial ℂ) (RatFunc ℂ)) hder
  simp only [map_add, map_mul] at hder'
  have heq' := congrArg (algebraMap (Polynomial ℂ) (RatFunc ℂ)) heq
  simp only [map_mul] at heq'
  dsimp only [ratDerivFun]
  rw [div_eq_div_iff (pow_ne_zero 2 hd0') (pow_ne_zero 2 hq0)]
  linear_combination
    algebraMap (Polynomial ℂ) (RatFunc ℂ) f.denom *
      algebraMap (Polynomial ℂ) (RatFunc ℂ) q * hder' -
    (algebraMap (Polynomial ℂ) (RatFunc ℂ) f.denom.derivative *
        algebraMap (Polynomial ℂ) (RatFunc ℂ) q +
      algebraMap (Polynomial ℂ) (RatFunc ℂ) f.denom *
        algebraMap (Polynomial ℂ) (RatFunc ℂ) q.derivative) * heq'

lemma ratDerivFun_poly (p : Polynomial ℂ) :
    ratDerivFun (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) p.derivative := by
  have h := ratDerivFun_div p 1 one_ne_zero
  simp only [map_one, div_one, Polynomial.derivative_one, map_zero, mul_one, mul_zero, sub_zero,
    one_pow] at h
  exact h

lemma field_add_frac {K : Type*} [Field K] (a b c d : K) (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = (a * d + c * b) / (b * d) := by
  field_simp [hb, hd]

lemma field_add_deriv_eq {K : Type*} [Field K] (a b c d a' b' c' d' : K)
    (hb : b ≠ 0) (hd : d ≠ 0) :
    ((a' * d + a * d' + (c' * b + c * b')) * (b * d) -
        (a * d + c * b) * (b' * d + b * d')) / (b * d) ^ 2 =
      (a' * b - a * b') / b ^ 2 + (c' * d - c * d') / d ^ 2 := by
  field_simp [hb, hd]
  ring

lemma field_mul_deriv_eq {K : Type*} [Field K] (a b c d a' b' c' d' : K)
    (hb : b ≠ 0) (hd : d ≠ 0) :
    ((a' * c + a * c') * (b * d) - (a * c) * (b' * d + b * d')) / (b * d) ^ 2 =
      (a / b) * ((c' * d - c * d') / d ^ 2) + (c / d) * ((a' * b - a * b') / b ^ 2) := by
  field_simp [hb, hd]
  ring

lemma field_splitting_eq {K : Type*} [Field K] (x q p' f1 : K) (d : ℕ)
    (hq : q ≠ 0) (h1x : 1 + x ≠ 0)
    (heq : 1 / (1 + x) = (x * p') / q - f1) :
    (x ^ (d + 2) - x ^ (d + 2) * (-f1)) * (q * (1 + x)) =
      x ^ (d + 3) * (q + p' * (1 + x)) := by
  have h1 : f1 = (x * p') / q - 1 / (1 + x) := by linear_combination heq
  rw [h1]
  have hpow : x ^ (d + 3) = x ^ (d + 2) * x := pow_succ x (d + 2)
  rw [hpow]
  field_simp [hq, h1x]
  ring

noncomputable def ratDeriv : Derivation ℂ (RatFunc ℂ) (RatFunc ℂ) where
  toFun := ratDerivFun
  map_add' f g := by
    set pf := f.num; set qf := f.denom
    set pg := g.num; set qg := g.denom
    have hf : algebraMap (Polynomial ℂ) (RatFunc ℂ) pf /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) qf = f := RatFunc.num_div_denom f
    have hg : algebraMap (Polynomial ℂ) (RatFunc ℂ) pg /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) qg = g := RatFunc.num_div_denom g
    have hdf : qf ≠ 0 := RatFunc.denom_ne_zero f
    have hdg : qg ≠ 0 := RatFunc.denom_ne_zero g
    have hdf' : algebraMap (Polynomial ℂ) (RatFunc ℂ) qf ≠ 0 := by
      intro h; exact hdf (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
    have hdg' : algebraMap (Polynomial ℂ) (RatFunc ℂ) qg ≠ 0 := by
      intro h; exact hdg (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
    have hsum : f + g = algebraMap (Polynomial ℂ) (RatFunc ℂ) (pf * qg + pg * qf) /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (qf * qg) := by
      rw [← hf, ← hg, map_add, map_mul, map_mul, map_mul]
      exact field_add_frac _ _ _ _ hdf' hdg'
    rw [hsum, ratDerivFun_div _ _ (mul_ne_zero hdf hdg), ← hf, ← hg,
      ratDerivFun_div _ _ hdf, ratDerivFun_div _ _ hdg]
    simp only [Polynomial.derivative_mul, map_add, map_mul]
    exact field_add_deriv_eq _ _ _ _ _ _ _ _ hdf' hdg'
  map_smul' c f := by
    set pf := f.num; set qf := f.denom
    have hf : algebraMap (Polynomial ℂ) (RatFunc ℂ) pf /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) qf = f := RatFunc.num_div_denom f
    have hdf : qf ≠ 0 := RatFunc.denom_ne_zero f
    have hsm : c • f = algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c * pf) /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) qf := by
      rw [Algebra.smul_def, ← hf, map_mul, mul_div_assoc]
      rfl
    rw [hsm, ratDerivFun_div _ _ hdf, ← hf, ratDerivFun_div _ _ hdf]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add, map_mul,
      Algebra.smul_def]
    change _ = algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c) * _
    rw [← mul_div_assoc, mul_sub, mul_assoc, mul_assoc]
  map_one_eq_zero' := by
    have h := ratDerivFun_poly 1
    simpa [map_one, Polynomial.derivative_one] using h
  leibniz' f g := by
    set pf := f.num; set qf := f.denom
    set pg := g.num; set qg := g.denom
    have hf : algebraMap (Polynomial ℂ) (RatFunc ℂ) pf /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) qf = f := RatFunc.num_div_denom f
    have hg : algebraMap (Polynomial ℂ) (RatFunc ℂ) pg /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) qg = g := RatFunc.num_div_denom g
    have hdf : qf ≠ 0 := RatFunc.denom_ne_zero f
    have hdg : qg ≠ 0 := RatFunc.denom_ne_zero g
    have hdf' : algebraMap (Polynomial ℂ) (RatFunc ℂ) qf ≠ 0 := by
      intro h; exact hdf (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
    have hdg' : algebraMap (Polynomial ℂ) (RatFunc ℂ) qg ≠ 0 := by
      intro h; exact hdg (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
    have hmul : f * g = algebraMap (Polynomial ℂ) (RatFunc ℂ) (pf * pg) /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (qf * qg) := by
      rw [← hf, ← hg, map_mul, map_mul, div_mul_div_comm]
    change ratDerivFun (f * g) = f • ratDerivFun g + g • ratDerivFun f
    rw [hmul, ratDerivFun_div _ _ (mul_ne_zero hdf hdg), ← hf, ← hg,
      ratDerivFun_div _ _ hdf, ratDerivFun_div _ _ hdg]
    simp only [Polynomial.derivative_mul, map_add, map_mul, smul_eq_mul]
    exact field_mul_deriv_eq _ _ _ _ _ _ _ _ hdf' hdg'

/-- The field automorphism `t ↦ t⁻¹` on `RatFunc ℂ`. -/
noncomputable def invRatFuncHom : RatFunc ℂ →+* RatFunc ℂ :=
  IsLocalization.lift (M := nonZeroDivisors (Polynomial ℂ))
    (g := Polynomial.eval₂RingHom (algebraMap ℂ (RatFunc ℂ)) (RatFunc.X⁻¹))
    (by
      intro q
      have hq : (q : Polynomial ℂ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp q.property
      apply isUnit_iff_ne_zero.mpr
      intro h0
      set qp : Polynomial ℂ := q.val
      let d := qp.natDegree
      let qrev : Polynomial ℂ := ∑ i ∈ Finset.range (d + 1),
        Polynomial.monomial (d - i) (qp.coeff i)
      have hXne : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
      have hmul : algebraMap (Polynomial ℂ) (RatFunc ℂ) qrev =
          (RatFunc.X : RatFunc ℂ) ^ d *
            Polynomial.eval₂RingHom (algebraMap ℂ (RatFunc ℂ)) (RatFunc.X⁻¹) qp := by
        dsimp only [qrev]
        rw [map_sum]
        have hqp : Polynomial.eval₂RingHom (algebraMap ℂ (RatFunc ℂ)) (RatFunc.X⁻¹) qp =
            ∑ i ∈ Finset.range (d + 1),
              Polynomial.eval₂RingHom (algebraMap ℂ (RatFunc ℂ)) (RatFunc.X⁻¹)
                (Polynomial.C (qp.coeff i) * Polynomial.X ^ i) := by
          conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow qp]
          exact map_sum _ _ _
        rw [hqp, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
          Polynomial.eval₂_X, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
          RatFunc.algebraMap_X]
        change algebraMap ℂ (RatFunc ℂ) _ * (RatFunc.X : RatFunc ℂ) ^ (d - i) =
          (RatFunc.X : RatFunc ℂ) ^ d * (algebraMap ℂ (RatFunc ℂ) _ * (RatFunc.X⁻¹) ^ i)
        rw [inv_pow]
        have hpow : (RatFunc.X : RatFunc ℂ) ^ d * ((RatFunc.X : RatFunc ℂ) ^ i)⁻¹ =
            (RatFunc.X : RatFunc ℂ) ^ (d - i) := by
          have : d = (d - i) + i := (Nat.sub_add_cancel hi_le).symm
          conv_lhs => rw [this, pow_add]
          rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero i hXne), mul_one]
        rw [← hpow, mul_left_comm]
        rfl
      rw [h0, mul_zero] at hmul
      have hqrev0 : qrev = 0 := IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)
        (hmul.trans (map_zero _).symm)
      have hc0 : qrev.coeff 0 = 0 := by rw [hqrev0]; rfl
      have hc0' : qrev.coeff 0 = qp.coeff d := by
        dsimp [qrev]
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single d]
        · simp
        · intro i hi hid
          have hi_lt : i < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hid
          rw [Polynomial.coeff_monomial, if_neg (by omega)]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h
      rw [hc0'] at hc0
      exact Polynomial.leadingCoeff_ne_zero.mpr hq hc0)

lemma invRatFuncHom_X : invRatFuncHom (RatFunc.X : RatFunc ℂ) = RatFunc.X⁻¹ := by
  rw [← RatFunc.algebraMap_X, invRatFuncHom, IsLocalization.lift_eq]
  simp

lemma invRatFuncHom_poly_C (c : ℂ) :
    invRatFuncHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c)) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c) := by
  rw [invRatFuncHom, IsLocalization.lift_eq]
  simp

lemma invRatFuncHom_C (c : ℂ) :
    invRatFuncHom (algebraMap ℂ (RatFunc ℂ) c) = algebraMap ℂ (RatFunc ℂ) c :=
  invRatFuncHom_poly_C c

lemma invRatFuncHom_invol (f : RatFunc ℂ) : invRatFuncHom (invRatFuncHom f) = f := by
  have hpoly : ∀ p : Polynomial ℂ,
      invRatFuncHom (invRatFuncHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) p)) =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X,
        map_mul, map_pow, map_mul, map_pow, invRatFuncHom_poly_C, invRatFuncHom_poly_C,
        invRatFuncHom_X, map_inv₀, invRatFuncHom_X, inv_inv]
  rw [← RatFunc.num_div_denom f, map_div₀, map_div₀, hpoly, hpoly]

/-- Rational functions `P(t)/Q(t)` vanishing at `t = 0` with `Q(0) ≠ 0`. -/
def CuspVanishing (f : RatFunc ℂ) : Prop :=
  ∃ P Q : Polynomial ℂ, P.eval 0 = 0 ∧ Q.eval 0 ≠ 0 ∧
    f = algebraMap (Polynomial ℂ) (RatFunc ℂ) P / algebraMap (Polynomial ℂ) (RatFunc ℂ) Q

/-- Rational functions `P(u)/Q(u)` regular at `u = λ`. -/
def RegularAt (lam : ℂ) (f : RatFunc ℂ) : Prop :=
  ∃ P Q : Polynomial ℂ, Q.eval lam ≠ 0 ∧
    f = algebraMap (Polynomial ℂ) (RatFunc ℂ) P / algebraMap (Polynomial ℂ) (RatFunc ℂ) Q

lemma cuspVanishing_zero : CuspVanishing 0 :=
  ⟨0, 1, by simp, by simp, by simp⟩

lemma cuspVanishing_add {f g : RatFunc ℂ} (hf : CuspVanishing f) (hg : CuspVanishing g) :
    CuspVanishing (f + g) := by
  rcases hf with ⟨P1, Q1, hP1, hQ1, rfl⟩
  rcases hg with ⟨P2, Q2, hP2, hQ2, rfl⟩
  have hQ1' : algebraMap (Polynomial ℂ) (RatFunc ℂ) Q1 ≠ 0 := by
    intro h; apply hQ1
    have : Q1 = 0 := IsFractionRing.injective _ _ (h.trans (map_zero _).symm)
    simp [this]
  have hQ2' : algebraMap (Polynomial ℂ) (RatFunc ℂ) Q2 ≠ 0 := by
    intro h; apply hQ2
    have : Q2 = 0 := IsFractionRing.injective _ _ (h.trans (map_zero _).symm)
    simp [this]
  refine ⟨P1 * Q2 + P2 * Q1, Q1 * Q2, by simp [hP1, hP2],
    by rw [Polynomial.eval_mul]; exact mul_ne_zero hQ1 hQ2, ?_⟩
  rw [map_add, map_mul, map_mul, map_mul]
  field_simp [hQ1', hQ2']

lemma cuspVanishing_neg {f : RatFunc ℂ} (hf : CuspVanishing f) : CuspVanishing (-f) := by
  rcases hf with ⟨P, Q, hP, hQ, rfl⟩
  exact ⟨-P, Q, by simp [hP], hQ, by rw [map_neg, ← neg_div]⟩

lemma cuspVanishing_sub {f g : RatFunc ℂ} (hf : CuspVanishing f) (hg : CuspVanishing g) :
    CuspVanishing (f - g) := by
  rw [sub_eq_add_neg]; exact cuspVanishing_add hf (cuspVanishing_neg hg)

lemma regularAt_zero (lam : ℂ) : RegularAt lam 0 :=
  ⟨0, 1, by simp, by simp⟩

lemma regularAt_add {lam : ℂ} {f g : RatFunc ℂ} (hf : RegularAt lam f) (hg : RegularAt lam g) :
    RegularAt lam (f + g) := by
  rcases hf with ⟨P1, Q1, hQ1, rfl⟩
  rcases hg with ⟨P2, Q2, hQ2, rfl⟩
  have hQ1' : algebraMap (Polynomial ℂ) (RatFunc ℂ) Q1 ≠ 0 := by
    intro h; apply hQ1
    have : Q1 = 0 := IsFractionRing.injective _ _ (h.trans (map_zero _).symm)
    simp [this]
  have hQ2' : algebraMap (Polynomial ℂ) (RatFunc ℂ) Q2 ≠ 0 := by
    intro h; apply hQ2
    have : Q2 = 0 := IsFractionRing.injective _ _ (h.trans (map_zero _).symm)
    simp [this]
  refine ⟨P1 * Q2 + P2 * Q1, Q1 * Q2,
    by rw [Polynomial.eval_mul]; exact mul_ne_zero hQ1 hQ2, ?_⟩
  rw [map_add, map_mul, map_mul, map_mul]
  field_simp [hQ1', hQ2']

lemma regularAt_neg {lam : ℂ} {f : RatFunc ℂ} (hf : RegularAt lam f) : RegularAt lam (-f) := by
  rcases hf with ⟨P, Q, hQ, rfl⟩
  exact ⟨-P, Q, hQ, by rw [map_neg, ← neg_div]⟩

lemma regularAt_sub {lam : ℂ} {f g : RatFunc ℂ} (hf : RegularAt lam f) (hg : RegularAt lam g) :
    RegularAt lam (f - g) := by
  rw [sub_eq_add_neg]; exact regularAt_add hf (regularAt_neg hg)

lemma poly_of_forall_regularAt {f : RatFunc ℂ} (h : ∀ lam : ℂ, RegularAt lam f) :
    ∃ p : Polynomial ℂ, f = algebraMap (Polynomial ℂ) (RatFunc ℂ) p := by
  have hcop : IsCoprime f.num f.denom := RatFunc.isCoprime_num_denom f
  have hdeg : f.denom.natDegree = 0 := by
    by_contra hne
    obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_root f.denom (by
      rw [Polynomial.degree_eq_natDegree (RatFunc.denom_ne_zero f)]
      exact_mod_cast hne)
    rcases h lam with ⟨P, Q, hQ, hfeq⟩
    have hQ0 : Q ≠ 0 := fun h0 => hQ (by simp [h0])
    have hQ' : algebraMap (Polynomial ℂ) (RatFunc ℂ) Q ≠ 0 := by
      intro h0; exact hQ0 (IsFractionRing.injective _ _ (h0.trans (map_zero _).symm))
    have hd' : algebraMap (Polynomial ℂ) (RatFunc ℂ) f.denom ≠ 0 := by
      intro h0
      exact RatFunc.denom_ne_zero f (IsFractionRing.injective _ _ (h0.trans (map_zero _).symm))
    have hcross : f.num * Q = P * f.denom := by
      apply IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)
      rw [map_mul, map_mul]
      exact (div_eq_div_iff hd' hQ').mp ((RatFunc.num_div_denom f).trans hfeq)
    have hdvd : f.denom ∣ Q :=
      hcop.symm.dvd_of_dvd_mul_left ⟨P, by rw [hcross, mul_comm P]⟩
    rcases hdvd with ⟨R, hR⟩
    apply hQ
    rw [hR, Polynomial.eval_mul, Polynomial.IsRoot.def.mp hlam, zero_mul]
  set c := f.denom.coeff 0
  set p := f.num
  have hf_eq : f = algebraMap (Polynomial ℂ) (RatFunc ℂ) p /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) f.denom := (RatFunc.num_div_denom f).symm
  have hdenC : f.denom = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  have hc0 : c ≠ 0 := by
    intro h0; apply RatFunc.denom_ne_zero f; rw [hdenC, h0, map_zero]
  refine ⟨Polynomial.C c⁻¹ * p, ?_⟩
  rw [hf_eq, hdenC, map_mul, div_eq_mul_inv, mul_comm]
  congr 1
  symm
  apply eq_inv_of_mul_eq_one_right
  rw [← map_mul, ← Polynomial.C_mul, mul_inv_cancel₀ hc0, map_one, map_one]

lemma X_pow_mul_inv_poly (g : Polynomial ℂ) :
    (RatFunc.X : RatFunc ℂ) ^ g.natDegree *
        invRatFuncHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) g) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ)
        (∑ i ∈ Finset.range (g.natDegree + 1),
          Polynomial.monomial (g.natDegree - i) (g.coeff i)) := by
  have hXne : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  set d := g.natDegree
  rw [map_sum]
  have hsum : invRatFuncHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) g) =
      ∑ i ∈ Finset.range (d + 1),
        invRatFuncHom (algebraMap (Polynomial ℂ) (RatFunc ℂ)
          (Polynomial.C (g.coeff i) * Polynomial.X ^ i)) := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow g]
    rw [map_sum, map_sum]
  rw [hsum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
    RatFunc.algebraMap_X, map_mul, map_pow, invRatFuncHom_poly_C, invRatFuncHom_X, inv_pow,
    RatFunc.algebraMap_X]
  have hpow : (RatFunc.X : RatFunc ℂ) ^ d * ((RatFunc.X : RatFunc ℂ) ^ i)⁻¹ =
      (RatFunc.X : RatFunc ℂ) ^ (d - i) := by
    have : d = (d - i) + i := (Nat.sub_add_cancel hi_le).symm
    conv_lhs => rw [this, pow_add]
    rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero i hXne), mul_one]
  rw [mul_left_comm, hpow]

lemma exists_rev_poly_of_inv_poly (g : Polynomial ℂ) (F₁ : RatFunc ℂ)
    (hg : invRatFuncHom (-(RatFunc.X ^ 2 * F₁)) = algebraMap (Polynomial ℂ) (RatFunc ℂ) g) :
    ∃ grev : Polynomial ℂ,
      (RatFunc.X : RatFunc ℂ) ^ (g.natDegree + 2) * (-F₁) =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) grev ∧
      grev.coeff (g.natDegree + 2) = 0 := by
  have hXne : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  have hF1 : -F₁ = (RatFunc.X ^ 2)⁻¹ *
      invRatFuncHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) g) := by
    have hinv := congrArg invRatFuncHom hg
    rw [invRatFuncHom_invol] at hinv
    have hneg : -(RatFunc.X ^ 2 * F₁) = RatFunc.X ^ 2 * (-F₁) := (mul_neg _ _).symm
    rw [hneg] at hinv
    rw [← hinv, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hXne), one_mul]
  refine ⟨∑ i ∈ Finset.range (g.natDegree + 1),
      Polynomial.monomial (g.natDegree - i) (g.coeff i), ?_, ?_⟩
  · rw [hF1, ← mul_assoc]
    have hpow2 : (RatFunc.X : RatFunc ℂ) ^ (g.natDegree + 2) * ((RatFunc.X : RatFunc ℂ) ^ 2)⁻¹ =
        (RatFunc.X : RatFunc ℂ) ^ g.natDegree := by
      rw [pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hXne), mul_one]
    rw [hpow2]
    exact X_pow_mul_inv_poly g
  · rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i _
    rw [Polynomial.coeff_monomial, if_neg (by omega)]

lemma no_splitting_poly_step (d : ℕ) (grev Q P' : Polynomial ℂ)
    (hQ0 : Q.eval 0 ≠ 0)
    (hgrev_coeff : grev.coeff (d + 2) = 0)
    (hpoly_eq : (Polynomial.X ^ (d + 2) - grev) * (Q * (1 + Polynomial.X)) =
      Polynomial.X ^ (d + 3) * (Q + P' * (1 + Polynomial.X))) : False := by
  set p := Q * (1 + Polynomial.X)
  have hp0 : p.eval 0 ≠ 0 := by simp [p, hQ0]
  have h1 : IsCoprime (Polynomial.X : Polynomial ℂ) p := by
    have hdvd0 : Polynomial.X ∣ p - Polynomial.C (p.eval 0) :=
      Polynomial.X_dvd_iff.mpr (by rw [Polynomial.coeff_zero_eq_eval_zero]; simp)
    rcases hdvd0 with ⟨q, hq⟩
    generalize p.eval 0 = c0 at hp0 hq
    refine ⟨-Polynomial.C c0⁻¹ * q, Polynomial.C c0⁻¹, ?_⟩
    have hsub : p - Polynomial.X * q = Polynomial.C c0 := by
      rw [sub_eq_iff_eq_add.mp hq, add_sub_cancel_left]
    have hlin : Polynomial.C c0⁻¹ * (p - Polynomial.X * q) = 1 := by
      rw [hsub, ← Polynomial.C_mul, inv_mul_cancel₀ hp0, map_one]
    calc (-Polynomial.C c0⁻¹ * q) * Polynomial.X + Polynomial.C c0⁻¹ * p
        = Polynomial.C c0⁻¹ * (p - Polynomial.X * q) := by ring
      _ = 1 := hlin
  have hcop : IsCoprime (Polynomial.X ^ (d + 3)) p := h1.pow_left
  have hdvd : Polynomial.X ^ (d + 3) ∣ (Polynomial.X ^ (d + 2) - grev) :=
    hcop.dvd_of_dvd_mul_right ⟨Q + P' * (1 + Polynomial.X), hpoly_eq⟩
  rcases hdvd with ⟨R, hR⟩
  have hc := congrArg (fun r : Polynomial ℂ => r.coeff (d + 2)) hR
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_pos rfl] at hc
  have hR_coeff : (Polynomial.X ^ (d + 3) * R).coeff (d + 2) = 0 := by
    rw [Polynomial.coeff_X_pow_mul', if_neg (by omega)]
  rw [hgrev_coeff, sub_zero, hR_coeff] at hc
  exact one_ne_zero hc

/-- Key algebraic obstruction: `1 / (1 + t)` cannot be written as `F₀ - F₁` with
`F₀ ∈ CuspVanishing` and `invRatFuncHom (-t² * F₁)` regular at every `λ ∈ ℂ`. -/
lemma no_splitting_one_div_one_add_X (F₀ F₁ : RatFunc ℂ)
    (heq : (1 : RatFunc ℂ) / (1 + RatFunc.X) = F₀ - F₁)
    (h0 : CuspVanishing F₀)
    (h1 : ∀ lam : ℂ, RegularAt lam (invRatFuncHom (-(RatFunc.X ^ 2 * F₁)))) : False := by
  obtain ⟨g, hg⟩ := poly_of_forall_regularAt h1
  rcases h0 with ⟨P, Q, hP0, hQ0, rfl⟩
  obtain ⟨grev, hgt, hgrev_coeff⟩ := exists_rev_poly_of_inv_poly g F₁ hg
  generalize g.natDegree = d at hgt hgrev_coeff
  have h1pX_ne : (1 : Polynomial ℂ) + Polynomial.X ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 0) h
    simp at this
  have h1pX_ne' : (1 : RatFunc ℂ) + RatFunc.X ≠ 0 := by
    have hrat : (1 : RatFunc ℂ) + RatFunc.X =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (1 + Polynomial.X) := by
      rw [map_add, map_one, RatFunc.algebraMap_X]
    rw [hrat]
    intro h; exact h1pX_ne (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
  have hQ_ne : Q ≠ 0 := fun h => hQ0 (by simp [h])
  have hQ_ne' : algebraMap (Polynomial ℂ) (RatFunc ℂ) Q ≠ 0 := by
    intro h; exact hQ_ne (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
  rcases (Polynomial.X_dvd_iff (f := P)).mpr (by rwa [Polynomial.coeff_zero_eq_eval_zero]) with
    ⟨P', hP'⟩
  have hpoly_eq : (Polynomial.X ^ (d + 2) - grev) * (Q * (1 + Polynomial.X)) =
      Polynomial.X ^ (d + 3) * (Q + P' * (1 + Polynomial.X)) := by
    apply IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)
    simp only [map_mul, map_sub, map_add, map_pow, map_one, RatFunc.algebraMap_X]
    rw [← hgt]
    have hP'_rat : algebraMap (Polynomial ℂ) (RatFunc ℂ) P =
        RatFunc.X * algebraMap (Polynomial ℂ) (RatFunc ℂ) P' := by
      rw [hP', map_mul, RatFunc.algebraMap_X]
    rw [hP'_rat] at heq
    exact field_splitting_eq RatFunc.X (algebraMap (Polynomial ℂ) (RatFunc ℂ) Q)
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) P') F₁ d hQ_ne' h1pX_ne' heq
  exact no_splitting_poly_step d grev Q P' hQ0 hgrev_coeff hpoly_eq

end MO397952Proof

namespace MO397952Proof

open AlgebraicGeometry CategoryTheory Limits OMA.S_mo_397952

/-! ## Section 4: Evaluation maps, local regularity at the cusp and smooth points, and family -/

/-! ### 4A. Algebraic evaluation maps on `D₊(cZ)`, `D₊(cY)`, and `D₊(cZ * cY)` -/

/-- Evaluation `v = 1, u = t` from `CuspRing` to `ℂ[t]`. -/
noncomputable def evalV1 : CuspRing →+* Polynomial ℂ :=
  (MvPolynomial.eval₂Hom Polynomial.C (Fin.cases (1 : Polynomial ℂ) (fun _ => Polynomial.X))).comp
    CuspSubalg.val.toRingHom

/-- Evaluation `v = u_var, u = 1` from `CuspRing` to `ℂ[u_var]`. -/
noncomputable def evalU1 : CuspRing →+* Polynomial ℂ :=
  (MvPolynomial.eval₂Hom Polynomial.C (Fin.cases Polynomial.X (fun _ => (1 : Polynomial ℂ)))).comp
    CuspSubalg.val.toRingHom

lemma evalV1_apply (p : CuspRing) :
    evalV1 p = MvPolynomial.eval₂ Polynomial.C
      (Fin.cases (1 : Polynomial ℂ) (fun _ => Polynomial.X)) p.val := rfl

lemma evalU1_apply (p : CuspRing) :
    evalU1 p = MvPolynomial.eval₂ Polynomial.C
      (Fin.cases Polynomial.X (fun _ => (1 : Polynomial ℂ))) p.val := rfl

lemma evalV1_monomial (m : Fin 2 →₀ ℕ) (c : ℂ) :
    MvPolynomial.eval₂ Polynomial.C
        (Fin.cases (1 : Polynomial ℂ) (fun _ => Polynomial.X)) (MvPolynomial.monomial m c) =
      Polynomial.C c * Polynomial.X ^ (m 1) := by
  rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
  change Polynomial.C c * ((1 : Polynomial ℂ) ^ m 0 * Polynomial.X ^ m 1) = _
  simp

lemma evalU1_monomial (m : Fin 2 →₀ ℕ) (c : ℂ) :
    MvPolynomial.eval₂ Polynomial.C
        (Fin.cases Polynomial.X (fun _ => (1 : Polynomial ℂ))) (MvPolynomial.monomial m c) =
      Polynomial.C c * Polynomial.X ^ (m 0) := by
  rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
  change Polynomial.C c * (Polynomial.X ^ m 0 * (1 : Polynomial ℂ) ^ m 1) = _
  simp

lemma evalV1_cZ : evalV1 cZ = 1 := by
  rw [evalV1_apply]
  change MvPolynomial.eval₂ _ _ gZ = 1
  rw [gZ_eq_monomial, evalV1_monomial]
  simp

lemma evalV1_cX : evalV1 cX = Polynomial.X ^ 2 := by
  rw [evalV1_apply]
  change MvPolynomial.eval₂ _ _ gX = _
  rw [gX_eq_monomial, evalV1_monomial]
  simp

lemma evalV1_cY : evalV1 cY = Polynomial.X ^ 3 := by
  rw [evalV1_apply]
  change MvPolynomial.eval₂ _ _ gY = _
  rw [gY_eq_monomial, evalV1_monomial]
  simp

lemma evalV1_algebraMap (c : ℂ) : evalV1 (algebraMap ℂ CuspRing c) = Polynomial.C c := by
  rw [evalV1_apply]
  change MvPolynomial.eval₂ Polynomial.C _ (MvPolynomial.C c) = Polynomial.C c
  simp

lemma evalU1_cY : evalU1 cY = 1 := by
  rw [evalU1_apply]
  change MvPolynomial.eval₂ _ _ gY = 1
  rw [gY_eq_monomial, evalU1_monomial]
  simp

lemma evalU1_cZ : evalU1 cZ = Polynomial.X ^ 3 := by
  rw [evalU1_apply]
  change MvPolynomial.eval₂ _ _ gZ = _
  rw [gZ_eq_monomial, evalU1_monomial]
  simp

lemma evalU1_cX : evalU1 cX = Polynomial.X := by
  rw [evalU1_apply]
  change MvPolynomial.eval₂ _ _ gX = _
  rw [gX_eq_monomial, evalU1_monomial]
  simp

lemma evalV1_coeff_one (p : CuspRing) : (evalV1 p).coeff 1 = 0 := by
  rw [evalV1_apply]
  conv_lhs => rw [p.val.as_sum]
  rw [MvPolynomial.eval₂_sum, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro m hm
  rw [evalV1_monomial, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial,
    if_neg (p.property m hm).2]

/-- Homogeneity relation between `evalV1` and `evalU1` in `RatFunc ℂ`. -/
lemma evalV1_eq_X_pow_mul_inv_evalU1 {d : ℕ} {p : CuspRing} (hp : p ∈ cuspGraded d) :
    algebraMap (Polynomial ℂ) (RatFunc ℂ) (evalV1 p) =
      (RatFunc.X : RatFunc ℂ) ^ (3 * d) *
        invRatFuncHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) (evalU1 p)) := by
  have hXne : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  rw [evalV1_apply, evalU1_apply]
  conv_lhs => rw [p.val.as_sum]
  conv_rhs => rw [p.val.as_sum]
  rw [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hdeg : m 0 + m 1 = 3 * d := hp m hm
  rw [evalV1_monomial, evalU1_monomial, map_mul, map_pow, map_mul, map_pow,
    RatFunc.algebraMap_X, map_mul, map_pow, invRatFuncHom_poly_C, invRatFuncHom_X, inv_pow]
  have hpow : (RatFunc.X : RatFunc ℂ) ^ (3 * d) * ((RatFunc.X : RatFunc ℂ) ^ (m 0))⁻¹ =
      (RatFunc.X : RatFunc ℂ) ^ (m 1) := by
    rw [← hdeg, add_comm, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hXne), mul_one]
  rw [mul_left_comm, hpow]

lemma evalV1_cZ_isUnit : IsUnit (evalV1 cZ) := by
  rw [evalV1_cZ]; exact isUnit_one

lemma evalU1_cY_isUnit : IsUnit (evalU1 cY) := by
  rw [evalU1_cY]; exact isUnit_one

/-- Evaluation `Away cuspGraded cZ →+* ℂ[t]` sending `p / cZ^k ↦ evalV1 p`. -/
noncomputable def evZ : HomogeneousLocalization.Away cuspGraded cZ →+* Polynomial ℂ :=
  (IsLocalization.Away.lift cZ (S := Localization.Away cZ) (g := evalV1)
    evalV1_cZ_isUnit).comp
    { toFun := HomogeneousLocalization.val
      map_one' := HomogeneousLocalization.val_one
      map_mul' := HomogeneousLocalization.val_mul
      map_zero' := HomogeneousLocalization.val_zero
      map_add' := HomogeneousLocalization.val_add }

/-- Evaluation `Away cuspGraded cY →+* ℂ[u]` sending `p / cY^k ↦ evalU1 p`. -/
noncomputable def evY : HomogeneousLocalization.Away cuspGraded cY →+* Polynomial ℂ :=
  (IsLocalization.Away.lift cY (S := Localization.Away cY) (g := evalU1)
    evalU1_cY_isUnit).comp
    { toFun := HomogeneousLocalization.val
      map_one' := HomogeneousLocalization.val_one
      map_mul' := HomogeneousLocalization.val_mul
      map_zero' := HomogeneousLocalization.val_zero
      map_add' := HomogeneousLocalization.val_add }

lemma evalV1_cZ_mul_cY_isUnit :
    IsUnit ((algebraMap (Polynomial ℂ) (RatFunc ℂ)).comp evalV1 (cZ * cY)) := by
  rw [RingHom.comp_apply, map_mul, evalV1_cZ, evalV1_cY, one_mul, map_pow, RatFunc.algebraMap_X]
  exact (pow_ne_zero 3 (RatFunc.X_ne_zero (K := ℂ))).isUnit

/-- Evaluation `Away cuspGraded (cZ * cY) →+* RatFunc ℂ`. -/
noncomputable def evZY : HomogeneousLocalization.Away cuspGraded (cZ * cY) →+* RatFunc ℂ :=
  (IsLocalization.Away.lift (cZ * cY) (S := Localization.Away (cZ * cY))
    (g := (algebraMap (Polynomial ℂ) (RatFunc ℂ)).comp evalV1)
    evalV1_cZ_mul_cY_isUnit).comp
    { toFun := HomogeneousLocalization.val
      map_one' := HomogeneousLocalization.val_one
      map_mul' := HomogeneousLocalization.val_mul
      map_zero' := HomogeneousLocalization.val_zero
      map_add' := HomogeneousLocalization.val_add }

lemma evZ_mk (n : ℕ) (a : cuspGraded n) (k : ℕ) (hk : cZ ^ k ∈ cuspGraded n) :
    evZ (HomogeneousLocalization.mk ⟨n, a, ⟨cZ ^ k, hk⟩,
      show cZ ^ k ∈ Submonoid.powers cZ from ⟨k, rfl⟩⟩) = evalV1 a.val := by
  change IsLocalization.Away.lift cZ (S := Localization.Away cZ) (g := evalV1) evalV1_cZ_isUnit
    (Localization.mk a.val (⟨cZ ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers cZ)) = evalV1 a.val
  rw [Localization.mk_eq_mk', IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
  simp [evalV1_cZ]

lemma evY_mk (n : ℕ) (a : cuspGraded n) (k : ℕ) (hk : cY ^ k ∈ cuspGraded n) :
    evY (HomogeneousLocalization.mk ⟨n, a, ⟨cY ^ k, hk⟩,
      show cY ^ k ∈ Submonoid.powers cY from ⟨k, rfl⟩⟩) = evalU1 a.val := by
  change IsLocalization.Away.lift cY (S := Localization.Away cY) (g := evalU1) evalU1_cY_isUnit
    (Localization.mk a.val (⟨cY ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers cY)) = evalU1 a.val
  rw [Localization.mk_eq_mk', IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
  simp [evalU1_cY]

lemma evZY_mk (n : ℕ) (a : cuspGraded n) (k : ℕ) (hk : (cZ * cY) ^ k ∈ cuspGraded n) :
    evZY (HomogeneousLocalization.mk ⟨n, a, ⟨(cZ * cY) ^ k, hk⟩,
      show (cZ * cY) ^ k ∈ Submonoid.powers (cZ * cY) from ⟨k, rfl⟩⟩) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (evalV1 a.val) /
        (RatFunc.X : RatFunc ℂ) ^ (3 * k) := by
  have hX3k : (RatFunc.X : RatFunc ℂ) ^ (3 * k) ≠ 0 :=
    pow_ne_zero (3 * k) (RatFunc.X_ne_zero (K := ℂ))
  have hden : ((algebraMap (Polynomial ℂ) (RatFunc ℂ)).comp evalV1) ((cZ * cY) ^ k) =
      (RatFunc.X : RatFunc ℂ) ^ (3 * k) := by
    rw [RingHom.comp_apply, map_pow, map_mul, evalV1_cZ, evalV1_cY, one_mul, map_pow, map_pow,
      RatFunc.algebraMap_X, ← pow_mul]
  change IsLocalization.Away.lift (cZ * cY) (S := Localization.Away (cZ * cY))
      (g := (algebraMap (Polynomial ℂ) (RatFunc ℂ)).comp evalV1) evalV1_cZ_mul_cY_isUnit
      (Localization.mk a.val (⟨(cZ * cY) ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers (cZ * cY))) = _
  rw [Localization.mk_eq_mk', IsLocalization.Away.lift, IsLocalization.lift_mk'_spec, hden,
    RingHom.comp_apply, mul_div_cancel₀ _ hX3k]

lemma evZ_coeff_one (a : HomogeneousLocalization.Away cuspGraded cZ) :
    (evZ a).coeff 1 = 0 := by
  obtain ⟨⟨n, p, ⟨b, hb⟩, ⟨k, rfl : cZ ^ k = b⟩⟩, rfl⟩ := HomogeneousLocalization.mk_surjective a
  rw [evZ_mk]
  exact evalV1_coeff_one p.val

noncomputable def psiZ : HomogeneousLocalization.Away cuspGraded cZ →+* RatFunc ℂ :=
  (algebraMap (Polynomial ℂ) (RatFunc ℂ)).comp evZ

noncomputable def psiY : HomogeneousLocalization.Away cuspGraded cY →+* RatFunc ℂ :=
  invRatFuncHom.comp ((algebraMap (Polynomial ℂ) (RatFunc ℂ)).comp evY)

lemma evZY_comp_awayMap_cZ :
    evZY.comp (HomogeneousLocalization.awayMap cuspGraded cY_mem (x := cZ * cY) rfl) = psiZ := by
  ext a
  obtain ⟨⟨n, p, ⟨b, hb⟩, ⟨k, rfl : cZ ^ k = b⟩⟩, rfl⟩ := HomogeneousLocalization.mk_surjective a
  rw [RingHom.comp_apply, psiZ, RingHom.comp_apply, evZ_mk]
  have hval : (HomogeneousLocalization.awayMap cuspGraded cY_mem (x := cZ * cY) rfl
      (HomogeneousLocalization.mk ⟨n, p, ⟨cZ ^ k, hb⟩, ⟨k, rfl⟩⟩)).val =
      Localization.mk (p.val * cY ^ k)
        (⟨(cZ * cY) ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers (cZ * cY)) := by
    rw [HomogeneousLocalization.val_awayMap_mk]
  have hden : ((algebraMap (Polynomial ℂ) (RatFunc ℂ)).comp evalV1) ((cZ * cY) ^ k) =
      (RatFunc.X : RatFunc ℂ) ^ (3 * k) := by
    rw [RingHom.comp_apply, map_pow, map_mul, evalV1_cZ, evalV1_cY, one_mul, map_pow, map_pow,
      RatFunc.algebraMap_X, ← pow_mul]
  change IsLocalization.Away.lift (cZ * cY) (S := Localization.Away (cZ * cY))
      (g := (algebraMap (Polynomial ℂ) (RatFunc ℂ)).comp evalV1) evalV1_cZ_mul_cY_isUnit
      (HomogeneousLocalization.awayMap cuspGraded cY_mem (x := cZ * cY) rfl
        (HomogeneousLocalization.mk ⟨n, p, ⟨cZ ^ k, hb⟩, ⟨k, rfl⟩⟩)).val = _
  rw [hval, Localization.mk_eq_mk', IsLocalization.Away.lift, IsLocalization.lift_mk'_spec, hden,
    RingHom.comp_apply, map_mul, map_pow, evalV1_cY, map_mul, map_pow, map_pow,
    RatFunc.algebraMap_X, ← pow_mul, mul_comm]

lemma cY_pow_mem_iff_deg {n k : ℕ} (hk : cY ^ k ∈ cuspGraded n) : n = k := by
  have hpow : cY ^ k ∈ cuspGraded k := by
    simpa using SetLike.pow_mem_graded k cY_mem
  by_contra hne
  have h0 : cY ^ k = 0 := by
    have hdec := DirectSum.decompose_of_mem_ne cuspGraded hk hne
    have hdec' := DirectSum.decompose_of_mem_same cuspGraded hpow
    have := hdec.symm.trans hdec'
    exact this.symm
  exact pow_ne_zero k cY_ne_zero h0

lemma evZY_comp_awayMap_cY :
    evZY.comp (HomogeneousLocalization.awayMap cuspGraded cZ_mem
      (x := cZ * cY) (mul_comm cZ cY)) = psiY := by
  ext a
  obtain ⟨⟨n, p, ⟨b, hb⟩, ⟨k, rfl : cY ^ k = b⟩⟩, rfl⟩ := HomogeneousLocalization.mk_surjective a
  have hnk : n = k := cY_pow_mem_iff_deg hb
  subst hnk
  rw [RingHom.comp_apply, psiY, RingHom.comp_apply, RingHom.comp_apply, evY_mk]
  have hval : (HomogeneousLocalization.awayMap cuspGraded cZ_mem (x := cZ * cY) (mul_comm cZ cY)
      (HomogeneousLocalization.mk ⟨n, p, ⟨cY ^ n, hb⟩, ⟨n, rfl⟩⟩)).val =
      Localization.mk (p.val * cZ ^ n)
        (⟨(cZ * cY) ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (cZ * cY)) := by
    rw [HomogeneousLocalization.val_awayMap_mk]
  have hden : ((algebraMap (Polynomial ℂ) (RatFunc ℂ)).comp evalV1) ((cZ * cY) ^ n) =
      (RatFunc.X : RatFunc ℂ) ^ (3 * n) := by
    rw [RingHom.comp_apply, map_pow, map_mul, evalV1_cZ, evalV1_cY, one_mul, map_pow, map_pow,
      RatFunc.algebraMap_X, ← pow_mul]
  change IsLocalization.Away.lift (cZ * cY) (S := Localization.Away (cZ * cY))
      (g := (algebraMap (Polynomial ℂ) (RatFunc ℂ)).comp evalV1) evalV1_cZ_mul_cY_isUnit
      (HomogeneousLocalization.awayMap cuspGraded cZ_mem (x := cZ * cY) (mul_comm cZ cY)
        (HomogeneousLocalization.mk ⟨n, p, ⟨cY ^ n, hb⟩, ⟨n, rfl⟩⟩)).val = _
  rw [hval, Localization.mk_eq_mk', IsLocalization.Away.lift, IsLocalization.lift_mk'_spec, hden,
    RingHom.comp_apply, map_mul, map_pow, evalV1_cZ, one_pow, mul_one]
  exact evalV1_eq_X_pow_mul_inv_evalU1 p.property

/-! ### 4B. Local rings at the cusp `x_cusp` and smooth points `x_lam`, and chain rule -/

/-- Prime ideal of the cusp `t = 0` in `Away cuspGraded cZ`. -/
noncomputable def pCusp : Ideal (HomogeneousLocalization.Away cuspGraded cZ) :=
  RingHom.ker ((Polynomial.evalRingHom (0 : ℂ)).comp evZ)

instance : pCusp.IsPrime := RingHom.ker_isPrime _

/-- Local ring at the cusp `t = 0`. -/
abbrev Acusp : Type := Localization.AtPrime pCusp

noncomputable def acuspToRatFunc : Acusp →+* RatFunc ℂ :=
  IsLocalization.lift (M := pCusp.primeCompl) (g := psiZ) (fun s => by
    apply isUnit_iff_ne_zero.mpr
    intro h0
    have hs : (evZ s.val).eval 0 ≠ 0 := by
      intro h
      exact s.property (RingHom.mem_ker.mpr h)
    have hze : evZ s.val = 0 :=
      IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ) (h0.trans (map_zero _).symm)
    exact hs (by simp [hze]))

lemma acuspToRatFunc_comp_algebraMap :
    acuspToRatFunc.comp (algebraMap (HomogeneousLocalization.Away cuspGraded cZ) Acusp) =
      psiZ := by
  ext a
  exact IsLocalization.lift_eq _ a

/-- Prime ideal of the smooth point `u = lam` in `Away cuspGraded cY`. -/
noncomputable def pLam (lam : ℂ) : Ideal (HomogeneousLocalization.Away cuspGraded cY) :=
  RingHom.ker ((Polynomial.evalRingHom lam).comp evY)

instance (lam : ℂ) : (pLam lam).IsPrime := RingHom.ker_isPrime _

/-- Local ring at the smooth point `u = lam`. -/
abbrev Rlam (lam : ℂ) : Type := Localization.AtPrime (pLam lam)

noncomputable def rlamToRatFunc (lam : ℂ) : Rlam lam →+* RatFunc ℂ :=
  IsLocalization.lift (M := (pLam lam).primeCompl) (g := psiY) (fun s => by
    apply isUnit_iff_ne_zero.mpr
    intro h0
    have hs : (evY s.val).eval lam ≠ 0 := by
      intro h
      exact s.property (RingHom.mem_ker.mpr h)
    have hinv := congrArg invRatFuncHom h0
    rw [psiY, RingHom.comp_apply, RingHom.comp_apply, invRatFuncHom_invol, map_zero] at hinv
    have hze : evY s.val = 0 :=
      IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ) (hinv.trans (map_zero _).symm)
    exact hs (by simp [hze]))

lemma rlamToRatFunc_comp_algebraMap (lam : ℂ) :
    (rlamToRatFunc lam).comp
      (algebraMap (HomogeneousLocalization.Away cuspGraded cY) (Rlam lam)) = psiY := by
  ext a
  exact IsLocalization.lift_eq _ a

lemma cuspVanishing_mul_of_regularAt0 {f g : RatFunc ℂ}
    (hf : RegularAt 0 f) (hg : CuspVanishing g) : CuspVanishing (f * g) := by
  rcases hf with ⟨P1, Q1, hQ1, rfl⟩
  rcases hg with ⟨P2, Q2, hP2, hQ2, rfl⟩
  refine ⟨P1 * P2, Q1 * Q2, by rw [Polynomial.eval_mul, hP2, mul_zero],
    by rw [Polynomial.eval_mul]; exact mul_ne_zero hQ1 hQ2, ?_⟩
  rw [map_mul, map_mul, div_mul_div_comm]

lemma regularAt_mul {lam : ℂ} {f g : RatFunc ℂ}
    (hf : RegularAt lam f) (hg : RegularAt lam g) : RegularAt lam (f * g) := by
  rcases hf with ⟨P1, Q1, hQ1, rfl⟩
  rcases hg with ⟨P2, Q2, hQ2, rfl⟩
  refine ⟨P1 * P2, Q1 * Q2, by rw [Polynomial.eval_mul]; exact mul_ne_zero hQ1 hQ2, ?_⟩
  rw [map_mul, map_mul, div_mul_div_comm]

lemma regularAt_ratDeriv {lam : ℂ} {g : RatFunc ℂ} (hg : RegularAt lam g) :
    RegularAt lam (ratDeriv g) := by
  rcases hg with ⟨P, Q, hQ, rfl⟩
  have hQ0 : Q ≠ 0 := fun h => hQ (by simp [h])
  refine ⟨P.derivative * Q - P * Q.derivative, Q ^ 2,
    by rw [Polynomial.eval_pow]; exact pow_ne_zero 2 hQ, ?_⟩
  change ratDerivFun _ = _
  rw [ratDerivFun_div P Q hQ0, map_sub, map_mul, map_mul, map_pow]

lemma regularAt0_acuspToRatFunc (z : Acusp) : RegularAt 0 (acuspToRatFunc z) := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective pCusp.primeCompl z
  have hs : (evZ s.val).eval 0 ≠ 0 := fun h => s.property (RingHom.mem_ker.mpr h)
  have hs0 : evZ s.val ≠ 0 := fun h => hs (by simp [h])
  have hs' : algebraMap (Polynomial ℂ) (RatFunc ℂ) (evZ s.val) ≠ 0 := by
    intro h; exact hs0 (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
  refine ⟨evZ a, evZ s.val, hs, ?_⟩
  change acuspToRatFunc (IsLocalization.mk' Acusp a s) = _
  rw [acuspToRatFunc, IsLocalization.lift_mk'_spec]
  exact (mul_div_cancel₀ _ hs').symm

lemma cuspVanishing_ratDeriv_acuspToRatFunc (z : Acusp) :
    CuspVanishing (ratDeriv (acuspToRatFunc z)) := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective pCusp.primeCompl z
  have hs : (evZ s.val).eval 0 ≠ 0 := fun h => s.property (RingHom.mem_ker.mpr h)
  have hs0 : evZ s.val ≠ 0 := fun h => hs (by simp [h])
  have hs' : algebraMap (Polynomial ℂ) (RatFunc ℂ) (evZ s.val) ≠ 0 := by
    intro h; exact hs0 (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
  have hfrac : acuspToRatFunc (IsLocalization.mk' Acusp a s) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (evZ a) /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (evZ s.val) := by
    rw [acuspToRatFunc, IsLocalization.lift_mk'_spec]
    exact (mul_div_cancel₀ _ hs').symm
  have hda : (evZ a).derivative.eval 0 = 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, zero_add,
      evZ_coeff_one, zero_mul]
  have hds : (evZ s.val).derivative.eval 0 = 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, zero_add,
      evZ_coeff_one, zero_mul]
  refine ⟨(evZ a).derivative * evZ s.val - evZ a * (evZ s.val).derivative, (evZ s.val) ^ 2,
    by simp [hda, hds], by rw [Polynomial.eval_pow]; exact pow_ne_zero 2 hs, ?_⟩
  change ratDeriv (acuspToRatFunc (IsLocalization.mk' Acusp a s)) = _
  rw [hfrac]
  change ratDerivFun _ = _
  rw [ratDerivFun_div _ _ hs0, map_sub, map_mul, map_mul, map_pow]

lemma regularAt_inv_rlamToRatFunc (lam : ℂ) (z : Rlam lam) :
    RegularAt lam (invRatFuncHom (rlamToRatFunc lam z)) := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (pLam lam).primeCompl z
  have hs : (evY s.val).eval lam ≠ 0 := fun h => s.property (RingHom.mem_ker.mpr h)
  have hs0 : evY s.val ≠ 0 := fun h => hs (by simp [h])
  have hs' : algebraMap (Polynomial ℂ) (RatFunc ℂ) (evY s.val) ≠ 0 := by
    intro h; exact hs0 (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
  have hpsi_s : psiY s.val ≠ 0 := by
    intro h
    have h2 := congrArg invRatFuncHom h
    rw [psiY, RingHom.comp_apply, RingHom.comp_apply, invRatFuncHom_invol, map_zero] at h2
    exact hs' h2
  refine ⟨evY a, evY s.val, hs, ?_⟩
  have hspec : rlamToRatFunc lam (IsLocalization.mk' (Rlam lam) a s) = psiY a / psiY s.val := by
    rw [rlamToRatFunc, IsLocalization.lift_mk'_spec]
    exact (mul_div_cancel₀ _ hpsi_s).symm
  change invRatFuncHom (rlamToRatFunc lam (IsLocalization.mk' (Rlam lam) a s)) = _
  rw [hspec, map_div₀]
  simp only [psiY, RingHom.comp_apply, invRatFuncHom_invol]

lemma ratDeriv_inv_eq {f : RatFunc ℂ} (hf : f ≠ 0) :
    ratDeriv f⁻¹ = -(ratDeriv f / f ^ 2) := by
  have h0 : ratDeriv (f * f⁻¹) = 0 := by
    rw [mul_inv_cancel₀ hf, Derivation.map_one_eq_zero]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h0
  have h1 : f * ratDeriv f⁻¹ = -(f⁻¹ * ratDeriv f) := eq_neg_of_add_eq_zero_left h0
  have h2 : f ^ 2 * ratDeriv f⁻¹ = -ratDeriv f := by
    rw [sq, mul_assoc, h1, mul_neg, ← mul_assoc, mul_inv_cancel₀ hf, one_mul]
  rw [← neg_div, eq_div_iff (pow_ne_zero 2 hf), mul_comm]
  exact h2

lemma ratDeriv_X : ratDeriv (RatFunc.X : RatFunc ℂ) = 1 := by
  rw [← RatFunc.algebraMap_X]
  change ratDerivFun _ = 1
  rw [ratDerivFun_poly, Polynomial.derivative_X, map_one]

lemma field_cancel_X_sq {K : Type*} [Field K] (x c y : K) (hx : x ≠ 0) :
    -(x ^ 2 * (c * (y * -(1 / x ^ 2)))) = c * y := by
  field_simp [hx]

lemma inv_chain_rule_poly (p : Polynomial ℂ) :
    invRatFuncHom (-(RatFunc.X ^ 2 *
        ratDeriv (invRatFuncHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) p)))) =
      ratDeriv (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) := by
  have hXne : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    simp only [map_add, mul_add, neg_add, ha, hb]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X,
      map_mul, map_pow, invRatFuncHom_poly_C, invRatFuncHom_X]
    have hsmul : ∀ y : RatFunc ℂ,
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c) * y = c • y :=
      fun y => (Algebra.smul_def c y).symm
    rw [hsmul, hsmul, Derivation.map_smul, Derivation.map_smul, ← hsmul, ← hsmul]
    have hpow_inv : ratDeriv ((RatFunc.X : RatFunc ℂ)⁻¹ ^ n) =
        (n : RatFunc ℂ) * (RatFunc.X⁻¹) ^ (n - 1) * (-(1 / (RatFunc.X : RatFunc ℂ) ^ 2)) := by
      rw [Derivation.leibniz_pow, ratDeriv_inv_eq hXne, ratDeriv_X, smul_eq_mul, nsmul_eq_mul,
        mul_assoc]
    have hpow_X : ratDeriv ((RatFunc.X : RatFunc ℂ) ^ n) =
        (n : RatFunc ℂ) * (RatFunc.X : RatFunc ℂ) ^ (n - 1) := by
      rw [Derivation.leibniz_pow, ratDeriv_X, smul_eq_mul, nsmul_eq_mul, mul_one]
    rw [hpow_inv, hpow_X, field_cancel_X_sq _ _ _ hXne, map_mul, map_mul, map_pow, map_natCast,
      invRatFuncHom_poly_C, map_inv₀, invRatFuncHom_X, inv_inv]

lemma field_neg_mul_div {K : Type*} [Field K] (x p q' q : K) :
    -(x ^ 2 * (p * -(q' / q ^ 2))) = p * -(-(x ^ 2 * q') / q ^ 2) := by
  ring

lemma field_quot_deriv {K : Type*} [Field K] (a b a' b' : K) (hb : b ≠ 0) :
    (a' * b - a * b') / b ^ 2 = (1 / b) * a' + a * (-(b' / b ^ 2)) := by
  field_simp [hb]
  ring

/-- Chain rule for `t ↦ t⁻¹`: `inv(-t² · d/dt (inv g)) = dg/du` for all `g : RatFunc ℂ`. -/
lemma inv_chain_rule (g : RatFunc ℂ) :
    invRatFuncHom (-(RatFunc.X ^ 2 * ratDeriv (invRatFuncHom g))) = ratDeriv g := by
  set p := g.num
  set q := g.denom
  have hg : algebraMap (Polynomial ℂ) (RatFunc ℂ) p /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) q = g := RatFunc.num_div_denom g
  have hq : q ≠ 0 := RatFunc.denom_ne_zero g
  have hq' : algebraMap (Polynomial ℂ) (RatFunc ℂ) q ≠ 0 := by
    intro h; exact hq (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
  have hinv_q' : invRatFuncHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) q) ≠ 0 := by
    intro h
    have h2 := congrArg invRatFuncHom h
    rw [invRatFuncHom_invol, map_zero] at h2
    exact hq' h2
  rw [← hg, map_div₀, div_eq_mul_inv, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    ratDeriv_inv_eq hinv_q', mul_add, neg_add, map_add]
  have hterm1 : invRatFuncHom (-(RatFunc.X ^ 2 *
      (invRatFuncHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) *
        -(ratDeriv (invRatFuncHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) q)) /
          invRatFuncHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) q) ^ 2)))) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) p *
        (-(ratDeriv (algebraMap (Polynomial ℂ) (RatFunc ℂ) q) /
          algebraMap (Polynomial ℂ) (RatFunc ℂ) q ^ 2)) := by
    rw [field_neg_mul_div, map_mul, map_neg, map_div₀, map_pow, invRatFuncHom_invol,
      invRatFuncHom_invol, inv_chain_rule_poly q]
  have hterm2 : invRatFuncHom (-(RatFunc.X ^ 2 *
      ((invRatFuncHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) q))⁻¹ *
        ratDeriv (invRatFuncHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) p))))) =
      (1 / algebraMap (Polynomial ℂ) (RatFunc ℂ) q) *
        ratDeriv (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) := by
    have hrew : -(RatFunc.X ^ 2 *
        ((invRatFuncHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) q))⁻¹ *
          ratDeriv (invRatFuncHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) p)))) =
        (invRatFuncHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) q))⁻¹ *
          (-(RatFunc.X ^ 2 *
            ratDeriv (invRatFuncHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) p)))) := by
      rw [mul_left_comm, mul_neg]
    rw [hrew, map_mul, map_inv₀, invRatFuncHom_invol, inv_chain_rule_poly p, one_div]
  rw [hterm1, hterm2, add_comm, ← field_quot_deriv _ _ _ _ hq']
  change (ratDerivFun _ * _ - _ * ratDerivFun _) / _ =
    ratDerivFun (algebraMap (Polynomial ℂ) (RatFunc ℂ) p /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) q)
  rw [ratDerivFun_poly p, ratDerivFun_poly q, ratDerivFun_div p q hq]

lemma regularAt_inv_ratDeriv_rlamToRatFunc (lam : ℂ) (z : Rlam lam) :
    RegularAt lam (invRatFuncHom (-(RatFunc.X ^ 2 * ratDeriv (rlamToRatFunc lam z)))) := by
  have h := inv_chain_rule (invRatFuncHom (rlamToRatFunc lam z))
  rw [invRatFuncHom_invol] at h
  rw [h]
  exact regularAt_ratDeriv (regularAt_inv_rlamToRatFunc lam z)

/-! ### 4C. Generic, cusp, and smooth scheme morphisms into `Xcusp` and `evalOmega` -/

noncomputable abbrev VZ : Xcusp.Opens := Proj.basicOpen cuspGraded cZ
noncomputable abbrev VY : Xcusp.Opens := Proj.basicOpen cuspGraded cY
noncomputable abbrev VZY : Xcusp.Opens := Proj.basicOpen cuspGraded (cZ * cY)

lemma VZY_eq_inf : VZY = VZ ⊓ VY := Proj.basicOpen_mul cuspGraded cZ cY

noncomputable abbrev awayZ :
    Spec (CommRingCat.of (HomogeneousLocalization.Away cuspGraded cZ)) ⟶ Xcusp :=
  Proj.awayι cuspGraded cZ cZ_mem Nat.one_pos

noncomputable abbrev awayY :
    Spec (CommRingCat.of (HomogeneousLocalization.Away cuspGraded cY)) ⟶ Xcusp :=
  Proj.awayι cuspGraded cY cY_mem Nat.one_pos

lemma cZ_mul_cY_mem : cZ * cY ∈ cuspGraded 2 := SetLike.mul_mem_graded cZ_mem cY_mem

noncomputable abbrev awayZY :
    Spec (CommRingCat.of (HomogeneousLocalization.Away cuspGraded (cZ * cY))) ⟶ Xcusp :=
  Proj.awayι cuspGraded (cZ * cY) cZ_mul_cY_mem (by decide : 0 < 2)

noncomputable def phiCusp : Spec (CommRingCat.of Acusp) ⟶ Xcusp :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (HomogeneousLocalization.Away cuspGraded cZ) Acusp)) ≫ awayZ

noncomputable def phiLam (lam : ℂ) : Spec (CommRingCat.of (Rlam lam)) ⟶ Xcusp :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (HomogeneousLocalization.Away cuspGraded cY) (Rlam lam))) ≫ awayY

noncomputable def phiGen : Spec (CommRingCat.of (RatFunc ℂ)) ⟶ Xcusp :=
  Spec.map (CommRingCat.ofHom psiZ) ≫ awayZ

lemma phiGen_eq_comp_phiCusp :
    phiGen = Spec.map (CommRingCat.ofHom acuspToRatFunc) ≫ phiCusp := by
  dsimp [phiGen, phiCusp]
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, acuspToRatFunc_comp_algebraMap]

lemma specMap_awayMap_comm {A : Type} [CommRing A] [Algebra ℂ A]
    (𝒜 : ℕ → Submodule ℂ A) [GradedRing 𝒜] {f g : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) :
    Spec.map (CommRingCat.ofHom
      (HomogeneousLocalization.awayMap 𝒜 hf (x := f * g) (mul_comm f g))) ≫
        Proj.awayι 𝒜 g hg Nat.one_pos =
      Proj.awayι 𝒜 (f * g) (SetLike.mul_mem_graded hf hg) (by decide : 0 < 2) :=
  Proj.SpecMap_awayMap_awayι 𝒜 hg Nat.one_pos hf (mul_comm f g)

lemma specMap_awayMap_cY_comp_awayZ :
    Spec.map (CommRingCat.ofHom
      (HomogeneousLocalization.awayMap cuspGraded cY_mem (x := cZ * cY) rfl)) ≫ awayZ =
      awayZY :=
  Proj.SpecMap_awayMap_awayι cuspGraded cZ_mem Nat.one_pos cY_mem rfl

lemma specMap_awayMap_cZ_comp_awayY :
    Spec.map (CommRingCat.ofHom
      (HomogeneousLocalization.awayMap cuspGraded cZ_mem (x := cZ * cY) (mul_comm cZ cY))) ≫
        awayY = awayZY :=
  specMap_awayMap_comm cuspGraded cZ_mem cY_mem

lemma phiGen_eq_awayZY :
    phiGen = Spec.map (CommRingCat.ofHom evZY) ≫ awayZY := by
  rw [phiGen, ← evZY_comp_awayMap_cZ, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc,
    specMap_awayMap_cY_comp_awayZ]

lemma phiGen_eq_comp_phiLam (lam : ℂ) :
    phiGen = Spec.map (CommRingCat.ofHom (rlamToRatFunc lam)) ≫ phiLam lam := by
  rw [phiGen_eq_awayZY, phiLam, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    rlamToRatFunc_comp_algebraMap, ← evZY_comp_awayMap_cY, CommRingCat.ofHom_comp, Spec.map_comp,
    Category.assoc, specMap_awayMap_cZ_comp_awayY]

noncomputable abbrev xGen : Xcusp := phiGen (IsLocalRing.closedPoint (CommRingCat.of (RatFunc ℂ)))
noncomputable abbrev xCusp : Xcusp := phiCusp (IsLocalRing.closedPoint (CommRingCat.of Acusp))
noncomputable abbrev xLam (lam : ℂ) : Xcusp :=
  phiLam lam (IsLocalRing.closedPoint (CommRingCat.of (Rlam lam)))

lemma specializes_of_eq_specMap_comp {X : Scheme.{0}} {R S : CommRingCat.{0}}
    [IsLocalRing R] [IsLocalRing S] (ψ : R ⟶ S) (φ : Spec R ⟶ X) {φ' : Spec S ⟶ X}
    (hφ : φ' = Spec.map ψ ≫ φ) :
    φ' (IsLocalRing.closedPoint S) ⤳ φ (IsLocalRing.closedPoint R) := by
  subst hφ
  exact (IsLocalRing.specializes_closedPoint _).map φ.continuous

lemma germ_stalkClosedPointTo_eq {X : Scheme.{0}} {R : CommRingCat.{0}} [IsLocalRing R]
    {φ₁ φ₂ : Spec R ⟶ X} (hφ : φ₁ = φ₂) (V : X.Opens)
    (h1 : φ₁ (IsLocalRing.closedPoint R) ∈ V) (h2 : φ₂ (IsLocalRing.closedPoint R) ∈ V) :
    X.presheaf.germ V (φ₁ (IsLocalRing.closedPoint R)) h1 ≫ Scheme.stalkClosedPointTo φ₁ =
      X.presheaf.germ V (φ₂ (IsLocalRing.closedPoint R)) h2 ≫ Scheme.stalkClosedPointTo φ₂ := by
  subst hφ
  rfl

lemma xGen_mem_of_xCusp_mem {V : Xcusp.Opens} (hV : xCusp ∈ V) : xGen ∈ V :=
  (specializes_of_eq_specMap_comp (CommRingCat.ofHom acuspToRatFunc) phiCusp
    phiGen_eq_comp_phiCusp).mem_open V.isOpen hV

lemma xGen_mem_of_xLam_mem (lam : ℂ) {V : Xcusp.Opens} (hV : xLam lam ∈ V) : xGen ∈ V :=
  (specializes_of_eq_specMap_comp (CommRingCat.ofHom (rlamToRatFunc lam)) (phiLam lam)
    (phiGen_eq_comp_phiLam lam)).mem_open V.isOpen hV

lemma xCusp_mem_VZ : xCusp ∈ VZ := by
  change xCusp ∈ Proj.basicOpen cuspGraded cZ
  rw [← Proj.opensRange_awayι cuspGraded cZ cZ_mem Nat.one_pos]
  exact ⟨Spec.map (CommRingCat.ofHom
    (algebraMap (HomogeneousLocalization.Away cuspGraded cZ) Acusp))
    (IsLocalRing.closedPoint (CommRingCat.of Acusp)), rfl⟩

lemma xLam_mem_VY (lam : ℂ) : xLam lam ∈ VY := by
  change xLam lam ∈ Proj.basicOpen cuspGraded cY
  rw [← Proj.opensRange_awayι cuspGraded cY cY_mem Nat.one_pos]
  exact ⟨Spec.map (CommRingCat.ofHom
    (algebraMap (HomogeneousLocalization.Away cuspGraded cY) (Rlam lam)))
    (IsLocalRing.closedPoint (CommRingCat.of (Rlam lam))), rfl⟩

lemma xGen_mem_VZY : xGen ∈ VZY := by
  rw [VZY_eq_inf]
  exact ⟨xGen_mem_of_xCusp_mem xCusp_mem_VZ, xGen_mem_of_xLam_mem 0 (xLam_mem_VY 0)⟩

lemma appLE_top_top {X Y : Scheme.{0}} (f : X ⟶ Y) (e : ⊤ ≤ f ⁻¹ᵁ ⊤) :
    f.appLE ⊤ ⊤ e = f.appTop := by
  dsimp only [Scheme.Hom.appLE, Scheme.Hom.appTop]
  change f.app ⊤ ≫ X.presheaf.map (𝟙 _) = f.app ⊤
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

lemma appLE_of_eq_id {X : Scheme.{0}} {k : X ⟶ X} (hk : k = 𝟙 X)
    (U V : X.Opens) (e : V ≤ k ⁻¹ᵁ U) (e' : V ≤ U) :
    k.appLE U V e = X.presheaf.map (homOfLE e').op := by
  subst hk
  rw [Scheme.Hom.appLE, Scheme.Hom.id_app]
  change 𝟙 Γ(X, U) ≫ X.presheaf.map (homOfLE e').op = X.presheaf.map (homOfLE e').op
  exact Category.id_comp _

/-- Naturality of `germ ≫ stalkClosedPointTo` under precomposition with `Spec.map ψ`. -/
lemma germ_stalkClosedPointTo_specMap_comp {X : Scheme.{0}} {R S : CommRingCat.{0}}
    [IsLocalRing R] [IsLocalRing S] (ψ : R ⟶ S) (φ : Spec R ⟶ X)
    (V : X.Opens) (hV : φ (IsLocalRing.closedPoint R) ∈ V)
    (hVS : (Spec.map ψ ≫ φ) (IsLocalRing.closedPoint S) ∈ V) :
    X.presheaf.germ V _ hVS ≫ Scheme.stalkClosedPointTo (Spec.map ψ ≫ φ) =
      X.presheaf.germ V _ hV ≫ Scheme.stalkClosedPointTo φ ≫ ψ := by
  rw [Scheme.germ_stalkClosedPointTo, Scheme.germ_stalkClosedPointTo_assoc]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom, Category.assoc]
  have htopR : φ ⁻¹ᵁ V = ⊤ := Scheme.preimage_eq_top_of_closedPoint_mem φ hV
  have htopS : Spec.map ψ ⁻¹ᵁ φ ⁻¹ᵁ V = ⊤ :=
    Scheme.preimage_eq_top_of_closedPoint_mem (Spec.map ψ ≫ φ) hVS
  change (φ.app V ≫ (Spec.map ψ).app (φ ⁻¹ᵁ V)) ≫
      (Spec S).presheaf.map (eqToHom htopS.symm).op ≫ (Scheme.ΓSpecIso S).hom = _
  rw [Category.assoc]
  congr 1
  have h1 : (Spec.map ψ).app (φ ⁻¹ᵁ V) ≫ (Spec S).presheaf.map (eqToHom htopS.symm).op =
      (Spec R).presheaf.map (eqToHom htopR.symm).op ≫ (Spec.map ψ).appTop := by
    have ha : (Spec.map ψ).app (φ ⁻¹ᵁ V) ≫ (Spec S).presheaf.map (eqToHom htopS.symm).op =
        (Spec.map ψ).appLE (φ ⁻¹ᵁ V) ⊤ htopS.ge := rfl
    have hb : (Spec R).presheaf.map (eqToHom htopR.symm).op ≫ (Spec.map ψ).appTop =
        (Spec.map ψ).appLE (φ ⁻¹ᵁ V) ⊤ htopS.ge := by
      rw [← appLE_top_top (Spec.map ψ) (le_of_eq (TopologicalSpace.Opens.map_top _).symm),
        Scheme.Hom.map_appLE]
    exact ha.trans hb.symm
  rw [reassoc_of% h1, ← Scheme.ΓSpecIso_naturality]

/-- Key compatibility: `awayToSection` followed by `awayι.appLE` is `(ΓSpecIso _).inv`. -/
lemma awayToSection_comp_awayι_appLE {m : ℕ} {f : CuspRing} (hf : f ∈ cuspGraded m) (hm : 0 < m)
    (e : ⊤ ≤ Proj.awayι cuspGraded f hf hm ⁻¹ᵁ Proj.basicOpen cuspGraded f) :
    Proj.awayToSection cuspGraded f ≫
      (Proj.awayι cuspGraded f hf hm).appLE (Proj.basicOpen cuspGraded f) ⊤ e =
      (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away cuspGraded f))).inv := by
  have htop : (Proj.basicOpenToSpec cuspGraded f).appTop =
      (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away cuspGraded f))).hom ≫
        Proj.awayToSection cuspGraded f ≫ (Proj.basicOpen cuspGraded f).topIso.inv :=
    Proj.basicOpenToSpec_app_top cuspGraded f
  have hsplit : (Proj.awayι cuspGraded f hf hm).appLE (Proj.basicOpen cuspGraded f) ⊤ e =
      (Proj.basicOpen cuspGraded f).ι.appLE (Proj.basicOpen cuspGraded f) ⊤
        (le_of_eq (Proj.basicOpen cuspGraded f).ι_preimage_self.symm) ≫
      (Proj.basicOpenIsoSpec cuspGraded f hf hm).inv.appLE ⊤ ⊤
        (le_of_eq (TopologicalSpace.Opens.map_top _).symm) :=
    (Scheme.Hom.appLE_comp_appLE (Proj.basicOpenIsoSpec cuspGraded f hf hm).inv
      (Proj.basicOpen cuspGraded f).ι (Proj.basicOpen cuspGraded f) ⊤ ⊤ _ _).symm
  rw [hsplit, ← Category.assoc]
  have hιtop : (Proj.basicOpen cuspGraded f).ι.appLE (Proj.basicOpen cuspGraded f) ⊤
      (le_of_eq (Proj.basicOpen cuspGraded f).ι_preimage_self.symm) =
      (Proj.basicOpen cuspGraded f).topIso.inv := by
    rw [Scheme.Hom.appLE, Scheme.Opens.ι_app_self, Scheme.Opens.topIso_inv]
    have hmap : ∀ {U₁ U₂ U₃ : Xcusp.Opens} (h1 : U₂ ≤ U₁) (h2 : U₃ ≤ U₂),
        Xcusp.presheaf.map (homOfLE h1).op ≫ Xcusp.presheaf.map (homOfLE h2).op =
          Xcusp.presheaf.map (homOfLE (h2.trans h1)).op :=
      fun _ _ => (CategoryTheory.Functor.map_comp _ _ _).symm
    exact hmap _ _
  rw [hιtop, appLE_top_top, Category.assoc]
  have hhom_inv : (Proj.basicOpenToSpec cuspGraded f).appTop ≫
      (Proj.basicOpenIsoSpec cuspGraded f hf hm).inv.appTop = 𝟙 _ := by
    change (Proj.basicOpenIsoSpec cuspGraded f hf hm).hom.appTop ≫
      (Proj.basicOpenIsoSpec cuspGraded f hf hm).inv.appTop = 𝟙 _
    rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
  rw [htop, Category.assoc, Category.assoc] at hhom_inv
  have hres := congrArg ((Scheme.ΓSpecIso _).inv ≫ ·) hhom_inv
  simpa only [Iso.inv_hom_id_assoc, Category.comp_id] using hres

/-- Pulling back `awayToSection` to `Spec S` along `Spec.map ψ ≫ awayι` equals `ψ`. -/
lemma awayToSection_germ_stalkClosedPointTo {m : ℕ} {f : CuspRing}
    (hf : f ∈ cuspGraded m) (hm : 0 < m)
    {S : CommRingCat.{0}} [IsLocalRing S]
    (ψ : CommRingCat.of (HomogeneousLocalization.Away cuspGraded f) ⟶ S)
    (hmem : (Spec.map ψ ≫ Proj.awayι cuspGraded f hf hm) (IsLocalRing.closedPoint S) ∈
      Proj.basicOpen cuspGraded f) :
    Proj.awayToSection cuspGraded f ≫
      Xcusp.presheaf.germ (Proj.basicOpen cuspGraded f) _ hmem ≫
      Scheme.stalkClosedPointTo (Spec.map ψ ≫ Proj.awayι cuspGraded f hf hm) = ψ := by
  rw [Scheme.germ_stalkClosedPointTo]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom]
  have htopS : Spec.map ψ ⁻¹ᵁ Proj.awayι cuspGraded f hf hm ⁻¹ᵁ Proj.basicOpen cuspGraded f = ⊤ :=
    Scheme.preimage_eq_top_of_closedPoint_mem (Spec.map ψ ≫ Proj.awayι cuspGraded f hf hm) hmem
  change Proj.awayToSection cuspGraded f ≫
      ((Proj.awayι cuspGraded f hf hm).app (Proj.basicOpen cuspGraded f) ≫
        (Spec.map ψ).app (Proj.awayι cuspGraded f hf hm ⁻¹ᵁ Proj.basicOpen cuspGraded f)) ≫
      (Spec S).presheaf.map (eqToHom htopS.symm).op ≫ (Scheme.ΓSpecIso S).hom = ψ
  have he : ⊤ ≤ Proj.awayι cuspGraded f hf hm ⁻¹ᵁ Proj.basicOpen cuspGraded f := by
    rw [← Proj.opensRange_awayι cuspGraded f hf hm]
    exact le_of_eq (Scheme.Hom.preimage_opensRange _).symm
  have hnat : (Proj.awayι cuspGraded f hf hm).app (Proj.basicOpen cuspGraded f) ≫
      (Spec.map ψ).app (Proj.awayι cuspGraded f hf hm ⁻¹ᵁ Proj.basicOpen cuspGraded f) ≫
      (Spec S).presheaf.map (eqToHom htopS.symm).op =
      (Proj.awayι cuspGraded f hf hm).appLE (Proj.basicOpen cuspGraded f) ⊤ he ≫
      (Spec.map ψ).appTop := by
    rw [Scheme.Hom.appLE, Category.assoc]
    congr 1
  rw [Category.assoc ((Proj.awayι cuspGraded f hf hm).app _), reassoc_of% hnat,
    ← Category.assoc (Proj.awayToSection cuspGraded f),
    awayToSection_comp_awayι_appLE hf hm he, ← Category.assoc,
    ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Evaluation of sections on any open `V` containing `xGen` into `RatFunc ℂ`. -/
noncomputable def toRatFunc (V : Xcusp.Opens) (hV : xGen ∈ V) : Γ(Xcusp, V) →+* RatFunc ℂ :=
  (Xcusp.presheaf.germ V xGen hV ≫ Scheme.stalkClosedPointTo phiGen).hom

noncomputable def toAcusp (V : Xcusp.Opens) (hV : xCusp ∈ V) : Γ(Xcusp, V) →+* Acusp :=
  (Xcusp.presheaf.germ V xCusp hV ≫ Scheme.stalkClosedPointTo phiCusp).hom

noncomputable def toRlam (lam : ℂ) (V : Xcusp.Opens) (hV : xLam lam ∈ V) :
    Γ(Xcusp, V) →+* Rlam lam :=
  (Xcusp.presheaf.germ V (xLam lam) hV ≫ Scheme.stalkClosedPointTo (phiLam lam)).hom

lemma toRatFunc_res {U V : Xcusp.Opens} (h : V ≤ U) (hV : xGen ∈ V) (s : Γ(Xcusp, U)) :
    toRatFunc V hV (resHom Xcusp h s) = toRatFunc U (h hV) s := by
  dsimp [toRatFunc, resHom]
  change (Xcusp.presheaf.map (homOfLE h).op ≫
    Xcusp.presheaf.germ V xGen hV ≫ Scheme.stalkClosedPointTo phiGen).hom s = _
  rw [← Category.assoc, TopCat.Presheaf.germ_res]
  rfl

lemma toRatFunc_eq_acusp {V : Xcusp.Opens} (hV : xCusp ∈ V) (s : Γ(Xcusp, V)) :
    toRatFunc V (xGen_mem_of_xCusp_mem hV) s = acuspToRatFunc (toAcusp V hV s) := by
  dsimp [toRatFunc, toAcusp]
  have h2 : (Spec.map (CommRingCat.ofHom acuspToRatFunc) ≫ phiCusp)
      (IsLocalRing.closedPoint (CommRingCat.of (RatFunc ℂ))) ∈ V := by
    rw [← phiGen_eq_comp_phiCusp]; exact xGen_mem_of_xCusp_mem hV
  have h' : Xcusp.presheaf.germ V xGen (xGen_mem_of_xCusp_mem hV) ≫
      Scheme.stalkClosedPointTo phiGen =
      Xcusp.presheaf.germ V xCusp hV ≫ Scheme.stalkClosedPointTo phiCusp ≫
        CommRingCat.ofHom acuspToRatFunc :=
    (germ_stalkClosedPointTo_eq phiGen_eq_comp_phiCusp V (xGen_mem_of_xCusp_mem hV) h2).trans
      (germ_stalkClosedPointTo_specMap_comp (CommRingCat.ofHom acuspToRatFunc) phiCusp V hV h2)
  exact congrArg (fun f : Γ(Xcusp, V) ⟶ CommRingCat.of (RatFunc ℂ) => f.hom s) h'

lemma toRatFunc_eq_rlam (lam : ℂ) {V : Xcusp.Opens} (hV : xLam lam ∈ V) (s : Γ(Xcusp, V)) :
    toRatFunc V (xGen_mem_of_xLam_mem lam hV) s = rlamToRatFunc lam (toRlam lam V hV s) := by
  dsimp [toRatFunc, toRlam]
  have h2 : (Spec.map (CommRingCat.ofHom (rlamToRatFunc lam)) ≫ phiLam lam)
      (IsLocalRing.closedPoint (CommRingCat.of (RatFunc ℂ))) ∈ V := by
    rw [← phiGen_eq_comp_phiLam lam]; exact xGen_mem_of_xLam_mem lam hV
  have h' : Xcusp.presheaf.germ V xGen (xGen_mem_of_xLam_mem lam hV) ≫
      Scheme.stalkClosedPointTo phiGen =
      Xcusp.presheaf.germ V (xLam lam) hV ≫ Scheme.stalkClosedPointTo (phiLam lam) ≫
        CommRingCat.ofHom (rlamToRatFunc lam) :=
    (germ_stalkClosedPointTo_eq (phiGen_eq_comp_phiLam lam) V
      (xGen_mem_of_xLam_mem lam hV) h2).trans
      (germ_stalkClosedPointTo_specMap_comp (CommRingCat.ofHom (rlamToRatFunc lam))
        (phiLam lam) V hV h2)
  exact congrArg (fun f : Γ(Xcusp, V) ⟶ CommRingCat.of (RatFunc ℂ) => f.hom s) h'

lemma phiGen_comp_fXcusp :
    phiGen ≫ fXcusp = Spec.map (CommRingCat.ofHom (algebraMap ℂ (RatFunc ℂ))) := by
  dsimp [phiGen, awayZ, fXcusp]
  rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext c
  change psiZ (HomogeneousLocalization.fromZeroRingHom cuspGraded _ (cToCuspZero.hom c)) =
    algebraMap ℂ (RatFunc ℂ) c
  rw [psiZ, RingHom.comp_apply]
  have h1 : HomogeneousLocalization.fromZeroRingHom cuspGraded (Submonoid.powers cZ)
      (cToCuspZero.hom c) =
      HomogeneousLocalization.mk ⟨0, cToCuspZero.hom c, ⟨cZ ^ 0, by simp [SetLike.one_mem_graded]⟩,
        show cZ ^ 0 ∈ Submonoid.powers cZ from ⟨0, rfl⟩⟩ := rfl
  rw [h1, evZ_mk]
  change algebraMap (Polynomial ℂ) (RatFunc ℂ) (evalV1 (algebraMap ℂ CuspRing c)) = _
  rw [evalV1_algebraMap]
  rfl

lemma toRatFunc_kAlgMap (V : Xcusp.Opens) (hV : xGen ∈ V) (c : ℂ) :
    toRatFunc V hV (kAlgMap fXcusp V c) = algebraMap ℂ (RatFunc ℂ) c := by
  have h : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ fXcusp.appTop ≫
      Xcusp.presheaf.map (homOfLE le_top).op ≫
      Xcusp.presheaf.germ V xGen hV ≫ Scheme.stalkClosedPointTo phiGen =
      CommRingCat.ofHom (algebraMap ℂ (RatFunc ℂ)) := by
    rw [TopCat.Presheaf.germ_res_assoc, Scheme.germ_stalkClosedPointTo]
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom]
    have hcomp : fXcusp.appTop ≫ phiGen.app ⊤ ≫
        (Spec (CommRingCat.of (RatFunc ℂ))).presheaf.map
          (eqToHom (Scheme.preimage_eq_top_of_closedPoint_mem (U := ⊤) phiGen trivial).symm).op =
        (phiGen ≫ fXcusp).appTop := by
      rw [Scheme.Hom.comp_appTop]
      congr 1
    rw [reassoc_of% hcomp, phiGen_comp_fXcusp, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg (fun f : CommRingCat.of ℂ ⟶ CommRingCat.of (RatFunc ℂ) => f.hom c) h

/-- Evaluation of Kähler differential sections `Ω¹_{Xcusp/ℂ}(V) →+ RatFunc ℂ`. -/
noncomputable def evalOmegaLinear (V : Xcusp.Opens) (hV : xGen ∈ V) :
    letI : Algebra ℂ Γ(Xcusp, V) := kAlgebra fXcusp V
    letI : Algebra Γ(Xcusp, V) (RatFunc ℂ) := RingHom.toAlgebra (toRatFunc V hV)
    OmegaSec fXcusp V →ₗ[Γ(Xcusp, V)] RatFunc ℂ :=
  letI : Algebra ℂ Γ(Xcusp, V) := kAlgebra fXcusp V
  letI : Algebra Γ(Xcusp, V) (RatFunc ℂ) := RingHom.toAlgebra (toRatFunc V hV)
  letI : IsScalarTower ℂ Γ(Xcusp, V) (RatFunc ℂ) :=
    IsScalarTower.of_algebraMap_eq (fun c => (toRatFunc_kAlgMap V hV c).symm)
  let D : Derivation ℂ Γ(Xcusp, V) (RatFunc ℂ) :=
    { toFun := fun s => ratDeriv (toRatFunc V hV s)
      map_add' := fun a b => by rw [map_add, Derivation.map_add]
      map_smul' := fun c a => by
        change ratDeriv (toRatFunc V hV (kAlgMap fXcusp V c * a)) = c • ratDeriv (toRatFunc V hV a)
        rw [map_mul, toRatFunc_kAlgMap, ← Algebra.smul_def, Derivation.map_smul]
      map_one_eq_zero' := by
        change ratDeriv (toRatFunc V hV 1) = 0
        rw [map_one, Derivation.map_one_eq_zero]
      leibniz' := fun a b => by
        change ratDeriv (toRatFunc V hV (a * b)) =
          toRatFunc V hV a * ratDeriv (toRatFunc V hV b) +
            toRatFunc V hV b * ratDeriv (toRatFunc V hV a)
        rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul] }
  D.liftKaehlerDifferential

noncomputable def evalOmega (V : Xcusp.Opens) (hV : xGen ∈ V) :
    OmegaSec fXcusp V →+ RatFunc ℂ :=
  (evalOmegaLinear V hV).toAddMonoidHom

lemma evalOmega_D (V : Xcusp.Opens) (hV : xGen ∈ V) (s : Γ(Xcusp, V)) :
    letI : Algebra ℂ Γ(Xcusp, V) := kAlgebra fXcusp V
    evalOmega V hV (KaehlerDifferential.D ℂ Γ(Xcusp, V) s) = ratDeriv (toRatFunc V hV s) := by
  let : Algebra ℂ Γ(Xcusp, V) := kAlgebra fXcusp V
  let : Algebra Γ(Xcusp, V) (RatFunc ℂ) := RingHom.toAlgebra (toRatFunc V hV)
  let : IsScalarTower ℂ Γ(Xcusp, V) (RatFunc ℂ) :=
    IsScalarTower.of_algebraMap_eq (fun c => (toRatFunc_kAlgMap V hV c).symm)
  exact Derivation.liftKaehlerDifferential_comp_D _ s

lemma evalOmega_smul (V : Xcusp.Opens) (hV : xGen ∈ V) (a : Γ(Xcusp, V))
    (ω : OmegaSec fXcusp V) :
    evalOmega V hV (a • ω) = toRatFunc V hV a * evalOmega V hV ω := by
  let : Algebra ℂ Γ(Xcusp, V) := kAlgebra fXcusp V
  let : Algebra Γ(Xcusp, V) (RatFunc ℂ) := RingHom.toAlgebra (toRatFunc V hV)
  exact LinearMap.map_smul (evalOmegaLinear V hV) a ω

lemma evalOmega_dlog (V : Xcusp.Opens) (hV : xGen ∈ V) (u : (Γ(Xcusp, V))ˣ) :
    evalOmega V hV (dlogSec fXcusp V u) =
      ratDeriv (toRatFunc V hV u.val) / toRatFunc V hV u.val := by
  dsimp [dlogSec]
  rw [evalOmega_smul, evalOmega_D]
  have hinv : toRatFunc V hV (u⁻¹ : (Γ(Xcusp, V))ˣ).val = (toRatFunc V hV u.val)⁻¹ := by
    have hmul : toRatFunc V hV (u⁻¹ : (Γ(Xcusp, V))ˣ).val * toRatFunc V hV u.val = 1 := by
      rw [← map_mul, u.inv_mul, map_one]
    exact eq_inv_of_mul_eq_one_left hmul
  rw [hinv, inv_mul_eq_div]

lemma evalOmega_resOmega {U V : Xcusp.Opens} (h : V ≤ U) (hV : xGen ∈ V)
    (ω : OmegaSec fXcusp U) :
    evalOmega V hV (resOmega fXcusp h ω) = evalOmega U (h hV) ω := by
  let : Algebra ℂ Γ(Xcusp, U) := kAlgebra fXcusp U
  let : Algebra ℂ Γ(Xcusp, V) := kAlgebra fXcusp V
  let : Algebra Γ(Xcusp, U) Γ(Xcusp, V) := RingHom.toAlgebra (resHom Xcusp h)
  have hcomp :
      Xcusp.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ Xcusp.presheaf.map (homOfLE h).op =
        Xcusp.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op := by
    rw [← Functor.map_comp]; rfl
  let : IsScalarTower ℂ Γ(Xcusp, U) Γ(Xcusp, V) :=
    IsScalarTower.of_algebraMap_eq (fun c => by
      change kAlgMap fXcusp V c = resHom Xcusp h (kAlgMap fXcusp U c)
      dsimp [kAlgMap, resHom]
      simp only [CommRingCat.comp_apply, ← hcomp])
  let : SMulCommClass ℂ Γ(Xcusp, U) Γ(Xcusp, V) :=
    ⟨fun c a b => by
      rw [Algebra.smul_def c (a • b), Algebra.smul_def a b, mul_left_comm,
        ← Algebra.smul_def c b, ← Algebra.smul_def a (c • b)]⟩
  have hmem : ω ∈ Submodule.span Γ(Xcusp, U)
      (Set.range (KaehlerDifferential.D ℂ Γ(Xcusp, U))) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  refine Submodule.span_induction (p := fun ω _ =>
      evalOmega V hV (resOmega fXcusp h ω) = evalOmega U (h hV) ω) ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨s, rfl⟩
    have hresD : resOmega fXcusp h (KaehlerDifferential.D ℂ Γ(Xcusp, U) s) =
        KaehlerDifferential.D ℂ Γ(Xcusp, V) (resHom Xcusp h s) :=
      KaehlerDifferential.map_D ℂ ℂ Γ(Xcusp, U) Γ(Xcusp, V) s
    rw [hresD, evalOmega_D, evalOmega_D, toRatFunc_res]
  · simp
  · intro x y _ _ hx hy
    rw [map_add, map_add, map_add, hx, hy]
  · intro a x _ hx
    have hsm : resOmega fXcusp h (a • x) = resHom Xcusp h a • resOmega fXcusp h x := by
      dsimp [resOmega]
      change KaehlerDifferential.map ℂ ℂ Γ(Xcusp, U) Γ(Xcusp, V) (a • x) = _
      rw [LinearMap.map_smul, ← algebraMap_smul Γ(Xcusp, V)]
      rfl
    rw [hsm, evalOmega_smul, evalOmega_smul, toRatFunc_res, hx]

lemma evalOmega_cuspVanishing {V : Xcusp.Opens} (hV : xCusp ∈ V) (ω : OmegaSec fXcusp V) :
    CuspVanishing (evalOmega V (xGen_mem_of_xCusp_mem hV) ω) := by
  let : Algebra ℂ Γ(Xcusp, V) := kAlgebra fXcusp V
  have hmem : ω ∈ Submodule.span Γ(Xcusp, V)
      (Set.range (KaehlerDifferential.D ℂ Γ(Xcusp, V))) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  refine Submodule.span_induction (p := fun ω _ =>
      CuspVanishing (evalOmega V (xGen_mem_of_xCusp_mem hV) ω)) ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨s, rfl⟩
    rw [evalOmega_D, toRatFunc_eq_acusp hV]
    exact cuspVanishing_ratDeriv_acuspToRatFunc _
  · rw [map_zero]; exact cuspVanishing_zero
  · intro x y _ _ hx hy; rw [map_add]; exact cuspVanishing_add hx hy
  · intro a x _ hx
    rw [evalOmega_smul, toRatFunc_eq_acusp hV]
    exact cuspVanishing_mul_of_regularAt0 (regularAt0_acuspToRatFunc _) hx

lemma evalOmega_regularAt (lam : ℂ) {V : Xcusp.Opens} (hV : xLam lam ∈ V)
    (ω : OmegaSec fXcusp V) :
    RegularAt lam
      (invRatFuncHom (-(RatFunc.X ^ 2 * evalOmega V (xGen_mem_of_xLam_mem lam hV) ω))) := by
  let : Algebra ℂ Γ(Xcusp, V) := kAlgebra fXcusp V
  have hmem : ω ∈ Submodule.span Γ(Xcusp, V)
      (Set.range (KaehlerDifferential.D ℂ Γ(Xcusp, V))) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  refine Submodule.span_induction (p := fun ω _ =>
      RegularAt lam
        (invRatFuncHom (-(RatFunc.X ^ 2 * evalOmega V (xGen_mem_of_xLam_mem lam hV) ω))))
      ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨s, rfl⟩
    rw [evalOmega_D, toRatFunc_eq_rlam lam hV]
    exact regularAt_inv_ratDeriv_rlamToRatFunc lam _
  · simp only [map_zero, mul_zero, neg_zero]; exact regularAt_zero lam
  · intro x y _ _ hx hy
    rw [map_add, mul_add, neg_add, map_add]
    exact regularAt_add hx hy
  · intro a x _ hx
    rw [evalOmega_smul, toRatFunc_eq_rlam lam hV]
    have hrew : -(RatFunc.X ^ 2 *
        (rlamToRatFunc lam (toRlam lam V hV a) *
          evalOmega V (xGen_mem_of_xLam_mem lam hV) x)) =
        rlamToRatFunc lam (toRlam lam V hV a) *
          (-(RatFunc.X ^ 2 * evalOmega V (xGen_mem_of_xLam_mem lam hV) x)) := by
      rw [mul_left_comm, mul_neg]
    rw [hrew, map_mul]
    exact regularAt_mul (regularAt_inv_rlamToRatFunc lam _) hx

/-! ### 4D. The `IsTrivialOnX` invariant on `H1Omega fXcusp` -/

def IsTrivialOnX (c : CechCocycleOmega fXcusp) : Prop :=
  ∃ F : c.cov.I → RatFunc ℂ,
    (∀ i j, (h : xGen ∈ c.cov.U i ⊓ c.cov.U j) → evalOmega _ h (c.ω i j) = F i - F j) ∧
    (∀ i, xCusp ∈ c.cov.U i → CuspVanishing (F i)) ∧
    (∀ (lam : ℂ) (i : c.cov.I), xLam lam ∈ c.cov.U i →
      RegularAt lam (invRatFuncHom (-(RatFunc.X ^ 2 * F i))))

lemma equivOmega_symm {a b : CechCocycleOmega fXcusp} (h : EquivOmega fXcusp a b) :
    EquivOmega fXcusp b a := by
  rcases h with ⟨W, τ₁, hτ₁, τ₂, hτ₂, η, hEq⟩
  refine ⟨W, τ₂, hτ₂, τ₁, hτ₁, fun w => -η w, fun u v => ?_⟩
  have he := hEq u v
  rw [map_neg, map_neg]
  apply eq_of_sub_eq_zero
  have h0 : -(resOmega fXcusp (inf_le_inf (hτ₁ u) (hτ₁ v)) (a.ω (τ₁ u) (τ₁ v)) +
      resOmega fXcusp inf_le_right (η v) -
      (resOmega fXcusp inf_le_left (η u) +
        resOmega fXcusp (inf_le_inf (hτ₂ u) (hτ₂ v)) (b.ω (τ₂ u) (τ₂ v)))) = 0 := by
    rw [sub_eq_zero.mpr he, neg_zero]
  rw [← h0]
  abel

lemma isTrivialOnX_of_equivOmega {a b : CechCocycleOmega fXcusp}
    (heq : EquivOmega fXcusp a b) (ha : IsTrivialOnX a) : IsTrivialOnX b := by
  classical
  rcases heq with ⟨W, τ₁, hτ₁, τ₂, hτ₂, η, hEq⟩
  rcases ha with ⟨Fa, hFa_coc, hFa_cusp, hFa_lam⟩
  let G : W.I → RatFunc ℂ := fun w =>
    Fa (τ₁ w) - if hw : xGen ∈ W.U w then evalOmega (W.U w) hw (η w) else 0
  have hG_coc : ∀ u v (hu : xGen ∈ W.U u) (hv : xGen ∈ W.U v),
      evalOmega (b.cov.U (τ₂ u) ⊓ b.cov.U (τ₂ v)) ⟨hτ₂ u hu, hτ₂ v hv⟩ (b.ω (τ₂ u) (τ₂ v)) =
        G u - G v := by
    intro u v hu hv
    have huv : xGen ∈ W.U u ⊓ W.U v := ⟨hu, hv⟩
    have h0 := congrArg (evalOmega (W.U u ⊓ W.U v) huv) (hEq u v)
    rw [map_add, map_add, evalOmega_resOmega, evalOmega_resOmega, evalOmega_resOmega,
      evalOmega_resOmega, hFa_coc (τ₁ u) (τ₁ v) ⟨hτ₁ u hu, hτ₁ v hv⟩] at h0
    dsimp only [G]
    rw [dif_pos hu, dif_pos hv]
    linear_combination -h0
  have hG_cusp : ∀ w, xCusp ∈ W.U w → CuspVanishing (G w) := by
    intro w hw
    dsimp only [G]
    rw [dif_pos (xGen_mem_of_xCusp_mem hw)]
    exact cuspVanishing_sub (hFa_cusp (τ₁ w) (hτ₁ w hw)) (evalOmega_cuspVanishing hw (η w))
  have hG_lam : ∀ lam w, xLam lam ∈ W.U w →
      RegularAt lam (invRatFuncHom (-(RatFunc.X ^ 2 * G w))) := by
    intro lam w hw
    dsimp only [G]
    rw [dif_pos (xGen_mem_of_xLam_mem lam hw)]
    have hrew : -(RatFunc.X ^ 2 *
        (Fa (τ₁ w) - evalOmega (W.U w) (xGen_mem_of_xLam_mem lam hw) (η w))) =
        -(RatFunc.X ^ 2 * Fa (τ₁ w)) -
          -(RatFunc.X ^ 2 * evalOmega (W.U w) (xGen_mem_of_xLam_mem lam hw) (η w)) := by
      rw [mul_sub, neg_sub, sub_neg_eq_add, neg_add_eq_sub]
    rw [hrew, map_sub]
    exact regularAt_sub (hFa_lam lam (τ₁ w) (hτ₁ w hw)) (evalOmega_regularAt lam hw (η w))
  obtain ⟨w₀, hw₀⟩ := W.covers xGen
  let Fb : b.cov.I → RatFunc ℂ := fun j =>
    if hj : xGen ∈ b.cov.U j then
      G w₀ + evalOmega (b.cov.U j ⊓ b.cov.U (τ₂ w₀)) ⟨hj, hτ₂ w₀ hw₀⟩ (b.ω j (τ₂ w₀))
    else 0
  have hFb_indep : ∀ (w : W.I) (hw : xGen ∈ W.U w) (j : b.cov.I) (hj : xGen ∈ b.cov.U j),
      Fb j = G w + evalOmega (b.cov.U j ⊓ b.cov.U (τ₂ w)) ⟨hj, hτ₂ w hw⟩ (b.ω j (τ₂ w)) := by
    intro w hw j hj
    dsimp only [Fb]
    rw [dif_pos hj]
    have h3 : xGen ∈ (b.cov.U j ⊓ b.cov.U (τ₂ w)) ⊓ b.cov.U (τ₂ w₀) :=
      ⟨⟨hj, hτ₂ w hw⟩, hτ₂ w₀ hw₀⟩
    have hc := congrArg (evalOmega _ h3) (b.cocycle j (τ₂ w) (τ₂ w₀))
    rw [map_add, evalOmega_resOmega, evalOmega_resOmega, evalOmega_resOmega,
      hG_coc w w₀ hw hw₀] at hc
    linear_combination -hc
  refine ⟨Fb, ?_, ?_, ?_⟩
  · intro i j hij
    have hi : xGen ∈ b.cov.U i := hij.1
    have hj : xGen ∈ b.cov.U j := hij.2
    have h3 : xGen ∈ (b.cov.U i ⊓ b.cov.U j) ⊓ b.cov.U (τ₂ w₀) := ⟨hij, hτ₂ w₀ hw₀⟩
    have hc := congrArg (evalOmega _ h3) (b.cocycle i j (τ₂ w₀))
    rw [map_add, evalOmega_resOmega, evalOmega_resOmega, evalOmega_resOmega] at hc
    dsimp only [Fb]
    rw [dif_pos hi, dif_pos hj]
    linear_combination hc
  · intro j hj
    obtain ⟨w, hw⟩ := W.covers xCusp
    rw [hFb_indep w (xGen_mem_of_xCusp_mem hw) j (xGen_mem_of_xCusp_mem hj)]
    exact cuspVanishing_add (hG_cusp w hw)
      (evalOmega_cuspVanishing (⟨hj, hτ₂ w hw⟩ : xCusp ∈ b.cov.U j ⊓ b.cov.U (τ₂ w)) _)
  · intro lam j hj
    obtain ⟨w, hw⟩ := W.covers (xLam lam)
    rw [hFb_indep w (xGen_mem_of_xLam_mem lam hw) j (xGen_mem_of_xLam_mem lam hj),
      mul_add, neg_add, map_add]
    exact regularAt_add (hG_lam lam w hw)
      (evalOmega_regularAt lam (⟨hj, hτ₂ w hw⟩ : xLam lam ∈ b.cov.U j ⊓ b.cov.U (τ₂ w)) _)

/-- `IsTrivialOnX` descends to a well-defined predicate on `H1Omega fXcusp`. -/
def IsTrivialH1 : H1Omega fXcusp → Prop :=
  Quot.lift IsTrivialOnX (fun _ _ h =>
    propext ⟨isTrivialOnX_of_equivOmega h, isTrivialOnX_of_equivOmega (equivOmega_symm h)⟩)

/-! ### 4E. The family of line bundles `L_fam` on `P = Xcusp ×_ℂ Scurve` -/

noncomputable abbrev Pprod : Scheme.{0} := pullback fXcusp fScurve
noncomputable abbrev pX : Pprod ⟶ Xcusp := pullback.fst fXcusp fScurve
noncomputable abbrev pS : Pprod ⟶ Scurve := pullback.snd fXcusp fScurve

instance instIsAffineHomFScurve : IsAffineHom fScurve := inferInstance
instance instIsAffineHomPX : IsAffineHom pX :=
  isAffineHom_isStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback fXcusp fScurve).flip (inferInstance : IsAffineHom fScurve)

noncomputable abbrev PZ : Pprod.Opens := pX ⁻¹ᵁ VZ
noncomputable abbrev PY : Pprod.Opens := pX ⁻¹ᵁ VY
noncomputable abbrev PZY : Pprod.Opens := pX ⁻¹ᵁ VZY

lemma isAffineOpen_PZ : IsAffineOpen PZ :=
  (Proj.isAffineOpen_basicOpen cuspGraded cZ cZ_mem Nat.one_pos).preimage pX

lemma isAffineOpen_PY : IsAffineOpen PY :=
  (Proj.isAffineOpen_basicOpen cuspGraded cY cY_mem Nat.one_pos).preimage pX

/-- `a_x = cX / cZ` (`= t²`) in `Away cuspGraded cZ`. -/
noncomputable def aX : HomogeneousLocalization.Away cuspGraded cZ :=
  HomogeneousLocalization.mk ⟨1, ⟨cX, cX_mem⟩, ⟨cZ, cZ_mem⟩,
    show cZ ∈ Submonoid.powers cZ from ⟨1, pow_one cZ⟩⟩

/-- `a_y = cY / cZ` (`= t³`) in `Away cuspGraded cZ`. -/
noncomputable def aY : HomogeneousLocalization.Away cuspGraded cZ :=
  HomogeneousLocalization.mk ⟨1, ⟨cY, cY_mem⟩, ⟨cZ, cZ_mem⟩,
    show cZ ∈ Submonoid.powers cZ from ⟨1, pow_one cZ⟩⟩

/-- `a_t = cX² / (cZ * cY)` (`= t`) in `Away cuspGraded (cZ * cY)`. -/
noncomputable def aT : HomogeneousLocalization.Away cuspGraded (cZ * cY) :=
  HomogeneousLocalization.mk ⟨2, ⟨cX ^ 2, by simpa using SetLike.pow_mem_graded 2 cX_mem⟩,
    ⟨cZ * cY, cZ_mul_cY_mem⟩, show cZ * cY ∈ Submonoid.powers (cZ * cY) from ⟨1, pow_one _⟩⟩

lemma evZ_aX : evZ aX = Polynomial.X ^ 2 := by
  have haX : aX = HomogeneousLocalization.mk
      ⟨1, ⟨cX, cX_mem⟩, ⟨cZ ^ 1, by simpa using cZ_mem⟩,
        show cZ ^ 1 ∈ Submonoid.powers cZ from ⟨1, rfl⟩⟩ := by
    apply HomogeneousLocalization.val_injective
    simp [aX]
  rw [haX, evZ_mk 1 ⟨cX, cX_mem⟩ 1 (by simpa using cZ_mem), evalV1_cX]

lemma evZY_aT : evZY aT = RatFunc.X := by
  have haT : aT = HomogeneousLocalization.mk
      ⟨2, ⟨cX ^ 2, by simpa using SetLike.pow_mem_graded 2 cX_mem⟩,
        ⟨(cZ * cY) ^ 1, by simpa using cZ_mul_cY_mem⟩,
        show (cZ * cY) ^ 1 ∈ Submonoid.powers (cZ * cY) from ⟨1, rfl⟩⟩ := by
    apply HomogeneousLocalization.val_injective
    simp [aT]
  rw [haT, evZY_mk 2 ⟨cX ^ 2, _⟩ 1 (by simpa using cZ_mul_cY_mem)]
  rw [map_pow, evalV1_cX, ← pow_mul, map_pow, RatFunc.algebraMap_X]
  have hXne : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  rw [div_eq_iff (pow_ne_zero (3 * 1) hXne)]
  change (RatFunc.X : RatFunc ℂ) ^ 4 = RatFunc.X * RatFunc.X ^ 3
  rw [pow_succ']

lemma loc_mk_cube_eq_sq {A : Type*} [CommRing A] (x y z : A) (h : x ^ 3 = z * y ^ 2) :
    (Localization.mk x (⟨z, ⟨1, pow_one z⟩⟩ : Submonoid.powers z)) ^ 3 =
      (Localization.mk y (⟨z, ⟨1, pow_one z⟩⟩ : Submonoid.powers z)) ^ 2 := by
  rw [Localization.mk_pow, Localization.mk_pow, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_one, SubmonoidClass.coe_pow, one_mul]
  linear_combination z ^ 2 * h

lemma loc_mk_sq_eq_away {A : Type*} [CommRing A] (x y z : A) (h : x ^ 3 = z * y ^ 2) :
    (Localization.mk (x ^ 2) (⟨z * y, ⟨1, pow_one (z * y)⟩⟩ : Submonoid.powers (z * y))) ^ 2 =
      Localization.mk (x * y ^ 1) (⟨(z * y) ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers (z * y)) := by
  rw [Localization.mk_pow, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_one, SubmonoidClass.coe_pow, one_mul, pow_one]
  linear_combination x * (z * y) * h

lemma aX_cube_eq_aY_sq : aX ^ 3 = aY ^ 2 := by
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.val_pow, aX, aY]
  exact loc_mk_cube_eq_sq cX cY cZ cX_cube

lemma aT_sq_eq_awayMap_aX :
    aT ^ 2 = HomogeneousLocalization.awayMap cuspGraded cY_mem (x := cZ * cY) rfl aX := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_pow, aT]
  have h1 : aX = HomogeneousLocalization.mk
      ⟨1, ⟨cX, cX_mem⟩, ⟨cZ ^ 1, by simpa using cZ_mem⟩,
        show cZ ^ 1 ∈ Submonoid.powers cZ from ⟨1, rfl⟩⟩ := by
    apply HomogeneousLocalization.val_injective
    simp [aX]
  rw [h1, HomogeneousLocalization.val_awayMap_mk]
  exact loc_mk_sq_eq_away cX cY cZ cX_cube

noncomputable def xVZ : Γ(Xcusp, VZ) := (Proj.awayToSection cuspGraded cZ) aX
noncomputable def yVZ : Γ(Xcusp, VZ) := (Proj.awayToSection cuspGraded cZ) aY
noncomputable def tVZY : Γ(Xcusp, VZY) := (Proj.awayToSection cuspGraded (cZ * cY)) aT

lemma VZY_le_VZ : VZY ≤ VZ := by rw [VZY_eq_inf]; exact inf_le_left

lemma res_xVZ_eq_tVZY_sq : resHom Xcusp VZY_le_VZ xVZ = tVZY ^ 2 := by
  dsimp [xVZ, tVZY, resHom]
  rw [← map_pow, aT_sq_eq_awayMap_aX]
  have h := Proj.awayMap_awayToSection cuspGraded cY_mem (x := cZ * cY) rfl
  exact (congrArg (fun f : _ ⟶ Γ(Xcusp, VZY) => f.hom aX) h).symm

lemma basicOpen_xVZ_le_VY : Xcusp.basicOpen xVZ ≤ VY := by
  intro p hp
  have hpZ : p ∈ VZ := Xcusp.basicOpen_le xVZ hp
  have hunitX : IsUnit (Xcusp.presheaf.germ VZ p hpZ xVZ) :=
    (Xcusp.mem_basicOpen xVZ p hpZ).mp hp
  have hunitY : IsUnit (Xcusp.presheaf.germ VZ p hpZ yVZ) := by
    have hpow : Xcusp.presheaf.germ VZ p hpZ yVZ ^ 2 =
        Xcusp.presheaf.germ VZ p hpZ xVZ ^ 3 := by
      rw [← map_pow, ← map_pow]
      dsimp [xVZ, yVZ]
      rw [← map_pow, ← map_pow, aX_cube_eq_aY_sq]
    have hsq : IsUnit (Xcusp.presheaf.germ VZ p hpZ yVZ ^ 2) := by
      rw [hpow]; exact hunitX.pow 3
    exact (isUnit_pow_iff (by decide : 2 ≠ 0)).mp hsq
  have hpYopen : p ∈ Xcusp.basicOpen yVZ := (Xcusp.mem_basicOpen yVZ p hpZ).mpr hunitY
  have hrng : p ∈ awayZ.opensRange := by
    change p ∈ (Proj.awayι cuspGraded cZ cZ_mem Nat.one_pos).opensRange
    rw [Proj.opensRange_awayι]; exact hpZ
  rcases hrng with ⟨q, rfl⟩
  have hq : q ∈ awayZ ⁻¹ᵁ Xcusp.basicOpen yVZ := hpYopen
  have he : ⊤ ≤ awayZ ⁻¹ᵁ VZ := by
    change ⊤ ≤ Proj.awayι cuspGraded cZ cZ_mem Nat.one_pos ⁻¹ᵁ Proj.basicOpen cuspGraded cZ
    rw [← Proj.opensRange_awayι cuspGraded cZ cZ_mem Nat.one_pos]
    exact le_of_eq (Scheme.Hom.preimage_opensRange _).symm
  rw [Scheme.preimage_basicOpen] at hq
  have happ : awayZ.app VZ yVZ =
      (Spec (CommRingCat.of (HomogeneousLocalization.Away cuspGraded cZ))).presheaf.map
        (eqToHom (eq_top_iff.mpr he)).op
        ((Scheme.ΓSpecIso _).inv aY) := by
    have h1 := congrArg (fun f : CommRingCat.of (HomogeneousLocalization.Away cuspGraded cZ) ⟶
        Γ(Spec (CommRingCat.of (HomogeneousLocalization.Away cuspGraded cZ)), ⊤) => f.hom aY)
      (awayToSection_comp_awayι_appLE cZ_mem Nat.one_pos he)
    dsimp only [yVZ] at h1 ⊢
    rw [← h1]
    change (awayZ.app VZ) yVZ =
      ((Spec _).presheaf.map (eqToHom (eq_top_iff.mpr he)).op)
        (((Spec _).presheaf.map (homOfLE he).op) ((awayZ.app VZ) yVZ))
    rw [← CommRingCat.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]
    have hid : eqToHom (eq_top_iff.mpr he) ≫ homOfLE he = 𝟙 _ := Subsingleton.elim _ _
    rw [hid, op_id, CategoryTheory.Functor.map_id, CommRingCat.id_apply]
  rw [happ, Scheme.basicOpen_res] at hq
  have hq' : q ∈ (Spec (CommRingCat.of (HomogeneousLocalization.Away cuspGraded cZ))).basicOpen
      ((Scheme.ΓSpecIso _).inv aY) := hq.2
  rw [AlgebraicGeometry.basicOpen_eq_of_affine] at hq'
  have hloc_eq : aY = HomogeneousLocalization.Away.isLocalizationElem cZ_mem cY_mem := by
    apply HomogeneousLocalization.val_injective
    simp [aY, HomogeneousLocalization.Away.isLocalizationElem]
  rw [hloc_eq, ← Proj.awayι_preimage_basicOpen cuspGraded cZ_mem Nat.one_pos cY_mem Nat.one_pos]
    at hq'
  exact hq'

/-- Coordinate `s ∈ Γ(Pprod, ⊤)` pulled back from `Scurve = Spec ℂ[s]`. -/
noncomputable def sTop : Γ(Pprod, ⊤) :=
  pS.appTop ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℂ))).inv Polynomial.X)

noncomputable def sPZ : Γ(Pprod, PZ) := resHom Pprod le_top sTop
noncomputable def xPZ : Γ(Pprod, PZ) := pX.app VZ xVZ
noncomputable def f0 : Γ(Pprod, PZ) := 1 - sPZ ^ 2 * xPZ

noncomputable abbrev U0 : Pprod.Opens := Pprod.basicOpen f0
noncomputable abbrev U1 : Pprod.Opens := PY

lemma isAffineOpen_U0 : IsAffineOpen U0 := isAffineOpen_PZ.basicOpen f0
lemma isAffineOpen_U1 : IsAffineOpen U1 := isAffineOpen_PY

lemma U0_covers_outside_U1 (q : Pprod) (hq1 : q ∉ U1) : q ∈ U0 := by
  have hpY : pX q ∉ VY := hq1
  have hpZ : pX q ∈ VZ := by
    have hcov : pX q ∈ (VZ ⊔ VY : Xcusp.Opens) := by rw [basicOpen_cZ_sup_cY]; trivial
    rcases hcov with h | h
    · exact h
    · exact absurd h hpY
  have hqPZ : q ∈ PZ := hpZ
  rw [U0, Pprod.mem_basicOpen f0 q hqPZ]
  have hnot_x : ¬ IsUnit (Xcusp.presheaf.germ VZ (pX q) hpZ xVZ) := by
    intro hu
    exact hpY (basicOpen_xVZ_le_VY ((Xcusp.mem_basicOpen xVZ (pX q) hpZ).mpr hu))
  have hgerm_x : Pprod.presheaf.germ PZ q hqPZ xPZ =
      pX.stalkMap q (Xcusp.presheaf.germ VZ (pX q) hpZ xVZ) := by
    dsimp [xPZ]
    exact (congrArg (fun f : Γ(Xcusp, VZ) ⟶ Pprod.presheaf.stalk q => f.hom xVZ)
      (pX.germ_stalkMap VZ q hpZ)).symm
  have hnot_xP : ¬ IsUnit (Pprod.presheaf.germ PZ q hqPZ xPZ) := by
    rw [hgerm_x]
    intro hu
    exact hnot_x (IsLocalHom.map_nonunit (f := (pX.stalkMap q).hom) _ hu)
  have hnot_mul : ¬ IsUnit (Pprod.presheaf.germ PZ q hqPZ (sPZ ^ 2 * xPZ)) := by
    rw [map_mul]
    intro hu
    exact hnot_xP (isUnit_of_mul_isUnit_right hu)
  have hsum : Pprod.presheaf.germ PZ q hqPZ f0 +
      Pprod.presheaf.germ PZ q hqPZ (sPZ ^ 2 * xPZ) = 1 := by
    rw [← map_add, f0, sub_add_cancel, map_one]
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add (hsum.symm ▸ isUnit_one) with h | h
  · exact h
  · exact absurd h hnot_mul

noncomputable def famCover : AffineCover Pprod where
  I := Bool
  U b := if b then U1 else U0
  isAffine b := by cases b <;> [exact isAffineOpen_U0; exact isAffineOpen_U1]
  covers q := by
    by_cases hq : q ∈ U1
    · exact ⟨true, hq⟩
    · exact ⟨false, U0_covers_outside_U1 q hq⟩

lemma U0_inf_U1_le_PZY : U0 ⊓ U1 ≤ PZY := by
  rw [PZY, VZY_eq_inf, pX.preimage_inf]
  exact inf_le_inf (Pprod.basicOpen_le f0) le_rfl

noncomputable def s01 : Γ(Pprod, U0 ⊓ U1) := resHom Pprod le_top sTop
noncomputable def t01 : Γ(Pprod, U0 ⊓ U1) := appHom pX U0_inf_U1_le_PZY tVZY

lemma isUnit_one_add_s01_mul_t01 : IsUnit (1 + s01 * t01) := by
  have hf0_U0 : IsUnit (resHom Pprod (Pprod.basicOpen_le f0) f0) := by
    let := isAffineOpen_PZ.isLocalization_basicOpen f0
    exact IsLocalization.Away.algebraMap_isUnit f0
  have hf0_01 : IsUnit (resHom Pprod
      ((inf_le_left : U0 ⊓ U1 ≤ U0).trans (Pprod.basicOpen_le f0)) f0) := by
    have hcomp : resHom Pprod ((inf_le_left : U0 ⊓ U1 ≤ U0).trans (Pprod.basicOpen_le f0)) f0 =
        resHom Pprod (inf_le_left : U0 ⊓ U1 ≤ U0) (resHom Pprod (Pprod.basicOpen_le f0) f0) := by
      dsimp [resHom]
      rw [← CommRingCat.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]
      rfl
    rw [hcomp]
    exact hf0_U0.map _
  have hprod : (1 + s01 * t01) * (1 - s01 * t01) =
      resHom Pprod ((inf_le_left : U0 ⊓ U1 ≤ U0).trans (Pprod.basicOpen_le f0)) f0 := by
    have hx_eq : resHom Pprod
        ((inf_le_left : U0 ⊓ U1 ≤ U0).trans (Pprod.basicOpen_le f0)) xPZ = t01 ^ 2 := by
      dsimp [xPZ, t01, resHom, appHom]
      rw [← map_pow, ← res_xVZ_eq_tVZY_sq, resHom]
      have hnat : pX.app VZ ≫ Pprod.presheaf.map
          (homOfLE ((inf_le_left : U0 ⊓ U1 ≤ U0).trans (Pprod.basicOpen_le f0))).op =
          Xcusp.presheaf.map (homOfLE VZY_le_VZ).op ≫ pX.appLE VZY (U0 ⊓ U1) U0_inf_U1_le_PZY :=
        (pX.map_appLE U0_inf_U1_le_PZY (homOfLE VZY_le_VZ).op).symm
      exact congrArg (fun f : Γ(Xcusp, VZ) ⟶ Γ(Pprod, U0 ⊓ U1) => f.hom xVZ) hnat
    have hs_eq : resHom Pprod
        ((inf_le_left : U0 ⊓ U1 ≤ U0).trans (Pprod.basicOpen_le f0)) sPZ = s01 := by
      dsimp [sPZ, s01, resHom]
      rw [← CommRingCat.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]
      rfl
    dsimp only [f0]
    rw [map_sub, map_one, map_mul, map_pow, hs_eq, hx_eq]
    ring
  exact isUnit_of_mul_isUnit_left (hprod.symm ▸ hf0_01)

noncomputable def g01 : (Γ(Pprod, U0 ⊓ U1))ˣ := isUnit_one_add_s01_mul_t01.unit

lemma g01_val : (g01 : Γ(Pprod, U0 ⊓ U1)) = 1 + s01 * t01 := rfl

lemma res_comp_val {X : Scheme.{0}} {U V W : X.Opens} (h1 : V ≤ U) (h2 : W ≤ V)
    (u : (Γ(X, U))ˣ) :
    Units.map (resHom X h2).toMonoidHom (Units.map (resHom X h1).toMonoidHom u) =
      Units.map (resHom X (h2.trans h1)).toMonoidHom u := by
  apply Units.ext
  dsimp [resHom]
  rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp]
  rfl

noncomputable def Lfam : CechCocycleOStar Pprod where
  cov := famCover
  g i j :=
    match i, j with
    | false, false => 1
    | true, true => 1
    | false, true => g01
    | true, false =>
        Units.map (resHom Pprod (by change U1 ⊓ U0 ≤ U0 ⊓ U1; rw [inf_comm])).toMonoidHom g01⁻¹
  cocycle i j l := by
    cases i <;> cases j <;> cases l
    · simp
    · simp
    · change Units.map (resHom Pprod _).toMonoidHom g01 *
          Units.map (resHom Pprod _).toMonoidHom
            (Units.map (resHom Pprod _).toMonoidHom g01⁻¹) =
          Units.map (resHom Pprod _).toMonoidHom 1
      rw [res_comp_val, map_inv, mul_inv_cancel, map_one]
    · simp
    · simp
    · change Units.map (resHom Pprod _).toMonoidHom
            (Units.map (resHom Pprod _).toMonoidHom g01⁻¹) *
          Units.map (resHom Pprod _).toMonoidHom g01 =
          Units.map (resHom Pprod _).toMonoidHom 1
      rw [res_comp_val, map_inv, inv_mul_cancel, map_one]
    · simp
    · simp

/-! ### 4F. Fibers at `s = 0` and `s = 1`, and final contradiction -/

noncomputable abbrev fibIncl (c : ℂ) : Xcusp ⟶ Pprod :=
  fiberIncl fXcusp fScurve (ptS c) (ptS_comp c)

lemma fibIncl_appTop_sTop (c : ℂ) :
    (fibIncl c).appTop sTop = kAlgMap fXcusp ⊤ c := by
  have hsnd : fibIncl c ≫ pS = fXcusp ≫ ptS c := pullback.lift_snd _ _ _
  have happ : (fibIncl c ≫ pS).appTop = (fXcusp ≫ ptS c).appTop :=
    congrArg Scheme.Hom.appTop hsnd
  dsimp [sTop, kAlgMap]
  change (pS.appTop ≫ (fibIncl c).appTop).hom _ = _
  rw [← Scheme.Hom.comp_appTop, happ, Scheme.Hom.comp_appTop]
  have hpt : (Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℂ))).inv ≫ (ptS c).appTop =
      CommRingCat.ofHom (Polynomial.evalRingHom c) ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv := by
    dsimp [ptS]
    exact (Scheme.ΓSpecIso_inv_naturality _).symm
  have h1 : (Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℂ))).inv ≫ (ptS c).appTop ≫
      fXcusp.appTop =
      CommRingCat.ofHom (Polynomial.evalRingHom c) ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
        fXcusp.appTop ≫ Xcusp.presheaf.map (homOfLE (le_top : (⊤ : Xcusp.Opens) ≤ ⊤)).op := by
    rw [← Category.assoc, hpt, Category.assoc]
    have hid : Xcusp.presheaf.map (homOfLE (le_top : (⊤ : Xcusp.Opens) ≤ ⊤)).op = 𝟙 _ := by
      change Xcusp.presheaf.map (𝟙 _) = 𝟙 _
      exact CategoryTheory.Functor.map_id _ _
    rw [hid, Category.comp_id]
  have h2 := congrArg (fun f : CommRingCat.of (Polynomial ℂ) ⟶ Γ(Xcusp, ⊤) => f.hom Polynomial.X) h1
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
    Polynomial.coe_evalRingHom, Polynomial.eval_X] at h2
  exact h2

lemma fibIncl_appHom_s01 (c : ℂ) {V : Xcusp.Opens} (hV : V ≤ fibIncl c ⁻¹ᵁ (U0 ⊓ U1)) :
    appHom (fibIncl c) hV s01 = kAlgMap fXcusp V c := by
  dsimp [s01, appHom, resHom]
  have hnat : Pprod.presheaf.map (homOfLE (le_top : U0 ⊓ U1 ≤ ⊤)).op ≫
      (fibIncl c).appLE (U0 ⊓ U1) V hV =
      (fibIncl c).appTop ≫ Xcusp.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op := by
    rw [(fibIncl c).map_appLE, ← (fibIncl c).appLE_map (U := ⊤) (V := ⊤) (le_top : ⊤ ≤ _)]
    rfl
  have h1 := congrArg (fun f : Γ(Pprod, ⊤) ⟶ Γ(Xcusp, V) => f.hom sTop) hnat
  change ((Pprod.presheaf.map (homOfLE le_top).op ≫ (fibIncl c).appLE _ _ hV).hom sTop) = _
  rw [h1, CommRingCat.comp_apply, fibIncl_appTop_sTop]
  dsimp [kAlgMap]
  change (Xcusp.presheaf.map (homOfLE (le_top : (⊤ : Xcusp.Opens) ≤ ⊤)).op ≫
      Xcusp.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op) _ = _
  rw [← CategoryTheory.Functor.map_comp, ← op_comp]
  rfl

lemma fibIncl_appHom_t01 (c : ℂ) {V : Xcusp.Opens} (hV : V ≤ fibIncl c ⁻¹ᵁ (U0 ⊓ U1))
    (hVZY : V ≤ VZY) :
    appHom (fibIncl c) hV t01 = resHom Xcusp hVZY tVZY := by
  dsimp [t01, appHom, resHom]
  have hfst : fibIncl c ≫ pX = 𝟙 Xcusp := pullback.lift_fst _ _ _
  have hnat : pX.appLE VZY (U0 ⊓ U1) U0_inf_U1_le_PZY ≫ (fibIncl c).appLE (U0 ⊓ U1) V hV =
      (fibIncl c ≫ pX).appLE VZY V (by rw [hfst, Scheme.Hom.id_preimage]; exact hVZY) :=
    Scheme.Hom.appLE_comp_appLE (fibIncl c) pX VZY (U0 ⊓ U1) V U0_inf_U1_le_PZY hV
  change ((pX.appLE _ _ _ ≫ (fibIncl c).appLE _ _ hV).hom tVZY) = _
  rw [hnat]
  have hid : (fibIncl c ≫ pX).appLE VZY V (by rw [hfst, Scheme.Hom.id_preimage]; exact hVZY) =
      Xcusp.presheaf.map (homOfLE hVZY).op :=
    appLE_of_eq_id hfst VZY V _ hVZY
  rw [hid]

lemma isTrivial_fiber0 :
    IsTrivialOnX (dlogCocycle fXcusp (pullbackCocycleOStar (fibIncl 0) Lfam)) := by
  have hg1 : ∀ i j : Bool, (pullbackCocycleOStar (fibIncl 0) Lfam).g i j = 1 := by
    intro i j
    have hg01_eq : (pullbackCocycleOStar (fibIncl 0) Lfam).g false true = 1 := by
      apply Units.ext
      change appHom (fibIncl 0)
          (le_of_eq (fibIncl 0).preimage_inf.symm :
            fibIncl 0 ⁻¹ᵁ U0 ⊓ fibIncl 0 ⁻¹ᵁ U1 ≤ fibIncl 0 ⁻¹ᵁ (U0 ⊓ U1))
          (g01 : Γ(Pprod, U0 ⊓ U1)) = 1
      rw [g01_val, map_add, map_one, map_mul, fibIncl_appHom_s01 0, map_zero, zero_mul, add_zero]
    cases i <;> cases j
    · exact map_one _
    · exact hg01_eq
    · have hswapP : U1 ⊓ U0 ≤ U0 ⊓ U1 := by rw [inf_comm]
      have hswapX : fibIncl 0 ⁻¹ᵁ U1 ⊓ fibIncl 0 ⁻¹ᵁ U0 ≤
          fibIncl 0 ⁻¹ᵁ U0 ⊓ fibIncl 0 ⁻¹ᵁ U1 := by rw [inf_comm]
      have he01 : fibIncl 0 ⁻¹ᵁ U0 ⊓ fibIncl 0 ⁻¹ᵁ U1 ≤ fibIncl 0 ⁻¹ᵁ (U0 ⊓ U1) :=
        le_of_eq (fibIncl 0).preimage_inf.symm
      have he10 : fibIncl 0 ⁻¹ᵁ U1 ⊓ fibIncl 0 ⁻¹ᵁ U0 ≤ fibIncl 0 ⁻¹ᵁ (U1 ⊓ U0) :=
        le_of_eq (fibIncl 0).preimage_inf.symm
      have hg01_eq' : Units.map (appHom (fibIncl 0) he01).toMonoidHom g01 = 1 := hg01_eq
      apply Units.ext
      change appHom (fibIncl 0) he10 ((Units.map (resHom Pprod hswapP).toMonoidHom g01⁻¹).val) = 1
      have hcomm : Units.map (appHom (fibIncl 0) he10).toMonoidHom
          (Units.map (resHom Pprod hswapP).toMonoidHom g01⁻¹) =
          (Units.map (resHom Xcusp hswapX).toMonoidHom
            (Units.map (appHom (fibIncl 0) he01).toMonoidHom g01))⁻¹ := by
        rw [← map_inv, ← map_inv]
        apply Units.ext
        change (Pprod.presheaf.map (homOfLE hswapP).op ≫
            (fibIncl 0).appLE (U1 ⊓ U0) (fibIncl 0 ⁻¹ᵁ U1 ⊓ fibIncl 0 ⁻¹ᵁ U0) he10).hom
            (g01⁻¹).val =
          ((fibIncl 0).appLE (U0 ⊓ U1) (fibIncl 0 ⁻¹ᵁ U0 ⊓ fibIncl 0 ⁻¹ᵁ U1) he01 ≫
            Xcusp.presheaf.map (homOfLE hswapX).op).hom (g01⁻¹).val
        rw [(fibIncl 0).map_appLE, (fibIncl 0).appLE_map]
      have hinv1 := congrArg Units.val hcomm
      rw [hg01_eq', map_one, inv_one] at hinv1
      exact hinv1
    · exact map_one _
  refine ⟨fun _ => 0, ?_, fun _ _ => cuspVanishing_zero,
    fun lam _ _ => by simp only [mul_zero, neg_zero, map_zero]; exact regularAt_zero lam⟩
  intro (i : Bool) (j : Bool) h
  set V : Xcusp.Opens :=
    (dlogCocycle fXcusp (pullbackCocycleOStar (fibIncl 0) Lfam)).cov.U i ⊓
      (dlogCocycle fXcusp (pullbackCocycleOStar (fibIncl 0) Lfam)).cov.U j
  have h1 : ((pullbackCocycleOStar (fibIncl 0) Lfam).g i j : (Γ(Xcusp, V))ˣ) = 1 := hg1 i j
  change evalOmega V h (dlogSec fXcusp V ((pullbackCocycleOStar (fibIncl 0) Lfam).g i j)) = 0 - 0
  rw [h1]
  exact (evalOmega_dlog V h 1).trans
    (by rw [Units.val_one, map_one, Derivation.map_one_eq_zero, zero_div, sub_self])

lemma xCusp_mem_fib1_U0 : xCusp ∈ fibIncl 1 ⁻¹ᵁ U0 := by
  have hfst : fibIncl 1 ≫ pX = 𝟙 Xcusp := pullback.lift_fst _ _ _
  have hPZ : fibIncl 1 ⁻¹ᵁ PZ = VZ := by
    change fibIncl 1 ⁻¹ᵁ (pX ⁻¹ᵁ VZ) = VZ
    rw [← Scheme.Hom.comp_preimage, hfst, Scheme.Hom.id_preimage]
  have h1m : (fibIncl 1).appLE PZ VZ (le_of_eq hPZ.symm) f0 = 1 - xVZ := by
    dsimp [f0]
    rw [map_sub, map_one, map_mul, map_pow]
    have hs1 : (fibIncl 1).appLE PZ VZ (le_of_eq hPZ.symm) sPZ = 1 := by
      dsimp [sPZ, resHom]
      have hnat : Pprod.presheaf.map (homOfLE (le_top : PZ ≤ ⊤)).op ≫
          (fibIncl 1).appLE PZ VZ (le_of_eq hPZ.symm) =
          (fibIncl 1).appTop ≫ Xcusp.presheaf.map (homOfLE (le_top : VZ ≤ ⊤)).op := by
        rw [(fibIncl 1).map_appLE, ← (fibIncl 1).appLE_map (U := ⊤) (V := ⊤) (le_top : ⊤ ≤ _)]
        rfl
      have h1 := congrArg (fun f : _ ⟶ Γ(Xcusp, VZ) => f.hom sTop) hnat
      change ((Pprod.presheaf.map (homOfLE le_top).op ≫
        (fibIncl 1).appLE PZ VZ (le_of_eq hPZ.symm)).hom sTop) = 1
      rw [h1, CommRingCat.comp_apply, fibIncl_appTop_sTop, map_one, map_one]
    have hx1 : (fibIncl 1).appLE PZ VZ (le_of_eq hPZ.symm) xPZ = xVZ := by
      dsimp [xPZ]
      have hnat : pX.app VZ ≫ (fibIncl 1).appLE PZ VZ (le_of_eq hPZ.symm) =
          (fibIncl 1 ≫ pX).appLE VZ VZ (by rw [hfst, Scheme.Hom.id_preimage]) :=
        (Scheme.Hom.comp_appLE (fibIncl 1) pX VZ VZ _).symm
      change ((pX.app VZ ≫ (fibIncl 1).appLE PZ VZ (le_of_eq hPZ.symm)).hom xVZ) = xVZ
      rw [hnat, appLE_of_eq_id hfst VZ VZ _ le_rfl]
      change Xcusp.presheaf.map (𝟙 _) xVZ = xVZ
      rw [CategoryTheory.Functor.map_id, CommRingCat.id_apply]
    rw [hs1, one_pow, one_mul, hx1]
  have hpre : fibIncl 1 ⁻¹ᵁ U0 = Xcusp.basicOpen (1 - xVZ) := by
    rw [U0, ← h1m, Scheme.basicOpen_appLE, ← hPZ,
      inf_of_le_right (fun _ hx => Pprod.basicOpen_le f0 hx)]
  rw [hpre, Xcusp.mem_basicOpen _ xCusp xCusp_mem_VZ]
  let awayZToAcusp : HomogeneousLocalization.Away cuspGraded cZ →+* Acusp :=
    algebraMap (HomogeneousLocalization.Away cuspGraded cZ) Acusp
  have htoAcusp : toAcusp VZ xCusp_mem_VZ (1 - xVZ) = awayZToAcusp (1 - aX) := by
    have hL : toAcusp VZ xCusp_mem_VZ (1 - xVZ) = 1 - toAcusp VZ xCusp_mem_VZ xVZ :=
      (RingHom.map_sub (toAcusp VZ xCusp_mem_VZ) 1 xVZ).trans
        (congrArg (· - toAcusp VZ xCusp_mem_VZ xVZ) (RingHom.map_one _))
    have hR : awayZToAcusp (1 - aX) = 1 - awayZToAcusp aX :=
      (RingHom.map_sub awayZToAcusp 1 aX).trans
        (congrArg (· - awayZToAcusp aX) (RingHom.map_one awayZToAcusp))
    rw [hL, hR]
    congr 1
    have h := awayToSection_germ_stalkClosedPointTo cZ_mem Nat.one_pos
      (CommRingCat.ofHom awayZToAcusp) xCusp_mem_VZ
    have happ := congrArg
      (fun f : CommRingCat.of (HomogeneousLocalization.Away cuspGraded cZ) ⟶
        CommRingCat.of Acusp => f.hom aX) h
    rw [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at happ
    exact happ
  have huA : IsUnit ((Scheme.stalkClosedPointTo phiCusp).hom
      (Xcusp.presheaf.germ VZ xCusp xCusp_mem_VZ (1 - xVZ))) := by
    change IsUnit (toAcusp VZ xCusp_mem_VZ (1 - xVZ))
    rw [htoAcusp]
    have hmem : 1 - aX ∈ pCusp.primeCompl := by
      intro hm
      have h0 : Polynomial.eval 0 (evZ (1 - aX)) = 0 := RingHom.mem_ker.mp hm
      have hev : evZ (1 - aX) = 1 - Polynomial.X ^ 2 :=
        (RingHom.map_sub evZ 1 aX).trans (congrArg₂ (· - ·) (RingHom.map_one evZ) evZ_aX)
      have h1 : Polynomial.eval (0 : ℂ) (1 - Polynomial.X ^ 2) = 0 := by
        rw [← hev]; exact h0
      simp at h1
    exact IsLocalization.map_units (M := pCusp.primeCompl) Acusp ⟨1 - aX, hmem⟩
  exact IsLocalHom.map_nonunit (f := (Scheme.stalkClosedPointTo phiCusp).hom)
    (Xcusp.presheaf.germ VZ xCusp xCusp_mem_VZ (1 - xVZ)) huA

lemma xLam_mem_fib1_U1 (lam : ℂ) : xLam lam ∈ fibIncl 1 ⁻¹ᵁ U1 := by
  have hfst : fibIncl 1 ≫ pX = 𝟙 Xcusp := pullback.lift_fst _ _ _
  change xLam lam ∈ fibIncl 1 ⁻¹ᵁ (pX ⁻¹ᵁ VY)
  rw [← Scheme.Hom.comp_preimage, hfst, Scheme.Hom.id_preimage]
  exact xLam_mem_VY lam

lemma toRatFunc_tVZY : toRatFunc VZY xGen_mem_VZY tVZY = RatFunc.X := by
  have h2 : (Spec.map (CommRingCat.ofHom evZY) ≫ awayZY)
      (IsLocalRing.closedPoint (CommRingCat.of (RatFunc ℂ))) ∈ VZY := by
    rw [← phiGen_eq_awayZY]; exact xGen_mem_VZY
  have h' : Proj.awayToSection cuspGraded (cZ * cY) ≫
      Xcusp.presheaf.germ VZY xGen xGen_mem_VZY ≫ Scheme.stalkClosedPointTo phiGen =
      CommRingCat.ofHom evZY := by
    rw [germ_stalkClosedPointTo_eq phiGen_eq_awayZY VZY xGen_mem_VZY h2]
    exact awayToSection_germ_stalkClosedPointTo cZ_mul_cY_mem (by decide : 0 < 2)
      (CommRingCat.ofHom evZY) h2
  have happ := congrArg
    (fun f : CommRingCat.of (HomogeneousLocalization.Away cuspGraded (cZ * cY)) ⟶
      CommRingCat.of (RatFunc ℂ) => f.hom aT) h'
  rw [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom, evZY_aT] at happ
  exact happ

lemma evalOmega_fiber1_ft (hgen01 : xGen ∈ fibIncl 1 ⁻¹ᵁ U0 ⊓ fibIncl 1 ⁻¹ᵁ U1) :
    evalOmega (fibIncl 1 ⁻¹ᵁ U0 ⊓ fibIncl 1 ⁻¹ᵁ U1) hgen01
      ((dlogCocycle fXcusp (pullbackCocycleOStar (fibIncl 1) Lfam)).ω false true) =
      (1 : RatFunc ℂ) / (1 + RatFunc.X) := by
  have hle_VZY : fibIncl 1 ⁻¹ᵁ U0 ⊓ fibIncl 1 ⁻¹ᵁ U1 ≤ VZY := by
    intro x hx
    have hfst : fibIncl 1 ≫ pX = 𝟙 Xcusp := pullback.lift_fst _ _ _
    have h1 : x ∈ fibIncl 1 ⁻¹ᵁ PZY := U0_inf_U1_le_PZY hx
    change (fibIncl 1 ≫ pX) x ∈ VZY at h1
    rwa [hfst] at h1
  let he01 : fibIncl 1 ⁻¹ᵁ U0 ⊓ fibIncl 1 ⁻¹ᵁ U1 ≤ fibIncl 1 ⁻¹ᵁ (U0 ⊓ U1) :=
    le_of_eq (fibIncl 1).preimage_inf.symm
  let u : (Γ(Xcusp, fibIncl 1 ⁻¹ᵁ U0 ⊓ fibIncl 1 ⁻¹ᵁ U1))ˣ :=
    Units.map (appHom (fibIncl 1) he01).toMonoidHom g01
  have hu_val : u.val = 1 + resHom Xcusp hle_VZY tVZY := by
    change appHom (fibIncl 1) he01 (g01 : Γ(Pprod, U0 ⊓ U1)) = 1 + resHom Xcusp hle_VZY tVZY
    rw [g01_val, map_add, map_one, map_mul, fibIncl_appHom_s01 1 he01,
      fibIncl_appHom_t01 1 he01 hle_VZY, map_one, one_mul]
  have htoRat_u : toRatFunc (fibIncl 1 ⁻¹ᵁ U0 ⊓ fibIncl 1 ⁻¹ᵁ U1) hgen01 u.val =
      1 + RatFunc.X := by
    rw [hu_val, map_add, map_one, toRatFunc_res hle_VZY hgen01, toRatFunc_tVZY]
  change evalOmega (fibIncl 1 ⁻¹ᵁ U0 ⊓ fibIncl 1 ⁻¹ᵁ U1) hgen01
      (dlogSec fXcusp (fibIncl 1 ⁻¹ᵁ U0 ⊓ fibIncl 1 ⁻¹ᵁ U1) u) = _
  rw [evalOmega_dlog, htoRat_u, Derivation.map_add, Derivation.map_one_eq_zero, zero_add,
    ratDeriv_X]

lemma not_isTrivial_fiber1 :
    ¬ IsTrivialOnX (dlogCocycle fXcusp (pullbackCocycleOStar (fibIncl 1) Lfam)) := by
  rintro ⟨F, hF_coc, hF_cusp, hF_lam⟩
  have h0_mem : xCusp ∈ (dlogCocycle fXcusp (pullbackCocycleOStar (fibIncl 1) Lfam)).cov.U false :=
    xCusp_mem_fib1_U0
  have h1_mem : ∀ lam : ℂ,
      xLam lam ∈ (dlogCocycle fXcusp (pullbackCocycleOStar (fibIncl 1) Lfam)).cov.U true :=
    xLam_mem_fib1_U1
  have hgen01 : xGen ∈ fibIncl 1 ⁻¹ᵁ U0 ⊓ fibIncl 1 ⁻¹ᵁ U1 :=
    ⟨xGen_mem_of_xCusp_mem h0_mem, xGen_mem_of_xLam_mem 0 (h1_mem 0)⟩
  have heq : (1 : RatFunc ℂ) / (1 + RatFunc.X) = F false - F true :=
    (evalOmega_fiber1_ft hgen01).symm.trans (hF_coc false true hgen01)
  exact no_splitting_one_div_one_add_X (F false) (F true) heq
    (hF_cusp false h0_mem) (fun lam => hF_lam lam true (h1_mem lam))

lemma not_main_397952 :
    ¬ (∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
        (X S : Scheme.{0})
        (fX : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X] [IsProper fX]
        (fS : S ⟶ Spec (CommRingCat.of k)) [IsIntegral S] [IsSeparated fS]
        [SmoothOfRelativeDimension 1 fS]
        (L : Pic (pullback fX fS))
        (s₁ s₂ : Spec (CommRingCat.of k) ⟶ S)
        (hs₁ : s₁ ≫ fS = 𝟙 _) (hs₂ : s₂ ≫ fS = 𝟙 _),
        dlogH1 fX (pullbackFiber fX fS s₁ hs₁ L) =
          dlogH1 fX (pullbackFiber fX fS s₂ hs₂ L)) := by
  intro hmain
  have : IsIntegral Xcusp := isIntegral_Xcusp
  have heq := hmain ℂ Xcusp Scurve fXcusp fScurve (Quot.mk _ Lfam)
    (ptS 0) (ptS 1) (ptS_comp 0) (ptS_comp 1)
  have htriv : IsTrivialH1 (dlogH1 fXcusp
      (pullbackFiber fXcusp fScurve (ptS 1) (ptS_comp 1) (Quot.mk _ Lfam))) := by
    rw [← heq]
    exact isTrivial_fiber0
  exact not_isTrivial_fiber1 htriv

end MO397952Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_397952.main) :=
  MO397952Proof.not_main_397952
