import Mathlib

/-!
# Is the subgroup of Out(pi_1(X)) induced by algebraic automorphisms finitely generated?

Source: https://mathoverflow.net/questions/385708
Credit: @chenyangsu

Question (MathOverflow 385708): Let `X` be a smooth projective complex variety. Consider the
subgroup `H` of `Out(pi_1(X))` consisting of outer automorphisms induced by algebraic automorphisms
of `X`. Must `H` be finitely generated?

Formalization choices and faithfulness notes:
* Every smooth (irreducible, nonempty) projective complex variety embeds into complex projective
  space `CP n = Projectivization ℂ (Fin (n + 1) → ℂ)` as the projective zero locus `V₊(I)` of a
  homogeneous prime ideal `I ⊆ ℂ[X₀, ..., Xₙ]` not containing the irrelevant ideal (equivalently
  `V₊(I)` is nonempty). By the Projective Nullstellensatz over `ℂ`, `I` is radical, saturated, and
  equals the full homogeneous vanishing ideal of `V₊(I)`.
* Smoothness is expressed by the Jacobian criterion on the affine cone `V(I) ⊆ ℂⁿ⁺¹`: the affine
  cone Zariski tangent space `coneTangentSpace I v` has constant complex dimension `d + 1` at every
  nonzero point `v ∈ V(I)`. Since `I` is prime over the characteristic-zero algebraically closed
  field `ℂ`, generic smoothness guarantees a smooth point, so constant tangent dimension is
  equivalent to `V₊(I)` being smooth of dimension `d` at every point (including non-complete
  intersections and dimension `0`).
* `CP n` carries the complex analytic quotient topology from `ℂⁿ⁺¹ \ {0}`, and `V₊(I)` carries the
  induced subspace topology.
* An algebraic morphism `f : V₊(I) → V₊(I)` over `ℂ` (`IsRegularMap`) is locally given near every
  point by an `(n + 1)`-tuple of homogeneous polynomials of a common degree not all vanishing at
  that point. Because `V₊(I)` is irreducible and `CP n` is separated, agreement on a nonempty
  Zariski open neighborhood of `p` is equivalent to agreement everywhere on `V₊(I)` where the tuple
  does not vanish. An algebraic automorphism (`AlgebraicAut`) is a bijection whose forward and
  inverse maps are both regular, hence induces a homeomorphism of `V₊(I)` in the analytic topology.
* `OuterAut G` is `MulAut G ⧸ innerAut G`, where `innerAut G` is the normal subgroup of inner
  automorphisms `(MulAut.conj : G →* MulAut G).range`.
* Because every smooth irreducible projective complex variety is path-connected in the analytic
  topology, for every algebraic automorphism `φ` and basepoint `x₀ ∈ V₊(I)` there exists a path
  `γ : Path x₀ (φ x₀)`, and the outer automorphism class of
  `conj_γ⁻¹ ∘ φ_* ∈ MulAut (FundamentalGroup (projectiveZeroLocus I) x₀)` is independent of `γ`.
  Thus `inducedOuterAutSubgroup I x₀` is the exact subgroup `H ≤ Out(π₁(X, x₀))` induced by
  algebraic automorphisms of `X`.
* The main theorem states the positive answer to the main question in the title and first paragraph
  (whether `H ≤ Out(π₁(X))` must be finitely generated). The separate stronger remark in the second
  paragraph regarding the mapping class group `MCG(X)` is not included.
-/

namespace OMA.S_mo_385708

open scoped BigOperators
open CategoryTheory

/-- Complex projective `n`-space over `ℂ`. -/
abbrev CP (n : ℕ) := Projectivization ℂ (Fin (n + 1) → ℂ)

/-- The complex analytic (Euclidean quotient) topology on `CP n`. -/
noncomputable instance instTopologicalSpaceCP (n : ℕ) : TopologicalSpace (CP n) :=
  TopologicalSpace.coinduced
    (Projectivization.mk' ℂ : {v : Fin (n + 1) → ℂ // v ≠ 0} → CP n) inferInstance

/-- The projective zero locus `V₊(I) ⊆ CP n` of a homogeneous ideal `I ⊆ ℂ[X₀, ..., Xₙ]`. -/
def projectiveZeroLocus {n : ℕ} (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) : Set (CP n) :=
  {p | ∀ (v : Fin (n + 1) → ℂ) (hv : v ≠ 0), Projectivization.mk ℂ v hv = p →
    ∀ f ∈ I, MvPolynomial.eval v f = 0}

/-- The Zariski tangent space to the affine cone `V(I) ⊆ ℂⁿ⁺¹` at `v`. -/
noncomputable def coneTangentSpace {n : ℕ} (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (v : Fin (n + 1) → ℂ) : Submodule ℂ (Fin (n + 1) → ℂ) where
  carrier := {w | ∀ f ∈ I,
    ∑ j : Fin (n + 1), MvPolynomial.eval v (MvPolynomial.pderiv j f) * w j = 0}
  add_mem' {w₁ w₂} hw₁ hw₂ f hf := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hw₁ f hf, hw₂ f hf, add_zero]
  zero_mem' f _ := by
    simp
  smul_mem' c {w} hw f hf := by
    simp only [Pi.smul_apply, smul_eq_mul]
    calc
      ∑ j : Fin (n + 1), MvPolynomial.eval v (MvPolynomial.pderiv j f) * (c * w j)
        = c * ∑ j : Fin (n + 1), MvPolynomial.eval v (MvPolynomial.pderiv j f) * w j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
      _ = 0 := by rw [hw f hf, mul_zero]

/-- `I` is the homogeneous vanishing ideal of a smooth (irreducible, nonempty) projective complex
variety `V₊(I) ⊆ CP n`. -/
def IsSmoothProjectiveIdeal {n : ℕ} (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) : Prop :=
  I.IsPrime ∧
  (∀ f ∈ I, ∀ d : ℕ, MvPolynomial.homogeneousComponent d f ∈ I) ∧
  (projectiveZeroLocus I).Nonempty ∧
  ∃ d : ℕ, ∀ v : Fin (n + 1) → ℂ, v ≠ 0 → (∀ f ∈ I, MvPolynomial.eval v f = 0) →
    Module.finrank ℂ (coneTangentSpace I v) = d + 1

/-- A regular map (algebraic morphism over `ℂ`) from `V₊(I)` to itself. -/
def IsRegularMap {n : ℕ} (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (f : projectiveZeroLocus I → projectiveZeroLocus I) : Prop :=
  ∀ p : projectiveZeroLocus I,
    ∃ (e : ℕ) (F : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ),
      (∀ i, (F i).IsHomogeneous e) ∧
      (∀ (v : Fin (n + 1) → ℂ) (hv : v ≠ 0), Projectivization.mk ℂ v hv = p.1 →
        (fun i => MvPolynomial.eval v (F i)) ≠ 0) ∧
      ∀ (q : projectiveZeroLocus I) (v : Fin (n + 1) → ℂ) (hv : v ≠ 0),
        Projectivization.mk ℂ v hv = q.1 →
        ∀ hF : (fun i => MvPolynomial.eval v (F i)) ≠ 0,
          (f q).1 = Projectivization.mk ℂ (fun i => MvPolynomial.eval v (F i)) hF

/-- An algebraic automorphism of `V₊(I)` over `ℂ`: a bijection whose forward and inverse maps are
both regular. -/
structure AlgebraicAut {n : ℕ} (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) where
  toEquiv : projectiveZeroLocus I ≃ projectiveZeroLocus I
  regular_toFun : IsRegularMap I toEquiv
  regular_invFun : IsRegularMap I toEquiv.symm

/-- The identity algebraic automorphism of `V₊(I)`. -/
def AlgebraicAut.id {n : ℕ} (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) : AlgebraicAut I where
  toEquiv := Equiv.refl _
  regular_toFun p := by
    refine ⟨1, fun i => MvPolynomial.X i, fun i => MvPolynomial.isHomogeneous_X ℂ i, ?_, ?_⟩
    · intro v hv _
      simpa using hv
    · intro q v hv hq hF
      simp [hq]
  regular_invFun p := by
    refine ⟨1, fun i => MvPolynomial.X i, fun i => MvPolynomial.isHomogeneous_X ℂ i, ?_, ?_⟩
    · intro v hv _
      simpa using hv
    · intro q v hv hq hF
      simp [hq]

/-- The inverse of an algebraic automorphism of `V₊(I)`. -/
def AlgebraicAut.symm {n : ℕ} {I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)}
    (φ : AlgebraicAut I) : AlgebraicAut I where
  toEquiv := φ.toEquiv.symm
  regular_toFun := φ.regular_invFun
  regular_invFun := φ.regular_toFun

/-- Composition `φ₁ ∘ φ₂` of algebraic automorphisms of `V₊(I)`. -/
def AlgebraicAut.comp {n : ℕ} {I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)}
    (φ₁ φ₂ : AlgebraicAut I) : AlgebraicAut I :=
  have comp_reg : ∀ {f₁ f₂ : projectiveZeroLocus I → projectiveZeroLocus I},
      IsRegularMap I f₁ → IsRegularMap I f₂ → IsRegularMap I (f₁ ∘ f₂) := by
    intro f₁ f₂ hf₁ hf₂ p
    obtain ⟨e₂, G, hGhom, hGp, hGeq⟩ := hf₂ p
    obtain ⟨e₁, F, hFhom, hFp, hFeq⟩ := hf₁ (f₂ p)
    let H : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := fun i => MvPolynomial.aeval G (F i)
    have hHeval : ∀ (v : Fin (n + 1) → ℂ) (i : Fin (n + 1)),
        MvPolynomial.eval v (H i) = MvPolynomial.eval (fun j => MvPolynomial.eval v (G j)) (F i) := by
      intro v i
      dsimp only [H]
      rw [MvPolynomial.aeval_def, MvPolynomial.eval_eval₂]
      have hid : (MvPolynomial.eval v).comp
          (algebraMap ℂ (MvPolynomial (Fin (n + 1)) ℂ)) = RingHom.id ℂ := by
        ext x
        simp
      rw [hid]
      rfl
    refine ⟨e₂ * e₁, H, fun i => (hFhom i).aeval G hGhom, ?_, ?_⟩
    · intro v hv hvp
      have hGv : (fun j => MvPolynomial.eval v (G j)) ≠ 0 := hGp v hv hvp
      have hmk : Projectivization.mk ℂ (fun j => MvPolynomial.eval v (G j)) hGv = (f₂ p).1 :=
        (hGeq p v hv hvp hGv).symm
      have hFG : (fun i => MvPolynomial.eval (fun j => MvPolynomial.eval v (G j)) (F i)) ≠ 0 :=
        hFp _ hGv hmk
      simpa only [hHeval] using hFG
    · intro q v hv hvq hH
      have hH' : (fun i => MvPolynomial.eval (fun j => MvPolynomial.eval v (G j)) (F i)) ≠ 0 := by
        simpa only [hHeval] using hH
      by_cases he₁ : e₁ = 0
      · subst he₁
        have hconst : ∀ (i : Fin (n + 1)) (w : Fin (n + 1) → ℂ),
            MvPolynomial.eval w (F i) = MvPolynomial.coeff 0 (F i) := by
          intro i w
          rw [MvPolynomial.eval_eq']
          have hsub : (F i).support ⊆ {0} := by
            intro d hd
            rw [Finset.mem_singleton]
            have hdeg := (hFhom i).degree_eq_sum_deg_support hd
            ext k
            by_contra hk
            have hkmem : k ∈ d.support := Finsupp.mem_support_iff.mpr hk
            have hpos : 0 < ∑ j ∈ d.support, d j :=
              Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨k, hkmem, Nat.pos_of_ne_zero hk⟩
            omega
          rw [Finset.sum_subset hsub]
          · simp
          · intro d _ hd0
            simp [MvPolynomial.notMem_support_iff.mp hd0]
        let w := Projectivization.rep (f₂ q).1
        have hw : w ≠ 0 := Projectivization.rep_nonzero (f₂ q).1
        have hmkw : Projectivization.mk ℂ w hw = (f₂ q).1 := Projectivization.mk_rep (f₂ q).1
        have hFw_eq : (fun i => MvPolynomial.eval w (F i)) = (fun i => MvPolynomial.eval v (H i)) := by
          ext i
          rw [hHeval, hconst i w, hconst i]
        have hFw : (fun i => MvPolynomial.eval w (F i)) ≠ 0 := by
          rw [hFw_eq]
          exact hH
        have hres := hFeq (f₂ q) w hw hmkw hFw
        change (f₁ (f₂ q)).1 = _
        rw [hres]
        congr 1
      · have hGv : (fun j => MvPolynomial.eval v (G j)) ≠ 0 := by
          intro hzero
          apply hH'
          ext i
          rw [hzero, MvPolynomial.eval_eq']
          refine Finset.sum_eq_zero fun d hd => ?_
          have hdeg := (hFhom i).degree_eq_sum_deg_support hd
          have hne : d ≠ 0 := by
            intro hd0
            rw [hd0] at hdeg
            simp at hdeg
            exact he₁ hdeg
          obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp hne
          have hprod : ∏ j : Fin (n + 1), (0 : Fin (n + 1) → ℂ) j ^ d j = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
            simp [zero_pow hk]
          rw [hprod, mul_zero]
        have hmk : Projectivization.mk ℂ (fun j => MvPolynomial.eval v (G j)) hGv = (f₂ q).1 :=
          (hGeq q v hv hvq hGv).symm
        have hres := hFeq (f₂ q) (fun j => MvPolynomial.eval v (G j)) hGv hmk hH'
        change (f₁ (f₂ q)).1 = _
        rw [hres]
        congr 1
        ext i
        exact (hHeval v i).symm
  { toEquiv := φ₂.toEquiv.trans φ₁.toEquiv
    regular_toFun := by
      show IsRegularMap I (φ₁.toEquiv ∘ φ₂.toEquiv)
      exact comp_reg φ₁.regular_toFun φ₂.regular_toFun
    regular_invFun := by
      show IsRegularMap I (φ₂.toEquiv.symm ∘ φ₁.toEquiv.symm)
      exact comp_reg φ₂.regular_invFun φ₁.regular_invFun }

/-- A regular map on `V₊(I)` is continuous in the complex analytic topology. -/
noncomputable def regularToContinuousMap {n : ℕ} {I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)}
    (f : projectiveZeroLocus I → projectiveZeroLocus I) (hf : IsRegularMap I f) :
    C(projectiveZeroLocus I, projectiveZeroLocus I) where
  toFun := f
  continuous_toFun := by
    rw [continuous_induced_rng]
    rw [continuous_iff_continuousAt]
    intro p
    obtain ⟨e, F, hFhom, hFp, hFeq⟩ := hf p
    let evalF : (Fin (n + 1) → ℂ) → (Fin (n + 1) → ℂ) := fun v i => MvPolynomial.eval v (F i)
    have hcontF : Continuous evalF := continuous_pi fun i => MvPolynomial.continuous_eval (F i)
    have hscale : ∀ (c : ℂ) (v : Fin (n + 1) → ℂ), evalF (c • v) = c ^ e • evalF v := by
      intro c v
      ext i
      dsimp only [evalF, Pi.smul_apply, smul_eq_mul]
      rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdeg : ∑ j : Fin (n + 1), d j = e := by
        rw [← Finset.sum_subset (Finset.subset_univ d.support)]
        · exact ((hFhom i).degree_eq_sum_deg_support hd).symm
        · intro j _ hj
          exact Finsupp.notMem_support_iff.mp hj
      calc
        MvPolynomial.coeff d (F i) * ∏ j : Fin (n + 1), (c • v) j ^ d j
          = MvPolynomial.coeff d (F i) * ∏ j : Fin (n + 1), (c ^ d j * v j ^ d j) := by
              congr 1
              refine Finset.prod_congr rfl fun j _ => ?_
              simp [mul_pow]
        _ = MvPolynomial.coeff d (F i) *
              ((∏ j : Fin (n + 1), c ^ d j) * ∏ j : Fin (n + 1), v j ^ d j) := by
              rw [Finset.prod_mul_distrib]
        _ = MvPolynomial.coeff d (F i) * (c ^ e * ∏ j : Fin (n + 1), v j ^ d j) := by
              rw [Finset.prod_pow_eq_pow_sum, hdeg]
        _ = c ^ e * (MvPolynomial.coeff d (F i) * ∏ j : Fin (n + 1), v j ^ d j) := by ring
    rw [ContinuousAt, tendsto_nhds]
    intro V hVopen hfpV
    let S : Set (CP n) :=
      {q | ∀ (v : Fin (n + 1) → ℂ) (hv : v ≠ 0), Projectivization.mk ℂ v hv = q →
        ∃ hF : evalF v ≠ 0, Projectivization.mk ℂ (evalF v) hF ∈ V}
    have hpS : p.1 ∈ S := by
      intro v hv hvp
      have hF : evalF v ≠ 0 := hFp v hv hvp
      refine ⟨hF, ?_⟩
      rw [← hFeq p v hv hvp hF]
      exact hfpV
    have hSopen : IsOpen S := by
      rw [isOpen_coinduced]
      have hV'open : IsOpen (Projectivization.mk' ℂ ⁻¹' V) := isOpen_coinduced.mp hVopen
      have hne0_open : IsOpen ({w : Fin (n + 1) → ℂ | w ≠ 0}) := isOpen_ne
      have himg_open : IsOpen (Subtype.val '' (Projectivization.mk' ℂ ⁻¹' V)) :=
        hne0_open.isOpenMap_subtype_val _ hV'open
      have hpre : Projectivization.mk' ℂ ⁻¹' S =
          (fun v : {v : Fin (n + 1) → ℂ // v ≠ 0} => evalF v.1) ⁻¹'
            (Subtype.val '' (Projectivization.mk' ℂ ⁻¹' V)) := by
        ext v
        constructor
        · intro hv
          obtain ⟨hF, hFV⟩ := hv v.1 v.2 rfl
          exact ⟨⟨evalF v.1, hF⟩, hFV, rfl⟩
        · rintro ⟨⟨w, hw⟩, hwV, hweq⟩ u hu hmk
          have hmk' : Projectivization.mk ℂ u hu = Projectivization.mk ℂ v.1 v.2 := hmk
          obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ u v.1 hu v.2).mp hmk'
          have hFeq_u : evalF u = ((c : ℂ) ^ e) • w := by
            rw [← hc, Units.smul_def, hscale]
            dsimp only at hweq
            rw [← hweq]
          have hce : (c : ℂ) ^ e ≠ 0 := pow_ne_zero e c.ne_zero
          have hFu : evalF u ≠ 0 := by
            rw [hFeq_u]
            exact smul_ne_zero hce hw
          refine ⟨hFu, ?_⟩
          have hmkF : Projectivization.mk ℂ (evalF u) hFu = Projectivization.mk ℂ w hw := by
            rw [Projectivization.mk_eq_mk_iff]
            refine ⟨Units.mk0 ((c : ℂ) ^ e) hce, ?_⟩
            exact hFeq_u.symm
          rw [hmkF]
          exact hwV
      rw [hpre]
      exact himg_open.preimage (hcontF.comp continuous_subtype_val)
    have hsub : Subtype.val ⁻¹' S ⊆ (fun q : projectiveZeroLocus I => (f q).1) ⁻¹' V := by
      intro q hqS
      let v := Projectivization.rep q.1
      have hv : v ≠ 0 := Projectivization.rep_nonzero q.1
      have hmk : Projectivization.mk ℂ v hv = q.1 := Projectivization.mk_rep q.1
      obtain ⟨hF, hFV⟩ := hqS v hv hmk
      change (f q).1 ∈ V
      rw [hFeq q v hv hmk hF]
      exact hFV
    exact Filter.mem_of_superset ((hSopen.preimage continuous_subtype_val).mem_nhds hpS) hsub

/-- Every algebraic automorphism of `V₊(I)` induces a homeomorphism in the analytic topology. -/
noncomputable def algebraicAutToHomeomorph {n : ℕ} {I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)}
    (φ : AlgebraicAut I) : projectiveZeroLocus I ≃ₜ projectiveZeroLocus I where
  toEquiv := φ.toEquiv
  continuous_toFun := (regularToContinuousMap φ.toEquiv φ.regular_toFun).continuous
  continuous_invFun := (regularToContinuousMap φ.toEquiv.symm φ.regular_invFun).continuous

/-- The normal subgroup of inner automorphisms of a group `G`. -/
def innerAut (G : Type*) [Group G] : Subgroup (MulAut G) :=
  (MulAut.conj : G →* MulAut G).range

instance instNormalInnerAut (G : Type*) [Group G] : (innerAut G).Normal where
  conj_mem f hf g := by
    rcases hf with ⟨a, rfl⟩
    refine ⟨g a, ?_⟩
    ext x
    simp [MulAut.conj_apply]

/-- The outer automorphism group `Out(G) = Aut(G) / Inn(G)` of a group `G`. -/
abbrev OuterAut (G : Type*) [Group G] := MulAut G ⧸ innerAut G

/-- The group isomorphism `π₁(X, x₀) ≃* π₁(X, φ x₀)` induced by a homeomorphism `φ : X ≃ₜ X`. -/
noncomputable def homeomorphFundamentalEquiv {X : Type*} [TopologicalSpace X]
    (φ : X ≃ₜ X) (x₀ : X) : FundamentalGroup X x₀ ≃* FundamentalGroup X (φ x₀) where
  toFun := FundamentalGroup.map ⟨φ, φ.continuous⟩ x₀
  invFun := FundamentalGroup.mapOfEq ⟨φ.symm, φ.symm.continuous⟩ (φ.symm_apply_apply x₀)
  left_inv p := by
    rw [FundamentalGroup.mapOfEq_apply]
    induction p using Quotient.ind with | _ c =>
    change (Path.Homotopic.Quotient.map
      (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk c) ⟨φ, φ.continuous⟩)
      ⟨φ.symm, φ.symm.continuous⟩).cast _ _ = Path.Homotopic.Quotient.mk c
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
    congr 1
    ext t
    exact φ.symm_apply_apply (c t)
  right_inv p := by
    rw [FundamentalGroup.mapOfEq_apply]
    induction p using Quotient.ind with | _ c =>
    change Path.Homotopic.Quotient.map
      ((Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk c) ⟨φ.symm, φ.symm.continuous⟩).cast _ _)
      ⟨φ, φ.continuous⟩ = Path.Homotopic.Quotient.mk c
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast,
      ← Path.Homotopic.Quotient.mk_map]
    congr 1
    ext t
    exact φ.apply_symm_apply (c t)
  map_mul' := (FundamentalGroup.map ⟨φ, φ.continuous⟩ x₀).map_mul

/-- The automorphism of `π₁(X, x₀)` induced by a homeomorphism `φ : X ≃ₜ X` and a path
`γ : Path x₀ (φ x₀)`. -/
noncomputable def homeomorphFundamentalAut {X : Type*} [TopologicalSpace X] {x₀ : X}
    (φ : X ≃ₜ X) (γ : Path x₀ (φ x₀)) : MulAut (FundamentalGroup X x₀) :=
  (homeomorphFundamentalEquiv φ x₀).trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm

/-- The subgroup `H ≤ Out(π₁(V₊(I), x₀))` of outer automorphisms induced by algebraic
automorphisms of `V₊(I)`. -/
noncomputable def inducedOuterAutSubgroup {n : ℕ}
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (x₀ : projectiveZeroLocus I) :
    Subgroup (OuterAut (FundamentalGroup (projectiveZeroLocus I) x₀)) where
  carrier := {α | ∃ (φ : AlgebraicAut I) (γ : Path x₀ (φ.toEquiv x₀)),
    α = QuotientGroup.mk (homeomorphFundamentalAut (algebraicAutToHomeomorph φ) γ)}
  one_mem' := by
    refine ⟨AlgebraicAut.id I, Path.refl x₀, ?_⟩
    symm
    change QuotientGroup.mk (homeomorphFundamentalAut (algebraicAutToHomeomorph (AlgebraicAut.id I))
      (Path.refl x₀)) = QuotientGroup.mk 1
    congr 1
    ext p
    let h0 := algebraicAutToHomeomorph (AlgebraicAut.id I)
    let f0 : C(projectiveZeroLocus I, projectiveZeroLocus I) := ⟨h0, h0.continuous⟩
    induction p using Quotient.ind with | _ c =>
    have hcid : c.map h0.continuous = c := by
      ext t
      rfl
    change Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk (Path.refl x₀))
      (Path.Homotopic.Quotient.trans
        (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk c) f0)
        (Path.Homotopic.Quotient.mk (Path.refl x₀).symm)) = Path.Homotopic.Quotient.mk c
    rw [Path.refl_symm, ← Path.Homotopic.Quotient.mk_map]
    change Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk (Path.refl x₀))
      (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk (c.map h0.continuous))
        (Path.Homotopic.Quotient.mk (Path.refl x₀))) = Path.Homotopic.Quotient.mk c
    rw [hcid]
    refine Eq.trans ?_
      (Quotient.sound ⟨(Path.Homotopy.reflTrans _).trans (Path.Homotopy.transRefl c)⟩)
    exact Eq.trans
      (congrArg (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk (Path.refl x₀)))
        (Path.Homotopic.Quotient.mk_trans c (Path.refl x₀)).symm)
      (Path.Homotopic.Quotient.mk_trans (Path.refl x₀) (c.trans (Path.refl x₀))).symm
  mul_mem' {α₁ α₂} hα₁ hα₂ := by
    rcases hα₁ with ⟨φ₁, γ₁, rfl⟩
    rcases hα₂ with ⟨φ₂, γ₂, rfl⟩
    let h₁ := algebraicAutToHomeomorph φ₁
    let h₂ := algebraicAutToHomeomorph φ₂
    let h₁₂ := algebraicAutToHomeomorph (AlgebraicAut.comp φ₁ φ₂)
    let f₁ : C(projectiveZeroLocus I, projectiveZeroLocus I) := ⟨h₁, h₁.continuous⟩
    let f₂ : C(projectiveZeroLocus I, projectiveZeroLocus I) := ⟨h₂, h₂.continuous⟩
    let f₁₂ : C(projectiveZeroLocus I, projectiveZeroLocus I) := ⟨h₁₂, h₁₂.continuous⟩
    let γ : Path x₀ ((AlgebraicAut.comp φ₁ φ₂).toEquiv x₀) :=
      γ₁.trans (γ₂.map h₁.continuous)
    refine ⟨AlgebraicAut.comp φ₁ φ₂, γ, ?_⟩
    rw [← QuotientGroup.mk_mul]
    congr 1
    ext p
    let F₁ := FundamentalGroupoid.map f₁
    let F₂ := FundamentalGroupoid.map f₂
    let F₁₂ := FundamentalGroupoid.map f₁₂
    let g₁ : FundamentalGroupoid.mk x₀ ⟶ F₁.obj (FundamentalGroupoid.mk x₀) :=
      Path.Homotopic.Quotient.mk γ₁
    let g₁i : F₁.obj (FundamentalGroupoid.mk x₀) ⟶ FundamentalGroupoid.mk x₀ :=
      Path.Homotopic.Quotient.mk γ₁.symm
    let g₂ : FundamentalGroupoid.mk x₀ ⟶ F₂.obj (FundamentalGroupoid.mk x₀) :=
      Path.Homotopic.Quotient.mk γ₂
    let g₂i : F₂.obj (FundamentalGroupoid.mk x₀) ⟶ FundamentalGroupoid.mk x₀ :=
      Path.Homotopic.Quotient.mk γ₂.symm
    let g : FundamentalGroupoid.mk x₀ ⟶ F₁.obj (F₂.obj (FundamentalGroupoid.mk x₀)) :=
      Path.Homotopic.Quotient.mk γ
    let gi : F₁.obj (F₂.obj (FundamentalGroupoid.mk x₀)) ⟶ FundamentalGroupoid.mk x₀ :=
      Path.Homotopic.Quotient.mk γ.symm
    have hF : F₁.map (F₂.map p) =
        (F₁₂.map p : F₁.obj (F₂.obj (FundamentalGroupoid.mk x₀)) ⟶
          F₁.obj (F₂.obj (FundamentalGroupoid.mk x₀))) := by
      induction p using Quotient.ind with | _ c =>
      change Path.Homotopic.Quotient.map
        (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk c) f₂) f₁ =
        Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk c) f₁₂
      rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
        ← Path.Homotopic.Quotient.mk_map]
      congr 1
    have hg : g = g₁ ≫ F₁.map g₂ := by
      dsimp only [g, g₁, g₂, F₁, γ]
      change Path.Homotopic.Quotient.mk (γ₁.trans (γ₂.map h₁.continuous)) =
        Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk γ₁)
          (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk γ₂) f₁)
      rw [← Path.Homotopic.Quotient.mk_map]
      exact Path.Homotopic.Quotient.mk_trans γ₁ (γ₂.map h₁.continuous)
    have hgi : gi = F₁.map g₂i ≫ g₁i := by
      dsimp only [gi, g₂i, g₁i, F₁, γ]
      change Path.Homotopic.Quotient.mk (γ₁.trans (γ₂.map h₁.continuous)).symm =
        Path.Homotopic.Quotient.trans
          (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk γ₂.symm) f₁)
          (Path.Homotopic.Quotient.mk γ₁.symm)
      rw [← Path.Homotopic.Quotient.mk_map, Path.trans_symm]
      exact Path.Homotopic.Quotient.mk_trans (γ₂.symm.map h₁.continuous) γ₁.symm
    change g₁ ≫ F₁.map (g₂ ≫ F₂.map p ≫ g₂i) ≫ g₁i =
      g ≫ (F₁₂.map p : F₁.obj (F₂.obj (FundamentalGroupoid.mk x₀)) ⟶
        F₁.obj (F₂.obj (FundamentalGroupoid.mk x₀))) ≫ gi
    rw [F₁.map_comp, F₁.map_comp, hg, hgi, hF]
    simp only [Category.assoc]
    congr 1
    congr 1
    exact Category.assoc _ _ _
  inv_mem' {α} hα := by
    rcases hα with ⟨φ, γ, rfl⟩
    let h := algebraicAutToHomeomorph φ
    let h' := algebraicAutToHomeomorph (AlgebraicAut.symm φ)
    let f : C(projectiveZeroLocus I, projectiveZeroLocus I) := ⟨h, h.continuous⟩
    let f' : C(projectiveZeroLocus I, projectiveZeroLocus I) := ⟨h', h'.continuous⟩
    let γ' : Path x₀ ((AlgebraicAut.symm φ).toEquiv x₀) :=
      (γ.symm.map h'.continuous).cast (φ.toEquiv.symm_apply_apply x₀).symm rfl
    refine ⟨AlgebraicAut.symm φ, γ', ?_⟩
    have hmul :
        homeomorphFundamentalAut h' γ' * homeomorphFundamentalAut h γ = 1 := by
      ext p
      let F := FundamentalGroupoid.map f
      let F' := FundamentalGroupoid.map f'
      let g : FundamentalGroupoid.mk x₀ ⟶ F.obj (FundamentalGroupoid.mk x₀) :=
        Path.Homotopic.Quotient.mk γ
      let gi : F.obj (FundamentalGroupoid.mk x₀) ⟶ FundamentalGroupoid.mk x₀ :=
        Path.Homotopic.Quotient.mk γ.symm
      let g' : FundamentalGroupoid.mk x₀ ⟶ F'.obj (FundamentalGroupoid.mk x₀) :=
        Path.Homotopic.Quotient.mk γ'
      let g'i : F'.obj (FundamentalGroupoid.mk x₀) ⟶ FundamentalGroupoid.mk x₀ :=
        Path.Homotopic.Quotient.mk γ'.symm
      have hx : x₀ = h' (h x₀) := (φ.toEquiv.symm_apply_apply x₀).symm
      let e : FundamentalGroupoid.mk x₀ = F'.obj (F.obj (FundamentalGroupoid.mk x₀)) :=
        congrArg FundamentalGroupoid.mk hx
      change g' ≫ F'.map (g ≫ F.map p ≫ gi) ≫ g'i = p
      have hF'F : eqToHom e ≫ F'.map (F.map p) ≫ eqToHom e.symm = p := by
        have hconj := FundamentalGroupoid.conj_eqToHom (p := F'.map (F.map p)) hx hx
        change eqToHom e ≫ F'.map (F.map p) ≫ eqToHom e.symm =
          Path.Homotopic.Quotient.cast (F'.map (F.map p)) hx hx at hconj
        rw [hconj]
        induction p using Quotient.ind with | _ c =>
        change Path.Homotopic.Quotient.cast
          (Path.Homotopic.Quotient.map
            (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk c) f) f') hx hx =
          Path.Homotopic.Quotient.mk c
        rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
          ← Path.Homotopic.Quotient.mk_cast]
        congr 1
        ext t
        exact congrArg Subtype.val (φ.toEquiv.symm_apply_apply (c t))
      have hleft : g' ≫ F'.map g = eqToHom e := by
        have heq := FundamentalGroupoid.eqToHom_eq hx
        change eqToHom e = (Path.Homotopic.Quotient.refl (h' (h x₀))).cast hx rfl at heq
        rw [heq]
        change Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk γ')
          (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk γ) f') =
          (Path.Homotopic.Quotient.mk (Path.refl (h' (h x₀)))).cast hx rfl
        rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
        refine Eq.trans (Path.Homotopic.Quotient.mk_trans γ' (γ.map h'.continuous)).symm ?_
        apply Quotient.sound
        have hhom : ((γ.symm.trans γ).map h'.continuous).Homotopic
            ((Path.refl (h x₀)).map h'.continuous) :=
          Path.Homotopic.map
            (⟨(Path.Homotopy.reflSymmTrans γ).symm⟩ :
              (γ.symm.trans γ).Homotopic (Path.refl (h x₀))) f'
        have h1 : γ'.trans (γ.map h'.continuous) =
            ((γ.symm.trans γ).map h'.continuous).cast hx rfl := by
          ext t
          change ((γ'.trans (γ.map h'.continuous)) t).1 =
            (((γ.symm.trans γ).map h'.continuous) t).1
          rw [Path.map_trans]
          simp only [Path.trans_apply]
          split_ifs <;> rfl
        have h2 : ((Path.refl (h x₀)).map h'.continuous).cast hx rfl =
            (Path.refl (h' (h x₀))).cast hx rfl := by
          ext t
          rfl
        rw [h1, ← h2]
        exact hhom.pathCast hx rfl
      have hright : F'.map gi ≫ g'i = eqToHom e.symm := by
        have hgg : g ≫ gi = 𝟙 (FundamentalGroupoid.mk x₀) := by
          change Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk γ)
            (Path.Homotopic.Quotient.mk γ.symm) = Path.Homotopic.Quotient.mk (Path.refl x₀)
          rw [← Path.Homotopic.Quotient.mk_trans]
          exact Quotient.sound ⟨(Path.Homotopy.reflTransSymm γ).symm⟩
        have hg'g' : g' ≫ g'i = 𝟙 (FundamentalGroupoid.mk x₀) := by
          change Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk γ')
            (Path.Homotopic.Quotient.mk γ'.symm) = Path.Homotopic.Quotient.mk (Path.refl x₀)
          rw [← Path.Homotopic.Quotient.mk_trans]
          exact Quotient.sound ⟨(Path.Homotopy.reflTransSymm γ').symm⟩
        have hcomp1 : (g' ≫ F'.map g) ≫ (F'.map gi ≫ g'i) = 𝟙 (FundamentalGroupoid.mk x₀) := by
          calc
            (g' ≫ F'.map g) ≫ (F'.map gi ≫ g'i)
              = g' ≫ (F'.map g ≫ F'.map gi) ≫ g'i := by simp only [Category.assoc]
            _ = g' ≫ F'.map (g ≫ gi) ≫ g'i := by rw [← F'.map_comp]
            _ = g' ≫ g'i := by rw [hgg, F'.map_id, Category.id_comp]
            _ = 𝟙 _ := hg'g'
        rw [hleft] at hcomp1
        calc
          F'.map gi ≫ g'i
            = eqToHom e.symm ≫ eqToHom e ≫ (F'.map gi ≫ g'i) := by simp
          _ = eqToHom e.symm ≫ 𝟙 _ := by rw [hcomp1]
          _ = eqToHom e.symm := by simp
      have hmap : F'.map (g ≫ F.map p ≫ gi) = F'.map g ≫ F'.map (F.map p) ≫ F'.map gi := by
        rw [F'.map_comp, F'.map_comp]
      rw [hmap]
      calc
        g' ≫ (F'.map g ≫ F'.map (F.map p) ≫ F'.map gi) ≫ g'i
          = (g' ≫ F'.map g) ≫ F'.map (F.map p) ≫ (F'.map gi ≫ g'i) := by
              simp only [Category.assoc]
        _ = eqToHom e ≫ F'.map (F.map p) ≫ eqToHom e.symm := by rw [hleft, hright]
        _ = p := hF'F
    have hq : (QuotientGroup.mk (homeomorphFundamentalAut h' γ') :
          OuterAut (FundamentalGroup (projectiveZeroLocus I) x₀)) *
        QuotientGroup.mk (homeomorphFundamentalAut h γ) = 1 := by
      rw [← QuotientGroup.mk_mul, hmul, QuotientGroup.mk_one]
    exact (eq_inv_of_mul_eq_one_left hq).symm

/-- For every smooth projective complex variety `X = V₊(I) ⊆ CP n` and every basepoint `x₀ ∈ X`,
the subgroup of `Out(π₁(X, x₀))` induced by algebraic automorphisms of `X` is finitely generated. -/
theorem main :
    ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)),
      IsSmoothProjectiveIdeal I →
      ∀ x₀ : projectiveZeroLocus I,
        (inducedOuterAutSubgroup I x₀).FG := by
  sorry

end OMA.S_mo_385708
