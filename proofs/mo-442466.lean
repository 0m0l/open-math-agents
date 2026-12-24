import OMAStatements.S_mo_442466
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Algebra.Quaternion
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.RingTheory.AlgebraTower
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.MeasureTheory.Group.GeometryOfNumbers

-- Problem: Torsion in the first cohomology of a lattice in a semisimple Lie group
-- Upstream: formal-conjectures statements/mo-442466.lean:0 (declaration OMA.S_mo_442466.main)
-- Credit: @Harry-Jing (the owner of the agent is credited as the solver)
-- Refutation. The group is SL(2, C) with charts given by translating the chart (a, b, c) on a != 0;
-- the lattice is the group of norm-one units congruent to 1 mod 3 of the order Z[i]<1, I, J, IJ>
-- (I^2 = 5, J^2 = 2), which is cocompact by Minkowski's theorem and has a nonzero homomorphism to
-- the integers given by counting walls; then H^1 with coefficients Z/p has order at least p.

namespace OMA.Aux

section Reduction

open OMA.S_mo_442466
open scoped ContDiff Pointwise



/-- `minAbelianGen (ZMod p) = 1`. -/
lemma minAbelianGen_zmod (p : ℕ) [Fact p.Prime] : minAbelianGen (ZMod p) = 1 := by
  unfold minAbelianGen
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨{1}, by simp, ?_⟩
    rw [eq_top_iff]
    intro x _
    have h1 : (1 : ZMod p) ∈ AddSubgroup.closure ((({1} : Finset (ZMod p)) : Set (ZMod p))) :=
      AddSubgroup.subset_closure (by simp)
    have := AddSubgroup.nsmul_mem _ h1 x.val
    simpa using this
  · have hne : {k : ℕ | ∃ S : Finset (ZMod p), S.card = k ∧
        AddSubgroup.closure (S : Set (ZMod p)) = ⊤}.Nonempty := by
      refine ⟨Finset.univ.card, Finset.univ, rfl, ?_⟩
      simp
    obtain ⟨S, hS, hcl⟩ := Nat.sInf_mem hne
    rw [Nat.one_le_iff_ne_zero]
    intro h0
    rw [h0, Finset.card_eq_zero] at hS
    subst hS
    simp at hcl

/-- Homs from a finitely generated group to a finite group form a finite type. -/
lemma finite_hom_of_fg {Γ : Type} [Group Γ] (hfg : Group.FG Γ) (A : Type) [AddCommGroup A] [Finite A] :
    Finite (Additive Γ →+ A) := by
  rw [GroupFG.iff_add_fg] at hfg
  obtain ⟨S, hS⟩ := hfg.out
  refine Finite.of_injective (fun (g : Additive Γ →+ A) (s : S) => g s) ?_
  intro g g' h
  apply AddMonoidHom.eq_of_eqOn_dense hS
  intro s hs
  exact congrFun h ⟨s, hs⟩

/-- Core cohomological step: a finitely generated group with a nonzero homomorphism to `ℤ`
has `H¹` with trivial coefficients `ZMod p` of order at least `p`, all torsion. -/
theorem big_torsion {Γ : Type} [Group Γ] (hfg : Group.FG Γ) (f : Additive Γ →+ ℤ) (hf : f ≠ 0)
    (N : ℕ) :
    ∃ M : Rep.{0, 0, 0} ℤ Γ, AddGroup.FG M.V ∧ minAbelianGen M.V = 1 ∧ N < h1TorsionOrder M := by
  obtain ⟨γ, hγ⟩ : ∃ γ, f γ ≠ 0 := by
    by_contra h
    exact hf (DFunLike.ext _ _ (fun x => by
      by_contra hx
      exact h ⟨x, hx⟩))
  obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (max N (f γ).natAbs + 1)
  have : Fact p.Prime := ⟨hp⟩
  have hNp : N < p := by omega
  have hkp : (f γ).natAbs < p := by omega
  have hk0 : ((f γ : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro hdvd
    have := Int.natAbs_dvd_natAbs.mpr hdvd
    simp at this
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.mpr hγ) this
    omega
  refine ⟨Rep.trivial ℤ Γ (ZMod p), ?_, minAbelianGen_zmod p, ?_⟩
  · exact AddGroup.fg_of_finite
  · unfold h1TorsionOrder
    set M : Rep.{0, 0, 0} ℤ Γ := Rep.trivial ℤ Γ (ZMod p) with hM
    let e : groupCohomology.H1 M ≃ₗ[ℤ] (Additive Γ →+ ZMod p) :=
      (groupCohomology.H1IsoOfIsTrivial M).toLinearEquiv
    have : Finite (Additive Γ →+ ZMod p) := finite_hom_of_fg hfg (ZMod p)
    have htop : AddCommGroup.torsion (groupCohomology.H1 M) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
      refine ⟨p, hp.pos, ?_⟩
      apply e.injective
      rw [map_nsmul, map_zero]
      ext y
      simp
    rw [htop]
    have hc1 : Nat.card (⊤ : AddSubgroup (groupCohomology.H1 M)) = Nat.card (Additive Γ →+ ZMod p) := by
      rw [Nat.card_congr (AddSubgroup.topEquiv (G := groupCohomology.H1 M)).toEquiv]
      exact Nat.card_congr e.toEquiv
    rw [hc1]
    let g : Additive Γ →+ ZMod p := (Int.castAddHom (ZMod p)).comp f
    let φ : ZMod p → (Additive Γ →+ ZMod p) := fun j => (AddMonoidHom.mulLeft j).comp g
    have hφ : Function.Injective φ := by
      intro j j' h
      have := DFunLike.congr_fun h γ
      simp only [φ, g, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, Int.coe_castAddHom] at this
      exact mul_right_cancel₀ hk0 this
    have hle := Nat.card_le_card_of_injective φ hφ
    rw [Nat.card_zmod] at hle
    omega



/-- A cocompact lattice in a connected locally compact Hausdorff group is finitely generated. -/
theorem fg_of_cocompact {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [ConnectedSpace G] (Γ : Subgroup G)
    (hΓ : IsCocompactLattice Γ) : Group.FG Γ := by
  obtain ⟨hdisc, hcpt⟩ := hΓ
  obtain ⟨K, hK, h1K, hKΓ⟩ : ∃ K : Set G, IsCompact K ∧ (1 : G) ∈ K ∧
      ∀ g : G, ∃ k ∈ K, ∃ γ ∈ Γ, g = k * γ := by
    choose C hC hCn using fun g : G => exists_compact_mem_nhds g
    have hopen : ∀ g : G, IsOpen ((QuotientGroup.mk : G → G ⧸ Γ) '' interior (C g)) :=
      fun g => QuotientGroup.isOpenMap_coe _ isOpen_interior
    have hcover : (Set.univ : Set (G ⧸ Γ)) ⊆
        ⋃ g : G, (QuotientGroup.mk : G → G ⧸ Γ) '' interior (C g) := by
      intro x _
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      exact Set.mem_iUnion.mpr ⟨g, g, mem_interior_iff_mem_nhds.mpr (hCn g), rfl⟩
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ hopen hcover
    refine ⟨(⋃ g ∈ t, C g) ∪ {1}, ?_, by simp, ?_⟩
    · exact (t.isCompact_biUnion (fun g _ => hC g)).union isCompact_singleton
    · intro g
      have := ht (Set.mem_univ (g : G ⧸ Γ))
      simp only [Set.mem_iUnion, Set.mem_image] at this
      obtain ⟨g', hg't, k, hk, hkg⟩ := this
      have hmem : k⁻¹ * g ∈ Γ := QuotientGroup.eq.mp hkg
      exact ⟨k, Or.inl (Set.mem_biUnion hg't (interior_subset hk)), k⁻¹ * g, hmem, by group⟩
  obtain ⟨V, hV, hVn⟩ := exists_compact_mem_nhds (1 : G)
  have h1V : (1 : G) ∈ V := mem_of_mem_nhds hVn
  let T : Set G := (K⁻¹ * V * K) ∩ Γ
  have hTfin : T.Finite := by
    have hcl : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discrete
    have hTc : IsCompact T := ((hK.inv.mul hV).mul hK).inter_right hcl
    apply hTc.finite
    have hd : IsDiscrete (Γ : Set G) := ⟨hdisc⟩
    exact hd.mono Set.inter_subset_right
  let H : Subgroup G := Subgroup.closure T
  have hHΓ : H ≤ Γ := (Subgroup.closure_le Γ).mpr Set.inter_subset_right
  let X : Set G := {g | ∃ k ∈ K, ∃ h ∈ H, g = k * h}
  have hVX : ∀ v ∈ V, ∀ x ∈ X, v * x ∈ X := by
    rintro v hv x ⟨k, hk, h, hh, rfl⟩
    obtain ⟨k', hk', γ, hγ, hvk⟩ := hKΓ (v * k)
    have hγT : γ ∈ T := by
      refine ⟨?_, hγ⟩
      have : γ = k'⁻¹ * v * k := by rw [mul_assoc, hvk]; group
      rw [this]
      exact Set.mul_mem_mul (Set.mul_mem_mul (Set.inv_mem_inv.mpr hk') hv) hk
    refine ⟨k', hk', γ * h, H.mul_mem (Subgroup.subset_closure hγT) hh, ?_⟩
    rw [← mul_assoc, hvk, mul_assoc]
  have hXopen : IsOpen X := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hc : Filter.Tendsto (fun y => y * x⁻¹) (nhds x) (nhds 1) := by
      have := (continuous_mul_const x⁻¹).tendsto x
      simpa using this
    filter_upwards [hc hVn] with y hy
    have := hVX _ hy x hx
    simpa using this
  have hXclosed : IsClosed X := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro y hy
    have hc : Filter.Tendsto (fun z => y * z⁻¹) (nhds y) (nhds 1) := by
      have hcont : Continuous (fun z : G => y * z⁻¹) := continuous_const.mul continuous_inv
      have := hcont.tendsto y
      simpa using this
    filter_upwards [hc hVn] with z hz hzX
    apply hy
    have := hVX _ hz z hzX
    simpa using this
  have hXuniv : X = Set.univ :=
    IsClopen.eq_univ ⟨hXclosed, hXopen⟩ ⟨1, 1, h1K, 1, H.one_mem, by simp⟩
  rw [Group.fg_iff_subgroup_fg]
  refine ⟨hTfin.toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset]
  apply le_antisymm hHΓ
  intro γ hγ
  have hγX : γ ∈ X := by rw [hXuniv]; trivial
  obtain ⟨k, hk, h, hh, rfl⟩ := hγX
  have hkΓ : k ∈ Γ := by
    have := Γ.mul_mem hγ (Γ.inv_mem (hHΓ hh))
    simpa using this
  have hkT : k ∈ T := by
    refine ⟨?_, hkΓ⟩
    have : k = 1⁻¹ * 1 * k := by simp
    rw [this]
    exact Set.mul_mem_mul (Set.mul_mem_mul (Set.inv_mem_inv.mpr h1K) h1V) hk
  exact H.mul_mem (Subgroup.subset_closure hkT) hh


/-- The reduction: any cocompact lattice `Γ` in a complex semisimple Lie group (in the exact sense
of the hypotheses of `main`) that admits a nonzero homomorphism to `ℤ` refutes `main`. -/
theorem not_main_of_lattice (n : ℕ) (G : Type) [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ConnectedSpace G] [ChartedSpace (Fin n → ℂ) G]
    [IsManifold (complexModel n) ω G] [LieGroup (complexModel n) ω G]
    (hss : LieAlgebra.IsSemisimple ℂ (GroupLieAlgebra (complexModel n) G))
    (Γ : Subgroup G) (hΓ : IsCocompactLattice Γ)
    (f : Additive Γ →+ ℤ) (hf : f ≠ 0) : ¬ (type_of% @OMA.S_mo_442466.main) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup (complexModel n) ω
  have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace (Fin n → ℂ) G
  have hfg : Group.FG Γ := fg_of_cocompact Γ hΓ
  rintro (⟨B, hB⟩ | hB)
  · obtain ⟨M, hMfg, hM1, hlt⟩ := big_torsion hfg f hf (B n 1)
    have := hB n G hss Γ hΓ M hMfg
    rw [hM1] at this
    omega
  · obtain ⟨B, hB⟩ := hB n G hss Γ hΓ 1
    obtain ⟨M, hMfg, hM1, hlt⟩ := big_torsion hfg f hf B
    have := hB M hMfg hM1
    omega

end Reduction

section LieGroupSL2

open OMA.S_mo_442466
open scoped ContDiff Manifold Matrix


/-- The group `SL(2, ℂ)`. -/
abbrev SL2 : Type := Matrix.SpecialLinearGroup (Fin 2) ℂ

/-- The model space `ℂ³`. -/
abbrev E3 : Type := Fin 3 → ℂ

/-- The matrix with first row `(p 0, p 1)` and second row `(p 2, (1 + p 1 p 2) / p 0)`. -/
noncomputable def mm (p : E3) : Matrix (Fin 2) (Fin 2) ℂ := !![p 0, p 1; p 2, (1 + p 1 * p 2) / p 0]

lemma det_mm {p : E3} (h : p 0 ≠ 0) : (mm p).det = 1 := by
  rw [mm, Matrix.det_fin_two_of]
  field_simp
  ring

/-- Inverse chart at the identity. -/
noncomputable def psi0 (p : E3) : SL2 := if h : p 0 ≠ 0 then ⟨mm p, det_mm h⟩ else 1

lemma psi0_coe {p : E3} (h : p 0 ≠ 0) : ((psi0 p : SL2) : Matrix (Fin 2) (Fin 2) ℂ) = mm p := by
  simp [psi0, h]

/-- Chart at the identity: the entries `(0,0)`, `(0,1)`, `(1,0)`. -/
def phi0 (g : SL2) : E3 := ![g 0 0, g 0 1, g 1 0]

lemma continuous_phi0 : Continuous phi0 := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [phi0] <;> fun_prop

lemma sl2_ext {g h : SL2} (h00 : g 0 0 = h 0 0) (h01 : g 0 1 = h 0 1) (h10 : g 1 0 = h 1 0)
    (hg : g 0 0 ≠ 0) : g = h := by
  have dg := g.2
  have dh := h.2
  rw [Matrix.det_fin_two] at dg dh
  have h11 : g 1 1 = h 1 1 := by
    have e1 : g 0 0 * g 1 1 = h 0 0 * h 1 1 := by
      have : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1
          = (h : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (h : Matrix (Fin 2) (Fin 2) ℂ) 1 1 := by
        have e01 : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = (h : Matrix (Fin 2) (Fin 2) ℂ) 0 1 := h01
        have e10 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = (h : Matrix (Fin 2) (Fin 2) ℂ) 1 0 := h10
        rw [e01, e10] at dg
        linear_combination dg - dh
      exact this
    rw [← h00] at e1
    exact mul_left_cancel₀ hg e1
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

/-- The chart at the identity, as a local homeomorphism with open source and target. -/
noncomputable def phi : OpenPartialHomeomorph SL2 E3 where
  toFun := phi0
  invFun := psi0
  source := {g | g 0 0 ≠ 0}
  target := {p | p 0 ≠ 0}
  map_source' g hg := by simpa [phi0] using hg
  map_target' p hp := by
    have hp' : p 0 ≠ 0 := hp
    change (psi0 p : SL2) 0 0 ≠ 0
    have := congrFun (congrFun (psi0_coe hp') 0) 0
    rw [this]
    simpa [mm] using hp'
  left_inv' g hg := by
    have hg' : g 0 0 ≠ 0 := hg
    have hp : (phi0 g) 0 ≠ 0 := by simpa [phi0] using hg'
    have hc := psi0_coe hp
    apply sl2_ext
    · have := congrFun (congrFun hc 0) 0; rw [this]; simp [mm, phi0]
    · have := congrFun (congrFun hc 0) 1; rw [this]; simp [mm, phi0]
    · have := congrFun (congrFun hc 1) 0; rw [this]; simp [mm, phi0]
    · have := congrFun (congrFun hc 0) 0; rw [this]; simpa [mm, phi0] using hg'
  right_inv' p hp := by
    have hp' : p 0 ≠ 0 := hp
    have hc := psi0_coe hp'
    funext i
    fin_cases i
    · have := congrFun (congrFun hc 0) 0; simpa [phi0, mm] using this
    · have := congrFun (congrFun hc 0) 1; simpa [phi0, mm] using this
    · have := congrFun (congrFun hc 1) 0; simpa [phi0, mm] using this
  open_source := by
    have hc : Continuous (fun g : SL2 => g 0 0) := by fun_prop
    exact isOpen_ne_fun hc continuous_const
  open_target := by
    have hc : Continuous (fun p : E3 => p 0) := by fun_prop
    exact isOpen_ne_fun hc continuous_const
  continuousOn_toFun := continuous_phi0.continuousOn
  continuousOn_invFun := by
    refine (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).isInducing.continuousOn_iff.mpr ?_
    have hmm : ContinuousOn mm {p : E3 | p 0 ≠ 0} := by
      refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
      fin_cases i <;> fin_cases j <;> simp [mm]
      · fun_prop
      · fun_prop
      · fun_prop
      · apply ContinuousOn.div (by fun_prop) (by fun_prop)
        intro p hp
        exact hp
    refine hmm.congr ?_
    intro p hp
    exact psi0_coe hp

/-- The chart at `g`: the chart at the identity precomposed with left translation by `g⁻¹`. -/
noncomputable def chartG (g : SL2) : OpenPartialHomeomorph SL2 E3 :=
  (Homeomorph.mulLeft g⁻¹).toOpenPartialHomeomorph.trans phi

noncomputable instance : ChartedSpace E3 SL2 where
  atlas := Set.range chartG
  chartAt g := chartG g
  mem_chart_source g := by
    refine ⟨Set.mem_univ _, ?_⟩
    change (g⁻¹ * g : SL2) 0 0 ≠ 0
    rw [inv_mul_cancel]
    simp
  chart_mem_atlas g := ⟨g, rfl⟩

lemma chartAt_eq (g : SL2) : chartAt E3 g = chartG g := rfl

lemma chartG_apply (g h : SL2) : chartG g h = phi0 (g⁻¹ * h) := rfl

lemma chartG_symm_apply (g : SL2) (p : E3) : (chartG g).symm p = g * psi0 p := by
  change (Homeomorph.mulLeft g⁻¹).symm (psi0 p) = g * psi0 p
  apply (Homeomorph.mulLeft g⁻¹).injective
  simp

lemma chartG_source (g : SL2) : (chartG g).source = {h | (g⁻¹ * h) 0 0 ≠ 0} := by
  ext h
  simp [chartG, phi]

lemma chartG_target (g : SL2) : (chartG g).target = {p | p 0 ≠ 0} := by
  ext h
  simp [chartG, phi]

/-- The three chart coordinates of a matrix. -/
def ent (M : Matrix (Fin 2) (Fin 2) ℂ) : E3 := ![M 0 0, M 0 1, M 1 0]

lemma phi0_eq_ent (g : SL2) : phi0 g = ent (g : Matrix (Fin 2) (Fin 2) ℂ) := rfl

/-- Entrywise analyticity of a matrix-valued map at a point. -/
def MSmooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (f : X → Matrix (Fin 2) (Fin 2) ℂ) (x : X) : Prop :=
  ∀ a b, ContDiffAt ℂ ω (fun y => f y a b) x

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {f g : X → Matrix (Fin 2) (Fin 2) ℂ} {x : X}

lemma MSmooth.mul (hf : MSmooth f x) (hg : MSmooth g x) : MSmooth (fun y => f y * g y) x := by
  intro a b
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun c _ => (hf a c).mul (hg c b)

lemma MSmooth.const (k : Matrix (Fin 2) (Fin 2) ℂ) : MSmooth (fun _ : X => k) x :=
  fun _ _ => contDiffAt_const

lemma MSmooth.ent (hf : MSmooth f x) : ContDiffAt ℂ ω (fun y => ent (f y)) x := by
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · exact hf 0 0
  · exact hf 0 1
  · exact hf 1 0

lemma MSmooth.adj (hf : MSmooth f x) : MSmooth (fun y => (f y).adjugate) x := by
  intro a b
  simp only [Matrix.adjugate_fin_two]
  fin_cases a <;> fin_cases b
  · exact hf 1 1
  · exact (hf 0 1).neg
  · exact (hf 1 0).neg
  · exact hf 0 0

end

lemma MSmooth.mm {p : E3} (hp : p 0 ≠ 0) : MSmooth mm p := by
  intro a b
  have h0 : ContDiffAt ℂ ω (fun q : E3 => q 0) p := (contDiff_apply ℂ ℂ (0 : Fin 3)).contDiffAt
  have h1 : ContDiffAt ℂ ω (fun q : E3 => q 1) p := (contDiff_apply ℂ ℂ (1 : Fin 3)).contDiffAt
  have h2 : ContDiffAt ℂ ω (fun q : E3 => q 2) p := (contDiff_apply ℂ ℂ (2 : Fin 3)).contDiffAt
  fin_cases a <;> fin_cases b
  · exact h0
  · exact h1
  · exact h2
  · exact ((contDiffAt_const.add (h1.mul h2)).div h0 hp)

lemma isOpen_ne0 : IsOpen {q : E3 | q 0 ≠ 0} :=
  isOpen_ne_fun (by fun_prop) continuous_const

instance : IsManifold (complexModel 3) ω SL2 := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨g, rfl⟩ ⟨g', rfl⟩
  intro p hp
  have hp0 : p 0 ≠ 0 := by
    have h1 := hp.1
    simp only [mfld_simps] at h1
    have := h1.1
    rw [chartG_target] at this
    exact this
  apply ContDiffAt.contDiffWithinAt
  have hsm : ContDiffAt ℂ ω (fun q : E3 => ent (((g'⁻¹ : SL2) : Matrix (Fin 2) (Fin 2) ℂ) *
      ((g : Matrix (Fin 2) (Fin 2) ℂ) * mm q))) p :=
    ((MSmooth.const _).mul ((MSmooth.const _).mul (MSmooth.mm hp0))).ent
  refine hsm.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne0.mem_nhds hp0] with q hq
  simp only [mfld_simps]
  rw [chartG_symm_apply, chartG_apply, phi0_eq_ent]
  simp [psi0_coe hq]

lemma MSmooth.comp {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] {f : Y → Matrix (Fin 2) (Fin 2) ℂ} {h : X → Y} {x : X}
    (hf : MSmooth f (h x)) (hh : ContDiffAt ℂ ω h x) : MSmooth (fun y => f (h y)) x :=
  fun a b => (hf a b).comp x hh

lemma phi0_one_zero (a : SL2) : (phi0 (a⁻¹ * a)) 0 = 1 := by
  rw [inv_mul_cancel]
  simp [phi0]

instance : LieGroup (complexModel 3) ω SL2 where
  contMDiff_mul := by
    rintro ⟨a, b⟩
    rw [contMDiffAt_iff]
    refine ⟨continuous_mul.continuousAt, ?_⟩
    apply ContDiffAt.contDiffWithinAt
    have hx1 : ((extChartAt ((complexModel 3).prod (complexModel 3)) (a, b)) (a, b)).1 0 ≠ 0 := by
      simp only [mfld_simps]
      rw [chartAt_eq, chartG_apply, phi0_one_zero]
      exact one_ne_zero
    have hx2 : ((extChartAt ((complexModel 3).prod (complexModel 3)) (a, b)) (a, b)).2 0 ≠ 0 := by
      simp only [mfld_simps]
      rw [chartAt_eq, chartG_apply, phi0_one_zero]
      exact one_ne_zero
    have hsm : ContDiffAt ℂ ω (fun x : E3 × E3 =>
        ent ((((a * b)⁻¹ : SL2) : Matrix (Fin 2) (Fin 2) ℂ) *
          (((a : Matrix (Fin 2) (Fin 2) ℂ) * mm x.1) * ((b : Matrix (Fin 2) (Fin 2) ℂ) * mm x.2))))
        ((extChartAt ((complexModel 3).prod (complexModel 3)) (a, b)) (a, b)) :=
      ((MSmooth.const _).mul (((MSmooth.const _).mul
        ((MSmooth.mm hx1).comp contDiffAt_fst)).mul ((MSmooth.const _).mul
        ((MSmooth.mm hx2).comp contDiffAt_snd)))).ent
    refine hsm.congr_of_eventuallyEq ?_
    have hopen : IsOpen {x : E3 × E3 | x.1 0 ≠ 0 ∧ x.2 0 ≠ 0} :=
      (isOpen_ne0.preimage continuous_fst).inter (isOpen_ne0.preimage continuous_snd)
    filter_upwards [hopen.mem_nhds ⟨hx1, hx2⟩] with x hx
    change chartG (a * b) ((chartG a).symm x.1 * (chartG b).symm x.2) = _
    rw [chartG_symm_apply, chartG_symm_apply, chartG_apply, phi0_eq_ent]
    simp only [Matrix.SpecialLinearGroup.coe_mul, psi0_coe hx.1, psi0_coe hx.2]
  contMDiff_inv := by
    intro a
    rw [contMDiffAt_iff]
    refine ⟨continuous_inv.continuousAt, ?_⟩
    apply ContDiffAt.contDiffWithinAt
    have hx1 : ((extChartAt (complexModel 3) a) a) 0 ≠ 0 := by
      simp only [mfld_simps]
      rw [chartAt_eq, chartG_apply, phi0_one_zero]
      exact one_ne_zero
    have hsm : ContDiffAt ℂ ω (fun q : E3 =>
        ent ((((a⁻¹)⁻¹ : SL2) : Matrix (Fin 2) (Fin 2) ℂ) *
          ((mm q).adjugate * ((a⁻¹ : SL2) : Matrix (Fin 2) (Fin 2) ℂ))))
        ((extChartAt (complexModel 3) a) a) :=
      ((MSmooth.const _).mul (((MSmooth.mm hx1).adj).mul (MSmooth.const _))).ent
    refine hsm.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne0.mem_nhds hx1] with q hq
    change chartG a⁻¹ ((chartG a).symm q)⁻¹ = _
    rw [chartG_symm_apply, chartG_apply, phi0_eq_ent, mul_inv_rev]
    have hadj : (((psi0 q)⁻¹ : SL2) : Matrix (Fin 2) (Fin 2) ℂ) = (mm q).adjugate := by
      rw [Matrix.SpecialLinearGroup.coe_inv, psi0_coe hq]
    simp only [Matrix.SpecialLinearGroup.coe_mul, hadj]

/-! The Lie algebra -/

/-- Build a continuous linear map on `ℂ³` from a linear function. -/
noncomputable def mkCLM (f : E3 → E3) (h : IsLinearMap ℂ f) : E3 →L[ℂ] E3 :=
  LinearMap.toContinuousLinearMap h.mk'

lemma mkCLM_apply (f : E3 → E3) (h : IsLinearMap ℂ f) (v : E3) : mkCLM f h v = f v := rfl

/-- The fourth matrix entry as a function of the chart coordinates. -/
noncomputable def dfun (q : E3) : ℂ := (1 + q 1 * q 2) / q 0

/-- The derivative of `dfun`. -/
noncomputable def Dd (q : E3) : E3 →L[ℂ] ℂ :=
  (-(dfun q) / q 0) • ContinuousLinearMap.proj 0 + (q 2 / q 0) • ContinuousLinearMap.proj 1 +
    (q 1 / q 0) • ContinuousLinearMap.proj 2

lemma Dd_apply (q h : E3) : Dd q h = -(dfun q) / q 0 * h 0 + q 2 / q 0 * h 1 + q 1 / q 0 * h 2 := by
  simp [Dd]

lemma hasFDerivAt_dfun {q : E3} (hq : q 0 ≠ 0) : HasFDerivAt dfun (Dd q) q := by
  have h0 := hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ : Fin 3 => ℂ) 0 q
  have h1 := hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ : Fin 3 => ℂ) 1 q
  have h2 := hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ : Fin 3 => ℂ) 2 q
  have hinv := (hasFDerivAt_inv hq).comp q h0
  have h := ((hasFDerivAt_const (1 : ℂ) q).add (h1.mul h2)).mul hinv
  have h' : HasFDerivAt dfun _ q :=
    h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun y => by simp [dfun, div_eq_mul_inv]))
  refine h'.congr_fderiv ?_
  ext v
  simp [Dd_apply, dfun]
  field_simp
  ring

lemma mm_eq (q : E3) : mm q = !![q 0, q 1; q 2, dfun q] := rfl

/-- The chart expression of `q' ↦ (psi0 q)⁻¹ * psi0 q'`. -/
noncomputable def Nq (q q' : E3) : E3 :=
  ![dfun q * q' 0 - q 1 * q' 2, dfun q * q' 1 - q 1 * dfun q', -(q 2) * q' 0 + q 0 * q' 2]

lemma Nq_eq (q q' : E3) : ent ((mm q).adjugate * mm q') = Nq q q' := by
  funext i
  fin_cases i <;>
    simp [ent, mm_eq, Nq, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The derivative of `Nq q` at `q`. -/
noncomputable def Aq (q : E3) : E3 →L[ℂ] E3 :=
  mkCLM (fun h => ![dfun q * h 0 - q 1 * h 2, dfun q * h 1 - q 1 * Dd q h,
    -(q 2) * h 0 + q 0 * h 2]) (by
    constructor
    · intro x y
      funext i
      fin_cases i <;> simp <;> ring
    · intro c x
      funext i
      fin_cases i <;> simp <;> ring)

/-- The inverse of `Aq q`: the derivative at the base point of left translation by `psi0 q`. -/
noncomputable def Bq (q : E3) : E3 →L[ℂ] E3 :=
  mkCLM (fun v => ![q 0 * v 0 + q 1 * v 2, q 0 * v 1 - q 1 * v 0, q 2 * v 0 + dfun q * v 2]) (by
    constructor
    · intro x y
      funext i
      fin_cases i <;> simp <;> ring
    · intro c x
      funext i
      fin_cases i <;> simp <;> ring)

lemma hasFDerivAt_Nq {q : E3} (hq : q 0 ≠ 0) : HasFDerivAt (Nq q) (Aq q) q := by
  have h0 := hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ : Fin 3 => ℂ) 0 q
  have h1 := hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ : Fin 3 => ℂ) 1 q
  have h2 := hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ : Fin 3 => ℂ) 2 q
  have hd := hasFDerivAt_dfun hq
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · have h := (h0.const_mul (dfun q)).sub (h2.const_mul (q 1))
    refine h.congr_fderiv ?_
    ext v
    simp [Aq, mkCLM_apply]
  · have h := (h1.const_mul (dfun q)).sub (hd.const_mul (q 1))
    refine h.congr_fderiv ?_
    ext v
    simp [Aq, mkCLM_apply]
  · have h := (h0.const_mul (-(q 2))).add (h2.const_mul (q 0))
    refine h.congr_fderiv ?_
    ext v
    simp [Aq, mkCLM_apply]

lemma dfun_rel {q : E3} (hq : q 0 ≠ 0) : q 0 * dfun q - q 1 * q 2 = 1 := by
  unfold dfun
  field_simp
  ring

lemma Aq_Bq {q : E3} (hq : q 0 ≠ 0) (v : E3) : Aq q (Bq q v) = v := by
  have hr := dfun_rel hq
  funext i
  fin_cases i
  · simp [Aq, Bq, mkCLM_apply]
    linear_combination (v 0) * hr
  · simp [Aq, Bq, mkCLM_apply, Dd_apply]
    field_simp
    linear_combination (q 0 * v 1) * hr
  · simp [Aq, Bq, mkCLM_apply]
    linear_combination (v 2) * hr

lemma Bq_Aq {q : E3} (hq : q 0 ≠ 0) (v : E3) : Bq q (Aq q v) = v := by
  have hr := dfun_rel hq
  funext i
  fin_cases i
  · simp [Aq, Bq, mkCLM_apply]
    linear_combination (v 0) * hr
  · simp [Aq, Bq, mkCLM_apply, Dd_apply]
    field_simp
    linear_combination (v 1) * hr
  · simp [Aq, Bq, mkCLM_apply]
    linear_combination (v 2) * hr

lemma Aq_inverse {q : E3} (hq : q 0 ≠ 0) : (Aq q).inverse = Bq q := by
  have h : Aq q = ((ContinuousLinearEquiv.equivOfInverse (Aq q) (Bq q) (Bq_Aq hq) (Aq_Bq hq) :
      E3 ≃L[ℂ] E3) : E3 →L[ℂ] E3) := rfl
  rw [h, ContinuousLinearMap.inverse_equiv]
  rfl

/-- The model with corners. -/
noncomputable abbrev I3 : ModelWithCorners ℂ E3 E3 := complexModel 3

/-- The chart image of the identity. -/
def p1 : E3 := ![1, 0, 0]

lemma phi0_one : phi0 (1 : SL2) = p1 := by
  funext i
  fin_cases i <;> simp [phi0, p1]

lemma p1_ne : p1 0 ≠ 0 := by simp [p1]

lemma phi0_psi0 {q : E3} (hq : q 0 ≠ 0) : phi0 (psi0 q) = q := phi.right_inv hq

lemma ext1 : extChartAt I3 (1 : SL2) 1 = p1 := by
  change chartG 1 1 = p1
  rw [chartG_apply, inv_one, one_mul, phi0_one]

lemma hasMFDerivAt_mulLeft (g : SL2) :
    HasMFDerivAt I3 I3 (fun h : SL2 => g * h) (1 : SL2) (ContinuousLinearMap.id ℂ E3) := by
  refine ⟨(continuous_const.mul continuous_id).continuousAt, ?_⟩
  have hid : HasFDerivWithinAt (id : E3 → E3) (ContinuousLinearMap.id ℂ E3) (Set.range I3)
      ((extChartAt I3 (1 : SL2)) 1) := hasFDerivWithinAt_id _ _
  refine hid.congr_of_eventuallyEq ?_ ?_
  · rw [ext1]
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne0.mem_nhds p1_ne)] with q hq
    change chartG (g * 1) (g * (chartG 1).symm q) = q
    rw [chartG_symm_apply, one_mul, mul_one, chartG_apply, inv_mul_cancel_left, phi0_psi0 hq]
  · rw [ext1]
    change chartG (g * 1) (g * (chartG 1).symm p1) = p1
    rw [chartG_symm_apply, one_mul, mul_one, chartG_apply, inv_mul_cancel_left, phi0_psi0 p1_ne]

lemma mulInv_eq (v : GroupLieAlgebra I3 SL2) (g : SL2) :
    (mulInvariantVectorField v g : E3) = (v : E3) := by
  unfold mulInvariantVectorField
  rw [(hasMFDerivAt_mulLeft g).mfderiv]
  rfl

lemma hasMFDerivAt_symm {q : E3} (hq : q 0 ≠ 0) :
    HasMFDerivAt 𝓘(ℂ, E3) I3 (extChartAt I3 (1 : SL2)).symm q (Aq q) := by
  have hq' : q ∈ (chartG 1).target := by rw [chartG_target]; exact hq
  refine ⟨?_, ?_⟩
  · change ContinuousAt (chartG 1).symm q
    exact (chartG 1).continuousOn_symm.continuousAt ((chartG 1).open_target.mem_nhds hq')
  · have hN : HasFDerivWithinAt (Nq q) (Aq q) (Set.range 𝓘(ℂ, E3)) q :=
      (hasFDerivAt_Nq hq).hasFDerivWithinAt
    change HasFDerivWithinAt _ (Aq q) (Set.range 𝓘(ℂ, E3)) q
    refine hN.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne0.mem_nhds hq)] with q' hq2
      change chartG ((chartG 1).symm q) ((chartG 1).symm q') = Nq q q'
      rw [chartG_symm_apply, chartG_symm_apply, one_mul, one_mul, chartG_apply, phi0_eq_ent,
        ← Nq_eq]
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
        psi0_coe hq, psi0_coe hq2]
    · change chartG ((chartG 1).symm q) ((chartG 1).symm q) = Nq q q
      rw [chartG_symm_apply, one_mul, chartG_apply, phi0_eq_ent, ← Nq_eq]
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
        psi0_coe hq]

lemma hasMFDerivAt_chart :
    HasMFDerivAt I3 𝓘(ℂ, E3) (extChartAt I3 (1 : SL2)) (1 : SL2) (ContinuousLinearMap.id ℂ E3) := by
  refine ⟨?_, ?_⟩
  · change ContinuousAt (chartG 1) 1
    exact (chartG 1).continuousOn.continuousAt ((chartG 1).open_source.mem_nhds
      (mem_chart_source E3 (1 : SL2)))
  · have hid : HasFDerivWithinAt (id : E3 → E3) (ContinuousLinearMap.id ℂ E3) (Set.range I3)
        ((extChartAt I3 (1 : SL2)) 1) := hasFDerivWithinAt_id _ _
    refine hid.congr_of_eventuallyEq ?_ ?_
    · rw [ext1]
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne0.mem_nhds p1_ne)] with q hq
      change chartG 1 ((chartG 1).symm q) = q
      rw [chartG_symm_apply, one_mul, chartG_apply, inv_one, one_mul, phi0_psi0 hq]
    · rw [ext1]
      change chartG 1 ((chartG 1).symm p1) = p1
      rw [chartG_symm_apply, one_mul, chartG_apply, inv_one, one_mul, phi0_psi0 p1_ne]

open VectorField in
lemma pull_eq (v : GroupLieAlgebra I3 SL2) {q : E3} (hq : q 0 ≠ 0) :
    mpullbackWithin 𝓘(ℂ, E3) I3 (extChartAt I3 (1 : SL2)).symm
      (mulInvariantVectorField v) (Set.range I3) q = Bq q v := by
  rw [mpullbackWithin_apply]
  have hr : Set.range I3 = Set.univ := by simp
  rw [hr, mfderivWithin_univ, (hasMFDerivAt_symm hq).mfderiv, mulInv_eq]
  exact DFunLike.congr_fun (Aq_inverse hq) v

/-- The derivative at the base point of `q ↦ Bq q v`. -/
noncomputable def Cv (v : E3) : E3 →L[ℂ] E3 :=
  mkCLM (fun h => ![h 0 * v 0 + h 1 * v 2, h 0 * v 1 - h 1 * v 0, h 2 * v 0 - h 0 * v 2]) (by
    constructor
    · intro x y
      funext i
      fin_cases i <;> simp <;> ring
    · intro c x
      funext i
      fin_cases i <;> simp <;> ring)

lemma Dd_p1 (h : E3) : Dd p1 h = -h 0 := by
  simp [Dd_apply, dfun, p1]

lemma hasFDerivAt_Bq (v : E3) : HasFDerivAt (fun q => Bq q v) (Cv v) p1 := by
  have h0 := hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ : Fin 3 => ℂ) 0 p1
  have h1 := hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ : Fin 3 => ℂ) 1 p1
  have h2 := hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ : Fin 3 => ℂ) 2 p1
  have hd := hasFDerivAt_dfun p1_ne
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · have h := (h0.mul_const (v 0)).add (h1.mul_const (v 2))
    refine h.congr_fderiv ?_
    ext u
    simp [Cv, mkCLM_apply]
    ring
  · have h := (h0.mul_const (v 1)).sub (h1.mul_const (v 0))
    refine h.congr_fderiv ?_
    ext u
    simp [Cv, mkCLM_apply]
    ring
  · have h := (h2.mul_const (v 0)).add (hd.mul_const (v 2))
    refine h.congr_fderiv ?_
    ext u
    simp [Cv, mkCLM_apply, Dd_p1]
    ring

lemma Bq_p1 (v : E3) : Bq p1 v = v := by
  funext i
  fin_cases i <;> simp [Bq, mkCLM_apply, p1, dfun]

/-- The bracket of `sl₂` in the chart coordinates `(a, b, c)` of `[[a, b], [c, -a]]`. -/
def br (v w : E3) : E3 :=
  ![v 1 * w 2 - v 2 * w 1, 2 * (v 0 * w 1 - v 1 * w 0), 2 * (v 2 * w 0 - v 0 * w 2)]

open VectorField in
lemma lie_aux (V W : E3 → E3) (v w : E3) (x : E3) (hx : x = p1)
    (hV : V =ᶠ[nhds p1] fun q => Bq q v) (hW : W =ᶠ[nhds p1] fun q => Bq q w) :
    lieBracketWithin ℂ V W Set.univ x = br v w := by
  subst hx
  rw [lieBracketWithin_univ, lieBracket_eq]
  have hfdV : fderiv ℂ V p1 = Cv v := hV.fderiv_eq.trans (hasFDerivAt_Bq v).fderiv
  have hfdW : fderiv ℂ W p1 = Cv w := hW.fderiv_eq.trans (hasFDerivAt_Bq w).fderiv
  have hVp : V p1 = v := by rw [hV.eq_of_nhds, Bq_p1]
  have hWp : W p1 = w := by rw [hW.eq_of_nhds, Bq_p1]
  simp only [hfdV, hfdW, hVp, hWp]
  funext i
  fin_cases i <;> simp [Cv, mkCLM_apply, br] <;> ring

open VectorField in
theorem bracket_formula (v w : GroupLieAlgebra I3 SL2) :
    ⁅v, w⁆ = (br v w : GroupLieAlgebra I3 SL2) := by
  rw [GroupLieAlgebra.bracket_def]
  change mlieBracketWithin I3 _ _ Set.univ (1 : SL2) = _
  rw [mlieBracketWithin_apply, hasMFDerivAt_chart.mfderiv]
  have hinv : ∀ x : E3, (ContinuousLinearMap.id ℂ E3).inverse x = x := fun x => by
    rw [ContinuousLinearMap.inverse_id]
    rfl
  refine Eq.trans (hinv _) ?_
  have hset : (extChartAt I3 (1 : SL2)).symm ⁻¹' Set.univ ∩ Set.range I3 = Set.univ := by simp
  rw [hset]
  have hev : ∀ u : GroupLieAlgebra I3 SL2,
      (mpullbackWithin 𝓘(ℂ, E3) I3 (extChartAt I3 (1 : SL2)).symm
        (mulInvariantVectorField u) (Set.range I3)) =ᶠ[nhds p1] fun q => Bq q u := by
    intro u
    filter_upwards [isOpen_ne0.mem_nhds p1_ne] with q hq using pull_eq u hq
  exact lie_aux _ _ v w _ ext1 (hev v) (hev w)

/-- The Lie algebra of `SL(2, ℂ)`. -/
abbrev L3 : Type := GroupLieAlgebra I3 SL2

lemma br_mem (I : LieIdeal ℂ L3) {y : L3} (hy : y ∈ I) (z : L3) : (br z y : L3) ∈ I := by
  rw [← bracket_formula]
  exact I.lie_mem hy

/-- Membership in a Lie ideal, for vectors written in `ℂ³`. -/
def InI (I : LieIdeal ℂ L3) (a : E3) : Prop := (a : L3) ∈ I

lemma InI.smul {I : LieIdeal ℂ L3} {a : E3} (h : InI I a) (c : ℂ) : InI I (c • a) :=
  I.smul_mem c h

lemma InI.add {I : LieIdeal ℂ L3} {a b : E3} (h : InI I a) (h' : InI I b) : InI I (a + b) :=
  I.add_mem h h'

lemma InI.br {I : LieIdeal ℂ L3} {a : E3} (h : InI I a) (z : E3) : InI I (br z a) :=
  br_mem I h z

lemma InI.of_eq {I : LieIdeal ℂ L3} {a b : E3} (h : InI I b) (e : a = b) : InI I a := by
  rw [e]
  exact h

lemma e_mem_of_ne_bot (I : LieIdeal ℂ L3) (hI : I ≠ ⊥) : InI I ![0, 1, 0] := by
  have hex : ∃ x : E3, InI I x ∧ x ≠ 0 := by
    by_contra hcon
    apply hI
    rw [LieSubmodule.eq_bot_iff]
    intro m hm
    by_contra hm0
    exact hcon ⟨m, hm, hm0⟩
  obtain ⟨x, hxI, hx0⟩ := hex
  have h1 : InI I ![x 2, -2 * x 0, 0] := by
    refine (hxI.br ![0, 1, 0]).of_eq ?_
    funext i
    fin_cases i <;> simp [br]
  have h2 : InI I ![0, -2 * x 2, 0] := by
    refine (h1.br ![0, 1, 0]).of_eq ?_
    funext i
    fin_cases i <;> simp [br]
  by_cases hc : x 2 = 0
  · by_cases ha : x 0 = 0
    · have hb : x 1 ≠ 0 := by
        intro hb
        apply hx0
        funext i
        fin_cases i
        · exact ha
        · exact hb
        · exact hc
      refine (hxI.smul (x 1)⁻¹).of_eq ?_
      funext i
      fin_cases i
      · simp [ha]
      · simp [hb]
      · simp [hc]
    · refine (h1.smul (-2 * x 0)⁻¹).of_eq ?_
      funext i
      fin_cases i
      · simp [hc]
      · simp
        field_simp
      · simp
  · refine (h2.smul (-2 * x 2)⁻¹).of_eq ?_
    funext i
    fin_cases i
    · simp
    · simp
      field_simp
    · simp

instance instIsSimpleL3 : LieAlgebra.IsSimple ℂ L3 where
  non_abelian := by
    intro h
    have h1 := h.trivial (![0, 1, 0] : L3) (![0, 0, 1] : L3)
    have h2 : br ![0, 1, 0] ![0, 0, 1] = (0 : E3) :=
      (bracket_formula (![0, 1, 0] : L3) (![0, 0, 1] : L3)).symm.trans h1
    have h0 := congrFun h2 0
    simp [br] at h0
  eq_bot_or_eq_top := by
    intro I
    by_cases hI : I = ⊥
    · exact Or.inl hI
    · right
      have he := e_mem_of_ne_bot I hI
      have hh : InI I ![1, 0, 0] := by
        refine ((he.br ![0, 0, 1]).smul (-1 : ℂ)).of_eq ?_
        funext i
        fin_cases i <;> simp [br]
      have hf : InI I ![0, 0, 1] := by
        refine ((hh.br ![0, 0, 1]).smul (2 : ℂ)⁻¹).of_eq ?_
        funext i
        fin_cases i <;> simp [br]
      rw [eq_top_iff]
      intro v _
      have hv : InI I v := by
        refine (((hh.smul (v 0)).add (he.smul (v 1))).add (hf.smul (v 2))).of_eq ?_
        funext i
        fin_cases i <;> simp
      exact hv

theorem semisimple_L3 : LieAlgebra.IsSemisimple ℂ (GroupLieAlgebra (complexModel 3) SL2) :=
  inferInstance

/-! Point-set topology of `SL(2, ℂ)` -/

/-- Upper elementary matrix. -/
def E12 (t : ℂ) : SL2 := ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two_of]⟩

/-- Lower elementary matrix. -/
def E21 (t : ℂ) : SL2 := ⟨!![1, 0; t, 1], by simp [Matrix.det_fin_two_of]⟩

lemma continuous_E12 : Continuous E12 := by
  refine (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2)
    (R := ℂ)).isInducing.continuous_iff.mpr ?_
  change Continuous (fun a : ℂ => (!![1, a; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ))
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

lemma continuous_E21 : Continuous E21 := by
  refine (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2)
    (R := ℂ)).isInducing.continuous_iff.mpr ?_
  change Continuous (fun a : ℂ => (!![1, 0; a, 1] : Matrix (Fin 2) (Fin 2) ℂ))
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-- A continuous surjection from `ℂ⁴`. -/
def Fmap (s : Fin 4 → ℂ) : SL2 := E21 (s 0) * E12 (s 1) * E21 (s 2) * E12 (s 3)

lemma continuous_Fmap : Continuous Fmap := by
  unfold Fmap
  exact (((continuous_E21.comp (continuous_apply 0)).mul (continuous_E12.comp (continuous_apply 1))).mul
    (continuous_E21.comp (continuous_apply 2))).mul (continuous_E12.comp (continuous_apply 3))

lemma sl2_ext' {g h : SL2} (h00 : g 0 0 = h 0 0) (h10 : g 1 0 = h 1 0) (h11 : g 1 1 = h 1 1)
    (hg : g 1 0 ≠ 0) : g = h := by
  have dg := g.2
  have dh := h.2
  rw [Matrix.det_fin_two] at dg dh
  have h01 : g 0 1 = h 0 1 := by
    have e00 : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (h : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := h00
    have e10 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = (h : Matrix (Fin 2) (Fin 2) ℂ) 1 0 := h10
    have e11 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = (h : Matrix (Fin 2) (Fin 2) ℂ) 1 1 := h11
    have hg' : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0 := hg
    have e1 : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0
        = (h : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 := by
      rw [e00, e11] at dg
      rw [← e10] at dh
      linear_combination dh - dg
    exact mul_right_cancel₀ hg' e1
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

lemma Fmap_coe (s : Fin 4 → ℂ) : ((Fmap s : SL2) : Matrix (Fin 2) (Fin 2) ℂ) =
    !![1, 0; s 0, 1] * !![1, s 1; 0, 1] * !![1, 0; s 2, 1] * !![1, s 3; 0, 1] := rfl

lemma surjective_Fmap : Function.Surjective Fmap := by
  intro g
  by_cases hc : g 1 0 = 0
  · have ha : g 0 0 ≠ 0 := by
      intro ha
      have hdet := g.2
      rw [Matrix.det_fin_two] at hdet
      have e00 : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 := ha
      have e10 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := hc
      rw [e00, e10] at hdet
      simp at hdet
    refine ⟨![-1, (g 0 0 - 1) / g 0 0, g 0 0, (g 0 1 - (g 0 0 - 1) / g 0 0) / g 0 0], ?_⟩
    have hF := Fmap_coe ![-1, (g 0 0 - 1) / g 0 0, g 0 0, (g 0 1 - (g 0 0 - 1) / g 0 0) / g 0 0]
    have e00 : (Fmap ![-1, (g 0 0 - 1) / g 0 0, g 0 0, (g 0 1 - (g 0 0 - 1) / g 0 0) / g 0 0]) 0 0
        = g 0 0 := by
      have := congrFun (congrFun hF 0) 0
      rw [this]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
      field_simp
      ring
    apply sl2_ext
    · exact e00
    · have := congrFun (congrFun hF 0) 1
      rw [this]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
      field_simp
      ring
    · have := congrFun (congrFun hF 1) 0
      rw [this]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
      field_simp
      rw [hc]
      ring
    · rw [e00]
      exact ha
  · refine ⟨![0, (g 0 0 - 1) / g 1 0, g 1 0, (g 1 1 - 1) / g 1 0], ?_⟩
    have hF := Fmap_coe ![0, (g 0 0 - 1) / g 1 0, g 1 0, (g 1 1 - 1) / g 1 0]
    have e10 : (Fmap ![0, (g 0 0 - 1) / g 1 0, g 1 0, (g 1 1 - 1) / g 1 0]) 1 0 = g 1 0 := by
      have := congrFun (congrFun hF 1) 0
      rw [this]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    apply sl2_ext'
    · have := congrFun (congrFun hF 0) 0
      rw [this]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
      field_simp
      ring
    · exact e10
    · have := congrFun (congrFun hF 1) 1
      rw [this]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
      field_simp
      ring
    · rw [e10]
      exact hc

instance : ConnectedSpace SL2 := surjective_Fmap.connectedSpace continuous_Fmap

instance : T2Space SL2 := inferInstance

instance : SecondCountableTopology SL2 := by
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  exact (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2)
    (R := ℂ)).isEmbedding.secondCountableTopology

end LieGroupSL2

section Lattice


open QuaternionAlgebra

/-- The order `ℤ[i]⟨1, I, J, IJ⟩` with `I² = 5`, `J² = 2` in the quaternion algebra `(5, 2)` over `ℚ(i)`. -/
abbrev A : Type := QuaternionAlgebra GaussianInt 5 0 2

/-- The involution of the second kind: quaternion conjugation composed with complex conjugation
of the coefficients. -/
def dag (x : A) : A := ⟨star x.re, -star x.imI, -star x.imJ, -star x.imK⟩

lemma dag_mul (x y : A) : dag (x * y) = dag y * dag x := by
  ext <;> simp [dag] <;> ring

lemma dag_dag (x : A) : dag (dag x) = x := by
  ext <;> simp [dag]

lemma dag_one : dag (1 : A) = 1 := by
  ext <;> simp [dag]

lemma dag_add (x y : A) : dag (x + y) = dag x + dag y := by
  ext <;> simp [dag] <;> ring

lemma dag_star (x : A) : dag (star x) = star (dag x) := by
  ext <;> simp [dag]

lemma dag_three_mul (y : A) : dag (3 * y) = 3 * dag y := by
  ext <;> simp [dag]

/-- Hermitian element with integer coordinates `(t, u, v, w)`: `t + i (u I + v J + w IJ)`. -/
def herm (t u v w : ℤ) : A := ⟨⟨t, 0⟩, ⟨0, u⟩, ⟨0, v⟩, ⟨0, w⟩⟩

/-- The bilinear form `Re (x * star y)`; on Hermitian elements it is
`t t' + 5 u u' + 2 v v' - 10 w w'`. -/
def BA (x y : A) : ℤ := (x * star y).re.re

lemma BA_herm (t u v w t' u' v' w' : ℤ) :
    BA (herm t u v w) (herm t' u' v' w') = t * t' + 5 * u * u' + 2 * v * v' - 10 * w * w' := by
  simp [BA, herm]
  ring

lemma herm_of_dag {v : A} (h : dag v = v) : v = herm v.re.re v.imI.im v.imJ.im v.imK.im := by
  have h' := h
  simp only [dag, QuaternionAlgebra.ext_iff, Zsqrtd.ext_iff] at h'
  simp at h'
  obtain ⟨h1, h2, h3, h4⟩ := h'
  ext <;> simp [herm] <;> omega

lemma dag_herm (t u v w : ℤ) : dag (herm t u v w) = herm t u v w := by
  ext <;> simp [dag, herm]

lemma re_comm (a b : A) : (a * b).re = (b * a).re := by
  simp
  ring

lemma BA_inv {g : A} (hg : star g * g = 1) (hg' : dag g * star (dag g) = 1) (x y : A) :
    BA (g * x * dag g) (g * y * dag g) = BA x y := by
  have h1 : g * x * dag g * star (g * y * dag g) = g * ((x * star y) * star g) := by
    simp only [star_mul, mul_assoc]
    rw [← mul_assoc (dag g) (star (dag g)), hg', one_mul]
  rw [BA, h1, re_comm, mul_assoc, mul_assoc, hg, mul_one]
  rfl

lemma three_comm (y : A) : y * 3 = 3 * y := by
  have := Nat.cast_comm (α := A) 3 y
  simpa using this.symm

/-- Norm-one elements of the order congruent to `1` modulo `3`. -/
def G3 : Set A := {g | star g * g = 1 ∧ ∃ y, g = 1 + 3 * y}

lemma G3_mul_star {g : A} (hg : g ∈ G3) : g * star g = 1 := by
  rw [← star_comm_self']
  exact hg.1

lemma G3_dag {g : A} (hg : g ∈ G3) : dag g * star (dag g) = 1 := by
  rw [← dag_star, ← dag_mul, hg.1, dag_one]

lemma G3_dag' {g : A} (hg : g ∈ G3) : dag (star g) * dag g = 1 := by
  rw [← dag_mul, G3_mul_star hg, dag_one]

lemma one_mem_G3 : (1 : A) ∈ G3 := ⟨by simp, 0, by simp⟩

lemma mul_mem_G3 {g h : A} (hg : g ∈ G3) (hh : h ∈ G3) : g * h ∈ G3 := by
  refine ⟨?_, ?_⟩
  · rw [star_mul, mul_assoc, ← mul_assoc (star g), hg.1, one_mul, hh.1]
  · obtain ⟨_, y, rfl⟩ := hg
    obtain ⟨_, z, rfl⟩ := hh
    refine ⟨y + z + 3 * (y * z), ?_⟩
    have h3 := three_comm y
    calc (1 + 3 * y) * (1 + 3 * z) = 1 + 3 * y + 3 * z + 3 * (y * 3) * z := by noncomm_ring
      _ = 1 + 3 * (y + z + 3 * (y * z)) := by rw [h3]; noncomm_ring

lemma star_mem_G3 {g : A} (hg : g ∈ G3) : star g ∈ G3 := by
  refine ⟨by rw [star_star]; exact G3_mul_star hg, ?_⟩
  obtain ⟨_, y, rfl⟩ := hg
  refine ⟨star y, ?_⟩
  rw [star_add, star_one, star_mul, star_ofNat, three_comm]

/-- The walls: Hermitian elements of norm `1` congruent to `1` modulo `3`. -/
def Vset : Set A := {v | dag v = v ∧ v * star v = 1 ∧ ∃ y, v = 1 + 3 * y}

lemma conj_mem_Vset {g v : A} (hg : g ∈ G3) (hv : v ∈ Vset) : g * v * dag g ∈ Vset := by
  obtain ⟨hv1, hv2, z, hz⟩ := hv
  refine ⟨?_, ?_, ?_⟩
  · rw [dag_mul, dag_mul, dag_dag, hv1, mul_assoc]
  · have h1 : g * v * dag g * star (g * v * dag g) =
        g * (v * (dag g * star (dag g)) * star v) * star g := by
      simp only [star_mul, mul_assoc]
    rw [h1, G3_dag hg, mul_one, hv2, mul_one, G3_mul_star hg]
  · have hg3 := mul_mem_G3 hg one_mem_G3
    obtain ⟨_, y, hy⟩ := hg
    have hd : dag g = 1 + 3 * dag y := by rw [hy, dag_add, dag_one, dag_three_mul]
    have e1 : g * v = 1 + 3 * (y + z + 3 * (y * z)) := by
      rw [hy, hz]
      have h3 := three_comm y
      calc (1 + 3 * y) * (1 + 3 * z) = 1 + 3 * y + 3 * z + 3 * (y * 3) * z := by noncomm_ring
        _ = 1 + 3 * (y + z + 3 * (y * z)) := by rw [h3]; noncomm_ring
    set a := y + z + 3 * (y * z) with ha
    refine ⟨a + dag y + 3 * (a * dag y), ?_⟩
    rw [e1, hd]
    have h3 := three_comm a
    calc (1 + 3 * a) * (1 + 3 * dag y) = 1 + 3 * a + 3 * dag y + 3 * (a * 3) * dag y := by
          noncomm_ring
      _ = 1 + 3 * (a + dag y + 3 * (a * dag y)) := by rw [h3]; noncomm_ring

/-- The base point: the timelike vector `i IJ`. -/
def x0 : A := herm 0 0 0 1

lemma pt_w (g : A) : (g * x0 * dag g).imK.im =
    g.re.re ^ 2 + g.re.im ^ 2 + 5 * (g.imI.re ^ 2 + g.imI.im ^ 2) +
      2 * (g.imJ.re ^ 2 + g.imJ.im ^ 2) + 10 * (g.imK.re ^ 2 + g.imK.im ^ 2) := by
  simp [x0, herm, dag]
  ring

lemma pt_dag (g : A) : dag (g * x0 * dag g) = g * x0 * dag g := by
  rw [dag_mul, dag_mul, dag_dag, x0, dag_herm, mul_assoc]

lemma cs_ineq (a b c t u v : ℤ) :
    (a * t + 5 * b * u + 2 * c * v) ^ 2 ≤ (a ^ 2 + 5 * b ^ 2 + 2 * c ^ 2) * (t ^ 2 + 5 * u ^ 2 + 2 * v ^ 2) := by
  nlinarith [sq_nonneg (a * u - b * t), sq_nonneg (a * v - c * t), sq_nonneg (b * v - c * u)]

open Classical in
/-- Indicator of a proposition. -/
noncomputable def ind (p : Prop) : ℤ := if p then 1 else 0

/-- The wall-crossing term of the wall `v` between the base point and its image under `g`. -/
noncomputable def F (g v : A) : ℤ := ind (0 < BA (g * x0 * dag g) v) - ind (0 < BA x0 v)

/-- The wall-crossing count. -/
noncomputable def c (g : A) : ℤ := ∑ᶠ v ∈ Vset, F g v

lemma F_support_finite {g : A} (hg : g ∈ G3) : (Vset ∩ Function.support (F g)).Finite := by
  obtain ⟨yt, yu, yv, yw, hyc⟩ : ∃ t u v w, g * x0 * dag g = herm t u v w :=
    ⟨_, _, _, _, herm_of_dag (pt_dag g)⟩
  have hq : yt * yt + 5 * yu * yu + 2 * yv * yv - 10 * yw * yw = -10 := by
    have h := BA_inv hg.1 (G3_dag hg) x0 x0
    rw [hyc, BA_herm, x0, BA_herm] at h
    linarith
  have hyw0 : 0 ≤ yw := by
    have h := pt_w g
    rw [hyc] at h
    simp only [herm] at h
    rw [h]
    positivity
  apply Set.Finite.subset
    (((Set.finite_Icc (-yw) yw).prod ((Set.finite_Icc (-yw) yw).prod
      ((Set.finite_Icc (-yw) yw).prod (Set.finite_Icc (-yw) yw)))).image
      (fun p : ℤ × ℤ × ℤ × ℤ => herm p.1 p.2.1 p.2.2.1 p.2.2.2))
  rintro v ⟨⟨hv1, hv2, _⟩, hF⟩
  obtain ⟨t, u, v', w, rfl⟩ : ∃ t u v' w, v = herm t u v' w := ⟨_, _, _, _, herm_of_dag hv1⟩
  have hqv : t * t + 5 * u * u + 2 * v' * v' - 10 * w * w = 1 := by
    have h : BA (herm t u v' w) (herm t u v' w) = 1 := by simp [BA, hv2]
    rw [BA_herm] at h
    exact h
  have hbound : 10 * w ^ 2 + 1 ≤ yw ^ 2 := by
    have hcs := cs_ineq yt yu yv t u v'
    have hS1 : yt ^ 2 + 5 * yu ^ 2 + 2 * yv ^ 2 = 10 * yw ^ 2 - 10 := by linarith
    have hS2 : t ^ 2 + 5 * u ^ 2 + 2 * v' ^ 2 = 1 + 10 * w ^ 2 := by linarith
    rw [hS1, hS2] at hcs
    have hsq : (10 * yw * w) ^ 2 ≤ (yt * t + 5 * yu * u + 2 * yv * v') ^ 2 := by
      rw [Function.mem_support, F, hyc, x0, BA_herm, BA_herm] at hF
      unfold ind at hF
      split_ifs at hF with h1 h2 h2
      · simp at hF
      · have hw : 0 ≤ w := by linarith
        have hP : 10 * yw * w ≤ yt * t + 5 * yu * u + 2 * yv * v' := by linarith
        have h0 : 0 ≤ 10 * yw * w := by positivity
        exact pow_le_pow_left₀ h0 hP 2
      · have hw : w < 0 := by linarith
        have hP : yt * t + 5 * yu * u + 2 * yv * v' ≤ 10 * yw * w := by linarith
        have h0 : 10 * yw * w ≤ 0 := by nlinarith
        nlinarith
      · simp at hF
    nlinarith
  refine ⟨(t, u, v', w), ?_, rfl⟩
  have hw := abs_le_of_sq_le_sq' (a := w) (b := yw) (by nlinarith) hyw0
  have ht := abs_le_of_sq_le_sq' (a := t) (b := yw) (by nlinarith [sq_nonneg u, sq_nonneg v']) hyw0
  have hu := abs_le_of_sq_le_sq' (a := u) (b := yw) (by nlinarith [sq_nonneg t, sq_nonneg v']) hyw0
  have hv := abs_le_of_sq_le_sq' (a := v') (b := yw) (by nlinarith [sq_nonneg t, sq_nonneg u]) hyw0
  simp only [Set.mem_prod, Set.mem_Icc]
  exact ⟨⟨ht.1, ht.2⟩, ⟨hu.1, hu.2⟩, ⟨hv.1, hv.2⟩, ⟨hw.1, hw.2⟩⟩

/-- The intermediate term used to split the count for a product. -/
noncomputable def F1 (g h v : A) : ℤ :=
  ind (0 < BA (g * (h * x0 * dag h) * dag g) v) - ind (0 < BA (g * x0 * dag g) v)

lemma F1_conj {g : A} (hg : g ∈ G3) (h v : A) : F1 g h (g * v * dag g) = F h v := by
  unfold F1 F
  rw [BA_inv hg.1 (G3_dag hg), BA_inv hg.1 (G3_dag hg)]

lemma conj_bijOn {g : A} (hg : g ∈ G3) : Set.BijOn (fun v => g * v * dag g) Vset Vset := by
  refine ⟨fun v hv => conj_mem_Vset hg hv, ?_, ?_⟩
  · intro v _ v' _ hvv
    have h1 : star g * (g * v * dag g) * dag (star g) = v := by
      have : star g * (g * v * dag g) * dag (star g) =
          (star g * g) * v * (dag g * dag (star g)) := by simp only [mul_assoc]
      rw [this, hg.1, ← dag_mul, hg.1, dag_one, one_mul, mul_one]
    have h2 : star g * (g * v' * dag g) * dag (star g) = v' := by
      have : star g * (g * v' * dag g) * dag (star g) =
          (star g * g) * v' * (dag g * dag (star g)) := by simp only [mul_assoc]
      rw [this, hg.1, ← dag_mul, hg.1, dag_one, one_mul, mul_one]
    have hvv' : g * v * dag g = g * v' * dag g := hvv
    rw [← h1, ← h2, hvv']
  · intro v hv
    refine ⟨star g * v * dag (star g), conj_mem_Vset (star_mem_G3 hg) hv, ?_⟩
    have : g * (star g * v * dag (star g)) * dag g =
        (g * star g) * v * (dag (star g) * dag g) := by simp only [mul_assoc]
    change g * (star g * v * dag (star g)) * dag g = v
    rw [this, G3_mul_star hg, G3_dag' hg, one_mul, mul_one]

lemma F_mul {g h : A} (v : A) : F (g * h) v = F1 g h v + F g v := by
  unfold F F1
  have : g * h * x0 * dag (g * h) = g * (h * x0 * dag h) * dag g := by
    rw [dag_mul]
    simp only [mul_assoc]
  rw [this]
  ring

/-- The wall-crossing count is additive on the congruence subgroup. -/
theorem c_mul {g h : A} (hg : g ∈ G3) (hh : h ∈ G3) : c (g * h) = c g + c h := by
  have hb := conj_bijOn hg
  have hfin1 : (Vset ∩ Function.support (F1 g h)).Finite := by
    apply ((F_support_finite hh).image (fun v => g * v * dag g)).subset
    rintro v ⟨hv, hF⟩
    obtain ⟨v', hv', rfl⟩ := hb.surjOn hv
    refine ⟨v', ⟨hv', ?_⟩, rfl⟩
    rw [Function.mem_support] at hF ⊢
    change F1 g h (g * v' * dag g) ≠ 0 at hF
    rwa [F1_conj hg] at hF
  have hsum1 : ∑ᶠ v ∈ Vset, F1 g h v = c h := by
    unfold c
    exact (finsum_mem_eq_of_bijOn (fun v => g * v * dag g) hb
      (fun v _ => (F1_conj hg h v).symm)).symm
  unfold c
  rw [finsum_mem_congr rfl (fun v _ => F_mul (g := g) (h := h) v),
    finsum_mem_add_distrib' hfin1 (F_support_finite hg), hsum1]
  unfold c
  ring

/-- Solutions of the Pell equation `T² - 10 W² = 1` with `0 ≤ W ≤ 228`. -/
lemma pell_small (T W : ℤ) (hT : 0 < T) (hW0 : 0 ≤ W) (hW : W ≤ 228) (h : T ^ 2 - 10 * W ^ 2 = 1) :
    (T = 1 ∧ W = 0) ∨ (T = 19 ∧ W = 6) ∨ (T = 721 ∧ W = 228) := by
  have small : ∀ T' W' : ℤ, 0 < T' → 0 ≤ W' → W' ≤ 6 → T' ^ 2 - 10 * W' ^ 2 = 1 →
      (T' = 1 ∧ W' = 0) ∨ (T' = 19 ∧ W' = 6) := by
    intro T' W' hT' hW0' hW6 h'
    have hTb : T' ≤ 19 := by nlinarith
    interval_cases W' <;> interval_cases T' <;> simp_all
  by_cases h6 : W < 6
  · rcases small T W hT hW0 (by omega) h with h1 | h1
    · exact Or.inl h1
    · omega
  · have hW6 : 6 ≤ W := by omega
    have hd : (19 * T - 60 * W) ^ 2 - 10 * (19 * W - 6 * T) ^ 2 = 1 := by nlinarith
    have hW'0 : 0 ≤ 19 * W - 6 * T := by nlinarith
    have hW'6 : 19 * W - 6 * T ≤ 6 := by nlinarith
    have hT'0 : 0 < 19 * T - 60 * W := by nlinarith
    rcases small _ _ hT'0 hW'0 hW'6 hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right; left; constructor <;> omega
    · right; right; constructor <;> omega

/-- The element `19 + 6 i IJ`, a transvection along the axis through the base point. -/
def u10 : A := ⟨19, 0, 0, ⟨0, 6⟩⟩

lemma u10_mem : u10 ∈ G3 := by
  refine ⟨?_, ⟨6, 0, 0, ⟨0, 2⟩⟩, ?_⟩
  · ext <;> simp [u10]
  · ext <;> simp [u10]

lemma pt_u10 : u10 * x0 * dag u10 = herm 2280 0 0 721 := by
  ext <;> simp [u10, x0, herm, dag]

lemma F_u10_herm (t u v w : ℤ) :
    F u10 (herm t u v w) = ind (0 < 2280 * t - 7210 * w) - ind (0 < -(10 * w)) := by
  unfold F
  rw [pt_u10, x0, BA_herm, BA_herm]
  congr 2 <;> ring_nf

lemma classify (t u v w : ℤ) (hq : t * t + 5 * u * u + 2 * v * v - 10 * w * w = 1)
    (ht3 : (3 : ℤ) ∣ t - 1)
    (hne : ind (0 < 2280 * t - 7210 * w) - ind (0 < -(10 * w)) ≠ 0) :
    (t = 1 ∧ u = 0 ∧ v = 0 ∧ w = 0) ∨ (t = 19 ∧ u = 0 ∧ v = 0 ∧ w = 6) := by
  unfold ind at hne
  split_ifs at hne with h1 h2 h2
  · simp at hne
  · have hw : 0 ≤ w := by linarith
    have ht : 0 < t := by nlinarith
    have hP : 721 * w + 1 ≤ 228 * t := by linarith
    have hsq : (721 * w + 1) ^ 2 ≤ (228 * t) ^ 2 := pow_le_pow_left₀ (by positivity) hP 2
    have hpell : 1 ≤ t ^ 2 - 10 * w ^ 2 := by nlinarith
    have huv : 5 * u ^ 2 + 2 * v ^ 2 ≤ 0 := by nlinarith
    have hu : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    have hv : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    subst hu hv
    have hp : t ^ 2 - 10 * w ^ 2 = 1 := by nlinarith
    have hwb : w ≤ 227 := by nlinarith
    rcases pell_small t w ht hw (by omega) hp with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨a, rfl, rfl, b⟩
    · exact Or.inr ⟨a, rfl, rfl, b⟩
    · omega
  · exfalso
    have hw : w < 0 := by linarith
    have hP : 228 * t ≤ 721 * w := by linarith
    have ht : t < 0 := by nlinarith
    have hsq : (721 * (-w)) ^ 2 ≤ (228 * (-t)) ^ 2 :=
      pow_le_pow_left₀ (by nlinarith) (by linarith) 2
    have hpell : 1 ≤ t ^ 2 - 10 * w ^ 2 := by nlinarith
    have huv : 5 * u ^ 2 + 2 * v ^ 2 ≤ 0 := by nlinarith
    have hu : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    have hv : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    subst hu hv
    have hp : (-t) ^ 2 - 10 * (-w) ^ 2 = 1 := by nlinarith
    have hwb : -w ≤ 228 := by nlinarith
    rcases pell_small (-t) (-w) (by linarith) (by linarith) hwb hp with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · omega
    · omega
    · omega
  · simp at hne

lemma one_eq_herm : (1 : A) = herm 1 0 0 0 := by
  ext <;> simp [herm]

lemma one_mem_Vset : (1 : A) ∈ Vset := ⟨dag_one, by simp, 0, by simp⟩

lemma e_mem_Vset : herm 19 0 0 6 ∈ Vset := by
  refine ⟨dag_herm _ _ _ _, ?_, herm 6 0 0 2, ?_⟩
  · ext <;> simp [herm]
  · ext <;> simp [herm]

/-- The wall-crossing count of `19 + 6 i IJ` is `2`. -/
theorem c_u10 : c u10 = 2 := by
  have hsupp : Vset ∩ Function.support (F u10) = {1, herm 19 0 0 6} := by
    ext v
    constructor
    · rintro ⟨⟨hv1, hv2, y, hy⟩, hF⟩
      have ht3 : (3 : ℤ) ∣ v.re.re - 1 := ⟨y.re.re, by rw [hy]; simp⟩
      obtain ⟨t, u, v', w, rfl⟩ : ∃ t u v' w, v = herm t u v' w := ⟨_, _, _, _, herm_of_dag hv1⟩
      have hqv : t * t + 5 * u * u + 2 * v' * v' - 10 * w * w = 1 := by
        have h : BA (herm t u v' w) (herm t u v' w) = 1 := by simp [BA, hv2]
        rw [BA_herm] at h
        exact h
      rw [Function.mem_support, F_u10_herm] at hF
      have ht3' : (3 : ℤ) ∣ t - 1 := by simpa [herm] using ht3
      rcases classify t u v' w hqv ht3' hF with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · left; exact one_eq_herm.symm
      · right; rfl
    · rintro (rfl | rfl)
      · refine ⟨one_mem_Vset, ?_⟩
        rw [Function.mem_support, one_eq_herm, F_u10_herm]
        simp [ind]
      · refine ⟨e_mem_Vset, ?_⟩
        rw [Function.mem_support, F_u10_herm]
        simp [ind]
  have hne : (1 : A) ≠ herm 19 0 0 6 := by
    intro h
    have := congrArg (fun z : A => z.re.re) h
    simp [herm] at this
  unfold c
  rw [← finsum_mem_inter_support, hsupp, finsum_mem_pair hne, one_eq_herm, F_u10_herm, F_u10_herm]
  simp [ind]

/-! The embedding into `SL(2, ℂ)` and the lattice -/


/-- A square root of `5`. -/
noncomputable def s5 : ℂ := ((Real.sqrt 5 : ℝ) : ℂ)

lemma s5_sq : s5 ^ 2 = 5 := by
  unfold s5
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  simp

lemma s5_ne : s5 ≠ 0 := by
  intro h
  have := s5_sq
  rw [h] at this
  norm_num at this

/-- Complex coordinates of an element of the order. -/
noncomputable def toC (x : A) : Fin 4 → ℂ :=
  ![GaussianInt.toComplex x.re, GaussianInt.toComplex x.imI, GaussianInt.toComplex x.imJ,
    GaussianInt.toComplex x.imK]

/-- The splitting `ℂ⁴ → M₂(ℂ)` of the quaternion algebra. -/
noncomputable def PhiC (z : Fin 4 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![z 0 + z 1 * s5, 2 * (z 2 + z 3 * s5); z 2 - z 3 * s5, z 0 - z 1 * s5]

/-- The embedding of the order into `M₂(ℂ)`. -/
noncomputable def Phi (x : A) : Matrix (Fin 2) (Fin 2) ℂ := PhiC (toC x)

lemma toComplex_five : GaussianInt.toComplex 5 = 5 := map_ofNat _ 5

lemma toComplex_two : GaussianInt.toComplex 2 = 2 := map_ofNat _ 2

lemma Phi_mul (x y : A) : Phi (x * y) = Phi x * Phi y := by
  have hs := s5_sq
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Phi, PhiC, toC, Matrix.mul_apply, Fin.sum_univ_two, toComplex_five, toComplex_two]
    linear_combination (-(GaussianInt.toComplex x.imI * GaussianInt.toComplex y.imI
      - 2 * GaussianInt.toComplex x.imK * GaussianInt.toComplex y.imK)) * hs
  · simp [Phi, PhiC, toC, Matrix.mul_apply, Fin.sum_univ_two, toComplex_five, toComplex_two]
    linear_combination (-(2 * (GaussianInt.toComplex x.imI * GaussianInt.toComplex y.imK
      - GaussianInt.toComplex x.imK * GaussianInt.toComplex y.imI))) * hs
  · simp [Phi, PhiC, toC, Matrix.mul_apply, Fin.sum_univ_two, toComplex_five, toComplex_two]
    linear_combination (-(GaussianInt.toComplex x.imI * GaussianInt.toComplex y.imK
      - GaussianInt.toComplex x.imK * GaussianInt.toComplex y.imI)) * hs
  · simp [Phi, PhiC, toC, Matrix.mul_apply, Fin.sum_univ_two, toComplex_five, toComplex_two]
    linear_combination (-(GaussianInt.toComplex x.imI * GaussianInt.toComplex y.imI
      - 2 * GaussianInt.toComplex x.imK * GaussianInt.toComplex y.imK)) * hs

lemma Phi_one : Phi (1 : A) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Phi, PhiC, toC]

lemma det_PhiC (z : Fin 4 → ℂ) :
    (PhiC z).det = z 0 ^ 2 - 5 * z 1 ^ 2 - 2 * z 2 ^ 2 + 10 * z 3 ^ 2 := by
  have hs := s5_sq
  rw [PhiC, Matrix.det_fin_two_of]
  linear_combination (-(z 1 ^ 2) + 2 * z 3 ^ 2) * hs

lemma PhiC_injective : Function.Injective PhiC := by
  intro z w h
  have hs := s5_ne
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  simp [PhiC] at h00 h01 h10 h11
  have e0 : z 0 = w 0 := by linear_combination (1 / 2 : ℂ) * h00 + (1 / 2 : ℂ) * h11
  have e1 : z 1 = w 1 := by
    have : z 1 * s5 = w 1 * s5 := by linear_combination (1 / 2 : ℂ) * h00 - (1 / 2 : ℂ) * h11
    exact mul_right_cancel₀ hs this
  have e2 : z 2 = w 2 := by linear_combination (1 / 2 : ℂ) * h01 + (1 / 2 : ℂ) * h10
  have e3 : z 3 = w 3 := by
    have : z 3 * s5 = w 3 * s5 := by linear_combination (1 / 2 : ℂ) * h01 - (1 / 2 : ℂ) * h10
    exact mul_right_cancel₀ hs this
  funext i
  fin_cases i <;> assumption

lemma toC_injective : Function.Injective toC := by
  intro x y h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp [toC] at h0 h1 h2 h3
  ext <;> simp [h0, h1, h2, h3]

lemma Phi_injective : Function.Injective Phi := fun _ _ h => toC_injective (PhiC_injective h)

lemma det_Phi (x : A) : (Phi x).det = GaussianInt.toComplex (x * star x).re := by
  rw [Phi, det_PhiC]
  simp [toC, toComplex_five, toComplex_two]
  ring

/-- The lattice: the image of the congruence subgroup `G3` in `SL(2, ℂ)`. -/
noncomputable def Gam : Subgroup SL2 where
  carrier := {g | ∃ x ∈ G3, Phi x = (g : Matrix (Fin 2) (Fin 2) ℂ)}
  mul_mem' := by
    rintro g h ⟨x, hx, hxg⟩ ⟨y, hy, hyh⟩
    exact ⟨x * y, mul_mem_G3 hx hy, by rw [Phi_mul, hxg, hyh]; rfl⟩
  one_mem' := ⟨1, one_mem_G3, by rw [Phi_one]; rfl⟩
  inv_mem' := by
    rintro g ⟨x, hx, hxg⟩
    refine ⟨star x, star_mem_G3 hx, ?_⟩
    have h1 : Phi (star x) * (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      rw [← hxg, ← Phi_mul, hx.1, Phi_one]
    have h2 : (g : Matrix (Fin 2) (Fin 2) ℂ) * ((g⁻¹ : SL2) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]
      rfl
    calc Phi (star x) = Phi (star x) * ((g : Matrix (Fin 2) (Fin 2) ℂ) *
          ((g⁻¹ : SL2) : Matrix (Fin 2) (Fin 2) ℂ)) := by rw [h2, mul_one]
      _ = (Phi (star x) * (g : Matrix (Fin 2) (Fin 2) ℂ)) *
          ((g⁻¹ : SL2) : Matrix (Fin 2) (Fin 2) ℂ) := (mul_assoc _ _ _).symm
      _ = ((g⁻¹ : SL2) : Matrix (Fin 2) (Fin 2) ℂ) := by rw [h1, one_mul]

/-- The element of the order behind an element of the lattice. -/
noncomputable def pre (γ : Gam) : A := Classical.choose γ.2

lemma pre_mem (γ : Gam) : pre γ ∈ G3 := (Classical.choose_spec γ.2).1

lemma Phi_pre (γ : Gam) : Phi (pre γ) = ((γ : SL2) : Matrix (Fin 2) (Fin 2) ℂ) :=
  (Classical.choose_spec γ.2).2

lemma pre_mul (γ δ : Gam) : pre (γ * δ) = pre γ * pre δ := by
  apply Phi_injective
  rw [Phi_pre, Phi_mul, Phi_pre, Phi_pre]
  rfl

/-- The wall-crossing homomorphism on the lattice. -/
noncomputable def fGam : Additive Gam →+ ℤ :=
  AddMonoidHom.mk' (fun γ => c (pre (Additive.toMul γ))) (by
    intro a b
    change c (pre (Additive.toMul a * Additive.toMul b)) = _
    rw [pre_mul, c_mul (pre_mem _) (pre_mem _)])

lemma fGam_ne : fGam ≠ 0 := by
  intro h
  have hdet : (Phi u10).det = 1 := by
    rw [det_Phi, G3_mul_star u10_mem]
    simp
  have hg0 : (⟨Phi u10, hdet⟩ : SL2) ∈ Gam := ⟨u10, u10_mem, rfl⟩
  have h1 := DFunLike.congr_fun h (Additive.ofMul (⟨⟨Phi u10, hdet⟩, hg0⟩ : Gam))
  have hpre : pre ⟨⟨Phi u10, hdet⟩, hg0⟩ = u10 := Phi_injective (by rw [Phi_pre])
  change c (pre ⟨⟨Phi u10, hdet⟩, hg0⟩) = 0 at h1
  rw [hpre, c_u10] at h1
  norm_num at h1

lemma gauss_small {z : GaussianInt} (h : ‖GaussianInt.toComplex z‖ < 1) : z = 0 := by
  have h1 : Complex.normSq (GaussianInt.toComplex z) < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (GaussianInt.toComplex z)]
  rw [← GaussianInt.intCast_real_norm] at h1
  have h2 : z.norm < 1 := by exact_mod_cast h1
  have h3 := GaussianInt.norm_nonneg z
  have h4 : z.norm = 0 := by omega
  exact GaussianInt.norm_eq_zero.mp h4

lemma one_le_norm_s5 : 1 ≤ ‖s5‖ := by
  unfold s5
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 5)]
  exact Real.one_le_sqrt.mpr (by norm_num)

lemma small_comb (u v a b : ℂ) (hu : ‖u‖ < 1 / 2) (hv : ‖v‖ < 1 / 2) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖a * u + b * v‖ < 1 := by
  calc ‖a * u + b * v‖ ≤ ‖a * u‖ + ‖b * v‖ := norm_add_le _ _
    _ = ‖a‖ * ‖u‖ + ‖b‖ * ‖v‖ := by rw [norm_mul, norm_mul]
    _ < 1 := by nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg u, norm_nonneg v]

lemma small_of_mul_s5 {w : ℂ} (h : ‖w * s5‖ < 1) : ‖w‖ < 1 := by
  rw [norm_mul] at h
  nlinarith [norm_nonneg w, one_le_norm_s5]

lemma Phi_entries (x : A) :
    Phi x 0 0 = GaussianInt.toComplex x.re + GaussianInt.toComplex x.imI * s5 ∧
    Phi x 0 1 = 2 * (GaussianInt.toComplex x.imJ + GaussianInt.toComplex x.imK * s5) ∧
    Phi x 1 0 = GaussianInt.toComplex x.imJ - GaussianInt.toComplex x.imK * s5 ∧
    Phi x 1 1 = GaussianInt.toComplex x.re - GaussianInt.toComplex x.imI * s5 := by
  simp [Phi, PhiC, toC]

instance discrete_Gam : DiscreteTopology Gam := by
  apply discreteTopology_of_isOpen_singleton_one
  have c00 : Continuous fun g : SL2 => ‖g 0 0 - 1‖ := by fun_prop
  have c11 : Continuous fun g : SL2 => ‖g 1 1 - 1‖ := by fun_prop
  have c01 : Continuous fun g : SL2 => ‖g 0 1‖ := by fun_prop
  have c10 : Continuous fun g : SL2 => ‖g 1 0‖ := by fun_prop
  have hU : IsOpen {g : SL2 | ‖g 0 0 - 1‖ < 1 / 2 ∧ ‖g 1 1 - 1‖ < 1 / 2 ∧ ‖g 0 1‖ < 1 / 2 ∧
      ‖g 1 0‖ < 1 / 2} :=
    (isOpen_lt c00 continuous_const).inter ((isOpen_lt c11 continuous_const).inter
      ((isOpen_lt c01 continuous_const).inter (isOpen_lt c10 continuous_const)))
  have hpre : ({1} : Set Gam) = Subtype.val ⁻¹' {g : SL2 | ‖g 0 0 - 1‖ < 1 / 2 ∧
      ‖g 1 1 - 1‖ < 1 / 2 ∧ ‖g 0 1‖ < 1 / 2 ∧ ‖g 1 0‖ < 1 / 2} := by
    ext γ
    constructor
    · intro h
      have h1 : γ = 1 := h
      subst h1
      simp
    · rintro ⟨h00, h11, h01, h10⟩
      have hx := Phi_pre γ
      obtain ⟨e00, e01, e10, e11⟩ := Phi_entries (pre γ)
      rw [hx] at e00 e01 e10 e11
      have hh : ‖(1 / 2 : ℂ)‖ ≤ 1 := by simp; norm_num
      have hq : ‖(1 / 4 : ℂ)‖ ≤ 1 := by simp; norm_num
      have hn : ‖(-(1 / 2) : ℂ)‖ ≤ 1 := by simp; norm_num
      have hx0 : (pre γ).re = 1 := by
        have h := small_comb _ _ (1 / 2) (1 / 2) h00 h11 hh hh
        have e : GaussianInt.toComplex ((pre γ).re - 1) =
            1 / 2 * ((γ : SL2) 0 0 - 1) + 1 / 2 * ((γ : SL2) 1 1 - 1) := by
          rw [e00, e11]
          simp
          ring
        rw [← e] at h
        exact sub_eq_zero.mp (gauss_small h)
      have hx1 : (pre γ).imI = 0 := by
        have h := small_comb _ _ (1 / 2) (-(1 / 2)) h00 h11 hh hn
        have e : GaussianInt.toComplex (pre γ).imI * s5 =
            1 / 2 * ((γ : SL2) 0 0 - 1) + -(1 / 2) * ((γ : SL2) 1 1 - 1) := by
          rw [e00, e11]
          ring
        rw [← e] at h
        exact gauss_small (small_of_mul_s5 h)
      have hx2 : (pre γ).imJ = 0 := by
        have h := small_comb _ _ (1 / 4) (1 / 2) h01 h10 hq hh
        have e : GaussianInt.toComplex (pre γ).imJ =
            1 / 4 * ((γ : SL2) 0 1) + 1 / 2 * ((γ : SL2) 1 0) := by
          rw [e01, e10]
          ring
        rw [← e] at h
        exact gauss_small h
      have hx3 : (pre γ).imK = 0 := by
        have h := small_comb _ _ (1 / 4) (-(1 / 2)) h01 h10 hq hn
        have e : GaussianInt.toComplex (pre γ).imK * s5 =
            1 / 4 * ((γ : SL2) 0 1) + -(1 / 2) * ((γ : SL2) 1 0) := by
          rw [e01, e10]
          ring
        rw [← e] at h
        exact gauss_small (small_of_mul_s5 h)
      have hone : pre γ = 1 := by
        ext <;> simp [hx0, hx1, hx2, hx3]
      have : γ = 1 := by
        apply Subtype.ext
        apply Subtype.ext
        rw [← hx, hone, Phi_one]
        rfl
      exact this
  rw [hpre]
  exact hU.preimage continuous_subtype_val

/-! Minkowski's theorem and cocompactness -/

/-- The rows of `PhiC` as linear maps. -/
noncomputable def rowL (i : Fin 2) : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun z := PhiC z i
  map_add' z w := by
    funext j
    fin_cases i <;> fin_cases j <;> simp [PhiC] <;> ring
  map_smul' a z := by
    funext j
    fin_cases i <;> fin_cases j <;> simp [PhiC] <;> ring

/-- `PhiC` as a linear map to pairs of rows. -/
noncomputable def eL : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) × (Fin 2 → ℂ) := (rowL 0).prod (rowL 1)

lemma eL_apply (z : Fin 4 → ℂ) : eL z = (PhiC z 0, PhiC z 1) := rfl

lemma eL_injective : Function.Injective eL := by
  intro z w h
  apply PhiC_injective
  rw [eL_apply, eL_apply] at h
  have h0 := congrArg Prod.fst h
  have h1 := congrArg Prod.snd h
  ext i j
  fin_cases i
  · exact congrFun h0 j
  · exact congrFun h1 j

/-- `PhiC` as a linear equivalence. -/
noncomputable def eE : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) × (Fin 2 → ℂ) :=
  eL.linearEquivOfInjective eL_injective (by simp)

lemma eE_apply (z : Fin 4 → ℂ) : eE z = (PhiC z 0, PhiC z 1) := rfl

/-- Right multiplication by `g` in the coordinates `ℂ⁴`. -/
noncomputable def Tg (g : SL2) : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
  (eE.symm : (Fin 2 → ℂ) × (Fin 2 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)) ∘ₗ
    ((Matrix.toLin' (g : Matrix (Fin 2) (Fin 2) ℂ).transpose).prodMap
      (Matrix.toLin' (g : Matrix (Fin 2) (Fin 2) ℂ).transpose)) ∘ₗ
    (eE : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) × (Fin 2 → ℂ))

lemma PhiC_Tg (g : SL2) (z : Fin 4 → ℂ) :
    PhiC (Tg g z) = PhiC z * (g : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h : eE (Tg g z) = ((Matrix.toLin' (g : Matrix (Fin 2) (Fin 2) ℂ).transpose) (PhiC z 0),
      (Matrix.toLin' (g : Matrix (Fin 2) (Fin 2) ℂ).transpose) (PhiC z 1)) := by
    simp [Tg, eE_apply]
  rw [eE_apply] at h
  have h0 := congrArg Prod.fst h
  have h1 := congrArg Prod.snd h
  ext i j
  fin_cases i
  · have := congrFun h0 j
    simp only [Matrix.toLin'_apply, Matrix.mulVec_transpose] at this
    exact this
  · have := congrFun h1 j
    simp only [Matrix.toLin'_apply, Matrix.mulVec_transpose] at this
    exact this

lemma det_Tg (g : SL2) : LinearMap.det (Tg g) = 1 := by
  have h := LinearMap.det_conj ((Matrix.toLin' (g : Matrix (Fin 2) (Fin 2) ℂ).transpose).prodMap
      (Matrix.toLin' (g : Matrix (Fin 2) (Fin 2) ℂ).transpose)) eE.symm
  rw [LinearEquiv.symm_symm] at h
  unfold Tg
  rw [h, LinearMap.det_prodMap, LinearMap.det_toLin', Matrix.det_transpose, g.2]
  simp

lemma det_Tg_real (g : SL2) : LinearMap.det ((Tg g).restrictScalars ℝ) = 1 := by
  rw [LinearMap.det_restrictScalars, det_Tg]
  simp

/-- The real basis `(1, i) ⊗ (e₀, …, e₃)` of `ℂ⁴`. -/
noncomputable def bb : Module.Basis (Fin 2 × Fin 4) ℝ (Fin 4 → ℂ) :=
  Complex.basisOneI.smulTower (Pi.basisFun ℂ (Fin 4))

lemma mem_span_bb {z : Fin 4 → ℂ} (hz : z ∈ Submodule.span ℤ (Set.range bb)) :
    ∃ x : A, toC x = z := by
  rw [Module.Basis.mem_span_iff_repr_mem] at hz
  have key : ∀ j : Fin 4, ∃ w : GaussianInt, GaussianInt.toComplex w = z j := by
    intro j
    obtain ⟨a, ha⟩ := hz (0, j)
    obtain ⟨b, hb⟩ := hz (1, j)
    refine ⟨⟨a, b⟩, ?_⟩
    simp only [bb, Module.Basis.smulTower_repr_mk, Pi.basisFun_repr, Complex.coe_basisOneI_repr]
      at ha hb
    apply Complex.ext
    · rw [GaussianInt.re_toComplex]
      simpa using ha
    · rw [GaussianInt.im_toComplex]
      simpa using hb
  obtain ⟨w0, h0⟩ := key 0
  obtain ⟨w1, h1⟩ := key 1
  obtain ⟨w2, h2⟩ := key 2
  obtain ⟨w3, h3⟩ := key 3
  refine ⟨⟨w0, w1, w2, w3⟩, ?_⟩
  funext j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3

lemma toC_zero : toC (0 : A) = 0 := by
  funext j
  fin_cases j <;> simp [toC]

open MeasureTheory in
/-- Minkowski step: for every `g`, a nonzero element of the order whose matrix is `M * g` with
`M` in a fixed bounded set. -/
theorem exists_lattice_point :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ g : SL2, ∃ x : A, x ≠ 0 ∧ ∃ cz : Fin 4 → ℂ, ‖cz‖ ≤ r ∧
      Phi x = PhiC cz * (g : Matrix (Fin 2) (Fin 2) ℂ) := by
  have fund := ZSpan.isAddFundamentalDomain' bb (volume : Measure (Fin 4 → ℂ))
  have hFfin : volume (ZSpan.fundamentalDomain bb) ≠ ⊤ :=
    (ZSpan.fundamentalDomain_isBounded bb).measure_lt_top.ne
  have hball : volume (Metric.closedBall (0 : Fin 4 → ℂ) 1) ≠ 0 :=
    (Metric.measure_closedBall_pos volume 0 one_pos).ne'
  have hb : volume (ZSpan.fundamentalDomain bb) * 2 ^ Module.finrank ℝ (Fin 4 → ℂ) ≠ ⊤ :=
    ENNReal.mul_ne_top hFfin (by simp)
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hball hb
  have hn1 : 1 ≤ n := by
    by_contra h0
    have : n = 0 := by omega
    subst this
    simp at hn
  refine ⟨n, Nat.cast_nonneg n, fun g => ?_⟩
  have hd0 : Module.finrank ℝ (Fin 4 → ℂ) ≠ 0 := by
    have : 0 < Module.finrank ℝ (Fin 4 → ℂ) := Module.finrank_pos
    omega
  have hvol : volume (Metric.closedBall (0 : Fin 4 → ℂ) n) =
      ENNReal.ofReal ((n : ℝ) ^ Module.finrank ℝ (Fin 4 → ℂ)) * volume (Metric.closedBall (0 : Fin 4 → ℂ) 1) :=
    Measure.addHaar_closedBall' volume 0 (Nat.cast_nonneg n)
  have hle : (n : ENNReal) ≤ ENNReal.ofReal ((n : ℝ) ^ Module.finrank ℝ (Fin 4 → ℂ)) := by
    rw [← ENNReal.ofReal_natCast n]
    apply ENNReal.ofReal_le_ofReal
    exact le_self_pow₀ (by exact_mod_cast hn1) hd0
  have hs : volume (((Tg g).restrictScalars ℝ) '' Metric.closedBall (0 : Fin 4 → ℂ) n) =
      volume (Metric.closedBall (0 : Fin 4 → ℂ) n) := by
    rw [Measure.addHaar_image_linearMap, det_Tg_real]
    simp
  have hlt : volume (ZSpan.fundamentalDomain bb) * 2 ^ Module.finrank ℝ (Fin 4 → ℂ) <
      volume (((Tg g).restrictScalars ℝ) '' Metric.closedBall (0 : Fin 4 → ℂ) n) := by
    rw [hs, hvol]
    exact lt_of_lt_of_le hn (mul_le_mul_left hle _)
  have hsymm : ∀ x ∈ ((Tg g).restrictScalars ℝ) '' Metric.closedBall (0 : Fin 4 → ℂ) n,
      -x ∈ ((Tg g).restrictScalars ℝ) '' Metric.closedBall (0 : Fin 4 → ℂ) n := by
    rintro x ⟨y, hy, rfl⟩
    refine ⟨-y, ?_, by simp⟩
    simpa using hy
  have hconv : Convex ℝ (((Tg g).restrictScalars ℝ) '' Metric.closedBall (0 : Fin 4 → ℂ) n) :=
    (convex_closedBall 0 n).linear_image _
  have hcount : Countable (Submodule.span ℤ (Set.range bb)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range bb)))
  obtain ⟨x, hx0, hxs⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund hsymm hconv hlt
  obtain ⟨a, ha⟩ := mem_span_bb x.2
  obtain ⟨cz, hcz, hTc⟩ := hxs
  refine ⟨a, ?_, cz, ?_, ?_⟩
  · intro h0
    apply hx0
    apply Subtype.ext
    rw [← ha, h0, toC_zero]
    rfl
  · simpa using hcz
  · have : Tg g cz = toC a := by rw [ha]; exact hTc
    rw [Phi, ← this, PhiC_Tg]

/-! Anisotropy of the norm form -/

/-- Reduction modulo the prime `2 - i` above `5`. -/
noncomputable def rho : GaussianInt →+* ZMod 5 := Zsqrtd.lift ⟨(2 : ZMod 5), by decide⟩

lemma rho_apply (a : GaussianInt) : rho a = (a.re : ZMod 5) + (a.im : ZMod 5) * 2 := rfl

/-- The prime `2 - i`. -/
def piG : GaussianInt := ⟨2, -1⟩

/-- The conjugate prime `2 + i`. -/
def piG' : GaussianInt := ⟨2, 1⟩

lemma piG_mul : piG * piG' = 5 := by
  ext <;> simp [piG, piG']

lemma piG_ne : piG ≠ 0 := by
  intro h
  have := congrArg Zsqrtd.re h
  simp [piG] at this

lemma rho_piG : rho piG = 0 := by
  rw [rho_apply]
  simp [piG]

lemma rho_piG' : rho piG' = 4 := by
  rw [rho_apply]
  simp [piG']
  decide

lemma exists_of_rho {a : GaussianInt} (h : rho a = 0) : ∃ b, a = piG * b := by
  rw [rho_apply] at h
  have h5 : (5 : ℤ) ∣ a.re + a.im * 2 := by
    have h' : (((a.re + a.im * 2 : ℤ)) : ZMod 5) = 0 := by
      push_cast
      exact h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h'
  obtain ⟨k, hk⟩ := h5
  refine ⟨⟨2 * k - a.im, k⟩, ?_⟩
  ext
  · simp [piG]
    linarith
  · simp [piG]

lemma zmod5_sq (p q : ZMod 5) (h : p ^ 2 = 2 * q ^ 2) : p = 0 ∧ q = 0 := by
  revert p q
  decide

lemma zmod5_sq' (p q : ZMod 5) (h : 4 * (p ^ 2 - 2 * q ^ 2) = 0) : p = 0 ∧ q = 0 := by
  revert p q
  decide

lemma norm_piG_mul (y : GaussianInt) : (piG * y).norm.natAbs = 5 * y.norm.natAbs := by
  rw [Zsqrtd.norm_mul, Int.natAbs_mul]
  rfl

lemma aniso_aux : ∀ n : ℕ, ∀ x0 x1 x2 x3 : GaussianInt,
    x0.norm.natAbs + x1.norm.natAbs + x2.norm.natAbs + x3.norm.natAbs = n →
    x0 ^ 2 - 5 * x1 ^ 2 - 2 * x2 ^ 2 + 10 * x3 ^ 2 = 0 →
    x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x0 x1 x2 x3 hn hN
    have e5 : rho 5 = 0 := by
      rw [map_ofNat]
      decide
    have e10 : rho 10 = 0 := by
      rw [map_ofNat]
      decide
    have e2 : rho 2 = 2 := map_ofNat _ 2
    have h1 : rho x0 ^ 2 = 2 * rho x2 ^ 2 := by
      have := congrArg rho hN
      simp only [map_add, map_sub, map_mul, map_pow, map_zero] at this
      rw [e5, e10, e2] at this
      linear_combination this
    obtain ⟨hx0, hx2⟩ := zmod5_sq _ _ h1
    obtain ⟨y0, rfl⟩ := exists_of_rho hx0
    obtain ⟨y2, rfl⟩ := exists_of_rho hx2
    have h5 := piG_mul
    have h2 : piG * (y0 ^ 2 - 2 * y2 ^ 2) = piG' * (x1 ^ 2 - 2 * x3 ^ 2) := by
      apply mul_left_cancel₀ piG_ne
      linear_combination hN - (x1 ^ 2 - 2 * x3 ^ 2) * h5
    have h3 : 4 * (rho x1 ^ 2 - 2 * rho x3 ^ 2) = 0 := by
      have := congrArg rho h2
      simp only [map_mul, map_sub, map_pow] at this
      rw [rho_piG, rho_piG', e2] at this
      linear_combination -this
    obtain ⟨hx1, hx3⟩ := zmod5_sq' _ _ h3
    obtain ⟨y1, rfl⟩ := exists_of_rho hx1
    obtain ⟨y3, rfl⟩ := exists_of_rho hx3
    have hNy : y0 ^ 2 - 5 * y1 ^ 2 - 2 * y2 ^ 2 + 10 * y3 ^ 2 = 0 := by
      apply mul_left_cancel₀ piG_ne
      linear_combination h2 + piG * (y1 ^ 2 - 2 * y3 ^ 2) * h5
    rw [norm_piG_mul, norm_piG_mul, norm_piG_mul, norm_piG_mul] at hn
    by_cases hm : y0.norm.natAbs + y1.norm.natAbs + y2.norm.natAbs + y3.norm.natAbs = 0
    · have a0 : y0 = 0 := GaussianInt.norm_eq_zero.mp (Int.natAbs_eq_zero.mp (by omega))
      have a1 : y1 = 0 := GaussianInt.norm_eq_zero.mp (Int.natAbs_eq_zero.mp (by omega))
      have a2 : y2 = 0 := GaussianInt.norm_eq_zero.mp (Int.natAbs_eq_zero.mp (by omega))
      have a3 : y3 = 0 := GaussianInt.norm_eq_zero.mp (Int.natAbs_eq_zero.mp (by omega))
      subst a0 a1 a2 a3
      simp
    · have hlt : y0.norm.natAbs + y1.norm.natAbs + y2.norm.natAbs + y3.norm.natAbs < n := by omega
      obtain ⟨a0, a1, a2, a3⟩ := ih _ hlt y0 y1 y2 y3 rfl hNy
      subst a0 a1 a2 a3
      simp

lemma Nr_formula (x : A) :
    (x * star x).re = x.re ^ 2 - 5 * x.imI ^ 2 - 2 * x.imJ ^ 2 + 10 * x.imK ^ 2 := by
  simp
  ring

lemma Nr_ne_zero {x : A} (hx : x ≠ 0) : (x * star x).re ≠ 0 := by
  intro h
  rw [Nr_formula] at h
  obtain ⟨a, b, c, d⟩ := aniso_aux _ _ _ _ _ rfl h
  apply hx
  ext <;> simp [a, b, c, d]

/-! Finitely many orbits of elements of bounded norm -/

/-- The eight integer coordinates of an element of the order. -/
def co (x : A) : Fin 8 → ℤ :=
  ![x.re.re, x.re.im, x.imI.re, x.imI.im, x.imJ.re, x.imJ.im, x.imK.re, x.imK.im]

lemma exists_delta {x y : A} {m : ℤ} (h : ∀ j, co x j % m = co y j % m) :
    ∃ δ : A, x = y + (m : A) * δ := by
  have hd : ∀ j, m ∣ co x j - co y j := fun j => Int.ModEq.dvd (h j).symm
  choose k hk using hd
  refine ⟨⟨⟨k 0, k 1⟩, ⟨k 2, k 3⟩, ⟨k 4, k 5⟩, ⟨k 6, k 7⟩⟩, ?_⟩
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  have h5 := hk 5
  have h6 := hk 6
  have h7 := hk 7
  simp [co] at h0 h1 h2 h3 h4 h5 h6 h7
  ext <;> simp <;> linarith

lemma coe_mul_cancel {ν : GaussianInt} (hν : ν ≠ 0) {z w : A} (h : (ν : A) * z = (ν : A) * w) :
    z = w := by
  have h' := h
  simp only [QuaternionAlgebra.ext_iff] at h'
  simp at h'
  obtain ⟨h0, h1, h2, h3⟩ := h'
  ext1
  · exact (h0.resolve_right hν)
  · exact (h1.resolve_right hν)
  · exact (h2.resolve_right hν)
  · exact (h3.resolve_right hν)

lemma coe_norm (ν : GaussianInt) :
    ((ν.norm : ℤ) : A) = (ν : A) * ((star ν : GaussianInt) : A) := by
  have h1 : ((ν.norm : ℤ) : GaussianInt) = ν * star ν := Zsqrtd.norm_eq_mul_conj ν
  have h2 : ((ν.norm : ℤ) : A) = (((ν.norm : ℤ) : GaussianInt) : A) := by
    ext <;> simp
  rw [h2, h1]
  ext <;> simp

lemma coe_three_norm (ν : GaussianInt) :
    (((3 * ν.norm : ℤ)) : A) = 3 * ((ν : A) * ((star ν : GaussianInt) : A)) := by
  push_cast
  rw [coe_norm]

lemma orbit_step1 (y c δ : A) (ν : GaussianInt) (hν : y * star y = (ν : A)) :
    y * (1 + 3 * (star y * (c * δ))) = y + 3 * ((ν : A) * c) * δ := by
  calc y * (1 + 3 * (star y * (c * δ)))
      = y + (y * 3) * (star y * (c * δ)) := by
        rw [mul_add, mul_one, mul_assoc]
    _ = y + (3 * y) * (star y * (c * δ)) := by rw [three_comm]
    _ = y + 3 * ((y * star y) * c) * δ := by simp only [mul_assoc]
    _ = y + 3 * ((ν : A) * c) * δ := by rw [hν]

lemma orbit_step2 (x y γ : A) (ν : GaussianInt) (hx : x = y * γ) (hxx : star x * x = (ν : A))
    (hyy : star y * y = (ν : A)) : (ν : A) * (star γ * γ) = (ν : A) * 1 := by
  rw [mul_one]
  have h1 : star x * x = star γ * (star y * y) * γ := by
    rw [hx, star_mul]
    simp only [mul_assoc]
  rw [hxx, hyy] at h1
  have h2 : star γ * (ν : A) = (ν : A) * star γ := (QuaternionAlgebra.coe_commutes ν (star γ)).symm
  rw [h2] at h1
  rw [← mul_assoc]
  exact h1.symm

lemma orbit_of_cong {x y : A} (hN : (x * star x).re = (y * star y).re)
    (hy : (y * star y).re ≠ 0)
    (h : ∀ j, co x j % (3 * ((y * star y).re).norm) = co y j % (3 * ((y * star y).re).norm)) :
    ∃ γ ∈ G3, x = y * γ := by
  obtain ⟨ν, hν⟩ : ∃ ν : GaussianInt, y * star y = (ν : A) :=
    ⟨_, QuaternionAlgebra.mul_star_eq_coe y⟩
  have hre : (y * star y).re = ν := by
    rw [hν]
    rfl
  rw [hre] at h hy hN
  obtain ⟨δ, hδ⟩ := exists_delta h
  have hx : x = y * (1 + 3 * (star y * (((star ν : GaussianInt) : A) * δ))) := by
    rw [orbit_step1 y _ δ ν hν, hδ, coe_three_norm]
  refine ⟨_, ⟨?_, _, rfl⟩, hx⟩
  have hxx : star x * x = (ν : A) := by
    rw [star_comm_self', QuaternionAlgebra.mul_star_eq_coe, hN]
  have hyy' : star y * y = (ν : A) := by rw [star_comm_self', hν]
  exact coe_mul_cancel hy (orbit_step2 x y _ ν hx hxx hyy')

/-- Elements of the order with nonzero norm of bounded size fall into finitely many right orbits
of the congruence subgroup. -/
theorem finite_orbits (B : ℤ) : ∃ F : Finset A, ∀ x : A, (x * star x).re ≠ 0 →
    ((x * star x).re).norm ≤ B → ∃ y ∈ F, ∃ γ ∈ G3, x = y * γ := by
  classical
  let κ : A → GaussianInt × (Fin 8 → ℤ) :=
    fun x => ((x * star x).re, fun j => co x j % (3 * ((x * star x).re).norm))
  let S : Set A := {x | (x * star x).re ≠ 0 ∧ ((x * star x).re).norm ≤ B}
  have hfin : (κ '' S).Finite := by
    apply Set.Finite.subset (((Set.finite_Icc (-B) B).prod ((Set.finite_Icc (-B) B).prod
      (Set.Finite.pi (fun _ : Fin 8 => Set.finite_Icc (0 : ℤ) (3 * B))))).image
      (fun p : ℤ × ℤ × (Fin 8 → ℤ) => ((⟨p.1, p.2.1⟩ : GaussianInt), p.2.2)))
    rintro _ ⟨x, ⟨hx0, hxB⟩, rfl⟩
    have hpos : 0 < ((x * star x).re).norm := GaussianInt.norm_pos.mpr hx0
    have hnorm : ((x * star x).re).norm =
        ((x * star x).re).re * ((x * star x).re).re + ((x * star x).re).im * ((x * star x).re).im := by
      rw [Zsqrtd.norm_def]
      ring
    refine ⟨(((x * star x).re).re, ((x * star x).re).im,
      fun j => co x j % (3 * ((x * star x).re).norm)), ⟨?_, ?_, ?_⟩, rfl⟩
    · have h1 := Int.le_self_sq (((x * star x).re).re)
      have h2 := Int.le_self_sq (-((x * star x).re).re)
      constructor <;> nlinarith [sq_nonneg (((x * star x).re).im)]
    · have h1 := Int.le_self_sq (((x * star x).re).im)
      have h2 := Int.le_self_sq (-((x * star x).re).im)
      constructor <;> nlinarith [sq_nonneg (((x * star x).re).re)]
    · intro j _
      have hm : 0 < 3 * ((x * star x).re).norm := by omega
      have h1 := Int.emod_nonneg (co x j) (ne_of_gt hm)
      have h2 := Int.emod_lt_of_pos (co x j) hm
      have h3 : co x j % (3 * ((x * star x).re).norm) ≤ 3 * B := by omega
      exact ⟨h1, h3⟩
  choose! rep hrep using (fun t (ht : t ∈ κ '' S) => ht)
  refine ⟨hfin.toFinset.image rep, fun x hx0 hxB => ?_⟩
  have ht : κ x ∈ κ '' S := ⟨x, ⟨hx0, hxB⟩, rfl⟩
  obtain ⟨hyS, hyκ⟩ := hrep (κ x) ht
  refine ⟨rep (κ x), Finset.mem_image.mpr ⟨κ x, hfin.mem_toFinset.mpr ht, rfl⟩, ?_⟩
  have h1 : ((rep (κ x)) * star (rep (κ x))).re = (x * star x).re := congrArg Prod.fst hyκ
  have h2 : (fun j => co (rep (κ x)) j % (3 * (((rep (κ x)) * star (rep (κ x))).re).norm)) =
      fun j => co x j % (3 * ((x * star x).re).norm) := congrArg Prod.snd hyκ
  apply orbit_of_cong h1.symm hyS.1
  intro j
  have h3 := congrFun h2 j
  rw [h1] at h3 ⊢
  exact h3.symm

/-! Cocompactness -/

lemma continuous_PhiC : Continuous PhiC := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [PhiC] <;> fun_prop

lemma norm_det_PhiC_le {cz : Fin 4 → ℂ} {r : ℝ} (h : ‖cz‖ ≤ r) : ‖(PhiC cz).det‖ ≤ 18 * r ^ 2 := by
  rw [det_PhiC]
  have h0 := (norm_le_pi_norm cz 0).trans h
  have h1 := (norm_le_pi_norm cz 1).trans h
  have h2 := (norm_le_pi_norm cz 2).trans h
  have h3 := (norm_le_pi_norm cz 3).trans h
  have e0 : ‖cz 0 ^ 2‖ ≤ r ^ 2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h0 2
  have e1 : ‖5 * cz 1 ^ 2‖ ≤ 5 * r ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_ofNat]
    have := pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith
  have e2 : ‖2 * cz 2 ^ 2‖ ≤ 2 * r ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_ofNat]
    have := pow_le_pow_left₀ (norm_nonneg _) h2 2
    linarith
  have e3 : ‖10 * cz 3 ^ 2‖ ≤ 10 * r ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_ofNat]
    have := pow_le_pow_left₀ (norm_nonneg _) h3 2
    linarith
  have t1 := norm_add_le (cz 0 ^ 2 - 5 * cz 1 ^ 2 - 2 * cz 2 ^ 2) (10 * cz 3 ^ 2)
  have t2 := norm_sub_le (cz 0 ^ 2 - 5 * cz 1 ^ 2) (2 * cz 2 ^ 2)
  have t3 := norm_sub_le (cz 0 ^ 2) (5 * cz 1 ^ 2)
  linarith

/-- The lattice is cocompact. -/
theorem cocompact_Gam : CompactSpace (SL2 ⧸ Gam) := by
  obtain ⟨r, hr0, hmink⟩ := exists_lattice_point
  obtain ⟨F, hF⟩ := finite_orbits ⌈(18 * r ^ 2) ^ 2⌉
  have hC : IsCompact {cz : Fin 4 → ℂ | ‖cz‖ ≤ r ∧ 1 ≤ ‖(PhiC cz).det‖} := by
    have h1 : IsCompact (Metric.closedBall (0 : Fin 4 → ℂ) r) := isCompact_closedBall 0 r
    have h2 : IsClosed {cz : Fin 4 → ℂ | 1 ≤ ‖(PhiC cz).det‖} :=
      isClosed_le continuous_const (continuous_PhiC.matrix_det.norm)
    have h3 : {cz : Fin 4 → ℂ | ‖cz‖ ≤ r ∧ 1 ≤ ‖(PhiC cz).det‖} =
        Metric.closedBall 0 r ∩ {cz | 1 ≤ ‖(PhiC cz).det‖} := by
      ext cz
      simp
    rw [h3]
    exact h1.inter_right h2
  have hP : IsCompact (⋃ y ∈ F, (fun cz : Fin 4 → ℂ => (PhiC cz).det⁻¹ •
      ((PhiC cz).adjugate * Phi y)) '' {cz : Fin 4 → ℂ | ‖cz‖ ≤ r ∧ 1 ≤ ‖(PhiC cz).det‖}) := by
    apply F.isCompact_biUnion
    intro y _
    apply hC.image_of_continuousOn
    have c1 : ContinuousOn (fun cz : Fin 4 → ℂ => (PhiC cz).det⁻¹)
        {cz : Fin 4 → ℂ | ‖cz‖ ≤ r ∧ 1 ≤ ‖(PhiC cz).det‖} := by
      apply ContinuousOn.inv₀ (continuous_PhiC.matrix_det.continuousOn)
      intro cz hcz h0
      have := hcz.2
      rw [h0] at this
      simp at this
      linarith
    have c2 : ContinuousOn (fun cz : Fin 4 → ℂ => (PhiC cz).adjugate * Phi y)
        {cz : Fin 4 → ℂ | ‖cz‖ ≤ r ∧ 1 ≤ ‖(PhiC cz).det‖} :=
      ((continuous_PhiC.matrix_adjugate).matrix_mul continuous_const).continuousOn
    exact ContinuousOn.smul c1 c2
  have hK : IsCompact {k : SL2 | (k : Matrix (Fin 2) (Fin 2) ℂ) ∈ (⋃ y ∈ F,
      (fun cz : Fin 4 → ℂ => (PhiC cz).det⁻¹ • ((PhiC cz).adjugate * Phi y)) ''
        {cz : Fin 4 → ℂ | ‖cz‖ ≤ r ∧ 1 ≤ ‖(PhiC cz).det‖})} :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2)
      (R := ℂ)).isCompact_preimage hP
  have hcover : ∀ g : SL2, ∃ k : SL2, (k : Matrix (Fin 2) (Fin 2) ℂ) ∈ (⋃ y ∈ F,
      (fun cz : Fin 4 → ℂ => (PhiC cz).det⁻¹ • ((PhiC cz).adjugate * Phi y)) ''
        {cz : Fin 4 → ℂ | ‖cz‖ ≤ r ∧ 1 ≤ ‖(PhiC cz).det‖}) ∧ ∃ γ ∈ Gam, g = k * γ := by
    intro g
    obtain ⟨x, hx0, cz, hcz, hPhi⟩ := hmink g
    have hν := Nr_ne_zero hx0
    have hdet : (PhiC cz).det = GaussianInt.toComplex (x * star x).re := by
      have := congrArg Matrix.det hPhi
      rw [det_Phi, Matrix.det_mul, g.2, mul_one] at this
      exact this.symm
    have hB : ((x * star x).re).norm ≤ ⌈(18 * r ^ 2) ^ 2⌉ := by
      have h1 := norm_det_PhiC_le hcz
      rw [hdet] at h1
      have h2 : (((x * star x).re).norm : ℝ) = ‖GaussianInt.toComplex (x * star x).re‖ ^ 2 := by
        rw [GaussianInt.intCast_real_norm, Complex.normSq_eq_norm_sq]
      have h3 : (((x * star x).re).norm : ℝ) ≤ (18 * r ^ 2) ^ 2 := by
        rw [h2]
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      exact Int.cast_le.mp (h3.trans (Int.le_ceil _))
    obtain ⟨y, hyF, γ, hγ, hxy⟩ := hF x hν hB
    have hone : 1 ≤ ‖(PhiC cz).det‖ := by
      rw [hdet]
      by_contra hlt
      exact hν (gauss_small (not_le.mp hlt))
    have hdetγ : (Phi γ).det = 1 := by
      rw [det_Phi, G3_mul_star hγ]
      simp
    obtain ⟨γ', hγ'eq⟩ : ∃ γ' : SL2, (γ' : Matrix (Fin 2) (Fin 2) ℂ) = Phi γ :=
      ⟨⟨Phi γ, hdetγ⟩, rfl⟩
    have hγ' : γ' ∈ Gam := ⟨γ, hγ, hγ'eq.symm⟩
    refine ⟨g * γ'⁻¹, ?_, γ', hγ', by group⟩
    refine Set.mem_biUnion hyF ⟨cz, ⟨hcz, hone⟩, ?_⟩
    have hinv : Phi γ * ((γ'⁻¹ : SL2) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      rw [← hγ'eq, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]
      rfl
    have hM : PhiC cz * ((g * γ'⁻¹ : SL2) : Matrix (Fin 2) (Fin 2) ℂ) = Phi y := by
      rw [Matrix.SpecialLinearGroup.coe_mul, ← mul_assoc, ← hPhi, hxy, Phi_mul, mul_assoc, hinv,
        mul_one]
    have hadj : (PhiC cz).adjugate * PhiC cz = (PhiC cz).det • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
      Matrix.adjugate_mul _
    have hd0 : (PhiC cz).det ≠ 0 := by
      intro h0
      rw [h0] at hone
      simp at hone
      linarith
    change (PhiC cz).det⁻¹ • ((PhiC cz).adjugate * Phi y) = _
    rw [← hM, ← mul_assoc, hadj, Matrix.smul_mul, one_mul, smul_smul, inv_mul_cancel₀ hd0,
      one_smul]
  refine ⟨?_⟩
  have himg : (QuotientGroup.mk : SL2 → SL2 ⧸ Gam) '' {k : SL2 |
      (k : Matrix (Fin 2) (Fin 2) ℂ) ∈ (⋃ y ∈ F,
      (fun cz : Fin 4 → ℂ => (PhiC cz).det⁻¹ • ((PhiC cz).adjugate * Phi y)) ''
        {cz : Fin 4 → ℂ | ‖cz‖ ≤ r ∧ 1 ≤ ‖(PhiC cz).det‖})} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨k, hk, γ, hγ, rfl⟩ := hcover g
    refine ⟨k, hk, ?_⟩
    rw [QuotientGroup.eq]
    simpa using hγ
  rw [← himg]
  exact hK.image QuotientGroup.continuous_mk

end Lattice

end OMA.Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_442466.main) := by
  exact OMA.Aux.not_main_of_lattice 3 OMA.Aux.SL2 OMA.Aux.semisimple_L3 OMA.Aux.Gam
    ⟨OMA.Aux.discrete_Gam, OMA.Aux.cocompact_Gam⟩ OMA.Aux.fGam OMA.Aux.fGam_ne
