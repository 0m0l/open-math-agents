import OMAReductions.R_wp_hodge_conjecture_R1
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# From a residual cycle off a linear base to an affine middle cycle

Credit: @William7743. Statement by @Hennyrick. Uses R1 by @AnilAlapati.
See @jimmyvosika's #187266 for the earlier low-to-high degree reduction.
The present route uses induction and a graph in an auxiliary product.
The theorem proved here is conditional. All four inputs below are open
in this formalization. In particular H1 contains the primitive middle
difficulty, already for fourfolds.

H2 is motivated by the rational Lefschetz decomposition and the Thom
sequence. Write q = d-k. When d <= 2k, a primitive class of degree 2q
restricts to zero on a general smooth complete intersection of m+1
hyperplanes, m = 2k-d. Indeed its push after restriction vanishes by
primitivity and push is injective by weak Lefschetz, since the cut has
dimension 2q-1. The other summand comes from one smooth hyperplane.
When d > 2k all of the homology in question comes from that hyperplane.

The Lean proof takes the residual chain u, with A the rows defining its
avoided base. Over its compact carrier the second factor is [conj(Az)].
The proof constructs a smooth ambient extension on this carrier and
checks that the tensor lies off the incidence hyperplane. In H4 the
expected period formula comes from decomposing on X times projective
space. On the graph the second hyperplane class pulls back to minus the
first, so the off-diagonal bidegree is preserved in cohomology. H3 is
ordinary Segre geometry. After separation and projection the chain is
recovered exactly. Only the hyperplane summand invokes induction.

Background for these geometric inputs and the related middle degree
criterion: Voisin, Hodge structures and the topology of algebraic
varieties, section 2, and Brosnan, Fang, Nie and Pearlstein,
arXiv:0711.0964, section 6. No claim of priority for the mathematical
reduction to middle degree is intended.
-/

open OMA.S_wp_hodge_conjecture
open OMA.R_wp_hodge_conjecture_R1
open Set
open scoped BigOperators ContDiff
noncomputable section
namespace OMA.R_wp_hodge_conjecture_R1_H3_R2

/-- The unresolved input only concerns middle cycles lying entirely
in one affine chart. Its conclusion asks for a single nonzero test. -/
def H1 : Prop :=
  ∀ (n k : ℕ), 2 ≤ k → ∀ X : Set (HSpace n), SmoothProj n (2*k) X →
    ∀ L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ,
      (∀ b, ChainIn X b → L (boundary (2*k) b) = 0) →
    ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ form, OffDiagonalTest X (2*k) k form → period form c = 0) →
    (∃ l : Fin (n+1) → ℂ, ChainIn {x | ∃ z, z ≠ 0 ∧ projPt z = x ∧
      (∑ i, l i * z i) ≠ 0} c) → L c ≠ 0 →
    ∃ Y, Y ⊆ X ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2*k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧ L a ≠ 0

/-- Lefschetz splitting with the Gysin kernel represented off a linear
base. The two summands need not be algebraic. In the low homological
degrees the residual cycle can be taken to be zero. -/
def H2 : Prop :=
  ∀ (n d k : ℕ), 2 ≤ k → k < d →
    ∀ X : Set (HSpace n), SmoothProj n d X →
    ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ form, OffDiagonalTest X d k form → period form c = 0) →
    ∃ Y, Y ⊆ X ∧ SmoothProj n (d-1) Y ∧
      ∃ v u : Chain (2*k) (HSpace n),
        ChainIn Y v ∧ IsSmoothChain v ∧ IsCycle v ∧
        (∀ form, OffDiagonalTest Y (d-1) k form → period form v = 0) ∧
        ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u ∧
        (∀ form, OffDiagonalTest X d k form → period form u = 0) ∧
        (u = 0 ∨ ∃ m, d+m = 2*k ∧ ∃ A : Fin (m+1) → Fin (n+1) → ℂ,
          ChainIn {x | ∃ z, z ≠ 0 ∧ projPt z = x ∧
            (fun a => ∑ i, A a i * z i) ≠ 0} u) ∧
        ∃ b, ChainIn X b ∧ boundary (2*k) b = c - (v+u)

/-- Ordinary geometry of the Segre product with projective space. The
first projection is expressed by a partial trace on the ambient space. -/
def H3 : Prop :=
  ∀ (n m N d : ℕ) (e : Fin (n+1) × Fin (m+1) ≃ Fin (N+1)),
    ∀ X : Set (HSpace n), SmoothProj n d X →
    let Z := {p | ∃ z : Fin (n+1) → ℂ, ∃ w : Fin (m+1) → ℂ,
      z ≠ 0 ∧ w ≠ 0 ∧ projPt z ∈ X ∧
      projPt (fun j => z (e.symm j).1 * w (e.symm j).2) = p}
    let F : HSpace N → HSpace n := fun p ij => ∑ a, p (e (ij.1,a), e (ij.2,a))
    SmoothProj N (d+m) Z ∧
      ∀ (j : ℕ) (Y : Set (HSpace N)), Y ⊆ Z → SmallSupport N j Y →
        SmallSupport n j (F '' Y)

/-- Period comparison on a graph. This asks about every smooth cycle
in K, with no vanishing assumptions on the input. The classical formula
uses the Kunneth components and the negative of the hyperplane class. -/
def H4 : Prop :=
  ∀ (n m N d k : ℕ), 2 ≤ k → d+m = 2*k →
    ∀ (e : Fin (n+1) × Fin (m+1) ≃ Fin (N+1)) (X : Set (HSpace n)),
    SmoothProj n d X →
    let Z := {p | ∃ z : Fin (n+1) → ℂ, ∃ w : Fin (m+1) → ℂ,
      z ≠ 0 ∧ w ≠ 0 ∧ projPt z ∈ X ∧
      projPt (fun j => z (e.symm j).1 * w (e.symm j).2) = p}
    ∀ (K : Set (HSpace n)), K ⊆ X →
    ∀ (A : Fin (m+1) → Fin (n+1) → ℂ) (g : C(HSpace n, HSpace N)),
    (∀ r : ℕ, ContDiff ℝ r g) →
    (∀ x ∈ K, ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x ∧
      let w := fun a => ∑ i, A a i * z i
      w ≠ 0 ∧ projPt (fun j => z (e.symm j).1 * star (w (e.symm j).2)) = g x) →
    ∀ form, OffDiagonalTest Z (2*k) k form → ∃ η, OffDiagonalTest X d k η ∧
      ∀ c : Chain (2*k) (HSpace n), ChainIn K c → IsSmoothChain c → IsCycle c →
        period form (Finsupp.mapDomain (fun s : Simplex (2*k) (HSpace n) => g.comp s) c)
          = period η c

variable {n m N d k j : ℕ}

/-- On the trace of a finite chain, invert the denominator without
postulating a globally defined smooth projective section. -/
lemma smooth_inverse {K : Set (HSpace n)} (hK : IsCompact K)
    {f : HSpace n → ℂ} (hf : ContDiff ℝ ∞ f) (hn : ∀ x ∈ K, f x ≠ 0) :
    ∃ g : HSpace n → ℂ, ContDiff ℝ ∞ g ∧ ∀ x ∈ K, g x = (f x)⁻¹ := by
  obtain ⟨b,hb,sb,_⟩ := hK.isClosed.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  let t : HSpace n → ℂ := fun x => b x
  have st : ContDiff ℝ ∞ t := Complex.ofRealCLM.contDiff.comp sb
  let D := fun x => f x * star (f x) + t x * star (t x)
  have nz : ∀ x, D x ≠ 0 := by
    intro x
    have h : ![f x,t x] ≠ (0 : Fin 2 → ℂ) := by
      intro eq
      by_cases hx : x ∈ K
      · exact hn x hx (congrFun eq 0)
      · have hx' : x ∈ Function.support b := hb.symm ▸ (show x ∈ Kᶜ from hx)
        exact Complex.ofReal_ne_zero.mpr hx' (congrFun eq 1)
    have hh := sum_mul_star_ne_zero (n := 1) h
    rw [Fin.sum_univ_two] at hh
    exact hh
  have sf : ContDiff ℝ ∞ (fun x => star (f x)) := Complex.conjCLE.contDiff.comp hf
  have ss : ContDiff ℝ ∞ (fun x => star (t x)) := Complex.conjCLE.contDiff.comp st
  have sd : ContDiff ℝ ∞ D := (hf.mul sf).add (st.mul ss)
  refine ⟨fun x => star (f x) * (D x)⁻¹,sf.mul (sd.inv nz),?_⟩
  intro x hx
  have hb0 : b x = 0 := by
    by_contra hx'
    have hbx : x ∈ Function.support b := hx'
    rw [hb] at hbx
    exact hbx hx
  have sn : star (f x) ≠ 0 := star_ne_zero.mpr (hn x hx)
  have tz : t x = 0 := by simp only [t,hb0,Complex.ofReal_zero]
  change star (f x) * (D x)⁻¹ = (f x)⁻¹
  rw [show D x = f x * star (f x) by simp [D,tz],mul_inv_rev,
    ← mul_assoc,mul_inv_cancel₀ sn,one_mul]

lemma compact_carrier {X U : Set (HSpace n)} {c : Chain j (HSpace n)}
    (hx : ChainIn X c) (hu : ChainIn U c) :
    ∃ K : Set (HSpace n), IsCompact K ∧ K ⊆ X ∧ K ⊆ U ∧ ChainIn K c := by
  let K := ⋃ s ∈ c.support, range s
  refine ⟨K,c.support.isCompact_biUnion (fun s _ => isCompact_range s.continuous),?_,?_,?_⟩
  · intro x h
    obtain ⟨s,hs⟩ := mem_iUnion.mp h
    obtain ⟨w,t,rfl⟩ := mem_iUnion.mp hs
    exact hx s (Finsupp.mem_support_iff.mp w) t
  · intro x h
    obtain ⟨s,hs⟩ := mem_iUnion.mp h
    obtain ⟨w,t,rfl⟩ := mem_iUnion.mp hs
    exact hu s (Finsupp.mem_support_iff.mp w) t
  · intro s hs t
    exact mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨Finsupp.mem_support_iff.mpr hs,t,rfl⟩⟩

/-- Matrix computation for the conjugate-linear second factor.
The indices in the two coefficient rows occur in reversed order. -/
lemma second_matrix (A : Fin (m+1) → Fin (n+1) → ℂ) (z : Fin (n+1) → ℂ)
    (a b : Fin (m+1)) :
    (∑ i, ∑ j, A b i * star (A a j) * projPt z (i,j)) =
      (∑ i, A b i * z i) * star (∑ j, A a j * z j) /
        (∑ i, z i * star (z i)) := by
  simp only [projPt,← mul_div_assoc,← Finset.sum_div,star_sum]
  rw [Finset.sum_mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [star_mul]
  ring

lemma conjugate_factor (A : Fin (m+1) → Fin (n+1) → ℂ)
    {K : Set (HSpace n)} (hk : IsCompact K)
    (hu : K ⊆ {x | ∃ z, z ≠ 0 ∧ projPt z = x ∧ (fun a => ∑ i, A a i * z i) ≠ 0}) :
    ∃ f : HSpace n → HSpace m, ContDiff ℝ ∞ f ∧
      ∀ x ∈ K, ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x ∧
        let w := fun a => ∑ i, A a i * z i
        w ≠ 0 ∧ projPt (fun a => star (w a)) = f x := by
  let B : HSpace n → HSpace m := fun x p =>
    ∑ i, ∑ j, A p.2 i * star (A p.1 j) * x (i,j)
  let D := fun x => ∑ a, B x (a,a)
  have sb : ∀ p, ContDiff ℝ ∞ (fun x => B x p) := by
    intro p
    unfold B
    fun_prop
  have sd : ContDiff ℝ ∞ D := ContDiff.sum fun a _ => sb (a,a)
  have deq (z : Fin (n+1) → ℂ) : D (projPt z) =
      (∑ a, (∑ i, A a i * z i) * star (∑ i, A a i * z i)) /
        (∑ i, z i * star (z i)) := by
    unfold D B
    simp only [second_matrix,← Finset.sum_div]
  have nz : ∀ x ∈ K, D x ≠ 0 := by
    intro x hx
    obtain ⟨z,hz,rfl,hw⟩ := hu hx
    rw [deq]
    exact div_ne_zero (sum_mul_star_ne_zero hw) (sum_mul_star_ne_zero hz)
  obtain ⟨g,sg,eg⟩ := smooth_inverse hk sd nz
  refine ⟨fun x p => B x p * g x,contDiff_pi.mpr (fun p => (sb p).mul sg),?_⟩
  intro x hx
  obtain ⟨z,hz,rfl,hw⟩ := hu hx
  refine ⟨z,hz,rfl,hw,?_⟩
  funext p
  let w := fun a => ∑ i, A a i * z i
  change star (w p.1) * star (star (w p.2)) /
    (∑ a, star (w a) * star (star (w a))) = B (projPt z) p * g (projPt z)
  rw [eg _ hx,← div_eq_mul_inv,deq]
  unfold B
  rw [second_matrix,div_div_div_cancel_right₀ (sum_mul_star_ne_zero hz)]
  simp only [star_star,w,mul_comm]

/-
For related projector and trace calculations see W863SegreCalculus in
the registered degree bound proof. We use an arbitrary coordinate
equivalence and prove the identities needed here directly.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f03d2a93344003b71dd3cf0ddc6d2e871ce0b9d2/proofs/wp-hodge-conjecture.R2.H2.lean#L367-L466 (via LTS Wiki)
-/
lemma tensor_nonzero (e : Fin (n+1) × Fin (m+1) ≃ Fin (N+1))
    {z : Fin (n+1) → ℂ} {w : Fin (m+1) → ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    (fun p => z (e.symm p).1 * w (e.symm p).2) ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hw
  intro h
  apply mul_ne_zero hi ha
  simpa only [Equiv.symm_apply_apply,Pi.zero_apply] using congrFun h (e (i,a))

lemma tensor_projector (e : Fin (n+1) × Fin (m+1) ≃ Fin (N+1))
    (z : Fin (n+1) → ℂ) (w : Fin (m+1) → ℂ) (ij : Fin (N+1) × Fin (N+1)) :
    projPt (fun p => z (e.symm p).1 * w (e.symm p).2) ij =
      projPt z ((e.symm ij.1).1,(e.symm ij.2).1) *
      projPt w ((e.symm ij.1).2,(e.symm ij.2).2) := by
  let r := fun p => z (e.symm p).1 * w (e.symm p).2
  have norm : (∑ p, r p * star (r p)) =
      (∑ i, z i * star (z i)) * ∑ a, w a * star (w a) := by
    rw [← e.sum_comp (fun p => r p * star (r p)),Fintype.sum_prod_type,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun a _ => ?_)
    simp only [r,Equiv.symm_apply_apply,star_mul]
    ring
  change r ij.1 * star (r ij.2) / (∑ p, r p * star (r p)) = _
  rw [norm]
  simp only [projPt,r,star_mul,div_eq_mul_inv,mul_inv_rev]
  ring

lemma trace_graph (e : Fin (n+1) × Fin (m+1) ≃ Fin (N+1))
    (z : Fin (n+1) → ℂ) {w : Fin (m+1) → ℂ} (hw : w ≠ 0) :
    (fun ij : Fin (n+1) × Fin (n+1) =>
      ∑ a, projPt (fun p => z (e.symm p).1 * w (e.symm p).2)
        (e (ij.1,a),e (ij.2,a))) = projPt z := by
  have tr : (∑ a, projPt w (a,a)) = 1 := by
    unfold projPt
    rw [← Finset.sum_div,div_self (sum_mul_star_ne_zero hw)]
  funext ij
  simp only [tensor_projector,e.symm_apply_apply,← Finset.mul_sum,tr,mul_one]

lemma graph_chart (e : Fin (n+1) × Fin (m+1) ≃ Fin (N+1))
    (A : Fin (m+1) → Fin (n+1) → ℂ) (z : Fin (n+1) → ℂ)
    (hw : (fun a => ∑ i, A a i * z i) ≠ 0) :
    (∑ p, A (e.symm p).2 (e.symm p).1 *
      (z (e.symm p).1 * star (∑ i, A (e.symm p).2 i * z i))) ≠ 0 := by
  let w := fun a => ∑ i, A a i * z i
  let phi := fun p => A (e.symm p).2 (e.symm p).1 * (z (e.symm p).1 * star (w (e.symm p).2))
  change (∑ p, phi p) ≠ 0
  rw [← e.sum_comp phi,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [phi,Equiv.symm_apply_apply,← mul_assoc,← Finset.sum_mul]
  exact sum_mul_star_ne_zero hw

-- Elementary chain facts from @matthewalbert-tech's R2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/reductions/wp-hodge-conjecture.R2.lean#L67-L97 (via LTS Wiki)
theorem chainIn_add {j : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E} {b e : Chain j E}
    (hb : ChainIn X b) (he : ChainIn X e) : ChainIn X (b + e) := by
  intro s hs t
  by_cases h : b s = 0
  · have h' : e s ≠ 0 := by
      intro h'
      apply hs
      rw [Finsupp.add_apply, h, h', add_zero]
    exact he s h' t
  · exact hb s h t

theorem chainIn_mono {j : ℕ} {E : Type*} [TopologicalSpace E] {X Z : Set E} {b : Chain j E}
    (h : X ⊆ Z) (hb : ChainIn X b) : ChainIn Z b := fun s hs t => h (hb s hs t)

section Basic
variable {E : Type*} [TopologicalSpace E]

theorem chainIn_zero' {k : ℕ} (X : Set E) : ChainIn X (0 : Chain k E) := by
  intro s hs
  exact absurd rfl hs

theorem isCycle_zero' {k : ℕ} : IsCycle (0 : Chain k E) := by
  cases k with
  | zero => trivial
  | succ j => exact (map_zero (boundary j) : boundary j (0 : Chain (j + 1) E) = 0)

end Basic


-- The following polynomial avoidance, push and separation proofs are
-- included directly from my PR #325942 with R1's empty set lemma.
-- They require no import from that PR. The avoidance formulation is
-- related to the one in R3, credited to @zxcipo753.
section Avoidance

open MvPolynomial
open scoped Pointwise

variable {σ τ : Type}

/-- An empty projective fibre forces a power of the irrelevant ideal into the
ideal of the fibre equations. No finite list of defining equations is required. -/
theorem power_of_only_zero [Fintype σ] (A : Set (MvPolynomial σ ℂ))
    (hA : ∀ z : σ → ℂ, (∀ f ∈ A, eval z f = 0) → z = 0) :
    ∃ N : ℕ, Ideal.span (Set.range (X : σ → MvPolynomial σ ℂ)) ^ N ≤ Ideal.span A := by
  apply Ideal.exists_pow_le_of_le_radical_of_fg _ (Submodule.fg_span (Set.finite_range _))
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  intro z hz
  rw [zeroLocus_span] at hz
  have hz' : z = 0 := hA z (fun f hf => hz f hf)
  rw [aeval_X, hz']
  rfl

/-- The degree N component is contained in the Nth power of the irrelevant
ideal, by evaluating a second copy of the polynomial ring. -/
theorem degree_mem_power {R : Type} [CommRing R] (N : ℕ) (q : MvPolynomial σ R)
    (hq : q ∈ homogeneousSubmodule σ R N) :
    q ∈ Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N := by
  rw [Ideal.mem_span_pow_iff_exists_isHomogeneous]
  refine ⟨MvPolynomial.map C q, (show q.IsHomogeneous N from hq).map C, ?_⟩
  rw [eval_map, eval₂_eta]

/-- A single coefficient polynomial works for the whole degree N piece.
The determinant trick is used in the form of Nakayama's lemma for finite
submodules, without assuming a choice of basis. -/
theorem uniform_killer [Fintype σ] {R : Type} [CommRing R] (J : Ideal (MvPolynomial σ R))
    (hJ : letI := gradedAlgebra (σ := σ) (R := R)
      J.IsHomogeneous (homogeneousSubmodule σ R))
    (I : Ideal R) (N : ℕ)
    (hN : Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N ≤
      J ⊔ I.map (algebraMap R (MvPolynomial σ R))) :
    ∃ p : R, p - 1 ∈ I ∧ ∀ i : σ, C p * X i ^ N ∈ J := by
  let _ := gradedAlgebra (σ := σ) (R := R)
  let V := homogeneousSubmodule σ R N
  have le : V ≤ J.restrictScalars R ⊔ I • V := by
    intro q hq
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hN (degree_mem_power N q hq))
    have hb' : b ∈ I • (⊤ : Submodule R (MvPolynomial σ R)) := by
      rw [Ideal.smul_top_eq_map]
      exact hb
    have hbN : homogeneousComponent N b ∈ I • V := by
      refine Submodule.smul_induction_on (p := fun t => homogeneousComponent N t ∈ I • V)
        hb' ?_ ?_
      · intro r hr y _
        rw [map_smul]
        exact Submodule.smul_mem_smul hr (homogeneousComponent_mem N y)
      · intro x y hx hy
        rw [map_add]
        exact Submodule.add_mem _ hx hy
    refine Submodule.mem_sup.mpr ⟨_, homogeneousComponent_mem_of_mem hJ ha N, _, hbN, ?_⟩
    rw [← map_add, hab, homogeneousComponent_eq_self hq]
  obtain ⟨p, hp, kill⟩ :=
    Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      (homogeneousSubmodule_fg σ R N) le_rfl le
  refine ⟨p, hp, fun i => ?_⟩
  have hg : X i ^ N ∈ V := isHomogeneous_X_pow i N
  have hh := kill (Submodule.smul_mem_pointwise_smul _ p _ hg)
  change p • (X i ^ N : MvPolynomial σ R) ∈ J at hh
  rwa [smul_eq_C_mul] at hh


/-- An open set of detecting tuples containing the given good tuple. -/
theorem cone_certificate [Fintype σ] (A : Set (MvPolynomial σ ℂ))
    (hom : ∀ f ∈ A, ∃ e, f.IsHomogeneous e)
    (L₀ : τ × σ → ℂ)
    (good : ∀ z : σ → ℂ, z ≠ 0 → (∀ f ∈ A, eval z f = 0) →
      ∃ j, (∑ i : σ, L₀ (j,i) * z i) ≠ 0) :
    ∃ p : MvPolynomial (τ × σ) ℂ, eval L₀ p = 1 ∧
      ∀ L : τ × σ → ℂ, eval L p ≠ 0 →
        ∀ z : σ → ℂ, z ≠ 0 → (∀ f ∈ A, eval z f = 0) →
          ∃ j, (∑ i : σ, L (j,i) * z i) ≠ 0 := by
  let row := fun j : τ => ∑ i : σ, C (L₀ (j,i)) * X i
  have isolated : ∀ z : σ → ℂ, (∀ f ∈ A ∪ Set.range row, eval z f = 0) → z = 0 := by
    intro z hz
    by_contra hn
    obtain ⟨j,hj⟩ := good z hn (fun f hf => hz f (.inl hf))
    apply hj
    simpa only [row, map_sum, map_mul, eval_C, eval_X] using hz (row j) (.inr (Set.mem_range_self j))
  obtain ⟨N,hN⟩ := power_of_only_zero _ isolated
  let R := MvPolynomial (τ × σ) ℂ
  let _ := gradedAlgebra (σ := σ) (R := R)
  let F : MvPolynomial σ ℂ →+* MvPolynomial σ R := MvPolynomial.map C
  let U := fun j : τ => ∑ i : σ, C (X (j,i) : R) * X i
  let J := Ideal.span (F '' A ∪ Set.range U)
  let I := RingHom.ker (eval L₀)
  let B := I.map (algebraMap R (MvPolynomial σ R))
  have homJ : J.IsHomogeneous (homogeneousSubmodule σ R) := by
    apply Ideal.homogeneous_span
    rintro _ (⟨f,hf,rfl⟩ | ⟨j,rfl⟩)
    · obtain ⟨d,hd⟩ := hom f hf
      exact ⟨d,hd.map C⟩
    · exact ⟨1,IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X _ _)⟩
  have le : Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N ≤ J ⊔ B := by
    have hx : Ideal.map F (Ideal.span (Set.range (X : σ → MvPolynomial σ ℂ)) ^ N) =
        Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N := by
      rw [Ideal.map_pow, Ideal.map_span, ← Set.range_comp]
      simp only [Function.comp_def, F, map_X]
    rw [← hx]
    apply (Ideal.map_mono (f := F) hN).trans
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro f (hf | ⟨j, rfl⟩)
    · exact Ideal.mem_sup_left (Ideal.subset_span (.inl ⟨f,hf,rfl⟩))
    change F (row j) ∈ J ⊔ B
    have ht : U j ∈ J := Ideal.subset_span (.inr (Set.mem_range_self j))
    have hd : F (row j) - U j ∈ B := by
      simp only [row, F, U, map_sum, map_mul, map_C, map_X, ← Finset.sum_sub_distrib]
      apply Ideal.sum_mem
      intro i _
      rw [← sub_mul, ← map_sub]
      apply Ideal.mul_mem_right
      have hker : C (L₀ (j,i)) - X (j,i) ∈ I := by
        rw [show I = RingHom.ker (eval L₀) from rfl, RingHom.mem_ker, map_sub, eval_C, eval_X, sub_self]
      exact Ideal.mem_map_of_mem (algebraMap R (MvPolynomial σ R)) hker
    exact (sub_add_cancel (F (row j)) (U j)) ▸
      (show F (row j) - U j + U j ∈ J ⊔ B from
        add_mem (Ideal.mem_sup_right hd) (Ideal.mem_sup_left ht))
  obtain ⟨p,hp,kill⟩ := uniform_killer J homJ I N le
  change p - 1 ∈ RingHom.ker (eval L₀) at hp
  rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hp
  refine ⟨p,hp,?_⟩
  intro L hLp z hn hz
  by_contra bad
  have bad' : ∀ j, (∑ i : σ, L (j,i) * z i) = 0 := by
    intro j
    by_contra hj
    exact bad ⟨j,hj⟩
  have van : J ≤ RingHom.ker (eval₂Hom (eval L) z) := by
    rw [show J = Ideal.span (F '' A ∪ Set.range U) from rfl, Ideal.span_le]
    rintro _ (⟨f,hf,rfl⟩ | ⟨j,rfl⟩)
    · simp only [SetLike.mem_coe, RingHom.mem_ker, F, eval₂Hom_map_hom]
      have hcomp : (eval L).comp (C : ℂ →+* R) = RingHom.id ℂ :=
        RingHom.ext fun r => eval_C r
      rw [hcomp]
      exact hz f hf
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      simpa only [U, map_sum, map_mul, eval₂Hom_C, eval_X, eval₂Hom_X'] using bad' j
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have h := van (kill i)
  rw [RingHom.mem_ker, map_mul, eval₂Hom_C, map_pow, eval₂Hom_X'] at h
  exact (mul_ne_zero hLp (pow_ne_zero N hi)) h

theorem open_rows {n j : ℕ} {Y : Set (HSpace n)} (hY : SmallSupport n j Y) :
    ∃ p : MvPolynomial (Fin (j+1) × Fin (n+1)) ℂ, p ≠ 0 ∧
      ∀ L : Fin (j+1) × Fin (n+1) → ℂ, eval L p ≠ 0 →
        ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
          ∃ r, (∑ i, L (r,i) * z i) ≠ 0 := by
  obtain ⟨⟨A,hom,hy⟩,M,hM⟩ := hY
  let L : Fin (j+1) × Fin (n+1) → ℂ := fun a => M a.1 a.2
  obtain ⟨p,hp,good⟩ := cone_certificate A hom L
    (fun z hn hz => hM z hn ((hy _).2 ⟨z,hn,rfl,hz⟩))
  refine ⟨p,?_,?_⟩
  · intro he
    rw [he, map_zero] at hp
    exact zero_ne_one hp
  intro T hT z ne hz
  obtain ⟨w,hw,he,hwA⟩ := (hy _).1 hz
  obtain ⟨r,hr⟩ := good T hT w hw hwA
  obtain ⟨a,_,ha⟩ := (projPt_eq_iff hw ne).mp he
  refine ⟨r,fun h => hr ?_⟩
  calc
    _ = a * ∑ i, T (r,i) * z i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ha i]
      ring
    _ = 0 := by rw [h,mul_zero]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3dcaf7b8ad8a30b948d9be5816fad227a16bd8f6/reductions/wp-hodge-conjecture.R3.lean (via LTS Wiki)
-- The common_projection argument of @zxcipo753, now with the certificate above.
lemma union_support {n j : ℕ} {Y Z : Set (HSpace n)}
    (hY : SmallSupport n j Y) (hZ : SmallSupport n j Z) : SmallSupport n j (Y ∪ Z) := by
  obtain ⟨p,hp,yp⟩ := open_rows hY
  obtain ⟨q,hq,zq⟩ := open_rows hZ
  have existsL : ∃ L, eval L (p*q) ≠ 0 := by
    by_contra! he
    apply mul_ne_zero hp hq
    apply MvPolynomial.funext
    intro L
    rw [he L, map_zero]
  obtain ⟨L,hL⟩ := existsL
  rw [map_mul] at hL
  refine ⟨projAlg_union hY.1 hZ.1,fun r i => L (r,i),?_⟩
  rintro z hn (hy | hz)
  · exact yp L (left_ne_zero_of_mul hL) z hn hy
  · exact zq L (right_ne_zero_of_mul hL) z hn hz

end Avoidance

lemma add_cycles {n r : ℕ} {a b : Chain r (HSpace n)} (ha : IsCycle a) (hb : IsCycle b) :
    IsCycle (a+b) := by
  cases r with
  | zero => trivial
  | succ r =>
    change boundary r a = 0 at ha
    change boundary r b = 0 at hb
    change boundary r (a+b) = 0
    rw [map_add, ha, hb, add_zero]

lemma scale_cycle {n r : ℕ} {a : Chain r (HSpace n)} (q : ℚ) (ha : IsCycle a) :
    IsCycle (q • a) := by
  cases r with
  | zero => trivial
  | succ r =>
    change boundary r a = 0 at ha
    change boundary r (q • a) = 0
    rw [map_smul, ha, smul_zero]

lemma scale_in {n r : ℕ} {X : Set (HSpace n)} {a : Chain r (HSpace n)}
    (q : ℚ) (ha : ChainIn X a) : ChainIn X (q • a) := by
  intro s hs
  apply ha
  intro h
  exact hs (by rw [Finsupp.smul_apply, h, smul_zero])

lemma push_boundary {m n r : ℕ} (F : C(HSpace m, HSpace n)) (b : Chain (r+1) (HSpace m)) :
    boundary r (Finsupp.mapDomain (fun s : Simplex (r+1) (HSpace m) => F.comp s) b) =
      Finsupp.mapDomain (fun s : Simplex r (HSpace m) => F.comp s) (boundary r b) := by
  induction b using Finsupp.induction with
  | zero => simp only [Finsupp.mapDomain_zero, map_zero]
  | single_add s q b _ _ ih =>
    rw [Finsupp.mapDomain_add, map_add, ih, map_add, Finsupp.mapDomain_add]
    congr 1
    rw [Finsupp.mapDomain_single, boundary, Finsupp.linearCombination_single,
      boundary, Finsupp.linearCombination_single, Finsupp.mapDomain_smul, Finsupp.mapDomain_finsetSum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Finsupp.mapDomain_single]
    rfl

lemma push_in {m n r : ℕ} {Z : Set (HSpace m)} (F : C(HSpace m, HSpace n))
    {a : Chain r (HSpace m)} (ha : ChainIn Z a) :
    ChainIn (F '' Z) (Finsupp.mapDomain (fun s : Simplex r (HSpace m) => F.comp s) a) := by
  classical
  intro s hs t
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hs))
  exact ⟨u t,ha u (Finsupp.mem_support_iff.mp hu) t,rfl⟩

lemma push_cycle {m n r : ℕ} (F : C(HSpace m, HSpace n))
    {a : Chain r (HSpace m)} (ha : IsCycle a) :
    IsCycle (Finsupp.mapDomain (fun s : Simplex r (HSpace m) => F.comp s) a) := by
  cases r with
  | zero => trivial
  | succ r =>
    change boundary r a = 0 at ha
    change boundary r _ = 0
    rw [push_boundary, ha, Finsupp.mapDomain_zero]

/-- Separation for actual carriers, with all fillings inside X. -/
theorem obstruction_iff {n t j : ℕ} (X : Set (HSpace n)) (c : Chain t (HSpace n)) :
    (¬ ∃ A : Set (HSpace n), A ⊆ X ∧ SmallSupport n j A ∧
      ∃ a : Chain t (HSpace n), ChainIn A a ∧ IsCycle a ∧
        ∃ b : Chain (t+1) (HSpace n), ChainIn X b ∧ boundary t b = c-a) ↔
    ∃ L : Chain t (HSpace n) →ₗ[ℚ] ℚ, L c ≠ 0 ∧
      (∀ b : Chain (t+1) (HSpace n), ChainIn X b → L (boundary t b) = 0) ∧
      ∀ A : Set (HSpace n), A ⊆ X → SmallSupport n j A →
        ∀ a : Chain t (HSpace n), ChainIn A a → IsCycle a → L a = 0 := by
  have emp : SmallSupport n j ∅ := ⟨projAlg_empty n,0,fun _ _ h => h.elim⟩
  constructor
  · intro hn
    let W : Submodule ℚ (Chain t (HSpace n)) :=
      { carrier := {v | ∃ A : Set (HSpace n), A ⊆ X ∧ SmallSupport n j A ∧
            ∃ a : Chain t (HSpace n), ChainIn A a ∧ IsCycle a ∧
              ∃ b : Chain (t+1) (HSpace n), ChainIn X b ∧ boundary t b = v-a}
        zero_mem' := ⟨∅,Set.empty_subset _,emp,0,chainIn_zero' _,isCycle_zero',
          0,chainIn_zero' _,by rw [map_zero,sub_zero]⟩
        add_mem' := by
          rintro v w ⟨A,hA,sA,a,ha,za,b,hb,eb⟩ ⟨B,hB,sB,u,hu,zu,f,hf,ef⟩
          refine ⟨A ∪ B,Set.union_subset hA hB,union_support sA sB,a+u,?_,
            add_cycles za zu,b+f,chainIn_add hb hf,?_⟩
          · exact chainIn_add (chainIn_mono Set.subset_union_left ha)
              (chainIn_mono Set.subset_union_right hu)
          · rw [map_add, eb, ef]
            abel
        smul_mem' := by
          rintro q v ⟨A,hA,sA,a,ha,za,b,hb,eb⟩
          refine ⟨A,hA,sA,q • a,scale_in q ha,scale_cycle q za,q • b,scale_in q hb,?_⟩
          rw [map_smul, eb, smul_sub] }
    have nc : c ∉ W := hn
    obtain ⟨L,ne,hL⟩ := Submodule.exists_le_ker_of_notMem nc
    refine ⟨L,ne,?_,?_⟩
    · intro b hb
      exact hL ⟨∅,Set.empty_subset _,emp,0,chainIn_zero' _,isCycle_zero',
        b,hb,(sub_zero _).symm⟩
    · intro A hA sA a ha za
      exact hL ⟨A,hA,sA,a,ha,za,0,chainIn_zero' _,by rw [map_zero,sub_self]⟩
  · rintro ⟨L,ne,hb,ha⟩ ⟨A,hA,sA,a,h,za,b,hb',e⟩
    have hzero := hb b hb'
    rw [e,map_sub,ha A hA sA a h za,sub_zero] at hzero
    exact ne hzero

lemma push_smooth (g : C(HSpace n, HSpace N)) (sg : ∀ r : ℕ, ContDiff ℝ r g)
    {c : Chain j (HSpace n)} (hc : IsSmoothChain c) :
    IsSmoothChain (Finsupp.mapDomain (fun s : Simplex j (HSpace n) => g.comp s) c) := by
  classical
  intro s hs
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hs))
  obtain ⟨v,sv,ev⟩ := hc u (Finsupp.mem_support_iff.mp hu)
  refine ⟨g ∘ v,fun r => (sg r).comp (sv r),?_⟩
  intro t
  exact congrArg g (ev t)

lemma retract_chain (g : C(HSpace n, HSpace N)) (F : C(HSpace N, HSpace n))
    {K : Set (HSpace n)} (he : ∀ x ∈ K, F (g x) = x)
    {c : Chain j (HSpace n)} (hc : ChainIn K c) :
    Finsupp.mapDomain (fun s : Simplex j (HSpace N) => F.comp s)
      (Finsupp.mapDomain (fun s : Simplex j (HSpace n) => g.comp s) c) = c := by
  rw [← Finsupp.mapDomain_comp]
  refine Eq.trans (Finsupp.mapDomain_congr (g := id) ?_) Finsupp.mapDomain_id
  intro s hs
  apply ContinuousMap.ext
  intro t
  exact he (s t) (hc s (Finsupp.mem_support_iff.mp hs) t)

lemma middle_affine (det : H1) (hk : 2 ≤ k) {X : Set (HSpace n)}
    (hX : SmoothProj n (2*k) X)
    (c : Chain (2*k) (HSpace n)) (hc : ChainIn X c) (sc : IsSmoothChain c)
    (zc : IsCycle c) (pc : ∀ form, OffDiagonalTest X (2*k) k form → period form c = 0)
    (ha : ∃ l : Fin (n+1) → ℂ, ChainIn {x | ∃ z, z ≠ 0 ∧ projPt z = x ∧
      (∑ i, l i * z i) ≠ 0} c) :
    ∃ Y, Y ⊆ X ∧ SmallSupport n k Y ∧ ∃ a : Chain (2*k) (HSpace n),
      ChainIn Y a ∧ IsCycle a ∧ ∃ b, ChainIn X b ∧ boundary (2*k) b = c - a := by
  by_contra h
  obtain ⟨L,ne,closed,zero⟩ := (obstruction_iff X c).mp h
  obtain ⟨Y,sub,sm,a,hA,za,hn⟩ := det n k hk X hX L closed c hc sc zc pc ha ne
  exact hn (zero Y sub sm a hA za)

lemma project_supported {X : Set (HSpace n)} {K : Set (HSpace n)}
    {Z : Set (HSpace N)}
    (g : C(HSpace n, HSpace N)) (F : C(HSpace N, HSpace n))
    (he : ∀ x ∈ K, F (g x) = x) (hm : MapsTo F Z X)
    (hp : ∀ Y, Y ⊆ Z → SmallSupport N k Y → SmallSupport n k (F '' Y))
    {c : Chain j (HSpace n)} (hc : ChainIn K c)
    (hs : ∃ Y, Y ⊆ Z ∧ SmallSupport N k Y ∧ ∃ a : Chain j (HSpace N),
      ChainIn Y a ∧ IsCycle a ∧ ∃ b, ChainIn Z b ∧ boundary j b =
        Finsupp.mapDomain (fun s : Simplex j (HSpace n) => g.comp s) c - a) :
    ∃ Y, Y ⊆ X ∧ SmallSupport n k Y ∧ ∃ a : Chain j (HSpace n),
      ChainIn Y a ∧ IsCycle a ∧ ∃ b, ChainIn X b ∧ boundary j b = c - a := by
  obtain ⟨Y,sub,sm,a,ha,za,b,hb,eq⟩ := hs
  refine ⟨F '' Y,(hm.mono_left sub).image_subset,hp Y sub sm,_,push_in F ha,
    push_cycle F za,Finsupp.mapDomain (fun s : Simplex (j+1) (HSpace N) => F.comp s) b,
    chainIn_mono hm.image_subset (push_in F hb),?_⟩
  rw [push_boundary,eq,Finsupp.mapDomain_sub,retract_chain g F he hc]

lemma smooth_graph (e : Fin (n+1) × Fin (m+1) ≃ Fin (N+1))
    {K : Set (HSpace n)} (hk : IsCompact K)
    (A : Fin (m+1) → Fin (n+1) → ℂ)
    (hu : K ⊆ {x | ∃ z, z ≠ 0 ∧ projPt z = x ∧ (fun a => ∑ i, A a i * z i) ≠ 0}) :
    ∃ g : C(HSpace n, HSpace N), (∀ r : ℕ, ContDiff ℝ r g) ∧
      (∀ x ∈ K, ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x ∧
        let w := fun a => ∑ i, A a i * z i
        w ≠ 0 ∧ projPt (fun j => z (e.symm j).1 * star (w (e.symm j).2)) = g x) := by
  obtain ⟨f,sf,ef⟩ := conjugate_factor A hk hu
  let G : HSpace n → HSpace N := fun x p =>
    x ((e.symm p.1).1,(e.symm p.2).1) * f x ((e.symm p.1).2,(e.symm p.2).2)
  have sg : ContDiff ℝ ∞ G := by
    refine contDiff_pi.mpr (fun p => ContDiff.mul ?_ ?_)
    · fun_prop
    · exact contDiff_pi.mp sf _
  refine ⟨⟨G,sg.continuous⟩,contDiff_infty.mp sg,?_⟩
  intro x hx
  obtain ⟨z,hz,ez,hw,eq⟩ := ef x hx
  refine ⟨z,hz,ez,hw,?_⟩
  change _ = G x
  funext p
  rw [tensor_projector e z (fun a => star (∑ i, A a i * z i)),eq,ez]

/-- Lift off the base of m+1 linear forms. Here m can be zero. -/
lemma graph_lift (det : H1) (segre : H3) (periods : H4)
    (hk : 2 ≤ k) (hd : d+m = 2*k)
    (e : Fin (n+1) × Fin (m+1) ≃ Fin (N+1))
    {X : Set (HSpace n)} (hX : SmoothProj n d X)
    (c : Chain (2*k) (HSpace n)) (hc : ChainIn X c) (sc : IsSmoothChain c)
    (zc : IsCycle c) (pc : ∀ form, OffDiagonalTest X d k form → period form c = 0)
    (A : Fin (m+1) → Fin (n+1) → ℂ)
    (hu : ChainIn {x | ∃ z, z ≠ 0 ∧ projPt z = x ∧ (fun a => ∑ i, A a i * z i) ≠ 0} c) :
    ∃ Y, Y ⊆ X ∧ SmallSupport n k Y ∧ ∃ a : Chain (2*k) (HSpace n),
      ChainIn Y a ∧ IsCycle a ∧ ∃ b, ChainIn X b ∧ boundary (2*k) b = c - a := by
  let Z := {p | ∃ z : Fin (n+1) → ℂ, ∃ w : Fin (m+1) → ℂ,
    z ≠ 0 ∧ w ≠ 0 ∧ projPt z ∈ X ∧
    projPt (fun j => z (e.symm j).1 * w (e.symm j).2) = p}
  let F : C(HSpace N, HSpace n) :=
    ⟨fun p ij => ∑ a, p (e (ij.1,a), e (ij.2,a)),by fun_prop⟩
  obtain ⟨K,hK,sub,hU,hcK⟩ := compact_carrier hc hu
  obtain ⟨g,sg,eg⟩ := smooth_graph e hK A hU
  obtain ⟨hZ,sm⟩ := segre n m N d e X hX
  have hZ' : SmoothProj N (2*k) Z := hd ▸ (show SmoothProj N (d+m) Z from hZ)
  have hF : MapsTo F Z X := by
    rintro _ ⟨z,w,hz,hw,hx,rfl⟩
    exact Eq.mp (congrArg (fun p => p ∈ X) (trace_graph e z hw).symm) hx
  have hret : ∀ x ∈ K, F (g x) = x := by
    intro x hx
    obtain ⟨z,hz,ez,hw,eq⟩ := eg x hx
    rw [← eq]
    exact (trace_graph e z (w := fun a => star (∑ i, A a i * z i))
      (star_ne_zero.mpr hw)).trans ez
  have hg : MapsTo g K Z := by
    intro x hx
    obtain ⟨z,hz,ez,hw,eq⟩ := eg x hx
    exact ⟨z,fun a => star (∑ i, A a i * z i),hz,star_ne_zero.mpr hw,
      ez.symm ▸ sub hx,eq⟩
  apply project_supported g F hret hF (sm k) hcK
  refine middle_affine det hk hZ' _ (chainIn_mono hg.image_subset (push_in g hcK))
    (push_smooth g sg sc) (push_cycle g zc) ?_ ?_
  · intro form hf
    obtain ⟨eta,he,hp⟩ := periods n m N d k hk hd e X hX K sub A g sg eg form hf
    exact (hp c hcK sc zc).trans (pc eta he)
  · refine ⟨fun p => A (e.symm p).2 (e.symm p).1,chainIn_mono ?_ (push_in g hcK)⟩
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz,ez,hw,eq⟩ := eg x hx
    exact ⟨_,tensor_nonzero e hz (w := fun a => star (∑ i, A a i * z i))
      (star_ne_zero.mpr hw),eq,graph_chart e A z hw⟩

/-- A descending geometric induction. The graph step itself makes no
recursive call at the higher product dimension. -/
lemma descend (det : H1) (split : H2) (segre : H3) (periods : H4)
    (n d k : ℕ) (hk : 2 ≤ k) :
    k ≤ d → ∀ X : Set (HSpace n), SmoothProj n d X →
    ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ form, OffDiagonalTest X d k form → period form c = 0) →
    ∃ Y, Y ⊆ X ∧ SmallSupport n k Y ∧ ∃ a : Chain (2*k) (HSpace n),
      ChainIn Y a ∧ IsCycle a ∧ ∃ b, ChainIn X b ∧ boundary (2*k) b = c - a := by
  induction d with
  | zero =>
    intro hd
    omega
  | succ d ih =>
    intro hd X hX c hc sc zc pc
    rcases eq_or_lt_of_le hd with he|lt
    · subst k
      exact hodge_top n (d+1) X hX c hc zc
    obtain ⟨Y,subY,hY,v,u,hv,sv,zv,pv,hu,su,zu,pu,res,b,hb,eb⟩ :=
      split n (d+1) k hk lt X hX c hc sc zc pc
    obtain ⟨V,subV,smV,w,hw,zw,r,hr,er⟩ := ih (by omega) Y hY v hv sv zv pv
    have remnant : ∃ T, T ⊆ X ∧ SmallSupport n k T ∧ ∃ a : Chain (2*k) (HSpace n),
        ChainIn T a ∧ IsCycle a ∧ ∃ f, ChainIn X f ∧ boundary (2*k) f = u - a := by
      rcases res with he|⟨m,hm,A,ha⟩
      · exact ⟨V,subV.trans subY,smV,0,chainIn_zero' _,isCycle_zero',
          0,chainIn_zero' _,by rw [he,map_zero,sub_zero]⟩
      · let e : Fin (n+1) × Fin (m+1) ≃ Fin (n*(m+1)+m+1) :=
          finProdFinEquiv.trans (finCongr (by ring))
        exact graph_lift det segre periods hk hm e hX u hu su zu pu A ha
    obtain ⟨T,subT,smT,a,ha,za,f,hf,ef⟩ := remnant
    refine ⟨V ∪ T,union_subset (subV.trans subY) subT,union_support smV smT,
      w+a,chainIn_add (chainIn_mono subset_union_left hw) (chainIn_mono subset_union_right ha),
      add_cycles zw za,b+r+f,chainIn_add (chainIn_add hb (chainIn_mono subY hr)) hf,?_⟩
    rw [map_add,map_add,eb,er,ef]
    abel

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R1.H3 := by
  intro det split segre periods n d X hX k hk hd
  exact descend det split segre periods n d k hk (by omega) X hX

end OMA.R_wp_hodge_conjecture_R1_H3_R2
