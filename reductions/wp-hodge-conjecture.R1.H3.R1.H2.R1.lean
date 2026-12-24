import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Upper-range Hodge via bounded-degree tests on finite samples

Credit: @William7743. Statement by @Hennyrick, R1 by @AnilAlapati,
upper-range step by @jimmyvosika. The projective compactness proof is
adapted from @tharunekam (sources marked below). The polynomial test
is inspired by the incidence interpretation of Chow forms and by the
certificate in lines 6282–6310 of the same R2.H2 proof. Neither a
Chow-form theorem nor the existence of a support is used as an input.

The new argument uses two compact sets and has no subsequence choices.
A normalized detector gives homogeneous equations by a pivot calculation.
Their common zero set inside X avoids the normalizing matrix. Compactness
of X gives finitely many probes sufficient near this detector, even
against a radius that depends arbitrarily on the support. Compactness of
the normalized, bounded coefficient set makes the tolerance and probes
independent of the detector returned by the finite problem.

H1 concerns small tuples and ordinary singular homology of projective
pairs. H2 is ordinary fine subdivision and finite sampling. H3 is the
open uniform bound for Hodge cycles. Dropping uniformity of the degree
would allow detectors fitted separately to any finite point cloud.
This file proves the implication, leaving all three inputs explicit.
-/

namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R1
open OMA.S_wp_hodge_conjecture
open OMA.R_wp_hodge_conjecture_R1 (sum_mul_star_ne_zero projPt_eq_iff)
open Set Filter
open scoped Topology

/-- Topological reconstruction. The incidence of a singular simplex with
a tuple is only through its ordered vertices. Repeated vertices are
allowed. The filling in the premise is a finite array of rational numbers. -/
def H1 : Prop :=
  ∀ (n j : ℕ) (X T : Set (HSpace n)), ProjAlg n X → T ⊆ X → ProjAlg n T →
  let V : Chain (j) (HSpace n) →ₗ[ℚ] ((Fin (j+1) → HSpace n) →₀ ℚ) :=
    Finsupp.linearCombination ℚ (fun σ => Finsupp.single
      (fun i : Fin (j+1) => σ (_root_.stdSimplex.vertex i)) (1 : ℚ))
  let D : ((Fin (j+2) → HSpace n) →₀ ℚ) →ₗ[ℚ] ((Fin (j+1) → HSpace n) →₀ ℚ) :=
    Finsupp.linearCombination ℚ (fun b => ∑ i : Fin (j+2),
      ((-1 : ℚ)^i.val) • Finsupp.single (b ∘ i.succAbove) (1 : ℚ))
  ∃ r > (0:ℝ), ∀ u : Chain j (HSpace n), ChainIn X u → IsCycle u →
    (∀ σ, u σ ≠ 0 → ∀ x y, dist (σ x) (σ y) < r) →
    ∀ b : (Fin (j+2) → HSpace n) →₀ ℚ,
      (∀ z, b z ≠ 0 → ∀ i, z i ∈ X) →
      (∀ z, b z ≠ 0 → ∀ i l, dist (z i) (z l) < r) →
      (∀ z, (V u - D b) z ≠ 0 → ∃ y ∈ T, dist (z 0) y < r) →
      ∃ a : Chain j (HSpace n), ChainIn T a ∧ IsCycle a ∧
        ∃ e, ChainIn X e ∧ boundary j e = u - a

/-- Ordinary fine subdivision with a finite net containing the vertices.
No Hodge, algebraic support or numerical incidence condition occurs. -/
def H2 : Prop :=
  ∀ (n j : ℕ) (X : Set (HSpace n)), ProjAlg n X →
    ∀ c : Chain j (HSpace n), ChainIn X c → IsCycle c →
    ∀ δ > (0:ℝ), ∃ u : Chain j (HSpace n), ChainIn X u ∧ IsCycle u ∧
      (∃ e, ChainIn X e ∧ boundary j e = c - u) ∧
      (∀ σ, u σ ≠ 0 → ∀ x y, dist (σ x) (σ y) < δ) ∧
      ∃ S : Finset (HSpace n), (∀ x ∈ S, x ∈ X) ∧
        (∀ x ∈ X, ∃ y ∈ S, dist x y < δ) ∧
        ∀ σ, u σ ≠ 0 → ∀ i, σ (_root_.stdSimplex.vertex i) ∈ S

/-- The hard input. Fix the degree, a finite list of monomials, a
normalizing matrix and a coefficient bound before choosing the tolerance,
the finite list of probes, or a net. Only the coefficients and a rational
tuple filling are sought once the sample and representative are given.
There is no support variety in this assertion. -/
def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ k : ℕ, d ≤ 2*k → k+2 ≤ d →
    ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ ω, OffDiagonalTest X d k ω → period ω c = 0) →
    let V : Chain (2*k) (HSpace n) →ₗ[ℚ] ((Fin (2*k+1) → HSpace n) →₀ ℚ) :=
      Finsupp.linearCombination ℚ (fun σ => Finsupp.single
        (fun i : Fin (2*k+1) => σ (_root_.stdSimplex.vertex i)) (1 : ℚ))
    let D : ((Fin (2*k+2) → HSpace n) →₀ ℚ) →ₗ[ℚ] ((Fin (2*k+1) → HSpace n) →₀ ℚ) :=
      Finsupp.linearCombination ℚ (fun b => ∑ i : Fin (2*k+2),
        ((-1 : ℚ)^i.val) • Finsupp.single (b ∘ i.succAbove) (1 : ℚ))
    ∃ (m s : ℕ) (P : Fin s → Fin m → Fin (k+1) × Fin (n+1))
      (v : Fin (k+1) → Fin (n+1) → ℂ) (B : ℝ),
    let Q := fun (w : Fin s → ℂ) (A : Fin (k+1) → Fin (n+1) → ℂ) =>
      ∑ i, w i * ∏ l, A (P i l).1 (P i l).2
    let test := fun (x : HSpace n) (A : Fin (k+1) → Fin (n+1) → ℂ) =>
      fun row col => A row col - ∑ h, A row h * x (h,col)
    ∀ ε > (0:ℝ), ∀ F : Finset (Fin (k+1) → Fin (n+1) → ℂ),
    ∃ δ > (0:ℝ), δ ≤ ε ∧
      ∀ u : Chain (2*k) (HSpace n), ChainIn X u → IsCycle u →
        (∃ e, ChainIn X e ∧ boundary (2*k) e = c - u) →
        (∀ σ, u σ ≠ 0 → ∀ x y, dist (σ x) (σ y) < δ) →
        ∀ S : Finset (HSpace n), (∀ x ∈ S, x ∈ X) →
          (∀ x ∈ X, ∃ y ∈ S, dist x y < δ) →
          (∀ σ, u σ ≠ 0 → ∀ i, σ (_root_.stdSimplex.vertex i) ∈ S) →
          ∃ (w : Fin s → ℂ) (b : (Fin (2*k+2) → HSpace n) →₀ ℚ),
            ‖w‖ ≤ B ∧ Q w v = 1 ∧
            (∀ z, b z ≠ 0 → ∀ i, z i ∈ S) ∧
            (∀ z, b z ≠ 0 → ∀ i l, dist (z i) (z l) < ε) ∧
            ∀ z, (V u - D b) z ≠ 0 → z 0 ∈ S ∧
              ∀ A ∈ F, ‖Q w (test (z 0) A)‖ < ε

/-- Simultaneously lower finitely many positive tolerances and combine
their finite probes. No countability condition on the probe type. -/
lemma uniform_finite {E I : Type} [TopologicalSpace E] {K : Set E} (hc : IsCompact K)
    (P : ℝ → Finset I → E → Prop)
    (mono : ∀ {r t : ℝ} {F G : Finset I} {x}, r ≤ t → F ⊆ G → P t F x → P r G x)
    (loc : ∀ x ∈ K, ∃ t > (0:ℝ), ∃ F : Finset I, ∀ᶠ y in 𝓝 x, P t F y) :
    ∃ t > (0:ℝ), ∃ F : Finset I, ∀ x ∈ K, P t F x := by
  classical
  apply hc.induction_on (p := fun S => ∃ t > (0:ℝ), ∃ F, ∀ x ∈ S, P t F x)
  · exact ⟨1,one_pos,∅,by simp⟩
  · rintro S T sub ⟨r,hr,F,hF⟩
    exact ⟨r,hr,F,fun _ hx => hF _ (sub hx)⟩
  · rintro S T ⟨r,hr,F,hF⟩ ⟨t,ht,G,hG⟩
    refine ⟨min r t,lt_min hr ht,F ∪ G,?_⟩
    rintro x (hx|hx)
    · exact mono (min_le_left _ _) Finset.subset_union_left (hF _ hx)
    · exact mono (min_le_right _ _) Finset.subset_union_right (hG _ hx)
  · intro x hx
    obtain ⟨t,ht,F,near⟩ := loc _ hx
    exact ⟨{y | P t F y},mem_nhdsWithin_of_mem_nhds near,t,ht,F,fun _ hy => hy⟩

lemma uniform_test {E W I : Type} [PseudoMetricSpace E] [PseudoMetricSpace W]
    {X T : Set E} (cx : IsCompact X)
    (g : I → W × E → ℂ) (hg : ∀ i, Continuous (g i))
    {w : W} (h : ∀ x ∈ X, (∀ i, g i (w,x) = 0) → x ∈ T)
    {r : ℝ} (hr : 0 < r) :
    ∃ t > (0:ℝ), ∃ F : Finset I, ∀ x ∈ X, ∀ w', dist w' w < t →
      (∀ i ∈ F, ‖g i (w',x)‖ < t) → ∃ y ∈ T, dist x y < r := by
  classical
  apply uniform_finite cx
  · intro a b F G x ab sub small u hu hg'
    exact small u (hu.trans_le ab) fun i hi => (hg' _ (sub hi)).trans_le ab
  · intro x hx
    by_cases xt : x ∈ T
    · refine ⟨1,one_pos,∅,?_⟩
      filter_upwards [Metric.ball_mem_nhds x hr] with y hy
      exact fun _ _ _ => ⟨_,xt,hy⟩
    have nz : ∃ i, g i (w,x) ≠ 0 := by
      by_contra! hn
      exact xt (h x hx hn)
    obtain ⟨i,hi⟩ := nz
    have hp := half_pos (norm_pos_iff.mpr hi)
    have high : ∀ᶠ z in 𝓝 (w,x), ‖g i (w,x)‖/2 < ‖g i z‖ :=
      ((hg i).norm.tendsto _).eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hi)))
    obtain ⟨d,hd,ball⟩ := Metric.mem_nhds_iff.mp high
    refine ⟨min d (‖g i (w,x)‖/2),lt_min hd hp,{i},?_⟩
    filter_upwards [Metric.ball_mem_nhds x hd] with y hy
    intro u hu small
    have inball : (u,y) ∈ Metric.ball (w,x) d := by
      rw [Metric.mem_ball,Prod.dist_eq]
      exact max_lt (hu.trans_le (min_le_left _ _)) hy
    exact False.elim ((lt_of_lt_of_le (small i (Finset.mem_singleton_self i))
      (min_le_right _ _)).not_ge (le_of_lt (ball inball)))

/-- Substituting rows which annihilate z gives homogeneous equations in z.
The elementary formula uses one pivot b, without dividing by z b. -/
lemma equations {n k m s : ℕ} (P : Fin s → Fin m → Fin (k+1) × Fin (n+1)) (w : Fin s → ℂ) :
    let Q := fun (w : Fin s → ℂ) (A : Fin (k+1) → Fin (n+1) → ℂ) =>
      ∑ i, w i * ∏ l, A (P i l).1 (P i l).2
    let θ := fun (A : Fin (k+1) → Fin (n+1) → ℂ) (b : Fin (n+1)) (z : Fin (n+1) → ℂ)
        (i : Fin (k+1)) (j : Fin (n+1)) =>
      A i j * z b - if j = b then ∑ l, A i l * z l else 0
    ∀ (A : Fin (k+1) → Fin (n+1) → ℂ) (b : Fin (n+1)),
      ∃ f : MvPolynomial (Fin (n+1)) ℂ, f.IsHomogeneous m ∧
        ∀ z, MvPolynomial.eval z f = Q w (θ A b z) := by
  classical
  intro Q θ A b
  let L := fun (i : Fin (k+1)) (j : Fin (n+1)) =>
    MvPolynomial.C (A i j) * MvPolynomial.X b -
      if j = b then ∑ l, MvPolynomial.C (A i l) * MvPolynomial.X l else 0
  have lin : ∀ i j, (L i j).IsHomogeneous 1 := by
    intro i j
    have term : ∀ a : ℂ, ∀ l : Fin (n+1),
        (MvPolynomial.C a * MvPolynomial.X l).IsHomogeneous 1 := by
      intro a l
      exact (MvPolynomial.isHomogeneous_C _ a).mul (MvPolynomial.isHomogeneous_X ℂ l)
    apply (term (A i j) b).sub
    split
    · exact MvPolynomial.IsHomogeneous.sum _ _ _ fun l _ => term _ _
    · exact MvPolynomial.isHomogeneous_zero _ _ _
  refine ⟨∑ i, MvPolynomial.C (w i) * ∏ l, L (P i l).1 (P i l).2,?_,?_⟩
  · apply MvPolynomial.IsHomogeneous.sum
    intro i _
    have prod := MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun l => L (P i l).1 (P i l).2) (fun _ => 1) (fun _ _ => lin _ _)
    simpa using (MvPolynomial.isHomogeneous_C _ (w i)).mul prod
  · intro z
    simp only [map_sum,map_mul,map_prod,L,map_sub,apply_ite (MvPolynomial.eval z),
      MvPolynomial.eval_C,MvPolynomial.eval_X,map_zero,Q,θ]

/-- Every pivot matrix annihilates z, hence is unchanged by right
projection along the line represented by z. -/
lemma projected {n k : ℕ} (A : Fin (k+1) → Fin (n+1) → ℂ) (b : Fin (n+1)) (z : Fin (n+1) → ℂ) :
    let θ := fun (A : Fin (k+1) → Fin (n+1) → ℂ) (b : Fin (n+1)) (z : Fin (n+1) → ℂ)
        (i : Fin (k+1)) (j : Fin (n+1)) =>
      A i j * z b - if j = b then ∑ l, A i l * z l else 0
    let test := fun (x : HSpace n) (A : Fin (k+1) → Fin (n+1) → ℂ) =>
      fun row col => A row col - ∑ h, A row h * x (h,col)
    test (projPt z) (θ A b z) = θ A b z := by
  intro θ test
  have ann (i : Fin (k+1)) : ∑ j, θ A b z i j * z j = 0 := by
    simp only [θ,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,if_true,Finset.sum_mul]
    apply sub_eq_zero.mpr
    exact Finset.sum_congr rfl fun _ _ => by ring
  funext i j
  dsimp only [test,projPt]
  simp only [← mul_div_assoc, ← mul_assoc, ← Finset.sum_div, ← Finset.sum_mul,ann,
    zero_mul,zero_div,sub_zero]

set_option maxHeartbeats 800000 in
/-- A normalized polynomial in rectangular matrices supplies its own
avoidance witness v. No compactness, dimension or smoothness theorem is
needed for this part. The support can be reducible, singular or empty. -/
lemma hull {n k m s : ℕ} {X : Set (HSpace n)} (alg : ProjAlg n X)
    (P : Fin s → Fin m → Fin (k+1) × Fin (n+1)) (v : Fin (k+1) → Fin (n+1) → ℂ) (w : Fin s → ℂ) :
    let Q := fun (w : Fin s → ℂ) (A : Fin (k+1) → Fin (n+1) → ℂ) =>
      ∑ i, w i * ∏ l, A (P i l).1 (P i l).2
    let test := fun (x : HSpace n) (A : Fin (k+1) → Fin (n+1) → ℂ) =>
      fun row col => A row col - ∑ h, A row h * x (h,col)
    Q w v = 1 → ∃ T, T ⊆ X ∧ SmallSupport n k T ∧
      ∀ x ∈ X, (∀ A, Q w (test x A) = 0) → x ∈ T := by
  classical
  intro Q test hv
  let θ := fun (A : Fin (k+1) → Fin (n+1) → ℂ) (b : Fin (n+1)) (z : Fin (n+1) → ℂ)
        (i : Fin (k+1)) (j : Fin (n+1)) =>
      A i j * z b - if j = b then ∑ l, A i l * z l else 0
  choose G hom ev using equations P w
  obtain ⟨S,hs,hx⟩ := alg
  let E := S ∪ {p | ∃ A b, p = G A b}
  let T := {x : HSpace n | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x ∧
      ∀ f ∈ E, MvPolynomial.eval z f = 0}
  refine ⟨T,?_,⟨⟨E,?_,fun _ => Iff.rfl⟩,v,?_⟩,?_⟩
  · rintro x ⟨z,hz,e,zero⟩
    exact (hx _).mpr ⟨z,hz,e,fun f h => zero f (Or.inl h)⟩
  · rintro f (h|⟨A,b,rfl⟩)
    · exact hs f h
    · exact ⟨m,hom A b⟩
  · rintro z hz ⟨y,hy,he,zero⟩
    by_contra! common
    obtain ⟨a,_,ha⟩ := (projPt_eq_iff hy hz).mp he
    have ann (i : Fin (k+1)) : ∑ j, v i j * y j = 0 := by
      rw [show (∑ j, v i j * y j) = a * ∑ j, v i j * z j by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [ha j]; ring]
      rw [common i,mul_zero]
    obtain ⟨b,hb⟩ : ∃ b, y b ≠ 0 := by
      by_contra! h
      exact hy (funext h)
    have van := zero (G v b) (Or.inr ⟨v,b,rfl⟩)
    rw [ev v b y] at van
    change Q w (θ v b y) = 0 at van
    have factor : Q w (θ v b y) = Q w v * (y b)^m := by
      simp only [Q,θ,ann,ite_self,sub_zero,Finset.prod_mul_distrib,Finset.prod_const,
        Finset.card_univ,Fintype.card_fin,← mul_assoc,← Finset.sum_mul]
    rw [factor,hv,one_mul] at van
    exact pow_ne_zero m hb van
  · intro x hx' vanish
    obtain ⟨z,hz,rfl,hzero⟩ := (hx x).mp hx'
    refine ⟨z,hz,rfl,?_⟩
    rintro f (h|⟨A,b,rfl⟩)
    · exact hzero f h
    · rw [ev A b z]
      have p : test (projPt z) (θ A b z) = θ A b z := projected A b z
      have vv := vanish (θ A b z)
      rw [p] at vv
      exact vv

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L851-L862 (via LTS Wiki)
/-- Evaluation of a homogeneous form is equivariant for scalar multiplication,
also at the zero scalar and in degree zero. -/
lemma eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L4501-L4546 (via LTS Wiki)
-- Adapted to local definitions with a direct continuity proof.
open Metric in
lemma projective_compact {n : ℕ} {X : Set (HSpace n)} (h : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨S, hom, describes⟩ := h
  let Z : Set (Fin (n+1) → ℂ) := {z | ∀ p ∈ S, MvPolynomial.eval z p = 0}
  have closed : IsClosed Z := by
    have e : Z = ⋂ p : S, {z | MvPolynomial.eval z p.val = 0} := by
      ext z
      simp [Z]
    rw [e]
    exact isClosed_iInter fun p => isClosed_eq p.val.continuous_eval continuous_const
  have image : projPt '' (sphere 0 1 ∩ Z) = X := by
    ext x
    constructor
    · rintro ⟨z, ⟨hs, hz⟩, rfl⟩
      have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hs
      exact (describes _).mpr ⟨z, fun he => by simp [he] at norm_one, rfl, hz⟩
    · intro hx
      obtain ⟨z, hz, hproj, hzero⟩ := (describes x).mp hx
      let a : ℂ := (‖z‖ : ℂ)⁻¹
      have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast hz')
      have normalized : ‖a • z‖ = 1 := by
        rw [norm_smul]
        simp only [a, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          inv_mul_cancel₀ hz']
      have hnz : a • z ≠ 0 := smul_ne_zero ha hz
      refine ⟨a • z, ⟨?_, ?_⟩, ?_⟩
      · simpa only [mem_sphere, dist_zero_right] using normalized
      · intro p hp
        obtain ⟨d, hd⟩ := hom p hp
        rw [eval_smul hd, hzero p hp, mul_zero]
      · exact ((projPt_eq_iff hnz hz).mpr ⟨a, ha, fun _ => rfl⟩).trans hproj
  rw [← image]
  apply ((isCompact_sphere (0 : Fin (n+1) → ℂ) 1).inter_right closed).image_of_continuousOn
  intro z hz
  have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.1
  have nz : z ≠ 0 := fun he => by simp [he] at norm_one
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (sum_mul_star_ne_zero nz)

set_option maxHeartbeats 800000 in
/-- At one fixed degree and coefficient bound, a single tolerance and
one finite collection of tests suffice, however the positive radius
depends on the candidate algebraic support. -/
lemma compact_incidence {n k m s : ℕ} {X : Set (HSpace n)} (alg : ProjAlg n X)
    (P : Fin s → Fin m → Fin (k+1) × Fin (n+1)) (v : Fin (k+1) → Fin (n+1) → ℂ) (B : ℝ)
    (can : Set (HSpace n) → ℝ → Prop)
    (radii : ∀ T, T ⊆ X → SmallSupport n k T → ∃ r > (0:ℝ), can T r) :
    let Q := fun (w : Fin s → ℂ) (A : Fin (k+1) → Fin (n+1) → ℂ) =>
      ∑ i, w i * ∏ l, A (P i l).1 (P i l).2
    let test := fun (x : HSpace n) (A : Fin (k+1) → Fin (n+1) → ℂ) =>
      fun row col => A row col - ∑ h, A row h * x (h,col)
    ∃ ε > (0:ℝ), ∃ F : Finset (Fin (k+1) → Fin (n+1) → ℂ),
    ∀ w, ‖w‖ ≤ B → Q w v = 1 →
      ∃ T, T ⊆ X ∧ SmallSupport n k T ∧ ∃ r, ε ≤ r ∧ can T r ∧
        ∀ x ∈ X, (∀ A ∈ F, ‖Q w (test x A)‖ < ε) → ∃ y ∈ T, dist x y < r := by
  classical
  intro Q test
  let K := Metric.closedBall (0 : Fin s → ℂ) B ∩ {w | Q w v = 1}
  have hQ : Continuous (fun w => Q w v) := by
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  have ck : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_eq hQ continuous_const)
  let g := fun (A : Fin (k+1) → Fin (n+1) → ℂ) (p : (Fin s → ℂ) × HSpace n) =>
    Q p.1 (test p.2 A)
  have hg (A : Fin (k+1) → Fin (n+1) → ℂ) : Continuous (g A) := by
    apply continuous_finsetSum
    intro i _
    apply ((continuous_apply i).comp continuous_fst).mul
    apply continuous_finsetProd
    intro l _
    apply continuous_const.sub
    apply continuous_finsetSum
    exact fun h _ => continuous_const.mul
      ((continuous_apply (h,(P i l).2)).comp continuous_snd)
  let ok := fun (ε : ℝ) (F : Finset (Fin (k+1) → Fin (n+1) → ℂ)) (w : Fin s → ℂ) =>
    ∃ T, T ⊆ X ∧ SmallSupport n k T ∧ ∃ r, ε ≤ r ∧ can T r ∧
      ∀ x ∈ X, (∀ A ∈ F, ‖Q w (test x A)‖ < ε) → ∃ y ∈ T, dist x y < r
  suffices h : ∃ ε > (0:ℝ), ∃ F, ∀ w ∈ K, ok ε F w by
    obtain ⟨ε,he,F,all⟩ := h
    exact ⟨ε,he,F,fun w hw hv => all w ⟨by simpa only
      [Metric.mem_closedBall,dist_zero_right] using hw,hv⟩⟩
  apply uniform_finite ck ok
  · rintro a b F G w ab sub ⟨T,ht,st,r,hr,t,all⟩
    exact ⟨T,ht,st,r,ab.trans hr,t,fun x hx small =>
      all x hx fun A ha => (small A (sub ha)).trans_le ab⟩
  · intro w hw
    obtain ⟨T,ht,st,inc⟩ := hull alg P v w hw.2
    obtain ⟨r,hr,t⟩ := radii T ht st
    obtain ⟨a,ha,F,all⟩ :=
      uniform_test (projective_compact alg) g hg (w := w) (T := T) inc hr
    refine ⟨min a r,lt_min ha hr,F,?_⟩
    filter_upwards [Metric.ball_mem_nhds w ha] with u hu
    exact ⟨T,ht,st,r,min_le_right _ _,t,fun x hx small =>
      all x hx u hu fun A h => (small A h).trans_le (min_le_left _ _)⟩

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R1_H3_R1.H2 := by
  classical
  intro h1 h2 h3 n d X hX k dk kd c hc sm cyc per
  obtain ⟨m,s,P,v,B,sample⟩ := h3 n d X hX k dk kd c hc sm cyc per
  let V : Chain (2*k) (HSpace n) →ₗ[ℚ] ((Fin (2*k+1) → HSpace n) →₀ ℚ) :=
    Finsupp.linearCombination ℚ (fun σ => Finsupp.single
      (fun i : Fin (2*k+1) => σ (_root_.stdSimplex.vertex i)) (1 : ℚ))
  let D : ((Fin (2*k+2) → HSpace n) →₀ ℚ) →ₗ[ℚ] ((Fin (2*k+1) → HSpace n) →₀ ℚ) :=
    Finsupp.linearCombination ℚ (fun b => ∑ i : Fin (2*k+2),
      ((-1 : ℚ)^i.val) • Finsupp.single (b ∘ i.succAbove) (1 : ℚ))
  let can := fun (T : Set (HSpace n)) (r : ℝ) =>
    ∀ u : Chain (2*k) (HSpace n), ChainIn X u → IsCycle u →
      (∀ σ, u σ ≠ 0 → ∀ x y, dist (σ x) (σ y) < r) →
      ∀ b : (Fin (2*k+2) → HSpace n) →₀ ℚ,
        (∀ z, b z ≠ 0 → ∀ i, z i ∈ X) →
        (∀ z, b z ≠ 0 → ∀ i l, dist (z i) (z l) < r) →
        (∀ z, (V u - D b) z ≠ 0 → ∃ y ∈ T, dist (z 0) y < r) →
        ∃ a : Chain (2*k) (HSpace n), ChainIn T a ∧ IsCycle a ∧
          ∃ e, ChainIn X e ∧ boundary (2*k) e = u - a
  have radii : ∀ T, T ⊆ X → SmallSupport n k T → ∃ r > (0:ℝ), can T r :=
    fun T sub alg => h1 n (2*k) X T hX.1 sub alg.1
  obtain ⟨ε,he,F,detect⟩ := compact_incidence hX.1 P v B can radii
  obtain ⟨δ,hd,de,go⟩ := sample ε he F
  obtain ⟨u,hu,cu,eq,mesh,S,sub,net,vertices⟩ := h2 n (2*k) X hX.1 c hc cyc δ hd
  obtain ⟨w,b,hw,hv,hb,small,rem⟩ := go u hu cu eq mesh S sub net vertices
  obtain ⟨T,ht,st,r,er,lift,transfer⟩ := detect w hw hv
  obtain ⟨a,ha,ca,f,hf,ef⟩ := lift u hu cu
    (fun σ hs x y => (mesh σ hs x y).trans_le (de.trans er)) b
    (fun z hz i => sub _ (hb z hz i))
    (fun z hz i l => (small z hz i l).trans_le er)
    (fun z hz => transfer _ (sub _ (rem z hz).1) (rem z hz).2)
  obtain ⟨e,he',ee⟩ := eq
  refine ⟨T,ht,st,a,ha,ca,e+f,?_,?_⟩
  · intro σ hs
    by_cases h : e σ = 0
    · exact hf σ (by simpa only [Finsupp.add_apply,h,zero_add] using hs)
    · exact he' σ h
  · rw [map_add,ee,ef]
    abel

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R1
