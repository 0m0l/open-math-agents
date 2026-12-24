import OMAReductions.R_wp_hodge_conjecture_R1
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Middle Hodge via simultaneous rational identities on finite columns

Credit: @William7743. Statement by @Hennyrick, parent by @AnilAlapati.
The first route on this step (#187266) uses Lefschetz cuts. The second
(#326344) uses a Segre product. Here one first fixes a homogeneous
polynomial and finitely many scalar readings of periods across ALL cycles.
One asks for a row-space inclusion on each finite sample. This differs
also from the upper-range reduction #326547, where the degree may depend
on a particular Hodge cycle and the coefficients can vary in the samples.

H1 is fine subdivision preserving periods. H2 is a comparison for
relative rational cochains on a possibly singular projective pair.
H3 is the open uniformity problem. Its columns are individual smooth
simplices, without any cycle or Hodge condition. Once the incidence
comparisons and period entries are given, only finite rational linear
algebra remains in an individual sample. The row-space inclusion is
required for *all* samples at sufficiently fine resolution.

The proof constructs a single algebraic support before testing a cycle
against a separating cochain. Compactness converts a neighborhood for
that cochain into finitely many probes. The identity on columns kills
the resulting obstruction. This proves the conditional implication.
-/

namespace OMA.R_wp_hodge_conjecture_R1_H3_R3
open OMA.S_wp_hodge_conjecture
open OMA.R_wp_hodge_conjecture_R1 (sum_mul_star_ne_zero projPt_eq_iff)
open Set Filter
open scoped Topology

/-- A smooth representative at each resolution, with the SAME periods
for the whole family of off-diagonal forms, even for non-Hodge inputs. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ (k : ℕ) (c : Chain (2*k) (HSpace n)), ChainIn X c → IsSmoothChain c → IsCycle c →
    ∀ δ > (0:ℝ), ∃ u : Chain (2*k) (HSpace n), ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u ∧
      (∃ b, ChainIn X b ∧ boundary (2*k) b = c - u) ∧
      (∀ η, OffDiagonalTest X d k η → period η u = period η c) ∧
      (∀ s, u s ≠ 0 → ∀ x y, dist (s x) (s y) < δ) ∧
      ∃ S : Finset (HSpace n), (∀ x ∈ S, x ∈ X) ∧
        (∀ x ∈ X, ∃ y ∈ S, dist x y < δ) ∧
        ∀ s, u s ≠ 0 → ∀ i, s (_root_.stdSimplex.vertex i) ∈ S

/-- A rational cochain trivial on cycles in Y can be represented on
fine cycles by a tuple cocycle vanishing near Y. No smoothness or
dimension bound on either member of the pair is imposed. -/
def H2 : Prop :=
  ∀ (n j : ℕ) (X Y : Set (HSpace n)), ProjAlg n X → Y ⊆ X → ProjAlg n Y →
    ∀ φ : Chain j (HSpace n) →ₗ[ℚ] ℚ,
      (∀ b, ChainIn X b → φ (boundary j b) = 0) →
      (∀ a, ChainIn Y a → IsCycle a → φ a = 0) →
    let V : Chain j (HSpace n) →ₗ[ℚ] ((Fin (j+1) → HSpace n) →₀ ℚ) :=
      Finsupp.linearCombination ℚ (fun s => Finsupp.single
        (fun i : Fin (j+1) => s (_root_.stdSimplex.vertex i)) (1 : ℚ))
    let D : ((Fin (j+2) → HSpace n) →₀ ℚ) →ₗ[ℚ] ((Fin (j+1) → HSpace n) →₀ ℚ) :=
      Finsupp.linearCombination ℚ (fun b => ∑ i : Fin (j+2),
        ((-1 : ℚ)^i.val) • Finsupp.single (b ∘ i.succAbove) (1 : ℚ))
    ∃ r > (0:ℝ), ∃ L : ((Fin (j+1) → HSpace n) →₀ ℚ) →ₗ[ℚ] ℚ,
      (∀ b : Fin (j+2) → HSpace n, (∀ i, b i ∈ X) →
        (∀ i l, dist (b i) (b l) < r) → L (D (Finsupp.single b 1)) = 0) ∧
      (∀ z : Fin (j+1) → HSpace n, (∀ i, z i ∈ X) →
        (∃ y ∈ Y, dist (z 0) y < r) → L (Finsupp.single z 1) = 0) ∧
      ∀ u : Chain j (HSpace n), ChainIn X u → IsCycle u →
        (∀ s, u s ≠ 0 → ∀ x y, dist (s x) (s y) < r) → φ u = L (V u)

/-- Fix a homogeneous polynomial and rational period readings before
choosing *any* precision, vertex set, or simplex. Rows only use tuples
in S. On a finite family of simplices, the desired functional H uses
only their boundary faces and the p scalar period columns. -/
def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ k : ℕ, 2 ≤ k → k+2 ≤ d →
    let j := 2*k
    let E := HSpace n
    let M := Fin (k+1) → Fin (n+1) → ℂ
    let bd : (a : ℕ) → Chain a E →ₗ[ℚ] Chain (a-1) E :=
      fun a => Nat.casesOn (motive := fun h =>
        Chain h E →ₗ[ℚ] Chain (h-1) E) a 0 (fun t => boundary t)
    let V : Chain j E →ₗ[ℚ] ((Fin (j+1) → E) →₀ ℚ) :=
      Finsupp.linearCombination ℚ (fun s => Finsupp.single
        (fun i : Fin (j+1) => s (_root_.stdSimplex.vertex i)) (1 : ℚ))
    let D : ((Fin (j+2) → E) →₀ ℚ) →ₗ[ℚ] ((Fin (j+1) → E) →₀ ℚ) :=
      Finsupp.linearCombination ℚ (fun b => ∑ i : Fin (j+2),
        ((-1 : ℚ)^i.val) • Finsupp.single (b ∘ i.succAbove) (1 : ℚ))
    ∃ (m s : ℕ) (P : Fin s → Fin m → Fin (k+1) × Fin (n+1))
      (w : Fin s → ℂ) (v : M)
      (p : ℕ) (η : Fin p → AmbientForm E j) (g : Fin p → ℂ →ₗ[ℚ] ℚ),
    let Q := fun (A : M) =>
      ∑ i, w i * ∏ l, A (P i l).1 (P i l).2
    let test := fun (x : E) (A : M) =>
      fun row col => A row col - ∑ h, A row h * x (h,col)
    Q v = 1 ∧ (∀ i, OffDiagonalTest X d k (η i)) ∧
    ∀ ε > (0:ℝ), ∀ F : Finset M,
    ∃ δ > (0:ℝ), δ ≤ ε ∧
      ∀ S : Finset E, (∀ x ∈ S, x ∈ X) → (∀ x ∈ X, ∃ y ∈ S, dist x y < δ) →
      ∀ T : Finset (Simplex j E),
        (∀ σ ∈ T, IsSmoothSimplex σ ∧ (∀ t, σ t ∈ X) ∧
          (∀ x y, dist (σ x) (σ y) < δ) ∧
          ∀ i, σ (_root_.stdSimplex.vertex i) ∈ S) →
      ∀ L : ((Fin (j+1) → E) →₀ ℚ) →ₗ[ℚ] ℚ,
        (∀ b : Fin (j+2) → E, (∀ i, b i ∈ S) →
          (∀ i l, dist (b i) (b l) < ε) → L (D (Finsupp.single b 1)) = 0) →
        (∀ z : Fin (j+1) → E, (∀ i, z i ∈ S) →
          (∀ A ∈ F, ‖Q (test (z 0) A)‖ < ε) → L (Finsupp.single z 1) = 0) →
      ∃ H : (Chain (j-1) E × (Fin p → ℚ)) →ₗ[ℚ] ℚ,
        ∀ σ ∈ T, L (V (Finsupp.single σ 1)) =
          H (bd j (Finsupp.single σ 1),fun i => g i (simplexPeriod (η i) σ))

-- My homogeneous elimination and compactness arguments in PR #326547,
-- with no import of that reduction. Source: https://github.com/lefttosolve2/open-math-agents/pull/326547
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

variable {E : Type} [TopologicalSpace E] {n j : ℕ}

-- My chain lemmas in #326411 and #325942, reproduced locally.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/326411
theorem atom_decomp (c : Chain j E) :
    ∑ σ ∈ c.support, c σ • (Finsupp.single σ (1 : ℚ)) = c := by
  simpa only [Finsupp.smul_single, smul_eq_mul, mul_one] using
    (show ∑ σ ∈ c.support, Finsupp.single σ (c σ) = c from Finsupp.sum_single c)

theorem on_eq {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L M : Chain j E →ₗ[ℚ] V) (c : Chain j E)
    (h : ∀ σ, c σ ≠ 0 → L (Finsupp.single σ 1) = M (Finsupp.single σ 1)) : L c = M c := by
  rw [← atom_decomp c,map_sum,map_sum]
  exact Finset.sum_congr rfl fun σ hs ↦ by
    rw [map_smul,map_smul,h σ (Finsupp.mem_support_iff.mp hs)]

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

end Basic

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/325942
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

lemma vanish_zero {j : ℕ} : IsCycle (0 : Chain j (HSpace n)) := by
  cases j with
  | zero => trivial
  | succ j => exact map_zero (boundary j)

/-- Test only the image of cycles on this single specified Y. -/
lemma by_separation (X Y : Set (HSpace n)) (c : Chain j (HSpace n))
    (h : ∀ φ : Chain j (HSpace n) →ₗ[ℚ] ℚ,
      (∀ b, ChainIn X b → φ (boundary j b) = 0) →
      (∀ a, ChainIn Y a → IsCycle a → φ a = 0) → φ c = 0) :
    ∃ a : Chain j (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b, ChainIn X b ∧ boundary j b = c-a := by
  let W : Submodule ℚ (Chain j (HSpace n)) :=
    { carrier := {v | ∃ a : Chain j (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b, ChainIn X b ∧ boundary j b = v-a}
      zero_mem' := ⟨0,chainIn_zero' _,vanish_zero,0,chainIn_zero' _,
        by rw [map_zero,sub_zero]⟩
      add_mem' := by
        rintro v w ⟨a,ha,za,b,hb,eb⟩ ⟨u,hu,zu,f,hf,ef⟩
        refine ⟨a+u,chainIn_add ha hu,add_cycles za zu,b+f,chainIn_add hb hf,?_⟩
        rw [map_add,eb,ef]
        abel
      smul_mem' := by
        rintro q v ⟨a,ha,za,b,hb,eb⟩
        refine ⟨q • a,scale_in q ha,scale_cycle q za,q • b,scale_in q hb,?_⟩
        rw [map_smul,eb,smul_sub] }
  change c ∈ W
  by_contra hn
  obtain ⟨φ,nz,ker⟩ := Submodule.exists_le_ker_of_notMem hn
  apply nz
  apply h
  · exact fun b hb => ker ⟨0,chainIn_zero' _,vanish_zero,b,hb,(sub_zero _).symm⟩
  · exact fun a ha za => ker ⟨a,ha,za,0,chainIn_zero' _,by rw [map_zero,sub_self]⟩

lemma bd_zero (c : Chain j (HSpace n)) (h : IsCycle c) :
    (Nat.casesOn (motive := fun t =>
        Chain t (HSpace n) →ₗ[ℚ] Chain (t-1) (HSpace n)) j 0 (fun t => boundary t)) c = 0 := by
  cases j with
  | zero => rfl
  | succ j => exact h

/-- Evaluate a column identity on one cycle, using the literal period. -/
lemma combine {p : ℕ} (η : Fin p → AmbientForm (HSpace n) j) (g : Fin p → ℂ →ₗ[ℚ] ℚ)
    (bd : Chain j (HSpace n) →ₗ[ℚ] Chain (j-1) (HSpace n))
    (V : Chain j (HSpace n) →ₗ[ℚ] ((Fin (j+1) → HSpace n) →₀ ℚ))
    (L : ((Fin (j+1) → HSpace n) →₀ ℚ) →ₗ[ℚ] ℚ)
    (H : (Chain (j-1) (HSpace n) × (Fin p → ℚ)) →ₗ[ℚ] ℚ)
    (u : Chain j (HSpace n)) (hu : bd u = 0) (zero : ∀ i, period (η i) u = 0)
    (col : ∀ σ ∈ u.support, L (V (Finsupp.single σ 1)) =
      H (bd (Finsupp.single σ 1),fun i => g i (simplexPeriod (η i) σ))) :
    L (V u) = 0 := by
  let m : Chain j (HSpace n) →ₗ[ℚ] (Fin p → ℚ) :=
    LinearMap.pi fun i => (g i).comp (Finsupp.linearCombination ℚ (simplexPeriod (η i)))
  have z : m u = 0 := by
    funext i
    have e : Finsupp.linearCombination ℚ (simplexPeriod (η i)) u = period (η i) u := by
      simp only [Finsupp.linearCombination_apply,period,Rat.smul_def]
    change g i (Finsupp.linearCombination ℚ (simplexPeriod (η i)) u) = 0
    rw [e,zero i,map_zero]
  have same : (L.comp V) u = (H.comp (bd.prod m)) u := by
    apply on_eq
    intro σ hs
    have e : m (Finsupp.single σ 1) = fun i => g i (simplexPeriod (η i) σ) := by
      funext i
      simp only [m,LinearMap.pi_apply,LinearMap.comp_apply,Finsupp.linearCombination_single,
        one_smul]
    change L (V (Finsupp.single σ 1)) = H (bd (Finsupp.single σ 1),m (Finsupp.single σ 1))
    rw [e]
    exact col σ (Finsupp.mem_support_iff.mpr hs)
  have hP : bd.prod m u = 0 := Prod.ext hu z
  rw [LinearMap.comp_apply,LinearMap.comp_apply,hP,map_zero] at same
  exact same

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R1.H3 := by
  classical
  intro fine relative rank n d X hX k lo hi c hc sc zc pc
  let j := 2*k
  let bd : (a : ℕ) → Chain a (HSpace n) →ₗ[ℚ] Chain (a-1) (HSpace n) :=
    fun a => Nat.casesOn (motive := fun h =>
      Chain h (HSpace n) →ₗ[ℚ] Chain (h-1) (HSpace n)) a 0 (fun t => boundary t)
  let V : Chain j (HSpace n) →ₗ[ℚ] ((Fin (j+1) → HSpace n) →₀ ℚ) :=
    Finsupp.linearCombination ℚ (fun s => Finsupp.single
      (fun i : Fin (j+1) => s (_root_.stdSimplex.vertex i)) (1 : ℚ))
  obtain ⟨m,s,P,w,v,p,η,g,hv,tests,rows⟩ := rank n d X hX k lo hi
  let Q := fun (a : Fin s → ℂ) (A : Fin (k+1) → Fin (n+1) → ℂ) =>
    ∑ i, a i * ∏ l, A (P i l).1 (P i l).2
  let test := fun (x : HSpace n) (A : Fin (k+1) → Fin (n+1) → ℂ) =>
    fun row col => A row col - ∑ h, A row h * x (h,col)
  obtain ⟨Y,sub,small,into⟩ := hull hX.1 P v w hv
  refine ⟨Y,sub,small,by_separation X Y c ?_⟩
  intro φ closed trivialY
  obtain ⟨r,hr,L,coc,near,same⟩ := relative n j X Y hX.1 sub small.1 φ closed trivialY
  let observe := fun (A : Fin (k+1) → Fin (n+1) → ℂ) (p : (Fin s → ℂ) × HSpace n) =>
    Q p.1 (test p.2 A)
  have cont (A : Fin (k+1) → Fin (n+1) → ℂ) : Continuous (observe A) := by
    apply continuous_finsetSum
    intro i _
    apply ((continuous_apply i).comp continuous_fst).mul
    apply continuous_finsetProd
    intro l _
    apply continuous_const.sub
    apply continuous_finsetSum
    exact fun h _ => continuous_const.mul
      ((continuous_apply (h,(P i l).2)).comp continuous_snd)
  obtain ⟨t,ht,F,detect⟩ := uniform_test (projective_compact hX.1) observe cont
    (w := w) (T := Y) into hr
  let ε := min r t
  have he : 0 < ε := lt_min hr ht
  have er : ε ≤ r := min_le_left _ _
  have et : ε ≤ t := min_le_right _ _
  obtain ⟨δ,hd,de,works⟩ := rows ε he F
  obtain ⟨u,iu,su,zu,⟨b,ib,eb⟩,periods,mesh,S,inS,net,vertices⟩ :=
    fine n d X hX k c hc sc zc δ hd
  obtain ⟨H,cols⟩ := works S inS net u.support
    (fun σ hs => by
      have ne := Finsupp.mem_support_iff.mp hs
      exact ⟨su σ ne,iu σ ne,mesh σ ne,vertices σ ne⟩) L
    (fun z hz meshZ => coc z (fun i => inS _ (hz i)) (fun i l => (meshZ i l).trans_le er))
    (fun z hz hits => near z (fun i => inS _ (hz i))
      (detect (z 0) (inS _ (hz 0)) w (by rw [dist_self]; exact ht)
        (fun A hA => (hits A hA).trans_le et)))
  have zero : L (V u) = 0 :=
    combine η g (bd j) V L H u (bd_zero u zu)
      (fun i => (periods _ (tests i)).trans (pc _ (tests i))) cols
  have eq := closed b ib
  rw [eb,map_sub,sub_eq_zero] at eq
  exact eq.trans ((same u iu zu (fun σ hs x y =>
    (mesh σ hs x y).trans_le (de.trans er))).trans zero)

end OMA.R_wp_hodge_conjecture_R1_H3_R3
