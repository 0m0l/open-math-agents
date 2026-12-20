import OMAStatements.S_mo_506075
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz

namespace Mathoverflow506075

/-- Complex projective `(n - 1)`-space `ℙ^{n-1}_ℂ`, defined as the quotient of `ℂ^n \ {0}` by
nonzero complex scalar multiplication and equipped with its canonical quotient topology. -/
abbrev ComplexProj (n : ℕ) : Type :=
  Quotient (projectivizationSetoid ℂ (Fin n → ℂ))

/-- Homogeneous-coordinate projection `(ℂ^n \ {0}) → ℙ^{n-1}_ℂ`. -/
noncomputable def projMk {n : ℕ} (v : Fin n → ℂ) (hv : v ≠ 0) : ComplexProj n :=
  Quotient.mk (projectivizationSetoid ℂ (Fin n → ℂ)) ⟨v, hv⟩

/-- A subset of `ℙ^{n-1}_ℂ` is projective algebraic (Zariski-closed) if it is the common zero
locus of a family of homogeneous complex polynomials in `n` variables. -/
def IsProjectiveAlgebraic {n : ℕ} (C : Set (ComplexProj n)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin n) ℂ),
    (∀ P ∈ S, ∃ k : ℕ, P.IsHomogeneous k) ∧
    C = {p : ComplexProj n | ∀ (v : Fin n → ℂ) (hv : v ≠ 0),
      projMk v hv = p → ∀ P ∈ S, MvPolynomial.eval v P = 0}

/-- A local holomorphic curve chart of `C ⊆ ℙ^{n-1}_ℂ` centered at `p` is a nowhere-vanishing
holomorphic map `γ : V → ℂ^n` on an open neighborhood `V` of `0 ∈ ℂ` that induces a projective
immersion and maps `V` homeomorphically onto a relative open neighborhood `C ∩ U` of `p`. -/
def IsHolomorphicCurveChart {n : ℕ} (C : Set (ComplexProj n)) (p : ComplexProj n)
    (V : Set ℂ) (γ : ℂ → Fin n → ℂ) : Prop :=
  IsOpen V ∧ DifferentiableOn ℂ γ V ∧
    ∃ (h0 : (0 : ℂ) ∈ V) (hγ : ∀ z ∈ V, γ z ≠ 0),
      projMk (γ 0) (hγ 0 h0) = p ∧
      (∀ z ∈ V, ¬ ∃ c : ℂ, deriv γ z = c • γ z) ∧
      ∃ U : Set (ComplexProj n), IsOpen U ∧
        Set.InjOn (fun z : V => projMk (γ z.1) (hγ z.1 z.2)) Set.univ ∧
        Set.range (fun z : V => projMk (γ z.1) (hγ z.1 z.2)) = C ∩ U ∧
        ∀ W : Set ℂ, IsOpen W → W ⊆ V →
          ∃ U' : Set (ComplexProj n), IsOpen U' ∧
            (fun z : V => projMk (γ z.1) (hγ z.1 z.2)) '' {z : V | z.1 ∈ W} = C ∩ U'

/-- A smooth (connected) complex projective curve in `ℙ^3_ℂ`: a compact, connected, projective
algebraic subset admitting a local holomorphic curve chart at every point. -/
def IsSmoothComplexProjectiveCurve (C : Set (ComplexProj 4)) : Prop :=
  IsProjectiveAlgebraic C ∧ IsConnected C ∧ IsCompact C ∧
    ∀ p ∈ C, ∃ (V : Set ℂ) (γ : ℂ → Fin 4 → ℂ), IsHolomorphicCurveChart C p V γ

/-- The standard holomorphic contact `1`-form `z₀ dz₁ - z₁ dz₀ + z₂ dz₃ - z₃ dz₂` on `ℙ^3_ℂ`. -/
def standardContactForm (z w : Fin 4 → ℂ) : ℂ :=
  z 0 * w 1 - z 1 * w 0 + z 2 * w 3 - z 3 * w 2

/-- A smooth complex projective curve `C ⊆ ℙ^3_ℂ` is Legendrian if its tangent line lies in the
kernel of `standardContactForm` at every point. -/
def IsLegendrianCurve (C : Set (ComplexProj 4)) : Prop :=
  IsSmoothComplexProjectiveCurve C ∧
    ∀ p ∈ C, ∀ (V : Set ℂ) (γ : ℂ → Fin 4 → ℂ),
      IsHolomorphicCurveChart C p V γ → standardContactForm (γ 0) (deriv γ 0) = 0

/-- The projective hyperplane `{[v] ∈ ℙ^3_ℂ | ∑ᵢ aᵢ vᵢ = 0}` associated to `a : Fin 4 → ℂ`. -/
def projHyperplane (a : Fin 4 → ℂ) : Set (ComplexProj 4) :=
  {p : ComplexProj 4 | ∀ (v : Fin 4 → ℂ) (hv : v ≠ 0),
    projMk v hv = p → ∑ i : Fin 4, a i * v i = 0}

/-- A hyperplane `projHyperplane a` (`a ≠ 0`) intersects `C` transversally if `∑ᵢ aᵢ γ'(0)ᵢ ≠ 0`
in every local holomorphic curve chart at every intersection point `p ∈ C ∩ projHyperplane a`. -/
def IsTransverseHyperplane (C : Set (ComplexProj 4)) (a : Fin 4 → ℂ) : Prop :=
  a ≠ 0 ∧ ∀ p ∈ C ∩ projHyperplane a, ∀ (V : Set ℂ) (γ : ℂ → Fin 4 → ℂ),
    IsHolomorphicCurveChart C p V γ → ∑ i : Fin 4, a i * deriv γ 0 i ≠ 0

/-- A smooth complex projective curve `C ⊆ ℙ^3_ℂ` has degree `d` if it admits a transverse
hyperplane and every transverse hyperplane intersects `C` in exactly `d` points. -/
def HasCurveDegree (C : Set (ComplexProj 4)) (d : ℕ) : Prop :=
  (∃ a : Fin 4 → ℂ, IsTransverseHyperplane C a) ∧
    ∀ a : Fin 4 → ℂ, IsTransverseHyperplane C a →
      ∃ F : Finset (ComplexProj 4),
        (F : Set (ComplexProj 4)) = C ∩ projHyperplane a ∧ F.card = d

/-- A map `f : ComplexProj 4 → ComplexProj 2` is holomorphic along `C` if it lifts locally in
every holomorphic curve chart of `C` to a nowhere-vanishing holomorphic map into `ℂ^2`. -/
def IsHolomorphicMapToP1 (C : Set (ComplexProj 4))
    (f : ComplexProj 4 → ComplexProj 2) : Prop :=
  ∀ p ∈ C, ∀ (V : Set ℂ) (γ : ℂ → Fin 4 → ℂ), IsHolomorphicCurveChart C p V γ →
    ∃ (W : Set ℂ) (φ : ℂ → Fin 2 → ℂ),
      IsOpen W ∧ (0 : ℂ) ∈ W ∧ W ⊆ V ∧ DifferentiableOn ℂ φ W ∧
      ∃ (hγ : ∀ z ∈ W, γ z ≠ 0) (hφ : ∀ z ∈ W, φ z ≠ 0),
        ∀ (z : ℂ) (hz : z ∈ W),
          f (projMk (γ z) (hγ z hz)) = projMk (φ z) (hφ z hz)

/-- A non-constant holomorphic map `f : C → ℙ^1_ℂ` has local multiplicity (ramification index)
`e ≥ 1` at `p ∈ C` if `z ↦ φ(0)₀ φ(z)₁ - φ(0)₁ φ(z)₀` vanishes to order `e` at `0` for every
local holomorphic lift `φ` of `f` in a chart centered at `p`. -/
def HasLocalMultiplicity (C : Set (ComplexProj 4)) (f : ComplexProj 4 → ComplexProj 2)
    (p : ComplexProj 4) (e : ℕ) : Prop :=
  1 ≤ e ∧ ∀ (V : Set ℂ) (γ : ℂ → Fin 4 → ℂ), IsHolomorphicCurveChart C p V γ →
    ∀ (W : Set ℂ) (φ : ℂ → Fin 2 → ℂ),
      IsOpen W → (0 : ℂ) ∈ W → W ⊆ V → DifferentiableOn ℂ φ W →
      ∀ (hγ : ∀ z ∈ W, γ z ≠ 0) (hφ : ∀ z ∈ W, φ z ≠ 0),
        (∀ (z : ℂ) (hz : z ∈ W),
          f (projMk (γ z) (hγ z hz)) = projMk (φ z) (hφ z hz)) →
        analyticOrderAt (fun z : ℂ => φ 0 0 * φ z 1 - φ 0 1 * φ z 0) 0 = (e : ℕ∞)

/-- A non-constant holomorphic map `f : C → ℙ^1_ℂ` has degree `m` if every fiber of `f` on `C`
is finite and has multiplicity-counted cardinality `m`. -/
def HasMapDegreeToP1 (C : Set (ComplexProj 4)) (f : ComplexProj 4 → ComplexProj 2)
    (m : ℕ) : Prop :=
  IsHolomorphicMapToP1 C f ∧
    (∃ e : ComplexProj 4 → ℕ, ∀ p ∈ C, HasLocalMultiplicity C f p (e p)) ∧
    ∀ (q : ComplexProj 2) (e : ComplexProj 4 → ℕ),
      (∀ p ∈ C, HasLocalMultiplicity C f p (e p)) →
      ∃ F : Finset (ComplexProj 4),
        (F : Set (ComplexProj 4)) = {p ∈ C | f p = q} ∧ (∑ p ∈ F, e p) = m

/-- A smooth complex projective curve `C ⊆ ℙ^3_ℂ` has genus `g` if it admits a non-constant
holomorphic map to `ℙ^1_ℂ` and every non-constant holomorphic map `f : C → ℙ^1_ℂ` of degree
`m ≥ 1` has finite ramification locus of total Riemann-Hurwitz degree `2 g - 2 + 2 m`. -/
def HasCurveGenus (C : Set (ComplexProj 4)) (g : ℕ) : Prop :=
  (∃ (f : ComplexProj 4 → ComplexProj 2) (m : ℕ), 1 ≤ m ∧ HasMapDegreeToP1 C f m) ∧
    ∀ (f : ComplexProj 4 → ComplexProj 2) (m : ℕ) (e : ComplexProj 4 → ℕ),
      1 ≤ m → HasMapDegreeToP1 C f m →
      (∀ p ∈ C, HasLocalMultiplicity C f p (e p)) →
      ∃ F : Finset (ComplexProj 4),
        (F : Set (ComplexProj 4)) = {p ∈ C | 1 < e p} ∧
        (∑ p ∈ F, ((e p : ℤ) - 1)) = 2 * (g : ℤ) - 2 + 2 * (m : ℤ)

/-- `C ⊆ ℙ^3_ℂ` is a smooth complex Legendrian curve of genus `g` and degree `d`. -/
def IsSmoothLegendrianCurve (C : Set (ComplexProj 4)) (g d : ℕ) : Prop :=
  IsLegendrianCurve C ∧ HasCurveGenus C g ∧ HasCurveDegree C d

/-- `C ⊆ ℙ^3_ℂ` has minimal containing surface degree `s ≥ 1` if it lies on a nonzero homogeneous
surface of degree `s` in `ℙ^3_ℂ` and on no nonzero homogeneous surface of degree `< s`. -/
def HasMinSurfaceDegree (C : Set (ComplexProj 4)) (s : ℕ) : Prop :=
  1 ≤ s ∧
    (∃ F : MvPolynomial (Fin 4) ℂ, F ≠ 0 ∧ F.IsHomogeneous s ∧
      ∀ (v : Fin 4 → ℂ) (hv : v ≠ 0), projMk v hv ∈ C → MvPolynomial.eval v F = 0) ∧
    ∀ (k : ℕ), k < s → ∀ G : MvPolynomial (Fin 4) ℂ, G.IsHomogeneous k →
      (∀ (v : Fin 4 → ℂ) (hv : v ≠ 0), projMk v hv ∈ C → MvPolynomial.eval v G = 0) → G = 0

/-- Castelnuovo's maximal genus `⌊(d - 2)² / 4⌋` for smooth non-degenerate curves of degree `d`
in `ℙ^3_ℂ`. -/
def castelnuovoBound (d : ℕ) : ℕ :=
  (d - 2) ^ 2 / 4

/-- Explicit subquadratic genus upper bound for smooth complex Legendrian curves of degree `d` in
`ℙ^3_ℂ`, obtained by maximizing `⌊(s - 2) d / 2⌋ + 1` over `s ≥ 3` with
`Nat.choose (s + 2) 3 ≤ (s - 1) d` (and `0` when no such `s` exists, since `s ≤ 2` forces
`g = 0`). -/
def legendrianGenusBound (d : ℕ) : ℕ :=
  ((Finset.Icc 3 (3 * d)).filter (fun s => Nat.choose (s + 2) 3 ≤ (s - 1) * d)).sup
    (fun s => (s - 2) * d / 2 + 1)

private noncomputable abbrev c1_e := @MvPolynomial.eval
private noncomputable abbrev c1_m := @MvPolynomial.monomial
private noncomputable abbrev c1_X := @MvPolynomial.X
private noncomputable abbrev c1_C := @MvPolynomial.C
private abbrev c1_w := @MvPolynomial.IsWeightedHomogeneous
private noncomputable abbrev c1_H := @MvPolynomial.homogeneousComponent
private abbrev c1_b := @Metric.ball
private abbrev c1_c := @Metric.closedBall
private noncomputable abbrev c1_n (z : ℂ) := nhdsWithin z {z}ᶜ
private abbrev c1_q := @Metric.ball_subset_closedBall
private abbrev c1_S := @Metric.sphere_subset_closedBall
private abbrev c1_M := @Metric.mem_ball_self
private abbrev c1_O := @Metric.isOpen_ball
private abbrev c1_l := @nhdsWithin_le_nhds
private abbrev c1_k := @analyticAt_const
private abbrev c1_N := @Nat.cast_analyticOrderNatAt
private abbrev c1_D := @DifferentiableOn ℂ
private abbrev c1_a := @AnalyticAt ℂ
private abbrev c1_B := @Metric.ball_subset_ball
private abbrev c1_W := @self_mem_nhdsWithin
private abbrev c1_E := @Metric.eventually_nhds_iff
private abbrev c1_g := @continuousAt_const
private abbrev c1_A := @continuous_apply
private abbrev c1_u := @Metric.ball_mem_nhds
private abbrev c1_T := @analyticOrderAt_eq_top
private lemma projMk_eq_iff {n : ℕ} {v w : Fin n → ℂ} (hv : v ≠ 0) (hw : w ≠ 0) :
    projMk v hv = projMk w hw ↔ ∃ c : ℂ, c ≠ 0 ∧ v = c • w := by
  change Quotient.mk (projectivizationSetoid ℂ (Fin n → ℂ)) ⟨v, hv⟩ =
    Quotient.mk (projectivizationSetoid ℂ (Fin n → ℂ)) ⟨w, hw⟩ ↔ _
  rw [Quotient.eq]
  exact ⟨fun ⟨u, h⟩ => ⟨u, u.ne_zero, h.symm⟩, fun ⟨c, hc, h⟩ => ⟨Units.mk0 c hc, h.symm⟩⟩
private lemma c1_s {n : ℕ} {v : Fin n → ℂ} (hv : v ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    projMk (c • v) (smul_ne_zero hc hv) = projMk v hv :=
  (projMk_eq_iff _ hv).2 ⟨c, hc, rfl⟩
private lemma projMk_eq_iff_wedge {n : ℕ} {v w : Fin n → ℂ} (hv : v ≠ 0) (hw : w ≠ 0) :
    projMk v hv = projMk w hw ↔ ∀ i j : Fin n, v i * w j = v j * w i := by
  rw [projMk_eq_iff]; refine ⟨?_, fun h => ?_⟩
  · rintro ⟨c, -, rfl⟩ i j; simp only [Pi.smul_apply, smul_eq_mul]; ring
  · rcases Function.ne_iff.1 hw with ⟨j, hj⟩
    refine ⟨v j / w j, fun h0 => hv (funext fun i => ?_), funext fun i => by
      simp [div_mul_eq_mul_div, ← h i j, mul_div_cancel_right₀ _ hj]⟩
    have hi := h i j; rw [(div_eq_zero_iff.1 h0).resolve_right hj, zero_mul] at hi
    exact (mul_eq_zero.1 hi).resolve_right hj
private lemma c1_2 {v w : Fin 2 → ℂ} (hv : v ≠ 0) (hw : w ≠ 0) :
    projMk v hv = projMk w hw ↔ v 0 * w 1 = v 1 * w 0 :=
  (projMk_eq_iff_wedge hv hw).trans ⟨fun h => h 0 1, fun h i j => by
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl
    exacts [rfl, h, h.symm, rfl]⟩
private lemma exists_rep {n : ℕ} (p : ComplexProj n) :
    ∃ (v : Fin n → ℂ) (hv : v ≠ 0), projMk v hv = p := by
  rcases Quotient.exists_rep p with ⟨⟨v, hv⟩, rfl⟩; exact ⟨v, hv, rfl⟩
private lemma c1_o {n : ℕ} (U : Set (ComplexProj n)) :
    IsOpen U ↔ IsOpen {v : Fin n → ℂ | ∃ hv : v ≠ 0, projMk v hv ∈ U} := by
  rw [isOpen_coinduced, isOpen_induced_iff]; refine ⟨?_, fun h => ⟨_, h, ?_⟩⟩
  · rintro ⟨W, hW, hWU⟩; convert hW.inter (isOpen_ne : IsOpen {v : Fin n → ℂ | v ≠ 0}) using 1
    ext v; exact ⟨fun ⟨hv, hm⟩ => ⟨by
      change (⟨v, hv⟩ : {u : Fin n → ℂ // u ≠ 0}) ∈ Subtype.val ⁻¹' W; rwa [hWU], hv⟩,
      fun ⟨h1, hv⟩ => ⟨hv, by
        have : (⟨v, hv⟩ : {u : Fin n → ℂ // u ≠ 0}) ∈ Subtype.val ⁻¹' W := h1; rwa [hWU] at this⟩⟩
  · ext ⟨v, hv⟩; exact ⟨fun ⟨_, hm⟩ => hm, fun hm => ⟨hv, hm⟩⟩
private lemma continuous_projMk_comp {α : Type*} [TopologicalSpace α] {n : ℕ}
    {f : α → Fin n → ℂ} (hf : Continuous f) (h0 : ∀ x, f x ≠ 0) :
    Continuous (fun x => projMk (f x) (h0 x)) :=
  continuous_quot_mk.comp (hf.subtype_mk h0)
private lemma c1_p {n : ℕ} (U : Set (Fin n → ℂ)) (hU : IsOpen U) :
    IsOpen {p : ComplexProj n | ∃ (v : Fin n → ℂ) (hv : v ≠ 0), v ∈ U ∧ projMk v hv = p} := by
  rw [c1_o]; suffices {w : Fin n → ℂ | ∃ hw : w ≠ 0,
      ∃ (v : Fin n → ℂ) (hv : v ≠ 0), v ∈ U ∧ projMk v hv = projMk w hw} =
      ⋃ c : {z : ℂ // z ≠ 0}, {w | w ≠ 0 ∧ c.1 • w ∈ U} from
    this.symm ▸ isOpen_iUnion fun c => isOpen_ne.inter (hU.preimage (continuous_const_smul c.1))
  ext w; simp only [Set.mem_iUnion, Subtype.exists]; constructor
  · rintro ⟨hw, v, hv, hvU, hvw⟩; rcases (projMk_eq_iff hv hw).1 hvw with ⟨c, hc, rfl⟩
    exact ⟨c, hc, hw, hvU⟩
  · rintro ⟨c, hc, hw, hcw⟩; exact ⟨hw, c • w, smul_ne_zero hc hw, hcw, c1_s hw hc⟩
private noncomputable instance t2Space_complexProj (n : ℕ) : T2Space (ComplexProj n) := by
  refine ⟨fun p q hpq => ?_⟩
  rcases exists_rep p with ⟨v, hv, rfl⟩; rcases exists_rep q with ⟨w, hw, rfl⟩
  let s : (Fin n → ℂ) × (Fin n → ℂ) → ℝ := fun x => ∑ i, ∑ j, ‖x.1 i * x.2 j - x.1 j * x.2 i‖
  have sc : Continuous s := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((((c1_A i).comp continuous_fst).mul ((c1_A j).comp continuous_snd)).sub
      (((c1_A j).comp continuous_fst).mul ((c1_A i).comp continuous_snd))).norm
  have ⟨i, j, ij⟩ : ∃ i j, v i * w j ≠ v j * w i := by
    by_contra h; exact hpq ((projMk_eq_iff_wedge hv hw).2 fun i j => not_not.1 fun e => h ⟨i, j, e⟩)
  have hp : 0 < s (v, w) := Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun _ _ => norm_nonneg _)
      ⟨j, Finset.mem_univ _, norm_pos_iff.2 (sub_ne_zero.2 ij)⟩⟩
  rcases isOpen_prod_iff.1 (isOpen_lt continuous_const sc) v w hp with ⟨A, B, hA, hB, va, wb, h⟩
  refine ⟨_, _, c1_p A hA, c1_p B hB, ⟨v, hv, va, rfl⟩, ⟨w, hw, wb, rfl⟩, Set.disjoint_left.2 ?_⟩
  rintro _ ⟨a, ha, aa, rfl⟩ ⟨b, hb, bb, ba⟩
  have gt : 0 < s (a, b) := h (Set.mk_mem_prod aa bb)
  rcases (projMk_eq_iff hb ha).1 ba with ⟨c, -, rfl⟩
  have h0 : s (a, c • a) = 0 := Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
    simp [show a i * (c * a j) - a j * (c * a i) = 0 by ring]
  linarith
private lemma isCompact_complexProj (n : ℕ) : IsCompact (Set.univ : Set (ComplexProj (n + 1))) := by
  have hne : ∀ v : Metric.sphere (0 : Fin (n + 1) → ℂ) 1, v.1 ≠ 0 := by rintro ⟨v, hv⟩ rfl; simp
    at hv
  suffices Set.range (fun v : Metric.sphere 0 1 => projMk v.1 (hne v)) = Set.univ from
    this ▸ isCompact_range (continuous_projMk_comp continuous_subtype_val hne)
  refine Set.eq_univ_of_forall fun p => ?_; rcases exists_rep p with ⟨v, hv, rfl⟩
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hc : ((‖v‖ : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.2 hn)
  exact ⟨⟨(‖v‖ : ℂ)⁻¹ • v, by simp [norm_smul, inv_mul_cancel₀ hn]⟩, c1_s hv hc⟩
private lemma isConnected_complexProj (n : ℕ) :
    IsConnected (Set.univ : Set (ComplexProj (n + 2))) := by
  let e : Fin (n + 2) → ℂ := fun i => if i = 0 then 1 else 0
  have he : e ≠ 0 := fun h => one_ne_zero (α := ℂ) (by simpa [e] using congr_fun h 0)
  refine ⟨⟨projMk e he, trivial⟩, isPreconnected_of_forall (projMk e he) fun p _ => ?_⟩
  rcases exists_rep p with ⟨v, hv, rfl⟩; by_cases hc : ∃ c : ℂ, c ≠ 0 ∧ v = c • e
  · rcases hc with ⟨c, hc, rfl⟩; rw [c1_s he hc]
    exact ⟨{projMk e he}, Set.subset_univ _, rfl, rfl, isPreconnected_singleton⟩
  · let g : Set.Icc (0 : ℝ) 1 → Fin (n + 2) → ℂ := fun t => ((1 - t.1 : ℝ) : ℂ) • e + (t.1 : ℂ) • v
    have g0 : ∀ t, g t ≠ 0 := fun t ht => by
      by_cases t0 : t.1 = 0
      · simp [g, t0, he] at ht
      · have tc : (t.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 t0
        have h1 : 1 - t.1 ≠ 0 := fun h => by simp [g, show t.1 = 1 by linarith, hv] at ht
        refine hc ⟨-((1 - t.1 : ℝ) : ℂ) / t.1,
          div_ne_zero (neg_ne_zero.2 (Complex.ofReal_ne_zero.2 h1)) tc, funext fun i => ?_⟩
        have hi := congr_fun ht i
        simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        rw [div_mul_eq_mul_div, eq_div_iff tc]; linear_combination hi
    have gc : Continuous g := ((Complex.continuous_ofReal.comp
      (continuous_const.sub continuous_subtype_val)).smul continuous_const).add
      ((Complex.continuous_ofReal.comp continuous_subtype_val).smul continuous_const)
    refine ⟨Set.range fun t => projMk (g t) (g0 t), Set.subset_univ _,
      ⟨⟨0, by norm_num⟩, (projMk_eq_iff _ he).2 ⟨1, one_ne_zero, by ext i; simp [g]⟩⟩,
      ⟨⟨1, by norm_num⟩, (projMk_eq_iff _ hv).2 ⟨1, one_ne_zero, by ext i; simp [g]⟩⟩,
      isPreconnected_range (continuous_projMk_comp gc g0)⟩
private lemma eval_smul_of_isHomogeneous {n k : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hP : P.IsHomogeneous k) (c : ℂ) (v : Fin n → ℂ) :
    MvPolynomial.eval (c • v) P = c ^ k * MvPolynomial.eval v P := by
  simp only [MvPolynomial.eval_eq', Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw := hP (MvPolynomial.mem_support_iff.1 hd)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hw
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw; rw [hw]; ring
private def IsMultiHomog {ι : Type*} {m : ℕ} (w : ι → Fin m → ℕ)
    (Q : MvPolynomial (Fin m) ℂ) (deg : ι → ℕ) : Prop :=
  ∀ i : ι, MvPolynomial.IsWeightedHomogeneous (w i) Q (deg i)
private lemma c1_Z {ι α : Type*} [Fintype α] [DecidableEq α] {m : ℕ} {w : ι → Fin m → ℕ}
    (M : Matrix α α (MvPolynomial (Fin m) ℂ)) (d : α → ι → ℕ)
    (hM : ∀ r c, IsMultiHomog w (M r c) (d c)) :
    IsMultiHomog w M.det (fun i => ∑ c, d c i) := fun i => by
  rw [Matrix.det_apply']
  refine Finset.sum_induction _ (fun q => c1_w (w i) q (∑ c, d c i)) (fun _ _ => .add)
    (MvPolynomial.isWeightedHomogeneous_zero ℂ _ _) fun σ _ => ?_
  have hp : ∀ s : Finset α, c1_w (w i) (∏ c ∈ s, M (σ c) c) (∑ c ∈ s, d c i) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using MvPolynomial.isWeightedHomogeneous_one ℂ (w i)
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]; exact (hM (σ a) a i).mul ih
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · simpa [hs] using hp Finset.univ
  · simpa [hs] using (MvPolynomial.isWeightedHomogeneous_C (w i) (-1 : ℂ)).mul (hp Finset.univ)
private noncomputable def c1_F {m n : ℕ} (x : Fin m → ℂ)
    (P : MvPolynomial (Fin m ⊕ Fin n) ℂ) : MvPolynomial (Fin n) ℂ :=
  MvPolynomial.bind₁ (Sum.elim (fun i => c1_C (x i)) c1_X) P
private lemma c1_0 {m n : ℕ} (x : Fin m → ℂ) (y : Fin n → ℂ)
    (P : MvPolynomial (Fin m ⊕ Fin n) ℂ) : c1_e y (c1_F x P) = c1_e (Sum.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C => simp [c1_F]
  | add _ _ a b => simp only [c1_F, map_add] at *; rw [a, b]
  | mul_X _ s a => cases s <;> (simp only [c1_F, map_mul, MvPolynomial.bind₁_X_right,
      Sum.elim_inl, Sum.elim_inr, MvPolynomial.eval_C, MvPolynomial.eval_X] at *; rw [a])
private noncomputable def c1_y {m n : ℕ} (P : MvPolynomial (Fin m ⊕ Fin n) ℂ)
    (b : Fin n →₀ ℕ) : MvPolynomial (Fin m) ℂ :=
  MvPolynomial.coeff b (MvPolynomial.eval₂Hom (c1_C.comp c1_C) (Sum.elim (c1_C ∘ c1_X) c1_X) P)
private lemma c1_Y {m n : ℕ} (P : MvPolynomial (Fin m ⊕ Fin n) ℂ)
    (a : Fin m →₀ ℕ) (b : Fin n →₀ ℕ) :
    MvPolynomial.coeff a (c1_y P b) = MvPolynomial.coeff (Finsupp.sumElim a b) P := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [c1_y, map_add, MvPolynomial.coeff_add] at *; rw [hp, hq]
  | monomial s c =>
    let u := s.comapDomain Sum.inl Sum.inl_injective.injOn
    let v := s.comapDomain Sum.inr Sum.inr_injective.injOn
    have hs : s = Finsupp.sumElim u v := Finsupp.ext fun z => by cases z <;> simp [u, v]
    have he : MvPolynomial.eval₂Hom (c1_C.comp c1_C) (Sum.elim (c1_C ∘ c1_X) c1_X) (c1_m s c) =
        c1_m v (c1_m u c) := by
      rw [hs, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_sumElim]
      have hL : (u.prod ((fun z k => (Sum.elim (c1_C ∘ c1_X : Fin m →
          MvPolynomial (Fin n) (MvPolynomial (Fin m) ℂ)) c1_X z) ^ k) ∘ Sum.inl)) =
          c1_C (c1_m u 1) := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod, Finsupp.prod, map_prod]
        exact Finset.prod_congr rfl fun _ _ => (map_pow _ _ _).symm
      have hR : (v.prod ((fun z k => (Sum.elim (c1_C ∘ c1_X : Fin m →
          MvPolynomial (Fin n) (MvPolynomial (Fin m) ℂ)) c1_X z) ^ k) ∘ Sum.inr)) = c1_m v 1 := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul]; rfl
      rw [RingHom.comp_apply, hL, hR, ← mul_assoc, ← map_mul, MvPolynomial.C_mul_monomial,
        mul_one, MvPolynomial.C_mul_monomial, mul_one]
    have hi : Finsupp.sumElim u v = Finsupp.sumElim a b ↔ v = b ∧ u = a :=
      ⟨fun h => ⟨Finsupp.ext fun j => by simpa using DFunLike.congr_fun h (Sum.inr j),
        Finsupp.ext fun i => by simpa using DFunLike.congr_fun h (Sum.inl i)⟩,
        fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
    rw [c1_y, he, hs, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]; simp only [hi]
    by_cases hv : v = b <;> simp [hv, MvPolynomial.coeff_monomial]
private lemma c1_z {m n : ℕ} (x : Fin m → ℂ) (P : MvPolynomial (Fin m ⊕ Fin n) ℂ)
    (b : Fin n →₀ ℕ) : c1_e x (c1_y P b) = MvPolynomial.coeff b (c1_F x P) := by
  rw [c1_y, ← MvPolynomial.coeff_map]; congr 1
  rw [c1_F, MvPolynomial.bind₁, MvPolynomial.map_eval₂Hom]
  exact MvPolynomial.eval₂Hom_congr (RingHom.ext fun _ => by simp)
    (funext fun s => by cases s <;> simp) rfl
private lemma c1_v {m n : ℕ} (u : Fin m → ℕ) (v : Fin n → ℕ) (a : Fin m →₀ ℕ) (b : Fin n →₀ ℕ) :
    Finsupp.weight (Sum.elim u v) (Finsupp.sumElim a b) = Finsupp.weight u a + Finsupp.weight v b
      := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_sum_type]
private lemma c1_h {m n : ℕ} (x : Fin m → ℂ) {P : MvPolynomial (Fin m ⊕ Fin n) ℂ} {d : ℕ}
    (hP : c1_w (Sum.elim 0 1) P d) : (c1_F x P).IsHomogeneous d := fun b hb => by
  rw [← c1_z] at hb; have ⟨a, ha⟩ : ∃ a, MvPolynomial.coeff a (c1_y P b) ≠ 0 := by
    by_contra h; exact hb (by
      rw [show c1_y P b = 0 from MvPolynomial.ext _ _ fun a =>
        not_not.1 fun e => h ⟨a, e⟩, map_zero])
  have h := hP (c1_Y P a b ▸ ha); rw [c1_v] at h; simpa [Finsupp.weight_apply] using h
private noncomputable def monomsOfDeg (n D : ℕ) : Finset (Fin n →₀ ℕ) :=
  ((Fintype.piFinset fun _ : Fin n => Finset.range (D + 1)).map
    ⟨Finsupp.equivFunOnFinite.symm, Finsupp.equivFunOnFinite.symm.injective⟩).filter
    (fun μ => Finsupp.weight 1 μ = D)
private lemma mem_monomsOfDeg {n D : ℕ} (μ : Fin n →₀ ℕ) :
    μ ∈ monomsOfDeg n D ↔ Finsupp.weight 1 μ = D := by
  simp only [monomsOfDeg, Finset.mem_filter, Finset.mem_map, Fintype.mem_piFinset,
    Finset.mem_range, Function.Embedding.coeFn_mk]
  refine ⟨And.right, fun h => ⟨⟨μ, fun j => Nat.lt_succ_of_le ?_, Finsupp.ext fun _ => rfl⟩, h⟩⟩
  rw [← h, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simpa using Finset.single_le_sum (f := fun i => μ i) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)
private lemma c1_i {n d : ℕ} (u : Fin n →₀ ℕ) (h : Finsupp.weight 1 u = d) :
    (c1_m u (1 : ℂ)).IsHomogeneous d := fun v hv => by
  rw [MvPolynomial.coeff_monomial] at hv; split_ifs at hv with e
  · exact e ▸ h
  · exact False.elim (hv rfl)
private lemma c1_j {n : ℕ} (s u : Fin n →₀ ℕ) (p : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.coeff u (c1_m s 1 * p) = if s ≤ u then MvPolynomial.coeff (u - s) p else 0 := by
  rw [MvPolynomial.coeff_mul]; split_ifs with h
  · rw [Finset.sum_eq_single (s, u - s)]
    · simp
    · intro x hx hn; rw [Finset.mem_antidiagonal] at hx; by_cases hs : x.1 = s
      · exact False.elim (hn (Prod.ext hs (by subst hs; rw [← hx, add_tsub_cancel_left])))
      · simp [Ne.symm hs]
    · exact fun hn => False.elim (hn (Finset.mem_antidiagonal.2 (add_tsub_cancel_of_le h)))
  · refine Finset.sum_eq_zero fun x hx => ?_; rw [Finset.mem_antidiagonal] at hx
    by_cases hs : x.1 = s
    · exact False.elim (h (hs ▸ hx ▸ le_self_add))
    · simp [Ne.symm hs]
private lemma c1_r {n d D : ℕ} {f : MvPolynomial (Fin n) ℂ} (hf : f.IsHomogeneous d) :
    c1_H D f = if d = D then f else 0 := by
  ext u; rw [MvPolynomial.coeff_homogeneousComponent, Finsupp.degree_eq_weight_one]
  by_cases hc : MvPolynomial.coeff u f = 0
  · split_ifs <;> simp [hc]
  · have := hf hc; split_ifs with h1 h2 h2
    exacts [rfl, False.elim (h2 (this.symm.trans h1)), False.elim (h1 (this.trans h2)), rfl]
private lemma c1_t {n : ℕ} (A : Set (MvPolynomial (Fin n) ℂ))
    (hA : ∀ f ∈ A, ∃ d, f.IsHomogeneous d) {q : MvPolynomial (Fin n) ℂ} (hq : q ∈ Ideal.span A)
    (D : ℕ) : c1_H D q ∈ Submodule.span ℂ {g | ∃ f d s,
      f ∈ A ∧ f.IsHomogeneous d ∧ d ≤ D ∧ Finsupp.weight 1 s = D - d ∧ g = c1_m s 1 * f} := by
  induction hq using Submodule.span_induction generalizing D with
  | mem f hf =>
    rcases hA f hf with ⟨d, hd⟩; rw [c1_r hd]; split_ifs with h
    · subst h; exact Submodule.subset_span ⟨f, d, 0, hf, hd, le_rfl, by simp, by simp⟩
    · exact Submodule.zero_mem _
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ (h1 D) (h2 D)
  | smul r p _ hp =>
    rw [smul_eq_mul, ← MvPolynomial.support_sum_monomial_coeff r, Finset.sum_mul, map_sum]
    refine Submodule.sum_mem _ fun s _ => ?_
    rw [show c1_m s (MvPolynomial.coeff s r) * p = MvPolynomial.coeff s r • (c1_m s 1 * p) by
      simp [MvPolynomial.monomial_eq, Algebra.smul_def, mul_assoc], map_smul]
    refine Submodule.smul_mem _ _ ?_; let k : ℕ := Finsupp.weight 1 s
    have sb {u : Fin n →₀ ℕ} (h : s ≤ u) : k + Finsupp.weight (1 : Fin n → ℕ) (u - s) =
        Finsupp.weight (1 : Fin n → ℕ) u := by
      simpa [k] using congr_arg (Finsupp.weight (1 : Fin n → ℕ)) (add_tsub_cancel_of_le h)
    have cm : c1_H D (c1_m s 1 * p) = if k ≤ D then c1_m s 1 * c1_H (D - k) p else 0 := by
      have f1 : (fun _ : Fin n => (1 : ℕ)) = 1 := rfl
      ext u; simp only [MvPolynomial.coeff_homogeneousComponent, Finsupp.degree_eq_weight_one, f1]
      by_cases h : s ≤ u
      · have hu := sb h; split_ifs with h1 h2 h2 <;>
          simp only [c1_j, if_pos h, MvPolynomial.coeff_homogeneousComponent,
            Finsupp.degree_eq_weight_one, f1, MvPolynomial.coeff_zero]
        · exact (if_pos (by omega)).symm
        · omega
        · exact (if_neg (by omega)).symm
      · split_ifs <;> simp [c1_j, h]
    rw [cm]; split_ifs with hk
    · refine Submodule.span_induction (fun _ ⟨f, d, t, hf, hd, el, ht, e⟩ => ?_) (by simp)
        (fun _ _ _ _ a b => by rw [mul_add]; exact Submodule.add_mem _ a b)
        (fun c _ _ a => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c a) (hp (D - k))
      rw [e, ← mul_assoc, MvPolynomial.monomial_mul, one_mul]
      exact Submodule.subset_span ⟨f, d, s + t, hf, hd, by omega,
        by rw [map_add]; change k + _ = _; omega, rfl⟩
    · exact Submodule.zero_mem _
private lemma c1_1 {α J : Type*} [Fintype α] [DecidableEq α] (v : J → α → ℂ) :
    Submodule.span ℂ (Set.range v) = ⊤ ↔
      ∃ g : α → J, (Matrix.of fun r c : α => v (g c) r).det ≠ 0 := by
  refine ⟨fun hs => ?_, fun ⟨g, hd⟩ => eq_top_iff.2 fun u _ => ?_⟩
  · rcases exists_linearIndependent ℂ (Set.range v) with ⟨B, bs, bp, bl⟩
    have hf := bl.setFinite; rw [hs] at bp
    let ic : hf.toFinset → B := fun x => ⟨x.1, hf.mem_toFinset.1 x.2⟩
    let b : Module.Basis hf.toFinset ℂ (α → ℂ) := Module.Basis.mk
      (bl.comp ic fun _ _ h => Subtype.ext (congr_arg (Subtype.val : B → α → ℂ) h))
      (by rw [show Set.range (Subtype.val ∘ ic) = B by ext u; simp [ic], bp])
    have e : α ≃ hf.toFinset := Fintype.equivOfCardEq
      ((Module.finrank_fintype_fun_eq_card ℂ).symm.trans (Module.finrank_eq_card_basis b))
    choose g hg using fun c => bs (hf.mem_toFinset.1 (e c).2)
    have li : LinearIndependent ℂ (fun c => v (g c)) := by
      rw [show (fun c => v (g c)) = fun c => b (e c) by ext c r; simp [b, ic, hg c]]
      exact b.linearIndependent.comp e e.injective
    refine ⟨g, fun hd => ?_⟩; rcases Matrix.exists_mulVec_eq_zero_iff.2 hd with ⟨w, hw, h0⟩
    refine hw (funext (Fintype.linearIndependent_iff.1 li w (funext fun r => ?_)))
    simpa [Matrix.mulVec, dotProduct, mul_comm] using congr_fun h0 r
  · rcases (LinearMap.injective_iff_surjective.1 (LinearMap.ker_eq_bot.1
      ((Submodule.eq_bot_iff _).2 fun w hw => not_not.1 fun hn =>
        hd (Matrix.exists_mulVec_eq_zero_iff.1 ⟨w, hn, hw⟩))) :
      Function.Surjective (Matrix.of fun r c => v (g c) r).mulVecLin) u with ⟨w, rfl⟩
    rw [show (Matrix.of fun r c => v (g c) r).mulVecLin w = ∑ c, w c • v (g c) from
      funext fun r => by simp [Matrix.mulVec, dotProduct, mul_comm]]
    exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g c, rfl⟩)
private lemma multihomog_proj_elim {ι : Type*} {m n : ℕ} (w : ι → Fin m → ℕ)
    (S : Set (MvPolynomial (Fin m ⊕ Fin n) ℂ)) (hS : ∀ P ∈ S, (∃ deg : ι → ℕ,
        ∀ i : ι, MvPolynomial.IsWeightedHomogeneous (Sum.elim (w i) 0) P (deg i)) ∧
      ∃ dy : ℕ, MvPolynomial.IsWeightedHomogeneous (Sum.elim 0 1) P dy) :
    ∃ T : Set (MvPolynomial (Fin m) ℂ), (∀ Q ∈ T, ∃ deg : ι → ℕ, IsMultiHomog w Q deg) ∧
      ∀ x : Fin m → ℂ, (∃ y : Fin n → ℂ, y ≠ 0 ∧ ∀ P ∈ S, MvPolynomial.eval (Sum.elim x y) P = 0) ↔
        ∀ Q ∈ T, MvPolynomial.eval x Q = 0 := by
  classical
  let G (D : ℕ) := {t : MvPolynomial (Fin m ⊕ Fin n) ℂ × ℕ × (Fin n →₀ ℕ) //
    t.1 ∈ S ∧ c1_w (Sum.elim 0 1) t.1 t.2.1 ∧ t.2.1 ≤ D ∧ Finsupp.weight 1 t.2.2 = D - t.2.1}
  let E (D : ℕ) (r : monomsOfDeg n D) (t : G D) : MvPolynomial (Fin m) ℂ :=
    if t.1.2.2 ≤ r.1 then c1_y t.1.1 (r.1 - t.1.2.2) else 0
  let F (D : ℕ) (g : monomsOfDeg n D → G D) := (Matrix.of fun r c => E D r (g c)).det
  refine ⟨{Q | ∃ D g, Q = F D g}, ?_, fun x => ?_⟩
  · rintro _ ⟨D, g, rfl⟩; choose cd kd using fun c => (hS (g c).1.1 (g c).2.1).1
    refine ⟨fun i => ∑ c, cd c i, c1_Z _ cd fun r c i => ?_⟩
    change c1_w (w i) (E D r (g c)) _; simp only [E]; split_ifs
    · intro a ha; have h := kd c i (c1_Y (g c).1.1 a _ ▸ ha)
      rw [c1_v] at h; simpa [Finsupp.weight_apply] using h
    · exact MvPolynomial.isWeightedHomogeneous_zero ℂ _ _
  · have kp (D : ℕ) (g : monomsOfDeg n D → G D) : c1_e x (F D g) =
        (Matrix.of fun r c : monomsOfDeg n D =>
          MvPolynomial.coeff r.1 (c1_m (g c).1.2.2 1 * c1_F x (g c).1.1)).det := by
      simp only [F, RingHom.map_det, RingHom.mapMatrix_apply]; congr 1; ext r c
      simp only [Matrix.map_apply, Matrix.of_apply, E, c1_j]; split_ifs <;> simp [c1_z]
    suffices hn : (¬∃ y, y ≠ 0 ∧ ∀ P ∈ S, c1_e (Sum.elim x y) P = 0) ↔
        ∃ D g, c1_e x (F D g) ≠ 0 from
      ⟨fun hy _ ⟨D, g, e⟩ => not_not.1 fun h => hn.2 ⟨D, g, e ▸ h⟩ hy,
       fun h => not_not.1 fun hy => let ⟨D, g, hg⟩ := hn.1 hy; hg (h _ ⟨D, g, rfl⟩)⟩
    let A := c1_F x '' S; let I := Ideal.span A; have ah : ∀ f ∈ A, ∃ d, f.IsHomogeneous d := by
      rintro _ ⟨P, hP, rfl⟩; exact let ⟨d, hd⟩ := (hS P hP).2; ⟨d, c1_h x hd⟩
    trans ∃ D, ∀ u ∈ monomsOfDeg n D, c1_m u (1 : ℂ) ∈ I
    · refine ⟨fun ny => ?_, fun ⟨D, hD⟩ ⟨y, hy, ha⟩ => ?_⟩
      · have hr : ∀ j : Fin n, ∃ k : ℕ, (c1_X j : MvPolynomial (Fin n) ℂ) ^ k ∈ I := fun j => by
          change c1_X j ∈ I.radical
          rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (k := ℂ) (K := ℂ)]; intro y hy
          have h0 : y = 0 := not_not.1 fun hn => ny ⟨y, hn, fun P hP => by
            rw [← c1_0]; simpa using hy _ (Ideal.subset_span ⟨P, hP, rfl⟩)⟩
          simp [h0]
        choose k hk using hr; let K := Finset.univ.sup k + 1
        refine ⟨n * K + 1, fun u hu => ?_⟩; rw [mem_monomsOfDeg] at hu
        have ⟨j, hj⟩ : ∃ j, K ≤ u j := by
          by_contra h; have : Finsupp.weight 1 u ≤ n * K := by
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
            simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
              le_of_not_ge fun e => h ⟨j, e⟩
          omega
        have hl : k j ≤ K := Nat.le_succ_of_le (Finset.le_sup (Finset.mem_univ j))
        have hs : Finsupp.single j K ≤ u := fun i => by
          rcases eq_or_ne i j with rfl | e <;> simp_all
        rw [← add_tsub_cancel_of_le hs, ← one_mul (1 : ℂ), ← MvPolynomial.monomial_mul,
          ← MvPolynomial.X_pow_eq_monomial, show K = k j + (K - k j) by omega, pow_add, mul_assoc]
        exact I.mul_mem_right _ (hk j)
      · rcases Function.ne_iff.1 hy with ⟨j, hj⟩
        have h0 : c1_e y (c1_m (Finsupp.single j D) 1) = 0 := Submodule.span_induction
          (by rintro _ ⟨P, hP, rfl⟩; rw [c1_0]; exact ha P hP) (by simp)
          (fun _ _ _ _ a b => by simp [a, b]) (fun _ _ _ a => by simp [a])
          (hD _ ((mem_monomsOfDeg _).2 (by simp [Finsupp.weight_apply])))
        rw [← MvPolynomial.X_pow_eq_monomial, map_pow, MvPolynomial.eval_X] at h0
        exact pow_ne_zero D hj h0
    · refine exists_congr fun D => ?_
      let v (t : G D) (r : monomsOfDeg n D) := MvPolynomial.coeff r.1 (c1_m t.1.2.2 1 * c1_F x
        t.1.1)
      simp only [kp]; rw [← c1_1 v]; refine ⟨fun hD => eq_top_iff.2 fun u _ => ?_, ?_⟩
      · let L : MvPolynomial (Fin n) ℂ →ₗ[ℂ] monomsOfDeg n D → ℂ :=
          ⟨⟨fun q r => MvPolynomial.coeff r.1 q, fun _ _ => funext fun _ => by simp⟩,
            fun _ _ => funext fun _ => by simp⟩
        rw [show u = ∑ r : monomsOfDeg n D, u r • L (c1_m r.1 1) from funext fun r₀ => by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, L, LinearMap.coe_mk,
            AddHom.coe_mk, MvPolynomial.coeff_monomial]
          rw [Finset.sum_eq_single r₀]
          · simp
          · intro r _ h; rw [if_neg fun e => h (Subtype.ext e), mul_zero]
          · simp]
        refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_
        have sp := c1_t A ah (hD r.1 r.2) D
        rw [c1_r (c1_i r.1 ((mem_monomsOfDeg _).1 r.2)), if_pos rfl] at sp
        have hm : L (c1_m r.1 1) ∈ Submodule.map L (Submodule.span ℂ _) := ⟨_, sp, rfl⟩
        rw [Submodule.map_span] at hm; refine Submodule.span_induction ?_ (Submodule.zero_mem _)
          (fun _ _ _ _ => Submodule.add_mem _) (fun c _ _ h => Submodule.smul_mem _ c h) hm
        rintro _ ⟨_, ⟨_, d, s, ⟨P, hP, rfl⟩, fd, el, hs, rfl⟩, rfl⟩
        rcases (hS P hP).2 with ⟨dy, hdy⟩; by_cases hz : c1_F x P = 0
        · simp [hz]
        · have ⟨b, hb⟩ : ∃ b, MvPolynomial.coeff b (c1_F x P) ≠ 0 := by
            by_contra h; exact hz (MvPolynomial.ext _ _ fun b => not_not.1 fun e => h ⟨b, e⟩)
          have : dy = d := (c1_h x hdy hb).symm.trans (fd hb); subst this
          exact Submodule.subset_span ⟨⟨(P, dy, s), hP, hdy, el, hs⟩, rfl⟩
      · intro ht a ha; suffices ∀ u ∈ Submodule.span ℂ (Set.range v),
            (∑ r : monomsOfDeg n D, c1_m r.1 (u r)) ∈ I by
          have hm := this (fun r => if r = ⟨a, ha⟩ then 1 else 0) (ht ▸ Submodule.mem_top)
          rwa [Finset.sum_eq_single ⟨a, ha⟩ (fun _ _ h => by simp [h]) (by simp), if_pos rfl] at hm
        intro u hu; refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by
            rw [show (∑ r : monomsOfDeg n D, c1_m r.1 ((a + b) r)) =
              (∑ r, c1_m r.1 (a r)) + ∑ r, c1_m r.1 (b r) by
              simp [Finset.sum_add_distrib]]
            exact I.add_mem ha hb)
          (fun z a _ ha => by
            rw [show (∑ r : monomsOfDeg n D, c1_m r.1 ((z • a) r)) =
              c1_C z * ∑ r, c1_m r.1 (a r) by simp [Finset.mul_sum, MvPolynomial.C_mul_monomial]]
            exact I.mul_mem_left _ ha) hu
        rintro _ ⟨t, rfl⟩; have hh : (c1_m t.1.2.2 1 * c1_F x t.1.1).IsHomogeneous D := by
          simpa [Nat.sub_add_cancel t.2.2.2.1] using (c1_i _ t.2.2.2.2).mul (c1_h x t.2.2.1)
        convert I.mul_mem_left (c1_m t.1.2.2 1) (Ideal.subset_span ⟨t.1.1, t.2.1, rfl⟩) using 1
        ext b; simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, v]; by_cases hb : b
          ∈ monomsOfDeg n D
        · rw [Finset.sum_eq_single ⟨b, hb⟩]
          · simp
          · intro r _ h; rw [if_neg fun e : r.1 = b => h (Subtype.ext e)]
          · simp
        · rw [Finset.sum_eq_zero fun r _ => if_neg fun e : r.1 = b => hb (e ▸ r.2)]
          exact (not_not.1 fun hn => hb ((mem_monomsOfDeg _).2 (hh hn))).symm
private lemma exists_not_mem_iUnion_lipschitz_complex {ι : Type*} [Finite ι]
    (R : ι → ℝ) (K : ι → NNReal) (f : ι → ℂ → ℂ × ℂ)
    (hf : ∀ i : ι, LipschitzWith (K i) ((Metric.closedBall (0 : ℂ) (R i)).domRestrict (f i)))
    (hR : ∀ i : ι, 0 ≤ R i) : ∀ (c : ℂ × ℂ) (ε : ℝ), 0 < ε →
      ∃ w ∈ Metric.ball c ε, w ∉ ⋃ i : ι, f i '' Metric.closedBall 0 (R i) := by
  classical
  let _ := Fintype.ofFinite ι; intro c e he; let d := e / 4; have hd : 0 < d := by positivity
  let r (i : ι) := R i + 1; have hr (i) : 0 < r i := by linarith [hR i]
  let M : ℕ := Finset.univ.sup (fun i => ⌈4 * (K i : ℝ) * r i / d⌉₊ + 1)
  let N : ℕ := Fintype.card ι * (2 * M + 1) ^ 2 + 1
  have np : 0 < N := Nat.succ_pos _; have nr : (0 : ℝ) < N := Nat.cast_pos.2 np
  let q (a : Fin 4 → Fin N) (k : Fin 4) : ℂ := ((d * a k / N : ℝ) : ℂ)
  let g (a : Fin 4 → Fin N) : ℂ × ℂ :=
    (c.1 + (q a 0 + q a 1 * Complex.I), c.2 + (q a 2 + q a 3 * Complex.I))
  have sp {a b} (ab : a ≠ b) : d / N ≤ dist (g a) (g b) := by
    rcases Function.ne_iff.1 ab with ⟨k, hk⟩; have h1 : (1 : ℝ) ≤ |(a k : ℝ) - b k| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 fun h : (a k : ℤ) = b k =>
        hk (Fin.ext (Int.ofNat.inj h)))
    have hc : d / N ≤ |d * a k / N - d * b k / N| := by
      rw [show d * a k / N - d * b k / N = d / N * (a k - b k) by ring, abs_mul,
        abs_of_pos (div_pos hd nr)]
      exact le_mul_of_one_le_right (by positivity) h1
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]; fin_cases k
    · exact (hc.trans (by simpa [g, q] using
        Complex.abs_re_le_norm ((g a).1 - (g b).1))).trans (le_max_left _ _)
    · exact (hc.trans (by simpa [g, q] using
        Complex.abs_im_le_norm ((g a).1 - (g b).1))).trans (le_max_left _ _)
    · exact (hc.trans (by simpa [g, q] using
        Complex.abs_re_le_norm ((g a).2 - (g b).2))).trans (le_max_right _ _)
    · exact (hc.trans (by simpa [g, q] using
        Complex.abs_im_le_norm ((g a).2 - (g b).2))).trans (le_max_right _ _)
  have bl (a) : g a ∈ c1_b c e := by
    have hb (x y : Fin 4) : ‖q a x + q a y * Complex.I‖ < e := by
      have hl (k) : ‖q a k‖ ≤ d := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_iff₀ nr]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (a k).2.le) hd.le
      exact (norm_add_le _ _).trans_lt
        (by simp only [norm_mul, Complex.norm_I, mul_one]; dsimp [d] at *; linarith [hl x, hl y])
    rw [c1_b, Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    simpa [dist_eq_norm, g] using ⟨hb 0 1, hb 2 3⟩
  by_contra cv
  choose u p tp fe using fun a : Fin 4 → Fin N => show ∃ i, ∃ z ∈ c1_c 0 (R i), f i z = g a by
    simpa using not_not.1 fun h => cv ⟨g a, bl a, h⟩
  let S := M * N; let I := Finset.Icc (-(S : ℤ)) S; let v (a : Fin 4 → Fin N) : ι × ℤ × ℤ :=
    (u a, ⌊(p a).re / r (u a) * S⌋, ⌊(p a).im / r (u a) * S⌋)
  have fl (i) {t : ℝ} (ht : |t| ≤ r i) : ⌊t / r i * S⌋ ∈ I := by
    rcases abs_le.1 ht with ⟨h1, h2⟩
    refine Finset.mem_Icc.2 ⟨Int.le_floor.2 ?_, Int.floor_le_iff.2 ?_⟩
    · rw [Int.cast_neg, Int.cast_natCast, show -(S : ℝ) = -1 * S by ring]
      exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (hr i)).2 (by linarith)) S.cast_nonneg
    · exact (mul_le_mul_of_nonneg_right ((div_le_one (hr i)).2 h2) S.cast_nonneg).trans_lt
        (by push_cast; linarith)
  have bm (a) : v a ∈ Finset.univ ×ˢ I ×ˢ I := by
    have hz : ‖p a‖ ≤ r (u a) := by linarith [show ‖p a‖ ≤ R (u a) by simpa using tp a]
    exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_product.2
      ⟨fl _ ((Complex.abs_re_le_norm _).trans hz), fl _ ((Complex.abs_im_le_norm _).trans hz)⟩⟩
  have ij : Set.InjOn v (Finset.univ : Finset (Fin 4 → Fin N)) :=
    fun a _ b _ ab => not_not.1 fun en => by
    have hi : u a = u b := congr_arg Prod.fst ab; let i := u a
    have lo : d / N ≤ (K i : ℝ) * dist (p a) (p b) := (sp en).trans (by
      rw [← fe a, show g b = f i (p b) by dsimp [i]; rw [hi, fe b]]
      exact (hf i).dist_le_mul ⟨_, tp a⟩ ⟨_, by dsimp [i]; rw [hi]; exact tp b⟩)
    have hM : ⌈4 * (K i : ℝ) * r i / d⌉₊ + 1 ≤ M :=
      Finset.le_sup (f := fun j => ⌈4 * (K j : ℝ) * r j / d⌉₊ + 1) (Finset.mem_univ i)
    have hMp : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
    have ps : (0 : ℝ) < S := by simp only [S, Nat.cast_mul]; positivity
    have bd {x y : ℝ} (eq : ⌊x / r i * S⌋ = ⌊y / r i * S⌋) : |x - y| ≤ r i / S := by
      have h1 := Int.floor_le (x / r i * S); have h2 := Int.lt_floor_add_one (x / r i * S)
      have h3 := Int.floor_le (y / r i * S); have h4 := Int.lt_floor_add_one (y / r i * S)
      rw [eq] at h1 h2; have ha : |(x - y) * (S / r i)| ≤ 1 := by
        rw [show (x - y) * (S / r i) = x / r i * S - y / r i * S by ring]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      rw [abs_mul, abs_of_pos (div_pos ps (hr i)), mul_div_assoc', div_le_iff₀ (hr i), one_mul]
        at ha
      rwa [le_div_iff₀ ps]
    have er := bd (show ⌊(p a).re / r i * S⌋ = ⌊(p b).re / r i * S⌋ by
      simpa [v, i, ← hi] using congr_arg (Prod.fst ∘ Prod.snd) ab)
    have mi := bd (show ⌊(p a).im / r i * S⌋ = ⌊(p b).im / r i * S⌋ by
      simpa [v, i, ← hi] using congr_arg (Prod.snd ∘ Prod.snd) ab)
    have dp : dist (p a) (p b) ≤ 2 * r i / S := by
      rw [dist_eq_norm]; simpa only [Complex.sub_re, Complex.sub_im,
        show 2 * r i / S = r i / S + r i / S by ring] using
        (Complex.norm_le_abs_re_add_abs_im (p a - p b)).trans (add_le_add er mi)
    have hKm : 4 * (K i : ℝ) * r i < M * d := (div_lt_iff₀ hd).1
      ((Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_of_succ_le hM))
    have el : d / N ≤ 2 * (K i : ℝ) * r i / (M * N) := by
      simpa [S, mul_div_assoc, mul_left_comm, mul_comm] using
        lo.trans (mul_le_mul_of_nonneg_left dp (K i).2)
    rw [div_le_div_iff₀ nr (mul_pos hMp nr)] at el
    have : 0 ≤ (K i : ℝ) * r i := mul_nonneg (K i).2 (hr i).le; nlinarith
  have hc := Finset.card_le_card_of_injOn v (fun a _ => bm a) ij
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Finset.card_product, I,
    Int.card_Icc, show (↑S + 1 - -(↑S : ℤ)).toNat = 2 * S + 1 by omega] at hc
  have h1 : 2 * S + 1 ≤ (2 * M + 1) * N := by dsimp [S]; nlinarith
  have h2 := (Nat.mul_le_mul_left (Fintype.card ι) (Nat.mul_le_mul h1 h1)).trans_eq
    (show Fintype.card ι * ((2 * M + 1) * N * ((2 * M + 1) * N)) =
      Fintype.card ι * (2 * M + 1) ^ 2 * N ^ 2 by ring)
  have h3 : Fintype.card ι * (2 * M + 1) ^ 2 * N ^ 2 < N ^ 4 :=
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos np 2)).trans_le
      (by calc N * N ^ 2 = 1 * N ^ 3 := by ring
        _ ≤ N * N ^ 3 := Nat.mul_le_mul_right _ np
        _ = N ^ 4 := by ring)
  omega
private lemma exists_lipschitz_of_differentiableOn_closedBall {R : ℝ} {U : Set ℂ}
    {f : ℂ → ℂ × ℂ} (hU : IsOpen U) (hsub : Metric.closedBall (0 : ℂ) R ⊆ U)
    (hf : DifferentiableOn ℂ f U) :
    ∃ K : NNReal, LipschitzWith K ((Metric.closedBall (0 : ℂ) R).domRestrict f) := by
  have hd1 : c1_D (Prod.fst ∘ f) U := fun z hz =>
    ((hf z hz).differentiableAt (hU.mem_nhds hz)).fst.differentiableWithinAt
  have hd2 : c1_D (Prod.snd ∘ f) U := fun z hz =>
    ((hf z hz).differentiableAt (hU.mem_nhds hz)).snd.differentiableWithinAt
  rcases (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
      (((hd1.deriv hU).continuousOn.norm.add (hd2.deriv hU).continuousOn.norm).mono hsub) with
    ⟨B, hB⟩
  refine ⟨⟨max B 0, le_max_right _ _⟩, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have hb (g : ℂ → ℂ) (hg : c1_D g U) (hle : ∀ z ∈ c1_c 0 R, ‖deriv g z‖ ≤ max B 0) :
      ‖g x.1 - g y.1‖ ≤ max B 0 * ‖x.1 - y.1‖ :=
    (convex_closedBall 0 R).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (hg z (hsub hz)).differentiableAt (hU.mem_nhds (hsub hz))) hle y.2 x.2
  have hz (z) (hz : z ∈ c1_c 0 R) : ‖deriv (Prod.fst ∘ f) z‖ + ‖deriv (Prod.snd ∘ f) z‖ ≤
      max B 0 := by
    exact (Real.le_norm_self _).trans ((hB z hz).trans (le_max_left _ _))
  rw [Prod.dist_eq, Subtype.dist_eq]; simp only [Set.domRestrict_apply, dist_eq_norm]; exact max_le
    (hb _ hd1 fun z h => (le_add_of_nonneg_right (norm_nonneg _)).trans (hz z h))
    (hb _ hd2 fun z h => (le_add_of_nonneg_left (norm_nonneg _)).trans (hz z h))
private lemma bihol_factor {τ : ℂ → ℂ} (hτ : AnalyticAt ℂ τ 0) (hτ0 : τ 0 = 0)
    (hτ' : deriv τ 0 ≠ 0) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧ (∀ᶠ z in nhds 0, τ z = z * u z) ∧
      Filter.Tendsto τ (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
  have ht : analyticOrderAt τ 0 ≠ ⊤ := fun h => hτ' (by simp [Filter.EventuallyEq.deriv_eq
    (c1_T.1 h)])
  rcases (hτ.analyticOrderAt_eq_natCast (n := analyticOrderNatAt τ 0)).1 (c1_N ht).symm
    with ⟨u, hu, hu0, hv⟩
  have h1 : analyticOrderNatAt τ 0 = 1 := by
    rcases e : analyticOrderNatAt τ 0 with _ | _ | k
    · exact False.elim (hτ.analyticOrderAt_eq_zero.1 (by rw [← c1_N ht, e]; rfl) hτ0)
    · rfl
    · refine False.elim (hτ' ?_)
      have hv' : τ =ᶠ[nhds 0] fun z => z ^ (k + 2) * u z := by
        filter_upwards [hv] with z hz; simpa [e] using hz
      have hd := (show HasDerivAt (fun z : ℂ => z ^ (k + 2)) 0 0 by
        simpa using hasDerivAt_pow (k + 2) (0 : ℂ)).mul hu.differentiableAt.hasDerivAt
      simpa using hv'.deriv_eq.trans hd.deriv
  have hv' : ∀ᶠ z in nhds 0, τ z = z * u z := by filter_upwards [hv] with z hz; simpa [h1] using hz
  refine ⟨u, hu, hu0, hv', tendsto_nhdsWithin_iff.2
    ⟨(show Filter.Tendsto τ (nhds 0) (nhds 0) by simpa [hτ0] using
      hτ.continuousAt.tendsto).mono_left c1_l, ?_⟩⟩
  filter_upwards [c1_W, c1_l (hv'.and (hu.continuousAt.eventually_ne hu0))] with z hz ⟨e, hn⟩
  exact e.symm ▸ mul_ne_zero hz hn
private lemma analyticAt_zpow_of_ne {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hf0 : f 0 ≠ 0)
    (k : ℤ) : AnalyticAt ℂ (fun z => f z ^ k) 0 := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simp only [zpow_natCast]; exact hf.pow n
  · simp only [zpow_neg, zpow_natCast]; exact (hf.pow n).inv (pow_ne_zero n hf0)
private lemma analyticOrderAt_comp_bihol {f τ : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hτ : AnalyticAt ℂ τ 0) (hτ0 : τ 0 = 0) (hτ' : deriv τ 0 ≠ 0) :
    analyticOrderAt (f ∘ τ) 0 = analyticOrderAt f 0 := by
  rcases bihol_factor hτ hτ0 hτ' with ⟨u, hu, hu0, hv, -⟩
  have ht0 : Filter.Tendsto τ (nhds 0) (nhds 0) := by simpa [hτ0] using hτ.continuousAt.tendsto
  by_cases ht : analyticOrderAt f 0 = ⊤
  · rw [ht]; exact c1_T.2 (ht0.eventually (c1_T.1 ht))
  · have hn : analyticOrderAt f 0 = (analyticOrderNatAt f 0 : ℕ∞) := (c1_N ht).symm
    rcases hf.analyticOrderAt_eq_natCast.1 hn with ⟨g, hg, hg0, hfg⟩
    rw [hn, ((show c1_a f (τ 0) by rwa [hτ0]).comp hτ).analyticOrderAt_eq_natCast]
    refine ⟨fun z => u z ^ analyticOrderNatAt f 0 * g (τ z), (hu.pow _).mul ((show c1_a g (τ 0)
      by rwa [hτ0]).comp hτ),
      mul_ne_zero (pow_ne_zero _ hu0) (by rwa [hτ0]), ?_⟩
    filter_upwards [hv, ht0.eventually hfg] with z h1 h2
    simp only [Function.comp_apply, sub_zero, smul_eq_mul] at h2 ⊢; rw [h2, h1, mul_pow, mul_assoc]
private lemma exists_analytic_local_inverse {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0)
    (hφ0 : φ 0 = 0) (hφ' : deriv φ 0 ≠ 0) : ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = 0 ∧
      (∀ᶠ z in nhds 0, ψ (φ z) = z) ∧ (∀ᶠ w in nhds 0, φ (ψ w) = w) := by
  have hs := hφ.hasStrictDerivAt; let ψ := hs.localInverse φ (deriv φ 0) 0 hφ'
  have hl := hs.eventually_left_inverse hφ'
  have hr : ∀ᶠ w in nhds 0, φ (ψ w) = w := hφ0 ▸ hs.eventually_right_inverse hφ'
  have h0 : ψ 0 = 0 := by simpa [ψ, hφ0] using hl.self_of_nhds
  have hc : Filter.Tendsto ψ (nhds 0) (nhds 0) := by
    have hi := hs.to_localInverse hφ'; rw [hφ0] at hi
    simpa [ψ, h0] using hi.hasDerivAt.continuousAt.tendsto
  have hd : ∀ᶠ w in nhds 0, DifferentiableAt ℂ ψ w := by
    filter_upwards [hc.eventually (hφ.eventually_analyticAt.and
      ((hφ.deriv.continuousAt.eventually_ne hφ').and hl.eventually_nhds)), hr] with w ⟨a, b, c⟩ e
    exact (e ▸ a.hasStrictDerivAt.to_local_left_inverse b c).hasDerivAt.differentiableAt
  rcases c1_E.1 hd with ⟨r, rp, db⟩
  exact ⟨ψ, DifferentiableOn.analyticAt (fun _ h => (db h).differentiableWithinAt)
    (c1_u 0 rp), h0, hl, hr⟩
private lemma exists_analytic_mth_root {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) {m : ℕ} (hm : 1 ≤ m)
    {c₀ : ℂ} (hc : c₀ ^ m = f 0) (hf0 : f 0 ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = c₀ ∧ ∀ᶠ z in nhds 0, g z ^ m = f z := by
  have k0 : c₀ ≠ 0 := fun h => hf0 (by rw [← hc, h, zero_pow (by omega)])
  have hd : HasDerivAt (fun u => (c₀ + u) ^ m - f 0) ((m : ℂ) * (c₀ + 0) ^ (m - 1) * 1) 0 :=
    (((hasDerivAt_id (0 : ℂ)).const_add c₀).pow m).sub_const _
  have h' : deriv (fun u => (c₀ + u) ^ m - f 0) 0 ≠ 0 := by
    rw [hd.deriv, add_zero, mul_one]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) (pow_ne_zero _ k0)
  rcases exists_analytic_local_inverse (((c1_k.add analyticAt_id).pow m).sub c1_k)
    (by simp [hc]) h' with ⟨ψ, hg, g0, -, hr⟩
  have hs : c1_a (fun z => f z - f 0) 0 := hf.sub c1_k
  refine ⟨fun z => c₀ + ψ (f z - f 0), c1_k.add
    (AnalyticAt.comp (by simpa using hg) hs), by simp [g0], ?_⟩
  filter_upwards [hs.continuousAt.tendsto.eventually (by simpa using hr)] with z hz
  exact sub_left_inj.1 hz
private lemma finset_mem_of_coe {α : Type*} {F : Finset α} {S : Set α}
    (h : (F : Set α) = S) {x : α} (hx : x ∈ F) : x ∈ S := h ▸ Finset.mem_coe.2 hx
private lemma finset_mem_of_set {α : Type*} {F : Finset α} {S : Set α}
    (h : (F : Set α) = S) {x : α} (hx : x ∈ S) : x ∈ F := Finset.mem_coe.1 (h.symm ▸ hx)
private abbrev c1_f := @finset_mem_of_coe
private lemma c1_I {z : ℂ} {f : ℂ → ℂ} (hf : c1_a f z) (ht : analyticOrderAt f z ≠ ⊤) :
    ∃ r > 0, ∀ u ∈ c1_b z r, u ≠ z → f u ≠ 0 := by
  simpa only [eventually_nhdsWithin_iff, c1_E, Set.mem_compl_iff,
    Set.mem_singleton_iff, Metric.mem_ball] using
    hf.eventually_eq_zero_or_eventually_ne_zero.resolve_left (ht ∘ c1_T.2)
private lemma c1_P {z : ℂ} {f : ℂ → ℂ} (hf : c1_a f z) (h0 : f z = 0)
    (ht : analyticOrderAt f z ≠ ⊤) : 1 ≤ analyticOrderNatAt f z :=
  Nat.one_le_iff_ne_zero.2 fun e => hf.analyticOrderAt_eq_zero.1 (by rw [← c1_N ht, e]; rfl) h0
private lemma c1_Q {f : ℂ → ℂ} {z : ℂ} (hf : c1_a f z) : c1_a (fun w => f (z + w)) 0 :=
  (show c1_a f (z + 0) by simpa using hf).comp (c1_k.add analyticAt_id)
private lemma c1_R {f : ℂ → ℂ} {z : ℂ} (hf : c1_a f z) (ht : analyticOrderAt f z ≠ ⊤) :
    analyticOrderAt (fun w => f (z + w)) 0 = analyticOrderAt f z := by
  have hn : analyticOrderAt f z = (analyticOrderNatAt f z : ℕ∞) := (c1_N ht).symm
  rcases hf.analyticOrderAt_eq_natCast.1 hn with ⟨u, hu, hu0, hv⟩
  rw [hn, (c1_Q hf).analyticOrderAt_eq_natCast]
  refine ⟨fun w => u (z + w), c1_Q hu, by simpa using hu0, ?_⟩
  have hc : ContinuousAt (fun w : ℂ => z + w) 0 := c1_g.add continuousAt_id
  filter_upwards [hc.tendsto.eventually (show ∀ᶠ y in nhds (z + 0), _ by simpa using hv)] with w hw
  simpa using hw
private lemma c1_U {r : ℝ} (hr : 0 < r) : ((r / 2 : ℝ) : ℂ) ∈ c1_b (0 : ℂ) r := by
  rw [c1_b, Metric.mem_ball, dist_zero_right, Complex.norm_real,
    Real.norm_of_nonneg (half_pos hr).le]
  exact half_lt_self hr
private lemma c1_L {R : ℝ} (hR : 0 < R) {h : ℂ → ℂ} (hh : ∀ z ∈ c1_c 0 R, c1_a h z)
    (F : Finset ℂ) (hFs : ∀ a ∈ F, a ∈ c1_b 0 R) (hFn : ∀ z ∈ c1_c 0 R, z ∉ F → h z ≠ 0)
    (hFo : ∀ a ∈ F, analyticOrderAt h a ≠ ⊤) : (∮ z in C((0 : ℂ), R), deriv h z / h z) =
      2 * Real.pi * Complex.I * ∑ a ∈ F, (analyticOrderNatAt h a : ℂ) := by
  classical
  induction F using Finset.induction_on generalizing h with
  | empty =>
    have hd : ∀ z ∈ c1_c 0 R, DifferentiableAt ℂ (fun w => deriv h w / h w) z := fun z hz =>
      (hh z hz).deriv.differentiableAt.div (hh z hz).differentiableAt (hFn z hz (by simp))
    simpa using Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le
      Set.countable_empty (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      fun z hz => hd z (c1_q hz.1)
  | @insert a F ha ih =>
    have ab := hFs a (Finset.mem_insert_self a F); let k := analyticOrderNatAt h a
    rcases ((hh a (c1_q ab)).analyticOrderAt_eq_natCast (n := k)).1
      (c1_N (hFo a (Finset.mem_insert_self a F))).symm with ⟨u, hu, u0, hv⟩
    let g (z : ℂ) := if z = a then u a else h z / (z - a) ^ k; have gu : g =ᶠ[nhds a] u := by
      filter_upwards [hv] with z hz; by_cases e : z = a
      · simp [g, e]
      · simp [g, e, hz, mul_div_cancel_left₀ _ (pow_ne_zero k (sub_ne_zero.2 e))]
    have hge {z} (hz : z ≠ a) : g =ᶠ[nhds z] fun w => h w / (w - a) ^ k :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) fun _ h => if_neg h
    have ga : ∀ z ∈ c1_c 0 R, c1_a g z := fun z hz => if e : z = a then e ▸ hu.congr gu.symm
      else ((hh z hz).div ((analyticAt_id.sub c1_k).pow k)
        (pow_ne_zero k (sub_ne_zero.2 e))).congr (hge e).symm
    have fh {z} (hz : z ∈ c1_c 0 R) (e : z ≠ a) : h =ᶠ[nhds z] fun w => (w - a) ^ k * g w := by
      filter_upwards [isOpen_ne.mem_nhds e] with w hw
      simp [g, hw, mul_div_cancel₀ _ (pow_ne_zero k (sub_ne_zero.2 hw))]
    have go {b} (hb : b ∈ F) : analyticOrderAt h b = analyticOrderAt g b := by
      have e : b ≠ a := fun r => ha (r ▸ hb); have hc := c1_q (hFs b (Finset.mem_insert_of_mem hb))
      have hp : c1_a (fun w => (w - a) ^ k) b := (analyticAt_id.sub c1_k).pow k
      rw [analyticOrderAt_congr (fh hc e)]
      change analyticOrderAt ((fun w => (w - a) ^ k) * g) b = _
      rw [analyticOrderAt_mul hp (ga b hc),
        hp.analyticOrderAt_eq_zero.2 (pow_ne_zero k (sub_ne_zero.2 e)), zero_add]
    have gn : ∀ z ∈ c1_c 0 R, z ∉ F → g z ≠ 0 := fun z hz hn => by
      by_cases e : z = a
      · simpa [g, e] using u0
      · simpa [g, e] using div_ne_zero (hFn z hz (by simp [e, hn]))
          (pow_ne_zero k (sub_ne_zero.2 e))
    have sp : ∀ z ∈ Metric.sphere 0 R, deriv h z / h z = (k : ℂ) * (z - a)⁻¹ + deriv g z / g z := by
      intro z hz; have hc := c1_S hz; have e : z ≠ a := fun r =>
        (Metric.mem_ball.1 ab).ne (by simpa [r] using Metric.mem_sphere.1 hz)
      have za := sub_ne_zero.2 e; have gz := gn z hc fun hf =>
        (Metric.mem_ball.1 (hFs z (Finset.mem_insert_of_mem hf))).ne (Metric.mem_sphere.1 hz)
      rw [(fh hc e).deriv_eq, (fh hc e).self_of_nhds]; rcases k with _ | n
      · simp
      · have hd : HasDerivAt (fun w => (w - a) ^ (n + 1) * g w)
            (((n + 1 : ℕ) : ℂ) * (z - a) ^ n * 1 * g z + (z - a) ^ (n + 1) * deriv g z) z :=
          (((hasDerivAt_id z).sub_const a).pow (n + 1)).mul (ga z hc).differentiableAt.hasDerivAt
        rw [hd.deriv, pow_succ]; have hn := pow_ne_zero n za; field_simp [za, hn, gz]; ring
    have i1 : CircleIntegrable (fun z => (k : ℂ) * (z - a)⁻¹) 0 R :=
      ContinuousOn.circleIntegrable hR.le fun z hz => (c1_g.mul
        ((continuousAt_id.sub c1_g).inv₀ (sub_ne_zero.2 fun r => (Metric.mem_ball.1 ab).ne (by
            change z = a at r; rw [← r]; exact Metric.mem_sphere.1 hz)))).continuousWithinAt
    have i2 : CircleIntegrable (fun z => deriv g z / g z) 0 R :=
      ContinuousOn.circleIntegrable hR.le fun z hz =>
        let hc := c1_S hz
        ((ga z hc).deriv.continuousAt.div (ga z hc).continuousAt (gn z hc fun hf =>
          (Metric.mem_ball.1 (hFs z (Finset.mem_insert_of_mem hf))).ne
            (Metric.mem_sphere.1 hz))).continuousWithinAt
    rw [circleIntegral.integral_congr hR.le sp, circleIntegral.integral_add i1 i2,
      circleIntegral.integral_const_mul, circleIntegral.integral_sub_inv_of_mem_ball ab,
      ih ga (fun b hb => hFs b (Finset.mem_insert_of_mem hb)) gn
        (fun b hb => go hb ▸ hFo b (Finset.mem_insert_of_mem hb)),
      Finset.sum_insert ha, show (∑ b ∈ F, (analyticOrderNatAt g b : ℂ)) =
        ∑ b ∈ F, (analyticOrderNatAt h b : ℂ) from Finset.sum_congr rfl fun b hb => by
        simp only [analyticOrderNatAt, go hb]]
    ring
private lemma c1_G {g : ℂ → ℂ} (hg : c1_a g 0) {e : ℕ}
    (ho : analyticOrderAt (fun z => g z - g 0) 0 = (e : ℕ∞)) {r0 : ℝ} (hr0 : 0 < r0) :
    ∃ R d : ℝ, 0 < R ∧ R < r0 ∧ 0 < d ∧ ∀ w ∈ c1_b (g 0) d,
      ∃ F : Finset ℂ, (F : Set ℂ) = {z ∈ c1_b 0 R | g z = w} ∧
        (∀ z ∈ F, analyticOrderAt (fun u => g u - w) z ≠ ⊤) ∧
        (∑ z ∈ F, analyticOrderNatAt (fun u => g u - w) z) = e := by
  have nt : analyticOrderAt (fun z => g z - g 0) 0 ≠ ⊤ := ho ▸ ENat.natCast_ne_top e
  rcases c1_E.1 hg.eventually_analyticAt with ⟨P, o1, a1⟩
  rcases c1_I (hg.sub c1_k) nt with ⟨Q, o2, hn2⟩
  have hm := lt_min hr0 (lt_min o1 o2); let R := min r0 (min P Q) / 2
  have hR : 0 < R := half_pos hm
  have R1 : R < P := (half_lt_self hm).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have aR : ∀ z ∈ c1_c 0 R, c1_a g z := fun _ h => a1 (lt_of_le_of_lt h R1)
  have nR : ∀ z ∈ c1_c 0 R, z ≠ 0 → g z ≠ g 0 := fun z h n => sub_ne_zero.1 (hn2 z
    (lt_of_le_of_lt h ((half_lt_self hm).trans_le ((min_le_right _ _).trans (min_le_right _ _))))
    n)
  have sc := isCompact_sphere (0 : ℂ) R
  rcases sc.exists_isMinOn ⟨R, by simp [abs_of_pos hR]⟩ (fun z hz =>
    ((aR z (c1_S hz)).continuousAt.sub c1_g).norm.continuousWithinAt) with ⟨x, mz, mn⟩
  let m := ‖g x - g 0‖; have M0 : 0 < m := norm_pos_iff.2 (sub_ne_zero.2 (nR x (c1_S mz)
    fun h => hR.ne (by simpa [h] using Metric.mem_sphere.1 mz)))
  rcases sc.exists_bound_of_continuousOn (f := fun z => ‖deriv g z‖) (fun z hz =>
    (aR z (c1_S hz)).deriv.continuousAt.norm.continuousWithinAt)
    with ⟨B, hB⟩
  let M := max B 1; have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let d := min (m / 2) ((m / 2) ^ 2 / (2 * R * M))
  refine ⟨R, d, hR, (half_lt_self hm).trans_le (min_le_left _ _),
    lt_min (half_pos M0) (by positivity), fun w hw => ?_⟩
  have hwm : ‖w - g 0‖ < m / 2 :=
    lt_of_lt_of_le (dist_eq_norm w (g 0) ▸ Metric.mem_ball.1 hw) (min_le_left _ _)
  have sl : ∀ z ∈ Metric.sphere 0 R, m / 2 ≤ ‖g z - w‖ := fun z hz => by
    linarith [show m ≤ ‖g z - g 0‖ from mn hz, norm_sub_le_norm_sub_add_norm_sub (g z) w (g 0)]
  have sn : ∀ z ∈ Metric.sphere 0 R, g z - w ≠ 0 := fun z hz =>
    norm_pos_iff.1 ((half_pos M0).trans_le (sl z hz))
  have wt : ∀ z ∈ c1_c 0 R, analyticOrderAt (fun u => g u - w) z ≠ ⊤ := fun z hz => by
    have an : AnalyticOnNhd ℂ (fun u => g u - w) (c1_b 0 P) := fun _ h => (a1 h).sub c1_k
    have zb : x ∈ c1_b 0 P := lt_of_le_of_lt (c1_S mz) R1
    exact an.analyticOrderAt_ne_top_of_isPreconnected (convex_ball 0 P).isPreconnected zb
      (lt_of_le_of_lt hz R1)
      (by rw [(an x zb).analyticOrderAt_eq_zero.2 (sn x mz)]; exact ENat.natCast_ne_top 0)
  have is (z : ℂ) : ∃ s > 0, z ∈ c1_c 0 R → ∀ u ∈ c1_b z s, u ≠ z → g u ≠ w := by
    by_cases hz : z ∈ c1_c 0 R
    · rcases c1_I ((aR z hz).sub c1_k) (wt z hz) with ⟨s, hs, h⟩
      exact ⟨s, hs, fun _ u hu hn => sub_ne_zero.1 (h u hu hn)⟩
    · exact ⟨1, zero_lt_one, fun h => False.elim (hz h)⟩
  choose s hs en using is
  rcases (isCompact_closedBall (0 : ℂ) R).elim_nhds_subcover (fun z => c1_b z (s z))
    (fun z _ => c1_u z (hs z)) with ⟨T, ts, tc⟩
  have zf : {z ∈ c1_b 0 R | g z = w}.Finite := T.finite_toSet.subset fun z ⟨zb, gw⟩ => by
    rcases Set.mem_iUnion₂.1 (tc (c1_q zb)) with ⟨t, ht, zt⟩
    exact (not_not.1 fun e => en t (ts t ht) z zt e gw) ▸ ht
  let F := zf.toFinset; have fc : (F : Set ℂ) = _ := zf.coe_toFinset
  refine ⟨F, fc, fun z hz => wt z (c1_q (zf.mem_toFinset.1 hz).1), ?_⟩
  have iw : (∮ z in C((0 : ℂ), R), deriv g z / (g z - w)) =
      2 * Real.pi * Complex.I * ∑ z ∈ F, (analyticOrderNatAt (fun u => g u - w) z : ℂ) := by
    simpa only [deriv_sub_const] using c1_L (h := fun u => g u - w) hR
      (fun z h => (aR z h).sub c1_k) F (fun z h => (zf.mem_toFinset.1 h).1)
      (fun z hz hn h0 => (lt_or_eq_of_le (Metric.mem_closedBall.1 hz)).elim
        (fun hl => hn (zf.mem_toFinset.2 ⟨hl, sub_eq_zero.1 h0⟩)) (fun he => sn z he h0))
      (fun z h => wt z (c1_q (zf.mem_toFinset.1 h).1))
  have i0 : (∮ z in C((0 : ℂ), R), deriv g z / (g z - g 0)) = 2 * Real.pi * Complex.I * e := by
    simpa [deriv_sub_const, analyticOrderNatAt, analyticOrderNatAt, ho] using
      c1_L (h := fun u => g u - g 0) hR (fun z h => (aR z h).sub c1_k) {0}
        (by simp [hR]) (fun z hz hn => sub_ne_zero.2 (nR z hz (by simpa using hn))) (by simp [nt])
  have ci (a : ℂ) (ha : ∀ z ∈ Metric.sphere 0 R, g z - a ≠ 0) :
      CircleIntegrable (fun z => deriv g z / (g z - a)) 0 R :=
    ContinuousOn.circleIntegrable hR.le fun z hz =>
      let hc := c1_S hz
      ((aR z hc).deriv.continuousAt.div ((aR z hc).continuousAt.sub c1_g)
        (ha z hz)).continuousWithinAt
  let K := M * ‖w - g 0‖ / (m / 2) ^ 2
  have dn : ‖(∮ z in C((0 : ℂ), R), deriv g z / (g z - w)) -
      (∮ z in C((0 : ℂ), R), deriv g z / (g z - g 0))‖ ≤ 2 * Real.pi * R * K := by
    rw [← circleIntegral.integral_sub (ci w sn)
      (ci (g 0) fun z hz => norm_pos_iff.1 (M0.trans_le (mn hz)))]
    refine circleIntegral.norm_integral_le_of_norm_le_const hR.le fun z hz => ?_
    have h1 := sl z hz; have h2 : m / 2 ≤ ‖g z - g 0‖ := (half_le_self M0.le).trans (mn hz)
    have n1 := sn z hz; have n2 : g z - g 0 ≠ 0 := norm_pos_iff.1 ((half_pos M0).trans_le h2)
    rw [show deriv g z / (g z - w) - deriv g z / (g z - g 0) =
      deriv g z * (w - g 0) / ((g z - w) * (g z - g 0)) by field_simp [n1, n2]; ring,
      norm_div, norm_mul, norm_mul]
    have bz := hB z hz; rw [Real.norm_of_nonneg (norm_nonneg _)] at bz
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right
      (bz.trans (le_max_left _ _)) (norm_nonneg _))
      (by positivity) (sq (m / 2) ▸ mul_le_mul h1 h2 (by positivity) (norm_nonneg _))
  let S := ∑ z ∈ F, analyticOrderNatAt (fun u => g u - w) z
  rw [iw, i0, ← mul_sub, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
    show (∑ z ∈ F, (analyticOrderNatAt (fun u => g u - w) z : ℂ)) - e = (((S : ℝ) - e : ℝ) : ℂ) by
      simp [S],
    Complex.norm_real, Real.norm_eq_abs] at dn
  have hw2 : ‖w - g 0‖ * (2 * R * M) < (m / 2) ^ 2 := (lt_div_iff₀ (by positivity)).1
    (lt_of_lt_of_le (dist_eq_norm w (g 0) ▸ Metric.mem_ball.1 hw) (min_le_right _ _))
  have rc : R * K < 1 := by
    rw [show R * K = R * M * ‖w - g 0‖ / (m / 2) ^ 2 by dsimp [K]; ring,
      div_lt_one (by positivity)]
    nlinarith [mul_nonneg (mul_pos hR hM).le (norm_nonneg (w - g 0))]
  have tl : |(S : ℝ) - e| < 1 :=
    (le_of_mul_le_mul_left (by linarith) (by positivity : 0 < 2 * Real.pi)).trans_lt rc
  have hi : |(S : ℤ) - e| < 1 := Int.cast_lt.1
    (show ((|(S : ℤ) - e| : ℤ) : ℝ) < ((1 : ℤ) : ℝ) by simpa [Int.cast_abs] using tl)
  rw [abs_lt] at hi; omega
private structure RSChart {X : Type*} [TopologicalSpace X] (C : Set X) (p : X)
    (V : Set ℂ) (ι : ℂ → X) : Prop where
  isOpen_V : IsOpen V
  zero_mem : (0 : ℂ) ∈ V
  map_zero : ι 0 = p
  mapsTo : ∀ z ∈ V, ι z ∈ C
  injOn : Set.InjOn ι V
  continuousOn : ContinuousOn ι V
  isOpen_image : ∀ W : Set ℂ, IsOpen W → W ⊆ V → ∃ U : Set X, IsOpen U ∧ ι '' W = C ∩ U

/-- A compact connected Riemann surface realized as a subset `C` of a Hausdorff space `X` with a
holomorphically compatible family of charts `atlas`. -/
private structure CompactRS (X : Type*) [TopologicalSpace X] [T2Space X] (C : Set X) where
  isCompact : IsCompact C
  isConnected : IsConnected C
  atlas : X → Set ℂ → (ℂ → X) → Prop
  chart_spec : ∀ {p V ι}, p ∈ C → atlas p V ι → RSChart C p V ι
  chart_exists : ∀ p ∈ C, ∃ V ι, atlas p V ι
  chart_shift : ∀ {p V ι}, p ∈ C → atlas p V ι → ∀ z₀ ∈ V,
    atlas (ι z₀) {w : ℂ | z₀ + w ∈ V} (fun w => ι (z₀ + w))
  chart_transition : ∀ {p V₁ ι₁ V₂ ι₂}, p ∈ C → atlas p V₁ ι₁ → atlas p V₂ ι₂ →
    ∃ (W : Set ℂ) (τ : ℂ → ℂ), IsOpen W ∧ (0 : ℂ) ∈ W ∧ W ⊆ V₁ ∧
      DifferentiableOn ℂ τ W ∧ τ 0 = 0 ∧ deriv τ 0 ≠ 0 ∧
      ∀ z ∈ W, τ z ∈ V₂ ∧ ι₁ z = ι₂ (τ z)
private lemma CompactRS.finite_of_isolated {X : Type*} [TopologicalSpace X] [T2Space X]
    {C : Set X} (rs : CompactRS X C) {S : Set X} (hS : S ⊆ C)
    (hiso : ∀ p ∈ C, ∃ V ι, rs.atlas p V ι ∧ ∃ W : Set ℂ, IsOpen W ∧ (0 : ℂ) ∈ W ∧ W ⊆ V ∧
      ∀ z ∈ W, z ≠ 0 → ι z ∉ S) : ∃ F : Finset X, (F : Set X) = S := by
  classical
  have ho : ∀ p ∈ C, ∃ U, IsOpen U ∧ p ∈ U ∧ ∀ q ∈ S ∩ U, q = p := fun p hp => by
    rcases hiso p hp with ⟨V, ι, ha, W, hW, h0, sv, hn⟩
    have hc := rs.chart_spec hp ha; rcases hc.isOpen_image W hW sv with ⟨U, hU, wu⟩
    refine ⟨U, hU, (wu.subset ⟨0, h0, hc.map_zero⟩).2, fun q ⟨qs, qu⟩ => ?_⟩
    rcases wu.symm.subset ⟨hS qs, qu⟩ with ⟨z, hz, rfl⟩
    exact (not_not.1 fun h => hn z hz h qs) ▸ hc.map_zero
  choose U hU pu hu using ho
  rcases rs.isCompact.elim_nhds_subcover (fun p => if h : p ∈ C then U p h else Set.univ)
    (fun p h => by simpa [dif_pos h] using (hU p h).mem_nhds (pu p h)) with ⟨T, hT, cv⟩
  have hf : S.Finite := T.finite_toSet.subset fun q hq => by
    rcases Set.mem_iUnion₂.1 (cv (hS hq)) with ⟨p, hp, qu⟩
    rw [dif_pos (hT p hp)] at qu; exact hu p (hT p hp) q ⟨hq, qu⟩ ▸ hp
  exact ⟨hf.toFinset, hf.coe_toFinset⟩
private lemma CompactRS.eq_of_locally_const {X : Type*} [TopologicalSpace X] [T2Space X]
    {C : Set X} (rs : CompactRS X C) {S : Set X} (hS : S ⊆ C) (hne : S.Nonempty)
    (hloc : ∀ p ∈ C, ∃ V ι, rs.atlas p V ι ∧ ∃ W : Set ℂ, IsOpen W ∧ (0 : ℂ) ∈ W ∧ W ⊆ V ∧
      ((∀ z ∈ W, ι z ∈ S) ∨ (∀ z ∈ W, ι z ∉ S))) : S = C := by
  have op (T : Set X) (hT : T ⊆ C) (hl : ∀ q ∈ T, ∃ V ι, rs.atlas q V ι ∧
      ∃ W, IsOpen W ∧ (0 : ℂ) ∈ W ∧ W ⊆ V ∧ ∀ z ∈ W, ι z ∈ T) : ∃ U, IsOpen U ∧ T = C ∩ U := by
    refine ⟨⋃ U : {U : Set X // IsOpen U ∧ C ∩ U ⊆ T}, U.1, isOpen_iUnion fun U => U.2.1,
      Set.ext fun q => ?_⟩
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Subtype.exists]
    refine ⟨fun hq => ⟨hT hq, ?_⟩, fun ⟨hq, _, hU, hqU⟩ => hU.2 ⟨hq, hqU⟩⟩
    rcases hl q hq with ⟨V, ι, ha, W, hW, h0, sv, hm⟩
    have hc := rs.chart_spec (hT hq) ha; rcases hc.isOpen_image W hW sv with ⟨U, hU, wu⟩
    exact ⟨U, ⟨hU, by rw [← wu]; rintro _ ⟨z, hz, rfl⟩; exact hm z hz⟩,
      (wu.subset ⟨0, h0, hc.map_zero⟩).2⟩
  rcases op S hS fun q hq => by
    rcases hloc q (hS hq) with ⟨V, ι, ha, W, hW, h0, sv, h | h⟩
    · exact ⟨V, ι, ha, W, hW, h0, sv, h⟩
    · exact False.elim (h 0 h0 ((rs.chart_spec (hS hq) ha).map_zero.symm ▸ hq)) with ⟨A, hA, sa⟩
  rcases op (C \ S) Set.sdiff_subset fun q ⟨hq, hn⟩ => by
    rcases hloc q hq with ⟨V, ι, ha, W, hW, h0, sv, h | h⟩
    · exact False.elim (hn ((rs.chart_spec hq ha).map_zero ▸ h 0 h0))
    · exact ⟨V, ι, ha, W, hW, h0, sv, fun z hz =>
        ⟨(rs.chart_spec hq ha).mapsTo z (sv hz), h z hz⟩⟩ with ⟨B, hB, cb⟩
  refine hS.antisymm fun q hq => not_not.1 fun hn => ?_
  rcases rs.isConnected.isPreconnected A B hA hB
    (fun x hx => (em (x ∈ S)).imp (fun h => (sa.subset h).2) (fun h => (cb.subset ⟨hx, h⟩).2))
    (sa ▸ hne) (cb ▸ ⟨q, hq, hn⟩) with ⟨x, hx, xa, xb⟩
  exact (cb.symm.subset ⟨hx, xb⟩).2 (sa.symm.subset ⟨hx, xa⟩)
private lemma CompactRS.exists_two_distinct {X : Type*} [TopologicalSpace X] [T2Space X]
    {C : Set X} (rs : CompactRS X C) (p : X) (hp : p ∈ C) : ∃ q ∈ C, q ≠ p := by
  rcases rs.chart_exists p hp with ⟨V, ι, ha⟩; have hc := rs.chart_spec hp ha
  rcases Metric.isOpen_iff.1 hc.isOpen_V 0 hc.zero_mem with ⟨r, hr, hb⟩; have hz := hb (c1_U hr)
  exact ⟨ι (r / 2 : ℝ), hc.mapsTo _ hz, fun e => Complex.ofReal_ne_zero.2 (half_pos hr).ne'
    (hc.injOn hz hc.zero_mem (e.trans hc.map_zero.symm))⟩
private def RSHolMapToP1 {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X}
    (rs : CompactRS X C) (f : X → ComplexProj 2) : Prop :=
  ∀ p ∈ C, ∀ V ι, rs.atlas p V ι → ∃ (W : Set ℂ) (φ : ℂ → Fin 2 → ℂ),
      IsOpen W ∧ (0 : ℂ) ∈ W ∧ W ⊆ V ∧ DifferentiableOn ℂ φ W ∧
      ∃ hφ : ∀ z ∈ W, φ z ≠ 0, ∀ (z : ℂ) (hz : z ∈ W), f (ι z) = projMk (φ z) (hφ z hz)
private lemma RSHolMapToP1.continuousOn {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X}
    {rs : CompactRS X C} {f : X → ComplexProj 2} (hf : RSHolMapToP1 rs f) :
    ContinuousOn f C := fun p hp B hB => by
  rcases rs.chart_exists p hp with ⟨V, ι, ha⟩; have hc := rs.chart_spec hp ha
  rcases hf p hp V ι ha with ⟨W, φ, hW, h0, sv, hd, hφ, he⟩
  rcases mem_nhds_iff.1 hB with ⟨A, ab, hA, pa⟩
  let W' := Subtype.val '' {z : W | projMk (φ z.1) (hφ z.1 z.2) ∈ A}
  rcases hc.isOpen_image W' (hW.isOpenMap_subtype_val _ (hA.preimage
    (continuous_projMk_comp hd.continuousOn.domRestrict fun z => hφ z.1 z.2)))
    (by rintro _ ⟨u, -, rfl⟩; exact sv u.2) with ⟨U, hU, wu⟩
  have h0' : (0 : ℂ) ∈ W' := ⟨⟨0, h0⟩, by change projMk _ _ ∈ A; rwa [← he 0 h0, hc.map_zero], rfl⟩
  refine mem_nhdsWithin.2 ⟨U, hU, (wu.subset ⟨0, h0', hc.map_zero⟩).2, fun q ⟨qu, qc⟩ => ab ?_⟩
  rcases wu.symm.subset ⟨qc, qu⟩ with ⟨_, ⟨u, hu, rfl⟩, rfl⟩; rwa [he u.1 u.2]
private lemma analyticAt_coord {n : ℕ} {φ : ℂ → Fin n → ℂ} {W : Set ℂ} {z : ℂ}
    (hW : IsOpen W) (hz : z ∈ W) (hφ : DifferentiableOn ℂ φ W) (i : Fin n) :
    AnalyticAt ℂ (fun u => φ u i) z :=
  DifferentiableOn.analyticAt (fun _ h => ((differentiableAt_pi.1
    (hφ.differentiableAt (hW.mem_nhds h))) i).differentiableWithinAt) (hW.mem_nhds hz)
private abbrev c1_d := @analyticAt_coord
private lemma c1_J {W : Set ℂ} {φ : ℂ → Fin 2 → ℂ} (hW : IsOpen W) (h0 : (0 : ℂ) ∈ W)
    (hd : c1_D φ W) : c1_a (fun z => φ 0 0 * φ z 1 - φ 0 1 * φ z 0) 0 :=
  (c1_k.mul (c1_d hW h0 hd 1)).sub (c1_k.mul (c1_d hW h0 hd 0))
private lemma c1_V {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X}
    (rs : CompactRS X C) {f : X → ComplexProj 2} {p : X} (hp : p ∈ C)
    {V₁ V₂ : Set ℂ} {ι₁ ι₂ : ℂ → X} (ha1 : rs.atlas p V₁ ι₁) (ha2 : rs.atlas p V₂ ι₂)
    {W₁ W₂ : Set ℂ} {φ₁ φ₂ : ℂ → Fin 2 → ℂ} (hW1 : IsOpen W₁) (h01 : (0 : ℂ) ∈ W₁)
    (hd1 : c1_D φ₁ W₁) (hφ1 : ∀ z ∈ W₁, φ₁ z ≠ 0)
    (hf1 : ∀ z (hz : z ∈ W₁), f (ι₁ z) = projMk (φ₁ z) (hφ1 z hz))
    (hW2 : IsOpen W₂) (h02 : (0 : ℂ) ∈ W₂) (hd2 : c1_D φ₂ W₂)
    (hφ2 : ∀ z ∈ W₂, φ₂ z ≠ 0) (hf2 : ∀ z (hz : z ∈ W₂), f (ι₂ z) = projMk (φ₂ z) (hφ2 z hz)) :
    analyticOrderAt (fun z => φ₁ 0 0 * φ₁ z 1 - φ₁ 0 1 * φ₁ z 0) 0 =
      analyticOrderAt (fun z => φ₂ 0 0 * φ₂ z 1 - φ₂ 0 1 * φ₂ z 0) 0 := by
  rcases rs.chart_transition hp ha1 ha2 with ⟨O, t, wt, t0, -, td, tz, ht', te⟩
  have ta := td.analyticAt (wt.mem_nhds t0); have g2 := c1_J hW2 h02 hd2
  rw [← analyticOrderAt_comp_bihol g2 ta tz ht']
  rcases (projMk_eq_iff (hφ1 0 h01) (hφ2 0 h02)).1 (by
    rw [← hf1 0 h01, ← hf2 0 h02, show ι₁ 0 = ι₂ 0 by simpa [tz] using (te 0 t0).2])
    with ⟨k1, k0, ce⟩
  rcases Function.ne_iff.1 (hφ2 0 h02) with ⟨j, hj⟩; have j2 : c1_a (fun z => φ₂ (t z) j) 0 :=
    (show c1_a (fun y => φ₂ y j) (t 0) by rw [tz]; exact c1_d hW2 h02 hd2 j).comp ta
  let c (z : ℂ) := φ₁ z j / φ₂ (t z) j; have ca : c1_a (fun z => k1 * c z) 0 :=
    c1_k.mul ((c1_d hW1 h01 hd1 j).div j2 (by simpa [tz] using hj))
  have hr : (fun z => φ₁ 0 0 * φ₁ z 1 - φ₁ 0 1 * φ₁ z 0) =ᶠ[nhds 0]
      (fun z => k1 * c z) * ((fun z => φ₂ 0 0 * φ₂ z 1 - φ₂ 0 1 * φ₂ z 0) ∘ t) := by
    filter_upwards [hW1.mem_nhds h01, wt.mem_nhds t0,
      ta.continuousAt.tendsto.eventually (by rw [tz]; exact hW2.mem_nhds h02),
      j2.continuousAt.eventually_ne (by simpa [tz] using hj)] with z z1 zt z2 zn
    have hw := (projMk_eq_iff_wedge (hφ1 z z1) (hφ2 (t z) z2)).1
      (by rw [← hf1 z z1, ← hf2 (t z) z2, (te z zt).2])
    have hk (i) : φ₁ z i = c z * φ₂ (t z) i := by
      simp [c, div_mul_eq_mul_div, ← hw i j, mul_div_cancel_right₀ _ zn]
    simp only [Pi.mul_apply, Function.comp_apply, ce, Pi.smul_apply, smul_eq_mul, hk 0, hk 1]; ring
  rw [analyticOrderAt_congr hr, analyticOrderAt_mul ca ((show c1_a _ (t 0) by rwa [tz]).comp ta),
    ca.analyticOrderAt_eq_zero.2 (by simp [c, tz, ce, k0, mul_div_cancel_right₀ _ hj]),
    zero_add]
private lemma lift_order_eq_affine {W : Set ℂ} {φ : ℂ → Fin 2 → ℂ}
    (hW : IsOpen W) (h0 : (0 : ℂ) ∈ W) (hd : DifferentiableOn ℂ φ W)
    {j k : Fin 2} (hjk : j ≠ k) (hj : φ 0 j ≠ 0) :
    analyticOrderAt (fun z => φ 0 0 * φ z 1 - φ 0 1 * φ z 0) 0 =
      analyticOrderAt (fun z => φ z k / φ z j - φ 0 k / φ 0 j) 0 := by
  have hj' := c1_d hW h0 hd j; let s : ℂ := if j = 0 then 1 else -1
  have hu : c1_a (fun z => s * φ 0 j * φ z j) 0 := c1_k.mul hj'
  have hv : (fun z => φ 0 0 * φ z 1 - φ 0 1 * φ z 0) =ᶠ[nhds 0]
      (fun z => s * φ 0 j * φ z j) * (fun z => φ z k / φ z j - φ 0 k / φ 0 j) := by
    filter_upwards [hj'.continuousAt.eventually_ne hj] with z hz
    rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.1 ⟨k, rfl⟩ with rfl | rfl
    · exact False.elim (hjk rfl)
    · simp only [Pi.mul_apply, s, if_pos rfl]; field_simp [hj, hz]
    · simp only [Pi.mul_apply, s, if_neg one_ne_zero]; field_simp [hj, hz]; ring
    · exact False.elim (hjk rfl)
  have hg : c1_a (fun z => φ z k / φ z j - φ 0 k / φ 0 j) 0 :=
    ((c1_d hW h0 hd k).div hj' hj).sub c1_k
  rw [analyticOrderAt_congr hv, analyticOrderAt_mul hu hg,
    hu.analyticOrderAt_eq_zero.2 (mul_ne_zero (mul_ne_zero (by dsimp [s]; split_ifs <;> norm_num)
      hj) hj), zero_add]
private lemma CompactRS.nonconst_map_to_P1 {X : Type*} [TopologicalSpace X] [T2Space X]
    {C : Set X} (rs : CompactRS X C) {f : X → ComplexProj 2} (hf : RSHolMapToP1 rs f)
    (hnc : ∃ p₁ ∈ C, ∃ p₂ ∈ C, f p₁ ≠ f p₂) :
    ∃ (m : ℕ) (e : X → ℕ), 1 ≤ m ∧ (∀ p ∈ C, 1 ≤ e p ∧ ∀ V ι, rs.atlas p V ι →
        ∀ (W : Set ℂ) (φ : ℂ → Fin 2 → ℂ), IsOpen W → (0 : ℂ) ∈ W → DifferentiableOn ℂ φ W →
        ∀ hφ : ∀ z ∈ W, φ z ≠ 0, (∀ (z : ℂ) (hz : z ∈ W), f (ι z) = projMk (φ z) (hφ z hz)) →
          analyticOrderAt (fun z => φ 0 0 * φ z 1 - φ 0 1 * φ z 0) 0 = (e p : ℕ∞)) ∧
      (∀ q : ComplexProj 2, ∃ F : Finset X, (F : Set X) = {p ∈ C | f p = q} ∧ (∑ p ∈ F, e p) = m) ∧
      ∃ R : Finset X, (R : Set X) = {p ∈ C | 1 < e p} := by
  classical
  have io (Q : ComplexProj 2) {p} (hp : p ∈ C)
      (hn : ∀ V i, rs.atlas p V i → ∀ W q, IsOpen W → (0 : ℂ) ∈ W → W ⊆ V →
        c1_D q W → ∀ hq : ∀ z ∈ W, q z ≠ 0,
        (∀ z (hz : z ∈ W), f (i z) = projMk (q z) (hq z hz)) → f p = Q →
        analyticOrderAt (fun z => q 0 0 * q z 1 - q 0 1 * q z 0) 0 ≠ ⊤) :
      ∃ V i, rs.atlas p V i ∧ ∃ B, IsOpen B ∧ (0 : ℂ) ∈ B ∧ B ⊆ V ∧
        ∀ z ∈ B, z ≠ 0 → f (i z) ≠ Q := by
    rcases rs.chart_exists p hp with ⟨V, i, ha⟩; have hc := rs.chart_spec hp ha
    by_cases qp : f p = Q
    · rcases hf p hp V i ha with ⟨W, q, hW, h0, sv, hd, hq, he⟩
      rcases c1_I (c1_J hW h0 hd) (hn V i ha W q hW h0 sv hd hq he qp) with ⟨L, o1, h1⟩
      rcases Metric.isOpen_iff.1 hW 0 h0 with ⟨M, o2, hb⟩
      refine ⟨V, i, ha, c1_b 0 (min L M), c1_O, c1_M (lt_min o1 o2),
        fun _ h => sv (hb (c1_B (min_le_right _ _) h)), fun z hz z0 hfz => ?_⟩
      have zw := hb (c1_B (min_le_right _ _) hz); have hw := (c1_2 (hq z zw) (hq 0 h0)).1
        (by rw [← he z zw, ← he 0 h0, hc.map_zero, qp, hfz])
      exact h1 z (c1_B (min_le_left _ _) hz) z0 (by linear_combination -hw)
    · rcases mem_nhdsWithin.1 (hf.continuousOn p hp
        (isClosed_singleton.isOpen_compl.mem_nhds qp)) with ⟨U, hU, pu, uq⟩
      exact ⟨V, i, ha, {z ∈ V | i z ∈ U}, hc.continuousOn.isOpen_inter_preimage hc.isOpen_V hU,
        ⟨hc.zero_mem, hc.map_zero.symm ▸ pu⟩, fun _ h => h.1,
        fun z hz _ => uq ⟨hz.2, hc.mapsTo z hz.1⟩⟩
  have nt {P Y I O} {Q : ℂ → Fin 2 → ℂ} (p_ : P ∈ C) (a0 : rs.atlas P Y I) (W_ :
    IsOpen O) (z_ : (0 : ℂ) ∈ O) (s0 : O ⊆ Y) (q_ : ∀ z ∈ O, Q z ≠ 0)
      (f_ : ∀ z (hz : z ∈ O), f (I z) = projMk (Q z) (q_ z hz)) :
      analyticOrderAt (fun z => Q 0 0 * Q z 1 - Q 0 1 * Q z 0) 0 ≠ ⊤ := fun t_ => by
    let S := {p ∈ C | ∃ V i, rs.atlas p V i ∧ ∃ B, IsOpen B ∧ (0 : ℂ) ∈ B ∧ B ⊆ V ∧
      ∀ z ∈ B, f (i z) = f P}
    have km {p V i W} {q : ℂ → Fin 2 → ℂ} (hp : p ∈ C) (ha : rs.atlas p V i) (hW : IsOpen W) (h0
      : (0 : ℂ) ∈ W) (sv : W ⊆ V) (hq : ∀ z ∈ W, q z ≠ 0)
        (he : ∀ z (hz : z ∈ W), f (i z) = projMk (q z) (hq z hz)) (qp : f p = f P)
        (ht : analyticOrderAt (fun z => q 0 0 * q z 1 - q 0 1 * q z 0) 0 = ⊤) : p ∈ S := by
      rcases c1_E.1 (Filter.inter_mem (hW.mem_nhds h0) (c1_T.1 ht))
        with ⟨r, hr, hb⟩
      refine ⟨hp, V, i, ha, c1_b 0 r, c1_O, c1_M hr, fun _ h => sv (hb h).1, fun z hz => ?_⟩
      have z0 : q 0 0 * q z 1 - q 0 1 * q z 0 = 0 := (hb hz).2
      rw [he z (hb hz).1, (c1_2 _ (hq 0 h0)).2 (by linear_combination -z0), ← he 0 h0,
        (rs.chart_spec hp ha).map_zero, qp]
    have q1 {p} (h : p ∈ S) : f p = f P :=
      let ⟨hp, _, _, ha, _, _, h0, _, hc⟩ := h; (rs.chart_spec hp ha).map_zero ▸ hc 0 h0
    have hSC : S = C := rs.eq_of_locally_const (fun _ h => h.1)
      ⟨P, km p_ a0 W_ z_ s0 q_ f_ rfl t_⟩ fun p hp =>
      if hS : p ∈ S then
        let ⟨_, V, i, ha, B, hB, h0, bv, hc⟩ := hS
        ⟨V, i, ha, B, hB, h0, bv, Or.inl fun z hz =>
          ⟨(rs.chart_spec hp ha).mapsTo z (bv hz), _, _, rs.chart_shift hp ha z (bv hz),
            {w | z + w ∈ B}, hB.preimage (continuous_const.add continuous_id), by simpa using hz,
            fun _ h => bv h, fun _ h => hc _ h⟩⟩
      else let ⟨V, i, ha, B, hB, h0, bv, hn⟩ := io (f P) hp fun V i ha W q hW h0 sv _ hq he
          qp ht => hS (km hp ha hW h0 sv hq he qp ht)
        ⟨V, i, ha, B, hB, h0, bv, Or.inr fun z hz zs =>
          (eq_or_ne z 0).elim (fun e => hS ((rs.chart_spec hp ha).map_zero ▸ e ▸ zs))
            fun e => hn z hz e (q1 zs)⟩
    rcases hnc with ⟨a, ha, b, hb, hn⟩
    exact hn ((q1 (hSC.symm.subset ha)).trans (q1 (hSC.symm.subset hb)).symm)
  choose e he using fun p : X => show ∃ k : ℕ, p ∈ C → 1 ≤ k ∧ ∀ V i, rs.atlas p V i →
      ∀ W q, IsOpen W → (0 : ℂ) ∈ W → c1_D q W → ∀ hq : ∀ z ∈ W, q z ≠ 0,
      (∀ z (hz : z ∈ W), f (i z) = projMk (q z) (hq z hz)) →
      analyticOrderAt (fun z => q 0 0 * q z 1 - q 0 1 * q z 0) 0 = (k : ℕ∞) by
    by_cases hp : p ∈ C
    · rcases rs.chart_exists p hp with ⟨V, i, ha⟩
      rcases hf p hp V i ha with ⟨W, q, hW, h0, sv, hd, hq, he⟩
      have ht := nt hp ha hW h0 sv hq he
      exact ⟨analyticOrderNatAt _ 0, fun _ => ⟨c1_P (c1_J hW h0 hd) (by ring) ht,
        fun _ _ a _ _ w z d r eq => (c1_V rs hp a ha w z d r eq hW h0 hd hq he).trans
          (c1_N ht).symm⟩⟩
    · exact ⟨0, fun h => False.elim (hp h)⟩
  have jk (j : Fin 2) : j ≠ 1 - j := by fin_cases j <;> intro h <;> cases h
  have sh {p V i W z} {q : ℂ → Fin 2 → ℂ} (hp : p ∈ C) (ha : rs.atlas p V i) (hW : IsOpen W) (sv
    : W ⊆ V) (hd : c1_D q W) (hq : ∀ u ∈ W, q u ≠ 0)
      (fe : ∀ u (hu : u ∈ W), f (i u) = projMk (q u) (hq u hu)) {j : Fin 2}
      (hz : z ∈ W) (zj : q z j ≠ 0) :
      analyticOrderAt (fun u => q (z + u) (1 - j) / q (z + u) j - q z (1 - j) / q z j) 0 =
        (e (i z) : ℕ∞) := by
    have wz : IsOpen {u | z + u ∈ W} := hW.preimage (continuous_const.add continuous_id)
    have zz : (0 : ℂ) ∈ {u | z + u ∈ W} := by simpa using hz
    have dz : c1_D (fun u => q (z + u)) {u | z + u ∈ W} :=
      hd.comp (differentiableOn_id.const_add z) fun _ h => h
    simpa only [add_zero] using (lift_order_eq_affine wz zz dz (jk j)
      (by simpa using zj)).symm.trans ((he (i z) ((rs.chart_spec hp ha).mapsTo z (sv hz))).2 _ _
        (rs.chart_shift hp ha z (sv hz)) _ _ wz zz dz (fun _ h => hq _ h) (fun _ h => fe _ h))
  have fl (Q : ComplexProj 2) : ∃ (Z : Finset X) (U : Set (ComplexProj 2)),
      (Z : Set X) = {p ∈ C | f p = Q} ∧ IsOpen U ∧ Q ∈ U ∧ ∀ q ∈ U,
      ∃ F : Finset X, (F : Set X) = {p ∈ C | f p = q} ∧ (∑ p ∈ F, e p) = ∑ p ∈ Z, e p := by
    rcases exists_rep Q with ⟨y, n0, rfl⟩
    rcases Function.ne_iff.1 n0 with ⟨j, hj⟩; let k : Fin 2 := 1 - j; let o := y k / y j
    rcases rs.finite_of_isolated (S := {p ∈ C | f p = projMk y n0}) (fun _ h => h.1)
      (fun p hp => by
        rcases io (projMk y n0) hp (fun V i ha W q hW h0 _ hd hq fe _ =>
          (he p hp).2 V i ha W q hW h0 hd hq fe ▸ ENat.natCast_ne_top _)
          with ⟨V, i, ha, B, hB, h0, bv, hn⟩
        exact ⟨V, i, ha, B, hB, h0, bv, fun z hz z0 h => hn z hz z0 h.2⟩) with ⟨Z, hZ⟩
    choose A B ab using fun a b : X =>
      show ∃ A B, a ≠ b → IsOpen A ∧ IsOpen B ∧ a ∈ A ∧ b ∈ B ∧ Disjoint A B from
      if h : a = b then ⟨∅, ∅, fun n => False.elim (n h)⟩
      else let ⟨A, B, h1, h2, h3, h4, h5⟩ := t2_separation h; ⟨A, B, fun _ => ⟨h1, h2, h3, h4, h5⟩⟩
    let A0 (p : X) := (⋂ q ∈ Z.erase p, A p q) ∩ ⋂ q ∈ Z.erase p, B q p
    have us (p) : IsOpen (A0 p) ∧ p ∈ A0 p := ⟨((Z.erase p).finite_toSet.isOpen_biInter fun q hq =>
          (ab p q (Finset.ne_of_mem_erase hq).symm).1).inter
        ((Z.erase p).finite_toSet.isOpen_biInter fun q hq =>
          (ab q p (Finset.ne_of_mem_erase hq)).2.1),
       Set.mem_iInter₂.2 fun q hq => (ab p q (Finset.ne_of_mem_erase hq).symm).2.2.1,
       Set.mem_iInter₂.2 fun q hq => (ab q p (Finset.ne_of_mem_erase hq)).2.2.2.1⟩
    have ud {a b} (ha : a ∈ Z) (hb : b ∈ Z) (hn : a ≠ b) : Disjoint (A0 a) (A0 b) :=
      Set.disjoint_left.2 fun _ h1 h2 => Set.disjoint_left.1 (ab a b hn).2.2.2.2
        (Set.mem_iInter₂.1 h1.1 b (Finset.mem_erase.2 ⟨hn.symm, hb⟩))
        (Set.mem_iInter₂.1 h2.2 a (Finset.mem_erase.2 ⟨hn, ha⟩))
    have lp (p : Z) : ∃ d T, 0 < d ∧ IsOpen T ∧ p.1 ∈ T ∧ T ⊆ A0 p.1 ∧
        ∀ (v : Fin 2 → ℂ) (hv : v ≠ 0), v j ≠ 0 → v k / v j ∈ c1_b o d →
          ∃ H : Finset X, (H : Set X) = {x ∈ C ∩ T | f x = projMk v hv} ∧
            (∑ x ∈ H, e x) = e p.1 := by
      rcases c1_f hZ p.2 with ⟨pc, qp⟩
      rcases rs.chart_exists p.1 pc with ⟨V, i, ha⟩; have hc := rs.chart_spec pc ha
      rcases hf p.1 pc V i ha with ⟨W, q, hW, h0, sv, hd, hq, fe⟩
      rcases (projMk_eq_iff (hq 0 h0) n0).1 (by rw [← fe 0 h0, hc.map_zero, qp])
        with ⟨c, k0, ce⟩
      have j0 : q 0 j ≠ 0 := by simp [ce, mul_ne_zero k0 hj]
      let g (z : ℂ) := q z k / q z j
      have g0 : g 0 = o := by simp [g, o, ce, mul_div_mul_left _ _ k0]
      rcases Metric.isOpen_iff.1 (((hc.continuousOn.mono sv).isOpen_inter_preimage hW
        (us p.1).1).inter (hd.continuousOn.isOpen_inter_preimage hW
        (isOpen_ne.preimage (c1_A j)))) 0
        ⟨⟨h0, hc.map_zero.symm ▸ (us p.1).2⟩, h0, j0⟩ with ⟨E, o0, br⟩
      rcases c1_G ((c1_d hW h0 hd k).div (c1_d hW h0 hd j) j0)
        ((lift_order_eq_affine hW h0 hd (jk j) j0).symm.trans
          ((he p.1 pc).2 V i ha W q hW h0 hd hq fe)) o0 with ⟨R, d, hR, rl, pd, ap⟩
      have cs {z} (hz : z ∈ c1_b 0 R) := br (c1_B rl.le hz)
      rcases hc.isOpen_image (c1_b 0 R) c1_O (fun _ h => sv (cs h).1.1)
        with ⟨J, u0, ue⟩
      have up : i '' c1_b 0 R = C ∩ (J ∩ A0 p.1) := Set.ext fun x =>
        ⟨fun hx => ⟨(ue.subset hx).1, (ue.subset hx).2, let ⟨_, hz, e⟩ := hx; e ▸ (cs hz).1.2⟩,
         fun ⟨h1, h2, _⟩ => ue.symm.subset ⟨h1, h2⟩⟩
      refine ⟨d, J ∩ A0 p.1, pd, u0.inter (us p.1).1,
        (up.subset ⟨0, c1_M hR, hc.map_zero⟩).2, Set.inter_subset_right,
        fun v hv vj vw => ?_⟩
      rcases ap _ (g0.symm ▸ vw) with ⟨G, fz, ft, fs⟩
      have e0 : (G : Set ℂ) = {z ∈ c1_b 0 R | f (i z) = projMk v hv} :=
        fz.trans (Set.ext fun z => and_congr_right fun zb => by
          have zw := (cs zb).1.1; have zj := (cs zb).2.2
          rw [fe z zw, c1_2]; dsimp [g]; rw [div_eq_div_iff zj vj]
          rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl <;> dsimp [k]
          · exact ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩
          · exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩)
      refine ⟨G.image i, ?_, (Finset.sum_image fun _ h1 _ h2 =>
        hc.injOn (sv (cs (c1_f fz h1).1).1.1) (sv (cs (c1_f fz h2).1).1.1)).trans
        (fs ▸ Finset.sum_congr rfl fun z hz => ?_)⟩
      · rw [Finset.coe_image, e0, ← up]; ext x
        exact ⟨fun ⟨z, ⟨b, eq⟩, r⟩ => ⟨⟨z, b, r⟩, r ▸ eq⟩,
          fun ⟨⟨z, b, r⟩, eq⟩ => ⟨z, ⟨b, r.symm ▸ eq⟩, r⟩⟩
      · rcases c1_f fz hz with ⟨zb, gz⟩; have zw := (cs zb).1.1; have zj := (cs zb).2.2
        have oz := sh pc ha hW sv hd hq fe zw zj
        have ga : c1_a (fun u => g u - v k / v j) z :=
          ((c1_d hW zw hd k).div (c1_d hW zw hd j) zj).sub c1_k
        simp only [← gz, g, k] at ga ft ⊢
        exact ENat.natCast_inj.1 (((c1_R ga (ft z hz)).symm.trans oz).symm.trans
          (c1_N (ft z hz)).symm)
    choose P0 T pd up pu sp pa using lp; let K := C \ ⋃ p : Z, T p
    have kc : IsClosed (f '' K) := ((rs.isCompact.diff (isOpen_iUnion up)).image_of_continuousOn
      (hf.continuousOn.mono Set.sdiff_subset)).isClosed
    have ⟨D, l0, dl⟩ : ∃ D > 0, ∀ p : Z, D ≤ P0 p :=
      if hn : (Finset.univ : Finset Z).Nonempty then
        ⟨Finset.univ.inf' hn P0, (Finset.lt_inf'_iff hn).2 fun p _ => pd p,
          fun p => Finset.inf'_le P0 (Finset.mem_univ p)⟩
      else ⟨1, zero_lt_one, fun p => False.elim (hn ⟨p, Finset.mem_univ p⟩)⟩
    refine ⟨Z, _ ∩ (f '' K)ᶜ, hZ, (c1_p _ (((c1_A k).continuousOn.div
      (c1_A j).continuousOn fun _ h => h).isOpen_inter_preimage
      (isOpen_ne.preimage (c1_A j)) c1_O)).inter kc.isOpen_compl,
      ⟨⟨y, n0, ⟨hj, c1_M l0⟩, rfl⟩, fun ⟨x, ⟨xc, hxn⟩, fx⟩ =>
        let hx := finset_mem_of_set hZ ⟨xc, fx⟩; hxn (Set.mem_iUnion.2 ⟨⟨x, hx⟩, pu ⟨x, hx⟩⟩)⟩,
      ?_⟩
    rintro _ ⟨⟨v, hv, ⟨vj, vb⟩, rfl⟩, nk⟩
    choose H fp ps using fun p : Z => pa p v hv vj (c1_B (dl p) vb)
    refine ⟨Z.attach.biUnion H, Set.ext fun x => ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_attach, true_and]
      refine ⟨fun ⟨p, hx⟩ => let m := c1_f (fp p) hx; ⟨m.1.1, m.2⟩, fun ⟨xc, fx⟩ => by
          rcases Set.mem_iUnion.1 (not_not.1 fun h => nk ⟨x, ⟨xc, h⟩, fx⟩) with ⟨p, xp⟩
          exact ⟨p, finset_mem_of_set (fp p) ⟨⟨xc, xp⟩, fx⟩⟩⟩
    · rw [Finset.sum_biUnion fun a _ b _ hn => Finset.disjoint_left.2 fun x h1 h2 =>
        Set.disjoint_left.1 (ud a.2 b.2 (Subtype.coe_ne_coe.2 hn))
          (sp a (c1_f (fp a) h1).1.2) (sp b (c1_f (fp b) h2).1.2),
        Finset.sum_congr rfl fun p _ => ps p, Finset.sum_attach]
  choose N l fq uq qu ue using fl
  rcases rs.isConnected.nonempty with ⟨K0, b0⟩; let m := ∑ p ∈ N (f K0), e p
  have de {a b} (hb : b ∈ l a) : (∑ p ∈ N b, e p) = ∑ p ∈ N a, e p :=
    let ⟨F', hF', hs⟩ := ue a b hb; Finset.coe_inj.1 (hF'.trans (fq b).symm) ▸ hs
  have cd (q) : (∑ p ∈ N q, e p) = m := not_not.1 fun hn =>
    let ⟨_, _, h1, h2⟩ := (isConnected_complexProj 0).isPreconnected {x | (∑ p ∈ N x, e p) = m}
      {x | (∑ p ∈ N x, e p) ≠ m}
      (isOpen_iff_forall_mem_open.2 fun x hx => ⟨l x, fun _ h => (de h).trans hx, uq x, qu x⟩)
      (isOpen_iff_forall_mem_open.2 fun x hx =>
        ⟨l x, fun _ h eq => hx ((de h).symm.trans eq), uq x, qu x⟩)
      (fun _ _ => em _) ⟨f K0, trivial, rfl⟩ ⟨q, trivial, hn⟩
    h2 h1
  refine ⟨m, e, (he K0 b0).1.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (finset_mem_of_set (fq (f K0)) ⟨b0, rfl⟩)), he, fun q => ⟨N q, fq q, cd q⟩,
    rs.finite_of_isolated (fun _ h => h.1) fun p hp => ?_⟩
  rcases rs.chart_exists p hp with ⟨V, i, ha⟩
  rcases hf p hp V i ha with ⟨W, q, hW, h0, sv, hd, hq, fe⟩
  rcases Function.ne_iff.1 (hq 0 h0) with ⟨j, hj⟩; let g (z : ℂ) := q z (1 - j) / q z j
  have hg : c1_a g 0 := (c1_d hW h0 hd (1 - j)).div (c1_d hW h0 hd j) hj
  have og : analyticOrderAt (fun z => g z - g 0) 0 = (e p : ℕ∞) :=
    (lift_order_eq_affine hW h0 hd (jk j) hj).symm.trans ((he p hp).2 V i ha W q hW h0 hd hq fe)
  rcases c1_I hg.deriv (fun ht => by
    rcases c1_E.1 (hg.eventually_analyticAt.and (c1_T.1 ht))
      with ⟨r, hr, hb⟩
    refine ENat.natCast_ne_top (e p) (og ▸ c1_T.2
      (Filter.eventually_of_mem (c1_u 0 hr) fun z hz => norm_le_zero_iff.1 ?_))
    have hle := (convex_ball (0 : ℂ) r).norm_image_sub_le_of_norm_deriv_le (C := (0 : ℝ))
      (fun _ h => (hb h).1.differentiableAt)
      (fun u h => by have h0 : deriv g u = 0 := (hb h).2; rw [h0, norm_zero]) (c1_M hr) hz
    simpa using hle) with ⟨L, o1, dn⟩
  rcases Metric.isOpen_iff.1 (hd.continuousOn.isOpen_inter_preimage hW
    (isOpen_ne.preimage (c1_A j))) 0 ⟨h0, hj⟩ with ⟨M, o2, hb⟩
  refine ⟨V, i, ha, c1_b 0 (min L M), c1_O, c1_M (lt_min o1 o2),
    fun _ h => sv (hb (c1_B (min_le_right _ _) h)).1, fun z hz z0 ⟨_, hgt⟩ => ?_⟩
  rcases hb (c1_B (min_le_right _ _) hz) with ⟨zw, zj⟩; have gz : c1_a g z :=
    (c1_d hW zw hd (1 - j)).div (c1_d hW zw hd j) zj
  rcases (((c1_Q gz).sub c1_k).analyticOrderAt_eq_natCast (n := e (i z))).1
    (sh hp ha hW sv hd hq fe zw zj) with ⟨u, hu, -, hv⟩
  rcases me : e (i z) with _ | _ | r
  · omega
  · omega
  · have hv' : (fun w => g (z + w) - g z) =ᶠ[nhds 0] fun w => w ^ (r + 2) * u w := by
      filter_upwards [hv] with w hw; simpa [me] using hw
    have h1 := ((show HasDerivAt g (deriv g z) (z + 0) by
      simpa using gz.differentiableAt.hasDerivAt).comp 0
      ((hasDerivAt_id (0 : ℂ)).const_add z)).sub_const (g z)
    refine dn z (c1_B (min_le_left _ _) hz) z0 ?_
    have hd := (show HasDerivAt (fun w : ℂ => w ^ (r + 2)) 0 0 by
      simpa using hasDerivAt_pow (r + 2) (0 : ℂ)).mul hu.differentiableAt.hasDerivAt
    simpa [hv'.deriv_eq.trans hd.deriv] using h1.deriv.symm
private def IsMeroNFAt (h : ℂ → ℂ) (k : ℤ) : Prop :=
  ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ z in nhdsWithin 0 {0}ᶜ, h z = z ^ k * u z
private lemma isMeroNFAt_unique {h : ℂ → ℂ} {k₁ k₂ : ℤ}
    (h₁ : IsMeroNFAt h k₁) (h₂ : IsMeroNFAt h k₂) : k₁ = k₂ := by
  suffices ∀ {a b}, IsMeroNFAt h a → IsMeroNFAt h b → a ≤ b from
    le_antisymm (this h₁ h₂) (this h₂ h₁)
  intro a b ⟨u, hu, _, vu⟩ ⟨v, hv, hv0, vv⟩; by_contra hl; let n := (a - b).toNat
  have he : v =ᶠ[c1_n 0] fun z => z ^ n * u z := by
    filter_upwards [c1_W, vu, vv] with z hz h1 h2
    refine mul_left_cancel₀ (zpow_ne_zero b hz) ?_
    rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hz, show b + n = a by omega, ← h1, h2]
  have hc : ContinuousAt (fun z : ℂ => z ^ n * u z) 0 := (continuousAt_id.pow n).mul hu.continuousAt
  have ht : Filter.Tendsto (fun z : ℂ => z ^ n * u z) (nhds 0) (nhds 0) := by
    simpa [zero_pow (show n ≠ 0 by omega)] using hc.tendsto
  exact hv0 (tendsto_nhds_unique (hv.continuousAt.tendsto.mono_left c1_l)
    ((ht.mono_left c1_l).congr' he.symm))
private lemma isMeroNFAt_of_analytic {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0)
    (hnt : analyticOrderAt h 0 ≠ ⊤) : IsMeroNFAt h (analyticOrderNatAt h 0 : ℤ) := by
  rcases (hh.analyticOrderAt_eq_natCast (n := analyticOrderNatAt h 0)).1 (c1_N hnt).symm
    with ⟨u, hu, hu0, hv⟩
  exact ⟨u, hu, hu0, c1_l (by filter_upwards [hv] with z hz; simpa using hz)⟩
private lemma isMeroNFAt_div {f g : ℂ → ℂ} {a b : ℤ} (hf : IsMeroNFAt f a) (hg : IsMeroNFAt g b) :
    IsMeroNFAt (fun z => f z / g z) (a - b) := by
  rcases hf with ⟨u, hu, hu0, vu⟩; rcases hg with ⟨v, hv, hv0, vv⟩
  refine ⟨fun z => u z / v z, hu.div hv hv0, div_ne_zero hu0 hv0, ?_⟩
  filter_upwards [c1_W, vu, vv] with z hz h1 h2
  rw [h1, h2, zpow_sub₀ hz, div_mul_div_comm, div_eq_mul_inv]
private lemma isMeroNFAt_pow {f : ℂ → ℂ} {a : ℤ} (hf : IsMeroNFAt f a) (k : ℕ) :
    IsMeroNFAt (fun z => f z ^ k) ((k : ℤ) * a) := by
  rcases hf with ⟨u, hu, hu0, vu⟩; refine ⟨fun z => u z ^ k, hu.pow k, pow_ne_zero k hu0, ?_⟩
  filter_upwards [vu] with z hz; rw [hz, mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm a]
private lemma CompactRS.mero_deg_zero_and_liouville {X : Type*} [TopologicalSpace X] [T2Space X]
    {C : Set X} (rs : CompactRS X C) (h : X → ℂ) (ord : X → ℤ)
    (hord : ∀ p ∈ C, ∃ V ι, rs.atlas p V ι ∧ IsMeroNFAt (h ∘ ι) (ord p)) :
    (∃ F : Finset X, (F : Set X) = {p ∈ C | ord p ≠ 0} ∧ (∑ p ∈ F, ord p) = 0) ∧
      ((∀ p ∈ C, 0 ≤ ord p) → ∃ c : ℂ, c ≠ 0 ∧ ∀ p ∈ C, ord p = 0 ∧
        ∀ V ι, rs.atlas p V ι → ∀ᶠ z in nhdsWithin 0 {0}ᶜ, h (ι z) = c) := by
  classical
  have al {p V i} (hp : p ∈ C) (ha : rs.atlas p V i) : IsMeroNFAt (h ∘ i) (ord p) := by
    rcases hord p hp with ⟨E, J, a0, u, hu, u0, hv⟩
    rcases rs.chart_transition hp ha a0 with ⟨O, t, wt, t0, -, td, ht0, ht', te⟩
    have ta := td.analyticAt (wt.mem_nhds t0)
    rcases bihol_factor ta ht0 ht' with ⟨a, aa, az, av, tp⟩
    refine ⟨fun z => a z ^ ord p * u (t z), (analyticAt_zpow_of_ne aa az _).mul
      ((show c1_a u (t 0) by rwa [ht0]).comp ta), mul_ne_zero (zpow_ne_zero _ az) (by rwa
        [ht0]), ?_⟩
    filter_upwards [c1_l (Filter.inter_mem (wt.mem_nhds t0) av), tp.eventually hv]
      with z ⟨zt, tz⟩ vz
    simp only [Function.comp_apply, (te z zt).2] at vz ⊢; rw [vz, tz, mul_zpow, mul_assoc]
  choose Y I am U mu m0 vm using fun p : C => hord p.1 p.2
  have ue {p V i u} (hp : p ∈ C) (ho : ord p = 0) (ha : rs.atlas p V i) (hu : c1_a u 0)
      (hv : ∀ᶠ z in c1_n 0, h (i z) = u z) : U ⟨p, hp⟩ 0 = u 0 := by
    rcases rs.chart_transition hp (am ⟨p, hp⟩) ha with ⟨O, t, wt, t0, -, td, ht0, ht', te⟩
    have ta := td.analyticAt (wt.mem_nhds t0)
    rcases bihol_factor ta ht0 ht' with ⟨-, -, -, -, tp⟩
    refine tendsto_nhds_unique ((mu ⟨p, hp⟩).continuousAt.tendsto.mono_left
      (c1_l (s := {(0 : ℂ)}ᶜ)))
      (((show Filter.Tendsto (u ∘ t) (nhds 0) (nhds (u 0)) by
        simpa [ht0] using ((show c1_a u (t 0) by rwa [ht0]).comp ta).continuousAt.tendsto).mono_left
        c1_l).congr' ?_)
    filter_upwards [vm ⟨p, hp⟩, c1_l (wt.mem_nhds t0), tp.eventually hv]
      with z h1 zt h2
    simp only [Function.comp_apply, ho, zpow_zero, one_mul] at h1 ⊢; rw [← h1, (te z zt).2, h2]
  have n1 (a : ℂ) : (![1, a] : Fin 2 → ℂ) ≠ 0 := fun e =>
    one_ne_zero (α := ℂ) (by simpa using congr_fun e 0)
  have n0 : (![0, 1] : Fin 2 → ℂ) ≠ 0 := fun e =>
    one_ne_zero (α := ℂ) (by simpa using congr_fun e 1)
  let M1 (a : ℂ) := projMk ![1, a] (n1 a); let Q0 := projMk ![0, 1] n0
  let f (p : X) := if hp : p ∈ C then if ord p < 0 then Q0 else if 0 < ord p then M1 0
    else M1 (U ⟨p, hp⟩ 0) else M1 0
  have lf {p V i} (hp : p ∈ C) (ha : rs.atlas p V i) :
      ∃ (r : ℝ) (q : ℂ → Fin 2 → ℂ) (hs : c1_b 0 r ⊆ V) (hq : ∀ z ∈ c1_b 0 r, q z ≠ 0),
        0 < r ∧ c1_D q (c1_b 0 r) ∧
        (∀ z (hz : z ∈ c1_b 0 r), z ≠ 0 → ord (i z) = 0 ∧
          h (i z) = U ⟨i z, (rs.chart_spec hp ha).mapsTo z (hs hz)⟩ 0) ∧
        (∀ z (hz : z ∈ c1_b 0 r), f (i z) = projMk (q z) (hq z hz)) ∧
        (ord p ≠ 0 → analyticOrderAt (fun z => q 0 0 * q z 1 - q 0 1 * q z 0) 0 = (ord p).natAbs)
          := by
    have hc := rs.chart_spec hp ha; rcases al hp ha with ⟨u, hu, u0, hv⟩
    rw [eventually_nhdsWithin_iff] at hv; rcases c1_E.1 (Filter.inter_mem (hc.isOpen_V.mem_nhds
      hc.zero_mem)
      (Filter.inter_mem hv (hu.eventually_analyticAt.and (hu.continuousAt.eventually_ne u0))))
      with ⟨r, hr, hb⟩
    let q (z : ℂ) : Fin 2 → ℂ :=
      if 0 ≤ ord p then ![1, z ^ (ord p).toNat * u z] else ![z ^ (-ord p).toNat, u z]
    have hd : c1_D q (c1_b 0 r) := fun z hz => differentiableWithinAt_pi.2 fun j => by
        have du := (hb hz).2.2.1.differentiableAt; dsimp only [q]; split_ifs <;> fin_cases j
        exacts [differentiableWithinAt_const 1,
          ((differentiableAt_id.pow _).mul du).differentiableWithinAt,
          (differentiableAt_id.pow _).differentiableWithinAt, du.differentiableWithinAt]
    have hq : ∀ z ∈ c1_b 0 r, q z ≠ 0 := fun z hz e =>
      if hg : 0 ≤ ord p then one_ne_zero (α := ℂ) (by simpa [q, hg] using congr_fun e 0)
      else (hb hz).2.2.2 (by simpa [q, hg] using congr_fun e 1)
    have nz (z) (hz : z ∈ c1_b 0 r) (z0 : z ≠ 0) : ord (i z) = 0 ∧
        U ⟨i z, hc.mapsTo z (hb hz).1⟩ 0 = z ^ ord p * u z := by
      have zc := hc.mapsTo z (hb hz).1; have ua : c1_a (fun w => (z + w) ^ ord p * u (z + w)) 0 :=
        (analyticAt_zpow_of_ne (c1_k.add analyticAt_id) (by simpa using z0) _).mul
          (c1_Q (hb hz).2.2.1)
      have ca : ContinuousAt (fun w : ℂ => z + w) 0 := c1_g.add continuousAt_id
      have ev : ∀ᶠ w in c1_n 0, h (i (z + w)) = (z + w) ^ ord p * u (z + w) := c1_l
        (((ca.tendsto.eventually (show c1_b 0 r ∈ nhds (z + 0) by
          simpa using c1_O.mem_nhds hz)).and
          (ca.eventually_ne (by simpa using z0))).mono fun _ ⟨b, n⟩ => (hb b).2.1 n)
      have oz := isMeroNFAt_unique (k₂ := 0) (al zc (rs.chart_shift hp ha z (hb hz).1))
        ⟨_, ua, by simpa using mul_ne_zero (zpow_ne_zero _ z0) (hb hz).2.2.2,
          by filter_upwards [ev] with w hw; simpa using hw⟩
      exact ⟨oz, by simpa using ue zc oz (rs.chart_shift hp ha z (hb hz).1) ua ev⟩
    refine ⟨r, q, fun _ h => (hb h).1, hq, hr, hd,
      fun z hz n => ⟨(nz z hz n).1, ((hb hz).2.1 n).trans (nz z hz n).2.symm⟩, fun z hz => ?_,
      fun hn => (c1_J c1_O (c1_M hr) hd).analyticOrderAt_eq_natCast |>.2 ?_⟩
    · rcases eq_or_ne z 0 with rfl | z0
      · simp only [hc.map_zero, f, dif_pos hp]; split_ifs with h1 h2
        · rw [c1_2]; simp [q, if_neg (not_le.2 h1), zero_pow (show (-ord p).toNat ≠ 0 by omega)]
        · simp [M1, q, h2.le, zero_pow (show (ord p).toNat ≠ 0 by omega)]
        · have ho : ord p = 0 := by omega
          simp [M1, q, ho, ue hp ho ha hu (by
            filter_upwards [c1_W, c1_l (c1_u 0 hr)]
              with w wn wb; simpa [ho] using (hb wb).2.1 wn)]
      · rcases nz z hz z0 with ⟨oz, hm⟩
        simp only [f, dif_pos (hc.mapsTo z (hb hz).1), oz, lt_irrefl, if_false, hm, M1, c1_2]
        by_cases hg : 0 ≤ ord p
        · simp [q, hg, ← zpow_natCast, Int.toNat_of_nonneg hg]
        · have zp : z ^ (-ord p).toNat = (z ^ ord p)⁻¹ := by
            rw [← zpow_natCast, show ((-ord p).toNat : ℤ) = -ord p by omega, zpow_neg]
          simp only [q, if_neg hg, zp, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
          rw [mul_right_comm, mul_inv_cancel₀ (zpow_ne_zero _ z0), one_mul]
    · rcases lt_or_gt_of_ne hn with hl | hg
      · exact ⟨fun _ => -u 0, c1_k, neg_ne_zero.2 u0, Filter.Eventually.of_forall fun z => by
          simp [q, not_le.2 hl, zero_pow (show (-ord p).toNat ≠ 0 by omega),
            show (ord p).natAbs = (-ord p).toNat by omega, mul_comm]⟩
      · exact ⟨u, hu, u0, Filter.Eventually.of_forall fun z => by
          simp [q, hg.le, zero_pow (show (ord p).toNat ≠ 0 by omega),
            show (ord p).natAbs = (ord p).toNat by omega]⟩
  have ip {p} (hp : p ∈ C) : f p = M1 0 ↔ 0 < ord p := by
    simp only [f, dif_pos hp]; split_ifs with h1 h2
    · exact iff_of_false (by simp [Q0, M1, c1_2]) (by omega)
    · exact iff_of_true rfl h2
    · exact iff_of_false (fun e => m0 ⟨p, hp⟩ (by simpa [M1, c1_2] using e.symm)) (by omega)
  have ni {p} (hp : p ∈ C) : f p = Q0 ↔ ord p < 0 := by
    simp only [f, dif_pos hp]; split_ifs with h1 h2
    · exact iff_of_true rfl h1
    · exact iff_of_false (by simp [M1, Q0, c1_2]) h1
    · exact iff_of_false (by simp [M1, Q0, c1_2]) h1
  by_cases nc : ∃ a ∈ C, ∃ b ∈ C, f a ≠ f b
  · rcases rs.nonconst_map_to_P1 (fun p hp _ _ ha => by
      rcases lf hp ha with ⟨r, q, hs, hq, hr, hd, -, he, -⟩
      exact ⟨_, q, c1_O, c1_M hr, hs, hd, hq, he⟩) nc
      with ⟨m, e, hm1, he, fb, -⟩
    rcases fb (M1 0) with ⟨P, fp, sp⟩; rcases fb Q0 with ⟨N, fn, sn⟩
    have eo {p} (hp : p ∈ C) (hn : ord p ≠ 0) : e p = (ord p).natAbs := by
      rcases rs.chart_exists p hp with ⟨V, i, ha⟩
      rcases lf hp ha with ⟨r, q, -, hq, hr, hd, -, fe, ho⟩
      exact ENat.natCast_inj.1 (((he p hp).2 V i ha _ q c1_O (c1_M hr) hd hq fe).symm.trans (ho hn))
    have s1 : (∑ p ∈ P, ord p) = m := by
      rw [← sp, Nat.cast_sum]; refine Finset.sum_congr rfl fun p hp => ?_
      rcases c1_f fp hp with ⟨c, v⟩; have := (ip c).1 v; rw [eo c (by omega)]; omega
    have s2 : (∑ p ∈ N, -ord p) = m := by
      rw [← sn, Nat.cast_sum]; refine Finset.sum_congr rfl fun p hp => ?_
      rcases c1_f fn hp with ⟨c, v⟩; have := (ni c).1 v; rw [eo c (by omega)]; omega
    refine ⟨⟨P ∪ N, Set.ext fun p => by
      simp only [Finset.coe_union, Set.mem_union, fp, fn]
      exact ⟨fun x => x.elim (fun ⟨c, v⟩ => ⟨c, ((ip c).1 v).ne'⟩)
        (fun ⟨c, v⟩ => ⟨c, ((ni c).1 v).ne⟩), fun ⟨c, n⟩ => (lt_or_gt_of_ne n).elim
        (fun l => Or.inr ⟨c, (ni c).2 l⟩) (fun g => Or.inl ⟨c, (ip c).2 g⟩)⟩, ?_⟩, fun nn => ?_⟩
    · rw [Finset.sum_union (Finset.disjoint_left.2 fun p a b => not_lt_of_gt
        ((ip (c1_f fp a).1).1 (c1_f fp a).2)
        ((ni (c1_f fn b).1).1 (c1_f fn b).2)), s1]
      rw [Finset.sum_neg_distrib] at s2; omega
    · rw [Finset.eq_empty_iff_forall_notMem.2 fun p hp => not_lt_of_ge
        (nn p (c1_f fn hp).1) ((ni (c1_f fn hp).1).1 (c1_f fn hp).2), Finset.sum_empty] at sn; omega
  · rcases rs.isConnected.nonempty with ⟨p0, P0⟩; rcases rs.chart_exists p0 P0 with ⟨_, _, a0⟩
    rcases lf P0 a0 with ⟨R, -, s0, -, R0, -, N0, -, -⟩
    have z1 := c1_U R0; have q1 := (rs.chart_spec P0 a0).mapsTo _ (s0 z1)
    have o1 := (N0 _ z1 (Complex.ofReal_ne_zero.2 (half_pos R0).ne')).1
    let c := U ⟨_, q1⟩ 0; have hc : c ≠ 0 := m0 ⟨_, q1⟩
    have oz {p} (hp : p ∈ C) : ord p = 0 ∧ U ⟨p, hp⟩ 0 = c := by
      have hv : f p = M1 c := (not_not.1 fun e => nc ⟨p, hp, _, q1, e⟩).trans
        (by simp only [f, dif_pos q1, o1, lt_irrefl, if_false, c])
      have h0 : ord p = 0 := by
        have := mt (ip hp).2 (by simp [hv, M1, c1_2, hc.symm])
        have := mt (ni hp).2 (by simp [hv, M1, Q0, c1_2]); omega
      exact ⟨h0, by simpa [f, dif_pos hp, h0, M1, c1_2] using hv.symm⟩
    refine ⟨⟨∅, Set.ext fun p => by simpa using fun hp => (oz hp).1, by simp⟩,
      fun _ => ⟨c, hc, fun p hp => ⟨(oz hp).1, fun V i ha => ?_⟩⟩⟩
    rcases lf hp ha with ⟨r, -, hs, -, hr, -, nz, -, -⟩; filter_upwards [c1_W, c1_l (c1_u 0 hr)]
      with z z0 hz
    exact ((nz z hz z0).2).trans (oz ((rs.chart_spec hp ha).mapsTo z (hs hz))).2

private abbrev c2_P := ComplexProj
private noncomputable abbrev c2_ev {n : ℕ} (v : Fin n → ℂ) := MvPolynomial.eval v
private noncomputable abbrev c2_p0 : Filter ℂ := nhdsWithin 0 {0}ᶜ
private noncomputable abbrev c2_B := Metric.ball (0 : ℂ)
private noncomputable abbrev c2_ao (f : ℂ → ℂ) := analyticOrderAt f 0
private abbrev c2_ac := @analyticAt_coord
private abbrev c2_es := @eval_smul_of_isHomogeneous
private abbrev c2_pe := @projMk_eq_iff
private abbrev c2_pw := @projMk_eq_iff_wedge
private abbrev c2_mc := @finset_mem_of_coe
private abbrev c2_ms := @finset_mem_of_set
private abbrev c2_ic := @IsHolomorphicCurveChart
private abbrev c2_sc4 := IsSmoothComplexProjectiveCurve
private lemma c2_om {W : Set ℂ} {z : ℂ} (o : IsOpen W) (h : z ∈ W) : ∀ᶠ w in nhds z, w ∈ W :=
  o.mem_nhds h
private lemma c2_nw {p : ℂ → Prop} (h : ∀ᶠ z in nhds 0, p z) : ∀ᶠ z in c2_p0, p z :=
  nhdsWithin_le_nhds h
private lemma c2_ew {p : ℂ → Prop} (h : ∀ᶠ z in c2_p0, p z) : ∀ᶠ z in nhds 0, z ≠ 0 → p z :=
  eventually_nhdsWithin_iff.1 h
private lemma c2_nb {p : ℂ → Prop} (h : ∀ᶠ z in nhds 0, p z) :
    ∃ ε > 0, ∀ {z}, z ∈ c2_B ε → p z := Metric.eventually_nhds_iff.1 h
private lemma c2_an {f : ℂ → ℂ} {W : Set ℂ} {z : ℂ} (d : DifferentiableOn ℂ f W) (o : IsOpen W)
    (hz : z ∈ W) : AnalyticAt ℂ f z := DifferentiableOn.analyticAt d (o.mem_nhds hz)
private lemma c2_hd {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f z) : HasDerivAt f (deriv f z) z :=
  h.differentiableAt.hasDerivAt
private lemma c2_cev {f : ℂ → ℂ} {y : ℂ} {p : ℂ → Prop} (hf : ContinuousAt f 0) (h0 : f 0 = y)
    (hp : ∀ᶠ u in nhds y, p u) : ∀ᶠ z in nhds 0, p (f z) := hf.tendsto (h0 ▸ hp)
private lemma c2_aev (z : ℂ) {p : ℂ → Prop} (hp : ∀ᶠ u in nhds z, p u) :
    ∀ᶠ w in nhds 0, p (z + w) := c2_cev (continuousAt_const.add continuousAt_id) (add_zero z) hp
private lemma c2_punc {τ : ℂ → ℂ} (h : AnalyticAt ℂ τ 0) (h0 : τ 0 = 0) (ht : c2_ao τ ≠ ⊤) :
    Filter.Tendsto τ c2_p0 c2_p0 :=
  tendsto_nhdsWithin_iff.2 ⟨fun _ s => c2_nw (c2_cev h.continuousAt h0 s),
    h.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun e =>
      ht (analyticOrderAt_eq_top.2 e)⟩
private lemma c2_onat {g : ℂ → ℂ} {n : ℕ} (hg : AnalyticAt ℂ g 0) (ho : c2_ao g = n) :
    ∃ u, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ z in nhds 0, g z = z ^ n * u z :=
  let ⟨u, a, b, c⟩ := hg.analyticOrderAt_eq_natCast.1 ho
  ⟨u, a, b, c.mono fun _ h => by simpa using h⟩
private lemma c2_hd_pm {u : ℂ → ℂ} {z : ℂ} {n : ℕ} (hn : 1 ≤ n) (hu : AnalyticAt ℂ u z) :
    HasDerivAt (fun w => w ^ n * u w) (z ^ (n - 1) * (n * u z + z * deriv u z)) z := by
  rcases n with _ | k
  · omega
  · exact ((hasDerivAt_pow (k + 1) z).mul (c2_hd hu)).congr_deriv
      (by have : k + 1 - 1 = k := rfl; rw [this, pow_succ]; ring)
private lemma c2_ul {α : Type*} [DecidableEq α] {A B D : Finset α} : A ⊆ A ∪ B ∪ D :=
  Finset.subset_union_left.trans Finset.subset_union_left
private lemma c2_ur {α : Type*} [DecidableEq α] {A B D : Finset α} : B ⊆ A ∪ B ∪ D :=
  Finset.subset_union_right.trans Finset.subset_union_left
private lemma c2_u3 {α : Type*} [DecidableEq α] {C : Set α} {p q r : α → Prop} {A B D : Finset α}
    (hA : (A : Set α) = {x ∈ C | p x}) (hB : (B : Set α) = {x ∈ C | q x})
    (hD : (D : Set α) = {x ∈ C | r x}) : ∀ x ∈ A ∪ B ∪ D, x ∈ C := fun _ hx => by
  simp only [Finset.mem_union] at hx; rcases hx with (h | h) | h
  exacts [(c2_mc hA h).1, (c2_mc hB h).1, (c2_mc hD h).1]
private lemma c2_ssum {α β : Type*} [AddCommMonoid β] {C : Set α} {F G : Finset α} {f : α → β}
    (h : F ⊆ G) (hG : ∀ x ∈ G, x ∈ C) (hF : (F : Set α) = {x ∈ C | f x ≠ 0}) :
    (∑ x ∈ F, f x) = ∑ x ∈ G, f x :=
  Finset.sum_subset h fun x hx n => Classical.not_not.1 fun e => n (c2_ms hF ⟨hG x hx, e⟩)
private lemma c2_rsum {α : Type*} {C : Set α} {R G : Finset α} {e : α → ℕ} (h : R ⊆ G)
    (hG : ∀ x ∈ G, x ∈ C) (he : ∀ x ∈ C, 1 ≤ e x) (hR : (R : Set α) = {x ∈ C | 1 < e x}) :
    (∑ x ∈ R, ((e x : ℤ) - 1)) = ∑ x ∈ G, ((e x : ℤ) - 1) :=
  Finset.sum_subset h fun x hx n => by
    have := he x (hG x hx); have := not_lt.1 fun l => n (c2_ms hR ⟨hG x hx, l⟩); omega
private lemma c2_1c (c : ℂ) : (![1, c] : Fin 2 → ℂ) ≠ 0 := fun h => one_ne_zero (congr_fun h 0)
private lemma c2_01 : (![0, 1] : Fin 2 → ℂ) ≠ 0 := fun h => one_ne_zero (congr_fun h 1)
private lemma c2_t0 {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} {rs : CompactRS X C}
    {p V₁ ι₁ V₂ ι₂} {τ : ℂ → ℂ} (hp : p ∈ C) (h₁ : rs.atlas p V₁ ι₁) (h₂ : rs.atlas p V₂ ι₂)
    (he : τ 0 ∈ V₂ ∧ ι₁ 0 = ι₂ (τ 0)) : τ 0 = 0 :=
  let C1 := rs.chart_spec hp h₁; let C2 := rs.chart_spec hp h₂
  C2.injOn he.1 C2.zero_mem (he.2.symm.trans (C1.map_zero.trans C2.map_zero.symm))
private structure RSMeroOneForm {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X}
    (rs : CompactRS X C) where
  coeff : Set ℂ → (ℂ → X) → ℂ → ℂ
  ord : X → ℤ
  nf : ∀ p ∈ C, ∀ V ι, rs.atlas p V ι → IsMeroNFAt (coeff V ι) (ord p)
  change : ∀ {p V₁ ι₁ V₂ ι₂}, p ∈ C → rs.atlas p V₁ ι₁ → rs.atlas p V₂ ι₂ →
    ∀ {W : Set ℂ} {τ : ℂ → ℂ}, IsOpen W → (0 : ℂ) ∈ W → DifferentiableOn ℂ τ W →
      (∀ z ∈ W, τ z ∈ V₂ ∧ ι₁ z = ι₂ (τ z)) →
      ∀ᶠ z in nhdsWithin 0 {0}ᶜ, coeff V₁ ι₁ z = coeff V₂ ι₂ (τ z) * deriv τ z
  shift : ∀ {p V ι}, p ∈ C → rs.atlas p V ι → ∀ᶠ z₀ in nhds 0, ∀ᶠ w in nhdsWithin 0 {0}ᶜ,
      coeff {w : ℂ | z₀ + w ∈ V} (fun w => ι (z₀ + w)) w = coeff V ι (z₀ + w)
private lemma RSMeroOneForm.finite_divisor {X : Type*} [TopologicalSpace X] [T2Space X]
    {C : Set X} {rs : CompactRS X C} (η : RSMeroOneForm rs) :
    ∃ F : Finset X, (F : Set X) = {p ∈ C | η.ord p ≠ 0} := by
  refine rs.finite_of_isolated (fun _ h => h.1) fun p hp => ?_
  rcases rs.chart_exists p hp with ⟨V, ι, a⟩; have c := rs.chart_spec hp a
  rcases η.nf p hp V ι a with ⟨u, hu, hu0, hv⟩
  rcases c2_nb ((c2_om c.isOpen_V c.zero_mem).and ((η.shift hp a).and ((c2_ew hv).and
    (hu.eventually_analyticAt.and (hu.continuousAt.eventually_ne hu0))))) with ⟨ε, hE, b⟩
  refine ⟨V, ι, a, c2_B ε, Metric.isOpen_ball, Metric.mem_ball_self hE, fun _ h => (b h).1,
    fun z hz z0 ⟨zC, ne⟩ => ne (isMeroNFAt_unique (η.nf _ zC _ _ (rs.chart_shift hp a z (b hz).1))
      ?_)⟩
  have ha : AnalyticAt ℂ (z + ·) 0 := analyticAt_const.add analyticAt_id
  refine ⟨fun w => (z + w) ^ η.ord p * u (z + w), (analyticAt_zpow_of_ne ha (by simpa) _).mul
    (AnalyticAt.comp (f := (z + ·)) (by simpa using (b hz).2.2.2.1) ha),
    by simpa using mul_ne_zero (zpow_ne_zero _ z0) (b hz).2.2.2.2, ?_⟩
  filter_upwards [(b hz).2.1, c2_nw (c2_aev z (Metric.isOpen_ball.mem_nhds hz)),
    c2_nw (c2_aev z (eventually_ne_nhds z0))] with w cw wb wn
  rw [cw, (b wb).2.2.1 wn, zpow_zero, one_mul]
private lemma c2_deg_eq {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X}
    {rs : CompactRS X C} (η₁ η₂ : RSMeroOneForm rs) {K1 K2 : Finset X}
    (M1 : (K1 : Set X) = {p ∈ C | η₁.ord p ≠ 0}) (M2 : (K2 : Set X) = {p ∈ C | η₂.ord p ≠ 0}) :
    (∑ p ∈ K1, η₁.ord p) = ∑ p ∈ K2, η₂.ord p := by
  classical
  choose Vd ιd ad using fun p : C => rs.chart_exists p.1 p.2
  let q : X → ℂ := fun p => if h : p ∈ C then Filter.limUnder c2_p0
    fun w => η₁.coeff (Vd ⟨p, h⟩) (ιd ⟨p, h⟩) w / η₂.coeff (Vd ⟨p, h⟩) (ιd ⟨p, h⟩) w else 0
  rcases (rs.mero_deg_zero_and_liouville q (fun p => η₁.ord p - η₂.ord p) fun p hp => by
    rcases rs.chart_exists p hp with ⟨V, ι, a⟩; have c := rs.chart_spec hp a
    rcases η₁.nf p hp V ι a with ⟨U1, h₁, J1, V1⟩; rcases η₂.nf p hp V ι a with ⟨U2, h₂, J2, V2⟩
    rcases c2_nb ((c2_om c.isOpen_V c.zero_mem).and (((η₁.shift hp a).and (η₂.shift hp a)).and
      (((c2_ew V1).and (c2_ew V2)).and (h₁.eventually_analyticAt.and
        (h₂.eventually_analyticAt.and (h₂.continuousAt.eventually_ne J2)))))) with ⟨ε, hE, b⟩
    refine ⟨V, ι, a, fun z => U1 z / U2 z, h₁.div h₂ J2, div_ne_zero J1 J2, ?_⟩
    filter_upwards [self_mem_nhdsWithin, c2_nw (Metric.ball_mem_nhds 0 hE)] with z z0 hz
    have zC := c.mapsTo z (b hz).1; have d := ad ⟨ι z, zC⟩; have s := rs.chart_shift hp a z (b hz).1
    rcases rs.chart_transition zC d s with ⟨W, τ, o, o0, -, Td, T0, τ', Te⟩
    have Ta := c2_an Td o o0; rcases bihol_factor Ta T0 τ' with ⟨-, -, -, -, Tp⟩
    have gc : ContinuousAt (fun w => z + τ w) 0 := continuousAt_const.add Ta.continuousAt
    have g0 : z + τ 0 = z := by simp [T0]
    have cz : ContinuousAt (fun y => y ^ (η₁.ord p - η₂.ord p) * (U1 y / U2 y)) z :=
      (continuousAt_zpow₀ _ _ (.inl z0)).mul
        ((b hz).2.2.2.1.continuousAt.div (b hz).2.2.2.2.1.continuousAt (b hz).2.2.2.2.2)
    simp only [Function.comp_apply, q, dif_pos zC]; refine Filter.Tendsto.limUnder_eq
      (Filter.Tendsto.congr' (f₁ := fun w => (z + τ w) ^ (η₁.ord p - η₂.ord p) *
        (U1 (z + τ w) / U2 (z + τ w))) ?_ fun _ hs =>
          c2_nw (c2_cev (f := fun w => z + τ w) gc g0 (cz hs)))
    filter_upwards [η₁.change zC d s o o0 Td Te, η₂.change zC d s o o0 Td Te,
      Tp.eventually (b hz).2.1.1, Tp.eventually (b hz).2.1.2,
      c2_nw (c2_cev gc g0 (Metric.isOpen_ball.mem_nhds hz)),
      c2_nw (c2_cev gc g0 (eventually_ne_nhds z0)),
      c2_nw (Ta.deriv.continuousAt.eventually_ne τ')] with w c1 c2 s1 s2 wb wn dτ
    rw [c1, c2, s1, s2, mul_div_mul_right _ _ dτ, (b wb).2.2.1.1 wn, (b wb).2.2.1.2 wn,
      zpow_sub₀ wn, mul_div_mul_comm]).1 with ⟨F, hF, hs⟩
  have hG := c2_u3 hF M1 M2; have h0 := (c2_ssum c2_ul hG hF).symm.trans hs
  rw [Finset.sum_sub_distrib, ← c2_ssum c2_ur hG M1,
    ← c2_ssum Finset.subset_union_right hG M2] at h0; omega
private noncomputable def oneFormOfMapToP1 {X : Type*} [TopologicalSpace X] [T2Space X]
    {C : Set X} (rs : CompactRS X C) {f : X → ComplexProj 2} (hf : RSHolMapToP1 rs f)
    {m : ℕ} {e : X → ℕ}
    (he : ∀ p ∈ C, 1 ≤ e p ∧ ∀ V ι, rs.atlas p V ι →
      ∀ (W : Set ℂ) (φ : ℂ → Fin 2 → ℂ), IsOpen W → (0 : ℂ) ∈ W → DifferentiableOn ℂ φ W →
      ∀ hφ : ∀ z ∈ W, φ z ≠ 0, (∀ (z : ℂ) (hz : z ∈ W), f (ι z) = projMk (φ z) (hφ z hz)) →
        analyticOrderAt (fun z => φ 0 0 * φ z 1 - φ 0 1 * φ z 0) 0 = (e p : ℕ∞))
    (hfib : ∀ q : ComplexProj 2, ∃ F : Finset X,
      (F : Set X) = {p ∈ C | f p = q} ∧ (∑ p ∈ F, e p) = m)
    {R : Finset X} (hR : (R : Set X) = {p ∈ C | 1 < e p}) :
    {η : RSMeroOneForm rs // ∀ F : Finset X, (F : Set X) = {p ∈ C | η.ord p ≠ 0} →
      (∑ p ∈ F, η.ord p) = (∑ p ∈ R, ((e p : ℤ) - 1)) - 2 * (m : ℤ)} := by
  classical
  let qi : c2_P 2 := projMk ![0, 1] c2_01
  let g : X → ℂ := fun x => Classical.epsilon fun c => f x = projMk ![1, c] (c2_1c c)
  have rt : ∀ {x} {v : Fin 2 → ℂ} (hv : v ≠ 0),
      f x = projMk v hv → v 0 ≠ 0 → g x = v 1 / v 0 := fun {x v} hv fx v0 => by
    have ex : ∃ c, f x = projMk ![1, c] (c2_1c c) := ⟨v 1 / v 0, fx.trans <|
      (c2_pe hv _).2 ⟨v 0, v0, by ext i; fin_cases i <;> simp [mul_div_cancel₀ _ v0]⟩⟩
    have w := (c2_pw hv _).1 (fx.symm.trans (Classical.epsilon_spec ex)) 1 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at w
    exact eq_div_of_mul_eq v0 (by linear_combination -w)
  let od : X → ℤ := fun p => if f p = qi then -((e p : ℤ) + 1) else (e p : ℤ) - 1
  refine ⟨⟨fun _ ι z => deriv (g ∘ ι) z, od, ?_, ?_,
    fun {_ _ ι} _ _ => .of_forall fun z₀ => .of_forall (deriv_comp_const_add (g ∘ ι) z₀)⟩,
    fun F hF => ?_⟩
  · intro p hp V ι a; rcases hf p hp V ι a with ⟨W, φ, o, o0, -, d, hφ, fe⟩
    have op := (he p hp).2 V ι a W φ o o0 d hφ fe; have ep := (he p hp).1
    have a0 := c2_ac o o0 d 0; have a1 := c2_ac o o0 d 1
    by_cases pi : f p = qi
    · have z0 : φ 0 0 = 0 := by
        simpa using (c2_pw (hφ 0 o0) c2_01).1
          ((fe 0 o0).symm.trans ((rs.chart_spec hp a).map_zero.symm ▸ pi)) 0 1
      have n1 : φ 0 1 ≠ 0 := fun h => hφ 0 o0 (by ext i; fin_cases i <;> assumption)
      rcases c2_onat (g := fun z => φ z 0 / φ z 1) (a0.div a1 n1) (by simpa [z0] using
        (lift_order_eq_affine o o0 d (j := 1) (k := 0) (by norm_num) n1).symm.trans op)
        with ⟨u, hu, u0, uv⟩
      simp only [od, if_pos pi]; refine ⟨fun z => (-(e p : ℂ) * u z - z * deriv u z) / u z ^ 2,
        ((analyticAt_const.mul hu).sub (analyticAt_id.mul hu.deriv)).div
          (hu.pow 2) (pow_ne_zero 2 u0),
        by simp [u0, Nat.cast_ne_zero.2 (by omega : e p ≠ 0)], ?_⟩
      filter_upwards [self_mem_nhdsWithin, c2_nw ((c2_om o o0).and
        ((hu.continuousAt.eventually_ne u0).and (hu.eventually_analyticAt.and uv.eventually_nhds)))]
        with z hz ⟨zW, uz, ua, lc⟩
      have rl : g ∘ ι =ᶠ[nhds z] fun w => (w ^ e p * u w)⁻¹ := by
        filter_upwards [o.mem_nhds zW, lc, eventually_ne_nhds hz,
          ua.continuousAt.eventually_ne uz] with w wW lw w0 wu
        have wφ : φ w 0 ≠ 0 := fun h =>
          mul_ne_zero (pow_ne_zero _ w0) wu (by simpa [h] using lw.symm)
        simp only [Function.comp_apply, rt (hφ w wW) (fe w wW) wφ]; rw [← inv_div, lw]
      have di : deriv (fun w => (w ^ e p * u w)⁻¹) z = _ :=
        ((c2_hd_pm ep ua).inv (mul_ne_zero (pow_ne_zero _ hz) uz)).deriv
      rw [rl.deriv_eq, di,
        zpow_neg, zpow_add₀ hz, zpow_natCast, zpow_one]
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : e p ≠ 0) with ⟨k, hk⟩
      simp only [hk, Nat.succ_sub_one, pow_succ]; have := pow_ne_zero k hz; field_simp; ring
    · have n0 : φ 0 0 ≠ 0 := fun h => pi <| (rs.chart_spec hp a).map_zero ▸ (fe 0 o0).trans <|
        (c2_pe _ c2_01).2 ⟨φ 0 1, fun h1 => hφ 0 o0 (by ext i; fin_cases i <;> assumption),
          by ext i; fin_cases i <;> simp [h]⟩
      rcases c2_onat ((a1.div a0 n0).sub analyticAt_const)
        ((lift_order_eq_affine o o0 d (j := 0) (k := 1) (by norm_num) n0).symm.trans op)
        with ⟨u, hu, u0, uv⟩
      simp only [od, if_neg pi]; refine ⟨fun z => e p * u z + z * deriv u z,
        (analyticAt_const.mul hu).add (analyticAt_id.mul hu.deriv),
        by simpa using mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) u0, ?_⟩
      filter_upwards [c2_nw ((c2_om o o0).and ((a0.continuousAt.eventually_ne n0).and
        (hu.eventually_analyticAt.and uv.eventually_nhds)))] with z ⟨zW, zφ, ua, lc⟩
      have rl : g ∘ ι =ᶠ[nhds z] fun w => φ 0 1 / φ 0 0 + w ^ e p * u w := by
        filter_upwards [o.mem_nhds zW, (c2_ac o zW d 0).continuousAt.eventually_ne zφ, lc]
          with w wW w0 lw
        simp only [Function.comp_apply, rt (hφ w wW) (fe w wW) w0]; exact eq_add_of_sub_eq' lw
      rw [rl.deriv_eq, ((c2_hd_pm ep ua).const_add _).deriv,
        show (e p : ℤ) - 1 = ((e p - 1 : ℕ) : ℤ) by omega, zpow_natCast]
  · intro p V₁ ι₁ V₂ ι₂ hp a₁ a₂ W τ o o0 Td Te
    rcases hf p hp V₂ ι₂ a₂ with ⟨W2, φ, O2, Z2, -, D2, hφ, F2⟩
    have Ta := c2_an Td o o0; have T0 := c2_t0 hp a₁ a₂ (Te 0 o0)
    by_cases ht : c2_ao τ = ⊤
    · filter_upwards [c2_nw ((c2_om o o0).and (analyticOrderAt_eq_top.1 ht).eventually_nhds)]
        with z ⟨zW, lc⟩
      have ce : g ∘ ι₁ =ᶠ[nhds z] fun _ => g (ι₂ 0) := by
        filter_upwards [o.mem_nhds zW, lc] with w hw h0; simp [Function.comp_apply, (Te w hw).2, h0]
      rw [ce.deriv_eq, Filter.EventuallyEq.deriv_eq lc, deriv_const, deriv_const, mul_zero]
    · have p0 : ∀ᶠ y in c2_p0, y ∈ W2 ∧ φ y 0 ≠ 0 := (c2_nw (c2_om O2 Z2)).and <|
        (c2_ac O2 Z2 D2 0).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h0 =>
          ENat.natCast_ne_top (e p) <| ((he p hp).2 V₂ ι₂ a₂ W2 φ O2 Z2 D2 hφ F2).symm.trans <|
            analyticOrderAt_eq_top.2 (h0.mono fun y hy => by
              rw [Filter.Eventually.self_of_nhds h0, hy]; simp)
      filter_upwards [c2_nw (o.mem_nhds o0), c2_nw Ta.eventually_analyticAt,
        (c2_punc Ta T0 ht).eventually p0] with z zW Tz ⟨TW, Pz⟩
      have re : g ∘ ι₂ =ᶠ[nhds (τ z)] fun y => φ y 1 / φ y 0 := by
        filter_upwards [O2.mem_nhds TW, (c2_ac O2 TW D2 0).continuousAt.eventually_ne Pz]
          with y yW y0; simp only [Function.comp_apply, rt (hφ y yW) (F2 y yW) y0]
      have ce : g ∘ ι₁ =ᶠ[nhds z] (g ∘ ι₂) ∘ τ :=
        (c2_om o zW).mono fun w hw => by simp only [Function.comp_apply, (Te w hw).2]
      rw [ce.deriv_eq, ((((c2_ac O2 TW D2 1).differentiableAt.div
        (c2_ac O2 TW D2 0).differentiableAt Pz).congr_of_eventuallyEq re).hasDerivAt.comp z
        (c2_hd Tz)).deriv]
  · rcases hfib qi with ⟨Fi, hFi, si⟩
    let G := F ∪ R ∪ Fi; have hG := c2_u3 hF hR hFi
    have fi : G.filter (f · = qi) = Fi := Finset.ext fun p => by
      simp only [Finset.mem_filter]; exact ⟨fun ⟨hp, h⟩ => c2_ms hFi ⟨hG p hp, h⟩,
        fun h => ⟨Finset.mem_union_right _ h, (c2_mc hFi h).2⟩⟩
    have hm : (m : ℤ) = ∑ p ∈ G, if f p = qi then (e p : ℤ) else 0 := by
      rw [← si, Nat.cast_sum, ← fi, Finset.sum_filter]
    rw [c2_ssum c2_ul hG hF, c2_rsum c2_ur hG (fun p h => (he p h).1) hR, hm, Finset.mul_sum]
    change (∑ p ∈ G, od p) = (∑ p ∈ G, _) - _; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by dsimp only [od]; split_ifs <;> ring
private lemma riemann_hurwitz_cover {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] {C' : Set X} {C : Set Y}
    (rs' : CompactRS X C') (rs : CompactRS Y C) (π : X → Y) (N : ℕ) (e : X → ℕ)
    (hπ : ∀ q ∈ C', π q ∈ C)
    (hloc : ∀ q ∈ C', 1 ≤ e q ∧ ∃ V' ι' V ι, rs'.atlas q V' ι' ∧ rs.atlas (π q) V ι ∧
      ∃ (W : Set ℂ) (τ : ℂ → ℂ), IsOpen W ∧ (0 : ℂ) ∈ W ∧ W ⊆ V' ∧
        DifferentiableOn ℂ τ W ∧ τ 0 = 0 ∧ analyticOrderAt τ 0 = (e q : ℕ∞) ∧
        ∀ z ∈ W, τ z ∈ V ∧ π (ι' z) = ι (τ z))
    (hfib : ∀ p ∈ C, ∃ F : Finset X, (F : Set X) = {q ∈ C' | π q = p} ∧ (∑ q ∈ F, e q) = N)
    {R : Finset X} (hR : (R : Set X) = {q ∈ C' | 1 < e q})
    (η : RSMeroOneForm rs) {Fη : Finset Y} (hFη : (Fη : Set Y) = {p ∈ C | η.ord p ≠ 0}) :
    ∃ (η' : RSMeroOneForm rs') (F' : Finset X), (F' : Set X) = {q ∈ C' | η'.ord q ≠ 0} ∧
      (∑ q ∈ F', η'.ord q) = (N : ℤ) * (∑ p ∈ Fη, η.ord p) + ∑ q ∈ R, ((e q : ℤ) - 1) := by
  classical
  let D := {t : Set ℂ × (ℂ → X) // ∃ q ∈ C', rs'.atlas q t.1 t.2}
  have la : ∀ t : D, ∃ q ∈ C', rs'.atlas q t.1.1 t.1.2 ∧ ∃ V ι, rs.atlas (π q) V ι ∧
      ∃ (W : Set ℂ) (τ : ℂ → ℂ), IsOpen W ∧ (0 : ℂ) ∈ W ∧ DifferentiableOn ℂ τ W ∧
        τ 0 = 0 ∧ c2_ao τ = e q ∧ ∀ z ∈ W, τ z ∈ V ∧ π (t.1.2 z) = ι (τ z) := fun ⟨⟨V', ι'⟩,
    q, hq, a'⟩ => by
    rcases (hloc q hq).2 with ⟨_, _, V, ι, a₀, a, W0, t0, O0, z₀, -, D0, T0, ho, eq⟩
    rcases rs'.chart_transition hq a' a₀ with ⟨Wt, σ, ot, zt, -, Sd, S0, σ', Se⟩
    exact ⟨q, hq, a', V, ι, a, {z ∈ Wt | σ z ∈ W0}, t0 ∘ σ,
      Sd.continuousOn.isOpen_inter_preimage ot O0, ⟨zt, S0.symm ▸ z₀⟩,
      D0.comp (Sd.mono fun _ h => h.1) fun _ h => h.2, by simp [S0, T0],
      (analyticOrderAt_comp_bihol (c2_an D0 O0 z₀) (c2_an Sd ot zt) S0 σ').trans ho,
      fun z hz => ⟨(eq _ hz.2).1, (congr_arg π (Se z hz.1).2).trans (eq _ hz.2).2⟩⟩
  choose qp hqp ap Vp Ip aV Wp Tp oW zW Td T0 To Te using la
  let pc : Set ℂ → (ℂ → X) → ℂ → ℂ := fun V' ι' => if h : ∃ q ∈ C', rs'.atlas q V' ι' then
    let t : D := ⟨(V', ι'), h⟩; fun z => η.coeff (Vp t) (Ip t) (Tp t z) * deriv (Tp t) z else 0
  have sp : ∀ {q V' ι'} (hq : q ∈ C') (a : rs'.atlas q V' ι'), let t : D := ⟨(V', ι'), q, hq, a⟩
      rs.atlas (π q) (Vp t) (Ip t) ∧ AnalyticAt ℂ (Tp t) 0 ∧ c2_ao (Tp t) = e q ∧
        Filter.Tendsto (Tp t) c2_p0 c2_p0 := fun {q V' ι'} hq a => by
    let t : D := ⟨(V', ι'), q, hq, a⟩; have qe : qp t = q :=
      (rs'.chart_spec (hqp t) (ap t)).map_zero.symm.trans (rs'.chart_spec hq a).map_zero
    have an := c2_an (Td t) (oW t) (zW t); have ho := To t; have av := aV t; rw [qe] at ho av
    exact ⟨av, an, ho, c2_punc an (T0 t) fun h => ENat.natCast_ne_top (e q) (ho.symm.trans h)⟩
  have tr : ∀ {q Q0} (hq : q ∈ C') (K0 : Q0 ∈ C') (ta tb : D)
      (aa : rs.atlas (π q) (Vp ta) (Ip ta))
      (ab : rs.atlas (π Q0) (Vp tb) (Ip tb)) (ha : AnalyticAt ℂ (Tp ta) 0)
      (pa : Filter.Tendsto (Tp ta) c2_p0 c2_p0) (σ : ℂ → ℂ) (z₀ : ℂ) (S0 : σ 0 = z₀)
      (wb : z₀ ∈ Wp tb) (hσ : AnalyticAt ℂ σ 0) (hb : AnalyticAt ℂ (Tp tb) z₀)
      (as : rs.atlas (π q) {u | Tp tb z₀ + u ∈ Vp tb} fun u => Ip tb (Tp tb z₀ + u))
      (sh : ∀ᶠ u in c2_p0, η.coeff {u | Tp tb z₀ + u ∈ Vp tb} (fun u => Ip tb (Tp tb z₀ + u)) u =
        η.coeff (Vp tb) (Ip tb) (Tp tb z₀ + u))
      (eq : ∀ᶠ z in nhds 0, ta.1.2 z = tb.1.2 (σ z)),
      ∀ᶠ z in c2_p0, pc ta.1.1 ta.1.2 z = pc tb.1.1 tb.1.2 (σ z) * deriv σ z :=
    fun {q Q0} hq K0 ta tb aa ab ha pa σ z₀ S0 wb hσ hb as sh eq => by
    rcases rs.chart_transition (hπ q hq) aa as with ⟨Wc, ρ, oc, zc, -, Rd, R0, ρ', Re⟩
    have Ra := c2_an Rd oc zc; rcases bihol_factor Ra R0 ρ' with ⟨-, -, -, -, Rp⟩
    have ce : ∀ᶠ z in nhds 0, Tp tb z₀ + ρ (Tp ta z) = Tp tb (σ z) := by
      filter_upwards [eq, (oW ta).mem_nhds (zW ta), c2_cev ha.continuousAt (T0 ta) (oc.mem_nhds zc),
        c2_cev hσ.continuousAt S0 ((oW tb).mem_nhds wb)] with z ez za zc zb
      exact (rs.chart_spec (hπ Q0 K0) ab).injOn (Re _ zc).1 (Te tb _ zb).1
        ((Re _ zc).2.symm.trans <|
          (Te ta z za).2.symm.trans <| (congr_arg π ez).trans (Te tb _ zb).2)
    filter_upwards [pa.eventually (η.change (hπ q hq) aa as oc zc Rd Re),
      pa.eventually (Rp.eventually sh), c2_nw ce.eventually_nhds, c2_nw ha.eventually_analyticAt,
      c2_nw hσ.eventually_analyticAt,
      c2_nw (c2_cev ha.continuousAt (T0 ta) Ra.eventually_analyticAt),
      c2_nw (c2_cev hσ.continuousAt S0 hb.eventually_analyticAt)] with z cz sz lc az Sz Rz bz
    dsimp only [pc]; rw [dif_pos ta.2, dif_pos tb.2, cz, sz, mul_assoc,
      (((c2_hd Rz).comp z (c2_hd az)).const_add _).deriv.symm.trans
      ((Filter.EventuallyEq.deriv_eq lc).trans ((c2_hd bz).comp z (c2_hd Sz)).deriv),
      lc.self_of_nhds, ← mul_assoc]
  let η' : RSMeroOneForm rs' := ⟨pc, fun q => e q * η.ord (π q) + (e q - 1), ?_, ?_, ?_⟩
  · rcases η'.finite_divisor with ⟨F', hF'⟩; refine ⟨η', F', hF', ?_⟩
    choose Fp hFp Fs using fun p : Fη => hfib p.1 (c2_mc hFη p.2).1
    let B := Fη.attach.biUnion Fp; let G := F' ∪ R ∪ B; have hG : ∀ q ∈ G, q ∈ C' := fun q hq => by
      simp only [G, B, Finset.mem_union, Finset.mem_biUnion] at hq
      rcases hq with (h | h) | ⟨p, -, h⟩
      exacts [(c2_mc hF' h).1, (c2_mc hR h).1, (c2_mc (hFp p) h).1]
    have sb : (∑ q ∈ B, (e q : ℤ) * η.ord (π q)) = ∑ q ∈ G, (e q : ℤ) * η.ord (π q) :=
      Finset.sum_subset Finset.subset_union_right fun q hq n => mul_eq_zero.2 <| .inr <|
        Classical.not_not.1 fun h0 => let hp := c2_ms hFη ⟨hπ q (hG q hq), h0⟩
          n <| Finset.mem_biUnion.2
            ⟨⟨_, hp⟩, Finset.mem_attach _ _, c2_ms (hFp ⟨_, hp⟩) ⟨hG q hq, rfl⟩⟩
    rw [c2_ssum c2_ul hG hF',
      c2_rsum c2_ur hG
        (fun q h => (hloc q h).1) hR]
    change (∑ q ∈ G, ((e q : ℤ) * η.ord (π q) + ((e q : ℤ) - 1))) = _
    rw [Finset.sum_add_distrib, ← sb, Finset.sum_biUnion fun a _ b _ h =>
      Finset.disjoint_left.2 fun _ x y => h <| Subtype.ext <|
        (c2_mc (hFp a) x).2.symm.trans (c2_mc (hFp b) y).2,
      Finset.mul_sum, ← Finset.sum_attach Fη fun p => (N : ℤ) * η.ord p]
    refine congr_arg (· + _) (Finset.sum_congr rfl fun p _ => ?_)
    rw [← Fs p, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ hq => by rw [(c2_mc (hFp p) hq).2]
  · intro q hq V' ι' a'; rcases sp hq a' with ⟨a, Ta, ho, pa⟩
    let t : D := ⟨(V', ι'), q, hq, a'⟩; have e1 := (hloc q hq).1; dsimp only [pc]; rw [dif_pos t.2]
    rcases c2_onat Ta ho with ⟨α, hα, A0, Av⟩
    rcases η.nf (π q) (hπ q hq) (Vp t) (Ip t) a with ⟨u, hu, u0, uv⟩
    refine ⟨fun z => α z ^ η.ord (π q) * u (Tp t z) * (e q * α z + z * deriv α z),
      ((analyticAt_zpow_of_ne hα A0 _).mul (((T0 t).symm ▸ hu).comp Ta)).mul
        ((analyticAt_const.mul hα).add (analyticAt_id.mul hα.deriv)),
      by simp [T0 t, zpow_ne_zero _ A0, u0, A0, Nat.cast_ne_zero.2 (by omega : e q ≠ 0)], ?_⟩
    filter_upwards [self_mem_nhdsWithin, pa.eventually uv, c2_nw Av.eventually_nhds,
      c2_nw hα.eventually_analyticAt] with z z0 Ez lc Az
    rw [Ez, Filter.EventuallyEq.deriv_eq lc, (c2_hd_pm e1 Az).deriv]
    conv_lhs => arg 1; arg 1; rw [lc.self_of_nhds]
    rw [mul_zpow, zpow_add₀ z0, zpow_mul, zpow_natCast,
      show (e q : ℤ) - 1 = ((e q - 1 : ℕ) : ℤ) by omega, zpow_natCast]; ring
  · intro q V₁ ι₁ V₂ ι₂ hq h₁ h₂ W σ o o0 Sd Se
    rcases sp hq h₁ with ⟨aa, ha, -, pa⟩; rcases sp hq h₂ with ⟨ab, hb, -, -⟩
    let tb : D := ⟨(V₂, ι₂), q, hq, h₂⟩
    exact tr hq hq ⟨(V₁, ι₁), q, hq, h₁⟩ tb aa ab ha pa σ 0 (c2_t0 hq h₁ h₂ (Se 0 o0)) (zW tb)
      (c2_an Sd o o0) hb (by simpa [T0 tb] using ab) (.of_forall fun _ => by simp [T0 tb])
      ((c2_om o o0).mono fun z hz => (Se z hz).2)
  · intro q V' ι' hq a'; have c := rs'.chart_spec hq a'
    rcases sp hq a' with ⟨ab, hb, -, -⟩; let tb : D := ⟨(V', ι'), q, hq, a'⟩
    filter_upwards [c.isOpen_V.mem_nhds c.zero_mem, (oW tb).mem_nhds (zW tb),
      c2_cev hb.continuousAt (T0 tb) (η.shift (hπ q hq) ab)] with z₀ hz₀ wb sh
    have qz := c.mapsTo z₀ hz₀; have az := rs'.chart_shift hq a' z₀ hz₀
    rcases sp qz az with ⟨aa, ha, -, pa⟩
    simpa [deriv_const_add] using tr qz hq ⟨_, _, qz, az⟩ tb aa ab ha pa (z₀ + ·) z₀ (add_zero _)
      wb (analyticAt_const.add analyticAt_id) (c2_an (Td tb) (oW tb) wb)
      ((Te tb z₀ wb).2.symm ▸ rs.chart_shift (hπ q hq) ab _ (Te tb z₀ wb).1) sh
      (.of_forall fun _ => rfl)
private noncomputable def projChartMap {n : ℕ} (V : Set ℂ) (γ : ℂ → Fin n → ℂ)
    (p₀ : ComplexProj n) (z : ℂ) : ComplexProj n :=
  by classical exact if h : z ∈ V ∧ γ z ≠ 0 then projMk (γ z) h.2 else p₀
private lemma hasDerivAt_coord {n : ℕ} {γ : ℂ → Fin n → ℂ} {z : ℂ}
    (hd : DifferentiableAt ℂ γ z) (i : Fin n) :
    HasDerivAt (fun w => γ w i) (deriv γ z i) z :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).hasFDerivAt.comp_hasDerivAt
    z hd.hasDerivAt
private lemma isHolomorphicCurveChart_shift {n : ℕ} {C : Set (ComplexProj n)} {p : ComplexProj n}
    {V : Set ℂ} {γ : ℂ → Fin n → ℂ} (hc : IsHolomorphicCurveChart C p V γ)
    {z₀ : ℂ} (hz₀ : z₀ ∈ V) :
    ∃ hγ0 : γ z₀ ≠ 0, IsHolomorphicCurveChart C (projMk (γ z₀) hγ0)
      {w : ℂ | z₀ + w ∈ V} (fun w => γ (z₀ + w)) := by
  rcases hc with ⟨hV, hd, -, hγ, -, im, U, hU, ij, rg, op⟩
  refine ⟨hγ z₀ hz₀, hV.preimage (continuous_const.add continuous_id),
    hd.comp (differentiableOn_id.const_add z₀) fun _ h => h, by simpa using hz₀,
    fun _ h => hγ _ h, by simp, fun _ h => by rw [deriv_comp_const_add]; exact im _ h, U, hU,
    fun ⟨_, h₁⟩ _ ⟨_, h₂⟩ _ h => Subtype.ext <| add_left_cancel <|
      congr_arg Subtype.val (@ij ⟨_, h₁⟩ trivial ⟨_, h₂⟩ trivial h),
    rg ▸ Set.ext fun _ => ⟨by rintro ⟨⟨w, h⟩, rfl⟩; exact ⟨⟨z₀ + w, h⟩, rfl⟩,
      by rintro ⟨⟨z, h⟩, rfl⟩; exact ⟨⟨z - z₀, by simpa using h⟩, by simp⟩⟩, fun W o s => ?_⟩
  rcases op ((· - z₀) ⁻¹' W) (o.preimage (continuous_id.sub continuous_const))
    (fun _ h => by simpa using s h) with ⟨U', o', e⟩
  exact ⟨U', o', e ▸ Set.ext fun _ =>
    ⟨by rintro ⟨⟨w, h⟩, m, rfl⟩; exact ⟨⟨z₀ + w, h⟩, by simpa using m, rfl⟩,
     by rintro ⟨⟨z, h⟩, m, rfl⟩; exact ⟨⟨z - z₀, by simpa using h⟩, m, by simp⟩⟩⟩
private abbrev c2_cs := @isHolomorphicCurveChart_shift
private lemma c2_sc {n : ℕ} {V₁ V₂ W : Set ℂ} {γ₁ γ₂ : ℂ → Fin n → ℂ} {τ : ℂ → ℂ}
    (O1 : IsOpen V₁) (D1 : DifferentiableOn ℂ γ₁ V₁) (O2 : IsOpen V₂) (z2 : (0 : ℂ) ∈ V₂)
    (D2 : DifferentiableOn ℂ γ₂ V₂) (hγ₁ : ∀ z ∈ V₁, γ₁ z ≠ 0) (hγ₂ : ∀ z ∈ V₂, γ₂ z ≠ 0)
    (s : W ⊆ V₁) (oW : IsOpen W) (zW : (0 : ℂ) ∈ W) (Ta : AnalyticAt ℂ τ 0) (T0 : τ 0 = 0)
    (mt : ∀ z (hz : z ∈ W), ∃ h : τ z ∈ V₂, projMk (γ₁ z) (hγ₁ z (s hz)) = projMk (γ₂ (τ z))
      (hγ₂ _ h)) :
    ∃ q : ℂ → ℂ, AnalyticAt ℂ q 0 ∧ q 0 ≠ 0 ∧ ∀ᶠ z in nhds 0, γ₁ z = q z • γ₂ (τ z) := by
  rcases Function.ne_iff.1 (hγ₂ 0 z2) with ⟨j, hj⟩
  have a2 := (T0.symm ▸ c2_ac O2 z2 D2 j).comp Ta; have j0 : γ₂ (τ 0) j ≠ 0 := T0.symm ▸ hj
  refine ⟨fun z => γ₁ z j / γ₂ (τ z) j, (c2_ac O1 (s zW) D1 j).div a2 j0, ?_, ?_⟩
  · rcases (c2_pe _ _).1 (mt 0 zW).2 with ⟨c, c0, ce⟩
    simpa [ce, mul_div_cancel_right₀ _ j0] using c0
  · filter_upwards [oW.mem_nhds zW, a2.continuousAt.eventually_ne j0] with z hz nz
    rcases (c2_pe _ _).1 (mt z hz).2 with ⟨c, -, ce⟩
    have nz' : γ₂ (τ z) j ≠ 0 := nz; simp [ce, mul_div_cancel_right₀ _ nz']
private lemma isHolomorphicCurveChart_transition {n : ℕ} {C : Set (ComplexProj n)}
    {p : ComplexProj n} {V₁ V₂ : Set ℂ} {γ₁ γ₂ : ℂ → Fin n → ℂ}
    (hc₁ : IsHolomorphicCurveChart C p V₁ γ₁) (hc₂ : IsHolomorphicCurveChart C p V₂ γ₂) :
    ∃ (W : Set ℂ) (τ : ℂ → ℂ) (hγ₁ : ∀ z ∈ V₁, γ₁ z ≠ 0) (hγ₂ : ∀ z ∈ V₂, γ₂ z ≠ 0)
      (hWV : W ⊆ V₁),
      IsOpen W ∧ (0 : ℂ) ∈ W ∧ DifferentiableOn ℂ τ W ∧ τ 0 = 0 ∧ deriv τ 0 ≠ 0 ∧
      ∀ (z : ℂ) (hz : z ∈ W), ∃ hτ : τ z ∈ V₂,
        projMk (γ₁ z) (hγ₁ z (hWV hz)) = projMk (γ₂ (τ z)) (hγ₂ (τ z) hτ) := by
  rcases hc₁ with ⟨O1, D1, z1, hγ₁, p₁, i1, U₁, -, -, g3, -⟩
  rcases hc₂ with ⟨O2, D2, z2, hγ₂, p₂, i2, -, -, -, -, P2⟩
  rcases Function.ne_iff.1 (hγ₂ 0 z2) with ⟨j, hj⟩
  have ⟨k, hk⟩ : ∃ k, deriv γ₂ 0 k * γ₂ 0 j - γ₂ 0 k * deriv γ₂ 0 j ≠ 0 := by
    by_contra h; refine i2 0 z2 ⟨deriv γ₂ 0 j / γ₂ 0 j, funext fun k => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj, mul_comm (deriv γ₂ 0 j),
      sub_eq_zero.1 (Classical.not_not.1 fun e => h ⟨k, e⟩)]
  have dk := fun i => hasDerivAt_coord (D2.differentiableAt (O2.mem_nhds z2)) i
  rcases exists_analytic_local_inverse (((c2_ac O2 z2 D2 k).div (c2_ac O2 z2 D2 j) hj).sub
    analyticAt_const) (sub_self _) ((((dk k).div (dk j) hj).sub_const _).deriv.symm ▸
      div_ne_zero hk (pow_ne_zero 2 hj)) with ⟨ψ, hY, Y0, lf, -⟩
  rcases c2_nb (lf.and (c2_om O2 z2)) with ⟨R2, j2, B2⟩
  rcases P2 (c2_B R2) Metric.isOpen_ball (fun _ h => (B2 h).2) with ⟨U', oU, Ue⟩
  rcases (c2_pe (hγ₁ 0 z1) (hγ₂ 0 z2)).1 (p₁.trans p₂.symm) with ⟨C0, c0, E0⟩
  let α : ℂ → ℂ := fun z => γ₁ z k / γ₁ z j - γ₂ 0 k / γ₂ 0 j
  have A0 : α 0 = 0 := by simp [α, E0, mul_div_mul_left _ _ c0]
  let τ := ψ ∘ α; have T0 : τ 0 = 0 := by simp [τ, A0, Y0]
  have Ta : AnalyticAt ℂ τ 0 := (A0 ▸ hY).comp (((c2_ac O1 z1 D1 k).div
    (c2_ac O1 z1 D1 j) (by simp [E0, mul_ne_zero c0 hj])).sub analyticAt_const)
  have po := O1.isOpenMap_subtype_val _
    (oU.preimage (continuous_projMk_comp D1.continuousOn.domRestrict fun z : V₁ => hγ₁ z.1 z.2))
  have Zu : projMk (γ₁ 0) (hγ₁ 0 z1) ∈ U' :=
    p₁.symm ▸ (Ue ▸ ⟨⟨0, z2⟩, Metric.mem_ball_self j2, p₂⟩ : p ∈ C ∩ U').2
  rcases c2_nb ((c2_om po ⟨⟨0, z1⟩, Zu, rfl⟩).and Ta.eventually_analyticAt) with ⟨R1, j1, B1⟩
  have s : c2_B R1 ⊆ V₁ := fun _ h => by rcases (B1 h).1 with ⟨u, -, rfl⟩; exact u.2
  have mt : ∀ z (hz : z ∈ c2_B R1), ∃ h : τ z ∈ V₂,
      projMk (γ₁ z) (hγ₁ z (s hz)) = projMk (γ₂ (τ z)) (hγ₂ _ h) := fun z hz => by
    rcases (B1 hz).1 with ⟨⟨z', zV⟩, zU, e⟩
    dsimp only at e; subst z'; have hCU : projMk (γ₁ z) (hγ₁ z zV) ∈ C ∩ U' :=
      ⟨(g3 ▸ Set.mem_range_self (⟨z, zV⟩ : V₁)).1, zU⟩
    rw [← Ue] at hCU; rcases hCU with ⟨⟨w, wV⟩, wb, we⟩
    rcases (c2_pe _ _).1 we.symm with ⟨c, hc, ce⟩
    have Tw : τ z = w := by
      simp only [τ, Function.comp_apply, α, ce, Pi.smul_apply, smul_eq_mul,
        mul_div_mul_left _ _ hc]; exact (B2 wb).1
    exact ⟨Tw ▸ wV, (c2_pe _ _).2 ⟨c, hc, Tw.symm ▸ ce⟩⟩
  refine ⟨c2_B R1, τ, hγ₁, hγ₂, s, Metric.isOpen_ball, Metric.mem_ball_self j1, fun _ h =>
    (B1 h).2.differentiableAt.differentiableWithinAt, T0, fun d0 => ?_, mt⟩
  rcases c2_sc O1 D1 O2 z2 D2 hγ₁ hγ₂ s Metric.isOpen_ball (Metric.mem_ball_self j1) Ta T0 mt
    with ⟨q, qa, q0, qe⟩
  refine i1 0 z1 ⟨deriv q 0 / q 0, funext fun i => ?_⟩
  have hc : HasDerivAt (fun z => γ₂ (τ z) i) 0 0 := by
    simpa [Function.comp_def, d0] using
      HasDerivAt.comp (0 : ℂ) (T0.symm ▸ c2_hd (c2_ac O2 z2 D2 i)) (c2_hd Ta)
  have dm : deriv (fun x => (q x • γ₂ (τ x)) i) 0 = _ := ((c2_hd qa).mul hc).deriv
  rw [(hasDerivAt_coord (D1.differentiableAt (O1.mem_nhds z1)) i).deriv.symm,
    Filter.EventuallyEq.deriv_eq (qe.mono fun _ h => congr_fun h i), dm, qe.self_of_nhds]
  simp only [T0, mul_zero, add_zero, Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ q0]
private abbrev c2_ct := @isHolomorphicCurveChart_transition
private noncomputable def compactRSOfSmoothCurve {C : Set (ComplexProj 4)}
    (hC : IsSmoothComplexProjectiveCurve C) : CompactRS (ComplexProj 4) C :=
  { isCompact := hC.2.2.1
    isConnected := hC.2.1
    atlas := fun p V ι => p ∈ C ∧ ∃ γ : ℂ → Fin 4 → ℂ, IsHolomorphicCurveChart C p V γ ∧
      ∃ hγ : ∀ z ∈ V, γ z ≠ 0, ∀ (z : ℂ) (hz : z ∈ V), ι z = projMk (γ z) (hγ z hz)
    chart_spec := fun {_ V _} _ ⟨_, _, ⟨o, d, z0, _, hp, _, _, _, ij, rg, op⟩, hγ, hI⟩ =>
      ⟨o, z0, (hI 0 z0).trans hp,
        fun z h => (hI z h).symm ▸ (rg ▸ Set.mem_range_self (⟨z, h⟩ : V)).1,
        fun _ h₁ _ h₂ h => congr_arg Subtype.val
          (@ij ⟨_, h₁⟩ trivial ⟨_, h₂⟩ trivial ((hI _ h₁).symm.trans (h.trans (hI _ h₂)))),
        continuousOn_iff_continuous_domRestrict.2 <|
          (continuous_projMk_comp d.continuousOn.domRestrict fun z => hγ z.1 z.2).congr
            fun z => (hI z.1 z.2).symm,
        fun W oW s => let ⟨U', o', e⟩ := op W oW s; ⟨U', o', e ▸ Set.ext fun _ =>
          ⟨by rintro ⟨z, h, rfl⟩; exact ⟨⟨z, s h⟩, h, (hI z (s h)).symm⟩,
           by rintro ⟨⟨z, zV⟩, h, rfl⟩; exact ⟨z, h, hI z zV⟩⟩⟩⟩
    chart_exists := fun p hp => let ⟨V, γ, c⟩ := hC.2.2.2 p hp; let ⟨_, hγ, _⟩ := c.2.2
      ⟨V, projChartMap V γ p, hp, γ, c, hγ, fun z h => by simp [projChartMap, h, hγ z h]⟩
    chart_shift := fun {_ V _} _ ⟨_, γ, c, hγ, hI⟩ z h =>
      let ⟨_, cs⟩ := c2_cs c h; let ⟨_, _, _, _, _, _, _, rg, _⟩ := c.2.2
      ⟨(hI z h).symm ▸ (rg ▸ Set.mem_range_self (⟨z, h⟩ : V)).1, fun w => γ (z + w),
        (hI z h).symm ▸ cs,
        fun _ m => hγ _ m, fun _ m => hI _ m⟩
    chart_transition := fun _ ⟨_, _, C1, _, ι₁⟩ ⟨_, _, C2, _, ι₂⟩ =>
      let ⟨W, τ, _, _, s, o, z0, d, T0, τ', m⟩ := c2_ct C1 C2
      ⟨W, τ, o, z0, s, d, T0, τ', fun z h => let ⟨t, e⟩ := m z h
        ⟨t, (ι₁ z (s h)).trans (e.trans (ι₂ _ t).symm)⟩⟩ }
private noncomputable abbrev c2_rs := @compactRSOfSmoothCurve
private lemma c2_at {C : Set (c2_P 4)} {hC : c2_sc4 C} {p : c2_P 4}
    {V : Set ℂ} {γ : ℂ → Fin 4 → ℂ} (hp : p ∈ C) (c : c2_ic C p V γ) :
    ∃ hγ : ∀ z ∈ V, γ z ≠ 0, (∀ z (h : z ∈ V), projChartMap V γ p z = projMk (γ z) (hγ z h)) ∧
      (c2_rs hC).atlas p V (projChartMap V γ p) :=
  let ⟨_, hγ, _⟩ := c.2.2
  have h : ∀ z (m : z ∈ V), projChartMap V γ p z = projMk (γ z) (hγ z m) :=
    fun z m => by simp [projChartMap, m, hγ z m]
  ⟨hγ, h, hp, γ, c, hγ, h⟩
private lemma analyticAt_mvPoly_comp {n : ℕ} (G : MvPolynomial (Fin n) ℂ) {V : Set ℂ}
    {γ : ℂ → Fin n → ℂ} (hV : IsOpen V) {z : ℂ} (hz : z ∈ V) (hd : DifferentiableOn ℂ γ V) :
    AnalyticAt ℂ (fun w => MvPolynomial.eval (γ w) G) z := by
  simp_rw [MvPolynomial.eval_eq']
  refine Finset.analyticAt_fun_sum _ fun μ _ => analyticAt_const.mul ?_
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simpa using analyticAt_const
  | insert a _ ha ih =>
    simp only [Finset.prod_insert ha]; exact ((c2_ac hV hz hd a).pow _).mul ih
private abbrev c2_am := @analyticAt_mvPoly_comp
private lemma homog_poly_local_order {C : Set (ComplexProj 4)} {k : ℕ}
    (hC : IsSmoothComplexProjectiveCurve C) {G : MvPolynomial (Fin 4) ℂ} (hGk : G.IsHomogeneous k)
    (hnz : ∃ (v : Fin 4 → ℂ) (hv : v ≠ 0), projMk v hv ∈ C ∧ MvPolynomial.eval v G ≠ 0) :
    ∃ ord : ComplexProj 4 → ℕ, ∀ p ∈ C, ∀ V γ, IsHolomorphicCurveChart C p V γ →
      analyticOrderAt (fun z => MvPolynomial.eval (γ z) G) 0 = (ord p : ℕ∞) := by
  classical
  let rs := c2_rs hC; have ind : ∀ {p V₁ γ₁ V₂ γ₂}, c2_ic C p V₁ γ₁ → c2_ic C p V₂ γ₂ →
      analyticOrderAt (fun z => c2_ev (γ₁ z) G) 0 = analyticOrderAt (fun z => c2_ev (γ₂ z) G) 0 :=
      fun {_ _ γ₁ _ γ₂} C1 C2 => by
    rcases c2_ct C1 C2 with ⟨W, τ, g₁, g₂, s, o, z0, Td, T0, τ', mt⟩
    have Ta := c2_an Td o z0; rcases C2.2.2 with ⟨z2, -⟩; have G2 := c2_am G C2.1 z2 C2.2.1
    rcases c2_sc C1.1 C1.2.1 C2.1 z2 C2.2.1 g₁ g₂ s o z0 Ta T0 mt with ⟨q, qa, q0, qe⟩
    have ev : (fun z => c2_ev (γ₁ z) G) =ᶠ[nhds 0]
        (fun z => q z ^ k) * ((fun w => c2_ev (γ₂ w) G) ∘ τ) :=
      qe.mono fun _ h => by simp [c2_ev, h, c2_es hGk]
    have pa : AnalyticAt ℂ (fun z => q z ^ k) 0 := qa.pow k
    rw [← analyticOrderAt_comp_bihol G2 Ta T0 τ', analyticOrderAt_congr ev,
      analyticOrderAt_mul pa ((T0.symm ▸ G2).comp Ta),
      pa.analyticOrderAt_eq_zero.2 (pow_ne_zero k q0), zero_add]
  let S := {p ∈ C | ∃ V γ, c2_ic C p V γ ∧ c2_ao (fun z => c2_ev (γ z) G) = ⊤}
  have nt : ∀ p ∈ C, p ∉ S := fun p₀ _ H0 => by
    have SC : S = C := rs.eq_of_locally_const (fun _ h => h.1) ⟨p₀, H0⟩ fun p hp => by
      rcases hC.2.2.2 p hp with ⟨V, γ, c⟩; rcases c.2.2 with ⟨z0, -⟩
      rcases c2_at (hC := hC) hp c with ⟨_, hI, a⟩
      by_cases ht : c2_ao (fun z => c2_ev (γ z) G) = ⊤
      · rcases c2_nb ((c2_om c.1 z0).and (analyticOrderAt_eq_top.1 ht).eventually_nhds)
          with ⟨ε, hE, b⟩
        exact ⟨V, _, a, c2_B ε, Metric.isOpen_ball, Metric.mem_ball_self hE, fun _ h => (b h).1,
          .inl fun z h => ⟨(rs.chart_spec hp a).mapsTo z (b h).1, _, _,
            (hI z (b h).1).symm ▸ (c2_cs c (b h).1).2,
            analyticOrderAt_eq_top.2 (c2_aev z (b h).2)⟩⟩
      · rcases c2_nb ((c2_om c.1 z0).and (c2_ew ((c2_am G c.1 z0
          c.2.1).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun e =>
            ht (analyticOrderAt_eq_top.2 e)))) with ⟨ε, hE, b⟩
        refine ⟨V, _, a, c2_B ε, Metric.isOpen_ball, Metric.mem_ball_self hE, fun _ h => (b h).1,
          .inr fun z h ⟨_, _, _, c', t'⟩ => ?_⟩
        have t'' := (ind c' ((hI z (b h).1).symm ▸ (c2_cs c (b h).1).2)).symm.trans t'
        exact if z0 : z = 0 then ht (by simpa [z0] using t'')
          else (b h).2 z0 (by simpa using (analyticOrderAt_eq_top.1 t'').self_of_nhds)
    rcases hnz with ⟨v, hv, vC, vn⟩
    rcases (SC.symm ▸ vC : projMk v hv ∈ S) with ⟨-, _, γ, ⟨-, -, z0, hγ, Pg, -⟩, ht⟩
    rcases (c2_pe (hγ 0 z0) hv).1 Pg with ⟨c, c0, ce⟩; exact mul_ne_zero (pow_ne_zero k c0) vn
      (by simpa [ce, c2_es hGk] using (analyticOrderAt_eq_top.1 ht).self_of_nhds)
  choose _ G0 C0 using fun p : C => hC.2.2.2 p.1 p.2
  refine ⟨fun p => if h : p ∈ C then analyticOrderNatAt (fun z => c2_ev (G0 ⟨p, h⟩ z) G) 0 else 0,
    fun p hp _ _ c => ?_⟩
  dsimp only; rw [dif_pos hp, ind c (C0 ⟨p, hp⟩),
    Nat.cast_analyticOrderNatAt fun t => nt p hp ⟨hp, _, _, C0 ⟨p, hp⟩, t⟩]
private noncomputable def iterDslope : ℕ → (ℂ → ℂ) → ℂ → ℂ
  | 0, f => f
  | m + 1, f => dslope (iterDslope m f) 0
private lemma analyticAt_iterDslope {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∀ m : ℕ, AnalyticAt ℂ (iterDslope m f) 0 := fun
  | 0 => hf
  | m + 1 => by
    rcases c2_nb (analyticAt_iterDslope hf m).eventually_analyticAt with ⟨r, hr, b⟩
    exact c2_an ((Complex.differentiableOn_dslope (Metric.ball_mem_nhds 0 hr)).2
      fun _ h => (b h).differentiableAt.differentiableWithinAt)
      Metric.isOpen_ball (Metric.mem_ball_self hr)
private lemma c2_dpm {f u : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hu : AnalyticAt ℂ u 0) :
    ∀ {m n : ℕ}, m ≤ n → (∀ᶠ z in nhds 0, f z = z ^ n * u z) →
      iterDslope m f =ᶠ[nhds 0] fun z => z ^ (n - m) * u z
  | 0, _, _, h => h
  | m + 1, n, mn, h => by
    have ih := c2_dpm hf hu (Nat.le_of_succ_le mn) h
    have hp : ∀ᶠ z in c2_p0, iterDslope (m + 1) f z = z ^ (n - (m + 1)) * u z := by
      filter_upwards [c2_nw ih, self_mem_nhdsWithin] with z hz z0
      rw [iterDslope, dslope_of_ne _ z0, slope_def_field, hz, ih.eq_of_nhds, zero_pow (by omega),
        show n - m = n - (m + 1) + 1 by omega, pow_succ]
      simp only [zero_mul, sub_zero, mul_right_comm _ z]; exact mul_div_cancel_right₀ _ z0
    have h0 := tendsto_nhds_unique
      (((analyticAt_iterDslope hf (m + 1)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).congr' hp)
      (((analyticAt_id.pow _).mul hu).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    exact (c2_ew hp).mono fun z hz => if e : z = 0 then e ▸ h0 else hz e
private lemma iterDslope_order_spec {f : ℂ → ℂ} {n : ℕ} (hf : AnalyticAt ℂ f 0)
    (hord : analyticOrderAt f 0 = (n : ℕ∞)) :
    (∀ j < n, iterDslope j f 0 = 0) ∧ iterDslope n f 0 ≠ 0 ∧
      ∀ m ≤ n, f =ᶠ[nhds 0] fun z => z ^ m * iterDslope m f z := by
  rcases c2_onat hf hord with ⟨u, hu, u0, hv⟩
  refine ⟨fun j hj => by simp [(c2_dpm hf hu hj.le hv).eq_of_nhds, Nat.sub_ne_zero_of_lt hj],
    by simpa [(c2_dpm hf hu le_rfl hv).eq_of_nhds] using u0, fun m hm => ?_⟩
  filter_upwards [hv, c2_dpm hf hu hm hv] with z h1 h2
  rw [h1, h2, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hm]
private lemma tendsto_projMk_of_continuousAt {n : ℕ} {φ : ℂ → Fin n → ℂ} {z₀ : ℂ}
    (hc : ContinuousAt φ z₀) (h0 : φ z₀ ≠ 0) (dflt : ComplexProj n) :
    Filter.Tendsto (fun w => if h : φ w ≠ 0 then projMk (φ w) h else dflt)
      (nhdsWithin z₀ {z₀}ᶜ) (nhds (projMk (φ z₀) h0)) :=
  Filter.tendsto_iff_forall_eventually_mem.2 fun _ hS => by
  have hq : ContinuousAt (fun v : {x : Fin n → ℂ // x ≠ 0} => projMk v.1 v.2) ⟨φ z₀, h0⟩ :=
    continuous_quot_mk.continuousAt
  rcases Metric.mem_nhds_iff.1 (hq hS) with ⟨η, hη, b⟩
  filter_upwards [nhdsWithin_le_nhds (hc.eventually_ne h0),
    nhdsWithin_le_nhds (hc (Metric.ball_mem_nhds _ hη))] with w wn wd
  simpa [wn] using b (a := (⟨φ w, wn⟩ : {x : Fin n → ℂ // x ≠ 0})) wd
private lemma c2_toRS {C : Set (c2_P 4)} (hC : c2_sc4 C)
    {f : c2_P 4 → c2_P 2} {e : c2_P 4 → ℕ} (hf : IsHolomorphicMapToP1 C f)
    (he : ∀ p ∈ C, HasLocalMultiplicity C f p (e p)) :
    let rs := c2_rs hC
    RSHolMapToP1 rs f ∧ ∀ p ∈ C, 1 ≤ e p ∧ ∀ V ι, rs.atlas p V ι →
      ∀ (W : Set ℂ) (φ : ℂ → Fin 2 → ℂ), IsOpen W → (0 : ℂ) ∈ W → DifferentiableOn ℂ φ W →
      ∀ hφ : ∀ z ∈ W, φ z ≠ 0, (∀ z (hz : z ∈ W), f (ι z) = projMk (φ z) (hφ z hz)) →
        c2_ao (fun z => φ 0 0 * φ z 1 - φ 0 1 * φ z 0) = e p :=
  ⟨fun p hp _ _ ⟨_, γ, c, _, hI⟩ => let ⟨W, φ, o, z0, s, d, _, hφ, fe⟩ := hf p hp _ γ c
    ⟨W, φ, o, z0, s, d, hφ, fun z h => (hI z (s h)).symm ▸ fe z h⟩,
   fun p hp => ⟨(he p hp).1, fun V _ ⟨_, γ, c, hγ, hI⟩ W φ o z0 d hφ fe => let ⟨zV, _⟩ := c.2.2
    (he p hp).2 V γ c (W ∩ V) φ (o.inter c.1) ⟨z0, zV⟩ Set.inter_subset_right
      (d.mono Set.inter_subset_left) (fun _ h => hγ _ h.2) (fun _ h => hφ _ h.1)
      fun _ h => hI _ h.2 ▸ fe _ h.1⟩⟩
private lemma mapToP1_of_homog_pair {C : Set (ComplexProj 4)} {k : ℕ}
    (hC : IsSmoothComplexProjectiveCurve C) {G₀ G₁ : MvPolynomial (Fin 4) ℂ}
    (hG₀ : G₀.IsHomogeneous k) (hG₁ : G₁.IsHomogeneous k)
    {ord₀ ord₁ : ComplexProj 4 → ℕ}
    (ho₀ : ∀ p ∈ C, ∀ V γ, IsHolomorphicCurveChart C p V γ →
      analyticOrderAt (fun z => MvPolynomial.eval (γ z) G₀) 0 = (ord₀ p : ℕ∞))
    (ho₁ : ∀ p ∈ C, ∀ V γ, IsHolomorphicCurveChart C p V γ →
      analyticOrderAt (fun z => MvPolynomial.eval (γ z) G₁) 0 = (ord₁ p : ℕ∞))
    (hsep : ∃ p₁ ∈ C, ∃ p₂ ∈ C, ord₀ p₁ < ord₁ p₁ ∧ ord₁ p₂ ≤ ord₀ p₂) :
    ∃ (f : ComplexProj 4 → ComplexProj 2) (m : ℕ) (e : ComplexProj 4 → ℕ),
      1 ≤ m ∧ HasMapDegreeToP1 C f m ∧ (∀ p ∈ C, HasLocalMultiplicity C f p (e p)) ∧
      (∀ (h10 : (![1, 0] : Fin 2 → ℂ) ≠ 0), (∀ p ∈ C, f p = projMk ![1, 0] h10 ↔ ord₀ p < ord₁ p) ∧
        (∀ p ∈ C, ord₀ p < ord₁ p → e p = ord₁ p - ord₀ p)) := by
  classical
  let μ := fun p => min (ord₀ p) (ord₁ p)
  let G : Fin 2 → MvPolynomial (Fin 4) ℂ := ![G₀, G₁]
  have hG : ∀ r, (G r).IsHomogeneous k := fun r => by fin_cases r; exacts [hG₀, hG₁]
  let L : c2_P 4 → (ℂ → Fin 4 → ℂ) → ℂ → Fin 2 → ℂ :=
    fun p γ z r => iterDslope (μ p) (fun w => c2_ev (γ w) (G r)) z
  have ls : ∀ p ∈ C, ∀ V γ, c2_ic C p V γ →
      (∀ r, AnalyticAt ℂ (fun z => L p γ z r) 0) ∧ L p γ 0 ≠ 0 ∧
      (L p γ 0 1 = 0 ↔ ord₀ p < ord₁ p) ∧
      ∀ᶠ z in nhds (0 : ℂ), ∀ r, c2_ev (γ z) (G r) = z ^ μ p * L p γ z r := by
    intro p hp V γ c; rcases c.2.2 with ⟨z0, -⟩; have an := fun r => c2_am (G r) c.1 z0 c.2.1
    rcases iterDslope_order_spec (an 0) (ho₀ p hp V γ c) with ⟨-, n0, f0⟩
    rcases iterDslope_order_spec (an 1) (ho₁ p hp V γ c) with ⟨l1, n1, f1⟩
    refine ⟨fun r => analyticAt_iterDslope (an r) _, fun hz => ?_,
      ⟨fun h1 => not_le.1 fun h => n1 (by simpa [L, μ, Nat.min_eq_right h] using h1),
       fun h => by simpa [L, μ, Nat.min_eq_left h.le] using l1 _ h⟩, ?_⟩
    · by_cases h : ord₀ p ≤ ord₁ p
      · exact n0 (by simpa [L, μ, Nat.min_eq_left h] using congr_fun hz 0)
      · exact n1 (by simpa [L, μ, Nat.min_eq_right (le_of_not_ge h)] using congr_fun hz 1)
    · filter_upwards [f0 _ (Nat.min_le_left _ _), f1 _ (Nat.min_le_right _ _)] with z e0 e1 r
      fin_cases r <;> assumption
  choose _ Gc cc using fun p : C => hC.2.2.2 p.1 p.2
  let f : c2_P 4 → c2_P 2 := fun p => if h : p ∈ C then
    projMk (L p (Gc ⟨p, h⟩) 0) (ls p h _ _ (cc ⟨p, h⟩)).2.1 else projMk ![1, 0] (c2_1c 0)
  have f10 : ∀ h10 : (![1, 0] : Fin 2 → ℂ) ≠ 0, ∀ p ∈ C,
      f p = projMk ![1, 0] h10 ↔ ord₀ p < ord₁ p := fun h10 p hp => by
    rcases ls p hp _ _ (cc ⟨p, hp⟩) with ⟨-, hn, iff, -⟩; simp only [f, dif_pos hp, ← iff]
    exact ⟨fun h => by simpa using (c2_pw _ h10).1 h 1 0, fun h1 => (c2_pe _ h10).2
      ⟨_, fun h0 => hn (by ext r; fin_cases r <;> assumption), by ext r; fin_cases r <;> simp [h1]⟩⟩
  have fl : ∀ p ∈ C, ∀ V γ, c2_ic C p V γ → ∃ W, IsOpen W ∧ (0 : ℂ) ∈ W ∧
      W ⊆ V ∧ DifferentiableOn ℂ (L p γ) W ∧ ∃ (hγ : ∀ z ∈ W, γ z ≠ 0) (hφ : ∀ z ∈ W, L p γ z ≠ 0),
        ∀ z (hz : z ∈ W), f (projMk (γ z) (hγ z hz)) = projMk (L p γ z) (hφ z hz) := by
    intro p hp V γ c; rcases ls p hp V γ c with ⟨an, n0, -, fc⟩
    rcases c.2.2 with ⟨z0, GV, Pg, -, U, -, -, rg, -⟩
    rcases c2_nb ((c2_om c.1 z0).and (((an 0).eventually_analyticAt.and
      (an 1).eventually_analyticAt).and (((continuousAt_pi.2 fun r => (an r).continuousAt
        ).eventually_ne n0).and fc))) with ⟨ε, hE, b⟩
    refine ⟨c2_B ε, Metric.isOpen_ball, Metric.mem_ball_self hE, fun _ h => (b h).1,
      fun _ h => differentiableWithinAt_pi.2 fun r => by fin_cases r; exacts
        [(b h).2.1.1.differentiableAt.differentiableWithinAt,
         (b h).2.1.2.differentiableAt.differentiableWithinAt],
      fun _ h => GV _ (b h).1, fun _ h => (b h).2.2.1, fun z hz => ?_⟩
    by_cases h0 : z = 0
    · subst h0; rw [Pg]; dsimp only [f]; rw [dif_pos hp]; symm
      let c' := cc ⟨p, hp⟩; rcases ls p hp _ _ c' with ⟨bn, -, -, fb⟩
      rcases c2_ct c c' with ⟨Wt, τ, g₁, g₂, s, ot, zt, Td, T0, τ', mt⟩
      have Ta := c2_an Td ot zt; rcases bihol_factor Ta T0 τ' with ⟨-, -, -, -, Tp⟩
      rcases c'.2.2 with ⟨z2, -⟩
      rcases c2_sc c.1 c.2.1 c'.1 z2 c'.2.1 g₁ g₂ s ot zt Ta T0 mt with ⟨q, qa, q0, qe⟩
      refine (c2_pw _ _).2 fun i j => ?_
      have ev : ∀ᶠ w in c2_p0, L p γ w i * L p (Gc ⟨p, hp⟩) (τ w) j =
          L p γ w j * L p (Gc ⟨p, hp⟩) (τ w) i := by
        filter_upwards [self_mem_nhdsWithin, Tp.eventually self_mem_nhdsWithin, c2_nw qe,
          c2_nw (qa.continuousAt.eventually_ne q0), c2_nw fc,
          c2_nw (c2_cev Ta.continuousAt T0 fb)] with w w0 Tw qw q1 fw f1
        have hr : ∀ r, w ^ μ p * L p γ w r = q w ^ k * τ w ^ μ p * L p (Gc ⟨p, hp⟩) (τ w) r :=
          fun r => by rw [← fw r, qw, c2_ev, c2_es (hG r), f1 r, ← mul_assoc]
        exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (μ p) w0)
          (mul_ne_zero (pow_ne_zero k q1) (pow_ne_zero (μ p) Tw)))
          (by linear_combination congr_arg₂ (· * ·) (hr i) (hr j).symm)
      have cb := fun r => ContinuousAt.comp (f := τ) (T0.symm ▸ (bn r).continuousAt) Ta.continuousAt
      simpa [T0] using tendsto_nhds_unique
        (((((an i).continuousAt.mul (cb j)).tendsto.mono_left nhdsWithin_le_nhds)).congr' ev)
        (((an j).continuousAt.mul (cb i)).tendsto.mono_left nhdsWithin_le_nhds)
    · have qC : projMk (γ z) (GV z (b hz).1) ∈ C :=
        (rg ▸ Set.mem_range_self (⟨z, (b hz).1⟩ : V)).1
      dsimp only [f]; rw [dif_pos qC]; rcases (cc ⟨_, qC⟩).2.2 with ⟨z2, hγ', pγ', -⟩
      rcases (c2_pe (hγ' 0 z2) (GV z (b hz).1)).1 pγ' with ⟨C0, c0, ce⟩
      have fb := (ls _ qC _ _ (cc ⟨_, qC⟩)).2.2.2.self_of_nhds
      have hr : ∀ r, (0 : ℂ) ^ μ _ * L _ (Gc ⟨_, qC⟩) 0 r = C0 ^ k * z ^ μ p * L p γ z r :=
        fun r => by rw [← fb r, ce, c2_ev, c2_es (hG r), (b hz).2.2.2 r, ← mul_assoc]
      have nz := mul_ne_zero (pow_ne_zero k c0) (pow_ne_zero (μ p) h0)
      have m0 : μ _ = 0 := Classical.not_not.1 fun m => (b hz).2.2.1 <| funext fun r => by
        have e := hr r; rw [zero_pow m, zero_mul] at e; exact (mul_eq_zero.1 e.symm).resolve_left nz
      exact (c2_pe _ _).2 ⟨_, nz, funext fun r => by simpa [m0] using hr r⟩
  have fh : IsHolomorphicMapToP1 C f := fun p hp V γ c => let ⟨W, h⟩ := fl p hp V γ c; ⟨W, L p γ, h⟩
  have fr : RSHolMapToP1 (c2_rs hC) f := fun p hp _ _ ⟨_, γ, c, _, hI⟩ =>
    let ⟨W, φ, o, z0, s, d, _, hφ, e⟩ := fh p hp _ γ c
    ⟨W, φ, o, z0, s, d, hφ, fun z h => (hI z (s h)).symm ▸ e z h⟩
  rcases hsep with ⟨p₁, hp₁, p₂, hp₂, lt, le⟩
  rcases (c2_rs hC).nonconst_map_to_P1 fr ⟨p₁, hp₁, p₂, hp₂, fun e =>
    not_lt_of_ge le ((f10 (c2_1c 0) p₂ hp₂).1 (e.symm.trans ((f10 (c2_1c 0) p₁ hp₁).2 lt)))⟩
    with ⟨m, e, m1, he, fib, -⟩
  have em : ∀ p ∈ C, HasLocalMultiplicity C f p (e p) := fun p hp =>
    ⟨(he p hp).1, fun V γ c W φ o z0 s d _ hφ fe => let ⟨_, hI, a⟩ := c2_at (hC := hC) hp c
      (he p hp).2 V _ a W φ o z0 d hφ fun z h => (hI z (s h)).symm ▸ fe z h⟩
  refine ⟨f, m, e, m1, ⟨fh, ⟨e, em⟩, fun q e' he' => ?_⟩, em,
    fun h10 => ⟨f10 h10, fun p hp lt => ?_⟩⟩
  · rcases fib q with ⟨F, hF, hs⟩; refine ⟨F, hF, hs ▸ Finset.sum_congr rfl fun p m => ?_⟩
    have pC := (c2_mc hF m).1; rcases hC.2.2.2 p pC with ⟨V, γ, c⟩
    rcases fh p pC V γ c with ⟨W, φ, o, z0, s, d, hγ, hφ, fe⟩
    exact ENat.natCast_inj.1 (((he' p pC).2 V γ c W φ o z0 s d hγ hφ fe).symm.trans
      ((em p pC).2 V γ c W φ o z0 s d hγ hφ fe))
  · rcases hC.2.2.2 p hp with ⟨V, γ, c⟩; rcases fl p hp V γ c with ⟨W, o, z0, s, d, hγ, hφ, fe⟩
    rcases ls p hp V γ c with ⟨an, -, iff, -⟩; have h1z := iff.2 lt
    have an1 := c2_am G₁ c.1 (s z0) c.2.1; rcases c2_onat an1 (ho₁ p hp V γ c) with ⟨u, hu, u0, uv⟩
    have al : AnalyticAt ℂ (fun z => L p γ 0 0 * L p γ z 1 - L p γ 0 1 * L p γ z 0) 0 :=
      (analyticAt_const.mul (an 1)).sub (analyticAt_const.mul (an 0))
    refine ENat.natCast_inj.1 (((em p hp).2 V γ c W _ o z0 s d hγ hφ fe).symm.trans
      (al.analyticOrderAt_eq_natCast.2 ⟨fun z => L p γ 0 0 * u z, analyticAt_const.mul hu,
          mul_ne_zero (fun h => hφ 0 z0 (by ext r; fin_cases r <;> assumption)) u0,
          (c2_dpm an1 hu lt.le uv).mono fun z hz => ?_⟩))
    have : L p γ z 1 = z ^ (ord₁ p - ord₀ p) * u z := by
      simpa [L, G, μ, Nat.min_eq_left lt.le] using hz
    rw [h1z, this]; simp [mul_left_comm]
private lemma c2_sep_lin {V0 V1 : Fin 4 → ℂ} {i : Fin 4} (hi : V0 i ≠ 0)
    (hnc : ¬ ∀ a b : Fin 4, V1 a * V0 b = V1 b * V0 a) :
    ∃ G : MvPolynomial (Fin 4) ℂ, G.IsHomogeneous 1 ∧ c2_ev V0 G = 0 ∧ c2_ev V1 G ≠ 0 := by
  have ⟨j, hj⟩ : ∃ j : Fin 4, V0 i * V1 j - V0 j * V1 i ≠ 0 := by
    by_contra h; refine hnc fun a b => mul_left_cancel₀ hi ?_
    have e : ∀ r : Fin 4, V0 i * V1 r = V0 r * V1 i := fun r =>
      sub_eq_zero.1 (Classical.not_not.1 fun t => h ⟨r, t⟩)
    linear_combination V0 b * e a - V0 a * e b
  have hm : ∀ (c : ℂ) (r : Fin 4), (MvPolynomial.C c * MvPolynomial.X r).IsHomogeneous 1 :=
    fun c r => zero_add 1 ▸
      (MvPolynomial.isHomogeneous_C _ c).mul (MvPolynomial.isHomogeneous_X ℂ r)
  refine ⟨MvPolynomial.C (V0 i) * MvPolynomial.X j - MvPolynomial.C (V0 j) * MvPolynomial.X i,
    (hm (V0 i) j).sub (hm (V0 j) i), ?_, ?_⟩
  · change (MvPolynomial.eval V0) _ = 0
    rw [map_sub, map_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      MvPolynomial.eval_C, MvPolynomial.eval_X, mul_comm, sub_self]
  · change (MvPolynomial.eval V1) _ ≠ 0
    rwa [map_sub, map_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      MvPolynomial.eval_C, MvPolynomial.eval_X]
private lemma c2_sep {C : Set (c2_P 4)} (hC : c2_sc4 C) :
    ∃ (V0 V1 : Fin 4 → ℂ) (k0 : V0 ≠ 0) (k1 : V1 ≠ 0) (i : Fin 4) (G : MvPolynomial (Fin 4) ℂ),
      projMk V0 k0 ∈ C ∧ projMk V1 k1 ∈ C ∧ V0 i ≠ 0 ∧ G.IsHomogeneous 1 ∧
        c2_ev V0 G = 0 ∧ c2_ev V1 G ≠ 0 := by
  rcases hC.2.1.nonempty with ⟨p₀, N0⟩
  rcases (c2_rs hC).exists_two_distinct p₀ N0 with ⟨p₁, hp₁, ne⟩
  rcases exists_rep p₀ with ⟨V0, k0, rfl⟩; rcases exists_rep p₁ with ⟨V1, k1, rfl⟩
  rcases Function.ne_iff.1 k0 with ⟨i, hi⟩
  rcases c2_sep_lin hi (fun h => ne ((c2_pw k1 k0).2 h)) with ⟨G, hG, h0, h1⟩
  exact ⟨V0, V1, k0, k1, i, G, N0, hp₁, hi, hG, h0, h1⟩
private lemma c2_ord0 {C : Set (c2_P 4)} (hC : c2_sc4 C)
    {G : MvPolynomial (Fin 4) ℂ} (hG : G.IsHomogeneous 1) {ord : c2_P 4 → ℕ}
    (ho : ∀ p ∈ C, ∀ V γ, c2_ic C p V γ →
      c2_ao (fun z => c2_ev (γ z) G) = ord p) {v : Fin 4 → ℂ} (hv : v ≠ 0) (hp : projMk v hv ∈ C) :
    ord (projMk v hv) = 0 ↔ c2_ev v G ≠ 0 := by
  rcases hC.2.2.2 _ hp with ⟨V, γ, c⟩; rcases c.2.2 with ⟨z0, hγ, Pg, -⟩
  rcases (c2_pe (hγ 0 z0) hv).1 Pg with ⟨a, a0, ae⟩
  simpa [c2_ao, ho _ hp V γ c, ae, c2_es hG, a0, c2_ev] using
    (c2_am G c.1 z0 c.2.1).analyticOrderAt_eq_zero
private lemma oneForm_deg_eq_two_genus_sub_two {C : Set (ComplexProj 4)} {g : ℕ}
    (hC : IsSmoothComplexProjectiveCurve C) (hg : HasCurveGenus C g)
    (η : RSMeroOneForm (compactRSOfSmoothCurve hC)) {F : Finset (ComplexProj 4)}
    (hF : (F : Set (ComplexProj 4)) = {p ∈ C | η.ord p ≠ 0}) :
    (∑ p ∈ F, η.ord p) = 2 * (g : ℤ) - 2 := by
  rcases hg.1 with ⟨f, m, m1, fh, ⟨e, he⟩, fib⟩
  rcases hg.2 f m e m1 ⟨fh, ⟨e, he⟩, fib⟩ he with ⟨R, hR, rh⟩; rcases c2_toRS hC fh he with ⟨fr, er⟩
  let df := oneFormOfMapToP1 _ fr er (fun q => fib q e he) hR
  rcases df.1.finite_divisor with ⟨Fd, hFd⟩; rw [c2_deg_eq η df.1 hF hFd, df.2 Fd hFd, rh]; ring
private lemma hasCurveGenus_of_oneForm_deg {C : Set (ComplexProj 4)} {g : ℕ}
    (hC : IsSmoothComplexProjectiveCurve C)
    (η : RSMeroOneForm (compactRSOfSmoothCurve hC)) {F : Finset (ComplexProj 4)}
    (hF : (F : Set (ComplexProj 4)) = {p ∈ C | η.ord p ≠ 0})
    (hdeg : (∑ p ∈ F, η.ord p) = 2 * (g : ℤ) - 2) :
    HasCurveGenus C g := by
  refine ⟨?_, fun f m e m1 ⟨fh, _, fib⟩ he => ?_⟩
  · rcases c2_sep hC with ⟨V0, V1, k0, k1, i, G₁, p₀, p₁, hi, hG₁, h0, h1⟩
    have hG₀ := MvPolynomial.isHomogeneous_X ℂ i
    rcases homog_poly_local_order hC hG₀ ⟨V0, k0, p₀, by simpa using hi⟩ with ⟨O0, ho₀⟩
    rcases homog_poly_local_order hC hG₁ ⟨V1, k1, p₁, h1⟩ with ⟨O1, ho₁⟩
    have := (c2_ord0 hC hG₀ ho₀ k0 p₀).2 (by simpa [c2_ev] using hi)
    have := mt (c2_ord0 hC hG₁ ho₁ k0 p₀).1 (Classical.not_not.2 h0)
    have := (c2_ord0 hC hG₁ ho₁ k1 p₁).2 h1
    rcases mapToP1_of_homog_pair hC hG₀ hG₁ ho₀ ho₁ ⟨_, p₀, _, p₁, by omega, by omega⟩
      with ⟨f, m, -, m1, hm, -⟩; exact ⟨f, m, m1, hm⟩
  · rcases c2_toRS hC fh he with ⟨fr, er⟩
    have pt : ∀ {v : Fin 2 → ℂ} (hv : v ≠ 0), ∃ p ∈ C, f p = projMk v hv := fun hv => by
      rcases fib (projMk _ hv) e he with ⟨F', hF', hs⟩
      rcases Finset.nonempty_iff_ne_empty.2 (fun h : F' = ∅ => by
        rw [h, Finset.sum_empty] at hs; omega) with ⟨p, hp⟩
      exact ⟨p, c2_mc hF' hp⟩
    rcases pt (c2_1c 0) with ⟨p₁, C1, f₁⟩; rcases pt c2_01 with ⟨p₂, C2, F2⟩
    rcases (c2_rs hC).nonconst_map_to_P1 fr ⟨p₁, C1, p₂, C2, fun h => by
      simpa using (c2_pw (c2_1c 0) c2_01).1 (f₁ ▸ F2 ▸ h) 0 1⟩ with ⟨-, y1, -, y2, -, R, hR⟩
    have hR' : (R : Set (c2_P 4)) = {p ∈ C | 1 < e p} := hR.trans <| Set.ext fun p =>
      and_congr_right fun hp => by
        rcases (c2_rs hC).chart_exists p hp with ⟨V, ι, a⟩
        rcases fr p hp V ι a with ⟨W, φ, o, z0, -, d, hφ, fe⟩
        rw [ENat.natCast_inj.1 (((er p hp).2 V ι a W φ o z0 d hφ fe).symm.trans
          ((y2 p hp).2 V ι a W φ o z0 d hφ fe))]
    let df := oneFormOfMapToP1 _ fr er (fun q => fib q e he) hR'
    rcases df.1.finite_divisor with ⟨Fd, hFd⟩
    have := (c2_deg_eq df.1 η hFd hF).symm.trans (df.2 Fd hFd); exact ⟨R, hR', by linarith⟩
private lemma c2_nfn {h : ℂ → ℂ} {n : ℕ} (hh : AnalyticAt ℂ h 0) (ho : c2_ao h = n) :
    IsMeroNFAt h n := by
  rw [c2_ao] at ho; convert isMeroNFAt_of_analytic hh (by simp [ho]); simp [analyticOrderNatAt, ho]
private lemma homog_poly_order_and_sum {C : Set (ComplexProj 4)} {d k : ℕ}
    (hC : IsSmoothComplexProjectiveCurve C) (hd : HasCurveDegree C d)
    {G : MvPolynomial (Fin 4) ℂ} (hGk : G.IsHomogeneous k)
    (hnz : ∃ (v : Fin 4 → ℂ) (hv : v ≠ 0), projMk v hv ∈ C ∧ MvPolynomial.eval v G ≠ 0) :
    ∃ (ord : ComplexProj 4 → ℕ) (F : Finset (ComplexProj 4)),
      (∀ p ∈ C, ∀ V γ, IsHolomorphicCurveChart C p V γ →
        analyticOrderAt (fun z => MvPolynomial.eval (γ z) G) 0 = (ord p : ℕ∞)) ∧
      (F : Set (ComplexProj 4)) = {p ∈ C | 0 < ord p} ∧
      (∑ p ∈ F, ord p) = k * d := by
  classical
  rcases homog_poly_local_order hC hGk hnz with ⟨ord, ho⟩
  rcases hd.1 with ⟨a, tr⟩; rcases hd.2 a tr with ⟨H, hH, cd⟩
  let L : (Fin 4 → ℂ) → ℂ := fun v => ∑ i, a i * v i
  have Ls : ∀ (c : ℂ) v, L (c • v) = c * L v := fun _ _ => by
    simp [L, Finset.mul_sum, mul_left_comm]
  have Lo : ∀ p ∈ C, ∀ V γ, c2_ic C p V γ →
      IsMeroNFAt (fun z => L (γ z)) ((if p ∈ H then 1 else 0 : ℕ) : ℤ) := fun p hp V γ c => by
    rcases c.2.2 with ⟨z0, hγ, Pg, -⟩; have an : AnalyticAt ℂ (fun z => L (γ z)) 0 :=
      Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (c2_ac c.1 z0 c.2.1 i)
    refine c2_nfn an ?_; by_cases h : p ∈ H
    · have pH := c2_mc hH h; have zL : L (γ 0) = 0 := pH.2 _ (hγ 0 z0) Pg; rw [if_pos h]
      have dL : HasDerivAt (fun z => L (γ z)) (∑ i, a i * deriv γ 0 i) 0 := HasDerivAt.fun_sum
        fun i _ => (hasDerivAt_coord (c.2.1.differentiableAt (c.1.mem_nhds z0)) i).const_mul _
      exact an.analyticOrderAt_eq_natCast.2 ⟨dslope (L ∘ γ) 0, analyticAt_iterDslope an 1,
        by rw [dslope_same]; exact dL.deriv.symm ▸ tr.2 p pH V γ c, .of_forall fun z => by
          simpa only [Function.comp_def, zL, sub_zero, pow_one] using
            (sub_smul_dslope (L ∘ γ) 0 z).symm⟩
    · rw [if_neg h]; exact an.analyticOrderAt_eq_zero.2 fun zL => h <| c2_ms hH
        ⟨hp, fun v hv vp =>
        let ⟨c, _, e⟩ := (c2_pe hv (hγ 0 z0)).1 (vp.trans Pg.symm)
        by change L v = 0; rw [e, Ls, zL, mul_zero]⟩
  let q : c2_P 4 → ℂ := Quotient.lift (fun v => c2_ev v.1 G / L v.1 ^ k) fun _ w ⟨c, hc⟩ => by
    have e : _ = (c : ℂ) • w.1 := hc.symm
    rw [e, c2_ev, c2_es hGk, Ls, mul_pow, mul_div_mul_left _ _ (pow_ne_zero k c.ne_zero)]
  let mo : c2_P 4 → ℤ := fun p => ord p - k * if p ∈ H then 1 else 0
  rcases ((c2_rs hC).mero_deg_zero_and_liouville q mo fun p hp => by
    rcases hC.2.2.2 p hp with ⟨V, γ, c⟩; rcases c.2.2 with ⟨z0, -⟩
    rcases c2_at (hC := hC) hp c with ⟨_, hI, at'⟩
    rcases isMeroNFAt_div (c2_nfn (c2_am G c.1 z0 c.2.1) (ho p hp V γ c))
      (isMeroNFAt_pow (Lo p hp V γ c) k) with ⟨u, hu, u0, uv⟩
    refine ⟨V, _, at', u, hu, u0, ?_⟩
    filter_upwards [c2_nw (c.1.mem_nhds z0), uv] with z hz zu
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at zu
    rw [Function.comp_apply, hI z hz]; exact zu).1 with ⟨M, hM, sm⟩
  let F := (M ∪ H).filter (0 < ord ·)
  have hF : (F : Set (c2_P 4)) = {p ∈ C | 0 < ord p} := Set.ext fun p => by
    simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_union]
    exact ⟨by rintro ⟨h | h, hp⟩; exacts [⟨(c2_mc hM h).1, hp⟩, ⟨(c2_mc hH h).1, hp⟩],
      fun ⟨pC, hp⟩ => ⟨if h : p ∈ H then .inr h
        else .inl (c2_ms hM ⟨pC, by simp [mo, h]; omega⟩), hp⟩⟩
  let S := M ∪ H ∪ F; have hS := c2_u3 hM hH hF
  have h0 := (c2_ssum c2_ul hS hM).symm.trans sm
  have h1 : (∑ p ∈ F, (ord p : ℤ)) = ∑ p ∈ S, (ord p : ℤ) := Finset.sum_subset
    Finset.subset_union_right fun p hp n => by
      simp [Nat.eq_zero_of_not_pos fun h => n (c2_ms hF ⟨hS p hp, h⟩)]
  have h2 : (∑ p ∈ S, if p ∈ H then (1 : ℤ) else 0) = d := by
    rw [← cd, ← Finset.sum_subset c2_ur
      fun _ _ h => if_neg h]; simp
  change (∑ p ∈ S, mo p) = 0 at h0
  simp only [mo, Finset.sum_sub_distrib, ← h1, ← Finset.mul_sum, h2] at h0
  exact ⟨ord, F, ho, hF, (Nat.cast_inj (R := ℤ)).1 (by push_cast; omega)⟩
private lemma curve_degree_pos {C : Set (ComplexProj 4)} {d : ℕ}
    (hC : IsSmoothComplexProjectiveCurve C) (hd : HasCurveDegree C d) : 1 ≤ d := by
  rcases c2_sep hC with ⟨V0, V1, k0, k1, -, G, p₀, p₁, -, hG, h0, h1⟩
  rcases homog_poly_order_and_sum hC hd hG ⟨V1, k1, p₁, h1⟩ with ⟨ord, F, ho, hF, hs⟩
  have hp := Nat.pos_of_ne_zero (mt (c2_ord0 hC hG ho k0 p₀).1 (Classical.not_not.2 h0))
  have := Finset.single_le_sum (f := ord) (fun _ _ => Nat.zero_le _) (c2_ms hF ⟨p₀, hp⟩); omega

private abbrev c3_N := @hasDerivAt_coord
private abbrev c3_1 := @Finset.mem_univ
private abbrev c3_D := @Pi.single_apply
private abbrev c3_E := @Fin.sum_univ_four
private abbrev c3_2 := @Matrix.cons_val_zero
private abbrev c3_U := @Matrix.cons_val_one
private abbrev c3_fe := @Filter.EventuallyEq.deriv_eq
private abbrev c3_F := @Finset.sum_congr
private abbrev c3_G := @mul_left_comm
private abbrev c3_3 := @homog_poly_order_and_sum
private abbrev c3_eh := @eval_smul_of_isHomogeneous
private abbrev c3_o := @Finset.mul_sum
private abbrev c3_y := @Finset.sum_add_distrib
private abbrev c3_H := @Nat.pos_of_ne_zero
private abbrev c3_V := @Finsupp.single_eq_of_ne
private abbrev c3_4 := @Filter.Eventually.mono
private abbrev c3_d := Fin 4 → ℂ
private abbrev c3_5 := Matrix (Fin 4) (Fin 4) ℂ
private abbrev c3_i (f : ℂ → ℂ) := AnalyticAt ℂ f 0
private abbrev c3_O := @analyticAt_mvPoly_comp
private abbrev c3_z := @finset_mem_of_coe
private abbrev c3_t := @finset_mem_of_set
private abbrev c3_r := @projMk_eq_iff
private abbrev c3_sh := @isHolomorphicCurveChart_shift
private abbrev c3_q := @nhdsWithin_le_nhds
private abbrev c3_6 := @analyticOrderAt_eq_top
private abbrev c3_P := @MvPolynomial.isHomogeneous_X
private abbrev c3_hC := @MvPolynomial.isHomogeneous_C
private abbrev c3_e (n : ℕ) := MvPolynomial (Fin n) ℂ
private noncomputable abbrev c3_b {n : ℕ} (v : Fin n → ℂ) : c3_e n →+* ℂ := MvPolynomial.eval v
private noncomputable abbrev c3_X {n : ℕ} : Fin n → c3_e n := MvPolynomial.X
private noncomputable abbrev c3_C {n : ℕ} : ℂ →+* c3_e n := MvPolynomial.C
private noncomputable abbrev c3_u {n : ℕ} (i : Fin n) := Finsupp.single i (1 : ℕ)
private noncomputable abbrev c3_f {n : ℕ} (i : Fin n) : Fin n → ℂ := Pi.single i 1
private abbrev c3_k := ComplexProj 4
private abbrev c3_l := IsHolomorphicCurveChart (n := 4)
private noncomputable abbrev c3_h := standardContactForm
private noncomputable abbrev c3_n (f : ℂ → ℂ) := analyticOrderAt f (0 : ℂ)
private noncomputable abbrev c3_s : Filter ℂ := nhds 0
private noncomputable abbrev c3_7 : Filter ℂ := nhdsWithin 0 {0}ᶜ
private abbrev c3_g {P : Prop} : ¬¬P → P := Classical.not_not.1
private noncomputable abbrev c3_a (a b : c3_d) : ℂ := ∑ i, a i * b i
private noncomputable abbrev c3_m (a : c3_d) : c3_e 4 := ∑ i, c3_C (a i) * c3_X i
private abbrev c3_Q (C : Set c3_k) (F : c3_e 4) : Prop := ∀ v, ∀ hv : v ≠ 0, projMk v hv ∈ C → c3_b
  v F = 0
private lemma c3_I {C : Set c3_k} {F : c3_e 4} (h : ¬ c3_Q C F) : ∃ v, ∃ hv : v ≠ 0, projMk v hv ∈ C
    ∧ c3_b v F ≠ 0 := by
  by_contra H; exact h fun v hv hc => c3_g fun hn => H ⟨v, hv, hc, hn⟩
private lemma c3_W {C : Set c3_k} {p : c3_k} {V : Set ℂ} {gm : ℂ → c3_d} (hc : c3_l C p V gm) {z :
    ℂ} (hz : z ∈ V) : DifferentiableAt ℂ gm z :=
  hc.2.1.differentiableAt (hc.1.mem_nhds hz)
private lemma c3_Y {C : Set c3_k} {p : c3_k} {V : Set ℂ} {gm : ℂ → c3_d} (hc : c3_l C p V gm) {z :
    ℂ} (hz : z ∈ V) (hg : gm z ≠ 0) : projMk (gm z) hg ∈ C := by
  rcases hc.2.2 with ⟨_, _, _, _, U, _, _, hr, _⟩
  exact (hr ▸ ⟨⟨z, hz⟩, rfl⟩ : projMk (gm z) hg ∈ C ∩ U).1
private lemma c3_pq {f g : ℂ → ℂ} (hf : c3_i f) (hg : c3_i g) (h : ∀ᶠ z in c3_7, f z = g z) : f 0 =
    g 0 :=
  tendsto_nhds_unique ((hf.continuousAt.tendsto.mono_left c3_q).congr' h)
    (hg.continuousAt.tendsto.mono_left c3_q)
private lemma c3_pv {f g : ℂ → ℂ} (hf : c3_i f) (hg : c3_i g) (h : ∀ᶠ z in c3_7, f z = g z) : f
    =ᶠ[c3_s] g := by
  have h0 := c3_pq hf hg h; rw [eventually_nhdsWithin_iff] at h
  exact h.mono fun z hz => if ez : z = 0 then ez ▸ h0 else hz ez
private lemma c3_en {f : ℂ → ℂ} (hf : c3_i f) (ht : c3_n f ≠ ⊤) : ∀ᶠ z in c3_7, f z ≠ 0 :=
  hf.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h => ht (c3_6.2 h)
private lemma c3_l2 {a b : ℂ} (hb : b ≠ 0) {x y : c3_d} (h : a • x + b • y = 0) : y = (-a / b) • x
    := funext fun k => by
  have hk := congr_fun h k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
  rw [div_mul_eq_mul_div, eq_div_iff hb]; linear_combination hk
private lemma c3_K {m : ℕ} (u : Fin m →₀ ℕ) : Finsupp.weight 1 u = ∑ i, u i := by
  rw [Finsupp.weight_apply, Finsupp.sum]; exact (Finset.sum_subset (Finset.subset_univ _)
    fun _ _ h => by simp [Finsupp.notMem_support_iff.1 h]).trans (by simp)
private lemma c3_hs {ι : Type*} {n k : ℕ} (s : Finset ι) (f : ι → c3_e n) (hf : ∀ i ∈ s, (f
    i).IsHomogeneous k) : (∑ i ∈ s, f i).IsHomogeneous k := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MvPolynomial.isHomogeneous_zero (Fin n) ℂ k
  | insert a s has ih =>
    rw [Finset.sum_insert has]; exact (hf a (Finset.mem_insert_self a s)).add (ih
      fun i hi => hf i (Finset.mem_insert_of_mem hi))
private lemma c3_lh (a : c3_d) : (c3_m a).IsHomogeneous 1 := c3_hs _ _ fun i _ => by
  simpa using (c3_hC (Fin 4) (a i)).mul (c3_P ℂ i)
private lemma c3_dh {V : Set ℂ} {gm : ℂ → c3_d} {z : ℂ} (hV : IsOpen V) (hz : z ∈ V) (hd :
    DifferentiableOn ℂ gm V) (x : c3_d) : HasDerivAt (fun w => c3_a x (gm w)) (c3_a x (deriv gm z))
    z :=
  HasDerivAt.fun_sum fun i _ => (c3_N (hd.differentiableAt (hV.mem_nhds hz)) i).const_mul (x i)
private lemma c3_hk (n : ℕ) :
    ∀ D, (∑ m ∈ Finset.range (D + 1), Nat.choose (m + n) n) = Nat.choose (D + (n + 1)) (n + 1)
  | 0 => by simp
  | D + 1 => by
    rw [Finset.sum_range_succ, c3_hk n D, show D + 1 + (n + 1) = D + (n + 1) + 1 by omega,
      Nat.choose_succ_succ, show D + 1 + n = D + (n + 1) by omega, add_comm]
private lemma c3_cm : ∀ n D, (monomsOfDeg (n + 1) D).card = Nat.choose (D + n) n
  | 0, D => by
    suffices monomsOfDeg 1 D = {Finsupp.single 0 D} by simp [this]
    ext u; rw [mem_monomsOfDeg, c3_K, Finset.mem_singleton]
    exact ⟨fun h => Finsupp.ext fun i => by rw [Subsingleton.elim i 0]; simpa using h,
      fun h => by simp [h]⟩
  | n + 1, D => by
    let fb (j : ℕ) := (monomsOfDeg (n + 2) D).filter fun u => u 0 = j
    have hu : monomsOfDeg (n + 2) D = (Finset.range (D + 1)).biUnion fb := Finset.ext fun u => by
      simp only [fb, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      refine ⟨fun h => ⟨u 0, ?_, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
      have hw := (mem_monomsOfDeg u).1 h; rw [c3_K, Fin.sum_univ_succ] at hw; omega
    have hdj : Set.PairwiseDisjoint (Finset.range (D + 1) : Set ℕ) fb := fun _ _ _ _ hn =>
      Finset.disjoint_left.2 fun _ a b => hn ((Finset.mem_filter.1 a).2.symm.trans
        (Finset.mem_filter.1 b).2)
    have hf : ∀ j ∈ Finset.range (D + 1), (fb j).card = Nat.choose (D - j + n) n := fun j hj => by
      have _ := Finset.mem_range.1 hj; rw [← c3_cm n (D - j)]
      refine Finset.card_bij (fun u _ => Finsupp.equivFunOnFinite.symm fun i => u i.succ) (fun u h
        => ?_) (fun u1 h1 u2 h2 e => Finsupp.ext fun i => Fin.cases ((Finset.mem_filter.1
          h1).2.trans (Finset.mem_filter.1 h2).2.symm) (fun k =>
          by simpa using congr_fun (congr_arg Finsupp.equivFunOnFinite e) k) i)
        (fun v hv => ⟨Finsupp.equivFunOnFinite.symm (Fin.cons j v), Finset.mem_filter.2 ⟨?_,
          by simp⟩, by ext; simp⟩)
      · have hw := c3_K u ▸ (mem_monomsOfDeg u).1 (Finset.mem_filter.1 h).1
        rw [Fin.sum_univ_succ, (Finset.mem_filter.1 h).2] at hw
        rw [mem_monomsOfDeg, c3_K]; simp; omega
      · have := c3_K v ▸ (mem_monomsOfDeg v).1 hv
        rw [mem_monomsOfDeg, c3_K, Fin.sum_univ_succ]; simp; omega
    rw [hu, Finset.card_biUnion hdj, c3_F rfl hf, ← c3_hk n D, ← Finset.sum_range_reflect (fun m =>
      Nat.choose (m + n) n) (D + 1)]
    exact c3_F rfl fun j _ => by rw [show D + 1 - 1 - j = D - j by omega]
private lemma c3_dl (a b : ℂ) {f g : ℂ → ℂ} (hf : c3_i f) (hg : c3_i g) : ∀ m, iterDslope m (a • f +
    b • g) =ᶠ[c3_s] a • iterDslope m f + b • iterDslope m g
  | 0 => .rfl
  | m + 1 => by
    have ih := c3_dl a b hf hg m
    refine c3_pv (analyticAt_iterDslope ((analyticAt_const.smul hf).add (analyticAt_const.smul hg))
      _) ((analyticAt_const.smul (analyticAt_iterDslope hf _)).add (analyticAt_const.smul
      (analyticAt_iterDslope hg _))) ?_
    filter_upwards [c3_q ih, self_mem_nhdsWithin] with z hz q9
    simp only [iterDslope, dslope_of_ne _ q9, slope_def_field, hz, ih.eq_of_nhds, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, sub_zero]; ring
private noncomputable def c3_L (k : ℕ) (a : monomsOfDeg 4 k → ℂ) : c3_e 4 := ∑ u : monomsOfDeg 4 k,
  MvPolynomial.monomial u.1 (a u)
private lemma c3_8 (k : ℕ) (a : monomsOfDeg 4 k → ℂ) : (c3_L k a).IsHomogeneous k := c3_hs _ _
  fun u _ => MvPolynomial.isHomogeneous_monomial _ (by
    rw [Finsupp.degree_eq_weight_one]; exact (mem_monomsOfDeg u.1).1 u.2)
private lemma c3_hz (k : ℕ) (a : monomsOfDeg 4 k → ℂ) : c3_L k a = 0 ↔ a = 0 := by
  refine ⟨fun h => funext fun u => ?_, fun h => by simp [c3_L, h]⟩
  have hc := congr_arg (MvPolynomial.coeff u.1) h
  simp only [c3_L, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    MvPolynomial.coeff_zero] at hc
  rwa [Finset.sum_eq_single u (fun _ _ e => if_neg fun q => e (Subtype.ext q)) (by simp), if_pos
    rfl] at hc
private lemma c3_c3 (k : ℕ) : 6 * Nat.choose (k + 3) 3 = (k + 3) * (k + 2) * (k + 1) := by
  induction k with
  | zero => norm_num
  | succ m ih =>
    have h2 : 2 * Nat.choose (m + 3) 2 = (m + 3) * (m + 2) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
    rw [show m + 1 + 3 = (m + 3) + 1 by omega, Nat.choose_succ_succ]
    linarith [show (m + 3 + 1) * (m + 1 + 2) * (m + 1 + 1) = (m + 3) * (m + 2) * (m + 1) + 3 * ((m +
      3) * (m + 2)) by ring]
private lemma c3_ms {C : Set c3_k} {g d : ℕ} (hC : IsSmoothComplexProjectiveCurve C) (hg :
    HasCurveGenus C g) (hd : HasCurveDegree C d) : ∃ s, HasMinSurfaceDegree C s ∧ (1 ≤ g → 2 ≤ s →
    Nat.choose (s + 2) 3 ≤ (s - 1) * d) := by
  classical
  have r1 := curve_degree_pos hC hd; rcases hC.2.1.nonempty with ⟨p0, q1⟩
  rcases hC.2.2.2 p0 q1 with ⟨V0, g0, q3⟩
  rcases q3.2.2 with ⟨t1, n8, -⟩
  let ef (k : ℕ) (a : monomsOfDeg 4 k → ℂ) (z : ℂ) := c3_b (g0 z) (c3_L k a)
  have r2 : ∀ k a, c3_i (ef k a) := fun _ _ => c3_O _ q3.1 t1 q3.2.1
  let jet (k : ℕ) : (monomsOfDeg 4 k → ℂ) →ₗ[ℂ] (Fin (k * d + 1) → ℂ) :=
    { toFun := fun a j => iterDslope j.1 (ef k a) 0
      map_add' := fun a b => funext fun j => by
        simpa [show ef k (a + b) = (1 : ℂ) • ef k a + (1 : ℂ) • ef k b by
          ext; simp [ef, c3_L, c3_y]] using (c3_dl 1 1 (r2 k a) (r2 k b) j.1).eq_of_nhds
      map_smul' := fun c a => funext fun j => by
        simpa [show ef k (c • a) = c • ef k a + (0 : ℂ) • ef k a by
          ext; simp [ef, c3_L, MvPolynomial.eval_monomial, c3_o, mul_assoc]] using
          (c3_dl c 0 (r2 k a) (r2 k a) j.1).eq_of_nhds }
  have nj : ∀ k, (∀ G : c3_e 4, G.IsHomogeneous k → c3_Q C G → G = 0) → Function.Injective (jet k)
      := fun k n3 => LinearMap.ker_eq_bot.1 <|
    (Submodule.eq_bot_iff _).2 fun a ha => c3_g fun f4 => by
      rcases c3_3 hC hd (c3_8 k a) (c3_I fun hv => mt (c3_hz k a).1 f4 (n3 _ (c3_8 k a) hv)) with
        ⟨o, F, ho, hF, hs⟩
      have hle : o p0 ≤ k * d := if hp : 0 < o p0 then hs ▸ Finset.single_le_sum (fun _ _ =>
        Nat.zero_le _) (c3_t hF ⟨q1, hp⟩) else
        by omega
      exact (iterDslope_order_spec (r2 k a) (ho p0 q1 V0 g0 q3)).2.1 (congr_fun ha ⟨o p0,
        Nat.lt_succ_of_le hle⟩)
  have jl : ∀ k, (∀ G : c3_e 4, G.IsHomogeneous k → c3_Q C G → G = 0) →
      Nat.choose (k + 3) 3 ≤ k * d + 1 := fun k n3 => by
    simpa [Module.finrank_fintype_fun_eq_card, c3_cm 3 k] using
      LinearMap.finrank_le_finrank_of_injective (nj k n3)
  let P (k : ℕ) := ∃ F : c3_e 4, F ≠ 0 ∧ F.IsHomogeneous k ∧ c3_Q C F
  have v4 : ∃ k, P k := ⟨3 * d + 1, c3_g fun n3 => by
    have := jl (3 * d + 1) fun G hG hv => c3_g fun h0 => n3 ⟨G, h0, hG, hv⟩
    nlinarith [c3_c3 (3 * d + 1)]⟩
  have hP0 : ¬ P 0 := fun ⟨F, r4, hFh, hv⟩ => r4 <| by
    have e : F = c3_C (F.coeff 0) := MvPolynomial.ext _ _ fun u => if hu : u = 0 then by simp [hu]
      else by
        rw [MvPolynomial.coeff_C, if_neg (Ne.symm hu)]; exact c3_g fun hn =>
        let ⟨i, hi⟩ := DFunLike.ne_iff.1 hu
        hi (Finset.sum_eq_zero_iff.1 (c3_K u ▸ hFh hn) i (c3_1 i))
    have e0 := hv _ (n8 0 t1) (c3_Y q3 t1 _); rw [e, MvPolynomial.eval_C] at e0
    rw [e, e0, map_zero]
  let s := Nat.find v4
  have p9 : HasMinSurfaceDegree C s := ⟨c3_H fun e => hP0 (e ▸ Nat.find_spec v4), Nat.find_spec v4,
    fun k hk G hG hv => c3_g fun h0 => Nat.find_min v4 hk ⟨G, h0, hG, hv⟩⟩
  refine ⟨s, p9, fun _ hs2 => ?_⟩
  let k := s - 1; have d7 : k < s := by omega
  have _ := jl k (p9.2.2 k d7); rw [show s + 2 = k + 3 by omega]
  change Nat.choose (k + 3) 3 ≤ k * d; by_contra hgt
  have sj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    simp [c3_cm 3 k, show Nat.choose (k + 3) 3 = k * d + 1 by omega])).1 (nj k (p9.2.2 k d7))
  let D := k * d; have _ : 1 ≤ D := Nat.mul_pos (by omega) r1
  have h1 : ∀ r ≤ D, ∃ (G : c3_e 4) (o : c3_k → ℕ) (F : Finset c3_k), G.IsHomogeneous k ∧ (∀ p ∈ C,
      ∀ V gm, c3_l C p V gm → c3_n (fun z => c3_b (gm z) G) = o p) ∧ (F : Set c3_k) = {p ∈ C
      | 0 < o p} ∧ (∑ p ∈ F, o p) = D ∧ o p0 = r := fun r hr => by
    rcases sj (c3_f ⟨r, Nat.lt_succ_of_le hr⟩) with ⟨a, ha⟩
    have m6 : c3_L k a ≠ 0 := fun h => one_ne_zero (α := ℂ) <| by
      simpa [(c3_hz k a).1 h] using (congr_fun ha ⟨r, Nat.lt_succ_of_le hr⟩).symm
    rcases c3_3 hC hd (c3_8 k a) (c3_I
      fun hv => m6 (p9.2.2 k d7 _ (c3_8 k a) hv)) with ⟨o, F, ho, hF, hs⟩
    refine ⟨_, o, F, c3_8 k a, ho, hF, hs, c3_g fun hnr => ?_⟩
    rcases iterDslope_order_spec (r2 k a) (ho p0 q1 V0 g0 q3) with ⟨d3, y1, -⟩
    have lD : o p0 ≤ D := if hp : 0 < o p0 then by
      rw [show D = _ from hs.symm]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (c3_t hF ⟨q1, hp⟩)
      else by omega
    rcases lt_or_gt_of_ne hnr with h | h
    · exact y1 ((congr_fun ha ⟨o p0, Nat.lt_succ_of_le lD⟩).trans (Pi.single_eq_of_ne
        (Fin.ne_of_val_ne h.ne) _))
    · have hv := congr_fun ha ⟨r, Nat.lt_succ_of_le hr⟩
      simp only [c3_f, Pi.single_eq_same] at hv; exact one_ne_zero (hv.symm.trans (d3 r h))
  rcases h1 (D - 1) (by omega) with ⟨G0, o0, -, m6, z8, -, -, ho0p⟩
  rcases h1 D le_rfl with ⟨G1, o1, F1, hG1, ho1, p3, x9, ho1p⟩
  have ot : ∀ p ∈ C, p ≠ p0 → o1 p = 0 := fun p hp y1 => c3_g fun hn => by
    have : o1 p + o1 p0 ≤ ∑ x ∈ F1, o1 x := (Finset.sum_pair y1 (f := o1)).symm.trans_le <|
      Finset.sum_le_sum_of_subset fun x hx => (Finset.mem_insert.1 hx).elim
        (fun e => e ▸ c3_t p3 ⟨hp, c3_H hn⟩) (fun e => Finset.mem_singleton.1 e ▸ c3_t p3 ⟨q1,
          by omega⟩)
    omega
  rcases (compactRSOfSmoothCurve hC).exists_two_distinct p0 q1 with ⟨p1, hp1, z6⟩
  have _ := ot p1 hp1 z6
  rcases mapToP1_of_homog_pair hC m6 hG1 z8 ho1 ⟨p0, q1, p1, hp1, by omega, by omega⟩ with ⟨f, m, e,
    hm1, mp, he, f9⟩
  have h10 : (![1, 0] : Fin 2 → ℂ) ≠ 0 := fun h =>
    one_ne_zero (α := ℂ) (by simpa using congr_fun h 0)
  rcases f9 h10 with ⟨m1, e7⟩; rcases mp.2.2 (projMk ![1, 0] h10) e he with ⟨Ff, m8, fs⟩
  have fe : Ff = {p0} := Finset.ext fun p => by
    rw [← Finset.mem_coe, m8, Finset.mem_singleton]
    exact ⟨fun ⟨hp, hfp⟩ => c3_g fun y1 => by
      have := (m1 p hp).1 hfp; have := ot p hp y1; omega,
      fun h => h ▸ ⟨q1, (m1 p0 q1).2 (by omega)⟩⟩
  rw [fe, Finset.sum_singleton, e7 p0 q1 (by omega)] at fs
  rcases hg.2 f m e hm1 mp he with ⟨R, hR, hRH⟩
  have hRe : R = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun p hp => by
    rcases c3_z hR hp with ⟨y3, _⟩; rcases mp.2.2 (f p) e he with ⟨Fp, hFp, ps⟩
    have := ps ▸ Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (c3_t hFp ⟨y3, rfl⟩)
    omega
  rw [hRe, Finset.sum_empty, show m = 1 by omega] at hRH; omega
private noncomputable def c3_J (z : c3_d) : c3_d := ![-z 1, z 0, -z 3, z 2]
private lemma c3_A (z w : c3_d) : c3_h z w = c3_a (c3_J z) w := by
  simp only [c3_h, standardContactForm, c3_J, c3_E, Fin.isValue, c3_2, c3_U, Matrix.cons_val]; ring
private lemma c3_v (z w : c3_d) : c3_h z w = -c3_h w z := by
  simp only [c3_h, standardContactForm]; ring
private lemma c3_Z (z : c3_d) : c3_h z z = 0 := by
  simp only [c3_h, standardContactForm]; ring
private lemma c3_Ji (z : c3_d) : c3_J (c3_J z) = -z := by ext i; fin_cases i <;> simp [c3_J]
private lemma c3_0 (c : ℂ) (z : c3_d) : c3_J (c • z) = c • c3_J z := by
  ext i; fin_cases i <;> simp [c3_J, mul_neg]
private lemma c3_R {z : c3_d} (hz : z ≠ 0) : c3_J z ≠ 0 := fun h => hz <| neg_eq_zero.1 <|
  by rw [← c3_Ji z, h]; ext i; fin_cases i <;> simp [c3_J]
private noncomputable def c3_w : Fin 4 → c3_e 4
  | 0 => -c3_X 1 | 1 => c3_X 0 | 2 => -c3_X 3 | 3 => c3_X 2
private lemma c3_9 (i : Fin 4) : (c3_w i).IsHomogeneous 1 := by
  fin_cases i; exacts [(c3_P ℂ _).neg, c3_P ℂ _, (c3_P ℂ _).neg, c3_P ℂ _]
private lemma c3_S (v : c3_d) (i : Fin 4) : c3_b v (c3_w i) = c3_J v i := by
  fin_cases i <;> simp [c3_w, c3_J]
private noncomputable def c3_c {n : ℕ} (i : Fin n) (F : c3_e n) : c3_e n := ∑ u ∈ F.support,
  MvPolynomial.monomial (u - c3_u i) ((u i : ℂ) * F.coeff u)
private lemma c3_M {n : ℕ} (i : Fin n) (F : c3_e n) (v : Fin n →₀ ℕ) : (c3_c i F).coeff v = ((v i +
    1 : ℕ) : ℂ) * F.coeff (v + c3_u i) := by
  simp only [c3_c, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single (v + c3_u i)]
  · simp [add_tsub_cancel_right]
  · intro u _ y1; split_ifs with h
    · refine if hu : u i = 0 then by simp [hu] else (y1 (Finsupp.ext fun j => ?_)).elim
      have hj := DFunLike.congr_fun h j; by_cases e : j = i
      · subst e; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same] at hj ⊢
        omega
      · simpa [c3_V e] using hj
    · rfl
  · intro h; simp [MvPolynomial.notMem_support_iff.1 h]
private lemma c3_pC {n : ℕ} (i : Fin n) (a : ℂ) : c3_c i (c3_C a : c3_e n) = 0 := by
  ext v; rw [c3_M, MvPolynomial.coeff_zero, MvPolynomial.coeff_C, if_neg
    fun h => by simpa using DFunLike.congr_fun h.symm i, mul_zero]
private lemma c3_pa {n : ℕ} (i : Fin n) (P Q : c3_e n) : c3_c i (P + Q) = c3_c i P + c3_c i Q :=
    by ext; simp [c3_M, mul_add]
private lemma c3_pb {n : ℕ} (i : Fin n) (P Q : c3_e n) : c3_c i (P - Q) = c3_c i P - c3_c i Q :=
    by ext; simp [c3_M, mul_sub]
private lemma c3_pl (a : c3_d) (i : Fin 4) : c3_c i (c3_m a) = c3_C (a i) := by
  ext v; simp only [c3_m, c3_M, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_X, c3_o]
  by_cases hv : v = 0
  · subst hv; simp [Finsupp.single_left_inj one_ne_zero]
  · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hv)]; refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg fun e => ?_, mul_zero, mul_zero]; by_cases h : j = i
    · subst h; exact hv (add_right_cancel (e.symm.trans (zero_add _).symm))
    · simpa [c3_V (Ne.symm h)] using DFunLike.congr_fun e i
private lemma c3_px {n : ℕ} (i j : Fin n) (P : c3_e n) : c3_c i (P * c3_X j) = c3_c i P * c3_X j +
    if j = i then P else 0 := by
  ext v; simp only [c3_M, c3_u, MvPolynomial.coeff_add, MvPolynomial.coeff_mul_X',
    Finsupp.mem_support_iff, ne_eq]
  by_cases h : j = i
  · subst h; simp only [Finsupp.add_apply, Finsupp.single_eq_same, add_eq_zero, one_ne_zero,
      and_false, not_false_eq_true, ↓reduceIte, add_tsub_cancel_right]
    by_cases hv : v j = 0
    · simp [hv]
    · rw [if_pos hv, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (c3_H hv)), Finsupp.tsub_apply,
        Finsupp.single_eq_same, show v j - 1 + 1 = v j by omega]; push_cast; ring
  · simp only [h, ↓reduceIte, MvPolynomial.coeff_zero, add_zero, Finsupp.add_apply, c3_V h]
    by_cases hv : v j = 0
    · simp [hv]
    · rw [if_pos hv, if_pos hv, Finsupp.tsub_apply, c3_V (Ne.symm h), tsub_zero,
        tsub_add_eq_add_tsub (Finsupp.single_le_iff.2 (c3_H hv))]
private lemma c3_pc {n : ℕ} (i j : Fin n) (F : c3_e n) : c3_c i (c3_c j F) = c3_c j (c3_c i F) := by
  ext u; simp only [c3_M, add_assoc, add_comm (c3_u j) (c3_u i)]; by_cases h : i = j
  · subst h; rfl
  · simp only [Finsupp.add_apply, c3_V h, c3_V (Ne.symm h), add_zero]; ring
private lemma c3_B {n s : ℕ} {F : c3_e n} (hF : F.IsHomogeneous s) (i : Fin n) : (c3_c i
    F).IsHomogeneous (s - 1) := fun v hv => by
  rw [c3_M] at hv; have hw := hF (right_ne_zero_of_mul hv)
  rw [map_add, show Finsupp.weight (1 : Fin n → ℕ) (c3_u i) = 1 by
    simp [c3_u, Finsupp.weight_apply]] at hw; omega
private lemma c3_ep {n s : ℕ} (hs : 1 ≤ s) {F : c3_e n} (hF : F.IsHomogeneous s) (r4 : F ≠ 0) : ∃ i,
    c3_c i F ≠ 0 := by
  have ⟨u, hu⟩ : ∃ u, F.coeff u ≠ 0 := by
    by_contra H; exact r4 (MvPolynomial.ext _ _ fun u => c3_g fun h => H ⟨u, h⟩)
  have ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra H; have hw := hF hu
    simp [show u = 0 from Finsupp.ext fun i => c3_g fun h => H ⟨i, h⟩] at hw; omega
  refine ⟨i, fun hp => mul_ne_zero (Nat.cast_ne_zero.2 hi) hu ?_⟩
  have hc := congr_arg (MvPolynomial.coeff (u - c3_u i)) hp
  rwa [c3_M, MvPolynomial.coeff_zero, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (c3_H hi)),
    Finsupp.tsub_apply, Finsupp.single_eq_same, show u i - 1 + 1 = u i by omega] at hc
private lemma c3_T {n : ℕ} (F : c3_e n) {g : ℂ → Fin n → ℂ} {z : ℂ} (hd : DifferentiableAt ℂ g z) :
    HasDerivAt (fun w => c3_b (g w) F) (∑ i, c3_b (g z) (c3_c i F) * deriv g z i) z := by
  induction F using MvPolynomial.induction_on with
  | C a => simpa [c3_pC] using hasDerivAt_const z a
  | add _ _ h1 h2 => simpa [c3_pa, add_mul, c3_y] using h1.fun_add h2
  | mul_X P j ih =>
    have h0 := ih.fun_mul (c3_N hd j)
    rw [show (∑ i, c3_b (g z) (c3_c i P) * deriv g z i) * g z j + c3_b (g z) P * deriv g z j = ∑ i,
      c3_b (g z) (c3_c i (P * c3_X j)) * deriv g z i by
        simp only [c3_px, map_add, map_mul, MvPolynomial.eval_X, apply_ite (c3_b (g z)), map_zero,
          add_mul, ite_mul, zero_mul, c3_y, Finset.sum_ite_eq, c3_1, ↓reduceIte, Finset.sum_mul]
        exact congr_arg (· + c3_b (g z) P * deriv g z j) (c3_F rfl fun _ _ => by ring)] at h0
    simpa only [map_mul, MvPolynomial.eval_X] using h0
private lemma c3_eu {n s : ℕ} {F : c3_e n} (hF : F.IsHomogeneous s) (v : Fin n → ℂ) : (∑ i, c3_b v
    (c3_c i F) * v i) = s * c3_b v F := by
  have hd : HasDerivAt (fun t : ℂ => t • v) v 1 := by
    simpa using (hasDerivAt_id (1 : ℂ)).smul_const v
  have h1 := c3_T F hd.differentiableAt; rw [hd.deriv, one_smul] at h1
  have h2 : HasDerivAt (fun t : ℂ => t ^ s * c3_b v F) (s * c3_b v F) 1 := by
    simpa using (hasDerivAt_pow s (1 : ℂ)).mul_const (c3_b v F)
  exact h1.unique ((funext fun t => c3_eh hF t v) ▸ h2)
private abbrev c3_Pr (v : c3_d) (F : c3_e 4) : Prop := ∀ i j, c3_b v (c3_c i F) * c3_J v j = c3_b v
  (c3_c j F) * c3_J v i
private abbrev c3_NP (C : Set c3_k) (F : c3_e 4) : Prop := ∃ v, ∃ hv : v ≠ 0, projMk v hv ∈ C ∧ ¬
  c3_Pr v F
private noncomputable def c3_j {m : ℕ} (r : Fin m → c3_d) : (c3_d) →ₗ[ℂ] (Fin m → ℂ) where
  toFun v i := c3_a (r i) v
  map_add' _ _ := by ext; simp [c3_a, mul_add, c3_y]
  map_smul' _ _ := by ext; simp [c3_a, c3_o, c3_G]
private lemma c3_kd {m : ℕ} {r : Fin m → c3_d} (hs : Function.Surjective (c3_j r)) : Module.finrank
    ℂ (LinearMap.ker (c3_j r)) = 4 - m := by
  have h := LinearMap.finrank_range_add_finrank_ker (c3_j r)
  rw [LinearMap.range_eq_top.2 hs, finrank_top] at h
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h; omega
private lemma c3_j2 {a b : c3_d} {i j : Fin 4} (hd : a i * b j - a j * b i ≠ 0) (y : Fin 2 → ℂ) : ∃
    v, c3_a a v = y 0 ∧ c3_a b v = y 1 := by
  refine ⟨((b j * y 0 - a j * y 1) / (a i * b j - a j * b i)) • c3_f i + ((-b i * y 0 + a i * y 1) /
    (a i * b j - a j * b i)) • c3_f j, ?_, ?_⟩ <;>
  · simp only [c3_a, c3_f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, c3_y, c3_D, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', c3_1, ↓reduceIte]
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hd]; ring
private lemma c3_k2 {a b : c3_d} (h : ∃ i j, a i * b j ≠ a j * b i) : Module.finrank ℂ
    (LinearMap.ker (c3_j ![a, b])) = 2 := by
  rcases h with ⟨i, j, d9⟩; exact c3_kd fun y =>
    let ⟨v, h0, h1⟩ := c3_j2 (sub_ne_zero.2 d9) y
    ⟨v, funext fun r => by fin_cases r <;> assumption⟩
private lemma c3_j3 {r : Fin 3 → c3_d} (b1 : LinearIndependent ℂ r) : Function.Surjective (c3_j r)
    := by
  rw [← LinearMap.range_eq_top]; by_contra y1
  rcases Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 y1) inferInstance with ⟨ph,
    z4, f3⟩
  refine z4 (LinearMap.ext fun u => ?_)
  have ht : ∑ i, ph (c3_f i) • r i = 0 := funext fun k => by
    have h0 : ph (c3_j r (c3_f k)) = 0 := (Submodule.eq_bot_iff _).1 f3 _ ⟨_, ⟨c3_f k, rfl⟩, rfl⟩
    rw [show c3_j r (c3_f k) = ∑ i, r i k • c3_f i by
      ext; simp [c3_j, c3_a, c3_f, c3_D], map_sum] at h0
    simpa [smul_eq_mul, mul_comm] using h0
  rw [show u = ∑ i, u i • c3_f i by ext; simp [c3_f, c3_D], map_sum]
  simp [Fintype.linearIndependent_iff.1 b1 _ ht]
private lemma c3_s2 {a b u1 u2 w : c3_d} (hi : ∃ i j, a i * b j ≠ a j * b i) (hu1 : u1 ≠ 0) (n1 : ¬
    ∃ c : ℂ, u2 = c • u1) (h1a : c3_a a u1 = 0) (h1b : c3_a b u1 = 0) (h2a : c3_a a u2 = 0) (h2b :
    c3_a b u2 = 0) (hwa : c3_a a w = 0) (hwb : c3_a b w = 0) : ∃ f0 h0 : ℂ, w = f0 • u2 + h0 • u1 :=
    by
  have mk : ∀ {x}, c3_a a x = 0 → c3_a b x = 0 → x ∈ LinearMap.ker (c3_j ![a, b]) :=
    fun ha hb => funext fun r => by fin_cases r <;> simp [c3_j, ha, hb]
  let bs : Fin 2 → LinearMap.ker (c3_j ![a, b]) := ![⟨u1, mk h1a h1b⟩, ⟨u2, mk h2a h2b⟩]
  have b1 : LinearIndependent ℂ bs := Fintype.linearIndependent_iff.2 fun c hc => by
    have hv : c 0 • u1 + c 1 • u2 = 0 := by simpa [bs, Fin.sum_univ_two] using congr_arg (·.1) hc
    have q6 : c 1 = 0 := c3_g fun hn => n1 ⟨_, c3_l2 hn hv⟩
    rw [q6, zero_smul, add_zero] at hv; have q3 := (smul_eq_zero.1 hv).resolve_right hu1
    intro r; fin_cases r <;> assumption
  have n2 : Submodule.span ℂ (Set.range bs) = ⊤ := Submodule.eq_top_of_finrank_eq
    ((finrank_span_eq_card b1).trans (by simp [c3_k2 hi]))
  rcases (Submodule.mem_span_range_iff_exists_fun ℂ).1 (n2 ▸ Submodule.mem_top : ⟨w, mk hwa hwb⟩ ∈
    _) with ⟨c, hc⟩
  exact ⟨c 1, c 0, by simpa [bs, Fin.sum_univ_two, add_comm] using (congr_arg Subtype.val hc).symm⟩
private lemma c3_of {el f k : ℂ → ℂ} {m : ℕ} (hm : 0 < m) (he : c3_i el) (hf : c3_i f) (hk : c3_i k)
    (e6 : f 0 ≠ 0) (ho : c3_n el = m) (z7 : ∀ᶠ z in c3_s, f z * deriv el z = k z * el z) : False :=
    by
  rcases he.analyticOrderAt_eq_natCast.1 ho with ⟨q, hq, p5, z1⟩
  have z1' : el =ᶠ[c3_s] fun z => z ^ m * q z := z1.mono fun _ e => by simpa using e
  have hp : ∀ᶠ z in c3_7, f z * (m * q z) = z * (k z * q z - f z * deriv q z) := by
    filter_upwards [self_mem_nhdsWithin, c3_q z7, c3_q z1'.eventually_nhds, c3_q
      hq.eventually_analyticAt] with z q9 hez hql hqz
    rw [hql.self_of_nhds, c3_fe hql, ((hasDerivAt_pow m z).fun_mul
      hqz.differentiableAt.hasDerivAt).deriv, show z ^ m = z ^ (m - 1) * z
      by rw [← pow_succ, show m - 1 + 1 = m by omega]] at hez
    exact mul_left_cancel₀ (pow_ne_zero (m - 1) q9) (by linear_combination hez)
  have h0 := c3_pq (hf.mul (analyticAt_const.mul hq)) (analyticAt_id.mul ((hk.mul hq).sub (hf.mul
    hq.deriv))) hp
  exact mul_ne_zero e6 (mul_ne_zero (Nat.cast_ne_zero.2 hm.ne') p5) (by simpa using h0)
private lemma c3_hd {C : Set c3_k} {g d s : ℕ} (hL : IsLegendrianCurve C) (hg : HasCurveGenus C g)
    (hd : HasCurveDegree C d) (hs : 1 ≤ s) {H : c3_e 4} (v5 : H.IsHomogeneous s) (f7 : c3_Q C H) (d0
    : c3_NP C H) : ∃ (o : c3_k → ℕ) (Ff : Finset c3_k), (Ff : Set c3_k) = {p ∈ C | 0 < o p} ∧ 2 * (g
    : ℤ) - 2 = ((s : ℤ) - 2) * d - ∑ p ∈ Ff, (o p : ℤ) ∧ ∀ p ∈ C, ∀ V gm, c3_l C p V gm → ∃ f h : ℂ
    → ℂ, c3_i f ∧ c3_i h ∧ c3_n f = o p ∧ ∀ᶠ z in c3_s, c3_J (fun i => c3_b (gm z) (c3_c i H)) = f z
    • deriv gm z + h z • gm z := by
  classical
  have hC := hL.1; let rs := compactRSOfSmoothCurve hC; let s2 : ℤ := (s : ℤ) - 2
  let gH (v : c3_d) (i : Fin 4) := c3_b v (c3_c i H); let W v := c3_J (gH v)
  have gs : ∀ c v, gH (c • v) = c ^ (s - 1) • gH v :=
    fun c v => funext fun i => c3_eh (c3_B v5 i) c v
  rcases d0 with ⟨v0, q5, q1, np⟩
  have ⟨i0, j0, ij⟩ : ∃ i j, gH v0 i * c3_J v0 j ≠ gH v0 j * c3_J v0 i := by
    by_contra K; exact np fun i j => c3_g fun h => K ⟨i, j, h⟩
  let v9 := c3_c i0 H * c3_w j0 - c3_c j0 H * c3_w i0
  have hPh : v9.IsHomogeneous s := by
    have e : s - 1 + 1 = s := by omega
    exact (e ▸ (c3_B v5 i0).mul (c3_9 j0)).sub (e ▸ (c3_B v5 j0).mul (c3_9 i0))
  rcases homog_poly_local_order hC hPh ⟨v0, q5, q1,
    by simpa [v9, c3_S] using sub_ne_zero.2 ij⟩ with ⟨oP, hoP⟩
  let wd (x y : c3_d) (q : Fin 4 × Fin 4) := x q.1 * y q.2 - x q.2 * y q.1
  have hwg : ∀ {x y : c3_d}, x ≠ 0 → (¬ ∃ c : ℂ, y = c • x) → ∃ q, wd y x q ≠ 0 :=
    fun {x y} hx hy => let ⟨b, hb⟩ := Function.ne_iff.1 hx; c3_g fun K => hy ⟨y b / x b, funext
      fun a => by change _ = y b / x b * x a; rw [div_mul_eq_mul_div, eq_div_iff hb]
                  linear_combination c3_g fun h => K ⟨(a, b), h⟩⟩
  have m3 : ∀ p ∈ C, ∀ V gm, c3_l C p V gm → ∃ f h : ℂ → ℂ, c3_i f ∧ c3_i h ∧ ∀ᶠ z in c3_s, W (gm z)
      = f z • deriv gm z + h z • gm z := by
    intro p hp V gm hc; rcases hc.2.2 with ⟨h0, q4, -, im, -⟩
    rcases hwg (q4 0 h0) (im 0 h0) with ⟨q, hab⟩; have v2 := analyticAt_coord hc.1 h0 hc.2.1
    have b5 : ∀ k, c3_i (deriv gm · k) := fun k => (v2 k).deriv.congr <| c3_4 (hc.1.mem_nhds h0)
      fun _ hz => (c3_N (c3_W hc hz) k).deriv
    have f5 : ∀ k, c3_i (fun z => W (gm z) k) := fun k => by
      have am i := c3_O (c3_c i H) hc.1 h0 hc.2.1
      fin_cases k; exacts [(am 1).neg, am 0, (am 3).neg, am 2]
    have wa : ∀ {x y : ℂ → c3_d}, (∀ k, c3_i (x · k)) → (∀ k, c3_i (y · k)) → c3_i (fun z => wd (x
        z) (y z) q) := fun hx hy =>
      ((hx q.1).mul (hy q.2)).sub ((hx q.2).mul (hy q.1))
    let dn z := wd (deriv gm z) (gm z) q; have e8 : c3_i dn := wa b5 v2
    let f z := wd (W (gm z)) (gm z) q / dn z; let h z := wd (deriv gm z) (W (gm z)) q / dn z
    have y9 : c3_i f := (wa f5 v2).div e8 hab; have hha : c3_i h := (wa b5 f5).div e8 hab
    have hHe : ∀ z ∈ V, c3_b (gm z) H = 0 := fun z hz => f7 _ (q4 z hz) (c3_Y hc hz _)
    have hp : ∀ᶠ z in c3_7, W (gm z) = f z • deriv gm z + h z • gm z := by
      filter_upwards [c3_en (c3_O v9 hc.1 h0 hc.2.1) (by
        rw [c3_n, hoP p hp V gm hc]; exact ENat.natCast_ne_top _),
        c3_q (hc.1.mem_nhds h0), c3_q (e8.continuousAt.eventually_ne hab)] with z hPz hz k5
      have heu : c3_a (gH (gm z)) (gm z) = 0 := by
        rw [c3_a, c3_eu v5 (gm z), hHe z hz, mul_zero]
      have hdH : c3_a (gH (gm z)) (deriv gm z) = 0 := (c3_T H (c3_W hc hz)).unique
        ((hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq (c3_4 (hc.1.mem_nhds hz)
          fun _ => hHe _))
      have hlg : c3_a (c3_J (gm z)) (deriv gm z) = 0 := by
        rw [← c3_A]; rcases c3_sh hc hz with ⟨hgz, r8⟩
        simpa [deriv_comp_const_add] using hL.2 _ (c3_Y hc hz hgz) _ _ r8
      have hW2 : c3_a (c3_J (gm z)) (W (gm z)) = 0 := by
        rw [← heu]; simp [c3_a, W, c3_J, c3_E]; ring
      rcases c3_s2 ⟨i0, j0, sub_ne_zero.1 (by simpa [v9, c3_S, gH] using hPz)⟩ (q4 z hz) (im z hz)
        heu (c3_A _ _ ▸ c3_Z _) hdH hlg (by simpa [W, c3_A, c3_a, mul_comm] using c3_Z (gH (gm z)))
        hW2 with ⟨f0, h0', e⟩
      rw [show f z = f0 from (div_eq_iff k5).2 (by simp [wd, e, dn]; ring), show h z = h0' from
        (div_eq_iff k5).2 (by simp [wd, e, dn]; ring), e]
    exact ⟨f, h, y9, hha, (Filter.eventually_all.2 fun k => c3_pv (f5 k) ((y9.mul (b5 k)).add
      (hha.mul (v2 k))) (hp.mono
      fun _ e => by simpa using congr_fun e k)).mono fun _ => funext⟩
  let fc (gm : ℂ → c3_d) z := let q := Classical.epsilon (wd (deriv gm z) (gm z) · ≠ 0)
    wd (W (gm z)) (gm z) q / wd (deriv gm z) (gm z) q
  have n9 : ∀ {p V gm}, c3_l C p V gm → ∀ {f h : ℂ → ℂ}, (∀ᶠ z in c3_s, W (gm z) = f z • deriv gm z
      + h z • gm z) → fc gm =ᶠ[c3_s] f := by
    intro _ V gm hc _ _ hd; rcases hc.2.2 with ⟨h0, q4, -, im, -⟩
    filter_upwards [hc.1.mem_nhds h0, hd] with z hz e
    dsimp only [fc]; rw [div_eq_iff (Classical.epsilon_spec (hwg (q4 z hz) (im z hz))), e]
    simp [wd]; ring
  have y9 : ∀ p ∈ C, ∀ V gm, c3_l C p V gm → c3_i (fc gm) := fun p hp V gm hc =>
    let ⟨_, _, hf, _, e⟩ := m3 p hp V gm hc; hf.congr (n9 hc e).symm
  have e5 : ∀ (gm : ℂ → c3_d) z0 w, fc (fun y => gm (z0 + y)) w = fc gm (z0 + w) :=
    fun _ _ _ => by simp only [fc, deriv_comp_const_add]
  have e4 : ∀ p ∈ C, ∀ {V1 g1 V2 g2}, c3_l C p V1 g1 → c3_l C p V2 g2 → ∀ {Wt t} (b8 : Wt ⊆ V1),
      IsOpen Wt → (0 : ℂ) ∈ Wt → DifferentiableOn ℂ t Wt → t 0 = 0 → (n7 : ∀ z ∈ V1, g1 z ≠ 0) → (n6
        : ∀ w ∈ V2, g2 w ≠ 0) → (∀ z, ∀ hz : z ∈ Wt, ∃ ht : t z ∈ V2, projMk (g1 z) (n7 z (b8 hz)) =
          projMk (g2 (t z)) (n6 (t z) ht)) →
        ∃ sc : ℂ → ℂ, c3_i sc ∧ sc 0 ≠ 0 ∧ (∀ᶠ z in c3_s, g1 z = sc z • g2 (t z)) ∧ ∀ᶠ z in c3_s, fc
          g1 z * deriv t z = sc z ^ s2 * fc g2 (t z) := by
    intro p hp V1 g1 V2 g2 q6 q8 Wt t b8 r3 y4 k1 y7 n7 n6 hm
    have y6 := k1.analyticAt (r3.mem_nhds y4); rcases q8.2.2 with ⟨h02, -, -, m2, -⟩
    rcases Function.ne_iff.1 (n6 0 h02) with ⟨j, hj⟩; have hj' : g2 (t 0) j ≠ 0 := y7.symm ▸ hj
    have n5 := (y7 ▸ analyticAt_coord q8.1 h02 q8.2.1 j).comp y6
    let sc z := g1 z j / g2 (t z) j
    have sa : c3_i sc := (analyticAt_coord q6.1 (b8 y4) q6.2.1 j).div n5 hj'
    have y8 : ∀ᶠ z in c3_s, g1 z = sc z • g2 (t z) := by
      filter_upwards [r3.mem_nhds y4, n5.continuousAt.eventually_ne hj'] with z hz z9
      rcases hm z hz with ⟨_, hze⟩; rcases (c3_r _ _).1 hze with ⟨c, -, e⟩
      rwa [show sc z = c by simp [sc, e, mul_div_cancel_right₀ _ (show g2 (t z) j ≠ 0 from z9)]]
    have q7 : sc 0 ≠ 0 := fun h => n7 0 (b8 y4) (by simp [y8.self_of_nhds, h])
    rcases m3 p hp V1 g1 q6 with ⟨f1, h1, -, -, r1⟩
    rcases m3 p hp V2 g2 q8 with ⟨f2, h2, -, -, hd2⟩; refine ⟨sc, sa, q7, y8, ?_⟩
    filter_upwards [n9 q6 r1, y6.continuousAt.tendsto.eventually (by rw [y7]; exact n9 q8 hd2),
      r1, y6.continuousAt.tendsto.eventually (by rw [y7]; exact hd2), y8.eventually_nhds,
      sa.eventually_analyticAt, sa.continuousAt.eventually_ne q7, y6.eventually_analyticAt,
      r3.mem_nhds y4] with z hf1 hf2 e1 e2 e3 sz sn htz hzW
    rcases hm z hzW with ⟨htV, -⟩
    have hdg : deriv g1 z = deriv sc z • g2 (t z) + (sc z * deriv t z) • deriv g2 (t z) := funext
      fun k => by
        have hm' : HasDerivAt (fun w => sc w * g2 (t w) k) _ z :=
          sz.differentiableAt.hasDerivAt.fun_mul ((c3_N (c3_W q8 htV) k).comp z
            htz.differentiableAt.hasDerivAt)
        rw [← (c3_N (c3_W q6 (b8 hzW)) k).deriv, c3_fe (e3.mono
          fun _ hw => by simpa using congr_fun hw k), hm'.deriv]; simp; ring
    have q : (f1 z * deriv sc z + h1 z * sc z - sc z ^ (s - 1) * h2 (t z)) • g2 (t z) + (f1 z * (sc
        z * deriv t z) - sc z ^ (s - 1) * f2 (t z)) • deriv g2 (t z) = 0 := by
      have q2 : W (g1 z) = sc z ^ (s - 1) • W (g2 (t z)) := by
        rw [e3.self_of_nhds]; simp [W, gs, c3_0]
      rw [q2, e2, hdg, e3.self_of_nhds] at e1
      ext k; have hk := congr_fun e1 k; simp at hk ⊢; linear_combination -hk
    have ec : f1 z * (sc z * deriv t z) = sc z ^ (s - 1) * f2 (t z) := c3_g
      fun hn => m2 (t z) htV ⟨_, c3_l2 (sub_ne_zero.2 hn) q⟩
    rw [hf1, hf2]; refine mul_left_cancel₀ sn ?_
    rw [show sc z * (f1 z * deriv t z) = f1 z * (sc z * deriv t z) by ring, ec, ← mul_assoc,
      ← zpow_one_add₀ sn, show 1 + s2 = ((s - 1 : ℕ) : ℤ) by omega, zpow_natCast]
  have k4 : ∀ p ∈ C, ∀ {V1 g1 V2 g2}, c3_l C p V1 g1 → c3_l C p V2 g2 → c3_n (fc g1) = c3_n (fc g2)
      := fun p hp {V1 g1 V2 g2} q6 q8 => by
    rcases isHolomorphicCurveChart_transition q6 q8 with ⟨Wt, t, n7, n6, b8, r3, y4, k1, y7, ht',
      hm⟩
    have y6 := k1.analyticAt (r3.mem_nhds y4)
    rcases e4 p hp q6 q8 b8 r3 y4 k1 y7 n7 n6 hm with ⟨sc, sa, q7, -, he⟩
    have hzp := analyticAt_zpow_of_ne sa q7 s2
    have e : analyticOrderAt (fc g1 * deriv t) 0 = analyticOrderAt ((fun z => sc z ^ s2) * (fc g2 ∘
      t)) 0 := analyticOrderAt_congr he
    rwa [analyticOrderAt_mul (y9 p hp _ _ q6) y6.deriv, y6.deriv.analyticOrderAt_eq_zero.2 ht',
      add_zero, analyticOrderAt_mul hzp ((show AnalyticAt ℂ _ (t 0) by
        rw [y7]; exact y9 p hp _ _ q8).comp y6),
      hzp.analyticOrderAt_eq_zero.2 (zpow_ne_zero _ q7), zero_add, analyticOrderAt_comp_bihol (y9 p
      hp _ _ q8) y6 y7 ht'] at e
  have ft : ∀ p ∈ C, ∀ V gm, c3_l C p V gm → c3_n (fc gm) ≠ ⊤ := by
    by_contra hex; let Si := {p ∈ C | ∀ V gm, c3_l C p V gm → c3_n (fc gm) = ⊤}
    have v3 : Si = C := rs.eq_of_locally_const (fun _ h => h.1) (c3_g fun he => hex
      fun p hp V gm hc ht => he ⟨p, hp,
        fun _ _ hc' => (k4 p hp hc' hc).trans ht⟩) fun p hp => by
      rcases hC.2.2.2 p hp with ⟨V, gm, hc⟩; rcases hc.2.2 with ⟨h0, q4, -⟩
      let io := projChartMap V gm p
      have hat : rs.atlas p V io := ⟨hp, gm, hc, q4, fun z hz => dif_pos ⟨hz, q4 z hz⟩⟩
      have hsh : ∀ {z} (hz : z ∈ V), c3_l C (io z) {w | z + w ∈ V} (fun w => gm (z + w)) :=
        fun {z} hz => by
          rcases c3_sh hc hz with ⟨_, r8⟩; rwa [show io z = _ from dif_pos ⟨hz, q4 z hz⟩]
      by_cases y0 : p ∈ Si
      · rcases eventually_nhds_iff.1 (Filter.Eventually.and (hc.1.mem_nhds h0)
          (c3_6.1 (y0.2 V gm hc))) with ⟨U, hU, k2, t0⟩
        refine ⟨V, io, hat, U, k2, t0, fun x h => (hU x h).1, Or.inl fun z hz =>
          ⟨(rs.chart_spec hp hat).mapsTo z (hU z hz).1, fun _ _ hc' =>
            (k4 _ ((rs.chart_spec hp hat).mapsTo z (hU z hz).1) hc' (hsh (hU z hz).1)).trans
              (c3_6.2 ?_)⟩⟩
        filter_upwards [(continuousAt_const.add continuousAt_id).tendsto (by
          simpa using k2.mem_nhds hz)] with w hw
        exact (e5 gm z w).trans (hU _ hw).2
      · have hi := c3_en (y9 p hp V gm hc) fun ht => y0 ⟨hp,
          fun _ _ hc' => (k4 p hp hc' hc).trans ht⟩
        rcases eventually_nhds_iff.1 (Filter.Eventually.and (hc.1.mem_nhds h0)
          (eventually_nhdsWithin_iff.1 hi)) with ⟨U, hU, k2, t0⟩
        exact ⟨V, io, hat, U, k2, t0, fun x h => (hU x h).1, Or.inr fun z hz hzS =>
          if ez : z = 0 then y0 (by rwa [← (rs.chart_spec hp hat).map_zero, ← ez]) else
            (hU z hz).2 ez (by simpa [e5] using
              Filter.Eventually.self_of_nhds (c3_6.1 (hzS.2 _ _ (hsh (hU z hz).1))))⟩
    rcases hC.2.2.2 _ q1 with ⟨V0, g0, q3⟩; rcases m3 _ q1 V0 g0 q3 with ⟨f0, h0, -, -, m4⟩
    have hw0 := m4.self_of_nhds
    have h0g : ∀ᶠ z in nhds 0, fc g0 z = 0 := c3_6.1 ((v3.symm ▸ q1 : _ ∈ Si).2 V0 g0 q3)
    have hf0 : f0 0 = 0 := (n9 q3 m4).eq_of_nhds.symm.trans h0g.self_of_nhds
    rw [hf0, zero_smul, zero_add] at hw0
    rcases q3.2.2 with ⟨v8, q4, r6, -⟩; rcases (c3_r (q4 0 v8) q5).1 r6 with ⟨c, q3', hce⟩
    have hJ := congr_arg c3_J hw0; rw [c3_Ji, c3_0, hce, gs, c3_0] at hJ
    have hci : ∀ k, gH v0 k = (-h0 0 * c / c ^ (s - 1)) * c3_J v0 k := fun k => by
      have hk := congr_fun hJ k; simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hk
      rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero (s - 1) q3')]; linear_combination -hk
    exact ij (by rw [hci i0, hci j0]; ring)
  choose o ho using fun p : c3_k => if hp : p ∈ C then
    let ⟨V1, g1, q6⟩ := hC.2.2.2 p hp
    (⟨analyticOrderNatAt (fc g1) 0, fun _ _ _ hc => (k4 p hp hc q6).trans
      (Nat.cast_analyticOrderNatAt (ft p hp V1 g1 q6)).symm⟩ : ∃ n : ℕ, p ∈ C → ∀ V gm, c3_l C p V
      gm → c3_n (fc gm) = n)
    else ⟨0, fun h => (hp h).elim⟩
  rcases hd.1 with ⟨a, ar⟩; rcases hd.2 a ar with ⟨FH, k7, Fc⟩
  have f6 : ∀ (c : ℂ) v, c3_a a (c • v) = c * c3_a a v :=
    fun _ _ => by simp [c3_a, c3_o, c3_G]
  have Ln : ∀ p ∈ C, ∀ V gm, c3_l C p V gm → IsMeroNFAt (fun z => c3_a a (gm z)) (if p ∈ FH then 1
      else 0) := by
    intro p hp V gm hc; rcases hc.2.2 with ⟨h0, q4, r6, -⟩
    have hLa : c3_i (fun z => c3_a a (gm z)) := Finset.analyticAt_fun_sum _ fun i _ =>
      analyticAt_const.mul (analyticAt_coord hc.1 h0 hc.2.1 i)
    by_cases p8 : p ∈ FH
    · rw [if_pos p8]; have p7 := c3_z k7 p8
      refine ⟨dslope (fun z => c3_a a (gm z)) 0, analyticAt_iterDslope hLa 1, ?_, .of_forall
        fun z => by
          simpa [p7.2 _ (q4 0 h0) r6] using (sub_smul_dslope (fun w => c3_a a (gm w)) 0 z).symm⟩
      rw [dslope_same, (c3_dh hc.1 h0 hc.2.1 a).deriv]; exact ar.2 p p7 V gm hc
    · rw [if_neg p8]; refine ⟨_, hLa, fun hz => p8 (c3_t k7 ⟨hp, fun v hv e => ?_⟩), .of_forall
        fun _ => by simp⟩
      rcases (c3_r hv (q4 0 h0)).1 (e.trans r6.symm) with ⟨c, -, rfl⟩
      change c3_a a _ = 0; rw [f6, hz, mul_zero]
  let mc (gm : ℂ → c3_d) z := c3_a a (gm z) ^ s2 / fc gm z
  let x0 := {t : Set ℂ × (ℂ → c3_k) // ∃ p ∈ C, rs.atlas p t.1 t.2}
  choose _ hpd ad using fun t : x0 => t.2
  choose _ gd hcd hgd id0 using fun t : x0 => ad t
  have n4 : ∀ {p V io} (hp : p ∈ C) (hat : rs.atlas p V io), c3_l C p V (gd ⟨(V, io), p, hp, hat⟩)
      := fun {p V io} hp hat => by
    let t : x0 := ⟨(V, io), p, hp, hat⟩; change c3_l C p V (gd t)
    rw [← (rs.chart_spec hp hat).map_zero,
      show io 0 = _ from (rs.chart_spec (hpd t) (ad t)).map_zero]; exact hcd t
  let eo (p : c3_k) : ℤ := s2 * (if p ∈ FH then 1 else 0) - o p
  let et : RSMeroOneForm rs :=
    { coeff := fun V io z => if h : ∃ p ∈ C, rs.atlas p V io then mc (gd ⟨(V, io), h⟩) z else 0
      ord := eo
      nf := fun p hp V io hat => by
        have hx : ∃ q ∈ C, rs.atlas q V io := ⟨p, hp, hat⟩; have r7 := n4 hp hat
        rcases Ln p hp V _ r7 with ⟨uL, huL, L0, vL⟩
        have hfn := isMeroNFAt_of_analytic (y9 p hp V _ r7) (ft p hp V _ r7)
        have ho' : analyticOrderAt (fc (gd ⟨(V, io), hx⟩)) 0 = o p := ho p hp V _ r7
        rw [show analyticOrderNatAt (fc (gd ⟨(V, io), hx⟩)) 0 = o p by
          rw [analyticOrderNatAt, ho', ENat.toNat_natCast]] at hfn
        have hLn : IsMeroNFAt (fun z => c3_a a (gd ⟨(V, io), hx⟩ z) ^ s2)
            (s2 * if p ∈ FH then 1 else 0) :=
          ⟨_, analyticAt_zpow_of_ne huL L0 s2, zpow_ne_zero s2 L0, vL.mono fun _ hz => by
            dsimp only at hz ⊢; rw [hz, mul_zpow, ← zpow_mul, mul_comm _ s2]⟩
        rcases isMeroNFAt_div hLn hfn with ⟨u, hu, x6, p4⟩
        exact ⟨u, hu, x6, p4.mono fun _ hz => (dif_pos hx).trans hz⟩
      change := fun {p V1 io1 V2 io2} hp a1 a2 {Wt t} r3 y4 k1 hte => by
        let d1 : x0 := ⟨(V1, io1), p, hp, a1⟩; let d2 : x0 := ⟨(V2, io2), p, hp, a2⟩
        have c1 := n4 hp a1; have c2 := n4 hp a2
        rcases isHolomorphicCurveChart_transition c1 c2 with ⟨Ws, sg, _, _, wV, oW, s1, sd, s0, sg',
          sm⟩
        have hts : t =ᶠ[c3_s] sg := by
          filter_upwards [r3.mem_nhds y4, oW.mem_nhds s1] with z zt zs
          rcases sm z zs with ⟨sV, pe⟩; have q := (hte z zt).2
          rw [show io1 z = _ from id0 d1 z (wV zs), pe,
            ← show io2 (sg z) = _ from id0 d2 _ sV] at q
          exact ((rs.chart_spec hp a2).injOn sV (hte z zt).1 q).symm
        have ht' : deriv t 0 ≠ 0 := (c3_fe hts).symm ▸ sg'
        rcases e4 p hp c1 c2 wV oW s1 sd s0 _ _ sm with ⟨sc, -, -, ge, se⟩
        filter_upwards [c3_en (y9 p hp V1 _ c1) (ft p hp V1 _ c1), c3_q hts.eventually_nhds, c3_q
          ge, c3_q se, c3_q ((k1.analyticAt (r3.mem_nhds y4)).deriv.continuousAt.eventually_ne ht')]
            with z fn tz gz sz tn
        rw [dif_pos d1.2, dif_pos d2.2]; dsimp only [mc]
        rw [c3_fe tz] at tn ⊢; rw [tz.self_of_nhds]
        rw [gz, f6, mul_zpow, ← mul_div_right_comm, div_eq_div_iff fn (right_ne_zero_of_mul (sz ▸
          mul_ne_zero fn tn))]
        linear_combination c3_a a (gd d2 (sg z)) ^ s2 * sz.symm
      shift := fun {p V io} hp hat => by
        have hx : ∃ q ∈ C, rs.atlas q V io := ⟨p, hp, hat⟩; have r7 := n4 hp hat
        filter_upwards [r7.1.mem_nhds (rs.chart_spec hp hat).zero_mem] with z0 q9
        have az := rs.chart_shift hp hat z0 q9; have hzC := (rs.chart_spec hp hat).mapsTo z0 q9
        let d0 : x0 := ⟨(V, io), hx⟩
        have hxz : ∃ q ∈ C, rs.atlas q _ _ := ⟨io z0, hzC, az⟩
        let dz : x0 := ⟨({w | z0 + w ∈ V}, fun w => io (z0 + w)), hxz⟩
        rcases c3_sh r7 q9 with ⟨_, r8⟩; rw [← show io z0 = _ from id0 d0 z0 q9] at r8
        rcases e4 (io z0) hzC (n4 hzC az) r8 (t := fun w => w) Set.Subset.rfl
          (r7.1.preimage (continuous_const.add continuous_id)) (by simpa using q9)
          (fun _ _ => differentiableAt_id.differentiableWithinAt) rfl (hgd dz)
          (fun _ hw => hgd d0 _ hw) (fun w hw => ⟨hw, by
            rw [← id0 dz w hw, ← id0 d0 (z0 + w) hw]⟩) with ⟨sc, sa, q7, y8, se⟩
        filter_upwards [c3_q y8, c3_q se, c3_q (sa.continuousAt.eventually_ne q7)] with w hgw sw sn
        rw [deriv_id'', mul_one, e5] at sw; rw [dif_pos hxz, dif_pos hx]; dsimp only [mc]
        rw [hgw, f6, mul_zpow, sw, mul_div_mul_left _ _ (zpow_ne_zero _ sn)] }
  rcases et.finite_divisor with ⟨Fe, v6⟩
  have r0 := oneForm_deg_eq_two_genus_sub_two hC hg et v6
  let S := Fe ∪ FH; let Ff := S.filter fun p => 0 < o p
  have v3 : ∀ p ∈ S, p ∈ C := fun p hp => (Finset.mem_union.1 hp).elim (fun h => (c3_z v6 h).1) (fun
    h => (c3_z k7 h).1)
  have m8 : (Ff : Set c3_k) = {p ∈ C | 0 < o p} := Set.ext fun p => by
    simp only [Ff, Finset.mem_coe, Finset.mem_filter]
    exact ⟨fun ⟨h, hp⟩ => ⟨v3 p h, hp⟩, fun ⟨y3, hp⟩ => ⟨Finset.mem_union.2 <| if h : p ∈ FH then
      Or.inr h else Or.inl (c3_t v6 ⟨y3,
        by change eo p ≠ 0; simp [eo, h]; omega⟩), hp⟩⟩
  rw [Finset.sum_subset Finset.subset_union_left fun p y0 h1 => c3_g
    fun hn => h1 (c3_t v6 ⟨v3 p y0, hn⟩)] at r0
  have hsH : (∑ p ∈ S, s2 * if p ∈ FH then 1 else 0) = s2 * d := by
    rw [← c3_o, ← Finset.sum_subset Finset.subset_union_right fun _ _ h => if_neg h]; simp [Fc]
  have hsf : (∑ p ∈ S, (o p : ℤ)) = ∑ p ∈ Ff, (o p : ℤ) := (Finset.sum_subset (Finset.filter_subset
    _ _) fun _ y0 h => by
      simp [Nat.eq_zero_of_not_pos fun hp => h (Finset.mem_filter.2 ⟨y0, hp⟩)]).symm
  simp only [et, eo, Finset.sum_sub_distrib] at r0
  rw [show Fe ∪ FH = S from rfl, hsH, hsf] at r0
  exact ⟨o, Ff, m8, r0.symm, fun p hp V gm hc =>
    let ⟨f, h, hf, hh, e⟩ := m3 p hp V gm hc; ⟨f, h,
    hf, hh, (analyticOrderAt_congr (n9 hc e).symm).trans (ho p hp V gm hc), e⟩⟩
private lemma c3_sf {z0 z3 : c3_d} (q9 : z0 ≠ 0) (b3 : ¬ ∃ c : ℂ, z3 = c • z0) (b2 : c3_h z0 z3 = 0)
    : ∃ S Si : c3_5, Si * S = 1 ∧ S * Si = 1 ∧ S.mulVec ![1, 0, 0, 0] = z0 ∧ S.mulVec ![0, 0, 0, 1]
    = z3 ∧ ∀ x, S.transpose.mulVec (c3_J (S.mulVec x)) = c3_J x := by
  have ⟨i, j, d9⟩ : ∃ i j, c3_J z0 i * c3_J z3 j ≠ c3_J z0 j * c3_J z3 i := by
    by_contra H; have hz3 : z3 ≠ 0 := fun h => b3 ⟨0, by simp [h]⟩
    rcases (c3_r (c3_R q9) (c3_R hz3)).1 ((projMk_eq_iff_wedge _ _).2 fun i j => c3_g
      fun h => H ⟨i, j, h⟩) with ⟨c, q3, e⟩
    have hJ := congr_arg (fun v => c⁻¹ • c3_J v) e
    simp only [c3_0, c3_Ji, smul_neg, inv_smul_smul₀ q3] at hJ
    exact b3 ⟨c⁻¹, (neg_injective hJ).symm⟩
  rcases c3_j2 (sub_ne_zero.2 d9) ![1, 0] with ⟨u1, y2, y5⟩
  rw [← c3_A] at y2 y5; simp only [c3_2, c3_U] at y2 y5
  have b1 : LinearIndependent ℂ ![c3_J z0, c3_J u1, c3_J z3] := Fintype.linearIndependent_iff.2
    fun c hc => by
      have hv : c 0 • z0 + c 1 • u1 + c 2 • z3 = 0 := neg_eq_zero.1 <| funext fun k => by
        have hk := congr_fun (congr_arg c3_J hc) k
        fin_cases k <;> simp [Fin.sum_univ_three, c3_J] at hk ⊢ <;> linear_combination hk
      have q6 : c 1 = 0 := by
        have h0 : c3_h z0 (c 0 • z0 + c 1 • u1 + c 2 • z3) = 0 := by
          rw [hv]; simp [c3_h, standardContactForm]
        rw [show c3_h z0 (c 0 • z0 + c 1 • u1 + c 2 • z3) = c 0 * c3_h z0 z0 + c 1 * c3_h z0 u1 + c
          2 * c3_h z0 z3 by simp [c3_h, standardContactForm]; ring, c3_Z, y2, b2] at h0
        simpa using h0
      rw [q6, zero_smul, add_zero] at hv; have q8 : c 2 = 0 := c3_g fun hn => b3 ⟨_, c3_l2 hn hv⟩
      rw [q8, zero_smul, add_zero] at hv; have q3 := (smul_eq_zero.1 hv).resolve_right q9
      intro r; fin_cases r <;> assumption
  rcases c3_j3 b1 ![0, 0, -1] with ⟨u2, n1⟩
  have n0 : c3_h z0 u2 = 0 := by rw [c3_A]; simpa [c3_j] using congr_fun n1 0
  have k9 : c3_h u1 u2 = 0 := by rw [c3_A]; simpa [c3_j] using congr_fun n1 1
  have k8 : c3_h z3 u2 = -1 := by rw [c3_A]; simpa [c3_j] using congr_fun n1 2
  let cl : Fin 4 → c3_d := ![z0, u1, u2, z3]; let S := Matrix.of fun a b => cl b a
  let Si := Matrix.of ![-c3_J u1, c3_J z0, -c3_J z3, c3_J u2]
  have k3 : Si * S = 1 := Matrix.ext fun a b => by
    have hr : (Si * S) a b = ![-(c3_h (cl 1) (cl b)), c3_h (cl 0) (cl b), -(c3_h (cl 3) (cl b)),
        c3_h (cl 2) (cl b)] a := by
      fin_cases a <;> simp [Matrix.mul_apply, Si, S, cl, c3_A, c3_a]
    rw [hr]; fin_cases a <;> fin_cases b <;>
      simp [cl, c3_Z, y2, y5, n0, k9, k8, b2, c3_v u1 z0, c3_v u1 z3, c3_v u2 z0, c3_v u2 u1, c3_v
        u2 z3, c3_v z3 z0]
  have hsy : ∀ x y, c3_h (S.mulVec x) (S.mulVec y) = c3_h x y := fun x y => by
    rw [show c3_h (S.mulVec x) (S.mulVec y) = ∑ a, ∑ b, x a * y b * c3_h (cl a) (cl b) by
      simp only [c3_h, standardContactForm, Matrix.mulVec, dotProduct, S, Matrix.of_apply, c3_E,
        Fin.isValue]; ring]
    simp only [c3_E, Fin.isValue, cl, c3_2, c3_U, Matrix.cons_val]
    simp only [c3_v u1 z0, c3_v u1 z3, c3_v u2 z0, c3_v u2 u1, c3_v u2 z3, c3_v z3 z0, c3_Z, y2, y5,
      n0, k9, k8, b2]
    simp only [c3_h, standardContactForm]; ring
  refine ⟨S, Si, k3, mul_eq_one_comm.1 k3,
    by ext; simp [S, cl, Matrix.mulVec, dotProduct, c3_E],
    by ext; simp [S, cl, Matrix.mulVec, dotProduct, c3_E], fun x => funext fun b => ?_⟩
  have e := hsy x (c3_f b); simp only [c3_A, c3_a, c3_f, Matrix.mulVec, dotProduct, c3_D, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', c3_1, ↓reduceIte] at e
  simpa [Matrix.mulVec, dotProduct, mul_comm] using e
private noncomputable def c3_x (M : c3_5) (F : c3_e 4) : c3_e 4 := MvPolynomial.aeval (fun i => c3_m
  (M i)) F
private lemma c3_ec (M : c3_5) (F : c3_e 4) (u : c3_d) : c3_b u (c3_x M F) = c3_b (M.mulVec u) F :=
    by
  induction F using MvPolynomial.induction_on with
  | C => simp [c3_x]
  | add _ _ h1 h2 => simp_all [c3_x]
  | mul_X _ _ h => simp_all [c3_x, Matrix.mulVec, dotProduct]
private lemma c3_ch {s : ℕ} (M : c3_5) {F : c3_e 4} (hF : F.IsHomogeneous s) : (c3_x M
    F).IsHomogeneous s := by
  rw [← F.support_sum_monomial_coeff, c3_x, map_sum]; refine c3_hs _ _ fun u hu => ?_
  have hp : ∀ t : Finset (Fin 4), (∏ i ∈ t, c3_m (M i) ^ u i).IsHomogeneous (∑ i ∈ t, u i) :=
      fun t => by
    induction t using Finset.induction_on with
    | empty => simpa using MvPolynomial.isHomogeneous_one (Fin 4) ℂ
    | insert i t hit ih =>
      simpa [Finset.prod_insert hit, Finset.sum_insert hit] using ((c3_lh _).pow (u i)).mul ih
  have hw := hF (MvPolynomial.mem_support_iff.1 hu)
  rw [Finsupp.weight_apply, Finsupp.sum] at hw; simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Finsupp.prod, map_prod]
  simpa [hw] using (c3_hC (Fin 4) _).mul (hp u.support)
private lemma c3_pm (M : c3_5) (F : c3_e 4) (u : c3_d) (j : Fin 4) : c3_b u (c3_c j (c3_x M F)) = ∑
    i, M i j * c3_b (M.mulVec u) (c3_c i F) := by
  have ln : ∀ a b : c3_d, HasDerivAt (fun t : ℂ => a + t • b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const b).const_add a
  have h1 := c3_T (c3_x M F) (ln u (c3_f j)).differentiableAt; rw [(ln u _).deriv] at h1
  simp only [zero_smul, add_zero, c3_f, c3_D, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', c3_1,
    ↓reduceIte] at h1
  have h2 := c3_T F (ln (M.mulVec u) (M · j)).differentiableAt; rw [(ln _ _).deriv] at h2
  have e : (fun w : ℂ => c3_b (u + w • c3_f j) (c3_x M F)) =
      fun w => c3_b (M.mulVec u + w • (M · j)) F := funext fun w => (c3_ec M F _).trans <|
    congr_arg (c3_b · F) <| funext fun i => by
      simp [c3_f, Matrix.mulVec, dotProduct, mul_add, c3_y, c3_D]; ring
  rw [e] at h1; simpa [mul_comm] using h1.unique h2

/-- **Contact-surface genus bound**: every smooth complex Legendrian curve `C ⊆ ℙ^3_ℂ` of genus `g`
and degree `d` whose minimal containing surface has degree `s ≥ 1` satisfies
`2 g - 2 ≤ (s - 2) d`. -/
theorem legendrian_contact_surface_genus_bound {C : Set (ComplexProj 4)} {g d s : ℕ}
    (hC : IsSmoothLegendrianCurve C g d) (hs : HasMinSurfaceDegree C s) :
    2 * (g : ℤ) - 2 ≤ ((s : ℤ) - 2) * (d : ℤ) := by
  rcases hC with ⟨hL, hg, hd⟩; rcases hs with ⟨x9, ⟨F, r4, m7, k6⟩, sm⟩
  suffices ∃ H : c3_e 4, H.IsHomogeneous s ∧ c3_Q C H ∧ c3_NP C H by
    rcases this with ⟨H, hH, hv, hn⟩; rcases c3_hd hL hg hd x9 hH hv hn with ⟨o, Ff, -, e, -⟩
    linarith [Finset.sum_nonneg fun p (_ : p ∈ Ff) => Int.natCast_nonneg (o p)]
  by_cases hc : c3_NP C F
  · exact ⟨F, m7, k6, hc⟩
  · have p6 : ∀ v, ∀ hv : v ≠ 0, projMk v hv ∈ C → c3_Pr v F :=
      fun v hv h => c3_g fun hn => hc ⟨v, hv, h, hn⟩
    rcases c3_ep x9 m7 r4 with ⟨k0, d8⟩
    rcases c3_I (fun hv => d8 (sm (s - 1) (by omega) _ (c3_B m7 k0) hv)) with ⟨vS, hvS, y0, hgk⟩
    rcases hL.1.2.2.2 _ y0 with ⟨VS, gS, m5⟩; have d4 := hL.2 _ y0 VS gS m5
    rcases m5.2.2 with ⟨r5, b4, pS, mS, -⟩
    have gk : c3_b (gS 0) (c3_c k0 F) ≠ 0 := by
      rcases (c3_r (b4 0 r5) hvS).1 pS with ⟨c, q3, e⟩; rw [e, c3_eh (c3_B m7 k0)]
      exact mul_ne_zero (pow_ne_zero _ q3) hgk
    rcases c3_sf (b4 0 r5) (mS 0 r5) d4 with ⟨S, Si, k3, hiR, S0, S3, hSJ⟩
    let Ft := c3_x S F; have Fs := c3_ch S m7
    have b9 : ∀ u, ∀ hSu : S.mulVec u ≠ 0, projMk (S.mulVec u) hSu ∈ C → c3_Pr u Ft := by
      intro u hSu SC i j
      simp only [Ft, c3_pm, ← hSJ u, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Finset.sum_mul, c3_o]; rw [Finset.sum_comm]
      exact c3_F rfl fun b _ => c3_F rfl fun a _ => by
        linear_combination S b i * S a j * p6 _ hSu SC b a
    let e0 : c3_d := ![1, 0, 0, 0]; let a0 := c3_b e0 (c3_c 1 Ft)
    have f4 : a0 ≠ 0 := fun ha => gk <| by
      have hC0 : projMk (S.mulVec e0) (S0.symm ▸ b4 0 r5) ∈ C := (((c3_r _ (b4 0 r5)).2 ⟨1,
        one_ne_zero, by simpa using S0⟩).trans pS).symm ▸ y0
      have h0 : ∀ i, c3_b e0 (c3_c i Ft) = 0 := fun i => by
        simpa [e0, c3_J, a0, ha] using b9 e0 _ hC0 i 1
      have hs : ∀ r, (∑ i, Si i k0 * S r i) = (S * Si) r k0 := fun _ => by
        simp [Matrix.mul_apply, mul_comm]
      have : ∑ i, Si i k0 * c3_b e0 (c3_c i Ft) = c3_b (gS 0) (c3_c k0 F) := by
        simp only [Ft, c3_pm, e0, S0, c3_o, ← mul_assoc]; rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul, hs, hiR, Matrix.one_apply]; simp
      simpa [h0] using this.symm
    let ug t := Si.mulVec (gS t)
    have u0 : ug 0 = e0 := by simp [ug, e0, ← S0, Matrix.mulVec_mulVec, k3]
    have du : HasDerivAt ug ![0, 0, 0, 1] 0 := by
      let Lc := LinearMap.toContinuousLinearMap (Matrix.mulVecLin Si)
      have h := Lc.hasFDerivAt.comp_hasDerivAt 0 (c3_W m5 r5).hasDerivAt
      rwa [show Lc (deriv gS 0) = ![0, 0, 0, 1] by
        change Si.mulVec (deriv gS 0) = _
        rw [← S3, Matrix.mulVec_mulVec, k3, Matrix.one_mulVec]] at h
    have SC : ∀ {v}, ∀ hv : v ≠ 0, projMk v hv ∈ C → ∃ h : S.mulVec (Si.mulVec v) ≠ 0, projMk
        (S.mulVec (Si.mulVec v)) h ∈ C :=
      fun {v} hv hC => by
      have e : S.mulVec (Si.mulVec v) = v := by simp [Matrix.mulVec_mulVec, hiR]
      have hS : S.mulVec (Si.mulVec v) ≠ 0 := e.symm ▸ hv
      exact ⟨hS, ((c3_r hS hv).2 ⟨1, one_ne_zero, by rw [e, one_smul]⟩).symm ▸ hC⟩
    have d2 : c3_b e0 (c3_c 3 (c3_c 2 Ft)) = -a0 := by
      have y8 : (fun t => c3_b (ug t) (c3_c 2 Ft) * ug t 0 + c3_b (ug t) (c3_c 1 Ft) * ug t 3)
          =ᶠ[nhds 0] fun _ => (0 : ℂ) :=
        c3_4 (m5.1.mem_nhds r5) fun t ht => by
          rcases SC (b4 t ht) (c3_Y m5 ht _) with ⟨h, hC⟩
          have e := b9 (ug t) h hC 2 1; simp only [c3_J, Fin.isValue, c3_U, Matrix.cons_val] at e
          linear_combination e
      have h0d := (((c3_T (c3_c 2 Ft) du.differentiableAt).fun_mul (c3_N du.differentiableAt
        0)).fun_add ((c3_T (c3_c 1 Ft) du.differentiableAt).fun_mul (c3_N du.differentiableAt
        3))).unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq y8)
      simp only [u0, du.deriv, e0, c3_E, Fin.isValue, c3_2, c3_U, Matrix.cons_val, mul_zero,
        mul_one, add_zero, zero_add] at h0d
      exact eq_neg_of_add_eq_zero_left h0d
    let Mt : c3_e 4 := c3_c 3 Ft * c3_X 0 - c3_c 1 Ft * c3_X 2
    have Ms : Mt.IsHomogeneous s := by
      have e : s - 1 + 1 = s := by omega
      exact (e ▸ (c3_B Fs 3).mul (c3_P ℂ 0)).sub (e ▸ (c3_B Fs 1).mul (c3_P ℂ 2))
    have Md : c3_b e0 (c3_c 2 Mt) = -2 * a0 := by
      simp only [Mt, c3_pb, c3_px, show (0 : Fin 4) ≠ 2 by omega, ↓reduceIte, map_sub,
        map_add, map_mul, map_zero, MvPolynomial.eval_X, e0, Fin.isValue, c3_2,
        Matrix.cons_val, c3_pc 2 3 Ft, d2, a0]; ring
    let H := c3_x Si Mt
    have f7 : c3_Q C H := fun v hv hvC => by
      rw [c3_ec]; rcases SC hv hvC with ⟨h, hC⟩; have e := b9 _ h hC 3 1
      simp only [Mt, c3_J, map_sub, map_mul, MvPolynomial.eval_X, Fin.isValue, c3_U,
        Matrix.cons_val] at e ⊢; linear_combination e
    refine ⟨H, c3_ch Si Ms, f7, gS 0, b4 0 r5, pS.symm ▸ y0, fun b7 => ?_⟩
    have p7 : (∑ i, c3_b (gS 0) (c3_c i H) * S i 2) = -2 * a0 := by
      rw [← Md]; simp only [H, c3_pm, show Si.mulVec (gS 0) = e0 from u0, Finset.sum_mul]
      have h1 : ∀ k, (∑ i, Si k i * c3_b e0 (c3_c k Mt) * S i 2) = (Si * S) k 2 *
        c3_b e0 (c3_c k Mt) := fun _ => by simp [Matrix.mul_apply, Finset.sum_mul, mul_right_comm]
      rw [Finset.sum_comm]; simp_rw [h1, k3, Matrix.one_apply]; simp
    have hpJ : (∑ i, c3_J (gS 0) i * S i 2) = 0 := by
      have h2 := congr_fun (hSJ e0) 2; rw [show S.mulVec e0 = gS 0 from S0] at h2
      simpa [Matrix.mulVec, dotProduct, e0, c3_J, mul_comm] using h2
    rcases Function.ne_iff.1 (c3_R (b4 0 r5)) with ⟨j, hj⟩
    refine mul_ne_zero (mul_ne_zero (by norm_num : (-2 : ℂ) ≠ 0) f4) hj ?_
    rw [← p7, Finset.sum_mul, show (∑ i, c3_b (gS 0) (c3_c i H) * S i 2 * c3_J (gS 0) j) = c3_b (gS
      0) (c3_c j H) * ∑ i, c3_J (gS 0) i * S i 2 by
        rw [c3_o]; exact c3_F rfl fun i _ => by
          linear_combination S i 2 * b7 i j, hpJ, mul_zero]
private lemma c3_eg (T : Module.End ℂ (c3_d)) : ∃ (u : c3_d) (lm : ℂ), u ≠ 0 ∧ T u = lm • u := by
  have he0 : (c3_f 0 : c3_d) ≠ 0 := fun h =>
    one_ne_zero (α := ℂ) (by simpa [c3_f] using congr_fun h 0)
  have hdp : ¬ LinearIndependent ℂ (fun j : Fin 5 => (T ^ j.1) (c3_f 0)) := fun h => by
    simpa [Module.finrank_fintype_fun_eq_card] using h.fintype_card_le_finrank
  rw [Fintype.linearIndependent_iff] at hdp
  have ⟨c, q3, j, hj⟩ : ∃ c : Fin 5 → ℂ, (∑ j, c j • (T ^ j.1) (c3_f 0)) = 0 ∧ ∃ j, c j ≠ 0 := by
    by_contra H; exact hdp fun c hc j => c3_g fun h => H ⟨c, hc, j, h⟩
  let P0 : Polynomial ℂ := ∑ i : Fin 5, Polynomial.monomial i.1 (c i)
  have hst : ∀ n (P : Polynomial ℂ), P.natDegree ≤ n → P ≠ 0 → (∃ v ≠ 0, (Polynomial.aeval T P) v =
      0) → ∃ u lm, u ≠ 0 ∧ T u = lm • u := fun n => by
    induction n with
    | zero =>
      intro P hd hP ⟨v, hv, ha⟩; rw [Polynomial.eq_C_of_natDegree_le_zero hd] at hP ha
      have ha' : P.coeff 0 • v = 0 := by
        simpa [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] using ha
      exact (hP (by simp [(smul_eq_zero.1 ha').resolve_right hv])).elim
    | succ n ih =>
      intro P hd hP ⟨v, hv, ha⟩
      by_cases h0 : P.natDegree ≤ n
      · exact ih P h0 hP ⟨v, hv, ha⟩
      · have hp : 0 < P.natDegree := by omega
        rcases Complex.exists_root (Polynomial.natDegree_pos_iff_degree_pos.1 hp) with ⟨lm, hlm⟩
        rcases Polynomial.dvd_iff_isRoot.2 hlm with ⟨Q, e⟩
        have hQ : Q ≠ 0 := fun h => hP (by rw [e, h, mul_zero])
        have h1 := e ▸ Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero lm) hQ
        rw [Polynomial.natDegree_X_sub_C] at h1
        refine if hu : (Polynomial.aeval T Q) v = 0 then ih Q (by omega) hQ ⟨v, hv, hu⟩ else
          ⟨_, lm, hu, sub_eq_zero.1 ?_⟩
        rw [e, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
          Algebra.algebraMap_eq_smul_one] at ha; simpa using ha
  exact hst _ P0 le_rfl (fun h => hj <| by
    simpa [P0, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj] using
      congr_arg (·.coeff j.1) h) ⟨_, he0, by
    simpa [P0, map_sum, Polynomial.aeval_monomial, Algebra.smul_def] using q3⟩
private lemma c3_h1 {F : c3_e 4} (hF : F.IsHomogeneous 1) : ∃ a, F = c3_m a := by
  refine ⟨fun i => F.coeff (c3_u i), MvPolynomial.ext _ _ fun u => ?_⟩
  simp only [c3_m, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  by_cases hu : F.coeff u = 0
  · rw [hu]; exact (Finset.sum_eq_zero fun _ _ => by split_ifs <;> simp_all).symm
  · have hw := hF hu; rw [c3_K] at hw
    have ⟨i0, hi0⟩ : ∃ i0, u i0 ≠ 0 := by by_contra H; simp [fun i => c3_g fun h => H ⟨i, h⟩] at hw
    have e : u = c3_u i0 := Finsupp.ext fun j => by
      simp only [c3_E] at hw; fin_cases i0 <;> fin_cases j <;> simp_all [c3_u] <;> omega
    simp [e, Finsupp.single_left_inj one_ne_zero]

/-- Every smooth complex Legendrian curve `C ⊆ ℙ^3_ℂ` lying on a plane or a quadric (`s ≤ 2`) is
rational (`g = 0`). -/
theorem legendrian_low_surface_genus_zero {C : Set (ComplexProj 4)} {g d s : ℕ}
    (hC : IsSmoothLegendrianCurve C g d) (hs : HasMinSurfaceDegree C s) (hle : s ≤ 2) :
    g = 0 := by
  have r1 := curve_degree_pos hC.1.1 hC.2.2; have := hs.1
  rcases (show s = 1 ∨ s = 2 by omega) with rfl | rfl
  · have := legendrian_contact_surface_genus_bound hC hs; omega
  · rcases hC with ⟨hL, hg, hd⟩; rcases hs with ⟨-, ⟨F, r4, m9, k6⟩, sm⟩
    choose A hA using fun i => c3_h1 (c3_B m9 i)
    have hAe : ∀ v i, c3_b v (c3_c i F) = c3_a (A i) v := fun v i => by simp [hA i]
    have hAs : ∀ i j, A i j = A j i := fun i j => by
      simpa [hA i, hA j, c3_pl] using congr_arg (c3_b 0) (c3_pc j i F)
    by_cases r8 : c3_NP C F
    · rcases c3_hd hL hg hd (by omega) m9 k6 r8 with ⟨o, Ff, m8, r0, b6⟩; by_contra hgn
      have z8 : ∀ p ∈ C, o p = 0 := fun p hp => c3_g fun hn => by
        have := Finset.single_le_sum (fun x (_ : x ∈ Ff) => Int.natCast_nonneg (o x)) (c3_t m8 ⟨hp,
          c3_H hn⟩); omega
      let B v := c3_J fun i => c3_a (A i) v
      let BT : Module.End ℂ (c3_d) :=
        { toFun := fun u j => c3_a u (B (c3_f j))
          map_add' := fun _ _ => by ext; simp [c3_a, add_mul, c3_y]
          map_smul' := fun _ _ => by ext; simp [c3_a, c3_o, mul_assoc] }
      rcases c3_eg BT with ⟨u, lm, x6, Bu⟩
      have hLn : c3_m u ≠ 0 := fun h => let ⟨i, hi⟩ := Function.ne_iff.1 x6
        hi (by simpa [c3_f, c3_D] using congr_arg (c3_b (c3_f i)) h)
      rcases c3_3 hL.1 hd (c3_lh u) (c3_I
        fun hv => hLn (sm 1 (by omega) _ (c3_lh u) hv)) with ⟨oL, FL, hoL, hFL, hsL⟩
      rcases Finset.nonempty_iff_ne_empty.2 (fun h : FL = ∅ => by simp [h] at hsL; omega) with ⟨p,
        z5⟩
      rcases c3_z hFL z5 with ⟨y3, hmp⟩; rcases hL.1.2.2.2 p y3 with ⟨V, gm, hc⟩
      rcases b6 p y3 V gm hc with ⟨f, h, hf, hh, k4, k5⟩
      have v8 : (0 : ℂ) ∈ V := by rcases hc.2.2 with ⟨h0, -⟩; exact h0
      refine c3_of hmp (c3_O (c3_m u) hc.1 v8 hc.2.1) hf ((analyticAt_const (v := lm)).sub hh)
        (hf.analyticOrderAt_eq_zero.1 (by change c3_n f = 0; rw [k4, z8 p y3]; rfl)) (hoL p y3 V gm
        hc) ?_
      filter_upwards [hc.1.mem_nhds v8, k5] with z hz he
      have hB : ∀ k, B (gm z) k = ∑ j, gm z j * B (c3_f j) k := fun k => by
        fin_cases k <;> simp [B, c3_a, c3_J, c3_f, c3_D, mul_comm]
      have hl : c3_a u (B (gm z)) = lm * c3_b (gm z) (c3_m u) := by
        rw [show c3_a u (B (gm z)) = c3_a (BT u) (gm z) by
          simp only [c3_a, BT, LinearMap.coe_mk, AddHom.coe_mk, hB, c3_o, Finset.sum_mul]
          rw [Finset.sum_comm]; exact c3_F rfl fun _ _ => c3_F rfl fun _ _ => by ring, Bu]
        simp [c3_a, c3_o, mul_assoc]
      have hde : deriv (fun w => c3_b (gm w) (c3_m u)) z = c3_a u (deriv gm z) := by
        simpa [c3_pl] using (c3_T (c3_m u) (c3_W hc hz)).deriv
      simp only [B, ← hAe] at hl; rw [he] at hl
      simp only [c3_a, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, c3_y, c3_G _ (f z), c3_G _
        (h z), ← c3_o] at hl
      rw [show ∑ i, u i * deriv gm z i = _ from hde.symm, show ∑ i, u i * gm z i = c3_b (gm z) (c3_m
        u) by simp] at hl
      dsimp only [Pi.sub_apply]; linear_combination hl
    · have p6 : ∀ v, ∀ hv : v ≠ 0, projMk v hv ∈ C → c3_Pr v F :=
        fun v hv h => c3_g fun hn => r8 ⟨v, hv, h, hn⟩
      rcases c3_ep (by omega) m9 r4 with ⟨k0, d8⟩
      rcases c3_I (fun hv => d8 (sm 1 (by omega) _ (c3_B m9 k0) hv)) with ⟨v0, q5, q1, gk⟩
      rcases Function.ne_iff.1 (c3_R q5) with ⟨j0, v1⟩
      let m0 := c3_b v0 (c3_c j0 F) / c3_J v0 j0
      have hm0 : m0 ≠ 0 := div_ne_zero (left_ne_zero_of_mul (p6 v0 q5 q1 k0 j0 ▸ mul_ne_zero gk v1))
        v1
      let G i : c3_e 4 := c3_c i F - c3_C m0 * c3_w i
      have f8 : ∀ i, (G i).IsHomogeneous 1 := fun i => (c3_B m9 i).sub <| by
        simpa using (c3_hC (Fin 4) m0).mul (c3_9 i)
      have m6 : ∀ i, G i = 0 := fun i => c3_g fun hGi => by
        have Jn : c3_w i ≠ 0 := fun h => by
          fin_cases i <;> simpa [c3_S, c3_J] using congr_arg (c3_b 1) h
        rcases c3_3 hL.1 hd (f8 i) (c3_I
          fun hv => hGi (sm 1 (by omega) _ (f8 i) hv)) with ⟨oG, FG, hoG, v7, hsG⟩
        rcases c3_3 hL.1 hd (c3_9 i) (c3_I
          fun hv => Jn (sm 1 (by omega) _ (c3_9 i) hv)) with ⟨oJ, FJ, hoJ, hFJ, hsJ⟩
        have rl : ∀ p ∈ C, ∀ V gm (hc : c3_l C p V gm) (h0 : (0 : ℂ) ∈ V) j, c3_J (gm 0) j ≠ 0 → (oG
            p : ℕ∞) = c3_n (fun z => c3_b (gm z) (G j)) + oJ p := by
          intro p hp V gm hc h0 j hj; have am := fun P => c3_O P hc.1 h0 hc.2.1
          have e : c3_n ((fun z => c3_b (gm z) (G i)) * fun z => c3_b (gm z) (c3_w j)) = c3_n ((fun
              z => c3_b (gm z) (G j)) * fun z => c3_b (gm z) (c3_w i)) :=
            analyticOrderAt_congr <| c3_4 (hc.1.mem_nhds h0) fun z hz => by
              rcases hc.2.2 with ⟨-, q4, -⟩; have q := p6 _ (q4 z hz) (c3_Y hc hz _) i j
              simp only [Pi.mul_apply, G, map_sub, map_mul, MvPolynomial.eval_C, c3_S]
              linear_combination q
          rw [c3_n, analyticOrderAt_mul (am _) (am _), c3_n, analyticOrderAt_mul (am _) (am _)] at e
          rwa [show analyticOrderAt (fun z => c3_b (gm z) (G i)) 0 = _ from hoG p hp V gm hc, show
            analyticOrderAt (fun z => c3_b (gm z) (c3_w i)) 0 = _ from hoJ p hp V gm hc, (am (c3_w
            j)).analyticOrderAt_eq_zero.2 (by rwa [c3_S]), add_zero] at e
        have hle : ∀ p ∈ C, oJ p ≤ oG p := fun p hp => by
          rcases hL.1.2.2.2 p hp with ⟨V, gm, hc⟩; rcases hc.2.2 with ⟨h0, q4, -⟩
          rcases Function.ne_iff.1 (c3_R (q4 0 h0)) with ⟨j, hj⟩
          exact ENat.natCast_le_natCast.1 (le_add_self.trans_eq (rl p hp V gm hc h0 j hj).symm)
        have d3 : oJ (projMk v0 q5) < oG (projMk v0 q5) := by
          rcases hL.1.2.2.2 _ q1 with ⟨V, gm, hc⟩; rcases hc.2.2 with ⟨h0, q4, r6, -⟩
          rcases (c3_r (q4 0 h0) q5).1 r6 with ⟨c, q3, ce⟩
          have e := rl _ q1 V gm hc h0 j0 (by rw [ce, c3_0]; exact mul_ne_zero q3 v1)
          have z9 : c3_n (fun z => c3_b (gm z) (G j0)) ≠ 0 := (c3_O (G j0) hc.1 h0
            hc.2.1).analyticOrderAt_ne_zero.2 <| by
              simp [ce, c3_eh (f8 j0), G, c3_S, m0, div_mul_cancel₀ _ v1]
          exact c3_g fun h => z9 <| by
            have : (oG (projMk v0 q5) : ℕ∞) = oJ (projMk v0 q5) := congr_arg _ (le_antisymm
              (not_lt.1 h) (hle _ q1))
            cases k : c3_n (fun z => c3_b (gm z) (G j0)) with
            | top => simp [k, this] at e
            | coe n => rw [k, this, ← Nat.cast_add, Nat.cast_inj] at e; simp [show n = 0 by omega]
        have sb : FJ ⊆ FG := fun p hp => let ⟨y3, z2⟩ := c3_z hFJ hp; c3_t v7 ⟨y3, lt_of_lt_of_le z2
          (hle p y3)⟩
        rw [Finset.sum_subset sb fun p hp hn => Nat.eq_zero_of_not_pos fun h => hn (c3_t hFJ ⟨(c3_z
          v7 hp).1, h⟩)] at hsJ
        exact (Finset.sum_lt_sum (fun p hp => hle p (c3_z v7 hp).1) ⟨_, c3_t v7 ⟨q1,
          by omega⟩, d3⟩).ne (hsJ.trans hsG.symm)
      have ev : ∀ i j, A i j - m0 * c3_J (c3_f j) i = 0 := fun i j => by
        simpa [G, c3_S, hAe, c3_a, c3_f, c3_D] using congr_arg (c3_b (c3_f j)) (m6 i)
      have e0 : A 0 1 + m0 = 0 := by simpa [c3_J, c3_f] using ev 0 1
      have e1 : A 1 0 - m0 = 0 := by simpa [c3_J, c3_f] using ev 1 0
      exact (hm0 (by linear_combination (e0 - e1 - hAs 0 1) / 2)).elim

/-- Every planar smooth complex Legendrian curve (`HasMinSurfaceDegree C 1`) is a projective line
(`d = 1` and `g = 0`). -/
theorem legendrian_planar_is_line {C : Set (ComplexProj 4)} {g d : ℕ}
    (hC : IsSmoothLegendrianCurve C g d) (hs : HasMinSurfaceDegree C 1) :
    d = 1 ∧ g = 0 := by
  refine ⟨?_, legendrian_low_surface_genus_zero hC hs (by omega)⟩
  rcases hC with ⟨hL, hg, hd⟩; have r1 := curve_degree_pos hL.1 hd
  rcases hs with ⟨-, ⟨F, r4, p3, k6⟩, -⟩; rcases c3_h1 p3 with ⟨c, rfl⟩
  have q3 : c ≠ 0 := fun h => r4 (by simp [c3_m, h])
  have e9 : ∀ v, ∀ hv : v ≠ 0, projMk v hv ∈ C → c3_a c v = 0 :=
    fun v hv h => by simpa [c3_a] using k6 v hv h
  let w0 := c3_J c; have hw0 := c3_R q3; rcases hL.1.2.1.nonempty with ⟨q0, p5⟩
  have ⟨v0, q5, q1, x5⟩ : ∃ v0, ∃ q5 : v0 ≠ 0, projMk v0 q5 ∈ C ∧ projMk v0 q5 ≠ projMk w0 hw0 := by
    have ⟨q, hq, hn⟩ : ∃ q ∈ C, q ≠ projMk w0 hw0 := by
      by_cases e : q0 = projMk w0 hw0
      · exact e ▸ (compactRSOfSmoothCurve hL.1).exists_two_distinct q0 p5
      · exact ⟨q0, p5, e⟩
    rcases exists_rep q with ⟨v, hv, rfl⟩; exact ⟨v, hv, hq, hn⟩
  have d0 : c3_NP C (c3_m c) := ⟨v0, q5, q1, fun b7 => x5 <| by
      rcases (c3_r (c3_R q5) q3).1 ((projMk_eq_iff_wedge _ _).2 fun i j => by
        have q := b7 j i; simp only [c3_pl, MvPolynomial.eval_C] at q
        linear_combination q) with ⟨t, ht, e⟩
      have hJ := congr_arg c3_J e; rw [c3_Ji, c3_0] at hJ
      exact (c3_r q5 hw0).2 ⟨-t, neg_ne_zero.2 ht, neg_injective (by simpa [w0, neg_smul] using
        hJ)⟩⟩
  have wi : ∃ i j, v0 i * w0 j ≠ v0 j * w0 i := by
    by_contra H; exact x5 ((projMk_eq_iff_wedge q5 hw0).2 fun i j => c3_g fun h => H ⟨i, j, h⟩)
  let K := LinearMap.ker (c3_j ![v0, w0])
  have hcK : c ∈ K := funext fun r => by
    fin_cases r
    · simpa [c3_j, c3_a, mul_comm] using e9 v0 q5 q1
    · simpa [c3_j, w0, ← c3_A] using c3_Z c
  have ⟨u, huK, huc⟩ : ∃ u ∈ K, ¬ ∃ t : ℂ, u = t • c := by
    by_contra H
    have n2 : Submodule.span ℂ ({(⟨c, hcK⟩ : K)} : Set K) = ⊤ := Submodule.eq_top_iff'.2
      fun ⟨x, hx⟩ => Submodule.mem_span_singleton.2 <|
        let ⟨t, ht⟩ := c3_g fun h => H ⟨x, hx, h⟩; ⟨t, Subtype.ext ht.symm⟩
    have h1 : Module.finrank ℂ K = 1 := by
      rw [← finrank_top ℂ K, ← n2]; exact finrank_span_singleton fun h => q3 (congr_arg (·.1) h)
    linarith [c3_k2 wi]
  have uv : c3_a u v0 = 0 := by simpa [c3_j, c3_a, mul_comm] using congr_fun huK 0
  have uw : c3_a u w0 = 0 := by simpa [c3_j, c3_a, mul_comm] using congr_fun huK 1
  rcases c3_hd hL hg hd le_rfl p3 k6 d0 with ⟨_, _, -, -, b6⟩
  have p4 : ∀ v, ∀ hv : v ≠ 0, projMk v hv ∈ C → c3_a u v = 0 := by
    by_contra hn; rcases homog_poly_local_order hL.1 (c3_lh u) (c3_I
      fun h => hn fun v hv hc => by simpa using h v hv hc) with ⟨oU, k2⟩
    rcases hL.1.2.2.2 _ q1 with ⟨V, gm, hc⟩; rcases hc.2.2 with ⟨h0, q4, r6, -⟩
    rcases b6 _ q1 V gm hc with ⟨f, h, hf, hh, -, k5⟩
    rcases (c3_r (q4 0 h0) q5).1 r6 with ⟨sc0, -, ge⟩
    have hdw : ∀ᶠ z in c3_s, w0 = f z • deriv gm z + h z • gm z := k5.mono
      fun _ e => by simpa [c3_pl] using e
    have e6 : f 0 ≠ 0 := fun hfz => x5 <| by
      have e := hdw.self_of_nhds; rw [hfz, zero_smul, zero_add, ge, smul_smul] at e
      have hn' : h 0 * sc0 ≠ 0 := fun h0' => hw0 (by change w0 = 0; rw [e, h0', zero_smul])
      exact (c3_r q5 hw0).2 ⟨(h 0 * sc0)⁻¹, inv_ne_zero hn', by
        change v0 = _ • w0; rw [e, inv_smul_smul₀ hn']⟩
    have r2 := c3_O (c3_m u) hc.1 h0 hc.2.1; have ho := k2 _ q1 V gm hc
    have hm : 0 < oU (projMk v0 q5) := c3_H fun h0' => r2.analyticOrderAt_eq_zero.1
      (ho.trans (by simp [h0']))
      (by simp [ge, c3_G _ sc0, ← c3_o, show ∑ i, u i * v0 i = 0 from uv])
    refine c3_of hm r2 hf hh.neg e6 ho ?_
    filter_upwards [hc.1.mem_nhds h0, hdw] with z hz he
    have q := congr_arg (c3_a u) he
    have hd' : deriv (fun w => c3_b (gm w) (c3_m u)) z = c3_a u (deriv gm z) := by
      simpa using (c3_dh hc.1 hz hc.2.1 u).deriv
    rw [uw] at q; simp only [c3_a, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, c3_y, c3_G _
      (f z), c3_G _ (h z), ← c3_o] at q
    rw [show ∑ i, u i * deriv gm z i = _ from hd'.symm] at q
    rw [show c3_b (gm z) (c3_m u) = ∑ i, u i * gm z i by simp]
    dsimp only [Pi.neg_apply]; linear_combination -q
  rcases hd.1 with ⟨a, ar⟩; rcases hd.2 a ar with ⟨FH, k7, Fc⟩; suffices FH.card ≤ 1 by omega
  refine Finset.card_le_one.2 fun p1 hp1 p2 hp2 => ?_
  rcases exists_rep p1 with ⟨x1, x4, rfl⟩; rcases exists_rep p2 with ⟨x2, x3, rfl⟩
  let M := c3_j ![c, u, a]
  have mK : ∀ {x}, ∀ hx : x ≠ 0, projMk x hx ∈ FH → x ∈ LinearMap.ker M := fun hx h =>
    let ⟨hC, hH⟩ := c3_z k7 h; funext fun r => by
      fin_cases r; exacts [e9 _ hx hC, p4 _ hx hC, hH _ hx rfl]
  rcases c3_z k7 hp1 with ⟨c1, H1⟩
  have b1 : LinearIndependent ℂ ![c, u, a] := Fintype.linearIndependent_iff.2 fun t ht => by
    have hv : t 0 • c + t 1 • u + t 2 • a = 0 := by simpa [Fin.sum_univ_three] using ht
    have ht2 : t 2 = 0 := c3_g fun hn => by
      rcases hL.1.2.2.2 _ c1 with ⟨V, gm, hc⟩; rcases hc.2.2 with ⟨h0, q4, -⟩
      have m4 : ∀ {f}, (∀ v, ∀ hv : v ≠ 0, projMk v hv ∈ C → c3_a f v = 0) → c3_a f (deriv gm 0) = 0
          := fun hf => (c3_dh hc.1 h0 hc.2.1 _).unique
        ((hasDerivAt_const 0 0).congr_of_eventuallyEq (c3_4 (hc.1.mem_nhds h0)
          fun _ hz => hf _ (q4 _ hz) (c3_Y hc hz _)))
      have e : t 0 * c3_a c (deriv gm 0) + t 1 * c3_a u (deriv gm 0) + t 2 * c3_a a (deriv gm 0) = 0
          := by
        simpa [c3_a, add_mul, c3_y, c3_o, mul_assoc] using congr_arg (c3_a · (deriv gm 0)) hv
      rw [m4 e9, m4 p4] at e; simp [ar.2 _ ⟨c1, H1⟩ V gm hc, hn] at e
    rw [ht2, zero_smul, add_zero] at hv; have ht1 : t 1 = 0 := c3_g fun hn => huc ⟨_, c3_l2 hn hv⟩
    rw [ht1, zero_smul, add_zero] at hv; have y7 := (smul_eq_zero.1 hv).resolve_right q3
    intro r; fin_cases r <;> assumption
  have n2 : Submodule.span ℂ ({(⟨x2, mK x3 hp2⟩ : LinearMap.ker M)} : Set _) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton
      fun h => x3 (congr_arg (·.1) h)).trans (c3_kd (c3_j3 b1)).symm)
  rcases Submodule.mem_span_singleton.1 (n2 ▸ Submodule.mem_top : ⟨x1, mK x4 hp1⟩ ∈ _) with ⟨t, ht⟩
  have e : x1 = t • x2 := (congr_arg Subtype.val ht).symm
  exact (c3_r x4 x3).2 ⟨t, fun h => x4 (by simp [e, h]), e⟩
private lemma c3_sq {s d : ℕ} (b0 : 3 ≤ s) (r9 : Nat.choose (s + 2) 3 ≤ (s - 1) * d) :
    (s + 2) ^ 2 < 6 * d := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  have := c3_c3 k; simp only [add_tsub_cancel_right] at r9; nlinarith
private lemma c3_lq {d : ℕ} (hd : 1 ≤ d) : 4 * legendrianGenusBound d ^ 2 < 6 * d ^ 3 := by
  let S := (Finset.Icc 3 (3 * d)).filter fun s => Nat.choose (s + 2) 3 ≤ (s - 1) * d
  by_cases y1 : S.Nonempty
  · rcases Finset.exists_mem_eq_sup S y1 (fun s => (s - 2) * d / 2 + 1) with ⟨s, hs, x7⟩
    rcases Finset.mem_filter.1 hs with ⟨x8, r9⟩; have b0 := (Finset.mem_Icc.1 x8).1
    have _ := c3_sq b0 r9
    have : 2 * legendrianGenusBound d ≤ s * d := by
      change 2 * S.sup _ ≤ _; rw [x7]
      have : (s - 2) * d + 2 * d = s * d := by rw [← Nat.add_mul, show s - 2 + 2 = s by omega]
      linarith [Nat.mul_div_le ((s - 2) * d) 2]
    nlinarith [Nat.mul_lt_mul_of_pos_right (by nlinarith : s ^ 2 < 6 * d) (Nat.mul_pos hd hd)]
  · change 4 * (S.sup _) ^ 2 < _; rw [Finset.not_nonempty_iff_eq_empty.1 y1]
    simp only [Finset.sup_empty]; positivity

/-- **Universal subquadratic genus bound**: every smooth complex Legendrian curve `C ⊆ ℙ^3_ℂ` of
genus `g` and degree `d` satisfies `1 ≤ d`, `g ≤ legendrianGenusBound d`, and `4 g² < 6 d³`. -/
theorem legendrian_subquadratic_genus_bound {C : Set (ComplexProj 4)} {g d : ℕ}
    (hC : IsSmoothLegendrianCurve C g d) :
    1 ≤ d ∧ g ≤ legendrianGenusBound d ∧ 4 * g ^ 2 < 6 * d ^ 3 := by
  have r1 := curve_degree_pos hC.1.1 hC.2.2
  have hle : g ≤ legendrianGenusBound d := if n8 : g = 0 then by simp [n8] else by
    rcases c3_ms hC.1.1 hC.2.1 hC.2.2 with ⟨s, hs, hcf⟩
    have b0 : 3 ≤ s := c3_g fun h => n8 (legendrian_low_surface_genus_zero hC hs (by omega))
    have r9 := hcf (c3_H n8) (by omega); have _ := c3_sq b0 r9
    have hgb := legendrian_contact_surface_genus_bound hC hs
    rw [show ((s : ℤ) - 2) * d = (((s - 2) * d : ℕ) : ℤ) by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ s)]; norm_num] at hgb
    exact (show g ≤ (s - 2) * d / 2 + 1 by omega).trans (Finset.le_sup (f := fun t => (t - 2) * d /
      2 + 1) (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨b0, by nlinarith⟩, r9⟩))
  exact ⟨r1, hle, lt_of_le_of_lt (by nlinarith) (c3_lq r1)⟩

/-- **Resolution of MathOverflow 506075, Question 2 (negative)**: there is no constant `α > 0` for
which infinitely many pairs `(g, d)` of genus and degree of smooth complex Legendrian curves in
`ℙ^3_ℂ` satisfy `g ≥ α d²`. -/
theorem mathoverflow_506075_question2_false :
    ¬ ∃ α : ℝ, 0 < α ∧
      Set.Infinite {p : ℕ × ℕ | ∃ C : Set (ComplexProj 4),
        IsSmoothLegendrianCurve C p.1 p.2 ∧ α * (p.2 : ℝ) ^ 2 ≤ (p.1 : ℝ)} := by
  rintro ⟨a, ha, nf0⟩; rcases exists_nat_gt (3 / (2 * a ^ 2)) with ⟨D, hD⟩
  refine nf0 (((Finset.range (2 * (D + 1) ^ 2)).product (Finset.range (D + 1))).finite_toSet.subset
    fun ⟨g, d⟩ ⟨C, hC, y8⟩ => ?_)
  rcases legendrian_subquadratic_genus_bound hC with ⟨r1, -, sb⟩
  have hR : (4 : ℝ) * g ^ 2 < 6 * d ^ 3 := by exact_mod_cast sb
  have dl : d ≤ D := by
    have : 4 * a ^ 2 * (d : ℝ) ^ 4 ≤ 4 * g ^ 2 := by
      nlinarith [sq_le_sq' (by linarith [show (0 : ℝ) ≤ a * d ^ 2 by positivity]) y8]
    have := lt_of_mul_lt_mul_right (by linarith : 4 * a ^ 2 * d * (d : ℝ) ^ 3 < 6 * d ^ 3) (by
      positivity : (0 : ℝ) ≤ d ^ 3)
    exact Nat.le_of_lt (Nat.cast_lt.1 (((lt_div_iff₀ (by positivity)).2 (by linarith)).trans hD))
  have _ : d ^ 3 ≤ (D + 1) ^ 4 := (Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right (by
    omega) (by omega))
  exact Finset.mem_product.2 ⟨Finset.mem_range.2 (by nlinarith), Finset.mem_range.2 (by omega)⟩
private lemma c3_lt {d : ℕ} (hd : d = 4 ∨ d = 11 ∨ d = 13 ∨ 15 ≤ d) : legendrianGenusBound d <
    castelnuovoBound d := by
  have hd4 : 4 ≤ d := by omega
  refine (Finset.sup_lt_iff (Nat.div_pos (by nlinarith [show 2 ≤ d - 2 by omega]) (by omega))).2
    fun s hs => ?_
  rcases Finset.mem_filter.1 hs with ⟨x8, r9⟩; have b0 := (Finset.mem_Icc.1 x8).1
  have hq := c3_sq b0 r9
  rcases hd with rfl | rfl | rfl | d5
  · nlinarith
  · have : s ≠ 6 := fun h => by
      subst h; have e : 6 * Nat.choose (5 + 3) 3 = 336 := by rw [c3_c3 5]
      change 6 * Nat.choose (6 + 2) 3 = 336 at e; omega
    have : s ≤ 6 := by nlinarith
    omega
  · have : s ≤ 6 := by nlinarith
    omega
  · rcases eq_or_lt_of_le d5 with rfl | d6
    · have : s ≤ 7 := by nlinarith
      omega
    · obtain ⟨a, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ k, s = k + 2 := ⟨s - 2, by omega⟩
      change b * (a + 2) / 2 + 1 < a ^ 2 / 4; suffices 2 * (b * (a + 2)) + 8 ≤ a ^ 2 by omega
      zify at hq d6 ⊢; have : (2 * (b + 4) * (a + 2) : ℤ) ^ 2 < (a ^ 2 + 8 * (a + 2) - 8) ^ 2 := by
        have : ((b + 4 : ℤ)) ^ 2 ≤ 6 * (a + 2) - 1 := by linarith
        nlinarith [show ((a : ℤ) ^ 2 + 8 * (a + 2) - 8) ^ 2 - 4 * (6 * (a + 2) - 1) * (a + 2) ^ 2 =
          (a - 14) * (a + 2) ^ 3 + 12 * (a + 2) * (a - 1) + 4 * a + 24 by ring, pow_pos (by omega :
          (0 : ℤ) < a + 2) 3]
      nlinarith

/-- **Resolution of MathOverflow 506075, Question 3 (affirmative)**: the explicit upper bound
`legendrianGenusBound d` bounds the genus of every smooth complex Legendrian curve of degree `d` in
`ℙ^3_ℂ`, is strictly smaller than Castelnuovo's bound `⌊(d - 2)² / 4⌋` for `d ∈ {4, 11, 13}` and
every `d ≥ 15`, and satisfies `legendrianGenusBound d / castelnuovoBound d → 0` as `d → ∞`. -/
theorem mathoverflow_506075_question3 :
    (∀ (C : Set (ComplexProj 4)) (g d : ℕ),
      IsSmoothLegendrianCurve C g d → g ≤ legendrianGenusBound d) ∧
    (∀ d : ℕ, d = 4 ∨ d = 11 ∨ d = 13 ∨ 15 ≤ d →
      legendrianGenusBound d < castelnuovoBound d) ∧
    Filter.Tendsto (fun d : ℕ => (legendrianGenusBound d : ℝ) / (castelnuovoBound d : ℝ))
      Filter.atTop (nhds 0) := by
  refine ⟨fun _ _ _ hC => (legendrian_subquadratic_genus_bound hC).2.1, fun _ => c3_lt,
    Metric.tendsto_atTop.2 fun ep hep => ?_⟩
  rcases exists_nat_gt (384 / ep ^ 2 + 8) with ⟨N, hN⟩; refine ⟨N, fun d hd => ?_⟩
  have hd' : 384 / ep ^ 2 + 8 < d := hN.trans_le (Nat.cast_le.2 hd)
  have hd8 : 8 ≤ d := by
    have : (0 : ℝ) ≤ 384 / ep ^ 2 := by positivity
    exact_mod_cast (by linarith : (8 : ℝ) < d).le
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  have hq : (4 : ℝ) * legendrianGenusBound (k + 2) ^ 2 < 6 * (k + 2 : ℕ) ^ 3 := by
    exact_mod_cast c3_lq (by omega)
  have hc : ((k + 2 : ℕ) : ℝ) ^ 2 ≤ 16 * castelnuovoBound (k + 2) := by
    have : (k + 2) ^ 2 ≤ 16 * (k ^ 2 / 4) := by
      have : (k + 2) ^ 2 + 12 ≤ 4 * k ^ 2 := by nlinarith
      omega
    rw [castelnuovoBound, add_tsub_cancel_right]; exact_mod_cast this
  have hp : (0 : ℝ) < castelnuovoBound (k + 2) := by
    linarith [show (0 : ℝ) < ((k + 2 : ℕ) : ℝ) ^ 2 by positivity]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have he := (div_lt_iff₀ (sq_pos_of_pos hep)).1 (by linarith : 384 / ep ^ 2 < (k + 2 : ℕ))
  have : (legendrianGenusBound (k + 2) : ℝ) ^ 2 < (ep * castelnuovoBound (k + 2)) ^ 2 := by
    nlinarith [mul_lt_mul_of_pos_right he (by positivity : (0 : ℝ) < (k + 2 : ℕ) ^ 3),
      mul_le_mul_of_nonneg_left (show ((k + 2 : ℕ) : ℝ) ^ 4 ≤ 256 * (castelnuovoBound (k + 2)) ^ 2
        by nlinarith) (sq_nonneg ep)]
  exact (div_lt_iff₀ hp).2 (by nlinarith [mul_pos hep hp])

private def projLine (r : Fin 3 → ℂ) : Set (ComplexProj 3) := {p | ∀ (x : Fin 3 → ℂ) (hx : x ≠ 0),
 projMk x hx = p → (∑ i : Fin 3, r i * x i) = 0}
private instance nonempty_cproj (n : ℕ) [NeZero n] : Nonempty (ComplexProj n) :=
 let i : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
 ⟨projMk (Pi.single i 1) fun h => one_ne_zero (α := ℂ) (by simpa using congr_fun h i)⟩
private abbrev c4a_V := Fin 3 → ℂ
private abbrev c4a_S := {x : c4a_V // x ≠ 0}
private abbrev c4a_M := Matrix (Fin 3) (Fin 3) ℂ
private abbrev c4a_B := Metric.ball (0 : ℂ)
private noncomputable abbrev c4a_o (f : ℂ → ℂ) := analyticOrderAt f
private abbrev c4a_0 := @Filter.eventually_of_mem
private abbrev c4a_P σ := MvPolynomial σ ℂ
private abbrev c4a_W := @MvPolynomial.IsWeightedHomogeneous
private abbrev c4a_b := @projMk_eq_iff
private abbrev c4a_C := @analyticOrderAt_eq_top
private abbrev c4a_v := @Classical.not_not
private abbrev c4a_A (f : ℂ → ℂ) := AnalyticAt ℂ f
private lemma c4a_1 {α β} {x y : α × β} (e : x = y) : x.1 = y.1 := congr_arg Prod.fst e
private lemma c4a_2 {α β} {x y : α × β} (e : x = y) : x.2 = y.2 := congr_arg Prod.snd e
private abbrev c4a_D := @Function.ne_iff
private abbrev c4a_3 := @mul_eq_one_comm
private abbrev c4a_I := @Set.ext_iff
private abbrev c4a_4 := @finset_mem_of_coe
private abbrev c4a_9 := @finset_mem_of_set
private abbrev c4a_lp := @exists_lipschitz_of_differentiableOn_closedBall
private abbrev c4a_li := @exists_analytic_local_inverse
private abbrev c4a_pw := @projMk_eq_iff_wedge
private abbrev c4a_Q := @Fin.sum_univ_three
private abbrev c4a_X := @mul_div_mul_left
private abbrev c4a_i' := @analyticAt_coord
private abbrev c4a_Y := @mem_ball_zero_iff
private abbrev c4a_bc := @Metric.ball_subset_closedBall
private abbrev c4a_R := @Set.mem_iUnion
private abbrev c4a_5 := @Finset.sum_congr
private abbrev c4a_J := @pow_ne_zero
private abbrev c4a_w := @mul_ne_zero
private abbrev c4a_E := @one_ne_zero
private abbrev c4a_F := @Metric.isOpen_ball
private abbrev c4a_T := @Metric.mem_ball_self
private abbrev c4a_H := @analyticAt_const
private abbrev c4a_t := @continuous_projMk_comp
private abbrev c4a_x := @continuous_subtype_val
private abbrev c4a_y := @exists_rep
private abbrev c4a_6 := @Matrix.mulVec_mulVec
private abbrev c4a_z := @sub_eq_zero
private lemma c4a_n {P : ℂ → Prop} (h : ∀ᶠ z in nhds 0, P z) : ∃ r > 0, ∀ ⦃z⦄, z ∈ c4a_B r → P z :=
 Metric.eventually_nhds_iff.1 h
private lemma c4a_h {P Q : ℂ → Prop} (a : ∀ᶠ z in nhds (0 : ℂ), P z) (b : ∀ᶠ z in nhds 0, Q z) :
 ∀ᶠ z in nhds 0, P z ∧ Q z := a.and b
private lemma c4a_i {g f : ℂ → ℂ} (hg : c4a_A g 0) (hf : c4a_A f 0) (h : f 0 = 0) :
 c4a_A (g ∘ f) 0 :=
 (h.symm ▸ hg : c4a_A g (f 0)).comp hf
private lemma c4a_K {f : ℂ → ℂ} {P : ℂ → Prop} (hf : ContinuousAt f 0) (h0 : f 0 = 0)
 (h : ∀ᶠ y in nhds 0, P y) :
 ∀ᶠ x in nhds 0, P (f x) := hf.tendsto.eventually (h0.symm ▸ h : ∀ᶠ y in nhds (f 0), P y)
private lemma c4a_pc {f : ℂ → ℂ} (hf : c4a_A f 0) (nt : c4a_o f 0 ≠ ⊤) :
 ∀ᶠ z in nhds 0, z ≠ 0 → f z ≠ 0 :=
 eventually_nhdsWithin_iff.1
  (hf.eventually_eq_zero_or_eventually_ne_zero.resolve_left (nt ∘ c4a_C.2))
private lemma c4a_m (r x : c4a_V) (c : ℂ) : (∑ i, r i * (c • x) i) = c * ∑ i, r i * x i := by
 simp [Finset.mul_sum, mul_left_comm]
private lemma c4a_l {r x : c4a_V} (hx : x ≠ 0) (h : (∑ i, r i * x i) = 0) :
 projMk x hx ∈ projLine r := fun _ v e => by
 rcases (c4a_b v hx).1 e with ⟨_, -, rfl⟩; rw [c4a_m, h, mul_zero]
private lemma c4a_k {u v : c4a_V} {hu hv} {i : Fin 3} (a : u i ≠ 0) (b : v i ≠ 0)
 (h : ∀ j, u j / u i = v j / v i) :
 projMk u hu = projMk v hv := (c4a_b hu hv).2 ⟨u i / v i, div_ne_zero a b, funext fun j => by
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff b,
   (div_eq_div_iff a b).1 (h j), mul_comm]⟩
private lemma isWh_X {σ : Type*} (w : σ → ℕ) (k : σ) {d : ℕ} (h : w k = d) :
 MvPolynomial.IsWeightedHomogeneous w (MvPolynomial.X k : MvPolynomial σ ℂ) d :=
 h ▸ MvPolynomial.isWeightedHomogeneous_X ℂ w k
open MvPolynomial in
private lemma c4a_c {σ} {w : σ → ℕ} {d} {f : c4a_P σ} (a : ℂ) (hf : c4a_W w f d) :
 c4a_W w (C a * f) d :=
 fun _ h => hf (right_ne_zero_of_mul (coeff_C_mul _ a f ▸ h))
open MvPolynomial in
private lemma c4a_p {σ} {w : σ → ℕ} {d} {f : c4a_P σ} (hf : c4a_W w f d) :
 ∀ n, c4a_W w (f ^ n) (n * d)
 | 0 => by simpa using isWeightedHomogeneous_one ℂ w
 | n + 1 => pow_succ f n ▸ Nat.succ_mul n d ▸ (c4a_p hf n).mul hf
open MvPolynomial Finset in
private lemma c4a_s {σ ι} {w : σ → ℕ} {d} (s : Finset ι) (f : ι → c4a_P σ)
 (hf : ∀ i ∈ s, c4a_W w (f i) d) :
 c4a_W w (∑ i ∈ s, f i) d := by
 classical
 induction s using Finset.induction_on with
 | empty => simpa using isWeightedHomogeneous_zero ℂ w d
 | insert a s ha ih =>
  rw [sum_insert ha]
  exact (hf a (mem_insert_self a s)).add (ih fun i h => hf i (mem_insert_of_mem h))
private lemma coord_an {n : ℕ} (i : Fin n) {x : Fin n → ℂ} : AnalyticAt ℂ (fun v : Fin n → ℂ => v i)
 x :=
 (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt x
private abbrev FlagPt : Type := ComplexProj 3 × ComplexProj 3
private noncomputable def cross3 (a b : Fin 3 → ℂ) : Fin 3 → ℂ := ![a 1 * b 2 - a 2 * b 1, a 2 * b 0
 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]
private lemma c4a_cr {a b : c4a_V} (ha : a ≠ 0) (hb : ¬ ∃ c : ℂ, b = c • a) : cross3 a b ≠ 0 :=
 fun h => let ⟨j, hj⟩ := c4a_D.1 ha; hb ⟨b j / a j, funext fun i => by
  have e0 := congr_fun h 0; have e1 := congr_fun h 1; have e2 := congr_fun h 2
  dsimp [cross3] at e0 e1 e2; rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
   [linear_combination -e2; linear_combination e1; linear_combination e2;
    linear_combination -e0; linear_combination -e1; linear_combination e0]⟩
private lemma projMk_eq_cross3 {a b y : Fin 3 → ℂ} {hy : y ≠ 0} {hc : cross3 a b ≠ 0} (ha : (∑ i :
 Fin 3, a i * y i) = 0) (hb : (∑ i : Fin 3, b i * y i) = 0) : projMk y hy = projMk (cross3 a b) hc
 := (c4a_pw hy hc).2 fun i j => by
 simp only [c4a_Q] at ha hb; fin_cases i <;> fin_cases j <;> simp [cross3] <;>
  [linear_combination a 2 * hb - b 2 * ha; linear_combination b 1 * ha - a 1 * hb;
   linear_combination b 2 * ha - a 2 * hb; linear_combination a 0 * hb - b 0 * ha;
   linear_combination a 1 * hb - b 1 * ha; linear_combination b 0 * ha - a 0 * hb]
private lemma mat3_inv {r₀ r₁ r₂ : Fin 3 → ℂ} (hd : (∑ i : Fin 3, r₀ i * cross3 r₁ r₂ i) ≠ 0) : ∃
 φinv : Matrix (Fin 3) (Fin 3) ℂ, φinv * Matrix.of (![r₀, r₁, r₂]) = 1 ∧ Matrix.of (![r₀, r₁, r₂]) *
 φinv = 1 ∧ φinv.mulVec ![0, 0, 1] = (∑ i : Fin 3, r₀ i * cross3 r₁ r₂ i)⁻¹ • cross3 r₀ r₁ := by
 let d := ∑ i, r₀ i * cross3 r₁ r₂ i
 let g := Matrix.of fun i => ![d⁻¹ • cross3 r₁ r₂ i, d⁻¹ • cross3 r₂ r₀ i, d⁻¹ • cross3 r₀ r₁ i]
 have c : d⁻¹ * (r₀ 0 * (r₁ 1 * r₂ 2 - r₁ 2 * r₂ 1) + r₀ 1 * (r₁ 2 * r₂ 0 - r₁ 0 * r₂ 2) +
   r₀ 2 * (r₁ 0 * r₂ 1 - r₁ 1 * r₂ 0)) = 1 := by simpa [d, cross3, c4a_Q] using inv_mul_cancel₀ hd
 have e : Matrix.of (![r₀, r₁, r₂]) * g = 1 := Matrix.ext fun a b => by
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, c4a_Q, g, cross3] <;>
   [linear_combination c; ring; ring; ring; linear_combination c; ring; ring; ring;
    linear_combination c]
 exact ⟨g, c4a_3.1 e, e,
  funext fun i => by fin_cases i <;> simp [g, d, Matrix.mulVec, dotProduct, c4a_Q]⟩
private lemma projMap_matrix {n : ℕ} {M Minv : Matrix (Fin n) (Fin n) ℂ} (hL : Minv * M = 1) {v :
 Fin n → ℂ} (hv : v ≠ 0) : M.mulVec v ≠ 0 := fun h =>
 hv (by rw [← Matrix.one_mulVec v, ← hL, ← c4a_6, h, Matrix.mulVec_zero])
private abbrev c4a_G := @projMap_matrix
private noncomputable def projLin {n : ℕ} (M Minv : Matrix (Fin n) (Fin n) ℂ) (hL : Minv * M = 1) :
 ComplexProj n → ComplexProj n := Quotient.lift (fun v : {x : Fin n → ℂ // x ≠ 0} => projMk
 (M.mulVec v.1) (projMap_matrix hL v.2)) fun a b hab => by
  rcases hab with ⟨u, hu⟩; have hu' : a.1 = (u : ℂ) • b.1 := hu.symm
  exact (projMk_eq_iff _ _).2 ⟨(u : ℂ), u.ne_zero, by rw [hu', Matrix.mulVec_smul]⟩
private lemma projLin_mk {n : ℕ} (M Minv : Matrix (Fin n) (Fin n) ℂ) (hL : Minv * M = 1) {v : Fin n
 → ℂ} (hv : v ≠ 0) : projLin M Minv hL (projMk v hv) = projMk (M.mulVec v) (projMap_matrix hL hv) :=
 rfl
private lemma c4a_L {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) (h : N * M = 1) :
 Continuous (projLin M N h) := continuous_quot_lift _ <| c4a_t
 (M.mulVecLin.toContinuousLinearMap.continuous.comp c4a_x) _
private lemma projLin_leftInv {n : ℕ} (M Minv : Matrix (Fin n) (Fin n) ℂ) (hL : Minv * M = 1) (p :
 ComplexProj n) : projLin Minv M (mul_eq_one_comm.1 hL) (projLin M Minv hL p) = p := by
 rcases c4a_y p with ⟨v, a, rfl⟩
 exact (c4a_b _ a).2 ⟨1, c4a_E, by simp [hL]⟩
private noncomputable def flagW : Bool → Fin 6 → ℕ := fun b k => if b then (if k.1 < 3 then 1 else
 0) else (if k.1 < 3 then 0 else 1)
private noncomputable def fin6L (i : Fin 3) : Fin 6 := ⟨i.1, by omega⟩
private noncomputable def fin6R (i : Fin 3) : Fin 6 := ⟨i.1 + 3, by omega⟩
private noncomputable def pairVec (x y : Fin 3 → ℂ) : Fin 6 → ℂ := fun k => if h : k.1 < 3 then x
 ⟨k.1, h⟩ else y ⟨k.1 - 3, by omega⟩
private lemma pairVec_L (x y : Fin 3 → ℂ) (i : Fin 3) : pairVec x y (fin6L i) = x i := by
 simp [pairVec, fin6L]
private lemma pairVec_R (x y : Fin 3 → ℂ) (i : Fin 3) : pairVec x y (fin6R i) = y i := by
 simp [pairVec, fin6R, show ¬ i.1 + 3 < 3 by omega]
open MvPolynomial Finset in
private lemma eval_smul_flagW {P : MvPolynomial (Fin 6) ℂ} {deg : Bool → ℕ} (hP : IsMultiHomog flagW
 P deg) (cx cy : ℂ) (x y : Fin 3 → ℂ) : MvPolynomial.eval (pairVec (cx • x) (cy • y)) P = cx ^ deg
 true * cy ^ deg false * MvPolynomial.eval (pairVec x y) P := by
 rw [eval_eq', eval_eq', mul_sum]; refine c4a_5 rfl fun u hu => ?_
 have w (b) : (∑ k, u k * flagW b k) = deg b := by
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hP b (mem_support_iff.1 hu)
 have f (k) : pairVec (cx • x) (cy • y) k ^ u k = cx ^ (u k * flagW true k) *
   cy ^ (u k * flagW false k) * pairVec x y k ^ u k := by
  by_cases h : k.1 < 3 <;> simp [pairVec, flagW, h, mul_pow]
 simp only [f, prod_mul_distrib, prod_pow_eq_pow_sum, w]; ring
private def IsFlagAlg (C : Set FlagPt) : Prop := ∃ S : Set (MvPolynomial (Fin 6) ℂ), (∀ P ∈ S, ∃ deg
 : Bool → ℕ, IsMultiHomog flagW P deg) ∧ C = {p | ∀ (x y : Fin 3 → ℂ) (hx : x ≠ 0) (hy : y ≠ 0), p =
 (projMk x hx, projMk y hy) → ∀ P ∈ S, MvPolynomial.eval (pairVec x y) P = 0}
private lemma c4a_q : IsOpenQuotientMap (fun v : c4a_S => projMk v.1 v.2) :=
 ⟨fun p => let ⟨v, h, e⟩ := c4a_y p; ⟨⟨v, h⟩, e⟩,
  c4a_t c4a_x _, fun U hU =>
   isQuotientMap_quot_mk.isOpen_preimage.1 <| by
    convert isOpen_iUnion fun c : ℂˣ => hU.preimage ((c4a_x.const_smul
     (c : ℂ)).subtype_mk fun v : c4a_S => smul_ne_zero c.ne_zero v.2) using 1
    ext ⟨v, hv⟩; exact ⟨fun ⟨⟨w, hw⟩, m, e⟩ => by
     rcases (c4a_b hw hv).1 e with ⟨c, hc, ce⟩
     exact c4a_R.2 ⟨.mk0 c hc,
      show (⟨c • v, _⟩ : c4a_S) ∈ U from (Subtype.ext ce : (⟨w, hw⟩ : c4a_S) = ⟨c • v, _⟩) ▸ m⟩,
     fun h => by
     rcases c4a_R.1 h with ⟨c, m⟩; exact ⟨_, m, (c4a_b _ hv).2 ⟨c, c.ne_zero, rfl⟩⟩⟩⟩
private lemma isOpenQuotMap_flag : IsOpenQuotientMap (fun ab : {x : Fin 3 → ℂ // x ≠ 0} × {y : Fin 3
 → ℂ // y ≠ 0} => (projMk ab.1.1 ab.1.2, projMk ab.2.1 ab.2.2)) := c4a_q.prodMap c4a_q
private lemma isOpen_flagPt_iff {U : Set FlagPt} : IsOpen U ↔ IsOpen {ab : {x : Fin 3 → ℂ // x ≠ 0}
 × {y : Fin 3 → ℂ // y ≠ 0} | (projMk ab.1.1 ab.1.2, projMk ab.2.1 ab.2.2) ∈ U} :=
 isOpenQuotMap_flag.isQuotientMap.isOpen_preimage.symm
private lemma c4a_sp {P : c4a_P (Fin 6)} {d} {x y x' y' : c4a_V} {hx hy hx' hy'}
 (hd : IsMultiHomog flagW P d)
 (e : (projMk x hx, projMk y hy) = (projMk x' hx', projMk y' hy'))
 (h0 : MvPolynomial.eval (pairVec x y) P = 0) : MvPolynomial.eval (pairVec x' y') P = 0 := by
 rcases (c4a_b hx' hx).1 (c4a_1 e).symm with ⟨_, -, rfl⟩
 rcases (c4a_b hy' hy).1 (c4a_2 e).symm with ⟨_, -, rfl⟩
 rw [eval_smul_flagW hd, h0, mul_zero]
open MvPolynomial in
private lemma isFlagAlg_isClosed {C : Set FlagPt} (hC : IsFlagAlg C) : IsClosed C := by
 rcases hC with ⟨S, c, rfl⟩; rw [← isOpen_compl_iff, isOpen_flagPt_iff]
 have f : Continuous fun ab : c4a_S × c4a_S => pairVec ab.1.1 ab.2.1 := continuous_pi fun k => by
  by_cases h : k.1 < 3 <;> simp only [pairVec, h, ↓reduceDIte]
  · exact (continuous_apply _).comp (c4a_x.comp continuous_fst)
  · exact (continuous_apply _).comp (c4a_x.comp continuous_snd)
 have g (P : c4a_P (Fin 6)) : Continuous fun v => eval v P := by
  induction P using MvPolynomial.induction_on with
  | C => simp only [eval_C]; exact continuous_const
  | add _ _ a b => simp only [map_add]; exact a.add b
  | mul_X _ i a => simp only [map_mul, eval_X]; exact a.mul (continuous_apply i)
 convert isOpen_biUnion fun P (_ : P ∈ S) => isOpen_ne.preimage ((g P).comp f) using 1
 exact Set.ext fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ => by
  simp only [Set.mem_compl_iff, c4a_R, exists_prop]
  exact ⟨fun n => by_contra fun a => n fun _ _ _ _ e P m => let ⟨_, d⟩ := c P m
  c4a_sp d e (c4a_v.1 fun u => a ⟨P, m, u⟩), fun ⟨P, m, u⟩ a => u (a x y hx hy rfl P m)⟩
private lemma isFlagAlg_isCompact {C : Set FlagPt} (hC : IsFlagAlg C) : IsCompact C :=
 ((isCompact_complexProj 2).prod (isCompact_complexProj 2)).of_isClosed_subset
  (isFlagAlg_isClosed hC) fun _ _ => ⟨trivial, trivial⟩
private structure FlagChart (C : Set FlagPt) (p : FlagPt) (V : Set ℂ)
 (X Y : ℂ → Fin 3 → ℂ) : Prop where
 hV : IsOpen V
 h0 : (0 : ℂ) ∈ V
 hdX : DifferentiableOn ℂ X V
 hdY : DifferentiableOn ℂ Y V
 hX : ∀ z ∈ V, X z ≠ 0
 hY : ∀ z ∈ V, Y z ≠ 0
 hp : (projMk (X 0) (hX 0 h0), projMk (Y 0) (hY 0 h0)) = p
 himm : ∀ z ∈ V, (¬ ∃ c : ℂ, deriv X z = c • X z) ∨ (¬ ∃ c : ℂ, deriv Y z = c • Y z)
 hinc : ∀ z ∈ V, (∑ i : Fin 3, X z i * Y z i) = 0
 hleg : ∀ z ∈ V, (∑ i : Fin 3, Y z i * deriv X z i) = 0
 injOn : ∀ (z₁ : ℂ) (hz₁ : z₁ ∈ V) (z₂ : ℂ) (hz₂ : z₂ ∈ V),
  (projMk (X z₁) (hX z₁ hz₁), projMk (Y z₁) (hY z₁ hz₁)) =
   (projMk (X z₂) (hX z₂ hz₂), projMk (Y z₂) (hY z₂ hz₂)) → z₁ = z₂
 open_map : ∀ W, IsOpen W → W ⊆ V → ∃ U : Set FlagPt, IsOpen U ∧
  {q | ∃ (z : ℂ) (hz : z ∈ V), z ∈ W ∧ q = (projMk (X z) (hX z hz), projMk (Y z) (hY z hz))} = C ∩ U
private lemma c4a_N {V z} {G : ℂ → c4a_V} (hV : IsOpen V) (hz : z ∈ V)
 (hd : DifferentiableOn ℂ G V) i : HasDerivAt (G · i) (deriv G z i) z :=
 hasDerivAt_coord (hd.differentiableAt (hV.mem_nhds hz)) i
private lemma c4a_dq {V z} {G : ℂ → c4a_V} (hV : IsOpen V) (hz : z ∈ V)
 (hd : DifferentiableOn ℂ G V) k j (h : G z j ≠ 0) :
 HasDerivAt (fun w => G w k / G w j) ((deriv G z k * G z j - G z k * deriv G z j) / G z j ^ 2) z :=
 (c4a_N hV hz hd k).div (c4a_N hV hz hd j) h
private lemma c4a_u {C p V X Y} (c : FlagChart C p V X Y) : V ∈ nhds 0 := c.hV.mem_nhds c.h0
private lemma c4a_O {C p V X Y} (c : FlagChart C p V X Y) (i : Fin 3) :
 c4a_A (fun z => X z i) 0 := c4a_i' c.hV c.h0 c.hdX i
private lemma FlagChart.mapsTo {C : Set FlagPt} {p : FlagPt} {V : Set ℂ} {X Y : ℂ → Fin 3 → ℂ} (hc :
 FlagChart C p V X Y) {z : ℂ} (hz : z ∈ V) : (projMk (X z) (hc.hX z hz), projMk (Y z) (hc.hY z hz))
 ∈ C := by
 rcases hc.open_map V hc.hV Set.Subset.rfl with ⟨_, -, h⟩
 exact ((c4a_I.1 h _).1 ⟨z, hz, hz, rfl⟩).1
private lemma FlagChart.hlegY {C : Set FlagPt} {p : FlagPt} {V : Set ℂ} {X Y : ℂ → Fin 3 → ℂ} (hc :
 FlagChart C p V X Y) {z : ℂ} (hz : z ∈ V) : (∑ i : Fin 3, X z i * deriv Y z i) = 0 := by
 have h := ((hasDerivAt_const z 0).congr_of_eventuallyEq (c4a_0 (hc.hV.mem_nhds hz)
  hc.hinc)).unique (HasDerivAt.fun_sum fun i _ =>
   (c4a_N hc.hV hz hc.hdX i).fun_mul (c4a_N hc.hV hz hc.hdY i))
 rw [Finset.sum_add_distrib, show (∑ i, deriv X z i * Y z i) = 0 by
  simpa only [mul_comm] using hc.hleg z hz, zero_add] at h; exact h.symm
private lemma FlagChart.shift {C : Set FlagPt} {p : FlagPt} {V : Set ℂ} {X Y : ℂ → Fin 3 → ℂ} (hc :
 FlagChart C p V X Y) {z₀ : ℂ} (hz₀ : z₀ ∈ V) : FlagChart C (projMk (X z₀) (hc.hX z₀ hz₀), projMk (Y
 z₀) (hc.hY z₀ hz₀)) {w : ℂ | z₀ + w ∈ V} (fun w => X (z₀ + w)) (fun w => Y (z₀ + w)) :=
 have d := (differentiable_id.const_add z₀).differentiableOn
 { hV := hc.hV.preimage (continuous_const_add z₀), h0 := by simpa using hz₀
   hdX := hc.hdX.comp d fun _ h => h, hdY := hc.hdY.comp d fun _ h => h, hp := by simp_rw [add_zero]
   hX := fun _ => hc.hX _, hY := fun _ => hc.hY _, hinc := fun _ => hc.hinc _
   himm := fun _ h => by simpa only [deriv_comp_const_add] using hc.himm _ h
   hleg := fun _ h => by simpa only [deriv_comp_const_add] using hc.hleg _ h
   injOn := fun _ a _ b e => add_left_cancel (hc.injOn _ a _ b e)
   open_map := fun W hW s => by
    have o : IsOpen ((z₀ + ·) '' W) := by
     convert hW.preimage (continuous_const_add (-z₀)) using 1; ext; simp
    rcases hc.open_map _ o (by rintro _ ⟨_, m, rfl⟩; exact s m) with ⟨U, c, e⟩
    exact ⟨U, c, e ▸ Set.ext fun _ => ⟨by rintro ⟨w, a, b, rfl⟩; exact ⟨_, a, ⟨w, b, rfl⟩, rfl⟩,
     by rintro ⟨_, a, ⟨w, b, rfl⟩, rfl⟩; exact ⟨w, a, b, rfl⟩⟩⟩ }
private noncomputable def flagChartMap (p : FlagPt) (V : Set ℂ) (X Y : ℂ → Fin 3 → ℂ) (z : ℂ) :
 FlagPt := by
 classical exact if h : z ∈ V ∧ X z ≠ 0 ∧ Y z ≠ 0 then (projMk (X z) h.2.1, projMk (Y z) h.2.2)
  else let _ := p; let u : (![1, 0, 0] : c4a_V) ≠ 0 := (c4a_E <| congr_fun · 0)
   (projMk _ u, projMk _ u)
private lemma flagChartMap_eq {C : Set FlagPt} {p : FlagPt} {V : Set ℂ} {X Y : ℂ → Fin 3 → ℂ} (hc :
 FlagChart C p V X Y) {z : ℂ} (hz : z ∈ V) : flagChartMap p V X Y z = (projMk (X z) (hc.hX z hz),
 projMk (Y z) (hc.hY z hz)) := by
 classical exact dif_pos ⟨hz, hc.hX z hz, hc.hY z hz⟩
private noncomputable abbrev c4a_f := flagChartMap
private abbrev c4a_a := @flagChartMap_eq
private lemma FlagChart.continuousOn {C : Set FlagPt} {p : FlagPt} {V : Set ℂ} {X Y : ℂ → Fin 3 → ℂ}
 (hc : FlagChart C p V X Y) : ContinuousOn (flagChartMap p V X Y) V :=
 continuousOn_iff_continuous_domRestrict.2 <|
  ((c4a_t hc.hdX.continuousOn.domRestrict fun z => hc.hX z.1 z.2).prodMk
   (c4a_t hc.hdY.continuousOn.domRestrict fun z => hc.hY z.1 z.2)).congr
   fun z => (c4a_a hc z.2).symm
private lemma FlagChart.rsChart {C : Set FlagPt} {p : FlagPt} {V : Set ℂ} {X Y : ℂ → Fin 3 → ℂ} (hc
 : FlagChart C p V X Y) : RSChart C p V (flagChartMap p V X Y) :=
 { isOpen_V := hc.hV, zero_mem := hc.h0, continuousOn := hc.continuousOn
   mapsTo := fun _ h => (c4a_a hc h).symm ▸ hc.mapsTo h
   map_zero := (c4a_a hc hc.h0).trans hc.hp
   injOn := fun _ a _ b e =>
    hc.injOn _ a _ b ((c4a_a hc a).symm.trans (e.trans (c4a_a hc b)))
   isOpen_image := fun W hW s => let ⟨U, hU, e⟩ := hc.open_map W hW s
    ⟨U, hU, e ▸ Set.ext fun _ =>
     ⟨by rintro ⟨z, m, rfl⟩; exact ⟨z, s m, m, c4a_a hc (s m)⟩,
      by rintro ⟨z, a, m, rfl⟩; exact ⟨z, m, c4a_a hc a⟩⟩⟩ }
private lemma c4a_bl {C p V X Y} (c : FlagChart C p V X Y) {r} (hr : 0 < r) (s : c4a_B r ⊆ V) :
 ∃ U, IsOpen U ∧ p ∈ U ∧ ∀ q ∈ C, q ∈ U → ∃ z ∈ c4a_B r, c4a_f p V X Y z = q :=
 let ⟨U, hU, e⟩ := c.rsChart.isOpen_image _ c4a_F s
 ⟨U, hU, ((c4a_I.1 e p).1 ⟨0, c4a_T hr, c.rsChart.map_zero⟩).2,
  fun q hq m => (c4a_I.1 e q).2 ⟨hq, m⟩⟩
private lemma FlagChart.transition {C : Set FlagPt} {p : FlagPt} {V₁ V₂ : Set ℂ} {X₁ Y₁ X₂ Y₂ : ℂ →
 Fin 3 → ℂ} (hc₁ : FlagChart C p V₁ X₁ Y₁) (hc₂ : FlagChart C p V₂ X₂ Y₂) : ∃ (W : Set ℂ) (τ : ℂ →
 ℂ), IsOpen W ∧ (0 : ℂ) ∈ W ∧ W ⊆ V₁ ∧ DifferentiableOn ℂ τ W ∧ τ 0 = 0 ∧ deriv τ 0 ≠ 0 ∧ ∀ z ∈ W, τ
 z ∈ V₂ ∧ flagChartMap p V₁ X₁ Y₁ z = flagChartMap p V₂ X₂ Y₂ (τ z) := by
 have G {A B F1 G1 F2 G2} (h1 : FlagChart C p A F1 G1) (h2 : FlagChart C p B F2 G2) {P Q : ℂ →
   c4a_V} (d1 : DifferentiableOn ℂ P A)
   (d2 : DifferentiableOn ℂ Q B) (q0 : Q 0 ≠ 0) (im : ¬∃ c : ℂ, deriv Q 0 = c • Q 0)
   (pr : ∀ z ∈ A, ∀ w ∈ B, c4a_f p A F1 G1 z = c4a_f p B F2 G2 w → ∃ c : ℂ, c ≠ 0 ∧ P z = c • Q w) :
   ∃ W t, IsOpen W ∧ 0 ∈ W ∧ W ⊆ A ∧ c4a_A t 0 ∧ DifferentiableOn ℂ t W ∧ t 0 = 0 ∧
    ∀ z ∈ W, t z ∈ B ∧ c4a_f p A F1 G1 z = c4a_f p B F2 G2 (t z) := by
  rcases c4a_D.1 q0 with ⟨j, i⟩
  have ⟨k, hk⟩ : ∃ k, deriv Q 0 k * Q 0 j - Q 0 k * deriv Q 0 j ≠ 0 := by_contra fun h =>
   im ⟨deriv Q 0 j / Q 0 j, funext fun k => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff i]
    linear_combination c4a_v.1 fun n => h ⟨k, n⟩⟩
  have I := c4a_i' h2.hV h2.h0 d2; have J := c4a_i' h1.hV h1.h0 d1
  rcases c4a_li (((I k).div (I j) i).sub c4a_H) (sub_self _)
   (((c4a_dq h2.hV h2.h0 d2 k j i).sub_const _).deriv.trans_ne (div_ne_zero hk (c4a_J 2 i)))
   with ⟨g, E, g0, hL, -⟩
  rcases c4a_n (c4a_h hL (c4a_u h2)) with ⟨r, hr, q⟩
  rcases pr 0 h1.h0 0 h2.h0 (h1.rsChart.map_zero.trans h2.rsChart.map_zero.symm) with ⟨s, L, S⟩
  let f z := P z k / P z j - Q 0 k / Q 0 j
  have N : f 0 = 0 := by simp [f, S, c4a_X _ _ L]
  have d := c4a_i E (((J k).div (J j) (S.symm ▸ c4a_w L i)).sub c4a_H) N
  rcases c4a_bl h2 hr (fun _ h => (q h).2) with ⟨U, o, m, Z⟩
  rcases c4a_n (c4a_h (c4a_u h1) (c4a_h ((h1.continuousOn.continuousAt (c4a_u h1)).eventually
   (o.mem_nhds (h1.rsChart.map_zero.symm ▸ m))) d.eventually_analyticAt)) with ⟨r1, D, l⟩
  refine ⟨c4a_B r1, g ∘ f, c4a_F, c4a_T D, fun _ h => (l h).1, d,
   fun _ h => (l h).2.2.differentiableAt.differentiableWithinAt, by simp [N, g0], fun z hz => ?_⟩
  rcases Z _ (h1.rsChart.mapsTo z (l hz).1) (l hz).2.1 with ⟨w, y, e⟩
  rcases pr z (l hz).1 w (q y).2 e.symm with ⟨c, hc, ce⟩
  have u : (g ∘ f) z = w := by simpa [f, ce, c4a_X _ _ hc] using (q y).1
  exact ⟨u.symm ▸ (q y).2, u.symm ▸ e.symm⟩
 have M {A B F1 G1 F2 G2} (a : FlagChart C p A F1 G1) (b : FlagChart C p B F2 G2) :=
  (b.himm 0 b.h0).elim (G a b a.hdX b.hdX (b.hX 0 b.h0) · fun _ u _ v e => (c4a_b _ _).1
   (c4a_1 ((c4a_a a u).symm.trans (e.trans (c4a_a b v))))) (G a b a.hdY b.hdY (b.hY 0 b.h0) ·
   fun _ u _ v e => (c4a_b _ _).1 (c4a_2 ((c4a_a a u).symm.trans (e.trans (c4a_a b v)))))
 rcases M hc₁ hc₂ with ⟨W1, t, K, F, H, d, dt, x, R⟩
 rcases M hc₂ hc₁ with ⟨W2, g, o2, T, -, E, -, -, O⟩
 refine ⟨W1, t, K, F, H, dt, x, right_ne_zero_of_mul (a := deriv g (t 0)) ?_, R⟩
 have iv : g ∘ t =ᶠ[nhds 0] id := (c4a_h (K.mem_nhds F) (c4a_K d.continuousAt x
  (o2.mem_nhds T))).mono fun z ⟨a, b⟩ =>
   hc₁.rsChart.injOn (O _ b).1 (H a) ((O _ b).2.symm.trans (R z a).2.symm)
 rw [← ((x.symm ▸ E : c4a_A g (t 0)).differentiableAt.hasDerivAt.comp 0
  d.differentiableAt.hasDerivAt).deriv, iv.deriv_eq, deriv_id]; exact c4a_E
private noncomputable def flagRS {C : Set FlagPt} (halg : IsFlagAlg C) (hconn : IsConnected C)
 (hch : ∀ p ∈ C, ∃ V X Y, FlagChart C p V X Y) : CompactRS FlagPt C where
 isCompact := isFlagAlg_isCompact halg
 isConnected := hconn
 atlas := fun p V ι => ∃ X Y, FlagChart C p V X Y ∧ ι = flagChartMap p V X Y
 chart_spec := by rintro _ _ _ _ ⟨_, _, c, rfl⟩; exact c.rsChart
 chart_exists := fun p h => let ⟨V, X, Y, c⟩ := hch p h; ⟨V, _, X, Y, c, rfl⟩
 chart_shift := by
  rintro _ _ _ _ ⟨_, _, c, rfl⟩ _ h; exact ⟨_, _, (flagChartMap_eq c h).symm ▸ c.shift h, rfl⟩
 chart_transition := by rintro _ _ _ _ _ _ ⟨_, _, a, rfl⟩ ⟨_, _, b, rfl⟩; exact a.transition b
private lemma c4a_U {C p V X Y} (c : FlagChart C p V X Y) (r : c4a_V) :
 c4a_A (fun w => ∑ i, r i * X w i) 0 :=
 Finset.univ.analyticAt_fun_sum fun i _ => c4a_H.mul (c4a_O c i)
private lemma c4a_7 {V z} {X : ℂ → c4a_V} (hV : IsOpen V) (hz : z ∈ V)
 (hd : DifferentiableOn ℂ X V) (r : c4a_V) :
 HasDerivAt (fun w => ∑ i, r i * X w i) (∑ i, r i * deriv X z i) z :=
 HasDerivAt.fun_sum fun i _ => (c4a_N hV hz hd i).const_mul (r i)
private lemma flagLin₁_ord {C : Set FlagPt} (halg : IsFlagAlg C) (hconn : IsConnected C) (hch : ∀ p
 ∈ C, ∃ V X Y, FlagChart C p V X Y) {r : Fin 3 → ℂ} (hnz : ∃ (x y : Fin 3 → ℂ) (hx : x ≠ 0) (hy : y
 ≠ 0), (projMk x hx, projMk y hy) ∈ C ∧ (∑ i : Fin 3, r i * x i) ≠ 0) : ∃ (ord : FlagPt → ℕ) (F :
 Finset FlagPt), (∀ p ∈ C, ∀ V X Y, FlagChart C p V X Y → analyticOrderAt (fun z => ∑ i : Fin 3, r i
 * X z i) 0 = (ord p : ℕ∞)) ∧ (F : Set FlagPt) = {p ∈ C | 0 < ord p} ∧ (∀ p ∈ C, 0 < ord p ↔ p.1 ∈
 projLine r) := by
 let R := flagRS halg hconn hch; let L (v : c4a_V) := ∑ i, r i * v i
 have oe {p A M N B P Q} (a : FlagChart C p A M N) (b : FlagChart C p B P Q) :
   c4a_o (L ∘ M) 0 = c4a_o (L ∘ P) 0 := by
  rcases a.transition b with ⟨W, t, hW, zW, sW, dt, Z, t', et⟩
  have k := dt.analyticAt (hW.mem_nhds zW); rcases c4a_D.1 (b.hX 0 b.h0) with ⟨j, hj⟩
  have H := c4a_i (c4a_O b j) k Z; have D := c4a_O a j; have I := c4a_U b r
  have ev := analyticOrderAt_congr (f := ((fun z => P z j) ∘ t) * (L ∘ M))
   (g := (fun z => M z j) * ((L ∘ P) ∘ t)) <| c4a_0 (hW.mem_nhds zW) fun z hz => by
    have w := (c4a_pw _ _).1 (c4a_1 ((c4a_a a (sW hz)).symm.trans
     ((et z hz).2.trans (c4a_a b (et z hz).1))))
    simp only [Pi.mul_apply, Function.comp_apply, L, Finset.mul_sum]
    exact c4a_5 rfl fun i _ => by linear_combination r i * w i j
  rcases (c4a_b _ _).1 (c4a_1 (a.hp.trans b.hp.symm)) with ⟨c, hc, e⟩
  rwa [analyticOrderAt_mul (g := L ∘ M) H (c4a_U a r),
   analyticOrderAt_mul D (c4a_i (g := L ∘ P) I k Z),
   H.analyticOrderAt_eq_zero.2 (by simpa [Z] using hj),
   D.analyticOrderAt_eq_zero.2 (e.symm ▸ c4a_w hc hj), zero_add, zero_add,
   analyticOrderAt_comp_bihol (f := L ∘ P) I k Z t'] at ev
 have ib {p V X Y} (c : FlagChart C p V X Y) (h : c4a_o (L ∘ X) 0 ≠ ⊤) :=
  c4a_n (c4a_h (c4a_u c) (c4a_pc (c4a_U c r) h))
 have nt {J U E G} (K : J ∈ C) (O : FlagChart C J U E G) (k : c4a_o (L ∘ E) 0 = ⊤) :
   False := by
  have T := R.eq_of_locally_const (S := {p ∈ C | ∃ V X Y, FlagChart C p V X Y ∧
   c4a_o (L ∘ X) 0 = ⊤}) (fun _ h => h.1) ⟨J, K, _, _, _, O, k⟩ fun p m => by
    rcases hch p m with ⟨V, X, Y, c⟩; refine ⟨V, _, ⟨X, Y, c, rfl⟩, ?_⟩
    by_cases h : c4a_o (L ∘ X) 0 = ⊤
    · rcases c4a_n (c4a_h (c4a_u c) (c4a_C.1 h)) with ⟨e, n, b⟩
      exact ⟨c4a_B e, c4a_F, c4a_T n, fun _ u => (b u).1, Or.inl fun z hz =>
       ⟨c.rsChart.mapsTo z (b hz).1, _, _, _, (c4a_a c (b hz).1).symm ▸ c.shift (b hz).1, c4a_C.2
        <| ((continuous_const_add z).continuousAt.eventually (show c4a_B e ∈ nhds (z + 0) by
         simpa using c4a_F.mem_nhds hz)).mono fun _ u => (b u).2⟩⟩
    · rcases ib c h with ⟨e, n, b⟩; refine ⟨c4a_B e, c4a_F, c4a_T n,
       fun _ u => (b u).1, Or.inr fun z hz ⟨_, _, _, _, d, t⟩ => ?_⟩
      by_cases z0 : z = 0
      · rw [z0, c.rsChart.map_zero] at d; exact h ((oe c d).trans t)
      · rw [c4a_a c (b hz).1] at d
        exact (b hz).2 z0
         (by simpa [L] using (c4a_C.1 ((oe (c.shift (b hz).1) d).trans t)).self_of_nhds)
  rcases hnz with ⟨x, _, hx, _, xy, rx⟩; rcases (T.symm ▸ xy).2 with ⟨_, _, _, c, t⟩
  rcases (c4a_b _ hx).1 (c4a_1 c.hp) with ⟨s, s0, e⟩
  exact c4a_w s0 rx
   (by simpa only [Function.comp_apply, L, e, c4a_m] using (c4a_C.1 t).self_of_nhds)
 classical
 choose _ Xc _ cc using fun p : C => hch p.1 p.2
 let o p := if h : p ∈ C then analyticOrderNatAt (L ∘ Xc ⟨p, h⟩) 0 else 0
 have ho p (hp : p ∈ C) V X Y (c : FlagChart C p V X Y) : c4a_o (L ∘ X) 0 = o p := by
  simpa only [o, dif_pos hp] using
   (oe c (cc ⟨p, hp⟩)).trans (Nat.cast_analyticOrderNatAt (nt hp (cc ⟨p, hp⟩))).symm
 have hi p (hp : p ∈ C) : 0 < o p ↔ p.1 ∈ projLine r := by
  rcases hch p hp with ⟨V, X, Y, c⟩; have h := (c4a_U c r).analyticOrderAt_ne_zero
  change c4a_o (L ∘ X) 0 ≠ 0 ↔ L (X 0) = 0 at h; rw [ho p hp V X Y c] at h; norm_cast at h
  exact ⟨fun u => c.hp ▸ c4a_l (c.hX 0 c.h0) (h.1 u.ne'),
   fun l => Nat.pos_of_ne_zero (h.2 (l _ _ (c4a_1 c.hp)))⟩
 rcases R.finite_of_isolated (S := {p ∈ C | 0 < o p}) (fun _ h => h.1) (fun p hp => by
  rcases hch p hp with ⟨V, X, Y, c⟩; rcases ib c (nt hp c) with ⟨e, n, b⟩
  exact ⟨V, _, ⟨X, Y, c, rfl⟩, c4a_B e, c4a_F, c4a_T n, fun _ h => (b h).1,
   fun z hz z0 ⟨q, qo⟩ => (b hz).2 z0 (((hi _ q).1 qo) _ _
    (c4a_1 (c4a_a c (b hz).1)).symm)⟩) with ⟨F, hF⟩
 exact ⟨o, F, ho, hF, hi⟩
private structure FlagCurve (C : Set FlagPt) (a b : ℕ) (K : ℤ) : Prop where
 alg : IsFlagAlg C
 conn : IsConnected C
 chart : ∀ p ∈ C, ∃ V X Y, FlagChart C p V X Y
 canon : ∃ (η : RSMeroOneForm (flagRS alg conn chart)) (F : Finset FlagPt),
  (F : Set FlagPt) = {p ∈ C | η.ord p ≠ 0} ∧ (∑ p ∈ F, η.ord p) = K
 deg₁ : ∃ r : Fin 3 → ℂ,
  (∃ (x y : Fin 3 → ℂ) (hx : x ≠ 0) (hy : y ≠ 0),
   (projMk x hx, projMk y hy) ∈ C ∧ (∑ i : Fin 3, r i * x i) ≠ 0) ∧
  ∀ (ord : FlagPt → ℕ) (F : Finset FlagPt),
   (∀ p ∈ C, ∀ V X Y, FlagChart C p V X Y →
    analyticOrderAt (fun z => ∑ i : Fin 3, r i * X z i) 0 = (ord p : ℕ∞)) →
   (F : Set FlagPt) = {p ∈ C | 0 < ord p} → (∑ p ∈ F, ord p) = a
 deg₂ : ∃ c : Fin 3 → ℂ,
  (∃ (x y : Fin 3 → ℂ) (hx : x ≠ 0) (hy : y ≠ 0),
   (projMk x hx, projMk y hy) ∈ C ∧ (∑ i : Fin 3, c i * y i) ≠ 0) ∧
  ∀ (ord : FlagPt → ℕ) (F : Finset FlagPt),
   (∀ p ∈ C, ∀ V X Y, FlagChart C p V X Y →
    analyticOrderAt (fun z => ∑ i : Fin 3, c i * Y z i) 0 = (ord p : ℕ∞)) →
   (F : Set FlagPt) = {p ∈ C | 0 < ord p} → (∑ p ∈ F, ord p) = b
private lemma FlagCurve.inc {C : Set FlagPt} {a b : ℕ} {K : ℤ} (hC : FlagCurve C a b K) {x y : Fin 3
 → ℂ} {hx : x ≠ 0} {hy : y ≠ 0} (hp : (projMk x hx, projMk y hy) ∈ C) : (∑ i : Fin 3, x i * y i) = 0
 := by
 rcases hC.chart _ hp with ⟨_, _, _, c⟩
 rcases (c4a_b hx _).1 (c4a_1 c.hp).symm with ⟨_, -, rfl⟩
 rcases (c4a_b hy _).1 (c4a_2 c.hp).symm with ⟨_, -, rfl⟩
 simp only [Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm, ← Finset.mul_sum, c.hinc 0 c.h0, mul_zero]
open Finset in
private lemma FlagCurve.lin₁_deg {C : Set FlagPt} {a b : ℕ} {K : ℤ} (hC : FlagCurve C a b K) {r :
 Fin 3 → ℂ} (hnz : ∃ (x y : Fin 3 → ℂ) (hx : x ≠ 0) (hy : y ≠ 0), (projMk x hx, projMk y hy) ∈ C ∧
 (∑ i : Fin 3, r i * x i) ≠ 0) : ∃ (ord : FlagPt → ℕ) (F : Finset FlagPt), (∀ p ∈ C, ∀ V X Y,
 FlagChart C p V X Y → analyticOrderAt (fun z => ∑ i : Fin 3, r i * X z i) 0 = (ord p : ℕ∞)) ∧ (F :
 Set FlagPt) = {p ∈ C | 0 < ord p} ∧ (∀ p ∈ C, 0 < ord p ↔ p.1 ∈ projLine r) ∧ (∑ p ∈ F, ord p) = a
 := by
 have l {s} := flagLin₁_ord hC.alg hC.conn hC.chart (r := s); rcases hC.deg₁ with ⟨w, N, E⟩
 rcases l hnz with ⟨o, F, J, L, M⟩; rcases l N with ⟨A, B, f, d, -⟩
 refine ⟨o, F, J, L, M, ?_⟩
 let H : ComplexProj 3 → ℂ := Quotient.lift (fun v : c4a_S => (∑ i, r i * v.1 i) /
  ∑ i, w i * v.1 i) fun u v ⟨c, e⟩ => by
   have P : u.1 = (c : ℂ) • v.1 := e.symm
   change (∑ i, r i * u.1 i) / _ = _; rw [P, c4a_m, c4a_m, c4a_X _ _ c.ne_zero]
 have I {s : c4a_V} {n : ℕ} {p V X Y} (c : FlagChart C p V X Y)
   (e : analyticOrderAt (fun z => ∑ i, s i * X z i) 0 = n) :
   IsMeroNFAt (fun z => ∑ i, s i * X z i) n :=
  (show analyticOrderNatAt (fun z => ∑ i, s i * X z i) 0 = n by rw [analyticOrderNatAt, e]; rfl) ▸
   isMeroNFAt_of_analytic (c4a_U c s) (e ▸ ENat.natCast_ne_top n)
 rcases ((flagRS hC.alg hC.conn hC.chart).mero_deg_zero_and_liouville (H ∘ Prod.fst)
  (fun p => (o p : ℤ) - A p) fun p m => by
   rcases hC.chart p m with ⟨V, X, Y, c⟩
   rcases isMeroNFAt_div (I c (J p m V X Y c)) (I c (f p m V X Y c)) with ⟨u, O, t, v⟩
   exact ⟨V, _, ⟨X, Y, c, rfl⟩, u, O, t, (v.and (nhdsWithin_le_nhds (c4a_u c))).mono
    fun _ ⟨a, b⟩ => by dsimp [c4a_f]; rwa [c4a_a c b]⟩).1 with ⟨D, k, q⟩
 classical
 let S := D ∪ (F ∪ B)
 have j {G} {g : FlagPt → ℤ} (s : G ⊆ S) (m : ∀ p ∈ C, g p ≠ 0 → p ∈ G) :
   (∑ p ∈ G, g p) = ∑ p ∈ S, g p := sum_subset s fun p h n => c4a_v.1 fun u => n <| m p
  ((mem_union.1 h).elim (fun x => (c4a_4 k x).1) fun x => (mem_union.1 x).elim
   (fun y => (c4a_4 L y).1) fun y => (c4a_4 d y).1) u
 rw [j subset_union_left fun _ h u => c4a_9 k ⟨h, u⟩, sum_sub_distrib,
  ← j (subset_union_left.trans subset_union_right) fun _ h u => c4a_9 L ⟨h, by omega⟩,
  ← j (subset_union_right.trans subset_union_right) fun _ h u => c4a_9 d ⟨h, by omega⟩,
  ← Nat.cast_sum, ← Nat.cast_sum, E A B f d, c4a_z] at q; exact_mod_cast q
private lemma c4a_d {C p V X Y} (hp : p ∈ C) (c : FlagChart C p V X Y)
 (im : ¬∃ s : ℂ, deriv X 0 = s • X 0) {r : c4a_V} (hr : r ≠ 0) (h1 : (∑ i, r i * X 0 i) = 0)
 (h2 : (∑ i, r i * deriv X 0 i) = 0) : projMk r hr ∈ Prod.snd '' C :=
 have mc {u v : c4a_V} : (∑ i, u i * v i) = 0 → (∑ i, v i * u i) = 0 := by simp [mul_comm]
 ⟨p, hp, c.hp ▸ (projMk_eq_cross3 (hc := c4a_cr (c.hX 0 c.h0) im) (c.hinc 0 c.h0)
  (mc (c.hleg 0 c.h0))).trans (projMk_eq_cross3 (mc h1) (mc h2)).symm⟩
private lemma c4a_e {C : Set FlagPt} {a b K} (hC : FlagCurve C a b K) (ha : 1 ≤ a) :
 ∃ r x y hx hy,
  (projMk x hx, projMk y hy) ∈ C ∧ (∑ i, r i * x i) ≠ 0 ∧ ∃ p ∈ C, p.1 ∈ projLine r ∧ ∃ n : ℕ,
   ∀ V X Y, FlagChart C p V X Y → c4a_o (fun z => ∑ i, r i * X z i) 0 = n := by
 rcases hC.deg₁ with ⟨r, ⟨x, y, hx, hy, m, d⟩, hs⟩
 rcases flagLin₁_ord hC.alg hC.conn hC.chart ⟨x, y, hx, hy, m, d⟩ with ⟨o, F, f, g, l⟩
 have ⟨p, hp⟩ : F.Nonempty := Finset.nonempty_of_ne_empty fun e => by
  have := hs o F f g; simp [e] at this; omega
 rcases c4a_4 g hp with ⟨c, u⟩; exact ⟨r, x, y, hx, hy, m, d, p, c, (l p c).1 u, o p, f p c⟩
open Metric in
private lemma c4a_qd {C p V X Y i} (c : FlagChart C p V X Y) (hi : X 0 i ≠ 0) {r : c4a_V}
 (h0 : (∑ k, r k * X 0 k) = 0) {n : ℕ} (ho : c4a_o (fun z => ∑ k, r k * X z k) 0 = n) : ∃ e > 0,
  ∀ ⦃z⦄, z ∈ c4a_B e → z ∈ V ∧ X z i ≠ 0 ∧
   (z ≠ 0 → deriv (fun w => (∑ k, r k * X w k) / X w i) z ≠ 0) :=
 let q w := (∑ k, r k * X w k) / X w i
 have hq : c4a_A q 0 := (c4a_U c r).div (c4a_O c i) hi
 have xi := (c4a_O c i).continuousAt.eventually_ne hi
 c4a_n <| c4a_h (c4a_u c) <| c4a_h xi <| c4a_pc hq.deriv fun t => ENat.natCast_ne_top n <|
  ho.symm.trans <| c4a_C.2 <|
  let ⟨e, he, b⟩ := c4a_n (c4a_h (c4a_C.1 t) hq.eventually_analyticAt)
  (c4a_h (c4a_0 (Metric.ball_mem_nhds 0 he) fun z hz => (convex_ball 0 e
   ).is_const_of_fderivWithin_eq_zero (fun _ h => (b h).2.differentiableAt.differentiableWithinAt)
   (fun _ h => by rw [fderivWithin_eq_fderiv (c4a_F.uniqueDiffWithinAt h)
    (b h).2.differentiableAt]; ext; simp [show deriv q _ = 0 from (b h).1]) hz (c4a_T he)) xi).mono
   fun _ ⟨a, u⟩ => (div_eq_zero_iff.1 (by simpa [q, h0] using a)).resolve_right u
private lemma FlagCurve.lin₁_nonvan_of_not_snd {C : Set FlagPt} {a b : ℕ} {K : ℤ} (hC : FlagCurve C
 a b K) {r : Fin 3 → ℂ} (hr : r ≠ 0) (hav : projMk r hr ∉ Prod.snd '' C) (ha : 1 ≤ a) : ∃ (x y : Fin
 3 → ℂ) (hx : x ≠ 0) (hy : y ≠ 0), (projMk x hx, projMk y hy) ∈ C ∧ (∑ i : Fin 3, r i * x i) ≠ 0 :=
 by
 by_contra al; rcases c4a_e hC ha with ⟨r0, -, -, -, -, -, -, p, pC, pl, _, ho⟩
 have hv x y hx hy (h : (projMk x hx, projMk y hy) ∈ C) := c4a_v.1 fun n => al ⟨x, y, hx, hy, h, n⟩
 rcases hC.chart p pC with ⟨V, X, Y, c⟩; rcases c4a_D.1 (c.hX 0 c.h0) with ⟨j, hj⟩
 rcases c4a_qd c hj (pl _ _ (c4a_1 c.hp)) (ho V X Y c) with ⟨e, he, be⟩
 rcases be (z := ↑(e / 2)) (by simp [abs_of_pos he, half_lt_self he]) with ⟨hz, jz, dz⟩
 have s := c.shift hz; refine hav (c4a_d (c.mapsTo hz) s (fun ⟨t, e⟩ => dz
  (by exact_mod_cast (half_pos he).ne') ?_) hr (hv _ _ _ _ (s.mapsTo s.h0))
  (((hasDerivAt_const 0 0).congr_of_eventuallyEq (c4a_0 (c4a_u s) fun _ h =>
   hv _ _ _ _ (s.mapsTo h))).unique (c4a_7 s.hV s.h0 s.hdX r)).symm)
 rw [deriv_comp_const_add, add_zero] at e
 change deriv ((fun w => ∑ i, r0 i * X w i) / (X · j)) _ = 0
 rw [((c4a_7 c.hV hz c.hdX r0).div (c4a_N c.hV hz c.hdX j) jz).deriv, e, c4a_m]
 simp only [Pi.smul_apply, smul_eq_mul]; ring
private lemma FlagCurve.transverse₁_card {C : Set FlagPt} {a b : ℕ} {K : ℤ} (hC : FlagCurve C a b K)
 {r : Fin 3 → ℂ} (hnz : ∃ (x y : Fin 3 → ℂ) (hx : x ≠ 0) (hy : y ≠ 0), (projMk x hx, projMk y hy) ∈
 C ∧ (∑ i : Fin 3, r i * x i) ≠ 0) (htr : ∀ p ∈ C, ∀ V X Y, FlagChart C p V X Y → (∑ i : Fin 3, r i
 * X 0 i) = 0 → (∑ i : Fin 3, r i * deriv X 0 i) ≠ 0) : ∃ F : Finset FlagPt, (F : Set FlagPt) = {p ∈
 C | p.1 ∈ projLine r} ∧ F.card = a := by
 rcases hC.lin₁_deg hnz with ⟨o, F, m, j, f, l⟩
 refine ⟨F, Set.ext fun p => (c4a_I.1 j p).trans (and_congr_right (f p)), ?_⟩
 rw [← l, Finset.card_eq_sum_ones]; refine c4a_5 rfl fun p hp => ?_
 rcases c4a_4 j hp with ⟨e, k⟩; rcases hC.chart p e with ⟨V, X, Y, c⟩
 rcases (c4a_U c r).analyticOrderAt_eq_natCast.1 (m p e V X Y c) with ⟨g, n, -, v⟩
 by_contra ne; have q : (fun z => ∑ i, r i * X z i) =ᶠ[nhds 0] fun z => z ^ o p * g z :=
  v.mono fun _ h => by simpa using h
 have d := (c4a_7 c.hV c.h0 c.hdX r).deriv.symm.trans (q.deriv_eq.trans
  ((hasDerivAt_pow (o p) 0).fun_mul n.differentiableAt.hasDerivAt).deriv)
 rw [zero_pow (by omega), zero_pow (by omega)] at d
 exact htr p e V X Y c (((f p e).1 k) _ _ (c4a_1 c.hp)) (by linear_combination d)
private lemma riemann_hurwitz_bihol {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace
 Y] [T2Space Y] {C' : Set X} {C : Set Y} (rs' : CompactRS X C') (rs : CompactRS Y C) (π : X → Y)
 (πinv : Y → X) (hπ : ∀ q ∈ C', π q ∈ C) (hπi : ∀ p ∈ C, πinv p ∈ C') (hL : ∀ q ∈ C', πinv (π q) =
 q) (hR : ∀ p ∈ C, π (πinv p) = p) (hloc : ∀ q ∈ C', ∃ V' ι' V ι, rs'.atlas q V' ι' ∧ rs.atlas (π q)
 V ι ∧ ∀ z ∈ V', z ∈ V ∧ π (ι' z) = ι z) {K : ℤ} (hK : ∃ (η : RSMeroOneForm rs) (F : Finset Y), (F :
 Set Y) = {p ∈ C | η.ord p ≠ 0} ∧ (∑ p ∈ F, η.ord p) = K) : ∃ (η' : RSMeroOneForm rs') (F' : Finset
 X), (F' : Set X) = {q ∈ C' | η'.ord q ≠ 0} ∧ (∑ q ∈ F', η'.ord q) = K := by
 classical
 rcases hK with ⟨η, F, c, d⟩
 rcases riemann_hurwitz_cover rs' rs π 1 (fun _ => 1) hπ (fun q hq => ⟨le_rfl,
  let ⟨V', ι', V, ι, a', a, e⟩ := hloc q hq; have s := rs'.chart_spec hq a'
  ⟨V', ι', V, ι, a', a, V', id, s.isOpen_V, s.zero_mem, Set.Subset.rfl, differentiableOn_id, rfl,
   analyticAt_id.analyticOrderAt_eq_natCast.2 ⟨1, c4a_H, c4a_E, by simp⟩, e⟩⟩)
  (fun p m => ⟨{πinv p}, Set.ext fun q => by
   simp only [Finset.coe_singleton, Set.mem_singleton_iff]
   exact ⟨fun h => h ▸ ⟨hπi p m, hR p m⟩, fun ⟨u, e⟩ => e ▸ (hL q u).symm⟩, by simp⟩)
  (R := ∅) (by simp) η c with ⟨η', F', b, f⟩
 exact ⟨η', F', b, by simpa [d] using f⟩
private lemma FlagChart.swap {C : Set FlagPt} {p : FlagPt} {V : Set ℂ} {X Y : ℂ → Fin 3 → ℂ} (hc :
 FlagChart C p V X Y) : FlagChart (Prod.swap '' C) p.swap V Y X :=
 { hV := hc.hV, h0 := hc.h0, hdX := hc.hdY, hdY := hc.hdX, hX := hc.hY, hY := hc.hX
   hp := Prod.ext (c4a_2 hc.hp) (c4a_1 hc.hp)
   himm := fun _ h => (hc.himm _ h).symm, hleg := fun _ => hc.hlegY
   hinc := fun _ h => by simpa only [mul_comm] using hc.hinc _ h
   injOn := fun _ a _ b e => hc.injOn _ a _ b (Prod.swap_injective e)
   open_map := fun W hW s => let ⟨U, hU, e⟩ := hc.open_map W hW s
    ⟨Prod.swap ⁻¹' U, hU.preimage continuous_swap, Set.ext fun _ =>
     ⟨by rintro ⟨z, a, b, rfl⟩; have m := (c4a_I.1 e _).1 ⟨z, a, b, rfl⟩
         exact ⟨⟨_, m.1, rfl⟩, m.2⟩,
      by rintro ⟨⟨q, hq, rfl⟩, u⟩; rcases (c4a_I.1 e q).2 ⟨hq, u⟩ with ⟨z, a, b, rfl⟩
         exact ⟨z, a, b, rfl⟩⟩⟩ }
open MvPolynomial in
private lemma eval_aeval_poly {σ₁ σ₂ : Type*} (g : σ₁ → MvPolynomial σ₂ ℂ) (P : MvPolynomial σ₁ ℂ)
 (v : σ₂ → ℂ) : MvPolynomial.eval v (MvPolynomial.aeval g P) = MvPolynomial.eval (fun i =>
 MvPolynomial.eval v (g i)) P := by
 induction P using MvPolynomial.induction_on with
 | C => simp | add _ _ a b => simp only [map_add, a, b]
 | mul_X _ _ a => simp only [map_mul, aeval_X, eval_X, a]
open MvPolynomial Finset in
private lemma isWeightedHomog_aeval {σ₁ σ₂ : Type*} {w₁ : σ₁ → ℕ} {w₂ : σ₂ → ℕ} {P : MvPolynomial σ₁
 ℂ} {d c : ℕ} (hP : MvPolynomial.IsWeightedHomogeneous w₁ P d) (f : σ₁ → MvPolynomial σ₂ ℂ) (hf : ∀
 k, MvPolynomial.IsWeightedHomogeneous w₂ (f k) (c * w₁ k)) : MvPolynomial.IsWeightedHomogeneous w₂
 (MvPolynomial.aeval f P) (c * d) := by
 classical
 rw [P.as_sum, map_sum]; refine c4a_s P.support _ fun u hu => ?_
 have b : c * d = ∑ k ∈ u.support, u k * (c * w₁ k) := by
  rw [← hP (mem_support_iff.1 hu), Finsupp.weight_apply, Finsupp.sum, mul_sum]
  exact c4a_5 rfl fun _ _ => mul_left_comm ..
 rw [aeval_monomial, algebraMap_eq, b, Finsupp.prod]
 exact c4a_c _ <| u.support.induction_on (motive := fun s => c4a_W w₂
  (∏ k ∈ s, f k ^ u k) (∑ k ∈ s, u k * (c * w₁ k))) (by simpa using isWeightedHomogeneous_one ℂ w₂)
  fun a s ha ih => by rw [prod_insert ha, sum_insert ha]; exact (c4a_p (hf a) (u a)).mul ih
open MvPolynomial in
private lemma c4a_im {C : Set FlagPt} {a b K} {f g : FlagPt → FlagPt} (hC : FlagCurve C a b K)
 (cf : Continuous f)
 (hL : ∀ p, g (f p) = p) (hR : ∀ p, f (g p) = p)
 (ch : ∀ p ∈ C, ∀ V X Y, FlagChart C p V X Y → ∃ X' Y', FlagChart (f '' C) (f p) V X' Y' ∧
  ∀ z ∈ V, g (c4a_f (f p) V X' Y' z) = c4a_f p V X Y z) (sb : Fin 6 → c4a_P (Fin 6))
 (bd : Bool → Bool) (hw : ∀ t k, c4a_W (flagW t) (sb k) (1 * flagW (bd t) k))
 (hr : ∀ x y hx hy, ∃ u v hu hv, g (projMk x hx, projMk y hy) = (projMk u hu, projMk v hv) ∧
  ∀ k, eval (pairVec x y) (sb k) = pairVec u v k) : ∃ al cn ch',
  ∃ (η : RSMeroOneForm (flagRS (C := f '' C) al cn ch')) (F : Finset _),
   (F : Set _) = {q ∈ f '' C | η.ord q ≠ 0} ∧ (∑ q ∈ F, η.ord q) = K := by
 have al : IsFlagAlg (f '' C) := by
  rcases hC.alg with ⟨S, j, rfl⟩
  have l {P x y u v} (h : ∀ k, eval (pairVec x y) (sb k) = pairVec u v k) :
   eval (pairVec x y) (aeval sb P) = eval (pairVec u v) P :=
   (eval_aeval_poly sb P _).trans (congr_arg (eval · P) (funext h))
  refine ⟨aeval sb '' S, ?_, Set.ext fun ⟨px, py⟩ => ⟨?_, fun ha => ?_⟩⟩
  · rintro _ ⟨P, m, rfl⟩; rcases j P m with ⟨d, r⟩
    exact ⟨d ∘ bd, fun t => by simpa using isWeightedHomog_aeval (r (bd t)) sb (hw t)⟩
  · rintro ⟨p, m, e⟩ x y a b w _ ⟨P, k, rfl⟩; rcases hr x y a b with ⟨u, v, c, d, s, i⟩
    exact (l i).trans (m u v c d ((hL p).symm.trans ((congr_arg g (e.trans w)).trans s)) P k)
  · rcases c4a_y px with ⟨x, hx, rfl⟩; rcases c4a_y py with ⟨y, hy, rfl⟩
    rcases hr x y hx hy with ⟨u, v, hu, hv, n, o⟩
    exact ⟨_, fun _ _ _ _ e P m => let ⟨_, d⟩ := j P m
     c4a_sp d (n.symm.trans e) ((l o).symm.trans (ha x y hx hy rfl _ ⟨P, m, rfl⟩)), hR _⟩
 have ch' : ∀ q ∈ f '' C, ∃ V X Y, FlagChart (f '' C) q V X Y := by
  rintro _ ⟨p, h, rfl⟩; rcases hC.chart p h with ⟨V, X, Y, c⟩
  rcases ch p h V X Y c with ⟨X', Y', d, -⟩; exact ⟨V, X', Y', d⟩
 exact ⟨al, hC.conn.image _ cf.continuousOn, ch', riemann_hurwitz_bihol (flagRS al _ ch')
  (flagRS hC.alg hC.conn hC.chart) g f (by rintro _ ⟨_, h, rfl⟩; rwa [hL]) (fun p h => ⟨p, h, rfl⟩)
  (fun _ _ => hR _) (fun _ _ => hL _) (by
   rintro _ ⟨p, h, rfl⟩; rcases hC.chart p h with ⟨V, X, Y, c⟩
   rcases ch p h V X Y c with ⟨X', Y', d, e⟩
   exact ⟨V, _, V, _, ⟨X', Y', d, rfl⟩, (hL p).symm ▸ ⟨X, Y, c, rfl⟩, fun z m => ⟨m, e z m⟩⟩)
  hC.canon⟩
private lemma c4a_g {C : Set FlagPt} {f g : FlagPt → FlagPt} {o : FlagPt → ℕ} {F : Finset FlagPt}
 {n} (hL : ∀ p, g (f p) = p) (hR : ∀ p, f (g p) = p) (hF : (F : Set _) = {q ∈ f '' C | 0 < o q})
 (s : ∀ G : Finset _, (G : Set _) = {p ∈ C | 0 < o (f p)} → (∑ p ∈ G, o (f p)) = (n : ℕ)) :
 (∑ q ∈ F, o q) = n := by
 classical
 have h := s (F.image g) <| Set.ext fun p => by
  simp only [Finset.coe_image, Set.mem_image, hF]; exact
   ⟨by rintro ⟨_, ⟨⟨_, m, rfl⟩, u⟩, rfl⟩; simpa [hL] using ⟨m, u⟩,
    fun ⟨m, u⟩ => ⟨_, ⟨⟨p, m, rfl⟩, u⟩, hL p⟩⟩
 rw [Finset.sum_image fun _ _ _ _ e => by simpa only [hR] using congr_arg f e] at h
 exact (c4a_5 rfl fun q _ => (congr_arg o (hR q)).symm).trans h
open MvPolynomial in
private lemma FlagCurve.swap {C : Set FlagPt} {a b : ℕ} {K : ℤ} (hC : FlagCurve C a b K) :
 FlagCurve (Prod.swap '' C) b a K := by
 have i (k : Fin 6) (_ : k.1 < 3) : ¬k.1 + 3 < 3 := by omega
 have g (k : Fin 6) (_ : ¬k.1 < 3) : k.1 - 3 < 3 := by omega
 rcases c4a_im hC continuous_swap Prod.swap_swap Prod.swap_swap (fun _ _ _ X Y d => ⟨Y, X, d.swap,
  fun _ h => (congr_arg Prod.swap (c4a_a d.swap h)).trans (c4a_a d h).symm⟩)
  (fun k => X (if h : k.1 < 3 then ⟨k.1 + 3, by omega⟩ else ⟨k.1 - 3, by omega⟩)) (!·)
  (fun t k => isWh_X _ _ (by by_cases h : k.1 < 3 <;> cases t <;> simp [flagW, h, i, g]))
  (fun x y f e => ⟨y, x, e, f, rfl, fun k => by
   by_cases h : k.1 < 3 <;> simp [h, pairVec, i, g]⟩) with ⟨z, q, s, w⟩
 rcases hC.deg₂ with ⟨c, ⟨x, y, f, e, o, p⟩, s2⟩
 rcases hC.deg₁ with ⟨r, ⟨u, v, l, j, n, m⟩, s1⟩
 exact ⟨z, q, s, w, ⟨c, ⟨y, x, e, f, ⟨_, o, rfl⟩, p⟩, fun _ _ ho hF => c4a_g
  Prod.swap_swap Prod.swap_swap hF (s2 _ · fun _ h _ _ _ d => ho _ ⟨_, h, rfl⟩ _ _ _ d.swap)⟩,
  ⟨r, ⟨v, u, j, l, ⟨_, n, rfl⟩, m⟩, fun _ _ ho hF => c4a_g Prod.swap_swap Prod.swap_swap hF
   (s1 _ · fun _ h _ _ _ d => ho _ ⟨_, h, rfl⟩ _ _ _ d.swap)⟩⟩
private lemma FlagCurve.lin₂_deg {C : Set FlagPt} {a b : ℕ} {K : ℤ} (hC : FlagCurve C a b K) {c :
 Fin 3 → ℂ} (hnz : ∃ (x y : Fin 3 → ℂ) (hx : x ≠ 0) (hy : y ≠ 0), (projMk x hx, projMk y hy) ∈ C ∧
 (∑ i : Fin 3, c i * y i) ≠ 0) : ∃ (ord : FlagPt → ℕ) (F : Finset FlagPt), (∀ p ∈ C, ∀ V X Y,
 FlagChart C p V X Y → analyticOrderAt (fun z => ∑ i : Fin 3, c i * Y z i) 0 = (ord p : ℕ∞)) ∧ (F :
 Set FlagPt) = {p ∈ C | 0 < ord p} ∧ (∀ p ∈ C, 0 < ord p ↔ p.2 ∈ projLine c) ∧ (∑ p ∈ F, ord p) = b
 := by
 classical
 rcases hnz with ⟨x, y, hx, hy, g, l⟩
 rcases hC.swap.lin₁_deg ⟨y, x, hy, hx, ⟨_, g, rfl⟩, l⟩ with ⟨o, F, j, n, k, f⟩
 exact ⟨o ∘ Prod.swap, F.image Prod.swap, fun _ h _ _ _ d => j _ ⟨_, h, rfl⟩ _ _ _ d.swap,
  Set.ext fun p => by simp only [Finset.coe_image, Set.mem_image, n]; exact
   ⟨by rintro ⟨_, ⟨⟨_, hq, rfl⟩, h⟩, rfl⟩; exact ⟨hq, h⟩, fun ⟨m, h⟩ => ⟨_, ⟨⟨p, m, rfl⟩, h⟩, rfl⟩⟩,
  fun _ h => k _ ⟨_, h, rfl⟩, (Finset.sum_image fun _ _ _ _ e => Prod.swap_injective e).trans f⟩
private noncomputable def flagAct (φ φinv : Matrix (Fin 3) (Fin 3) ℂ) (hL : φinv * φ = 1) (p :
 FlagPt) : FlagPt := have hLt : φ.transpose * φinv.transpose = 1 := by rw [← Matrix.transpose_mul,
 hL, Matrix.transpose_one]
 (projLin φ φinv hL p.1, projLin φinv.transpose φ.transpose hLt p.2)
private lemma c4a_Z {φ ψ : c4a_M} (h : ψ * φ = 1) : φ.transpose * ψ.transpose = 1 := by
 rw [← Matrix.transpose_mul, h, Matrix.transpose_one]
private lemma flagAct_leftInv {φ φinv : Matrix (Fin 3) (Fin 3) ℂ} (hL : φinv * φ = 1) (p : FlagPt) :
 flagAct φinv φ (mul_eq_one_comm.1 hL) (flagAct φ φinv hL p) = p :=
 Prod.ext (projLin_leftInv φ φinv hL p.1) (projLin_leftInv _ _ (c4a_Z hL) p.2)
private abbrev c4a_j := @flagAct_leftInv
private lemma flagAct_continuous {φ φinv : Matrix (Fin 3) (Fin 3) ℂ} (hL : φinv * φ = 1) :
 Continuous (flagAct φ φinv hL) :=
 ((c4a_L _ _ _).comp continuous_fst).prodMk ((c4a_L _ _ _).comp continuous_snd)
private lemma deriv_mulVec_comp (M : Matrix (Fin 3) (Fin 3) ℂ) {G : ℂ → Fin 3 → ℂ} {z : ℂ} (hd :
 DifferentiableAt ℂ G z) : deriv (fun w => M.mulVec (G w)) z = M.mulVec (deriv G z) :=
 (M.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt z hd.hasDerivAt).deriv
private lemma c4a_8 {φ ψ : c4a_M} (h : ψ * φ = 1) (a b : c4a_V) :
 (∑ i, φ.mulVec a i * ψ.transpose.mulVec b i) = ∑ i, a i * b i := by
 change dotProduct (φ.mulVec a) _ = _; rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
  c4a_6, h, Matrix.one_mulVec]; rfl
private lemma FlagChart.act {C : Set FlagPt} {p : FlagPt} {V : Set ℂ} {X Y : ℂ → Fin 3 → ℂ} (hc :
 FlagChart C p V X Y) {φ φinv : Matrix (Fin 3) (Fin 3) ℂ} (hL : φinv * φ = 1) : FlagChart (flagAct φ
 φinv hL '' C) (flagAct φ φinv hL p) V (fun z => φ.mulVec (X z)) (fun z => φinv.transpose.mulVec (Y
 z)) :=
 have dM (M : c4a_M) := M.mulVecLin.toContinuousLinearMap.differentiable
 let g z h : FlagPt := (projMk (X z) (hc.hX z h), projMk (Y z) (hc.hY z h))
 { hV := hc.hV, h0 := hc.h0
   hp := (congr_arg (flagAct φ φinv hL) hc.hp : flagAct φ φinv hL (g 0 hc.h0) = _)
   hdX := (dM φ).comp_differentiableOn hc.hdX, hX := fun _ h => c4a_G hL (hc.hX _ h)
   hdY := (dM _).comp_differentiableOn hc.hdY, hY := fun _ h => c4a_G (c4a_Z hL) (hc.hY _ h)
   himm := fun z hz => by
    have m {M N : c4a_M} {u v} (h : N * M = 1) :
      (∃ c : ℂ, M.mulVec u = c • M.mulVec v) → ∃ c : ℂ, u = c • v := fun ⟨c, e⟩ =>
     ⟨c, by simpa [Matrix.mulVec_smul, c4a_6, h] using congr_arg N.mulVec e⟩
    rw [deriv_mulVec_comp φ (hc.hdX.differentiableAt (hc.hV.mem_nhds hz)),
     deriv_mulVec_comp _ (hc.hdY.differentiableAt (hc.hV.mem_nhds hz))]
    exact (hc.himm z hz).imp (mt (m hL)) (mt (m (c4a_Z hL)))
   hinc := fun _ h => (c4a_8 hL _ _).trans (hc.hinc _ h)
   hleg := fun z hz => by
    rw [deriv_mulVec_comp φ (hc.hdX.differentiableAt (hc.hV.mem_nhds hz))]
    simpa only [mul_comm (φinv.transpose.mulVec _ _), c4a_8 hL, mul_comm (deriv X z _)] using
     hc.hleg z hz
   injOn := fun x a y b e => hc.injOn x a y b <|
    (c4a_j hL (g x a)).symm.trans ((congr_arg (flagAct φinv φ (c4a_3.1 hL)) e).trans
     (c4a_j hL (g y b)))
   open_map := fun W hW s => let ⟨U, hU, e⟩ := hc.open_map W hW s
    ⟨flagAct φinv φ (c4a_3.1 hL) ⁻¹' U, hU.preimage (flagAct_continuous _),
     Set.ext fun _ => ⟨by
      rintro ⟨z, a, b, rfl⟩; rcases (c4a_I.1 e _).1 ⟨z, a, b, rfl⟩ with ⟨m, u⟩
      exact ⟨⟨_, m, rfl⟩, show flagAct φinv φ _ (flagAct φ φinv hL (g z a)) ∈ U from
       (c4a_j hL (g z a)).symm ▸ u⟩,
      by rintro ⟨⟨q, hq, rfl⟩, u⟩; rw [Set.mem_preimage, c4a_j] at u
         rcases (c4a_I.1 e q).2 ⟨hq, u⟩ with ⟨z, a, b, rfl⟩; exact ⟨z, a, b, rfl⟩⟩⟩ }
open MvPolynomial in
private lemma FlagCurve.act {C : Set FlagPt} {a b : ℕ} {K : ℤ} (hC : FlagCurve C a b K) {φ φinv :
 Matrix (Fin 3) (Fin 3) ℂ} (hL : φinv * φ = 1) : FlagCurve (flagAct φ φinv hL '' C) a b K := by
 have e := c4a_3.1 hL; have n (j : Fin 3) : ¬j.1 + 3 < 3 := by omega
 let f (k : Fin 6) : c4a_P (Fin 6) :=
  if h : k.1 < 3 then ∑ j, MvPolynomial.C (φinv ⟨k.1, h⟩ j) * X (fin6L j)
  else ∑ j, MvPolynomial.C (φ j ⟨k.1 - 3, by omega⟩) * X (fin6R j)
 rcases c4a_im hC (flagAct_continuous hL) (c4a_j hL) (c4a_j e) (fun _ _ _ X Y d => ⟨_, _,
  d.act hL, fun z h => by
   dsimp only [c4a_f]; rw [c4a_a (d.act hL) h, c4a_a d h]
   exact c4a_j hL (projMk (X z) (d.hX z h), projMk (Y z) (d.hY z h))⟩) f id
  (fun t k => by
   by_cases h : k.1 < 3 <;> simp only [f, h, ↓reduceDIte, id]
   · exact c4a_s _ _ fun j _ =>
      c4a_c _ (isWh_X (flagW t) (fin6L j) (by cases t <;> simp [flagW, fin6L, h]))
   · exact c4a_s _ _ fun j _ =>
      c4a_c _ (isWh_X (flagW t) (fin6R j) (by cases t <;> simp [flagW, fin6R, h, n])))
  (fun _ _ l g => ⟨_, _, c4a_G e l, c4a_G (c4a_Z e) g, rfl, fun k => by
   by_cases h : k.1 < 3 <;> simp [f, h, fin6L, fin6R, pairVec, Matrix.mulVec, dotProduct, n]⟩)
  with ⟨G, D, E, F⟩; have m := c4a_Z hL
 have o r v : (∑ i, φinv.transpose.mulVec r i * φ.mulVec v i) = ∑ i, r i * v i := by
  simp only [mul_comm (φinv.transpose.mulVec r _), c4a_8 hL, mul_comm (v _)]
 rcases hC.deg₁ with ⟨r, ⟨x, y, l, g, A, s⟩, s1⟩
 rcases hC.deg₂ with ⟨c, ⟨u, v, q, p, w, B⟩, s2⟩
 exact ⟨G, D, E, F, ⟨_, ⟨_, _, c4a_G hL l, c4a_G m g, ⟨_, A, rfl⟩, o r x ▸ s⟩,
  fun _ _ ho hF => c4a_g (c4a_j hL) (c4a_j e) hF (s1 _ · fun _ h _ _ _ d =>
   by simpa only [o] using ho _ ⟨_, h, rfl⟩ _ _ _ (d.act hL))⟩,
  ⟨_, ⟨_, _, c4a_G hL q, c4a_G m p, ⟨_, w, rfl⟩, c4a_8 hL c v ▸ B⟩, fun _ _ ho hF =>
   c4a_g (c4a_j hL) (c4a_j e) hF (s2 _ · fun _ h _ _ _ d =>
    by simpa only [c4a_8 hL] using ho _ ⟨_, h, rfl⟩ _ _ _ (d.act hL))⟩⟩
private def flagRam₁ (C : Set FlagPt) : Set FlagPt := {p ∈ C | ∃ V X Y, FlagChart C p V X Y ∧ ∃ c :
 ℂ, deriv X 0 = c • X 0}
private def flagDbl₁ (C : Set FlagPt) : Set (ComplexProj 3) := {px | ∃ p ∈ C, ∃ q ∈ C, p ≠ q ∧ p.1 =
 px ∧ q.1 = px}
private lemma FlagCurve.ram₁_finite {C : Set FlagPt} {a b : ℕ} {K : ℤ} (hC : FlagCurve C a b K) (ha
 : 1 ≤ a) : (flagRam₁ C).Finite := by
 classical
 rcases c4a_e hC ha with ⟨_, o, b0, f, v0, m0, n0, q0, qC, ql, -⟩
 rcases q0 with ⟨qx, qy⟩; rcases c4a_y qx with ⟨x1, m, rfl⟩
 rcases c4a_y qy with ⟨y1, g, rfl⟩
 rcases (flagRS hC.alg hC.conn hC.chart).finite_of_isolated (S := flagRam₁ C) (fun _ h => h.1)
  (fun p hp => by
   rcases hC.chart p hp with ⟨V, X, Y, c⟩; rcases c4a_D.1 (c.hX 0 c.h0) with ⟨i, hi⟩
   have ⟨x, y, hx, hy, xy, ne⟩ : ∃ x y hx hy, (projMk x hx, projMk y hy) ∈ C ∧
     projMk (X 0) (c.hX 0 c.h0) ≠ projMk x hx :=
    if e : projMk (X 0) (c.hX 0 c.h0) = projMk o f then ⟨x1, y1, m, g, qC, fun d =>
     n0 (ql o f (e.symm.trans d))⟩ else ⟨o, b0, f, v0, m0, e⟩
   have ⟨j, hj⟩ : ∃ j, X 0 i * x j - X 0 j * x i ≠ 0 := by_contra fun h =>
    ne <| (c4a_pw _ _).2 fun k l => by
     have eq (t) := c4a_z.1 (c4a_v.1 fun n => h ⟨t, n⟩)
     exact mul_left_cancel₀ hi (by linear_combination X 0 k * eq l - X 0 l * eq k)
   let r : c4a_V := Pi.single j (X 0 i) - Pi.single i (X 0 j)
   have A (v : c4a_V) : (∑ k, r k * v k) = X 0 i * v j - X 0 j * v i := by
    simp [r, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
   rcases flagLin₁_ord hC.alg hC.conn hC.chart ⟨x, y, hx, hy, xy, (A x).symm ▸ hj⟩ with
    ⟨_, -, ho, -, -⟩
   rcases c4a_qd c hi (by rw [A, mul_comm, sub_self]) (ho p hp V X Y c) with ⟨e, he, b⟩
   refine ⟨V, _, ⟨X, Y, c, rfl⟩, c4a_B e, c4a_F, c4a_T he, fun _ h => (b h).1,
    fun z U z0 ⟨_, _, X', _, B, _, R⟩ => (b U).2.2 z0 ?_⟩
   have s := c.shift (b U).1; rw [c4a_a c (b U).1] at B
   rcases B.transition s with ⟨W, t, D, E, H, I, J, L, M⟩
   rcases (c4a_b _ _).1 (c4a_1 (B.hp.trans s.hp.symm)) with ⟨k, T, e0⟩
   let q (G : ℂ → c4a_V) w := (∑ k, r k * G w k) / G w i
   have N : (fun w => q X (z + t w)) =ᶠ[nhds 0] q X' := c4a_0 (D.mem_nhds E) fun w Z => by
    rcases (c4a_b _ _).1 (c4a_1 ((c4a_a B (H Z)).symm.trans ((M w Z).2.trans
     (c4a_a s (M w Z).1)))) with ⟨u, hu, e⟩
    dsimp only [q]; rw [e, c4a_m, Pi.smul_apply, smul_eq_mul, c4a_X _ _ hu]
   have O : deriv (fun w => q X (z + t w)) 0 = deriv (q X) z * deriv t 0 := by
    have Q : HasDerivAt (q X) (deriv (q X) (z + t 0)) (z + t 0) := (by simp [J] : z = z + t 0) ▸
     show HasDerivAt (q X) (deriv (q X) z) z from ((c4a_7 c.hV (b U).1 c.hdX r).div
      (c4a_N c.hV (b U).1 c.hdX i) (b U).2.1).differentiableAt.hasDerivAt
    simpa only [J, add_zero, Function.comp_def] using
     (Q.comp (0 : ℂ) ((I.differentiableAt (D.mem_nhds E)).hasDerivAt.const_add z)).deriv
   have P := ((c4a_7 B.hV B.h0 B.hdX r).div (c4a_N B.hV B.h0 B.hdX i)
    (e0.symm ▸ c4a_w T (by simpa using (b U).2.1))).deriv
   rw [R, c4a_m] at P; simp only [Pi.smul_apply, smul_eq_mul] at P
   exact (mul_eq_zero.1 (O.symm.trans (N.deriv_eq.trans (by linear_combination P)))
    ).resolve_right L) with ⟨F, e⟩
 exact e ▸ F.finite_toSet
private lemma exists_root_pow_eq {w : ℂ} {m : ℕ} (hm : 1 ≤ m) : ∃ t : ℂ, t ^ m = w :=
 let ⟨t, h⟩ := Complex.exists_root (f := Polynomial.X ^ m - Polynomial.C w)
  (by rw [Polynomial.degree_X_pow_sub_C (by omega)]; exact_mod_cast hm)
 ⟨t, c4a_z.1 (by simpa using h)⟩
private noncomputable def primRoot (m : ℕ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (m :
 ℂ))
private lemma c4a_r (m r : ℕ) :
 primRoot m ^ r = Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) / m)) := by
 rw [primRoot, ← Complex.exp_nat_mul]; congr 1; ring
private lemma primRoot_pow_self {m : ℕ} (hm : 1 ≤ m) : primRoot m ^ m = 1 := by
 rw [c4a_r, div_self (Nat.cast_ne_zero.2 (by omega)), mul_one]; exact Complex.exp_two_pi_mul_I
open Polynomial Finset in
private lemma rootsOfUnity_eq_image {m : ℕ} (hm : 1 ≤ m) : ((Finset.univ.image fun r : Fin m =>
 primRoot m ^ r.1 : Finset ℂ) : Set ℂ) = {ζ : ℂ | ζ ^ m = 1} ∧ Function.Injective (fun r : Fin m =>
 primRoot m ^ r.1) := by
 have d : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
 have b : Function.Injective fun r : Fin m => primRoot m ^ r.1 := fun r s e => by
  rcases Complex.exp_eq_exp_iff_exists_int.1
   ((c4a_r m r.1).symm.trans (e.trans (c4a_r m s.1))) with ⟨k, f⟩
  have h := congr_arg (· * (m : ℂ)) <| mul_left_cancel₀
   (by simp [Real.pi_ne_zero, Complex.I_ne_zero]) (show (2 : ℂ) * Real.pi * Complex.I *
    ((r.1 : ℂ) / m) = 2 * Real.pi * Complex.I * ((s.1 : ℂ) / m + k) by linear_combination f)
  simp only [add_mul, div_mul_cancel₀ _ d] at h
  have z : (r.1 : ℤ) = s.1 + k * m := by exact_mod_cast h
  exact Fin.ext (by rcases lt_trichotomy k 0 with u | u | u <;> nlinarith [r.2, s.2])
 have c x (h : x ∈ univ.image fun r : Fin m => primRoot m ^ r.1) : x ^ m = 1 := by
  rcases Finset.mem_image.1 h with ⟨r, -, rfl⟩
  rw [← pow_mul, mul_comm, pow_mul, primRoot_pow_self hm, one_pow]
 let P : Polynomial ℂ := X ^ m - C 1
 have a {z} (h : z ^ m = 1) : z ∈ P.roots.toFinset := Multiset.mem_toFinset.2 ((mem_roots fun e =>
  by simpa [P, zero_pow (by omega : m ≠ 0)] using congr_arg (eval 0) e).2
  (by simp [P, c4a_z.2 h]))
 have e := eq_of_subset_of_card_le (fun _ h => a (c _ h)) ((Multiset.toFinset_card_le _).trans
  ((card_roots' P).trans (by rw [natDegree_X_pow_sub_C, card_image_of_injective _ b, card_fin])))
 exact ⟨Set.Subset.antisymm (fun _ => c _) fun _ h => e.symm ▸ a h, b⟩
private lemma pow_eq_pow_iff_root {a b : ℂ} {m : ℕ} (hm : 1 ≤ m) (hb : b ≠ 0) : a ^ m = b ^ m ↔ ∃ r
 : Fin m, a = primRoot m ^ r.1 * b :=
 ⟨fun h => by
   have u : a / b ∈ {ζ : ℂ | ζ ^ m = 1} := by dsimp; rw [div_pow, h, div_self (c4a_J m hb)]
   rw [← (rootsOfUnity_eq_image hm).1] at u; rcases Finset.mem_image.1 u with ⟨r, -, e⟩
   exact ⟨r, (div_eq_iff hb).1 e.symm⟩, fun ⟨r, e⟩ => by
   rw [e, mul_pow, ← pow_mul, mul_comm r.1, pow_mul, primRoot_pow_self hm, one_pow, one_mul]⟩
private lemma c4a_pp {f : ℂ → ℂ} (hf : c4a_A f 0) (nt : c4a_o (fun z => f z - f 0) 0 ≠ ⊤) : ∃ e ≥ 1,
  ∃ p k, c4a_A p 0 ∧ p 0 = 0 ∧ ContinuousAt k 0 ∧ k 0 = 0 ∧ (∀ᶠ u in nhds 0, f (p u) = f 0 + u ^ e)
   ∧ ∀ᶠ z in nhds 0, p (k z) = z ∧ f z = f 0 + k z ^ e := by
 let s z := f z - f 0; let e := analyticOrderNatAt s 0
 have r : c4a_A s 0 := hf.fun_sub c4a_H
 have l : analyticOrderAt s 0 = e := (Nat.cast_analyticOrderNatAt nt).symm
 have d : 1 ≤ e := by
  have := r.analyticOrderAt_ne_zero.2 (sub_self _); rw [l] at this; norm_cast at this; omega
 rcases r.analyticOrderAt_eq_natCast.1 l with ⟨h, x, q, v⟩
 rcases exists_root_pow_eq d (w := h 0) with ⟨c, o⟩
 rcases exists_analytic_mth_root x d o q with ⟨g, n, D, B⟩
 have m := analyticAt_id.fun_mul n
 rcases c4a_li m (zero_mul _) (((hasDerivAt_id 0).fun_mul
  n.differentiableAt.hasDerivAt).deriv.trans_ne <| by
   simpa [D] using fun z : c = 0 => q (by rw [← o, z, zero_pow (by omega)]))
  with ⟨p, j, i, A, y⟩
 have t : ∀ᶠ z in nhds 0, f z = f 0 + (z * g z) ^ e := (c4a_h v B).mono fun z ⟨a, b⟩ => by
  have E : f z - f 0 = z ^ e * h z := by simpa using a
  rw [mul_pow, b]; linear_combination E
 exact ⟨e, d, p, _, j, i, m.continuousAt, zero_mul _, (c4a_h y (c4a_K j.continuousAt i
  t)).mono fun _ ⟨a, b⟩ => by dsimp only [id] at a; rwa [a] at b, c4a_h A t⟩
open Metric Set Filter in
private lemma FlagCurve.dbl₁_finite {C : Set FlagPt} {a b : ℕ} {K : ℤ} (hC : FlagCurve C a b K) :
 (flagDbl₁ C).Finite := by
 classical
 have lc (x : FlagPt × FlagPt) (hx : x ∈ C ×ˢ C) : ∃ O, IsOpen O ∧ x ∈ O ∧
   ∀ p ∈ C, ∀ q ∈ C, (p, q) ∈ O → p ≠ q → p.1 = q.1 → p.1 = x.1.1 := by
  rcases x with ⟨P, Q⟩; rcases hx with ⟨hp0, hq0⟩
  if e0 : P.1 = Q.1 then
   rcases hC.chart P hp0 with ⟨A, F, G, S⟩; rcases hC.chart Q hq0 with ⟨B, M, N, Z⟩
   rcases c4a_D.1 (S.hX 0 S.h0) with ⟨I, h1⟩
   rcases (c4a_b _ _).1 ((c4a_1 S.hp).trans (e0.trans (c4a_1 Z.hp).symm)) with ⟨s0, hs0, se⟩
   have h2 : M 0 I ≠ 0 := fun e => h1 (by simp [se, e])
   let a1 i z := F z i / F z I; let v i w := M w i / M w I
   have a0 i : a1 i 0 = v i 0 := by simp [a1, v, se, c4a_X _ _ hs0]
   have qa {q V X Y} (c : FlagChart C q V X Y) (h : X 0 I ≠ 0) i :=
    (c4a_O c i).div (c4a_O c I) h
   have n0 {q V X Y} (c : FlagChart C q V X Y) (h : X 0 I ≠ 0) :=
    c4a_h (c4a_u c) ((c4a_O c I).continuousAt.eventually_ne h)
   suffices ∃ E1 ∈ nhds 0, ∃ E2 ∈ nhds 0, ∀ z ∈ E1, ∀ w ∈ E2, c4a_f P A F G z ≠
     c4a_f Q B M N w → (∀ i, a1 i z = v i w) → ∀ i, a1 i z = a1 i 0 by
    rcases this with ⟨E1, hE1, E2, hE2, no⟩
    have ub {q V X Y} (c : FlagChart C q V X Y) {E} (hE : E ∈ nhds 0) (h : X 0 I ≠ 0) :
      ∃ U, IsOpen U ∧ q ∈ U ∧ ∀ p ∈ C, p ∈ U → ∃ z, ∃ _ : z ∈ V, X z I ≠ 0 ∧ z ∈ E ∧
       c4a_f q V X Y z = p :=
     let ⟨_, hd, b⟩ := c4a_n (c4a_h (n0 c h) hE); let ⟨U, o, m, s⟩ := c4a_bl c hd fun _ u =>
      (b u).1.1; ⟨U, o, m, fun p m u => let ⟨z, b', e⟩ := s p m u
      ⟨z, (b b').1.1, (b b').1.2, (b b').2, e⟩⟩
    rcases ub S hE1 h1 with ⟨U1, o1, m1, s1⟩; rcases ub Z hE2 h2 with ⟨U2, o2, m2, s2⟩
    refine ⟨U1 ×ˢ U2, o1.prod o2, ⟨m1, m2⟩, fun p hp q hq ⟨u1, u2⟩ ne pq => ?_⟩
    rcases s1 p hp u1 with ⟨z, hz, z0, zE, rfl⟩; rcases s2 q hq u2 with ⟨w, hw, -, wE, rfl⟩
    rcases (c4a_b _ _).1 ((c4a_1 (c4a_a S hz)).symm.trans (pq.trans (c4a_1 (c4a_a Z hw))))
   with ⟨c, hc, ce⟩
    exact (c4a_1 (c4a_a S hz)).trans ((c4a_k z0 h1 (no z zE w wE ne fun i => by
     simp [a1, v, ce, c4a_X _ _ hc])).trans (c4a_1 S.hp))
   by_cases cs : ∀ i, (fun z => a1 i z - a1 i 0) =ᶠ[nhds 0] 0
   · exact ⟨_, eventually_all.2 cs, univ, univ_mem, fun _ z _ _ _ _ i => c4a_z.1 (z i)⟩
   have ⟨J, hi1⟩ : ∃ i, c4a_o (fun z => a1 i z - a1 i 0) 0 ≠ ⊤ := by_contra fun h =>
    cs fun i => c4a_C.1 (c4a_v.1 fun n => h ⟨i, n⟩)
   by_cases t2 : c4a_o (fun w => v J w - v J 0) 0 = ⊤
   · exact ⟨_, c4a_pc ((qa S h1 J).fun_sub c4a_H) hi1, _, c4a_C.1 t2, fun _ hz _ hw _
      ha _ => by rw [by_contra fun o => hz o (c4a_z.2 ((ha J).trans ((c4a_z.1 hw
       ).trans (a0 J).symm)))]⟩
   rcases c4a_pp (qa S h1 J) hi1 with ⟨k, p1, H, W, d1, v1, ck, k0, fg, L1⟩
   rcases c4a_pp (qa Z h2 J) t2 with ⟨D, p2, L, R, d2, v2, -, -, -, L2⟩
   have l := Nat.pos_iff_ne_zero.1 p1; have n2 := Nat.pos_iff_ne_zero.1 p2
   let f1 (t : ℂ) := H (t ^ D); let f2 (r : Fin D) (t : ℂ) := L (primRoot D ^ r.1 * t ^ k)
   have z1 : f1 0 = 0 := by simp [f1, zero_pow n2, v1]
   have z2 r : f2 r 0 = 0 := by simp [f2, zero_pow l, v2]
   have hf1 : c4a_A f1 0 := c4a_i d1 (analyticAt_id.fun_pow D) (zero_pow n2)
   have y r : c4a_A (f2 r) 0 := c4a_i d2 (c4a_H.fun_mul (analyticAt_id.fun_pow k)) (by simp [l])
   have br r : ∀ᶠ t in nhds 0, t ≠ 0 → (∀ i, a1 i (f1 t) = v i (f2 r t)) →
     c4a_f P A F G (f1 t) = c4a_f Q B M N (f2 r t) := by
    if eq : ∀ i, a1 i ∘ f1 =ᶠ[nhds 0] v i ∘ f2 r then
     have ft : a1 J ∘ f1 =ᶠ[nhds 0] fun t => a1 J 0 + t ^ (D * k) :=
      (c4a_K (continuousAt_id.pow D) (zero_pow n2) fg).mono fun _ h => by
       dsimp only [Function.comp_apply, a1, f1]
       simpa only [Pi.div_apply, Pi.pow_apply, id, ← pow_mul] using h
     have it : a1 I ∘ f1 =ᶠ[nhds 0] fun _ => 1 :=
      (c4a_K hf1.continuousAt z1 (n0 S h1)).mono fun _ h => div_self h.2
     filter_upwards [eventually_all.2 fun i => (eq i).eventually_nhds, it.eventually_nhds,
      ft.eventually_nhds, hf1.eventually_analyticAt, (y r).eventually_analyticAt,
      c4a_K hf1.continuousAt z1 (n0 S h1), c4a_K (y r).continuousAt (z2 r) (n0 Z h2)]
      with t gt it ft d1 d2 u1 u2 t0 _
     have cr := c4a_cr (a := fun i => a1 i (f1 t)) (b := fun i => deriv (a1 i ∘ f1) t)
      (fun h => c4a_E (it.self_of_nhds.symm.trans (congr_fun h I))) fun ⟨c, e⟩ => by
       have d0 : deriv (a1 I ∘ f1) t = 0 := (EventuallyEq.deriv_eq it).trans (deriv_const t 1)
       have c0 : c = 0 := by
        simpa [show a1 I (f1 t) = 1 from it.self_of_nhds, d0] using (congr_fun e I).symm
       exact c4a_w (Nat.cast_ne_zero.2 (c4a_w n2 l)) (c4a_J _ t0)
        (((EventuallyEq.deriv_eq ft).trans ((hasDerivAt_pow _ t).const_add _).deriv).symm.trans
         (by simp [congr_fun e J, c0]))
     have py {q V X Y} (c : FlagChart C q V X Y) {f : ℂ → ℂ} (d : c4a_A f t) (hz : f t ∈ V)
       (u : X (f t) I ≠ 0) (g : ∀ i, a1 i ∘ f1 =ᶠ[nhds t] (fun w => X w i / X w I) ∘ f) :
       projMk (Y (f t)) (c.hY _ hz) = projMk _ cr := projMk_eq_cross3
      (by have gi i : a1 i (f1 t) = X (f t) i / X (f t) I := (g i).self_of_nhds
          simp only [gi, div_eq_mul_inv, mul_right_comm _ (X _ I)⁻¹, ← Finset.sum_mul,
           c.hinc _ hz, zero_mul])
      (by let s := (X (f t) I ^ 2)⁻¹ * deriv f t
          have gd i : deriv (a1 i ∘ f1) t = (deriv X (f t) i * X (f t) I - X (f t) i *
            deriv X (f t) I) * s := ((g i).deriv_eq.trans ((c4a_dq c.hV hz c.hdX i I u).comp t
           d.differentiableAt.hasDerivAt).deriv).trans (by dsimp [s]; ring)
          have h1 := c.hleg _ hz; have h2 := c.hinc _ hz; simp only [c4a_Q] at h1 h2
          simp only [gd, c4a_Q]; linear_combination X (f t) I * s * h1 - deriv X (f t) I * s * h2)
     dsimp only [c4a_f]; rw [c4a_a S u1.1, c4a_a Z u2.1]
     exact Prod.ext (c4a_k u1.2 u2.2 fun i => (gt i).self_of_nhds)
      ((py S d1 u1.1 u1.2 fun _ => .rfl).trans (py Z d2 u2.1 u2.2 gt).symm)
    else
     have ⟨j, hj⟩ : ∃ j, ¬(fun t => a1 j (f1 t) - v j (f2 r t)) =ᶠ[nhds 0] 0 := by_contra
      fun h => eq fun j => (c4a_v.1 fun n => h ⟨j, n⟩).mono fun _ => c4a_z.1
     exact (eventually_nhdsWithin_iff.1 (((c4a_i (qa S h1 j) hf1 z1).fun_sub (c4a_i (qa Z h2 j)
      (y r) (z2 r))).eventually_eq_zero_or_eventually_ne_zero.resolve_left hj)).mono
      fun _ h o ha => (h o (c4a_z.2 (ha j))).elim
   rcases c4a_n (eventually_all.2 br) with ⟨d, hd, db⟩
   refine ⟨_, c4a_h L1 (c4a_K ck k0 (Metric.ball_mem_nhds 0 (pow_pos hd D))), _, L2,
    fun z ⟨⟨zL, zf⟩, zb⟩ w ⟨wL, wf⟩ ne ha i => ?_⟩
   rcases exists_root_pow_eq p2 (w := W z) with ⟨t, ht⟩
   by_cases t0 : t = 0
   · rw [← zL, ← ht, t0, zero_pow n2, v1]
   have pw : R w ^ D = (t ^ k) ^ D := by
    rw [← pow_mul, mul_comm, pow_mul, ht]
    dsimp only [Pi.div_apply] at zf wf; linear_combination zf - wf - ha J + a0 J
   rcases (pow_eq_pow_iff_root p2 (c4a_J k t0)).1 pw with ⟨r, hr⟩
   have u1 : f1 t = z := (congr_arg H ht).trans zL
   have u2 : f2 r t = w := (congr_arg L hr.symm).trans wL
   exact (ne (u1 ▸ u2 ▸ db (c4a_Y.2 <| lt_of_not_ge fun h => not_lt_of_ge
     (pow_le_pow_left₀ hd.le h D) (by simpa [← ht, norm_pow] using zb)) r t0
     fun j => by simpa only [u1, u2] using ha j)).elim
  else
   rcases t2_separation e0 with ⟨U1, U2, o1, o2, m1, m2, d⟩
   exact ⟨(Prod.fst ⁻¹' U1) ×ˢ (Prod.fst ⁻¹' U2), (o1.preimage continuous_fst).prod
    (o2.preimage continuous_fst), ⟨m1, m2⟩,
    fun _ _ _ _ ⟨a, b⟩ _ e => (disjoint_left.1 d a (e ▸ b)).elim⟩
 choose O hO hm sp using fun x : ↑(C ×ˢ C) => lc x.1 x.2; have hK := isFlagAlg_isCompact hC.alg
 rcases (hK.prod hK).elim_finite_subcover O hO (fun x h => c4a_R.2 ⟨⟨x, h⟩, hm _⟩) with ⟨T, hT⟩
 refine (T.image fun t => t.1.1.1).finite_toSet.subset fun _ ⟨p, hp, q, hq, ne, k, D⟩ => ?_
 rcases mem_iUnion₂.1 (hT (mk_mem_prod hp hq)) with ⟨t, ht, m⟩
 exact Finset.mem_image.2 ⟨t, ht, (sp t p hp q hq m ne (k.trans D.symm)).symm.trans k⟩
open Metric Set in
private lemma FlagCurve.avoid_line {C : Set FlagPt} {a b : ℕ} {K : ℤ} (hC : FlagCurve C a b K) {B :
 Set (ComplexProj 3)} (hB : B.Finite) : ∃ (r : Fin 3 → ℂ) (hr : r ≠ 0), projMk r hr ∉ Prod.snd '' C
 ∧ ∀ q ∈ B, q ∉ projLine r := by
 let E (w : ℂ × ℂ) : c4a_V := ![1, w.1, w.2]
 have D w : E w ≠ 0 := fun h => c4a_E (congr_fun h 0)
 let F w := projMk (E w) (D w)
 have Z (p : ↑(C ∩ (Prod.snd ⁻¹' (F '' closedBall 0 1)))) : ∃ (R : ℝ), ∃ L, ∃ f : ℂ → ℂ × ℂ, ∃ U,
   0 ≤ R ∧ LipschitzWith L ((closedBall 0 R).domRestrict f) ∧ IsOpen U ∧ p.1 ∈ U ∧
   ∀ q ∈ C, q ∈ U → ∀ w, q.2 = F w → w ∈ f '' closedBall 0 R := by
  rcases hC.chart p.1 p.2.1 with ⟨V, X, Y, c⟩; rcases p.2.2 with ⟨_, -, he⟩
  rcases (c4a_b _ _).1 ((c4a_2 c.hp).trans he.symm) with ⟨s, hs, y⟩
  rcases c4a_n (c4a_h (c4a_u c) ((c4a_i' c.hV c.h0 c.hdY 0).continuousAt.eventually_ne
   (by simpa [E] using (congr_fun y 0).trans_ne (c4a_w hs c4a_E)))) with ⟨r, hr, d⟩
  have j : closedBall 0 (r / 2) ⊆ c4a_B r := closedBall_subset_ball (half_lt_self hr)
  rcases c4a_lp c4a_F j (f := fun z => (Y z 1 / Y z 0, Y z 2 / Y z 0)) (fun _ h =>
   ((c4a_dq c.hV (d h).1 c.hdY 1 0 (d h).2).differentiableAt.prodMk
    (c4a_dq c.hV (d h).1 c.hdY 2 0 (d h).2).differentiableAt).differentiableWithinAt) with ⟨L, N⟩
  rcases c4a_bl c (half_pos hr) fun _ h => (d (j (c4a_bc h))).1 with ⟨U, o, m, A⟩
  refine ⟨r / 2, L, _, U, (half_pos hr).le, N, o, m, fun q hq u w hw => ?_⟩
  rcases A q hq u with ⟨z, l, rfl⟩; have k := d (j (c4a_bc l))
  dsimp only [c4a_f] at hw; rw [c4a_a c k.1] at hw; have g := (c4a_pw _ _).1 hw
  exact ⟨z, c4a_bc l, Prod.ext ((div_eq_iff k.2).2
   (by simpa [E, mul_comm] using g 1 0))
   ((div_eq_iff k.2).2 (by simpa [E, mul_comm] using g 2 0))⟩
 choose R L f U J N I G H using Z
 rcases ((isFlagAlg_isCompact hC.alg).inter_right (((isCompact_closedBall _ _).image
  (c4a_t (continuous_pi fun i => by
   fin_cases i <;> [exact continuous_const; exact continuous_fst; exact continuous_snd]) D)
  ).isClosed.preimage continuous_snd)).elim_finite_subcover U I
  (fun x h => c4a_R.2 ⟨⟨x, h⟩, G _⟩) with ⟨T, hT⟩
 have ln (q : hB.toFinset) : ∃ L, ∃ g : ℂ → ℂ × ℂ,
   LipschitzWith L ((closedBall 0 1).domRestrict g) ∧
   ∀ w ∈ ball (0 : ℂ × ℂ) 1, q.1 ∈ projLine (E w) → w ∈ g '' closedBall 0 1 := by
  rcases c4a_y q.1 with ⟨v, n, W⟩; classical
  let a : ℂ × ℂ := if v 1 ≠ 0 then (-v 0 / v 1, 0) else (0, -v 0 / v 2)
  let b : ℂ × ℂ := if v 1 ≠ 0 then (-v 2 / v 1, 1) else (1, 0)
  rcases c4a_lp isOpen_univ (subset_univ _) (f := fun z : ℂ => a + z • b) (by fun_prop) with ⟨L, N⟩
  refine ⟨L, _, N, fun w hw hh => ?_⟩; have S := (c4a_Y.1 hw).le
  have h0 : v 0 + w.1 * v 1 + w.2 * v 2 = 0 := by simpa [E, c4a_Q] using hh v n W
  if h1 : v 1 ≠ 0 then exact ⟨w.2, mem_closedBall_zero_iff.2 ((norm_snd_le w).trans S), Prod.ext
   (by dsimp [a, b]; rw [if_pos h1, if_pos h1]; dsimp
       rw [← mul_div_assoc, ← add_div, div_eq_iff h1]; linear_combination -h0) (by simp [a, b, h1])⟩
  else
   have e := c4a_v.1 h1; have h2 : v 2 ≠ 0 := fun e2 => n <| funext fun i => by
    fin_cases i <;> [simpa [e, e2] using h0; exact e; exact e2]
   exact ⟨w.1, mem_closedBall_zero_iff.2 ((norm_fst_le w).trans S), Prod.ext (by simp [a, b, e])
    (by dsimp [a, b]; rw [if_neg h1, if_neg h1]; dsimp
        rw [mul_zero, add_zero, div_eq_iff h2]; linear_combination -h0 + w.1 * e)⟩
 choose M g O P using ln
 rcases exists_not_mem_iUnion_lipschitz_complex (Sum.elim (fun t : T => R t.1) fun _ => 1)
  (Sum.elim (fun t : T => L t.1) M) (Sum.elim (fun t : T => f t.1) g) (Sum.rec (fun t => N t.1) O)
  (Sum.rec (fun t => J t.1) fun _ => zero_le_one) 0 1 one_pos with ⟨w, S, Q⟩
 refine ⟨E w, D w, fun ⟨p, hp, pw⟩ => ?_, fun q hq hh =>
  Q (c4a_R.2 ⟨.inr ⟨q, hB.mem_toFinset.2 hq⟩, P _ w S hh⟩)⟩
 rcases mem_iUnion₂.1 (hT ⟨hp, w, c4a_bc S, pw.symm⟩) with ⟨t, ht, m⟩
 exact Q (c4a_R.2 ⟨.inl ⟨t, ht⟩, H t p hp m w pw⟩)
private lemma FlagCurve.transverse_of_avoid {C : Set FlagPt} {a b : ℕ} {K : ℤ} (hC : FlagCurve C a b
 K) {r : Fin 3 → ℂ} (hr : r ≠ 0) (hsnd : projMk r hr ∉ Prod.snd '' C) (hram : ∀ p ∈ flagRam₁ C, p.1
 ∉ projLine r) : ∀ p ∈ C, ∀ V X Y, FlagChart C p V X Y → (∑ i : Fin 3, r i * X 0 i) = 0 → (∑ i : Fin
 3, r i * deriv X 0 i) ≠ 0 :=
 fun p hp V X Y c h1 h2 => let _ := hC; hsnd <| c4a_d hp c
  (fun e => hram p ⟨hp, V, X, Y, c, e⟩ (c.hp ▸ c4a_l (c.hX 0 c.h0) h1)) hr h1 h2
private structure InKummerPos (C : Set FlagPt) : Prop where
 no_two : ∀ (x y : Fin 3 → ℂ) (hx : x ≠ 0) (hy : y ≠ 0),
  (projMk x hx, projMk y hy) ∈ C → ∀ i j : Fin 3, i ≠ j → x i ≠ 0 ∨ x j ≠ 0
 not_snd : ∀ (i : Fin 3) (he : (Pi.single i (1 : ℂ) : Fin 3 → ℂ) ≠ 0),
  projMk (Pi.single i 1) he ∉ Prod.snd '' C
 trans : ∀ p ∈ C, ∀ V X Y, FlagChart C p V X Y → ∀ i : Fin 3, X 0 i = 0 → deriv X 0 i ≠ 0
 inj_coord : ∀ p ∈ C, ∀ q ∈ C, p.1 = q.1 →
  (∃ i : Fin 3, p.1 ∈ projLine (Pi.single i 1)) → p = q
open Set in
private lemma FlagCurve.exists_kummer_pos {C : Set FlagPt} {a b : ℕ} {K : ℤ} (hC : FlagCurve C a b
 K) (ha : 1 ≤ a) : ∃ C₁ : Set FlagPt, FlagCurve C₁ a b K ∧ InKummerPos C₁ := by
 let D := Prod.fst '' flagRam₁ C ∪ flagDbl₁ C
 have S := ((hC.ram₁_finite ha).image Prod.fst).union hC.dbl₁_finite
 let A r := Prod.fst '' {p ∈ C | p.1 ∈ projLine r}
 have T {B} (fB : B.Finite) : ∃ r, ∃ o : r ≠ 0, projMk r o ∉ Prod.snd '' C ∧
   (∀ q ∈ D ∪ B, q ∉ projLine r) ∧ (A r).Finite := by
  rcases hC.avoid_line (S.union fB) with ⟨r, o, hs, hb⟩
  rcases hC.lin₁_deg (hC.lin₁_nonvan_of_not_snd o hs ha) with ⟨_, F, -, e, Y, -⟩
  exact ⟨r, o, hs, hb, (F.finite_toSet.image _).subset
   (image_mono fun p ⟨m, l⟩ => c4a_9 e ⟨m, (Y p m).2 l⟩)⟩
 rcases T finite_empty with ⟨E, J, W, Z, P⟩; rcases c4a_D.1 J with ⟨I, w0⟩
 let v := cross3 E (Pi.single (I + 1) 1)
 have d : v ≠ 0 := fun h => w0 (by
  have := congr_fun h (I + 2); fin_cases I <;> simpa [v, cross3] using this)
 rcases T (P.union (finite_singleton (projMk v d))) with ⟨n, L, s1, b1, Q⟩
 have cr : cross3 E n ≠ 0 := c4a_cr J fun ⟨_, e⟩ => b1 _ (.inr (.inr rfl)) <| c4a_l d
  (by simp [e, v, cross3, c4a_Q]; ring)
 rcases T ((P.union Q).union (finite_singleton (projMk _ cr))) with ⟨G, O, s2, y, -⟩
 have dt : (∑ i, E i * cross3 n G i) ≠ 0 := fun h => y _ (.inr (.inr rfl)) <| c4a_l cr
  ((by simp [cross3, c4a_Q]; ring : (∑ i, G i * cross3 E n i) = _).trans h)
 let R := ![E, n, G]; let φ := Matrix.of R; rcases mat3_inv dt with ⟨g, f, s, -⟩
 change φ * g = 1 at s; have z i : R i ≠ 0 := by fin_cases i <;> assumption
 have rs i : projMk (R i) (z i) ∉ Prod.snd '' C := by fin_cases i <;> assumption
 have rb i q (h : q ∈ D) : q ∉ projLine (R i) := by
  fin_cases i <;> [exact Z q (.inl h); exact b1 q (.inl h); exact y q (.inl h)]
 have U {p : FlagPt} {i} (h : (flagAct φ g f p).1 ∈ projLine (Pi.single i 1)) :
   p.1 ∈ projLine (R i) := by
  rcases c4a_y p.1 with ⟨x, hx, ex⟩; rw [← ex]
  exact c4a_l hx (by
   simpa [Pi.single_apply, φ, R, Matrix.mulVec, dotProduct] using
    h (φ.mulVec x) (c4a_G f hx) (by rw [flagAct, ← ex, projLin_mk]))
 refine ⟨flagAct φ g f '' C, hC.act f, ⟨?_, ?_, ?_, ?_⟩⟩
 · rintro w _ H _ ⟨p, hp, e⟩ i j ij; by_contra b
   have l k (hk : ¬w k ≠ 0) : p.1 ∈ projLine (R k) :=
    U (by rw [c4a_1 e]; exact c4a_l H (by simp [Pi.single_apply, c4a_v.1 hk]))
   have m {u v : Fin 3} (lt : u < v) (hu : p.1 ∈ projLine (R u)) (d : p.1 ∈ projLine (R v)) :
     False := by
    fin_cases u <;> fin_cases v <;> simp at lt
    · exact b1 _ (.inr (.inl ⟨p, ⟨hp, hu⟩, rfl⟩)) d
    · exact y _ (.inr (.inl (.inl ⟨p, ⟨hp, hu⟩, rfl⟩))) d
    · exact y _ (.inr (.inl (.inr ⟨p, ⟨hp, hu⟩, rfl⟩))) d
   exact (lt_or_gt_of_ne ij).elim (m · (l i (b ∘ .inl)) (l j (b ∘ .inr)))
    (m · (l j (b ∘ .inr)) (l i (b ∘ .inl)))
 · rintro i he ⟨_, ⟨p, hp, rfl⟩, e⟩; refine rs i ⟨p, hp, ?_⟩
   have t := congr_arg (projLin φ.transpose g.transpose (c4a_3.1 (c4a_Z f))) e
   simp only [flagAct, projLin_leftInv, projLin_mk] at t
   exact t.trans ((c4a_b _ (z i)).2 ⟨1, c4a_E,
    funext fun _ => by simp [φ, R, Matrix.mulVec, dotProduct, Pi.single_apply]⟩)
 · rintro _ ⟨p, hp, rfl⟩ V M N c' i h0 d0; have c := c'.act s
   rw [image_image, image_congr fun x _ => c4a_j f x, image_id', c4a_j] at c
   have mv v : (∑ k, R i k * g.mulVec v k) = v i := by
    change (φ.mulVec (g.mulVec v)) i = v i; rw [c4a_6, s, Matrix.one_mulVec]
   exact hC.transverse_of_avoid (z i) (rs i) (fun q hq => rb i q.1 (.inl ⟨q, hq, rfl⟩)) p hp V _ _
    c ((mv _).trans h0) (by rw [deriv_mulVec_comp g (c'.hdX.differentiableAt (c4a_u c')), mv, d0])
 · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ t ⟨i, Y⟩; by_contra hn
   have e1 := congr_arg (projLin g φ s) t; simp only [flagAct, projLin_leftInv] at e1
   exact rb i p.1 (.inr ⟨p, hp, q, hq, fun e => hn (congr_arg _ e), rfl, e1.symm⟩) (U Y)
private lemma c4a_pi {m} (hm : 1 ≤ m) {c : ℂ} (hc : c ≠ 0) : ∃ g, c4a_A g 0 ∧ g 0 = 0 ∧
  (∀ᶠ z in nhds 0, g ((c + z) ^ m - c ^ m) = z) ∧ ∀ᶠ u in nhds 0, (c + g u) ^ m - c ^ m = u :=
 c4a_li (((c4a_H.add analyticAt_id).pow m).sub c4a_H)
  (by simp) (((((hasDerivAt_id 0).const_add c).pow m).sub_const _).deriv.trans_ne
   (by simpa using c4a_w (Nat.cast_ne_zero.2 (by omega : m ≠ 0)) (c4a_J _ hc)))
open Metric in
private lemma isOpenMap_pow_complex {m : ℕ} (hm : 1 ≤ m) (W : Set ℂ) (hW : IsOpen W) : IsOpen ((fun
 z : ℂ => z ^ m) '' W) := by
 rw [isOpen_iff]; rintro _ ⟨w, hw, rfl⟩; rcases isOpen_iff.1 hW w hw with ⟨e, c, f⟩
 by_cases h0 : w = 0
 · subst h0; refine ⟨e ^ m, pow_pos c m, fun y hy => ?_⟩
   rcases exists_root_pow_eq hm (w := y) with ⟨t, rfl⟩; refine ⟨t, f (c4a_Y.2 ?_), rfl⟩
   simp only [mem_ball, zero_pow (by omega : m ≠ 0), dist_zero_right, norm_pow] at hy
   exact lt_of_not_ge fun h => not_lt_of_ge (pow_le_pow_left₀ c.le h m) hy
 · rcases c4a_pi hm h0 with ⟨g, i, k, -, R⟩
   rcases c4a_n (c4a_h R (c4a_K i.continuousAt k (Metric.ball_mem_nhds 0 c))) with ⟨d, j, s⟩
   refine ⟨d, j, fun y hy => ?_⟩
   rcases s (c4a_Y.2 (by simpa [dist_eq_norm] using hy)) with ⟨a, b⟩
   exact ⟨w + g (y - w ^ m), f (by simpa [dist_eq_norm] using b), by linear_combination a⟩
private lemma sep_roots_delta {m : ℕ} (hm : 1 ≤ m) {c : ℂ} (hc : c ≠ 0) : ∃ δ : ℝ, 0 < δ ∧ ∀ a b :
 ℂ, a ^ m = b ^ m → ‖a - c‖ < δ → ‖b - c‖ < δ → a = b := by
 rcases c4a_pi hm hc with ⟨_, -, -, h, -⟩; rcases c4a_n h with ⟨d, g, f⟩
 refine ⟨d, g, fun a b e ha hb' => ?_⟩
 have u := f (c4a_Y.2 ha); have v := f (c4a_Y.2 hb')
 simp only [add_sub_cancel] at u v; rw [e] at u; linear_combination v - u
private noncomputable def powVec (m : ℕ) (u : Fin 3 → ℂ) : Fin 3 → ℂ := fun i => u i ^ m
private lemma powVec_ne {m : ℕ} {u : Fin 3 → ℂ} (hu : u ≠ 0) : powVec m u ≠ 0 :=
 let ⟨i, h⟩ := c4a_D.1 hu; fun e => c4a_J m h (congr_fun e i)
private noncomputable def kummerDual (m : ℕ) (u y : Fin 3 → ℂ) : Fin 3 → ℂ := fun i => y i * u i ^
 (m - 1)
private lemma kummerDual_ne {C : Set FlagPt} (hK : InKummerPos C) {m : ℕ} {u y : Fin 3 → ℂ} (hu : u
 ≠ 0) (hy : y ≠ 0) (hp : (projMk (powVec m u) (powVec_ne hu), projMk y hy) ∈ C) : kummerDual m u y ≠
 0 := by
 by_cases ha : ∀ i, u i ^ (m - 1) ≠ 0
 · exact let ⟨i, h⟩ := c4a_D.1 hy; fun e => c4a_w h (ha i) (congr_fun e i)
 have ⟨i0, u0, m0⟩ : ∃ i, u i = 0 ∧ m ≠ 0 := by_contra fun h => ha fun i =>
  if e : m = 0 then by simp [e] else c4a_J _ fun z => h ⟨i, z, e⟩
 have ⟨j, ne, yj⟩ : ∃ j ≠ i0, y j ≠ 0 := by_contra fun h => by
  have a j (d : j ≠ i0) := c4a_v.1 fun n => h ⟨j, d, n⟩
  exact hK.not_snd i0 (c4a_E (α := ℂ) <| by simpa using congr_fun · i0)
   ⟨_, hp, (c4a_b hy _).2 ⟨y i0, fun e => hy (funext fun j =>
    if d : j = i0 then d ▸ e else a j d),
    funext fun j => by by_cases d : j = i0 <;> simp [d, a]⟩⟩
 exact fun e => c4a_w yj (c4a_J _ fun z => (hK.no_two _ y _ hy hp i0 j ne.symm).elim
  (· (by simp [powVec, u0, zero_pow m0])) (· (by simp [powVec, z, zero_pow m0]))) (congr_fun e j)
private def kummerCurve (m : ℕ) (C : Set FlagPt) : Set FlagPt := {q | ∃ (u v y : Fin 3 → ℂ) (hu : u
 ≠ 0) (hv : v ≠ 0) (hy : y ≠ 0), q = (projMk u hu, projMk v hv) ∧ (projMk (powVec m u) (powVec_ne
 hu), projMk y hy) ∈ C ∧ ∀ a b : Fin 3, v a * kummerDual m u y b = v b * kummerDual m u y a}
open MvPolynomial in
private lemma kummerCurve_isFlagAlg {C : Set FlagPt} (halg : IsFlagAlg C) (m : ℕ) (hm : 1 ≤ m) :
 IsFlagAlg (kummerCurve m C) := by
 let _ := hm; rcases halg with ⟨S, z, rfl⟩
 let F (k : Fin 6) : c4a_P (Fin 6 ⊕ Fin 3) :=
  if h : k.1 < 3 then X (.inl (fin6L ⟨k.1, h⟩)) ^ m else X (.inr ⟨k.1 - 3, by omega⟩)
 let G (i j : Fin 3) : c4a_P (Fin 6 ⊕ Fin 3) :=
  X (.inl (fin6R i)) * X (.inr j) * X (.inl (fin6L j)) ^ (m - 1)
 have K P u v y : eval (Sum.elim (pairVec u v) y) (aeval F P) = eval (pairVec (powVec m u) y) P :=
  (eval_aeval_poly F P _).trans <| congr_arg (eval · P) <| funext fun k => by
   by_cases h : k.1 < 3 <;> simp [F, h, fin6L, pairVec, powVec]
 have L a b u v y : eval (Sum.elim (pairVec u v) y) (G a b - G b a) = 0 ↔
   v a * kummerDual m u y b = v b * kummerDual m u y a := by
  simp [G, pairVec_L, pairVec_R, c4a_z, kummerDual, mul_assoc]
 let H := isWeightedHomogeneous_X ℂ (M := ℕ) (σ := Fin 6 ⊕ Fin 3)
 have N (i : Fin 3) : ¬i.1 + 3 < 3 := by omega
 have I {P d} (w : Fin 6 ⊕ Fin 3 → ℕ) b c (hP : c4a_W (flagW b) P d) (hL : ∀ i, m *
   w (.inl (fin6L i)) = c * flagW b (fin6L i)) (hR : ∀ i, w (.inr i) = c * flagW b (fin6R i)) :
   c4a_W w (aeval F P) (c * d) := isWeightedHomog_aeval hP F fun k => by
  by_cases h : k.1 < 3 <;> simp only [F, h, ↓reduceDIte]
  · exact (hL ⟨k.1, h⟩).trans (show _ = c * flagW b k by simp [flagW, fin6L, h]) ▸ c4a_p (H w _) m
  · exact isWh_X w _ (by simpa [flagW, fin6R, h, N] using hR ⟨k.1 - 3, by omega⟩)
 have J (w : Fin 6 ⊕ Fin 3 → ℕ) a b d (h : ∀ i j, w (.inl (fin6R i)) + w (.inr j) +
   (m - 1) * w (.inl (fin6L j)) = d) : c4a_W w (G a b - G b a) d :=
  let f i j : c4a_W w (G i j) d := h i j ▸ ((H w _).mul (H w _)).mul (c4a_p (H w _) _)
  (f a b).sub (f b a)
 rcases multihomog_proj_elim flagW (aeval F '' S ∪ Set.range fun p : Fin 3 × Fin 3 =>
  G p.1 p.2 - G p.2 p.1) (by
   rintro _ (⟨P, hP, rfl⟩ | ⟨⟨a, b⟩, rfl⟩)
   · rcases z P hP with ⟨d, l⟩; exact ⟨⟨fun t => if t then m * d true else 0, fun t => by
      cases t <;> [simpa using I _ false 0 (l false) (by simp [flagW, fin6L]) (by simp);
       exact I _ true m (l true) (by simp [flagW, fin6L]) (by simp [flagW, fin6R, N])]⟩,
      d false, by
      simpa using I _ false 1 (l false) (by simp [flagW, fin6L]) (by simp [flagW, fin6R, N])⟩
   · exact ⟨⟨fun t => if t then m - 1 else 1, fun t => by
      cases t <;> exact J _ a b _ (by simp [flagW, fin6L, fin6R, N])⟩, 1,
      J _ a b 1 (by simp)⟩) with ⟨T, x, A⟩
 refine ⟨T, x, Set.Subset.antisymm ?_ fun q ha => ?_⟩
 · rintro _ ⟨u, v, y, _, _, g, rfl, p, w⟩ _ _ _ _ e Q k; rcases x Q k with ⟨_, d⟩
   refine c4a_sp d e ((A _).1 ⟨y, g, ?_⟩ Q k); rintro _ (⟨P, s, rfl⟩ | ⟨⟨a, b⟩, rfl⟩)
   · exact (K P u v y).trans (p _ _ _ _ rfl P s)
   · exact (L a b u v y).2 (w a b)
 · rcases q with ⟨D, B⟩; rcases c4a_y D with ⟨u, r, rfl⟩
   rcases c4a_y B with ⟨v, o, rfl⟩; rcases (A _).2 (ha u v r o rfl) with ⟨y, g, n⟩
   exact ⟨u, v, y, r, o, g, rfl, fun _ _ _ _ e P k => let ⟨_, d⟩ := z P k
    c4a_sp d e ((K P u v y).symm.trans (n _ (.inl ⟨P, k, rfl⟩))),
    fun a b => (L a b u v y).1 (n _ (.inr ⟨(a, b), rfl⟩))⟩

private lemma c4b_ss (i : Fin 3) (f : Fin 3 → ℂ) :
    (∑ k, (Pi.single i (1 : ℂ) : Fin 3 → ℂ) k * f k) = f i := by simp [Pi.single_apply]

private lemma c4b_ln {i : Fin 3} {u : Fin 3 → ℂ} (hu : u ≠ 0) :
    projMk u hu ∈ projLine (Pi.single i 1) ↔ u i = 0 :=
  ⟨fun h => by simpa [c4b_ss] using h u hu rfl, fun h _ hx e => by
    rcases (projMk_eq_iff hx hu).1 e with ⟨_, -, rfl⟩; simp [c4b_ss, h]⟩

private lemma c4b_mc {n : ℕ} {u v : Fin n → ℂ} {hu : u ≠ 0} {hv : v ≠ 0} (h : u = v) :
    projMk u hu = projMk v hv := by subst h; rfl

private lemma c4b_f3 (i : Fin 3) : i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 1 ≠ i + 2 ∧
    ∀ k, k = i ∨ k = i + 1 ∨ k = i + 2 :=
  ⟨by fin_cases i <;> omega, by fin_cases i <;> omega, by fin_cases i <;> omega,
    fun k => by fin_cases i <;> fin_cases k <;> simp⟩

private lemma c4b_rn (m k : ℕ) : primRoot m ^ k ≠ 0 := pow_ne_zero k (Complex.exp_ne_zero _)

private lemma c4b_rp {m : ℕ} (hm : 1 ≤ m) (k : ℕ) : (primRoot m ^ k) ^ m = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, primRoot_pow_self hm, one_pow]

private noncomputable def c4bT (m : ℕ) (j : Fin 3) (r s : ℕ) (u : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun i => (if i = j + 1 then primRoot m ^ r else if i = j + 2 then primRoot m ^ s else 1) * u i

private lemma c4b_tp {m : ℕ} (hm : 1 ≤ m) (j : Fin 3) (r s : ℕ) (u : Fin 3 → ℂ) :
    powVec m (c4bT m j r s u) = powVec m u :=
  funext fun i => by dsimp [powVec, c4bT]; split_ifs <;> simp [mul_pow, c4b_rp hm]

private lemma c4b_tn {m : ℕ} (j : Fin 3) (r s : ℕ) {u : Fin 3 → ℂ} (hu : u ≠ 0) :
    c4bT m j r s u ≠ 0 := fun h => hu (funext fun i => by
  have e := congr_fun h i; dsimp [c4bT] at e; split_ifs at e
  · exact (mul_eq_zero.1 e).resolve_left (c4b_rn m r)
  · exact (mul_eq_zero.1 e).resolve_left (c4b_rn m s)
  · simpa using e)

private lemma c4b_qe {m : ℕ} {u u' y y' : Fin 3 → ℂ} {hu : u ≠ 0} {hu' : u' ≠ 0} {hy : y ≠ 0}
    {hy' : y' ≠ 0} {d : kummerDual m u y ≠ 0} {d' : kummerDual m u' y' ≠ 0} {c : ℂ} (hc : c ≠ 0)
    (ue : u = c • u') (ye : projMk y hy = projMk y' hy') :
    (projMk u hu, projMk (kummerDual m u y) d) = (projMk u' hu', projMk (kummerDual m u' y') d') :=
  by rcases (projMk_eq_iff hy hy').1 ye with ⟨b, hb, rfl⟩
     refine Prod.ext ((projMk_eq_iff hu hu').2 ⟨c, hc, ue⟩) ((projMk_eq_iff d d').2
       ⟨b * c ^ (m - 1), mul_ne_zero hb (pow_ne_zero _ hc), funext fun _ => ?_⟩)
     simp only [kummerDual, ue, Pi.smul_apply, smul_eq_mul, mul_pow]; ring

private lemma c4b_nz {C : Set FlagPt} (hK : InKummerPos C) {m : ℕ} (hm : 1 ≤ m) {u y : Fin 3 → ℂ}
    {hu : u ≠ 0} {hy : y ≠ 0} (hp : (projMk (powVec m u) (powVec_ne hu), projMk y hy) ∈ C)
    {i j : Fin 3} (h0 : u i = 0) (ne : j ≠ i) : u j ≠ 0 := fun e =>
  have z : (0 : ℂ) ^ m = 0 := zero_pow (by omega)
  (hK.no_two _ y _ hy hp i j ne.symm).elim (fun h => h (by simp [powVec, h0, z]))
    fun h => h (by simp [powVec, e, z])

private lemma c4b_al {m : ℕ} (hm : 1 ≤ m) (j : Fin 3) {u u' : Fin 3 → ℂ} (hu : u ≠ 0) (hu' : u' ≠ 0)
    (he : projMk (powVec m u) (powVec_ne hu) = projMk (powVec m u') (powVec_ne hu')) :
    ∃ (a b : Fin m) (c : ℂ), c ≠ 0 ∧ u = c • c4bT m j a.1 b.1 u' := by
  rcases (projMk_eq_iff _ _).1 he with ⟨x, hx, ce⟩
  rcases exists_root_pow_eq hm (w := x) with ⟨t, ht⟩
  have t0 : t ≠ 0 := fun h => hx (by rw [← ht, h, zero_pow (by omega)])
  choose rf hrf using fun i : Fin 3 => show ∃ r : Fin m, u i = t * (primRoot m ^ r.1 * u' i) by
    have p : (t⁻¹ * u i) ^ m = u' i ^ m := by rw [mul_pow, inv_pow, ht,
      show u i ^ m = x * u' i ^ m from congr_fun ce i, inv_mul_cancel_left₀ hx]
    rcases eq_or_ne (u' i) 0 with h0 | h0
    · rw [h0, zero_pow (by omega)] at p; exact ⟨⟨0, by omega⟩, by
        simp [h0, (mul_eq_zero.1 (eq_zero_of_pow_eq_zero p)).resolve_left (inv_ne_zero t0)]⟩
    · exact ((pow_eq_pow_iff_root hm h0).1 p).imp fun _ r => by rw [← r, mul_inv_cancel_left₀ t0]
  rcases c4b_f3 j with ⟨h1, h2, h3, cv⟩
  have sb : ∀ r s, primRoot m ^ s * primRoot m ^ ((r + s * (m - 1)) % m) = primRoot m ^ r :=
    fun r s => by
      have k : primRoot m ^ ((r + s * (m - 1)) % m) = primRoot m ^ (r + s * (m - 1)) := by
        conv_rhs => rw [← Nat.div_add_mod (r + s * (m - 1)) m, pow_add, pow_mul,
          primRoot_pow_self hm, one_pow, one_mul]
      rw [k, ← pow_add, show s + (r + s * (m - 1)) = r + s * (m - 1 + 1) by ring,
        Nat.sub_add_cancel hm, pow_add, mul_comm s, pow_mul, primRoot_pow_self hm, one_pow, mul_one]
  let f i : Fin m := ⟨((rf i).1 + (rf j).1 * (m - 1)) % m, Nat.mod_lt _ (by omega)⟩
  refine ⟨f (j + 1), f (j + 2), t * primRoot m ^ (rf j).1, mul_ne_zero t0 (c4b_rn m _),
    funext fun i => ?_⟩
  rcases cv i with rfl | rfl | rfl
  · simp [c4bT, h1.symm, h2.symm, hrf, mul_assoc]
  · simp only [Pi.smul_apply, smul_eq_mul, c4bT, if_true, hrf, f]
    rw [mul_assoc t, ← mul_assoc (primRoot m ^ _), sb]
  · simp only [Pi.smul_apply, smul_eq_mul, c4bT, if_neg h3.symm, if_true, hrf, f]
    rw [mul_assoc t, ← mul_assoc (primRoot m ^ _), sb]

private def c4bR (m : ℕ) (C : Set FlagPt) (q p : FlagPt) : Prop :=
  p ∈ C ∧ ∃ (u v y : Fin 3 → ℂ) (hu : u ≠ 0) (hv : v ≠ 0) (hy : y ≠ 0),
    q = (projMk u hu, projMk v hv) ∧ p = (projMk (powVec m u) (powVec_ne hu), projMk y hy) ∧
    ∀ i j, v i * kummerDual m u y j = v j * kummerDual m u y i

private noncomputable def c4bP (m : ℕ) (C : Set FlagPt) (q : FlagPt) : FlagPt :=
  open scoped Classical in Classical.epsilon (c4bR m C q)

private def c4bM (q : FlagPt) : Prop := ∃ i : Fin 3, q.1 ∈ projLine (Pi.single i 1)

private lemma c4b_pr {m : ℕ} {C : Set FlagPt} {q : FlagPt} (hq : q ∈ kummerCurve m C) :
    c4bR m C q (c4bP m C q) := by
  classical rcases hq with ⟨u, v, y, hu, hv, hy, rfl, hp, w⟩
  exact Classical.epsilon_spec (p := c4bR m C _) ⟨_, hp, u, v, y, hu, hv, hy, rfl, rfl, w⟩

private lemma c4b_qd {m : ℕ} {C : Set FlagPt} (hK : InKummerPos C) {q : FlagPt}
    (hq : q ∈ kummerCurve m C) : ∃ (u y : Fin 3 → ℂ) (hu : u ≠ 0) (hy : y ≠ 0)
      (hp : (projMk (powVec m u) (powVec_ne hu), projMk y hy) ∈ C),
      c4bP m C q = (projMk (powVec m u) (powVec_ne hu), projMk y hy) ∧
      q = (projMk u hu, projMk (kummerDual m u y) (kummerDual_ne hK hu hy hp)) := by
  rcases c4b_pr hq with ⟨hp, u, v, y, hu, hv, hy, qe, pe, wd⟩
  exact ⟨u, y, hu, hy, pe ▸ hp, pe, qe.trans (Prod.ext rfl ((projMk_eq_iff_wedge hv _).2 wd))⟩

private lemma c4b_qa {C : Set FlagPt} {m : ℕ} (hK : InKummerPos C) (hm : 1 ≤ m) {q : FlagPt}
    (hq : q ∈ kummerCurve m C) (i : Fin 3) :
    q.1 ∈ projLine (Pi.single i 1) ↔ (c4bP m C q).1 ∈ projLine (Pi.single i 1) := by
  rcases c4b_qd hK hq with ⟨u, _, hu, _, _, pe, qe⟩; rw [pe, qe]; simp only [c4b_ln, powVec]
  exact ⟨fun h => by rw [h, zero_pow (by omega)], eq_zero_of_pow_eq_zero⟩

private lemma c4b_pe {m : ℕ} {C : Set FlagPt} (hK : InKummerPos C) (hm : 1 ≤ m)
    {q p : FlagPt} (hr : c4bR m C q p) : c4bP m C q = p := by
  classical
  have un : ∀ {p1 p2}, c4bR m C q p1 → c4bR m C q p2 → p1 = p2 := by
    rintro _ _ ⟨p1, u1, v1, y1, hu1, hv1, hy1, q1, rfl, w1⟩
      ⟨p2, u2, v2, y2, hu2, hv2, hy2, q2, rfl, w2⟩
    have qe := q1.symm.trans q2
    rcases (projMk_eq_iff hu2 hu1).1 (congr_arg Prod.fst qe).symm with ⟨a, ha, rfl⟩
    have e1 : projMk (powVec m u1) (powVec_ne hu1) = projMk (powVec m (a • u1)) (powVec_ne hu2) :=
      (projMk_eq_iff _ _).2 ⟨(a ^ m)⁻¹, inv_ne_zero (pow_ne_zero m ha), funext fun _ => by
        simp [powVec, mul_pow, inv_mul_cancel_left₀ (pow_ne_zero m ha)]⟩
    by_cases al : ∀ i, u1 i ≠ 0
    · rcases (projMk_eq_iff (kummerDual_ne hK hu1 hy1 p1) (kummerDual_ne hK hu2 hy2 p2)).1
        (((projMk_eq_iff_wedge hv1 _).2 w1).symm.trans ((congr_arg Prod.snd qe).trans
          ((projMk_eq_iff_wedge hv2 _).2 w2))) with ⟨c, c0, ce⟩
      refine Prod.ext e1 ((projMk_eq_iff hy1 hy2).2 ⟨c * a ^ (m - 1), mul_ne_zero c0
        (pow_ne_zero _ ha), funext fun i => mul_right_cancel₀ (pow_ne_zero (m - 1) (al i)) ?_⟩)
      have h := congr_fun ce i
      simp only [kummerDual, Pi.smul_apply, smul_eq_mul, mul_pow] at h ⊢; linear_combination h
    · refine hK.inj_coord _ p1 _ p2 e1 (Classical.not_not.1 fun n => al fun i hi => n ⟨i,
        (c4b_ln _).2 (by simp [powVec, hi, zero_pow (by omega : m ≠ 0)])⟩)
  exact un (Classical.epsilon_spec (p := c4bR m C q) ⟨p, hr⟩) hr

open Set in
private lemma c4b_pc {m : ℕ} {C : Set FlagPt} (halg : IsFlagAlg C) (hK : InKummerPos C)
    (hm : 1 ≤ m) : ContinuousOn (c4bP m C) (kummerCurve m C) := by
  let S := {x : Fin 3 → ℂ // x ≠ 0}
  let qf (a : S × S) : FlagPt := (projMk a.1.1 a.1.2, projMk a.2.1 a.2.2)
  have hG : IsClosed {z : FlagPt × FlagPt | c4bR m C z.1 z.2} := by
    rw [← (isOpenQuotMap_flag.prodMap isOpenQuotMap_flag).isQuotientMap.isClosed_preimage]
    have e : Prod.map qf qf ⁻¹' {z | c4bR m C z.1 z.2} = {t | qf t.2 ∈ C} ∩
        ⋂ (i) (j), {t | t.2.1.1 i * t.1.1.1 j ^ m = t.2.1.1 j * t.1.1.1 i ^ m} ∩
          {t | t.1.2.1 i * kummerDual m t.1.1.1 t.2.2.1 j =
            t.1.2.1 j * kummerDual m t.1.1.1 t.2.2.1 i} := ext fun
      ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, ⟨⟨x, hx⟩, ⟨y, hy⟩⟩⟩ => by
      simp only [mem_preimage, mem_inter_iff, mem_iInter, Prod.map]
      refine ⟨?_, fun ⟨hp, h⟩ => ⟨hp, u, v, y, hu, hv, hy, rfl, Prod.ext
        ((projMk_eq_iff_wedge hx (powVec_ne hu)).2 fun i j => (h i j).1) rfl, fun i j => (h i j).2⟩⟩
      rintro ⟨hp, u', v', y', hu', hv', hy', e1, e2, hw⟩
      rcases (projMk_eq_iff hu hu').1 (congr_arg Prod.fst e1) with ⟨a, -, rfl⟩
      rcases (projMk_eq_iff hv hv').1 (congr_arg Prod.snd e1) with ⟨b, -, rfl⟩
      rcases (projMk_eq_iff hx _).1 (congr_arg Prod.fst e2) with ⟨_, -, rfl⟩
      rcases (projMk_eq_iff hy hy').1 (congr_arg Prod.snd e2) with ⟨d, -, rfl⟩
      refine ⟨hp, fun i j => ⟨by simp [powVec, mul_pow]; ring, ?_⟩⟩
      change b * v' i * (d * y' j * (a * u' j) ^ (m - 1)) =
        b * v' j * (d * y' i * (a * u' i) ^ (m - 1)); rw [mul_pow, mul_pow]
      have h := hw i j; dsimp only [kummerDual] at h; linear_combination b * d * a ^ (m - 1) * h
    have c (f : (S × S) × S × S → S) (hf : Continuous f) i : Continuous fun t => (f t).1 i :=
      (continuous_apply i).comp (continuous_subtype_val.comp hf)
    have u := c _ (continuous_fst.comp continuous_fst)
    have v := c _ (continuous_snd.comp continuous_fst)
    have x := c _ (continuous_fst.comp continuous_snd)
    have y := c _ (continuous_snd.comp continuous_snd)
    exact e ▸ ((isFlagAlg_isClosed halg).preimage
      (isOpenQuotMap_flag.continuous.comp continuous_snd)).inter (isClosed_iInter fun i =>
      isClosed_iInter fun j => (isClosed_eq ((x i).mul ((u j).pow m))
        ((x j).mul ((u i).pow m))).inter (isClosed_eq ((v i).mul ((y j).mul ((u j).pow (m - 1))))
        ((v j).mul ((y i).mul ((u i).pow (m - 1))))))
  have _ : CompactSpace (ComplexProj 3) := isCompact_univ_iff.1 (isCompact_complexProj 2)
  refine continuousOn_iff_isClosed.2 fun K Kc =>
    ⟨Prod.fst '' ({z | c4bR m C z.1 z.2} ∩ (kummerCurve m C ×ˢ K)),
      ((hG.inter ((isFlagAlg_isClosed (kummerCurve_isFlagAlg halg m hm)).prod Kc)).isCompact.image
        continuous_fst).isClosed, ext fun q =>
      ⟨fun ⟨p, hq⟩ => ⟨⟨(q, c4bP m C q), ⟨c4b_pr hq, hq, p⟩, rfl⟩, hq⟩,
        fun ⟨⟨(_, _), ⟨r, hq, p⟩, rfl⟩, _⟩ => ⟨show c4bP m C _ ∈ K by rwa [c4b_pe hK hm r], hq⟩⟩⟩

private def c4bQ (j : Fin 3) (Q : (Fin 3 → ℂ) → Prop) : Set FlagPt :=
  {q | ∃ (u : Fin 3 → ℂ) (hu : u ≠ 0), q.1 = projMk u hu ∧ u j ≠ 0 ∧ Q fun i => u i / u j}

private lemma c4b_qm {j : Fin 3} {Q : (Fin 3 → ℂ) → Prop} {u : Fin 3 → ℂ} (hu : u ≠ 0)
    (v : ComplexProj 3) : (projMk u hu, v) ∈ c4bQ j Q ↔ u j ≠ 0 ∧ Q fun i => u i / u j :=
  ⟨fun ⟨_, hu', e, a, b⟩ => by
    rcases (projMk_eq_iff hu hu').1 e with ⟨c, hc, rfl⟩
    exact ⟨mul_ne_zero hc a, by simpa [mul_div_mul_left _ _ hc] using b⟩, fun h => ⟨u, hu, rfl, h⟩⟩

private lemma c4b_qo {j : Fin 3} {Q : (Fin 3 → ℂ) → Prop}
    (ho : ∀ r, Q r → ∀ᶠ s in nhds r, Q s) : IsOpen (c4bQ j Q) := by
  rw [isOpen_flagPt_iff, isOpen_iff_mem_nhds]; intro a h; rcases (c4b_qm a.1.2 _).1 h with ⟨aj, hQ⟩
  have cr : ContinuousAt (fun (x : Fin 3 → ℂ) i => x i / x j) a.1.1 := by
    fun_prop (disch := exact aj)
  exact ((continuous_subtype_val.comp continuous_fst).continuousAt.eventually
    (((continuous_apply j).continuousAt.eventually_ne aj).and
      (cr.eventually (ho _ hQ)))).mono fun t => (c4b_qm t.1.2 _).2

open Metric in
private lemma c4b_o1 {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0) (hd : deriv f 0 ≠ 0) :
    analyticOrderAt f 0 = 1 := by
  rcases Metric.eventually_nhds_iff.1 hf.eventually_analyticAt with ⟨r, hr, hb⟩
  have n := isOpen_ball.mem_nhds (mem_ball_self (x := (0 : ℂ)) hr)
  exact hf.analyticOrderAt_eq_natCast.2 ⟨dslope f 0, ((Complex.differentiableOn_dslope n).2
    fun _ h => (hb h).differentiableAt.differentiableWithinAt).analyticAt n, by rwa [dslope_same],
    Filter.Eventually.of_forall fun z => by
      rcases eq_or_ne z 0 with rfl | z0; · simp [h0]
      simp [dslope_of_ne _ z0, slope_def_field, h0, mul_div_cancel₀ _ z0]⟩

private lemma c4b_ap {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) {e : ℕ} (he : 1 ≤ e) :
    AnalyticAt ℂ (fun w => f (w ^ e)) 0 :=
  AnalyticAt.comp (g := f) (f := fun w => w ^ e) (by rwa [zero_pow (by omega)])
    (analyticAt_id.pow e)

private lemma c4b_ep {P : ℂ → Prop} (hP : ∀ᶠ z in nhds (0 : ℂ), P z) {e : ℕ} (he : 1 ≤ e) :
    ∀ᶠ w in nhds (0 : ℂ), P (w ^ e) :=
  (continuous_pow e).continuousAt.tendsto.eventually (by rwa [zero_pow (by omega)])

private lemma c4b_op {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) {n e : ℕ} (he : 1 ≤ e)
    (ho : analyticOrderAt f 0 = (n : ℕ∞)) :
    analyticOrderAt (fun w => f (w ^ e)) 0 = ((e * n : ℕ) : ℕ∞) := by
  rcases hf.analyticOrderAt_eq_natCast.1 ho with ⟨g, hg, g0, gv⟩
  exact (c4b_ap hf he).analyticOrderAt_eq_natCast.2 ⟨_, c4b_ap hg he, by rwa [zero_pow (by omega)],
    (c4b_ep gv he).mono fun _ h => by simpa only [sub_zero, smul_eq_mul, ← pow_mul] using h⟩

private lemma c4b_im {F : ℂ → Fin 3 → ℂ} (hF : AnalyticAt ℂ F 0) (h0 : F 0 ≠ 0)
    (hi : ¬ ∃ c : ℂ, deriv F 0 = c • F 0) : ∀ᶠ w in nhds 0, ¬ ∃ c : ℂ, deriv F w = c • F w := by
  rcases Function.ne_iff.1 h0 with ⟨j, hj⟩
  have ⟨i, ij⟩ : ∃ i, deriv F 0 i * F 0 j ≠ deriv F 0 j * F 0 i := by
    by_contra h; exact hi ⟨deriv F 0 j / F 0 j, funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj]
      exact Classical.not_not.1 fun n => h ⟨i, n⟩⟩
  have c k := (coord_an k).comp hF
  have ga : AnalyticAt ℂ (fun w => deriv (fun t => F t i) w * F w j -
      F w i * deriv (fun t => F t j) w) 0 := ((c i).deriv.mul (c j)).sub ((c i).mul (c j).deriv)
  filter_upwards [hF.eventually_analyticAt, ga.continuousAt.eventually_ne (by
    rw [(hasDerivAt_coord hF.differentiableAt i).deriv,
      (hasDerivAt_coord hF.differentiableAt j).deriv, mul_comm (F 0 i)]
    exact sub_ne_zero.2 ij)] with w hw hn ⟨_, e⟩
  refine hn ?_
  rw [(hasDerivAt_coord hw.differentiableAt i).deriv,
    (hasDerivAt_coord hw.differentiableAt j).deriv, e]; simp only [Pi.smul_apply, smul_eq_mul]; ring

open Filter Metric Set in
private lemma c4b_ch {C : Set FlagPt} {m : ℕ} (halg : IsFlagAlg C)
    (hch : ∀ p ∈ C, ∃ V X Y, FlagChart C p V X Y) (hK : InKummerPos C) (hm : 2 ≤ m)
    {q : FlagPt} (hq : q ∈ kummerCurve m C) : open scoped Classical in
    let ef := if c4bM q then m else 1
    ∃ (V' : Set ℂ) (U' W' : ℂ → Fin 3 → ℂ) (V : Set ℂ) (X Y : ℂ → Fin 3 → ℂ),
      FlagChart (kummerCurve m C) q V' U' W' ∧ FlagChart C (c4bP m C q) V X Y ∧
      (∀ i, analyticOrderAt (fun w => U' w i) 0 =
        if q.1 ∈ projLine (Pi.single i 1) then 1 else 0) ∧
      ∀ w ∈ V', w ^ ef ∈ V ∧
        c4bP m C (flagChartMap q V' U' W' w) = flagChartMap (c4bP m C q) V X Y (w ^ ef) ∧
        W' w = kummerDual m (U' w) (Y (w ^ ef)) := by
  classical
  have hm1 : 1 ≤ m := by omega
  rcases c4b_qd hK hq with ⟨u1, _, hu1, _, hp, pe, qe⟩
  rcases hch _ (pe.symm ▸ hp) with ⟨V, X, Y, hc⟩
  rcases (projMk_eq_iff _ _).1 (congr_arg Prod.fst (hc.hp.trans pe)) with ⟨ax, hax, xe⟩
  rcases exists_root_pow_eq hm1 (w := ax) with ⟨tx, htx⟩
  have p0 : (0 : ℂ) ^ m = 0 := zero_pow (by omega)
  have tx0 : tx ≠ 0 := fun h => hax (by rw [← htx, h, p0])
  let u0 := tx • u1; have hu0 : u0 ≠ 0 := smul_ne_zero tx0 hu1
  have hX0 : X 0 = powVec m u0 := funext fun i => by simp [xe, u0, powVec, mul_pow, htx]
  have hp0 : (projMk (powVec m u0) (powVec_ne hu0), projMk (Y 0) (hc.hY 0 hc.h0)) ∈ C := by
    rw [c4b_mc hX0.symm]; exact hc.mapsTo hc.h0
  have d0 := kummerDual_ne hK hu0 (hc.hY 0 hc.h0) hp0
  have q0e : q = (projMk u0 hu0, projMk (kummerDual m u0 (Y 0)) d0) :=
    qe.trans (c4b_qe tx0 rfl (congr_arg Prod.snd (hc.hp.trans pe))).symm
  have aX i := analyticAt_coord hc.hV hc.h0 hc.hdX i
  have aY i := analyticAt_coord hc.hV hc.h0 hc.hdY i
  have dX0 := hc.hdX.differentiableAt (hc.hV.mem_nhds hc.h0)
  have mk : ∀ e, 1 ≤ e → ∀ (U : ℂ → Fin 3 → ℂ), AnalyticAt ℂ U 0 → U 0 = u0 →
      (∀ i, analyticOrderAt (fun w => U w i) 0 = if q.1 ∈ projLine (Pi.single i 1) then 1 else 0) →
      (∀ᶠ w in nhds 0, ∀ i, U w i ^ m = X (w ^ e) i) → ∀ j0, u0 j0 ≠ 0 →
      ((¬ ∃ c : ℂ, deriv U 0 = c • U 0) ∨ ¬ ∃ c : ℂ,
        deriv (fun t => kummerDual m (U t) (Y (t ^ e))) 0 = c • kummerDual m u0 (Y 0)) →
      ∀ {P : ℂ → Prop}, (∀ᶠ w in nhds 0, P w) →
      (∀ {w1 w2}, P w1 → P w2 → w1 ^ e = w2 ^ e → ∀ {c : ℂ}, c ≠ 0 → U w1 = c • U w2 → w1 = w2) →
      (∀ {r : ℝ}, 0 < r → (∀ w ∈ ball (0 : ℂ) r, P w ∧ U w j0 ≠ 0) → ∀ Ws, IsOpen Ws →
        Ws ⊆ ball 0 r → ∃ Uo : Set FlagPt, IsOpen Uo ∧
          (∀ w ∈ Ws, ∀ h1 h2, (projMk (U w) h1, h2) ∈ Uo) ∧
          ∀ w0 ∈ Ws, ∀ (u : Fin 3 → ℂ) (hu : u ≠ 0) (v : ComplexProj 3), (projMk u hu, v) ∈ Uo →
            (∀ i, (u i / u j0) ^ m = (U w0 i / U w0 j0) ^ m) →
            ∃ w ∈ Ws, w ^ e = w0 ^ e ∧ u j0 ≠ 0 ∧ ∀ i, u i / u j0 = U w i / U w j0) →
      ∃ V' U' W' V1 X1 Y1, FlagChart (kummerCurve m C) q V' U' W' ∧
        FlagChart C (c4bP m C q) V1 X1 Y1 ∧
        (∀ i, analyticOrderAt (fun w => U' w i) 0 =
          if q.1 ∈ projLine (Pi.single i 1) then 1 else 0) ∧
        ∀ w ∈ V', w ^ e ∈ V1 ∧
          c4bP m C (flagChartMap q V' U' W' w) = flagChartMap (c4bP m C q) V1 X1 Y1 (w ^ e) ∧
          W' w = kummerDual m (U' w) (Y1 (w ^ e)) := by
    intro e he U hUa hU0 ou hUp j0 uj im0 P hP hinj hop; let W w := kummerDual m (U w) (Y (w ^ e))
    have hW0 : W 0 = kummerDual m u0 (Y 0) := by simp [W, hU0, zero_pow (by omega : e ≠ 0)]
    have hWa : AnalyticAt ℂ W 0 := analyticAt_pi_iff.2 fun i =>
      (c4b_ap (aY i) he).mul (((coord_an i).comp hUa).pow (m - 1))
    rcases Metric.eventually_nhds_iff.1 (hP.and
      ((((coord_an j0).comp hUa).continuousAt.eventually_ne (by simpa [hU0] using uj)).and
      ((c4b_ep (hc.hV.mem_nhds hc.h0) he).and (hUp.eventually_nhds.and
      ((hWa.continuousAt.eventually_ne (hW0 ▸ d0)).and (hUa.eventually_analyticAt.and
      (hWa.eventually_analyticAt.and (im0.elim (fun h => (c4b_im hUa (hU0 ▸ hu0) h).mono
        fun _ => Or.inl) fun h => (c4b_im hWa (hW0 ▸ d0) (hW0.symm ▸ h)).mono
        fun _ => Or.inr)))))))) with ⟨r, hr, hb⟩
    let B := ball (0 : ℂ) r
    have Un w (hw : w ∈ B) : U w ≠ 0 := fun h => (hb hw).2.1 (congr_fun h j0)
    have rl w (hw : w ∈ B) : c4bR m C (projMk (U w) (Un w hw), projMk (W w) (hb hw).2.2.2.2.1)
        (projMk (X (w ^ e)) (hc.hX _ (hb hw).2.2.1), projMk (Y (w ^ e)) (hc.hY _ (hb hw).2.2.1)) :=
      ⟨hc.mapsTo (hb hw).2.2.1, U w, W w, _, _, _, _, rfl,
        Prod.ext (c4b_mc (funext (hb hw).2.2.2.1.self_of_nhds).symm) rfl, fun _ _ => mul_comm _ _⟩
    have hc' : FlagChart (kummerCurve m C) q B U W := {
        hV := isOpen_ball, h0 := mem_ball_self hr
        hdX := fun _ hw => (hb hw).2.2.2.2.2.1.differentiableAt.differentiableWithinAt
        hdY := fun _ hw => (hb hw).2.2.2.2.2.2.1.differentiableAt.differentiableWithinAt
        hX := Un, hY := fun _ hw => (hb hw).2.2.2.2.1
        hp := (Prod.ext (c4b_mc hU0) (c4b_mc hW0)).trans q0e.symm
        himm := fun _ hw => (hb hw).2.2.2.2.2.2.2
        hinc := fun w hw => by
          rw [← hc.hinc _ (hb hw).2.2.1]; refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [W, kummerDual]; rw [← (hb hw).2.2.2.1.self_of_nhds i,
            show U w i ^ m = U w i * U w i ^ (m - 1) by rw [← pow_succ', Nat.sub_add_cancel hm1]]
          ring
        hleg := fun w hw => (mul_eq_zero.1 (show (m : ℂ) * ∑ i, W w i * deriv U w i = 0 by
          rw [Finset.mul_sum, show (∑ i, (m : ℂ) * (W w i * deriv U w i)) =
              (e : ℂ) * w ^ (e - 1) * ∑ i, Y (w ^ e) i * deriv X (w ^ e) i by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            have l := ((hasDerivAt_coord (hb hw).2.2.2.2.2.1.differentiableAt i).pow m).deriv
            have r' := ((hasDerivAt_coord (hc.hdX.differentiableAt
              (hc.hV.mem_nhds (hb hw).2.2.1)) i).comp w (hasDerivAt_pow e w)).deriv
            dsimp [W, kummerDual]; linear_combination Y (w ^ e) i * (l.symm.trans
              ((EventuallyEq.deriv_eq ((hb hw).2.2.2.1.mono fun _ h => h i)).trans r')),
            hc.hleg _ (hb hw).2.2.1, mul_zero])).resolve_left (Nat.cast_ne_zero.2 (by omega))
        injOn := fun _ h1 _ h2 h => by
          rcases (projMk_eq_iff _ _).1 (congr_arg Prod.fst h) with ⟨_, c0, ce⟩
          exact hinj (hb h1).1 (hb h2).1 (hc.injOn _ (hb h1).2.2.1 _ (hb h2).2.2.1
            ((c4b_pe hK hm1 (rl _ h1)).symm.trans
              ((congr_arg (c4bP m C) h).trans (c4b_pe hK hm1 (rl _ h2))))) c0 ce
        open_map := fun Ws hWs hs => by
          rcases hc.open_map _ (isOpenMap_pow_complex he Ws hWs)
            (by rintro _ ⟨_, hw, rfl⟩; exact (hb (hs hw)).2.2.1) with ⟨Ub, hUb, Ube⟩
          rcases continuousOn_iff'.1 (c4b_pc halg hK hm1) Ub hUb with ⟨Up, hUp, Upe⟩
          rcases hop hr (fun _ h => ⟨(hb h).1, (hb h).2.1⟩) Ws hWs hs with ⟨Uo, hUo, Um, Ub'⟩
          refine ⟨Up ∩ Uo, hUp.inter hUo, Subset.antisymm ?_ ?_⟩
          · rintro _ ⟨w, wB, wW, rfl⟩
            rcases rl w wB with ⟨pC, u, v, y, hu, hv, hy, e1, e2, wd⟩
            have qC : _ ∈ kummerCurve m C := ⟨u, v, y, hu, hv, hy, e1, e2 ▸ pC, wd⟩
            refine ⟨qC, ((Set.ext_iff.1 Upe _).1 ⟨?_, qC⟩).1, Um w wW _ _⟩
            change c4bP m C _ ∈ Ub; rw [c4b_pe hK hm1 (rl w wB)]
            exact ((Set.ext_iff.1 Ube _).1 ⟨w ^ e, (hb wB).2.2.1, ⟨w, wW, rfl⟩, rfl⟩).2
          · rintro q' ⟨qC, qP, qO⟩
            have pU : c4bP m C q' ∈ C ∩ Ub := ⟨(c4b_pr qC).1, ((Set.ext_iff.1 Upe q').2 ⟨qP, qC⟩).1⟩
            rw [← Ube] at pU; rcases pU with ⟨_, _, ⟨w0, hw0, rfl⟩, e0⟩
            rcases c4b_qd hK qC with ⟨u, _, hu, _, _, pe', rfl⟩
            rcases (projMk_eq_iff _ _).1 (congr_arg Prod.fst (pe'.symm.trans e0)) with ⟨x, hx, xe⟩
            have u0p := (hb (hs hw0)).2.2.2.1.self_of_nhds
            rcases Ub' w0 hw0 u hu _ qO (fun i => by
              rw [div_pow, div_pow, u0p i, u0p j0, show u i ^ m = x * _ from congr_fun xe i,
                show u j0 ^ m = x * _ from congr_fun xe j0, mul_div_mul_left _ _ hx]) with
              ⟨w, wW, we, huj, rat⟩
            have Uj := (hb (hs wW)).2.1
            exact ⟨w, hs wW, wW, c4b_qe (hy' := hc.hY _ (hb (hs wW)).2.2.1) (div_ne_zero huj Uj)
              (funext fun i => by
              rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff Uj]
              linear_combination (div_eq_div_iff huj Uj).1 (rat i))
              (by simpa only [we] using congr_arg Prod.snd (pe'.symm.trans e0))⟩ }
    refine ⟨B, U, W, V, X, Y, hc', hc, ou, fun w hw => ⟨(hb hw).2.2.1, ?_, rfl⟩⟩
    rw [flagChartMap_eq hc' hw, flagChartMap_eq hc (hb hw).2.2.1]; exact c4b_pe hK hm1 (rl w hw)
  have rt {i} (hi : u0 i ≠ 0) := exists_analytic_mth_root (aX i) hm1 (c₀ := u0 i)
    (by simp [hX0, powVec]) (by simp [hX0, powVec, pow_ne_zero m hi])
  have ro (k : Fin 3) c d (r : Fin 3 → ℂ) (h : ‖r k - c‖ < d) : ∀ᶠ s in nhds r, ‖s k - c‖ < d :=
    (((continuous_apply k).continuousAt (x := r)).sub continuousAt_const).norm.eventually
      (gt_mem_nhds h)
  by_cases hram : c4bM q
  · dsimp only; simp only [if_pos hram]; rcases hram with ⟨i0, hi0⟩
    have ui0 : u0 i0 = 0 := (c4b_ln hu0).1 (by rwa [q0e] at hi0)
    rcases c4b_f3 i0 with ⟨h10, h20, -, hcov⟩
    have unz {j} := c4b_nz hK hm1 (hu := hu0) hp0 ui0 (j := j); have uj1 := unz h10
    have Xi0 : X 0 i0 = 0 := by simp [hX0, powVec, ui0, p0]
    rcases (aX i0).analyticOrderAt_eq_natCast.1 (c4b_o1 (aX i0) Xi0 (by
      rw [(hasDerivAt_coord dX0 i0).deriv]; exact hK.trans _ (pe.symm ▸ hp) V X Y hc i0 Xi0)) with
      ⟨h, hh, hh0, hhv⟩
    rcases exists_root_pow_eq hm1 (w := h 0) with ⟨ch, hch⟩
    have ch0 : ch ≠ 0 := fun e => hh0 (by rw [← hch, e, p0])
    rcases exists_analytic_mth_root hh hm1 hch hh0 with ⟨g, hg, hg0, hgv⟩
    choose G hG hG0 hGv using fun s : {j // j ≠ i0} => rt (unz s.2)
    let U w i := if hi : i = i0 then w * g (w ^ m) else G ⟨i, hi⟩ (w ^ m)
    have hU0 : U 0 = u0 := funext fun i => by by_cases hi : i = i0 <;> simp [U, hi, ui0, p0, hG0]
    have hUa i : AnalyticAt ℂ (fun w => U w i) 0 := by
      by_cases hi : i = i0 <;> simp only [U, hi, dite_true, dite_false]
      · exact analyticAt_id.mul (c4b_ap hg hm1)
      · exact c4b_ap (hG _) hm1
    let ph w := U w i0 / U w (i0 + 1)
    have hph : AnalyticAt ℂ ph 0 := (hUa i0).div (hUa _) (by simp [hU0, uj1])
    have ph0 : ph 0 = 0 := by simp [ph, hU0, ui0]
    have dUi : deriv (fun w => U w i0) 0 = ch := by simp only [U, dite_true]; simpa [p0, hg0]
      using ((hasDerivAt_id 0).fun_mul (c4b_ap hg hm1).differentiableAt.hasDerivAt).deriv
    rcases exists_analytic_local_inverse hph ph0 (by
      rw [((hUa i0).differentiableAt.hasDerivAt.fun_div
        (hUa _).differentiableAt.hasDerivAt (by simp [hU0, uj1])).deriv]
      simp [dUi, hU0, ui0, uj1, ch0]) with ⟨ps, hps, -, psL, -⟩
    rcases Metric.eventually_nhds_iff.1 hps.eventually_analyticAt with ⟨rp, hrp, hbp⟩
    rcases sep_roots_delta hm1 (div_ne_zero (unz h20) uj1) with ⟨d, hd, sep⟩
    exact mk m hm1 U (analyticAt_pi_iff.2 hUa) hU0 (fun i => by
        rw [q0e, c4b_ln]; by_cases hi : i = i0
        · subst hi; rw [if_pos ui0]; exact (hUa i).analyticOrderAt_eq_natCast.2 ⟨_, c4b_ap hg hm1,
            by rw [p0, hg0]; exact ch0, Eventually.of_forall fun _ => by simp [U]⟩
        · rw [if_neg (unz hi)]; exact (hUa i).analyticOrderAt_eq_zero.2 (by simp [hU0, unz hi]))
      (by filter_upwards [c4b_ep hhv hm1, c4b_ep hgv hm1,
            eventually_all.2 fun s => c4b_ep (hGv s) hm1] with w h1 h2 h3 i
          by_cases hi : i = i0
          · subst hi; simp only [U, dite_true, mul_pow, h2]; simpa using h1.symm
          · simp only [U, hi, dite_false, h3 ⟨i, hi⟩])
      (i0 + 1) uj1 (Or.inl fun ⟨_, e⟩ => ch0 (by
        rw [← dUi, (hasDerivAt_coord (analyticAt_pi_iff.2 hUa).differentiableAt i0).deriv, e]
        simp [hU0, ui0]))
      (P := fun w => ps (ph w) = w ∧ ‖ph w‖ < rp ∧
        ‖U w (i0 + 2) / U w (i0 + 1) - u0 (i0 + 2) / u0 (i0 + 1)‖ < d)
      (psL.and ((hph.continuousAt.norm.eventually (by simpa [ph0] using gt_mem_nhds hrp)).and
        ((((hUa (i0 + 2)).div (hUa (i0 + 1)) (by simpa [hU0] using uj1)).sub
          (analyticAt_const (v := u0 (i0 + 2) / u0 (i0 + 1)))).continuousAt.norm.eventually
          (by simpa [hU0] using gt_mem_nhds hd))))
      (fun {w1 w2} p1 p2 _ {_} c0 e => by
        rw [← p1.1, ← p2.1, show ph w1 = ph w2 by simp [ph, e, mul_div_mul_left _ _ c0]])
      fun {r} hr hP Ws hWs Wr => ⟨c4bQ (i0 + 1) fun s =>
          ‖s (i0 + 2) - u0 (i0 + 2) / u0 (i0 + 1)‖ < d ∧ ‖s i0‖ < rp ∧ ps (s i0) ∈ Ws,
        c4b_qo fun s ⟨a, b, c⟩ => (ro _ _ d s a).and
          ((((continuous_apply i0).continuousAt (x := s)).norm.eventually (gt_mem_nhds b)).and
            (((hbp (by simpa [dist_zero_right] using b)).continuousAt.comp
              (continuous_apply i0).continuousAt).eventually (hWs.mem_nhds c))),
        fun w hw h1 h2 =>
          let ⟨⟨a, b, c⟩, hj⟩ := hP w (Wr hw); (c4b_qm h1 h2).2 ⟨hj, c, b, a.symm ▸ hw⟩,
        fun w0 hw0 u hu v ho pr => by
          rcases (c4b_qm hu v).1 ho with ⟨huj, r1, -, psu⟩
          have ⟨r0, hz⟩ : ∃ r0 : Fin m, u i0 / u (i0 + 1) = primRoot m ^ r0.1 * ph w0 := by
            rcases eq_or_ne w0 0 with rfl | ne
            · have z0 : (u i0 / u (i0 + 1)) ^ m = 0 := by simp [pr i0, hU0, ui0, p0]
              exact ⟨⟨0, by omega⟩, by rw [eq_zero_of_pow_eq_zero z0, ph0, mul_zero]⟩
            · refine (pow_eq_pow_iff_root hm1 fun h0 : ph w0 = 0 => ne ?_).1 (pr i0)
              have z := (hP 0 (mem_ball_self hr)).1.1; rw [ph0] at z
              rw [← (hP w0 (Wr hw0)).1.1, h0, z]
          let w := primRoot m ^ r0.1 * w0
          have wm : w ^ m = w0 ^ m := by rw [mul_pow, c4b_rp hm1, one_mul]
          have wr : w ∈ ball (0 : ℂ) r := by
            simpa [w, Complex.norm_eq_one_of_pow_eq_one (c4b_rp hm1 _) (by omega)] using Wr hw0
          have en j (hj : j ≠ i0) : U w j = U w0 j := by simp [U, hj, wm]
          have pw : u i0 / u (i0 + 1) = ph w := by
            simpa only [ph, show U w i0 = primRoot m ^ r0.1 * U w0 i0 by simp [U, wm, w, mul_assoc],
              en _ h10, mul_div_assoc] using hz
          refine ⟨w, by rwa [← (hP w wr).1.1, ← pw], wm, huj, fun i => ?_⟩
          rcases hcov i with rfl | rfl | rfl
          · exact pw
          · rw [div_self huj, div_self (hP w wr).2]
          · exact sep _ _ (by rw [en _ h20, en _ h10]; exact pr _) r1 (hP w wr).1.2.2⟩
  · dsimp only; simp only [if_neg hram]
    have ua i : u0 i ≠ 0 := fun hi => hram ⟨i, by rw [q0e]; exact (c4b_ln hu0).2 hi⟩
    choose U hG hG0 hGv using fun i => rt (ua i)
    have hUa : AnalyticAt ℂ (fun z i => U i z) 0 := analyticAt_pi_iff.2 hG
    have hU0 : (fun i => U i 0) = u0 := funext hG0
    choose d hd sep using fun i => sep_roots_delta hm1 (div_ne_zero (ua i) (ua 0))
    have ou i : analyticOrderAt (fun w => U i w) 0 =
        if q.1 ∈ projLine (Pi.single i 1) then 1 else 0 := by
      rw [q0e, c4b_ln hu0, if_neg (ua i)]
      exact (hG i).analyticOrderAt_eq_zero.2 (by rw [hG0]; exact ua i)
    exact mk 1 le_rfl (fun z i => U i z) hUa hU0 ou
      (by simpa only [pow_one] using eventually_all.2 hGv) 0 (ua 0) (by
        by_cases h1 : ¬ ∃ c : ℂ, deriv (fun z i => U i z) 0 = c • u0; · exact Or.inl (by rwa [hU0])
        rcases Classical.not_not.1 h1 with ⟨c, ce⟩; simp only [pow_one]
        have p i : u0 i ^ (m - 1) * u0 i = u0 i ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm1]
        have dX i : deriv X 0 i = (m : ℂ) * c * u0 i ^ m := by
          rw [(hasDerivAt_coord dX0 i).deriv.symm.trans ((EventuallyEq.deriv_eq (hGv i)).symm.trans
            ((hasDerivAt_coord hUa.differentiableAt i).pow m).deriv), ce, hG0, ← p i]; simp; ring
        refine Or.inr fun ⟨c', ce'⟩ => ((hc.himm 0 hc.h0).resolve_left fun h =>
          h ⟨(m : ℂ) * c, funext fun i => by simp [dX i, hX0, powVec]⟩)
          ⟨c' - (m - 1) * c, funext fun i => mul_right_cancel₀ (pow_ne_zero m (ua i)) ?_⟩
        have hW : AnalyticAt ℂ (fun t => kummerDual m (fun k => U k t) (Y t)) 0 :=
          analyticAt_pi_iff.2 fun k => (aY k).mul ((hG k).pow (m - 1))
        have eq := ((hasDerivAt_coord hW.differentiableAt i).fun_mul
          (hasDerivAt_coord hUa.differentiableAt i)).deriv.symm.trans ((EventuallyEq.deriv_eq
          ((hGv i).mono fun _ ht => by dsimp [kummerDual]; rw [mul_assoc, ← pow_succ,
            Nat.sub_add_cancel hm1, ht])).trans ((hasDerivAt_coord (hc.hdY.differentiableAt
          (hc.hV.mem_nhds hc.h0)) i).fun_mul (hasDerivAt_coord dX0 i)).deriv)
        rw [ce', ce, dX i, hX0] at eq
        simp only [kummerDual, powVec, hG0, Pi.smul_apply, smul_eq_mul] at eq ⊢
        linear_combination (c' + c) * Y 0 i * p i - eq)
      (eventually_all.2 fun i => (((hG i).div (hG 0) (by simp [hG0, ua 0])).sub
        (analyticAt_const (v := u0 i / u0 0))).continuousAt.norm.eventually
        (by simpa [hG0] using gt_mem_nhds (hd i)))
      (fun {_ _} _ _ h {_} _ _ => by simpa only [pow_one] using h)
      fun {_} _ hP Ws _ Wr => ⟨c4bQ 0 fun s => ∀ i, ‖s i - u0 i / u0 0‖ < d i,
        c4b_qo fun s hs => eventually_all.2 fun i => ro i _ _ s (hs i),
        fun z hz h1 h2 => (c4b_qm h1 h2).2 (hP z (Wr hz)).symm,
        fun z hz u hu v ho pr => let ⟨u0', hr⟩ := (c4b_qm hu v).1 ho
          ⟨z, hz, rfl, u0', fun i => sep i _ _ (pr i) (hr i) ((hP z (Wr hz)).1 i)⟩⟩

open Finset in
private lemma c4b_fb {C : Set FlagPt} {m : ℕ} (hK : InKummerPos C) (hm : 1 ≤ m)
    {Ai : Fin 3 → Finset FlagPt}
    (hAi : ∀ i, (Ai i : Set FlagPt) = {p ∈ C | p.1 ∈ projLine (Pi.single i 1)}) (p : FlagPt) :
    open scoped Classical in let ef q := if c4bM q then m else 1
    ∃ F : Finset FlagPt, p ∈ C → (F : Set FlagPt) = {q ∈ kummerCurve m C | c4bP m C q = p} ∧
      ((∃ i, p ∈ Ai i) → F.card = m) ∧ (∀ q ∈ F, ef q = if ∃ i, p ∈ Ai i then m else 1) ∧
      (∑ q ∈ F, ef q) = m ^ 2 := by
  classical
  intro ef; by_cases hp : p ∈ C; swap; · exact ⟨∅, fun h => absurd h hp⟩
  rcases exists_rep p.1 with ⟨x, hx, px⟩; rcases exists_rep p.2 with ⟨y, hy, py⟩
  choose u0 hu0 using fun i => exists_root_pow_eq hm (w := x i)
  have z0 : (0 : ℂ) ^ m = 0 := zero_pow (by omega)
  have un : u0 ≠ 0 := fun h => hx (funext fun i => by rw [← hu0 i, h, Pi.zero_apply, z0])
  have pe : p = (projMk (powVec m u0) (powVec_ne un), projMk y hy) :=
    Prod.ext (px.symm.trans (c4b_mc (funext hu0).symm)) py.symm
  have pc j r s : (projMk (powVec m (c4bT m j r s u0)) (powVec_ne (c4b_tn j r s un)),
      projMk y hy) ∈ C := by rw [c4b_mc (c4b_tp hm j r s u0)]; exact pe ▸ hp
  let mk j (s : Fin m × Fin m) : FlagPt := (projMk (c4bT m j s.1.1 s.2.1 u0) (c4b_tn j _ _ un),
    projMk (kummerDual m (c4bT m j s.1.1 s.2.1 u0) y)
      (kummerDual_ne hK (c4b_tn j _ _ un) hy (pc j _ _)))
  have Fs j : ((univ.image (mk j) : Finset FlagPt) : Set FlagPt) =
      {q ∈ kummerCurve m C | c4bP m C q = p} := Set.ext fun q => by
    simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range]
    refine ⟨?_, fun ⟨qC, qp⟩ => ?_⟩
    · rintro ⟨s, rfl⟩; exact ⟨⟨_, _, y, _, _, hy, rfl, pc j s.1.1 s.2.1, fun _ _ => mul_comm _ _⟩,
        (c4b_pe hK hm ⟨pc j s.1.1 s.2.1, _, _, y, _, _, hy, rfl, rfl,
          fun _ _ => mul_comm _ _⟩).trans (by rw [pe]; exact Prod.ext (c4b_mc (c4b_tp hm ..)) rfl)⟩
    · rcases c4b_qd hK qC with ⟨u, _, hu, _, _, pe', rfl⟩
      have e := pe'.symm.trans (qp.trans pe)
      rcases c4b_al hm j hu un (congr_arg Prod.fst e) with ⟨a, b, _, hc, ce⟩
      exact ⟨(a, b), (c4b_qe hc ce (congr_arg Prod.snd e)).symm⟩
  have fe {j q} (hq : q ∈ univ.image (mk j)) : ef q = if ∃ i, p ∈ Ai i then m else 1 :=
    if_congr (exists_congr fun i => by
      rcases finset_mem_of_coe (Fs j) hq with ⟨qC, qp⟩
      rw [c4b_qa hK hm qC, qp, ← mem_coe, hAi, Set.mem_ofPred_eq, and_iff_right hp]) rfl rfl
  have ci {j} {a b : Fin m × Fin m} (uj : u0 j ≠ 0) (e : mk j a = mk j b) :
      c4bT m j a.1.1 a.2.1 u0 = c4bT m j b.1.1 b.2.1 u0 := by
    rcases c4b_f3 j with ⟨h1, h2, -⟩
    rcases (projMk_eq_iff _ _).1 (congr_arg Prod.fst e) with ⟨c, -, ce⟩
    have c1 : c = 1 := mul_right_cancel₀ uj (by
      simpa [c4bT, h1.symm, h2.symm] using (congr_fun ce j).symm)
    simpa [c1] using ce
  have ri := (rootsOfUnity_eq_image hm).2
  by_cases ex : ∃ i, p ∈ Ai i
  · rcases ex with ⟨i0, hi0⟩; rcases c4b_f3 i0 with ⟨h10, h20, -⟩
    have i2 : i0 + 1 + 2 = i0 := by fin_cases i0 <;> rfl
    have i1 : i0 + 1 + 1 = i0 + 2 := by fin_cases i0 <;> rfl
    have ui : u0 i0 = 0 := eq_zero_of_pow_eq_zero ((c4b_ln (powVec_ne un)).1
      (by have h := (finset_mem_of_coe (hAi i0) hi0).2; rwa [pe] at h))
    have tw (r s : Fin m) : c4bT m (i0 + 1) r.1 s.1 u0 = c4bT m (i0 + 1) r.1 0 u0 := funext
      fun _ => by dsimp [c4bT]; rw [i2]; split_ifs with _ h; · rfl
                  · simp [h, ui]
                  · rfl
    have cd : (univ.image (mk (i0 + 1))).card = m := by
      rw [show univ.image (mk (i0 + 1)) = univ.image fun r => mk (i0 + 1) (r, ⟨0, by omega⟩) from
        ext fun _ => by
          simp only [mem_image, mem_univ, true_and, Prod.exists]
          exact ⟨fun ⟨r, s, h⟩ => ⟨r, h ▸ Prod.ext (c4b_mc (tw r s).symm)
            (c4b_mc (by rw [tw r s]))⟩, fun ⟨r, h⟩ => ⟨r, ⟨0, by omega⟩, h⟩⟩,
        card_image_of_injective _ fun _ _ e => ri (mul_right_cancel₀
          (c4b_nz hK hm (hu := un) (pe ▸ hp) ui h20) (by
            simpa [c4bT, i1] using
              congr_fun (ci (c4b_nz hK hm (hu := un) (pe ▸ hp) ui h10) e) (i0 + 2))),
        card_fin]
    exact ⟨_, fun _ => ⟨Fs _, fun _ => cd, fun _ => fe, by
      rw [sum_congr rfl fun _ h => (fe h).trans (if_pos ⟨i0, hi0⟩), sum_const, cd, smul_eq_mul,
        sq]⟩⟩
  · have ua i : u0 i ≠ 0 := fun hi => ex ⟨i, finset_mem_of_set (hAi i)
      ⟨hp, by rw [pe]; exact (c4b_ln _).2 (by simp [powVec, hi, z0])⟩⟩
    exact ⟨_, fun _ => ⟨Fs 2, fun h => absurd h ex, fun _ => fe, by
      rw [sum_congr rfl fun _ h => (fe h).trans (if_neg ex), sum_const, card_image_of_injective _
        fun _ _ e => Prod.ext
          (ri (mul_right_cancel₀ (ua 0) (by simpa [c4bT] using congr_fun (ci (ua 2) e) 0)))
          (ri (mul_right_cancel₀ (ua 1) (by simpa [c4bT] using congr_fun (ci (ua 2) e) 1))),
        card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul, mul_one, sq]⟩⟩

open Matrix Metric Set in
private lemma c4b_cn {C : Set FlagPt} {a b m : ℕ} {K : ℤ} (hC : FlagCurve C a b K)
    (hK : InKummerPos C) (hm : 2 ≤ m) {Ai : Fin 3 → Finset FlagPt}
    (hAi : ∀ i, (Ai i : Set FlagPt) = {p ∈ C | p.1 ∈ projLine (Pi.single i 1)})
    (hAn : ∀ i, (Ai i).Nonempty) : IsConnected (kummerCurve m C) := by
  classical
  have hm1 : 1 ≤ m := by omega
  let C' := kummerCurve m C
  have gM r s : diagonal ![(primRoot m ^ r)⁻¹, (primRoot m ^ s)⁻¹, (1 : ℂ)] *
      diagonal ![primRoot m ^ r, primRoot m ^ s, (1 : ℂ)] = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i
    fin_cases i <;> simp [inv_mul_cancel₀ (c4b_rn m _)]
  let gal r s := flagAct _ _ (gM r s)
  have iv k : (primRoot m ^ k) ^ (m - 1) = (primRoot m ^ k)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel hm1, c4b_rp hm1])
  have gk r s {u y : Fin 3 → ℂ} (hu : u ≠ 0) (hy : y ≠ 0)
      (hp : (projMk (powVec m u) (powVec_ne hu), projMk y hy) ∈ C) :
      gal r s (projMk u hu, projMk (kummerDual m u y) (kummerDual_ne hK hu hy hp)) =
        (projMk (c4bT m 2 r s u) (c4b_tn 2 r s hu), projMk (kummerDual m (c4bT m 2 r s u) y)
          (kummerDual_ne hK (c4b_tn 2 r s hu) hy (by rwa [c4b_mc (c4b_tp hm1 2 r s u)]))) :=
    Prod.ext (c4b_mc (funext fun i => by fin_cases i <;> simp [mulVec_diagonal, c4bT]))
      (c4b_mc (funext fun i => by
        fin_cases i <;> simp [mulVec_diagonal, kummerDual, c4bT, mul_pow, iv, mul_left_comm]))
  rcases hAn 0 with ⟨p0, hp0⟩; rcases c4b_fb hK hm1 hAi p0 with ⟨F0, hF0⟩
  rcases hF0 (finset_mem_of_coe (hAi 0) hp0).1 with ⟨F0s, hcr, -⟩
  rcases Finset.card_pos.1 (by rw [hcr ⟨0, hp0⟩]; omega) with ⟨q0, hq0⟩
  have q0C := (finset_mem_of_coe F0s hq0).1; let K0 := connectedComponentIn C' q0
  have Ks : K0 ⊆ C' := connectedComponentIn_subset C' q0
  have alg' := kummerCurve_isFlagAlg hC.alg m hm1
  have Kcl : IsClosed K0 := (show closure K0 = K0 from
    (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn q0C))
      (closure_minimal Ks (isFlagAlg_isClosed alg'))).antisymm subset_closure) ▸ isClosed_closure
  have pK : c4bP m C '' K0 = C := by
    let T := c4bP m C '' K0; let Uin := ⋃ (U) (_ : IsOpen U ∧ C ∩ U ⊆ T), U
    have Ue : T = C ∩ Uin := Subset.antisymm (by
      rintro _ ⟨q, qK, rfl⟩
      rcases c4b_ch hC.alg hC.chart hK hm (Ks qK) with ⟨V', _, _, _, _, _, hc', hc, -, cm⟩
      rcases isOpen_iff.1 hc'.hV 0 hc'.h0 with ⟨r, hr, hbr⟩
      have e1 : 1 ≤ if c4bM q then m else 1 := by split_ifs <;> omega
      rcases hc.rsChart.isOpen_image _ (isOpenMap_pow_complex e1 _ isOpen_ball)
        (by rintro _ ⟨w, hw, rfl⟩; exact (cm w (hbr hw)).1) with ⟨Up, hUp, Upe⟩
      refine ⟨(c4b_pr (Ks qK)).1, mem_biUnion ⟨hUp, ?_⟩ (((Set.ext_iff.1 Upe _).1
        ⟨0, ⟨0, mem_ball_self hr, zero_pow (by omega)⟩, hc.rsChart.map_zero⟩).2)⟩
      rw [← Upe]; rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      have bK := ((convex_ball (0 : ℂ) r).isPreconnected.image _
        (hc'.continuousOn.mono hbr)).subset_connectedComponentIn
        ⟨0, mem_ball_self hr, hc'.rsChart.map_zero⟩
        (by rintro _ ⟨z, hz, rfl⟩; exact hc'.rsChart.mapsTo z (hbr hz)) ⟨w, hw, rfl⟩
      have bK' : _ ∈ connectedComponentIn C' q := bK
      rw [← connectedComponentIn_eq qK] at bK'; exact ⟨_, bK', (cm w (hbr hw)).2.1⟩)
      fun _ ⟨pC, pU⟩ => let ⟨_, h, m'⟩ := mem_iUnion₂.1 pU; h.2 ⟨pC, m'⟩
    refine Subset.antisymm (fun _ h => (Ue.subset h).1) fun p hp => Classical.not_not.1 fun pn => ?_
    rcases hC.conn.2 Uin Tᶜ (isOpen_biUnion fun _ h => h.1)
      (((isFlagAlg_isCompact alg').of_isClosed_subset Kcl Ks).image_of_continuousOn
        ((c4b_pc hC.alg hK hm1).mono Ks)).isClosed.isOpen_compl
      (fun x _ => (Classical.em (x ∈ T)).imp (fun h => (Ue ▸ h).2) id)
      ⟨_, (c4b_pr q0C).1, ((Set.ext_iff.1 Ue _).1 ⟨q0, mem_connectedComponentIn q0C, rfl⟩).2⟩
      ⟨p, hp, pn⟩ with ⟨_, hx, xu, nt⟩; exact nt (Ue.symm ▸ ⟨hx, xu⟩)
  have st i r s (hf : ∀ u : Fin 3 → ℂ, u i = 0 → c4bT m 2 r s u = u) q (hq : q ∈ K0) :
      gal r s q ∈ K0 := by
    rcases hAn i with ⟨pi, hpi⟩
    rcases (pK.symm ▸ (finset_mem_of_coe (hAi i) hpi).1 : pi ∈ c4bP m C '' K0) with ⟨qf, qfK, pf⟩
    have fx : gal r s qf = qf := by
      have li := (c4b_qa hK hm1 (Ks qfK) i).2 (pf.symm ▸ (finset_mem_of_coe (hAi i) hpi).2)
      rcases c4b_qd hK (Ks qfK) with ⟨u, y, hu, hy, hp, -, rfl⟩
      have e := hf u ((c4b_ln hu).1 li)
      rw [gk r s hu hy hp]; exact Prod.ext (c4b_mc e) (c4b_mc (by rw [e]))
    have hs := (isPreconnected_connectedComponentIn.image (gal r s)
      (flagAct_continuous _).continuousOn).subset_connectedComponentIn ⟨qf, qfK, fx⟩
      (by rintro _ ⟨_, h, rfl⟩; rcases c4b_qd hK (Ks h) with ⟨u, y, hu, hy, hp, -, rfl⟩
          rw [gk r s hu hy hp]; exact show _ ∈ C' from ⟨_, _, y, _, _, hy, rfl,
            by rwa [c4b_mc (c4b_tp hm1 2 r s u)], fun _ _ => mul_comm _ _⟩) ⟨q, hq, rfl⟩
    rwa [← connectedComponentIn_eq qfK] at hs
  have gc r1 s1 r2 s2 q (hq : q ∈ C') : gal (r1 + r2) (s1 + s2) q = gal r1 s1 (gal r2 s2 q) := by
    rcases c4b_qd hK hq with ⟨u, y, hu, hy, hp, -, rfl⟩
    have e : c4bT m 2 (r1 + r2) (s1 + s2) u = c4bT m 2 r1 s1 (c4bT m 2 r2 s2 u) :=
      funext fun i => by fin_cases i <;> simp [c4bT, pow_add, mul_assoc]
    rw [gk _ _ hu hy hp, gk r2 s2 hu hy hp,
      gk r1 s1 _ hy (by rwa [c4b_mc (c4b_tp hm1 2 r2 s2 u)])]
    exact Prod.ext (c4b_mc e) (c4b_mc (by rw [e]))
  have gK : ∀ r s, ∀ q ∈ K0, gal r s q ∈ K0 := by
    intro r; induction r with
    | zero =>
      intro s; induction s with
      | zero => exact st 0 0 0 fun _ _ => funext fun k => by fin_cases k <;> simp [c4bT]
      | succ s ih =>
        intro q hq; rw [add_comm s 1, gc 0 1 0 s q (Ks hq)]
        exact st 1 0 1 (fun _ h => funext fun k => by fin_cases k <;> simp [c4bT, h]) _ (ih q hq)
    | succ r ih =>
      intro s q hq; rw [add_comm r 1, ← zero_add s, gc 1 0 r s q (Ks hq)]
      exact st 0 1 0 (fun _ h => funext fun k => by fin_cases k <;> simp [c4bT, h]) _ (ih s q hq)
  suffices C' = K0 by
    change IsConnected C'; rw [this]
    exact ⟨⟨q0, mem_connectedComponentIn q0C⟩, isPreconnected_connectedComponentIn⟩
  refine Subset.antisymm (fun q hq => ?_) Ks
  rcases (pK.symm ▸ (c4b_pr hq).1 : c4bP m C q ∈ c4bP m C '' K0) with ⟨q', q'K, p'⟩
  rcases c4b_qd hK hq with ⟨u, _, hu, _, _, pe, rfl⟩
  rcases c4b_qd hK (Ks q'K) with ⟨u', y', hu', hy', hp', p'e, rfl⟩
  have e := pe.symm.trans (p'.symm.trans p'e)
  rcases c4b_al hm1 2 hu hu' (congr_arg Prod.fst e) with ⟨r, s, _, hc, ce⟩
  convert gK r.1 s.1 _ q'K using 1; rw [gk r.1 s.1 hu' hy' hp']
  exact c4b_qe hc ce (congr_arg Prod.snd e)

open Finset Filter in
private lemma FlagCurve.kummer_lift {C : Set FlagPt} {a b m : ℕ} {K : ℤ}
    (hC : FlagCurve C a b K) (hK : InKummerPos C) (ha : 1 ≤ a) (hm : 2 ≤ m) :
    FlagCurve (kummerCurve m C) (m * a) (m ^ 2 * b + m * (m - 1) * a)
      ((m ^ 2 : ℤ) * K + 3 * (m : ℤ) * ((m : ℤ) - 1) * (a : ℤ)) := by
  classical
  have hm1 : 1 ≤ m := by omega
  let C' := kummerCurve m C; let ef q := if c4bM q then m else 1
  have e1 q : 1 ≤ ef q := by dsimp [ef]; split_ifs <;> omega
  have pm {q} (h : q ∈ C') : c4bP m C q ∈ C := (c4b_pr h).1
  have alg' := kummerCurve_isFlagAlg hC.alg m hm1
  choose Ai hAi Acd using fun i : Fin 3 => by
    have he : (Pi.single i (1 : ℂ) : Fin 3 → ℂ) ≠ 0 := fun h =>
      one_ne_zero (α := ℂ) (by simpa using congr_fun h i)
    exact hC.transverse₁_card (hC.lin₁_nonvan_of_not_snd he (hK.not_snd i he) ha)
      fun p hp V X Y hc h0 => by rw [c4b_ss] at h0 ⊢; exact hK.trans p hp V X Y hc i h0
  have ACi {i p} (h : p ∈ Ai i) : p ∈ C := (finset_mem_of_coe (hAi i) h).1
  have Ane i : (Ai i).Nonempty := card_pos.1 (by rw [Acd i]; omega)
  have qA i {q} (hq : q ∈ C') : q.1 ∈ projLine (Pi.single i 1) ↔ c4bP m C q ∈ Ai i := by
    rw [c4b_qa hK hm1 hq, ← mem_coe, hAi, Set.mem_ofPred_eq, and_iff_right (pm hq)]
  have Adj i j (ij : i ≠ j) : Disjoint (Ai i) (Ai j) := disjoint_left.2 fun p hi hj => by
    rcases exists_rep p.1 with ⟨x, hx, px⟩; rcases exists_rep p.2 with ⟨y, hy, py⟩
    exact (hK.no_two x y hx hy ((Prod.ext px py : (_, _) = p).symm ▸ ACi hi) i j ij).elim
      (fun h => h ((c4b_ln hx).1 (px.symm ▸ (finset_mem_of_coe (hAi i) hi).2)))
      fun h => h ((c4b_ln hx).1 (px.symm ▸ (finset_mem_of_coe (hAi j) hj).2))
  have conn' := c4b_cn hC hK hm hAi Ane
  have ch' q (hq : q ∈ C') : ∃ V' U' W', FlagChart C' q V' U' W' :=
    let ⟨V', U', W', _, _, _, c, _⟩ := c4b_ch hC.alg hC.chart hK hm hq; ⟨V', U', W', c⟩
  choose Ff hFf using c4b_fb hK hm1 hAi
  have Fm {q} (hq : q ∈ C') : q ∈ Ff (c4bP m C q) := finset_mem_of_set (hFf _ (pm hq)).1 ⟨hq, rfl⟩
  have Fc {p q} (hp : p ∈ C) (hq : q ∈ Ff p) := finset_mem_of_coe (hFf p hp).1 hq
  have Fdj {S : Finset FlagPt} (hS : ∀ p ∈ S, p ∈ C) : (S : Set FlagPt).PairwiseDisjoint Ff :=
    fun _ h1 _ h2 ne => disjoint_left.2 fun _ q1 q2 =>
      ne ((Fc (hS _ h1) q1).2.symm.trans (Fc (hS _ h2) q2).2)
  let Aa := univ.biUnion Ai
  have AC p (h : p ∈ Aa) : p ∈ C := let ⟨_, _, hi⟩ := mem_biUnion.1 h; ACi hi
  have Rf : ((Aa.biUnion Ff : Finset FlagPt) : Set FlagPt) = {q ∈ C' | 1 < ef q} := Set.ext
    fun q => by
      simp only [coe_biUnion, mem_coe, Set.mem_iUnion, Aa, mem_univ, exists_prop, true_and]
      refine ⟨fun ⟨p, ⟨i, hi⟩, qF⟩ => ⟨(Fc (ACi hi) qF).1, by
        rw [show ef q = _ from (hFf p (ACi hi)).2.2.1 q qF, if_pos ⟨i, hi⟩]; omega⟩,
        fun ⟨qC, gt⟩ => ?_⟩
      by_cases h : c4bM q; swap; · simp [ef, h] at gt
      rcases h with ⟨i, hi⟩; exact ⟨_, ⟨i, (qA i qC).1 hi⟩, Fm qC⟩
  have cn' : ∃ (w : RSMeroOneForm (flagRS alg' conn' ch')) (F' : Finset FlagPt),
      (F' : Set FlagPt) = {q ∈ C' | w.ord q ≠ 0} ∧
      (∑ q ∈ F', w.ord q) = (m ^ 2 : ℤ) * K + 3 * (m : ℤ) * ((m : ℤ) - 1) * (a : ℤ) := by
    rcases hC.canon with ⟨w0, _, hFw, deg⟩
    rcases riemann_hurwitz_cover (flagRS alg' conn' ch') (flagRS hC.alg hC.conn hC.chart)
      (c4bP m C) (m ^ 2) ef (fun _ => pm) (fun q hq => ⟨e1 q, by
        rcases c4b_ch hC.alg hC.chart hK hm hq with ⟨V', U', W', V, X, Y, hc', hc, -, cm⟩
        exact ⟨V', _, V, _, ⟨U', W', hc', rfl⟩, ⟨X, Y, hc, rfl⟩, V', fun z => z ^ ef q, hc'.hV,
          hc'.h0, Set.Subset.rfl, (differentiable_id.pow _).differentiableOn,
          zero_pow (by have := e1 q; omega), (analyticAt_id.pow _).analyticOrderAt_eq_natCast.2
            ⟨1, analyticAt_const, one_ne_zero, by simp⟩, fun z hz => ⟨(cm z hz).1, (cm z hz).2.1⟩⟩⟩)
      (fun p hp => ⟨Ff p, (hFf p hp).1, (hFf p hp).2.2.2⟩) Rf w0 hFw with ⟨w, F', hF', deg'⟩
    refine ⟨w, F', hF', ?_⟩
    rw [deg', deg, sum_biUnion (Fdj AC), sum_congr rfl fun p pA =>
      show (∑ q ∈ Ff p, ((ef q : ℤ) - 1)) = (m : ℤ) * ((m : ℤ) - 1) by
        have ex : ∃ i, p ∈ Ai i := let ⟨i, _, hi⟩ := mem_biUnion.1 pA; ⟨i, hi⟩
        rw [sum_congr rfl fun q hq => by
            rw [show ef q = m from ((hFf p (AC p pA)).2.2.1 q hq).trans (if_pos ex)],
          sum_const, (hFf p (AC p pA)).2.1 ex, nsmul_eq_mul],
      sum_const, card_biUnion fun i _ j _ => Adj i j]; simp [Acd]; ring
  have sF {ord : FlagPt → ℕ} {F S : Finset FlagPt} (hF : (F : Set FlagPt) = {q ∈ C' | 0 < ord q})
      (SC : ∀ p ∈ S, p ∈ C) (sub : ∀ q ∈ C', 0 < ord q → c4bP m C q ∈ S) :
      (∑ q ∈ F, ord q) = ∑ p ∈ S, ∑ q ∈ Ff p, ord q := by
    rw [sum_subset (fun q hq => let ⟨qC, ho⟩ := finset_mem_of_coe hF hq
        mem_biUnion.2 ⟨_, sub q qC ho, Fm qC⟩) (fun _ qS qn => let ⟨p, pS, qF⟩ := mem_biUnion.1 qS
        Nat.eq_zero_of_not_pos fun h => qn (finset_mem_of_set hF ⟨(Fc (SC p pS) qF).1, h⟩)),
      sum_biUnion (Fdj SC)]
  refine { alg := alg', conn := conn', chart := ch', canon := cn', deg₁ := ?_, deg₂ := ?_ }
  · refine ⟨Pi.single 0 1, ?_, fun ord F hord hF => ?_⟩
    · rcases Ane 1 with ⟨p1, hp1⟩
      rcases card_pos.1 (by rw [(hFf p1 (ACi hp1)).2.1 ⟨1, hp1⟩]; omega) with ⟨q1, hq1⟩
      rcases Fc (ACi hp1) hq1 with ⟨q1C, p1e⟩; rcases c4b_qd hK q1C with ⟨u, _, hu, _, _, -, qe⟩
      exact ⟨u, _, hu, _, qe ▸ q1C, fun h0 => disjoint_left.1 (Adj 0 1 (by omega))
        (p1e ▸ (qA 0 q1C).1 (by rw [qe]; exact (c4b_ln hu).2 (c4b_ss 0 u ▸ h0))) hp1⟩
    · have ov q (hq : q ∈ C') : ord q = if c4bP m C q ∈ Ai 0 then 1 else 0 := by
        rcases c4b_ch hC.alg hC.chart hK hm hq with ⟨V', U', W', -, -, -, hc', -, ou, -⟩
        have h := hord q hq V' U' W' hc'; simp only [c4b_ss] at h; rw [ou 0, qA 0 hq] at h
        split_ifs at h ⊢ <;> exact_mod_cast h.symm
      rw [sF hF (fun _ => ACi) (fun q hq ho => by
          rw [ov q hq] at ho; split_ifs at ho with h <;> [exact h; omega]),
        sum_congr rfl fun p pA => show (∑ q ∈ Ff p, ord q) = m by
          rw [sum_congr rfl fun q hq => by
              rcases Fc (ACi pA) hq with ⟨qC, qp⟩; rw [ov q qC, qp, if_pos pA],
            sum_const, (hFf p (ACi pA)).2.1 ⟨0, pA⟩, smul_eq_mul, mul_one],
        sum_const, Acd 0, smul_eq_mul, mul_comm]
  · rcases hC.conn.1 with ⟨p0, hp0⟩; rcases hC.chart p0 hp0 with ⟨_, X0, Y0, hc0⟩
    rcases Function.ne_iff.1 (hc0.hY 0 hc0.h0) with ⟨i0, hi0⟩
    rcases hC.lin₂_deg (c := Pi.single i0 1) ⟨X0 0, Y0 0, _, _, hc0.mapsTo hc0.h0,
      by rwa [c4b_ss]⟩ with ⟨oY, Bi, hoY, hBi, -, Bis⟩
    have of' q (hq : q ∈ C') : ∃ V' U' W', FlagChart C' q V' U' W' ∧
        analyticOrderAt (fun w => W' w i0) 0 =
          ((ef q * oY (c4bP m C q) + if c4bP m C q ∈ Ai i0 then m - 1 else 0 : ℕ) : ℕ∞) := by
      rcases c4b_ch hC.alg hC.chart hK hm hq with ⟨V', U', W', V, X, Y, c1, hc, ou, cm⟩
      have Ya := analyticAt_coord hc.hV hc.h0 hc.hdY i0
      have Ua := analyticAt_coord c1.hV c1.h0 c1.hdX i0
      have ho := hoY _ (pm hq) V X Y hc; simp only [c4b_ss] at ho
      refine ⟨V', U', W', c1, ?_⟩
      rw [analyticOrderAt_congr (Eventually.mono (c1.hV.mem_nhds c1.h0) fun w hw =>
          show W' w i0 = ((fun z => Y (z ^ ef q) i0) * (fun z => U' z i0) ^ (m - 1)) w by
            rw [(cm w hw).2.2]; rfl),
        analyticOrderAt_mul (c4b_ap Ya (e1 q)) (Ua.pow (m - 1)), c4b_op Ya (e1 q) ho,
        analyticOrderAt_pow Ua, ou i0, qA i0 hq]
      split_ifs <;> simp [Nat.cast_add]
    refine ⟨Pi.single i0 1, ?_, fun ord F hord hF => ?_⟩
    · have ⟨q0, hq0⟩ : (Ff p0).Nonempty := nonempty_of_ne_empty fun e => by
        have h := (hFf p0 hp0).2.2.2; rw [e, sum_empty] at h; nlinarith
      rcases of' q0 (Fc hp0 hq0).1 with ⟨V', U', W', hc', ew⟩
      rcases (((analyticAt_coord hc'.hV hc'.h0 hc'.hdY
        i0).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun hz => ENat.natCast_ne_top _
        (ew.symm.trans (analyticOrderAt_eq_top.2 hz))).and
        (nhdsWithin_le_nhds (hc'.hV.mem_nhds hc'.h0))).exists with ⟨w, w0, wV⟩
      exact ⟨U' w, W' w, _, _, hc'.mapsTo wV, by rwa [c4b_ss]⟩
    · have ov q (hq : q ∈ C') : ord q =
          ef q * oY (c4bP m C q) + if c4bP m C q ∈ Ai i0 then m - 1 else 0 := by
        rcases of' q hq with ⟨V', U', W', hc', ew⟩
        have h := hord q hq V' U' W' hc'; simp only [c4b_ss] at h; rw [ew] at h
        exact_mod_cast h.symm
      have SC p (h : p ∈ Bi ∪ Ai i0) : p ∈ C :=
        (mem_union.1 h).elim (fun h => (finset_mem_of_coe hBi h).1) ACi
      rw [sF hF SC (fun q hq ho => by
          rw [ov q hq] at ho; by_cases h : c4bP m C q ∈ Ai i0; · exact mem_union_right _ h
          exact mem_union_left _ (finset_mem_of_set hBi
            ⟨pm hq, Nat.pos_of_ne_zero fun h0 => by simp [h, h0] at ho⟩)),
        sum_congr rfl fun p pS => show (∑ q ∈ Ff p, ord q) =
          m ^ 2 * oY p + if p ∈ Ai i0 then m * (m - 1) else 0 by
          rw [sum_congr rfl fun q hq => by rcases Fc (SC p pS) hq with ⟨qC, qp⟩; rw [ov q qC, qp],
            sum_add_distrib, ← sum_mul, (hFf p (SC p pS)).2.2.2]
          by_cases h : p ∈ Ai i0; · simp [h, (hFf p (SC p pS)).2.1 ⟨i0, h⟩]
          simp [h],
        sum_add_distrib, ← mul_sum, ← sum_subset subset_union_left (fun p pS hn =>
          Nat.eq_zero_of_not_pos fun h => hn (finset_mem_of_set hBi ⟨SC p pS, h⟩)), Bis,
        sum_ite_mem, inter_eq_right.2 subset_union_right, sum_const, Acd i0, smul_eq_mul,
        mul_comm (m * (m - 1))]

private lemma c5_hdPi {n : ℕ} {f : ℂ → Fin n → ℂ} {f' : Fin n → ℂ} {z : ℂ}
    (h : ∀ i : Fin n, HasDerivAt (fun w => f w i) (f' i) z) : HasDerivAt f f' z := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_pi.2 fun i => ?_
  simpa using (hasDerivAt_iff_isLittleO_nhds_zero.1 (h i))

private noncomputable def c5_o3 : Fin 3 → ℂ := ![1, 1, 1]

private lemma c5_one : c5_o3 ≠ 0 := fun h => one_ne_zero (congr_fun h 0)

private def c5_sL : Set FlagPt :=
  {p | ∃ (x : Fin 3 → ℂ) (hx : x ≠ 0),
    x 0 + x 1 + x 2 = 0 ∧ p = (projMk x hx, projMk c5_o3 c5_one)}

open MvPolynomial in
private lemma c5_seed : FlagCurve c5_sL 1 0 (-2) ∧ InKummerPos c5_sL := by
  have halg : IsFlagAlg c5_sL := by
    let P₀ : MvPolynomial (Fin 6) ℂ :=
      MvPolynomial.X (fin6L 0) + MvPolynomial.X (fin6L 1) + MvPolynomial.X (fin6L 2)
    let P₁ : MvPolynomial (Fin 6) ℂ := MvPolynomial.X (fin6R 0) - MvPolynomial.X (fin6R 1)
    let P₂ : MvPolynomial (Fin 6) ℂ := MvPolynomial.X (fin6R 1) - MvPolynomial.X (fin6R 2)
    have hL1 : ∀ i : Fin 3, ∀ t : Bool, IsWeightedHomogeneous (flagW t)
        (MvPolynomial.X (fin6L i) : MvPolynomial (Fin 6) ℂ) (if t then 1 else 0) := fun i t => by
      cases t <;> exact isWh_X (flagW _) (fin6L i) (by simp [flagW, fin6L])
    have hR1 : ∀ i : Fin 3, ∀ t : Bool, IsWeightedHomogeneous (flagW t)
        (MvPolynomial.X (fin6R i) : MvPolynomial (Fin 6) ℂ) (if t then 0 else 1) := fun i t => by
      have h : ¬ (i.1 + 3 < 3) := by omega
      cases t <;> exact isWh_X (flagW _) (fin6R i) (by simp [flagW, fin6R, h])
    refine ⟨{P₀, P₁, P₂}, ?_, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ (rfl | rfl | rfl)
      · exact ⟨fun t => if t then 1 else 0, fun t => ((hL1 0 t).add (hL1 1 t)).add (hL1 2 t)⟩
      · exact ⟨fun t => if t then 0 else 1, fun t => (hR1 0 t).sub (hR1 1 t)⟩
      · exact ⟨fun t => if t then 0 else 1, fun t => (hR1 1 t).sub (hR1 2 t)⟩
    · rintro _ ⟨x, hx, hsum, rfl⟩ x' y' hx' hy' hpe P hPS
      rcases (projMk_eq_iff hx' hx).1 (congr_arg Prod.fst hpe).symm with ⟨cx, -, rfl⟩
      rcases (projMk_eq_iff hy' c5_one).1 (congr_arg Prod.snd hpe).symm with ⟨cy, -, rfl⟩
      rcases hPS with rfl | rfl | rfl
      · simp only [P₀, map_add, eval_X, pairVec_L, Pi.smul_apply, smul_eq_mul]
        linear_combination cx * hsum
      · simp [P₁, pairVec_R, c5_o3]
      · simp [P₂, pairVec_R, c5_o3]
    · intro p hall
      rcases exists_rep p.1 with ⟨x, hx, hpx⟩; rcases exists_rep p.2 with ⟨y, hy, hpy⟩
      have hpe : p = (projMk x hx, projMk y hy) := Prod.ext hpx.symm hpy.symm
      have h0 : x 0 + x 1 + x 2 = 0 := by
        simpa [P₀, pairVec_L] using hall x y hx hy hpe P₀ (Or.inl rfl)
      have h1 : y 0 = y 1 := sub_eq_zero.1 (by
        simpa [P₁, pairVec_R] using hall x y hx hy hpe P₁ (Or.inr (Or.inl rfl)))
      have h2 : y 1 = y 2 := sub_eq_zero.1 (by
        simpa [P₂, pairVec_R] using hall x y hx hy hpe P₂ (Or.inr (Or.inr rfl)))
      have hy0 : y 0 ≠ 0 := fun h => hy (funext fun i => by
        fin_cases i <;> [exact h; exact h1.symm.trans h; exact h2.symm.trans (h1.symm.trans h)])
      exact ⟨x, hx, h0, hpe.trans (Prod.ext rfl ((projMk_eq_iff hy c5_one).2
        ⟨y 0, hy0, funext fun i => by fin_cases i <;> simp [c5_o3, h1, ← h2]⟩))⟩
  let toV : (Fin 2 → ℂ) → Fin 3 → ℂ := fun u => ![u 0, u 1, -(u 0 + u 1)]
  have htoV : ∀ {u : Fin 2 → ℂ}, u ≠ 0 → toV u ≠ 0 := fun {u} hu h => hu (funext fun i => by
    fin_cases i <;> [exact congr_fun h 0; exact congr_fun h 1])
  let toS : ComplexProj 2 → FlagPt := Quotient.lift
    (fun u : {v : Fin 2 → ℂ // v ≠ 0} => (projMk (toV u.1) (htoV u.2), projMk c5_o3 c5_one))
    fun u v huv => by
      rcases huv with ⟨c, hce_q⟩; have hce_v : u.1 = (c : ℂ) • v.1 := hce_q.symm
      refine Prod.ext ((projMk_eq_iff _ _).2 ⟨(c : ℂ), c.ne_zero, funext fun i => ?_⟩) rfl
      fin_cases i <;> simp [toV, hce_v]; ring
  have htoC : Continuous toS := continuous_quot_lift _
    ((continuous_quot_mk.comp (Continuous.subtype_mk (continuous_pi fun i => by
      fin_cases i
      · exact (continuous_apply (0 : Fin 2)).comp continuous_subtype_val
      · exact (continuous_apply (1 : Fin 2)).comp continuous_subtype_val
      · exact (((continuous_apply (0 : Fin 2)).comp continuous_subtype_val).add
          ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val)).neg) _)).prodMk
      continuous_const)
  have htoR : Set.range toS = c5_sL := Set.Subset.antisymm
    (by rintro _ ⟨q, rfl⟩; rcases exists_rep q with ⟨u, hu, rfl⟩
        exact ⟨toV u, htoV hu, by simp [toV], rfl⟩)
    (by rintro _ ⟨x, hx, hsum, rfl⟩
        have hu : (![x 0, x 1] : Fin 2 → ℂ) ≠ 0 := fun h => hx (funext fun i => by
          have h0 : x 0 = 0 := congr_fun h 0; have h1 : x 1 = 0 := congr_fun h 1
          fin_cases i
          · exact h0
          · exact h1
          · change x 2 = 0; linear_combination hsum - h0 - h1)
        refine ⟨projMk ![x 0, x 1] hu, Prod.ext ((projMk_eq_iff _ hx).2
          ⟨1, one_ne_zero, funext fun i => ?_⟩) rfl⟩
        fin_cases i <;> simp [toV]; linear_combination -hsum)
  have hconn : IsConnected c5_sL := by
    rw [← htoR, ← Set.image_univ]; exact (isConnected_complexProj 0).image toS htoC.continuousOn
  let chX : Bool → ℂ → ℂ → Fin 3 → ℂ := fun b z₀ w =>
    if b then ![1, z₀ + w, -(1 + (z₀ + w))] else ![z₀ + w, 1, -((z₀ + w) + 1)]
  have hchM : ∀ (b : Bool) (z₀ : ℂ), FlagChart c5_sL (projMk (chX b z₀ 0) (fun h => one_ne_zero (by
          cases b <;> [exact congr_fun h 1; exact congr_fun h 0])), projMk c5_o3 c5_one)
        Set.univ (chX b z₀) (fun _ => c5_o3) := fun b z₀ => by
    have hXne : ∀ w, chX b z₀ w ≠ 0 := fun w h => one_ne_zero (by
      cases b <;> [exact congr_fun h 1; exact congr_fun h 0])
    have hdX : ∀ w, HasDerivAt (chX b z₀) (if b then ![0, 1, -1] else ![1, 0, -1]) w := fun w => by
      have ha : HasDerivAt (fun t : ℂ => z₀ + t) 1 w := by
        simpa using (hasDerivAt_id w).const_add z₀
      refine c5_hdPi fun i => ?_
      cases b <;> fin_cases i <;> dsimp only [chX, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      · exact ha
      · exact hasDerivAt_const w (1 : ℂ)
      · simpa using (ha.fun_add (hasDerivAt_const w (1 : ℂ))).fun_neg
      · exact hasDerivAt_const w (1 : ℂ)
      · exact ha
      · simpa using ((hasDerivAt_const w (1 : ℂ)).fun_add ha).fun_neg
    refine
      { hV := isOpen_univ, h0 := trivial
        hdX := fun w _ => (hdX w).differentiableAt.differentiableWithinAt
        hdY := differentiableOn_const c5_o3
        hX := fun w _ => hXne w, hY := fun _ _ => c5_one, hp := rfl
        himm := fun w _ => Or.inl fun ⟨c, hce⟩ => by
          rw [(hdX w).deriv] at hce; cases b
          · have h1 := congr_fun hce 1; simp [chX] at h1
            have h0 := congr_fun hce 0; simp [chX, ← h1] at h0
          · have h0 := congr_fun hce 0; simp [chX] at h0
            have h1 := congr_fun hce 1; simp [chX, ← h0] at h1
        hinc := fun w _ => by cases b <;> simp [chX, c5_o3, Fin.sum_univ_three]; ring
        hleg := fun w _ => by
          rw [(hdX w).deriv]; cases b <;> simp [c5_o3, Fin.sum_univ_three]
        injOn := fun w₁ _ w₂ _ h => by
          rcases (projMk_eq_iff _ _).1 (congr_arg Prod.fst h) with ⟨c, -, hce⟩; cases b
          · have hc1 : c = 1 := by simpa [chX] using (congr_fun hce 1).symm
            exact add_left_cancel (a := z₀) (by simpa [chX, hc1] using congr_fun hce 0)
          · have hc1 : c = 1 := by simpa [chX] using (congr_fun hce 0).symm
            exact add_left_cancel (a := z₀) (by simpa [chX, hc1] using congr_fun hce 1)
        open_map := fun W hW _ => by
          let idx : Fin 3 := if b then 0 else 1
          let jdx : Fin 3 := if b then 1 else 0
          let U : Set FlagPt := {q | ∃ (x : Fin 3 → ℂ) (hx : x ≠ 0),
            q.1 = projMk x hx ∧ x idx ≠ 0 ∧ x jdx / x idx - z₀ ∈ W}
          have hUo : IsOpen U := by
            rw [isOpen_flagPt_iff]
            have heq : {ab : {x : Fin 3 → ℂ // x ≠ 0} × {y : Fin 3 → ℂ // y ≠ 0} |
                (projMk ab.1.1 ab.1.2, projMk ab.2.1 ab.2.2) ∈ U} =
                {ab | ab.1.1 idx ≠ 0 ∧ ab.1.1 jdx / ab.1.1 idx - z₀ ∈ W} := by
              ext ⟨⟨x, hx⟩, _⟩; refine ⟨?_, fun h => ⟨x, hx, rfl, h⟩⟩
              rintro ⟨x', hx', he, h1, h2⟩; rcases (projMk_eq_iff hx hx').1 he with ⟨c, hc, rfl⟩
              exact ⟨mul_ne_zero hc h1, by simpa [mul_div_mul_left _ _ hc] using h2⟩
            rw [heq, isOpen_iff_mem_nhds]; rintro ab ⟨h1, h2⟩
            have ci : ∀ k, ContinuousAt
                (fun t : {x : Fin 3 → ℂ // x ≠ 0} × {y : Fin 3 → ℂ // y ≠ 0} => t.1.1 k) ab :=
              fun k => ((continuous_apply k).comp
                (continuous_subtype_val.comp continuous_fst)).continuousAt
            exact ((ci idx).eventually_ne h1).and
              ((((ci jdx).div (ci idx) h1).sub continuousAt_const).eventually (hW.mem_nhds h2))
          refine ⟨U, hUo, Set.Subset.antisymm ?_ ?_⟩
          · rintro _ ⟨w, -, hwW, rfl⟩
            refine ⟨⟨chX b z₀ w, hXne w, by cases b <;> simp [chX]; ring, rfl⟩,
              chX b z₀ w, hXne w, rfl, by cases b <;> simp [chX, idx],
              by cases b <;> simpa [chX, idx, jdx] using hwW⟩
          · rintro _ ⟨⟨x, hx, hsum, rfl⟩, x', hx', he, h1, h2⟩
            rcases (projMk_eq_iff hx hx').1 he with ⟨c, hc, rfl⟩
            have hxi : c * x' idx ≠ 0 := mul_ne_zero hc h1
            refine ⟨x' jdx / x' idx - z₀, Set.mem_univ _, by simpa [add_sub_cancel] using h2,
              Prod.ext ((projMk_eq_iff _ hx).2
                ⟨(c * x' idx)⁻¹, inv_ne_zero hxi, funext fun i => ?_⟩).symm rfl⟩
            have hs : c * x' 0 + c * x' 1 + c * x' 2 = 0 := by
              simpa only [Pi.smul_apply, smul_eq_mul] using hsum
            cases b <;> fin_cases i <;>
              simp only [chX, idx, jdx, Bool.false_eq_true, ↓reduceIte, Fin.zero_eta,
                Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Pi.smul_apply, smul_eq_mul,
                add_sub_cancel]
            · rw [← div_eq_inv_mul, mul_div_mul_left _ _ hc]; rfl
            · exact (inv_mul_cancel₀ hxi).symm
            · have h1' : x' 1 ≠ 0 := h1
              dsimp; field_simp [hc, h1']; exact mul_left_cancel₀ hc (by linear_combination -hs)
            · exact (inv_mul_cancel₀ hxi).symm
            · rw [← div_eq_inv_mul, mul_div_mul_left _ _ hc]; rfl
            · have h1' : x' 0 ≠ 0 := h1
              dsimp; field_simp [hc, h1']; exact mul_left_cancel₀ hc (by linear_combination -hs) }
  have hch : ∀ p ∈ c5_sL, ∃ V X Y, FlagChart c5_sL p V X Y := by
    rintro _ ⟨x, hx, hsum, rfl⟩
    by_cases hx0 : x 0 ≠ 0
    · refine ⟨Set.univ, chX true (x 1 / x 0), fun _ => c5_o3, ?_⟩
      have he : (projMk (chX true (x 1 / x 0) 0)
          (fun h => one_ne_zero (congr_fun h 0)), projMk c5_o3 c5_one) =
          (projMk x hx, projMk c5_o3 c5_one) :=
        Prod.ext ((projMk_eq_iff _ hx).2 ⟨(x 0)⁻¹, inv_ne_zero hx0, funext fun i => by
          have hx2 : x 2 = -(x 0 + x 1) := by linear_combination hsum
          fin_cases i <;> simp [chX, hx2, mul_add, inv_mul_cancel₀ hx0, div_eq_inv_mul]⟩) rfl
      simpa only [he] using hchM true (x 1 / x 0)
    · have hx00 : x 0 = 0 := Classical.not_not.1 hx0
      have hx1 : x 1 ≠ 0 := fun h1 => hx (funext fun i => by
        fin_cases i <;> [exact hx00; exact h1;
          (change x 2 = 0; linear_combination hsum - hx00 - h1)])
      refine ⟨Set.univ, chX false 0, fun _ => c5_o3, ?_⟩
      have he : (projMk (chX false 0 0) (fun h => one_ne_zero (congr_fun h 1)),
          projMk c5_o3 c5_one) = (projMk x hx, projMk c5_o3 c5_one) :=
        Prod.ext ((projMk_eq_iff _ hx).2 ⟨(x 1)⁻¹, inv_ne_zero hx1, funext fun i => by
          have hx2 : x 2 = -x 1 := by linear_combination hsum - hx00
          fin_cases i <;> simp [chX, hx00, hx2, inv_mul_cancel₀ hx1]⟩) rfl
      simpa only [he] using hchM false 0
  let rs := flagRS halg hconn hch
  have hcn : ∃ (η : RSMeroOneForm rs) (F : Finset FlagPt),
      (F : Set FlagPt) = {p ∈ c5_sL | η.ord p ≠ 0} ∧ (∑ p ∈ F, η.ord p) = -2 := by
    let dflt : ComplexProj 2 := projMk ![1, 0] (fun h => one_ne_zero (congr_fun h 0))
    let f : FlagPt → ComplexProj 2 := fun p => Quotient.lift
      (fun v : {x : Fin 3 → ℂ // x ≠ 0} =>
        if hv : (![v.1 0, v.1 1] : Fin 2 → ℂ) ≠ 0 then projMk ![v.1 0, v.1 1] hv else dflt)
      (fun u v huv => by
        rcases huv with ⟨c, hce_q⟩; have hce_v : u.1 = (c : ℂ) • v.1 := hce_q.symm
        have hiff : (![(c : ℂ) * v.1 0, (c : ℂ) * v.1 1] : Fin 2 → ℂ) ≠ 0 ↔
            (![v.1 0, v.1 1] : Fin 2 → ℂ) ≠ 0 :=
          ⟨fun h h0 => h (funext fun i => by
            fin_cases i
            · simpa using congr_arg ((c : ℂ) * ·) (congr_fun h0 0)
            · simpa using congr_arg ((c : ℂ) * ·) (congr_fun h0 1)),
           fun h h0 => h (funext fun i => by
            fin_cases i
            · exact (mul_eq_zero.1 (by simpa using congr_fun h0 0)).resolve_left c.ne_zero
            · exact (mul_eq_zero.1 (by simpa using congr_fun h0 1)).resolve_left c.ne_zero)⟩
        change (if h : _ then _ else _) = _; simp only [hce_v, Pi.smul_apply, smul_eq_mul]
        by_cases hv : (![v.1 0, v.1 1] : Fin 2 → ℂ) ≠ 0
        · rw [dif_pos (hiff.2 hv), dif_pos hv]
          exact (projMk_eq_iff _ _).2 ⟨(c : ℂ), c.ne_zero, by ext i; fin_cases i <;> simp⟩
        · rw [dif_neg (mt hiff.1 hv), dif_neg hv]) p.1
    have h01n : ∀ {x : Fin 3 → ℂ}, x ≠ 0 → x 0 + x 1 + x 2 = 0 →
        (![x 0, x 1] : Fin 2 → ℂ) ≠ 0 := fun {x} hx hsum h => hx (funext fun i => by
      have h0 : x 0 = 0 := congr_fun h 0; have h1 : x 1 = 0 := congr_fun h 1
      fin_cases i
      · exact h0
      · exact h1
      · change x 2 = 0; linear_combination hsum - h0 - h1)
    have hfH : RSHolMapToP1 rs f := by
      rintro p _ V _ ⟨X, Y, hc, rfl⟩
      refine ⟨V, fun z => ![X z 0, X z 1], hc.hV, hc.h0, Set.Subset.rfl, fun z hz => ?_,
        fun z hz => ?_, fun z hz => ?_⟩
      · rw [differentiableWithinAt_pi]; intro i; fin_cases i <;>
          exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ)
            _).differentiable.comp_differentiableOn hc.hdX) z hz
      · have hs : X z 0 + X z 1 + X z 2 = 0 := by
          rcases hc.mapsTo hz with ⟨x, hx, hs, he⟩
          rcases (projMk_eq_iff (hc.hX z hz) hx).1 (congr_arg Prod.fst he) with ⟨c, -, hce⟩
          rw [hce]; dsimp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * hs
        exact h01n (hc.hX z hz) hs
      · rw [flagChartMap_eq hc hz]; exact dif_pos _
    have hfto : ∀ q : ComplexProj 2, f (toS q) = q := fun q => by
      rcases exists_rep q with ⟨u, hu, rfl⟩
      have hu' : (![u 0, u 1] : Fin 2 → ℂ) ≠ 0 := fun h => hu (by
        ext i; fin_cases i <;> [exact congr_fun h 0; exact congr_fun h 1])
      change (if hv : (![u 0, u 1] : Fin 2 → ℂ) ≠ 0 then projMk ![u 0, u 1] hv else dflt) = _
      rw [dif_pos hu']; exact (projMk_eq_iff hu' hu).2 ⟨1, one_ne_zero, by
        ext i; fin_cases i <;> simp⟩
    have htof : ∀ p ∈ c5_sL, toS (f p) = p := by
      rintro _ ⟨x, hx, hs, rfl⟩; have hne := h01n hx hs
      have hfe : f (projMk x hx, projMk c5_o3 c5_one) = projMk ![x 0, x 1] hne := dif_pos hne
      rw [hfe]; refine Prod.ext ((projMk_eq_iff _ hx).2 ⟨1, one_ne_zero, funext fun i => ?_⟩) rfl
      fin_cases i <;> simp [toV]; linear_combination -hs
    let q2 : ComplexProj 2 := projMk ![0, 1] (fun h => one_ne_zero (congr_fun h 1))
    have hnc : ∃ p₁ ∈ c5_sL, ∃ p₂ ∈ c5_sL, f p₁ ≠ f p₂ :=
      ⟨toS dflt, htoR ▸ ⟨dflt, rfl⟩, toS q2, htoR ▸ ⟨q2, rfl⟩, by
        rw [hfto, hfto]; intro he; rcases (projMk_eq_iff _ _).1 he with ⟨c, -, hce⟩
        have := congr_fun hce 0; simp at this⟩
    rcases rs.nonconst_map_to_P1 hfH hnc with ⟨m, e, hm1, he, hfib, R, hR⟩
    rcases hfib dflt with ⟨Fd, hFd, hFds⟩
    have hFdE : Fd = {toS dflt} := by
      ext p; rw [← Finset.mem_coe, hFd, Finset.mem_singleton]
      exact ⟨fun ⟨hp, hfp⟩ => hfp ▸ (htof p hp).symm, fun h => h ▸ ⟨htoR ▸ ⟨dflt, rfl⟩, hfto dflt⟩⟩
    have he1 : ∀ p ∈ c5_sL, e p = 1 := fun p hp => by
      rcases hfib (f p) with ⟨Fp, hFp, hFps⟩
      have hFp_eq : Fp = {p} := by
        ext p'; rw [← Finset.mem_coe, hFp, Finset.mem_singleton]
        exact ⟨fun ⟨hp', hfp'⟩ => (htof p' hp').symm.trans (hfp' ▸ htof p hp),
          by rintro rfl; exact ⟨hp, rfl⟩⟩
      have hm_eq : m = 1 := by
        have h1 : 1 ≤ e (toS dflt) := (he _ (htoR ▸ ⟨dflt, rfl⟩)).1
        rw [hFdE, Finset.sum_singleton] at hFds; have hp0 : toS dflt ∈ c5_sL := htoR ▸ ⟨dflt, rfl⟩
        have hc0 := hchM true 0
        have hp0_eq : toS dflt = (projMk (chX true 0 0) (fun h => one_ne_zero (congr_fun h 0)),
              projMk c5_o3 c5_one) := Prod.ext ((projMk_eq_iff _ _).2
          ⟨1, one_ne_zero, funext fun i => by fin_cases i <;> simp [toV, chX]⟩) rfl
        have hc0' : FlagChart c5_sL (toS dflt) Set.univ (chX true 0) (fun _ => c5_o3) :=
          hp0_eq.symm ▸ hc0
        have ho := (he _ hp0).2 Set.univ _ ⟨_, _, hc0', rfl⟩ Set.univ
          (fun w => ![1, w]) isOpen_univ trivial
          (differentiableOn_pi.2 fun i => by
            fin_cases i <;> [exact differentiableOn_const 1; exact differentiableOn_id])
          (fun w _ h => one_ne_zero (congr_fun h 0))
          (fun w _ => by
            have hce := flagChartMap_eq hc0' (Set.mem_univ w)
            rw [hce]; have hne : (![chX true 0 w 0, chX true 0 w 1] : Fin 2 → ℂ) ≠ 0 :=
              fun h => one_ne_zero (congr_fun h 0)
            change (if hv : _ then _ else _) = _; rw [dif_pos hne]
            exact (projMk_eq_iff _ _).2 ⟨1, one_ne_zero, by ext i; fin_cases i <;> simp [chX]⟩)
        have hfn : (fun z : ℂ => (fun w : ℂ => (![1, w] : Fin 2 → ℂ)) 0 0 *
            (fun w : ℂ => (![1, w] : Fin 2 → ℂ)) z 1 -
            (fun w : ℂ => (![1, w] : Fin 2 → ℂ)) 0 1 *
            (fun w : ℂ => (![1, w] : Fin 2 → ℂ)) z 0) = fun z => z := by ext z; simp
        rw [hfn, (show analyticOrderAt (fun z : ℂ => z) 0 = (1 : ℕ∞) from
          analyticAt_id.analyticOrderAt_eq_natCast.2 ⟨1, analyticAt_const, one_ne_zero,
            Filter.Eventually.of_forall fun z => by simp⟩)] at ho
        have : e (toS dflt) = 1 := by exact_mod_cast ho.symm
        omega
      rw [hFp_eq, Finset.sum_singleton, hm_eq] at hFps; exact hFps
    have hR0 : R = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun p hp => by
      rcases finset_mem_of_coe hR hp with ⟨hpC, hgt⟩; have := he1 p hpC; omega
    have hfb : ∀ q : ComplexProj 2, ∃ F : Finset FlagPt,
        (F : Set FlagPt) = {p ∈ c5_sL | f p = q} ∧ (∑ p ∈ F, e p) = 1 := fun q => by
      rcases hfib q with ⟨Fq, hFq, hFqs⟩
      have h1 : m = 1 := by
        rw [hFdE, Finset.sum_singleton, he1 _ (htoR ▸ ⟨dflt, rfl⟩)] at hFds; exact hFds.symm
      exact ⟨Fq, hFq, h1 ▸ hFqs⟩
    rcases oneFormOfMapToP1 rs hfH he hfb hR with ⟨η, hdeg⟩; rcases η.finite_divisor with ⟨Fη, hFη⟩
    exact ⟨η, Fη, hFη, by simp [hdeg Fη hFη, hR0]⟩
  have hKp : InKummerPos c5_sL :=
    { no_two := by
        rintro x _ hx _ ⟨x', hx', hs, hpe⟩ i j hij
        rcases (projMk_eq_iff hx hx').1 (congr_arg Prod.fst hpe) with ⟨c, hc, rfl⟩
        by_contra hb
        have hi : x' i = 0 := (mul_eq_zero.1 (Classical.not_not.1 fun h => hb (Or.inl
          h))).resolve_left hc
        have hj : x' j = 0 := (mul_eq_zero.1 (Classical.not_not.1 fun h => hb (Or.inr
          h))).resolve_left hc
        refine hx' (funext fun k => ?_)
        fin_cases i <;> fin_cases j <;> (first | exact (hij rfl).elim | skip) <;> fin_cases k <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply] at hi hj ⊢ <;>
          (first | exact hi | exact hj | linear_combination hs - hi - hj)
      not_snd := by
        rintro i he ⟨_, ⟨_, _, -, rfl⟩, hpe⟩
        rcases (projMk_eq_iff c5_one he).1 hpe with ⟨c, -, hce⟩
        have h0 := congr_fun hce (i + 1)
        fin_cases i <;> simp [c5_o3] at h0
      trans := by
        intro p hp V X Y hc i hXi0 hdXi0
        have hs : ∀ z ∈ V, X z 0 + X z 1 + X z 2 = 0 := fun z hz => by
          rcases hc.mapsTo hz with ⟨x, hx, hs, he⟩
          rcases (projMk_eq_iff (hc.hX z hz) hx).1 (congr_arg Prod.fst he) with ⟨c, -, hce⟩
          rw [hce]; dsimp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * hs
        have hds : deriv X 0 0 + deriv X 0 1 + deriv X 0 2 = 0 := by
          have d := fun k => hasDerivAt_coord (hc.hdX.differentiableAt (hc.hV.mem_nhds hc.h0)) k
          have hev : (fun _ : ℂ => (0 : ℂ)) =ᶠ[nhds 0] fun z => X z 0 + X z 1 + X z 2 := by
            filter_upwards [hc.hV.mem_nhds hc.h0] with z hz; exact (hs z hz).symm
          exact (((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hev.symm).unique
            (((d 0).fun_add (d 1)).fun_add (d 2))).symm
        have hYpr : ∃ c : ℂ, deriv Y 0 = c • Y 0 := by
          have hYc : ∀ᶠ z in nhds (0 : ℂ), ∃ t : ℂ, Y z = t • c5_o3 := by
            filter_upwards [hc.hV.mem_nhds hc.h0] with z hz
            rcases hc.mapsTo hz with ⟨_, _, -, he⟩
            rcases (projMk_eq_iff (hc.hY z hz) c5_one).1 (congr_arg Prod.snd he) with ⟨t, -, hte⟩
            exact ⟨t, hte⟩
          have hev : Y =ᶠ[nhds 0] fun z => (Y z 0) • c5_o3 := by
            filter_upwards [hYc] with z ⟨t, hte⟩
            have ht : Y z 0 = t := by simpa [c5_o3] using congr_fun hte 0
            rw [← ht] at hte; exact hte
          have hY0 : Y 0 0 ≠ 0 := by
            rcases hYc.self_of_nhds with ⟨t, hte⟩
            intro h0; exact hc.hY 0 hc.h0 (by
              have : t = 0 := by simpa [c5_o3, hte] using h0
              simp [hte, this])
          have hd := Filter.EventuallyEq.deriv_eq hev
          rw [((hasDerivAt_coord (hc.hdY.differentiableAt (hc.hV.mem_nhds hc.h0)) 0).smul_const
            c5_o3).deriv] at hd
          refine ⟨deriv Y 0 0 / Y 0 0, ?_⟩
          have hy0e : Y 0 = Y 0 0 • c5_o3 := hev.self_of_nhds
          calc deriv Y 0 = deriv Y 0 0 • c5_o3 := hd
            _ = ((deriv Y 0 0 / Y 0 0) * Y 0 0) • c5_o3 := by rw [div_mul_cancel₀ _ hY0]
            _ = (deriv Y 0 0 / Y 0 0) • Y 0 := by rw [← smul_smul, ← hy0e]
        refine (hc.himm 0 hc.h0).resolve_right (fun h => h hYpr) ?_
        have hs0 := hs 0 hc.h0; let j : Fin 3 := i + 1
        have hXj : X 0 j ≠ 0 := fun hj0 => hc.hX 0 hc.h0 (funext fun k => by
          dsimp only [j] at hj0
          fin_cases i <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            Fin.isValue, Fin.reduceAdd, Pi.zero_apply] at hXi0 hj0 ⊢ <;>
            (first | exact hXi0 | exact hj0 | linear_combination hs0 - hXi0 - hj0))
        refine ⟨deriv X 0 j / X 0 j, funext fun k => ?_⟩
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hXj]; fin_cases i
        · change X 0 0 = 0 at hXi0; change deriv X 0 0 = 0 at hdXi0; fin_cases k
          · change deriv X 0 0 * X 0 1 = deriv X 0 1 * X 0 0; rw [hdXi0, hXi0, zero_mul, mul_zero]
          · rfl
          · change deriv X 0 2 * X 0 1 = deriv X 0 1 * X 0 2
            linear_combination X 0 1 * hds - deriv X 0 1 * hs0 - X 0 1 * hdXi0 + deriv X 0 1 * hXi0
        · change X 0 1 = 0 at hXi0; change deriv X 0 1 = 0 at hdXi0; fin_cases k
          · change deriv X 0 0 * X 0 2 = deriv X 0 2 * X 0 0
            linear_combination X 0 2 * hds - deriv X 0 2 * hs0 - X 0 2 * hdXi0 + deriv X 0 2 * hXi0
          · change deriv X 0 1 * X 0 2 = deriv X 0 2 * X 0 1; rw [hdXi0, hXi0, zero_mul, mul_zero]
          · rfl
        · change X 0 2 = 0 at hXi0; change deriv X 0 2 = 0 at hdXi0; fin_cases k
          · rfl
          · change deriv X 0 1 * X 0 0 = deriv X 0 0 * X 0 1
            linear_combination X 0 0 * hds - deriv X 0 0 * hs0 - X 0 0 * hdXi0 + deriv X 0 0 * hXi0
          · change deriv X 0 2 * X 0 0 = deriv X 0 0 * X 0 2; rw [hdXi0, hXi0, zero_mul, mul_zero]
      inj_coord := by
        rintro _ ⟨x₁, hx₁, -, rfl⟩ _ ⟨x₂, hx₂, -, rfl⟩ h1 _; exact Prod.ext h1 rfl }
  refine ⟨{ alg := halg, conn := hconn, chart := hch, canon := hcn
            deg₁ := ?_, deg₂ := ?_ }, hKp⟩
  · have hx1 : (![1, -1, 0] : Fin 3 → ℂ) ≠ 0 := fun h => one_ne_zero (congr_fun h 0)
    have hp1 : (projMk ![1, -1, 0] hx1, projMk c5_o3 c5_one) ∈ c5_sL := ⟨_, hx1, by simp, rfl⟩
    refine ⟨Pi.single 0 1, ⟨_, _, hx1, c5_one, hp1, by simp [Pi.single_apply]⟩,
      fun ord F hord hF => ?_⟩
    have hx0 : (![0, 1, -1] : Fin 3 → ℂ) ≠ 0 := fun h => one_ne_zero (congr_fun h 1)
    let p₀ : FlagPt := (projMk ![0, 1, -1] hx0, projMk c5_o3 c5_one)
    have hc0 : FlagChart c5_sL p₀ Set.univ (chX false 0) (fun _ => c5_o3) := by
      have he : (projMk (chX false 0 0) (fun h => one_ne_zero (congr_fun h 1)),
          projMk c5_o3 c5_one) = p₀ :=
        Prod.ext ((projMk_eq_iff _ _).2 ⟨1, one_ne_zero, by ext i; fin_cases i <;> simp [chX]⟩) rfl
      simpa only [he] using hchM false 0
    have ho0 : ord p₀ = 1 := by
      have h := hord p₀ ⟨_, hx0, by simp, rfl⟩ Set.univ _ _ hc0
      have h1 : analyticOrderAt (fun z : ℂ => z) 0 = 1 :=
        analyticAt_id.analyticOrderAt_eq_natCast.2 ⟨1, analyticAt_const, one_ne_zero, by simp⟩
      have hsum : (fun z : ℂ =>
          ∑ i : Fin 3, (Pi.single (0 : Fin 3) (1 : ℂ) : Fin 3 → ℂ) i * chX false 0 z i) =
          fun z => z := by ext z; simp [Pi.single_apply, chX]
      rw [hsum, h1] at h; exact_mod_cast h.symm
    have hFeq : F = {p₀} := by
      ext p; rw [← Finset.mem_coe, hF, Finset.mem_singleton]
      refine ⟨fun ⟨hp, hpo⟩ => ?_, fun h => h ▸ ⟨⟨_, hx0, by simp, rfl⟩, by omega⟩⟩
      rcases hch p hp with ⟨V, X, Y, hc⟩
      have hX0 : X 0 0 = 0 := by
        have han := (coord_an (0 : Fin 3)).comp
          (DifferentiableOn.analyticAt hc.hdX (hc.hV.mem_nhds hc.h0))
        refine han.analyticOrderAt_ne_zero.1 ?_
        have h := hord p hp V X Y hc
        have hsx : (fun z => ∑ i : Fin 3, (Pi.single 0 1 : Fin 3 → ℂ) i * X z i) =
            (fun v : Fin 3 → ℂ => v 0) ∘ X := by ext z; simp [Pi.single_apply]
        rw [hsx] at h; rw [h]; exact_mod_cast hpo.ne'
      rcases hp with ⟨x, hx, hs, rfl⟩
      rcases (projMk_eq_iff (hc.hX 0 hc.h0) hx).1 (congr_arg Prod.fst hc.hp) with ⟨c, hc', hce⟩
      have hx0' : x 0 = 0 := (mul_eq_zero.1 (by simpa [hce] using hX0)).resolve_left hc'
      have hx1' : x 1 ≠ 0 := fun h1 => hx (funext fun i => by
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply] <;>
          (first | exact hx0' | exact h1 | linear_combination hs - hx0' - h1))
      exact Prod.ext ((projMk_eq_iff hx hx0).2 ⟨x 1, hx1', funext fun i => by
        fin_cases i <;> simp [hx0']; linear_combination hs - hx0'⟩) rfl
    rw [hFeq, Finset.sum_singleton, ho0]
  · have hx1 : (![1, -1, 0] : Fin 3 → ℂ) ≠ 0 := fun h => one_ne_zero (congr_fun h 0)
    refine ⟨Pi.single 0 1, ⟨_, _, hx1, c5_one, ⟨_, hx1, by simp, rfl⟩,
      by simp [Pi.single_apply, c5_o3]⟩, fun ord F hord hF => ?_⟩
    have hF0 : F = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun p hp => by
      rcases finset_mem_of_coe hF hp with ⟨hpC, hpo⟩; rcases hch p hpC with ⟨V, X, Y, hc⟩
      rcases hpC with ⟨x, hx, -, hpe⟩; rcases (projMk_eq_iff (hc.hY 0 hc.h0) c5_one).1
        (congr_arg Prod.snd (hc.hp.trans hpe)) with ⟨c, hc', hce⟩
      have hY0 : Y 0 0 ≠ 0 := by simp [hce, c5_o3, hc']
      have ho := hord p (by rcases hc.mapsTo hc.h0 with h; rwa [hc.hp] at h) V X Y hc
      have hsy : (fun z => ∑ i : Fin 3, (Pi.single 0 1 : Fin 3 → ℂ) i * Y z i) =
          (fun v : Fin 3 → ℂ => v 0) ∘ Y := by ext z; simp [Pi.single_apply]
      rw [hsy] at ho
      have h0 := ((coord_an (0 : Fin 3)).comp
        (DifferentiableOn.analyticAt hc.hdY (hc.hV.mem_nhds hc.h0))).analyticOrderAt_eq_zero.2 hY0
      rw [h0] at ho; have : ord p = 0 := by exact_mod_cast ho.symm
      omega
    simp [hF0]

private structure C5Dp (C : Set FlagPt) : Prop where
  avoid_02 : ∀ (x y : Fin 3 → ℂ) (hx : x ≠ 0) (hy : y ≠ 0),
    (projMk x hx, projMk y hy) ∈ C → x 0 ≠ 0 ∨ y 2 ≠ 0
  not_snd0 : ∀ he : (![1, 0, 0] : Fin 3 → ℂ) ≠ 0, projMk ![1, 0, 0] he ∉ Prod.snd '' C
  not_fst2 : ∀ he : (![0, 0, 1] : Fin 3 → ℂ) ≠ 0, projMk ![0, 0, 1] he ∉ Prod.fst '' C
  trans0 : ∀ p ∈ C, ∀ V X Y, FlagChart C p V X Y → X 0 0 = 0 → deriv X 0 0 ≠ 0
  trans2 : ∀ p ∈ C, ∀ V X Y, FlagChart C p V X Y → Y 0 2 = 0 → deriv Y 0 2 ≠ 0
  inj0 : ∀ p ∈ C, ∀ q ∈ C, p.1 = q.1 → p.1 ∈ projLine ![1, 0, 0] → p = q
  inj2 : ∀ p ∈ C, ∀ q ∈ C, p.2 = q.2 → p.2 ∈ projLine ![0, 0, 1] → p = q

private lemma FlagCurve.c5_dpos {C : Set FlagPt} {a b : ℕ} {K : ℤ}
    (hC : FlagCurve C a b K) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ C₂ : Set FlagPt, FlagCurve C₂ a b K ∧ C5Dp C₂ := by
  have hbad₁ : (Prod.fst '' flagRam₁ C ∪ flagDbl₁ C).Finite :=
    ((hC.ram₁_finite ha).image Prod.fst).union hC.dbl₁_finite
  rcases hC.avoid_line hbad₁ with ⟨r₀, hr₀, hs₀, hb₀⟩
  rcases hC.lin₁_deg (hC.lin₁_nonvan_of_not_snd hr₀ hs₀ ha) with ⟨_, A₀, _, hA₀, hiff₀, _⟩
  have hA₀m : ∀ p ∈ C, p.1 ∈ projLine r₀ ↔ p ∈ A₀ := fun p hp =>
    ⟨fun h => finset_mem_of_set hA₀ ⟨hp, (hiff₀ p hp).2 h⟩,
      fun h => (hiff₀ p hp).1 (finset_mem_of_coe hA₀ h).2⟩
  rcases Function.ne_iff.1 hr₀ with ⟨i₀, hi₀⟩; let i₁ : Fin 3 := i₀ + 1; let i₂ : Fin 3 := i₀ + 2
  have hi10 : i₁ ≠ i₀ := by fin_cases i₀ <;> omega
  have hi20 : i₂ ≠ i₀ := by fin_cases i₀ <;> omega
  have hi12 : i₁ ≠ i₂ := by fin_cases i₀ <;> omega
  let u₁ : Fin 3 → ℂ := Pi.single i₁ (r₀ i₀) - Pi.single i₀ (r₀ i₁)
  let u₂ : Fin 3 → ℂ := Pi.single i₂ (r₀ i₀) - Pi.single i₀ (r₀ i₂)
  have hru₁ : (∑ k, r₀ k * u₁ k) = 0 := by
    simp [u₁, mul_sub, Finset.sum_sub_distrib, Pi.single_apply]; ring
  have hru₂ : (∑ k, r₀ k * u₂ k) = 0 := by
    simp [u₂, mul_sub, Finset.sum_sub_distrib, Pi.single_apply]; ring
  have hcdN : ∀ t : ℂ, u₁ + t • u₂ ≠ 0 := fun t h => hi₀ (by
    simpa [u₁, u₂, hi10.symm, hi12] using congr_fun h i₁)
  have hcr_u : cross3 u₁ u₂ = (r₀ i₀) • r₀ := by
    have s0 : ∀ x : ℂ, (Pi.single (0 : Fin 3) x : Fin 3 → ℂ) = ![x, 0, 0] := fun x => by
      ext j; fin_cases j <;> rfl
    have s1 : ∀ x : ℂ, (Pi.single (1 : Fin 3) x : Fin 3 → ℂ) = ![0, x, 0] := fun x => by
      ext j; fin_cases j <;> rfl
    have s2 : ∀ x : ℂ, (Pi.single (2 : Fin 3) x : Fin 3 → ℂ) = ![0, 0, x] := fun x => by
      ext j; fin_cases j <;> rfl
    ext k; fin_cases i₀ <;> fin_cases k <;>
      (simp only [i₁, i₂, u₁, u₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Fin.reduceAdd, s0, s1, s2]
       dsimp only [cross3, Fin.isValue, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
         Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)
  let Bad₂ : Set (ComplexProj 3) :=
    (Prod.fst '' flagRam₁ (Prod.swap '' C) ∪ flagDbl₁ (Prod.swap '' C)) ∪
      Prod.snd '' (A₀ : Set FlagPt)
  have hBad₂_fin : Bad₂.Finite :=
    (((hC.swap.ram₁_finite hb).image Prod.fst).union hC.swap.dbl₁_finite).union
      (A₀.finite_toSet.image Prod.snd)
  have hBad₂_snd : Bad₂ ⊆ Prod.snd '' C := by
    rintro _ ((⟨_, ⟨⟨p, hp, rfl⟩, -⟩, rfl⟩ | ⟨⟨_, ⟨p, hp, rfl⟩, -, -, -, rfl, -⟩⟩) | ⟨p, hpA, rfl⟩)
    · exact ⟨p, hp, rfl⟩
    · exact ⟨p, hp, rfl⟩
    · exact ⟨p, (finset_mem_of_coe hA₀ hpA).1, rfl⟩
  have hBad₂_t : ∀ q ∈ Bad₂, {t : ℂ | q ∈ projLine (u₁ + t • u₂)}.Finite := fun q hq => by
    rcases exists_rep q with ⟨y, hy, hqy⟩
    by_cases h2 : (∑ k, u₂ k * y k) ≠ 0
    · refine (Set.finite_singleton (-(∑ k, u₁ k * y k) / ∑ k, u₂ k * y k)).subset fun t ht => ?_
      have h0 : (∑ k, u₁ k * y k) + t * ∑ k, u₂ k * y k = 0 := by
        have := ht y hy hqy
        simpa [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc] using this
      rw [Set.mem_singleton_iff, eq_div_iff h2]; linear_combination h0
    · have h20 : (∑ k, u₂ k * y k) = 0 := Classical.not_not.1 h2
      have h1 : (∑ k, u₁ k * y k) ≠ 0 := fun h10 => hs₀ (by
        have hcr_ne : cross3 u₁ u₂ ≠ 0 := by rw [hcr_u]; exact smul_ne_zero hi₀ hr₀
        have hpe : projMk y hy = projMk r₀ hr₀ := (projMk_eq_cross3 (hc := hcr_ne) h10 h20).trans
            ((projMk_eq_iff hcr_ne hr₀).2 ⟨r₀ i₀, hi₀, hcr_u⟩)
        rw [← hpe, hqy]; exact hBad₂_snd hq)
      refine Set.finite_empty.subset fun t ht => h1 ?_
      have := ht y hy hqy
      have h0 : (∑ k, u₁ k * y k) + t * ∑ k, u₂ k * y k = 0 := by
        simpa [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc] using this
      rw [h20, mul_zero, add_zero] at h0; exact h0
  have hA₀_t : ∀ p ∈ A₀, {t : ℂ | projMk (u₁ + t • u₂) (hcdN t) = p.1}.Finite :=
    fun p _ => by
      rcases exists_rep p.1 with ⟨x, hx, hpx⟩
      refine (Set.finite_singleton (x i₂ / x i₁)).subset fun t ht => ?_
      rcases (projMk_eq_iff _ hx).1 (ht.trans hpx.symm) with ⟨c, hc, hce⟩
      have h1 : r₀ i₀ = c * x i₁ := by
        simpa [u₁, u₂, Pi.single_apply, hi10.symm, hi12] using congr_fun hce i₁
      have h2 : t * r₀ i₀ = c * x i₂ := by
        simpa [u₁, u₂, hi20.symm, hi12.symm] using congr_fun hce i₂
      have hx1 : x i₁ ≠ 0 := fun h0 => hi₀ (h1.trans (by simp [h0]))
      rw [Set.mem_singleton_iff, eq_div_iff hx1]
      exact mul_left_cancel₀ hc (by linear_combination -t * h1 + h2)
  let Tbad : Set ℂ := (⋃ q ∈ Bad₂, {t | q ∈ projLine (u₁ + t • u₂)}) ∪
    ⋃ p ∈ (A₀ : Set FlagPt), {t | projMk (u₁ + t • u₂) (hcdN t) = p.1}
  have hTfin : Tbad.Finite := (hBad₂_fin.biUnion hBad₂_t).union
    (A₀.finite_toSet.biUnion fun p hp => hA₀_t p hp)
  have hCinf : (Set.univ : Set ℂ).Infinite :=
    Set.infinite_univ_iff.2 (Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective)
  rcases (hCinf.sdiff hTfin).nonempty with ⟨t₀, -, ht₀⟩; let c₂ : Fin 3 → ℂ := u₁ + t₀ • u₂
  have hc₂ : c₂ ≠ 0 := hcdN t₀
  have hrc₂ : (∑ k, r₀ k * c₂ k) = 0 := by
    simp [c₂, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, mul_left_comm, hru₁, hru₂]
  have hc₂_fst : projMk c₂ hc₂ ∉ Prod.fst '' C := by
    rintro ⟨p, hpC, hpe⟩
    have hpA : p ∈ A₀ := (hA₀m p hpC).1 fun v hv hve => by
      rcases (projMk_eq_iff hv hc₂).1 (hve.trans hpe) with ⟨c, -, rfl⟩
      have : (∑ k, r₀ k * (c • c₂) k) = c * ∑ k, r₀ k * c₂ k := by
        simp [Finset.mul_sum, mul_left_comm]
      rw [this, hrc₂, mul_zero]
    exact ht₀ (Or.inr (Set.mem_iUnion₂.2 ⟨p, hpA, hpe.symm⟩))
  have hc₂_bad : ∀ q ∈ Bad₂, q ∉ projLine c₂ := fun q hq h =>
    ht₀ (Or.inl (Set.mem_iUnion₂.2 ⟨q, hq, h⟩))
  let r₁ : Fin 3 → ℂ := cross3 (fun k => star (r₀ k)) c₂
  let r₂ : Fin 3 → ℂ := fun k => star (c₂ k)
  let s₀ : ℂ := ∑ k : Fin 3, r₀ k * star (r₀ k); let s₂ : ℂ := ∑ k : Fin 3, c₂ k * star (c₂ k)
  have hnS : ∀ {v : Fin 3 → ℂ}, v ≠ 0 → (∑ k : Fin 3, v k * star (v k)) ≠ 0 :=
    fun {v} hv h0 => by
      rcases Function.ne_iff.1 hv with ⟨k, hk⟩; have hre := congr_arg Complex.re h0
      simp only [Complex.zero_re] at hre
      have hpos : 0 < ∑ j : Fin 3, Complex.normSq (v j) :=
        Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
          ⟨k, Finset.mem_univ k, Complex.normSq_pos.2 hk⟩
      have heq : (∑ j : Fin 3, v j * star (v j)).re = ∑ j : Fin 3, Complex.normSq (v j) := by
        simp [Complex.mul_conj]
      linarith
  have hs₀n : s₀ ≠ 0 := hnS hr₀; have hs₂n : s₂ ≠ 0 := hnS hc₂
  have hcr01 : cross3 r₀ r₁ = (-s₀) • c₂ := by
    simp only [Fin.sum_univ_three] at hrc₂
    ext k; fin_cases k
    · change r₀ 1 * (star (r₀ 0) * c₂ 1 - star (r₀ 1) * c₂ 0) -
        r₀ 2 * (star (r₀ 2) * c₂ 0 - star (r₀ 0) * c₂ 2) = -s₀ * c₂ 0
      simp only [s₀, Fin.sum_univ_three]; linear_combination star (r₀ 0) * hrc₂
    · change r₀ 2 * (star (r₀ 1) * c₂ 2 - star (r₀ 2) * c₂ 1) -
        r₀ 0 * (star (r₀ 0) * c₂ 1 - star (r₀ 1) * c₂ 0) = -s₀ * c₂ 1
      simp only [s₀, Fin.sum_univ_three]; linear_combination star (r₀ 1) * hrc₂
    · change r₀ 0 * (star (r₀ 2) * c₂ 0 - star (r₀ 0) * c₂ 2) -
        r₀ 1 * (star (r₀ 1) * c₂ 2 - star (r₀ 2) * c₂ 1) = -s₀ * c₂ 2
      simp only [s₀, Fin.sum_univ_three]; linear_combination star (r₀ 2) * hrc₂
  have hdet : (∑ k, r₀ k * cross3 r₁ r₂ k) = -s₀ * s₂ := by
    have : (∑ k, r₀ k * cross3 r₁ r₂ k) = ∑ k, r₂ k * cross3 r₀ r₁ k := by
      simp [cross3, Fin.sum_univ_three]; ring
    rw [this, hcr01]; simp [r₂, s₂, Fin.sum_univ_three]; ring
  have hdtN : (∑ k, r₀ k * cross3 r₁ r₂ k) ≠ 0 := by
    rw [hdet]; exact mul_ne_zero (neg_ne_zero.2 hs₀n) hs₂n
  let ψ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of (![r₀, r₁, r₂])
  rcases mat3_inv hdtN with ⟨ψi, hL, hR, hcol2⟩
  have hcol2' : ψi.mulVec ![0, 0, 1] = s₂⁻¹ • c₂ := by
    rw [hcol2, hdet, hcr01, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (neg_ne_zero.2 hs₀n),
      mul_one]
  have hrow0 : ∀ x : Fin 3 → ℂ, ψ.mulVec x 0 = ∑ k, r₀ k * x k := fun _ => rfl
  have hcol2_dot : ∀ y : Fin 3 → ℂ, ψi.transpose.mulVec y 2 = s₂⁻¹ * ∑ k, c₂ k * y k := fun y => by
      have : ψi.transpose.mulVec y 2 = ∑ k, ψi.mulVec ![0, 0, 1] k * y k := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [this, hcol2']; simp [Finset.mul_sum, mul_assoc]
  have hLt : ψ.transpose * ψi.transpose = 1 := by
    rw [← Matrix.transpose_mul, hL, Matrix.transpose_one]
  have hhyp : ∀ {w v : Fin 3 → ℂ} (hv : v ≠ 0), (∑ k, w k * v k) = 0 →
      projMk v hv ∈ projLine w := fun {w v} hv h0 v' hv' hve => by
    rcases (projMk_eq_iff hv' hv).1 hve with ⟨c, -, rfl⟩
    rw [show (∑ k, w k * (c • v) k) = c * ∑ k, w k * v k by
      simp [Finset.mul_sum, mul_left_comm], h0, mul_zero]
  refine ⟨flagAct ψ ψi hL '' C, hC.act hL,
    { avoid_02 := ?_, not_snd0 := ?_, not_fst2 := ?_, trans0 := ?_, trans2 := ?_,
      inj0 := ?_, inj2 := ?_ }⟩
  · rintro x' y' hx' hy' ⟨p, hpC, hpe⟩; by_contra hb'
    have hx0 : x' 0 = 0 := Classical.not_not.1 fun h => hb' (Or.inl h)
    have hy2 : y' 2 = 0 := Classical.not_not.1 fun h => hb' (Or.inr h)
    rcases exists_rep p.1 with ⟨x, hx, hpx⟩; rcases exists_rep p.2 with ⟨y, hy, hpy⟩
    rcases (projMk_eq_iff (projMap_matrix hL hx) hx').1
      (by have := congr_arg Prod.fst hpe; dsimp [flagAct] at this
          rwa [← hpx, projLin_mk] at this) with
      ⟨cx, -, hcxe⟩
    rcases (projMk_eq_iff (projMap_matrix hLt hy) hy').1
      (by have := congr_arg Prod.snd hpe; dsimp [flagAct] at this
          rwa [← hpy, projLin_mk] at this) with
      ⟨cy, -, hcye⟩
    have hpA : p ∈ A₀ := (hA₀m p hpC).1 (hpx ▸ hhyp hx (by
      rw [← hrow0, hcxe, Pi.smul_apply, hx0, smul_zero]))
    have hcy0 : (∑ k, c₂ k * y k) = 0 := (mul_eq_zero.1 (by
      rw [← hcol2_dot, hcye, Pi.smul_apply, hy2, smul_zero])).resolve_left (inv_ne_zero hs₂n)
    exact hc₂_bad p.2 (Or.inr ⟨p, hpA, rfl⟩) (hpy ▸ hhyp hy hcy0)
  · rintro he ⟨_, ⟨p, hpC, rfl⟩, hpe⟩
    rcases exists_rep p.2 with ⟨y, hy, hpy⟩
    have h1 : projMk (ψi.transpose.mulVec y) (projMap_matrix hLt hy) = projMk ![1, 0, 0] he := by
      dsimp [flagAct] at hpe; rwa [← hpy, projLin_mk] at hpe
    have h2 := congr_arg (projLin ψ.transpose ψi.transpose (mul_eq_one_comm.1 hLt)) h1
    rw [← projLin_mk _ _ hLt hy, projLin_leftInv] at h2; rw [projLin_mk] at h2
    have htr : ψ.transpose.mulVec ![1, 0, 0] = r₀ := by
      ext k; simp [ψ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    exact hs₀ ⟨p, hpC, hpy.symm.trans (h2.trans ((projMk_eq_iff _ hr₀).2
      ⟨1, one_ne_zero, by rw [one_smul, htr]⟩))⟩
  · rintro he ⟨_, ⟨p, hpC, rfl⟩, hpe⟩
    rcases exists_rep p.1 with ⟨x, hx, hpx⟩
    have h1 : projMk (ψ.mulVec x) (projMap_matrix hL hx) = projMk ![0, 0, 1] he := by
      dsimp [flagAct] at hpe; rwa [← hpx, projLin_mk] at hpe
    have h2 := congr_arg (projLin ψi ψ hR) h1
    rw [← projLin_mk _ _ hL hx, projLin_leftInv] at h2; rw [projLin_mk] at h2
    exact hc₂_fst ⟨p, hpC, hpx.symm.trans (h2.trans ((projMk_eq_iff _ hc₂).2
      ⟨s₂⁻¹, inv_ne_zero hs₂n, hcol2'⟩))⟩
  · rintro _ ⟨p, hpC, rfl⟩ V X' Y' hc' h0 hd0
    have hc : FlagChart C p V (fun z => ψi.mulVec (X' z)) (fun z => ψ.transpose.mulVec (Y' z)) :=
      have hset : flagAct ψi ψ hR '' (flagAct ψ ψi hL '' C) = C := by
        ext q; simp only [Set.mem_image]; refine ⟨?_, fun hq =>
          ⟨_, ⟨q, hq, rfl⟩, flagAct_leftInv hL q⟩⟩
        rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩; rwa [flagAct_leftInv hL]
      by have h := hc'.act hR; rwa [show flagAct ψi ψ hR '' (flagAct ψ ψi hL '' C) = C from
          hset, show flagAct ψi ψ hR (flagAct ψ ψi hL p) = p from flagAct_leftInv hL p] at h
    exact hC.transverse_of_avoid hr₀ hs₀ (fun q hq => hb₀ q.1 (Or.inl ⟨q, hq, rfl⟩)) p hpC V _ _ hc
      (by rw [← hrow0, Matrix.mulVec_mulVec, hR, Matrix.one_mulVec, h0])
      (by rw [deriv_mulVec_comp ψi (hc'.hdX.differentiableAt (hc'.hV.mem_nhds hc'.h0)),
            ← hrow0, Matrix.mulVec_mulVec, hR, Matrix.one_mulVec, hd0])
  · rintro _ ⟨p, hpC, rfl⟩ V X' Y' hc' h0 hd0
    have hc : FlagChart C p V (fun z => ψi.mulVec (X' z)) (fun z => ψ.transpose.mulVec (Y' z)) :=
      have hset : flagAct ψi ψ hR '' (flagAct ψ ψi hL '' C) = C := by
        ext q; simp only [Set.mem_image]; refine ⟨?_, fun hq =>
          ⟨_, ⟨q, hq, rfl⟩, flagAct_leftInv hL q⟩⟩
        rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩; rwa [flagAct_leftInv hL]
      by have h := hc'.act hR; rwa [show flagAct ψi ψ hR '' (flagAct ψ ψi hL '' C) = C from
          hset, show flagAct ψi ψ hR (flagAct ψ ψi hL p) = p from flagAct_leftInv hL p] at h
    have hinvY : ∀ v, ψi.transpose.mulVec (ψ.transpose.mulVec v) = v := fun v => by
      rw [Matrix.mulVec_mulVec, mul_eq_one_comm.1 hLt, Matrix.one_mulVec]
    have hsnd_sw : projMk c₂ hc₂ ∉ Prod.snd '' (Prod.swap '' C) := by
      rintro ⟨_, ⟨q, hq, rfl⟩, he⟩; exact hc₂_fst ⟨q, hq, he⟩
    refine hC.swap.transverse_of_avoid hc₂ hsnd_sw
      (fun q hq => hc₂_bad q.1 (Or.inl (Or.inl ⟨q, hq, rfl⟩)))
      p.swap ⟨p, hpC, rfl⟩ V _ _ hc.swap ?_ ?_
    · have := hcol2_dot (ψ.transpose.mulVec (Y' 0)); rw [hinvY, h0] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (inv_ne_zero hs₂n)
    · rw [deriv_mulVec_comp ψ.transpose (hc'.hdY.differentiableAt (hc'.hV.mem_nhds hc'.h0))]
      have := hcol2_dot (ψ.transpose.mulVec (deriv Y' 0)); rw [hinvY, hd0] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (inv_ne_zero hs₂n)
  · rintro _ ⟨p, hpC, rfl⟩ _ ⟨q, hqC, rfl⟩ h1 hhyp0
    have hpq1 : p.1 = q.1 := by
      have e := congr_arg (projLin ψi ψ hR) h1
      simpa only [flagAct, show ∀ u, projLin ψi ψ hR (projLin ψ ψi hL u) = u from
        projLin_leftInv _ _ hL] using e
    by_contra hne
    rcases exists_rep p.1 with ⟨x, hx, hpx⟩
    have h0 : (∑ k, r₀ k * x k) = 0 := by
      simpa [hrow0, Fin.sum_univ_three] using hhyp0 (ψ.mulVec x) (projMap_matrix hL hx)
        (by dsimp [flagAct]; rw [← hpx, projLin_mk])
    exact hb₀ p.1 (Or.inr ⟨p, hpC, q, hqC, fun h => hne (congr_arg _ h), rfl, hpq1.symm⟩)
      (hpx ▸ hhyp hx h0)
  · rintro _ ⟨p, hpC, rfl⟩ _ ⟨q, hqC, rfl⟩ h2 hhyp2
    have hpq2 : p.2 = q.2 := by
      have e := congr_arg (projLin ψ.transpose ψi.transpose (mul_eq_one_comm.1 hLt)) h2
      simpa only [flagAct, show ∀ u, projLin ψ.transpose ψi.transpose (mul_eq_one_comm.1 hLt)
        (projLin ψi.transpose ψ.transpose hLt u) = u from projLin_leftInv _ _ hLt] using e
    by_contra hne
    rcases exists_rep p.2 with ⟨y, hy, hpy⟩
    have h0 : (∑ k, c₂ k * y k) = 0 := (mul_eq_zero.1 (by
      rw [← hcol2_dot]
      simpa [Fin.sum_univ_three] using hhyp2 (ψi.transpose.mulVec y) (projMap_matrix hLt hy)
        (by dsimp [flagAct]; rw [← hpy, projLin_mk]))).resolve_left (inv_ne_zero hs₂n)
    exact hc₂_bad p.2 (Or.inl (Or.inr ⟨p.swap, ⟨p, hpC, rfl⟩, q.swap, ⟨q, hqC, rfl⟩,
      fun h => hne (congr_arg _ (Prod.swap_injective h)), rfl, hpq2.symm⟩)) (hpy ▸ hhyp hy h0)

private noncomputable def c5_dv (x y : Fin 3 → ℂ) : Fin 4 → ℂ :=
  ![x 0 * y 2, 2 * x 2 * y 2 + x 1 * y 1, x 0 * y 1, x 1 * y 2]

private lemma c5_dvS (cx cy : ℂ) (x y : Fin 3 → ℂ) :
    c5_dv (cx • x) (cy • y) = (cx * cy) • c5_dv x y := by
  ext i; fin_cases i <;> simp [c5_dv] <;> ring

private lemma c5_dvN {x y : Fin 3 → ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hinc : (∑ i : Fin 3, x i * y i) = 0) (hor : x 0 ≠ 0 ∨ y 2 ≠ 0) :
    c5_dv x y ≠ 0 := by
  simp only [Fin.sum_univ_three] at hinc
  by_cases hx0 : x 0 = 0
  · have hy2 : y 2 ≠ 0 := hor.resolve_left (not_not.2 hx0)
    have h11 : x 1 * y 1 = -x 2 * y 2 := by linear_combination hinc - hx0 * y 0
    intro h0
    have h1 : x 2 * y 2 = 0 := by
      have := congr_fun h0 1; simp only [c5_dv, Pi.zero_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero, h11] at this; linear_combination this
    have h3 : x 1 * y 2 = 0 := congr_fun h0 3
    exact hx (funext fun i => by
      fin_cases i
      · exact hx0
      · exact (mul_eq_zero.1 h3).resolve_right hy2
      · exact (mul_eq_zero.1 h1).resolve_right hy2)
  · by_cases hy2 : y 2 = 0
    · intro h0
      have hy1 : y 1 = 0 := (mul_eq_zero.1 (congr_fun h0 2)).resolve_left hx0
      have hy0 : y 0 = 0 := (mul_eq_zero.1 (by
        linear_combination hinc - x 1 * hy1 - x 2 * hy2)).resolve_left hx0
      exact hy (funext fun i => by fin_cases i <;> assumption)
    · exact fun h0 => mul_ne_zero hx0 hy2 (congr_fun h0 0)

private lemma c5_dvC (x y dx dy : Fin 3 → ℂ) :
    standardContactForm (c5_dv x y)
      ![x 0 * dy 2 + dx 0 * y 2, 2 * (x 2 * dy 2 + dx 2 * y 2) + (x 1 * dy 1 + dx 1 * y 1),
        x 0 * dy 1 + dx 0 * y 1, x 1 * dy 2 + dx 1 * y 2] =
      2 * y 2 * (x 0 * (∑ i : Fin 3, y i * dx i) - dx 0 * ∑ i : Fin 3, x i * y i) := by
  simp only [standardContactForm, c5_dv, Fin.sum_univ_three, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

open MvPolynomial in
private lemma c5_emb {C₀ : Set FlagPt} {a b g : ℕ}
    (hC₀ : FlagCurve C₀ a b (2 * (g : ℤ) - 2)) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ Γ : Set (ComplexProj 4), IsSmoothLegendrianCurve Γ g (a + b) := by
  rcases hC₀.c5_dpos ha hb with ⟨C, hC, hD⟩
  let dflt : ComplexProj 4 := projMk ![1, 0, 0, 0] (fun h => one_ne_zero (congr_fun h 0))
  classical
  classical
  let θ : FlagPt → ComplexProj 4 := fun p => Quotient.liftOn₂ p.1 p.2
      (fun (u v : {x : Fin 3 → ℂ // x ≠ 0}) =>
        if h : c5_dv u.1 v.1 ≠ 0 then projMk (c5_dv u.1 v.1) h else dflt)
      fun a₁ a₂ b₁ b₂ h₁ h₂ => by
        rcases h₁ with ⟨c₁, hc₁⟩; rcases h₂ with ⟨c₂, hc₂⟩
        have e₁ : a₁.1 = (c₁ : ℂ) • b₁.1 := hc₁.symm; have e₂ : a₂.1 = (c₂ : ℂ) • b₂.1 := hc₂.symm
        have hc : (c₁ : ℂ) * (c₂ : ℂ) ≠ 0 := mul_ne_zero c₁.ne_zero c₂.ne_zero
        have hds : c5_dv a₁.1 a₂.1 = ((c₁ : ℂ) * (c₂ : ℂ)) • c5_dv b₁.1 b₂.1 := by
          rw [e₁, e₂]; exact c5_dvS _ _ _ _
        by_cases hv : c5_dv b₁.1 b₂.1 ≠ 0
        · have ha' : c5_dv a₁.1 a₂.1 ≠ 0 := by rw [hds]; exact smul_ne_zero hc hv
          simp only [dif_pos ha', dif_pos hv]; exact (projMk_eq_iff _ _).2 ⟨_, hc, hds⟩
        · have ha' : ¬ c5_dv a₁.1 a₂.1 ≠ 0 := by rw [hds]; simpa [hc] using hv
          simp only [dif_neg ha', dif_neg hv]
  have hθ_mk : ∀ {x y : Fin 3 → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hd : c5_dv x y ≠ 0),
      θ (projMk x hx, projMk y hy) = projMk (c5_dv x y) hd := fun _ _ hd => dif_pos hd
  have hθ_ne : ∀ {x y : Fin 3 → ℂ} (hx : x ≠ 0) (hy : y ≠ 0),
      (projMk x hx, projMk y hy) ∈ C → c5_dv x y ≠ 0 := fun hx hy hp =>
    c5_dvN hx hy (hC.inc hp) (hD.avoid_02 _ _ hx hy hp)
  have hθ_cont : ContinuousOn θ C := by
    rw [continuousOn_iff]; intro p hp U hU hpU; rcases exists_rep p.1 with ⟨x₀, hx₀, hpx⟩
    rcases exists_rep p.2 with ⟨y₀, hy₀, hpy⟩
    have hpe : p = (projMk x₀ hx₀, projMk y₀ hy₀) := Prod.ext hpx.symm hpy.symm
    let W : Set FlagPt := {q | ∃ (x y : Fin 3 → ℂ) (hx : x ≠ 0) (hy : y ≠ 0)
      (hd : c5_dv x y ≠ 0), q = (projMk x hx, projMk y hy) ∧ projMk (c5_dv x y) hd ∈ U}
    have hWo : IsOpen W := by
      rw [isOpen_flagPt_iff]
      have heq : {ab : {x : Fin 3 → ℂ // x ≠ 0} × {y : Fin 3 → ℂ // y ≠ 0} |
          (projMk ab.1.1 ab.1.2, projMk ab.2.1 ab.2.2) ∈ W} =
          {ab | ∃ hd : c5_dv ab.1.1 ab.2.1 ≠ 0, projMk (c5_dv ab.1.1 ab.2.1) hd ∈ U} := by
        ext ⟨⟨x, hx⟩, ⟨y, hy⟩⟩; refine ⟨?_, fun ⟨hd, h⟩ => ⟨x, y, hx, hy, hd, rfl, h⟩⟩
        rintro ⟨x', y', hx', hy', hd', h1, h2⟩
        rcases (projMk_eq_iff hx hx').1 (congr_arg Prod.fst h1) with ⟨cx, hcx, rfl⟩
        rcases (projMk_eq_iff hy hy').1 (congr_arg Prod.snd h1) with ⟨cy, hcy, rfl⟩
        refine ⟨by rw [c5_dvS]; exact smul_ne_zero (mul_ne_zero hcx hcy) hd', ?_⟩
        convert h2 using 1
        exact (projMk_eq_iff _ _).2 ⟨cx * cy, mul_ne_zero hcx hcy, c5_dvS _ _ _ _⟩
      rw [heq, isOpen_iff_mem_nhds]; rintro ab ⟨hd, habU⟩
      have hdv : Continuous (fun t : {x : Fin 3 → ℂ // x ≠ 0} × {y : Fin 3 → ℂ // y ≠ 0} =>
          c5_dv t.1.1 t.2.1) := by
        have cx : ∀ i, Continuous (fun t : {x : Fin 3 → ℂ // x ≠ 0} × {y : Fin 3 → ℂ // y ≠ 0} =>
            t.1.1 i) := fun i => (continuous_apply i).comp
              (continuous_subtype_val.comp continuous_fst)
        have cy : ∀ i, Continuous (fun t : {x : Fin 3 → ℂ // x ≠ 0} × {y : Fin 3 → ℂ // y ≠ 0} =>
            t.2.1 i) := fun i => (continuous_apply i).comp
              (continuous_subtype_val.comp continuous_snd)
        refine continuous_pi fun k => ?_
        fin_cases k
        · exact (cx 0).mul (cy 2)
        · exact ((continuous_const.mul (cx 2)).mul (cy 2)).add ((cx 1).mul (cy 1))
        · exact (cx 0).mul (cy 1)
        · exact (cx 1).mul (cy 2)
      let D : Set ({x : Fin 3 → ℂ // x ≠ 0} × {y : Fin 3 → ℂ // y ≠ 0}) :=
        {t | c5_dv t.1.1 t.2.1 ≠ 0}
      have hDo : IsOpen D := isOpen_ne.preimage hdv
      let mf : D → ComplexProj 4 := fun t => projMk (c5_dv t.1.1.1 t.1.2.1) t.2
      have hm : Continuous mf :=
        continuous_quot_mk.comp (Continuous.subtype_mk (hdv.comp continuous_subtype_val) _)
      rcases isOpen_induced_iff.1 (hU.preimage hm) with ⟨V₀, hV₀, hV₀eq⟩
      have habV : ab ∈ D ∩ V₀ := ⟨hd, by
        have : (⟨ab, hd⟩ : D) ∈ Subtype.val ⁻¹' V₀ := by rw [hV₀eq]; exact habU
        exact this⟩
      filter_upwards [(hDo.inter hV₀).mem_nhds habV] with t ⟨hd', htV⟩
      have : (⟨t, hd'⟩ : D) ∈ mf ⁻¹' U := by rw [← hV₀eq]; exact htV
      exact ⟨hd', this⟩
    refine ⟨W, hWo, ⟨x₀, y₀, hx₀, hy₀, hθ_ne hx₀ hy₀ (hpe ▸ hp), hpe, ?_⟩, ?_⟩
    · rwa [hpe, hθ_mk hx₀ hy₀] at hpU
    · rintro _ ⟨⟨x, y, hx, hy, hd, rfl, hU'⟩, _⟩; change θ _ ∈ U; rwa [hθ_mk hx hy hd]
  have hθ_inj : Set.InjOn θ C := fun p₁ hp₁ p₂ hp₂ heq => by
    rcases exists_rep p₁.1 with ⟨x₁, hx₁, hpx₁⟩; rcases exists_rep p₁.2 with ⟨y₁, hy₁, hpy₁⟩
    rcases exists_rep p₂.1 with ⟨x₂, hx₂, hpx₂⟩; rcases exists_rep p₂.2 with ⟨y₂, hy₂, hpy₂⟩
    have hp1e : p₁ = (projMk x₁ hx₁, projMk y₁ hy₁) := Prod.ext hpx₁.symm hpy₁.symm
    have hp2e : p₂ = (projMk x₂ hx₂, projMk y₂ hy₂) := Prod.ext hpx₂.symm hpy₂.symm
    have hi1 : x₁ 0 * y₁ 0 + x₁ 1 * y₁ 1 + x₁ 2 * y₁ 2 = 0 := by
      simpa [Fin.sum_univ_three] using hC.inc (hp1e ▸ hp₁)
    have hi2 : x₂ 0 * y₂ 0 + x₂ 1 * y₂ 1 + x₂ 2 * y₂ 2 = 0 := by
      simpa [Fin.sum_univ_three] using hC.inc (hp2e ▸ hp₂)
    rw [hp1e, hp2e, hθ_mk hx₁ hy₁ (hθ_ne hx₁ hy₁ (hp1e ▸ hp₁)),
      hθ_mk hx₂ hy₂ (hθ_ne hx₂ hy₂ (hp2e ▸ hp₂))] at heq
    rcases (projMk_eq_iff _ _).1 heq with ⟨c, hc, hce⟩
    have e0 : x₁ 0 * y₁ 2 = c * (x₂ 0 * y₂ 2) := congr_fun hce 0
    have e1 : 2 * x₁ 2 * y₁ 2 + x₁ 1 * y₁ 1 = c * (2 * x₂ 2 * y₂ 2 + x₂ 1 * y₂ 1) := congr_fun hce 1
    have e2 : x₁ 0 * y₁ 1 = c * (x₂ 0 * y₂ 1) := congr_fun hce 2
    have e3 : x₁ 1 * y₁ 2 = c * (x₂ 1 * y₂ 2) := congr_fun hce 3
    by_cases hz0 : x₁ 0 * y₁ 2 ≠ 0
    · have ha1 : x₁ 0 ≠ 0 := left_ne_zero_of_mul hz0
      have hb1 : y₁ 2 ≠ 0 := right_ne_zero_of_mul hz0
      have hz0' : x₂ 0 * y₂ 2 ≠ 0 := right_ne_zero_of_mul (e0 ▸ hz0)
      have ha2 : x₂ 0 ≠ 0 := left_ne_zero_of_mul hz0'
      have hb2 : y₂ 2 ≠ 0 := right_ne_zero_of_mul hz0'
      have hq1 : x₁ 1 / x₁ 0 = x₂ 1 / x₂ 0 := by
        rw [div_eq_div_iff ha1 ha2]; exact mul_right_cancel₀ (mul_ne_zero hb1 hb2)
          (by linear_combination x₂ 0 * y₂ 2 * e3 - x₂ 1 * y₂ 2 * e0)
      have hr1 : y₁ 1 / y₁ 2 = y₂ 1 / y₂ 2 := by
        rw [div_eq_div_iff hb1 hb2]; exact mul_right_cancel₀ (mul_ne_zero ha1 ha2)
          (by linear_combination x₂ 0 * y₂ 2 * e2 - x₂ 0 * y₂ 1 * e0)
      have hmid : (2 * x₁ 2 * y₁ 2 + x₁ 1 * y₁ 1) / (x₁ 0 * y₁ 2) =
          (2 * x₂ 2 * y₂ 2 + x₂ 1 * y₂ 1) / (x₂ 0 * y₂ 2) := by
        rw [e1, e0, mul_div_mul_left _ _ hc]
      have hsp : ∀ {x y : Fin 3 → ℂ}, x 0 ≠ 0 → y 2 ≠ 0 →
          (2 * x 2 * y 2 + x 1 * y 1) / (x 0 * y 2) =
            2 * (x 2 / x 0) + (x 1 / x 0) * (y 1 / y 2) := fun hx' hy' => by
        rw [div_mul_div_comm, add_div]; congr 1; rw [mul_div_mul_right _ _ hy', mul_div_assoc]
      have hq2 : x₁ 2 / x₁ 0 = x₂ 2 / x₂ 0 := by
        rw [hsp ha1 hb1, hsp ha2 hb2, hq1, hr1] at hmid; linear_combination hmid / 2
      have hr0 : y₁ 0 / y₁ 2 = y₂ 0 / y₂ 2 := by
        have h1 : y₁ 0 / y₁ 2 = -((x₁ 1 / x₁ 0) * (y₁ 1 / y₁ 2) + x₁ 2 / x₁ 0) := by
          rw [div_mul_div_comm, div_eq_iff hb1]; apply mul_left_cancel₀ ha1
          calc x₁ 0 * y₁ 0 = -(x₁ 1 * y₁ 1 + x₁ 2 * y₁ 2) := by linear_combination hi1
            _ = x₁ 0 * (-((x₁ 1 * y₁ 1) / (x₁ 0 * y₁ 2) + x₁ 2 / x₁ 0) * y₁ 2) := by
                rw [neg_mul, add_mul, mul_neg, mul_add,
                  show x₁ 0 * (x₁ 1 * y₁ 1 / (x₁ 0 * y₁ 2) * y₁ 2) =
                    x₁ 1 * y₁ 1 / (x₁ 0 * y₁ 2) * (x₁ 0 * y₁ 2) by ring,
                  div_mul_cancel₀ _ hz0,
                  show x₁ 0 * (x₁ 2 / x₁ 0 * y₁ 2) = x₁ 2 / x₁ 0 * x₁ 0 * y₁ 2 by ring,
                  div_mul_cancel₀ _ ha1]
        have h2 : y₂ 0 / y₂ 2 = -((x₂ 1 / x₂ 0) * (y₂ 1 / y₂ 2) + x₂ 2 / x₂ 0) := by
          rw [div_mul_div_comm, div_eq_iff hb2]; apply mul_left_cancel₀ ha2
          calc x₂ 0 * y₂ 0 = -(x₂ 1 * y₂ 1 + x₂ 2 * y₂ 2) := by linear_combination hi2
            _ = x₂ 0 * (-((x₂ 1 * y₂ 1) / (x₂ 0 * y₂ 2) + x₂ 2 / x₂ 0) * y₂ 2) := by
                rw [neg_mul, add_mul, mul_neg, mul_add,
                  show x₂ 0 * (x₂ 1 * y₂ 1 / (x₂ 0 * y₂ 2) * y₂ 2) =
                    x₂ 1 * y₂ 1 / (x₂ 0 * y₂ 2) * (x₂ 0 * y₂ 2) by ring,
                  div_mul_cancel₀ _ hz0',
                  show x₂ 0 * (x₂ 2 / x₂ 0 * y₂ 2) = x₂ 2 / x₂ 0 * x₂ 0 * y₂ 2 by ring,
                  div_mul_cancel₀ _ ha2]
        rw [h1, h2, hq1, hr1, hq2]
      rw [hp1e, hp2e]
      refine Prod.ext ((projMk_eq_iff _ _).2 ⟨x₁ 0 / x₂ 0, div_ne_zero ha1 ha2, funext fun i => ?_⟩)
        ((projMk_eq_iff _ _).2 ⟨y₁ 2 / y₂ 2, div_ne_zero hb1 hb2, funext fun i => ?_⟩)
      · simp only [Pi.smul_apply, smul_eq_mul]
        fin_cases i
        · exact (div_mul_cancel₀ _ ha2).symm
        · change x₁ 1 = x₁ 0 / x₂ 0 * x₂ 1; rw [div_mul_eq_mul_div, eq_div_iff ha2]
          linear_combination (div_eq_div_iff ha1 ha2).1 hq1
        · change x₁ 2 = x₁ 0 / x₂ 0 * x₂ 2; rw [div_mul_eq_mul_div, eq_div_iff ha2]
          linear_combination (div_eq_div_iff ha1 ha2).1 hq2
      · simp only [Pi.smul_apply, smul_eq_mul]
        fin_cases i
        · change y₁ 0 = y₁ 2 / y₂ 2 * y₂ 0; rw [div_mul_eq_mul_div, eq_div_iff hb2]
          linear_combination (div_eq_div_iff hb1 hb2).1 hr0
        · change y₁ 1 = y₁ 2 / y₂ 2 * y₂ 1; rw [div_mul_eq_mul_div, eq_div_iff hb2]
          linear_combination (div_eq_div_iff hb1 hb2).1 hr1
        · exact (div_mul_cancel₀ _ hb2).symm
    · have hz00 : x₁ 0 * y₁ 2 = 0 := Classical.not_not.1 hz0
      have hz00' : x₂ 0 * y₂ 2 = 0 := (mul_eq_zero.1 (e0.symm.trans hz00)).resolve_left hc
      have hcase2 : ∀ {x y : Fin 3 → ℂ}, x ≠ 0 → y ≠ 0 → (x 0 ≠ 0 ∨ y 2 ≠ 0) →
          x 0 * y 0 + x 1 * y 1 + x 2 * y 2 = 0 → x 0 * y 2 = 0 →
          (x 0 * y 1 = 0 ↔ x 0 = 0) := fun {x y} _ hy' hor hi hz => by
        refine ⟨fun h2 => Classical.not_not.1 fun hx0 => ?_, fun h0 => by simp [h0]⟩
        have hy2 : y 2 = 0 := (mul_eq_zero.1 hz).resolve_left hx0
        have hy1 : y 1 = 0 := (mul_eq_zero.1 h2).resolve_left hx0
        have hy0 : y 0 = 0 := (mul_eq_zero.1 (by
          linear_combination hi - x 1 * hy1 - x 2 * hy2)).resolve_left hx0
        exact hy' (funext fun i => by fin_cases i <;> assumption)
      have hc1 := hcase2 hx₁ hy₁ (hD.avoid_02 _ _ hx₁ hy₁ (hp1e ▸ hp₁)) hi1 hz00
      have hc2 := hcase2 hx₂ hy₂ (hD.avoid_02 _ _ hx₂ hy₂ (hp2e ▸ hp₂)) hi2 hz00'
      by_cases hz2 : x₁ 0 * y₁ 1 = 0
      · have hx10 : x₁ 0 = 0 := hc1.1 hz2
        have hx20 : x₂ 0 = 0 := hc2.1 ((mul_eq_zero.1 (e2.symm.trans hz2)).resolve_left hc)
        have hy12 : y₁ 2 ≠ 0 := (hD.avoid_02 _ _ hx₁ hy₁ (hp1e ▸ hp₁)).resolve_left (not_not.2 hx10)
        have hy22 : y₂ 2 ≠ 0 := (hD.avoid_02 _ _ hx₂ hy₂ (hp2e ▸ hp₂)).resolve_left (not_not.2 hx20)
        have he1' : x₁ 2 * y₁ 2 = c * (x₂ 2 * y₂ 2) := by
          linear_combination e1 - hi1 + c * hi2 + hx10 * y₁ 0 - c * hx20 * y₂ 0
        refine hD.inj0 p₁ hp₁ p₂ hp₂ ?_ fun v hv hve => by
          rcases (projMk_eq_iff hv hx₁).1 (hve.trans hpx₁.symm) with ⟨t, -, rfl⟩
          simp [Fin.sum_univ_three, hx10]
        rw [← hpx₁, ← hpx₂]
        exact (projMk_eq_iff hx₁ hx₂).2 ⟨c * y₂ 2 / y₁ 2,
          div_ne_zero (mul_ne_zero hc hy22) hy12, funext fun i => by
            simp only [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div]; fin_cases i
            · simp [hx10, hx20]
            · change x₁ 1 = c * y₂ 2 * x₂ 1 / y₁ 2; rw [eq_div_iff hy12]; linear_combination e3
            · change x₁ 2 = c * y₂ 2 * x₂ 2 / y₁ 2; rw [eq_div_iff hy12]; linear_combination he1'⟩
      · have hy12 : y₁ 2 = 0 := (mul_eq_zero.1 hz00).resolve_left (mt hc1.2 hz2)
        have hy22 : y₂ 2 = 0 := (mul_eq_zero.1 hz00').resolve_left
          (mt hc2.2 fun h => hz2 (by rw [e2, h, mul_zero]))
        have hx10 : x₁ 0 ≠ 0 := mt hc1.2 hz2
        have hx20 : x₂ 0 ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul (e2 ▸ hz2))
        have he1' : x₁ 0 * y₁ 0 = c * (x₂ 0 * y₂ 0) := by
          linear_combination -e1 + hi1 - c * hi2 + x₁ 2 * hy12 - c * x₂ 2 * hy22
        refine hD.inj2 p₁ hp₁ p₂ hp₂ ?_ fun v hv hve => by
          rcases (projMk_eq_iff hv hy₁).1 (hve.trans hpy₁.symm) with ⟨t, -, rfl⟩
          simp [Fin.sum_univ_three, hy12]
        rw [← hpy₁, ← hpy₂]
        exact (projMk_eq_iff hy₁ hy₂).2 ⟨c * x₂ 0 / x₁ 0,
          div_ne_zero (mul_ne_zero hc hx20) hx10, funext fun i => by
            simp only [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div]; fin_cases i
            · change y₁ 0 = c * x₂ 0 * y₂ 0 / x₁ 0; rw [eq_div_iff hx10]; linear_combination he1'
            · change y₁ 1 = c * x₂ 0 * y₂ 1 / x₁ 0; rw [eq_div_iff hx10]; linear_combination e2
            · simp [hy12, hy22]⟩
  let Γ : Set (ComplexProj 4) := θ '' C
  have hθ_open : ∀ U : Set FlagPt, IsOpen U → ∃ U' : Set (ComplexProj 4),
      IsOpen U' ∧ θ '' (C ∩ U) = Γ ∩ U' := fun U hU => by
    have hK : IsCompact (θ '' (C ∩ Uᶜ)) :=
      ((isFlagAlg_isCompact hC.alg).inter_right hU.isClosed_compl).image_of_continuousOn
        (hθ_cont.mono Set.inter_subset_left)
    refine ⟨(θ '' (C ∩ Uᶜ))ᶜ, hK.isClosed.isOpen_compl, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨p, ⟨hpC, hpU⟩, rfl⟩
      exact ⟨⟨p, hpC, rfl⟩, fun ⟨p', ⟨hp'C, hp'n⟩, he⟩ => hp'n (hθ_inj hp'C hpC he ▸ hpU)⟩
    · rintro _ ⟨⟨p, hpC, rfl⟩, hnot⟩
      exact ⟨p, ⟨hpC, Classical.not_not.1 fun hn => hnot ⟨p, ⟨hpC, hn⟩, rfl⟩⟩, rfl⟩
  have hΓ_alg : IsProjectiveAlgebraic Γ := by
    rcases hC.alg with ⟨S, hS, hCeq⟩
    let w7 : Bool → Fin 7 → ℕ := fun b k =>
      if b then (if k.1 < 4 then 1 else 0) else (if k.1 < 4 then 0 else 1)
    let sub7 : Fin 6 → MvPolynomial (Fin 7 ⊕ Fin 3) ℂ := fun k =>
      if h : k.1 < 3 then MvPolynomial.X (Sum.inl ⟨k.1 + 4, by omega⟩)
      else MvPolynomial.X (Sum.inr ⟨k.1 - 3, by omega⟩)
    let xP : Fin 3 → MvPolynomial (Fin 7 ⊕ Fin 3) ℂ := fun i =>
      MvPolynomial.X (Sum.inl ⟨i.1 + 4, by omega⟩)
    let yP : Fin 3 → MvPolynomial (Fin 7 ⊕ Fin 3) ℂ := fun i => MvPolynomial.X (Sum.inr i)
    let zP : Fin 4 → MvPolynomial (Fin 7 ⊕ Fin 3) ℂ := fun a =>
      MvPolynomial.X (Sum.inl ⟨a.1, by omega⟩)
    let dP : Fin 4 → MvPolynomial (Fin 7 ⊕ Fin 3) ℂ :=
      ![xP 0 * yP 2, MvPolynomial.C 2 * xP 2 * yP 2 + xP 1 * yP 1, xP 0 * yP 1, xP 1 * yP 2]
    let wed : Fin 4 × Fin 4 → MvPolynomial (Fin 7 ⊕ Fin 3) ℂ := fun ab =>
      zP ab.1 * dP ab.2 - zP ab.2 * dP ab.1
    let S₁ : Set (MvPolynomial (Fin 7 ⊕ Fin 3) ℂ) := (aeval sub7 '' S) ∪ Set.range wed
    let pk7 : (Fin 4 → ℂ) → (Fin 3 → ℂ) → Fin 7 → ℂ := fun z x k =>
      if h : k.1 < 4 then z ⟨k.1, h⟩ else x ⟨k.1 - 4, by omega⟩
    have hev7 : ∀ (P : MvPolynomial (Fin 6) ℂ) z x y, eval (Sum.elim (pk7 z x) y) (aeval sub7 P) =
          eval (pairVec x y) P := fun P z x y => by
      rw [eval_aeval_poly]; refine congr_arg (eval · P) (funext fun k => ?_)
      by_cases hk : k.1 < 3
      · have h4 : ¬ (k.1 + 4 < 4) := by omega
        simp [sub7, hk, pk7, h4, pairVec]
      · simp [sub7, hk, pairVec]
    have hdPe : ∀ a z x y, eval (Sum.elim (pk7 z x) y) (dP a) = c5_dv x y a := fun a z x y => by
        fin_cases a <;> simp [dP, xP, yP, pk7, c5_dv]
    have hdPw : ∀ a : Fin 4, IsWeightedHomogeneous (Sum.elim (w7 true) 0) (dP a) 0 ∧
        IsWeightedHomogeneous (Sum.elim (w7 false) 0) (dP a) 1 ∧
        IsWeightedHomogeneous (Sum.elim (0 : Fin 7 → ℕ) 1) (dP a) 1 := fun a => by
      have hx_wh : ∀ (i : Fin 3) (t : Bool),
          IsWeightedHomogeneous (Sum.elim (w7 t) (0 : Fin 3 → ℕ)) (xP i)
            (if t then 0 else 1) := fun i t => by
        have h4 : ¬ (i.1 + 4 < 4) := by omega
        cases t <;> exact isWh_X _ _ (by simp [w7, h4])
      have hy_wh : ∀ (i : Fin 3) (t : Bool),
          IsWeightedHomogeneous (Sum.elim (w7 t) (0 : Fin 3 → ℕ)) (yP i) 0 :=
        fun i t => isWh_X _ _ (by simp)
      have hxy0 : ∀ i : Fin 3, IsWeightedHomogeneous (Sum.elim (0 : Fin 7 → ℕ) 1) (xP i) 0 ∧
          IsWeightedHomogeneous (Sum.elim (0 : Fin 7 → ℕ) 1) (yP i) 1 := fun i =>
        ⟨isWh_X _ _ (by simp), isWh_X _ _ (by simp)⟩
      have hmul2 : ∀ c : ℂ, ∀ {w : Fin 7 ⊕ Fin 3 → ℕ} {P : MvPolynomial _ ℂ} {n},
          IsWeightedHomogeneous w P n →
          IsWeightedHomogeneous w (MvPolynomial.C c * P) n :=
        fun c {_ _ _} h => by
          simpa only [zero_add] using (isWeightedHomogeneous_C _ c).mul h
      fin_cases a <;> refine ⟨?_, ?_, ?_⟩
      · exact (hx_wh 0 true).mul (hy_wh 2 true)
      · exact (hx_wh 0 false).mul (hy_wh 2 false)
      · exact (hxy0 0).1.mul (hxy0 2).2
      · dsimp only [dP, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [mul_assoc]
        exact (hmul2 2 ((hx_wh 2 true).mul (hy_wh 2 true))).add ((hx_wh 1 true).mul (hy_wh 1 true))
      · dsimp only [dP, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [mul_assoc]
        exact (hmul2 2 ((hx_wh 2 false).mul (hy_wh 2 false))).add
          ((hx_wh 1 false).mul (hy_wh 1 false))
      · dsimp only [dP, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [mul_assoc]
        exact (hmul2 2 ((hxy0 2).1.mul (hxy0 2).2)).add ((hxy0 1).1.mul (hxy0 1).2)
      · exact (hx_wh 0 true).mul (hy_wh 1 true)
      · exact (hx_wh 0 false).mul (hy_wh 1 false)
      · exact (hxy0 0).1.mul (hxy0 1).2
      · exact (hx_wh 1 true).mul (hy_wh 2 true)
      · exact (hx_wh 1 false).mul (hy_wh 2 false)
      · exact (hxy0 1).1.mul (hxy0 2).2
    rcases multihomog_proj_elim w7 S₁ (by
      rintro Q (⟨P, hPS, rfl⟩ | ⟨⟨a₁, a₂⟩, rfl⟩)
      · rcases hS P hPS with ⟨deg, hP⟩
        refine ⟨⟨fun t => if t then 0 else deg true, fun t => ?_⟩, deg false, ?_⟩
        · cases t
          · simpa using isWeightedHomog_aeval (c := 1) (hP true) sub7 fun k => by
              by_cases hk : k.1 < 3
              · have h4 : ¬ (k.1 + 4 < 4) := by omega
                simp only [sub7, hk, ↓reduceDIte]; exact isWh_X _ _ (by simp [w7, h4, flagW, hk])
              · simp only [sub7, hk, ↓reduceDIte]; exact isWh_X _ _ (by simp [flagW, hk])
          · simpa using isWeightedHomog_aeval (c := 0) (hP true) sub7 fun k => by
              by_cases hk : k.1 < 3
              · have h4 : ¬ (k.1 + 4 < 4) := by omega
                simp only [sub7, hk, ↓reduceDIte]; exact isWh_X _ _ (by simp [w7, h4])
              · simp only [sub7, hk, ↓reduceDIte]; exact isWh_X _ _ (by simp)
        · simpa using isWeightedHomog_aeval (c := 1) (hP false) sub7 fun k => by
            by_cases hk : k.1 < 3 <;>
              (simp only [sub7, hk, ↓reduceDIte]; exact isWh_X _ _ (by simp [flagW, hk]))
      · have hz_wh : ∀ a : Fin 4, IsWeightedHomogeneous (Sum.elim (w7 true) 0) (zP a) 1 ∧
            IsWeightedHomogeneous (Sum.elim (w7 false) 0) (zP a) 0 ∧
            IsWeightedHomogeneous (Sum.elim (0 : Fin 7 → ℕ) 1) (zP a) 0 := fun a =>
          ⟨isWh_X _ _ (by simp [w7]), isWh_X _ _ (by simp [w7]), isWh_X _ _ (by simp)⟩
        refine ⟨⟨fun _ => 1, fun t => by
          cases t
          · exact ((hz_wh a₁).2.1.mul (hdPw a₂).2.1).sub ((hz_wh a₂).2.1.mul (hdPw a₁).2.1)
          · exact ((hz_wh a₁).1.mul (hdPw a₂).1).sub ((hz_wh a₂).1.mul (hdPw a₁).1)⟩,
          1, ((hz_wh a₁).2.2.mul (hdPw a₂).2.2).sub ((hz_wh a₂).2.2.mul (hdPw a₁).2.2)⟩)
      with ⟨T₁, hT₁, hT₁eq⟩
    let e7 : Fin 7 → MvPolynomial (Fin 4 ⊕ Fin 3) ℂ := fun k =>
      MvPolynomial.X (if h : k.1 < 4 then Sum.inl ⟨k.1, h⟩ else Sum.inr ⟨k.1 - 4, by omega⟩)
    have he7e : ∀ (Q : MvPolynomial (Fin 7) ℂ) z x, eval (Sum.elim z x) (aeval e7 Q) =
          eval (pk7 z x) Q := fun Q z x => by
      rw [eval_aeval_poly]; refine congr_arg (eval · Q) (funext fun k => ?_)
      by_cases hk : k.1 < 4 <;> simp [e7, hk, pk7]
    rcases multihomog_proj_elim (fun _ : Unit => (1 : Fin 4 → ℕ)) (aeval e7 '' T₁) (by
      rintro _ ⟨Q, hQT, rfl⟩; rcases hT₁ Q hQT with ⟨deg, hQ⟩
      refine ⟨⟨fun _ => deg true, fun _ => ?_⟩, deg false, ?_⟩
      · simpa using isWeightedHomog_aeval (c := 1) (hQ true) e7 fun k => by
          by_cases hk : k.1 < 4 <;>
            exact isWh_X _ _ (by simp [hk, w7])
      · simpa using isWeightedHomog_aeval (c := 1) (hQ false) e7 fun k => by
          by_cases hk : k.1 < 4 <;>
            exact isWh_X _ _ (by simp [hk, w7]))
      with ⟨T₂, hT₂, hT₂eq⟩
    have hT₂h : ∀ R ∈ T₂, ∃ d : ℕ, R.IsHomogeneous d := fun R hR => by
      rcases hT₂ R hR with ⟨deg, hdeg⟩
      refine ⟨deg (), fun μ hμ => ?_⟩
      simpa [Finsupp.weight_apply, Finsupp.degree_eq_weight_one] using hdeg () hμ
    refine ⟨T₂, hT₂h, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨p, hpC, rfl⟩ z hz hze R hRT
      rcases exists_rep p.1 with ⟨x, hx, hpx⟩; rcases exists_rep p.2 with ⟨y, hy, hpy⟩
      have hpe : p = (projMk x hx, projMk y hy) := Prod.ext hpx.symm hpy.symm
      rw [hpe, hθ_mk hx hy (hθ_ne hx hy (hpe ▸ hpC))] at hze
      rcases (projMk_eq_iff hz _).1 hze with ⟨c, -, rfl⟩; refine (hT₂eq _).1 ⟨x, hx, ?_⟩ R hRT
      rintro _ ⟨Q, hQT, rfl⟩; rw [he7e]; refine (hT₁eq _).1 ⟨y, hy, ?_⟩ Q hQT
      rintro _ (⟨P, hPS, rfl⟩ | ⟨⟨a₁, a₂⟩, rfl⟩)
      · rw [hev7]; have hp' := hpe ▸ hpC; rw [hCeq] at hp'; exact hp' x y hx hy rfl P hPS
      · simp only [wed, map_sub, map_mul, hdPe, zP, eval_X, Sum.elim_inl]
        simp only [pk7, Fin.is_lt, ↓reduceDIte, Fin.eta, Pi.smul_apply, smul_eq_mul]; ring
    · intro q hall
      rcases exists_rep q with ⟨z, hz, rfl⟩; rcases (hT₂eq z).2 (hall z hz rfl) with ⟨x, hx, hxT⟩
      rcases (hT₁eq (pk7 z x)).2 (fun Q hQT => by
        rw [← he7e]; exact hxT _ ⟨Q, hQT, rfl⟩) with ⟨y, hy, hyS⟩
      have hpC : (projMk x hx, projMk y hy) ∈ C := by
        rw [hCeq]; intro x' y' hx' hy' hpe P hPS
        rcases (projMk_eq_iff hx' hx).1 (congr_arg Prod.fst hpe).symm with ⟨cx, -, rfl⟩
        rcases (projMk_eq_iff hy' hy).1 (congr_arg Prod.snd hpe).symm with ⟨cy, -, rfl⟩
        rcases hS P hPS with ⟨deg, hP⟩
        rw [eval_smul_flagW hP, ← hev7 P z, hyS _ (Or.inl ⟨P, hPS, rfl⟩), mul_zero]
      refine ⟨(projMk x hx, projMk y hy), hpC, ?_⟩
      rw [hθ_mk hx hy (hθ_ne hx hy hpC)]
      refine (projMk_eq_iff_wedge _ hz).2 fun a₁ a₂ => ?_
      have this := hyS _ (Or.inr ⟨(a₁, a₂), rfl⟩)
      simp only [wed, map_sub, map_mul, hdPe, zP, eval_X, Sum.elim_inl, pk7,
        Fin.is_lt, dif_pos, Fin.eta, sub_eq_zero] at this
      linear_combination -this
  have hγB : ∀ p ∈ C, ∀ V X Y, FlagChart C p V X Y →
      let γ : ℂ → Fin 4 → ℂ := fun z => c5_dv (X z) (Y z)
      IsHolomorphicCurveChart Γ (θ p) V γ ∧
      (∀ z ∈ V, standardContactForm (γ z) (deriv γ z) = 0) := by
    intro p hp V X Y hc γ
    have hdγ : ∀ z ∈ V, HasDerivAt γ ![X z 0 * deriv Y z 2 + deriv X z 0 * Y z 2,
          2 * (X z 2 * deriv Y z 2 + deriv X z 2 * Y z 2) +
            (X z 1 * deriv Y z 1 + deriv X z 1 * Y z 1),
          X z 0 * deriv Y z 1 + deriv X z 0 * Y z 1,
          X z 1 * deriv Y z 2 + deriv X z 1 * Y z 2] z := fun z hz => by
      have dx := fun i => hasDerivAt_coord (hc.hdX.differentiableAt (hc.hV.mem_nhds hz)) i
      have dy := fun i => hasDerivAt_coord (hc.hdY.differentiableAt (hc.hV.mem_nhds hz)) i
      have hmul : ∀ {f g : ℂ → ℂ} {a₀ b₀ : ℂ}, HasDerivAt f a₀ z → HasDerivAt g b₀ z →
          HasDerivAt (fun w => f w * g w) (f z * b₀ + a₀ * g z) z := fun hf hg => by
        simpa only [add_comm] using hf.fun_mul hg
      refine c5_hdPi fun k => ?_; fin_cases k <;>
        dsimp only [γ, c5_dv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · exact hmul (dx 0) (dy 2)
      · have h2 := ((hmul (dx 2) (dy 2)).const_mul (2 : ℂ)).fun_add (hmul (dx 1) (dy 1))
        have hf : (fun w => 2 * (X w 2 * Y w 2) + X w 1 * Y w 1) =
            fun w => 2 * X w 2 * Y w 2 + X w 1 * Y w 1 := funext fun _ => by ring
        rw [hf] at h2; exact h2
      · exact hmul (dx 0) (dy 1)
      · exact hmul (dx 1) (dy 2)
    have hγne : ∀ z ∈ V, γ z ≠ 0 := fun z hz => hθ_ne (hc.hX z hz) (hc.hY z hz) (hc.mapsTo hz)
    have hleg : ∀ z ∈ V, standardContactForm (γ z) (deriv γ z) = 0 := fun z hz => by
      rw [(hdγ z hz).deriv]; dsimp only [γ]; rw [c5_dvC, hc.hleg z hz, hc.hinc z hz]; ring
    have himm : ∀ z ∈ V, ¬ ∃ c : ℂ, deriv γ z = c • γ z := fun z hz ⟨c, hce⟩ => by
      rw [(hdγ z hz).deriv] at hce
      have e0 : X z 0 * deriv Y z 2 + deriv X z 0 * Y z 2 = c * (X z 0 * Y z 2) := congr_fun hce 0
      have e1 : 2 * (X z 2 * deriv Y z 2 + deriv X z 2 * Y z 2) +
          (X z 1 * deriv Y z 1 + deriv X z 1 * Y z 1) =
          c * (2 * X z 2 * Y z 2 + X z 1 * Y z 1) := congr_fun hce 1
      have e2 : X z 0 * deriv Y z 1 + deriv X z 0 * Y z 1 = c * (X z 0 * Y z 1) := congr_fun hce 2
      have e3 : X z 1 * deriv Y z 2 + deriv X z 1 * Y z 2 = c * (X z 1 * Y z 2) := congr_fun hce 3
      have hdsh : ∀ (G : ℂ → Fin 3 → ℂ), DifferentiableOn ℂ G V →
          deriv (fun w => G (z + w)) 0 = deriv G z := fun G hG => by
        have ha : HasDerivAt (fun w : ℂ => z + w) 1 0 := by
          simpa using (hasDerivAt_id 0).const_add z
        have hg : HasDerivAt G (deriv G z) (z + 0) := by
          simpa only [add_zero] using (hG.differentiableAt (hc.hV.mem_nhds hz)).hasDerivAt
        simpa only [Function.comp_def, one_smul] using (hg.scomp (0 : ℂ) ha).deriv
      by_cases hx0 : X z 0 = 0
      · have hy2 : Y z 2 ≠ 0 :=
          (hD.avoid_02 _ _ (hc.hX z hz) (hc.hY z hz) (hc.mapsTo hz)).resolve_left (not_not.2 hx0)
        have hdx0 : deriv X z 0 ≠ 0 := by
          rw [← hdsh X hc.hdX]
          exact hD.trans0 _ (hc.mapsTo hz) _ _ _ (hc.shift hz) (by simpa using hx0)
        exact mul_ne_zero hdx0 hy2 (by linear_combination e0 - hx0 * deriv Y z 2 + c * hx0 * Y z 2)
      · by_cases hy2 : Y z 2 = 0
        · have hdy2 : deriv Y z 2 ≠ 0 := by
            rw [← hdsh Y hc.hdY]
            exact hD.trans2 _ (hc.mapsTo hz) _ _ _ (hc.shift hz) (by simpa using hy2)
          exact mul_ne_zero hx0 hdy2 (by
            linear_combination e0 - deriv X z 0 * hy2 + c * X z 0 * hy2)
        · let cx := deriv X z 0 / X z 0; let cy := deriv Y z 2 / Y z 2
          have hcx : deriv X z 0 = cx * X z 0 := (div_mul_cancel₀ _ hx0).symm
          have hcy : deriv Y z 2 = cy * Y z 2 := (div_mul_cancel₀ _ hy2).symm
          have hc_sum : c = cx + cy := mul_right_cancel₀ (mul_ne_zero hx0 hy2)
            (by linear_combination -e0 + hcx * Y z 2 + X z 0 * hcy)
          have hdx1 : deriv X z 1 = cx * X z 1 := mul_right_cancel₀ hy2
            (by rw [hc_sum, hcy] at e3; linear_combination e3)
          have hdy1 : deriv Y z 1 = cy * Y z 1 := mul_right_cancel₀ hx0
            (by rw [hc_sum, hcx] at e2; linear_combination e2)
          have hdx2 : deriv X z 2 = cx * X z 2 := mul_right_cancel₀ (mul_ne_zero two_ne_zero hy2)
            (by rw [hc_sum, hcy, hdx1, hdy1] at e1; linear_combination e1)
          have hinc : X z 0 * Y z 0 + X z 1 * Y z 1 + X z 2 * Y z 2 = 0 := by
            simpa [Fin.sum_univ_three] using hc.hinc z hz
          have hlegY : X z 0 * deriv Y z 0 + X z 1 * deriv Y z 1 + X z 2 * deriv Y z 2 = 0 := by
            simpa [Fin.sum_univ_three] using hc.hlegY hz
          have hdy0 : deriv Y z 0 = cy * Y z 0 := mul_left_cancel₀ hx0
            (by rw [hdy1, hcy] at hlegY; linear_combination hlegY - cy * hinc)
          have hXpr : deriv X z = cx • X z := funext fun i => by
            fin_cases i <;> [exact hcx; exact hdx1; exact hdx2]
          have hYpr : deriv Y z = cy • Y z := funext fun i => by
            fin_cases i <;> [exact hdy0; exact hdy1; exact hcy]
          rcases hc.himm z hz with h | h <;> [exact h ⟨cx, hXpr⟩; exact h ⟨cy, hYpr⟩]
    have hop' : ∀ W, IsOpen W → W ⊆ V → ∃ U' : Set (ComplexProj 4), IsOpen U' ∧
        (fun z : V => projMk (γ z.1) (hγne z.1 z.2)) '' {z : V | z.1 ∈ W} = Γ ∩ U' := by
      intro W hW hWV; rcases hc.open_map W hW hWV with ⟨U, hU, hUeq⟩
      rcases hθ_open U hU with ⟨U', hU', hU'eq⟩
      refine ⟨U', hU', ?_⟩; rw [← hU'eq, ← hUeq]; ext r; constructor
      · rintro ⟨⟨z, hzV⟩, hzW, rfl⟩
        exact ⟨_, ⟨z, hzV, hzW, rfl⟩, hθ_mk (hc.hX z hzV) (hc.hY z hzV) (hγne z hzV)⟩
      · rintro ⟨_, ⟨z, hzV, hzW, rfl⟩, rfl⟩
        exact ⟨⟨z, hzV⟩, hzW, (hθ_mk (hc.hX z hzV) (hc.hY z hzV) (hγne z hzV)).symm⟩
    rcases hop' V hc.hV Set.Subset.rfl with ⟨U₀, hU₀, hU₀eq⟩
    refine ⟨⟨hc.hV, fun z hz => (hdγ z hz).differentiableAt.differentiableWithinAt,
      hc.h0, hγne, (hθ_mk _ _ _).symm.trans (congr_arg θ hc.hp), himm, U₀, hU₀, ?_, ?_,
      hop'⟩, hleg⟩
    · rintro ⟨z₁, hz₁⟩ - ⟨z₂, hz₂⟩ - he
      refine Subtype.ext (hc.injOn z₁ hz₁ z₂ hz₂ (hθ_inj (hc.mapsTo hz₁) (hc.mapsTo hz₂) ?_))
      rwa [hθ_mk _ _ (hγne z₁ hz₁), hθ_mk _ _ (hγne z₂ hz₂)]
    · rw [← hU₀eq]; ext r; simp
  have hΓS : IsSmoothComplexProjectiveCurve Γ :=
    ⟨hΓ_alg, hC.conn.image θ hθ_cont, (isFlagAlg_isCompact hC.alg).image_of_continuousOn hθ_cont, by
      rintro _ ⟨p, hp, rfl⟩; rcases hC.chart p hp with ⟨V, X, Y, hc⟩
      exact ⟨V, _, (hγB p hp V X Y hc).1⟩⟩
  have hΓL : IsLegendrianCurve Γ := ⟨hΓS, by
      rintro _ ⟨p, hp, rfl⟩ V' γ' hc'; rcases hC.chart p hp with ⟨V, X, Y, hc⟩
      rcases hγB p hp V X Y hc with ⟨hc₀, hleg₀⟩
      rcases isHolomorphicCurveChart_transition hc' hc₀ with
        ⟨Wt, τ, hγ', hγ₀, hWtV, hWt, h0t, hτd, hτ0, hτ', hmatch⟩
      rcases Function.ne_iff.1 (hγ₀ 0 hc.h0) with ⟨j, hj⟩
      have hτ := DifferentiableOn.analyticAt hτd (hWt.mem_nhds h0t)
      have hγ₀_an := DifferentiableOn.analyticAt hc₀.2.1 (hc.hV.mem_nhds hc.h0)
      have hγ'_an := DifferentiableOn.analyticAt hc'.2.1 (hc'.1.mem_nhds hc'.2.2.1)
      let sc : ℂ → ℂ := fun z => γ' z j / c5_dv (X (τ z)) (Y (τ z)) j
      have hden : AnalyticAt ℂ (fun z => c5_dv (X (τ z)) (Y (τ z)) j) 0 := (coord_an j).comp
          ((show AnalyticAt ℂ (fun w => c5_dv (X w) (Y w)) (τ 0) by rwa [hτ0]).comp hτ)
      have hsc : AnalyticAt ℂ sc 0 := ((coord_an j).comp hγ'_an).div hden (by rwa [hτ0])
      have hev : γ' =ᶠ[nhds 0] fun z => sc z • c5_dv (X (τ z)) (Y (τ z)) := by
        filter_upwards [hWt.mem_nhds h0t, hden.continuousAt.eventually_ne (by rwa [hτ0])]
          with z hz hjz
        rcases hmatch z hz with ⟨_, hpe⟩
        rcases (projMk_eq_iff _ _).1 hpe with ⟨c, -, hce⟩
        have : sc z = c := by simp [sc, hce, mul_div_cancel_right₀ _ hjz]
        rw [hce, this]
      have hd' : deriv γ' 0 = deriv sc 0 • c5_dv (X 0) (Y 0) +
          (sc 0 * deriv τ 0) • deriv (fun w => c5_dv (X w) (Y w)) 0 := by
        ext k
        have hevk : (fun z => γ' z k) =ᶠ[nhds 0] fun z => sc z * c5_dv (X (τ z)) (Y (τ z)) k := by
          filter_upwards [hev] with z hz; exact congr_fun hz k
        have hgk := hasDerivAt_coord hγ₀_an.differentiableAt k
        have hcomp : HasDerivAt (fun w => c5_dv (X (τ w)) (Y (τ w)) k)
            (deriv (fun w => c5_dv (X w) (Y w)) 0 k * deriv τ 0) 0 :=
          by simpa only [Function.comp_def] using
            (show HasDerivAt (fun w => c5_dv (X w) (Y w) k) _ (τ 0) by
              rwa [hτ0]).comp (0 : ℂ) hτ.differentiableAt.hasDerivAt
        rw [(hasDerivAt_coord hγ'_an.differentiableAt k).deriv.symm,
          Filter.EventuallyEq.deriv_eq hevk,
          (hsc.differentiableAt.hasDerivAt.fun_mul hcomp).deriv]
        simp only [hτ0, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hev0 : γ' 0 = sc 0 • c5_dv (X 0) (Y 0) := by simpa only [hτ0] using hev.self_of_nhds
      rw [hev0, hd']
      have hbl : ∀ (s a b : ℂ) (u v : Fin 4 → ℂ), standardContactForm (s • u) (a • u + b • v) =
            s * a * standardContactForm u u + s * b * standardContactForm u v := fun _ _ _ _ _ => by
        simp only [standardContactForm, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
      have hself : standardContactForm (c5_dv (X 0) (Y 0)) (c5_dv (X 0) (Y 0)) = 0 := by
        simp only [standardContactForm]; ring
      rw [hbl, hself, hleg₀ 0 hc.h0, mul_zero, mul_zero, add_zero]⟩
  have hΓG : HasCurveGenus Γ g := by
    let θi : ComplexProj 4 → FlagPt := fun r => Classical.epsilon fun p => p ∈ C ∧ θ p = r
    have hθi : ∀ p ∈ C, θi (θ p) = p := fun p hp =>
      have hs := Classical.epsilon_spec (p := fun q => q ∈ C ∧ θ q = θ p) ⟨p, hp, rfl⟩
      hθ_inj hs.1 hp hs.2
    rcases riemann_hurwitz_bihol (compactRSOfSmoothCurve hΓS) (flagRS hC.alg hC.conn hC.chart)
      θi θ (by rintro _ ⟨p, hp, rfl⟩; rwa [hθi p hp]) (fun p hp => ⟨p, hp, rfl⟩)
      (by rintro _ ⟨p, hp, rfl⟩; rw [hθi p hp]) hθi
      (by
        rintro _ ⟨p, hp, rfl⟩; rcases hC.chart p hp with ⟨V, X, Y, hc⟩
        rcases hγB p hp V X Y hc with ⟨hc₀, -⟩
        refine ⟨V, projChartMap V (fun w => c5_dv (X w) (Y w)) (θ p), V, _,
          ⟨⟨p, hp, rfl⟩, fun w => c5_dv (X w) (Y w), hc₀, hc₀.2.2.2.1,
            fun z hz => dif_pos ⟨hz, hc₀.2.2.2.1 z hz⟩⟩,
          by rw [hθi p hp]; exact ⟨X, Y, hc, rfl⟩, fun z hz => ⟨hz, ?_⟩⟩
        have h1 : projChartMap V (fun w => c5_dv (X w) (Y w)) (θ p) z = θ (flagChartMap p V X Y
          z) := by
          rw [flagChartMap_eq hc hz, hθ_mk]; exact dif_pos ⟨hz, hc₀.2.2.2.1 z hz⟩
        rw [h1, hθi _ (hc.rsChart.mapsTo z hz)]) hC.canon with ⟨η, F, hF, hdeg⟩
    exact hasCurveGenus_of_oneForm_deg hΓS η hF hdeg
  have hΓD : HasCurveDegree Γ (a + b) := by
    let a₀ : Fin 4 → ℂ := ![1, 0, 0, 0]
    have ha₀n : a₀ ≠ 0 := fun h => one_ne_zero (congr_fun h 0)
    have he0 : (![1, 0, 0] : Fin 3 → ℂ) ≠ 0 := fun h => one_ne_zero (congr_fun h 0)
    have he2 : (![0, 0, 1] : Fin 3 → ℂ) ≠ 0 := fun h => one_ne_zero (congr_fun h 2)
    rcases hC.transverse₁_card (hC.lin₁_nonvan_of_not_snd he0 (hD.not_snd0 he0) ha)
      (fun p hp V X Y hc h0 => by
        simpa [Fin.sum_univ_three] using hD.trans0 p hp V X Y hc
          (by simpa [Fin.sum_univ_three] using h0)) with ⟨A₀, hA₀, hA₀c⟩
    have hsnd2 : projMk ![0, 0, 1] he2 ∉ Prod.snd '' (Prod.swap '' C) := by
      rintro ⟨_, ⟨p, hp, rfl⟩, he⟩; exact hD.not_fst2 he2 ⟨p, hp, he⟩
    rcases hC.swap.transverse₁_card (hC.swap.lin₁_nonvan_of_not_snd he2 hsnd2 hb) (by
        rintro _ ⟨p, hp, rfl⟩ V Y X hc h0
        have hc' : FlagChart C p V X Y := by
          have he : Prod.swap '' (Prod.swap '' C) = C := by ext ⟨q₁, q₂⟩; simp [Prod.swap]
          convert hc.swap using 1; · exact he.symm
          · rfl
        simpa [Fin.sum_univ_three] using hD.trans2 p hp V X Y hc'
          (by simpa [Fin.sum_univ_three] using h0)) with ⟨B₂s, hB₂s, hB₂sc⟩
    let B₂ : Finset FlagPt := B₂s.image Prod.swap
    have hB₂c : B₂.card = b := by rw [Finset.card_image_of_injective _ Prod.swap_injective, hB₂sc]
    have hB₂ : (B₂ : Set FlagPt) = {p ∈ C | p.2 ∈ projLine ![0, 0, 1]} := by
      ext p; simp only [B₂, Finset.coe_image, Set.mem_image, hB₂s]
      exact ⟨by rintro ⟨_, ⟨⟨p', hp', rfl⟩, h⟩, rfl⟩; exact ⟨hp', h⟩,
        fun ⟨hp, h⟩ => ⟨p.swap, ⟨⟨p, hp, rfl⟩, h⟩, rfl⟩⟩
    have hdisj : Disjoint A₀ B₂ := Finset.disjoint_left.2 fun p hpA hpB => by
      rcases exists_rep p.1 with ⟨x, hx, hpx⟩; rcases exists_rep p.2 with ⟨y, hy, hpy⟩
      have hx0 : x 0 = 0 := by
        simpa [Fin.sum_univ_three] using (finset_mem_of_coe hA₀ hpA).2 x hx hpx
      have hy2 : y 2 = 0 := by
        simpa [Fin.sum_univ_three] using (finset_mem_of_coe hB₂ hpB).2 y hy hpy
      have hp' : (projMk x hx, projMk y hy) ∈ C := by
        rw [show (projMk x hx, projMk y hy) = p from Prod.ext hpx hpy]
        exact (finset_mem_of_coe hA₀ hpA).1
      rcases hD.avoid_02 x y hx hy hp' with h | h <;> contradiction
    let H₀ : Finset (ComplexProj 4) := (A₀ ∪ B₂).image θ
    have hH₀ : (H₀ : Set (ComplexProj 4)) = Γ ∩ projHyperplane a₀ := by
      ext r; simp only [H₀, Finset.coe_image, Finset.coe_union, hA₀, hB₂, Set.mem_image,
        Set.mem_union, Set.mem_inter_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨p, (⟨hp, h0⟩ | ⟨hp, h2⟩), rfl⟩
        · refine ⟨⟨p, hp, rfl⟩, fun v hv hve => ?_⟩
          rcases exists_rep p.1 with ⟨x, hx, hpx⟩; rcases exists_rep p.2 with ⟨y, hy, hpy⟩
          have hpe : p = (projMk x hx, projMk y hy) := Prod.ext hpx.symm hpy.symm
          rw [hpe, hθ_mk hx hy (hθ_ne hx hy (hpe ▸ hp))] at hve
          rcases (projMk_eq_iff hv _).1 hve with ⟨c, -, rfl⟩
          have hx0 : x 0 = 0 := by simpa [Fin.sum_univ_three] using h0 x hx hpx
          simp [a₀, c5_dv, Fin.sum_univ_four, hx0]
        · refine ⟨⟨p, hp, rfl⟩, fun v hv hve => ?_⟩
          rcases exists_rep p.1 with ⟨x, hx, hpx⟩; rcases exists_rep p.2 with ⟨y, hy, hpy⟩
          have hpe : p = (projMk x hx, projMk y hy) := Prod.ext hpx.symm hpy.symm
          rw [hpe, hθ_mk hx hy (hθ_ne hx hy (hpe ▸ hp))] at hve
          rcases (projMk_eq_iff hv _).1 hve with ⟨c, -, rfl⟩
          have hy2 : y 2 = 0 := by simpa [Fin.sum_univ_three] using h2 y hy hpy
          simp [a₀, c5_dv, Fin.sum_univ_four, hy2]
      · rintro ⟨⟨p, hp, rfl⟩, hhyp⟩
        refine ⟨p, ?_, rfl⟩
        rcases exists_rep p.1 with ⟨x, hx, hpx⟩; rcases exists_rep p.2 with ⟨y, hy, hpy⟩
        have hpe : p = (projMk x hx, projMk y hy) := Prod.ext hpx.symm hpy.symm
        have h0 : x 0 * y 2 = 0 := by
          simpa [a₀, c5_dv, Fin.sum_univ_four] using hhyp (c5_dv x y)
            (hθ_ne hx hy (hpe ▸ hp)) ((hθ_mk hx hy _).symm.trans (congr_arg θ hpe.symm))
        rcases mul_eq_zero.1 h0 with hx0 | hy2
        · exact Or.inl ⟨hp, fun v hv hve => by
            rcases (projMk_eq_iff hv hx).1 (hve.trans hpx.symm) with ⟨c, -, rfl⟩
            simp [Fin.sum_univ_three, hx0]⟩
        · exact Or.inr ⟨hp, fun v hv hve => by
            rcases (projMk_eq_iff hv hy).1 (hve.trans hpy.symm) with ⟨c, -, rfl⟩
            simp [Fin.sum_univ_three, hy2]⟩
    have hH₀c : H₀.card = a + b := by
      rw [Finset.card_image_of_injOn (hθ_inj.mono fun p hp => by
        rcases Finset.mem_union.1 hp with h | h
        · exact (finset_mem_of_coe hA₀ h).1
        · exact (finset_mem_of_coe hB₂ h).1), Finset.card_union_of_disjoint hdisj, hA₀c, hB₂c]
    have ha₀t : IsTransverseHyperplane Γ a₀ := by
      refine ⟨ha₀n, ?_⟩
      rintro _ ⟨⟨p, hp, rfl⟩, hhyp⟩ V' γ' hc'; rcases hC.chart p hp with ⟨V, X, Y, hc⟩
      rcases hγB p hp V X Y hc with ⟨hc₀, -⟩
      have h00 : X 0 0 * Y 0 2 = 0 := by
        simpa [a₀, c5_dv, Fin.sum_univ_four] using hhyp _ (hc₀.2.2.2.1 0 hc.h0) hc₀.2.2.2.2.1
      have hd0_nz : deriv (fun z => c5_dv (X z) (Y z) 0) 0 ≠ 0 := by
        have hd := ((hasDerivAt_coord (hc.hdX.differentiableAt (hc.hV.mem_nhds hc.h0)) 0).fun_mul
          (hasDerivAt_coord (hc.hdY.differentiableAt (hc.hV.mem_nhds hc.h0)) 2)).deriv
        change deriv (fun z => X z 0 * Y z 2) 0 ≠ 0; rw [hd]
        rcases mul_eq_zero.1 h00 with hx0 | hy2
        · have hy2 := (hD.avoid_02 _ _ (hc.hX 0 hc.h0) (hc.hY 0 hc.h0)
            (hc.mapsTo hc.h0)).resolve_left (not_not.2 hx0)
          rw [hx0, zero_mul, add_zero]; exact mul_ne_zero (hD.trans0 p hp V X Y hc hx0) hy2
        · have hx0 := (hD.avoid_02 _ _ (hc.hX 0 hc.h0) (hc.hY 0 hc.h0)
            (hc.mapsTo hc.h0)).resolve_right (not_not.2 hy2)
          rw [hy2, mul_zero, zero_add]; exact mul_ne_zero hx0 (hD.trans2 p hp V X Y hc hy2)
      rcases isHolomorphicCurveChart_transition hc' hc₀ with
        ⟨Wt, τ, _, hγ₀, _, hWt, h0t, hτd, hτ0, hτ', hmatch⟩
      rcases Function.ne_iff.1 (hγ₀ 0 hc.h0) with ⟨j, hj⟩
      have hτ := DifferentiableOn.analyticAt hτd (hWt.mem_nhds h0t)
      have hγ'_an := DifferentiableOn.analyticAt hc'.2.1 (hc'.1.mem_nhds hc'.2.2.1)
      have hden : AnalyticAt ℂ (fun z => c5_dv (X (τ z)) (Y (τ z)) j) 0 := (coord_an j).comp
          ((show AnalyticAt ℂ (fun w => c5_dv (X w) (Y w)) (τ 0) by
            rw [hτ0]; exact DifferentiableOn.analyticAt hc₀.2.1 (hc.hV.mem_nhds hc.h0)).comp hτ)
      let sc : ℂ → ℂ := fun z => γ' z j / c5_dv (X (τ z)) (Y (τ z)) j
      have hsc : AnalyticAt ℂ sc 0 := ((coord_an j).comp hγ'_an).div hden (by rwa [hτ0])
      have hsc0 : sc 0 ≠ 0 := by
        rcases hmatch 0 h0t with ⟨_, hpe⟩
        rcases (projMk_eq_iff _ _).1 hpe with ⟨c, hc0', hce⟩
        simp [sc, hce, hτ0, mul_div_cancel_right₀ _ hj, hc0']
      have hev0 : (fun z => γ' z 0) =ᶠ[nhds 0] fun z => sc z * c5_dv (X (τ z)) (Y (τ z)) 0 := by
        filter_upwards [hWt.mem_nhds h0t, hden.continuousAt.eventually_ne (by rwa [hτ0])]
          with z hz hjz
        rcases hmatch z hz with ⟨_, hpe⟩
        rcases (projMk_eq_iff _ _).1 hpe with ⟨c, -, hce⟩
        have : sc z = c := by simp [sc, hce, mul_div_cancel_right₀ _ hjz]
        simp [hce, this]
      have hd' := (hasDerivAt_coord hγ'_an.differentiableAt 0).deriv.symm.trans
        ((Filter.EventuallyEq.deriv_eq hev0).trans (hsc.differentiableAt.hasDerivAt.fun_mul
            ((hasDerivAt_coord (show DifferentiableAt ℂ (fun w => c5_dv (X w) (Y w)) (τ 0) by
              rw [hτ0]; exact hc₀.2.1.differentiableAt (hc.hV.mem_nhds hc.h0)) 0).comp 0
              hτ.differentiableAt.hasDerivAt)).deriv)
      have hd0_eq : deriv (fun w => c5_dv (X w) (Y w)) 0 0 =
          deriv (fun w => c5_dv (X w) (Y w) 0) 0 :=
        (hasDerivAt_coord (hc₀.2.1.differentiableAt (hc.hV.mem_nhds hc.h0)) 0).deriv.symm
      simp only [a₀, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, one_mul, zero_mul, add_zero]
      rw [hd', Function.comp_apply, hτ0, show c5_dv (X 0) (Y 0) 0 = 0 from h00,
        mul_zero, zero_add, hd0_eq]
      exact mul_ne_zero hsc0 (mul_ne_zero hd0_nz hτ')
    have hdTr : ∀ (α : Fin 4 → ℂ), IsTransverseHyperplane Γ α →
        ∀ (H : Finset (ComplexProj 4)), (H : Set (ComplexProj 4)) = Γ ∩ projHyperplane α →
        H.card = a + b := by
      intro α hα H hH
      have htr_ord : ∀ (β : Fin 4 → ℂ), IsTransverseHyperplane Γ β →
          let P : MvPolynomial (Fin 4) ℂ := ∑ i, MvPolynomial.C (β i) * MvPolynomial.X i
          ∀ (F : Finset (ComplexProj 4)), (F : Set (ComplexProj 4)) = Γ ∩ projHyperplane β →
          ∀ r ∈ Γ, ∀ V γ, IsHolomorphicCurveChart Γ r V γ →
            analyticOrderAt (fun z => eval (γ z) P) 0 = if r ∈ F then (1 : ℕ∞) else 0 := by
        intro β hβ P F hF r hr V γ hc; have han := analyticAt_mvPoly_comp P hc.1 hc.2.2.1 hc.2.1
        have hev : ∀ z, eval (γ z) P = ∑ i, β i * γ z i := fun z => by simp [P]
        by_cases hrF : r ∈ F
        · rw [if_pos hrF]
          have hrH := finset_mem_of_coe hF hrF
          have h0 : eval (γ 0) P = 0 := by
            rw [hev]; exact hrH.2 _ (hc.2.2.2.1 0 hc.2.2.1) hc.2.2.2.2.1
          have hd0 : deriv (fun z => eval (γ z) P) 0 ≠ 0 := by
            have hd : HasDerivAt (fun z => eval (γ z) P) (∑ i, β i * deriv γ 0 i) 0 :=
              by simpa only [hev] using HasDerivAt.fun_sum fun i _ =>
                (hasDerivAt_coord (hc.2.1.differentiableAt (hc.1.mem_nhds hc.2.2.1)) i).const_mul
                  (β i)
            rw [hd.deriv]; exact hβ.2 r hrH V γ hc
          refine han.analyticOrderAt_eq_natCast.2 ⟨dslope (fun z => eval (γ z) P) 0,
            analyticAt_iterDslope han 1, by rwa [dslope_same],
            Filter.Eventually.of_forall fun z => ?_⟩
          by_cases hz : z = 0
          · simp [hz, h0]
          · simp [dslope_of_ne _ hz, slope_def_field, h0, mul_div_cancel₀ _ hz]
        · rw [if_neg hrF]; refine han.analyticOrderAt_eq_zero.2 fun h0 => hrF
            (finset_mem_of_set hF ⟨hr, fun v hv hve => ?_⟩)
          rcases (projMk_eq_iff hv (hc.2.2.2.1 0 hc.2.2.1)).1
            (hve.trans hc.2.2.2.2.1.symm) with ⟨c, -, rfl⟩
          rw [show (∑ i, β i * (c • γ 0) i) = c * eval (γ 0) P by
            rw [hev]; simp [Finset.mul_sum, mul_left_comm], h0, mul_zero]
      let qf : ComplexProj 4 → ℂ := Quotient.lift
        (fun v : {z : Fin 4 → ℂ // z ≠ 0} => (∑ i, α i * v.1 i) / ∑ i, a₀ i * v.1 i)
        fun u v huv => by
          rcases huv with ⟨c, hce_q⟩; have hce_v : u.1 = (c : ℂ) • v.1 := hce_q.symm
          have s1 : ∀ β : Fin 4 → ℂ, (∑ i, β i * ((c : ℂ) • v.1) i) = (c : ℂ) * ∑ i, β i * v.1 i :=
            fun _ => by simp [Finset.mul_sum, mul_left_comm]
          change (∑ i, α i * u.1 i) / _ = _; rw [hce_v, s1, s1, mul_div_mul_left _ _ c.ne_zero]
      let dOrd : ComplexProj 4 → ℤ := fun r =>
        (if r ∈ H then (1 : ℤ) else 0) - if r ∈ H₀ then 1 else 0
      let rsΓ := compactRSOfSmoothCurve hΓS
      rcases (rsΓ.mero_deg_zero_and_liouville qf dOrd fun r hr => by
        rcases hΓS.2.2.2 r hr with ⟨V, γ, hc⟩
        refine ⟨V, projChartMap V γ r,
          ⟨hr, γ, hc, hc.2.2.2.1, fun z hz => dif_pos ⟨hz, hc.2.2.2.1 z hz⟩⟩, ?_⟩
        have hnf : ∀ (β : Fin 4 → ℂ) (hβ : IsTransverseHyperplane Γ β)
            (F : Finset (ComplexProj 4)) (hF : (F : Set _) = Γ ∩ projHyperplane β),
            IsMeroNFAt (fun z => ∑ i, β i * γ z i) (if r ∈ F then 1 else 0) := by
          intro β hβ F hF
          let P : MvPolynomial (Fin 4) ℂ := ∑ i, MvPolynomial.C (β i) * MvPolynomial.X i
          have ho := htr_ord β hβ F hF r hr V γ hc
          have han := analyticAt_mvPoly_comp P hc.1 hc.2.2.1 hc.2.1
          have h1 := isMeroNFAt_of_analytic han (by rw [ho]; split_ifs <;> simp)
          have hnat : (analyticOrderNatAt (fun z => eval (γ z) P) 0 : ℤ) =
              if r ∈ F then 1 else 0 := by
              by_cases h : r ∈ F <;> simp only [h, ↓reduceIte] at ho ⊢ <;>
                rw [analyticOrderNatAt, ho] <;> rfl
          rw [hnat] at h1; simpa [P] using h1
        rcases isMeroNFAt_div (hnf α hα H hH) (hnf a₀ ha₀t H₀ hH₀) with ⟨u, hu, hu0, huv⟩
        refine ⟨u, hu, hu0, ?_⟩
        filter_upwards [nhdsWithin_le_nhds (hc.1.mem_nhds hc.2.2.1), huv] with z hz hzu
        have hι : projChartMap V γ r z = projMk (γ z) (hc.2.2.2.1 z hz) :=
          dif_pos ⟨hz, hc.2.2.2.1 z hz⟩
        change qf (projChartMap V γ r z) = _; rw [hι]; exact hzu).1 with ⟨Fd, hFd, hFds⟩
      let S : Finset (ComplexProj 4) := Fd ∪ H ∪ H₀
      have h1 : (∑ r ∈ Fd, dOrd r) = ∑ r ∈ S, dOrd r :=
        Finset.sum_subset (Finset.subset_union_left.trans Finset.subset_union_left) fun r hrS hn =>
          by
          have hrΓ : r ∈ Γ := by
            rcases Finset.mem_union.1 hrS with h12 | h3
            · exact (Finset.mem_union.1 h12).elim (fun h => (finset_mem_of_coe hFd h).1)
                (fun h => (finset_mem_of_coe hH h).1)
            · exact (finset_mem_of_coe hH₀ h3).1
          exact Classical.not_not.1 fun hne => hn (finset_mem_of_set hFd ⟨hrΓ, hne⟩)
      have hsub : (∑ r ∈ S, dOrd r) = (H.card : ℤ) - (H₀.card : ℤ) := by
        rw [Finset.sum_sub_distrib]
        have hc1 : (∑ r ∈ S, if r ∈ H then (1 : ℤ) else 0) = H.card := by
          rw [← Finset.sum_subset (Finset.subset_union_right.trans Finset.subset_union_left)
            fun _ _ hn => if_neg hn, Finset.sum_congr rfl fun _ h => if_pos h, Finset.sum_const,
            nsmul_eq_mul, mul_one]
        have hc2 : (∑ r ∈ S, if r ∈ H₀ then (1 : ℤ) else 0) = H₀.card := by
          rw [← Finset.sum_subset Finset.subset_union_right fun _ _ hn => if_neg hn,
            Finset.sum_congr rfl fun _ h => if_pos h, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hc1, hc2]
      rw [h1, hsub, hH₀c] at hFds; omega
    refine ⟨⟨a₀, ha₀t⟩, fun α hα => ?_⟩
    rcases (compactRSOfSmoothCurve hΓS).finite_of_isolated (S := Γ ∩ projHyperplane α)
        Set.inter_subset_left (fun r hr => by
      rcases hΓS.2.2.2 r hr with ⟨V, γ, hc⟩
      refine ⟨V, projChartMap V γ r,
        ⟨hr, γ, hc, hc.2.2.2.1, fun z hz => dif_pos ⟨hz, hc.2.2.2.1 z hz⟩⟩, ?_⟩
      by_cases hrH : r ∈ projHyperplane α
      · let P : MvPolynomial (Fin 4) ℂ := ∑ i, MvPolynomial.C (α i) * MvPolynomial.X i
        have hd0 : deriv (fun z => ∑ i, α i * γ z i) 0 ≠ 0 := by
          have hd : HasDerivAt (fun z => ∑ i, α i * γ z i) (∑ i, α i * deriv γ 0 i) 0 :=
            HasDerivAt.fun_sum fun i _ =>
              (hasDerivAt_coord (hc.2.1.differentiableAt (hc.1.mem_nhds hc.2.2.1)) i).const_mul _
          rw [hd.deriv]; exact hα.2 r ⟨hr, hrH⟩ V γ hc
        have han : AnalyticAt ℂ (fun z => ∑ i, α i * γ z i) 0 := by
          simpa [P] using analyticAt_mvPoly_comp P hc.1 hc.2.2.1 hc.2.1
        have hnz := han.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun hz =>
          hd0 ((Filter.EventuallyEq.deriv_eq hz).trans (deriv_const 0 0))
        rcases eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hnz) with ⟨U, hUne, hU, h0U⟩
        refine ⟨V ∩ U, hc.1.inter hU, ⟨hc.2.2.1, h0U⟩, Set.inter_subset_left,
          fun z ⟨hzV, hzU⟩ hz0 hm => hUne z hzU hz0 ?_⟩
        have hι : projChartMap V γ r z = projMk (γ z) (hc.2.2.2.1 z hzV) :=
          dif_pos ⟨hzV, hc.2.2.2.1 z hzV⟩
        exact hm.2 (γ z) (hc.2.2.2.1 z hzV) hι.symm
      · have ho : IsOpen (projHyperplane α)ᶜ := by
          have hco : Continuous (fun z : Fin 4 → ℂ => ∑ i, α i * z i) :=
            continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
          refine isQuotientMap_quot_mk.isOpen_preimage.1 ?_
          have heq : (fun v : {z : Fin 4 → ℂ // z ≠ 0} => projMk v.1 v.2) ⁻¹' (projHyperplane α)ᶜ =
              {v | (∑ i, α i * v.1 i) ≠ 0} := by
            ext ⟨z, hz⟩
            refine ⟨fun h h0 => h fun z' hz' he => ?_, fun h hall => h (hall z hz rfl)⟩
            rcases (projMk_eq_iff hz' hz).1 he with ⟨c, _, rfl⟩
            rw [show (∑ i, α i * (c • z) i) = c * ∑ i, α i * z i by
              simp [Finset.mul_sum, mul_left_comm]]; exact mul_eq_zero_of_right c h0
          change IsOpen ((fun v : {z : Fin 4 → ℂ // z ≠ 0} => projMk v.1 v.2) ⁻¹' _)
          rw [heq]; exact isOpen_ne.preimage (hco.comp continuous_subtype_val)
        have hca : ContinuousAt (projChartMap V γ r) 0 := by
          let g : ℂ → {v : Fin 4 → ℂ // v ≠ 0} := fun z =>
            ⟨if z ∈ V then γ z else γ 0, by
              split_ifs with hz
              · exact hc.2.2.2.1 z hz
              · exact hc.2.2.2.1 0 hc.2.2.1⟩
          have hg0 : (g 0).1 = γ 0 := if_pos hc.2.2.1
          have hg : ContinuousAt g 0 := tendsto_subtype_rng.2 (hg0.symm ▸
            (hc.2.1.continuousOn.continuousAt (hc.1.mem_nhds hc.2.2.1)).tendsto.congr'
              (by filter_upwards [hc.1.mem_nhds hc.2.2.1] with z hz; exact (if_pos hz).symm))
          refine (continuous_quot_mk.continuousAt.comp hg).congr ?_
          filter_upwards [hc.1.mem_nhds hc.2.2.1] with z hz
          have he : projChartMap V γ r z = projMk (γ z) (hc.2.2.2.1 z hz) :=
            dif_pos ⟨hz, hc.2.2.2.1 z hz⟩
          rw [Function.comp_apply, he]
          exact (projMk_eq_iff _ _).2 ⟨1, one_ne_zero, by simp only [if_pos hz, one_smul]⟩
        have h0c : projChartMap V γ r 0 ∈ (projHyperplane α)ᶜ := by
          rwa [show projChartMap V γ r 0 = r from
            (dif_pos ⟨hc.2.2.1, hc.2.2.2.1 0 hc.2.2.1⟩).trans hc.2.2.2.2.1]
        rcases eventually_nhds_iff.1 (Filter.Eventually.and (hc.1.mem_nhds hc.2.2.1)
          (hca.eventually (ho.mem_nhds h0c))) with ⟨U, hUsub, hU, h0U⟩
        exact ⟨U, hU, h0U, fun z hz => (hUsub z hz).1, fun z hz _ hm => (hUsub z hz).2 hm.2⟩)
      with ⟨F, hF⟩
    exact ⟨F, hF, hdTr α hα F hF⟩
  exact ⟨Γ, hΓL, hΓG, hΓD⟩

private lemma c5_fkT (k : ℕ) :
    ∃ C : Set FlagPt, FlagCurve C (3 * 4 ^ k) (6 * 4 ^ k) (9 * (k : ℤ) * 4 ^ k) := by
  induction k with
  | zero =>
    rcases c5_seed with ⟨h0, hK0⟩; refine ⟨kummerCurve 3 c5_sL, ?_⟩
    convert h0.kummer_lift hK0 le_rfl (m := 3) (by omega) using 1 <;> norm_num
  | succ k ih =>
    rcases ih with ⟨C, hC⟩; have hb : 1 ≤ 6 * 4 ^ k := Nat.one_le_iff_ne_zero.2 (by positivity)
    rcases hC.swap.exists_kummer_pos hb with ⟨C₁, hC₁, hK₁⟩; refine ⟨kummerCurve 2 C₁, ?_⟩
    have hL := hC₁.kummer_lift hK₁ hb (m := 2) (by omega)
    have ha' : 2 * (6 * 4 ^ k) = 3 * 4 ^ (k + 1) := by ring
    have hb' : 2 ^ 2 * (3 * 4 ^ k) + 2 * (2 - 1) * (6 * 4 ^ k) = 6 * 4 ^ (k + 1) := by
      norm_num; ring
    convert hL using 1
    · exact ha'.symm
    · exact hb'.symm
    · push_cast; ring
/-- **Fermat Kummer--duality Legendrian tower**: for every `k : ℕ`, there exists a smooth complex
Legendrian curve in `ℙ^3_ℂ` of degree `d_k = 9 · 4^k` and genus `g_k = 9 · k · 4^k / 2 + 1`, so
`g_k / d_k = k / 2 + 1 / (9 · 4^k) → ∞` as `k → ∞`. -/
theorem fermat_kummer_duality_legendrian_family :
    ∀ k : ℕ, ∃ C : Set (ComplexProj 4),
      IsSmoothLegendrianCurve C (9 * k * 4 ^ k / 2 + 1) (9 * 4 ^ k) := fun k => by
  rcases c5_fkT k with ⟨C₀, hC₀⟩
  have heven : 2 ∣ 9 * k * 4 ^ k := by
    cases k with
    | zero => simp
    | succ k => refine ⟨9 * (k + 1) * (2 * 4 ^ k), by ring⟩
  have hK : 2 * ((9 * k * 4 ^ k / 2 + 1 : ℕ) : ℤ) - 2 = 9 * (k : ℤ) * 4 ^ k := by
    rcases heven with ⟨t, ht⟩
    have hd : 9 * k * 4 ^ k / 2 = t := by omega
    have htz : (9 : ℤ) * (k : ℤ) * 4 ^ k = 2 * (t : ℤ) := by exact_mod_cast ht
    rw [hd]; omega
  rw [← hK] at hC₀
  rcases c5_emb hC₀ (Nat.one_le_iff_ne_zero.2 (by positivity))
    (Nat.one_le_iff_ne_zero.2 (by positivity)) with ⟨Γ, hΓ⟩
  exact ⟨Γ, by rwa [show 3 * 4 ^ k + 6 * 4 ^ k = 9 * 4 ^ k by ring] at hΓ⟩

private lemma c5_bkT :
    ∀ t : ℕ, 1 ≤ t → ∃ (C : Set FlagPt) (a b : ℕ) (K : ℤ),
      FlagCurve C a b K ∧ 1 ≤ a ∧ 1 ≤ b ∧
      3 * (a : ℤ) = 4 ^ t - (-2 : ℤ) ^ t ∧
      3 * (b : ℤ) = 2 * 4 ^ t + (-2 : ℤ) ^ t ∧
      3 * K = (3 * (t : ℤ) - 5) * 4 ^ t - (-2 : ℤ) ^ t ∧ Even K ∧ -2 ≤ K := by
  intro t ht
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = n + 1 := ⟨t - 1, by omega⟩
  clear ht
  induction n with
  | zero =>
    rcases c5_seed with ⟨h0, hK0⟩
    refine ⟨kummerCurve 2 c5_sL, 2, 2, -2, ?_, by omega, by omega, by norm_num, by norm_num,
      by norm_num, ⟨-1, by norm_num⟩, le_rfl⟩
    convert h0.kummer_lift hK0 le_rfl (m := 2) (by omega) using 1 <;> norm_num
  | succ n ih =>
    rcases ih with ⟨C, a, b, K, hC, _, hb1, ha, hb, hK, ⟨r, hr⟩, hKge⟩
    rcases hC.swap.exists_kummer_pos hb1 with ⟨C₁, hC₁, hK₁⟩
    have hL := hC₁.kummer_lift hK₁ hb1 (m := 2) (by omega)
    refine ⟨kummerCurve 2 C₁, 2 * b, 4 * a + 2 * b, 4 * K + 6 * (b : ℤ),
      by simpa [show 2 ^ 2 * a + 2 * (2 - 1) * b = 4 * a + 2 * b by ring,
        show ((2 : ℤ) ^ 2) * K + 3 * 2 * (2 - 1) * (b : ℤ) = 4 * K + 6 * (b : ℤ) by ring] using hL,
      by omega, by omega, ?_, ?_, ?_, ⟨4 * r + 3 * (b : ℤ), by omega⟩, by omega⟩
    · rw [pow_succ (4 : ℤ) (n + 1), pow_succ (-2 : ℤ) (n + 1)]; push_cast
      linear_combination 2 * hb
    · rw [pow_succ (4 : ℤ) (n + 1), pow_succ (-2 : ℤ) (n + 1)]; push_cast
      linear_combination 4 * ha + 2 * hb
    · have e1 : (4 : ℤ) ^ (n + 1 + 1) = 4 * 4 ^ (n + 1) := by ring
      have e2 : (-2 : ℤ) ^ (n + 1 + 1) = -2 * (-2) ^ (n + 1) := by ring
      rw [e1, e2]; push_cast at hK ⊢; linear_combination 4 * hK + 6 * hb

/-- **Binary line Kummer--duality Legendrian tower**: for every `t ≥ 1`, there exists a smooth
complex Legendrian curve in `ℙ^3_ℂ` of degree `d_t = 4^t` and genus `g_t` satisfying
`6 · (g_t - 1) = (3 · t - 5) · 4^t - (-2)^t`, so `g_t / d_t = t / 2 - 5 / 6 + o(1) → ∞`. -/
theorem binary_line_kummer_duality_legendrian_family :
    ∀ t : ℕ, 1 ≤ t → ∃ (C : Set (ComplexProj 4)) (g : ℕ),
      IsSmoothLegendrianCurve C g (4 ^ t) ∧
      6 * ((g : ℤ) - 1) = (3 * (t : ℤ) - 5) * 4 ^ t - (-2 : ℤ) ^ t := by
  intro t ht
  rcases c5_bkT t ht with ⟨C₀, a, b, K, hC₀, ha1, hb1, ha, hb, hK, ⟨r, hr⟩, hKge⟩
  let g : ℕ := (r + 1).toNat
  have hgK : 2 * (g : ℤ) - 2 = K := by dsimp [g]; omega
  have hab : a + b = 4 ^ t := by
    have : (3 : ℤ) * ((a + b : ℕ) : ℤ) = 3 * ((4 ^ t : ℕ) : ℤ) := by
      push_cast; linear_combination ha + hb
    exact_mod_cast (by omega : ((a + b : ℕ) : ℤ) = ((4 ^ t : ℕ) : ℤ))
  rw [← hgK] at hC₀
  rcases c5_emb hC₀ ha1 hb1 with ⟨Γ, hΓ⟩
  exact ⟨Γ, g, hab ▸ hΓ, by linear_combination hK + 3 * hgK⟩

/-- **Unbounded genus-to-degree ratio for smooth Legendrian curves in `ℙ^3_ℂ`**: for every real
threshold `M`, there exists a smooth complex Legendrian curve in `ℙ^3_ℂ` of genus `g` and degree
`d > 0` with `g / d ≥ M`. -/
theorem legendrian_genus_over_degree_unbounded :
    ∀ M : ℝ, ∃ (C : Set (ComplexProj 4)) (g d : ℕ),
      IsSmoothLegendrianCurve C g d ∧ 0 < d ∧ M ≤ (g : ℝ) / (d : ℝ) := fun M => by
  rcases exists_nat_ge (max 1 (2 * M)) with ⟨k, hk⟩
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ (k : ℝ) := (le_max_left _ _).trans hk
    exact_mod_cast this
  have hkM : 2 * M ≤ (k : ℝ) := (le_max_right _ _).trans hk
  rcases fermat_kummer_duality_legendrian_family k with ⟨C, hC⟩
  refine ⟨C, 9 * k * 4 ^ k / 2 + 1, 9 * 4 ^ k, hC, by positivity, ?_⟩
  have hd_pos : (0 : ℝ) < ((9 * 4 ^ k : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ hd_pos]
  have h2g : 9 * k * 4 ^ k ≤ 2 * (9 * k * 4 ^ k / 2 + 1) := by omega
  have h2gR : (9 : ℝ) * (k : ℝ) * (4 : ℝ) ^ k ≤
      2 * ((9 * k * 4 ^ k / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast h2g
  have hdR : ((9 * 4 ^ k : ℕ) : ℝ) = 9 * (4 : ℝ) ^ k := by push_cast; ring
  rw [hdR]; nlinarith [show (0 : ℝ) < (4 : ℝ) ^ k by positivity]

/-- **Resolution of MathOverflow 506075, Question 1 (affirmative)**: there exists a smooth complex
Legendrian curve in `ℙ^3_ℂ` of degree `d > 0` and genus `g` with `g / d ≥ 2` (concretely, the
`k = 4` Fermat Kummer--duality curve of degree `d = 2304` and genus `g = 4609`, achieving
`g / d = 4609 / 2304 > 2`). -/
theorem mathoverflow_506075_question1 :
    ∃ (C : Set (ComplexProj 4)) (g d : ℕ),
      IsSmoothLegendrianCurve C g d ∧ 0 < d ∧ (2 : ℝ) ≤ (g : ℝ) / (d : ℝ) := by
  rcases fermat_kummer_duality_legendrian_family 4 with ⟨C, hC⟩
  exact ⟨C, 9 * 4 * 4 ^ 4 / 2 + 1, 9 * 4 ^ 4, hC, by norm_num, by norm_num⟩

end Mathoverflow506075

theorem OMA.solution : type_of% @OMA.S_mo_506075.main :=
  Mathoverflow506075.mathoverflow_506075_question1
