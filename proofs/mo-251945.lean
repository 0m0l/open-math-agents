import OMAStatements.S_mo_251945
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-!
# Solution to mo-251945

We construct an explicit complete, connected, finite-volume hyperbolic 5-manifold `X = ℍ⁵ / Γ`
together with a 2-torsion class `α ∈ H²(X; ℤ)` (`2 • α = 0`) whose cup-product square
`γ = α ⌣ α ∈ H⁴(X; ℤ)` is nonzero.

Starting from the 16-facet right-angled hyperbolic 5-polytope `P₅ ⊂ ℍ⁵` bounded by the
hyperplanes `⟨u_f, x⟩ ≤ 0` with `u_f = (1, ±1, ±1, ±1, ±1, ±1) / 2` (having an odd number of
`+1` signs among the 5 spatial coordinates), we establish the isomorphism between its reflection
group `W(P₅) ≤ O⁺(5, 1)` and the abstract right-angled Coxeter group on its 16 facets, prove
proper discontinuity via `D₆⁺` lattice integrality and finite hyperbolic 5-volume via the ten
horospherical 4-cube cusp ends, and take `Γ = ker φ` for an `𝔽₂¹²`-coloring `φ` that assigns the
four opposite facet pairs of the `x₅ = +1` cusp the upper-triangularly independent vectors
`(e₀, e₁, e₂, e₃)` and `(1, 3, 5, 10)` in `𝔽₂⁴` and the eight remaining facets `e₄, …, e₁₁`.
Then `Γ` is torsion-free of index `2¹²` in `W(P₅)`, the generator parity character `χ_{b₀}`
restricts to `Γ`, and its integral Bockstein `2`-cocycle `α₀` defines a `2`-torsion class
`α ∈ H²(X; ℤ)` whose cup square sums to `3 ≡ 1 (mod 2)` over the 384-simplex Kuhn
triangulation of the horospherical flat 4-manifold cusp cross-section, whereas every `3`-cochain
coboundary sums to `0 (mod 2)` by fixed-point-free face-pairing involutions.
-/

namespace MO251945Proof

open OMA.S_mo_251945

open OMA.S_mo_251945 MeasureTheory Filter Topology
open scoped ENNReal

/-! ## Section 1: Basic Lorentzian geometry and the 16-facet right-angled polytope `P₅` -/

lemma lorentzInner_comm (x y : Fin 6 → ℝ) : lorentzInner x y = lorentzInner y x := by
  simp only [lorentzInner, mul_comm]

lemma lorentzInner_add_left (x y z : Fin 6 → ℝ) :
    lorentzInner (x + y) z = lorentzInner x z + lorentzInner y z := by
  simp only [lorentzInner, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

lemma lorentzInner_add_right (x y z : Fin 6 → ℝ) :
    lorentzInner x (y + z) = lorentzInner x y + lorentzInner x z := by
  rw [lorentzInner_comm, lorentzInner_add_left, lorentzInner_comm y, lorentzInner_comm z]

lemma lorentzInner_smul_left (c : ℝ) (x y : Fin 6 → ℝ) :
    lorentzInner (c • x) y = c * lorentzInner x y := by
  simp only [lorentzInner, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

lemma lorentzInner_smul_right (c : ℝ) (x y : Fin 6 → ℝ) :
    lorentzInner x (c • y) = c * lorentzInner x y := by
  rw [lorentzInner_comm, lorentzInner_smul_left, lorentzInner_comm]

lemma lorentzInner_sub_left (x y z : Fin 6 → ℝ) :
    lorentzInner (x - y) z = lorentzInner x z - lorentzInner y z := by
  rw [sub_eq_add_neg, lorentzInner_add_left,
    show -y = (-1 : ℝ) • y by ext; simp, lorentzInner_smul_left]
  ring

lemma lorentzInner_sub_right (x y z : Fin 6 → ℝ) :
    lorentzInner x (y - z) = lorentzInner x y - lorentzInner x z := by
  rw [lorentzInner_comm, lorentzInner_sub_left, lorentzInner_comm y, lorentzInner_comm z]

lemma hyp_x0_sq (x : HyperbolicSpace5) :
    x.1 0 ^ 2 = 1 + ∑ i : Fin 5, x.1 i.succ ^ 2 := by
  have h := x.2.1
  simp only [lorentzInner, ← sq] at h
  linarith

lemma hyp_one_le_x0 (x : HyperbolicSpace5) : 1 ≤ x.1 0 := by
  have hsq := hyp_x0_sq x
  have hnn : 0 ≤ ∑ i : Fin 5, x.1 i.succ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  nlinarith [x.2.2]

lemma hyp_abs_coord_lt_x0 (x : HyperbolicSpace5) (i : Fin 5) : |x.1 i.succ| < x.1 0 := by
  have hsq := hyp_x0_sq x
  have hle : x.1 i.succ ^ 2 ≤ ∑ j : Fin 5, x.1 j.succ ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x.1 j.succ)) (Finset.mem_univ i)
  have hlt : |x.1 i.succ| ^ 2 < x.1 0 ^ 2 := by rw [sq_abs]; linarith
  nlinarith [abs_nonneg (x.1 i.succ), x.2.2]

lemma lorentzInner_neg_of_hyp (x y : HyperbolicSpace5) : lorentzInner x.1 y.1 ≤ -1 := by
  have hcs :
      (∑ i : Fin 5, x.1 i.succ * y.1 i.succ) ^ 2 ≤
        (∑ i : Fin 5, x.1 i.succ ^ 2) * ∑ i : Fin 5, y.1 i.succ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin 5 => x.1 i.succ)
      (fun i : Fin 5 => y.1 i.succ)
  have hx := hyp_x0_sq x
  have hy := hyp_x0_sq y
  have hprod : (x.1 0 * y.1 0) ^ 2 ≥ 1 + (∑ i : Fin 5, x.1 i.succ * y.1 i.succ) ^ 2 := by
    have h1 : 0 ≤ ∑ i : Fin 5, x.1 i.succ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 0 ≤ ∑ i : Fin 5, y.1 i.succ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  have hxy0 : 0 < x.1 0 * y.1 0 := mul_pos x.2.2 y.2.2
  -- Even tighter: (x₀ y₀ - 1)² ≥ (∑ xᵢ yᵢ)² follows from (a + b) ≥ 2√(ab):
  have hdiff : (∑ i : Fin 5, x.1 i.succ ^ 2) + (∑ i : Fin 5, y.1 i.succ ^ 2) ≥ 0 := by
    positivity
  have h2 : (x.1 0 * y.1 0) ^ 2 - (∑ i : Fin 5, x.1 i.succ * y.1 i.succ) ^ 2 ≥ 1 := by linarith
  have hsum : x.1 0 * y.1 0 ≥ ∑ i : Fin 5, x.1 i.succ * y.1 i.succ + 1 := by
    by_contra hlt
    have hs : ∑ i : Fin 5, x.1 i.succ * y.1 i.succ > x.1 0 * y.1 0 - 1 := by linarith
    have hx1 := hyp_one_le_x0 x
    have hy1 := hyp_one_le_x0 y
    have hge : x.1 0 * y.1 0 - 1 ≥ 0 := by nlinarith
    have hsq2 : (∑ i : Fin 5, x.1 i.succ * y.1 i.succ) ^ 2 > (x.1 0 * y.1 0 - 1) ^ 2 := by
      nlinarith
    -- Also (x₀² - 1)(y₀² - 1) ≤ (x₀ y₀ - 1)² since (x₀ - y₀)² ≥ 0!
    have hid : (x.1 0 ^ 2 - 1) * (y.1 0 ^ 2 - 1) ≤ (x.1 0 * y.1 0 - 1) ^ 2 := by
      nlinarith [sq_nonneg (x.1 0 - y.1 0)]
    nlinarith
  simp only [lorentzInner]
  linarith

lemma oplus_orthochronous_of_base (g : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ))
    (hpres : ∀ x y, lorentzInner (g x) (g y) = lorentzInner x y)
    (h0 : 0 < g (Fin.cons 1 0) 0) : IsOrthochronousLorentz g := by
  let base : HyperbolicSpace5 := ⟨Fin.cons 1 0, by simp [lorentzInner], zero_lt_one⟩
  have hfwd : ∀ x : HyperbolicSpace5, 0 < g x.1 0 := by
    intro x
    have hgb_lor : lorentzInner (g base.1) (g base.1) = -1 := (hpres _ _).trans base.2.1
    let gb : HyperbolicSpace5 := ⟨g base.1, hgb_lor, h0⟩
    have hgx_lor : lorentzInner (g x.1) (g x.1) = -1 := (hpres _ _).trans x.2.1
    by_contra hle
    push Not at hle
    have hne : g x.1 0 ≠ 0 := by
      intro hz
      simp only [lorentzInner, hz, zero_mul, neg_zero, zero_add] at hgx_lor
      have : 0 ≤ ∑ i : Fin 5, g x.1 i.succ * g x.1 i.succ :=
        Finset.sum_nonneg fun i _ => mul_self_nonneg _
      linarith
    have hneg : 0 < (-g x.1) 0 := by simp; linarith [lt_of_le_of_ne hle hne]
    let ng : HyperbolicSpace5 :=
      ⟨-g x.1, by
        have : -g x.1 = (-1 : ℝ) • g x.1 := by ext; simp
        rw [this, lorentzInner_smul_left, lorentzInner_smul_right, hgx_lor]; ring, hneg⟩
    have h1 := lorentzInner_neg_of_hyp gb ng
    have h2 : lorentzInner gb.1 ng.1 = -lorentzInner (g base.1) (g x.1) := by
      change lorentzInner (g base.1) (-g x.1) = _
      rw [show -g x.1 = (-1 : ℝ) • g x.1 by ext; simp, lorentzInner_smul_right]; ring
    have h3 : lorentzInner (g base.1) (g x.1) = -x.1 0 := by
      rw [hpres]
      simp [base, lorentzInner]
    linarith [x.2.2]
  refine ⟨hpres, hfwd, ?_⟩
  intro x
  have hsymm_pres : ∀ a b, lorentzInner (g.symm a) (g.symm b) = lorentzInner a b := fun a b =>
    (hpres _ _).symm.trans (by rw [g.apply_symm_apply, g.apply_symm_apply])
  have hlor : lorentzInner (g.symm x.1) (g.symm x.1) = -1 := (hsymm_pres _ _).trans x.2.1
  by_contra hle
  push Not at hle
  have hne : g.symm x.1 0 ≠ 0 := by
    intro hz
    have : 0 ≤ ∑ i : Fin 5, g.symm x.1 i.succ * g.symm x.1 i.succ :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    simp only [lorentzInner, hz, zero_mul, neg_zero, zero_add] at hlor
    linarith
  let ny : HyperbolicSpace5 :=
    ⟨-g.symm x.1, by
      rw [show -g.symm x.1 = (-1 : ℝ) • g.symm x.1 by ext; simp,
        lorentzInner_smul_left, lorentzInner_smul_right, hlor]; ring,
      by simp; linarith [lt_of_le_of_ne hle hne]⟩
  have hpos := hfwd ny
  have : g ny.1 0 = -x.1 0 := by
    change g (-g.symm x.1) 0 = -x.1 0
    rw [map_neg, g.apply_symm_apply, Pi.neg_apply]
  linarith [x.2.2]

@[local simp] lemma hypAct_one (x : HyperbolicSpace5) : hypAct 1 x = x := rfl

@[local simp] lemma hypAct_mul (g h : OPlus51) (x : HyperbolicSpace5) :
    hypAct (g * h) x = hypAct g (hypAct h x) := rfl

@[local simp] lemma hypAct_inv_apply (g : OPlus51) (x : HyperbolicSpace5) :
    hypAct g⁻¹ (hypAct g x) = x :=
  Subtype.ext (g.1.symm_apply_apply x.1)

@[local simp] lemma hypAct_apply_inv (g : OPlus51) (x : HyperbolicSpace5) :
    hypAct g (hypAct g⁻¹ x) = x :=
  Subtype.ext (g.1.apply_symm_apply x.1)

def basePt : HyperbolicSpace5 :=
  ⟨Fin.cons 1 0, by simp [lorentzInner], zero_lt_one⟩

/-- The 16 facets of the right-angled hyperbolic 5-polytope `P₅`, indexed by sign tuples
`ε : Fin 5 → Bool` with an odd number of `true` entries (equivalently `∏ (±1) = +1`). -/
def Facet : Type :=
  {ε : Fin 5 → Bool // (Finset.univ.filter fun k : Fin 5 => ε k = true).card % 2 = 1}

instance instFintypeFacet : Fintype Facet := Subtype.fintype _
instance instDecidableEqFacet : DecidableEq Facet := Subtype.instDecidableEq

def bSign (b : Bool) : ℝ := if b then 1 else -1

@[local simp] lemma bSign_sq (b : Bool) : bSign b * bSign b = 1 := by cases b <;> norm_num [bSign]

lemma bSign_mul_eq (a b : Bool) : bSign a * bSign b = if a = b then 1 else -1 := by
  cases a <;> cases b <;> norm_num [bSign]

/-- Outward unit normal `u_f = (1, ±1, ±1, ±1, ±1, ±1) / 2` of facet `f`. -/
noncomputable def facetNormal (f : Facet) : Fin 6 → ℝ :=
  Fin.cons (1 / 2) (fun k : Fin 5 => bSign (f.1 k) / 2)

lemma facetNormal_self (f : Facet) : lorentzInner (facetNormal f) (facetNormal f) = 1 := by
  have hsum : ∑ k : Fin 5, (bSign (f.1 k) / 2) * (bSign (f.1 k) / 2) = 5 / 4 := by
    have : ∀ k : Fin 5, (bSign (f.1 k) / 2) * (bSign (f.1 k) / 2) = (1 : ℝ) / 4 := fun k => by
      have hs := bSign_sq (f.1 k); nlinarith
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  simp only [lorentzInner, facetNormal, Fin.cons_zero, Fin.cons_succ, hsum]
  norm_num

/-- Hamming distance between two facets (always even, so `0`, `2`, or `4`). -/
def facetDiff (f g : Facet) : Finset (Fin 5) :=
  Finset.univ.filter fun k : Fin 5 => f.1 k ≠ g.1 k

lemma facetDiff_card_even (f g : Facet) : (facetDiff f g).card % 2 = 0 := by
  let A := Finset.univ.filter fun k : Fin 5 => f.1 k = true
  let B := Finset.univ.filter fun k : Fin 5 => g.1 k = true
  have hD : facetDiff f g = (A \ B) ∪ (B \ A) := by
    ext k
    simp only [facetDiff, A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_sdiff]
    cases f.1 k <;> cases g.1 k <;> simp
  have hdisj : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  have hc1 : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
  have hc2 : (B \ A).card + (A ∩ B).card = B.card := by
    rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter B A
  have hc3 : (facetDiff f g).card = (A \ B).card + (B \ A).card := by
    rw [hD, Finset.card_union_of_disjoint hdisj]
  have hf : A.card % 2 = 1 := f.2
  have hg : B.card % 2 = 1 := g.2
  omega

lemma facetDiff_card_cases {f g : Facet} (hne : f ≠ g) :
    (facetDiff f g).card = 2 ∨ (facetDiff f g).card = 4 := by
  have hev := facetDiff_card_even f g
  have hle : (facetDiff f g).card ≤ 5 :=
    (Finset.card_le_univ _).trans (by simp)
  have hpos : 0 < (facetDiff f g).card := by
    rw [Finset.card_pos]
    by_contra hemp
    push Not at hemp
    apply hne
    apply Subtype.ext
    funext k
    by_contra hk
    have hmem : k ∈ facetDiff f g := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty k hmem
  omega

lemma lorentzInner_facetNormal (f g : Facet) :
    lorentzInner (facetNormal f) (facetNormal g) = 1 - ((facetDiff f g).card : ℝ) / 2 := by
  simp only [lorentzInner, facetNormal, Fin.cons_zero, Fin.cons_succ]
  have hterm : ∀ k : Fin 5,
      (bSign (f.1 k) / 2) * (bSign (g.1 k) / 2) =
        (1 : ℝ) / 4 - if f.1 k ≠ g.1 k then (1 : ℝ) / 2 else 0 := fun k => by
    cases hfk : f.1 k <;> cases hgk : g.1 k <;> norm_num [bSign]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have h1 : ∑ _k : Fin 5, ((1 : ℝ) / 4) = 5 / 4 := by norm_num
  have h2 : ∑ k : Fin 5, (if f.1 k ≠ g.1 k then (1 : ℝ) / 2 else 0) =
      ((facetDiff f g).card : ℝ) / 2 := by
    rw [← Finset.sum_filter]
    change ∑ _k ∈ facetDiff f g, ((1 : ℝ) / 2) = _
    simp [div_eq_mul_inv]
  rw [h1, h2]
  ring

/-- Two distinct facets of `P₅` are adjacent (orthogonal) iff they differ in exactly 2 signs. -/
def facetAdj (f g : Facet) : Prop := (facetDiff f g).card = 2

instance instDecidableFacetAdj (f g : Facet) : Decidable (facetAdj f g) :=
  inferInstanceAs (Decidable ((facetDiff f g).card = 2))

lemma facetAdj_symm {f g : Facet} (h : facetAdj f g) : facetAdj g f := by
  have heq : facetDiff g f = facetDiff f g := by
    ext k; simp [facetDiff, ne_comm]
  unfold facetAdj at *; rw [heq]; exact h

lemma facetAdj_irrefl (f : Facet) : ¬facetAdj f f := by
  unfold facetAdj
  have : facetDiff f f = ∅ := by ext k; simp [facetDiff]
  rw [this]; norm_num

lemma lorentzInner_eq_zero_of_adj {f g : Facet} (h : facetAdj f g) :
    lorentzInner (facetNormal f) (facetNormal g) = 0 := by
  rw [lorentzInner_facetNormal, h]; norm_num

lemma sum_lorentzInner_neg_of_not_adj {f g : Facet} (hne : f ≠ g) (hn : ¬facetAdj f g)
    (x : HyperbolicSpace5) :
    lorentzInner (facetNormal f) x.1 + lorentzInner (facetNormal g) x.1 < 0 := by
  have hc4 : (facetDiff f g).card = 4 := (facetDiff_card_cases hne).resolve_left hn
  have hcomp : (Finset.univ \ facetDiff f g).card = 1 := by
    have hsub : facetDiff f g ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hsub, hc4]; simp
  obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp hcomp
  have hsame : f.1 k₀ = g.1 k₀ := by
    have hm : k₀ ∈ Finset.univ \ facetDiff f g := by rw [hk₀]; exact Finset.mem_singleton_self k₀
    simp only [Finset.mem_sdiff, facetDiff, Finset.mem_filter, Finset.mem_univ, true_and,
      not_not] at hm
    exact hm
  have hdiff : ∀ k : Fin 5, k ≠ k₀ → f.1 k ≠ g.1 k := by
    intro k hk
    by_contra hfg
    have hm : k ∈ Finset.univ \ facetDiff f g := by
      simp [facetDiff, hfg]
    rw [hk₀, Finset.mem_singleton] at hm
    exact hk hm
  rw [← lorentzInner_add_left]
  have hadd0 : (facetNormal f + facetNormal g) 0 = 1 := by
    simp only [Pi.add_apply, facetNormal, Fin.cons_zero]; norm_num
  have hadds : ∀ k : Fin 5, (facetNormal f + facetNormal g) k.succ =
      if k = k₀ then bSign (f.1 k₀) else 0 := by
    intro k
    simp only [Pi.add_apply, facetNormal, Fin.cons_succ]
    by_cases hk : k = k₀
    · subst hk; rw [if_pos rfl, ← hsame]; ring
    · rw [if_neg hk]
      have hne' := hdiff k hk
      cases h1 : f.1 k <;> cases h2 : g.1 k
      · exact absurd (h1.trans h2.symm) hne'
      · norm_num [bSign]
      · norm_num [bSign]
      · exact absurd (h1.trans h2.symm) hne'
  simp only [lorentzInner, hadd0, one_mul, hadds, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  have habs := hyp_abs_coord_lt_x0 x k₀
  rw [abs_lt] at habs
  cases f.1 k₀ <;> simp [bSign] <;> linarith

/-- Hyperbolic reflection across facet `f`. -/
noncomputable def facetReflMap (f : Facet) : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun x := x - (2 * lorentzInner (facetNormal f) x) • facetNormal f
  map_add' x y := by
    rw [lorentzInner_add_right]; ext k; simp [Pi.sub_apply, Pi.add_apply]; ring
  map_smul' c x := by
    rw [lorentzInner_smul_right]; ext k; simp [Pi.sub_apply]; ring

lemma facetReflMap_invol (f : Facet) (x : Fin 6 → ℝ) :
    facetReflMap f (facetReflMap f x) = x := by
  simp only [facetReflMap, LinearMap.coe_mk, AddHom.coe_mk, lorentzInner_sub_right,
    lorentzInner_smul_right, facetNormal_self]
  ext k; simp; ring

lemma facetReflMap_lorentz (f : Facet) (x y : Fin 6 → ℝ) :
    lorentzInner (facetReflMap f x) (facetReflMap f y) = lorentzInner x y := by
  simp only [facetReflMap, LinearMap.coe_mk, AddHom.coe_mk, lorentzInner_sub_left,
    lorentzInner_sub_right, lorentzInner_smul_left, lorentzInner_smul_right, facetNormal_self]
  rw [lorentzInner_comm x (facetNormal f)]
  ring

noncomputable def facetRefl (f : Facet) : OPlus51 :=
  let e : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ) :=
    LinearEquiv.ofInvolutive (facetReflMap f) (facetReflMap_invol f)
  ⟨e, oplus_orthochronous_of_base e (facetReflMap_lorentz f) (by
    change 0 < facetReflMap f (Fin.cons 1 0) 0
    simp [facetReflMap, lorentzInner, facetNormal]
    norm_num)⟩

lemma facetRefl_apply (f : Facet) (x : Fin 6 → ℝ) :
    (facetRefl f).1 x = x - (2 * lorentzInner (facetNormal f) x) • facetNormal f := rfl

@[local simp] lemma facetRefl_mul_self (f : Facet) : facetRefl f * facetRefl f = 1 := by
  apply Subtype.ext; apply LinearEquiv.ext; exact facetReflMap_invol f

@[local simp] lemma facetRefl_inv (f : Facet) : (facetRefl f)⁻¹ = facetRefl f :=
  inv_eq_of_mul_eq_one_right (facetRefl_mul_self f)

lemma facetRefl_comm {f g : Facet} (h : facetAdj f g) :
    facetRefl f * facetRefl g = facetRefl g * facetRefl f := by
  have hfg := lorentzInner_eq_zero_of_adj h
  have hgf : lorentzInner (facetNormal g) (facetNormal f) = 0 := by
    rw [lorentzInner_comm]; exact hfg
  apply Subtype.ext; apply LinearEquiv.ext; intro x
  change facetReflMap f (facetReflMap g x) = facetReflMap g (facetReflMap f x)
  simp only [facetReflMap, LinearMap.coe_mk, AddHom.coe_mk, lorentzInner_sub_right,
    lorentzInner_smul_right, hfg, hgf, mul_zero, sub_zero]
  ext k; simp; ring

lemma facetRefl_normal_self (f : Facet) :
    (facetRefl f).1 (facetNormal f) = -facetNormal f := by
  rw [facetRefl_apply, facetNormal_self]; ext k; simp; ring

lemma facetRefl_normal_of_adj {f g : Facet} (h : facetAdj f g) :
    (facetRefl f).1 (facetNormal g) = facetNormal g := by
  rw [facetRefl_apply, lorentzInner_eq_zero_of_adj h]; simp

lemma facetRefl_fix_of_zero {f : Facet} {x : HyperbolicSpace5}
    (h : lorentzInner (facetNormal f) x.1 = 0) : hypAct (facetRefl f) x = x := by
  apply Subtype.ext; change (facetRefl f).1 x.1 = x.1
  rw [facetRefl_apply, h]; simp

/-- The right-angled hyperbolic 5-polytope `P₅` and its reflection group `W ≤ O⁺(5, 1)`. -/
def P5 : Set HyperbolicSpace5 :=
  {x : HyperbolicSpace5 | ∀ f : Facet, lorentzInner (facetNormal f) x.1 ≤ 0}

lemma isClosed_P5 : IsClosed P5 := by
  have : P5 = ⋂ f : Facet, {x : HyperbolicSpace5 | lorentzInner (facetNormal f) x.1 ≤ 0} := by
    ext x; simp [P5]
  rw [this]
  refine isClosed_iInter fun f => isClosed_le ?_ continuous_const
  unfold lorentzInner
  refine Continuous.add ?_ (continuous_finsetSum Finset.univ fun i _ => ?_)
  · exact (continuous_const.mul ((continuous_apply 0).comp continuous_subtype_val)).neg
  · exact continuous_const.mul ((continuous_apply i.succ).comp continuous_subtype_val)

instance instBorelSpaceHyperbolicSpace5 : BorelSpace HyperbolicSpace5 :=
  Subtype.borelSpace _

lemma measurableSet_P5 : MeasurableSet P5 := isClosed_P5.measurableSet

lemma basePt_lorentz (f : Facet) : lorentzInner (facetNormal f) basePt.1 = -(1 / 2) := by
  simp [lorentzInner, facetNormal, basePt]

lemma basePt_mem_P5 : basePt ∈ P5 := fun f => by rw [basePt_lorentz]; norm_num

def reflGroup : Subgroup OPlus51 :=
  Subgroup.closure (Set.range facetRefl)

/-! ## Section 2: Integrality on `D₆⁺`, proper discontinuity, and tiling of `ℍ⁵` -/

/-- The even-coordinate-sum lattice `D₆⁺ ⊂ ℝ⁶`. -/
def inD6Plus (x : Fin 6 → ℝ) : Prop :=
  ∃ z : Fin 6 → ℤ, (∀ k, x k = (z k : ℝ)) ∧ (∑ k : Fin 6, z k) % 2 = 0

lemma facetRefl_mem_D6Plus (f : Facet) {x : Fin 6 → ℝ} (hx : inD6Plus x) :
    inD6Plus ((facetRefl f).1 x) := by
  rcases hx with ⟨z, hz, hev⟩
  let s : Fin 5 → ℤ := fun k => if f.1 k then 1 else -1
  let v : Fin 6 → ℤ := Fin.cons 1 s
  have hvs : ∀ k : Fin 5, (s k : ℝ) = bSign (f.1 k) := fun k => by
    simp only [s, bSign]; cases f.1 k <;> simp
  let ip2 : ℤ := -z 0 + ∑ k : Fin 5, s k * z k.succ
  have hip2_even : ip2 % 2 = 0 := by
    have hmod : ∀ k : Fin 5, (s k * z k.succ) % 2 = z k.succ % 2 := fun k => by
      simp only [s]; cases f.1 k
      · simp
      · simp
    have hsum : (∑ k : Fin 5, s k * z k.succ) % 2 = (∑ k : Fin 5, z k.succ) % 2 := by
      rw [Finset.sum_int_mod, Finset.sum_congr rfl fun k _ => hmod k, ← Finset.sum_int_mod]
    have htot : ∑ k : Fin 6, z k = z 0 + ∑ k : Fin 5, z k.succ := Fin.sum_univ_succ z
    omega
  let m : ℤ := ip2 / 2
  have hm : 2 * m = ip2 := by omega
  have hip_real : 2 * lorentzInner (facetNormal f) x = (ip2 : ℝ) := by
    simp only [lorentzInner, facetNormal, Fin.cons_zero, Fin.cons_succ, hz, ← hvs, ip2]
    push_cast
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨fun k => z k - m * v k, fun k => ?_, ?_⟩
  · rw [facetRefl_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hip_real]
    have hmr : (ip2 : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hm.symm
    rw [hmr, hz k]
    refine Fin.cases ?_ (fun i => ?_) k
    · simp [facetNormal, v]; ring
    · simp [facetNormal, v, ← hvs i]; ring
  · have hv_even : (∑ k : Fin 6, v k) % 2 = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [v, Fin.cons_zero, Fin.cons_succ, s]
      have h1 : ∀ k : Fin 5, (if f.1 k = true then (1 : ℤ) else -1) % 2 = 1 := fun k => by
        cases f.1 k <;> norm_num
      have h2 : (∑ k : Fin 5, if f.1 k = true then (1 : ℤ) else -1) % 2 = 1 := by
        rw [Finset.sum_int_mod]
        simp [h1]
      omega
    have hsub : ∑ k : Fin 6, (z k - m * v k) = (∑ k, z k) - m * ∑ k, v k := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hsub]
    have hmv : (m * ∑ k : Fin 6, v k) % 2 = 0 := by
      rw [Int.mul_emod, hv_even, mul_zero]; rfl
    omega

lemma reflGroup_preserves_D6Plus {g : OPlus51} (hg : g ∈ reflGroup) :
    ∀ x, inD6Plus x → inD6Plus (g.1 x) := by
  have hboth : (∀ x, inD6Plus x → inD6Plus (g.1 x)) ∧
      (∀ x, inD6Plus x → inD6Plus (g⁻¹.1 x)) := by
    refine Subgroup.closure_induction
      (p := fun g _ => (∀ x, inD6Plus x → inD6Plus (g.1 x)) ∧
        (∀ x, inD6Plus x → inD6Plus (g⁻¹.1 x)))
      ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨f, rfl⟩
      exact ⟨fun _ hx => facetRefl_mem_D6Plus f hx,
        fun _ hx => by rw [facetRefl_inv]; exact facetRefl_mem_D6Plus f hx⟩
    · exact ⟨fun _ hx => hx, fun _ hx => hx⟩
    · intro a b _ _ ha hb
      exact ⟨fun _ hx => ha.1 _ (hb.1 _ hx),
        fun _ hx => by rw [mul_inv_rev]; exact hb.2 _ (ha.2 _ hx)⟩
    · intro a _ ha
      exact ⟨ha.2, fun _ hx => by rw [inv_inv]; exact ha.1 _ hx⟩
  exact hboth.1

lemma reflGroup_two_mul_entry_int {g : OPlus51} (hg : g ∈ reflGroup) (j k : Fin 6) :
    ∃ n : ℤ, g.1 (Pi.single j 1) k = (n : ℝ) / 2 := by
  have h2 : inD6Plus (Pi.single j (2 : ℝ)) := by
    refine ⟨Pi.single j 2, fun i => ?_, ?_⟩
    · by_cases hij : i = j <;> simp [hij]
    · simp
  rcases reflGroup_preserves_D6Plus hg _ h2 with ⟨z, hz, _⟩
  refine ⟨z k, ?_⟩
  have hlin : g.1 (Pi.single j (2 : ℝ)) k = 2 * g.1 (Pi.single j 1) k := by
    rw [show Pi.single j (2 : ℝ) = (2 : ℝ) • Pi.single j (1 : ℝ) by
      ext i; by_cases hij : i = j <;> simp [hij], map_smul, Pi.smul_apply, smul_eq_mul]
  linarith [hz k]

lemma oplus_entry_bound (g : OPlus51) {x : HyperbolicSpace5} {R : ℝ}
    (hR : 1 ≤ R) (hx : x.1 0 ≤ R) (hgx : (hypAct g x).1 0 ≤ R) (j k : Fin 6) :
    |g.1 (Pi.single j 1) k| ≤ 4 * R ^ 2 := by
  -- First bound (g e₀)₀ using x₀ ≤ R and (g x)₀ ≤ R:
  have hge0_pos : 0 < g.1 basePt.1 0 := g.2.2.1 basePt
  have hge0_bound : g.1 basePt.1 0 ≤ 2 * R ^ 2 := by
    let u : HyperbolicSpace5 := hypAct g basePt
    let v : HyperbolicSpace5 := hypAct g x
    have hcs :
        (∑ i : Fin 5, u.1 i.succ * v.1 i.succ) ^ 2 ≤
          (∑ i : Fin 5, u.1 i.succ ^ 2) * ∑ i : Fin 5, v.1 i.succ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin 5 => u.1 i.succ)
        (fun i : Fin 5 => v.1 i.succ)
    have hu := hyp_x0_sq u
    have hv := hyp_x0_sq v
    have hinner : -lorentzInner (g.1 basePt.1) (g.1 x.1) = x.1 0 := by
      rw [g.2.1]; simp [basePt, lorentzInner]
    have hL : -lorentzInner u.1 v.1 = u.1 0 * v.1 0 - ∑ i : Fin 5, u.1 i.succ * v.1 i.succ := by
      simp only [lorentzInner]; ring
    have hLle : -lorentzInner u.1 v.1 ≤ R := by
      change -lorentzInner (g.1 basePt.1) (g.1 x.1) ≤ R; linarith
    have hv1 : 1 ≤ v.1 0 := hyp_one_le_x0 v
    have hL1 : 1 ≤ -lorentzInner u.1 v.1 := by linarith [lorentzInner_neg_of_hyp u v]
    set L := -lorentzInner u.1 v.1
    have hquad : (u.1 0 * v.1 0 - L) ^ 2 ≤ (u.1 0 ^ 2 - 1) * (v.1 0 ^ 2 - 1) := by
      have : u.1 0 * v.1 0 - L = ∑ i : Fin 5, u.1 i.succ * v.1 i.succ := by linarith
      rw [this]; nlinarith
    have hexp : (u.1 0 - L * v.1 0) ^ 2 ≤ (L ^ 2 - 1) * (v.1 0 ^ 2 - 1) := by nlinarith
    have hlt2 : (L ^ 2 - 1) * (v.1 0 ^ 2 - 1) ≤ (L * v.1 0) ^ 2 := by
      nlinarith [sq_nonneg L, sq_nonneg (v.1 0)]
    have hub : u.1 0 ≤ 2 * (L * v.1 0) := by
      nlinarith [mul_pos (by linarith : 0 < L) v.2.2]
    have hLv : L * v.1 0 ≤ R ^ 2 := by
      have : v.1 0 ≤ R := hgx
      nlinarith
    change u.1 0 ≤ 2 * R ^ 2
    linarith
  have hbe0 : basePt.1 = Pi.single 0 1 := by
    ext m; refine Fin.cases ?_ (fun i => ?_) m <;> simp [basePt]
  have hR2 : 1 ≤ 2 * R ^ 2 := by nlinarith
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [← hbe0]
    refine Fin.cases ?_ (fun m => ?_) k
    · rw [abs_of_pos hge0_pos]; nlinarith
    · have hlt := hyp_abs_coord_lt_x0 (hypAct g basePt) m
      change |g.1 basePt.1 m.succ| < g.1 basePt.1 0 at hlt
      nlinarith
  · set w := g.1 (Pi.single i.succ 1)
    set u := g.1 basePt.1
    have hww : lorentzInner w w = 1 := by
      rw [g.2.1]; simp [lorentzInner, Pi.single_apply, Fin.succ_inj]
    have huw : lorentzInner u w = 0 := by
      rw [g.2.1, hbe0]; simp [lorentzInner, Pi.single_apply]
    have huu : lorentzInner u u = -1 := (g.2.1 _ _).trans basePt.2.1
    have hcs :
        (∑ m : Fin 5, u m.succ * w m.succ) ^ 2 ≤
          (∑ m : Fin 5, u m.succ ^ 2) * ∑ m : Fin 5, w m.succ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun m : Fin 5 => u m.succ)
        (fun m : Fin 5 => w m.succ)
    have h1 : u 0 * w 0 = ∑ m : Fin 5, u m.succ * w m.succ := by
      simp only [lorentzInner] at huw; linarith
    have h2 : ∑ m : Fin 5, u m.succ ^ 2 = u 0 ^ 2 - 1 := by
      simp only [lorentzInner, ← sq] at huu; linarith
    have h3 : ∑ m : Fin 5, w m.succ ^ 2 = 1 + w 0 ^ 2 := by
      simp only [lorentzInner, ← sq] at hww; linarith
    have hw0_sq : w 0 ^ 2 ≤ u 0 ^ 2 - 1 := by
      have : (u 0 * w 0) ^ 2 ≤ (u 0 ^ 2 - 1) * (1 + w 0 ^ 2) := by rw [h1, ← h2, ← h3]; exact hcs
      nlinarith
    have hwsum : ∑ m : Fin 5, w m.succ ^ 2 ≤ u 0 ^ 2 := by linarith
    have hu_le : u 0 ≤ 2 * R ^ 2 := hge0_bound
    have h4 : (2 * R ^ 2) ^ 2 ≤ (4 * R ^ 2) ^ 2 := by nlinarith
    refine Fin.cases ?_ (fun m => ?_) k
    · have : |w 0| ^ 2 ≤ (4 * R ^ 2) ^ 2 := by rw [sq_abs]; nlinarith
      nlinarith [abs_nonneg (w 0)]
    · have hm : w m.succ ^ 2 ≤ ∑ r : Fin 5, w r.succ ^ 2 :=
        Finset.single_le_sum (fun r _ => sq_nonneg (w r.succ)) (Finset.mem_univ m)
      have : |w m.succ| ^ 2 ≤ (4 * R ^ 2) ^ 2 := by rw [sq_abs]; nlinarith
      nlinarith [abs_nonneg (w m.succ)]

lemma reflGroup_finite_of_bound {R : ℝ} (hR : 1 ≤ R) (x : HyperbolicSpace5) (hx : x.1 0 ≤ R) :
    {g : OPlus51 | g ∈ reflGroup ∧ (hypAct g x).1 0 ≤ R}.Finite := by
  let N : ℕ := Nat.ceil (8 * R ^ 2)
  let B : Set (Fin 6 → Fin 6 → ℤ) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-(N : ℤ)) (N : ℤ)
  have hBfin : B.Finite := Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _
  let S := {g : OPlus51 | g ∈ reflGroup ∧ (hypAct g x).1 0 ≤ R}
  have hex : ∀ g : S, ∃ M ∈ B, ∀ j k, g.1.1 (Pi.single j 1) k = (M j k : ℝ) / 2 := by
    rintro ⟨g, hg, hgx⟩
    choose M hM using fun j k => reflGroup_two_mul_entry_int hg j k
    refine ⟨M, fun j _ k _ => ?_, hM⟩
    have hb := oplus_entry_bound g hR hx hgx j k
    rw [hM j k, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hb
    have hN : 8 * R ^ 2 ≤ (N : ℝ) := Nat.le_ceil _
    have habs : |(M j k : ℝ)| ≤ (N : ℝ) := by linarith
    have habsZ : |M j k| ≤ (N : ℤ) := by exact_mod_cast habs
    exact abs_le.mp habsZ
  choose F hFB hFM using hex
  have hinj : Function.Injective F := by
    rintro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ hF
    apply Subtype.ext; apply Subtype.ext; apply LinearEquiv.ext; intro v
    have hv : v = ∑ j : Fin 6, v j • Pi.single j (1 : ℝ) := by
      ext k; simp [Pi.single_apply]
    rw [hv, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul]; congr 1; ext k
    rw [hFM ⟨g₁, hg₁⟩ j k, hFM ⟨g₂, hg₂⟩ j k, congrFun (congrFun hF j) k]
  have : Finite B := hBfin.to_subtype
  have : Finite S := Finite.of_injective (fun s : S => (⟨F s, hFB s⟩ : B))
    fun _ _ h => hinj (congrArg Subtype.val h)
  exact Set.toFinite S

lemma reflGroup_properly_discontinuous (Γ : Subgroup OPlus51) (hΓ : Γ ≤ reflGroup)
    (K : Set HyperbolicSpace5) (hK : IsCompact K) :
    {g : Γ | (hypAct g.1 '' K) ∩ K ≠ ∅}.Finite := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  have hcont : Continuous (fun x : HyperbolicSpace5 => x.1 0) :=
    (continuous_apply 0).comp continuous_subtype_val
  obtain ⟨x_max, hx_max, hmax⟩ := hK.exists_isMaxOn hKne hcont.continuousOn
  let R : ℝ := max 1 (x_max.1 0)
  have hR : 1 ≤ R := le_max_left _ _
  have hKR : ∀ x ∈ K, x.1 0 ≤ R := fun x hx => (hmax hx).trans (le_max_right _ _)
  -- Any g with g(K) ∩ K ≠ ∅ takes some x ∈ K to y ∈ K, so (g e₀)₀ ≤ 2 R²!
  have hfin0 := reflGroup_finite_of_bound (show 1 ≤ 4 * R ^ 2 by nlinarith) basePt
    (by simp [basePt]; nlinarith)
  refine (hfin0.preimage (Subtype.val_injective.injOn)).subset ?_
  rintro ⟨g, hgΓ⟩ hne
  have hne' : (hypAct g '' K ∩ K).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
  rcases hne' with ⟨_, ⟨x, hxK, rfl⟩, hyK⟩
  exact ⟨hΓ hgΓ, by
    have hb := oplus_entry_bound g hR (hKR x hxK) (hKR _ hyK) 0 0
    have hbe0 : basePt.1 = Pi.single 0 1 := by
      ext m; refine Fin.cases ?_ (fun _ => ?_) m <;> simp [basePt]
    change g.1 basePt.1 0 ≤ 4 * R ^ 2
    rw [hbe0]
    exact (le_abs_self _).trans hb⟩

/-- Every `reflGroup`-orbit in `ℍ⁵` intersects `P₅`. -/
lemma exists_reflGroup_mem_P5 (x : HyperbolicSpace5) :
    ∃ g ∈ reflGroup, hypAct g x ∈ P5 := by
  let R : ℝ := max 1 (x.1 0)
  let S : Set OPlus51 := {g | g ∈ reflGroup ∧ (hypAct g x).1 0 ≤ R}
  have hSfin : S.Finite := reflGroup_finite_of_bound (le_max_left _ _) x (le_max_right _ _)
  have hSne : S.Nonempty := ⟨1, reflGroup.one_mem, le_max_right _ _⟩
  obtain ⟨g, ⟨hgW, hgxR⟩, hmin⟩ :=
    hSfin.exists_minimalFor (fun g : OPlus51 => (hypAct g x).1 0) S hSne
  refine ⟨g, hgW, fun f => ?_⟩
  by_contra hpos
  push Not at hpos
  let g' : OPlus51 := facetRefl f * g
  have hg'0 : (hypAct g' x).1 0 = (hypAct g x).1 0 - lorentzInner (facetNormal f) (hypAct g x).1 := by
    change (facetRefl f).1 (g.1 x.1) 0 = g.1 x.1 0 - lorentzInner (facetNormal f) (g.1 x.1)
    rw [facetRefl_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp only [facetNormal, Fin.cons_zero]
    ring
  have hlt : (hypAct g' x).1 0 < (hypAct g x).1 0 := by linarith
  have hg'S : g' ∈ S :=
    ⟨reflGroup.mul_mem (Subgroup.subset_closure ⟨f, rfl⟩) hgW, hlt.le.trans hgxR⟩
  have hle := hmin hg'S hlt.le
  linarith

/-! ## Section 3: Right-angled Coxeter group isomorphism, stabilizers, and torsion-free `Γ` -/

/-- A word in `Facet` is RACG-reduced if no two equal letters are separated solely by commuting
letters. -/
def RacgReduced (w : List Facet) : Prop :=
  ∀ (p : List Facet) (f : Facet) (m : List Facet) (q : List Facet),
    w = p ++ (f :: m) ++ (f :: q) → ¬(∀ a ∈ m, facetAdj f a)

lemma racgReduced_cons_tail {f : Facet} {w : List Facet} (h : RacgReduced (f :: w)) :
    RacgReduced w := fun p a m q hw => by
  have := h (f :: p) a m q (by simp [hw, List.cons_append, List.append_assoc])
  exact this

lemma racgReduced_suffix {u v : List Facet} (h : RacgReduced (u ++ v)) :
    RacgReduced v := fun p a m q hv =>
  h (u ++ p) a m q (by simp [hv, List.append_assoc])

noncomputable def wordEval : List Facet → OPlus51
  | [] => 1
  | f :: w => facetRefl f * wordEval w

@[local simp] lemma wordEval_append (u v : List Facet) :
    wordEval (u ++ v) = wordEval u * wordEval v := by
  induction u with
  | nil => simp [wordEval]
  | cons f u ih => simp [wordEval, ih, mul_assoc]

lemma wordEval_fix_normal {f : Facet} {p : List Facet} (hp : ∀ a ∈ p, facetAdj f a) :
    (wordEval p).1 (facetNormal f) = facetNormal f := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have ha : facetAdj a f := facetAdj_symm (hp a List.mem_cons_self)
    have hp' : ∀ b ∈ p, facetAdj f b := fun b hb => hp b (List.mem_cons_of_mem a hb)
    change (facetRefl a).1 ((wordEval p).1 (facetNormal f)) = facetNormal f
    rw [ih hp', facetRefl_normal_of_adj ha]

lemma lorentzInner_wordEval_of_adj {f : Facet} {p : List Facet}
    (hp : ∀ a ∈ p, facetAdj f a) (y : Fin 6 → ℝ) :
    lorentzInner (facetNormal f) ((wordEval p).1 y) = lorentzInner (facetNormal f) y := by
  have h1 := (wordEval p).2.1 (facetNormal f) y
  rw [wordEval_fix_normal hp] at h1
  exact h1

/-- Key ping-pong inequality for RACG-reduced words acting on `P₅`. -/
lemma racg_head_lorentz :
    ∀ (n : ℕ) (f : Facet) (w : List Facet),
      w.length ≤ n → RacgReduced (f :: w) →
      ∀ x ∈ P5,
        0 ≤ lorentzInner (facetNormal f) (hypAct (wordEval (f :: w)) x).1 ∧
          (lorentzInner (facetNormal f) x.1 < 0 →
            0 < lorentzInner (facetNormal f) (hypAct (wordEval (f :: w)) x).1)
  | 0, f, w, hlen, _, x, hx => by
    have hw : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hw
    have hval : lorentzInner (facetNormal f) (hypAct (wordEval [f]) x).1 =
        -lorentzInner (facetNormal f) x.1 := by
      change lorentzInner (facetNormal f) ((facetRefl f).1 x.1) = _
      have := (facetRefl f).2.1 (facetNormal f) x.1
      rw [facetRefl_normal_self] at this
      rw [← this, show -facetNormal f = (-1 : ℝ) • facetNormal f by ext; simp,
        lorentzInner_smul_left]; ring
    rw [hval]
    exact ⟨by linarith [hx f], fun hlt => by linarith⟩
  | n + 1, f, w, hlen, hred, x, hx => by
    by_cases hall : ∀ a ∈ w, facetAdj f a
    · have hval : lorentzInner (facetNormal f) (hypAct (wordEval (f :: w)) x).1 =
          -lorentzInner (facetNormal f) x.1 := by
        change lorentzInner (facetNormal f) ((facetRefl f).1 ((wordEval w).1 x.1)) = _
        have h1 := (facetRefl f).2.1 (facetNormal f) ((wordEval w).1 x.1)
        rw [facetRefl_normal_self,
          show -facetNormal f = (-1 : ℝ) • facetNormal f by ext; simp,
          lorentzInner_smul_left] at h1
        have h2 := lorentzInner_wordEval_of_adj hall x.1
        linarith
      rw [hval]
      exact ⟨by linarith [hx f], fun hlt => by linarith⟩
    · -- Split w = p ++ (k :: q) at the FIRST element k with ¬facetAdj f k!
      have hsplit : ∃ (p : List Facet) (k : Facet) (q : List Facet),
          w = p ++ (k :: q) ∧ (∀ a ∈ p, facetAdj f a) ∧ ¬facetAdj f k := by
        clear hred hlen
        induction w with
        | nil => exact absurd (fun _ h => nomatch h) hall
        | cons a u ih =>
          by_cases ha : facetAdj f a
          · have hnu : ¬∀ b ∈ u, facetAdj f b := fun hu =>
              hall fun b hb => by
                rcases List.mem_cons.mp hb with rfl | hbu
                · exact ha
                · exact hu b hbu
            rcases ih hnu with ⟨p, k, q, rfl, hp, hk⟩
            exact ⟨a :: p, k, q, rfl, fun b hb => by
              rcases List.mem_cons.mp hb with rfl | hbp
              · exact ha
              · exact hp b hbp, hk⟩
          · exact ⟨[], a, u, rfl, fun _ h => False.elim (List.not_mem_nil h), ha⟩
      rcases hsplit with ⟨p, k, q, rfl, hp, hnk⟩
      have hkf : f ≠ k := by
        rintro rfl
        exact hred [] f p q (by simp) hp
      have hqlen : q.length ≤ n := by
        simp only [List.length_append, List.length_cons] at hlen; omega
      have hkq_red : RacgReduced (k :: q) :=
        racgReduced_suffix (u := f :: p) (v := k :: q) (by simpa using hred)
      have hk_nn : 0 ≤ lorentzInner (facetNormal k) (hypAct (wordEval (k :: q)) x).1 :=
        (racg_head_lorentz n k q hqlen hkq_red x hx).1
      have hsum := sum_lorentzInner_neg_of_not_adj hkf hnk (hypAct (wordEval (k :: q)) x)
      have hf_neg : lorentzInner (facetNormal f) (hypAct (wordEval (k :: q)) x).1 < 0 := by
        linarith
      have hpw : lorentzInner (facetNormal f) (hypAct (wordEval (p ++ k :: q)) x).1 =
          lorentzInner (facetNormal f) (hypAct (wordEval (k :: q)) x).1 := by
        rw [wordEval_append]
        exact lorentzInner_wordEval_of_adj hp _
      have hfinal : lorentzInner (facetNormal f) (hypAct (wordEval (f :: (p ++ k :: q))) x).1 =
          -lorentzInner (facetNormal f) (hypAct (wordEval (p ++ k :: q)) x).1 := by
        change lorentzInner (facetNormal f) ((facetRefl f).1 ((wordEval (p ++ k :: q)).1 x.1)) =
          -lorentzInner (facetNormal f) ((wordEval (p ++ k :: q)).1 x.1)
        have h1 := (facetRefl f).2.1 (facetNormal f) ((wordEval (p ++ k :: q)).1 x.1)
        rw [facetRefl_normal_self,
          show -facetNormal f = (-1 : ℝ) • facetNormal f by ext; simp,
          lorentzInner_smul_left] at h1
        linarith
      have hpos : 0 < lorentzInner (facetNormal f) (hypAct (wordEval (f :: (p ++ k :: q))) x).1 := by
        linarith
      exact ⟨hpos.le, fun _ => hpos⟩

/-- Relations of the abstract right-angled Coxeter group of `P₅`. -/
def racgRels : Set (FreeGroup Facet) :=
  {r | (∃ f : Facet, r = FreeGroup.of f * FreeGroup.of f) ∨
    (∃ f g : Facet, facetAdj f g ∧
      r = FreeGroup.of f * FreeGroup.of g * FreeGroup.of f * FreeGroup.of g)}

abbrev RacgGroup : Type := PresentedGroup racgRels

def racgGen (f : Facet) : RacgGroup := PresentedGroup.of f

lemma racgGen_mul_self (f : Facet) : racgGen f * racgGen f = 1 := by
  change PresentedGroup.mk racgRels (FreeGroup.of f * FreeGroup.of f) = 1
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Or.inl ⟨f, rfl⟩))

lemma racgGen_inv (f : Facet) : (racgGen f)⁻¹ = racgGen f :=
  inv_eq_of_mul_eq_one_right (racgGen_mul_self f)

lemma racgGen_comm {f g : Facet} (h : facetAdj f g) :
    racgGen f * racgGen g = racgGen g * racgGen f := by
  have hrel : racgGen f * racgGen g * racgGen f * racgGen g = 1 := by
    change PresentedGroup.mk racgRels _ = 1
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Or.inr ⟨f, g, h, rfl⟩))
  calc
    racgGen f * racgGen g
        = (racgGen f * racgGen g * racgGen f * racgGen g) * (racgGen g * racgGen f) := by
          rw [mul_assoc (racgGen f * racgGen g * racgGen f) (racgGen g) _,
            ← mul_assoc (racgGen g) (racgGen g) (racgGen f), racgGen_mul_self, one_mul,
            mul_assoc (racgGen f * racgGen g) (racgGen f) (racgGen f), racgGen_mul_self, mul_one]
    _ = racgGen g * racgGen f := by rw [hrel, one_mul]

def racgWord : List Facet → RacgGroup
  | [] => 1
  | f :: w => racgGen f * racgWord w

@[local simp] lemma racgWord_append (u v : List Facet) :
    racgWord (u ++ v) = racgWord u * racgWord v := by
  induction u with
  | nil => simp [racgWord]
  | cons f u ih => simp [racgWord, ih, mul_assoc]

lemma racgWord_comm_list {f : Facet} {m : List Facet} (hm : ∀ a ∈ m, facetAdj f a) :
    racgGen f * racgWord m = racgWord m * racgGen f := by
  induction m with
  | nil => simp [racgWord]
  | cons a m ih =>
    simp only [racgWord, ← mul_assoc]
    rw [racgGen_comm (hm a List.mem_cons_self), mul_assoc,
      ih fun b hb => hm b (List.mem_cons_of_mem a hb), ← mul_assoc]

lemma exists_racgReduced_word (x : RacgGroup) :
    ∃ w : List Facet, RacgReduced w ∧ racgWord w = x := by
  have hgen : ∃ w : List Facet, racgWord w = x := by
    refine QuotientGroup.induction_on x fun y => ?_
    refine FreeGroup.induction_on (C := fun y => ∃ w, racgWord w = PresentedGroup.mk racgRels y)
      y ⟨[], rfl⟩ (fun f => ⟨[f], by change racgGen f * 1 = racgGen f; exact mul_one _⟩)
      (fun f _ => ⟨[f], by
        change racgGen f * 1 = (racgGen f)⁻¹
        rw [mul_one, racgGen_inv]⟩) ?_
    rintro a b ⟨wa, hwa⟩ ⟨wb, hwb⟩
    exact ⟨wa ++ wb, by rw [racgWord_append, hwa, hwb]; rfl⟩
  suffices ∀ n : ℕ, ∀ w : List Facet, w.length ≤ n →
      ∃ w' : List Facet, RacgReduced w' ∧ racgWord w' = racgWord w by
    rcases hgen with ⟨w, rfl⟩
    exact this w.length w le_rfl
  intro n
  induction n with
  | zero =>
    intro w hw
    refine ⟨[], fun p f m q h => ?_, ?_⟩
    · have := congrArg List.length h; simp at this
    · rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hw)]
  | succ n ih =>
    intro w hw
    by_cases hred : RacgReduced w
    · exact ⟨w, hred, rfl⟩
    · unfold RacgReduced at hred
      push Not at hred
      rcases hred with ⟨p, f, m, q, rfl, hm⟩
      let w₁ := p ++ m ++ q
      have hlen : w₁.length ≤ n := by
        simp only [w₁, List.length_append, List.length_cons] at hw ⊢; omega
      have heq : racgWord w₁ = racgWord (p ++ f :: m ++ f :: q) := by
        simp only [w₁, racgWord_append, racgWord, mul_assoc]
        congr 1
        rw [← mul_assoc (racgGen f) (racgWord m), racgWord_comm_list hm,
          mul_assoc (racgWord m) (racgGen f), ← mul_assoc (racgGen f) (racgGen f),
          racgGen_mul_self, one_mul]
      rcases ih w₁ hlen with ⟨w', hw'r, hw'e⟩
      exact ⟨w', hw'r, hw'e.trans heq⟩

noncomputable def racgToOPlus : RacgGroup →* OPlus51 :=
  PresentedGroup.toGroup (f := facetRefl) (by
    rintro r (⟨f, rfl⟩ | ⟨f, g, hadj, rfl⟩)
    · simp only [map_mul, FreeGroup.lift_apply_of, facetRefl_mul_self]
    · simp only [map_mul, FreeGroup.lift_apply_of]
      rw [mul_assoc (facetRefl f) (facetRefl g),
        facetRefl_comm (facetAdj_symm hadj), ← mul_assoc (facetRefl f),
        facetRefl_mul_self, one_mul, facetRefl_mul_self])

@[local simp] lemma racgToOPlus_gen (f : Facet) : racgToOPlus (racgGen f) = facetRefl f :=
  PresentedGroup.toGroup.of _

lemma racgToOPlus_word (w : List Facet) : racgToOPlus (racgWord w) = wordEval w := by
  induction w with
  | nil => simp [racgWord, wordEval]
  | cons f w ih => simp [racgWord, wordEval, ih]

lemma racgToOPlus_injective : Function.Injective racgToOPlus := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro z hz
  rcases exists_racgReduced_word z with ⟨w, hred, rfl⟩
  cases w with
  | nil => rfl
  | cons f u =>
    have hev : wordEval (f :: u) = 1 := by rw [← racgToOPlus_word]; exact hz
    have hpos := (racg_head_lorentz u.length f u le_rfl hred basePt basePt_mem_P5).2
      (by rw [basePt_lorentz]; norm_num)
    rw [hev, hypAct_one, basePt_lorentz] at hpos
    norm_num at hpos

lemma racgToOPlus_range : racgToOPlus.range = reflGroup := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    rcases exists_racgReduced_word z with ⟨w, hred, rfl⟩
    clear hred
    rw [racgToOPlus_word]
    induction w with
    | nil => exact reflGroup.one_mem
    | cons f u ih =>
      exact reflGroup.mul_mem (Subgroup.subset_closure ⟨f, rfl⟩) ih
  · rw [reflGroup, Subgroup.closure_le]
    rintro _ ⟨f, rfl⟩
    exact ⟨racgGen f, racgToOPlus_gen f⟩

/-- Universal homomorphism out of `RacgGroup` into any exponent-2 abelian group. -/
def racgHomZMod2 {ι : Type*} (c : Facet → ι → ZMod 2) :
    RacgGroup →* Multiplicative (ι → ZMod 2) :=
  PresentedGroup.toGroup (f := fun f => Multiplicative.ofAdd (c f)) (by
    have htwo : ∀ v : ι → ZMod 2, v + v = 0 := fun v => by
      ext i; exact CharTwo.add_self_eq_zero (v i)
    rintro r (⟨f, rfl⟩ | ⟨f, g, _, rfl⟩)
    · rw [map_mul, FreeGroup.lift_apply_of, ← ofAdd_add, htwo, ofAdd_zero]
    · simp only [map_mul, FreeGroup.lift_apply_of]
      rw [← ofAdd_add, ← ofAdd_add, ← ofAdd_add]
      have : c f + c g + c f + c g = (c f + c f) + (c g + c g) := by abel
      rw [this, htwo, htwo, add_zero, ofAdd_zero])

@[local simp] lemma racgHomZMod2_gen {ι : Type*} (c : Facet → ι → ZMod 2) (f : Facet) :
    Multiplicative.toAdd (racgHomZMod2 c (racgGen f)) = c f := by
  change Multiplicative.toAdd (PresentedGroup.toGroup _ (PresentedGroup.of f)) = c f
  rw [PresentedGroup.toGroup.of]; rfl

/-- `P₅` is a strict fundamental domain for `W`, and stabilizers in `W` of points `x ∈ P₅`
are generated by the active facet reflections `{f | ⟨u_f, x⟩ = 0}`. -/
lemma racg_P5_orbit_and_stab :
    ∀ (w : List Facet), RacgReduced w → ∀ {x y : HyperbolicSpace5},
      x ∈ P5 → y ∈ P5 → hypAct (wordEval w) x = y →
      x = y ∧ (∀ f ∈ w, lorentzInner (facetNormal f) x.1 = 0)
  | [], _, _, _, _, _, hxy => ⟨hxy, fun _ h => nomatch h⟩
  | f :: u, hred, x, y, hx, hy, hxy => by
    have hpair := racg_head_lorentz u.length f u le_rfl hred x hx
    have hfx : lorentzInner (facetNormal f) x.1 = 0 := by
      by_contra hne
      have hlt : lorentzInner (facetNormal f) x.1 < 0 := lt_of_le_of_ne (hx f) hne
      have hpos := hpair.2 hlt
      rw [hxy] at hpos
      linarith [hy f]
    have hfy : lorentzInner (facetNormal f) y.1 = 0 := by
      have hnn := hpair.1; rw [hxy] at hnn; linarith [hy f]
    have hux : hypAct (wordEval u) x = y := by
      have h1 : hypAct (facetRefl f) (hypAct (wordEval (f :: u)) x) = hypAct (facetRefl f) y :=
        congrArg (hypAct (facetRefl f)) hxy
      simp only [wordEval, ← hypAct_mul, ← mul_assoc, facetRefl_mul_self, one_mul,
        facetRefl_fix_of_zero hfy] at h1
      exact h1
    rcases racg_P5_orbit_and_stab u (racgReduced_cons_tail hred) hx hy hux with ⟨heq, hmem⟩
    exact ⟨heq, fun a ha => by
      rcases List.mem_cons.mp ha with rfl | hau
      · exact hfx
      · exact hmem a hau⟩

lemma active_facets_adj {x : HyperbolicSpace5} {f g : Facet} (hne : f ≠ g)
    (hf : lorentzInner (facetNormal f) x.1 = 0) (hg : lorentzInner (facetNormal g) x.1 = 0) :
    facetAdj f g := by
  by_contra hn
  have := sum_lorentzInner_neg_of_not_adj hne hn x
  linarith

/-- Commuting subset product in `RacgGroup` for any clique of facets. -/
lemma racgWord_mem_finset_clique :
    ∀ (w : List Facet) (A : Finset Facet),
      (∀ f ∈ A, ∀ g ∈ A, f ≠ g → facetAdj f g) →
      (∀ f ∈ w, f ∈ A) →
      ∃ S ⊆ A, racgWord w = (S.toList.map racgGen).prod
  | [], A, _, _ => ⟨∅, Finset.empty_subset A, by simp [racgWord]⟩
  | f :: u, A, hclq, hsub => by
    have hfA : f ∈ A := hsub f List.mem_cons_self
    rcases racgWord_mem_finset_clique u A hclq (fun a ha => hsub a (List.mem_cons_of_mem f ha))
      with ⟨S, hSA, hu⟩
    have hcomm_all : ∀ a ∈ S, ∀ b ∈ S, racgGen a * racgGen b = racgGen b * racgGen a := by
      intro a ha b hb
      by_cases hab : a = b
      · subst hab; rfl
      · exact racgGen_comm (hclq a (hSA ha) b (hSA hb) hab)
    -- Helper: perm-invariance of prod on pairwise commuting elements
    have hprod_perm : ∀ {l₁ l₂ : List Facet}, l₁.Perm l₂ → (∀ a ∈ l₁, a ∈ A) →
        (l₁.map racgGen).prod = (l₂.map racgGen).prod := by
      intro l₁ l₂ hp
      induction hp with
      | nil => intro _; rfl
      | cons a _ ih =>
        intro h
        simp only [List.map_cons, List.prod_cons]
        rw [ih fun b hb => h b (List.mem_cons_of_mem a hb)]
      | swap a b l =>
        intro h
        simp only [List.map_cons, List.prod_cons, ← mul_assoc]
        have haA : a ∈ A := h a (List.mem_cons_of_mem b List.mem_cons_self)
        have hbA : b ∈ A := h b List.mem_cons_self
        have hc : racgGen b * racgGen a = racgGen a * racgGen b := by
          by_cases hab : b = a
          · subst hab; rfl
          · exact racgGen_comm (hclq b hbA a haA hab)
        rw [hc]
      | trans hp₁ _ ih₁ ih₂ =>
        intro h
        exact (ih₁ h).trans (ih₂ fun b hb => h b (hp₁.symm.subset hb))
    by_cases hfS : f ∈ S
    · refine ⟨S.erase f, (Finset.erase_subset f S).trans hSA, ?_⟩
      have hp : (f :: (S.erase f).toList).Perm S.toList := by
        have h1 : (insert f (S.erase f)).toList.Perm (f :: (S.erase f).toList) :=
          Finset.toList_insert (Finset.notMem_erase f S)
        rw [Finset.insert_erase hfS] at h1
        exact h1.symm
      have hpr := hprod_perm hp (fun a ha => by
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact hfA
        · exact hSA (Finset.mem_of_mem_erase (Finset.mem_toList.mp ha')))
      simp only [racgWord, hu, ← hpr, List.map_cons, List.prod_cons, ← mul_assoc,
        racgGen_mul_self, one_mul]
    · refine ⟨insert f S, Finset.insert_subset_iff.mpr ⟨hfA, hSA⟩, ?_⟩
      have hp : (f :: S.toList).Perm (insert f S).toList :=
        (Finset.toList_insert hfS).symm
      have hpr := hprod_perm hp (fun a ha => by
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact hfA
        · exact hSA (Finset.mem_toList.mp ha'))
      simp only [racgWord, hu, ← hpr, List.map_cons, List.prod_cons]

/-! ### The 8 cusp facets (4 opposite pairs of the 4-cube) and our `𝔽₂¹²` coloring -/

def mkFacet (b0 b1 b2 b3 b4 : Bool)
    (h : (Finset.univ.filter fun k : Fin 5 => (![b0, b1, b2, b3, b4] k) = true).card % 2 = 1) :
    Facet :=
  ⟨![b0, b1, b2, b3, b4], h⟩

lemma card_filter_fin5 (e : Fin 5 → Bool) :
    (Finset.univ.filter fun k : Fin 5 => e k = true).card =
      (if e 0 then 1 else 0) + (if e 1 then 1 else 0) + (if e 2 then 1 else 0) +
        (if e 3 then 1 else 0) + (if e 4 then 1 else 0) := by
  rw [Finset.card_filter, Fin.sum_univ_five]

def cuspA : Fin 4 → Facet
  | 0 => mkFacet false false false false true (by rw [card_filter_fin5]; simp)
  | 1 => mkFacet true true false false true (by rw [card_filter_fin5]; simp)
  | 2 => mkFacet true false true false true (by rw [card_filter_fin5]; simp)
  | 3 => mkFacet false true true false true (by rw [card_filter_fin5]; simp)

def cuspB : Fin 4 → Facet
  | 0 => mkFacet true true true true true (by rw [card_filter_fin5]; simp)
  | 1 => mkFacet false false true true true (by rw [card_filter_fin5]; simp)
  | 2 => mkFacet false true false true true (by rw [card_filter_fin5]; simp)
  | 3 => mkFacet true false false true true (by rw [card_filter_fin5]; simp)

lemma facetDiff_card_eq (f g : Facet) :
    (facetDiff f g).card =
      (if f.1 0 ≠ g.1 0 then 1 else 0) + (if f.1 1 ≠ g.1 1 then 1 else 0) +
        (if f.1 2 ≠ g.1 2 then 1 else 0) + (if f.1 3 ≠ g.1 3 then 1 else 0) +
        (if f.1 4 ≠ g.1 4 then 1 else 0) := by
  rw [facetDiff, Finset.card_filter, Fin.sum_univ_five]

lemma cuspA_adj {r s : Fin 4} (h : r ≠ s) : facetAdj (cuspA r) (cuspA s) := by
  unfold facetAdj; rw [facetDiff_card_eq]
  fin_cases r <;> fin_cases s <;> simp_all [cuspA, mkFacet]

lemma cuspB_adj {r s : Fin 4} (h : r ≠ s) : facetAdj (cuspB r) (cuspB s) := by
  unfold facetAdj; rw [facetDiff_card_eq]
  fin_cases r <;> fin_cases s <;> simp_all [cuspB, mkFacet]

lemma cuspAB_adj {r s : Fin 4} (h : r ≠ s) : facetAdj (cuspA r) (cuspB s) := by
  unfold facetAdj; rw [facetDiff_card_eq]
  fin_cases r <;> fin_cases s <;> simp_all [cuspA, cuspB, mkFacet]

lemma cuspAB_not_adj (r : Fin 4) : ¬facetAdj (cuspA r) (cuspB r) := by
  unfold facetAdj; rw [facetDiff_card_eq]
  fin_cases r <;> simp [cuspA, cuspB, mkFacet]

lemma cuspA_ne_cuspB (r s : Fin 4) : cuspA r ≠ cuspB s := by
  intro h
  have := congrArg (fun f : Facet => f.1 3) h
  fin_cases r <;> fin_cases s <;> simp [cuspA, cuspB, mkFacet] at this

lemma cuspA_injective : Function.Injective cuspA := by
  intro r s h
  have h0 := congrArg (fun f : Facet => f.1 0) h
  have h1 := congrArg (fun f : Facet => f.1 1) h
  fin_cases r <;> fin_cases s <;> first | rfl | (simp [cuspA, mkFacet] at h0 h1)

lemma cuspB_injective : Function.Injective cuspB := by
  intro r s h
  have h0 := congrArg (fun f : Facet => f.1 0) h
  have h1 := congrArg (fun f : Facet => f.1 1) h
  fin_cases r <;> fin_cases s <;> first | rfl | (simp [cuspB, mkFacet] at h0 h1)

lemma cusp_facet_classify (f : Facet) (h4 : f.1 4 = true) :
    (∃ r : Fin 4, f = cuspA r) ∨ (∃ r : Fin 4, f = cuspB r) := by
  have hp := f.2
  rw [card_filter_fin5, h4] at hp
  have mk_eq : ∀ {g : Facet},
      f.1 0 = g.1 0 → f.1 1 = g.1 1 → f.1 2 = g.1 2 → f.1 3 = g.1 3 → f.1 4 = g.1 4 →
      f = g := fun h0 h1 h2 h3 h4' => by
    apply Subtype.ext; funext k; fin_cases k <;> assumption
  cases h0 : f.1 0 <;> cases h1 : f.1 1 <;> cases h2 : f.1 2 <;> cases h3 : f.1 3 <;>
    simp only [h0, h1, h2, h3] at hp
  · exact Or.inl ⟨0, mk_eq h0 h1 h2 h3 h4⟩
  · norm_num at hp
  · norm_num at hp
  · exact Or.inr ⟨1, mk_eq h0 h1 h2 h3 h4⟩
  · norm_num at hp
  · exact Or.inr ⟨2, mk_eq h0 h1 h2 h3 h4⟩
  · exact Or.inl ⟨3, mk_eq h0 h1 h2 h3 h4⟩
  · norm_num at hp
  · norm_num at hp
  · exact Or.inr ⟨3, mk_eq h0 h1 h2 h3 h4⟩
  · exact Or.inl ⟨2, mk_eq h0 h1 h2 h3 h4⟩
  · norm_num at hp
  · exact Or.inl ⟨1, mk_eq h0 h1 h2 h3 h4⟩
  · norm_num at hp
  · norm_num at hp
  · exact Or.inr ⟨0, mk_eq h0 h1 h2 h3 h4⟩

/-- The 4-cube small-cover colors `a = (1, 2, 4, 8)` and `b = (1, 3, 5, 10)` in `𝔽₂⁴`. -/
def colA (r : Fin 4) : Fin 4 → ZMod 2 := Pi.single r 1

def colB : Fin 4 → Fin 4 → ZMod 2
  | 0 => ![1, 0, 0, 0]
  | 1 => ![1, 1, 0, 0]
  | 2 => ![1, 0, 1, 0]
  | 3 => ![0, 1, 0, 1]

def pad4 (v : Fin 4 → ZMod 2) : Fin 12 → ZMod 2 :=
  fun j => if h : j.1 < 4 then v ⟨j.1, h⟩ else 0

/-- Index `0..7` of a non-cusp facet (`f.1 4 = false`), injective on `{f | f.1 4 = false}`. -/
def nonCuspIdx (f : Facet) : Fin 8 :=
  ⟨(if f.1 0 then 1 else 0) + 2 * (if f.1 1 then 1 else 0) + 4 * (if f.1 2 then 1 else 0),
    by cases f.1 0 <;> cases f.1 1 <;> cases f.1 2 <;> simp⟩

lemma nonCuspIdx_inj {f g : Facet} (hf : f.1 4 = false) (hg : g.1 4 = false)
    (h : nonCuspIdx f = nonCuspIdx g) : f = g := by
  have hv : (if f.1 0 then 1 else 0) + 2 * (if f.1 1 then 1 else 0) +
      4 * (if f.1 2 then 1 else 0) =
      (if g.1 0 then 1 else 0) + 2 * (if g.1 1 then 1 else 0) +
      4 * (if g.1 2 then 1 else 0) := congrArg Fin.val h
  let a0 := if f.1 0 then 1 else 0; let a1 := if f.1 1 then 1 else 0
  let a2 := if f.1 2 then 1 else 0
  let b0 := if g.1 0 then 1 else 0; let b1 := if g.1 1 then 1 else 0
  let b2 := if g.1 2 then 1 else 0
  have ha0 : a0 = 0 ∨ a0 = 1 := by cases f.1 0 <;> simp [a0]
  have ha1 : a1 = 0 ∨ a1 = 1 := by cases f.1 1 <;> simp [a1]
  have ha2 : a2 = 0 ∨ a2 = 1 := by cases f.1 2 <;> simp [a2]
  have hb0 : b0 = 0 ∨ b0 = 1 := by cases g.1 0 <;> simp [b0]
  have hb1 : b1 = 0 ∨ b1 = 1 := by cases g.1 1 <;> simp [b1]
  have hb2 : b2 = 0 ∨ b2 = 1 := by cases g.1 2 <;> simp [b2]
  change a0 + 2 * a1 + 4 * a2 = b0 + 2 * b1 + 4 * b2 at hv
  have e0 : a0 = b0 := by omega
  have e1 : a1 = b1 := by omega
  have e2 : a2 = b2 := by omega
  have h0 : f.1 0 = g.1 0 := by cases h1 : f.1 0 <;> cases h2 : g.1 0 <;> simp [a0, b0, h1, h2] at e0 ⊢
  have h1 : f.1 1 = g.1 1 := by cases x1 : f.1 1 <;> cases x2 : g.1 1 <;> simp [a1, b1, x1, x2] at e1 ⊢
  have h2 : f.1 2 = g.1 2 := by cases x1 : f.1 2 <;> cases x2 : g.1 2 <;> simp [a2, b2, x1, x2] at e2 ⊢
  have hpf := f.2; have hpg := g.2
  rw [card_filter_fin5, hf, h0, h1, h2] at hpf
  rw [card_filter_fin5, hg] at hpg
  have h3 : f.1 3 = g.1 3 := by
    cases h3f : f.1 3 <;> cases h3g : g.1 3
    · rfl
    · exfalso; simp only [h3f, h3g, ↓reduceIte, Bool.false_eq_true, add_zero] at hpf hpg
      omega
    · exfalso; simp only [h3f, h3g, ↓reduceIte, Bool.false_eq_true, add_zero] at hpf hpg
      omega
    · rfl
  apply Subtype.ext; funext k; fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact hf.trans hg.symm

/-- Global `𝔽₂¹²` coloring of the 16 facets of `P₅`. -/
def facetColor (f : Facet) : Fin 12 → ZMod 2 :=
  if f.1 4 = false then
    Pi.single ⟨4 + (nonCuspIdx f).1, by omega⟩ 1
  else if f = cuspA 0 then pad4 (colA 0)
  else if f = cuspA 1 then pad4 (colA 1)
  else if f = cuspA 2 then pad4 (colA 2)
  else if f = cuspA 3 then pad4 (colA 3)
  else if f = cuspB 0 then pad4 (colB 0)
  else if f = cuspB 1 then pad4 (colB 1)
  else if f = cuspB 2 then pad4 (colB 2)
  else pad4 (colB 3)

lemma facetColor_cuspA (r : Fin 4) : facetColor (cuspA r) = pad4 (colA r) := by
  fin_cases r <;>
    simp [facetColor, cuspA_injective.eq_iff] <;>
    simp [cuspA, mkFacet]

lemma facetColor_cuspB (r : Fin 4) : facetColor (cuspB r) = pad4 (colB r) := by
  have hne : ∀ a b : Fin 4, cuspB a ≠ cuspA b := fun a b h => cuspA_ne_cuspB b a h.symm
  fin_cases r <;>
    simp [facetColor, hne, cuspB_injective.eq_iff] <;>
    simp [cuspB, mkFacet]

lemma clique_color_sum_ne_zero {S : Finset Facet}
    (hclq : ∀ f ∈ S, ∀ g ∈ S, f ≠ g → facetAdj f g)
    (hsum : ∑ f ∈ S, facetColor f = 0) : S = ∅ := by
  -- Step 1: no non-cusp facet lies in S.
  have hno_nc : ∀ f ∈ S, f.1 4 = true := by
    intro f hf
    cases h4 : f.1 4
    · exfalso
      let j : Fin 12 := ⟨4 + (nonCuspIdx f).1, by omega⟩
      have h0 : (∑ g ∈ S, facetColor g) j = 0 := congrFun hsum j
      rw [Finset.sum_apply, Finset.sum_eq_single f] at h0
      · simp only [facetColor, h4, ↓reduceIte, j, Pi.single_apply, ↓reduceIte] at h0
        exact one_ne_zero h0
      · intro g hg hgf
        cases hg4 : g.1 4
        · simp only [facetColor, hg4, ↓reduceIte, Pi.single_apply]
          rw [if_neg]
          intro hj
          have hidx : nonCuspIdx g = nonCuspIdx f :=
            Fin.ext (by have := congrArg Fin.val hj; simp [j] at this; omega)
          exact hgf (nonCuspIdx_inj hg4 h4 hidx)
        · have hj4 : ¬j.1 < 4 := by simp [j]
          rcases cusp_facet_classify g hg4 with ⟨r, rfl⟩ | ⟨r, rfl⟩
          · simp [facetColor_cuspA, pad4, hj4]
          · simp [facetColor_cuspB, pad4, hj4]
      · intro hf'; exact absurd hf hf'
    · rfl
  -- Step 2: for each r : Fin 4, not both cuspA r and cuspB r lie in S.
  have hnotboth : ∀ r : Fin 4, ¬(cuspA r ∈ S ∧ cuspB r ∈ S) := fun r ⟨ha, hb⟩ =>
    cuspAB_not_adj r (hclq _ ha _ hb (cuspA_ne_cuspB r r))
  -- Step 3: eliminate r = 3, 2, 1, 0 in order via upper-triangular coordinates 3, 2, 1, 0!
  have coord_eq : ∀ i : Fin 4,
      ∑ f ∈ S, facetColor f ⟨i.1, by omega⟩ = 0 := fun i => by
    have := congrFun hsum ⟨i.1, by omega⟩
    simpa [Finset.sum_apply] using this
  have hno_r : ∀ r : Fin 4,
      (∀ s : Fin 4, r < s → cuspA s ∉ S ∧ cuspB s ∉ S) →
      cuspA r ∉ S ∧ cuspB r ∉ S := by
    intro r hgt
    have eval_one : ∀ f₀ ∈ S, (f₀ = cuspA r ∨ f₀ = cuspB r) → False := by
      intro f₀ hf₀ hcase
      have h0 := coord_eq r
      rw [Finset.sum_eq_single f₀] at h0
      · rcases hcase with rfl | rfl
        · rw [facetColor_cuspA] at h0
          simp only [pad4, r.2, ↓reduceDIte, colA, Pi.single_apply, ↓reduceIte] at h0
          exact one_ne_zero h0
        · rw [facetColor_cuspB] at h0
          simp only [pad4, r.2, ↓reduceDIte] at h0
          fin_cases r <;> simp [colB] at h0
      · intro g hg hgf
        rcases cusp_facet_classify g (hno_nc g hg) with ⟨s, rfl⟩ | ⟨s, rfl⟩
        · by_cases hsr : s = r
          · subst hsr
            rcases hcase with rfl | rfl
            · exact absurd rfl hgf
            · exact absurd ⟨hg, hf₀⟩ (hnotboth s)
          · rw [facetColor_cuspA]; simp [pad4, colA, Fin.ext_iff,
              show r.1 ≠ s.1 from fun h => hsr (Fin.ext h.symm)]
        · by_cases hsr : s = r
          · subst hsr
            rcases hcase with rfl | rfl
            · exact absurd ⟨hf₀, hg⟩ (hnotboth s)
            · exact absurd rfl hgf
          · by_cases hlt : r < s
            · exact absurd hg (hgt s hlt).2
            · have hslt : s < r := lt_of_le_of_ne (not_lt.mp hlt) hsr
              rw [facetColor_cuspB]; simp only [pad4, r.2, ↓reduceDIte]
              fin_cases r <;> fin_cases s <;> simp_all [colB]
      · intro hf'; exact absurd hf₀ hf'
    exact ⟨fun ha => eval_one _ ha (Or.inl rfl), fun hb => eval_one _ hb (Or.inr rfl)⟩
  have h3 : cuspA 3 ∉ S ∧ cuspB 3 ∉ S := hno_r 3 fun s hs => by omega
  have h2 : cuspA 2 ∉ S ∧ cuspB 2 ∉ S := hno_r 2 fun s hs => by
    have : s = 3 := by omega
    subst this; exact h3
  have h1 : cuspA 1 ∉ S ∧ cuspB 1 ∉ S := hno_r 1 fun s hs => by
    have : s = 2 ∨ s = 3 := by omega
    rcases this with rfl | rfl <;> assumption
  have h0 : cuspA 0 ∉ S ∧ cuspB 0 ∉ S := hno_r 0 fun s hs => by
    have : s = 1 ∨ s = 2 ∨ s = 3 := by omega
    rcases this with rfl | rfl | rfl <;> assumption
  ext f
  simp only [Finset.notMem_empty, iff_false]
  intro hf
  rcases cusp_facet_classify f (hno_nc f hf) with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · fin_cases r
    · exact h0.1 hf
    · exact h1.1 hf
    · exact h2.1 hf
    · exact h3.1 hf
  · fin_cases r
    · exact h0.2 hf
    · exact h1.2 hf
    · exact h2.2 hf
    · exact h3.2 hf

/-- The coloring homomorphism `φ : RacgGroup → 𝔽₂¹²` and the character `χ_{b₀} : RacgGroup → 𝔽₂`. -/
def phiHom : RacgGroup →* Multiplicative (Fin 12 → ZMod 2) :=
  racgHomZMod2 facetColor

def chiHom : RacgGroup →* Multiplicative (Unit → ZMod 2) :=
  racgHomZMod2 fun f _ => if f = cuspB 0 then 1 else 0

def chiVal (z : RacgGroup) : ZMod 2 :=
  Multiplicative.toAdd (chiHom z) ()

@[local simp] lemma chiVal_one : chiVal 1 = 0 := rfl

@[local simp] lemma chiVal_mul (a b : RacgGroup) : chiVal (a * b) = chiVal a + chiVal b := by
  simp only [chiVal, map_mul, toAdd_mul, Pi.add_apply]

@[local simp] lemma chiVal_inv (a : RacgGroup) : chiVal a⁻¹ = chiVal a := by
  have : chiVal a + chiVal a = 0 := by
    simpa [← two_mul] using (show (2 : ZMod 2) * chiVal a = 0 by
      rw [show (2 : ZMod 2) = 0 from ZMod.natCast_self 2, zero_mul])
  have h2 : chiVal a⁻¹ + chiVal a = 0 := by rw [← chiVal_mul, inv_mul_cancel, chiVal_one]
  calc chiVal a⁻¹ = chiVal a⁻¹ + (chiVal a + chiVal a) := by rw [this, add_zero]
    _ = (chiVal a⁻¹ + chiVal a) + chiVal a := by ring
    _ = chiVal a := by rw [h2, zero_add]

@[local simp] lemma chiVal_gen (f : Facet) : chiVal (racgGen f) = if f = cuspB 0 then 1 else 0 := by
  simp [chiVal, chiHom]

lemma phiHom_list_prod (l : List Facet) :
    Multiplicative.toAdd (phiHom (l.map racgGen).prod) = (l.map facetColor).sum := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul, toAdd_mul, ← ih]
    congr 1
    exact racgHomZMod2_gen facetColor f

/-- Our torsion-free finite-index normal subgroup `Γ = racgToOPlus(ker φ) ≤ W ≤ O⁺(5, 1)`. -/
noncomputable def gammaSubgroup : Subgroup OPlus51 :=
  phiHom.ker.map racgToOPlus

lemma gammaSubgroup_le_reflGroup : gammaSubgroup ≤ reflGroup := by
  rw [← racgToOPlus_range]
  rintro _ ⟨z, _, rfl⟩
  exact ⟨z, rfl⟩

lemma gammaSubgroup_acts_freely (g : OPlus51) (hg : g ∈ gammaSubgroup)
    (x : HyperbolicSpace5) (hfix : hypAct g x = x) : g = 1 := by
  rcases hg with ⟨z, hzker, rfl⟩
  obtain ⟨w, hwW, hwx⟩ := exists_reflGroup_mem_P5 x
  rw [← racgToOPlus_range] at hwW
  rcases hwW with ⟨u, rfl⟩
  let z' : RacgGroup := u * z * u⁻¹
  have hz'ker : z' ∈ phiHom.ker := by
    change phiHom (u * z * u⁻¹) = 1
    have hzk : phiHom z = 1 := hzker
    rw [map_mul, map_mul, map_inv, hzk, mul_one, mul_inv_cancel]
  have hz'fix : hypAct (racgToOPlus z') (hypAct (racgToOPlus u) x) = hypAct (racgToOPlus u) x := by
    simp only [z', map_mul, map_inv, hypAct_mul, hypAct_inv_apply, hfix]
  rcases exists_racgReduced_word z' with ⟨lw, hred, hlw⟩
  rw [← hlw, racgToOPlus_word] at hz'fix
  let y := hypAct (racgToOPlus u) x
  have hact := (racg_P5_orbit_and_stab lw hred hwx hwx hz'fix).2
  let A : Finset Facet := Finset.univ.filter fun f => lorentzInner (facetNormal f) y.1 = 0
  have hclqA : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → facetAdj a b := fun a ha b hb hab =>
    active_facets_adj hab (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have hsubA : ∀ a ∈ lw, a ∈ A := fun a ha =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ a, hact a ha⟩
  rcases racgWord_mem_finset_clique lw A hclqA hsubA with ⟨S, hSA, hSprod⟩
  have hsum0 : ∑ f ∈ S, facetColor f = 0 := by
    have h1 : Multiplicative.toAdd (phiHom z') = 0 := by
      rw [MonoidHom.mem_ker.mp hz'ker]; rfl
    rw [← hlw, hSprod, phiHom_list_prod, Finset.sum_map_toList] at h1
    exact h1
  have hSemp : S = ∅ := clique_color_sum_ne_zero
    (fun a ha b hb hab => hclqA a (hSA ha) b (hSA hb) hab) hsum0
  have hz'1 : z' = 1 := by rw [← hlw, hSprod, hSemp]; simp
  have hz1 : z = 1 := by
    have : u⁻¹ * z' * u = z := by simp [z', mul_assoc]
    rw [← this, hz'1]; simp
  rw [hz1, map_one]

/-- Transport of `χ_{b₀}` to `gammaSubgroup`. -/
noncomputable def gammaChi (g : gammaSubgroup) : ZMod 2 :=
  chiVal (Classical.choose g.2)

lemma gammaChi_spec (z : RacgGroup) (hz : z ∈ phiHom.ker) :
    gammaChi ⟨racgToOPlus z, ⟨z, hz, rfl⟩⟩ = chiVal z := by
  unfold gammaChi
  have heq : racgToOPlus (Classical.choose (⟨z, hz, rfl⟩ : racgToOPlus z ∈ gammaSubgroup)) =
      racgToOPlus z :=
    (Classical.choose_spec (⟨z, hz, rfl⟩ : racgToOPlus z ∈ gammaSubgroup)).2
  rw [racgToOPlus_injective heq]

@[local simp] lemma gammaChi_one : gammaChi 1 = 0 := by
  have h1 : (1 : gammaSubgroup) =
      ⟨racgToOPlus 1, ⟨1, phiHom.ker.one_mem, rfl⟩⟩ :=
    Subtype.ext (map_one racgToOPlus).symm
  rw [h1, gammaChi_spec 1 phiHom.ker.one_mem]; rfl

@[local simp] lemma gammaChi_mul (a b : gammaSubgroup) :
    gammaChi (a * b) = gammaChi a + gammaChi b := by
  rcases a with ⟨_, za, hza, rfl⟩
  rcases b with ⟨_, zb, hzb, rfl⟩
  have hab : (⟨racgToOPlus za, ⟨za, hza, rfl⟩⟩ : gammaSubgroup) *
      (⟨racgToOPlus zb, ⟨zb, hzb, rfl⟩⟩ : gammaSubgroup) =
      ⟨racgToOPlus (za * zb), ⟨za * zb, phiHom.ker.mul_mem hza hzb, rfl⟩⟩ :=
    Subtype.ext (map_mul racgToOPlus za zb).symm
  rw [hab, gammaChi_spec (za * zb) (phiHom.ker.mul_mem hza hzb),
    gammaChi_spec za hza, gammaChi_spec zb hzb, chiVal_mul]

@[local simp] lemma gammaChi_inv (a : gammaSubgroup) : gammaChi a⁻¹ = gammaChi a := by
  rcases a with ⟨_, za, hza, rfl⟩
  have hinv : (⟨racgToOPlus za, ⟨za, hza, rfl⟩⟩ : gammaSubgroup)⁻¹ =
      ⟨racgToOPlus za⁻¹, ⟨za⁻¹, phiHom.ker.inv_mem hza, rfl⟩⟩ :=
    Subtype.ext (map_inv racgToOPlus za).symm
  rw [hinv, gammaChi_spec za⁻¹ (phiHom.ker.inv_mem hza), gammaChi_spec za hza, chiVal_inv]

/-! ## Section 4: `O⁺(5, 1)`-invariance of `hypVolume` and finite volume of `P₅` -/

lemma hyperboloidChart_continuous : Continuous hyperboloidChart := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi (Fin.cases ?_ fun i => continuous_apply i)
  simp only [Fin.cons_zero]
  exact Real.continuous_sqrt.comp
    (continuous_const.add (continuous_finsetSum Finset.univ fun i _ =>
      (continuous_apply i).mul (continuous_apply i)))

def spatialProj (x : HyperbolicSpace5) : Fin 5 → ℝ := fun i => x.1 i.succ

lemma hyperboloidChart_spatialProj (x : HyperbolicSpace5) :
    hyperboloidChart (spatialProj x) = x := by
  apply Subtype.ext; ext k
  refine Fin.cases ?_ (fun _ => rfl) k
  simp only [hyperboloidChart, Fin.cons_zero, spatialProj]
  have hsq := hyp_x0_sq x
  simp only [sq] at hsq
  rw [← hsq, Real.sqrt_mul_self x.2.2.le]

lemma spatialProj_hyperboloidChart (v : Fin 5 → ℝ) :
    spatialProj (hyperboloidChart v) = v := rfl

lemma hypVolume_apply {S : Set HyperbolicSpace5} (hS : MeasurableSet S) :
    hypVolume S = ∫⁻ v in hyperboloidChart ⁻¹' S,
      ENNReal.ofReal (Real.sqrt (1 + ∑ i : Fin 5, v i * v i))⁻¹ := by
  rw [hypVolume, Measure.map_apply hyperboloidChart_continuous.measurable hS,
    withDensity_apply _ (hyperboloidChart_continuous.measurable hS)]

lemma hasFDerivAt_chart0 (v : Fin 5 → ℝ) :
    HasFDerivAt (fun w : Fin 5 → ℝ => (hyperboloidChart w).1 0)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        ((Real.sqrt (1 + ∑ i : Fin 5, v i * v i))⁻¹)).comp
        (∑ i : Fin 5, v i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i)) v := by
  have hs_pos : 0 < 1 + ∑ i : Fin 5, v i * v i :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))
  have hsum : HasFDerivAt (fun w : Fin 5 → ℝ => 1 + ∑ i : Fin 5, w i * w i)
      (∑ i : Fin 5, (2 * v i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i) v := by
    let pr : Fin 5 → (Fin 5 → ℝ) →L[ℝ] ℝ :=
      fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i
    have h1 : HasFDerivAt (fun w : Fin 5 → ℝ => ∑ i : Fin 5, w i * w i)
        (∑ i : Fin 5, (2 * v i) • pr i) v := by
      refine HasFDerivAt.fun_sum fun i _ => ?_
      have hp : HasFDerivAt (fun w : Fin 5 → ℝ => w i) (pr i) v := (pr i).hasFDerivAt
      refine (hp.mul hp).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro u; simp [pr]; ring
    exact ((hasFDerivAt_const (1 : ℝ) v).add h1).congr_fderiv (zero_add _)
  have hsq : HasFDerivAt Real.sqrt
      (ContinuousLinearMap.toSpanSingleton ℝ
        (1 / (2 * Real.sqrt (1 + ∑ i : Fin 5, v i * v i))))
      (1 + ∑ i : Fin 5, v i * v i) :=
    (Real.hasDerivAt_sqrt hs_pos.ne').hasFDerivAt
  refine (hsq.comp v hsum).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro u
  simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_apply_eq_self, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

lemma det_metric_matrix (u : Fin 5 → ℝ) (r : ℝ) (hr : 0 < r)
    (hrel : r ^ 2 = 1 + ∑ i : Fin 5, u i * u i) :
    (1 - Matrix.of (fun i j : Fin 5 => (u i / r) * (u j / r))).det = r⁻¹ ^ 2 := by
  let c : Matrix (Fin 5) (Fin 1) ℝ := Matrix.of fun i _ => u i / r
  let d : Matrix (Fin 1) (Fin 5) ℝ := Matrix.of fun _ j => u j / r
  have hcd : (1 : Matrix (Fin 5) (Fin 5) ℝ) -
      Matrix.of (fun i j : Fin 5 => (u i / r) * (u j / r)) = 1 + (-c) * d := by
    ext i j; simp [c, d, Matrix.mul_apply, sub_eq_add_neg]
  rw [hcd, Matrix.det_one_add_mul_comm]
  let M1 : Matrix (Fin 1) (Fin 1) ℝ := 1 + d * (-c)
  change M1.det = r⁻¹ ^ 2
  have hdc : M1 0 0 = r⁻¹ ^ 2 := by
    simp only [M1, d, c, Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply_eq, Matrix.mul_apply,
      Matrix.of_apply, mul_neg, Finset.sum_neg_distrib, ← sub_eq_add_neg]
    have : ∑ j : Fin 5, u j / r * (u j / r) = (∑ j : Fin 5, u j * u j) / r ^ 2 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
    rw [one_sub_div hr2, inv_pow, ← one_div, div_left_inj' hr2]
    linarith
  rw [Matrix.det_unique]; exact hdc

/-- `hypVolume` is invariant under the entire isometry group `O⁺(5, 1)`. -/
lemma hypVolume_hypAct (g : OPlus51) {S : Set HyperbolicSpace5} (hS : MeasurableSet S) :
    hypVolume (hypAct g '' S) = hypVolume S := by
  let f : (Fin 5 → ℝ) → (Fin 5 → ℝ) := fun v => spatialProj (hypAct g (hyperboloidChart v))
  have hf_chart : ∀ v, hyperboloidChart (f v) = hypAct g (hyperboloidChart v) := fun v =>
    hyperboloidChart_spatialProj _
  have hpre : hyperboloidChart ⁻¹' (hypAct g '' S) = f '' (hyperboloidChart ⁻¹' S) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨x, hxS, hgx⟩
      refine ⟨spatialProj x, by rwa [hyperboloidChart_spatialProj], ?_⟩
      simp only [f, hyperboloidChart_spatialProj, hgx]; rfl
    · rintro ⟨v, hvS, rfl⟩
      exact ⟨hyperboloidChart v, hvS, (hf_chart v).symm⟩
  have hinj : Function.Injective f := by
    intro v₁ v₂ h
    have h1 := congrArg (hypAct g⁻¹ ∘ hyperboloidChart) h
    simp only [Function.comp_apply, hf_chart, hypAct_inv_apply] at h1
    exact congrArg spatialProj h1
  have hcont_act : Continuous (hypAct g) :=
    Continuous.subtype_mk (g.1.toLinearMap.continuous_of_finiteDimensional.comp
      continuous_subtype_val) _
  have hSg : MeasurableSet (hypAct g '' S) := by
    have : hypAct g '' S = hypAct g⁻¹ ⁻¹' S := by
      ext y; simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx,
        fun hy => ⟨hypAct g⁻¹ y, hy, hypAct_apply_inv g y⟩⟩
    rw [this]
    exact (Continuous.subtype_mk
      (g⁻¹.1.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val) _).measurable hS
  -- Compute derivative L v of f at v:
  let dChart (v : Fin 5 → ℝ) : (Fin 5 → ℝ) →L[ℝ] (Fin 6 → ℝ) :=
    ContinuousLinearMap.pi (Fin.cases
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          ((Real.sqrt (1 + ∑ i : Fin 5, v i * v i))⁻¹)).comp
        (∑ i : Fin 5, v i • ContinuousLinearMap.proj (R := ℝ) i))
      fun i => ContinuousLinearMap.proj (R := ℝ) i)
  let gCLM : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) :=
    ⟨g.1.toLinearMap, g.1.toLinearMap.continuous_of_finiteDimensional⟩
  let projCLM : (Fin 6 → ℝ) →L[ℝ] (Fin 5 → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin 5 => ContinuousLinearMap.proj (R := ℝ) i.succ
  let L (v : Fin 5 → ℝ) : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ) :=
    projCLM.comp (gCLM.comp (dChart v))
  have hfderiv : ∀ v, HasFDerivAt f (L v) v := fun v => by
    have hc : HasFDerivAt (fun w : Fin 5 → ℝ => (hyperboloidChart w).1) (dChart v) v :=
      hasFDerivAt_pi.mpr (Fin.cases (hasFDerivAt_chart0 v)
        fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i).hasFDerivAt)
    exact (projCLM.hasFDerivAt.comp v (gCLM.hasFDerivAt.comp v hc))
  have hdet : ∀ v, |(L v).det| =
      (hypAct g (hyperboloidChart v)).1 0 / (hyperboloidChart v).1 0 := by
    intro v
    set x := hyperboloidChart v
    set y := hypAct g x
    have hx0 : 0 < x.1 0 := x.2.2
    have hy0 : 0 < y.1 0 := y.2.2
    have hd0 : ∀ h : Fin 5 → ℝ, dChart v h 0 = (∑ i : Fin 5, v i * h i) / x.1 0 := fun h => by
      change (∑ i : Fin 5, v i * h i) * (Real.sqrt (1 + ∑ i : Fin 5, v i * v i))⁻¹ =
        (∑ i : Fin 5, v i * h i) / Real.sqrt (1 + ∑ i : Fin 5, v i * v i)
      exact (div_eq_mul_inv _ _).symm
    have hds : ∀ (h : Fin 5 → ℝ) (i : Fin 5), dChart v h i.succ = h i := fun _ _ => rfl
    have horth : ∀ h : Fin 5 → ℝ, lorentzInner x.1 (dChart v h) = 0 := fun h => by
      simp only [lorentzInner, hd0, hds]
      have : x.1 0 * ((∑ i : Fin 5, v i * h i) / x.1 0) = ∑ i : Fin 5, v i * h i :=
        mul_div_cancel₀ _ hx0.ne'
      rw [this]; simp [x, hyperboloidChart]
    have hgd0 : ∀ h : Fin 5 → ℝ,
        g.1 (dChart v h) 0 = (∑ i : Fin 5, y.1 i.succ * L v h i) / y.1 0 := fun h => by
      have h1 : lorentzInner y.1 (g.1 (dChart v h)) = 0 := (g.2.1 _ _).trans (horth h)
      simp only [lorentzInner] at h1
      have h2 : y.1 0 * g.1 (dChart v h) 0 = ∑ i : Fin 5, y.1 i.succ * L v h i := by
        have : ∑ i : Fin 5, y.1 i.succ * g.1 (dChart v h) i.succ =
            ∑ i : Fin 5, y.1 i.succ * L v h i := rfl
        linarith
      exact eq_div_of_mul_eq hy0.ne' (by linarith)
    let J : Matrix (Fin 5) (Fin 5) ℝ := LinearMap.toMatrix' (L v).toLinearMap
    let Gx : Matrix (Fin 5) (Fin 5) ℝ :=
      1 - Matrix.of fun i j : Fin 5 => (v i / x.1 0) * (v j / x.1 0)
    let Gy : Matrix (Fin 5) (Fin 5) ℝ :=
      1 - Matrix.of fun i j : Fin 5 => (y.1 i.succ / y.1 0) * (y.1 j.succ / y.1 0)
    have hmat : J.transpose * Gy * J = Gx := by
      ext a b
      have hbil := (g.2.1 (dChart v (Pi.single a 1)) (dChart v (Pi.single b 1))).symm
      simp only [lorentzInner, hd0, hds, hgd0] at hbil
      have hJapp : ∀ (c : Fin 5) (i : Fin 5), L v (Pi.single c 1) i = J i c := fun c i => by
        simp [J, LinearMap.toMatrix'_apply]
      simp only [hJapp, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at hbil
      have hlhs : (Gx : Matrix (Fin 5) (Fin 5) ℝ) a b =
          -(v a / x.1 0 * (v b / x.1 0)) + if b = a then 1 else 0 := by
        simp [Gx, Matrix.one_apply, eq_comm]; ring
      have hrhs : (J.transpose * Gy * J) a b =
          -((∑ i : Fin 5, y.1 i.succ * J i a) / y.1 0 *
            ((∑ i : Fin 5, y.1 i.succ * J i b) / y.1 0)) +
            ∑ i : Fin 5, J i a * J i b := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Gy, Matrix.sub_apply,
          Matrix.one_apply, Matrix.of_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
        have hdiag : ∑ i : Fin 5, (∑ j : Fin 5, J j a * if j = i then (1 : ℝ) else 0) * J i b =
            ∑ i : Fin 5, J i a * J i b := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp
        rw [hdiag, sub_eq_neg_add]
        congr 1
        rw [neg_inj, Finset.sum_div, Finset.sum_div]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hgJa : ∀ i : Fin 5, g.1 (dChart v (Pi.single a 1)) i.succ = J i a :=
        fun i => hJapp a i
      have hgJb : ∀ i : Fin 5, g.1 (dChart v (Pi.single b 1)) i.succ = J i b :=
        fun i => hJapp b i
      simp_rw [hgJa, hgJb] at hbil
      rw [hrhs, hlhs, hbil]
    have hdetJ : J.det ^ 2 * (y.1 0)⁻¹ ^ 2 = (x.1 0)⁻¹ ^ 2 := by
      have hd := congrArg Matrix.det hmat
      have hxsq : x.1 0 ^ 2 = 1 + ∑ i : Fin 5, v i * v i := by
        have hs := hyp_x0_sq x; simp only [sq] at hs ⊢; exact hs
      have hysq : y.1 0 ^ 2 = 1 + ∑ i : Fin 5, y.1 i.succ * y.1 i.succ := by
        have hs := hyp_x0_sq y; simp only [sq] at hs ⊢; exact hs
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
        det_metric_matrix v (x.1 0) hx0 hxsq,
        det_metric_matrix (fun i => y.1 i.succ) (y.1 0) hy0 hysq] at hd
      linarith
    have hsq : J.det ^ 2 = (y.1 0 / x.1 0) ^ 2 := by
      field_simp at hdetJ ⊢; linarith
    have habs : |J.det| = y.1 0 / x.1 0 := by
      have : |J.det| ^ 2 = (y.1 0 / x.1 0) ^ 2 := by rw [sq_abs]; exact hsq
      have hpos : 0 < y.1 0 / x.1 0 := div_pos hy0 hx0
      nlinarith [abs_nonneg J.det]
    have hLJ : (L v).det = J.det := by
      change LinearMap.det (L v).toLinearMap = J.det
      rw [← LinearMap.det_toMatrix' (L v).toLinearMap]
    rw [hLJ, habs]
  have hpreM : MeasurableSet (hyperboloidChart ⁻¹' S) :=
    hyperboloidChart_continuous.measurable hS
  rw [hypVolume_apply hSg, hypVolume_apply hS, hpre,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hpreM
      (fun v _ => (hfderiv v).hasFDerivWithinAt) hinj.injOn]
  refine setLIntegral_congr_fun hpreM fun v _ => ?_
  rw [hdet v]
  have hy0_eq : Real.sqrt (1 + ∑ i : Fin 5, f v i * f v i) =
      (hypAct g (hyperboloidChart v)).1 0 := by
    have := congrArg (fun z : HyperbolicSpace5 => z.1 0) (hf_chart v)
    simpa [hyperboloidChart] using this
  have hx0_eq : Real.sqrt (1 + ∑ i : Fin 5, v i * v i) = (hyperboloidChart v).1 0 := rfl
  rw [hy0_eq, hx0_eq]
  have hx0 : 0 < (hyperboloidChart v).1 0 := (hyperboloidChart v).2.2
  have hy0 : 0 < (hypAct g (hyperboloidChart v)).1 0 := (hypAct g (hyperboloidChart v)).2.2
  rw [← ENNReal.ofReal_mul (div_nonneg hy0.le hx0.le)]
  congr 1
  field_simp

/-- Decomposition of `P₅` into the compact core `{x₀ ≤ 4}` and 10 horospherical cusp ends. -/
def cuspEnd (r : Fin 5) (s : Bool) : Set HyperbolicSpace5 :=
  {x ∈ P5 | x.1 0 - bSign s * x.1 r.succ ≤ 1 / 2}

lemma P5_subset_core_union_cusps {x : HyperbolicSpace5} (hx : x ∈ P5) (hx0 : 4 < x.1 0) :
    ∃ (r : Fin 5) (s : Bool), x ∈ cuspEnd r s := by
  -- Pick coordinate r maximizing |x_{r.succ}| and a second minimizing |x_{m.succ}|.
  obtain ⟨r, _, hr_max⟩ :=
    Finset.exists_max_image Finset.univ (fun i : Fin 5 => |x.1 i.succ|) Finset.univ_nonempty
  let rem : Finset (Fin 5) := Finset.univ.erase r
  have hrem_card : rem.card = 4 := by simp [rem]
  obtain ⟨m, hm_rem, hm_min⟩ :=
    Finset.exists_min_image rem (fun i : Fin 5 => |x.1 i.succ|)
      (Finset.card_pos.mp (by omega))
  let top3 : Finset (Fin 5) := rem.erase m
  have htop3_card : top3.card = 3 := by
    rw [Finset.card_erase_of_mem hm_rem, hrem_card]
  have hmr : m ≠ r := Finset.ne_of_mem_erase hm_rem
  -- Choose sign tuple ε : Fin 5 → Bool matching sign of x_{i.succ} on i ≠ m, and fixing parity at m!
  let sgn : Fin 5 → Bool := fun i =>
    @ite _ (0 ≤ x.1 i.succ) (Classical.propDecidable _) true false
  have hsgn_abs : ∀ i : Fin 5, bSign (sgn i) * x.1 i.succ = |x.1 i.succ| := fun i => by
    simp only [sgn, bSign]
    by_cases h : 0 ≤ x.1 i.succ
    · simp [h, abs_of_nonneg h]
    · push Not at h; simp [not_le.mpr h, abs_of_neg h]
  let c0 := (Finset.univ.filter fun i : Fin 5 => sgn i = true).card
  let ε : Fin 5 → Bool := fun i => if i = m then (if c0 % 2 = 1 then sgn m else !sgn m) else sgn i
  have hε_odd : (Finset.univ.filter fun i : Fin 5 => ε i = true).card % 2 = 1 := by
    by_cases hc : c0 % 2 = 1
    · have : ε = sgn := by funext i; by_cases hi : i = m <;> simp [ε, hi, hc]
      rw [this]; exact hc
    · have h1 : (Finset.univ.filter fun i => ε i = true).card +
          (Finset.univ.filter fun i => sgn i = true).card =
          1 + 2 * ((Finset.univ.erase m).filter fun i => sgn i = true).card := by
        have hfeq : (Finset.univ.erase m).filter (fun i => ε i = true) =
            (Finset.univ.erase m).filter (fun i => sgn i = true) :=
          Finset.filter_congr fun i hi => by simp [ε, Finset.ne_of_mem_erase hi]
        have split_card : ∀ g : Fin 5 → Bool,
            (Finset.univ.filter fun i => g i = true).card =
              (if g m = true then 1 else 0) +
                ((Finset.univ.erase m).filter fun i => g i = true).card := fun g => by
          rw [Finset.card_filter, Finset.card_filter,
            ← Finset.add_sum_erase Finset.univ (fun i => if g i = true then 1 else 0)
              (Finset.mem_univ m)]
        rw [split_card ε, split_card sgn, hfeq]
        simp only [ε, ↓reduceIte, hc]
        cases sgn m <;> simp <;> omega
      change _ % 2 = 1
      have : c0 % 2 = 0 := by omega
      omega
  let f : Facet := ⟨ε, hε_odd⟩
  have hfx := hx f
  simp only [lorentzInner, facetNormal, Fin.cons_zero, Fin.cons_succ, f] at hfx
  -- Extract 4-term bound: |x_r| + ∑_{i ∈ top3} |x_i| ≤ x₀!
  -- Actually note bSign(ε m) x_m ≥ -|x_m|, and pick the BETTER of minimal!
  -- so |x_r| + ∑_{top3} |x_i| - |x_m| ≤ x₀! Since 3 |x_m| ≤ ∑_{top3} |x_i|, let S = ∑_{top3} |x_i|
  -- and M = |x_r|, a = |x_m|: M + S - a ≤ x₀ and a ≤ S / 3 => S - a ≥ 2 S / 3 and S ≤ (3/2)(x₀ - M)!
  -- S ≤ (3/2)(x₀ - M) and a ≤ (1/2)(x₀ - M)!
  -- For i ∈ top3, |x_i| ≤ M AND ∑_{top3} |x_i| = S:
  -- Case 1: S ≤ x₀ - M: ∑_{all} x_i² ≤ M² + S² + (S/3)² = M² + (10/9)(x₀ - M)²!
  -- Case 2: x₀ - M < S ≤ (3/2)(x₀ - M): let d = x₀ - M > 0; then a ≥ S - d, and S ≤ 3 d / 2, a ≤ d / 2!
  --   ∑_{top3} x_i² with each ≥ a and sum S: write y_i = |x_i| - a ≥ 0, ∑ y_i = S - 3a ≤ d - 2a!
  --   ∑_{top3} (a + y_i)² = 3 a² + 2 a (S - 3a) + ∑ y_i² ≤ 3 a² + 2 a (S - 3a) + (S - 3a)²
  --     = (S - 2a)² + 2 a² ≤ d² + 2 (d/2)² = (3/2) d²!! (Since S - 2a = (S - a) - a ≤ d - a ≤ d,
  --     in fact (d - a)² + 2 a² + a² = d² - 2 a d + 4 a² = d² + 2a(2a - d) ≤ d² since 0 ≤ a ≤ d/2!!)
  -- OMG!! (d - a)² + 3 a² = d² - 2ad + 4a² = d² - 2a(d - 2a) ≤ d² FOR ALL 0 ≤ a ≤ d/2!!
  have hpart_univ : ∀ g : Fin 5 → ℝ,
      ∑ i : Fin 5, g i = g r + g m + ∑ i ∈ top3, g i := by
    intro g
    rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ r)]
    change g r + ∑ i ∈ rem, g i = _
    rw [← Finset.add_sum_erase rem g hm_rem, add_assoc]
  set M := |x.1 r.succ|
  set a := |x.1 m.succ|
  set S := ∑ i ∈ top3, |x.1 i.succ|
  have hlin : M + S - a ≤ x.1 0 := by
    have h1 : ∑ i : Fin 5, bSign (ε i) / 2 * x.1 i.succ ≤ x.1 0 / 2 := by linarith
    rw [hpart_univ] at h1
    have hr' : bSign (ε r) / 2 * x.1 r.succ = M / 2 := by
      simp only [ε, hmr.symm, ↓reduceIte]
      have := hsgn_abs r; unfold M; linarith
    have hm' : -a / 2 ≤ bSign (ε m) / 2 * x.1 m.succ := by
      have habs : -a ≤ bSign (ε m) * x.1 m.succ := by
        cases ε m <;> simp [bSign] <;> linarith [neg_abs_le (x.1 m.succ), le_abs_self (x.1 m.succ)]
      linarith
    have ht' : ∑ i ∈ top3, bSign (ε i) / 2 * x.1 i.succ = S / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi => ?_
      have him : i ≠ m := Finset.ne_of_mem_erase hi
      simp only [ε, him, ↓reduceIte]
      have := hsgn_abs i; linarith
    linarith
  have ha_nn : 0 ≤ a := abs_nonneg _
  have ha_le : ∀ i ∈ top3, a ≤ |x.1 i.succ| := fun i hi =>
    hm_min i (Finset.mem_of_mem_erase hi)
  have h3a : 3 * a ≤ S := by
    have : ∑ _i ∈ top3, a ≤ ∑ i ∈ top3, |x.1 i.succ| := Finset.sum_le_sum fun i hi => ha_le i hi
    simp only [Finset.sum_const, htop3_card, nsmul_eq_mul, Nat.cast_ofNat] at this
    exact this
  set d := x.1 0 - M
  have hd_pos : 0 < d := by linarith [hyp_abs_coord_lt_x0 x r]
  have hSa : S - a ≤ d := by linarith
  have ha_half : 2 * a ≤ d := by linarith
  have hrest_sq : a ^ 2 + ∑ i ∈ top3, |x.1 i.succ| ^ 2 ≤ (10 / 9 : ℝ) * d ^ 2 := by
    have hy_nn : ∀ i ∈ top3, 0 ≤ |x.1 i.succ| - a := fun i hi => sub_nonneg.mpr (ha_le i hi)
    have hysum : ∑ i ∈ top3, (|x.1 i.succ| - a) = S - 3 * a := by
      simp [Finset.sum_sub_distrib, htop3_card, S]
    have hysq : ∑ i ∈ top3, (|x.1 i.succ| - a) ^ 2 ≤ (S - 3 * a) ^ 2 := by
      rw [← hysum]
      exact Finset.sum_sq_le_sq_sum_of_nonneg hy_nn
    have hexp : ∑ i ∈ top3, |x.1 i.succ| ^ 2 =
        3 * a ^ 2 + 2 * a * (S - 3 * a) + ∑ i ∈ top3, (|x.1 i.succ| - a) ^ 2 := by
      have : ∀ i : Fin 5, |x.1 i.succ| ^ 2 =
          a ^ 2 + 2 * a * (|x.1 i.succ| - a) + (|x.1 i.succ| - a) ^ 2 := fun _ => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hysum]
      simp [htop3_card]
    have h1 : a ^ 2 + ∑ i ∈ top3, |x.1 i.succ| ^ 2 ≤ 3 * a ^ 2 + (S - 2 * a) ^ 2 := by
      nlinarith
    have hS2a_le : S - 2 * a ≤ d - a := by linarith
    have hS2a_nn : 0 ≤ S - 2 * a := by linarith
    have h2 : (S - 2 * a) ^ 2 ≤ (d - a) ^ 2 := by nlinarith
    nlinarith [mul_nonneg ha_nn (by linarith : 0 ≤ d - 2 * a), sq_nonneg d]
  have hxsq : x.1 0 ^ 2 - 1 ≤ M ^ 2 + (10 / 9 : ℝ) * d ^ 2 := by
    have h := hyp_x0_sq x
    rw [hpart_univ] at h
    have habs_sq : ∀ i : Fin 5, x.1 i.succ ^ 2 = |x.1 i.succ| ^ 2 := fun i => (sq_abs _).symm
    simp_rw [habs_sq] at h
    linarith
  have h5M : 5 * M ^ 2 ≥ x.1 0 ^ 2 - 1 := by
    have h := hyp_x0_sq x
    have : ∑ i : Fin 5, x.1 i.succ ^ 2 ≤ ∑ _i : Fin 5, M ^ 2 :=
      Finset.sum_le_sum fun i _ => by
        rw [← sq_abs (x.1 i.succ)]
        have hle := hr_max i (Finset.mem_univ i)
        nlinarith [abs_nonneg (x.1 i.succ)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at this
    linarith
  -- M ≥ x₀ / 3 since 5 M² ≥ x₀² - 1 > (5/9) x₀² for x₀ > 4!
  have hM_lb : x.1 0 / 3 ≤ M := by
    have h1 : (x.1 0 / 3) ^ 2 ≤ M ^ 2 := by nlinarith
    nlinarith [abs_nonneg (x.1 r.succ)]
  -- From x₀² - M² = d(2 M + d) and x₀² - 1 ≤ M² + (10/9) d²:
  -- d (2 M - (1/9) d) ≤ 1! Since d ≤ (2/3) x₀ and M ≥ (1/3) x₀:
  -- 2 M - (1/9) d ≥ (16/27) x₀ > 2 (for x₀ > 4), so d ≤ 1/2!
  have hd_le : d ≤ 1 / 2 := by
    have h1 : d * (2 * M - (1 / 9 : ℝ) * d) ≤ 1 := by nlinarith
    have h2 : 2 < 2 * M - (1 / 9 : ℝ) * d := by linarith
    nlinarith
  refine ⟨r, sgn r, hx, ?_⟩
  rw [hsgn_abs r]
  exact hd_le

/-- Finite volume of the standard cusp `cuspEnd 4 true` via upper-half-space coordinates. -/
lemma hypVolume_cuspEnd_4_true : hypVolume (cuspEnd 4 true) < ⊤ := by
  have hmeas : MeasurableSet (cuspEnd 4 true) := by
    have : cuspEnd 4 true =
        P5 ∩ {x : HyperbolicSpace5 | x.1 0 - bSign true * x.1 (4 : Fin 5).succ ≤ 1 / 2} := rfl
    rw [this]
    refine measurableSet_P5.inter (isClosed_le ?_ continuous_const).measurableSet
    exact ((continuous_apply 0).comp continuous_subtype_val).sub
      (continuous_const.mul ((continuous_apply (4 : Fin 5).succ).comp continuous_subtype_val))
  -- Upper half-space map Φ : (Fin 4 → ℝ) × ℝ → (Fin 5 → ℝ),
  -- Φ(w, y) = (w₀/y, w₁/y, w₂/y, w₃/y, (y - (1 - ∑ wⱼ²)/y)/2)
  let box : Set ((Fin 4 → ℝ) × ℝ) :=
    {p | (∀ j : Fin 4, p.1 j ∈ Set.Icc (-1 : ℝ) 1) ∧ 2 ≤ p.2}
  have hboxM : MeasurableSet box := by
    have : box = (Set.univ.pi fun _ : Fin 4 => Set.Icc (-1 : ℝ) 1) ×ˢ Set.Ici (2 : ℝ) := by
      ext ⟨w, y⟩
      exact ⟨fun ⟨h1, h2⟩ => ⟨fun j _ => h1 j, h2⟩, fun ⟨h1, h2⟩ => ⟨fun j => h1 j trivial, h2⟩⟩
    rw [this]
    exact (MeasurableSet.univ_pi fun _ => measurableSet_Icc).prod measurableSet_Ici
  let Φ : (Fin 4 → ℝ) × ℝ → Fin 5 → ℝ := fun p i =>
    if h : i.1 < 4 then p.1 ⟨i.1, h⟩ / p.2
    else (p.2 - (1 - ∑ j : Fin 4, p.1 j ^ 2) / p.2) / 2
  have hΦ_x0 : ∀ p, 0 < p.2 →
      Real.sqrt (1 + ∑ i : Fin 5, Φ p i * Φ p i) =
        (p.2 + (1 + ∑ j : Fin 4, p.1 j ^ 2) / p.2) / 2 := by
    intro ⟨w, y⟩ hy
    have hrhs_pos : 0 < (y + (1 + ∑ j : Fin 4, w j ^ 2) / y) / 2 := by
      have : 0 ≤ ∑ j : Fin 4, w j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      positivity
    have hsq : 1 + ∑ i : Fin 5, Φ (w, y) i * Φ (w, y) i =
        ((y + (1 + ∑ j : Fin 4, w j ^ 2) / y) / 2) ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      have h4 : ∑ j : Fin 4, Φ (w, y) j.castSucc * Φ (w, y) j.castSucc =
          (∑ j : Fin 4, w j ^ 2) / y ^ 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [Φ, j.2]; ring
      have hlast : Φ (w, y) (Fin.last 4) = (y - (1 - ∑ j : Fin 4, w j ^ 2) / y) / 2 := by
        simp [Φ]
      rw [h4, hlast]
      field_simp
      ring
    rw [hsq, Real.sqrt_sq hrhs_pos.le]
  have hΦ_inj : Set.InjOn Φ box := by
    rintro ⟨w₁, y₁⟩ h₁ ⟨w₂, y₂⟩ h₂ heq
    have hy1 : 0 < y₁ := by linarith [h₁.2]
    have hy2 : 0 < y₂ := by linarith [h₂.2]
    have hx0 : Real.sqrt (1 + ∑ i : Fin 5, Φ (w₁, y₁) i * Φ (w₁, y₁) i) =
        Real.sqrt (1 + ∑ i : Fin 5, Φ (w₂, y₂) i * Φ (w₂, y₂) i) := by rw [heq]
    rw [hΦ_x0 (w₁, y₁) hy1, hΦ_x0 (w₂, y₂) hy2] at hx0
    have hv4 : (y₁ - (1 - ∑ j : Fin 4, w₁ j ^ 2) / y₁) / 2 =
        (y₂ - (1 - ∑ j : Fin 4, w₂ j ^ 2) / y₂) / 2 := congrFun heq 4
    have hdiff1 : (y₁ + (1 + ∑ j : Fin 4, w₁ j ^ 2) / y₁) / 2 -
        (y₁ - (1 - ∑ j : Fin 4, w₁ j ^ 2) / y₁) / 2 = y₁⁻¹ := by field_simp; ring
    have hdiff2 : (y₂ + (1 + ∑ j : Fin 4, w₂ j ^ 2) / y₂) / 2 -
        (y₂ - (1 - ∑ j : Fin 4, w₂ j ^ 2) / y₂) / 2 = y₂⁻¹ := by field_simp; ring
    dsimp only at hx0
    have hyinv : y₁⁻¹ = y₂⁻¹ := by linarith
    have hyeq : y₁ = y₂ := inv_injective hyinv
    subst hyeq
    refine Prod.ext (funext fun j => ?_) rfl
    have hj := congrFun heq ⟨j.1, by omega⟩
    simp only [Φ, j.2, ↓reduceDIte] at hj
    exact (div_left_inj' hy1.ne').mp hj
  -- Inclusion hyperboloidChart ⁻¹' (cuspEnd 4 true) ⊆ Φ '' box:
  have hsub : hyperboloidChart ⁻¹' (cuspEnd 4 true) ⊆ Φ '' box := by
    intro v hv
    set x := hyperboloidChart v
    rcases hv with ⟨hxP5, hcusp⟩
    simp only [bSign, ↓reduceIte, one_mul] at hcusp
    have hdiff_pos : 0 < x.1 0 - v 4 := by
      have hlt : |v 4| < x.1 0 := hyp_abs_coord_lt_x0 x 4
      rw [abs_lt] at hlt; exact sub_pos.mpr hlt.2
    let y : ℝ := (x.1 0 - v 4)⁻¹
    have hy2 : 2 ≤ y := by
      rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ hdiff_pos hcusp
    have hy_pos : 0 < y := by linarith
    let w : Fin 4 → ℝ := fun j => v ⟨j.1, by omega⟩ * y
    refine ⟨(w, y), ⟨fun j => ?_, hy2⟩, ?_⟩
    · have hineq : ∀ f : Facet, f.1 4 = true →
          ∑ k : Fin 4, bSign (f.1 ⟨k.1, by omega⟩) * w k ≤ 1 := by
        intro f hf4
        have hf := hxP5 f
        simp only [lorentzInner, facetNormal, Fin.cons_zero, Fin.cons_succ] at hf
        rw [Fin.sum_univ_castSucc] at hf
        change -(1 / 2 * x.1 0) +
          ((∑ k : Fin 4, bSign (f.1 ⟨k.1, by omega⟩) / 2 * v ⟨k.1, by omega⟩) +
            bSign (f.1 4) / 2 * v 4) ≤ 0 at hf
        rw [hf4] at hf; simp only [bSign, ↓reduceIte] at hf
        have h1 : ∑ k : Fin 4, bSign (f.1 ⟨k.1, by omega⟩) * v ⟨k.1, by omega⟩ ≤
            x.1 0 - v 4 := by
          have : ∑ k : Fin 4, bSign (f.1 ⟨k.1, by omega⟩) / 2 * v ⟨k.1, by omega⟩ =
              (∑ k : Fin 4, bSign (f.1 ⟨k.1, by omega⟩) * v ⟨k.1, by omega⟩) / 2 := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun _ _ => by ring
          dsimp only [bSign] at this ⊢
          rw [this] at hf; linarith
        have h2 := mul_le_mul_of_nonneg_right h1 hy_pos.le
        rw [mul_inv_cancel₀ hdiff_pos.ne', Finset.sum_mul] at h2
        simpa only [w, mul_assoc] using h2
      have ha0 := hineq (cuspA 0) rfl; have hb0 := hineq (cuspB 0) rfl
      have ha1 := hineq (cuspA 1) rfl; have hb1 := hineq (cuspB 1) rfl
      have ha2 := hineq (cuspA 2) rfl; have hb2 := hineq (cuspB 2) rfl
      have ha3 := hineq (cuspA 3) rfl; have hb3 := hineq (cuspB 3) rfl
      have e0 : -w 0 - w 1 - w 2 - w 3 ≤ 1 := by simp [Fin.sum_univ_four, cuspA, mkFacet, bSign] at ha0; linarith
      have f0 : w 0 + w 1 + w 2 + w 3 ≤ 1 := by simp [Fin.sum_univ_four, cuspB, mkFacet, bSign] at hb0; linarith
      have e1 : w 0 + w 1 - w 2 - w 3 ≤ 1 := by simp [Fin.sum_univ_four, cuspA, mkFacet, bSign] at ha1; linarith
      have f1 : -w 0 - w 1 + w 2 + w 3 ≤ 1 := by simp [Fin.sum_univ_four, cuspB, mkFacet, bSign] at hb1; linarith
      have e2 : w 0 - w 1 + w 2 - w 3 ≤ 1 := by simp [Fin.sum_univ_four, cuspA, mkFacet, bSign] at ha2; linarith
      have f2 : -w 0 + w 1 - w 2 + w 3 ≤ 1 := by simp [Fin.sum_univ_four, cuspB, mkFacet, bSign] at hb2; linarith
      have e3 : -w 0 + w 1 + w 2 - w 3 ≤ 1 := by simp [Fin.sum_univ_four, cuspA, mkFacet, bSign] at ha3; linarith
      have f3 : w 0 - w 1 - w 2 + w 3 ≤ 1 := by simp [Fin.sum_univ_four, cuspB, mkFacet, bSign] at hb3; linarith
      change -1 ≤ w j ∧ w j ≤ 1
      fin_cases j
      · change -1 ≤ w 0 ∧ w 0 ≤ 1; constructor <;> linarith
      · change -1 ≤ w 1 ∧ w 1 ≤ 1; constructor <;> linarith
      · change -1 ≤ w 2 ∧ w 2 ≤ 1; constructor <;> linarith
      · change -1 ≤ w 3 ∧ w 3 ≤ 1; constructor <;> linarith
    · ext i
      by_cases hi : i.1 < 4
      · simp only [Φ, hi, ↓reduceDIte, w, mul_div_cancel_right₀ _ hy_pos.ne']
      · have hi4 : i = 4 := by omega
        subst hi4
        change (y - (1 - ∑ k : Fin 4, w k ^ 2) / y) / 2 = v 4
        have hprod : (x.1 0 - v 4) * (x.1 0 + v 4) =
            1 + ∑ k : Fin 4, v k.castSucc ^ 2 := by
          have hs := hyp_x0_sq x
          rw [Fin.sum_univ_castSucc] at hs
          have hsc : ∀ k : Fin 5, x.1 k.succ = v k := fun _ => rfl
          simp only [hsc] at hs
          change x.1 0 ^ 2 = 1 + ((∑ k : Fin 4, v k.castSucc ^ 2) + v 4 ^ 2) at hs
          linarith
        have hdy : (x.1 0 - v 4) * y = 1 := mul_inv_cancel₀ hdiff_pos.ne'
        have hw2 : ∑ k : Fin 4, w k ^ 2 = (∑ k : Fin 4, v k.castSucc ^ 2) * y ^ 2 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by change (v k.castSucc * y) ^ 2 = _; ring
        rw [hw2]
        have hsum_y : x.1 0 + v 4 = (1 + ∑ k : Fin 4, v k.castSucc ^ 2) * y := by
          have := congrArg (· * y) hprod
          have hl : (x.1 0 - v 4) * (x.1 0 + v 4) * y =
              ((x.1 0 - v 4) * y) * (x.1 0 + v 4) := by ring
          rw [hl, hdy, one_mul] at this; exact this
        have hdiff_y : x.1 0 - v 4 = 1 / y := by field_simp; linarith
        have hv4_eq : 2 * v 4 = (1 + ∑ k : Fin 4, v k.castSucc ^ 2) * y - 1 / y := by linarith
        field_simp at hv4_eq ⊢
        linarith
  -- Compute derivative DΦ(w, y) and its determinant y⁻⁵ * x₀ on box:
  let dΦ (p : (Fin 4 → ℝ) × ℝ) : ((Fin 4 → ℝ) × ℝ) →L[ℝ] (Fin 5 → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin 5 =>
      if h : i.1 < 4 then
        (p.2⁻¹) • ((ContinuousLinearMap.proj (R := ℝ) ⟨i.1, h⟩).comp
          (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) ℝ)) -
          (p.1 ⟨i.1, h⟩ / p.2 ^ 2) • ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) ℝ
      else
        (p.2⁻¹) • (∑ j : Fin 4, p.1 j •
            ((ContinuousLinearMap.proj (R := ℝ) j).comp
              (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) ℝ))) +
          ((1 + (1 - ∑ j : Fin 4, p.1 j ^ 2) / p.2 ^ 2) / 2) •
            ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) ℝ
  have hdΦ : ∀ p ∈ box, HasFDerivAt Φ (dΦ p) p := by
    rintro ⟨w, y⟩ hp
    have hy : y ≠ 0 := by linarith [hp.2]
    refine hasFDerivAt_pi.mpr fun i => ?_
    have hyf : HasFDerivAt (fun q : (Fin 4 → ℝ) × ℝ => q.2)
        (ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) ℝ) (w, y) :=
      (ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) ℝ).hasFDerivAt
    have hyinv : HasFDerivAt (fun q : (Fin 4 → ℝ) × ℝ => q.2⁻¹)
        ((-(y ^ 2)⁻¹) • ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) ℝ) (w, y) := by
      refine ((hasDerivAt_inv hy).hasFDerivAt.comp (w, y) hyf).congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨dw, dy⟩
      simp [mul_comm]
    let pr4 : Fin 4 → ((Fin 4 → ℝ) × ℝ) →L[ℝ] ℝ := fun j =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j).comp
        (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) ℝ)
    by_cases hi : i.1 < 4
    · dsimp only [Φ, dΦ]; simp only [hi, ↓reduceDIte]
      have hdiv := (pr4 ⟨i.1, hi⟩).hasFDerivAt.mul hyinv
      have hfn : (fun q : (Fin 4 → ℝ) × ℝ => q.1 ⟨i.1, hi⟩ / q.2) =
          ((fun q : (Fin 4 → ℝ) × ℝ => pr4 ⟨i.1, hi⟩ q) * fun q => q.2⁻¹) := by
        funext q; exact div_eq_mul_inv _ _
      rw [hfn]
      refine hdiv.congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨dw, dy⟩
      simp [pr4, div_eq_mul_inv]; ring
    · dsimp only [Φ, dΦ]; simp only [hi, ↓reduceDIte]
      have hnum : HasFDerivAt (fun q : (Fin 4 → ℝ) × ℝ => 1 - ∑ j : Fin 4, q.1 j ^ 2)
          (-(∑ j : Fin 4, (2 * w j) • pr4 j)) (w, y) := by
        have hs : HasFDerivAt (fun q : (Fin 4 → ℝ) × ℝ => ∑ j : Fin 4, q.1 j ^ 2)
            (∑ j : Fin 4, (2 * w j) • pr4 j) (w, y) := by
          refine HasFDerivAt.fun_sum fun j _ => ?_
          have hmul := ((pr4 j).hasFDerivAt (x := (w, y))).mul ((pr4 j).hasFDerivAt (x := (w, y)))
          have hsqf : (fun q : (Fin 4 → ℝ) × ℝ => q.1 j ^ 2) =
              ((fun q : (Fin 4 → ℝ) × ℝ => pr4 j q) * fun q => pr4 j q) := by
            funext q; exact sq (q.1 j)
          rw [hsqf]
          refine hmul.congr_fderiv ?_
          apply ContinuousLinearMap.ext; rintro ⟨dw, dy⟩; simp [pr4]; ring
        exact ((hasFDerivAt_const (1 : ℝ) (w, y)).sub hs).congr_fderiv (zero_sub _)
      have htot := (hyf.sub (hnum.mul hyinv)).mul (hasFDerivAt_const (2⁻¹ : ℝ) (w, y))
      have htf : (fun q : (Fin 4 → ℝ) × ℝ => (q.2 - (1 - ∑ j : Fin 4, q.1 j ^ 2) / q.2) / 2) =
          (((fun q : (Fin 4 → ℝ) × ℝ => q.2) -
            (fun q => 1 - ∑ j : Fin 4, q.1 j ^ 2) * fun q => q.2⁻¹) * fun _ => (2⁻¹ : ℝ)) := by
        funext q; simp [div_eq_mul_inv]
      rw [htf]
      refine htot.congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨dw, dy⟩
      simp only [pr4, add_apply, smul_apply, sum_apply, sub_apply, neg_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        zero_apply, smul_eq_mul]
      field_simp
      simp_rw [mul_assoc (2 : ℝ)]
      rw [← Finset.mul_sum]
      ring
  -- Equivalence ((Fin 4 → ℝ) × ℝ) ≃ₗ[ℝ] (Fin 5 → ℝ) preserving volume and computing det:
  let equiv5 : ((Fin 4 → ℝ) × ℝ) ≃ₗ[ℝ] (Fin 5 → ℝ) :=
    { toFun := fun p i => if h : i.1 < 4 then p.1 ⟨i.1, h⟩ else p.2
      map_add' := fun p q => by ext i; by_cases h : i.1 < 4 <;> simp [h]
      map_smul' := fun c p => by ext i; by_cases h : i.1 < 4 <;> simp [h]
      invFun := fun v => (fun j => v j.castSucc, v 4)
      left_inv := fun ⟨w, y⟩ => by
        refine Prod.ext (funext fun j => ?_) ?_
        · simp [j.2]
        · simp
      right_inv := fun v => by
        ext i
        by_cases h : i.1 < 4
        · simp [h]
        · have hi4 : i = 4 := by omega
          subst hi4; simp }
  let equiv5CLM : ((Fin 4 → ℝ) × ℝ) ≃L[ℝ] (Fin 5 → ℝ) :=
    equiv5.toContinuousLinearEquiv
  -- Compute |(dΦ p ∘ equiv5⁻¹).det| = y⁻⁵ * x₀ via Schur complement (1 row elimination!):
  have hdet_dΦ : ∀ p ∈ box,
      |((dΦ p).comp (equiv5CLM.symm : (Fin 5 → ℝ) →L[ℝ] ((Fin 4 → ℝ) × ℝ))).det| =
        p.2⁻¹ ^ 5 * ((p.2 + (1 + ∑ j : Fin 4, p.1 j ^ 2) / p.2) / 2) := by
    rintro ⟨w, y⟩ hp
    have hy_pos : 0 < y := by linarith [hp.2]
    have hy : y ≠ 0 := hy_pos.ne'
    let M : Matrix (Fin 5) (Fin 5) ℝ :=
      LinearMap.toMatrix'
        ((dΦ (w, y)).comp (equiv5CLM.symm : (Fin 5 → ℝ) →L[ℝ] ((Fin 4 → ℝ) × ℝ))).toLinearMap
    let x0 : ℝ := (y + (1 + ∑ j : Fin 4, w j ^ 2) / y) / 2
    let wExt : Fin 5 → ℝ := fun j => if h : j.1 < 4 then w ⟨j.1, h⟩ else 0
    let Lm : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j =>
      if i = j then 1 else if i = 4 then wExt j else 0
    let Um : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j =>
      if i = j then (if i = 4 then y⁻¹ * x0 else y⁻¹)
      else if j = 4 then -(wExt i / y ^ 2)
      else 0
    have hLU : M = Lm * Um := by
      ext i j
      have hMij : M i j = dΦ (w, y) (equiv5.symm (Pi.single j 1)) i := rfl
      rw [hMij, Matrix.mul_apply]
      by_cases hi : i.1 < 4
      · have hi4 : i ≠ 4 := by omega
        have hsum : ∑ k : Fin 5, Lm i k * Um k j = Um i j := by
          rw [Finset.sum_eq_single i]
          · simp [Lm]
          · intro k _ hki; simp [Lm, hi4, Ne.symm hki]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [hsum]
        by_cases hj : j.1 < 4
        · have hj4 : j ≠ 4 := by omega
          by_cases hij : i = j
          · subst hij; simp [dΦ, hi, hj4, equiv5, Um]
          · have hcast : (⟨i.1, hi⟩ : Fin 4).castSucc ≠ j := fun h =>
              hij (Fin.ext (by simpa using congrArg Fin.val h))
            have h4j : (4 : Fin 5) ≠ j := hj4.symm
            have hl : dΦ (w, y) (equiv5.symm (Pi.single (M := fun _ : Fin 5 => ℝ) j 1)) i =
                y⁻¹ * Pi.single (M := fun _ : Fin 5 => ℝ) j (1 : ℝ) (⟨i.1, hi⟩ : Fin 4).castSucc -
                  (w ⟨i.1, hi⟩ / y ^ 2) * Pi.single (M := fun _ : Fin 5 => ℝ) j (1 : ℝ) 4 := by
              simp [dΦ, hi, equiv5]
            rw [hl, Pi.single_eq_of_ne (M := fun _ : Fin 5 => ℝ) hcast,
              Pi.single_eq_of_ne (M := fun _ : Fin 5 => ℝ) h4j]
            simp [Um, hij, hj4]
        · have hj4 : j = 4 := by omega
          subst hj4
          have hcast : (⟨i.1, hi⟩ : Fin 4).castSucc = i := Fin.ext rfl
          simp [dΦ, hi, hi4, equiv5, Um, wExt, Pi.single_apply, hcast]
      · have hi4 : i = 4 := by omega
        subst hi4
        by_cases hj : j.1 < 4
        · have hj4 : j ≠ 4 := by omega
          rw [Finset.sum_eq_single j]
          · have h4n : ¬((4 : Fin 5).1 < 4) := by omega
            have hl : dΦ (w, y) (equiv5.symm (Pi.single (M := fun _ : Fin 5 => ℝ) j 1)) 4 =
                y⁻¹ * (∑ b : Fin 4, w b *
                    Pi.single (M := fun _ : Fin 5 => ℝ) j (1 : ℝ) b.castSucc) +
                  ((1 + (1 - ∑ b : Fin 4, w b ^ 2) / y ^ 2) / 2) *
                    Pi.single (M := fun _ : Fin 5 => ℝ) j (1 : ℝ) 4 := by
              dsimp only [dΦ, equiv5]
              simp only [ContinuousLinearMap.pi_apply, h4n, ↓reduceDIte, add_apply, smul_apply,
                sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
                ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
                LinearEquiv.coe_symm_mk, smul_eq_mul]
            change dΦ (w, y) (equiv5.symm (Pi.single (M := fun _ : Fin 5 => ℝ) j 1)) 4 =
              Lm 4 j * Um j j
            rw [hl, Pi.single_eq_of_ne (M := fun _ : Fin 5 => ℝ) hj4.symm, mul_zero, add_zero,
              Finset.sum_eq_single ⟨j.1, hj⟩]
            · have hcj : (⟨j.1, hj⟩ : Fin 4).castSucc = j := Fin.ext rfl
              rw [hcj, Pi.single_eq_same (M := fun _ : Fin 5 => ℝ)]
              have hL : Lm 4 j = w ⟨j.1, hj⟩ := by
                simp [Lm, hj4.symm, wExt, hj]
              have hU : Um j j = y⁻¹ := by simp [Um, hj4]
              rw [hL, hU]; ring
            · intro b _ hb
              have hcb : b.castSucc ≠ j := fun h =>
                hb (Fin.ext (by simpa using congrArg Fin.val h))
              rw [Pi.single_eq_of_ne (M := fun _ : Fin 5 => ℝ) hcb, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro k _ hkj; simp [Um, hkj, hj4]
          · intro h; exact absurd (Finset.mem_univ j) h
        · have hj4 : j = 4 := by omega
          subst hj4
          rw [Fin.sum_univ_castSucc]
          have h4sum : ∑ k : Fin 4, Lm 4 k.castSucc * Um k.castSucc 4 =
              -(∑ k : Fin 4, w k ^ 2) / y ^ 2 := by
            rw [neg_div, Finset.sum_div]
            simp only [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hk4 : k.castSucc ≠ (4 : Fin 5) := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            simp [Lm, Um, hk4, hk4.symm, wExt, k.2]; ring
          have hlast : Lm 4 (Fin.last 4) * Um (Fin.last 4) 4 = y⁻¹ * x0 := by
            change Lm 4 4 * Um 4 4 = _; simp [Lm, Um]
          rw [h4sum, hlast]
          have hd44 : dΦ (w, y) (equiv5.symm (Pi.single 4 1)) 4 =
              (1 + (1 - ∑ j : Fin 4, w j ^ 2) / y ^ 2) / 2 := by
            have heq : equiv5.symm (Pi.single (M := fun _ : Fin 5 => ℝ) (4 : Fin 5) (1 : ℝ)) =
                (0, 1) := by
              refine Prod.ext (funext fun k => ?_) ?_
              · change Pi.single (M := fun _ : Fin 5 => ℝ) (4 : Fin 5) (1 : ℝ) k.castSucc = 0
                exact Pi.single_eq_of_ne (M := fun _ : Fin 5 => ℝ)
                  (fun h : k.castSucc = (4 : Fin 5) => by
                    have hk : k.1 = 4 := congrArg Fin.val h; omega) 1
              · change Pi.single (M := fun _ : Fin 5 => ℝ) (4 : Fin 5) (1 : ℝ) 4 = 1
                exact Pi.single_eq_same (M := fun _ : Fin 5 => ℝ) (4 : Fin 5) (1 : ℝ)
            rw [heq]
            change y⁻¹ * (∑ j : Fin 4, w j * (0 : ℝ)) +
              ((1 + (1 - ∑ j : Fin 4, w j ^ 2) / y ^ 2) / 2) * 1 = _
            simp
          rw [hd44]
          dsimp only [x0]
          field_simp
          ring
    have hdetL : Lm.det = 1 := by
      refine (Matrix.det_of_isLowerTriangular (M := Lm) fun a b hab => ?_).trans ?_
      · have hab' : a.1 < b.1 := hab
        have ha4 : a ≠ 4 := fun h => by subst h; omega
        have hne : a ≠ b := ne_of_lt hab
        simp [Lm, hne, ha4]
      · rw [Fin.prod_univ_five]; simp [Lm]
    have hdetU : Um.det = y⁻¹ ^ 5 * x0 := by
      refine (Matrix.det_of_isUpperTriangular (M := Um) fun a b hab => ?_).trans ?_
      · have hab' : b.1 < a.1 := hab
        have hb4 : b ≠ 4 := fun h => by subst h; omega
        have hne : a ≠ b := ne_of_gt hab
        simp [Um, hne, hb4]
      · rw [Fin.prod_univ_five]; simp [Um]; ring
    have hdetM : M.det = y⁻¹ ^ 5 * x0 := by rw [hLU, Matrix.det_mul, hdetL, hdetU, one_mul]
    have hx0_pos : 0 < x0 := by
      have : 0 ≤ ∑ j : Fin 4, w j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      positivity
    have hM_eq : ((dΦ (w, y)).comp
        (equiv5CLM.symm : (Fin 5 → ℝ) →L[ℝ] ((Fin 4 → ℝ) × ℝ))).det = M.det := by
      change LinearMap.det _ = M.det
      rw [← LinearMap.det_toMatrix']
    rw [hM_eq, hdetM, abs_of_pos (by positivity)]
  -- Transfer via equiv5 to (Fin 5 → ℝ) → (Fin 5 → ℝ) and evaluate the integral!
  let box5 : Set (Fin 5 → ℝ) :=
    (Set.Icc (-1 : ℝ) 1) |> fun I =>
      Set.univ.pi fun i : Fin 5 => if i.1 < 4 then I else Set.Ici (2 : ℝ)
  have hbox5M : MeasurableSet box5 :=
    MeasurableSet.univ_pi fun i => by
      by_cases h : i.1 < 4 <;> simp [h, measurableSet_Icc, measurableSet_Ici]
  have hbox5_eq : equiv5.symm '' box5 = box := by
    ext ⟨w, y⟩
    simp only [Set.mem_image, box5, Set.mem_univ_pi, box]
    constructor
    · rintro ⟨v, hv, heq⟩
      have hvw : ∀ j : Fin 4, w j = v j.castSucc := fun j =>
        congrFun (congrArg Prod.fst heq.symm) j
      have hvy : y = v 4 := congrArg Prod.snd heq.symm
      refine ⟨fun j => by dsimp only; rw [hvw j]; simpa [j.2] using hv j.castSucc,
        by dsimp only; rw [hvy]; simpa using hv 4⟩
    · rintro ⟨hw, hy⟩
      refine ⟨equiv5 (w, y), fun i => ?_, equiv5.symm_apply_apply _⟩
      by_cases h : i.1 < 4
      · simp [equiv5, h, hw ⟨i.1, h⟩]
      · simp [equiv5, h, hy]
  let Ψ : (Fin 5 → ℝ) → (Fin 5 → ℝ) := Φ ∘ equiv5CLM.symm
  have hΨ_img : Ψ '' box5 = Φ '' box := by
    rw [Set.image_comp, ← hbox5_eq]; rfl
  have hΨ_inj : Set.InjOn Ψ box5 := by
    intro a ha b hb h
    apply equiv5.symm.injective
    apply hΦ_inj
    · rw [← hbox5_eq]; exact ⟨a, ha, rfl⟩
    · rw [← hbox5_eq]; exact ⟨b, hb, rfl⟩
    · exact h
  have hΨ_deriv : ∀ u ∈ box5,
      HasFDerivWithinAt Ψ
        ((dΦ (equiv5.symm u)).comp (equiv5CLM.symm : (Fin 5 → ℝ) →L[ℝ] _)) box5 u := by
    intro u hu
    have hp : equiv5.symm u ∈ box := by rw [← hbox5_eq]; exact ⟨u, hu, rfl⟩
    exact ((hdΦ _ hp).comp u equiv5CLM.symm.hasFDerivAt).hasFDerivWithinAt
  rw [hypVolume_apply hmeas]
  refine lt_of_le_of_lt (lintegral_mono_set (hsub.trans_eq hΨ_img.symm)) ?_
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hbox5M hΨ_deriv hΨ_inj]
  have hsimp : ∫⁻ u in box5,
      ENNReal.ofReal |((dΦ (equiv5.symm u)).comp (equiv5CLM.symm : (Fin 5 → ℝ) →L[ℝ] _)).det| *
        ENNReal.ofReal (Real.sqrt (1 + ∑ i : Fin 5, Ψ u i * Ψ u i))⁻¹ =
      ∫⁻ u in box5, ENNReal.ofReal ((u 4)⁻¹ ^ 5) := by
    refine setLIntegral_congr_fun hbox5M fun u hu => ?_
    have hp : equiv5.symm u ∈ box := by rw [← hbox5_eq]; exact ⟨u, hu, rfl⟩
    have hy : 0 < (equiv5.symm u).2 := by linarith [hp.2]
    rw [hdet_dΦ _ hp]
    change _ * ENNReal.ofReal
      (Real.sqrt (1 + ∑ i : Fin 5, Φ (equiv5.symm u) i * Φ (equiv5.symm u) i))⁻¹ = _
    rw [hΦ_x0 _ hy]
    set x0 := ((equiv5.symm u).2 + (1 + ∑ j : Fin 4, (equiv5.symm u).1 j ^ 2) / (equiv5.symm u).2) / 2
    have hx0 : 0 < x0 := by
      have : 0 ≤ ∑ j : Fin 4, (equiv5.symm u).1 j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      positivity
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, mul_inv_cancel₀ hx0.ne', mul_one]
    rfl
  rw [hsimp]
  -- Cover `box5 = [-1,1]^4 × [2, ∞)` by unit slabs `[-1,1]^4 × [n+2, n+3)` and telescope:
  let slab (n : ℕ) : Set (Fin 5 → ℝ) :=
    Set.univ.pi fun i : Fin 5 =>
      if i.1 < 4 then Set.Icc (-1 : ℝ) 1 else Set.Ico ((n : ℝ) + 2) ((n : ℝ) + 3)
  have hcover : box5 = ⋃ n : ℕ, slab n := by
    ext u; simp only [box5, slab, Set.mem_univ_pi, Set.mem_iUnion]
    constructor
    · intro hu
      have hu4 : 2 ≤ u 4 := by simpa using hu 4
      refine ⟨Nat.floor (u 4 - 2), fun i => ?_⟩
      by_cases h : i.1 < 4
      · have hi : u i ∈ (if i.1 < 4 then Set.Icc (-1 : ℝ) 1 else Set.Ici 2) := hu i
        change u i ∈ if i.1 < 4 then Set.Icc (-1 : ℝ) 1 else _
        rw [if_pos h] at hi ⊢; exact hi
      · have hi4 : i = 4 := by omega
        subst hi4
        have h4n : ¬((4 : Fin 5).1 < 4) := by omega
        change u 4 ∈ if (4 : Fin 5).1 < 4 then _ else Set.Ico ((↑⌊u 4 - 2⌋₊ : ℝ) + 2) _
        rw [if_neg h4n, Set.mem_Ico]
        exact ⟨by linarith [Nat.floor_le (sub_nonneg.mpr hu4)],
          by linarith [Nat.lt_floor_add_one (u 4 - 2)]⟩
    · rintro ⟨n, hn⟩ i
      by_cases h : i.1 < 4
      · have hi : u i ∈ (if i.1 < 4 then Set.Icc (-1 : ℝ) 1 else Set.Ico ((n : ℝ) + 2) _) := hn i
        change u i ∈ if i.1 < 4 then Set.Icc (-1 : ℝ) 1 else Set.Ici 2
        rw [if_pos h] at hi ⊢; exact hi
      · have hi4 : i = 4 := by omega
        subst hi4
        have h4n : ¬((4 : Fin 5).1 < 4) := by omega
        have h4 : u 4 ∈ Set.Ico ((n : ℝ) + 2) ((n : ℝ) + 3) := by simpa using hn 4
        change u 4 ∈ if (4 : Fin 5).1 < 4 then _ else Set.Ici (2 : ℝ)
        rw [if_neg h4n, Set.mem_Ici]
        linarith [h4.1, Nat.cast_nonneg (α := ℝ) n]
  rw [hcover]
  refine lt_of_le_of_lt (lintegral_iUnion_le _ _) ?_
  have hterm : ∀ n : ℕ,
      ∫⁻ u in slab n, ENNReal.ofReal ((u 4)⁻¹ ^ 5) ≤
        ENNReal.ofReal (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) * ENNReal.ofReal 16 := by
    intro n
    have hslabM : MeasurableSet (slab n) := MeasurableSet.univ_pi fun i => by
      by_cases h : i.1 < 4 <;> simp [h, measurableSet_Icc, measurableSet_Ico]
    have hbound : ∀ u ∈ slab n,
        ENNReal.ofReal ((u 4)⁻¹ ^ 5) ≤
          ENNReal.ofReal (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) := by
      intro u hu
      have hs : u 4 ∈ Set.Ico ((n : ℝ) + 2) ((n : ℝ) + 3) := by simpa [slab] using hu 4
      set s := u 4
      apply ENNReal.ofReal_le_ofReal
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hs2 : 2 ≤ s := by linarith [hs.1]
      have hs_pos : 0 < s := by linarith
      have h1 : s⁻¹ ^ 5 ≤ s⁻¹ ^ 2 := by
        have hinv1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        have hinv0 : 0 ≤ s⁻¹ := by positivity
        have : s⁻¹ ^ 3 ≤ 1 := by nlinarith [sq_nonneg s⁻¹]
        calc s⁻¹ ^ 5 = s⁻¹ ^ 2 * s⁻¹ ^ 3 := by ring
          _ ≤ s⁻¹ ^ 2 * 1 := mul_le_mul_of_nonneg_left this (sq_nonneg _)
          _ = s⁻¹ ^ 2 := mul_one _
      have h2 : s⁻¹ ^ 2 ≤ ((n : ℝ) + 2)⁻¹ ^ 2 := by
        have hle : s⁻¹ ≤ ((n : ℝ) + 2)⁻¹ := inv_anti₀ (by linarith) hs.1
        simpa only [sq] using mul_self_le_mul_self (inv_nonneg.mpr hs_pos.le) hle
      have h3 : ((n : ℝ) + 2)⁻¹ ^ 2 ≤ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
        have hp1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
        have hp2 : (0 : ℝ) < (n : ℝ) + 2 := by linarith
        rw [div_sub_div _ _ hp1.ne' hp2.ne', inv_pow]
        field_simp
        linarith
      exact h1.trans (h2.trans h3)
    refine (setLIntegral_mono' hslabM hbound).trans ?_
    rw [setLIntegral_const]
    have hvol : volume (slab n) = ENNReal.ofReal 16 := by
      dsimp only [slab]
      rw [MeasureTheory.volume_pi, Measure.pi_pi, Fin.prod_univ_five]
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 5).1 = 3 from rfl, show (4 : Fin 5).1 = 4 from rfl,
        show (0 : ℕ) < 4 by omega, show (1 : ℕ) < 4 by omega, show (2 : ℕ) < 4 by omega,
        show (3 : ℕ) < 4 by omega, show ¬(4 : ℕ) < 4 by omega, ↓reduceIte,
        Real.volume_Icc, Real.volume_Ico,
        show (1 : ℝ) - -1 = 2 by norm_num, show ((n : ℝ) + 3) - ((n : ℝ) + 2) = 1 by ring,
        ENNReal.ofReal_one, mul_one]
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [hvol]
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hterm) ?_
  rw [ENNReal.tsum_mul_right]
  refine ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
  rw [ENNReal.tsum_eq_iSup_nat]
  refine lt_of_le_of_lt (iSup_le fun N : ℕ => ?_) (show (1 : ℝ≥0∞) < ⊤ from ENNReal.one_lt_top)
  have htel : ∑ n ∈ Finset.range N,
      ENNReal.ofReal (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) =
      ENNReal.ofReal (1 - 1 / ((N : ℝ) + 1)) := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, ← ENNReal.ofReal_add]
      · congr 1; push_cast; ring
      · have : 1 / ((k : ℝ) + 1) ≤ 1 :=
          div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
        linarith
      · have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hk2 : (k : ℝ) + 1 ≤ (k : ℝ) + 2 := by linarith
        linarith [one_div_le_one_div_of_le hk1 hk2]
  rw [htel, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by
    have : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
    linarith)

/-- Coordinate permutation + sign-flip symmetries of `P₅` mapping every `cuspEnd r s` to
`cuspEnd 4 true`. -/
lemma hypVolume_cuspEnd (r : Fin 5) (s : Bool) : hypVolume (cuspEnd r s) < ⊤ := by
  -- Swap coordinate r with 4, and if s = false flip signs of r and one other coordinate!
  let σ : Equiv.Perm (Fin 5) := Equiv.swap r 4
  let flip : Fin 5 → Bool := fun i =>
    if s then false else if i = 4 ∨ i = 0 then true else false
  let lin : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) :=
    { toFun := fun x => Fin.cons (x 0) (fun i => (if flip i then -1 else 1) * x (σ i).succ)
      map_add' := fun x y => by
        ext k; refine Fin.cases ?_ (fun i => ?_) k <;> simp [mul_add]
      map_smul' := fun c x => by
        ext k; refine Fin.cases ?_ (fun i => ?_) k
        · simp
        · simp [mul_left_comm] }
  let linInv : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) :=
    { toFun := fun x => Fin.cons (x 0)
        (fun i => (if flip (σ.symm i) then -1 else 1) * x (σ.symm i).succ)
      map_add' := fun x y => by
        ext k; refine Fin.cases ?_ (fun i => ?_) k <;> simp [mul_add]
      map_smul' := fun c x => by
        ext k; refine Fin.cases ?_ (fun i => ?_) k
        · simp
        · simp [mul_left_comm] }
  have hli : ∀ x, linInv (lin x) = x := fun x => by
    ext k; refine Fin.cases rfl (fun i => ?_) k
    simp only [lin, linInv, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_succ, σ.apply_symm_apply]
    cases flip (σ.symm i) <;> simp
  have hri : ∀ x, lin (linInv x) = x := fun x => by
    ext k; refine Fin.cases rfl (fun i => ?_) k
    simp only [lin, linInv, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_succ, σ.symm_apply_apply]
    cases flip i <;> simp
  let e : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ) :=
    { lin with invFun := linInv, left_inv := hli, right_inv := hri }
  have hpres : ∀ x y, lorentzInner (e x) (e y) = lorentzInner x y := fun x y => by
    simp only [e, lin, lorentzInner, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Fin.cons_zero, Fin.cons_succ]
    congr 1
    have hsq : ∀ i : Fin 5,
        ((if flip i then (-1 : ℝ) else 1) * x (σ i).succ) *
          ((if flip i then (-1 : ℝ) else 1) * y (σ i).succ) =
          x (σ i).succ * y (σ i).succ := fun i => by cases flip i <;> simp
    simp_rw [hsq]
    exact Equiv.sum_comp σ fun j => x j.succ * y j.succ
  let g : OPlus51 := ⟨e, oplus_orthochronous_of_base e hpres (by simp [e, lin])⟩
  have hmap : hypAct g '' cuspEnd r s ⊆ cuspEnd 4 true := by
    rintro _ ⟨x, ⟨hxP5, hxc⟩, rfl⟩
    refine ⟨fun f => ?_, ?_⟩
    · -- Pull f back to a facet f' : Facet with e.symm (u f) = u f':
      let ε' : Fin 5 → Bool := fun j => xor (flip (σ.symm j)) (f.1 (σ.symm j))
      have hε'_odd : (Finset.univ.filter fun j : Fin 5 => ε' j = true).card % 2 = 1 := by
        have hcomp : (Finset.univ.filter fun j : Fin 5 => ε' j = true).card =
            (Finset.univ.filter fun i : Fin 5 => xor (flip i) (f.1 i) = true).card := by
          rw [Finset.card_filter, Finset.card_filter]
          exact Equiv.sum_comp σ.symm fun i => if xor (flip i) (f.1 i) = true then 1 else 0
        rw [hcomp]
        have hfodd := f.2
        cases hs : s
        · -- flip i is true iff i = 4 or i = 0 (2 indices, even!)
          rw [card_filter_fin5] at hfodd ⊢
          simp only [flip, hs]
          have h1n : ¬((1 : Fin 5) = 4 ∨ (1 : Fin 5) = 0) := by omega
          have h2n : ¬((2 : Fin 5) = 4 ∨ (2 : Fin 5) = 0) := by omega
          have h3n : ¬((3 : Fin 5) = 4 ∨ (3 : Fin 5) = 0) := by omega
          simp only [h1n, h2n, h3n, ↓reduceIte, Bool.false_eq_true]
          cases h0 : f.1 0 <;> cases h1 : f.1 1 <;> cases h2 : f.1 2 <;>
            cases h3 : f.1 3 <;> cases h4 : f.1 4 <;>
            simp only [h0, h1, h2, h3, h4] at hfodd ⊢ <;> exact hfodd
        · have : ∀ i, xor (flip i) (f.1 i) = f.1 i := fun i => by simp [flip, hs]
          simp_rw [this]; exact hfodd
      let f' : Facet := ⟨ε', hε'_odd⟩
      have heq : lorentzInner (facetNormal f) (g.1 x.1) = lorentzInner (facetNormal f') x.1 := by
        simp only [g, e, lin, lorentzInner, facetNormal, Fin.cons_zero, Fin.cons_succ,
          LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        congr 1
        have : ∑ i : Fin 5, bSign (f.1 i) / 2 *
            ((if flip i then (-1 : ℝ) else 1) * x.1 (σ i).succ) =
            ∑ i : Fin 5, bSign (ε' (σ i)) / 2 * x.1 (σ i).succ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [ε', σ.symm_apply_apply]
          cases flip i <;> cases f.1 i <;> simp [bSign, xor] <;> ring
        rw [this]
        exact Equiv.sum_comp σ fun j => bSign (ε' j) / 2 * x.1 j.succ
      exact heq ▸ hxP5 f'
    · change g.1 x.1 0 - bSign true * g.1 x.1 (4 : Fin 5).succ ≤ 1 / 2
      have hσ4 : σ 4 = r := Equiv.swap_apply_right r 4
      simp only [g, e, lin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero,
        Fin.cons_succ, hσ4, flip]
      cases s <;> simp_all [bSign]
  have hmeas : MeasurableSet (cuspEnd r s) := by
    have : cuspEnd r s =
        P5 ∩ {x : HyperbolicSpace5 | x.1 0 - bSign s * x.1 r.succ ≤ 1 / 2} := rfl
    rw [this]
    refine measurableSet_P5.inter (isClosed_le ?_ continuous_const).measurableSet
    exact ((continuous_apply 0).comp continuous_subtype_val).sub
      (continuous_const.mul ((continuous_apply r.succ).comp continuous_subtype_val))
  rw [← hypVolume_hypAct g hmeas]
  exact lt_of_le_of_lt (measure_mono hmap) hypVolume_cuspEnd_4_true

lemma hypVolume_P5_lt_top : hypVolume P5 < ⊤ := by
  let core : Set HyperbolicSpace5 := {x ∈ P5 | x.1 0 ≤ 4}
  have hcover : P5 ⊆ core ∪ ⋃ r : Fin 5, ⋃ s : Bool, cuspEnd r s := by
    intro x hx
    by_cases h4 : x.1 0 ≤ 4
    · exact Or.inl ⟨hx, h4⟩
    · push Not at h4
      rcases P5_subset_core_union_cusps hx h4 with ⟨r, s, hrs⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨s, hrs⟩⟩)
  have hcore_lt : hypVolume core < ⊤ := by
    have hcoreM : MeasurableSet core := by
      change MeasurableSet (P5 ∩ {x : HyperbolicSpace5 | x.1 0 ≤ 4})
      exact measurableSet_P5.inter
        (isClosed_le ((continuous_apply 0).comp continuous_subtype_val)
          continuous_const).measurableSet
    rw [hypVolume_apply hcoreM]
    let cube : Set (Fin 5 → ℝ) := Set.univ.pi fun _ => Set.Icc (-4 : ℝ) 4
    have hsub : hyperboloidChart ⁻¹' core ⊆ cube := by
      intro v ⟨_, hv4⟩ i _
      have habs := (hyp_abs_coord_lt_x0 (hyperboloidChart v) i).le.trans hv4
      exact abs_le.mp habs
    have hle1 : ∀ v ∈ cube,
        ENNReal.ofReal (Real.sqrt (1 + ∑ i : Fin 5, v i * v i))⁻¹ ≤ 1 := fun v _ => by
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      apply inv_le_one_of_one_le₀
      rw [Real.one_le_sqrt]
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => mul_self_nonneg (v i)]
    have hcubeM : MeasurableSet cube := MeasurableSet.univ_pi fun _ => measurableSet_Icc
    refine lt_of_le_of_lt ((lintegral_mono_set hsub).trans
      (setLIntegral_mono' hcubeM hle1)) ?_
    rw [setLIntegral_one, MeasureTheory.volume_pi, Measure.pi_pi]
    simp only [Real.volume_Icc]
    exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top
  refine lt_of_le_of_lt (measure_mono hcover) ?_
  refine lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr ⟨hcore_lt, ?_⟩)
  refine lt_of_le_of_lt (measure_iUnion_fintype_le _ _) (ENNReal.sum_lt_top.mpr fun r _ => ?_)
  refine lt_of_le_of_lt (measure_iUnion_fintype_le _ _) (ENNReal.sum_lt_top.mpr fun s _ => ?_)
  exact hypVolume_cuspEnd r s

lemma gammaSubgroup_isLattice : IsFiniteVolumeHyperbolicLattice gammaSubgroup where
  acts_freely := gammaSubgroup_acts_freely
  properly_discontinuous := reflGroup_properly_discontinuous gammaSubgroup gammaSubgroup_le_reflGroup
  finite_covolume := by
    let Q := Multiplicative (Fin 12 → ZMod 2)
    let sec : Q → RacgGroup := fun q =>
      @dite _ (∃ z : RacgGroup, phiHom z = q) (Classical.propDecidable _)
        (fun h => Classical.choose h) (fun _ => 1)
    let F : Set HyperbolicSpace5 :=
      ⋃ q : Q, hypAct (racgToOPlus (sec q)⁻¹) '' P5
    have himgM : ∀ g : OPlus51, MeasurableSet (hypAct g '' P5) := fun g => by
      have : hypAct g '' P5 = hypAct g⁻¹ ⁻¹' P5 := by
        ext y; simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx,
          fun hy => ⟨hypAct g⁻¹ y, hy, hypAct_apply_inv g y⟩⟩
      rw [this]
      exact (Continuous.subtype_mk
        (g⁻¹.1.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val) _).measurable
        measurableSet_P5
    refine ⟨F, MeasurableSet.iUnion fun q => himgM _, fun x => ?_, ?_⟩
    · obtain ⟨w, hwW, hwx⟩ := exists_reflGroup_mem_P5 x
      rw [← racgToOPlus_range] at hwW
      rcases hwW with ⟨z, rfl⟩
      let q : Q := phiHom z
      have hq : ∃ z' : RacgGroup, phiHom z' = q := ⟨z, rfl⟩
      have hsec : phiHom (sec q) = q := by dsimp only [sec]; rw [dif_pos hq]; exact Classical.choose_spec hq
      let γ : RacgGroup := (sec q)⁻¹ * z
      have hγ : γ ∈ phiHom.ker := by
        simp only [γ, MonoidHom.mem_ker, map_mul, map_inv, hsec, q, inv_mul_cancel]
      refine ⟨racgToOPlus γ, ⟨γ, hγ, rfl⟩, Set.mem_iUnion.mpr ⟨q, hypAct (racgToOPlus z) x, hwx, ?_⟩⟩
      simp [γ, map_mul]
    · refine lt_of_le_of_lt (measure_iUnion_fintype_le _ _) (ENNReal.sum_lt_top.mpr fun q _ => ?_)
      rw [hypVolume_hypAct _ measurableSet_P5]
      exact hypVolume_P5_lt_top

/-! ## Section 5: Covering projection, Bockstein 2-torsion class `α ∈ H²(X; ℤ)`, and `α ⌣ α` -/

abbrev X5 : Type := HyperbolicQuotient gammaSubgroup

noncomputable def quotProj : HyperbolicSpace5 → X5 := Quotient.mk (hyperbolicOrbitSetoid gammaSubgroup)

lemma quotProj_continuous : Continuous quotProj := continuous_quot_mk

lemma quotProj_eq_iff (x y : HyperbolicSpace5) :
    quotProj x = quotProj y ↔ ∃ g : gammaSubgroup, hypAct g.1 x = y := by
  change Quotient.mk _ x = Quotient.mk _ y ↔ _
  rw [Quotient.eq]
  exact ⟨fun ⟨g, hg, h⟩ => ⟨⟨g, hg⟩, h⟩, fun ⟨⟨g, hg⟩, h⟩ => ⟨g, hg, h⟩⟩

instance instMulActionGamma : MulAction gammaSubgroup HyperbolicSpace5 where
  smul g x := hypAct g.1 x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance instT2SpaceHyperbolicSpace5 : T2Space HyperbolicSpace5 :=
  T2Space.of_injective_continuous Subtype.val_injective continuous_subtype_val

lemma isQuotientCoveringMap_quotProj :
    IsQuotientCoveringMap quotProj gammaSubgroup where
  __ := isQuotientMap_quot_mk
  continuous_const_smul g :=
    Continuous.subtype_mk
      (g.1.1.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val) _
  apply_eq_iff_mem_orbit {x y} := by
    rw [quotProj_eq_iff, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨g, rfl⟩; exact ⟨g⁻¹, hypAct_inv_apply g.1 x⟩
    · rintro ⟨g, rfl⟩; exact ⟨g⁻¹, hypAct_inv_apply g.1 y⟩
  disjoint e := by
    -- Closed ball K = {x ∈ ℍ⁵ | dist x e ≤ 1} is compact!
    let K : Set HyperbolicSpace5 :=
      hyperboloidChart '' Metric.closedBall (spatialProj e) 1
    have hK : IsCompact K := (isCompact_closedBall _ _).image hyperboloidChart_continuous
    let U0 : Set HyperbolicSpace5 :=
      spatialProj ⁻¹' Metric.ball (spatialProj e) 1
    have hsp_cont : Continuous spatialProj :=
      continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val
    have hU0_open : IsOpen U0 := Metric.isOpen_ball.preimage hsp_cont
    have heU0 : e ∈ U0 := by simp [U0]
    have hU0_sub : U0 ⊆ K := fun x hx =>
      ⟨spatialProj x, Metric.ball_subset_closedBall hx, hyperboloidChart_spatialProj x⟩
    have hfin := gammaSubgroup_isLattice.properly_discontinuous K hK
    let bad : Set gammaSubgroup := {g | g ≠ 1 ∧ (hypAct g.1 '' K) ∩ K ≠ ∅}
    have hbad_fin : bad.Finite := hfin.subset fun _ h => h.2
    have hsep : ∀ g ∈ bad, ∃ V ∈ 𝓝 e, ((g • ·) '' V ∩ V) = ∅ := by
      intro g hg
      have hne : g • e ≠ e := fun hfix =>
        hg.1 (Subtype.ext (gammaSubgroup_isLattice.acts_freely g.1 g.2 e hfix))
      obtain ⟨A, B, hAo, hBo, hgeA, heB, hdisj⟩ := t2_separation hne
      have hsc : Continuous (fun x : HyperbolicSpace5 => g • x) :=
        Continuous.subtype_mk
          (g.1.1.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val) _
      let V := B ∩ (fun x => g • x) ⁻¹' A
      refine ⟨V, (hBo.inter (hAo.preimage hsc)).mem_nhds ⟨heB, hgeA⟩, ?_⟩
      rw [Set.eq_empty_iff_forall_notMem]
      rintro y ⟨⟨z, hzV, rfl⟩, hyV⟩
      exact Set.disjoint_left.mp hdisj hzV.2 hyV.1
    let V : gammaSubgroup → Set HyperbolicSpace5 := fun g =>
      @dite _ (g ∈ bad) (Classical.propDecidable _) (fun hg => Classical.choose (hsep g hg))
        (fun _ => Set.univ)
    have hVnhds : ∀ g ∈ bad, V g ∈ 𝓝 e := fun g hg => by
      dsimp only [V]; rw [dif_pos hg]; exact (Classical.choose_spec (hsep g hg)).1
    have hVemp : ∀ g ∈ bad, ((g • ·) '' V g ∩ V g) = ∅ := fun g hg => by
      dsimp only [V]; rw [dif_pos hg]; exact (Classical.choose_spec (hsep g hg)).2
    let U : Set HyperbolicSpace5 := U0 ∩ ⋂ g ∈ bad, V g
    have hUnhds : U ∈ 𝓝 e :=
      Filter.inter_mem (hU0_open.mem_nhds heU0)
        ((biInter_mem hbad_fin).mpr fun g hg => hVnhds g hg)
    refine ⟨U, hUnhds, fun g hne => ?_⟩
    by_contra hg1
    have hKhit : (hypAct g.1 '' K) ∩ K ≠ ∅ :=
      Set.nonempty_iff_ne_empty.mp (by
        rcases hne with ⟨_, ⟨z, hzU, rfl⟩, hyU⟩
        exact ⟨g • z, ⟨z, hU0_sub hzU.1, rfl⟩, hU0_sub hyU.1⟩)
    have hgbad : g ∈ bad := ⟨hg1, hKhit⟩
    rcases hne with ⟨_, ⟨z, hzU, rfl⟩, hyU⟩
    have hzV : z ∈ V g := Set.mem_iInter₂.mp hzU.2 g hgbad
    have hyV : g • z ∈ V g := Set.mem_iInter₂.mp hyU.2 g hgbad
    have : g • z ∈ (g • ·) '' V g ∩ V g := ⟨⟨z, hzV, rfl⟩, hyV⟩
    rw [hVemp g hgbad] at this
    exact this

lemma isCoveringMap_quotProj : IsCoveringMap quotProj :=
  isQuotientCoveringMap_quotProj.isCoveringMap

/-- Standard vertex `e_k` of `Δⁿ`. -/
def simplexVert {n : ℕ} (k : Fin (n + 1)) : StdSimplex n :=
  ⟨Pi.single k 1,
    ⟨fun j => by by_cases h : j = k <;> simp [h],
      by simp⟩⟩

lemma simplexMap_vert {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (k : Fin (m + 1)) :
    simplexMap f (simplexVert k) = simplexVert (f k) := by
  apply Subtype.ext; ext j
  simp only [simplexMap, ContinuousMap.coe_mk, simplexVert, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases h : f k = j
  · simp [h]
  · rw [if_neg h, if_neg (Ne.symm h)]

lemma simplexMap_comp {l m n : ℕ} (g : Fin (m + 1) → Fin (n + 1))
    (f : Fin (l + 1) → Fin (m + 1)) :
    (simplexMap g).comp (simplexMap f) = simplexMap (g ∘ f) := by
  ext t j
  change ∑ b : Fin (m + 1), (if g b = j then (1 : ℝ) else 0) *
      (∑ a : Fin (l + 1), (if f a = b then (1 : ℝ) else 0) * t.1 a) =
    ∑ a : Fin (l + 1), (if g (f a) = j then (1 : ℝ) else 0) * t.1 a
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hba; simp [Ne.symm hba]
  · intro h; exact absurd (Finset.mem_univ (f a)) h

instance instContractibleStdSimplex (n : ℕ) : ContractibleSpace (StdSimplex n) :=
  (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨simplexVert 0, (simplexVert 0).2⟩

instance instLocallyPathConnectedStdSimplex (n : ℕ) :
    LocallyPathConnectedSpace (StdSimplex n) := by
  refine LocallyPathConnectedSpace.of_bases
    (p := fun _ (r : ℝ) => 0 < r)
    (s := fun x r => Subtype.val ⁻¹' Metric.ball x.1 r)
    (fun x => Filter.hasBasis_iff.mpr fun s => ⟨fun hs => ?_, fun ⟨r, hr, hrs⟩ =>
      Filter.mem_of_superset
        ((Metric.isOpen_ball.preimage continuous_subtype_val).mem_nhds (Metric.mem_ball_self hr))
        hrs⟩)
    (fun x r hr => ?_)
  · rcases mem_nhds_iff.mp hs with ⟨t, hts, hto, hxt⟩
    rcases isOpen_induced_iff.mp hto with ⟨U, hUo, rfl⟩
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hUo x.1 hxt
    exact ⟨r, hr, fun y hy => hts (hrU hy)⟩
  · have hBconv : Convex ℝ (stdSimplex ℝ (Fin (n + 1)) ∩ Metric.ball x.1 r) :=
      (convex_stdSimplex ℝ (Fin (n + 1))).inter (convex_ball x.1 r)
    refine ⟨x, Metric.mem_ball_self hr, fun y hy => ?_⟩
    rcases (hBconv.isPathConnected ⟨x.1, x.2, Metric.mem_ball_self hr⟩).joinedIn
      x.1 ⟨x.2, Metric.mem_ball_self hr⟩ y.1 ⟨y.2, hy⟩ with ⟨p, hp⟩
    exact ⟨{ toFun := fun t => ⟨p t, (hp t).1⟩
             continuous_toFun := Continuous.subtype_mk p.continuous _
             source' := Subtype.ext p.source
             target' := Subtype.ext p.target }, fun t => (hp t).2⟩

/-- Every singular `n`-simplex in `X₅` lifts continuously to `ℍ⁵`, uniquely up to `Γ`. -/
lemma exists_simplex_lift {n : ℕ} (σ : SingularSimplex X5 n) :
    ∃ F : C(StdSimplex n, HyperbolicSpace5), quotProj ∘ F = σ := by
  obtain ⟨e₀, he₀⟩ := Quotient.exists_rep (σ (simplexVert 0))
  obtain ⟨F, ⟨_, hF⟩, _⟩ :=
    isCoveringMap_quotProj.existsUnique_continuousMap_lifts σ (simplexVert 0) e₀ he₀
  exact ⟨F, hF⟩

lemma simplex_lift_unique {n : ℕ} {F₁ F₂ : C(StdSimplex n, HyperbolicSpace5)}
    (h : quotProj ∘ F₁ = quotProj ∘ F₂) :
    ∃! g : gammaSubgroup, ∀ t : StdSimplex n, F₂ t = hypAct g.1 (F₁ t) := by
  have h0 : quotProj (F₁ (simplexVert 0)) = quotProj (F₂ (simplexVert 0)) :=
    congrFun h (simplexVert 0)
  rcases (quotProj_eq_iff _ _).mp h0 with ⟨g, hg0⟩
  refine ⟨g, ?_, ?_⟩
  · let σ : SingularSimplex X5 n := ⟨quotProj ∘ F₁, quotProj_continuous.comp F₁.continuous⟩
    let gF₁ : C(StdSimplex n, HyperbolicSpace5) :=
      ⟨fun t => hypAct g.1 (F₁ t),
        (Continuous.subtype_mk
          (g.1.1.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val) _).comp
          F₁.continuous⟩
    have heq : F₂ = gF₁ := (isCoveringMap_quotProj.existsUnique_continuousMap_lifts σ
      (simplexVert 0) (F₂ (simplexVert 0)) (congrFun h (simplexVert 0)).symm).unique
      ⟨rfl, h.symm⟩
      ⟨hg0, funext fun t => (quotProj_eq_iff _ _).mpr ⟨g⁻¹, hypAct_inv_apply g.1 (F₁ t)⟩⟩
    exact fun t => congrFun (congrArg DFunLike.coe heq) t
  · intro g' hg'
    have := (hg' (simplexVert 0)).symm.trans (by
      have := hg0.symm; exact this)
    -- g' • F₁ 0 = g • F₁ 0 => g⁻¹ * g' fixes F₁ 0 => g' = g!
    have hfix : hypAct (g⁻¹ * g').1 (F₁ (simplexVert 0)) = F₁ (simplexVert 0) := by
      change hypAct g.1⁻¹ (hypAct g'.1 (F₁ (simplexVert 0))) = _
      rw [← hg' (simplexVert 0), ← hg0, hypAct_inv_apply]
    have h1 : (g⁻¹ * g' : gammaSubgroup) = 1 :=
      Subtype.ext (gammaSubgroup_isLattice.acts_freely _ (g⁻¹ * g').2 _ hfix)
    exact (inv_mul_eq_one.mp h1).symm

/-! ### Explicit flat 4-cube horosphere slice at `y = 2` and preferred fiber section -/

/-- The 4 pairwise orthonormal Hadamard vectors in `ℝ⁴` normal to the cusp cube facets. -/
noncomputable def hadVec : Fin 4 → Fin 4 → ℝ
  | 0 => ![-1 / 2, -1 / 2, -1 / 2, -1 / 2]
  | 1 => ![1 / 2, 1 / 2, -1 / 2, -1 / 2]
  | 2 => ![1 / 2, -1 / 2, 1 / 2, -1 / 2]
  | 3 => ![-1 / 2, 1 / 2, 1 / 2, -1 / 2]

lemma hadVec_dot (r s : Fin 4) :
    ∑ k : Fin 4, hadVec r k * hadVec s k = if r = s then 1 else 0 := by
  rw [Fin.sum_univ_four]
  fin_cases r <;> fin_cases s <;> simp [hadVec] <;> norm_num

lemma hadVec_cuspA (r : Fin 4) (k : Fin 4) :
    bSign ((cuspA r).1 ⟨k.1, by omega⟩) = 2 * hadVec r k := by
  fin_cases r <;> fin_cases k <;> simp [cuspA, mkFacet, bSign, hadVec] <;> norm_num

lemma hadVec_cuspB (r : Fin 4) (k : Fin 4) :
    bSign ((cuspB r).1 ⟨k.1, by omega⟩) = -(2 * hadVec r k) := by
  fin_cases r <;> fin_cases k <;> simp [cuspB, mkFacet, bSign, hadVec] <;> norm_num

/-- Affine embedding of the 4-cube `[0, 1]⁴` into `ℝ⁴` and onto the horosphere `y = 2` in `P₅`. -/
noncomputable def cubeToW (t : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun k => ∑ r : Fin 4, (1 / 2 - t r) * hadVec r k

lemma cubeToW_dot (t : Fin 4 → ℝ) (r : Fin 4) :
    ∑ k : Fin 4, hadVec r k * cubeToW t k = 1 / 2 - t r := by
  simp only [cubeToW, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ s : Fin 4, ∑ k : Fin 4, hadVec r k * ((1 / 2 - t s) * hadVec s k) =
      (1 / 2 - t s) * ∑ k : Fin 4, hadVec r k * hadVec s k := fun s => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [this, hadVec_dot]
  simp

lemma cubeToW_normSq (t : Fin 4 → ℝ) :
    ∑ k : Fin 4, cubeToW t k ^ 2 = ∑ r : Fin 4, (1 / 2 - t r) ^ 2 := by
  have : ∀ k : Fin 4, cubeToW t k ^ 2 =
      ∑ r : Fin 4, (1 / 2 - t r) * (hadVec r k * cubeToW t k) := fun k => by
    rw [sq, cubeToW, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.mul_sum, cubeToW_dot, sq]

noncomputable def horoEmbed (t : Fin 4 → ℝ) : HyperbolicSpace5 :=
  let w := cubeToW t
  let nw := ∑ k : Fin 4, w k ^ 2
  ⟨Fin.cons ((2 + (1 + nw) / 2) / 2)
      (fun i : Fin 5 => if h : i.1 < 4 then w ⟨i.1, h⟩ / 2 else (2 - (1 - nw) / 2) / 2),
    ⟨by
      let fn : Fin 5 → ℝ := fun i =>
        if h : i.1 < 4 then w ⟨i.1, h⟩ / 2 else (2 - (1 - nw) / 2) / 2
      change -((2 + (1 + nw) / 2) / 2 * ((2 + (1 + nw) / 2) / 2)) +
        ∑ i : Fin 5, fn i * fn i = -1
      rw [Fin.sum_univ_castSucc]
      have h4 : ∑ k : Fin 4, fn k.castSucc * fn k.castSucc = nw / 4 := by
        simp only [fn, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, nw, Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have hl : fn (Fin.last 4) = (2 - (1 - nw) / 2) / 2 := by
        simp only [fn, Fin.last, show ¬(4 : ℕ) < 4 by omega, ↓reduceDIte]
      rw [h4, hl]; ring,
      by
        have : 0 ≤ nw := Finset.sum_nonneg fun _ _ => sq_nonneg _
        simp only [Fin.cons_zero]; linarith⟩⟩

lemma horoEmbed_continuous : Continuous horoEmbed := by
  have hw : Continuous cubeToW :=
    continuous_pi fun k => continuous_finsetSum Finset.univ fun r _ =>
      (continuous_const.sub (continuous_apply r)).mul continuous_const
  have hnw : Continuous (fun t : Fin 4 → ℝ => ∑ k : Fin 4, cubeToW t k ^ 2) :=
    continuous_finsetSum Finset.univ fun k _ => ((continuous_apply k).comp hw).pow 2
  refine Continuous.subtype_mk (continuous_pi (Fin.cases ?_ fun i => ?_)) _
  · exact ((continuous_const.add ((continuous_const.add hnw).div_const 2)).div_const 2)
  · change Continuous fun t : Fin 4 → ℝ =>
      if h : i.1 < 4 then cubeToW t ⟨i.1, h⟩ / 2
      else (2 - (1 - ∑ k : Fin 4, cubeToW t k ^ 2) / 2) / 2
    by_cases h : i.1 < 4
    · simp only [h, ↓reduceDIte]
      exact (((continuous_apply ⟨i.1, h⟩).comp hw).div_const 2)
    · simp only [h, ↓reduceDIte]
      exact ((continuous_const.sub ((continuous_const.sub hnw).div_const 2)).div_const 2)

lemma lorentzInner_cuspA_horoEmbed (r : Fin 4) (t : Fin 4 → ℝ) :
    lorentzInner (facetNormal (cuspA r)) (horoEmbed t).1 = -(t r / 2) := by
  let nw := ∑ j : Fin 4, cubeToW t j ^ 2
  change -(1 / 2 * ((2 + (1 + nw) / 2) / 2)) +
    ∑ i : Fin 5, bSign ((cuspA r).1 i) / 2 *
      (if h : i.1 < 4 then cubeToW t ⟨i.1, h⟩ / 2 else (2 - (1 - nw) / 2) / 2) = -(t r / 2)
  rw [Fin.sum_univ_castSucc]
  have h4 : ∑ k : Fin 4,
      bSign ((cuspA r).1 k.castSucc) / 2 *
        (if h : (k.castSucc : Fin 5).1 < 4 then cubeToW t ⟨(k.castSucc : Fin 5).1, h⟩ / 2
          else (2 - (1 - nw) / 2) / 2) =
      (1 / 2 - t r) / 2 := by
    simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte]
    have : ∀ k : Fin 4, bSign ((cuspA r).1 k.castSucc) / 2 * (cubeToW t k / 2) =
        (hadVec r k * cubeToW t k) / 2 := fun k => by
      have hk := hadVec_cuspA r k; change bSign ((cuspA r).1 k.castSucc) = _ at hk
      rw [hk]; ring
    simp_rw [this, ← Finset.sum_div, cubeToW_dot]
  have hr4 : (cuspA r).1 (Fin.last 4) = true := by fin_cases r <;> rfl
  rw [h4, hr4]
  simp only [Fin.last, show ¬(4 : ℕ) < 4 by omega, ↓reduceDIte, bSign, ↓reduceIte]
  ring

lemma lorentzInner_cuspB_horoEmbed (r : Fin 4) (t : Fin 4 → ℝ) :
    lorentzInner (facetNormal (cuspB r)) (horoEmbed t).1 = -((1 - t r) / 2) := by
  let nw := ∑ j : Fin 4, cubeToW t j ^ 2
  change -(1 / 2 * ((2 + (1 + nw) / 2) / 2)) +
    ∑ i : Fin 5, bSign ((cuspB r).1 i) / 2 *
      (if h : i.1 < 4 then cubeToW t ⟨i.1, h⟩ / 2 else (2 - (1 - nw) / 2) / 2) = -((1 - t r) / 2)
  rw [Fin.sum_univ_castSucc]
  have h4 : ∑ k : Fin 4,
      bSign ((cuspB r).1 k.castSucc) / 2 *
        (if h : (k.castSucc : Fin 5).1 < 4 then cubeToW t ⟨(k.castSucc : Fin 5).1, h⟩ / 2
          else (2 - (1 - nw) / 2) / 2) =
      -(1 / 2 - t r) / 2 := by
    simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte]
    have : ∀ k : Fin 4, bSign ((cuspB r).1 k.castSucc) / 2 * (cubeToW t k / 2) =
        -(hadVec r k * cubeToW t k) / 2 := fun k => by
      have hk := hadVec_cuspB r k; change bSign ((cuspB r).1 k.castSucc) = _ at hk
      rw [hk]; ring
    simp_rw [this, neg_div, Finset.sum_neg_distrib, ← Finset.sum_div, cubeToW_dot]
  have hr4 : (cuspB r).1 (Fin.last 4) = true := by fin_cases r <;> rfl
  rw [h4, hr4]
  simp only [Fin.last, show ¬(4 : ℕ) < 4 by omega, ↓reduceDIte, bSign, ↓reduceIte]
  ring

lemma horoEmbed_mem_P5 {t : Fin 4 → ℝ} (ht : ∀ r, 0 ≤ t r ∧ t r ≤ 1) :
    horoEmbed t ∈ P5 := by
  intro f
  cases hf4 : f.1 4
  · -- Non-cusp facet: 2⟨u_f, x⟩ = -(2 + (1 + nw)/2) + (∑_{k<4} ε_k w_k)/2 ≤ 0!
    set w := cubeToW t
    let nw := ∑ j : Fin 4, w j ^ 2
    change -(1 / 2 * ((2 + (1 + nw) / 2) / 2)) +
      ∑ i : Fin 5, bSign (f.1 i) / 2 *
        (if h : i.1 < 4 then w ⟨i.1, h⟩ / 2 else (2 - (1 - nw) / 2) / 2) ≤ 0
    rw [Fin.sum_univ_castSucc]
    have hl4 : f.1 (Fin.last 4) = false := hf4
    rw [hl4]
    simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.last,
      show ¬(4 : ℕ) < 4 by omega, bSign, Bool.false_eq_true, ↓reduceIte, nw]
    have hterm : ∀ k : Fin 4,
        bSign (f.1 k.castSucc) / 2 * (w k / 2) ≤ (1 + w k ^ 2) / 4 := fun k => by
      cases f.1 k.castSucc <;> simp [bSign] <;> nlinarith [sq_nonneg (w k - 1), sq_nonneg (w k + 1)]
    have hsum : ∑ k : Fin 4, bSign (f.1 k.castSucc) / 2 * (w k / 2) ≤
        1 + (∑ k : Fin 4, w k ^ 2) / 4 := by
      refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
      simp [add_div, Finset.sum_add_distrib, Finset.sum_div]
    dsimp only [bSign] at hsum
    have hrem : -(1 / 2 * ((2 + (1 + ∑ k : Fin 4, w k ^ 2) / 2) / 2)) +
        ((1 + (∑ k : Fin 4, w k ^ 2) / 4) +
          -(1 : ℝ) / 2 * ((2 - (1 - ∑ k : Fin 4, w k ^ 2) / 2) / 2)) = 0 := by ring
    linarith
  · rcases cusp_facet_classify f hf4 with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rw [lorentzInner_cuspA_horoEmbed]; linarith [(ht r).1]
    · rw [lorentzInner_cuspB_horoEmbed]; linarith [(ht r).2]

lemma horoEmbed_cuspA_fix {t : Fin 4 → ℝ} {r : Fin 4} (ht : t r = 0) :
    hypAct (facetRefl (cuspA r)) (horoEmbed t) = horoEmbed t :=
  facetRefl_fix_of_zero (by rw [lorentzInner_cuspA_horoEmbed, ht]; norm_num)

lemma horoEmbed_cuspB_fix {t : Fin 4 → ℝ} {r : Fin 4} (ht : t r = 1) :
    hypAct (facetRefl (cuspB r)) (horoEmbed t) = horoEmbed t :=
  facetRefl_fix_of_zero (by rw [lorentzInner_cuspB_horoEmbed, ht]; norm_num)

/-- The 16 vertices of `[0, 1]⁴` embedded in `P₅`. -/
noncomputable def cubeVertPt (v : Fin 4 → Bool) : HyperbolicSpace5 :=
  horoEmbed fun r => if v r then 1 else 0

lemma cubeVertPt_mem_P5 (v : Fin 4 → Bool) : cubeVertPt v ∈ P5 :=
  horoEmbed_mem_P5 fun r => by cases v r <;> simp

lemma quotProj_cubeVertPt_injective : Function.Injective (quotProj ∘ cubeVertPt) := by
  intro v₁ v₂ h
  rcases (quotProj_eq_iff _ _).mp h with ⟨⟨_, z, _, rfl⟩, hz⟩
  change hypAct (racgToOPlus z) (cubeVertPt v₁) = cubeVertPt v₂ at hz
  rcases exists_racgReduced_word z with ⟨w, hred, rfl⟩
  rw [racgToOPlus_word] at hz
  have heq : cubeVertPt v₁ = cubeVertPt v₂ :=
    (racg_P5_orbit_and_stab w hred (cubeVertPt_mem_P5 v₁) (cubeVertPt_mem_P5 v₂) hz).1
  funext r
  have hr := congrArg (fun x : HyperbolicSpace5 => lorentzInner (facetNormal (cuspA r)) x.1) heq
  simp only [cubeVertPt, lorentzInner_cuspA_horoEmbed] at hr
  cases h1 : v₁ r <;> cases h2 : v₂ r <;> simp [h1, h2] at hr <;> rfl

/-- Preferred section `repPt : X₅ → ℍ⁵` choosing `cubeVertPt v` on cube-vertex orbits. -/
noncomputable def repPt (p : X5) : HyperbolicSpace5 :=
  @dite _ (∃ v : Fin 4 → Bool, quotProj (cubeVertPt v) = p) (Classical.propDecidable _)
    (fun h => cubeVertPt (Classical.choose h))
    (fun _ => Classical.choose (Quotient.exists_rep p))

lemma quotProj_repPt (p : X5) : quotProj (repPt p) = p := by
  by_cases h : ∃ v : Fin 4 → Bool, quotProj (cubeVertPt v) = p
  · dsimp only [repPt]; rw [dif_pos h]; exact Classical.choose_spec h
  · dsimp only [repPt]; rw [dif_neg h]; exact Classical.choose_spec (Quotient.exists_rep p)

@[local simp] lemma repPt_cubeVertPt (v : Fin 4 → Bool) :
    repPt (quotProj (cubeVertPt v)) = cubeVertPt v := by
  have hex : ∃ v' : Fin 4 → Bool, quotProj (cubeVertPt v') = quotProj (cubeVertPt v) := ⟨v, rfl⟩
  dsimp only [repPt]; rw [dif_pos hex]
  exact congrArg cubeVertPt (quotProj_cubeVertPt_injective (Classical.choose_spec hex))

/-- Unique `g ∈ Γ` taking `repPt (quotProj x)` to `x`. -/
noncomputable def deckElem (x : HyperbolicSpace5) : gammaSubgroup :=
  Classical.choose ((quotProj_eq_iff (repPt (quotProj x)) x).mp (quotProj_repPt (quotProj x)))

lemma deckElem_spec (x : HyperbolicSpace5) :
    hypAct (deckElem x).1 (repPt (quotProj x)) = x :=
  Classical.choose_spec ((quotProj_eq_iff (repPt (quotProj x)) x).mp (quotProj_repPt (quotProj x)))

lemma deckElem_eq {x : HyperbolicSpace5} {g : gammaSubgroup}
    (h : hypAct g.1 (repPt (quotProj x)) = x) : deckElem x = g := by
  have h1 := (deckElem_spec x).trans h.symm
  have hfix : hypAct (g⁻¹ * deckElem x).1 (repPt (quotProj x)) = repPt (quotProj x) := by
    change hypAct g.1⁻¹ (hypAct (deckElem x).1 _) = _
    rw [h1, hypAct_inv_apply]
  have h1' : g⁻¹ * deckElem x = 1 :=
    Subtype.ext (gammaSubgroup_isLattice.acts_freely _ (g⁻¹ * deckElem x).2 _ hfix)
  exact (eq_of_inv_mul_eq_one h1').symm

lemma deckElem_smul (g : gammaSubgroup) (x : HyperbolicSpace5) :
    deckElem (hypAct g.1 x) = g * deckElem x := by
  have hq : quotProj (hypAct g.1 x) = quotProj x :=
    (quotProj_eq_iff _ _).mpr ⟨g⁻¹, hypAct_inv_apply g.1 x⟩
  apply deckElem_eq
  rw [hq]
  change hypAct g.1 (hypAct (deckElem x).1 (repPt (quotProj x))) = hypAct g.1 x
  rw [deckElem_spec]

/-- Holonomy element `μ(σ) ∈ Γ` of a singular 1-simplex `σ : Δ¹ → X₅`. -/
noncomputable def edgeHolonomy (σ : SingularSimplex X5 1) : gammaSubgroup :=
  let F := Classical.choose (exists_simplex_lift σ)
  (deckElem (F (simplexVert 0)))⁻¹ * deckElem (F (simplexVert 1))

lemma edgeHolonomy_of_lift (σ : SingularSimplex X5 1) (F : C(StdSimplex 1, HyperbolicSpace5))
    (hF : quotProj ∘ F = σ) :
    edgeHolonomy σ = (deckElem (F (simplexVert 0)))⁻¹ * deckElem (F (simplexVert 1)) := by
  let F₀ := Classical.choose (exists_simplex_lift σ)
  have hF₀ : quotProj ∘ F₀ = σ := Classical.choose_spec (exists_simplex_lift σ)
  obtain ⟨g, hg, _⟩ := simplex_lift_unique (hF₀.trans hF.symm)
  change (deckElem (F₀ (simplexVert 0)))⁻¹ * deckElem (F₀ (simplexVert 1)) = _
  rw [hg (simplexVert 0), hg (simplexVert 1), deckElem_smul, deckElem_smul, mul_inv_rev,
    mul_assoc, inv_mul_cancel_left]

/-- Integral 1-cochain `c ∈ C¹(X₅; ℤ)` lifting `χ_{b₀}` to `{0, 1}`, and its Bockstein cocycle
`α₀ = (1/2) δ¹ c ∈ Z²(X₅; ℤ)`. -/
noncomputable def liftCochain : SingularCochain X5 1 :=
  fun σ => if gammaChi (edgeHolonomy σ) = 1 then 1 else 0

noncomputable def alphaCochain : SingularCochain X5 2 :=
  fun τ => liftCochain (τ.comp (simplexFace 2)) * liftCochain (τ.comp (simplexFace 0))

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl
  | ⟨n + 2, h⟩ => absurd h (Nat.not_lt.mpr (Nat.le_add_left 2 n))

lemma delta_liftCochain :
    singularCoboundary X5 1 liftCochain = (2 : ℤ) • alphaCochain := by
  funext τ
  obtain ⟨F, hF⟩ := exists_simplex_lift τ
  have hface : ∀ i : Fin 3,
      edgeHolonomy (τ.comp (simplexFace i)) =
        (deckElem (F (simplexVert (i.succAbove 0))))⁻¹ *
          deckElem (F (simplexVert (i.succAbove 1))) := fun i => by
    have hl : quotProj ∘ F.comp (simplexFace i) = τ.comp (simplexFace i) := by
      ext t; exact congrFun hF (simplexFace i t)
    rw [edgeHolonomy_of_lift _ (F.comp (simplexFace i)) hl]
    simp [simplexFace, simplexMap_vert]
  have h0 := hface 0
  have h1 := hface 1
  have h2 := hface 2
  have hs00 : (0 : Fin 3).succAbove 0 = 1 := rfl
  have hs01 : (0 : Fin 3).succAbove 1 = 2 := rfl
  have hs10 : (1 : Fin 3).succAbove 0 = 0 := rfl
  have hs11 : (1 : Fin 3).succAbove 1 = 2 := rfl
  have hs20 : (2 : Fin 3).succAbove 0 = 0 := rfl
  have hs21 : (2 : Fin 3).succAbove 1 = 1 := rfl
  rw [hs00, hs01] at h0; rw [hs10, hs11] at h1; rw [hs20, hs21] at h2
  have hmul : edgeHolonomy (τ.comp (simplexFace 2)) * edgeHolonomy (τ.comp (simplexFace 0)) =
      edgeHolonomy (τ.comp (simplexFace 1)) := by
    rw [h2, h0, h1, ← mul_assoc, mul_assoc _ (deckElem _), mul_inv_cancel, mul_one]
  set a : ZMod 2 := gammaChi (edgeHolonomy (τ.comp (simplexFace 2)))
  set b : ZMod 2 := gammaChi (edgeHolonomy (τ.comp (simplexFace 0)))
  have hab : gammaChi (edgeHolonomy (τ.comp (simplexFace 1))) = a + b := by
    rw [← hmul, gammaChi_mul]
  change (∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) * liftCochain (τ.comp (simplexFace i))) =
    2 * alphaCochain τ
  rw [Fin.sum_univ_three]
  simp only [alphaCochain, liftCochain, hab]
  change (-1 : ℤ) ^ 0 * (if b = 1 then 1 else 0) +
      (-1 : ℤ) ^ 1 * (if a + b = 1 then 1 else 0) +
      (-1 : ℤ) ^ 2 * (if a = 1 then 1 else 0) =
    2 * ((if a = 1 then 1 else 0) * (if b = 1 then 1 else 0))
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  have h01 : (0 : ZMod 2) ≠ 1 := by intro h; cases h
  rcases zmod2_cases a with ha | ha <;> rcases zmod2_cases b with hb | hb <;>
    simp only [ha, hb, add_zero, zero_add, h11, h01, ↓reduceIte] <;> norm_num

/-- `δⁿ⁺¹ ∘ δⁿ = 0` on singular cochains. -/
lemma singularCoboundary_comp_zero (X : Type*) [TopologicalSpace X] (n : ℕ)
    (φ : SingularCochain X n) :
    singularCoboundary X (n + 1) (singularCoboundary X n φ) = 0 := by
  funext σ
  simp only [singularCoboundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply,
    Finset.mul_sum, ContinuousMap.comp_assoc, simplexFace, simplexMap_comp]
  -- Pair (i, j) with i ≤ j against (j.succ, i.castSucc) using Fin.succAbove_succAbove!
  let S : Finset (Fin (n + 3) × Fin (n + 2)) := Finset.univ
  let term : Fin (n + 3) × Fin (n + 2) → ℤ := fun p =>
    (-1 : ℤ) ^ (p.1 : ℕ) * ((-1 : ℤ) ^ (p.2 : ℕ) *
      φ (σ.comp (simplexMap (p.1.succAbove ∘ p.2.succAbove))))
  change ∑ i : Fin (n + 3), ∑ j : Fin (n + 2), term (i, j) = 0
  rw [← Finset.sum_product']
  let A : Finset (Fin (n + 3) × Fin (n + 2)) := S.filter fun p => p.1.1 ≤ p.2.1
  let B : Finset (Fin (n + 3) × Fin (n + 2)) := S.filter fun p => p.2.1 < p.1.1
  have hpart : S = A ∪ B := by
    ext p
    simp only [S, A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
    exact le_or_gt p.1.1 p.2.1
  have hdisj : Disjoint A B :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  change ∑ p ∈ S, term p = 0
  rw [hpart, Finset.sum_union hdisj]
  have hbij : ∑ p ∈ B, term p = ∑ p ∈ A, -term p := by
    refine Finset.sum_bij (fun p hp =>
        have hlt : p.2.1 < p.1.1 := (Finset.mem_filter.mp hp).2
        (p.2.castSucc, ⟨p.1.1 - 1, by omega⟩))
      (fun p hp => by
        simp only [A, S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]
        have := (Finset.mem_filter.mp hp).2; omega)
      (fun p₁ hp₁ p₂ hp₂ heq => by
        have hlt₁ := (Finset.mem_filter.mp hp₁).2
        have hlt₂ := (Finset.mem_filter.mp hp₂).2
        have hfst := congrArg (fun q => q.1.1) heq
        have hsnd := congrArg (fun q => q.2.1) heq
        simp only [Fin.val_castSucc] at hfst hsnd
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext hfst))
      (fun q hq => by
        have hle := (Finset.mem_filter.mp hq).2
        refine ⟨(q.2.succ, ⟨q.1.1, by omega⟩), ?_, ?_⟩
        · simp only [B, S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]; omega
        · ext <;> simp)
      fun p hp => ?_
    have hlt : p.2.1 < p.1.1 := (Finset.mem_filter.mp hp).2
    let j' : Fin (n + 2) := ⟨p.1.1 - 1, by omega⟩
    have hp1 : p.1 = j'.succ := Fin.ext (by simp [j']; omega)
    have hfn : p.1.succAbove ∘ p.2.succAbove = p.2.castSucc.succAbove ∘ j'.succAbove := by
      funext k
      rw [hp1, Function.comp_apply, Function.comp_apply]
      apply Fin.ext
      have hjv : j'.1 = p.1.1 - 1 := rfl
      by_cases hk1 : k.1 < p.2.1
      · have a1 : k.castSucc < p.2 := Fin.lt_def.mpr hk1
        have a2 : k.castSucc < j' := Fin.lt_def.mpr (by omega)
        have a3 : k.castSucc.castSucc < j'.succ := Fin.lt_def.mpr (by simp; omega)
        have a4 : k.castSucc.castSucc < p.2.castSucc := Fin.lt_def.mpr hk1
        simp only [Fin.succAbove, a1, a2, ↓reduceIte]
        simp only [a3, a4, ↓reduceIte]
      · by_cases hk2 : k.1 < j'.1
        · have a1 : ¬ k.castSucc < p.2 := by simp [Fin.lt_def]; omega
          have a2 : k.castSucc < j' := Fin.lt_def.mpr hk2
          have a3 : k.succ.castSucc < j'.succ := Fin.lt_def.mpr (by simp; omega)
          have a4 : ¬ k.castSucc.castSucc < p.2.castSucc := by simp [Fin.lt_def]; omega
          simp only [Fin.succAbove, a1, a2, ↓reduceIte]
          simp only [a3, a4, ↓reduceIte]; rfl
        · have a1 : ¬ k.castSucc < p.2 := by simp [Fin.lt_def]; omega
          have a2 : ¬ k.castSucc < j' := by simp [Fin.lt_def]; omega
          have a3 : ¬ k.succ.castSucc < j'.succ := by simp [Fin.lt_def]; omega
          have a4 : ¬ k.succ.castSucc < p.2.castSucc := by simp [Fin.lt_def]; omega
          simp only [Fin.succAbove, a1, a2, ↓reduceIte]
          simp only [a3, a4, ↓reduceIte]
    have hsgn : (-1 : ℤ) ^ p.1.1 * (-1 : ℤ) ^ p.2.1 =
        -((-1 : ℤ) ^ p.2.1 * (-1 : ℤ) ^ j'.1) := by
      have hk : p.1.1 = j'.1 + 1 := by simp [j']; omega
      rw [hk, pow_succ]; ring
    dsimp only [term]
    rw [hfn, ← mul_assoc, ← mul_assoc, hsgn, neg_mul]; rfl
  rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]

lemma alphaCochain_mem_cocycles : alphaCochain ∈ singularCocycles X5 2 := by
  change singularCoboundary X5 2 alphaCochain = 0
  have h2 : (2 : ℤ) • singularCoboundary X5 2 alphaCochain = 0 := by
    rw [← map_zsmul, ← delta_liftCochain]
    exact singularCoboundary_comp_zero X5 1 liftCochain
  funext σ
  have h2σ : (2 : ℤ) * (singularCoboundary X5 2 alphaCochain σ) = 0 := congrFun h2 σ
  exact (mul_eq_zero.mp h2σ).resolve_left (by norm_num)

/-- Graded Leibniz rule in degree `(2, 2)`: `α₀ ⌣ α₀ ∈ Z⁴(X₅; ℤ)`. -/
lemma cupSquare_mem_cocycles (φ : SingularCochain X5 2) (hφ : φ ∈ singularCocycles X5 2) :
    cochainCup φ φ ∈ singularCocycles X5 4 := by
  change singularCoboundary X5 4 (cochainCup φ φ) = 0
  funext σ
  have hφ0 : ∀ τ, singularCoboundary X5 2 φ τ = 0 := fun τ => congrFun hφ τ
  let a := hφ0 (σ.comp (simplexMap ![0, 1, 2, 3]))
  let b := hφ0 (σ.comp (simplexMap ![2, 3, 4, 5]))
  -- δ₄(φ ⌣ φ)(σ) = a * φ(σ ∘ ![3, 4, 5]) + φ(σ ∘ ![0, 1, 2]) * b = 0!
  have hsum : singularCoboundary X5 4 (cochainCup φ φ) σ =
      singularCoboundary X5 2 φ (σ.comp (simplexMap ![0, 1, 2, 3])) *
          φ (σ.comp (simplexMap ![3, 4, 5])) +
        φ (σ.comp (simplexMap ![0, 1, 2])) *
          singularCoboundary X5 2 φ (σ.comp (simplexMap ![2, 3, 4, 5])) := by
    simp only [singularCoboundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk, cochainCup,
      ContinuousMap.comp_assoc, simplexFace, frontSimplex, backSimplex, simplexMap_comp]
    rw [Fin.sum_univ_six, Fin.sum_univ_four, Fin.sum_univ_four]
    have mk3 : ∀ (f g : Fin 3 → Fin 6), f 0 = g 0 → f 1 = g 1 → f 2 = g 2 → f = g :=
      fun f g h0 h1 h2 => by funext k; fin_cases k <;> assumption
    have e0f : ((0 : Fin 6).succAbove ∘ fun k : Fin 3 => (⟨k.1, by omega⟩ : Fin 5)) =
        (![0, 1, 2, 3] ∘ (0 : Fin 4).succAbove) := mk3 _ _ rfl rfl rfl
    have e0b : ((0 : Fin 6).succAbove ∘ fun k : Fin 3 => (⟨2 + k.1, by omega⟩ : Fin 5)) =
        ![3, 4, 5] := mk3 _ _ rfl rfl rfl
    have e1f : ((1 : Fin 6).succAbove ∘ fun k : Fin 3 => (⟨k.1, by omega⟩ : Fin 5)) =
        (![0, 1, 2, 3] ∘ (1 : Fin 4).succAbove) := mk3 _ _ rfl rfl rfl
    have e1b : ((1 : Fin 6).succAbove ∘ fun k : Fin 3 => (⟨2 + k.1, by omega⟩ : Fin 5)) =
        ![3, 4, 5] := mk3 _ _ rfl rfl rfl
    have e2f : ((2 : Fin 6).succAbove ∘ fun k : Fin 3 => (⟨k.1, by omega⟩ : Fin 5)) =
        (![0, 1, 2, 3] ∘ (2 : Fin 4).succAbove) := mk3 _ _ rfl rfl rfl
    have e2b : ((2 : Fin 6).succAbove ∘ fun k : Fin 3 => (⟨2 + k.1, by omega⟩ : Fin 5)) =
        ![3, 4, 5] := mk3 _ _ rfl rfl rfl
    have e3f : ((3 : Fin 6).succAbove ∘ fun k : Fin 3 => (⟨k.1, by omega⟩ : Fin 5)) =
        ![0, 1, 2] := mk3 _ _ rfl rfl rfl
    have e3b : ((3 : Fin 6).succAbove ∘ fun k : Fin 3 => (⟨2 + k.1, by omega⟩ : Fin 5)) =
        (![2, 3, 4, 5] ∘ (1 : Fin 4).succAbove) := mk3 _ _ rfl rfl rfl
    have e4f : ((4 : Fin 6).succAbove ∘ fun k : Fin 3 => (⟨k.1, by omega⟩ : Fin 5)) =
        ![0, 1, 2] := mk3 _ _ rfl rfl rfl
    have e4b : ((4 : Fin 6).succAbove ∘ fun k : Fin 3 => (⟨2 + k.1, by omega⟩ : Fin 5)) =
        (![2, 3, 4, 5] ∘ (2 : Fin 4).succAbove) := mk3 _ _ rfl rfl rfl
    have e5f : ((5 : Fin 6).succAbove ∘ fun k : Fin 3 => (⟨k.1, by omega⟩ : Fin 5)) =
        ![0, 1, 2] := mk3 _ _ rfl rfl rfl
    have e5b : ((5 : Fin 6).succAbove ∘ fun k : Fin 3 => (⟨2 + k.1, by omega⟩ : Fin 5)) =
        (![2, 3, 4, 5] ∘ (3 : Fin 4).succAbove) := mk3 _ _ rfl rfl rfl
    have em1 : (![0, 1, 2, 3] ∘ (3 : Fin 4).succAbove : Fin 3 → Fin 6) = ![0, 1, 2] :=
      mk3 _ _ rfl rfl rfl
    have em2 : (![2, 3, 4, 5] ∘ (0 : Fin 4).succAbove : Fin 3 → Fin 6) = ![3, 4, 5] :=
      mk3 _ _ rfl rfl rfl
    rw [e0f, e0b, e1f, e1b, e2f, e2b, e3f, e3b, e4f, e4b, e5f, e5b, em1, em2]
    norm_num
    ring
  rw [hsum, a, b, zero_mul, mul_zero, add_zero]; rfl

noncomputable def alphaClass : SingularCohomology X5 2 :=
  QuotientAddGroup.mk ⟨alphaCochain, alphaCochain_mem_cocycles⟩

noncomputable def gammaClass : SingularCohomology X5 4 :=
  QuotientAddGroup.mk ⟨cochainCup alphaCochain alphaCochain,
    cupSquare_mem_cocycles alphaCochain alphaCochain_mem_cocycles⟩

lemma alphaClass_two_nsmul : (2 : ℕ) • alphaClass = 0 := by
  change QuotientAddGroup.mk ((2 : ℕ) • (⟨alphaCochain, alphaCochain_mem_cocycles⟩ :
    singularCocycles X5 2)) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  change (2 : ℕ) • alphaCochain ∈ (singularCoboundary X5 1).range
  refine ⟨liftCochain, ?_⟩
  rw [delta_liftCochain]
  rfl

lemma alphaClass_torsion : IsOfFinAddOrder alphaClass :=
  isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by norm_num, alphaClass_two_nsmul⟩

lemma alphaClass_isCupProduct : IsCupProduct alphaClass alphaClass gammaClass :=
  ⟨⟨alphaCochain, alphaCochain_mem_cocycles⟩,
    ⟨alphaCochain, alphaCochain_mem_cocycles⟩,
    ⟨cochainCup alphaCochain alphaCochain,
      cupSquare_mem_cocycles alphaCochain alphaCochain_mem_cocycles⟩,
    rfl, rfl, rfl, rfl⟩

/-! ## Section 6: The 384-simplex Kuhn 4-cycle on the flat cusp 4-manifold and `γ ≠ 0` -/

/-- Canonical word lift `ω : 𝔽₂⁴ → RacgGroup` using the four commuting generators `cuspA 0..3`. -/
def sheetLift (g : Fin 4 → ZMod 2) : RacgGroup :=
  (if g 0 = 1 then racgGen (cuspA 0) else 1) *
    (if g 1 = 1 then racgGen (cuspA 1) else 1) *
    (if g 2 = 1 then racgGen (cuspA 2) else 1) *
    (if g 3 = 1 then racgGen (cuspA 3) else 1)

lemma sheetLift_comm_cuspA (g : Fin 4 → ZMod 2) (r : Fin 4) :
    sheetLift g * racgGen (cuspA r) = racgGen (cuspA r) * sheetLift g := by
  have hc : ∀ s : Fin 4, (if g s = 1 then racgGen (cuspA s) else 1) * racgGen (cuspA r) =
      racgGen (cuspA r) * (if g s = 1 then racgGen (cuspA s) else 1) := fun s => by
    split_ifs
    · by_cases hsr : s = r
      · subst hsr; rfl
      · exact racgGen_comm (cuspA_adj hsr)
    · simp
  simp only [sheetLift, mul_assoc]
  rw [hc 3, ← mul_assoc (if g 2 = 1 then _ else 1), hc 2, mul_assoc (racgGen (cuspA r)),
    ← mul_assoc (if g 1 = 1 then _ else 1), hc 1, mul_assoc (racgGen (cuspA r)),
    ← mul_assoc (if g 0 = 1 then _ else 1), hc 0, mul_assoc]

lemma sheetLift_add_colA (g : Fin 4 → ZMod 2) (r : Fin 4) :
    sheetLift (g + colA r) = sheetLift g * racgGen (cuspA r) := by
  have flip : ∀ (x : ZMod 2) (a : RacgGroup), a * a = 1 →
      (if x + 1 = 1 then a else 1) = (if x = 1 then a else 1) * a := fun x a ha => by
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    have h01 : (0 : ZMod 2) ≠ 1 := by intro h; cases h
    rcases zmod2_cases x with rfl | rfl <;> simp [h11, h01, ha]
  have hc : ∀ {s t : Fin 4}, s ≠ t →
      racgGen (cuspA s) * (if g t = 1 then racgGen (cuspA t) else 1) =
        (if g t = 1 then racgGen (cuspA t) else 1) * racgGen (cuspA s) := fun hst => by
    split_ifs
    · exact racgGen_comm (cuspA_adj hst)
    · simp
  fin_cases r
  · simp only [sheetLift, Pi.add_apply, colA, Pi.single_apply]
    change (if g 0 + 1 = 1 then _ else 1) * (if g 1 + 0 = 1 then _ else 1) *
        (if g 2 + 0 = 1 then _ else 1) * (if g 3 + 0 = 1 then _ else 1) = _
    simp only [add_zero, flip (g 0) _ (racgGen_mul_self _), mul_assoc]
    congr 1
    rw [← mul_assoc (racgGen (cuspA 0)), hc (by omega : (0 : Fin 4) ≠ 1), mul_assoc,
      ← mul_assoc (racgGen (cuspA 0)), hc (by omega : (0 : Fin 4) ≠ 2), mul_assoc,
      hc (by omega : (0 : Fin 4) ≠ 3)]; rfl
  · simp only [sheetLift, Pi.add_apply, colA, Pi.single_apply]
    change (if g 0 + 0 = 1 then _ else 1) * (if g 1 + 1 = 1 then _ else 1) *
        (if g 2 + 0 = 1 then _ else 1) * (if g 3 + 0 = 1 then _ else 1) = _
    simp only [add_zero, flip (g 1) _ (racgGen_mul_self _), mul_assoc]
    congr 2
    rw [← mul_assoc (racgGen (cuspA 1)), hc (by omega : (1 : Fin 4) ≠ 2), mul_assoc,
      hc (by omega : (1 : Fin 4) ≠ 3)]; rfl
  · simp only [sheetLift, Pi.add_apply, colA, Pi.single_apply]
    change (if g 0 + 0 = 1 then _ else 1) * (if g 1 + 0 = 1 then _ else 1) *
        (if g 2 + 1 = 1 then _ else 1) * (if g 3 + 0 = 1 then _ else 1) = _
    simp only [add_zero, flip (g 2) _ (racgGen_mul_self _), mul_assoc]
    congr 3
    exact hc (by omega : (2 : Fin 4) ≠ 3)
  · simp only [sheetLift, Pi.add_apply, colA, Pi.single_apply]
    change (if g 0 + 0 = 1 then _ else 1) * (if g 1 + 0 = 1 then _ else 1) *
        (if g 2 + 0 = 1 then _ else 1) * (if g 3 + 1 = 1 then _ else 1) = _
    simp only [add_zero, flip (g 3) _ (racgGen_mul_self _), mul_assoc]; rfl

lemma phiHom_sheetLift (g : Fin 4 → ZMod 2) :
    Multiplicative.toAdd (phiHom (sheetLift g)) = pad4 g := by
  have hterm : ∀ r : Fin 4,
      Multiplicative.toAdd (phiHom (if g r = 1 then racgGen (cuspA r) else 1)) =
        if g r = 1 then pad4 (colA r) else 0 := fun r => by
    split_ifs <;> simp [phiHom, facetColor_cuspA]
  simp only [sheetLift, map_mul, toAdd_mul, hterm]
  ext j
  by_cases hj : j.1 < 4
  · let r : Fin 4 := ⟨j.1, hj⟩
    have hval : ∀ s : Fin 4, (if g s = 1 then pad4 (colA s) else 0) j =
        if s = r then g r else 0 := fun s => by
      by_cases hsr : s = r
      · rw [hsr, if_pos rfl]
        rcases zmod2_cases (g r) with h0 | h1
        · rw [h0, if_neg zero_ne_one]; rfl
        · rw [h1, if_pos rfl]; simp [pad4, hj, colA, r]
      · rw [if_neg hsr]
        by_cases h1 : g s = 1
        · rw [if_pos h1]
          have hrs : r ≠ s := fun h => hsr h.symm
          simp only [pad4, hj, ↓reduceDIte, colA]
          exact Pi.single_eq_of_ne (M := fun _ : Fin 4 => ZMod 2) hrs 1
        · rw [if_neg h1]; rfl
    simp only [Pi.add_apply, hval, pad4, hj, ↓reduceDIte]
    change (if (0 : Fin 4) = r then g r else 0) + (if (1 : Fin 4) = r then g r else 0) +
      (if (2 : Fin 4) = r then g r else 0) + (if (3 : Fin 4) = r then g r else 0) = g r
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with hr | hr <;>
      (try rcases hr with hr | hr) <;> (try rcases hr with hr | hr) <;>
      rw [hr] <;> simp
  · have hval0 : ∀ s : Fin 4, (if g s = 1 then pad4 (colA s) else 0) j = 0 := fun s => by
      by_cases h1 : g s = 1
      · rw [if_pos h1]; simp [pad4, hj]
      · rw [if_neg h1]; rfl
    simp [Pi.add_apply, hval0, pad4, hj]

lemma chiVal_sheetLift (g : Fin 4 → ZMod 2) : chiVal (sheetLift g) = 0 := by
  have hterm : ∀ r : Fin 4, chiVal (if g r = 1 then racgGen (cuspA r) else 1) = 0 := fun r => by
    split_ifs <;> simp [cuspA_ne_cuspB]
  simp only [sheetLift, chiVal_mul, hterm, add_zero]

/-- Exact computation of `gammaChi (deckElem (sheetLift g • cubeVertPt v))` by upper-triangular
back-substitution. -/
def vertChiFormula (v : Fin 4 → Bool) (g : Fin 4 → ZMod 2) : ZMod 2 :=
  if v 0 then
    g 0 + (if v 1 then g 1 + (if v 3 then g 3 else 0) else 0) + (if v 2 then g 2 else 0)
  else 0

lemma gammaChi_deckElem_cubeVert (v : Fin 4 → Bool) (g : Fin 4 → ZMod 2) :
    gammaChi (deckElem (hypAct (racgToOPlus (sheetLift g)) (cubeVertPt v))) =
      vertChiFormula v g := by
  let s3 : ZMod 2 := g 3
  let s2 : ZMod 2 := g 2
  let s1 : ZMod 2 := g 1 + if v 3 then s3 else 0
  let s0 : ZMod 2 := g 0 + (if v 1 then s1 else 0) + (if v 2 then s2 else 0)
  let F : Fin 4 → Facet := fun r => if v r then cuspB r else cuspA r
  let stab : RacgGroup :=
    (if s0 = 1 then racgGen (F 0) else 1) *
      (if s1 = 1 then racgGen (F 1) else 1) *
      (if s2 = 1 then racgGen (F 2) else 1) *
      (if s3 = 1 then racgGen (F 3) else 1)
  let z : RacgGroup := sheetLift g * stab
  have hcolF : ∀ r : Fin 4, facetColor (F r) = pad4 (if v r then colB r else colA r) := fun r => by
    simp only [F]; cases v r <;> simp [facetColor_cuspA, facetColor_cuspB]
  have htwo : ∀ x : ZMod 2, x + x = 0 := CharTwo.add_self_eq_zero
  have htwo2 : ∀ x y : ZMod 2, x + (x + y) = y := fun x y => by rw [← add_assoc, htwo, zero_add]
  have hz_ker : z ∈ phiHom.ker := by
    rw [MonoidHom.mem_ker]
    apply Multiplicative.toAdd.injective
    have hsmul : ∀ (s : ZMod 2) (r : Fin 4),
        Multiplicative.toAdd (phiHom (if s = 1 then racgGen (F r) else 1)) =
          fun j => s * facetColor (F r) j := fun s r => by
      rcases zmod2_cases s with rfl | rfl <;> ext j <;> simp [phiHom]
    simp only [z, stab, map_mul, toAdd_mul, phiHom_sheetLift, hsmul, toAdd_one]
    ext j
    simp only [Pi.add_apply, Pi.zero_apply, hcolF]
    by_cases hj : j.1 < 4
    · let k : Fin 4 := ⟨j.1, hj⟩
      simp only [pad4, hj, ↓reduceDIte]
      change g k + (s0 * (if v 0 then colB 0 else colA 0) k +
        s1 * (if v 1 then colB 1 else colA 1) k +
        s2 * (if v 2 then colB 2 else colA 2) k +
        s3 * (if v 3 then colB 3 else colA 3) k) = 0
      have hk0 : (if v 0 then colB 0 else colA 0) 0 = 1 := by cases v 0 <;> rfl
      have hk11 : (if v 1 then colB 1 else colA 1) 1 = 1 := by cases v 1 <;> rfl
      have hk22 : (if v 2 then colB 2 else colA 2) 2 = 1 := by cases v 2 <;> rfl
      have hk33 : (if v 3 then colB 3 else colA 3) 3 = 1 := by cases v 3 <;> rfl
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with hk | hk | hk | hk
      · rw [hk, hk0, mul_one]
        have c1 : s1 * (if v 1 then colB 1 else colA 1) 0 = if v 1 then s1 else 0 := by
          cases v 1 <;> simp [colB, colA]
        have c2 : s2 * (if v 2 then colB 2 else colA 2) 0 = if v 2 then s2 else 0 := by
          cases v 2 <;> simp [colB, colA]
        have c3 : s3 * (if v 3 then colB 3 else colA 3) 0 = 0 := by
          cases v 3 <;> simp [colB, colA]
        rw [c1, c2, c3, add_zero]
        dsimp only [s0]
        set a := if v 1 then s1 else 0
        set b := if v 2 then s2 else 0
        calc g 0 + (g 0 + a + b + a + b)
            = (g 0 + g 0) + (a + a) + (b + b) := by abel
          _ = 0 := by simp [htwo]
      · rw [hk, hk11, mul_one]
        have c0 : s0 * (if v 0 then colB 0 else colA 0) 1 = 0 := by cases v 0 <;> simp [colB, colA]
        have c2 : s2 * (if v 2 then colB 2 else colA 2) 1 = 0 := by cases v 2 <;> simp [colB, colA]
        have c3 : s3 * (if v 3 then colB 3 else colA 3) 1 = if v 3 then s3 else 0 := by
          cases v 3 <;> simp [colB, colA]
        rw [c0, c2, c3, zero_add, add_zero]
        dsimp only [s1]
        set a := if v 3 then s3 else 0
        calc g 1 + (g 1 + a + a) = (g 1 + g 1) + (a + a) := by abel
          _ = 0 := by simp [htwo]
      · rw [hk, hk22, mul_one]
        have c0 : s0 * (if v 0 then colB 0 else colA 0) 2 = 0 := by cases v 0 <;> simp [colB, colA]
        have c1 : s1 * (if v 1 then colB 1 else colA 1) 2 = 0 := by cases v 1 <;> simp [colB, colA]
        have c3 : s3 * (if v 3 then colB 3 else colA 3) 2 = 0 := by cases v 3 <;> simp [colB, colA]
        rw [c0, c1, c3, zero_add, zero_add, add_zero]; exact htwo (g 2)
      · rw [hk, hk33, mul_one]
        have c0 : s0 * (if v 0 then colB 0 else colA 0) 3 = 0 := by cases v 0 <;> simp [colB, colA]
        have c1 : s1 * (if v 1 then colB 1 else colA 1) 3 = 0 := by cases v 1 <;> simp [colB, colA]
        have c2 : s2 * (if v 2 then colB 2 else colA 2) 3 = 0 := by cases v 2 <;> simp [colB, colA]
        rw [c0, c1, c2, zero_add, zero_add, zero_add]; exact htwo (g 3)
    · simp [pad4, hj]
  have hFfix : ∀ (s : ZMod 2) (r : Fin 4),
      hypAct (racgToOPlus (if s = 1 then racgGen (F r) else 1)) (cubeVertPt v) =
        cubeVertPt v := fun s r => by
    split_ifs
    · rw [racgToOPlus_gen]; simp only [F, cubeVertPt]
      cases hvr : v r
      · exact horoEmbed_cuspA_fix (by simp [hvr])
      · exact horoEmbed_cuspB_fix (by simp [hvr])
    · simp
  have hz_act : hypAct (racgToOPlus z) (cubeVertPt v) =
      hypAct (racgToOPlus (sheetLift g)) (cubeVertPt v) := by
    simp only [z, stab, map_mul, hypAct_mul, hFfix]
  let γ : gammaSubgroup := ⟨racgToOPlus z, ⟨z, hz_ker, rfl⟩⟩
  have hq : quotProj (hypAct (racgToOPlus (sheetLift g)) (cubeVertPt v)) =
      quotProj (cubeVertPt v) :=
    (quotProj_eq_iff _ _).mpr ⟨γ⁻¹, by
      change hypAct (racgToOPlus z)⁻¹ _ = _
      rw [← hz_act, hypAct_inv_apply]⟩
  have hdeck : deckElem (hypAct (racgToOPlus (sheetLift g)) (cubeVertPt v)) = γ := by
    apply deckElem_eq
    rw [hq, repPt_cubeVertPt]
    exact hz_act
  rw [hdeck, gammaChi_spec z hz_ker]
  have hFne : ∀ r : Fin 4, r ≠ 0 → F r ≠ cuspB 0 := fun r hr => by
    simp only [F]; cases v r
    · exact cuspA_ne_cuspB r 0
    · exact fun h => hr (cuspB_injective h)
  have hc1 : chiVal (if s1 = 1 then racgGen (F 1) else 1) = 0 := by
    split_ifs <;> simp [hFne 1 (by omega)]
  have hc2 : chiVal (if s2 = 1 then racgGen (F 2) else 1) = 0 := by
    split_ifs <;> simp [hFne 2 (by omega)]
  have hc3 : chiVal (if s3 = 1 then racgGen (F 3) else 1) = 0 := by
    split_ifs <;> simp [hFne 3 (by omega)]
  simp only [z, stab, chiVal_mul, chiVal_sheetLift, hc1, hc2, hc3, add_zero, zero_add]
  unfold vertChiFormula
  cases hv0 : v 0
  · have h0 : F 0 = cuspA 0 := by simp [F, hv0]
    rw [h0]
    by_cases hs : s0 = 1 <;> simp [hs, cuspA_ne_cuspB]
  · have h0 : F 0 = cuspB 0 := by simp [F, hv0]
    rw [h0]
    change chiVal (if s0 = 1 then racgGen (cuspB 0) else 1) = s0
    rcases zmod2_cases s0 with hs | hs <;> rw [hs] <;> simp

/-- Kuhn 4-simplex map `Δ⁴ → [0, 1]⁴` and singular 4-simplices `σ_{g, π}` in `X₅`. -/
def kuhnMap (π : Equiv.Perm (Fin 4)) (s : StdSimplex 4) : Fin 4 → ℝ :=
  fun k => ∑ m : Fin 5, if (π.symm k).1 < m.1 then s.1 m else 0

lemma kuhnMap_continuous (π : Equiv.Perm (Fin 4)) : Continuous (kuhnMap π) :=
  continuous_pi fun k => continuous_finsetSum Finset.univ fun m _ => by
    by_cases h : (π.symm k).1 < m.1
    · simp only [h, ↓reduceIte]; exact (continuous_apply m).comp continuous_subtype_val
    · simp only [h, ↓reduceIte]; exact continuous_const

def kuhnVert (π : Equiv.Perm (Fin 4)) (m : Fin 5) : Fin 4 → Bool :=
  fun k => if (π.symm k).1 < m.1 then true else false

lemma kuhnMap_vert (π : Equiv.Perm (Fin 4)) (m : Fin 5) :
    kuhnMap π (simplexVert m) = fun k => if kuhnVert π m k then 1 else 0 := by
  funext k
  simp only [kuhnMap, simplexVert, Pi.single_apply, kuhnVert]
  rw [Finset.sum_eq_single m]
  · by_cases h : (π.symm k).1 < m.1 <;> simp [h]
  · intro j _ hjm; simp [hjm]
  · intro h; exact absurd (Finset.mem_univ m) h

noncomputable def kuhnLift (g : Fin 4 → ZMod 2) (π : Equiv.Perm (Fin 4)) :
    C(StdSimplex 4, HyperbolicSpace5) where
  toFun s := hypAct (racgToOPlus (sheetLift g)) (horoEmbed (kuhnMap π s))
  continuous_toFun :=
    (Continuous.subtype_mk
      ((racgToOPlus (sheetLift g)).1.toLinearMap.continuous_of_finiteDimensional.comp
        continuous_subtype_val) _).comp (horoEmbed_continuous.comp (kuhnMap_continuous π))

noncomputable def kuhnSimplex (g : Fin 4 → ZMod 2) (π : Equiv.Perm (Fin 4)) :
    SingularSimplex X5 4 :=
  ⟨quotProj ∘ kuhnLift g π, quotProj_continuous.comp (kuhnLift g π).continuous⟩

/-- Exact formula for `(α₀ ⌣ α₀)(σ_{g, π})` and enumeration of the 3 nonzero terms out of 384. -/
lemma cupSquare_kuhnSimplex (g : Fin 4 → ZMod 2) (π : Equiv.Perm (Fin 4)) :
    cochainCup alphaCochain alphaCochain (kuhnSimplex g π) =
      if (∀ r : Fin 4,
        vertChiFormula (kuhnVert π r.castSucc) g +
          vertChiFormula (kuhnVert π r.succ) g = 1) then 1 else 0 := by
  let c : Fin 5 → ZMod 2 := fun m => vertChiFormula (kuhnVert π m) g
  have hedge : ∀ (f : Fin 2 → Fin 5),
      liftCochain ((kuhnSimplex g π).comp (simplexMap f)) =
        if c (f 0) + c (f 1) = 1 then 1 else 0 := fun f => by
    let F := (kuhnLift g π).comp (simplexMap f)
    have hF : quotProj ∘ F = (kuhnSimplex g π).comp (simplexMap f) := rfl
    unfold liftCochain
    rw [edgeHolonomy_of_lift _ F hF, gammaChi_mul, gammaChi_inv]
    have hv : ∀ a : Fin 2, gammaChi (deckElem (F (simplexVert a))) = c (f a) := fun a => by
      have hFa : F (simplexVert a) =
          hypAct (racgToOPlus (sheetLift g)) (cubeVertPt (kuhnVert π (f a))) := by
        change hypAct (racgToOPlus (sheetLift g))
          (horoEmbed (kuhnMap π (simplexMap f (simplexVert a)))) = _
        rw [simplexMap_vert, kuhnMap_vert]; rfl
      rw [hFa]
      exact gammaChi_deckElem_cubeVert (kuhnVert π (f a)) g
    rw [hv 0, hv 1]
  simp only [cochainCup, alphaCochain, ContinuousMap.comp_assoc, frontSimplex, backSimplex,
    simplexFace, simplexMap_comp, hedge]
  have hf0 : (fun k : Fin 2 => (⟨((2 : Fin 3).succAbove k).1, by omega⟩ : Fin 5)) 0 = 0 := rfl
  have hf1 : (fun k : Fin 2 => (⟨((2 : Fin 3).succAbove k).1, by omega⟩ : Fin 5)) 1 = 1 := rfl
  have hf2 : (fun k : Fin 2 => (⟨((0 : Fin 3).succAbove k).1, by omega⟩ : Fin 5)) 0 = 1 := rfl
  have hf3 : (fun k : Fin 2 => (⟨((0 : Fin 3).succAbove k).1, by omega⟩ : Fin 5)) 1 = 2 := rfl
  have hb0 : (fun k : Fin 2 => (⟨2 + ((2 : Fin 3).succAbove k).1, by omega⟩ : Fin 5)) 0 = 2 := rfl
  have hb1 : (fun k : Fin 2 => (⟨2 + ((2 : Fin 3).succAbove k).1, by omega⟩ : Fin 5)) 1 = 3 := rfl
  have hb2 : (fun k : Fin 2 => (⟨2 + ((0 : Fin 3).succAbove k).1, by omega⟩ : Fin 5)) 0 = 3 := rfl
  have hb3 : (fun k : Fin 2 => (⟨2 + ((0 : Fin 3).succAbove k).1, by omega⟩ : Fin 5)) 1 = 4 := rfl
  change ((if c 0 + c 1 = 1 then (1 : ℤ) else 0) * (if c 1 + c 2 = 1 then 1 else 0)) *
      ((if c 2 + c 3 = 1 then 1 else 0) * (if c 3 + c 4 = 1 then 1 else 0)) =
    if ∀ r : Fin 4, c r.castSucc + c r.succ = 1 then 1 else 0
  have hfa : (∀ r : Fin 4, c r.castSucc + c r.succ = 1) ↔
      (c 0 + c 1 = 1 ∧ c 1 + c 2 = 1 ∧ c 2 + c 3 = 1 ∧ c 3 + c 4 = 1) :=
    ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, fun ⟨a0, a1, a2, a3⟩ r => by fin_cases r <;> assumption⟩
  by_cases h0 : c 0 + c 1 = 1 <;> by_cases h1 : c 1 + c 2 = 1 <;>
    by_cases h2 : c 2 + c 3 = 1 <;> by_cases h3 : c 3 + c 4 = 1 <;>
    simp [hfa, h0, h1, h2, h3]

/-- Pure algebraic characterization of the 3 hits `(g, π)` out of 384. -/
lemma kuhn_hit_iff (g : Fin 4 → ZMod 2) (π : Equiv.Perm (Fin 4)) :
    (∀ r : Fin 4,
      vertChiFormula (kuhnVert π r.castSucc) g +
        vertChiFormula (kuhnVert π r.succ) g = 1) ↔
      (g = fun _ => 1) ∧
        (π = 1 ∨ π = Equiv.swap 2 3 ∨ π = Equiv.swap 1 2) := by
  set c : Fin 5 → ZMod 2 := fun m => vertChiFormula (kuhnVert π m) g
  have hfa : (∀ r : Fin 4, c r.castSucc + c r.succ = 1) ↔
      (c 0 + c 1 = 1 ∧ c 1 + c 2 = 1 ∧ c 2 + c 3 = 1 ∧ c 3 + c 4 = 1) :=
    ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, fun ⟨a0, a1, a2, a3⟩ r => by fin_cases r <;> assumption⟩
  rw [hfa]
  have hc0 : c 0 = 0 := by simp [c, vertChiFormula, kuhnVert]
  have z2_11 : (1 : ZMod 2) + 1 = 0 := rfl
  have hseq : (c 0 + c 1 = 1 ∧ c 1 + c 2 = 1 ∧ c 2 + c 3 = 1 ∧ c 3 + c 4 = 1) ↔
      (c 1 = 1 ∧ c 2 = 0 ∧ c 3 = 1 ∧ c 4 = 0) := by
    rw [hc0]
    have z2 : ∀ x y : ZMod 2, (x = 1 → (x + y = 1 ↔ y = 0)) ∧ (x = 0 → (x + y = 1 ↔ y = 1)) := by
      intro x y
      rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;>
        simp [z2_11]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have e1 : c 1 = 1 := by simpa using h1
      have e2 : c 2 = 0 := ((z2 (c 1) (c 2)).1 e1).mp h2
      have e3 : c 3 = 1 := ((z2 (c 2) (c 3)).2 e2).mp h3
      have e4 : c 4 = 0 := ((z2 (c 3) (c 4)).1 e3).mp h4
      exact ⟨e1, e2, e3, e4⟩
    · rintro ⟨e1, e2, e3, e4⟩; simp [e1, e2, e3, e4]
  rw [hseq]
  have z2_add1 : ∀ x : ZMod 2, (1 + x = 0 ↔ x = 1) ∧ (x + 1 = 0 ↔ x = 1) := fun x => by
    rcases zmod2_cases x with rfl | rfl <;> simp [z2_11]
  constructor
  · rintro ⟨e1, e2, e3, e4⟩
    -- From c 1 = 1, kuhnVert π 1 0 = true, so π.symm 0 = 0!
    have hpi0 : π.symm 0 = 0 := by
      by_contra hne
      have : ¬(π.symm 0).1 < 1 := by omega
      simp [c, vertChiFormula, kuhnVert, this] at e1
    have h1not0 : ∀ k : Fin 4, k ≠ 0 → ¬(π.symm k).1 < 1 := fun k hk hlt => by
      have : π.symm k = 0 := by omega
      exact hk (π.symm.injective (this.trans hpi0.symm))
    have hg0 : g 0 = 1 := by
      simp only [c, vertChiFormula, kuhnVert, Fin.val_one, hpi0, Fin.val_zero, zero_lt_one,
        h1not0 1 (by omega), h1not0 2 (by omega),
        Bool.false_eq_true, ↓reduceIte, add_zero] at e1
      exact e1
    -- The values (π.symm 1, π.symm 2, π.symm 3) are a permutation of {1, 2, 3} (6 cases)!
    have hne0 : ∀ k : Fin 4, k ≠ 0 → π.symm k ≠ 0 := fun k hk h =>
      hk (π.symm.injective (h.trans hpi0.symm))
    have h1v := hne0 1 (by omega); have h2v := hne0 2 (by omega); have h3v := hne0 3 (by omega)
    have h12 : π.symm 1 ≠ π.symm 2 := fun h => (by omega : (1 : Fin 4) ≠ 2) (π.symm.injective h)
    have h13 : π.symm 1 ≠ π.symm 3 := fun h => (by omega : (1 : Fin 4) ≠ 3) (π.symm.injective h)
    have h23 : π.symm 2 ≠ π.symm 3 := fun h => (by omega : (2 : Fin 4) ≠ 3) (π.symm.injective h)
    simp only [c, vertChiFormula, kuhnVert, hpi0, hg0] at e2 e3 e4
    have mk_g : g 1 = 1 → g 2 = 1 → g 3 = 1 → g = fun _ => 1 := fun h1 h2 h3 => by
      funext k; fin_cases k <;> assumption
    have mk_pi : ∀ σ : Equiv.Perm (Fin 4),
        π.symm 0 = σ.symm 0 → π.symm 1 = σ.symm 1 → π.symm 2 = σ.symm 2 → π.symm 3 = σ.symm 3 →
        π = σ := fun σ a0 a1 a2 a3 => by
      apply Equiv.symm_bijective.injective; ext k; fin_cases k <;> simp_all
    rcases (show π.symm 1 = 1 ∨ π.symm 1 = 2 ∨ π.symm 1 = 3 by omega) with s1 | s1 | s1 <;>
      rcases (show π.symm 2 = 1 ∨ π.symm 2 = 2 ∨ π.symm 2 = 3 by omega) with s2 | s2 | s2 <;>
      rcases (show π.symm 3 = 1 ∨ π.symm 3 = 2 ∨ π.symm 3 = 3 by omega) with s3 | s3 | s3
    all_goals try exact absurd (s1.trans s2.symm) h12
    all_goals try exact absurd (s1.trans s3.symm) h13
    all_goals try exact absurd (s2.trans s3.symm) h23
    · -- (1, 2, 3) => π = 1
      simp only [s1, s2, s3] at e2 e3 e4
      norm_num at e2 e3 e4
      have hg1 : g 1 = 1 := (z2_add1 (g 1)).1.mp e2
      rw [hg1, z2_11, zero_add] at e3
      rw [hg1, e3] at e4
      have hg3 : g 3 = 1 := by rcases zmod2_cases (g 3) with h | h <;> simp [h, z2_11] at e4 ⊢
      exact ⟨mk_g hg1 e3 hg3, Or.inl (mk_pi 1 hpi0 s1 s2 s3)⟩
    · -- (1, 3, 2) => π = swap 2 3
      simp only [s1, s2, s3] at e2 e3 e4
      norm_num at e2 e3 e4
      have hg1 : g 1 = 1 := (z2_add1 (g 1)).1.mp e2
      rw [hg1] at e3 e4
      have hg3 : g 3 = 1 := by rcases zmod2_cases (g 3) with h | h <;> simp [h, z2_11] at e3 ⊢
      rw [hg3, z2_11, add_zero] at e4
      have hg2 : g 2 = 1 := (z2_add1 (g 2)).1.mp e4
      exact ⟨mk_g hg1 hg2 hg3, Or.inr (Or.inl (mk_pi (Equiv.swap 2 3) hpi0 s1 s2 s3))⟩
    · -- (2, 1, 3) => π = swap 1 2
      simp only [s1, s2, s3] at e2 e3 e4
      norm_num at e2 e3 e4
      have hg2 : g 2 = 1 := (z2_add1 (g 2)).1.mp e2
      rw [hg2] at e3 e4
      have hg1 : g 1 = 1 := by rcases zmod2_cases (g 1) with h | h <;> simp [h, z2_11] at e3 ⊢
      rw [hg1] at e4
      have hg3 : g 3 = 1 := by rcases zmod2_cases (g 3) with h | h <;> simp [h, z2_11] at e4 ⊢
      exact ⟨mk_g hg1 hg2 hg3, Or.inr (Or.inr (mk_pi (Equiv.swap 1 2) hpi0 s1 s2 s3))⟩
    · -- (2, 3, 1) => impossible (e2 gives 1 = 0)
      simp only [s1, s2, s3] at e2; norm_num at e2
    · -- (3, 1, 2) => impossible (e2 gives g 2 = 1 while e3 gives g 2 = 0)
      simp only [s1, s2, s3] at e2 e3; norm_num at e2 e3
      exact absurd (e3.symm.trans ((z2_add1 (g 2)).1.mp e2)) zero_ne_one
    · -- (3, 2, 1) => impossible (e2 gives 1 = 0)
      simp only [s1, s2, s3] at e2; norm_num at e2
  · rintro ⟨rfl, rfl | rfl | rfl⟩
    · have s0 : (1 : Equiv.Perm (Fin 4)).symm 0 = 0 := rfl
      have s1 : (1 : Equiv.Perm (Fin 4)).symm 1 = 1 := rfl
      have s2 : (1 : Equiv.Perm (Fin 4)).symm 2 = 2 := rfl
      have s3 : (1 : Equiv.Perm (Fin 4)).symm 3 = 3 := rfl
      simp only [c, vertChiFormula, kuhnVert, s0, s1, s2, s3]
      refine ⟨by norm_num, by norm_num; rfl, by norm_num; rfl, by norm_num; rfl⟩
    · have s0 : (Equiv.swap (2 : Fin 4) 3).symm 0 = 0 := rfl
      have s1 : (Equiv.swap (2 : Fin 4) 3).symm 1 = 1 := rfl
      have s2 : (Equiv.swap (2 : Fin 4) 3).symm 2 = 3 := rfl
      have s3 : (Equiv.swap (2 : Fin 4) 3).symm 3 = 2 := rfl
      simp only [c, vertChiFormula, kuhnVert, s0, s1, s2, s3]
      refine ⟨by norm_num, by norm_num; rfl, by norm_num; rfl, by norm_num; rfl⟩
    · have s0 : (Equiv.swap (1 : Fin 4) 2).symm 0 = 0 := rfl
      have s1 : (Equiv.swap (1 : Fin 4) 2).symm 1 = 2 := rfl
      have s2 : (Equiv.swap (1 : Fin 4) 2).symm 2 = 1 := rfl
      have s3 : (Equiv.swap (1 : Fin 4) 2).symm 3 = 3 := rfl
      simp only [c, vertChiFormula, kuhnVert, s0, s1, s2, s3]
      refine ⟨by norm_num, by norm_num; rfl, by norm_num; rfl, by norm_num; rfl⟩

abbrev KuhnIdx : Type := (Fin 4 → ZMod 2) × Equiv.Perm (Fin 4)

lemma sum_cupSquare_kuhn :
    ∑ p : KuhnIdx, cochainCup alphaCochain alphaCochain (kuhnSimplex p.1 p.2) = 3 := by
  simp_rw [cupSquare_kuhnSimplex, kuhn_hit_iff]
  let g1 : Fin 4 → ZMod 2 := fun _ => 1
  let p1 : KuhnIdx := (g1, 1)
  let p2 : KuhnIdx := (g1, Equiv.swap 2 3)
  let p3 : KuhnIdx := (g1, Equiv.swap 1 2)
  have h12 : p1 ≠ p2 := fun h => by
    have : (2 : Fin 4) = 3 := Equiv.congr_fun (congrArg Prod.snd h) 2; omega
  have h13 : p1 ≠ p3 := fun h => by
    have : (1 : Fin 4) = 2 := Equiv.congr_fun (congrArg Prod.snd h) 1; omega
  have h23 : p2 ≠ p3 := fun h => by
    have : (1 : Fin 4) = 2 := Equiv.congr_fun (congrArg Prod.snd h) 1; omega
  let T : Finset KuhnIdx := {p1, p2, p3}
  have hcard : T.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have hif : ∀ p : KuhnIdx,
      (if p.1 = g1 ∧ (p.2 = 1 ∨ p.2 = Equiv.swap 2 3 ∨ p.2 = Equiv.swap 1 2)
        then (1 : ℤ) else 0) = if p ∈ T then 1 else 0 := by
    rintro ⟨g, π⟩
    have hm : (g = g1 ∧ (π = 1 ∨ π = Equiv.swap 2 3 ∨ π = Equiv.swap 1 2)) ↔ (g, π) ∈ T := by
      simp only [T, Finset.mem_insert, Finset.mem_singleton, p1, p2, p3, Prod.mk.injEq]
      tauto
    by_cases h : (g, π) ∈ T
    · rw [if_pos h, if_pos (hm.mpr h)]
    · rw [if_neg h, if_neg (fun hc => h (hm.mp hc))]
  refine (Finset.sum_congr rfl fun p _ => hif p).trans ?_
  rw [← Finset.sum_filter]
  have hT : Finset.univ.filter (fun p : KuhnIdx => p ∈ T) = T :=
    Finset.ext fun p =>
      ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩⟩
  rw [hT, Finset.sum_const, hcard]; rfl

/-- Fixed-point-free involution lemma: `2 ∣ ∑ x, F x`. -/
lemma even_sum_of_fpf_involution {α : Type*} [Fintype α] [DecidableEq α]
    (F : α → ℤ) (τ : α → α) (hinv : ∀ x, τ (τ x) = x) (hne : ∀ x, τ x ≠ x)
    (hF : ∀ x, F (τ x) = F x) : 2 ∣ ∑ x : α, F x := by
  suffices ∀ (n : ℕ) (S : Finset α), S.card ≤ n → (∀ x ∈ S, τ x ∈ S) → 2 ∣ ∑ x ∈ S, F x from
    this (Fintype.card α) Finset.univ le_rfl fun _ _ => Finset.mem_univ _
  intro n
  induction n with
  | zero =>
    intro S hS _
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)]; simp
  | succ n ih =>
    intro S hS hclosed
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    let S' := (S.erase a).erase (τ a)
    have hta : τ a ∈ S.erase a := Finset.mem_erase.mpr ⟨hne a, hclosed a ha⟩
    have hcard : S'.card ≤ n := by
      have c1 : (S.erase a).card = S.card - 1 := Finset.card_erase_of_mem ha
      have c2 : S'.card = (S.erase a).card - 1 := Finset.card_erase_of_mem hta
      have hpos : 1 ≤ (S.erase a).card := Finset.card_pos.mpr ⟨τ a, hta⟩
      omega
    have hcl' : ∀ x ∈ S', τ x ∈ S' := by
      intro x hx
      have hx1 : x ≠ τ a := (Finset.mem_erase.mp hx).1
      have hx2 : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      have hxS : x ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
      refine Finset.mem_erase.mpr ⟨fun h => hx2 (by rw [← hinv x, h, hinv]),
        Finset.mem_erase.mpr ⟨fun h => hx1 (by rw [← hinv x, h]), hclosed x hxS⟩⟩
    have hsum : ∑ x ∈ S, F x = 2 * F a + ∑ x ∈ S', F x := by
      rw [← Finset.add_sum_erase S F ha, ← Finset.add_sum_erase (S.erase a) F hta, hF a]
      change F a + (F a + ∑ x ∈ S', F x) = _
      ring
    rw [hsum]
    exact dvd_add (dvd_mul_right 2 (F a)) (ih S' hcard hcl')

lemma kuhnMap_simplexFace (i : Fin 5) (π : Equiv.Perm (Fin 4)) (t : StdSimplex 3) :
    kuhnMap π (simplexFace i t) =
      fun k => ∑ m : Fin 4, if (π.symm k).1 < (i.succAbove m).1 then t.1 m else 0 := by
  funext k
  change ∑ m : Fin 5,
      (if (π.symm k).1 < m.1 then
        ∑ a : Fin 4, (if i.succAbove a = m then (1 : ℝ) else 0) * t.1 a
      else 0) =
    ∑ a : Fin 4, if (π.symm k).1 < (i.succAbove a).1 then t.1 a else 0
  have hstep : ∀ m : Fin 5,
      (if (π.symm k).1 < m.1 then
        ∑ a : Fin 4, (if i.succAbove a = m then (1 : ℝ) else 0) * t.1 a
      else 0) =
      ∑ a : Fin 4, if (π.symm k).1 < m.1 ∧ i.succAbove a = m then t.1 a else 0 := fun m => by
    by_cases h : (π.symm k).1 < m.1
    · simp only [h, ↓reduceIte, true_and]
      refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
    · simp [h]
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (i.succAbove a)]
  · simp
  · intro m _ hm; simp [Ne.symm hm]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma two_dvd_kuhn_face_zero (θ : SingularCochain X5 3) :
    2 ∣ ∑ p : KuhnIdx, θ ((kuhnSimplex p.1 p.2).comp (simplexFace 0)) := by
  have htwo_vec : ∀ v : Fin 4 → ZMod 2, v + v = 0 := fun v =>
    funext fun k => CharTwo.add_self_eq_zero (v k)
  refine even_sum_of_fpf_involution _ (fun p => (p.1 + colB (p.2 0), p.2))
    (fun ⟨g, π⟩ => Prod.ext (by rw [add_assoc, htwo_vec, add_zero]) rfl)
    (fun ⟨g, π⟩ h => by
      have hc : colB (π 0) = 0 := by
        have hf : g + colB (π 0) = g := congrArg Prod.fst h
        calc colB (π 0) = (g + g) + colB (π 0) := by rw [htwo_vec, zero_add]
          _ = g + (g + colB (π 0)) := by abel
          _ = g + g := by rw [hf]
          _ = 0 := htwo_vec g
      have hdiag : colB (π 0) (π 0) = 1 := by
        rcases (show π 0 = 0 ∨ π 0 = 1 ∨ π 0 = 2 ∨ π 0 = 3 by omega) with hr | hr | hr | hr <;>
          rw [hr] <;> rfl
      have h0 : colB (π 0) (π 0) = 0 := congrFun hc (π 0)
      exact one_ne_zero (hdiag.symm.trans h0))
    fun ⟨g, π⟩ => ?_
  congr 1; ext t
  dsimp only [ContinuousMap.comp_apply, kuhnSimplex, Function.comp_apply, kuhnLift,
    ContinuousMap.coe_mk]
  have ht1 : kuhnMap π (simplexFace 0 t) (π 0) = 1 := by
    rw [kuhnMap_simplexFace]
    simp only [Equiv.symm_apply_apply, Fin.val_zero, Fin.succAbove_zero, Fin.val_succ,
      Nat.zero_lt_succ, ↓reduceIte]
    exact t.2.2
  let z : RacgGroup := sheetLift g * racgGen (cuspB (π 0)) * (sheetLift (g + colB (π 0)))⁻¹
  have hinv_phi : ∀ u : RacgGroup,
      Multiplicative.toAdd (phiHom u⁻¹) = Multiplicative.toAdd (phiHom u) := fun u => by
    have hneg : ∀ w : Fin 12 → ZMod 2, -w = w := fun w =>
      funext fun j => CharTwo.neg_eq (w j)
    rw [map_inv, toAdd_inv, hneg]
  have hz : z ∈ phiHom.ker := by
    rw [MonoidHom.mem_ker]
    apply Multiplicative.toAdd.injective
    simp only [z, map_mul, toAdd_mul, hinv_phi, phiHom_sheetLift, toAdd_one]
    have hb : Multiplicative.toAdd (phiHom (racgGen (cuspB (π 0)))) = pad4 (colB (π 0)) := by
      simp [phiHom, facetColor_cuspB]
    rw [hb]
    ext j; by_cases hj : j.1 < 4
    · simp only [pad4, hj, ↓reduceDIte, Pi.add_apply, Pi.zero_apply]
      set a := g ⟨j.1, hj⟩
      set b := colB (π 0) ⟨j.1, hj⟩
      calc a + b + (a + b) = (a + b) + (a + b) := rfl
        _ = 0 := CharTwo.add_self_eq_zero _
    · simp [pad4, hj]
  exact (quotProj_eq_iff _ _).mpr ⟨⟨racgToOPlus z, ⟨z, hz, rfl⟩⟩, by
    change hypAct (racgToOPlus (sheetLift g * racgGen (cuspB (π 0)) *
        (sheetLift (g + colB (π 0)))⁻¹))
      (hypAct (racgToOPlus (sheetLift (g + colB (π 0)))) _) = _
    rw [map_mul, map_mul, map_inv, hypAct_mul, hypAct_inv_apply, hypAct_mul,
      racgToOPlus_gen, horoEmbed_cuspB_fix ht1]; rfl⟩

lemma two_dvd_kuhn_face_interior (θ : SingularCochain X5 3) (a : Fin 3) :
    2 ∣ ∑ p : KuhnIdx,
      θ ((kuhnSimplex p.1 p.2).comp (simplexFace ⟨a.1 + 1, by omega⟩)) := by
  let i : Fin 5 := ⟨a.1 + 1, by omega⟩
  let u : Fin 4 := ⟨a.1, by omega⟩
  let v : Fin 4 := ⟨a.1 + 1, by omega⟩
  have huv : u ≠ v := fun h => by have := congrArg Fin.val h; dsimp [u, v] at this; omega
  refine even_sum_of_fpf_involution _ (fun p => (p.1, p.2 * Equiv.swap u v))
    (fun ⟨g, π⟩ => Prod.ext rfl (by simp [mul_assoc]))
    (fun ⟨g, π⟩ h => by
      have h1 : Equiv.swap u v = 1 := mul_left_cancel (congrArg Prod.snd h)
      have : v = u := by simpa using Equiv.congr_fun h1 u
      exact huv this.symm)
    fun ⟨g, π⟩ => ?_
  have hface_eq : ∀ t : StdSimplex 3,
      kuhnMap (π * Equiv.swap u v) (simplexFace i t) = kuhnMap π (simplexFace i t) := by
    intro t
    rw [kuhnMap_simplexFace, kuhnMap_simplexFace]
    funext k; refine Finset.sum_congr rfl fun m _ => ?_
    have hne : (i.succAbove m).1 ≠ a.1 + 1 := fun h =>
      Fin.succAbove_ne i m (Fin.ext h)
    have hiff : (((π * Equiv.swap u v).symm k).1 < (i.succAbove m).1) ↔
        ((π.symm k).1 < (i.succAbove m).1) := by
      have hsymm : (π * Equiv.swap u v).symm k = Equiv.swap u v (π.symm k) := by
        simp [Equiv.Perm.mul_def]
      rw [hsymm]
      set r := π.symm k
      by_cases hru : r = u
      · rw [hru, Equiv.swap_apply_left]; dsimp [u, v]; omega
      · by_cases hrv : r = v
        · rw [hrv, Equiv.swap_apply_right]; dsimp [u, v]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne hru hrv]
    by_cases h : (π.symm k).1 < (i.succAbove m).1
    · rw [if_pos h, if_pos (hiff.mpr h)]
    · rw [if_neg h, if_neg (fun hc => h (hiff.mp hc))]
  congr 1; ext t
  change quotProj (hypAct (racgToOPlus (sheetLift g))
      (horoEmbed (kuhnMap (π * Equiv.swap u v) (simplexFace i t)))) =
    quotProj (hypAct (racgToOPlus (sheetLift g))
      (horoEmbed (kuhnMap π (simplexFace i t))))
  rw [hface_eq t]

lemma two_dvd_kuhn_face_four (θ : SingularCochain X5 3) :
    2 ∣ ∑ p : KuhnIdx, θ ((kuhnSimplex p.1 p.2).comp (simplexFace 4)) := by
  have htwo_vec : ∀ v : Fin 4 → ZMod 2, v + v = 0 := fun v =>
    funext fun k => CharTwo.add_self_eq_zero (v k)
  refine even_sum_of_fpf_involution _ (fun p => (p.1 + colA (p.2 3), p.2))
    (fun ⟨g, π⟩ => Prod.ext (by rw [add_assoc, htwo_vec, add_zero]) rfl)
    (fun ⟨g, π⟩ h => by
      have hc : colA (π 3) = 0 := by
        have hf : g + colA (π 3) = g := congrArg Prod.fst h
        calc colA (π 3) = (g + g) + colA (π 3) := by rw [htwo_vec, zero_add]
          _ = g + (g + colA (π 3)) := by abel
          _ = g + g := by rw [hf]
          _ = 0 := htwo_vec g
      have h0 : colA (π 3) (π 3) = 0 := congrFun hc (π 3)
      simp [colA] at h0)
    fun ⟨g, π⟩ => ?_
  have ht0 : ∀ t : StdSimplex 3, kuhnMap π (simplexFace 4 t) (π 3) = 0 := fun t => by
    rw [kuhnMap_simplexFace]
    refine Finset.sum_eq_zero fun m _ => if_neg ?_
    rw [Equiv.symm_apply_apply]
    have hm : ((4 : Fin 5).succAbove m).1 = m.1 := by fin_cases m <;> rfl
    rw [hm]; change ¬(3 < m.1); omega
  congr 1; apply ContinuousMap.ext; intro t
  change quotProj (hypAct (racgToOPlus (sheetLift (g + colA (π 3))))
      (horoEmbed (kuhnMap π (simplexFace 4 t)))) =
    quotProj (hypAct (racgToOPlus (sheetLift g))
      (horoEmbed (kuhnMap π (simplexFace 4 t))))
  rw [sheetLift_add_colA, map_mul, hypAct_mul, racgToOPlus_gen, horoEmbed_cuspA_fix (ht0 t)]

/-- Mod-2 cycle property of the 384-simplex fundamental class of the flat cusp 4-manifold. -/
lemma two_dvd_sum_coboundary_kuhn (θ : SingularCochain X5 3) :
    2 ∣ ∑ p : KuhnIdx, singularCoboundary X5 3 θ (kuhnSimplex p.1 p.2) := by
  simp only [singularCoboundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Finset.sum_comm]
  refine Finset.dvd_sum fun (i : Fin 5) _ => ?_
  simp_rw [← Finset.mul_sum]
  refine dvd_mul_of_dvd_right ?_ _
  fin_cases i
  · exact two_dvd_kuhn_face_zero θ
  · exact two_dvd_kuhn_face_interior θ 0
  · exact two_dvd_kuhn_face_interior θ 1
  · exact two_dvd_kuhn_face_interior θ 2
  · exact two_dvd_kuhn_face_four θ

lemma gammaClass_ne_zero : gammaClass ≠ 0 := by
  intro h0
  have hmem : (⟨cochainCup alphaCochain alphaCochain,
      cupSquare_mem_cocycles alphaCochain alphaCochain_mem_cocycles⟩ :
      singularCocycles X5 4) ∈
      (singularCoboundaries X5 4).comap (singularCocycles X5 4).subtype :=
    (QuotientAddGroup.eq_zero_iff _).mp h0
  rcases hmem with ⟨θ, hθ⟩
  have hev : 2 ∣ ∑ p : KuhnIdx, singularCoboundary X5 3 θ (kuhnSimplex p.1 p.2) :=
    two_dvd_sum_coboundary_kuhn θ
  have hθ_app : ∀ σ, singularCoboundary X5 3 θ σ =
      cochainCup alphaCochain alphaCochain σ := fun σ => congrFun hθ σ
  simp_rw [hθ_app] at hev
  rw [sum_cupSquare_kuhn] at hev
  omega

theorem main_proof :
    ∃ Γ : Subgroup OPlus51,
      IsFiniteVolumeHyperbolicLattice Γ ∧
      ∃ (α : SingularCohomology (HyperbolicQuotient Γ) 2)
        (γ : SingularCohomology (HyperbolicQuotient Γ) 4),
        IsOfFinAddOrder α ∧ IsCupProduct α α γ ∧ γ ≠ 0 :=
  ⟨gammaSubgroup, gammaSubgroup_isLattice, alphaClass, gammaClass,
    alphaClass_torsion, alphaClass_isCupProduct, gammaClass_ne_zero⟩

end MO251945Proof

theorem OMA.solution : type_of% @OMA.S_mo_251945.main :=
  MO251945Proof.main_proof
