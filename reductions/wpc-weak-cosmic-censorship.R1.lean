import OMAStatements.S_wpc_weak_cosmic_censorship
import Mathlib

/-!
# Affine length from scalar energy on null boundaries

The outgoing test is an unbounded height with controlled energy on finite
segments. For an incoming boundary a single continuous scalar separates the
initial section from a positive level. Its zero set on that boundary lies
on the fixed outgoing boundary. A small derivative energy forces a long
affine interval after the crossing, even when the crossing times differ.

The incoming estimate is local in the initial data at each integer scale.
The residual filter assembles these estimates before the development and
the outgoing domain are chosen. No completeness assumption on the topology
of initial data is needed for this implication.
-/

namespace OMA.R_wpc_weak_cosmic_censorship_R1

open OMA.S_wpc_weak_cosmic_censorship
open Set Filter MeasureTheory

/-- Existence of a maximal development for asymptotically flat data. -/
def H1 : Prop :=
  ∀ (M : SmoothManifold3) (d : VacuumInitialData M), IsAsymptoticallyFlat d →
    ∃ D : GloballyHyperbolicVacuumDev d, IsMaximalGHD D

/-- Generic outgoing escape with at most linear growth of the integrated
squared speed of one continuous height on the outgoing boundary. -/
def H2 : Prop :=
  ∀ M : SmoothManifold3,
    let AF := {d : VacuumInitialData M | IsAsymptoticallyFlat d}
    ∀ᶠ d : AF in residual AF, ∀ D : GloballyHyperbolicVacuumDev d.1, IsMaximalGHD D →
      ∃ B₀ : InitialDomain M,
        let S := outgoingBoundary D B₀
        IsGeneratedBoundary D B₀ true S ∧
        ∃ (u : D.spacetime.carrier → ℝ) (C : ℝ), ContinuousOn u S ∧ 0 ≤ C ∧
          ∀ p I γ, IsNullGenerator D B₀ true S p I γ →
            (∀ R : ℝ, ∃ t ∈ I, R < u (γ t)) ∧
            ∀ t ∈ I, ∃ v : ℝ → ℝ,
              (∀ x ∈ Ioo 0 t, HasDerivAt (u ∘ γ) (v x) x) ∧
              IntervalIntegrable v volume 0 t ∧
              IntervalIntegrable (fun x => v x ^ 2) volume 0 t ∧
              (∫ x in (0 : ℝ)..t, v x ^ 2) ≤ C * (1 + t)

/-- In every open patch of data, find a smaller open patch supporting a
separator of small energy at the prescribed scale. One domain and one
separator must work simultaneously for the whole incoming family. -/
def H3 : Prop :=
  ∀ M : SmoothManifold3,
    let AF := {d : VacuumInitialData M | IsAsymptoticallyFlat d}
    ∀ (n : ℕ) (U : Set AF), IsOpen U → U.Nonempty →
      ∃ V : Set AF, V ⊆ U ∧ IsOpen V ∧ V.Nonempty ∧
        ∀ d ∈ V, ∀ D : GloballyHyperbolicVacuumDev d.1, IsMaximalGHD D →
          ∀ B₀ : InitialDomain M,
            let S := outgoingBoundary D B₀
            IsGeneratedBoundary D B₀ true S →
            (∀ p I γ, IsNullGenerator D B₀ true S p I γ → ¬ BddAbove I) →
            ∃ B : InitialDomain M, closure B₀.region ⊆ B.region ∧
              let T := incomingBoundary D B
              IsGeneratedBoundary D B false T ∧
              ∃ f : D.spacetime.carrier → ℝ, ContinuousOn f T ∧
                (∀ q ∈ T, f q = 0 → q ∈ S) ∧
                ∀ p I γ, IsNullGenerator D B false T p I γ →
                  f (γ 0) ≤ 0 ∧ ∃ s ∈ I, 1 ≤ f (γ s) ∧ ∃ v : ℝ → ℝ,
                    (∀ x ∈ Ioo 0 s, HasDerivAt (f ∘ γ) (v x) x) ∧
                    IntervalIntegrable v volume 0 s ∧
                    IntervalIntegrable (fun x => v x ^ 2) volume 0 s ∧
                    (n : ℝ) * (∫ x in (0 : ℝ)..s, v x ^ 2) ≤ 1

/-- Integrate the square completion (λv - 1)² ≥ 0. Keeping the parameter
free gives both the escape bound and the sharp unit transition estimate. -/
lemma energy_bound {a b : ℝ} (hab : a ≤ b) {g v : ℝ → ℝ}
    (hc : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt g (v x) x)
    (hi : IntervalIntegrable v volume a b)
    (he : IntervalIntegrable (fun x => v x ^ 2) volume a b) (k : ℝ) :
    2 * k * (g b - g a) ≤ k ^ 2 * (∫ x in a..b, v x ^ 2) + (b - a) := by
  have h := intervalIntegral.integral_mono_on hab (hi.const_mul (2 * k))
    ((he.const_mul (k ^ 2)).add (intervalIntegrable_const (c := (1 : ℝ))))
    (fun x _ => by
      change 2 * k * v x ≤ k ^ 2 * v x ^ 2 + 1
      nlinarith [sq_nonneg (k * v x - 1)])
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd hi,
    intervalIntegral.integral_add (he.const_mul (k ^ 2)) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    smul_eq_mul, mul_one] at h
  exact h

/-- Locate a zero and pay for the transition from zero to level one using
only the energy of the remaining segment. -/
lemma crossing {s n : ℝ} (hs : 0 ≤ s) (hn : 0 ≤ n) {g v : ℝ → ℝ}
    (hc : ContinuousOn g (Icc 0 s)) (h0 : g 0 ≤ 0) (h1 : 1 ≤ g s)
    (hd : ∀ x ∈ Ioo 0 s, HasDerivAt g (v x) x)
    (hi : IntervalIntegrable v volume 0 s)
    (he : IntervalIntegrable (fun x => v x ^ 2) volume 0 s)
    (hb : n * (∫ x in (0 : ℝ)..s, v x ^ 2) ≤ 1) :
    ∃ t ∈ Icc 0 s, g t = 0 ∧ t + n ≤ s := by
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc hs hc
    (show (0 : ℝ) ∈ Icc (g 0) (g s) from ⟨h0, by linarith⟩)
  refine ⟨t, ht, hz, ?_⟩
  have hsub : uIcc t s ⊆ uIcc 0 s := by
    rw [uIcc_of_le ht.2, uIcc_of_le hs]
    exact Icc_subset_Icc ht.1 le_rfl
  have h := energy_bound ht.2 (hc.mono (Icc_subset_Icc ht.1 le_rfl))
    (fun x hx => hd x ⟨ht.1.trans_lt hx.1, hx.2⟩)
    (hi.mono_set hsub) (he.mono_set hsub) n
  have hm := intervalIntegral.integral_mono_interval ht.1 ht.2 le_rfl
    (Eventually.of_forall fun x => sq_nonneg (v x)) he
  have hcost := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hm hn).trans hb) hn
  rw [hz, sub_zero] at h
  nlinarith [mul_le_mul_of_nonneg_left h1 hn]

/-- Countably many local refinements give simultaneous estimates on a
residual set, without choosing a common open patch. -/
lemma generic_scales {X : Type} [TopologicalSpace X] {P : ℕ → X → Prop}
    (h : ∀ (n : ℕ) (U : Set X), IsOpen U → U.Nonempty →
      ∃ V : Set X, V ⊆ U ∧ IsOpen V ∧ V.Nonempty ∧ ∀ d ∈ V, P n d) :
    ∀ᶠ d in residual X, ∀ n, P n d := by
  apply eventually_countable_forall.mpr
  intro n
  have hd : Dense (interior {d | P n d}) := by
    apply dense_iff_inter_open.mpr
    intro U hu hne
    obtain ⟨V, hsub, hv, ⟨x, hx⟩, hp⟩ := h n U hu hne
    exact ⟨x, hsub hx, interior_maximal (fun y hy => hp y hy) hv hx⟩
  exact mem_of_superset (residual_of_dense_open isOpen_interior hd) interior_subset

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wpc_weak_cosmic_censorship.main := by
  intro hdev hout hin M
  have hscales := generic_scales (hin M)
  filter_upwards [hout M, hscales] with d ho hall
  obtain ⟨D, hm⟩ := hdev M d.1 d.2
  obtain ⟨B₀, hgen, u, C, hu, hC, hesc⟩ := ho D hm
  have hlong : ∀ p I γ, IsNullGenerator D B₀ true (outgoingBoundary D B₀) p I γ →
      ¬ BddAbove I := by
    intro p I γ hr hbd
    obtain ⟨L, hL⟩ := hbd
    obtain ⟨hes, hvel⟩ := hesc p I γ hr
    obtain ⟨t, ht, hlarge⟩ := hes (u (γ 0) + (C * (1 + L) + L) / 2)
    obtain ⟨v, hd, hi, he, hb⟩ := hvel t ht
    obtain ⟨hzero, hpos, hconn, _, hmap, hcont, _⟩ := hr.2.2.1
    have hseg := (hu.comp hcont hmap).mono (hconn.out hzero ht)
    have h := energy_bound (show 0 ≤ t from hpos ht) hseg hd hi he 1
    simp only [Function.comp_apply, one_pow, one_mul, mul_one, sub_zero] at h
    have htl : t ≤ L := hL ht
    nlinarith [mul_le_mul_of_nonneg_left htl hC]
  refine ⟨D, hm, B₀, hgen, hlong, ?_⟩
  intro A hA
  obtain ⟨n, hn⟩ := exists_nat_gt A
  obtain ⟨B, hsub, hcover, f, hf, hz, hsep⟩ := hall n D hm B₀ hgen hlong
  refine ⟨B, hsub, hcover, ?_⟩
  intro p I γ hr
  obtain ⟨hstart, s, hs, hend, v, hd, hi, he, hb⟩ := hsep p I γ hr
  obtain ⟨hzero, hpos, hconn, _, hmap, hcont, _⟩ := hr.2.2.1
  have hseg := (hf.comp hcont hmap).mono (hconn.out hzero hs)
  obtain ⟨t, ht, heq, hlen⟩ := crossing (show 0 ≤ s from hpos hs)
    (hA.trans hn).le hseg hstart hend hd hi he hb
  have hmem := hconn.out hzero hs ht
  exact ⟨t, hmem, hz _ (hmap hmem) heq, hconn.out hmem hs ⟨by linarith, by linarith⟩⟩

end OMA.R_wpc_weak_cosmic_censorship_R1
