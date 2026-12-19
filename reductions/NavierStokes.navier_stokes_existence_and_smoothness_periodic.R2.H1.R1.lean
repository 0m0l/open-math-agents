import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2
import Mathlib.Tactic

/-!
# Maximal smooth solutions: the blow-up alternative for periodic Navier–Stokes

This file reduces `OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2.H1`,
the blow-up alternative at unit viscosity on the torus `ℝ³ / ℤ³`: for smooth divergence-free
`1`-periodic data `u₀`, either a global smooth periodic solution exists, or there is a smooth
periodic solution on some `[0, T)` whose velocity is unbounded.

The three hypotheses are the classical ingredients of the maximal-solution argument.
"Solution on `[0, T)`" below means a smooth `1`-periodic solution `(v, p)` of the unforced
equations with `ν = 1` and `v(·, 0) = u₀`, in exactly the form used by the parent statement.

* `H1` (Leray's continuation criterion). For every velocity bound `M` there is a time `τ > 0`
  such that every solution on `[0, T)` with `‖v‖ ≤ M` there can be continued to a solution on
  `[0, T + τ)`. This follows from the `L^∞` local theory: data of size `M` launch a smooth
  solution on a time interval of length `≳ M⁻²`, which can be started at a time shortly
  before `T` and glued to the given one by uniqueness.
* `H2` (local existence). Every datum has a solution on some `[0, T)`, `T > 0`.
* `H3` (uniqueness). Two solutions with the same datum have the same velocity on their common
  time interval, and pressures that agree up to a function of time:
  `p₁(x, t) - p₁(0, t) = p₂(x, t) - p₂(0, t)`. (The equation determines `∇p` from `v`.)

What `main` proves unconditionally (the maximal-solution argument):
1. **Gluing** (`glue`). Let `S` be any nonempty set of positive times for each of which a
   solution on `[0, T)` exists, and `D = {t ≥ 0 | t < T for some T ∈ S}`. Choosing one
   solution for each `T ∈ S`, define `V(x, t)` as the velocity of the chosen solution for
   some `T ∈ S` with `t < T`, and `P(x, t)` as its pressure normalized by `P(0, t) = 0`.
   By `H3` the result does not depend on the choice, so near every point of `ℝ³ × D` the pair
   `(V, P)` coincides with a single smooth solution (up to subtracting the smooth function
   `p(0, t)`, which does not change `∇p`). Hence `(V, P)` is a smooth periodic solution on
   all of `ℝ³ × D`: smoothness and the equations are local, the time derivative being a
   one-sided derivative within `[0, ∞)`.
2. **Assembly** (`main`). Apply the gluing to the set `S` of all existence times (nonempty by
   `H2`). If `S` is unbounded, `D = [0, ∞)` and the glued pair is a global solution. Otherwise
   `D = [0, T*)` with `T* = sup S`. If the glued velocity were bounded by some `M`, `H1` would
   produce a solution on `[0, T* + τ)` with `τ > 0`, contradicting `T* = sup S`; so the glued
   solution on `[0, T*)` has unbounded velocity, which is the second alternative.
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H1_R1

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry
open Filter Topology
open scoped Laplacian

/-- A smooth `1`-periodic solution of the unforced Navier–Stokes equations with `ν = 1` and
initial datum `u₀` on `ℝ³ × D`; for `D = [0, T)` this is the conjunction of the parent
statement. -/
private def IsSol (u₀ : ℝ³ → ℝ³) (D : Set ℝ) (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ) : Prop :=
  (∀ x, ∀ t ∈ D, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      Δ (v · t) x - gradient (p · t) x) ∧
    (∀ x, ∀ t ∈ D, ∇⬝ (v · t) x = 0) ∧
    (∀ x, v x 0 = u₀ x) ∧
    ContDiffOn ℝ ∞ (↿v) (univ ×ˢ D) ∧
    ContDiffOn ℝ ∞ (↿p) (univ ×ˢ D) ∧
    (∀ t ∈ D, IsOnePeriodic (v · t)) ∧
    (∀ t ∈ D, IsOnePeriodic (p · t))

/-- Leray's continuation criterion at unit viscosity: a velocity bound `M` on `[0, T)` allows
continuation of the solution by a time `τ > 0` that depends only on `M`. -/
def H1 : Prop :=
  ∀ M : ℝ, ∃ τ > (0 : ℝ), ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
    ∀ T > (0 : ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧
        (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧
        ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) →
      (∀ x, ∀ t ∈ Ico 0 T, ‖v x t‖ ≤ M) →
      ∃ (w : ℝ³ → ℝ → ℝ³) (q : ℝ³ → ℝ → ℝ),
        (∀ x, ∀ t ∈ Ico 0 (T + τ), derivWithin (w x ·) (Ici 0) t + fderiv ℝ (w · t) x (w x t) =
            Δ (w · t) x - gradient (q · t) x) ∧
          (∀ x, ∀ t ∈ Ico 0 (T + τ), ∇⬝ (w · t) x = 0) ∧
          (∀ x, w x 0 = u₀ x) ∧
          ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ico 0 (T + τ)) ∧
          ContDiffOn ℝ ∞ (↿q) (univ ×ˢ Ico 0 (T + τ)) ∧
          (∀ t ∈ Ico 0 (T + τ), IsOnePeriodic (w · t)) ∧
          (∀ t ∈ Ico 0 (T + τ), IsOnePeriodic (q · t))

/-- Local existence of smooth periodic solutions at unit viscosity. -/
def H2 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
    ∃ T > (0 : ℝ), ∃ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      (∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧
        (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧
        ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))

/-- Uniqueness of smooth periodic solutions: equal velocities on the common time interval, and
pressures equal up to a function of time. -/
def H3 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
    ∀ (T₁ T₂ : ℝ) (v₁ v₂ : ℝ³ → ℝ → ℝ³) (p₁ p₂ : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T₁, derivWithin (v₁ x ·) (Ici 0) t + fderiv ℝ (v₁ · t) x (v₁ x t) =
          Δ (v₁ · t) x - gradient (p₁ · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T₁, ∇⬝ (v₁ · t) x = 0) ∧
        (∀ x, v₁ x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v₁) (univ ×ˢ Ico 0 T₁) ∧
        ContDiffOn ℝ ∞ (↿p₁) (univ ×ˢ Ico 0 T₁) ∧
        (∀ t ∈ Ico 0 T₁, IsOnePeriodic (v₁ · t)) ∧
        (∀ t ∈ Ico 0 T₁, IsOnePeriodic (p₁ · t))) →
      ((∀ x, ∀ t ∈ Ico 0 T₂, derivWithin (v₂ x ·) (Ici 0) t + fderiv ℝ (v₂ · t) x (v₂ x t) =
          Δ (v₂ · t) x - gradient (p₂ · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T₂, ∇⬝ (v₂ · t) x = 0) ∧
        (∀ x, v₂ x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v₂) (univ ×ˢ Ico 0 T₂) ∧
        ContDiffOn ℝ ∞ (↿p₂) (univ ×ˢ Ico 0 T₂) ∧
        (∀ t ∈ Ico 0 T₂, IsOnePeriodic (v₂ · t)) ∧
        (∀ t ∈ Ico 0 T₂, IsOnePeriodic (p₂ · t))) →
      ∀ x, ∀ t, 0 ≤ t → t < T₁ → t < T₂ →
        v₁ x t = v₂ x t ∧ p₁ x t - p₁ 0 t = p₂ x t - p₂ 0 t

/-- Subtracting a constant does not change the gradient. -/
theorem gradient_sub_const (f : ℝ³ → ℝ) (c : ℝ) (x : ℝ³) :
    gradient (fun y => f y - c) x = gradient f x := by
  simp only [gradient, fderiv_sub_const]

/-- Gluing: solutions on `[0, T)` for all `T` in a nonempty set `S` of positive times combine,
by uniqueness, into one smooth periodic solution on `ℝ³ × {t ≥ 0 | ∃ T ∈ S, t < T}`. -/
theorem glue (h3 : H3) {u₀ : ℝ³ → ℝ³} (hu₀ : InitialVelocityConditionPeriodic u₀)
    (S : Set ℝ) (hpos : ∀ T ∈ S, 0 < T) (hne : S.Nonempty)
    (hS : ∀ T ∈ S, ∃ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ), IsSol u₀ (Ico 0 T) v p) :
    ∃ (V : ℝ³ → ℝ → ℝ³) (P : ℝ³ → ℝ → ℝ), IsSol u₀ {t | 0 ≤ t ∧ ∃ T ∈ S, t < T} V P := by
  set D : Set ℝ := {t | 0 ≤ t ∧ ∃ T ∈ S, t < T} with hD
  have hsol0 : ∀ T : ℝ, ∃ vp : (ℝ³ → ℝ → ℝ³) × (ℝ³ → ℝ → ℝ),
      T ∉ S ∨ IsSol u₀ (Ico 0 T) vp.1 vp.2 := by
    intro T
    by_cases hT : T ∈ S
    · obtain ⟨v, p, h⟩ := hS T hT
      exact ⟨(v, p), Or.inr h⟩
    · exact ⟨(0, 0), Or.inl hT⟩
  choose sol hsol' using hsol0
  have hsol : ∀ T ∈ S, IsSol u₀ (Ico 0 T) (sol T).1 (sol T).2 :=
    fun T hT => (hsol' T).resolve_left (not_not.mpr hT)
  have hTof0 : ∀ t : ℝ, ∃ T : ℝ, t ∉ D ∨ (T ∈ S ∧ t < T) := by
    intro t
    by_cases ht : t ∈ D
    · obtain ⟨T, hT, htT⟩ := ht.2
      exact ⟨T, Or.inr ⟨hT, htT⟩⟩
    · exact ⟨0, Or.inl ht⟩
  choose Tof hTof' using hTof0
  have hTof : ∀ t ∈ D, Tof t ∈ S ∧ t < Tof t :=
    fun t ht => (hTof' t).resolve_left (not_not.mpr ht)
  let V : ℝ³ → ℝ → ℝ³ := fun x t => (sol (Tof t)).1 x t
  let P : ℝ³ → ℝ → ℝ := fun x t => (sol (Tof t)).2 x t - (sol (Tof t)).2 0 t
  -- the glued pair agrees with every chosen solution on its time interval
  have agree : ∀ T ∈ S, ∀ t, 0 ≤ t → t < T → ∀ x,
      V x t = (sol T).1 x t ∧ P x t = (sol T).2 x t - (sol T).2 0 t := by
    intro T hT t ht0 htT x
    have htD : t ∈ D := ⟨ht0, T, hT, htT⟩
    obtain ⟨hS', htS'⟩ := hTof t htD
    exact h3 u₀ hu₀ (Tof t) T (sol (Tof t)).1 (sol T).1 (sol (Tof t)).2 (sol T).2
      (hsol _ hS') (hsol _ hT) x t ht0 htS' htT
  -- the comparison solution at a time of `D`
  have slice : ∀ t ∈ D, (V · t) = ((sol (Tof t)).1 · t) ∧
      (P · t) = (fun y => (sol (Tof t)).2 y t - (sol (Tof t)).2 0 t) := by
    intro t _
    exact ⟨rfl, rfl⟩
  have hD0 : (0 : ℝ) ∈ D := by
    obtain ⟨T, hT⟩ := hne
    exact ⟨le_rfl, T, hT, hpos T hT⟩
  -- neighbourhoods of a point of `ℝ³ × D` inside the interval of a chosen solution
  have nhds_mem : ∀ t ∈ D, ∀ x : ℝ³, ∀ T ∈ S, t < T →
      {q : ℝ³ × ℝ | q.2 ∈ Ico 0 T} ∈ 𝓝[univ ×ˢ D] (x, t) := by
    intro t _ x T _ htT
    refine mem_nhdsWithin.mpr ⟨univ ×ˢ Iio T, isOpen_univ.prod isOpen_Iio, ⟨trivial, htT⟩, ?_⟩
    rintro ⟨y, s⟩ ⟨⟨_, hs⟩, _, hsD⟩
    exact ⟨hsD.1, hs⟩
  refine ⟨V, P, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the equation
    intro x t ht
    obtain ⟨hTS, htT⟩ := hTof t ht
    have hs := hsol _ hTS
    have hder : derivWithin (V x ·) (Ici 0) t = derivWithin ((sol (Tof t)).1 x ·) (Ici 0) t := by
      refine Filter.EventuallyEq.derivWithin_eq ?_ ?_
      · have hmem : Iio (Tof t) ∈ 𝓝[Ici 0] t := nhdsWithin_le_nhds (Iio_mem_nhds htT)
        filter_upwards [hmem, self_mem_nhdsWithin] with s hs1 hs2
        exact (agree _ hTS s hs2 hs1 x).1
      · rfl
    rw [hder, (slice t ht).1, (slice t ht).2, gradient_sub_const]
    exact hs.1 x t ⟨ht.1, htT⟩
  · intro x t ht
    obtain ⟨hTS, htT⟩ := hTof t ht
    rw [(slice t ht).1]
    exact (hsol _ hTS).2.1 x t ⟨ht.1, htT⟩
  · intro x
    obtain ⟨hTS, _⟩ := hTof 0 hD0
    exact (hsol _ hTS).2.2.1 x
  · rintro ⟨x, t⟩ ⟨_, ht⟩
    obtain ⟨hTS, htT⟩ := hTof t ht
    have hc : ContDiffWithinAt ℝ ∞ (↿(sol (Tof t)).1) (univ ×ˢ Ico 0 (Tof t)) (x, t) :=
      (hsol _ hTS).2.2.2.1 (x, t) ⟨trivial, ht.1, htT⟩
    have hc' : ContDiffWithinAt ℝ ∞ (↿(sol (Tof t)).1) (univ ×ˢ D) (x, t) := by
      refine hc.mono_of_mem_nhdsWithin ?_
      filter_upwards [nhds_mem t ht x _ hTS htT] with q hq
      exact ⟨trivial, hq⟩
    refine hc'.congr_of_eventuallyEq ?_ rfl
    filter_upwards [nhds_mem t ht x _ hTS htT] with q hq
    exact (agree _ hTS q.2 hq.1 hq.2 q.1).1
  · rintro ⟨x, t⟩ ⟨_, ht⟩
    obtain ⟨hTS, htT⟩ := hTof t ht
    set p := (sol (Tof t)).2 with hp
    have hpc : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 (Tof t)) := (hsol _ hTS).2.2.2.2.1
    have hp0 : ContDiffOn ℝ ∞ (fun q : ℝ³ × ℝ => p 0 q.2) (univ ×ˢ Ico 0 (Tof t)) := by
      have hmap : MapsTo (fun q : ℝ³ × ℝ => ((0 : ℝ³), q.2)) (univ ×ˢ Ico 0 (Tof t))
          (univ ×ˢ Ico 0 (Tof t)) := fun q hq => ⟨trivial, hq.2⟩
      exact hpc.comp (contDiff_const.prodMk contDiff_snd).contDiffOn hmap
    have hc : ContDiffWithinAt ℝ ∞ (fun q : ℝ³ × ℝ => p q.1 q.2 - p 0 q.2)
        (univ ×ˢ Ico 0 (Tof t)) (x, t) :=
      (hpc.sub hp0) (x, t) ⟨trivial, ht.1, htT⟩
    have hc' : ContDiffWithinAt ℝ ∞ (fun q : ℝ³ × ℝ => p q.1 q.2 - p 0 q.2)
        (univ ×ˢ D) (x, t) := by
      refine hc.mono_of_mem_nhdsWithin ?_
      filter_upwards [nhds_mem t ht x _ hTS htT] with q hq
      exact ⟨trivial, hq⟩
    refine hc'.congr_of_eventuallyEq ?_ rfl
    filter_upwards [nhds_mem t ht x _ hTS htT] with q hq
    exact (agree _ hTS q.2 hq.1 hq.2 q.1).2
  · intro t ht
    obtain ⟨hTS, htT⟩ := hTof t ht
    rw [(slice t ht).1]
    exact (hsol _ hTS).2.2.2.2.2.1 t ⟨ht.1, htT⟩
  · intro t ht y i
    obtain ⟨hTS, htT⟩ := hTof t ht
    have hper : (sol (Tof t)).2 (y + EuclideanSpace.single i 1) t = (sol (Tof t)).2 y t :=
      (hsol _ hTS).2.2.2.2.2.2 t ⟨ht.1, htT⟩ y i
    show (sol (Tof t)).2 (y + EuclideanSpace.single i 1) t - (sol (Tof t)).2 0 t =
      (sol (Tof t)).2 y t - (sol (Tof t)).2 0 t
    rw [hper]

theorem main : H1 → H2 → H3 →
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2.H1 := by
  intro h1 h2 h3 u₀ hu₀
  set S : Set ℝ := {T | 0 < T ∧ ∃ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ), IsSol u₀ (Ico 0 T) v p}
    with hSdef
  have hpos : ∀ T ∈ S, 0 < T := fun T hT => hT.1
  have hSsol : ∀ T ∈ S, ∃ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ), IsSol u₀ (Ico 0 T) v p :=
    fun T hT => hT.2
  obtain ⟨T₀, hT₀, v₀, p₀, hv₀⟩ := h2 u₀ hu₀
  have hT₀S : T₀ ∈ S := ⟨hT₀, v₀, p₀, hv₀⟩
  have hne : S.Nonempty := ⟨T₀, hT₀S⟩
  obtain ⟨V, P, hVP⟩ := glue h3 hu₀ S hpos hne hSsol
  by_cases hb : BddAbove S
  · -- finite maximal time `T* = sup S`
    right
    set Ts := sSup S with hTs
    have hD : {t | 0 ≤ t ∧ ∃ T ∈ S, t < T} = Ico 0 Ts := by
      ext t
      simp only [mem_ofPred_eq, mem_Ico]
      rw [lt_csSup_iff hb hne]
    rw [hD] at hVP
    have hTs0 : 0 < Ts := lt_of_lt_of_le hT₀ (le_csSup hb hT₀S)
    refine ⟨Ts, hTs0, V, P, hVP, ?_⟩
    by_contra hbd
    push Not at hbd
    obtain ⟨M, hM⟩ := hbd
    obtain ⟨τ, hτ, hext⟩ := h1 M
    obtain ⟨w, q, hwq⟩ := hext u₀ hu₀ Ts hTs0 V P hVP hM
    have hmem : Ts + τ ∈ S := ⟨by linarith, w, q, hwq⟩
    have := le_csSup hb hmem
    linarith
  · -- unbounded existence times: a global solution
    left
    have hD : {t | 0 ≤ t ∧ ∃ T ∈ S, t < T} = Ici 0 := by
      ext t
      simp only [mem_ofPred_eq, mem_Ici]
      constructor
      · exact fun h => h.1
      · intro ht
        refine ⟨ht, ?_⟩
        rw [not_bddAbove_iff] at hb
        obtain ⟨T, hT, htT⟩ := hb t
        exact ⟨T, hT, htT⟩
    rw [hD] at hVP
    obtain ⟨hns, hdiv, hinit, hvs, hps, hvper, hpper⟩ := hVP
    refine ⟨V, P,
      { navier_stokes := ?_
        div_free := fun x t ht => hdiv x t ht
        initial_condition := hinit
        velocity_smooth := hvs
        pressure_smooth := hps
        isOnePeriodic_velocity := fun t ht => hvper t ht
        isOnePeriodic_pressure := fun t ht => hpper t ht }⟩
    intro x t ht
    rw [hns x t ht]
    simp

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H1_R1
