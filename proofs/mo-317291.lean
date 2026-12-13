import OMAStatements.S_mo_317291
import Mathlib

namespace OMA.W236

open Filter Topology

section gen
variable {X : Type} [TopologicalSpace X] {A : X → Type} [∀ x, NonUnitalCStarAlgebra (A x)]

def Gam : NonUnitalStarSubalgebra ℂ (∀ x, A x) where
  carrier := {s | ∀ x, Tendsto (fun y => ‖s y‖) (𝓝[≠] x) (𝓝 0)}
  add_mem' := by
    intro s t hs ht x
    have h := (hs x).add (ht x)
    rw [add_zero] at h
    exact squeeze_zero (fun y => norm_nonneg _) (fun y => norm_add_le (s y) (t y)) h
  zero_mem' := by
    intro x
    simp only [Pi.zero_apply, norm_zero]
    exact tendsto_const_nhds
  mul_mem' := by
    intro s t hs ht x
    have h := (hs x).mul (ht x)
    rw [mul_zero] at h
    exact squeeze_zero (fun y => norm_nonneg _) (fun y => norm_mul_le (s y) (t y)) h
  smul_mem' := by
    intro c s hs x
    have h := (hs x).const_mul ‖c‖
    rw [mul_zero] at h
    refine h.congr (fun y => ?_)
    rw [Pi.smul_apply, norm_smul]
  star_mem' := by
    intro s hs x
    refine (hs x).congr (fun y => ?_)
    rw [Pi.star_apply, norm_star]

theorem mem_Gam (s : ∀ x, A x) :
    s ∈ (Gam : NonUnitalStarSubalgebra ℂ (∀ x, A x)) ↔
      ∀ x, Tendsto (fun y => ‖s y‖) (𝓝[≠] x) (𝓝 0) := Iff.rfl

theorem field_props [T1Space X] :
    (∀ x, Dense (Set.range fun s : (Gam : NonUnitalStarSubalgebra ℂ (∀ x, A x)) => s.1 x)) ∧
    (∀ s ∈ (Gam : NonUnitalStarSubalgebra ℂ (∀ x, A x)), UpperSemicontinuous fun x => ‖s x‖) ∧
    (∀ s : ∀ x, A x, (∀ x, ∀ ε > (0 : ℝ),
      ∃ t ∈ (Gam : NonUnitalStarSubalgebra ℂ (∀ x, A x)), ∀ᶠ y in 𝓝 x, ‖s y - t y‖ < ε) →
      s ∈ (Gam : NonUnitalStarSubalgebra ℂ (∀ x, A x))) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have hsurj : Function.Surjective
        (fun s : (Gam : NonUnitalStarSubalgebra ℂ (∀ x, A x)) => s.1 x) := by
      intro a
      refine ⟨⟨Function.update 0 x a, ?_⟩, ?_⟩
      · rw [mem_Gam]
        intro z
        have hev : ∀ᶠ y in 𝓝[≠] z, y ≠ x := by
          by_cases hz : z = x
          · subst hz; exact self_mem_nhdsWithin
          · exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hz)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with y hy
        rw [Function.update_of_ne hy]
        simp
      · simp
    exact hsurj.denseRange
  · intro s hs x c hc
    have hc0 : (0 : ℝ) < c := lt_of_le_of_lt (norm_nonneg _) hc
    have h1 : ∀ᶠ y in 𝓝[≠] x, ‖s y‖ < c := ((mem_Gam s).1 hs x).eventually (gt_mem_nhds hc0)
    rw [eventually_nhdsWithin_iff] at h1
    filter_upwards [h1] with y hy
    by_cases hyx : y = x
    · subst hyx; exact hc
    · exact hy hyx
  · intro s hs
    rw [mem_Gam]
    intro x
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨t, ht, hst⟩ := hs x (ε / 2) (by positivity)
    have h1 : ∀ᶠ y in 𝓝[≠] x, ‖t y‖ < ε / 2 :=
      ((mem_Gam t).1 ht x).eventually (gt_mem_nhds (by positivity))
    have h2 : ∀ᶠ y in 𝓝[≠] x, ‖s y - t y‖ < ε / 2 := mem_nhdsWithin_of_mem_nhds hst
    filter_upwards [h1, h2] with y hy1 hy2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have : ‖s y‖ ≤ ‖s y - t y‖ + ‖t y‖ := by
      have := norm_add_le (s y - t y) (t y)
      rwa [sub_add_cancel] at this
    linarith

end gen

abbrev Idx (x : ℝ) : Type := {b : Bool // b = true ∨ ¬ Irrational x}

noncomputable instance instFinIdx (x : ℝ) : Fintype (Idx x) := Fintype.ofFinite _

abbrev Fib (x : ℝ) : Type := Idx x → ℂ

theorem rank_irr (x : ℝ) (hx : Irrational x) : Module.rank ℂ (Fib x) = 1 := by
  rw [rank_fun']
  have : Fintype.card (Idx x) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨true, Or.inl rfl⟩, ?_⟩
    rintro ⟨b, hb | hb⟩
    · subst hb; rfl
    · exact absurd hx hb
  rw [this]; simp

theorem rank_rat (x : ℝ) (hx : ¬ Irrational x) : 1 < Module.rank ℂ (Fib x) := by
  rw [rank_fun']
  have : 1 < Fintype.card (Idx x) := by
    rw [Fintype.one_lt_card_iff]
    refine ⟨⟨true, Or.inl rfl⟩, ⟨false, Or.inr hx⟩, ?_⟩
    intro h
    have := congrArg Subtype.val h
    simp at this
  exact_mod_cast this

theorem not_open_irr : ¬ IsOpen {x : ℝ | Irrational x} := by
  intro h
  have hcl : IsClosed {x : ℝ | Irrational x}ᶜ := h.isClosed_compl
  have hd : Dense {x : ℝ | Irrational x}ᶜ := by
    refine Rat.denseRange_cast.mono ?_
    rintro _ ⟨q, rfl⟩
    simp
  have huniv := hcl.closure_eq ▸ hd.closure_eq
  have : Real.sqrt 2 ∈ {x : ℝ | Irrational x}ᶜ := by rw [huniv]; trivial
  exact this irrational_sqrt_two

end OMA.W236

open OMA.W236 in
theorem OMA.solution : type_of% @OMA.S_mo_317291.main := by
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, Fib, fun x => inferInstance,
    Gam, {x : ℝ | Irrational x}, ?_, dense_irrational, not_open_irr, ?_, ?_⟩
  · exact field_props
  · intro x hx; exact rank_irr x hx
  · intro x hx; exact rank_rat x hx
