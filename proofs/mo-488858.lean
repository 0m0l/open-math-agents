import OMAStatements.S_mo_488858

/-!
Proof for MathOverflow 488858. The witness is the one-point compactification
`X = OnePoint D` of the uncountable discrete space `D = ℕ ⊕ ℕ ⊕ R`, where `R` is a copy of `ℝ`
with the discrete topology. Every point of `D` is isolated in `X`, and an open set containing
`∞` misses only finitely many points of `D`.

* WLLPO: a point in both sign closures is not isolated, so it is `∞`, and `f ∞ = 0`.
  Continuity at `∞` makes `{|f| ≥ 1/(n+1)}` finite, so the cozero set is countable. If `∞` were
  in the interior of the closure of the cozero set, then all but finitely many points of `D`
  would be in the cozero set (isolated points of a closure lie in the set), contradicting
  uncountability of `D`.
* not LLPO: on the whole space take `f = 1/(n+1)` on the first copy of `ℕ`, `-1/(n+1)` on the
  second copy, and `0` elsewhere; `∞` lies in the closure of both sign sets.
-/

open Topology Filter OnePoint

namespace MO488858

/-- A copy of `ℝ` with the discrete topology. -/
def R : Type := ℝ

instance instTopR : TopologicalSpace R := ⊥

instance instDiscR : DiscreteTopology R := ⟨rfl⟩

/-- The uncountable discrete space. -/
abbrev D : Type := ℕ ⊕ (ℕ ⊕ R)

/-- Its one-point compactification. -/
abbrev X : Type := OnePoint D

theorem not_countable_D : ¬ (Set.univ : Set D).Countable := by
  intro h
  have h1 : Countable D := Set.countable_univ_iff.mp h
  have h2 : Countable R :=
    ((Sum.inr_injective (α := ℕ) (β := ℕ ⊕ R)).comp
      (Sum.inr_injective (α := ℕ) (β := R))).countable
  exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr (h2 : Countable ℝ))

/-- An open set of `U` containing `∞` misses only finitely many points of `D`. -/
theorem finite_of_nhds_infty {U : Set X} (hU : IsOpen U) (hinf : (∞ : X) ∈ U) {W : Set U}
    (hW : IsOpen W) (hWinf : (⟨∞, hinf⟩ : U) ∈ W) :
    {x : D | ∀ h : (x : X) ∈ U, (⟨x, h⟩ : U) ∉ W}.Finite := by
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.mp hW
  have hUO : IsOpen (U ∩ O) := hU.inter hO
  have hmem : (∞ : X) ∈ U ∩ O := ⟨hinf, hWinf⟩
  have h2 := ((OnePoint.isOpen_iff_of_mem hmem).mp hUO).2
  have hfin : ((OnePoint.some : D → X) ⁻¹' (U ∩ O))ᶜ.Finite := isCompact_iff_finite.mp h2
  refine hfin.subset ?_
  intro x hx hxUO
  exact hx hxUO.1 hxUO.2

/-- Points of `D` are isolated in `U`. -/
theorem isOpen_singleton_coe {U : Set X} (x : D) (h : (x : X) ∈ U) :
    IsOpen ({⟨x, h⟩} : Set U) := by
  have h1 : IsOpen ({(x : X)} : Set X) := by
    rw [OnePoint.isOpen_iff_of_notMem (by simp)]
    exact isOpen_discrete _
  have h2 := h1.preimage (continuous_subtype_val : Continuous (Subtype.val : U → X))
  convert h2 using 1
  ext ⟨y, hy⟩
  simp [Subtype.ext_iff]

theorem mem_of_mem_closure {U : Set X} (x : D) (h : (x : X) ∈ U) {S : Set U}
    (hS : (⟨x, h⟩ : U) ∈ closure S) : (⟨x, h⟩ : U) ∈ S := by
  obtain ⟨y, hy1, hy2⟩ :=
    mem_closure_iff.mp hS _ (isOpen_singleton_coe x h) (Set.mem_singleton _)
  rw [Set.mem_singleton_iff] at hy1
  rw [hy1] at hy2
  exact hy2

theorem infty_mem_closure {U : Set X} (hU : IsOpen U) (hinf : (∞ : X) ∈ U) {S : Set U}
    (φ : ℕ → D) (hφ : Function.Injective φ)
    (hS : ∀ n, ∃ h : (φ n : X) ∈ U, (⟨φ n, h⟩ : U) ∈ S) :
    (⟨∞, hinf⟩ : U) ∈ closure S := by
  rw [mem_closure_iff]
  intro W hW hpW
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hfin := finite_of_nhds_infty hU hinf hW hpW
  apply Set.infinite_range_of_injective hφ
  refine hfin.subset ?_
  rintro _ ⟨n, rfl⟩ h hmem
  obtain ⟨h', hS'⟩ := hS n
  have hin : (⟨φ n, h⟩ : U) ∈ W ∩ S := ⟨hmem, hS'⟩
  rw [hne] at hin
  exact hin

theorem wllpo : OMA.S_mo_488858.WLLPO X := by
  intro U hU f
  ext p
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨hneg, hpos⟩ hint
  obtain ⟨q, hq⟩ := p
  induction q using OnePoint.rec with
  | infty =>
    have hle : f ⟨∞, hq⟩ ≤ 0 :=
      closure_lt_subset_le f.continuous continuous_const hneg
    have hge : 0 ≤ f ⟨∞, hq⟩ :=
      closure_lt_subset_le continuous_const f.continuous hpos
    have h0 : f ⟨∞, hq⟩ = 0 := le_antisymm hle hge
    let Wn : ℕ → Set U := fun n => {y : U | |f y| < 1 / ((n : ℝ) + 1)}
    have hWo : ∀ n, IsOpen (Wn n) := fun n =>
      isOpen_lt (continuous_abs.comp f.continuous) continuous_const
    have hWm : ∀ n, (⟨∞, hq⟩ : U) ∈ Wn n := by
      intro n
      show |f ⟨∞, hq⟩| < 1 / ((n : ℝ) + 1)
      rw [h0, abs_zero]
      positivity
    have hF : ∀ n, {x : D | ∀ h : (x : X) ∈ U, (⟨x, h⟩ : U) ∉ Wn n}.Finite := fun n =>
      finite_of_nhds_infty hU hq (hWo n) (hWm n)
    have hG := finite_of_nhds_infty hU hq isOpen_interior hint
    apply not_countable_D
    refine Set.Countable.mono ?_ (hG.countable.union
      (Set.countable_iUnion fun n => (hF n).countable))
    intro x _
    by_cases hx : ∀ h : (x : X) ∈ U,
        (⟨x, h⟩ : U) ∉ interior (closure {x : U | f x ≠ 0})
    · exact Or.inl hx
    · right
      simp only [not_forall, not_not] at hx
      obtain ⟨h, hxi⟩ := hx
      have hne : f ⟨x, h⟩ ≠ 0 := mem_of_mem_closure x h (interior_subset hxi)
      have hpos' : 0 < |f ⟨x, h⟩| := abs_pos.mpr hne
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos'
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      intro h' hW
      have hW' : |f ⟨x, h'⟩| < 1 / ((n : ℝ) + 1) := hW
      linarith
  | coe x =>
    have h1 : f ⟨x, hq⟩ < 0 := mem_of_mem_closure x hq hneg
    have h2 : 0 < f ⟨x, hq⟩ := mem_of_mem_closure x hq hpos
    linarith

/-- The function on `D`: `1/(n+1)` on the first copy of `ℕ`, `-1/(n+1)` on the second. -/
noncomputable def g : D → ℝ
  | Sum.inl n => 1 / ((n : ℝ) + 1)
  | Sum.inr (Sum.inl n) => -(1 / ((n : ℝ) + 1))
  | Sum.inr (Sum.inr _) => 0

noncomputable def F : X → ℝ := fun p => OnePoint.rec (C := fun _ => ℝ) 0 g p

theorem F_infty : F ∞ = 0 := rfl

theorem F_coe (x : D) : F x = g x := rfl

theorem abs_g_le (x : D) (N : ℕ) (hx : x ∉ Sum.inl '' Set.Iio N ∪
    (fun n => Sum.inr (Sum.inl n)) '' Set.Iio N) : |g x| ≤ 1 / ((N : ℝ) + 1) := by
  have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
  rcases x with n | n | r
  · have hn : N ≤ n := by
      by_contra hlt
      exact hx (Or.inl ⟨n, by simpa using hlt, rfl⟩)
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    show |1 / ((n : ℝ) + 1)| ≤ 1 / ((N : ℝ) + 1)
    rw [abs_of_pos (by positivity)]
    gcongr
  · have hn : N ≤ n := by
      by_contra hlt
      exact hx (Or.inr ⟨n, by simpa using hlt, rfl⟩)
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    show |-(1 / ((n : ℝ) + 1))| ≤ 1 / ((N : ℝ) + 1)
    rw [abs_neg, abs_of_pos (by positivity)]
    gcongr
  · show |(0 : ℝ)| ≤ 1 / ((N : ℝ) + 1)
    rw [abs_zero]
    exact hpos.le

theorem continuous_F : Continuous F := by
  rw [OnePoint.continuous_iff_from_discrete, F_infty]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  rw [Filter.eventually_cofinite]
  refine (((Set.finite_Iio N).image Sum.inl).union
    ((Set.finite_Iio N).image fun n => Sum.inr (Sum.inl n))).subset ?_
  intro x hx
  by_contra hx'
  apply hx
  have := abs_g_le x N hx'
  rw [F_coe, Real.dist_eq, sub_zero]
  linarith

theorem not_llpo : ¬ OMA.S_mo_488858.LLPO X := by
  intro H
  let f : C((Set.univ : Set X), ℝ) := ⟨fun p => F p.1, continuous_F.comp continuous_subtype_val⟩
  have hE := H Set.univ isOpen_univ f
  have hneg : (⟨∞, Set.mem_univ _⟩ : (Set.univ : Set X)) ∈ closure {x | f x < 0} :=
    infty_mem_closure isOpen_univ (Set.mem_univ _) (fun n => Sum.inr (Sum.inl n))
      (Sum.inr_injective.comp Sum.inl_injective)
      (fun n => ⟨Set.mem_univ _, by
        show -(1 / ((n : ℝ) + 1)) < 0
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith⟩)
  have hpos : (⟨∞, Set.mem_univ _⟩ : (Set.univ : Set X)) ∈ closure {x | 0 < f x} :=
    infty_mem_closure isOpen_univ (Set.mem_univ _) Sum.inl Sum.inl_injective
      (fun n => ⟨Set.mem_univ _, by
        show (0 : ℝ) < 1 / ((n : ℝ) + 1)
        positivity⟩)
  have hmem := Set.mem_inter hneg hpos
  rw [hE] at hmem
  exact hmem

end MO488858

theorem OMA.solution : type_of% @OMA.S_mo_488858.main :=
  ⟨MO488858.X, inferInstance, MO488858.wllpo, MO488858.not_llpo⟩
