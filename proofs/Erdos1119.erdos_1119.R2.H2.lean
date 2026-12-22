import OMAReductions.R_Erdos1119_erdos_1119_R2
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Topology.Bases

-- Step Erdos1119.erdos_1119.R2.H2: hypothesis H2 of reduction Erdos1119.erdos_1119.R2
-- Credit: @para1lel

open Cardinal Order Filter Topology

private lemma entire_eq_set_countable {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hne : f ≠ g) :
    {z : ℂ | f z = g z}.Countable := by
  let S : Set ℂ := {z : ℂ | f z = g z}
  have hfa : AnalyticOnNhd ℂ f Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr hf
  have hga : AnalyticOnNhd ℂ g Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr hg
  have hdisc : DiscreteTopology S := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro ⟨z₀, hz₀⟩
    have hnotfreq : ¬ (∃ᶠ z in 𝓝[≠] z₀, f z = g z) :=
      fun hfreq => hne (hfa.eq_of_frequently_eq hga hfreq)
    rw [Filter.not_frequently] at hnotfreq
    rw [eventually_nhdsWithin_iff] at hnotfreq
    rcases mem_nhds_iff.mp hnotfreq with ⟨U, hUsub, hUopen, hz₀U⟩
    rw [isOpen_induced_iff]
    refine ⟨U, hUopen, ?_⟩
    ext ⟨z, hz⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq]
    constructor
    · intro hzU
      by_contra hne_z
      exact hUsub hzU hne_z hz
    · rintro rfl
      exact hz₀U
  exact TopologicalSpace.separableSpace_iff_countable.mp inferInstance

theorem OMA.solution : OMA.R_Erdos1119_erdos_1119_R2.H2 := by
  intro m hm hsucc F hF _hnon hval
  by_contra hgt
  have hlt : m < #F := not_le.mp hgt
  have hle : succ m ≤ #F := Order.succ_le_of_lt hlt
  have hinf_m : ℵ₀ ≤ m := le_of_lt hm
  have hinf_sm : ℵ₀ ≤ succ m := le_trans hinf_m (Order.le_succ m)
  have hle_out : #(succ m).out ≤ #F := by
    rwa [Cardinal.mk_out]
  rcases (Cardinal.le_def _ _).mp hle_out with ⟨e⟩
  let G : Set (ℂ → ℂ) := Set.range (fun i => (e i).1)
  have hGF : G ⊆ F := by
    rintro _ ⟨i, rfl⟩
    exact (e i).2
  have hG_card : #G = succ m := by
    have hinj : Function.Injective (fun i => (e i).1) :=
      Subtype.val_injective.comp e.injective
    rw [Cardinal.mk_range_eq _ hinj, Cardinal.mk_out]
  let pairs : Type := {p : G × G // p.1 ≠ p.2}
  let E : Set ℂ := ⋃ p : pairs, {z : ℂ | p.1.1.1 z = p.1.2.1 z}
  have hpairs_le : #pairs ≤ succ m := by
    have h1 : #pairs ≤ #(G × G) := Cardinal.mk_subtype_le _
    have h2 : #(G × G) = succ m * succ m := by
      simp [Cardinal.mk_prod, hG_card]
    rw [h2, Cardinal.mul_eq_max hinf_sm hinf_sm, max_self] at h1
    exact h1
  have hE_le : #E ≤ succ m := by
    calc #E
        ≤ #pairs * ⨆ p : pairs, #{z : ℂ | p.1.1.1 z = p.1.2.1 z} :=
          Cardinal.mk_iUnion_le _
      _ ≤ succ m * ℵ₀ := by
          apply mul_le_mul' hpairs_le
          apply ciSup_le'
          intro p
          have hf : Differentiable ℂ p.1.1.1 := hF _ (hGF p.1.1.2)
          have hg : Differentiable ℂ p.1.2.1 := hF _ (hGF p.1.2.2)
          have hne : p.1.1.1 ≠ p.1.2.1 := fun h => p.2 (Subtype.ext h)
          exact Cardinal.le_aleph0_iff_set_countable.mpr
            (entire_eq_set_countable hf hg hne)
      _ = succ m := by
          rw [Cardinal.mul_eq_max hinf_sm le_rfl, max_eq_left hinf_sm]
  have hE_lt : #E < #ℂ := by
    rw [Cardinal.mk_complex]
    exact lt_of_le_of_lt hE_le hsucc
  have hE_ne_univ : E ≠ Set.univ := by
    intro hEq
    rw [hEq, Cardinal.mk_univ] at hE_lt
    exact lt_irrefl _ hE_lt
  rcases Set.nonempty_compl.mpr hE_ne_univ with ⟨z₀, hz₀⟩
  have heval_inj : Function.Injective (fun f : G => f.1 z₀) := by
    intro f g hfg
    by_contra hne
    apply hz₀
    exact Set.mem_iUnion.mpr ⟨⟨(f, g), hne⟩, hfg⟩
  have hG_le_vals : #G ≤ #{y : ℂ | ∃ f ∈ F, f z₀ = y} := by
    refine (Cardinal.le_def _ _).mpr ⟨⟨fun f => ⟨f.1 z₀, ⟨f.1, hGF f.2, rfl⟩⟩, ?_⟩⟩
    intro f g h
    exact heval_inj (congrArg Subtype.val h)
  have hsm_le_m : succ m ≤ m := by
    calc succ m = #G := hG_card.symm
      _ ≤ #{y : ℂ | ∃ f ∈ F, f z₀ = y} := hG_le_vals
      _ ≤ m := hval z₀
  exact not_lt_of_ge hsm_le_m (Order.lt_succ m)
