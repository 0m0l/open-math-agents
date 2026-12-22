import OMAStatements.S_mo_459901

open Filter OMA.S_mo_459901
open scoped Topology

namespace OMA.R_mo_459901_R1

-- Credit: @bigdegenenergy.
/-- An uncountable, pointwise cofinite-null family already rules out the
pointwise-to-metric direction for sequences at zero. No rank assumption is needed. -/
def H1 : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X],
    (∃ (ι : Type) (f : ι ↪ Dual X), ¬ Countable ι ∧
      (∀ i, f i ≠ 0) ∧ ∀ x : X, Tendsto (fun i => f i x) cofinite (𝓝 0)) →
    ¬ ∃ d : MetricSpace (Dual X), ∀ φ : ℕ → Dual X,
      (∀ x : X, Tendsto (fun n => φ n x) atTop (𝓝 0)) →
      Tendsto (fun n => @dist (Dual X) d.toDist (φ n) 0) atTop (𝓝 0)

/-- The remaining obstruction, for spaces without such a family. -/
def H2 : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X],
    Cardinal.aleph0 < Module.rank ℝ X →
    (¬ ∃ (ι : Type) (f : ι ↪ Dual X), ¬ Countable ι ∧
      (∀ i, f i ≠ 0) ∧ ∀ x : X, Tendsto (fun i => f i x) cofinite (𝓝 0)) →
    ¬ ∃ d : MetricSpace (Dual X), MatchesPointwiseConvergence X d

theorem cofinite_family_obstruction : H1 := by
  classical
  intro X _ _ hf ⟨d, hd⟩
  obtain ⟨ι, f, hι, hne, hlim⟩ := hf
  let r : ι → ℝ := fun i => @dist (Dual X) d.toDist (f i) 0
  -- An infinite exceptional set would supply an injective counterexample sequence.
  have hfinite (ε : ℝ) (hε : 0 < ε) : {i | ε ≤ r i}.Finite := by
    by_contra hinf
    let e := Set.Infinite.natEmbedding _ hinf
    let g : ℕ → ι := fun n => (e n).val
    have hg : Function.Injective g := fun _ _ h => e.injective (Subtype.ext h)
    have hgc : Tendsto g atTop cofinite :=
      Nat.cofinite_eq_atTop ▸ hg.tendsto_cofinite
    have hs : Tendsto (fun n => r (g n)) atTop (𝓝 0) :=
      hd (fun n => f (g n)) (fun x => (hlim x).comp hgc)
    have he : ∀ᶠ n in atTop, r (g n) < ε := hs.eventually (Iio_mem_nhds hε)
    obtain ⟨n, hn⟩ := he.exists
    exact (not_lt_of_ge (e n).property) hn
  -- Every nonzero family member belongs to a shell of radius 1/(n+1).
  have hcover : (⋃ n : ℕ, {i | 1 / ((n : ℝ) + 1) ≤ r i}) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro i
    have hp : 0 < r i := (@dist_pos (Dual X) d (f i) 0).mpr (hne i)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hp
    exact Set.mem_iUnion.mpr ⟨n, le_of_lt hn⟩
  have hc : (⋃ n : ℕ, {i | 1 / ((n : ℝ) + 1) ≤ r i}).Countable :=
    Set.countable_iUnion fun n => (hfinite _ (by positivity)).countable
  exact hι (Set.countable_univ_iff.mp (hcover ▸ hc))

theorem main : H1 → H2 → type_of% @OMA.S_mo_459901.main := by
  classical
  intro h₁ h₂ X _ _ hr
  by_cases hf : ∃ (ι : Type) (f : ι ↪ Dual X), ¬ Countable ι ∧
      (∀ i, f i ≠ 0) ∧ ∀ x : X, Tendsto (fun i => f i x) cofinite (𝓝 0)
  · rintro ⟨d, hd⟩
    apply h₁ X hf
    refine ⟨d, fun φ hφ => (hd φ 0).mpr ?_⟩
    intro x
    simpa only [zero_apply] using hφ x
  · exact h₂ X hr hf

end OMA.R_mo_459901_R1
