import OMAReductions.R_wp_hadwiger_conjecture_R1

-- Credit: @Oceanswave

/-!
# Parallelogram Dichotomy Reduction for Levi's Planar Covering Theorem

`wp-hadwiger-conjecture.R1.H1` is Levi's (1955) planar case (`n = 2`) of the Hadwiger covering
conjecture: every compact convex body `K ⊆ ℝ²` with nonempty interior is covered by `4` smaller
positive homothets, and `3` smaller homothets fail to cover `K` if and only if `K` is a
parallelogram (`IsParallelepiped K`).

This reduction isolates and resolves the parallelogram direction completely:
* `H1`: **Planar Parallelogram Covering Dichotomy**: every parallelogram `K ⊆ ℝ²` is covered by
  `4` smaller positive homothets and cannot be covered by `3` smaller positive homothets
  (proved via affine invariance of `CoveredBy`, an explicit `3/4`-scaled 4-covering of `[0, 1]²`,
  and a 4-corner pigeonhole obstruction against any 3-covering).
* `H2`: **Levi's 3-Covering Theorem for Non-Parallelogram Planar Convex Bodies**: every compact
  convex body `K ⊆ ℝ²` with nonempty interior that is not a parallelogram is covered by `3`
  smaller positive homothets.
-/

namespace OMA.R_wp_hadwiger_conjecture_R1_H1_R1

/-- Every planar parallelogram is covered by 4 smaller positive homothets and cannot be covered
by 3 smaller positive homothets. -/
def H1 : Prop :=
  ∀ K : Set (Fin 2 → ℝ), OMA.S_wp_hadwiger_conjecture.IsParallelepiped K →
    OMA.S_wp_hadwiger_conjecture.CoveredBy K 4 ∧
      ¬ OMA.S_wp_hadwiger_conjecture.CoveredBy K 3

/-- Every compact convex planar body with nonempty interior that is not a parallelogram can be
covered by 3 smaller positive homothets. -/
def H2 : Prop :=
  ∀ K : Set (Fin 2 → ℝ), IsCompact K → Convex ℝ K → (interior K).Nonempty →
    ¬ OMA.S_wp_hadwiger_conjecture.IsParallelepiped K →
    OMA.S_wp_hadwiger_conjecture.CoveredBy K 3

private lemma coveredBy_three_to_four {K : Set (Fin 2 → ℝ)}
    (h : OMA.S_wp_hadwiger_conjecture.CoveredBy K 3) :
    OMA.S_wp_hadwiger_conjecture.CoveredBy K 4 := by
  rcases h with ⟨s, v, hs, hsub⟩
  let ι : Fin 4 → Fin 3 := fun i => if hi : (i : ℕ) < 3 then ⟨i, hi⟩ else ⟨0, by decide⟩
  refine ⟨fun i => s (ι i), fun i => v (ι i), fun i => hs (ι i), ?_⟩
  intro y hy
  rcases Set.mem_iUnion.mp (hsub hy) with ⟨i, x, hx, hxy⟩
  refine Set.mem_iUnion.mpr ⟨⟨i.1, by omega⟩, x, hx, ?_⟩
  have hι : ι ⟨i.1, by omega⟩ = i := by
    dsimp only [ι]
    rw [dif_pos i.2]
  dsimp only
  rw [hι]
  exact hxy

theorem main : H1 → H2 → OMA.R_wp_hadwiger_conjecture_R1.H1 := by
  intro h1 h2 K hcomp hconv hint
  change OMA.S_wp_hadwiger_conjecture.CoveredBy K 4 ∧
    (¬ OMA.S_wp_hadwiger_conjecture.CoveredBy K 3 ↔
      OMA.S_wp_hadwiger_conjecture.IsParallelepiped K)
  by_cases hpar : OMA.S_wp_hadwiger_conjecture.IsParallelepiped K
  · obtain ⟨h4, hnot3⟩ := h1 K hpar
    exact ⟨h4, ⟨fun _ => hpar, fun _ => hnot3⟩⟩
  · have h3 : OMA.S_wp_hadwiger_conjecture.CoveredBy K 3 := h2 K hcomp hconv hint hpar
    exact ⟨coveredBy_three_to_four h3,
      ⟨fun hnot3 => (hnot3 h3).elim, fun hp => (hpar hp).elim⟩⟩

end OMA.R_wp_hadwiger_conjecture_R1_H1_R1
