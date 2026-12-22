import OMAReductions.R_Erdos713_erdos_713_parts_ii_R2

/-!
# Order Lower Bound (`4 ≤ r`) and 2-Regular (Even-Cycle) vs. `Δ ≥ 3` Split for Erdős Problem 713(ii) (`R2.H2`)

Unconditionally establishes two structural reductions for the minimum-degree-two bipartite core
`Erdos713.erdos_713.parts.ii.R2.H2`:
1. The degenerate empty case `r = 0` is impossible because `F : SimpleGraph (Fin 0)` embeds into
   every graph on `Fin n`, forcing `extremalNumber n F = 0` and contradicting `¬ ex(n, F) = o(n^α)`.
2. Every nonempty bipartite graph `F` on `Fin r` with minimum degree at least `2` has at least `4`
   vertices (`4 ≤ r`): a vertex `v₀` has two distinct neighbors `u, w` of the same color class
   (hence nonadjacent), and `u` must have a second neighbor `z ∉ {v₀, u, w}`.
3. Splits the remaining minimal bipartite graphs (`4 ≤ r`, `δ(F) ≥ 2`) into:
   - `H1`: 2-regular bipartite graphs (`∀ v, F.degree v = 2`, i.e., disjoint unions of even cycles);
   - `H2`: bipartite graphs with `δ(F) ≥ 2` and maximum degree at least `3` (`∃ v, 3 ≤ F.degree v`).
-/

namespace OMA.R_Erdos713_erdos_713_parts_ii_R2_H2_R2

open Filter Asymptotics SimpleGraph Finset
open scoped Classical

private lemma extremalNumber_fin_zero (F : SimpleGraph (Fin 0)) (n : ℕ) :
    extremalNumber n F = 0 := by
  have hcopy : ∀ G : SimpleGraph (Fin n), F ⊑ G := fun G =>
    ⟨{ toHom := ⟨Fin.elim0, fun {a} => Fin.elim0 a⟩
       injective' := fun a => Fin.elim0 a }⟩
  have hfree : ∀ G : SimpleGraph (Fin n), ¬ F.Free G := fun G h => h (hcopy G)
  unfold SimpleGraph.extremalNumber
  simp [hfree]

private lemma four_le_of_bipartite_min_deg_two {r : ℕ} (hr : 0 < r) (F : SimpleGraph (Fin r))
    (hbip : F.IsBipartite) (hdeg : ∀ v, 2 ≤ F.degree v) : 4 ≤ r := by
  obtain ⟨c⟩ := hbip
  let v₀ : Fin r := ⟨0, hr⟩
  have hcard_v0 : 2 ≤ (F.neighborFinset v₀).card := by
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg v₀
  obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp (by omega : 1 < (F.neighborFinset v₀).card)
  have hadj_v0_u : F.Adj v₀ u := (SimpleGraph.mem_neighborFinset F v₀ u).mp hu
  have hadj_v0_w : F.Adj v₀ w := (SimpleGraph.mem_neighborFinset F v₀ w).mp hw
  have hv0u : v₀ ≠ u := hadj_v0_u.ne
  have hv0w : v₀ ≠ w := hadj_v0_w.ne
  have hcu : c u = c w := by
    have h1 : (c v₀).val ≠ (c u).val := fun h => c.valid hadj_v0_u (Fin.ext h)
    have h2 : (c v₀).val ≠ (c w).val := fun h => c.valid hadj_v0_w (Fin.ext h)
    have hb0 : (c v₀).val < 2 := (c v₀).isLt
    have hbu : (c u).val < 2 := (c u).isLt
    have hbw : (c w).val < 2 := (c w).isLt
    exact Fin.ext (by omega)
  have hnadj_uw : ¬ F.Adj u w := fun hadj => c.valid hadj hcu
  have hcard_u : 2 ≤ (F.neighborFinset u).card := by
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg u
  have hv0_mem : v₀ ∈ F.neighborFinset u :=
    (SimpleGraph.mem_neighborFinset F u v₀).mpr hadj_v0_u.symm
  have herase_pos : 0 < ((F.neighborFinset u).erase v₀).card := by
    rw [Finset.card_erase_of_mem hv0_mem]
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp herase_pos
  have hzv0 : z ≠ v₀ := (Finset.mem_erase.mp hz).1
  have hadj_uz : F.Adj u z := (SimpleGraph.mem_neighborFinset F u z).mp (Finset.mem_erase.mp hz).2
  have hzu : z ≠ u := hadj_uz.ne.symm
  have hzw : z ≠ w := fun h => hnadj_uw (h ▸ hadj_uz)
  let S : Finset (Fin r) := {v₀, u, w, z}
  have hScard : S.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hzw.symm]
    · simp [huw, hzu.symm]
    · simp [hv0u, hv0w, hzv0.symm]
  have hle : S.card ≤ Fintype.card (Fin r) := Finset.card_le_univ S
  rw [hScard, Fintype.card_fin] at hle
  exact hle

/-- 2-regular minimal bipartite graphs (`4 ≤ r`, `∀ v, F.degree v = 2`, i.e., disjoint unions of even cycles). -/
def H1 : Prop :=
  ∀ (r : ℕ) (F : SimpleGraph (Fin r)), 4 ≤ r → F.IsBipartite → (∀ v, F.degree v = 2) →
    ∀ α : ℝ, α ∈ Set.Ioo 1 2 →
      (fun n : ℕ => (extremalNumber n F : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ α) →
      ¬ (fun n : ℕ => (extremalNumber n F : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α) →
      (∀ (s : ℕ) (J : SimpleGraph (Fin s)), J ⊑ F →
        s + J.edgeFinset.card < r + F.edgeFinset.card →
        (fun n : ℕ => (extremalNumber n J : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α)) →
      (∀ (s : ℕ) (J : SimpleGraph (Fin s)), J ⊑ F → 2 ≤ J.edgeFinset.card →
        (2 : ℝ) - ((s - 2 : ℕ) : ℝ) / ((J.edgeFinset.card - 1 : ℕ) : ℝ) < α) →
      α ∈ Set.range ((↑) : ℚ → ℝ)

/-- Minimal bipartite graphs with `4 ≤ r`, `δ(F) ≥ 2`, and maximum degree at least `3`. -/
def H2 : Prop :=
  ∀ (r : ℕ) (F : SimpleGraph (Fin r)), 4 ≤ r → F.IsBipartite →
    (∀ v, 2 ≤ F.degree v) → (∃ v, 3 ≤ F.degree v) →
    ∀ α : ℝ, α ∈ Set.Ioo 1 2 →
      (fun n : ℕ => (extremalNumber n F : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ α) →
      ¬ (fun n : ℕ => (extremalNumber n F : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α) →
      (∀ (s : ℕ) (J : SimpleGraph (Fin s)), J ⊑ F →
        s + J.edgeFinset.card < r + F.edgeFinset.card →
        (fun n : ℕ => (extremalNumber n J : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α)) →
      (∀ (s : ℕ) (J : SimpleGraph (Fin s)), J ⊑ F → 2 ≤ J.edgeFinset.card →
        (2 : ℝ) - ((s - 2 : ℕ) : ℝ) / ((J.edgeFinset.card - 1 : ℕ) : ℝ) < α) →
      α ∈ Set.range ((↑) : ℚ → ℝ)

theorem main :
    H1 → H2 → OMA.R_Erdos713_erdos_713_parts_ii_R2.H2 := by
  intro h1 h2 r F hbip hdeg α hα hO hno hmin hdel
  by_cases hr0 : r = 0
  · subst hr0
    exfalso
    apply hno
    have hzero : (fun n : ℕ => (extremalNumber n F : ℝ)) = fun _ => (0 : ℝ) := by
      ext n
      simp [extremalNumber_fin_zero]
    rw [hzero]
    exact Asymptotics.isLittleO_zero _ _
  · have h4 : 4 ≤ r := four_le_of_bipartite_min_deg_two (Nat.pos_of_ne_zero hr0) F hbip hdeg
    by_cases hreg : ∀ v, F.degree v = 2
    · exact h1 r F h4 hbip hreg α hα hO hno hmin hdel
    · push Not at hreg
      obtain ⟨v, hv⟩ := hreg
      have hv2 := hdeg v
      exact h2 r F h4 hbip hdeg ⟨v, by omega⟩ α hα hO hno hmin hdel

end OMA.R_Erdos713_erdos_713_parts_ii_R2_H2_R2
