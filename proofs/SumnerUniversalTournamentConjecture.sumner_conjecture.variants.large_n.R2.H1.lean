import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_variants_large_n_R2

-- Consistently oriented stars embed in every tournament on 2n - 2 vertices: some vertex has
-- out-degree (resp. in-degree) at least n - 1, by double counting the arcs.

open Digraph SumnerUniversalTournamentConjecture

namespace OMA.SumnerStarW63

/-- In a tournament relation on `V`, twice the number of arcs is `|V| (|V| - 1)`. -/
theorem twice_sum_out {V : Type} [Fintype V] [DecidableEq V] (r : V → V → Prop)
    [DecidableRel r] (hirr : ∀ v, ¬ r v v) (htour : ∀ u v, u ≠ v → (r u v ↔ ¬ r v u)) :
    2 * ∑ v, (Finset.univ.filter (fun w => r v w)).card =
      Fintype.card V * (Fintype.card V - 1) := by
  have hcomm : ∑ v, (Finset.univ.filter (fun w => r w v)).card =
      ∑ v, (Finset.univ.filter (fun w => r v w)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hpair : ∀ v : V, (Finset.univ.filter (fun w => r v w)).card +
      (Finset.univ.filter (fun w => r w v)).card = Fintype.card V - 1 := by
    intro v
    rw [← Finset.card_union_of_disjoint]
    · have hu : Finset.univ.filter (fun w => r v w) ∪ Finset.univ.filter (fun w => r w v) =
          Finset.univ.erase v := by
        ext w
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, and_true]
        constructor
        · rintro (h | h) rfl
          · exact hirr _ h
          · exact hirr _ h
        · intro hw
          by_cases h : r v w
          · exact Or.inl h
          · exact Or.inr ((htour w v hw).2 h)
      rw [hu, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    · rw [Finset.disjoint_filter]
      intro w _ h1 h2
      by_cases hw : v = w
      · subst hw; exact hirr _ h1
      · exact (htour v w hw).1 h1 h2
  calc 2 * ∑ v, (Finset.univ.filter (fun w => r v w)).card
      = ∑ v, ((Finset.univ.filter (fun w => r v w)).card +
          (Finset.univ.filter (fun w => r w v)).card) := by
        rw [Finset.sum_add_distrib, hcomm]; ring
    _ = ∑ _v : V, (Fintype.card V - 1) := Finset.sum_congr rfl fun v _ => hpair v
    _ = _ := by simp [Finset.sum_const, Finset.card_univ]

/-- Some vertex of a tournament on `2n - 2` vertices has at least `n - 1` out-neighbours. -/
theorem exists_big {V : Type} [Fintype V] [DecidableEq V] (r : V → V → Prop)
    [DecidableRel r] (hirr : ∀ v, ¬ r v v) (htour : ∀ u v, u ≠ v → (r u v ↔ ¬ r v u))
    (n : ℕ) (hn : 2 ≤ n) (hV : Fintype.card V = 2 * n - 2) :
    ∃ v : V, ∃ N : Finset V, (∀ w ∈ N, r v w) ∧ n - 1 ≤ N.card := by
  by_contra h
  push_neg at h
  have hlt : ∀ v, (Finset.univ.filter (fun w => r v w)).card < n - 1 := fun v =>
    h v _ (fun w hw => (Finset.mem_filter.1 hw).2)
  have hs : ∑ v, (Finset.univ.filter (fun w => r v w)).card ≤ Fintype.card V * (n - 2) := by
    calc _ ≤ ∑ _v : V, (n - 2) := Finset.sum_le_sum fun v _ => by have := hlt v; omega
      _ = _ := by simp [Finset.sum_const, Finset.card_univ]
  have h2 := twice_sum_out r hirr htour
  rw [hV] at h2 hs
  have hle : (2 * n - 2) * (2 * n - 2 - 1) ≤ (2 * n - 2) * (2 * (n - 2)) := by
    rw [← h2]
    calc 2 * ∑ v, (Finset.univ.filter (fun w => r v w)).card
        ≤ 2 * ((2 * n - 2) * (n - 2)) := Nat.mul_le_mul_left 2 hs
      _ = (2 * n - 2) * (2 * (n - 2)) := by ring
  have hpos : 0 < 2 * n - 2 := by omega
  have := Nat.le_of_mul_le_mul_left hle hpos
  omega

end OMA.SumnerStarW63

open OMA.SumnerStarW63 in
theorem OMA.solution :
    OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_variants_large_n_R2.H1 := by
  intro n hn W _ _ D _ hW _hD hc V _ _ G _ hV hG
  obtain ⟨c, hc⟩ := hc
  have hirr : ∀ v, ¬ G.Adj v v := hG.1
  have htour : ∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u) := hG.2
  have hs : ((Finset.univ : Finset W).erase c).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, hW]
  -- an injective map sending `c` to `v` and every other vertex into `N`
  have build : ∀ (v : V) (N : Finset V), (∀ w ∈ N, w ≠ v) → n - 1 ≤ N.card →
      ∃ f : W → V, Function.Injective f ∧ f c = v ∧ ∀ x, x ≠ c → f x ∈ N := by
    intro v N hNv hcard
    have hne : Nonempty (((Finset.univ : Finset W).erase c) ↪ N) := by
      apply Function.Embedding.nonempty_of_card_le
      rw [Fintype.card_coe, Fintype.card_coe, hs]
      exact hcard
    obtain ⟨e⟩ := hne
    let f : W → V := fun x =>
      if h : x = c then v else (e ⟨x, Finset.mem_erase.2 ⟨h, Finset.mem_univ x⟩⟩ : V)
    have hfc : f c = v := by simp [f]
    have hfx : ∀ x (h : x ≠ c), f x = (e ⟨x, Finset.mem_erase.2 ⟨h, Finset.mem_univ x⟩⟩ : V) :=
      fun x h => by simp [f, h]
    refine ⟨f, ?_, hfc, fun x hx => by rw [hfx x hx]; exact (e _).2⟩
    intro x y hxy
    by_cases hx : x = c <;> by_cases hy : y = c
    · rw [hx, hy]
    · rw [hx, hfc, hfx y hy] at hxy
      exact absurd hxy.symm (hNv _ (e _).2)
    · rw [hy, hfc, hfx x hx] at hxy
      exact absurd hxy (hNv _ (e _).2)
    · rw [hfx x hx, hfx y hy] at hxy
      have := e.injective (Subtype.ext hxy)
      simpa using this
  rcases hc with hout | hin
  · -- out-star: the centre goes to a vertex of out-degree at least n - 1
    obtain ⟨v, N, hN, hv⟩ := exists_big G.Adj hirr htour n hn hV
    obtain ⟨f, hf, hfc, hfN⟩ := build v N (fun w hw hwv => hirr v (hwv ▸ hN w hw)) hv
    refine ⟨{ toFun := f, map_adj' := ?_ }, hf⟩
    intro x y hxy
    obtain ⟨rfl, hy⟩ := (hout x y).1 hxy
    rw [hfc]
    exact hN _ (hfN y hy)
  · -- in-star: the centre goes to a vertex of in-degree at least n - 1
    obtain ⟨v, N, hN, hv⟩ := exists_big (fun a b => G.Adj b a) hirr
      (fun u v h => htour v u (Ne.symm h)) n hn hV
    obtain ⟨f, hf, hfc, hfN⟩ := build v N (fun w hw hwv => hirr v (hwv ▸ hN w hw)) hv
    refine ⟨{ toFun := f, map_adj' := ?_ }, hf⟩
    intro x y hxy
    obtain ⟨hx, rfl⟩ := (hin x y).1 hxy
    rw [hfc]
    exact hN _ (hfN x hx)
