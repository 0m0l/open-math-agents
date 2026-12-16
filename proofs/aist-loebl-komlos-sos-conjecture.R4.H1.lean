import OMAReductions.R_aist_loebl_komlos_sos_conjecture_R4
import Mathlib

/-!
# Step aist-loebl-komlos-sos-conjecture.R4.H1: the Loebl–Komlós–Sós conjecture for stars

If at least half of the `n ≥ 1` vertices of `G` have degree at least `k`, some vertex `v` has
degree at least `k`. A tree `T` on `k + 1` vertices all of whose edges contain a centre `c` is a
star: send `c` to `v` and the other `k` vertices injectively to neighbours of `v`
(`Fin.insertNth c v`, with an embedding `Fin k ↪ G.neighborFinset v`). Every edge of `T` contains
`c`, so it goes to an edge at `v`; the map is injective because `v` is not its own neighbour.

Written by @poyih (Claude Code, claude-opus-5-5).
-/

theorem OMA.solution : OMA.R_aist_loebl_komlos_sos_conjecture_R4.H1 := by
  intro n k hn G _ hS T _hT hcen
  obtain ⟨c, hc⟩ := hcen
  -- a vertex of degree at least `k`
  have hpos : 0 < (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card := by omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  have hdeg : k ≤ G.degree v := (Finset.mem_filter.mp hv).2
  -- `k` distinct neighbours of `v`
  obtain ⟨e⟩ : Nonempty (Fin k ↪ G.neighborFinset v) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree]
    exact hdeg
  have hp : ∀ j : Fin k, G.Adj v (e j : Fin n) := fun j => by
    first
    | exact (SimpleGraph.mem_neighborFinset G v _).mp (e j).2
    | simpa using (e j).2
  -- the vertex map: `c ↦ v`, the rest onto the chosen neighbours
  -- the value at `c`: every implicit argument of the lemma is given explicitly
  have hins : @Fin.insertNth k (fun _ => Fin n) c v (fun j : Fin k => (e j : Fin n)) c = v := by
    first
    | exact @Fin.insertNth_apply_same k (fun _ => Fin n) c v (fun j : Fin k => (e j : Fin n))
    | exact Fin.insertNth_apply_same (α := fun _ => Fin n) c v (fun j : Fin k => (e j : Fin n))
    | simp
  obtain ⟨g, hgc, hgs⟩ : ∃ g : Fin (k + 1) → Fin n,
      g c = v ∧ ∀ j : Fin k, g (c.succAbove j) = (e j : Fin n) :=
    ⟨Fin.insertNth c v (fun j : Fin k => (e j : Fin n)),
      hins, fun j => by
        first
        | exact @Fin.insertNth_apply_succAbove k (fun _ => Fin n) c v
            (fun j : Fin k => (e j : Fin n)) j
        | exact Fin.insertNth_apply_succAbove (α := fun _ => Fin n) c v
            (fun j : Fin k => (e j : Fin n)) j
        | simp⟩
  have hcases : ∀ x : Fin (k + 1), x = c ∨ ∃ j : Fin k, c.succAbove j = x := by
    intro x
    by_cases hx : x = c
    · exact Or.inl hx
    · exact Or.inr (Fin.exists_succAbove_eq hx)
  -- edges of `T` go to edges of `G`
  have hmap : ∀ a b : Fin (k + 1), T.Adj a b → G.Adj (g a) (g b) := by
    intro a b hab
    have hmem : c ∈ s(a, b) := by
      first
      | exact hc _ ((SimpleGraph.mem_edgeSet T).mpr hab)
      | exact hc _ hab
    rcases Sym2.mem_iff.mp hmem with hca | hcb
    · rcases hcases b with hb | ⟨j, hj⟩
      · exact absurd (hca.symm.trans hb.symm) hab.ne
      · rw [← hca, hgc, ← hj, hgs]
        exact hp j
    · rcases hcases a with ha | ⟨j, hj⟩
      · exact absurd (ha.trans hcb) hab.ne
      · rw [← hcb, hgc, ← hj, hgs]
        exact (hp j).symm
  -- the vertex map is injective
  have hinj : Function.Injective g := by
    intro a b hab
    rcases hcases a with ha | ⟨i, hi⟩ <;> rcases hcases b with hb | ⟨j, hj⟩
    · rw [ha, hb]
    · rw [ha, hgc, ← hj, hgs] at hab
      have h1 := hp j
      rw [← hab] at h1
      exact absurd rfl h1.ne
    · rw [hb, hgc, ← hi, hgs] at hab
      have h1 := hp i
      rw [hab] at h1
      exact absurd rfl h1.ne
    · rw [← hi, ← hj, hgs, hgs] at hab
      rw [← hi, ← hj, e.injective (Subtype.ext hab)]
  exact ⟨SimpleGraph.Hom.toCopy ⟨g, fun {a b} h => hmap a b h⟩ hinj⟩
