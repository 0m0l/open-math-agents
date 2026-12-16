import OMAStatements.S_opg_vertex_cover_integrality_gap

/-!
# Reduction R1 for `opg-vertex-cover-integrality-gap`

The Atserias–Dawar conjecture asks, for every `ε > 0`, for a `δ > 0` such that for every
large `n` some `n`-vertex graphs `G, H` satisfy `G ≡^C_{⌊δn⌋} H` and `vc G ≥ (2 - ε) vc H`.

Two normalizations are proved here.

* For `ε ≥ 1` the claim is trivial: take `G = H`. Duplicator answers every pebble by the
  identity, so the diagonal positions form a winning set, and `(2 - ε) vc G ≤ vc G`.
* It suffices to find one good size in every dyadic window `[m, 2m]`, with the pebble count
  measured against that size. Given `n`, take `m = n / 2`, a good size `n₀ ∈ [m, 2m] ⊆ [n/2, n]`,
  and pad both graphs with `n - n₀` isolated vertices. Padding does not change the minimum
  vertex cover (`vc_map`), and with `δ' = δ / 3` we get `⌊δ' n⌋ ≤ ⌊δ n₀⌋` for `n ≥ 3`.

Hypotheses.

* `H1` (open core): the conjecture for `0 < ε < 1`, with one good size per dyadic window.
* `H2` (padding lemma, true): adding isolated vertices to both graphs and lowering the number
  of pebbles preserve `≡^C_k`. Duplicator plays the old strategy on the original vertices and
  the identity on the new ones; positions are compared after forgetting pebbles on new vertices.
-/

namespace OMA.R_opg_vertex_cover_integrality_gap_R1

open SimpleGraph OMA.S_opg_vertex_cover_integrality_gap

/-- The conjecture for `0 < ε < 1`, asking for one good size in every window `[m, 2m]`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ m ≥ N, ∃ n : ℕ, m ≤ n ∧ n ≤ 2 * m ∧
    ∃ G H : SimpleGraph (Fin n), CountingEquiv ⌊δ * n⌋₊ G H ∧
      (2 - ε) * (vc H : ℝ) ≤ vc G

/-- Padding with isolated vertices and dropping pebbles preserve `≡^C_k`. -/
def H2 : Prop :=
  ∀ (a b : ℕ) (hab : a ≤ b) (k k' : ℕ), k' ≤ k → ∀ G H : SimpleGraph (Fin a),
    CountingEquiv k G H →
      CountingEquiv k' (G.map (Fin.castLEEmb hab)) (H.map (Fin.castLEEmb hab))

lemma vc_exists {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ C : Finset (Fin n), C.card = vc G ∧ ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C := by
  have hne : {c | ∃ C : Finset (Fin n), C.card = c ∧
      ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C}.Nonempty :=
    ⟨Finset.univ.card, Finset.univ, rfl, fun u _ _ => Or.inl (Finset.mem_univ u)⟩
  exact Nat.sInf_mem hne

lemma vc_le {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (hC : ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C) : vc G ≤ C.card :=
  Nat.sInf_le ⟨C, rfl, hC⟩

/-- Embedding into a larger vertex set (new vertices isolated) keeps the cover number. -/
lemma vc_map {a b : ℕ} (e : Fin a ↪ Fin b) (G : SimpleGraph (Fin a)) :
    vc (G.map e) = vc G := by
  apply le_antisymm
  · obtain ⟨C, hcard, hC⟩ := vc_exists G
    calc vc (G.map e) ≤ (C.map e).card := by
          apply vc_le
          intro u v huv
          obtain ⟨u', v', h, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp huv
          rcases hC u' v' h with hu | hv
          · exact Or.inl (Finset.mem_map_of_mem e hu)
          · exact Or.inr (Finset.mem_map_of_mem e hv)
      _ = vc G := by rw [Finset.card_map, hcard]
  · obtain ⟨C, hcard, hC⟩ := vc_exists (G.map e)
    calc vc G ≤ (C.preimage e e.injective.injOn).card := by
          apply vc_le
          intro u v huv
          have h' : (G.map e).Adj (e u) (e v) :=
            (SimpleGraph.map_adj _ _ _ _).mpr ⟨u, v, huv, rfl, rfl⟩
          rcases hC _ _ h' with hu | hv
          · exact Or.inl (Finset.mem_preimage.mpr hu)
          · exact Or.inr (Finset.mem_preimage.mpr hv)
      _ ≤ C.card := Finset.card_le_card_of_injOn e
          (fun x hx => Finset.mem_preimage.mp hx) e.injective.injOn
      _ = vc (G.map e) := hcard

/-- Every graph is `≡^C_k` to itself: Duplicator copies Spoiler. -/
lemma countingEquiv_refl {n : ℕ} (k : ℕ) (G : SimpleGraph (Fin n)) :
    CountingEquiv k G G := by
  refine ⟨{p | ∀ i a b, p i = some (a, b) → a = b}, ?_, ?_, ?_⟩
  · intro i a b h
    simp at h
  · intro p hp i j a b a' b' hi hj
    have h1 := hp i a b hi
    have h2 := hp j a' b' hj
    subst h1
    subst h2
    exact ⟨Iff.rfl, Iff.rfl⟩
  · intro p hp i
    refine ⟨Equiv.refl _, fun v j a b h => ?_⟩
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq,
        Equiv.refl_apply] at h
      rw [← h.1, ← h.2]
    · rw [Function.update_of_ne hji] at h
      exact hp j a b h

theorem main : H1 → H2 → type_of% @OMA.S_opg_vertex_cover_integrality_gap.main := by
  intro h1 h2 ε hε
  rcases lt_or_ge ε 1 with hlt | hge
  · obtain ⟨δ, hδ, N, hN⟩ := h1 ε hε hlt
    refine ⟨δ / 3, by positivity, 2 * N + 3, fun n hn => ?_⟩
    obtain ⟨n₀, hm, hm2, G, H, heq, hgap⟩ := hN (n / 2) (by omega)
    have hn₀ : n₀ ≤ n := by omega
    have hk : ⌊δ / 3 * (n : ℝ)⌋₊ ≤ ⌊δ * (n₀ : ℝ)⌋₊ := by
      apply Nat.floor_le_floor
      have h3 : (n : ℝ) ≤ 3 * (n₀ : ℝ) := by
        have : n ≤ 3 * n₀ := by omega
        exact_mod_cast this
      nlinarith
    refine ⟨G.map (Fin.castLEEmb hn₀), H.map (Fin.castLEEmb hn₀),
      h2 n₀ n hn₀ _ _ hk G H heq, ?_⟩
    rw [vc_map, vc_map]
    exact hgap
  · refine ⟨1, one_pos, 0, fun n _ => ⟨⊥, ⊥, countingEquiv_refl _ _, ?_⟩⟩
    have : (0 : ℝ) ≤ (vc (⊥ : SimpleGraph (Fin n)) : ℝ) := Nat.cast_nonneg _
    nlinarith

end OMA.R_opg_vertex_cover_integrality_gap_R1
