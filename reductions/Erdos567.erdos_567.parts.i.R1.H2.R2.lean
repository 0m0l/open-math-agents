import OMAReductions.R_Erdos567_erdos_567_parts_i_R1

-- Reduction Erdos567.erdos_567.parts.i.R1.H2.R2 of step Erdos567.erdos_567.parts.i.R1.H2
-- Credit: @MBimrose

/-!
# Reduction `Erdos567.erdos_567.parts.i.R1.H2.R2`

Target (the step being reduced, `parts.i.R1.H2`): for every isolate-free `H` on `n` vertices and
every graph `C` on `C₀·e(H)` vertices, either `C` carries an explicit cube `Q₃`
(`v : Bool → Bool → Bool → V C` injective with all three single-bit flips adjacent in `C`), or `H`
embeds into the complement of `C` (`g` injective with every `H`-edge mapped to a NON-edge of `C`).

THE SPLIT.  Split on the maximum degree `Δ(C)`:
* `H1` — `Δ(C) ≤ 2`: then the embedding always exists, by the greedy argument.  This is a THEOREM
  (proved in this file), not a hypothesis to be discharged later: at each step the vertex being
  placed forbids the images of its already-placed neighbours together with their `C`-neighbourhoods,
  at most `n + 2n = 3n` vertices, so `N ≥ 4n + 1` suffices, and `N ≥ 9·e(H) ≥ 4n + 1` because an
  isolate-free `H` satisfies `n ≤ 2·e(H)`.  No Ramsey theory is needed in this branch.
* `H2` — `Δ(C) ≥ 3`: the same dichotomy, but with a vertex of degree at least `3` available.

`main` is fully proved here: it case-splits an arbitrary host, using the constant `c + d` and the
larger host `(c + d)·e(H) ≥ c·e(H), d·e(H)` (the two branch statements are for hosts of size at
least their own constant times `e(H)`, which is what makes the single constant `c + d` legal).

Why this is a real reduction and not a renaming: `H1` is unconditionally true and is proved below
with an explicit constant, so the whole content of the step is pushed into `H2`, where the
additional degree-`≥ 3` vertex is exactly the handle the cube alternative needs.  `H2` alone does
not imply the step (hosts with `Δ ≤ 2` are not covered) and `H1` alone does not either.
-/

namespace OMA.R_Erdos567_erdos_567_parts_i_R1_H2_R2

open SimpleGraph
open scoped Classical

namespace Greedy

variable {n N D : ℕ}

/-- A finite set with fewer elements than the ambient type omits some element. -/
lemma exists_notMem_of_card_lt {α : Type*} [Fintype α] (s : Finset α)
    (h : s.card < Fintype.card α) : ∃ a, a ∉ s := by
  by_contra hcon
  push Not at hcon
  have huniv : s = Finset.univ := Finset.eq_univ_of_forall hcon
  rw [huniv, Finset.card_univ] at h
  exact absurd h (lt_irrefl _)

/-- Main counting lemma, phrased with an explicit vertex count `m`; the proof is
by induction on `m`. -/
theorem greedy_embed_aux (n : ℕ) :
    ∀ (N D : ℕ) (H : SimpleGraph (Fin n)) (C : SimpleGraph (Fin N)),
      (∀ v : Fin N, (Finset.univ.filter (C.Adj v)).card ≤ D) →
      n * (D + 2) + 1 ≤ N →
      ∃ g : Fin n → Fin N, Function.Injective g ∧
        ∀ u v : Fin n, H.Adj u v → ¬ C.Adj (g u) (g v) := by
  induction n with
  | zero =>
    intro N D H C hD hN
    exact ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0⟩
  | succ m ih =>
    intro N D H C hD hN
    -- restriction of `H` to the first `m` vertices
    set H' : SimpleGraph (Fin m) := H.comap Fin.castSucc with hH'
    have hNm : m * (D + 2) + 1 ≤ N := by
      have hle : m * (D + 2) ≤ (m + 1) * (D + 2) :=
        Nat.mul_le_mul_right _ (Nat.le_succ m)
      omega
    obtain ⟨g₀, hg₀inj, hg₀⟩ := ih N D H' C hD hNm
    -- the H-neighbours of the new vertex
    set S : Finset (Fin m) :=
      Finset.univ.filter (fun u => H.Adj (Fin.castSucc u) (Fin.last m)) with hS
    -- the forbidden images of the new vertex
    set bad : Finset (Fin N) :=
      (Finset.univ.image g₀) ∪ (S.biUnion fun u => Finset.univ.filter (C.Adj (g₀ u)))
      with hbad
    have hmemS : ∀ u : Fin m, u ∈ S ↔ H.Adj (Fin.castSucc u) (Fin.last m) := by
      intro u
      simp [hS]
    -- cardinality of the forbidden set
    have hbadcard : bad.card < N := by
      have h1 : bad.card ≤ (Finset.univ.image g₀).card +
          (S.biUnion fun u => Finset.univ.filter (C.Adj (g₀ u))).card :=
        Finset.card_union_le _ _
      have h2 : (Finset.univ.image g₀).card ≤ m := by
        simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin m))) (f := g₀)
      have h3 : (S.biUnion fun u => Finset.univ.filter (C.Adj (g₀ u))).card ≤ S.card * D :=
        Finset.card_biUnion_le_card_mul _ _ _ (fun u _ => hD (g₀ u))
      have h4 : S.card ≤ m := by
        have := Finset.card_filter_le (Finset.univ : Finset (Fin m))
          (fun u => H.Adj (Fin.castSucc u) (Fin.last m))
        simpa using this
      have h5 : bad.card ≤ m + m * D := by
        have : S.card * D ≤ m * D := Nat.mul_le_mul_right _ h4
        omega
      have h6 : m + m * D < N := by
        have hkey : m + m * D = m * (D + 1) := by
          rw [Nat.mul_succ]; omega
        have hle : m * (D + 1) ≤ (m + 1) * (D + 2) :=
          Nat.mul_le_mul (Nat.le_succ m) (by omega)
        omega
      omega
    obtain ⟨w, hw⟩ := exists_notMem_of_card_lt bad (by simpa using hbadcard)
    have hw_image : w ∉ Finset.univ.image g₀ := fun h => hw (Finset.mem_union_left _ h)
    have hw_range : w ∉ Set.range g₀ := by
      rintro ⟨u, hu⟩
      exact hw_image (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hu⟩)
    -- the new vertex avoids the C-neighbourhoods of its H-neighbours' images
    have hw_nbr : ∀ u : Fin m, H.Adj (Fin.castSucc u) (Fin.last m) → ¬ C.Adj (g₀ u) w := by
      intro u hu hcu
      apply hw
      refine Finset.mem_union_right _ ?_
      exact Finset.mem_biUnion.mpr
        ⟨u, (hmemS u).mpr hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu⟩⟩
    refine ⟨Fin.snoc g₀ w, Fin.snoc_injective_of_injective hg₀inj hw_range, ?_⟩
    intro u v huv
    rcases Fin.eq_castSucc_or_eq_last u with ⟨a, rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last v with ⟨b, rfl⟩ | rfl
      · -- both old vertices
        have hab : H'.Adj a b := by
          rw [hH', SimpleGraph.comap_adj]
          exact huv
        have := hg₀ a b hab
        simpa only [Fin.snoc_castSucc] using this
      · -- old vertex, new vertex
        have := hw_nbr a huv
        simpa only [Fin.snoc_castSucc, Fin.snoc_last] using this
    · rcases Fin.eq_castSucc_or_eq_last v with ⟨b, rfl⟩ | rfl
      · -- new vertex, old vertex
        have hlt : H.Adj (Fin.castSucc b) (Fin.last m) := huv.symm
        have := hw_nbr b hlt
        simpa only [Fin.snoc_castSucc, Fin.snoc_last] using fun h => this h.symm
      · -- both are the new vertex: impossible, `H` has no loops
        exact absurd huv H.irrefl

end Greedy

/-- `H1`: hosts of maximum degree at most `2` admit a greedy embedding of `H` into their complement. -/
def H1 : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
    (∀ v : Fin n, ∃ w : Fin n, H.Adj v w) →
    ∀ (N : ℕ), c * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card ≤ N →
    ∀ C : SimpleGraph (Fin N), (∀ v : Fin N, (Finset.univ.filter (C.Adj v)).card ≤ 2) →
      ∃ g : Fin n → Fin N, Function.Injective g ∧ ∀ u v : Fin n, H.Adj u v → ¬ C.Adj (g u) (g v)

/-- `H2`: the step's dichotomy, restricted to hosts with a vertex of degree at least `3`. -/
def H2 : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
    (∀ v : Fin n, ∃ w : Fin n, H.Adj v w) →
    ∀ (N : ℕ), c * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card ≤ N →
    ∀ C : SimpleGraph (Fin N), (∃ v : Fin N, 2 < (Finset.univ.filter (C.Adj v)).card) →
      (∃ v : Bool → Bool → Bool → Fin N,
          Function.Injective (fun t : Bool × Bool × Bool => v t.1 t.2.1 t.2.2) ∧
          ∀ a b c : Bool,
            C.Adj (v a b c) (v (!a) b c) ∧
            C.Adj (v a b c) (v a (!b) c) ∧
            C.Adj (v a b c) (v a b (!c))) ∨
        (∃ g : Fin n → Fin N,
          Function.Injective g ∧ ∀ u v : Fin n, H.Adj u v → ¬ C.Adj (g u) (g v))

/-- An isolate-free graph on `n` vertices has at least `n/2` edges: pair every vertex with one of
its neighbours, ordering each pair increasingly and remembering the side the vertex was on. -/
theorem n_le_two_edges {n : ℕ} (H : SimpleGraph (Fin n))
    (hn : ∀ v : Fin n, ∃ w : Fin n, H.Adj v w) :
    n ≤ 2 * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card := by
  classical
  choose w hw using hn
  have hne : ∀ v : Fin n, w v ≠ v := fun v he => by simpa [he] using hw v
  let P : Fin n × Fin n → Prop := fun p => p.1 < p.2 ∧ H.Adj p.1 p.2
  let f : Fin n → {p : Fin n × Fin n // P p} × Bool := fun v =>
    if hv : v < w v then (⟨(v, w v), hv, hw v⟩, true)
    else (⟨(w v, v), lt_of_le_of_ne (not_lt.1 hv) (fun he => hne v he), (hw v).symm⟩, false)
  have hf : Function.Injective f := by
    intro v u hvu
    by_cases hv : v < w v <;> by_cases hu : u < w u
    · have hp := congrArg (fun z => z.1.1.1) hvu
      simpa [f, dif_pos hv, dif_pos hu] using hp
    · have hb := congrArg (fun z => z.2) hvu
      simp [f, dif_pos hv, dif_neg hu] at hb
    · have hb := congrArg (fun z => z.2) hvu
      simp [f, dif_neg hv, dif_pos hu] at hb
    · have hp := congrArg (fun z => z.1.1.2) hvu
      simpa [f, dif_neg hv, dif_neg hu] using hp
  have hcard : Fintype.card {p : Fin n × Fin n // P p} =
      (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card := by
    simp [P, Fintype.card_subtype]
  have := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_bool, hcard] at this
  simpa [Nat.mul_comm] using this

/-- Greedy embedding into the complement of a graph of maximum degree at most `D`: place the
vertices of `H` one at a time, avoiding the images of the already-placed neighbours together with
their `C`-neighbourhoods (at most `n + n·D` vertices) and the vertices already used. -/
theorem greedy_embed {n N D : ℕ} (H : SimpleGraph (Fin n)) (C : SimpleGraph (Fin N))
    (hD : ∀ v : Fin N, (Finset.univ.filter (C.Adj v)).card ≤ D)
    (hN : n * (D + 2) + 1 ≤ N) :
    ∃ g : Fin n → Fin N, Function.Injective g ∧ ∀ u v : Fin n, H.Adj u v → ¬ C.Adj (g u) (g v) :=
  Greedy.greedy_embed_aux n N D H C hD hN

/-- `H1` holds with the explicit constant `9`: an isolate-free `H` satisfies `n ≤ 2·e(H)`, so a host
on `9·e(H)` vertices has at least `4n + 1` vertices, which is what the greedy placement needs. -/
theorem h1_proved : H1 := by
  refine ⟨9, by norm_num, ?_⟩
  intro n H hn N hN C hdeg
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    exact ⟨Fin.elim0, fun x => x.elim0, fun u => u.elim0⟩
  · have h2 := n_le_two_edges H hn
    have hm1 : 1 ≤ (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card := by
      omega
    have h4 : n * 4 + 1 ≤ N := by omega
    exact greedy_embed (D := 2) H C hdeg h4

theorem main : H1 → H2 → OMA.R_Erdos567_erdos_567_parts_i_R1.H2 := by
  rintro ⟨c, hc, h1⟩ ⟨d, hd, h2⟩
  refine ⟨c + d, by omega, ?_⟩
  intro n H hn C
  let m := (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card
  have hcm : c * m ≤ (c + d) * m := Nat.mul_le_mul_right m (by omega)
  have hdm : d * m ≤ (c + d) * m := Nat.mul_le_mul_right m (by omega)
  by_cases hlow : ∀ v : Fin ((c + d) * m), (Finset.univ.filter (C.Adj v)).card ≤ 2
  · exact Or.inr (h1 n H hn ((c + d) * m) hcm C hlow)
  · push Not at hlow
    exact h2 n H hn ((c + d) * m) hdm C hlow

end OMA.R_Erdos567_erdos_567_parts_i_R1_H2_R2
