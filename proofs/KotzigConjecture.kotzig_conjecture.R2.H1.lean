import OMAReductions.R_KotzigConjecture_kotzig_conjecture_R2
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # Graceful labelings from an ordering of incident edges -/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-astra)

open SimpleGraph

/-- Add one new endpoint at the left or right of the interval of labels.
The old labels all move by the same offset, so their differences are preserved. -/
private theorem extendEnds {V : Type} (f : ℕ → V) (m : ℕ) (edge : Sym2 V)
    (share : ∃ v, v ∈ edge ∧ v ∈ s(f 0, f m)) :
    ∃ (g : ℕ → V) (offset : ℕ), offset ≤ 1 ∧
      (∀ j ≤ m, g (offset + j) = f j) ∧ s(g 0, g (m + 1)) = edge := by
  obtain ⟨v, hv, he⟩ := share
  obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hv
  rcases Sym2.mem_iff.mp he with rfl | rfl
  · let g (i : ℕ) := if i ≤ m then f i else w
    refine ⟨g, 0, by decide, fun j hj => ?_, ?_⟩
    · simp [g, hj]
    · simp [g, hw]
  · let g (i : ℕ) := if i = 0 then w else f (i - 1)
    refine ⟨g, 1, by decide, fun j _ => ?_, ?_⟩
    · simp [g, show 1 + j - 1 = j by omega]
    · simp [g, hw, Sym2.eq_swap]

/-- The ith edge in an ordered chain of m edges is represented by two
labels at distance m - i. At each step the first edge occupies both extremes. -/
private theorem placeEdges {V : Type} (n : ℕ) (E : ℕ → Sym2 V)
    (link : ∀ i < n, ∃ v, v ∈ E i ∧ v ∈ E (i + 1)) :
    ∃ f : ℕ → V, s(f 0, f (n + 1)) = E 0 ∧
      ∀ i < n + 1, ∃ j r : ℕ, j + r ≤ n + 1 ∧ i + r = n + 1 ∧
        s(f j, f (j + r)) = E i := by
  induction n generalizing E with
  | zero =>
    obtain ⟨a, b, hab⟩ : ∃ a b, s(a, b) = E 0 := by
      induction E 0 using Sym2.ind with | h a b => exact ⟨a, b, rfl⟩
    let f (i : ℕ) := if i = 0 then a else b
    have h : s(f 0, f 1) = E 0 := by simpa [f] using hab
    refine ⟨f, h, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    exact ⟨0, 1, by decide, rfl, h⟩
  | succ n ih =>
    obtain ⟨f, first, rest⟩ := ih (fun i => E (i + 1)) (fun i hi => link (i + 1) (by omega))
    obtain ⟨v, h₀, h₁⟩ := link 0 (by omega)
    obtain ⟨g, o, ho, keep, ends⟩ := extendEnds f (n + 1) (E 0)
      ⟨v, h₀, first ▸ h₁⟩
    refine ⟨g, ends, ?_⟩
    intro i hi
    cases i with
    | zero => exact ⟨0, n + 2, by omega, by omega, by simpa using ends⟩
    | succ i =>
      obtain ⟨j, r, hpos, hr, hpair⟩ := rest i (by omega)
      refine ⟨o + j, r, by omega, by omega, ?_⟩
      rw [Nat.add_assoc, keep j (by omega), keep (j + r) hpos]
      exact hpair

theorem OMA.solution : OMA.R_KotzigConjecture_kotzig_conjecture_R2.H1 := by
  classical
  intro V _ G tree k hk order
  let : Fintype V := Fintype.ofFinite V
  have card : Fintype.card V = k + 1 := by
    have h := (SimpleGraph.isTree_iff_connected_and_card.mp tree).2
    rw [← Nat.card_eq_fintype_card]
    exact h.symm.trans (congrArg (· + 1) (show Nat.card G.edgeSet = k from hk))
  cases k with
  | zero =>
    refine ⟨(Fintype.equivOfCardEq (β := Fin 1) (by simpa using card)).toEmbedding, ?_⟩
    omega
  | succ m =>
    obtain ⟨enum, consecutive⟩ := order
    let E (i : ℕ) : Sym2 V := (enum ⟨i % (m + 1), Nat.mod_lt _ (by omega)⟩).val
    have atIndex (i : ℕ) (hi : i < m + 1) : E i = (enum ⟨i, hi⟩).val := by
      simp [E, Nat.mod_eq_of_lt hi]
    have link (i : ℕ) (hi : i < m) : ∃ v, v ∈ E i ∧ v ∈ E (i + 1) := by
      rw [atIndex i (by omega), atIndex (i + 1) (by omega)]
      exact consecutive _ _ rfl
    obtain ⟨f, _, cover⟩ := placeEdges m E link
    let pos (i : Fin (m + 2)) := f i.val
    have edgeAt (i : Fin (m + 1)) : ∃ a b : Fin (m + 2),
        i.val + b.val = m + 1 + a.val ∧ s(pos a, pos b) = (enum i).val := by
      obtain ⟨j, r, hj, hr, hpair⟩ := cover i.val i.isLt
      exact ⟨⟨j, by omega⟩, ⟨j + r, by omega⟩, by dsimp; omega,
        hpair.trans (atIndex i.val i.isLt)⟩
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have onto : Function.Surjective pos := by
      intro v
      obtain ⟨w, hvw⟩ := tree.connected.preconnected.exists_adj_of_nontrivial v
      let e : G.edgeSet := ⟨s(v, w), hvw⟩
      obtain ⟨a, b, _, hab⟩ := edgeAt (enum.symm e)
      have he : s(pos a, pos b) = s(v, w) :=
        hab.trans (congrArg Subtype.val (enum.apply_symm_apply e))
      have member : v ∈ s(pos a, pos b) := he ▸ Sym2.mem_mk_left v w
      rcases Sym2.mem_iff.mp member with h | h
      · exact ⟨a, h.symm⟩
      · exact ⟨b, h.symm⟩
    -- Every vertex occurs. The tree has exactly one more vertex than edges,
    -- so the assignment of vertices to labels is also injective.
    let e := Equiv.ofBijective pos ((Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨onto, by rw [Fintype.card_fin]; exact card.symm⟩)
    refine ⟨e.symm.toEmbedding, ?_⟩
    intro r hr hrm
    let i : Fin (m + 1) := ⟨m + 1 - r, by omega⟩
    obtain ⟨a, b, hgap, hpair⟩ := edgeAt i
    have hadj : G.Adj (pos a) (pos b) := by
      change s(pos a, pos b) ∈ G.edgeSet
      rw [hpair]
      exact (enum i).property
    refine ⟨e a, e b, hadj, ?_⟩
    change (e.symm (e a)).val + r = (e.symm (e b)).val
    rw [e.symm_apply_apply, e.symm_apply_apply]
    dsimp [i] at hgap
    omega
