import OMAReductions.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1_H2_R1_H2_R1

-- Step Erdos560.erdos_560.variants.conlon_fox_wigderson.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos560.erdos_560.variants.conlon_fox_wigderson.R1.H2.R1.H2.R1
-- Credit: @Cameron-Lyons

/-!
Finite Ramsey existence for the complete bipartite graph `K_{n,n}` in two colours: a known
result, formalized. It is the existence half behind the upper bound of Erdős, Faudree, Rousseau
and Schelp (1978) and of Nešetřil and Rödl (1978); no bound on the size of the host is claimed.

The host is `K_{2n,b}` with `b` larger than `n` times the number of pairs
(colour, injection of `Fin n` into the `2n` left vertices).
* Majority: a right vertex `v` sees the `2n` left vertices in two colours, so one colour class
  has at least `n` elements; this gives a pair `p v` = (colour, injection) that is monochromatic
  at `v`.
* Pigeonhole: more than `n` right vertices share one pair `(c, g)`.
* The image of `g` and `n` of those right vertices span a copy of `K_{n,n}` all of whose edges
  have colour `c`: it lies in `R` if `c` holds and in `F \ R` otherwise.
The case `n = 0` is covered by the same argument.

Reused from the accepted proof of Erdos560.erdos_560.variants.upper_bound in this repository
(proofs/Erdos560.erdos_560.variants.upper_bound.lean, current version committed by Vigants as
84b529102fd9, after earlier versions by Yusuke Hayashi, futurum-dev and Michael Bisbjerg): the
complete bipartite host moved to `Fin` by `overFinIso`, colours as `Prop`, and the shape of the
final copy `e ∘ Sum.map g t`. Different here: a plain majority count replaces the Jensen count,
and the pigeonhole runs over the right vertices themselves.
-/

open SimpleGraph

theorem OMA.solution : OMA.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1_H2_R1_H2_R1.H1 := by
  classical
  intro n
  obtain ⟨b, hb⟩ : ∃ b : ℕ, Fintype.card (Prop × (Fin n ↪ Fin (2 * n))) * n < b :=
    ⟨_, Nat.lt_succ_self _⟩
  let e := (completeBipartiteGraph (Fin (2 * n)) (Fin b)).overFinIso rfl
  refine ⟨Fintype.card (Fin (2 * n) ⊕ Fin b),
    (completeBipartiteGraph (Fin (2 * n)) (Fin b)).overFin rfl, fun R _ => ?_⟩
  -- majority: every right vertex has a monochromatic injection of `Fin n` into the left side
  have key : ∀ v : Fin b, ∃ p : Prop × (Fin n ↪ Fin (2 * n)),
      ∀ i, R.Adj (e (.inl (p.2 i))) (e (.inr v)) ↔ p.1 := by
    intro v
    let S : Finset (Fin (2 * n)) := Finset.univ.filter fun u => R.Adj (e (.inl u)) (e (.inr v))
    have hS : S.card + Sᶜ.card = 2 * n := by
      rw [Finset.card_add_card_compl, Fintype.card_fin]
    rcases le_total n S.card with h | h
    · obtain ⟨g, hg⟩ := Function.Embedding.exists_of_card_le_finset
        ((Fintype.card_fin n).trans_le h)
      refine ⟨(True, g), fun i => ?_⟩
      have := hg ⟨i, rfl⟩
      simpa [S] using this
    · obtain ⟨g, hg⟩ := Function.Embedding.exists_of_card_le_finset
        ((Fintype.card_fin n).trans_le (by omega : n ≤ Sᶜ.card))
      refine ⟨(False, g), fun i => ?_⟩
      have := hg ⟨i, rfl⟩
      simpa [S] using this
  choose p hp using key
  -- pigeonhole: more than `n` right vertices share the same pair `(c, g)`
  obtain ⟨⟨c, g⟩, hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (n := n) p
    (by simpa using hb)
  obtain ⟨t, ht⟩ := Function.Embedding.exists_of_card_le_finset
    ((Fintype.card_fin n).trans_le hy.le)
  have hk : ∀ i j, R.Adj (e (.inl (g i))) (e (.inr (t j))) ↔ c := by
    intro i j
    have h1 : p (t j) = (c, g) := (Finset.mem_filter.1 (ht ⟨j, rfl⟩)).2
    have h2 := hp (t j) i
    rw [h1] at h2
    exact h2
  -- the copy of `K_{n,n}`, in `R` when `c` holds and in `F \ R` otherwise
  by_cases hc : c
  · left
    refine ⟨⟨⟨e ∘ Sum.map g t, ?_⟩, e.injective.comp (g.injective.sumMap t.injective)⟩⟩
    rintro (i | i) (j | j) <;> simp [hk, hc, R.adj_comm (e (.inr _)) (e (.inl _))]
  · right
    refine ⟨⟨⟨e ∘ Sum.map g t, ?_⟩, e.injective.comp (g.injective.sumMap t.injective)⟩⟩
    rintro (i | i) (j | j) <;>
      simp [hk, hc, e.map_adj_iff, R.adj_comm (e (.inr _)) (e (.inl _))]
