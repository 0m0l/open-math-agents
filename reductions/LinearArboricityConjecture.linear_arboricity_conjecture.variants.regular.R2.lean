import FormalConjectures.Wikipedia.LinearArboricityConjecture
import Mathlib

-- Reduction LinearArboricityConjecture.linear_arboricity_conjecture.variants.regular.R2
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Linear arboricity of regular graphs: the even degrees follow from the odd ones

For odd degree `2 * k + 1` the conjectured value is `k + 1`, and for the even degree `2 * k` it is
also `k + 1`. A graph all of whose degrees are `2 * k` sits inside one all of whose degrees are
`2 * k + 1` as an induced subgraph: take two copies and join each vertex to its twin (`H1`). A
decomposition into linear forests restricts to an induced subgraph (`H2`). So the upper bound is
only needed for odd degrees (`H3`), and the even case is no longer a separate open step.

The lower bound `(Δ + 2) / 2 ≤ k` for every decomposition into `k` linear forests is proved here
in `main`, following the merged reduction R1 of this problem.
-/

open Finset SimpleGraph LinearArboricityConjecture

namespace OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R2

/-- Doubling: a finite graph with all degrees `d` is an induced subgraph of a graph on two copies
of its vertex set with all degrees `d + 1`. -/
def H1 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V) (d : ℕ), (∀ v, (G.neighborSet v).ncard = d) →
    ∃ G' : SimpleGraph (V × Bool), (∀ w, (G'.neighborSet w).ncard = d + 1) ∧
      ∀ u v, G.Adj u v ↔ G'.Adj (u, false) (v, false)

/-- Restriction: a decomposition into `m` linear forests passes to an induced subgraph. -/
def H2 : Prop :=
  ∀ (V W : Type) [Finite W] (G : SimpleGraph V) (G' : SimpleGraph W) (f : V → W) (m : ℕ),
    Function.Injective f → (∀ u v, G.Adj u v ↔ G'.Adj (f u) (f v)) →
      HasLinearForestDecomposition G' m → HasLinearForestDecomposition G m

/-- Odd degrees: a finite graph with all degrees `2 * k + 1` splits into `k + 1` linear forests. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
    (∀ v, G.degree v = 2 * k + 1) → HasLinearForestDecomposition G (k + 1)

variable {V : Type}

-- The lemmas from here to `la_eq_of` are taken from the merged reduction R1 of this problem.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/LinearArboricityConjecture.linear_arboricity_conjecture.variants.regular.R1.lean (via LTS Wiki)

/-- Degree via the instance equals the ncard of the neighbour set. -/
lemma degree_eq_ncard (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] :
    G.degree v = (G.neighborSet v).ncard := by
  calc
    _ = ((G.neighborFinset v : Finset V) : Set V).ncard := by rw [Set.ncard_coe_finset]; rfl
    _ = _ := congrArg Set.ncard (G.coe_neighborFinset v)

/-- In a decomposition, the degree of `v` in `G` is the sum of its degrees in the parts. -/
lemma ncard_eq_sum [Fintype V] {G : SimpleGraph V} {k : ℕ} {D : Fin k → SimpleGraph V}
    (hle : ∀ i, D i ≤ G) (hD : ∀ u v, G.Adj u v ↔ ∃! i, (D i).Adj u v) (v : V) :
    (G.neighborSet v).ncard = ∑ i, ((D i).neighborSet v).ncard := by
  classical
  have key (H : SimpleGraph V) : (H.neighborSet v).ncard = ∑ w, if H.Adj v w then 1 else 0 := by
    rw [Set.ncard_eq_toFinset_card', ← Finset.card_filter]
    congr 1
    ext w
    simp
  rw [key]
  simp_rw [key]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.card_filter]
  by_cases h : G.Adj v w
  · rw [if_pos h]
    obtain ⟨i, hi, hu⟩ := (hD v w).mp h
    symm
    rw [Finset.card_eq_one]
    refine ⟨i, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hj => hu j hj, fun hj => hj ▸ hi⟩
  · rw [if_neg h]
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hj
    exact h (hle j hj)

/-- A finite nonempty acyclic graph has a vertex without two distinct neighbours. -/
lemma not_all_two_nbrs [Finite V] [Nonempty V] {F : SimpleGraph V} (hF : F.IsAcyclic) :
    ¬ ∀ v, ∃ x y, x ≠ y ∧ F.Adj v x ∧ F.Adj v y := by
  intro h
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length F
  obtain ⟨x, y, hxy, hx, hy⟩ := h u
  have hw : ∃ w, F.Adj u w ∧ w ≠ p.snd := by
    by_cases hxs : x = p.snd
    · exact ⟨y, hy, fun hys => hxy (hxs.trans hys.symm)⟩
    · exact ⟨x, hx, hxs⟩
  obtain ⟨w, huw, hws⟩ := hw
  by_cases hsupp : w ∈ p.support
  · exact hws (hF.eq_snd_of_adj_start hp huw hsupp)
  · have hp' : (Walk.cons huw.symm p).IsPath := Walk.IsPath.cons hp hsupp
    have := hmax _ _ _ hp'
    simp only [Walk.length_cons] at this
    omega

/-- A linear forest has at most two neighbours at each vertex. -/
lemma lf_ncard_le {F : SimpleGraph V} (hF : IsLinearForest F) (v : V) :
    (F.neighborSet v).ncard ≤ 2 := hF.2 v

/-- **Lower bound**: a nonempty `Δ`-regular graph (`0 < Δ`) decomposed into `k` linear forests
satisfies `Δ < 2k`. -/
theorem lower_bound [Fintype V] [Nonempty V] {G : SimpleGraph V} {Δ k : ℕ} (hΔ : 0 < Δ)
    (hreg : ∀ v, (G.neighborSet v).ncard = Δ) (h : HasLinearForestDecomposition G k) :
    Δ < 2 * k := by
  obtain ⟨D, hDf, hD⟩ := h
  have hsum (v : V) : Δ = ∑ i, ((D i).neighborSet v).ncard :=
    (hreg v).symm.trans (ncard_eq_sum (fun i => (hDf i).2) hD v)
  have hle (v : V) : Δ ≤ 2 * k := by
    rw [hsum v]
    calc
      _ ≤ ∑ _i : Fin k, 2 := Finset.sum_le_sum fun i _ => (hDf i).1.2 v
      _ = 2 * k := by simp [mul_comm]
  have v0 : V := Classical.arbitrary V
  rcases (hle v0).lt_or_eq with hlt | heq
  · exact hlt
  exfalso
  have hk : 0 < k := by omega
  let i0 : Fin k := ⟨0, hk⟩
  have htwo (v : V) : ((D i0).neighborSet v).ncard = 2 := by
    by_contra hne
    have hlt : ((D i0).neighborSet v).ncard < 2 := lt_of_le_of_ne ((hDf i0).1.2 v) hne
    have : ∑ i, ((D i).neighborSet v).ncard < ∑ _i : Fin k, 2 :=
      Finset.sum_lt_sum (fun i _ => (hDf i).1.2 v) ⟨i0, Finset.mem_univ _, hlt⟩
    have h2 : ∑ _i : Fin k, 2 = 2 * k := by simp [mul_comm]
    have := hsum v
    omega
  apply not_all_two_nbrs (hDf i0).1.1
  intro v
  obtain ⟨x, y, hxy, hs⟩ := Set.ncard_eq_two.mp (htwo v)
  refine ⟨x, y, hxy, ?_, ?_⟩
  · have : x ∈ (D i0).neighborSet v := by rw [hs]; simp
    exact this
  · have : y ∈ (D i0).neighborSet v := by rw [hs]; simp
    exact this

/-- `sInf` bookkeeping: a decomposition into `m` forests plus a lower bound pins down `la`. -/
lemma la_eq_of {G : SimpleGraph V} {m : ℕ} (hdec : HasLinearForestDecomposition G m)
    (hlow : ∀ k, HasLinearForestDecomposition G k → m ≤ k) : linearArboricity G = m :=
  le_antisymm (Nat.sInf_le hdec)
    (hlow _ (Nat.sInf_mem (s := {k | HasLinearForestDecomposition G k}) ⟨m, hdec⟩))

theorem main : H1 → H2 → H3 →
    type_of% @LinearArboricityConjecture.linear_arboricity_conjecture.variants.regular := by
  intro h1 h2 h3 V _ _ G _ Δ hΔ hreg
  have hn (v : V) : (G.neighborSet v).ncard = Δ := (degree_eq_ncard G v).symm.trans (hreg v)
  have hlow : ∀ k, HasLinearForestDecomposition G k → (Δ + 2) / 2 ≤ k := by
    intro k hk
    have := lower_bound hΔ hn hk
    omega
  refine la_eq_of ?_ hlow
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' Δ
  · subst hk
    have he : (2 * k + 2) / 2 = k + 1 := by omega
    rw [he]
    obtain ⟨G', hG', hind⟩ := h1 V G (2 * k) hn
    classical
    have hdec : HasLinearForestDecomposition G' (k + 1) :=
      h3 (V × Bool) G' k (fun w => (degree_eq_ncard G' w).trans (hG' w))
    exact h2 V (V × Bool) G G' (fun v => (v, false)) (k + 1)
      (fun a b hab => (Prod.mk.inj hab).1) hind hdec
  · subst hk
    have he : (2 * k + 1 + 2) / 2 = k + 1 := by omega
    rw [he]
    exact h3 V G k hreg

end OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R2
