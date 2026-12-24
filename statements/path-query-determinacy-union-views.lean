import Mathlib

/-!
# Is determinacy of a path query by unions of path queries decidable for every length?

Source: https://drops.dagstuhl.de/storage/00lipics/lipics-vol031-icdt2015/LIPIcs.ICDT.2015.44/LIPIcs.ICDT.2015.44.pdf
Credit: @nlhoahiep

Question, as the problem states it: "On a finite directed graph, the path query qₖ returns the pairs
(u,v) joined by a walk with exactly k edges, and for a finite set S of lengths the query q_S returns
the pairs joined by a walk whose length is in S. A list of such views q_{S₁},…,q_{Sₙ} determines qₖ
if any two finite graphs on which every view returns the same pairs also give the same answer to qₖ.
Given S₁,…,Sₙ and k (all lengths ≥ 1), is it decidable whether the views determine qₖ?"

Conventions:
* A finite directed graph is an edge relation `E : Fin m → Fin m → Prop` on `Fin m` vertices;
  `Walk E ℓ u v` says some walk of exactly `ℓ` edges joins `u` to `v`.
* `query E S u v` is `q_S`: a walk whose length lies in `S` joins `u` to `v`. Views and `qₖ` are
  compared on two graphs through a bijection of their vertex sets (the graphs are "the same pairs"
  up to naming), so `Determines` quantifies over graphs on `Fin m` for every `m` and asks: if the
  views agree on `E` and `F`, so does `qₖ`.
* The lengths are given as lists of positive naturals. "Is it decidable" is: some computable
  function of the views and `k` decides determinacy (lists of naturals are `Primcodable`).

`main` states the positive answer. Its negation (no such algorithm) is the negative answer.
-/

namespace OMA.S_path_query_determinacy_union_views

/-- A walk of exactly `ℓ` edges from `u` to `v`. -/
def Walk {m : ℕ} (E : Fin m → Fin m → Prop) : ℕ → Fin m → Fin m → Prop
  | 0, u, v => u = v
  | ℓ + 1, u, v => ∃ w, E u w ∧ Walk E ℓ w v

/-- The query `q_S`: a walk whose length lies in `S` joins `u` to `v`. -/
def query {m : ℕ} (E : Fin m → Fin m → Prop) (S : List ℕ) (u v : Fin m) : Prop :=
  ∃ ℓ ∈ S, Walk E ℓ u v

/-- The views `q_{S₁}, …, q_{Sₙ}` determine `q_k`. -/
def Determines (Ss : List (List ℕ)) (k : ℕ) : Prop :=
  ∀ (m : ℕ) (E F : Fin m → Fin m → Prop),
    (∀ S ∈ Ss, ∀ u v, query E S u v ↔ query F S u v) →
      ∀ u v, Walk E k u v ↔ Walk F k u v

/-- Determinacy of a path query by unions of path queries is decidable. -/
theorem main : ∃ d : List (List ℕ) × ℕ → Bool, Computable d ∧
    ∀ (Ss : List (List ℕ)) (k : ℕ), (∀ S ∈ Ss, ∀ ℓ ∈ S, 1 ≤ ℓ) → 1 ≤ k →
      (d (Ss, k) = true ↔ Determines Ss k) := by
  sorry

end OMA.S_path_query_determinacy_union_views
