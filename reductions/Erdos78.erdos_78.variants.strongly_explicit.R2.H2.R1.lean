import OMAReductions.R_Erdos78_erdos_78_variants_strongly_explicit_R2

/-!
A sufficient construction on dyadic orders. A permutation carrying nonedges to edges
lets us work with just cliques. Restricting from the next power of two costs one
unit in the logarithm, accounted for in the construction hypothesis.
-/

open ComplexityTheory Erdos78

namespace OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R2_H2_R1

/-- Binary preprocessing replaces the size by a one followed by its bit-length
in zeros, leaving both vertex labels unchanged. -/
def H1 : Prop :=
  ∀ a : ℕ × ℕ × ℕ → Bool, IsPolyTime a → IsPolyTime (fun x : ℕ × ℕ × ℕ => a (2 ^ (Nat.log 2 x.1 + 1), x.2))

/-- Seek a self-complementary family only at orders 2^(k+1), with a one-sided
forbidden clique size k. The permutation need not be efficiently computable. -/
def H2 : Prop :=
  ∃ a : ℕ × ℕ × ℕ → Bool, IsPolyTime a ∧ ∃ K : ℕ, ∀ k ≥ K,
    let G := stronglyExplicitGraph a (2 ^ (k + 1))
    G.CliqueFree k ∧ ∃ p : Equiv.Perm (Fin (2 ^ (k + 1))),
      ∀ u v, Gᶜ.Adj u v → G.Adj (p u) (p v)

lemma pullback {n d m : ℕ} (F : SimpleGraph (Fin n)) (G : SimpleGraph (Fin d))
    (f : Fin n ↪ Fin d) (hf : ∀ u v, F.Adj u v → G.Adj (f u) (f v))
    (hg : G.CliqueFree m) : F.CliqueFree m := by
  intro s hs
  apply hg (s.map f)
  refine ⟨?_, by rw [Finset.card_map, hs.card_eq]⟩
  intro x hx y hy hxy
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
  exact hf u v (hs.isClique hu hv (fun e => hxy (congrArg f e)))

theorem main : H1 → H2 → OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R2.H2 := by
  rintro hpad ⟨a, ha, K, hK⟩
  let b := fun x : ℕ × ℕ × ℕ => a (2 ^ (Nat.log 2 x.1 + 1), x.2)
  refine ⟨1, le_rfl, b, hpad a ha, 2 ^ K, ?_⟩
  intro n hn m hm
  rw [one_mul] at hm
  let k := Nat.log 2 n
  have hk : K ≤ k := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  obtain ⟨hfree, p, hp⟩ := hK k hk
  let G := stronglyExplicitGraph a (2 ^ (k + 1))
  let F := stronglyExplicitGraph b n
  let e : Fin n ↪ Fin (2 ^ (k + 1)) :=
    Fin.castLEEmb (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have he (u v : Fin n) : F.Adj u v ↔ G.Adj (e u) (e v) := by
    simp only [F, G, stronglyExplicitGraph, SimpleGraph.fromRel_adj, ne_eq,
      e.injective.eq_iff]
    <;> rfl
  have hg : G.CliqueFree m := SimpleGraph.CliqueFree.mono hm hfree
  refine ⟨pullback F G e (fun u v => (he u v).mp) hg, ?_⟩
  apply pullback Fᶜ G (e.trans p.toEmbedding) _ hg
  intro u v huv
  apply hp
  rw [SimpleGraph.compl_adj] at huv ⊢
  exact ⟨fun h => huv.1 (e.injective h), fun h => huv.2 ((he u v).mpr h)⟩

end OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R2_H2_R1
