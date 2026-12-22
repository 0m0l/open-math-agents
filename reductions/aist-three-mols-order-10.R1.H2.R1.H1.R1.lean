import OMAReductions.R_aist_three_mols_order_10_R1_H2_R1
import Mathlib

/-!
# Three MOLS of Order 10 via `(5, 100, 4)_10` MDS Codes and Strength-2 Orthogonal Arrays

Refines `aist-three-mols-order-10.R1.H2.R1.H1` by proving unconditionally the Singleton-bound
coding-theory theorem: every 10-ary code of length `5`, size `100`, and minimum Hamming distance
at least `4` (a `(5, 100, 4)_10` MDS code) is an orthogonal array `OA(100, 5, 10, 2)` — every pair
of distinct coordinates maps the `100` codewords bijectively onto `Fin 10 × Fin 10`.

This decomposes the open existence question into:
- `H1`: existence of a `(5, 100, 4)_10` MDS code (with minimum Hamming distance `≥ 4`),
- `H2`: the design-to-coloring bridge converting an `OA(100, 5, 10, 2)` into an orthogonal pair
  `(A, B)` with the required two-cells-per-row remainder and `8`-to-`10` conflict-graph coloring.
-/

namespace OMA.R_aist_three_mols_order_10_R1_H2_R1_H1_R1

open OMA.S_aist_three_mols_order_10 SimpleGraph

/-- Unconditional Singleton-bound theorem: every `(5, 100, 4)_10` MDS code is a strength-2
orthogonal array `OA(100, 5, 10, 2)`. -/
private lemma mds_code_is_OA100 (C : Fin 100 → Fin 5 → Fin 10)
    (hC : ∀ u v : Fin 100, u ≠ v → 4 ≤ (Finset.univ.filter fun j : Fin 5 => C u j ≠ C v j).card) :
    ∀ i j : Fin 5, i ≠ j → Function.Bijective (fun u : Fin 100 => (C u i, C u j)) := by
  intro i j hij
  have hinj : Function.Injective (fun u : Fin 100 => (C u i, C u j)) := by
    intro u v huv
    by_contra hne
    have hi : C u i = C v i := congrArg Prod.fst huv
    have hj : C u j = C v j := congrArg Prod.snd huv
    have hdist : 4 ≤ (Finset.univ.filter fun k : Fin 5 => C u k ≠ C v k).card := hC u v hne
    let S : Finset (Fin 5) := Finset.univ.filter fun k : Fin 5 => C u k ≠ C v k
    have hsub : S ⊆ Finset.univ \ {i, j} := by
      intro k hk
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ k, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      have hkne : C u k ≠ C v k := (Finset.mem_filter.mp hk).2
      exact ⟨fun hki => hkne (hki ▸ hi), fun hkj => hkne (hkj ▸ hj)⟩
    have hcard_le : S.card ≤ (Finset.univ \ ({i, j} : Finset (Fin 5))).card :=
      Finset.card_le_card hsub
    have hpair : ({i, j} : Finset (Fin 5)).card = 2 := Finset.card_pair hij
    have hsdiff : (Finset.univ \ ({i, j} : Finset (Fin 5))).card = 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, hpair]
    change 4 ≤ S.card at hdist
    omega
  have hcard : Fintype.card (Fin 100) = Fintype.card (Fin 10 × Fin 10) := by
    simp
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

/-- Open coding-theory core: existence of a `(5, 100, 4)_10` MDS code (Singleton-bound tight). -/
def H1 : Prop :=
  ∃ C : Fin 100 → Fin 5 → Fin 10,
    ∀ u v : Fin 100, u ≠ v → 4 ≤ (Finset.univ.filter fun j : Fin 5 => C u j ≠ C v j).card

/-- Design-to-coloring bridge: every strength-2 orthogonal array `OA(100, 5, 10, 2)` yields
an orthogonal pair `(A, B)` of order-10 Latin squares with a two-cells-per-row remainder and
an `8`-to-`10` conflict-graph coloring extension. -/
def H2 : Prop :=
  ∀ C : Fin 100 → Fin 5 → Fin 10,
    (∀ i j : Fin 5, i ≠ j → Function.Bijective (fun u : Fin 100 => (C u i, C u j))) →
    ∃ (A B : Fin 10 → Fin 10 → Fin 10) (G : SimpleGraph (Fin 10 × Fin 10))
      (D : Set (Fin 10 × Fin 10)),
      IsLatin A ∧ IsLatin B ∧ Orthogonal A B ∧
      (∀ x y, G.Adj x y ↔ x ≠ y ∧ (x.1 = y.1 ∨ x.2 = y.2 ∨
        A x.1 x.2 = A y.1 y.2 ∨ B x.1 x.2 = B y.1 y.2)) ∧
      (∀ r, ∃ a b : Fin 10, a ≠ b ∧ ∀ c, (r, c) ∈ D ↔ c = a ∨ c = b) ∧
      ∃ f : (G.induce Dᶜ).Coloring (Fin 8),
        ∃ F : G.Coloring (Fin 10),
          (∀ v : (Dᶜ : Set (Fin 10 × Fin 10)), F v.1 = Fin.castAdd 2 (f v)) ∧
          (∀ v : D, 8 ≤ (F v.1).val)

theorem main : H1 → H2 → OMA.R_aist_three_mols_order_10_R1_H2_R1.H1 := by
  rintro ⟨C, hC⟩ hbridge
  exact hbridge C (mds_code_is_OA100 C hC)

end OMA.R_aist_three_mols_order_10_R1_H2_R1_H1_R1
