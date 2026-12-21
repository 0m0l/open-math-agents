import OMAReductions.R_Erdos78_erdos_78_R2_H2_R1
import Mathlib

/-! Separate the construction of a polynomial-size, efficiently tested seed family from
the polynomial-time compiler that searches it. For each right-hand set the two
common-colour neighborhoods certify an upper bound on all exceptional left-hand sets. -/

namespace OMA.R_Erdos78_erdos_78_R2_H2_R1_H1_R1

open Filter Real ComplexityTheory Erdos78

open Classical in
/-- Every large order has a passing seed, and each passing seed has a small
common-neighborhood profile for both colours. The tester need not enumerate rectangles. -/
def H1 : Prop :=
  ∃ c > (0 : ℝ), ∃ d e : ℕ, ∃ test : List Bool × ℕ → Bool,
    ∃ decode : ℕ × (List Bool × ℕ × ℕ) → Bool,
      IsPolyTime test ∧ IsPolyTime decode ∧
      ∀ᶠ n : ℕ in atTop,
        (∃ q < n ^ e, test (List.replicate n true, q) = true) ∧
        ∀ q < n ^ e, test (List.replicate n true, q) = true →
          let G := explicitGraph (fun p => decode (q, p)) n
          let k := ⌈c * log n⌉₊
          ∀ B : Finset (Fin n), B.card = k →
            let positive := Finset.univ.filter (fun x => x ∉ B ∧ ∀ y ∈ B, G.Adj x y)
            let negative := Finset.univ.filter (fun x => x ∉ B ∧ ∀ y ∈ B, ¬ G.Adj x y)
            positive.card.choose k + negative.card.choose k ≤ n ^ d

/-- A bounded search in the unary order gives one oracle. A single passing seed
must account for every edge evaluation at that order. -/
def H2 : Prop :=
  ∀ (e : ℕ) (test : List Bool × ℕ → Bool)
    (decode : ℕ × (List Bool × ℕ × ℕ) → Bool),
    IsPolyTime test → IsPolyTime decode →
    ∃ adj : List Bool × ℕ × ℕ → Bool, IsPolyTime adj ∧
      ∀ n : ℕ, (∃ q < n ^ e, test (List.replicate n true, q) = true) →
        ∃ q < n ^ e, test (List.replicate n true, q) = true ∧
          ∀ u v : ℕ, adj (List.replicate n true, u, v) =
            decode (q, (List.replicate n true, u, v))

theorem main : H1 → H2 → OMA.R_Erdos78_erdos_78_R2_H2_R1.H1 := by
  classical
  rintro ⟨c, hc, d, e, test, decode, htest, hdecode, hlarge⟩ hcompiler
  obtain ⟨adj, hadj, hchoose⟩ := hcompiler e test decode htest hdecode
  refine ⟨c, hc, d, adj, hadj, ?_⟩
  filter_upwards [hlarge] with n hn
  obtain ⟨q, hq, hpass, hEval⟩ := hchoose n hn.1
  let G := explicitGraph (fun p => decode (q, p)) n
  let k := ⌈c * log n⌉₊
  change ∀ B : Finset (Fin n), B.card = k →
    ∃ exceptions : Finset (Finset (Fin n)), exceptions.card ≤ n ^ d ∧
      ∀ A : Finset (Fin n), A.card = k → Disjoint A B → A ∉ exceptions →
        (∃ x ∈ A, ∃ y ∈ B, (explicitGraph adj n).Adj x y) ∧
        (∃ x ∈ A, ∃ y ∈ B, ¬ (explicitGraph adj n).Adj x y)
  intro B hB
  let positive := Finset.univ.filter (fun x => x ∉ B ∧ ∀ y ∈ B, G.Adj x y)
  let negative := Finset.univ.filter (fun x => x ∉ B ∧ ∀ y ∈ B, ¬ G.Adj x y)
  let exceptions := positive.powersetCard k ∪ negative.powersetCard k
  have hprofile : positive.card.choose k + negative.card.choose k ≤ n ^ d :=
    hn.2 q hq hpass B hB
  have hcard : exceptions.card ≤ n ^ d := by
    dsimp [exceptions]
    calc
      _ ≤ (positive.powersetCard k).card + (negative.powersetCard k).card :=
        Finset.card_union_le _ _
      _ = positive.card.choose k + negative.card.choose k := by
        rw [Finset.card_powersetCard, Finset.card_powersetCard]
      _ ≤ n ^ d := hprofile
  have hagree (x y : Fin n) : (explicitGraph adj n).Adj x y ↔ G.Adj x y := by
    simp only [G, explicitGraph, SimpleGraph.fromRel_adj, hEval]
  refine ⟨exceptions, hcard, ?_⟩
  intro A hA hdisj hnot
  constructor
  · by_contra hmiss
    have hsub : A ⊆ negative := by
      intro x hx
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdisj hx, ?_⟩
      intro y hy hxy
      exact hmiss ⟨x, hx, y, hy, (hagree x y).2 hxy⟩
    have hmem : A ∈ negative.powersetCard k := Finset.mem_powersetCard.mpr ⟨hsub, hA⟩
    exact hnot (Finset.mem_union.mpr (Or.inr hmem))
  · by_contra hmiss
    have hsub : A ⊆ positive := by
      intro x hx
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdisj hx, ?_⟩
      intro y hy
      by_contra hxy
      exact hmiss ⟨x, hx, y, hy, fun hadjXY => hxy ((hagree x y).1 hadjXY)⟩
    have hmem : A ∈ positive.powersetCard k := Finset.mem_powersetCard.mpr ⟨hsub, hA⟩
    exact hnot (Finset.mem_union.mpr (Or.inl hmem))

end OMA.R_Erdos78_erdos_78_R2_H2_R1_H1_R1
