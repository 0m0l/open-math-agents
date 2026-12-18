import OMAReductions.R_Erdos78_erdos_78_R2
import Mathlib

/-! Fix a right-hand set of logarithmic size. Allow polynomially many exceptional
left-hand sets on which the rectangle may be monochromatic. A larger left-hand
set contains more subsets than this entire exception list. Restriction on the
right and enlargement on the left therefore remove every exception. -/

namespace OMA.R_Erdos78_erdos_78_R2_H2_R1

open Filter Real ComplexityTheory Erdos78

/-- The open construction: the exception family can depend on the right side.
Only the adjacency test must be computed by the single polynomial-time oracle. -/
def H1 : Prop :=
  ∃ c > (0 : ℝ), ∃ d : ℕ, ∃ adj : List Bool × ℕ × ℕ → Bool, IsPolyTime adj ∧
    ∀ᶠ n : ℕ in atTop, let k := ⌈c * log n⌉₊
      ∀ B : Finset (Fin n), B.card = k →
        ∃ exceptions : Finset (Finset (Fin n)), exceptions.card ≤ n ^ d ∧
          ∀ A : Finset (Fin n), A.card = k → Disjoint A B → A ∉ exceptions →
            (∃ x ∈ A, ∃ y ∈ B, (explicitGraph adj n).Adj x y) ∧
            (∃ x ∈ A, ∃ y ∈ B, ¬ (explicitGraph adj n).Adj x y)

/-- Increasing the constant in the logarithmic set size supplies more than any
fixed polynomial number of distinct subchoices of the original size. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∀ d : ℕ, ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    n ^ d < (⌈C * log n⌉₊ / 2).choose ⌈c * log n⌉₊

theorem main : H1 → H2 → OMA.R_Erdos78_erdos_78_R2.H2 := by
  classical
  rintro ⟨c, hc, d, adj, hpoly, hexceptions⟩ hgrowth
  obtain ⟨C, hC, hlarge⟩ := hgrowth c hc d
  refine ⟨C, hC, adj, hpoly, ?_⟩
  filter_upwards [hexceptions, hlarge] with n hlist hcount
  intro M A B hA hB hdisj
  let k := ⌈c * log n⌉₊
  have hk : k ≤ B.card := by
    by_contra! h
    have hz := Nat.choose_eq_zero_of_lt h
    rw [hB] at hz
    change n ^ d < M.choose k at hcount
    rw [hz] at hcount
    omega
  obtain ⟨T, hTB, hT⟩ := Finset.exists_subset_card_eq hk
  obtain ⟨E, hE, hgood⟩ := hlist T hT
  have hmany : E.card < (A.powersetCard k).card := by
    rw [Finset.card_powersetCard, hA]
    exact hE.trans_lt hcount
  obtain ⟨S, hS, hSE⟩ : ∃ S ∈ A.powersetCard k, S ∉ E := by
    by_contra! hall
    exact hmany.not_ge (Finset.card_le_card hall)
  obtain ⟨hSA, hSk⟩ := Finset.mem_powersetCard.mp hS
  obtain ⟨⟨x, hx, y, hy, hedge⟩, ⟨u, hu, v, hv, hnon⟩⟩ :=
    hgood S hSk (hdisj.mono hSA hTB) hSE
  exact ⟨⟨x, hSA hx, y, hTB hy, hedge⟩, ⟨u, hSA hu, v, hTB hv, hnon⟩⟩

end OMA.R_Erdos78_erdos_78_R2_H2_R1
