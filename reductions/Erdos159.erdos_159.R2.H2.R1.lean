import OMAReductions.R_Erdos159_erdos_159_R2

-- Credit: @AmfixXx (Symetria)
-- Dense-core reduction. The original maximum-degree condition is not used:
-- the core bound below would give the stronger unrestricted triangle-free bound.
-- H1 isolates the finite induced-subgraph adapter; H2 isolates the dense case.

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Erdos159_erdos_159_R2_H2_R1

/-- Greedy deletion of a closed neighborhood of size at most d costs
one unit of the independence budget. Induce on the surviving vertices and
relabel them by a finite ordinal. All three forbidden-subgraph conditions
are hereditary under taking an induced subgraph. -/
def H1 : Prop :=
  ∀ (n m d : ℕ) (G : SimpleGraph (Fin m)), 1 ≤ n →
    ¬ (cycleGraph 4).IsContained G → G.CliqueFree 3 →
    ¬ (completeGraph (Fin n)).IsContained Gᶜ →
    ∃ (k : ℕ) (H : SimpleGraph (Fin k)),
      m ≤ k + n * d ∧
      (¬ (cycleGraph 4).IsContained H) ∧ H.CliqueFree 3 ∧
      (¬ (completeGraph (Fin n)).IsContained Hᶜ) ∧
      (∀ v : Fin k, d ≤ (Finset.univ.filter (H.Adj v)).card)

/-- It suffices to obtain a power saving for graphs in which every vertex
has degree at least n^(1-delta), for some fixed positive delta. Unlike
adding an unrelated high-degree star, this condition constrains all vertices
of the surviving graph. -/
def H2 : Prop :=
  ∃ (δ ε A : ℝ), 0 < δ ∧ δ ≤ 1 / 2 ∧
    0 < ε ∧ ε ≤ 1 / 2 ∧ 1 ≤ A ∧
    ∀ (n k : ℕ) (H : SimpleGraph (Fin k)), 1 ≤ n →
      ¬ (cycleGraph 4).IsContained H → H.CliqueFree 3 →
      ¬ (completeGraph (Fin n)).IsContained Hᶜ →
      (∀ v : Fin k, (n : ℝ) ^ (1 - δ) ≤
        ((Finset.univ.filter (H.Adj v)).card : ℝ)) →
      (k : ℝ) ≤ A * (n : ℝ) ^ (2 - ε)

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos159_erdos_159_R2.H2 := by
  classical
  intro hcore hdense
  obtain ⟨δ, ε, A, hδ, hδsmall, hε, hεsmall, hA, hbound⟩ := hdense
  let γ : ℝ := min δ ε
  have hγ : 0 < γ := lt_min hδ hε
  have hγδ : γ ≤ δ := min_le_left _ _
  have hγε : γ ≤ ε := min_le_right _ _
  refine ⟨γ, A + 2, hγ, by linarith, ?_⟩
  intro n m G hn hC4 hC3 hind _hmax
  let x : ℝ := n
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast hn
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hp : 1 ≤ x ^ (1 - δ) := Real.one_le_rpow hx (by linarith)
  let d : ℕ := ⌈x ^ (1 - δ)⌉₊
  have hdc : x ^ (1 - δ) ≤ (d : ℝ) := Nat.le_ceil _
  have hdu : (d : ℝ) ≤ 2 * x ^ (1 - δ) := by
    have ht : (d : ℝ) < x ^ (1 - δ) + 1 :=
      Nat.ceil_lt_add_one (le_trans zero_le_one hp)
    linarith
  obtain ⟨k, H, hk, hH4, hH3, hHi, hmin⟩ := hcore n m d G hn hC4 hC3 hind
  have hmind (v : Fin k) : x ^ (1 - δ) ≤
      ((Finset.univ.filter (H.Adj v)).card : ℝ) :=
    hdc.trans (by exact_mod_cast hmin v)
  have hkbound : (k : ℝ) ≤ A * x ^ (2 - ε) :=
    hbound n k H hn hH4 hH3 hHi hmind
  have hsize : (m : ℝ) ≤ (k : ℝ) + x * (d : ℝ) := by
    dsimp [x]
    exact_mod_cast hk
  have hprod : x * x ^ (1 - δ) = x ^ (2 - δ) := by
    calc
      _ = x ^ (1 : ℝ) * x ^ (1 - δ) := by rw [Real.rpow_one]
      _ = x ^ ((1 : ℝ) + (1 - δ)) := (Real.rpow_add hxpos _ _).symm
      _ = _ := by congr 1; ring
  have hloss : x * (d : ℝ) ≤ 2 * x ^ (2 - δ) := by
    calc
      _ ≤ x * (2 * x ^ (1 - δ)) := mul_le_mul_of_nonneg_left hdu hxpos.le
      _ = 2 * (x * x ^ (1 - δ)) := by ring
      _ = _ := by rw [hprod]
  have hδpow : x ^ (2 - δ) ≤ x ^ (2 - γ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hεpow : x ^ (2 - ε) ≤ x ^ (2 - γ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  change (m : ℝ) ≤ (A + 2) * x ^ (2 - γ)
  calc
    _ ≤ (k : ℝ) + x * (d : ℝ) := hsize
    _ ≤ A * x ^ (2 - ε) + 2 * x ^ (2 - δ) := add_le_add hkbound hloss
    _ ≤ A * x ^ (2 - γ) + 2 * x ^ (2 - γ) :=
      add_le_add (mul_le_mul_of_nonneg_left hεpow (by linarith))
        (mul_le_mul_of_nonneg_left hδpow (by norm_num))
    _ = _ := by ring

end OMA.R_Erdos159_erdos_159_R2_H2_R1
