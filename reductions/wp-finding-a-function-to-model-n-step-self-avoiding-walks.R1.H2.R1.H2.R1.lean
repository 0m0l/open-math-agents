import OMAReductions.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1_H2_R1

/-!
Reduces `wp-finding-a-function-to-model-n-step-self-avoiding-walks.R1.H2.R1.H2` (super-Flory
self-avoiding walks with `n^3 < (|x_n| + |y_n|)^4`):
1. Proves unconditionally via Archimedean exponent comparison and `Real.rpow_le_rpow_of_exponent_le`
   that the continuous `∀ ε > 0` asymptotic upper bound follows from the countable sequence
   `ε = 1 / (k + 1)` (with factor `1 / 2` absorption via `2 ≤ n^(1 / (2*(k+1)))`).
2. Splits super-Flory walks into sub-ballistic stretched walks (`2 * (|x_n| + |y_n|) ≤ n`) and
   ballistic walks (`n < 2 * (|x_n| + |y_n|)`).
-/

open Filter
open OMA.S_wp_finding_a_function_to_model_n_step_self_avoiding_walks

namespace OMA.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1_H2_R1_H2_R1

private lemma count_split_superflory (n : ℕ) :
    ((Finset.univ.filter fun w : Fin n → Fin 4 =>
        Function.Injective (vertex w) ∧
        n ^ 3 < ((vertex w (Fin.last n)).1.natAbs + (vertex w (Fin.last n)).2.natAbs) ^ 4).card : ℝ) =
    ((Finset.univ.filter fun w : Fin n → Fin 4 =>
        Function.Injective (vertex w) ∧
        n ^ 3 < ((vertex w (Fin.last n)).1.natAbs + (vertex w (Fin.last n)).2.natAbs) ^ 4 ∧
        2 * ((vertex w (Fin.last n)).1.natAbs + (vertex w (Fin.last n)).2.natAbs) ≤ n).card : ℝ) +
    ((Finset.univ.filter fun w : Fin n → Fin 4 =>
        Function.Injective (vertex w) ∧
        n ^ 3 < ((vertex w (Fin.last n)).1.natAbs + (vertex w (Fin.last n)).2.natAbs) ^ 4 ∧
        n < 2 * ((vertex w (Fin.last n)).1.natAbs + (vertex w (Fin.last n)).2.natAbs)).card : ℝ) := by
  classical
  norm_cast
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext w
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hinj, hgt⟩
      by_cases hle : 2 * ((vertex w (Fin.last n)).1.natAbs + (vertex w (Fin.last n)).2.natAbs) ≤ n
      · exact Or.inl ⟨hinj, hgt, hle⟩
      · exact Or.inr ⟨hinj, hgt, by omega⟩
    · rintro (⟨hinj, hgt, _⟩ | ⟨hinj, hgt, _⟩) <;> exact ⟨hinj, hgt⟩
  · rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
    omega

/-- Intermediate super-Flory (`n^3 < d^4`, `2 * d ≤ n`) walk bound along countable `ε = 1 / (k + 1)`. -/
def H1 : Prop :=
  sInf { x : ℝ | ∃ k : ℕ, 0 < k ∧ x = Real.log (walkCount k : ℝ) / (k : ℝ) } ≤ Real.log 3 →
  ∀ k : ℕ,
    ∀ᶠ n : ℕ in Filter.atTop,
      ((Finset.univ.filter fun w : Fin n → Fin 4 =>
          Function.Injective (vertex w) ∧
          n ^ 3 < ((vertex w (Fin.last n)).1.natAbs + (vertex w (Fin.last n)).2.natAbs) ^ 4 ∧
          2 * ((vertex w (Fin.last n)).1.natAbs + (vertex w (Fin.last n)).2.natAbs) ≤ n).card : ℝ) ≤
        (n : ℝ) ^ ((11 / 32 : ℝ) + 1 / ((k : ℝ) + 1)) *
          Real.exp ((n : ℝ) *
            sInf { x : ℝ | ∃ m : ℕ, 0 < m ∧ x = Real.log (walkCount m : ℝ) / (m : ℝ) })

/-- Ballistic (`n^3 < d^4`, `n < 2 * d`) walk bound along countable `ε = 1 / (k + 1)`. -/
def H2 : Prop :=
  sInf { x : ℝ | ∃ k : ℕ, 0 < k ∧ x = Real.log (walkCount k : ℝ) / (k : ℝ) } ≤ Real.log 3 →
  ∀ k : ℕ,
    ∀ᶠ n : ℕ in Filter.atTop,
      ((Finset.univ.filter fun w : Fin n → Fin 4 =>
          Function.Injective (vertex w) ∧
          n ^ 3 < ((vertex w (Fin.last n)).1.natAbs + (vertex w (Fin.last n)).2.natAbs) ^ 4 ∧
          n < 2 * ((vertex w (Fin.last n)).1.natAbs + (vertex w (Fin.last n)).2.natAbs)).card : ℝ) ≤
        (n : ℝ) ^ ((11 / 32 : ℝ) + 1 / ((k : ℝ) + 1)) *
          Real.exp ((n : ℝ) *
            sInf { x : ℝ | ∃ m : ℕ, 0 < m ∧ x = Real.log (walkCount m : ℝ) / (m : ℝ) })

theorem main : H1 → H2 →
    OMA.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1_H2_R1.H2 := by
  intro h1 h2 hL ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 2 by linarith)
  have h1k := h1 hL k
  have h2k := h2 hL k
  have hbig : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ≤ (n : ℝ) ^ (ε / 2) := by
    have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (ε / 2)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith : (0 : ℝ) < ε / 2)).comp tendsto_natCast_atTop_atTop
    exact hlim.eventually_ge_atTop 2
  filter_upwards [h1k, h2k, hbig, eventually_ge_atTop (1 : ℕ)] with n hn1 hn2 h2le hn1'
  set L := sInf { x : ℝ | ∃ m : ℕ, 0 < m ∧ x = Real.log (walkCount m : ℝ) / (m : ℝ) }
  rw [count_split_superflory n]
  have hsum :
      ((Finset.univ.filter fun w : Fin n → Fin 4 =>
          Function.Injective (vertex w) ∧
          n ^ 3 < ((vertex w (Fin.last n)).1.natAbs + (vertex w (Fin.last n)).2.natAbs) ^ 4 ∧
          2 * ((vertex w (Fin.last n)).1.natAbs + (vertex w (Fin.last n)).2.natAbs) ≤ n).card : ℝ) +
      ((Finset.univ.filter fun w : Fin n → Fin 4 =>
          Function.Injective (vertex w) ∧
          n ^ 3 < ((vertex w (Fin.last n)).1.natAbs + (vertex w (Fin.last n)).2.natAbs) ^ 4 ∧
          n < 2 * ((vertex w (Fin.last n)).1.natAbs + (vertex w (Fin.last n)).2.natAbs)).card : ℝ) ≤
      2 * ((n : ℝ) ^ ((11 / 32 : ℝ) + 1 / ((k : ℝ) + 1)) * Real.exp ((n : ℝ) * L)) := by
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1'
  have hexp_pos : 0 ≤ Real.exp ((n : ℝ) * L) := (Real.exp_pos _).le
  have hrpow_nonneg : 0 ≤ (n : ℝ) ^ ((11 / 32 : ℝ) + 1 / ((k : ℝ) + 1)) :=
    Real.rpow_nonneg hn_pos.le _
  have hstep1 : 2 * (n : ℝ) ^ ((11 / 32 : ℝ) + 1 / ((k : ℝ) + 1)) ≤
      (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ ((11 / 32 : ℝ) + 1 / ((k : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_right h2le hrpow_nonneg
  have hstep2 : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ ((11 / 32 : ℝ) + 1 / ((k : ℝ) + 1)) ≤
      (n : ℝ) ^ ((11 / 32 : ℝ) + ε) := by
    rw [← Real.rpow_add hn_pos]
    exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
  calc _ ≤ 2 * ((n : ℝ) ^ ((11 / 32 : ℝ) + 1 / ((k : ℝ) + 1)) * Real.exp ((n : ℝ) * L)) := hsum
    _ = (2 * (n : ℝ) ^ ((11 / 32 : ℝ) + 1 / ((k : ℝ) + 1))) * Real.exp ((n : ℝ) * L) := by ring
    _ ≤ (n : ℝ) ^ ((11 / 32 : ℝ) + ε) * Real.exp ((n : ℝ) * L) :=
      mul_le_mul_of_nonneg_right (hstep1.trans hstep2) hexp_pos

end OMA.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1_H2_R1_H2_R1
