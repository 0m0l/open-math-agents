import OMAStatements.S_oeis_a308009
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

namespace OMA.R_oeis_a308009_R1

open Filter
open scoped Topology

private lemma shifted_prefix_balance (u v : ℕ → ℝ) (M : ℕ)
    (hv : ∀ n, |v n| ≤ 1) (hstep : ∀ n, M ≤ n → u n = v (n + 1)) :
    Tendsto (fun n : ℕ => ((∑ j ∈ Finset.range n, u j) - (∑ j ∈ Finset.range n, v j)) / n)
      atTop (𝓝 0) := by
  let C : ℝ := (∑ j ∈ Finset.range M, u j) - (∑ k ∈ Finset.range (M + 1), v k)
  have hformula_k : ∀ k : ℕ,
      (∑ j ∈ Finset.range (M + k), u j) - (∑ j ∈ Finset.range (M + k), v j) = C + v (M + k) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.add_zero, C, Finset.sum_range_succ]
      ring
    | succ k ih =>
      have hsucc : M + (k + 1) = (M + k) + 1 := by omega
      rw [hsucc, Finset.sum_range_succ u (M + k), Finset.sum_range_succ v (M + k)]
      have hMk : u (M + k) = v (M + k + 1) := hstep (M + k) (by omega)
      linarith [ih, hMk]
  have hformula : ∀ n : ℕ, M ≤ n →
      (∑ j ∈ Finset.range n, u j) - (∑ j ∈ Finset.range n, v j) = C + v n := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact hformula_k k
  have hpos : Tendsto (fun n : ℕ => (|C| + 1) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hneg : Tendsto (fun n : ℕ => -((|C| + 1) / (n : ℝ))) atTop (𝓝 0) := by
    simpa using hpos.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg hpos ?_ ?_
  · filter_upwards [eventually_ge_atTop (max M 1)] with n hn
    have hnM : M ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [hformula n hnM, ← neg_div]
    refine div_le_div_of_nonneg_right ?_ hn0.le
    linarith [neg_abs_le C, neg_abs_le (v n), hv n]
  · filter_upwards [eventually_ge_atTop (max M 1)] with n hn
    have hnM : M ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [hformula n hnM]
    refine div_le_div_of_nonneg_right ?_ hn0.le
    linarith [le_abs_self C, le_abs_self (v n), hv n]

private lemma two_branch_limits (X₀ X₁ X₂ : ℕ → ℝ) (α : ℝ)
    (hbal : Tendsto (fun n => X₀ n - X₁ n) atTop (𝓝 0))
    (htot : ∀ᶠ n in atTop, X₀ n + X₁ n + X₂ n = 1)
    (hX₂ : Tendsto X₂ atTop (𝓝 α)) :
    Tendsto X₀ atTop (𝓝 ((1 - α) / 2)) ∧ Tendsto X₁ atTop (𝓝 ((1 - α) / 2)) := by
  have hsum : Tendsto (fun n => X₀ n + X₁ n) atTop (𝓝 (1 - α)) := by
    have h1 : Tendsto (fun n => (X₀ n + X₁ n + X₂ n) - X₂ n) atTop (𝓝 (1 - α)) :=
      (tendsto_const_nhds.congr' (htot.mono fun _ h => h.symm)).sub hX₂
    simpa [add_sub_cancel_right] using h1
  constructor
  · have hlim : Tendsto (fun n => ((X₀ n + X₁ n) + (X₀ n - X₁ n)) / 2) atTop
        (𝓝 (((1 - α) + 0) / 2)) := (hsum.add hbal).div_const 2
    simpa using hlim
  · have hlim : Tendsto (fun n => ((X₀ n + X₁ n) - (X₀ n - X₁ n)) / 2) atTop
        (𝓝 (((1 - α) - 0) / 2)) := (hsum.sub hbal).div_const 2
    simpa using hlim

private lemma visits_of_positive_frequency {P : ℕ → Prop} [DecidablePred P] {p : ℝ}
    (hp : 0 < p)
    (hT : Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, if P j then (1 : ℝ) else 0) / n)
      atTop (𝓝 p))
    (N : ℕ) : ∃ n : ℕ, N ≤ n ∧ P n := by
  by_contra hnone
  push Not at hnone
  have hsum_k : ∀ k : ℕ,
      (∑ j ∈ Finset.range (N + k), if P j then (1 : ℝ) else 0) ≤ N := by
    intro k
    induction k with
    | zero =>
      calc ∑ j ∈ Finset.range (N + 0), (if P j then (1 : ℝ) else 0)
          ≤ ∑ _j ∈ Finset.range N, (1 : ℝ) := by
            rw [Nat.add_zero]
            apply Finset.sum_le_sum
            intro j _
            split_ifs <;> norm_num
        _ = N := by simp
    | succ k ih =>
      have hsucc : N + (k + 1) = (N + k) + 1 := by omega
      rw [hsucc, Finset.sum_range_succ, if_neg (hnone (N + k) (by omega)), add_zero]
      exact ih
  have hle : ∀ n : ℕ, N ≤ n →
      (∑ j ∈ Finset.range n, if P j then (1 : ℝ) else 0) / (n : ℝ) ≤ (N : ℝ) / n := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact div_le_div_of_nonneg_right (hsum_k k) (Nat.cast_nonneg (N + k))
  have hzero : Tendsto (fun n : ℕ => (N : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hp0 : p ≤ 0 := le_of_tendsto_of_tendsto hT hzero
    (eventually_ge_atTop N |>.mono fun n hn => hle n hn)
  linarith

def H1 : Prop := ∀ a : ℕ → ℕ, OMA.S_oeis_a308009.Greedy a →
  let F := fun n : ℕ => sInf {v : ℕ | 0 < v ∧ ∀ j : ℕ, 1 ≤ j → j < n → a j ≠ v}
  let G := fun n : ℕ => sInf {d : ℕ | 0 < d ∧ ∀ j : ℕ, 2 ≤ j → j < n → Nat.dist (a j) (a (j - 1)) ≠ d}
  let c := fun n : ℕ =>
    (if 2 * a n ≤ 2 * F n + G n then 0 else if 2 * a n ≤ 2 * F n + 3 * G n then 1 else 2 : Fin 3)
  (∃ M : ℕ, ∀ n ≥ M, c n = 0 ↔ c (n + 1) = 1) ∧
  Tendsto (fun n : ℕ => ((a n : ℝ) - (F n : ℝ) - ((c n : ℕ) : ℝ) * (G n : ℝ)) / n) atTop (𝓝 0)

def H2 : Prop := ∀ a : ℕ → ℕ, OMA.S_oeis_a308009.Greedy a →
  let F := fun n : ℕ => sInf {v : ℕ | 0 < v ∧ ∀ j : ℕ, 1 ≤ j → j < n → a j ≠ v}
  let G := fun n : ℕ => sInf {d : ℕ | 0 < d ∧ ∀ j : ℕ, 2 ≤ j → j < n → Nat.dist (a j) (a (j - 1)) ≠ d}
  let c := fun n : ℕ =>
    (if 2 * a n ≤ 2 * F n + G n then 0 else if 2 * a n ≤ 2 * F n + 3 * G n then 1 else 2 : Fin 3)
  ∃ α : ℝ, 0 < α ∧ α < 1 ∧
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, if c j = 2 then (1 : ℝ) else 0) / n) atTop (𝓝 α)

def H3 : Prop := ∀ a : ℕ → ℕ, OMA.S_oeis_a308009.Greedy a →
  let F := fun n : ℕ => sInf {v : ℕ | 0 < v ∧ ∀ j : ℕ, 1 ≤ j → j < n → a j ≠ v}
  let G := fun n : ℕ => sInf {d : ℕ | 0 < d ∧ ∀ j : ℕ, 2 ≤ j → j < n → Nat.dist (a j) (a (j - 1)) ≠ d}
  ∃ L d : ℝ, 0 < d ∧
    Tendsto (fun n : ℕ => (F n : ℝ) / n) atTop (𝓝 L) ∧
    Tendsto (fun n : ℕ => (G n : ℝ) / n) atTop (𝓝 d)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a308009.main := by
  intro h₁ h₂ h₃ a ha
  let F := fun n : ℕ => sInf {v : ℕ | 0 < v ∧ ∀ j : ℕ, 1 ≤ j → j < n → a j ≠ v}
  let G := fun n : ℕ => sInf {d : ℕ | 0 < d ∧ ∀ j : ℕ, 2 ≤ j → j < n → Nat.dist (a j) (a (j - 1)) ≠ d}
  let c := fun n : ℕ =>
    (if 2 * a n ≤ 2 * F n + G n then 0 else if 2 * a n ≤ 2 * F n + 3 * G n then 1 else 2 : Fin 3)
  obtain ⟨⟨M, hM⟩, happrox⟩ := h₁ a ha
  obtain ⟨α, hα₀, hα₁, hα⟩ := h₂ a ha
  obtain ⟨L, d, hd₀, hF, hG⟩ := h₃ a ha
  let slopes : Fin 3 → ℝ := ![L, L + d, L + 2 * d]
  have hmono : StrictMono slopes := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | (dsimp [slopes]; linarith) | (exfalso; revert hij; decide)
  have hbranch (i : Fin 3) :
      Tendsto (fun n : ℕ => ((F n : ℝ) / n + ((i : ℕ) : ℝ) * ((G n : ℝ) / n)) - slopes i)
        atTop (𝓝 0) := by
    fin_cases i
    · simpa [slopes] using hF.sub (tendsto_const_nhds (x := L))
    · simpa [slopes] using (hF.add hG).sub (tendsto_const_nhds (x := L + d))
    · have h2G : Tendsto (fun n : ℕ => (F n : ℝ) / n + 2 * ((G n : ℝ) / n)) atTop (𝓝 (L + 2 * d)) :=
        hF.add (tendsto_const_nhds.mul hG)
      simpa [slopes] using h2G.sub (tendsto_const_nhds (x := L + 2 * d))
  have herr : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, |(a n : ℝ) / n - slopes (c n)| < ε := by
    intro ε hε
    have h0 := Metric.tendsto_nhds.1 happrox (ε / 2) (half_pos hε)
    have h1 := eventually_all.2 (fun i => Metric.tendsto_nhds.1 (hbranch i) (ε / 2) (half_pos hε))
    filter_upwards [h0, h1, eventually_ge_atTop 1] with n hn0 hn1 hn_pos
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hn_pos
    have hdecomp : (a n : ℝ) / n - slopes (c n) =
        ((a n : ℝ) - (F n : ℝ) - ((c n : ℕ) : ℝ) * (G n : ℝ)) / n +
        (((F n : ℝ) / n + ((c n : ℕ) : ℝ) * ((G n : ℝ) / n)) - slopes (c n)) := by
      field_simp [hn_ne]
      ring
    rw [hdecomp]
    have hA : |((a n : ℝ) - (F n : ℝ) - ((c n : ℕ) : ℝ) * (G n : ℝ)) / n| < ε / 2 := by
      simpa only [Real.dist_eq, sub_zero] using hn0
    have hB : |((F n : ℝ) / n + ((c n : ℕ) : ℝ) * ((G n : ℝ) / n)) - slopes (c n)| < ε / 2 := by
      simpa only [Real.dist_eq, sub_zero] using hn1 (c n)
    linarith [abs_add_le
      (((a n : ℝ) - (F n : ℝ) - ((c n : ℕ) : ℝ) * (G n : ℝ)) / n)
      (((F n : ℝ) / n + ((c n : ℕ) : ℝ) * ((G n : ℝ) / n)) - slopes (c n))]
  let q := fun (i : Fin 3) (j : ℕ) => if c j = i then (1 : ℝ) else 0
  let X := fun (i : Fin 3) (n : ℕ) => (∑ j ∈ Finset.range n, q i j) / n
  have hq_abs (i : Fin 3) (n : ℕ) : |q i n| ≤ 1 := by
    dsimp only [q]
    split_ifs <;> norm_num
  have hstep (n : ℕ) (hn : M ≤ n) : q 0 n = q 1 (n + 1) := by
    have hMn : c n = 0 ↔ c (n + 1) = 1 := hM n hn
    simp only [q, hMn]
  have hbal : Tendsto (fun n => X 0 n - X 1 n) atTop (𝓝 0) := by
    simpa only [X, sub_div] using shifted_prefix_balance (q 0) (q 1) M (hq_abs 1) hstep
  have hpoint (j : ℕ) : q 0 j + q 1 j + q 2 j = 1 := by
    dsimp only [q]
    generalize c j = k
    fin_cases k <;> norm_num <;> decide
  have htot : ∀ᶠ n in atTop, X 0 n + X 1 n + X 2 n = 1 := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hsum : (∑ j ∈ Finset.range n, q 0 j) + (∑ j ∈ Finset.range n, q 1 j) +
        (∑ j ∈ Finset.range n, q 2 j) = n := by
      simp only [← Finset.sum_add_distrib, hpoint, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one]
    simp only [X, ← add_div, hsum, div_self hn']
  have hX₂ : Tendsto (X 2) atTop (𝓝 α) := hα
  obtain ⟨hX₀, hX₁⟩ := two_branch_limits (X 0) (X 1) (X 2) α hbal htot hX₂
  let p : Fin 3 → ℝ := ![(1 - α) / 2, (1 - α) / 2, α]
  have hp (i : Fin 3) : 0 < p i := by
    fin_cases i <;> dsimp [p] <;> linarith
  have hX (i : Fin 3) : Tendsto (X i) atTop (𝓝 (p i)) := by
    fin_cases i
    · exact hX₀
    · exact hX₁
    · exact hX₂
  refine ⟨slopes, hmono, ?_, ?_⟩
  · intro ε hε
    filter_upwards [herr ε hε] with n hn
    exact ⟨c n, hn⟩
  · intro i ε hε N
    obtain ⟨B, hB⟩ := eventually_atTop.1 (herr ε hε)
    obtain ⟨n, hn, hi⟩ := visits_of_positive_frequency (hp i) (hX i) (max (max N B) 1)
    have hnN : N ≤ n := by omega
    have hnB : B ≤ n := by omega
    have hn₁ : 1 ≤ n := by omega
    have hclose := hB n hnB
    rw [hi] at hclose
    exact ⟨n, hnN, hn₁, hclose⟩

end OMA.R_oeis_a308009_R1
