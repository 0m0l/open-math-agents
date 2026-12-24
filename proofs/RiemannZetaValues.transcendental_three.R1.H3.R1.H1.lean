import OMAReductions.R_RiemannZetaValues_transcendental_three_R1_H3_R1
import Mathlib

/-! Pigeonhole (Dirichlet): sort `n ∈ [0, N]` into the `M^(d-1)` boxes given by the first
`d - 1` digits of `frac(n x^i)` in base `M`.  Inside one box, `n ↦ n - (least element)` is an
injection into the set of returns, so every box has at most as many elements as that set,
and `N + 1 ≤ M^(d-1) · #returns`. -/

namespace D23TZ

open Finset

theorem box_close (u v : ℝ) (M : ℕ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : ⌊u * M⌋₊ = ⌊v * M⌋₊) : |u - v| * M ≤ 1 := by
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have h1 := Nat.floor_le (mul_nonneg hu hM)
  have h2 := Nat.lt_floor_add_one (u * M)
  have h3 := Nat.floor_le (mul_nonneg hv hM)
  have h4 := Nat.lt_floor_add_one (v * M)
  rw [h] at h1 h2
  have key : |u * M - v * M| < 1 := by
    rw [abs_sub_lt_iff]
    constructor <;> linarith
  calc |u - v| * M = |(u - v) * M| := by rw [abs_mul, abs_of_nonneg hM]
    _ = |u * M - v * M| := by rw [sub_mul]
    _ ≤ 1 := key.le

theorem main_lemma (x : ℝ) (d M N : ℕ) (hd : 2 ≤ d) (hM : 1 ≤ M) (V : Finset ℕ)
    (hV : ∀ n, n ∈ V ↔ n ∈ range (N + 1) ∧
      ∀ i < d, ∃ z : ℤ, |(n : ℝ) * x ^ i - z| * M ≤ 1) :
    N + 1 ≤ 2 * M ^ (d - 1) * V.card := by
  classical
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  let key : ℕ → (Fin (d - 1) → Fin M) := fun n i =>
    ⟨⌊Int.fract ((n : ℝ) * x ^ (i.val + 1)) * M⌋₊,
      (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) (Nat.cast_nonneg _))).2
        ((mul_lt_iff_lt_one_left hMpos).2 (Int.fract_lt_one _))⟩
  have hfib : ∀ y, ((range (N + 1)).filter (fun n => key n = y)).card ≤ V.card := by
    intro y
    rcases ((range (N + 1)).filter (fun n => key n = y)).eq_empty_or_nonempty with hF | hF
    · rw [hF, card_empty]
      exact Nat.zero_le _
    · obtain ⟨m, hm⟩ : ∃ m, m = ((range (N + 1)).filter (fun n => key n = y)).min' hF :=
        ⟨_, rfl⟩
      have ha : m ∈ (range (N + 1)).filter (fun n => key n = y) := by
        rw [hm]
        exact ((range (N + 1)).filter (fun n => key n = y)).min'_mem hF
      have hmin : ∀ n ∈ (range (N + 1)).filter (fun n => key n = y), m ≤ n := by
        intro n hn
        rw [hm]
        exact ((range (N + 1)).filter (fun n => key n = y)).min'_le n hn
      refine card_le_card_of_injOn (fun n => n - m) ?_ ?_
      · intro n hn
        have hn' := Finset.mem_coe.1 hn
        have hna := hmin n hn'
        show n - m ∈ (V : Set ℕ)
        rw [mem_filter, mem_range] at hn' ha
        rw [Finset.mem_coe, hV]
        refine ⟨mem_range.2 (by omega), ?_⟩
        intro i hi
        rcases i with _ | j
        · refine ⟨((n - m : ℕ) : ℤ), ?_⟩
          simp
        · have hj : j < d - 1 := by omega
          have hk := congrFun (hn'.2.trans ha.2.symm) ⟨j, hj⟩
          have hfl := congrArg Fin.val hk
          simp only [key] at hfl
          have hc := box_close _ _ M (Int.fract_nonneg _) (Int.fract_nonneg _) hfl
          refine ⟨⌊(n : ℝ) * x ^ (j + 1)⌋ -
            ⌊(m : ℝ) * x ^ (j + 1)⌋, ?_⟩
          have e : ((n - m : ℕ) : ℝ) *
                x ^ (j + 1) -
              ((⌊(n : ℝ) * x ^ (j + 1)⌋ -
                ⌊(m : ℝ) *
                  x ^ (j + 1)⌋ : ℤ) : ℝ) =
              Int.fract ((n : ℝ) * x ^ (j + 1)) -
                Int.fract ((m : ℝ) *
                  x ^ (j + 1)) := by
            rw [Nat.cast_sub hna]
            unfold Int.fract
            push_cast
            ring
          rw [e]
          exact hc
      · intro n1 h1 n2 h2 heq
        have hle1 := hmin n1 (Finset.mem_coe.1 h1)
        have hle2 := hmin n2 (Finset.mem_coe.1 h2)
        have heq' : n1 - m = n2 - m := heq
        omega
  have hsum : (range (N + 1)).card =
      ∑ y ∈ (univ : Finset (Fin (d - 1) → Fin M)),
        ((range (N + 1)).filter (fun n => key n = y)).card :=
    card_eq_sum_card_fiberwise (by intro n _; exact Finset.mem_coe.2 (mem_univ _))
  rw [card_range] at hsum
  have hB : (univ : Finset (Fin (d - 1) → Fin M)).card = M ^ (d - 1) := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hmain : N + 1 ≤ M ^ (d - 1) * V.card := by
    rw [hsum]
    calc ∑ y ∈ (univ : Finset (Fin (d - 1) → Fin M)),
          ((range (N + 1)).filter (fun n => key n = y)).card
        ≤ ∑ _y ∈ (univ : Finset (Fin (d - 1) → Fin M)), V.card := sum_le_sum fun y _ => hfib y
      _ = M ^ (d - 1) * V.card := by rw [sum_const, hB, smul_eq_mul]
  have h2 : M ^ (d - 1) * V.card ≤ 2 * M ^ (d - 1) * V.card := by
    rw [mul_assoc]
    omega
  exact hmain.trans h2

end D23TZ

theorem OMA.solution :
    OMA.R_RiemannZetaValues_transcendental_three_R1_H3_R1.H1 := by
  intro x d M N hd hM
  classical
  refine D23TZ.main_lemma x d M N hd hM _ ?_
  intro n
  exact Finset.mem_filter
