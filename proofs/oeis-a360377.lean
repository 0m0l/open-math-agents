import OMAStatements.S_oeis_a360377
import Mathlib

-- Vsemirnov's Fibonacci sequence and the Wythoff-row witness are retained
-- from the upstream disproof. A single table certifies the covering system.

def vsem (k : ℕ) : ℕ := Nat.fib k * 106276436867 + Nat.fib (k + 1) * 35256392432

lemma vsem_step (p j r q : ℕ) (h1 : p ∣ vsem r) (h2 : p ∣ Nat.fib (j + 1)) :
    p ∣ vsem (r + (j + 1) * q) := by
  induction q with
  | zero => simpa using h1
  | succ q ih =>
    rw [show r + (j + 1) * (q + 1) = r + (j + 1) * q + j + 1 by ring]
    generalize r + (j + 1) * q = x at ih ⊢
    have e : vsem (x + j + 1) = Nat.fib j * vsem x + Nat.fib (j + 1) * vsem (x + 1) := by
      unfold vsem
      rw [Nat.fib_add x j, show x + j + 1 + 1 = x + 1 + j + 1 by ring, Nat.fib_add (x + 1) j]
      ring
    rw [e]
    exact dvd_add (ih.mul_left _) (h2.mul_right _)

private def classes : Fin 17 → ℕ × ℕ × ℕ :=
  ![(2, 3, 0), (3, 4, 2), (5, 5, 3), (7, 8, 4), (17, 9, 1),
    (11, 10, 5), (47, 16, 8), (19, 18, 13), (61, 15, 11), (23, 24, 16),
    (41, 20, 17), (31, 30, 29), (1103, 48, 32), (107, 36, 7),
    (181, 90, 79), (541, 90, 61), (2521, 60, 47)]

private lemma class_valid (i : Fin 17) :
    let (p, m, r) := classes i
    1 < p ∧ p ≤ 2521 ∧ 0 < m ∧ m ∣ 720 ∧ p ∣ vsem r ∧ p ∣ Nat.fib m := by
  fin_cases i <;> norm_num [classes, vsem, Nat.dvd_iff_mod_eq_zero]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private lemma class_complete :
    ∀ x : Fin 720, ∃ i : Fin 17, x.val % (classes i).2.1 = (classes i).2.2 := by
  decide +kernel

lemma vsem_cover (k : ℕ) : ∃ p, 1 < p ∧ p ≤ 2521 ∧ p ∣ vsem k := by
  obtain ⟨i, hi⟩ := class_complete ⟨k % 720, Nat.mod_lt _ (by decide)⟩
  have hv := class_valid i
  generalize classes i = triple at hi hv
  obtain ⟨p, m, r⟩ := triple
  change (k % 720) % m = r at hi
  obtain ⟨hp, hbound, hm, hdiv, hr, hf⟩ := hv
  rw [Nat.mod_mod_of_dvd _ hdiv] at hi
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have h := vsem_step p j r (k / (j + 1)) hr hf
  rw [← hi, Nat.mod_add_div] at h
  exact ⟨p, hp, hbound, h⟩

lemma vsem_coprime (k : ℕ) : Nat.Coprime (vsem k) (vsem (k + 1)) := by
  induction k with
  | zero =>
    unfold Nat.Coprime vsem
    norm_num
  | succ k ih =>
    have h : vsem (k + 1 + 1) = vsem k + vsem (k + 1) := by
      have a : Nat.fib (k + 1 + 1) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
      have b : Nat.fib (k + 1 + 1 + 1) = Nat.fib (k + 1) + Nat.fib (k + 1 + 1) := Nat.fib_add_two
      unfold vsem
      rw [b, a]
      ring
    rw [h, Nat.coprime_add_self_right]
    exact ih.symm

lemma vsem_floor :
    ⌊((vsem 52 + 1 : ℕ) : ℝ) * ((1 + Real.sqrt 5) / 2)⌋₊ = vsem 53 := by
  have s : Real.sqrt (5 * ((vsem 52 + 1 : ℕ) : ℝ) ^ 2)
      = Real.sqrt 5 * ((vsem 52 + 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (Nat.cast_nonneg _)]
  have l : 2 * (vsem 53 : ℝ) - ((vsem 52 + 1 : ℕ) : ℝ)
      ≤ Real.sqrt (5 * ((vsem 52 + 1 : ℕ) : ℝ) ^ 2) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by norm_num [vsem]))
  have u : Real.sqrt (5 * ((vsem 52 + 1 : ℕ) : ℝ) ^ 2)
      < 2 * (vsem 53 : ℝ) + 2 - ((vsem 52 + 1 : ℕ) : ℝ) :=
    (Real.sqrt_lt' (by norm_num [vsem])).2 (by norm_num [vsem])
  rw [s] at l u
  rw [Nat.floor_eq_iff (by positivity)]
  constructor <;> linarith

lemma vsem_entry (c : ℕ) : OMA.S_oeis_a360377.entry (vsem 52 + 1) c = vsem (c + 54) := by
  have a : Nat.fib (c + 54) = Nat.fib (c + 1) * Nat.fib 52 + Nat.fib (c + 2) * Nat.fib 53 :=
    Nat.fib_add (c + 1) 52
  have b : Nat.fib (c + 54 + 1) = Nat.fib (c + 1) * Nat.fib 53 + Nat.fib (c + 2) * Nat.fib 54 :=
    Nat.fib_add (c + 1) 53
  unfold OMA.S_oeis_a360377.entry
  rw [vsem_floor, Nat.add_sub_cancel]
  unfold vsem
  rw [a, b]
  simp only [Nat.reduceAdd]
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a360377.main) := by
  intro H
  have P : OMA.S_oeis_a360377.IsPrimitive (vsem 52 + 1) := by
    intro c
    rw [vsem_entry, vsem_entry]
    exact vsem_coprime (c + 54)
  obtain ⟨c, hc⟩ := (H (vsem 52 + 1) (Nat.succ_pos _) P).nonempty
  change (OMA.S_oeis_a360377.entry (vsem 52 + 1) c).Prime at hc
  rw [vsem_entry] at hc
  obtain ⟨p, h1, h2, h3⟩ := vsem_cover (c + 54)
  have big : 2521 < vsem (c + 54) := by
    have : 1 ≤ Nat.fib (c + 54 + 1) := Nat.fib_pos.2 (by omega)
    unfold vsem
    omega
  rcases hc.eq_one_or_self_of_dvd p h3 with h | h
  · omega
  · omega
