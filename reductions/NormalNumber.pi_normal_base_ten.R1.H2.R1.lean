import OMAReductions.R_NormalNumber_pi_normal_base_ten_R1

/-!
Separate each decimal digit into its parity and its quotient by two.
First count pairs of starting positions whose parity words agree.
Among these pairs test the quotient words with a centered kernel,
scoring a match by 5^k - 1 and a mismatch by -1.

The two counts determine the number of equal decimal blocks. A finite
variance identity converts their one-sided bounds into simultaneous
two-sided bounds for all word frequencies. Pairs are ordered, including
the diagonal, and the blocks may overlap.
-/

namespace OMA.R_NormalNumber_pi_normal_base_ten_R1_H2_R1

open Finset NormalNumber

/-- The parity collision count has at most the uniform main term asymptotically. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ r : ℕ, ∃ N : ℕ, ∀ n ≥ N,
    let d := digitSeq 10 Real.pi
    let B := ∑ i ∈ range n, ∑ j ∈ range n,
      if ∀ a : Fin k, d (i + a) % 2 = d (j + a) % 2 then (1 : ℤ) else 0
    (r : ℤ) * (2 ^ k * B - (n : ℤ) ^ 2) ≤ (n : ℤ) ^ 2

/-- A one-sided cancellation estimate within the parity classes. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ r : ℕ, ∃ N : ℕ, ∀ n ≥ N,
    let d := digitSeq 10 Real.pi
    let E := ∑ i ∈ range n, ∑ j ∈ range n,
      if ∀ a : Fin k, d (i + a) % 2 = d (j + a) % 2 then
        (if ∀ a : Fin k, d (i + a) / 2 = d (j + a) / 2 then (5 : ℤ) ^ k - 1 else -1)
      else 0
    (r : ℤ) * E ≤ (n : ℤ) ^ 2

lemma variance {α : Type} [Fintype α] [DecidableEq α] (n : ℕ) (b : ℕ → α) (w : α) :
    let q : ℤ := Fintype.card α
    let C := ∑ i ∈ range n, ∑ j ∈ range n, if b i = b j then (1 : ℤ) else 0
    (q * (((range n).filter fun i => b i = w).card : ℤ) - n) ^ 2 ≤
      q * (q * C - (n : ℤ) ^ 2) := by
  intro q C
  let c (x : α) : ℤ := ((range n).filter fun i => b i = x).card
  have first : ∑ x, c x = n := by
    simpa [c] using sum_fiberwise (range n) b (fun _ => (1 : ℤ))
  have second : ∑ x, c x ^ 2 = C := by
    have hf (x : α) : c x ^ 2 = ∑ i ∈ (range n).filter (fun i => b i = x), c (b i) := by
      symm
      calc
        _ = ∑ _i ∈ (range n).filter (fun i => b i = x), c x :=
          sum_congr rfl fun i hi => congrArg c (mem_filter.mp hi).2
        _ = _ := by simp [c, sq]
    simp_rw [hf]
    rw [sum_fiberwise]
    unfold C
    rw [sum_comm]
    simp only [sum_boole, c]
  change (q * c w - n) ^ 2 ≤ _
  calc
    _ ≤ ∑ x, (q * c x - n) ^ 2 := single_le_sum (f := fun x => (q * c x - n) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ w)
    _ = q * (q * C - (n : ℤ) ^ 2) := by
      have he (x : α) : (q * c x - n) ^ 2 =
          q ^ 2 * c x ^ 2 - 2 * q * n * c x + (n : ℤ) ^ 2 := by ring
      simp_rw [he]
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, first, second,
        sum_const, card_univ, nsmul_eq_mul]
      unfold q
      ring

lemma split_pair {k : ℕ} (x y : Fin k → Fin 10) :
    let p := ∀ a : Fin k, (x a).val % 2 = (y a).val % 2
    let t := ∀ a : Fin k, (x a).val / 2 = (y a).val / 2
    (5 : ℤ) ^ k * (if x = y then 1 else 0) =
      (if p then 1 else 0) + (if p then (if t then 5 ^ k - 1 else -1) else 0) := by
  intro p t
  by_cases h : x = y
  · subst y
    simp [p, t]
  by_cases hp : p
  · have ht : ¬ t := by
      intro ht
      apply h
      funext a
      apply Fin.ext
      have := hp a
      have := ht a
      omega
    simp [h, hp, ht]
  · simp [h, hp]

lemma bound {a b q B E C c n t : ℤ} (ha : 0 ≤ a) (hq : 1 ≤ q) (hn : 0 ≤ n)
    (ht : 0 ≤ t) (hq' : q = a * b) (he : b * C = B + E)
    (hp : t ^ 2 * (1 + a) * (a * B - n ^ 2) ≤ n ^ 2)
    (hu : t ^ 2 * (1 + a) * E ≤ n ^ 2)
    (hv : (q * c - n) ^ 2 ≤ q * (q * C - n ^ 2)) :
    t * |q * c - n| ≤ q * n := by
  have hq0 : 0 ≤ q := by omega
  have hx : q * C = a * B + a * E := by rw [hq', mul_assoc, he, mul_add]
  have hsum : t ^ 2 * (q * C - n ^ 2) ≤ n ^ 2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 1 + a by omega)
    rw [hx]
    linarith only [hp, mul_le_mul_of_nonneg_left hu ha]
  apply (sq_le_sq₀ (mul_nonneg ht (abs_nonneg _)) (mul_nonneg hq0 hn)).mp
  rw [mul_pow, sq_abs, mul_pow]
  calc
    _ ≤ t ^ 2 * (q * (q * C - n ^ 2)) := mul_le_mul_of_nonneg_left hv (sq_nonneg t)
    _ = q * (t ^ 2 * (q * C - n ^ 2)) := by ring
    _ ≤ q * n ^ 2 := mul_le_mul_of_nonneg_left hsum hq0
    _ ≤ q ^ 2 * n ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

theorem main : H1 → H2 → OMA.R_NormalNumber_pi_normal_base_ten_R1.H2 := by
  intro hp hu k hk w hw m
  let r := (m + 1) ^ 2 * (1 + 2 ^ k)
  obtain ⟨N, hN⟩ := hp k hk r
  obtain ⟨M, hM⟩ := hu k hk r
  refine ⟨max N M, ?_⟩
  intro n hn
  let d := digitSeq 10 Real.pi
  let b (i : ℕ) (a : Fin k) : Fin 10 := ⟨d (i + a), Nat.mod_lt _ (by decide)⟩
  let v (a : Fin k) : Fin 10 := ⟨w a, hw a⟩
  let B := ∑ i ∈ range n, ∑ j ∈ range n,
      if ∀ a : Fin k, d (i + a) % 2 = d (j + a) % 2 then (1 : ℤ) else 0
  let E := ∑ i ∈ range n, ∑ j ∈ range n,
      if ∀ a : Fin k, d (i + a) % 2 = d (j + a) % 2 then
        (if ∀ a : Fin k, d (i + a) / 2 = d (j + a) / 2 then (5 : ℤ) ^ k - 1 else -1)
      else 0
  let C := ∑ i ∈ range n, ∑ j ∈ range n, if b i = b j then (1 : ℤ) else 0
  have he : (5 : ℤ) ^ k * C = B + E := by
    unfold C B E
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => split_pair (b i) (b j)
  have hv := variance n b v
  have hcard : (Fintype.card (Fin k → Fin 10) : ℤ) = 10 ^ k := by
    simp
  have hfilter : ((range n).filter fun i => b i = v) =
      ((range n).filter fun i => ∀ a : Fin k, d (i + a) = w a) := by
    apply filter_congr
    intro i _
    simp only [funext_iff, Fin.ext_iff, b, v]
  dsimp only at hv
  rw [hcard, hfilter] at hv
  have hB : (r : ℤ) * (2 ^ k * B - (n : ℤ) ^ 2) ≤ (n : ℤ) ^ 2 := hN n (by omega)
  have hE : (r : ℤ) * E ≤ (n : ℤ) ^ 2 := hM n (by omega)
  unfold r at hB hE
  push_cast at hB hE
  exact bound (a := (2 : ℤ) ^ k) (by positivity) (one_le_pow₀ (by norm_num))
    (by positivity) (by positivity) (by rw [← mul_pow]; norm_num) he hB hE hv

end OMA.R_NormalNumber_pi_normal_base_ten_R1_H2_R1
