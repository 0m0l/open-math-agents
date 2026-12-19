import FormalConjectures.ErdosProblems.«349»
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

section
open Filter
open scoped Topology

private def V : ℕ → ℤ
  | 0 => 1 | 1 => 3 | 2 => 9 | 3 => 27 | 4 => 81
  | n + 5 => V (n + 4) + V (n + 3) - V (n + 2) + V n

private lemma Vs n : (V (n + 5) : ℝ) = (V (n + 4) : ℝ) + V (n + 3) - V (n + 2) + V n := by simp only [V, Int.cast_add, Int.cast_sub]

private lemma Vg n : 1 ≤ V n ∧ V n ≤ V (n + 1) := by
  induction n using Nat.strong_induction_on with | h n ih =>
    by_cases hn : n < 4; · interval_cases n <;> decide
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    exact ⟨(ih (k + 3) (by omega)).1.trans (ih (k + 3) (by omega)).2, by rw [V]; linarith [(ih k (by omega)).1, (ih (k + 2) (by omega)).2]⟩

private lemma Vm n : (V n : ZMod 13) = 3 ^ n := by
  induction n using Nat.strong_induction_on with | h n ih =>
    by_cases hn : n < 5; · interval_cases n <;> decide
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    simp only [V, Int.cast_add, Int.cast_sub, ih (k + 4) (by omega), ih (k + 3) (by omega), ih (k + 2) (by omega), ih k (by omega), pow_add]
    rw [← (by decide : (3 : ZMod 13) ^ 4 + 3 ^ 3 - 3 ^ 2 + 1 = 3 ^ 5)]; ring

private lemma res n : 2 ≤ (2 * V n) % 13 ∧ (2 * V n) % 13 ≤ 6 := by
  have hm : ((2 * V n : ℤ) : ZMod 13) = ((2 * 3 ^ (n % 3) : ℤ) : ZMod 13) := by
    have hp : (3 : ZMod 13) ^ n = 3 ^ (n % 3) := (congrArg ((3 : ZMod 13) ^ ·) (Nat.div_add_mod n 3).symm).trans
      (by rw [pow_add, pow_mul, show (3 : ZMod 13) ^ 3 = 1 by decide, one_pow, one_mul])
    push_cast; rw [Vm, hp]
  have he := (ZMod.intCast_eq_intCast_iff' _ _ 13).1 hm; have := Nat.mod_lt n (by decide : 0 < 3)
  interval_cases h : n % 3 <;> norm_num [h] at he <;> omega

private noncomputable def err (a : ℝ) (n : ℕ) : ℝ := (V (n + 1) : ℝ) - a * V n

private lemma ct {a : ℝ} (ha : a ∈ Set.Icc (1443 / 1000 : ℝ) (1444 / 1000)) (hp : a ^ 5 - a ^ 4 - a ^ 3 + a ^ 2 - 1 = 0) (n : ℕ) (B : ℝ)
    (h : ∀ i ≤ 3, |err a (n + i)| ≤ B) : |err a (n + 10)| ≤ (19 / 20) * B := by
  have ha0 : 0 < a := by linarith [ha.1]
  have hA : a ^ 4 - a ^ 3 - a ^ 2 + a = 1 / a := (eq_div_iff ha0.ne').2 (by linear_combination hp)
  have hB : a ^ 3 - a ^ 2 - a + 1 = 1 / a ^ 2 := (eq_div_iff (pow_ne_zero 2 ha0.ne')).2 (by linear_combination hp)
  have h4 : err a (n + 4) = (1 - a) * err a (n + 3) + (1 + a - a ^ 2) * err a (n + 2) - (1 / a ^ 2) * err a (n + 1) - (1 / a) * err a n := by
    rw [← hA, ← hB]; dsimp only [err]; linear_combination Vs n - (V n : ℝ) * hp
  have h5 j : err a (j + 5) = err a (j + 4) + err a (j + 3) - err a (j + 2) + err a j := by dsimp only [err]; linear_combination Vs (j + 1) - a * Vs j
  have h10 : err a (n + 10) = 6 * err a (n + 4) + 3 * err a (n + 3) - 2 * err a (n + 2) + 3 * err a (n + 1) + 4 * err a n := by
    linear_combination h5 (n + 5) + h5 (n + 4) + 2 * h5 (n + 3) + 2 * h5 (n + 2) + 3 * h5 (n + 1) + 4 * h5 n
  have hslo := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1443 / 1000) ha.1 2; have hshi := pow_le_pow_left₀ ha0.le ha.2 2
  have hs : 0 < a ^ 2 := pow_pos ha0 2
  have mb i (hi : i ≤ 3) {c r : ℝ} (hc : |c| ≤ r) : -(r * B) ≤ c * err a (n + i) ∧ c * err a (n + i) ≤ r * B :=
    abs_le.1 (by rw [abs_mul]; exact mul_le_mul hc (h i hi) (abs_nonneg _) ((abs_nonneg _).trans hc))
  have b0 := mb 0 (by decide) (abs_le.2 ⟨by have := (div_le_iff₀ ha0).2 (by linarith [ha.1] : 1 ≤ (7 / 10 : ℝ) * a); linarith, by have := (le_div_iff₀ ha0).2 (by linarith [ha.2] : (19 / 30 : ℝ) * a ≤ 1); linarith⟩ : |4 - 6 * (1 / a)| ≤ (1 / 5 : ℝ))
  have b1 := mb 1 (by decide) (abs_le.2 ⟨by have := (div_le_iff₀ hs).2 (by linarith : 1 ≤ (8 / 15 : ℝ) * a ^ 2); linarith, by have := (le_div_iff₀ hs).2 (by linarith : (7 / 15 : ℝ) * a ^ 2 ≤ 1); linarith⟩ : |3 - 6 * (1 / a ^ 2)| ≤ (1 / 5 : ℝ))
  have b2 := mb 2 (by decide) (abs_le.2 ⟨by linarith [ha.1, ha.2], by linarith [ha.1, ha.2]⟩ : |-2 + 6 * (1 + a - a ^ 2)| ≤ (1 / 5 : ℝ))
  have b3 := mb 3 (by decide) (abs_le.2 ⟨by linarith [ha.1, ha.2], by linarith [ha.1, ha.2]⟩ : |3 + 6 * (1 - a)| ≤ (7 / 20 : ℝ))
  simp only [Nat.add_zero] at b0
  rw [show err a (n + 10) = (4 - 6 * (1 / a)) * err a n + (3 - 6 * (1 / a ^ 2)) * err a (n + 1) + (-2 + 6 * (1 + a - a ^ 2)) * err a (n + 2) + (3 + 6 * (1 - a)) * err a (n + 3) by rw [h10, h4]; ring, abs_le]
  exact ⟨by linarith only [b0.1, b1.1, b2.1, b3.1], by linarith only [b0.2, b1.2, b2.2, b3.2]⟩

private lemma se {a : ℝ} (ha : a ∈ Set.Icc (1443 / 1000 : ℝ) (1444 / 1000)) (hp : a ^ 5 - a ^ 4 - a ^ 3 + a ^ 2 - 1 = 0) {B : ℝ} (hB : 0 < B) :
    ∃ N : ℕ, ∀ n ≥ N, |err a n| ≤ B := by
  let M := ∑ i ∈ Finset.range 10, |err a i|; have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hb n : |err a n| ≤ M := by
    induction n using Nat.strong_induction_on with | h n ih =>
      by_cases hn : n < 10
      · exact Finset.single_le_sum (f := fun i => |err a i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hn)
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
      exact (ct ha hp m M (fun i hi => ih (m + i) (by omega))).trans (by linarith)
  have ht k : ∀ n ≥ 10 * k, |err a n| ≤ (19 / 20 : ℝ) ^ k * M := by
    induction k with
    | zero => simpa using fun n (_ : 0 ≤ n) => hb n
    | succ k ih => intro n hn; obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩; rw [pow_succ', mul_assoc]; exact ct ha hp m _ (fun i hi => ih (m + i) (by omega))
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < B / (M + 1)) (by norm_num : (19 / 20 : ℝ) < 1)
  have hk' := (lt_div_iff₀ (by positivity : 0 < M + 1)).1 hk
  exact ⟨10 * k, fun n hn => (ht k n hn).trans ((mul_le_mul_of_nonneg_left (by linarith : M ≤ M + 1) (by positivity)).trans hk'.le)⟩

private lemma ap {a : ℝ} (ha : a ∈ Set.Icc (1443 / 1000 : ℝ) (1444 / 1000)) (hp : a ^ 5 - a ^ 4 - a ^ 3 + a ^ 2 - 1 = 0) :
    ∃ t > (0 : ℝ), ∃ N : ℕ, ∀ n : ℕ, |(V (N + n) : ℝ) - t * a ^ n| ≤ 1 / 8 := by
  have ha1 : 1 < a := by linarith [ha.1]
  have ha0 : 0 < a := zero_lt_one.trans ha1
  let r := a⁻¹; let B := (a - 1) / 8; have hr : r < 1 := inv_lt_one_of_one_lt₀ ha1
  obtain ⟨N, hN⟩ := se ha hp (by dsimp [B]; linarith : 0 < B)
  let f n := (V (N + n) : ℝ) / a ^ n
  have hf n : dist (f n) (f (n + 1)) ≤ (B / a) * r ^ n := by
    have heq : f (n + 1) - f n = err a (N + n) / a ^ (n + 1) := by dsimp only [f, err]; rw [Nat.add_assoc, pow_succ]; field_simp [ha0.ne'] <;> ring
    rw [dist_comm, Real.dist_eq, heq, abs_div, abs_of_pos (pow_pos ha0 _)]
    exact (div_le_div_of_nonneg_right (hN (N + n) (by omega)) (by positivity)).trans_eq (by dsimp [r]; rw [inv_pow, pow_succ]; field_simp [ha0.ne'] <;> ring)
  obtain ⟨t, ht⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r (B / a) hr hf)
  have hf' n : f n - t = ((V (N + n) : ℝ) - t * a ^ n) / a ^ n := by dsimp only [f]; field_simp [ha0.ne'] <;> ring
  have hd n : (B / a) * r ^ n / (1 - r) = (1 / 8 : ℝ) / a ^ n := (div_eq_iff (sub_ne_zero.2 hr.ne')).2 (by dsimp [B, r]; rw [inv_pow]; field_simp [ha0.ne'] <;> ring)
  have he n : |(V (N + n) : ℝ) - t * a ^ n| ≤ 1 / 8 := by
    have hh := dist_le_of_le_geometric_of_tendsto r (B / a) hr hf ht n
    rwa [Real.dist_eq, hf', hd, abs_div, abs_of_pos (pow_pos ha0 _), div_le_div_iff_of_pos_right (pow_pos ha0 _)] at hh
  have h0 := abs_le.1 (he 0); simp only [Nat.add_zero, pow_zero, mul_one] at h0
  have hv : (1 : ℝ) ≤ V N := by exact_mod_cast (Vg N).1
  exact ⟨t, by linarith [h0.2], N, he⟩

private lemma ef {a t : ℝ} {N : ℕ} (he : ∀ n, |(V (N + n) : ℝ) - t * a ^ n| ≤ 1 / 8) n : Even ⌊(4 / 13 * t) * a ^ n⌋ := by
  let q := (2 * V (N + n)) / 13; let d := (2 * V (N + n)) % 13; have hd : 2 ≤ d ∧ d ≤ 6 := res _
  have eq' : 2 * (V (N + n) : ℝ) = 13 * (q : ℝ) + (d : ℝ) := by exact_mod_cast (show 2 * V (N + n) = 13 * q + d by dsimp [q, d]; omega)
  have lo : (2 : ℝ) ≤ d := by exact_mod_cast hd.1
  have hi : (d : ℝ) ≤ 6 := by exact_mod_cast hd.2
  have hh := abs_le.1 (he n); refine ⟨q, Int.floor_eq_iff.2 ?_⟩; push_cast; constructor <;> linarith only [eq', lo, hi, hh.1, hh.2]

theorem OMA.solution : type_of% @Erdos349.complete_for_alpha_in_Ioo_one_to_goldenRatio := fun good => by
  let P (a : ℝ) := a ^ 5 - a ^ 4 - a ^ 3 + a ^ 2 - 1
  obtain ⟨a, ha, hp⟩ := intermediate_value_Icc (by norm_num : (1443 / 1000 : ℝ) ≤ 1444 / 1000) (by dsimp [P]; fun_prop : Continuous P).continuousOn (show 0 ∈ Set.Icc (P (1443 / 1000)) (P (1444 / 1000)) by norm_num [P, Set.mem_Icc])
  obtain ⟨t, ht, N, he⟩ := ap ha hp
  have hs : (2 : ℝ) < √5 := (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg 5)).1 (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  obtain ⟨b, hb⟩ := eventually_atTop.1 (good (4 / 13 * t) a (by positivity) ⟨by linarith [ha.1], by linarith [ha.2]⟩)
  obtain ⟨s, hs, heq⟩ := hb (2 * max b 0 + 1) (by omega)
  have hEven : Even (∑ j ∈ s, j) := by apply Finset.even_sum; intro j hj; obtain ⟨n, rfl⟩ := hs hj; exact ef he n
  obtain ⟨j, hj⟩ := hEven; omega

end
