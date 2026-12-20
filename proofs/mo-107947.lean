import OMAStatements.S_mo_107947
import Mathlib
-- Credit: @pankajarm

namespace OMA.X317w3A

lemma keySorted (d e f : ℕ) (hd : 1 ≤ d) (hde : d ≤ e) (hef : e ≤ f)
    (h : d*e + e*f + f*d < d*e*f) : 42*(d*e + e*f + f*d) ≤ 41*(d*e*f) := by
  rcases Nat.lt_or_ge d 4 with h4 | h4
  · interval_cases d
    · nlinarith
    · rcases Nat.lt_or_ge e 6 with h6 | h6
      · interval_cases e <;> nlinarith
      · nlinarith
    · rcases Nat.lt_or_ge e 4 with h6 | h6
      · interval_cases e <;> nlinarith
      · nlinarith
  · have h1 : d*e ≤ e*f := by nlinarith
    have h2 : f*d ≤ e*f := by nlinarith
    have h3 : 4*(e*f) ≤ d*e*f := by
      calc 4*(e*f) ≤ d*(e*f) := Nat.mul_le_mul_right _ h4
        _ = d*e*f := by ring
    nlinarith

lemma key (d e f : ℕ) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f)
    (h : d*e + e*f + f*d < d*e*f) : 42*(d*e + e*f + f*d) ≤ 41*(d*e*f) := by
  rcases le_total d e with h1 | h1 <;> rcases le_total e f with h2 | h2 <;>
    rcases le_total d f with h3 | h3
  all_goals first
    | (have := keySorted d e f (by omega) (by omega) (by omega) (by linarith); linarith)
    | (have := keySorted d f e (by omega) (by omega) (by omega) (by linarith); linarith)
    | (have := keySorted e d f (by omega) (by omega) (by omega) (by linarith); linarith)
    | (have := keySorted e f d (by omega) (by omega) (by omega) (by linarith); linarith)
    | (have := keySorted f d e (by omega) (by omega) (by omega) (by linarith); linarith)
    | (have := keySorted f e d (by omega) (by omega) (by omega) (by linarith); linarith)


open OMA.S_mo_107947 in
lemma alpha_bound (d e f : ℕ) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (h : alpha d e f < 0) : alpha d e f ≤ -1/42 := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have he' : (0:ℝ) < e := by exact_mod_cast he
  have hf' : (0:ℝ) < f := by exact_mod_cast hf
  have hP : (0:ℝ) < d*e*f := by positivity
  have hid : alpha d e f * (d*e*f) = (d*e + e*f + f*d : ℝ) - d*e*f := by
    unfold alpha; field_simp; ring
  have hlt : (d*e + e*f + f*d : ℝ) < d*e*f := by nlinarith
  have hltN : d*e + e*f + f*d < d*e*f := by exact_mod_cast hlt
  have hk := key d e f hd he hf hltN
  have hkR : (42:ℝ)*(d*e + e*f + f*d) ≤ 41*(d*e*f) := by exact_mod_cast hk
  by_contra hc
  push Not at hc
  nlinarith

open OMA.S_mo_107947 in
lemma part1 (C : ℝ) (hC : 0 < C) :
    ¬ Summable (fun n : ℕ => 10 * C / (1 - (10 : ℝ) ^ alpha 4 4 (n + 3))) := by
  intro hs
  have hlow : ∀ n : ℕ, 10 * C < 10 * C / (1 - (10 : ℝ) ^ alpha 4 4 (n + 3)) := by
    intro n
    have ha : alpha 4 4 (n+3) < 0 := by
      unfold alpha
      have : (1:ℝ) / ((n+3 : ℕ) : ℝ) ≤ 1/3 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      norm_num at this ⊢; linarith
    have h1 : (10:ℝ) ^ alpha 4 4 (n+3) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ha
    have h2 : (0:ℝ) < (10:ℝ) ^ alpha 4 4 (n+3) := by positivity
    rw [lt_div_iff₀ (by linarith)]
    nlinarith
  have ht := hs.tendsto_atTop_zero
  have hev := (tendsto_order.1 ht).2 (10 * C) (by positivity)
  obtain ⟨n, hn⟩ := hev.exists
  linarith [hlow n]


lemma rdef_pos : (0:ℝ) < (10:ℝ) ^ (-(1:ℝ)/546) := by positivity

lemma rdef_lt : (10:ℝ) ^ (-(1:ℝ)/546) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

lemma rdef_pow (n : ℕ) : ((10:ℝ) ^ (-(1:ℝ)/546)) ^ n = (10:ℝ) ^ (-(n:ℝ)/546) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1; ring

open OMA.S_mo_107947 in
lemma part2 (C : ℝ) (hC : 0 < C) (d e f k : ℕ) :
    estimate C d e f k ≤ C * ((10:ℝ) ^ (-(1:ℝ)/546)) ^ (d + e + f + k) := by
  unfold estimate
  split_ifs with h
  · obtain ⟨hd, he, hf, ha, hp⟩ := h
    have hab := alpha_bound d e f hd he hf ha
    have h16 : (10:ℕ) ^ k ≤ 2 ^ (4*k) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) k
    have hm : max d (max e f) ≤ 4*k :=
      (Nat.pow_le_pow_iff_right (by norm_num)).1 (hp.trans h16)
    have hN : d + e + f + k ≤ 13*k := by
      have := le_max_left d (max e f)
      have := le_max_left e f
      have := le_max_right e f
      have := le_max_right d (max e f)
      omega
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    calc C * (10:ℝ) ^ ((k:ℝ) * alpha d e f)
        ≤ C * (10:ℝ) ^ (-((13*k : ℕ) : ℝ)/546) := by
          gcongr
          · norm_num
          · push_cast; nlinarith
      _ = C * ((10:ℝ) ^ (-(1:ℝ)/546)) ^ (13*k) := by rw [rdef_pow]
      _ ≤ C * ((10:ℝ) ^ (-(1:ℝ)/546)) ^ (d + e + f + k) := by
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one rdef_pos.le rdef_lt.le hN) hC.le
  · have := rdef_pos
    positivity

lemma geom4 (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) :
    Summable (fun p : ℕ × ℕ × ℕ × ℕ => r ^ (p.1 + p.2.1 + p.2.2.1 + p.2.2.2)) := by
  have hg := summable_geometric_of_lt_one h0 h1
  have hn : 0 ≤ fun n : ℕ => r ^ n := fun n => pow_nonneg h0 n
  have s2 := hg.mul_of_nonneg hg hn hn
  have hn2 : 0 ≤ fun x : ℕ × ℕ => r ^ x.1 * r ^ x.2 := fun x => mul_nonneg (hn _) (hn _)
  have s3 := hg.mul_of_nonneg s2 hn hn2
  have hn3 : 0 ≤ fun x : ℕ × ℕ × ℕ => r ^ x.1 * (r ^ x.2.1 * r ^ x.2.2) :=
    fun x => mul_nonneg (hn _) (hn2 _)
  have s4 := hg.mul_of_nonneg s3 hn hn3
  refine s4.congr ?_
  intro p
  simp only [pow_add]
  ring

open OMA.S_mo_107947 in
theorem fin (C : ℝ) (hC : 0 < C) :
      (¬ Summable (fun n : ℕ => 10 * C / (1 - (10 : ℝ) ^ alpha 4 4 (n + 3)))) ∧
      (∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ d e f k : ℕ, estimate C d e f k ≤ C * r ^ (d + e + f + k)) ∧
      Summable (fun p : ℕ × ℕ × ℕ × ℕ => estimate C p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  refine ⟨part1 C hC, ⟨_, rdef_pos, rdef_lt, part2 C hC⟩, ?_⟩
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => part2 C hC _ _ _ _)
    ((geom4 _ rdef_pos.le rdef_lt).mul_left C)
  unfold estimate
  split_ifs
  · positivity
  · exact le_refl _

end OMA.X317w3A

theorem OMA.solution : type_of% @OMA.S_mo_107947.main := fun C hC => OMA.X317w3A.fin C hC
