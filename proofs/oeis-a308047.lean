import OMAStatements.S_oeis_a308047
import Mathlib

namespace OMA.P_oeis_a308047

open OMA.S_oeis_a308047
open DihedralGroup

private abbrev Allowed {n : ℕ} (S : Set (DihedralGroup n)) (w : List (DihedralGroup n)) :=
  ∀ x ∈ w, x ∈ S

/-- A common label for the rotation and reflection paired by left multiplication by `sr b`. -/
private def label {n : ℕ} (b : ZMod n) : DihedralGroup n → ZMod n
  | r i => i
  | sr i => i - b

private lemma label_mul {n : ℕ} (b : ZMod n) (g h s : DihedralGroup n)
    (he : label b g = label b h) : label b (g * s) = label b (h * s) := by
  have hr (x : DihedralGroup n) (i : ZMod n) : label b (x * r i) = label b x + i := by
    cases x <;> simp [label] <;> abel
  have hs (x : DihedralGroup n) (i : ZMod n) : label b (x * sr i) = i - b - label b x := by
    cases x <;> simp [label] <;> abel
  cases s <;> simp only [hr, hs, he]

private lemma reflection_in_generators {n : ℕ} (S : Set (DihedralGroup n))
    (hS : ∀ g : DihedralGroup n, ∃ w, Allowed S w ∧ w.prod = g) :
    ∃ b : ZMod n, sr b ∈ S := by
  by_contra! hn
  have hrot : ∀ w : List (DihedralGroup n), Allowed S w → ∃ i : ZMod n, w.prod = r i := by
    intro w
    induction w with
    | nil => exact fun _ => ⟨0, rfl⟩
    | cons x w ih =>
      intro hw
      obtain ⟨i, hi⟩ := ih fun y hy => hw y (List.mem_cons_of_mem _ hy)
      cases x with
      | r j => exact ⟨j + i, by simp [hi]⟩
      | sr j => exact (hn j (hw _ (by simp))).elim
  obtain ⟨w, hw, he⟩ := hS (sr 0)
  obtain ⟨i, hi⟩ := hrot w hw
  rw [he] at hi
  contradiction

private noncomputable def dist {n : ℕ} (S : Set (DihedralGroup n)) (b j : ZMod n) : ℕ :=
  sInf {k | ∃ w, Allowed S w ∧ label b w.prod = j ∧ w.length = k}

private lemma dist_le {n : ℕ} {S : Set (DihedralGroup n)} {b : ZMod n}
    {w : List (DihedralGroup n)} (hw : Allowed S w) : dist S b (label b w.prod) ≤ w.length :=
  Nat.sInf_le ⟨w, hw, rfl, rfl⟩

private lemma dist_spec {n : ℕ} {S : Set (DihedralGroup n)} (b j : ZMod n)
    (hS : ∀ g : DihedralGroup n, ∃ w, Allowed S w ∧ w.prod = g) :
    ∃ w, Allowed S w ∧ label b w.prod = j ∧ w.length = dist S b j := by
  obtain ⟨w, hw, he⟩ := hS (r j)
  unfold dist
  exact Nat.sInf_mem
    (s := {k : ℕ | ∃ v, Allowed S v ∧ label b v.prod = j ∧ v.length = k})
    ⟨w.length, w, hw, by simp [he, label], rfl⟩

/-- A ball of labels gains an element at each step until it contains all labels. -/
private lemma growth {n : ℕ} [NeZero n] (S : Set (DihedralGroup n)) (b : ZMod n)
    (hS : ∀ g : DihedralGroup n, ∃ w, Allowed S w ∧ w.prod = g) :
    ∀ k < n, k + 1 ≤ (Finset.univ.filter fun j => dist S b j ≤ k).card := by
  classical
  let B (k : ℕ) := (Finset.univ : Finset (ZMod n)).filter fun j => dist S b j ≤ k
  have h0 : (0 : ZMod n) ∈ B 0 := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have hw : Allowed S [] := by
      intro x hx
      simp only [List.not_mem_nil] at hx
    exact dist_le (b := b) hw
  have inc (k : ℕ) : B k ⊆ B (k + 1) := by
    intro j hj
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    omega
  have full (k : ℕ) (hf : B k = B (k + 1)) : B k = Finset.univ := by
    have enter (w : List (DihedralGroup n)) (hw : Allowed S w) : label b w.prod ∈ B k := by
      induction w using List.reverseRecOn with
      | nil =>
        change (0 : ZMod n) ∈ B k
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h0).2.trans (Nat.zero_le k)⟩
      | append_singleton w s ih =>
        have old : Allowed S w := fun x hx => hw x (List.mem_append_left _ hx)
        have hs : s ∈ S := hw s (by simp)
        have hk := ih old
        obtain ⟨v, hv, he, hl⟩ := dist_spec b (label b w.prod) hS
        have hshort : v.length ≤ k := by simpa [B, ← hl] using hk
        have hv' : Allowed S (v ++ [s]) := by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hv x hx
          · simpa using (List.mem_singleton.mp hx ▸ hs : x ∈ S)
        have hh := dist_le (b := b) hv'
        have he' : label b (v.prod * s) = label b (w.prod * s) := label_mul b _ _ _ he
        simp only [List.prod_append, List.prod_singleton, he', List.length_append,
          List.length_singleton] at hh ⊢
        rw [hf]
        simpa [B] using hh.trans (Nat.succ_le_succ hshort)
    apply Finset.eq_univ_of_forall
    intro j
    obtain ⟨w, hw, he⟩ := hS (r j)
    simpa [he, label] using enter w hw
  intro k hk
  induction k with
  | zero => exact Finset.card_pos.mpr ⟨0, h0⟩
  | succ k ih =>
    change k + 2 ≤ (B (k + 1)).card
    have hpre := ih (by omega)
    change k + 1 ≤ (B k).card at hpre
    by_cases he : B k = B (k + 1)
    · rw [← he, full k he, Finset.card_univ, ZMod.card]
      omega
    · have hs : (B k).card < (B (k + 1)).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inc k, he⟩)
      omega

private noncomputable def weight (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1) + 1 / ((j : ℝ) + 2)

private lemma weight_antitone : Antitone weight := by
  intro i j hij
  unfold weight
  gcongr

/-- Choose one more label at each radius and sum the resulting reciprocal lower bounds. -/
private lemma distance_sum {n : ℕ} [NeZero n] (S : Set (DihedralGroup n)) (b : ZMod n)
    (hS : ∀ g : DihedralGroup n, ∃ w, Allowed S w ∧ w.prod = g) :
    ∑ i ∈ Finset.range n, weight i ≤ ∑ j : ZMod n, weight (dist S b j) := by
  classical
  have build : ∀ k ≤ n, ∃ t : Finset (ZMod n), t.card = k ∧
      ∑ i ∈ Finset.range k, weight i ≤ ∑ j ∈ t, weight (dist S b j) := by
    intro k hk
    induction k with
    | zero => exact ⟨∅, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨t, ht, hsum⟩ := ih (by omega)
      have hg := growth S b hS k (by omega)
      let B := (Finset.univ : Finset (ZMod n)).filter fun j => dist S b j ≤ k
      have hn : ¬ B ⊆ t := fun h => by
        have hcard := Finset.card_le_card h
        change k + 1 ≤ B.card at hg
        omega
      obtain ⟨j, hj, hnot⟩ := Finset.not_subset.mp hn
      have hd : dist S b j ≤ k := by simpa [B] using hj
      refine ⟨insert j t, by simp [hnot, ht], ?_⟩
      rw [Finset.sum_range_succ, Finset.sum_insert hnot]
      exact add_le_add hsum (weight_antitone hd) |>.trans (by rw [add_comm])
  obtain ⟨t, ht, hs⟩ := build n le_rfl
  have ht' : t = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ t)
    simp [ht, ZMod.card]
  simpa [ht'] using hs

private lemma pair_bound {n : ℕ} {S : Set (DihedralGroup n)} {b : ZMod n} (hb : sr b ∈ S)
    (hS : ∀ g : DihedralGroup n, ∃ w, Allowed S w ∧ w.prod = g) (j : ZMod n) :
    weight (dist S b j) ≤
      1 / ((wordLength S (r j) : ℝ) + 1) + 1 / ((wordLength S (sr (b + j)) : ℝ) + 1) := by
  obtain ⟨w, hw, he, hl⟩ := dist_spec b j hS
  have hcons : Allowed S (sr b :: w) := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hb
    · exact hw x hx
  have ha : wordLength S w.prod ≤ dist S b j := Nat.sInf_le ⟨w, hw, rfl, hl⟩
  have hc : wordLength S (sr b * w.prod) ≤ dist S b j + 1 :=
    Nat.sInf_le ⟨sr b :: w, hcons, rfl, by simp [hl]⟩
  have bound (x y : ℕ) (hxy : x ≤ y) : (1 : ℝ) / ((y : ℝ) + 1) ≤ 1 / ((x : ℝ) + 1) := by
    gcongr
  unfold weight
  rw [show (dist S b j : ℝ) + 2 = ((dist S b j + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
  rcases h : w.prod with i | i
  · simp only [h, label] at he
    subst i
    simp only [h, sr_mul_r] at ha hc
    exact add_le_add (bound _ _ ha) (bound _ _ hc)
  · have hi : i = b + j := by
      simp only [h, label] at he
      linear_combination he
    subst i
    simp [h] at ha hc
    exact (add_le_add (bound _ _ ha) (bound _ _ hc)).trans (by rw [add_comm])

private lemma harmonic_bound {n : ℕ} [NeZero n] (S : Set (DihedralGroup n))
    (hS : ∀ g : DihedralGroup n, ∃ w, Allowed S w ∧ w.prod = g) :
    ∑ i ∈ Finset.range n, weight i ≤ groupHarmonic S := by
  obtain ⟨b, hb⟩ := reflection_in_generators S hS
  let e : ZMod n ⊕ ZMod n ≃ DihedralGroup n :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.addLeft b)).trans equivSum.symm
  refine (distance_sum S b hS).trans ?_
  unfold groupHarmonic
  rw [← e.sum_comp, Fintype.sum_sum_type]
  change _ ≤ (∑ j : ZMod n, 1 / ((wordLength S (r j) : ℝ) + 1)) +
    (∑ j : ZMod n, 1 / ((wordLength S (sr (b + j)) : ℝ) + 1))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => pair_bound hb hS j

private def T (n : ℕ) : ℚ := harmonic n + harmonic (n + 1) - 1

private lemma weight_sum (n : ℕ) : ∑ i ∈ Finset.range n, weight i = (T n : ℝ) := by
  induction n with
  | zero => norm_num [T]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [T, harmonic_succ, Rat.cast_add, Rat.cast_sub, Rat.cast_one, Rat.cast_inv,
      Rat.cast_natCast, Nat.cast_add, Nat.cast_one, weight, one_div]
    ring

private def expLower (t : ℚ) : ℚ := ∑ i ∈ Finset.range 10, t ^ i / i.factorial

private def logLower (t : ℚ) : ℚ :=
  2 * ∑ i ∈ Finset.range 4, ((t - 1) / (t + 1)) ^ (2 * i + 1) / (2 * i + 1)

private lemma indexSum_range (n : ℕ) :
    indexSum n = ∑ d ∈ Finset.range (n + 1), if d ∣ n then d ^ 2 + 2 * d else 0 := by
  rw [indexSum, Nat.divisors, Finset.sum_filter]
  apply Finset.sum_subset
  · intro d hd
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hd).2
  · intro d hd hnot
    have hlt := Finset.mem_range.mp hd
    have he : d = 0 := by
      by_contra h
      exact hnot (Finset.mem_Ico.mpr ⟨by omega, hlt⟩)
    simp [he]

set_option maxHeartbeats 2500000 in
private lemma finite_check (n : ℕ) (hn : 0 < n) (hn' : n < 40) :
    (indexSum n : ℚ) ≤ T n + expLower (T n) * logLower (T n) := by
  interval_cases n <;>
    norm_num [indexSum_range, T, harmonic, expLower, logLower, Finset.sum_range_succ]

private lemma expLower_le (t : ℚ) (ht : 0 ≤ t) : (expLower t : ℝ) ≤ Real.exp (t : ℝ) := by
  push_cast [expLower]
  exact Real.sum_le_exp_of_nonneg (by exact_mod_cast ht) _

private lemma logLower_le (t : ℚ) (ht : 1 ≤ t) : (logLower t : ℝ) ≤ Real.log (t : ℝ) := by
  have htr : (1 : ℝ) ≤ t := by exact_mod_cast ht
  let x : ℝ := ((t : ℝ) - 1) / ((t : ℝ) + 1)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx' : x < 1 := by
    dsimp [x]
    rw [div_lt_one (by positivity)]
    linarith
  have he : (1 + x) / (1 - x) = (t : ℝ) := by
    dsimp [x]
    field_simp
    ring
  have h := Real.sum_range_le_log_div hx hx' 4
  rw [he] at h
  push_cast [logLower]
  change 2 * (∑ i ∈ Finset.range 4, x ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) ≤ _
  linarith

private lemma harmonic_mono : Monotone (fun n => (harmonic n : ℝ)) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [harmonic_succ, Rat.cast_add]
  exact le_add_of_nonneg_right (by positivity)

private lemma T_mono : Monotone (fun n => (T n : ℝ)) := by
  intro a b h
  simp only [T, Rat.cast_sub, Rat.cast_add, Rat.cast_one]
  have ha := harmonic_mono h
  have hb := harmonic_mono (Nat.succ_le_succ h)
  change (harmonic a : ℝ) ≤ harmonic b at ha
  change (harmonic (a + 1) : ℝ) ≤ harmonic (b + 1) at hb
  linarith

private lemma T_lower (n : ℕ) (hn : 0 < n) : 1 ≤ (T n : ℝ) := by
  have h1 : (1 : ℝ) ≤ (T 1 : ℝ) := by
    norm_num [T, harmonic, Finset.sum_range_succ]
  exact h1.trans (T_mono (by omega : 1 ≤ n))

private lemma sum_Icc_succ (f : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 (n + 1), f j = (∑ j ∈ Finset.Icc 1 n, f j) + f (n + 1) := by
  have h : insert (n + 1) (Finset.Icc 1 n) = Finset.Icc 1 (n + 1) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [← h, Finset.sum_insert (by simp), add_comm]

private lemma recip_sum (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / j = (harmonic n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ, ih, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, one_div]

private lemma recip_sq_aux (n : ℕ) (hn : 2 ≤ n) :
    ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ)^2 ≤ 7 / 4 - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [show Finset.Icc 1 2 = {1, 2} by decide]
  | succ n hn ih =>
    rw [sum_Icc_succ]
    push_cast
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1 : 0 < (n : ℝ) + 1 := by positivity
    have hstep : (1 : ℝ) / ((n : ℝ) + 1)^2 ≤ 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
      field_simp
      nlinarith
    linarith

private lemma harmonic_upper (n : ℕ) (hn : 8 ≤ n) :
    (harmonic n : ℝ) ≤ 3 + ((n : ℝ) - 8) / 9 := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num [harmonic, Finset.sum_range_succ]
  | succ n hn ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    push_cast
    have hden : (9 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 9 ≤ n + 1)
    have hinv : ((n : ℝ) + 1)⁻¹ ≤ (9 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hden
    linarith

private lemma indexSum_upper {n : ℕ} (hn : 40 ≤ n) :
    (indexSum n : ℝ) ≤ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2) := by
  have hn0 : 0 < n := by omega
  have hdiv : n.divisors ⊆ Finset.Icc 1 n := by
    intro d hd
    have hdvd := Nat.dvd_of_mem_divisors hd
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdvd hn0, Nat.le_of_dvd hn0 hdvd⟩
  let f (d : ℕ) : ℝ := ((n : ℝ) / d)^2 + 2 * ((n : ℝ) / d)
  have hh : (indexSum n : ℝ) = ∑ d ∈ n.divisors, f d := by
    unfold indexSum
    push_cast
    rw [← Nat.sum_div_divisors n (fun d : ℕ => (d : ℝ)^2 + 2 * d)]
    apply Finset.sum_congr rfl
    intro d hd
    have hdd := Nat.dvd_of_mem_divisors hd
    have hdp : 0 < d := Nat.pos_of_dvd_of_pos hdd hn0
    have hdn : (d : ℝ) ≠ 0 := by positivity
    simp [f, Nat.cast_div hdd hdn]
  have hnon : (∑ d ∈ n.divisors, f d) ≤ ∑ d ∈ Finset.Icc 1 n, f d := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hdiv (fun d _ _ => by dsimp [f]; positivity)
  have hre : (∑ d ∈ Finset.Icc 1 n, f d) =
      (n : ℝ)^2 * (∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / (d : ℝ)^2) +
        2 * (n : ℝ) * (harmonic n : ℝ) := by
    rw [← recip_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    have hdp : 0 < d := (Finset.mem_Icc.mp hd).1
    have hd' : (d : ℝ) ≠ 0 := by positivity
    dsimp [f]
    field_simp
  rw [hh]
  apply hnon.trans
  rw [hre]
  have hsq := recip_sq_aux n (by omega)
  have hsq' : (∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / (d : ℝ)^2) ≤ 7 / 4 :=
    hsq.trans (sub_le_self _ (by positivity))
  have hH := harmonic_upper n (by omega)
  have hm₁ := mul_le_mul_of_nonneg_left hsq' (sq_nonneg (n : ℝ))
  have hm₂ := mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ 2 * (n : ℝ))
  nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n : ℝ)]

/-- The harmonic lower bound makes the exponential dominate the divisor sum for `n ≥ 40`. -/
private lemma elementary_large {n : ℕ} (hn : 40 ≤ n) :
    (indexSum n : ℝ) ≤ (T n : ℝ) + Real.exp (T n : ℝ) * Real.log (T n : ℝ) := by
  have hH (k : ℕ) (hk : 6 ≤ k) :
      (1 / 2 : ℝ) + Real.log ((k : ℝ) + 1) ≤ (harmonic k : ℝ) := by
    have h := Real.one_half_lt_eulerMascheroniSeq_six.le.trans
      (Real.strictMono_eulerMascheroniSeq.monotone hk)
    simp only [Real.eulerMascheroniSeq] at h
    linarith
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have hn2 : 0 < (n : ℝ) + 2 := by positivity
  have he : ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤ Real.exp (T n : ℝ) := by
    have hm := hH n (by omega)
    have hm' := hH (n + 1) (by omega)
    have hh : Real.log ((n : ℝ) + 1) + Real.log ((n : ℝ) + 2) ≤ (T n : ℝ) := by
      push_cast at hm'
      rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring] at hm'
      simp only [T, Rat.cast_sub, Rat.cast_add, Rat.cast_one]
      linarith
    rw [← Real.log_mul hn1.ne' hn2.ne'] at hh
    exact (Real.log_le_iff_le_exp (by positivity)).mp hh
  have hT : Real.exp 2 ≤ (T n : ℝ) := by
    have h40 : (15 / 2 : ℝ) ≤ (T 40 : ℝ) := by
      norm_num [T, harmonic, Finset.sum_range_succ]
    have he2 : Real.exp 2 < (15 / 2 : ℝ) := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    exact he2.le.trans (h40.trans (T_mono hn))
  have hl : (2 : ℝ) ≤ Real.log (T n : ℝ) := by
    simpa using Real.log_le_log (Real.exp_pos 2) hT
  have upper : (indexSum n : ℝ) ≤ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2) := by
    exact indexSum_upper hn
  have hmul := mul_le_mul he hl (by norm_num : (0 : ℝ) ≤ 2) (Real.exp_nonneg _)
  linarith [T_lower n (by omega)]

private lemma elementary (n : ℕ) (hn : 0 < n) :
    (indexSum n : ℝ) ≤ (T n : ℝ) + Real.exp (T n : ℝ) * Real.log (T n : ℝ) := by
  by_cases h : 40 ≤ n
  · exact elementary_large h
  have ht := T_lower n hn
  have htq : (1 : ℚ) ≤ T n := by exact_mod_cast ht
  have hh := finite_check n hn (by omega)
  have hhr : (indexSum n : ℝ) ≤ (T n : ℝ) + (expLower (T n) : ℝ) * (logLower (T n) : ℝ) := by
    exact_mod_cast hh
  apply hhr.trans
  apply add_le_add_right
  refine mul_le_mul (expLower_le _ (by linarith)) (logLower_le _ htq) ?_ (Real.exp_nonneg _)
  push_cast [logLower]
  positivity

end OMA.P_oeis_a308047

open OMA.S_oeis_a308047 OMA.P_oeis_a308047 in
theorem OMA.solution : type_of% @OMA.S_oeis_a308047.main := by
  intro n hn S hS
  have h := harmonic_bound S hS
  rw [weight_sum] at h
  have ht := T_lower n (NeZero.pos n)
  have hlog := Real.log_le_log (by linarith : (0 : ℝ) < (T n : ℝ)) h
  have hm := mul_le_mul (Real.exp_le_exp.mpr h) hlog (Real.log_nonneg ht)
    (Real.exp_nonneg _)
  exact (elementary n (NeZero.pos n)).trans (add_le_add h hm)
