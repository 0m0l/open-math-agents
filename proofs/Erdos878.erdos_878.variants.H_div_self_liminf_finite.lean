import FormalConjectures.ErdosProblems.«878»
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds

open Finset Filter Real

namespace OMA.E878

private lemma inv_sq (T : Finset ℕ) {a : ℕ} (ha : 0 < a) (hT : ∀ n ∈ T, a ≤ n) :
    (∑ n ∈ T, 1 / (n : ℝ) ^ 2) ≤ 2 / (a : ℝ) := by
  let b := max a (T.sup id + 1)
  have hsub : T ⊆ Ico a b := fun n hn =>
    mem_Ico.2 ⟨hT n hn, (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)).trans_le (le_max_right _ _)⟩
  have hs : (∑ n ∈ Ico a b, (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))) = 1 / a - 1 / b := by
    rw [sum_Ico_eq_sub _ (le_max_left _ _), sum_range_sub', sum_range_sub']; ring
  calc ∑ n ∈ T, 1 / (n : ℝ) ^ 2 ≤ ∑ n ∈ Ico a b, 1 / (n : ℝ) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ ∑ n ∈ Ico a b, 2 * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := sum_le_sum fun n hn => by
        have : (1 : ℝ) ≤ n := by exact_mod_cast ha.trans_le (mem_Ico.1 hn).1
        push_cast; field_simp; nlinarith
    _ = 2 * (1 / (a : ℝ) - 1 / b) := by rw [← mul_sum, hs]
    _ ≤ 2 / a := by rw [mul_sub, mul_one_div]; linarith [show (0 : ℝ) ≤ 2 * (1 / b) by positivity]

private lemma prime_block (P : Finset ℕ) {j : ℕ} (hj : 0 < j) (hP : ∀ p ∈ P, p.Prime ∧ Nat.log 2 p = j) :
    (∑ p ∈ P, 1 / ((p : ℝ) * log p)) ≤ (4 / log 2) * (1 / (j : ℝ) ^ 2) := by
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hjR : 0 < (j : ℝ) := by exact_mod_cast hj
  have hb : P ⊆ (2 ^ (j + 1)).primesLE := fun p hp =>
    Nat.mem_primesLE.2 ⟨((hP p hp).2 ▸ Nat.lt_pow_succ_log_self (b := 2) (by decide) p).le, (hP p hp).1⟩
  have hθ := Chebyshev.theta_le_log4_mul_x (x := ((2 ^ (j + 1) : ℕ) : ℝ)) (by positivity)
  rw [Chebyshev.theta_eq_sum_primesLE_log] at hθ
  have hPt := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => log (p : ℝ)) hb fun p hp _ =>
    log_nonneg (by exact_mod_cast (Nat.one_lt_of_mem_primesLE hp).le)
  let d : ℝ := 2 ^ j * ((j : ℝ) * log 2) ^ 2
  have hd : 0 < d := by positivity
  calc ∑ p ∈ P, 1 / ((p : ℝ) * log p) ≤ ∑ p ∈ P, log p / d := sum_le_sum fun p hp => by
        obtain ⟨hp', hl⟩ := hP p hp
        have h₁ : (2 : ℝ) ^ j ≤ p := by exact_mod_cast hl ▸ Nat.pow_log_le_self 2 hp'.ne_zero
        have h₂ : (j : ℝ) * log 2 ≤ log p := by simpa [log_pow] using log_le_log (by positivity : 0 < (2 : ℝ) ^ j) h₁
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hp'.pos
        have hpl : 0 < log p := log_pos (by exact_mod_cast hp'.one_lt)
        rw [div_le_div_iff₀ (mul_pos hp0 hpl) hd, one_mul]; dsimp [d]
        nlinarith [mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) h₂ 2) (by positivity) (by positivity)]
    _ = (∑ p ∈ P, log (p : ℝ)) / d := (sum_div ..).symm
    _ ≤ (log 4 * ((2 ^ (j + 1) : ℕ) : ℝ)) / d := div_le_div_of_nonneg_right (hPt.trans hθ) hd.le
    _ = (4 / log 2) * (1 / (j : ℝ) ^ 2) := by
        dsimp [d]; push_cast
        have : log 4 = 2 * log 2 := by rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, log_pow]; norm_num
        rw [pow_succ, this]; field_simp; ring

private lemma prime_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∑ p ∈ P, 1 / ((p : ℝ) * log p)) ≤ 8 / log 2 := by
  let J := P.image (Nat.log 2)
  have hJ j (hj : j ∈ J) : 1 ≤ j := by
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hj
    exact Nat.le_log_of_pow_le (by decide) (by simpa using (hP p hp).two_le)
  calc ∑ p ∈ P, 1 / ((p : ℝ) * log p)
      = ∑ j ∈ J, ∑ p ∈ P.filter (Nat.log 2 · = j), 1 / ((p : ℝ) * log p) :=
        (sum_fiberwise_of_maps_to (fun _ hp => mem_image_of_mem _ hp) _).symm
    _ ≤ ∑ j ∈ J, (4 / log 2) * (1 / (j : ℝ) ^ 2) :=
        sum_le_sum fun j hj => prime_block _ (hJ j hj) fun p hp => ⟨hP p (mem_filter.1 hp).1, (mem_filter.1 hp).2⟩
    _ ≤ (4 / log 2) * (2 / (1 : ℝ)) := by
        rw [← mul_sum]
        simpa only [Nat.cast_one] using mul_le_mul_of_nonneg_left (inv_sq J (a := 1) (by decide) hJ)
          (div_nonneg (by norm_num) (log_nonneg (by norm_num)))
    _ = 8 / log 2 := by ring

private lemma one_prime_block (B : Finset ℕ) {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hB : ∀ n ∈ B, 0 < n ∧ p ∣ n ∧ Nat.log p n = k) :
    (∑ n ∈ B, (p : ℝ) ^ Nat.log p n / (n : ℝ) ^ 2) ≤ 2 / p := by
  let T := B.image (· / p)
  have hinj : Set.InjOn (· / p) (B : Set ℕ) := fun n hn m hm h =>
    (Nat.div_mul_cancel (hB n (mem_coe.1 hn)).2.1).symm.trans ((congrArg (· * p) h).trans (Nat.div_mul_cancel (hB m (mem_coe.1 hm)).2.1))
  have hT m (hm : m ∈ T) : p ^ (k - 1) ≤ m := by
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hm
    obtain ⟨hn0, _, hnk⟩ := hB n hn
    have h1 := Nat.pow_log_le_self p hn0.ne'
    rw [hnk, show p ^ k = p ^ (k - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hk]] at h1
    exact (Nat.le_div_iff_mul_le hp.pos).2 h1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  calc ∑ n ∈ B, (p : ℝ) ^ Nat.log p n / (n : ℝ) ^ 2
      = ((p : ℝ) ^ k / (p : ℝ) ^ 2) * ∑ m ∈ T, 1 / (m : ℝ) ^ 2 := by
        rw [mul_sum, sum_image hinj]
        refine sum_congr rfl fun n hn => ?_
        obtain ⟨hn0, hnp, hnk⟩ := hB n hn
        have hm0 : (n / p : ℕ) ≠ 0 := fun h => hn0.ne' (by simpa [h] using (Nat.div_mul_cancel hnp).symm)
        have hn' : ((n / p : ℕ) : ℝ) * p = n := by exact_mod_cast Nat.div_mul_cancel hnp
        rw [hnk, ← hn', mul_pow]; field_simp
    _ ≤ ((p : ℝ) ^ k / (p : ℝ) ^ 2) * (2 / ((p ^ (k - 1) : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (inv_sq T (Nat.pow_pos hp.pos) hT) (by positivity)
    _ = 2 / p := by
        push_cast; rw [show k = (k - 1) + 1 by omega, pow_succ, show k - 1 + 1 - 1 = k - 1 by omega]; field_simp

private lemma one_prime_sum {p X : ℕ} (hp : p.Prime) :
    (∑ n ∈ (Icc 1 X).filter (p ∣ ·), (p : ℝ) ^ Nat.log p n / (n : ℝ) ^ 2) ≤
      2 * log X * (1 / ((p : ℝ) * log p)) := by
  let B := (Icc 1 X).filter (p ∣ ·)
  let J := Icc 1 (Nat.log p X)
  have hm n (hn : n ∈ B) : Nat.log p n ∈ J := by
    obtain ⟨hn, hpn⟩ := mem_filter.1 hn; obtain ⟨hn0, hnX⟩ := mem_Icc.1 hn
    exact mem_Icc.2 ⟨Nat.le_log_of_pow_le hp.one_lt (by simpa using Nat.le_of_dvd hn0 hpn), Nat.log_monotone hnX⟩
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hL : (Nat.log p X : ℝ) * log p ≤ log X := by
    rcases eq_or_ne X 0 with rfl | hX
    · simp
    · simpa [log_pow] using log_le_log (by positivity : 0 < (p : ℝ) ^ Nat.log p X)
        (by exact_mod_cast Nat.pow_log_le_self p hX)
  have hpl : 0 < log (p : ℝ) := log_pos (by exact_mod_cast hp.one_lt)
  calc ∑ n ∈ B, (p : ℝ) ^ Nat.log p n / (n : ℝ) ^ 2
      = ∑ k ∈ J, ∑ n ∈ B.filter (Nat.log p · = k), (p : ℝ) ^ Nat.log p n / (n : ℝ) ^ 2 :=
        (sum_fiberwise_of_maps_to hm _).symm
    _ ≤ ∑ _ ∈ J, 2 / (p : ℝ) := sum_le_sum fun k hk => one_prime_block _ hp (mem_Icc.1 hk).1 fun n hn => by
        obtain ⟨hn, hnk⟩ := mem_filter.1 hn
        exact ⟨(mem_Icc.1 (mem_filter.1 hn).1).1, (mem_filter.1 hn).2, hnk⟩
    _ = (Nat.log p X : ℝ) * (2 / p) := by simp [J, Nat.card_Icc, nsmul_eq_mul]
    _ ≤ (log X / log p) * (2 / p) := mul_le_mul_of_nonneg_right ((le_div_iff₀ hpl).2 hL) (by positivity)
    _ = _ := by ring

private lemma H_weighted (X : ℕ) :
    (∑ x ∈ Icc 1 X, Erdos878.H x / (x : ℝ) ^ 2) ≤ 4 * (8 / log 2) * log X := by
  let I := Icc 1 X
  let P := X.primesLE
  let tf (p n : ℕ) : ℝ := if p ∣ n then (p : ℝ) ^ Nat.log p n / (n : ℝ) ^ 2 else 0
  have hf : (∑ n ∈ I, (Erdos878.f n : ℝ) / (n : ℝ) ^ 2) ≤ 2 * log X * (8 / log 2) := by
    have ht n (hn : n ∈ I) : (Erdos878.f n : ℝ) / (n : ℝ) ^ 2 = ∑ p ∈ P, tf p n := by
      have hp : n.primeFactors = P.filter (· ∣ n) := by
        ext p; obtain ⟨hn0, hnX⟩ := mem_Icc.1 hn
        simp only [Nat.mem_primeFactors, mem_filter, P, Nat.mem_primesLE]
        exact ⟨fun ⟨hp, h, _⟩ => ⟨⟨(Nat.le_of_dvd hn0 h).trans hnX, hp⟩, h⟩, fun ⟨⟨_, hp⟩, h⟩ => ⟨hp, h, by omega⟩⟩
      rw [Erdos878.f, Nat.cast_sum, sum_div, hp, sum_filter]; simp [tf, Nat.cast_pow]
    calc ∑ n ∈ I, (Erdos878.f n : ℝ) / (n : ℝ) ^ 2 = ∑ n ∈ I, ∑ p ∈ P, tf p n := sum_congr rfl ht
      _ = ∑ p ∈ P, ∑ n ∈ I, tf p n := sum_comm
      _ ≤ ∑ p ∈ P, 2 * log X * (1 / ((p : ℝ) * log p)) := sum_le_sum fun p hp => by
          dsimp [tf]; rw [← sum_filter]; exact one_prime_sum (Nat.prime_of_mem_primesLE hp)
      _ ≤ 2 * log X * (8 / log 2) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (prime_bound _ fun _ => Nat.prime_of_mem_primesLE) (by positivity)
  let tH (x n : ℕ) : ℝ := if n < x then ((Erdos878.f n : ℝ) / n) * (1 / (x : ℝ) ^ 2) else 0
  calc ∑ x ∈ I, Erdos878.H x / (x : ℝ) ^ 2
      = ∑ x ∈ I, ∑ n ∈ I, tH x n := sum_congr rfl fun x hx => by
        have hI : I.filter (· < x) = Ico 1 x := by
          ext n; have := (mem_Icc.1 hx).2; simp only [I, mem_filter, mem_Icc, mem_Ico]; omega
        rw [Erdos878.H, sum_div]; dsimp [tH]; rw [← sum_filter, hI]
        exact sum_congr rfl fun _ _ => by ring
    _ = ∑ n ∈ I, ∑ x ∈ I, tH x n := sum_comm
    _ ≤ ∑ n ∈ I, 2 * ((Erdos878.f n : ℝ) / (n : ℝ) ^ 2) := sum_le_sum fun n hn => by
        dsimp [tH]; rw [← sum_filter, ← mul_sum]
        calc ((Erdos878.f n : ℝ) / n) * ∑ x ∈ I.filter (n < ·), 1 / (x : ℝ) ^ 2
            ≤ ((Erdos878.f n : ℝ) / n) * (2 / n) :=
              mul_le_mul_of_nonneg_left (inv_sq _ (mem_Icc.1 hn).1 fun _ hx => (mem_filter.1 hx).2.le) (by positivity)
          _ = _ := by ring
    _ ≤ 2 * (2 * log X * (8 / log 2)) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hf (by norm_num)
    _ = _ := by ring

end OMA.E878

open OMA.E878 in
theorem OMA.solution : type_of% @Erdos878.erdos_878.variants.H_div_self_liminf_finite := by
  let C := 4 * (8 / log 2) + 1
  refine ⟨C, ?_⟩
  by_contra h
  obtain ⟨M, hM⟩ := eventually_atTop.1 (not_frequently.1 h)
  let K := C * ∑ x ∈ Ico 1 M, 1 / (x : ℝ)
  obtain ⟨X, hX⟩ := eventually_atTop.1 ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop K)
  let N := max (max M X) 1
  have hMN : M ≤ N := (le_max_left _ _).trans (le_max_left _ _)
  have hNK : K < log (N : ℝ) := hX N ((le_max_right _ _).trans (le_max_left _ _))
  let T := (Icc 1 N).filter (M ≤ ·)
  have ht : (∑ x ∈ T, 1 / (x : ℝ)) + ∑ x ∈ Ico 1 M, 1 / (x : ℝ) = ∑ x ∈ Icc 1 N, 1 / (x : ℝ) := by
    classical
    have hs : (Icc 1 N).filter (fun x => ¬ M ≤ x) = Ico 1 M := by ext x; simp only [mem_filter, mem_Icc, mem_Ico]; omega
    rw [← hs, show T = (Icc 1 N).filter (M ≤ ·) by rfl, sum_filter_add_sum_filter_not]
  have harm : log (N : ℝ) ≤ ∑ x ∈ Icc 1 N, 1 / (x : ℝ) := by
    have h1 := log_add_one_le_harmonic N
    rw [harmonic_eq_sum_Icc] at h1; push_cast at h1
    exact (log_le_log (by exact_mod_cast le_max_right (max M X) 1) (by linarith : (N : ℝ) ≤ N + 1)).trans (by simpa [one_div] using h1)
  have htot : C * (∑ x ∈ Icc 1 N, 1 / (x : ℝ)) ≤ 4 * (8 / log 2) * log N + K := by
    rw [← ht, mul_add]
    refine add_le_add ?_ le_rfl
    rw [mul_sum]
    refine (sum_le_sum fun x hx => ?_).trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ => by unfold Erdos878.H; positivity).trans (H_weighted N))
    have hx0 : (0 : ℝ) < x := by exact_mod_cast (mem_Icc.1 (mem_filter.1 hx).1).1
    have hlt := (le_div_iff₀ hx0).1 (lt_of_not_ge (hM x (mem_filter.1 hx).2)).le
    exact (le_div_iff₀ (by positivity)).2 (by rw [show C * (1 / (x : ℝ)) * (x : ℝ) ^ 2 = C * x by field_simp]; exact hlt)
  have := (mul_le_mul_of_nonneg_left harm (by dsimp [C]; positivity)).trans htot
  dsimp [C] at this; linarith
