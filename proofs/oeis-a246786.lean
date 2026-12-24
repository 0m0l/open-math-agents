import OMAStatements.S_oeis_a246786

namespace OMAA246786
open OMA.S_oeis_a246786
open Real

private noncomputable abbrev p (n : ℕ) := Nat.nth Nat.Prime (n - 1)

private theorem cube_bound (k : ℕ) (hk : 11 ≤ k) : (k + 1)^3 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2]
    have h : (k + 2)^3 ≤ 2 * (k + 1)^3 := by
      have hk' : (11 : ℤ) ≤ k := by exact_mod_cast hk
      exact_mod_cast (show ((k : ℤ) + 2)^3 ≤ 2 * ((k : ℤ) + 1)^3 by
        nlinarith [mul_nonneg (sub_nonneg.mpr hk') (sq_nonneg (k : ℤ))])
    exact h.trans (Nat.mul_le_mul_left 2 ih) |>.trans_eq (Nat.mul_comm ..)

private theorem count_of_list (l : List ℕ) (b : ℕ) (hd : l.Nodup)
    (hp : ∀ x ∈ l, x < b ∧ x.Prime) : l.length ≤ Nat.primeCounting' b := by
  rw [Nat.primeCounting', Nat.count_eq_card_filter_range, ← List.toFinset_card_of_nodup hd]
  exact Finset.card_le_card fun x hx =>
    Finset.mem_filter.mpr (by simpa only [Finset.mem_range] using hp x (List.mem_toFinset.mp hx))

-- A single list supplies the finite lower bounds for prime counting.
private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
   97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
   191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
   283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397,
   401, 409, 419, 421, 431, 433, 439, 443, 449]

set_option maxRecDepth 2048 in
private theorem smallPrimes_prime : ∀ x ∈ smallPrimes, Nat.Prime x := by
  intro x hx
  simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hx
  repeat' first | (rcases hx with rfl | hx) | (subst x)
  all_goals norm_num

set_option maxRecDepth 2048 in
private theorem small_count (m b : ℕ) (hm : m ≤ smallPrimes.length)
    (h : ((smallPrimes.take m).all fun x => decide (x < b)) = true) :
    m ≤ Nat.primeCounting' b := by
  have hd : smallPrimes.Nodup := by unfold smallPrimes; decide
  have ht := count_of_list (smallPrimes.take m) b
    ((List.take_sublist _ _).nodup hd) (fun x hx =>
      ⟨of_decide_eq_true (List.all_eq_true.mp h x hx), smallPrimes_prime x (List.take_subset _ _ hx)⟩)
  rwa [List.length_take, min_eq_left hm] at ht

-- For the large dyadic ranges, Chebyshev gives q ≤ (n + 1)(k + 1).
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem prime_bound (n : ℕ) (hn : 2 ≤ n) :
    ((p n : ℝ) + 2) * log (p n) ≤ 2 * n * ((n : ℝ) + 2) := by
  let q := p n
  let k := Nat.log 2 q
  have hq : 2 ≤ q := (Nat.prime_nth_prime _).two_le
  have hlo : 2^k ≤ q := Nat.pow_log_le_self 2 (by omega)
  have hhi : q < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hc : Nat.primeCounting' q = n - 1 := Nat.primeCounting'_nth_eq _
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have hlogs : log ((q : ℝ) + 1) ≤ ((k : ℝ) + 1) * log 2 := by
    have hh : ((q : ℝ) + 1) ≤ (2 : ℝ)^(k+1) := by exact_mod_cast (show q + 1 ≤ 2^(k+1) by omega)
    have hh' := log_le_log (by positivity) hh
    rwa [log_pow, Nat.cast_add, Nat.cast_one] at hh'
  have hlog : log (q : ℝ) ≤ ((k : ℝ) + 1) * log 2 :=
    (log_le_log (by positivity) (by linarith : (q : ℝ) ≤ (q : ℝ) + 1)).trans hlogs
  change ((q : ℝ) + 2) * log q ≤ 2 * n * ((n : ℝ) + 2)
  by_cases hk : 11 ≤ k
  · have hcount : Nat.primeCounting q = n := by
      have hp : q.Prime := Nat.prime_nth_prime _
      change Nat.count Nat.Prime q = n - 1 at hc
      rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting',
        Nat.count_succ, if_pos hp, hc]
      omega
    have hpi := Chebyshev.pi_ge q
    rw [hcount, div_le_iff₀ (log_pos (by linarith : 1 < (q : ℝ)))] at hpi
    have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hqbound : (q : ℝ) ≤ ((n : ℝ) + 1) * ((k : ℝ) + 1) := by
      apply le_of_mul_le_mul_right _ hl2
      nlinarith [mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ n by positivity)]
    have hcube : ((k : ℝ) + 1)^3 ≤ q := by exact_mod_cast (cube_bound k hk |>.trans hlo)
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hs : ((k : ℝ) + 1)^2 ≤ (n : ℝ) + 1 := by
      apply le_of_mul_le_mul_right _ hkpos
      nlinarith only [hcube, hqbound]
    have hsk : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      nlinarith [show (1 : ℝ) ≤ (k : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) k]]
    have ha := mul_le_mul_of_nonneg_right hqbound hkpos.le
    have hb := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
    have hh : ((q : ℝ) + 2) * ((k : ℝ) + 1) ≤ 2 * n * ((n : ℝ) + 2) := by
      nlinarith [sq_nonneg ((n : ℝ) - 2)]
    exact (mul_le_mul_of_nonneg_left
      (hlog.trans (mul_le_of_le_one_right hkpos.le (by linarith [Real.log_two_lt_d9])))
      (by positivity)).trans hh
  · have hk₁ : 1 ≤ k := Nat.le_log_of_pow_le (by decide) (by simpa using hq)
    clear_value k
    have hsmall : 7 * (q + 2) * (k + 1) ≤ 20 * n * (n + 2) := by
      have band {a b : ℕ} (ha : Nat.primeCounting' (2^k) ≥ a)
          (hb : 7 * (2^(k+1)+1) * (k+1) ≤ 20 * b * (b+2)) (hab : a+1 ≥ b) :
          7 * (q+2) * (k+1) ≤ 20*n*(n+2) := by
        have hm := Nat.monotone_primeCounting' hlo
        rw [hc] at hm
        have hbn : b ≤ n := by omega
        exact (Nat.mul_le_mul_right (k+1) (Nat.mul_le_mul_left 7 (show q+2 ≤ 2^(k+1)+1 by omega))).trans
          (hb.trans (by gcongr))
      interval_cases k
      · norm_num at hhi ⊢
        have h1 : 14 * (q+2) ≤ 14 * 5 := by omega
        have h2 : 20 * 2 * (2+2) ≤ 20 * n * (n+2) := by gcongr
        calc
          7 * (q+2) * 2 = 14 * (q+2) := by ring
          _ ≤ 14 * 5 := h1
          _ ≤ 20 * 2 * (2+2) := by decide
          _ ≤ _ := h2
      · exact band (small_count 2 4 (by decide) (by decide)) (by decide : _ ≤ 20*3*(3+2)) (by decide)
      · exact band (small_count 3 8 (by decide) (by decide)) (by decide : _ ≤ 20*4*(4+2)) (by decide)
      · exact band (small_count 6 16 (by decide) (by decide)) (by decide : _ ≤ 20*7*(7+2)) (by decide)
      · exact band (small_count 10 32 (by decide) (by decide)) (by decide : _ ≤ 20*11*(11+2)) (by decide)
      · exact band (small_count 16 64 (by decide) (by decide)) (by decide : _ ≤ 20*17*(17+2)) (by decide)
      · exact band (small_count 25 128 (by decide) (by decide)) (by decide : _ ≤ 20*26*(26+2)) (by decide)
      · exact band (small_count 39 256 (by decide) (by decide)) (by decide : _ ≤ 20*40*(40+2)) (by decide)
      · exact band (small_count 58 512 (by decide) (by decide)) (by decide : _ ≤ 20*59*(59+2)) (by decide)
      · exact band (small_count 87 1024 (by decide) (by decide)) (by decide : _ ≤ 20*88*(88+2)) (by decide)
    have hsmall' : (7 : ℝ) * ((q : ℝ) + 2) * ((k : ℝ) + 1) ≤ 20 * n * ((n : ℝ) + 2) := by
      exact_mod_cast hsmall
    have hl : log (q : ℝ) ≤ ((k : ℝ) + 1) * (7/10) :=
      hlog.trans (mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (by positivity))
    nlinarith only [hsmall', mul_le_mul_of_nonneg_left hl (show (0 : ℝ) ≤ (q : ℝ) + 2 by positivity)]

private noncomputable def upper (n : ℕ) : ℝ := (p n : ℝ) ^ (1 + 1 / (n : ℝ))

private theorem upper_mono_step (n : ℕ) (hn : 1 ≤ n) : upper n ≤ upper (n+1) := by
  have hp (i : ℕ) : 2 ≤ p i := (Nat.prime_nth_prime _).two_le
  have hp' (i : ℕ) : (0 : ℝ) < p i := by exact_mod_cast (show 0 < p i by have := hp i; omega)
  unfold upper
  rw [← log_le_log_iff (rpow_pos_of_pos (hp' _) _) (rpow_pos_of_pos (hp' _) _),
    log_rpow (hp' _), log_rpow (hp' _)]
  by_cases h : n = 1
  · subst n
    norm_num [p, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
    have h23 : (2 : ℝ)^4 ≤ (3 : ℝ)^3 := by norm_num
    have hlog := log_le_log (by positivity) h23
    rw [log_pow, log_pow] at hlog
    norm_num at hlog
    linarith
  · have hgap : p n + 2 ≤ p (n+1) := by
      have hp3 : 3 ≤ p n := by
        have hh : n - 1 + 2 ≤ p n := Nat.add_two_le_nth_prime (n-1)
        omega
      have hlt : p n < p (n+1) :=
        Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
      obtain ⟨a, ha⟩ := (Nat.prime_nth_prime (n-1)).odd_of_ne_two (by change p n ≠ 2; omega)
      obtain ⟨b, hb⟩ := (Nat.prime_nth_prime (n+1-1)).odd_of_ne_two
        (by change p (n+1) ≠ 2; omega)
      change p n = 2*a+1 at ha
      change p (n+1) = 2*b+1 at hb
      omega
    have hgap' : (p n : ℝ) + 2 ≤ p (n+1) := by exact_mod_cast hgap
    have hdiff : 2 / ((p n : ℝ) + 2) ≤ log (p (n+1)) - log (p n) := by
      have hh := log_le_sub_one_of_pos (div_pos (hp' n) (show 0 < (p n : ℝ) + 2 by positivity))
      rw [log_div (hp' n).ne' (by positivity)] at hh
      have he : (p n : ℝ) / ((p n : ℝ) + 2) - 1 = -(2 / ((p n : ℝ) + 2)) := by
        field_simp
        ring
      rw [he] at hh
      have hm := log_le_log (show 0 < (p n : ℝ) + 2 by positivity) hgap'
      linarith
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hb : log (p n) ≤ (n : ℝ) * ((n : ℝ) + 2) * (2 / ((p n : ℝ) + 2)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith only [prime_bound n (by omega)]
    have hh := hb.trans
      (mul_le_mul_of_nonneg_left hdiff (show (0 : ℝ) ≤ n * ((n : ℝ) + 2) by positivity))
    push_cast
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    apply (le_of_mul_le_mul_right · (mul_pos hn' hn1))
    calc
      (1 + 1 / (n : ℝ)) * log (p n) * ((n : ℝ) * ((n : ℝ) + 1)) =
          ((n : ℝ) + 1)^2 * log (p n) := by field_simp
      _ ≤ (n : ℝ) * ((n : ℝ) + 2) * log (p (n+1)) := by linarith only [hh]
      _ = (1 + 1 / ((n : ℝ) + 1)) * log (p (n+1)) * ((n : ℝ) * ((n : ℝ) + 1)) := by
        field_simp
        ring

-- The only prime that can leave the interval is the next prime.
private theorem down_step (n : ℕ) (hn : 1 ≤ n) : A182134 n ≤ A182134 (n+1) + 1 := by
  classical
  let S (i : ℕ) := (Finset.Ioo (p i) (p i ^ 2)).filter (fun t : ℕ => t.Prime ∧ (t : ℝ) < upper i)
  change (S n).card ≤ (S (n+1)).card + 1
  have hs : S n ⊆ insert (p (n+1)) (S (n+1)) := by
    intro t ht
    simp only [S, Finset.mem_filter, Finset.mem_Ioo] at ht
    obtain ⟨⟨hl, _⟩, htprime, hu⟩ := ht
    apply Finset.mem_insert.mpr
    rcases eq_or_ne t (p (n+1)) with he | he
    · exact Or.inl he
    right
    have htlo : p (n+1) < t := by
      by_contra! hle
      have he' : t < Nat.nth Nat.Prime ((n-1)+1) := by
        rw [show n-1+1 = n+1-1 by omega]
        exact lt_of_le_of_ne hle he
      exact (not_le_of_gt hl) (Nat.le_nth_of_lt_nth_succ he' htprime)
    have htu := hu.trans_le (upper_mono_step n hn)
    have hcap : upper (n+1) ≤ ((p (n+1) : ℝ))^2 := by
      have hp : (1 : ℝ) ≤ p (n+1) := by
        exact_mod_cast (Nat.prime_nth_prime (n+1-1)).one_lt.le
      have hn' : (1 : ℝ) ≤ (↑(n+1) : ℝ) := by exact_mod_cast (show 1 ≤ n+1 by omega)
      unfold upper
      rw [← rpow_natCast]
      apply rpow_le_rpow_of_exponent_le hp
      rw [Nat.cast_ofNat]
      have := (div_le_iff₀ (show (0 : ℝ) < (↑(n+1) : ℝ) by linarith)).2
        (show (1 : ℝ) ≤ 1 * (↑(n+1) : ℝ) by simpa only [one_mul])
      linarith only [this]
    have htup : t < p (n+1)^2 := by exact_mod_cast htu.trans_le hcap
    simp only [S, Finset.mem_filter, Finset.mem_Ioo]
    exact ⟨⟨htlo, htup⟩, htprime, htu⟩
  exact (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)

private theorem crosses (v a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b)
    (hva : v ≤ A182134 a) (hvb : A182134 b ≤ v) :
    ∃ i, a ≤ i ∧ i ≤ b ∧ A182134 i = v := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨a, le_rfl, le_rfl, le_antisymm hvb hva⟩
  | succ b hab ih =>
    by_cases h : A182134 (b+1) = v
    · exact ⟨b+1, by omega, le_rfl, h⟩
    have hb := down_step b (by omega)
    obtain ⟨i, hi, hib, hiv⟩ := ih (by omega)
    exact ⟨i, hi, by omega, hiv⟩

end OMAA246786

open OMA.S_oeis_a246786 in
theorem OMA.solution : type_of% @OMA.S_oeis_a246786.main := by
  intro n hn he he'
  let a := A246810 n
  let b := A246810 (n+1)
  have ha : 1 ≤ a ∧ A182134 a = n := Nat.sInf_mem he
  have hb : 1 ≤ b ∧ A182134 b = n+1 := Nat.sInf_mem he'
  have amin (i : ℕ) (hi : 1 ≤ i) (hv : A182134 i = n) : a ≤ i :=
    Nat.sInf_le ⟨hi, hv⟩
  have bmin (i : ℕ) (hi : 1 ≤ i) (hv : A182134 i = n+1) : b ≤ i :=
    Nat.sInf_le ⟨hi, hv⟩
  change n ∉ records ↔ b < a
  constructor
  · intro h
    by_contra! hba
    apply h
    refine ⟨a, ha.1, ha.2, ?_⟩
    intro j hj hja
    by_contra! hv
    have hv' : n+1 ≤ A182134 j := by
      by_contra! hlt
      have := amin j hj (by omega)
      omega
    obtain ⟨i, hji, hia, hi⟩ :=
      OMAA246786.crosses (n+1) j a hj hja.le hv' (by rw [ha.2]; omega)
    have := bmin i (by omega) hi
    have hne : i ≠ a := by intro h; subst i; omega
    omega
  · rintro h ⟨i, hi, hiv, hrec⟩
    have hbi : b < i := h.trans_le (amin i hi hiv)
    have := hrec b hb.1 hbi
    omega
