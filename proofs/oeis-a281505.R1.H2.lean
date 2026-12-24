import OMAReductions.R_oeis_a281505_R1

open Filter Real

private theorem scale (p : ℕ → Prop) [DecidablePred p] (b D : ℝ) (hd : 0 ≤ D)
    (lo : ∀ᶠ x : ℕ in atTop, (x:ℝ) ≤ (Nat.count p x:ℝ) * log x ^ b * log (log x) ^ D) :
    ∀ᶠ x : ℕ in atTop, (x:ℝ) ≤ (Nat.count p x:ℝ)^2 := by
  have t := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have small := (isLittleO_log_rpow_rpow_atTop (b+D) (show (0:ℝ) < 1/2 by norm_num)).eventuallyLE
  filter_upwards [lo,t.eventually (eventually_gt_atTop 1),
    tendsto_natCast_atTop_atTop.eventually small,eventually_gt_atTop (0:ℕ)] with x v l s hx
  change 1 < log (x:ℝ) at l
  have lp : 0 < log (x:ℝ) := by linarith
  have xp : (0:ℝ) < x := by positivity
  simp only [Real.norm_eq_abs,abs_of_pos (rpow_pos_of_pos xp _),
    abs_of_pos (rpow_pos_of_pos lp _)] at s
  rw [rpow_add lp] at s
  have q := rpow_le_rpow (log_pos l).le (show log (log x) ≤ log x by
    linarith [log_le_sub_one_of_pos lp]) hd
  have est : (x:ℝ) ≤ (Nat.count p x:ℝ) * (x:ℝ)^((1:ℝ)/2) := by
    rw [mul_assoc] at v
    exact v.trans (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left q (by positivity)).trans s) (by positivity))
  have eq : ((x:ℝ)^((1:ℝ)/2))^2 = x := by
    rw [← rpow_mul_natCast xp.le]
    norm_num
  have j : (x:ℝ)^((1:ℝ)/2) ≤ (Nat.count p x:ℝ) := by
    apply le_of_mul_le_mul_right _ (rpow_pos_of_pos xp ((1:ℝ)/2))
    rw [← sq,eq]
    exact est
  exact eq.ge.trans (pow_le_pow_left₀ (by positivity) j 2)

theorem OMA.solution : OMA.R_oeis_a281505_R1.H2 := by
  intro p inst b D F hb hd hf h
  have z := scale p b D hd (h.mono fun _ v => v.1)
  have inf : (Set.ofPred p).Infinite := by
    intro fin
    obtain ⟨x,hx,v⟩ := (z.and (eventually_gt_atTop (fin.toFinset.card^2))).exists
    have q : x ≤ (Nat.count p x)^2 := by exact_mod_cast hx
    exact v.not_ge (q.trans (Nat.pow_le_pow_left (Nat.count_le_card fin x) 2))
  refine ⟨max (1+2*F) (b+2*D), ?_⟩
  have t := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.and z)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (2:ℕ),
    t.eventually (eventually_gt_atTop 1),
    (tendsto_log_atTop.comp t).eventually (eventually_ge_atTop 2)] with n hn h2 l L
  let m := Nat.nth p (n-1)
  have count : Nat.count p (m+1) = n := by
    rw [Nat.count_succ, if_pos (Nat.nth_mem_of_infinite inf _),
      Nat.count_nth_of_infinite inf]
    omega
  have nx := Nat.count_le p (n := m+1)
  rw [count] at nx
  obtain ⟨⟨lo,up⟩,q⟩ := hN (m+1) (hn.trans nx)
  rw [count] at lo up q
  change 1 < log (n:ℝ) at l
  change 2 ≤ log (log (n:ℝ)) at L
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have lp : 0 < log (n:ℝ) := by linarith
  have a : 1 ≤ log (log (n:ℝ)) := by linarith
  have u := log_le_log np (show (n:ℝ) ≤ ((m+1:ℕ):ℝ) by exact_mod_cast nx)
  have r : log ((m+1:ℕ):ℝ) ≤ log n * 2 := by
    have w := log_le_log (show (0:ℝ) < ((m+1:ℕ):ℝ) by positivity) q
    rw [log_pow] at w
    push_cast at w ⊢
    linarith
  have v : log ((m+1:ℕ):ℝ) ≤ log n * log (log n) :=
    r.trans (mul_le_mul_of_nonneg_left L lp.le)
  have ll : log (log ((m+1:ℕ):ℝ)) ≤ log (log n) ^ (2:ℝ) := by
    have w := log_le_log (lp.trans_le u) r
    rw [log_mul lp.ne' (by norm_num)] at w
    rw [rpow_two]
    nlinarith [log_two_lt_d9]
  have bd (d : ℝ) (d0 : 0 ≤ d) :
      log (log ((m+1:ℕ):ℝ)) ^ d ≤ log (log n) ^ (2*d) := by
    rw [rpow_mul (log_pos l).le]
    exact rpow_le_rpow (log_pos (l.trans_le u)).le ll d0
  constructor
  · rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ (n:ℝ) * log ((m+1:ℕ):ℝ) ^ b :=
        mul_le_mul_of_nonneg_left (rpow_le_rpow lp.le u hb) np.le
      _ ≤ _ := up
      _ ≤ (m:ℝ) * log (log n) * log (log n) ^ (2*F) := by
        have aux : ((m+1:ℕ):ℝ) ≤ (m:ℝ)*2 := by exact_mod_cast (show m+1 ≤ m*2 by omega)
        exact mul_le_mul (aux.trans (mul_le_mul_of_nonneg_left L (by positivity))) (bd F hf)
          (rpow_nonneg (log_pos (l.trans_le u)).le _) (by positivity)
      _ ≤ _ := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
        have eq := rpow_add (log_pos l) 1 (2*F)
        rw [rpow_one] at eq
        exact eq.ge.trans (rpow_le_rpow_of_exponent_le a (le_max_left _ _))
  · calc
      (m:ℝ) ≤ ((m+1:ℕ):ℝ) := by exact_mod_cast (show m ≤ m+1 by omega)
      _ ≤ _ := lo
      _ ≤ (n:ℝ) * (log n * log (log n)) ^ b * log (log n) ^ (2*D) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (rpow_le_rpow (lp.trans_le u).le v hb) np.le)
          (bd D hd) (rpow_nonneg (log_pos (l.trans_le u)).le _) (by positivity)
      _ ≤ _ := by
        rw [mul_rpow lp.le (log_pos l).le,← mul_assoc,mul_assoc ((n:ℝ) * log n ^ b),
          ← rpow_add (log_pos l)]
        exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le a (le_max_right _ _))
          (by positivity)
