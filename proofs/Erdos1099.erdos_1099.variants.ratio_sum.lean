import FormalConjectures.ErdosProblems.«1099»

section
open Finset Filter Real

noncomputable section

private def sc (r : ℕ) : ℝ := (1 / 2) ^ r
private def dg (r : ℕ) : ℝ := log (1 + sc r)
private def ct (k : ℕ) : ℕ := (k + 1) ^ 2
private def gn (i : ℕ) : ℕ := 2 ^ (i + 1) + 1
private def nm (k : ℕ) : ℕ := 2 ^ ct k * ∏ i ∈ range k, gn i
private def pt (L x : ℝ) : ℝ := (1 + (L - x))⁻¹ - (1 + x)⁻¹

private lemma sc1 r : sc (r + 1) = sc r / 2 := by simp [sc, pow_succ, div_eq_mul_inv]
private lemma gn0 i : 0 < gn i := by simp [gn]
private lemma nm0 k : 0 < nm k := by simp [nm, gn0]

private lemma ldvd {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) : 0 ≤ log d ∧ log d ≤ log n := by
  have hp := Nat.pos_of_dvd_of_pos hd hn
  exact ⟨log_nonneg (by exact_mod_cast hp), log_le_log (by exact_mod_cast hp) (by exact_mod_cast Nat.le_of_dvd hn hd)⟩

private lemma lc {k a b : ℕ} {M : ℝ} (hM : 0 ≤ M) (hsc : ∀ r : ℕ, ((r : ℝ) + 1) ^ 4 * sc r ≤ M)
    (ha : a ∣ nm k) (hb : b ∣ nm k) (hab : a < b) (hgap : ∀ d, d ∣ nm k → d < b → d ≤ a) (hcut : b ≤ 2 ^ ct k) :
    log b - log a ≤ 1 ∧ (log b - log a) ^ 2 ≤ 8 * M * (pt (log (nm k)) (log b) - pt (log (nm k)) (log a)) := by
  let A := log a; let B := log b; let L := log (nm k)
  have ha0 := Nat.pos_of_dvd_of_pos ha (nm0 k); have hb0 := Nat.pos_of_dvd_of_pos hb (nm0 k)
  let t := Nat.log 2 a; have ht : t < ct k := Nat.log_lt_of_lt_pow ha0.ne' (hab.trans_le hcut)
  have hbt : b ≤ 2 ^ (t + 1) := by
    by_contra! h; exact (Nat.lt_pow_succ_log_self (by decide) a).not_ge (hgap _ ((pow_dvd_pow 2 (by omega : t + 1 ≤ ct k)).trans (dvd_mul_right _ _)) h)
  have hl1 : t * log 2 ≤ A := by
    rw [show (t : ℝ) * log 2 = log ((2 ^ t : ℕ) : ℝ) by simp [log_pow]]
    exact log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self _ ha0.ne')
  have hl2 : B ≤ t * log 2 + log 2 := by
    simpa [B, log_pow, add_mul] using log_le_log (by exact_mod_cast hb0) (by exact_mod_cast hbt : (b : ℝ) ≤ ((2 ^ (t + 1) : ℕ) : ℝ))
  let r := t.sqrt
  have h2 : log (2 : ℝ) ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog : B ≤ ((r : ℝ) + 1) ^ 2 := by
    have : (t : ℝ) + 1 ≤ ((r : ℝ) + 1) ^ 2 := by exact_mod_cast Nat.succ_le_succ_sqrt' t
    nlinarith [mul_le_of_le_one_right (by positivity : (0 : ℝ) ≤ t + 1) h2]
  have hmesh : B - A ≤ 2 * sc r := by
    by_contra! h
    have hablog : A < B := log_lt_log (by exact_mod_cast ha0) (by exact_mod_cast hab)
    have hnet : ∃ E ⊆ range r, 0 ≤ (A + B) / 2 - t * log 2 - ∑ i ∈ E, dg (i + 1) ∧ (A + B) / 2 - t * log 2 - ∑ i ∈ E, dg (i + 1) ≤ dg r := by
      have h0 : 0 ≤ (A + B) / 2 - t * log 2 := by linarith
      have h1 : (A + B) / 2 - t * log 2 ≤ dg 0 := by rw [show dg 0 = log 2 by norm_num [dg, sc]]; linarith
      clear h hablog hlog hbt hl1 hl2 hcut hgap hab hb ha hb0 ha0 hsc hM
      induction r with
      | zero => exact ⟨∅, by simp, by simpa using h0, by simpa using h1⟩
      | succ r ih =>
        obtain ⟨E, hE, hlo, hhi⟩ := ih
        by_cases hc : (A + B) / 2 - t * log 2 - ∑ i ∈ E, dg (i + 1) ≤ dg (r + 1)
        · exact ⟨E, hE.trans (range_mono r.le_succ), hlo, hc⟩
        · have hr : r ∉ E := fun hm => by simpa using hE hm
          have hds : dg r ≤ 2 * dg (r + 1) := by
            have : 1 + sc r ≤ (1 + sc (r + 1)) ^ 2 := by rw [sc1]; nlinarith [sq_nonneg (sc r)]
            simpa [dg, log_pow] using log_le_log (by unfold sc; positivity : 0 < 1 + sc r) this
          exact ⟨insert r E, by rw [range_add_one]; exact insert_subset_insert r hE, by rw [sum_insert hr]; linarith, by rw [sum_insert hr]; linarith⟩
    obtain ⟨E, hE, hlo, hhi⟩ := hnet
    let s := ∑ i ∈ E, (i + 1)
    have hs : s ≤ t := (show s ≤ E.card * r by
      simpa [s, smul_eq_mul] using sum_le_card_nsmul E (· + 1) r fun i hi => mem_range.1 (hE hi)).trans
      ((Nat.mul_le_mul_right r (by simpa using card_le_card hE)).trans (Nat.sqrt_le t))
    let d := 2 ^ (t - s) * ∏ i ∈ E, gn i
    have hd : d ∣ nm k := Nat.mul_dvd_mul (pow_dvd_pow 2 ((Nat.sub_le ..).trans ht.le))
      (prod_dvd_prod_of_subset E (range k) gn (hE.trans (range_mono (Nat.lt_succ_iff.1 (Nat.sqrt_lt'.2 ht)))))
    have hlg i : log (gn i : ℝ) = ((i + 1 : ℕ) : ℝ) * log 2 + dg (i + 1) := by
      have h1 : (2 : ℝ) ^ (i + 1) * sc (i + 1) = 1 := by rw [sc, ← mul_pow]; norm_num
      rw [show (gn i : ℝ) = 2 ^ (i + 1) * (1 + sc (i + 1)) by simp [gn, mul_add, h1],
        log_mul (by positivity) (by unfold sc; positivity), log_pow, dg]
    have hlogd : log (d : ℝ) = t * log 2 + ∑ i ∈ E, dg (i + 1) := by
      have hp : 0 < ∏ i ∈ E, gn i := by simp [gn0]
      dsimp [d]; rw [Nat.cast_mul, log_mul (by positivity) (by exact_mod_cast hp.ne'),
        Nat.cast_prod, log_prod fun i _ => by exact_mod_cast (gn0 i).ne']
      simp_rw [Nat.cast_pow, Nat.cast_ofNat, log_pow, hlg, sum_add_distrib, ← sum_mul, ← Nat.cast_sum, Nat.cast_sub hs]; dsimp [s]; ring
    have hds : dg r ≤ sc r := by unfold dg; linarith [log_le_sub_one_of_pos (by unfold sc; positivity : 0 < 1 + sc r)]
    have hd0 := Nat.pos_of_dvd_of_pos hd (nm0 k)
    have had : (a : ℝ) < d := (log_lt_log_iff (Nat.cast_pos.2 ha0) (Nat.cast_pos.2 hd0)).1 (by linarith)
    have hdb : (d : ℝ) < b := (log_lt_log_iff (Nat.cast_pos.2 hd0) (Nat.cast_pos.2 hb0)).1 (by linarith)
    exact had.not_ge (by exact_mod_cast hgap d hd (by exact_mod_cast hdb))
  refine ⟨by linarith, ?_⟩
  have hx : 0 ≤ A := (ldvd (nm0 k) ha).1; have hy : 0 ≤ B ∧ B ≤ L := ldvd (nm0 k) hb
  have hxy : A ≤ B := log_le_log (by exact_mod_cast ha0) (by exact_mod_cast hab.le)
  have h1 : 1 + B ≤ 2 * ((r : ℝ) + 1) ^ 2 := by nlinarith [sq_nonneg (r : ℝ), Nat.cast_nonneg (α := ℝ) r]
  have hK : (B - A) * ((1 + A) * (1 + B)) ≤ 8 * M := calc
    _ ≤ (2 * sc r) * ((2 * ((r : ℝ) + 1) ^ 2) * (2 * ((r : ℝ) + 1) ^ 2)) := by
      gcongr
      · unfold sc; positivity
      · linarith
    _ = 8 * (((r : ℝ) + 1) ^ 4 * sc r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hsc r) (by norm_num)
  have hd : (1 + A)⁻¹ - (1 + B)⁻¹ = (B - A) / ((1 + A) * (1 + B)) := by
    have : 0 < 1 + A := by linarith
    have : 0 < 1 + B := by linarith
    field_simp; ring
  have hsq : (B - A) ^ 2 ≤ 8 * M * ((1 + A)⁻¹ - (1 + B)⁻¹) := by
    rw [hd, ← mul_div_assoc, le_div_iff₀ (by positivity)]; nlinarith [sub_nonneg.2 hxy]
  have h2' : (1 + (L - A))⁻¹ ≤ (1 + (L - B))⁻¹ := inv_anti₀ (by linarith) (by linarith)
  exact hsq.trans (mul_le_mul_of_nonneg_left (by unfold pt; linarith) (by positivity))

private lemma gc {k a b : ℕ} {M : ℝ} (hM : 0 ≤ M) (hsc : ∀ r : ℕ, ((r : ℝ) + 1) ^ 4 * sc r ≤ M)
    (ha : a ∣ nm k) (hb : b ∣ nm k) (hab : a < b) (hgap : ∀ d, d ∣ nm k → d < b → d ≤ a) :
    log b - log a ≤ 1 ∧ (log b - log a) ^ 2 ≤ 8 * M * (pt (log (nm k)) (log b) - pt (log (nm k)) (log a)) := by
  by_cases h : b ≤ 2 ^ ct k
  · exact lc hM hsc ha hb hab hgap h
  let n := nm k; have hn := nm0 k
  have hnum : n ≤ 2 ^ ct k * 2 ^ ct k := Nat.mul_le_mul_left _ <| by
    calc ∏ i ∈ range k, gn i ≤ ∏ _ ∈ range k, 2 ^ (k + 1) := prod_le_prod' fun i hi => by
          have : 0 < 2 ^ (i + 1) := by positivity
          exact (show gn i ≤ 2 ^ (i + 1 + 1) by rw [gn, pow_succ 2 (i + 1)]; omega).trans
            (Nat.pow_le_pow_right (by decide) (by rw [mem_range] at hi; omega))
      _ = 2 ^ ((k + 1) * k) := by simp [← pow_mul]
      _ ≤ 2 ^ ct k := Nat.pow_le_pow_right (by decide) (by rw [ct, pow_two]; exact Nat.mul_le_mul_left _ k.le_succ)
  have htop : n / a ≤ 2 ^ ct k := (Nat.div_le_div_left (hgap _ (dvd_mul_right _ _) (lt_of_not_ge h)) (by positivity)).trans (Nat.div_le_of_le_mul hnum)
  have clt {x y : ℕ} (hx : x ∣ n) (hy : y ∣ n) (hxy : x < y) : n / y < n / x :=
    lt_of_le_of_ne (Nat.div_le_div_left hxy.le (Nat.pos_of_dvd_of_pos hx hn)) fun he =>
      hxy.ne (by have := congrArg (n / ·) he; rw [Nat.div_div_self hy hn.ne', Nat.div_div_self hx hn.ne'] at this; exact this.symm)
  have hcom d (hd : d ∣ n) (hda : d < n / a) : d ≤ n / b := by
    by_contra! hbd
    have h1 := clt hd (Nat.div_dvd_of_dvd ha) hda; have h2 := clt (Nat.div_dvd_of_dvd hb) hd hbd
    rw [Nat.div_div_self ha hn.ne'] at h1; rw [Nat.div_div_self hb hn.ne'] at h2
    exact h1.not_ge (hgap _ (Nat.div_dvd_of_dvd hd) h2)
  have lcomp {d : ℕ} (hd : d ∣ n) : log ((n / d : ℕ) : ℝ) = log n - log d := by
    have h' : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos hd hn).ne'
    rw [Nat.cast_div hd h', log_div (by positivity) h']
  have hg := lc hM hsc (Nat.div_dvd_of_dvd hb) (Nat.div_dvd_of_dvd ha) (clt ha hb hab) hcom htop
  have pref L x : pt L (L - x) = -pt L x := by simp [pt, sub_sub_cancel, neg_sub]
  rwa [lcomp ha, lcomp hb, pref, pref, neg_sub_neg, sub_sub_sub_cancel_left] at hg

theorem OMA.solution : type_of% @Erdos1099.erdos_1099.variants.ratio_sum := by
  let f : ℕ → ℝ := fun i => (i : ℝ) ^ 4 * sc i
  have hsf : Summable f := summable_pow_mul_geometric_of_norm_lt_one 4 (by norm_num [Real.norm_eq_abs] : ‖(1 / 2 : ℝ)‖ < 1)
  have hp i : 0 ≤ f i := by unfold f sc; positivity
  let M := 2 * ∑' i, f i
  have hM : 0 ≤ M := mul_nonneg (by norm_num) (tsum_nonneg hp)
  have hsc (r : ℕ) : ((r : ℝ) + 1) ^ 4 * sc r ≤ M := by
    have h := hsf.sum_le_tsum {r + 1} fun i _ => hp i
    simp only [sum_singleton, f, Nat.cast_add, Nat.cast_one, sc1] at h; dsimp [M]; linarith
  refine ⟨16 * M, frequently_atTop.2 fun k => ⟨nm k, ?_, ?_⟩⟩
  · exact (by simpa [ct, pow_two] using k.le_succ.trans (Nat.le_mul_self (k + 1)) : k ≤ ct k).trans
      (Nat.lt_two_pow_self.le.trans (Nat.le_of_dvd (nm0 k) (dvd_mul_right _ _)))
  · let n := nm k; let m := n.divisors.card - 1; let d := Nat.nth (· ∣ n)
    let L := log n; let x i := log (d i); let w i := x i + 8 * M * pt L (x i)
    change (∑ i : Fin m, (d (i + 1) : ℝ) / d i) - n.divisors.card - L ≤ 16 * M
    rw [Fin.sum_univ_eq_sum_range fun i => (d (i + 1) : ℝ) / d i]
    have hn : 0 < n := nm0 k
    have hcard : 0 < n.divisors.card := card_pos.2 ⟨1, Nat.one_mem_divisors.2 hn.ne'⟩
    have hf : (Set.ofPred (· ∣ n)).Finite := n.divisors.finite_toSet.subset fun j hj => Nat.mem_divisors.2 ⟨hj, hn.ne'⟩
    have he : hf.toFinset = n.divisors := by ext i; simp [hn.ne']
    have hmem i (hi : i < n.divisors.card) : d i ∣ n := Nat.nth_mem_of_lt_card hf (he.symm ▸ hi)
    have hsum : ∑ i ∈ range m, (d (i + 1) : ℝ) / d i ≤ ∑ i ∈ range m, (1 + (w (i + 1) - w i)) := sum_le_sum fun i hi => by
      have hi' : i + 1 < n.divisors.card := by simp only [mem_range, m] at hi; omega
      have ha := hmem i (by omega); have hb := hmem (i + 1) hi'
      have ha0 : (0 : ℝ) < d i := by exact_mod_cast Nat.pos_of_dvd_of_pos ha hn
      have hb0 : (0 : ℝ) < d (i + 1) := by exact_mod_cast Nat.pos_of_dvd_of_pos hb hn
      have hab := Nat.nth_lt_nth_of_lt_card hf i.lt_succ_self (he.symm ▸ hi')
      obtain ⟨hmesh, hsq⟩ := gc hM hsc ha hb hab fun j hj hjb => Nat.le_nth_of_lt_nth_succ hjb hj
      have hg : 0 ≤ x (i + 1) - x i := sub_nonneg.2 (log_le_log ha0 (by exact_mod_cast hab.le))
      have hcost := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le (by rwa [abs_of_nonneg hg] : |x (i + 1) - x i| ≤ 1))
      rw [show exp (x (i + 1) - x i) = (d (i + 1) : ℝ) / d i by
        rw [show x (i + 1) - x i = log ((d (i + 1) : ℝ) / d i) from (log_div hb0.ne' ha0.ne').symm, exp_log (div_pos hb0 ha0)]] at hcost
      dsimp [w]; linarith
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, sum_range_sub] at hsum
    have hfirst : 0 ≤ x 0 ∧ x 0 ≤ L := ldvd hn (hmem 0 hcard)
    have hlast : 0 ≤ x m ∧ x m ≤ L := ldvd hn (hmem m (by dsimp [m]; omega))
    have pbd {z : ℝ} (hz : 0 ≤ z) (hzL : z ≤ L) : -1 ≤ pt L z ∧ pt L z ≤ 1 := by
      have h {u : ℝ} (hu : 0 ≤ u) : 0 ≤ (1 + u)⁻¹ ∧ (1 + u)⁻¹ ≤ 1 := ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
      have := h hz; have := h (sub_nonneg.2 hzL); unfold pt; constructor <;> linarith
    have hl := (pbd hfirst.1 hfirst.2).1; have hu := (pbd hlast.1 hlast.2).2
    have hpot : 8 * M * (pt L (x m) - pt L (x 0)) ≤ 8 * M * 2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hm : (m : ℝ) ≤ n.divisors.card := by exact_mod_cast Nat.sub_le n.divisors.card 1
    dsimp [w] at hsum; linarith

end
end
