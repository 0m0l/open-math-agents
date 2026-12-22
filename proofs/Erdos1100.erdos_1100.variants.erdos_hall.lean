import FormalConjectures.ErdosProblems.«1100»

namespace OMA.E1100
open Filter Asymptotics Finset Real
open scoped Classical

private lemma block_bound (P : Finset ℕ) (L R k : ℕ) (hL : 0 < L)
    (hP : ∀ p ∈ P, p.Prime ∧ L ≤ p ∧ p ≤ R) (hsm : ∀ j < k, R ^ j < L ^ k) (hlg : R ^ k < L ^ (k + 1)) :
    P.card.choose k ≤ Erdos1100.tauPerp (∏ p ∈ P, p) + R ^ k / L + 2 := by
  let n := ∏ p ∈ P, p
  have hp {p} (h : p ∈ P) : p.Prime := (hP p h).1
  have hpr : n.primeFactors = P := Nat.primeFactors_prod fun _ h => hp h
  have hsf : Squarefree n := squarefree_prod_of_pairwise_isCoprime
    (fun p hpm q hqm hne => Nat.coprime_iff_isRelPrime.1 <| (hp hpm).coprime_iff_not_dvd.2 fun h => hne (((hp hqm).eq_one_or_self_of_dvd p h).resolve_left (hp hpm).ne_one))
    fun p h => (hp h).squarefree
  have hn : 0 < n := Nat.pos_of_ne_zero hsf.ne_zero
  have hfin : (Set.ofPred (· ∣ n)).Finite := (Set.finite_Iic n).subset fun _ h => Nat.le_of_dvd hn h
  have hfset : hfin.toFinset = n.divisors := by ext d; simp [hn.ne']
  let f := Nat.nth (· ∣ n); let d := n.divisors.card
  have hfmem {i} (hi : i < d) : f i ∣ n := Nat.nth_mem_of_lt_card hfin (by simpa [hfset] using hi)
  have hflt {i j} (hij : i < j) (hj : j < d) : f i < f j := Nat.nth_lt_nth_of_lt_card hfin hij (by simpa [hfset] using hj)
  have hfle {i j} (hij : i ≤ j) (hj : j < d) : f i ≤ f j := Nat.nth_le_nth_of_lt_card hfin hij (by simpa [hfset] using hj)
  let I := (range d).filter fun i => L ^ k ≤ f i ∧ f i ≤ R ^ k
  let C := (P.powersetCard k).image fun S => ∏ p ∈ S, p
  have pb (S : Finset ℕ) (hS : S ⊆ P) : L ^ S.card ≤ (∏ p ∈ S, p) ∧ (∏ p ∈ S, p) ≤ R ^ S.card := by
    simpa only [prod_const] using (show (∏ _ ∈ S, L) ≤ (∏ p ∈ S, p) ∧ (∏ p ∈ S, p) ≤ (∏ _ ∈ S, R) from
      ⟨prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => (hP p (hS hp)).2.1,
       prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => (hP p (hS hp)).2.2⟩)
  have hblk (a : ℕ) : a ∈ C ↔ a ∣ n ∧ L ^ k ≤ a ∧ a ≤ R ^ k := by
    refine ⟨fun ha => ?_, fun ⟨ha, hmin, hmax⟩ => ?_⟩
    · obtain ⟨S, hS, rfl⟩ := mem_image.1 ha; obtain ⟨hsub, hc⟩ := mem_powersetCard.1 hS
      have h := pb S hsub; rw [hc] at h; exact ⟨prod_dvd_prod_of_subset _ _ _ hsub, h⟩
    · have hsub : a.primeFactors ⊆ P := hpr ▸ Nat.primeFactors_mono ha hn.ne'
      have hprod : ∏ p ∈ a.primeFactors, p = a := Nat.prod_primeFactors_of_squarefree (hsf.squarefree_of_dvd ha)
      have hb := pb a.primeFactors hsub; rw [hprod] at hb
      have hcard : a.primeFactors.card = k := le_antisymm
        (by by_contra! hh; exact not_lt_of_ge ((pow_le_pow_right₀ (by omega : 1 ≤ L) (by omega : k + 1 ≤ a.primeFactors.card)).trans (hb.1.trans hmax)) hlg)
        (by by_contra! hh; exact not_lt_of_ge (hmin.trans hb.2) (hsm _ hh))
      exact mem_image.2 ⟨a.primeFactors, mem_powersetCard.2 ⟨hsub, hcard⟩, hprod⟩
  have hmap : I.image f = C := by
    ext a; rw [hblk]
    refine ⟨fun h => ?_, fun ⟨ha, hmin, hmax⟩ => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 h; obtain ⟨hir, hib⟩ := mem_filter.1 hi; exact ⟨hfmem (mem_range.1 hir), hib⟩
    · have hith : f (Nat.count (· ∣ n) a) = a := Nat.nth_count ha
      exact mem_image.2 ⟨_, mem_filter.2 ⟨mem_range.2 (by simpa [hfset] using Nat.count_lt_card hfin ha), by simpa only [hith] using And.intro hmin hmax⟩, hith⟩
  have hcardI : I.card = P.card.choose k := by
    have hinj : (I : Set ℕ).InjOn f := (Nat.nth_injOn hfin).mono fun i hi => by
      simpa [hfset, Set.mem_Iio] using mem_range.1 (mem_filter.1 (show i ∈ I from hi)).1
    rw [← card_image_of_injOn hinj, hmap, show C = (P.powersetCard k).image (fun S => ∏ p ∈ S, p) from rfl, card_image_of_injOn, card_powersetCard]
    intro S hS T hT he
    have hST (U) (hU : U ∈ P.powersetCard k) : (∏ p ∈ U, p).primeFactors = U := Nat.primeFactors_prod fun p hp' => hp ((mem_powersetCard.1 hU).1 hp')
    change (∏ p ∈ S, p) = ∏ p ∈ T, p at he; rw [← hST S hS, ← hST T hT, he]
  rcases I.eq_empty_or_nonempty with hI | hI
  · rw [← hcardI, hI, card_empty]; exact Nat.zero_le _
  let imax := I.max' hI; have himax : imax ∈ I := I.max'_mem hI
  have himaxlt : imax < d := mem_range.1 (mem_filter.1 himax).1
  let J := I.erase imax
  let Good := J.filter fun i => Nat.Coprime (f i) (f (i + 1))
  let Bad := J.filter fun i => ¬ Nat.Coprime (f i) (f (i + 1))
  have hJ {i} (hi : i ∈ J) : i ∈ I ∧ i + 1 ∈ I ∧ i + 1 < d := by
    obtain ⟨hne, hiI⟩ := mem_erase.1 hi; have hle := I.le_max' i hiI
    have hs : i + 1 ≤ imax := by omega
    have hslt := hs.trans_lt himaxlt
    exact ⟨hiI, mem_filter.2 ⟨mem_range.2 hslt, (mem_filter.1 hiI).2.1.trans (hfle (by omega) hslt), (hfle hs himaxlt).trans (mem_filter.1 himax).2.2⟩, hslt⟩
  have hgood : Good.card ≤ Erdos1100.tauPerp n := by
    let G := univ.filter fun i : Fin (n.divisors.card - 1) => Nat.Coprime (Nat.nth (· ∣ n) i) (Nat.nth (· ∣ n) ((i : ℕ) + 1))
    unfold Erdos1100.tauPerp; change Good.card ≤ G.card
    rw [← card_image_of_injective G Fin.val_injective]
    exact card_le_card fun i hi => by
      obtain ⟨hij, hic⟩ := mem_filter.1 hi; have := (hJ hij).2.2
      exact mem_image.2 ⟨⟨i, by omega⟩, mem_filter.2 ⟨mem_univ _, hic⟩, rfl⟩
  have hgap {i} (hi : i ∈ Bad) : f i + L ≤ f (i + 1) := by
    obtain ⟨hij, hic⟩ := mem_filter.1 hi; obtain ⟨_, _, hi''⟩ := hJ hij
    obtain ⟨q, hqp, hqg⟩ := Nat.exists_prime_and_dvd (fun h => hic (Nat.coprime_iff_gcd_eq_one.2 h))
    have hq1 := hqg.trans (Nat.gcd_dvd_left (f i) (f (i + 1))); have hq2 := hqg.trans (Nat.gcd_dvd_right (f i) (f (i + 1)))
    have hLd := (hP q (hpr ▸ Nat.mem_primeFactors.2 ⟨hqp, hq2.trans (hfmem hi''), hn.ne'⟩)).2.1
    have hqle := Nat.le_of_dvd (Nat.sub_pos_of_lt (hflt (by omega) hi'')) (Nat.dvd_sub hq2 hq1); omega
  have hbad : Bad.card ≤ R ^ k / L + 1 := by
    rw [← card_range (R ^ k / L + 1)]
    refine card_le_card_of_injOn (fun i => f i / L) (fun i hi => mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_filter.1 (hJ (mem_filter.1 (show i ∈ Bad from hi)).1).1).2.2))) ?_
    intro i hi j hj heq
    have hav {a b} (ha : a ∈ Bad) (hb : b ∈ Bad) (hab : a < b) : f a / L < f b / L := by
      have he := Nat.div_le_div_right (c := L) ((hgap ha).trans (hfle (by omega) (mem_range.1 (mem_filter.1 (hJ (mem_filter.1 hb).1).1).1)))
      rw [Nat.add_div_right _ hL] at he; omega
    rcases lt_trichotomy i j with h | rfl | h
    · exact ((hav hi hj h).ne heq).elim
    · rfl
    · exact ((hav hj hi h).ne heq.symm).elim
  have hJc : J.card = I.card - 1 := card_erase_of_mem himax
  have hsp : Good.card + Bad.card = J.card := card_filter_add_card_filter_not (s := J) _
  change P.card.choose k ≤ Erdos1100.tauPerp n + R ^ k / L + 2; omega

private def pw (L : ℕ) : Finset ℕ := Nat.primesLE (8 * L) \ Nat.primesLE L

private lemma pw_mem {L p : ℕ} (h : p ∈ pw L) : p.Prime ∧ L ≤ p ∧ p ≤ 8 * L := by
  obtain ⟨hp, hnp⟩ := mem_sdiff.1 h; obtain ⟨hhi, hpr⟩ := Nat.mem_primesLE.1 hp
  exact ⟨hpr, le_of_not_ge fun hlo => hnp (Nat.mem_primesLE.2 ⟨hlo, hpr⟩), hhi⟩

private lemma pw_large : ∀ᶠ L : ℕ in atTop,
    8 ≤ L ∧ (L : ℝ) / (2 * log L) ≤ (pw L).card ∧ 0 < (∏ p ∈ pw L, p) ∧ log ((∏ p ∈ pw L, p : ℕ) : ℝ) ≤ 16 * L := by
  have hT : Tendsto (fun L : ℕ => 8 * (L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have hlog := hT.eventually ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound (by norm_num : (0 : ℝ) < 1 / 16))
  have hlog' := (tendsto_atTop_add_const_right _ 1 hT).eventually (isLittleO_log_id_atTop.bound (by norm_num : (0 : ℝ) < 1 / 8))
  filter_upwards [eventually_ge_atTop (8 : ℕ), hlog, hlog'] with L hL hn1 hn2
  have h8 : (8 : ℝ) ≤ L := by exact_mod_cast hL
  have hlogS : log (8 * (L : ℝ)) ≤ (1 / 16) * sqrt (8 * L) := by
    change ‖log _‖ ≤ (1 / 16) * ‖(8 * (L : ℝ)) ^ ((1 : ℝ) / 2)‖ at hn1
    rw [← sqrt_eq_rpow, norm_of_nonneg (sqrt_nonneg _), norm_eq_abs] at hn1; exact (le_abs_self _).trans hn1
  have hlogS' : log (8 * (L : ℝ) + 1) ≤ (1 / 8) * (8 * (L : ℝ) + 1) := by
    change ‖log _‖ ≤ (1 / 8) * ‖8 * (L : ℝ) + 1‖ at hn2
    exact (le_abs_self _).trans (by simpa [norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8 * L + 1)] using hn2)
  have hmul' : 2 * sqrt (8 * (L : ℝ)) * log (8 * L) ≤ L := by nlinarith only [mul_le_mul_of_nonneg_left hlogS (sqrt_nonneg (8 * L)), sq_sqrt (show (0 : ℝ) ≤ 8 * L by positivity)]
  have hlow := Chebyshev.theta_ge (8 * L); push_cast at hlow
  have hup := Chebyshev.theta_le_log4_mul_x (x := (L : ℝ)) (by positivity)
  have hlog4 : log 4 = 2 * log 2 := by rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, log_pow]; norm_num
  rw [hlog4] at hup
  have hth : (L : ℝ) ≤ Chebyshev.theta (8 * L) - Chebyshev.theta L := by
    nlinarith only [hlow, hup, hlogS', hmul', h8, mul_le_mul_of_nonneg_right (by linarith [log_two_gt_d9] : (2 / 3 : ℝ) ≤ log 2) (show (0 : ℝ) ≤ L by positivity)]
  have hpsum : ∑ p ∈ pw L, log p = Chebyshev.theta (8 * L) - Chebyshev.theta L := by
    have h := sum_sdiff (f := fun p : ℕ => log p) (Nat.primesLE_mono (by omega : L ≤ 8 * L))
    rw [← Chebyshev.theta_eq_sum_primesLE_log, ← Chebyshev.theta_eq_sum_primesLE_log] at h; push_cast at h; dsimp [pw]; linarith
  have hlogL : 0 < log L := log_pos (by linarith)
  have hlog8 : log (8 * (L : ℝ)) ≤ 2 * log L := by rw [log_mul (by norm_num) (by positivity)]; linarith [log_le_log (by norm_num : (0 : ℝ) < 8) h8]
  have hsum : (∑ p ∈ pw L, log p) ≤ ((pw L).card : ℝ) * (2 * log L) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun p hp => (log_le_log (by exact_mod_cast (pw_mem hp).1.pos) (by exact_mod_cast (pw_mem hp).2.2 : (p : ℝ) ≤ 8 * L)).trans hlog8
  refine ⟨hL, (div_le_iff₀ (by positivity)).2 (hth.trans_eq hpsum.symm |>.trans hsum), prod_pos fun p hp => (pw_mem hp).1.pos, ?_⟩
  rw [Nat.cast_prod, log_prod fun p hp => by exact_mod_cast (pw_mem hp).1.ne_zero, hpsum]
  have hup8 := Chebyshev.theta_le_log4_mul_x (x := 8 * (L : ℝ)) (by positivity)
  have hlog4' : log 4 ≤ 2 := by rw [hlog4]; linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  nlinarith only [Chebyshev.theta_nonneg (L : ℝ), hup8, mul_le_mul_of_nonneg_right hlog4' (show (0 : ℝ) ≤ 8 * L by positivity)]

private lemma pos_eps (ε : ℝ) (he : 0 < ε) (he1 : ε ≤ 1) :
    ∀ᶠ x : ℝ in atTop, ∃ n : ℕ, (n : ℝ) < x ∧ exp (log (log x) ^ (2 - ε)) < Erdos1100.tauPerp n := by
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let L (x : ℝ) := ⌊log x / 20⌋₊; let t (x : ℝ) := log (L x : ℝ)
  have hL : Tendsto L atTop atTop := tendsto_nat_floor_atTop.comp (by simpa only [div_eq_mul_inv] using tendsto_log_atTop.atTop_mul_const (by norm_num : (0 : ℝ) < (20 : ℝ)⁻¹))
  have ht : Tendsto t atTop atTop := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hL)
  have hsc : ∀ᶠ s : ℝ in atTop, 1 ≤ s ∧ log 40 ≤ s ∧ 2 * log 8 ≤ s ∧ 2 ≤ s ^ (1 - δ) ∧ 32 ≤ s ^ (ε - δ) ∧ log (32 * s ^ 2) ≤ (1 / 2) * s ^ δ := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (log 40), eventually_ge_atTop (2 * log 8),
      (tendsto_rpow_atTop (by dsimp [δ]; linarith : 0 < 1 - δ)).eventually_ge_atTop 2,
      (tendsto_rpow_atTop (by dsimp [δ]; linarith : 0 < ε - δ)).eventually_ge_atTop 32,
      (isLittleO_log_rpow_atTop hδ).bound (by norm_num : (0 : ℝ) < 1 / 8),
      (tendsto_rpow_atTop hδ).eventually_ge_atTop (4 * log 32)] with s hs h40 h8 hp2 hp32 hl hp4
    rw [norm_of_nonneg (log_nonneg hs), norm_of_nonneg (rpow_nonneg (by linarith) _)] at hl
    refine ⟨hs, h40, h8, hp2, hp32, ?_⟩
    rw [log_mul (by norm_num) (pow_ne_zero _ (by linarith)), log_pow]; norm_num; linarith
  filter_upwards [hL.eventually pw_large, ht.eventually hsc, eventually_ge_atTop (exp 1),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (1 : ℝ)] with x hxpr hxt hx hll
  let l := L x; let s := t x; let k := ⌊s ^ (1 - δ)⌋₊; let P := pw l; let m := P.card; let n := ∏ p ∈ P, p
  obtain ⟨hl8, hm, hn, hnlog⟩ := hxpr; obtain ⟨hs1, hs40, hs8, hs2, hs32, hslog⟩ := hxt
  change (l : ℝ) / (2 * s) ≤ m at hm; change log (n : ℝ) ≤ 16 * l at hnlog; change 0 < n at hn
  change 1 ≤ log (log x) at hll; change log (32 * s ^ 2) ≤ (1 / 2) * s ^ δ at hslog
  have hsp : 0 < s := by linarith
  have hlpos : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hxpos : 0 < x := (exp_pos _).trans_le hx
  have hlogpos : 0 < log x := log_pos ((one_lt_exp_iff.2 zero_lt_one).trans_le hx)
  have hk_le : (k : ℝ) ≤ s ^ (1 - δ) := Nat.floor_le (rpow_nonneg hsp.le _)
  have hk_ge : s ^ (1 - δ) / 2 ≤ k := by linarith [Nat.lt_floor_add_one (s ^ (1 - δ))]
  have hkpos : 0 < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
  have hk_s : (k : ℝ) ≤ s := hk_le.trans (by simpa [rpow_one] using rpow_le_rpow_of_exponent_le hs1 (by linarith : 1 - δ ≤ 1))
  let Q := 32 * s ^ 2; let B := (l : ℝ) / (4 * s ^ 2)
  have hQpos : 0 < Q := by positivity
  have hBpos : 0 < B := by positivity
  have hlogQ : 0 ≤ log Q := log_nonneg (by dsimp [Q]; nlinarith only [sq_nonneg (s - 1), hs1])
  have hQpow : Q ^ k ≤ exp (s / 2) := (log_le_iff_le_exp (pow_pos hQpos k)).1 <| by
    rw [log_pow]
    calc (k : ℝ) * log Q ≤ s ^ (1 - δ) * log Q := mul_le_mul_of_nonneg_right hk_le hlogQ
      _ ≤ s ^ (1 - δ) * ((1 / 2) * s ^ δ) := mul_le_mul_of_nonneg_left hslog (rpow_nonneg hsp.le _)
      _ = s / 2 := by rw [← mul_assoc, mul_right_comm, ← rpow_add hsp, show 1 - δ + δ = 1 by ring, rpow_one]; ring
  have hQexp : Q ≤ exp (s / 2) := (log_le_iff_le_exp hQpos).1 (by
    have : s ^ δ ≤ s := by simpa [rpow_one] using rpow_le_rpow_of_exponent_le hs1 (by dsimp [δ]; linarith : δ ≤ 1)
    linarith)
  have hExpL : exp s = l := exp_log hlpos
  have hBexp : exp (s / 2) ≤ B := (le_div_iff₀ (by positivity : 0 < 4 * s ^ 2)).2 <|
    (mul_le_mul_of_nonneg_left ((show 4 * s ^ 2 ≤ Q by dsimp [Q]; nlinarith only [sq_nonneg s]).trans hQexp) (exp_nonneg _)).trans_eq
      (by rw [← pow_two, ← exp_nat_mul, show ((2 : ℕ) : ℝ) * (s / 2) = s by norm_num; ring, hExpL])
  have hLle : (l : ℝ) ≤ log x / 20 := Nat.floor_le (by positivity)
  have hsloglog : log (log x) ≤ 2 * s := by
    have hlr : (8 : ℝ) ≤ l := by exact_mod_cast hl8
    have hlog := log_le_log hlogpos (by linarith [Nat.lt_floor_add_one (log x / 20)] : log x ≤ 40 * l)
    rw [log_mul (by norm_num) hlpos.ne'] at hlog; change log (log x) ≤ 2 * log (l : ℝ); linarith
  have hs8exp : 8 ≤ exp (s / 2) := (log_le_iff_le_exp (by norm_num)).1 (by linarith)
  have hEl : exp (s / 2) ≤ (l : ℝ) / 4 := (exp_le_exp.2 (show s / 2 ≤ s - log 4 by linarith [log_le_log (by norm_num : (0 : ℝ) < 4) (by norm_num : (4 : ℝ) ≤ 8)])).trans_eq
    (by rw [exp_sub, hExpL, exp_log (by norm_num)])
  have h8k : (8 : ℕ) ^ k < l := by
    have hr := (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) (by dsimp [Q]; nlinarith only [sq_nonneg (s - 1), hs1] : 8 ≤ Q) k).trans (hQpow.trans hEl)
    exact_mod_cast (show (8 : ℝ) ^ k < l by linarith)
  have hsep (j : ℕ) (hj : j ≤ k) : (8 * l) ^ j < l ^ (j + 1) := by
    rw [mul_pow, pow_succ]; simpa only [mul_comm] using Nat.mul_lt_mul_of_pos_right ((pow_le_pow_right₀ (by decide : 1 ≤ 8) hj).trans_lt h8k) (pow_pos (by omega : 0 < l) j)
  have hblock := block_bound P l (8 * l) k (by omega) (fun _ hp => pw_mem hp) (fun j hj => (hsep j hj.le).trans_le (pow_le_pow_right₀ (by omega) (by omega))) (hsep k le_rfl)
  have hBmul : B * (2 * s) = (l : ℝ) / (2 * s) := by dsimp [B]; field_simp [hsp.ne']; ring
  have h2k : 2 * k ≤ m := by
    have hb := mul_le_mul_of_nonneg_right (by linarith : 1 ≤ B) (show 0 ≤ 2 * s by positivity); rw [one_mul, hBmul] at hb
    exact_mod_cast (show 2 * (k : ℝ) ≤ m by linarith [hb.trans hm])
  have hBmk : B ≤ (m : ℝ) / (2 * k) := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * k)).2 ((mul_le_mul_of_nonneg_left (by linarith) hBpos.le).trans (hBmul.trans_le hm))
  let Y := B ^ k
  have hY : Y ≤ m.choose k := (pow_le_pow_left₀ hBpos.le hBmk _).trans <| by
    have hm' : (m : ℝ) / 2 ≤ (m + 1 - k : ℕ) := by rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; linarith [show 2 * (k : ℝ) ≤ m by exact_mod_cast h2k]
    have hfac : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
    calc ((m : ℝ) / (2 * k)) ^ k = ((m : ℝ) / 2) ^ k / (k : ℝ) ^ k := by rw [← div_pow]; congr 1; field_simp
      _ ≤ ((m + 1 - k : ℕ) : ℝ) ^ k / (k : ℝ) ^ k := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm' _) (by positivity)
      _ ≤ ((m + 1 - k : ℕ) : ℝ) ^ k / k.factorial := div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
      _ ≤ m.choose k := Nat.pow_le_choose k m
  have hGap : (((8 * l) ^ k / l : ℕ) : ℝ) ≤ Y / 4 := Nat.cast_div_le.trans <| by
    push_cast; rw [← show B * Q = 8 * (l : ℝ) by dsimp [B, Q]; field_simp [hsp.ne']; ring, mul_pow]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hQpow.trans hEl) (pow_nonneg hBpos.le _)) hlpos.le).trans_eq (by dsimp [Y]; field_simp [hlpos.ne'])
  have hYexp : exp ((k : ℝ) * (s / 2)) ≤ Y := by rw [exp_nat_mul]; exact pow_le_pow_left₀ (exp_nonneg _) hBexp _
  have hY8 : 8 ≤ Y := hs8exp.trans ((exp_le_exp.2 (by simpa using mul_le_mul_of_nonneg_right (by exact_mod_cast hkpos : (1 : ℝ) ≤ k) (show 0 ≤ s / 2 by positivity))).trans hYexp)
  have htau : Y / 2 ≤ Erdos1100.tauPerp n := by
    have hc : (m.choose k : ℝ) ≤ Erdos1100.tauPerp n + (((8 * l) ^ k / l : ℕ) : ℝ) + 2 := by exact_mod_cast hblock
    linarith
  have hU : log (log x) ^ (2 - ε) ≤ 4 * s ^ (2 - ε) := by
    have h4 : (2 : ℝ) ^ (2 - ε) ≤ 4 := (rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 2 - ε ≤ 2)).trans_eq (by norm_num [rpow_two])
    exact (rpow_le_rpow (by linarith) hsloglog (by linarith)).trans ((mul_rpow (by norm_num) hsp.le).trans_le (mul_le_mul_of_nonneg_right h4 (rpow_nonneg hsp.le _)))
  have hsk : s ^ (2 - δ) / 4 ≤ (k : ℝ) * (s / 2) := by
    have hh : s ^ (1 - δ) * s = s ^ (2 - δ) := by rw [← rpow_add_one hsp.ne']; congr 1; ring
    have := mul_le_mul_of_nonneg_right hk_ge (show 0 ≤ s / 2 by positivity); nlinarith only [hh, this]
  have hsexp : 8 * s ^ (2 - ε) ≤ s ^ (2 - δ) / 4 := by
    have hpow := mul_le_mul_of_nonneg_right hs32 (rpow_nonneg hsp.le (2 - ε))
    rw [← rpow_add hsp, show (ε - δ) + (2 - ε) = 2 - δ by ring] at hpow; linarith
  have hsE1 : 1 ≤ s ^ (2 - ε) := one_le_rpow hs1 (by linarith)
  have hlog4 : log 4 ≤ 3 := by linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
  have hUexp : exp (log (log x) ^ (2 - ε)) < Y / 4 :=
    (exp_lt_exp.2 (by linarith)).trans_le ((by rw [exp_sub, exp_log (by norm_num)] : exp ((k : ℝ) * (s / 2) - log 4) = exp ((k : ℝ) * (s / 2)) / 4).trans_le (div_le_div_of_nonneg_right hYexp (by norm_num)))
  exact ⟨n, (log_lt_log_iff (by exact_mod_cast hn) hxpos).1 (by linarith), hUexp.trans_le (by linarith [htau, hY8])⟩

theorem main : type_of% @Erdos1100.erdos_1100.variants.erdos_hall := fun ε hε => by
  filter_upwards [pos_eps (min ε 1) (lt_min hε zero_lt_one) (min_le_right _ _),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (1 : ℝ)] with x ⟨n, hnx, hn⟩ hx1
  exact ⟨n, hnx, (exp_le_exp.2 (rpow_le_rpow_of_exponent_le hx1 (by linarith [min_le_left ε 1]))).trans_lt hn⟩

end OMA.E1100

theorem OMA.solution : type_of% @Erdos1100.erdos_1100.variants.erdos_hall := OMA.E1100.main
