import FormalConjectures.ErdosProblems.«955»

section
open Filter Finset ArithmeticFunction
open scoped Topology Function ArithmeticFunction.sigma

private def alw (p : ℕ) : Finset ℕ := (range (p ^ 2)).filter fun r => ¬ p ∣ r ∨ r = 0

private theorem card_alw {p : ℕ} (hp : p.Prime) : (alw p).card = p ^ 2 - (p - 1) := by
  let bad := (Ico 1 p).map ⟨(p * ·), fun _ _ h => mul_left_cancel₀ hp.ne_zero h⟩
  have hb : bad ⊆ range (p ^ 2) := fun r hr => by
    obtain ⟨k, hk, rfl⟩ := mem_map.1 hr
    exact mem_range.2 (by change p * k < p ^ 2; rw [sq]; exact Nat.mul_lt_mul_of_pos_left (mem_Ico.1 hk).2 hp.pos)
  have heq : alw p = range (p ^ 2) \ bad := by
    ext r; simp only [alw, mem_filter, Finset.mem_sdiff]
    refine and_congr_right fun hr => ⟨?_, fun h => ?_⟩
    · rintro (h | rfl) h2 <;> obtain ⟨x, hx, he⟩ := mem_map.1 h2
      · exact h ⟨x, he.symm⟩
      · have := (mem_Ico.1 hx).1; change p * x = 0 at he; nlinarith [hp.pos]
    · by_cases hd : p ∣ r
      · right; obtain ⟨x, rfl⟩ := hd; by_contra hm; apply h
        refine mem_map.2 ⟨x, mem_Ico.2 ⟨by cases x <;> simp_all, ?_⟩, rfl⟩
        have h' := mem_range.1 hr; rw [sq] at h'; exact Nat.lt_of_mul_lt_mul_left h'
      · exact Or.inl hd
  rw [heq, card_sdiff_of_subset hb, card_range]; simp [bad, Nat.card_Ico]

private theorem sieve_rat (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (N : ℕ)
    (hN : (∏ p : ↥P, p.1 ^ 2) ≤ N) (A : Finset ℕ) (hA : A ⊆ range N)
    (hg : ∀ x ∈ A, ∀ p ∈ P, p ∣ x → p ^ 2 ∣ x) :
    (A.card : ℝ) / N ≤ 2 * ∏ p ∈ P, (1 - 1 / (2 * (p : ℝ))) := by
  classical
  let sqp (p : ↥P) := p.1 ^ 2; let M := ∏ p : ↥P, sqp p; let K := ∏ p : ↥P, (p.1 ^ 2 - (p.1 - 1))
  have hM : 0 < M := prod_pos fun p _ => pow_pos (hP _ p.2).pos _
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  have hNp : (0 : ℝ) < N := by exact_mod_cast hM.trans_le hN
  have hcop : Pairwise (Nat.Coprime on sqp) := fun a b hab =>
    ((Nat.coprime_primes (hP _ a.2) (hP _ b.2)).2 (fun h => hab (Subtype.ext h)) |>.pow_left _).pow_right _
  let tag : ↥A → Fin (N / M + 1) × ((p : ↥P) → ↥(alw p.1)) := fun a =>
    (⟨a.1 / M, Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.1 (hA a.2)).le)⟩, fun p =>
      ⟨a.1 % sqp p, mem_filter.2 ⟨mem_range.2 (Nat.mod_lt _ (pow_pos (hP _ p.2).pos _)),
        if hl : p.1 ∣ a.1 % sqp p then Or.inr (Nat.mod_eq_zero_of_dvd (hg a.1 a.2 p.1 p.2
          (by rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_mod_of_dvd a.1 ⟨p.1, sq p.1⟩]; exact Nat.mod_eq_zero_of_dvd hl)))
        else Or.inl hl⟩⟩)
  have ht : Function.Injective tag := fun a b hab => by
    have hq : a.1 / M = b.1 / M := congrArg (·.1.1) hab
    have hr : a.1 % M = b.1 % M := (ZMod.natCast_eq_natCast_iff' ..).1 ((ZMod.prodEquivPi sqp hcop).injective <| funext fun p => by
      simp only [ZMod.prodEquivPi_apply, map_natCast]; exact (ZMod.natCast_eq_natCast_iff' ..).2 (congrArg (fun x => (x.2 p).1) hab))
    exact Subtype.ext (by rw [← Nat.div_add_mod a.1 M, hq, hr, Nat.div_add_mod])
  have hc0 : A.card ≤ (N / M + 1) * K := by
    have h := Fintype.card_le_of_injective tag ht
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi] at h
    simpa only [Fintype.card_coe, fun p : ↥P => card_alw (hP p.1 p.2), M, K, sqp] using h
  have hNM : (1 : ℝ) ≤ (N : ℝ) / M := (le_div_iff₀ hMp).2 (by simpa using (by exact_mod_cast hN : (M : ℝ) ≤ N))
  have hdiv : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / M := (le_div_iff₀ hMp).2 (by exact_mod_cast Nat.div_mul_le_self N M)
  have hprod : (K : ℝ) / M ≤ ∏ p ∈ P, (1 - 1 / (2 * (p : ℝ))) := by
    calc (K : ℝ) / M = ∏ p : ↥P, (((p.1 ^ 2 - (p.1 - 1) : ℕ) : ℝ) / (p.1 : ℝ) ^ 2) := by dsimp [K, M, sqp]; push_cast; rw [prod_div_distrib]
      _ ≤ ∏ p : ↥P, (1 - 1 / (2 * (p.1 : ℝ))) := Finset.prod_le_prod (fun _ _ => by positivity) fun p _ => by
        have hp := hP _ p.2; have : (2 : ℝ) ≤ p.1 := by exact_mod_cast hp.two_le
        rw [Nat.cast_sub ((Nat.sub_le ..).trans (Nat.le_self_pow (by decide) _)), Nat.cast_sub hp.pos]; push_cast; field_simp; nlinarith
      _ = _ := prod_attach P fun p => (1 : ℝ) - 1 / (2 * p)
  have hc : (A.card : ℝ) ≤ (((N / M : ℕ) : ℝ) + 1) * K := by exact_mod_cast hc0
  calc (A.card : ℝ) / N ≤ (((N / M : ℕ) : ℝ) + 1) * K / N := by gcongr
    _ ≤ ((N : ℝ) / M + (N : ℝ) / M) * K / N := by gcongr
    _ = 2 * ((K : ℝ) / M) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by norm_num)

private noncomputable def rcp {q : ℕ} (a : ZMod q) (n : ℕ) : ℝ :=
  if n.Prime ∧ (n : ZMod q) = a then (n : ℝ)⁻¹ else 0

private theorem ap_div {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a) : ¬ Summable (rcp a) := by
  classical
  intro hs
  let R := vonMangoldt.residueClass a; let d (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let F (k n : ℕ) : ℝ := d k * (R n / (n : ℝ) ^ (1 + d k))
  let G (n : ℕ) : ℝ := (if n.Prime then 0 else R n / (n : ℝ)) + rcp a n
  have hd (k : ℕ) : 0 < d k := by dsimp [d]; positivity
  have hd1 (k : ℕ) : d k ≤ 1 := (div_le_one₀ (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hdl : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hG : Summable G := by
    convert (vonMangoldt.summable_residueClass_non_primes_div a).add hs using 1; funext n; dsimp [G, R]; split <;> simp_all
  have hF (k n : ℕ) : 0 ≤ F k n := mul_nonneg (hd k).le (div_nonneg (vonMangoldt.residueClass_nonneg a n) (by positivity))
  have hdom (k n : ℕ) : ‖F k n‖ ≤ G n := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hF k n)]
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [F, G, R, rcp]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    by_cases hp : n.Prime
    · by_cases he : (n : ZMod q) = a
      · have hR : R n = Real.log n := by simp [R, vonMangoldt.residueClass, Set.indicator_of_mem, he, vonMangoldt_apply_prime hp]
        simp only [F, G, hp, if_true, zero_add, rcp, he, and_self, hR]
        rw [Real.rpow_add hn', Real.rpow_one, Real.rpow_def_of_pos hn',
          show d k * (Real.log n / ((n : ℝ) * Real.exp (Real.log n * d k))) = (Real.log n * d k / Real.exp (Real.log n * d k)) * (n : ℝ)⁻¹ by ring]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          ((div_le_one₀ (Real.exp_pos _)).2 (by linarith [Real.add_one_le_exp (Real.log n * d k)])) (inv_nonneg.2 hn'.le)
      · have hR : R n = 0 := by simp [R, vonMangoldt.residueClass, Set.indicator_of_notMem, he]
        simp [F, G, rcp, hp, he, hR]
    · simp only [G, hp, if_false, rcp, false_and, add_zero]
      calc F k n ≤ 1 * (R n / (n : ℝ) ^ (1 + d k)) := mul_le_mul_of_nonneg_right (hd1 k) (div_nonneg (vonMangoldt.residueClass_nonneg a n) (by positivity))
        _ ≤ _ := by
          rw [one_mul]
          exact div_le_div_of_nonneg_left (vonMangoldt.residueClass_nonneg a n) hn'
            ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [hd k])))
  have hpt n : Tendsto (fun k => F k n) atTop (𝓝 0) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [F, R]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hp : Tendsto (fun k => (n : ℝ) ^ (1 + d k)) atTop (𝓝 (n : ℝ)) := by
      simp_rw [Real.rpow_def_of_pos hn']
      have harg : Tendsto (fun k => Real.log n * (1 + d k)) atTop (𝓝 (Real.log n)) := by
        simpa only [add_zero, mul_one] using (((tendsto_const_nhds (x := (1 : ℝ))).add hdl).const_mul (Real.log n))
      simpa only [Function.comp_def, Real.exp_log hn'] using Real.continuous_exp.continuousAt.tendsto.comp harg
    simpa only [F, Pi.div_apply, Pi.mul_apply, zero_mul] using hdl.mul ((tendsto_const_nhds (x := R n)).div hp hn'.ne')
  obtain ⟨C, hC⟩ := vonMangoldt.LSeries_residueClass_lower_bound ha
  have hlo (k : ℕ) : (q.totient : ℝ)⁻¹ - d k * C ≤ ∑' n, F k n := by
    have hb := mul_le_mul_of_nonneg_left (hC (x := 1 + d k) ⟨by linarith [hd k], by linarith [hd1 k]⟩) (hd k).le
    rwa [show 1 + d k - 1 = d k by ring, show d k * ((q.totient : ℝ)⁻¹ / d k - C) = (q.totient : ℝ)⁻¹ - d k * C by field_simp [(hd k).ne'], ← tsum_mul_left] at hb
  exact not_le_of_gt (inv_pos.2 (show (0 : ℝ) < q.totient by exact_mod_cast q.totient.pos_of_neZero))
    (le_of_tendsto_of_tendsto' (by simpa using tendsto_const_nhds.sub (hdl.mul_const C))
      (by simpa using tendsto_tsum_of_dominated_convergence hG hpt (Eventually.of_forall hdom)) hlo)

private theorem sm_sieve {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a) (ε : ℝ) (hε : 0 < ε) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ (p : ZMod q) = a) ∧
      ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ range N → (∀ n ∈ A, ∀ p ∈ P, p ∣ n → p ^ 2 ∣ n) → (A.card : ℝ) ≤ ε * N := by
  classical
  have hs := (not_summable_iff_tendsto_nat_atTop_of_nonneg fun n => by unfold rcp; split <;> positivity).1 (ap_div a ha)
  obtain ⟨K, hK⟩ := ((tendsto_atTop.1 hs) (-2 * Real.log (ε / 2))).exists
  let P := (range K).filter fun p : ℕ => p.Prime ∧ (p : ZMod q) = a
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ (p : ZMod q) = a := (mem_filter.1 hp).2
  refine ⟨P, hP, ?_⟩
  have hbig : -Real.log (ε / 2) ≤ ∑ p ∈ P, 1 / (2 * (p : ℝ)) := by
    have h1 : (∑ p ∈ range K, rcp a p) = ∑ p ∈ P, (p : ℝ)⁻¹ := by simp only [rcp, P, sum_filter]
    have h2 : (∑ p ∈ P, (p : ℝ)⁻¹) / 2 = ∑ p ∈ P, 1 / (2 * (p : ℝ)) := by
      rw [sum_div]; exact sum_congr rfl fun p _ => by rw [one_div, mul_inv]; ring
    rw [h1] at hK; rw [← h2]; linarith
  have hsm : 2 * ∏ p ∈ P, (1 - 1 / (2 * (p : ℝ))) ≤ ε := by
    have hle : (∏ p ∈ P, (1 - 1 / (2 * (p : ℝ)))) ≤ Real.exp (-(∑ p ∈ P, 1 / (2 * (p : ℝ)))) := by
      rw [← sum_neg_distrib, Real.exp_sum]
      exact Finset.prod_le_prod (fun p hp => sub_nonneg.2 <| by
        have : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).1.two_le
        rw [div_le_one₀ (by linarith)]; linarith)
        fun p _ => by simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(1 / (2 * (p : ℝ))))
    calc _ ≤ 2 * Real.exp (-(∑ p ∈ P, 1 / (2 * (p : ℝ)))) := by gcongr
      _ ≤ 2 * Real.exp (Real.log (ε / 2)) := by gcongr; linarith
      _ = ε := by rw [Real.exp_log (by positivity)]; ring
  let M := ∏ p : ↥P, p.1 ^ 2
  have hM : 0 < M := prod_pos fun p _ => pow_pos (hP _ p.2).1.pos _
  filter_upwards [eventually_ge_atTop M] with N hN A hA hg
  exact (div_le_iff₀ (show (0 : ℝ) < N by exact_mod_cast hM.trans_le hN)).1
    ((sieve_rat P (fun p hp => (hP p hp).1) N hN A hA hg).trans hsm)

private theorem sig_exc (d : ℕ) [NeZero d] (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (((range N).filter fun n => ¬ d ∣ σ 1 n).card : ℝ) ≤ ε * N := by
  obtain ⟨P, hP, hA⟩ := sm_sieve (-1 : ZMod d) isUnit_one.neg ε hε
  filter_upwards [hA] with N hN
  refine hN _ (filter_subset _ _) fun n hn p hp hpn => by_contra fun hp2 => (mem_filter.1 hn).2 ?_
  obtain ⟨m, rfl⟩ := hpn; have hp' := (hP p hp).1
  have hco : p.Coprime m := (hp'.coprime_iff_not_dvd).2 fun ⟨l, hl⟩ => hp2 ⟨l, by rw [hl]; ring⟩
  have hpl : d ∣ p + 1 := (ZMod.natCast_eq_zero_iff ..).1 (by push_cast; rw [(hP p hp).2, neg_add_cancel])
  have hσ : σ 1 p = p + 1 := by simpa [hp'.divisors, hp'.ne_one, hp'.ne_one.symm, add_comm] using sigma_one_apply p
  rw [isMultiplicative_sigma.map_mul_of_coprime hco, hσ]; exact dvd_mul_of_dvd_left hpl _

theorem OMA.solution : type_of% @Erdos955.erdos_955.variants.troupe_sum_of_two_squares := by
  classical
  let E (n : ℕ) := ∃ a b : ℕ, Erdos955.s n = a ^ 2 + b ^ 2
  change {n | E n}.HasDensity 0
  rw [Set.HasDensity, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨P, hp, hs⟩ := sm_sieve (-1 : ZMod 4) isUnit_one.neg (ε / 4) (by positivity)
  let η := ε / (4 * (P.card + 1)); let T := P.sup fun q => q ^ 2 + 1
  let bad (N q : ℕ) := (range N).filter fun n => ¬ q ^ 2 ∣ σ 1 n
  have hbad : ∀ᶠ N : ℕ in atTop, ∀ q ∈ P, ((bad N q).card : ℝ) ≤ η * N :=
    (eventually_all_finset P).2 fun q hq => by
      let : NeZero (q ^ 2) := ⟨pow_ne_zero _ (hp q hq).1.ne_zero⟩
      exact sig_exc (q ^ 2) η (by dsimp [η]; positivity)
  filter_upwards [eventually_ge_atTop 1, hs, hbad, tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 * (T : ℝ) / ε)] with N hN hs hσ hT
  let allS (n : ℕ) : Prop := ∀ q ∈ P, q ^ 2 ∣ σ 1 n
  let A := (range N).filter E; let B := A.filter fun n => T ≤ n ∧ allS n; let C := P.biUnion (bad N)
  have hcov : A ⊆ B ∪ (range T ∪ C) := fun n hn => by
    by_cases h1 : n < T
    · exact mem_union_right _ (mem_union_left _ (mem_range.2 h1))
    by_cases h2 : allS n
    · exact mem_union_left _ (mem_filter.2 ⟨hn, by omega, h2⟩)
    · change ¬ ∀ q ∈ P, q ^ 2 ∣ σ 1 n at h2; push Not at h2; obtain ⟨q, hq, hnq⟩ := h2
      exact mem_union_right _ (mem_union_right _ (mem_biUnion.2 ⟨q, hq, mem_filter.2 ⟨(mem_filter.1 hn).1, hnq⟩⟩))
  have hB : (B.card : ℝ) ≤ ε / 4 * N := hs B ((filter_subset _ _).trans (filter_subset _ _)) fun n hn q hq hqn => by
    obtain ⟨hna, _, hnq⟩ := mem_filter.1 hn; obtain ⟨a, b, hab⟩ := (mem_filter.1 hna).2
    have hq' := (hp q hq).1; have hσ' := hnq q hq
    have hqs : q ∣ Erdos955.s n := Nat.dvd_sub (dvd_trans (dvd_pow_self q (by decide)) hσ') hqn
    have hqs2 : q ^ 2 ∣ Erdos955.s n := by
      rcases eq_or_ne (Erdos955.s n) 0 with h | h
      · simp [h]
      have := Fact.mk hq'
      obtain ⟨k, hk⟩ := Nat.eq_sq_add_sq_iff.1 ⟨a, b, hab⟩ q (Nat.mem_primeFactors.2 ⟨hq', hqs, h⟩)
        ((ZMod.natCast_eq_natCast_iff' q 3 4).1 ((hp q hq).2.trans (by decide)))
      exact (pow_dvd_pow q (by have := one_le_padicValNat_of_dvd h hqs; omega)).trans pow_padicValNat_dvd
    have h := Nat.dvd_sub hσ' hqs2
    have hge : n ≤ σ 1 n := by rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]; exact Nat.le_add_left _ _
    rwa [Erdos955.s, Nat.sub_sub_self hge] at h
  have hC : (C.card : ℝ) ≤ ε / 4 * N := calc
    _ ≤ ∑ q ∈ P, ((bad N q).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _ ∈ P, η * N := sum_le_sum hσ
    _ = (P.card : ℝ) * (η * N) := by simp
    _ ≤ ((P.card : ℝ) + 1) * (η * N) := mul_le_mul_of_nonneg_right (by linarith) (by dsimp [η]; positivity)
    _ = _ := by dsimp [η]; field_simp
  have hT' : (T : ℝ) ≤ ε / 4 * N := by have := (div_le_iff₀ hε).1 hT; linarith
  have hA : (A.card : ℝ) ≤ (3 * ε / 4) * N := by
    have : (A.card : ℝ) ≤ B.card + T + C.card := by
      exact_mod_cast (show A.card ≤ B.card + T + C.card from by
        have h1 := (card_le_card hcov).trans (card_union_le _ _)
        have h2 := card_union_le (range T) C; rw [card_range] at h2; omega)
    linarith
  have hset : (A : Set ℕ) = {n | E n} ∩ Set.Iio N := by ext n; simp [A, and_comm]
  have hpd : ({n | E n} : Set ℕ).partialDensity Set.univ N = (A.card : ℝ) / N := by
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio, ← hset, Set.ncard_coe_finset]
  rw [Real.dist_eq, hpd, sub_zero, abs_of_nonneg (by positivity)]
  exact ((div_le_iff₀ (by exact_mod_cast hN : 0 < (N : ℝ))).2 hA).trans_lt (by linarith)

end
