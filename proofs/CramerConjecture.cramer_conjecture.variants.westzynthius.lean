import FormalConjectures.Wikipedia.CramerConjecture

/-! Westzynthius via an Erdős–Rankin style covering (argument of the incumbent proof, credited to
@mucoucah): one residue per survivor (`one_by_one`), a greedy sieve by small primes (`greedy`),
the count of survivors (`count_S1`), divergence of the prime reciprocals (`exists_z`), the
Chebyshev estimates (`analytic`), the covering (`cover`), CRT above the primorial (`crt`) and the
final location of the gap all follow the incumbent. Changes: one Chebyshev upper-bound helper
`pi_up` used twice, a filter-complement count in `greedy`, a natural-number count in `cover`, the
gap length `(51 K + 1) m`, and shorter final estimates. -/

open Finset Real Nat

lemma OMA.one_by_one (S : Finset ℕ) : ∀ T : Finset ℕ, S.card ≤ T.card →
    ∃ a : ℕ → ℕ, ∀ j ∈ S, ∃ p ∈ T, j % p = a p := by
  classical
  induction S using Finset.induction_on with
  | empty => exact fun _ _ => ⟨id, by simp⟩
  | insert j S' hj ih =>
    intro T hT
    rw [card_insert_of_notMem hj] at hT
    obtain ⟨p, hp⟩ := card_pos.1 (by omega : 0 < T.card)
    obtain ⟨a, ha⟩ := ih (T.erase p) (by rw [card_erase_of_mem hp]; omega)
    refine ⟨Function.update a p (j % p), fun i hi =>
      (mem_insert.1 hi).elim (fun h => ⟨p, hp, by simp [h]⟩) fun hi => ?_⟩
    obtain ⟨q, hq, h⟩ := ha i hi
    exact ⟨q, mem_of_mem_erase hq, by rwa [Function.update_of_ne (ne_of_mem_erase hq)]⟩

lemma OMA.greedy (S T : Finset ℕ) (hT : ∀ p ∈ T, 0 < p) :
    ∃ a : ℕ → ℕ, ((S.filter (fun j => ∀ p ∈ T, j % p ≠ a p)).card : ℝ) ≤
      exp (-(∑ p ∈ T, (1:ℝ) / p)) * S.card := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨id, by simp⟩
  | insert q T' hq ih =>
    obtain ⟨a, ha⟩ := ih fun p hp => hT p (mem_insert_of_mem hp)
    have hq0 := hT q (mem_insert_self q T')
    set S1 := S.filter fun j => ∀ p ∈ T', j % p ≠ a p
    obtain ⟨r, -, hr⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
      (s := S1) (t := range q) (f := fun j => j % q) (b := (S1.card : ℝ) / q)
      (fun j _ => mem_range.2 (mod_lt j hq0)) ⟨0, mem_range.2 hq0⟩
      (by rw [card_range, nsmul_eq_mul]; exact le_of_eq (by field_simp))
    have hr : (S1.card : ℝ) / q ≤ (S1.filter fun j => j % q = r).card := hr
    refine ⟨Function.update a q r, ?_⟩
    have h : (S.filter fun j => ∀ p ∈ insert q T', j % p ≠ Function.update a q r p) ⊆
        S1.filter fun j => ¬ j % q = r := by
      intro j hj
      simp only [S1, mem_filter, forall_mem_insert, Function.update_self] at hj ⊢
      exact ⟨⟨hj.1, fun p hp => by
        have := hj.2.2 p hp
        rwa [Function.update_of_ne (ne_of_mem_of_not_mem hp hq)] at this⟩, hj.2.1⟩
    have h2 : (S1.filter fun j => ¬ j % q = r).card + (S1.filter fun j => j % q = r).card
        = S1.card := by rw [add_comm]; exact card_filter_add_card_filter_not _
    have h5 : ((S.filter fun j => ∀ p ∈ insert q T', j % p ≠ Function.update a q r p).card : ℝ) ≤
        (S1.filter fun j => ¬ j % q = r).card := by exact_mod_cast card_le_card h
    have h6 : ((S1.filter fun j => ¬ j % q = r).card : ℝ) + (S1.filter fun j => j % q = r).card
        = S1.card := by exact_mod_cast h2
    rw [sum_insert hq, neg_add, exp_add]
    have e : (S1.card : ℝ) - S1.card / q = (1 - 1 / q) * S1.card := by ring
    linarith [mul_le_mul_of_nonneg_right (one_sub_le_exp_neg (1 / (q:ℝ))) (cast_nonneg S1.card),
      mul_le_mul_of_nonneg_left ha (exp_pos (-(1 / (q:ℝ)))).le]

lemma OMA.count_S1 (D z m : ℕ) (hD : 1 ≤ D) (S : Finset ℕ)
    (hS : ∀ j ∈ S, 1 ≤ j ∧ j ≤ D * m ∧ ∀ p, p.Prime → z ≤ p → p ≤ m → ¬ p ∣ j) :
    (S.card : ℝ) ≤ 2 ^ z * √((D * m : ℕ) : ℝ) + D * (primeCounting (D * m) : ℝ) := by
  classical
  have h1 : S.card ≤ 2 ^ z * (D * m).sqrt + D * primeCounting (D * m) := by
    refine (card_le_card (t := smoothNumbersUpTo (D * m) z ∪ image (fun pr : ℕ × ℕ => pr.1 * pr.2)
      (range D ×ˢ primesLE (D * m))) fun j hj => ?_).trans
      ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
    · obtain ⟨hj1, hjy, hjP⟩ := hS j hj
      by_cases hs : j ∈ smoothNumbers z
      · exact mem_union_left _ (mem_smoothNumbersUpTo.2 ⟨hjy, hs⟩)
      obtain ⟨q, hq, hqj, hzq⟩ : ∃ q, q.Prime ∧ q ∣ j ∧ z ≤ q := by
        by_contra hcon
        exact hs (mem_smoothNumbers'.2 fun p hp hpj => by_contra fun h => hcon ⟨p, hp, hpj, by omega⟩)
      have hqm : m < q := by by_contra h; exact hjP q hq hzq (by omega) hqj
      obtain ⟨t, rfl⟩ := hqj
      have ht0 : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at hj1)
      have ht : t < D := by by_contra h; nlinarith [Nat.mul_le_mul hqm (not_lt.1 h)]
      exact mem_union_right _ (mem_image.2 ⟨(t, q), mem_product.2 ⟨mem_range.2 ht,
        mem_primesLE.2 ⟨(Nat.le_mul_of_pos_right q ht0).trans hjy, hq⟩⟩, mul_comm t q⟩)
    · exact (smoothNumbersUpTo_card_le _ _).trans (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right two_pos ((card_filter_le _ _).trans_eq (card_range z))))
    · exact card_image_le.trans (by rw [card_product, card_range, primesLE_card_eq_primeCounting])
  have h1R : (S.card : ℝ) ≤ 2 ^ z * ((D * m).sqrt : ℝ) + D * (primeCounting (D * m) : ℝ) := by
    exact_mod_cast h1
  linarith [mul_le_mul_of_nonneg_left (nat_sqrt_le_real_sqrt (a := D * m))
    (by positivity : (0:ℝ) ≤ 2 ^ z)]

lemma OMA.exists_z (B : ℝ) :
    ∃ z : ℕ, B ≤ exp (∑ p ∈ primesBelow z, (1:ℝ) / p) := by
  have hns : ¬ Summable (Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1:ℝ) / n)) :=
    not_summable_one_div_on_primes
  rw [not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun n => Set.indicator_nonneg (fun _ _ => by positivity) _)] at hns
  obtain ⟨z, hz⟩ := (hns.eventually (Filter.eventually_ge_atTop B)).exists
  refine ⟨z, ?_⟩
  have e : ∑ i ∈ range z, Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1:ℝ) / n) i
      = ∑ p ∈ primesBelow z, (1:ℝ) / p := by
    rw [primesBelow_eq_filter_range, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    simp [Set.indicator_apply]
  rw [e] at hz
  linarith [add_one_le_exp (∑ p ∈ primesBelow z, (1:ℝ) / p)]

/-- The logarithm is negligible against the square root. -/
lemma OMA.log_sqrt_small (B : ℝ) (hB : 0 < B) :
    ∀ᶠ m : ℕ in Filter.atTop, B * (Real.log m * Real.sqrt m) ≤ m := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1 / 2)).bound
    (by positivity : 0 < 1 / B)
  have h' := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h
  filter_upwards [h'] with m hm
  rw [← sqrt_eq_rpow] at hm
  have h1 : Real.log m ≤ 1 / B * Real.sqrt m := by
    calc Real.log m ≤ ‖Real.log m‖ := le_norm_self _
      _ ≤ 1 / B * ‖Real.sqrt m‖ := hm
      _ = 1 / B * Real.sqrt m := by rw [norm_of_nonneg (sqrt_nonneg _)]
  have hs : Real.sqrt m * Real.sqrt m = m := mul_self_sqrt (cast_nonneg m)
  have h2 : B * (Real.log m * Real.sqrt m) ≤ B * (1 / B * Real.sqrt m * Real.sqrt m) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (sqrt_nonneg _)) hB.le
  have h3 : B * (1 / B * Real.sqrt m * Real.sqrt m) = m := by
    rw [mul_assoc (1 / B), hs]; field_simp
  linarith

/-- Chebyshev input: the survivors, after the greedy saving, fit into the primes of `(m, 16 m]`. -/
lemma OMA.pi_up (n : ℕ) (m : ℝ) (h1 : 1 < m) (h : m ≤ n) :
    Real.log m * primeCounting n ≤ 4 * Real.log 2 * n + Real.log m * √n := by
  have hp := log_pos h1
  have hL := log_le_log (by linarith) h
  have hc := Chebyshev.pi_le_log4_mul_div (x := n) (by linarith)
  rw [floor_natCast, log_sqrt (cast_nonneg n)] at hc
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have e : Real.log n * (Real.log 4 * n / (Real.log n / 2)) = 4 * Real.log 2 * n := by
    have := (hp.trans_le hL).ne'
    rw [h4]; field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_left hc hp.le, mul_le_mul_of_nonneg_right hL
    (show 0 ≤ Real.log 4 * n / (Real.log n / 2) by positivity)]

lemma OMA.analytic (D z : ℕ) (hD : 1 ≤ D) (ε : ℝ) (hε : 0 ≤ ε)
    (h8 : 8 * ε * (D:ℝ) ^ 2 ≤ 1) :
    ∀ᶠ m : ℕ in Filter.atTop,
      ε * (2 ^ z * √((D * m : ℕ) : ℝ) + D * (primeCounting (D * m) : ℝ)) ≤
        (primeCounting (16 * m) : ℝ) - primeCounting m := by
  filter_upwards [OMA.log_sqrt_small (2 * ε * ((2:ℝ) ^ z + D) * √D + 4) (by positivity),
    Filter.eventually_ge_atTop 17] with m h5 hm17
  have hmR : (17:ℝ) ≤ m := by exact_mod_cast hm17
  have hmpos : (0:ℝ) < m := by linarith
  have hDR : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hℓpos : 0 < Real.log m := Real.log_pos (by linarith)
  have hℓs : Real.log m ≤ Real.log m * √m :=
    le_mul_of_one_le_right hℓpos.le (one_le_sqrt.2 (by linarith))
  have hlam : (1:ℝ) / 2 ≤ Real.log 2 := by linarith [log_two_gt_d9]
  have h1 := OMA.pi_up m m (by linarith) le_rfl
  have h2 : 16 * (m:ℝ) * Real.log 2 - 2 * Real.log m ≤
      2 * (Real.log m * (primeCounting (16 * m) : ℝ)) := by
    have h := Chebyshev.pi_ge (16 * m)
    push_cast at h
    rw [div_le_iff₀ (log_pos (by linarith))] at h
    have hl := log_le_log (by positivity) (by nlinarith : 16 * (m:ℝ) + 1 ≤ m * m)
    rw [log_mul hmpos.ne' hmpos.ne'] at hl
    nlinarith [mul_le_mul_of_nonneg_left ((log_le_log (by linarith)
      (by linarith : 16 * (m:ℝ) ≤ 16 * m + 1)).trans hl)
      (cast_nonneg (α := ℝ) (primeCounting (16 * m)))]
  have hsqD : √((D * m : ℕ) : ℝ) = √D * √m := by rw [cast_mul, sqrt_mul (cast_nonneg D)]
  have h3 := OMA.pi_up (D * m) m (by linarith) (by rw [cast_mul]; nlinarith)
  rw [hsqD, cast_mul] at h3
  rw [hsqD]
  have hm0 : (0:ℝ) ≤ m := hmpos.le
  have e1 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hε (cast_nonneg (α := ℝ) D))
  have e2 := mul_le_mul_of_nonneg_left h8 (mul_nonneg (by linarith : (0:ℝ) ≤ Real.log 2) hm0)
  have e3 := mul_nonneg hm0 (sub_nonneg.mpr hlam)
  have key : Real.log m * (ε * (2 ^ z * (√D * √m) +
      D * (primeCounting (D * m) : ℝ))) ≤
      Real.log m * ((primeCounting (16 * m) : ℝ) - primeCounting m) := by
    nlinarith [e1, e2, e3, h5, h1, h2, hℓs, hm0]
  exact le_of_mul_le_mul_left key hℓpos

lemma OMA.cover (D z m : ℕ) (hD : 1 ≤ D) (hz : z ≤ m)
    (hcount : exp (-(∑ p ∈ primesBelow z, (1:ℝ) / p)) *
      (2 ^ z * √((D * m : ℕ) : ℝ) + D * (primeCounting (D * m) : ℝ)) ≤
        (primeCounting (16 * m) : ℝ) - primeCounting m) :
    ∃ a : ℕ → ℕ, ∀ j ∈ Icc 1 (D * m), ∃ p, p.Prime ∧ p ≤ 16 * m ∧ j % p = a p := by
  classical
  set S1 := (Icc 1 (D * m)).filter fun j => ∀ p, p.Prime → z ≤ p → p ≤ m → ¬ p ∣ j
  obtain ⟨aG, hG⟩ := OMA.greedy S1 (primesBelow z) fun p hp => (prime_of_mem_primesBelow hp).pos
  set S2 := S1.filter fun j => ∀ p ∈ primesBelow z, j % p ≠ aG p
  have hS1 := OMA.count_S1 D z m hD S1 fun j hj => by
    obtain ⟨hjI, hjP⟩ := mem_filter.1 hj
    exact ⟨(mem_Icc.1 hjI).1, (mem_Icc.1 hjI).2, hjP⟩
  have h := le_card_sdiff (primesLE m) (primesLE (16 * m))
  rw [primesLE_card_eq_primeCounting, primesLE_card_eq_primeCounting] at h
  have : (S2.card : ℝ) + primeCounting m ≤ primeCounting (16 * m) := by
    linarith [mul_le_mul_of_nonneg_left hS1 (exp_pos (-(∑ p ∈ primesBelow z, (1:ℝ) / p))).le]
  have : S2.card + primeCounting m ≤ primeCounting (16 * m) := by exact_mod_cast this
  obtain ⟨aO, hO⟩ := OMA.one_by_one S2 _
    (by omega : S2.card ≤ (primesLE (16 * m) \ primesLE m).card)
  refine ⟨fun p => if p < z then aG p else if p ≤ m then 0 else aO p, fun j hj => ?_⟩
  by_cases h1 : ∃ p, p.Prime ∧ z ≤ p ∧ p ≤ m ∧ p ∣ j
  · obtain ⟨p, hp, hzp, hpm, t, rfl⟩ := h1
    exact ⟨p, hp, by omega, by simp [not_lt.2 hzp, hpm]⟩
  by_cases h2 : ∃ p ∈ primesBelow z, j % p = aG p
  · obtain ⟨p, hp, hpe⟩ := h2
    have hp' := mem_primesBelow.1 hp
    exact ⟨p, hp'.2, by omega, by simp [hp'.1, hpe]⟩
  obtain ⟨p, hpT, hpe⟩ := hO j (mem_filter.2 ⟨mem_filter.2 ⟨hj, fun p hp hzp hpm hpj =>
    h1 ⟨p, hp, hzp, hpm, hpj⟩⟩, fun p hp hpe => h2 ⟨p, hp, hpe⟩⟩)
  obtain ⟨h16, hpm⟩ := mem_sdiff.1 hpT
  have h16 := mem_primesLE.1 h16
  have hgt : m < p := by by_contra hle; exact hpm (mem_primesLE.2 ⟨by omega, h16.2⟩)
  exact ⟨p, h16.2, h16.1, by simp [show ¬ p < z by omega, show ¬ p ≤ m by omega, hpe]⟩

lemma OMA.crt (n : ℕ) (b : ℕ → ℕ) : ∃ A : ℕ, primorial n ≤ A ∧ A < 2 * primorial n ∧
    ∀ p, p.Prime → p ≤ n → A ≡ b p [MOD p] := by
  classical
  have hs : ∀ p ∈ primesLE n, (id p : ℕ) ≠ 0 :=
    fun p hp => (prime_of_mem_primesLE hp).ne_zero
  have pp : Set.Pairwise (primesLE n : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hne
    exact (coprime_primes (prime_of_mem_primesLE (mem_coe.mp hp))
      (prime_of_mem_primesLE (mem_coe.mp hq))).mpr hne
  obtain ⟨A0, hA0⟩ := chineseRemainderOfFinset b id (primesLE n) hs pp
  refine ⟨A0 % primorial n + primorial n, Nat.le_add_left _ _, ?_, ?_⟩
  · have := mod_lt A0 (primorial_pos n)
    omega
  · intro p hp hpn
    have hmem : p ∈ primesLE n := mem_primesLE.mpr ⟨hpn, hp⟩
    have hdvd : p ∣ primorial n := (Nat.Prime.dvd_primorial_iff hp).mpr hpn
    have h1 : A0 % primorial n ≡ A0 [MOD p] := (mod_modEq A0 (primorial n)).of_dvd hdvd
    have h2 : A0 % primorial n + primorial n ≡ A0 % primorial n [MOD p] := by
      have h3 : primorial n ≡ 0 [MOD p] := (modEq_zero_iff_dvd).mpr hdvd
      simpa using ModEq.add_left (A0 % primorial n) h3
    exact h2.trans (h1.trans (hA0 p hmem))

theorem OMA.solution : type_of% @CramerConjecture.cramer_conjecture.variants.westzynthius := by
  intro M
  rw [Filter.frequently_atTop]
  intro N0
  classical
  have hinf : (Set.ofPred Nat.Prime).Infinite := infinite_setOfPred_prime
  obtain ⟨K, hK⟩ : ∃ K : ℕ, |M| ≤ K := ⟨⌈|M|⌉₊, le_ceil _⟩
  obtain ⟨z, hz⟩ := OMA.exists_z (8 * ((51 * K + 1 : ℕ) : ℝ) ^ 2)
  have hε0 := (exp_pos (-(∑ p ∈ primesBelow z, (1:ℝ) / p))).le
  obtain ⟨m, hcount, hmge⟩ := ((OMA.analytic (51 * K + 1) z (by omega) _ hε0 (by
    have := mul_le_mul_of_nonneg_left hz hε0
    rw [← exp_add, neg_add_cancel, exp_zero] at this
    linarith)).and (Filter.eventually_ge_atTop (z + nth Nat.Prime (N0 + 1) + 17))).exists
  obtain ⟨a, ha⟩ := OMA.cover (51 * K + 1) z m (by omega) (by omega) hcount
  obtain ⟨A, hA1, hA2, hA3⟩ := OMA.crt (16 * m) (fun p => p - a p)
  have hAm : 16 * m ≤ A := le_primorial_self.trans hA1
  have hnp : ∀ j, 1 ≤ j → j ≤ (51 * K + 1) * m → ¬ (A + j).Prime := by
    intro j hj1 hj2 hprime
    obtain ⟨p, hp, hpn, hpa⟩ := ha j (mem_Icc.2 ⟨hj1, hj2⟩)
    have hle : a p ≤ p := by rw [← hpa]; exact (mod_lt j hp.pos).le
    have hmod : A + j ≡ p - a p + a p [MOD p] :=
      (hA3 p hp hpn).add (by rw [← hpa]; exact (mod_modEq j p).symm)
    rw [Nat.sub_add_cancel hle] at hmod
    have := (Nat.prime_dvd_prime_iff_eq hp hprime).1
      (Nat.dvd_of_mod_eq_zero (Eq.trans hmod (Nat.mod_self p)))
    omega
  have hcN : N0 + 1 ≤ count Nat.Prime (A + 1) := by
    rw [← primeCounting'_nth_eq (N0 + 1)]; exact count_monotone _ (by omega)
  set c := count Nat.Prime (A + 1)
  have hlow : nth Nat.Prime (c - 1) < A + 1 := nth_lt_of_lt_count (by omega)
  have hhigh : A + 1 ≤ nth Nat.Prime c := le_nth_count hinf (A + 1)
  have hfar : A + (51 * K + 1) * m < nth Nat.Prime c := by
    by_contra h
    exact hnp (nth Nat.Prime c - A) (by omega) (by omega)
      (by rw [Nat.add_sub_cancel' (by omega)]; exact nth_mem_of_infinite hinf c)
  have hgap : (51 * K + 1) * m ≤ primeGap (c - 1) := by
    unfold primeGap
    rw [show c - 1 + 1 = c by omega]
    omega
  refine ⟨c - 1, by omega, ?_⟩
  have hgapR : (((51 * K + 1) * m : ℕ) : ℝ) ≤ primeGap (c - 1) := by exact_mod_cast hgap
  push_cast at hgapR
  have h1 : nth Nat.Prime (c - 1) ≤ 4 ^ (16 * m + 1) := by
    have := primorial_le_four_pow (16 * m); rw [pow_succ]; omega
  have hlogP := log_le_log (by exact_mod_cast (nth_mem_of_infinite hinf (c - 1)).pos)
    (show (nth Nat.Prime (c - 1) : ℝ) ≤ (4:ℝ) ^ (16 * m + 1) by exact_mod_cast h1)
  rw [Real.log_pow] at hlogP
  push_cast at hlogP
  have hlogP0 := log_natCast_nonneg (nth Nat.Prime (c - 1))
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self M) hlogP0,
    mul_le_mul hK hlogP hlogP0 (cast_nonneg K),
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4))
      (by positivity : (0:ℝ) ≤ K * (16 * m + 1)),
    mul_nonneg (cast_nonneg (α := ℝ) K) (sub_nonneg.2 hm1)]
