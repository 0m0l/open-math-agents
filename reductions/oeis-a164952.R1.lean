import OMAStatements.S_oeis_a164952

-- A164952 reduces to constructing arbitrarily late prime pairs whose
-- scaled interval contains no primes. The proof establishes the other
-- required input, arbitrarily late crowded gaps, from the divergent
-- reciprocal prime series.
-- Source: https://oeis.org/A164952
-- Credit: @AllInStride

namespace OMA.A164952

open S_oeis_a164952
open scoped BigOperators

set_option maxHeartbeats 4000000 in
lemma witness_of_arbitrarily_late_empty_scaled_intervals {k : ℝ} (hk : 2 ≤ k)
    (hempty : ∀ N : ℕ, ∃ u v : ℕ, N ≤ u ∧ u.Prime ∧ v.Prime ∧ u < v ∧
      ∀ t : ℕ, t.Prime → k * u < (t : ℝ) → (t : ℝ) ≤ k * v → False) :
    ∃ p : ℕ, p.Prime ∧ HasIntervalProperty k p ∧ ¬ Ramanujan k p := by
  classical
  let intervalPrimes (k x : ℝ) : Finset ℕ := by
    classical
    exact (Finset.range (⌊x⌋₊ + 1)).filter fun p : ℕ => p.Prime ∧ x / k < (p : ℝ)

  have mem_intervalPrimes {k x : ℝ} {p : ℕ} (hx : 0 ≤ x) :
      p ∈ intervalPrimes k x ↔ p.Prime ∧ x / k < (p : ℝ) ∧ (p : ℝ) ≤ x := by
    simp only [intervalPrimes, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
      Nat.le_floor_iff hx]
    tauto

  have not_ramanujan_of_later_count_le {k : ℝ} {p : ℕ} {z : ℝ}
      (hp : 0 < p) (hz : (p : ℝ) ≤ z)
      (hcount : ∀ x : ℝ, ((p - 1 : ℕ) : ℝ) ≤ x → x < (p : ℝ) →
        intervalCount k z ≤ intervalCount k x) : ¬ Ramanujan k p := by
    rintro ⟨n, -, hn⟩
    have hnz : n ≤ intervalCount k z := hn.1 z hz
    have hpred : p - 1 ∈ {m : ℕ | ∀ x : ℝ, (m : ℝ) ≤ x → n ≤ intervalCount k x} := by
      intro x hx
      by_cases hxp : x < (p : ℝ)
      · exact hnz.trans (hcount x hx hxp)
      · exact hn.1 x (le_of_not_gt hxp)
    have := hn.2 hpred
    omega

  let primeAt (i : ℕ) : ℕ := Nat.nth Nat.Prime i

  have primeAt_prime (i : ℕ) : (primeAt i).Prime := Nat.prime_nth_prime i

  have primeAt_strictMono : StrictMono primeAt :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime

  have not_prime_between {i t : ℕ} (h₁ : primeAt i < t) (h₂ : t < primeAt (i + 1)) :
      ¬ t.Prime := by
    intro ht
    have heq : primeAt t.primeCounting' = t := Nat.nth_count ht
    have h₁' := primeAt_strictMono.lt_iff_lt.mp (heq ▸ h₁)
    have h₂' := primeAt_strictMono.lt_iff_lt.mp (heq ▸ h₂)
    omega

  let countAt (x : ℝ) : ℕ := (Nat.primesLE ⌊x⌋₊).card

  let primesBetween (a b : ℝ) : Finset ℕ := by
    classical
    exact (Nat.primesLE ⌊b⌋₊).filter fun p : ℕ => a < (p : ℝ)

  have mem_primesBetween {a b : ℝ} {p : ℕ} (hb : 0 ≤ b) :
      p ∈ primesBetween a b ↔ p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ b := by
    simp only [primesBetween, Finset.mem_filter, Nat.mem_primesLE, Nat.le_floor_iff hb]
    tauto

  have countAt_add_card {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
      countAt a + (primesBetween a b).card = countAt b := by
    classical
    have hfilter : (Nat.primesLE ⌊b⌋₊).filter (fun p : ℕ => ¬ a < (p : ℝ)) =
        Nat.primesLE ⌊a⌋₊ := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primesLE, Nat.le_floor_iff ha,
        Nat.le_floor_iff (ha.trans hab), not_lt]
      constructor
      · exact fun h => ⟨h.2, h.1.2⟩
      · exact fun h => ⟨⟨h.1.trans hab, h.2⟩, h.1⟩
    unfold countAt primesBetween
    rw [← hfilter, add_comm]
    exact Finset.card_filter_add_card_filter_not _

  have intervalCount_add_countAt {k x : ℝ} (hk : 1 ≤ k) (hx : 0 ≤ x) :
      intervalCount k x + countAt (x / k) = countAt x := by
    have hk' : 0 < k := lt_of_lt_of_le zero_lt_one hk
    unfold intervalCount
    change (intervalPrimes k x).card + countAt (x / k) = countAt x
    have hfin : intervalPrimes k x = primesBetween (x / k) x := by
      ext p
      rw [mem_intervalPrimes hx, mem_primesBetween hx]
    rw [hfin, add_comm]
    exact countAt_add_card (div_nonneg hx hk'.le) <|
      (div_le_iff₀ hk').2 (by simpa using mul_le_mul_of_nonneg_left hk hx)

  let scaledGapPrimes (k : ℝ) (i : ℕ) : Finset ℕ :=
    primesBetween (k * primeAt i) (k * primeAt (i + 1))

  have scaled_step {k : ℝ} (hk : 1 ≤ k) (i : ℕ) :
      intervalCount k (k * primeAt (i + 1)) + 1 =
        intervalCount k (k * primeAt i) + (scaledGapPrimes k i).card := by
    have hk' : 0 < k := lt_of_lt_of_le zero_lt_one hk
    have h₁ : 0 ≤ k * (primeAt i : ℝ) := by positivity
    have h₂ : 0 ≤ k * (primeAt (i + 1) : ℝ) := by positivity
    have hlt : primeAt i < primeAt (i + 1) := primeAt_strictMono (Nat.lt_succ_self _)
    have hlt' : (primeAt i : ℝ) < primeAt (i + 1) := by exact_mod_cast hlt
    have hu := countAt_add_card h₁ (mul_le_mul_of_nonneg_left hlt'.le hk'.le)
    change countAt (k * primeAt i) + (scaledGapPrimes k i).card =
      countAt (k * primeAt (i + 1)) at hu
    have hl := countAt_add_card (Nat.cast_nonneg (primeAt i)) hlt'.le
    have hsingle : primesBetween (primeAt i : ℝ) (primeAt (i + 1) : ℝ) =
        {primeAt (i + 1)} := by
      ext t
      rw [mem_primesBetween (Nat.cast_nonneg _), Finset.mem_singleton]
      constructor
      · rintro ⟨ht, ht₁, ht₂⟩
        have ht₁' : primeAt i < t := by exact_mod_cast ht₁
        have ht₂' : t ≤ primeAt (i + 1) := by exact_mod_cast ht₂
        exact ht₂'.eq_of_not_lt fun h => not_prime_between ht₁' h ht
      · rintro rfl
        exact ⟨primeAt_prime _, hlt', le_rfl⟩
    rw [hsingle, Finset.card_singleton] at hl
    have hs₁ := intervalCount_add_countAt hk h₁
    have hs₂ := intervalCount_add_countAt hk h₂
    rw [mul_div_cancel_left₀ _ hk'.ne'] at hs₁ hs₂
    omega

  have exists_witness_of_drop_after_crowded_gap {k : ℝ} (hk : 1 ≤ k) {i : ℕ}
      (hi : 1 ≤ i) (hc : 2 ≤ (scaledGapPrimes k i).card)
      (hboundary : ∀ t : ℕ, t.Prime → (t : ℝ) ≠ k * primeAt (i + 1))
      {z : ℝ} (hz : k * (primeAt (i + 1) : ℝ) ≤ z)
      (hdrop : intervalCount k z < intervalCount k (k * primeAt (i + 1))) :
      ∃ p : ℕ, p.Prime ∧ HasIntervalProperty k p ∧ ¬ Ramanujan k p := by
    let s := scaledGapPrimes k i
    have hs : s.Nonempty := Finset.card_pos.mp (by change 0 < (scaledGapPrimes k i).card; omega)
    let q := s.max' hs
    have hq : q ∈ s := s.max'_mem hs
    have hse : (s.erase q).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hq]
      change 0 < (scaledGapPrimes k i).card - 1
      omega
    let p := (s.erase q).max' hse
    have hpe : p ∈ s.erase q := (s.erase q).max'_mem hse
    have hp := Finset.mem_of_mem_erase hpe
    have hpq : p < q := s.lt_max'_of_mem_erase_max' hs hpe
    have hk' : 0 < k := lt_of_lt_of_le zero_lt_one hk
    have hz₀ : 0 ≤ k * (primeAt (i + 1) : ℝ) := by positivity
    have hpm := (mem_primesBetween hz₀).mp hp
    have hqm := (mem_primesBetween hz₀).mp hq
    have hqz : (q : ℝ) < k * primeAt (i + 1) :=
      lt_of_le_of_ne hqm.2.2 (hboundary q hqm.1)
    have hpz : (p : ℝ) < k * primeAt (i + 1) := by exact_mod_cast hpm.2.2.lt_of_ne (hboundary p hpm.1)
    have hl₃ : 3 ≤ primeAt i := by
      have := Nat.add_two_le_nth_prime i
      unfold primeAt
      omega
    have hlo : primeAt i < primeAt (i + 1) := primeAt_strictMono (Nat.lt_succ_self i)
    have hpdiv : (primeAt i : ℝ) < (p : ℝ) / k := by
      exact (lt_div_iff₀ hk').2 (by simpa [mul_comm] using hpm.2.1)
    refine ⟨p, hpm.1, ⟨primeAt i, primeAt (i + 1), q, hl₃, primeAt_prime _, primeAt_prime _,
      hlo, fun _ => not_prime_between, hpdiv, hpq, hqm.1, hqz⟩, ?_⟩
    apply not_ramanujan_of_later_count_le hpm.1.pos (hpz.le.trans hz)
    intro x hx hxp
    have hx₀ : 0 ≤ x := (Nat.cast_nonneg _).trans hx
    have hxc : countAt x + (primesBetween x (k * primeAt (i + 1))).card =
        countAt (k * primeAt (i + 1)) := countAt_add_card hx₀ (hxp.trans hpz).le
    have hsmall : (primesBetween x (k * primeAt (i + 1))).card ≤ 2 := by
      have hsub : primesBetween x (k * primeAt (i + 1)) ⊆ {p, q} := by
        intro t ht
        rw [mem_primesBetween hz₀] at ht
        have htprev : ((p - 1 : ℕ) : ℝ) < (t : ℝ) := hx.trans_lt ht.2.1
        have htprev' : p - 1 < t := by exact_mod_cast htprev
        have hpt : p ≤ t := by omega
        have hpt' : (p : ℝ) ≤ t := by exact_mod_cast hpt
        have hts : t ∈ s := (mem_primesBetween hz₀).mpr ⟨ht.1, hpm.2.1.trans_le hpt', ht.2.2⟩
        by_cases htq : t = q
        · simp [htq]
        have hte : t ∈ s.erase q := Finset.mem_erase.mpr ⟨htq, hts⟩
        have htp : t ≤ p := (s.erase q).le_max' t hte
        simp [hpt.antisymm htp |>.symm]
      exact (Finset.card_le_card hsub).trans (by simp [hpq.ne])
    have hxdiv : x / k < (primeAt (i + 1) : ℝ) := (div_lt_iff₀ hk').2
      (by simpa [mul_comm] using hxp.trans hpz)
    have hbelow := countAt_add_card (div_nonneg hx₀ hk'.le) hxdiv.le
    have hnonempty : (primesBetween (x / k) (primeAt (i + 1) : ℝ)).Nonempty := by
      refine ⟨primeAt (i + 1), (mem_primesBetween (Nat.cast_nonneg _)).2 ?_⟩
      exact ⟨primeAt_prime _, hxdiv, le_rfl⟩
    have hpos := Finset.card_pos.mpr hnonempty
    have hxcount := intervalCount_add_countAt hk hx₀
    have hright := intervalCount_add_countAt hk hz₀
    rw [mul_div_cancel_left₀ _ hk'.ne'] at hright
    omega

  have exists_witness_of_crowded_and_empty {k : ℝ} (hk : 1 ≤ k) {a b : ℕ}
      (ha : 1 ≤ a) (hab : a ≤ b)
      (hcrowd : 2 ≤ (scaledGapPrimes k a).card)
      (hempty : scaledGapPrimes k b = ∅)
      (hboundary : ∀ i ≥ a, ∀ t : ℕ, t.Prime → (t : ℝ) ≠ k * primeAt (i + 1)) :
      ∃ p : ℕ, p.Prime ∧ HasIntervalProperty k p ∧ ¬ Ramanujan k p := by
    classical
    let P (i : ℕ) : Prop := 2 ≤ (scaledGapPrimes k i).card
    let i := Nat.findGreatest P b
    have hai : a ≤ i := Nat.le_findGreatest hab hcrowd
    have hc : P i := Nat.findGreatest_spec hab hcrowd
    have hib : i ≤ b := Nat.findGreatest_le _
    have hib' : i < b := by
      apply lt_of_le_of_ne hib
      intro heq
      have hc' : P b := heq ▸ hc
      simp [P, hempty] at hc'
    have hmono : ∀ j, i + 1 ≤ j → j ≤ b →
        intervalCount k (k * primeAt j) ≤ intervalCount k (k * primeAt (i + 1)) := by
      intro j
      induction j with
      | zero => omega
      | succ j ih =>
        intro hj hbj
        by_cases hji : j + 1 = i + 1
        · rw [hji]
        have hij : i + 1 ≤ j := by omega
        have hno : ¬ P j := Nat.findGreatest_is_greatest (by omega : i < j) (by omega : j ≤ b)
        have hstep := scaled_step hk j
        have hbefore := ih hij (by omega)
        change ¬ 2 ≤ (scaledGapPrimes k j).card at hno
        omega
    have hdrop := scaled_step hk b
    rw [hempty, Finset.card_empty, add_zero] at hdrop
    have hcount : intervalCount k (k * primeAt (b + 1)) <
        intervalCount k (k * primeAt (i + 1)) := by
      have hbefore := hmono b (by omega) le_rfl
      omega
    apply exists_witness_of_drop_after_crowded_gap hk (ha.trans hai) hc (hboundary i hai) _ hcount
    have hindex : (primeAt (i + 1) : ℝ) ≤ primeAt (b + 1) := by
      exact_mod_cast primeAt_strictMono.monotone (Nat.succ_le_succ hib)
    exact mul_le_mul_of_nonneg_left hindex (zero_le_one.trans hk)

  have intervalCount_unbounded {k : ℝ} (hk : 2 ≤ k) (C : ℕ) :
      ∃ x : ℝ, 0 ≤ x ∧ C < intervalCount k x := by
    classical
    by_contra! hbound
    let f (t : ℕ) := (1 : ℝ) / t
    let S (n : ℕ) := ∑ t ∈ Nat.primesLE (2 ^ n), f t
    let g (n : ℕ) := (1 / 2 : ℝ) ^ n
    have hS : ∀ n : ℕ, S n ≤ C * (2 - 2 * g n) := by
      intro n
      induction n with
      | zero => simp [S, g]
      | succ n ih =>
        let a : ℝ := (2 : ℝ) ^ n
        let b : ℝ := (2 : ℝ) ^ (n + 1)
        have ha : 0 ≤ a := by positivity
        have hb : 0 ≤ b := by positivity
        have hbdiv : b / k ≤ a := by
          have hbk : b = a * 2 := by simp [a, b, pow_succ]
          have hk' : 0 < k := by linarith
          exact (div_le_iff₀ hk').2 (hbk ▸ mul_le_mul_of_nonneg_left hk ha)
        have hcard : (primesBetween a b).card ≤ C := by
          have hsub : primesBetween a b ⊆ intervalPrimes k b := by
            intro t ht
            rw [mem_primesBetween hb] at ht
            exact (mem_intervalPrimes hb).2 ⟨ht.1, hbdiv.trans_lt ht.2.1, ht.2.2⟩
          exact (Finset.card_le_card hsub).trans (hbound _ hb)
        have hsum : (∑ t ∈ primesBetween a b, f t) ≤ C * g n := by
          calc
            _ ≤ ∑ _t ∈ primesBetween a b, g n := by
              apply Finset.sum_le_sum
              intro t ht
              have ht' := ((mem_primesBetween hb).mp ht).2.1
              have ha' : 0 < a := by positivity
              have hg : g n = 1 / a := by simp [g, a]
              rw [hg]
              exact one_div_le_one_div_of_le ha' ht'.le
            _ = ((primesBetween a b).card : ℝ) * g n := by simp
            _ ≤ C * g n := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        have hdiff : Nat.primesLE (2 ^ (n + 1)) \ Nat.primesLE (2 ^ n) =
            primesBetween a b := by
          ext t
          rw [Finset.mem_sdiff, mem_primesBetween hb, Nat.mem_primesLE, Nat.mem_primesLE]
          have hta : (t : ℝ) ≤ a ↔ t ≤ 2 ^ n := by
            dsimp [a]
            norm_cast
          have htb : (t : ℝ) ≤ b ↔ t ≤ 2 ^ (n + 1) := by
            dsimp [b]
            norm_cast
          rw [← not_le, hta, htb]
          tauto
        have hsplit := Finset.sum_sdiff (f := f)
          (Nat.primesLE_mono (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (Nat.le_succ n)))
        rw [hdiff] at hsplit
        change (∑ t ∈ primesBetween a b, f t) + S n = S (n + 1) at hsplit
        have hg : g (n + 1) = g n * (1 / 2 : ℝ) := pow_succ _ _
        rw [hg]
        linarith
    apply not_summable_one_div_on_primes
    refine summable_of_sum_range_le (c := (C : ℝ) * 2)
      (fun t => Set.indicator_nonneg (fun _ _ => by positivity) _) ?_
    intro n
    have hne : n ≤ (2 : ℕ) ^ n + 1 := by have := n.lt_two_pow_self; omega
    have hset : Finset.range n ⊆ Finset.range (2 ^ n + 1) :=
      Finset.range_mono hne
    have hg : 0 ≤ (C : ℝ) * g n := by positivity
    calc
      _ ≤ ∑ t ∈ Finset.range (2 ^ n + 1), Set.indicator {p | Nat.Prime p} f t :=
        Finset.sum_le_sum_of_subset_of_nonneg hset
          (fun _ _ _ => Set.indicator_nonneg (fun _ _ => by positivity) _)
      _ = S n := by
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]
        rw [← Finset.sum_filter]
        rfl
      _ ≤ _ := by
        have := hS n
        linarith

  have crowded_gap_arbitrarily_late {k : ℝ} (hk : 2 ≤ k) (A : ℕ) :
      ∃ i ≥ A, 2 ≤ (scaledGapPrimes k i).card := by
    by_contra! hbounded
    have hk₁ : 1 ≤ k := by linarith
    have hk' : 0 < k := by linarith
    let B (i : ℕ) := k * (primeAt i : ℝ)
    let C := countAt (B A) + 1
    have hB (i : ℕ) : 0 ≤ B i := by dsimp [B]; positivity
    have hCx (i : ℕ) : intervalCount k (B i) ≤ countAt (B i) := by
      have := intervalCount_add_countAt hk₁ (hB i)
      omega
    have hbound : ∀ t : ℕ, intervalCount k (B (A + t)) ≤ intervalCount k (B A) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have hh := hbounded (A + t) (Nat.le_add_right A t)
        have hs := scaled_step hk₁ (A + t)
        change intervalCount k (B (A + t + 1)) + 1 =
          intervalCount k (B (A + t)) + (scaledGapPrimes k (A + t)).card at hs
        simpa only [Nat.add_succ] using (show
          intervalCount k (B (A + t + 1)) ≤ intervalCount k (B A) by omega)
    obtain ⟨x, hx, hCx'⟩ := intervalCount_unbounded hk C
    have hex : ∃ t : ℕ, x ≤ B (A + t) := by
      refine ⟨⌊x⌋₊ + 1, ?_⟩
      have hbig : ⌊x⌋₊ + 1 ≤ primeAt (A + (⌊x⌋₊ + 1)) := by
        have := Nat.add_two_le_nth_prime (A + (⌊x⌋₊ + 1))
        unfold primeAt
        omega
      have hcast : (↑⌊x⌋₊ + 1 : ℝ) ≤ primeAt (A + (⌊x⌋₊ + 1)) := by exact_mod_cast hbig
      have hmul : (primeAt (A + (⌊x⌋₊ + 1)) : ℝ) ≤ B (A + (⌊x⌋₊ + 1)) := by
        dsimp [B]
        simpa using mul_le_mul_of_nonneg_right hk₁ (Nat.cast_nonneg (primeAt (A + (⌊x⌋₊ + 1))))
      exact (Nat.lt_floor_add_one x).le.trans (hcast.trans hmul)
    let t := Nat.find hex
    have ht : x ≤ B (A + t) := Nat.find_spec hex
    cases htzero : t with
    | zero =>
      rw [htzero, Nat.add_zero] at ht
      have hπ := countAt_add_card hx ht
      have hi := intervalCount_add_countAt hk₁ hx
      dsimp [C] at hCx'
      omega
    | succ j =>
      let i := A + j
      have hxi : B i < x := by
        exact lt_of_not_ge (Nat.find_min hex (show j < t by omega))
      have hxs : x ≤ B (i + 1) := by simpa only [htzero, i, Nat.add_assoc] using ht
      have hlow : (primeAt i : ℝ) ≤ x / k := by
        exact (le_div_iff₀ hk').2 (by simpa [B, mul_comm k] using hxi.le)
      have hupp : x / k ≤ (primeAt (i + 1) : ℝ) := by
        exact (div_le_iff₀ hk').2 (by simpa [B, mul_comm k] using hxs)
      have hcard : (primesBetween (x / k) (primeAt (i + 1) : ℝ)).card ≤ 1 := by
        have hsub : primesBetween (x / k) (primeAt (i + 1) : ℝ) ⊆ {primeAt (i + 1)} := by
          intro p hp
          rw [mem_primesBetween (Nat.cast_nonneg _)] at hp
          have ha : primeAt i < p := by exact_mod_cast hlow.trans_lt hp.2.1
          have hb : p ≤ primeAt (i + 1) := by exact_mod_cast hp.2.2
          exact Finset.mem_singleton.mpr (hb.eq_of_not_lt fun h => not_prime_between ha h hp.1)
        simpa using Finset.card_le_card hsub
      have hcl := countAt_add_card (div_nonneg hx hk'.le) hupp
      have hcu := countAt_add_card hx hxs
      have hIx := intervalCount_add_countAt hk₁ hx
      have hI := intervalCount_add_countAt hk₁ (hB (i + 1))
      have hdiv : B (i + 1) / k = primeAt (i + 1) := by
        dsimp [B]
        field_simp
      rw [hdiv] at hI
      have hbc : intervalCount k (B (i + 1)) ≤ intervalCount k (B A) := by
        simpa [i, Nat.add_assoc] using hbound (j + 1)
      have hbase := hCx A
      dsimp [C] at hCx'
      omega

  have eventually_no_prime_scaled_endpoint {k : ℝ} (hk : 2 ≤ k) :
      ∃ A : ℕ, ∀ i ≥ A, ∀ t : ℕ, t.Prime → (t : ℝ) ≠ k * primeAt i := by
    by_cases hex : ∃ i t : ℕ, t.Prime ∧ (t : ℝ) = k * primeAt i
    · obtain ⟨j, q, hq, hj⟩ := hex
      refine ⟨j + 1, ?_⟩
      intro i hi t ht hti
      have hmul : q * primeAt i = t * primeAt j := by
        exact_mod_cast (show (q : ℝ) * primeAt i = (t : ℝ) * primeAt j by rw [hj, hti]; ring)
      have hdvd : primeAt j ∣ q * primeAt i :=
        hmul ▸ dvd_mul_left (primeAt j) t
      have hneq : primeAt j ≠ q := by
        have hpos : (0 : ℝ) < primeAt j := by exact_mod_cast (primeAt_prime j).pos
        have hlt : (primeAt j : ℝ) < q := by
          rw [hj]
          linarith [mul_le_mul_of_nonneg_right hk hpos.le]
        exact_mod_cast hlt.ne
      have hdiv : primeAt j ∣ primeAt i :=
        ((primeAt_prime j).dvd_mul.mp hdvd).resolve_left fun h =>
          hneq ((Nat.dvd_prime_two_le hq (primeAt_prime j).two_le).mp h)
      have heq : primeAt j = primeAt i :=
        (Nat.dvd_prime_two_le (primeAt_prime i) (primeAt_prime j).two_le).mp hdiv
      have := primeAt_strictMono.injective heq
      omega
    · exact ⟨0, fun i _ t ht heq => hex ⟨i, t, ht, heq⟩⟩
  obtain ⟨A, hA⟩ := eventually_no_prime_scaled_endpoint hk
  obtain ⟨a, ha, hca⟩ := crowded_gap_arbitrarily_late hk (max 1 A)
  obtain ⟨u, v, hu₀, hu, hv, huv, he⟩ := hempty (primeAt a)
  let b := u.primeCounting'
  have hbu : primeAt b = u := Nat.nth_count hu
  have hbv : primeAt v.primeCounting' = v := Nat.nth_count hv
  have hab : a ≤ b := primeAt_strictMono.le_iff_le.mp (hbu.symm ▸ hu₀)
  have hbv' : b < v.primeCounting' := primeAt_strictMono.lt_iff_lt.mp (by rwa [hbu, hbv])
  have hsucc : (primeAt (b + 1) : ℝ) ≤ v := by
    have : primeAt (b + 1) ≤ v := (primeAt_strictMono.monotone hbv').trans hbv.le
    exact_mod_cast this
  have hk₁ : 1 ≤ k := by linarith
  have hk₀ : 0 ≤ k := by linarith
  apply exists_witness_of_crowded_and_empty hk₁ ((le_max_left _ _).trans ha) hab hca
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    have ht' := (mem_primesBetween (by positivity)).mp ht
    rw [hbu] at ht'
    exact he t ht'.1 ht'.2.1 (ht'.2.2.trans (mul_le_mul_of_nonneg_left hsucc hk₀))
  · intro i hi t ht
    exact hA (i + 1) ((le_max_right _ _).trans (ha.trans (hi.trans (Nat.le_succ _)))) t ht

end OMA.A164952

namespace OMA.R_oeis_a164952_R1

-- For a rational scaling factor, this asks for an empty scaled interval
-- between two arbitrarily late primes. The rational CRT construction may be
-- combined with bounded prime gaps in admissible affine tuples.
def H1 : Prop :=
  ∀ q : ℚ, 2 ≤ (q : ℝ) → ∀ N : ℕ, ∃ u v : ℕ, N ≤ u ∧ u.Prime ∧ v.Prime ∧ u < v ∧
    ∀ t : ℕ, t.Prime → (q : ℝ) * u < (t : ℝ) → (t : ℝ) ≤ (q : ℝ) * v → False

-- For an irrational scaling factor, the analogous construction requires
-- controlling prime counts with an additional irrational-rotation condition.
def H2 : Prop :=
  ∀ k : ℝ, Irrational k → 2 ≤ k → ∀ N : ℕ, ∃ u v : ℕ,
    N ≤ u ∧ u.Prime ∧ v.Prime ∧ u < v ∧
    ∀ t : ℕ, t.Prime → k * u < (t : ℝ) → (t : ℝ) ≤ k * v → False

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a164952.main := by
  intro rationalGap irrationalGap k hk
  apply OMA.A164952.witness_of_arbitrarily_late_empty_scaled_intervals hk
  by_cases h : Irrational k
  · exact irrationalGap k h hk
  · obtain ⟨q, rfl⟩ := exists_rat_of_not_irrational h
    exact rationalGap q hk

end OMA.R_oeis_a164952_R1
