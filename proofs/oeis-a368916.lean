import OMAStatements.S_oeis_a368916

open Filter Finset
open scoped BigOperators Topology

namespace OMA.S_oeis_a368916

lemma pinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime

lemma p_prime (i : ℕ) : (primeAt i).Prime := Nat.prime_nth_prime i
lemma p_ge (i : ℕ) : i + 2 ≤ primeAt i := Nat.add_two_le_nth_prime i
lemma p_strictMono : StrictMono primeAt := Nat.nth_strictMono pinf
lemma p_inj : Function.Injective primeAt := p_strictMono.injective
lemma p_pos (i : ℕ) : 0 < primeAt i := (p_prime i).pos
lemma p_not_dvd {i j : ℕ} (h : i ≠ j) : ¬ primeAt i ∣ primeAt j := by
  intro hd
  exact h (p_inj ((Nat.prime_dvd_prime_iff_eq (p_prime i) (p_prime j)).1 hd))

lemma P_succ (k : ℕ) : primorial (k+1) = primorial k * primeAt k := prod_range_succ _ _
lemma P_pos (k : ℕ) : 0 < primorial k := prod_pos (fun i _ => p_pos i)
lemma P_ge (k : ℕ) : 2 ^ k ≤ primorial k := by
  induction k with
  | zero => simp [primorial]
  | succ k ih =>
    rw [P_succ, pow_succ]
    exact Nat.mul_le_mul ih (by have := p_ge k; omega)
lemma lt_P (k : ℕ) : k < primorial k := lt_of_lt_of_le (Nat.lt_two_pow_self) (P_ge k)

noncomputable def C (k M : ℕ) : ℕ := ∏ i ∈ Ico k M, primeAt i

lemma P_mul {k M : ℕ} (h : k ≤ M) : primorial k * C k M = primorial M :=
  prod_range_mul_prod_Ico _ h
lemma P_mono {k M : ℕ} (h : k ≤ M) : primorial k ≤ primorial M := by
  rw [← P_mul h]; exact Nat.le_mul_of_pos_right _ (prod_pos (fun i _ => p_pos i))
lemma P_dvd {k M : ℕ} (h : k ≤ M) : primorial k ∣ primorial M := ⟨_, (P_mul h).symm⟩
lemma dvd_P {i M : ℕ} (h : i < M) : primeAt i ∣ primorial M :=
  dvd_prod_of_mem _ (mem_range.2 h)
lemma not_dvd_C {j k M : ℕ} (h : j < k) : ¬ primeAt j ∣ C k M := by
  intro hd
  obtain ⟨i, hi, hd⟩ := ((p_prime j).prime.dvd_finsetProd_iff _).1 hd
  rw [mem_Ico] at hi
  exact p_not_dvd (by omega) hd
lemma C_pos (k M : ℕ) : 0 < C k M := prod_pos (fun i _ => p_pos i)

lemma P_div {i M : ℕ} (h : i < M) :
    primorial M / primeAt i = ∏ x ∈ (range M).erase i, primeAt x := by
  rw [primorial, ← mul_prod_erase _ _ (mem_range.2 h), Nat.mul_div_cancel_left _ (p_pos i)]
lemma P_div_mul {i M : ℕ} (h : i < M) : primorial M / primeAt i * primeAt i = primorial M :=
  Nat.div_mul_cancel (dvd_P h)
lemma dvd_P_div {i j M : ℕ} (hi : i < M) (hj : j < M) (hij : i ≠ j) :
    primeAt j ∣ primorial M / primeAt i := by
  rw [P_div hi]; exact dvd_prod_of_mem _ (mem_erase.2 ⟨fun e => hij e.symm, mem_range.2 hj⟩)
lemma not_dvd_P_div {i M : ℕ} (hi : i < M) : ¬ primeAt i ∣ primorial M / primeAt i := by
  rw [P_div hi]
  intro hd
  obtain ⟨x, hx, hd⟩ := ((p_prime i).prime.dvd_finsetProd_iff _).1 hd
  exact p_not_dvd (Ne.symm (mem_erase.1 hx).1) hd

/-! digits -/
noncomputable def dg (i n : ℕ) : ℕ := (n / primorial i) % primeAt i

lemma dg_lt (i n : ℕ) : dg i n < primeAt i := Nat.mod_lt _ (p_pos i)
lemma dg_eq_zero {i n : ℕ} (h : n < primorial i) : dg i n = 0 := by
  simp [dg, Nat.div_eq_of_lt h]

lemma P_split {i k : ℕ} (hi : i < k) :
    primorial k = primorial i * (primeAt i * C (i+1) k) := by
  rw [← P_mul (show i + 1 ≤ k by omega), P_succ]; ring

lemma dg_low {i k a r : ℕ} (hi : i < k) :
    dg i (a * primorial k + r) = dg i r := by
  unfold dg
  rw [P_split hi, show a * (primorial i * (primeAt i * C (i + 1) k)) + r
      = r + primorial i * (primeAt i * (a * C (i+1) k)) by ring,
    Nat.add_mul_div_left _ _ (P_pos i), Nat.add_mul_mod_self_left]

lemma dg_mul_low {i k a : ℕ} (hi : i < k) : dg i (a * primorial k) = 0 := by
  have := dg_low (a := a) (r := 0) hi
  simpa [dg] using this

lemma dg_high {i k a r : ℕ} (hi : k ≤ i) (hr : r < primorial k) :
    dg i (a * primorial k + r) = dg i (a * primorial k) := by
  unfold dg
  rw [← P_mul hi, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
    show a * primorial k + r = r + primorial k * a by ring, Nat.add_mul_div_left _ _ (P_pos k),
    Nat.div_eq_of_lt hr, Nat.mul_div_cancel _ (P_pos k)]
  simp

lemma mod_P_eq (n k : ℕ) : n % primorial k = ∑ i ∈ range k, dg i n * primorial i := by
  induction k with
  | zero => simp [primorial, Nat.mod_one]
  | succ k ih =>
    rw [P_succ, Nat.mod_mul, ih, sum_range_succ, dg]; ring


/-! The quantity A -/
noncomputable def A (M n : ℕ) : ℕ := ∑ i ∈ range M, dg i n * (primorial M / primeAt i)

lemma sum_mod_p {M i : ℕ} (hi : i < M) (e : ℕ → ℕ) :
    (∑ l ∈ range M, e l * (primorial M / primeAt l)) % primeAt i
      = (e i * (primorial M / primeAt i)) % primeAt i := by
  rw [← add_sum_erase _ _ (mem_range.2 hi)]
  obtain ⟨c, hc⟩ : primeAt i ∣ ∑ l ∈ (range M).erase i, e l * (primorial M / primeAt l) := by
    apply dvd_sum; intro l hl
    rw [mem_erase, mem_range] at hl
    exact Dvd.dvd.mul_left (dvd_P_div hl.2 hi hl.1) _
  rw [hc, Nat.add_mul_mod_self_left]

lemma A_inj {T t1 t2 : ℕ} (h1 : t1 < primorial T) (h2 : t2 < primorial T)
    (h : A T t1 ≡ A T t2 [MOD primorial T]) : t1 = t2 := by
  have hd : ∀ i < T, dg i t1 = dg i t2 := by
    intro i hi
    have hm : A T t1 ≡ A T t2 [MOD primeAt i] := Nat.ModEq.of_dvd (dvd_P hi) h
    unfold Nat.ModEq A at hm
    rw [sum_mod_p hi, sum_mod_p hi] at hm
    have hc : Nat.Coprime (primeAt i) (primorial T / primeAt i) :=
      (Nat.Prime.coprime_iff_not_dvd (p_prime i)).2 (not_dvd_P_div hi)
    have := Nat.ModEq.cancel_right_of_coprime hc hm
    exact Nat.ModEq.eq_of_lt_of_lt this (dg_lt _ _) (dg_lt _ _)
  rw [← Nat.mod_eq_of_lt h1, ← Nat.mod_eq_of_lt h2, mod_P_eq, mod_P_eq]
  exact sum_congr rfl (fun i hi => by rw [hd i (mem_range.1 hi)])

lemma A_lt {k : ℕ} (hk : 0 < k) (r : ℕ) : A k r < k * primorial k := by
  unfold A
  calc ∑ i ∈ range k, dg i r * (primorial k / primeAt i) < ∑ i ∈ range k, primorial k := by
        apply sum_lt_sum_of_nonempty ⟨0, mem_range.2 hk⟩
        intro i hi
        have hi' := mem_range.1 hi
        calc dg i r * (primorial k / primeAt i) < primeAt i * (primorial k / primeAt i) :=
              Nat.mul_lt_mul_of_pos_right (dg_lt i r)
                (Nat.div_pos (Nat.le_of_dvd (P_pos k) (dvd_P hi')) (p_pos i))
          _ = primorial k := by rw [mul_comm, P_div_mul hi']
    _ = k * primorial k := by simp

lemma A_split {k M a r : ℕ} (hkM : k ≤ M) (hr : r < primorial k) :
    A M (a * primorial k + r) = C k M * A k r + A M (a * primorial k) := by
  unfold A
  rw [← sum_range_add_sum_Ico _ hkM, ← sum_range_add_sum_Ico _ hkM, mul_sum]
  have e1 : ∑ i ∈ range k, dg i (a * primorial k) * (primorial M / primeAt i) = 0 :=
    sum_eq_zero (fun i hi => by rw [dg_mul_low (mem_range.1 hi), zero_mul])
  have e2 : ∑ i ∈ Ico k M, dg i (a * primorial k + r) * (primorial M / primeAt i) =
      ∑ i ∈ Ico k M, dg i (a * primorial k) * (primorial M / primeAt i) :=
    sum_congr rfl (fun i hi => by rw [dg_high (mem_Ico.1 hi).1 hr])
  have e3 : ∑ i ∈ range k, dg i (a * primorial k + r) * (primorial M / primeAt i) =
      ∑ i ∈ range k, C k M * (dg i r * (primorial k / primeAt i)) := by
    apply sum_congr rfl; intro i hi
    have hi' := mem_range.1 hi
    rw [dg_low hi', ← P_mul hkM, mul_comm (primorial k), Nat.mul_div_assoc _ (dvd_P hi')]
    ring
  rw [e1, e2, e3]; ring

lemma P_dvd_A {k M a : ℕ} (hkM : k ≤ M) : primorial k ∣ A M (a * primorial k) := by
  unfold A
  apply dvd_sum; intro i hi
  rcases lt_or_ge i k with h | h
  · rw [dg_mul_low h]; simp
  · apply Dvd.dvd.mul_left
    rw [← P_mul hkM, Nat.mul_div_assoc _ (show primeAt i ∣ C k M from
      dvd_prod_of_mem _ (mem_Ico.2 ⟨h, mem_range.1 hi⟩))]
    exact dvd_mul_right _ _

lemma A_top {Q d : ℕ} (hd : d < primeAt Q) : A (Q+1) (d * primorial Q) = d * primorial Q := by
  unfold A
  rw [sum_range_succ, sum_eq_zero (fun i hi => by rw [dg_mul_low (mem_range.1 hi), zero_mul]),
    zero_add]
  have : dg Q (d * primorial Q) = d := by
    unfold dg; rw [Nat.mul_div_cancel _ (P_pos Q), Nat.mod_eq_of_lt hd]
  rw [this, P_succ, Nat.mul_div_cancel _ (p_pos Q)]

/-! primeBaseExp and its derivative -/
lemma x_eq_aux {n M1 M2 : ℕ} (h : M1 ≤ M2) (hn : n < primorial M1) :
    ∏ i ∈ range M1, primeAt i ^ dg i n = ∏ i ∈ range M2, primeAt i ^ dg i n := by
  apply prod_subset (range_subset_range.2 h)
  intro i _ hi1
  rw [dg_eq_zero (lt_of_lt_of_le hn (P_mono (by simp at hi1; omega))), pow_zero]

lemma x_eq {n M : ℕ} (hn : n < primorial M) :
    primeBaseExp n = ∏ i ∈ range M, primeAt i ^ dg i n := by
  have h1 : n < primorial (n.log2 + 1) := by
    refine lt_of_lt_of_le ?_ (P_ge _)
    rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by norm_num) n
  show ∏ i ∈ range (n.log2 + 1), primeAt i ^ dg i n = _
  rw [x_eq_aux (le_max_left (n.log2+1) M) h1, ← x_eq_aux (le_max_right (n.log2+1) M) hn]

lemma fact_X (M : ℕ) (e : ℕ → ℕ) (q : ℕ) :
    (∏ i ∈ range M, primeAt i ^ e i).factorization q
      = ∑ i ∈ range M, if primeAt i = q then e i else 0 := by
  rw [Nat.factorization_prod_apply (fun i _ => pow_ne_zero _ (p_pos i).ne')]
  apply sum_congr rfl; intro i _
  rw [Nat.factorization_pow, Finsupp.smul_apply, (p_prime i).factorization, Finsupp.single_apply]
  split_ifs <;> simp

lemma fact_X_p {M j : ℕ} (hj : j < M) (e : ℕ → ℕ) :
    (∏ i ∈ range M, primeAt i ^ e i).factorization (primeAt j) = e j := by
  rw [fact_X]; simp_rw [p_inj.eq_iff]; simp [hj]

lemma deriv_X (M : ℕ) (e : ℕ → ℕ) :
    arithmeticDerivative (∏ i ∈ range M, primeAt i ^ e i)
      = ∑ i ∈ range M, e i * ((∏ i ∈ range M, primeAt i ^ e i) / primeAt i) := by
  unfold arithmeticDerivative
  have hsub : (∏ i ∈ range M, primeAt i ^ e i).factorization.support ⊆
      (range M).image primeAt := by
    intro q hq
    rw [Finsupp.mem_support_iff, fact_X] at hq
    obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero hq
    rw [mem_image]; refine ⟨i, hi, ?_⟩
    by_contra h; simp [h] at hne
  rw [sum_subset hsub (fun q _ hq => by rw [Finsupp.notMem_support_iff.1 hq, zero_mul]),
    sum_image (fun a _ b _ h => p_inj h)]
  apply sum_congr rfl; intro i hi
  rw [fact_X_p (mem_range.1 hi)]

lemma key_id (M : ℕ) (e : ℕ → ℕ) :
    primorial M * arithmeticDerivative (∏ i ∈ range M, primeAt i ^ e i)
      = (∏ i ∈ range M, primeAt i ^ e i) * ∑ i ∈ range M, e i * (primorial M / primeAt i) := by
  rw [deriv_X, mul_sum, mul_sum]
  apply sum_congr rfl; intro i hi
  rcases Nat.eq_zero_or_pos (e i) with h | h
  · simp [h]
  · have h1 : primeAt i ∣ ∏ i ∈ range M, primeAt i ^ e i :=
      dvd_trans (dvd_pow_self _ h.ne') (dvd_prod_of_mem _ hi)
    have h2 := dvd_P (mem_range.1 hi)
    set X := ∏ i ∈ range M, primeAt i ^ e i
    calc primorial M * (e i * (X / primeAt i)) = e i * (primorial M * (X / primeAt i)) := by ring
      _ = e i * (primorial M * X / primeAt i) := by rw [Nat.mul_div_assoc _ h1]
      _ = e i * (X * (primorial M / primeAt i)) := by rw [mul_comm (primorial M) X, Nat.mul_div_assoc _ h2]
      _ = X * (e i * (primorial M / primeAt i)) := by ring

lemma badA {M j : ℕ} (hj : j < M) (e : ℕ → ℕ) (hej : e j < primeAt j) :
    primeAt j ^ primeAt j ∣ arithmeticDerivative (∏ i ∈ range M, primeAt i ^ e i) ↔
    primeAt j ^ (primeAt j + 1) ∣ ∑ i ∈ range M, e i * (primorial M / primeAt i) := by
  have hkey := key_id M e
  have hAmod := sum_mod_p hj e
  set p := primeAt j with hpdef
  set X := ∏ i ∈ range M, primeAt i ^ e i with hXdef
  set D := arithmeticDerivative X
  set Aa := ∑ i ∈ range M, e i * (primorial M / primeAt i)
  set R := primorial M / p
  have hp := p_prime j
  rw [← P_div_mul hj, mul_comm _ p] at hkey
  have hR : Nat.Coprime p R := (Nat.Prime.coprime_iff_not_dvd hp).2 (not_dvd_P_div hj)
  set Y := ∏ i ∈ (range M).erase j, primeAt i ^ e i
  have hXY : X = p ^ e j * Y := (mul_prod_erase _ _ (mem_range.2 hj)).symm
  have hY : Nat.Coprime p Y := by
    apply Nat.Coprime.prod_right; intro i hi
    exact Nat.Coprime.pow_right _
      ((Nat.Prime.coprime_iff_not_dvd hp).2 (p_not_dvd (Ne.symm (mem_erase.1 hi).1)))
  have hdvdA : p ∣ Aa → e j = 0 := by
    intro hd
    by_contra hne
    have h3 : p ∣ e j * R := by
      rw [Nat.dvd_iff_mod_eq_zero, ← hAmod]; exact Nat.dvd_iff_mod_eq_zero.1 hd
    have := Nat.Coprime.dvd_of_dvd_mul_right hR h3
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) this) (by omega)
  constructor
  · intro hD
    have h1 : p ^ (p+1) ∣ X * Aa := by
      rw [← hkey, pow_succ, mul_comm (p^p) p, mul_assoc]
      exact Nat.mul_dvd_mul_left p (Dvd.dvd.mul_left hD R)
    rcases Nat.eq_zero_or_pos (e j) with h0 | hpos
    · rw [hXY, h0, pow_zero, one_mul] at h1
      exact (Nat.Coprime.pow_left _ hY).dvd_of_dvd_mul_left h1
    · exfalso
      have hpA : ¬ p ∣ Aa := fun hd => by have := hdvdA hd; omega
      have hc : Nat.Coprime p (Y * Aa) :=
        Nat.Coprime.mul_right hY ((Nat.Prime.coprime_iff_not_dvd hp).2 hpA)
      rw [hXY, mul_assoc] at h1
      have h2 := (Nat.Coprime.pow_left (p+1) hc).dvd_of_dvd_mul_right h1
      rw [Nat.pow_dvd_pow_iff_le_right hp.one_lt] at h2
      omega
  · intro hA
    have hpA : p ∣ Aa := dvd_trans (dvd_pow_self p (by omega)) hA
    have h1 : p ^ (p+1) ∣ p * R * D := by rw [hkey]; exact Dvd.dvd.mul_left hA X
    rw [pow_succ, mul_comm (p^p) p, mul_assoc] at h1
    have h2 : p ^ p ∣ R * D := Nat.dvd_of_mul_dvd_mul_left hp.pos h1
    exact (Nat.Coprime.pow_left _ hR).dvd_of_dvd_mul_left h2

def Bad (j n : ℕ) : Prop := primeAt j ^ primeAt j ∣ arithmeticDerivative (primeBaseExp n)

lemma bad_iff {j M n : ℕ} (hj : j < M) (hn : n < primorial M) :
    Bad j n ↔ primeAt j ^ (primeAt j + 1) ∣ A M n := by
  unfold Bad; rw [x_eq hn]; exact badA hj (fun i => dg i n) (dg_lt j n)


/-! Tail estimate -/
open Classical in
lemma m_big (j : ℕ) : (j+1) * primorial (j+1) ≤ primeAt j ^ (primeAt j + 1) := by
  have h1 : primorial (j+1) ≤ primeAt j ^ (j+1) := by
    have := prod_le_pow_card (range (j+1)) primeAt (primeAt j)
      (fun i hi => p_strictMono.monotone (by simp at hi; omega))
    simpa [primorial] using this
  have hp := p_ge j
  calc (j+1) * primorial (j+1) ≤ primeAt j * primeAt j ^ (j+1) :=
        Nat.mul_le_mul (by omega) h1
    _ = primeAt j ^ (j+2) := by ring
    _ ≤ primeAt j ^ (primeAt j + 1) := Nat.pow_le_pow_right (p_pos j) (by omega)

lemma bad_zero (j : ℕ) : Bad j 0 := by
  rw [bad_iff (M := j+1) (by omega) (P_pos _)]
  unfold A; simp [dg]

lemma one_per_block {j n n' : ℕ} (hb : n / primorial (j+1) = n' / primorial (j+1))
    (h1 : Bad j n) (h2 : Bad j n') : n = n' := by
  set L := primorial (j+1)
  set M := j + 1 + n + n'
  have hM : j + 1 ≤ M := by omega
  have hn : n < primorial M := lt_of_le_of_lt (by omega) (lt_P M)
  have hn' : n' < primorial M := lt_of_le_of_lt (by omega) (lt_P M)
  rw [bad_iff (by omega) hn] at h1
  rw [bad_iff (by omega) hn'] at h2
  have e1 : n = n / L * L + n % L := by rw [mul_comm]; exact (Nat.div_add_mod n L).symm
  have e2 : n' = n / L * L + n' % L := by rw [hb, mul_comm]; exact (Nat.div_add_mod n' L).symm
  have hr1 : n % L < L := Nat.mod_lt _ (P_pos _)
  have hr2 : n' % L < L := Nat.mod_lt _ (P_pos _)
  rw [e1, A_split hM hr1] at h1
  rw [e2, A_split hM hr2] at h2
  have h3 := (Nat.modEq_zero_iff_dvd.2 h1).trans (Nat.modEq_zero_iff_dvd.2 h2).symm
  have h4 := Nat.ModEq.add_right_cancel' _ h3
  have hc : Nat.Coprime (primeAt j ^ (primeAt j + 1)) (C (j+1) M) :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd (p_prime j)).2 (not_dvd_C (by omega)))
  have h5 := Nat.ModEq.cancel_left_of_coprime hc h4
  have hm := m_big j
  have h6 := Nat.ModEq.eq_of_lt_of_lt h5 (lt_of_lt_of_le (A_lt (by omega) _) hm)
    (lt_of_lt_of_le (A_lt (by omega) _) hm)
  have h7 := A_inj hr1 hr2 (by rw [h6])
  rw [e1, e2, h7]

lemma bad_ge {j n : ℕ} (h : Bad j n) (hn : 0 < n) : primorial (j+1) ≤ n := by
  by_contra hlt
  push Not at hlt
  have := one_per_block (by rw [Nat.div_eq_of_lt hlt, Nat.zero_div]) h (bad_zero j)
  omega

open Classical in
lemma bad_count (j N : ℕ) :
    ((range N).filter (fun n => 0 < n ∧ Bad j n)).card ≤ N / primorial (j+1) := by
  set L := primorial (j+1)
  have hL := P_pos (j+1)
  calc ((range N).filter (fun n => 0 < n ∧ Bad j n)).card ≤ (Icc 1 (N / L)).card := by
        apply card_le_card_of_injOn (fun n => n / L)
        · intro n hn
          simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hn
          simp only [coe_Icc, Set.mem_Icc]
          have := bad_ge hn.2.2 hn.2.1
          exact ⟨(Nat.le_div_iff_mul_le hL).2 (by omega), Nat.div_le_div_right hn.1.le⟩
        · intro n hn n' hn' he
          simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hn hn'
          exact one_per_block he hn.2.2 hn'.2.2
    _ = N / L := by simp

open Classical in
lemma tail_count (T N : ℕ) :
    ((range N).filter (fun n => (∀ j < T, ¬ Bad j n) ∧ ¬ ∀ j, ¬ Bad j n)).card
      ≤ 1 + ∑ j ∈ Ico T N, N / primorial (j+1) := by
  calc ((range N).filter (fun n => (∀ j < T, ¬ Bad j n) ∧ ¬ ∀ j, ¬ Bad j n)).card
      ≤ ({0} ∪ (Ico T N).biUnion (fun j => (range N).filter (fun n => 0 < n ∧ Bad j n))).card := by
        apply card_le_card
        intro n hn
        simp only [mem_filter, mem_range] at hn
        obtain ⟨hnN, hG, hB⟩ := hn
        push Not at hB
        obtain ⟨j, hj⟩ := hB
        rcases Nat.eq_zero_or_pos n with h0 | hpos
        · simp [h0]
        · apply mem_union_right
          rw [mem_biUnion]
          refine ⟨j, ?_, ?_⟩
          · rw [mem_Ico]
            refine ⟨?_, ?_⟩
            · by_contra hlt; exact hG j (by omega) hj
            · have := bad_ge hj hpos; have := lt_P (j+1); omega
          · simp [hnN, hpos, hj]
    _ ≤ ({0} : Finset ℕ).card + ((Ico T N).biUnion
          (fun j => (range N).filter (fun n => 0 < n ∧ Bad j n))).card := card_union_le _ _
    _ ≤ 1 + ∑ j ∈ Ico T N, N / primorial (j+1) := by
        rw [card_singleton]
        gcongr
        refine le_trans card_biUnion_le (sum_le_sum (fun j _ => bad_count j N))

lemma geom_tail (T N : ℕ) : ∑ j ∈ Ico T N, (1/2 : ℝ) ^ (j+1) ≤ (1/2) ^ T := by
  rw [sum_Ico_eq_sum_range]
  have : ∑ k ∈ range (N - T), (1/2 : ℝ) ^ (T + k + 1)
      = (1/2)^T * ((1/2) * ∑ k ∈ range (N - T), (1/2 : ℝ) ^ k) := by
    rw [mul_sum, mul_sum]; apply sum_congr rfl; intro k _; ring
  rw [this]
  have h2 := sum_geometric_two_le (N - T)
  have h3 : (0:ℝ) ≤ (1/2)^T := by positivity
  nlinarith

lemma tail_real (T N : ℕ) :
    ((∑ j ∈ Ico T N, N / primorial (j+1) : ℕ) : ℝ) ≤ N * (1/2 : ℝ) ^ T := by
  push_cast
  calc ∑ j ∈ Ico T N, ((N / primorial (j+1) : ℕ) : ℝ) ≤ ∑ j ∈ Ico T N, (N : ℝ) * (1/2) ^ (j+1) := by
        apply sum_le_sum; intro j _
        have hP : (2:ℝ)^(j+1) ≤ primorial (j+1) := by exact_mod_cast P_ge (j+1)
        calc ((N / primorial (j+1) : ℕ) : ℝ) ≤ (N : ℝ) / primorial (j+1) := Nat.cast_div_le
          _ ≤ (N : ℝ) / 2^(j+1) := by
              apply div_le_div_of_nonneg_left (by positivity) (by positivity) hP
          _ = (N : ℝ) * (1/2)^(j+1) := by rw [one_div_pow, div_eq_mul_one_div]
    _ = N * ∑ j ∈ Ico T N, (1/2 : ℝ) ^ (j+1) := by rw [mul_sum]
    _ ≤ N * (1/2 : ℝ) ^ T := mul_le_mul_of_nonneg_left (geom_tail T N) (by positivity)


/-! Main density: residues -/
noncomputable def mm (j : ℕ) : ℕ := primeAt j ^ (primeAt j + 1)
noncomputable def KK (T : ℕ) : ℕ := ∏ j ∈ range T, mm j
noncomputable def Kp (T : ℕ) : ℕ := ∏ j ∈ range T, primeAt j ^ primeAt j
def sig (T z : ℕ) : Prop := ∀ j < T, ¬ mm j ∣ z

lemma mm_pos (j : ℕ) : 0 < mm j := pow_pos (p_pos j) _
lemma Kp_pos (T : ℕ) : 0 < Kp T := prod_pos (fun j _ => pow_pos (p_pos j) _)
lemma KK_eq (T : ℕ) : KK T = primorial T * Kp T := by
  unfold KK Kp primorial mm; rw [← prod_mul_distrib]
  apply prod_congr rfl; intro j _; ring
lemma KK_pos (T : ℕ) : 0 < KK T := prod_pos (fun j _ => mm_pos j)
lemma mm_dvd_KK {j T : ℕ} (h : j < T) : mm j ∣ KK T := dvd_prod_of_mem _ (mem_range.2 h)

lemma sig_mod (T z : ℕ) : sig T z ↔ sig T (z % KK T) := by
  unfold sig
  apply forall_congr'; intro j; apply imp_congr_right; intro hj
  rw [Nat.dvd_mod_iff (mm_dvd_KK hj)]

lemma coprime_KK {T z : ℕ} (h : ∀ j < T, ¬ primeAt j ∣ z) : Nat.Coprime z (KK T) := by
  apply Nat.Coprime.prod_right; intro j hj
  exact Nat.Coprime.pow_right _ (Nat.Coprime.symm
    ((Nat.Prime.coprime_iff_not_dvd (p_prime j)).2 (h j (mem_range.1 hj))))

lemma coprime_C_KK {T k M : ℕ} (h : T ≤ k) : Nat.Coprime (C k M) (KK T) :=
  coprime_KK (fun j hj => not_dvd_C (by omega))

lemma bij_count {α β : Type*} [DecidableEq β] (X : Finset α) (Y : Finset β) (f : α → β)
    (hmap : ∀ x ∈ X, f x ∈ Y) (hinj : Set.InjOn f X) (hcard : Y.card ≤ X.card)
    (φ : β → Prop) [DecidablePred φ] :
    (X.filter (fun x => φ (f x))).card = (Y.filter φ).card := by
  have himg : X.image f = Y := by
    apply eq_of_subset_of_card_le
    · intro y hy; obtain ⟨x, hx, rfl⟩ := mem_image.1 hy; exact hmap x hx
    · rw [card_image_of_injOn hinj]; exact hcard
  rw [← himg, filter_image, card_image_of_injOn (hinj.mono (by
    intro x hx; simp only [coe_filter, Set.mem_ofPred_eq] at hx; exact hx.1))]

lemma crt_count {K m : ℕ} (hc : Nat.Coprime K m) (P : ℕ → Prop) [DecidablePred P] :
    ((range (K*m)).filter (fun z => P (z % K) ∧ ¬ m ∣ z)).card
      = ((range K).filter P).card * (m - 1) := by
  have h := bij_count (range (K*m)) (range K ×ˢ range m) (fun z => (z % K, z % m)) ?_ ?_ ?_
    (fun q => P q.1 ∧ q.2 ≠ 0)
  · rw [filter_product (p := P) (q := fun b => b ≠ 0), card_product] at h
    have e : (range m).filter (fun b => b ≠ 0) = (range m).erase 0 := by
      ext b; simp [and_comm]
    rw [e] at h
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp
    rw [card_erase_of_mem (mem_range.2 hm), card_range] at h
    rw [← h]
    congr 1; apply filter_congr; intro z _
    simp [Nat.dvd_iff_mod_eq_zero]
  · intro z hz
    rcases Nat.eq_zero_or_pos K with hK | hK
    · subst hK; simp at hz
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp at hz
    simp [Nat.mod_lt _ hK, Nat.mod_lt _ hm]
  · intro z1 hz1 z2 hz2 he
    simp only [Prod.mk.injEq] at he
    have := (Nat.modEq_and_modEq_iff_modEq_mul hc).1 ⟨he.1, he.2⟩
    exact Nat.ModEq.eq_of_lt_of_lt this (mem_range.1 hz1) (mem_range.1 hz2)
  · simp [card_product]

open Classical in
lemma count_sig (T : ℕ) :
    ((range (KK T)).filter (sig T)).card = ∏ j ∈ range T, (mm j - 1) := by
  induction T with
  | zero =>
    rw [filter_true_of_mem (p := sig 0) (fun z _ => fun j hj => absurd hj (Nat.not_lt_zero j))]
    simp [KK]
  | succ T ih =>
    have hc : Nat.Coprime (KK T) (mm T) := by
      apply Nat.Coprime.prod_left; intro j hj
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (p_prime j) (p_prime T)).2
        (fun e => by have := p_inj e; simp at hj; omega))
    have hK : KK (T+1) = KK T * mm T := prod_range_succ _ _
    rw [prod_range_succ, ← ih, ← crt_count hc, hK]
    congr 1; apply filter_congr; intro z _
    constructor
    · intro h; exact ⟨(sig_mod T z).1 (fun j hj => h j (by omega)), h T (by omega)⟩
    · rintro ⟨h1, h2⟩ j hj
      rcases (by omega : j < T ∨ j = T) with hj | rfl
      · exact (sig_mod T z).2 h1 j hj
      · exact h2


open Classical in
lemma equi {T K' u v w : ℕ} (hu : Nat.Coprime u (primorial T * K'))
    (hv : Nat.Coprime v (primorial T * K')) (φ : ℕ → Prop) :
    ∑ e ∈ range K', ((range (primorial T)).filter
      (fun t => φ ((u * A T t + primorial T * (w + v * e)) % (primorial T * K')))).card
    = ((range (primorial T * K')).filter φ).card := by
  set P := primorial T
  have hP := P_pos T
  have h := bij_count (range P ×ˢ range K') (range (P * K'))
    (fun q => (u * A T q.1 + P * (w + v * q.2)) % (P * K')) ?_ ?_ ?_ φ
  · rw [← h, card_filter, sum_product_right]
    apply sum_congr rfl; intro e _; rw [card_filter]
  · intro q hq
    rcases Nat.eq_zero_or_pos K' with hK | hK
    · subst hK; simp at hq
    exact mem_range.2 (Nat.mod_lt _ (Nat.mul_pos hP hK))
  · rintro ⟨t1, e1⟩ h1 ⟨t2, e2⟩ h2 he
    rw [mem_coe, mem_product, mem_range, mem_range] at h1 h2
    have he' : u * A T t1 + P * (w + v * e1) ≡ u * A T t2 + P * (w + v * e2) [MOD P * K'] := he
    have hmodP := Nat.ModEq.of_mul_right K' he'
    have hA : u * A T t1 ≡ u * A T t2 [MOD P] := by
      unfold Nat.ModEq at hmodP ⊢
      simpa [Nat.add_mul_mod_self_left] using hmodP
    have hu' : Nat.Coprime P u := (Nat.Coprime.of_dvd_right (dvd_mul_right P K') hu).symm
    have ht := A_inj h1.1 h2.1 (Nat.ModEq.cancel_left_of_coprime hu' hA)
    subst ht
    have h3 := Nat.ModEq.add_left_cancel' _ he'
    have h4 := Nat.ModEq.mul_left_cancel' hP.ne' h3
    have h5 := Nat.ModEq.add_left_cancel' _ h4
    have hv' : Nat.Coprime K' v := (Nat.Coprime.of_dvd_right (dvd_mul_left K' P) hv).symm
    have h6 := Nat.ModEq.cancel_left_of_coprime hv' h5
    rw [Nat.ModEq.eq_of_lt_of_lt h6 h1.2 h2.2]
  · simp [card_product]

lemma cnt_mul (φ : ℕ → Prop) [DecidablePred φ] (q L : ℕ) :
    ((range (q * L)).filter φ).card
      = ∑ a ∈ range q, ((range L).filter (fun r => φ (a * L + r))).card := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ, ← ih, ← Nat.count_eq_card_filter_range, ← Nat.count_eq_card_filter_range,
      ← Nat.count_eq_card_filter_range, add_mul, one_mul, Nat.count_add]

lemma per_sum_mul (F : ℕ → ℕ) (K' q : ℕ) :
    ∑ d ∈ range (q * K'), F (d % K') = q * ∑ e ∈ range K', F e := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [add_mul, one_mul, sum_range_add, ih, add_mul, one_mul]
    congr 1; apply sum_congr rfl; intro x hx
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (mem_range.1 hx)]

lemma per_sum_bounds (F : ℕ → ℕ) {K' : ℕ} (hK : 0 < K') (n : ℕ) :
    n / K' * ∑ e ∈ range K', F e ≤ ∑ d ∈ range n, F (d % K') ∧
    ∑ d ∈ range n, F (d % K') ≤ (n / K' + 1) * ∑ e ∈ range K', F e := by
  rw [← per_sum_mul, ← per_sum_mul]
  constructor
  · exact sum_le_sum_of_subset (range_subset_range.2 (Nat.div_mul_le_self n K'))
  · apply sum_le_sum_of_subset (range_subset_range.2 ?_)
    have h1 := Nat.div_add_mod n K'
    have h2 := Nat.mod_lt n hK
    rw [add_mul, one_mul, mul_comm]
    linarith


def G (T n : ℕ) : Prop := ∀ j < T, ¬ Bad j n

lemma G_pt {T Q a d b t : ℕ} (hTQ : T ≤ Q) (hd : d < primeAt Q) (hb : b < C T Q)
    (ht : t < primorial T) :
    G T (a * primorial (Q+1) + (d * primorial Q + (b * primorial T + t))) ↔
      sig T ((C (Q+1) (Q + 1 + (a+1) * primorial (Q+1)) * C Q (Q+1) * C T Q * A T t
        + primorial T * ((C (Q+1) (Q + 1 + (a+1) * primorial (Q+1)) * C Q (Q+1)
            * (A Q (b * primorial T) / primorial T)
          + A (Q + 1 + (a+1) * primorial (Q+1)) (a * primorial (Q+1)) / primorial T)
          + C (Q+1) (Q + 1 + (a+1) * primorial (Q+1)) * C T Q * (d % Kp T)))
        % (primorial T * Kp T)) := by
  set M := Q + 1 + (a+1) * primorial (Q+1) with hMdef
  have hQM : Q + 1 ≤ M := by omega
  have hPQ : primorial Q = C T Q * primorial T := by rw [← P_mul hTQ, mul_comm]
  have hL : primorial (Q+1) = primeAt Q * primorial Q := by rw [P_succ, mul_comm]
  have hs : b * primorial T + t < primorial Q := by rw [hPQ]; nlinarith
  have hr : d * primorial Q + (b * primorial T + t) < primorial (Q+1) := by rw [hL]; nlinarith
  have hn : a * primorial (Q+1) + (d * primorial Q + (b * primorial T + t)) < primorial M := by
    have := lt_P M; nlinarith
  have hG : G T (a * primorial (Q+1) + (d * primorial Q + (b * primorial T + t))) ↔
      sig T (A M (a * primorial (Q+1) + (d * primorial Q + (b * primorial T + t)))) := by
    unfold G sig
    apply forall_congr'; intro j; apply imp_congr_right; intro hj
    rw [bad_iff (by omega) hn]; rfl
  rw [hG, sig_mod, KK_eq]
  obtain ⟨γ, hγ⟩ := dvd_trans (P_dvd (show T ≤ Q + 1 by omega)) (P_dvd_A (a := a) hQM)
  obtain ⟨α, hα⟩ := P_dvd_A (a := b) hTQ
  have hexp : A M (a * primorial (Q+1) + (d * primorial Q + (b * primorial T + t)))
      = C (Q+1) M * C Q (Q+1) * C T Q * A T t
        + primorial T * ((C (Q+1) M * C Q (Q+1) * (A Q (b * primorial T) / primorial T)
          + A M (a * primorial (Q+1)) / primorial T) + C (Q+1) M * C T Q * d) := by
    rw [A_split hQM hr, A_split (show Q ≤ Q + 1 by omega) hs, A_top hd, A_split hTQ ht]
    rw [hγ, hα, hPQ, Nat.mul_div_cancel_left _ (P_pos T), Nat.mul_div_cancel_left _ (P_pos T)]
    ring
  have hmod : C (Q+1) M * C Q (Q+1) * C T Q * A T t
        + primorial T * ((C (Q+1) M * C Q (Q+1) * (A Q (b * primorial T) / primorial T)
          + A M (a * primorial (Q+1)) / primorial T) + C (Q+1) M * C T Q * d)
      ≡ C (Q+1) M * C Q (Q+1) * C T Q * A T t
        + primorial T * ((C (Q+1) M * C Q (Q+1) * (A Q (b * primorial T) / primorial T)
          + A M (a * primorial (Q+1)) / primorial T) + C (Q+1) M * C T Q * (d % Kp T))
      [MOD primorial T * Kp T] := by
    apply Nat.ModEq.add_left
    apply (Nat.ModEq.mul_left_cancel_iff' (P_pos T).ne').2
    exact Nat.ModEq.add_left _ (Nat.ModEq.mul_left _ (Nat.mod_modEq d (Kp T)).symm)
  rw [hexp, hmod]


open Classical in
lemma block_G_nat {T Q : ℕ} (hTQ : T ≤ Q) (a : ℕ) :
    C T Q * (primeAt Q / Kp T) * ((range (KK T)).filter (sig T)).card
      ≤ ((range (primorial (Q+1))).filter (fun r => G T (a * primorial (Q+1) + r))).card ∧
    ((range (primorial (Q+1))).filter (fun r => G T (a * primorial (Q+1) + r))).card
      ≤ C T Q * (primeAt Q / Kp T + 1) * ((range (KK T)).filter (sig T)).card := by
  set M := Q + 1 + (a+1) * primorial (Q+1)
  set c1 := C (Q+1) M
  set u := c1 * C Q (Q+1) * C T Q
  set v := c1 * C T Q
  set F : ℕ → ℕ → ℕ := fun b e => ((range (primorial T)).filter
      (fun t => sig T ((u * A T t + primorial T * ((c1 * C Q (Q+1)
        * (A Q (b * primorial T) / primorial T)
          + A M (a * primorial (Q+1)) / primorial T) + v * e)) % (primorial T * Kp T)))).card
    with hFdef
  have hu : Nat.Coprime u (primorial T * Kp T) := by
    rw [← KK_eq]
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (coprime_C_KK (by omega)) (coprime_C_KK hTQ))
      (coprime_C_KK le_rfl)
  have hv : Nat.Coprime v (primorial T * Kp T) := by
    rw [← KK_eq]; exact Nat.Coprime.mul_left (coprime_C_KK (by omega)) (coprime_C_KK le_rfl)
  have hF : ∀ b, ∑ e ∈ range (Kp T), F b e = ((range (KK T)).filter (sig T)).card := by
    intro b; rw [hFdef]; dsimp only; rw [equi hu hv, ← KK_eq]
  have hsplit : ((range (primorial (Q+1))).filter (fun r => G T (a * primorial (Q+1) + r))).card
      = ∑ b ∈ range (C T Q), ∑ d ∈ range (primeAt Q), F b (d % Kp T) := by
    rw [show range (primorial (Q+1)) = range (primeAt Q * primorial Q) by rw [P_succ, mul_comm],
      cnt_mul]
    calc _ = ∑ d ∈ range (primeAt Q), ∑ b ∈ range (C T Q), F b (d % Kp T) := by
          apply sum_congr rfl; intro d hd
          rw [show range (primorial Q) = range (C T Q * primorial T) by
            rw [← P_mul hTQ, mul_comm], cnt_mul]
          apply sum_congr rfl; intro b hb
          rw [hFdef]; dsimp only
          congr 1; apply filter_congr; intro t ht
          exact G_pt hTQ (mem_range.1 hd) (mem_range.1 hb) (mem_range.1 ht)
      _ = _ := sum_comm
  rw [hsplit]
  have hK := Kp_pos T
  constructor
  · calc C T Q * (primeAt Q / Kp T) * ((range (KK T)).filter (sig T)).card
          = ∑ b ∈ range (C T Q), (primeAt Q / Kp T) * ((range (KK T)).filter (sig T)).card := by
            rw [sum_const, card_range, smul_eq_mul]; ring
      _ ≤ _ := sum_le_sum (fun b _ => by
            have := (per_sum_bounds (F b) hK (primeAt Q)).1; rwa [hF b] at this)
  · calc _ ≤ ∑ b ∈ range (C T Q), (primeAt Q / Kp T + 1) * ((range (KK T)).filter (sig T)).card :=
          sum_le_sum (fun b _ => by
            have := (per_sum_bounds (F b) hK (primeAt Q)).2; rwa [hF b] at this)
      _ = _ := by rw [sum_const, card_range, smul_eq_mul]; ring

open Classical in
noncomputable def rho (T : ℕ) : ℝ := (((range (KK T)).filter (sig T)).card : ℝ) / KK T

lemma rho_nonneg (T : ℕ) : 0 ≤ rho T := by unfold rho; positivity
lemma rho_le_one (T : ℕ) : rho T ≤ 1 := by
  classical
  unfold rho
  rw [div_le_one (by exact_mod_cast KK_pos T)]
  have := card_filter_le (range (KK T)) (sig T)
  rw [card_range] at this
  convert (Nat.cast_le (α := ℝ)).2 this

open Classical in
lemma block_G_real {T Q : ℕ} (hTQ : T ≤ Q) (a : ℕ) :
    (primorial (Q+1) : ℝ) * (rho T - Kp T / primeAt Q)
      ≤ (((range (primorial (Q+1))).filter (fun r => G T (a * primorial (Q+1) + r))).card : ℝ) ∧
    (((range (primorial (Q+1))).filter (fun r => G T (a * primorial (Q+1) + r))).card : ℝ)
      ≤ (primorial (Q+1) : ℝ) * (rho T + Kp T / primeAt Q) := by
  obtain ⟨h1, h2⟩ := block_G_nat hTQ a
  set S0 := ((range (KK T)).filter (sig T)).card
  set q := primeAt Q / Kp T
  have hq1 : q * Kp T ≤ primeAt Q := Nat.div_mul_le_self _ _
  have hq2 : primeAt Q < q * Kp T + Kp T := by
    have h3 : q * Kp T + primeAt Q % Kp T = primeAt Q := Nat.div_add_mod' _ _
    have := Nat.mod_lt (primeAt Q) (Kp_pos T)
    linarith
  have hL : primorial (Q+1) = C T Q * primorial T * primeAt Q := by
    rw [P_succ, ← P_mul hTQ, mul_comm (primorial T)]
  have hS : (S0 : ℝ) = rho T * primorial T * Kp T := by
    have hK : ((KK T : ℕ) : ℝ) = primorial T * Kp T := by rw [KK_eq]; push_cast; ring
    unfold rho; rw [hK]
    have : (0:ℝ) < primorial T := by exact_mod_cast P_pos T
    have : (0:ℝ) < Kp T := by exact_mod_cast Kp_pos T
    field_simp
    rfl
  have r0 := rho_nonneg T
  have r1 := rho_le_one T
  have hpQ : (0:ℝ) < primeAt Q := by exact_mod_cast p_pos Q
  have hβP : (0:ℝ) ≤ (C T Q : ℝ) * primorial T := by positivity
  have hq1' : (q : ℝ) * Kp T ≤ primeAt Q := by exact_mod_cast hq1
  have hq2' : (primeAt Q : ℝ) < q * Kp T + Kp T := by exact_mod_cast hq2
  have h1' : ((C T Q * q * S0 : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 h1
  have h2' : _ ≤ ((C T Q * (q + 1) * S0 : ℕ) : ℝ) := Nat.cast_le.2 h2
  push_cast at h1' h2'
  rw [hS] at h1' h2'
  have hL' : ((primorial (Q+1) : ℕ) : ℝ) = C T Q * primorial T * primeAt Q := by
    rw [hL]; push_cast; ring
  rw [hL']
  have e : (C T Q : ℝ) * primorial T * primeAt Q * (Kp T / primeAt Q)
      = (C T Q : ℝ) * primorial T * Kp T := by field_simp
  constructor
  · refine le_trans ?_ h1'
    have : (C T Q : ℝ) * primorial T * primeAt Q * (rho T - Kp T / primeAt Q)
        = (C T Q : ℝ) * primorial T * (primeAt Q * rho T - Kp T) := by rw [mul_sub, e]; ring
    rw [this]
    have : (C T Q : ℝ) * q * (rho T * primorial T * Kp T)
        = (C T Q : ℝ) * primorial T * (q * Kp T * rho T) := by ring
    rw [this]
    apply mul_le_mul_of_nonneg_left _ hβP
    nlinarith
  · refine le_trans h2' ?_
    have : (C T Q : ℝ) * primorial T * primeAt Q * (rho T + Kp T / primeAt Q)
        = (C T Q : ℝ) * primorial T * (primeAt Q * rho T + Kp T) := by rw [mul_add, e]; ring
    rw [this]
    have : (C T Q : ℝ) * (q + 1) * (rho T * primorial T * Kp T)
        = (C T Q : ℝ) * primorial T * ((q * Kp T + Kp T) * rho T) := by ring
    rw [this]
    apply mul_le_mul_of_nonneg_left _ hβP
    nlinarith

lemma block_density (φ : ℕ → Prop) [DecidablePred φ] {L : ℕ} (hL : 0 < L) (ρ δ : ℝ)
    (hb : ∀ a, (L : ℝ) * (ρ - δ) ≤ (((range L).filter (fun r => φ (a * L + r))).card : ℝ) ∧
      (((range L).filter (fun r => φ (a * L + r))).card : ℝ) ≤ (L : ℝ) * (ρ + δ)) (N : ℕ) :
    (N : ℝ) * (ρ - δ) - L ≤ (((range N).filter φ).card : ℝ) ∧
    (((range N).filter φ).card : ℝ) ≤ (N : ℝ) * (ρ + δ) + L := by
  set q := N / L
  have hq1 : q * L ≤ N := Nat.div_mul_le_self _ _
  have hq2 : N < q * L + L := by
    have h3 : q * L + N % L = N := Nat.div_add_mod' _ _
    have := Nat.mod_lt N hL
    linarith
  have hLr : (0:ℝ) < L := by exact_mod_cast hL
  have hq1' : (q : ℝ) * L ≤ N := by exact_mod_cast hq1
  have hq2' : (N : ℝ) < q * L + L := by exact_mod_cast hq2
  have hb0 := hb 0
  have hc0 : (0:ℝ) ≤ (((range L).filter (fun r => φ (0 * L + r))).card : ℝ) := by positivity
  have hcL : (((range L).filter (fun r => φ (0 * L + r))).card : ℝ) ≤ L := by
    have := card_filter_le (range L) (fun r => φ (0 * L + r))
    rw [card_range] at this; exact_mod_cast this
  have hpos : 0 ≤ ρ + δ := by
    by_contra h; push Not at h; nlinarith [hb0.2]
  have hle1 : ρ - δ ≤ 1 := by
    by_contra h; push Not at h; nlinarith [hb0.1]
  constructor
  · have hlow : ((range (q * L)).filter φ).card ≤ ((range N).filter φ).card :=
      card_le_card (filter_subset_filter _ (range_subset_range.2 hq1))
    have hsum : ((q : ℝ) * L) * (ρ - δ) ≤ (((range (q * L)).filter φ).card : ℝ) := by
      rw [cnt_mul]; push_cast
      calc ((q : ℝ) * L) * (ρ - δ) = ∑ a ∈ range q, (L : ℝ) * (ρ - δ) := by
            rw [sum_const, card_range, nsmul_eq_mul]; ring
        _ ≤ _ := sum_le_sum (fun a _ => (hb a).1)
    have hlow' : (((range (q * L)).filter φ).card : ℝ) ≤ (((range N).filter φ).card : ℝ) := by
      exact_mod_cast hlow
    rcases le_or_gt 0 (ρ - δ) with h | h
    · nlinarith
    · nlinarith
  · have hup : ((range N).filter φ).card ≤ ((range ((q + 1) * L)).filter φ).card :=
      card_le_card (filter_subset_filter _ (range_subset_range.2 (by rw [add_mul, one_mul]; omega)))
    have hsum : (((range ((q+1) * L)).filter φ).card : ℝ) ≤ ((q : ℝ) * L) * (ρ + δ) + L := by
      rw [cnt_mul, sum_range_succ]; push_cast
      have hlast : (((range L).filter (fun r => φ (q * L + r))).card : ℝ) ≤ L := by
        have := card_filter_le (range L) (fun r => φ (q * L + r))
        rw [card_range] at this; exact_mod_cast this
      have : ∑ a ∈ range q, (((range L).filter (fun r => φ (a * L + r))).card : ℝ)
          ≤ ((q : ℝ) * L) * (ρ + δ) := by
        calc _ ≤ ∑ a ∈ range q, (L : ℝ) * (ρ + δ) := sum_le_sum (fun a _ => (hb a).2)
          _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
      linarith
    have hup' : (((range N).filter φ).card : ℝ) ≤ (((range ((q+1) * L)).filter φ).card : ℝ) := by
      exact_mod_cast hup
    nlinarith


/-! The product -/
lemma prime_mem_range {p : ℕ} (hp : p.Prime) : p ∈ Set.range primeAt := by
  rw [show primeAt = Nat.nth Nat.Prime from rfl, Nat.range_nth_of_infinite pinf]; exact hp

open Classical in
lemma rho_eq (T : ℕ) : rho T = ∏ j ∈ range T, (1 - 1 / (mm j : ℝ)) := by
  unfold rho
  rw [count_sig, KK]
  push_cast [Nat.cast_prod]
  rw [← prod_div_distrib]
  apply prod_congr rfl; intro j _
  have h1 : 1 ≤ mm j := mm_pos j
  have h2 : (0:ℝ) < mm j := by exact_mod_cast mm_pos j
  rw [Nat.cast_sub h1]; field_simp; push_cast; ring

lemma mm_ge (j : ℕ) : (2:ℝ)^j ≤ mm j := by
  have hp := p_ge j
  have : 2^j ≤ mm j :=
    calc 2^j ≤ primeAt j ^ j := Nat.pow_le_pow_left (by omega) j
      _ ≤ primeAt j ^ (primeAt j + 1) := Nat.pow_le_pow_right (p_pos j) (by omega)
  exact_mod_cast this

lemma mult_mm : Multipliable (fun j => 1 - 1 / (mm j : ℝ)) := by
  have hs : Summable (fun j => -(1 / (mm j : ℝ))) := by
    apply Summable.neg
    apply Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) summable_geometric_two
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) (mm_ge j)
  have := Real.multipliable_one_add_of_summable hs
  simpa [sub_eq_add_neg] using this

noncomputable def eP : ℕ ≃ {q : ℕ // q.Prime} :=
  Equiv.ofBijective (fun j => ⟨primeAt j, p_prime j⟩)
    ⟨fun a b h => p_inj (congrArg Subtype.val h), fun ⟨p, hp⟩ => by
      obtain ⟨j, rfl⟩ := prime_mem_range hp; exact ⟨j, rfl⟩⟩

lemma rho_tendsto : Tendsto rho atTop
    (𝓝 (tprod (fun p : {q : ℕ // q.Prime} => 1 - 1 / (p.val : ℝ) ^ (1 + p.val)))) := by
  rw [← Equiv.tprod_eq eP]
  have h1 : (fun c => 1 - 1 / ((eP c).val : ℝ) ^ (1 + (eP c).val)) = fun j => 1 - 1 / (mm j : ℝ) := by
    funext j
    rw [show ((eP j).val) = primeAt j from rfl]
    simp [mm, add_comm]
  rw [h1]
  have := mult_mm.hasProd.tendsto_prod_nat
  convert this using 1
  funext T; exact rho_eq T

/-! Final assembly -/
lemma good_iff (n : ℕ) :
    (∀ p : ℕ, p.Prime → ¬ p ^ p ∣ arithmeticDerivative (primeBaseExp n)) ↔ ∀ j, ¬ Bad j n := by
  constructor
  · intro h j; exact h _ (p_prime j)
  · intro h p hp
    obtain ⟨j, rfl⟩ := prime_mem_range hp
    exact h j

open Classical in
lemma mean_eq (N : ℕ) :
    mean N = (((range N).filter (fun n => ∀ j, ¬ Bad j n)).card : ℝ) / N := by
  unfold mean
  rw [filter_congr (fun n _ => good_iff n)]

open Classical in
theorem mean_tendsto : Tendsto mean atTop
    (𝓝 (tprod (fun p : {q : ℕ // q.Prime} => 1 - 1 / (p.val : ℝ) ^ (1 + p.val)))) := by
  set π := tprod (fun p : {q : ℕ // q.Prime} => 1 - 1 / (p.val : ℝ) ^ (1 + p.val))
  have hρ := rho_tendsto
  rw [Metric.tendsto_atTop] at hρ ⊢
  intro ε hε
  obtain ⟨T1, hT1⟩ := hρ (ε/4) (by positivity)
  obtain ⟨T2, hT2⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε/4) (by norm_num : (1/2:ℝ) < 1)
  set T := max T1 T2
  have hT : dist (rho T) π < ε/4 := hT1 T (le_max_left _ _)
  rw [Real.dist_eq, abs_lt] at hT
  have h2T : (1/2:ℝ)^T < ε/4 :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)) hT2
  obtain ⟨n0, hn0⟩ := exists_nat_gt (4 * Kp T / ε)
  set Q := max T n0
  have hTQ : T ≤ Q := le_max_left _ _
  have hδ : (Kp T : ℝ) / primeAt Q < ε/4 := by
    have h3 : (n0:ℝ) < primeAt Q := by
      have := p_ge Q; have : n0 ≤ Q := le_max_right _ _
      exact_mod_cast (by omega : n0 < primeAt Q)
    rw [div_lt_iff₀ (by exact_mod_cast p_pos Q)]
    have := (div_lt_iff₀ hε).1 hn0
    nlinarith
  have hδ0 : (0:ℝ) ≤ (Kp T : ℝ) / primeAt Q := by positivity
  set L := primorial (Q+1)
  have hbd := block_density (G T) (P_pos (Q+1)) (rho T) (Kp T / primeAt Q)
    (fun a => block_G_real hTQ a)
  obtain ⟨N0, hN0⟩ := exists_nat_gt (4 * ((L:ℝ) + 1) / ε)
  refine ⟨N0 + 1, fun N hN => ?_⟩
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hLN : ((L:ℝ) + 1) / N < ε/4 := by
    rw [div_lt_iff₀ hNpos]
    have := (div_lt_iff₀ hε).1 hN0
    have : (N0:ℝ) + 1 ≤ N := by exact_mod_cast hN
    nlinarith
  obtain ⟨hlo, hhi⟩ := hbd N
  set cG := ((range N).filter (G T)).card
  set cg := ((range N).filter (fun n => ∀ j, ¬ Bad j n)).card
  have h1 : cg ≤ cG := card_le_card (fun n hn => by
    simp only [mem_filter] at hn ⊢; exact ⟨hn.1, fun j _ => hn.2 j⟩)
  have h2 : cG ≤ cg + ((range N).filter
      (fun n => (∀ j < T, ¬ Bad j n) ∧ ¬ ∀ j, ¬ Bad j n)).card := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro n hn
    simp only [mem_filter, mem_union] at hn ⊢
    by_cases hg : ∀ j, ¬ Bad j n
    · exact Or.inl ⟨hn.1, hg⟩
    · exact Or.inr ⟨hn.1, hn.2, hg⟩
  have h3 := tail_count T N
  have h4 := tail_real T N
  have h1' : (cg : ℝ) ≤ cG := by exact_mod_cast h1
  have h23 : (cG : ℝ) ≤ cg + 1 + N * (1/2:ℝ)^T := by
    have : cG ≤ cg + (1 + ∑ j ∈ Ico T N, N / primorial (j+1)) := le_trans h2 (by omega)
    have : (cG : ℝ) ≤ cg + (1 + ((∑ j ∈ Ico T N, N / primorial (j+1) : ℕ) : ℝ)) := by
      exact_mod_cast this
    linarith
  rw [mean_eq, Real.dist_eq, abs_lt]
  have hLN' : (L:ℝ) / N < ε / 4 := lt_of_le_of_lt (by
    apply div_le_div_of_nonneg_right (by linarith) hNpos.le) hLN
  have hup : (cg : ℝ) / N ≤ rho T + Kp T / primeAt Q + L / N := by
    rw [div_le_iff₀ hNpos, add_mul, div_mul_cancel₀ _ hNpos.ne']; linarith
  have hdn : rho T - Kp T / primeAt Q - (1/2:ℝ)^T - (L + 1) / N ≤ (cg : ℝ) / N := by
    rw [le_div_iff₀ hNpos, sub_mul, div_mul_cancel₀ _ hNpos.ne']; nlinarith
  constructor <;> linarith

end OMA.S_oeis_a368916

theorem OMA.solution : type_of% @OMA.S_oeis_a368916.main := by
  intro _
  exact OMA.S_oeis_a368916.mean_tendsto
