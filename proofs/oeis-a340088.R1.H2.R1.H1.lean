import OMAReductions.R_oeis_a340088_R1_H2_R1

open OMA.S_oeis_a340088

private def predProd (xs : List ℕ) : ℕ := (xs.map fun x => x - 1).prod

private theorem predProd_cons (x : ℕ) (xs : List ℕ) :
    predProd (x :: xs) = (x - 1) * predProd xs := rfl

private theorem predProd_bounds (xs : List ℕ) (h : ∀ x ∈ xs, 3 ≤ x) :
    0 < predProd xs ∧ predProd xs ≤ xs.prod := by
  induction xs with
  | nil => simp [predProd]
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [predProd_cons, List.prod_cons]
    exact ⟨Nat.mul_pos (by omega) ht.1, Nat.mul_le_mul (by omega) ht.2⟩

private theorem predProd_gap (x y : ℕ) (xs : List ℕ)
    (h : ∀ z ∈ x :: y :: xs, 3 ≤ z) :
    predProd (x :: y :: xs) + 2 ≤ (x :: y :: xs).prod := by
  have hx := h x List.mem_cons_self
  have hy : 3 ≤ y := h y (by simp)
  have ht := predProd_bounds (y :: xs) (fun z hz => h z (List.mem_cons_of_mem _ hz))
  have htail : 2 ≤ predProd (y :: xs) := by
    rw [predProd_cons]
    exact (show 2 * 1 ≤ (y - 1) * predProd xs from
      Nat.mul_le_mul (by omega) (predProd_bounds xs (by intro z hz; exact h z (by simp [hz]))).1)
  rw [predProd_cons, List.prod_cons]
  calc
    (x - 1) * predProd (y :: xs) + 2 ≤ (x - 1) * predProd (y :: xs) + predProd (y :: xs) :=
      Nat.add_le_add_left htail _
    _ = x * predProd (y :: xs) := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ x)]
    _ ≤ x * (y :: xs).prod := Nat.mul_le_mul_left _ ht.2

/-- If every factor is at least `s`, compare each ratio `x/(x-1)` with `s/(s-1)`. -/
private theorem scaledProd_le (xs : List ℕ) (s : ℕ) (h : ∀ x ∈ xs, s ≤ x) :
    (s - 1) ^ xs.length * xs.prod ≤ s ^ xs.length * predProd xs := by
  induction xs with
  | nil => simp [predProd]
  | cons x xs ih =>
    have hx : (s - 1) * x ≤ s * (x - 1) := by
      rw [Nat.sub_mul, Nat.mul_sub_left_distrib, Nat.one_mul, Nat.mul_one, Nat.mul_comm s x]
      exact Nat.sub_le_sub_left (h x List.mem_cons_self) _
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.length_cons, List.prod_cons, predProd_cons, pow_succ]
    calc
      (s - 1) ^ xs.length * (s - 1) * (x * xs.prod) =
          (s - 1) ^ xs.length * xs.prod * ((s - 1) * x) := by ring
      _ ≤ s ^ xs.length * predProd xs * (s * (x - 1)) := Nat.mul_le_mul hxs hx
      _ = s ^ xs.length * s * ((x - 1) * predProd xs) := by ring

private theorem equation_forces_ratio (xs : List ℕ) (s P Q : ℕ)
    (hs : 2 ≤ s) (h : ∀ x ∈ xs, s ≤ x)
    (heq : P * xs.prod = Q * predProd xs + 1) :
    Q * (s - 1) ^ xs.length < P * s ^ xs.length := by
  by_contra! hratio
  have hpos : 0 < (s - 1) ^ xs.length := pow_pos (by omega) _
  have hle : (s - 1) ^ xs.length * (Q * predProd xs + 1) ≤
      (s - 1) ^ xs.length * (Q * predProd xs) := calc
    _ = P * ((s - 1) ^ xs.length * xs.prod) := by rw [← heq]; ring
    _ ≤ P * (s ^ xs.length * predProd xs) := Nat.mul_le_mul_left _ (scaledProd_le xs s h)
    _ ≤ _ := by
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
        (Nat.mul_le_mul_right (predProd xs) hratio)
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hpos)) hle

private abbrev allowed (x : ℕ) : Prop := x % 15 ≠ 0

/-- A conservative search for solutions to `P * ∏ x = Q * ∏ (x - 1) + 1`.
If the ratio test cannot certify the cutoff 513, the search returns `true`.
For a single remaining factor the equation determines it by linear division. -/
private def search : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, P, Q, _ => decide (P = Q + 1)
  | 1, P, Q, lo =>
    if P < Q then
      let x := (Q - 1) / (Q - P)
      decide (lo ≤ x ∧ x % 2 = 1 ∧ allowed x ∧ P * x = Q * (x - 1) + 1)
    else decide (P = 1 ∧ Q = 1)
  | (k + 1) + 1, P, Q, lo =>
    if Q ≤ P then false
    else if Q * 512 ^ ((k + 1) + 1) < P * 513 ^ ((k + 1) + 1) then true
    else (List.range 513).any fun x =>
      decide (lo ≤ x ∧ x % 2 = 1 ∧ allowed x ∧
        Q * (x - 1) ^ ((k + 1) + 1) < P * x ^ ((k + 1) + 1)) &&
        search (k + 1) (P * x) (Q * (x - 1)) (x + 2)

private theorem search_complete (xs : List ℕ) (P Q lo : ℕ)
    (hP : 0 < P) (hQ : 0 < Q) (hlo : 3 ≤ lo) (hord : xs.Pairwise (· < ·))
    (hm : ∀ x ∈ xs, lo ≤ x ∧ x % 2 = 1 ∧ allowed x)
    (heq : P * xs.prod = Q * predProd xs + 1) : search xs.length P Q lo = true := by
  induction xs generalizing P Q lo with
  | nil => simpa [search, predProd] using heq
  | cons x xs ih =>
    have hx := hm x List.mem_cons_self
    have hx3 : 3 ≤ x := hlo.trans hx.1
    cases xs with
    | nil =>
      simp [predProd] at heq
      have hxp (c : ℕ) : c * x = c * (x - 1) + c := by
        conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ x by omega), Nat.mul_add, Nat.mul_one]
      by_cases hlt : P < Q
      · have hdiff : (Q - P) * x = Q - 1 := by
          rw [Nat.sub_mul, hxp Q, heq]
          omega
        have hxdiv : (Q - 1) / (Q - P) = x := by
          rw [← hdiff, Nat.mul_comm, Nat.mul_div_cancel _ (by omega)]
        simp only [List.length_cons, List.length_nil, search, if_pos hlt, hxdiv,
          decide_eq_true_eq]
        exact ⟨hx.1, hx.2.1, hx.2.2, heq⟩
      · have hge := Nat.mul_le_mul_right (x - 1) (show Q ≤ P by omega)
        have hPsplit := hxp P
        have hp' : P = 1 := by omega
        have hq' : Q = 1 := by omega
        simp [search, hp', hq']
    | cons y ys =>
      have hbig : ¬ Q ≤ P := by
        intro hle
        have hgap := predProd_gap x y ys (fun z hz => hlo.trans (hm z hz).1)
        have hp2 : 2 ≤ P * 2 := by omega
        have hbound : Q * predProd (x :: y :: ys) + 2 ≤ P * (x :: y :: ys).prod := calc
          _ ≤ P * predProd (x :: y :: ys) + P * 2 :=
            Nat.add_le_add (Nat.mul_le_mul_right _ hle) hp2
          _ = P * (predProd (x :: y :: ys) + 2) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hgap
        omega
      have hord' := List.pairwise_cons.1 hord
      have hxmin : ∀ z ∈ x :: y :: ys, x ≤ z := by
        intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact le_rfl
        · exact (hord'.1 z hz).le
      have hratio := equation_forces_ratio (x :: y :: ys) x P Q (by omega) hxmin heq
      rw [List.length_cons, List.length_cons, search, if_neg hbig]
      split_ifs with hcut
      · rfl
      · have hxcut : x < 513 := by
          by_contra! hge
          have h := equation_forces_ratio (x :: y :: ys) 513 P Q (by decide)
            (fun z hz => hge.trans (hxmin z hz)) heq
          exact hcut h
        apply List.any_eq_true.2
        refine ⟨x, List.mem_range.2 hxcut, ?_⟩
        rw [Bool.and_eq_true]
        constructor
        · exact decide_eq_true ⟨hx.1, hx.2.1, hx.2.2, hratio⟩
        · apply ih (P * x) (Q * (x - 1)) (x + 2)
          · positivity
          · exact Nat.mul_pos hQ (by omega)
          · omega
          · exact hord'.2
          · intro z hz
            have hz' := hm z (List.mem_cons_of_mem _ hz)
            have hlt := hord'.1 z hz
            exact ⟨by omega, hz'.2⟩
          · simpa only [List.prod_cons, predProd_cons, Nat.mul_assoc] using heq

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem no_small_solution (xs : List ℕ) (k : ℕ) (hlen : 2 ≤ xs.length)
    (hs : xs.length ≤ 5) (hord : xs.Pairwise (· < ·))
    (hm : ∀ x ∈ xs, 3 ≤ x ∧ x % 2 = 1 ∧ allowed x)
    (heq : xs.prod = k * predProd xs + 1) : False := by
  have hratio := equation_forces_ratio xs 3 1 k (by decide)
    (fun x hx => (hm x hx).1) (by simpa using heq)
  have hk1 : 0 < k := by
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      have hx := (hm x List.mem_cons_self).1
      have htail := predProd_bounds xs (fun z hz => (hm z (List.mem_cons_of_mem _ hz)).1)
      have hprod : 3 ≤ (x :: xs).prod := by
        rw [List.prod_cons]
        exact (show 3 * 1 ≤ x * xs.prod from Nat.mul_le_mul hx (by omega))
      by_contra! hk
      simp [show k = 0 by omega] at heq
      omega
  have hk2 : k ≤ 7 := by
    have hpow : 3 ^ xs.length < 8 * 2 ^ xs.length := by
      generalize xs.length = l at hlen hs ⊢
      interval_cases l <;> decide
    rw [Nat.one_mul] at hratio
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right (hratio.trans hpow))
  have hsearch := search_complete xs 1 k 3 (by decide) hk1 (by decide) hord hm
    (by simpa using heq)
  generalize xs.length = l at hlen hs hsearch
  interval_cases l <;> interval_cases k <;> exact (by decide +kernel : search _ 1 _ 3 ≠ true) hsearch

private def bits (n p : ℕ) : Finset ℕ := (n.factorization p).bitIndices.toFinset

private def components (n : ℕ) : Finset (Σ _ : ℕ, ℕ) := n.primeFactors.sigma (bits n)

private def componentValue (t : Σ _ : ℕ, ℕ) : ℕ := t.1 ^ (2 ^ t.2)

private theorem component_injective (n : ℕ) : Set.InjOn componentValue (components n) := by
  rintro ⟨p, i⟩ hi ⟨q, j⟩ hj heq
  change p ^ (2 ^ i) = q ^ (2 ^ j) at heq
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sigma.1 hi).1
  have hq : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sigma.1 hj).1
  have hdvd : p ∣ q ^ (2 ^ j) := heq ▸ dvd_pow_self p (by positivity)
  have hpq := (Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow hdvd)
  subst q
  have hpow := Nat.pow_right_injective hp.two_le heq
  have hij := Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) hpow
  subst j
  rfl

private theorem component_admissible (n : ℕ) (hn : Odd n) (t : Σ _ : ℕ, ℕ)
    (ht : t ∈ components n) :
    3 ≤ componentValue t ∧ componentValue t % 2 = 1 ∧ allowed (componentValue t) := by
  obtain ⟨p, i⟩ := t
  have hmem : p ∈ n.primeFactors := (Finset.mem_sigma.1 ht).1
  have hp := Nat.prime_of_mem_primeFactors hmem
  have hp2 : p ≠ 2 := by
    intro hp'
    have htwo : 2 ∣ n := hp' ▸ Nat.dvd_of_mem_primeFactors hmem
    exact (by simpa [Nat.odd_iff.1 hn] using Nat.mod_eq_zero_of_dvd htwo : False)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpow : p ≤ p ^ (2 ^ i) := Nat.le_self_pow (by positivity) _
  change 3 ≤ p ^ (2 ^ i) ∧ p ^ (2 ^ i) % 2 = 1 ∧ allowed (p ^ (2 ^ i))
  refine ⟨hp3.trans hpow, Nat.odd_iff.1 (hp.odd_of_ne_two hp2).pow, ?_⟩
  intro hm
  have hdvd := Nat.dvd_of_mod_eq_zero hm
  have h3 : 3 ∣ p := (show Nat.Prime 3 by decide).dvd_of_dvd_pow
    (dvd_trans (by decide : 3 ∣ 15) hdvd)
  have h5 : 5 ∣ p := (show Nat.Prime 5 by decide).dvd_of_dvd_pow
    (dvd_trans (by decide : 5 ∣ 15) hdvd)
  have hp3' := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).1 h3
  have hp5' := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).1 h5
  omega

private theorem components_card (n : ℕ) :
    (components n).card = ∑ p ∈ n.primeFactors, (n.factorization p).bitIndices.length := by
  simp [components, Finset.card_sigma, bits, List.toFinset_card_of_nodup Nat.bitIndices_nodup]

private theorem components_card_lower (n : ℕ) (hn : n ≠ 0) :
    n.primeFactors.card ≤ (components n).card := by
  rw [components, Finset.card_sigma, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have he := (Nat.Prime.dvd_iff_one_le_factorization hprime hn).1 (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero (by omega : n.factorization p ≠ 0)
  exact Finset.card_pos.2 ⟨i, List.mem_toFinset.2 (Nat.mem_bitIndices.2 hi)⟩

private theorem components_prod (n : ℕ) (hn : n ≠ 0) :
    (∏ t ∈ components n, componentValue t) = n := by
  rw [components, Finset.prod_sigma]
  refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization hn).symm
  apply Finset.prod_congr rfl
  intro p hp
  change (∏ i ∈ bits n p, p ^ (2 ^ i)) = p ^ n.factorization p
  rw [Finset.prod_pow_eq_pow_sum, bits, List.sum_toFinset _ Nat.bitIndices_nodup,
    Nat.sum_map_two_pow_bitIndices]

private theorem components_predProd (n : ℕ) :
    (∏ t ∈ components n, (componentValue t - 1)) = iphi n := by
  rw [components, Finset.prod_sigma, iphi]
  apply Finset.prod_congr rfl
  intro p hp
  change (∏ i ∈ bits n p, (p ^ (2 ^ i) - 1)) = _
  rw [← Finset.prod_filter]
  congr 1
  ext i
  simp only [bits, List.mem_toFinset, Nat.mem_bitIndices, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun hi => ⟨?_, hi⟩, And.right⟩
  have hpow := Nat.ge_two_pow_of_testBit hi
  have hidx := Nat.lt_two_pow_self (n := i)
  omega

theorem OMA.solution : OMA.R_oeis_a340088_R1_H2_R1.H1 := by
  intro n hn hcard hbits ha
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  let values := (components n).image componentValue
  let xs := values.sort
  have hlen : xs.length = (components n).card :=
    (Finset.length_sort (· ≤ ·)).trans (Finset.card_image_iff.2 (component_injective n))
  have hsorted : xs.Pairwise (· < ·) := (Finset.sortedLT_sort values).pairwise
  have hx (x : ℕ) (hx : x ∈ xs) : 3 ≤ x ∧ x % 2 = 1 ∧ allowed x := by
    change x ∈ values.sort at hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 ((Finset.mem_sort (· ≤ ·)).1 hx)
    exact component_admissible n hn t ht
  have hprods (f : ℕ → ℕ) : (xs.map f).prod = ∏ t ∈ components n, f (componentValue t) := by
    rw [← List.prod_toFinset f (Finset.sort_nodup _ _), Finset.sort_toFinset,
      Finset.prod_image (component_injective n)]
  have hprod : xs.prod = n := by simpa using (hprods id).trans (components_prod n hn0)
  have hpred : predProd xs = iphi n := (hprods _).trans (components_predProd n)
  have hlower : 2 ≤ xs.length := by
    rw [hlen]
    exact hcard.trans (components_card_lower n hn0)
  have hupper : xs.length ≤ 5 := by
    rw [hlen, components_card]
    exact hbits
  obtain ⟨k, hk⟩ := OMA.R_oeis_a340088_R1.iphi_dvd_of_a n ha
  apply no_small_solution xs k hlower hupper hsorted hx
  rw [hprod, hpred, Nat.mul_comm k, ← hk]
  omega
