import OMAStatements.S_oeis_a258333

open OMA.S_oeis_a258333

private def mass (k : ℕ) : ℕ := ∑ i ∈ Finset.range (k + 1), 2 ^ i

private theorem mass_succ (k : ℕ) : mass (k + 1) = mass k + 2 ^ (k + 1) := by
  exact Finset.sum_range_succ (fun i => 2 ^ i) (k + 1)

private theorem mass_add_one (k : ℕ) : mass k + 1 = 2 ^ (k + 1) := by
  induction k with
  | zero => norm_num [mass]
  | succ k ih =>
    rw [mass_succ, pow_succ (2 : ℕ) (k + 1)]
    omega

private theorem mass11 : mass 11 = 4095 := by
  have h := mass_add_one 11
  norm_num at h
  omega

private theorem mass12 : mass 12 = 8191 := by
  have h := mass_add_one 12
  norm_num at h
  omega

private theorem mass10 : mass 10 = 2047 := by
  have h := mass_add_one 10
  norm_num at h
  omega

private theorem sigma_pow (k : ℕ) : ArithmeticFunction.sigma 1 (2 ^ k) = mass k := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
  rfl

private theorem sigma_prime {p : ℕ} (hp : p.Prime) :
    ArithmeticFunction.sigma 1 p = p + 1 := by
  conv_lhs => rw [← pow_one p]
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ, add_comm]

private theorem sigma_one_prime (k : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    ArithmeticFunction.sigma 1 (2 ^ k * p) = mass k * (p + 1) := by
  have h : (2 ^ k).Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (fun hd => by
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega)).symm.pow_left k
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h, sigma_pow, sigma_prime hp]

private theorem sigma_two_primes (k : ℕ) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp2 : 2 < p) (hpq : p < q) :
    ArithmeticFunction.sigma 1 (2 ^ k * p * q) = mass k * (p + 1) * (q + 1) := by
  have h1 : (2 ^ k).Coprime q :=
    (hq.coprime_iff_not_dvd.mpr (fun hd => by
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega)).symm.pow_left k
  have h2 : p.Coprime q := (hq.coprime_iff_not_dvd.mpr (fun hd => by
    have := Nat.le_of_dvd hp.pos hd
    omega)).symm
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (h1.mul_left h2),
    sigma_one_prime k hp hp2, sigma_prime hq]

private theorem proper_sum {n : ℕ} (_hn : n ≠ 0) :
    (∑ d ∈ n.properDivisors, d) + n = ArithmeticFunction.sigma 1 n := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]

/-- Every integer up to the sum of the powers of two is a subset sum. -/
private theorem binary_sum (k x : ℕ) (hx : x ≤ mass k) :
    ∃ s : Finset ℕ, s ⊆ (2 ^ k).divisors ∧ (∑ d ∈ s, d) = x := by
  induction k generalizing x with
  | zero =>
    norm_num [mass] at hx
    interval_cases x
    · exact ⟨∅, Finset.empty_subset _, by simp⟩
    · exact ⟨{1}, by simp, by simp⟩
  | succ k ih =>
    have hsub : (2 ^ k : ℕ).divisors ⊆ (2 ^ (k + 1) : ℕ).divisors := by
      intro d hd
      rw [Nat.mem_divisors] at hd ⊢
      exact ⟨hd.1.trans (pow_dvd_pow 2 (by omega)), by positivity⟩
    by_cases he : x ≤ mass k
    · obtain ⟨s, hs, hv⟩ := ih x he
      exact ⟨s, hs.trans hsub, hv⟩
    · have hmass := mass_add_one k
      rw [mass_succ] at hx
      obtain ⟨s, hs, hv⟩ := ih (x - 2 ^ (k + 1)) (by omega)
      have hout : 2 ^ (k + 1) ∉ s := by
        intro hm
        have h := Nat.le_of_dvd (by positivity : 0 < 2 ^ k)
          (Nat.mem_divisors.mp (hs hm)).1
        rw [pow_succ] at h
        have : 0 < (2 : ℕ) ^ k := by positivity
        omega
      refine ⟨insert (2 ^ (k + 1)) s, ?_, ?_⟩
      · apply Finset.insert_subset_iff.mpr
        exact ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, by positivity⟩, hs.trans hsub⟩
      · rw [Finset.sum_insert hout, hv]
        omega

private def scale (c : ℕ) (hc : c ≠ 0) : ℕ ↪ ℕ :=
  ⟨(c * ·), fun _ _ h => mul_left_cancel₀ hc h⟩

private theorem sum_scale (c : ℕ) (hc : c ≠ 0) (s : Finset ℕ) :
    (∑ d ∈ s.map (scale c hc), d) = c * (∑ d ∈ s, d) := by
  rw [Finset.sum_map, Finset.mul_sum]
  rfl

private theorem represent {k p q x y : ℕ}
    (hp : 2 ^ k < p) (hq : p < q) (hqPrime : q.Prime)
    (hx : x ≤ mass k) (hy : y ≤ mass k) :
    ∃ s : Finset ℕ, s ⊆ (2 ^ k * p * q).properDivisors ∧ q ∉ s ∧
      (∑ d ∈ s, d) = x + p * y := by
  obtain ⟨s, hs, hxs⟩ := binary_sum k x hx
  obtain ⟨t, ht, hyt⟩ := binary_sum k y hy
  have hp0 : p ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hp)
  have hq1 : 1 < q := hqPrime.one_lt
  let T := t.map (scale p hp0)
  have hsle {d : ℕ} (hd : d ∈ s) : d ≤ 2 ^ k :=
    Nat.le_of_dvd (by positivity) (Nat.mem_divisors.mp (hs hd)).1
  have hds {d : ℕ} (hd : d ∈ s) : d ∣ 2 ^ k * p :=
    (Nat.mem_divisors.mp (hs hd)).1.trans ⟨p, rfl⟩
  have hdt {d : ℕ} (hd : d ∈ T) : d ∣ 2 ^ k * p := by
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hd
    change p * e ∣ 2 ^ k * p
    rw [Nat.mul_comm (2 ^ k) p]
    exact mul_dvd_mul_left p (Nat.mem_divisors.mp (ht he)).1
  have hproper {d : ℕ} (hd : d ∣ 2 ^ k * p) :
      d ∈ (2 ^ k * p * q).properDivisors := by
    apply Nat.mem_properDivisors.mpr
    refine ⟨hd.trans ⟨q, rfl⟩, ?_⟩
    exact (Nat.le_of_dvd (by positivity) hd).trans_lt
      (by simpa using Nat.mul_lt_mul_of_pos_left hq1 (by positivity : 0 < 2 ^ k * p))
  have hdis : Disjoint s T := by
    refine Finset.disjoint_left.mpr fun d hd hdt' => ?_
    obtain ⟨e, he, hde⟩ := Finset.mem_map.mp hdt'
    have he0 : 0 < e := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (ht he)).1 (by positivity)
    have hh : p ≤ p * e := by simpa using Nat.mul_le_mul_left p he0
    change p * e = d at hde
    have := hsle hd
    omega
  have hqnot : ¬q ∣ 2 ^ k * p := by
    rintro hd
    rcases hqPrime.dvd_mul.mp hd with hd | hd
    · have := Nat.le_of_dvd (by positivity : 0 < 2 ^ k) hd
      omega
    · have := Nat.le_of_dvd (by omega : 0 < p) hd
      omega
  refine ⟨s ∪ T, ?_, ?_, ?_⟩
  · intro d hd
    exact (Finset.mem_union.mp hd).elim (fun h => hproper (hds h)) (fun h => hproper (hdt h))
  · intro hm
    exact hqnot ((Finset.mem_union.mp hm).elim hds hdt)
  · rw [Finset.sum_union hdis, hxs]
    change x + (∑ d ∈ t.map (scale p hp0), d) = _
    rw [sum_scale, hyt]

/-- Complementation exchanges a subset sum equal to the number and one equal to its excess. -/
private theorem not_representation {n δ : ℕ} (hw : Weird n)
    (he : (∑ d ∈ n.properDivisors, d) = n + δ)
    (s : Finset ℕ) (hs : s ⊆ n.properDivisors) :
    (∑ d ∈ s, d) ≠ δ := by
  intro h
  apply hw.2 (n.properDivisors \ s) Finset.sdiff_subset
  have hh := Finset.sum_sdiff (f := fun d : ℕ => d) hs
  omega

private theorem prime_factor_split {p m d : ℕ} (hp : p.Prime) (hd : d ∣ m * p) :
    d ∣ m ∨ ∃ e : ℕ, e ∣ m ∧ d = e * p := by
  obtain ⟨a, ha⟩ := hd
  have hpd : p ∣ d * a := ⟨m, by rw [← ha, mul_comm]⟩
  rcases hp.dvd_mul.mp hpd with ⟨e, he⟩ | ⟨e, he⟩
  · right
    refine ⟨e, ⟨a, ?_⟩, by simpa [mul_comm] using he⟩
    apply mul_right_cancel₀ hp.ne_zero
    calc
      m * p = d * a := ha
      _ = (e * a) * p := by rw [he]; ring
  · left
    refine ⟨e, ?_⟩
    apply mul_right_cancel₀ hp.ne_zero
    calc
      m * p = d * a := ha
      _ = (d * e) * p := by rw [he]; ring

private theorem not_weird_of_dvd {d n : ℕ} (hdn : d ∣ n) (hn : n ≠ 0)
    (hdef : ArithmeticFunction.sigma 1 n ≤ 2 * n) : ¬ Weird d := by
  obtain ⟨t, rfl⟩ := hdn
  have ht : t ≠ 0 := by intro he; simp [he] at hn
  intro hw
  have hsub : d.properDivisors.map (scale t ht) ⊆ (d * t).properDivisors := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨had, hlt⟩ := Nat.mem_properDivisors.mp ha
    change t * a ∈ (d * t).properDivisors
    rw [mul_comm d t]
    exact Nat.mem_properDivisors.mpr
      ⟨mul_dvd_mul_left t had, Nat.mul_lt_mul_of_pos_left hlt (Nat.pos_of_ne_zero ht)⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => x)
    hsub (by intros; omega)
  rw [sum_scale] at hle
  have hgt := Nat.mul_lt_mul_of_pos_left hw.1 (Nat.pos_of_ne_zero ht)
  rw [mul_comm t d] at hgt
  have hsig := proper_sum hn
  omega

private theorem p11 : Nat.Prime 4099 := by norm_num
private theorem p12 : Nat.Prime 8209 := by norm_num

private theorem primitive11 {q : ℕ} (hq : q.Prime) (hqp : 4099 < q)
    (hw : Weird (2 ^ 11 * 4099 * q)) : PrimitiveWeird (2 ^ 11 * 4099 * q) := by
  refine ⟨hw, fun d hd => ?_⟩
  have hA : ArithmeticFunction.sigma 1 (2 ^ 11 * 4099) ≤ 2 * (2 ^ 11 * 4099) := by
    rw [sigma_one_prime 11 p11 (by decide), mass11]
    decide
  have hB : ArithmeticFunction.sigma 1 (2 ^ 11 * q) ≤ 2 * (2 ^ 11 * q) := by
    rw [sigma_one_prime 11 hq (by omega), mass11]
    norm_num
    omega
  have hC : ArithmeticFunction.sigma 1 (2 ^ 10 * 4099 * q) ≤ 2 * (2 ^ 10 * 4099 * q) := by
    rw [sigma_two_primes 10 p11 hq (by decide) hqp, mass10]
    norm_num
    omega
  obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
  rcases prime_factor_split hq hdvd with ha | ⟨e, he, rfl⟩
  · exact not_weird_of_dvd ha (by decide) hA
  rcases prime_factor_split p11 he with hb | ⟨b, hb, rfl⟩
  · exact not_weird_of_dvd (mul_dvd_mul_right hb q) (by positivity) hB
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hb
  have hi10 : i ≤ 10 := by
    by_contra h
    have hh : i = 11 := by omega
    subst i
    exact (lt_irrefl _) hlt
  exact not_weird_of_dvd
    (mul_dvd_mul_right (mul_dvd_mul_right (pow_dvd_pow 2 hi10) 4099) q)
    (by positivity) hC

private theorem sum11 {q : ℕ} (hq : q.Prime) (hqp : 4099 < q) :
    (∑ d ∈ (2 ^ 11 * 4099 * q).properDivisors, d) +
      2 ^ 11 * 4099 * q = 4095 * 4100 * (q + 1) := by
  rw [← mass11, ← sigma_two_primes 11 p11 hq (by decide) hqp]
  exact proper_sum (by positivity)

private theorem sum12 {q : ℕ} (hq : q.Prime) (hqp : 8209 < q) :
    (∑ d ∈ (2 ^ 12 * 8209 * q).properDivisors, d) +
      2 ^ 12 * 8209 * q = 8191 * 8210 * (q + 1) := by
  rw [← mass12, ← sigma_two_primes 12 p12 hq (by decide) hqp]
  exact proper_sum (by positivity)

private theorem weird11 {q : ℕ} (hq : q.Prime) (hqp : 4099 < q)
    (hpos : 0 < 16789500 - 4 * q) (hsmall : 16789500 - 4 * q < q)
    (hrem : 4095 < (16789500 - 4 * q) % 4099) :
    Weird (2 ^ 11 * 4099 * q) := by
  let n := 2 ^ 11 * 4099 * q
  let δ := 16789500 - 4 * q
  have ht := sum11 hq hqp
  have hδ : (∑ d ∈ n.properDivisors, d) = n + δ := by
    dsimp [n, δ]
    norm_num at ht ⊢
    omega
  have hlt : n < ∑ d ∈ n.properDivisors, d := by omega
  refine ⟨hlt, fun t ht htSum => ?_⟩
  let s := n.properDivisors \ t
  have hsSub : s ⊆ n.properDivisors := Finset.sdiff_subset
  have hs : (∑ d ∈ s, d) = δ := by
    have h := Finset.sum_sdiff (f := fun d : ℕ => d) ht
    change (∑ d ∈ s, d) + _ = _ at h
    omega
  let u := s.filter (fun d => ¬4099 ∣ d)
  have huSub : u ⊆ s := Finset.filter_subset _ _
  have huPow : u ⊆ (2 ^ 11 : ℕ).divisors := by
    intro d hd
    obtain ⟨hdS, hdp⟩ := Finset.mem_filter.mp hd
    have hdV := Nat.mem_properDivisors.mp (hsSub hdS)
    have hdle : d ≤ δ := by
      rw [← hs]
      exact Finset.single_le_sum (f := fun x : ℕ => x) (by intros; omega) hdS
    have hdsmall : d < q := hdle.trans_lt hsmall
    rcases prime_factor_split hq hdV.1 with h | ⟨e, he, hde⟩
    · rcases prime_factor_split p11 h with he | ⟨e, he, hde⟩
      · exact Nat.mem_divisors.mpr ⟨he, by decide⟩
      · exact (hdp ⟨e, hde.trans (mul_comm _ _)⟩).elim
    · have hdiv : q ∣ d := ⟨e, hde.trans (mul_comm _ _)⟩
      exact (not_le_of_gt hdsmall (Nat.le_of_dvd (Nat.pos_of_mem_properDivisors (hsSub hdS)) hdiv)).elim
  have hule : (∑ d ∈ u, d) ≤ 4095 := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => x)
      huPow (by intros; omega)
    rw [← ArithmeticFunction.sigma_one_apply, sigma_pow, mass11] at h
    exact h
  have hdiv : 4099 ∣ (∑ d ∈ s \ u, d) := by
    apply Finset.dvd_sum
    intro d hd
    rcases Finset.mem_sdiff.mp hd with ⟨hds, hdu⟩
    by_contra hn
    exact hdu (Finset.mem_filter.mpr ⟨hds, hn⟩)
  obtain ⟨v, hv⟩ := hdiv
  have hp := Finset.sum_sdiff (f := fun d : ℕ => d) huSub
  rw [hv, hs] at hp
  change 4095 < δ % 4099 at hrem
  omega

/-- Exclude the two subset sums using the blocks of divisors with at most one copy of `q`. -/
private theorem upper_conditions {q : ℕ} (hq : q.Prime) (hqp : 8209 < q)
    (hw : Weird (2 ^ 12 * 8209 * q)) :
    q ≤ 3736006 ∧ 0 < 67248110 - 18 * q ∧
      8191 < (67248110 - 18 * q) % 8209 ∧
      (67248110 - 18 * q < q ∨ 8191 < (67248110 - 18 * q - q) % 8209) := by
  let n := 2 ^ 12 * 8209 * q
  let δ := 67248110 - 18 * q
  have ht := sum12 hq hqp
  have hpos := hw.1
  change n < _ at hpos
  have hδ : (∑ d ∈ n.properDivisors, d) = n + δ := by
    dsimp [n, δ] at *
    omega
  have hposδ : 0 < δ := by omega
  have hmake (a : ℕ) (ha : a ≤ δ) (hr : a % 8209 ≤ 8191) :
      ∃ s : Finset ℕ, s ⊆ n.properDivisors ∧ q ∉ s ∧ (∑ d ∈ s, d) = a := by
    have hd : a / 8209 ≤ 8191 := by dsimp [δ] at ha; omega
    obtain ⟨s, hsub, hqout, hsum⟩ := represent (k := 12) (p := 8209)
      (by decide) hqp hq (x := a % 8209) (y := a / 8209) (by simpa [mass12] using hr)
      (by simpa [mass12] using hd)
    exact ⟨s, hsub, hqout, hsum.trans (Nat.mod_add_div a 8209)⟩
  refine ⟨by dsimp [δ] at hposδ; omega, hposδ, ?_, ?_⟩
  · by_contra hh
    obtain ⟨s, hsub, _, hsum⟩ := hmake δ le_rfl (by omega)
    exact not_representation hw hδ s hsub hsum
  · change δ < q ∨ 8191 < (δ - q) % 8209
    by_cases hh : δ < q
    · exact Or.inl hh
    right
    by_contra hh'
    obtain ⟨s, hsub, hqout, hsum⟩ := hmake (δ - q) (by omega) (by omega)
    have hqIn : q ∈ n.properDivisors := by
      apply Nat.mem_properDivisors.mpr
      refine ⟨⟨2 ^ 12 * 8209, by simp [n, Nat.mul_comm]⟩, ?_⟩
      dsimp [n]
      omega
    apply not_representation hw hδ (insert q s) (Finset.insert_subset_iff.mpr ⟨hqIn, hsub⟩)
    rw [Finset.sum_insert hqout, hsum]
    omega

private def lowerWitnesses : Finset ℕ :=
  {3368353, 3387823, 3417541, 3448283, 3486199, 3497471, 3507719, 3515917, 3532313,
   3589699, 3595847, 3650159, 3674753, 3677827, 3679877, 3712669, 3732139, 3751609,
   3756733, 3773129, 3778253, 3792599, 3797723, 3817193, 3822317, 3827441}

private def upperWitnesses : Finset ℕ :=
  {3541271, 3545831, 3556321, 3557689, 3606487, 3608767, 3610591, 3637043, 3639323,
   3641147, 3642971, 3643883, 3644339, 3654829, 3655741, 3658021, 3658477, 3687209,
   3690857, 3691313, 3692681, 3703171, 3705451, 3706819, 3708643}

private theorem lower_certificate :
    ∀ q ∈ lowerWitnesses, 4099 < q ∧ q.Prime ∧
      0 < 16789500 - 4 * q ∧ 16789500 - 4 * q < q ∧
      4095 < (16789500 - 4 * q) % 4099 := by
  intro q hq
  simp only [lowerWitnesses, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- Enumerate quotient and residue indices after the first subset-sum exclusion. -/
private def upperCandidate (m : Fin 25) (j : Fin 17) : ℕ :=
  8209 * (431 + m.val) + (7753 * (j.val + 1) + 8208) % 8209

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem upper_certificate (m : Fin 25) (j : Fin 17) :
    let q := upperCandidate m j
    3539374 < q → q ≤ 3736006 →
    q ∈ upperWitnesses ∨ Nat.minFac q < q := by
  revert m j
  decide +kernel

private theorem upper_subset : slice 12 8209 ⊆ (↑upperWitnesses : Set ℕ) := by
  intro q h
  change 8209 < q ∧ q.Prime ∧ PrimitiveWeird (2 ^ 12 * 8209 * q) at h
  obtain ⟨hqp, hq, hw⟩ := h
  obtain ⟨hbound, hpos, hrem, hlast⟩ := upper_conditions hq hqp hw.1
  let δ := 67248110 - 18 * q
  let r := (18 * (q + 1)) % 8209
  change 0 < δ at hpos
  have htotal : δ + 18 * (q + 1) = 8209 * 8192 := by
    dsimp [δ]
    omega
  have hrlt : r < 8209 := Nat.mod_lt _ (by decide)
  have hdlt : δ % 8209 < 8209 := Nat.mod_lt _ (by decide)
  have hzero : (δ % 8209 + r) % 8209 = 0 := by
    dsimp [r]
    rw [← Nat.add_mod, htotal]
  change 8191 < δ % 8209 at hrem
  have hsumEq : δ % 8209 + r = 8209 := by
    have hdiv := Nat.mod_add_div (δ % 8209 + r) 8209
    rw [hzero, zero_add] at hdiv
    have hdivlt : (δ % 8209 + r) / 8209 < 2 :=
      (Nat.div_lt_iff_lt_mul (by decide)).2 (by omega)
    have hdivne : (δ % 8209 + r) / 8209 ≠ 0 := by
      intro hz
      rw [hz] at hdiv
      omega
    have hq1 : (δ % 8209 + r) / 8209 = 1 := by omega
    rw [hq1, mul_one] at hdiv
    exact hdiv.symm
  have hrlo : 1 ≤ r := by omega
  have hrhi : r ≤ 17 := by omega
  have hsmall : δ < q := by
    rcases hlast with hh | hh
    · exact hh
    change 8191 < (δ - q) % 8209 at hh
    by_contra hlarge
    have hsum : (δ - q) + q = δ := Nat.sub_add_cancel (by omega)
    have hsumMod : (((δ - q) % 8209) + q % 8209) % 8209 = δ % 8209 := by
      rw [← Nat.add_mod, hsum]
    have hqrem : q % 8209 < 8209 := Nat.mod_lt _ (by decide)
    have hdrem : (δ - q) % 8209 < 8209 := Nat.mod_lt _ (by decide)
    have hnear : q % 8209 ≤ 16 ∨ 8193 ≤ q % 8209 := by
      have hdv := Nat.mod_add_div ((δ - q) % 8209 + q % 8209) 8209
      rw [hsumMod] at hdv
      by_cases hz : ((δ - q) % 8209 + q % 8209) / 8209 = 0
      · rw [hz] at hdv
        exact Or.inl (by omega)
      · have hp : 1 ≤ ((δ - q) % 8209 + q % 8209) / 8209 := by omega
        have := Nat.mul_le_mul_left 8209 hp
        exact Or.inr (by omega)
    have hre : r = (18 * (q % 8209 + 1)) % 8209 := by
      have hqeq : q ≡ q % 8209 [MOD 8209] := (Nat.mod_mod _ _).symm
      exact (hqeq.add_right 1).mul_left 18
    rcases hnear with hnear | hnear
    · rw [Nat.mod_eq_of_lt (by omega)] at hre
      omega
    · have hv := Nat.mod_add_div (18 * (q % 8209 + 1)) 8209
      rw [← hre] at hv
      have hlow : 17 * 8209 + 17 < 18 * (q % 8209 + 1) := by omega
      have hhigh : 18 * (q % 8209 + 1) ≤ 18 * 8209 := by omega
      have hd17 : 17 ≤ (18 * (q % 8209 + 1)) / 8209 :=
        (Nat.le_div_iff_mul_le (by decide)).2 (by omega)
      have hd19 : (18 * (q % 8209 + 1)) / 8209 < 19 :=
        (Nat.div_lt_iff_lt_mul (by decide)).2 (by omega)
      by_cases hd : (18 * (q % 8209 + 1)) / 8209 = 17
      · rw [hd] at hv
        omega
      · have hd18 : (18 * (q % 8209 + 1)) / 8209 = 18 := by omega
        rw [hd18] at hv
        omega
  have hfloor : 3539374 < q := by dsimp [δ] at hsmall; omega
  have hinv : (7753 * (18 * (q + 1))) % 8209 = (7753 * r) % 8209 := by
    apply Nat.ModEq.mul_left 7753
    exact (Nat.mod_mod _ _).symm
  have heq : 7753 * (18 * (q + 1)) = (q + 1) + 8209 * (17 * (q + 1)) := by ring
  rw [heq, Nat.add_mul_mod_self_left] at hinv
  have hshift : q % 8209 = (7753 * r + 8208) % 8209 := by
    have hshift' : (q + 1 + 8208) % 8209 = (7753 * r + 8208) % 8209 :=
      Nat.ModEq.add_right 8208 hinv
    rw [show q + 1 + 8208 = q + 8209 * 1 by omega, Nat.add_mul_mod_self_left] at hshift'
    exact hshift'
  let m : Fin 25 := ⟨q / 8209 - 431, by omega⟩
  have hm : 431 + m.val = q / 8209 := by change 431 + (q / 8209 - 431) = _; omega
  let j : Fin 17 := ⟨r - 1, by omega⟩
  have hj : j.val + 1 = r := by change r - 1 + 1 = r; omega
  have hqEq : upperCandidate m j = q := by
    unfold upperCandidate
    rw [hm, hj, ← hshift, add_comm]
    exact Nat.mod_add_div q 8209
  have hc := upper_certificate m j
  change 3539374 < upperCandidate m j → _ at hc
  rw [hqEq] at hc
  rcases hc hfloor hbound with hmem | hsmall
  · exact hmem
  · rw [hq.minFac_eq] at hsmall
    omega

private theorem lower_subset : (↑lowerWitnesses : Set ℕ) ⊆ slice 11 4099 := by
  intro q hq
  obtain ⟨hqp, hprime, hpos, hsmall, hrem⟩ := lower_certificate q hq
  exact ⟨hqp, hprime, primitive11 hprime hqp (weird11 hprime hqp hpos hsmall hrem)⟩

private theorem finite11 : (slice 11 4099).Finite := by
  apply (Set.finite_Iic 4197374).subset
  intro q hq
  change 4099 < q ∧ q.Prime ∧ PrimitiveWeird (2 ^ 11 * 4099 * q) at hq
  obtain ⟨hqp, hprime, hw⟩ := hq
  have ht := sum11 hprime hqp
  have ha := hw.1.1
  norm_num at ht ha
  change q ≤ 4197374
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a258333.main := by
  have hn11 : NextPrimeAbove (2 ^ (11 + 1)) 4099 := by
    refine ⟨by decide, p11, ?_⟩
    intro r h1 h2
    norm_num at h1
    interval_cases r <;> norm_num
  have hn12 : NextPrimeAbove (2 ^ (12 + 1)) 8209 := by
    refine ⟨by decide, p12, ?_⟩
    intro r h1 h2
    norm_num at h1
    interval_cases r <;> norm_num
  have hf12 : (slice 12 8209).Finite := upperWitnesses.finite_toSet.subset upper_subset
  have hl := Set.ncard_le_ncard lower_subset finite11
  have hu := Set.ncard_le_ncard upper_subset upperWitnesses.finite_toSet
  rw [Set.ncard_coe_finset] at hl hu
  have hL : lowerWitnesses.card = 26 := by decide +kernel
  have hU : upperWitnesses.card = 25 := by decide +kernel
  exact ⟨hn11, hn12, finite11, hf12, by omega⟩
