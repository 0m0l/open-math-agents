import OMAReductions.R_OeisA67720_prime_add_one_of_a_R2

theorem L1 : ∀ k p q : ℕ, p.Prime → q.Prime → p < q → k ^ 2 + 1 = p * q → (k ^ 2 + 1).totient = k * (k + 1).totient → ∃ d x y : ℕ, (k + 1).totient + d = k ∧ p = x + 1 ∧ q = y + 1 ∧ 0 < x ∧ x < k ∧ x + y = k * d ∧ x * y + k * d = k ^ 2 := by
  intro k p q hp hq hpq hprod htot
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hk : 0 < k := by
    by_contra! hn
    have hz : k = 0 := by omega
    have hone : 1 = p * q := by simpa [hz] using hprod
    have hfour : 2 * 2 ≤ p * q := Nat.mul_le_mul hp2 hq2
    omega
  have hpk : p ≤ k := by
    by_contra! hn
    have hmul : (k + 1) * (k + 1) ≤ p * q :=
      Nat.mul_le_mul (by omega) (by omega)
    rw [← hprod] at hmul
    nlinarith only [hmul, hk]
  have hne : p ≠ q := ne_of_lt hpq
  have hcop : p.Coprime q := by
    first
    | exact (Nat.coprime_primes hp hq).2 hne
    | exact?
  rw [hprod, Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq] at htot
  let x := p - 1
  let y := q - 1
  let d := k - (k + 1).totient
  have hpx : p = x + 1 := by
    dsimp [x]
    omega
  have hqy : q = y + 1 := by
    dsimp [y]
    omega
  have hxpos : 0 < x := by omega
  have hxlt : x < k := by omega
  have hlt : (k + 1).totient < k + 1 := by
    apply Nat.totient_lt <;> omega
  have hsum : (k + 1).totient + d = k := by
    dsimp [d]
    omega
  have hxy : x * y = k * (k + 1).totient := htot
  have hscaled : k * (k + 1).totient + k * d = k ^ 2 := by
    simpa only [Nat.mul_add, pow_two] using congrArg (fun n : ℕ => k * n) hsum
  have hlast : x * y + k * d = k ^ 2 := by
    simpa only [hxy] using hscaled
  have hexpand : x * y + (x + y) + 1 = k ^ 2 + 1 := by
    calc
      x * y + (x + y) + 1 = (x + 1) * (y + 1) := by ring
      _ = p * q := congrArg₂ Nat.mul hpx.symm hqy.symm
      _ = k ^ 2 + 1 := hprod.symm
  have hadd : x + y = k * d := by omega
  exact ⟨d, x, y, hsum, hpx, hqy, hxpos, hxlt, hadd, hlast⟩

theorem L2 : ∀ k d x y : ℕ, 0 < x → x < k → x + y = k * d → x * y + k * d = k ^ 2 → ∃ t : ℕ, 0 < t ∧ k * t = x ^ 2 ∧ (x + 1) * d = k + t := by
  intro k d x y hx hxk hsum hprod
  have hk : 0 < k := lt_trans hx hxk
  have hm := congrArg (fun n : ℕ => x * n) hsum
  change x * (x + y) = x * (k * d) at hm
  have hpoly : k ^ 2 + x ^ 2 = k * ((x + 1) * d) := by
    calc
      k ^ 2 + x ^ 2 = x * (x + y) + k * d := by
        rw [← hprod] <;> ring
      _ = k * ((x + 1) * d) := by
        rw [hm] <;> ring
  have hsq : k ∣ k ^ 2 := ⟨k, by ring⟩
  have hdiv : k ∣ k ^ 2 + x ^ 2 := ⟨(x + 1) * d, hpoly⟩
  have hxdiv : k ∣ x ^ 2 := by
    first
    | exact (Nat.dvd_add_iff_left hsq).mp hdiv
    | exact (Nat.dvd_add_iff_right hsq).mp hdiv
    | have h := Nat.dvd_sub hdiv hsq
      convert h using 1 <;> omega
  obtain ⟨t, ht⟩ := hxdiv
  have htpos : 0 < t := by
    by_contra hn
    have ht0 : t = 0 := by omega
    have hz : x ^ 2 = 0 := by simpa [ht0] using ht
    have hx2 : 0 < x ^ 2 := by positivity
    omega
  refine ⟨t, htpos, ht.symm, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hk
  calc
    k * ((x + 1) * d) = k ^ 2 + x ^ 2 := hpoly.symm
    _ = k * (k + t) := by
      rw [ht] <;> ring

theorem L3 : ∀ n : ℕ, 2 ≤ n → ¬ n.Prime → ∃ r m : ℕ, r.Prime ∧ n = r * m ∧ r ≤ m := by
  intro n hn hnp
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  obtain ⟨m, hm⟩ := hrd
  have hm2 : 2 ≤ m := by
    by_contra h
    have h01 : m = 0 ∨ m = 1 := by omega
    rcases h01 with h0 | h1
    · have hn0 : n = 0 := by simpa only [h0, Nat.mul_zero] using hm
      omega
    · have he : n = r := by simpa only [h1, Nat.mul_one] using hm
      exact hnp (he.symm ▸ hr)
  by_cases hle : r ≤ m
  · exact ⟨r, m, hr, hm, hle⟩
  · obtain ⟨s, hs, hsd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    have hsm : s ≤ m := Nat.le_of_dvd (by omega) hsd
    obtain ⟨a, hma⟩ := hsd
    have ha : 1 ≤ a := by
      by_contra h
      have ha0 : a = 0 := by omega
      have hm0 : m = 0 := by simpa only [ha0, Nat.mul_zero] using hma
      omega
    have hra : r ≤ r * a := by
      simpa only [Nat.mul_one] using (Nat.mul_le_mul_left r ha)
    refine ⟨s, r * a, hs, ?_, ?_⟩
    · rw [hm, hma, mul_left_comm r s a]
    · omega

theorem L4 : ∀ r m : ℕ, r.Prime → 0 < m → (r * m).totient ≤ (r - 1) * m := by
  intro r m hr hm
  let n := r * m
  change n.totient ≤ (r - 1) * m
  have hn : 0 < n := Nat.mul_pos hr.pos hm
  have hd : r ∣ n := ⟨m, rfl⟩
  have hmem : r ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hr, hd, Nat.ne_of_gt hn⟩
  let P := (n.primeFactors.erase r).prod (fun s => s)
  let Q := (n.primeFactors.erase r).prod (fun s => s - 1)
  have hP : r * P = n.primeFactors.prod (fun s => s) := by
    dsimp only [P]
    exact Finset.mul_prod_erase n.primeFactors (fun s : ℕ => s) hmem
  have hQ : (r - 1) * Q = n.primeFactors.prod (fun s => s - 1) := by
    dsimp only [Q]
    exact Finset.mul_prod_erase n.primeFactors (fun s : ℕ => s - 1) hmem
  have hQP : Q ≤ P := by
    dsimp only [P, Q]
    exact Finset.prod_le_prod' (fun s _ => Nat.sub_le s 1)
  have hPpos : 0 < P := by
    dsimp only [P]
    apply Finset.prod_pos
    intro s hs
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hs)).pos
  have hmul : n.totient * (r * P) ≤ ((r - 1) * m) * (r * P) := by
    calc
      n.totient * (r * P) = n * ((r - 1) * Q) := by
        rw [hP, hQ]
        exact Nat.totient_mul_prod_primeFactors n
      _ ≤ n * ((r - 1) * P) :=
        Nat.mul_le_mul_left n (Nat.mul_le_mul_left (r - 1) hQP)
      _ = ((r - 1) * m) * (r * P) := by
        dsimp only [n]
        ring
  by_contra! hlt
  exact (not_lt_of_ge hmul)
    (mul_lt_mul_of_pos_right hlt (Nat.mul_pos hr.pos hPpos))

theorem L5 : ∀ k p q r m x t : ℕ, p.Prime → q.Prime → p < q → r.Prime → k ^ 2 + 1 = p * q → k + 1 = r * m → p = x + 1 → x < k → 0 < t → k * t = x ^ 2 → 3 ≤ r := by
  intro k p q r m x t hp hq hpq hr hprod hkm hpx hx ht hkt
  by_contra h
  have hr2 := hr.two_le
  have hre : r = 2 := by omega
  subst r
  have hm : 0 < m := by omega
  have hkodd : k = 2 * (m - 1) + 1 := by omega
  have hd : 2 ∣ k ^ 2 + 1 := by
    refine ⟨2 * (m - 1) ^ 2 + 2 * (m - 1) + 1, ?_⟩
    rw [hkodd]
    ring
  rw [hprod] at hd
  have hp2 : p = 2 := by
    rcases Nat.prime_two.dvd_mul.mp hd with hdp | hdq
    · have hp' := (Nat.dvd_prime hp).mp hdp
      omega
    · have hq' := (Nat.dvd_prime hq).mp hdq
      have hp' := hp.two_le
      omega
  have hx1 : x = 1 := by omega
  have hkt1 : k * t = 1 := by simpa [hx1] using hkt
  have ht1 : 1 ≤ t := by omega
  have hkle : k ≤ k * t := by
    simpa only [Nat.mul_one] using (Nat.mul_le_mul_left k ht1)
  omega

theorem L6 : ∀ k r m x t : ℕ, 3 ≤ r → r ≤ m → k + 1 = r * m → 0 < x → x < k → 0 < t → k * t = x ^ 2 → r + 1 ≤ x ∧ t < x := by
  intro k r m x t hr hrm hkm hx hxk ht hkt
  have hkx : k ≤ x ^ 2 := by
    calc
      k = k * 1 := (Nat.mul_one k).symm
      _ ≤ k * t := Nat.mul_le_mul_left k (by omega)
      _ = x ^ 2 := hkt
  have hrk : r ^ 2 ≤ k + 1 := by
    calc
      r ^ 2 = r * r := pow_two r
      _ ≤ r * m := Nat.mul_le_mul_left r hrm
      _ = k + 1 := hkm.symm
  have hrx : r ≤ x := by
    by_contra hn
    have hs : x + 1 ≤ r := by omega
    have hsquares : (x + 1) ^ 2 ≤ r ^ 2 := by
      simpa only [pow_two] using (Nat.mul_le_mul hs hs)
    have hstep : x ^ 2 + 1 < (x + 1) ^ 2 := by
      simp only [pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
    omega
  constructor
  · by_contra hn
    have he : x = r := by omega
    have htr : k * t = r ^ 2 := by simpa only [he] using hkt
    have htone : t = 1 := by
      by_contra hne
      have htwo : k * 2 ≤ r ^ 2 := by
        rw [← htr]
        exact Nat.mul_le_mul_left k (by omega)
      omega
    have hkr : k = r ^ 2 := by
      simpa only [htone, Nat.mul_one] using htr
    have hm : r + 1 ≤ m := by
      by_contra hnot
      have hmr : m = r := by omega
      have heq : k + 1 = k := by
        calc
          k + 1 = r * m := hkm
          _ = r ^ 2 := by rw [hmr, pow_two]
          _ = k := hkr.symm
      omega
    have hmul := Nat.mul_le_mul_left r hm
    rw [Nat.mul_add, Nat.mul_one, ← pow_two, ← hkr, ← hkm] at hmul
    omega
  · by_contra hn
    have hle : k * x ≤ x ^ 2 := by
      rw [← hkt]
      exact Nat.mul_le_mul_left k (by omega)
    have hlt : x ^ 2 < k * x := by
      rw [pow_two]
      exact mul_lt_mul_of_pos_right hxk hx
    exact (not_lt_of_ge hle) hlt

theorem L7 : ∀ k r d x t : ℕ, 3 ≤ r → r ≤ d + 1 → k + 1 ≤ r * (d + 1) → r + 1 ≤ x → t < x → (x + 1) * d = k + t → (x + 1).Prime → x = r + 1 := by
  intro k r d x t hr hrd hk hx ht heq hp
  by_contra hne
  obtain ⟨z, hz⟩ : ∃ z : ℕ, x = r + 2 + z :=
    ⟨x - (r + 2), by omega⟩
  have hk' : k + 1 ≤ r * d + r := by
    simpa only [Nat.mul_add, Nat.mul_one] using hk
  have hprod : (x + 1) * d = r * d + (3 * d + d * z) := by
    rw [hz]
    ring
  have hbound : 3 * d + d * z ≤ 2 * r + z := by omega
  have hd : 2 ≤ d := by omega
  have hmul : 2 * z ≤ d * z := Nat.mul_le_mul_right z hd
  have hrz : r + z ≤ 3 := by omega
  have h6 : x + 1 = 6 := by omega
  rw [h6] at hp
  have hn : ¬ Nat.Prime 6 := by norm_num <;> decide
  exact hn hp

theorem L8 : ∀ k r m d t : ℕ, 3 ≤ r → r ≤ m → m ≤ d + 1 → k + 1 = r * m → k * t = (r + 1) ^ 2 → (r + 2) * d = k + t → k = 8 := by
  intro k r m d t hr hrm hmd hk hkt hd
  have hsq : r ^ 2 ≤ k + 1 := by
    rw [hk, pow_two]
    exact Nat.mul_le_mul_left r hrm
  have hupper : k + 1 ≤ r * (d + 1) := by
    rw [hk]
    exact Nat.mul_le_mul_left r hmd
  have hdt : 2 * d + 1 ≤ r + t := by
    rw [Nat.mul_add, Nat.mul_one] at hupper
    rw [Nat.add_mul] at hd
    omega
  have ht : 2 ≤ t := by omega
  have hbound : 2 * k ≤ (r + 1) ^ 2 := calc
    2 * k = k * 2 := Nat.mul_comm _ _
    _ ≤ k * t := Nat.mul_le_mul_left k ht
    _ = (r + 1) ^ 2 := hkt
  have hr3 : r = 3 := by
    by_contra hne
    have hr4 : 4 ≤ r := by omega
    have hfour : 4 * r ≤ r ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right r hr4
    have hexpand : (r + 1) ^ 2 = r ^ 2 + 2 * r + 1 := by ring
    rw [hexpand] at hbound
    omega
  subst r
  norm_num at hsq hbound
  omega

theorem L9 : ∀ k p q : ℕ, p.Prime → q.Prime → p < q → k ^ 2 + 1 = p * q → (k ^ 2 + 1).totient = k * (k + 1).totient → k ≠ 8 → (k + 1).Prime := by
  intro k p q hp hq hpq hprod heq hk8
  by_contra hcomp
  obtain ⟨d, x, y, hd, hpx, _, hx, hxk, hxy, hmul⟩ :=
    L1 k p q hp hq hpq hprod heq
  obtain ⟨t, ht, hkt, hdt⟩ := L2 k d x y hx hxk hxy hmul
  obtain ⟨r, m, hr, hkm, hrm⟩ := L3 (k + 1) (by omega) hcomp
  have hr2 : 2 ≤ r := hr.two_le
  have hm : 0 < m := by omega
  have htot : (k + 1).totient ≤ (r - 1) * m := by
    rw [hkm]
    exact L4 r m hr hm
  have hrsub : (r - 1) + 1 = r := by omega
  have hsum : (r - 1) * m + m = r * m := by
    calc
      (r - 1) * m + m = ((r - 1) + 1) * m := by
        rw [Nat.add_mul, Nat.one_mul]
      _ = r * m := by rw [hrsub]
  have hmd : m ≤ d + 1 := by omega
  have hr3 : 3 ≤ r :=
    L5 k p q r m x t hp hq hpq hr hprod hkm hpx hxk ht hkt
  obtain ⟨hrx, htx⟩ := L6 k r m x t hr3 hrm hkm hx hxk ht hkt
  have hkd : k + 1 ≤ r * (d + 1) := by
    rw [hkm]
    exact Nat.mul_le_mul_left r hmd
  have hxprime : (x + 1).Prime := by
    rw [← hpx]
    exact hp
  have hxr : x = r + 1 :=
    L7 k r d x t hr3 (hrm.trans hmd) hkd hrx htx hdt hxprime
  rw [hxr] at hkt hdt
  exact hk8 (L8 k r m d t hr3 hrm hmd hkm hkt hdt)

theorem OMA.solution : OMA.R_OeisA67720_prime_add_one_of_a_R2.H1 := by
  intro k p q hp hq hpq hprod htot h8
  exact L9 k p q hp hq hpq hprod htot h8
