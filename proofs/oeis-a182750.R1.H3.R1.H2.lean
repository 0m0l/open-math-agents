import OMAReductions.R_oeis_a182750_R1_H3_R1

/-!
Proof of `oeis-a182750.R1.H3.R1.H2`: Schoenfield's candidate construction for
OEIS A182750 conditional on Dusart (2010), Proposition 6.8.

Adapted directly from `@FransDevelopment`'s merged reduction
`reductions/oeis-a182749.R1.lean` (`OMA.R_oeis_a182749_R1.schoenfield_of_dusart`)
for the sibling problem OEIS A182749, as self-contained helpers (prefixed
`A182750_`) importing only `OMAReductions.R_oeis_a182750_R1_H3_R1`. Only the
direction needed by H2 (n ≠ 4 gives a witness) is proved.
-/





theorem A182750_scaled (k t c s : ℕ) (ht : 2 ≤ t) (hc : 0 < c) (hs : s ≤ c) :
    k+s ≤ c*t^k := by
  induction k with
  | zero => simpa using hs
  | succ k ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    have hp : 0 < c*t^k := Nat.mul_pos hc (pow_pos (by omega) _)
    have hh := Nat.mul_le_mul_left (c*t^k) ht
    omega

theorem A182750_single_odd (p a : ℕ) (hp : 3 ≤ p) :
    a+3 ≤ p^(a+1) ∧ p*p^(a+1) = p^(a+2) := by
  constructor
  · simpa [pow_succ, Nat.mul_comm] using A182750_scaled a p p 3 (by omega) (by omega) hp
  · ring

theorem A182750_single_binary (a : ℕ) :
    a+4 ≤ 2^(a+2) ∧ 2*2^(a+2) = (2:ℕ)^(a+3) := by
  constructor
  · simpa [pow_add, Nat.mul_comm] using A182750_scaled a 2 4 4 (by decide) (by decide) (by decide)
  · ring

/-- A repeated smallest base p: n contains p^(a+2), P^(c+1). -/
theorem A182750_repeated_min (p P a c : ℕ) (hp : 2 ≤ p) (hP : 3 ≤ P) :
    let dp := P*p^a
    let dP := p*P^c
    a+3 ≤ dp ∧ c+2 ≤ dP ∧ P ∣ dp ∧ p*dp*dP = p^(a+2)*P^(c+1) := by
  dsimp only
  refine ⟨A182750_scaled a p P 3 hp (by omega) hP, A182750_scaled c P p 2 (by omega) (by omega) hp, ?_, ?_⟩
  · exact dvd_mul_right P _
  · ring

/-- A repeated largest base P: n contains p^(a+1), P^(c+2). -/
theorem A182750_repeated_max (p P a c : ℕ) (hp : 2 ≤ p) (hP : 3 ≤ P) :
    let dp := P*p^a
    let dP := P^(c+1)
    a+2 ≤ dp ∧ c+3 ≤ dP ∧ P ∣ dp ∧ p*dp*dP = p^(a+1)*P^(c+2) := by
  dsimp only
  refine ⟨A182750_scaled a p P 2 hp (by omega) (by omega), (A182750_single_odd P c hP).1, ?_, ?_⟩
  · exact dvd_mul_right P _
  · ring

/-- An interior repeated base r: n contains p^(a+1), r^(b+2), P^(c+1). -/
theorem A182750_repeated_interior (p r P a b c : ℕ) (hp : 2 ≤ p) (hr : 3 ≤ r) (hP : 3 ≤ P) :
    let dp := P*p^a
    let dr := r^(b+1)
    let dP := r*P^c
    a+2 ≤ dp ∧ b+3 ≤ dr ∧ c+2 ≤ dP ∧ P ∣ dp ∧
      p*dp*dr*dP = p^(a+1)*r^(b+2)*P^(c+1) := by
  dsimp only
  refine ⟨A182750_scaled a p P 2 hp (by omega) (by omega), (A182750_single_odd r b hr).1,
    A182750_scaled c P r 2 (by omega) (by omega) (by omega), ?_, ?_⟩
  · exact dvd_mul_right P _
  · ring

/-- Below the uniform 3^m threshold, a finite calculation handles every
possible pair except (5,5), whose 25-digit witness is verified separately. -/
theorem A182750_prime_interval_threshold (p m B : ℕ) (hp : 5 ≤ p) (hm : p ≤ m)
    (hne : p ≠ 5 ∨ m ≠ 5) (hB : B ≤ (p*2)^m)
    (hbudget : B*3^((p-1)*m) < 10^(p*m-1)) :
    B*396739^(p-1) ≤ 10^(p*m-1) := by
  by_cases hlarge : 12 ≤ m
  · have hpow : 396739 ≤ 3^m :=
      (by decide : 396739 ≤ 3^12).trans (Nat.pow_le_pow_right (by decide) hlarge)
    calc
      _ ≤ B*(3^m)^(p-1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpow _)
      _ = B*3^((p-1)*m) := by rw [← pow_mul, Nat.mul_comm m]
      _ ≤ _ := hbudget.le
  · have table : ∀ u v : Fin 12, 5 ≤ u.val → u.val ≤ v.val →
        (u.val ≠ 5 ∨ v.val ≠ 5) →
        (u.val*2)^v.val*396739^(u.val-1) ≤ 10^(u.val*v.val-1) := by decide
    exact (Nat.mul_le_mul_right _ hB).trans
      (table ⟨p, by omega⟩ ⟨m, by omega⟩ hp hm hne)



/-- Replacing finitely many prime-power budgets suffices to allocate all factors. -/
theorem A182750_extend_budgets (s k : Finset ℕ) (e f : ℕ → ℕ) (p P : ℕ)
    (hk : k ⊆ s) (hp : p ∈ k) (ht : ∀ t ∈ s, 2 ≤ t)
    (hl : ∀ t ∈ k, e t + 1 ≤ f t) (ha : P ∣ f p)
    (hm : p * (∏ t ∈ k, f t) = ∏ t ∈ k, t ^ e t) :
    ∃ d : ℕ → ℕ, P ∣ d p ∧ (∀ t ∈ s, e t + 1 ≤ d t) ∧
      p * (∏ t ∈ s, d t) = ∏ t ∈ s, t ^ e t := by
  classical
  let d (t : ℕ) := if t ∈ k then f t else t ^ e t
  refine ⟨d, by simpa [d, hp] using ha, ?_, ?_⟩
  · intro t h
    by_cases hh : t ∈ k
    · simpa [d, hh] using hl t hh
    · simpa [d, hh] using Nat.lt_pow_self (n := e t) (ht t h)
  · have htail : (∏ t ∈ s \ k, d t) = ∏ t ∈ s \ k, t ^ e t :=
      Finset.prod_congr rfl fun t h => by simp [d, (Finset.mem_sdiff.mp h).2]
    have hhead : (∏ t ∈ k, d t) = ∏ t ∈ k, f t :=
      Finset.prod_congr rfl fun t h => by simp [d, h]
    rw [← Finset.prod_sdiff (f := d) hk, ← Finset.prod_sdiff (f := fun t => t ^ e t) hk,
      htail, hhead, mul_left_comm, hm]

/-- An explicit allocation for every positive nonsquarefree index other than four. -/
theorem A182750_factorization_allocation (n : ℕ) (hn : n ≠ 0) (hs : ¬ Squarefree n) (h4 : n ≠ 4) :
    ∃ (p P : ℕ) (d : ℕ → ℕ), p ∈ n.primeFactors ∧ P ∈ n.primeFactors ∧
      (∀ t ∈ n.primeFactors, p ≤ t ∧ t ≤ P) ∧ P ∣ d p ∧
      (∀ t ∈ n.primeFactors, n.factorization t + 1 ≤ d t) ∧
      p * (∏ t ∈ n.primeFactors, d t) = n := by
  classical
  rw [Nat.squarefree_iff_factorization_le_one hn] at hs
  push Not at hs
  obtain ⟨r, hr⟩ := hs
  have hrmem : r ∈ n.primeFactors := by
    change r ∈ n.factorization.support
    exact Finsupp.mem_support_iff.mpr (by omega)
  let s := n.primeFactors
  have hne : s.Nonempty := ⟨r, hrmem⟩
  let p := s.min' hne
  let P := s.max' hne
  have hp : p ∈ s := Finset.min'_mem _ _
  have hP : P ∈ s := Finset.max'_mem _ _
  have hb (t : ℕ) (h : t ∈ s) : p ≤ t ∧ t ≤ P :=
    ⟨Finset.min'_le _ _ h, Finset.le_max' _ _ h⟩
  have ht (t : ℕ) (h : t ∈ s) : 2 ≤ t := (Nat.prime_of_mem_primeFactors h).two_le
  have he (t : ℕ) (h : t ∈ s) : 0 < n.factorization t := by
    change t ∈ n.factorization.support at h
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h)
  have hnprod := Nat.prod_primeFactors_pow_factorization hn
  suffices hall : ∃ d : ℕ → ℕ, P ∣ d p ∧ (∀ t ∈ s, n.factorization t + 1 ≤ d t) ∧
      p * (∏ t ∈ s, d t) = ∏ t ∈ s, t ^ n.factorization t by
    obtain ⟨d, h1, h2, h3⟩ := hall
    exact ⟨p, P, d, hp, hP, hb, h1, h2, h3.trans hnprod.symm⟩
  have hp2 := ht p hp
  have hmin := hb r hrmem
  have heP := he P hP
  have hep := he p hp
  by_cases hsing : p = P
  · have hpr : r = p := by omega
    have hset : s = {p} := by
      ext t
      simp only [Finset.mem_singleton]
      exact ⟨fun h => by have := hb t h; omega, fun h => by simpa [h] using hp⟩
    have hn_eq : n = p ^ n.factorization p := by
      change n = ∏ t ∈ s, t ^ n.factorization t at hnprod
      simpa [hset] using hnprod
    have hrep : 2 ≤ n.factorization p := by rw [hpr] at hr; omega
    obtain ⟨a, ha⟩ : ∃ a, n.factorization p = a+2 := ⟨n.factorization p - 2, by omega⟩
    have hlow : a+3 ≤ p^(a+1) := by
      by_cases hpbin : p = 2
      · have hpos : a ≠ 0 := by
          intro h
          rw [ha, h, hpbin] at hn_eq
          norm_num at hn_eq
          omega
        obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos
        simpa [hpbin, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          (A182750_single_binary b).1
      · exact (A182750_single_odd p a (by omega)).1
    refine ⟨fun _ => p^(a+1), ?_, ?_, ?_⟩
    · rw [← hsing, pow_succ]
      exact dvd_mul_left _ _
    · intro t h
      have hv : t = p := by simpa [hset] using h
      simpa [hv, ha, Nat.add_assoc] using hlow
    · simp [hset, ha, pow_succ, Nat.mul_comm]
  · have hpP : p ≠ P := hsing
    have hPp : P ≠ p := Ne.symm hpP
    have h3P : 3 ≤ P := by have := hb P hP; omega
    have hp_cases (f : ℕ → ℕ)
        (hlp : n.factorization p + 1 ≤ f p)
        (hlP : n.factorization P + 1 ≤ f P) (hanchor : P ∣ f p)
        (hm : p * f p * f P = p^(n.factorization p)*P^(n.factorization P)) :
        ∃ d : ℕ → ℕ, P ∣ d p ∧ (∀ t ∈ s, n.factorization t + 1 ≤ d t) ∧
          p * (∏ t ∈ s, d t) = ∏ t ∈ s, t ^ n.factorization t := by
      apply A182750_extend_budgets s {p,P} _ f _ _ (by
        intro t h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl
        · exact hp
        · exact hP) (by simp) ht
      · intro t h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl
        · exact hlp
        · exact hlP
      · exact hanchor
      · simpa [hpP, Nat.mul_assoc] using hm
    by_cases hrp : r = p
    · obtain ⟨a, ha⟩ : ∃ a, n.factorization p = a+2 :=
        ⟨n.factorization p - 2, by simpa [hrp] using (show n.factorization r = n.factorization r - 2 + 2 by omega)⟩
      obtain ⟨c, hc⟩ : ∃ c, n.factorization P = c+1 := ⟨n.factorization P-1, by omega⟩
      obtain ⟨h1,h2,h3,h4'⟩ := A182750_repeated_min p P a c hp2 h3P
      apply hp_cases (fun t => if t=p then P*p^a else p*P^c)
      · simpa [ha, hc, hPp, Nat.add_assoc] using h1
      · simpa [ha, hc, hPp, Nat.add_assoc] using h2
      · simp
      · simpa [ha, hc, hPp, Nat.add_assoc] using h4'
    · by_cases hrP : r = P
      · obtain ⟨a, ha⟩ : ∃ a, n.factorization p = a+1 := ⟨n.factorization p-1, by omega⟩
        obtain ⟨c, hc⟩ : ∃ c, n.factorization P = c+2 :=
          ⟨n.factorization P-2, by simpa [hrP] using (show n.factorization r = n.factorization r - 2 + 2 by omega)⟩
        obtain ⟨h1,h2,h3,h4'⟩ := A182750_repeated_max p P a c hp2 h3P
        apply hp_cases (fun t => if t=p then P*p^a else P^(c+1))
        · simpa [ha, hc, hPp, Nat.add_assoc] using h1
        · simpa [ha, hc, hPp, Nat.add_assoc] using h2
        · simp
        · simpa [ha, hc, hPp, Nat.add_assoc] using h4'
      · have h3r : 3 ≤ r := by omega
        obtain ⟨a, ha⟩ : ∃ a, n.factorization p = a+1 := ⟨n.factorization p-1, by omega⟩
        obtain ⟨b, hb'⟩ : ∃ b, n.factorization r = b+2 := ⟨n.factorization r-2, by omega⟩
        obtain ⟨c, hc⟩ : ∃ c, n.factorization P = c+1 := ⟨n.factorization P-1, by omega⟩
        obtain ⟨h1,h2,h3,h4',h5⟩ := A182750_repeated_interior p r P a b c hp2 h3r h3P
        let f (t : ℕ) := if t=p then P*p^a else if t=r then r^(b+1) else r*P^c
        apply A182750_extend_budgets s {p,r,P} _ f _ _
          (by
            intro t h
            simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with rfl | rfl | rfl
            · exact hp
            · exact hrmem
            · exact hP) (by simp) ht
        · intro t h
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl | rfl
          · simpa [f, ha, Nat.add_assoc] using h1
          · simpa [f, hrp, hb', Nat.add_assoc] using h2
          · simpa [f, hPp, Ne.symm hrP, hc, Nat.add_assoc] using h3
        · simp [f]
        · simpa [f, hpP, Ne.symm hrp, hrp, hrP, hPp, Ne.symm hrP, ha, hb', hc, Nat.mul_assoc] using h5


open ArithmeticFunction in
theorem A182750_assigned_base_specs (n : ℕ) (hn : n ≠ 0) (d : ℕ → ℕ)
    (hd : ∀ r ∈ n.primeFactors, n.factorization r+1 ≤ d r) :
    n ∣ (∏ r ∈ n.primeFactors, r^(d r-1)) ∧
      (∏ r ∈ n.primeFactors, r^(d r-1)).divisors.card = ∏ r ∈ n.primeFactors, d r := by
  constructor
  · exact (Nat.prod_primeFactors_pow_factorization hn).dvd.trans
      (Finset.prod_dvd_prod_of_dvd _ _ fun r hr => pow_dvd_pow r (by have := hd r hr; omega))
  · rw [← sigma_zero_apply, isMultiplicative_sigma.map_prod]
    · exact Finset.prod_congr rfl fun r hr => by
        rw [sigma_zero_apply_prime_pow (Nat.prime_of_mem_primeFactors hr)]; have := hd r hr; omega
    · intro x hx y hy hxy
      exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hx)
        (Nat.prime_of_mem_primeFactors hy) hxy


/-- A uniform bound for the cost of increasing the least prime factor. -/
theorem A182750_sixteen_mul_pow_three_le (p : ℕ) (hp : 2 ≤ p) :
    16 * p * 3 ^ (p - 1) ≤ 10 ^ p := by
  have aux (k : ℕ) : 16 * (k + 2) * 3 ^ (k + 1) ≤ 10 ^ (k + 2) := by
    induction k with
    | zero => decide
    | succ k ih =>
      calc
        16 * (k + 1 + 2) * 3 ^ (k + 1 + 1)
            = (16 * (k + 1 + 2) * 3) * 3 ^ (k + 1) := by rw [pow_succ 3 (k+1)]; ring
        _ ≤ (10 * (16 * (k + 2))) * 3 ^ (k + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = 10 * (16 * (k + 2) * 3 ^ (k + 1)) := by ring
        _ ≤ 10 * 10 ^ (k + 2) := Nat.mul_le_mul_left _ ih
        _ = 10 ^ (k + 1 + 2) := by rw [show k+1+2 = (k+2)+1 by omega, pow_succ 10 (k+2)]; ring
  simpa only [show p-2+2 = p by omega, show p-2+1 = p-1 by omega] using aux (p-2)

/-- If the initial multiple is small enough, the lower decimal threshold
allows a fresh prime of size larger than three to the m-th power. -/
theorem A182750_decimal_budget (p m B : ℕ) (hp : 2 ≤ p) (hm : 3 ≤ m) (hB : B ≤ (4*p)^m) :
    B * 3 ^ ((p-1)*m) < 10 ^ (p*m-1) := by
  have hscaled : 4^m * (B * 3^((p-1)*m)) ≤ 10^(p*m) := calc
    4^m * (B * 3^((p-1)*m)) ≤ 4^m * ((4*p)^m * (3^(p-1))^m) := by rw [pow_mul]; gcongr
    _ = (16*p*3^(p-1))^m := by
      simp only [show 16*p*3^(p-1) = 4*((4*p)*3^(p-1)) by ring, mul_pow]
    _ ≤ (10^p)^m := Nat.pow_le_pow_left (A182750_sixteen_mul_pow_three_le p hp) _
    _ = 10^(p*m) := (pow_mul _ _ _).symm
  have h4 : 10 < 4^m := lt_of_lt_of_le (by decide : 10 < 4^3)
    (Nat.pow_le_pow_right (by decide) hm)
  have hpm : 0 < p*m := Nat.mul_pos (by omega) (by omega)
  have hten : 10^(p*m) = 10 * 10^(p*m-1) := by
    conv_lhs => rw [show p*m = (p*m-1)+1 by omega, pow_succ]
    exact Nat.mul_comm _ _
  by_contra! h
  have hle := Nat.mul_le_mul_left (4^m) h
  have hlt := Nat.mul_lt_mul_of_pos_right h4 (show 0 < 10^(p*m-1) by positivity)
  omega


theorem A182750_tailb (s : Finset ℕ) (d : ℕ → ℕ) (D : ℕ) (hd : ∀ r ∈ s, 0 < d r)
    (hr : ∀ r ∈ s, r ≤ D) : ∏ r ∈ s, r^(d r-1) ≤ 2^(D * ∏ r ∈ s, d r) := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.one_le_two_pow]
  | insert a s ha ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hd hr
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    obtain ⟨k, hk⟩ : ∃ k, d a = k + 1 := ⟨d a - 1, by omega⟩
    have h4 := Finset.prod_pos hd.2
    calc _ ≤ (2^D)^(d a-1) * 2^(D * ∏ r ∈ s, d r) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (hr.1.trans D.lt_two_pow_self.le) _) (ih hd.2 hr.2)
      _ ≤ _ := by
        rw [← pow_mul, ← pow_add, hk, Nat.add_sub_cancel]
        exact Nat.pow_le_pow_right two_pos (by nlinarith [Nat.mul_le_mul_left (D*k) h4])

theorem A182750_bbound (s : Finset ℕ) (p : ℕ) (d : ℕ → ℕ) (hp0 : 0 < p) (hp : p ∈ s)
    (hd : ∀ r ∈ s, 0 < d r) (hr : ∀ r ∈ s, r ≤ d p) :
    ∏ r ∈ s, r^(d r-1) ≤ (p*2)^(∏ r ∈ s, d r) := by
  rw [← Finset.mul_prod_erase s _ hp, ← Finset.mul_prod_erase s d hp, mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hp0 ((Nat.sub_le _ _).trans
    (Nat.le_mul_of_pos_right _ (Finset.prod_pos fun r h => hd r (Finset.mem_of_mem_erase h)))))
    (A182750_tailb _ d _ (fun r h => hd r (Finset.mem_of_mem_erase h))
      fun r h => hr r (Finset.mem_of_mem_erase h))

/-- Bertrand supplies the new prime when its exponent is one or two. R bounds
the old prime factors. The size assumption guarantees a fresh prime above R. -/
theorem A182750_bertrand_prime_window {n b p R : ℕ} (hn : 0 < n) (hb : 0 < b) (hR : 0 < R)
    (hp : p = 2 ∨ p = 3) (hsize : b * R ^ (p - 1) ≤ 10 ^ (n - 1)) :
    ∃ q : ℕ, q.Prime ∧ R < q ∧ 10 ^ (n - 1) ≤ b * q ^ (p - 1) ∧
      b * q ^ (p - 1) < 10 ^ n := by
  let L : ℕ := 10 ^ (n - 1)
  have hRpow : R ^ (p - 1) ≤ L / b := (Nat.le_div_iff_mul_le hb).mpr (by simpa [Nat.mul_comm] using hsize)
  have hcut : ∃ s : ℕ, R ≤ s ∧ s ^ (p - 1) ≤ L / b ∧
      ∀ q : ℕ, s < q → L / b < q ^ (p - 1) := by
    rcases hp with rfl | rfl
    · exact ⟨L / b, by simpa using hRpow, by simp, by simp⟩
    · refine ⟨(L / b).sqrt, Nat.le_sqrt'.mpr hRpow, Nat.sqrt_le' _, ?_⟩
      intro q hq
      exact Nat.sqrt_lt'.mp hq
  obtain ⟨s, hrs, hs, hs'⟩ := hcut
  obtain ⟨q, hq, hsql, hsqu⟩ := Nat.exists_prime_lt_and_le_two_mul s (by omega)
  refine ⟨q, hq, lt_of_le_of_lt hrs hsql, ?_, ?_⟩
  · simpa [Nat.mul_comm] using ((Nat.div_lt_iff_lt_mul hb).mp (hs' q hsql)).le
  · have h4 : 2 ^ (p - 1) ≤ 4 := by rcases hp with rfl | rfl <;> decide
    have hbase : s ^ (p - 1) * b ≤ L := (Nat.le_div_iff_mul_le hb).mp hs
    have hL : 0 < L := by dsimp [L]; positivity
    calc
      b * q ^ (p - 1) ≤ b * ((2 * s) ^ (p - 1)) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsqu _)
      _ = 2 ^ (p - 1) * (s ^ (p - 1) * b) := by rw [mul_pow]; ring
      _ ≤ 4 * L := Nat.mul_le_mul h4 hbase
      _ < 10 * L := by omega
      _ = 10 ^ n := by
        change 10 * 10 ^ (n - 1) = 10 ^ n
        conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        exact Nat.mul_comm _ _


/-- Convert Dusart's real interval to the integer digit bounds needed by
the original conjecture. The only analytic input is his explicit estimate. -/
theorem A182750_decimal_prime_from_dusart (p m B : ℕ) (hp : 5 ≤ p) (hpm : p ≤ m) (hB : 0 < B)
    (hb : B*3^((p-1)*m) < 10^(p*m-1))
    (ht : B*396739^(p-1) ≤ 10^(p*m-1))
    (dusart : OMA.R_oeis_a182750_R1_H3_R1.H1) :
    ∃ q : ℕ, q.Prime ∧ 3^m < q ∧ 10^(p*m-1) ≤ B*q^(p-1) ∧ B*q^(p-1) < 10^(p*m) := by
  let k := p-1
  let L : ℝ := 10^(p*m-1)
  let x : ℝ := (L/(B:ℝ)) ^ (1/(k:ℝ))
  have hk : 0 < k := by dsimp [k]; omega
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have hbr : (0:ℝ) < B := by exact_mod_cast hB
  have hL : 0 < L := by dsimp [L]; positivity
  have ha : 0 < L/(B:ℝ) := div_pos hL hbr
  have hx : 0 < x := Real.rpow_pos_of_pos ha _
  have hroot : x^k = L/(B:ℝ) := by
    rw [← Real.rpow_natCast]
    dsimp only [x]
    rw [← Real.rpow_mul ha.le, one_div_mul_cancel hkr.ne', Real.rpow_one]
  have hBx : (B:ℝ)*x^k = L := by rw [hroot]; field_simp
  have hsmall : (3:ℝ)^m < x := by
    by_contra! h
    have H := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le h k) hbr.le
    rw [hBx, ← pow_mul, Nat.mul_comm m k] at H
    have H' : (B:ℝ)*3^(k*m) < L := by dsimp only [k,L]; exact_mod_cast hb
    linarith
  have hlarge : 396738 < x := by
    by_contra! h
    have hh : x < 396739 := by linarith
    have H : x^k < (396739:ℝ)^k := by gcongr
    have H' := mul_lt_mul_of_pos_left H hbr
    rw [hBx] at H'
    have H'' : (B:ℝ)*396739^k ≤ L := by dsimp only [k,L]; exact_mod_cast ht
    linarith
  have hm : 0 < m := by omega
  obtain ⟨q,hq,hlo,hhi⟩ := dusart x hlarge
  have h3 : (1:ℝ) < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three
  have hl := Real.log_lt_log (by positivity : 0 < (3:ℝ)^m) hsmall
  rw [Real.log_pow] at hl
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hp' : (p:ℝ) ≤ m := by exact_mod_cast hpm
  have hlog : (p:ℝ) < Real.log x := by nlinarith [mul_pos hm' (sub_pos.mpr h3)]
  have hpR : (5:ℝ) ≤ p := by exact_mod_cast hp
  have hlog1 : 1 < Real.log x := by linarith
  let u : ℝ := 1/(25*(Real.log x)^2)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hratio : (q:ℝ)/x ≤ 1+u := (div_le_iff₀ hx).mpr (by simpa only [mul_comm x] using hhi)
  have hfrac : ((p-1:ℕ):ℝ)*u < 1 := by
    have hcast : ((p-1:ℕ):ℝ) = (p:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ p)]; norm_num
    dsimp [u]
    rw [hcast, mul_one_div, div_lt_iff₀ (by positivity : 0 < 25*(Real.log x)^2)]
    nlinarith [mul_self_nonneg (Real.log x-1)]
  have hhi : ((q:ℝ)/x)^(p-1) < 10 := calc
    ((q:ℝ)/x)^(p-1) ≤ (Real.exp u)^(p-1) :=
      pow_le_pow_left₀ (by positivity) (hratio.trans (by simpa only [add_comm] using Real.add_one_le_exp u)) _
    _ = Real.exp (((p-1:ℕ):ℝ)*u) := (Real.exp_nat_mul u _).symm
    _ < Real.exp 1 := Real.exp_lt_exp.mpr hfrac
    _ < 10 := lt_trans Real.exp_one_lt_three (by norm_num)
  refine ⟨q,hq,by exact_mod_cast hsmall.trans hlo,?_,?_⟩
  · have H := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hlo.le k) hbr.le
    rw [hBx] at H
    dsimp only [k,L] at H
    exact_mod_cast H
  · change ((q:ℝ)/x)^k < 10 at hhi
    rw [div_pow, div_lt_iff₀ (pow_pos hx _)] at hhi
    have H : (B:ℝ)*(q:ℝ)^k < 10^(p*m) := calc
      _ < (B:ℝ)*(10*x^k) := mul_lt_mul_of_pos_left hhi hbr
      _ = 10*((B:ℝ)*x^k) := by ring
      _ = 10*L := by rw [hBx]
      _ = _ := by
        have hn : 0 < p*m := Nat.mul_pos (by omega) hm
        dsimp only [L]
        conv_rhs => rw [show p*m = (p*m-1)+1 by omega, pow_succ]
        ring
    exact_mod_cast H

theorem OMA.solution : OMA.R_oeis_a182750_R1_H3_R1.H2 := by
  intro gap n hn hs h4
  obtain ⟨p,P,d,hp,hP,hext,hanchor,hd,hprod⟩ := A182750_factorization_allocation n hn.ne' hs h4
  obtain ⟨hdiv,hcard⟩ := A182750_assigned_base_specs n hn.ne' d hd
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hp2 := hprime.two_le
  have hdpos (t) (ht : t ∈ n.primeFactors) : 0 < d t := by have := hd t ht; omega
  have hsmall := A182750_bbound _ p d hprime.pos hp hdpos fun t ht =>
    (hext t ht).2.trans (Nat.le_of_dvd (hdpos p hp) hanchor)
  have hPm := Nat.le_of_dvd (Finset.prod_pos hdpos) (hanchor.trans (Finset.dvd_prod_of_mem d hp))
  have hfresh (q) (hq : q.Prime) (h : P < q) : (∏ t ∈ n.primeFactors, t^(d t-1)).Coprime q :=
    Nat.Coprime.prod_left fun t ht => ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors ht)
      hq).2 ((hext t ht).2.trans_lt h).ne).pow_left _
  have hB : 0 < ∏ t ∈ n.primeFactors, t^(d t-1) :=
    Finset.prod_pos fun t ht => pow_pos (Nat.prime_of_mem_primeFactors ht).pos _
  have hpP := (hext p hp).2
  generalize ∏ t ∈ n.primeFactors, d t = m at *
  generalize ∏ t ∈ n.primeFactors, t^(d t-1) = B at *
  subst hprod
  have hm3 : 3 ≤ m := by
    by_contra! h
    obtain rfl : p = 2 := by omega
    omega
  have hbudget := A182750_decimal_budget p m B hp2 hm3 (hsmall.trans (Nat.pow_le_pow_left (by omega) _))
  have hh : m < 3^m := Nat.lt_pow_self (by decide)
  by_cases h25 : p=5 ∧ m=5
  · obtain ⟨rfl, rfl⟩ := h25
    refine ⟨5^4*200003^4, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.Coprime.card_divisors_mul (by norm_num : Nat.Coprime (5^4) (200003^4)),
      Nat.divisors_prime_pow (by norm_num : Nat.Prime 5),
      Nat.divisors_prime_pow (by norm_num : Nat.Prime 200003)]
    rfl
  obtain ⟨q,hq,hbig,hl,hu⟩ : ∃ q : ℕ, q.Prime ∧ 3^m < q ∧
      10^(p*m-1) ≤ B*q^(p-1) ∧ B*q^(p-1) < 10^(p*m) := by
    by_cases hPS : p=2 ∨ p=3
    · apply A182750_bertrand_prime_window (by omega) hB (by positivity) hPS
      rw [← pow_mul, Nat.mul_comm m]
      exact hbudget.le
    · have : p ≠ 4 := by rintro rfl; norm_num at hprime
      exact A182750_decimal_prime_from_dusart p m B (by omega) (by omega) hB hbudget
        (A182750_prime_interval_threshold p m B (by omega) (by omega) (by omega) hsmall hbudget) gap
  refine ⟨_, dvd_mul_of_dvd_left hdiv _, hl, hu, ?_⟩
  rw [((hfresh q hq (by omega)).pow_right _).card_divisors_mul, hcard, Nat.divisors_prime_pow hq,
    Finset.card_map, Finset.card_range, Nat.sub_add_cancel (by omega : 1 ≤ p), Nat.mul_comm]
