import OMAStatements.S_oeis_a182750

-- Credit: @qtyan0721
-- Integer prime-gap tests for the full decimal problem. The hard indices
-- p*p require a single prime above 10^(p+1)/p. For all other indices
-- with least prime p >= 5, m = n/p is at least p^2. A prime immediately
-- below the window then lies at a scale exponential in p^2.
-- Related work: A182749.R1 and R3, A182750.R1, and PR #248387 on R1.H3.
-- The latter leaves the off-square divisor problem as an input.
-- Here both inputs involve only primes and integer inequalities.

namespace OMA.R_oeis_a182750_R2

/- Excerpts adapted from Left to Solve, Apache 2.0.
   reductions/oeis-a182749.R3.lean (blob 248b251a1451234c4a1e3502a3ab9356c27d98fa).
   Arithmetic allocation by @FransDevelopment. Original R3 by @yantisj2.
   This version omits unused parts and sharpens the size estimate.
-/


theorem scaled (k t c s : ℕ) (ht : 2 ≤ t) (hc : 0 < c) (hs : s ≤ c) :
    k+s ≤ c*t^k := by
  induction k with
  | zero => simpa using hs
  | succ k ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    have hp : 0 < c*t^k := Nat.mul_pos hc (pow_pos (by omega) _)
    have hh := Nat.mul_le_mul_left (c*t^k) ht
    omega

theorem unchanged (t e : ℕ) (ht : 2 ≤ t) : e+1 ≤ t^e := by
  simpa using scaled e t 1 1 ht (by decide) (by decide)

theorem single_odd (p a : ℕ) (hp : 3 ≤ p) :
    a+3 ≤ p^(a+1) ∧ p*p^(a+1) = p^(a+2) := by
  constructor
  · simpa [pow_succ, Nat.mul_comm] using scaled a p p 3 (by omega) (by omega) hp
  · ring

theorem single_binary (a : ℕ) :
    a+4 ≤ 2^(a+2) ∧ 2*2^(a+2) = (2:ℕ)^(a+3) := by
  constructor
  · simpa [pow_add, Nat.mul_comm] using scaled a 2 4 4 (by decide) (by decide) (by decide)
  · ring

/-- A repeated smallest base p: n contains p^(a+2), P^(c+1). -/
theorem repeated_min (p P a c : ℕ) (hp : 2 ≤ p) (hP : 3 ≤ P) :
    let dp := P*p^a
    let dP := p*P^c
    a+3 ≤ dp ∧ c+2 ≤ dP ∧ P ∣ dp ∧ p*dp*dP = p^(a+2)*P^(c+1) := by
  dsimp only
  refine ⟨scaled a p P 3 hp (by omega) hP, scaled c P p 2 (by omega) (by omega) hp, ?_, ?_⟩
  · exact dvd_mul_right P _
  · ring

/-- A repeated largest base P: n contains p^(a+1), P^(c+2). -/
theorem repeated_max (p P a c : ℕ) (hp : 2 ≤ p) (hP : 3 ≤ P) :
    let dp := P*p^a
    let dP := P^(c+1)
    a+2 ≤ dp ∧ c+3 ≤ dP ∧ P ∣ dp ∧ p*dp*dP = p^(a+1)*P^(c+2) := by
  dsimp only
  refine ⟨scaled a p P 2 hp (by omega) (by omega), (single_odd P c hP).1, ?_, ?_⟩
  · exact dvd_mul_right P _
  · ring

/-- An interior repeated base r: n contains p^(a+1), r^(b+2), P^(c+1). -/
theorem repeated_interior (p r P a b c : ℕ) (hp : 2 ≤ p) (hr : 3 ≤ r) (hP : 3 ≤ P) :
    let dp := P*p^a
    let dr := r^(b+1)
    let dP := r*P^c
    a+2 ≤ dp ∧ b+3 ≤ dr ∧ c+2 ≤ dP ∧ P ∣ dp ∧
      p*dp*dr*dP = p^(a+1)*r^(b+2)*P^(c+1) := by
  dsimp only
  refine ⟨scaled a p P 2 hp (by omega) (by omega), (single_odd r b hr).1,
    scaled c P r 2 (by omega) (by omega) (by omega), ?_, ?_⟩
  · exact dvd_mul_right P _
  · ring

theorem fresh_coprime (n q : ℕ) (d : ℕ → ℕ) (hq : q.Prime)
    (hbig : ∀ t ∈ n.primeFactors, t < q) : (∏ t ∈ n.primeFactors, t^(d t-1)).Coprime q := by
  apply Nat.Coprime.prod_left
  intro t ht
  exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors ht) hq).2 (hbig t ht).ne).pow_left _

/-- Replacing finitely many prime-power budgets suffices to allocate all factors. -/
private theorem extend_budgets (s k : Finset ℕ) (e f : ℕ → ℕ) (p P : ℕ)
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
    · simpa [d, hh] using unchanged t (e t) (ht t h)
  · have htail : (∏ t ∈ s \ k, d t) = ∏ t ∈ s \ k, t ^ e t :=
      Finset.prod_congr rfl fun t h => by simp [d, (Finset.mem_sdiff.mp h).2]
    have hhead : (∏ t ∈ k, d t) = ∏ t ∈ k, f t :=
      Finset.prod_congr rfl fun t h => by simp [d, h]
    rw [← Finset.prod_sdiff (f := d) hk, ← Finset.prod_sdiff (f := fun t => t ^ e t) hk,
      htail, hhead, mul_left_comm, hm]

/-- An explicit allocation for every positive nonsquarefree index other than four. -/
theorem factorization_allocation (n : ℕ) (hn : n ≠ 0) (hs : ¬ Squarefree n) (h4 : n ≠ 4) :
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
          (single_binary b).1
      · exact (single_odd p a (by omega)).1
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
      apply extend_budgets s {p,P} _ f _ _ (by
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
      obtain ⟨h1,h2,h3,h4'⟩ := repeated_min p P a c hp2 h3P
      apply hp_cases (fun t => if t=p then P*p^a else p*P^c)
      · simpa [ha, hc, hPp, Nat.add_assoc] using h1
      · simpa [ha, hc, hPp, Nat.add_assoc] using h2
      · simp
      · simpa [ha, hc, hPp, Nat.add_assoc] using h4'
    · by_cases hrP : r = P
      · obtain ⟨a, ha⟩ : ∃ a, n.factorization p = a+1 := ⟨n.factorization p-1, by omega⟩
        obtain ⟨c, hc⟩ : ∃ c, n.factorization P = c+2 :=
          ⟨n.factorization P-2, by simpa [hrP] using (show n.factorization r = n.factorization r - 2 + 2 by omega)⟩
        obtain ⟨h1,h2,h3,h4'⟩ := repeated_max p P a c hp2 h3P
        apply hp_cases (fun t => if t=p then P*p^a else P^(c+1))
        · simpa [ha, hc, hPp, Nat.add_assoc] using h1
        · simpa [ha, hc, hPp, Nat.add_assoc] using h2
        · simp
        · simpa [ha, hc, hPp, Nat.add_assoc] using h4'
      · have h3r : 3 ≤ r := by omega
        obtain ⟨a, ha⟩ : ∃ a, n.factorization p = a+1 := ⟨n.factorization p-1, by omega⟩
        obtain ⟨b, hb'⟩ : ∃ b, n.factorization r = b+2 := ⟨n.factorization r-2, by omega⟩
        obtain ⟨c, hc⟩ : ∃ c, n.factorization P = c+1 := ⟨n.factorization P-1, by omega⟩
        obtain ⟨h1,h2,h3,h4',h5⟩ := repeated_interior p r P a b c hp2 h3r h3P
        let f (t : ℕ) := if t=p then P*p^a else if t=r then r^(b+1) else r*P^c
        apply extend_budgets s {p,r,P} _ f _ _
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


/-- Exact denominator and divisor count of the base constructed on the
prime support of n. Each d(r) is the divisor factor assigned to prime r. -/
theorem assigned_base_specs (n : ℕ) (hn : n ≠ 0) (d : ℕ → ℕ)
    (hd : ∀ r ∈ n.primeFactors, n.factorization r+1 ≤ d r) :
    n ∣ (∏ r ∈ n.primeFactors, r^(d r-1)) ∧
      (∏ r ∈ n.primeFactors, r^(d r-1)).divisors.card = ∏ r ∈ n.primeFactors, d r := by
  constructor
  · calc
      n = ∏ r ∈ n.primeFactors, r^n.factorization r := Nat.prod_primeFactors_pow_factorization hn
      _ ∣ _ := by
        apply Finset.prod_dvd_prod_of_dvd
        intro r hr
        have := hd r hr
        exact pow_dvd_pow r (by omega)
  · rw [← ArithmeticFunction.sigma_zero_apply]
    calc
      _ = ∏ r ∈ n.primeFactors, ArithmeticFunction.sigma 0 (r^(d r-1)) := by
        apply ArithmeticFunction.IsMultiplicative.map_prod _ ArithmeticFunction.isMultiplicative_sigma
        intro x hx y hy hxy
        exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hx)
          (Nat.prime_of_mem_primeFactors hy) hxy
      _ = _ := by
        apply Finset.prod_congr rfl
        intro r hr
        rw [ArithmeticFunction.sigma_zero_apply_prime_pow (Nat.prime_of_mem_primeFactors hr)]
        have := hd r hr
        omega


theorem one_add_sum_le_product (w : List ℕ) :
    1 + w.sum ≤ (w.map (fun a => a+1)).prod := by
  induction w with
  | nil => decide
  | cons a t ih =>
    simp only [List.sum_cons, List.map_cons, List.prod_cons]
    calc
      1 + (a + t.sum) ≤ (a+1) * (1+t.sum) := by nlinarith [Nat.zero_le (a*t.sum)]
      _ ≤ _ := Nat.mul_le_mul_left _ ih

/-- A tail entry (r,e) represents r^e in B and contributes e+1 to the
divisor count. The anchor's assigned factor bounds every tail base. -/
theorem tail_powers_le (a : ℕ) (t : List (ℕ × ℕ)) (hb : ∀ z ∈ t, z.1 ≤ a) :
    (t.map (fun z => z.1^z.2)).prod ≤ 2^(a*(t.map Prod.snd).sum) := by
  induction t with
  | nil => simp
  | cons z t ih =>
    have hz : z.1 ≤ 2^a := (hb z (by simp)).trans (Nat.lt_two_pow_self (n := a)).le
    have ht := ih (fun w hw => hb w (List.mem_cons_of_mem _ hw))
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    calc
      z.1^z.2 * (t.map (fun w => w.1^w.2)).prod
          ≤ (2^a)^z.2 * 2^(a*(t.map Prod.snd).sum) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hz _) ht
      _ = 2^(a*(z.2+(t.map Prod.snd).sum)) := by
        rw [← pow_mul, ← pow_add, Nat.mul_add]

/-- The contribution of all remaining primes fits within the unused exponent of p. -/
theorem sharp_list (p a : ℕ) (t : List (ℕ × ℕ)) (hp : 2 ≤ p) (ha : 1 ≤ a)
    (hb : ∀ z ∈ t, z.1 ≤ a) :
    p^(a-1) * (t.map (fun z => z.1^z.2)).prod ≤
      p^(a*(t.map (fun z => z.2+1)).prod - 1) := by
  let T := (t.map (fun z => z.2+1)).prod
  let S := (t.map Prod.snd).sum
  have hs : 1 + S ≤ T := by
    simpa only [S,T,List.map_map,Function.comp_def] using one_add_sum_le_product (t.map Prod.snd)
  have h := Nat.mul_le_mul_left a hs
  rw [Nat.mul_add, Nat.mul_one] at h
  calc
    _ ≤ p^(a-1) * p^(a*S) := Nat.mul_le_mul_left _
      ((tail_powers_le a t hb).trans (Nat.pow_le_pow_left hp _))
    _ = p^(a-1+a*S) := (pow_add _ _ _).symm
    _ ≤ p^(a*T-1) := Nat.pow_le_pow_right (by omega) (by omega)

theorem sharp_finset (s : Finset ℕ) (p : ℕ) (d : ℕ → ℕ)
    (hp0 : 2 ≤ p) (hp : p ∈ s) (hd : ∀ r ∈ s, 0 < d r) (hr : ∀ r ∈ s, r ≤ d p) :
    (∏ r ∈ s, r^(d r-1)) ≤ p^((∏ r ∈ s, d r) - 1) := by
  let t := (s.erase p).toList.map (fun r => (r,d r-1))
  have ht : ∀ z ∈ t, z.1 ≤ d p := by
    intro z hz
    obtain ⟨r, hmem, rfl⟩ := List.mem_map.mp hz
    exact hr r (Finset.mem_of_mem_erase (Finset.mem_toList.mp hmem))
  have hb := sharp_list p (d p) t hp0 (hd p hp) ht
  simp only [t, List.map_map, Function.comp_def, Finset.prod_map_toList] at hb
  have he : (∏ r ∈ s.erase p, (d r-1+1)) = ∏ r ∈ s.erase p, d r := by
    apply Finset.prod_congr rfl
    intro r h
    have := hd r (Finset.mem_of_mem_erase h)
    omega
  rw [he] at hb
  simpa only [Finset.mul_prod_erase s (fun r => r^(d r-1)) hp, Finset.mul_prod_erase s d hp] using hb


theorem sharp_base : ∀ n : ℕ, 0 < n → ¬ Squarefree n → n ≠ 4 →
  ∃ p m B : ℕ, p.Prime ∧ n=p*m ∧ 3 ≤ m ∧ p ≤ m ∧ 0 < B ∧
    n ∣ B ∧ B.divisors.card=m ∧ B≤p^(m-1) ∧ (∀ t ∈ n.primeFactors, p ≤ t) ∧
    ∀ q : ℕ, q.Prime → m < q → B.Coprime q := by
  intro n hn hs h4
  obtain ⟨p,P,d,hp,hP,hext,hanchor,hd,hprod⟩ :=
    factorization_allocation n hn.ne' hs h4
  let m := ∏ t ∈ n.primeFactors, d t
  let B := ∏ t ∈ n.primeFactors, t^(d t-1)
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hp2 := hprime.two_le
  have hdpos (t : ℕ) (ht : t ∈ n.primeFactors) : 0 < d t := by have := hd t ht; omega
  have hPdp : P ≤ d p := Nat.le_of_dvd (hdpos p hp) hanchor
  have hm : 0 < m := Finset.prod_pos (fun i hi => hdpos i hi)
  have hpP := (hext p hp).2
  have hPm : P ≤ m := Nat.le_of_dvd hm (hanchor.trans (Finset.dvd_prod_of_mem d hp))
  have hpm : p ≤ m := hpP.trans hPm
  have hnpm : p*m=n := hprod
  have hm3 : 3 ≤ m := by
    by_contra! h
    have he : p=2 := by omega
    have he' : m=2 := by omega
    rw [he,he'] at hnpm
    omega
  obtain ⟨hdiv,hcard⟩ := assigned_base_specs n hn.ne' d hd
  have hB : 0 < B := Finset.prod_pos (fun t ht => pow_pos (Nat.prime_of_mem_primeFactors ht).pos _)
  have hsmall : B ≤ p^(m-1) := sharp_finset _ p d hp2 hp hdpos
    (fun t ht => (hext t ht).2.trans hPdp)
  refine ⟨p,m,B,hprime,hnpm.symm,hm3,hpm,hB,hdiv,hcard,hsmall,(fun t ht => (hext t ht).1),?_⟩
  intro q hq hbig
  exact fresh_coprime n q d hq (fun t ht => lt_of_le_of_lt ((hext t ht).2.trans hPm) hbig)

theorem square_bound (p : ℕ) (hp : 2 ≤ p) : p^2 ≤ 2^(p+1) := by
  by_cases h : p = 2
  · subst p; decide
  have h3 : 3 ≤ p := by omega
  clear h hp
  induction p, h3 using Nat.le_induction with
  | base => decide
  | succ p hp ih =>
    rw [pow_succ 2 (p+1)]
    nlinarith

theorem growth (b B p m : ℕ) (hb : 2 ≤ b) (hp : 2 ≤ p) (hm : 3 ≤ m)
    (hB : B ≤ p^(m-1)) :
    B^2 * (2^(m+1))^(p-1) ≤ (b^(p*m-1))^2 := by
  have hpm : 1 ≤ p*m := Nat.mul_pos (by omega) (by omega)
  have hEq : (p+1)*(m-1)+(m+1)*(p-1) = (p*m-1)*2 := by
    zify [show 1 ≤ m by omega, show 1 ≤ p by omega, hpm]
    ring
  calc
    _ ≤ (p^(m-1))^2 * (2^(m+1))^(p-1) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hB _)
    _ = (p^2)^(m-1) * (2^(m+1))^(p-1) := by rw [← pow_mul p, Nat.mul_comm (m-1), pow_mul p]
    _ ≤ (2^(p+1))^(m-1) * (2^(m+1))^(p-1) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (square_bound p hp) _)
    _ = (2^(p*m-1))^2 := by rw [← pow_mul, ← pow_mul, ← pow_add, hEq, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left (Nat.pow_le_pow_left hb _) _

theorem size_real {b B p m : ℕ} (hb : 2 ≤ b) (hp : 2 ≤ p) (hm : 3 ≤ m)
    (hB0 : 0 < B) (hB : B ≤ p^(m-1)) {x : ℝ} (hx : 0 < x)
    (heq : (B : ℝ) * x^(p-1) = (b : ℝ)^(p*m-1)) :
    (2:ℝ)^(m+1) ≤ x^2 := by
  have h : (B:ℝ)^2 * ((2:ℝ)^(m+1))^(p-1) ≤ ((b:ℝ)^(p*m-1))^2 := by
    exact_mod_cast growth b B p m hb hp hm hB
  rw [← heq, mul_pow, ← pow_mul x, Nat.mul_comm (p-1), pow_mul] at h
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show p-1 ≠ 0 by omega)).mp
  exact (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<(B:ℝ)^2)).mp h

theorem separation {p m : ℕ} (hp : p.Prime) (hm : 3 ≤ m) (hs : ¬ Squarefree (p*m))
    (hleast : ∀ r ∈ (p*m).primeFactors, p ≤ r) : p = m ∨ p^2 ≤ m := by
  by_cases he : p = m
  · exact Or.inl he
  have hmin : p ≤ m.minFac :=
    hleast _ (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),
      dvd_mul_of_dvd_right (Nat.minFac_dvd m) p, Nat.mul_ne_zero hp.ne_zero (by omega)⟩)
  have hcomp : ¬ m.Prime := by
    intro hmp
    exact hs ((Nat.squarefree_mul ((Nat.coprime_primes hp hmp).mpr he)).mpr
      ⟨hp.prime.squarefree, hmp.prime.squarefree⟩)
  exact Or.inr ((Nat.pow_le_pow_left hmin 2).trans (Nat.minFac_sq_le_self (by omega) hcomp))

theorem elementary_window {x : ℝ} (hx : 1 ≤ x) {k : ℕ} (hk : k ≤ 2) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧ (q:ℝ)^k < 10*x^k := by
  have hx0 : 0 < x := by linarith
  have hn : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  obtain ⟨q,hq,hlo,hhi⟩ := Nat.bertrand ⌊x⌋₊ (by omega)
  have hq2 : (q:ℝ) ≤ 2*x := calc
    _ ≤ 2*(⌊x⌋₊:ℝ) := by exact_mod_cast hhi
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.floor_le hx0.le) (by norm_num)
  refine ⟨q,hq,(Nat.floor_lt hx0.le).mp hlo,?_⟩
  calc
    _ ≤ (2*x)^k := pow_le_pow_left₀ (by positivity) hq2 k
    _ = (2:ℝ)^k * x^k := mul_pow _ _ _
    _ < 10*x^k := mul_lt_mul_of_pos_right
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk).trans_lt (by norm_num)) (by positivity)

theorem decimal_size {p m b B : ℕ} (hp : 2 ≤ p) (hm : 3 ≤ m)
    (hb : 10 ≤ b) (hB0 : 0 < B) (hB : B ≤ p^(m-1)) {x : ℝ} (hx : 0 < x)
    (heq : (B:ℝ) * x^(p-1) = (b:ℝ)^(p*m-1)) :
    (50:ℝ)^m ≤ x^2 := by
  have hpm : 1 ≤ p*m := Nat.mul_pos (by omega) (by omega)
  have ht : m*(p-1) ≤ p*m-1 := by
    zify [show 1 ≤ p by omega, hpm]
    nlinarith
  have hN : B^2 * (50^m)^(p-1) ≤ (b^(p*m-1))^2 := calc
    _ = (B^2 * (2^m)^(p-1)) * (5^(m*(p-1)))^2 := by
      rw [show 50 = 2*5^2 by decide, mul_pow, mul_pow, pow_mul 5, mul_assoc]
      congr 2
      simp only [← pow_mul]
      ring_nf
    _ ≤ (B^2 * (2^(m+1))^(p-1)) * (5^(m*(p-1)))^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (by omega)) _))
    _ ≤ (2^(p*m-1))^2 * (5^(p*m-1))^2 := Nat.mul_le_mul (growth 2 B p m (by decide) hp hm hB)
          (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) ht) _)
    _ = (10^(p*m-1))^2 := by rw [← mul_pow, ← mul_pow, show (2:ℕ)*5=10 by decide]
    _ ≤ _ := Nat.pow_le_pow_left (Nat.pow_le_pow_left hb _) _
  have h : (B:ℝ)^2 * ((50:ℝ)^m)^(p-1) ≤ ((b:ℝ)^(p*m-1))^2 := by exact_mod_cast hN
  rw [← heq, mul_pow, ← pow_mul x, Nat.mul_comm (p-1), pow_mul] at h
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show p-1 ≠ 0 by omega)).mp
  exact (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<(B:ℝ)^2)).mp h

-- Digit adapter from @Value-DD, A182750.R1.
lemma len_digits {n m : ℕ} (hn : 0 < n) (h1 : 10 ^ (n - 1) ≤ m) (h2 : m < 10 ^ n) :
    (Nat.digits 10 m).length = n := by
  have a := (Nat.digits_length_le_iff (b := 10) (k := n) (by norm_num) m).2 h2
  have b := (Nat.lt_digits_length_iff (b := 10) (k := n - 1) (by norm_num) m).2 h1
  omega

/-- Only one test for each prime square. The powers have exponents linear in p. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p →
    ∃ q : ℕ, q.Prime ∧ 10^(p+1) < p*q ∧
      10*(p-1)*(p*q) ≤ (10*(p-1)+23)*10^(p+1)

/-- Off the prime squares the starting scale is exponential in p squared.
The relative gap allowed is 2.3/(p-1), of order 1/sqrt(log r) at the threshold. -/
def H2 : Prop := ∀ p r : ℕ, p.Prime → 5 ≤ p → r.Prime → 50^(p^2) ≤ 4*r^2 →
    ∃ q : ℕ, q.Prime ∧ r < q ∧ 10*(p-1)*q ≤ (10*(p-1)+23)*r

theorem gap_power {x y k : ℕ} (hx : 0 < x) (hk : 0 < k)
    (h : 10*k*y ≤ (10*k+23)*x) : y^k < 10*x^k := by
  have hx0 : 0 < (x:ℝ) := by exact_mod_cast hx
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
  have he : 10*(k:ℝ)*y ≤ (10*k+23)*x := by exact_mod_cast h
  have hr : (y:ℝ)/x ≤ 1 + 2.3/k := by
    field_simp
    linarith only [he]
  have hl : (2.3:ℝ) < Real.log 10 := by
    rw [show (10:ℝ) = 2*5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_gt_d9,Real.log_five_gt_d9]
  have ht : ((y:ℝ)/x)^k < 10 := calc
    _ ≤ (Real.exp (2.3/k))^k := pow_le_pow_left₀ (by positivity)
      (hr.trans (by simpa only [add_comm] using Real.add_one_le_exp (2.3/k))) _
    _ = Real.exp 2.3 := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hk0.ne']
    _ < Real.exp (Real.log 10) := Real.exp_lt_exp.mpr hl
    _ = 10 := Real.exp_log (by norm_num)
  rw [div_pow, div_lt_iff₀ (by positivity)] at ht
  exact_mod_cast ht

theorem gap_window (h : H2) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {x : ℝ}
    (hx : 2 ≤ x) (hs : (50:ℝ)^(p^2) ≤ x^2) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧ (q:ℝ)^(p-1) < 10*x^(p-1) := by
  have hx0 : 0 < x := by linarith
  let F := Nat.primesLE ⌊x⌋₊
  have hf : F.Nonempty := ⟨2,Nat.mem_primesLE.mpr
    ⟨Nat.le_floor (by simpa using hx),Nat.prime_two⟩⟩
  let r := F.max' hf
  obtain ⟨hr',hr⟩ := Nat.mem_primesLE.mp (F.max'_mem hf)
  have hrx : (r:ℝ) ≤ x := (Nat.le_floor_iff hx0.le).mp hr'
  have hnext : ∀ q : ℕ, q.Prime → r < q → x < q := by
    intro q hq hqr
    exact lt_of_not_ge (fun hqx => hqr.not_ge (Finset.le_max' F q
      (Nat.mem_primesLE.mpr ⟨Nat.le_floor hqx,hq⟩)))
  obtain ⟨s,hsp,hrs,hsr⟩ := Nat.bertrand r hr.ne_zero
  have hx2 : x < 2*(r:ℝ) := (hnext s hsp hrs).trans_le (by exact_mod_cast hsr)
  have hsize : (50:ℝ)^(p^2) ≤ 4*(r:ℝ)^2 :=
    hs.trans (by nlinarith only [pow_le_pow_left₀ hx0.le hx2.le 2])
  obtain ⟨q,hq,hqr,hu⟩ := h p r hp hp5 hr (by exact_mod_cast hsize)
  refine ⟨q,hq,hnext q hq hqr,?_⟩
  have hpow := gap_power hr.pos (by omega : 0 < p-1) hu
  exact lt_of_lt_of_le (by exact_mod_cast hpow : (q:ℝ)^(p-1) < 10*(r:ℝ)^(p-1))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrx _) (by norm_num))

theorem square_case (h : H1) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ w : ℕ, p*p ∣ w ∧ (Nat.digits 10 w).length = p*p ∧ w.divisors.card = p*p := by
  obtain ⟨q,hq,hl,hu⟩ := h p hp hp5
  have hne : p ≠ q := by
    rintro rfl
    rw [← sq] at hl
    exact hl.not_ge ((square_bound p hp.two_le).trans (Nat.pow_le_pow_left (by decide) _))
  have he : (p+1)*(p-1) = p*p-1 := by
    zify [show 1 ≤ p by omega,show 1 ≤ p*p by nlinarith]
    ring
  have hn := Nat.mul_pos hp.pos hp.pos
  refine ⟨(p*q)^(p-1),?_,len_digits hn ?_ ?_,?_⟩
  · rw [mul_pow, ← sq]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  · rw [← he,pow_mul]
    exact Nat.pow_le_pow_left hl.le _
  · have hh := gap_power (by positivity) (by omega : 0 < p-1) hu
    rwa [← pow_mul,he,← pow_succ',Nat.sub_add_cancel hn] at hh
  · rw [mul_pow, (Nat.coprime_pow_primes (p-1) (p-1) hp hq hne).card_divisors_mul,
        ← ArithmeticFunction.sigma_zero_apply, ← ArithmeticFunction.sigma_zero_apply,
        ArithmeticFunction.sigma_zero_apply_prime_pow hp,
        ArithmeticFunction.sigma_zero_apply_prime_pow hq,show p-1+1=p by omega]


theorem combine (h1 : H1) (h2 : H2) (n : ℕ) (hn : 0 < n) (hs : ¬ Squarefree n)
    (hn4 : n ≠ 4) : ∃ w : ℕ, n ∣ w ∧ (Nat.digits 10 w).length = n ∧ w.divisors.card = n := by
  let b : ℕ := 10
  have hb : 10 ≤ b := le_rfl
  obtain ⟨p,m,B,hp,rfl,hm,hpm,hB0,hd,hc,hB,hmin,hfresh⟩ := sharp_base n hn hs hn4
  by_cases hdiag : 5 ≤ p ∧ p = m
  · rw [← hdiag.2]
    exact square_case h1 hp hdiag.1
  have hp2 := hp.two_le
  let x : ℝ := ((b:ℝ)^(p*m-1) / (B:ℝ)) ^ (1 / ((p-1:ℕ):ℝ))
  have hkr : 0 < ((p-1:ℕ):ℝ) := by exact_mod_cast (show 0 < p-1 by omega)
  have hb0 : 0 < b := by omega
  have hbr : (0:ℝ) < B := by exact_mod_cast hB0
  have ha : 0 < (b:ℝ)^(p*m-1)/(B:ℝ) := by positivity
  have hx : 0 < x := Real.rpow_pos_of_pos ha _
  have heq : (B:ℝ) * x^(p-1) = (b:ℝ)^(p*m-1) := by
    rw [← Real.rpow_natCast]
    dsimp only [x]
    rw [← Real.rpow_mul ha.le, one_div_mul_cancel hkr.ne', Real.rpow_one]
    field_simp
  have hsize := size_real (by omega : 2 ≤ b) hp2 hm hB0 hB hx heq
  have hmx : (m:ℝ) ≤ x := by
    apply (pow_le_pow_iff_left₀ (by positivity) hx.le (by decide : (2:ℕ) ≠ 0)).mp
    exact le_trans (by exact_mod_cast square_bound m (by omega) : (m:ℝ)^2 ≤ (2:ℝ)^(m+1)) hsize
  have hw : ∃ q : ℕ, q.Prime ∧ x < q ∧ (q:ℝ)^(p-1) < 10*x^(p-1) := by
    by_cases h5 : 5 ≤ p
    · have hoff := (separation hp hm hs hmin).resolve_left (fun he => hdiag ⟨h5,he⟩)
      exact gap_window h2 hp h5 (le_trans (by exact_mod_cast (show 2 ≤ m by omega)) hmx)
        ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 50) hoff).trans
          (decimal_size hp2 hm hb hB0 hB hx heq))
    · have hp4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
      exact elementary_window (le_trans (by exact_mod_cast (show 1 ≤ m by omega)) hmx) (by omega)
  obtain ⟨q,hq,hlo,hhi⟩ := hw
  have hqm : m < q := by exact_mod_cast hmx.trans_lt hlo
  refine ⟨B * q^(p-1), dvd_mul_of_dvd_left hd _, len_digits hn ?_ ?_, ?_⟩
  · have hl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hlo.le (p-1)) hbr.le
    rw [heq] at hl
    exact_mod_cast hl
  · have hu : (B:ℝ) * (q:ℝ)^(p-1) < (b:ℝ)^(p*m) := calc
      _ < (B:ℝ) * (10*x^(p-1)) := mul_lt_mul_of_pos_left hhi hbr
      _ = 10 * (b:ℝ)^(p*m-1) := by rw [← heq]; ring
      _ ≤ (b:ℝ) * (b:ℝ)^(p*m-1) := mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (by positivity)
      _ = (b:ℝ)^(p*m) := by rw [← pow_succ', Nat.sub_add_cancel hn]
    exact_mod_cast hu
  · have hco := (hfresh q hq hqm).pow_right (p-1)
    rw [hco.card_divisors_mul, hc, ← ArithmeticFunction.sigma_zero_apply,
      ArithmeticFunction.sigma_zero_apply_prime_pow hq, show p-1+1 = p by omega, Nat.mul_comm]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a182750.main := by
  intro h1 h2
  exact combine h1 h2

end OMA.R_oeis_a182750_R2
