import OMAReductions.R_oeis_a210722_R1
import Mathlib

namespace OeisA210722R1H1
private def maskB : ℕ := 585619824295159980
private def primB : ℕ := 1922760350154212639070

private def isPrime_small (n : ℕ) : Bool :=
  if n ≤ 59 then Nat.testBit maskB n else (Nat.gcd n primB == 1)

private lemma isPrime_small_le : (List.range 60).all (fun n => isPrime_small n == decide n.Prime) = true := by
  decide +kernel

private lemma primB_eq : primB = ∏ p ∈ (Finset.range 60).filter Nat.Prime, p := by
  decide +kernel

private lemma primB_dvd_of_prime (p : ℕ) (hp : p.Prime) (hle : p ≤ 59) : p ∣ primB := by
  rw [primB_eq]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)

private lemma isPrime_small_iff (n : ℕ) (hn : n ≤ 3720) : isPrime_small n = true ↔ n.Prime := by
  by_cases hle : n ≤ 59
  · have h := List.all_eq_true.mp isPrime_small_le n (List.mem_range.mpr (by omega))
    simp only [beq_iff_eq] at h
    rw [h, decide_eq_true_eq]
  · simp only [isPrime_small, hle, ↓reduceIte, beq_iff_eq]
    constructor
    · intro hgcd
      by_contra hnp
      have hne1 : n ≠ 1 := by omega
      have hmp : n.minFac.Prime := Nat.minFac_prime hne1
      have hmd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hmle : n.minFac ≤ 59 := by
        by_contra hgt
        have hnext : 61 ≤ n.minFac := by
          have hgap : (List.range 1).all (fun k => !decide (60 + k).Prime) = true := by decide +kernel
          by_contra hlt
          have hk := List.all_eq_true.mp hgap (n.minFac - 60) (List.mem_range.mpr (by omega))
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hk
          rw [show 60 + (n.minFac - 60) = n.minFac by omega] at hk
          exact hk hmp
        nlinarith
      have hdp : n.minFac ∣ primB := primB_dvd_of_prime _ hmp hmle
      have hdg : n.minFac ∣ Nat.gcd n primB := Nat.dvd_gcd hmd hdp
      rw [hgcd] at hdg
      exact hmp.ne_one (Nat.eq_one_of_dvd_one hdg)
    · intro hp
      rw [primB_eq]
      exact Nat.Coprime.prod_right fun q hq => by
        have hq' := Finset.mem_filter.mp hq
        have hql : q < 60 := Finset.mem_range.mp hq'.1
        exact (Nat.coprime_primes hp hq'.2).mpr (by omega)

private def IsPract (m : ℕ) : Prop :=
  0 < m ∧ ∀ k : ℕ, k ≤ ∑ d ∈ m.divisors, d → ∃ s : Finset ℕ, s ⊆ m.divisors ∧ ∑ d ∈ s, d = k

private lemma isPract_one : IsPract 1 := by
  refine ⟨by omega, fun k hk => ?_⟩
  simp only [Nat.divisors_one, Finset.sum_singleton] at hk
  have : k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl
  · exact ⟨∅, Finset.empty_subset _, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩

private lemma exists_digits_le (S p : ℕ) (hp : 2 ≤ p) (hstep : p ≤ S + 1) :
    ∀ e k : ℕ, k ≤ S * ∑ j ∈ Finset.range (e + 1), p ^ j →
      ∃ f : ℕ → ℕ, (∀ j ≤ e, f j ≤ S) ∧ ∑ j ∈ Finset.range (e + 1), f j * p ^ j = k
  | 0, k, hk => by
      simp at hk ⊢
      exact ⟨fun _ => k, hk, rfl⟩
  | e + 1, k, hk => by
      have hgeom : ∑ j ∈ Finset.range (e + 2), p ^ j = 1 + p * ∑ j ∈ Finset.range (e + 1), p ^ j := by
        rw [Finset.sum_range_succ', pow_zero, add_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ']
      rw [hgeom, mul_add, mul_one] at hk
      set M := S * ∑ j ∈ Finset.range (e + 1), p ^ j
      have hMul : S * (p * ∑ j ∈ Finset.range (e + 1), p ^ j) = p * M := by ring
      rw [hMul] at hk
      have hqr : ∃ q r : ℕ, q ≤ M ∧ r ≤ S ∧ r + p * q = k := by
        by_cases hle : k ≤ p * M
        · refine ⟨k / p, k % p, ?_, ?_, ?_⟩
          · exact Nat.div_le_of_le_mul hle
          · have := Nat.mod_lt k (show 0 < p by omega); omega
          · have := Nat.div_add_mod k p; omega
        · refine ⟨M, k - p * M, le_rfl, by omega, by omega⟩
      rcases hqr with ⟨q, r, hqM, hrS, hkr⟩
      obtain ⟨g, hgS, hgsum⟩ := exists_digits_le S p hp hstep e q hqM
      refine ⟨fun j => match j with | 0 => r | j' + 1 => g j', ?_, ?_⟩
      · intro j hj
        cases j with
        | zero => exact hrS
        | succ j' => exact hgS j' (by omega)
      · rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm]
        have htail : ∑ x ∈ Finset.range (e + 1), g x * p ^ (x + 1) = p * q := by
          rw [← hgsum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [pow_succ']; ring
        rw [htail, hkr]

private lemma mul_pow_inj {a p : ℕ} (hp : p.Prime) (hcop : Nat.Coprime a p)
    {u1 u2 j1 j2 : ℕ} (hu1 : u1 ∣ a) (hu2 : u2 ∣ a) (heq : u1 * p ^ j1 = u2 * p ^ j2) :
    u1 = u2 ∧ j1 = j2 := by
  have hc1 : ¬ p ∣ u1 := fun h => hp.ne_one (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd (dvd_trans h hu1) dvd_rfl))
  have hc2 : ¬ p ∣ u2 := fun h => hp.ne_one (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd (dvd_trans h hu2) dvd_rfl))
  have hj : j1 = j2 := by
    rcases lt_trichotomy j1 j2 with hlt | he | hgt
    · exfalso
      have h1 : p ^ j1 * u1 = p ^ j1 * (u2 * p ^ (j2 - j1)) := by
        have : p ^ j2 = p ^ j1 * p ^ (j2 - j1) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
        rw [this] at heq; linarith
      have h2 : u1 = u2 * p ^ (j2 - j1) := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos j1) h1
      have h3 : p ∣ p ^ (j2 - j1) := dvd_pow_self p (by omega)
      exact hc1 (h2 ▸ dvd_mul_of_dvd_right h3 u2)
    · exact he
    · exfalso
      have h1 : p ^ j2 * (u1 * p ^ (j1 - j2)) = p ^ j2 * u2 := by
        have : p ^ j1 = p ^ j2 * p ^ (j1 - j2) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
        rw [this] at heq; linarith
      have h2 : u1 * p ^ (j1 - j2) = u2 := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos j2) h1
      have h3 : p ∣ p ^ (j1 - j2) := dvd_pow_self p (by omega)
      exact hc2 (h2 ▸ dvd_mul_of_dvd_right h3 u1)
  subst hj
  exact ⟨Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos j1) heq, rfl⟩

private lemma divisors_mul_prime_pow_eq {a p e : ℕ} (ha : 0 < a) (hp : p.Prime) (hcop : Nat.Coprime a p) :
    (a * p ^ e).divisors = (a.divisors ×ˢ Finset.range (e + 1)).image (fun x => x.1 * p ^ x.2) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨hd, _⟩
    set u := Nat.gcd d a
    have hud : u ∣ d := Nat.gcd_dvd_left d a
    have hua : u ∣ a := Nat.gcd_dvd_right d a
    set v := d / u
    have huv : u * v = d := Nat.mul_div_cancel' hud
    have hu_pos : 0 < u := Nat.gcd_pos_of_pos_right d ha
    have hv_cop : Nat.Coprime v (a / u) := by
      have h := Nat.coprime_div_gcd_div_gcd hu_pos
      exact h
    have hv_dvd : v ∣ (a / u) * p ^ e := by
      have h1 : u * v ∣ u * ((a / u) * p ^ e) := by
        rw [huv, ← mul_assoc, Nat.mul_div_cancel' hua]; exact hd
      exact (mul_dvd_mul_iff_left (by omega)).mp h1
    have hv_pe : v ∣ p ^ e := hv_cop.dvd_of_dvd_mul_left hv_dvd
    obtain ⟨j, hje, hv_eq⟩ := (Nat.dvd_prime_pow hp).mp hv_pe
    exact ⟨u, j, ⟨⟨hua, by omega⟩, by omega⟩, hv_eq ▸ huv⟩
  · rintro ⟨u, j, ⟨⟨hua, _⟩, hje⟩, rfl⟩
    refine ⟨mul_dvd_mul hua (pow_dvd_pow p (by omega)), ?_⟩
    exact mul_ne_zero (by omega) (pow_ne_zero e hp.ne_zero)

private lemma sum_divisors_mul_prime_pow {a p e : ℕ} (ha : 0 < a) (hp : p.Prime) (hcop : Nat.Coprime a p) :
    ∑ d ∈ (a * p ^ e).divisors, d = (∑ u ∈ a.divisors, u) * ∑ j ∈ Finset.range (e + 1), p ^ j := by
  rw [divisors_mul_prime_pow_eq ha hp hcop, Finset.sum_image]
  · rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at hx hy
    obtain ⟨h1, h2⟩ := mul_pow_inj hp hcop hx.1.1 hy.1.1 hxy
    exact Prod.ext h1 h2

private lemma isPract_mul_prime_pow {a p e : ℕ} (ha : IsPract a) (hp : p.Prime) (hcop : Nat.Coprime a p)
    (hstep : p ≤ (∑ d ∈ a.divisors, d) + 1) : IsPract (a * p ^ e) := by
  classical
  refine ⟨Nat.mul_pos ha.1 (pow_pos hp.pos e), fun k hk => ?_⟩
  rw [sum_divisors_mul_prime_pow ha.1 hp hcop] at hk
  obtain ⟨f, hfS, hfsum⟩ := exists_digits_le (∑ d ∈ a.divisors, d) p hp.two_le hstep e k hk
  have hchoose : ∀ j : ℕ, ∃ s : Finset ℕ, s ⊆ a.divisors ∧ (j ≤ e → ∑ u ∈ s, u = f j) := by
    intro j
    by_cases hj : j ≤ e
    · obtain ⟨s, hs1, hs2⟩ := ha.2 (f j) (hfS j hj)
      exact ⟨s, hs1, fun _ => hs2⟩
    · exact ⟨∅, Finset.empty_subset _, fun h => absurd h hj⟩
  choose s hs_sub hs_sum using hchoose
  set T := ((Finset.range (e + 1)).sigma (fun j => s j)).image (fun x => x.2 * p ^ x.1)
  refine ⟨T, ?_, ?_⟩
  · intro d hd
    simp only [T, Finset.mem_image, Finset.mem_sigma, Finset.mem_range] at hd
    rcases hd with ⟨⟨j, u⟩, ⟨hj, hu⟩, rfl⟩
    rw [divisors_mul_prime_pow_eq ha.1 hp hcop]
    exact Finset.mem_image.mpr ⟨(u, j), Finset.mem_product.mpr ⟨hs_sub j hu, Finset.mem_range.mpr hj⟩, rfl⟩
  · rw [Finset.sum_image]
    · rw [Finset.sum_sigma, ← hfsum]
      refine Finset.sum_congr rfl fun j hj => ?_
      dsimp only
      rw [← Finset.sum_mul, hs_sum j (by have := Finset.mem_range.mp hj; omega)]
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_sigma] at hx hy
      have hx1 : x.2 ∣ a := (Nat.mem_divisors.mp (hs_sub x.1 hx.2)).1
      have hy1 : y.2 ∣ a := (Nat.mem_divisors.mp (hs_sub y.1 hy.2)).1
      obtain ⟨hu, hj⟩ := mul_pow_inj hp hcop hx1 hy1 hxy
      exact Sigma.ext hj (heq_of_eq hu)

private def stripPow : ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, m, _ => (0, m, 1)
  | fuel + 1, m, p =>
      if p ≤ 1 then (0, m, 1)
      else if m % p == 0 then
        let res := stripPow fuel (m / p) p
        (res.1 + 1, res.2.1, 1 + p * res.2.2)
      else (0, m, 1)

private lemma stripPow_spec {p : ℕ} (hp : p.Prime) :
    ∀ fuel m, 0 < m → m < 2 ^ fuel →
      let res := stripPow fuel m p
      m = res.2.1 * p ^ res.1 ∧ ¬ p ∣ res.2.1 ∧ 0 < res.2.1 ∧
      res.2.2 = ∑ j ∈ Finset.range (res.1 + 1), p ^ j
  | 0, m, hm0, hm => by omega
  | fuel + 1, m, hm0, hm => by
      simp only [stripPow]
      have hp1 : ¬ p ≤ 1 := by have := hp.two_le; omega
      simp only [hp1, ↓reduceIte]
      split_ifs with hmod
      · simp only [beq_iff_eq] at hmod
        have hpd : p ∣ m := Nat.dvd_of_mod_eq_zero hmod
        have hmul : p * (m / p) = m := Nat.mul_div_cancel' hpd
        have hqpos : 0 < m / p := by
          match h0 : m / p with
          | 0 => rw [h0, mul_zero] at hmul; omega
          | _ + 1 => exact Nat.succ_pos _
        have hqlt : m / p < 2 ^ fuel := by
          have hp2 := hp.two_le
          have : 2 * (m / p) ≤ p * (m / p) := Nat.mul_le_mul_right _ hp2
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          omega
        obtain ⟨h1, h2, h3, h4⟩ := stripPow_spec hp fuel (m / p) hqpos hqlt
        refine ⟨?_, h2, h3, ?_⟩
        · dsimp only
          rw [pow_succ]
          calc m = p * (m / p) := hmul.symm
            _ = p * ((stripPow fuel (m / p) p).2.1 * p ^ (stripPow fuel (m / p) p).1) := by rw [← h1]
            _ = (stripPow fuel (m / p) p).2.1 * (p ^ (stripPow fuel (m / p) p).1 * p) := by ring
        · dsimp only
          rw [h4]
          symm
          rw [Finset.sum_range_succ', pow_zero, add_comm]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [pow_succ']
      · simp only [beq_iff_eq] at hmod
        refine ⟨by simp, fun hd => hmod (Nat.mod_eq_zero_of_dvd hd), hm0, by simp⟩

private def isPractAux : ℕ → ℕ → ℕ → Bool
  | 0, m, _ => m == 1
  | fuel + 1, m, sig =>
      if m == 0 then false
      else if m == 1 then true
      else
        let p := m.minFac
        if p ≤ sig + 1 then
          let res := stripPow (fuel + 1) m p
          isPractAux fuel res.2.1 (sig * res.2.2)
        else false

private lemma isPractAux_spec :
    ∀ fuel m acc sig, 0 < m → m < 2 ^ fuel → IsPract acc → Nat.Coprime acc m →
      sig = ∑ d ∈ acc.divisors, d →
      isPractAux fuel m sig = true → IsPract (acc * m)
  | 0, m, acc, sig, hm0, hm, hacc, _, _, _ => by omega
  | fuel + 1, m, acc, sig, hm0, hm, hacc, hcop, hsig, haux => by
      simp only [isPractAux] at haux
      have hm_ne0 : (m == 0) = false := beq_false_of_ne (by omega)
      simp only [hm_ne0, Bool.false_eq_true, ↓reduceIte] at haux
      by_cases hm1 : m = 1
      · subst hm1; simpa using hacc
      · have hm_ne1 : (m == 1) = false := beq_false_of_ne hm1
        simp only [hm_ne1, Bool.false_eq_true, ↓reduceIte] at haux
        set p := m.minFac
        have hp : p.Prime := Nat.minFac_prime hm1
        have hpd : p ∣ m := Nat.minFac_dvd m
        split_ifs at haux with hstep
        obtain ⟨hm_eq, hndvd, hr_pos, hsum_eq⟩ := stripPow_spec hp (fuel + 1) m hm0 hm
        set res := stripPow (fuel + 1) m p
        have hcop_p : Nat.Coprime acc p := hcop.coprime_dvd_right hpd
        have hacc' : IsPract (acc * p ^ res.1) := isPract_mul_prime_pow hacc hp hcop_p (hsig ▸ hstep)
        have hsig' : sig * res.2.2 = ∑ d ∈ (acc * p ^ res.1).divisors, d := by
          rw [sum_divisors_mul_prime_pow hacc.1 hp hcop_p, hsig, hsum_eq]
        have hcop_r1 : Nat.Coprime acc res.2.1 := hcop.coprime_dvd_right ⟨p ^ res.1, hm_eq⟩
        have hcop_r2 : Nat.Coprime (p ^ res.1) res.2.1 :=
          (hp.coprime_iff_not_dvd.mpr hndvd).pow_left res.1
        have hcop' : Nat.Coprime (acc * p ^ res.1) res.2.1 := hcop_r1.mul_left hcop_r2
        have hr_lt : res.2.1 < 2 ^ fuel := by
          have he_pos : 0 < res.1 := by
            by_contra he0; have : res.1 = 0 := by omega
            rw [this, pow_zero, mul_one] at hm_eq
            exact hndvd (hm_eq ▸ hpd)
          have hp2 : 2 ≤ p ^ res.1 := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
          have : 2 * res.2.1 ≤ res.2.1 * p ^ res.1 := by
            rw [mul_comm]; exact Nat.mul_le_mul_left _ hp2
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          omega
        have hfinal := isPractAux_spec fuel res.2.1 (acc * p ^ res.1) (sig * res.2.2) hr_pos hr_lt hacc' hcop' hsig' haux
        have heq_prod : acc * p ^ res.1 * res.2.1 = acc * m := by
          rw [hm_eq]; ring
        rwa [heq_prod] at hfinal

private def isPractFast (fuel m : ℕ) : Bool :=
  (0 < m) && isPractAux fuel m 1

private lemma isPractFast_spec (fuel m : ℕ) (hm : m < 2 ^ fuel) (h : isPractFast fuel m = true) : IsPract m := by
  simp only [isPractFast, Bool.and_eq_true, decide_eq_true_eq] at h
  have := isPractAux_spec fuel m 1 1 h.1 hm isPract_one (Nat.coprime_one_left m) (by simp) h.2
  simpa using this


private lemma practical_of_isPractFast (m : ℕ) (hm : m < 2 ^ 14) (h : isPractFast 14 m = true) :
    OMA.S_oeis_a210722.Practical m :=
  isPractFast_spec 14 m hm h

private def sumDivLe (m k : ℕ) : ℕ :=
  ((List.range (k + 1)).filter (fun d => decide (0 < d) && decide (m % d = 0))).sum

private lemma sumDivLe_eq (m k : ℕ) (hm : 0 < m) :
    sumDivLe m k = ∑ d ∈ m.divisors.filter (· ≤ k), d := by
  unfold sumDivLe
  have hnodup : ((List.range (k + 1)).filter (fun d => decide (0 < d) && decide (m % d = 0))).Nodup :=
    (List.nodup_range).filter _
  have hts := List.sum_toFinset (id : ℕ → ℕ) hnodup
  simp only [List.map_id, id_eq] at hts
  rw [← hts]
  congr 1
  ext d
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨hdlt, hdpos, hmod⟩
    exact ⟨⟨Nat.dvd_of_mod_eq_zero hmod, Nat.ne_of_gt hm⟩, by omega⟩
  · rintro ⟨⟨hdvd, _⟩, hdle⟩
    exact ⟨by omega, Nat.pos_of_dvd_of_pos hdvd hm, Nat.mod_eq_zero_of_dvd hdvd⟩

private def findGapAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, k, acc =>
    if m % k == 0 then findGapAux m fuel (k + 1) (acc + k)
    else if acc < k then k
    else findGapAux m fuel (k + 1) acc

private def hasGap (m : ℕ) : Bool :=
  (m == 0) ||
    let k := findGapAux m m 1 0
    decide (1 ≤ k) && decide (k ≤ m) && decide (sumDivLe m k < k)

private lemma not_practical_of_hasGap (m : ℕ) (h : hasGap m = true) :
    ¬ OMA.S_oeis_a210722.Practical m := by
  simp only [hasGap, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rintro ⟨hmpos, hall⟩
  rcases h with rfl | ⟨⟨hk1, hkm⟩, hgap⟩
  · omega
  · set k := findGapAux m m 1 0
    rw [sumDivLe_eq m k hmpos] at hgap
    have hkle : k ≤ ∑ d ∈ m.divisors, d :=
      le_trans hkm (Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _)
        (Nat.mem_divisors.mpr ⟨dvd_rfl, Nat.ne_of_gt hmpos⟩))
    obtain ⟨s, hs, hsum⟩ := hall k hkle
    have hsub : s ⊆ m.divisors.filter (· ≤ k) := by
      intro d hd
      refine Finset.mem_filter.mpr ⟨hs hd, ?_⟩
      rw [← hsum]
      exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
    have hle : ∑ d ∈ s, d ≤ ∑ d ∈ m.divisors.filter (· ≤ k), d :=
      Finset.sum_le_sum_of_subset hsub
    omega

private def pArr : Array ℕ := #[3, 5, 7, 17, 19, 29, 31, 41, 79, 89, 127, 197, 199, 271, 307, 379, 449, 461, 463, 521, 701, 727, 811, 859, 881, 919, 929, 967, 991, 1217, 1231, 1289, 1301, 1409, 1471, 1481, 1483, 1567, 1721, 1889, 1951, 1999, 2129, 2393, 2441, 2549, 2551, 2729, 2753, 2861, 2969]
private def qArr : Array ℕ := #[4, 6, 12, 18, 30, 42, 60, 72, 108, 150, 180, 192, 198, 228, 240, 270, 312, 348, 420, 432, 462, 522, 570, 600, 660, 810, 828, 858, 882, 1020, 1032, 1050, 1092, 1152, 1230, 1290, 1302, 1320, 1428, 1452, 1482, 1488, 1620, 1722, 1872, 1932, 1950, 1998, 2028, 2088, 2112, 2130, 2142, 2268, 2310, 2340, 2550, 2592, 2688, 2730, 2790, 2970, 3000]

private lemma pArr_ok : (List.range 51).all (fun i =>
    let p := pArr[i]!
    decide (p ≤ 3000) && isPrime_small p && isPractFast 14 (p - 1) && isPractFast 14 (p + 1)) = true := by
  decide +kernel

private lemma qArr_ok : (List.range 63).all (fun i =>
    let q := qArr[i]!
    decide (q ≤ 3000) && isPrime_small (q - 1) && isPrime_small (q + 1) && isPractFast 14 q) = true := by
  decide +kernel

private def isExc (n : ℕ) : Bool :=
  n == 1 || n == 2 || n == 3 || n == 4 || n == 5 || n == 6 || n == 7 || n == 8 || n == 10 || n == 520 || n == 689 || n == 740

private def okOne (n v : ℕ) : Bool :=
  if n == 0 || 3000 < n || isExc n then true
  else
    let pi := v % 128
    let qi := (v >>> 7) % 128
    let k := v >>> 14
    decide (pi < 51) && decide (qi < 63) &&
    decide ((2 - n % 2) * pArr[pi]! + qArr[qi]! + 2 ^ k = n)

private def checkWord : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | base, w, k + 1 => okOne base (w % 262144) && checkWord (base + 1) (w >>> 18) k

private lemma checkWord_spec : ∀ k base w, checkWord base w k = true →
    ∀ i, base ≤ i → i < base + k → ∃ v, okOne i v = true
  | 0, _, _, _, _, h1, h2 => by omega
  | k + 1, base, w, h, i, h1, h2 => by
    simp only [checkWord, Bool.and_eq_true] at h
    by_cases hi : i = base
    · subst hi; exact ⟨w % 262144, h.1⟩
    · exact checkWord_spec k (base + 1) (w >>> 18) h.2 i (by omega) (by omega)

private def checkWords : ℕ → List ℕ → Bool
  | _, [] => true
  | base, w :: ws => checkWord base w 64 && checkWords (base + 64) ws

private lemma checkWords_spec : ∀ base ws, checkWords base ws = true →
    ∀ i, base ≤ i → i < base + 64 * ws.length → ∃ v, okOne i v = true
  | _, [], _, _, h1, h2 => by simp at h2; omega
  | base, w :: ws, h, i, h1, h2 => by
    simp only [checkWords, Bool.and_eq_true] at h
    simp only [List.length_cons, Nat.mul_add, mul_one] at h2
    by_cases hi : i < base + 64
    · exact checkWord_spec 64 base w h.1 i h1 hi
    · exact checkWords_spec (base + 64) ws h.2 i (by omega) (by omega)

private def cw0 : List ℕ := [3944206362989692568603700953037944660471675887489444467757379461844061658214090829322827856134360473090214222333357865438859008046353868785235273821270156753197106203143385357418099739412850939953993748344700480741318435121612291400533998133599803167148251249773812958739326178370161805965056658602161348085266104292277042532042447153853185916928, 4062940094978923037313749344761170840327941939369902419796520134720727015707131664888304912803397892815023631610526669875390725073445647326699143321715258696368044658138481919841507217090454334473219464526881756973550507385609429255916361679270467956599054034107229802441286588358831992711667900049783209514171194065683816915000228205184233259013, 7828105326480204576233525372607855300082476450251528740612652237697668644255516549126214735465512717610941377182773803576980381821685578798045210225106490216428174112117176531101921395963948512770544814201221706335950108995827530210426798192178601188404091087096374905745516358034580136369549724389137966709790107693767196542049921186754926248583, 11859075702506833814178381016535808722042707119230952289363974664010352263642826108984904986294071942160753466596478938857730449093885187783157585955455192691426339925647593230980588263277042393680563091586644515383167377669469947900000686745243427819077352912282564155332413994278652459574780478933446707502965660763570567700840776183561328541961, 4213701422290901948294521611025226374271582498217169913640161565464691322980804447851226239006208754943214239409552339473949802483149030063259265910882281832885806308647963565889128618048550151362364593366016156444058628100692101751474498391233676697119746706093550670448732745298509715759363246541386273102553222568319644303197045460655240398214, 7858938577422467459190895664050283673336940364897322060354180712824018269787248729751839325238125812391108725753991379963297124913793285702425516392872437347673097280115339296248491915167860446663268712714256048945884822544036314271402979338687106232571397169305257722190918112487050032218510473812266287543693314893256292997911631092098207860736, 11652558851973258880138142886144605372718344182602513536165545913311359951545002369450227297557857695070493177822606273627080106587884350122617499572904172533787692428234135964742974940118104404517081111762312765708184923735685363923296168598714104749476524334625798594455283061783611813068412652381428849247176311543960004381795279714845770664067, 4006250025644459996540994045049609430076783763250051494968623990520877602583835680191206749528176974088227898521832757792019141137395718053776827665297449761001774231361604050116683516981338495221026216306206304321024003962522986377037860534167455724666112532359838077423980897407531426585434989917079560568535596905525442334687513175385599395210, 4480410132062711409203498141320546339676119346686893010136890089919000230931351850520309345859616297240007135761999502796067971842357801591147611320063893666117965290116755334702955545475183847890447795224226551768814119450059307498650501482085843162812874310642447179759062948185055337557949087677745274235025864898733779683641876507581310372355, 12040159136366488874800047717428714764655490176595910004855210922888223172107135763524505161255431864828220737956369782326920132254018311864007763532718143841853367941887330815469883273780829243811740331350143927051504629520995062298188596501530098091377811114543385281163932983394785030210713500316938125222513754436917155688948332985371987297547, 4126414183478028756049207662007635934299820025537345027395038714799503402756068474939585317819288653687360635304081908625437627168170195448612173342449262441950532496958282184227086750273620156529880487523041250449125329334038010803838258500405381429118383714049052917172331973738865667836304283833698520787880135271133131262993567361444431546124, 23362008099704131156841941346173891986404183795648650486189081189091123696071322458738454281025788446919104901336983043389559771959223811161402234540887836673555554275706526564915016637081658968463284690309723915742653364050745688580280430886248827089277018933369475642707003865996949749578803868547970016141535108221470658665510122963192802478729, 3918043499934684631265314765870722994335949563789159613083002443111404068238288548132337714064997474524444413797006626882107524072366325592843050576541639275595384721626129327837351873222240844354300600513089170533704075347303159410290076373090241804366206885708489247309951766730657185053911422598365480414388754681227561763770811530004881244303, 3888627002742416867127982913921058310850667993239498111297940006733793490602070487785257296019217801977199861923973918913094278339728495596525924864893702769185426768559375994070875394543754433194700676793569116494094411829250595017884039389349381371490829065776712458278457333239676793343522423614063931523829149171144141124649432235506042684303, 8039757332134954780620824920199844442249972238049720717336392403866499826013409986528153880957076082738039566646618032582318139338804277341917492222074755425930287880683084978615740473421486254745668127572028675450233246533591458812558682868474165699772259104960130350162172767086471227778573011520036410015776308829289364147879805788686318603399, 3949340844253500243517594205897303557817343586744272467673284956337781456193319337710349116171059960238528878070262086409676276352416479749121428651897337376126450386984547048961298736075639107284220526145111830306925964390102358264004224161763572350095519732718338459097693198740984207456022815972304659177558588872050986800883397356465183802128]
private def cw1 : List ℕ := [11744717482744546128123253260491468417532511806157932004339245407919775873546594449207379731465278723430080855575949717902455676336008590923872216374771811873471838861285645321403460443613768605338323636781592625597637643864649210967332170178610426456240022139400189014351589676021321167618815283299658122986370978938171680089731848257564496153992, 7951580883687706845328512370272593052290524070739963147456613759692149983690022325383313728717876268116723731490177672202709087496701511195841819029642904430302143256253528237976605542970145079357281280992526012712409564557836677064552315196612574545211481029844649919144005166726931609284612869900169041834543863651072035249892518483346553864851, 11894313174808465490788355534542850605081662782092049905855507235022292086078089806981105941042391449117239089593420512971996072336840179536642700199891218893700888280485638109837450065157800453003949754575017132589721610493643464482927768171963662952061399766560874098416240523513454650157964892944690674505075836343695706627148493112619049174035, 4009271319817151940295719978085942879386832078557146735131262643821855988839378143721947719342375460937112343068196898905478686787885091393220152586473774328573341010213478578731563847580918564844814998998818266612341544231717587564983629700250122243784502455178603810224045941370117243935371811294652486976682846444368853369437858169622747171726, 7892514648350905337456461887037370286836896236169217598545418649524558276941106896356014210418694787031741118295813915914230033508834666861545607297040137528079330465911642288193324950366444745085744396611577585968581888838559588007937478318295124575183966475090163331516834470927029763063416558752966414635642904375869660004820877687283377802763, 8279430133063303344556181355142301382637952031803259940718474199324397671272741153185548577589702225203057762879156388720427187464420267735182175958428970020795976817656427748891831263077334687545335535284686570943601706671813962740025234378405311621700527389055713868282248165888942564552804754984894812945088358802357095943829033034234776799505, 4010204056373450484996620393023691135300757745111146249629200559927033998937534639775114927816404331630098873738169847265092091554134694190100050477870405256986927357431967630855102238904633417458896722604051187537991756641738471381267031350199190863260973839949430219269587284836157516964624962385279365023669843684467229739714714726772435861524, 7833735342968428285312578696094244034719334480017350989806138170981773190267985599307930206079084825531453800689360511332711738332362055412107991178198551743521169989230140726940009261536208237132835130833010201263851906338293637735461507140328871599153095667418594040247972764726267822841122281033998526360265498565487239276294295255091317869328, 3951412205701434039784290841968870746635998645627681708770480955237918038794360242500594218419576144360726349627854451603768984166923206541446916671333818831717858738625718290124228367744091828090399757773434392780585534486545138722062900789637981922163039348730968207702916482592049006657424392994976475254406718404957428255844261165884673905543, 4130150011163984756824597443620251129304112833168676909356678275836143882404251340840794647117655437784216224687170156821817112295874540054251337886018355935580566508376675740208921536947070430621921417694337047065842646234461321374128626570048900677153035222145242884565028073534486059469273539696668586985629302623999557238881930649351853756301, 3832152635996457157927862931272230970998058930404985185342262112821268634484367985190022337120884356865522157755436502248774556637309746117266214983170567544241150650957437208162792605587255828728117169183762790904046954532273216355561971188624502320266770113132990218997534146848240859819201711440129190795143030845560443298927976117004496049161, 5021368032185244212891419475334336013848956793649072241912472010194386049210530103723707158259432700683594747050987211326679540712991427544132775745717388771076803513077770493897127565894491781404171805737406854021276877968924641449650504148206740217299423226857158351976729918157868818551469610459630671177441544052919040125766051645338661965072, 4813641914334968390740687713547907291543654390201396994439153625770866332613390807096159518892944197800589827005684559883754445813576189570787857473257401651447282818029417967969098791622417860657736297058575956061400283688108814664036157582852378505834988350685023862473188370771052474492315185699861139012461409729169164856822289674841871631255, 8162969112827501961007281955511526864442144889111309129125735246268914766650284798953475879125120008738245958607381161201833682527616353039453342975122655636817909951030181946831371581490645161520811112533508414033922531255622650548972512302404263398184372499097688319743927702144368406549256872521136915798064122581974746635528637117100962385043, 3952141100080329743683447015649787387780967497836662226962216781329397522394810849555395980207666127658556080002046529621190906973500090003419523117882611009968362393979256589990086329100372678290451746269094592898671399100376298939341457307239617145689452126560859174996729968456611774463853025497956086804331367260294566414261901839460019749658, 4606669423510432448396607144661254229015823655029433257863351408831101993873886185256163738620576321041036661088768351802681289263946458191414128538860380096086361644528414102578568974603994278547406494451578227888888368875031354335957224478823068256662662458814333942283017223256262046366093012419006773596586773602952029816040247088110356185755]
private def cw2 : List ℕ := [7895079167270095292908218752814495831165801818171521588082704306023303795138862783921097989589314980438308446838761605962526246974880184732004630873915921717681398274432165609232506139329430774319096743896782909434023137353073398042672933050376463077475489780619400177306771354603166316453990357648140555724020729829697993523515627394998480471960, 5377905235032242427064769651423136835287189138084465501215006664189286255693897755193765495727254559068106933815977595073077550469155206511254053232727237239262939747884551614762566529612317174335801924940790619768586200542445166975518567451088627510186079205813695723410251085695329196460107491960373703717710434522773970881293726370540174723224, 4072059704318154981800049498998740266385467350198117104399922883662261004369260675681310415043761296712456863879833473103049153408769490034381110187457195517431876147468990488262451453167242129360184765282237828685419115796137799429656265927437040460512772012349387276457394701190369614460970414270593562307312688919428991761625297144400727000476, 8163670087877830856543192504795410139611392916794044267338222156048794586577220538453086078868259309348378360117765243601841999511959277060305317537972936683765762205346195738873394861829888755216487150452935452023259237191916737303502880613793624770597554394561438103941951721849929234395796005065072764007745135954117164464676142439592125336088, 4668043435364005026087709538127882296307627571793635100395192115367367964418326447533454595695470691307271148055749783975872756581537937652450465133906075647075120414004356039290508388378439528412183067650225072480872681486291527194459573560854373243742083343255537338481908455447664364134314738750498233162934736734105608867162435301349931637379, 4697197977440181998285194737902320526659730176305823582984849283361247137181804437139779781697989614234804206567543852658586541324313869788202326412043445980381373068143362549445189648335886050327859002651997615241655371305019555684906337872638811918103595470052686854557566857084512356298378415332526410918105057646193721460684473857273964284315, 8520699752197360964275702356441775947547684912585945634317136539373846811872905519246602881231293652315098880934062154948065098975699676324462914399915046439992364121401175317155353185092439955745134233375647657929897239741038583841214293114608490136746050732067652474182102658244440791735822542048345517859690547770308217805852920739815605177114, 3863895014162008664221809992736465875186892660871881096849926565147376126877268893833647563741807947410383886767256342577103324270896111250638211885456958207363263224911884641477519369342543343909421470176107852963665039142261627729794419540335673954631458487023334093905352637820311929924653792098950366094692810014880937391248538009450760127261, 4042871453063984201400439265335461386587535086767684136959533998530675130855474488749160955073678620205278716257971134722614631806857968033655002107658581132942126546790701646928099470284770565004973856565862850291192915262591190927616662567532610828283974576939169278213276620766338027739084433659732939825559084340464092380569923774954039974912, 8818462752154787557276191345319476935121511055965316067607323451646900404226223306571860640542902808177765987306970497965728844590325729427881508069717188825645965492690714371257129655801502900129849384557371051254702406565173288130373052695517127855879321300479769088861397707606211465554229334007388029839204852762936277491870517414822875267488, 4192467372773999570250811033809504147886624674092668291544778961066660799161068338957689088141022388122538251563306773385830710245725671630788698230280327050318891821785086087501018510337310332879910524974396761409554028015064344191338993957149069661091172869094610618400249342662869150760893858447940607132229412581842521509289066479481768657951, 4013705397523127165201108294868216261184674806445421816160353210001588699059674590366868871898181955867460435320458158980161447648160839119211747389120331233659593206525306598635312509372643938312106510576235419344425416265140725099273458109439127561408853309685752608378714620759353966167260430631745997556118569106757517174256912482795995549463, 15781744803731351490698540823756695921917442851762815801323465595176139282809700263841523336216923229545341965238632361566447198171337860468424464286849849540733174458358877307858847491136979034876207101469537741693094687390354315632690521823160183730810016303857114841142684089340678378157186844234145802345560392207274762849292631557090349191064, 5203851481799762221101522071992318058149563751734819254511088697508299197929971924105874640075855470565344758633343157473097153670995587179026796586976378449890440749758719485645894756342704550965197760050697768936227908547988178111858318932584622605723053510305974009709364721245216298512758926132167274749103150588143892628238778302275235627809, 48544362989976165826524547847063725560585623750801452222865629278646960645642320819642360989826039697130060878266418987890492421891806090484018701308492796332874372805220904617281559528305622464760891806832830908572191757345835693322199129113980008796983294779356913861984841830091975693752664050386236101270]
private lemma cwl0 : checkWords 0 cw0 = true := by decide +kernel
private lemma cwl1 : checkWords 1024 cw1 = true := by decide +kernel
private lemma cwl2 : checkWords 2048 cw2 = true := by decide +kernel

private lemma exists_ok (n : ℕ) (hhi : n < 3008) : ∃ v, okOne n v = true := by
  by_cases h0 : n < 1024
  · exact checkWords_spec 0 cw0 cwl0 n (by omega) (by simp only [cw0, List.length_cons, List.length_nil]; omega)
  · by_cases h1 : n < 2048
    · exact checkWords_spec 1024 cw1 cwl1 n (by omega) (by simp only [cw1, List.length_cons, List.length_nil]; omega)
    · exact checkWords_spec 2048 cw2 cwl2 n (by omega) (by simp only [cw2, List.length_cons, List.length_nil]; omega)


private def excList : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 10, 520, 689, 740]

private lemma exc_no_sol : excList.all (fun n =>
    (List.range (n + 1)).all (fun q =>
      !(isPrime_small (q - 1) && isPrime_small (q + 1) && !hasGap q) ||
      (List.range 10).all (fun k =>
        let c := 2 - n % 2
        let pw := 2 ^ k
        !(decide (q + pw < n) && decide ((n - q - pw) % c = 0)) ||
        let p := (n - q - pw) / c
        !(isPrime_small p && !hasGap (p - 1) && !hasGap (p + 1))))) = true := by
  decide +kernel

private lemma exc_a_zero (n : ℕ) (hmem : n ∈ excList) : OMA.S_oeis_a210722.a n = 0 := by
  unfold OMA.S_oeis_a210722.a
  have hempty : {t : ℕ × ℕ × ℕ | OMA.S_oeis_a210722.P n t.1 t.2.1 t.2.2} = ∅ := by
    ext ⟨p, q, k⟩
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨heq, hp, hqm, hqp, hpm, hpp, hqpr⟩
    have hnle : n ≤ 740 := by
      have := List.all_eq_true.mp (by decide +kernel : excList.all (fun m => decide (m ≤ 740)) = true) n hmem
      exact of_decide_eq_true this
    have hqle : q ≤ n := by
      rw [← heq]; exact le_trans (Nat.le_add_left q ((2 - n % 2) * p)) (Nat.le_add_right _ (2 ^ k))
    have h2kle : 2 ^ k ≤ n := by
      rw [← heq]; exact Nat.le_add_left (2 ^ k) _
    have hklt : k < 10 := by
      by_contra hge
      have h10 : 2 ^ 10 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have h1 := List.all_eq_true.mp exc_no_sol n hmem
    have h2 := List.all_eq_true.mp h1 q (List.mem_range.mpr (by omega))
    have hqms : isPrime_small (q - 1) = true := (isPrime_small_iff _ (by omega)).mpr hqm
    have hqps : isPrime_small (q + 1) = true := (isPrime_small_iff _ (by omega)).mpr hqp
    have hqg : hasGap q = false := by
      cases hg : hasGap q
      · rfl
      · exact absurd hqpr (not_practical_of_hasGap q hg)
    simp only [hqms, hqps, hqg, Bool.not_false, Bool.and_self, Bool.not_true, Bool.false_or] at h2
    have h3 := List.all_eq_true.mp h2 k (List.mem_range.mpr hklt)
    have hppos : 0 < p := hp.pos
    have hcpos : 1 ≤ 2 - n % 2 := by omega
    have hqpw : q + 2 ^ k < n := by
      have : 1 ≤ (2 - n % 2) * p := Nat.mul_pos hcpos hppos
      omega
    have hrem : n - q - 2 ^ k = (2 - n % 2) * p := by omega
    have hmod : (n - q - 2 ^ k) % (2 - n % 2) = 0 := by
      rw [hrem, Nat.mul_mod_right]
    have hdiv : (n - q - 2 ^ k) / (2 - n % 2) = p := by
      rw [hrem, Nat.mul_div_cancel_left p hcpos]
    simp only [hqpw, hmod, decide_true, Bool.and_self, Bool.not_true, Bool.false_or, hdiv] at h3
    have hple : p ≤ n := by
      calc p ≤ (2 - n % 2) * p := Nat.le_mul_of_pos_left p hcpos
        _ ≤ (2 - n % 2) * p + q := Nat.le_add_right _ _
        _ ≤ (2 - n % 2) * p + q + 2 ^ k := Nat.le_add_right _ _
        _ = n := heq
    have hps : isPrime_small p = true := (isPrime_small_iff p (by omega)).mpr hp
    have hpmg : hasGap (p - 1) = false := by
      cases hg : hasGap (p - 1)
      · rfl
      · exact absurd hpm (not_practical_of_hasGap (p - 1) hg)
    have hppg : hasGap (p + 1) = false := by
      cases hg : hasGap (p + 1)
      · rfl
      · exact absurd hpp (not_practical_of_hasGap (p + 1) hg)
    simp [hps, hpmg, hppg] at h3
  rw [hempty]; simp

end OeisA210722R1H1

theorem OMA.solution : OMA.R_oeis_a210722_R1.H1 := by
  intro n hpos hle
  constructor
  · intro ha hmem
    have hl : n ∈ OeisA210722R1H1.excList := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      simp only [OeisA210722R1H1.excList, List.mem_cons, List.not_mem_nil, or_false]; exact hmem
    have := OeisA210722R1H1.exc_a_zero n hl
    omega
  · intro hnmem
    have he : OeisA210722R1H1.isExc n = false := by
      by_contra hne
      have ht : OeisA210722R1H1.isExc n = true := by cases h : OeisA210722R1H1.isExc n <;> simp_all
      apply hnmem
      simp only [OeisA210722R1H1.isExc, Bool.or_eq_true, beq_iff_eq] at ht
      simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    obtain ⟨v, hv⟩ := OeisA210722R1H1.exists_ok n (by omega)
    unfold OeisA210722R1H1.okOne at hv
    have hcond : (n == 0 || 3000 < n || OeisA210722R1H1.isExc n) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
      exact ⟨⟨by omega, by omega⟩, he⟩
    rw [hcond] at hv
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨hpi, hqi⟩, hsum⟩
    set pi := v % 128
    set qi := (v >>> 7) % 128
    set k := v >>> 14
    set p := OeisA210722R1H1.pArr[pi]!
    set q := OeisA210722R1H1.qArr[qi]!
    have hpok := List.all_eq_true.mp OeisA210722R1H1.pArr_ok pi (List.mem_range.mpr hpi)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpok
    rcases hpok with ⟨⟨⟨hple, hpp⟩, hpm⟩, hppp⟩
    have hqok := List.all_eq_true.mp OeisA210722R1H1.qArr_ok qi (List.mem_range.mpr hqi)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hqok
    rcases hqok with ⟨⟨⟨hqle, hqm⟩, hqp⟩, hqpr⟩
    have hP : OMA.S_oeis_a210722.P n p q k :=
      ⟨hsum,
       (OeisA210722R1H1.isPrime_small_iff _ (by omega)).mp hpp,
       (OeisA210722R1H1.isPrime_small_iff _ (by omega)).mp hqm,
       (OeisA210722R1H1.isPrime_small_iff _ (by omega)).mp hqp,
       OeisA210722R1H1.practical_of_isPractFast _ (by omega) hpm,
       OeisA210722R1H1.practical_of_isPractFast _ (by omega) hppp,
       OeisA210722R1H1.practical_of_isPractFast _ (by omega) hqpr⟩
    have hfin : {t : ℕ × ℕ × ℕ | OMA.S_oeis_a210722.P n t.1 t.2.1 t.2.2}.Finite := by
      refine ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod (Set.finite_Iic n))).subset ?_
      rintro ⟨a, b, c⟩ h
      simp only [Set.mem_ofPred_eq, OMA.S_oeis_a210722.P] at h
      have h1 : 1 ≤ 2 - n % 2 := by omega
      have h2 : a ≤ (2 - n % 2) * a := Nat.le_mul_of_pos_left a h1
      have h3 : c ≤ 2 ^ c := le_of_lt (Nat.lt_two_pow_self)
      simp only [Set.mem_prod, Set.mem_Iic]
      exact ⟨by omega, by omega, by omega⟩
    exact (Set.ncard_pos hfin).mpr ⟨(p, q, k), hP⟩
