import OMAStatements.S_oeis_a388652

namespace PairProof

open OMA.S_oeis_a388652

/-- `x` has the prime exponent `d`. -/
def HasExp (x d : ℕ) : Prop := ∃ p ∈ x.primeFactors, x.factorization p = d

/-- `x` has the pair `(p, d)`: prime `p` divides `x` and `d` is a prime exponent of `x`. -/
def HasPair (x p d : ℕ) : Prop := p ∈ x.primeFactors ∧ HasExp x d

lemma hasExp_pos {x d : ℕ} (h : HasExp x d) : 1 ≤ d := by
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨hpP, hpD, hx⟩ := Nat.mem_primeFactors.1 hp
  exact hpP.factorization_pos_of_dvd hx hpD

lemma hasPair_of_two_le {x : ℕ} (hx : 2 ≤ x) : ∃ p d, HasPair x p d := by
  have hm : x.minFac ∈ x.primeFactors :=
    Nat.mem_primeFactors.2 ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd x, by omega⟩
  exact ⟨x.minFac, x.factorization x.minFac, hm, x.minFac, hm, rfl⟩

/-- Master lower bound from prime factorization: for any subsets `S, T ⊆ y.primeFactors` (`y ≠ 0`),
`(∏ u ∈ S, u) * 2 ^ (∑ u ∈ T, (y.factorization u - 1)) ≤ y`. -/
lemma subset_prod_mul_two_pow_le {y : ℕ} (hy : y ≠ 0) {S T : Finset ℕ}
    (hS : S ⊆ y.primeFactors) (hT : T ⊆ y.primeFactors) :
    (∏ u ∈ S, u) * 2 ^ (∑ u ∈ T, (y.factorization u - 1)) ≤ y := by
  calc (∏ u ∈ S, u) * 2 ^ (∑ u ∈ T, (y.factorization u - 1))
    _ ≤ (∏ u ∈ y.primeFactors, u) * 2 ^ (∑ u ∈ y.primeFactors, (y.factorization u - 1)) :=
        Nat.mul_le_mul
          (Finset.prod_le_prod_of_subset_of_one_le' hS fun u hu _ => (Nat.mem_primeFactors.1 hu).1.one_le)
          (Nat.pow_le_pow_right (by omega) (Finset.sum_le_sum_of_subset hT))
    _ = ∏ u ∈ y.primeFactors, u * 2 ^ (y.factorization u - 1) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    _ ≤ ∏ u ∈ y.primeFactors, u ^ y.factorization u := Finset.prod_le_prod' fun u hu => by
        obtain ⟨huP, huD, _⟩ := Nat.mem_primeFactors.1 hu
        have he : 1 ≤ y.factorization u := huP.factorization_pos_of_dvd hy huD
        calc u * 2 ^ (y.factorization u - 1)
          _ ≤ u * u ^ (y.factorization u - 1) :=
              Nat.mul_le_mul_left u (Nat.pow_le_pow_left huP.two_le _)
          _ = u ^ y.factorization u := by rw [← pow_succ', Nat.sub_add_cancel he]
    _ = y := Nat.prod_factorization_pow_eq_self hy

def Sset (n : ℕ) : Set ℕ :=
  {y : ℕ | 0 < y ∧ (∀ i : Fin n, 0 < (i : ℕ) → a i ≠ y) ∧
    1 < Nat.gcd y (a (n - 1)) ∧
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ a (n - 1) ∧ q ∣ y ∧
      (a (n - 1)).factorization p = y.factorization q}

lemma link {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    (1 < Nat.gcd y x ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ x ∧ q ∣ y ∧
      x.factorization p = y.factorization q) ↔
    ∃ p d, HasPair x p d ∧ HasPair y p d := by
  constructor
  · rintro ⟨hg, p, q, hp, hq, hpx, hqy, h⟩
    have hr : (Nat.gcd y x).minFac.Prime := Nat.minFac_prime (by omega)
    have hrg : (Nat.gcd y x).minFac ∣ Nat.gcd y x := Nat.minFac_dvd _
    exact ⟨_, _,
      ⟨Nat.mem_primeFactors.2 ⟨hr, hrg.trans (Nat.gcd_dvd_right _ _), hx.ne'⟩,
        p, Nat.mem_primeFactors.2 ⟨hp, hpx, hx.ne'⟩, rfl⟩,
      ⟨Nat.mem_primeFactors.2 ⟨hr, hrg.trans (Nat.gcd_dvd_left _ _), hy.ne'⟩,
        q, Nat.mem_primeFactors.2 ⟨hq, hqy, hy.ne'⟩, h.symm⟩⟩
  · rintro ⟨r, d, ⟨hrx, p, hpx, h1⟩, ⟨hry, q, hqy, h2⟩⟩
    obtain ⟨hr, hrdx, _⟩ := Nat.mem_primeFactors.1 hrx
    obtain ⟨_, hrdy, _⟩ := Nat.mem_primeFactors.1 hry
    obtain ⟨hp, hpdx, _⟩ := Nat.mem_primeFactors.1 hpx
    obtain ⟨hq, hqdy, _⟩ := Nat.mem_primeFactors.1 hqy
    have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right y hx) (Nat.dvd_gcd hrdy hrdx)
    exact ⟨by have := hr.two_le; omega, p, q, hp, hq, hpdx, hqdy, h1.trans h2.symm⟩

lemma a_small {n : ℕ} (h : n ≤ 2) : a n = n := by rw [a, dif_pos h]

lemma a_def {n : ℕ} (h : 3 ≤ n) : a n = sInf (Sset n) := by rw [a, dif_neg (by omega)]; rfl

lemma basic : ∀ n, 2 ≤ n → 2 ≤ a n ∧ (3 ≤ n → a n ∈ Sset n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 3 with h | h
    · exact ⟨by rw [a_small (by omega)]; exact hn, fun h3 => by omega⟩
    · have hprev := (ih (n - 1) (by omega) (by omega)).1
      obtain ⟨p, d, hpM, hd⟩ := hasPair_of_two_le hprev
      obtain ⟨hp, hpx, _⟩ := Nat.mem_primeFactors.1 hpM
      have hd1 := hasExp_pos hd
      obtain ⟨r, hrge, hr⟩ := Nat.exists_infinite_primes ((Finset.range n).sup a + a (n - 1) + 1)
      have hpr : p < r := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hpx) (by omega)
      have hypos : 0 < p * r ^ d := Nat.mul_pos hp.pos (pow_pos hr.pos d)
      have hne : (Sset n).Nonempty := by
        refine ⟨p * r ^ d, hypos, fun i _ hi => ?_, (link (by omega) hypos).2 ⟨p, d, ⟨hpM, hd⟩, ?_⟩⟩
        · have h1 : a i ≤ (Finset.range n).sup a := Finset.le_sup (Finset.mem_range.2 i.isLt)
          have h2 : r ≤ r ^ d := Nat.le_self_pow (by omega) r
          have h3 : r ^ d ≤ p * r ^ d := Nat.le_mul_of_pos_left _ hp.pos
          omega
        · refine ⟨Nat.mem_primeFactors.2 ⟨hp, dvd_mul_right _ _, hypos.ne'⟩,
            r, Nat.mem_primeFactors.2 ⟨hr, dvd_mul_of_dvd_right (dvd_pow_self r (by omega)) _, hypos.ne'⟩, ?_⟩
          simp [Nat.factorization_mul, hp.ne_zero, hr.ne_zero, Nat.factorization_pow,
            hp.factorization, hr.factorization, hpr.ne]
      have hmem : a n ∈ Sset n := by rw [a_def h]; exact Nat.sInf_mem hne
      have h1 := hmem.1
      have h2 : a 1 ≠ a n := hmem.2.1 ⟨1, by omega⟩ Nat.one_pos
      rw [a_small (by omega)] at h2
      exact ⟨by omega, fun _ => hmem⟩

lemma a_pos {n : ℕ} (hn : 0 < n) : 0 < a n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · rw [a_small (by omega)]; exact hn
  · have := (basic n h).1; omega

lemma a_inj (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (h : a i = a j) : i = j := by
  have hne : ∀ {u v : ℕ}, 0 < u → u < v → a u ≠ a v := fun {u v} hu huv => by
    rcases Nat.lt_or_ge v 3 with h3 | h3
    · rw [a_small (by omega), a_small (by omega)]; omega
    · exact ((basic v (by omega)).2 h3).2.1 ⟨u, huv⟩ hu
  by_contra h'
  rcases Nat.lt_or_gt_of_ne h' with hlt | hlt
  · exact hne hi hlt h
  · exact hne hj hlt h.symm

lemma a_common {n : ℕ} (h : 2 ≤ n) : ∃ p d, HasPair (a n) p d ∧ HasPair (a (n + 1)) p d := by
  have h1 := ((basic (n + 1) (by omega)).2 (by omega)).2.2
  rw [show n + 1 - 1 = n by omega] at h1
  exact (link (a_pos (by omega)) (a_pos (by omega))).1 h1

lemma a_min {n y p d : ℕ} (h : 2 ≤ n) (hnew : ∀ i, 0 < i → i ≤ n → a i ≠ y)
    (h1 : HasPair (a n) p d) (h2 : HasPair y p d) : a (n + 1) ≤ y := by
  have hy : 0 < y := Nat.pos_of_ne_zero (Nat.mem_primeFactors.1 h2.1).2.2
  rw [a_def (by omega)]
  refine Nat.sInf_le ⟨hy, fun i hi => hnew i hi (by omega), ?_⟩
  rw [show n + 1 - 1 = n by omega]
  exact (link (a_pos (by omega)) hy).2 ⟨p, d, h1, h2⟩

/-- If a pair occurs infinitely often, every integer with that pair appears in `a`. -/
lemma propagate {p d v : ℕ} (hinf : ∀ N, ∃ n, N ≤ n ∧ HasPair (a n) p d) (hdv : HasPair v p d) :
    ∃ n, 0 < n ∧ a n = v := by
  by_contra hcon
  push Not at hcon
  have hS : {n | 2 ≤ n ∧ HasPair (a n) p d}.Infinite :=
    Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ => by
      obtain ⟨n, hn, hd⟩ := hinf (B + 2)
      have := hB (show n ∈ {n | 2 ≤ n ∧ HasPair (a n) p d} from ⟨by omega, hd⟩)
      omega
  refine (hS.image (f := fun n => a (n + 1)) fun i _ j _ hij => ?_) ((Set.finite_Iio v).subset ?_)
  · have := a_inj (i + 1) (j + 1) (by omega) (by omega) hij; omega
  · rintro _ ⟨n, ⟨hn2, hd⟩, rfl⟩
    exact lt_of_le_of_ne (a_min hn2 (fun i hi _ => hcon i hi) hd hdv) (hcon _ (by omega))

/-- Some pair `(p, d)` occurs in infinitely many terms of `a`. -/
lemma exists_inf : ∃ p d : ℕ, ∀ N, ∃ n, N ≤ n ∧ HasPair (a n) p d := by
  by_contra hcon
  push Not at hcon
  choose B hB using hcon
  let BB (K : ℕ) : ℕ := ((Finset.Iic K) ×ˢ (Finset.Iic K)).sup fun x => B x.1 x.2
  have hBle : ∀ {K p d}, p ≤ K → d ≤ K → B p d ≤ BB K := fun {K p d} hpK hdK =>
    Finset.le_sup (f := fun x : ℕ × ℕ => B x.1 x.2) (b := (p, d))
      (Finset.mem_product.2 ⟨Finset.mem_Iic.2 hpK, Finset.mem_Iic.2 hdK⟩)
  let E := (Finset.range (B 2 1)).sup a
  have hone : ∀ i, HasPair (a i) 2 1 → a i ≤ E := fun i hi =>
    Finset.le_sup (Finset.mem_range.2 (by by_contra hc; exact hB 2 1 i (by omega) hi))
  let Bs := 2 + BB E
  let K := a Bs + 6
  have hbound : ∀ k, ∀ q ∈ (a (Bs + k)).primeFactors, q ≤ K ∧ (a (Bs + k)).factorization q ≤ K := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.add_zero]
      intro q hq
      obtain ⟨hqP, hqD, hne⟩ := Nat.mem_primeFactors.1 hq
      have h1 : q ≤ a Bs := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hqD
      have h2 : 2 ^ (a Bs).factorization q ≤ a Bs := le_trans (Nat.pow_le_pow_left hqP.two_le _)
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (Nat.ordProj_dvd _ _))
      have h3 : (a Bs).factorization q < 2 ^ (a Bs).factorization q := Nat.lt_two_pow_self
      omega
    | succ k ih =>
      rw [← Nat.add_assoc]
      obtain ⟨p, d, ⟨hpM, hdx⟩, ⟨hpyM, s, hsM, hsd⟩⟩ := a_common (n := Bs + k) (by omega)
      have hpK : p ≤ K := (ih p hpM).1
      have hdK : d ≤ K := by obtain ⟨u, huM, rfl⟩ := hdx; exact (ih u huM).2
      have hd1 : 1 ≤ d := hasExp_pos hdx
      obtain ⟨hp, _, _⟩ := Nat.mem_primeFactors.1 hpM
      let r := if p = 2 then 3 else p
      have hr : r.Prime := by dsimp [r]; split_ifs; exacts [Nat.prime_three, hp]
      have hr2 : r ≠ 2 := by dsimp [r]; split_ifs with h; exacts [by omega, h]
      have hpr : p ≤ r := by dsimp [r]; split_ifs <;> omega
      have hrle : r ≤ 3 * p := by dsimp [r]; have := hp.two_le; split_ifs <;> omega
      let W := 2 ^ d * r
      have hWne : W ≠ 0 := mul_ne_zero (pow_ne_zero d (by omega)) hr.ne_zero
      have h2W : 2 ∈ W.primeFactors := Nat.mem_primeFactors.2
        ⟨Nat.prime_two, dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _, hWne⟩
      have hrW : r ∈ W.primeFactors := Nat.mem_primeFactors.2 ⟨hr, dvd_mul_left _ _, hWne⟩
      have hpW : p ∈ W.primeFactors := by
        by_cases h : p = 2
        · simpa [h] using h2W
        · simpa [r, h] using hrW
      have hWf2 : W.factorization 2 = d := by
        simp [W, Nat.factorization_mul, hr.ne_zero, Nat.factorization_pow,
          Nat.prime_two.factorization, hr.factorization, hr2]
      have hWfr : W.factorization r = 1 := by
        simp [W, Nat.factorization_mul, hr.ne_zero, Nat.factorization_pow,
          Nat.prime_two.factorization, hr.factorization, hr2.symm]
      have hleW : a (Bs + k + 1) ≤ W := by
        refine a_min (by omega) (fun i _ _ hai => ?_) ⟨hpM, hdx⟩ ⟨hpW, 2, h2W, hWf2⟩
        have hWleE : W ≤ E := hai ▸ hone i (hai.symm ▸ ⟨h2W, r, hrW, hWfr⟩)
        have h4 : d < 2 ^ d := Nat.lt_two_pow_self
        have h5 : 2 ^ d ≤ W := Nat.le_mul_of_pos_right _ hr.pos
        have h6 : r ≤ W := Nat.le_mul_of_pos_left r (by positivity)
        have h7 := hBle (K := E) (p := p) (d := d) (by omega) (by omega)
        exact hB p d (Bs + k) (by omega) ⟨hpM, hdx⟩
      set y := a (Bs + k + 1)
      have hyne : y ≠ 0 := (a_pos (by omega)).ne'
      have hWbound : y ≤ 6 * (p * 2 ^ (d - 1)) := by
        have h1 : W ≤ 2 ^ d * (3 * p) := Nat.mul_le_mul_left _ hrle
        have h2 : 2 ^ d * (3 * p) = 6 * (p * 2 ^ (d - 1)) := by
          obtain ⟨c, rfl⟩ : ∃ c, d = c + 1 := ⟨d - 1, by omega⟩
          simp [pow_succ]; ring
        omega
      have hpos : 0 < p * 2 ^ (d - 1) := Nat.mul_pos hp.pos (by positivity)
      intro q hqM
      refine ⟨?_, ?_⟩
      · by_cases hqp : q = p
        · omega
        · have h1 : q * p * 2 ^ (d - 1) ≤ y := by
            simpa [Finset.prod_pair hqp, hsd] using subset_prod_mul_two_pow_le hyne
              (Finset.insert_subset hqM (Finset.singleton_subset_iff.2 hpyM))
              (Finset.singleton_subset_iff.2 hsM)
          have h2 : q * (p * 2 ^ (d - 1)) ≤ 6 * (p * 2 ^ (d - 1)) := by linarith
          have h3 := Nat.le_of_mul_le_mul_right h2 hpos
          omega
      · set e := y.factorization q
        by_cases hed : e = d
        · omega
        · by_cases he3 : e ≤ 3
          · omega
          · exfalso
            have hqs : q ≠ s := by rintro rfl; exact hed hsd
            have h1 : p * 2 ^ ((e - 1) + (d - 1)) ≤ y := by
              simpa [Finset.sum_pair hqs, e, hsd] using subset_prod_mul_two_pow_le hyne
                (Finset.singleton_subset_iff.2 hpyM)
                (Finset.insert_subset hqM (Finset.singleton_subset_iff.2 hsM))
            have h8 : 8 ≤ 2 ^ (e - 1) := by
              change 2 ^ 3 ≤ 2 ^ (e - 1)
              exact Nat.pow_le_pow_right (by omega) (by omega)
            have h2 : 8 * (p * 2 ^ (d - 1)) ≤ p * 2 ^ ((e - 1) + (d - 1)) := by
              calc 8 * (p * 2 ^ (d - 1))
                _ ≤ 2 ^ (e - 1) * (p * 2 ^ (d - 1)) := Nat.mul_le_mul_right _ h8
                _ = p * 2 ^ ((e - 1) + (d - 1)) := by rw [pow_add]; ring
            omega
  obtain ⟨p, d, hpM, s, hsM, hsd⟩ := hasPair_of_two_le (basic (Bs + BB K) (by omega)).1
  have h1 := (hbound (BB K) p hpM).1
  have h2 := hsd ▸ (hbound (BB K) s hsM).2
  have h3 := hBle h1 h2
  exact hB p d (Bs + BB K) (by omega) ⟨hpM, s, hsM, hsd⟩

lemma inf_all {q e : ℕ} (hq : q.Prime) (he : 1 ≤ e) :
    ∀ N, ∃ n, N ≤ n ∧ HasPair (a n) q e := by
  obtain ⟨p, d, hpd⟩ := exists_inf
  obtain ⟨n0, _, hpM, hd0⟩ := hpd 1
  obtain ⟨hp, _, _⟩ := Nat.mem_primeFactors.1 hpM
  have hd1 : 1 ≤ d := hasExp_pos hd0
  intro N
  obtain ⟨r, hrge, hr⟩ := Nat.exists_infinite_primes (p + q + (Finset.range N).sup a + 1)
  obtain ⟨s, hsge, hs⟩ := Nat.exists_infinite_primes (r + 1)
  let v := p * q * r ^ d * s ^ e
  have hvpos : 0 < v := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) (pow_pos hr.pos d)) (pow_pos hs.pos e)
  have hvne : v ≠ 0 := hvpos.ne'
  have hvr : v.factorization r = d := by
    simp [v, Nat.factorization_mul, hp.ne_zero, hq.ne_zero, hr.ne_zero, hs.ne_zero,
      Nat.factorization_pow, hp.factorization, hq.factorization, hr.factorization, hs.factorization,
      show p ≠ r by omega, show q ≠ r by omega, show s ≠ r by omega]
  have hvs : v.factorization s = e := by
    simp [v, Nat.factorization_mul, hp.ne_zero, hq.ne_zero, hr.ne_zero, hs.ne_zero,
      Nat.factorization_pow, hp.factorization, hq.factorization, hr.factorization, hs.factorization,
      show p ≠ s by omega, show q ≠ s by omega, show r ≠ s by omega]
  have hpv : p ∈ v.primeFactors := Nat.mem_primeFactors.2 ⟨hp, ⟨q * r ^ d * s ^ e, by ring⟩, hvne⟩
  have hqv : q ∈ v.primeFactors := Nat.mem_primeFactors.2 ⟨hq, ⟨p * r ^ d * s ^ e, by ring⟩, hvne⟩
  have hrv : r ∈ v.primeFactors := Nat.mem_primeFactors.2
    ⟨hr, dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self r (by omega)) _) _, hvne⟩
  have hsv : s ∈ v.primeFactors := Nat.mem_primeFactors.2
    ⟨hs, dvd_mul_of_dvd_right (dvd_pow_self s (by omega)) _, hvne⟩
  obtain ⟨n, _, hn⟩ := propagate hpd ⟨hpv, r, hrv, hvr⟩
  refine ⟨n, ?_, hn ▸ ⟨hqv, s, hsv, hvs⟩⟩
  by_contra hc
  have h1 : a n ≤ (Finset.range N).sup a := Finset.le_sup (Finset.mem_range.2 (by omega))
  have h2 : r ≤ v := Nat.le_of_dvd hvpos (Nat.mem_primeFactors.1 hrv).2.1
  omega

lemma surj (m : ℕ) (hm : 0 < m) : ∃ n, 0 < n ∧ a n = m := by
  rcases Nat.eq_or_lt_of_le hm with rfl | h1
  · exact ⟨1, by omega, a_small (by omega)⟩
  · obtain ⟨q, e, hqM, he⟩ := hasPair_of_two_le (by omega : 2 ≤ m)
    exact propagate (inf_all (Nat.mem_primeFactors.1 hqM).1 (hasExp_pos he)) ⟨hqM, he⟩

end PairProof

theorem OMA.solution : type_of% @OMA.S_oeis_a388652.main :=
  ⟨PairProof.surj, PairProof.a_inj⟩
