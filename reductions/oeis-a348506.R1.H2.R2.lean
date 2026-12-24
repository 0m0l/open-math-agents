import OMAReductions.R_oeis_a348506_R1

/-!
# Recovering the largest repeated prime power

After canceling the squarefree factors, peel off the largest prime.
The remaining products and the integer multiplier determine the
prime and its power by division. Exponent two uses a different
integer part in the same formula as exponents at least three.

Credit: @pRizz. The factorization and cancellation are from the earlier
merged reduction (commit c5114f7bc874f43077687d7acef37956577dcbc6).
-/

open Finset

namespace UnitaryTail

/-- For a prime-power factor of exponent at least two, one division locates
the prime. The integer part drops by one as soon as the exponent exceeds two. -/
theorem forced_tail {A B p e : ℕ} (hB : 0 < B) (hp : 2 ≤ p) (he : 2 ≤ e)
    (h : A * (∑ i ∈ range (e+1), p^i) = B*(p^e+1)) :
    A < B ∧
      B/(B-A) = (if e = 2 then p+1 else p) ∧
      0 < B-(B-A)*p ∧
      (B-(B-A)*p)*(p^e+1) = A*(p+1) := by
  let Q := p^e
  let G := ∑ i ∈ range (e+1), p^i
  have hG : (G:ℤ)*p+1 = (G:ℤ)+p*Q := by
    have hgeo := geom_sum_mul_of_one_le (n := e+1) (show (1:ℕ) ≤ p by omega)
    have hpow : 0 < p^(e+1) := by positivity
    have hsub : G*(p-1)+1 = p^(e+1) := by
      change G*(p-1) = p^(e+1)-1 at hgeo
      omega
    have hsubz : (G:ℤ)*((p:ℤ)-1)+1 = (p:ℤ)*Q := by
      dsimp [Q]
      have hcast : ((p-1:ℕ):ℤ) = (p:ℤ)-1 := by
        simpa only [Nat.cast_one] using Int.ofNat_sub (by omega : 1 ≤ p)
      rw [← hcast]
      exact_mod_cast (show G*(p-1)+1 = p*p^e by rw [hsub,pow_succ,mul_comm])
    linarith
  have ha : (A:ℤ)*(G:ℤ) = (B:ℤ)*(Q+1) := by exact_mod_cast h
  have hI : (B:ℤ)*(Q+1)*p+A = (B:ℤ)*(Q+1)+A*p*Q := by
    calc
      _ = (A:ℤ)*((G:ℤ)*p+1) := by rw [← ha]; ring
      _ = (A:ℤ)*((G:ℤ)+p*Q) := by rw [hG]
      _ = _ := by rw [← ha]; ring
  let C : ℤ := (p:ℤ)*Q-1
  let D : ℤ := (Q:ℤ)-p
  have hratio : ((B:ℤ)-A)*C = (B:ℤ)*D := by
    dsimp [C,D]
    linear_combination hI
  have hp2 : (2:ℤ) ≤ p := by exact_mod_cast hp
  have hQ2 : (p:ℤ)^2 ≤ Q := by
    exact_mod_cast (Nat.pow_le_pow_right (by omega : 0<p) he)
  have hsquare : (2:ℤ)*p ≤ (p:ℤ)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hp2 (show 0≤(p:ℤ) by omega)]
  have hD : 0 < D := by dsimp [D]; nlinarith
  have hl : (p:ℤ)*D < C := by dsimp [D,C]; nlinarith
  have hC := (mul_pos (show 0<(p:ℤ) by omega) hD).trans hl
  have hBz : 0 < (B:ℤ) := by exact_mod_cast hB
  have hKz : 0 < (B:ℤ)-A := by
    by_contra! hneg
    have hnon := mul_nonpos_of_nonpos_of_nonneg hneg hC.le
    rw [hratio] at hnon
    exact (not_le_of_gt (mul_pos hBz hD)) hnon
  have hAB : A < B := by exact_mod_cast (sub_pos.mp hKz)
  let K := B-A
  have hK : 0 < K := Nat.sub_pos_of_lt hAB
  have hcast : (K:ℤ) = (B:ℤ)-A := Int.ofNat_sub hAB.le
  rw [← hcast] at hratio
  have hKpos : 0 < (K:ℤ) := by exact_mod_cast hK
  have lower (j : ℕ) (hj : (j:ℤ)*D < C) : j*K < B := by
    have hmul := mul_lt_mul_of_pos_left hj hKpos
    rw [hratio] at hmul
    exact_mod_cast (lt_of_mul_lt_mul_right
      (by simpa only [mul_assoc,mul_left_comm (K:ℤ) (j:ℤ)] using hmul) hD.le :
      (j:ℤ)*K < B)
  have upper (j : ℕ) (hj : C < (j:ℤ)*D) : B < j*K := by
    have hmul := mul_lt_mul_of_pos_left hj hKpos
    rw [hratio] at hmul
    exact_mod_cast (lt_of_mul_lt_mul_right
      (by simpa only [mul_assoc,mul_left_comm (K:ℤ) (j:ℤ)] using hmul) hD.le :
      (B:ℤ) < j*K)
  have floor_eq (j : ℕ) (h₁ : (j:ℤ)*D < C) (h₂ : C < ((j+1:ℕ):ℤ)*D) :
      B/K=j := by
    have hdiv1 : j ≤ B/K := (Nat.le_div_iff_mul_le hK).mpr (lower j h₁).le
    have hdiv2 : B/K < j+1 := (Nat.div_lt_iff_lt_mul hK).mpr (upper (j+1) h₂)
    omega
  have hfloor : B/K = if e = 2 then p+1 else p := by
    by_cases h₂ : e=2
    · rw [if_pos h₂]
      have hpQ : (Q:ℤ) = (p:ℤ)^2 := by dsimp [Q]; exact_mod_cast (congrArg (fun i => p^i) h₂)
      apply floor_eq
      · dsimp [C,D]
        rw [hpQ]
        nlinarith
      · dsimp [C,D]
        rw [hpQ]
        nlinarith [sq_pos_of_pos (show 0 < (p:ℤ)-1 by omega)]
    · rw [if_neg h₂]
      apply floor_eq p hl
      have hq3 : (p:ℤ)^3 ≤ Q := by
        exact_mod_cast (Nat.pow_le_pow_right (by omega : 0<p) (by omega : 3≤e))
      have hcube : (2:ℤ)*(p:ℤ)^2 ≤ (p:ℤ)^3 := by
        nlinarith [mul_le_mul_of_nonneg_left hp2 (sq_nonneg (p:ℤ))]
      dsimp [C,D]
      nlinarith
  have hmul : K*p < B := by rw [mul_comm]; exact lower p hl
  have hform : ((B:ℤ)-(K:ℤ)*p)*(Q+1) = (A:ℤ)*(p+1) := by
    rw [hcast]
    linear_combination -hI
  rw [← Int.natCast_mul, ← Int.ofNat_sub hmul.le] at hform
  exact ⟨hAB,hfloor,Nat.sub_pos_of_lt hmul,by exact_mod_cast hform⟩

end UnitaryTail

namespace UnitaryTail

-- The divisor-product and cancellation lemmas come from the merged first reduction.
open Nat Finset OMA.S_oeis_a348506


private theorem in_pairs (n : ℕ) (a : ℕ × ℕ) :
    a ∈ (fun (n : ℕ) => n.divisorsAntidiagonal.filter (fun a => a.1.Coprime a.2)) n ↔ a.1 * a.2 = n ∧ n ≠ 0 ∧ a.1.Coprime a.2 := by
  simp [and_assoc]

private theorem usigma_eq (n : ℕ) : usigma n = ∑ a ∈ (fun (n : ℕ) => n.divisorsAntidiagonal.filter (fun a => a.1.Coprime a.2)) n, a.1 := by
  unfold usigma
  dsimp only
  rw [← Nat.map_div_right_divisors]
  simp only [Finset.filter_map, Finset.sum_map]
  rfl

private theorem take_left {a b c d : ℕ} (h : (a*b).Coprime (c*d)) :
    Nat.gcd (a*b) (a*c) = a := by
  rw [Nat.gcd_mul_left, (h.coprime_mul_left.coprime_mul_right_right).gcd_eq_one, mul_one]

private theorem coprime_mul_pair (m n : ℕ) (h : m.Coprime n) :
    usigma (m*n) = usigma m * usigma n := by
  rw [usigma_eq, usigma_eq, usigma_eq, sum_mul_sum, ← sum_product']
  symm
  apply sum_nbij (fun a : (ℕ × ℕ) × (ℕ × ℕ) => (a.1.1*a.2.1, a.1.2*a.2.2))
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ ht
    simp only [mem_product, in_pairs] at ht ⊢
    rcases ht with ⟨⟨rfl, hm, hab⟩, ⟨rfl, hn, hcd⟩⟩
    refine ⟨by ring, mul_ne_zero hm hn, ?_⟩
    exact (hab.mul_right (h.coprime_mul_right.coprime_mul_left_right)).mul_left
      ((h.symm.coprime_mul_right.coprime_mul_left_right).mul_right hcd)
  · intro u hu v hv he
    rcases u with ⟨⟨a,b⟩,⟨c,d⟩⟩
    rcases v with ⟨⟨e,f⟩,⟨g,i⟩⟩
    simp only [mem_coe, mem_product, in_pairs] at hu hv
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    have recov {m n x y z w : ℕ} (h : m.Coprime n) (hm : x*y=m) (hn : z*w=n) :
        Nat.gcd m (x*z) = x := by
      rw [← hm]
      exact take_left (hm ▸ hn ▸ h)
    have ha := recov h hu.1.1 hu.2.1
    have hb := recov h ((mul_comm b a).trans hu.1.1) ((mul_comm d c).trans hu.2.1)
    have hc := recov h.symm hu.2.1 hu.1.1
    have hd := recov h.symm ((mul_comm d c).trans hu.2.1) ((mul_comm b a).trans hu.1.1)
    have he' := recov h hv.1.1 hv.2.1
    have hf := recov h ((mul_comm f e).trans hv.1.1) ((mul_comm i g).trans hv.2.1)
    have hg := recov h.symm hv.2.1 hv.1.1
    have hi := recov h.symm ((mul_comm i g).trans hv.2.1) ((mul_comm f e).trans hv.1.1)
    change a*c = e*g at h1
    change b*d = f*i at h2
    rw [mul_comm c a] at hc
    rw [mul_comm g e] at hg
    rw [mul_comm d b] at hd
    rw [mul_comm i f] at hi
    have : a = e := ha.symm.trans ((congrArg (Nat.gcd m) h1).trans he')
    have : b = f := hb.symm.trans ((congrArg (Nat.gcd m) h2).trans hf)
    have : c = g := hc.symm.trans ((congrArg (Nat.gcd n) h1).trans hg)
    have : d = i := hd.symm.trans ((congrArg (Nat.gcd n) h2).trans hi)
    simp_all
  · rintro ⟨a,b⟩ hab
    simp only [mem_coe, in_pairs] at hab
    exact ⟨((a.gcd m,b.gcd m),(a.gcd n,b.gcd n)), by
      have hm : m ≠ 0 := left_ne_zero_of_mul hab.2.1
      have hn : n ≠ 0 := right_ne_zero_of_mul hab.2.1
      have hgm := gcd_mul_gcd_of_coprime_of_mul_eq_mul h hab.1
      have hgn := gcd_mul_gcd_of_coprime_of_mul_eq_mul h.symm (hab.1.trans (mul_comm _ _))
      refine ⟨?_, ?_⟩
      · simp only [mem_coe, mem_product, in_pairs]
        exact ⟨⟨hgm, hm, hab.2.2.coprime_dvd_left (Nat.gcd_dvd_left _ _) |>.coprime_dvd_right (Nat.gcd_dvd_left _ _)⟩,
          ⟨hgn, hn, hab.2.2.coprime_dvd_left (Nat.gcd_dvd_left _ _) |>.coprime_dvd_right (Nat.gcd_dvd_left _ _)⟩⟩
      · change (a.gcd m * a.gcd n, b.gcd m * b.gcd n) = (a,b)
        rw [← h.gcd_mul, ← h.gcd_mul, ← hab.1, gcd_mul_right_right, gcd_mul_left_right]⟩
  · rintro ⟨⟨a,b⟩,c,d⟩ _
    rfl

private theorem usigma_power {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    usigma (p ^ e) = 1 + p ^ e := by
  rw [usigma_eq]
  have hne : p ^ e ≠ 1 := ne_of_gt (one_lt_pow₀ hp.one_lt he.ne')
  have hsets : (fun (n : ℕ) => n.divisorsAntidiagonal.filter (fun a => a.1.Coprime a.2)) (p ^ e) = {(1, p ^ e), (p ^ e, 1)} := by
    ext ⟨a,b⟩
    simp only [in_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hmul, _, hc⟩
      by_cases ha : a = 1
      · left
        subst a
        simpa using hmul
      by_cases hb : b = 1
      · right
        subst b
        simp_all
      have da : a ∣ p ^ e := ⟨b, hmul.symm⟩
      have db : b ∣ p ^ e := ⟨a, by simpa [mul_comm] using hmul.symm⟩
      obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp da
      obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp db
      have hip : i ≠ 0 := by rintro rfl; simp_all
      have hjp : j ≠ 0 := by rintro rfl; simp_all
      have hda := hi.symm ▸ dvd_pow_self p hip
      have hdb := hj.symm ▸ dvd_pow_self p hjp
      have hf := Nat.dvd_gcd hda hdb
      rw [hc.gcd_eq_one] at hf
      exact False.elim (hp.ne_one (Nat.dvd_one.mp hf))
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> simp [hp.ne_zero]
  rw [hsets, Finset.sum_insert, Finset.sum_singleton]
  simp [hne.symm]

theorem product_formula (n : ℕ) (hn : n ≠ 0) :
    usigma n = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Nat.multiplicative_factorization usigma coprime_mul_pair (by simp [usigma, Finset.filter_singleton]) hn]
  rw [Nat.prod_factorization_eq_prod_primeFactors]
  apply Finset.prod_congr rfl
  intro p hp
  exact usigma_power (Nat.prime_of_mem_primeFactors hp) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa only [Nat.support_factorization] using hp)))





private theorem geo_pos (p e : ℕ) : 0 < (fun (p e : ℕ) => ∑ i ∈ Finset.range (e+1), p^i) p e := by
  dsimp only
  have h := Finset.single_le_sum (f := fun i : ℕ => p^i)
    (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ e))
  simpa using (Nat.succ_le_iff.mp (by simpa using h))

private theorem factorization_pos (k p : ℕ) (hp : p ∈ k.primeFactors) :
    0 < k.factorization p :=
  Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa only [Nat.support_factorization] using hp))

private theorem geo_prod (k : ℕ) (hk : k ≠ 0) :
    ArithmeticFunction.sigma 1 k = ∏ p ∈ k.primeFactors, (fun (p e : ℕ) => ∑ i ∈ Finset.range (e+1), p^i) p (k.factorization p) := by
  simpa only [mul_one] using
    (ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hk)

private theorem canceled (k : ℕ) (hk : k ≠ 0) (c : ℕ)
    (h : ArithmeticFunction.sigma 1 k = usigma k * c) :
    (∏ p ∈ (fun (k : ℕ) => k.primeFactors.filter (fun p => 2 ≤ k.factorization p)) k, (fun (p e : ℕ) => ∑ i ∈ Finset.range (e+1), p^i) p (k.factorization p)) = (∏ p ∈ (fun (k : ℕ) => k.primeFactors.filter (fun p => 2 ≤ k.factorization p)) k, (fun (p e : ℕ) => 1+p^e) p (k.factorization p)) * c := by
  rw [geo_prod k hk, product_formula k hk] at h
  let t := k.primeFactors.filter (fun p => ¬ 2 ≤ k.factorization p)
  have htail : (∏ p ∈ t, (fun (p e : ℕ) => ∑ i ∈ Finset.range (e+1), p^i) p (k.factorization p)) =
      ∏ p ∈ t, (fun (p e : ℕ) => 1+p^e) p (k.factorization p) := by
    apply Finset.prod_congr rfl
    intro p hp
    have hpos := factorization_pos k p (Finset.mem_filter.mp hp).1
    have hlt := (Finset.mem_filter.mp hp).2
    have he : k.factorization p = 1 := by omega
    rw [he]
    simp [geom_sum_two, add_comm]
  change (∏ p ∈ k.primeFactors, (fun (p e : ℕ) => ∑ i ∈ Finset.range (e+1), p^i) p (k.factorization p)) =
    (∏ p ∈ k.primeFactors, (fun (p e : ℕ) => 1+p^e) p (k.factorization p)) * c at h
  rw [← Finset.prod_filter_mul_prod_filter_not _ (fun p => 2 ≤ k.factorization p),
      ← Finset.prod_filter_mul_prod_filter_not k.primeFactors (fun p => 2 ≤ k.factorization p)
        (fun p => (fun (p e : ℕ) => 1+p^e) p (k.factorization p))] at h
  change (∏ p ∈ (fun (k : ℕ) => k.primeFactors.filter (fun p => 2 ≤ k.factorization p)) k, (fun (p e : ℕ) => ∑ i ∈ Finset.range (e+1), p^i) p (k.factorization p)) * (∏ p ∈ t, (fun (p e : ℕ) => ∑ i ∈ Finset.range (e+1), p^i) p (k.factorization p)) = _ at h
  rw [htail] at h
  have hpos : 0 < ∏ p ∈ t, (fun (p e : ℕ) => 1+p^e) p (k.factorization p) :=
    Finset.prod_pos (fun p _ => by simp)
  apply Nat.eq_of_mul_eq_mul_right hpos
  convert h using 1; simp [t, mul_right_comm]

private theorem factor_bound (p e : ℕ) (hp : 2 ≤ p) :
    (fun (p e : ℕ) => ∑ i ∈ Finset.range (e+1), p^i) p e * (p-1) < (fun (p e : ℕ) => 1+p^e) p e * p := by
  dsimp only
  rw [geom_sum_mul_of_one_le (by omega)]
  rw [pow_succ, add_mul, one_mul]
  omega

private theorem large_support (k c : ℕ)
    (h : (∏ p ∈ (fun (k : ℕ) => k.primeFactors.filter (fun p => 2 ≤ k.factorization p)) k, (fun (p e : ℕ) => ∑ i ∈ Finset.range (e+1), p^i) p (k.factorization p)) = (∏ p ∈ (fun (k : ℕ) => k.primeFactors.filter (fun p => 2 ≤ k.factorization p)) k, (fun (p e : ℕ) => 1+p^e) p (k.factorization p)) * c)
    (hc : 3 ≤ c) :
    c * (∏ p ∈ (fun (k : ℕ) => k.primeFactors.filter (fun p => 2 ≤ k.factorization p)) k, (p-1)) < (∏ p ∈ (fun (k : ℕ) => k.primeFactors.filter (fun p => 2 ≤ k.factorization p)) k, p) := by
  have hmem : ∀ p ∈ (fun (k : ℕ) => k.primeFactors.filter (fun p => 2 ≤ k.factorization p)) k, 2 ≤ p :=
    fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
  have hn : ((fun (k : ℕ) => k.primeFactors.filter (fun p => 2 ≤ k.factorization p)) k).Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.prod_empty, Finset.prod_empty, one_mul] at h
    omega
  have hbound := Finset.prod_lt_prod_of_nonempty
    (s := (fun (k : ℕ) => k.primeFactors.filter (fun p => 2 ≤ k.factorization p)) k) (f := fun p => (fun (p e : ℕ) => ∑ i ∈ Finset.range (e+1), p^i) p (k.factorization p)*(p-1))
    (g := fun p => (fun (p e : ℕ) => 1+p^e) p (k.factorization p)*p)
    (fun p hp => Nat.mul_pos (geo_pos _ _) (by have := hmem p hp; omega))
    (fun p hp => factor_bound p _ (hmem p hp)) hn
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, h, mul_assoc] at hbound
  exact Nat.lt_of_mul_lt_mul_left hbound



private theorem small_support_product (s : Finset ℕ) (hs : s.card ≤ 2)
    (hp : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p) ≤ 3 * ∏ p ∈ s, (p-1) := by
  have hpair (p q : ℕ) (hp2 : 2 ≤ p) (hq3 : 3 ≤ q) :
      p*q ≤ 3*((p-1)*(q-1)) := by
    have hmul := Nat.mul_le_mul (show p ≤ 2*(p-1) by omega) (show 2*q ≤ 3*(q-1) by omega)
    nlinarith only [hmul]
  interval_cases hc : s.card
  · rw [Finset.card_eq_zero.mp hc]
    norm_num
  · obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp hc
    have hp2 := (hp p (Finset.mem_singleton_self _)).two_le
    simp only [Finset.prod_singleton]
    omega
  · obtain ⟨p,q,hne,rfl⟩ := Finset.card_eq_two.mp hc
    have hp2 := (hp p (Finset.mem_insert_self _ _)).two_le
    have hq2 := (hp q (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).two_le
    simp [hne]
    by_cases hq3 : 3 ≤ q
    · exact hpair p q hp2 hq3
    · rw [mul_comm p q,mul_comm (p-1) (q-1)]
      exact hpair q p hq2 (by omega)

/-- An integer quotient at least three has at least three repeated primes.
Peeling the largest leaves a set with at least two elements and a prime power
whose coefficient equation is exact. -/
theorem peel (k c : ℕ) (hk : k ≠ 0) (hc : 3 ≤ c)
    (heq : ArithmeticFunction.sigma 1 k = usigma k * c) :
    ∃ T : Finset ℕ, ∃ q e : ℕ,
      2 ≤ T.card ∧ (∀ p ∈ T, p.Prime) ∧ (∀ p ∈ T, 2 ≤ k.factorization p) ∧
      (∀ p ∈ T, p < q) ∧ q.Prime ∧ 2 ≤ e ∧
      (∏ p ∈ T, (∑ i ∈ range (k.factorization p+1), p^i)) *
        (∑ i ∈ range (e+1), q^i) =
        ((∏ p ∈ T, (1+p^k.factorization p))*c)*(q^e+1) := by
  classical
  have hcan := canceled k hk c heq
  have hup := large_support k c hcan hc
  have hp (p : ℕ) (h : p ∈ (fun (k : ℕ) => k.primeFactors.filter (fun p => 2 ≤ k.factorization p)) k) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1
  have hcard : 3 ≤ ((fun (k : ℕ) => k.primeFactors.filter (fun p => 2 ≤ k.factorization p)) k).card := by
    by_contra! ht
    have hl := small_support_product ((fun (k : ℕ) => k.primeFactors.filter (fun p => 2 ≤ k.factorization p)) k) (Nat.le_of_lt_succ ht) hp
    have hmul := Nat.mul_le_mul_right (∏ p ∈ (fun (k : ℕ) => k.primeFactors.filter (fun p => 2 ≤ k.factorization p)) k,(p-1)) hc
    exact (not_lt_of_ge (hl.trans hmul)) hup
  have hs : ((fun (k : ℕ) => k.primeFactors.filter (fun p => 2 ≤ k.factorization p)) k).Nonempty := Finset.card_pos.mp (by omega)
  let q := ((fun (k : ℕ) => k.primeFactors.filter (fun p => 2 ≤ k.factorization p)) k).max' hs
  let T := ((fun (k : ℕ) => k.primeFactors.filter (fun p => 2 ≤ k.factorization p)) k).erase q
  have hq : q ∈ (fun (k : ℕ) => k.primeFactors.filter (fun p => 2 ≤ k.factorization p)) k := Finset.max'_mem _ _
  have htq (p : ℕ) (hm : p ∈ T) : p < q := by
    have hq' := (Finset.mem_erase.mp hm).1
    have hl := Finset.le_max' ((fun (k : ℕ) => k.primeFactors.filter (fun p => 2 ≤ k.factorization p)) k) p (Finset.mem_erase.mp hm).2
    omega
  have hinsert : insert q T = (fun (k : ℕ) => k.primeFactors.filter (fun p => 2 ≤ k.factorization p)) k := Finset.insert_erase hq
  have hqn : q ∉ T := Finset.notMem_erase _ _
  have htcard : 2 ≤ T.card := by
    rw [show T=((fun (k : ℕ) => k.primeFactors.filter (fun p => 2 ≤ k.factorization p)) k).erase q from rfl, Finset.card_erase_of_mem hq]
    omega
  have hqe := (Finset.mem_filter.mp hq).2
  refine ⟨T,q,k.factorization q,htcard,fun p h => hp p (Finset.mem_erase.mp h).2,
    fun p h => (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2,htq,hp q hq,hqe,?_⟩
  rw [← hinsert,Finset.prod_insert hqn,Finset.prod_insert hqn] at hcan
  simpa only [mul_left_comm,mul_assoc,mul_comm,add_comm] using hcan

end UnitaryTail

namespace OMA.R_oeis_a348506_R1_H2_R2

open ArithmeticFunction Finset OMA.S_oeis_a348506 UnitaryTail

/-- Rule out the forced largest repeated prime when its exponent is two. -/
def H1 : Prop :=
  ∀ s : Finset ℕ, ∀ e : ℕ → ℕ, ∀ c : ℕ, 2 ≤ s.card → 3 ≤ c →
    (∀ p ∈ s, p.Prime) → (∀ p ∈ s, 2 ≤ e p) →
    let A := ∏ p ∈ s, (∑ i ∈ range (e p+1), p^i)
    let B := (∏ p ∈ s, (1+p^e p))*c
    A < B →
    let q := B/(B-A)-1
    q.Prime → (∀ p ∈ s, p < q) →
    (B-(B-A)*q)*(q^2+1) ≠ A*(q+1)

/-- Rule out a recovered prime power with exponent at least three. -/
def H2 : Prop :=
  ∀ s : Finset ℕ, ∀ e : ℕ → ℕ, ∀ c : ℕ, 2 ≤ s.card → 3 ≤ c →
    (∀ p ∈ s, p.Prime) → (∀ p ∈ s, 2 ≤ e p) →
    let A := ∏ p ∈ s, (∑ i ∈ range (e p+1), p^i)
    let B := (∏ p ∈ s, (1+p^e p))*c
    A < B →
    let q := B/(B-A)
    q.Prime → (∀ p ∈ s, p < q) →
    let D := B-(B-A)*q
    0 < D → D ∣ A*(q+1) →
    ¬ ∃ f : ℕ, 3 ≤ f ∧ q^f=A*(q+1)/D-1

theorem main : H1 → H2 → OMA.R_oeis_a348506_R1.H2 := by
  intro h₁ h₂ k hk _ hd
  obtain ⟨c,hc⟩ := hd
  have hlt : c < 3 := by
    by_contra! hlarge
    obtain ⟨T,q,e,hT,hP,hE,hmax,hq,he,heq⟩ := peel k c hk.ne' hlarge hc
    let A := ∏ p ∈ T, (∑ i ∈ range (k.factorization p+1), p^i)
    let B := (∏ p ∈ T, (1+p^k.factorization p))*c
    have hB : 0 < B := Nat.mul_pos (Finset.prod_pos fun p _ => by positivity) (by omega)
    obtain ⟨hab,hqf,hpos,hform⟩ := forced_tail (A := A) (B := B) hB hq.two_le he heq
    by_cases hes : e=2
    · have hf : B/(B-A)-1=q := by rw [hqf,if_pos hes,Nat.add_sub_cancel]
      have hn := h₁ T k.factorization c hT hlarge hP hE hab
      change (B/(B-A)-1).Prime → (∀p∈T, p < B/(B-A)-1) →
        (B-(B-A)*(B/(B-A)-1))*((B/(B-A)-1)^2+1) ≠ A*((B/(B-A)-1)+1) at hn
      rw [hf] at hn
      exact hn hq hmax (by rw [← hes]; exact hform)
    · have hf : B/(B-A)=q := hqf.trans (if_neg hes)
      have hdvd : (B-(B-A)*q) ∣ A*(q+1) := ⟨q^e+1,hform.symm⟩
      have hdiv : A*(q+1)/(B-(B-A)*q) = q^e+1 := by
        rw [← hform, Nat.mul_div_cancel_left _ hpos]
      have hn := h₂ T k.factorization c hT hlarge hP hE hab
      change (B/(B-A)).Prime → (∀p∈T, p < B/(B-A)) →
        0 < B-(B-A)*(B/(B-A)) →
        (B-(B-A)*(B/(B-A))) ∣ A*((B/(B-A))+1) →
        ¬ ∃ f : ℕ, 3≤f ∧ (B/(B-A))^f=A*((B/(B-A))+1)/(B-(B-A)*(B/(B-A)))-1 at hn
      rw [hf] at hn
      exact hn hq hmax hpos hdvd ⟨e,by omega,by rw [hdiv,Nat.add_sub_cancel]⟩
  rw [hc, mul_comm (usigma k) c]
  exact Nat.mul_lt_mul_of_pos_right hlt (OMA.R_oeis_a348506_R1.usigma_pos k hk)

end OMA.R_oeis_a348506_R1_H2_R2
