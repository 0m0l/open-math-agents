import OMAReductions.R_oeis_a190638_R3_H1_R1

/-!
Size bounds for exceptional terms of A190638.

Let p be the least prime of n, and q the least prime of m = 2n-1.
Each prime r dividing m must have an odd prime dividing both nm and r-1.
At q such a prime comes from n, giving q ≥ 2p+1. If n ≤ p³ then m must
be the product of two primes q,t. Of the primes of n only p can be
small enough to divide q-1 or t-1. Thus q = 1 mod p, t = -1 mod p,
and q divides t-1. This makes t too large.

For a pure prime power p^e, every nontrivial divisor x of m has an
odd positive representative c mod p with q(c+1) ≤ 2x. At x = m/q this
gives pq² ≤ m. For e = 4 it then suffices to study the quotient of
8a⁴-1 by q = 2ap+1.

Uses term_facts from R3, based on R1 by ellisjr and R2 by muhuuh.
The order argument in factor_link adapts three_dvd from those reductions.
-/

open OMA.S_oeis_a190638

private theorem factor_link {n m q : ℕ} (hm : m = 2*n-1) (hn : 2 ≤ n)
    (h4 : n % 4 = 1) (h3 : n % 3 ≠ 2) (hq : q.Prime) (hqm : q ∣ m)
    (hpow : (2 : ZMod m) ^ (n*m) = -1) :
    ∃ d : ℕ, d.Prime ∧ 3 ≤ d ∧ (d ∣ n ∨ d ∣ m) ∧ d ∣ q-1 := by
  subst m
  have hfact : Fact q.Prime := ⟨hq⟩
  -- q is odd
  have hq2 : q ≠ 2 := by
    rintro rfl
    obtain ⟨c, hc⟩ := hqm
    omega
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  -- 2^b = -1 in ZMod q
  have hpowq : (2 : ZMod q) ^ (n * (2 * n - 1)) = -1 := by
    have h := congrArg (ZMod.castHom hqm (ZMod q)) hpow
    rw [map_pow, map_neg, map_one] at h
    have h2 : (ZMod.castHom hqm (ZMod q)) (2 : ZMod (2 * n - 1)) = 2 := map_ofNat _ 2
    rwa [h2] at h
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have h0' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at h0'
    have := Nat.le_of_dvd (by norm_num) h0'
    omega
  have hf : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have hsq : (2 : ZMod q) ^ (2 * (n * (2 * n - 1))) = 1 := by
    rw [mul_comm, pow_mul, hpowq]; norm_num
  by_cases hg : Nat.gcd (n*(2*n-1)) (q-1) = 1
  · have hcop : Nat.Coprime (n*(2*n-1)) (q-1) := hg
    have hg2 : Nat.gcd (2 * (n * (2 * n - 1))) (q - 1) ∣ 2 := by
      rw [Nat.Coprime.gcd_mul_right_cancel 2 hcop]
      exact Nat.gcd_dvd_left _ _
    have hgpow : (2 : ZMod q) ^ Nat.gcd (2 * (n * (2 * n - 1))) (q - 1) = 1 :=
      pow_gcd_eq_one.mpr ⟨hsq, hf⟩
    have h4one : (2 : ZMod q) ^ 2 = 1 := by
      obtain ⟨c, hc⟩ := hg2
      rw [hc, pow_mul, hgpow, one_pow]
    have h3zero : ((3 : ℕ) : ZMod q) = 0 := by
      have : (2 : ZMod q) ^ 2 - 1 = 0 := by rw [h4one]; ring
      push_cast
      linear_combination this
    rw [ZMod.natCast_eq_zero_iff] at h3zero
    have hq3' : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3zero
    rw [hq3'] at hqm
    omega
  obtain ⟨d,hd,hdiv⟩ := Nat.exists_prime_and_dvd hg
  have hrs := hd.dvd_mul.mp (hdiv.trans (Nat.gcd_dvd_left _ _))
  refine ⟨d,hd,?_,hrs,hdiv.trans (Nat.gcd_dvd_right _ _)⟩
  have h2 := hd.two_le
  by_contra! h
  have de : d = 2 := by omega
  rw [de] at hrs
  omega

private theorem factor_pair {n p d : ℕ} (hp : p.Prime) (hd : d.Prime)
    (hpmin : n.minFac = p) (hpn : p ∣ n) (hdn : d ∣ n)
    (hn : n ≤ p^3) (hn0 : 0 < n) (hne : d ≠ p) : n = p*d := by
  have cop : p.Coprime d := hp.coprime_iff_not_dvd.mpr fun h =>
    hne ((Nat.prime_dvd_prime_iff_eq hp hd).mp h).symm
  obtain ⟨r, hr⟩ := cop.mul_dvd_of_dvd_of_dvd hpn hdn
  by_cases hr1 : r = 1
  · simpa [hr1] using hr
  have hr0 : r ≠ 0 := by intro h; rw [h, mul_zero] at hr; omega
  have hrl := Nat.minFac_le_of_dvd (show 2 ≤ r by omega) (show r ∣ n from ⟨p*d, by rw [hr,mul_comm r]⟩)
  have hdl := Nat.minFac_le_of_dvd hd.two_le hdn
  have hlt : p^3 < n := calc
    p^3 = p*p*p := by ring
    _ < p*d*p := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left (by omega) hp.pos) hp.pos
    _ ≤ p*d*r := Nat.mul_le_mul_left _ (by omega)
    _ = n := hr.symm
  omega

private theorem large_product {n p q t : ℕ} (hp : 3 ≤ p) (hq : 2*p+1 ≤ q)
    (hm : q*t+1 = 2*n) (hn : n ≤ p^3)
    (hqt : q ∣ t-1) (ht : 1 < t) (hqp : (q : ZMod p) = 1)
    (htp : (t : ZMod p) = -1) : False := by
  obtain ⟨b,hb⟩ := hqt
  have heq : t = q*b+1 := by omega
  have hdiv : p ∣ b+2 := by
    rw [← ZMod.natCast_eq_zero_iff]
    rw [heq] at htp
    push_cast at htp ⊢
    rw [hqp,one_mul] at htp
    linear_combination htp
  have hl := Nat.le_of_dvd (by omega) hdiv
  have ht' : (2*p+1)*(p-2)+1 ≤ t := by
    rw [heq]
    exact Nat.add_le_add_right (Nat.mul_le_mul hq (by omega)) 1
  have hs := Nat.mul_le_mul hq ht'
  have he : p-2+2 = p := by omega
  have hpoly : 2*p^3 < (2*p+1)*((2*p+1)*(p-2)+1) := by
    generalize hy : p - 2 = y at *
    rw [← he]
    have hy1 : 1 ≤ y := by omega
    nlinarith [Nat.mul_le_mul_right (y^2) hy1, Nat.mul_le_mul_right y hy1]
  omega

set_option maxHeartbeats 1600000 in
private theorem cube_bound (n : ℕ) (h : isTerm n) (h3 : n % 3 ≠ 2) :
    n.minFac ^ 3 < n := by
  obtain ⟨h4,hn,hpow⟩ := OMA.R_oeis_a190638_R3.term_facts n h
  by_contra! hsize
  let m := 2*n-1
  let p := n.minFac
  let q := m.minFac
  have hm : m+1 = 2*n := by omega
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hpn : p ∣ n := Nat.minFac_dvd _
  have hqm : q ∣ m := Nat.minFac_dvd _
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    by_contra! he
    rw [show p = 2 by omega] at hpn
    omega
  change n ≤ p^3 at hsize
  obtain ⟨d,hd,hd3,hds,hdq⟩ := factor_link (n:=n) rfl hn h4 h3 hq hqm hpow
  have hq2 := hq.two_le
  have hdle := Nat.le_of_dvd (by omega) hdq
  have hdn : d ∣ n := by
    rcases hds with hdn | hdm
    · exact hdn
    · have hmin : q ≤ d := Nat.minFac_le_of_dvd hd.two_le hdm
      omega
  have hdp : p ≤ d := Nat.minFac_le_of_dvd hd.two_le hdn
  have hqlo : 2*p+1 ≤ q := by
    obtain ⟨b,hb⟩ := hdq
    have hodd : ¬2 ∣ q := by intro h; have := h.trans hqm; omega
    have hod : ¬2 ∣ d := by intro h; have := h.trans hdn; omega
    have hb2 : 2 ≤ b := by
      by_contra! he
      interval_cases b <;> simp at hb <;> omega
    have hmul := Nat.mul_le_mul hdp hb2
    rw [mul_comm p] at hmul
    omega
  obtain ⟨t, hmt⟩ := hqm
  have ht1 : t ≠ 1 := by
    intro ht
    have hmq : m = q := by simpa [ht] using hmt
    have hd2 : d ∣ 2 := by
      have hsum : 2*n-(q-1) = 2 := by omega
      exact hsum ▸ (Nat.dvd_sub (dvd_mul_of_dvd_right hdn 2) hdq)
    have := Nat.le_of_dvd (by decide) hd2
    omega
  have ht0 : t ≠ 0 := by intro ht; rw [ht,mul_zero] at hmt; omega
  have htm : t ∣ m := ⟨q,by rw [hmt, mul_comm t]⟩
  have hqt : q ≤ t := Nat.minFac_le_of_dvd (by omega) htm
  have htp : t.Prime := by
    by_contra hnt
    have ha := Nat.minFac_prime ht1
    have hamin : q ≤ t.minFac := Nat.minFac_le_of_dvd ha.two_le ((Nat.minFac_dvd t).trans htm)
    obtain ⟨b,hb⟩ := Nat.minFac_dvd t
    have hb2 : 2 ≤ b := by
      by_contra! hlo
      interval_cases b
      · simp at hb; omega
      · simp at hb; exact hnt (hb.symm ▸ ha)
    have hdv : b ∣ t := ⟨t.minFac,hb.trans (mul_comm _ _)⟩
    have hbmin : q ≤ b := Nat.minFac_le_of_dvd hb2 (hdv.trans htm)
    have hge : (2*p)^3 ≤ m := calc
      (2*p)^3 = (2*p)*((2*p)*(2*p)) := by ring
      _ ≤ q*(t.minFac*b) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ = m := by rw [← hb, ← hmt]
    nlinarith
  have small : ∀ l : ℕ, l.Prime → l ∣ n → l < t → l = p := by
    intro l hl hln hlt
    by_contra hne
    have hnl := factor_pair hp hl rfl hpn hln hsize (by omega) hne
    have hmul := Nat.mul_le_mul (show 2*p ≤ q by omega) (le_of_lt hlt)
    nlinarith
  have hdp' : d = p := small d hd hdn (by omega)
  have hqp : (q : ZMod p) = 1 := by
    rw [hdp'] at hdq
    obtain ⟨b,hb⟩ := hdq
    rw [show q = p*b+1 by omega]
    push_cast
    simp
  have htp' : (t : ZMod p) = -1 := by
    have eq : q*t+1 = 2*n := by omega
    have hh := congrArg (Nat.cast : ℕ → ZMod p) eq
    push_cast at hh
    rw [hqp, (ZMod.natCast_eq_zero_iff n p).mpr hpn] at hh
    linear_combination hh
  obtain ⟨r,hr,hr3,hrs,hrt⟩ := factor_link (m:=m) (n:=n) rfl hn h4 h3 htp htm hpow
  have hrl := Nat.le_of_dvd (by omega) hrt
  rcases hrs with hrn | hrm
  · have hrp := small r hr hrn (by omega)
    rw [hrp] at hrt
    have ht2 : p ∣ 2 := by
      rw [← ZMod.natCast_eq_zero_iff]
      obtain ⟨b,hb⟩ := hrt
      rw [show t = p*b+1 by omega] at htp'
      push_cast at htp' ⊢
      rw [ZMod.natCast_self] at htp'
      linear_combination htp'
    have := Nat.le_of_dvd (by decide) ht2
    omega
  · rw [hmt] at hrm
    rcases hr.dvd_mul.mp hrm with hrq | hrtt
    · have heq := (Nat.prime_dvd_prime_iff_eq hr hq).mp hrq
      rw [heq] at hrt
      exact large_product hp3 hqlo (by omega) hsize hrt (by omega) hqp htp'
    · have heq := (Nat.prime_dvd_prime_iff_eq hr htp).mp hrtt
      omega

-- Every divisor x > 1 of m has a small positive odd representative mod p.
-- If a prime x is not 1 mod p, some smaller prime r of m divides x-1.
-- Replacing r by its representative works because (x-1)/r is even.
set_option maxHeartbeats 900000 in
private theorem small_rep {p m q : ℕ} (hm : ¬2 ∣ m) (hq : 2 ≤ q)
    (hmin : ∀ x : ℕ, 2 ≤ x → x ∣ m → q ≤ x)
    (link : ∀ x : ℕ, x.Prime → x ∣ m → p ∣ x-1 ∨
      ∃ r : ℕ, r.Prime ∧ r ∣ m ∧ r ∣ x-1)
    (x : ℕ) (hx : 2 ≤ x) (hxm : x ∣ m) :
    ∃ c : ℕ, c%2 = 1 ∧ (x : ZMod p) = (c : ZMod p) ∧ q*(c+1) ≤ 2*x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hxp : x.Prime
    · rcases link x hxp hxm with hpx | ⟨r,hr,hrm,hrx⟩
      · obtain ⟨z,hz⟩ := hpx
        refine ⟨1,rfl,?_,by have := hmin x hx hxm; omega⟩
        rw [show x = p*z+1 by omega]
        push_cast
        simp
      · have hrle := Nat.le_of_dvd (by omega) hrx
        obtain ⟨c,hc,he,hb⟩ := ih r (by omega) hr.two_le hrm
        obtain ⟨b,heq⟩ := hrx
        have hx' : x = r*b+1 := by omega
        have oddr : r%2 = 1 := by
          have : ¬2 ∣ r := fun h => hm (h.trans hrm)
          omega
        have hbe : b%2 = 0 := by
          have : ¬2 ∣ x := fun h => hm (h.trans hxm)
          have hh : (r*b)%2 = 0 := by omega
          simpa [Nat.mul_mod,oddr] using hh
        have hb2 : 2 ≤ b := by
          by_contra! h
          rw [show b = 0 by omega, mul_zero] at hx'
          omega
        refine ⟨c*b+1,?_,?_,?_⟩
        · rw [Nat.add_mod, Nat.mul_mod, hbe]; simp
        · rw [hx']; push_cast; rw [he]
        · nlinarith only [Nat.mul_le_mul_right b hb, Nat.mul_le_mul_left q hb2, hx']
    · obtain ⟨z,hz⟩ := Nat.minFac_dvd x
      have hy := Nat.minFac_prime (show x ≠ 1 by omega)
      have hy2 := hy.two_le
      have hz2 : 2 ≤ z := by
        by_contra! h
        interval_cases z
        · simp at hz; omega
        · simp at hz; exact hxp (hz.symm ▸ hy)
      have hzy : z ∣ x := ⟨x.minFac,hz.trans (mul_comm _ _)⟩
      have hylt : x.minFac < x := by nlinarith [Nat.mul_le_mul_left x.minFac hz2]
      have hzlt : z < x := by nlinarith [Nat.mul_le_mul_right z hy2]
      obtain ⟨a,ha,hea,hba⟩ := ih _ hylt hy2 ((Nat.minFac_dvd x).trans hxm)
      obtain ⟨b,hb,heb,hbb⟩ := ih _ hzlt hz2 (hzy.trans hxm)
      have hbz : b ≤ z := by nlinarith [Nat.mul_le_mul_right (b+1) hq]
      refine ⟨a*b,by rw [Nat.mul_mod,ha,hb],?_,?_⟩
      · calc
          (x : ZMod p) = ((x.minFac*z : ℕ) : ZMod p) := congrArg _ hz
          _ = _ := by push_cast; rw [hea,heb]
      · have hle : a*b+1 ≤ (a+1)*z := by nlinarith [Nat.mul_le_mul_left a hbz]
        nlinarith only [Nat.mul_le_mul_left q hle, Nat.mul_le_mul_right z hba, hz]

-- The factor 2a in q = 2ap+1 is forced to be small by the bound on m/q.
private theorem power_bound {p e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (he : 2 ≤ e) (h : isTerm (p^e)) (h3 : p^e%3 ≠ 2) :
    ∃ a : ℕ, 1 ≤ a ∧ (2*p^e-1).minFac = 2*a*p+1 ∧
      (2*a*p+1)^2 * p < 2*p^e := by
  obtain ⟨h4,hn,hpow⟩ := OMA.R_oeis_a190638_R3.term_facts _ h
  let m := 2*p^e-1
  let q := m.minFac
  have hm : m+1 = 2*p^e := by omega
  have hmo : ¬2 ∣ m := by omega
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hq2 := hq.two_le
  have hqm : q ∣ m := Nat.minFac_dvd _
  have link : ∀ x : ℕ, x.Prime → x ∣ m → p ∣ x-1 ∨
      ∃ r : ℕ, r.Prime ∧ r ∣ m ∧ r ∣ x-1 := by
    intro x hx hxm
    obtain ⟨r,hr,_,hdiv,hrx⟩ := factor_link (n:=p^e) (m:=m) rfl hn h4 h3 hx hxm hpow
    rcases hdiv with hrp | hrm
    · have eq := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hrp)
      exact Or.inl (eq ▸ hrx)
    · exact Or.inr ⟨r,hr,hrm,hrx⟩
  have hmin : ∀ x : ℕ, 2 ≤ x → x ∣ m → q ≤ x := fun _ h1 h2 =>
    Nat.minFac_le_of_dvd h1 h2
  have hpq : p ∣ q-1 := by
    rcases link q hq hqm with hq' | ⟨r,hr,hrm,hrq⟩
    · exact hq'
    · have := hmin r hr.two_le hrm
      have := Nat.le_of_dvd (by omega) hrq
      omega
  obtain ⟨b,hb⟩ := hpq
  have ho : p%2 = 1 := by
    have := hp.odd_of_ne_two (by omega)
    exact Nat.odd_iff.mp this
  have hbe : b%2 = 0 := by
    have : ¬2 ∣ q := fun h => hmo (h.trans hqm)
    have hh : (p*b)%2 = 0 := by omega
    simpa [Nat.mul_mod,ho] using hh
  obtain ⟨a,ha⟩ := Nat.dvd_of_mod_eq_zero hbe
  have heq : q = 2*a*p+1 := by rw [ha,mul_comm p] at hb; omega
  have ha1 : 1 ≤ a := by
    by_contra! h0
    rw [show a = 0 by omega] at heq
    simp at heq
    omega
  refine ⟨a,ha1,heq,?_⟩
  obtain ⟨t,ht⟩ := hqm
  have htp : (t : ZMod p) = -1 := by
    have hq1 : (q : ZMod p) = 1 := by rw [heq]; push_cast; simp
    have eq : q*t+1 = 2*p^e := by omega
    have hh := congrArg (Nat.cast : ℕ → ZMod p) eq
    push_cast at hh
    rw [hq1,ZMod.natCast_self,zero_pow (by omega : e ≠ 0)] at hh
    linear_combination hh
  have ht2 : 2 ≤ t := by
    by_contra! h0
    interval_cases t
    · simp at ht; omega
    · have hp2 : p ∣ 2 := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast at htp ⊢
        linear_combination htp
      have := Nat.le_of_dvd (by decide) hp2
      omega
  obtain ⟨c,hc,hec,hbnd⟩ := small_rep hmo hq2 hmin link t ht2 ⟨q,ht.trans (mul_comm _ _)⟩
  have hdiv : p ∣ c+1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [← hec,htp]
    ring
  obtain ⟨z,hz⟩ := hdiv
  have hz2 : 2 ≤ z := by
    by_contra! h0
    interval_cases z
    · simp at hz
    · simp at hz
      omega
  have hcl : 2*p ≤ c+1 := by nlinarith [Nat.mul_le_mul_left p hz2]
  have hle : q*p ≤ t := by nlinarith only [hbnd, Nat.mul_le_mul_left q hcl]
  rw [← heq]
  nlinarith only [Nat.mul_le_mul_left q hle, ht, hm]

-- In exponent four we would have 2a² < p and 2ap+1 dividing 8a⁴-1.
-- The quotient k must be 2a-1, which forces k to divide 1.
set_option maxHeartbeats 800000 in
private theorem no_four {p a : ℕ} (hp : 5 ≤ p) (ha : 1 ≤ a)
    (hd : 2*a*p+1 ∣ 2*p^4-1) (hb : (2*a*p+1)^2 * p < 2*p^4) : False := by
  let q := 2*a*p+1
  have hq : q = 2*a*p+1 := rfl
  have hlt : 2*a^2 < p := by
    by_contra! h
    nlinarith only [hb, Nat.mul_le_mul_right (2*p^3) h, Nat.zero_le (4*a*p^2+p)]
  have he : (2 : ZMod q)*p^4 = 1 := by
    obtain ⟨z,hz⟩ := hd
    have hpos : 1 ≤ 2*p^4 := by
      have : 0 < 2*p^4 := by positivity
      omega
    have heq : 2*p^4 = q*z+1 := by rw [hq]; omega
    have hh := congrArg (Nat.cast : ℕ → ZMod q) heq
    push_cast at hh
    simpa using hh
  have hq0 : (2 : ZMod q)*a*p = -1 := by
    have hh := congrArg (Nat.cast : ℕ → ZMod q) hq
    push_cast at hh
    rw [ZMod.natCast_self] at hh
    linear_combination -hh
  have hdiv : q ∣ 16*a^4-2 := by
    have hl : 2 ≤ 16*a^4 := by
      have : 0 < a^4 := by positivity
      omega
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hl]
    push_cast
    have hpow : ((2 : ZMod q)*a*p)^4 = 1 := by rw [hq0]; norm_num
    linear_combination 2*hpow - 16*(a:ZMod q)^4*he
  obtain ⟨c,hc⟩ := hdiv
  have heu : 16*a^4 = (2*a*p+1)*c+2 := by
    rw [hq] at hc
    have : 0 < a^4 := by positivity
    omega
  have hc2 : c%2 = 0 := by
    have aux : 2*(8*a^4) = 2*(a*p*c)+c+2 := by nlinarith only [heu]
    omega
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero hc2
  rw [hk] at heu
  have hk0 : 8*a^4 = (2*a*p+1)*k+1 := by nlinarith only [heu]
  have hka : 2*a ∣ k+1 := by
    have hs : 8*a^4 - 2*a*(p*k) = k+1 := by
      have : 8*a^4 = 2*a*(p*k)+(k+1) := by nlinarith only [hk0]
      omega
    rw [← hs]
    exact Nat.dvd_sub ⟨4*a^3,by ring⟩ (dvd_mul_right _ _)
  have hlo := Nat.le_of_dvd (by omega) hka
  have hhi : k < 2*a := by
    by_contra! hge
    nlinarith only [Nat.mul_lt_mul_of_pos_left hlt (show 0 < 4*a^2 by positivity),
      Nat.mul_le_mul_left (2*a*p+1) hge, hk0, ha]
  have hk1 : k+1 = 2*a := by omega
  have he3 : 4*a^3 = p*k+1 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2*a by omega)
    nlinarith only [hk0,hk1]
  have hd1 : k ∣ 1 := by
    have hh : (2*p)*k+2 = (k+1)^3 := by rw [hk1]; nlinarith only [he3]
    have h' : (2*p)*k+2 = k*(k^2+3*k+3)+1 := by nlinarith only [hh]
    have hz : k*(k^2+3*k+3)-(2*p)*k = 1 := by omega
    rw [← hz]
    exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_left _ _)
  have := Nat.le_of_dvd (by decide) hd1
  rw [show a = 1 by omega, show k = 1 by omega] at he3
  norm_num at he3
  omega


theorem OMA.solution : OMA.R_oeis_a190638_R3_H1_R1.H1 := by
  refine ⟨cube_bound,?_⟩
  intro p e hp he hd h h3
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    by_contra! hsmall
    have hle := Nat.pow_le_pow_right hp.pos he
    interval_cases p
    · have hsmall' := Nat.le_of_dvd (show 0 < 2^(2-1:ℕ)-1 by decide) hd
      norm_num at hsmall'
      norm_num at hle
      omega
    · have hsmall' := Nat.le_of_dvd (show 0 < 2^(3-1:ℕ)-1 by decide) hd
      norm_num at hsmall'
      norm_num at hle
      omega
    · norm_num at hp
  obtain ⟨a,ha,heq,hb⟩ := power_bound hp hp5 he h h3
  refine ⟨?_,by rw [heq]; exact hb⟩
  rintro rfl
  apply no_four hp5 ha _ hb
  rw [← heq]
  exact Nat.minFac_dvd _
