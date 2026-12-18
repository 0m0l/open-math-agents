import OMAReductions.R_OeisA55487_conjecture_R1

/-! # A prime of valuation one in the factorial

For n above the certificate table, pick a prime l in (n/2,n]. In the
totient of a competitor, l comes from a repeated l or from p-1 for a
prime p above n. The latter p occurs only once. This lowers the inverse
totient comparison from n! to D = n! / (p-1); D+1 prime is automatic
to handle. The finite cases use Lucas certificates for both shifts.

Credit: @Wineondili
-/

namespace OMA.R_OeisA55487_conjecture_R1_H2_R2

open OeisA55487

theorem factorial_fourth {n : ℕ} (hn : 8 ≤ n) : n^4 ≤ n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h : (n+1)^3 ≤ n^4 := calc
      (n+1)^3 ≤ (2*n)^3 := Nat.pow_le_pow_left (by omega) _
      _ = 8*n^3 := by ring
      _ ≤ n*n^3 := Nat.mul_le_mul_right _ hn
      _ = n^4 := by ring
    rw [Nat.factorial_succ, pow_succ]
    simpa [mul_comm] using Nat.mul_le_mul_left (n+1) (h.trans ih)

/-- If the two factors exceed the pivot threshold, their shifted product is cheap
enough to dominate any totient preimage divisible by the pivot. -/
theorem threshold_cost {l u v : ℕ} (hu : l ≤ u) (hv : l ≤ v) (hbig : l^4 ≤ u*v) :
    (l-1)*(u+v+1) ≤ u*v := by
  wlog huv : u ≤ v generalizing u v
  · simpa only [Nat.add_comm v u, Nat.mul_comm v u] using
      this hv hu (by simpa [mul_comm] using hbig) (by omega)
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  have hlv : l^2 ≤ v := by
    by_contra! h
    have hsq := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    have huv2 := Nat.mul_le_mul_right v huv
    nlinarith
  have hm : 0 ≤ ((u:ℤ) - l) * ((v:ℤ) + 1 - l) := mul_nonneg (by omega) (by omega)
  zify [Nat.one_le_iff_ne_zero.mpr hl.ne'] at *
  nlinarith

theorem pivot_cost {n l m u v : ℕ} (hn : 8 ≤ n) (hl : l.Prime) (hln : l ≤ n)
    (hd : l ∣ m) (hphi : m.totient = n.factorial) (hprod : n.factorial = u*v)
    (hu : l ≤ u) (hv : l ≤ v) : (u+1)*(v+1) ≤ m := by
  obtain ⟨k, rfl⟩ := hd
  have hlarge : l^4 ≤ u*v := (Nat.pow_le_pow_left hln 4).trans
    ((factorial_fourth hn).trans_eq hprod)
  have hcost := threshold_cost hu hv hlarge
  have hloss := R_OeisA55487_conjecture_R1.prime_divisor_loss hl k
  rw [hphi, hprod] at hloss
  have he := Nat.sub_add_cancel hl.one_lt.le
  have hcomp : u*v ≤ (l-1)*k := by nlinarith [congrArg (· * k) he]
  have hk := Nat.le_of_mul_le_mul_left (hcost.trans hcomp) (by have := hl.two_le; omega)
  nlinarith

/-- A prime of valuation one in the factorial must be supplied either by a
repeated copy of itself or by one of the factors p - 1 in Euler's product. -/
theorem totient_pivot {l m : ℕ} (hl : l.Prime) (hm : m ≠ 0) (hd : l ∣ m.totient) :
    l^2 ∣ m ∨ ∃ p, p.Prime ∧ p ∣ m ∧ l ∣ p-1 := by
  rw [Nat.totient_eq_prod_factorization hm, Nat.prod_factorization_eq_prod_primeFactors] at hd
  obtain ⟨p, hpm, hp⟩ := (hl.prime.dvd_finsetProd_iff _).mp hd
  have hprime := Nat.prime_of_mem_primeFactors hpm
  rcases hl.dvd_mul.mp hp with h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hl hprime).mp (hl.dvd_of_dvd_pow h)
    left
    apply (hl.pow_dvd_iff_le_factorization hm).2
    by_contra! hsmall
    have hz : m.factorization l - 1 = 0 := by omega
    simp [hz, hl.not_dvd_one] at h
  · exact Or.inr ⟨p,hprime,Nat.dvd_of_mem_primeFactors hpm,h⟩

theorem pivot_once {n l : ℕ} (hl : l.Prime) (hln : l ≤ n) (hhalf : n < 2*l) :
    ¬ l^2 ∣ n.factorial := by
  have hl2 := hl.two_le
  have hsq : n < l^2 := by nlinarith [Nat.mul_le_mul_right l hl2]
  have hlog : Nat.log l n < 2 := (Nat.log_lt_iff_lt_pow hl.one_lt (by omega)).2 hsq
  have hdiv : n/l = 1 :=
    Nat.div_eq_of_lt_le (k:=1) (by simpa using hln) (by simpa [two_mul] using hhalf)
  have hval : n.factorial.factorization l = 1 := by
    rw [Nat.factorization_factorial hl hlog]
    simp [show Finset.Ico 1 2 = {1} by decide, hdiv]
  rw [hl.pow_dvd_iff_le_factorization n.factorial_ne_zero, hval]
  decide

theorem large_link {n l p : ℕ} (hn : 100 < n) (hhalf : n < 2*l) (hl : l.Prime)
    (hp : p.Prime) (hd : l ∣ p-1) : n < p := by
  obtain ⟨k,hk⟩ := hd
  have hp2 := hp.two_le
  have hlOdd := hl.eq_two_or_odd
  have hpOdd := hp.eq_two_or_odd
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; omega
  have hk1 : k ≠ 1 := by
    rintro rfl
    simp only [mul_one] at hk
    omega
  have h := Nat.mul_le_mul_left l (show 2 ≤ k by omega)
  omega

theorem strict_sum {F u v x y : ℕ} (hu : F = u*v) (hx : F = x*y)
    (h : (u+1)*(v+1) < (x+1)*(y+1)) : u+v < x+y := by nlinarith

theorem finite_block (b : ℕ) (rows : List (ℕ × ℕ × ℕ)) :
    let cert (n d g : ℕ) := npowBinRec d (g : ZMod (d+1)) = 1 ∧ ∀ j : Fin (n+1),
      j.val.Prime → j.val ∣ d → npowBinRec (d/j.val) (g : ZMod (d+1)) ≠ 1
    (∀ i : Fin rows.length, let n := b+i.val
      let row := rows.get i
      let d := row.1
      let e := n.factorial/d
      n.factorial = d*e ∧ (d+e)^3 ≤ n.factorial^2 ∧ cert n d row.2.1 ∧ cert n e row.2.2) →
    ∀ n, b ≤ n → n < b+rows.length → ∃ u v : ℕ,
      n.factorial = u*v ∧ (u+1).Prime ∧ (v+1).Prime ∧ (u+v)^3 ≤ n.factorial^2 := by
  dsimp only
  intro checked n lo hi
  let i : Fin rows.length := ⟨n-b,by omega⟩
  have heq : b+i.val = n := by dsimp [i]; omega
  have h := checked i
  rw [heq] at h
  obtain ⟨hprod,hshort,h1,h2⟩ := h
  exact ⟨_,_,hprod,
    R_OeisA55487_conjecture_R1.shifted_prime_certificate ⟨_,hprod⟩ _ h1,
    R_OeisA55487_conjecture_R1.shifted_prime_certificate ⟨_,hprod.trans (Nat.mul_comm _ _)⟩ _ h2,
    hshort⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem finite_witnesses {n : ℕ} (lo : 100 < n) (hi : n ≤ 112) :
    ∃ u v : ℕ, n.factorial = u*v ∧ (u+1).Prime ∧ (v+1).Prime ∧
      (u+v)^3 ≤ n.factorial^2 := by
  by_cases h101 : n < 104
  · apply finite_block 101 [
      (97264242025187309421745659791622523612059824947483715975327554889318400000,107,89),
      (304784580607222395326515136607445369564392832489420866370003795968000000000000,83,127),
      (7051228436703909954311717761089181558671568108618313875360931567307325440000000000000000000,103,127)] (by decide +kernel) n (by omega)
    exact h101
  by_cases h104 : n < 107
  · apply finite_block 104 [
      (68284958306326789918223078925216246872044083215775691702272000,101,137),
      (1496484519391315089149383486681015816974339893848318118860519636992000000000000000000000,89,67),
      (722910180825273757772788203174425710254210732580250362183680000000000000000000000,71,83)] (by decide +kernel) n (by omega)
    exact h104
  by_cases h107 : n < 110
  · apply finite_block 107 [
      (16651309766099160364646008423851971227157040184920370407208881617139520493322240000000,59,73),
      (349677597654635577870808615552578848669533368821711762563201975072063488000000000000,134,83),
      (81545598650381670194795052606674328619700388576839203917461947483207404933002150321853504159744000000000,103,107)] (by decide +kernel) n (by omega)
    exact h107
  by_cases h110 : n < 113
  · apply finite_block 110 [
      (144716026714768669591269901284358818158170029728373592744825144505091655536130129920,127,61),
      (224720291592387937422210860748512681269553402267662111572350553825840000000000000,79,229),
      (13095145076855923542532487344865472431972913526582434654407321790174189603926667058741248000000000000,101,71)] (by decide +kernel) n (by omega)
    exact h110
  omega

/-- Starting with any shifted-prime pair, produce a pair whose two factors
cover one prime in the upper half of the factorial's index range. -/
def H1 : Prop := ∀ n : ℕ, 112 < n → ¬ isFactorialPrime n →
    (∃ x y : ℕ, n.factorial = x*y ∧ (x+1).Prime ∧ (y+1).Prime) →
    ∃ l u v : ℕ, l.Prime ∧ l ≤ n ∧ n < 2*l ∧ n.factorial = u*v ∧
      (u+1).Prime ∧ (v+1).Prime ∧ l ≤ u ∧ l ≤ v

/-- Compare against the least inverse totient of a strictly smaller cofactor.
Only a prime p above n linked by l ∣ p-1, with composite D+1, needs this bound. -/
def H2 : Prop := ∀ n l p D : ℕ, 112 < n → ¬ isFactorialPrime n →
    l.Prime → l ≤ n → n < 2*l → p.Prime → n < p → l ∣ p-1 →
    n.factorial = (p-1)*D → ¬ l ∣ D → ¬ (D+1).Prime →
    (∃ x y : ℕ, n.factorial = x*y ∧ (x+1).Prime ∧ (y+1).Prime) →
    (∃ t : ℕ, 0 < t ∧ t.totient = D) →
    ∃ u v : ℕ, n.factorial = u*v ∧ (u+1).Prime ∧ (v+1).Prime ∧
      (u+1)*(v+1) ≤ p * sInf {t : ℕ | 0 < t ∧ t.totient = D}

theorem main : H1 → H2 → OMA.R_OeisA55487_conjecture_R1.H2 := by
  intro hthreshold hlink n hn hcom x y m hxy hx hy hphi _ hgap hlt
  by_cases hfin : n ≤ 112
  · obtain ⟨u,v,huv,hu,hv,hs⟩ := finite_witnesses hn hfin
    refine ⟨u,v,huv,hu,hv,?_⟩
    have hex : (x+1)*(y+1) = n.factorial+x+y+1 := by rw [hxy]; ring
    have hle : m-n.factorial ≤ x+y := by omega
    by_contra! h
    exact (not_lt_of_ge (Nat.pow_le_pow_left (hle.trans h) 3)) (hs.trans_lt hgap)
  have hn' : 112 < n := by omega
  have seed : ∃ a b : ℕ, n.factorial = a*b ∧ (a+1).Prime ∧ (b+1).Prime :=
    ⟨x,y,hxy,hx,hy⟩
  obtain ⟨l,u,v,hl,hln,hhalf,huv,hu,hv,hlu,hlv⟩ := hthreshold n hn' hcom seed
  have hpos : 0 < m := lt_of_lt_of_le n.factorial_pos (hphi ▸ Nat.totient_le m)
  have hld : l ∣ m.totient := hphi ▸ hl.dvd_factorial.mpr hln
  rcases totient_pivot hl hpos.ne' hld with hs | ⟨p,hp,hpm,hlp⟩
  · have hd : l ∣ m := (dvd_pow_self l (by decide : 2 ≠ 0)).trans hs
    have hb := pivot_cost (by omega : 8 ≤ n) hl hln hd hphi huv hlu hlv
    exact ⟨u,v,huv,hu,hv,strict_sum huv hxy (hb.trans_lt hlt)⟩
  · have hpn := large_link hn hhalf hl hp hlp
    obtain ⟨t,rfl⟩ := hpm
    have ht : 0 < t := Nat.pos_of_mul_pos_left hpos
    have hcop : ¬ p ∣ t := by
      intro hd
      rw [Nat.totient_mul_of_prime_of_dvd hp hd] at hphi
      exact hpn.not_ge (hp.dvd_factorial.mp ⟨_,hphi.symm⟩)
    have hD : n.factorial = (p-1)*t.totient :=
      hphi.symm.trans (Nat.totient_mul_of_prime_of_not_dvd hp hcop)
    have hDfree : ¬ l ∣ t.totient := by
      intro he
      apply pivot_once hl hln hhalf
      rw [pow_two,hD]
      exact Nat.mul_dvd_mul hlp he
    by_cases hpartner : (t.totient+1).Prime
    · have ht1 : 1 < t := by
        by_contra! h
        have he : t = 1 := by omega
        rw [he,Nat.totient_one,mul_one] at hD
        apply hcom
        change (n.factorial+1).Prime
        rwa [hD,Nat.sub_add_cancel hp.one_lt.le]
      have hcost := Nat.mul_le_mul_left p (Nat.totient_lt t ht1)
      have hpp : p-1+1 = p := Nat.sub_add_cancel hp.one_lt.le
      refine ⟨p-1,t.totient,hD,by rwa [hpp],hpartner,strict_sum hD hxy ?_⟩
      simpa only [hpp] using hcost.trans_lt hlt
    · obtain ⟨a,b,hab,ha,hb,hcost⟩ := hlink n l p t.totient hn' hcom hl hln hhalf
        hp hpn hlp hD hDfree hpartner seed ⟨t,ht,rfl⟩
      have hmin : sInf {w : ℕ | 0 < w ∧ w.totient = t.totient} ≤ t :=
        Nat.sInf_le (show 0 < t ∧ t.totient = t.totient from ⟨ht,rfl⟩)
      exact ⟨a,b,hab,ha,hb,strict_sum hab hxy
        ((hcost.trans (Nat.mul_le_mul_left p hmin)).trans_lt hlt)⟩

end OMA.R_OeisA55487_conjecture_R1_H2_R2
