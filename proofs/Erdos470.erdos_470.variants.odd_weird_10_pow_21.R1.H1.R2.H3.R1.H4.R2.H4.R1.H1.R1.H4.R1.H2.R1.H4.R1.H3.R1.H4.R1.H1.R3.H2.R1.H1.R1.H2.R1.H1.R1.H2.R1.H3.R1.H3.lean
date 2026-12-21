import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1

-- Credit: @para1lel

/-
The four gaps in the divisor sums of 202275 are prime to 3 and 31. Since
31 divides σ(5²), there must be at least four factors of 5.
The size bound leaves at most two repeated factors in
the five free primes. After sieving the first three, Euclidean division
excludes the bounded product of the last two by a linear congruence.
-/

namespace FivePrimes

open Finset ArithmeticFunction

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, sum_insert (by simpa using hp.ne_one.symm), sum_singleton,
    add_comm]

private def gap (b : ℕ) := if b%3 = 1 then 11 else 1

private lemma residue_one {p : ℕ} (hp : p.Prime) (pl : 45 ≤ p) (op : Odd p)
    (bad : ¬3 ∣ p+1) : p%6 = 1 := by
  have np : ¬3 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h
    omega
  rw [Nat.odd_iff] at op
  have hm : (p%6)%2 = 1 := by rw [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)]; exact op
  have hn : ¬3 ∣ p%6 := by
    simpa [Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)] using np
  have he : ¬3 ∣ p%6+1 := by
    intro h
    apply bad
    rw [← Nat.mod_add_div p 6,add_right_comm]
    exact dvd_add h (dvd_mul_of_dvd_left (by decide) _)
  have hl : p%6 < 6 := Nat.mod_lt _ (by decide)
  generalize p%6 = u at hm hn he hl ⊢
  interval_cases u <;> omega

private def start (e : ℕ) := if e = 2 then 47 else 49

private def sieve (e n : ℕ) : List ℕ :=
  ((List.range (n/6+1)).map fun i => start e + 6*i).filter fun p =>
    decide (p ≤ n ∧ p.gcd 6541380665835015 = 1)

private lemma residue {p e : ℕ} (hp : p.Prime) (op : Odd p) (lo : 45 ≤ p)
    (he : 1 ≤ e ∧ e ≤ 3) (bad : ¬3 ∣ sigma 1 (p^e)) :
    (if e=2 then p%6 = 5 else p%6 = 1) := by
  have np : ¬3 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h
    omega
  rw [sigma_one_apply_prime_pow hp] at bad
  rcases (by omega : e=1 ∨ e=2 ∨ e=3) with rfl|rfl|rfl
  · apply residue_one hp lo op
    simpa [sum_range_succ,add_comm] using bad
  · simp only [if_true]
    rw [Nat.odd_iff] at op
    by_contra hb
    obtain ⟨u,rfl⟩ : ∃ u, p = 3*u+1 := ⟨p/3,by omega⟩
    apply bad
    refine ⟨3*u^2+3*u+1,?_⟩
    simp only [sum_range_succ,sum_range_zero]
    ring
  · apply residue_one hp lo op
    intro h
    apply bad
    have eq : ∑ i ∈ range (3+1), p^i = (p+1)*(p^2+1) := by
      simp only [sum_range_succ,sum_range_zero]
      ring
    rw [eq]
    exact dvd_mul_of_dvd_left h _

private lemma sieve_mem {p e n : ℕ} (hp : p.Prime) (op : Odd p) (lo : 45 ≤ p)
    (he : 1 ≤ e ∧ e ≤ 3) (bad : ¬3 ∣ sigma 1 (p^e)) (hi : p ≤ n) : p ∈ sieve e n := by
  have hm := residue hp op lo he bad
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨(p - start e) / 6, List.mem_range.mpr (by omega), ?_⟩, ?_⟩
  · unfold start
    split <;> split at hm <;> omega
  apply decide_eq_true
  refine ⟨hi,?_⟩
  apply hp.coprime_iff_not_dvd.mpr
  change ¬p ∣ 3*5*7*11*13*17*19*23*29*31*37*41*43
  simp only [hp.dvd_mul]
  intro h
  rcases h with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h <;>
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h

private lemma double_gap {a b t q r : ℕ} (ha : 3 ∣ a)
    (hq : q.Prime) (hr : r.Prime) (oq : Odd q) (or' : Odd r) (ql : 45 ≤ q) (qr : q < r)
    (ht : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22)
    (h : b*(q+1)*(r+1) = 2*(a*(q*r))+t) : 18*b ∣ (a+17*b)*(q*r)+(gap b+17*b) := by
  have bn : ¬3 ∣ b*(q+1)*(r+1) := by
    have := dvd_mul_of_dvd_left ha (q*r)
    omega
  have qe := residue_one hq ql oq
    (fun h => bn (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
  have re := residue_one hr (ql.trans qr.le) or' (fun h => bn (dvd_mul_of_dvd_right h _))
  obtain ⟨u,hu⟩ : ∃ u, q = 6*u+1 := ⟨q/6,by omega⟩
  obtain ⟨v,hv⟩ : ∃ v, r = 6*v+1 := ⟨r/6,by omega⟩
  have tt : t = 2*gap b := by
    have be : b*(q+1)*(r+1) = 6*(b*(6*u*v+2*u+2*v))+4*b := by rw [hu,hv]; ring
    have := dvd_mul_of_dvd_left ha (q*r)
    unfold gap
    split <;> omega
  rw [tt] at h
  have hm : 18*b ∣ (a+17*b)*(q*r)+(gap b+17*b) := by
    refine ⟨35*u*v+6*u+6*v+2,?_⟩
    rw [hu,hv] at h ⊢
    linarith only [h]
  exact hm

private def smallmod (M L : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_,_ => false
  | fuel+1,u,v,a,b =>
    decide (0 < b ∧ b + v*L < M) ||
      smallmod M L fuel v (u%v) b ((a+M-(u/v*b)%M)%M)

private def blocked (a b : ℕ) : Bool :=
  smallmod (18*b) (10^21/a) 25 (18*b) ((a+17*b)%(18*b)) 0 (gap b+17*b)

private lemma smallmod_sound {M L z : ℕ} (hm : 0 < M) (hz : z ≤ L) (k u v a b : ℕ)
    (hu : M ∣ u*z+a) (hv : M ∣ v*z+b) (hc : smallmod M L k u v a b = true) : False := by
  induction k generalizing u v a b with
  | zero => simp [smallmod] at hc
  | succ k ih =>
    rw [smallmod,Bool.or_eq_true,decide_eq_true_eq] at hc
    rcases hc with ⟨bp,lt⟩|h
    · have hl := Nat.le_of_dvd (Nat.add_pos_right _ bp) hv
      exact lt.not_ge (hl.trans (by rw [add_comm]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hz) _))
    refine ih _ _ _ _ hv ?_ h
    let w := (u/v*b)%M
    have wl : w ≤ a+M := (Nat.mod_lt _ hm).le.trans (by omega)
    have hw : M ∣ u%v*z+(a+M-w) := by
      apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hv (u/v))).mpr
      have h₁ := congrArg (fun t => t*z) (Nat.mod_add_div u v)
      have h₂ : w+M*(u/v*b/M) = u/v*b := Nat.mod_add_div _ _
      have h₃ := Nat.sub_add_cancel wl
      have h₄ : u%v*z+(a+M-w)+u/v*(v*z+b) = u*z+a + M*(1+u/v*b/M) := by
        linarith only [h₁,h₂,h₃]
      rw [h₄]
      exact dvd_add hu (dvd_mul_right _ _)
    rw [Nat.dvd_iff_mod_eq_zero] at hw ⊢
    rw [Nat.add_mod,Nat.mod_mod]
    rw [Nat.add_mod] at hw
    exact hw

private lemma blocked_sound {a b z : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : a*z < 10^21)
    (hd : 18*b ∣ (a+17*b)*z + (gap b+17*b)) (h : blocked a b = true) : False := by
  have hz : z ≤ 10^21/a := (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact hn.le)
  have hu : 18*b ∣ 18*b*z + 0 := by rw [add_zero]; exact dvd_mul_right _ _
  refine smallmod_sound (by positivity) hz _ _ _ _ _ hu ?_ h
  rw [Nat.dvd_iff_mod_eq_zero] at hd ⊢
  rw [Nat.add_mod,Nat.mul_mod,Nat.mod_mod]
  rw [Nat.add_mod,Nat.mul_mod] at hd
  exact hd

private def third (a b lo : ℕ) :=
  (sieve 1 1500).all fun q =>
    decide (q ≤ lo ∨ 10^21 ≤ a*q^3 ∨ b*(q+1)^3 ≤ 2*a*q^3) || blocked (a*q) (b*(q+1))

private def second (a b f lo : ℕ) :=
  (sieve f 625).all fun p =>
    decide (p ≤ lo ∨ 10^21 ≤ a*p^f*45^3 ∨ (f=1 ∧ 10^21 ≤ a*p^4)) ||
      third (a*p^f) (b*(∑ i ∈ range (f+1), p^i)) (if f=1 then p else 0)

private def screen (A B e f : ℕ) :=
  (sieve e (if e=1 then 370 else 1290)).all fun x =>
    decide (10^21 ≤ A*x^e*45^4) ||
      second (A*x^e) (B*(∑ i ∈ range (e+1), x^i)) f (if e=f then x else 0)

private def coeffs (A B : ℕ) :=
  146649375 ≤ A ∧ 0 < B ∧ 3 ∣ A ∧
    screen A B 1 1 = true ∧ screen A B 2 1 = true ∧
    screen A B 3 1 = true ∧ screen A B 2 2 = true

private lemma third_sound {a b lo q r s t : ℕ} (ha : 0 < a) (hb : 0 < b) (da : 3 ∣ a)
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (oq : Odd q) (or' : Odd r) (os : Odd s)
    (ql : 45 ≤ q) (qlo : lo < q) (qu : q ≤ 1500) (qr : q < r) (rs : r < s)
    (ht : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22) (hn : a*q*r*s < 10^21)
    (he : b*(q+1)*(r+1)*(s+1) = 2*(a*q*r*s)+t)
    (hc : third a b lo = true) : False := by
  have mq : q ∈ sieve 1 1500 := by
    refine sieve_mem hq oq ql (by decide) ?_ qu
    rw [pow_one,sigma_prime hq]
    intro h
    have := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h b) (r+1)) (s+1)
    have := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left da q) r) s
    omega
  have h := List.all_eq_true.mp hc q mq
  rw [Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with (ge|ge|ge)|ok
  · omega
  · have h₁ := Nat.mul_le_mul (Nat.mul_le_mul_left (a*q) qr.le) (qr.trans rs).le
    rw [show a*q^3 = a*q*q*q by ring] at ge
    omega
  · have h₁ : (r+1)*q ≤ (q+1)*r := by linarith only [qr]
    have h₂ : (s+1)*q ≤ (q+1)*s := by linarith only [qr,rs]
    have h₃ := Nat.mul_le_mul_left (b*(q+1)) (Nat.mul_le_mul h₁ h₂)
    have h₄ := Nat.mul_le_mul_right (r*s) ge
    have tp : 0 < t := by omega
    linarith only [h₃,h₄,congrArg (fun u => u*q^2) he,show 0 < t*q^2 by positivity]
  rw [mul_assoc (a*q)] at hn he
  exact blocked_sound (by positivity) (by positivity) hn
    (double_gap (dvd_mul_of_dvd_left da _) hr hs or' os (ql.trans qr.le) rs ht he) ok

private lemma sorted {A B x p q r s e f t : ℕ} (c : coeffs A B)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r) (os : Odd s)
    (xl : 45 ≤ x) (pl : 45 ≤ p) (ql : 45 ≤ q) (qr : q < r) (rs : r < s)
    (ee : 1 ≤ e) (ff : 1 ≤ f) (fe : f ≤ e) (ef : e+f ≤ 4)
    (xp : e=f → x < p) (pq : f=1 → p < q)
    (ht : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22)
    (hn : A*x^e*p^f*q*r*s < 10^21)
    (he : B*sigma 1 (x^e)*sigma 1 (p^f)*sigma 1 q*sigma 1 r*sigma 1 s =
      2*(A*x^e*p^f*q*r*s)+t) : False := by
  obtain ⟨al,bp,da,c₁,c₂,c₃,c₄⟩ := c
  have run : screen A B e f = true := by
    rcases (by omega : (e=1 ∧ f=1) ∨ (e=2 ∧ f=1) ∨ (e=3 ∧ f=1) ∨ (e=2 ∧ f=2)) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact c₁
    · exact c₂
    · exact c₃
    · exact c₄
  have bad : ¬3 ∣ B*sigma 1 (x^e)*sigma 1 (p^f)*sigma 1 q*sigma 1 r*sigma 1 s := by
    have := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left da (x^e)) (p^f)) q) r) s
    omega
  have bx : ¬3 ∣ sigma 1 (x^e) := fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _)
  have bp' : ¬3 ∣ sigma 1 (p^f) := fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _)
  have lx := xl.trans (Nat.le_self_pow (by omega : e ≠ 0) x)
  have lp := pl.trans (Nat.le_self_pow (by omega : f ≠ 0) p)
  have lr := ql.trans qr.le
  have ls := lr.trans rs.le
  have small : A*x^e*p^f*45^3 < 10^21 := by
    rw [show A*x^e*p^f*45^3 = A*x^e*p^f*45*45*45 by ring]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ ql) lr) ls) hn
  have small' : A*x^e*45^4 < 10^21 := by
    rw [show A*x^e*45^4 = A*x^e*45*45^3 by ring]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lp)) small
  have single : f=1 → A*x^e*p^4 < 10^21 := by
    intro h
    have hl := (pq h).le
    rw [h,pow_one] at hn
    rw [show A*x^e*p^4 = A*x^e*p*p*p*p by ring]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hl)
      (hl.trans qr.le)) (hl.trans (qr.trans rs).le)) hn
  have xu : x ≤ if e=1 then 370 else 1290 := by
    split
    · next h =>
      have h₁ := single (by omega)
      rw [h,pow_one] at h₁
      by_contra! ge
      exact (by decide : ¬146649375*371*371^4 < 10^21)
        (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul al (by omega))
          (Nat.pow_le_pow_left (by have := xp (by omega); omega) _)) h₁)
    · by_contra! ge
      have h₁ : 1291^2 ≤ x^e := (Nat.pow_le_pow_left (by omega : 1291 ≤ x) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
      exact (by decide : ¬146649375*1291^2*45^4 < 10^21)
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul al h₁)) small')
  have pu : p ≤ 625 := by
    by_contra! ge
    by_cases h : f=1
    · exact (by decide : ¬146649375*45*626^4 < 10^21)
        (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul al lx)
          (Nat.pow_le_pow_left (by omega) _)) (single h))
    · have l₁ : 45^2 ≤ x^e := (Nat.pow_le_pow_left xl _).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
      have l₂ : 626^2 ≤ p^f := (Nat.pow_le_pow_left (by omega : 626 ≤ p) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
      exact (by decide : ¬146649375*45^2*626^2*45^3 < 10^21)
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul al l₁) l₂)) small)
  have qu : q ≤ 1500 := by
    by_contra! ge
    exact (by decide : ¬146649375*45*45*1501*1501*1501 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul al lx) lp)
        (by omega)) (by omega)) (by omega)) hn)
  have mx := sieve_mem hx ox xl (by omega : 1 ≤ e ∧ e ≤ 3) bx xu
  have mp := sieve_mem hp op pl (by omega : 1 ≤ f ∧ f ≤ 3) bp' pu
  have first := List.all_eq_true.mp run x mx
  rw [Bool.or_eq_true,decide_eq_true_eq] at first
  have next' := List.all_eq_true.mp (first.resolve_left small'.not_ge) p mp
  rw [Bool.or_eq_true,decide_eq_true_eq] at next'
  rcases next' with (ge|ge|⟨h,ge⟩)|ok
  · split at ge <;> first | exact (xp (by assumption)).not_ge ge | omega
  · omega
  · exact (single h).not_ge ge
  rw [sigma_prime hq,sigma_prime hr,sigma_prime hs,
    sigma_one_apply_prime_pow hx,sigma_one_apply_prime_pow hp] at he
  have mx' : 0 < ∑ i ∈ range (e+1), x^i := by
    exact sum_pos (fun _ _ => pow_pos hx.pos _) (nonempty_range_iff.mpr (by omega))
  have mp' : 0 < ∑ i ∈ range (f+1), p^i := by
    exact sum_pos (fun _ _ => pow_pos hp.pos _) (nonempty_range_iff.mpr (by omega))
  exact third_sound (Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos hx.pos _)) (pow_pos hp.pos _))
    (Nat.mul_pos (Nat.mul_pos bp mx') mp')
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left da _) _) hq hr hs oq or' os ql
    (by split; exact pq (by assumption); omega) qu qr rs ht hn he ok

private lemma arbitrary_order {A B x p q r s f i j k l t : ℕ} (c : coeffs A B)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r) (os : Odd s)
    (xl : 45 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r) (rs : r < s)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (ht : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22)
    (hn : A*x^f*p^i*q^j*r^k*s^l < 10^21)
    (he : B*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)*sigma 1 (s^l) =
      2*(A*x^f*p^i*q^j*r^k*s^l)+t) : False := by
  have deg : f+i+j+k+l ≤ 7 := by
    by_contra! ge
    have bound : 45^8 ≤ x^f*p^i*q^j*r^k*s^l := by
      apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 45) ge)
      simp only [pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.pow_le_pow_left xl _) (Nat.pow_le_pow_left (by omega) _))
        (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _))
        (Nat.pow_le_pow_left (by omega) _)
    have h' := Nat.mul_le_mul c.1 bound
    rw [← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc] at h'
    exact (by decide : ¬146649375*45^8 < 10^21) (lt_of_le_of_lt h' hn)
  have plow : 45 ≤ p := by omega
  have qlow : 45 ≤ q := by omega
  have rlow : 45 ≤ r := by omega
  have slow : 45 ≤ s := by omega
  have ltxq : x < q := by omega
  have ltxr : x < r := by omega
  have ltxs : x < s := by omega
  have ltpr : p < r := by omega
  have ltps : p < s := by omega
  have ltqs : q < s := by omega
  rcases (by omega : f=1 ∨ f=2 ∨ f=3) with rfl|rfl|rfl
  · rcases (by omega : i=1 ∨ i=2 ∨ i=3) with rfl|rfl|rfl
    · rcases (by omega : j=1 ∨ j=2 ∨ j=3) with rfl|rfl|rfl
      · rcases (by omega : k=1 ∨ k=2 ∨ k=3) with rfl|rfl|rfl
        · rcases (by omega : l=1 ∨ l=2 ∨ l=3) with rfl|rfl|rfl
          · refine sorted (e := 1) (f := 1) c hx hp hq hr hs ox op oq or' os
              xl plow qlow qr rs (by decide) (by decide) (by decide) (by decide)
              (fun _ => xp) (fun _ => pq) ht ?_ ?_
            · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
            · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
          · refine sorted (e := 2) (f := 1) c hs hx hp hq hr os ox op oq or'
              slow xl plow pq qr (by decide) (by decide) (by decide) (by decide)
              (by intro h; contradiction) (fun _ => xp) ht ?_ ?_
            · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
            · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
          · refine sorted (e := 3) (f := 1) c hs hx hp hq hr os ox op oq or'
              slow xl plow pq qr (by decide) (by decide) (by decide) (by decide)
              (by intro h; contradiction) (fun _ => xp) ht ?_ ?_
            · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
            · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
        · rcases (by omega : l=1 ∨ l=2) with rfl|rfl
          · refine sorted (e := 2) (f := 1) c hr hx hp hq hs or' ox op oq os
              rlow xl plow pq ltqs (by decide) (by decide) (by decide) (by decide)
              (by intro h; contradiction) (fun _ => xp) ht ?_ ?_
            · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
            · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
          · refine sorted (e := 2) (f := 2) c hr hs hx hp hq or' os ox op oq
              rlow slow xl xp pq (by decide) (by decide) (by decide) (by decide)
              (fun _ => rs) (by intro h; contradiction) ht ?_ ?_
            · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
            · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
        · have hl₁ : l=1 := by omega
          subst l
          refine sorted (e := 3) (f := 1) c hr hx hp hq hs or' ox op oq os
            rlow xl plow pq ltqs (by decide) (by decide) (by decide) (by decide)
            (by intro h; contradiction) (fun _ => xp) ht ?_ ?_
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
      · rcases (by omega : k=1 ∨ k=2) with rfl|rfl
        · rcases (by omega : l=1 ∨ l=2) with rfl|rfl
          · refine sorted (e := 2) (f := 1) c hq hx hp hr hs oq ox op or' os
              qlow xl plow ltpr rs (by decide) (by decide) (by decide) (by decide)
              (by intro h; contradiction) (fun _ => xp) ht ?_ ?_
            · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
            · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
          · refine sorted (e := 2) (f := 2) c hq hs hx hp hr oq os ox op or'
              qlow slow xl xp ltpr (by decide) (by decide) (by decide) (by decide)
              (fun _ => ltqs) (by intro h; contradiction) ht ?_ ?_
            · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
            · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
        · have hl₁ : l=1 := by omega
          subst l
          refine sorted (e := 2) (f := 2) c hq hr hx hp hs oq or' ox op os
            qlow rlow xl xp ltps (by decide) (by decide) (by decide) (by decide)
            (fun _ => qr) (by intro h; contradiction) ht ?_ ?_
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
      · have hk₁ : k=1 := by omega
        subst k
        have hl₁ : l=1 := by omega
        subst l
        refine sorted (e := 3) (f := 1) c hq hx hp hr hs oq ox op or' os
          qlow xl plow ltpr rs (by decide) (by decide) (by decide) (by decide)
          (by intro h; contradiction) (fun _ => xp) ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
    · rcases (by omega : j=1 ∨ j=2) with rfl|rfl
      · rcases (by omega : k=1 ∨ k=2) with rfl|rfl
        · rcases (by omega : l=1 ∨ l=2) with rfl|rfl
          · refine sorted (e := 2) (f := 1) c hp hx hq hr hs op ox oq or' os
              plow xl qlow qr rs (by decide) (by decide) (by decide) (by decide)
              (by intro h; contradiction) (fun _ => ltxq) ht ?_ ?_
            · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
            · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
          · refine sorted (e := 2) (f := 2) c hp hs hx hq hr op os ox oq or'
              plow slow xl ltxq qr (by decide) (by decide) (by decide) (by decide)
              (fun _ => ltps) (by intro h; contradiction) ht ?_ ?_
            · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
            · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
        · have hl₁ : l=1 := by omega
          subst l
          refine sorted (e := 2) (f := 2) c hp hr hx hq hs op or' ox oq os
            plow rlow xl ltxq ltqs (by decide) (by decide) (by decide) (by decide)
            (fun _ => ltpr) (by intro h; contradiction) ht ?_ ?_
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
      · have hk₁ : k=1 := by omega
        subst k
        have hl₁ : l=1 := by omega
        subst l
        refine sorted (e := 2) (f := 2) c hp hq hx hr hs op oq ox or' os
          plow qlow xl ltxr rs (by decide) (by decide) (by decide) (by decide)
          (fun _ => pq) (by intro h; contradiction) ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
    · have hj₁ : j=1 := by omega
      subst j
      have hk₁ : k=1 := by omega
      subst k
      have hl₁ : l=1 := by omega
      subst l
      refine sorted (e := 3) (f := 1) c hp hx hq hr hs op ox oq or' os
        plow xl qlow qr rs (by decide) (by decide) (by decide) (by decide)
        (by intro h; contradiction) (fun _ => ltxq) ht ?_ ?_
      · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
      · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
  · rcases (by omega : i=1 ∨ i=2) with rfl|rfl
    · rcases (by omega : j=1 ∨ j=2) with rfl|rfl
      · rcases (by omega : k=1 ∨ k=2) with rfl|rfl
        · rcases (by omega : l=1 ∨ l=2) with rfl|rfl
          · refine sorted (e := 2) (f := 1) c hx hp hq hr hs ox op oq or' os
              xl plow qlow qr rs (by decide) (by decide) (by decide) (by decide)
              (by intro h; contradiction) (fun _ => pq) ht ?_ ?_
            · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
            · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
          · refine sorted (e := 2) (f := 2) c hx hs hp hq hr ox os op oq or'
              xl slow plow pq qr (by decide) (by decide) (by decide) (by decide)
              (fun _ => ltxs) (by intro h; contradiction) ht ?_ ?_
            · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
            · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
        · have hl₁ : l=1 := by omega
          subst l
          refine sorted (e := 2) (f := 2) c hx hr hp hq hs ox or' op oq os
            xl rlow plow pq ltqs (by decide) (by decide) (by decide) (by decide)
            (fun _ => ltxr) (by intro h; contradiction) ht ?_ ?_
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
      · have hk₁ : k=1 := by omega
        subst k
        have hl₁ : l=1 := by omega
        subst l
        refine sorted (e := 2) (f := 2) c hx hq hp hr hs ox oq op or' os
          xl qlow plow ltpr rs (by decide) (by decide) (by decide) (by decide)
          (fun _ => ltxq) (by intro h; contradiction) ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
    · have hj₁ : j=1 := by omega
      subst j
      have hk₁ : k=1 := by omega
      subst k
      have hl₁ : l=1 := by omega
      subst l
      refine sorted (e := 2) (f := 2) c hx hp hq hr hs ox op oq or' os
        xl plow qlow qr rs (by decide) (by decide) (by decide) (by decide)
        (fun _ => xp) (by intro h; contradiction) ht ?_ ?_
      · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
      · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
  · have hi₁ : i=1 := by omega
    subst i
    have hj₁ : j=1 := by omega
    subst j
    have hk₁ : k=1 := by omega
    subst k
    have hl₁ : l=1 := by omega
    subst l
    refine sorted (e := 3) (f := 1) c hx hp hq hr hs ox op oq or' os
      xl plow qlow qr rs (by decide) (by decide) (by decide) (by decide)
      (by intro h; contradiction) (fun _ => pq) ht ?_ ?_
    · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
    · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he

private def Limited (m cap hi : ℕ) : Prop :=
  ∀ t : ℕ, 23 ≤ t → t ≤ hi →
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m ∧ d ≤ cap) ∧ ∑ d ∈ s, d = t

private def seed (i : Fin 104) : List ℕ :=
  [[], [1], [], [3], [1,3], [5], [1,5], [], [3,5], [1,3,5], [1,9], [], [3,9], [1,3,9], [5,9], [1,5,9],
    [1,15], [3,5,9], [1,3,5,9], [1,3,15], [5,15], [1,5,15], [], [3,5,15], [1,3,5,15], [1,9,15], [1,25],
    [3,9,15], [1,3,9,15], [5,9,15], [1,5,9,15], [1,5,25], [3,5,9,15], [1,3,5,9,15], [1,3,5,25],
    [1,9,25], [5,31], [3,9,25], [1,3,9,25], [5,9,25], [1,5,9,25], [1,15,25], [3,5,9,25], [1,3,5,9,25],
    [1,3,15,25], [5,15,25], [1,5,15,25], [1,3,5,9,29], [3,5,15,25], [1,3,5,15,25], [1,9,15,25],
    [5,15,31], [3,9,15,25], [1,3,9,15,25], [5,9,15,25], [1,5,9,15,25], [3,9,15,29], [3,5,9,15,25],
    [1,3,5,9,15,25], [1,5,9,15,29], [1,5,25,29], [3,5,9,15,29], [1,3,5,9,15,29], [1,3,5,25,29],
    [1,9,25,29], [1,3,5,25,31], [3,9,25,29], [1,3,9,25,29], [5,9,25,29], [1,5,9,25,29], [1,15,25,29],
    [3,5,9,25,29], [1,3,5,9,25,29], [1,3,15,25,29], [5,15,25,29], [1,5,15,25,29], [5,15,25,31],
    [3,5,15,25,29], [1,3,5,15,25,29], [1,9,15,25,29], [1,3,5,15,25,31], [3,9,15,25,29],
    [1,3,9,15,25,29], [5,9,15,25,29], [1,5,9,15,25,29], [5,9,15,25,31], [3,5,9,15,25,29],
    [1,3,5,9,15,25,29], [3,5,9,15,25,31], [1,3,5,9,15,25,31], [1,5,9,15,29,31], [1,5,25,29,31],
    [3,5,9,15,29,31], [1,3,5,9,15,29,31], [1,3,5,25,29,31], [1,9,25,29,31], [5,15,31,45],
    [3,9,25,29,31], [1,3,9,25,29,31], [5,9,25,29,31], [1,5,9,25,29,31], [1,15,25,29,31],
    [3,5,9,25,29,31], [1,3,5,9,25,29,31]][i.val]!

private lemma seed_cover (t : ℕ) (ht : t ≤ 103) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22) :
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 202275 ∧ d ≤ 45) ∧ ∑ d ∈ s, d = t := by
  have check : ∀ i : Fin 104, (i.val ≠ 2 ∧ i.val ≠ 7 ∧ i.val ≠ 11 ∧ i.val ≠ 22) →
      (seed i).Nodup ∧ (∀ d ∈ seed i, d ∣ 202275 ∧ d ≤ 45) ∧ (seed i).sum = i.val := by
    decide +kernel
  let i : Fin 104 := ⟨t, by omega⟩
  obtain ⟨hn, hd, hs⟩ := check i hg
  refine ⟨(seed i).toFinset, fun d h => hd d (List.mem_toFinset.mp h), ?_⟩
  change (seed i).toFinset.sum id = t
  rw [List.sum_toFinset id hn, List.map_id, hs]

private lemma extend {m cap hi : ℕ} (h : Limited m cap hi) (a : ℕ)
    (ha : a ∣ m ∧ cap < a ∧ a + 22 ≤ hi) : Limited m a (hi + a) := by
  intro t hlo hhi
  by_cases ht : t ≤ hi
  · obtain ⟨s, hd, hs⟩ := h t hlo ht
    exact ⟨s, fun d hds => ⟨(hd d hds).1, (hd d hds).2.trans ha.2.1.le⟩, hs⟩
  obtain ⟨s, hd, hs⟩ := h (t - a) (by omega) (by omega)
  have hnot : a ∉ s := fun hm => ha.2.1.not_ge (hd a hm).2
  refine ⟨insert a s, ?_, ?_⟩
  · intro d hds
    rcases mem_insert.mp hds with rfl | hm
    · exact ⟨ha.1, le_rfl⟩
    · exact ⟨(hd d hm).1, (hd d hm).2.trans ha.2.1.le⟩
  · rw [sum_insert hnot, hs]
    omega

private def Represents (m t : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m) ∧ ∑ d ∈ s, d = t

private def Covers (m hi : ℕ) : Prop :=
  ∀ t : ℕ, 23 ≤ t → t ≤ hi → Represents m t

private lemma base_cover : Covers 202275 67425 := by
  have h : Limited 202275 45 103 := fun t hl hu => seed_cover t hu (by omega)
  have h := extend h 75 (by decide)
  have h := extend h 87 (by decide)
  have h := extend h 93 (by decide)
  have h := extend h 145 (by decide)
  have h := extend h 155 (by decide)
  have h := extend h 225 (by decide)
  have h := extend h 261 (by decide)
  have h := extend h 279 (by decide)
  have h := extend h 435 (by decide)
  have h := extend h 465 (by decide)
  have h := extend h 725 (by decide)
  have h := extend h 775 (by decide)
  have h := extend h 899 (by decide)
  have h := extend h 1305 (by decide)
  have h := extend h 1395 (by decide)
  have h := extend h 2175 (by decide)
  have h := extend h 2325 (by decide)
  have h := extend h 2697 (by decide)
  have h := extend h 4495 (by decide)
  have h := extend h 6525 (by decide)
  have h := extend h 6975 (by decide)
  have h := extend h 8091 (by decide)
  have h := extend h 13485 (by decide)
  have h := extend h 22475 (by decide)
  intro t hl hu
  obtain ⟨s, hd, hs⟩ := h t hl (le_trans hu (by decide))
  exact ⟨s, fun d hds => (hd d hds).1, hs⟩

private lemma Represents.lift {m n t : ℕ} (ht : Represents m t) (hd : m ∣ n) :
    Represents n t := by
  obtain ⟨s, hs, he⟩ := ht
  exact ⟨s, fun d hds => (hs d hds).trans hd, he⟩

private lemma small {m t : ℕ} (hm : 202275 ∣ m) (ht : t ≤ 103) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22) :
    Represents m t := by
  obtain ⟨s, hd, hs⟩ := seed_cover t ht hg
  exact ⟨s, fun d hds => (hd d hds).1.trans hm, hs⟩

private lemma combine {m v p x y : ℕ} (hp : 0 < p) (hv : v ∣ m) (hvp : ¬p ∣ v)
    (hx : Represents v x) (hy : Represents m y) : Represents (m*p) (x+p*y) := by
  obtain ⟨s, hd, hs⟩ := hx
  obtain ⟨u, hu, ht⟩ := hy
  have hdisj : Disjoint s (u.image (· * p)) := by
    refine disjoint_left.mpr fun d hds hdu => ?_
    obtain ⟨a, _, rfl⟩ := mem_image.mp hdu
    exact hvp (dvd_trans (dvd_mul_left _ _) (hd _ hds))
  refine ⟨s ∪ u.image (· * p), ?_, ?_⟩
  · intro d hds
    rcases mem_union.mp hds with hm | hm
    · exact dvd_mul_of_dvd_left ((hd d hm).trans hv) _
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hm
    exact Nat.mul_dvd_mul_right (hu a ha) p
  · rw [sum_union hdisj, sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right hp hab),
      ← sum_mul, ht, hs, mul_comm y]

private def Digits (p m : ℕ) : Prop :=
  ∀ t : ℕ, ∃ d, d ≤ 65 ∧ d % p = t % p ∧ Represents m d

private lemma digits5 : Digits 5 9 := by
  let f : Fin 5 → List ℕ := fun i =>
    [[], [1], [3,9], [3], [1,3]][i.val]!
  have h : ∀ i : Fin 5, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 9) ∧
      (f i).sum ≤ 65 ∧ (f i).sum % 5 = i.val := by decide +kernel
  intro t
  let i : Fin 5 := ⟨t % 5, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits29 : Digits 29 225 := by
  let f : Fin 29 → List ℕ := fun i =>
    [[], [1], [1,5,25], [3], [1,3], [5], [1,5], [5,15,45], [3,5], [1,3,5], [1,9], [1,5,9,25], [3,9],
    [1,3,9], [5,9], [1,5,9], [1,15], [3,5,9], [1,3,5,9], [1,3,15], [5,15], [1,5,15], [1,5,45],
    [3,5,15], [1,3,5,15], [1,9,15], [1,25], [3,9,15], [1,3,9,15]][i.val]!
  have h : ∀ i : Fin 29, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 225) ∧
      (f i).sum ≤ 65 ∧ (f i).sum % 29 = i.val := by decide +kernel
  intro t
  let i : Fin 29 := ⟨t % 29, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits31 : Digits 31 225 := by
  let f : Fin 31 → List ℕ := fun i =>
    [[], [1], [1,3,5,9,15], [3], [1,3], [5], [1,5], [1,3,9,25], [3,5], [1,3,5], [1,9], [3,5,9,25], [3,9],
    [1,3,9], [5,9], [1,5,9], [1,15], [3,5,9], [1,3,5,9], [1,3,15], [5,15], [1,5,15], [1,3,9,15,25],
    [3,5,15], [1,3,5,15], [1,9,15], [1,25], [3,9,15], [1,3,9,15], [5,9,15], [1,5,9,15]][i.val]!
  have h : ∀ i : Fin 31, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 225) ∧
      (f i).sum ≤ 65 ∧ (f i).sum % 31 = i.val := by decide +kernel
  intro t
  let i : Fin 31 := ⟨t % 31, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma scale_initial {m hi p v : ℕ} (h : Covers m hi) (hp : 0 < p)
    (hd : Digits p v) (hv : v ∣ m) (hvp : ¬ p ∣ v) (hl : 23*p + 65 ≤ hi) (e : ℕ) :
    Covers (m * p^e) (hi * p^e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro t lo hu
    by_cases sm : t ≤ hi
    · exact (h t lo sm).lift (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    obtain ⟨d,dl,de,ds⟩ := hd t
    obtain ⟨u,he⟩ := (Nat.modEq_iff_dvd' (by omega : d ≤ t)).mp de
    have ht : d + p*u = t := by omega
    have low : 23 ≤ u := Nat.le_of_mul_le_mul_left (by rw [mul_comm p 23]; omega) hp
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    rw [← ht]
    exact combine hp (dvd_mul_of_dvd_left hv _) hvp ds (ih u low high)

private lemma scale {m hi p : ℕ} (h : Covers m hi) (hm : 202275 ∣ m)
    (hp : 0 < p) (hm' : ¬ p ∣ m) (hl : 2*p + 23 ≤ hi) (e : ℕ) :
    Covers (m * p^e) (hi * p^e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro t lo hu
    by_cases sm : t ≤ hi
    · exact (h t lo sm).lift (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    let u := (t-23)/p
    let d := (t-23)%p + 23
    have hd : d < p+23 := Nat.add_lt_add_right (Nat.mod_lt _ hp) _
    have ld : 23 ≤ d := by unfold d; omega
    have ht : d + p*u = t := by
      unfold d u
      have := Nat.mod_add_div (t-23) p
      omega
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    have step {w : ℕ} (hw : w ≤ u) (hg : w ≠ 2 ∧ w ≠ 7 ∧ w ≠ 11 ∧ w ≠ 22) :
        Represents (m*p^e) w := by
      by_cases low : 23 ≤ w
      · exact ih w low (hw.trans high)
      exact small (dvd_mul_of_dvd_left hm _) (by omega) hg
    by_cases hg : u ≠ 2 ∧ u ≠ 7 ∧ u ≠ 11 ∧ u ≠ 22
    · rw [← ht]
      exact combine hp (dvd_mul_right _ _) hm' (h d ld (by omega)) (step le_rfl hg)
    · have he : d+p+p*(u-1) = t := by
        rw [Nat.mul_sub, mul_one]
        have : p ≤ p*u := Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [← he]
      exact combine hp (dvd_mul_right _ _) hm' (h (d+p) (by omega) (by omega))
        (step (Nat.sub_le _ _) (by omega))

private def Good (m : ℕ) := 202275 ∣ m ∧ ∃ hi, Covers m hi ∧ 3 * hi = m

private lemma Good.mul {m p : ℕ} (h : Good m) (hp : p.Prime) (cp : p.Coprime m)
    (hl : 3*(2*p + 23) ≤ m) (e : ℕ) : Good (m*p^e) := by
  obtain ⟨hm,hi,h,he⟩ := h
  refine ⟨dvd_mul_of_dvd_left hm _, hi*p^e,
    scale h hm hp.pos (hp.coprime_iff_not_dvd.mp cp) (by omega) e, ?_⟩
  rw [← mul_assoc, he]

private def core (b c d : ℕ) := 9*5^b*29^c*31^d

private lemma cp31 (b c : ℕ) : Nat.Coprime 31 (9*5^b*29^c) :=
  (((by decide : Nat.Coprime 31 9).mul_right
    ((by decide : Nat.Coprime 31 5).pow_right b)).mul_right
    ((by decide : Nat.Coprime 31 29).pow_right c))

private lemma prefix_good {b c d : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    Good (core b c d) := by
  have h₁ := scale_initial base_cover (by decide : 0 < 5) digits5 (by decide) (by decide)
    (by decide) (b-2)
  have h₂ := scale_initial h₁ (by decide : 0 < 29) digits29
    (dvd_mul_of_dvd_left (by decide) _) (by decide)
    (le_trans (by decide : 23*29+65 ≤ 67425) (Nat.le_mul_of_pos_right _ (by positivity))) (c-1)
  have h₃ := scale_initial h₂ (by decide : 0 < 31) digits31
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) (by decide)
    (le_trans (by decide : 23*31+65 ≤ 67425)
      ((Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_mul_of_pos_right _ (by positivity)))) (d-1)
  have hm : 202275 * 5^(b-2) * 29^(c-1) * 31^(d-1) = core b c d := by
    have h₅ : 5^b = 5^2*5^(b-2) := by rw [← pow_add, Nat.add_sub_of_le hb]
    have h₂₉ : 29^c = 29^1*29^(c-1) := by rw [← pow_add, Nat.add_sub_of_le hc]
    have h₃₁ : 31^d = 31^1*31^(d-1) := by rw [← pow_add, Nat.add_sub_of_le hd]
    rw [core,h₅,h₂₉,h₃₁]; ring
  rw [hm] at h₃
  have div : 202275 ∣ core b c d := by
    rw [← hm]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  exact ⟨div,_,h₃,by rw [← hm]; ring⟩

private lemma prefix_coprime {p : ℕ} (hp : p.Prime) (hl : 31 < p) (b c d : ℕ) :
    p.Coprime (core b c d) := by
  apply hp.coprime_iff_not_dvd.mpr
  unfold core
  simp only [hp.dvd_mul]
  rintro (((h|h)|h)|h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)

private lemma sigma_core (b c d : ℕ) : sigma 1 (core b c d) =
    13*sigma 1 (5^b)*sigma 1 (29^c)*sigma 1 (31^d) := by
  have cp : (9*5^b).Coprime (29^c) := ((by decide : Nat.Coprime 9 29).mul_left
    ((by decide : Nat.Coprime 5 29).pow_left b)).pow_right c
  have sq : sigma 1 9 = 13 :=
    (sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 3)).trans (by decide)
  unfold core
  rw [isMultiplicative_sigma.map_mul_of_coprime ((cp31 b c).symm.pow_right d),
    isMultiplicative_sigma.map_mul_of_coprime cp,
    isMultiplicative_sigma.map_mul_of_coprime ((by decide : Nat.Coprime 9 5).pow_right b),sq]

private lemma represented_excess {n t : ℕ} (hn : n.Weird) (h : sigma 1 n = 2 * n + t)
    {s : Finset ℕ} (hd : s ⊆ n.properDivisors) (hs : ∑ d ∈ s, d = t) : False := by
  apply hn.2
  refine ⟨hn.1.pos, n.properDivisors \ s, sdiff_subset, ?_⟩
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  have := sum_sdiff (f := fun d => d) hd
  omega

private lemma upper_one {p : ℕ} (hp : p.Prime) (u : ℕ) (pl : u + 1 ≤ p) (e : ℕ) :
    u * sigma 1 (p ^ e) ≤ (u+1) * p ^ e := by
  have bound : sigma 1 (p ^ e) * (p - 1) ≤ p ^ e * p := by
    rw [sigma_one_apply_prime_pow hp, geom_sum_mul_of_one_le hp.one_le, pow_succ]
    exact Nat.sub_le _ _
  apply Nat.le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt hp.one_lt)
  have coeff : u * p ≤ (u+1) * (p - 1) := by
    have : p - 1 + 1 = p := by omega
    nlinarith [congrArg (fun x => u*x) this]
  calc
    _ = u * (sigma 1 (p ^ e) * (p - 1)) := by ring
    _ ≤ u * (p ^ e * p) := Nat.mul_le_mul_left _ bound
    _ = u * p * p ^ e := by ring
    _ ≤ (u+1) * (p - 1) * p ^ e := Nat.mul_le_mul_right _ coeff
    _ = _ := by ring

private lemma deficient_bound {n x : ℕ} (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (hx : x ∣ n) (lt : x < n) : sigma 1 x < 2*x := by
  have hs : ∑ i ∈ x.properDivisors, i < x := hd x (Nat.mem_properDivisors.mpr ⟨hx,lt⟩)
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma cert146649375 : coeffs 146649375 282984416 := by unfold coeffs; decide +kernel

private lemma cert140930049375 : coeffs 140930049375 272231008192 := by unfold coeffs; decide +kernel

private lemma cert4368831530625 : coeffs 4368831530625 8439170097215 := by unfold coeffs; decide +kernel

private lemma cert3666234375 : coeffs 3666234375 7076784416 := by unfold coeffs; decide +kernel

private lemma cert3523251234375 : coeffs 3523251234375 6807866608192 := by unfold coeffs; decide +kernel

private lemma cert91655859375 : coeffs 91655859375 176921784416 := by unfold coeffs; decide +kernel

private lemma cert2291396484375 : coeffs 2291396484375 4423046784416 := by unfold coeffs; decide +kernel

private lemma lower {b c d u v w : ℕ} (hb : u ≤ b) (hc : v ≤ c) (hd : w ≤ d) :
    9*5^u*29^v*31^w ≤ core b c d :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9
    (Nat.pow_le_pow_right (by decide : 0 < 5) hb)) (Nat.pow_le_pow_right (by decide) hc))
    (Nat.pow_le_pow_right (by decide) hd)

private lemma classify {b d : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d)
    (hn : core b 2 d * 45^5 < 10^21) (h : ¬3 ∣ sigma 1 (core b 2 d))
    (h₃₁ : ¬31 ∣ sigma 1 (core b 2 d)) : coeffs (core b 2 d) (sigma 1 (core b 2 d)) := by
  rw [sigma_core] at h h₃₁ ⊢
  have b2 : b ≠ 2 := by
    intro h'
    have hp : 31 ∣ sigma 1 (5^b) := by
      rw [h',sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
      decide
    exact h₃₁ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp _) _) _)
  have h₅ (a : ℕ) (e : b=a) (d : 3 ∣ sigma 1 (5^a)) : False := by
    subst a
    exact h (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _) _)
  have d2 : d ≠ 2 := by
    intro h'
    have hp : 3 ∣ sigma 1 (31^d) := by
      rw [h',sigma_one_apply_prime_pow (by decide : Nat.Prime 31)]
      decide
    exact h (dvd_mul_of_dvd_right hp _)
  have b3 : b ≠ 3 := fun h' => h₅ 3 h'
    (by rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]; decide)
  have b5 : b ≠ 5 := fun h' => h₅ 5 h'
    (by rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]; decide)
  have b7 : b ≠ 7 := fun h' => h₅ 7 h'
    (by rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]; decide)
  have b9 : b ≠ 9 := fun h' => h₅ 9 h'
    (by rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]; decide)
  have bl : 4 ≤ b := by omega
  have bu : b < 11 := by
    by_contra! ge
    exact (by decide : ¬9*5^11*29^2*31^1*45^5 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower ge (by decide : 2 ≤ 2) hd)) hn)
  have du : d < 5 := by
    by_contra! ge
    exact (by decide : ¬9*5^4*29^2*31^5*45^5 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower bl (by decide : 2 ≤ 2) ge)) hn)
  rcases (by omega : b=4 ∨ b=6 ∨ b=8 ∨ b=10) with rfl|rfl|rfl|rfl <;>
    rcases (by omega : d=1 ∨ d=3 ∨ d=4) with rfl|rfl|rfl <;>
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 29),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 31)]
  · exact cert146649375
  · exact cert140930049375
  · exact cert4368831530625
  · exact cert3666234375
  · exact cert3523251234375
  · exfalso; exact (by decide : ¬core 6 2 4*45^5 < 10^21) hn
  · exact cert91655859375
  · exfalso; exact (by decide : ¬core 8 2 3*45^5 < 10^21) hn
  · exfalso; exact (by decide : ¬core 8 2 4*45^5 < 10^21) hn
  · exact cert2291396484375
  · exfalso; exact (by decide : ¬core 10 2 3*45^5 < 10^21) hn
  · exfalso; exact (by decide : ¬core 10 2 4*45^5 < 10^21) hn

private lemma exclude {b d x p q r s f i j k l : ℕ}
    (hb : 2 ≤ b) (hd : 1 ≤ d)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r) (os : Odd s)
    (xl : 45 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r) (rs : r < s)
    (hn : core b 2 d * x^f * p^i * q^j * r^k * s^l < 10^21)
    (hw : (core b 2 d * x^f * p^i * q^j * r^k * s^l).Weird)
    (hdef : ∀ u ∈ (core b 2 d * x^f * p^i * q^j * r^k * s^l).properDivisors, u.Deficient) : False := by
  have cx := prefix_coprime hx (by omega) b 2 d
  have cp := (prefix_coprime hp (by omega) b 2 d).mul_right
    (((Nat.coprime_primes hp hx).mpr xp.ne').pow_right f)
  have cq := ((prefix_coprime hq (by omega) b 2 d).mul_right
    (((Nat.coprime_primes hq hx).mpr (xp.trans pq).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := (((prefix_coprime hr (by omega) b 2 d).mul_right
    (((Nat.coprime_primes hr hx).mpr (xp.trans (pq.trans qr)).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').pow_right i)).mul_right
    (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  have cs := ((((prefix_coprime hs (by omega) b 2 d).mul_right
    (((Nat.coprime_primes hs hx).mpr (by omega)).pow_right f)).mul_right
    (((Nat.coprime_primes hs hp).mpr (by omega)).pow_right i)).mul_right
    (((Nat.coprime_primes hs hq).mpr (by omega)).pow_right j)).mul_right
    (((Nat.coprime_primes hs hr).mpr rs.ne').pow_right k)
  let m := core b 2 d * x^f * p^i * q^j * r^k
  have lx := xl.trans (Nat.le_self_pow hf.ne' x)
  have lp := (xl.trans xp.le).trans (Nat.le_self_pow hi.ne' p)
  have lq := ((xl.trans xp.le).trans pq.le).trans (Nat.le_self_pow hj.ne' q)
  have lr := (((xl.trans xp.le).trans pq.le).trans qr.le).trans (Nat.le_self_pow hk.ne' r)
  have ls := (show 45 ≤ s by omega).trans (Nat.le_self_pow hl.ne' s)
  have lm : 5865975 ≤ core b 2 d := lower hb (by decide : 2 ≤ 2) hd
  have mx := Nat.mul_le_mul lm lx
  have mp := Nat.mul_le_mul mx lp
  have mq := Nat.mul_le_mul mp lq
  have mr := Nat.mul_le_mul mq lr
  have qu : q < 40000 := by
    by_contra! ge
    have qq := ge.trans (Nat.le_self_pow hj.ne' q)
    have rr := (ge.trans qr.le).trans (Nat.le_self_pow hk.ne' r)
    have ss := (ge.trans (qr.trans rs).le).trans (Nat.le_self_pow hl.ne' s)
    exact (by decide : ¬5865975*45*45*40000*40000*40000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul mp qq) rr) ss) hn)
  have ru : r < 1000000 := by
    by_contra! ge
    have rr := ge.trans (Nat.le_self_pow hk.ne' r)
    have ss := (ge.trans rs.le).trans (Nat.le_self_pow hl.ne' s)
    exact (by decide : ¬5865975*45*45*45*1000000*1000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul mq rr) ss) hn)
  have su : s < 1000000000 := by
    by_contra! ge
    exact (by decide : ¬5865975*45*45*45*45*1000000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul mr (ge.trans (Nat.le_self_pow hl.ne' _))) hn)
  have gx := (prefix_good hb (by decide : 1 ≤ 2) hd).mul hx cx (by omega) f
  have gp := gx.mul hp cp (by omega) i
  have gq := gp.mul hq cq (by omega) j
  have gr := gq.mul hr cr (by omega) k
  have gs : Good (m*s^l) := gr.mul hs cs (by omega) l
  have ab : m*s^l < ∑ u ∈ (m*s^l).properDivisors, u := hw.1
  obtain ⟨t, ht, he⟩ : ∃ t, 0 < t ∧ sigma 1 (m*s^l) = 2*(m*s^l)+t := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    exact ⟨(∑ u ∈ (m*s^l).properDivisors, u) - m*s^l, by omega, by omega⟩
  have eq := he
  rw [isMultiplicative_sigma.map_mul_of_coprime (cs.symm.pow_right l)] at eq
  have mp' : 0 < m := lt_of_lt_of_le (by decide) mr
  have ms := deficient_bound hdef (dvd_mul_right m (s^l))
    (lt_mul_of_one_lt_right mp' (hs.one_lt.trans_le (Nat.le_self_pow hl.ne' s)))
  have hu : 3*t ≤ m*s^l := by
    have upper := Nat.mul_le_mul ms.le (upper_one hs 44 (by omega) l)
    change sigma 1 m * (44 * sigma 1 (s^l)) ≤ 2 * m * (45 * s^l) at upper
    change sigma 1 m * sigma 1 (s^l) = 2*(m*s^l)+t at eq
    linarith only [eq,upper,Nat.zero_le (m*s^l)]
  have gaps : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22 := by
    by_contra! exc
    have hrep : Represents (m*s^l) t := by
      by_cases ge : 23 ≤ t
      · obtain ⟨_,hi',cover,hhi⟩ := gs
        exact cover t ge (by omega)
      exact small gs.1 (by omega) exc
    obtain ⟨z,dz,st⟩ := hrep
    apply represented_excess hw he _ st
    intro u h
    have ul : u ≤ t := by
      rw [← st]
      exact single_le_sum (f := fun z => z) (fun _ _ => Nat.zero_le _) h
    exact Nat.mem_properDivisors.mpr ⟨dz u h, lt_of_le_of_lt ul (by omega : t < m*s^l)⟩
  unfold m at eq
  rw [isMultiplicative_sigma.map_mul_of_coprime (cr.symm.pow_right k),
    isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j),
    isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i),
    isMultiplicative_sigma.map_mul_of_coprime (cx.symm.pow_right f)] at eq
  have bad31 : ¬31 ∣ sigma 1 (core b 2 d) := by
    intro dv
    have a : 31 ∣ core b 2 d := dvd_mul_of_dvd_right (dvd_pow_self 31 (by omega : d ≠ 0)) _
    have := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left a (x^f)) (p^i)) (q^j)) (r^k)) (s^l)
    have := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dv (sigma 1 (x^f))) (sigma 1 (p^i)))
        (sigma 1 (q^j))) (sigma 1 (r^k))) (sigma 1 (s^l))
    omega
  have bad : ¬3 ∣ sigma 1 (core b 2 d) := by
    intro dv
    have a : 3 ∣ core b 2 d := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (by decide : 3 ∣ 9) _) _) _
    have := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left a (x^f)) (p^i)) (q^j)) (r^k)) (s^l)
    have := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dv (sigma 1 (x^f))) (sigma 1 (p^i)))
        (sigma 1 (q^j))) (sigma 1 (r^k))) (sigma 1 (s^l))
    omega
  have small' : core b 2 d * 45^5 < 10^21 := by
    rw [show core b 2 d * 45^5 = core b 2 d * 45*45*45*45*45 by ring]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ lx) lp) lq) lr) ls) hn
  exact arbitrary_order (classify hb hd small' bad bad31) hx hp hq hr hs ox op oq or' os
    xl xp pq qr rs hf hi hj hk hl gaps hn eq

end FivePrimes

open FivePrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro xs ys h _
  obtain ⟨slot,hy,hl⟩ := h
  rcases ys with _ | ⟨⟨x,f⟩,ys⟩
  · simp at hl
  rcases ys with _ | ⟨⟨p,i⟩,ys⟩
  · simp at hl
  have hlen : ys.length = 3 := by simpa using hl
  obtain ⟨⟨q,j⟩,⟨r,k⟩,⟨s,l⟩,rfl⟩ := List.length_eq_three.mp hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨xl,xl',hx,ox,hf,xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,rs,sl,hs,os,hl',hnil⟩ := hy
  obtain ⟨⟨a,u⟩,xs,ha,s₁,rfl⟩ := List.forall₂_cons_left_iff.mp slot
  obtain ⟨⟨v,b⟩,xs,hb,s₂,rfl⟩ := List.forall₂_cons_left_iff.mp s₁
  obtain ⟨⟨w,c⟩,xs,hc,s₃,rfl⟩ := List.forall₂_cons_left_iff.mp s₂
  obtain ⟨⟨y,d⟩,xs,hd,s₄,rfl⟩ := List.forall₂_cons_left_iff.mp s₃
  obtain rfl := List.forall₂_nil_left_iff.mp s₄
  obtain rfl : 3 = a := ha.2.1
  obtain rfl : 5 = v := hb.2.1
  obtain rfl : 29 = w := hc.2.1
  obtain rfl : 31 = y := hd.2.1
  obtain rfl : 2 = u := ha.2.2.2 rfl
  obtain rfl : 2 = c := hc.2.2.2 rfl
  intro n hn hw hdef
  have hn' : n = core b 2 d * x^f * p^i * q^j * r^k * s^l := by
    simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
    rfl
  rw [hn'] at hn hw hdef
  exact exclude hb.2.2.1 hd.2.2.1 hf hi hj hk hl' hx hp hq hr hs ox op oq or' os xl
    (by omega) (by omega) (by omega) (by omega) hn hw hdef
