import OMAReductions.R_oeis_a377142_R1_H1_R1

-- Reduction oeis-a377142.R1.H1.R1.H2.R1 of step oeis-a377142.R1.H1.R1.H2
-- Credit: @minimumnz

namespace OMA.R_oeis_a377142_R1_H1_R1_H2_R1


-- For e = 2^s d, d odd, every prime in the squarefree product is
-- 1 modulo 2^(s+1). Each contributes s+1 bits to the totient
-- congruence. The polynomial iteration determines r one bit at a time.
open Finset



lemma four_dvd {m r e : ℕ} (hr : r % 48 = 43) (ev : Even e)
    (eq : 2*m = r^e+1)
    (big : ∀ p : ℕ, p.Prime → p ∣ m → r < p ∧ p % 3 = 2) : 4 ∣ e := by
  obtain ⟨d,hd⟩ := ev.two_dvd
  by_contra hn
  have ho : Odd d := by rw [Nat.odd_iff]; omega
  have h : r^2+1 ∣ 2*m := by
    rw [eq,hd,pow_mul]
    simpa using ho.nat_add_dvd_pow_add_pow (r^2) 1
  have hodd : Odd r := by rw [Nat.odd_iff]; omega
  have h2 : Odd (r^2) := hodd.pow
  rw [Nat.odd_iff] at h2
  let a := (r^2+1)/2
  have ha : 2*a=r^2+1 := by unfold a; omega
  rw [← ha] at h
  have da := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h
  have h3 : r^2 % 3 = 1 := by
    have hmod : r ≡ 1 [MOD 3] := by simp only [Nat.ModEq]; omega
    simpa [Nat.ModEq] using hmod.pow 2
  have np : ¬ a.Prime := by
    intro hp
    have := (big a hp da).2
    omega
  have hl : 1 < a := by nlinarith [show 43 ≤ r by omega]
  obtain ⟨p,hp,b,hb⟩ := Nat.exists_prime_and_dvd hl.ne'
  have nb : b ≠ 1 := by
    intro hi
    rw [hi,mul_one] at hb
    exact np (hb.symm ▸ hp)
  obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd nb
  have dpq : p*q ∣ a := by rw [hb]; exact mul_dvd_mul_left p dq
  have lp := (big p hp (((dvd_mul_right p q).trans dpq).trans da)).1
  have lq := (big q hq (((dvd_mul_left q p).trans dpq).trans da)).1
  have := Nat.le_of_dvd (by omega : 0 < a) dpq
  nlinarith [Nat.mul_le_mul lp lq]

lemma progression {p r s d : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (h : p ∣ r^(2^s*d)+1) : 2^(s+1) ∣ p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (2 < p) := ⟨hp2⟩
  let x := (r : ZMod p)^d
  have hx : x^(2^s) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr h
    rw [mul_comm (2^s) d,pow_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_pow,Nat.cast_one] at hh
    exact hh
  have horder : orderOf x ∣ 2^(s+1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_succ,pow_mul,hx]
    norm_num
  obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp horder
  have hie : i = s+1 := by
    by_contra ne
    have hh : orderOf x ∣ 2^s := he ▸ pow_dvd_pow 2 (by omega : i ≤ s)
    exact ZMod.neg_one_ne_one (hx.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hh))
  have hne : x ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by positivity : (2:ℕ)^s ≠ 0)] at hx
    exact (neg_ne_zero.mpr one_ne_zero) hx.symm
  rw [← hie,← he]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne)



lemma countFour {m p q t u : ℕ} (sf : Squarefree m)
    (hp : p.Prime) (hq : q.Prime) (ht : t.Prime) (hu : u.Prime)
    (h : p*q*t*u ∣ m) : 4 ≤ m.primeFactors.card := by
  have hm : m ≠ 0 := sf.ne_zero
  have len (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
      (a*b).primeFactorsList.length = a.primeFactorsList.length + b.primeFactorsList.length := by
    simpa using (Nat.perm_primeFactorsList_mul ha hb).length_eq
  have h₁ := hp.ne_zero
  have h₂ := hq.ne_zero
  have h₃ := ht.ne_zero
  have h₄ := hu.ne_zero
  obtain ⟨v,hv⟩ := h
  have hv0 : v ≠ 0 := by intro h; rw [h,mul_zero] at hv; contradiction
  change 4 ≤ m.primeFactorsList.toFinset.card
  rw [List.toFinset_card_of_nodup sf.nodup_primeFactorsList, hv,
    len _ v (by positivity) hv0,len _ u (by positivity) h₄,
    len _ t (by positivity) h₃, len p q h₁ h₂,
    Nat.primeFactorsList_prime hp,Nat.primeFactorsList_prime hq,
    Nat.primeFactorsList_prime ht,Nat.primeFactorsList_prime hu]
  simp

lemma prod {m : ℕ} (sf : Squarefree m) :
    m.totient = ∏ p ∈ m.primeFactors, (p-1) := by
  rw [Nat.totient_eq_prod_factorization sf.ne_zero,Finsupp.prod]
  apply prod_congr (by rfl)
  intro p hp
  obtain ⟨h,d,_⟩ := Nat.mem_primeFactors.mp hp
  rw [Nat.factorization_eq_one_of_squarefree sf h d]
  simp

lemma necessary {m r s d : ℕ} (hr : r % 48 = 43)
    (eq : 2*m=r^(2^s*d)+1) (sf : Squarefree m)
    (big : ∀ p : ℕ, p.Prime → p ∣ m → r < p ∧ p % 3 = 2) :
    2^((s+1)*m.primeFactors.card) ∣ m.totient := by
  rw [prod sf,pow_mul,← prod_const]
  apply prod_dvd_prod_of_dvd
  intro p hp
  obtain ⟨pri,dp,_⟩ := Nat.mem_primeFactors.mp hp
  have := (big p pri dp).1
  apply progression (r:=r) (d:=d) pri (by omega)
  rw [← eq]
  exact dvd_mul_of_dvd_right dp 2



lemma iterate {r e K : ℕ} (hr : 1 ≤ r) (hodd : Odd r)
    (hd : 2^K ∣ r^(e-1)*(r-1)+2) :
    (r : ℤ) ≡ (fun x : ℤ => -1 + (x-1)*(1-x^(e-1)))^[K] 1 [ZMOD 2^K] := by
  let F := fun x : ℤ => -1 + (x-1)*(1-x^(e-1))
  have h : (2:ℤ)^K ∣ (r:ℤ)^(e-1)*(r-1)+2 := by
    exact_mod_cast (show 2^K ∣ r^(e-1)*(r-1)+2 from hd) -- account for nat subtraction
  have he : (2:ℤ)^K ∣ (r:ℤ) - F r := by
    convert h using 1
    dsimp [F]
    ring
  have ho : Odd (r:ℤ) := by exact_mod_cast hodd
  have h2 : (2:ℤ) ∣ (r:ℤ)-1 := by obtain ⟨a,ha⟩ := ho; omega
  have step (x : ℤ) (i : ℕ) (hi : (2:ℤ)^i ∣ (r:ℤ)-x) (hx : Odd x) :
      (2:ℤ)^(i+1) ∣ F r - F x := by
    have hh : (2:ℤ) ∣ 1-x^(e-1) := by
      obtain ⟨a,ha⟩ := (show Odd (x^(e-1)) from hx.pow)
      omega
    have hv := hi.trans (sub_dvd_pow_sub_pow (r:ℤ) x (e-1))
    rw [pow_succ]
    convert dvd_sub (mul_dvd_mul hi hh) (mul_dvd_mul hv h2) using 1
    · rfl
    dsimp [F]
    ring
  have aux (i : ℕ) (hi : i ≤ K) :
      (2:ℤ)^i ∣ (r:ℤ)-F^[i] 1 ∧ Odd (F^[i] 1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨hh,hx⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      have ht := dvd_add ((pow_dvd_pow (2:ℤ) hi).trans he) (step _ i hh hx)
      rw [sub_add_sub_cancel] at ht
      refine ⟨ht,?_⟩
      have h₁ := (pow_dvd_pow (2:ℤ) (by omega : 1 ≤ i+1)).trans ht
      rw [pow_one] at h₁
      exact ⟨(F (F^[i] 1) - 1) / 2, by omega⟩
  exact Int.modEq_iff_dvd.mpr (aux K le_rfl).1 |>.symm


lemma pair {m r d : ℕ} (hr : r % 48 = 43) (hd : Odd d)
    (eq : 2*m = r^(4*d)+1)
    (big : ∀ p : ℕ, p.Prime → p ∣ m → r < p ∧ p % 3 = 2) :
    ∃ p ∈ m.primeFactors, ∃ q ∈ m.primeFactors, 2*(p*q)=r^4+1 ∧ p*q ∣ m := by
  have h : r^4+1 ∣ 2*m := by
    rw [eq,pow_mul]
    simpa using hd.nat_add_dvd_pow_add_pow (r^4) 1
  have hodd : Odd r := by rw [Nat.odd_iff]; omega
  have h2 : Odd (r^4) := hodd.pow
  rw [Nat.odd_iff] at h2
  let a := (r^4+1)/2
  have ha : 2*a=r^4+1 := by unfold a; omega
  rw [← ha] at h
  have da := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h
  have h3 : r^4 % 3 = 1 := by
    have hmod : r ≡ 1 [MOD 3] := by simp only [Nat.ModEq]; omega
    simpa [Nat.ModEq] using hmod.pow 4
  have np : ¬ a.Prime := by
    intro hp
    have := (big a hp da).2
    omega
  have h₀ : 1 < r^4 := Nat.one_lt_pow (by decide) (by omega)
  have hm : m ≠ 0 := by omega
  obtain ⟨p,hp,b,hb⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by omega)
  have nb : b ≠ 1 := by
    intro hi
    rw [hi,mul_one] at hb
    exact np (hb.symm ▸ hp)
  obtain ⟨q,hq,c,hc⟩ := Nat.exists_prime_and_dvd nb
  have dp : p ∣ m := (show p ∣ a from ⟨b,hb⟩).trans da
  have db : b ∣ m := (show b ∣ a from ⟨p,by rw [hb,mul_comm]⟩).trans da
  have dq : q ∣ m := (show q ∣ b from ⟨c,hc⟩).trans db
  refine ⟨p,hp.mem_primeFactors dp hm,q,hq.mem_primeFactors dq hm,?_⟩
  have ce : c = 1 := by
    by_contra nc
    obtain ⟨t,ht,v,hv⟩ := Nat.exists_prime_and_dvd nc
    have dc : c ∣ m := (show c ∣ b from ⟨q,by rw [hc,mul_comm]⟩).trans db
    have dt : t ∣ m := (show t ∣ c from ⟨v,hv⟩).trans dc
    have ht' := big t ht dt
    have hq' := big q hq dq
    have hp' := big p hp dp
    have vn : v ≠ 1 := by
      intro he
      have heq : a ≡ 2 * (2 * 2) [MOD 3] := by
        rw [hb,hc,hv,he,mul_one]
        exact (show p ≡ 2 [MOD 3] from hp'.2).mul
          ((show q ≡ 2 [MOD 3] from hq'.2).mul ht'.2)
      change a % 3 = 2 at heq
      omega
    obtain ⟨u,hu,du⟩ := Nat.exists_prime_and_dvd vn
    have dv : v ∣ m := (show v ∣ c from ⟨t,by rw [hv,mul_comm]⟩).trans dc
    have hu' := big u hu (du.trans dv)
    have low : r^4 ≤ a := by
      rw [hb,hc,hv,show r^4=r*(r*(r*r)) by ring]
      have hpos := Nat.pos_of_dvd_of_pos dv (Nat.pos_of_ne_zero hm)
      exact Nat.mul_le_mul hp'.1.le (Nat.mul_le_mul hq'.1.le
        (Nat.mul_le_mul ht'.1.le (hu'.1.le.trans (Nat.le_of_dvd hpos du))))
    omega
  rw [ce,mul_one] at hc
  rw [hc] at hb
  rwa [← hb, and_iff_right ha]

def H1 : Prop :=
  ¬ ∃ (r d : ℕ) (P : Finset ℕ),
    Odd d ∧ ¬ 3 ∣ d ∧ 8 ≤ 4*d ∧
    r.Prime ∧ r % 48 = 43 ∧ 4 ≤ P.card ∧
    (∀ p ∈ P, p.Prime ∧ r < p ∧ p % 3 = 2 ∧ 2^(2+1) ∣ p-1) ∧
    (r : ℤ) ≡ (fun x : ℤ => -1 + (x-1)*(1-x^(4*d-1 : ℕ)))^[1+(2+1)*P.card] 1
      [ZMOD 2^(1+(2+1)*P.card)] ∧
    4*(4*d) ∣ r^(4*d-1)*(r-1)+2 ∧
    2*(∏ p ∈ P, p) = r^(4*d)+1 ∧
    2*(∏ p ∈ P, (p-1)) = r^(4*d-1)*(r-1)+2 ∧
    ∃ p ∈ P, ∃ q ∈ P, 2*(p*q)=r^4+1 ∧ p*q ∣ ∏ v ∈ P, v

def H2 : Prop :=
  ¬ ∃ (r s d : ℕ) (P : Finset ℕ),
    3 ≤ s ∧ Odd d ∧ ¬ 3 ∣ d ∧ 8 ≤ 2^s*d ∧
    r.Prime ∧ r % 48 = 43 ∧ 4 ≤ P.card ∧
    (∀ p ∈ P, p.Prime ∧ r < p ∧ p % 3 = 2 ∧ 2^(s+1) ∣ p-1) ∧
    (r : ℤ) ≡ (fun x : ℤ => -1 + (x-1)*(1-x^(2^s*d-1 : ℕ)))^[1+(s+1)*P.card] 1
      [ZMOD 2^(1+(s+1)*P.card)] ∧
    4*(2^s*d) ∣ r^(2^s*d-1)*(r-1)+2 ∧
    2*(∏ p ∈ P, p) = r^(2^s*d)+1 ∧
    2*(∏ p ∈ P, (p-1)) = r^(2^s*d-1)*(r-1)+2

theorem main : H1 → H2 → OMA.R_oeis_a377142_R1_H1_R1.H2 := by
  rintro h₁ h₂ ⟨m,r,e,hr,hm,he,ev,ne,eq,hphi,hdv,sf,big,p,q,t,u,hp,hq,ht,hu,hd⟩
  have hc := countFour sf hp hq ht hu hd
  have h4 := four_dvd hm ev eq big
  obtain ⟨s,d,ho,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show e ≠ 0 by omega)
  have hs : 2 ≤ s := by
    apply (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
    exact ((Nat.coprime_two_left.mpr ho).pow_left 2).dvd_of_dvd_mul_right h4
  have nd : ¬3 ∣ d := fun h => ne (dvd_mul_of_dvd_right h _)
  have hm' : Odd m := by
    rw [← Nat.not_even_iff_odd]
    intro hev
    have := (big 2 Nat.prime_two hev.two_dvd).1
    omega
  rw [Nat.totient_two_mul_of_odd hm'] at hphi
  have hh := necessary hm eq sf big
  have lift := iterate (e:=2^s*d) (r:=r) (K:=1+(s+1)*m.primeFactors.card)
    (by omega) (by rw [Nat.odd_iff]; omega) (by
      rw [pow_add,pow_one,hphi]
      exact mul_dvd_mul_left 2 hh)
  have pp : ∀ v ∈ m.primeFactors, v.Prime ∧ r < v ∧ v % 3 = 2 ∧ 2^(s+1) ∣ v-1 := by
    intro v hv
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hv
    obtain ⟨hl,hv3⟩ := big v pr dv
    exact ⟨pr,hl,hv3,progression (r:=r) (d:=d) pr (by omega)
      (by rw [← eq]; exact dvd_mul_of_dvd_right dv 2)⟩
  have pe := Nat.prod_primeFactors_of_squarefree sf
  have hp' := prod sf
  rw [hp'] at hphi
  rcases hs.eq_or_lt with hh | hh
  · subst s
    apply h₁
    refine ⟨r,d,m.primeFactors,ho,nd,he,hr,hm,hc,pp,lift,hdv,?_,hphi.symm,?_⟩
    · rwa [pe]
    · rw [pe]
      exact pair hm ho eq big
  · apply h₂
    exact ⟨r,s,d,m.primeFactors,hh,ho,nd,he,hr,hm,hc,pp,lift,hdv,by rwa [pe],hphi.symm⟩

end OMA.R_oeis_a377142_R1_H1_R1_H2_R1
