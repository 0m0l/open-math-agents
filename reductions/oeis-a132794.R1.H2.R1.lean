import OMAReductions.R_oeis_a132794_R1
import Mathlib

/-!
Even inputs to the Chowla and totient equation have square odd part in their
totient. The case of one odd prime factor with predecessor a power of two
is excluded by the mod-four classification and a divisibility identity.
Credit @parton69 (Codex, gpt-6), Jon Maiga for the conjecture, @Value-DD for
merged parent #69687, @ssseeesss83 for the mod-four totient shape proof,
and @chenran818 for the earlier parity analysis.
-/

namespace EvenChowlaReduction

open OMA.S_oeis_a132794 OMA.R_oeis_a132794_R1

private theorem sigmaMul {m n : ℕ} (h : Nat.Coprime m n) : sig (m*n)=sig m*sig n := by
  simp only [sig_eq]
  exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

private theorem sigmaPrime {p : ℕ} (hp : p.Prime) : sig p=p+1 := by
  rw [sig_eq, ← pow_one p, ArithmeticFunction.sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ,add_comm]

private theorem phiTwoPow {a : ℕ} (ha : 1 ≤ a) : (2^a : ℕ).totient=2^(a-1) := by
  have index : a=(a-1)+1 := by omega
  conv_lhs => rw [index]
  exact phi2 (a-1)

private theorem thetaForm {a p b : ℕ} (aPos : 1 ≤ a) (hp : p.Prime) (p3 : 3 ≤ p) (pf : p=2^b+1) :
    sig ((2^a*p).totient)-(2^a*p).totient-1=2^(a-1+b)-2 ∧
    sig (2^a*p)-2^a*p-1=(2^a-1)*(p+2) := by
  have odd := hp.odd_of_ne_two (by omega)
  have coprime := (Nat.coprime_two_left.mpr odd).pow_left a
  have phi : (2^a*p).totient=2^(a-1+b) := by
    rw [Nat.totient_mul coprime,phiTwoPow aPos,Nat.totient_prime hp,show p-1=2^b by omega,pow_add]
  rw [phi,sigmaMul coprime,sigmaPrime hp]
  have left := sig2 (a-1+b)
  rw [pow_succ] at left
  constructor
  · omega
  have outer := sig2 a
  rw [pow_succ] at outer
  have aVal : 1 ≤ (2:ℕ)^a := Nat.one_le_two_pow
  have sigSub : sig (2^a)=2*(2^a)-1 := by omega
  rw [sigSub]
  have mid : (2*(2^a)-1)*(p+1) = (2^a)*p+1+(2^a-1)*(p+2) := by
    have twice : 1 ≤ 2*(2^a : ℕ) := by omega
    zify [aVal,twice]
    ring
  omega

private theorem lostMultiples (q t : ℕ) (qLarge : 1 < q) : t+(q*t).totient ≤ q*t := by
  let bad := (Finset.range (q*t)).filter (fun n => ¬ Nat.Coprime (q*t) n)
  have count : t ≤ bad.card := by
    rw [← Finset.card_range t]
    apply Finset.card_le_card_of_injOn (fun j => q*j)
    · intro j hj
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hj) (by omega)),?_⟩
      intro hc
      have d := Nat.dvd_gcd (dvd_mul_right q t) (dvd_mul_right q j)
      rw [hc.gcd_eq_one] at d
      exact qLarge.ne' (Nat.dvd_one.mp d)
    · intro i _ j _ same
      exact Nat.eq_of_mul_eq_mul_left (by omega) same
  have summation := Finset.card_filter_add_card_filter_not (s := Finset.range (q*t)) (p := fun n => Nat.Coprime (q*t) n)
  change (q*t).totient+bad.card=(Finset.range (q*t)).card at summation
  rw [Finset.card_range] at summation
  omega

private theorem totientDeficitFive {s : ℕ} (hs : 5 ≤ s) (h : s.totient=s-5) : s ≤ 25 := by
  by_cases prime : s.Prime
  · rw [Nat.totient_prime prime] at h
    omega
  let q := s.minFac
  have qp : q.Prime := Nat.minFac_prime (by omega)
  have sq : q*q ≤ s := by simpa only [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < s) prime
  obtain ⟨t,ht⟩ := Nat.minFac_dvd s
  change s=q*t at ht
  have le : q ≤ t := by
    rw [ht] at sq
    exact Nat.le_of_mul_le_mul_left sq qp.pos
  have loss := lostMultiples q t qp.one_lt
  rw [←ht,h] at loss
  have t5 : t ≤ 5 := by omega
  rw [ht]
  exact (Nat.mul_le_mul (le.trans t5) t5).trans (by decide)

private theorem twiceFermat {p b : ℕ} (hp : p.Prime) (p3 : 3 ≤ p) (pf : p=2^b+1) :
    ¬ T (2^1*p) := by
  rintro ⟨_,he⟩
  obtain ⟨left,right⟩ := thetaForm (a:=1) (by decide) hp p3 pf
  have diff : sig ((2^1*p).totient)-(2^1*p).totient-1 = (sig (2^1*p)-2^1*p-1).totient := by omega
  rw [left,right] at diff
  have eq : (p+2).totient=p-3 := by simp at diff; omega
  have bound : p+2 ≤ 25 := totientDeficitFive (by omega) (by rw [eq]; omega)
  have b_lt : b < 5 := by
    by_contra! high
    have big := Nat.pow_le_pow_right (by decide : 0 < 2) high
    omega
  interval_cases b <;> norm_num at pf <;> subst p <;> revert eq <;> decide +kernel

private lemma double_shape {n : ℕ} (ho : Odd n) (h : (n = 4 ∨ ∃ p k : ℕ, p.Prime ∧ p % 4 = 3 ∧ (n = p^(k+1) ∨ n = 2*p^(k+1)))) : ((2*n) = 4 ∨ ∃ p k : ℕ, p.Prime ∧ p % 4 = 3 ∧ ((2*n) = p^(k+1) ∨ (2*n) = 2*p^(k+1))) := by
  obtain ⟨j,hj⟩ := ho
  rcases h with h4 | ⟨p,k,hp,hr,he | he⟩
  · omega
  · exact Or.inr ⟨p,k,hp,hr,Or.inr (by rw [he])⟩
  · omega

private theorem totient_mod_four_iff (n : ℕ) : n.totient % 4 = 2 ↔ (n = 4 ∨ ∃ p k : ℕ, p.Prime ∧ p % 4 = 3 ∧ (n = p^(k+1) ∨ n = 2*p^(k+1))) := by
  constructor
  · induction n using Nat.recOnPosPrimePosCoprime with
    | zero => norm_num
    | one => norm_num
    | prime_pow p k hp hk =>
      cases k with
      | zero => omega
      | succ k =>
        rw [Nat.totient_prime_pow_succ hp]
        intro h
        by_cases htwo : p = 2
        · subst p
          cases k with
          | zero => norm_num at h
          | succ k =>
            cases k with
            | zero => exact Or.inl rfl
            | succ k =>
              simp only [pow_succ, Nat.reduceSub, mul_one] at h
              omega
        · have ho := hp.odd_of_ne_two htwo
          have hprime := hp.two_le
          have hn : ¬ 4 ∣ p-1 := by
            intro hd
            have hd' := dvd_mul_of_dvd_right hd (p^k)
            omega
          exact Or.inr ⟨p,k,hp,by obtain ⟨b,he⟩ := ho; omega, Or.inl rfl⟩
    | coprime a b ha hb hc ia ib =>
      rw [Nat.totient_mul hc]
      intro h
      by_cases h₂ : a = 2
      · subst a
        exact double_shape hc.odd_of_left (ib (by simpa using h))
      by_cases h₂' : b = 2
      · subst b
        simpa [Nat.mul_comm a 2] using double_shape hc.odd_of_right (ia (by simpa using h))
      obtain ⟨x,hx⟩ := Nat.totient_even (by omega : 2 < a)
      obtain ⟨y,hy⟩ := Nat.totient_even (by omega : 2 < b)
      have hd : 4 ∣ a.totient*b.totient := ⟨x*y,by rw [hx,hy]; ring⟩
      omega
  · rintro (rfl | ⟨p,k,hp,hr,hpwr⟩)
    · decide
    have hodd : Odd p := by exact Nat.odd_iff.mpr (by omega)
    have hpow : Odd (p^k) := hodd.pow
    have hh : (p^(k+1)).totient % 4 = 2 := by
      rw [Nat.totient_prime_pow_succ hp]
      obtain ⟨u,hu⟩ := hpow
      have hp₁ := hp.one_lt
      have hz : p-1 = 4*(p/4)+2 := by omega
      have heq : p^k*(p-1) = 4*((2*u+1)*(p/4)+u)+2 := by rw [hu,hz]; ring
      omega
    rcases hpwr with rfl | rfl
    · exact hh
    · rwa [Nat.totient_two_mul_of_odd (hodd.pow : Odd (p^(k+1)))]


private theorem primeOfPrimePowerDivisor {m q k : ℕ} (hq : q.Prime) (large : 1 < m)
    (h : m ∣ q^k) : q ∣ m := by
  obtain ⟨e,_,form⟩ := (Nat.dvd_prime_pow hq).mp h
  rw [form]
  apply dvd_pow_self
  rintro rfl
  simp at form
  omega

private theorem largerFermat {a p b : ℕ} (a2 : 2 ≤ a) (hp : p.Prime) (p3 : 3 ≤ p) (pf : p=2^b+1) :
    ¬ T (2^a*p) := by
  rintro ⟨_,he⟩
  obtain ⟨left,right⟩ := thetaForm (a:=a) (by omega) hp p3 pf
  have diff : sig ((2^a*p).totient)-(2^a*p).totient-1 = (sig (2^a*p)-2^a*p-1).totient := by omega
  rw [left,right] at diff
  let A := (2:ℕ)^a
  let U := (2:ℕ)^(a-1)
  let S := (A-1)*(p+2)
  let L := (2:ℕ)^(a-1+b)-2
  have heq : L=S.totient := diff
  have b1 : 1 ≤ b := by
    by_contra! h
    have zero : b=0 := by omega
    simp [zero] at pf
    omega
  have Ae : A=2*U := by
    dsimp [A,U]
    conv_lhs => rw [show a=(a-1)+1 by omega,pow_succ,Nat.mul_comm]
  have U2 : 2 ≤ U := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ a-1 by omega)
  have A4 : 4 ≤ A := by omega
  have LForm : L=U*(p-1)-2 := by
    dsimp [L,U]
    rw [pow_add,show p-1=2^b by omega]
  have enough : 2 ≤ a-1+b := by omega
  have Lmod : L%4=2 := by
    dsimp [L]
    have value : (2:ℕ)^(a-1+b) = 2^(a-1+b-2)*4 := by
      conv_lhs => rw [show a-1+b=(a-1+b-2)+2 by omega,pow_add]
      rfl
    have powPos : 0 < (2:ℕ)^(a-1+b-2) := by positivity
    rw [value]
    omega
  have leftOdd : Odd (A-1) := by
    exact ⟨U-1,by omega⟩
  have rightOdd : Odd (p+2) := by
    obtain ⟨r,hr⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨r+1,by omega⟩
  have sOdd : Odd S := leftOdd.mul rightOdd
  have leftDiv : A-1 ∣ S := dvd_mul_right (A-1) (p+2)
  have rightDiv : p+2 ∣ S := dvd_mul_left (p+2) (A-1)
  have form := (totient_mod_four_iff S).mp (heq ▸ Lmod)
  rcases form with hf | ⟨q,k,hq,_,shape | double⟩
  · obtain ⟨r,hr⟩ := sOdd
    omega
  · have oneLeft : 1 < A-1 := by omega
    have qm := primeOfPrimePowerDivisor hq oneLeft (shape ▸ leftDiv)
    have qp := primeOfPrimePowerDivisor hq (by omega : 1 < p+2) (shape ▸ rightDiv)
    have kPos : 0 < k := by
      by_contra! kz
      have zero : k=0 := by omega
      rw [zero,pow_one] at shape
      have hd : A-1 ∣ q := shape ▸ leftDiv
      have lt : A-1 < S := by dsimp [S]; nlinarith
      rcases (Nat.dvd_prime hq).mp hd with h | h <;> omega
    have tot : S.totient=q^k*(q-1) := by rw [shape,Nat.totient_prime_pow_succ hq]
    have ql : q ∣ L := by rw [heq,tot]; exact dvd_mul_of_dvd_left (dvd_pow_self _ kPos.ne') _
    have Lsum : L+2=U*(p-1) := by
      rw [LForm]
      exact Nat.sub_add_cancel (by nlinarith [show 2 ≤ p-1 by omega])
    have relation : 2*L+7=(A-1)*(p-1)+(p+2) := by
      have extra : (A-1)+1=A := by omega
      have productEq : (A-1)*(p-1)+(p-1)=A*(p-1) := by
        calc
          _ = ((A-1)+1)*(p-1) := by rw [Nat.add_mul,one_mul]
          _ = _ := by rw [extra]
      calc
        _ = 2*(L+2)+3 := by ring
        _ = A*(p-1)+3 := by rw [Lsum,Ae,Nat.mul_assoc]
        _ = ((A-1)*(p-1)+(p-1))+3 := by rw [productEq]
        _ = _ := by rw [Nat.add_assoc,show (p-1)+3=p+2 by omega]
    have q2l : q ∣ 2*L := dvd_mul_of_dvd_right ql _
    have qsum := Nat.dvd_add (dvd_mul_of_dvd_left qm (p-1)) qp
    rw [←relation] at qsum
    have q7 : q ∣ 7 := by simpa using Nat.dvd_sub qsum q2l
    have qEq := (Nat.prime_dvd_prime_iff_eq hq (by decide : (7:ℕ).Prime)).mp q7
    subst q
    have c1 : 7*L < 7*U*(p+2) := by
      have small : U*(p-1) < U*(p+2) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      rw [LForm,Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left ((Nat.sub_le _ _).trans_lt small) (by decide)
    have c2 : 7*U*(p+2) ≤ 6*(A-1)*(p+2) := Nat.mul_le_mul_right _ (by omega)
    have scale : 6*(A-1)*(p+2)=7*S.totient := by
      rw [tot,show 7-1=6 by decide]
      have : (A-1)*(p+2)=7^k*7 := by simpa [S,pow_succ] using shape
      rw [Nat.mul_assoc 6, this]
      ac_rfl
    rw [scale,←heq] at c2
    exact (c1.trans_le c2).false
  · obtain ⟨r,hr⟩ := sOdd
    omega

private theorem fermat_mixed {a p b : ℕ} (apos : 1 ≤ a) (prime : p.Prime) (p3 : 3 ≤ p)
    (form : p=2^b+1) : ¬ T (2^a*p) := by
  by_cases one : a=1
  · subst a
    exact twiceFermat prime p3 form
  · exact largerFermat (by omega) prime p3 form


private theorem oddSigmaSquare (n : ℕ) (odd : Odd n) (oddSig : Odd (sig n)) : IsSquare n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => norm_num at odd
  | one => exact IsSquare.one
  | prime_pow p k hp hk =>
    have pOdd : Odd p := by
      apply hp.odd_of_ne_two
      intro pTwo
      subst p
      exact odd.not_two_dvd_nat (dvd_pow_self _ (by omega))
    have sigmaParity : sig (p^k) ≡ k+1 [MOD 2] := by
      rw [sig_eq,ArithmeticFunction.sigma_one_apply_prime_pow hp,←Finset.card_range (k+1)]
      have same : (∑ i ∈ Finset.range (k+1), p^i) ≡ ∑ _i ∈ Finset.range (k+1), (1:ℕ) [MOD 2] := by
        apply Nat.ModEq.sum
        intro i _
        exact Nat.odd_iff.mp (pOdd.pow : Odd (p^i))
      simpa using same
    have mod1 := Nat.odd_iff.mp oddSig
    change sig (p^k)%2=(k+1)%2 at sigmaParity
    have even : Even k := Nat.even_iff.mpr (by omega)
    obtain ⟨e,he⟩ := even
    exact ⟨p^e,by rw [he,pow_add]⟩
  | coprime a b ha hb hc ia ib =>
    rw [sigmaMul hc] at oddSig
    exact (ia (Nat.Odd.of_mul_left odd) (Nat.Odd.of_mul_left oddSig)).mul (ib (Nat.Odd.of_mul_right odd) (Nat.Odd.of_mul_right oddSig))

private theorem sigmaLarge {m : ℕ} (large : 1 < m) : m+1 ≤ sig m := by
  have one : 1∈m.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩
  have self : m∈m.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl,by omega⟩
  have sub : ({1,m}:Finset ℕ) ⊆ m.divisors := by
    intro d hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact one
    · exact self
  have h := Finset.sum_le_sum_of_subset sub (f := id)
  rw [Finset.sum_insert (by simpa using large.ne),Finset.sum_singleton] at h
  simpa [sig,Nat.add_comm] using h

private theorem sigmaArgumentLarge {a m : ℕ} (aPos : 1 ≤ a) (mLarge : 1 < m) (odd : Odd m) :
    4 < sig (2^a*m)-2^a*m-1 := by
  have cop := (Nat.coprime_two_left.mpr odd).pow_left a
  rw [sigmaMul cop]
  have sigma := sig2 a
  rw [pow_succ] at sigma
  have a2 : 2 ≤ (2:ℕ)^a := Nat.pow_le_pow_right (by decide : 0 < 2) aPos
  have m3 : 3 ≤ m := by have := Nat.odd_iff.mp odd; omega
  have bound := Nat.mul_le_mul_left (sig (2^a)) (sigmaLarge mLarge)
  have scale : sig (2^a)*(m+1) = (2^a)*m + ((2^a)-1)*m + sig (2^a) := by
    rw [Nat.mul_add,Nat.mul_one,← Nat.add_mul]
    have equal : 2^a+(2^a-1)=sig (2^a) := by omega
    rw [equal]
  rw [scale] at bound
  have lower : 3 ≤ ((2:ℕ)^a-1)*m := by
    exact (Nat.le_mul_of_pos_left m (by omega)).trans' m3
  omega

private theorem squareOddPart {a m : ℕ} (aPos : 1 ≤ a) (mLarge : 1 < m) (odd : Odd m)
    (h : T (2^a*m)) :
    ∃ b u : ℕ, Odd u ∧ IsSquare u ∧ (2^a*m).totient=2^b*u := by
  let n := 2^a*m
  change T n at h
  obtain ⟨_, he⟩ := h
  have n3 : 2 < n := by
    have aa : 2 ≤ (2:ℕ)^a := Nat.pow_le_pow_right (by decide : 0 < 2) aPos
    exact lt_of_lt_of_le (by omega : 2<2*m) (Nat.mul_le_mul_right m aa)
  have evenPhi := Nat.totient_even n3
  have more : 4 < sig n-n-1 := sigmaArgumentLarge aPos mLarge odd
  have evenRight := Nat.totient_even (by omega : 2 < sig n-n-1)
  have ly : Odd (sig n.totient) := by
    have zero := Nat.even_iff.mp evenPhi
    have zero' := Nat.even_iff.mp evenRight
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨b,u,hu,eq⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.totient_pos.mpr (by omega : 0 < n)).ne'
  have copro := (Nat.coprime_two_left.mpr hu).pow_left b
  rw [eq,sigmaMul copro] at ly
  exact ⟨b,u,hu,oddSigmaSquare u hu (Nat.Odd.of_mul_right ly),eq⟩


private theorem squareOddFactor {a m : ℕ} (apos : 1 ≤ a) (mtwo : 1 < m) (mOdd : Odd m)
    (sEven : Even (sig (2^a*m)-2^a*m-1)) : IsSquare m := by
  let A := (2:ℕ)^a*m
  have aEven : Even A := by
    exact even_iff_two_dvd.mpr (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) m)
  have minS : 4 < sig A-A-1 := sigmaArgumentLarge apos mtwo mOdd
  have zero := Nat.even_iff.mp aEven
  have zero' := Nat.even_iff.mp sEven
  change (sig A-A-1)%2=0 at zero'
  have oddSig : Odd (sig A) := Nat.odd_iff.mpr (by omega)
  change Odd (sig (2^a*m)) at oddSig
  rw [sigmaMul ((Nat.coprime_two_left.mpr mOdd).pow_left a)] at oddSig
  exact oddSigmaSquare m mOdd (Nat.Odd.of_mul_right oddSig)

end EvenChowlaReduction

namespace OMA.R_oeis_a132794_R1_H2_R1

open OMA.S_oeis_a132794 EvenChowlaReduction

/-- The residual totient is divisible by four. -/
def H1 : Prop := ∀ a m b u : ℕ, 1 ≤ a → Odd m → 1 < m →
  ¬ (m.Prime ∧ ∃ c : ℕ, m=2^c+1) →
  Odd u → IsSquare u → (2^a*m).totient=2^b*u →
  let n := 2^a*m
  let s := sig n-n-1
  let L := sig n.totient-n.totient-1
  L%4=0 → s.totient≠L

/-- The residual totient is two modulo four, with a prime-power argument. -/
def H2 : Prop := ∀ a m b u : ℕ, 1 ≤ a → Odd m → 1 < m →
  ¬ (m.Prime ∧ ∃ c : ℕ, m=2^c+1) →
  Odd u → IsSquare u → (2^a*m).totient=2^b*u →
  let n := 2^a*m
  let s := sig n-n-1
  let L := sig n.totient-n.totient-1
  ∀ q j : ℕ, q.Prime → q%4=3 → (s=q^(j+1) ∨ (IsSquare m ∧ s=2*q^(j+1))) →
  q^j*(q-1)≠L

theorem main : H1 → H2 → OMA.R_oeis_a132794_R1.H2 := by
  intro zero two a m apos odd mlarge h
  let n := 2^a*m
  let s := sig n-n-1
  let L := sig n.totient-n.totient-1
  by_cases special : m.Prime ∧ ∃ c : ℕ, m=2^c+1
  · obtain ⟨prime,c,form⟩ := special
    have m3 : 3 ≤ m := by have := Nat.odd_iff.mp odd; omega
    exact fermat_mixed apos prime m3 form h
  obtain ⟨b,u,uOdd,uSquare,uForm⟩ := squareOddPart apos mlarge odd h
  have arg : 4 < s := sigmaArgumentLarge apos mlarge odd
  have th : s.totient=L := by
    change T n at h
    obtain ⟨_,he⟩ := h
    dsimp [s,L]
    omega
  have even := Nat.even_iff.mp (Nat.totient_even (by omega : 2 < s))
  by_cases residue : L%4=0
  · exact zero a m b u apos odd mlarge special uOdd uSquare uForm residue th
  have only : s.totient%4=2 := by omega
  rcases (totient_mod_four_iff s).mp only with four | ⟨q,j,hq,qres,form | form⟩
  · omega
  · apply two a m b u apos odd mlarge special uOdd uSquare uForm q j hq qres (Or.inl form)
    rwa [form,Nat.totient_prime_pow_succ hq] at th
  · have mSquare := squareOddFactor apos mlarge odd (show Even s from ⟨q^(j+1),by rw [form,two_mul]⟩)
    apply two a m b u apos odd mlarge special uOdd uSquare uForm q j hq qres (Or.inr ⟨mSquare,form⟩)
    have oddQ : Odd q := Nat.odd_iff.mpr (by omega)
    rwa [form,Nat.totient_two_mul_of_odd (oddQ.pow),Nat.totient_prime_pow_succ hq] at th

end OMA.R_oeis_a132794_R1_H2_R1
