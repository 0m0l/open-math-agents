import OMAReductions.R_oeis_a359505_R1
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card

namespace OMA.InverseTail
open Finset

/-- A fixed pair of cofactors permits at most two common divisors modulo p.
This includes vanishing cofactors and the prime two. -/
theorem two_roots (p i j : Nat) (hp : p.Prime) :
    ((range p).filter (fun q => q^2*i*j ≡ 1 [MOD p])).card ≤ 2 := by
  let : Fact p.Prime := ⟨hp⟩
  let R := (range p).filter (fun q => q^2*i*j ≡ 1 [MOD p])
  change R.card ≤ 2
  rcases R.eq_empty_or_nonempty with empty|⟨r,hr⟩
  · simp [empty]
  have eq {q : Nat} (hq : q∈R) : (q:ZMod p)^2*((i:ZMod p)*j)=1 := by
    have e := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (mem_filter.mp hq).2
    push_cast at e
    simpa only [mul_assoc] using e
  have coef : (i:ZMod p)*j≠0 := by
    intro h
    have e := eq hr
    rw [h,mul_zero] at e
    exact zero_ne_one e
  let vals : Finset (ZMod p) := {(r : ZMod p),-(r : ZMod p)}
  have card : R.card ≤ vals.card := by
    apply Finset.card_le_card_of_injOn (fun q : Nat => (q:ZMod p))
    · intro q hq
      have delta : ((q:ZMod p)^2-(r:ZMod p)^2)*((i:ZMod p)*j)=0 := by
        linear_combination eq hq - eq hr
      have d := (mul_eq_zero.mp delta).resolve_right coef
      have pair : ((q:ZMod p)-r)*(q+r)=0 := by linear_combination d
      change (q:ZMod p) ∈ vals
      simp only [vals,mem_insert,mem_singleton]
      rcases mul_eq_zero.mp pair with minus|plus
      · exact Or.inl (sub_eq_zero.mp minus)
      · exact Or.inr (eq_neg_of_add_eq_zero_left plus)
    · intro a ha b hb he
      have av := ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp ha).1)
      have bv := ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hb).1)
      simpa only [av,bv] using congrArg ZMod.val he
  exact card.trans (by
    simpa [vals] using (Finset.card_insert_le (r:ZMod p) {-(r:ZMod p)}))

/-- There are at most two possible divisors for each ordered pair i,j < T. -/
theorem from_small_cofactors (p T : Nat) (hp : p.Prime) (S : Finset (Nat×Nat))
    (factor : ∀ z∈S, ∃ q i j : Nat,
      q < p ∧ i < T ∧ j < T ∧ z=(q*i,q*j) ∧ q^2*i*j ≡ 1 [MOD p]) :
    S.card ≤ 2*T^2 := by
  classical
  let base := (range T) ×ˢ (range T)
  let fiber := fun z : Nat×Nat =>
    ((range p).filter fun q => q^2*z.1*z.2 ≡ 1 [MOD p]).image (fun q => (q*z.1,q*z.2))
  have subs : S ⊆ base.biUnion fiber := by
    intro z hz
    obtain ⟨q,i,j,hq,hi,hj,rfl,con⟩ := factor z hz
    refine mem_biUnion.mpr ⟨(i,j),mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩,?_⟩
    exact mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_range.mpr hq,con⟩,rfl⟩
  have each (z : Nat×Nat) : (fiber z).card ≤ 2 :=
    Finset.card_image_le.trans (two_roots p z.1 z.2 hp)
  calc
    S.card ≤ (base.biUnion fiber).card := Finset.card_le_card subs
    _ ≤ ∑ z∈base, (fiber z).card := Finset.card_biUnion_le
    _ ≤ ∑ _z∈base, 2 := Finset.sum_le_sum (fun z _ => each z)
    _ = 2*T^2 := by simp [base,pow_two];ring

/-- Count all ordered inverse pairs carrying some large common divisor.
Primality of that divisor is unnecessary. -/
theorem large_shared_divisor (p T : Nat) (hp : p.Prime) (S : Finset (Nat×Nat))
    (hS : ∀ z∈S, 0 < z.1 ∧ z.1 < p ∧ z.2 < p ∧ z.1*z.2 ≡ 1 [MOD p] ∧
      ∃ q : Nat, q∣z.1 ∧ q∣z.2 ∧ p ≤ q*T) :
    S.card ≤ 2*T^2 := by
  apply from_small_cofactors p T hp S
  intro z hz
  obtain ⟨ha,ap,bp,mod, q,⟨i,ai⟩,⟨j,bj⟩,qbig⟩ := hS z hz
  have qp : q < p := lt_of_le_of_lt (Nat.le_of_dvd ha ⟨i,ai⟩) ap
  have it : i < T := by
    apply Nat.lt_of_mul_lt_mul_left (a:=q)
    omega
  have jt : j < T := by
    apply Nat.lt_of_mul_lt_mul_left (a:=q)
    omega
  refine ⟨q,i,j,qp,it,jt,Prod.ext ai bj,?_⟩
  rwa [ai,bj,show q*i*(q*j)=q^2*i*j by ring] at mod

end OMA.InverseTail

namespace OMA.SquarefreeInverse
open Finset

private lemma prime_power_estimate (p e : ℕ) (hp : p.Prime) :
    (e+1)^4 ≤ ((if p=2 then 41 else 1)*(if p=3 then 10 else 1)*
      (if p=5 then 4 else 1)*(if p=7 then 3 else 1)*(if p=11 then 2 else 1)*
      (if p=13 then 2 else 1))*p^e := by
  let L := (if p=2 then 41 else 1)*(if p=3 then 10 else 1)*
      (if p=5 then 4 else 1)*(if p=7 then 3 else 1)*(if p=11 then 2 else 1)*
      (if p=13 then 2 else 1)
  change (e+1)^4 ≤ L*p^e
  induction e with
  | zero => dsimp [L]; split <;> split <;> split <;> split <;> split <;> split <;> decide
  | succ e ih =>
    by_cases he : 5 ≤ e
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le he
      have ratio : (5+t+1+1)^4 ≤ 2*(5+t+1)^4 := by ring_nf; omega
      have h := Nat.mul_le_mul_left ((5+t+1)^4) hp.two_le
      rw [pow_succ p, ←Nat.mul_assoc]
      exact ratio.trans ((by simpa [Nat.mul_comm] using h : 2*(5+t+1)^4 ≤ (5+t+1)^4*p).trans (Nat.mul_le_mul_right p ih))
    · by_cases hbig : 16 ≤ p
      · have bound : e+1+1 ≤ 2*(e+1) := by omega
        have pow4 := Nat.pow_le_pow_left bound 4
        rw [Nat.mul_pow] at pow4
        rw [pow_succ p, ←Nat.mul_assoc]
        exact pow4.trans (by calc
          2^4*(e+1)^4 = (e+1)^4*16 := by ring
          _ ≤ (L*p^e)*p := Nat.mul_le_mul ih hbig)
      · have a := hp.two_le
        have ee : e ≤ 4 := by omega
        have pp : p ≤ 15 := by omega
        dsimp [L]
        interval_cases e <;> interval_cases p <;> first | decide | exfalso; revert hp; decide

/-- A uniform explicit divisor bound, including n = 1. -/
theorem divisor_fourth_bound (n : ℕ) (hn : 0 < n) : n.divisors.card^4 ≤ 19680*n := by
  let L := fun p : ℕ => (if p=2 then 41 else 1)*(if p=3 then 10 else 1)*
      (if p=5 then 4 else 1)*(if p=7 then 3 else 1)*(if p=11 then 2 else 1)*
      (if p=13 then 2 else 1)
  have prodL : n.primeFactors.prod L ≤ 19680 := by
    dsimp [L]
    simp only [Finset.prod_mul_distrib,Finset.prod_ite_eq']
    split <;> split <;> split <;> split <;> split <;> split <;> decide
  rw [Nat.card_divisors hn.ne', ←Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, L p*p^(n.factorization p) :=
      Finset.prod_le_prod' fun p h => prime_power_estimate _ _ (Nat.prime_of_mem_primeFactors h)
    _ = n.primeFactors.prod L * n := by rw [Finset.prod_mul_distrib]; exact congrArg (n.primeFactors.prod L * ·) (Nat.prod_primeFactors_pow_factorization hn.ne').symm
    _ ≤ _ := Nat.mul_le_mul_right _ prodL

end OMA.SquarefreeInverse

namespace OMA.SquarefreeInverse

/-- A floor tenth root of a modulus in the large-prime range gives a
one-percent relative bound after raising it back to the tenth power. -/
theorem modulus_cap {H p : ℕ} (large : 65536 ≤ H) (hi : p < (H+1)^10) :
    p*100 ≤ 101*H^10 := by
  have base : 2000*(H+1) ≤ 2001*H := by omega
  have hx := Nat.pow_le_pow_left base 10
  rw [Nat.mul_pow, Nat.mul_pow] at hx
  norm_num1 at hx
  omega

theorem medium_q_lower {H p q : ℕ} (lo : H^10 ≤ p) (med : p^2 < (16*q)^5) :
    H^4 < 16*q := by
  by_contra! neg
  have h := (Nat.pow_le_pow_left neg 5).trans (show (H^4)^5 ≤ p^2 from
    (show (H^4)^5 = (H^10)^2 by ring) ▸ Nat.pow_le_pow_left lo 2)
  omega

/-- Each cofactor product in a medium-prime fiber has at most 50 H³
ordered positive factorizations. -/
theorem medium_divisor_cap {H p q n : ℕ} (large : 65536 ≤ H) (lo : H^10 ≤ p)
    (hi : p < (H+1)^10) (med : p^2 < (16*q)^5) (pos : 0 < n)
    (bound : n*q^2 < p^2) : n.divisors.card ≤ 50*H^3 := by
  have cap := modulus_cap large hi
  have cap2 := Nat.pow_le_pow_left cap 2
  have small := Nat.pow_le_pow_left (medium_q_lower lo med).le 2
  have times := Nat.mul_le_mul_left n small
  have aux : n * H^8 ≤ 262 * H^20 := by nlinarith only [cap2,times,bound]
  have nh : n ≤ 262*H^12 := by
    apply Nat.le_of_mul_le_mul_right (c := H^8) _ (by positivity)
    calc
        n * H^8 ≤ 262 * H^20 := aux
        _ = 262 * H^12 * H^8 := by ring
  have four := (divisor_fourth_bound n pos).trans (Nat.mul_le_mul_left 19680 nh)
  by_contra! ng
  have gt := Nat.pow_lt_pow_left ng (by decide : 4 ≠ 0)
  have hn0 : 0 ≤ H^12 := Nat.zero_le _
  nlinarith only [gt,four,hn0]

theorem medium_q_cap {H p q : ℕ} (large : 65536 ≤ H) (lo : H^10 ≤ p)
    (hi : p < (H+1)^10) (med : q*(p.sqrt/128) < p) : q < 260*H^5 := by
  have cap := modulus_cap large hi
  have root : H^5 ≤ p.sqrt := Nat.le_sqrt'.mpr (by calc
    (H^5)^2 = H^10 := by ring
    _ ≤ p := lo)
  have thick : 256 ≤ H^5 := by
    exact (by decide : 256 ≤ (65536:ℕ)^5).trans (Nat.pow_le_pow_left large 5)
  have trunc : H^5 ≤ 256*(p.sqrt/128) := by omega
  have prod := Nat.mul_le_mul_left q trunc
  by_contra! neg
  have larger := Nat.mul_le_mul_right (H^5) neg
  nlinarith only [prod,med,cap,larger]

end OMA.SquarefreeInverse

namespace OMA.InverseTail
open Finset

/-- For a fixed common prime q, there are few distinct products of the two
cofactors: they occupy a single residue modulo p. For each cofactor product,
its first factor identifies the pair and is drawn from the positive divisors. -/
theorem fixed_q (p q F : ℕ) (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
    (bound : ∀ i j : ℕ, 0 < i → 0 < j → q*i < p → q*j < p → (i*j).divisors.card ≤ F) :
    ((((Ico 2 p) ×ˢ (Ico 2 p)).filter fun z =>
      z.1*z.2 ≡ 1 [MOD p] ∧ q∣z.1 ∧ q∣z.2).card) ≤ F*(p/(q*q)+1) := by
  classical
  let S := ((Ico 2 p) ×ˢ (Ico 2 p)).filter fun z =>
    z.1*z.2 ≡ 1 [MOD p] ∧ q∣z.1 ∧ q∣z.2
  let n := fun z : ℕ×ℕ => (z.1/q)*(z.2/q)
  let prodset := S.image n
  have gcd1 : p.gcd (q*q)=1 :=
    (Nat.coprime_primes hp hq |>.mpr hqp.ne').mul_right
      ((Nat.coprime_primes hp hq).mpr hqp.ne')
  have props (z : ℕ×ℕ) (hz : z∈S) :
      q*(z.1/q)=z.1 ∧ q*(z.2/q)=z.2 ∧ 0 < z.1/q ∧ 0 < z.2/q ∧
      z.1 < p ∧ z.2 < p ∧ (q*q)*(n z) ≡ 1 [MOD p] := by
    obtain ⟨hb,he,dl,dr⟩ := mem_filter.mp hz
    obtain ⟨ha,hb⟩ := mem_product.mp hb
    obtain ⟨la,ua⟩ := mem_Ico.mp ha
    obtain ⟨lb,ub⟩ := mem_Ico.mp hb
    have al := Nat.mul_div_cancel' dl
    have bl := Nat.mul_div_cancel' dr
    refine ⟨al,bl,?_,?_,ua,ub,?_⟩
    · by_contra! h
      simp [Nat.le_zero.mp h] at al
      omega
    · by_contra! h
      simp [Nat.le_zero.mp h] at bl
      omega
    · have fac : (q*q)*(n z) = z.1*z.2 := by
        calc
          _ = (q*(z.1/q))*(q*(z.2/q)) := by dsimp [n]; ring
          _ = _ := by rw [al,bl]
      rw [fac]
      exact he
  have products : prodset.card ≤ p/(q*q)+1 := by
    have le : prodset.card ≤ (range (p/(q*q)+1)).card := by
      apply card_le_card_of_injOn (fun h : ℕ => h/p)
      · intro s hs
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hs
        obtain ⟨al,bl,_,_,ap,bp,_⟩ := props z hz
        apply mem_range.mpr
        apply Nat.lt_succ_of_le
        apply (Nat.le_div_iff_mul_le (Nat.mul_pos hq.pos hq.pos)).mpr
        apply Nat.le_of_mul_le_mul_right (c:=p)
        · calc
            (n z / p * (q*q))*p = ((n z/p)*p)*(q*q) := by ring
            _ ≤ n z*(q*q) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
            _ = (q*(z.1/q))*(q*(z.2/q)) := by dsimp [n]; ring
            _ ≤ p*p := by rw [al,bl]; exact Nat.mul_le_mul ap.le bp.le
        · exact hp.pos
      · intro s hs t ht eq
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
        obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
        have hx' := (props x hx).2.2.2.2.2.2
        have hy' := (props y hy).2.2.2.2.2.2
        have er := Nat.ModEq.cancel_left_of_coprime gcd1 (hx'.trans hy'.symm)
        have ax := Nat.div_add_mod (n x) p
        have ay := Nat.div_add_mod (n y) p
        change n x % p = n y % p at er
        change n x / p = n y / p at eq
        rw [eq,er] at ax
        omega
    simpa using le
  have fiber (s : ℕ) (hs : s∈prodset) : (S.filter fun z => n z=s).card ≤ F := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
    obtain ⟨av,bv,vpos,wpos,vp,wp,_⟩ := props v hv
    apply le_trans _ (bound (v.1/q) (v.2/q) vpos wpos (by rwa [av]) (by rwa [bv]))
    apply card_le_card_of_injOn (fun z : ℕ×ℕ => z.1/q)
    · intro z hz
      obtain ⟨_,he⟩ := mem_filter.mp hz
      apply Nat.mem_divisors.mpr
      refine ⟨?_,(Nat.mul_pos vpos wpos).ne'⟩
      change z.1/q ∣ n v
      rw [←he]
      exact dvd_mul_right _ _
    · intro x hx y hy eq
      obtain ⟨sx,ex⟩ := mem_filter.mp hx
      obtain ⟨sy,ey⟩ := mem_filter.mp hy
      obtain ⟨ax,bx,xpos,_⟩ := props x sx
      obtain ⟨ay,byy,_,_⟩ := props y sy
      have exy := ex.trans ey.symm
      change (x.1/q)*(x.2/q)=(y.1/q)*(y.2/q) at exy
      change x.1/q=y.1/q at eq
      rw [←eq] at exy
      have eq2 := Nat.eq_of_mul_eq_mul_left xpos exy
      apply Prod.ext
      · rw [←ax,←ay,eq]
      · rw [←bx,←byy,eq2]
  change S.card ≤ _
  calc
    _ = ∑ s∈prodset, (S.filter fun z => n z=s).card := card_eq_sum_card_image n S
    _ ≤ ∑ _s∈prodset,F := sum_le_sum fiber
    _ = F*prodset.card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ products

/-- A uniform divisor bound up to the cofactor-product cutoff suffices. -/
theorem fixed_q_of_cutoff (p q F : ℕ) (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
    (bound : ∀ n : ℕ, 0 < n → n*q^2 < p^2 → n.divisors.card ≤ F) :
    ((((Ico 2 p) ×ˢ (Ico 2 p)).filter fun z =>
      z.1*z.2 ≡ 1 [MOD p] ∧ q∣z.1 ∧ q∣z.2).card) ≤ F*(p/(q*q)+1) := by
  apply fixed_q p q F hp hq hqp
  intro i j hi hj ha hb
  apply bound (i*j) (Nat.mul_pos hi hj)
  calc
    (i*j)*q^2 = (q*i)*(q*j) := by ring
    _ < p*p := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ha (Nat.mul_pos hq.pos hj)) (Nat.mul_le_mul_left _ hb.le)
    _ = p^2 := (sq p).symm

end OMA.InverseTail

namespace OMA.InverseTail

theorem tenth_root_bounds (p : Nat) (large : 2^160 ≤ p) :
    ∃ H : Nat, 65536 ≤ H ∧ H^10 ≤ p ∧ p < (H+1)^10 := by
  let H := Nat.findGreatest (fun n => n^10 ≤ p) p
  have h₀ : 65536^10 ≤ p := large
  have h₁ : 65536 ≤ p := by omega
  have hH : 65536 ≤ H := Nat.le_findGreatest h₁ h₀
  have lo : H^10 ≤ p := Nat.findGreatest_spec (P := fun n => n^10 ≤ p) h₁ h₀
  refine ⟨H,hH,lo,?_⟩
  by_contra! neg
  have powle : H+1 ≤ (H+1)^10 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega : 0 < H+1) (by decide : 1 ≤ 10)
  have hp : H+1 ≤ p := powle.trans neg
  exact Nat.findGreatest_is_greatest (P := fun n => n^10 ≤ p) (by change H < H+1;omega) hp neg

end OMA.InverseTail

namespace OMA.InverseTail
open Finset

/-- Four times the odd reciprocal-square summand is bounded by consecutive
quotients' difference, with no rounding loss. -/
theorem odd_quotient_step (p u : Nat) (hu : 0 < u) :
    4*(p/((2*u+1)*(2*u+1)))+p/(u+1) ≤ p/u := by
  let k := p/((2*u+1)*(2*u+1))
  let d := p/(u+1)
  change 4*k+d ≤ p/u
  have fac : 4*k*u ≤ d := by
    apply (Nat.le_div_iff_mul_le (Nat.zero_lt_succ _)).mpr
    calc
      4*k*u*(u+1) ≤ 4*k*u*(u+1)+k := Nat.le_add_right ..
      _ = k*((2*u+1)*(2*u+1)) := by ring
      _ ≤ p := Nat.div_mul_le_self .. 
  apply (Nat.le_div_iff_mul_le hu).mpr
  calc
    (4*k+d)*u = 4*k*u+d*u := Nat.add_mul ..
    _ ≤ d+d*u := Nat.add_le_add_right fac _
    _ = d*(u+1) := by ring
    _ ≤ p := Nat.div_mul_le_self ..

theorem odd_quotient_sum (p A L : Nat) (hA : 0 < A) :
    4*(∑ i ∈ range L, (p/((2*(A+i)+1)*(2*(A+i)+1))+1))+p/(A+L)
      ≤ p/A+4*L := by
  induction L with
  | zero => simp
  | succ L ih =>
    have step := odd_quotient_step p (A+L) (by omega)
    rw [sum_range_succ]
    change 4*((∑ i ∈ range L, (p/((2*(A+i)+1)*(2*(A+i)+1))+1))+
      (p/((2*(A+L)+1)*(2*(A+L)+1))+1))+p/(A+L+1) ≤ p/A+4*(L+1)
    omega

/-- For cutoff H^4/33, the summed cardinal majorant of the medium-prime
fibers is less than p/100. -/
theorem medium_sum_bound (p H : Nat) (large : 65536 ≤ H) (lo : H^10 ≤ p)
    (hi : 100*p ≤ 101*H^10) :
    let A := H^4/33
    let L := 300*H^5
    100*(∑ i ∈ range L, 50*H^3*(p/((2*(A+i)+1)*(2*(A+i)+1))+1)) ≤ p := by
  let A := H^4/33
  let L := 300*H^5
  change 100*(∑ i ∈ range L, 50*H^3*(p/((2*(A+i)+1)*(2*(A+i)+1))+1)) ≤ p
  have h4 : 65536^4 ≤ H^4 := Nat.pow_le_pow_left large _
  have Ap : 0 < A := by dsimp [A];omega
  have A4 : H^4 ≤ 34*A := by dsimp [A];omega
  have H6a := Nat.mul_le_mul_right (H^6) A4
  have divb : p/A ≤ 36*H^6 := by
    apply Nat.div_le_of_le_mul
    nlinarith only [hi, H6a]
  have tel := odd_quotient_sum p A L Ap
  let s := ∑ i ∈ range L, (p/((2*(A+i)+1)*(2*(A+i)+1))+1)
  change 4*s + p/(A+L) ≤ p/A+4*L at tel
  have bounds : 4*s ≤ 36*H^6+1200*H^5 := by
    have e := (Nat.le_add_right (4*s) (p/(A+L))).trans (tel.trans (Nat.add_le_add_right divb (4*L)))
    simpa only [L, ←Nat.mul_assoc] using e
  rw [←Finset.mul_sum]
  change 100*(50*H^3*s) ≤ p
  have sw := Nat.mul_le_mul_left (1250*H^3) bounds
  have growth : 45000*H^9+1500000*H^8 ≤ H^10 := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le large
    ring_nf
    omega
  nlinarith only [sw,growth,lo]

end OMA.InverseTail

namespace OMA.InverseTail
open Finset OMA.InverseTail OMA.SquarefreeInverse
open scoped Classical

theorem medium_bad_card (p : ℕ) (hp : p.Prime) (large : 2^160 ≤ p) :
    100*((((Ico 2 p) ×ˢ (Ico 2 p)).filter fun z : ℕ×ℕ => z.1*z.2 ≡ 1 [MOD p] ∧
      ∃ q : ℕ, q.Prime ∧ p^2 < (16*q)^5 ∧ q*(p.sqrt/128) < p ∧ q∣z.1 ∧ q∣z.2).card) ≤ p := by
  classical
  obtain ⟨H,hH,low,high⟩ := tenth_root_bounds p large
  let A := H^4/33
  let L := 300*H^5
  let Q := fun i : ℕ => 2*(A+i)+1
  let box := (Ico 2 p) ×ˢ (Ico 2 p)
  let F := fun i : ℕ => box.filter fun z : ℕ×ℕ =>
    z.1*z.2 ≡ 1 [MOD p] ∧ Q i∣z.1 ∧ Q i∣z.2
  let J := (range L).filter fun i => (Q i).Prime ∧ Q i < p ∧ p^2 < (16*Q i)^5
  let S := box.filter fun z : ℕ×ℕ => z.1*z.2 ≡ 1 [MOD p] ∧
    ∃ q : ℕ, q.Prime ∧ p^2 < (16*q)^5 ∧ q*(p.sqrt/128) < p ∧ q∣z.1 ∧ q∣z.2
  change 100*S.card ≤ p
  have cover : S ⊆ J.biUnion F := by
    intro z hz
    obtain ⟨inbox,mod,q,hq,med,cap,qa,qb⟩ := mem_filter.mp hz
    obtain ⟨za,zb⟩ := mem_product.mp inbox
    obtain ⟨pa,ap⟩ := mem_Ico.mp za
    have qp := (Nat.le_of_dvd (by omega : 0 < z.1) qa).trans_lt ap
    have lower := medium_q_lower low med
    have upper := medium_q_cap hH low high cap
    have h4 : 65536^4 ≤ H^4 := Nat.pow_le_pow_left hH _
    have odd : q%2=1 := hq.eq_two_or_odd.resolve_left (by omega)
    let i := q/2-A
    have repr : Q i=q := by dsimp [Q,i,A];omega
    have ir : i < L := by dsimp [i,L];omega
    apply mem_biUnion.mpr
    refine ⟨i,mem_filter.mpr ⟨mem_range.mpr ir,?_⟩,mem_filter.mpr ⟨inbox,?_⟩⟩
    · exact repr.symm ▸ ⟨hq,qp,med⟩
    · exact repr.symm ▸ ⟨mod,qa,qb⟩
  have each (i : ℕ) (hi : i∈J) :
      (F i).card ≤ 50*H^3*(p/(Q i*Q i)+1) := by
    obtain ⟨_,prime,qp,med⟩ := mem_filter.mp hi
    exact fixed_q_of_cutoff p (Q i) (50*H^3) hp prime qp
      (fun n hn nb => medium_divisor_cap hH low high med hn nb)
  have total : S.card ≤ ∑ i ∈ range L, 50*H^3*(p/(Q i*Q i)+1) := calc
    S.card ≤ (J.biUnion F).card := card_le_card cover
    _ ≤ ∑ i ∈ J, (F i).card := card_biUnion_le
    _ ≤ ∑ i ∈ J, 50*H^3*(p/(Q i*Q i)+1) := sum_le_sum each
    _ ≤ _ := sum_le_sum_of_subset (filter_subset ..)
  exact (Nat.mul_le_mul_left 100 total).trans
    (medium_sum_bound p H hH low (by simpa only [Nat.mul_comm p 100] using modulus_cap hH high))

end OMA.InverseTail

namespace OMA.R_oeis_a359505_R1_H2_R1
open Finset
open scoped Classical

/-- The bounded interval left after the explicit large-prime argument. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 65536 < p → p < 2^160 → ¬ Squarefree (p+1) →
  ∃ w : ℕ, 1 < w ∧ w ≤ p*p ∧ p ∣ w-1 ∧ Squarefree w ∧ ∀ q ∈ w.primeFactors, q < p

/-- Pairs surviving the sieve for square coordinates and small common primes. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 2^160 ≤ p →
  let box := (Ico 2 p) ×ˢ (Ico 2 p)
  p ≤ 24 * (box.filter fun z => z.1*z.2 ≡ 1 [MOD p] ∧
    Squarefree z.1 ∧ Squarefree z.2 ∧
    ∀ q : ℕ, q.Prime → (16*q)^5 ≤ p^2 → q ∣ z.1 → ¬ q ∣ z.2).card

/-- Construct the required witness from the bounded interval and the lower bound
for squarefree-coordinate pairs. The medium and large common-prime estimates
are proved in this file. -/
theorem main : H1 → H2 → OMA.R_oeis_a359505_R1.H2 := by
  intro finite many p hp lo nonsq
  by_cases h : p < 2^160
  · exact finite p hp lo h nonsq
  have big : 2^160 ≤ p := by omega
  let box := (Ico 2 p) ×ˢ (Ico 2 p)
  let T := p.sqrt / 128
  let A := box.filter fun z => z.1*z.2 ≡ 1 [MOD p] ∧ Squarefree z.1 ∧ Squarefree z.2 ∧
    ∀ q : ℕ, q.Prime → (16*q)^5 ≤ p^2 → q ∣ z.1 → ¬ q ∣ z.2
  let B := box.filter fun z => z.1*z.2 ≡ 1 [MOD p] ∧
    ∃ q : ℕ, q.Prime ∧ p^2 < (16*q)^5 ∧ q*T < p ∧ q ∣ z.1 ∧ q ∣ z.2
  let C := box.filter fun z => z.1*z.2 ≡ 1 [MOD p] ∧
    ∃ q : ℕ, q ∣ z.1 ∧ q ∣ z.2 ∧ p ≤ q*T
  have ha : p ≤ 24*A.card := many _ hp big
  have hb : 100*B.card ≤ p := OMA.InverseTail.medium_bad_card _ hp big
  have hc : C.card ≤ 2*T^2 := by
    apply OMA.InverseTail.large_shared_divisor p T hp
    intro z hz
    obtain ⟨hb,hm,hex⟩ := mem_filter.mp hz
    obtain ⟨h1,h2⟩ := mem_product.mp hb
    obtain ⟨h1l,h1u⟩ := mem_Ico.mp h1
    exact ⟨by omega,h1u,(mem_Ico.mp h2).2,hm,hex⟩
  have ts : 128*T ≤ p.sqrt := Nat.mul_div_le p.sqrt 128
  have tss := (Nat.pow_le_pow_left ts 2).trans (by simpa [pow_two] using Nat.sqrt_le p)
  rw [Nat.mul_pow] at tss
  norm_num at tss
  have sep : ¬ A ⊆ B ∪ C := by
    intro sub
    have card := (card_le_card sub).trans (card_union_le B C)
    omega
  obtain ⟨z,hz,away⟩ := Finset.not_subset.mp sep
  obtain ⟨hbox,hm,sa,sb,small⟩ := mem_filter.mp hz
  obtain ⟨h1,h2⟩ := mem_product.mp hbox
  obtain ⟨la,ua⟩ := mem_Ico.mp h1
  obtain ⟨lb,ub⟩ := mem_Ico.mp h2
  have cop : Nat.Coprime z.1 z.2 := by
    apply Nat.coprime_of_dvd
    intro q prime da db
    by_cases litt : (16*q)^5 ≤ p^2
    · exact small q prime litt da db
    by_cases med : q*T < p
    · exact away (mem_union_left _ (mem_filter.mpr ⟨hbox,hm,q,prime,by omega,med,da,db⟩))
    · exact away (mem_union_right _ (mem_filter.mpr ⟨hbox,hm,q,da,db,by omega⟩))
  refine ⟨z.1*z.2,by nlinarith, Nat.mul_le_mul ua.le ub.le,hm.symm.dvd',
    (Nat.squarefree_mul cop).mpr ⟨sa,sb⟩,?_⟩
  intro q hq
  obtain ⟨prime,div,_⟩ := Nat.mem_primeFactors.mp hq
  rcases prime.dvd_mul.mp div with da|db
  · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) da) ua
  · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) db) ub

end OMA.R_oeis_a359505_R1_H2_R1
