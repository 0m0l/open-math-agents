import OMAReductions.R_mo_461219_R1
-- Credit: @billylubanski
namespace OMA.R_mo_461219_R1_H2_R1
open Finset
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/reductions/mo-461219.R2.lean#L9-L79 (via LTS Wiki)
theorem block {p N q t m c S : ℕ} (hp : 5 ≤ p)
    (hn : N + 1 = 2 * p ∨ N = 2*p+1) (hodd : Odd N) (hq : q.Prime)
    (hq3 : 3 ≤ q) (ht : 0 < t) (hm : S = t+m) (hs : S = 1 + q*t)
    (hmc : m*c=N) (hcq : ¬q ∣ c) (hd : p ∣ S) : (2*p-1).Prime := by
  have hp0 : 0 < p := by omega
  have hSpos : 0 < S := by omega
  have hpS : p ≤ S := Nat.le_of_dvd hSpos hd
  have hNpos : 0 < N := by omega
  have hmpos : 0 < m := by
    by_contra! h
    simp [show m=0 by omega] at hmc
    omega
  have hcpos : 0 < c := by
    by_contra! h
    simp [show c=0 by omega] at hmc
    omega
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hq3
  have heq : 3*m = 2*S+1+r*t := by nlinarith only [hm,hs,congrArg (· * t) hr]
  have hc1 : c = 1 := by
    by_contra hc1
    have hc3 : 3 ≤ c := by
      by_contra! h
      have h2 : c=2 := by omega
      rcases hodd with ⟨a,ha⟩
      rw [h2,ha] at hmc
      omega
    have hmn : 3*m ≤ N := by nlinarith only [hmc,Nat.mul_le_mul_left m hc3]
    have hrt : r*t=0 := by omega
    have hqexact : q=3 := by rcases Nat.mul_eq_zero.mp hrt with h|h <;> omega
    have hc4 : 4 ≤ c := by
      by_contra! h
      have h3 : c=3 := by omega
      exact hcq (by rw [hqexact,h3])
    have h4 : 4*m ≤ N := by nlinarith only [hmc,Nat.mul_le_mul_left m hc4]
    omega
  rw [hc1,mul_one] at hmc
  obtain ⟨k,hk⟩ := hd
  rcases hn with hn|hn
  · have hSlt : S < 3*p := by omega
    have hklo : 2 ≤ k := by
      by_contra! h
      have := Nat.mul_le_mul_left p (show k ≤ 1 by omega)
      omega
    have hkhi : k < 3 := by
      by_contra! h
      have := Nat.mul_le_mul_left p h
      omega
    have hk2 : k=2 := by omega
    rw [hk2] at hk
    have ht1 : t=1 := by omega
    rw [ht1,mul_one] at hs
    have he : 2*p-1=q := by omega
    rwa [he]
  · have hSlt : S < 4*p := by omega
    have hklo : 3 ≤ k := by
      by_contra! h
      have := Nat.mul_le_mul_left p (show k ≤ 2 by omega)
      omega
    have hkhi : k < 4 := by
      by_contra! h
      have := Nat.mul_le_mul_left p h
      omega
    have hk3 : k=3 := by omega
    rw [hk3] at hk
    have hrt : r*t=2 := by omega
    have ht3 : 3 ≤ t := by omega
    have hr1 : 1 ≤ r := by
      by_contra! h
      simp [show r=0 by omega] at hrt
    have := Nat.mul_le_mul_left t hr1
    nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/reductions/mo-461219.R2.lean#L83-L116 (via LTS Wiki)
theorem neighbor {p N : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hn : N+1=2*p ∨ N=2*p+1) (hodd : Odd N)
    (hd : p ∣ ∑ d ∈ N.divisors, d) : (2*p-1).Prime := by
  have hN : N ≠ 0 := by omega
  rw [Nat.sum_divisors hN] at hd
  obtain ⟨q,hqN,hqS⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  have hq := Nat.prime_of_mem_primeFactors hqN
  have hqd := Nat.dvd_of_mem_primeFactors hqN
  have he := Nat.Prime.factorization_pos_of_dvd hq hN hqd
  have hq3 : 3 ≤ q := by
    by_contra! h
    have hq2 : q = 2 := by have := hq.two_le; omega
    rw [hq2] at hqd
    rcases hqd with ⟨z,hz⟩
    rcases hodd with ⟨a,ha⟩
    omega
  let k := N.factorization q
  let t := ∑ i ∈ Finset.range k, q^i
  let S := ∑ i ∈ Finset.range (k+1), q^i
  have ht : 0 < t := by
    have he0 : 0 ∈ Finset.range k := Finset.mem_range.mpr he
    have h1 := Finset.single_le_sum (f:=fun i => q^i) (fun i _ => Nat.zero_le _) he0
    change 0 < ∑ i ∈ Finset.range k, q^i
    simp only [pow_zero] at h1
    omega
  apply block hp5 hn hodd hq hq3 ht (m:=q^k) (S:=S) (c:=N / (q^k))
  · exact Finset.sum_range_succ _ _
  · dsimp only [S,t]
    rw [Finset.sum_range_succ']
    simp only [pow_zero,pow_succ,← Finset.sum_mul]
    ring
  · exact Nat.ordProj_mul_ordCompl_eq_self N q
  · exact Nat.not_dvd_ordCompl hq hN
  · exact hqS

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/reductions/mo-461219.R3.lean#L34-L49 (via LTS Wiki)
theorem select_block {value prime : ℕ} (positive : 0 < value) (primality : prime.Prime)
    (divides : prime ∣ ∑ d ∈ value.divisors, d) :
    ∃ base exponent rest : ℕ, base.Prime ∧ 0 < exponent ∧ 0 < rest ∧ ¬ base ∣ rest ∧
      rest*base^exponent = value ∧ prime ∣ ∑ index ∈ range (exponent+1), base^index := by
  rw [Nat.sum_divisors positive.ne'] at divides
  obtain ⟨base,inside,block⟩ := primality.prime.exists_mem_finset_dvd divides
  have bp := Nat.prime_of_mem_primeFactors inside
  have exactValue := Nat.ordProj_mul_ordCompl_eq_self value base
  change base^value.factorization base * (value / base^value.factorization base) = value at exactValue
  refine ⟨base,value.factorization base,value / base^value.factorization base,bp,
    bp.factorization_pos_of_dvd positive.ne' (Nat.dvd_of_mem_primeFactors inside),?_,
    Nat.not_dvd_ordCompl bp positive.ne',by simpa [Nat.mul_comm] using exactValue,block⟩
  apply Nat.pos_of_ne_zero
  intro zero
  rw [zero,mul_zero] at exactValue
  omega

private theorem pick {N p : ℕ} (hp : p.Prime) (ho : Odd N)
    (d : p ∣ ∑ i ∈ N.divisors, i) :
    ∃ q m c S t : ℕ, q.Prime ∧ 3 ≤ q ∧ Odd m ∧ Odd c ∧ q ∣ m ∧ ¬q ∣ c ∧
      m*c=N ∧ 0<t ∧ S=t+m ∧ S=1+q*t ∧ p ∣ S ∧
      (∑ i ∈ N.divisors, i) = S * (∑ i ∈ c.divisors, i) := by
  obtain ⟨q,e,c,hq,he,hc,fresh,eq,dv⟩ := select_block ho.pos hp d
  rw [mul_comm] at eq
  have odd := Nat.odd_mul.mp (eq.symm ▸ ho : Odd (q^e*c))
  have div : q ∣ q^e := dvd_pow_self _ he.ne'
  have h3 : 3 ≤ q := by
    have := hq.two_le
    by_contra! h
    have h2 : q = 2 := by omega
    exact (Nat.not_even_iff_odd.mpr odd.1) (even_iff_two_dvd.mpr (h2 ▸ div))
  refine ⟨q,q^e,c,_,∑ i ∈ range e, q^i,hq,h3,odd.1,odd.2,div,fresh,eq,?_,
    sum_range_succ _ _,?_,dv,?_⟩
  · have h := single_le_sum (f := fun i => q^i) (fun i _ => Nat.zero_le _)
      (mem_range.mpr he)
    simp only [pow_zero] at h
    omega
  · rw [sum_range_succ']
    simp only [pow_zero,pow_succ,← sum_mul]
    ring
  · rw [← eq, Nat.Coprime.sum_divisors_mul ((hq.coprime_iff_not_dvd.mpr fresh).pow_left e),
      Nat.sum_divisors_prime_pow hq]

private theorem limit {q m S t a : ℕ} (bound : a ≤ q) (hm : S=t+m) (hs : S=1+q*t) :
    a*S + 1 ≤ a*m + S := by
  nlinarith only [Nat.mul_le_mul_right t bound,congrArg (a * ·) hm,hs]

private theorem smallThree {p N m S t k : ℕ} (hp : 5 ≤ p)
    (hn : N+1=2*p^2 ∨ N=2*p^2+1) (dvd : m ∣ N)
    (hm : S=t+m) (hs : S=1+3*t) (val : S=p*k) (hk : k=1 ∨ k=3) : False := by
  rcases hk with h|h <;> rw [h] at val
  · have he : 2*p+1=3*m := by omega
    have mm : 4 ≤ m := by omega
    have aux : m ∣ 4*p^2-1 := by
      rw [show 4*p^2-1=(2*p+1)*(2*p-1) by
        zify [show 1 ≤ 2*p by omega, show 1 ≤ 4*p^2 by nlinarith]; ring, he]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have big : 25 ≤ p^2 := by nlinarith
    have dn : m ∣ 2*N := dvd_mul_of_dvd_right dvd 2
    rcases hn with h|h
    · rw [show 4*p^2-1=2*N+1 by omega] at aux
      have := Nat.le_of_dvd (by decide : 0 < 1) ((Nat.dvd_add_right dn).mp aux)
      omega
    · rw [show 2*N=4*p^2-1+3 by omega] at dn
      have := Nat.le_of_dvd (by decide : 0 < 3) ((Nat.dvd_add_right aux).mp dn)
      omega
  · omega

private theorem twoBlocks {p N q r m n c S T t u : ℕ} (hp : 5 ≤ p)
    (hn : N+1=2*p^2 ∨ N=2*p^2+1)
    (hq : q.Prime) (hr : r.Prime) (hq3 : 3 ≤ q) (hr3 : 3 ≤ r) (ne : q ≠ r)
    (hm : Odd m) (hn' : Odd n) (hc : Odd c) (eq : m*n*c=N)
    (ht : 0<t) (hu : 0<u) (sm : S=t+m) (tn : T=u+n)
    (sq : S=1+q*t) (tr : T=1+r*u) (ds : p ∣ S) (dt : p ∣ T) : False := by
  have h25 : 25 ≤ p^2 := by nlinarith
  have hq5 : q ≠ 3 → 5 ≤ q := by have := hq.eq_two_or_odd; omega
  have hr5 : r ≠ 3 → 5 ≤ r := by have := hr.eq_two_or_odd; omega
  have bd : 8*(S*T) ≤ 15*(m*n) := by
    by_cases e : q=3
    · have l : 2*S ≤ 3*m := by have := limit hq3 sm sq; omega
      have g : 4*T ≤ 5*n := by have := limit (hr5 (by omega)) tn tr; omega
      nlinarith only [Nat.mul_le_mul l g]
    · have l : 4*S ≤ 5*m := by have := limit (hq5 e) sm sq; omega
      have g : 2*T ≤ 3*n := by have := limit hr3 tn tr; omega
      nlinarith only [Nat.mul_le_mul l g]
  obtain ⟨a,ha⟩ := ds
  obtain ⟨b,hb⟩ := dt
  have hab : S*T=p^2*(a*b) := by rw [ha,hb]; ring
  have pos : 0 < a*b := Nat.pos_of_ne_zero (by
    intro z; rw [z,mul_zero] at hab; rcases Nat.mul_eq_zero.mp hab with h|h <;> omega)
  have b3 : a*b*c ≤ 3 := by
    by_contra! h
    have l := Nat.mul_le_mul_left (p^2) h
    have g := Nat.mul_le_mul_right c bd
    rw [hab] at g
    nlinarith only [l,g,eq,h25,show N ≤ 2*p^2+1 by omega]
  have casesAB : a*b = 1 ∨ a*b = 3 := by
    have pc := hc.pos
    have l := Nat.mul_le_mul_left (a*b) pc
    have e : a*b ≠ 2 := by
      intro e
      rw [e] at hab b3
      have hc1 : c = 1 := by omega
      rw [hc1,mul_one] at eq
      have inc := Nat.mul_le_mul (show m+1 ≤ S by omega) (show n+1 ≤ T by omega)
      nlinarith only [hm.pos,hn'.pos,inc,eq,hab,show 2*p^2 ≤ N+1 by omega]
    omega
  have split : a=1 ∨ a=3 := by
    rcases casesAB with h|h
    · exact Or.inl (Nat.eq_one_of_dvd_one ⟨_,h.symm⟩)
    · exact (show Nat.Prime 3 by decide).eq_one_or_self_of_dvd a ⟨b,h.symm⟩
  have split' : b=1 ∨ b=3 := by
    rw [mul_comm] at casesAB
    rcases casesAB with h|h
    · exact Or.inl (Nat.eq_one_of_dvd_one ⟨_,h.symm⟩)
    · exact (show Nat.Prime 3 by decide).eq_one_or_self_of_dvd b ⟨a,h.symm⟩
  have q5 := hq5 (fun e => smallThree hp hn ⟨n*c,by rw [← mul_assoc,eq]⟩ sm (e ▸ sq) ha split)
  have r5 := hr5 (fun e => smallThree hp hn ⟨m*c,by rw [← mul_assoc,mul_comm n,eq]⟩ tn (e ▸ tr) hb split')
  have sharp : 24*(S*T) ≤ 35*(m*n) := by
    by_cases e : q=5
    · have l : 4*S ≤ 5*m := by have := limit q5 sm sq; omega
      have g : 6*T ≤ 7*n := by have := limit (show 7 ≤ r by have := hr.eq_two_or_odd; omega) tn tr; omega
      nlinarith only [Nat.mul_le_mul l g]
    · have l : 6*S ≤ 7*m := by have := limit (show 7 ≤ q by have := hq.eq_two_or_odd; omega) sm sq; omega
      have g : 4*T ≤ 5*n := by have := limit r5 tn tr; omega
      nlinarith only [Nat.mul_le_mul l g]
  have abc : 3 ≤ a*b*c := by
    rcases casesAB with h|h
    · rw [h,one_mul]
      rw [h,mul_one] at hab
      rcases hc with ⟨v,hv⟩
      by_contra! k
      rw [show c=1 by omega,mul_one] at eq
      have l := Nat.mul_le_mul (show m ≤ S by omega) (show n ≤ T by omega)
      nlinarith only [l,eq,hab,h25,show 2*p^2 ≤ N+1 by omega]
    · rw [h]; have := hc.pos; omega
  rw [hab] at sharp
  nlinarith only [Nat.mul_le_mul_left (p^2) abc,Nat.mul_le_mul_right c sharp,eq,h25,
    show N ≤ 2*p^2+1 by omega]




private theorem eitherSide {p N : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hn : N+1=2*p^2 ∨ N=2*p^2+1) (ho : Odd N)
    (d : p^2 ∣ ∑ i ∈ N.divisors, i) : (2*p^2-1).Prime := by
  obtain ⟨q,m,w,S,t,hq,hq3,hm,hw,_,fresh,eq,ht,sm,sq,ds,fac⟩ :=
    pick hp ho ((dvd_pow_self p (by decide : 2 ≠ 0)).trans d)
  by_cases single : p^2 ∣ S
  · exact block (by nlinarith : 5 ≤ p^2) hn ho hq hq3 ht sm sq eq fresh single
  have rest : p ∣ ∑ i ∈ w.divisors, i := by
    obtain ⟨a,ha⟩ := ds
    rw [fac,ha,mul_assoc,pow_two] at d
    rcases hp.dvd_mul.mp ((Nat.mul_dvd_mul_iff_left hp.pos).mp d) with h|h
    · exact (single (by rw [ha,pow_two]; exact Nat.mul_dvd_mul_left _ h)).elim
    · exact h
  obtain ⟨r,n,c,T,u,hr,hr3,hno,hco,rn,_,eq',hu,tn,tr,dt,_⟩ := pick hp hw rest
  have ne : q ≠ r := fun h => fresh (h.symm ▸ rn.trans (show n ∣ w from ⟨c,eq'.symm⟩))
  exact (twoBlocks h5 hn hq hr hq3 hr3 ne hm hno hco
    (by rw [mul_assoc,eq',eq]) ht hu sm tn sq tr ds dt).elim

private theorem concentrate {p x y : ℕ} (hp : p.Prime) (d : p^3 ∣ x*y) :
    p^2 ∣ x ∨ p^2 ∣ y := by
  have focus (a b : ℕ) (h : p^3 ∣ a*b) (ha : p ∣ a) : p^2 ∣ a ∨ p^2 ∣ b := by
    obtain ⟨k,rfl⟩ := ha
    rw [pow_succ',mul_assoc] at h
    have e := (Nat.mul_dvd_mul_iff_left hp.pos).mp h
    by_cases hk : p ∣ k
    · left; rw [pow_two]; exact Nat.mul_dvd_mul_left _ hk
    · right; exact (hp.coprime_iff_not_dvd.mpr hk).pow_left 2 |>.dvd_of_dvd_mul_left e
  rcases hp.dvd_mul.mp ((dvd_pow_self p (by decide : 3 ≠ 0)).trans d) with h|h
  · exact focus x y d h
  · exact (focus y x (by rwa [mul_comm]) h).symm

private theorem forced {n p : ℕ} (hp : p.Prime) (sq : p^2 ∣ n)
    (h : n * n.totient ∣ (∑ d ∈ (2*n-1).divisors,d) * (∑ d ∈ (2*n+1).divisors,d)) :
    p^2 ∣ (∑ d ∈ (2*n-1).divisors,d) ∨ p^2 ∣ (∑ d ∈ (2*n+1).divisors,d) := by
  have dp : p ∣ (p^2).totient := by
    rw [Nat.totient_prime_pow hp (by decide : 0 < 2)]
    simp
  apply concentrate hp
  apply dvd_trans _ h
  rw [pow_succ]
  exact Nat.mul_dvd_mul sq (dp.trans (Nat.totient_dvd_of_dvd sq))

/-- The conjecture for every square of an odd prime. -/
theorem primeSquare {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p^2)
    (h : p^2 * (p^2).totient ∣
      (∑ d ∈ (2*p^2-1).divisors,d) * (∑ d ∈ (2*p^2+1).divisors,d)) :
    (2*p^2-1).Prime := by
  by_cases h5 : 5 ≤ p
  · rcases forced hp (dvd_refl (p^2)) h with h|h
    · exact eitherSide hp h5 (Or.inl (by omega)) ⟨p^2-1,by omega⟩ h
    · exact eitherSide hp h5 (Or.inr rfl) ⟨p^2,by omega⟩ h
  · interval_cases p <;> norm_num at *

/-- Remaining squarefree composites. -/
def H1 : Prop := ∀ n : ℕ, 7 ≤ n → Odd n → ¬ n.Prime →
    (∀ p : ℕ, p.Prime → ¬ p^2 ∣ n) →
    (n * n.totient ∣ (∑ d ∈ (2*n-1).divisors,d) * (∑ d ∈ (2*n+1).divisors,d)) →
    (2*n-1).Prime

/-- A repeated prime factor with a nontrivial cofactor and a forced square on one side. -/
def H2 : Prop := ∀ p k : ℕ, p.Prime → 2 ≤ k →
    let n := p^2*k
    Odd n → (p^2 ∣ (∑ d ∈ (2*n-1).divisors,d) ∨ p^2 ∣ (∑ d ∈ (2*n+1).divisors,d)) →
    (n * n.totient ∣ (∑ d ∈ (2*n-1).divisors,d) * (∑ d ∈ (2*n+1).divisors,d)) →
    (2*n-1).Prime

theorem main : H1 → H2 → OMA.R_mo_461219_R1.H2 := by
  intro free repeated n h7 odd d
  by_cases prime : n.Prime
  · rcases prime.dvd_mul.mp ((dvd_mul_right n n.totient).trans d) with a|a
    · exact neighbor prime (by omega) (Or.inl (by omega)) ⟨n-1,by omega⟩ a
    · exact neighbor prime (by omega) (Or.inr rfl) ⟨n,by omega⟩ a
  by_cases sq : ∃ p : ℕ, p.Prime ∧ p^2 ∣ n
  · obtain ⟨p,hp,div⟩ := sq
    have f := forced hp div d
    obtain ⟨k,rfl⟩ := div
    by_cases one : k=1
    · rw [one,mul_one] at h7 d ⊢
      exact primeSquare hp h7 d
    · have nz : k ≠ 0 := by intro e; simp [e] at h7
      exact repeated p k hp (by omega) odd f d
  · exact free n h7 odd prime (fun p hp dv => sq ⟨p,hp,dv⟩) d

end OMA.R_mo_461219_R1_H2_R1
