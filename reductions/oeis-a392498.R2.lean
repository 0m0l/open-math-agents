import OMAStatements.S_oeis_a392498

-- Reduction oeis-a392498.R2 of A392498: Numbers k > 1 with the smallest prime divisor p, where the sum of divisors d in the range 1 < d < k/p is less than k/p.
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a392498_R2

-- Sparse equivalence and Euler form from @jh005479-sudo in R1, following
-- @perturbedmuffin. Generalized cofactor identities and a direct reconstruction test.
open OMA.S_oeis_a392498


/-- The largest proper divisor of a composite n is n divided by its least prime factor. -/
theorem largest_proper {n : ℕ} (big : 1 < n) (comp : ¬ n.Prime) :
    1 < n/n.minFac ∧ n/n.minFac ∈ n.properDivisors ∧
    ∀ d ∈ n.properDivisors, d ≤ n/n.minFac := by
  have pp := Nat.minFac_prime big.ne'
  have div := Nat.minFac_dvd n
  have eq := Nat.div_mul_cancel div
  have pos := Nat.div_pos (Nat.le_of_dvd (by omega) div) pp.pos
  have lt : n/n.minFac < n := Nat.div_lt_self (by omega) pp.one_lt
  refine ⟨?_,Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd div,lt⟩,?_⟩
  · by_contra! small
    have e : n/n.minFac=1 := by omega
    rw [e,one_mul] at eq
    exact comp (eq ▸ pp)
  · intro d hd
    have ⟨dn,dl⟩ := Nat.mem_properDivisors.mp hd
    have deq := Nat.div_mul_cancel dn
    have d2 : 2 ≤ n/d := by
      by_contra! small
      interval_cases h : n/d <;> simp [h] at deq <;> omega
    have low := Nat.minFac_le_of_dvd d2 (Nat.div_dvd_of_dvd dn)
    apply (Nat.le_div_iff_mul_le pp.pos).mpr
    simpa only [Nat.mul_comm d n.minFac,deq] using Nat.mul_le_mul_right d low

/-- The interior divisor sum plus the two discarded endpoints exactly
recovers the sum of all proper divisors. -/
theorem interior_sum {n : ℕ} (big : 1 < n) (comp : ¬ n.Prime) :
    (∑ d ∈ n.divisors.filter (fun d => 1 < d ∧ d < n/n.minFac), d) + n/n.minFac + 1 =
        ∑ d ∈ n.properDivisors, d := by
  classical
  let S := n.divisors.filter (fun d => 1 < d ∧ d < n/n.minFac)
  have ⟨lb,mem,bound⟩ := largest_proper big comp
  have lt := (Nat.mem_properDivisors.mp mem).2
  have eq : n.properDivisors = insert 1 (insert (n/n.minFac) S) := by
    ext x
    simp only [Finset.mem_insert]
    constructor
    · intro hx
      have dx := (Nat.mem_properDivisors.mp hx).1
      have xp := Nat.pos_of_dvd_of_pos dx (by omega : 0 < n)
      have b := bound x hx
      by_cases o : x=1
      · exact Or.inl o
      by_cases top : x=n/n.minFac
      · exact Or.inr (Or.inl top)
      exact Or.inr (Or.inr (Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨dx,by omega⟩,by omega,by omega⟩))
    · rintro (rfl | rfl | hx)
      · exact Nat.mem_properDivisors.mpr ⟨one_dvd _,big⟩
      · exact mem
      · have ⟨d,_,b⟩ := Finset.mem_filter.mp hx
        exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mem_divisors d,b.trans lt⟩
  have hn : n/n.minFac ∉ S := by simp [S]
  have h1 : 1 ∉ insert (n/n.minFac) S := by simp [S,show 1 ≠ n/n.minFac by omega]
  rw [eq,Finset.sum_insert h1,Finset.sum_insert hn]
  change (∑ x ∈ S,x) + _ + 1 = 1 + (_ + ∑ x ∈ S,x)
  omega

theorem perfect_composite {n : ℕ} (h : Nat.Perfect n) : 1 < n ∧ ¬ n.Prime := by
  have ⟨hs,hpos⟩ := h
  have big : 1 < n := by
    by_contra! low
    have eq : n=1 := by omega
    simpa [eq] using hs
  refine ⟨big,fun hp => ?_⟩
  rw [hp.properDivisors] at hs
  simp only [Finset.sum_singleton] at hs
  omega

theorem sparse_threshold {n : ℕ} (big : 1 < n) (comp : ¬ n.Prime) :
    IsSparse n ↔ (∑ d ∈ n.properDivisors, d) ≤ 2*(n/n.minFac) := by
  have eq := interior_sum big comp
  simp only [IsSparse, big, comp, not_false_eq_true, true_and]
  omega

theorem perfect_sparse_iff_even {n : ℕ} (h : Nat.Perfect n) : IsSparse n ↔ Even n := by
  have ⟨big, comp⟩ := perfect_composite h
  rw [sparse_threshold big comp,h.1,even_iff_two_dvd,←Nat.minFac_eq_two_iff]
  have L := (largest_proper big comp).1
  have pp := (Nat.minFac_prime big.ne').two_le
  have eq := Nat.div_mul_cancel (Nat.minFac_dvd n)
  constructor
  · intro small
    by_contra! ne
    have bound := Nat.mul_le_mul_left (n/n.minFac) (show 3 ≤ n.minFac by omega)
    rw [eq] at bound
    omega
  · intro two
    nth_rw 1 [←eq]
    rw [two]
    omega

theorem conjecture_iff_no_odd_perfect : (type_of% @OMA.S_oeis_a392498.main) ↔
    ¬ ∃ n : ℕ, Nat.Perfect n ∧ Odd n := by
  constructor
  · rintro all ⟨n,h,odd⟩
    exact (Nat.not_even_iff_odd.mpr odd) ((perfect_sparse_iff_even h).mp (all n h))
  · intro no n h
    exact (perfect_sparse_iff_even h).mpr (by
      by_contra ne
      exact no ⟨n,h,Nat.not_even_iff_odd.mp ne⟩)



theorem geometric_mod {p m : ℕ} (h : p ≡ 1 [MOD m]) (k : ℕ) :
    (∑ j ∈ Finset.range k, p^j) ≡ k [MOD m] := by
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    simpa using ih.add (h.pow k)

theorem paired_geometric_dvd (p t : ℕ) : p+1 ∣ ∑ j ∈ Finset.range (2*t), p^j := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ]
    have eq : p^(2*t) + p^(2*t+1) = (p+1)*p^(2*t) := by rw [pow_succ]; ring
    rw [Nat.add_assoc,eq]
    exact dvd_add ih (dvd_mul_right _ _)

theorem euler_shape {n : ℕ} (perfect : Nat.Perfect n) (odd : Odd n) :
    ∃ q e b : ℕ, q.Prime ∧ q%4=1 ∧ e%4=1 ∧ n=q^e*b^2 ∧
      ¬ q ∣ b ∧ q+1 ∣ 2*b^2 := by
  classical
  have nz := perfect.2.ne'
  have nod := Nat.odd_iff.mp odd
  let S := n.primeFactors
  let E := n.factorization
  let G := fun p : ℕ => ∑ j ∈ Finset.range (E p + 1), p^j
  have sig : ∏ p ∈ S, G p = 2*n := by
    have h := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (k := 1) nz
    simp only [Nat.mul_one,ArithmeticFunction.sigma_one_apply] at h
    exact h.symm.trans ((Nat.perfect_iff_sum_divisors_eq_two_mul perfect.2).mp perfect)
  have evenProd : 2 ∣ ∏ p ∈ S, G p := sig ▸ dvd_mul_right _ _
  obtain ⟨q,hq,evenQ⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp evenProd
  have pq := Nat.prime_of_mem_primeFactors hq
  have od (p : ℕ) (hp : p ∈ S) : Odd p :=
    Odd.of_dvd_nat odd (Nat.dvd_of_mem_primeFactors hp)
  have par (p : ℕ) (hp : p ∈ S) : G p ≡ E p+1 [MOD 2] :=
    geometric_mod (Nat.odd_iff.mp (od p hp) : p ≡ 1 [MOD 2]) _
  have qe : Odd (E q) := by
    have h := par q hq
    change G q % 2 = (E q + 1)%2 at h
    exact Nat.odd_iff.mpr (by omega)
  have pair := paired_geometric_dvd q ((E q+1)/2)
  have evenLen : 2*((E q+1)/2) = E q+1 := by have := Nat.odd_iff.mp qe; omega
  rw [evenLen] at pair
  change q+1 ∣ G q at pair
  have qfac : G q ∣ 2*n := sig ▸ Finset.dvd_prod_of_mem G hq
  have nofour : ¬4 ∣ 2*n := by omega
  have qmod : q%4=1 := by
    have oddq := Nat.odd_iff.mp (od q hq)
    by_contra! h
    have d : 4 ∣ q+1 := by omega
    exact nofour (d.trans (pair.trans qfac))
  have emod : E q % 4 = 1 := by
    have gm := geometric_mod (show q ≡ 1 [MOD 4] from qmod) (E q+1)
    change G q % 4 = (E q+1)%4 at gm
    have not4 : ¬4 ∣ G q := fun h => nofour (h.trans qfac)
    omega
  let R := S.erase q
  have otherEven (p : ℕ) (hp : p ∈ R) : Even (E p) := by
    obtain ⟨ne,hs⟩ := Finset.mem_erase.mp hp
    have pp := par p hs
    change G p % 2 = (E p+1)%2 at pp
    by_contra wrong
    have pe := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp wrong)
    have evenP : 2 ∣ G p := by omega
    have div : 2 ∣ ∏ r ∈ R, G r := evenP.trans (Finset.dvd_prod_of_mem G hp)
    apply nofour
    rw [← sig, ← Finset.mul_prod_erase S G hq]
    exact Nat.mul_dvd_mul evenQ div
  let b := ∏ p ∈ R, p^(E p / 2)
  have beq : b^2 = ∏ p ∈ R, p^(E p) := by
    rw [show b=∏ p ∈ R, p^(E p/2) from rfl, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [← pow_mul]
    congr 1
    have hv := (otherEven p hp).two_dvd
    omega
  have eq : n = q^(E q)*b^2 := by
    rw [beq,Finset.mul_prod_erase S (fun p => p^(E p)) hq]
    exact Nat.prod_primeFactors_pow_factorization nz
  have cop : ¬ q ∣ b := by
    intro d
    obtain ⟨p,hp,h⟩ := (pq.prime.dvd_finsetProd_iff _).mp d
    have hqp := pq.dvd_of_dvd_pow h
    obtain ⟨ne,hs⟩ := Finset.mem_erase.mp hp
    exact ne ((Nat.prime_dvd_prime_iff_eq pq (Nat.prime_of_mem_primeFactors hs)).mp hqp).symm
  refine ⟨q,E q,b,pq,qmod,emod,eq,cop,?_⟩
  have d := pair.trans qfac
  rw [eq] at d
  have rearrange : 2*(q^(E q)*b^2) = q^(E q)*(2*b^2) := by ring
  rw [rearrange] at d
  have hcop : Nat.Coprime (q+1) q := by simp [Nat.Coprime, Nat.add_comm q 1]
  exact (hcop.pow_right (E q)).dvd_of_dvd_mul_left d



theorem geometric_unit {q : ℕ} (hq : q.Prime) (e : ℕ) :
    ¬q ∣ ∑ j ∈ Finset.range (e+1),q^j := by
  have mod (k : ℕ) : (∑ j ∈ Finset.range (k+1),q^j)%q = 1 := by
    induction k with
    | zero => simp [Nat.mod_eq_of_lt hq.one_lt]
    | succ k ih => rw [Finset.sum_range_succ,Nat.add_mod,pow_succ,Nat.mul_mod_left,Nat.add_zero,ih,
                        Nat.mod_eq_of_lt hq.one_lt]
  intro h
  have z := Nat.mod_eq_zero_of_dvd h
  rw [mod] at z
  contradiction
open Finset
theorem cofactor_equations {n q e A : ℕ} (h : Nat.Perfect n) (hp : q.Prime)
    (eq : n = q^e*A) (free : ¬q ∣ A) :
    ∃ t : ℕ, (∑ i ∈ Finset.range (e+1), q^i)*t = 2*A ∧
      (∑ d ∈ (A).divisors, d) = q^e*t := by
  let g := ∑ i ∈ Finset.range (e+1),q^i
  let s := ∑ d ∈ (A).divisors,d
  have cp : (q^e).Coprime (A) := (hp.coprime_iff_not_dvd.mpr free).pow_left _
  have mult := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime cp
  rw [←eq,ArithmeticFunction.sigma_one_apply_prime_pow hp,
    ArithmeticFunction.sigma_one_apply,ArithmeticFunction.sigma_one_apply] at mult
  have sig := (Nat.perfect_iff_sum_divisors_eq_two_mul h.2).mp h
  have total : g*s=2*(q^e*A) := mult.symm.trans (sig.trans (congrArg (2*·) eq))
  have cop : (q^e).Coprime g := (hp.coprime_iff_not_dvd.mpr (geometric_unit hp e)).pow_left _
  have dv : q^e ∣ g*s := total ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨t,ht⟩ := cop.dvd_of_dvd_mul_left dv
  refine ⟨t,?_,ht⟩
  rw [ht] at total
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos e)
  calc q^e*(g*t) = g*(q^e*t) := by ring
       _ = 2*(q^e*A) := total
       _ = q^e*(2*A) := by ring

theorem perfect_of_equations {q e A t : ℕ} (hp : q.Prime) (bp : 0<A) (free : ¬q ∣ A)
    (ge : (∑ i ∈ Finset.range (e+1),q^i)*t=2*A)
    (se : (∑ d ∈ (A).divisors,d)=q^e*t) : Nat.Perfect (q^e*A) := by
  have cp : (q^e).Coprime (A) := (hp.coprime_iff_not_dvd.mpr free).pow_left _
  apply (Nat.perfect_iff_sum_divisors_eq_two_mul (Nat.mul_pos (pow_pos hp.pos _) bp)).mpr
  rw [Nat.Coprime.sum_divisors_mul cp,←ArithmeticFunction.sigma_one_apply (q^e),
    ArithmeticFunction.sigma_one_apply_prime_pow hp,se]
  calc _ = q^e*((∑ i ∈ Finset.range (e+1),q^i)*t) := by ring
       _ = _ := by rw [ge]; ring

open Finset

lemma shift (q e : ℕ) :
    ∑ i ∈ range (e+1), q^i = q*(∑ i ∈ range e, q^i)+1 := by
  rw [sum_range_succ',mul_sum,pow_zero]
  simp only [pow_succ']

/-- A coprime prime-power completion to a perfect number, if it exists, is unique.
The positive remainder convention is important when e is one. -/
lemma recover {A q e : ℕ} (ha : 0 < A) (hq : q.Prime) (he : 0 < e)
    (free : ¬ q ∣ A) (perf : Nat.Perfect (q^e*A)) :
    let S := ∑ d ∈ A.divisors, d
    let D := 2*A-S
    let g := S.gcd (2*A)
    S < 2*A ∧ 0 < g ∧ g ≤ D ∧ (2*A-1)/D = q ∧
      2*A = q*D+g ∧ S=q^e*g ∧ S/g=q^e ∧ (g=D ↔ e=1) := by
  intro S D g
  obtain ⟨t,ht,hs⟩ := cofactor_equations perf hq rfl free
  change S = q^e*t at hs
  have hpos : 0 < t := Nat.pos_of_mul_pos_left (by rw [ht];omega :
    0 < (∑ i ∈ range (e+1), q^i)*t)
  have hg : g=t := by
    have hu : (q^e).Coprime (∑ i ∈ range (e+1),q^i) :=
      (hq.coprime_iff_not_dvd.mpr (geometric_unit hq e)).pow_left _
    change S.gcd (2*A) = t
    rw [hs,←ht,Nat.gcd_mul_right,hu.gcd_eq_one,one_mul]
  let H := ∑ i ∈ range e, q^i
  have eq : H*t+S=2*A := by
    rw [sum_range_succ,add_mul] at ht
    rwa [hs]
  have hd : D=H*t := by unfold D;omega
  have hh : 1 ≤ H := by
    simpa using (single_le_sum (f := fun i => q^i) (fun i _ => Nat.zero_le _)
      (mem_range.mpr he) : q^0 ≤ H)
  have htd : t ≤ D := by rw [hd];exact Nat.le_mul_of_pos_left _ hh
  have key : 2*A=q*D+t := by
    rw [shift,add_mul,one_mul,mul_assoc] at ht
    rw [hd]
    exact ht.symm
  have hdiv : (2*A-1)/D=q := Nat.div_eq_of_lt_le (by omega) (by rw [add_mul,one_mul];omega)
  rw [hg]
  refine ⟨by omega,hpos,htd,hdiv,key,hs,by rw [hs,Nat.mul_div_cancel _ hpos],?_⟩
  rw [hd]
  constructor
  · intro h
    by_contra hne
    have high := sum_le_sum_of_subset_of_nonneg
      (s := range 2) (t := range e) (f := fun i => q^i)
      (range_mono (by omega)) (by intros;omega)
    have H2 : 1+q ≤ H := by simpa [sum_range_succ] using high
    have := hq.pos
    nlinarith
  · rintro rfl
    simp [H]

lemma rebuild {A q e g : ℕ} (ha : 0 < A) (hq : q.Prime) (free : ¬q ∣ A)
    (hs : (∑ d ∈ A.divisors,d) = q^e*g)
    (hl : (∑ d ∈ A.divisors,d) < 2*A)
    (hd : 2*A=q*(2*A-(∑ d ∈ A.divisors,d))+g) : Nat.Perfect (q^e*A) := by
  apply perfect_of_equations hq ha free _ hs
  let D := 2*A-(∑ d ∈ A.divisors,d)
  let H := ∑ i ∈ range e,q^i
  have heq : D+q^e*g=2*A := by unfold D;omega
  change 2*A=q*D+g at hd
  have h0 := shift q e
  rw [sum_range_succ] at h0
  change H+q^e=q*H+1 at h0
  have eq : H*g=D := by
    have h1 : q*(H*g)+D = q*D+H*g := by nlinarith [congrArg (· * g) h0]
    have := hq.one_lt
    rcases lt_trichotomy (H*g) D with h|h|h
    · nlinarith
    · exact h
    · nlinarith
  rw [sum_range_succ,add_mul]
  exact (congrArg (· + q^e*g) eq).trans heq

open Finset

/-- A single input b in the exponent-one case. -/
def H1 : Prop := ∀ b : ℕ, 0 < b → Odd b →
    let A := b^2
    let S := ∑ d ∈ A.divisors,d
    let D := 2*A-S
    let q := (2*A-1)/D
    S < 2*A → D ∣ 2*A → q%4=1 → q.Prime → q ∣ b

/-- Higher exponents, with no existential choice of Euler parameters.
Only one prime and one exponent per input need be checked. -/
def H2 : Prop := ∀ b : ℕ, 0 < b → Odd b →
    let A := b^2
    let S := ∑ d ∈ A.divisors,d
    let D := 2*A-S
    let q := (2*A-1)/D
    let g := S.gcd (2*A)
    let Q := S/g
    let e := Q.factorization q
    S < 2*A → g < D → 2*A = q*D+g → q%4=1 → q.Prime → ¬q ∣ b →
    5 ≤ e → e%4=1 → Q ≠ q^e

lemma necessary (h : type_of% @OMA.S_oeis_a392498.main) : H1 ∧ H2 := by
  have no := conjecture_iff_no_odd_perfect.mp h
  constructor
  · intro b hb ho A S D q hl hd hm hp
    by_contra hf
    have ha : 0 < A := pow_pos hb _
    have pos : 0 < D := by unfold D;omega
    obtain ⟨v,hv⟩ := hd
    have hv0 : 0 < v := Nat.pos_of_mul_pos_left (by rw [←hv];omega : 0 < D*v)
    have hq : q=v-1 := by
      apply Nat.div_eq_of_lt_le
      · have hh : D*v = (v-1)*D+D := by
          rw [←Nat.succ_mul, show (v-1).succ=v by omega,mul_comm]
        omega
      · rw [Nat.sub_add_cancel hv0,mul_comm v D]
        omega
    have ht : 2*A=q*D+D := by rw [←Nat.succ_mul,hq,show (v-1).succ=v by omega,mul_comm v D,←hv]
    have hs : S = q^1*D := by rw [pow_one];unfold D at ht ⊢;omega
    have perf : Nat.Perfect (q^1*A) :=
      rebuild ha hp (fun h => hf (hp.dvd_of_dvd_pow h)) hs hl ht
    have oq : Odd q := Nat.odd_iff.mpr (by omega)
    exact no ⟨_,perf,oq.pow.mul ho.pow⟩
  · intro b hb ho A S D q g Q e hl _ ht hm hp hf _ _ eq
    have hS : S=q^e*g := by
      rw [←eq]
      exact (Nat.div_mul_cancel (Nat.gcd_dvd_left S (2*A))).symm
    have perf : Nat.Perfect (q^e*A) :=
      rebuild (pow_pos hb _) hp (fun h => hf (hp.dvd_of_dvd_pow h)) hS hl ht
    have oq : Odd q := Nat.odd_iff.mpr (by omega)
    exact no ⟨_,perf,oq.pow.mul ho.pow⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a392498.main := by
  intro a c
  apply conjecture_iff_no_odd_perfect.mpr
  rintro ⟨n,hn,odd⟩
  obtain ⟨q,e,b,hq,qm,em,rfl,free,_⟩ := euler_shape hn odd
  have hb : 0 < b := by by_contra! h;have := hn.2;rw [show b=0 by omega] at this;simp at this
  have ob : Odd b := by
    by_contra h
    have he := Nat.not_odd_iff_even.mp h
    exact Nat.not_even_iff_odd.mpr odd (Even.mul_left (by rw [sq];exact he.mul_right _) _)
  have fr : ¬q ∣ b^2 := fun h => free (hq.dvd_of_dvd_pow h)
  obtain ⟨hl,hg,le,eq,ht,hs,hQ,iff⟩ :=
    recover (pow_pos hb 2) hq (by omega : 0<e) fr hn
  by_cases h : e=1
  · have div : 2*b^2 - (∑ d ∈ (b^2).divisors,d) ∣ 2*b^2 := by
      rw [←iff.mpr h]
      exact Nat.gcd_dvd_right _ _
    have H := a b hb ob hl div
    rw [eq] at H
    exact free (H qm hq)
  · have H := c b hb ob hl (lt_of_le_of_ne le (mt iff.mp h))
    rw [eq,hQ,hq.factorization_pow] at H
    simp only [Finsupp.single_eq_same] at H
    exact H ht qm hq free (by omega) em rfl

end OMA.R_oeis_a392498_R2
