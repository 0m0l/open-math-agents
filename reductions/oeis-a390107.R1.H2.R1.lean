import OMAReductions.R_oeis_a390107_R1

/-! Lucas handles every prime modulus. For composite moduli Kummer controls the small prime factors, while a large factor requires only two digit comparisons. -/

namespace BinomialPrimeWindows

private theorem prime_not_choose {p N k : ℕ} (hp : p.Prime) (small : N < p) (inside : k ≤ N) :
    ¬ p ∣ N.choose k := by
  intro d
  have fac : p ∣ N.factorial := by
    rw [←Nat.choose_mul_factorial_mul_factorial inside]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d _) _
  exact (not_le_of_gt small) (hp.dvd_factorial.mp fac)

/-- If the candidate modulus is prime and 2 ≤ m ≤ n, the two base-p digits
of mn are 1 and m-1. Neither digit produces a Lucas obstruction. -/
theorem prime_witness {n m : ℕ} (m2 : 2 ≤ m) (mn : m ≤ n) (hp : (m*(n-1)+1).Prime) :
    (m*(n-1)+1).Coprime ((m*n^2).choose (m*n)) := by
  let p := m*(n-1)+1
  let d := m-1
  have mform : m=d+1 := by dsimp [d];omega
  have np : 0 < n := by omega
  have nform : n=(n-1)+1 := by omega
  have base : p+d=m*n := by dsimp [p];nlinarith only [congrArg (m*·) nform,mform]
  have dlo : d < p := by
    have le := Nat.mul_le_mul_left m (show 1 ≤ n-1 by omega)
    dsimp [p,d];omega
  have rem : n*d < p := by nlinarith only [base,mform,mn]
  have enough : d ≤ n*d := by
    have h := Nat.mul_le_mul_right d (show 1 ≤ n by omega);simpa using h
  have npb : n < p := by
    have h := Nat.mul_le_mul_left n (show 1 ≤ d by omega)
    nlinarith only [h,rem]
  have top : m*n^2=n*d+p*n := by linear_combination n*base.symm
  have bot : m*n=d+p*1 := by omega
  let _ : Fact p.Prime := ⟨hp⟩
  have luc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=m*n^2) (k:=m*n)
  have cut1 : (m*n^2)%p=n*d := by rw [top,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt rem]
  have cut2 : (m*n)%p=d := by rw [bot,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt dlo]
  have high1 : (m*n^2)/p=n := by rw [top,Nat.add_mul_div_left _ _ hp.pos,Nat.div_eq_of_lt rem,zero_add]
  have high2 : (m*n)/p=1 := by rw [bot,Nat.add_mul_div_left _ _ hp.pos,Nat.div_eq_of_lt dlo,zero_add]
  rw [cut1,cut2,high1,high2,Nat.choose_one_right] at luc
  apply hp.coprime_iff_not_dvd.mpr
  intro bad
  have hz := luc.symm.trans (Nat.modEq_zero_iff_dvd.mpr bad)
  rcases hp.dvd_mul.mp (Nat.modEq_zero_iff_dvd.mp hz) with div|div
  · exact prime_not_choose hp rem enough div
  · exact (not_le_of_gt npb) (Nat.le_of_dvd np div)

end BinomialPrimeWindows

namespace BinomialObstruction
private theorem carry {p N K i : ℕ} (prime : p.Prime) (ki : K ≤ N) (ipos : 0 < i)
    (low : N % (p^i) < K % (p^i)) : p ∣ N.choose K := by
  let b := max (Nat.log p N) i+1
  have logb : Nat.log p N < b := by dsimp [b];omega
  have eq := Nat.factorization_choose prime ki logb
  have carry' : p^i ≤ K%(p^i) + (N-K)%(p^i) := by
    by_contra! h
    have mod := Nat.add_mod K (N-K) (p^i)
    rw [show K+(N-K)=N by omega,Nat.mod_eq_of_lt h] at mod
    rw [mod] at low
    exact (Nat.not_lt_of_ge (Nat.le_add_right _ _)) low
  by_contra bad
  have zero := Nat.factorization_eq_zero_of_not_dvd bad (n:=N.choose K)
  rw [eq] at zero
  have hit : i ∈ (Finset.Ico 1 b).filter (fun j => p^j ≤ K%(p^j)+(N-K)%(p^j)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ipos,by dsimp [b];omega⟩,carry'⟩
  have pos := Finset.card_pos.mpr (show ((Finset.Ico 1 b).filter (fun j => p^j ≤ K%(p^j)+(N-K)%(p^j))).Nonempty from ⟨i,hit⟩)
  omega

end BinomialObstruction
namespace BinomialDigits
open BinomialPrimeWindows

private theorem component {p N k : ℕ} (hp : p.Prime) (small : N < p) :
    ¬ p ∣ N.choose k ↔ k ≤ N := by
  constructor
  · intro non
    by_contra! h
    exact non (by simp [Nat.choose_eq_zero_of_lt h])
  · exact prime_not_choose hp small

/-- A prime above the square root of the modulus sees at most two nonzero
lower-argument digits, so exactly two comparisons suffice. -/
theorem two_digits {p N K : ℕ} (hp : p.Prime) (two : K < p^2) :
    ¬ p ∣ N.choose K ↔ K%p ≤ N%p ∧ K/p ≤ (N/p)%p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have divsmall : K/p < p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_two] using two)
  have one := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=N) (k:=K)
  have more := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=N/p) (k:=K/p)
  rw [Nat.mod_eq_of_lt divsmall,Nat.div_eq_of_lt divsmall,Nat.choose_zero_right,mul_one] at more
  have full := one.trans (more.mul_left ((N%p).choose (K%p)))
  have iff : p ∣ N.choose K ↔ p ∣ (N%p).choose (K%p) * ((N/p)%p).choose (K/p) := by
    rw [←Nat.modEq_zero_iff_dvd,←Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => full.symm.trans h,fun h => full.trans h⟩
  rw [iff,hp.dvd_mul,not_or,component hp (Nat.mod_lt _ hp.pos),component hp (Nat.mod_lt _ hp.pos)]

/-- Kummer's carry test as comparisons of complete low-digit prefixes. -/
theorem all_prefixes {p N K : ℕ} (hp : p.Prime) (inside : K ≤ N) :
    ¬ p ∣ N.choose K ↔ ∀ i : ℕ, 0 < i → K%(p^i) ≤ N%(p^i) := by
  constructor
  · intro good i ip
    by_contra! lt
    exact good (BinomialObstruction.carry hp inside ip lt)
  · intro low_digits bad
    let b := Nat.log p N+1
    have eq := Nat.factorization_choose hp inside (show Nat.log p N < b by dsimp [b];omega)
    have pos := hp.factorization_pos_of_dvd (Nat.choose_pos inside).ne' bad
    rw [eq,Finset.card_pos] at pos
    obtain ⟨i,hi⟩ := pos
    obtain ⟨range,spill⟩ := Finset.mem_filter.mp hi
    have ip := (Finset.mem_Ico.mp range).1
    let q := p^i
    have qp : 0<q := pow_pos hp.pos _
    have tail := Nat.mod_lt (N-K) qp
    have bottom := Nat.mod_lt K qp
    have keep := low_digits i ip
    have mod := Nat.add_mod K (N-K) q
    rw [show K+(N-K)=N by omega] at mod
    change q ≤ K%q+(N-K)%q at spill
    rw [Nat.mod_eq_sub_mod spill,Nat.mod_eq_of_lt (by omega : K%q+(N-K)%q-q < q)] at mod
    change K%q ≤ N%q at keep
    rw [mod] at keep
    omega

end BinomialDigits
namespace BinomialRemaining
open BinomialPrimeWindows BinomialDigits

private theorem m_small {n m : ℕ} (big : 1000 < n) (size : m^2 ≤ 3*n+4) : m < n := by
  by_contra! h
  have sq := Nat.pow_le_pow_left h 2
  have extra := Nat.mul_le_mul_left n (show 5≤n by omega)
  nlinarith only [sq,size,extra,big]

private theorem large_factor {n m p : ℕ} (big : 1000 < n) (size : m^2 ≤ 3*n+4) (m2 : 2 ≤ m)
    (prime : p.Prime) (div : p ∣ m*(n-1)+1) (large : m*(n-1)+1 < p^2) :
    ¬ p ∣ (m*n^2).choose (m*n) ↔
      m-1 ≤ (m*n^2)%p ∧ (m*(n-1)+1)/p ≤ ((m*n^2)/p)%p := by
  let X := m*(n-1)+1
  obtain ⟨d,hd⟩ := div
  have le : m ≤ n-1 := by have := m_small big size; omega
  have le' := Nat.mul_le_mul_left m le
  have mp : m < p := by
    by_contra! bad
    have := Nat.pow_le_pow_left bad 2
    nlinarith only [this,large,le']
  have dsmall : d < p := by
    by_contra! bad
    have le := Nat.mul_le_mul_left p bad
    nlinarith only [le,hd,large]
  have en : m*n = (m-1)+p*d := by
    have e := congrArg (m*·) (show n=n-1+1 by omega)
    nlinarith only [e,hd,show m=m-1+1 by omega]
  have ksmall : m*n < p^2 := by
    have le := Nat.mul_le_mul_left p (show d+1≤p by omega)
    nlinarith only [le,en,mp,show m=m-1+1 by omega]
  have low : m*n%p=m-1 := by rw [en,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  have high : m*n/p=d := by rw [en,Nat.add_mul_div_left _ _ prime.pos,Nat.div_eq_of_lt (by omega),zero_add]
  have quot : (m*(n-1)+1)/p=d := by rw [hd,Nat.mul_div_cancel_left _ prime.pos]
  rw [two_digits prime ksmall,low,high,quot]

end BinomialRemaining

namespace OMA.R_oeis_a390107_R1_H2_R1
open BinomialPrimeWindows BinomialDigits BinomialRemaining

/-- Among the inputs lacking a small prime modulus, the small prime factors
of at least one candidate modulus all pass the low-digit-prefix carry test. -/
def H1 : Prop := ∀ n : ℕ, 1000 < n →
  (∀ a : ℕ, 2 ≤ a → a^2 ≤ 3*n+4 → ¬ (a*(n-1)+1).Prime) →
  ∃ m : ℕ, 2 ≤ m ∧ m^2 ≤ 3*n+4 ∧
    ∀ p : ℕ, p.Prime → p ∣ m*(n-1)+1 → p^2 ≤ m*(n-1)+1 →
      ∀ i : ℕ, 0 < i → (m*n)%(p^i) ≤ (m*n^2)%(p^i)

/-- The at-most-one prime factor beyond the square root can be accommodated
by one survivor of the small-factor sieve. Only its first two digits matter. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n →
  (∀ a : ℕ, 2 ≤ a → a^2 ≤ 3*n+4 → ¬ (a*(n-1)+1).Prime) →
  let survives := fun m : ℕ => 2 ≤ m ∧ m^2 ≤ 3*n+4 ∧
    ∀ p : ℕ, p.Prime → p ∣ m*(n-1)+1 → p^2 ≤ m*(n-1)+1 →
      ∀ i : ℕ, 0 < i → (m*n)%(p^i) ≤ (m*n^2)%(p^i)
  (∃ m, survives m) → ∃ m, survives m ∧ ∀ p : ℕ, p.Prime → p ∣ m*(n-1)+1 →
    m*(n-1)+1 < p^2 → m-1 ≤ (m*n^2)%p ∧ (m*(n-1)+1)/p ≤ ((m*n^2)/p)%p

theorem main : H1 → H2 → OMA.R_oeis_a390107_R1.H2 := by
  intro small large n threshold
  by_cases easy : ∃ m : ℕ, 2 ≤ m ∧ m^2 ≤ 3*n+4 ∧ (m*(n-1)+1).Prime
  · obtain ⟨m,m2,size,prime⟩ := easy
    exact ⟨m,by omega,size,prime_witness m2 (m_small threshold size).le prime⟩
  push Not at easy
  obtain ⟨m,⟨m2,size,small_factors⟩,large_factors⟩ := large n threshold easy (small n threshold easy)
  refine ⟨m,by omega,size,?_⟩
  by_contra bad
  obtain ⟨p,prime,px,bad⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  by_cases first : p^2 ≤ m*(n-1)+1
  · have le := Nat.mul_le_mul_left n (show 1≤n by omega)
    have inside : m*n ≤ m*n^2 := Nat.mul_le_mul_left m (by nlinarith only [le])
    exact (all_prefixes prime inside).mpr (small_factors p prime px first) bad
  · exact (large_factor threshold size m2 prime px (by omega)).mpr
      (large_factors p prime px (by omega)) bad

end OMA.R_oeis_a390107_R1_H2_R1
