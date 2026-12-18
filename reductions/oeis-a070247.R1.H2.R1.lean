import OMAReductions.R_oeis_a070247_R1
import Mathlib.FieldTheory.Finite.Basic

/-! Check four more factors by repeated squaring. For later indices,
the order of ten forces the least prime factor into one progression,
where divisibility can be checked without constructing the Fermat number. -/
namespace OMA.R_oeis_a070247_R1_H2_R1

private def F (k : ℕ) : ℕ := 10^(2^k)+1

private def residue (q : ℕ) : ℕ → ℕ :=
  Nat.rec (10%q) (fun _ r => r^2%q)

private theorem residue_exact (q k : ℕ) : 10^(2^k)%q=residue q k := by
  induction k with
  | zero => simp [residue]
  | succ k ih =>
    change 10^(2^(k+1))%q=(residue q k)^2%q
    rw [show 2^(k+1)=2^k*2 by rw [pow_succ],pow_mul]
    simp only [pow_two]
    rw [Nat.mul_mod (10^(2^k)) (10^(2^k)) q,ih]

private theorem nonprime {q k : ℕ} (lo : 2≤q) (hi : q<F k)
    (test : residue q k+1=q) : ¬ (F k).Prime := by
  apply Nat.not_prime_of_dvd_of_lt _ lo hi
  apply Nat.dvd_of_mod_eq_zero
  unfold F
  rw [Nat.add_mod,residue_exact,Nat.mod_eq_of_lt (by omega : 1<q),test,Nat.mod_self]

private theorem fourIndices {k : ℕ} (lo : 15≤k) (hi : k≤18) : ¬ (F k).Prime := by
  have exponent : (2:ℕ)^4≤2^k := Nat.pow_le_pow_right (by decide) (by omega)
  have lower : (10:ℕ)^9≤10^(2^k) := Nat.pow_le_pow_right (by decide)
    ((by decide : 9≤(2:ℕ)^4).trans exponent)
  have f : 1000000000<F k := by unfold F; omega
  interval_cases k
  · exact nonprime (q:=65537) (by decide) (by omega) (by decide +kernel)
  · exact nonprime (q:=8257537) (by decide) (by omega) (by decide +kernel)
  · exact nonprime (q:=175636481) (by decide) (by omega) (by decide +kernel)
  · exact nonprime (q:=639631361) (by decide) (by omega) (by decide +kernel)

private theorem factor_progression {k q : ℕ} (prime : q.Prime) (div : q∣F k) :
    ∃ j : ℕ, 0<j ∧ q=2^(k+1)*j+1 := by
  have exponent : 0<(2:ℕ)^k := by positivity
  have oddFactor : 2<q := by
    have lo := prime.two_le
    by_contra! h
    have even : 2∣(10:ℕ)^(2^k) :=
      (by decide : 2∣(10:ℕ)).trans (dvd_pow_self _ exponent.ne')
    unfold F at div
    have eq : q=2 := by omega
    rw [eq] at div
    omega
  letI : Fact q.Prime := ⟨prime⟩
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have zz := (ZMod.natCast_eq_zero_iff (F k) q).mpr div
  have neg : (10:ZMod q)^(2^k) = -1 := by
    unfold F at zz
    push_cast at zz
    linear_combination zz
  have notSame : (-1:ZMod q)≠1 := by
    intro h
    have z : ((2:ℕ):ZMod q)=0 := by push_cast; linear_combination -h
    exact (not_le_of_gt oddFactor) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 q).mp z))
  have notZero : (10:ZMod q)≠0 := by
    intro h
    rw [h,zero_pow exponent.ne'] at neg
    simp at neg
  have last : (10:ZMod q)^(2^(k+1))=1 := by
    rw [show 2^(k+1)=2^k*2 by rw [pow_succ],pow_mul,neg]
    norm_num
  have ord : orderOf (10:ZMod q)=2^(k+1) := by
    apply orderOf_eq_prime_pow (p:=2) (n:=k) _ last
    rwa [neg]
  have dvd := ZMod.orderOf_dvd_card_sub_one notZero
  rw [ord] at dvd
  obtain ⟨j,eq⟩ := dvd
  refine ⟨j,?_,by omega⟩
  by_contra! hz
  interval_cases j
  simp at eq
  omega

private def FactorTest (k : ℕ) : Prop :=
  ∃ j : ℕ, 0<j ∧
    let q := 2^(k+1)*j+1
    q.Prime ∧ q^2≤F k ∧ residue q k+1=q

theorem finite_factor_search (k : ℕ) : ¬ (F k).Prime ↔ FactorTest k := by
  have pos : 0<F k := Nat.succ_pos _
  constructor
  · intro composite
    let q := (F k).minFac
    have prime : q.Prime := Nat.minFac_prime (by
      have p : 0 < (10:ℕ)^(2^k) := by positivity
      unfold F; omega)
    have div : q∣F k := Nat.minFac_dvd _
    have low := Nat.minFac_sq_le_self pos composite
    obtain ⟨j,jpos,eq⟩ := factor_progression prime div
    have h := Nat.mod_eq_zero_of_dvd div
    unfold F at h
    rw [Nat.add_mod,residue_exact,Nat.mod_eq_of_lt prime.one_lt] at h
    have residueLt : residue q k<q := by
      rw [← residue_exact]
      exact Nat.mod_lt _ prime.pos
    have test : residue q k+1=q := by
      by_contra hne
      have lt : residue q k+1<q := by omega
      rw [Nat.mod_eq_of_lt lt] at h
      omega
    exact ⟨j,jpos,eq ▸ prime,eq ▸ low,eq ▸ test⟩
  · rintro ⟨j,_,prime,bound,test⟩
    let q := 2^(k+1)*j+1
    change q.Prime at prime
    change q^2≤F k at bound
    have two := prime.two_le
    have mul := Nat.mul_le_mul_right q two
    rw [pow_two] at bound
    exact nonprime two (by omega) test

def H1 : Prop := ∀ k : ℕ, 19≤k → Even k → FactorTest k
def H2 : Prop := ∀ k : ℕ, 19≤k → Odd k → FactorTest k

theorem main : H1 → H2 → OMA.R_oeis_a070247_R1.H2 := by
  intro even odd k large
  change ¬ (F k).Prime
  by_cases small : k≤18
  · exact fourIndices (by omega) small
  apply (finite_factor_search k).2
  rcases Nat.even_or_odd k with h | h
  · exact even k (by omega) h
  · exact odd k (by omega) h

end OMA.R_oeis_a070247_R1_H2_R1
