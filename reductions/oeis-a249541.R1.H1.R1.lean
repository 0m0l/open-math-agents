import OMAReductions.R_oeis_a249541_R1
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Removing the largest prime from a putative solution of 3 φ(k) = k + 1

If k = m * p and p is its largest prime, squarefreeness gives
(3 φ(m) − m)(p − 1) = m + 1. Thus m determines p uniquely.
For the least counterexample the positive gap cannot be 1, since that
would make m a smaller solution. Parity and coprimality with 3 exclude
gaps 2, 3 and 4. The two remaining questions are a lower bound on the
number of prime factors and a primality test for the unique extension.
-/

namespace OMA.R_oeis_a249541_R1_H1_R1

/-- A solution requires at least 193 distinct prime factors. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → Odd k → ¬ 3 ∣ k → 3 * k.totient = k + 1 →
    193 ≤ k.primeFactors.card

/-- Exclude a prime larger than every factor of its cofactor, when it is
the unique candidate determined by the positive totient gap. -/
def H2 : Prop :=
  ∀ m : ℕ, 5 ≤ m → Odd m → ¬ 3 ∣ m → Squarefree m →
    192 ≤ m.primeFactors.card →
    let d := 3 * m.totient - m
    let p := 1 + (m + 1) / d
    5 ≤ d → d ∣ m + 1 → (∀ q ∈ m.primeFactors, q < p) → ¬ p.Prime

theorem recover (m p : ℕ) (hp : p.Prime) (hc : m.Coprime p)
    (h : 3 * (m * p).totient = m * p+1) :
    0 < 3 * m.totient - m ∧
    (3 * m.totient - m) * (p - 1)=m + 1 ∧
    (3 * m.totient - m) ∣ m + 1 ∧
    p = 1 + (m + 1) / (3 * m.totient - m) := by
  rw [Nat.totient_mul hc, Nat.totient_prime hp] at h
  have pp : p - 1+1=p := Nat.sub_add_cancel hp.one_lt.le
  have greater : m < 3 * m.totient := by
    by_contra! hn
    have z := Nat.mul_le_mul_right (p - 1) hn
    nlinarith only [z,h,congrArg (m*·) pp]
  have dm := Nat.sub_add_cancel greater.le
  have eq : (3 * m.totient - m) * (p - 1) = m + 1 := by
    nlinarith only [h,congrArg (·*(p - 1)) dm,congrArg (m*·) pp]
  have pos : 0 < 3 * m.totient - m := by omega
  refine ⟨pos,eq,⟨p - 1,eq.symm⟩,?_⟩
  rw [←eq,Nat.mul_div_cancel_left _ pos]
  omega

theorem gap (m : ℕ) (hm : 2 < m) (ho : Odd m) (h3 : ¬ 3∣ m)
    (hs : 3 * m.totient ≠ m + 1) (hpos : m < 3 * m.totient) :
    5 ≤ 3 * m.totient - m := by
  have no3 : 3 * m.totient ≠ m + 3 := by
    intro h
    exact h3 ⟨m.totient-1, by omega⟩
  obtain ⟨x,hx⟩ := ho
  obtain ⟨y,hy⟩ := Nat.totient_even hm
  omega

theorem main : H1 → H2 → OMA.R_oeis_a249541_R1.H1 := by
  intro small exclude k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk ho h3 hn hs he
    have bound := small k hk ho h3 he
    obtain ⟨a,ha,hak⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
    have nonempty : k.primeFactors.Nonempty := ⟨a,ha.mem_primeFactors hak (by omega)⟩
    let p := k.primeFactors.max' nonempty
    have pm : p ∈ k.primeFactors := Finset.max'_mem _ _
    have pp := Nat.prime_of_mem_primeFactors pm
    obtain ⟨m,eq⟩ := Nat.dvd_of_mem_primeFactors pm
    have km : k = m * p := by simpa [Nat.mul_comm] using eq
    have cop := Nat.coprime_of_squarefree_mul (km ▸ hs)
    have ms : Squarefree m := (Nat.squarefree_mul_iff.mp (km ▸ hs)).2.1
    have mk : m ∣ k := ⟨p,km⟩
    have mo := ho.of_dvd_nat mk
    have m3 : ¬ 3∣ m := fun hd => h3 (hd.trans mk)
    have mpos : 0 < m := by by_contra! no; simp [show m = 0 by omega] at km; omega
    have ml : m < k := km ▸ (lt_mul_of_one_lt_right mpos pp.one_lt)
    have mc : 192 ≤ m.primeFactors.card := by
      rw [km,cop.primeFactors_mul,pp.primeFactors] at bound
      have e := Finset.card_union_le m.primeFactors {p}
      simp only [Finset.card_singleton] at e
      omega
    have five : 5 ≤ m := by
      have noOne : m ≠ 1 := by
        intro h
        have kp : k=p := by simpa [h] using km
        exact hn (kp ▸ pp)
      obtain ⟨z,hz⟩ := mo
      omega
    have mne : 3 * m.totient ≠ m + 1 := by
      by_cases pr : m.Prime
      · rw [Nat.totient_prime pr]; omega
      · exact ih m ml five mo m3 pr ms
    obtain ⟨pos,_,dvd,identified⟩ := recover m p pp cop (km ▸ he)
    have big := gap m (by omega) mo m3 mne (by omega)
    have strict (q) (mem : q ∈ m.primeFactors) : q < p := by
      have qk : q ∈ k.primeFactors := (Nat.prime_of_mem_primeFactors mem).mem_primeFactors
        ((Nat.dvd_of_mem_primeFactors mem).trans mk) (by omega)
      have le : q ≤ p := Finset.le_max' _ _ qk
      exact lt_of_le_of_ne le (by
        intro eq
        have pd : p ∣ m := eq ▸ Nat.dvd_of_mem_primeFactors mem
        exact pp.not_dvd_one ((show m.gcd p=1 from cop) ▸ (Nat.dvd_gcd pd (dvd_refl p))))
    have imp := exclude m five mo m3 ms mc
    simp only at imp
    rw [←identified] at imp
    exact imp big dvd strict pp

end OMA.R_oeis_a249541_R1_H1_R1
