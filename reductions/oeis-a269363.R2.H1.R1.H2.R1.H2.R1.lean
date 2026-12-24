import OMAReductions.R_oeis_a269363_R2_H1_R1_H2_R1
import Mathlib

/-!
# Binary prefixes and suffixes in the prime criterion

A prime obstruction forces exceptions to the quotient test in
every prescribed leading block and every trailing block ending
in 01. The gap length can be arbitrarily large and restricted
to any residue class. Thus even a single block where every
sufficiently long number passes the quotient test would suffice.
The test for A asks if A is the ratio of two fibbinary numbers,
as in J. Meleshko, Automata and Ratio Sets (2022), Conjecture 41, and
OEIS A396006. For odd A one may cancel common powers of two.
-/

namespace OMA.R_oeis_a269363_R2_H1_R1_H2_R1_H2_R1
open OMA.S_oeis_a269363
open OMA.R_oeis_a269363_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (x t k c m r B : ℕ), x%4=1 → t%4=1 → 2 ≤ k → 0 < c → 0 < m →
    ∃ (L : List ℕ) (e : ℕ), (∀ a ∈ L, a%4=1 ∧ IsFibbinary a) ∧ B ≤ e ∧
      e % m = r % m ∧ x*L.prod ≡ t [MOD 2^k] ∧
      c * 2^e ≤ x*L.prod ∧ x*L.prod < (c+1) * 2^e

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 < p →
    (∀ a : ℕ, a % 2 = 1 → (∀ q : ℕ, q.Prime → q ∣ a → q < p) →
      ¬ IsFibbinary (p * a)) →
    (∀ t k c m r B : ℕ, t%4=1 → 2 ≤ k → 0 < c → 0 < m →
      ∃ (A e : ℕ) (L : List ℕ), (∀ a ∈ L, a%4=1 ∧ IsFibbinary a) ∧
        (A=p*L.prod ∨ A=3*p*L.prod) ∧ B ≤ e ∧ e % m = r % m ∧
        A ≡ t [MOD 2^k] ∧ c * 2^e ≤ A ∧ A < (c+1) * 2^e ∧
        ∀ z : ℕ, z%2=1 → IsFibbinary z → ¬ IsFibbinary (A*z)) →
    ∃ L R : List ℕ,
    (∀ a ∈ L, a % 4 = 1 ∧ IsFibbinary a) ∧ (∀ a ∈ R, a % 4 = 1 ∧ IsFibbinary a) ∧
    (p * L.prod = R.prod ∨ p * L.prod = 3 * R.prod)

theorem main : H1 → H2 → OMA.R_oeis_a269363_R2_H1_R1_H2_R1.H2 := by
  intro adjust remaining p hp hb hsmall
  by_contra fail
  apply fail
  apply remaining p hp hb hsmall
  intro t k c m r B ht hk hc hm
  let d := if p%4=1 then 1 else 3
  have po := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hd : d=1 ∨ d=3 := by unfold d; split <;> simp
  have dx : (p*d)%4=1 := by
    rw [Nat.mul_mod]
    unfold d
    split <;> norm_num <;> omega
  obtain ⟨L,e,hL,he,hr,hs,lo,hi⟩ := adjust (p*d) t k c m r B dx ht hk hc hm
  refine ⟨p*d*L.prod,e,L,hL,?_,he,hr,hs,lo,hi,?_⟩
  · rcases hd with h|h
    · left
      rw [h,mul_one]
    · right
      rw [h,mul_comm p]
  intro z hz hzf h
  have ld : L.prod % 4 = 1 := OMA.R_oeis_a269363_R2_H1_R1.residue L hL
  have odd : (p*d*L.prod*z)%2=1 := by
    rw [Nat.mul_mod,hz,Nat.mul_mod (p*d) L.prod]
    have pd : p*d%2=1 := by omega
    have ll : L.prod%2=1 := by omega
    rw [pd,ll]
  have zgood := goodFib hz hzf
  have Lgood :
    ∃ J R : List ℕ,
    (∀ a ∈ J, a % 4 = 1 ∧ IsFibbinary a) ∧ (∀ a ∈ R, a % 4 = 1 ∧ IsFibbinary a) ∧
    ((List.prod L) * J.prod = R.prod ∨ (List.prod L) * J.prod = 3 * R.prod) := by
    exact ⟨[],L,by simp,hL,Or.inl (by simp)⟩
  have dgood :
    ∃ L R : List ℕ,
    (∀ a ∈ L, a % 4 = 1 ∧ IsFibbinary a) ∧ (∀ a ∈ R, a % 4 = 1 ∧ IsFibbinary a) ∧
    (d * L.prod = R.prod ∨ d * L.prod = 3 * R.prod) := by
    rcases hd with h|h
    · exact ⟨[],[],by simp [h]⟩
    · exact ⟨[],[],by simp [h]⟩
  exact fail (goodCancel (goodCancel (goodCancel (goodFib odd h) zgood) Lgood) dgood)

end OMA.R_oeis_a269363_R2_H1_R1_H2_R1_H2_R1
