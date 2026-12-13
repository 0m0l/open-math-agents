import OMAReductions.R_oeis_a352057_R1
import Mathlib.Data.Nat.Factorization.PrimePow

/-! Replace the square by consecutive factors. Coprimality puts
the entire factor 5^k on one side and the entire factor 2^(k+1)
on the even side. The two residual searches specify which
consecutive factor is divisible by 5^k. -/
namespace OMA.R_oeis_a352057_R1_H2_R1

open OMA.S_oeis_a352057 (NonzeroDigitsAre)

private def Core (u d k : ℕ) : Prop :=
  1000000≤u ∧ u%10=d ∧ d≠0 ∧ d≠5 ∧ NonzeroDigitsAre u d ∧
    0<k ∧ 5^k≤2*2^k*u+1

private def Consecutive (u k a : ℕ) : Prop :=
  a*(a+1)=2*(10^k*u) ∧
    (a%2=0 → 2^(k+1)∣a) ∧ (a%2=1 → 2^(k+1)∣a+1)

private theorem factorCases {u k x : ℕ} (pos : 0<k)
    (eq : x^2=8*(10^k*u)+1) :
    ∃ a : ℕ, Consecutive u k a ∧ (5^k∣a ∨ 5^k∣a+1) := by
  have odd : x%2=1 := by
    have hm : x^2%2=1 := by omega
    by_contra h
    have zero : x%2=0 := by omega
    rw [Nat.pow_mod,zero] at hm
    norm_num at hm
  let a := x/2
  have xx : x=2*a+1 := by dsimp [a]; omega
  rw [xx] at eq
  have product : a*(a+1)=2*(10^k*u) := by nlinarith
  have cop : Nat.Coprime a (a+1) := by
    rw [Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  have tens : 10^k=2^k*5^k := by rw [show (10:ℕ)=2*5 by decide,mul_pow]
  have d₂ : 2^(k+1)∣a*(a+1) := by
    refine ⟨5^k*u,?_⟩
    rw [product,tens,pow_succ]
    ring
  have d₅ : 5^k∣a*(a+1) := by
    refine ⟨2*2^k*u,?_⟩
    rw [product,tens]
    ring
  have pow₂ : IsPrimePow (2^(k+1)) := ⟨2,k+1,Nat.prime_iff.mp Nat.prime_two,by omega,rfl⟩
  have pow₅ : IsPrimePow (5^k) := ⟨5,k,Nat.prime_iff.mp (by decide : Nat.Prime 5),by omega,rfl⟩
  have side₂ := (cop.isPrimePow_dvd_mul pow₂).mp d₂
  have side₅ := (cop.isPrimePow_dvd_mul pow₅).mp d₅
  have div₂ : 2∣2^(k+1) := by
    simpa only [pow_one] using (Nat.pow_dvd_pow 2 (by omega : 1≤k+1))
  refine ⟨a,⟨product,?_,?_⟩,side₅⟩
  · intro h
    rcases side₂ with ok | bad
    · exact ok
    · have e := div₂.trans bad
      omega
  · intro h
    rcases side₂ with bad | ok
    · have e := div₂.trans bad
      omega
    · exact ok

def H1 : Prop := ∀ u d k a : ℕ, Core u d k → Consecutive u k a → 5^k∣a → False

def H2 : Prop := ∀ u d k a : ℕ, Core u d k → Consecutive u k a → 5^k∣a+1 → False

theorem main : H1 → H2 → OMA.R_oeis_a352057_R1.H2 := by
  intro first second u d k large last nonzero notfive digits pos bound x eq
  have core : Core u d k := ⟨large,last,nonzero,notfive,digits,pos,bound⟩
  obtain ⟨a,h,side | side⟩ := factorCases pos eq
  · exact first u d k a core h side
  · exact second u d k a core h side

end OMA.R_oeis_a352057_R1_H2_R1
