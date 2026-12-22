import OMAReductions.R_oeis_a088112_R1
import Mathlib.Data.Nat.ModEq

/-! A prime reversal only needs bases not divisible by ten or
three. The latter exclusion uses preservation of the digit sum
modulo nine. Five exponent classes have explicit small witnesses. -/
namespace OMA.R_oeis_a088112_R1_H2_R1

open OMA.S_oeis_a088112

private theorem sum_mod (digits : List ℕ) : Nat.ofDigits 10 digits ≡ digits.sum [MOD 9] := by
  induction digits with
  | nil => rfl
  | cons d rest ih =>
    simp only [Nat.ofDigits_cons,List.sum_cons]
    have ten : 10 ≡ 1 [MOD 9] := by decide
    simpa only [one_mul] using (Nat.ModEq.refl (n:=9) d).add (ten.mul ih)

private theorem reverse_mod (n : ℕ) : rev n ≡ n [MOD 9] := by
  unfold rev
  have h := sum_mod (Nat.digits 10 n).reverse
  rw [List.sum_reverse] at h
  have t := sum_mod (Nat.digits 10 n)
  rw [Nat.ofDigits_digits] at t
  exact h.trans t.symm

private theorem no_three {e k : ℕ} (he : 2≤e) (prime : (rev (k^e)).Prime) : ¬3∣k := by
  intro three
  have nine : 9∣k^e :=
    (pow_dvd_pow_of_dvd three 2).trans (pow_dvd_pow k he)
  have xx : rev (k^e) ≡ 0 [MOD 9] :=
    (reverse_mod (k^e)).trans (Nat.modEq_zero_iff_dvd.mpr nine)
  rcases (Nat.dvd_prime prime).mp (Nat.modEq_zero_iff_dvd.mp xx) with h | h
  · omega
  · rw [← h] at prime
    norm_num at prime

private def Seed (e : ℕ) : Prop :=
  ∃ k : ℕ, 2≤k ∧ ¬10∣k ∧ ¬3∣k ∧ (rev (k^e)).Prime

private theorem strip {e k : ℕ} (he : 2≤e) (hk : 2≤k) (prime : (rev (k^e)).Prime) : Seed e := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases ten : 10∣k
    · obtain ⟨j,eq⟩ := ten
      have jp : 0<j := by omega
      have smaller : j<k := by omega
      have power : k^e=10^e*j^e := by rw [eq,mul_pow]
      have unchanged : rev (k^e)=rev (j^e) := by
        rw [power]
        simp [rev,Nat.digits_base_pow_mul (by decide : 1<10) (pow_pos jp e),List.reverse_append]
      rw [unchanged] at prime
      have jl : 2≤j := by
        by_contra! h
        have one : j=1 := by omega
        rw [one,one_pow] at prime
        change Nat.Prime 1 at prime
        norm_num at prime
      exact ih j smaller jl prime
    · exact ⟨k,hk,ten,no_three he prime,prime⟩

theorem normalized_search (e : ℕ) (he : 2≤e) :
    (∃ k : ℕ, 2≤k ∧ (rev (k^e)).Prime) ↔ Seed e := by
  constructor
  · rintro ⟨k,hk,prime⟩
    exact strip he hk prime
  · rintro ⟨k,hk,_,_,prime⟩
    exact ⟨k,hk,prime⟩

private def Checked (e : ℕ) : Prop := e=3 ∨ e=4 ∨ e=5 ∨ e=7 ∨ e=10

private theorem checked {e : ℕ} (h : Checked e) : ∃ k : ℕ, 2≤k ∧ (rev (k^e)).Prime := by
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact ⟨5,by decide,by change Nat.Prime 521; norm_num⟩
  · exact ⟨2,by decide,by change Nat.Prime 61; norm_num⟩
  · exact ⟨2,by decide,by change Nat.Prime 23; norm_num⟩
  · exact ⟨2,by decide,by change Nat.Prime 821; norm_num⟩
  · exact ⟨2,by decide,by change Nat.Prime 4201; norm_num⟩

def H1 : Prop := ∀ e : ℕ, 3≤e → Even e → ¬ Checked e → Seed e
def H2 : Prop := ∀ e : ℕ, 3≤e → Odd e → ¬ Checked e → Seed e

theorem main : H1 → H2 → OMA.R_oeis_a088112_R1.H2 := by
  intro even odd e he
  by_cases h : Checked e
  · exact checked h
  apply (normalized_search e (by omega)).2
  rcases Nat.even_or_odd e with p | p
  · exact even e he p h
  · exact odd e he p h

end OMA.R_oeis_a088112_R1_H2_R1
