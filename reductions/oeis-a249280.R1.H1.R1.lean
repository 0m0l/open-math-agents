import OMAReductions.R_oeis_a249280_R1
import Mathlib.Data.Nat.Digits.Lemmas

/-! Trailing zeros disappear from the reversed summand. Express every
positive seed as a power of ten times a seed with a nonzero last digit.
The zero-tail orbits can then be started directly at their first sum. -/
namespace OMA.R_oeis_a249280_R1_H1_R1
open OMA.S_oeis_a249280

private def covers (n : ℕ) : Prop :=
  ∀ d : Fin 9, d.val+1 ∈ Nat.digits 10 n

private theorem strip {n : ℕ} (hn : 0<n) :
    ∃ t r : ℕ, 0<r ∧ ¬10∣r ∧ n=10^t*r := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : 10∣n
    · obtain ⟨r,eq⟩ := h
      have rp : 0<r := by omega
      obtain ⟨e,s,sp,units,rep⟩ := ih r (by omega) rp
      exact ⟨e+1,s,sp,units,by rw [eq,rep,pow_succ']; ring⟩
    · exact ⟨0,n,hn,h,by simp⟩

private theorem first {r : ℕ} (t : ℕ) (hr : 0<r) :
    revAdd (10^t*r) = 10^t*r+Nat.ofDigits 10 (Nat.digits 10 r).reverse := by
  unfold revAdd
  rw [Nat.digits_base_pow_mul (by decide : 1<10) hr,List.reverse_append,List.reverse_replicate]
  simp [Nat.ofDigits_append,Nat.ofDigits_replicate_zero]

def H1 : Prop := ∃ T : ℕ, ∀ r : ℕ, 0<r → ¬10∣r →
  ∃ k≤T, covers (revAdd^[k] r)

def H2 : Prop := ∃ T : ℕ, ∀ (t r : ℕ), 0<t → 0<r → ¬10∣r →
  ∃ k≤T, covers (revAdd^[k] (10^t*r+Nat.ofDigits 10 (Nat.digits 10 r).reverse))

theorem main : H1 → H2 → OMA.R_oeis_a249280_R1.H1 := by
  rintro ⟨A,plain⟩ ⟨B,padded⟩
  refine ⟨max A (B+1),?_⟩
  intro n hn
  obtain ⟨t,r,hr,units,eq⟩ := strip hn
  cases t with
  | zero =>
      have nr : n.val=r := by simpa using eq
      obtain ⟨k,hk,hit⟩ := plain r hr units
      exact ⟨⟨k,by have h := hk.trans (le_max_left A (B+1)); omega⟩,by simpa only [nr,covers] using hit⟩
  | succ t =>
      obtain ⟨k,hk,hit⟩ := padded (t+1) r (by omega) hr units
      rw [← first (t+1) hr,← Function.iterate_succ_apply] at hit
      exact ⟨⟨k+1,by have h := hk.trans (Nat.le_succ _); have hb := le_max_right A (B+1); omega⟩,
        by simpa only [eq,covers,Nat.succ_eq_add_one] using hit⟩

end OMA.R_oeis_a249280_R1_H1_R1
