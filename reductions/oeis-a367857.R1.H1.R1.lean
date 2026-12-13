import OMAReductions.R_oeis_a367857_R1
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.List.Palindrome

/-! The four low bits of a power of three depend on its exponent
modulo four. A palindrome must have their reversed value as its
four-bit prefix. This restricts each exponent class to one interval. -/
namespace OMA.R_oeis_a367857_R1_H1_R1

private def digits (n : ℕ) : List ℕ := Nat.digits 2 (3^n)

private def topFour (n : ℕ) : ℕ := 3^n/2^((digits n).length-4)

private def mask (r : ℕ) : ℕ :=
  if r=0 then 8 else if r=1 then 12 else if r=2 then 9 else 13

private theorem periodic (n : ℕ) : 3^n ≡ 3^(n%4) [MOD 16] := by
  have period : 3^4 ≡ 1 [MOD 16] := by decide
  calc
    3^n = (3^4)^(n/4)*3^(n%4) := by
      rw [← pow_mul,← pow_add,show 4*(n/4)+n%4=n by omega]
    _ ≡ 3^(n%4) [MOD 16] := by
      simpa only [one_pow,one_mul] using
        (period.pow (n/4)).mul (Nat.ModEq.refl (3^(n%4)))

private theorem low_at {n j : ℕ} (small : j≤3) :
    3^n/2^j%2=3^(n%4)/2^j%2 := by
  have div : (2:ℕ)^(j+1)∣16 :=
    pow_dvd_pow (2:ℕ) (show j+1≤4 by omega)
  have h := (periodic n).of_dvd div
  have eq := congrArg (fun a : ℕ => a / 2^j)
    (show 3^n%2^(j+1)=3^(n%4)%2^(j+1) from h)
  simpa only [pow_succ, Nat.mod_mul_right_div_self] using eq

private theorem mirrored {xs : List ℕ} (pal : xs.Palindrome) {i j : ℕ}
    (eq : i+j+1=xs.length) : xs.getD i 0=xs.getD j 0 := by
  have h := List.getElem?_reverse' (l:=xs) eq
  rw [pal.reverse_eq] at h
  simpa only [List.getD_eq_getElem?_getD] using congrArg (fun a : Option ℕ => a.getD 0) h

private theorem long {n : ℕ} (hn : 4≤n) : 4≤(digits n).length := by
  have upper := Nat.lt_base_pow_length_digits (b:=2) (m:=3^n) (by decide)
  have lower : (3:ℕ)^4≤3^n := Nat.pow_le_pow_right (by decide) hn
  by_contra! short
  have small := Nat.pow_le_pow_right (by decide : 0<2) (show (digits n).length≤3 by omega)
  change 3^n < 2^(digits n).length at upper
  omega

theorem prefix_of_palindrome {n : ℕ} (hn : 4≤n) (pal : (digits n).Palindrome) :
    topFour n=mask (n%4) := by
  have len := long hn
  have localDigit (i : ℕ) (hi : i≤3) : topFour n/2^i%2=3^(n%4)/2^(3-i)%2 := by
    have h := mirrored pal (i:=3-i) (j:=(digits n).length-4+i) (by omega)
    change (Nat.digits 2 (3^n)).getD (3-i) 0 =
      (Nat.digits 2 (3^n)).getD ((digits n).length-4+i) 0 at h
    simp only [Nat.getD_digits _ _ (by decide : 2≤2)] at h
    unfold topFour
    rw [Nat.div_div_eq_div_mul,← pow_add,← h]
    exact low_at (by omega)
  have upper : topFour n<16 := by
    unfold topFour
    apply (Nat.div_lt_iff_lt_mul (by positivity)).2
    change 3^n < 2^4*2^((digits n).length-4)
    rw [←pow_add,show 4+((digits n).length-4)=(digits n).length by omega]
    exact Nat.lt_base_pow_length_digits (by decide)
  have table : ∀ r : Fin 4, ∀ a : Fin 16,
      (∀ i : Fin 4, a.val/2^i.val%2=3^r.val/2^(3-i.val)%2) →
      a.val=mask r.val := by
    unfold mask
    decide +kernel
  exact table ⟨n%4,by omega⟩ ⟨topFour n,upper⟩ fun i =>
    localDigit i.val (Nat.le_of_lt_succ i.isLt)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem finite {n : ℕ} (lo : 4≤n) (hi : n≤32) : ¬ (digits n).Palindrome := by
  have table : ∀ i : Fin 33, 4 ≤ i.val → (digits i.val).reverse ≠ digits i.val := by
    decide +kernel
  exact fun pal => table ⟨n,by omega⟩ lo pal.reverse_eq

def H1 : Prop := ∀ n : ℕ, 33≤n → Even n → topFour n=mask (n%4) → ¬ (digits n).Palindrome
def H2 : Prop := ∀ n : ℕ, 33≤n → Odd n → topFour n=mask (n%4) → ¬ (digits n).Palindrome

theorem main : H1 → H2 → OMA.R_oeis_a367857_R1.H1 := by
  intro even odd n lo pal
  change (digits n).Palindrome at pal
  by_cases small : n≤32
  · exact finite (by omega) small pal
  have filter := prefix_of_palindrome (by omega) pal
  rcases Nat.even_or_odd n with h | h
  · exact even n (by omega) h filter pal
  · exact odd n (by omega) h filter pal

end OMA.R_oeis_a367857_R1_H1_R1
