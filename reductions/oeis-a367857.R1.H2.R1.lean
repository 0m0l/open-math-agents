import OMAReductions.R_oeis_a367857_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Digits.Lemmas

/-! Compute the two low digits from the power modulo the square of
the base. In a palindrome these also give the high digits, so most
expanded-length values can be rejected without reversing their digits. -/
namespace OMA.R_oeis_a367857_R1_H2_R1

private def value (n b : ℕ) : ℕ := (b+1)^n

private def digitCount (n b : ℕ) : ℕ := (Nat.digits b (value n b)).length

private theorem lowPower (n b : ℕ) : (b+1)^n ≡ 1+n*b [MOD b*b] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  have square : (b : ZMod (b*b)) * b = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_self]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,Nat.cast_succ]
    linear_combination (n : ZMod (b*b))*square

private theorem lowDigits {n b : ℕ} (base : 2≤b) :
    value n b%b=1 ∧ value n b/b%b=n%b := by
  have low := lowPower n b
  have one : value n b ≡ 1+n*b [MOD b*b] := low
  have units : value n b % b = (1+n*b) % b := one.of_dvd (dvd_mul_right b b)
  have h : (1+n*b)%b=1 := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hd := congrArg (fun x : ℕ => x/b) (show value n b%(b*b)=(1+n*b)%(b*b) from one)
  simp only [Nat.mod_mul_right_div_self] at hd
  rw [Nat.add_mul_div_right _ _ (by omega : 0<b), Nat.div_eq_of_lt (by omega : 1<b), zero_add] at hd
  exact ⟨units.trans h,hd⟩

private theorem mirror {D : List ℕ} (pal : D.Palindrome) {i j : ℕ}
    (index : i+j+1=D.length) : D.getD i 0=D.getD j 0 := by
  have h := List.getElem?_reverse' (l:=D) index
  rw [pal.reverse_eq] at h
  simpa only [List.getD_eq_getElem?_getD] using congrArg (fun a : Option ℕ => a.getD 0) h

private def OuterCheck (n b : ℕ) : Prop :=
  value n b / b^(digitCount n b-1) % b=1 ∧
  value n b / b^(digitCount n b-2) % b=n%b

theorem checked_outer_digits {n b : ℕ} (base : 2≤b) (len : 2≤digitCount n b)
    (pal : (Nat.digits b (value n b)).Palindrome) : OuterCheck n b := by
  have u := mirror pal (i:=0) (j:=digitCount n b-1) (by change 0 + (digitCount n b-1)+1=digitCount n b; omega)
  have t := mirror pal (i:=1) (j:=digitCount n b-2) (by change 1 + (digitCount n b-2)+1=digitCount n b; omega)
  simp only [Nat.getD_digits _ _ base,pow_zero,Nat.div_one,pow_one] at u t
  obtain ⟨u',t'⟩ := lowDigits (n:=n) base
  exact ⟨u.symm.trans u',t.symm.trans t'⟩

private theorem small {n b : ℕ} (lo : 4≤n) (hi : n≤12) (base : 3≤b) (lt : b<n) :
    ¬ (Nat.digits b (value n b)).Palindrome := by
  have table : ∀ i : Fin 13, ∀ j : Fin 12, 4 ≤ i.val → 3 ≤ j.val → j.val < i.val →
      (Nat.digits j.val (value i.val j.val)).reverse ≠ Nat.digits j.val (value i.val j.val) := by
    decide +kernel
  exact fun h => table ⟨n,by omega⟩ ⟨b,by omega⟩ lo base lt h.reverse_eq

def H1 : Prop := ∀ n b : ℕ, 13≤n → 3≤b → b<n → n+1<digitCount n b →
  Even (digitCount n b) → OuterCheck n b → ¬ (Nat.digits b (value n b)).Palindrome

def H2 : Prop := ∀ n b : ℕ, 13≤n → 3≤b → b<n → n+1<digitCount n b →
  Odd (digitCount n b) → OuterCheck n b → ¬ (Nat.digits b (value n b)).Palindrome

theorem main : H1 → H2 → OMA.R_oeis_a367857_R1.H2 := by
  intro even odd n b lo base lt len pal
  change n+1<digitCount n b at len
  change (Nat.digits b (value n b)).Palindrome at pal
  by_cases hn : n≤12
  · exact small (by omega) hn base lt pal
  have outer := checked_outer_digits (by omega : 2≤b) (by omega : 2≤digitCount n b) pal
  rcases Nat.even_or_odd (digitCount n b) with h | h
  · exact even n b (by omega) base lt len h outer pal
  · exact odd n b (by omega) base lt len h outer pal

end OMA.R_oeis_a367857_R1_H2_R1
