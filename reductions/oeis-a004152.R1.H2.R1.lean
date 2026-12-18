import OMAReductions.R_oeis_a004152_R1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Strip the factorial's trailing decimal zeros using Legendre's
valuation formula, then split the significant digits into consecutive
low and high halves. Their separate lower discrepancy estimates add. -/
namespace OMA.R_oeis_a004152_R1_H2_R1
open OMA.S_oeis_a004152 (a)
open Filter

private theorem decimalFactor (n : ℕ) : 10^(padicValNat 5 n.factorial)∣n.factorial := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have cmp : padicValNat 5 n.factorial ≤ padicValNat 2 n.factorial := by
    rw [padicValNat_factorial (p:=5) (Nat.lt_succ_of_le (Nat.log_le_self 5 n)),
      padicValNat_factorial (p:=2) (Nat.lt_succ_of_le (Nat.log_le_self 2 n))]
    apply Finset.sum_le_sum
    intro i _
    exact Nat.div_le_div_left (Nat.pow_le_pow_left (by decide : 2≤5) i) (by positivity)
  have d₂ := (Nat.pow_dvd_pow 2 cmp).trans (pow_padicValNat_dvd (p:=2) (n:=n.factorial))
  have d₅ := pow_padicValNat_dvd (p:=5) (n:=n.factorial)
  rw [show (10:ℕ)=2*5 by decide,mul_pow]
  exact ((by decide : Nat.Coprime 2 5).pow _ _).mul_dvd_of_dvd_of_dvd d₂ d₅

private def significant (n : ℕ) : List ℕ :=
  Nat.digits 10 (n.factorial / 10^(padicValNat 5 n.factorial))

private theorem decimalSplit (n : ℕ) :
    Nat.digits 10 n.factorial = List.replicate (padicValNat 5 n.factorial) 0 ++ significant n := by
  have eq := Nat.mul_div_cancel' (decimalFactor n)
  have pos : 0<n.factorial / 10^(padicValNat 5 n.factorial) :=
    Nat.pos_of_mul_pos_left (eq.symm ▸ Nat.factorial_pos n)
  unfold significant
  conv_lhs => rw [← eq,Nat.digits_base_pow_mul (by decide : 1<10) pos]

private noncomputable def discrepancy (ds : List ℕ) : ℝ :=
  9/2*(ds.length:ℝ)-(ds.sum:ℝ)

private def low (n : ℕ) : List ℕ := (significant n).take ((significant n).length/2)
private def high (n : ℕ) : List ℕ := (significant n).drop ((significant n).length/2)

def H1 : Prop := ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, discrepancy (low n) ≤ C*Real.log n

def H2 : Prop := ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, discrepancy (high n) ≤ C*Real.log n

private theorem addDiscrepancies (n : ℕ) :
    discrepancy (low n)+discrepancy (high n) =
    9/2*(((Nat.digits 10 n.factorial).length:ℝ)-padicValNat 5 n.factorial)-(a n:ℝ) := by
  have split : low n ++ high n=significant n := List.take_append_drop _ _
  have gapA : discrepancy (low n)+discrepancy (high n)=discrepancy (significant n) := by
    rw [← split]
    simp only [discrepancy,List.length_append,List.sum_append,Nat.cast_add]
    ring
  have aeq : a n=(Nat.digits 10 n.factorial).sum := rfl
  rw [gapA,aeq,decimalSplit n]
  simp only [discrepancy,List.length_append,List.length_replicate,List.sum_append,List.sum_replicate,
    nsmul_zero,zero_add,Nat.cast_add]
  ring

theorem main : H1 → H2 → OMA.R_oeis_a004152_R1.H2 := by
  rintro ⟨C,hC⟩ ⟨D,hD⟩
  refine ⟨C+D,?_⟩
  filter_upwards [hC,hD] with n lowBound highBound
  rw [← addDiscrepancies,add_mul]
  exact add_le_add lowBound highBound

end OMA.R_oeis_a004152_R1_H2_R1
