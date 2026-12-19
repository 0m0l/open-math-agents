import OMAReductions.R_oeis_a004152_R1_H1_R1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Strip the factorial's trailing zeros. The digit-sum upper discrepancy
is then the excess of weighted high digits over their complementary low
digits, split between the outer and inner digit pairs. -/
namespace OMA.R_oeis_a004152_R1_H1_R1_H2_R1
open OMA.S_oeis_a004152 (a)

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

private def outerHigh (ds : List ℕ) : ℕ := 9*ds.count 9+7*ds.count 8
private def outerLow (ds : List ℕ) : ℕ := 9*ds.count 0+7*ds.count 1
private def innerHigh (ds : List ℕ) : ℕ := 5*ds.count 7+3*ds.count 6+ds.count 5
private def innerLow (ds : List ℕ) : ℕ := 5*ds.count 2+3*ds.count 3+ds.count 4

private theorem balance (ds : List ℕ) (digits : ∀ d∈ds, d<10) :
    2*ds.sum+outerLow ds+innerLow ds = 9*ds.length+outerHigh ds+innerHigh ds := by
  induction ds with
  | nil => decide
  | cons d ds ih =>
    have hd := digits d List.mem_cons_self
    have rest := ih (fun t ht => digits t (List.mem_cons_of_mem _ ht))
    interval_cases d <;>
      simp [outerLow,outerHigh,innerLow,innerHigh] at rest ⊢ <;> omega

def H1 : Prop := ∃ K N : ℕ, ∀ n≥N,
  outerHigh (significant n) ≤ outerLow (significant n)+K*n.log2

def H2 : Prop := ∃ K N : ℕ, ∀ n≥N,
  innerHigh (significant n) ≤ innerLow (significant n)+K*n.log2

theorem main : H1 → H2 → OMA.R_oeis_a004152_R1_H1_R1.H2 := by
  rintro ⟨K,N,hK⟩ ⟨L,M,hL⟩
  refine ⟨K+L,max N M,?_⟩
  intro n hn
  have b := balance (significant n) (fun d hd => Nat.digits_lt_base (by decide : 1<10) hd)
  have outer := hK n ((le_max_left _ _).trans hn)
  have inner := hL n ((le_max_right _ _).trans hn)
  have aeq : a n=(Nat.digits 10 n.factorial).sum := rfl
  rw [aeq,decimalSplit n,Nat.add_mul,← Nat.log2_eq_log_two]
  simp only [List.length_append,List.length_replicate,List.sum_append,List.sum_replicate,nsmul_zero,zero_add]
  omega

end OMA.R_oeis_a004152_R1_H1_R1_H2_R1
