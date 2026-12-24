import OMAReductions.R_Erdos647_erdos_647_R1_H2_R3

/-! Each violation contributes at least the threshold binomial
coefficient. Expand the moment as a divisor sum, retain nonnegative
charges and collect centers in residue classes before dividing. -/
namespace SieveMoment647
open Finset OMA.R_Erdos647_erdos_647_R1_H2_R3

def coeff (r d : ℕ) : ℤ := ∑ z ∈ d.divisorsAntidiagonal,
  ArithmeticFunction.moebius z.1 * ((z.2.divisors.card.choose r : ℕ) : ℤ)

def charge (U k r : ℕ) (B : ℕ → ℕ → ℕ) : ℕ :=
  (∑ d ∈ Icc 1 (U-k), (coeff r d).toNat * B d (k%d)) / ((k+3).choose r)

def fails (S : Finset ℕ) (k : ℕ) := S.filter (fun n => k < n ∧ k+2 < (n-k).divisors.card)

theorem inversion (r m : ℕ) (hp : 0 < m) :
    ∑ d ∈ m.divisors, coeff r d = (m.divisors.card.choose r : ℤ) := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := coeff r)
    (g := fun n => (n.divisors.card.choose r : ℤ))).mpr (fun _ _ => rfl)
  exact h m hp

theorem moment (r m : ℕ) (hp : 0 < m) :
    m.divisors.card.choose r ≤ ∑ d ∈ m.divisors, (coeff r d).toNat := by
  have h : (m.divisors.card.choose r : ℤ) ≤ ∑ d ∈ m.divisors, ((coeff r d).toNat : ℤ) := by
    rw [← inversion r m hp]
    exact sum_le_sum fun d _ => by omega
  exact_mod_cast h

theorem single {k n U r : ℕ} (lt : k < n) (le : n ≤ U) (high : k+2 < (n-k).divisors.card) :
    (k+3).choose r ≤ ∑ d ∈ Icc 1 (U-k), if n%d=k%d then (coeff r d).toNat else 0 := by
  calc
    _ ≤ (n-k).divisors.card.choose r := Nat.choose_le_choose _ high
    _ ≤ ∑ d ∈ (n-k).divisors, (coeff r d).toNat := moment r (n-k) (by omega)
    _ ≤ _ := by
      rw [← sum_filter]
      apply sum_le_sum_of_subset
      intro d hd
      have dv := Nat.dvd_of_mem_divisors hd
      have low := Nat.pos_of_mem_divisors hd
      have upper := Nat.le_of_dvd (by omega : 0 < n-k) dv
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨low,by omega⟩,
        ((Nat.modEq_iff_dvd' lt.le).mpr dv).symm⟩

theorem population : H1 := by
  intro U k r S B hr hu hb
  change (fails S k).card ≤ charge U k r B
  unfold charge
  apply (Nat.le_div_iff_mul_le (Nat.choose_pos hr)).mpr
  calc
    _ = ∑ _n ∈ fails S k, (k+3).choose r := by simp
    _ ≤ ∑ n ∈ fails S k, ∑ d ∈ Icc 1 (U-k), if n%d=k%d then (coeff r d).toNat else 0 := by
      apply sum_le_sum
      intro n hn
      obtain ⟨mem,lt,high⟩ := mem_filter.mp hn
      exact single lt (hu n mem) high
    _ ≤ ∑ n ∈ S, ∑ d ∈ Icc 1 (U-k), if n%d=k%d then (coeff r d).toNat else 0 :=
      sum_le_sum_of_subset (filter_subset ..)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro d hd
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_left _ (hb d hd)
end SieveMoment647

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R1_H2_R3.H1 := SieveMoment647.population
