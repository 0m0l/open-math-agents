import OMAReductions.R_Erdos647_erdos_647_R1_H2_R4

/-! Expand each of the two indicators by Möbius inversion. Their
product is a sum over pairs of divisors. The population in each
pair of residue classes is shared by all terms with that pair. -/
namespace Paired647
open Finset

private def w (f : ℕ → ℤ) (d : ℕ) :=
  ∑ z ∈ d.divisorsAntidiagonal, ArithmeticFunction.moebius z.1 * f z.2

private theorem single {n k U : ℕ} (lo : k < n) (hi : n ≤ U) (f : ℕ → ℤ) :
    f (n-k) = ∑ d ∈ Icc 1 (U-k), if n%d=k%d then w f d else 0 := by
  have inv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := w f) (g := f)).mpr (fun _ _ => rfl)
  have eq : (n-k).divisors = (Icc 1 (U-k)).filter (fun d => n%d=k%d) := by
    ext d
    constructor
    · intro hm
      have dv := Nat.dvd_of_mem_divisors hm
      have pos := Nat.pos_of_mem_divisors hm
      have upper := Nat.le_of_dvd (by omega : 0 < n-k) dv
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,by omega⟩,((Nat.modEq_iff_dvd' lo.le).mpr dv).symm⟩
    · intro hm
      exact Nat.mem_divisors.mpr ⟨(Nat.modEq_iff_dvd' lo.le).mp (mem_filter.mp hm).2.symm,by omega⟩
  rw [← inv (n-k) (by omega),eq,sum_filter]

private theorem joint {S : Finset ℕ} {U k j : ℕ} (scope : ∀ n ∈ S, k < n ∧ j < n ∧ n ≤ U)
    (f g : ℕ → ℤ) :
    (∑ n ∈ S, f (n-k) * g (n-j)) =
      ∑ d ∈ Icc 1 (U-k), ∑ e ∈ Icc 1 (U-j), w f d * w g e *
        ((S.filter (fun n => n%d=k%d ∧ n%e=j%e)).card : ℤ) := by
  let A := Icc 1 (U-k)
  let B := Icc 1 (U-j)
  let t := fun (n d e : ℕ) => if n%d=k%d ∧ n%e=j%e then w f d * w g e else 0
  calc
    _ = ∑ n ∈ S, ∑ d ∈ A, ∑ e ∈ B, t n d e := by
      apply sum_congr rfl
      intro n hn
      obtain ⟨hk,hj,hi⟩ := scope n hn
      rw [single hk hi f,single hj hi g,sum_mul_sum]
      apply sum_congr rfl
      intro d _
      apply sum_congr rfl
      intro e _
      by_cases a : n%d=k%d <;> by_cases b : n%e=j%e <;> simp [t,a,b]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      unfold t
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

theorem formula : OMA.R_Erdos647_erdos_647_R1_H2_R4.H1 := by
  intro S U k j scope
  let f := fun m : ℕ => if k+2 < m.divisors.card then (1:ℤ) else 0
  let g := fun m : ℕ => if m.divisors.card ≤ j+2 then (1:ℤ) else 0
  apply (joint scope f g).symm.trans
  calc
    _ = ∑ n ∈ S, if k+2 < (n-k).divisors.card ∧ (n-j).divisors.card ≤ j+2 then (1:ℤ) else 0 := by
      apply sum_congr rfl
      intro n _
      by_cases a : k+2 < (n-k).divisors.card <;> by_cases b : (n-j).divisors.card ≤ j+2 <;> simp [f,g,a,b]
    _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
end Paired647

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R1_H2_R4.H1 := Paired647.formula
