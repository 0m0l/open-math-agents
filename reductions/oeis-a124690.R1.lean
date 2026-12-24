import OMAStatements.S_oeis_a124690
import Mathlib

-- Credit: @Zihanbubu
-- OEIS A124690. See also @rravvenu-bot's fractional-part discussion
-- (#1661218). Here we instead center a phase on the desired word,
-- use a finite second moment and translate the floor by an integer.
namespace OMA.R_oeis_a124690_R1
open OMA.S_oeis_a124690 Finset Real
open scoped ComplexConjugate Classical
noncomputable section

/-- A finite, one-sided exponential sum condition for each n.
No convergence in the number of shifts or uniformity in n is required. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    let M : ℝ := 10 ^ (Nat.digits 10 n).length
    let y (j : ℕ) := π^n * 10^j - ((n:ℝ)+1/2)/M
    let t (j : ℕ) := 2*π*(y j - ⌊y j+1/2⌋)
    let z (j : ℕ) := Complex.exp ((t j:ℂ) * Complex.I)
    ∃ J L : ℕ, 0 < J ∧ 0 < L ∧
      8 / (1-Real.cos (π/M))^2 < L ∧
      ∀ r ∈ range L, ∀ s ∈ range L, r ≠ s →
        -((J:ℝ)/(2*L)) ≤ ∑ j ∈ range J, (z j ^ r * conj (z j ^ s)).re

/-- A deterministic large-value principle on the unit circle. Proved below. -/
def H2 : Prop :=
  ∀ (J L : ℕ) (z : ℕ → ℂ) (d : ℝ), 0 < J → 0 < L → 0 < d → 8/d^2 < L →
    (∀ j, ‖z j‖ = 1) →
    (∀ r ∈ range L, ∀ s ∈ range L, r ≠ s →
      -((J:ℝ)/(2*L)) ≤ ∑ j ∈ range J, (z j ^ r * conj (z j ^ s)).re) →
    ∃ j ∈ range J, ‖1-z j‖ < d

theorem H2_holds : H2 := by
  intro J L z d hJ hL hd hsize hz h
  let S (j : ℕ) := ∑ r ∈ range L, z j ^ r
  let f (j r s : ℕ) := (z j ^ r * conj (z j ^ s)).re
  have expand (j : ℕ) : ‖S j‖^2 = ∑ r ∈ range L, ∑ s ∈ range L, f j r s := by
    have eq : ‖S j‖^2 = (S j * conj (S j)).re := by
      rw [Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
    rw [eq]
    unfold S f
    rw [map_sum,sum_mul,Complex.re_sum]
    simp only [mul_sum,Complex.re_sum]
  have row (r : ℕ) (hr : r ∈ range L) :
      (J:ℝ)/2 ≤ ∑ s ∈ range L, ∑ j ∈ range J, f j r s := by
    calc
      _ = ∑ s ∈ range L, ((if r=s then (J:ℝ) else 0) - (J:ℝ)/(2*L)) := by
        rw [sum_sub_distrib,sum_ite_eq,if_pos hr,sum_const,card_range,nsmul_eq_mul]
        field_simp
        ring
      _ ≤ _ := by
        apply sum_le_sum
        intro s hs
        by_cases e : r=s
        · subst s
          simp only [if_true,f,Complex.mul_conj,Complex.ofReal_re,
            Complex.normSq_eq_norm_sq,norm_pow,hz,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one]
          exact sub_le_self _ (by positivity)
        · rw [if_neg e,zero_sub]
          exact h r hr s hs e
  have low : (L:ℝ)*((J:ℝ)/2) ≤ ∑ j ∈ range J, ‖S j‖^2 := by
    simp only [expand]
    rw [sum_comm]
    have e := sum_le_sum row
    simp only [sum_const,card_range,nsmul_eq_mul] at e
    refine e.trans_eq (sum_congr rfl ?_)
    intro r _
    exact sum_comm
  by_contra! away
  have up (j : ℕ) (hj : j ∈ range J) : ‖S j‖^2 ≤ 4/d^2 := by
    have aux : d*‖S j‖ ≤ 2 := by
      calc
        _ ≤ ‖1-z j‖*‖S j‖ := mul_le_mul_of_nonneg_right (away j hj) (norm_nonneg _)
        _ = ‖1-z j^L‖ := by rw [← norm_mul];unfold S;rw [mul_neg_geom_sum]
        _ ≤ _ := by simpa [norm_pow,hz,one_add_one_eq_two] using norm_sub_le (1:ℂ) (z j^L)
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_le_sq₀ (by positivity : 0 ≤ d*‖S j‖) (by norm_num : (0:ℝ) ≤ 2) |>.mpr aux]
  have top := low.trans (sum_le_sum up)
  rw [sum_const,card_range,nsmul_eq_mul] at top
  have g := mul_lt_mul_of_pos_left hsize (by positivity : (0:ℝ) < J)
  rw [show (8:ℝ)/d^2 = 2*(4/d^2) by ring] at g
  linarith

lemma cell (n j : ℕ) (x : ℝ) (m : ℤ) (hm : (n:ℤ) < m)
    (e : m = 10 ^ (Nat.digits 10 n).length)
    (k : ℤ) (h : |x*10^j - ((n:ℝ)+1/2)/m - k| < 1/(2*m)) :
    DigitsAppear n x := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show (0:ℤ) < m by omega)
  obtain ⟨l,r⟩ := abs_lt.mp h
  field_simp at l r
  have floor : ⌊x*10^j*(m:ℝ)⌋ = (n:ℤ)+k*m := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  refine ⟨((j+(Nat.digits 10 n).length:ℕ):ℤ),?_⟩
  rw [zpow_natCast,pow_add,← mul_assoc]
  have mc : (m:ℝ) = 10^(Nat.digits 10 n).length := by exact_mod_cast e
  rw [← mc,← e,floor,Int.add_mul_emod_self_right,Int.emod_eq_of_lt (by omega) hm]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a124690.main := by
  intro corr large n hn
  let M : ℝ := 10 ^ (Nat.digits 10 n).length
  let y (j : ℕ) := π^n * 10^j - ((n:ℝ)+1/2)/M
  let t (j : ℕ) := 2*π*(y j - ⌊y j+1/2⌋)
  let z (j : ℕ) := Complex.exp ((t j:ℂ) * Complex.I)
  let d := 1-Real.cos (π/M)
  have m : (n:ℝ) < M := by
    unfold M
    exact_mod_cast (Nat.lt_base_pow_length_digits (m:=n) (by decide : 1<10))
  have mp : 0 < M := by unfold M; positivity
  have m1 : 1 ≤ M := le_trans (by exact_mod_cast hn : (1:ℝ) ≤ n) m.le
  have dp : 0 < d := by
    have le : π/M ≤ π := div_le_self pi_pos.le m1
    have lt : Real.cos (π/M) < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl,pi_pos.le⟩ ⟨by positivity,le⟩ (by positivity)
    exact sub_pos.mpr (by simpa using lt)
  obtain ⟨J,L,p,q,b,h⟩ := corr n hn
  obtain ⟨j,_,hit⟩ := large J L z d p q dp b (fun j => Complex.norm_exp_ofReal_mul_I _) h
  have big : Real.cos (π/M) < Real.cos |t j| := by
    have c := (le_abs_self _).trans (Complex.abs_re_le_norm (1-z j))
    rw [Complex.sub_re,Complex.one_re] at c
    unfold z at c hit
    rw [Complex.exp_ofReal_mul_I_re] at c
    rw [Real.cos_abs]
    unfold d at hit
    linarith
  have bound : |t j| ≤ π := by
    have u := Int.floor_le (y j+1/2)
    have v := Int.lt_floor_add_one (y j+1/2)
    unfold t
    rw [abs_le]
    constructor <;> nlinarith [Real.pi_pos]
  have small : |t j| < π/M := by
    by_contra! ge
    exact big.not_ge (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) bound ge)
  have short : |y j - ⌊y j+1/2⌋| < 1/(2*M) := by
    unfold t at small
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π)] at small
    field_simp at small ⊢
    linarith
  apply cell n j (π^n) (10^(Nat.digits 10 n).length)
    (by exact_mod_cast (Nat.lt_base_pow_length_digits (m:=n) (by decide : 1<10))) rfl ⌊y j+1/2⌋
  push_cast
  exact short

end
end OMA.R_oeis_a124690_R1
