import OMAStatements.S_mo_338884
import Mathlib

namespace OMA.R_mo_338884_R1
open Filter Polynomial ArithmeticFunction
open scoped Topology BigOperators

private theorem polynomial_summable (q : Polynomial ℤ) (hd : 2 ≤ q.natDegree) :
    Summable (fun n : ℕ => (moebius (n+1) : ℝ) /
      (q.map (Int.castRingHom ℝ)).eval ((n : ℝ)+1)) := by
  let P := q.map (Int.castRingHom ℝ)
  have deg : P.natDegree = q.natDegree :=
    natDegree_map_eq_of_injective (Int.cast_injective (α := ℝ)) _
  have summ : Summable (fun n : ℕ => ((n : ℝ)^P.natDegree)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by omega)
  have equ := P.isEquivalent_atTop_lead.inv.comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have den : Summable (fun n : ℕ => (P.eval (n : ℝ))⁻¹) := by
    apply summable_of_isEquivalent_nat _ equ
    simpa [Function.comp_def, mul_inv_rev] using summ.mul_right (P.leadingCoeff)⁻¹
  have weighted : Summable (fun n : ℕ => (moebius n : ℝ) / P.eval (n : ℝ)) := by
    apply Summable.of_norm_bounded den.norm
    intro n
    rw [div_eq_mul_inv, norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    simpa only [Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one (R := ℝ),
      Int.cast_le] using (show |(moebius n : ℤ)| ≤ 1 from abs_moebius_le_one)
  simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 weighted

private theorem monomial_identity (k : ℕ) (hk : 2 ≤ k) :
    let s := ∑' n : ℕ, (moebius (n+1) : ℝ) / ((n : ℝ)+1)^k
    (s : ℂ) * riemannZeta k = 1 := by
  have hr : 1 < (k : ℂ).re := by simpa using (show (1 : ℝ) < k by exact_mod_cast (by omega : 1 < k))
  let f : ℕ → ℂ := fun n => (moebius n : ℂ)
  have hs : LSeriesSummable f (k : ℂ) := ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hr
  have e := LSeries_one_mul_Lseries_moebius hr
  rw [LSeries_one_eq_riemannZeta hr] at e
  have zero : LSeries.term f (k : ℂ) 0 = 0 := rfl
  have shift := (show Summable (LSeries.term f (k : ℂ)) from hs).sum_add_tsum_nat_add 1
  change (∑' n : ℕ, (moebius (n+1) : ℝ) / ((n : ℝ)+1)^k : ℝ) * riemannZeta k = 1
  rw [mul_comm, ← e]
  congr 1
  change _ = ∑' n : ℕ, LSeries.term f (k : ℂ) n
  rw [← shift]
  simp only [Finset.sum_range_one, zero, zero_add]
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n)]
  simp [f, Complex.cpow_natCast]


private theorem transcendental_zeta (hpi : Transcendental ℚ Real.pi)
    (hodd : ∀ m : ℕ, 1 ≤ m → Transcendental ℚ (riemannZeta (2*m+1))) (k : ℕ) (hk : 2 ≤ k) :
    Transcendental ℚ (riemannZeta k) := by
  by_cases he : Even k
  · obtain ⟨m, hm⟩ := he
    have hm0 : m ≠ 0 := by omega
    have hkm : k = 2*m := by omega
    let a : ℚ := (-1)^(m+1) * 2^(2*m-1) * _root_.bernoulli (2*m) / (2*m).factorial
    have factor : riemannZeta k = (a : ℂ) * (Real.pi : ℂ)^(2*m) := by
      rw [hkm, Nat.cast_mul, Nat.cast_two, riemannZeta_two_mul_nat hm0]
      dsimp [a]
      push_cast
      ring
    have hz : riemannZeta k ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by
      simpa using (show (1:ℝ) < k by exact_mod_cast (by omega : 1 < k)))
    have ha : (a : ℂ) ≠ 0 := fun h => hz (by simp [factor,h])
    intro alg
    have hpow : IsAlgebraic ℚ ((Real.pi : ℂ) ^ (2*m)) := by
      have v := (isAlgebraic_algebraMap (A := ℂ) a).inv.mul alg
      change IsAlgebraic ℚ ((a : ℂ)⁻¹ * riemannZeta k) at v
      simpa [factor, ← mul_assoc, ha] using v
    exact hpi ((isAlgebraic_algHom_iff (IsScalarTower.toAlgHom ℚ ℝ ℂ)
      Complex.ofReal_injective).1 (hpow.of_pow (by omega)))
  · have eqn : k = 2*(k/2)+1 := by rw [Nat.even_iff] at he; omega
    have hz := hodd (k/2) (by omega)
    simpa only [← Nat.cast_one (R := ℂ), ← Nat.cast_two (R := ℂ), ← Nat.cast_mul,
      ← Nat.cast_add, ← eqn] using hz

/-- Transcendence of pi, the classical input for even powers. -/
def H1 : Prop := Transcendental ℚ Real.pi

/-- Odd zeta values at positive odd integers greater than one. -/
def H2 : Prop := ∀ k : ℕ, 1 ≤ k → Transcendental ℚ (riemannZeta (2*k+1))

/-- Transcendence of the sum for denominators with a nonzero lower coefficient. -/
def H3 : Prop := ∀ q : Polynomial ℤ, 2 ≤ q.natDegree →
    q ≠ C q.leadingCoeff * X ^ q.natDegree →
    (∀ x : ℝ, 1 < x → 0 < (q.map (Int.castRingHom ℝ)).eval x) → q.eval 1 ≠ 0 →
    Transcendental ℚ (∑' n : ℕ, (moebius (n+1) : ℝ) /
      (q.map (Int.castRingHom ℝ)).eval ((n : ℝ)+1))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_338884.main := by
  intro hpi hodd hother q hd hp h1
  have summ := polynomial_summable q hd
  refine ⟨_, summ.hasSum, ?_⟩
  by_cases hm : q = C q.leadingCoeff * X ^ q.natDegree
  · let a := q.leadingCoeff
    let k := q.natDegree
    let s := ∑' n : ℕ, (moebius (n+1) : ℝ) / ((n : ℝ)+1)^k
    have ha : a ≠ 0 := by
      intro h
      have : q = 0 := leadingCoeff_eq_zero.mp h
      simp [this] at hd
    have rha : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    have form (x : ℝ) : (q.map (Int.castRingHom ℝ)).eval x = (a : ℝ)*x^k := by
      calc
        _ = ((C a * X ^ k : Polynomial ℤ).map (Int.castRingHom ℝ)).eval x :=
          congrArg (fun Q : Polynomial ℤ => (Q.map (Int.castRingHom ℝ)).eval x) hm
        _ = _ := by simp
    simp_rw [form, div_mul_eq_div_div_swap]
    rw [tsum_div_const]
    change Transcendental ℚ (s/(a : ℝ))
    intro alg
    have aa : IsAlgebraic ℚ (a : ℝ) := by
      simpa using (isAlgebraic_algebraMap (A := ℝ) (a : ℚ))
    have hs : IsAlgebraic ℚ s := by simpa [rha] using alg.mul aa
    have prod : (s : ℂ) * riemannZeta k = 1 := monomial_identity k hd
    have inv : riemannZeta k = (s : ℂ)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      simpa [mul_comm] using prod
    exact transcendental_zeta hpi hodd k hd (inv ▸ (hs.algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ)).inv)
  · exact hother q hd hm hp h1

end OMA.R_mo_338884_R1
