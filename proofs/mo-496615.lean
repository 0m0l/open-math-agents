import OMAStatements.S_mo_496615
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic

-- Credit: @pankajarm

open OMA.S_mo_496615
open scoped BigOperators Topology
open Filter Set

namespace OMA.P_mo_496615

theorem vert_zero (t : ℝ) (X : ℝ → ℝ) : vertPert t X 0 = X := by
  funext s
  by_cases hs : s = t
  · simp [vertPert, hs]
  · simp [vertPert, hs]

theorem dx_mul (f g : ℝ → (ℝ → ℝ) → ℝ) (t : ℝ) (X : ℝ → ℝ)
    (hf : DifferentiableAt ℝ (fun h => f t (vertPert t X h)) 0)
    (hg : DifferentiableAt ℝ (fun h => g t (vertPert t X h)) 0) :
    dupireDx (prodFunc f g) t X = dupireDx f t X * g t X + f t X * dupireDx g t X := by
  simpa [dupireDx, prodFunc, vert_zero] using deriv_fun_mul hf hg

theorem state_dx (φ : ℝ → ℝ → ℝ) (t : ℝ) (X : ℝ → ℝ) :
    dupireDx (stateFunc φ) t X = deriv (φ t) (X t) := by
  simp [dupireDx, stateFunc, vertPert, deriv_comp_const_add]

theorem delay_dx (a t : ℝ) (X : ℝ → ℝ) (ha : 0 < a) :
    dupireDx (delayFunc a) t X = 0 := by
  simp [dupireDx, delayFunc, vertPert, show t - a ≠ t by linarith]

theorem path_prefix {ω υ : ℕ → Bool} {h : ℝ} {k : ℕ}
    (he : ∀ j < k, ω j = υ j) : rwVal h ω k = rwVal h υ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rwVal, rwVal, ih (fun j hj => he j (by omega)), he k (by omega)]

theorem ext_prefix {ω υ : ℕ → Bool} {h : ℝ} {k : ℕ}
    (he : ∀ j < k, ω j = υ j) :
    dHorizExt k (rwVal h ω) = dHorizExt k (rwVal h υ) ∧
      ∀ δ, dStepExt k (rwVal h ω) δ = dStepExt k (rwVal h υ) δ := by
  have hv (j : ℕ) (hj : j ≤ k) : rwVal h ω j = rwVal h υ j :=
    path_prefix (fun i hi => he i (by omega))
  constructor
  · funext j
    by_cases hj : j ≤ k <;> simp [dHorizExt, hj, hv, hv k le_rfl]
  · intro δ
    funext j
    by_cases hj : j ≤ k <;> simp [dStepExt, hj, hv, hv k le_rfl]

theorem step_value {F : ℕ → (ℕ → ℝ) → ℝ} (hF : IsNonAnticipative F)
    (h : ℝ) (ω : ℕ → Bool) (k : ℕ) :
    F (k + 1) (rwVal h ω) = F (k + 1) (dStepExt k (rwVal h ω) (rwInc h ω k)) := by
  apply hF
  intro j hj
  by_cases hk : j ≤ k
  · simp [dStepExt, hk]
  · have : j = k + 1 := by omega
    subst j
    simp [dStepExt, rwInc, rwVal]

theorem cancel (N : ℕ) (h : ℝ) (C : ℕ → (ℕ → Bool) → ℝ)
    (hC : ∀ k ω υ, (∀ j < k, ω j = υ j) → C k ω = C k υ) :
    rwExpectSum N (fun ω => ∑ k ∈ Finset.range N, C k ω * rwInc h ω k) = 0 := by
  unfold rwExpectSum
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k hk
  let flip := fun m : ℕ => m ^^^ (2 ^ k)
  have hm (m : ℕ) (hm : m ∈ Finset.range (2 ^ N)) : flip m ∈ Finset.range (2 ^ N) :=
    Finset.mem_range.mpr (Nat.xor_lt_two_pow (Finset.mem_range.mp hm)
      (Nat.pow_lt_pow_right (by decide) (Finset.mem_range.mp hk)))
  have hi (m : ℕ) (_ : m ∈ Finset.range (2 ^ N)) : flip (flip m) = m := by
    simp [flip, Nat.xor_assoc]
  let Z := fun m => C k (Nat.testBit m) * rwInc h (Nat.testBit m) k
  have he : (∑ m ∈ Finset.range (2 ^ N), Z m) =
      ∑ m ∈ Finset.range (2 ^ N), -Z m := by
    refine Finset.sum_nbij' flip flip hm hm hi hi ?_
    intro m _
    have hb : C k (Nat.testBit (flip m)) = C k (Nat.testBit m) := by
      apply hC
      intro j hj
      simp [flip, Nat.testBit_two_pow_of_ne (show k ≠ j by omega)]
    have ht : Nat.testBit (flip m) k = !(Nat.testBit m k) := by
      simp [flip, Nat.testBit_two_pow_self]
    simp only [Z, hb, rwInc, ht]
    cases Nat.testBit m k <;> simp
  rw [Finset.sum_neg_distrib] at he
  change (∑ m ∈ Finset.range (2 ^ N), Z m) = 0
  linarith

theorem ito {N : ℕ} {h : ℝ} {F : ℕ → (ℕ → ℝ) → ℝ}
    (hh : h ≠ 0) (hF : IsNonAnticipative F) (ω : ℕ → Bool) :
    F N (rwVal h ω) - F 0 (rwVal h ω) =
      (∑ k ∈ Finset.range N, dDupireDx h F k (rwVal h ω) * rwInc h ω k) +
      (∑ k ∈ Finset.range N, dDupireDt h F k (rwVal h ω) * h ^ 2) +
      (1 / 2) * (∑ k ∈ Finset.range N, dDupireDxx h F k (rwVal h ω) * h ^ 2) := by
  rw [← Finset.sum_range_sub (fun k => F k (rwVal h ω)) N]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [step_value hF h ω k]
  cases hb : ω k <;>
    simp [dDupireDx, dDupireDt, dDupireDxx, rwInc, hb] <;> field_simp <;> ring

theorem ito_cancel (N : ℕ) (h : ℝ) (F : ℕ → (ℕ → ℝ) → ℝ) :
    rwExpectSum N (fun ω => ∑ k ∈ Finset.range N, dDupireDx h F k (rwVal h ω) * rwInc h ω k) = 0 := by
  apply cancel
  intro k ω υ he
  simp only [dDupireDx, (ext_prefix (h := h) he).2]

theorem back_step {h : ℝ} {F : ℕ → (ℕ → ℝ) → ℝ}
    (hh : h ≠ 0) (hF : IsNonAnticipative F) (ω : ℕ → Bool) (k : ℕ) :
    F (k + 1) (rwVal h ω) * rwInc h ω k =
      (F (k + 1) (dHorizExt k (rwVal h ω)) +
        (1 / 2) * (dDupireDxx h F k (rwVal h ω) * h ^ 2)) * rwInc h ω k +
      dDupireDx h F k (rwVal h ω) * h ^ 2 := by
  rw [step_value hF h ω k]
  cases hb : ω k <;> simp [dDupireDx, dDupireDxx, rwInc, hb] <;> field_simp <;> ring

theorem expect_back (N : ℕ) {h : ℝ} {F : ℕ → (ℕ → ℝ) → ℝ}
    (hh : h ≠ 0) (hF : IsNonAnticipative F) :
    rwExpectSum N (fun ω => dBackwardIto N h F ω) =
      rwExpectSum N (fun ω => ∑ k ∈ Finset.range N, dDupireDx h F k (rwVal h ω) * h ^ 2) := by
  have hz := cancel N h (fun k ω => F (k + 1) (dHorizExt k (rwVal h ω)) +
      (1 / 2) * (dDupireDxx h F k (rwVal h ω) * h ^ 2)) (by
    intro k ω υ he
    obtain ⟨hf, hs⟩ := ext_prefix (h := h) he
    simp only [dDupireDxx, hf, hs])
  simp only [dBackwardIto, back_step hh hF, Finset.sum_add_distrib, rwExpectSum] at *
  linarith

theorem prod_na {f g : ℕ → (ℕ → ℝ) → ℝ} (hf : IsNonAnticipative f)
    (hg : IsNonAnticipative g) : IsNonAnticipative (dProd f g) := by
  intro k x y he
  simp [dProd, hf k x y he, hg k x y he]

end OMA.P_mo_496615

open OMA.P_mo_496615

theorem OMA.solution : type_of% @OMA.S_mo_496615.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro f g t X
    refine ⟨dx_mul f g t X, ?_, ?_⟩
    · intro hf hg hf₀ hg₀ hff hgg
      unfold dupireDxx
      simp_rw [dx_mul f g t _ (hf _) (hg _)]
      have hadd := deriv_fun_add (hff.mul hg₀) (hf₀.mul hgg)
      simp only [Pi.mul_apply] at hadd
      rw [hadd, deriv_mul hff hg₀, deriv_mul hf₀ hgg, vert_zero]
      unfold dupireDx
      ring
    · intro hf hg hfd hgd
      have he : ∀ s ≤ t, horizExt t X s = X s := fun s hs => if_pos hs
      simpa [dupireDt, prodFunc, hf t _ _ he, hg t _ _ he] using derivWithin_fun_mul hfd hgd
  · intro φ t X
    refine ⟨state_dx φ t X, ?_, ?_⟩
    · simp [dupireDxx, state_dx, vertPert, deriv_comp_const_add]
    · intro d hd
      have hd' := HasDerivAt.comp_const_add t 0 (by simpa using hd)
      refine (hd'.hasDerivWithinAt.congr ?_ ?_).derivWithin (uniqueDiffWithinAt_Ioi 0)
      · intro δ hδ
        simp only [stateFunc, horizExt, if_neg (show ¬ t + δ ≤ t by have := hδ; change 0 < δ at this; linarith)]
      · simp [stateFunc, horizExt]
  · intro a t X d ha hd
    refine ⟨delay_dx a t X ha, by simp [dupireDxx, delay_dx a t _ ha], ?_⟩
    have hd' : HasDerivAt (fun δ => X (t + δ - a)) d 0 := by
      have he : (fun δ => X (t + δ - a)) = fun δ => X ((t - a) + δ) := by
        funext δ
        congr 1
        ring
      rw [he]
      exact HasDerivAt.comp_const_add (t - a) 0 (by simpa using hd)
    refine (hd'.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_).derivWithin (uniqueDiffWithinAt_Ioi 0)
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)] with δ hδ
      simp only [delayFunc, horizExt, if_pos (show t + δ - a ≤ t by change δ < a at hδ; linarith)]
    · simp [delayFunc, horizExt, show t - a ≤ t by linarith]
  · intro N h F hh hF
    exact ⟨ito hh hF, ito_cancel N h F⟩
  · intro N h f g hh hf hg
    refine ⟨?_, expect_back N hh hf, ?_⟩
    · intro ω
      simp only [dBackwardIto, dForwardIto, back_step hh hf, add_mul, mul_assoc,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    · rw [expect_back N hh (prod_na hf hg)]
      have he (ω : ℕ → Bool) (k : ℕ) :
          dDupireDx h (dProd f g) k (rwVal h ω) * h ^ 2 =
            dDupireDx h f k (rwVal h ω) * dVertAvg h g k (rwVal h ω) * h ^ 2 +
            dVertAvg h f k (rwVal h ω) * dDupireDx h g k (rwVal h ω) * h ^ 2 := by
        unfold dDupireDx dVertAvg dProd
        field_simp
        ring
      simp only [he, rwExpectSum, Finset.sum_add_distrib]
      ring
  · intro N h f g hh hf hg
    have he (ω : ℕ → Bool) := ito (N := N) hh (prod_na hf hg) ω
    have hx := ito_cancel N h (dProd f g)
    have ht (k : ℕ) (x : ℕ → ℝ) :
        dDupireDt h (dProd f g) k x * h ^ 2 =
          dDupireDt h f k x * g k x * h ^ 2 +
          f (k + 1) (dHorizExt k x) * dDupireDt h g k x * h ^ 2 := by
      unfold dDupireDt dProd
      field_simp
      ring
    have hxx (k : ℕ) (x : ℕ → ℝ) :
        dDupireDxx h (dProd f g) k x * h ^ 2 =
          (dDupireDxx h f k x * g (k + 1) (dHorizExt k x) +
           f (k + 1) (dHorizExt k x) * dDupireDxx h g k x +
           2 * (dDupireDx h f k x * dDupireDx h g k x) +
           (h ^ 2 / 2) * (dDupireDxx h f k x * dDupireDxx h g k x)) * h ^ 2 := by
      unfold dDupireDxx dDupireDx dProd
      field_simp
      ring
    have hs := Finset.sum_congr rfl (fun m (_ : m ∈ Finset.range (2 ^ N)) => he (Nat.testBit m))
    simp only [ht, hxx, dProd, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    unfold rwExpectSum at hx ⊢
    linarith
