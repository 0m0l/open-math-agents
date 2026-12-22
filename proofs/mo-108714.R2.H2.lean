import OMAReductions.R_mo_108714_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Packing bound for a separated family in Euclidean space, with exponent `p = 2 * n`.

Scale by `c` so that two points with the same coordinate floors `⌊c * x k⌋` are closer than `ε`.
Then `i ↦ (k ↦ ⌊c * v i k⌋)` is injective into `Fin n → ℤ`. Each coordinate floor `m` satisfies
`(|m| + 1) ^ 2 ≤ (2 * c ^ 2 + 8) * (1 + ‖v i‖ ^ 2)`, so the summand is at most the product over
`k` of `(2 * c ^ 2 + 8) / (|m_k| + 1) ^ 2`. This product is summable on `Fin n → ℤ`.
-/

open OMA.S_mo_108714

namespace SeparatedPacking

/-- The weight `A / (|m| + 1) ^ 2` on the integers. -/
private noncomputable def wt (A : ℝ) (m : ℤ) : ℝ := A * (1 / ((m.natAbs : ℝ) + 1) ^ 2)

private theorem wt_nonneg {A : ℝ} (hA : 0 ≤ A) (m : ℤ) : 0 ≤ wt A m := by
  unfold wt
  exact mul_nonneg hA (by positivity)

private theorem wt_summable (A : ℝ) : Summable (wt A) := by
  have h0 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow (p := 2)).mpr one_lt_two
  have h1 : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).mpr h0
  have hs : Summable (fun n : ℕ => A * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) := h1.mul_left A
  refine Summable.of_nat_of_neg ?_ ?_
  · refine hs.congr (fun n => ?_)
    simp [wt]
  · refine hs.congr (fun n => ?_)
    simp [wt]

/-- A product of a nonnegative summable weight over the coordinates is summable. -/
private theorem pi_summable (h : ℤ → ℝ) (hs : Summable h) (h0 : ∀ m, 0 ≤ h m) :
    ∀ n : ℕ, Summable (fun z : Fin n → ℤ => ∏ k, h (z k)) := by
  intro n
  induction n with
  | zero => exact Summable.of_finite
  | succ n ih =>
      have hf0 : (0 : ℤ → ℝ) ≤ h := fun m => h0 m
      have hg0 : (0 : (Fin n → ℤ) → ℝ) ≤ fun z : Fin n → ℤ => ∏ k, h (z k) :=
        fun z => Finset.prod_nonneg (fun k _ => h0 (z k))
      have hF : Summable (fun x : ℤ × (Fin n → ℤ) => h x.1 * ∏ k, h (x.2 k)) :=
        Summable.mul_of_nonneg (f := h) (g := fun z : Fin n → ℤ => ∏ k, h (z k)) hs ih hf0 hg0
      have hinj : Function.Injective
          (fun z : Fin (n + 1) → ℤ => ((z 0, fun k : Fin n => z k.succ) : ℤ × (Fin n → ℤ))) := by
        intro z z' hzz
        funext k
        refine Fin.cases ?_ (fun j => ?_) k
        · exact congrArg Prod.fst hzz
        · exact congrFun (congrArg Prod.snd hzz) j
      refine (hF.comp_injective hinj).congr (fun z => ?_)
      simp only [Function.comp_apply, Fin.prod_univ_succ]

private theorem natAbs_floor_le (x : ℝ) : ((⌊x⌋.natAbs : ℕ) : ℝ) ≤ |x| + 1 := by
  rw [Nat.cast_natAbs, Int.cast_abs]
  have h1 := Int.floor_le x
  have h2 := Int.sub_one_lt_floor x
  rw [abs_le]
  constructor
  · linarith [neg_abs_le x]
  · linarith [le_abs_self x]

/-- The square of the summand is at most the weight of each coordinate floor. -/
private theorem weight_le {n : ℕ} (v : Euclidean n) (c : ℝ) (hc : 0 ≤ c) (k : Fin n) :
    ((Real.sqrt (1 + ‖v‖ ^ 2))⁻¹) ^ 2 ≤ wt (2 * c ^ 2 + 8) ⌊c * v k⌋ := by
  have hvk : |v k| ≤ ‖v‖ := by
    have h := PiLp.norm_apply_le v k
    rwa [Real.norm_eq_abs] at h
  have hN : ((⌊c * v k⌋.natAbs : ℕ) : ℝ) ≤ c * ‖v‖ + 1 := by
    have h := natAbs_floor_le (c * v k)
    rw [abs_mul, abs_of_nonneg hc] at h
    linarith [mul_le_mul_of_nonneg_left hvk hc]
  have hN0 : (0 : ℝ) ≤ ((⌊c * v k⌋.natAbs : ℕ) : ℝ) := Nat.cast_nonneg _
  have hpos : (0 : ℝ) < 1 + ‖v‖ ^ 2 := by positivity
  have hM0 : (0 : ℝ) ≤ ((⌊c * v k⌋.natAbs : ℕ) : ℝ) + 1 := by linarith
  have hM : ((⌊c * v k⌋.natAbs : ℕ) : ℝ) + 1 ≤ c * ‖v‖ + 2 := by linarith
  have hM2 : (((⌊c * v k⌋.natAbs : ℕ) : ℝ) + 1) ^ 2 ≤ (c * ‖v‖ + 2) ^ 2 :=
    pow_le_pow_left₀ hM0 hM 2
  have hM2pos : (0 : ℝ) < (((⌊c * v k⌋.natAbs : ℕ) : ℝ) + 1) ^ 2 := by positivity
  rw [inv_pow, Real.sq_sqrt hpos.le]
  unfold wt
  rw [mul_one_div, inv_eq_one_div, div_le_div_iff₀ hpos hM2pos]
  nlinarith [sq_nonneg (c * ‖v‖ - 2), sq_nonneg c, sq_nonneg ‖v‖,
    mul_nonneg (sq_nonneg c) (sq_nonneg ‖v‖)]

/-- Two points with the same scaled coordinate floors are closer than `ε`. -/
private theorem dist_lt_of_floor_eq {n : ℕ} (x y : Euclidean n) (c ε : ℝ) (hc : 0 < c)
    (hε : 0 < ε) (hcε : (n : ℝ) * (1 / c) ^ 2 < ε ^ 2)
    (h : (fun k : Fin n => ⌊c * x k⌋) = (fun k : Fin n => ⌊c * y k⌋)) : dist x y < ε := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_lt' hε]
  have hk : ∀ k : Fin n, dist (x k) (y k) ^ 2 ≤ (1 / c) ^ 2 := by
    intro k
    have hfl : ⌊c * x k⌋ = ⌊c * y k⌋ := congrFun h k
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor hfl
    rw [← mul_sub, abs_mul, abs_of_pos hc] at h1
    have h2 : |x k - y k| ≤ 1 / c := by
      rw [le_div_iff₀ hc]
      linarith
    rw [Real.dist_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  calc ∑ k, dist (x k) (y k) ^ 2 ≤ ∑ _k : Fin n, (1 / c) ^ 2 :=
        Finset.sum_le_sum (fun k _ => hk k)
    _ = (n : ℝ) * (1 / c) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ < ε ^ 2 := hcε

private theorem exists_scale (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ (n : ℝ) * (1 / c) ^ 2 < ε ^ 2 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  refine ⟨((n : ℝ) + 1) / ε, div_pos hn1 hε, ?_⟩
  have hsq : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
  rw [one_div_div, div_pow, ← mul_div_assoc, div_lt_iff₀ hsq]
  nlinarith [mul_pos (pow_pos hε 2) (show (0 : ℝ) < (n : ℝ) ^ 2 + n + 1 by positivity)]

end SeparatedPacking

open SeparatedPacking in
theorem OMA.solution : OMA.R_mo_108714_R2.H2 := by
  rintro n ι v ⟨ε, hε, hsep⟩
  obtain ⟨c, hc, hcε⟩ := exists_scale n ε hε
  refine ⟨2 * n, ?_⟩
  have hinj : Function.Injective (fun i : ι => (fun k : Fin n => ⌊c * v i k⌋)) := by
    intro i j hij
    by_contra hne
    have hlt : dist (v i) (v j) < ε := dist_lt_of_floor_eq (v i) (v j) c ε hc hε hcε hij
    exact absurd (hsep i j hne) (not_le.mpr hlt)
  have hA : (0 : ℝ) ≤ 2 * c ^ 2 + 8 := by positivity
  have hsum := (pi_summable (wt (2 * c ^ 2 + 8)) (wt_summable _)
    (fun m => wt_nonneg hA m) n).comp_injective hinj
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) hsum
  show ((Real.sqrt (1 + ‖v i‖ ^ 2))⁻¹) ^ (2 * n) ≤
    ∏ k : Fin n, wt (2 * c ^ 2 + 8) ⌊c * v i k⌋
  calc ((Real.sqrt (1 + ‖v i‖ ^ 2))⁻¹) ^ (2 * n)
      = ∏ _k : Fin n, ((Real.sqrt (1 + ‖v i‖ ^ 2))⁻¹) ^ 2 := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    _ ≤ ∏ k : Fin n, wt (2 * c ^ 2 + 8) ⌊c * v i k⌋ :=
        Finset.prod_le_prod (fun k _ => by positivity)
          (fun k _ => weight_le (v i) c hc.le k)
