import OMAStatements.S_mo_247724
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

open Filter Topology OMA.S_mo_247724
open scoped TensorProduct
variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

private theorem chen (v w : E) (A C : E ⊗[ℝ] E) :
    quad (v+w) (A+C+v ⊗ₜ[ℝ] w) = quad v A + quad w C := by
  simp only [quad, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add,
    TensorProduct.comm_tmul]
  abel

private theorem flipMap (J : E →ₗ[ℝ] F) (A : E ⊗[ℝ] E) :
    TensorProduct.comm ℝ F F (TensorProduct.map J J A) =
      TensorProduct.map J J (TensorProduct.comm ℝ E E A) := by
  induction A using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem defect (s l r : Cell E) (b : ℝ) (h : controlled s l r b) :
    |term s - (term l + term r)| ≤ b := by
  obtain ⟨hv, ha, ht, hd, he, hb⟩ := h
  have eq : term s - (term l + term r) =
      -((r.θ r.v - l.θ r.v - l.D (l.v ⊗ₜ[ℝ] r.v)) + (r.D-l.D) r.A +
        (r.η-l.η) (quad r.v r.A) / 2) := by
    simp only [term, pairValue, hv, ha, ht, hd, he, chen, map_add, LinearMap.sub_apply]
    ring
  rw [eq, abs_neg]
  exact (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans hb)

private theorem halve (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (2*n), f i =
      ∑ i ∈ Finset.range n, (f (2*i) + f (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_247724.main := by
  intro E F _ _ _ _
  refine ⟨chen, ?_, ?_⟩
  · intro J H hH v A θ D η c M B
    have hc : H A + (2 : ℝ)⁻¹ • H B = c := by
      simp only [c, B, quad, map_sub, hH]
      module
    refine ⟨hc, ?_, ?_⟩
    · simp only [quad, B, M, TensorProduct.add_tmul, TensorProduct.tmul_add,
        map_sub, TensorProduct.map_tmul, flipMap]
      abel
    · rw [← hc]
      simp only [pairValue, LinearMap.add_apply, LinearMap.comp_apply, map_add,
        map_smul, smul_eq_mul]
      ring
  · intro X K ρ hr hx
    have hc : CauchySeq (sums X) := by
      apply cauchySeq_of_le_geometric ρ K hr
      intro n
      simp only [Real.dist_eq, sums, pow_succ' (2 : ℕ) n, halve, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun i hi => defect _ _ _ _ (hx n i
        (Finset.mem_range.mp hi))).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
        mul_div_cancel₀ _ (pow_ne_zero n (two_ne_zero : (2 : ℝ) ≠ 0))]
    obtain ⟨I,hI⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨I,hI,fun T hT => by simpa using hT.add hI⟩
