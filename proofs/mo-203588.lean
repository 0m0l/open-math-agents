import OMAStatements.S_mo_203588

open OMA.S_mo_203588
open scoped BigOperators

namespace OMA.X_mo_203588

abbrev Marginals (n : ℕ) := (Diagonal n → ℝ) × (Diagonal n → ℝ)

end OMA.X_mo_203588

open OMA.X_mo_203588

theorem OMA.solution : type_of% @OMA.S_mo_203588.main := by
  classical
  intro n a b
  constructor
  · rintro ⟨w, hw, hsum, ha, hb⟩ u v c hc
    have regroup (g : Cell n → Diagonal n) (f : Diagonal n → ℝ) :
        (∑ i, f i * ∑ p with g p = i, w p) = ∑ p, f (g p) * w p := by
      simp_rw [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      simp
    simp_rw [← ha, ← hb, regroup]
    rw [← Finset.sum_add_distrib, ← one_mul c, ← hsum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro p _
    rw [← add_mul]
    simpa only [mul_comm c (w p)] using mul_le_mul_of_nonneg_right (hc p) (hw p).1
  · intro h
    let L : (Cell n → ℝ) →ₗ[ℝ] Marginals n :=
      { toFun := fun w => ⟨fun i => ∑ p with anti p = i, w p, fun i => ∑ p with diag p = i, w p⟩
        map_add' := by intros; ext i <;> simp [Finset.sum_add_distrib]
        map_smul' := by intros; ext i <;> simp [Finset.mul_sum] }
    let m : Cell n → Marginals n := fun p => (Pi.single (anti p) 1, Pi.single (diag p) 1)
    have hvertex (p : Cell n) : L (Pi.single p 1) = m p := by
      ext i <;> simp [L, m, Pi.single_apply] <;> congr 1 <;> exact propext eq_comm
    have himage : L '' stdSimplex ℝ (Cell n) = convexHull ℝ (Set.range m) := by
      rw [← convexHull_rangle_single_eq_stdSimplex, LinearMap.image_convexHull, ← Set.range_comp]
      have he : L ∘ (fun p : Cell n => Pi.single p (1 : ℝ)) = m := funext hvertex
      rw [he]
    have hpoint : ((a, b) : Marginals n) ∈ convexHull ℝ (Set.range m) := by
      by_contra hn
      obtain ⟨ℓ, c, hl, hlt⟩ := geometric_hahn_banach_closed_point
        (convex_convexHull ℝ (Set.range m)) ((Set.finite_range m).isClosed_convexHull ℝ) hn
      let u : Diagonal n → ℝ := fun i => ℓ (Pi.single i 1, 0)
      let v : Diagonal n → ℝ := fun i => ℓ (0, Pi.single i 1)
      have heval (x y : Diagonal n → ℝ) :
          ℓ ((x, y) : Marginals n) = (∑ i, u i * x i) + ∑ i, v i * y i := by
        have h₁ : (∑ i : Diagonal n, x i • ((Pi.single i 1, 0) : Marginals n)) = (x, 0) := by
          ext i <;> simp [Pi.single_apply, Finset.sum_apply, Prod.fst_sum, Prod.snd_sum]
        have h₂ : (∑ i : Diagonal n, y i • ((0, Pi.single i 1) : Marginals n)) = (0, y) := by
          ext i <;> simp [Pi.single_apply, Finset.sum_apply, Prod.fst_sum, Prod.snd_sum]
        calc
          ℓ ((x, y) : Marginals n) = ℓ (((x, 0) : Marginals n) + (0, y)) := by simp
          _ = _ := by rw [map_add, ← h₁, ← h₂, map_sum, map_sum]; simp only [map_smul, smul_eq_mul, u, v, mul_comm]
      have hp (p : Cell n) : u (anti p) + v (diag p) ≤ c := by
        have hh : ℓ (m p) < c := hl _ (subset_convexHull ℝ _ (Set.mem_range_self p))
        have he : m p = ((Pi.single (anti p) 1, 0) : Marginals n) + (0, Pi.single (diag p) 1) := by
          simp [m]
        rw [he, map_add] at hh
        exact hh.le
      exact (not_le_of_gt hlt) ((heval a b).trans_le (h u v c hp))
    rw [← himage] at hpoint
    obtain ⟨w, hw, he⟩ := hpoint
    refine ⟨w, (fun p => mem_Icc_of_mem_stdSimplex hw p), hw.2, ?_, ?_⟩
    · intro i
      exact congrArg (fun z : Marginals n => z.1 i) he
    · intro i
      exact congrArg (fun z : Marginals n => z.2 i) he
