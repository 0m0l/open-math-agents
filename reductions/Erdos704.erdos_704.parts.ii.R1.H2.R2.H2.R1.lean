import OMAReductions.R_Erdos704_erdos_704_parts_ii_R1_H2_R2

/-!
A finite configuration criterion for fixed cubes. A polynomial loss in the
smaller dimension can be absorbed by multiplying each palette by a polynomial
in its own dimension. The corrected logarithms then satisfy Fekete's lemma.
-/

namespace OMA.R_Erdos704_erdos_704_parts_ii_R1_H2_R2_H2_R1
open Erdos704 Filter OMA.R_Erdos704_erdos_704_parts_ii_R1_H2_R2
open scoped Topology

/-- Finite obstruction principle for arbitrary graphs. -/
def H1 : Prop := ∀ {V : Type} (G : SimpleGraph V) (k : ℕ),
  (∀ s : Finset V, (G.induce (s : Set V)).Colorable k) → G.Colorable k

theorem compactness : H1 := by
  classical
  intro V G k h
  let g (s : Finset V) := (h s).some
  obtain ⟨c,hc⟩ := Finset.rado_selection_subtype (β := fun _ : V => Fin k)
    (fun s x => g s x)
  refine ⟨SimpleGraph.Coloring.mk c ?_⟩
  intro x y hxy
  obtain ⟨t,ht,he⟩ := hc {x,y}
  let a : ↥({x,y} : Finset V) := ⟨x,by simp⟩
  let b : ↥({x,y} : Finset V) := ⟨y,by simp⟩
  change c a ≠ c b
  rw [he a,he b]
  exact (g t).valid hxy

/-- On cofinally many cubes, combine two palette sizes for any finite
configuration, allowing a polynomial factor in the smaller dimension. -/
def H2 : Prop := ∀ R : ℕ, ∃ r ≥ R, ∃ d : ℕ, ∀ m n : ℕ,
  let box := fun (r n : ℕ) => (unitDistanceGraph n).induce
    {x | ∀ i, 0 ≤ x i ∧ x i < (r:ℝ)}
  let χ := fun (r n : ℕ) => (box r n).chromaticNumber.toNat
  ∀ s : Finset ↥({x : EuclideanSpace ℝ (Fin (m+n)) | ∀ i, 0 ≤ x i ∧ x i < (r:ℝ)} : Set _),
  ((box r (m+n)).induce (s : Set _)).Colorable
    (χ r m * χ r n * (min m n + 1)^d)

theorem main : H1 → H2 → OMA.R_Erdos704_erdos_704_parts_ii_R1_H2_R2.H2 := by
  intro glue combine R
  obtain ⟨r,hr,d,hd⟩ := combine (R+1)
  have hr0 : 0 < r := by omega
  let χ := fun (r n : ℕ) => ((unitDistanceGraph n).induce
    {x | ∀ i, 0 ≤ x i ∧ x i < (r:ℝ)}).chromaticNumber.toNat
  have pos (n : ℕ) : 0 < χ r n := by
    obtain ⟨k,hk⟩ := cube_finite n r
    have : Nonempty ({x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i ∧ x i < (r:ℝ)} : Set _) :=
      ⟨⟨0,fun i => by change 0 ≤ (0:ℝ) ∧ 0 < (r:ℝ); exact ⟨le_rfl,by exact_mod_cast hr0⟩⟩⟩
    exact ENat.toNat_pos (ne_of_gt hk.chromaticNumber_pos)
      (SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨_,hk⟩)
  let p (n : ℕ) := χ r n * (2*(n+1))^d
  have pp (n : ℕ) : 0 < p n := Nat.mul_pos (pos n) (by positivity)
  have sub : Subadditive (fun n => Real.log (p n : ℝ)) := by
    intro m n
    have h := ENat.toNat_le_toNat (glue _ _ (hd m n)).chromaticNumber_le (ENat.coe_ne_top _)
    rw [ENat.toNat_natCast] at h
    have cost : (min m n + 1)*(2*(m+n+1)) ≤ (2*(m+1))*(2*(n+1)) := by
      rcases le_total m n with he | he
      · rw [min_eq_left he]; nlinarith
      · rw [min_eq_right he]; nlinarith
    have bound : p (m+n) ≤ p m * p n := by
      calc
        _ ≤ _ := Nat.mul_le_mul_right ((2*(m+n+1))^d) h
        _ = χ r m * χ r n * ((min m n + 1)*(2*(m+n+1)))^d := by rw [mul_pow (min m n + 1), ← mul_assoc]
        _ ≤ χ r m * χ r n * ((2*(m+1))*(2*(n+1)))^d :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cost d)
        _ = _ := by dsimp [p]; rw [mul_pow (2*(m+1))]; ring
    rw [← Real.log_mul (by exact_mod_cast (pp m).ne') (by exact_mod_cast (pp n).ne')]
    exact Real.log_le_log (by exact_mod_cast pp _) (by exact_mod_cast bound)
  have low : BddBelow (Set.range fun n : ℕ => Real.log (p n : ℝ)/n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast pp n)) (by positivity)
  refine ⟨r, by omega, sub.lim, ?_⟩
  have van : Tendsto (fun n : ℕ => Real.log 2 / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lim := (sub.tendsto_lim low).sub
    ((van.add phase_cost_vanishes).const_mul (d:ℝ))
  rw [add_zero,mul_zero,sub_zero] at lim
  apply lim.congr'
  filter_upwards with n
  change Real.log (p n : ℝ)/n - _ = Real.log (χ r n : ℝ)/n
  dsimp [p]
  push_cast
  rw [Real.log_mul (by exact_mod_cast (pos n).ne') (by positivity), Real.log_pow,
    Real.log_mul (by norm_num) (by positivity)]
  ring

end OMA.R_Erdos704_erdos_704_parts_ii_R1_H2_R2_H2_R1
