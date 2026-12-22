import OMAStatements.S_mo_86444
import Mathlib

-- Problem: mo-86444
-- Upstream: https://mathoverflow.net/questions/86444
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_86444 Matrix Filter
namespace OMA.Aux_mo_86444
noncomputable section
variable {h : ℕ} (w : Fin h → ℝ) (A : Matrix (Fin h) (Fin h) ℝ)
  (x y z : Fin h → ℝ) (a : ℝ)

def B (u v : Fin h → ℝ) := ∑ i, (w i)⁻¹ * u i * v i

lemma comm : B w x y = B w y x := by
  unfold B
  exact Finset.sum_congr rfl fun i _ => by ring

lemma subL : B w (x - y) z = B w x z - B w y z := by
  simp [B, mul_sub, sub_mul, Finset.sum_sub_distrib]

lemma subR : B w x (y - z) = B w x y - B w x z := by
  simp [B, mul_sub, Finset.sum_sub_distrib]

lemma scaleL : B w (a • x) y = a * B w x y := by
  simp only [B, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma scaleR : B w x (a • y) = a * B w x y := by
  rw [comm, scaleL, comm w y]

lemma pos (hw : ∀ i, 0 < w i) : 0 ≤ B w x x := by
  apply Finset.sum_nonneg
  intro i _
  rw [mul_assoc]
  exact mul_nonneg (inv_nonneg.mpr (hw i).le) (mul_self_nonneg _)

lemma adj (hb : ∀ i j, (w i)⁻¹ * A i j = (w j)⁻¹ * A j i) :
    B w (A *ᵥ x) y = B w x (A *ᵥ y) := by
  simp only [B, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  linear_combination x i * y j * hb j i

def E (b : ℝ) (u v : Fin h → ℝ) :=
  B w u u - B w u (A *ᵥ v) + b * B w v v

lemma energy (b : ℝ) (hb : ∀ i j, (w i)⁻¹ * A i j = (w j)⁻¹ * A j i) :
    E w A b (A *ᵥ x - b • y) x = b * E w A b x y := by
  simp only [E, subL, subR, scaleL, scaleR, adj w A x y hb]
  ring

lemma lower (b r n : ℝ) (hr : 0 < r) (hs : r ^ 2 = b)
    (hb : ∀ i j, (w i)⁻¹ * A i j = (w j)⁻¹ * A j i)
    (hq : ∀ v, B w v 1 = 0 → |B w v (A *ᵥ v)| ≤ 2 * r * B w v v)
    (hx : B w x 1 = 0) (hy : B w y 1 = 0) :
    n * B w x x - (n+1) * b * B w y y ≤ n * (n+1) * E w A b x y := by
  have H (t : ℝ) := hq (n • x - t • y) (by rw [subL, scaleL, scaleL, hx, hy]; ring)
  have p := (abs_le.mp (H (-((n+1)*r)))).2
  have m := (abs_le.mp (H ((n+1)*r))).1
  have sym : B w y (A *ᵥ x) = B w x (A *ᵥ y) := by rw [comm, adj w A x y hb]
  simp only [mulVec_sub, mulVec_smul, subL, subR, scaleL, scaleR, sym] at p m
  unfold E
  subst b
  apply le_of_mul_le_mul_left _ (show 0 < 4*r by positivity)
  linear_combination p + m

variable (l : ℕ)
def F (k : ℕ) := cyclicIsogenyMat l A k *ᵥ x

lemma step (k : ℕ) : F A x l (k+3) = A *ᵥ F A x l (k+2) - (l : ℝ) • F A x l (k+1) := by
  simp only [F, cyclicIsogenyMat, sub_mulVec, smul_mulVec, mulVec_mulVec]

lemma first : F A x l 1 = A *ᵥ x := by rw [F, cyclicIsogenyMat]
lemma second : F A x l 2 = A *ᵥ (A *ᵥ x) - ((l : ℝ)+1) • x := by
  rw [F, cyclicIsogenyMat, sub_mulVec, smul_mulVec, one_mulVec, mulVec_mulVec]

lemma rows (ha : A *ᵥ 1 = ((l : ℝ)+1) • (1 : Fin h → ℝ)) (k : ℕ) :
    F A 1 l (k+1) = ((l : ℝ)^k * (l+1)) • (1 : Fin h → ℝ) := by
  induction k using Nat.twoStepInduction with
  | zero => rw [first, ha, pow_zero, one_mul]
  | one =>
    rw [second, ha, mulVec_smul, ha, smul_smul, ← sub_smul]
    congr 1
    ring
  | more k ih jh =>
    rw [step, jh, ih, mulVec_smul, ha, smul_smul, smul_smul, ← sub_smul]
    congr 1
    ring

lemma center (ha : A *ᵥ 1 = ((l : ℝ)+1) • (1 : Fin h → ℝ))
    (hb : ∀ i j, (w i)⁻¹ * A i j = (w j)⁻¹ * A j i)
    (hx : B w x 1 = 0) (k : ℕ) : B w (F A x l (k+1)) 1 = 0 := by
  have H (u : Fin h → ℝ) : B w (A *ᵥ u) 1 = ((l : ℝ)+1) * B w u 1 := by
    rw [adj w A u 1 hb, ha, scaleR]
  induction k using Nat.twoStepInduction with
  | zero => rw [first, H, hx, mul_zero]
  | one => rw [second, subL, H, H, scaleL, hx]; ring
  | more k ih jh => rw [step, subL, H, scaleL, ih, jh]; ring

lemma boundE (hw : ∀ i, 0 < w i) (hl : 2 ≤ l)
    (hb : ∀ i j, (w i)⁻¹ * A i j = (w j)⁻¹ * A j i) (k : ℕ) :
    E w A l (F A x l (k+2)) (F A x l (k+1)) ≤ 4 * (l : ℝ)^(k+2) * B w x x := by
  induction k with
  | zero =>
    rw [second, first]
    have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
    have H : ((l : ℝ)+1)^2 ≤ 4 * (l : ℝ)^2 := by nlinarith
    simp only [E, subL, subR, scaleL, scaleR,
      ← adj w A x (A *ᵥ x) hb]
    rw [adj w A (A *ᵥ x) x hb]
    linear_combination mul_le_mul_of_nonneg_right H (pos w x hw) + pos w (A *ᵥ x) hw
  | succ k ih =>
    rw [show k.succ + 2 = k + 3 from rfl, step, energy w A _ _ _ hb]
    refine (mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg (α := ℝ) l)).trans_eq ?_
    ring

lemma bound (hw : ∀ i, 0 < w i) (hl : 2 ≤ l)
    (ha : A *ᵥ 1 = ((l : ℝ)+1) • (1 : Fin h → ℝ))
    (hb : ∀ i j, (w i)⁻¹ * A i j = (w j)⁻¹ * A j i)
    (hq : ∀ v, B w v 1 = 0 → |B w v (A *ᵥ v)| ≤ 2 * Real.sqrt l * B w v v)
    (hx : B w x 1 = 0) (k : ℕ) :
    B w (F A x l (k+1)) (F A x l (k+1)) ≤
      4 * ((k : ℝ)+1)^2 * (l : ℝ)^(k+1) * B w x x := by
  have hp : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have L := fun u v n => lower w A u v l (Real.sqrt l) n (Real.sqrt_pos.mpr hp)
    (Real.sq_sqrt hp.le) hb hq
  have C := center w A x l ha hb hx
  induction k with
  | zero =>
    have H := L _ _ 1 (C 0) hx
    rw [first, E] at H
    rw [first]
    norm_num at H ⊢
    linarith
  | succ k ih =>
    have H := L _ _ ((k : ℝ)+1) (C (k+1)) (C k)
    have U := mul_le_mul_of_nonneg_left (boundE w A x l hw hl hb k)
      (show 0 ≤ ((k : ℝ)+1) * (k+1+1) by positivity)
    have V := mul_le_mul_of_nonneg_left ih (show 0 ≤ ((k : ℝ)+1+1) * l by positivity)
    rw [Nat.cast_succ]
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < k+1 by positivity)
    linear_combination H + U + V

lemma spectral (hw : ∀ i, 0 < w i)
    (hs : ∀ v : Fin h → ℝ, (∑ i, (Real.sqrt (w i))⁻¹ * v i = 0) →
        |∑ i, ∑ j, v i * symmBrandt w A i j * v j| ≤
          2 * Real.sqrt l * ∑ i, (v i) ^ 2)
    (hx : B w x 1 = 0) :
    |B w x (A *ᵥ x)| ≤ 2 * Real.sqrt l * B w x x := by
  let v := fun i => x i / Real.sqrt (w i)
  have p (i) := Real.sqrt_pos.mpr (hw i)
  have e (i) : (Real.sqrt (w i))⁻¹ * v i = (w i)⁻¹ * x i := by
    unfold v
    field_simp [hw i, p i]
    rw [Real.sq_sqrt (hw i).le]
  have z : ∑ i, (Real.sqrt (w i))⁻¹ * v i = 0 := by
    simpa only [e, B, Pi.one_apply, mul_one] using hx
  convert hs v z using 2
  · simp only [B, mulVec, dotProduct, Finset.mul_sum, symmBrandt, of_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← e i]
    unfold v
    field_simp [ne_of_gt (p i), ne_of_gt (p j)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← e i]
    unfold v
    field_simp [p i]

lemma mass (hw : ∀ i, 0 < w i) (j : Fin h) : 0 < eichlerMass w := by
  exact Finset.sum_pos (fun i _ => inv_pos.mpr (hw i)) ⟨j, Finset.mem_univ _⟩

lemma entry (hw : ∀ i, 0 < w i) (hl : 2 ≤ l)
    (ha : A *ᵥ 1 = ((l : ℝ)+1) • (1 : Fin h → ℝ))
    (hb : ∀ i j, (w i)⁻¹ * A i j = (w j)⁻¹ * A j i)
    (hq : ∀ v, B w v 1 = 0 → |B w v (A *ᵥ v)| ≤ 2 * Real.sqrt l * B w v v)
    (k : ℕ) (i j : Fin h) :
    |cyclicIsogenyMat l A (k+1) i j - eichlerStationary w j * ((l : ℝ)^k * (l+1))| ≤
      Real.sqrt (w i / w j) * (2 * ((k : ℝ)+1) * (Real.sqrt l)^(k+1)) := by
  let d : Fin h → ℝ := fun m => if m = j then 1 else 0
  let c := eichlerStationary w j
  let u := d - c • (1 : Fin h → ℝ)
  have hc : 0 < c := div_pos (inv_pos.mpr (hw j)) (mass w hw j)
  have hd : B w d 1 = (w j)⁻¹ := by simp [B, d]
  have hu : B w u 1 = 0 := by
    unfold u
    rw [subL, scaleL, hd, show B w 1 1 = eichlerMass w by simp [B, eichlerMass]]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (mass w hw j).ne').symm
  have bu : B w u u ≤ (w j)⁻¹ := by
    calc
      _ = B w u d := by conv => lhs; rhs; unfold u
                        rw [subR, scaleR, hu, mul_zero, sub_zero]
      _ ≤ _ := by
        unfold u
        rw [subL, scaleL, comm w 1 d, hd, show B w d d = (w j)⁻¹ by simp [B, d]]
        exact sub_le_self _ (mul_nonneg hc.le (inv_nonneg.mpr (hw j).le))
  let v := F A u l (k+1)
  have hi : (w i)⁻¹ * v i * v i ≤ B w v v := by
    apply Finset.single_le_sum (f := fun m => (w m)⁻¹ * v m * v m) _ (Finset.mem_univ i)
    intro m _
    rw [mul_assoc]
    exact mul_nonneg (inv_nonneg.mpr (hw m).le) (mul_self_nonneg _)
  have H := (hi.trans (bound w A u l hw hl ha hb hq hu k)).trans
    (mul_le_mul_of_nonneg_left bu (by positivity))
  have ev : v i = cyclicIsogenyMat l A (k+1) i j - c * ((l : ℝ)^k * (l+1)) := by
    change (cyclicIsogenyMat l A (k+1) *ᵥ (d - c • (1 : Fin h → ℝ))) i = _
    rw [mulVec_sub, mulVec_smul, ← F, ← F, rows A l ha]
    simp [F, mulVec, dotProduct, d]
  rw [← ev]
  apply le_of_sq_le_sq _ (by have := hw i; have := hw j; positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt (div_nonneg (hw i).le (hw j).le), mul_pow,
    ← pow_mul, mul_comm (k+1) 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg l)]
  rw [mul_assoc, inv_mul_le_iff₀ (hw i)] at H
  convert H using 1 <;> ring

lemma decay (hl : 2 ≤ l) (a c : ℝ) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, a * (2 * (k : ℝ) * (Real.sqrt l)^k /
      ((l : ℝ)^(k-1) * (l+1))) < c := by
  have p : (1 : ℝ) < l := by exact_mod_cast (show 1 < l by omega)
  have q : (0 : ℝ) < l := by linarith
  have r : |Real.sqrt l / l| < 1 := by
    rw [abs_of_nonneg (by positivity), div_lt_iff₀ q, one_mul]
    nlinarith [Real.sq_sqrt q.le]
  have T := (tendsto_self_mul_const_pow_of_abs_lt_one r).const_mul
    (a * 2 * l / (l+1))
  rw [mul_zero] at T
  filter_upwards [T.eventually (gt_mem_nhds hc), eventually_ge_atTop 1] with k hk hk1
  apply lt_of_eq_of_lt _ hk
  obtain _ | n := k
  · omega
  rw [Nat.succ_sub_one, div_pow, pow_succ (l : ℝ)]
  field_simp

end
end OMA.Aux_mo_86444

open OMA.Aux_mo_86444

theorem OMA.solution : type_of% @OMA.S_mo_86444.main := by
  intro h l hl w hw A ha hb hs
  have p : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have H : A *ᵥ 1 = ((l : ℝ)+1) • (1 : Fin h → ℝ) := by
    ext i
    simp [mulVec, dotProduct, ha]
  have Q := fun v => spectral w A v l hw hs
  have D (k : ℕ) (hk : 1 ≤ k) (i j : Fin h) :
      |cyclicIsogenyMat l A k i j / ((l : ℝ) ^ (k - 1) * ((l : ℝ) + 1)) -
            eichlerStationary w j| ≤
          Real.sqrt (w i / w j) *
            (2 * (k : ℝ) * (Real.sqrt (l : ℝ)) ^ k / ((l : ℝ) ^ (k - 1) * ((l : ℝ) + 1))) := by
    obtain _ | n := k
    · omega
    have d : 0 < (l : ℝ)^n * (l+1) := by positivity
    rw [Nat.succ_sub_one, div_sub' d.ne', abs_div, abs_of_pos d, ← mul_div_assoc,
      Nat.cast_succ]
    apply div_le_div_of_nonneg_right _ d.le
    simpa only [mul_comm] using entry w A l hw hl H hb Q n i j
  refine ⟨?_, D, ?_⟩
  · intro k hk i
    obtain _ | n := k
    · omega
    simpa [F, mulVec, dotProduct] using congrFun (rows A l H n) i
  · apply eventually_atTop.1
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hc : 0 < eichlerStationary w j := div_pos (inv_pos.mpr (hw j)) (mass w hw j)
    filter_upwards [eventually_ge_atTop 1, decay l hl (Real.sqrt (w i / w j)) _ hc] with k hk ht
    have U := (abs_lt.mp ((D k hk i j).trans_lt ht)).1
    have d : 0 < (l : ℝ)^(k-1) * (l+1) := by positivity
    have V : 0 < cyclicIsogenyMat l A k i j / ((l : ℝ)^(k-1) * (l+1)) := by linarith
    simpa using (lt_div_iff₀ d).mp V
