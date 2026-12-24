import OMAStatements.S_mo_272631

open OMA.S_mo_272631
open scoped BigOperators Matrix Matrix.Norms.Operator Topology
open Filter NormedSpace

namespace OMA.P_mo_272631

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def entry (i j : I) : Matrix I I ℝ →L[ℝ] ℝ :=
  ({ toFun := fun A : Matrix I I ℝ => A i j
     map_add' := by intros; rfl
     map_smul' := by intros; rfl } : Matrix I I ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

noncomputable def rowAct (i : I) (f : I → ℝ) : Matrix I I ℝ →L[ℝ] ℝ :=
  ∑ j, f j • entry i j

@[simp] lemma entry_apply (i j : I) (A : Matrix I I ℝ) : entry i j A = A i j := by simp [entry]; rfl

@[simp] lemma rowAct_apply (i : I) (f : I → ℝ) (A : Matrix I I ℝ) :
    rowAct i f A = ∑ j, A i j * f j := by
  simp [rowAct, mul_comm]

lemma pow_pos (A : Matrix I I ℝ) (h : ∀ i j, 0 ≤ A i j) (n : ℕ) :
    ∀ i j, 0 ≤ (A ^ n) i j := by
  induction n with
  | zero => intro i j; simp [Matrix.one_apply]; split <;> norm_num
  | succ n ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (ih i a) (h a j)

lemma exp_pos_entries (A : Matrix I I ℝ) (h : ∀ i j, 0 ≤ A i j) (i j : I) :
    0 ≤ exp A i j := by
  have hs := (exp_series_hasSum_exp' (𝕂 := ℝ) A).mapL (entry i j)
  have he : entry i j (exp A) = exp A i j := entry_apply i j (exp A)
  have hn : 0 ≤ ∑' n : ℕ, entry i j (((Nat.factorial n : ℝ)⁻¹) • A ^ n) := by
    apply tsum_nonneg
    intro n
    rw [entry_apply]
    exact mul_nonneg (by positivity) (pow_pos A h n i j)
  have hx := hs.tsum_eq
  exact he ▸ hx ▸ hn

lemma exp_offdiag (A : Matrix I I ℝ) (h : ∀ i j, i ≠ j → 0 ≤ A i j) :
    ∀ i j, 0 ≤ exp A i j := by
  let c : ℝ := ∑ i, |A i i|
  let B : Matrix I I ℝ := A + c • 1
  let C : Matrix I I ℝ := (-c) • 1
  have hb (i j : I) : 0 ≤ B i j := by
    by_cases hij : i = j
    · subst j
      have hc : |A i i| ≤ c := Finset.single_le_sum (fun j _ => abs_nonneg (A j j)) (Finset.mem_univ i)
      simp [B, Matrix.one_apply]
      linarith [neg_abs_le (A i i)]
    · simpa [B, Matrix.one_apply, hij] using h i j hij
  have hc (i j : I) : 0 ≤ exp C i j := by
    have he : C = Matrix.diagonal (fun _ : I => -c) := by
      ext i j
      by_cases hij : i = j <;> simp [C, Matrix.one_apply, Matrix.diagonal_apply, hij]
    rw [he, Matrix.exp_diagonal]
    by_cases hij : i = j <;> simp [Matrix.diagonal_apply, hij, ← Real.exp_eq_exp_ℝ, Real.exp_nonneg]
  have he : B + C = A := by simp [B, C, neg_smul, add_assoc]
  have hcomm : Commute B C := (Commute.one_right B).smul_right _
  intro i j
  rw [← he, Matrix.exp_add_of_commute _ _ hcomm, Matrix.mul_apply]
  exact Finset.sum_nonneg fun a _ => mul_nonneg (exp_pos_entries B hb i a) (hc a j)

lemma exp_rows (A : Matrix I I ℝ) (h : ∀ i, ∑ j, A i j = 0) (i : I) :
    ∑ j, exp A i j = 1 := by
  have hA : A *ᵥ (1 : I → ℝ) = 0 := by
    ext j
    simpa [Matrix.mulVec, dotProduct] using h j
  have hp (n : ℕ) : (A ^ (n+1)) *ᵥ (1 : I → ℝ) = 0 := by
    rw [pow_succ, ← Matrix.mulVec_mulVec, hA, Matrix.mulVec_zero]
  have hs := (exp_series_hasSum_exp' (𝕂 := ℝ) A).mapL (rowAct i (fun _ => 1))
  have he (n : ℕ) : rowAct i (fun _ => 1) (((Nat.factorial n : ℝ)⁻¹) • A ^ n) =
      if n = 0 then 1 else 0 := by
    cases n with
    | zero => simp [Matrix.one_apply]
    | succ n =>
      have hz := congrFun (hp n) i
      have hz' : ∑ j, (A ^ (n+1)) i j = 0 := by
        simpa [Matrix.mulVec, dotProduct] using hz
      rw [map_smul, rowAct_apply]
      simp [hz']
  simp_rw [he] at hs
  have hu := hs.unique (hasSum_ite_eq (0 : ℕ) (1 : ℝ))
  rw [rowAct_apply] at hu
  convert hu using 1
  simp only [mul_one]
  rfl

lemma exp_deriv (A : Matrix I I ℝ) (i : I) (f : I → ℝ) :
    HasDerivAt (fun t : ℝ => ∑ j, exp (t • A) i j * f j) (∑ j, A i j * f j) 0 := by
  have hd := hasDerivAt_exp_smul_const A (0 : ℝ)
  rw [zero_smul, exp_zero, one_mul] at hd
  have hh := (rowAct i f).hasFDerivAt.comp_hasDerivAt 0 hd
  convert hh using 1 <;> try rfl
  · funext t
    change (∑ j, exp (t • A) i j * f j) = rowAct i f (exp (t • A))
    exact (rowAct_apply i f _).symm
  · exact (rowAct_apply i f A).symm

lemma avg_bound (A : Matrix I I ℝ) (hp : ∀ i j, 0 ≤ A i j)
    (hr : ∀ i, ∑ j, A i j = 1) (f : I → ℝ) (b : ℝ) (hf : ∀ j, |f j| ≤ b) (i : I) :
    |∑ j, A i j * f j| ≤ b := calc
  _ ≤ ∑ j, |A i j * f j| := Finset.abs_sum_le_sum_abs _ _
  _ ≤ ∑ j, A i j * b := Finset.sum_le_sum fun j _ => by
    rw [abs_mul, abs_of_nonneg (hp i j)]
    exact mul_le_mul_of_nonneg_left (hf j) (hp i j)
  _ = b := by rw [← Finset.sum_mul, hr, one_mul]

end OMA.P_mo_272631

open OMA.P_mo_272631

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_272631.main := by
  intro S _ _ p g hp _ _ hg _
  classical
  let Q := generator p g
  let P : (k : ℕ) → ℝ → Matrix (Config S k) (Config S k) ℝ := fun k t => exp (t • Q k)
  have hQ (k : ℕ) (i j : Config S k) (hij : i ≠ j) : 0 ≤ Q k i j := by
    simp only [Q, generator, hij, if_false, sub_zero, rate]
    apply Finset.sum_nonneg
    intro x _
    apply Finset.sum_nonneg
    intro y _
    exact mul_nonneg (mul_nonneg (hp x y) (hg _)) (by by_cases h : jump i x y = j <;> simp [h])
  have hrow (k : ℕ) (i : Config S k) : ∑ j, Q k i j = 0 := by
    simp [Q, generator, Finset.sum_sub_distrib]
  have hzero (k : ℕ) : P k 0 = 1 := by simp [P]
  have hpos (k : ℕ) (t : ℝ) (ht : 0 ≤ t) (i j : Config S k) : 0 ≤ P k t i j :=
    exp_offdiag (t • Q k) (fun i j hij => mul_nonneg ht (hQ k i j hij)) i j
  have hsum (k : ℕ) (t : ℝ) (i : Config S k) : ∑ j, P k t i j = 1 :=
    exp_rows (t • Q k) (fun i => by simp [Matrix.smul_apply, ← Finset.mul_sum, hrow]) i
  have hact (k : ℕ) (i : Config S k) (f : Config S k → ℝ) :
      ∑ j, Q k i j * f j = zeroRange p g i f := by
    simp only [Q, generator, sub_mul, Finset.sum_sub_distrib]
    have hdiag : ∑ j, (if i = j then ∑ z, rate p g i z else 0) * f j =
        (∑ z, rate p g i z) * f i := by
      simp [ite_mul]
    rw [hdiag, Finset.sum_mul, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub, rate, Finset.sum_mul]
    unfold zeroRange
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    simp [mul_assoc, ite_mul]
  have hd (k : ℕ) (i : Config S k) (f : Config S k → ℝ) :
      HasDerivAt (fun t => ∑ j, P k t i j * f j) (zeroRange p g i f) 0 := by
    rw [← hact]
    exact exp_deriv (Q k) i f
  have hz (f : (k : ℕ) → Config S k → ℝ) (k : ℕ) (i : Config S k) :
      act P 0 f k i = f k i := by simp [act, hzero, Matrix.one_apply]
  have hb (f : (k : ℕ) → Config S k → ℝ) (k : ℕ) (t : ℝ) (ht : 0 ≤ t)
      (b : ℝ) (hf : ∀ i, |f k i| ≤ b) (i : Config S k) : |act P t f k i| ≤ b :=
    avg_bound (P k t) (hpos k t ht) (hsum k t) (f k) b hf i
  refine ⟨P, ⟨hzero, ?_, hpos, fun k t _ => hsum k t, ?_, ?_⟩, hd, ?_⟩
  · intro k s t _ _
    change exp ((s+t) • Q k) = exp (s • Q k) * exp (t • Q k)
    rw [add_smul]
    exact Matrix.exp_add_of_commute _ _
      (((Commute.refl (Q k)).smul_left s).smul_right t)
  · intro t ht f hf ε he
    obtain ⟨N, hN⟩ := hf (ε/2) (by linarith)
    exact ⟨N, fun k hk i => (hb f k t ht _ (fun j => (hN k hk j).le) i).trans_lt (by linarith)⟩
  · intro f hf ε he
    obtain ⟨N, hN⟩ := hf (ε/3) (by linarith)
    have hv : ∀ᶠ t : ℝ in nhds 0, ∀ k : Fin N, ∀ i : Config S k,
        |act P t f k i - f k i| < ε := by
      apply eventually_all.mpr
      intro k
      apply eventually_all.mpr
      intro i
      have hc := (hd k i (f k)).continuousAt
      change ContinuousAt (fun t => act P t f k i) 0 at hc
      have hh := Metric.tendsto_nhds.mp hc ε he
      simpa only [hz, Real.dist_eq] using hh
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hv
    refine ⟨δ, hδ, fun t ht htδ k i => ?_⟩
    by_cases hk : k < N
    · exact hball (show t ∈ Metric.ball (0 : ℝ) δ by simpa [Real.dist_eq, abs_of_nonneg ht] using htδ) ⟨k,hk⟩ i
    · have h1 := hb f k t ht (ε/3) (fun j => (hN k (by omega) j).le) i
      have h2 := hN k (by omega) i
      have h3 := abs_sub_le (act P t f k i) 0 (f k i)
      simp [abs_neg] at h3
      linarith
  · intro f hf ε he
    obtain ⟨N, hN⟩ := hf
    have hv : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ k : Fin N, ∀ i : Config S k,
        |t⁻¹ * (act P t f k i - f k i) - zeroRange p g i (f k)| < ε := by
      apply eventually_all.mpr
      intro k
      apply eventually_all.mpr
      intro i
      have ht := (hd k i (f k)).tendsto_slope_zero_right
      have hh := Metric.tendsto_nhds.mp ht ε he
      have hzi : ∑ j, P k 0 i j * f k j = f k i := hz f k i
      simpa only [zero_add, smul_eq_mul, Real.dist_eq, act, hzi] using hh
    obtain ⟨δ, hδ, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hv
    refine ⟨δ, hδ, fun t ht htδ k i => ?_⟩
    by_cases hk : k < N
    · exact hs ⟨ht, htδ⟩ ⟨k,hk⟩ i
    · simp [act, zeroRange, hN k (by omega), he]
