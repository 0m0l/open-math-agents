import OMAStatements.S_mo_376349

open OMA.S_mo_376349 Finset
open scoped BigOperators InnerProductSpace

namespace BallConstrainedLeastSquares

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem radial_clip (R : ℝ) (hR : 0 ≤ R) (d : V) :
    ‖clip R d‖ ≤ R ∧
    ∀ v : V, ‖v‖ ≤ R → 0 ≤ ⟪d-clip R d,clip R d-v⟫_ℝ := by
  by_cases h : ‖d‖ ≤ R
  · simp [clip, h]
  have hd : 0 < ‖d‖ := hR.trans_lt (lt_of_not_ge h)
  have hratio : 0 ≤ R/‖d‖ := div_nonneg hR hd.le
  have hfactor : 0 ≤ 1-R/‖d‖ :=
    sub_nonneg.2 ((div_le_iff₀ hd).2 (by simpa using (lt_of_not_ge h).le))
  have hnorm : ‖(R/‖d‖) • d‖ = R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hratio, div_mul_cancel₀ _ hd.ne']
  have hsub : d-(R/‖d‖) • d = (1-R/‖d‖) • d := by
    rw [sub_smul, one_smul]
  rw [clip, if_neg h]
  refine ⟨hnorm.le, fun v hv => ?_⟩
  have hinner : ⟪d,v⟫_ℝ ≤ ⟪d,(R/‖d‖) • d⟫_ℝ := calc
    _ ≤ ‖d‖*‖v‖ := real_inner_le_norm _ _
    _ ≤ ‖d‖*R := mul_le_mul_of_nonneg_left hv hd.le
    _ = _ := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hd.ne']
  rw [hsub, real_inner_smul_left, inner_sub_right]
  exact mul_nonneg hfactor (sub_nonneg.2 hinner)

private theorem square_at (x y g : V) :
    ‖x-g‖^2 = ‖y-g‖^2+2*⟪y-g,x-y⟫_ℝ+‖x-y‖^2 := by
  conv_lhs => rw [show x-g=(y-g)+(x-y) by abel]
  exact norm_add_sq_real _ _

private theorem pair_projection (R : ℝ) (a b : V) (hR : 0 ≤ R) :
    let c := correction R a b
    let p := a-c
    let q := b+c
    ‖p-q‖ ≤ R ∧ ∀ x y : V, ‖x-y‖ ≤ R →
      ‖p-a‖^2+‖q-b‖^2+‖x-p‖^2+‖y-q‖^2 ≤ ‖x-a‖^2+‖y-b‖^2 := by
  intro c p q
  have hdiff : p-q=clip R (a-b) := by
    dsimp [p,q,c,correction]
    module
  obtain ⟨hclip,hinner⟩ := radial_clip R hR (a-b)
  refine ⟨hdiff ▸ hclip, fun x y hxy => ?_⟩
  have hsign : 0 ≤ ⟪c,(p-q)-(x-y)⟫_ℝ := by
    rw [hdiff]
    change 0 ≤ ⟪(1/2 : ℝ) • ((a-b)-clip R (a-b)),clip R (a-b)-(x-y)⟫_ℝ
    rw [real_inner_smul_left]
    exact mul_nonneg (by norm_num) (hinner _ hxy)
  have hp : p-a = -c := by dsimp [p]; abel
  have hq : q-b = c := by dsimp [q]; abel
  have hsum : ⟪p-a,x-p⟫_ℝ+⟪q-b,y-q⟫_ℝ = ⟪c,(p-q)-(x-y)⟫_ℝ := by
    rw [hp, hq, inner_neg_left, neg_add_eq_sub, ← inner_sub_right]
    congr 1
    abel
  rw [square_at x p a, square_at y q b]
  linarith only [hsum,hsign]

private theorem pair_sum_adjoint {I E : Type} [DecidableEq I] [Fintype I] [Fintype E]
    (l r : E → I) (p : E → V) (z : I → V) :
    pairSum l r p z = ∑ i, ⟪adjoint l r p i,z i⟫_ℝ := by
  unfold pairSum adjoint
  simp only [sum_inner, inner_sub_left]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [inner_sub_right, sum_sub_distrib]
  have term (j : I) :
      (∑ i, ⟪(if j=i then p e else 0),z i⟫_ℝ) = ⟪p e,z j⟫_ℝ := by
    calc
      _ = ∑ i, if j=i then ⟪p e,z i⟫_ℝ else 0 := by
        apply sum_congr rfl
        intro i _
        split <;> simp
      _ = _ := by simp
  rw [term,term]

private theorem dual_certificate {I E : Type} [DecidableEq I] [Fintype I] [Fintype E]
    (l r : E → I) (R : E → ℝ) (g : I → V) (p : E → V) (z : I → V) :
    (loss g z-lowerBound l r R g p = loss (dualPoint l r g p) z +
      (∑ e, (R e*‖p e‖-⟪p e,z (l e)-z (r e)⟫_ℝ))) ∧
    (feasible l r R z → lowerBound l r R g p + loss (dualPoint l r g p) z ≤ loss g z) := by
  let a := dualPoint l r g p
  have hterm (i : I) :
      ‖z i-g i‖^2/2 + ⟪adjoint l r p i,z i⟫_ℝ =
        ‖a i-g i‖^2/2 + ⟪adjoint l r p i,a i⟫_ℝ + ‖z i-a i‖^2/2 := by
    have ha : a i-g i = -adjoint l r p i := by
      dsimp [a,dualPoint]
      abel
    rw [square_at (z i) (a i) (g i), ha, inner_neg_left, inner_sub_right]
    ring
  have hsum : loss g z + pairSum l r p z =
      loss g a + pairSum l r p a + loss a z := by
    rw [pair_sum_adjoint, pair_sum_adjoint]
    unfold loss
    simp only [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => hterm i)
  have hgap : loss g z-lowerBound l r R g p = loss a z +
      (∑ e, (R e*‖p e‖-⟪p e,z (l e)-z (r e)⟫_ℝ)) := by
    rw [sum_sub_distrib]
    change loss g z-(loss g a + pairSum l r p a - ∑ e, R e*‖p e‖) =
      loss a z + ((∑ e, R e*‖p e‖)-pairSum l r p z)
    linarith only [hsum]
  refine ⟨hgap, fun hz => ?_⟩
  have hfeas : 0 ≤ ∑ e, (R e*‖p e‖-⟪p e,z (l e)-z (r e)⟫_ℝ) := by
    apply sum_nonneg
    intro e _
    apply sub_nonneg.2
    calc
      _ ≤ ‖p e‖*‖z (l e)-z (r e)‖ := real_inner_le_norm _ _
      _ ≤ ‖p e‖*R e := mul_le_mul_of_nonneg_left (hz e) (norm_nonneg _)
      _ = _ := mul_comm _ _
  linarith only [hgap,hfeas]

private theorem dykstra_update {I E : Type} [DecidableEq I] [DecidableEq E] [Fintype E]
    (l r : E → I) (R : E → ℝ) (g : I → V) (p : E → V) (e : E) (hne : l e ≠ r e) :
    let z := dualPoint l r g p
    let yₗ := z (l e)+p e
    let yᵣ := z (r e)-p e
    let c := correction (R e) yₗ yᵣ
    let z' := dualPoint l r g (Function.update p e c)
    z' (l e) = yₗ-c ∧ z' (r e) = yᵣ+c ∧
    (∀ i, i ≠ l e → i ≠ r e → z' i = z i) := by
  intro z yₗ yᵣ c z'
  have hz (i : I) : z' i = z i - (if l e=i then c-p e else 0) +
      (if r e=i then c-p e else 0) := by
    let diff : I → E → (E → V) → V := fun i k f =>
      (if l k=i then f k else 0)-(if r k=i then f k else 0)
    have h (i : I) : adjoint l r (Function.update p e c) i-adjoint l r p i =
        diff i e (Function.update p e c)-diff i e p := by
      change (∑ k, diff i k (Function.update p e c))-(∑ k, diff i k p) = _
      rw [← sum_sub_distrib]
      apply sum_eq_single e
      · intro k _ hk
        simp [diff,Function.update_of_ne hk]
      · simp
    have hd : z' i = z i - (adjoint l r (Function.update p e c) i - adjoint l r p i) := by
      dsimp [z',z,dualPoint]
      abel
    rw [hd,h]
    simp only [diff,Function.update_self]
    split <;> split <;> abel
  refine ⟨?_,?_,fun i hi₁ hi₂ => ?_⟩
  · rw [hz]
    simp only [if_true, hne.symm, if_false, add_zero]
    dsimp [yₗ]
    abel
  · rw [hz]
    simp only [if_true, hne, if_false, sub_zero]
    dsimp [yᵣ]
    abel
  · simp [hz,hi₁.symm,hi₂.symm]

private theorem feasible_shrink {I E : Type} [Fintype I] (l r : E → I) (R : E → ℝ)
    (c : V) (rho err : ℝ) (z : I → V)
    (hrho : 0 < rho) (herr : 0 ≤ err) (hR : ∀ e, rho ≤ R e)
    (hz : ∀ e, ‖z (l e)-z (r e)‖ ≤ R e+err) :
    feasible l r R (shrink c rho err z) ∧
    loss z (shrink c rho err z) = (err/(rho+err))^2*loss (fun _ => c) z := by
  let a := rho/(rho+err)
  have hd : 0 < rho+err := add_pos_of_pos_of_nonneg hrho herr
  have ha : 0 ≤ a := div_nonneg hrho.le hd.le
  constructor
  · intro e
    have hdiff : shrink c rho err z (l e)-shrink c rho err z (r e) =
        a • (z (l e)-z (r e)) := by
      dsimp [shrink,a]
      module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
    calc
      _ ≤ a*(R e+err) := mul_le_mul_of_nonneg_left (hz e) ha
      _ = rho*(R e+err)/(rho+err) := by dsimp [a]; ring
      _ ≤ R e := (div_le_iff₀ hd).2 (by
        nlinarith only [mul_nonneg herr (sub_nonneg.2 (hR e))])
  · have hshift (i : I) : shrink c rho err z i-z i = (a-1) • (z i-c) := by
      dsimp [shrink,a]
      module
    have hfactor : a-1 = -(err/(rho+err)) := by
      dsimp [a]
      field_simp [hd.ne']
      ring
    have hη : 0 ≤ err/(rho+err) := div_nonneg herr hd.le
    unfold loss
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [hshift, hfactor, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hη]
    ring

end BallConstrainedLeastSquares

theorem OMA.solution : type_of% @OMA.S_mo_376349.main :=
  ⟨fun _ _ _ => BallConstrainedLeastSquares.pair_projection,
    fun _ _ _ _ _ _ _ _ => BallConstrainedLeastSquares.dual_certificate,
    fun _ _ _ _ _ _ _ => BallConstrainedLeastSquares.dykstra_update,
    fun _ _ _ _ _ _ => BallConstrainedLeastSquares.feasible_shrink⟩
