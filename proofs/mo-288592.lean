import OMAStatements.S_mo_288592
import Mathlib

open OMA.S_mo_288592
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {n : ℕ}

private theorem open_projection (H K : Subgroup (G n ℝ)) :
    IsOpenMap (Quotient.mk (DoubleCoset.setoid (H : Set (G n ℝ)) (K : Set (G n ℝ)))) := by
  intro U hU
  let p : G n ℝ → Component H K := DoubleCoset.mk H K
  change IsOpen (p ⁻¹' (p '' U))
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro x ⟨y, hy, he⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := (DoubleCoset.eq H K y x).mp he
  let f : G n ℝ → G n ℝ := fun z => a⁻¹ * z * b⁻¹
  refine ⟨f ⁻¹' U, ?_, hU.preimage (by unfold f; fun_prop), ?_⟩
  · intro z hz
    refine ⟨f z, hz, (DoubleCoset.eq H K _ _).mpr ⟨a, ha, b, hb, ?_⟩⟩
    simp [f, mul_assoc]
  · change f (a * y * b) ∈ U
    simpa [f, mul_assoc] using hy

-- Bound a right-invariant function after left multiplication by an integral matrix.
-- The simultaneous bounds over a finite transversal allow us to replace Γ by
-- its intersection with the integral group without any separation assumptions.
set_option maxHeartbeats 800000 in
private theorem uniform_bound (Γ : Subgroup (G n ℚ)) (hc : Γ.Commensurable (integral n))
    (K : Subgroup (G n ℝ)) (h : CompactSpace (Component (realImage Γ) K))
    (f : G n ℝ → ℝ) (hf : Continuous f)
    (hinv : ∀ x k, k ∈ K → f (x * k) = f x) :
    ∃ B : ℝ, ∀ x : G n ℝ, ∃ a ∈ realImage (integral n), f (a * x) < B := by
  let L := (integral n).subgroupOf Γ
  let _ : L.FiniteIndex := ⟨hc.2⟩
  let ρ : G n ℚ →* G n ℝ := Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)
  let r : Γ ⧸ L → G n ℝ := fun q => ρ q.out.val
  let U : ℝ → Set (G n ℝ) := fun B => ⋂ q, {y | f ((r q)⁻¹ * y) < B}
  let p : G n ℝ → Component (realImage Γ) K := DoubleCoset.mk _ _
  have ho : ∀ B, IsOpen (p '' U B) := by
    intro B
    apply open_projection (realImage Γ) K (U B)
    exact isOpen_iInter_of_finite fun q =>
      isOpen_lt (hf.comp (continuous_const.mul continuous_id)) continuous_const
  have hcov : Set.univ ⊆ ⋃ B, p '' U B := by
    intro z _
    let y := z.out
    obtain ⟨b, hb⟩ := (Set.finite_range (fun q => f ((r q)⁻¹ * y))).bddAbove
    refine Set.mem_iUnion.mpr ⟨b + 1, y, Set.mem_iInter.mpr ?_, Quotient.out_eq z⟩
    intro q
    exact lt_of_le_of_lt (hb (Set.mem_range_self q)) (lt_add_one b)
  have mono : Monotone (fun B => p '' U B) := by
    intro b c hbc
    apply Set.image_mono
    intro y hy
    exact Set.mem_iInter.mpr fun q => lt_of_lt_of_le (Set.mem_iInter.mp hy q) hbc
  obtain ⟨B, hB⟩ := isCompact_univ.elim_directed_cover _ ho hcov mono.directed_le
  refine ⟨B, fun x => ?_⟩
  obtain ⟨y, hy, he⟩ := hB (Set.mem_univ (p x))
  obtain ⟨g, hg, k, hk, rfl⟩ := (DoubleCoset.eq _ _ x y).mp he.symm
  obtain ⟨u, hu, rfl⟩ := hg
  let v : Γ := ⟨u, hu⟩
  let q : Γ ⧸ L := QuotientGroup.mk v
  have hL : q.out⁻¹ * v ∈ L := QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
  refine ⟨(r q)⁻¹ * ρ u, ⟨(q.out⁻¹ * v).val, hL, ?_⟩, ?_⟩
  · change ρ (q.out.val⁻¹ * u) = _
    simp only [map_mul, map_inv, r]
  · have ht : f ((r q)⁻¹ * (ρ u * x * k)) < B := Set.mem_iInter.mp hy q
    rwa [← mul_assoc, ← mul_assoc, hinv _ _ hk] at ht

private theorem entry_bound (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |A i j| ≤ ‖A‖ := by
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have h := (PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin n) ℝ).symm
    (A.mulVec (Pi.single j (1 : ℝ)))) i).trans (A.l2_opNorm_mulVec x)
  change ‖A.mulVec (Pi.single j 1) i‖ ≤ ‖A‖ * ‖x‖ at h
  have hx : ‖x‖ = 1 := by simp [x]
  rw [hx, mul_one, Matrix.mulVec_single_one, Real.norm_eq_abs] at h
  exact h

private theorem integral_entry {a : G n ℝ} (ha : a ∈ realImage (integral n))
    (i j : Fin n) (h : a i j ≠ 0) : 1 ≤ |a i j| := by
  obtain ⟨_, ⟨z, rfl⟩, rfl⟩ := ha
  change ((z i j : ℚ) : ℝ) ≠ 0 at h
  change 1 ≤ |((z i j : ℚ) : ℝ)|
  rw [Rat.cast_intCast] at h ⊢
  exact_mod_cast Int.one_le_abs (show z i j ≠ 0 by exact_mod_cast h)

private theorem pivot (a : G n ℝ) (j : Fin n) :
    ∃ i, a i j ≠ 0 ∧ a⁻¹ j i ≠ 0 := by
  by_contra! h
  have he : ((a⁻¹).val * a.val) j j = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : a i j = 0
    · exact mul_eq_zero_of_right _ hi
    · exact mul_eq_zero_of_left (h i hi) _
  rw [show (a⁻¹).val * a.val = 1 from a.inv_val, Matrix.one_apply_eq] at he
  exact one_ne_zero he

private def stretch (j : Fin n) (t : ℝ) (ht : 0 < t) : G n ℝ where
  val := Matrix.diagonal fun l => if l = j then t else 1
  inv := Matrix.diagonal fun l => if l = j then t⁻¹ else 1
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
    funext l
    split <;> simp [ht.ne']
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
    funext l
    split <;> simp [ht.ne']

private theorem stretch_lower (j : Fin n) (t : ℝ) (ht : 0 < t)
    {a : G n ℝ} (ha : a ∈ realImage (integral n)) :
    t ≤ ‖(a * stretch j t ht).val‖ := by
  obtain ⟨i, hi, _⟩ := pivot a j
  refine le_trans ?_ (entry_bound _ i j)
  rw [Units.val_mul]
  change t ≤ |(a.val * Matrix.diagonal (fun l => if l = j then t else 1)) i j|
  rw [Matrix.mul_diagonal, if_pos rfl, abs_mul, abs_of_pos ht]
  exact le_mul_of_one_le_left ht.le (integral_entry ha i j hi)

private theorem inverse_lower (j l : Fin n) (hl : l ≠ j) (t : ℝ) (ht : 0 < t)
    {a : G n ℝ} (ha : a ∈ realImage (integral n)) :
    1 ≤ ‖((a * stretch j t ht)⁻¹).val‖ := by
  obtain ⟨i, _, hi⟩ := pivot a l
  refine le_trans ?_ (entry_bound _ l i)
  rw [mul_inv_rev, Units.val_mul]
  change 1 ≤ |(Matrix.diagonal (fun m => if m = j then t⁻¹ else 1) * (a⁻¹).val) l i|
  rw [Matrix.diagonal_mul, if_neg hl, one_mul]
  exact integral_entry ((realImage (integral n)).inv_mem ha) l i hi

private theorem right_orth (x : G n ℝ) (q : Matrix.orthogonalGroup (Fin n) ℝ) :
    ‖(x * orthogonalMap n q).val‖ = ‖x.val‖ :=
  CStarRing.norm_mul_coe_unitary x.val q

private def condNum (x : G n ℝ) : ℝ := ‖x.val‖ * ‖(x⁻¹).val‖

private theorem right_thick (x k : G n ℝ) (hk : k ∈ thick n) :
    condNum (x * k) = condNum x := by
  obtain ⟨⟨u, q⟩, rfl⟩ := hk
  change condNum (x * (Matrix.GeneralLinearGroup.scalar (Fin n) u.val *
    orthogonalMap n q)) = _
  rw [← mul_assoc]
  unfold condNum
  rw [right_orth, mul_inv_rev, ← map_inv, Units.val_mul (orthogonalMap n q⁻¹)]
  rw [show (orthogonalMap n q⁻¹).val = (q⁻¹).val from rfl,
    CStarRing.norm_coe_unitary_mul]
  rw [mul_inv_rev, ← map_inv, Units.val_mul, Units.val_mul,
    Matrix.GeneralLinearGroup.coe_scalar, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.scalar_apply, Matrix.scalar_apply, ← Matrix.smul_eq_mul_diagonal,
    ← Matrix.smul_eq_diagonal_mul, norm_smul, norm_smul]
  rw [mul_mul_mul_comm, ← norm_mul, Units.mul_inv, norm_one, one_mul]

private theorem rank_one_mem (x : G 1 ℝ) : x ∈ thick 1 := by
  let u := Matrix.GeneralLinearGroup.det x
  have he : x = Matrix.GeneralLinearGroup.scalar (Fin 1) u := by
    apply Units.ext
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    rw [hi, hj, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      Matrix.diagonal_apply_eq]
    exact (Matrix.det_fin_one x.val).symm
  rw [he]
  rcases lt_or_gt_of_ne u.ne_zero with hu | hu
  · let q : Matrix.orthogonalGroup (Fin 1) ℝ :=
      ⟨-1, (Matrix.mem_orthogonalGroup_iff (Fin 1) ℝ).mpr (by simp)⟩
    refine ⟨(⟨-u, neg_pos.mpr hu⟩, q), ?_⟩
    apply Units.ext
    change Matrix.scalar (Fin 1) (-(u : ℝ)) * (-1) = Matrix.scalar (Fin 1) (u : ℝ)
    rw [map_neg, mul_neg_one, neg_neg]
  · refine ⟨(⟨u, hu⟩, 1), ?_⟩
    change positiveScalarMap 1 ⟨u, hu⟩ * orthogonalMap 1 1 = _
    exact (congrArg (positiveScalarMap 1 ⟨u, hu⟩ * ·) (map_one (orthogonalMap 1))).trans
      (mul_one _)

private theorem rank_one_compact (H : Subgroup (G 1 ℝ)) :
    CompactSpace (Component H (thick 1)) := by
  have _ : Subsingleton (Component H (thick 1)) := by
    constructor
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    exact (DoubleCoset.eq H (thick 1) a b).mpr
      ⟨1, H.one_mem, a⁻¹ * b, rank_one_mem _, by simp⟩
  infer_instance

theorem OMA.solution : type_of% @OMA.S_mo_288592.main := by
  intro n hn Γ hc
  let j : Fin n := ⟨0, hn⟩
  constructor
  · intro h
    obtain ⟨B, hB⟩ := uniform_bound Γ hc (orthogonal n) h (fun x => ‖x.val‖)
      Units.continuous_val.norm (by
        rintro x _ ⟨q, rfl⟩
        exact right_orth x q)
    obtain ⟨t, ht⟩ := exists_gt (max B 0)
    have ht0 := (le_max_right B 0).trans_lt ht
    obtain ⟨a, ha, hlt⟩ := hB (stretch j t ht0)
    exact (not_lt_of_ge (stretch_lower j t ht0 ha)) (hlt.trans ((le_max_left B 0).trans_lt ht))
  constructor
  · intro h
    by_contra hn1
    let l : Fin n := ⟨1, by omega⟩
    have hl : l ≠ j := by simp [l, j]
    obtain ⟨B, hB⟩ := uniform_bound Γ hc (thick n) h condNum
      (Units.continuous_val.norm.mul (Units.continuous_val.comp continuous_inv).norm)
      right_thick
    obtain ⟨t, ht⟩ := exists_gt (max B 0)
    have ht0 := (le_max_right B 0).trans_lt ht
    obtain ⟨a, ha, hlt⟩ := hB (stretch j t ht0)
    have hle : t ≤ condNum (a * stretch j t ht0) :=
      (stretch_lower j t ht0 ha).trans
        (le_mul_of_one_le_right (norm_nonneg _) (inverse_lower j l hl t ht0 ha))
    exact (not_lt_of_ge hle) (hlt.trans ((le_max_left B 0).trans_lt ht))
  · rintro rfl
    exact rank_one_compact _
