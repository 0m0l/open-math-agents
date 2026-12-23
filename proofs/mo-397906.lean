import OMAStatements.S_mo_397906


-- Weighted shift after #82981. Only the first output row is attenuated.
namespace MO397906

open BoundedContinuousFunction

abbrev X := ℕ × ℕ →ᵇ ℝ

noncomputable def c (p : ℕ × ℕ) : ℝ := if p.1 = 0 then 1 / ((p.2 : ℝ) + 1) else 1

lemma c_nonneg (p : ℕ × ℕ) : 0 ≤ c p := by unfold c; split_ifs <;> positivity

lemma c_le_one (p : ℕ × ℕ) : c p ≤ 1 := by
  unfold c; split_ifs
  · rw [div_le_one (by positivity)]; nlinarith [(p.2.cast_nonneg : (0 : ℝ) ≤ p.2)]
  · exact le_rfl

noncomputable def mk (f : ℕ × ℕ → ℝ) (C : ℝ) (h : ∀ p, ‖f p‖ ≤ C) : X :=
  ofNormedAddCommGroupDiscrete f C h

@[simp] lemma mk_apply (f : ℕ × ℕ → ℝ) (C : ℝ) (h : ∀ p, ‖f p‖ ≤ C) (p : ℕ × ℕ) :
    mk f C h p = f p := rfl

lemma bnd (x : X) (p : ℕ × ℕ) : ‖c p * x (p.1 + 1, p.2)‖ ≤ ‖x‖ := by
  rw [norm_mul, Real.norm_of_nonneg (c_nonneg p)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (c_le_one p)).trans (norm_coe_le_norm x _)

noncomputable def Tl : X →ₗ[ℝ] X where
  toFun x := mk (fun p => c p * x (p.1 + 1, p.2)) ‖x‖ (bnd x)
  map_add' x y := by ext p; simp [mul_add]
  map_smul' a x := by ext p; simp; ring

noncomputable def T : X →L[ℝ] X :=
  Tl.mkContinuous 1 (fun x => by
    rw [one_mul]
    exact (norm_le (norm_nonneg _)).2 (fun p => bnd x p))

@[simp] lemma T_apply (x : X) (p : ℕ × ℕ) : T x p = c p * x (p.1 + 1, p.2) := rfl

lemma range_eq : Set.range ⇑(T ^ 1) = Set.range ⇑(T ^ (1 + 1)) := by
  rw [pow_one, pow_succ, pow_one]
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    refine ⟨mk (fun p => x (p.1 - 1, p.2)) ‖x‖ (fun p => norm_coe_le_norm x _), ?_⟩
    ext ⟨i, j⟩
    simp [c]
  · rintro _ ⟨x, rfl⟩
    exact ⟨T x, rfl⟩

end MO397906

open MO397906 BoundedContinuousFunction in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_397906.main) := by
  intro h
  have hc := h X T 1 le_rfl range_eq
  rw [pow_one] at hc
  -- Closed range would give uniformly controlled lifts.
  have : CompleteSpace T.range := hc.completeSpace_coe
  obtain ⟨C, hC, lift⟩ := ContinuousLinearMap.exists_preimage_norm_le
    (E := X) (F := T.range) (σ := RingHom.id ℝ) T.rangeRestrict (by exact Set.rangeFactorization_surjective)
  obtain ⟨j, hj⟩ := exists_nat_gt C
  let x := mk (fun p => if p = (1, j) then 1 else 0) 1 (by intro p; split <;> simp)
  have small : ‖T x‖ ≤ 1 / ((j : ℝ) + 1) := by
    refine (norm_le (by positivity)).2 fun p => ?_
    simp only [T_apply, x, mk_apply]
    split
    next he =>
      obtain ⟨i, k⟩ := p
      simp at he
      obtain ⟨hi, hk⟩ := he
      subst i k
      simp [c, abs_of_pos (by positivity : (0 : ℝ) < (j : ℝ) + 1)]
    · simp; positivity
  obtain ⟨y, hy, bound⟩ := lift (T.rangeRestrict x)
  have eq : T y = T x := congrArg Subtype.val hy
  have one := congr($eq (0, j))
  simp [c, x] at one
  field_simp at one
  have large := norm_coe_le_norm y (1, j)
  rw [one, norm_one] at large
  have lt : C * (1 / ((j : ℝ) + 1)) < 1 := by field_simp; linarith
  exact (lt_of_le_of_lt (large.trans bound) ((mul_le_mul_of_nonneg_left small hC.le).trans_lt lt)).false
