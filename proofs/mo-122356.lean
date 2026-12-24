import OMAStatements.S_mo_122356

-- Problem: mo-122356
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_122356 Quaternion

namespace Hopf122356

lemma hopf_cont : Continuous qHopf := by
  unfold qHopf
  apply Continuous.prodMk
  · exact (continuous_normSq.comp continuous_fst).sub (continuous_normSq.comp continuous_snd)
  · fun_prop

lemma hopf_maps (p : Quaternion ℝ × Quaternion ℝ) (hp : inS7 p) : inS4 (qHopf p) := by
  unfold inS7 at hp
  simp only [inS4, qHopf, normSq_smul, map_mul, normSq_star]
  convert congrArg (fun t : ℝ => t ^ 2) hp using 1 <;> ring

lemma hopf_invariant (p : Quaternion ℝ × Quaternion ℝ) (u : Quaternion ℝ) (hu : inS3 u) :
    qHopf (p.1 * u, p.2 * u) = qHopf p := by
  unfold inS3 at hu
  simp only [qHopf, map_mul, hu, mul_one, star_mul, ← mul_assoc,
    mul_assoc p.1 u (star u), self_mul_star, coe_one]

lemma hopf_surj (w : ℝ × Quaternion ℝ) (hw : inS4 w) :
    ∃ p : Quaternion ℝ × Quaternion ℝ, inS7 p ∧ qHopf p = w := by
  rcases w with ⟨x, y⟩
  change x ^ 2 + normSq y = 1 at hw
  have hx : x ≤ 1 := by nlinarith [normSq_nonneg (a := y)]
  by_cases h : x = 1
  · subst x
    have hy : y = 0 := normSq_eq_zero.mp (by linarith)
    subst y
    exact ⟨(1, 0), by simp [inS7], by simp [qHopf]⟩
  let t := Real.sqrt ((1 - x) / 2)
  have ht : t ≠ 0 := (Real.sqrt_pos.2 (by linarith [lt_of_le_of_ne hx h] : 0 < (1 - x) / 2)).ne'
  have ht₂ : t ^ 2 = (1 - x) / 2 := Real.sq_sqrt (by linarith)
  have hn : normSq ((2 * t)⁻¹ • y) = (1 + x) / 2 := by
    rw [normSq_smul]
    field_simp
    nlinarith [congrArg (fun z : ℝ => z * x) ht₂]
  refine ⟨((2 * t)⁻¹ • y, (t : Quaternion ℝ)), ?_, ?_⟩
  · simp only [inS7, hn, normSq_coe]
    linarith
  · apply Prod.ext
    · simp only [qHopf, hn, normSq_coe]
      linarith
    · simp only [qHopf, star_coe, mul_coe_eq_smul, smul_smul]
      rw [show 2 * (t * (2 * t)⁻¹) = 1 by field_simp, one_smul]

lemma hopf_free (p : Quaternion ℝ × Quaternion ℝ) (u : Quaternion ℝ)
    (hp : inS7 p) (_hu : inS3 u) (he : (p.1 * u, p.2 * u) = p) : u = 1 := by
  by_cases h : p.1 = 0
  · have h₂ : p.2 ≠ 0 := by
      intro hz
      simp [inS7, h, hz] at hp
    exact mul_left_cancel₀ h₂ ((congrArg Prod.snd he).trans (mul_one _).symm)
  · exact mul_left_cancel₀ h ((congrArg Prod.fst he).trans (mul_one _).symm)

-- Equality of the Hopf images determines all four entries of p p*.
-- Applying this matrix to q gives q, so the right multiplier is p* q.
lemma hopf_recover (p q : Quaternion ℝ × Quaternion ℝ)
    (hp : inS7 p) (hq : inS7 q) (he : qHopf p = qHopf q) :
    ∃ u : Quaternion ℝ, inS3 u ∧ q = (p.1 * u, p.2 * u) := by
  unfold inS7 at hp hq
  obtain ⟨hd, hc⟩ := Prod.mk.inj he
  have h₁ : normSq p.1 = normSq q.1 := by linarith
  have h₂ : normSq p.2 = normSq q.2 := by linarith
  have h₁₂ : p.1 * star p.2 = q.1 * star q.2 :=
    smul_right_injective (Quaternion ℝ) (by norm_num : (2 : ℝ) ≠ 0) hc
  have h₂₁ : p.2 * star p.1 = q.2 * star q.1 := by
    simpa only [star_mul, star_star] using congrArg star h₁₂
  have hunit : star q.1 * q.1 + star q.2 * q.2 = 1 := by
    rw [star_mul_self, star_mul_self, ← coe_add, hq, coe_one]
  let u := star p.1 * q.1 + star p.2 * q.2
  have hu₁ : p.1 * u = q.1 := by
    unfold u
    rw [mul_add, ← mul_assoc, ← mul_assoc, h₁₂, self_mul_star, h₁,
      ← self_mul_star, mul_assoc, mul_assoc, ← mul_add, hunit, mul_one]
  have hu₂ : p.2 * u = q.2 := by
    unfold u
    rw [mul_add, ← mul_assoc, ← mul_assoc, h₂₁, self_mul_star, h₂,
      ← self_mul_star, mul_assoc, mul_assoc, ← mul_add, hunit, mul_one]
  refine ⟨u, ?_, Prod.ext hu₁.symm hu₂.symm⟩
  rw [← hu₁, ← hu₂, map_mul, map_mul, ← add_mul, hp, one_mul] at hq
  exact hq

-- Compute the finite multiplication table in integral coordinates, then
-- transport the equalities through the injective map to real quaternions.
def qi : Fin 8 → Quaternion ℤ
  | 0 => ⟨1, 0, 0, 0⟩
  | 1 => ⟨-1, 0, 0, 0⟩
  | 2 => ⟨0, 1, 0, 0⟩
  | 3 => ⟨0, -1, 0, 0⟩
  | 4 => ⟨0, 0, 1, 0⟩
  | 5 => ⟨0, 0, -1, 0⟩
  | 6 => ⟨0, 0, 0, 1⟩
  | 7 => ⟨0, 0, 0, -1⟩

noncomputable def toRealQ (z : Quaternion ℤ) : Quaternion ℝ :=
  ⟨z.re, z.imI, z.imJ, z.imK⟩

lemma toRealQ_mul (a b : Quaternion ℤ) :
    toRealQ (a * b) = toRealQ a * toRealQ b := by
  ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul] <;> simp [toRealQ]

lemma toRealQ_inj : Function.Injective toRealQ := by
  intro a b hab
  rw [Quaternion.ext_iff] at hab ⊢
  simpa only [toRealQ, Int.cast_inj] using hab

lemma q8_cast (i : Fin 8) : q8Elem i = toRealQ (qi i) := by
  fin_cases i <;> dsimp only [q8Elem, qi, toRealQ] <;> norm_cast

lemma q8_norm (i : Fin 8) : inS3 (q8Elem i) := by
  unfold inS3
  rw [normSq_def']
  fin_cases i <;> norm_num [q8Elem]

lemma toRealQ_one : toRealQ 1 = 1 := by
  rw [Quaternion.ext_iff]
  simp [toRealQ]

lemma q8_inj : Function.Injective q8Elem := by
  have h : ∀ i j, qi i = qi j → i = j := by
    simp only [Quaternion.ext_iff]
    decide
  intro i j hij
  rw [q8_cast, q8_cast] at hij
  exact h i j (toRealQ_inj hij)

lemma q8_closed (i j : Fin 8) : ∃ k, q8Elem i * q8Elem j = q8Elem k := by
  have h : ∀ a b, ∃ c, qi a * qi b = qi c := by
    simp only [Quaternion.ext_iff]
    decide
  obtain ⟨k, hk⟩ := h i j
  exact ⟨k, by rw [q8_cast, q8_cast, q8_cast, ← toRealQ_mul, hk]⟩

lemma q8_inverse (i : Fin 8) :
    ∃ j, q8Elem i * q8Elem j = 1 ∧ q8Elem j * q8Elem i = 1 := by
  have h : ∀ a, ∃ b, qi a * qi b = 1 ∧ qi b * qi a = 1 := by
    simp only [Quaternion.ext_iff]
    decide
  obtain ⟨j, hij, hji⟩ := h i
  refine ⟨j, ?_⟩
  rw [q8_cast, q8_cast, ← toRealQ_mul, ← toRealQ_mul, hij, hji, toRealQ_one]
  exact ⟨rfl, rfl⟩

lemma q8_noncomm : q8Elem 2 * q8Elem 4 ≠ q8Elem 4 * q8Elem 2 := by
  have h : qi 2 * qi 4 ≠ qi 4 * qi 2 := by
    simp only [Ne, Quaternion.ext_iff]
    decide
  rw [q8_cast, q8_cast, ← toRealQ_mul, ← toRealQ_mul]
  exact toRealQ_inj.ne h

lemma q8_orbit (x : Quaternion ℝ) (hx : inS3 x) :
    Function.Injective (fun a : Fin 8 => x * q8Elem a) ∧ ∀ a : Fin 8, inS3 (x * q8Elem a) := by
  unfold inS3 at hx
  have hne : x ≠ 0 := normSq_ne_zero.mp (by rw [hx]; exact one_ne_zero)
  refine ⟨fun _ _ h => q8_inj (mul_left_cancel₀ hne h), fun a => ?_⟩
  unfold inS3
  rw [map_mul, hx, one_mul]
  exact q8_norm a

end Hopf122356

open Hopf122356

theorem OMA.solution : type_of% @OMA.S_mo_122356.main := by
  refine ⟨hopf_cont, hopf_maps, hopf_surj, hopf_invariant, hopf_free, ?_,
    q8_inj, q8_norm, q8_closed, q8_inverse, q8_noncomm, q8_orbit⟩
  intro p q hp hq
  refine ⟨hopf_recover p q hp hq, ?_⟩
  rintro ⟨u, hu, rfl⟩
  exact (hopf_invariant p u hu).symm
