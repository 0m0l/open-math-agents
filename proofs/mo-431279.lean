import OMAStatements.S_mo_431279

open OMA.S_mo_431279

namespace OMA.P_mo_431279

open QuadraticAlgebra (norm norm_def isUnit_iff_norm_isUnit)

lemma norm_formula (z : R) : norm z = z.re ^ 2 + 30 * z.im ^ 2 := by
  rw [norm_def]
  ring

lemma norm_nonneg (z : R) : 0 ≤ norm z := by
  rw [norm_formula]
  positivity

lemma small_norm {z : R} (hp : 0 < norm z) (hs : norm z ≤ 11) :
    norm z = 1 ∨ norm z = 4 ∨ norm z = 9 := by
  rw [norm_formula] at hp hs ⊢
  have hi : z.im ^ 2 < (1 : ℤ) ^ 2 := by nlinarith [sq_nonneg z.re]
  obtain ⟨hil, hiu⟩ := abs_lt_of_sq_lt_sq' hi (by norm_num)
  have him : z.im = 0 := by omega
  simp [him] at hp hs ⊢
  have hr : z.re ^ 2 < (4 : ℤ) ^ 2 := by nlinarith
  obtain ⟨hrl, hru⟩ := abs_lt_of_sq_lt_sq' hr (by norm_num)
  interval_cases z.re <;> norm_num at *

lemma norm_ge_four {z : R} (hp : 0 < norm z) (hu : ¬ IsUnit z) : 4 ≤ norm z := by
  by_contra! h
  rcases small_norm hp (by omega) with h1 | h4 | h9
  · exact hu (isUnit_iff_norm_isUnit.mpr (h1 ▸ isUnit_one))
  · omega
  · omega

lemma small_factor_impossible {a b k : ℤ} (ha : a = 4 ∨ a = 9) (hb : 4 ≤ b)
    (hk : k = 4 ∨ k = 9 ∨ k = 66 ∨ k = 121) (h : a * b = k) : False := by
  rcases ha with rfl | rfl <;> rcases hk with rfl | rfl | rfl | rfl <;> omega

lemma irreducible_of_norm {z : R} (hk : norm z = 4 ∨ norm z = 9 ∨ norm z = 66 ∨ norm z = 121) :
    Irreducible z := by
  have hz : 0 < norm z := by omega
  refine ⟨?_, ?_⟩
  · intro hu
    have h := Int.isUnit_iff_abs_eq.mp (isUnit_iff_norm_isUnit.mp hu)
    rw [abs_of_pos hz] at h
    omega
  · intro x y h
    by_cases hx : IsUnit x
    · exact Or.inl hx
    by_cases hy : IsUnit y
    · exact Or.inr hy
    exfalso
    have hm : norm x * norm y = norm z := by rw [← map_mul, ← h]
    have hxp : 0 < norm x := by
      by_contra! hn
      have he : norm x = 0 := le_antisymm hn (norm_nonneg x)
      simp [he] at hm
      omega
    have hyp : 0 < norm y := by
      by_contra! hn
      have he : norm y = 0 := le_antisymm hn (norm_nonneg y)
      simp [he] at hm
      omega
    have hx4 := norm_ge_four hxp hx
    have hy4 := norm_ge_four hyp hy
    have hs : norm x ≤ 11 ∨ norm y ≤ 11 := by
      by_contra! hn
      have hprod := mul_nonneg (show 0 ≤ norm x - 12 by omega)
        (show 0 ≤ norm y - 12 by omega)
      have hbound : norm z ≤ 121 := by omega
      nlinarith
    rcases hs with hs | hs
    · have hsmall : norm x = 4 ∨ norm x = 9 := by
        have := small_norm hxp hs
        omega
      exact small_factor_impossible hsmall hy4 hk hm
    · have hsmall : norm y = 4 ∨ norm y = 9 := by
        have := small_norm hyp hs
        omega
      exact small_factor_impossible hsmall hx4 hk ((mul_comm _ _).trans hm)

lemma complex_root (a : ℝ) (ha : 0 ≤ a) :
    ((Real.sqrt a : ℂ) * Complex.I) ^ 2 = -(a : ℂ) := by
  rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt ha, Complex.I_sq, mul_neg_one]

end OMA.P_mo_431279

open OMA.P_mo_431279

theorem OMA.solution : type_of% @OMA.S_mo_431279.main := by
  dsimp only
  refine ⟨by decide, by decide, irreducible_of_norm (by decide),
    irreducible_of_norm (by decide), irreducible_of_norm (by decide),
    irreducible_of_norm (by decide), irreducible_of_norm (by decide), ?_⟩
  let u : ℂ := (Real.sqrt 2 : ℂ) * Complex.I
  let v : ℂ := (Real.sqrt 3 : ℂ) * Complex.I
  let w : ℂ := (Real.sqrt 5 : ℂ) * Complex.I
  have hu : u ^ 2 = -2 := by simpa [u] using complex_root 2 (by norm_num)
  have hv : v ^ 2 = -3 := by simpa [v] using complex_root 3 (by norm_num)
  have hw : w ^ 2 = -5 := by simpa [w] using complex_root 5 (by norm_num)
  refine ⟨u, v, w, hu, hv, hw, ?_⟩
  let t := -(u * v)
  let d := t * w
  change d ^ 2 = -30 ∧ (66 : ℂ) = u ^ 2 * v ^ 2 * (t + w) * (t - w) ∧
    -(u ^ 2) = 2 ∧ -(v ^ 2) = 3 ∧ (t + w) * (t - w) = 11 ∧
    t * (t + w) = 6 + d ∧ t * (t - w) = 6 - d
  have ht : t ^ 2 = 6 := by
    calc
      t ^ 2 = u ^ 2 * v ^ 2 := by dsimp [t]; ring
      _ = 6 := by rw [hu, hv]; norm_num
  have h11 : (t + w) * (t - w) = 11 := by
    calc
      (t + w) * (t - w) = t ^ 2 - w ^ 2 := by ring
      _ = 11 := by rw [ht, hw]; norm_num
  refine ⟨?_, ?_, by rw [hu, neg_neg], by rw [hv, neg_neg], h11, ?_, ?_⟩
  · dsimp only [d]
    rw [mul_pow, ht, hw]
    norm_num
  · rw [mul_assoc (u ^ 2 * v ^ 2), h11, hu, hv]
    norm_num
  · rw [mul_add, ← pow_two, ht]
  · rw [mul_sub, ← pow_two, ht]
