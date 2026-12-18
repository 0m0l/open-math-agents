import OMAStatements.S_mo_336138

namespace OMA.R_mo_336138_R1

open Filter
open OMA.S_mo_336138 (subpolynomial coefficientHeight boxPointCount)

-- Credit: @bigdegenenergy

/-- Integral translates of `y(y+1) = x³` have at most two points in any box,
without any restriction on how large the translations are. -/
def H1 : Prop :=
  ∀ (c t : ℤ) (M : ℕ),
    boxPointCount
      (⟨0, -3 * c, 2 * t + 1, 3 * c ^ 2, -c ^ 3 - t * (t + 1)⟩ :
        WeierstrassCurve ℤ) M ≤ 2

/-- The remaining asymptotic problem for families which avoid the translated
models at every index. -/
def H2 : Prop :=
  ∀ E : ℕ → WeierstrassCurve ℤ,
    (∀ M, (E M).Δ ≠ 0) →
    (∀ M, ¬ ∃ c t : ℤ,
      E M = ⟨0, -3 * c, 2 * t + 1, 3 * c ^ 2, -c ^ 3 - t * (t + 1)⟩) →
    subpolynomial (fun M => (coefficientHeight (E M) : ℝ)) →
    subpolynomial (fun M => (boxPointCount (E M) M : ℝ))

lemma cube_factor {a b z : ℤ} (hab : IsCoprime a b) (h : a * b = z ^ 3) :
    ∃ d : ℤ, a = d ^ 3 := by
  obtain ⟨d, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' hab h
  rcases Int.isUnit_eq_one_or u.isUnit with hunit | hunit
  · exact ⟨d, by simpa [hunit] using hu.symm⟩
  · refine ⟨-d, ?_⟩
    rw [← hu, hunit]
    ring

private lemma translated_point {x y c t : ℤ}
    (h : (y + t) * (y + t + 1) = (x - c) ^ 3) :
    x = c ∧ (y = -t ∨ y = -t - 1) := by
  have cop : IsCoprime (y + t) (y + t + 1) := ⟨-1, 1, by ring⟩
  obtain ⟨a, ha⟩ := cube_factor cop h
  obtain ⟨b, hb⟩ := cube_factor cop.symm (by rw [mul_comm]; exact h)
  have hdiff : b ^ 3 = a ^ 3 + 1 := by omega
  have mono : StrictMono (fun n : ℤ => n ^ (3 : ℕ)) :=
    Odd.strictMono_pow (by decide : Odd (3 : ℕ))
  have hab : a < b := mono.lt_iff_lt.mp (by change a ^ 3 < b ^ 3; omega)
  have hgap : (a + 1) ^ 3 ≤ b ^ 3 := mono.monotone (show a + 1 ≤ b by omega)
  have ha0 : a = 0 ∨ a = -1 := by
    by_contra hne
    have hpos : 0 < a * (a + 1) := by
      by_cases hp : 0 < a
      · exact mul_pos hp (by omega)
      · exact mul_pos_of_neg_of_neg (by omega) (by omega)
    nlinarith only [hgap, hdiff, hpos]
  have hy : y = -t ∨ y = -t - 1 := by
    rcases ha0 with ha0 | ha0 <;> rw [ha0] at ha <;> norm_num at ha <;> omega
  have hz : (x - c) ^ 3 = 0 := by
    rcases hy with hy | hy
    · rw [hy] at h
      simpa using h.symm
    · rw [hy] at h
      have : -t - 1 + t + 1 = 0 := by ring
      simpa [this] using h.symm
  have hz' : x - c = 0 := by
    apply mono.injective
    simpa using hz
  exact ⟨sub_eq_zero.mp hz', hy⟩

/-- Coprimality forces both translated factors to be cubes. The only consecutive
integer cubes are `-1, 0` and `0, 1`. -/
theorem translated_box_bound : H1 := by
  intro c t M
  let W : WeierstrassCurve ℤ := ⟨0, -3 * c, 2 * t + 1, 3 * c ^ 2, -c ^ 3 - t * (t + 1)⟩
  change boxPointCount W M ≤ 2
  unfold boxPointCount
  letI (x y : ℤ) : Decidable (W.toAffine.Equation x y) :=
    decidable_of_iff _ (WeierstrassCurve.Affine.equation_iff x y).symm
  let f : ℕ × ℕ → ℤ × ℤ := fun p => (p.1, p.2)
  let s : Finset (ℤ × ℤ) := {(c, -t), (c, -t - 1)}
  refine (Finset.card_le_card_of_injOn (t := s) f ?_ ?_).trans ?_
  · intro p hp
    have eqn := (Finset.mem_filter.mp hp).2
    rw [WeierstrassCurve.Affine.equation_iff] at eqn
    dsimp [W] at eqn
    have he : ((p.2 : ℤ) + t) * ((p.2 : ℤ) + t + 1) = ((p.1 : ℤ) - c) ^ 3 := by
      linear_combination eqn
    obtain ⟨hx, hy | hy⟩ := translated_point he
    · simp [s, f, hx, hy]
    · simp [s, f, hx, hy]
  · intro p _ q _ hpq
    have hx := congrArg Prod.fst hpq
    have hy := congrArg Prod.snd hpq
    change (p.1 : ℤ) = (q.1 : ℤ) at hx
    change (p.2 : ℤ) = (q.2 : ℤ) at hy
    exact Prod.ext (by exact_mod_cast hx) (by exact_mod_cast hy)
  · simpa [s] using Finset.card_insert_le (c, -t) ({(c, -t - 1)} : Finset (ℤ × ℤ))

private lemma eventually_two_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, (2 : ℝ) ≤ (M : ℝ) ^ ε :=
  ((tendsto_rpow_atTop hε).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2

-- Mask the translated indices by one fixed complementary model of height one.
-- On the masked indices the original count is at most two; elsewhere it is unchanged.
theorem main : H1 → H2 → type_of% @OMA.S_mo_336138.main := by
  classical
  intro h₁ h₂ E hΔ hheight
  let P (W : WeierstrassCurve ℤ) : Prop :=
    ∃ c t : ℤ, W = ⟨0, -3 * c, 2 * t + 1, 3 * c ^ 2, -c ^ 3 - t * (t + 1)⟩
  let W₀ : WeierstrassCurve ℤ := ⟨1, 0, 0, 0, 1⟩
  have h₀ : ¬ P W₀ := by
    rintro ⟨c, t, h⟩
    have hh : (1 : ℤ) = 0 := congrArg WeierstrassCurve.a₁ h
    norm_num at hh
  have hΔ₀ : W₀.Δ ≠ 0 := by decide
  have hheight₀ : coefficientHeight W₀ = 1 := by decide
  let F : ℕ → WeierstrassCurve ℤ := fun M => if P (E M) then W₀ else E M
  have hΔF (M : ℕ) : (F M).Δ ≠ 0 := by
    by_cases hm : P (E M)
    · simpa only [F, if_pos hm] using hΔ₀
    · simpa only [F, if_neg hm] using hΔ M
  have hPF (M : ℕ) : ¬ P (F M) := by
    by_cases hm : P (E M)
    · simpa only [F, if_pos hm] using h₀
    · simpa only [F, if_neg hm] using hm
  have hheightF : subpolynomial (fun M => (coefficientHeight (F M) : ℝ)) := by
    intro ε hε
    filter_upwards [hheight ε hε, eventually_two_le_rpow ε hε] with M he ht
    by_cases hm : P (E M)
    · simpa only [F, if_pos hm, hheight₀, Nat.cast_one] using
        (le_trans (by norm_num : (1 : ℝ) ≤ 2) ht)
    · simpa only [F, if_neg hm] using he
  have hcount := h₂ F hΔF hPF hheightF
  intro ε hε
  filter_upwards [hcount ε hε, eventually_two_le_rpow ε hε] with M hf ht
  by_cases hm : P (E M)
  · obtain ⟨c, t, hct⟩ := hm
    have hsmall : boxPointCount (E M) M ≤ 2 := by
      rw [hct]
      exact h₁ c t M
    exact (show (boxPointCount (E M) M : ℝ) ≤ 2 by exact_mod_cast hsmall).trans ht
  · simpa only [F, if_neg hm] using hf

end OMA.R_mo_336138_R1
