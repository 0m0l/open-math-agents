import FormalConjectures.GreensOpenProblems.«31»

-- Reduction Green31.green_31.variants.zmod_p.R2 of Ben Green's Open Problem 31 — zmod p
-- Credit: @UCHAkerman

/-! A reduction to a lower construction bound and an upper counting bound for Sidon sets. -/

namespace OMA.R_Green31_green_31_variants_zmod_p_R2

open Filter

private theorem exists_max_sidon {p : ℕ} (hp : p.Prime) :
    ∃ S : Finset (ZMod p), IsSidon (S : Set (ZMod p)) ∧
      ∀ T : Finset (ZMod p), IsSidon (T : Set (ZMod p)) → T.card ≤ S.card := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let candidates : Finset (Finset (ZMod p)) := (Finset.univ : Finset (ZMod p)).powerset.filter
    (fun T : Finset (ZMod p) ↦ IsSidon (T : Set (ZMod p)))
  have hmem (T : Finset (ZMod p)) : T ∈ candidates ↔ IsSidon (T : Set (ZMod p)) := by
    simp [candidates]
  have hempty : IsSidon ((∅ : Finset (ZMod p)) : Set (ZMod p)) := by simp [IsSidon]
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image candidates Finset.card
    ⟨∅, (hmem ∅).mpr hempty⟩
  exact ⟨S, (hmem S).mp hS, fun T hT ↦ hmax T ((hmem T).mpr hT)⟩

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ in atTop, p.Prime →
    ∃ T : Finset (ZMod p), IsSidon (T : Set (ZMod p)) ∧
      (1 - ε) * Real.sqrt (p : ℝ) ≤ (T.card : ℝ)

def H2 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ T : Finset (ZMod p), IsSidon (T : Set (ZMod p)) →
    (T.card : ℝ) ≤ Real.sqrt (p : ℝ) + 1

theorem main : H1 → H2 → type_of% @Green31.green_31.variants.zmod_p := by
  classical
  intro h1 h2
  let S (p : ℕ) : Finset (ZMod p) :=
    if hp : p.Prime then (exists_max_sidon hp).choose else ∅
  have hS (p : ℕ) (hp : p.Prime) : IsSidon (S p : Set (ZMod p)) ∧
      ∀ T : Finset (ZMod p), IsSidon (T : Set (ZMod p)) → T.card ≤ (S p).card := by
    simpa only [S, dif_pos hp] using (exists_max_sidon hp).choose_spec
  let o : ℕ → ℝ := fun p ↦ if p.Prime then (S p).card / Real.sqrt (p : ℝ) - 1 else 0
  have hsqrt (p : ℕ) (hp : p.Prime) : 0 < Real.sqrt (p : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast hp.pos)
  refine ⟨S, o, ?_, fun p hp ↦ (hS p hp).1, ?_⟩
  · apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    filter_upwards [h1 ε hε, eventually_ge_atTop ⌈(1 / ε) ^ 2⌉₊] with p hlower hpLarge
    by_cases hp : p.Prime
    · obtain ⟨T, hT, hTcard⟩ := hlower hp
      have hmax : (T.card : ℝ) ≤ (S p).card := by exact_mod_cast (hS p hp).2 T hT
      have hlo : 1 - ε ≤ (S p).card / Real.sqrt (p : ℝ) :=
        (le_div_iff₀ (hsqrt p hp)).mpr (hTcard.trans hmax)
      have hpReal : (1 / ε) ^ 2 ≤ (p : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hpLarge)
      have hroot : 1 / ε ≤ Real.sqrt (p : ℝ) := by
        calc
          1 / ε = Real.sqrt ((1 / ε) ^ 2) :=
            (Real.sqrt_sq (one_div_nonneg.mpr hε.le)).symm
          _ ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt hpReal
      have hunit : 1 ≤ ε * Real.sqrt (p : ℝ) := by
        simpa [mul_comm] using (div_le_iff₀ hε).mp hroot
      have hupper : (S p).card / Real.sqrt (p : ℝ) ≤ 1 + ε := by
        apply (div_le_iff₀ (hsqrt p hp)).mpr
        calc
          ((S p).card : ℝ) ≤ Real.sqrt (p : ℝ) + 1 := h2 p hp (S p) (hS p hp).1
          _ ≤ (1 + ε) * Real.sqrt (p : ℝ) := by linarith [add_mul 1 ε (Real.sqrt (p : ℝ))]
      simp only [o, if_pos hp, Real.norm_eq_abs, norm_one, mul_one]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · simp [o, hp, hε.le]
  · intro p hp
    simp only [o, if_pos hp]
    rw [show 1 + ((S p).card / Real.sqrt (p : ℝ) - 1) =
        (S p).card / Real.sqrt (p : ℝ) by ring]
    exact (div_mul_cancel₀ _ (hsqrt p hp).ne').symm

end OMA.R_Green31_green_31_variants_zmod_p_R2
