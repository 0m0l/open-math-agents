import OMAStatements.S_mo_88967

open OMA.S_mo_88967

private theorem exp_logBranch {z : ℂ} (hz : z ≠ 0) (k : ℤ) :
    Complex.exp (logBranch z k) = z := by
  rw [logBranch, Complex.exp_add, Complex.exp_eq_one_iff.mpr ⟨k, rfl⟩,
    mul_one, Complex.exp_log hz]

private theorem transcendental_ne_zero {z : ℂ} (hz : Transcendental ℚ z) : z ≠ 0 := by
  rintro rfl
  exact hz (isAlgebraic_zero (R := ℚ) (A := ℂ))

private theorem mem_algebraicLogMultiples_iff (w : ℂ) :
    w ∈ algebraicLogMultiples ↔
      ∃ b : ℂ, b ≠ 0 ∧ IsAlgebraic ℚ b ∧ IsAlgebraic ℚ (Complex.exp (b * w)) := by
  constructor
  · rintro ⟨a, c, k, ha, ha_alg, hc, hc_alg, rfl⟩
    refine ⟨c⁻¹, inv_ne_zero hc, hc_alg.inv, ?_⟩
    rwa [← mul_assoc, inv_mul_cancel₀ hc, one_mul, exp_logBranch ha]
  · rintro ⟨b, hb, hb_alg, h⟩
    let a := Complex.exp (b * w)
    have ha : a ≠ 0 := Complex.exp_ne_zero _
    have he : Complex.exp (b * w) = Complex.exp (Complex.log a) :=
      (Complex.exp_log ha).symm
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
    refine ⟨a, b⁻¹, k, ha, h, inv_ne_zero hb, hb_alg.inv, ?_⟩
    calc
      w = b⁻¹ * (b * w) := by rw [← mul_assoc, inv_mul_cancel₀ hb, one_mul]
      _ = b⁻¹ * logBranch a k := congrArg (b⁻¹ * ·) hk

private theorem countable_algebraicLogMultiples : algebraicLogMultiples.Countable := by
  let : Countable {a : ℂ // IsAlgebraic ℚ a} := Algebraic.countable ℚ ℂ
  let value (p : {a : ℂ // IsAlgebraic ℚ a} × {c : ℂ // IsAlgebraic ℚ c} × ℤ) :=
    (p.2.1 : ℂ) * logBranch p.1 p.2.2
  refine (Set.countable_range value).mono ?_
  rintro w ⟨a, c, k, _, ha_alg, _, hc_alg, rfl⟩
  exact ⟨(⟨a, ha_alg⟩, ⟨c, hc_alg⟩, k), rfl⟩

private theorem typeI_iff {branches : Set ℤ} {z : ℂ} (hz : Transcendental ℚ z) :
    IsTypeI branches z ↔ ∀ k ∈ branches, logBranch z k ∉ algebraicLogMultiples := by
  constructor
  · intro h k hk hmem
    obtain ⟨b, hb, hb_alg, he⟩ := (mem_algebraicLogMultiples_iff _).mp hmem
    exact h.2 k hk b hb hb_alg he
  · intro h
    exact ⟨hz, fun k hk b hb hb_alg he =>
      h k hk ((mem_algebraicLogMultiples_iff _).mpr ⟨b, hb, hb_alg, he⟩)⟩

private theorem typeII_iff {branches : Set ℤ} {z : ℂ} (hz : Transcendental ℚ z) :
    IsTypeII branches z ↔ ∃ k ∈ branches, logBranch z k ∈ algebraicLogMultiples := by
  simp only [IsTypeII, hz, true_and, mem_algebraicLogMultiples_iff]

theorem OMA.solution : type_of% @OMA.S_mo_88967.main := by
  refine ⟨countable_algebraicLogMultiples, ?_, ?_⟩
  · intro branches _
    refine ⟨?_, fun z hz => ⟨typeI_iff hz, typeII_iff hz⟩⟩
    refine ((Algebraic.countable ℚ ℂ).union
      (countable_algebraicLogMultiples.image Complex.exp)).mono ?_
    intro z hz
    by_cases ha : IsAlgebraic ℚ z
    · exact Or.inl ha
    · right
      obtain ⟨k, _, hmem⟩ : ∃ k ∈ branches, logBranch z k ∈ algebraicLogMultiples := by
        by_contra h
        apply hz
        exact (typeI_iff ha).mpr (fun k hk hmem => h ⟨k, hk, hmem⟩)
      exact ⟨logBranch z k, hmem, exp_logBranch (transcendental_ne_zero ha) k⟩
  · intro z hz
    rw [typeII_iff hz]
    constructor
    · rintro ⟨k, _, hmem⟩
      exact ⟨logBranch z k, hmem, exp_logBranch (transcendental_ne_zero hz) k⟩
    · rintro ⟨w, hw, hwz⟩
      have he : Complex.exp w = Complex.exp (Complex.log z) :=
        hwz.trans (Complex.exp_log (transcendental_ne_zero hz)).symm
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
      refine ⟨k, Set.mem_univ k, ?_⟩
      change w = logBranch z k at hk
      rwa [← hk]
