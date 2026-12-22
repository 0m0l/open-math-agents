import OMAStatements.S_mo_445432

-- Problem: factor group of all real sequences by the bounded ones (MathOverflow 445432)
-- Credit: @yhay81
-- The bounded sequences form a ℚ-subspace, so the quotient is a ℚ-vector space. It has the
-- cardinality of the continuum (it is a quotient of ℕ → ℝ, and t ↦ [n ↦ n t] is injective),
-- so its ℚ-dimension equals that of ℝ and the two are isomorphic.

namespace OMA.P445432

open Cardinal Module.Free

/-- Bounded sequences as a `ℚ`-subspace. -/
def bddQ : Submodule ℚ (ℕ → ℝ) where
  carrier := {a | ∃ C : ℝ, ∀ n, |a n| ≤ C}
  add_mem' := by
    rintro a b ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨C + D, fun n => (abs_add_le _ _).trans (add_le_add (hC n) (hD n))⟩
  zero_mem' := ⟨0, fun n => by simp⟩
  smul_mem' := by
    rintro q a ⟨C, hC⟩
    refine ⟨|(q : ℝ)| * C, fun n => ?_⟩
    simp only [Pi.smul_apply]
    rw [Rat.smul_def, abs_mul]
    exact mul_le_mul_of_nonneg_left (hC n) (abs_nonneg _)

lemma mk_quot : #((ℕ → ℝ) ⧸ bddQ) = 𝔠 := by
  apply le_antisymm
  · calc #((ℕ → ℝ) ⧸ bddQ) ≤ #(ℕ → ℝ) :=
          mk_le_of_surjective (Submodule.Quotient.mk_surjective bddQ)
      _ = 𝔠 := by simp [mk_real]
  · rw [← mk_real]
    refine mk_le_of_injective (f := fun t : ℝ =>
      (Submodule.Quotient.mk (fun n : ℕ => (n : ℝ) * t) : (ℕ → ℝ) ⧸ bddQ)) ?_
    intro t s h
    simp only at h
    rw [Submodule.Quotient.eq] at h
    obtain ⟨C, hC⟩ := h
    by_contra hts
    have hpos : 0 < |t - s| := abs_pos.mpr (sub_ne_zero.mpr hts)
    obtain ⟨n, hn⟩ := exists_nat_gt (C / |t - s|)
    have h1 := hC n
    simp only [Pi.sub_apply] at h1
    rw [← mul_sub, abs_mul, Nat.abs_cast] at h1
    rw [div_lt_iff₀ hpos] at hn
    linarith

lemma rank_quot : Module.rank ℚ ((ℕ → ℝ) ⧸ bddQ) = Module.rank ℚ ℝ := by
  rw [rank_eq_mk_of_infinite_lt, rank_eq_mk_of_infinite_lt, mk_quot,
    mk_real]
  · simpa [mk_real] using aleph0_lt_continuum
  · simpa [mk_quot] using aleph0_lt_continuum

lemma key (H : AddSubgroup (ℕ → ℝ)) (hH : ∀ a, a ∈ H ↔ ∃ C : ℝ, ∀ n, |a n| ≤ C) :
    Nonempty ((ℕ → ℝ) ⧸ H ≃+ ℝ) := by
  have hPH : bddQ.toAddSubgroup = H := by
    ext a
    rw [hH]
    rfl
  subst hPH
  exact ⟨(LinearEquiv.ofRankEq _ _ rank_quot).toAddEquiv⟩

end OMA.P445432

theorem OMA.solution : type_of% @OMA.S_mo_445432.main :=
  OMA.P445432.key _ (fun _ => Iff.rfl)

