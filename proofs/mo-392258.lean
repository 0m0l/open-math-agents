import OMAStatements.S_mo_392258
open OMA.S_mo_392258

-- A prime divides a power of two exactly when it is two; disc 2 = 2^3 and disc (-1) = -2^2 hold by rfl.
lemma k {q n : ℕ} (hq : q.Prime) (hn : n ≠ 0) : (q : ℤ) ∣ 2 ^ n ↔ q = 2 := by
  norm_cast; exact (hq.prime.dvd_pow_iff_dvd hn).trans (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two)

-- I lies in quad (-1) = quad 2, but quad 2 sits inside the reals since its generators are the real numbers ±√2.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392258.main) := fun h => by
  have hi : Complex.I ∈ quad 2 := h 2 2 ⟨by norm_num, by decide, by decide, fun q hq => by
      rw [show disc 2 = 2^3 from rfl]; exact k hq (by decide)⟩ (-1) ⟨by simp, by decide, by decide,
      fun q hq => by rw [show disc (-1) = -2^2 from rfl, dvd_neg]; exact k hq (by decide)⟩ ▸
    IntermediateField.subset_adjoin ℚ _ (by simp)
  obtain ⟨r, hr⟩ := (IntermediateField.adjoin_le_iff (T := (IsScalarTower.toAlgHom ℚ ℝ ℂ).fieldRange)).2
    (fun z (hz : z^2 = _) => (eq_or_eq_neg_of_sq_eq_sq z √2 (by simp [hz, ← Complex.ofReal_pow])).elim
      (⟨√2, ·.symm⟩) fun e => ⟨-√2, by simp [e]⟩) hi
  simpa using congrArg Complex.im hr
