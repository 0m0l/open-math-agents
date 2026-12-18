import OMAStatements.S_mo_355455
open OMA.S_mo_355455

-- The gauge step is a single simp (units smul algebra, IsUnit.smul_eq_zero) plus abel; it is obtained
-- from the goal itself by refine, then reused: normalization is the gauge by (n a)⁻¹ (simp_all).
theorem OMA.solution : type_of% @OMA.S_mo_355455.main := by
  intro R E F H _ _ _ _ _ _ _ G A W d C P L n hL hC hd hn hA
  have hLi (u : Rˣ) : L u⁻¹ = -L u := eq_neg_of_add_eq_zero_left (by rw [← hL, inv_mul_cancel]; simpa using hL 1 1)
  refine (fun step => ⟨step, fun a ha t => ?_, fun a ha b hb t s => ⟨fun h => ⟨n b * (n a)⁻¹, G.mul_mem (hn b hb) (G.inv_mem (hn a ha)), ?_⟩, fun ⟨u, hu, hh⟩ => ?_⟩⟩) fun u hu a ha t => ?_
  · have ⟨ha', he⟩ := hA u hu a ha
    simp [gaugePair, normalized, Sol, he, hd, hC, ha', smul_smul, mul_assoc, ← smul_add, u.isUnit.smul_eq_zero, hL]
    abel
  · have := step _ (G.inv_mem (hn a ha)) a ha t
    simp_all [gaugePair, normalized]
  · simp [normalized, gaugePair, Prod.ext_iff, hL, hLi] at h ⊢
    exact ⟨by rw [mul_smul, h.1]; simp [smul_smul], by rw [eq_sub_of_add_eq h.2.symm]; abel⟩
  · simpa [hh, eq_comm] using (step u hu a ha t).2.2
