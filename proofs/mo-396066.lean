import OMAStatements.S_mo_396066
open OMA.S_mo_396066 FreeGroup Subgroup

-- Induction on words (generalizing the coset g) shows every r g * w * r(g q w)^-1 maps into the closure;
-- conjugating by r 1 handles kernel words, and the generators lie in the kernel by simp with hr.
theorem OMA.solution : type_of% @OMA.S_mo_396066.main := by
  intro n k r hr
  let q := (perm n).rangeRestrict
  have P (w : W n) (g) : artin n k (r g * w * (r (g * q w))⁻¹) ∈ closure (Set.range fun a : (perm n).range × Adj n => artin n k (r a.1 * of a.2 * (r (a.1 * ⟨perm n (of a.2), of a.2, rfl⟩))⁻¹)) := by
    induction w using FreeGroup.induction_on generalizing g with
    | C1 => simp
    | of p => exact subset_closure ⟨(g, p), rfl⟩
    | inv_of p h => simpa [mul_assoc] using inv_mem (h (g * q (of p)⁻¹))
    | mul u v hu hv => simpa [mul_assoc] using mul_mem (hu g) (hv (g * q u))
  refine le_antisymm ?_ ((closure_le _).2 ?_)
  · rintro _ ⟨w, hw, rfl⟩
    simpa [mul_assoc, show q w = 1 from Subtype.ext hw] using P ((r 1)⁻¹ * w * r 1) 1
  · rintro _ ⟨⟨g, p⟩, rfl⟩
    exact ⟨_, by simp [hr], rfl⟩
