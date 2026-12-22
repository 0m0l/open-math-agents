import OMAStatements.S_mo_306090
import Mathlib
open OMA.S_mo_306090 Complex

theorem f : irreducibleOn special := by
  intro W H
  refine or_iff_not_imp_left.2 fun h => eq_top_iff.2 fun z _ => ?_
  obtain ⟨v, hv, hn⟩ := W.exists_mem_ne_zero_of_ne_bot h
  have s u (hu : u ∈ W) : (u.2, -u.1) ∈ W := by simpa [act] using H 0 1 (by simp [special]) u hu
  have d u (hu : u ∈ W) (c : u.1 ≠ 0) : ((1 : ℂ), (0 : ℂ)) ∈ W := by
    convert W.smul_mem (2 * u.1)⁻¹ (W.add_mem hu (W.smul_mem (-I) (H I 0 (by simp [special]) u hu))) using 1
    ext <;> simp [act] <;> field_simp <;> ring_nf <;> norm_num
  have e : ((1 : ℂ), (0 : ℂ)) ∈ W := by
    by_cases c : v.1 = 0
    · exact d _ (s v hv) (by simpa [c] using fun h => hn (Prod.ext c h))
    · exact d v hv c
  simpa using W.add_mem (W.smul_mem z.1 e) (W.smul_mem (-z.2) (s _ e))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306090.main) := by
  intro h
  rcases h f (LinearMap.ker (LinearMap.snd ℂ ℂ ℂ)) (fun a b hb v hv => by simp_all [act]) with h | h
  · simpa using h.le (show ((1 : ℂ), (0 : ℂ)) ∈ _ from rfl)
  · simpa using h.ge (show ((0 : ℂ), (1 : ℂ)) ∈ ⊤ from trivial)
