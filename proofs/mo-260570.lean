import OMAStatements.S_mo_260570
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_260570.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    unfold OMA.S_mo_260570.cover
    exact Quotient.eq (r := OMA.S_mo_260570.orbit)
  · refine ⟨(((1/4 : ℝ) : AddCircle (1:ℝ)), 0), ?_⟩
    intro h
    have h1 : (((1/4 : ℝ) : AddCircle (1:ℝ))) = -(((1/4 : ℝ) : AddCircle (1:ℝ))) :=
      congrArg Prod.fst h
    have h2 : (((1/2 : ℝ) : AddCircle (1:ℝ))) = 0 := by
      have : (((1/2 : ℝ) : AddCircle (1:ℝ))) = (((1/4 : ℝ) : AddCircle (1:ℝ))) + (((1/4 : ℝ) : AddCircle (1:ℝ))) := by
        rw [← AddCircle.coe_add]; norm_num
      rw [this]
      nth_rewrite 2 [h1]
      simp
    rw [AddCircle.coe_eq_zero_iff] at h2
    obtain ⟨n, hn⟩ := h2
    simp at hn
    have h3 : (2 * n : ℝ) = 1 := by linarith
    have h4 : (2 * n : ℤ) = 1 := by exact_mod_cast h3
    omega
  · rintro ⟨u, v⟩
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective u
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective v
    refine ⟨(((s/2 : ℝ) : AddCircle (1:ℝ)), ((t/2 : ℝ) : AddCircle (1:ℝ))), ?_⟩
    simp only [Prod.mk.injEq, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg, sub_neg_eq_add]
    refine Prod.ext ?_ ?_
    · show ((s/2 : ℝ) : AddCircle (1:ℝ)) + ((s/2 : ℝ) : AddCircle (1:ℝ)) = (s : AddCircle (1:ℝ))
      rw [← AddCircle.coe_add]; congr 1; ring
    · show ((t/2 : ℝ) : AddCircle (1:ℝ)) + ((t/2 : ℝ) : AddCircle (1:ℝ)) = (t : AddCircle (1:ℝ))
      rw [← AddCircle.coe_add]; congr 1; ring
  · rintro ⟨B, hB⟩
    have := hB (1, 0) (0, 1)
    simp [OMA.S_mo_260570.theta] at this
    omega
