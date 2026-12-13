import OMAStatements.S_mo_204080
import Mathlib

noncomputable def fsw204080 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

noncomputable def L204080 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0

noncomputable def Bl204080 : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  LinearMap.mk₂ ℝ (fun a b : ℝ × ℝ => (-a.1*b.1 + (a.1-a.2)*(b.1-b.2), a.2*b.2 + (a.1-a.2)*(b.1-b.2)))
    (by intros; ext <;> simp <;> ring) (by intros; ext <;> simp <;> ring)
    (by intros; ext <;> simp <;> ring) (by intros; ext <;> simp <;> ring)

noncomputable def B204080 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : ((ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) ≃ₗ[ℝ] ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ))).toLinearMap
      ∘ₗ Bl204080)

theorem hB204080 (a b : ℝ × ℝ) : B204080 a b =
    (-a.1*b.1 + (a.1-a.2)*(b.1-b.2), a.2*b.2 + (a.1-a.2)*(b.1-b.2)) := rfl

theorem hf204080 (x : ℝ × ℝ) : fsw204080 x = (x.2, x.1) := rfl

theorem hL204080 (x : ℝ × ℝ) : L204080 x = (x.1, 0) := rfl

open OMA.S_mo_204080 in
theorem OMA.solution : type_of% @OMA.S_mo_204080.main := by
  refine ⟨fsw204080, fun _ => (1, 1), fun _ => L204080, fun _ => B204080, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x; rfl
  · exact map_zero _
  · exact fsw204080.contDiff
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · intro x; rfl
  · intro x a b
    rw [hB204080, hB204080]
    ext <;> simp only <;> ring
  · intro x a
    unfold pullOne
    rw [hB204080, hf204080, hL204080, hL204080, hf204080]
    ext <;> simp
  · intro x
    refine ⟨(1, 0), ?_⟩
    unfold pullOne
    rw [hf204080, hL204080, hL204080, hf204080]
    simp
  · rintro ⟨Q, hQ⟩
    have h1 := hQ 0 (1, 0) (1, 0)
    have h2 := hQ 0 (0, 1) (0, 1)
    unfold pullTwo at h1 h2
    simp only [hf204080, hB204080, Prod.fst_zero, Prod.snd_zero, Prod.mk_zero_zero] at h1 h2
    have e1 := congrArg Prod.fst h1
    have e2 := congrArg Prod.snd h1
    have e3 := congrArg Prod.fst h2
    have e4 := congrArg Prod.snd h2
    simp only [Prod.fst_sub, Prod.snd_sub] at e1 e2 e3 e4
    norm_num at e1 e2 e3 e4
    linarith
