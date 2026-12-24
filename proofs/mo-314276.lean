import OMAStatements.S_mo_314276
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_314276

theorem part_one : ¬ (∀ (n : ℕ), 1 ≤ n → ∀ γ J : ℝ → V n,
    ZeroAcceleration γ →
    (∀ t, deriv γ t ≠ 0 ∧ metric (deriv γ t) (deriv γ t) = 0) →
    ZeroAcceleration J →
    ∃ P N : ℝ → V n, (∀ t, J t = P t + N t) ∧
      (∀ t, ∃ a : ℝ, P t = a • deriv γ t) ∧
      (∀ t, metric (N t) (deriv γ t) = 0)) := by
  intro h
  let v : V 1 := (1, fun _ => 1)
  let w : V 1 := (0, fun _ => 1)
  have hγ : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s • v) v t := by
    intro t
    simpa using (hasDerivAt_id t).smul_const v
  have dγ : deriv (fun s : ℝ => s • v) = fun _ => v := by
    funext t; exact (hγ t).deriv
  have dJ : deriv (fun _ : ℝ => w) = fun _ => 0 := by
    funext t; exact deriv_const t w
  obtain ⟨P, N, h1, h2, h3⟩ := h 1 le_rfl (fun s => s • v) (fun _ => w)
    ⟨fun t => by rw [dγ]; exact hγ t, fun t => by rw [dγ]; exact hasDerivAt_const t v⟩
    (fun t => by
      rw [dγ]
      refine ⟨?_, ?_⟩
      · intro hv
        have := congrArg Prod.fst hv
        simp [v] at this
      · simp [metric, v])
    ⟨fun t => by rw [dJ]; exact hasDerivAt_const t w, fun t => by rw [dJ]; exact hasDerivAt_const t 0⟩
  obtain ⟨a, ha⟩ := h2 0
  have e1 := h1 0
  have e3 := h3 0
  rw [dγ] at ha e3
  simp only at e1 ha e3
  have hN : N 0 = w - a • v := by rw [e1, ha]; abel
  rw [hN] at e3
  simp [metric, v, w] at e3

end OMA.S_mo_314276

open OMA.S_mo_314276 in
theorem OMA.solution : type_of% @OMA.S_mo_314276.main := by
  refine ⟨part_one, ?_⟩
  intro E _ _ _ v A hA
  intro S q
  have hle : ∀ t, S ≤ S.comap (A t).toLinearMap := by
    intro t
    rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_comap]
    simp [hA t]
  refine ⟨?_, fun t => S.mapQ S (A t).toLinearMap (hle t), ?_, ?_, ?_⟩
  · intro x y
    simp only [q, Submodule.mkQ_apply, Submodule.Quotient.eq, S, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, ha⟩; exact ⟨a, ha.symm⟩
    · rintro ⟨a, ha⟩; exact ⟨a, ha.symm⟩
  · intro t x
    simp [q]
  · intro C hC
    funext t
    apply Submodule.linearMap_qext
    ext x
    simpa [q] using hC t x
  · intro J K hJ hK
    refine ⟨fun t => by rw [(hJ t).deriv], fun t => ?_⟩
    rw [(hK t).deriv, map_neg]
    simp [q]
