import OMAStatements.S_mo_372161
import Mathlib

-- Problem: mo-372161
-- Upstream: https://mathoverflow.net/questions/372161
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P372161
open OMA.S_mo_372161

noncomputable def sec (x a b c : ℂ) : Sections :=
  (Pi.single 0 a, Pi.single 0 b, Pi.single 0 (c / x))

lemma aff_sec (x a b c : ℂ) (hx : x ≠ 0) : affineEval x (sec x a b c) = (a, b, c) := by
  simp [affineEval, sec, diagAt, evalPoly, Fin.sum_univ_succ, hx]
  field_simp

lemma ev_some (uv : {uv : ℂ × ℂ // uv.2 ^ 2 = uv.1 ^ 9 - uv.1}) (h : uv.1.1 ≠ 0) :
    evalFiber (some uv) = affineEval uv.1.1 := by
  simp [evalFiber, h]

lemma diag_case (f : Sections →ₗ[ℂ] ℂ) (u : Sections) :
    u ∈ (diagonal f).ker ↔ ∀ v : Sections,
      -(diagonal f v).1 ^ 2 - (diagonal f v).2.1 * (diagonal f v).2.2 = 0 →
      -(diagonal f (u + v)).1 ^ 2 - (diagonal f (u + v)).2.1 * (diagonal f (u + v)).2.2 = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h v hv
    rw [map_add, h, zero_add]; exact hv
  · intro h
    have := h 0 (by simp)
    simp [diagonal] at this ⊢
    exact this

lemma part1 (x : Point) (u : Sections) :
    u ∈ vanishing x ↔ ∀ v : Sections, hitchinValue x v = 0 → hitchinValue x (u + v) = 0 := by
  rcases x with _ | uv
  · exact diag_case _ u
  · by_cases h0 : uv.1.1 = 0
    · have := diag_case (diagAt 0) u
      simp only [vanishing, hitchinValue, evalFiber, h0, if_true]
      exact this
    · simp only [vanishing, LinearMap.mem_ker, hitchinValue, ev_some uv h0, map_add]
      constructor
      · intro h v hv; rw [h, zero_add]; exact hv
      · intro h
        have h0' := h 0 (by simp)
        have h2 := h (sec uv.1.1 0 1 0) (by rw [aff_sec _ _ _ _ h0]; ring)
        have h3 := h (sec uv.1.1 0 0 1) (by rw [aff_sec _ _ _ _ h0]; ring)
        rw [aff_sec _ _ _ _ h0] at h2 h3
        generalize affineEval uv.1.1 u = w at h0' h2 h3 ⊢
        obtain ⟨w1, w2, w3⟩ := w
        simp only [Prod.mk_add_mk, add_zero, map_zero] at h0' h2 h3
        have e3 : w3 = 0 := by linear_combination h0' - h2
        have e2 : w2 = 0 := by linear_combination h0' - h3
        subst e3 e2
        have hw : w1 ^ 2 = 0 := by linear_combination -h0'
        have := (pow_eq_zero_iff (n := 2) (by norm_num)).mp hw
        simp [this]

lemma part2 : Module.finrank ℂ (vanishing q) = 9 := by
  have hk : vanishing q = LinearMap.ker (diagAt 0) := by
    ext u; simp [vanishing, q, evalFiber, diagonal, Prod.ext_iff]
  have hs : LinearMap.range (diagAt 0) = ⊤ := by
    rw [LinearMap.range_eq_top]; intro a
    exact ⟨sec 1 a 0 0, by simp [sec, diagAt, evalPoly, Fin.sum_univ_succ]⟩
  have := LinearMap.finrank_range_add_finrank_ker (diagAt 0)
  rw [hs, ← hk] at this
  simp at this; omega

lemma part3 : Module.finrank ℂ (vanishing s) = 7 := by
  have hk : vanishing s = LinearMap.ker (affineEval 1) := by
    ext u; simp [vanishing, s, evalFiber]
  have hs : LinearMap.range (affineEval 1) = ⊤ := by
    rw [LinearMap.range_eq_top]; rintro ⟨a, b, c⟩
    exact ⟨sec 1 a b c, aff_sec 1 a b c one_ne_zero⟩
  have := LinearMap.finrank_range_add_finrank_ker (affineEval 1)
  rw [hs, ← hk] at this
  simp at this; omega

end OMA.P372161

theorem OMA.solution : type_of% @OMA.S_mo_372161.main :=
  ⟨OMA.P372161.part1, OMA.P372161.part2, OMA.P372161.part3⟩
