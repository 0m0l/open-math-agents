import OMAStatements.S_mo_264017

open OMA.S_mo_264017

private def nextRay (rays : List (ℤ × ℤ)) (i : Fin rays.length) : ℤ × ℤ :=
  rays.get ⟨(i.1 + 1) % rays.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private def edgeNormal (u v : ℤ × ℤ) : ℤ × ℤ :=
  (u.2 - v.2, v.1 - u.1)

private def pairing (m v : ℤ × ℤ) : ℤ := m.1 * v.1 + m.2 * v.2

private theorem smoothOfChecks (rays : List (ℤ × ℤ))
    (hlen : 3 ≤ rays.length)
    (hdet : ∀ i : Fin rays.length, det2 (rays.get i) (nextRay rays i) = 1)
    (hsupport : ∀ i : Fin rays.length,
      pairing (edgeNormal (rays.get i) (nextRay rays i)) (rays.get i) = -1 ∧
      pairing (edgeNormal (rays.get i) (nextRay rays i)) (nextRay rays i) = -1 ∧
      ∀ j : Fin rays.length,
        -1 ≤ pairing (edgeNormal (rays.get i) (nextRay rays i)) (rays.get j)) :
    IsSmoothReflexive rays := by
  refine ⟨hlen, hdet, ?_⟩
  intro i
  exact ⟨edgeNormal (rays.get i) (nextRay rays i), hsupport i⟩

private theorem fansSmooth : ∀ rays ∈ dpFans, IsSmoothReflexive rays := by
  intro rays hr
  simp only [dpFans, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals exact smoothOfChecks _ (by decide) (by decide) (by decide)

theorem OMA.solution : type_of% @OMA.S_mo_264017.main := by
  refine ⟨fansSmooth, ?_, ?_, by decide⟩
  · intro rays hr
    obtain ⟨_, hdet, _⟩ := fansSmooth rays hr
    constructor
    · intro v _
      simp [liftRay]
    · intro i h
      simpa [det3, liftRay, det2] using hdet i
  · refine ⟨by decide, by decide, ?_⟩
    intro rays hr
    simp only [dpFans, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
