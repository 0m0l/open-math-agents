import OMAStatements.S_mo_512906

namespace OMA.P_mo_512906
open OMA.S_mo_512906

theorem reg_cases (p : Regular) : p.val.1 = 0 ∨ p.val.1 = 1 := by
  obtain ⟨⟨x, y, z⟩, h1, h2⟩ := p
  rcases mul_eq_zero.1 h1 with h | h
  · exact Or.inl h
  · right; simp only at h h2 ⊢; rw [h, add_zero] at h2; exact h2

theorem const_first (γ : unitInterval → Regular) (hγ : Continuous γ) :
    ((γ 0).val.1 = 0 ↔ (γ 1).val.1 = 0) := by
  have hc : Continuous fun t => (γ t).val.1 :=
    continuous_fst.comp (continuous_subtype_val.comp hγ)
  have heq : {t | (γ t).val.1 = 0} = (fun t => (γ t).val.1) ⁻¹' {1}ᶜ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
    rcases reg_cases (γ t) with h | h <;> simp [h]
  have hcl : IsClopen {t | (γ t).val.1 = 0} :=
    ⟨isClosed_singleton.preimage hc, heq ▸ isClosed_singleton.isOpen_compl.preimage hc⟩
  rcases isClopen_iff.1 hcl with h | h
  · have h0 : (0 : unitInterval) ∉ {t | (γ t).val.1 = 0} := by rw [h]; exact id
    have h1 : (1 : unitInterval) ∉ {t | (γ t).val.1 = 0} := by rw [h]; exact id
    exact ⟨fun a => absurd a h0, fun a => absurd a h1⟩
  · have h0 : (0 : unitInterval) ∈ {t | (γ t).val.1 = 0} := by rw [h]; trivial
    have h1 : (1 : unitInterval) ∈ {t | (γ t).val.1 = 0} := by rw [h]; trivial
    exact ⟨fun _ => h1, fun _ => h0⟩

theorem cont_left : Continuous left := by
  unfold left; fun_prop

theorem cont_right : Continuous right := by
  unfold right; fun_prop

theorem path_left (f : Regular → ℤ) (hf : cocycle f) (z : ℂ) : f (left 0) = f (left z) := by
  have := hf (fun t => left ((t : ℝ) * z)) (cont_left.comp (by fun_prop))
  simpa using this

theorem path_right (f : Regular → ℤ) (hf : cocycle f) (z : ℂ) : f (right 0) = f (right z) := by
  have := hf (fun t => right ((t : ℝ) * z)) (cont_right.comp (by fun_prop))
  simpa using this

def seg1 (t : unitInterval) : Cone :=
  ⟨(1 - ((t : ℝ) : ℂ), 0, ((t : ℝ) : ℂ)), by
    refine ⟨by simp, fun h => ?_⟩
    simp only [Prod.mk.injEq] at h
    have : ((t : ℝ) : ℂ) = 0 := h.2.2
    rw [this, sub_zero] at h
    exact one_ne_zero h.1⟩

def seg2 (t : unitInterval) : Cone :=
  ⟨(0, ((t : ℝ) : ℂ), 1 - ((t : ℝ) : ℂ)), by
    refine ⟨by simp, fun h => ?_⟩
    simp only [Prod.mk.injEq] at h
    have : ((t : ℝ) : ℂ) = 0 := h.2.1
    rw [this, sub_zero] at h
    exact one_ne_zero h.2.2⟩

end OMA.P_mo_512906

open OMA.S_mo_512906 OMA.P_mo_512906 in
/-- Explicit inverse scaling 1/(x+y); the first coordinate of a path in the regular part is constantly 0 or 1 (clopen in the interval), each branch is path connected via left/right (t z); the cone minus the origin is path connected through [0:0:1], so no cocycle extends the indicator. -/
theorem OMA.solution : type_of% @OMA.S_mo_512906.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z hxy hne
    have hs : x + y ≠ 0 := by
      rcases mul_eq_zero.1 hxy with h | h
      · rw [h, zero_add]; exact hne.resolve_left (not_not.2 h)
      · rw [h, add_zero]; exact hne.resolve_right (not_not.2 h)
    refine ⟨(x + y)⁻¹, ⟨inv_ne_zero hs, ⟨((x + y)⁻¹ * x, (x + y)⁻¹ * y, (x + y)⁻¹ * z), ?_, ?_⟩, rfl⟩, ?_⟩
    · show (x + y)⁻¹ * x * ((x + y)⁻¹ * y) = 0
      rw [mul_mul_mul_comm, hxy, mul_zero]
    · show (x + y)⁻¹ * x + (x + y)⁻¹ * y = 1
      rw [← mul_add, inv_mul_cancel₀ hs]
    · rintro r ⟨_, p, hp⟩
      have h2 := p.2.2
      rw [hp] at h2
      simp only at h2
      rw [← mul_add] at h2
      exact eq_inv_of_mul_eq_one_left h2
  · intro a b
    refine ⟨fun γ hγ => ?_, by simp [classes, left], by simp [classes, right]⟩
    have := const_first γ hγ
    unfold classes
    by_cases h : (γ 0).val.1 = 0
    · rw [if_pos h, if_pos (this.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]
  · intro f hf
    funext p
    unfold classes
    rcases reg_cases p with h | h
    · rw [if_pos h]
      have hp : p = right p.val.2.2 := by
        obtain ⟨⟨x, y, z⟩, h1, h2⟩ := p
        simp only at h h2 ⊢
        subst h
        rw [zero_add] at h2
        subst h2
        rfl
      rw [hp, ← path_right f hf]
    · rw [if_neg (by rw [h]; exact one_ne_zero)]
      have hp : p = left p.val.2.2 := by
        obtain ⟨⟨x, y, z⟩, h1, h2⟩ := p
        simp only at h h1 h2 ⊢
        subst h
        rw [one_mul] at h1
        subst h1
        rfl
      rw [hp, ← path_left f hf]
  · rintro ⟨g, hg, hgc⟩
    have e1 := hg seg1 (by unfold seg1; fun_prop)
    have e2 := hg seg2 (by unfold seg2; fun_prop)
    have a1 : g (seg1 0) = 1 := by
      rw [hgc (left 0) (seg1 0) (by simp [seg1, left])]
      simp [classes, left]
    have a2 : g (seg2 1) = 0 := by
      rw [hgc (right 0) (seg2 1) (by simp [seg2, right])]
      simp [classes, right]
    have m : seg1 1 = seg2 0 := by simp [seg1, seg2]
    rw [m] at e1
    have h10 : (1:ℤ) = 0 := a1.symm.trans (e1.trans (e2.trans a2))
    exact absurd h10 (by decide)
