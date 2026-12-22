import OMAStatements.S_mo_71989
namespace OMA.P_mo_71989
open OMA.S_mo_71989

noncomputable def circ : Curve := fun i => ![Real.cos, Real.sin, fun _ => (0 : ℝ)] i

lemma vel (s : ℝ) : velocity circ s = ![-Real.sin s, Real.cos s, 0] := by
  funext i
  fin_cases i <;> simp [velocity, circ, Real.deriv_cos, Real.deriv_sin]

lemma acc (s : ℝ) : acceleration circ s = ![-Real.cos s, -Real.sin s, 0] := by
  funext i
  have h : ∀ j, (fun u => velocity circ u j) = fun u => ![-Real.sin u, Real.cos u, 0] j := by
    intro j; funext u; rw [vel]
  fin_cases i <;> simp [acceleration, h, Real.deriv_cos, Real.deriv_sin]

end OMA.P_mo_71989

open OMA.S_mo_71989 OMA.P_mo_71989 in
/-- Uniform horizontal circular motion satisfies the rail law (reaction orthogonal to the
velocity) but not the post's law, whose right side vanishes while the acceleration does not. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_71989.main) := by
  intro H
  have hiff := H Set.univ circ isOpen_univ Set.ordConnected_univ Set.univ_nonempty
    (by
      intro i
      fin_cases i
      · exact Real.contDiff_cos.contDiffOn
      · exact Real.contDiff_sin.contDiffOn
      · exact contDiffOn_const)
    (by
      intro t _ h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      rw [vel] at h0 h1
      simp at h0 h1
      have := Real.sin_sq_add_cos_sq t
      rw [h0, h1] at this
      norm_num at this)
  have hrail : RailLaw Set.univ circ := by
    intro t _
    refine ⟨![-Real.cos t, -Real.sin t, 1], ?_, ?_⟩
    · rw [vel]; simp [dot]; ring
    · intro i; rw [acc]; fin_cases i <;> simp [gravity]
  have hp := hiff.2 hrail 0 (Set.mem_univ _) 0
  rw [acc, vel] at hp
  simp [dot, gravity] at hp
