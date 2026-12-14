import OMAStatements.S_arxiv_2609_32914
import Mathlib

namespace OMA.P_arxiv_2609_32914

theorem periodic_deriv (g : ℝ → ℝ) (T : ℝ) (hg : Function.Periodic g T) :
    Function.Periodic (deriv g) T := by
  intro x
  rw [← deriv_comp_add_const]
  have : (fun y => g (y + T)) = g := funext hg
  rw [this]

theorem ibp_periodic (f g : ℝ → ℝ) (T : ℝ) (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (hf' : Continuous (deriv f)) (hg' : Continuous (deriv g))
    (hpf : Function.Periodic f T) (hpg : Function.Periodic g T) :
    (∫ x in (0 : ℝ)..T, f x * deriv g x) = -(∫ x in (0 : ℝ)..T, deriv f x * g x) := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := f) (v := g)
    (fun x _ => (hf x).hasDerivAt) (fun x _ => (hg x).hasDerivAt)
    (hf'.intervalIntegrable _ _) (hg'.intervalIntegrable _ _)]
  have h1 : f T = f 0 := by simpa using hpf 0
  have h2 : g T = g 0 := by simpa using hpg 0
  rw [h1, h2]
  ring

theorem solution_main : type_of% @OMA.S_arxiv_2609_32914.main := by
  intro u hu hp
  have e2 : iteratedDeriv 2 u = deriv (deriv u) := by
    rw [iteratedDeriv_eq_iterate]; rfl
  have e3 : iteratedDeriv 3 u = deriv (deriv (deriv u)) := by
    rw [iteratedDeriv_eq_iterate]; rfl
  have e4 : iteratedDeriv 4 u = deriv (deriv (deriv (deriv u))) := by
    rw [iteratedDeriv_eq_iterate]; rfl
  have e1 : iteratedDeriv 1 u = deriv u := by
    rw [iteratedDeriv_eq_iterate]; rfl
  have d0 : Differentiable ℝ u := by
    simpa using hu.differentiable_iteratedDeriv 0 (by norm_num)
  have d1 : Differentiable ℝ (deriv u) := by
    rw [← e1]; exact hu.differentiable_iteratedDeriv 1 (by norm_num)
  have d2 : Differentiable ℝ (deriv (deriv u)) := by
    rw [← e2]; exact hu.differentiable_iteratedDeriv 2 (by norm_num)
  have d3 : Differentiable ℝ (deriv (deriv (deriv u))) := by
    rw [← e3]; exact hu.differentiable_iteratedDeriv 3 (by norm_num)
  have c1 : Continuous (deriv u) := d1.continuous
  have c2 : Continuous (deriv (deriv u)) := d2.continuous
  have c3 : Continuous (deriv (deriv (deriv u))) := d3.continuous
  have c4 : Continuous (deriv (deriv (deriv (deriv u)))) := by
    rw [← e4]; exact hu.continuous_iteratedDeriv 4 (by norm_num)
  have p1 := periodic_deriv u _ hp
  have p2 := periodic_deriv _ _ p1
  have p3 := periodic_deriv _ _ p2
  refine ⟨?_, ?_⟩
  · rw [e2, ibp_periodic u (deriv u) _ d0 d1 c1 c2 hp p1]
    congr 1
    apply intervalIntegral.integral_congr
    intro x _
    simp only [sq]
  · rw [e4, ibp_periodic u (deriv (deriv (deriv u))) _ d0 d3 c1 c4 hp p3]
    rw [ibp_periodic (deriv u) (deriv (deriv u)) _ d1 d2 c2 c3 p1 p2, e2, neg_neg]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [sq]

end OMA.P_arxiv_2609_32914

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_32914.main :=
  OMA.P_arxiv_2609_32914.solution_main
