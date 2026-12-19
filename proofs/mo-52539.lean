import OMAStatements.S_mo_52539
namespace OMA.PoleData
open OMA.S_mo_52539 Polynomial
noncomputable section
variable {n m : ℕ}

theorem tail_eq (s : System n m) (p : ℕ →₀ V m) (k : ℕ) :
    tailCoeff s p k = s.C ((s.A ^ k) (reach s p)) := by
  classical
  unfold tailCoeff reach
  simp [Finsupp.lsum_apply, Finsupp.sum, map_sum, pow_add, Module.End.mul_apply]

theorem convolution (s : System n m) (p : ℕ →₀ V m) (q : ℂ[X]) (k : ℕ) :
    q.sum (fun j c => c • tailCoeff s p (k+j)) =
      s.C ((s.A ^ k) (aeval s.A q (reach s p))) := by
  induction q using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [sum_add_index _ _ _ (by simp) (by simp [add_smul]), hf, hg]
    simp
  | monomial j c =>
    rw [sum_monomial_index _ _ (by simp), tail_eq, aeval_monomial]
    simp [pow_add, Module.End.mul_apply, Algebra.algebraMap_eq_smul_one]

def ann (s : System n m) (x : V n) : Ideal ℂ[X] where
  carrier := {q | aeval s.A q x = 0}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg; change aeval s.A f x = 0 at hf; change aeval s.A g x = 0 at hg; simpa [hf, hg]
  smul_mem' := by intro f g hg; change aeval s.A g x = 0 at hg; change aeval s.A (f*g) x = 0; simp [Module.End.mul_apply, hg]

theorem local_global (s : System n m) (hs : Minimal s) (p : ℕ →₀ V m) :
    (∀ a, poleAtMost s p a 0) ↔ reach s p = 0 := by
  classical
  constructor
  · intro h
    let I := ann s (reach s p)
    let g := Submodule.IsPrincipal.generator I
    have hg : IsUnit g := by
      by_contra hu
      obtain ⟨a,ha⟩ := IsAlgClosed.exists_root g (fun e => hu (Polynomial.isUnit_iff_degree_eq_zero.mpr e))
      obtain ⟨q,hq,hk⟩ := h a
      have hqI : q ∈ I := by
        apply hs.2
        intro k
        simpa only [pow_zero, mul_one, convolution] using hk k
      obtain ⟨d,hd⟩ := (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp hqI
      apply hq
      change g.eval a = 0 at ha
      rw [hd, eval_mul, ha, zero_mul]
    have ht := I.eq_top_of_isUnit_mem (Submodule.IsPrincipal.generator_mem I) hg
    have h1 : (1 : ℂ[X]) ∈ I := by simp [ht]
    change aeval s.A (1 : ℂ[X]) (reach s p) = 0 at h1
    simpa using h1
  · intro h a
    refine ⟨1, by simp, fun k => ?_⟩
    simp [convolution, h]

theorem reach_single (s : System n m) (i : ℕ) (u : V m) :
    reach s (Finsupp.single i u) = (s.A^i) (s.B u) := by
  simp [reach, Finsupp.lsum_single]

end
end OMA.PoleData

open OMA.S_mo_52539 OMA.PoleData in
theorem OMA.solution : type_of% @OMA.S_mo_52539.main := by
  classical
  intro n m s t hs ht hp
  have hker : LinearMap.ker (reach t) = LinearMap.ker (reach s) := by
    ext p
    change reach t p = 0 ↔ reach s p = 0
    rw [← local_global t ht, ← local_global s hs]
    exact forall_congr' fun a => (hp p a 0).symm
  let N := ((reach t).quotKerEquivOfSurjective ht.1).symm ≪≫ₗ
    (Submodule.quotEquivOfEq _ _ hker) ≪≫ₗ (reach s).quotKerEquivOfSurjective hs.1
  have hn p : N (reach t p) = reach s p := by simp [N, Submodule.quotEquivOfEq_mk]
  have hsingle (i : ℕ) (u : V m) : N ((t.A^i) (t.B u)) = (s.A^i) (s.B u) := by
    simpa only [reach_single] using hn (Finsupp.single i u)
  refine ⟨N, ?_, fun u => by simpa using hsingle 0 u⟩
  intro x
  obtain ⟨p,rfl⟩ := ht.1 x
  rw [hn]
  simp only [reach, Finsupp.lsum_apply, Finsupp.sum, LinearMap.comp_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simpa only [pow_succ', Module.End.mul_apply] using hsingle (i+1) (p i)
