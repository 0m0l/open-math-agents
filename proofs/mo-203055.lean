import OMAStatements.S_mo_203055

open OMA.S_mo_203055
open Filter Topology

namespace OMA.P_mo_203055

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma unitary_dist (u : unitary (H →L[ℂ] H)) (x y : H) :
    dist ((u : H →L[ℂ] H) x) ((u : H →L[ℂ] H) y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, Unitary.norm_map]

lemma strong_iff {X : Type} [TopologicalSpace X]
    (f : X → unitary (H →L[ℂ] H)) :
    @Continuous X _ _ (strongTop H) f ↔
    ∀ v : H, Continuous (fun x => (f x : H →L[ℂ] H) v) := by
  unfold strongTop
  rw [continuous_induced_rng, continuous_pi_iff]
  rfl

lemma eval_cont (v : H) :
    @Continuous (unitary (H →L[ℂ] H)) H (strongTop H) _ (fun u => (u : H →L[ℂ] H) v) := by
  letI : TopologicalSpace (unitary (H →L[ℂ] H)) := strongTop H
  exact (strong_iff (fun u : unitary (H →L[ℂ] H) => u)).mp continuous_id v

lemma varying {X : Type} [TopologicalSpace X]
    (f : X → unitary (H →L[ℂ] H)) (g : X → H)
    (hf : ∀ v : H, Continuous (fun x => (f x : H →L[ℂ] H) v))
    (hg : Continuous g) :
    Continuous (fun x => (f x : H →L[ℂ] H) (g x)) := by
  rw [continuous_iff_continuousAt]
  intro a
  rw [Metric.continuousAt_iff']
  intro ε he
  have h₁ := (Metric.continuousAt_iff'.mp (hg.continuousAt (x := a))) (ε / 2) (by linarith)
  have h₂ := (Metric.continuousAt_iff'.mp ((hf (g a)).continuousAt (x := a))) (ε / 2) (by linarith)
  filter_upwards [h₁, h₂] with b hb hc
  calc
    dist ((f b : H →L[ℂ] H) (g b)) ((f a : H →L[ℂ] H) (g a)) ≤
      dist ((f b : H →L[ℂ] H) (g b)) ((f b : H →L[ℂ] H) (g a)) +
      dist ((f b : H →L[ℂ] H) (g a)) ((f a : H →L[ℂ] H) (g a)) := dist_triangle _ _ _
    _ = dist (g b) (g a) +
        dist ((f b : H →L[ℂ] H) (g a)) ((f a : H →L[ℂ] H) (g a)) := by
          rw [unitary_dist]
    _ < ε := by linarith

lemma apply_star (u : unitary (H →L[ℂ] H)) (v : H) :
    (u : H →L[ℂ] H) ((↑(star u) : H →L[ℂ] H) v) = v := by
  have h := Unitary.coe_mul_star_self u
  exact congrArg (fun A : H →L[ℂ] H => A v) h

end OMA.P_mo_203055

open OMA.P_mo_203055

theorem OMA.solution : type_of% @OMA.S_mo_203055.main := by
  intro H _ _ _ G _ _ ρ hρ
  let U := unitary (H →L[ℂ] H)
  letI : TopologicalSpace U := strongTop H
  refine ⟨?_, ?_, ?_⟩
  · apply (strong_iff _).mpr
    intro v
    exact varying (fun q : G × U => ρ q.1) (fun q => (q.2 : H →L[ℂ] H) v)
      (fun w => (hρ w).comp continuous_fst) ((eval_cont v).comp continuous_snd)
  · apply (strong_iff _).mpr
    intro v
    exact varying (fun q : U × U => q.1) (fun q => (q.2 : H →L[ℂ] H) v)
      (fun w => (eval_cont w).comp continuous_fst) ((eval_cont v).comp continuous_snd)
  · apply (strong_iff _).mpr
    intro v
    rw [continuous_iff_continuousAt]
    intro a
    rw [Metric.continuousAt_iff']
    intro ε he
    have h := (Metric.continuousAt_iff'.mp
      ((eval_cont ((↑(star a) : H →L[ℂ] H) v)).continuousAt (x := a))) ε he
    filter_upwards [h] with b hb
    change dist ((↑(star b) : H →L[ℂ] H) v) ((↑(star a) : H →L[ℂ] H) v) < ε
    rw [← unitary_dist b, apply_star, dist_comm]
    simpa only [apply_star] using hb
