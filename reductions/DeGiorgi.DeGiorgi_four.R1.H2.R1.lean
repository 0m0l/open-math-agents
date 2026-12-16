import OMAReductions.R_DeGiorgi_DeGiorgi_four_R1
import Mathlib

/-!
Construct the two end profiles pointwise by order completeness.
A strict comparison with the original solution rules out a layer at
either end once the three analytic inputs below are available.
-/

namespace OMA.R_DeGiorgi_DeGiorgi_four_R1_H2_R1
open Filter Topology InnerProductSpace
open scoped Laplacian

/-- Compactness and stability of pointwise limits of vertical translates. -/
def H1 : Prop :=
  ∀ u v : (EuclideanSpace ℝ (Fin 4)) → ℝ, (ContDiff ℝ 2 u ∧ (∃ C : ℝ, ∀ x, |u x| ≤ C) ∧ (∀ x, Δ u x + u x - u
      x ^ 3 = 0)) → (∀ x, 0 < lineDeriv ℝ u x (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4))) → ∀ a :
      ℕ → ℝ,
    (∀ x, Tendsto (fun n => u (x + a n • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)))) atTop (𝓝 (v
        x))) → (ContDiff ℝ 2 v ∧ (∃ C : ℝ, ∀ x, |v x| ≤ C) ∧ (∀ x, Δ v x + v x - v x ^ 3 = 0)) ∧ (∃ w :
        (EuclideanSpace ℝ (Fin 4)) → ℝ, ContDiff ℝ 2 w ∧ (∀ x, 0 < w x) ∧
    ∀ x, Δ w x + (1 - 3 * v x ^ 2) * w x = 0)

/-- Classification in the three transverse dimensions. -/
def H2 : Prop :=
  ∀ v : (EuclideanSpace ℝ (Fin 4)) → ℝ, (ContDiff ℝ 2 v ∧ (∃ C : ℝ, ∀ x, |v x| ≤ C) ∧ (∀ x, Δ v x + v x - v x
      ^ 3 = 0)) → (∃ w : (EuclideanSpace ℝ (Fin 4)) → ℝ, ContDiff ℝ 2 w ∧ (∀ x, 0 < w x) ∧
    ∀ x, Δ w x + (1 - 3 * v x ^ 2) * w x = 0) → (∀ x (s : ℝ), v (x + s • (EuclideanSpace.single 0 1 :
        EuclideanSpace ℝ (Fin 4))) = v x) →
    (∀ x, v x = -1) ∨ (∀ x, v x = 1) ∨ (∃ f : ℝ → ℝ, StrictMono f ∧ ∃ a : (EuclideanSpace ℝ (Fin 4)) →ₗ[ℝ] ℝ,
        a ≠ 0 ∧ ∀ x, v x = f (a x))

/-- An invariant planar layer cannot lie strictly on one side of a rising solution. -/
def H3 : Prop :=
  ∀ u v : (EuclideanSpace ℝ (Fin 4)) → ℝ, (ContDiff ℝ 2 u ∧ (∃ C : ℝ, ∀ x, |u x| ≤ C) ∧ (∀ x, Δ u x + u x - u
      x ^ 3 = 0)) → (∀ x, 0 < lineDeriv ℝ u x (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4))) →
      (ContDiff ℝ 2 v ∧ (∃ C : ℝ, ∀ x, |v x| ≤ C) ∧ (∀ x, Δ v x + v x - v x ^ 3 = 0)) → (∃ f : ℝ → ℝ,
      StrictMono f ∧ ∃ a : (EuclideanSpace ℝ (Fin 4)) →ₗ[ℝ] ℝ, a ≠ 0 ∧ ∀ x, v x = f (a x)) →
    (∀ x (s : ℝ), v (x + s • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4))) = v x) →
    ¬ ((∀ x, u x < v x) ∨ (∀ x, v x < u x))

lemma vertical {u : (EuclideanSpace ℝ (Fin 4)) → ℝ} (h : (∀ x, 0 < lineDeriv ℝ u x (EuclideanSpace.single 0 1
    : EuclideanSpace ℝ (Fin 4)))) (x : (EuclideanSpace ℝ (Fin 4))) :
    StrictMono (fun t : ℝ => u (x + t • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)))) := by
  apply strictMono_of_deriv_pos
  intro t
  have eq : (fun s : ℝ => u ((x + t • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4))) + s •
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)))) =
      (fun s : ℝ => u (x + (s + t) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)))) := by
    funext s
    rw [add_comm s t, add_smul, add_assoc]
  have d := h (x + t • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)))
  unfold lineDeriv at d
  rw [eq, deriv_comp_add_const (fun s : ℝ => u (x + s • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin
      4)))), zero_add] at d
  exact d

theorem main : H1 → H2 → H3 → OMA.R_DeGiorgi_DeGiorgi_four_R1.H2 := by
  intro compact classify compare u hu hb he hr
  have sol : (ContDiff ℝ 2 u ∧ (∃ C : ℝ, ∀ x, |u x| ≤ C) ∧ (∀ x, Δ u x + u x - u x ^ 3 = 0)) := ⟨hu,hb,he⟩
  obtain ⟨C,hC⟩ := hb
  let f := fun (x : (EuclideanSpace ℝ (Fin 4))) (t : ℝ) => u (x + t • (EuclideanSpace.single 0 1 :
      EuclideanSpace ℝ (Fin 4)))
  let U := fun x => ⨆ t, f x t
  let V := fun x => ⨅ t, f x t
  have mono (x) : StrictMono (f x) := vertical hr x
  have up (x) : BddAbove (Set.range (f x)) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨t,rfl⟩
    exact (abs_le.mp (hC _)).2
  have dn (x) : BddBelow (Set.range (f x)) := by
    refine ⟨-C, ?_⟩
    rintro _ ⟨t,rfl⟩
    exact (abs_le.mp (hC _)).1
  have tu (x) : Tendsto (f x) atTop (𝓝 (U x)) := tendsto_atTop_ciSup (mono x).monotone (up x)
  have tv (x) : Tendsto (f x) atBot (𝓝 (V x)) := tendsto_atBot_ciInf (mono x).monotone (dn x)
  have shift (x : (EuclideanSpace ℝ (Fin 4))) (s : ℝ) : f (x + s • (EuclideanSpace.single 0 1 : EuclideanSpace
      ℝ (Fin 4))) = fun t => f x (t+s) := by
    funext t
    dsimp [f]
    rw [add_comm t s, add_smul, add_assoc]
  have iu (x : (EuclideanSpace ℝ (Fin 4))) (s : ℝ) : U (x + s • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ
      (Fin 4))) = U x := by
    apply tendsto_nhds_unique (tu _)
    rw [shift]
    exact (tu x).comp (tendsto_atTop_add_const_right atTop s tendsto_id)
  have iv (x : (EuclideanSpace ℝ (Fin 4))) (s : ℝ) : V (x + s • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ
      (Fin 4))) = V x := by
    apply tendsto_nhds_unique (tv _)
    rw [shift]
    exact (tv x).comp (tendsto_atBot_add_const_right atBot s tendsto_id)
  have below (x) : u x < U x := by
    have h := (mono x (show (0:ℝ) < 1 by norm_num)).trans_le (le_ciSup (up x) 1)
    simpa [f,U] using h
  have above (x) : V x < u x := by
    have h := (ciInf_le (dn x) (-1)).trans_lt (mono x (show (-1:ℝ) < 0 by norm_num))
    simpa [f,V] using h
  obtain ⟨su,stu⟩ := compact u U sol hr (fun n => (n : ℝ))
    (fun x => (tu x).comp tendsto_natCast_atTop_atTop)
  obtain ⟨sv,stv⟩ := compact u V sol hr (fun n => -(n : ℝ))
    (fun x => (tv x).comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
  have cu := (classify U su stu iu).imp_right fun h =>
    h.resolve_right fun l => compare u U sol hr su l iu (Or.inl below)
  have cv := (classify V sv stv iv).imp_right fun h =>
    h.resolve_right fun l => compare u V sol hr sv l iv (Or.inr above)
  have gap := (above 0).trans (below 0)
  intro x
  refine ⟨?_,?_⟩
  · have h : U x = 1 := by
      rcases cu with a|a
      · rcases cv with b|b <;> linarith [a 0, b 0]
      exact a x
    have ht := tu x
    rw [h] at ht
    exact ht
  · have h : V x = -1 := by
      rcases cv with b|b
      · exact b x
      rcases cu with a|a <;> linarith [a 0, b 0]
    have ht := tv x
    rw [h] at ht
    exact ht

end OMA.R_DeGiorgi_DeGiorgi_four_R1_H2_R1
