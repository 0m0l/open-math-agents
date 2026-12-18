import OMAReductions.R_wp_hilbert_arnold_problem_R1_H1_R1

namespace OMA.R_wp_hilbert_arnold_problem_R1_H1_R1_H2_R1

open Set TopologicalSpace
open OMA.S_wp_hilbert_arnold_problem
open scoped RealInnerProductSpace ContDiff

/-- On an oriented transverse great-circle arc, two periodic orbits agree exactly when
their section coordinates agree. This includes the single-crossing property on the sphere. -/
def H1 : Prop :=
  ∀ (n : ℕ) (U : Set (Parameters n)), IsOpen U → ∀ (F : Family n U) (b : Parameters n),
    b ∈ U → ∀ q v e : Point, ‖q‖ = 1 → ‖v‖ = 1 → ‖e‖ = 1 →
    ⟪q,v⟫ = 0 → ⟪q,e⟫ = 0 → ⟪v,e⟫ = 0 → ∀ r : ℝ, 0 < r → r ≤ 1/4 →
    let sec := fun t : ℝ => Real.cos t • q + Real.sin t • e
    (∀ t ∈ Icc (-2*r) (2*r), 0 < ⟪v,F.field (b,sec t)⟫) →
    ∀ C D : Set Point, IsPeriodicOrbit (fun x => F.field (b,x)) C →
      IsPeriodicOrbit (fun x => F.field (b,x)) D →
      ∀ t ∈ Icc (-r) r, ∀ w ∈ Icc (-r) r, sec t ∈ C → sec w ∈ D → (C = D ↔ t = w)

/-- For a generic family, a finite-order return displacement carries a point of each
nearby cycle to a point of the same cycle on a common transverse arc. -/
def H2 : Prop :=
  ∀ (n : ℕ) (U : Set (Parameters n)), IsOpen U →
    letI := smoothTopology n U
    ∃ O : ℕ → Set (Family n U), (∀ i, IsOpen (O i) ∧ Dense (O i)) ∧
    ∀ F : Family n U, (∀ i, F ∈ O i) → ∀ a ∈ U, ∀ K : NonemptyCompacts Point,
      IsPeriodicOrbit (fun x => F.field (a,x)) (K : Set Point) →
      ∃ (V : Set (Parameters n × NonemptyCompacts Point)) (m : ℕ) (l h : ℝ),
        IsOpen V ∧ (a,K) ∈ V ∧ l < h ∧ m ≤ n+1 ∧ ∀ b : Parameters n,
        ∃ (q v e : Point) (r : ℝ) (g : ℝ → ℝ),
          let sec := fun t : ℝ => Real.cos t • q + Real.sin t • e
          ‖q‖ = 1 ∧ ‖v‖ = 1 ∧ ‖e‖ = 1 ∧ ⟪q,v⟫ = 0 ∧ ⟪q,e⟫ = 0 ∧ ⟪v,e⟫ = 0 ∧
          0 < r ∧ r ≤ 1/4 ∧ ContDiffOn ℝ m g (Ioo l h) ∧
          (∀ t ∈ Ioo l h, iteratedDeriv m g t ≠ 0) ∧
          ∀ D : NonemptyCompacts Point, (b,D) ∈ V →
            IsPeriodicOrbit (fun x => F.field (b,x)) (D : Set Point) →
            (∀ t ∈ Icc (-2*r) (2*r), 0 < ⟪v,F.field (b,sec t)⟫) ∧
            ∃ t ∈ Ioo l h, t ∈ Icc (-r) r ∧ t+g t ∈ Icc (-r) r ∧
              sec t ∈ (D : Set Point) ∧ sec (t+g t) ∈ (D : Set Point)

theorem main : H1 → H2 → OMA.R_wp_hilbert_arnold_problem_R1_H1_R1.H2 := by
  classical
  intro single charts n U B hU _ hBU
  letI := smoothTopology n U
  obtain ⟨O,hO,hcharts⟩ := charts n U hU
  refine ⟨O,hO,?_⟩
  intro F hF a ha K _ _ hK
  obtain ⟨V,m,l,h,hV,haK,hlh,_,H⟩ := hcharts F hF a (hBU ha) K hK
  refine ⟨V,m,l,h,hV,haK,hlh,?_⟩
  intro b hb
  obtain ⟨q,v,e,r,g,hq,hv,he,hqv,hqe,hve,hr,hr4,hg,hd,ret⟩ := H b
  let sec := fun t : ℝ => Real.cos t • q + Real.sin t • e
  let cycles := {C : Set Point | IsLimitCycle (fun x => F.field (b,x)) C ∧
    ∃ D : NonemptyCompacts Point, (D : Set Point) = C ∧ (b,D) ∈ V}
  have meet {C : Set Point} (hC : C ∈ cycles) :
      (∀ t ∈ Icc (-2*r) (2*r), 0 < ⟪v,F.field (b,sec t)⟫) ∧
      ∃ t ∈ Ioo l h, t ∈ Icc (-r) r ∧ t+g t ∈ Icc (-r) r ∧ sec t ∈ C ∧ sec (t+g t) ∈ C := by
    obtain ⟨hc,D,rfl,hD⟩ := hC
    exact ret D hD hc.1
  let hit := fun C => if hc : C ∈ cycles then ((meet hc).2).choose else 0
  have spec {C : Set Point} (hc : C ∈ cycles) : hit C ∈ Ioo l h ∧ hit C ∈ Icc (-r) r ∧
      hit C+g (hit C) ∈ Icc (-r) r ∧ sec (hit C) ∈ C ∧ sec (hit C+g (hit C)) ∈ C := by
    simpa only [hit,dif_pos hc] using ((meet hc).2).choose_spec
  refine ⟨g,hit,hg,hd,?_,?_⟩
  · intro C hC
    obtain ⟨ht,htr,hgr,hc,hc'⟩ := spec hC
    have Hs := single n U hU F b (hBU hb) q v e hq hv he hqv hqe hve r hr hr4 (meet hC).1
      C C hC.1.1 hC.1.1 _ htr _ hgr hc hc'
    exact ⟨ht,by linarith [Hs.mp rfl]⟩
  · intro C hC D hD heq
    obtain ⟨_,htr,_,hc,_⟩ := spec hC
    obtain ⟨_,hwr,_,hd',_⟩ := spec hD
    exact (single n U hU F b (hBU hb) q v e hq hv he hqv hqe hve r hr hr4 (meet hC).1
      C D hC.1.1 hD.1.1 _ htr _ hwr hc hd').mpr heq

end OMA.R_wp_hilbert_arnold_problem_R1_H1_R1_H2_R1
