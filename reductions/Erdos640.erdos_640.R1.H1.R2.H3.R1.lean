import OMAReductions.R_Erdos640_erdos_640_R1_H1_R2

namespace OMA.R_Erdos640_erdos_640_R1_H1_R2_H3_R1

open SimpleGraph

/-- Prepending a universal neighbor forces one additional color. -/
lemma liftRich {V : Type} (G : SimpleGraph V) (a : V) (k : ℕ)
    (h : ∃ u v, ∃ p : (G.induce (G.neighborSet a)).Walk u v, p.IsPath ∧
      (k : ℕ∞) ≤ ((G.induce (G.neighborSet a)).induce {x | x ∈ p.support}).chromaticNumber) : ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧
      ((k+1 : ℕ) : ℕ∞) ≤ (G.induce {x | x ∈ p.support}).chromaticNumber := by
  obtain ⟨u,v,p,hp,hk⟩ := h
  let f : G.induce (G.neighborSet a) →g G := ⟨Subtype.val, fun e => e⟩
  let q : G.Walk a v.val := Walk.cons u.property (p.map f)
  refine ⟨a,v.val,q,?_,?_⟩
  · rw [Walk.isPath_def, show q.support = a :: p.support.map f by
      exact congrArg (List.cons a) (Walk.support_map _ _), List.nodup_cons]
    refine ⟨?_, ((Walk.isPath_def p).mp hp).map (show Function.Injective f from Subtype.val_injective)⟩
    intro ha
    obtain ⟨x,_,hx⟩ := List.mem_map.mp ha
    exact (show G.Adj a x.val from x.property).ne hx.symm
  · by_contra! hlt
    have hc : (G.induce {x | x ∈ q.support}).Colorable k :=
      chromaticNumber_le_iff_colorable.mp (Order.le_of_lt_add_one (by simpa using hlt))
    obtain ⟨c⟩ := hc
    let A : {x | x ∈ q.support} := ⟨a, by simp [q]⟩
    let i : {x | x ∈ p.support} → {x | x ∈ q.support} :=
      fun x => ⟨x.val.val, by
        change x.val.val ∈ q.support
        rw [show q.support = a :: p.support.map f by exact congrArg (List.cons a) (Walk.support_map _ _)]
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x.val,x.property,rfl⟩)⟩
    let d : ((G.induce (G.neighborSet a)).induce {x | x ∈ p.support}).Coloring (Fin k) :=
      Coloring.mk (fun x => c (i x)) (by
        intro x y e
        exact c.valid (show (G.induce {x | x ∈ q.support}).Adj (i x) (i y) from e))
    obtain ⟨x,hx⟩ := le_chromaticNumber_iff_forall_surjective.mp hk d (c A)
    exact c.valid (show (G.induce {x | x ∈ q.support}).Adj A (i x) from x.val.property) hx.symm

/-- The odd cycle case, by cutting one edge of an odd cycle. -/
def H1 : Prop :=
  ∀ (V : Type) (_ : Finite V) (G : SimpleGraph V), ¬ G.Colorable 2 → ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧
      (3 : ℕ∞) ≤ (G.induce {x | x ∈ p.support}).chromaticNumber

/-- The four-color threshold for graphs with bipartite neighborhoods. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ (V : Type) (_ : Finite V) (G : SimpleGraph V),
    (∀ a, (G.induce (G.neighborSet a)).Colorable 2) →
    (M : ℕ∞) ≤ G.chromaticNumber → ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧
      (4 : ℕ∞) ≤ (G.induce {x | x ∈ p.support}).chromaticNumber

/-- The five-color threshold under a fixed local coloring bound. -/
def H3 : Prop :=
  ∀ b : ℕ, ∃ N : ℕ, ∀ (V : Type) (_ : Finite V) (G : SimpleGraph V),
    (∀ a, (G.induce (G.neighborSet a)).Colorable b) →
    (N : ℕ∞) ≤ G.chromaticNumber → ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧
      (5 : ℕ∞) ≤ (G.induce {x | x ∈ p.support}).chromaticNumber

theorem main : H1 → H2 → H3 → OMA.R_Erdos640_erdos_640_R1_H1_R2.H3 := by
  intro h1 h2 h3 k hk
  subst k
  obtain ⟨M,hM⟩ := h2
  obtain ⟨N,hN⟩ := h3 M
  refine ⟨N, ?_⟩
  intro V inst G hG
  by_cases h : ∀ a, (G.induce (G.neighborSet a)).Colorable M
  · exact hN V inst G h hG
  push Not at h
  obtain ⟨a,ha⟩ := h
  apply liftRich G a 4
  let F := G.induce (G.neighborSet a)
  by_cases h : ∀ x, (F.induce (F.neighborSet x)).Colorable 2
  · exact hM _ inferInstance F h (le_of_not_ge (fun e => ha (chromaticNumber_le_iff_colorable.mp e)))
  push Not at h
  obtain ⟨x,hx⟩ := h
  exact liftRich F x 3 (h1 _ inferInstance _ hx)

end OMA.R_Erdos640_erdos_640_R1_H1_R2_H3_R1
