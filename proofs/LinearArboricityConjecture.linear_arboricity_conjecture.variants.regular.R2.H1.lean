import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R2

/-
# Doubling a Regular Graph (`LinearArboricityConjecture.variants.regular.R2.H1`)

Given a `d`-regular graph `G` on a finite type `V`, its Cartesian product `G □ K_2` on `V × Bool`
is `(d + 1)`-regular and contains `G` as the induced subgraph on `V × {false}`.
-/

namespace OMA.LinearArboricityRegularR2H1

open SimpleGraph

private def doubleGraph {V : Type} (G : SimpleGraph V) : SimpleGraph (V × Bool) where
  Adj p q := (p.2 = q.2 ∧ G.Adj p.1 q.1) ∨ (p.1 = q.1 ∧ p.2 ≠ q.2)
  symm := ⟨fun p q h => by
    rcases h with ⟨hb, hadj⟩ | ⟨hv, hne⟩
    · exact Or.inl ⟨hb.symm, hadj.symm⟩
    · exact Or.inr ⟨hv.symm, hne.symm⟩⟩
  loopless := ⟨fun p h => by
    rcases h with ⟨_, hadj⟩ | ⟨_, hne⟩
    · exact G.ne_of_adj hadj rfl
    · exact hne rfl⟩

end OMA.LinearArboricityRegularR2H1

theorem OMA.solution :
    OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R2.H1 := by
  intro V _ G d hreg
  let G' := OMA.LinearArboricityRegularR2H1.doubleGraph G
  refine ⟨G', ?_, ?_⟩
  · rintro ⟨v, b⟩
    have hset : G'.neighborSet (v, b) =
        insert (v, !b) ((fun u : V => (u, b)) '' G.neighborSet v) := by
      ext ⟨u, b'⟩
      simp only [SimpleGraph.mem_neighborSet, G', OMA.LinearArboricityRegularR2H1.doubleGraph,
        Set.mem_insert_iff, Set.mem_image, Prod.mk.injEq]
      constructor
      · rintro (⟨hb, hadj⟩ | ⟨hv, hne⟩)
        · exact Or.inr ⟨u, hadj, rfl, hb⟩
        · left
          refine ⟨hv.symm, ?_⟩
          cases b <;> cases b' <;> simp_all
      · rintro (⟨rfl, rfl⟩ | ⟨w, hw, rfl, rfl⟩)
        · exact Or.inr ⟨rfl, by cases b <;> decide⟩
        · exact Or.inl ⟨rfl, hw⟩
    have hnotmem : (v, !b) ∉ (fun u : V => (u, b)) '' G.neighborSet v := by
      rintro ⟨u, _, h⟩
      have hb : b = !b := (Prod.mk.inj h).2
      cases b <;> simp at hb
    have hinj : Function.Injective (fun u : V => (u, b)) :=
      fun x y h => (Prod.mk.inj h).1
    rw [hset, Set.ncard_insert_of_notMem hnotmem (Set.toFinite _),
      Set.ncard_image_of_injective _ hinj, hreg v]
  · intro u v
    simp [G', OMA.LinearArboricityRegularR2H1.doubleGraph]
