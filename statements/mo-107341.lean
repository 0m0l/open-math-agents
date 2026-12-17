import Mathlib

/-! Minimum weight bipartite graph clique covering.
Source: https://mathoverflow.net/questions/107341 -/
namespace OMA.S_mo_107341

abbrev Biclique (L R : Type*) := Finset L × Finset R

def IsBiclique {L R : Type*} (adj : L → R → Prop) (K : Biclique L R) : Prop :=
  ∀ u ∈ K.1, ∀ v ∈ K.2, adj u v

def Covers {L R : Type*} (adj : L → R → Prop) (F : Finset (Biclique L R)) : Prop :=
  (∀ u : L, ∃ K ∈ F, u ∈ K.1) ∧
  (∀ v : R, ∃ K ∈ F, v ∈ K.2) ∧
  (∀ u v, adj u v → ∃ K ∈ F, u ∈ K.1 ∧ v ∈ K.2) ∧
  (∀ K ∈ F, IsBiclique adj K)

instance {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (adj : L → R → Prop) [DecidableRel adj] (F : Finset (Biclique L R)) : Decidable (Covers adj F) := by
  unfold Covers IsBiclique
  infer_instance

def Weight {L R A : Type*} [AddCommMonoid A] (cL : L → A) (cR : R → A)
    (F : Finset (Biclique L R)) : A :=
  ∑ K ∈ F, ((∑ u ∈ K.1, cL u) + ∑ v ∈ K.2, cR v)

def Solve {L R A : Type*} [LinearOrder L] [LinearOrder R] [Fintype L] [Fintype R]
    [AddCommMonoid A] [LinearOrder A] (adj : L → R → Prop) [DecidableRel adj]
    (cL : L → A) (cR : R → A) : Option (Finset (Biclique L R)) :=
  let ls := ((Finset.univ : Finset L).sort (· ≤ ·)).sublists.map List.toFinset
  let rs := ((Finset.univ : Finset R).sort (· ≤ ·)).sublists.map List.toFinset
  let ks := ls.flatMap fun l => rs.map fun r => (l,r)
  let fs := ks.sublists.map List.toFinset
  List.argmin (Weight cL cR) (fs.filter fun F => decide (Covers adj F))

theorem main :
    ∀ {L R A : Type*} [LinearOrder L] [LinearOrder R] [Fintype L] [Fintype R]
      [AddCommMonoid A] [LinearOrder A] (adj : L → R → Prop) [DecidableRel adj]
      (cL : L → A) (cR : R → A),
    (Solve adj cL cR = none ↔ ¬ ∃ F, Covers adj F) ∧
    (∀ F, Solve adj cL cR = some F → Covers adj F ∧
        ∀ G, Covers adj G → Weight cL cR F ≤ Weight cL cR G) := by sorry

end OMA.S_mo_107341
