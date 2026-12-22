import OMAStatements.S_arxiv_1804_10336
/-!
# Cubic graphs with twelve crossings
The adjacency list is from Figure 5 of Clancy, Haythorpe, Newcombe and
Pegg, arXiv:1804.10336v2. H1 fixes their labeled 30-vertex witness and its
upper bound; H2 asks for its lower bound against all plane drawings.
H3 gives an upper bound at small orders and a concrete two-page criterion.
The latter uses arbitrary integer positions on a spine, with unequal edge
intervals. Strictly alternating endpoints on a common page are the only
possible crossings for parabolic arcs.
H4 is restricted to even orders from 12 to 28 with no such certificate.
The voltage layouts in Deldor14 desk note 1109634 motivate the criterion.
-/
namespace OMA.R_arxiv_1804_10336_R1
open OMA.S_arxiv_1804_10336
open scoped Classical

def H1 : Prop :=
  let edges (i : Fin 45) : Fin 30 × Fin 30 :=
    (#[(0,9), (0,25), (0,27), (1,2), (1,5), (1,6), (2,25), (2,28), (3,4), (3,23), (3,29), (4,5), (4,8), (5,18), (6,7), (6,10), (7,13), (7,19), (8,9), (8,12), (9,13), (10,11), (10,26), (11,12), (11,14), (12,16), (13,15), (14,17), (14,24), (15,17), (15,22), (16,20), (16,22), (17,18), (18,21), (19,20), (19,23), (20,21), (21,27), (22,28), (23,24), (24,25), (26,27), (26,29), (28,29)] : Array (Fin 30 × Fin 30))[i.val]!
  ∃ G : SimpleGraph (Fin 30), (∀ u v, G.Adj u v ↔ u ≠ v ∧ ∃ i, edges i = (min u v,max u v)) ∧
    G.Connected ∧ G.IsRegularOfDegree 3 ∧ drawsWithAtMost G 12

def H2 : Prop :=
  let edges (i : Fin 45) : Fin 30 × Fin 30 :=
    (#[(0,9), (0,25), (0,27), (1,2), (1,5), (1,6), (2,25), (2,28), (3,4), (3,23), (3,29), (4,5), (4,8), (5,18), (6,7), (6,10), (7,13), (7,19), (8,9), (8,12), (9,13), (10,11), (10,26), (11,12), (11,14), (12,16), (13,15), (14,17), (14,24), (15,17), (15,22), (16,20), (16,22), (17,18), (18,21), (19,20), (19,23), (20,21), (21,27), (22,28), (23,24), (24,25), (26,27), (26,29), (28,29)] : Array (Fin 30 × Fin 30))[i.val]!
  ∀ G : SimpleGraph (Fin 30), (∀ u v, G.Adj u v ↔ u ≠ v ∧ ∃ i, edges i = (min u v,max u v)) → ¬ drawsWithAtMost G 11

def H3 : Prop :=
  let book (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
    ∃ (m : ℕ) (ord : Fin n ↪ ℤ) (ix : DrawingEdge G ↪ Fin m)
      (b : Fin m → ℤ × ℤ) (page : Fin m → Bool) (C : Finset (Fin m × Fin m)),
      (∀ e, b (ix e) = (min (ord e.val.1) (ord e.val.2),max (ord e.val.1) (ord e.val.2))) ∧
      (∀ i j, i < j → b i ≠ b j) ∧ C.card ≤ 11 ∧
      (∀ i j, i < j → page i = page j →
        (((b i).1 < (b j).1 ∧ (b j).1 < (b i).2 ∧ (b i).2 < (b j).2) ∨
         ((b j).1 < (b i).1 ∧ (b i).1 < (b j).2 ∧ (b j).2 < (b i).2)) → (i,j) ∈ C)
  ∀ n (G : SimpleGraph (Fin n)), G.IsRegularOfDegree 3 →
    (n ≤ 10 ∨ book n G) → drawsWithAtMost G 11

def H4 : Prop :=
  let book (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
    ∃ (m : ℕ) (ord : Fin n ↪ ℤ) (ix : DrawingEdge G ↪ Fin m)
      (b : Fin m → ℤ × ℤ) (page : Fin m → Bool) (C : Finset (Fin m × Fin m)),
      (∀ e, b (ix e) = (min (ord e.val.1) (ord e.val.2),max (ord e.val.1) (ord e.val.2))) ∧
      (∀ i j, i < j → b i ≠ b j) ∧ C.card ≤ 11 ∧
      (∀ i j, i < j → page i = page j →
        (((b i).1 < (b j).1 ∧ (b j).1 < (b i).2 ∧ (b i).2 < (b j).2) ∨
         ((b j).1 < (b i).1 ∧ (b i).1 < (b j).2 ∧ (b j).2 < (b i).2)) → (i,j) ∈ C)
  ∀ n, Even n → 12 ≤ n → n ≤ 28 → ∀ G : SimpleGraph (Fin n), G.Connected →
    G.IsRegularOfDegree 3 → (¬ book n G) → drawsWithAtMost G 12 → drawsWithAtMost G 11

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_1804_10336.main := by
  intro witness low draw residual
  obtain ⟨W,edges,conn,reg,ub⟩ := witness
  refine ⟨⟨W,conn,reg,ub,low W edges⟩,?_⟩
  rintro n ⟨G,connected,regular,upper,lower⟩
  classical
  by_contra! lt
  have ds := G.sum_degrees_eq_twice_card_edges
  simp only [regular.degree_eq, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at ds
  have even : Even n := ⟨n/2, by omega⟩
  have small : ¬ n ≤ 10 := fun h => lower (draw n G regular (Or.inl h))
  exact lower (residual n even (by omega) (by omega) G connected regular
    (fun h => lower (draw n G regular (Or.inr h))) upper)
end OMA.R_arxiv_1804_10336_R1
