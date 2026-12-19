import OMAStatements.S_oeis_a063524
import Mathlib

/-!
Credit: @Squee451. Fold the circuit across its diagonal. Every diagonal
vertex has at most one neighbor after folding, while all other vertices
have at most two. The connected folded graph can therefore contain at
most two diagonal vertices.
-/

open OMA.S_oeis_a063524 SimpleGraph

namespace A063524

variable {n : ℕ} {G : SimpleGraph (Node n)}

abbrev Upper (n : ℕ) := {u : Node n // u.1 ≤ u.2}

def fold (u : Node n) : Upper n :=
  if h : u.1 ≤ u.2 then ⟨u, h⟩ else ⟨diag u, le_of_not_ge h⟩

lemma cross {u v : Node n} (h : (lattice n).Adj u v)
    (hu : u.1 ≤ u.2) (hv : ¬ v.1 ≤ v.2) : diag u = u := by
  ext <;> simp only [diag, lattice, Fin.ext_iff, Fin.le_def] at * <;> omega

lemma connected (c : IsHamiltonianCircuit G) (t : IsD4Invariant G) :
    (G.induce {u | u.1 ≤ u.2}).Connected := by
  apply c.2.1.map (f := ⟨fold, ?_⟩)
  · rintro ⟨u, h⟩
    exact ⟨u, show fold u = _ by simp [fold, show u.1 ≤ u.2 from h]⟩
  · intro u v h
    change G.Adj (fold u).val (fold v).val
    have ht := (t u v).2.mpr h
    by_cases a : u.1 ≤ u.2 <;> by_cases b : v.1 ≤ v.2 <;> simp [fold, a, b]
    · exact h
    · rwa [cross (c.1 h) a b] at ht
    · rwa [cross (c.1 h.symm) b a] at ht
    · exact ht

lemma unique_neighbor (c : IsHamiltonianCircuit G) (t : IsD4Invariant G)
    {u a b : Upper n} (hu : u.val.1 = u.val.2)
    (ha : G.Adj u.val a.val) (hb : G.Adj u.val b.val) : a = b := by
  have hd : diag u.val = u.val := by ext <;> simp [diag, hu]
  have hm := (t _ _).2.mpr ha
  rw [hd] at hm
  have hn : a.val.1 ≠ a.val.2 := by
    have h := c.1 ha
    simp only [lattice, Fin.ext_iff] at *
    omega
  obtain ⟨x, y, _, hxy⟩ := Set.ncard_eq_two.mp (c.2.2 u.val)
  have mem {w} (hw : G.Adj u.val w) : w = x ∨ w = y := Set.ext_iff.mp hxy w |>.mp hw
  have hac := mem ha
  have hmc := mem hm
  have hbc := mem hb
  have hne : a.val ≠ diag a.val := fun h => hn (congrArg Prod.fst h)
  have hab : a.val = b.val ∨ diag a.val = b.val := by grind
  rcases hab with h | h
  · exact Subtype.ext h
  · have := a.property
    have := b.property
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simp only [diag, Fin.ext_iff, Fin.le_def] at *
    omega

lemma bound (c : IsHamiltonianCircuit G) (t : IsD4Invariant G) : n ≤ 1 := by
  classical
  let F : SimpleGraph (Upper n) := G.induce {u : Node n | u.1 ≤ u.2}
  have deg (u : Upper n) : F.degree u ≤ 2 := by
    have hg : G.degree u.val = 2 := by
      simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using c.2.2 u.val
    exact (Copy.induce G {u | u.1 ≤ u.2} |>.degree_le u).trans hg.le
  have diagDeg (u : Upper n) (hu : u.val.1 = u.val.2) : F.degree u ≤ 1 := by
    rw [← card_neighborSet_eq_degree]
    exact Fintype.card_le_one_iff_subsingleton.mpr
      ⟨fun a b => Subtype.ext (unique_neighbor c t hu a.property b.property)⟩
  let e : {u : Upper n // u.val.1 = u.val.2} ≃ Fin (2 * n) :=
    ⟨fun u => u.val.val.1, fun i => ⟨⟨(i,i), le_rfl⟩, rfl⟩,
      fun u => Subtype.ext (Subtype.ext (Prod.ext rfl u.property)), fun _ => rfl⟩
  have hc : (∑ u : Upper n, if u.val.1 = u.val.2 then 1 else 0) = 2*n := by
    simpa [Fintype.card_subtype, Finset.sum_boole] using Fintype.card_congr e
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (f := fun u : Upper n => F.degree u + if u.val.1 = u.val.2 then 1 else 0)
    (g := fun _ => 2) (fun u _ => by split <;> grind)
  rw [Finset.sum_add_distrib, hc, F.sum_degrees_eq_twice_card_edges] at hs
  have he := (connected c t).card_vert_le_card_edgeSet_add_one
  change Nat.card (Upper n) ≤ Nat.card F.edgeSet + 1 at he
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← F.edgeFinset_card] at he
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hs
  omega

lemma degree_one (v : Node 1) : ((lattice 1).neighborSet v).ncard = 2 := by
  apply Set.ncard_eq_two.mpr
  refine ⟨(v.1, v.2.rev), (v.1.rev, v.2), ?_, ?_⟩
  · rcases v with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> decide
  · ext ⟨k, l⟩
    rcases v with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [lattice, neighborSet, Fin.rev]

lemma conn_one : (lattice 1).Connected := by
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨(0,0), ?_⟩
  rintro ⟨i,j⟩
  apply Reachable.trans (v := ((0,j) : Node 1))
  · fin_cases j <;> first | exact .refl _ | exact Adj.reachable (by simp [lattice])
  · fin_cases i <;> first | exact .refl _ | exact Adj.reachable (by simp [lattice])

end A063524

open A063524

theorem OMA.solution : type_of% @OMA.S_oeis_a063524.main := by
  classical
  intro n hn
  split_ifs with h
  · subst n
    apply Set.ncard_eq_one.mpr
    refine ⟨lattice 1, Set.ext fun G => ?_⟩
    change (IsHamiltonianCircuit G ∧ IsD4Invariant G) ↔ G = lattice 1
    constructor
    · rintro ⟨c, t⟩
      ext u v
      exact Set.ext_iff.mp (Set.eq_of_subset_of_ncard_le (fun _ h => c.1 h)
        (by rw [degree_one, c.2.2]) : G.neighborSet u = (lattice 1).neighborSet u) v
    · rintro rfl
      refine ⟨⟨le_rfl, conn_one, degree_one⟩, ?_⟩
      rintro ⟨i,j⟩ ⟨k,l⟩
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [lattice, rot, diag, Fin.rev]
  · rw [Set.ncard_eq_zero]
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro G ⟨c, t⟩
    have := bound c t
    omega
