import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3
import Mathlib.Tactic

open Finset SimpleGraph

namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H2_R1
private theorem uniform
    (impossible : ∀ (G : SimpleGraph (Fin 21)) (P : Fin 21 → Finset (Fin 7)),
      G.CliqueFree 3 → (∀ i, (P i).card = 2) →
      (∀ i j, G.Adj i j → Disjoint (P i) (P j)) →
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card) → False)
    (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7))
    (B : Finset (Fin 20)) (D : Finset (Fin 7))
    (dsize : D.card = 2) (tri : F.CliqueFree 3) (bfree : Fᶜ.IsClique B)
    (apart : ∀ i j, F.Adj i j → Disjoint (A i) (A j))
    (bd : ∀ i ∈ B, Disjoint (A i) D) (asize : ∀ i, (A i).card = 2) :
    ∃ J : Finset (Fin 20), Fᶜ.IsClique J ∧
      ((J.biUnion A).card < J.card ∨ (Disjoint J B ∧ ((J.biUnion A) ∪ D).card < J.card + 1)) := by
  classical
  let G : SimpleGraph (Fin 21) :=
    { Adj := Fin.cases (Fin.cases False (· ∈ B)) (fun u => Fin.cases (u ∈ B) (F.Adj u))
      symm := ⟨by
        intro i j h
        refine Fin.cases ?_ (fun i => ?_) i j h
        · exact Fin.cases (fun h => h) (fun _ h => h)
        · exact Fin.cases (fun h => h) (fun _ h => h.symm)⟩
      loopless := ⟨by
        intro i
        cases i using Fin.cases with
        | zero => exact fun h => h
        | succ i => exact F.loopless.irrefl i⟩ }
  let P : Fin 21 → Finset (Fin 7) := Fin.cases D A
  have gt : G.CliqueFree 3 := by
    intro C hc
    obtain ⟨x, y, z, xy, xz, yz, _⟩ := SimpleGraph.is3Clique_iff.mp hc
    have fCycle (x y z : Fin 20) (xy : F.Adj x y) (yz : F.Adj y z) (zx : F.Adj z x) :
        False := tri _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨xy, zx.symm, yz⟩)
    refine Fin.cases (motive := fun x => ∀ y z, G.Adj x y → G.Adj y z → G.Adj z x → False)
      ?_ (fun x => ?_) x y z xy yz xz.symm
    · refine Fin.cases ?_ (fun y => ?_)
      · intro z h _ _
        exact h
      · intro z
        refine Fin.cases (fun _ _ h => h) (fun z hy e hz => ?_) z
        exact (bfree hy hz (show F.Adj y z from e).ne).2 e
    · refine Fin.cases ?_ (fun y => ?_)
      · intro z
        refine Fin.cases (fun _ h _ => h) (fun z hx hz e => ?_) z
        exact (bfree hz hx (show F.Adj z x from e).ne).2 e
      · intro z
        refine Fin.cases (fun e hy hx => ?_) (fun z => fCycle x y z) z
        exact (bfree hx hy (show F.Adj x y from e).ne).2 e
  have sizes : ∀ i, (P i).card = 2 := Fin.cases dsize asize
  have disjoint : ∀ i j, G.Adj i j → Disjoint (P i) (P j) :=
    Fin.cases (Fin.cases False.elim (fun j e => (bd j e).symm))
      (fun i => Fin.cases (bd i) (apart i))
  by_contra noJ
  apply impossible G P gt sizes disjoint
  intro I iFree
  let J := univ.filter (fun j : Fin 20 => j.succ ∈ I)
  have memJ (j : Fin 20) : j ∈ J ↔ j.succ ∈ I := by simp [J]
  have jFree : Fᶜ.IsClique J := by
    intro x hx y hy ne
    exact ⟨ne, (iFree ((memJ x).mp hx) ((memJ y).mp hy) (fun e => ne (Fin.succ_inj.mp e))).2⟩
  let s : Fin 20 ↪ Fin 21 := ⟨Fin.succ, fun _ _ eq => Fin.succ_inj.mp eq⟩
  have memMap (j : Fin 20) : j.succ ∈ J.map s ↔ j.succ ∈ I := by
    change s j ∈ J.map s ↔ _
    rw [mem_map']
    exact memJ j
  have zeroNotMem : (0 : Fin 21) ∉ J.map s := by
    intro h
    obtain ⟨j, _, eq⟩ := mem_map.mp h
    exact Fin.succ_ne_zero j eq
  have merged : (J.map s).biUnion P = J.biUnion A := by
    ext a
    simp only [mem_biUnion, mem_map]
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, ha⟩
      exact ⟨j, hj, ha⟩
    · rintro ⟨j, hj, ha⟩
      exact ⟨s j, ⟨j, hj, rfl⟩, ha⟩
  by_cases hzero : (0 : Fin 21) ∈ I
  · have eq : I = insert 0 (J.map s) := by
      ext i
      refine Fin.cases (by simp [hzero]) (fun j => ?_) i
      simpa only [mem_insert, Fin.succ_ne_zero, false_or] using (memMap j).symm
    have dj : Disjoint J B := by
      apply Finset.disjoint_left.mpr
      intro j hj b
      exact (iFree hzero ((memJ j).mp hj) (Ne.symm (Fin.succ_ne_zero j))).2 b
    rw [eq, card_insert_of_notMem zeroNotMem, card_map, biUnion_insert, merged, union_comm]
    exact Nat.le_of_not_gt (fun lt => noJ ⟨J, jFree, Or.inr ⟨dj, lt⟩⟩)
  · have eq : I = J.map s := by
      ext i
      exact Fin.cases (iff_of_false hzero zeroNotMem) (fun j => (memMap j).symm) i
    rw [eq, card_map, merged]
    exact Nat.le_of_not_gt (fun lt => noJ ⟨J, jFree, Or.inl lt⟩)


/-- Every support has exactly two labels. -/
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 21)) (P : Fin 21 → Finset (Fin 7)),
    G.CliqueFree 3 → (∀ i, (P i).card = 2) →
    (∀ i j, G.Adj i j → Disjoint (P i) (P j)) →
    (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card) → False

def H2 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7))
    (B : Finset (Fin 20)) (D : Finset (Fin 7)),
    D.card = 2 → F.CliqueFree 3 → Fᶜ.IsClique B →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ i ∈ B, Disjoint (A i) D) → (∀ i, 2 ≤ (A i).card) →
    D.card + (∑ i, (A i).card) ≤ 49 →
    D.card + (∑ i, (A i).card) = 43 →
    ∃ J : Finset (Fin 20), Fᶜ.IsClique J ∧
      ((J.biUnion A).card < J.card ∨ (Disjoint J B ∧ ((J.biUnion A) ∪ D).card < J.card + 1))

def H3 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7))
    (B : Finset (Fin 20)) (D : Finset (Fin 7)),
    D.card = 2 → F.CliqueFree 3 → Fᶜ.IsClique B →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ i ∈ B, Disjoint (A i) D) → (∀ i, 2 ≤ (A i).card) →
    D.card + (∑ i, (A i).card) ≤ 49 →
    44 ≤ D.card + (∑ i, (A i).card) →
    ∃ J : Finset (Fin 20), Fᶜ.IsClique J ∧
      ((J.biUnion A).card < J.card ∨ (Disjoint J B ∧ ((J.biUnion A) ∪ D).card < J.card + 1))

theorem main : H1 → H2 → H3 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R3.H2 := by
  intro zeroExtra oneExtra twoExtra F A B D dsize tri bfree apart bd amin total
  have lo : 42 ≤ D.card + (∑ i, (A i).card) := by
    have c : (∑ _i : Fin 20, 2) ≤ ∑ i, (A i).card := sum_le_sum (fun i _ => amin i)
    simp at c
    omega
  rcases (show D.card + (∑ i, (A i).card) = 42 ∨
    D.card + (∑ i, (A i).card) = 43 ∨ 44 ≤ D.card + (∑ i, (A i).card) by omega) with h | h | h
  · have asize (i : Fin 20) : (A i).card = 2 := by
      have sum := Fin.sum_univ_succAbove (fun j => (A j).card) i
      have lb : (∑ _j : Fin 19, 2) ≤ ∑ j : Fin 19, (A (i.succAbove j)).card :=
        sum_le_sum (fun j _ => amin (i.succAbove j))
      simp at lb
      rw [sum] at h
      have m := amin i
      omega
    exact uniform zeroExtra F A B D dsize tri bfree apart bd asize
  · exact oneExtra F A B D dsize tri bfree apart bd amin total h
  · exact twoExtra F A B D dsize tri bfree apart bd amin total h

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H2_R1
