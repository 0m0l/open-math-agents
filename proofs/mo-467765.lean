import OMAStatements.S_mo_467765
import Mathlib

namespace OMA.Aux467765

abbrev Z : Type := Set (Set ℕ)

inductive Pt : Type
  | z : Z → Pt
  | w : Z → Z → ℕ → Pt
  | a : Z → Z → ℕ → Bool → ℕ → Pt

open Pt

def inU (k : ℕ) (x : Z) : Pt → Prop
  | z x' => x' = x
  | w _ _ _ => False
  | a x' y' j b _ => cond b x' y' = x ∧ k ≤ j

def U (k : ℕ) (x : Z) : Set Pt := {p | inU k x p}

def inV (i : ℕ) (x y : Z) (j : ℕ) : Pt → Prop
  | z _ => False
  | w x' y' j' => x' = x ∧ y' = y ∧ j' = j
  | a x' y' j' _ i' => x' = x ∧ y' = y ∧ j' = j ∧ i ≤ i'

def V (i : ℕ) (x y : Z) (j : ℕ) : Set Pt := {p | inV i x y j p}

def fam (n : ℕ) : Set (Set Pt) :=
  {s | (∃ x, s = U n.unpair.1 x) ∨ (∃ x y, s = V n.unpair.2 x y n.unpair.1) ∨
    (∃ x y b, s = {a x y n.unpair.1 b n.unpair.2})}

def B : Set (Set Pt) := ⋃ n, fam n

lemma mem_B {s : Set Pt} : s ∈ B ↔ (∃ k x, s = U k x) ∨ (∃ i x y j, s = V i x y j) ∨
    (∃ x y j b i, s = {a x y j b i}) := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
    simp only [fam, Set.mem_ofPred_eq] at hn
    rcases hn with ⟨x, rfl⟩ | ⟨x, y, rfl⟩ | ⟨x, y, b, rfl⟩
    · exact Or.inl ⟨_, x, rfl⟩
    · exact Or.inr (Or.inl ⟨_, x, y, _, rfl⟩)
    · exact Or.inr (Or.inr ⟨x, y, _, b, _, rfl⟩)
  · rintro (⟨k, x, rfl⟩ | ⟨i, x, y, j, rfl⟩ | ⟨x, y, j, b, i, rfl⟩)
    · refine Set.mem_iUnion.mpr ⟨Nat.pair k 0, Or.inl ⟨x, ?_⟩⟩
      simp [Nat.unpair_pair]
    · refine Set.mem_iUnion.mpr ⟨Nat.pair j i, Or.inr (Or.inl ⟨x, y, ?_⟩)⟩
      simp [Nat.unpair_pair]
    · refine Set.mem_iUnion.mpr ⟨Nat.pair j i, Or.inr (Or.inr ⟨x, y, b, ?_⟩)⟩
      simp [Nat.unpair_pair]

instance topPt : TopologicalSpace Pt := TopologicalSpace.generateFrom B

lemma U_mono {k k' : ℕ} (h : k ≤ k') (x : Z) : U k' x ⊆ U k x := by
  intro p hp
  cases p with
  | z x' => exact hp
  | w _ _ _ => exact hp
  | a x' y' j b i => exact ⟨hp.1, le_trans h hp.2⟩

lemma V_mono {i i' : ℕ} (h : i ≤ i') (x y : Z) (j : ℕ) : V i' x y j ⊆ V i x y j := by
  intro p hp
  cases p with
  | z x' => exact hp
  | w _ _ _ => exact hp
  | a x' y' j' b i'' => exact ⟨hp.1, hp.2.1, hp.2.2.1, le_trans h hp.2.2.2⟩

lemma B_z {t : Set Pt} (ht : t ∈ B) {x : Z} (hx : z x ∈ t) : ∃ k, t = U k x := by
  rcases mem_B.mp ht with ⟨k, x', rfl⟩ | ⟨i, x', y', j, rfl⟩ | ⟨x', y', j, b, i, rfl⟩
  · have hx' : x = x' := hx
    subst hx'
    exact ⟨k, rfl⟩
  · exact hx.elim
  · simp at hx

lemma B_w {t : Set Pt} (ht : t ∈ B) {x y : Z} {j : ℕ} (hx : w x y j ∈ t) :
    ∃ i, t = V i x y j := by
  rcases mem_B.mp ht with ⟨k, x', rfl⟩ | ⟨i, x', y', j', rfl⟩ | ⟨x', y', j', b, i, rfl⟩
  · exact hx.elim
  · obtain ⟨h1, h2, h3⟩ := hx
    subst h1 h2 h3
    exact ⟨i, rfl⟩
  · simp at hx

lemma isBasis : TopologicalSpace.IsTopologicalBasis B := by
  refine ⟨?_, ?_, rfl⟩
  · intro t1 h1 t2 h2 p hp
    cases p with
    | z x =>
      obtain ⟨k1, rfl⟩ := B_z h1 hp.1
      obtain ⟨k2, rfl⟩ := B_z h2 hp.2
      refine ⟨U (max k1 k2) x, mem_B.mpr (Or.inl ⟨_, x, rfl⟩), rfl, ?_⟩
      exact Set.subset_inter (U_mono (le_max_left _ _) x) (U_mono (le_max_right _ _) x)
    | w x y j =>
      obtain ⟨i1, rfl⟩ := B_w h1 hp.1
      obtain ⟨i2, rfl⟩ := B_w h2 hp.2
      refine ⟨V (max i1 i2) x y j, mem_B.mpr (Or.inr (Or.inl ⟨_, x, y, j, rfl⟩)), ⟨rfl, rfl, rfl⟩, ?_⟩
      exact Set.subset_inter (V_mono (le_max_left _ _) x y j) (V_mono (le_max_right _ _) x y j)
    | a x y j b i =>
      refine ⟨{a x y j b i}, mem_B.mpr (Or.inr (Or.inr ⟨x, y, j, b, i, rfl⟩)), rfl, ?_⟩
      exact Set.singleton_subset_iff.mpr hp
  · apply Set.eq_univ_of_forall
    intro p
    cases p with
    | z x => exact ⟨U 0 x, mem_B.mpr (Or.inl ⟨0, x, rfl⟩), rfl⟩
    | w x y j => exact ⟨V 0 x y j, mem_B.mpr (Or.inr (Or.inl ⟨0, x, y, j, rfl⟩)), ⟨rfl, rfl, rfl⟩⟩
    | a x y j b i =>
      exact ⟨{a x y j b i}, mem_B.mpr (Or.inr (Or.inr ⟨x, y, j, b, i, rfl⟩)), rfl⟩

lemma isOpen_U (k : ℕ) (x : Z) : IsOpen (U k x) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (mem_B.mpr (Or.inl ⟨k, x, rfl⟩))

lemma isOpen_V (i : ℕ) (x y : Z) (j : ℕ) : IsOpen (V i x y j) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (mem_B.mpr (Or.inr (Or.inl ⟨i, x, y, j, rfl⟩)))

lemma isOpen_a (x y : Z) (j : ℕ) (b : Bool) (i : ℕ) : IsOpen ({a x y j b i} : Set Pt) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (mem_B.mpr (Or.inr (Or.inr ⟨x, y, j, b, i, rfl⟩)))

lemma nhd_z {O : Set Pt} (hO : IsOpen O) {x : Z} (hx : z x ∈ O) : ∃ k, U k x ⊆ O := by
  obtain ⟨t, htB, hxt, htO⟩ := isBasis.exists_subset_of_mem_open hx hO
  obtain ⟨k, rfl⟩ := B_z htB hxt
  exact ⟨k, htO⟩

lemma nhd_w {O : Set Pt} (hO : IsOpen O) {x y : Z} {j : ℕ} (hx : w x y j ∈ O) :
    ∃ i, V i x y j ⊆ O := by
  obtain ⟨t, htB, hxt, htO⟩ := isBasis.exists_subset_of_mem_open hx hO
  obtain ⟨i, rfl⟩ := B_w htB hxt
  exact ⟨i, htO⟩

def lev : Pt → ℕ
  | z _ => 0
  | w _ _ j => j
  | a _ _ j _ i => j + i

def nb : Pt → ℕ → Set Pt
  | z x, m => U m x
  | w x y j, m => V m x y j
  | a x y j b i, _ => {a x y j b i}

lemma isOpen_nb (p : Pt) (m : ℕ) : IsOpen (nb p m) := by
  cases p with
  | z x => exact isOpen_U m x
  | w x y j => exact isOpen_V m x y j
  | a x y j b i => exact isOpen_a x y j b i

lemma mem_nb (p : Pt) (m : ℕ) : p ∈ nb p m := by
  cases p with
  | z x => exact (rfl : x = x)
  | w x y j => exact ⟨rfl, rfl, rfl⟩
  | a x y j b i => exact Set.mem_singleton _

lemma U_U {k k' : ℕ} {x x' : Z} {r : Pt} (h1 : r ∈ U k x) (h2 : r ∈ U k' x') : x = x' := by
  cases r with
  | z _ => exact h1.symm.trans h2
  | w _ _ _ => exact h1.elim
  | a x1 y1 j b i => exact h1.1.symm.trans h2.1

lemma V_U {i : ℕ} {x y : Z} {j k : ℕ} {x0 : Z} {r : Pt} (h1 : r ∈ V i x y j) (h2 : r ∈ U k x0) :
    k ≤ j := by
  cases r with
  | z _ => exact h1.elim
  | w _ _ _ => exact h2.elim
  | a x1 y1 j1 b i1 =>
    obtain ⟨_, _, h3, _⟩ := h1
    exact h3 ▸ h2.2

lemma V_V {i i' : ℕ} {x y x' y' : Z} {j j' : ℕ} {r : Pt} (h1 : r ∈ V i x y j)
    (h2 : r ∈ V i' x' y' j') : x = x' ∧ y = y' ∧ j = j' := by
  cases r with
  | z _ => exact h1.elim
  | w x1 y1 j1 =>
    obtain ⟨a1, a2, a3⟩ := h1
    obtain ⟨b1, b2, b3⟩ := h2
    exact ⟨a1.symm.trans b1, a2.symm.trans b2, a3.symm.trans b3⟩
  | a x1 y1 j1 b i1 =>
    obtain ⟨a1, a2, a3, _⟩ := h1
    obtain ⟨b1, b2, b3, _⟩ := h2
    exact ⟨a1.symm.trans b1, a2.symm.trans b2, a3.symm.trans b3⟩

lemma a_U {x y : Z} {j : ℕ} {b : Bool} {i k : ℕ} {x0 : Z} (h : a x y j b i ∈ U k x0) : k ≤ j := h.2

lemma a_V {x y : Z} {j : ℕ} {b : Bool} {i i0 : ℕ} {x0 y0 : Z} {j0 : ℕ}
    (h : a x y j b i ∈ V i0 x0 y0 j0) : i0 ≤ i := h.2.2.2

lemma disj (p q : Pt) (hpq : p ≠ q) :
    Disjoint (nb p (lev p + lev q + 1)) (nb q (lev p + lev q + 1)) := by
  rw [Set.disjoint_left]
  intro r hr1 hr2
  cases p with
  | z x =>
    cases q with
    | z x' => exact hpq (congrArg z (U_U hr1 hr2))
    | w x' y' j' =>
      have := V_U hr2 hr1
      simp only [lev] at this
      omega
    | a x' y' j' b' i' =>
      have hr : r = a x' y' j' b' i' := hr2
      subst hr
      have := a_U hr1
      simp only [lev] at this
      omega
  | w x y j =>
    cases q with
    | z x' =>
      have := V_U hr1 hr2
      simp only [lev] at this
      omega
    | w x' y' j' =>
      obtain ⟨h1, h2, h3⟩ := V_V hr1 hr2
      exact hpq (by rw [h1, h2, h3])
    | a x' y' j' b' i' =>
      have hr : r = a x' y' j' b' i' := hr2
      subst hr
      have := a_V hr1
      simp only [lev] at this
      omega
  | a x y j b i =>
    have hr : r = a x y j b i := hr1
    subst hr
    cases q with
    | z x' =>
      have := a_U hr2
      simp only [lev] at this
      omega
    | w x' y' j' =>
      have := a_V hr2
      simp only [lev] at this
      omega
    | a x' y' j' b' i' =>
      have hr : a x y j b i = a x' y' j' b' i' := hr2
      exact hpq hr

instance t2 : T2Space Pt :=
  ⟨fun p q hpq => ⟨nb p (lev p + lev q + 1), nb q (lev p + lev q + 1), isOpen_nb _ _,
    isOpen_nb _ _, mem_nb _ _, mem_nb _ _, disj p q hpq⟩⟩

lemma lf (n : ℕ) : OMA.S_mo_467765.IsLocallyFiniteFamily (fam n) := by
  intro p
  cases p with
  | z x0 =>
    refine ⟨U (n.unpair.1 + 1) x0, isOpen_U _ _, (rfl : x0 = x0), ?_⟩
    apply Set.Finite.subset (Set.finite_singleton (U n.unpair.1 x0))
    rintro s ⟨hs, r, hr1, hr2⟩
    simp only [fam, Set.mem_ofPred_eq] at hs
    rcases hs with ⟨x, rfl⟩ | ⟨x, y, rfl⟩ | ⟨x, y, b, rfl⟩
    · rw [U_U hr1 hr2]
      exact Set.mem_singleton _
    · have := V_U hr1 hr2
      omega
    · have hr : r = a x y n.unpair.1 b n.unpair.2 := hr1
      subst hr
      have := a_U hr2
      omega
  | w x0 y0 j0 =>
    refine ⟨V (n.unpair.2 + 1) x0 y0 j0, isOpen_V _ _ _ _, ⟨rfl, rfl, rfl⟩, ?_⟩
    apply Set.Finite.subset ((((Set.finite_singleton (V n.unpair.2 x0 y0 j0)).insert
      (U n.unpair.1 y0)).insert (U n.unpair.1 x0)))
    rintro s ⟨hs, r, hr1, hr2⟩
    simp only [fam, Set.mem_ofPred_eq] at hs
    rcases hs with ⟨x, rfl⟩ | ⟨x, y, rfl⟩ | ⟨x, y, b, rfl⟩
    · cases r with
      | z _ => exact hr2.elim
      | w _ _ _ => exact hr1.elim
      | a x1 y1 j1 b1 i1 =>
        obtain ⟨c1, c2⟩ := hr1
        obtain ⟨d1, d2, d3, d4⟩ := hr2
        subst d1 d2
        cases b1 with
        | true =>
          have hx : x1 = x := c1
          rw [← hx]
          exact Set.mem_insert _ _
        | false =>
          have hx : y1 = x := c1
          rw [← hx]
          exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · obtain ⟨h1, h2, h3⟩ := V_V hr1 hr2
      rw [h1, h2, h3]
      exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · have hr : r = a x y n.unpair.1 b n.unpair.2 := hr1
      subst hr
      have := a_V hr2
      omega
  | a x0 y0 j0 b0 i0 =>
    refine ⟨{a x0 y0 j0 b0 i0}, isOpen_a _ _ _ _ _, Set.mem_singleton _, ?_⟩
    apply Set.Finite.subset ((((Set.finite_singleton ({a x0 y0 j0 b0 i0} : Set Pt)).insert
      (V n.unpair.2 x0 y0 j0)).insert (U n.unpair.1 (cond b0 x0 y0))))
    rintro s ⟨hs, r, hr1, hr2⟩
    have hr : r = a x0 y0 j0 b0 i0 := hr2
    subst hr
    simp only [fam, Set.mem_ofPred_eq] at hs
    rcases hs with ⟨x, rfl⟩ | ⟨x, y, rfl⟩ | ⟨x, y, b, rfl⟩
    · have hx : cond b0 x0 y0 = x := hr1.1
      rw [← hx]
      exact Set.mem_insert _ _
    · obtain ⟨h1, h2, h3, _⟩ := hr1
      rw [← h1, ← h2, ← h3]
      exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · have hr : a x0 y0 j0 b0 i0 = a x y n.unpair.1 b n.unpair.2 := hr1
      rw [← hr]
      exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))

lemma key (D0 : Set (Set Pt)) (hD : OMA.S_mo_467765.IsDiscreteFamily D0)
    (hO : ∀ s ∈ D0, IsOpen s) {D D' : Set Pt} (hD1 : D ∈ D0) (hD2 : D' ∈ D0) {x y : Z}
    (hx : z x ∈ D) (hy : z y ∈ D') : D = D' := by
  obtain ⟨k1, hk1⟩ := nhd_z (hO D hD1) hx
  obtain ⟨k2, hk2⟩ := nhd_z (hO D' hD2) hy
  obtain ⟨O, hOo, hwO, hsub⟩ := hD (w x y (k1 + k2))
  obtain ⟨i, hi⟩ := nhd_w hOo hwO
  have m1 : a x y (k1 + k2) true i ∈ U k1 x := ⟨rfl, Nat.le_add_right _ _⟩
  have m2 : a x y (k1 + k2) false i ∈ U k2 y := ⟨rfl, Nat.le_add_left _ _⟩
  have v1 : a x y (k1 + k2) true i ∈ V i x y (k1 + k2) := ⟨rfl, rfl, rfl, le_refl i⟩
  have v2 : a x y (k1 + k2) false i ∈ V i x y (k1 + k2) := ⟨rfl, rfl, rfl, le_refl i⟩
  exact hsub ⟨hD1, _, hk1 m1, hi v1⟩ ⟨hD2, _, hk2 m2, hi v2⟩

lemma not_sd : ¬ OMA.S_mo_467765.HasSigmaDiscreteBasis Pt := by
  rintro ⟨D0, hD, hB⟩
  have hO : ∀ n, ∀ s ∈ D0 n, IsOpen s := fun n s hs => hB.isOpen (Set.mem_iUnion.mpr ⟨n, hs⟩)
  let Φ : Z → Set ℕ := fun x => {n | ∃ D ∈ D0 n, z x ∈ D}
  apply Function.cantor_injective Φ
  intro x y hxy
  by_contra hne
  obtain ⟨D, hDB, hxD, hDU⟩ := hB.exists_subset_of_mem_open (show z x ∈ U 0 x from rfl)
    (isOpen_U 0 x)
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hDB
  have h1 : n ∈ Φ x := ⟨D, hn, hxD⟩
  rw [hxy] at h1
  obtain ⟨D', hD', hyD'⟩ := h1
  have hEq := key (D0 n) (hD n) (hO n) hn hD' hxD hyD'
  have hyU : z y ∈ U 0 x := hDU (hEq ▸ hyD')
  exact hne (hyU : y = x).symm

end OMA.Aux467765

theorem OMA.solution : type_of% @OMA.S_mo_467765.main :=
  ⟨OMA.Aux467765.Pt, OMA.Aux467765.topPt, OMA.Aux467765.t2,
    ⟨OMA.Aux467765.fam, OMA.Aux467765.lf, OMA.Aux467765.isBasis⟩, OMA.Aux467765.not_sd⟩
