/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @jeremyfo (upstream commit e3b05165f0fd2e33d6de40ba7f23a9683c33d93f).
Proof from @samuelkahessay (PR #184508, commit 4d3cbdc663e799f717685844267ceddc53e43962).
Source: https://github.com/samuelkahessay/open-math-agents/blob/4d3cbdc663e799f717685844267ceddc53e43962/proofs/mo-288615.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_288615

/-!
The compact evaluation argument follows the proof of Buzyakova's theorem in
Gary Gruenhage, *A note on D-spaces*, Proposition 2.6:
https://webhome.auburn.edu/~gruengf/papers/d3.pdf
-/

open Set Filter Topology TopologicalSpace

namespace OMA
namespace WeakLindelofD

private abbrev Code (X : Type*) := List (List (X × ℕ) × ℕ)

private def names {X : Type*} (c : Code X) : List X :=
  c.flatMap fun t => t.1.map Prod.fst

private def relabel {X Y : Type*} (f : X → Y) (c : Code X) : Code Y :=
  c.map fun t => (t.1.map fun a => (f a.1, a.2), t.2)

private theorem relabel_congr {X Y : Type*} (c : Code X) {f g : X → Y}
    (h : ∀ a ∈ names c, f a = g a) : relabel f c = relabel g c := by
  apply List.map_congr_left
  intro t ht
  congr 1
  apply List.map_congr_left
  intro a ha
  rw [h a.1 (List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨a, ha, rfl⟩⟩)]

private theorem relabel_comp {X Y Z : Type*} (f : Y → Z) (g : X → Y) (c : Code X) :
    relabel f (relabel g c) = relabel (f ∘ g) c := by
  simp [relabel, List.map_map, Function.comp_def]

private def codedSet {X K Y : Type*} (ev : X → K → Y) (B : ℕ → Set Y)
    (c : Code X) : Set X :=
  {x | ∀ t ∈ c, ∀ p, (∀ a ∈ t.1, ev a.1 p ∉ B a.2) → ev x p ∈ B t.2}

private theorem compact_constraint {X K Y : Type*} [TopologicalSpace X]
    [TopologicalSpace K] [CompactSpace K] [TopologicalSpace Y] [RegularSpace Y]
    (ev : X → K → Y) (B : ℕ → Set Y) (hB : IsTopologicalBasis (range B))
    (hxev : ∀ p, Continuous fun x => ev x p) (hkev : ∀ x, Continuous (ev x))
    {A : Set X} {x : X} (hx : x ∈ closure A) {p : K} {b : ℕ} (hxb : ev x p ∈ B b) :
    ∃ L : List (X × ℕ), (∀ a ∈ L, a.1 ∈ A) ∧
      (∀ a ∈ L, ev a.1 p ∉ B a.2) ∧
      ∀ q, (∀ a ∈ L, ev a.1 q ∉ B a.2) → ev x q ∈ B b := by
  classical
  have hopen (n : ℕ) : IsOpen (B n) := hB.isOpen ⟨n, rfl⟩
  obtain ⟨C, hC, hCc, hCB⟩ :=
    exists_mem_nhds_isClosed_subset ((hopen b).mem_nhds hxb)
  let Bad := {q : K | ev x q ∉ B b}
  have hBad : IsCompact Bad := ((hopen b).preimage (hkev x)).isClosed_compl.isCompact
  have probe (q : Bad) : ∃ (a : X) (n : ℕ),
      a ∈ A ∧ ev a q ∈ B n ∧ ev a p ∉ B n := by
    have hq : ev x q ∈ Cᶜ := fun h => q.property (hCB h)
    obtain ⟨S, ⟨n, rfl⟩, hn, hsub⟩ :=
      hB.exists_subset_of_mem_open hq hCc.isOpen_compl
    let W := (fun a => ev a q) ⁻¹' B n ∩ (fun a => ev a p) ⁻¹' interior C
    have hW : IsOpen W :=
      ((hopen n).preimage (hxev q)).inter (isOpen_interior.preimage (hxev p))
    obtain ⟨a, ha, haA⟩ := mem_closure_iff.mp hx W hW ⟨hn, mem_interior_iff_mem_nhds.mpr hC⟩
    exact ⟨a, n, haA, ha.1, fun h => hsub h (interior_subset ha.2)⟩
  choose a n ha hn hp using probe
  let U (q : Bad) : Set K := ev (a q) ⁻¹' B (n q)
  obtain ⟨F, hF⟩ := hBad.elim_finite_subcover U
    (fun q => (hopen _).preimage (hkev _))
    (fun q hq => mem_iUnion.mpr ⟨⟨q, hq⟩, hn ⟨q, hq⟩⟩)
  refine ⟨F.toList.map (fun q => (a q, n q)), ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp ht
    exact ha q
  · intro t ht
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp ht
    exact hp q
  · intro q hq
    by_contra h
    obtain ⟨i, hi, hiq⟩ := mem_iUnion₂.mp (hF h)
    exact hq (a i, n i) (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩) hiq

private theorem closure_code {X K Y : Type*} [TopologicalSpace X] [TopologicalSpace K]
    [CompactSpace K] [TopologicalSpace Y] [RegularSpace Y]
    (ev : X → K → Y) (B : ℕ → Set Y) (hB : IsTopologicalBasis (range B))
    (hInd : IsInducing ev) (hxev : ∀ p, Continuous fun x => ev x p)
    (hkev : ∀ x, Continuous (ev x)) {A V : Set X} {x : X}
    (hx : x ∈ closure A) (hxV : x ∈ V) (hV : IsOpen V) :
    ∃ c : Code X, (∀ a ∈ names c, a ∈ A) ∧ x ∈ codedSet ev B c ∧ codedSet ev B c ⊆ V := by
  classical
  rw [hInd.eq_induced, isOpen_induced_iff] at hV
  obtain ⟨W, hW, rfl⟩ := hV
  obtain ⟨S, ⟨U, F, hUF, rfl⟩, hxF, hFW⟩ :=
    (isTopologicalBasis_pi (fun _ : K => hB)).exists_subset_of_mem_open hxV hW
  have hCoord (p : F) : ∃ n, U p = B n :=
    (hUF p p.property).imp fun _ h => h.symm
  choose n hn using hCoord
  have hApprox (p : F) := compact_constraint ev B hB hxev hkev hx
    (p := p.val) (b := n p) (show ev x p ∈ B (n p) by rw [← hn]; exact hxF p p.property)
  choose L hLA hLp hLx using hApprox
  have : Fintype F := Finset.Subtype.fintype F
  let entries : List F := (Finset.univ : Finset F).toList
  let c : Code X := entries.map fun p => (L p, n p)
  refine ⟨c, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨t, ht, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    exact hLA p v hv
  · intro t ht
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht
    exact hLx p
  · intro y hy
    apply hFW
    intro p hp
    let q : F := ⟨p, hp⟩
    rw [hn q]
    exact hy (L q, n q) (List.mem_map.mpr ⟨q, by simp [entries], rfl⟩) q (hLp q)


private def covered {X : Type*} (N : X → Set X) (D : Set X) : Set X :=
  ⋃ x ∈ D, N x

private theorem covered_mono {X : Type*} {N : X → Set X} {D E : Set X} (h : D ⊆ E) :
    covered N D ⊆ covered N E := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨y, h hy, hxy⟩

private theorem covered_open {X : Type*} [TopologicalSpace X] {N : X → Set X}
    (hN : ∀ x, IsOpen (N x)) (D : Set X) : IsOpen (covered N D) :=
  isOpen_iUnion fun y => isOpen_iUnion fun _ : y ∈ D => hN y

private def localIsolation {X : Type*} [TopologicalSpace X] (D : Set X) : Prop :=
  ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ∩ D ⊆ {x}

private theorem isolation_closed {X : Type*} [TopologicalSpace X] {D : Set X}
    (hD : localIsolation D) : IsClosed D := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  obtain ⟨U, ho, hxU, hUD⟩ := hD x
  obtain ⟨y, hy⟩ := mem_closure_iff.mp hx U ho hxU
  simpa [mem_singleton_iff.mp (hUD hy)] using hy.2

private theorem isolation_discrete {X : Type*} [TopologicalSpace X] {D : Set X}
    (hD : localIsolation D) : DiscreteTopology D := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun x => ?_
  obtain ⟨U, ho, hxU, hUD⟩ := hD x
  rw [← show (Subtype.val : D → X) ⁻¹' U = {x} from ?_]
  · exact ho.preimage continuous_subtype_val
  ext y
  exact ⟨fun hy => mem_singleton_iff.mpr (Subtype.ext (hUD ⟨hy, y.property⟩)),
    fun hy => (mem_singleton_iff.mp hy).symm ▸ hxU⟩

private theorem isolation_countable {X : Type*} [TopologicalSpace X] [LindelofSpace X]
    {D : Set X} (hD : localIsolation D) : D.Countable := by
  classical
  have hClosed := isolation_closed hD
  choose U ho hx hsub using hD
  obtain ⟨r, hr, hcover⟩ := hClosed.isLindelof.elim_countable_subcover
    (fun x : D => U x) (fun x => ho x) (fun x h => mem_iUnion.mpr ⟨⟨x, h⟩, hx x⟩)
  refine (hr.image Subtype.val).mono fun x hxD => ?_
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcover hxD)
  exact ⟨y, hy, (mem_singleton_iff.mp (hsub y ⟨hxy, hxD⟩)).symm⟩

private def witnesses {X : Type*} (N : X → Set X) (G : Code X → Set X) (c : Code X) :
    Set X := {x | x ∈ G c ∧ G c ⊆ N x}

private def sticky {X : Type*} (N : X → Set X) (G : Code X → Set X) (D : Set X) : Prop :=
  D.Nonempty → ∀ c, (∀ a ∈ names c, a ∈ D) → witnesses N G c ⊆ covered N D

private abbrev Ref := ℕ ⊕ ℕ

-- Pair a code number with an arbitrarily large stage bound.
private def event (n : ℕ) : Code Ref :=
  (Encodable.decode (Nat.unpair n).1).getD []

private def interpret {X : Type*} (base : ℕ → X) (seed : X) (n : ℕ)
    (past : ∀ j, j < n → X) : Ref → X
  | .inl j => base j
  | .inr j => if h : j < n then past j h else seed

private def available {X : Type*} (N : X → Set X) (G : Code X → Set X)
    (D : Set X) (seed : X) (c : Code X) (n : ℕ) (past : ∀ j, j < n → X) : Set X :=
  {x | x ∈ witnesses N G c ∧ x ∉ covered N D ∧ x ∉ N seed ∧
    ∀ j (hj : j < n), x ∉ N (past j hj)}

private noncomputable def chosen {X : Type*} (N : X → Set X) (G : Code X → Set X)
    (D : Set X) (base : ℕ → X) (seed : X) (n : ℕ) : X := by
  classical
  exact Nat.strongRecOn n fun i past =>
    if h : (available N G D seed (relabel (interpret base seed i past) (event i)) i past).Nonempty
    then h.choose else seed

private theorem chosen_spec {X : Type*} (N : X → Set X) (G : Code X → Set X)
    (D : Set X) (base : ℕ → X) (seed : X) (n : ℕ) :
    let past := fun j (_ : j < n) => chosen N G D base seed j
    let S := available N G D seed (relabel (interpret base seed n past) (event n)) n past
    (S.Nonempty → chosen N G D base seed n ∈ S) ∧
      (chosen N G D base seed n = seed ∨ chosen N G D base seed n ∈ S) := by
  classical
  dsimp only
  conv in chosen N G D base seed n => rw [chosen, Nat.strongRecOn_eq]
  conv in chosen N G D base seed n => rw [chosen, Nat.strongRecOn_eq]
  conv in chosen N G D base seed n => rw [chosen, Nat.strongRecOn_eq]
  split_ifs with h
  · exact ⟨fun _ => h.choose_spec, Or.inr h.choose_spec⟩
  · exact ⟨fun h' => False.elim (h h'), Or.inl rfl⟩

private theorem schedule {X : Type*} (base seq : ℕ → X) (seed : X)
    {c : Code X} (hc : ∀ x ∈ names c, x ∈ range base ∪ range seq) :
    ∃ n, relabel (interpret base seed n (fun j _ => seq j)) (event n) = c := by
  classical
  let f : Ref → X := Sum.elim base seq
  have hpre (x : X) (hx : x ∈ names c) : ∃ i, f i = x := by
    rcases hc x hx with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact ⟨Sum.inl i, hi⟩
    · exact ⟨Sum.inr i, hi⟩
  let index (x : X) : Ref := if h : x ∈ names c then (hpre x h).choose else Sum.inl 0
  let d := relabel index c
  let bound := ((names d).map (Sum.elim (fun _ => 0) Nat.succ)).toFinset.sup id
  let n := Nat.pair (Encodable.encode d) bound
  have hd : event n = d := by simp [event, n, Nat.unpair_pair]
  refine ⟨n, ?_⟩
  rw [hd]
  have hmap : relabel (interpret base seed n (fun j _ => seq j)) d = relabel f d := by
    apply relabel_congr
    intro i hi
    cases i with
    | inl j => rfl
    | inr j =>
      have hj : j.succ ≤ bound := Finset.le_sup (f := id)
        (by exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨Sum.inr j, hi, rfl⟩))
      exact dif_pos (lt_of_lt_of_le hj (Nat.right_le_pair _ _))
  rw [hmap, show d = relabel index c from rfl, relabel_comp]
  calc
    relabel (f ∘ index) c = relabel id c := by
      apply relabel_congr
      intro x hx
      simpa only [Function.comp_apply, id_eq, index, dif_pos hx] using (hpre x hx).choose_spec
    _ = c := by simp [relabel]

private theorem extend {X : Type*} [TopologicalSpace X] [T1Space X]
    (N : X → Set X) (G : Code X → Set X)
    (hN : ∀ x, IsOpen (N x) ∧ x ∈ N x)
    (hCodes : ∀ (A : Set X) (x : X), x ∈ closure A →
      ∃ c, (∀ a ∈ names c, a ∈ A) ∧ x ∈ witnesses N G c)
    {D : Set X} (hD : D.Countable) {seed : X} (hseed : seed ∉ covered N D) :
    ∃ E : Set X, seed ∈ E ∧ E ⊆ (covered N D)ᶜ ∧ localIsolation E ∧ sticky N G (D ∪ E) := by
  classical
  obtain ⟨base, hbase⟩ := (hD.insert seed).exists_eq_range (insert_nonempty seed D)
  let seq := chosen N G D base seed
  let E := insert seed (range seq)
  have hspec (n : ℕ) := chosen_spec N G D base seed n
  have hE (x : X) (hx : x ∈ E) : x ∉ covered N D := by
    rcases hx with hx | ⟨n, rfl⟩
    · exact hx ▸ hseed
    · rcases (hspec n).2 with h | h
      · change seq n = seed at h
        exact h ▸ hseed
      · exact h.2.1
  have hSticky : sticky N G (D ∪ E) := by
    intro _ c hc x hx
    by_contra hxCov
    have hnD : x ∉ covered N D := fun h => hxCov (covered_mono subset_union_left h)
    have hnE : x ∉ covered N E := fun h => hxCov (covered_mono subset_union_right h)
    have hseedE : seed ∈ E := mem_insert seed _
    have hs : ∀ a ∈ names c, a ∈ range base ∪ range seq := by
      intro a ha
      rcases hc a ha with hd | he
      · exact Or.inl (hbase ▸ mem_insert_of_mem seed hd)
      · rcases he with he | he
        · exact Or.inl (hbase ▸ Or.inl he)
        · exact Or.inr he
    obtain ⟨n, hn⟩ := schedule base seq seed hs
    have h := (hspec n).1 (by
      refine ⟨x, ?_, hnD, fun h => hnE (mem_iUnion₂.mpr ⟨seed, hseedE, h⟩), ?_⟩
      · rwa [hn]
      · intro j _ hj
        exact hnE (mem_iUnion₂.mpr ⟨seq j, mem_insert_of_mem _ (mem_range_self j), hj⟩))
    have hxc : x ∈ G c := hx.1
    have hcover := h.1.2 (by rw [hn]; exact hxc)
    exact hnE (mem_iUnion₂.mpr ⟨seq n, mem_insert_of_mem _ (mem_range_self n), hcover⟩)
  have hLocal (y : X) (hy : y ∈ E) : (N y ∩ E).Finite := by
    rcases hy with hy | ⟨n, rfl⟩
    · have hy' : y = seed := hy
      subst y
      refine (finite_singleton seed).subset ?_
      rintro x ⟨hxN, hx | ⟨m, rfl⟩⟩
      · exact hx
      · rcases (hspec m).2 with h | h
        · exact h
        · exact False.elim (h.2.2.1 hxN)
    · let F := insert seed (range fun i : Fin (n + 1) => seq i)
      refine ((finite_range _).insert _ : F.Finite).subset ?_
      rintro x ⟨hxN, hx | ⟨m, rfl⟩⟩
      · exact Or.inl hx
      · by_cases hm : m < n + 1
        · exact Or.inr ⟨⟨m, hm⟩, rfl⟩
        · rcases (hspec m).2 with h | h
          · exact Or.inl h
          · exact False.elim (h.2.2.2 n (by omega) hxN)
  have hClosure : closure E ⊆ E := by
    intro x hx
    have hxD : x ∉ covered N D :=
      ((covered_open (fun x => (hN x).1) D).isClosed_compl.closure_subset_iff.mpr hE) hx
    obtain ⟨c, hcs, hc⟩ := hCodes E x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp
      (hSticky ⟨seed, Or.inr (mem_insert _ _)⟩ c (fun a ha => Or.inr (hcs a ha)) hc)
    rcases hy with hy | hy
    · exact False.elim (hxD (mem_iUnion₂.mpr ⟨y, hy, hxy⟩))
    · have hFin := (hLocal y hy).isClosed
      by_contra h
      obtain ⟨z, hz⟩ := mem_closure_iff.mp hx (N y ∩ (N y ∩ E)ᶜ)
        ((hN y).1.inter hFin.isOpen_compl) ⟨hxy, fun h' => h h'.2⟩
      exact hz.1.2 ⟨hz.1.1, hz.2⟩
  refine ⟨E, mem_insert _ _, hE, ?_, hSticky⟩
  intro x
  by_cases hx : x ∈ E
  · let F := (N x ∩ E) \ {x}
    have hF : IsClosed F := ((hLocal x hx).subset sdiff_subset).isClosed
    refine ⟨N x ∩ Fᶜ, (hN x).1.inter hF.isOpen_compl, ⟨(hN x).2, ?_⟩, ?_⟩
    · intro h
      exact h.2 rfl
    · intro y hy
      by_contra h
      exact hy.1.2 ⟨⟨hy.1.1, hy.2⟩, h⟩
  · have hClosed : IsClosed E := closure_subset_iff_isClosed.mp hClosure
    exact ⟨Eᶜ, hClosed.isOpen_compl, hx, fun _ hy => False.elim (hy.1 hy.2)⟩

private structure Kernel {X : Type*} [TopologicalSpace X] (N : X → Set X)
    (G : Code X → Set X) where
  carrier : Set X
  isolated : localIsolation carrier
  stable : sticky N G carrier

-- An extension adds points only outside the neighborhoods covered so far.
private instance {X : Type*} [TopologicalSpace X] (N : X → Set X) (G : Code X → Set X) :
    Preorder (Kernel N G) where
  le D E := D.carrier ⊆ E.carrier ∧ covered N D.carrier ∩ E.carrier ⊆ D.carrier
  le_refl _ := ⟨Subset.rfl, inter_subset_right⟩
  le_trans D E F hDE hEF := by
    refine ⟨hDE.1.trans hEF.1, ?_⟩
    intro x hx
    exact hDE.2 ⟨hx.1, hEF.2 ⟨covered_mono hDE.1 hx.1, hx.2⟩⟩

private theorem kernel_union {X : Type*} [TopologicalSpace X] (N : X → Set X)
    (G : Code X → Set X) (hN : ∀ x, IsOpen (N x))
    (hCodes : ∀ (A : Set X) (x : X), x ∈ closure A →
      ∃ c, (∀ a ∈ names c, a ∈ A) ∧ x ∈ witnesses N G c)
    (C : Set (Kernel N G)) (hC : IsChain (· ≤ ·) C) : BddAbove C := by
  let D := ⋃ K ∈ C, K.carrier
  have hOrder (K : Kernel N G) (hK : K ∈ C) :
      K.carrier ⊆ D ∧ covered N K.carrier ∩ D ⊆ K.carrier := by
    refine ⟨fun x hx => mem_iUnion₂.mpr ⟨K, hK, hx⟩, ?_⟩
    intro x hx
    obtain ⟨J, hJ, hxJ⟩ := mem_iUnion₂.mp hx.2
    rcases hC.total hK hJ with h | h
    · exact h.2 ⟨hx.1, hxJ⟩
    · exact h.1 hxJ
  have finiteStage (hD : D.Nonempty) (L : List X) (hL : ∀ a ∈ L, a ∈ D) :
      ∃ K ∈ C, K.carrier.Nonempty ∧ ∀ a ∈ L, a ∈ K.carrier := by
    induction L with
    | nil =>
      obtain ⟨x, hx⟩ := hD
      obtain ⟨K, hK, hxK⟩ := mem_iUnion₂.mp hx
      exact ⟨K, hK, ⟨x, hxK⟩, by simp⟩
    | cons a L ih =>
      obtain ⟨K, hK, hne, htail⟩ := ih (fun y hy => hL y (List.mem_cons_of_mem a hy))
      obtain ⟨J, hJ, ha⟩ := mem_iUnion₂.mp (hL a (List.mem_cons_self))
      rcases hC.total hK hJ with h | h
      · refine ⟨J, hJ, ⟨a, ha⟩, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ha
        · exact h.1 (htail x hx)
      · refine ⟨K, hK, hne, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h.1 ha
        · exact htail x hx
  have hStage (hD : D.Nonempty) (c : Code X) (hc : ∀ a ∈ names c, a ∈ D)
      {x : X} (hx : x ∈ witnesses N G c) : ∃ K ∈ C, x ∈ covered N K.carrier := by
    obtain ⟨K, hK, hne, hnames⟩ := finiteStage hD (names c) hc
    exact ⟨K, hK, K.stable hne c hnames hx⟩
  have hStable : sticky N G D := by
    intro hD c hc x hx
    obtain ⟨K, hK, hxK⟩ := hStage hD c hc hx
    exact covered_mono (hOrder K hK).1 hxK
  have hIsolated : localIsolation D := by
    intro x
    by_cases hx : x ∈ closure D
    · have hD : D.Nonempty := by
        obtain ⟨y, _, hy⟩ := mem_closure_iff.mp hx univ isOpen_univ (mem_univ x)
        exact ⟨y, hy⟩
      obtain ⟨c, hc, hw⟩ := hCodes D x hx
      obtain ⟨K, hK, hxK⟩ := hStage hD c hc hw
      obtain ⟨U, hU, hxU, hsmall⟩ := K.isolated x
      refine ⟨U ∩ covered N K.carrier, hU.inter (covered_open hN _), ⟨hxU, hxK⟩, ?_⟩
      intro y hy
      exact hsmall ⟨hy.1.1, (hOrder K hK).2 ⟨hy.1.2, hy.2⟩⟩
    · exact ⟨(closure D)ᶜ, isClosed_closure.isOpen_compl, hx,
        fun _ hy => False.elim (hy.1 (subset_closure hy.2))⟩
  exact ⟨⟨D, hIsolated, hStable⟩, hOrder⟩

private theorem exists_kernel {X : Type*} [TopologicalSpace X] [T1Space X] [LindelofSpace X]
    (N : X → Set X) (G : Code X → Set X) (hN : ∀ x, IsOpen (N x) ∧ x ∈ N x)
    (hCodes : ∀ (A : Set X) (x : X), x ∈ closure A →
      ∃ c, (∀ a ∈ names c, a ∈ A) ∧ x ∈ witnesses N G c) :
    ∃ D : Set X, IsClosed D ∧ DiscreteTopology D ∧ covered N D = univ := by
  classical
  obtain ⟨K, hK⟩ := zorn_le (kernel_union N G (fun x => (hN x).1) hCodes)
  refine ⟨K.carrier, isolation_closed K.isolated, isolation_discrete K.isolated, ?_⟩
  refine eq_univ_of_forall fun x => ?_
  by_contra hx
  obtain ⟨E, hxE, hE, hIsol, hStable⟩ :=
    extend N G hN hCodes (isolation_countable K.isolated) hx
  have hUnion : localIsolation (K.carrier ∪ E) := by
    intro y
    obtain ⟨U, hU, hyU, hsmall⟩ := K.isolated y
    obtain ⟨V, hV, hyV, hsmall'⟩ := hIsol y
    refine ⟨U ∩ V, hU.inter hV, ⟨hyU, hyV⟩, ?_⟩
    rintro z ⟨hz, hzK | hzE⟩
    · exact hsmall ⟨hz.1, hzK⟩
    · exact hsmall' ⟨hz.2, hzE⟩
  let J : Kernel N G := ⟨K.carrier ∪ E, hUnion, hStable⟩
  have hKJ : K ≤ J := by
    refine ⟨subset_union_left, ?_⟩
    rintro y ⟨hy, hyK | hyE⟩
    · exact hyK
    · exact False.elim (hE hyE hy)
  exact hx (mem_iUnion₂.mpr ⟨x, (hK hKJ).1 (Or.inr hxE), (hN x).2⟩)

private abbrev DualBall (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] :=
  {p : WeakDual 𝕜 E // WeakDual.toStrongDual p ∈ Metric.closedBall (0 : StrongDual 𝕜 E) 1}

private noncomputable def eval {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (x : WeakSpace 𝕜 E) (p : DualBall 𝕜 E) : 𝕜 :=
  p.val ((toWeakSpace 𝕜 E).symm x)

private theorem eval_continuous {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (p : DualBall 𝕜 E) : Continuous fun x => eval x p :=
  WeakBilin.eval_continuous (topDualPairing 𝕜 E).flip (WeakDual.toStrongDual p.val)

private theorem eval_inducing {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] : IsInducing (eval (𝕜 := 𝕜) (E := E)) := by
  constructor
  let t : TopologicalSpace (WeakSpace 𝕜 E) := inferInstance
  let e : WeakSpace 𝕜 E → DualBall 𝕜 E → 𝕜 := eval
  let t' := induced e inferInstance
  change t = t'
  apply le_antisymm
  · have hcont : @Continuous _ _ t _ e :=
      @continuous_pi (WeakSpace 𝕜 E) (DualBall 𝕜 E) (fun _ => 𝕜) t _ e eval_continuous
    exact continuous_iff_le_induced.mp hcont
  · have hc : @Continuous (WeakSpace 𝕜 E) (WeakSpace 𝕜 E) t' t id := by
      let : TopologicalSpace (WeakSpace 𝕜 E) := t'
      apply WeakBilin.continuous_of_continuous_eval (topDualPairing 𝕜 E).flip
      intro l
      let r : ℝ := 1 + ‖l‖
      have hr : 0 < r := by dsimp [r]; positivity
      let a : 𝕜 := (r : 𝕜)
      have ha : a ≠ 0 := RCLike.ofReal_ne_zero.mpr hr.ne'
      let m : StrongDual 𝕜 E := a⁻¹ • l
      have hm : ‖m‖ ≤ 1 := by
        change ‖a⁻¹ • l‖ ≤ 1
        rw [norm_smul, norm_inv, show ‖a‖ = r by rw [RCLike.norm_ofReal, abs_of_pos hr]]
        rw [inv_mul_eq_div, div_le_one hr]
        dsimp [r]
        linarith
      let p : DualBall 𝕜 E := ⟨WeakDual.toStrongDual.symm m, by
        rw [LinearEquiv.apply_symm_apply, Metric.mem_closedBall, dist_zero_right]
        exact hm⟩
      have he : @Continuous _ _ t' _ e := continuous_induced_dom
      have hp : @Continuous _ _ t' _ (fun x => eval x p) :=
        (continuous_apply p).comp he
      have hal : a • m = l := smul_inv_smul₀ ha l
      convert hp.const_mul a using 1
      ext x
      change l ((toWeakSpace 𝕜 E).symm x) = a * eval x p
      rw [← hal]
      rfl
    simpa only [induced_id] using (@continuous_iff_le_induced _ _ id t' t).mp hc

end WeakLindelofD
end OMA

open OMA.WeakLindelofD in
theorem OMA.solution : type_of% @OMA.S_mo_288615.main := by
  intro 𝕜 _ E _ _ _ hL N hN
  obtain ⟨B, hB⟩ := TopologicalSpace.exists_seq_basis 𝕜
  have : CompactSpace (DualBall 𝕜 E) :=
    isCompact_iff_compactSpace.mp (WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 E) 1)
  have hkev (x : WeakSpace 𝕜 E) : Continuous (eval x) :=
    (WeakBilin.eval_continuous (topDualPairing 𝕜 E) ((toWeakSpace 𝕜 E).symm x)).comp
      continuous_subtype_val
  apply exists_kernel N (codedSet eval B) hN
  intro A x hx
  obtain ⟨c, hc, hxc, hsub⟩ :=
    closure_code eval B hB eval_inducing eval_continuous hkev hx (hN x).2 (hN x).1
  exact ⟨c, hc, hxc, hsub⟩
