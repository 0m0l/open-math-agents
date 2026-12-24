/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @romechenko (upstream commit 1eb3e72fc442d3d869e0b25c6b4bb30c5fefc54d).
Proof from @bufoproover (PR #196544, commit 70368a6db1fb17afa28717322311a86cb9c3cdcb).
Source: https://github.com/bufoproover/open-math-agents/blob/70368a6db1fb17afa28717322311a86cb9c3cdcb/proofs/mo-343091.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_343091
open Set TopologicalSpace Topology Cardinal OMA.S_mo_343091
namespace OM343
abbrev ZD (X : Type*) [TopologicalSpace X] := IsTopologicalBasis {s : Set X | IsClopen s}
abbrev Cube (ι : Type) := ι → unitInterval
section
variable {ι : Type} [DecidableEq ι]
abbrev Ch (ι : Type) := Finset ι → (ι → ℕ) → ZMod 2

def move (i : ι) (a : ℕ) (x : ι → ℕ) : ι → ℕ := x + Pi.single i a

def bd (F : Ch ι) (s : Finset ι) (x : ι → ℕ) : ZMod 2 :=
  ∑ i ∈ s, (F (s.erase i) x + F (s.erase i) (move i 1 x))

lemma move_comm (i j : ι) (a b : ℕ) (x : ι → ℕ) :
    move i a (move j b x) = move j b (move i a x) := by unfold move; abel

lemma move_add (i : ι) (a b : ℕ) (x : ι → ℕ) :
    move i a (move i b x) = move i (b + a) x := by
  ext j
  by_cases h : j = i <;> simp [move, h, add_assoc]

lemma dbl (a : ZMod 2) : a + a = 0 := by
  rw [← two_mul]
  have h : (2 : ZMod 2) = 0 := by decide
  rw [h, zero_mul]

lemma erase_insert_ne {i a : ι} (t : Finset ι) (hne : a ≠ i) :
    (insert a t).erase i = insert a (t.erase i) := by
  ext j
  simp only [Finset.mem_erase, Finset.mem_insert]
  constructor <;> rintro ⟨_, rfl | _⟩ <;> aesop

lemma sum_symmetric_zero (A : ι → ι → ZMod 2) (hA : ∀ i j, A i j = A j i)
    (s : Finset ι) : ∑ i ∈ s, ∑ j ∈ s.erase i, A i j = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.erase_insert ha]
    have ht : ∑ i ∈ t, ∑ j ∈ (insert a t).erase i, A i j =
        ∑ i ∈ t, (A i a + ∑ j ∈ t.erase i, A i j) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hn : a ≠ i := by rintro rfl; exact ha hi
      rw [erase_insert_ne t hn, Finset.sum_insert (by simp [ha])]
    rw [ht, Finset.sum_add_distrib, ih, add_zero]
    simp_rw [hA a]
    exact dbl _

lemma bd_bd (F : Ch ι) (s : Finset ι) (x : ι → ℕ) : bd (bd F) s x = 0 := by
  let A := fun i j =>
    F ((s.erase i).erase j) x + F ((s.erase i).erase j) (move j 1 x) +
    (F ((s.erase i).erase j) (move i 1 x) + F ((s.erase i).erase j) (move j 1 (move i 1 x)))
  have hA : ∀ i j, A i j = A j i := by
    intro i j
    have h : (s.erase i).erase j = (s.erase j).erase i := by ext k; simp; tauto
    dsimp [A]
    rw [h, move_comm j i]
    abel
  simpa only [bd, ← Finset.sum_add_distrib, A] using sum_symmetric_zero A hA s

def co (f : ι → (ι → ℕ) → ZMod 2) : List ι → Ch ι
  | [] => fun _ _ => 1
  | i :: l => bd fun s x => f i x * co f l s x

lemma bd_co (f : ι → (ι → ℕ) → ZMod 2) (l : List ι) (s : Finset ι) (x : ι → ℕ) :
    bd (co f l) s x = 0 := by
  cases l with
  | nil => simp [bd, co, dbl]
  | cons i l => apply bd_bd

def Cell (s : Finset ι) (x y : ι → ℕ) : Prop :=
  ∀ j, x j ≤ y j ∧ y j ≤ x j + if j ∈ s then 1 else 0

lemma cell_self (s : Finset ι) (x : ι → ℕ) : Cell s x x := by
  intro j; split <;> omega

lemma cell_face {s : Finset ι} {x y : ι → ℕ} {i : ι} (hi : i ∈ s) (b : ℕ) (hb : b ≤ 1)
    (hy : Cell (s.erase i) (move i b x) y) : Cell s x y := by
  intro j
  specialize hy j
  by_cases e : j = i
  · subst j
    simp [move, hi] at *
    omega
  · simp [move, Finset.mem_erase, e] at hy
    exact hy

lemma co_zero {f : ι → (ι → ℕ) → ZMod 2} {l : List ι} {i : ι} (hi : i ∈ l)
    {x : ι → ℕ} {s : Finset ι} {c : ZMod 2} (hc : ∀ y, Cell s x y → f i y = c) :
    co f l s x = 0 := by
  induction l generalizing s x with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.mem_cons] at hi
    rcases hi with rfl | hi
    · have hn : co f (i :: l) s x = c * bd (co f l) s x := by
        rw [co]
        unfold bd
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have h0 := hc x (cell_self s x)
        have h1 := hc _ (cell_face hj 1 (by omega) (cell_self _ _))
        dsimp only
        rw [h0, h1, mul_add]
      rw [hn, bd_co, mul_zero]
    · rw [co]
      unfold bd
      apply Finset.sum_eq_zero
      intro j hj
      have h0 : co f l (s.erase j) x = 0 := by
        apply ih hi
        intro y hy
        apply hc
        apply cell_face hj 0 (by omega)
        simpa [move] using hy
      have h1 : co f l (s.erase j) (move j 1 x) = 0 :=
        ih hi fun y hy => hc y (cell_face hj 1 (by omega) hy)
      dsimp only
      rw [h0, h1]
      simp

def isum (p : ℕ) : List ι → ((ι → ℕ) → ZMod 2) → (ι → ℕ) → ZMod 2
  | [], f, x => f x
  | i :: l, f, x => ∑ a ∈ Finset.range p, isum p l f (move i a x)

lemma isum_add (p : ℕ) (l : List ι) (f g : (ι → ℕ) → ZMod 2) (x : ι → ℕ) :
    isum p l (fun y => f y + g y) x = isum p l f x + isum p l g x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => simp only [isum, ih, Finset.sum_add_distrib]

lemma isum_sum {β : Type*} (p : ℕ) (l : List ι) (s : Finset β)
    (f : β → (ι → ℕ) → ZMod 2) (x : ι → ℕ) :
    isum p l (fun y => ∑ j ∈ s, f j y) x = ∑ j ∈ s, isum p l (f j) x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    simp only [isum, ih]
    exact Finset.sum_comm

lemma isum_move (p : ℕ) (l : List ι) (f : (ι → ℕ) → ZMod 2) (i : ι) (a : ℕ) (x : ι → ℕ) :
    isum p l f (move i a x) = isum p l (fun y => f (move i a y)) x := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih =>
    simp only [isum]
    apply Finset.sum_congr rfl
    intro b _
    rw [move_comm j i, ih]

lemma isum_perm (p : ℕ) {l k : List ι} (h : l.Perm k) (f : (ι → ℕ) → ZMod 2) (x : ι → ℕ) :
    isum p l f x = isum p k f x := by
  induction h generalizing x with
  | nil => rfl
  | cons i h ih => simp only [isum, ih]
  | swap i j l =>
    simp only [isum]
    rw [Finset.sum_comm]
    simp_rw [move_comm i j]
  | trans h₁ h₂ ih₁ ih₂ => exact (ih₁ _).trans (ih₂ _)

lemma isum_telescope (p : ℕ) (l : List ι) (i : ι) (f : (ι → ℕ) → ZMod 2) (x : ι → ℕ) :
    isum p (i :: l) (fun y => f y + f (move i 1 y)) x =
      isum p l f x + isum p l f (move i p x) := by
  have h (n : ℕ) (g : ℕ → ZMod 2) : (∑ a ∈ Finset.range n, (g a + g (a + 1))) = g 0 + g n := by
    induction n with
    | zero => simp [dbl]
    | succ n ih => rw [Finset.sum_range_succ, ih, ← add_assoc, add_assoc (g 0), dbl, add_zero]
  simp only [isum, isum_add, ← isum_move, move_add]
  rw [h (g := fun a => isum p l f (move i a x))]
  simp [move]

lemma isum_congr {f g : (ι → ℕ) → ZMod 2} {l : List ι} {p : ℕ} {x : ι → ℕ}
    (hl : l.Nodup) (h : ∀ y, (∀ j, if j ∈ l then x j ≤ y j ∧ y j < x j + p else y j = x j) → f y = g y) :
    isum p l f x = isum p l g x := by
  induction l generalizing x with
  | nil =>
    apply h
    simp
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    simp only [isum]
    apply Finset.sum_congr rfl
    intro a ha
    apply ih hl.2
    intro y hy
    apply h
    intro j
    specialize hy j
    by_cases e : j = i
    · subst j
      simp [hl.1, move] at hy
      simp [List.mem_cons, hy, Finset.mem_range.mp ha]
    · simpa [e, List.mem_cons, move] using hy

lemma isum_zero (p : ℕ) (l : List ι) (x : ι → ℕ) : isum p l (fun _ => 0) x = 0 := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => simp [isum, ih]

lemma isum_co (p : ℕ) (f : ι → (ι → ℕ) → ZMod 2)
    (h0 : ∀ i x, x i = 0 → f i x = 0) (h1 : ∀ i x, x i = p → f i x = 1)
    (l : List ι) (hl : l.Nodup) (x : ι → ℕ) (hx : ∀ i ∈ l, x i = 0) :
    isum p l (co f l l.toFinset) x = 1 := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    have ha := (List.nodup_cons.mp hl).1
    have hnl := (List.nodup_cons.mp hl).2
    let g := fun j y => f a y * co f l ((a :: l).toFinset.erase j) y
    change isum p (a :: l) (fun y => ∑ j ∈ (a :: l).toFinset, (g j y + g j (move j 1 y))) x = 1
    rw [isum_sum]
    have term (j : ι) (hj : j ∈ (a :: l).toFinset) :
        isum p (a :: l) (fun y => g j y + g j (move j 1 y)) x =
          isum p ((a :: l).erase j) (g j) x + isum p ((a :: l).erase j) (g j) (move j p x) := by
      have hj' : j ∈ a :: l := List.mem_toFinset.mp hj
      exact (isum_perm p (List.perm_cons_erase hj') (fun y => g j y + g j (move j 1 y)) x).trans
        (isum_telescope p ((a :: l).erase j) j (g j) x)
    rw [Finset.sum_congr rfl term, Finset.sum_eq_single a]
    · have hle : (a :: l).erase a = l := by simp
      have hse : (a :: l).toFinset.erase a = l.toFinset := by simp [ha]
      rw [hle]
      have g0 : isum p l (g a) x = 0 := by
        rw [← isum_zero p l x]
        apply isum_congr hnl
        intro y hy
        have hy0 : y a = 0 := by simpa [ha, hx a (by simp)] using hy a
        simp [g, h0 a y hy0]
      have g1 : isum p l (g a) (move a p x) = isum p l (co f l l.toFinset) (move a p x) := by
        apply isum_congr hnl
        intro y hy
        have hy1 : y a = p := by simpa [ha, hx a (by simp), move] using hy a
        dsimp only [g]
        rw [h1 a y hy1, one_mul, hse]
      rw [g0, g1, zero_add]
      apply ih hnl
      intro i hi
      have hia : i ≠ a := by rintro rfl; exact ha hi
      simp [move, hia, hx i (by simp [hi])]
    · intro j hj hja
      have hjl : j ∈ l := by simpa [hja] using hj
      have hn := hl.erase j
      have hf (b : ℕ) (c : ZMod 2) (hc : ∀ y, y j = b → f j y = c) :
          isum p ((a :: l).erase j) (g j) (move j b x) = 0 := by
        rw [← isum_zero p ((a :: l).erase j) (move j b x)]
        apply isum_congr hn
        intro y hy
        have hyb : y j = b := by
          have hjn : j ∉ (a :: l).erase j := by simp [List.Nodup.mem_erase_iff hl]
          simpa [hjn, move, hx j (List.mem_toFinset.mp hj)] using hy j
        have hh : co f l ((a :: l).toFinset.erase j) y = 0 := by
          apply co_zero hjl (c := c)
          intro v hv
          apply hc
          have hvj := hv j
          simp [hyb] at hvj
          omega
        dsimp only [g]
        rw [hh, mul_zero]
      have z := hf 0 0 (h0 j)
      have o := hf p 1 (h1 j)
      simp [move] at z
      rw [z, o, zero_add]
    · simp

lemma grid [Fintype ι] (p : ℕ) (f : ι → (ι → ℕ) → ZMod 2)
      (h0 : ∀ i x, x i = 0 → f i x = 0) (h1 : ∀ i x, x i = p → f i x = 1) :
      ∃ x, (∀ i, x i < p) ∧ ∀ i (c : ZMod 2), ∃ y, Cell Finset.univ x y ∧ f i y ≠ c := by
  classical
  let l : List ι := Finset.univ.toList
  have hml (i : ι) : i ∈ l := by simp [l]
  have hl : l.Nodup := Finset.nodup_toList _
  have hlf : l.toFinset = Finset.univ := by ext i; simp [hml i]
  have h := isum_co p f h0 h1 l hl 0 (by simp)
  by_contra! hc
  have he : isum p l (co f l l.toFinset) 0 = 0 := by
    rw [← isum_zero p l 0]
    apply isum_congr hl
    intro x hx
    obtain ⟨i,c,hc'⟩ := hc x (fun j => by simpa [hml j] using hx j)
    apply co_zero (hml i) (c := c)
    simpa [hlf] using hc'
  exact zero_ne_one (he.symm.trans h)
end

lemma lift_clopen {X : Type} [MetricSpace X] {S : Set X} {A : Set S} (hA : IsClopen A) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
      Subtype.val ⁻¹' U = A ∧ Subtype.val ⁻¹' V = Aᶜ := by
  let B : Set X := Subtype.val '' A
  let D : Set X := Subtype.val '' Aᶜ
  have Bpre : Subtype.val ⁻¹' B = A := preimage_image_eq _ Subtype.val_injective
  have Dpre : Subtype.val ⁻¹' D = Aᶜ := preimage_image_eq _ Subtype.val_injective
  have Bcl : Subtype.val ⁻¹' closure B = A := by rw [← Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, hA.isClosed.closure_eq]
  have Dcl : Subtype.val ⁻¹' closure D = Aᶜ := by rw [← Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, hA.compl.isClosed.closure_eq]
  let U := {x | Metric.infEDist x B < Metric.infEDist x D}
  let V := {x | Metric.infEDist x D < Metric.infEDist x B}
  have ho (E F : Set X) : IsOpen {x | Metric.infEDist x E < Metric.infEDist x F} :=
    isOpen_lt (Metric.continuous_infEDist (s := E)) (Metric.continuous_infEDist (s := F))
  have hj : Disjoint U V := by
    apply Set.disjoint_left.2
    intro x hu hv
    change Metric.infEDist x B < Metric.infEDist x D at hu
    change Metric.infEDist x D < Metric.infEDist x B at hv
    exact lt_asymm hu hv
  have hB : A ⊆ Subtype.val ⁻¹' U := by
    intro x hx
    have xB : (x : X) ∈ B := by change x ∈ Subtype.val ⁻¹' B; rwa [Bpre]
    have xD : (x : X) ∉ closure D := by change x ∉ Subtype.val ⁻¹' closure D; simpa [Dcl] using hx
    change Metric.infEDist (x : X) B < Metric.infEDist (x : X) D
    rw [Metric.infEDist_zero_of_mem xB]
    exact Metric.infEDist_pos_iff_notMem_closure.mpr xD
  have hD : Aᶜ ⊆ Subtype.val ⁻¹' V := by
    intro x hx
    have xD : (x : X) ∈ D := by change x ∈ Subtype.val ⁻¹' D; rwa [Dpre]
    have xB : (x : X) ∉ closure B := by change x ∉ Subtype.val ⁻¹' closure B; simpa [Bcl] using hx
    change Metric.infEDist (x : X) D < Metric.infEDist (x : X) B
    rw [Metric.infEDist_zero_of_mem xD]
    exact Metric.infEDist_pos_iff_notMem_closure.mpr xB
  refine ⟨U,V,ho B D, ho D B, hj, Subset.antisymm ?_ hB, Subset.antisymm ?_ hD⟩
  · intro x hx
    by_contra h
    exact Set.disjoint_left.mp hj hx (hD h)
  · intro x hx h
    exact Set.disjoint_left.mp hj (hB h) hx

lemma clopen_between {X : Type} [MetricSpace X] [SecondCountableTopology X] (hz : ZD X)
    {L R : Set X} (hL : IsClosed L) (hR : IsClosed R) (hd : Disjoint L R) :
    ∃ W : Set X, IsClopen W ∧ L ⊆ W ∧ Disjoint W R := by
  classical
  have hcc : ∀ x : X, ∃ C : Set X, IsClopen C ∧ x ∈ C ∧ (Disjoint C L ∨ Disjoint C R) := by
    intro x
    by_cases hx : x ∈ L
    · have hrx : x ∈ Rᶜ := fun h => Set.disjoint_left.mp hd hx h
      obtain ⟨C, hC, hc, hs⟩ := hz.exists_subset_of_mem_open hrx hR.isOpen_compl
      exact ⟨C, hC, hc, Or.inr (Set.disjoint_left.2 fun _ h₁ h₂ => hs h₁ h₂)⟩
    · obtain ⟨C, hC, hc, hs⟩ := hz.exists_subset_of_mem_open hx hL.isOpen_compl
      exact ⟨C, hC, hc, Or.inl (Set.disjoint_left.2 fun _ h₁ h₂ => hs h₁ h₂)⟩
  choose C hC memC sideC using hcc
  obtain ⟨T, hTc, hTu⟩ := (isLindelof_univ : IsLindelof (univ : Set X)).elim_countable_subcover C
    (fun x => (hC x).isOpen) (fun x _ => mem_iUnion.2 ⟨x, memC x⟩)
  let := hTc.toEncodable
  let D (n : ℕ) : Set X := (Encodable.decode (α := T) n).elim ∅ (fun x => C x)
  have hD (n : ℕ) : IsClopen (D n) ∧ (Disjoint (D n) L ∨ Disjoint (D n) R) := by
    unfold D
    cases Encodable.decode (α := T) n with
    | none => exact ⟨isClopen_empty, Or.inl (by simp)⟩
    | some x => exact ⟨hC x, sideC x⟩
  have hex (x : X) : ∃ n, x ∈ D n := by
    obtain ⟨t, ht, hx⟩ := mem_iUnion₂.mp (hTu (mem_univ x))
    refine ⟨Encodable.encode (⟨t,ht⟩ : T), ?_⟩
    simpa [D] using hx
  let E (n : ℕ) : Set X := D n \ ⋃ k ∈ Finset.range n, D k
  have hE (n : ℕ) : IsClopen (E n) := (hD n).1.diff ((Finset.range n).finite_toSet.isClopen_biUnion fun k _ => (hD k).1)
  have hEx (x : X) : x ∈ E (Nat.find (hex x)) := by
    refine ⟨Nat.find_spec (hex x), ?_⟩
    rintro hm
    obtain ⟨k, hk, hx⟩ := mem_iUnion₂.mp hm
    exact (Nat.not_lt_of_ge (Nat.find_min' (hex x) hx)) (Finset.mem_range.mp hk)
  have huniq {x : X} {n : ℕ} (hx : x ∈ E n) : n = Nat.find (hex x) := by
    apply le_antisymm _ (Nat.find_min' (hex x) hx.1)
    by_contra! hn
    exact hx.2 (mem_iUnion₂.mpr ⟨_, Finset.mem_range.mpr hn, Nat.find_spec (hex x)⟩)
  let W := ⋃ n ∈ {n | Disjoint (D n) R}, E n
  refine ⟨W, ⟨?_, isOpen_biUnion (fun n _ => (hE n).isOpen)⟩, ?_, ?_⟩
  · have he : Wᶜ = ⋃ n ∈ {n | ¬Disjoint (D n) R}, E n := by
      ext x
      simp only [W, mem_compl_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
      constructor
      · intro h
        refine ⟨_, ?_, hEx x⟩
        exact fun hd => h ⟨_, hd, hEx x⟩
      · rintro ⟨n, hn, hx⟩ ⟨m, hm, hy⟩
        exact hn (by rw [huniq hx, ← huniq hy]; exact hm)
    rw [← isOpen_compl_iff, he]
    exact isOpen_biUnion fun n _ => (hE n).isOpen
  · intro x hx
    refine mem_iUnion₂.mpr ⟨_, ?_, hEx x⟩
    rcases (hD (Nat.find (hex x))).2 with h | h
    · exact False.elim (Set.disjoint_left.mp h (hEx x).1 hx)
    · exact h
  · refine Set.disjoint_left.2 ?_
    intro x hx hxR
    obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.mp hx
    exact Set.disjoint_left.mp hn hxn.1 hxR

lemma sepCube {ι : Type} [Fintype ι] [DecidableEq ι] (S : Set (Cube ι)) (i : ι) (hS : ZD S) :
    ∃ U V : Set (Cube ι), IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ S ⊆ U ∪ V ∧
       {x | x i = 0} ⊆ U ∧ {x | x i = 1} ⊆ V := by
  have hco : Continuous (fun x : Cube ι => (x i : ℝ)) := continuous_subtype_val.comp (continuous_apply i)
  let L : Set S := {y | (y.val i : ℝ) ≤ 1/3}
  let R : Set S := {y | (2/3 : ℝ) ≤ y.val i}
  obtain ⟨W, hW, hWL, hWR⟩ := clopen_between hS (isClosed_le (hco.comp continuous_subtype_val) continuous_const)
    (isClosed_le continuous_const (hco.comp continuous_subtype_val))
    (Set.disjoint_left.mpr (fun x (hx : x ∈ L) (hy : x ∈ R) => by change (x.val i : ℝ) ≤ 1/3 at hx; change (2/3 : ℝ) ≤ x.val i at hy; linarith))
  obtain ⟨U, V, hu, hv, hd, huw, hvw⟩ := lift_clopen hW
  let low : Set (Cube ι) := {x | (x i : ℝ) < 1/6}
  let high : Set (Cube ι) := {x | (5/6 : ℝ) < x i}
  let U' := (U ∩ {x | (x i : ℝ) < 5/6}) ∪ low
  let V' := (V ∩ {x | (1/6 : ℝ) < x i}) ∪ high
  refine ⟨U',V', (hu.inter (isOpen_lt hco continuous_const)).union (isOpen_lt hco continuous_const),
    (hv.inter (isOpen_lt continuous_const hco)).union (isOpen_lt continuous_const hco), ?_, ?_, ?_, ?_⟩
  · apply Set.disjoint_left.mpr
    intro x hx hy
    rcases hx with ⟨hx, hx'⟩ | hx <;> rcases hy with ⟨hy, hy'⟩ | hy
    · exact Set.disjoint_left.mp hd hx hy
    · exact lt_asymm (show (x i : ℝ) < 5/6 from hx') (show (5/6 : ℝ) < x i from hy)
    · exact lt_asymm (show (x i : ℝ) < 1/6 from hx) (show (1/6 : ℝ) < x i from hy')
    · have ht : (x i : ℝ) < 1/6 := hx
      have ht' : (5/6 : ℝ) < x i := hy
      linarith
  · intro x hx
    let y : S := ⟨x,hx⟩
    by_cases hw : y ∈ W
    · have hnr : y ∉ R := fun hy => Set.disjoint_left.mp hWR hw hy
      change ¬ (2/3 : ℝ) ≤ x i at hnr
      refine Or.inl (Or.inl ⟨?_, ?_⟩)
      · change y ∈ Subtype.val ⁻¹' U; rwa [huw]
      · change (x i : ℝ) < 5/6; linarith [lt_of_not_ge hnr]
    · have hnl : y ∉ L := fun hy => hw (hWL hy)
      change ¬ (x i : ℝ) ≤ 1/3 at hnl
      refine Or.inr (Or.inl ⟨?_, ?_⟩)
      · change y ∈ Subtype.val ⁻¹' V; rw [hvw]; exact hw
      · change (1/6 : ℝ) < x i; linarith [lt_of_not_ge hnl]
  · intro x hx
    right
    change x i = 0 at hx
    change (x i : ℝ) < 1/6
    rw [hx]; norm_num
  · intro x hx
    right
    change x i = 1 at hx
    change (5/6 : ℝ) < x i
    rw [hx]; norm_num

lemma noCover {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : ι → Set (Cube ι)) (hA : ∀ i, ZD (A i)) : ∃ x, ∀ i, x ∉ A i := by
  classical
  by_contra! h
  choose U V hU hV hdisj hsub hL hR using fun i => sepCube (A i) i (hA i)
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set (Cube ι)))
    (c := Sum.elim U V) isCompact_univ
    (fun i => by cases i with | inl i => exact hU i | inr i => exact hV i)
    (fun x _ => by
      obtain ⟨i, hi⟩ := h x
      rcases hsub i hi with hxi | hxi
      · exact mem_iUnion.mpr ⟨Sum.inl i, hxi⟩
      · exact mem_iUnion.mpr ⟨Sum.inr i, hxi⟩)
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  let p : ℕ := k + 1
  have hp : (0 : ℝ) < p := by dsimp [p]; positivity
  have hp' : 1 / (p : ℝ) < δ := by
    have hkp : (k : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.le_succ k
    have hh := (div_lt_iff₀ hδ).mp (hk.trans_le hkp)
    apply (div_lt_iff₀ hp).mpr
    linarith
  let vertex (x : ι → ℕ) (i : ι) : unitInterval :=
    ⟨(min (x i) p : ℕ) / (p : ℝ), div_nonneg (Nat.cast_nonneg _) hp.le,
      (div_le_one hp).mpr (Nat.cast_le.mpr (min_le_right _ _))⟩
  let f (i : ι) (x : ι → ℕ) : ZMod 2 := if vertex x ∈ V i then 1 else 0
  have h0 (i : ι) (x : ι → ℕ) (hx : x i = 0) : f i x = 0 := by
    have hxi : vertex x i = 0 := by ext; simp [vertex, hx]
    exact if_neg (fun h => Set.disjoint_left.mp (hdisj i) (hL i hxi) h)
  have h1 (i : ι) (x : ι → ℕ) (hx : x i = p) : f i x = 1 := by
    have hxi : vertex x i = 1 := by ext; simp [vertex, hx, hp.ne']
    exact if_pos (hR i hxi)
  obtain ⟨x, hx, hF⟩ := grid p f h0 h1
  obtain ⟨I, hI⟩ := hball (vertex x) (mem_univ _)
  have hyball (y : ι → ℕ) (hy : Cell Finset.univ x y) : vertex y ∈ Metric.ball (vertex x) δ := by
    apply (dist_pi_lt_iff hδ).2
    intro i
    have hxy := hy i
    simp only [Finset.mem_univ, if_true] at hxy
    have hpy : y i ≤ p := by specialize hx i; omega
    change |(min (y i) p : ℕ) / (p : ℝ) - (min (x i) p : ℕ) / (p : ℝ)| < δ
    rw [min_eq_left hpy, min_eq_left (hx i).le, ← sub_div, abs_of_nonneg (by exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hxy.1)) hp.le)]
    apply lt_of_le_of_lt _ hp'
    apply div_le_div_of_nonneg_right _ hp.le
    have hh : (y i : ℝ) ≤ (x i : ℝ) + 1 := by exact_mod_cast hxy.2
    linarith
  cases I with
  | inl i =>
    obtain ⟨y, hy, hne⟩ := hF i 0
    exact hne (if_neg (fun hh => Set.disjoint_left.mp (hdisj i) (hI (hyball y hy)) hh))
  | inr i =>
    obtain ⟨y, hy, hne⟩ := hF i 1
    exact hne (if_pos (hI (hyball y hy)))

lemma enlarge {X : Type} [MetricSpace X] [SecondCountableTopology X] {S : Set X} (hS : ZD S) :
    ∃ G : Set X, IsGδ G ∧ ZD G ∧ S ⊆ G := by
  classical
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hc (n : ℕ) (x : S) : ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
      U ⊆ Metric.ball (x : X) (r n) ∧ (x : X) ∈ U ∧ S ⊆ U ∪ V := by
    obtain ⟨W, hW, hxW, hsub⟩ := hS.exists_subset_of_mem_open
      (show x ∈ Subtype.val ⁻¹' Metric.ball (x : X) (r n) from Metric.mem_ball_self (hr n))
      (Metric.isOpen_ball.preimage continuous_subtype_val)
    obtain ⟨U,V,hU,hV,hUV,hu,hv⟩ := lift_clopen hW
    refine ⟨U ∩ Metric.ball (x : X) (r n), V,hU.inter Metric.isOpen_ball,hV,hUV.mono_left inter_subset_left,
      inter_subset_right, ⟨?_,Metric.mem_ball_self (hr n)⟩,?_⟩
    · change x ∈ Subtype.val ⁻¹' U; rwa [hu]
    · intro y hy
      by_cases hw : (⟨y,hy⟩ : S) ∈ W
      · refine Or.inl ⟨?_,hsub hw⟩
        change (⟨y,hy⟩ : S) ∈ Subtype.val ⁻¹' U; rwa [hu]
      · right
        change (⟨y,hy⟩ : S) ∈ Subtype.val ⁻¹' V
        rw [hv]; exact hw
  choose U V hU hV hd hs hx hsub using hc
  have hLS : IsLindelof S := by
    convert (isLindelof_univ : IsLindelof (univ : Set S)).image (f := Subtype.val) continuous_subtype_val
    simp
  have hcount (n : ℕ) : ∃ T : Set S, T.Countable ∧ S ⊆ ⋃ x ∈ T, U n x := by
    apply hLS.elim_countable_subcover (U n) (hU n)
    intro x hxS
    exact mem_iUnion.mpr ⟨⟨x,hxS⟩, hx n ⟨x,hxS⟩⟩
  choose T hT hTU using hcount
  have (n : ℕ) : Countable (T n) := (hT n).to_subtype
  let G := (⋂ n, ⋃ x ∈ T n, U n x) ∩ ⋂ n, ⋂ x : T n, U n x ∪ V n x
  refine ⟨G, (IsGδ.iInter fun n => (isOpen_biUnion fun x _ => hU n x).isGδ).inter
    (IsGδ.iInter fun n => IsGδ.iInter fun x : T n => ((hU n x).union (hV n x)).isGδ), ?_, ?_⟩
  · apply isTopologicalBasis_of_isOpen_of_nhds
    · exact fun _ h => h.isOpen
    · intro z W hz hW
      obtain ⟨O,hO,rfl⟩ := isOpen_induced_iff.mp hW
      obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp hO (z : X) hz
      obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
      have hdia : 2 * r n < ε := by
        have nn : (0 : ℝ) < n + 1 := by positivity
        have hh : 2 / ε < (n : ℝ) + 1 := lt_trans hn (by linarith)
        have hh' := (div_lt_iff₀ hε).mp hh
        dsimp [r]
        rw [mul_one_div, div_lt_iff₀ nn]
        linarith
      obtain ⟨x, hxt, hxu⟩ := mem_iUnion₂.mp (mem_iInter.mp z.2.1 n)
      refine ⟨Subtype.val ⁻¹' U n x, ⟨?_, (hU n x).preimage continuous_subtype_val⟩, hxu, ?_⟩
      · apply isOpen_compl_iff.mp
        have heq : (Subtype.val ⁻¹' U n x : Set G)ᶜ = Subtype.val ⁻¹' V n x := by
          ext y
          have hy := mem_iInter.mp (mem_iInter.mp y.2.2 n) (⟨x,hxt⟩ : T n)
          change ¬ (y : X) ∈ U n x ↔ (y : X) ∈ V n x
          exact ⟨fun h => hy.resolve_left h, fun h k => Set.disjoint_left.mp (hd n x) k h⟩
        rw [heq]; exact (hV n x).preimage continuous_subtype_val
      · intro y hy
        apply he
        change dist (y : X) (z : X) < ε
        exact (dist_triangle_right (y : X) (z : X) (x : X)).trans_lt (by
          have a := Metric.mem_ball.mp (hs n x hy)
          have b := Metric.mem_ball.mp (hs n x hxu)
          linarith)
  · intro x hx
    exact ⟨mem_iInter.mpr fun n => hTU n hx, mem_iInter.mpr fun n => mem_iInter.mpr fun y => hsub n y hx⟩

abbrev Bas (X : Type) [TopologicalSpace X] [SecondCountableTopology X] := ↥(countableBasis X)
def decode {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    (code : Set (ℕ × Bas X)) : Set X := ⋂ n, ⋃ B : Bas X, ⋃ (_ : (n,B) ∈ code), B.val
abbrev Cand (X : Type) [TopologicalSpace X] [SecondCountableTopology X] := {s : Set (ℕ × Bas X) // ZD (decode s)}
abbrev Test := Set.Ioo (0 : ℝ) 1

lemma decode_surj {X : Type} [TopologicalSpace X] [SecondCountableTopology X] {G : Set X} (hG : IsGδ G) (hZ : ZD G) :
    ∃ c : Cand X, decode c.val = G := by
  obtain ⟨U, hU, hGU⟩ := hG.eq_iInter_nat
  let code : Set (ℕ × Bas X) := {p | p.2.val ⊆ U p.1}
  have he : decode code = G := by
    ext x
    rw [hGU]
    simp only [decode, mem_iInter, mem_iUnion]
    apply forall_congr'
    intro n
    constructor
    · rintro ⟨b,hb,hx⟩
      exact hb hx
    · intro hx
      obtain ⟨B,hB,hxb,hBU⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hx (hU n)
      exact ⟨⟨B,hB⟩,hBU,hxb⟩
  exact ⟨⟨code, he.symm ▸ hZ⟩, he⟩

lemma code_inject {X : Type} [TopologicalSpace X] [SecondCountableTopology X] :
    Nonempty (Cand X ↪ Test) := by
  apply (Cardinal.le_def _ _).mp
  rw [Cardinal.mk_Ioo_real zero_lt_one]
  have : Countable (Bas X) := (countable_countableBasis X).to_subtype
  have h : Cardinal.mk (ℕ × Bas X) ≤ Cardinal.mk ℕ := by rw [Cardinal.mk_nat]; exact Cardinal.mk_le_aleph0_iff.mpr inferInstance
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp h
  apply (Cardinal.mk_subtype_le _).trans
  calc
    #(Set (ℕ × Bas X)) ≤ #(Set ℕ) := Cardinal.mk_le_of_injective e.injective.image_injective
    _ = 𝔠 := by simp [Cardinal.mk_set]

lemma embedding_zd {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : IsEmbedding f) (hY : ZD Y) : ZD X := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · exact fun _ h => h.isOpen
  · intro x U hx hu
    obtain ⟨V,hV,rfl⟩ := hf.isInducing.isOpen_iff.mp hu
    obtain ⟨W,hW,hxW,hWV⟩ := hY.exists_subset_of_mem_open hx hV
    exact ⟨f ⁻¹' W, hW.preimage hf.continuous, hxW, preimage_mono hWV⟩

lemma preimage_zd {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : IsEmbedding f) {A : Set Y} (hA : ZD A) : ZD (f ⁻¹' A : Set X) := by
  let g : (f ⁻¹' A : Set X) → A := fun x => ⟨f x, x.2⟩
  have hg : IsEmbedding (Subtype.val ∘ g : (f ⁻¹' A : Set X) → Y) := hf.comp IsEmbedding.subtypeVal
  apply embedding_zd (f := g) _ hA
  refine ⟨⟨?_⟩, fun a b he => hg.injective (congrArg Subtype.val he)⟩
  change _ = TopologicalSpace.induced g (TopologicalSpace.induced Subtype.val _)
  rw [induced_compose]
  exact hg.isInducing.eq_induced

lemma range_zd {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : IsEmbedding f) (hX : ZD X) : ZD (range f) := by
  exact embedding_zd (f := hf.toHomeomorph.symm) hf.toHomeomorph.symm.isEmbedding hX

lemma empty_zd {X : Type*} [TopologicalSpace X] : ZD (∅ : Set X) := by
  apply isTopologicalBasis_of_isOpen_of_nhds (fun _ h => h.isOpen)
  intro x
  exact x.2.elim

lemma all_blocks (X : Type) [MetricSpace X] [SecondCountableTopology X] :
    ∃ blocked : Test → Set X, (∀ t, ZD (blocked t)) ∧ (∀ S : Set X, ZD S → ∃ t, S ⊆ blocked t) := by
  classical
  obtain ⟨e⟩ := code_inject (X := X)
  let blocked (t : Test) : Set X := if h : ∃ c, e c = t then decode (Classical.choose h).val else ∅
  refine ⟨blocked, ?_, ?_⟩
  · intro t
    by_cases h : ∃ c, e c = t
    · rw [show blocked t = decode (Classical.choose h).val from dif_pos h]
      exact (Classical.choose h).2
    · rw [show blocked t = ∅ from dif_neg h]
      exact empty_zd
  · intro S hS
    obtain ⟨G,hG,hZ,hSG⟩ := enlarge hS
    obtain ⟨c,hc⟩ := decode_surj hG hZ
    have he : ∃ d, e d = e c := ⟨c,rfl⟩
    have hd : Classical.choose he = c := e.injective (Classical.choose_spec he)
    refine ⟨e c, ?_⟩
    rw [show blocked (e c) = decode (Classical.choose he).val from dif_pos he, hd, hc]
    exact hSG

abbrev Ix (n : ℕ) := Fin n × Fin n × Fin n
abbrev Row (n : ℕ) := Fin n → ℝ
abbrev Table (n : ℕ) := Fin n → Row n
abbrev Key (n : ℕ) := Cube (Ix n) × Table n
structure Tile (n : ℕ) where
  key : Key n
  row : Row n

noncomputable def tileDist {n : ℕ} (x y : Tile n) : ℝ :=
  Real.sqrt (dist x.row y.row ^ 2 + dist x.key y.key)

lemma tileSq {n : ℕ} (x y : Tile n) : tileDist x y ^ 2 = dist x.row y.row ^ 2 + dist x.key y.key :=
  Real.sq_sqrt (by positivity)
lemma tileNonneg {n : ℕ} (x y : Tile n) : 0 ≤ tileDist x y := Real.sqrt_nonneg _
lemma rowLe {n : ℕ} (x y : Tile n) : dist x.row y.row ≤ tileDist x y := by
  apply (sq_le_sq₀ dist_nonneg (tileNonneg _ _)).mp
  rw [tileSq]
  linarith [dist_nonneg (x := x.key) (y := y.key)]
lemma rowLt {n : ℕ} {x y : Tile n} (h : x.key ≠ y.key) : dist x.row y.row < tileDist x y := by
  apply (sq_lt_sq₀ dist_nonneg (tileNonneg _ _)).mp
  rw [tileSq]
  linarith [dist_pos.mpr h]
lemma tileKeySame {n : ℕ} {x y : Tile n} (h : x.key = y.key) : tileDist x y = dist x.row y.row := by
  simp [tileDist, h, Real.sqrt_sq dist_nonneg]
lemma tileEq {n : ℕ} {x y : Tile n} (h : tileDist x y = 0) : x = y := by
  have hr : x.row = y.row := eq_of_dist_eq_zero (le_antisymm (h ▸ rowLe x y) dist_nonneg)
  have hk : x.key = y.key := by
    by_contra hn
    have := rowLt hn
    rw [h, hr, dist_self] at this
    exact (lt_irrefl _ this)
  cases x; cases y; cases hk; cases hr; rfl

lemma square_triangle {n : ℕ} (x y z : Tile n) :
    tileDist x z ^ 2 ≤ (tileDist x y + tileDist y z)^2 -
      2 * (tileDist x y * tileDist y z - dist x.row y.row * dist y.row z.row) := by
  have h := (sq_le_sq₀ dist_nonneg (add_nonneg dist_nonneg dist_nonneg)).2 (dist_triangle x.row y.row z.row)
  rw [tileSq x z]
  nlinarith [tileSq x y, tileSq y z, dist_triangle x.key y.key z.key]

noncomputable instance (n : ℕ) : MetricSpace (Tile n) where
  dist := tileDist
  dist_self := by intro x; simp [tileDist]
  dist_comm := by intro x y; simp [tileDist, dist_comm]
  dist_triangle := by
    intro x y z
    apply (sq_le_sq₀ (tileNonneg _ _) (add_nonneg (tileNonneg _ _) (tileNonneg _ _))).mp
    have h := mul_le_mul (rowLe x y) (rowLe y z) dist_nonneg (tileNonneg _ _)
    linarith [square_triangle x y z]
  eq_of_dist_eq_zero := tileEq

lemma tileRigid {n : ℕ} {x y z : Tile n} (hxy : x ≠ y) (hyz : y ≠ z)
    (he : dist x z = dist x y + dist y z) : x.key = y.key ∧ y.key = z.key := by
  change tileDist x z = tileDist x y + tileDist y z at he
  have hs := square_triangle x y z
  rw [he] at hs
  have ha : 0 < tileDist x y := lt_of_le_of_ne (tileNonneg _ _) (fun hh => hxy (tileEq hh.symm))
  have hb : 0 < tileDist y z := lt_of_le_of_ne (tileNonneg _ _) (fun hh => hyz (tileEq hh.symm))
  constructor
  · by_contra hn
    have h := (mul_le_mul_of_nonneg_left (rowLe y z) (dist_nonneg (x := x.row) (y := y.row))).trans_lt
      (mul_lt_mul_of_pos_right (rowLt hn) hb)
    linarith
  · by_contra hn
    have h := (mul_le_mul_of_nonneg_right (rowLe x y) (dist_nonneg (x := y.row) (y := z.row))).trans_lt
      (mul_lt_mul_of_pos_left (rowLt hn) ha)
    linarith

lemma mk_cont (n : ℕ) : Continuous (fun p : Key n × Row n => Tile.mk p.1 p.2) := by
  apply Metric.continuous_iff.2
  intro p ε hε
  refine ⟨min (ε/2) (ε^2/4), lt_min (by positivity) (by positivity), ?_⟩
  intro q hq
  rw [Prod.dist_eq, max_lt_iff] at hq
  have h1 := hq.2.trans_le (min_le_left _ _)
  have h2 := hq.1.trans_le (min_le_right _ _)
  change tileDist (Tile.mk q.1 q.2) (Tile.mk p.1 p.2) < ε
  apply (sq_lt_sq₀ (tileNonneg _ _) hε.le).mp
  rw [tileSq]
  dsimp only
  have h3 := (sq_lt_sq₀ dist_nonneg (by positivity : 0 ≤ ε/2)).2 h1
  nlinarith

instance (n : ℕ) : SeparableSpace (Tile n) := by
  have hs : Function.Surjective (fun p : Key n × Row n => Tile.mk p.1 p.2) := by
    rintro ⟨k,r⟩
    exact ⟨(k,r), rfl⟩
  exact hs.denseRange.separableSpace (mk_cont n)

def putTile {n : ℕ} (p : Key n) (i : Fin n) : Tile n := ⟨p, p.2 i⟩
lemma putTileEmb {n : ℕ} (m : Table n) (i : Fin n) : IsEmbedding (fun a : Cube (Ix n) => putTile (a,m) i) := by
  have hc : Continuous (fun a : Cube (Ix n) => putTile (a,m) i) :=
    (mk_cont n).comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)
  apply (hc.isClosedEmbedding ?_).isEmbedding
  intro a b he
  exact congrArg (fun x : Tile n => x.key.1) he

section
variable {E : ℕ → Type} [∀ n, MetricSpace (E n)] (base : ∀ n, E n)
noncomputable def joinDist (x y : Σ n, E n) : ℝ :=
  if h : x.1 = y.1 then dist x.2 (h.symm ▸ y.2) else 2 + dist x.2 (base x.1) + dist y.2 (base y.1)
lemma joinSame (n : ℕ) (x y : E n) : joinDist base (Sigma.mk n x) (Sigma.mk n y) = dist x y := by simp [joinDist]
lemma joinNe {n m : ℕ} (h : n ≠ m) (x : E n) (y : E m) : joinDist base (Sigma.mk n x) (Sigma.mk m y) =
    2 + dist x (base n) + dist y (base m) := by simp [joinDist,h]
noncomputable abbrev joinMetric : MetricSpace (Σ n, E n) where
  dist := joinDist base
  dist_self := by rintro ⟨i,x⟩; simp [joinDist]
  dist_comm := by
    rintro ⟨i,x⟩ ⟨j,y⟩
    by_cases h : i = j
    · subst j; simpa only [joinSame] using dist_comm x y
    · rw [joinNe base h, joinNe base (Ne.symm h)]; ring
  dist_triangle := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩
    by_cases h : i = j
    · subst j
      by_cases h : i = k
      · subst k; simpa only [joinSame] using dist_triangle x y z
      · rw [joinSame, joinNe base h, joinNe base h]; linarith [dist_triangle x y (base i)]
    · by_cases g : j = k
      · subst k
        rw [joinSame, joinNe base h, joinNe base h]
        have ht := dist_triangle z y (base j)
        rw [dist_comm z y] at ht
        linarith
      · rw [joinNe base h, joinNe base g]
        by_cases e : i = k
        · subst k; rw [joinSame]; linarith [dist_triangle_right x z (base i), dist_nonneg (x := y) (y := base j)]
        · rw [joinNe base e]; linarith [dist_nonneg (x := y) (y := base j)]
  eq_of_dist_eq_zero := by
    rintro ⟨i,x⟩ ⟨j,y⟩ hd
    by_cases h : i = j
    · subst j; rw [joinSame] at hd; rw [eq_of_dist_eq_zero hd]
    · rw [joinNe base h] at hd; linarith [dist_nonneg (x := x) (y := base i), dist_nonneg (x := y) (y := base j)]
end

structure Ambient where
  val : Σ n, Tile n
noncomputable def base (n : ℕ) : Tile n := ⟨(0,0),0⟩
noncomputable instance : MetricSpace Ambient :=
  letI := joinMetric base
  MetricSpace.induced Ambient.val (by intro a b h; cases a; cases b; congr) inferInstance

lemma asSep {A : Type} [MetricSpace A] {E : ℕ → Type} [∀ n, MetricSpace (E n)] [∀ n, SeparableSpace (E n)]
    (I : ∀ n, E n → A) (hi : ∀ n, Isometry (I n)) (hs : ∀ a, ∃ n x, I n x = a) : SeparableSpace A := by
  choose S hc hd using fun n => exists_countable_dense (E n)
  refine ⟨⟨⋃ n, I n '' S n, countable_iUnion fun n => (hc n).image _, ?_⟩⟩
  intro a
  obtain ⟨n,x,rfl⟩ := hs a
  apply Metric.mem_closure_iff.2
  intro ε hε
  obtain ⟨y,hy,hy'⟩ := Metric.mem_closure_iff.1 (hd n x) ε hε
  exact ⟨I n y, mem_iUnion.mpr ⟨n, y, hy, rfl⟩, by rwa [(hi n).dist_eq]⟩

instance : SeparableSpace Ambient :=
  asSep (E := Tile) (fun n x => ⟨⟨n,x⟩⟩) (fun n => Isometry.of_dist_eq (joinSame base n))
    (fun ⟨⟨n,x⟩⟩ => ⟨n,x,rfl⟩)

def put {n : ℕ} (p : Key n) (i : Fin n) : Ambient := ⟨⟨n, putTile p i⟩⟩

structure Valid {n : ℕ} (m : Table n) : Prop where
  zero : ∀ i, m i i = 0
  pos : ∀ i j, i ≠ j → 0 < m i j
  symm : ∀ i j, m i j = m j i
  tri : ∀ i j k, m i k ≤ m i j + m j k

lemma putGood {n : ℕ} (p : Key n) (hm : Valid p.2) (i j : Fin n) : dist (put p i) (put p j) = p.2 i j := by
  change joinDist base (Sigma.mk n (putTile p i)) (Sigma.mk n (putTile p j)) = _
  rw [joinSame]
  change tileDist (putTile p i) (putTile p j) = _
  rw [tileKeySame (x := putTile p i) (y := putTile p j) rfl]
  change dist (p.2 i) (p.2 j) = _
  apply le_antisymm
  · have hh : 0 ≤ p.2 i j := by
      by_cases he : i = j
      · subst j; simp [hm.zero]
      · exact (hm.pos _ _ he).le
    apply (dist_pi_le_iff hh).2
    intro k
    rw [Real.dist_eq, abs_le]
    constructor
    · linarith [hm.tri j i k, hm.symm j i]
    · linarith [hm.tri i j k]
  · have hp := dist_le_pi_dist (p.2 i) (p.2 j) j
    rw [Real.dist_eq, hm.zero, sub_zero] at hp
    exact (le_abs_self _).trans hp

lemma putNear {n m : ℕ} {p : Key n} {q : Key m} {i : Fin n} {j : Fin m}
    (h : dist (put p i) (put q j) < 2) : n = m := by
  by_contra hn
  change joinDist base (Sigma.mk n (putTile p i)) (Sigma.mk m (putTile q j)) < 2 at h
  rw [joinNe base hn] at h
  linarith [dist_nonneg (x := putTile p i) (y := base n), dist_nonneg (x := putTile q j) (y := base m)]

lemma putRigid {n : ℕ} {p q r : Key n} {i j k : Fin n}
    (hpq : put p i ≠ put q j) (hqr : put q j ≠ put r k)
    (he : dist (put p i) (put r k) = dist (put p i) (put q j) + dist (put q j) (put r k)) : p = q ∧ q = r := by
  let f : Tile n → Ambient := fun x => ⟨⟨n,x⟩⟩
  have hf : Isometry f := Isometry.of_dist_eq (joinSame base n)
  change dist (f (putTile p i)) (f (putTile r k)) = _ at he
  simp only [show put p i = f (putTile p i) from rfl, show put q j = f (putTile q j) from rfl,
    show put r k = f (putTile r k) from rfl, hf.dist_eq] at he
  exact tileRigid (fun h => hpq (congrArg f h)) (fun h => hqr (congrArg f h)) he

lemma putEmb {n : ℕ} (m : Table n) (i : Fin n) : IsEmbedding (fun a => put (a,m) i) := by
  have hi : Isometry (fun x : Tile n => (⟨⟨n,x⟩⟩ : Ambient)) := Isometry.of_dist_eq (joinSame base n)
  exact hi.isEmbedding.comp (putTileEmb m i)

noncomputable def triPos (t : Test) (i : Fin 3) : ℝ :=
  if i = 0 then 0 else if i = 1 then t else 1
lemma triInj (t : Test) : Function.Injective (triPos t) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [triPos] at * <;> linarith [t.2.1, t.2.2]
noncomputable abbrev triMetric (t : Test) : MetricSpace (Fin 3) :=
  MetricSpace.induced (triPos t) (triInj t) inferInstance
lemma triBounds (t : Test) : letI := triMetric t;
    dist (0 : Fin 3) 1 = (t : ℝ) ∧ dist (1 : Fin 3) 2 = 1 - (t : ℝ) ∧ dist (0 : Fin 3) 2 = 1 := by
  change dist (triPos t 0) (triPos t 1) = _ ∧ dist (triPos t 1) (triPos t 2) = _ ∧
    dist (triPos t 0) (triPos t 2) = _
  simp [triPos, Real.dist_eq, abs_of_nonneg t.2.1.le, abs_of_nonpos (sub_nonpos.mpr t.2.2.le)]

set_option maxHeartbeats 1000000 in
lemma diagonal (hMain : type_of% @OMA.S_mo_343091.main) : False := by
  classical
  obtain ⟨blocked,hb,capture⟩ := all_blocks Ambient
  let OK {n : ℕ} (p : Key n) := ∀ (t : Test) (i j k : Fin n), p.2 i j = (t : ℝ) → put p k ∉ blocked t
  let U : Set Ambient := {a | ∃ (n : ℕ) (p : Key n) (i : Fin n), Valid p.2 ∧ OK p ∧ put p i = a}
  have hv : UniversalForFiniteMetrics U := by
    intro X _ _
    let : Fintype X := Fintype.ofFinite X
    let n := Fintype.card X
    let e : X ≃ Fin n := Fintype.equivFin X
    let d : Table n := fun i j => dist (e.symm i) (e.symm j)
    have hd' : Valid d := ⟨fun _ => dist_self _, fun i j h => dist_pos.mpr (fun hh => h (e.symm.injective hh)),
      fun _ _ => dist_comm _ _, fun _ _ _ => dist_triangle _ _ _⟩
    let forbidden : Ix n → Set (Cube (Ix n)) := fun (i,j,k) =>
      if ht : ∃ t : Test, d i j = (t : ℝ) then (fun x => put (x,d) k) ⁻¹' blocked (Classical.choose ht) else ∅
    obtain ⟨x,hx⟩ := noCover forbidden (by
      rintro ⟨i,j,k⟩
      by_cases ht : ∃ t : Test, d i j = (t : ℝ)
      · rw [show forbidden (i,j,k) = (fun x => put (x,d) k) ⁻¹' blocked (Classical.choose ht) from dif_pos ht]
        exact preimage_zd (putEmb d k) (hb (Classical.choose ht))
      · rw [show forbidden (i,j,k) = ∅ from dif_neg ht]
        exact empty_zd)
    have hok : OK (x,d) := by
      intro t i j k ht
      have he : ∃ t : Test, d i j = (t : ℝ) := ⟨t, ht⟩
      have ht' : Classical.choose he = t := Subtype.val_injective ((Classical.choose_spec he).symm.trans ht)
      have h := hx (i,j,k)
      simpa only [forbidden, dif_pos he, ht', mem_preimage] using h
    refine ⟨fun i => ⟨put (x,d) (e i), ⟨n,(x,d),e i,hd',hok,rfl⟩⟩, Isometry.of_dist_eq fun i j => ?_⟩
    change dist (put (x,d) (e i)) (put (x,d) (e j)) = dist i j
    rw [putGood (x,d) hd']
    simp [d]
  obtain ⟨C,hC,hCv⟩ := hMain U hv
  let f₀ : C → Ambient := fun x => (x.val : Ambient)
  have hf₀ : IsEmbedding f₀ := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  obtain ⟨t, ht⟩ := capture (range f₀) (range_zd hf₀ hC)
  let := triMetric t
  obtain ⟨f,hf⟩ := hCv (Fin 3)
  let g : Fin 3 → Ambient := fun i => (f i).val.val
  have he (i j : Fin 3) : dist (g i) (g j) = dist i j := hf.dist_eq _ _
  have hs (i : Fin 3) : g i ∈ blocked t := ht ⟨f i, rfl⟩
  obtain ⟨n,p,i,hp,hok,hi⟩ := (f 0).val.2
  obtain ⟨n₁,p₁,i₁,_,_,hi₁⟩ := (f 1).val.2
  obtain ⟨n₂,p₂,i₂,_,_,hi₂⟩ := (f 2).val.2
  change put p i = g 0 at hi
  change put p₁ i₁ = g 1 at hi₁
  change put p₂ i₂ = g 2 at hi₂
  obtain ⟨h01,h12,h02⟩ := triBounds t
  have hn₁ : n = n₁ := putNear (p := p) (q := p₁) (i := i) (j := i₁) (by rw [hi,hi₁,he,h01]; linarith [t.2.2])
  have hn₂ : n = n₂ := putNear (p := p) (q := p₂) (i := i) (j := i₂) (by rw [hi,hi₂,he,h02]; norm_num)
  subst n₁
  subst n₂
  have hinj : Function.Injective g := hf₀.injective.comp hf.injective
  obtain ⟨rfl,rfl⟩ := putRigid (p := p) (q := p₁) (r := p₂) (i := i) (j := i₁) (k := i₂)
    (by rw [hi,hi₁]; exact fun h => (by decide : (0 : Fin 3) ≠ 1) (hinj h))
    (by rw [hi₁,hi₂]; exact fun h => (by decide : (1 : Fin 3) ≠ 2) (hinj h))
    (by rw [hi,hi₁,hi₂,he,he,he,h01,h12,h02]; ring)
  have heq : p.2 i i₁ = (t : ℝ) := by rw [← putGood p hp,hi,hi₁,he,h01]
  apply hok t i i₁ i heq
  rw [hi]
  exact hs 0
end OM343

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343091.main) := by
  exact OM343.diagonal