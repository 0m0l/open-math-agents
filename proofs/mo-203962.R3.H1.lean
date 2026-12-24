import OMAReductions.R_mo_203962_R3

-- Step mo-203962.R3.H1: hypothesis H1 of reduction mo-203962.R3
-- Credit: @para1lel

namespace FerrersHook

open Finset

private theorem exists_slot_matching {α β : Type*} [Fintype α] [Fintype β]
    (R : α → β → Prop) [DecidableRel R] {q : ℕ} (hq : 0 < q)
    (hrow : ∀ a, (univ.filter (R a)).card = q)
    (hcol : ∀ b, (univ.filter fun a => R a b).card ≤ q) :
    ∃ m : α → β, Function.Injective m ∧ (∀ a, R a (m a)) ∧
      ∀ b, (univ.filter fun a => R a b).card = q → ∃ a, m a = b := by
  classical
  have hHall (s : Finset α) : s.card ≤ (univ.filter fun b => ∃ a ∈ s, R a b).card := by
    let t := (univ.filter fun b => ∃ a ∈ s, R a b)
    apply Nat.le_of_mul_le_mul_right (c := q) _ hq
    apply card_mul_le_card_mul R
    · intro a ha
      have heq : t.bipartiteAbove R a = univ.filter (R a) := by
        ext b
        simp only [mem_bipartiteAbove, mem_filter, mem_univ, true_and, t]
        exact ⟨And.right, fun hb => ⟨⟨a, ha, hb⟩, hb⟩⟩
      rw [heq, hrow]
    · intro b _
      exact (card_le_card (filter_subset_filter _ (subset_univ s))).trans (hcol b)
  have hsize : Fintype.card α ≤ Fintype.card β := by
    simpa only [card_univ] using (hHall univ).trans (card_le_card (subset_univ _))
  let d := Fintype.card β - Fintype.card α
  let S : α ⊕ Fin d → β → Prop
    | .inl a, b => R a b
    | .inr _, b => (univ.filter fun a => R a b).card < q
  let _ : DecidableRel S := fun x b => Classical.propDecidable (S x b)
  -- Dummy rows can only use unsaturated columns. Hall then forces all saturated columns
  -- to be matched to genuine rows.
  have hS (A : Finset (α ⊕ Fin d)) :
      A.card ≤ (univ.filter fun b => ∃ x ∈ A, S x b).card := by
    let W := (univ.filter fun b => ∃ x ∈ A, S x b)
    by_cases hA : ∃ i, Sum.inr i ∈ A
    · obtain ⟨i, hi⟩ := hA
      have hcover : Wᶜ.card ≤ A.toLeftᶜ.card := by
        apply Nat.le_of_mul_le_mul_right (c := q) _ hq
        apply card_mul_le_card_mul' R
        · intro b hb
          have hbW : b ∉ W := mem_compl.mp hb
          have hsat : (univ.filter fun a => R a b).card = q := by
            apply le_antisymm (hcol b)
            apply Nat.le_of_not_gt
            intro hlt
            exact hbW (mem_filter.mpr ⟨mem_univ _, ⟨.inr i, hi, hlt⟩⟩)
          have heq : A.toLeftᶜ.bipartiteBelow R b = univ.filter (fun a => R a b) := by
            ext a
            simp only [mem_bipartiteBelow, mem_compl, mem_toLeft, mem_filter, mem_univ, true_and]
            exact ⟨And.right, fun h => ⟨fun ha => hbW
              (mem_filter.mpr ⟨mem_univ _, ⟨.inl a, ha, h⟩⟩), h⟩⟩
          rw [heq, hsat]
        · intro a _
          exact (card_le_card (filter_subset_filter _ (subset_univ Wᶜ))).trans (hrow a).le
      have hright : A.toRight.card ≤ d := by
        simpa only [card_univ, Fintype.card_fin] using card_le_card (subset_univ A.toRight)
      have hsplit := card_toLeft_add_card_toRight (u := A)
      have hα := card_add_card_compl A.toLeft
      have hβ := card_add_card_compl W
      change A.card ≤ W.card
      dsimp [d] at hright
      omega
    · have hr : A.toRight = ∅ := by
        ext i
        simp only [mem_toRight, notMem_empty, iff_false]
        exact fun hi => hA ⟨i, hi⟩
      rw [← card_toLeft_add_card_toRight (u := A), hr, card_empty, Nat.add_zero]
      refine (hHall A.toLeft).trans (card_le_card ?_)
      intro b hb
      obtain ⟨a, ha, hab⟩ := (mem_filter.mp hb).2
      exact mem_filter.mpr ⟨mem_univ _, ⟨.inl a, mem_toLeft.mp ha, hab⟩⟩
  obtain ⟨g, hg, hgS⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective S).mp hS
  have hsurj : Function.Surjective g := by
    apply ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, ?_⟩).2
    simp only [Fintype.card_sum, Fintype.card_fin, d]
    omega
  refine ⟨fun a => g (.inl a), hg.comp Sum.inl_injective, fun a => hgS (.inl a), ?_⟩
  intro b hb
  obtain ⟨a | i, h⟩ := hsurj b
  · exact ⟨a, h⟩
  · have hlt : (univ.filter fun a => R a (g (.inr i))).card < q := hgS (.inr i)
    rw [h, hb] at hlt
    exact (Nat.lt_irrefl q hlt).elim

private theorem exists_slot_fill_finset {α β : Type*} [Fintype α] [Fintype β]
    (q : ℕ) (R : α → β → Prop) [DecidableRel R]
    (hrow : ∀ a, (univ.filter (R a)).card = q)
    (hcol : ∀ b, (univ.filter fun a => R a b).card ≤ q) :
    ∃ f : α → Fin q → β, (∀ a, Function.Injective (f a) ∧ ∀ b, R a b ↔ ∃ j, f a j = b) ∧
      ∀ j, Function.Injective (fun a => f a j) := by
  classical
  induction q generalizing R with
  | zero =>
    refine ⟨fun _ j => j.elim0, fun a => ⟨fun i => i.elim0, fun b => ?_⟩,
      fun j => j.elim0⟩
    constructor
    · intro hab
      have hm : b ∈ univ.filter (R a) := mem_filter.mpr ⟨mem_univ _, hab⟩
      rw [card_eq_zero.mp (hrow a)] at hm
      exact (notMem_empty _ hm).elim
    · rintro ⟨j, _⟩
      exact j.elim0
  | succ q ih =>
    obtain ⟨m, hm, hmR, hsat⟩ := exists_slot_matching R (Nat.succ_pos _) hrow hcol
    let T a b := R a b ∧ b ≠ m a
    let _ : DecidableRel T := fun a b => Classical.propDecidable (T a b)
    have hrowT (a : α) : (univ.filter (T a)).card = q := by
      have heq : univ.filter (T a) = (univ.filter (R a)).erase (m a) := by
        ext b
        simp [T, and_comm]
      have hm' : m a ∈ univ.filter (R a) := mem_filter.mpr ⟨mem_univ _, hmR a⟩
      rw [heq, card_erase_of_mem hm', hrow, Nat.succ_sub_one]
    have hcolT (b : β) : (univ.filter fun a => T a b).card ≤ q := by
      have hsub : (univ.filter fun a => T a b) ⊆ (univ.filter fun a => R a b) :=
        fun _ ha => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.1⟩
      by_cases hs : (univ.filter fun a => R a b).card = q + 1
      · obtain ⟨a, ha⟩ := hsat b hs
        have haR : a ∈ univ.filter (fun a => R a b) :=
          mem_filter.mpr ⟨mem_univ _, ha ▸ hmR a⟩
        have haT : a ∉ univ.filter (fun a => T a b) :=
          fun ha' => (mem_filter.mp ha').2.2 ha.symm
        have hstrict := card_lt_card ((ssubset_iff_of_subset hsub).mpr ⟨a, haR, haT⟩)
        rw [hs] at hstrict
        exact Nat.lt_succ_iff.mp hstrict
      · exact (card_le_card hsub).trans (by have := hcol b; omega)
    obtain ⟨f, hfrow, hfcol⟩ := ih T hrowT hcolT
    let g (a : α) : Fin (q + 1) → β := Fin.cases (m a) (f a)
    refine ⟨g, fun a => ⟨?_, ?_⟩, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
        simp only [g, Fin.cases_zero, Fin.cases_succ]
      · exact fun _ => trivial
      · intro h
        exact (((hfrow a).2 (f a j)).mpr ⟨j, rfl⟩ |>.2 h.symm).elim
      · intro h
        exact (((hfrow a).2 (f a i)).mpr ⟨i, rfl⟩ |>.2 h).elim
      · exact fun h => congrArg Fin.succ ((hfrow a).1 h)
    · intro b
      constructor
      · intro hb
        by_cases h : b = m a
        · exact ⟨0, by simpa only [g, Fin.cases_zero] using h.symm⟩
        · obtain ⟨j, hj⟩ := ((hfrow a).2 b).mp ⟨hb, h⟩
          exact ⟨j.succ, by simpa only [g, Fin.cases_succ] using hj⟩
      · rintro ⟨j, hj⟩
        subst b
        refine Fin.cases ?_ (fun j => ?_) j
        · simpa only [g, Fin.cases_zero] using hmR a
        · simpa only [g, Fin.cases_succ] using (((hfrow a).2 (f a j)).mpr ⟨j, rfl⟩).1
    · intro j
      exact Fin.cases (by simpa only [g, Fin.cases_zero] using hm)
        (fun j => by simpa only [g, Fin.cases_succ] using hfcol j) j

private theorem filter_card_eq_natCard {γ : Type*} [Fintype γ] (p : γ → Prop)
    [DecidablePred p] : (univ.filter p).card = Nat.card {x // p x} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Enumerate each row's eligible entries in common slots, with distinct entries in each slot. -/
theorem exists_slot_fill {α β : Type*} [Fintype α] [Fintype β]
    (R : α → β → Prop) {q : ℕ} (hrow : ∀ a, Nat.card {b // R a b} = q)
    (hcol : ∀ b, Nat.card {a // R a b} ≤ q) :
    ∃ f : α → Fin q → β, (∀ a, Function.Injective (f a) ∧ ∀ b, R a b ↔ ∃ j, f a j = b) ∧
      ∀ j, Function.Injective (fun a => f a j) := by
  classical
  exact exists_slot_fill_finset q R (fun a => (filter_card_eq_natCard _).trans (hrow a))
    (fun b => (filter_card_eq_natCard _).le.trans (hcol b))

end FerrersHook

namespace FerrersHook

open scoped BigOperators

theorem packed_rectangle {β : Type*} [Fintype β] {r n : ℕ}
    (w : β → ℕ) (hs : ∑ t, w t = r * n) (hw : ∀ t, w t ≤ n) :
    ∃ m : Fin n → Fin r → β, (∀ j, Function.Injective (m j)) ∧
      ∀ t, Nat.card {p : Fin n × Fin r // m p.1 p.2 = t} = w t := by
  let e := Fintype.equivFin β
  let v : Fin (Fintype.card β) → ℕ := w ∘ e.symm
  have hv : ∑ i, v i = r * n :=
    (Fintype.sum_equiv e.symm v w fun _ => rfl).trans hs
  let eIndex (t : β) : Fin (w t) ≃ Fin (v (e t)) :=
    (Fin.castOrderIso (congrArg w (e.symm_apply_apply t).symm)).toEquiv
  let idx : (Σ t, Fin (w t)) ≃ Fin (r * n) :=
    (e.sigmaCongr eIndex).trans
      (finSigmaFinEquiv.trans (Fin.castOrderIso hv).toEquiv)
  let pack : (Σ t, Fin (w t)) ≃ Fin n × Fin r :=
    idx.trans (finProdFinEquiv.symm.trans (Equiv.prodComm _ _))
  let m (j : Fin n) (i : Fin r) := (pack.symm (j, i)).1
  have hmod (t : β) (k : Fin (w t)) :
      ((pack ⟨t, k⟩).1 : ℕ) =
        ((∑ j : Fin (e t).val, v (Fin.castLE (e t).isLt.le j)) + (k : ℕ)) % n := by
    let k' : (i : Fin (Fintype.card β)) × Fin (v i) := ⟨e t, eIndex t k⟩
    change ((finProdFinEquiv.symm ((Fin.castOrderIso hv).toEquiv (finSigmaFinEquiv k'))).2 : ℕ) = _
    rw [finProdFinEquiv_symm_apply]
    change ((finSigmaFinEquiv k' : Fin (∑ i, v i)) : ℕ) % n = _
    rw [finSigmaFinEquiv_apply]
    rfl
  refine ⟨m, ?_, ?_⟩
  · intro j i i' hij
    change (pack.symm (j, i)).1 = (pack.symm (j, i')).1 at hij
    generalize h : pack.symm (j, i) = s at hij
    generalize h' : pack.symm (j, i') = s' at hij
    rcases s with ⟨t, k⟩
    rcases s' with ⟨t', k'⟩
    change t = t' at hij
    subst t'
    have hp : pack ⟨t, k⟩ = (j, i) := by rw [← h, Equiv.apply_symm_apply]
    have hp' : pack ⟨t, k'⟩ = (j, i') := by rw [← h', Equiv.apply_symm_apply]
    have hm := (hmod t k).symm.trans ((congrArg (fun p => (p.1 : ℕ)) hp).trans
      ((congrArg (fun p => (p.1 : ℕ)) hp').symm.trans (hmod t k')))
    have hkk : k = k' := Fin.ext ((Nat.ModEq.add_left_cancel' _ hm).eq_of_lt_of_lt
      (k.isLt.trans_le (hw t)) (k'.isLt.trans_le (hw t)))
    subst k'
    exact congrArg Prod.snd (hp.symm.trans hp')
  · intro t
    calc
      _ = Nat.card {s : Σ u, Fin (w u) // s.1 = t} := by
        exact Nat.card_congr (pack.symm.subtypeEquiv fun p => by cases p; rfl)
      _ = w t := (Nat.card_congr (Equiv.sigmaSubtype t)).trans (Nat.card_fin _)

private def occurrenceRows {α ι β : Type*} (f : α → ι → β) (t : β) :=
  {a : α // ∃ j, f a j = t}

private theorem card_occurrenceRows {α ι β : Type*} (f : α → ι → β)
    (hf : ∀ a, Function.Injective (f a)) (t : β) :
    Nat.card (occurrenceRows f t) = Nat.card {p : α × ι // f p.1 p.2 = t} := by
  let g (p : {p : α × ι // f p.1 p.2 = t}) : occurrenceRows f t :=
    ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
  symm
  apply Nat.card_congr (Equiv.ofBijective g ⟨?_, ?_⟩)
  · rintro ⟨⟨a, i⟩, hi⟩ ⟨⟨b, j⟩, hj⟩ h
    have hab : a = b := congrArg Subtype.val h
    subst b
    have hij : i = j := hf a (hi.trans hj.symm)
    subst j
    rfl
  · rintro ⟨a, j, hj⟩
    exact ⟨⟨(a, j), hj⟩, rfl⟩

theorem rearrange_slots {α β : Type*} [Fintype α] [Fintype β] {q : ℕ}
    (f : α → Fin q → β) (hf : ∀ a, Function.Injective (f a))
    (hc : ∀ t, Nat.card {p : α × Fin q // f p.1 p.2 = t} ≤ q) :
    ∃ g : α → Fin q → β, (∀ a, Function.Injective (g a)) ∧
      (∀ j, Function.Injective (fun a => g a j)) ∧
      ∀ a t, (∃ j, g a j = t) ↔ (∃ j, f a j = t) := by
  let R a t := ∃ j, f a j = t
  have hrow (a : α) : Nat.card {t // R a t} = q := by
    exact (Nat.card_congr (Equiv.ofInjective (f a) (hf a)).symm).trans (Nat.card_fin _)
  obtain ⟨g, hg, hs⟩ := exists_slot_fill R hrow fun t => (card_occurrenceRows f hf t).trans_le (hc t)
  exact ⟨g, fun a => (hg a).1, hs, fun a t => ((hg a).2 t).symm⟩

theorem card_rearranged {α ι κ β : Type*} (f : α → ι → β) (g : α → κ → β)
    (hf : ∀ a, Function.Injective (f a)) (hg : ∀ a, Function.Injective (g a))
    (he : ∀ a t, (∃ j, g a j = t) ↔ (∃ j, f a j = t)) (t : β) :
    Nat.card {p : α × κ // g p.1 p.2 = t} = Nat.card {p : α × ι // f p.1 p.2 = t} := by
  rw [← card_occurrenceRows g hg, ← card_occurrenceRows f hf]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun a => he a t)

theorem card_swap {α ι β : Type*} (f : α → ι → β) (t : β) :
    Nat.card {p : ι × α // f p.2 p.1 = t} = Nat.card {p : α × ι // f p.1 p.2 = t} :=
  Nat.card_congr ((Equiv.prodComm ι α).subtypeEquiv fun _ => Iff.rfl)

theorem card_sigma_rows {B ι β : Type*} {A : B → Type*}
    [Fintype B] [Finite ι] [∀ j, Finite (A j)] (f : (j : B) → A j → ι → β) (t : β) :
    Nat.card {p : (Σ j, A j) × ι // f p.1.1 p.1.2 p.2 = t} =
      ∑ j, Nat.card {p : A j × ι // f j p.1 p.2 = t} := by
  let e : {p : (Σ j, A j) × ι // f p.1.1 p.1.2 p.2 = t} ≃
      (Σ j, {p : A j × ι // f j p.1 p.2 = t}) :=
    { toFun := fun p => ⟨p.1.1.1, ⟨(p.1.1.2, p.1.2), p.2⟩⟩
      invFun := fun p => ⟨(⟨p.1, p.2.1.1⟩, p.2.1.2), p.2.2⟩
      left_inv := by rintro ⟨⟨⟨j, s⟩, r⟩, h⟩; rfl
      right_inv := by rintro ⟨j, ⟨⟨s, r⟩, h⟩⟩; rfl }
  exact (Nat.card_congr e).trans Nat.card_sigma

/-- Assign the prescribed colors to equal-height blocks so that each row uses distinct colors. -/
theorem exists_row_detach {B β : Type*} [Fintype B] [Fintype β] {n : ℕ}
    (w : B → ℕ) (m : B → β → ℕ) (hs : ∀ j, ∑ t, m j t = n * w j)
    (hw : ∀ j t, m j t ≤ w j) (hc : ∀ t, ∑ j, m j t ≤ n) :
    ∃ f : (j : B) → Fin n → Fin (w j) → β,
      (∀ r, Function.Injective (fun p : Σ j, Fin (w j) => f p.1 r p.2)) ∧
      ∀ j t, Nat.card {p : Fin n × Fin (w j) // f j p.1 p.2 = t} = m j t := by
  classical
  choose packed hPacked hCount using fun j => packed_rectangle (m j) (hs j) (hw j)
  let f (p : Σ j, Fin (w j)) (r : Fin n) := packed p.1 p.2 r
  have hf (p : Σ j, Fin (w j)) : Function.Injective (f p) := hPacked p.1 p.2
  have hBound (t : β) : Nat.card {p : (Σ j, Fin (w j)) × Fin n // f p.1 p.2 = t} ≤ n := by
    change Nat.card {p : (Σ j, Fin (w j)) × Fin n // packed p.1.1 p.1.2 p.2 = t} ≤ n
    rw [card_sigma_rows]
    simpa only [hCount] using hc t
  obtain ⟨g, hg, hRow, hColors⟩ := rearrange_slots f hf hBound
  refine ⟨fun j r s => g ⟨j, s⟩ r, hRow, ?_⟩
  intro j t
  let block (s : Fin (w j)) (r : Fin n) := g ⟨j, s⟩ r
  exact (card_swap block t).trans ((card_rearranged (packed j) block (hPacked j)
    (fun s => hg ⟨j, s⟩) (fun s => hColors ⟨j, s⟩) t).trans (hCount j t))

end FerrersHook

namespace FerrersHook

open scoped BigOperators

/-- Cells in the occupied blocks of a grid of row groups and column groups. -/
abbrev OutlineCells {I J : Type*} (h : I → ℕ) (w : J → ℕ) (A : I → J → Prop) :=
  {p : (Σ i, Fin (h i)) × (Σ j, Fin (w j)) // A p.1.1 p.2.1}

private abbrev ActiveRows {I J : Type*} (h : I → ℕ) (A : I → J → Prop) (j : J) :=
  {p : Σ i, Fin (h i) // A p.1 j}

private def columnSlots {I J : Type*} (h : I → ℕ) (w : J → ℕ)
    (A : I → J → Prop) [∀ i j, Decidable (A i j)] (j : J) :
    ActiveRows h A j × Fin (w j) ≃ Σ i, Fin (h i) × Fin (if A i j then w j else 0) where
  toFun p := ⟨p.1.val.1, p.1.val.2, p.2.cast (if_pos p.1.property).symm⟩
  invFun := by
    rintro ⟨i, r, k⟩
    have hi : A i j := by
      by_contra! hi
      exact (k.cast (if_neg hi)).elim0
    exact (⟨⟨i, r⟩, hi⟩, k.cast (if_pos hi))
  left_inv := by
    rintro ⟨⟨⟨i, r⟩, hi⟩, k⟩
    rfl
  right_inv := by
    rintro ⟨i, r, k⟩
    rfl

private theorem card_sigma_color {I β : Type*} [Fintype I] {α : I → Type*}
    [∀ i, Finite (α i)] (f : (i : I) → α i → β) (t : β) :
    Nat.card {p : Sigma α // f p.1 p.2 = t} = ∑ i, Nat.card {p : α i // f i p = t} := by
  let e : {p : Sigma α // f p.1 p.2 = t} ≃ Σ i, {p : α i // f i p = t} :=
    ⟨fun p => ⟨p.val.1, p.val.2, p.property⟩, fun p => ⟨⟨p.1, p.2.val⟩, p.2.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  exact (Nat.card_congr e).trans Nat.card_sigma

/-- Realize prescribed color counts in every occupied block of a rectangular grid. -/
theorem exists_general_outline_coloring {I J β : Type*} [Fintype I] [Fintype J] [Fintype β]
    (h : I → ℕ) (w : J → ℕ) (A : I → J → Prop) [∀ i j, Decidable (A i j)]
    (m : I → J → β → ℕ)
    (hblock : ∀ i j, ∑ t, m i j t = if A i j then h i * w j else 0)
    (hrow : ∀ i t, (∑ j, m i j t) ≤ h i) (hcol : ∀ j t, (∑ i, m i j t) ≤ w j) :
    ∃ c : OutlineCells h w A → β,
      (∀ p q, p ≠ q → (p.val.1 = q.val.1 ∨ p.val.2 = q.val.2) → c p ≠ c q) ∧
      ∀ i j t, Nat.card {p : OutlineCells h w A //
        p.val.1.1 = i ∧ p.val.2.1 = j ∧ c p = t} = m i j t := by
  classical
  let width (i : I) (j : J) := if A i j then w j else 0
  have htotal (i : I) (j : J) : (∑ t, m i j t) = h i * width i j := by
    by_cases hij : A i j <;> simp [width, hij, hblock]
  have hzero (i : I) (j : J) (hij : ¬ A i j) (t : β) : m i j t = 0 := by
    have hsum := hblock i j
    rw [if_neg hij] at hsum
    exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum
      (f := m i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans_eq hsum)
  have hbwidth (i : I) (j : J) (t : β) : m i j t ≤ width i j := by
    by_cases hij : A i j
    · rw [show width i j = w j from if_pos hij]
      exact (Finset.single_le_sum (f := fun i => m i j t)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (hcol j t)
    · rw [hzero i j hij t]
      exact Nat.zero_le _
  choose f hf hfCount using fun i => exists_row_detach (width i) (m i) (htotal i) (hbwidth i) (hrow i)
  let before (j : J) (p : ActiveRows h A j) (k : Fin (w j)) :=
    f p.val.1 j p.val.2 (k.cast (if_pos p.property).symm)
  have hbefore (j : J) (p : ActiveRows h A j) : Function.Injective (before j p) := by
    intro k k' heq
    have hs := @hf p.val.1 p.val.2 ⟨j, k.cast (if_pos p.property).symm⟩
      ⟨j, k'.cast (if_pos p.property).symm⟩ heq
    apply Fin.ext
    exact congrArg (fun s : Σ j, Fin (width p.val.1 j) => s.2.val) hs
  have hbeforeCount (j : J) (t : β) :
      Nat.card {p : ActiveRows h A j × Fin (w j) // before j p.1 p.2 = t} ≤ w j := by
    let e := (columnSlots h w A j).subtypeEquivOfSubtype
      (p := fun p : Σ i, Fin (h i) × Fin (width i j) => f p.1 j p.2.1 p.2.2 = t)
    change Nat.card {p // f ((columnSlots h w A j) p).1 j
      ((columnSlots h w A j) p).2.1 ((columnSlots h w A j) p).2.2 = t} ≤ w j
    rw [Nat.card_congr e, card_sigma_color (fun i (p : Fin (h i) × Fin (width i j)) => f i j p.1 p.2) t]
    simp_rw [hfCount]
    exact hcol j t
  choose after hafter hslot hpreserve using fun j =>
    rearrange_slots (before j) (hbefore j) (hbeforeCount j)
  let color (p : OutlineCells h w A) : β :=
    after p.val.2.1 ⟨p.val.1, p.property⟩ p.val.2.2
  refine ⟨color, ?_, ?_⟩
  · rintro ⟨⟨⟨i, r⟩, ⟨j, k⟩⟩, hp⟩ ⟨⟨⟨i', r'⟩, ⟨j', k'⟩⟩, hq⟩ hpq hadj heq
    change after j ⟨⟨i, r⟩, hp⟩ k = after j' ⟨⟨i', r'⟩, hq⟩ k' at heq
    rcases hadj with hsame | hsame
    · have hi : i = i' := congrArg Sigma.fst hsame
      subst i'
      have hr : r = r' := eq_of_heq (Sigma.mk.inj hsame).2
      subst r'
      obtain ⟨u, hu⟩ := (hpreserve j ⟨⟨i, r⟩, hp⟩ (after j ⟨⟨i, r⟩, hp⟩ k)).mp ⟨k, rfl⟩
      obtain ⟨v, hv⟩ := (hpreserve j' ⟨⟨i, r⟩, hq⟩ (after j ⟨⟨i, r⟩, hp⟩ k)).mp ⟨k', heq.symm⟩
      have hslots := @hf i r ⟨j, u.cast (if_pos hp).symm⟩ ⟨j', v.cast (if_pos hq).symm⟩
        (hu.trans hv.symm)
      have hj : j = j' := congrArg Sigma.fst hslots
      subst j'
      have hk : k = k' := hafter j ⟨⟨i, r⟩, hp⟩ heq
      subst k'
      exact hpq rfl
    · have hj : j = j' := congrArg Sigma.fst hsame
      subst j'
      have hk : k = k' := eq_of_heq (Sigma.mk.inj hsame).2
      subst k'
      have hr := hslot j k heq
      exact hpq (Subtype.ext (Prod.ext (congrArg Subtype.val hr) rfl))
  · intro i j t
    by_cases hij : A i j
    · let oldBlock (r : Fin (h i)) (k : Fin (w j)) := before j ⟨⟨i, r⟩, hij⟩ k
      let newBlock (r : Fin (h i)) (k : Fin (w j)) := after j ⟨⟨i, r⟩, hij⟩ k
      let e : {p : Fin (h i) × Fin (w j) // newBlock p.1 p.2 = t} ≃
          {p : OutlineCells h w A // p.val.1.1 = i ∧ p.val.2.1 = j ∧ color p = t} := {
        toFun p := ⟨⟨(⟨i, p.val.1⟩, ⟨j, p.val.2⟩), hij⟩, rfl, rfl, p.property⟩
        invFun := by
          rintro ⟨⟨⟨⟨i', r⟩, ⟨j', k⟩⟩, _⟩, hi, hj, hc⟩
          change i' = i at hi
          change j' = j at hj
          subst i'
          subst j'
          exact ⟨(r, k), hc⟩
        left_inv := by rintro ⟨⟨r, k⟩, hc⟩; rfl
        right_inv := by
          rintro ⟨⟨⟨⟨i', r⟩, ⟨j', k⟩⟩, _⟩, hi, hj, hc⟩
          change i' = i at hi
          change j' = j at hj
          subst i'
          subst j'
          rfl }
      rw [← Nat.card_congr e]
      rw [card_rearranged oldBlock newBlock (fun r => hbefore j ⟨⟨i, r⟩, hij⟩)
        (fun r => hafter j ⟨⟨i, r⟩, hij⟩) (fun r => hpreserve j ⟨⟨i, r⟩, hij⟩) t]
      let eCast : Fin (h i) × Fin (w j) ≃ Fin (h i) × Fin (width i j) :=
        Equiv.prodCongr (Equiv.refl _) ((Fin.castOrderIso (if_pos hij).symm).toEquiv)
      exact (Nat.card_congr (eCast.subtypeEquiv (p := fun p => oldBlock p.1 p.2 = t)
        (q := fun p => f i j p.1 p.2 = t) (fun _ => Iff.rfl))).trans (hfCount i j t)
    · have hempty : IsEmpty {p : OutlineCells h w A //
          p.val.1.1 = i ∧ p.val.2.1 = j ∧ color p = t} :=
        ⟨fun p => hij (by simpa only [p.property.1, p.property.2.1] using p.val.property)⟩
      exact (@Nat.card_of_isEmpty _ hempty).trans (hzero i j hij t).symm

end FerrersHook

namespace FerrersHook

open scoped BigOperators

private theorem card_partition {X Y : Type*} [Finite X] [Fintype Y]
    (p : X → Prop) (f : X → Y) :
    Nat.card {x : X // p x} = ∑ y, Nat.card {x : X // p x ∧ f x = y} := by
  let e : {x : X // p x} ≃ Σ y, {x : X // p x ∧ f x = y} :=
    { toFun := fun x => ⟨f x.val, x.val, x.property, rfl⟩
      invFun := fun y => ⟨y.2.val, y.2.property.1⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨y, x, hx, hxy⟩
        subst y
        rfl }
  exact (Nat.card_congr e).trans Nat.card_sigma

variable {I J β : Type*}
variable {h : I → ℕ} {w : J → ℕ} {A : I → J → Prop}

/-- The number of cells of a color in a specified block. -/
noncomputable def outlineBlockCount (c : OutlineCells h w A → β) (i : I) (j : J) (t : β) : ℕ :=
  Nat.card {p : OutlineCells h w A // p.val.1.1 = i ∧ p.val.2.1 = j ∧ c p = t}

private theorem card_block [∀ i j, Decidable (A i j)] (i : I) (j : J) :
    Nat.card {p : OutlineCells h w A // p.val.1.1 = i ∧ p.val.2.1 = j} =
      if A i j then h i * w j else 0 := by
  by_cases hij : A i j
  · let e : {p : OutlineCells h w A // p.val.1.1 = i ∧ p.val.2.1 = j} ≃
        Fin (h i) × Fin (w j) :=
      { toFun := by
          rintro ⟨⟨⟨⟨i', r⟩, ⟨j', k⟩⟩, _⟩, hi, hj⟩
          change i' = i at hi
          change j' = j at hj
          subst i'
          subst j'
          exact (r, k)
        invFun := fun p => ⟨⟨(⟨i, p.1⟩, ⟨j, p.2⟩), hij⟩, rfl, rfl⟩
        left_inv := by
          rintro ⟨⟨⟨⟨i', r⟩, ⟨j', k⟩⟩, _⟩, hi, hj⟩
          change i' = i at hi
          change j' = j at hj
          subst i'
          subst j'
          rfl
        right_inv := fun _ => rfl }
    rw [if_pos hij, Nat.card_congr e, Nat.card_prod, Nat.card_fin, Nat.card_fin]
  · have hempty : IsEmpty {p : OutlineCells h w A // p.val.1.1 = i ∧ p.val.2.1 = j} :=
      ⟨fun p => hij (by simpa only [p.property.1, p.property.2] using p.val.property)⟩
    exact (Nat.card_eq_zero.mpr (Or.inl hempty)).trans (if_neg hij).symm

variable [Fintype I] [Fintype J]

private theorem row_sum (c : OutlineCells h w A → β) (i : I) (t : β) :
    (∑ j, outlineBlockCount c i j t) =
      Nat.card {p : OutlineCells h w A // p.val.1.1 = i ∧ c p = t} := by
  rw [card_partition (fun p : OutlineCells h w A => p.val.1.1 = i ∧ c p = t) (fun p => p.val.2.1)]
  apply Finset.sum_congr rfl
  intro j _
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ =>
    ⟨fun ⟨hi, hj, ht⟩ => ⟨⟨hi, ht⟩, hj⟩, fun ⟨⟨hi, ht⟩, hj⟩ => ⟨hi, hj, ht⟩⟩))

private theorem col_sum (c : OutlineCells h w A → β) (j : J) (t : β) :
    (∑ i, outlineBlockCount c i j t) =
      Nat.card {p : OutlineCells h w A // p.val.2.1 = j ∧ c p = t} := by
  rw [card_partition (fun p : OutlineCells h w A => p.val.2.1 = j ∧ c p = t) (fun p => p.val.1.1)]
  apply Finset.sum_congr rfl
  intro i _
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => and_comm))

/-- The global number of cells of a color is the sum of its block counts. -/
theorem outline_color_count (c : OutlineCells h w A → β) (t : β) :
    (∑ i, ∑ j, outlineBlockCount c i j t) = Nat.card {p : OutlineCells h w A // c p = t} := by
  simp_rw [row_sum]
  rw [card_partition (fun p : OutlineCells h w A => c p = t) (fun p => p.val.1.1)]
  apply Finset.sum_congr rfl
  intro i _
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => and_comm))

/-- A proper coloring fills each block and respects the capacity of each row and column group. -/
theorem general_outline_necessary [Fintype β] [∀ i j, Decidable (A i j)]
    (c : OutlineCells h w A → β)
    (hc : ∀ p q, p ≠ q → (p.val.1 = q.val.1 ∨ p.val.2 = q.val.2) → c p ≠ c q) :
    (∀ i j, ∑ t, outlineBlockCount c i j t = if A i j then h i * w j else 0) ∧
    (∀ i t, (∑ j, outlineBlockCount c i j t) ≤ h i) ∧
    (∀ j t, (∑ i, outlineBlockCount c i j t) ≤ w j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    rw [← card_block (h := h) (w := w) (A := A) i j]
    simpa only [outlineBlockCount, and_assoc] using
      (card_partition (fun p : OutlineCells h w A => p.val.1.1 = i ∧ p.val.2.1 = j) c).symm
  · intro i t
    rw [row_sum, ← Nat.card_fin (h i)]
    let row (p : {p : OutlineCells h w A // p.val.1.1 = i ∧ c p = t}) : Fin (h i) :=
      p.val.val.1.2.cast (congrArg h p.property.1)
    apply Nat.card_le_card_of_injective row
    rintro ⟨⟨⟨⟨i', r⟩, pk⟩, hp⟩, hi, hpt⟩ ⟨⟨⟨⟨i'', s⟩, qk⟩, hq⟩, hj, hqt⟩ heq
    change i' = i at hi
    change i'' = i at hj
    subst i'
    subst i''
    change r = s at heq
    subst s
    apply Subtype.ext
    by_contra hne
    exact hc _ _ hne (Or.inl rfl) (hpt.trans hqt.symm)
  · intro j t
    rw [col_sum, ← Nat.card_fin (w j)]
    let col (p : {p : OutlineCells h w A // p.val.2.1 = j ∧ c p = t}) : Fin (w j) :=
      p.val.val.2.2.cast (congrArg w p.property.1)
    apply Nat.card_le_card_of_injective col
    rintro ⟨⟨⟨pr, ⟨j', k⟩⟩, hp⟩, hi, hpt⟩ ⟨⟨⟨qr, ⟨j'', l⟩⟩, hq⟩, hj, hqt⟩ heq
    change j' = j at hi
    change j'' = j at hj
    subst j'
    subst j''
    change k = l at heq
    subst l
    apply Subtype.ext
    by_contra hne
    exact hc _ _ hne (Or.inr rfl) (hpt.trans hqt.symm)

/-- Block totals and the per-color group capacities characterize realizable outline counts. -/
theorem general_outline_coloring_iff [Fintype β] [∀ i j, Decidable (A i j)]
    (m : I → J → β → ℕ) :
    (∃ c : OutlineCells h w A → β,
      (∀ p q, p ≠ q → (p.val.1 = q.val.1 ∨ p.val.2 = q.val.2) → c p ≠ c q) ∧
      ∀ i j t, outlineBlockCount c i j t = m i j t) ↔
    (∀ i j, ∑ t, m i j t = if A i j then h i * w j else 0) ∧
    (∀ i t, (∑ j, m i j t) ≤ h i) ∧ (∀ j t, (∑ i, m i j t) ≤ w j) := by
  constructor
  · rintro ⟨c, hc, hm⟩
    simpa only [hm] using general_outline_necessary c hc
  · rintro ⟨hblock, hrow, hcol⟩
    exact exists_general_outline_coloring h w A m hblock hrow hcol

end FerrersHook

namespace FerrersHook

/-- Replace each fiber by an interval of the same finite cardinality. -/
noncomputable def groupEquiv {α I : Type*} [Fintype α] [DecidableEq I] (f : α → I) :
    α ≃ Σ i, Fin (Fintype.card {x : α // f x = i}) :=
  (Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight fun _ => Fintype.equivFin _)

@[simp] theorem groupEquiv_fst {α I : Type*} [Fintype α] [DecidableEq I] (f : α → I) (x : α) :
    (groupEquiv f x).1 = f x := rfl

def rowGroup (D : YoungDiagram) (i : Fin (D.colLen 0)) : Fin (D.rowLen 0 + 1) :=
  ⟨D.rowLen i, Nat.lt_succ_of_le (D.rowLen_anti 0 i (Nat.zero_le _))⟩

def colGroup (D : YoungDiagram) (j : Fin (D.rowLen 0)) : Fin (D.colLen 0 + 1) :=
  ⟨D.colLen j, Nat.lt_succ_of_le (D.colLen_anti 0 j (Nat.zero_le _))⟩

def allowed (D : YoungDiagram) (u : Fin (D.rowLen 0 + 1)) (v : Fin (D.colLen 0 + 1)) : Prop :=
  ∃ (i : Fin (D.colLen 0)) (j : Fin (D.rowLen 0)), rowGroup D i = u ∧ colGroup D j = v ∧ (i.val,j.val) ∈ D

theorem allowed_iff (D : YoungDiagram) (i : Fin (D.colLen 0)) (j : Fin (D.rowLen 0)) :
    allowed D (rowGroup D i) (colGroup D j) ↔ (i.val,j.val) ∈ D := by
  refine ⟨?_,fun h => ⟨i,j,rfl,rfl,h⟩⟩
  rintro ⟨i',j',hi,hj,h⟩
  have hr : D.rowLen i' = D.rowLen i := congrArg Fin.val hi
  have hc : D.colLen j' = D.colLen j := congrArg Fin.val hj
  have h' : (i.val,j'.val) ∈ D := YoungDiagram.mem_iff_lt_rowLen.mpr (hr ▸ YoungDiagram.mem_iff_lt_rowLen.mp h)
  exact YoungDiagram.mem_iff_lt_colLen.mpr (hc ▸ YoungDiagram.mem_iff_lt_colLen.mp h')

noncomputable def boundedCells (D : YoungDiagram) : D.cells ≃
    {p : Fin (D.colLen 0) × Fin (D.rowLen 0) // (p.1.val,p.2.val) ∈ D} where
  toFun x := ⟨(⟨x.val.1, (YoungDiagram.mem_iff_lt_colLen.mp x.property).trans_le (D.colLen_anti 0 _ (Nat.zero_le _))⟩,
    ⟨x.val.2, (YoungDiagram.mem_iff_lt_rowLen.mp x.property).trans_le (D.rowLen_anti 0 _ (Nat.zero_le _))⟩),x.property⟩
  invFun x := ⟨(x.val.1.val,x.val.2.val),x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def groupedCells (D : YoungDiagram) :=
  (boundedCells D).trans (Equiv.subtypeEquiv
    ((groupEquiv (rowGroup D)).prodCongr (groupEquiv (colGroup D)))
    (p := fun p => (p.1.val,p.2.val) ∈ D) (q := fun p => allowed D p.1.1 p.2.1)
    (fun p => (allowed_iff D p.1 p.2).symm))

theorem grouped_row_eq {D : YoungDiagram} (p q : D.cells) :
    ((groupedCells D p).val.1 = (groupedCells D q).val.1) ↔ p.val.1 = q.val.1 := by
  change groupEquiv (rowGroup D) ((boundedCells D p).val.1) =
    groupEquiv (rowGroup D) ((boundedCells D q).val.1) ↔ _
  exact (groupEquiv (rowGroup D)).injective.eq_iff.trans Fin.ext_iff

theorem grouped_col_eq {D : YoungDiagram} (p q : D.cells) :
    ((groupedCells D p).val.2 = (groupedCells D q).val.2) ↔ p.val.2 = q.val.2 := by
  change groupEquiv (colGroup D) ((boundedCells D p).val.2) =
    groupEquiv (colGroup D) ((boundedCells D q).val.2) ↔ _
  exact (groupEquiv (colGroup D)).injective.eq_iff.trans Fin.ext_iff

theorem transport_group_coloring {D : YoungDiagram} {β : Type*}
    (c : _ → β) (hc : ∀ p q, p ≠ q → (p.val.1 = q.val.1 ∨ p.val.2 = q.val.2) → c p ≠ c q) :
    (∀ p q : D.cells, p ≠ q → (p.val.1 = q.val.1 ∨ p.val.2 = q.val.2) →
      c (groupedCells D p) ≠ c (groupedCells D q)) ∧
    ∀ t, Nat.card {p : D.cells // c (groupedCells D p) = t} = Nat.card {p // c p = t} := by
  constructor
  · intro p q hpq ha
    exact hc _ _ ((groupedCells D).injective.ne hpq)
      (ha.imp (grouped_row_eq p q).mpr (grouped_col_eq p q).mpr)
  · intro t
    exact Nat.card_congr (Equiv.subtypeEquiv (groupedCells D) (fun _ => Iff.rfl))

end FerrersHook

namespace FerrersHook

open Classical in
theorem diagram_integer_criterion (D : YoungDiagram) {β : Type*} [Fintype β] (ν : β → ℕ) :
    let h := fun i => Fintype.card {r // rowGroup D r = i}
    let w := fun j => Fintype.card {s // colGroup D s = j}
    (∃ c : D.cells → β,
      (∀ p q : D.cells, p ≠ q → (p.val.1 = q.val.1 ∨ p.val.2 = q.val.2) → c p ≠ c q) ∧
      ∀ t, Nat.card {p : D.cells // c p = t} = ν t) ↔
    ∃ m : Fin (D.rowLen 0 + 1) → Fin (D.colLen 0 + 1) → β → ℕ,
      (∀ i j, ∑ t, m i j t = if allowed D i j then h i * w j else 0) ∧
      (∀ i t, (∑ j, m i j t) ≤ h i) ∧ (∀ j t, (∑ i, m i j t) ≤ w j) ∧
      ∀ t, (∑ i, ∑ j, m i j t) = ν t := by
  classical
  dsimp only
  let e := groupedCells D
  constructor
  · rintro ⟨c,hc,hν⟩
    let d := c ∘ e.symm
    have hd : ∀ p q, p ≠ q → (p.val.1 = q.val.1 ∨ p.val.2 = q.val.2) → d p ≠ d q := by
      intro p q hpq ha
      apply hc _ _ (e.symm.injective.ne hpq)
      rcases ha with hr | hs
      · left; apply (grouped_row_eq _ _).mp; change (e (e.symm p)).val.1 = (e (e.symm q)).val.1
        simpa only [Equiv.apply_symm_apply] using hr
      · right; apply (grouped_col_eq _ _).mp; change (e (e.symm p)).val.2 = (e (e.symm q)).val.2
        simpa only [Equiv.apply_symm_apply] using hs
    obtain ⟨hb,hr,hs⟩ := general_outline_necessary d hd
    refine ⟨outlineBlockCount d,hb,hr,hs,fun t => (outline_color_count d t).trans ?_⟩
    exact (Nat.card_congr (Equiv.subtypeEquiv e.symm (fun _ => Iff.rfl))).trans (hν t)
  · rintro ⟨m,hb,hr,hs,hν⟩
    obtain ⟨d,hd,hm⟩ := exists_general_outline_coloring _ _ (allowed D) m hb hr hs
    obtain ⟨hc,hf⟩ := transport_group_coloring d hd
    refine ⟨d ∘ e,hc,fun t => (hf t).trans ?_⟩
    have hcounts : ∀ i j t, outlineBlockCount d i j t = m i j t := hm
    simpa only [← outline_color_count, hcounts] using hν t

end FerrersHook

namespace FerrersHook

theorem root_h1 : OMA.R_mo_203962_R3.H1 := by
  intro D N ν
  have h := @diagram_integer_criterion D (Fin N) inferInstance ν
  dsimp only at h ⊢
  simp only [← Nat.card_eq_fintype_card] at h ⊢
  have normalize_ite (p : Prop) (d : Decidable p) (x y : ℕ) :
      @ite ℕ p d x y = @ite ℕ p (Classical.propDecidable p) x y := by
    rw [Subsingleton.elim d (Classical.propDecidable p)]
  simp only [allowed, rowGroup, colGroup] at h
  simp only [normalize_ite] at h ⊢
  exact h

end FerrersHook

theorem OMA.solution : OMA.R_mo_203962_R3.H1 := FerrersHook.root_h1
