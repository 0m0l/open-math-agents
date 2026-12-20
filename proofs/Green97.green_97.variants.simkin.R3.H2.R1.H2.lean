import OMAReductions.R_Green97_green_97_variants_simkin_R3_H2_R1
import Mathlib

/-! Credit: @bigdegenenergy.

Complete one row and column at a time, recording the two inserted cells.
Each step destroys at most nine candidate absorbers for any given cell.
-/

namespace QueensCompletion

open Finset Green97

private abbrev Cell (n : ℕ) := Fin n × Fin n

private def plus {n : ℕ} (a : Cell n) : ℤ := (a.2.val : ℤ) + a.1.val
private def minus {n : ℕ} (a : Cell n) : ℤ := (a.2.val : ℤ) - a.1.val
private def Clear {n : ℕ} (a b : Cell n) : Prop := plus a ≠ plus b ∧ minus a ≠ minus b
private def Apart {n : ℕ} (a b : Cell n) : Prop := a.1 ≠ b.1 ∧ a.2 ≠ b.2 ∧ Clear a b
private def Good {n : ℕ} (B : Finset (Cell n)) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, a ≠ b → Apart a b

private def cross {n : ℕ} (u q : Cell n) : Cell n := (u.1, q.2)

private def Absorbs {n : ℕ} (B : Finset (Cell n)) (u q : Cell n) : Prop :=
  Clear (cross u q) (cross q u) ∧
    ∀ b ∈ B, Clear (cross u q) b ∧ Clear (cross q u) b

private def Eligible {n : ℕ} (k : ℕ) (B : Finset (Cell n)) : Prop :=
  B.card + k = n ∧ Good B ∧
    ∀ u : Cell n, ∃ S : Finset (Cell n), S ⊆ B ∧ 9*k ≤ S.card ∧
      ∀ q ∈ S, Absorbs B u q

private theorem apart_symm {n : ℕ} {a b : Cell n} (h : Apart a b) : Apart b a :=
  ⟨Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2.1, Ne.symm h.2.2.2⟩

private theorem good_insert {n : ℕ} {x : Cell n} {B : Finset (Cell n)}
    (hB : Good B) (hx : ∀ b ∈ B, Apart x b) : Good (insert x B) := by
  intro a ha b hb hab
  rcases mem_insert.mp ha with hax | haB
  · subst a
    rcases mem_insert.mp hb with hbx | hbB
    · exact (hab hbx.symm).elim
    · exact hx b hbB
  · rcases mem_insert.mp hb with hbx | hbB
    · subst b
      exact apart_symm (hx a haB)
    · exact hB a haB b hbB hab

private theorem coord_inj {n : ℕ} {B : Finset (Cell n)} (hB : Good B) :
    (Set.InjOn Prod.fst (B : Set (Cell n))) ∧ (Set.InjOn Prod.snd (B : Set (Cell n))) := by
  constructor <;> intro a ha b hb he <;> by_contra hn
  · exact (hB a ha b hb hn).1 he
  · exact (hB a ha b hb hn).2.1 he

private theorem fiber_small {α β : Type*} [DecidableEq β] (S : Finset α)
    (f : α → β) (z : β) (hf : Set.InjOn f (S : Set α)) :
    (S.filter (fun q => f q = z)).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have ha' := mem_filter.mp ha
  have hb' := mem_filter.mp hb
  exact hf ha'.1 hb'.1 (ha'.2.trans hb'.2.symm)

private def bad {n : ℕ} (S : Finset (Cell n)) (u z : Cell n) : Finset (Cell n) :=
  S.filter (fun q => plus (cross u q) = plus z) ∪
  S.filter (fun q => minus (cross u q) = minus z) ∪
  S.filter (fun q => plus (cross q u) = plus z) ∪
  S.filter (fun q => minus (cross q u) = minus z)

private theorem bad_small {n : ℕ} {B S : Finset (Cell n)} (hB : Good B) (hS : S ⊆ B)
    (u z : Cell n) : (bad S u z).card ≤ 4 := by
  have ⟨hr, hc⟩ := coord_inj hB
  have h₁ := fiber_small S (fun q => plus (cross u q)) (plus z) (by
    intro a ha b hb he
    apply hc (hS ha) (hS hb)
    apply Fin.ext
    simp only [plus, cross] at he
    omega)
  have h₂ := fiber_small S (fun q => minus (cross u q)) (minus z) (by
    intro a ha b hb he
    apply hc (hS ha) (hS hb)
    apply Fin.ext
    simp only [minus, cross] at he
    omega)
  have h₃ := fiber_small S (fun q => plus (cross q u)) (plus z) (by
    intro a ha b hb he
    apply hr (hS ha) (hS hb)
    apply Fin.ext
    simp only [plus, cross] at he
    omega)
  have h₄ := fiber_small S (fun q => minus (cross q u)) (minus z) (by
    intro a ha b hb he
    apply hr (hS ha) (hS hb)
    apply Fin.ext
    simp only [minus, cross] at he
    omega)
  unfold bad
  exact (card_union_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _) |>.trans (by omega)

private theorem clear_of_not_bad {n : ℕ} {S : Finset (Cell n)} {u q z : Cell n}
    (hq : q ∈ S) (h : q ∉ bad S u z) : Clear (cross u q) z ∧ Clear (cross q u) z := by
  simpa [bad, Clear, hq, not_or, and_assoc] using h

private theorem missing {n : ℕ} {B : Finset (Cell n)} (hB : B.card < n) (f : Cell n → Fin n) :
    ∃ i : Fin n, ∀ b ∈ B, i ≠ f b := by
  classical
  have hh : (B.image f).card < (univ : Finset (Fin n)).card := by
    simpa using (card_image_le (s := B) (f := f)).trans_lt hB
  obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card hh
  exact ⟨i, fun b hb he => hi (mem_image.mpr ⟨b, hb, he.symm⟩)⟩

private def undo {n : ℕ} (C : Finset (Cell n)) (x y : Cell n) : Finset (Cell n) :=
  insert (cross y x) ((C.erase x).erase y)

-- Completing one hole spends at most nine absorbers of any other cell.
private theorem step {n k : ℕ} {B : Finset (Cell n)} (h : Eligible (k+1) B) :
    ∃ C x y, Eligible k C ∧ undo C x y = B := by
  classical
  obtain ⟨hcard, hB, ha⟩ := h
  have hlt : B.card < n := by omega
  obtain ⟨i, hi⟩ := missing hlt Prod.fst
  obtain ⟨j, hj⟩ := missing hlt Prod.snd
  let u : Cell n := (i,j)
  obtain ⟨S, hSB, hSc, hSa⟩ := ha u
  have hne : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨q,hq⟩ := hne
  have hqB := hSB hq
  obtain ⟨hxy, hdiag⟩ := hSa q hq
  let x := cross u q
  let y := cross q u
  let D := B.erase q
  let C := insert x (insert y D)
  have xy : Apart x y := ⟨hi q hqB, (hj q hqB).symm, hxy⟩
  have hxn : x ∉ B := by
    intro hx
    exact (hi x hx) rfl
  have hyn : y ∉ B := by
    intro hy
    exact (hj y hy) rfl
  have hyD : y ∉ D := fun hy => hyn (mem_of_mem_erase hy)
  have hxD : x ∉ insert y D := by
    simp only [mem_insert, not_or]
    exact ⟨fun e => xy.1 (congrArg Prod.fst e), fun hx => hxn (mem_of_mem_erase hx)⟩
  refine ⟨C, x, y, ⟨?_, ?_, ?_⟩, ?_⟩
  · have hd := card_erase_add_one hqB
    dsimp only [C]
    rw [card_insert_of_notMem hxD, card_insert_of_notMem hyD]
    change D.card + 1 = B.card at hd
    omega
  · have hD : Good D := fun a ha b hb => hB a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
    apply good_insert (good_insert hD ?_)
    · intro b hb
      rcases mem_insert.mp hb with rfl | hb
      · exact xy
      · have hbB := mem_of_mem_erase hb
        exact ⟨hi b hbB, (hB q hqB b hbB (mem_erase.mp hb).1.symm).2.1, (hdiag b hbB).1⟩
    · intro b hb
      have hbB := mem_of_mem_erase hb
      exact ⟨(hB q hqB b hbB (mem_erase.mp hb).1.symm).1, hj b hbB, (hdiag b hbB).2⟩
  · intro v
    obtain ⟨T, hTB, hTc, hTa⟩ := ha v
    let L := ({q} : Finset (Cell n)) ∪ bad T v x ∪ bad T v y
    have hL : L.card ≤ 9 := by
      have h₁ := bad_small hB hTB v x
      have h₂ := bad_small hB hTB v y
      have h₃ := card_union_le ({q} : Finset (Cell n)) (bad T v x)
      have h₄ := card_union_le (({q} : Finset (Cell n)) ∪ bad T v x) (bad T v y)
      simp only [card_singleton] at h₃
      dsimp only [L]
      omega
    have hsplit : T.card ≤ (T \ L).card + L.card := by
      apply (card_le_card (t := (T \ L) ∪ L) ?_).trans (card_union_le _ _)
      intro a ha
      by_cases hh : a ∈ L
      · exact mem_union_right _ hh
      · exact mem_union_left _ (mem_sdiff.mpr ⟨ha, hh⟩)
    have live : ∀ r ∈ T \ L, r ∈ D ∧
        (Clear (cross v r) x ∧ Clear (cross r v) x) ∧
        (Clear (cross v r) y ∧ Clear (cross r v) y) := by
      intro r hr
      obtain ⟨hrT, hrL⟩ := mem_sdiff.mp hr
      simp only [L, mem_union, mem_singleton, not_or] at hrL
      exact ⟨mem_erase.mpr ⟨hrL.1.1, hTB hrT⟩,
        clear_of_not_bad hrT hrL.1.2, clear_of_not_bad hrT hrL.2⟩
    refine ⟨T \ L, fun r hr => mem_insert_of_mem (mem_insert_of_mem (live r hr).1), by omega, ?_⟩
    intro r hr
    obtain ⟨hrs, hrb⟩ := hTa r (mem_sdiff.mp hr).1
    refine ⟨hrs, ?_⟩
    intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact (live r hr).2.1
    rcases mem_insert.mp hb with rfl | hb
    · exact (live r hr).2.2
    · exact hrb b (mem_of_mem_erase hb)
  · unfold undo
    change insert q (((insert x (insert y D)).erase x).erase y) = B
    rw [erase_insert hxD, erase_insert hyD, insert_erase hqB]

private noncomputable def layer (n k : ℕ) : Finset (Finset (Cell n)) := by
  classical
  exact univ.filter (Eligible k)

private theorem mem_layer {n k : ℕ} {B : Finset (Cell n)} :
    B ∈ layer n k ↔ Eligible k B := by
  classical
  simp [layer]

private theorem full_perm {n : ℕ} {B : Finset (Cell n)} (hcard : B.card = n)
    (hB : Good B) : ∃ σ : Equiv.Perm (Fin n), IsQueens σ ∧
      ∀ a : Cell n, a ∈ B ↔ σ a.1 = a.2 := by
  classical
  let f : B → Fin n := fun b => b.val.1
  let g : B → Fin n := fun b => b.val.2
  have he : Fintype.card B = Fintype.card (Fin n) := by simpa using hcard
  obtain ⟨hf, hg⟩ := coord_inj hB
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2
    ⟨fun a b hab => Subtype.ext (hf a.property b.property hab), he⟩)
  let d := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2
    ⟨fun a b hab => Subtype.ext (hg a.property b.property hab), he⟩)
  let σ := e.symm.trans d
  have hrow (i : Fin n) : (e.symm i).val.1 = i := e.apply_symm_apply i
  have hcol (i : Fin n) : (e.symm i).val.2 = σ i := rfl
  have graph (i : Fin n) : (i, σ i) ∈ B := by
    have hh : (e.symm i).val = (i, σ i) := by
      exact Prod.ext (hrow i) (hcol i)
    exact hh ▸ (e.symm i).property
  refine ⟨σ, ⟨?_, ?_⟩, ?_⟩
  · intro i j heq
    by_contra hij
    have ha := hB (i, σ i) (graph i) (j, σ j) (graph j) (fun hh => hij (congrArg Prod.fst hh))
    exact ha.2.2.2 heq
  · intro i j heq
    by_contra hij
    have ha := hB (i, σ i) (graph i) (j, σ j) (graph j) (fun hh => hij (congrArg Prod.fst hh))
    exact ha.2.2.1 heq
  · intro a
    constructor
    · intro ha
      have hh : (a.1, σ a.1) = a := hf (graph a.1) ha rfl
      have heq := congrArg (fun p : Cell n => p.2) hh
      exact heq
    · intro hh
      simpa only [hh, Prod.mk.eta] using graph a.1

private theorem layer_zero (n : ℕ) : (layer n 0).card ≤ numQueens n := by
  classical
  let Q := univ.filter (IsQueens (n := n))
  have h (B : layer n 0) : ∃ σ : Equiv.Perm (Fin n), IsQueens σ ∧
      ∀ a : Cell n, a ∈ B.val ↔ σ a.1 = a.2 := by
    obtain ⟨hc, hg, _⟩ := mem_layer.mp B.property
    exact full_perm (by simpa using hc) hg
  choose σ hσ hg using h
  let f : layer n 0 → Q := fun B => ⟨σ B, mem_filter.mpr ⟨mem_univ _, hσ B⟩⟩
  have hf : Function.Injective f := by
    intro B D hBD
    have hs : σ B = σ D := congrArg Subtype.val hBD
    apply Subtype.ext
    ext a
    rw [hg B a, hg D a, hs]
  change (layer n 0).card ≤ Q.card
  rw [← Fintype.card_coe (layer n 0), ← Fintype.card_coe Q]
  exact Fintype.card_le_of_injective f hf

private theorem layer_succ (n k : ℕ) :
    (layer n (k+1)).card ≤ (layer n k).card * n^4 := by
  classical
  have h (B : layer n (k+1)) : ∃ C x y, Eligible k C ∧ undo C x y = B.val :=
    step (mem_layer.mp B.property)
  choose C x y hC hR using h
  let f : layer n (k+1) → layer n k × (Cell n × Cell n) :=
    fun B => (⟨C B, mem_layer.mpr (hC B)⟩, (x B, y B))
  have hf : Function.Injective f := by
    intro B D he
    have hh := congrArg (fun p : layer n k × (Cell n × Cell n) => undo p.1.val p.2.1 p.2.2) he
    change undo (C B) (x B) (y B) = undo (C D) (x D) (y D) at hh
    exact Subtype.ext ((hR B).symm.trans (hh.trans (hR D)))
  have hh := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_prod, pow_succ, Nat.mul_assoc] using hh

private theorem layer_bound (n k : ℕ) : (layer n k).card ≤ numQueens n * n^(4*k) := by
  induction k with
  | zero => simpa using layer_zero n
  | succ k ih =>
    calc
      _ ≤ (layer n k).card * n^4 := layer_succ n k
      _ ≤ (numQueens n * n^(4*k)) * n^4 := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [Nat.mul_succ, pow_add, Nat.mul_assoc]

end QueensCompletion

open QueensCompletion in
theorem OMA.solution : OMA.R_Green97_green_97_variants_simkin_R3_H2_R1.H2 := by
  classical
  intro n k A
  dsimp only
  intro h
  exact (Finset.card_le_card (show A ⊆ layer n k from fun B hB => mem_layer.mpr (h B hB))).trans
    (layer_bound n k)
