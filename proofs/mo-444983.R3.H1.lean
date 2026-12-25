import OMAReductions.R_mo_444983_R3
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Logic.Function.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Set.Card
import Mathlib.Data.List.Sort
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Range
import Mathlib.Data.Int.Cast.Field
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Module.Prod
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Push
/-! Adapted from accepted #214208 and #288385, credited to the original proof authors. -/

open scoped BigOperators

noncomputable section
open Finset
open scoped BigOperators
namespace Dec02Young

variable {Y : Type} (up down : Y → Finset Y)

private def walk (atStep : Y → Finset Y) : ℕ → Y → ℕ
  | 0, _ => 1
  | k+1, x => ∑ y ∈ atStep x, walk atStep k y

private def op (nbr : Y → Finset Y) (f : Y → ℕ) (x : Y) := ∑ y ∈ nbr x, f y

private theorem updown (hcomm : ∀ f : Y → ℕ, ∀ x,
    op up (op down f) x = f x + op down (op up f) x)
    (hdeg : ∀ x, (up x).card = (down x).card+1) (j : ℕ) (x : Y) :
    op up (walk down j) x = walk down (j+1) x + walk down j x + j*walk down (j-1) x := by
  induction j generalizing x with
  | zero => simp [op,walk,hdeg]
  | succ j ih =>
    change op up (op down (walk down j)) x = _
    rw [hcomm]
    have he : op down (op up (walk down j)) x =
        walk down (j+2) x + walk down (j+1) x + j*walk down (j-1+1) x := by
      change (∑ y ∈ down x, op up (walk down j) y) = _
      simp_rw [ih,Finset.sum_add_distrib,← Finset.mul_sum]
      rfl
    rw [he]
    cases j <;> simp only [Nat.succ_eq_add_one,Nat.zero_mul,add_zero,Nat.add_sub_cancel] <;> ring

end Dec02Young
end

noncomputable section
open Finset YoungDiagram
open scoped BigOperators
namespace Dec02Young

private def step (a b : YoungDiagram) : Prop := a ≤ b ∧ b.cells.card = a.cells.card+1

private theorem colrow_bound (a : YoungDiagram) {x y : ℕ} (h : (x,y) ∈ a) :
    x<a.cells.card ∧ y<a.cells.card := by
  have hy : (x,0) ∈ a := a.up_left_mem le_rfl (Nat.zero_le _) h
  have hx : (0,y) ∈ a := a.up_left_mem (Nat.zero_le _) le_rfl h
  have hcs : (a.col 0).card ≤ a.cells.card := Finset.card_le_card ((filter_subset _ a.cells) : a.col 0 ⊆ a.cells)
  have hrs : (a.row 0).card ≤ a.cells.card := Finset.card_le_card ((filter_subset _ a.cells) : a.row 0 ⊆ a.cells)
  rw [←colLen_eq_card] at hcs
  rw [←rowLen_eq_card] at hrs
  exact ⟨lt_of_lt_of_le (mem_iff_lt_colLen.mp hy) hcs,lt_of_lt_of_le (mem_iff_lt_rowLen.mp hx) hrs⟩

private def box (n : ℕ) := Finset.range n ×ˢ Finset.range n
private theorem cells_box (a : YoungDiagram) {n : ℕ} (hn : a.cells.card ≤ n) : a.cells ⊆ box n := by
  rintro ⟨x,y⟩ hx
  obtain ⟨h1,h2⟩ := colrow_bound a hx
  simpa [box] using And.intro (lt_of_lt_of_le h1 hn) (lt_of_lt_of_le h2 hn)

private theorem finite_le (n : ℕ) : {a : YoungDiagram | a.cells.card ≤ n}.Finite := by
  apply Set.Finite.of_injOn (f := YoungDiagram.cells)
      (t := ((box n).powerset : Set (Finset (ℕ×ℕ))))
  · intro a ha
    exact Finset.mem_powerset.mpr (cells_box a ha)
  · intro a _ b _ he
    exact YoungDiagram.ext he
  · exact Finset.finite_toSet _

private theorem step_up_finite (a : YoungDiagram) : {b | step a b}.Finite :=
  (finite_le (a.cells.card+1)).subset fun b hb => (show step a b from hb).2.le

private theorem step_down_finite (b : YoungDiagram) : {a | step a b}.Finite :=
  (finite_le b.cells.card).subset fun a ha => Finset.card_le_card (cells_subset_iff.mpr (show step a b from ha).1)

private def upper (a : YoungDiagram) := (step_up_finite a).toFinset
private def lower (a : YoungDiagram) := (step_down_finite a).toFinset

@[simp] private theorem mem_upper {a b : YoungDiagram} : b ∈ upper a ↔ step a b := by simp [upper]
@[simp] private theorem mem_lower {a b : YoungDiagram} : a ∈ lower b ↔ step a b := by simp [lower]

private theorem one_cell {a b : YoungDiagram} (h : step a b) : ∃ t, t ∉ a ∧ b.cells = insert t a.cells := by
  classical
  obtain ⟨t,ht⟩ := Finset.card_eq_one.mp (show (b.cells \ a.cells).card = 1 by
      rw [Finset.card_sdiff_of_subset (cells_subset_iff.mpr h.1),h.2,Nat.add_sub_cancel_left])
  have hm : t ∈ b.cells \ a.cells := by simp [ht]
  refine ⟨t,(Finset.mem_sdiff.mp hm).2,?_⟩
  rw [← Finset.sdiff_union_of_subset (cells_subset_iff.mpr h.1),ht]
  simp

private theorem offdiag {a b c : YoungDiagram} (hb : step a b) (hc : step c b) (hne : a ≠ c) :
    step (a⊓c) a ∧ step (a⊓c) c ∧ b = a⊔c := by
  have hr : a.cells.card = c.cells.card := by have := hb.2;have := hc.2;omega
  have hj : a ⊔ c ≤ b := sup_le hb.1 hc.1
  have hlt : a < a⊔c := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro he
    have he' : c ≤ a := by rw [he]; exact le_sup_right
    exact hne (YoungDiagram.ext ((Finset.eq_of_subset_of_card_le (cells_subset_iff.mpr he') (by omega)).symm))
  have hs := Finset.card_lt_card (cells_ssubset_iff.mpr hlt)
  have hle := Finset.card_le_card (cells_subset_iff.mpr hj)
  have hc' := hb.2
  have hsb : (a⊔c).cells.card = b.cells.card := by omega
  have eq : a⊔c=b := YoungDiagram.ext (Finset.eq_of_subset_of_card_le (cells_subset_iff.mpr hj) hsb.ge)
  have hv := Finset.card_union_add_card_inter a.cells c.cells
  rw [← cells_sup,← cells_inf,eq] at hv
  exact ⟨⟨inf_le_left,by omega⟩,⟨inf_le_right,by omega⟩,eq.symm⟩

end Dec02Young
end

noncomputable section
open Finset YoungDiagram
open scoped BigOperators
namespace Dec02Young

private def cuts (a : YoungDiagram) (i : ℕ) := a.rowLen (i+1) < a.rowLen i
private def tops (a : YoungDiagram) (i : ℕ) := ∀ j, j+1=i → cuts a j

private def addAt (a : YoungDiagram) (i : ℕ) (h : tops a i) : YoungDiagram where
  cells := insert (i,a.rowLen i) a.cells
  isLowerSet := by
    rintro ⟨r,s⟩ ⟨x,y⟩ hl hr
    simp only [Finset.mem_coe,Finset.mem_insert] at hr ⊢
    rcases hr with he | hm
    · injection he with eri ers
      subst r; subst s
      obtain ⟨hx,hy⟩ := Prod.mk_le_mk.mp hl
      by_cases he : x=i
      · subst x
        rcases hy.eq_or_lt with he | hlt
        · exact Or.inl (Prod.ext rfl he)
        · exact Or.inr (mem_iff_lt_rowLen.mpr hlt)
      · right
        have hi : i-1+1=i := by omega
        have hcut := h (i-1) hi
        unfold cuts at hcut; rw [hi] at hcut
        exact mem_iff_lt_rowLen.mpr (hy.trans_lt (hcut.trans_le (a.rowLen_anti x (i-1) (by omega))))
    · exact Or.inr (a.isLowerSet hl hm)

private def delAt (a : YoungDiagram) (i : ℕ) (h : cuts a i) : YoungDiagram where
  cells := a.cells.erase (i,a.rowLen i-1)
  isLowerSet := by
    rintro ⟨r,s⟩ ⟨x,y⟩ hl hr
    simp only [Finset.mem_coe,Finset.mem_erase,ne_eq] at hr ⊢
    refine ⟨?_,a.isLowerSet hl hr.2⟩
    intro he
    injection he with hxi hyi
    subst x; subst y
    obtain ⟨h1,h2⟩ := Prod.mk_le_mk.mp hl
    have hs := mem_iff_lt_rowLen.mp (show (r,s) ∈ a from hr.2)
    by_cases hr' : r=i
    · subst r
      have he' : s = a.rowLen i-1 := by omega
      exact hr.1 (Prod.ext rfl he')
    · have hlt : i+1 ≤ r := by omega
      have hlen := a.rowLen_anti _ _ hlt
      unfold cuts at h
      omega

private theorem addAt_step (a : YoungDiagram) (i : ℕ) (h : tops a i) : step a (addAt a i h) := by
  refine ⟨cells_subset_iff.mp (Finset.subset_insert _ _),?_⟩
  exact Finset.card_insert_of_notMem (fun hd => (lt_irrefl _) (mem_iff_lt_rowLen.mp hd))

private theorem delAt_step (a : YoungDiagram) (i : ℕ) (h : cuts a i) : step (delAt a i h) a := by
  refine ⟨cells_subset_iff.mp (Finset.erase_subset _ _),?_⟩
  symm
  apply Finset.card_erase_add_one
  apply mem_iff_lt_rowLen.mpr
  unfold cuts at h
  omega

private theorem upper_repr {a b : YoungDiagram} (hb : step a b) : ∃ i, ∃ h : tops a i, b = addAt a i h := by
  obtain ⟨⟨i,j⟩,hna,hcells⟩ := one_cell hb
  have him : (i,j) ∈ b := by change (i,j) ∈ b.cells; rw [hcells]; exact Finset.mem_insert_self _ _
  have oldCell (x y : ℕ) (h : (x,y) ∈ b) (hne : (x,y) ≠ (i,j)) : (x,y) ∈ a := by
    change (x,y) ∈ b.cells at h
    rw [hcells,Finset.mem_insert] at h
    exact h.resolve_left hne
  have jeq : j=a.rowLen i := by
    have hnlt : ¬ j < a.rowLen i := mt mem_iff_lt_rowLen.mpr hna
    by_contra he
    have hm : (i,a.rowLen i) ∈ b := b.up_left_mem le_rfl (by omega) him
    exact (lt_irrefl _) (mem_iff_lt_rowLen.mp (oldCell _ _ hm (fun h => he (congrArg Prod.snd h).symm)))
  subst j
  refine ⟨i,?_,YoungDiagram.ext hcells⟩
  intro x hx
  subst i
  have hm := b.up_left_mem (Nat.le_succ x) le_rfl him
  exact mem_iff_lt_rowLen.mp (oldCell _ _ hm (fun h => by have := congrArg Prod.fst h; simp at this))

private theorem lower_repr {a b : YoungDiagram} (hb : step b a) : ∃ i, ∃ h : cuts a i, b = delAt a i h := by
  obtain ⟨⟨i,j⟩,hnb,hcells⟩ := one_cell hb
  have him : (i,j) ∈ a := by change (i,j) ∈ a.cells; rw [hcells]; exact Finset.mem_insert_self _ _
  have oldCell (x y : ℕ) (h : (x,y) ∈ a) (hne : (x,y) ≠ (i,j)) : (x,y) ∈ b := by
    change (x,y) ∈ a.cells at h
    rw [hcells,Finset.mem_insert] at h
    exact h.resolve_left hne
  have jeq : j+1 = a.rowLen i := by
    have hj := mem_iff_lt_rowLen.mp him
    by_contra he
    have hm : (i,j+1) ∈ a := mem_iff_lt_rowLen.mpr (by omega)
    exact hnb (b.up_left_mem le_rfl (Nat.le_succ _) (oldCell _ _ hm (by simp)))
  have cut : cuts a i := by
    unfold cuts
    by_contra! h
    have hm : (i+1,j) ∈ a := mem_iff_lt_rowLen.mpr (by omega)
    exact hnb (b.up_left_mem (Nat.le_succ _) le_rfl (oldCell _ _ hm (by simp)))
  have hsub : a.rowLen i-1=j := by omega
  refine ⟨i,cut,YoungDiagram.ext ?_⟩
  change b.cells = a.cells.erase (i,a.rowLen i-1)
  rw [hsub,hcells,Finset.erase_insert (show (i,j) ∉ b.cells from hnb)]

end Dec02Young
end

noncomputable section
open Finset YoungDiagram
open scoped BigOperators
namespace Dec02Young
local instance : DecidableEq YoungDiagram := Classical.decEq _

private theorem cut_top {a : YoungDiagram} {i : ℕ} (h : cuts a i) : tops a (i+1) := by
  intro j hj
  have e : j=i := by omega
  subst j
  exact h

private theorem addAt_inj {a : YoungDiagram} {i j : ℕ} {hi : tops a i} {hj : tops a j}
    (he : addAt a i hi = addAt a j hj) : i=j := by
  have hm : (i,a.rowLen i) ∈ (addAt a i hi).cells := by simp [addAt]
  rw [he] at hm
  change (i,a.rowLen i) ∈ insert (j,a.rowLen j) a.cells at hm
  rcases Finset.mem_insert.mp hm with he | hm
  · exact congrArg Prod.fst he
  · exact ((lt_irrefl _) (mem_iff_lt_rowLen.mp hm)).elim

private theorem delAt_inj {a : YoungDiagram} {i j : ℕ} {hi : cuts a i} {hj : cuts a j}
    (he : delAt a i hi = delAt a j hj) : i=j := by
  by_contra hn
  have hm : (i,a.rowLen i-1) ∈ (delAt a j hj).cells := by
    change (i,a.rowLen i-1) ∈ a.cells.erase (j,a.rowLen j-1)
    refine Finset.mem_erase.mpr ⟨fun he => hn (congrArg Prod.fst he),?_⟩
    apply mem_iff_lt_rowLen.mpr
    unfold cuts at hi
    omega
  rw [←he] at hm
  exact (Finset.notMem_erase _ _) hm

private theorem gDeg (a : YoungDiagram) : (upper a).card = (lower a).card+1 := by
  classical
  let ht : tops a 0 := fun j e => by omega
  let t := addAt a 0 ht
  have htm : t ∈ upper a := mem_upper.mpr (addAt_step _ _ _)
  have get (b : YoungDiagram) (hb : b ∈ lower a) := lower_repr (mem_lower.mp hb)
  let row (b : YoungDiagram) (hb : b ∈ lower a) := (get b hb).choose
  have rowQ (b : YoungDiagram) (hb : b ∈ lower a) : ∃ h : cuts a (row b hb), b = delAt a (row b hb) h := (get b hb).choose_spec
  let f (b : YoungDiagram) (hb : b ∈ lower a) := addAt a (row b hb+1) (cut_top (rowQ b hb).choose)
  have eqCard : (lower a).card = ((upper a).erase t).card := by
    refine Finset.card_bij f ?_ ?_ ?_
    · intro b hb
      refine Finset.mem_erase.mpr ⟨?_,mem_upper.mpr (addAt_step _ _ _)⟩
      intro e
      have hf : row b hb+1=0 := addAt_inj e
      omega
    · intro b hb c hc e
      have he : row b hb = row c hc := Nat.succ.inj (addAt_inj e)
      obtain ⟨h1,bEq⟩ := rowQ b hb
      obtain ⟨h2,cEq⟩ := rowQ c hc
      rw [bEq,cEq]
      congr 1
    · intro c hc
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hc
      obtain ⟨j,hj,hc⟩ := upper_repr (mem_upper.mp hm)
      have hn : j ≠ 0 := by
        intro e
        subst j
        apply hne
        exact hc
      obtain ⟨i,rfl⟩ : ∃ i, j=i+1 := ⟨j-1,by omega⟩
      let b := delAt a i (hj _ rfl)
      have hb : b ∈ lower a := mem_lower.mpr (delAt_step _ _ _)
      refine ⟨b,hb,?_⟩
      have hi : row b hb = i := delAt_inj (rowQ b hb).choose_spec.symm
      rw [hc]
      change addAt a (row b hb+1) _ = addAt a (i+1) _
      congr 2
  rw [eqCard,Finset.card_erase_add_one htm]

private theorem hasLower (a : YoungDiagram) (h : 0 < a.cells.card) : ∃ b ∈ lower a, True := by
  obtain ⟨⟨r,s⟩,hm⟩ := Finset.card_pos.mp h
  have hr0 : 0 < a.rowLen 0 := mem_iff_lt_rowLen.mp (a.up_left_mem (Nat.zero_le r) (Nat.zero_le s) hm)
  have ex : ∃ j, a.rowLen j = 0 := by
    refine ⟨a.cells.card,Nat.eq_zero_of_not_pos fun p => ?_⟩
    have hm : (a.cells.card,0) ∈ a := mem_iff_lt_rowLen.mpr p
    have hb := colrow_bound a hm
    exact (lt_irrefl _) hb.1
  let j := Nat.find ex
  have hj : a.rowLen j = 0 := Nat.find_spec ex
  have hjp : 0 < j := by
    by_contra! hle
    have eq : j=0 := by omega
    rw [eq] at hj
    omega
  have hi : j-1+1=j := by omega
  have hc : cuts a (j-1) := by
    unfold cuts
    rw [hi,hj]
    exact Nat.pos_of_ne_zero (Nat.find_min ex (show j-1 < j by omega))
  exact ⟨delAt a (j-1) hc,mem_lower.mpr (delAt_step _ _ _),trivial⟩

end Dec02Young
end

noncomputable section
open Finset YoungDiagram
open scoped BigOperators
namespace Dec02Young
local instance : DecidableEq YoungDiagram := Classical.decEq _

private theorem offdiag_rev {a b d : YoungDiagram} (ha : step d a) (hb : step d b) (hne : a ≠ b) :
    step a (a⊔b) ∧ step b (a⊔b) ∧ d = a⊓b := by
  have hr : a.cells.card = b.cells.card := by rw [ha.2,hb.2]
  have hj : d ≤ a⊓b := le_inf ha.1 hb.1
  have hlt : a⊓b < a := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro he
    have he' : a ≤ b := by rw [←he]; exact inf_le_right
    exact hne (YoungDiagram.ext (Finset.eq_of_subset_of_card_le (cells_subset_iff.mpr he') (by omega)))
  have hs := Finset.card_lt_card (cells_ssubset_iff.mpr hlt)
  have hle := Finset.card_le_card (cells_subset_iff.mpr hj)
  have hc' := ha.2
  have eq : d=a⊓b := YoungDiagram.ext (Finset.eq_of_subset_of_card_le (cells_subset_iff.mpr hj) (by omega))
  have hv := Finset.card_union_add_card_inter a.cells b.cells
  rw [← cells_sup,← cells_inf,←eq] at hv
  exact ⟨⟨le_sup_left,by omega⟩,⟨le_sup_right,by omega⟩,eq⟩

private theorem cancel_offdiag (f : YoungDiagram → ℕ) (a : YoungDiagram) :
    (∑ b ∈ upper a, ∑ c ∈ (lower b).erase a, f c) =
      (∑ b ∈ lower a, ∑ c ∈ (upper b).erase a, f c) := by
  classical
  rw [Finset.sum_sigma' (upper a) (fun b => (lower b).erase a) (fun _ c => f c),
    Finset.sum_sigma' (lower a) (fun b => (upper b).erase a) (fun _ c => f c)]
  refine Finset.sum_bij' (fun c _ => ⟨a⊓c.2,c.2⟩) (fun c _ => ⟨a⊔c.2,c.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro ⟨b,c⟩ h
    simp only [Finset.mem_sigma,Finset.mem_erase,mem_lower,mem_upper] at h ⊢
    obtain ⟨h1,h2,h3⟩ := h
    obtain ⟨h4,h5,_⟩ := offdiag h1 h3 h2.symm
    exact ⟨h4,h2,h5⟩
  · intro ⟨b,c⟩ h
    simp only [Finset.mem_sigma,Finset.mem_erase,mem_lower,mem_upper] at h ⊢
    obtain ⟨h1,h2,h3⟩ := h
    obtain ⟨h4,h5,_⟩ := offdiag_rev h1 h3 h2.symm
    exact ⟨h4,h2,h5⟩
  · intro ⟨b,c⟩ h
    simp only [Finset.mem_sigma,Finset.mem_erase,mem_lower,mem_upper] at h
    obtain ⟨_,_,he⟩ := offdiag h.1 h.2.2 h.2.1.symm
    cases he
    rfl
  · intro ⟨b,c⟩ h
    simp only [Finset.mem_sigma,Finset.mem_erase,mem_lower,mem_upper] at h
    obtain ⟨_,_,he⟩ := offdiag_rev h.1 h.2.2 h.2.1.symm
    cases he
    rfl
  · intros; rfl

private theorem comm_of_deg (hdeg : ∀ a : YoungDiagram, (upper a).card = (lower a).card+1)
    (f : YoungDiagram → ℕ) (a : YoungDiagram) :
    op upper (op lower f) a = f a + op lower (op upper f) a := by
  classical
  have eqU : ∀ b ∈ upper a, (∑ c ∈ lower b, f c) = (∑ c ∈ (lower b).erase a, f c) + f a := by
    intro b hb
    exact (Finset.sum_erase_add _ _ (mem_lower.mpr (mem_upper.mp hb))).symm
  have eqD : ∀ b ∈ lower a, (∑ c ∈ upper b, f c) = (∑ c ∈ (upper b).erase a, f c) + f a := by
    intro b hb
    exact (Finset.sum_erase_add _ _ (mem_upper.mpr (mem_lower.mp hb))).symm
  unfold op
  rw [Finset.sum_congr rfl eqU,Finset.sum_congr rfl eqD,Finset.sum_add_distrib,Finset.sum_add_distrib]
  rw [cancel_offdiag]
  simp [hdeg]
  ring

end Dec02Young
end

noncomputable section
open Finset
open scoped BigOperators
namespace Dec02Young

variable {Y : Type} (B : Y → Finset Y)
private def chains (x : Y) (k : ℕ) : Set (Fin (k+1) → Y) :=
  {c | c 0=x ∧ ∀ i : Fin k, c i.succ ∈ B (c i.castSucc)}

private def singletonPath (x : Y) : chains B x 0 ≃ Unit where
  toFun := fun _ => ()
  invFun := fun _ => ⟨fun _ => x,⟨rfl,Fin.elim0⟩⟩
  left_inv := by
    intro c
    apply Subtype.ext
    funext j
    have hj : j=0 := Fin.eq_of_val_eq (by have := j.isLt; simp at this; omega)
    rw [hj]
    exact c.2.1.symm
  right_inv := by intro u; cases u; rfl

private def pathEquiv (x : Y) (k : ℕ) :
    chains B x (k+1) ≃ Σ y : B x, chains B y k where
  toFun := by
    intro c
    have h0 := c.2.2 (0 : Fin (k+1))
    have hb : (c.1 (0 : Fin (k+1)).succ) ∈ B x := by simpa [c.2.1] using h0
    refine ⟨⟨c.1 (0 : Fin (k+1)).succ,hb⟩,⟨Fin.tail c.1,rfl,?_⟩⟩
    intro i
    have hi := c.2.2 i.succ
    exact hi
  invFun := by
    rintro ⟨y,d⟩
    refine ⟨Fin.cons x d.1,by simp,?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [d.2.1] using y.2
    · simpa using d.2.2 j
  left_inv := by
    intro c
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using c.2.1.symm
    · simp [Fin.tail]
  right_inv := by
    rintro ⟨y,d⟩
    rcases y with ⟨y,hy⟩
    rcases d with ⟨d,hd⟩
    apply Sigma.subtype_ext
    · apply Subtype.ext
      change Fin.cons (α := fun _ => Y) x d (0 : Fin (k+1)).succ = y
      simpa using hd.1
    · exact Fin.tail_cons (α := fun _ => Y) x d

private theorem finPaths (k : ℕ) (x : Y) : Finite (chains B x k) := by
  induction k generalizing x with
  | zero => exact Finite.of_equiv Unit (singletonPath B x).symm
  | succ k ih =>
    letI (y : B x) := ih y
    exact Finite.of_equiv _ (pathEquiv B x k).symm

private theorem countPaths (k : ℕ) (x : Y) : (chains B x k).ncard = walk B k x := by
  induction k generalizing x with
  | zero =>
    change Nat.card (chains B x 0) = 1
    exact (Nat.card_congr (singletonPath B x)).trans (by simp)
  | succ k ih =>
    change Nat.card (chains B x (k+1)) = _
    rw [Nat.card_congr (pathEquiv B x k)]
    letI (y : B x) := finPaths B k y
    rw [Nat.card_sigma]
    simpa only [Nat.card_coe_set_eq,ih,walk,Finset.sum_coe_sort]

end Dec02Young
end

noncomputable section
open Finset Polynomial
open scoped BigOperators Polynomial
namespace Dec02Young

variable {Y : Type} (up down : Y → Finset Y)
private def raise (p : ℕ[X]) : ℕ[X] := X*p+p+p.derivative
private def coefPoly : ℕ → ℕ[X]
  | 0 => 1
  | k+1 => raise (coefPoly k)

private def evalWalk (p : ℕ[X]) (x : Y) := p.sum fun j c => c*walk down j x

private theorem evalAdd (p q : ℕ[X]) (x : Y) : evalWalk down (p+q) x = evalWalk down p x + evalWalk down q x := by
  unfold evalWalk
  apply Polynomial.sum_add_index <;> simp [add_mul]

private theorem evalMon (j c : ℕ) (x : Y) : evalWalk down (monomial j c) x = c*walk down j x := by
  unfold evalWalk
  exact Polynomial.sum_monomial_index _ _ (by simp)

private theorem evalRaise (he : ∀ j x, op up (walk down j) x =
      walk down (j+1) x + walk down j x + j*walk down (j-1) x)
    (p : ℕ[X]) (x : Y) : op up (evalWalk down p) x = evalWalk down (raise p) x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have heq : raise (p+q)=raise p+raise q := by unfold raise; rw [mul_add,map_add]; ac_rfl
    rw [heq,evalAdd,←hp,←hq]
    unfold op
    simp_rw [evalAdd,Finset.sum_add_distrib]
  | monomial j c =>
    have hs : op up (evalWalk down (monomial j c)) x = c*op up (walk down j) x := by
      unfold op
      simp_rw [evalMon,← Finset.mul_sum]
    rw [hs,he]
    simp only [raise, X_mul_monomial, derivative_monomial,Nat.cast_id,evalAdd,evalMon]
    ring

private theorem evalCoeffs (he : ∀ j x, op up (walk down j) x =
      walk down (j+1) x + walk down j x + j*walk down (j-1) x)
    (k : ℕ) (x : Y) : walk up k x = evalWalk down (coefPoly k) x := by
  induction k generalizing x with
  | zero =>
    change 1 = evalWalk down 1 x
    rw [← monomial_zero_one, evalMon,walk,mul_one]
  | succ k ih =>
    change op up (walk up k) x = evalWalk down (raise (coefPoly k)) x
    rw [show walk up k = evalWalk down (coefPoly k) from funext ih,evalRaise up down he]

private theorem topCoeffs (k : ℕ) : (coefPoly k).natDegree ≤ k ∧ (coefPoly k).coeff k = 1 := by
  induction k with
  | zero => simp [coefPoly]
  | succ k ih =>
    obtain ⟨hb,ht⟩ := ih
    let p := coefPoly k
    have hb' : p.natDegree ≤ k := hb
    have ht' : p.coeff k=1 := ht
    have hp : p ≠ 0 := by intro e; rw [e,coeff_zero] at ht'; contradiction
    have hd := p.natDegree_derivative_le
    have hp' : p.derivative.natDegree ≤ k := by omega
    change (raise p).natDegree ≤ k+1 ∧ (raise p).coeff (k+1)=1
    constructor
    · unfold raise
      apply natDegree_add_le_of_degree_le
      · apply natDegree_add_le_of_degree_le
        · rw [natDegree_X_mul hp]; omega
        · omega
      · omega
    · simp only [raise,coeff_add,coeff_X_mul,ht',coeff_eq_zero_of_natDegree_lt (show p.natDegree<k+1 by omega),
        coeff_eq_zero_of_natDegree_lt (show p.derivative.natDegree<k+1 by omega), add_zero]

private theorem triangular (he : ∀ j x, op up (walk down j) x =
      walk down (j+1) x + walk down j x + j*walk down (j-1) x) :
    ∃ A : ℕ → ℕ → ℕ, ∀ x k, walk up k x = walk down k x + ∑ j ∈ range k, A k j * walk down j x := by
  refine ⟨fun k j => (coefPoly k).coeff j,?_⟩
  intro x k
  obtain ⟨hdeg,hmon⟩ := topCoeffs k
  rw [evalCoeffs up down he]
  unfold evalWalk
  rw [Polynomial.sum_over_range' _ (by simp) (k+1) (by omega),Finset.sum_range_succ,hmon,one_mul,add_comm]

end Dec02Young
end


noncomputable section
open Finset YoungDiagram
open scoped BigOperators
namespace Dec02Young

private theorem fullDepth (a : YoungDiagram) : 0 < walk lower a.cells.card a := by
  have aux (n : ℕ) (b : YoungDiagram) (hb : b.cells.card = n) : 0 < walk lower n b := by
    induction n generalizing b with
    | zero => simp [walk]
    | succ n ih =>
      obtain ⟨c,hc,_⟩ := hasLower b (by omega)
      have hn : c.cells.card=n := by have := (mem_lower.mp hc).2; omega
      have hp := ih c hn
      rw [walk]
      exact hp.trans_le (Finset.single_le_sum (fun y _ => Nat.zero_le (walk lower n y)) hc)
  exact aux _ _ rfl

private theorem noDepth (n : ℕ) (a : YoungDiagram) (ha : a.cells.card < n) : walk lower n a = 0 := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    rw [walk]
    apply Finset.sum_eq_zero
    intro b hb
    apply ih
    have := (mem_lower.mp hb).2
    omega

private def downCount (a : YoungDiagram) (k : ℕ) : ℕ :=
    {c : Fin (k+1) → YoungDiagram | c 0=a ∧ ∀ i : Fin k,
      c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card=(c i.succ).cells.card+1}.ncard

private theorem downEq (a : YoungDiagram) (k : ℕ) : downCount a k = walk lower k a := by
  rw [← countPaths]
  unfold downCount
  congr 1
  ext c
  simp only [chains, Set.mem_setOf_eq, mem_lower, step]

private theorem upEq (a : YoungDiagram) (k : ℕ) : OMA.S_mo_444983.ext a k = walk upper k a := by
  rw [← countPaths]
  unfold OMA.S_mo_444983.ext
  congr 1
  ext c
  simp only [chains, Set.mem_setOf_eq, mem_upper, step]

end Dec02Young
end







































/- Module CellJet -/
section
open scoped Polynomial BigOperators
open Polynomial Finset

namespace YoungBand
noncomputable def cellFactor (u : ℚ) : ℚ[X] :=
  1 - X^2 - C (2*u)*X^3 - C (3*u^2)*X^4

theorem cellFactor_low (u : ℚ) (p : ℚ[X]) :
    ((cellFactor u*p).coeff 0=p.coeff 0) ∧
    ((cellFactor u*p).coeff 1=p.coeff 1) ∧
    ((cellFactor u*p).coeff 2=p.coeff 2-p.coeff 0) ∧
    ((cellFactor u*p).coeff 3=p.coeff 3-p.coeff 1-2*u*p.coeff 0) ∧
    ((cellFactor u*p).coeff 4=p.coeff 4-p.coeff 2-2*u*p.coeff 1-3*u^2*p.coeff 0) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    norm_num [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
      cellFactor,coeff_sub,coeff_one,coeff_X_pow,coeff_C_mul,coeff_zero_eq_eval_zero] <;> ring

theorem cell_product_jet {α : Type*} (S : Finset α) (u : α → ℚ) :
    let p := ∏ i ∈ S, cellFactor (u i)
    p.coeff 0=1 ∧ p.coeff 1=0 ∧ p.coeff 2=-(S.card : ℚ) ∧
      p.coeff 3= -2*(∑ i ∈ S, u i) ∧
      p.coeff 4= (S.card : ℚ)*(S.card-1)/2-3*(∑ i ∈ S,(u i)^2) := by
  classical
  induction S using Finset.induction_on with
  | empty => norm_num [coeff_one]
  | @insert i S hi ih =>
    simp only [prod_insert hi]
    obtain ⟨h0,h1,h2,h3,h4⟩ := ih
    have ⟨p0,p1,p2,p3,p4⟩ := cellFactor_low (u i) (∏ j ∈ S, cellFactor (u j))
    rw [p0,p1,p2,p3,p4,h0,h1,h2,h3,h4]
    simp only [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,sum_insert hi]
    repeat' apply And.intro
    all_goals first | trivial | ring

end YoungBand


end


/- Module RationalJet -/
section
open scoped Polynomial BigOperators
open Polynomial Finset

namespace YoungBand

noncomputable def jetLin (u : ℚ) : ℚ[X] := 1 - C u * X
noncomputable def nodeJet (u r : ℚ) : ℚ[X] := C r * X^2 + C (r*u)*X^3 + C (r*u^2)*X^4


theorem jet_sub_mul {a b c d : ℚ[X]} (h : ((X : ℚ[X])^5) ∣ a-b) (k : ((X : ℚ[X])^5) ∣ c-d) :
    ((X : ℚ[X])^5) ∣ a*c-b*d := by
  rw [show a*c-b*d=(a-b)*c+b*(c-d) by ring]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right k _)

theorem jet_sub_prod {α : Type*} (s : Finset α) (a b : α → ℚ[X])
    (h : ∀ i ∈ s, ((X : ℚ[X])^5) ∣ a i - b i) : ((X : ℚ[X])^5) ∣ (∏ i ∈ s,a i) - ∏ i ∈ s,b i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simpa only [prod_insert hi] using
      jet_sub_mul (h i (mem_insert_self i s)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem cell_residual (u : ℚ) :
    ((X : ℚ[X])^5) ∣ (jetLin u)^2 - X^2 - cellFactor u * (jetLin u)^2 := by
  refine ⟨C (-(4*u^3)) + C (3*u^4)*X, ?_⟩
  unfold jetLin cellFactor
  simp only [map_mul, map_pow, map_neg, map_ofNat]
  ring

theorem node_residual (u r : ℚ) : ((X : ℚ[X])^5) ∣ C r * X^2 - nodeJet u r * jetLin u := by
  refine ⟨C (r*u^3), ?_⟩
  unfold nodeJet jetLin
  simp only [map_mul, map_pow]
  ring

theorem clear_jet_const {p q : ℚ[X]} (hq : q.coeff 0 = 1) (h : ((X : ℚ[X])^5) ∣ p*q) : ((X : ℚ[X])^5) ∣ p := by
  have h' : X ∣ q-1 := by
    rw [X_dvd_iff,coeff_sub,hq]
    simp
  obtain ⟨r,hr⟩ := h'
  have hc : IsCoprime (X:ℚ[X]) q := ⟨-r,1,by linear_combination hr⟩
  exact (hc.pow_left (m := 5)).dvd_of_dvd_mul_right h

theorem nodeJet_sum {α : Type*} (s : Finset α) (y r : α → ℚ) :
    (∑ i ∈ s,nodeJet (y i) (r i)) =
     C (∑ i ∈ s,r i)*X^2 + C (∑ i ∈ s,r i*y i)*X^3 + C (∑ i ∈ s,r i*(y i)^2)*X^4 := by
  simp only [nodeJet, sum_add_distrib, map_sum, sum_mul]

theorem rational_jet_moments {α β : Type*} (s : Finset α) (t : Finset β)
    [DecidableEq α] (y r : α → ℚ) (u : β → ℚ)
    (h :
       let P := ∏ i ∈ s,jetLin (y i)
       let Q := ∏ i ∈ t,(jetLin (u i))^2
       let N := ∑ i ∈ s,C (r i)*X^2 * ∏ j ∈ s.erase i,jetLin (y j)
       let M := ∏ i ∈ t,((jetLin (u i))^2-X^2)
       N*Q = (Q-M)*P) :
       (∑ i ∈ s,r i) = t.card ∧
       (∑ i ∈ s,r i*y i) = 2*(∑ i ∈ t,u i) ∧
       (∑ i ∈ s,r i*(y i)^2) = 3*(∑ i ∈ t,(u i)^2) - (t.card:ℚ)*(t.card-1)/2 := by
  let P := ∏ i ∈ s,jetLin (y i)
  let Q := ∏ i ∈ t,(jetLin (u i))^2
  let N := ∑ i ∈ s,C (r i)*X^2 * ∏ j ∈ s.erase i,jetLin (y j)
  let M := ∏ i ∈ t,((jetLin (u i))^2-X^2)
  let T := ∑ i ∈ s,nodeJet (y i) (r i)
  let U := ∏ i ∈ t,cellFactor (u i)
  change N*Q = (Q-M)*P at h
  have hn : ((X : ℚ[X])^5) ∣ N-T*P := by
    dsimp only [N,T]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i hi
    rw [show nodeJet (y i) (r i) * P =
      nodeJet (y i) (r i) * jetLin (y i) * (∏ j ∈ s.erase i, jetLin (y j)) from by
        rw [mul_assoc, s.mul_prod_erase (fun j => jetLin (y j)) hi]]
    rw [← sub_mul]
    exact dvd_mul_of_dvd_left (node_residual _ _) _
  have hm : ((X : ℚ[X])^5) ∣ M-U*Q := by
    dsimp only [M,U,Q]
    rw [← Finset.prod_mul_distrib]
    exact jet_sub_prod _ _ _ (fun i _ => cell_residual (u i))
  have hk : ((X : ℚ[X])^5) ∣ (T-(1-U))*(P*Q) := by
    have ha := dvd_mul_of_dvd_left hn Q
    have hb := dvd_mul_of_dvd_left hm P
    convert dvd_sub (dvd_neg.mpr hb) ha using 1
    linear_combination h
  have h0 : (P*Q).coeff 0 = 1 := by
    simp [P,Q, jetLin,coeff_zero_eq_eval_zero,eval_prod]
  have hd := X_pow_dvd_iff.mp (clear_jet_const h0 hk)
  have ⟨_,_,u2,u3,u4⟩ := cell_product_jet t u
  change U.coeff 2 = _ at u2
  change U.coeff 3 = _ at u3
  change U.coeff 4 = _ at u4
  have f2 := hd 2 (by decide)
  have f3 := hd 3 (by decide)
  have f4 := hd 4 (by decide)
  dsimp only [T] at f2 f3 f4
  rw [nodeJet_sum] at f2 f3 f4
  norm_num only [coeff_sub,coeff_add,coeff_one,coeff_C_mul,coeff_X_pow,u2,u3,u4] at f2 f3 f4
  simp at f2 f3 f4
  exact ⟨by linarith,by linarith,by linarith⟩

end YoungBand

end


/- Module BetaInterpolation -/
section
open scoped BigOperators Polynomial
open Polynomial Finset
namespace YoungBand

variable {ι F : Type*} [DecidableEq ι] [Field F]
variable (s : Finset ι) (y : ι → F)

noncomputable def betaD : F[X] :=
  X * Lagrange.nodal s y - (X+C (s.card : F))*Lagrange.nodal s (fun i=>y i+1)

omit [DecidableEq ι] in
theorem nodal_next : (Lagrange.nodal s y).nextCoeff = -(∑ i ∈ s, y i) := by
  rw [Lagrange.nodal,Monic.nextCoeff_prod _ _ (fun i _ => monic_X_sub_C (y i))]
  simp

omit [DecidableEq ι] in
theorem betaD_degree : (betaD s y).degree < s.card := by
  let P := X*Lagrange.nodal s y
  let Q := (X+C (s.card : F))*Lagrange.nodal s (fun i=>y i+1)
  have pM : P.Monic := monic_X.mul Lagrange.nodal_monic
  have qX : (X+C (s.card : F)).Monic := monic_X_add_C _
  have qM : Q.Monic := qX.mul Lagrange.nodal_monic
  have pd : P.natDegree=s.card+1 := by
    dsimp [P]
    rw [natDegree_mul monic_X.ne_zero Lagrange.nodal_ne_zero,
      natDegree_X,Lagrange.natDegree_nodal]
    omega
  have qd : Q.natDegree=s.card+1 := by
    dsimp [Q]
    rw [natDegree_mul qX.ne_zero Lagrange.nodal_ne_zero,
      natDegree_X_add_C,Lagrange.natDegree_nodal]
    omega
  have pnext : P.nextCoeff=-(∑ i ∈ s,y i) := by
    dsimp [P]
    rw [monic_X.nextCoeff_mul Lagrange.nodal_monic,nodal_next]
    simp [nextCoeff]
  have qnext : Q.nextCoeff=-(∑ i ∈ s,y i) := by
    dsimp [Q]
    rw [qX.nextCoeff_mul Lagrange.nodal_monic,nodal_next]
    simp only [nextCoeff_X_add_C,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
    ring
  change (P-Q).degree < s.card
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro j hj
  rw [coeff_sub]
  by_cases e : j=s.card
  · subst j
    have h1 : P.nextCoeff=P.coeff s.card := by simp [nextCoeff,pd]
    have h2 : Q.nextCoeff=Q.coeff s.card := by simp [nextCoeff,qd]
    rw [←h1,←h2,pnext,qnext,sub_self]
  by_cases e' : j=s.card+1
  · rw [e']
    have h1 : P.coeff (s.card+1)=1 := by rw [←pd]; exact pM
    have h2 : Q.coeff (s.card+1)=1 := by rw [←qd]; exact qM
    rw [h1,h2,sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega),coeff_eq_zero_of_natDegree_lt (by omega),
      sub_zero]

theorem betaD_partial_fractions (hinj : Set.InjOn y s) {z : F}
    (hz : ∀ i ∈ s,z≠y i) :
    (betaD s y).eval z / (Lagrange.nodal s y).eval z =
      ∑ i ∈ s, (Lagrange.nodalWeight s y i * (betaD s y).eval (y i))/(z-y i) := by
  let p := betaD s y
  have hh := Lagrange.eq_interpolate hinj (betaD_degree s y)
  change p = Lagrange.interpolate s y (fun i=>p.eval (y i)) at hh
  have he := Lagrange.eval_interpolate_not_at_node (fun i=>p.eval (y i)) hz
  rw [←hh] at he
  change p.eval z / (Lagrange.nodal s y).eval z = _
  rw [he]
  have hp : (Lagrange.nodal s y).eval z≠0 := Lagrange.eval_nodal_not_at_node hz
  rw [mul_comm,mul_div_cancel_right₀ _ hp]
  apply Finset.sum_congr rfl
  intro i hi
  rw [div_eq_mul_inv]
  ring

theorem beta_local_weight {i : ι} (hi : i ∈ s) :
    Lagrange.nodalWeight s y i * (betaD s y).eval (y i) =
      (y i+(s.card : F))*∏ j ∈ s.erase i, (y i-1-y j)/(y i-y j) := by
  rw [betaD,eval_sub,eval_mul,eval_X,Lagrange.eval_nodal_at_node hi,mul_zero,
    zero_sub,eval_mul,eval_add,eval_X,eval_C,Lagrange.eval_nodal]
  rw [← Finset.mul_prod_erase s (fun j=>y i-(y j+1)) hi]
  have ht : y i-(y i+1)=(-1:F) := by ring
  rw [ht]
  simp only [neg_one_mul,mul_neg,neg_neg,Lagrange.nodalWeight,div_eq_mul_inv,Finset.prod_mul_distrib]
  have P : (∏ j ∈ s.erase i, (y i-(y j+1)))=(∏ j ∈ s.erase i, (y i-1-y j)) := by
    apply Finset.prod_congr rfl
    intro j _
    ring
  rw [P]
  ring

end YoungBand


end


/- Module BetaTelescope -/
section
open scoped BigOperators
open Finset
namespace YoungBand

theorem cellRowProduct (w : ℚ) (nz : ∀ k : ℕ,w-k≠0) (l : ℕ) :
    (∏ k ∈ range l, (1-1/(w-(k+1:ℕ))^2)) =
      (w-l-1)/(w-l) * (w/(w-1)) := by
  induction l with
  | zero =>
    simp only [range_zero,prod_empty,Nat.cast_zero,sub_zero]
    have h0 : w≠0 := by simpa using nz 0
    have h1 : w-1≠0 := by simpa using nz 1
    field_simp
  | succ l ih =>
    rw [Finset.prod_range_succ,ih]
    have hl : w-(l:ℚ)≠0 := nz l
    have hs : w-(l:ℚ)-1≠0 := by simpa [Nat.cast_succ,sub_add_eq_sub_sub] using nz (l+1)
    have h1 : w-1≠0 := by simpa using nz 1
    simp only [Nat.cast_succ, Nat.cast_add, Nat.cast_one,sub_add_eq_sub_sub]
    field_simp
    <;> ring

theorem rowBoundaryProduct (z : ℚ) (nz : ∀ k : ℕ,z+k≠0) (l : ℕ) :
    (∏ k ∈ range l, (z+(k+1:ℕ))/(z+k)) = (z+l)/z := by
  induction l with
  | zero =>
    simp only [range_zero,prod_empty,Nat.cast_zero,add_zero]
    exact (div_self (by simpa using nz 0)).symm
  | succ l ih =>
    rw [Finset.prod_range_succ,ih]
    have h0 : z≠0 := by simpa using nz 0
    have hl : z+(l:ℚ)≠0 := nz l
    push_cast
    field_simp
    <;> ring

def betaRow (rowLen : ℕ → ℕ) (i : ℕ) : ℚ := rowLen i-(i+1:ℕ)

theorem betaRowsProduct (z : ℚ) (nz : ∀ a : ℤ, z+(a:ℚ)≠0) (rowLen : ℕ → ℕ) (l : ℕ) :
    (∏ i ∈ range l, ∏ k ∈ range (rowLen i), (1-1/(z+(i+1:ℕ)-(k+1:ℕ))^2)) =
      ((z+l)/z)*(∏ i ∈ range l, (z-betaRow rowLen i-1)/(z-betaRow rowLen i)) := by
  have H (i k : ℕ) : z+(i+1:ℕ)-(k:ℚ)≠0 := by
    have he : z+(i+1:ℕ)-(k:ℚ)=z+(((i:ℤ)+1-k:ℤ):ℚ) := by push_cast; ring
    rw [he]
    exact nz _
  calc
    _ = ∏ i ∈ range l,
        ((z-betaRow rowLen i-1)/(z-betaRow rowLen i))*((z+(i+1:ℕ))/(z+i)) := by
      apply Finset.prod_congr rfl
      intro i _
      have he := cellRowProduct (z+(i+1:ℕ)) (H i) (rowLen i)
      have hv : z+(i+1:ℕ)-(rowLen i : ℚ)=z-betaRow rowLen i := by
        unfold betaRow
        ring
      rw [hv] at he
      rw [show z+(i+1:ℕ)-1=z+i by push_cast; ring] at he
      exact he
    _ = _ := by
      rw [Finset.prod_mul_distrib,rowBoundaryProduct z (fun k=>by exact_mod_cast nz (k:ℤ)) l]
      exact mul_comm _ _

/-- Exact link from the nodal polynomial difference to the product over cells. -/
theorem beta_eval_product (z : ℚ) (nz : ∀ a : ℤ, z+(a:ℚ)≠0)
    (rowLen : ℕ → ℕ) (l : ℕ) :
    (betaD (range l) (betaRow rowLen)).eval z /
      (Lagrange.nodal (range l) (betaRow rowLen)).eval z =
      z*(1-∏ i ∈ range l, ∏ k ∈ range (rowLen i),
        (1-1/(z+(i+1:ℕ)-(k+1:ℕ))^2)) := by
  rw [betaRowsProduct z nz rowLen l]
  have hz : z≠0 := by simpa using nz 0
  have hp : (∏ i ∈ range l, (z-betaRow rowLen i))≠0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    have hh : z-betaRow rowLen i=z+(((i:ℤ)+1-rowLen i:ℤ):ℚ) := by
      unfold betaRow
      push_cast
      ring
    rw [hh]
    exact nz _
  simp only [betaD,Polynomial.eval_sub,Polynomial.eval_mul,
    Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,Lagrange.eval_nodal,
    Finset.card_range,Finset.prod_div_distrib]
  have he : (∏ i ∈ range l, (z-(betaRow rowLen i+1))) =
      ∏ i ∈ range l, (z-betaRow rowLen i-1) := by
    apply Finset.prod_congr rfl
    intro i _
    ring
  rw [he]
  field_simp
  <;> ring

end YoungBand


end


/- Module BetaMoments -/
section
open scoped Polynomial BigOperators
open Polynomial Finset

namespace YoungBand

noncomputable def betaResidue (rowLen : ℕ → ℕ) (l i : ℕ) : ℚ :=
  Lagrange.nodalWeight (range l) (betaRow rowLen) i *
    (betaD (range l) (betaRow rowLen)).eval (betaRow rowLen i)

def betaCells (rowLen : ℕ → ℕ) (l : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (range l).sigma (fun i => range (rowLen i))

def betaContent (c : Σ _ : ℕ, ℕ) : ℚ := (c.2 : ℚ) - c.1

theorem rational_jet_identity {α β : Type*} (s : Finset α) (t : Finset β)
    [DecidableEq α] (y r : α → ℚ) (u : β → ℚ)
    (S : Set ℚ) (hi : S.Infinite)
    (h : ∀ w ∈ S, (∀ i ∈ s, 1-y i*w ≠ 0) ∧ (∀ i ∈ t, 1-u i*w ≠ 0) ∧
      (∑ i ∈ s,r i*w^2/(1-y i*w)) = 1 - ∏ i ∈ t,(1-w^2/(1-u i*w)^2)) :
       let P := ∏ i ∈ s,jetLin (y i)
       let Q := ∏ i ∈ t,(jetLin (u i))^2
       let N := ∑ i ∈ s,C (r i)*X^2 * ∏ j ∈ s.erase i,jetLin (y j)
       let M := ∏ i ∈ t,((jetLin (u i))^2-X^2)
       N*Q = (Q-M)*P := by
  dsimp only
  apply Polynomial.eq_of_infinite_eval_eq
  apply hi.mono
  intro w hw
  obtain ⟨hs,ht,he⟩ := h w hw
  simp only [Set.mem_ofPred_eq, eval_mul, eval_sub,eval_prod,eval_pow,jetLin,eval_one,eval_C,eval_X,
    Polynomial.eval_finsetSum]
  have hQ : (∏ i ∈ t,(1-u i*w)^2) ≠ 0 := prod_ne_zero_iff.mpr fun i him => pow_ne_zero _ (ht i him)
  have hP : (∏ i ∈ s,(1-y i*w)) ≠ 0 := prod_ne_zero_iff.mpr hs
  rw [← div_eq_div_iff hP hQ]
  rw [div_eq_mul_inv, Finset.sum_mul, sub_div, div_self hQ, ← Finset.prod_div_distrib]
  calc
    _ = ∑ i ∈ s,r i*w^2/(1-y i*w) := by
      apply Finset.sum_congr rfl
      intro i him
      rw [← s.prod_erase_mul (fun j => 1-y j*w) him]
      have hv : (∏ j ∈ s.erase i, (1-y j*w)) ≠ 0 :=
        prod_ne_zero_iff.mpr fun j hj => hs j (mem_of_mem_erase hj)
      rw [mul_comm _ (1-y i*w)]
      exact mul_div_mul_right _ _ hv
    _ = _ := by
      rw [he]
      congr 1
      apply Finset.prod_congr rfl
      intro i him
      rw [sub_div, div_self (pow_ne_zero _ (ht i him))]

theorem beta_row_moments (rowLen : ℕ → ℕ) (l : ℕ)
    (hy : Set.InjOn (betaRow rowLen) (range l)) :
    let s := range l
    let t := betaCells rowLen l
    let r := betaResidue rowLen l
    (∑ i ∈ s,r i) = t.card ∧
    (∑ i ∈ s,r i*betaRow rowLen i) = 2*(∑ c ∈ t,betaContent c) ∧
    (∑ i ∈ s,r i*(betaRow rowLen i)^2) =
      3*(∑ c ∈ t,(betaContent c)^2) - (t.card:ℚ)*(t.card-1)/2 := by
  dsimp only
  apply rational_jet_moments
  let z : ℕ → ℚ := fun n => (n:ℚ)+1/2
  have hzn (n : ℕ) (a : ℤ) : z n+(a:ℚ) ≠ 0 := by
    intro e
    have H : (((2*(n:ℤ)+2*a):ℤ):ℚ) = -1 := by
      push_cast
      dsimp [z] at e
      linarith
    have H' : (2*(n:ℤ)+2*a:ℤ) = -1 := by exact_mod_cast H
    omega
  have hzz (n : ℕ) : z n ≠ 0 := by simpa using hzn n 0
  let w : ℕ → ℚ := fun n => (z n)⁻¹
  have hw : Function.Injective w := by
    intro n m h
    have e : z n = z m := inv_injective h
    dsimp [z] at e
    exact_mod_cast add_right_cancel e
  apply rational_jet_identity _ _ _ _ _ (Set.range w) (Set.infinite_range_of_injective hw)
  rintro _ ⟨n,rfl⟩
  let a := z n
  have ha : a ≠ 0 := hzz n
  have lin (b : ℚ) : 1-b*w n=(a-b)/a := by
    change 1-b*a⁻¹=(a-b)/a
    field_simp
  have hn (i : ℕ) : a ≠ betaRow rowLen i := by
    apply sub_ne_zero.mp
    rw [show a-betaRow rowLen i = a+(((i:ℤ)+1-rowLen i:ℤ):ℚ) by unfold betaRow; push_cast; ring]
    exact hzn n _
  have hc (c : Σ _ : ℕ, ℕ) : a ≠ betaContent c := by
    apply sub_ne_zero.mp
    rw [show a-betaContent c=a+(((c.1:ℤ)-c.2:ℤ):ℚ) by unfold betaContent; push_cast; ring]
    exact hzn n _
  refine ⟨fun i _ => by rw [lin]; exact div_ne_zero (sub_ne_zero.mpr (hn i)) ha,
    fun c _ => by rw [lin]; exact div_ne_zero (sub_ne_zero.mpr (hc c)) ha, ?_⟩
  have h1 := betaD_partial_fractions (range l) (betaRow rowLen) hy (fun i _ => hn i)
  have h2 := beta_eval_product a (hzn n) rowLen l
  rw [h2] at h1
  have hSum :
      (∑ i ∈ range l, betaResidue rowLen l i*w n^2/(1-betaRow rowLen i*w n)) =
      w n * ∑ i ∈ range l, betaResidue rowLen l i/(a-betaRow rowLen i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [lin]
    change _ * a⁻¹^2 / _ = a⁻¹ * _
    field_simp [sub_ne_zero.mpr (hn i)]
  have hProd :
      (∏ c ∈ betaCells rowLen l, (1-w n^2/(1-betaContent c*w n)^2)) =
      ∏ i ∈ range l, ∏ k ∈ range (rowLen i), (1-1/(a+(i+1:ℕ)-(k+1:ℕ))^2) := by
    rw [betaCells,prod_sigma]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro k _
    rw [lin]
    change 1-a⁻¹^2/((a-betaContent ⟨i,k⟩)/a)^2=_
    rw [show a+(i+1:ℕ)-(k+1:ℕ)=a-betaContent ⟨i,k⟩ by unfold betaContent; push_cast; ring]
    field_simp [sub_ne_zero.mpr (hc ⟨i,k⟩)]
  rw [hSum,hProd]
  change a * _ = (∑ i ∈ range l,betaResidue rowLen l i/(a-betaRow rowLen i)) at h1
  rw [← h1]
  change a⁻¹ * (a * _) = _
  rw [← mul_assoc, inv_mul_cancel₀ ha,one_mul]

end YoungBand

end


/- Module BetaCorners -/
section
open Finset YoungDiagram
namespace YoungBand

/-- Residue of the rational interpolation formula in row i. -/
noncomputable def betaCornerWeight (r : ℕ → ℕ) (l i : ℕ) : ℚ :=
  Lagrange.nodalWeight (range l) (betaRow r) i *
    (betaD (range l) (betaRow r)).eval (betaRow r i)

theorem betaCornerWeight_eq {r : ℕ → ℕ} {l i : ℕ} (hi : i < l) :
    betaCornerWeight r l i =
      (betaRow r i + (l : ℚ)) * ∏ j ∈ (range l).erase i,
        (betaRow r i - 1 - betaRow r j) / (betaRow r i - betaRow r j) := by
  unfold betaCornerWeight
  rw [beta_local_weight _ _ (mem_range.mpr hi), card_range]

theorem betaRow_strictAnti {r : ℕ → ℕ} (hr : Antitone r) : StrictAnti (betaRow r) := by
  intro i j hij
  unfold betaRow
  have h1 : (r j : ℚ) ≤ r i := Nat.cast_le.mpr (hr hij.le)
  have h2 : ((i+1 : ℕ) : ℚ) < ((j+1 : ℕ) : ℚ) := Nat.cast_lt.mpr (Nat.succ_lt_succ hij)
  linarith

/-- A noncorner is either an equal next row, giving a zero numerator, or the
last row of the padding and empty, giving a zero leading factor. -/
theorem betaCornerWeight_zero {r : ℕ → ℕ} (hr : Antitone r) {l i : ℕ}
    (hl : r l = 0) (hi : i < l) (he : ¬ r (i+1) < r i) :
    betaCornerWeight r l i = 0 := by
  rw [betaCornerWeight_eq hi]
  have hs : r (i+1) = r i := le_antisymm (hr (Nat.le_succ _)) (not_lt.mp he)
  by_cases h : i+1 < l
  · have hm : i+1 ∈ (range l).erase i :=
      mem_erase.mpr ⟨Nat.succ_ne_self _, mem_range.mpr h⟩
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero hm
    have hn : betaRow r i - 1 - betaRow r (i+1) = 0 := by
      unfold betaRow
      rw [hs]
      push_cast
      ring
    rw [hn, zero_div]
  · have heq : i+1 = l := by omega
    have hem : r i = 0 := by rw [← hs, heq, hl]
    have hb : betaRow r i + (l : ℚ) = 0 := by
      unfold betaRow
      rw [hem, heq, Nat.cast_zero]
      ring
    rw [hb, zero_mul]

theorem betaCornerWeight_pos {r : ℕ → ℕ} (hr : Antitone r) {l i : ℕ}
    (hi : i < l) (hc : r (i+1) < r i) : 0 < betaCornerWeight r l i := by
  rw [betaCornerWeight_eq hi]
  apply mul_pos
  · unfold betaRow
    have h1 : ((i+1 : ℕ) : ℚ) ≤ l := Nat.cast_le.mpr hi
    have h2 : (0 : ℚ) < r i := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hc)
    linarith
  · apply Finset.prod_pos
    intro j hj
    rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with h | h
    · have hlt := betaRow_strictAnti hr h
      rw [← neg_div_neg_eq]
      exact div_pos (by linarith) (by linarith)
    · have h1 : (r j : ℚ) < r i := Nat.cast_lt.mpr ((hr (show i+1 ≤ j from h)).trans_lt hc)
      have h2 : ((i+1 : ℕ) : ℚ) + 1 ≤ ((j+1 : ℕ) : ℚ) := by
        exact_mod_cast Nat.succ_le_succ h
      unfold betaRow
      exact div_pos (by linarith) (by linarith)

theorem betaCornerWeight_ne_zero_iff {r : ℕ → ℕ} (hr : Antitone r) {l i : ℕ}
    (hl : r l = 0) (hi : i < l) :
    betaCornerWeight r l i ≠ 0 ↔ r (i+1) < r i :=
  ⟨fun hn => by_contra fun h => hn (betaCornerWeight_zero hr hl hi h),
   fun h => (betaCornerWeight_pos hr hi h).ne'⟩

def betaCorners (μ : YoungDiagram) (l : ℕ) : Finset ℕ :=
  (range l).filter (fun i => μ.rowLen (i+1) < μ.rowLen i)

theorem betaCorners_mem {μ : YoungDiagram} {l i : ℕ} :
    i ∈ betaCorners μ l ↔ i < l ∧ μ.rowLen (i+1) < μ.rowLen i := by
  simp [betaCorners]

theorem betaCorners_sum (μ : YoungDiagram) {l : ℕ} (hl : μ.rowLen l = 0)
    (f : ℕ → ℚ) :
    (∑ i ∈ range l, betaCornerWeight μ.rowLen l i * f i) =
    (∑ i ∈ betaCorners μ l, betaCornerWeight μ.rowLen l i * f i) := by
  symm
  apply Finset.sum_subset (filter_subset _ _)
  intro i hi hnot
  have hor : ¬ μ.rowLen (i+1) < μ.rowLen i :=
    fun h => hnot (mem_filter.mpr ⟨hi, h⟩)
  rw [betaCornerWeight_zero (fun a b => μ.rowLen_anti a b) hl (mem_range.mp hi) hor, zero_mul]


end YoungBand


end


/- Module DiagramMoments -/
section
open scoped BigOperators
open Finset

namespace YoungBand

def betaCellPair : (Σ _ : ℕ, ℕ) ↪ (ℕ × ℕ) :=
  ⟨fun c => (c.1,c.2), by rintro ⟨i,j⟩ ⟨a,b⟩ h; simpa using h⟩

def boxContent (c : ℕ × ℕ) : ℚ := (c.2 : ℚ) - c.1

theorem betaCells_map (μ : YoungDiagram) (l : ℕ) (hl : μ.rowLen l = 0) :
    (betaCells μ.rowLen l).map betaCellPair = μ.cells := by
  ext ⟨i,j⟩
  simp only [mem_map,YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
  constructor
  · rintro ⟨⟨a,b⟩,hm,he⟩
    change (a,b)=(i,j) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact (mem_sigma.mp hm).2 |> mem_range.mp
  · intro hj
    have hi : i < l := by
      by_contra! h
      have hs := μ.rowLen_anti l i h
      omega
    exact ⟨⟨i,j⟩, mem_sigma.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩,rfl⟩

theorem betaCells_sum (μ : YoungDiagram) (l : ℕ) (hl : μ.rowLen l = 0)
    (f : ℚ → ℚ) :
    (∑ c ∈ betaCells μ.rowLen l, f (betaContent c)) = ∑ c ∈ μ.cells, f (boxContent c) := by
  rw [← betaCells_map μ l hl, sum_map]
  rfl

theorem beta_diagram_moments (μ : YoungDiagram) (l : ℕ) (hl : μ.rowLen l = 0) :
    let s := betaCorners μ l
    let r := betaCornerWeight μ.rowLen l
    (∑ i ∈ s,r i) = μ.cells.card ∧
    (∑ i ∈ s,r i*betaRow μ.rowLen i) = 2*(∑ c ∈ μ.cells,boxContent c) ∧
    (∑ i ∈ s,r i*(betaRow μ.rowLen i)^2) =
      3*(∑ c ∈ μ.cells,(boxContent c)^2) - (μ.cells.card:ℚ)*(μ.cells.card-1)/2 := by
  dsimp only
  have hAnti : Antitone μ.rowLen := fun _ _ h => μ.rowLen_anti _ _ h
  have h := beta_row_moments μ.rowLen l (betaRow_strictAnti hAnti).injective.injOn
  have he : (betaCells μ.rowLen l).card = μ.cells.card := by
    rw [← betaCells_map μ l hl, card_map]
  obtain ⟨h0,h1,h2⟩ := h
  change (∑ i ∈ range l,betaCornerWeight μ.rowLen l i) = _ at h0
  change (∑ i ∈ range l,betaCornerWeight μ.rowLen l i*betaRow μ.rowLen i) = _ at h1
  change (∑ i ∈ range l,betaCornerWeight μ.rowLen l i*(betaRow μ.rowLen i)^2) = _ at h2
  rw [he] at h0 h2
  have hy := betaCells_sum μ l hl id
  simp only [id_eq] at hy
  rw [hy] at h1
  rw [betaCells_sum μ l hl (fun x => x^2)] at h2
  have hz := betaCorners_sum μ hl (fun _ => 1)
  simp only [mul_one] at hz
  rw [hz] at h0
  rw [betaCorners_sum μ hl] at h1 h2
  exact ⟨h0,h1,h2⟩

end YoungBand

end


/- Module BetaPredecessors -/
section
open Finset YoungDiagram
namespace YoungBand

theorem betaCornerCell_mem {μ : YoungDiagram} {i : ℕ}
    (hc : μ.rowLen (i+1) < μ.rowLen i) :
    (i, μ.rowLen i - 1) ∈ μ := by
  rw [mem_iff_lt_rowLen]
  omega

theorem betaCornerCell_maximal {μ : YoungDiagram} {i : ℕ}
    (hc : μ.rowLen (i+1) < μ.rowLen i) {c : ℕ × ℕ}
    (h : (i, μ.rowLen i - 1) ≤ c) (hm : c ∈ μ) : c = (i, μ.rowLen i - 1) := by
  obtain ⟨k,j⟩ := c
  have hi : i ≤ k := h.1
  have hj : μ.rowLen i - 1 ≤ j := h.2
  have hjk := mem_iff_lt_rowLen.mp hm
  have hk : k = i := by
    by_contra hh
    have hle := μ.rowLen_anti (i+1) k (by omega)
    omega
  subst k
  exact Prod.ext rfl (by change j = μ.rowLen i - 1; omega)

/-- The predecessor obtained by decrementing the last cell of a legal row. -/
def betaPred (μ : YoungDiagram) (i : ℕ) (hc : μ.rowLen (i+1) < μ.rowLen i) :
    YoungDiagram where
  cells := μ.cells.erase (i, μ.rowLen i - 1)
  isLowerSet := by
    intro a b hab hb
    simp only [Finset.mem_coe, Finset.mem_erase] at hb ⊢
    refine ⟨?_, μ.isLowerSet hab hb.2⟩
    intro he
    rw [he] at hab
    exact hb.1 (betaCornerCell_maximal hc hab hb.2)

theorem betaPred_rowLen (μ : YoungDiagram) (i : ℕ) (hc : μ.rowLen (i+1) < μ.rowLen i) :
    (betaPred μ i hc).rowLen = Function.update μ.rowLen i (μ.rowLen i - 1) := by
  funext k
  have H (j : ℕ) : j < (betaPred μ i hc).rowLen k ↔
      j < Function.update μ.rowLen i (μ.rowLen i - 1) k := by
    rw [← mem_iff_lt_rowLen]
    change (k,j) ∈ μ.cells.erase (i, μ.rowLen i - 1) ↔ _
    rw [mem_erase, YoungDiagram.mem_cells, mem_iff_lt_rowLen]
    by_cases h : k = i
    · subst k
      simp only [Function.update_self, ne_eq, Prod.mk.injEq, true_and]
      omega
    · simp [h]
  apply Nat.le_antisymm
  · by_contra! h
    exact (lt_irrefl _) ((H _).mp h)
  · by_contra! h
    exact (lt_irrefl _) ((H _).mpr h)

theorem betaPred_size (μ : YoungDiagram) (i : ℕ) (hc : μ.rowLen (i+1) < μ.rowLen i) :
    (betaPred μ i hc).cells.card + 1 = μ.cells.card := by
  have hm : (i, μ.rowLen i - 1) ∈ μ.cells := betaCornerCell_mem hc
  change (μ.cells.erase _).card + 1 = _
  exact Finset.card_erase_add_one hm

theorem betaPred_padding (μ : YoungDiagram) {l i : ℕ} (hl : μ.rowLen l = 0)
    (hi : i < l) (hc : μ.rowLen (i+1) < μ.rowLen i) :
    (betaPred μ i hc).rowLen l = 0 := by
  rw [betaPred_rowLen, Function.update_of_ne hi.ne', hl]

theorem betaPred_node (μ : YoungDiagram) (i : ℕ) (hc : μ.rowLen (i+1) < μ.rowLen i) :
    betaRow (betaPred μ i hc).rowLen =
      Function.update (betaRow μ.rowLen) i (betaRow μ.rowLen i - 1) := by
  funext k
  rw [betaPred_rowLen]
  by_cases hk : k = i
  · subst k
    unfold betaRow
    rw [Function.update_self, Function.update_self, Nat.cast_sub (by omega), Nat.cast_one]
    ring
  · unfold betaRow
    rw [Function.update_of_ne hk, Function.update_of_ne hk]

/-- Converse: any legitimate single-cell erasure is uniquely at a strict row drop. -/
theorem betaPred_of_erase {μ ν : YoungDiagram} {i j : ℕ}
    (hm : (i,j) ∈ μ) (he : ν.cells = μ.cells.erase (i,j)) :
    μ.rowLen (i+1) < μ.rowLen i ∧ j = μ.rowLen i - 1 := by
  have hmj := mem_iff_lt_rowLen.mp hm
  have ha : (i,j) ∉ ν := by
    change (i,j) ∉ ν.cells
    rw [he]
    exact Finset.notMem_erase _ _
  have hx (k m : ℕ) (hik : i ≤ k) (hjm : j ≤ m) (hne : (k,m) ≠ (i,j)) :
      ¬ m < μ.rowLen k := by
    intro h
    have hb : (k,m) ∈ ν.cells := by
      rw [he, mem_erase]
      exact ⟨hne, mem_iff_lt_rowLen.mpr h⟩
    exact ha (ν.up_left_mem hik hjm hb)
  have h1 := hx (i+1) j (Nat.le_succ _) le_rfl
    (fun e => (Nat.succ_ne_self i) (congrArg Prod.fst e))
  have h2 := hx i (j+1) le_rfl (Nat.le_succ _)
    (fun e => (Nat.succ_ne_self j) (congrArg Prod.snd e))
  omega

/-- This subtype agrees definitionally with the earlier ErasesOne relation. -/
abbrev BetaPredecessors (μ : YoungDiagram) :=
  {ν : YoungDiagram // ∃ i j : ℕ, (i,j) ∈ μ ∧ ν.cells = μ.cells.erase (i,j)}

def betaCornerToPred (μ : YoungDiagram) (l : ℕ) (i : ↥(betaCorners μ l)) :
    BetaPredecessors μ :=
  ⟨betaPred μ i.1 (betaCorners_mem.mp i.2).2, i.1, μ.rowLen i.1 - 1,
    betaCornerCell_mem (betaCorners_mem.mp i.2).2, rfl⟩

theorem betaCornerToPred_bijective (μ : YoungDiagram) {l : ℕ} (hl : μ.rowLen l = 0) :
    Function.Bijective (betaCornerToPred μ l) := by
  constructor
  · intro a b he
    apply Subtype.ext
    by_contra hne
    have ha := (betaCorners_mem.mp a.2).2
    have hb := (betaCorners_mem.mp b.2).2
    have hr := congrArg (fun v : BetaPredecessors μ => v.1.rowLen a.1) he
    change (betaPred μ a.1 ha).rowLen a.1 = (betaPred μ b.1 hb).rowLen a.1 at hr
    rw [betaPred_rowLen, betaPred_rowLen, Function.update_self,
        Function.update_of_ne hne] at hr
    omega
  · rintro ⟨ν,i,j,hm,he⟩
    obtain ⟨hc,hj⟩ := betaPred_of_erase hm he
    have hi : i < l := by
      by_contra! hn
      have hle := μ.rowLen_anti l i hn
      omega
    refine ⟨⟨i,betaCorners_mem.mpr ⟨hi,hc⟩⟩, ?_⟩
    apply Subtype.ext
    change betaPred μ i hc = ν
    ext c
    change c ∈ μ.cells.erase (i, μ.rowLen i - 1) ↔ c ∈ ν.cells
    rw [he, hj]

noncomputable def betaPredEquiv (μ : YoungDiagram) {l : ℕ} (hl : μ.rowLen l = 0) :
    ↥(betaCorners μ l) ≃ BetaPredecessors μ :=
  Equiv.ofBijective _ (betaCornerToPred_bijective μ hl)


end YoungBand


end


/- Module ContentRecurrence -/
section
open scoped BigOperators
namespace YoungBand

def pick2 (n : ℚ) : ℚ := n*(n-1)/2
def K (n C : ℚ) : ℚ := C-pick2 n
def H (n J C : ℚ) : ℚ := J^2-pick2 n-3*K n C

def avg {α : Type*} (S : Finset α) (p f : α → ℚ) : ℚ := ∑ i ∈ S, p i*f i

theorem erase_K {α : Type*} (S : Finset α) (p y : α → ℚ)
    (n C : ℚ) (hn : n≠0) (p0 : ∑ i ∈ S, p i=1)
    (p2 : avg S p (fun i => y i^2)=(3*C-pick2 n)/n) :
    avg S p (fun i=>K (n-1) (C-y i^2))=((n-3)/n)*K n C := by
  unfold avg K at *
  simp only [show ∀ b : ℚ, C-b-pick2 (n-1)=C-pick2 (n-1)-b by intro b; ring,
    mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,p0,one_mul,p2]
  unfold pick2
  field_simp
  ring

theorem erase_JSq {α : Type*} (S : Finset α) (p y : α → ℚ)
    (n J C : ℚ) (hn : n≠0) (p0 : ∑ i ∈ S, p i=1)
    (p1 : avg S p y=2*J/n)
    (p2 : avg S p (fun i => y i^2)=(3*C-pick2 n)/n) :
    avg S p (fun i=>(J-y i)^2)=((n-4)/n)*J^2+(3*C-pick2 n)/n := by
  unfold avg at *
  simp only [show ∀ b : ℚ,(J-b)^2=J^2-2*J*b+b^2 by intro b; ring,
    mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
    mul_left_comm _ (2*J), ← Finset.mul_sum,p0,one_mul,p1,p2]
  field_simp
  <;> ring

theorem erase_H {α : Type*} (S : Finset α) (p y : α → ℚ)
    (n J C : ℚ) (hn : n≠0) (p0 : ∑ i ∈ S, p i=1)
    (p1 : avg S p y=2*J/n)
    (p2 : avg S p (fun i => y i^2)=(3*C-pick2 n)/n) :
    avg S p (fun i=>H (n-1) (J-y i) (C-y i^2))=((n-4)/n)*H n J C := by
  have j2 := erase_JSq S p y n J C hn p0 p1 p2
  have k2 := erase_K S p y n C hn p0 p2
  unfold avg at *
  unfold H
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    mul_left_comm _ (3:ℚ),← Finset.mul_sum,p0,one_mul,j2,k2]
  unfold K pick2
  field_simp
  <;> ring

def fall3 (n : ℚ) := n*(n-1)*(n-2)
def fall4 (n : ℚ) := fall3 n*(n-3)

theorem constant_ratio3 (n K K' : ℚ)
    (h0 : n≠0) (h1 : n-1≠0) (h2 : n-2≠0) (h3 : n-3≠0)
    (hk : K'=(n-3)/n*K) :
    K'/fall3 (n-1)=K/fall3 n := by
  rw [hk]
  unfold fall3
  have e : n-1-1=n-2 := by ring
  have f : n-1-2=n-3 := by ring
  rw [e,f]
  field_simp

theorem constant_ratio4 (n H H' : ℚ)
    (h0 : n≠0) (h1 : n-1≠0) (h2 : n-2≠0) (h3 : n-3≠0) (h4 : n-4≠0)
    (hk : H'=(n-4)/n*H) :
    H'/fall4 (n-1)=H/fall4 n := by
  rw [hk]
  unfold fall4 fall3
  have e : n-1-1=n-2 := by ring
  have f : n-1-2=n-3 := by ring
  have g : n-1-3=n-4 := by ring
  rw [e,f,g]
  field_simp
  <;> ring

end YoungBand


end


/- Module ContentCoupling -/
section
open scoped BigOperators
open Finset

namespace YoungBand

theorem boxContent_corner (μ : YoungDiagram) (i : ℕ)
    (hc : μ.rowLen (i+1) < μ.rowLen i) :
    boxContent (i,μ.rowLen i-1) = betaRow μ.rowLen i := by
  unfold boxContent betaRow
  simp only [Nat.cast_sub (show 1 ≤ μ.rowLen i by omega), Nat.cast_one, Nat.cast_add]
  ring

theorem betaPred_content_sum (μ : YoungDiagram) (i : ℕ)
    (hc : μ.rowLen (i+1) < μ.rowLen i) (f : ℚ → ℚ) :
    (∑ c ∈ (betaPred μ i hc).cells, f (boxContent c)) =
    (∑ c ∈ μ.cells, f (boxContent c)) - f (betaRow μ.rowLen i) := by
  have hm : (i,μ.rowLen i-1) ∈ μ.cells := betaCornerCell_mem hc
  have e := Finset.sum_erase_add μ.cells (fun c => f (boxContent c)) hm
  rw [boxContent_corner μ i hc] at e
  change (∑ c ∈ μ.cells.erase (i,μ.rowLen i-1), f (boxContent c)) = _
  exact eq_sub_iff_add_eq.mpr e

noncomputable def betaProb (μ : YoungDiagram) (l i : ℕ) : ℚ :=
    betaCornerWeight μ.rowLen l i / (μ.cells.card:ℚ)

theorem betaProb_moments (μ : YoungDiagram) (l : ℕ) (hl : μ.rowLen l=0)
    (hn : μ.cells.card ≠ 0) :
    let s := betaCorners μ l
    let p := betaProb μ l
    let n : ℚ := μ.cells.card
    let J := ∑ c ∈ μ.cells, boxContent c
    let B := ∑ c ∈ μ.cells, (boxContent c)^2
    (∑ i ∈ s,p i)=1 ∧
    avg s p (betaRow μ.rowLen)=2*J/n ∧
    avg s p (fun i => (betaRow μ.rowLen i)^2)=(3*B-pick2 n)/n := by
  dsimp only
  have ⟨h0,h1,h2⟩ := beta_diagram_moments μ l hl
  have hq : (μ.cells.card:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  refine ⟨?_,?_,?_⟩
  · simp only [betaProb,div_eq_mul_inv,← Finset.sum_mul,h0,mul_inv_cancel₀ hq]
  · unfold avg betaProb
    simp only [div_eq_mul_inv]
    simp only [mul_right_comm _ ((μ.cells.card:ℚ)⁻¹),← Finset.sum_mul,h1]
  · unfold avg betaProb pick2
    rw [show (μ.cells.card:ℚ)*(μ.cells.card-1)/2 =
      (μ.cells.card:ℚ)*(μ.cells.card-1)/2 from rfl]
    simp only [div_eq_mul_inv]
    simp only [mul_right_comm _ ((μ.cells.card:ℚ)⁻¹),← Finset.sum_mul]
    exact congrArg (fun x : ℚ => x*(μ.cells.card:ℚ)⁻¹) h2

end YoungBand

end


/- Module BetaDeletion -/
section
open Finset YoungDiagram
namespace YoungBand

def publishedDeletions (sh : YoungDiagram) (k : ℕ) : Set (Fin (k+1) → YoungDiagram) :=
  {p | p 0=sh ∧ ∀ i : Fin k,
    p i.succ≤p i.castSucc ∧ (p i.castSucc).cells.card=(p i.succ).cells.card+1}

theorem betaErases_iff_card_step (mu nu : YoungDiagram) :
    (∃ i j : ℕ, (i,j) ∈ mu ∧ nu.cells = mu.cells.erase (i,j)) ↔ nu ≤ mu ∧ mu.cells.card = nu.cells.card+1 := by
  classical
  constructor
  · rintro ⟨i,j,hm,he⟩
    have hm' : (i,j) ∈ mu.cells := hm
    constructor
    · apply cells_subset_iff.mp
      rw [he]
      exact Finset.erase_subset _ _
    · rw [he,Finset.card_erase_of_mem hm']
      have hh := Finset.card_pos.mpr ⟨_,hm'⟩
      omega
  · rintro ⟨hle,hc⟩
    have hs := cells_subset_iff.mpr hle
    have one : (mu.cells \ nu.cells).card=1 := by
      rw [Finset.card_sdiff_of_subset hs,hc]
      omega
    obtain ⟨⟨i,j⟩,he⟩ := Finset.card_eq_one.mp one
    have mem : (i,j)∈mu.cells \ nu.cells := by rw [he]; simp
    refine ⟨i,j,(Finset.mem_sdiff.mp mem).1,?_⟩
    ext z
    rw [Finset.mem_erase]
    refine ⟨fun hz=>⟨?_,hs hz⟩, ?_⟩
    · rintro rfl
      exact (Finset.mem_sdiff.mp mem).2 hz
    · rintro ⟨hn,hm⟩
      by_contra hw
      have hd : z∈mu.cells \ nu.cells := Finset.mem_sdiff.mpr ⟨hm,hw⟩
      rw [he] at hd
      exact hn (Finset.mem_singleton.mp hd)

def betaDown (μ : YoungDiagram) (i : ℕ) : YoungDiagram :=
  if h : μ.rowLen (i+1) < μ.rowLen i then betaPred μ i h else μ

theorem betaDown_eq {μ : YoungDiagram} {i : ℕ} (hc : μ.rowLen (i+1) < μ.rowLen i) :
    betaDown μ i = betaPred μ i hc := dif_pos hc

theorem betaDown_size {μ : YoungDiagram} {l i : ℕ} (hi : i ∈ betaCorners μ l) :
    (betaDown μ i).cells.card + 1 = μ.cells.card := by
  rw [betaDown_eq (betaCorners_mem.mp hi).2]
  exact betaPred_size _ _ _

theorem betaDown_step {μ : YoungDiagram} {l i : ℕ} (hi : i ∈ betaCorners μ l) :
    betaDown μ i ≤ μ ∧ μ.cells.card = (betaDown μ i).cells.card + 1 := by
  rw [betaDown_eq (betaCorners_mem.mp hi).2, ← betaErases_iff_card_step]
  exact ⟨i, μ.rowLen i - 1, betaCornerCell_mem (betaCorners_mem.mp hi).2, rfl⟩

theorem betaDown_eq_pred (μ : YoungDiagram) {l : ℕ} (hl : μ.rowLen l = 0)
    (i : ↥(betaCorners μ l)) :
    betaDown μ i.1 = (betaPredEquiv μ hl i).1 :=
  betaDown_eq (betaCorners_mem.mp i.2).2

def betaConsDeletion (μ : YoungDiagram) (l k : ℕ) :
    (Σ i : ↥(betaCorners μ l), publishedDeletions (betaDown μ i.1) k) →
      publishedDeletions μ (k+1) := fun q =>
  ⟨Fin.cons (α := fun _ => YoungDiagram) μ q.2.1, Fin.cons_zero _ _, by
    intro j
    cases j using Fin.cases with
    | zero =>
      rw [Fin.cons_succ,Fin.castSucc_zero,Fin.cons_zero,q.2.2.1]
      exact betaDown_step q.1.2
    | succ j =>
      rw [Fin.castSucc_succ,Fin.cons_succ,Fin.cons_succ]
      exact q.2.2.2 j⟩

theorem betaConsDeletion_bijective (μ : YoungDiagram) {l : ℕ} (hl : μ.rowLen l = 0) (k : ℕ) :
    Function.Bijective (betaConsDeletion μ l k) := by
  constructor
  · rintro ⟨a,p⟩ ⟨b,q⟩ he
    have hpq : p.val = q.val := by
      funext j
      have h := congrArg (fun t : publishedDeletions μ (k+1) => t.1 j.succ) he
      simpa only [betaConsDeletion,Fin.cons_succ] using h
    have hab : a = b := by
      apply (betaPredEquiv μ hl).injective
      apply Subtype.ext
      rw [← betaDown_eq_pred, ← betaDown_eq_pred, ← p.2.1, ← q.2.1, hpq]
    subst b
    exact congrArg (Sigma.mk a) (Subtype.ext hpq)
  · intro p
    have hstep := p.2.2 0
    rw [Fin.castSucc_zero,p.2.1,← betaErases_iff_card_step] at hstep
    obtain ⟨a,ha⟩ := (betaPredEquiv μ hl).surjective ⟨_,hstep⟩
    have hzero : p.1 (0 : Fin (k+1)).succ = betaDown μ a.1 := by
      rw [betaDown_eq_pred μ hl a,ha]
    let q : publishedDeletions (betaDown μ a.1) k :=
      ⟨fun j => p.1 j.succ,hzero,fun j => p.2.2 j.succ⟩
    refine ⟨⟨a,q⟩,?_⟩
    apply Subtype.ext
    funext j
    cases j using Fin.cases with
    | zero =>
      simpa only [betaConsDeletion,Fin.cons_zero] using p.2.1.symm
    | succ j =>
      simp only [betaConsDeletion,Fin.cons_succ,q]

noncomputable def betaDeletionEquiv (μ : YoungDiagram) {l : ℕ}
    (hl : μ.rowLen l = 0) (k : ℕ) :
    publishedDeletions μ (k+1) ≃
      Σ i : ↥(betaCorners μ l), publishedDeletions (betaDown μ i.1) k :=
  (Equiv.ofBijective _ (betaConsDeletion_bijective μ hl k)).symm


end YoungBand


end


/- Module RankTwoOffsets -/
section
namespace YoungBand

def Htop7 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    (40633 / 84)*n +
    (-32243 / 40)*n^2 +
    (146957 / 360)*n^3 +
    1452*C2 +
    (-395 / 4)*n^4 +
    (-1779 / 2)*n*C2 +
    -336*J^2 +
    (1009 / 72)*n^5 +
    (2083 / 12)*n^2*C2 +
    (659 / 6)*n*J^2 +
    (345 / 2)*C4 +
    (-47 / 40)*n^6 +
    (-29 / 2)*n^3*C2 +
    (-25 / 2)*n^2*J^2 +
    -26*n*C4 +
    -16*J*C3 +
    (-39 / 2)*C2^2 +
    (29 / 630)*n^7 +
    (5 / 12)*n^4*C2 +
    (2 / 3)*n^3*J^2 +
    n^2*C4 +
    2*n*C2^2 +
    J^2*C2 +
    C6

def Htop8 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    (-9679 / 3)*n +
    (13696679 / 2520)*n^2 +
    (-202459 / 72)*n^3 +
    -11256*C2 +
    (1005697 / 1440)*n^4 +
    (38141 / 5)*n*C2 +
    2964*J^2 +
    (-7567 / 72)*n^5 +
    (-5209 / 3)*n^2*C2 +
    -1138*n*J^2 +
    -1890*C4 +
    (7481 / 720)*n^6 +
    (2287 / 12)*n^3*C2 +
    (1831 / 12)*n^2*J^2 +
    (1228 / 3)*n*C4 +
    284*J*C3 +
    (437 / 2)*C2^2 +
    (-23 / 36)*n^7 +
    (-32 / 3)*n^4*C2 +
    -11*n^3*J^2 +
    (-55 / 2)*n^2*C4 +
    -24*n*J*C3 +
    (-73 / 2)*n*C2^2 +
    -18*J^2*C2 +
    -28*C6 +
    (191 / 10080)*n^8 +
    (13 / 60)*n^5*C2 +
    (5 / 12)*n^4*J^2 +
    (2 / 3)*n^3*C4 +
    2*n^2*C2^2 +
    n*J^2*C2 +
    n*C6 +
    (1 / 2)*J^4 +
    C2*C4 +
    2*C3^2

def Htop9 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    (2231497 / 90)*n +
    (-295016 / 7)*n^2 +
    (251205559 / 11340)*n^3 +
    97296*C2 +
    (-501509 / 90)*n^4 +
    (-707417 / 10)*n*C2 +
    -28464*J^2 +
    (3692659 / 4320)*n^5 +
    (3189571 / 180)*n^2*C2 +
    (370121 / 30)*n*J^2 +
    21098*C4 +
    (-812 / 9)*n^6 +
    (-26887 / 12)*n^3*C2 +
    (-11323 / 6)*n^2*J^2 +
    -5655*n*C4 +
    -4120*J*C3 +
    -2604*C2^2 +
    (14329 / 2160)*n^7 +
    (2971 / 18)*n^4*C2 +
    (1841 / 12)*n^3*J^2 +
    (6391 / 12)*n^2*C4 +
    588*n*J*C3 +
    (3151 / 6)*n*C2^2 +
    304*J^2*C2 +
    (1624 / 3)*C6 +
    (-197 / 630)*n^8 +
    (-403 / 60)*n^5*C2 +
    (-47 / 6)*n^4*J^2 +
    -23*n^3*C4 +
    -24*n^2*J*C3 +
    -41*n^2*C2^2 +
    -29*n*J^2*C2 +
    -43*n*C6 +
    -6*J^4 +
    -24*J*C5 +
    -51*C2*C4 +
    -24*C3^2 +
    (131 / 18144)*n^9 +
    (19 / 180)*n^6*C2 +
    (13 / 60)*n^5*J^2 +
    (5 / 12)*n^4*C4 +
    (4 / 3)*n^3*C2^2 +
    n^2*J^2*C2 +
    n^2*C6 +
    (1 / 2)*n*J^4 +
    n*C2*C4 +
    2*n*C3^2 +
    J^2*C4 +
    (5 / 3)*C2^3 +
    C8

def Htop10 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    (-431425 / 2)*n +
    (4658018977 / 12600)*n^2 +
    (-992971603 / 5040)*n^3 +
    -930960*C2 +
    (2266409881 / 45360)*n^4 +
    (299768501 / 420)*n*C2 +
    296208*J^2 +
    (-11064263 / 1440)*n^5 +
    (-7640289 / 40)*n^2*C2 +
    (-4229621 / 30)*n*J^2 +
    -246330*C4 +
    (17868521 / 21600)*n^6 +
    (2361233 / 90)*n^3*C2 +
    (1081654 / 45)*n^2*J^2 +
    (1518469 / 20)*n*C4 +
    57312*J*C3 +
    32946*C2^2 +
    (-47281 / 720)*n^7 +
    (-53161 / 24)*n^4*C2 +
    (-8647 / 4)*n^3*J^2 +
    (-26093 / 3)*n^2*C4 +
    (-32200 / 3)*n*J*C3 +
    (-30311 / 4)*n*C2^2 +
    -4834*J^2*C2 +
    -9240*C6 +
    (56863 / 15120)*n^8 +
    (21511 / 180)*n^5*C2 +
    (4505 / 36)*n^4*J^2 +
    (6091 / 12)*n^3*C4 +
    696*n^2*J*C3 +
    (8573 / 12)*n^2*C2^2 +
    (1876 / 3)*n*J^2*C2 +
    (6535 / 6)*n*C6 +
    78*J^4 +
    720*J*C5 +
    (2193 / 2)*C2*C4 +
    456*C3^2 +
    (-473 / 3360)*n^9 +
    (-56 / 15)*n^6*C2 +
    (-293 / 60)*n^5*J^2 +
    (-187 / 12)*n^4*C4 +
    (-56 / 3)*n^3*J*C3 +
    (-71 / 2)*n^3*C2^2 +
    -32*n^2*J^2*C2 +
    (-89 / 2)*n^2*C6 +
    (-21 / 2)*n*J^4 +
    -24*n*J*C5 +
    -83*n*C2*C4 +
    -42*n*C3^2 +
    -31*J^2*C4 +
    -40*J*C2*C3 +
    (-51 / 2)*C2^3 +
    -45*C8 +
    (1187 / 453600)*n^10 +
    (29 / 630)*n^7*C2 +
    (19 / 180)*n^6*J^2 +
    (13 / 60)*n^5*C4 +
    (5 / 6)*n^4*C2^2 +
    (2 / 3)*n^3*J^2*C2 +
    (2 / 3)*n^3*C6 +
    (1 / 2)*n^2*J^4 +
    n^2*C2*C4 +
    2*n^2*C3^2 +
    n*J^2*C4 +
    (5 / 3)*n*C2^3 +
    n*C8 +
    2*J^2*C2^2 +
    C2*C6 +
    3*C4^2

theorem Htop7_diff (n J C2 C3 C4 C5 C6 C7 C8 C9 δ ε : ℚ) :
    Htop7 n J C2 (C3+δ) C4 C5 (C6+ε) C7 C8 C9 - Htop7 n J C2 C3 C4 C5 C6 C7 C8 C9
    = ε-16*J*δ := by unfold Htop7; ring

theorem Htop8_diff (n J C2 C3 C4 C5 C6 C7 C8 C9 δ : ℚ) :
    Htop8 n J C2 (C3+δ) C4 C5 (C6+16*J*δ) C7 C8 C9 - Htop8 n J C2 C3 C4 C5 C6 C7 C8 C9
    = 2*δ*(2*C3+δ-(4*n+82)*J) := by unfold Htop8; ring

theorem Htop9_diff (n J C2 C3 C4 C5 C6 C7 C8 C9 χ ε : ℚ) :
    let δ := (4*n+82)*J-2*C3
    Htop9 n J C2 (C3+δ) C4 (C5+χ) (C6+16*J*δ) C7 (C8+ε) C9 -
      Htop9 n J C2 C3 C4 C5 C6 C7 C8 C9
    = ε-24*J*χ+J*δ*(-32*n+7720/3) := by dsimp [Htop9]; ring

theorem Htop10_diff (n J C2 C3 C4 C5 C6 C7 C8 C9 χ ε : ℚ) :
    let δ := (4*n+82)*J-2*C3
    let r9 := Htop9 n J C2 (C3+δ) C4 (C5+χ) (C6+16*J*δ) C7 (C8+ε) C9 -
      Htop9 n J C2 C3 C4 C5 C6 C7 C8 C9
    let r10 := Htop10 n J C2 (C3+δ) C4 (C5+χ) (C6+16*J*δ) C7 (C8+ε) C9 -
      Htop10 n J C2 C3 C4 C5 C6 C7 C8 C9
    r10-(n-45)*r9 = 4*J*((-6*C2+3*n^2+265*n+15666)*δ-90*χ) := by
  dsimp [Htop9,Htop10]
  ring

end YoungBand

end


/- Module RankMomentPolys -/
section
open scoped BigOperators
namespace YoungBand

theorem rankMomentPull {ι : Type*} (S : Finset ι) (r y : ι → ℚ) (c : ℚ) (k : ℕ) :
    (∑ i ∈ S,r i*(c*y i^k)) = c*(∑ i ∈ S,r i*y i^k) := by
  simp only [mul_left_comm _ c, ← Finset.mul_sum]

def rankMoment0 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    n

def rankMoment1 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    2*J

def rankMoment2 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    (1 / 2)*n +
    (-1 / 2)*n^2 +
    3*C2

def rankMoment3 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    2*J +
    -2*n*J +
    4*C3

def rankMoment4 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    (1 / 3)*n +
    (-1 / 2)*n^2 +
    (1 / 6)*n^3 +
    5*C2 +
    -3*n*C2 +
    -2*J^2 +
    5*C4

def rankMoment5 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    2*J +
    -3*n*J +
    n^2*J +
    10*C3 +
    -4*n*C3 +
    -6*J*C2 +
    6*C5

def rankMoment6 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    (1 / 4)*n +
    (-11 / 24)*n^2 +
    (1 / 4)*n^3 +
    7*C2 +
    (-1 / 24)*n^4 +
    (-13 / 2)*n*C2 +
    -4*J^2 +
    (3 / 2)*n^2*C2 +
    2*n*J^2 +
    (35 / 2)*C4 +
    -5*n*C4 +
    -8*J*C3 +
    (-9 / 2)*C2^2 +
    7*C6

def rankMoment7 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    2*J +
    (-11 / 3)*n*J +
    2*n^2*J +
    (56 / 3)*C3 +
    (-1 / 3)*n^3*J +
    -12*n*C3 +
    -16*J*C2 +
    2*n^2*C3 +
    6*n*J*C2 +
    (4 / 3)*J^3 +
    28*C5 +
    -6*n*C5 +
    -10*J*C4 +
    -12*C2*C3 +
    8*C7

def rankMoment8 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    (1 / 5)*n +
    (-5 / 12)*n^2 +
    (7 / 24)*n^3 +
    9*C2 +
    (-1 / 12)*n^4 +
    (-21 / 2)*n*C2 +
    -6*J^2 +
    (1 / 120)*n^5 +
    4*n^2*C2 +
    5*n*J^2 +
    42*C4 +
    (-1 / 2)*n^3*C2 +
    -1*n^2*J^2 +
    -20*n*C4 +
    -28*J*C3 +
    -15*C2^2 +
    (5 / 2)*n^2*C4 +
    8*n*J*C3 +
    (9 / 2)*n*C2^2 +
    6*J^2*C2 +
    42*C6 +
    -7*n*C6 +
    -12*J*C5 +
    -15*C2*C4 +
    -8*C3^2 +
    9*C8

def rankMoment9 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    2*J +
    (-25 / 6)*n*J +
    (35 / 12)*n^2*J +
    30*C3 +
    (-5 / 6)*n^3*J +
    -25*n*C3 +
    -30*J*C2 +
    (1 / 12)*n^4*J +
    7*n^2*C3 +
    19*n*J*C2 +
    4*J^3 +
    84*C5 +
    (-2 / 3)*n^3*C3 +
    -3*n^2*J*C2 +
    (-4 / 3)*n*J^3 +
    -31*n*C5 +
    -45*J*C4 +
    -50*C2*C3 +
    3*n^2*C5 +
    10*n*J*C4 +
    12*n*C2*C3 +
    8*J^2*C3 +
    9*J*C2^2 +
    60*C7 +
    -8*n*C7 +
    -14*J*C6 +
    -18*C2*C5 +
    -20*C3*C4 +
    10*C9

end YoungBand

end


/- Module RankMoment7 -/
section
open scoped BigOperators
namespace YoungBand

def Htop7B0 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    1812 +
    (-99277 / 30)*n +
    (355657 / 180)*n^2 +
    (-2241 / 4)*n^3 +
    -1078*C2 +
    (3215 / 36)*n^4 +
    (1177 / 3)*n*C2 +
    123*J^2 +
    (-481 / 60)*n^5 +
    -46*n^2*C2 +
    -27*n*J^2 +
    -27*C4 +
    (29 / 90)*n^6 +
    (5 / 3)*n^3*C2 +
    2*n^2*J^2 +
    2*n*C4 +
    2*C2^2

def Htop7B1 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    -918*J +
    (821 / 3)*n*J +
    -29*n^2*J +
    -16*C3 +
    (4 / 3)*n^3*J +
    2*J*C2

def Htop7B2 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    2989 +
    (-4256 / 3)*n +
    (2809 / 12)*n^2 +
    (-101 / 6)*n^3 +
    -44*C2 +
    (5 / 12)*n^4 +
    4*n*C2 +
    J^2

def Htop7B3 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    -18*J

def Htop7B4 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    238 +
    -30*n +
    n^2

def Htop7B6 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    1

set_option maxHeartbeats 0 in
theorem Htop7_drop (n J C2 C3 C4 C5 C6 C7 C8 C9 y : ℚ) :
    Htop7 n J C2 C3 C4 C5 C6 C7 C8 C9 - Htop7 (n-y^0) (J-y^1) (C2-y^2) (C3-y^3) (C4-y^4) (C5-y^5) (C6-y^6) (C7-y^7) (C8-y^8) (C9-y^9)
    = Htop7B0 n J C2 C3 C4 C5 C6 C7 C8 C9 * y^0 +
    Htop7B1 n J C2 C3 C4 C5 C6 C7 C8 C9 * y^1 +
    Htop7B2 n J C2 C3 C4 C5 C6 C7 C8 C9 * y^2 +
    Htop7B3 n J C2 C3 C4 C5 C6 C7 C8 C9 * y^3 +
    Htop7B4 n J C2 C3 C4 C5 C6 C7 C8 C9 * y^4 +
    Htop7B6 n J C2 C3 C4 C5 C6 C7 C8 C9 * y^6 := by
  unfold Htop7 Htop7B0 Htop7B1 Htop7B2 Htop7B3 Htop7B4 Htop7B6
  ring

set_option maxHeartbeats 0 in
theorem Htop7_eigen {ι : Type*} (S : Finset ι) (r y : ι → ℚ) (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ)
    (hm0 : (∑ i ∈ S,r i*y i^0) = rankMoment0 n J C2 C3 C4 C5 C6 C7 C8 C9)
    (hm1 : (∑ i ∈ S,r i*y i^1) = rankMoment1 n J C2 C3 C4 C5 C6 C7 C8 C9)
    (hm2 : (∑ i ∈ S,r i*y i^2) = rankMoment2 n J C2 C3 C4 C5 C6 C7 C8 C9)
    (hm3 : (∑ i ∈ S,r i*y i^3) = rankMoment3 n J C2 C3 C4 C5 C6 C7 C8 C9)
    (hm4 : (∑ i ∈ S,r i*y i^4) = rankMoment4 n J C2 C3 C4 C5 C6 C7 C8 C9)
    (hm6 : (∑ i ∈ S,r i*y i^6) = rankMoment6 n J C2 C3 C4 C5 C6 C7 C8 C9) :
    (∑ i ∈ S,r i*(Htop7 n J C2 C3 C4 C5 C6 C7 C8 C9 - Htop7 (n-(y i)^0) (J-(y i)^1) (C2-(y i)^2) (C3-(y i)^3) (C4-(y i)^4) (C5-(y i)^5) (C6-(y i)^6) (C7-(y i)^7) (C8-(y i)^8) (C9-(y i)^9))) =
      7*Htop7 n J C2 C3 C4 C5 C6 C7 C8 C9 := by
  simp_rw [Htop7_drop]
  simp only [mul_add, Finset.sum_add_distrib, rankMomentPull, hm0,hm1,hm2,hm3,hm4,hm6]
  unfold Htop7 Htop7B0 Htop7B1 Htop7B2 Htop7B3 Htop7B4 Htop7B6 rankMoment0 rankMoment1 rankMoment2 rankMoment3 rankMoment4 rankMoment6
  ring

end YoungBand

end


/- Module RankMoment8 -/
section
open scoped BigOperators
namespace YoungBand

def Htop8B0 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    -12288 +
    (1906147 / 84)*n +
    (-4984909 / 360)*n^2 +
    (1467289 / 360)*n^3 +
    9566*C2 +
    (-25381 / 36)*n^4 +
    (-24529 / 6)*n*C2 +
    -1302*J^2 +
    (5531 / 72)*n^5 +
    (7655 / 12)*n^2*C2 +
    (2039 / 6)*n*J^2 +
    (875 / 2)*C4 +
    (-1801 / 360)*n^6 +
    (-269 / 6)*n^3*C2 +
    (-71 / 2)*n^2*J^2 +
    -57*n*C4 +
    -24*J*C3 +
    (-77 / 2)*C2^2 +
    (191 / 1260)*n^7 +
    (13 / 12)*n^4*C2 +
    (5 / 3)*n^3*J^2 +
    2*n^2*C4 +
    4*n*C2^2 +
    J^2*C2 +
    C6

def Htop8B1 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    8532*J +
    (-8867 / 3)*n*J +
    (2257 / 6)*n^2*J +
    308*C3 +
    (-76 / 3)*n^3*J +
    -24*n*C3 +
    -38*J*C2 +
    (5 / 6)*n^4*J +
    2*n*J*C2 +
    2*J^3

def Htop8B2 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    -25088 +
    (65971 / 5)*n +
    (-7687 / 3)*n^2 +
    (2977 / 12)*n^3 +
    533*C2 +
    (-73 / 6)*n^4 +
    -82*n*C2 +
    -22*J^2 +
    (13 / 60)*n^5 +
    4*n^2*C2 +
    n*J^2 +
    C4

def Htop8B3 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    348*J +
    -26*n*J +
    4*C3

def Htop8B4 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    -2912 +
    (3191 / 6)*n +
    (-63 / 2)*n^2 +
    (2 / 3)*n^3 +
    C2

def Htop8B6 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    -32 +
    n

set_option maxHeartbeats 0 in
theorem Htop8_drop (n J C2 C3 C4 C5 C6 C7 C8 C9 y : ℚ) :
    Htop8 n J C2 C3 C4 C5 C6 C7 C8 C9 - Htop8 (n-y^0) (J-y^1) (C2-y^2) (C3-y^3) (C4-y^4) (C5-y^5) (C6-y^6) (C7-y^7) (C8-y^8) (C9-y^9)
    = Htop8B0 n J C2 C3 C4 C5 C6 C7 C8 C9 * y^0 +
    Htop8B1 n J C2 C3 C4 C5 C6 C7 C8 C9 * y^1 +
    Htop8B2 n J C2 C3 C4 C5 C6 C7 C8 C9 * y^2 +
    Htop8B3 n J C2 C3 C4 C5 C6 C7 C8 C9 * y^3 +
    Htop8B4 n J C2 C3 C4 C5 C6 C7 C8 C9 * y^4 +
    Htop8B6 n J C2 C3 C4 C5 C6 C7 C8 C9 * y^6 := by
  unfold Htop8 Htop8B0 Htop8B1 Htop8B2 Htop8B3 Htop8B4 Htop8B6
  ring

set_option maxHeartbeats 0 in
theorem Htop8_eigen {ι : Type*} (S : Finset ι) (r y : ι → ℚ) (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ)
    (hm0 : (∑ i ∈ S,r i*y i^0) = rankMoment0 n J C2 C3 C4 C5 C6 C7 C8 C9)
    (hm1 : (∑ i ∈ S,r i*y i^1) = rankMoment1 n J C2 C3 C4 C5 C6 C7 C8 C9)
    (hm2 : (∑ i ∈ S,r i*y i^2) = rankMoment2 n J C2 C3 C4 C5 C6 C7 C8 C9)
    (hm3 : (∑ i ∈ S,r i*y i^3) = rankMoment3 n J C2 C3 C4 C5 C6 C7 C8 C9)
    (hm4 : (∑ i ∈ S,r i*y i^4) = rankMoment4 n J C2 C3 C4 C5 C6 C7 C8 C9)
    (hm6 : (∑ i ∈ S,r i*y i^6) = rankMoment6 n J C2 C3 C4 C5 C6 C7 C8 C9) :
    (∑ i ∈ S,r i*(Htop8 n J C2 C3 C4 C5 C6 C7 C8 C9 - Htop8 (n-(y i)^0) (J-(y i)^1) (C2-(y i)^2) (C3-(y i)^3) (C4-(y i)^4) (C5-(y i)^5) (C6-(y i)^6) (C7-(y i)^7) (C8-(y i)^8) (C9-(y i)^9))) =
      8*Htop8 n J C2 C3 C4 C5 C6 C7 C8 C9 := by
  simp_rw [Htop8_drop]
  simp only [mul_add, Finset.sum_add_distrib, rankMomentPull, hm0,hm1,hm2,hm3,hm4,hm6]
  unfold Htop8 Htop8B0 Htop8B1 Htop8B2 Htop8B3 Htop8B4 Htop8B6 rankMoment0 rankMoment1 rankMoment2 rankMoment3 rankMoment4 rankMoment6
  ring

end YoungBand

end


/- Module RankMoment9 -/
section
open scoped BigOperators
namespace YoungBand

def Htop9B0 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    95616 +
    (-37359067 / 210)*n +
    (6156635 / 56)*n^2 +
    (-2960267 / 90)*n^3 +
    -90874*C2 +
    (1694081 / 288)*n^4 +
    (642838 / 15)*n*C2 +
    14386*J^2 +
    (-251663 / 360)*n^5 +
    (-46685 / 6)*n^2*C2 +
    -4267*n*J^2 +
    -6211*C4 +
    (8035 / 144)*n^6 +
    (1459 / 2)*n^3*C2 +
    (6113 / 12)*n^2*J^2 +
    (6815 / 6)*n*C4 +
    612*J*C3 +
    (1135 / 2)*C2^2 +
    (-6959 / 2520)*n^7 +
    (-211 / 6)*n^4*C2 +
    (-67 / 2)*n^3*J^2 +
    (-143 / 2)*n^2*C4 +
    -48*n*J*C3 +
    -86*n*C2^2 +
    -30*J^2*C2 +
    -44*C6 +
    (131 / 2016)*n^8 +
    (19 / 30)*n^5*C2 +
    (13 / 12)*n^4*J^2 +
    (5 / 3)*n^3*C4 +
    4*n^2*C2^2 +
    2*n*J^2*C2 +
    2*n*C6 +
    (1 / 2)*J^4 +
    C2*C4 +
    2*C3^2

def Htop9B1 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    -85700*J +
    (498131 / 15)*n*J +
    (-28759 / 6)*n^2*J +
    -4732*C3 +
    (2243 / 6)*n^3*J +
    636*n*C3 +
    668*J*C2 +
    (-107 / 6)*n^4*J +
    -24*n^2*C3 +
    -62*n*J*C2 +
    -26*J^3 +
    -24*C5 +
    (13 / 30)*n^5*J +
    2*n^2*J*C2 +
    2*n*J^3 +
    2*J*C4

def Htop9B2 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    231020 +
    (-1953029 / 15)*n +
    (2510753 / 90)*n^2 +
    -3157*n^3 +
    -6677*C2 +
    (7529 / 36)*n^4 +
    (3760 / 3)*n*C2 +
    373*J^2 +
    (-227 / 30)*n^5 +
    -91*n^2*C2 +
    -34*n*J^2 +
    -53*C4 +
    (19 / 180)*n^6 +
    (8 / 3)*n^3*C2 +
    n^2*J^2 +
    n*C4 +
    5*C2^2

def Htop9B3 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    -5426*J +
    700*n*J +
    -26*n^2*J +
    -52*C3 +
    4*n*C3

def Htop9B4 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    35553 +
    (-16139 / 2)*n +
    (8089 / 12)*n^2 +
    -26*n^3 +
    -57*C2 +
    (5 / 12)*n^4 +
    n*C2 +
    J^2

def Htop9B5 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    -26*J

def Htop9B6 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    690 +
    -48*n +
    n^2

def Htop9B8 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    1

set_option maxHeartbeats 0 in
theorem Htop9_drop (n J C2 C3 C4 C5 C6 C7 C8 C9 y : ℚ) :
    Htop9 n J C2 C3 C4 C5 C6 C7 C8 C9 - Htop9 (n-y^0) (J-y^1) (C2-y^2) (C3-y^3) (C4-y^4) (C5-y^5) (C6-y^6) (C7-y^7) (C8-y^8) (C9-y^9)
    = Htop9B0 n J C2 C3 C4 C5 C6 C7 C8 C9 * y^0 +
    Htop9B1 n J C2 C3 C4 C5 C6 C7 C8 C9 * y^1 +
    Htop9B2 n J C2 C3 C4 C5 C6 C7 C8 C9 * y^2 +
    Htop9B3 n J C2 C3 C4 C5 C6 C7 C8 C9 * y^3 +
    Htop9B4 n J C2 C3 C4 C5 C6 C7 C8 C9 * y^4 +
    Htop9B5 n J C2 C3 C4 C5 C6 C7 C8 C9 * y^5 +
    Htop9B6 n J C2 C3 C4 C5 C6 C7 C8 C9 * y^6 +
    Htop9B8 n J C2 C3 C4 C5 C6 C7 C8 C9 * y^8 := by
  unfold Htop9 Htop9B0 Htop9B1 Htop9B2 Htop9B3 Htop9B4 Htop9B5 Htop9B6 Htop9B8
  ring

set_option maxHeartbeats 0 in
theorem Htop9_eigen {ι : Type*} (S : Finset ι) (r y : ι → ℚ) (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ)
    (hm0 : (∑ i ∈ S,r i*y i^0) = rankMoment0 n J C2 C3 C4 C5 C6 C7 C8 C9)
    (hm1 : (∑ i ∈ S,r i*y i^1) = rankMoment1 n J C2 C3 C4 C5 C6 C7 C8 C9)
    (hm2 : (∑ i ∈ S,r i*y i^2) = rankMoment2 n J C2 C3 C4 C5 C6 C7 C8 C9)
    (hm3 : (∑ i ∈ S,r i*y i^3) = rankMoment3 n J C2 C3 C4 C5 C6 C7 C8 C9)
    (hm4 : (∑ i ∈ S,r i*y i^4) = rankMoment4 n J C2 C3 C4 C5 C6 C7 C8 C9)
    (hm5 : (∑ i ∈ S,r i*y i^5) = rankMoment5 n J C2 C3 C4 C5 C6 C7 C8 C9)
    (hm6 : (∑ i ∈ S,r i*y i^6) = rankMoment6 n J C2 C3 C4 C5 C6 C7 C8 C9)
    (hm8 : (∑ i ∈ S,r i*y i^8) = rankMoment8 n J C2 C3 C4 C5 C6 C7 C8 C9) :
    (∑ i ∈ S,r i*(Htop9 n J C2 C3 C4 C5 C6 C7 C8 C9 - Htop9 (n-(y i)^0) (J-(y i)^1) (C2-(y i)^2) (C3-(y i)^3) (C4-(y i)^4) (C5-(y i)^5) (C6-(y i)^6) (C7-(y i)^7) (C8-(y i)^8) (C9-(y i)^9))) =
      9*Htop9 n J C2 C3 C4 C5 C6 C7 C8 C9 := by
  simp_rw [Htop9_drop]
  simp only [mul_add, Finset.sum_add_distrib, rankMomentPull, hm0,hm1,hm2,hm3,hm4,hm5,hm6,hm8]
  unfold Htop9 Htop9B0 Htop9B1 Htop9B2 Htop9B3 Htop9B4 Htop9B5 Htop9B6 Htop9B8 rankMoment0 rankMoment1 rankMoment2 rankMoment3 rankMoment4 rankMoment5 rankMoment6 rankMoment8
  ring

end YoungBand

end


/- Module RankMoment10 -/
section
open scoped BigOperators
namespace YoungBand

def Htop10B0 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    -840960 +
    (1983434681 / 1260)*n +
    (-353367923 / 360)*n^2 +
    (6707859233 / 22680)*n^3 +
    933316*C2 +
    (-38452463 / 720)*n^4 +
    (-14106079 / 30)*n*C2 +
    -167316*J^2 +
    (14194457 / 2160)*n^5 +
    (16785007 / 180)*n^2*C2 +
    (1652531 / 30)*n*J^2 +
    (170289 / 2)*C4 +
    (-207847 / 360)*n^6 +
    (-20263 / 2)*n^3*C2 +
    (-14573 / 2)*n^2*J^2 +
    (-37963 / 2)*n*C4 +
    -11448*J*C3 +
    (-16657 / 2)*C2^2 +
    (268139 / 7560)*n^7 +
    (23585 / 36)*n^4*C2 +
    (1103 / 2)*n^3*J^2 +
    (19421 / 12)*n^2*C4 +
    1448*n*J*C3 +
    (4616 / 3)*n*C2^2 +
    658*J^2*C2 +
    (3403 / 3)*C6 +
    (-997 / 720)*n^8 +
    (-701 / 30)*n^5*C2 +
    -26*n^4*J^2 +
    (-129 / 2)*n^3*C4 +
    -56*n^2*J*C3 +
    (-223 / 2)*n^2*C2^2 +
    -66*n*J^2*C2 +
    -91*n*C6 +
    -11*J^4 +
    -24*J*C5 +
    -84*C2*C4 +
    -44*C3^2 +
    (1187 / 45360)*n^9 +
    (29 / 90)*n^6*C2 +
    (19 / 30)*n^5*J^2 +
    (13 / 12)*n^4*C4 +
    (10 / 3)*n^3*C2^2 +
    2*n^2*J^2*C2 +
    2*n^2*C6 +
    n*J^4 +
    2*n*C2*C4 +
    4*n*C3^2 +
    J^2*C4 +
    (5 / 3)*C2^3 +
    C8

def Htop10B1 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    927048*J +
    (-5882152 / 15)*n*J +
    (2819093 / 45)*n^2*J +
    68760*C3 +
    (-10853 / 2)*n^3*J +
    (-36544 / 3)*n*C3 +
    -10984*J*C2 +
    (5441 / 18)*n^4*J +
    752*n^2*C3 +
    (4148 / 3)*n*J*C2 +
    356*J^3 +
    744*C5 +
    (-331 / 30)*n^5*J +
    (-56 / 3)*n^3*C3 +
    -68*n^2*J*C2 +
    -46*n*J^3 +
    -24*n*C5 +
    -64*J*C4 +
    -40*C2*C3 +
    (19 / 90)*n^6*J +
    (4 / 3)*n^3*J*C2 +
    2*n^2*J^3 +
    2*n*J*C4 +
    4*J*C2^2

def Htop10B2 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    -2327800 +
    (38640249 / 28)*n +
    (-113608987 / 360)*n^2 +
    (7034521 / 180)*n^3 +
    88041*C2 +
    (-217535 / 72)*n^4 +
    (-113545 / 6)*n*C2 +
    -6026*J^2 +
    (2671 / 18)*n^5 +
    (10115 / 6)*n^2*C2 +
    (2281 / 3)*n*J^2 +
    (2425 / 2)*C4 +
    (-749 / 180)*n^6 +
    (-235 / 3)*n^3*C2 +
    -37*n^2*J^2 +
    -86*n*C4 +
    -40*J*C3 +
    (-167 / 2)*C2^2 +
    (29 / 630)*n^7 +
    (5 / 3)*n^4*C2 +
    (2 / 3)*n^3*J^2 +
    n^2*C4 +
    5*n*C2^2 +
    4*J^2*C2 +
    C6

def Htop10B3 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    80100*J +
    -13610*n*J +
    822*n^2*J +
    1040*C3 +
    -20*n^3*J +
    -92*n*C3 +
    -48*J*C2 +
    4*n^2*C3

def Htop10B4 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    -447090 +
    (1753583 / 15)*n +
    (-23857 / 2)*n^2 +
    (2521 / 4)*n^3 +
    1306*C2 +
    (-35 / 2)*n^4 +
    -90*n*C2 +
    -34*J^2 +
    (13 / 60)*n^5 +
    n^2*C2 +
    n*J^2 +
    6*C4

def Htop10B5 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    852*J +
    -26*n*J

def Htop10B6 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    -12900 +
    (8027 / 6)*n +
    (-99 / 2)*n^2 +
    (2 / 3)*n^3 +
    C2

def Htop10B8 (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ) : ℚ :=
    -50 +
    n

set_option maxHeartbeats 0 in
theorem Htop10_drop (n J C2 C3 C4 C5 C6 C7 C8 C9 y : ℚ) :
    Htop10 n J C2 C3 C4 C5 C6 C7 C8 C9 - Htop10 (n-y^0) (J-y^1) (C2-y^2) (C3-y^3) (C4-y^4) (C5-y^5) (C6-y^6) (C7-y^7) (C8-y^8) (C9-y^9)
    = Htop10B0 n J C2 C3 C4 C5 C6 C7 C8 C9 * y^0 +
    Htop10B1 n J C2 C3 C4 C5 C6 C7 C8 C9 * y^1 +
    Htop10B2 n J C2 C3 C4 C5 C6 C7 C8 C9 * y^2 +
    Htop10B3 n J C2 C3 C4 C5 C6 C7 C8 C9 * y^3 +
    Htop10B4 n J C2 C3 C4 C5 C6 C7 C8 C9 * y^4 +
    Htop10B5 n J C2 C3 C4 C5 C6 C7 C8 C9 * y^5 +
    Htop10B6 n J C2 C3 C4 C5 C6 C7 C8 C9 * y^6 +
    Htop10B8 n J C2 C3 C4 C5 C6 C7 C8 C9 * y^8 := by
  unfold Htop10 Htop10B0 Htop10B1 Htop10B2 Htop10B3 Htop10B4 Htop10B5 Htop10B6 Htop10B8
  ring

set_option maxHeartbeats 0 in
theorem Htop10_eigen {ι : Type*} (S : Finset ι) (r y : ι → ℚ) (n J C2 C3 C4 C5 C6 C7 C8 C9 : ℚ)
    (hm0 : (∑ i ∈ S,r i*y i^0) = rankMoment0 n J C2 C3 C4 C5 C6 C7 C8 C9)
    (hm1 : (∑ i ∈ S,r i*y i^1) = rankMoment1 n J C2 C3 C4 C5 C6 C7 C8 C9)
    (hm2 : (∑ i ∈ S,r i*y i^2) = rankMoment2 n J C2 C3 C4 C5 C6 C7 C8 C9)
    (hm3 : (∑ i ∈ S,r i*y i^3) = rankMoment3 n J C2 C3 C4 C5 C6 C7 C8 C9)
    (hm4 : (∑ i ∈ S,r i*y i^4) = rankMoment4 n J C2 C3 C4 C5 C6 C7 C8 C9)
    (hm5 : (∑ i ∈ S,r i*y i^5) = rankMoment5 n J C2 C3 C4 C5 C6 C7 C8 C9)
    (hm6 : (∑ i ∈ S,r i*y i^6) = rankMoment6 n J C2 C3 C4 C5 C6 C7 C8 C9)
    (hm8 : (∑ i ∈ S,r i*y i^8) = rankMoment8 n J C2 C3 C4 C5 C6 C7 C8 C9) :
    (∑ i ∈ S,r i*(Htop10 n J C2 C3 C4 C5 C6 C7 C8 C9 - Htop10 (n-(y i)^0) (J-(y i)^1) (C2-(y i)^2) (C3-(y i)^3) (C4-(y i)^4) (C5-(y i)^5) (C6-(y i)^6) (C7-(y i)^7) (C8-(y i)^8) (C9-(y i)^9))) =
      10*Htop10 n J C2 C3 C4 C5 C6 C7 C8 C9 := by
  simp_rw [Htop10_drop]
  simp only [mul_add, Finset.sum_add_distrib, rankMomentPull, hm0,hm1,hm2,hm3,hm4,hm5,hm6,hm8]
  unfold Htop10 Htop10B0 Htop10B1 Htop10B2 Htop10B3 Htop10B4 Htop10B5 Htop10B6 Htop10B8 rankMoment0 rankMoment1 rankMoment2 rankMoment3 rankMoment4 rankMoment5 rankMoment6 rankMoment8
  ring

end YoungBand

end


/- Module RankCharts -/
section
open scoped BigOperators
open Finset
namespace YoungBand

def boxPow (μ : YoungDiagram) (k : ℕ) : ℚ := ∑ c ∈ μ.cells, (boxContent c)^k

@[simp] theorem boxPow_zero (μ : YoungDiagram) : boxPow μ 0 = μ.cells.card := by
  simp [boxPow]

theorem boxPow_betaDown (μ : YoungDiagram) (l i : ℕ) (h : i ∈ betaCorners μ l) (k : ℕ) :
    boxPow (betaDown μ i) k = boxPow μ k - (betaRow μ.rowLen i)^k := by
  rw [betaDown_eq (betaCorners_mem.mp h).2]
  exact betaPred_content_sum μ i (betaCorners_mem.mp h).2 (fun x => x^k)

def rankChart7 (μ : YoungDiagram) : ℚ := Htop7 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9)

theorem rankChart7_eigen (μ : YoungDiagram) (l : ℕ)
    (hm0 : (∑ i ∈ betaCorners μ l, betaCornerWeight μ.rowLen l i * (betaRow μ.rowLen i)^0) =
      rankMoment0 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9))
    (hm1 : (∑ i ∈ betaCorners μ l, betaCornerWeight μ.rowLen l i * (betaRow μ.rowLen i)^1) =
      rankMoment1 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9))
    (hm2 : (∑ i ∈ betaCorners μ l, betaCornerWeight μ.rowLen l i * (betaRow μ.rowLen i)^2) =
      rankMoment2 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9))
    (hm3 : (∑ i ∈ betaCorners μ l, betaCornerWeight μ.rowLen l i * (betaRow μ.rowLen i)^3) =
      rankMoment3 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9))
    (hm4 : (∑ i ∈ betaCorners μ l, betaCornerWeight μ.rowLen l i * (betaRow μ.rowLen i)^4) =
      rankMoment4 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9))

    (hm6 : (∑ i ∈ betaCorners μ l, betaCornerWeight μ.rowLen l i * (betaRow μ.rowLen i)^6) =
      rankMoment6 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9)) :
    (∑ i ∈ betaCorners μ l, betaCornerWeight μ.rowLen l i *
      (rankChart7 μ - rankChart7 (betaDown μ i))) = 7 * rankChart7 μ := by
  unfold rankChart7
  rw [← Htop7_eigen (betaCorners μ l) (betaCornerWeight μ.rowLen l) (betaRow μ.rowLen)
    (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9) hm0 hm1 hm2 hm3 hm4 hm6]
  apply sum_congr rfl
  intro i hi
  simp only [boxPow_betaDown μ l i hi]

def rankChart8 (μ : YoungDiagram) : ℚ := Htop8 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9)

theorem rankChart8_eigen (μ : YoungDiagram) (l : ℕ)
    (hm0 : (∑ i ∈ betaCorners μ l, betaCornerWeight μ.rowLen l i * (betaRow μ.rowLen i)^0) =
      rankMoment0 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9))
    (hm1 : (∑ i ∈ betaCorners μ l, betaCornerWeight μ.rowLen l i * (betaRow μ.rowLen i)^1) =
      rankMoment1 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9))
    (hm2 : (∑ i ∈ betaCorners μ l, betaCornerWeight μ.rowLen l i * (betaRow μ.rowLen i)^2) =
      rankMoment2 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9))
    (hm3 : (∑ i ∈ betaCorners μ l, betaCornerWeight μ.rowLen l i * (betaRow μ.rowLen i)^3) =
      rankMoment3 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9))
    (hm4 : (∑ i ∈ betaCorners μ l, betaCornerWeight μ.rowLen l i * (betaRow μ.rowLen i)^4) =
      rankMoment4 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9))

    (hm6 : (∑ i ∈ betaCorners μ l, betaCornerWeight μ.rowLen l i * (betaRow μ.rowLen i)^6) =
      rankMoment6 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9)) :
    (∑ i ∈ betaCorners μ l, betaCornerWeight μ.rowLen l i *
      (rankChart8 μ - rankChart8 (betaDown μ i))) = 8 * rankChart8 μ := by
  unfold rankChart8
  rw [← Htop8_eigen (betaCorners μ l) (betaCornerWeight μ.rowLen l) (betaRow μ.rowLen)
    (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9) hm0 hm1 hm2 hm3 hm4 hm6]
  apply sum_congr rfl
  intro i hi
  simp only [boxPow_betaDown μ l i hi]

def rankChart9 (μ : YoungDiagram) : ℚ := Htop9 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9)

theorem rankChart9_eigen (μ : YoungDiagram) (l : ℕ)
    (hm0 : (∑ i ∈ betaCorners μ l, betaCornerWeight μ.rowLen l i * (betaRow μ.rowLen i)^0) =
      rankMoment0 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9))
    (hm1 : (∑ i ∈ betaCorners μ l, betaCornerWeight μ.rowLen l i * (betaRow μ.rowLen i)^1) =
      rankMoment1 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9))
    (hm2 : (∑ i ∈ betaCorners μ l, betaCornerWeight μ.rowLen l i * (betaRow μ.rowLen i)^2) =
      rankMoment2 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9))
    (hm3 : (∑ i ∈ betaCorners μ l, betaCornerWeight μ.rowLen l i * (betaRow μ.rowLen i)^3) =
      rankMoment3 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9))
    (hm4 : (∑ i ∈ betaCorners μ l, betaCornerWeight μ.rowLen l i * (betaRow μ.rowLen i)^4) =
      rankMoment4 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9))
    (hm5 : (∑ i ∈ betaCorners μ l, betaCornerWeight μ.rowLen l i * (betaRow μ.rowLen i)^5) =
      rankMoment5 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9))
    (hm6 : (∑ i ∈ betaCorners μ l, betaCornerWeight μ.rowLen l i * (betaRow μ.rowLen i)^6) =
      rankMoment6 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9))

    (hm8 : (∑ i ∈ betaCorners μ l, betaCornerWeight μ.rowLen l i * (betaRow μ.rowLen i)^8) =
      rankMoment8 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9)) :
    (∑ i ∈ betaCorners μ l, betaCornerWeight μ.rowLen l i *
      (rankChart9 μ - rankChart9 (betaDown μ i))) = 9 * rankChart9 μ := by
  unfold rankChart9
  rw [← Htop9_eigen (betaCorners μ l) (betaCornerWeight μ.rowLen l) (betaRow μ.rowLen)
    (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9) hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm8]
  apply sum_congr rfl
  intro i hi
  simp only [boxPow_betaDown μ l i hi]

def rankChart10 (μ : YoungDiagram) : ℚ := Htop10 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9)

theorem rankChart10_eigen (μ : YoungDiagram) (l : ℕ)
    (hm0 : (∑ i ∈ betaCorners μ l, betaCornerWeight μ.rowLen l i * (betaRow μ.rowLen i)^0) =
      rankMoment0 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9))
    (hm1 : (∑ i ∈ betaCorners μ l, betaCornerWeight μ.rowLen l i * (betaRow μ.rowLen i)^1) =
      rankMoment1 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9))
    (hm2 : (∑ i ∈ betaCorners μ l, betaCornerWeight μ.rowLen l i * (betaRow μ.rowLen i)^2) =
      rankMoment2 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9))
    (hm3 : (∑ i ∈ betaCorners μ l, betaCornerWeight μ.rowLen l i * (betaRow μ.rowLen i)^3) =
      rankMoment3 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9))
    (hm4 : (∑ i ∈ betaCorners μ l, betaCornerWeight μ.rowLen l i * (betaRow μ.rowLen i)^4) =
      rankMoment4 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9))
    (hm5 : (∑ i ∈ betaCorners μ l, betaCornerWeight μ.rowLen l i * (betaRow μ.rowLen i)^5) =
      rankMoment5 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9))
    (hm6 : (∑ i ∈ betaCorners μ l, betaCornerWeight μ.rowLen l i * (betaRow μ.rowLen i)^6) =
      rankMoment6 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9))

    (hm8 : (∑ i ∈ betaCorners μ l, betaCornerWeight μ.rowLen l i * (betaRow μ.rowLen i)^8) =
      rankMoment8 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9)) :
    (∑ i ∈ betaCorners μ l, betaCornerWeight μ.rowLen l i *
      (rankChart10 μ - rankChart10 (betaDown μ i))) = 10 * rankChart10 μ := by
  unfold rankChart10
  rw [← Htop10_eigen (betaCorners μ l) (betaCornerWeight μ.rowLen l) (betaRow μ.rowLen)
    (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9) hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm8]
  apply sum_congr rfl
  intro i hi
  simp only [boxPow_betaDown μ l i hi]

end YoungBand

end


/- Module RankTwoTranspose -/
section
open scoped BigOperators
open Finset

namespace YoungBand

theorem young_card_transpose (μ : YoungDiagram) : μ.transpose.cells.card = μ.cells.card := by
  unfold YoungDiagram.transpose
  simp

theorem young_boxPow_transpose (μ : YoungDiagram) (k : ℕ) :
    boxPow μ.transpose k = (-1:ℚ)^k * boxPow μ k := by
  unfold boxPow YoungDiagram.transpose
  simp only [Equiv.finsetCongr_apply, Finset.sum_map, Equiv.toEmbedding_apply]
  have h (c : ℕ × ℕ) : boxContent ((Equiv.prodComm ℕ ℕ) c) = (-1:ℚ)*boxContent c := by
    rcases c with ⟨i,j⟩
    simp [boxContent,Equiv.prodComm_apply]
  simp_rw [h, mul_pow, Finset.mul_sum]

theorem transpose_published_mem (μ : YoungDiagram) (k : ℕ) (p : Fin (k+1) → YoungDiagram) :
    (fun i => (p i).transpose) ∈ publishedDeletions μ.transpose k ↔
     p ∈ publishedDeletions μ k := by
  change ((p 0).transpose = μ.transpose ∧ ∀ i : Fin k,
    (p i.succ).transpose ≤ (p i.castSucc).transpose ∧
      (p i.castSucc).transpose.cells.card=(p i.succ).transpose.cells.card+1) ↔ _
  simp only [YoungDiagram.transpose_eq_iff,YoungDiagram.transpose_le_iff,
    young_card_transpose,publishedDeletions,Set.mem_setOf_eq]

noncomputable def published_transpose_equiv (μ : YoungDiagram) (k : ℕ) :
    publishedDeletions μ k ≃ publishedDeletions μ.transpose k where
  toFun p := ⟨fun i => (p.1 i).transpose,(transpose_published_mem _ _ _).mpr p.2⟩
  invFun p := ⟨fun i => (p.1 i).transpose,by
    simpa only [YoungDiagram.transpose_transpose] using
      (transpose_published_mem μ.transpose k p.1).mpr p.2⟩
  left_inv p := Subtype.ext (funext fun i => YoungDiagram.transpose_transpose _)
  right_inv p := Subtype.ext (funext fun i => YoungDiagram.transpose_transpose _)

theorem publishedDeletions_transpose (μ : YoungDiagram) (k : ℕ) :
    (publishedDeletions μ.transpose k).ncard = (publishedDeletions μ k).ncard :=
  (Nat.card_congr (published_transpose_equiv μ k)).symm

end YoungBand

end


/- Module BetaVandermonde -/
section
/-! Ordered differences for the decreasing beta nodes of a Young diagram. -/

open Finset
namespace YoungBand

variable {ι F : Type*} [LinearOrder ι] [Field F]
variable (s : Finset ι) (y : ι → F)

/-- The positive-sign convention for decreasing nodes. -/
def betaV : F := ∏ a ∈ s, ∏ b ∈ s, if a < b then y a - y b else 1

theorem betaV_range (l : ℕ) (v : ℕ → F) :
    betaV (range l) v = ∏ j ∈ range l, ∏ i ∈ range j, (v i - v j) := by
  rw [betaV, Finset.prod_comm]
  refine Finset.prod_congr rfl ?_
  intro j hj
  have hf : (range l).filter (· < j) = range j := by
    ext i
    simp only [mem_filter, mem_range]
    exact and_iff_right_of_imp (fun h => lt_trans h (mem_range.mp hj))
  rw [← hf, Finset.prod_filter]

theorem betaV_ne_zero (hinj : Set.InjOn y s) : betaV s y ≠ 0 := by
  simp only [betaV, Finset.prod_ne_zero_iff]
  intro a ha b hb
  by_cases h : a < b
  · rw [if_pos h]
    exact sub_ne_zero.mpr (fun e => h.ne (hinj ha hb e))
  · rw [if_neg h]
    exact one_ne_zero

theorem betaV_erase {i : ι} (hi : i ∈ s) :
    betaV s y = betaV (s.erase i) y *
      ∏ j ∈ s.erase i, if i < j then y i - y j else y j - y i := by
  let f := fun a b => if a < b then y a - y b else 1
  have hdiag : f i i = 1 := if_neg (lt_irrefl i)
  have hsplit (a : ι) : ∏ b ∈ s, f a b = f a i * ∏ b ∈ s.erase i, f a b :=
    (Finset.mul_prod_erase s (f a) hi).symm
  change (∏ a ∈ s, ∏ b ∈ s, f a b) =
    (∏ a ∈ s.erase i, ∏ b ∈ s.erase i, f a b) * _
  rw [← Finset.mul_prod_erase s (fun a => ∏ b ∈ s, f a b) hi]
  simp_rw [hsplit]
  rw [hdiag, one_mul, Finset.prod_mul_distrib, ← mul_assoc,
    mul_comm _ (∏ a ∈ s.erase i, ∏ b ∈ s.erase i, f a b), ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl ?_
  intro j hj
  rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with h | h
  · simp [f, h, not_lt_of_ge h.le]
  · simp [f, h, not_lt_of_ge h.le]

/-- Only the old nodes must be distinct. The updated node may collide. -/
theorem betaV_update (hinj : Set.InjOn y s) {i : ι} (hi : i ∈ s) (z : F) :
    betaV s (Function.update y i z) =
      betaV s y * ∏ j ∈ s.erase i, (z - y j) / (y i - y j) := by
  have hrest : betaV (s.erase i) (Function.update y i z) = betaV (s.erase i) y := by
    unfold betaV
    refine Finset.prod_congr rfl ?_
    intro a ha
    refine Finset.prod_congr rfl ?_
    intro b hb
    rw [Function.update_of_ne (mem_erase.mp ha).1, Function.update_of_ne (mem_erase.mp hb).1]
  rw [betaV_erase s _ hi, betaV_erase s y hi, hrest, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl ?_
  intro j hj
  obtain ⟨hne, hjs⟩ := mem_erase.mp hj
  have hy : y i - y j ≠ 0 := sub_ne_zero.mpr (fun e => hne (hinj hjs hi e.symm))
  rw [Function.update_self, Function.update_of_ne hne]
  by_cases h : i < j
  · rw [if_pos h, if_pos h, mul_comm (y i - y j), div_mul_cancel₀ _ hy]
  · rw [if_neg h, if_neg h, ← neg_sub (y i) (y j), ← neg_sub z (y j),
      neg_mul, mul_comm (y i - y j), div_mul_cancel₀ _ hy]

theorem betaV_decrement (hinj : Set.InjOn y s) {i : ι} (hi : i ∈ s) :
    betaV s (Function.update y i (y i - 1)) =
      betaV s y * ∏ j ∈ s.erase i, (y i - 1 - y j) / (y i - y j) :=
  betaV_update s y hinj hi (y i - 1)

theorem betaV_decrement_ratio (hinj : Set.InjOn y s) {i : ι} (hi : i ∈ s) :
    betaV s (Function.update y i (y i - 1)) / betaV s y =
      ∏ j ∈ s.erase i, (y i - 1 - y j) / (y i - y j) := by
  rw [betaV_decrement s y hinj hi, mul_comm, mul_div_cancel_right₀ _ (betaV_ne_zero s y hinj)]

end YoungBand

end


/- Module BetaFactorial -/
section
open Finset
namespace YoungBand

/-- Product of the factorials of the nonnegative, shifted beta numbers. -/
def betaFac (l : ℕ) (r : ℕ → ℕ) : ℚ :=
  ∏ i ∈ range l, ((r i + (l - 1 - i)).factorial : ℚ)

theorem betaFac_pos (l : ℕ) (r : ℕ → ℕ) : 0 < betaFac l r := by
  apply prod_pos
  intro i _
  exact_mod_cast Nat.factorial_pos _

theorem betaFac_zero (l : ℕ) : betaFac l (fun _ => 0) =
    ∏ i ∈ range l, (i.factorial : ℚ) := by
  simpa only [betaFac, zero_add] using
    prod_range_reflect (fun i => (i.factorial : ℚ)) l

theorem betaFac_decrement (l : ℕ) (r : ℕ → ℕ) {i : ℕ}
    (hi : i ∈ range l) (hp : 0 < r i) :
    betaFac l r = (betaRow r i + l) * betaFac l (Function.update r i (r i - 1)) := by
  have hil := mem_range.mp hi
  have hs : ((r i + (l - 1 - i) : ℕ) : ℚ) = betaRow r i + l := by
    rw [show l - 1 - i = l - (i+1) by omega, Nat.cast_add,
      Nat.cast_sub (show i+1 ≤ l by omega)]
    unfold betaRow
    ring
  have hshift : (((r i + (l - 1 - i)).factorial : ℕ) : ℚ) =
      (betaRow r i + l) * (((r i - 1 + (l - 1 - i)).factorial : ℕ) : ℚ) := by
    rw [← Nat.mul_factorial_pred (show r i + (l - 1 - i) ≠ 0 by omega),
      show r i + (l - 1 - i) - 1 = r i - 1 + (l - 1 - i) by omega,
      Nat.cast_mul, hs]
  unfold betaFac
  rw [← mul_prod_erase (range l) (fun j => ((r j + (l - 1 - j)).factorial : ℚ)) hi,
    ← mul_prod_erase (range l)
      (fun j => ((Function.update r i (r i - 1) j + (l - 1 - j)).factorial : ℚ)) hi,
    Function.update_self, hshift, mul_assoc]
  congr 1
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem betaRow_decrement_eq (r : ℕ → ℕ) {i : ℕ} (hp : 0 < r i) :
    betaRow (Function.update r i (r i - 1)) =
      Function.update (betaRow r) i (betaRow r i - 1) := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [betaRow, Function.update_self, Nat.cast_sub hp, Nat.cast_one]
    ring
  · simp [betaRow, Function.update_of_ne h]

theorem betaEmpty_row (j : ℕ) :
    (∏ i ∈ range j, (betaRow (fun _ => 0) i - betaRow (fun _ => 0) j)) =
      (j.factorial : ℚ) := by
  rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod,
    ← prod_range_reflect (fun i => ((i+1 : ℕ) : ℚ)) j]
  apply prod_congr rfl
  intro i hi
  have hij := mem_range.mp hi
  rw [show j - 1 - i + 1 = j - i by omega, Nat.cast_sub (Nat.le_of_lt hij)]
  unfold betaRow
  push_cast
  ring


theorem betaV_zero_rows (l : ℕ) : betaV (range l) (betaRow (fun _ => 0)) =
    betaFac l (fun _ => 0) := by
  rw [betaV_range, betaFac_zero]
  exact prod_congr rfl (fun j _ => betaEmpty_row j)

/-- Candidate count of full deletion paths; n is the size and l the fixed row padding. -/
def betaDim (l n : ℕ) (r : ℕ → ℕ) : ℚ :=
  (n.factorial : ℚ) * betaV (range l) (betaRow r) / betaFac l r

theorem betaDim_zero (l : ℕ) : betaDim l 0 (fun _ => 0) = 1 := by
  rw [betaDim, betaV_zero_rows, Nat.factorial_zero, Nat.cast_one, one_mul,
    div_self (betaFac_pos l _).ne']

theorem betaDim_pos (l n : ℕ) {r : ℕ → ℕ} (hr : Antitone r) :
    0 < betaDim l n r := by
  apply div_pos _ (betaFac_pos l r)
  apply mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
  rw [betaV_range]
  exact prod_pos fun j _ => prod_pos fun i hi =>
    sub_pos.mpr (betaRow_strictAnti hr (mem_range.mp hi))

/-- Even an illegal lowering of a positive row is harmless: then both the residue
and the Vandermonde on the lowered rows vanish. -/
theorem betaDim_decrement {l n : ℕ} {r : ℕ → ℕ} (hr : Antitone r)
    (hn : 0 < n) {i : ℕ} (hi : i < l) (hp : 0 < r i) :
    betaCornerWeight r l i * betaDim l n r =
      (n : ℚ) * betaDim l (n-1) (Function.update r i (r i - 1)) := by
  have hfact : (n.factorial : ℚ) = (n : ℚ) * ((n-1).factorial : ℚ) := by
    exact_mod_cast (Nat.mul_factorial_pred hn.ne').symm
  have hshift : betaRow r i + l ≠ 0 := by
    have hnz := (betaFac_pos l r).ne'
    rw [betaFac_decrement l r (mem_range.mpr hi) hp] at hnz
    exact left_ne_zero_of_mul hnz
  have hrest := (betaFac_pos l (Function.update r i (r i - 1))).ne'
  rw [betaCornerWeight_eq hi, betaDim, betaDim, betaRow_decrement_eq r hp,
    betaV_decrement _ _ (betaRow_strictAnti hr).injective.injOn (mem_range.mpr hi),
    betaFac_decrement l r (mem_range.mpr hi) hp, hfact]
  field_simp

theorem betaDim_weight {l n : ℕ} {r : ℕ → ℕ} (hr : Antitone r)
    (hn : 0 < n) {i : ℕ} (hi : i < l) (hp : 0 < r i) :
    betaCornerWeight r l i =
      (n : ℚ) * betaDim l (n-1) (Function.update r i (r i - 1)) / betaDim l n r :=
  (eq_div_iff (betaDim_pos l n hr).ne').mpr (betaDim_decrement hr hn hi hp)

/-- Zero residues contribute nothing; transfer any rational statistic to legal predecessors. -/
theorem betaDim_sum (μ : YoungDiagram) {l n : ℕ}
    (hl : μ.rowLen l = 0) (hn : 0 < n) (f : ℕ → ℚ) :
    (∑ i ∈ range l, betaCornerWeight μ.rowLen l i * f i) * betaDim l n μ.rowLen =
      (n : ℚ) * ∑ i ∈ betaCorners μ l,
        betaDim l (n-1) (Function.update μ.rowLen i (μ.rowLen i - 1)) * f i := by
  rw [betaCorners_sum μ hl f, sum_mul, mul_sum]
  apply sum_congr rfl
  intro i hi
  obtain ⟨hil,hc⟩ := betaCorners_mem.mp hi
  rw [mul_right_comm, betaDim_decrement (fun a b => μ.rowLen_anti a b) hn hil
    (Nat.zero_lt_of_lt hc), mul_assoc]

theorem betaDim_rec (μ : YoungDiagram) {l n : ℕ}
    (hl : μ.rowLen l = 0) (hn : 0 < n)
    (hsum : ∑ i ∈ range l, betaCornerWeight μ.rowLen l i = (n : ℚ)) :
    betaDim l n μ.rowLen =
      ∑ i ∈ betaCorners μ l,
        betaDim l (n-1) (Function.update μ.rowLen i (μ.rowLen i - 1)) := by
  have he := betaDim_sum μ hl hn (fun _ => 1)
  simp only [mul_one, hsum] at he
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') he

end YoungBand

end


/- Module BetaCount -/
section
open Finset YoungDiagram

namespace YoungBand

theorem betaPadding_col (μ : YoungDiagram) : μ.rowLen (μ.colLen 0) = 0 := by
  by_contra h
  have hm : (μ.colLen 0, 0) ∈ μ := mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h)
  exact lt_irrefl _ (mem_iff_lt_colLen.mp hm)

theorem betaPadding_card (μ : YoungDiagram) : μ.rowLen μ.cells.card = 0 := by
  have h : μ.colLen 0 ≤ μ.cells.card := by
    rw [μ.colLen_eq_card]
    exact card_le_card (filter_subset _ _)
  exact Nat.eq_zero_of_le_zero ((μ.rowLen_anti _ _ h).trans (betaPadding_col μ).le)

/-- Exactly the unrestricted finite chain count in the triangular transform. -/
noncomputable def betaCount (μ : YoungDiagram) (k : ℕ) : ℚ :=
  (publishedDeletions μ k).ncard

def betaDeletion_unique (μ : YoungDiagram) : Unique (publishedDeletions μ 0) where
  default := ⟨fun _ => μ, rfl, fun i => Fin.elim0 i⟩
  uniq p := by
    apply Subtype.ext
    funext i
    rw [Fin.eq_zero i]
    exact p.2.1

theorem betaDeletion_finite (μ : YoungDiagram) (k : ℕ) : Finite (publishedDeletions μ k) := by
  induction k generalizing μ with
  | zero =>
    let _ := betaDeletion_unique μ
    infer_instance
  | succ k ih =>
    let _ (i : ↥(betaCorners μ (μ.colLen 0))) :
        Finite (publishedDeletions (betaDown μ i.1) k) := ih _
    exact Finite.of_equiv _ (betaDeletionEquiv μ (betaPadding_col μ) k).symm

theorem betaCount_zero (μ : YoungDiagram) : betaCount μ 0 = 1 := by
  let _ := betaDeletion_unique μ
  change (Nat.card (publishedDeletions μ 0) : ℚ) = 1
  rw [Nat.card_unique, Nat.cast_one]

theorem betaCount_step (μ : YoungDiagram) {l : ℕ} (hl : μ.rowLen l = 0) (k : ℕ) :
    betaCount μ (k+1) = ∑ i ∈ betaCorners μ l, betaCount (betaDown μ i) k := by
  let _ (i : ↥(betaCorners μ l)) : Finite (publishedDeletions (betaDown μ i.1) k) :=
    betaDeletion_finite _ _
  change (Nat.card (publishedDeletions μ (k+1)) : ℚ) = _
  rw [Nat.card_congr (betaDeletionEquiv μ hl k), Nat.card_sigma, Nat.cast_sum]
  exact sum_coe_sort (betaCorners μ l) (fun i => betaCount (betaDown μ i) k)

theorem betaDim_step (μ : YoungDiagram) {l : ℕ} (hl : μ.rowLen l = 0)
    (hn : 0 < μ.cells.card) :
    betaDim l μ.cells.card μ.rowLen = ∑ i ∈ betaCorners μ l,
      betaDim l (μ.cells.card-1) (Function.update μ.rowLen i (μ.rowLen i - 1)) := by
  apply betaDim_rec μ hl hn
  have h := betaCorners_sum μ hl (fun _ => 1)
  simp only [mul_one] at h
  exact h.trans (beta_diagram_moments μ l hl).1

theorem betaCount_eq_dim (μ : YoungDiagram) {l : ℕ} (hl : μ.rowLen l = 0) :
    betaCount μ μ.cells.card = betaDim l μ.cells.card μ.rowLen := by
  suffices H : ∀ n (ν : YoungDiagram), ν.cells.card = n → ν.rowLen l = 0 →
      betaCount ν n = betaDim l n ν.rowLen from H _ μ rfl hl
  intro n
  induction n with
  | zero =>
    intro ν hν _
    have hrow : ν.rowLen = fun _ => 0 := by
      funext i
      rw [ν.rowLen_eq_card]
      simp [YoungDiagram.row, card_eq_zero.mp hν]
    rw [betaCount_zero, hrow, betaDim_zero]
  | succ n ih =>
    intro ν hν hv
    have hd := betaDim_step ν hv (by omega)
    rw [hν, Nat.succ_sub_one] at hd
    rw [betaCount_step ν hv n, hd]
    apply sum_congr rfl
    intro i hi
    obtain ⟨hil,hc⟩ := betaCorners_mem.mp hi
    have hp := betaPred_size ν i hc
    have hu : betaDown ν i = betaPred ν i hc := betaDown_eq hc
    rw [hu, ih _ (by omega) (betaPred_padding ν hv hil hc), betaPred_rowLen]

theorem betaCount_full_pos (μ : YoungDiagram) : 0 < betaCount μ μ.cells.card := by
  rw [betaCount_eq_dim μ (betaPadding_col μ)]
  exact betaDim_pos _ _ (fun a b => μ.rowLen_anti a b)

/-- The true one-step probability is the interpolation residue divided by size. -/
theorem betaCount_ratio (μ : YoungDiagram) {l : ℕ} (hl : μ.rowLen l = 0)
    {i : ℕ} (hi : i ∈ betaCorners μ l) :
    betaCount (betaDown μ i) (betaDown μ i).cells.card / betaCount μ μ.cells.card =
      betaCornerWeight μ.rowLen l i / μ.cells.card := by
  obtain ⟨hil,hc⟩ := betaCorners_mem.mp hi
  have hp := betaPred_size μ i hc
  have hn : 0 < μ.cells.card := by omega
  have hu : betaDown μ i = betaPred μ i hc := betaDown_eq hc
  have he : (betaPred μ i hc).cells.card = μ.cells.card - 1 := by omega
  have hr : Antitone μ.rowLen := fun a b => μ.rowLen_anti a b
  rw [hu, betaCount_eq_dim μ hl, betaCount_eq_dim _ (betaPred_padding μ hl hil hc), he,
    betaPred_rowLen, div_eq_div_iff (betaDim_pos _ _ hr).ne' (Nat.cast_ne_zero.mpr hn.ne'),
    mul_comm, betaDim_decrement hr hn hil (Nat.zero_lt_of_lt hc)]

end YoungBand

end


/- Module BetaEigen -/
section
open Finset YoungDiagram
namespace YoungBand

/-- The weighted finite-difference operator evaluated at one diagram. -/
def BetaEigenAt (m : ℕ) (P : YoungDiagram → ℚ) (μ : YoungDiagram) : Prop :=
  (∑ i ∈ betaCorners μ μ.cells.card,
    betaCornerWeight μ.rowLen μ.cells.card i * (P μ - P (betaDown μ i))) =
    (m : ℚ) * P μ

/-- The row-residue eigenidentity turns into an unweighted path recurrence
when multiplied by the number of complete paths. -/
theorem betaEigen_step (m : ℕ) (P : YoungDiagram → ℚ) (μ : YoungDiagram)
    (hn : 0 < μ.cells.card) (he : BetaEigenAt m P μ) :
    ((μ.cells.card : ℚ) - m) * (betaCount μ μ.cells.card * P μ) =
    (μ.cells.card : ℚ) * ∑ i ∈ betaCorners μ μ.cells.card,
      betaCount (betaDown μ i) (betaDown μ i).cells.card * P (betaDown μ i) := by
  have hw := (beta_diagram_moments μ μ.cells.card (betaPadding_card μ)).1
  unfold BetaEigenAt at he
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw] at he
  have h : ((μ.cells.card : ℚ) - m) * P μ =
      ∑ i ∈ betaCorners μ μ.cells.card,
        betaCornerWeight μ.rowLen μ.cells.card i * P (betaDown μ i) := by
    rw [sub_mul]
    linarith only [he]
  rw [mul_left_comm, h, mul_sum, mul_sum]
  apply sum_congr rfl
  intro i hi
  have hr := (div_eq_div_iff (betaCount_full_pos μ).ne'
    (Nat.cast_ne_zero.mpr hn.ne')).mp (betaCount_ratio μ (betaPadding_card μ) hi)
  rw [← mul_assoc, mul_comm (betaCount μ μ.cells.card), ← hr]
  ring

/-- For m ≤ n the terminal table and single-step eigenidentity certify
a scalar polynomial as (n)_m times the normalized (n−m)-step count. -/
theorem betaEigen_count (m : ℕ) (P : YoungDiagram → ℚ)
    (base : ∀ μ : YoungDiagram, μ.cells.card = m →
      betaCount μ μ.cells.card * P μ = (m.factorial : ℚ))
    (eig : ∀ μ : YoungDiagram, m < μ.cells.card → BetaEigenAt m P μ)
    (μ : YoungDiagram) (hm : m ≤ μ.cells.card) :
    betaCount μ μ.cells.card * P μ =
      (μ.cells.card.descFactorial m : ℚ) * betaCount μ (μ.cells.card - m) := by
  suffices H : ∀ (k : ℕ) (ν : YoungDiagram), ν.cells.card = k + m →
      betaCount ν ν.cells.card * P ν =
        (ν.cells.card.descFactorial m : ℚ) * betaCount ν k from
    H (μ.cells.card - m) μ (by omega)
  intro k
  induction k with
  | zero =>
    intro ν hν
    have h : ν.cells.card = m := by omega
    rw [base ν h, betaCount_zero, mul_one, h, Nat.descFactorial_self]
  | succ k ih =>
    intro ν hν
    have hh : m < ν.cells.card := by omega
    have hq : (m : ℚ) < ν.cells.card := Nat.cast_lt.mpr hh
    have hd : ((ν.cells.card : ℚ) - m) * (ν.cells.card.descFactorial m : ℚ) =
        (ν.cells.card : ℚ) * ((k + m).descFactorial m : ℚ) := by
      rw [← Nat.cast_sub hh.le, ← Nat.cast_mul, ← Nat.cast_mul,
        show ν.cells.card = k + m + 1 by omega, Nat.succ_descFactorial]
    apply mul_left_cancel₀ (sub_ne_zero.mpr hq.ne')
    rw [betaEigen_step m P ν (by omega) (eig ν hh), betaCount_step ν (betaPadding_card ν) k,
      ← mul_assoc, hd, mul_assoc, mul_sum _ _ ((k+m).descFactorial m : ℚ)]
    congr 1
    apply sum_congr rfl
    intro i hi
    have hs := betaDown_size hi
    have hc : (betaDown ν i).cells.card = k + m := by omega
    rw [ih _ hc,hc]

theorem betaEigen_formula (m : ℕ) (P : YoungDiagram → ℚ)
    (base : ∀ μ : YoungDiagram, μ.cells.card = m →
      betaCount μ μ.cells.card * P μ = (m.factorial : ℚ))
    (eig : ∀ μ : YoungDiagram, m < μ.cells.card → BetaEigenAt m P μ)
    (μ : YoungDiagram) (hm : m ≤ μ.cells.card) :
    P μ = (μ.cells.card.descFactorial m : ℚ) * betaCount μ (μ.cells.card - m) /
      betaCount μ μ.cells.card := by
  rw [eq_div_iff (betaCount_full_pos μ).ne', mul_comm]
  exact betaEigen_count m P base eig μ hm


/-- If the operator identity was proved on every diagram, it already
forces the polynomial to vanish at every rank below its eigenvalue. -/
theorem betaEigen_small (m : ℕ) (P : YoungDiagram → ℚ)
    (eig : ∀ μ : YoungDiagram, BetaEigenAt m P μ)
    (μ : YoungDiagram) (hm : μ.cells.card < m) : P μ = 0 := by
  suffices H : ∀ (n : ℕ) (ν : YoungDiagram), ν.cells.card = n → n < m → P ν = 0 from
    H μ.cells.card μ rfl hm
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ν hn hlt
    have he := eig ν
    have hw := (beta_diagram_moments ν ν.cells.card (betaPadding_card ν)).1
    have hz : (∑ i ∈ betaCorners ν ν.cells.card,
        betaCornerWeight ν.rowLen ν.cells.card i * P (betaDown ν i)) = 0 := by
      apply sum_eq_zero
      intro i hi
      have hc := betaDown_size hi
      rw [ih (betaDown ν i).cells.card (by omega) _ rfl (by omega), mul_zero]
    unfold BetaEigenAt at he
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw, hz, sub_zero] at he
    have hq : (ν.cells.card : ℚ) < m := Nat.cast_lt.mpr (by omega)
    exact (mul_eq_zero.mp ((sub_mul _ _ _).trans (sub_eq_zero.mpr he))).resolve_left
      (sub_ne_zero.mpr hq.ne)

theorem betaEigen_formula_all (m : ℕ) (P : YoungDiagram → ℚ)
    (base : ∀ μ : YoungDiagram, μ.cells.card = m →
      betaCount μ μ.cells.card * P μ = (m.factorial : ℚ))
    (eig : ∀ μ : YoungDiagram, BetaEigenAt m P μ)
    (μ : YoungDiagram) :
    P μ = (μ.cells.card.descFactorial m : ℚ) * betaCount μ (μ.cells.card - m) /
      betaCount μ μ.cells.card := by
  rcases le_or_gt m μ.cells.card with h | h
  · exact betaEigen_formula m P base (fun ν _ => eig ν) μ h
  · rw [betaEigen_small m P eig μ h, Nat.descFactorial_of_lt h, Nat.cast_zero,
      zero_mul, zero_div]

theorem deletion_profile_eigen (m : ℕ) (P : YoungDiagram → ℚ)
    (base : ∀ μ : YoungDiagram, μ.cells.card = m →
      betaCount μ μ.cells.card * P μ = (m.factorial : ℚ))
    (eig : ∀ μ : YoungDiagram, BetaEigenAt m P μ)
    {μ ν : YoungDiagram} (hn : μ.cells.card = ν.cells.card)
    (hs : ∀ k : ℕ, (publishedDeletions μ k).ncard = (publishedDeletions ν k).ncard) :
    P μ = P ν := by
  rw [betaEigen_formula_all m P base eig μ, betaEigen_formula_all m P base eig ν,hn]
  simp only [betaCount,hs]

end YoungBand

end


/- Module TerminalRows -/
section
open scoped BigOperators
open Finset YoungDiagram
namespace YoungBand

/-- Rows of a partition of a prescribed size with a cap on the first row.
The fuel is structural: at least the target size suffices. -/
def boundedRows : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, n => if n = 0 then [[]] else []
  | _+1, _, 0 => [[]]
  | f+1, cap, n+1 => (List.range (min cap (n+1))).flatMap fun k =>
      (boundedRows f (k+1) (n-k)).map (List.cons (k+1))

theorem boundedRows_nodup (f cap n : ℕ) : (boundedRows f cap n).Nodup := by
  induction f generalizing cap n with
  | zero => simp [boundedRows]; split <;> simp
  | succ f ih =>
    cases n with
    | zero => simp [boundedRows]
    | succ n =>
      rw [boundedRows,List.nodup_flatMap]
      constructor
      · intro k _
        exact List.Nodup.map (fun _ _ h => (List.cons.inj h).2) (ih _ _)
      · apply List.nodup_range.pairwise_of_forall_ne
        intro a _ b _ hab
        apply List.disjoint_iff_ne.mpr
        intro l hl r hr h
        obtain ⟨l',_,rfl⟩ := List.mem_map.mp hl
        obtain ⟨r',_,rfl⟩ := List.mem_map.mp hr
        exact hab (Nat.succ.inj (List.cons.inj h).1)

theorem boundedRows_zero {r : List ℕ} {cap : ℕ} :
    r ∈ ([[]] : List (List ℕ)) ↔
      r.SortedGE ∧ (∀ a ∈ r, 0 < a ∧ a ≤ cap) ∧ r.sum = 0 := by
  cases r with
  | nil => simp [List.sortedGE_iff_pairwise]
  | cons x xs =>
    simp only [List.mem_singleton, List.cons_ne_nil, false_iff, List.sum_cons]
    rintro ⟨_,hp,hs⟩
    have := (hp x (by simp)).1
    omega

theorem mem_boundedRows (f cap n : ℕ) (r : List ℕ) (hf : n ≤ f) :
    r ∈ boundedRows f cap n ↔
      r.SortedGE ∧ (∀ a ∈ r, 0 < a ∧ a ≤ cap) ∧ r.sum = n := by
  induction f generalizing cap n r with
  | zero =>
    have h : n = 0 := by omega
    rw [h,boundedRows,if_pos rfl]
    exact boundedRows_zero
  | succ f ih =>
    cases n with
    | zero =>
      rw [boundedRows]
      exact boundedRows_zero
    | succ n =>
      rw [boundedRows,List.mem_flatMap]
      constructor
      · rintro ⟨k,hk,hr⟩
        rw [List.mem_range,lt_min_iff] at hk
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
        obtain ⟨hord,hpos,hsize⟩ := (ih (k+1) (n-k) s (by omega)).mp hs
        refine ⟨?_,?_,?_⟩
        · rw [List.sortedGE_iff_pairwise,List.pairwise_cons]
          exact ⟨fun a ha => (hpos a ha).2,List.sortedGE_iff_pairwise.mp hord⟩
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact ⟨by omega,by omega⟩
          · have := hpos a ha
            omega
        · rw [List.sum_cons]
          omega
      · rintro ⟨hord,hpos,hsize⟩
        cases r with
        | nil => simp at hsize
        | cons a s =>
          have h1 := hpos a (by simp)
          cases a with
          | zero => omega
          | succ k =>
            rw [List.sortedGE_iff_pairwise,List.pairwise_cons] at hord
            rw [List.sum_cons] at hsize
            refine ⟨k,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨s,?_,rfl⟩⟩
            apply (ih (k+1) (n-k) s (by omega)).mpr
            exact ⟨List.sortedGE_iff_pairwise.mpr hord.2,
              fun b hb => ⟨(hpos b (List.mem_cons_of_mem _ hb)).1, hord.1 b hb⟩, by omega⟩

def terminalRows (n : ℕ) := boundedRows n n n

theorem terminalRows_nodup (n : ℕ) : (terminalRows n).Nodup := boundedRows_nodup _ _ _

theorem mem_terminalRows (n : ℕ) (r : List ℕ) :
    r ∈ terminalRows n ↔ r.SortedGE ∧ (∀ a ∈ r, 0 < a) ∧ r.sum = n := by
  rw [terminalRows,mem_boundedRows _ _ _ _ le_rfl]
  constructor
  · rintro ⟨h,p,e⟩
    exact ⟨h,fun a ha => (p a ha).1,e⟩
  · rintro ⟨h,p,e⟩
    exact ⟨h,fun a ha => ⟨p a ha,(List.le_sum_of_mem ha).trans e.le⟩,e⟩

theorem terminal_row_area (μ : YoungDiagram) : μ.rowLens.sum = μ.cells.card := by
  rw [YoungDiagram.rowLens, ← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  have h := congrArg Finset.card (betaCells_map μ (μ.colLen 0) (betaPadding_col μ))
  simpa only [card_map,betaCells,card_sigma,card_range] using h

theorem terminal_row_mem (μ : YoungDiagram) : μ.rowLens ∈ terminalRows μ.cells.card :=
  (mem_terminalRows _ _).mpr ⟨μ.rowLens_sorted,μ.pos_of_mem_rowLens,terminal_row_area μ⟩

theorem terminal_rows_exact (n : ℕ) (r : List ℕ) :
    r ∈ terminalRows n ↔ ∃ μ : YoungDiagram, μ.cells.card = n ∧ μ.rowLens = r := by
  constructor
  · intro h
    obtain ⟨ho,hp,hs⟩ := (mem_terminalRows n r).mp h
    let μ := YoungDiagram.ofRowLens r ho
    have he : μ.rowLens = r := YoungDiagram.rowLens_ofRowLens_eq_self hp
    exact ⟨μ,by rw [← terminal_row_area,he,hs],he⟩
  · rintro ⟨μ,rfl,rfl⟩
    exact terminal_row_mem μ

/-- A Boolean certificate, hence reducible via `decide +kernel` without native code. -/
theorem terminal_check (n : ℕ) (p : List ℕ → Bool) (h : (terminalRows n).all p = true)
    (μ : YoungDiagram) (hn : μ.cells.card = n) : p μ.rowLens = true :=
  List.all_eq_true.mp h _ ((terminal_rows_exact _ _).mpr ⟨μ,hn,rfl⟩)

theorem terminal_rows_through_ten :
    ((List.range 11).map fun n => (terminalRows n).length) =
      [1,1,2,3,5,7,11,15,22,30,42] := by decide +kernel


/-- Operational padded lengths, requiring no YoungDiagram instances. -/
def rowEntry (r : List ℕ) (i : ℕ) := r[i]?.getD 0

theorem rowEntry_actual (μ : YoungDiagram) : rowEntry μ.rowLens = μ.rowLen := by
  funext i
  unfold rowEntry
  by_cases h : i < μ.rowLens.length
  · rw [List.getElem?_eq_getElem h,YoungDiagram.get_rowLens]
    rfl
  · rw [List.getElem?_eq_none (by omega)]
    change 0 = μ.rowLen i
    rw [YoungDiagram.length_rowLens] at h
    have hh := μ.rowLen_anti _ _ (le_of_not_gt h)
    rw [betaPadding_col] at hh
    omega

/-- All content moments as executable integer sums. -/
def rowPower (r : List ℕ) (k : ℕ) : ℤ :=
  ∑ i ∈ range r.length, ∑ j ∈ range (rowEntry r i), ((j:ℤ) - (i:ℤ)) ^ k

theorem rowPower_actual (μ : YoungDiagram) (k : ℕ) :
    (rowPower μ.rowLens k : ℚ) = ∑ c ∈ μ.cells, (boxContent c)^k := by
  rw [← betaCells_sum μ _ (betaPadding_col μ) (fun t => t^k)]
  simp only [rowPower,rowEntry_actual,YoungDiagram.length_rowLens,betaCells,sum_sigma,
    Int.cast_sum,Int.cast_pow,Int.cast_sub,Int.cast_natCast,betaContent]

def rowNumerator (r : List ℕ) : ℕ :=
  r.sum.factorial * ∏ j ∈ range r.length, ∏ i ∈ range j,
    (rowEntry r i + j - (rowEntry r j + i))

def rowDenominator (r : List ℕ) : ℕ :=
  ∏ i ∈ range r.length, (rowEntry r i + (r.length - 1 - i)).factorial

def rowFull (r : List ℕ) : ℕ := rowNumerator r / rowDenominator r

theorem rowDenominator_pos (r : List ℕ) : 0 < rowDenominator r :=
  prod_pos (fun _ _ => Nat.factorial_pos _)

theorem rowNumerator_actual (μ : YoungDiagram) :
    (rowNumerator μ.rowLens : ℚ) = (μ.cells.card.factorial : ℚ) *
      betaV (range (μ.colLen 0)) (betaRow μ.rowLen) := by
  rw [rowNumerator,terminal_row_area,YoungDiagram.length_rowLens,rowEntry_actual,
    Nat.cast_mul,Nat.cast_prod,betaV_range]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [Nat.cast_prod]
  apply prod_congr rfl
  intro i hi
  have hij := mem_range.mp hi
  have h := μ.rowLen_anti i j hij.le
  rw [Nat.cast_sub (show μ.rowLen j+i ≤ μ.rowLen i+j by omega)]
  unfold betaRow
  push_cast
  ring

theorem rowDenominator_actual (μ : YoungDiagram) :
    (rowDenominator μ.rowLens : ℚ) = betaFac (μ.colLen 0) μ.rowLen := by
  rw [rowDenominator,rowEntry_actual,YoungDiagram.length_rowLens,Nat.cast_prod,betaFac]

theorem rowFull_actual (μ : YoungDiagram) :
    rowFull μ.rowLens = (publishedDeletions μ μ.cells.card).ncard := by
  have h := betaCount_eq_dim μ (betaPadding_col μ)
  rw [betaCount,betaDim,← rowNumerator_actual,← rowDenominator_actual] at h
  have hd : (rowDenominator μ.rowLens : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (rowDenominator_pos _).ne'
  have e : (publishedDeletions μ μ.cells.card).ncard * rowDenominator μ.rowLens =
      rowNumerator μ.rowLens := by
    apply (Nat.cast_inj (R := ℚ)).mp
    rw [Nat.cast_mul]
    exact (eq_div_iff hd).mp h
  rw [rowFull,← e,Nat.mul_div_cancel _ (rowDenominator_pos _)]

theorem rowFull_actual_rat (μ : YoungDiagram) :
    (rowFull μ.rowLens : ℚ) = betaCount μ μ.cells.card := by
  rw [rowFull_actual,betaCount]

/-- A single kernel-reduced Boolean terminal predicate can now mix the full
path count with any integer content moments, without rational arithmetic. -/
theorem terminal_mixed_check (n : ℕ) (p : ℕ → (ℕ → ℤ) → Bool)
    (h : (terminalRows n).all (fun r => p (rowFull r) (rowPower r)) = true)
    (μ : YoungDiagram) (hn : μ.cells.card = n) :
    p (publishedDeletions μ μ.cells.card).ncard (rowPower μ.rowLens) = true := by
  rw [← rowFull_actual]
  exact terminal_check n (fun r => p (rowFull r) (rowPower r)) h μ hn

end YoungBand

end


/- Module TerminalOffsets -/
section
open scoped BigOperators
namespace YoungBand

def Htop7Int (J C2 C3 C4 C6 : ℤ) : ℤ :=
    -11*C2^2 + 2*C2*J^2 - 484*C2 - 32*C3*J + 79*C4 + 2*C6 + 98*J^2 + 4020

def Htop7Bool (f : ℕ) (p : ℕ → ℤ) : Bool :=
  (f:ℤ) * Htop7Int (p 1) (p 2) (p 3) (p 4) (p 6) == 10080

theorem Htop7_checked :
    (terminalRows 7).all (fun r => Htop7Bool (rowFull r) (rowPower r)) = true := by
  decide +kernel


def Htop8Int (J C2 C3 C4 C6 : ℤ) : ℤ :=
    109*C2^2 + 2*C2*C4 - 20*C2*J^2 - 736*C2 + 4*C3^2 + 184*C3*J - 68*C4 - 40*C6 + J^4 - 600*J^2 + 1920

def Htop8Bool (f : ℕ) (p : ℕ → ℤ) : Bool :=
  (f:ℤ) * Htop8Int (p 1) (p 2) (p 3) (p 4) (p 6) == 80640

theorem Htop8_checked :
    (terminalRows 8).all (fun r => Htop8Bool (rowFull r) (rowPower r)) = true := by
  decide +kernel


def Htop9Int (J C2 C3 C4 C5 C6 C8 : ℤ) : ℤ :=
    10*C2^3 - 1359*C2^2 - 252*C2*C4 + 744*C2*J^2 + 29736*C2 - 36*C3^2 - 4632*C3*J + 6*C4*J^2 - 4146*C4 - 144*C5*J + 1412*C6 + 6*C8 - 9*J^4 + 17712*J^2 - 57936

def Htop9Bool (f : ℕ) (p : ℕ → ℤ) : Bool :=
  (f:ℤ) * Htop9Int (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 8) == 2177280

theorem Htop9_checked :
    (terminalRows 9).all (fun r => Htop9Bool (rowFull r) (rowPower r)) = true := by
  decide +kernel


def Htop10Int (J C2 C3 C4 C5 C6 C8 : ℤ) : ℤ :=
    -53*C2^3 + 12*C2^2*J^2 + 8661*C2^2 - 240*C2*C3*J + 2199*C2*C4 + 6*C2*C6 - 6684*C2*J^2 - 787752*C2 + 1416*C3^2 + 5472*C3*J + 18*C4^2 - 126*C4*J^2 + 99327*C4 + 2880*C5*J - 12790*C6 - 210*C8 + 138*J^4 - 18774*J^2 + 6776412

def Htop10Bool (f : ℕ) (p : ℕ → ℤ) : Bool :=
  (f:ℤ) * Htop10Int (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 8) == 21772800

theorem Htop10_checked :
    (terminalRows 10).all (fun r => Htop10Bool (rowFull r) (rowPower r)) = true := by
  decide +kernel


theorem Htop7_scale (p : ℕ → ℤ) :
    (Htop7Int (p 1) (p 2) (p 3) (p 4) (p 6) : ℚ) =
      2 * Htop7 7 (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) (p 8) (p 9) := by
  unfold Htop7Int Htop7
  push_cast
  ring

theorem Htop7_terminal (μ : YoungDiagram) (hn : μ.cells.card = 7) :
    betaCount μ μ.cells.card * Htop7 μ.cells.card
      (∑ c ∈ μ.cells, boxContent c)
      (∑ c ∈ μ.cells, (boxContent c)^2)
      (∑ c ∈ μ.cells, (boxContent c)^3)
      (∑ c ∈ μ.cells, (boxContent c)^4)
      (∑ c ∈ μ.cells, (boxContent c)^5)
      (∑ c ∈ μ.cells, (boxContent c)^6)
      (∑ c ∈ μ.cells, (boxContent c)^7)
      (∑ c ∈ μ.cells, (boxContent c)^8)
      (∑ c ∈ μ.cells, (boxContent c)^9) =
      (Nat.factorial 7 : ℚ) := by
  have h := terminal_mixed_check 7 Htop7Bool Htop7_checked μ hn
  unfold Htop7Bool at h
  have e := congrArg (fun z : ℤ => (z : ℚ)) (beq_iff_eq.mp h)
  rw [Int.cast_mul,Int.cast_natCast,Htop7_scale,mul_left_comm] at e
  simp only [rowPower_actual,pow_one,Int.cast_ofNat] at e
  rw [show (μ.cells.card:ℚ) = 7 by exact_mod_cast hn]
  apply mul_left_cancel₀ (show (2:ℚ) ≠ 0 by norm_num)
  exact e.trans (by norm_num [Nat.factorial])


theorem Htop8_scale (p : ℕ → ℤ) :
    (Htop8Int (p 1) (p 2) (p 3) (p 4) (p 6) : ℚ) =
      2 * Htop8 8 (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) (p 8) (p 9) := by
  unfold Htop8Int Htop8
  push_cast
  ring

theorem Htop8_terminal (μ : YoungDiagram) (hn : μ.cells.card = 8) :
    betaCount μ μ.cells.card * Htop8 μ.cells.card
      (∑ c ∈ μ.cells, boxContent c)
      (∑ c ∈ μ.cells, (boxContent c)^2)
      (∑ c ∈ μ.cells, (boxContent c)^3)
      (∑ c ∈ μ.cells, (boxContent c)^4)
      (∑ c ∈ μ.cells, (boxContent c)^5)
      (∑ c ∈ μ.cells, (boxContent c)^6)
      (∑ c ∈ μ.cells, (boxContent c)^7)
      (∑ c ∈ μ.cells, (boxContent c)^8)
      (∑ c ∈ μ.cells, (boxContent c)^9) =
      (Nat.factorial 8 : ℚ) := by
  have h := terminal_mixed_check 8 Htop8Bool Htop8_checked μ hn
  unfold Htop8Bool at h
  have e := congrArg (fun z : ℤ => (z : ℚ)) (beq_iff_eq.mp h)
  rw [Int.cast_mul,Int.cast_natCast,Htop8_scale,mul_left_comm] at e
  simp only [rowPower_actual,pow_one,Int.cast_ofNat] at e
  rw [show (μ.cells.card:ℚ) = 8 by exact_mod_cast hn]
  apply mul_left_cancel₀ (show (2:ℚ) ≠ 0 by norm_num)
  exact e.trans (by norm_num [Nat.factorial])


theorem Htop9_scale (p : ℕ → ℤ) :
    (Htop9Int (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 8) : ℚ) =
      6 * Htop9 9 (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) (p 8) (p 9) := by
  unfold Htop9Int Htop9
  push_cast
  ring

theorem Htop9_terminal (μ : YoungDiagram) (hn : μ.cells.card = 9) :
    betaCount μ μ.cells.card * Htop9 μ.cells.card
      (∑ c ∈ μ.cells, boxContent c)
      (∑ c ∈ μ.cells, (boxContent c)^2)
      (∑ c ∈ μ.cells, (boxContent c)^3)
      (∑ c ∈ μ.cells, (boxContent c)^4)
      (∑ c ∈ μ.cells, (boxContent c)^5)
      (∑ c ∈ μ.cells, (boxContent c)^6)
      (∑ c ∈ μ.cells, (boxContent c)^7)
      (∑ c ∈ μ.cells, (boxContent c)^8)
      (∑ c ∈ μ.cells, (boxContent c)^9) =
      (Nat.factorial 9 : ℚ) := by
  have h := terminal_mixed_check 9 Htop9Bool Htop9_checked μ hn
  unfold Htop9Bool at h
  have e := congrArg (fun z : ℤ => (z : ℚ)) (beq_iff_eq.mp h)
  rw [Int.cast_mul,Int.cast_natCast,Htop9_scale,mul_left_comm] at e
  simp only [rowPower_actual,pow_one,Int.cast_ofNat] at e
  rw [show (μ.cells.card:ℚ) = 9 by exact_mod_cast hn]
  apply mul_left_cancel₀ (show (6:ℚ) ≠ 0 by norm_num)
  exact e.trans (by norm_num [Nat.factorial])


theorem Htop10_scale (p : ℕ → ℤ) :
    (Htop10Int (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 8) : ℚ) =
      6 * Htop10 10 (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) (p 8) (p 9) := by
  unfold Htop10Int Htop10
  push_cast
  ring

theorem Htop10_terminal (μ : YoungDiagram) (hn : μ.cells.card = 10) :
    betaCount μ μ.cells.card * Htop10 μ.cells.card
      (∑ c ∈ μ.cells, boxContent c)
      (∑ c ∈ μ.cells, (boxContent c)^2)
      (∑ c ∈ μ.cells, (boxContent c)^3)
      (∑ c ∈ μ.cells, (boxContent c)^4)
      (∑ c ∈ μ.cells, (boxContent c)^5)
      (∑ c ∈ μ.cells, (boxContent c)^6)
      (∑ c ∈ μ.cells, (boxContent c)^7)
      (∑ c ∈ μ.cells, (boxContent c)^8)
      (∑ c ∈ μ.cells, (boxContent c)^9) =
      (Nat.factorial 10 : ℚ) := by
  have h := terminal_mixed_check 10 Htop10Bool Htop10_checked μ hn
  unfold Htop10Bool at h
  have e := congrArg (fun z : ℤ => (z : ℚ)) (beq_iff_eq.mp h)
  rw [Int.cast_mul,Int.cast_natCast,Htop10_scale,mul_left_comm] at e
  simp only [rowPower_actual,pow_one,Int.cast_ofNat] at e
  rw [show (μ.cells.card:ℚ) = 10 by exact_mod_cast hn]
  apply mul_left_cancel₀ (show (6:ℚ) ≠ 0 by norm_num)
  exact e.trans (by norm_num [Nat.factorial])

end YoungBand

end


/- Module HarmonicPath -/
section
namespace YoungBand

open scoped BigOperators

/-- An unweighted deletion process. `count x k` counts paths of length k from x;
the index set may contain different edges to the same child. -/
structure DeletionProcess (α ι : Type*) where
  size : α → ℕ
  edges : α → Finset ι
  down : α → ι → α
  count : α → ℕ → ℚ
  J : α → ℚ
  C : α → ℚ
  y : α → ι → ℚ
  zero : ∀ x, count x 0 = 1
  step : ∀ x k, k < size x →
    count x (k+1) = ∑ i ∈ edges x, count (down x i) k
  drop : ∀ x i, i ∈ edges x → size (down x i) + 1 = size x
  dropJ : ∀ x i, i ∈ edges x → J (down x i) = J x - y x i
  dropC : ∀ x i, i ∈ edges x → C (down x i) = C x - y x i ^ 2

namespace DeletionProcess
variable {α ι : Type*} (D : DeletionProcess α ι)

def full (x : α) := D.count x (D.size x)

def p (x : α) (i : ι) := D.full (D.down x i) / D.full x

/-- Inputs supplied by the single-step content calculation. -/
structure Moments : Prop where
  p0 : ∀ x, 0 < D.size x → ∑ i ∈ D.edges x, D.p x i = 1
  p1 : ∀ x, 0 < D.size x → avg (D.edges x) (D.p x) (D.y x) =
    2 * D.J x / D.size x
  p2 : ∀ x, 0 < D.size x → avg (D.edges x) (D.p x) (fun i => D.y x i ^ 2) =
    (3 * D.C x - pick2 (D.size x)) / D.size x

theorem full_ne (M : D.Moments) (x : α) (hx : 0 < D.size x) : D.full x ≠ 0 := by
  intro h
  have t := M.p0 x hx
  simp [p,h] at t

/-- A harmonic statistic with terminal value c/f gives c times the desired
number of paths after multiplication by the total path count f. -/
theorem lift (M : D.Moments) (r : ℕ) (c : ℚ) (Q : α → ℚ)
    (base : ∀ x, D.size x = r → D.full x * Q x = c)
    (harm : ∀ x, r < D.size x →
      avg (D.edges x) (D.p x) (fun i => Q (D.down x i)) = Q x)
    (x : α) (hx : r ≤ D.size x) :
    D.full x * Q x = c * D.count x (D.size x - r) := by
  suffices eq : ∀ (k : ℕ) (a : α), D.size a = k + r →
      D.full a * Q a = c * D.count a k by
    exact eq (D.size x - r) x (by omega)
  intro k
  induction k with
  | zero =>
    intro a ha
    rw [D.zero, mul_one]
    exact base a (by omega)
  | succ k ih =>
    intro a ha
    have hn := D.full_ne M a (by omega)
    rw [D.step a k (by omega), Finset.mul_sum, ← harm a (by omega)]
    unfold avg
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have h := D.drop a i hi
    rw [← ih (D.down a i) (by omega)]
    unfold p
    field_simp

def t3 (x : α) := K (D.size x) (D.C x) / fall3 (D.size x)
def t4 (x : α) := H (D.size x) (D.J x) (D.C x) / fall4 (D.size x)
def G3 (x : α) : ℚ := 4 + 6 * D.t3 x
def G4 (x : α) : ℚ := 10 + 24 * D.t3 x + 24 * D.t4 x

theorem down_size (x : α) (i : ι) (hi : i ∈ D.edges x) :
    (D.size (D.down x i) : ℚ) = (D.size x : ℚ) - 1 := by
  apply eq_sub_iff_add_eq.mpr
  exact_mod_cast D.drop x i hi

theorem avg_div {β : Type*} (S : Finset β) (q f : β → ℚ) (c : ℚ) :
    avg S q (fun i => f i / c) = avg S q f / c := by
  simp only [avg,div_eq_mul_inv,← mul_assoc,Finset.sum_mul]

theorem t3_harmonic (M : D.Moments) (x : α) (hx : 3 < D.size x) :
    avg (D.edges x) (D.p x) (fun i => D.t3 (D.down x i)) = D.t3 x := by
  have hn : (3 : ℚ) < D.size x := by exact_mod_cast hx
  have hz : 0 < D.size x := by omega
  let n : ℚ := D.size x
  calc
    _ = avg (D.edges x) (D.p x) (fun i =>
        K (n-1) (D.C x - D.y x i ^ 2) / fall3 (n-1)) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [t3,D.down_size x i hi,D.dropC x i hi,n]
    _ = D.t3 x := by
      rw [avg_div _ _ (fun i => K (n-1) (D.C x - D.y x i ^ 2))]
      dsimp [t3,n]
      exact constant_ratio3 _ _ _ (by linarith) (by linarith) (by linarith)
        (by linarith) (erase_K _ _ _ _ _ (by linarith) (M.p0 x hz) (M.p2 x hz))

theorem t4_harmonic (M : D.Moments) (x : α) (hx : 4 < D.size x) :
    avg (D.edges x) (D.p x) (fun i => D.t4 (D.down x i)) = D.t4 x := by
  have hn : (4 : ℚ) < D.size x := by exact_mod_cast hx
  have hz : 0 < D.size x := by omega
  let n : ℚ := D.size x
  calc
    _ = avg (D.edges x) (D.p x) (fun i =>
        H (n-1) (D.J x - D.y x i) (D.C x - D.y x i ^ 2) / fall4 (n-1)) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [t4,D.down_size x i hi,D.dropJ x i hi,D.dropC x i hi,n]
    _ = D.t4 x := by
      rw [avg_div _ _ (fun i => H (n-1) (D.J x - D.y x i) (D.C x - D.y x i ^ 2))]
      dsimp [t4,n]
      exact constant_ratio4 _ _ _ (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith)
        (erase_H _ _ _ _ _ _ (by linarith) (M.p0 x hz) (M.p1 x hz) (M.p2 x hz))

theorem affine {β : Type*} (S : Finset β) (q f g : β → ℚ) (c : ℚ) :
    avg S q (fun i => f i + c * g i) = avg S q f + c * avg S q g := by
  unfold avg
  simp only [mul_add,mul_left_comm _ c,Finset.sum_add_distrib,Finset.mul_sum]

theorem avg_const (M : D.Moments) (x : α) (hx : 0 < D.size x) (c : ℚ) :
    avg (D.edges x) (D.p x) (fun _ => c) = c := by
  unfold avg
  rw [← Finset.sum_mul,M.p0 x hx,one_mul]

theorem G3_harmonic (M : D.Moments) (x : α) (hx : 3 < D.size x) :
    avg (D.edges x) (D.p x) (fun i => D.G3 (D.down x i)) = D.G3 x := by
  unfold G3
  rw [affine _ _ (fun _ => 4) (fun i => D.t3 (D.down x i)),
    D.avg_const M x (by omega), D.t3_harmonic M x hx]

theorem G4_harmonic (M : D.Moments) (x : α) (hx : 4 < D.size x) :
    avg (D.edges x) (D.p x) (fun i => D.G4 (D.down x i)) = D.G4 x := by
  unfold G4
  rw [affine _ _ (fun i => 10 + 24 * D.t3 (D.down x i)) (fun i => D.t4 (D.down x i)),
    affine _ _ (fun _ => 10) (fun i => D.t3 (D.down x i)), D.avg_const M x (by omega),
    D.t3_harmonic M x (by omega), D.t4_harmonic M x hx]

/-- Low-rank input table: column transposition is already quotiented out. -/
structure Small : Prop where
  three : ∀ x, D.size x = 3 →
    (D.full x = 1 ∧ D.C x = 5) ∨ (D.full x = 2 ∧ D.C x = 2)
  four : ∀ x, D.size x = 4 →
    (D.full x = 1 ∧ D.C x = 14 ∧ D.J x ^ 2 = 36) ∨
    (D.full x = 3 ∧ D.C x = 6 ∧ D.J x ^ 2 = 4) ∨
    (D.full x = 2 ∧ D.C x = 2 ∧ D.J x ^ 2 = 0)

theorem three_base (B : D.Small) (x : α) (hx : D.size x = 3) :
    D.full x * D.G3 x = 6 := by
  rcases B.three x hx with ⟨hf,hC⟩ | ⟨hf,hC⟩ <;>
    norm_num [G3,t3,K,pick2,fall3,hx,hf,hC]

theorem four_base (B : D.Small) (x : α) (hx : D.size x = 4) :
    D.full x * D.G4 x = 24 := by
  rcases B.four x hx with ⟨hf,hC,hJ⟩ | ⟨hf,hC,hJ⟩ | ⟨hf,hC,hJ⟩ <;>
    norm_num [G4,t3,t4,H,K,pick2,fall3,fall4,hx,hf,hC,hJ]

theorem three (M : D.Moments) (B : D.Small) (x : α) (hx : 3 ≤ D.size x) :
    D.full x * D.G3 x = 6 * D.count x (D.size x - 3) :=
  D.lift M 3 6 D.G3 (D.three_base B) (D.G3_harmonic M) x hx

theorem four (M : D.Moments) (B : D.Small) (x : α) (hx : 4 ≤ D.size x) :
    D.full x * D.G4 x = 24 * D.count x (D.size x - 4) :=
  D.lift M 4 24 D.G4 (D.four_base B) (D.G4_harmonic M) x hx

theorem same_full {x x' : α} (hs : D.size x = D.size x')
    (he : ∀ k, D.count x k = D.count x' k) : D.full x = D.full x' := by
  rw [full,full,hs,he]

theorem same_t3 (M : D.Moments) (B : D.Small) {x x' : α} (hx : 3 ≤ D.size x)
    (hs : D.size x = D.size x') (he : ∀ k, D.count x k = D.count x' k) :
    D.t3 x = D.t3 x' := by
  have h := D.three M B x hx
  rw [D.same_full hs he,hs,he,← D.three M B x' (by omega)] at h
  have eq := mul_left_cancel₀ (D.full_ne M x' (by omega)) h
  unfold G3 at eq
  linarith

theorem same_C (M : D.Moments) (B : D.Small) {x x' : α} (hx : 3 ≤ D.size x)
    (hs : D.size x = D.size x') (he : ∀ k, D.count x k = D.count x' k) :
    D.C x = D.C x' := by
  have hn : (3:ℚ) ≤ D.size x' := by exact_mod_cast (show 3 ≤ D.size x' by omega)
  have h := D.same_t3 M B hx hs he
  unfold t3 at h
  rw [hs] at h
  have hz : fall3 (D.size x') ≠ 0 := by
    unfold fall3
    exact mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith)
  have heq := (div_left_inj' hz).mp h
  unfold K at heq
  linarith

theorem same_JSq (M : D.Moments) (B : D.Small) {x x' : α} (hx : 4 ≤ D.size x)
    (hs : D.size x = D.size x') (he : ∀ k, D.count x k = D.count x' k) :
    D.J x ^ 2 = D.J x' ^ 2 := by
  have hn : (4:ℚ) ≤ D.size x' := by exact_mod_cast (show 4 ≤ D.size x' by omega)
  have h := D.four M B x hx
  rw [D.same_full hs he,hs,he,← D.four M B x' (by omega)] at h
  have eq := mul_left_cancel₀ (D.full_ne M x' (by omega)) h
  unfold G4 at eq
  rw [D.same_t3 M B (by omega) hs he] at eq
  have hd : D.t4 x = D.t4 x' := by linarith
  unfold t4 at hd
  rw [hs,D.same_C M B (by omega) hs he] at hd
  have hz : fall4 (D.size x') ≠ 0 := by
    unfold fall4 fall3
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by linarith) (by linarith))
      (by linarith)) (by linarith)
  have hh := (div_left_inj' hz).mp hd
  unfold H at hh
  linarith


end DeletionProcess
end YoungBand

end


/- Module DiagramHarmonic -/
section
open scoped BigOperators
open Finset

namespace YoungBand

theorem rowLen_card_zero (μ : YoungDiagram) : μ.rowLen μ.cells.card = 0 := by
  by_contra h
  have hm : (μ.cells.card,0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h)
  have hm' := YoungDiagram.mem_iff_lt_colLen.mp hm
  rw [YoungDiagram.colLen_eq_card] at hm'
  have hCard := Finset.card_le_card (Finset.filter_subset (s := μ.cells) (fun c => c.2 = 0))
  exact (Nat.not_lt_of_ge hCard) hm'

theorem mem_betaCorners_card_iff (μ : YoungDiagram) (i : ℕ) :
    i ∈ betaCorners μ μ.cells.card ↔ μ.rowLen (i+1) < μ.rowLen i := by
  rw [betaCorners_mem]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  by_contra! he
  have hr := μ.rowLen_anti _ _ he
  rw [rowLen_card_zero] at hr
  omega

abbrev Padded (l : ℕ) := {μ : YoungDiagram // μ.rowLen l = 0}

def harmonicDown (l : ℕ) (x : Padded l) (i : ℕ) : Padded l :=
  if h : i ∈ betaCorners x.1 l then
    ⟨betaPred x.1 i (betaCorners_mem.mp h).2,
      betaPred_padding x.1 x.2 (betaCorners_mem.mp h).1 (betaCorners_mem.mp h).2⟩
  else x

@[simp] theorem harmonicDown_val (l : ℕ) (x : Padded l) (i : ℕ)
    (h : i ∈ betaCorners x.1 l) :
    (harmonicDown l x i).1 = betaPred x.1 i (betaCorners_mem.mp h).2 := by
  simp [harmonicDown,h]

noncomputable def paddedProcess (l : ℕ) (cnt : YoungDiagram → ℕ → ℚ)
    (hz : ∀ μ : YoungDiagram, cnt μ 0 = 1)
    (hs : ∀ (x : Padded l) k, k < x.1.cells.card →
         cnt x.1 (k+1) = ∑ i ∈ betaCorners x.1 l, cnt (harmonicDown l x i).1 k) :
    DeletionProcess (Padded l) ℕ where
  size x := x.1.cells.card
  edges x := betaCorners x.1 l
  down := harmonicDown l
  count x := cnt x.1
  J x := ∑ c ∈ x.1.cells, boxContent c
  C x := ∑ c ∈ x.1.cells, (boxContent c)^2
  y x := betaRow x.1.rowLen
  zero x := hz x.1
  step := hs
  drop x i h := by
    rw [harmonicDown_val l x i h]
    exact betaPred_size x.1 i (betaCorners_mem.mp h).2
  dropJ x i h := by
    rw [harmonicDown_val l x i h]
    exact betaPred_content_sum x.1 i (betaCorners_mem.mp h).2 id
  dropC x i h := by
    rw [harmonicDown_val l x i h]
    exact betaPred_content_sum x.1 i (betaCorners_mem.mp h).2 (fun c => c^2)

theorem paddedProcess_moments (l : ℕ) (cnt : YoungDiagram → ℕ → ℚ) (hz hs)
    (hprob : ∀ (x : Padded l) (i : ℕ), i ∈ betaCorners x.1 l →
       cnt (harmonicDown l x i).1 (harmonicDown l x i).1.cells.card /
         cnt x.1 x.1.cells.card = betaProb x.1 l i) :
    (paddedProcess l cnt hz hs).Moments := by
  let D := paddedProcess l cnt hz hs
  have hp (x : Padded l) (f : ℕ → ℚ) :
      avg (D.edges x) (D.p x) f = avg (betaCorners x.1 l) (betaProb x.1 l) f := by
    unfold avg
    apply sum_congr rfl
    intro i hi
    exact congrArg (fun y : ℚ => y*f i) (hprob x i hi)
  have hp0 (x : Padded l) :
      (∑ i ∈ D.edges x, D.p x i) = ∑ i ∈ betaCorners x.1 l,betaProb x.1 l i := by
    simpa only [avg,mul_one] using hp x (fun _ => 1)
  refine ⟨?_,?_,?_⟩
  · intro x hx
    change (∑ i ∈ D.edges x,D.p x i)=1
    rw [hp0]
    exact (betaProb_moments x.1 l x.2 (Nat.ne_zero_of_lt hx)).1
  · intro x hx
    change avg (D.edges x) (D.p x) (D.y x)=_
    rw [hp]
    exact (betaProb_moments x.1 l x.2 (Nat.ne_zero_of_lt hx)).2.1
  · intro x hx
    change avg (D.edges x) (D.p x) (fun i => D.y x i ^ 2)=_
    rw [hp]
    exact (betaProb_moments x.1 l x.2 (Nat.ne_zero_of_lt hx)).2.2

end YoungBand

end


/- Module RankChartTransfer -/
section
open scoped BigOperators
namespace YoungBand

def rankMomentAt (k : ℕ) (μ : YoungDiagram) : ℚ :=
  match k with
  | 0 => rankMoment0 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9)
  | 1 => rankMoment1 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9)
  | 2 => rankMoment2 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9)
  | 3 => rankMoment3 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9)
  | 4 => rankMoment4 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9)
  | 5 => rankMoment5 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9)
  | 6 => rankMoment6 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9)
  | 7 => rankMoment7 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9)
  | 8 => rankMoment8 (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9)
  | _ => 0

def momentsVerified (μ : YoungDiagram) : Prop :=
  ∀ k : ℕ, k ≤ 8 →
    (∑ i ∈ betaCorners μ μ.cells.card, betaCornerWeight μ.rowLen μ.cells.card i *
      (betaRow μ.rowLen i)^k) = rankMomentAt k μ

theorem rankChart7_eigen_actual (μ : YoungDiagram) (hm : momentsVerified μ) :
    BetaEigenAt 7 rankChart7 μ :=
  rankChart7_eigen μ μ.cells.card (hm 0 (by decide)) (hm 1 (by decide)) (hm 2 (by decide)) (hm 3 (by decide)) (hm 4 (by decide)) (hm 6 (by decide))

theorem rankChart7_terminal (μ : YoungDiagram) (hn : μ.cells.card = 7) :
    betaCount μ μ.cells.card * rankChart7 μ = (7:ℕ).factorial := by
  rw [rankChart7,boxPow_zero]
  simpa only [boxPow,pow_one] using Htop7_terminal μ hn

theorem rankChart8_eigen_actual (μ : YoungDiagram) (hm : momentsVerified μ) :
    BetaEigenAt 8 rankChart8 μ :=
  rankChart8_eigen μ μ.cells.card (hm 0 (by decide)) (hm 1 (by decide)) (hm 2 (by decide)) (hm 3 (by decide)) (hm 4 (by decide)) (hm 6 (by decide))

theorem rankChart8_terminal (μ : YoungDiagram) (hn : μ.cells.card = 8) :
    betaCount μ μ.cells.card * rankChart8 μ = (8:ℕ).factorial := by
  rw [rankChart8,boxPow_zero]
  simpa only [boxPow,pow_one] using Htop8_terminal μ hn

theorem rankChart9_eigen_actual (μ : YoungDiagram) (hm : momentsVerified μ) :
    BetaEigenAt 9 rankChart9 μ :=
  rankChart9_eigen μ μ.cells.card (hm 0 (by decide)) (hm 1 (by decide)) (hm 2 (by decide)) (hm 3 (by decide)) (hm 4 (by decide)) (hm 5 (by decide)) (hm 6 (by decide)) (hm 8 (by decide))

theorem rankChart9_terminal (μ : YoungDiagram) (hn : μ.cells.card = 9) :
    betaCount μ μ.cells.card * rankChart9 μ = (9:ℕ).factorial := by
  rw [rankChart9,boxPow_zero]
  simpa only [boxPow,pow_one] using Htop9_terminal μ hn

theorem rankChart10_eigen_actual (μ : YoungDiagram) (hm : momentsVerified μ) :
    BetaEigenAt 10 rankChart10 μ :=
  rankChart10_eigen μ μ.cells.card (hm 0 (by decide)) (hm 1 (by decide)) (hm 2 (by decide)) (hm 3 (by decide)) (hm 4 (by decide)) (hm 5 (by decide)) (hm 6 (by decide)) (hm 8 (by decide))

theorem rankChart10_terminal (μ : YoungDiagram) (hn : μ.cells.card = 10) :
    betaCount μ μ.cells.card * rankChart10 μ = (10:ℕ).factorial := by
  rw [rankChart10,boxPow_zero]
  simpa only [boxPow,pow_one] using Htop10_terminal μ hn

end YoungBand

end


/- Module RationalJet11 -/
section
open scoped Polynomial BigOperators
open Polynomial Finset
namespace YoungBand

/-! Let D count powers starting at zero. The jets retain terms through degree D+2. -/

noncomputable def truncCell (D : ℕ) (u : ℚ) : ℚ[X] :=
  1 - ∑ j ∈ range (D+1), C (((j:ℚ)+1)*u^j) * X^(j+2)

noncomputable def truncNode (D : ℕ) (u r : ℚ) : ℚ[X] :=
  ∑ j ∈ range (D+1), C (r*u^j) * X^(j+2)

theorem truncCell_residual (D : ℕ) (u : ℚ) :
    (jetLin u)^2 - X^2 - truncCell D u * (jetLin u)^2 =
      X^(D+3) * (C (-((D:ℚ)+2)*u^(D+1)) + C (((D:ℚ)+1)*u^(D+2))*X) := by
  induction D with
  | zero =>
    norm_num [jetLin,truncCell,Finset.sum_range_succ,map_mul,map_pow,map_ofNat]
    ring
  | succ D ih =>
    have hs : truncCell (D+1) u = truncCell D u -
        C ((((D+1:ℕ):ℚ)+1)*u^(D+1)) * X^(D+1+2) := by
      rw [truncCell,Finset.sum_range_succ,truncCell]
      ring
    calc
      _ = ((jetLin u)^2 - X^2 - truncCell D u * (jetLin u)^2) +
          C ((((D+1:ℕ):ℚ)+1)*u^(D+1)) * X^(D+1+2) * (jetLin u)^2 := by
        rw [hs]
        ring
      _ = _ := by
        rw [ih]
        simp only [jetLin,Nat.cast_succ,
          map_mul,map_pow,map_neg,map_add,map_one,map_ofNat,pow_add]
        ring

theorem truncNode_residual (D : ℕ) (u r : ℚ) :
    C r * X^2 - truncNode D u r * jetLin u =
      X^(D+3) * C (r*u^(D+1)) := by
  induction D with
  | zero =>
    norm_num [truncNode,jetLin,Finset.sum_range_succ,map_mul]
    ring
  | succ D ih =>
    have hs : truncNode (D+1) u r = truncNode D u r +
        C (r*u^(D+1)) * X^(D+1+2) := by
      rw [truncNode,Finset.sum_range_succ,truncNode]
    calc
      _ = (C r * X^2 - truncNode D u r * jetLin u) -
          C (r*u^(D+1)) * X^(D+1+2) * jetLin u := by
        rw [hs]
        ring
      _ = _ := by
        rw [ih]
        simp only [jetLin,map_mul,map_pow,pow_add]
        ring

theorem truncNode_coeff (D k : ℕ) (hk : k ≤ D) (u r : ℚ) :
    (truncNode D u r).coeff (k+2) = r*u^k := by
  rw [truncNode,finsetSum_coeff,Finset.sum_eq_single k]
  · rw [coeff_C_mul_X_pow,if_pos rfl]
  · intro j _ hj
    rw [coeff_C_mul_X_pow,if_neg (show k+2 ≠ j+2 by omega)]
  · intro h
    exact (h (mem_range.mpr (Nat.lt_succ_of_le hk))).elim

theorem truncCell_const (D : ℕ) (u : ℚ) (p : ℚ[X]) :
    (truncCell D u * p).coeff 0 = p.coeff 0 ∧
    (truncCell D u * p).coeff 1 = p.coeff 1 := by
  rw [mul_coeff_zero,mul_coeff_one]
  simp only [truncCell,coeff_sub,finsetSum_coeff,coeff_C_mul_X_pow,coeff_one]
  simp

theorem truncCell_coeff (D k : ℕ) (hk : k ≤ D) (u : ℚ) (p : ℚ[X]) :
    (truncCell D u * p).coeff (k+2) = p.coeff (k+2) -
      ∑ j ∈ range (k+1), ((j:ℚ)+1)*u^j*p.coeff (k-j) := by
  rw [truncCell,sub_mul,one_mul,Finset.sum_mul,coeff_sub,finsetSum_coeff]
  congr 1
  have hs : range (k+1) ⊆ range (D+1) := range_mono (Nat.succ_le_succ hk)
  symm
  calc
    _ = ∑ j ∈ range (k+1), (C (((j:ℚ)+1)*u^j) * X^(j+2) * p).coeff (k+2) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hle : j+2 ≤ k+2 := by have := mem_range.mp hj; omega
      rw [mul_assoc (C _) _ p,coeff_C_mul,coeff_X_pow_mul',if_pos hle,Nat.add_sub_add_right]
    _ = _ := by
      apply Finset.sum_subset hs
      intro j _ hj
      have hlt : ¬ j+2 ≤ k+2 := by simp only [mem_range] at hj; omega
      rw [mul_assoc (C _) _ p,coeff_C_mul,coeff_X_pow_mul',if_neg hlt,mul_zero]

theorem jet_sub_mul_gen (D : ℕ) {a b c d : ℚ[X]} (h : X^D ∣ a-b) (k : X^D ∣ c-d) :
    X^D ∣ a*c-b*d := by
  rw [show a*c-b*d=(a-b)*c+b*(c-d) by ring]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right k _)

theorem jet_sub_prod_gen {α : Type*} (D : ℕ) (s : Finset α) (a b : α → ℚ[X])
    (h : ∀ i ∈ s, X^D ∣ a i - b i) : X^D ∣ (∏ i ∈ s,a i) - ∏ i ∈ s,b i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simpa only [prod_insert hi] using
      jet_sub_mul_gen D (h i (mem_insert_self i s)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem clear_jet_const_gen (D : ℕ) {p q : ℚ[X]} (hq : q.coeff 0 = 1)
    (h : X^D ∣ p*q) : X^D ∣ p := by
  have h' : X ∣ q-1 := by
    rw [X_dvd_iff,coeff_sub,hq]
    simp
  obtain ⟨r,hr⟩ := h'
  have hc : IsCoprime (X:ℚ[X]) q := ⟨-r,1,by linear_combination hr⟩
  exact (hc.pow_left (m := D)).dvd_of_dvd_mul_right h

/-- No degree restriction: each local moment is a single truncated cell coefficient. -/
theorem rational_jet_moment_gen {α β : Type*} (s : Finset α) (t : Finset β)
    [DecidableEq α] (y r : α → ℚ) (u : β → ℚ)
    (h :
       let P := ∏ i ∈ s,jetLin (y i)
       let Q := ∏ i ∈ t,(jetLin (u i))^2
       let N := ∑ i ∈ s,C (r i)*X^2 * ∏ j ∈ s.erase i,jetLin (y j)
       let M := ∏ i ∈ t,((jetLin (u i))^2-X^2)
       N*Q = (Q-M)*P) (D k : ℕ) (hk : k ≤ D) :
    (∑ i ∈ s,r i*(y i)^k) = -(∏ i ∈ t, truncCell D (u i)).coeff (k+2) := by
  let P := ∏ i ∈ s,jetLin (y i)
  let Q := ∏ i ∈ t,(jetLin (u i))^2
  let N := ∑ i ∈ s,C (r i)*X^2 * ∏ j ∈ s.erase i,jetLin (y j)
  let M := ∏ i ∈ t,((jetLin (u i))^2-X^2)
  let T := ∑ i ∈ s,truncNode D (y i) (r i)
  let U := ∏ i ∈ t,truncCell D (u i)
  change N*Q = (Q-M)*P at h
  have hn : X^(D+3) ∣ N-T*P := by
    dsimp only [N,T]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i hi
    rw [show truncNode D (y i) (r i) * P =
      truncNode D (y i) (r i) * jetLin (y i) * (∏ j ∈ s.erase i, jetLin (y j)) from by
        rw [mul_assoc, s.mul_prod_erase (fun j => jetLin (y j)) hi]]
    rw [← sub_mul,truncNode_residual]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hm : X^(D+3) ∣ M-U*Q := by
    dsimp only [M,U,Q]
    rw [← Finset.prod_mul_distrib]
    apply jet_sub_prod_gen
    intro i _
    rw [truncCell_residual]
    exact dvd_mul_right _ _
  have hk' : X^(D+3) ∣ (T-(1-U))*(P*Q) := by
    have ha := dvd_mul_of_dvd_left hn Q
    have hb := dvd_mul_of_dvd_left hm P
    convert dvd_sub (dvd_neg.mpr hb) ha using 1
    linear_combination h
  have h0 : (P*Q).coeff 0 = 1 := by
    simp [P,Q,jetLin,coeff_zero_eq_eval_zero,eval_prod]
  have hd := X_pow_dvd_iff.mp (clear_jet_const_gen _ h0 hk') (k+2) (by omega)
  change (∑ i ∈ s,r i*(y i)^k) = -U.coeff (k+2)
  dsimp only [T] at hd
  rw [coeff_sub,coeff_sub,coeff_one,if_neg (by omega),zero_sub,finsetSum_coeff] at hd
  simp only [truncNode_coeff D k hk] at hd
  exact sub_eq_zero.mp hd

end YoungBand

end


/- Module CellJet11 -/
section
open scoped Polynomial BigOperators
open Polynomial Finset
namespace YoungBand

/-- The polynomial from the fixed list of ten verified moments, indexed from zero.
Only the cases k ≤ 9 are used. -/
def betaMoment (k : ℕ) (c : ℕ → ℚ) : ℚ :=
  match k with
  | 0 => rankMoment0 (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9)
  | 1 => rankMoment1 (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9)
  | 2 => rankMoment2 (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9)
  | 3 => rankMoment3 (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9)
  | 4 => rankMoment4 (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9)
  | 5 => rankMoment5 (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9)
  | 6 => rankMoment6 (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9)
  | 7 => rankMoment7 (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9)
  | 8 => rankMoment8 (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9)
  | 9 => rankMoment9 (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9)
  | _ => 0

/-- Cell-product coefficients: complementing the product changes the sign. -/
def betaJetValue (c : ℕ → ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => 0
  | k+2 => -betaMoment k c

def BetaJetShift (k : ℕ) : Prop :=
  ∀ (c : ℕ → ℚ) (u : ℚ),
    betaJetValue (fun j => c j + u^j) (k+2) =
      betaJetValue c (k+2) -
        ∑ j ∈ range (k+1), ((j:ℚ)+1) * u^j * betaJetValue c (k-j)

set_option maxHeartbeats 2000000 in
theorem betaJetShift0 : BetaJetShift 0 := by
  intro c u
  norm_num [Finset.sum_range_succ, betaJetValue, betaMoment,
    rankMoment0]
  ring

set_option maxHeartbeats 2000000 in
theorem betaJetShift1 : BetaJetShift 1 := by
  intro c u
  norm_num [Finset.sum_range_succ, betaJetValue, betaMoment,
    rankMoment1]
  ring

set_option maxHeartbeats 2000000 in
theorem betaJetShift2 : BetaJetShift 2 := by
  intro c u
  norm_num [Finset.sum_range_succ, betaJetValue, betaMoment,
    rankMoment0, rankMoment2]
  ring

set_option maxHeartbeats 2000000 in
theorem betaJetShift3 : BetaJetShift 3 := by
  intro c u
  norm_num [Finset.sum_range_succ, betaJetValue, betaMoment,
    rankMoment0, rankMoment1, rankMoment3]
  ring

set_option maxHeartbeats 2000000 in
theorem betaJetShift4 : BetaJetShift 4 := by
  intro c u
  norm_num [Finset.sum_range_succ, betaJetValue, betaMoment,
    rankMoment0, rankMoment1, rankMoment2, rankMoment4]
  ring

set_option maxHeartbeats 2000000 in
theorem betaJetShift5 : BetaJetShift 5 := by
  intro c u
  norm_num [Finset.sum_range_succ, betaJetValue, betaMoment,
    rankMoment0, rankMoment1, rankMoment2, rankMoment3, rankMoment5]
  ring

set_option maxHeartbeats 2000000 in
theorem betaJetShift6 : BetaJetShift 6 := by
  intro c u
  norm_num [Finset.sum_range_succ, betaJetValue, betaMoment,
    rankMoment0, rankMoment1, rankMoment2, rankMoment3, rankMoment4, rankMoment6]
  ring

set_option maxHeartbeats 2000000 in
theorem betaJetShift7 : BetaJetShift 7 := by
  intro c u
  norm_num [Finset.sum_range_succ, betaJetValue, betaMoment,
    rankMoment0, rankMoment1, rankMoment2, rankMoment3, rankMoment4, rankMoment5, rankMoment7]
  ring

set_option maxHeartbeats 2000000 in
theorem betaJetShift8 : BetaJetShift 8 := by
  intro c u
  norm_num [Finset.sum_range_succ, betaJetValue, betaMoment,
    rankMoment0, rankMoment1, rankMoment2, rankMoment3, rankMoment4, rankMoment5, rankMoment6, rankMoment8]
  ring

set_option maxHeartbeats 2000000 in
theorem betaJetShift9 : BetaJetShift 9 := by
  intro c u
  norm_num [Finset.sum_range_succ, betaJetValue, betaMoment,
    rankMoment0, rankMoment1, rankMoment2, rankMoment3, rankMoment4, rankMoment5, rankMoment6, rankMoment7, rankMoment9]
  ring

theorem betaJetShift (k : ℕ) (hk : k ≤ 9) : BetaJetShift k := by
  interval_cases k
  · exact betaJetShift0
  · exact betaJetShift1
  · exact betaJetShift2
  · exact betaJetShift3
  · exact betaJetShift4
  · exact betaJetShift5
  · exact betaJetShift6
  · exact betaJetShift7
  · exact betaJetShift8
  · exact betaJetShift9

end YoungBand

end


/- Module BetaAllJets -/
section
open scoped Polynomial BigOperators
open Polynomial Finset
namespace YoungBand

theorem beta_row_moment_coeff (rowLen : ℕ → ℕ) (l : ℕ)
    (hy : Set.InjOn (betaRow rowLen) (range l)) (D k : ℕ) (hk : k ≤ D) :
    (∑ i ∈ range l, betaResidue rowLen l i * (betaRow rowLen i)^k) =
      -(∏ c ∈ betaCells rowLen l, truncCell D (betaContent c)).coeff (k+2) := by
  refine rational_jet_moment_gen _ _ _ _ _ ?_ D k hk
  let z : ℕ → ℚ := fun n => (n:ℚ)+1/2
  have hzn (n : ℕ) (a : ℤ) : z n+(a:ℚ) ≠ 0 := by
    intro e
    have H : (((2*(n:ℤ)+2*a):ℤ):ℚ) = -1 := by
      push_cast
      dsimp [z] at e
      linarith
    have H' : (2*(n:ℤ)+2*a:ℤ) = -1 := by exact_mod_cast H
    omega
  have hzz (n : ℕ) : z n ≠ 0 := by simpa using hzn n 0
  let w : ℕ → ℚ := fun n => (z n)⁻¹
  have hw : Function.Injective w := by
    intro n m h
    have e : z n = z m := inv_injective h
    dsimp [z] at e
    exact_mod_cast add_right_cancel e
  apply rational_jet_identity _ _ _ _ _ (Set.range w) (Set.infinite_range_of_injective hw)
  rintro _ ⟨n,rfl⟩
  let a := z n
  have ha : a ≠ 0 := hzz n
  have lin (b : ℚ) : 1-b*w n=(a-b)/a := by
    change 1-b*a⁻¹=(a-b)/a
    field_simp
  have hn (i : ℕ) : a ≠ betaRow rowLen i := by
    apply sub_ne_zero.mp
    rw [show a-betaRow rowLen i = a+(((i:ℤ)+1-rowLen i:ℤ):ℚ) by unfold betaRow; push_cast; ring]
    exact hzn n _
  have hc (c : Σ _ : ℕ, ℕ) : a ≠ betaContent c := by
    apply sub_ne_zero.mp
    rw [show a-betaContent c=a+(((c.1:ℤ)-c.2:ℤ):ℚ) by unfold betaContent; push_cast; ring]
    exact hzn n _
  refine ⟨fun i _ => by rw [lin]; exact div_ne_zero (sub_ne_zero.mpr (hn i)) ha,
    fun c _ => by rw [lin]; exact div_ne_zero (sub_ne_zero.mpr (hc c)) ha, ?_⟩
  have h1 := betaD_partial_fractions (range l) (betaRow rowLen) hy (fun i _ => hn i)
  have h2 := beta_eval_product a (hzn n) rowLen l
  rw [h2] at h1
  have hSum :
      (∑ i ∈ range l, betaResidue rowLen l i*w n^2/(1-betaRow rowLen i*w n)) =
      w n * ∑ i ∈ range l, betaResidue rowLen l i/(a-betaRow rowLen i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [lin]
    change _ * a⁻¹^2 / _ = a⁻¹ * _
    field_simp [sub_ne_zero.mpr (hn i)]
  have hProd :
      (∏ c ∈ betaCells rowLen l, (1-w n^2/(1-betaContent c*w n)^2)) =
      ∏ i ∈ range l, ∏ k ∈ range (rowLen i), (1-1/(a+(i+1:ℕ)-(k+1:ℕ))^2) := by
    rw [betaCells,prod_sigma]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro k _
    rw [lin]
    change 1-a⁻¹^2/((a-betaContent ⟨i,k⟩)/a)^2=_
    rw [show a+(i+1:ℕ)-(k+1:ℕ)=a-betaContent ⟨i,k⟩ by unfold betaContent; push_cast; ring]
    field_simp [sub_ne_zero.mpr (hc ⟨i,k⟩)]
  rw [hSum,hProd]
  change a * _ = (∑ i ∈ range l,betaResidue rowLen l i/(a-betaRow rowLen i)) at h1
  rw [← h1]
  change a⁻¹ * (a * _) = _
  rw [← mul_assoc, inv_mul_cancel₀ ha,one_mul]

/-- The formula holds at every degree k, with no restriction on the diagram. -/
theorem beta_diagram_moment_coeff (μ : YoungDiagram) (l : ℕ) (hl : μ.rowLen l = 0)
    (D k : ℕ) (hk : k ≤ D) :
    (∑ i ∈ betaCorners μ l, betaCornerWeight μ.rowLen l i * (betaRow μ.rowLen i)^k) =
      -(∏ c ∈ μ.cells, truncCell D (boxContent c)).coeff (k+2) := by
  have hAnti : Antitone μ.rowLen := fun _ _ h => μ.rowLen_anti _ _ h
  have h := beta_row_moment_coeff μ.rowLen l (betaRow_strictAnti hAnti).injective.injOn D k hk
  change (∑ i ∈ range l, betaCornerWeight μ.rowLen l i * (betaRow μ.rowLen i)^k) = _ at h
  rw [betaCorners_sum μ hl] at h
  rw [← betaCells_map μ l hl,prod_map]
  exact h

end YoungBand

end


/- Module BetaLocalMoments -/
section
open scoped Polynomial BigOperators
open Polynomial Finset
namespace YoungBand

theorem betaJet_zero (j : ℕ) (hj : j ≤ 11) :
    (1:ℚ[X]).coeff j = betaJetValue (fun _ => 0) j := by
  interval_cases j <;>
    norm_num [coeff_one,betaJetValue,betaMoment,rankMoment0,rankMoment1,rankMoment2,
      rankMoment3,rankMoment4,rankMoment5,rankMoment6,rankMoment7,rankMoment8,rankMoment9]

theorem cell_product_jet11 {α : Type*} (S : Finset α) (u : α → ℚ) (j : ℕ) (hj : j ≤ 11) :
    (∏ i ∈ S, truncCell 9 (u i)).coeff j =
      betaJetValue (fun k => ∑ i ∈ S,(u i)^k) j := by
  classical
  induction S using Finset.induction_on generalizing j with
  | empty =>
    simp only [prod_empty,sum_empty]
    exact betaJet_zero j hj
  | @insert i S hi ih =>
    rw [prod_insert hi]
    match j with
    | 0 =>
      rw [(truncCell_const _ _ _).1, ih 0 hj]
      rfl
    | 1 =>
      rw [(truncCell_const _ _ _).2, ih 1 hj]
      rfl
    | k + 2 =>
      have hk : k ≤ 9 := by omega
      let c := fun b : ℕ => ∑ a ∈ S,(u a)^b
      have hs : (fun b : ℕ => ∑ a ∈ insert i S,(u a)^b) = (fun b => c b + (u i)^b) := by
        funext b
        rw [sum_insert hi,add_comm]
      rw [truncCell_coeff 9 k hk,ih (k+2) hj,hs,betaJetShift k hk c (u i)]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro b _
      rw [ih (k-b) (by omega)]

/-- Every weighted corner moment through degree nine in the exact RankMomentPolys basis. -/
theorem beta_diagram_moment (μ : YoungDiagram) (l : ℕ) (hl : μ.rowLen l = 0)
    (k : ℕ) (hk : k ≤ 9) :
    (∑ i ∈ betaCorners μ l, betaCornerWeight μ.rowLen l i * (betaRow μ.rowLen i)^k) =
      betaMoment k (fun j => ∑ c ∈ μ.cells,(boxContent c)^j) := by
  rw [beta_diagram_moment_coeff μ l hl 9 k hk,cell_product_jet11 _ _ (k+2) (by omega),
    betaJetValue,neg_neg]

end YoungBand

end


/- Module RankChartComplete -/
section
namespace YoungBand

theorem canonical_momentsVerified (μ : YoungDiagram) : momentsVerified μ := by
  intro k hk
  have h := beta_diagram_moment μ μ.cells.card (rowLen_card_zero μ) k (by omega)
  have he : betaMoment k (fun j => ∑ c ∈ μ.cells, (boxContent c)^j) = rankMomentAt k μ := by
    interval_cases k <;> rfl
  exact h.trans he

theorem rankChart7_by_census {μ ν : YoungDiagram} (hn : μ.cells.card = ν.cells.card)
    (hs : ∀ k : ℕ, (publishedDeletions μ k).ncard = (publishedDeletions ν k).ncard) :
    rankChart7 μ = rankChart7 ν :=
  deletion_profile_eigen 7 rankChart7 rankChart7_terminal
    (fun x => rankChart7_eigen_actual x (canonical_momentsVerified x)) hn hs

theorem rankChart8_by_census {μ ν : YoungDiagram} (hn : μ.cells.card = ν.cells.card)
    (hs : ∀ k : ℕ, (publishedDeletions μ k).ncard = (publishedDeletions ν k).ncard) :
    rankChart8 μ = rankChart8 ν :=
  deletion_profile_eigen 8 rankChart8 rankChart8_terminal
    (fun x => rankChart8_eigen_actual x (canonical_momentsVerified x)) hn hs

theorem rankChart9_by_census {μ ν : YoungDiagram} (hn : μ.cells.card = ν.cells.card)
    (hs : ∀ k : ℕ, (publishedDeletions μ k).ncard = (publishedDeletions ν k).ncard) :
    rankChart9 μ = rankChart9 ν :=
  deletion_profile_eigen 9 rankChart9 rankChart9_terminal
    (fun x => rankChart9_eigen_actual x (canonical_momentsVerified x)) hn hs

theorem rankChart10_by_census {μ ν : YoungDiagram} (hn : μ.cells.card = ν.cells.card)
    (hs : ∀ k : ℕ, (publishedDeletions μ k).ncard = (publishedDeletions ν k).ncard) :
    rankChart10 μ = rankChart10 ν :=
  deletion_profile_eigen 10 rankChart10 rankChart10_terminal
    (fun x => rankChart10_eigen_actual x (canonical_momentsVerified x)) hn hs

end YoungBand

end


/- Module RankTwoOffsetConsequence -/
section
namespace YoungBand

theorem rankTwo_branch_offsets (n J C2 C3 C4 C5 C6 C7 C8 C9 δ ε χ ψ : ℚ)
    (h7 : Htop7 n J C2 (C3+δ) C4 (C5+χ) (C6+ε) C7 (C8+ψ) C9 =
      Htop7 n J C2 C3 C4 C5 C6 C7 C8 C9)
    (h8 : Htop8 n J C2 (C3+δ) C4 (C5+χ) (C6+ε) C7 (C8+ψ) C9 =
      Htop8 n J C2 C3 C4 C5 C6 C7 C8 C9)
    (h9 : Htop9 n J C2 (C3+δ) C4 (C5+χ) (C6+ε) C7 (C8+ψ) C9 =
      Htop9 n J C2 C3 C4 C5 C6 C7 C8 C9)
    (h10 : Htop10 n J C2 (C3+δ) C4 (C5+χ) (C6+ε) C7 (C8+ψ) C9 =
      Htop10 n J C2 C3 C4 C5 C6 C7 C8 C9) :
    ε = 16*J*δ ∧
      (δ = 0 ∨ δ=(4*n+82)*J-2*C3 ∧
        (J ≠ 0 → (-6*C2+3*n^2+265*n+15666)*δ=90*χ)) := by
  have ha := Htop7_diff n J C2 C3 C4 C5 C6 C7 C8 C9 δ ε
  change _ = _ at ha
  have same7 : Htop7 n J C2 (C3+δ) C4 C5 (C6+ε) C7 C8 C9 =
      Htop7 n J C2 C3 C4 C5 C6 C7 C8 C9 := h7
  rw [same7,sub_self] at ha
  have hε : ε = 16*J*δ := by linarith
  refine ⟨hε,?_⟩
  by_cases hδ : δ = 0
  · exact Or.inl hδ
  have hb := Htop8_diff n J C2 C3 C4 C5 C6 C7 C8 C9 δ
  have same8 : Htop8 n J C2 (C3+δ) C4 C5 (C6+16*J*δ) C7 C8 C9 =
      Htop8 n J C2 C3 C4 C5 C6 C7 C8 C9 := by rw [← hε]; exact h8
  rw [same8,sub_self] at hb
  have hlin : 2*C3+δ-(4*n+82)*J=0 :=
    (mul_eq_zero.mp hb.symm).resolve_left (mul_ne_zero (by norm_num) hδ)
  have hδ' : δ=(4*n+82)*J-2*C3 := by linarith
  refine Or.inr ⟨hδ',?_⟩
  intro hJ
  have hh := Htop10_diff n J C2 C3 C4 C5 C6 C7 C8 C9 χ ψ
  dsimp only at hh
  rw [← hδ', ← hε, h9, h10, sub_self, sub_self, mul_zero, sub_zero] at hh
  have h := (mul_eq_zero.mp hh.symm).resolve_left (mul_ne_zero (by norm_num) hJ)
  exact sub_eq_zero.mp h

end YoungBand

end


/- Module CanonicalProcess -/
section
open scoped BigOperators
open Finset

namespace YoungBand

noncomputable def canonicalProcess (cnt : YoungDiagram → ℕ → ℚ)
    (hz : ∀ μ : YoungDiagram, cnt μ 0 = 1)
    (hs : ∀ (x : YoungDiagram) k,
         cnt x (k+1) = ∑ i ∈ betaCorners x x.cells.card, cnt (betaDown x i) k) :
    DeletionProcess YoungDiagram ℕ where
  size x := x.cells.card
  edges x := betaCorners x x.cells.card
  down := betaDown
  count := cnt
  J x := ∑ c ∈ x.cells, boxContent c
  C x := ∑ c ∈ x.cells, (boxContent c)^2
  y x := betaRow x.rowLen
  zero := hz
  step x k _ := hs x k
  drop _ _ h := betaDown_size h
  dropJ x i h := by
    obtain ⟨_,h₁⟩ := betaCorners_mem.mp h
    rw [betaDown_eq h₁]
    exact betaPred_content_sum x i h₁ id
  dropC x i h := by
    obtain ⟨_,h₁⟩ := betaCorners_mem.mp h
    rw [betaDown_eq h₁]
    exact betaPred_content_sum x i h₁ (fun c => c^2)

theorem canonical_prob (cnt : YoungDiagram → ℕ → ℚ)
    (hdim : ∀ (μ : YoungDiagram) (l : ℕ), μ.rowLen l = 0 →
          cnt μ μ.cells.card = betaDim l μ.cells.card μ.rowLen)
    (μ : YoungDiagram) (i : ℕ) (hi : i ∈ betaCorners μ μ.cells.card) :
    cnt (betaDown μ i) (betaDown μ i).cells.card / cnt μ μ.cells.card =
      betaProb μ μ.cells.card i := by
  obtain ⟨hidx,hlegal⟩ := betaCorners_mem.mp hi
  have hn : 0 < μ.cells.card := by omega
  have hpad := rowLen_card_zero μ
  rw [betaDown_eq hlegal]
  have hchild := hdim (betaPred μ i hlegal) μ.cells.card (betaPred_padding μ hpad hidx hlegal)
  rw [hdim μ μ.cells.card hpad,hchild]
  have hz : (betaPred μ i hlegal).cells.card = μ.cells.card-1 := by
    have hh := betaPred_size μ i hlegal
    omega
  rw [hz,betaPred_rowLen]
  have hA : Antitone μ.rowLen := fun _ _ h => μ.rowLen_anti _ _ h
  have he := betaDim_weight hA hn hidx (by omega : 0 < μ.rowLen i)
  unfold betaProb
  rw [he]
  have hnq : (μ.cells.card:ℚ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  have hd := (betaDim_pos μ.cells.card μ.cells.card hA).ne'
  field_simp

theorem canonicalProcess_moments (cnt : YoungDiagram → ℕ → ℚ) (hz hs)
    (hdim : ∀ (μ : YoungDiagram) (l : ℕ), μ.rowLen l = 0 →
          cnt μ μ.cells.card = betaDim l μ.cells.card μ.rowLen) :
    (canonicalProcess cnt hz hs).Moments := by
  let D := canonicalProcess cnt hz hs
  have hp (x : YoungDiagram) (f : ℕ → ℚ) :
      avg (D.edges x) (D.p x) f = avg (betaCorners x x.cells.card) (betaProb x x.cells.card) f := by
    unfold avg
    apply sum_congr rfl
    intro i hi
    exact congrArg (fun z : ℚ => z*f i) (canonical_prob cnt hdim x i hi)
  have hp0 (x : YoungDiagram) :
      (∑ i ∈ D.edges x, D.p x i) =
        ∑ i ∈ betaCorners x x.cells.card,betaProb x x.cells.card i := by
    simpa only [avg,mul_one] using hp x (fun _ => 1)
  refine ⟨?_,?_,?_⟩
  · intro x hx
    change (∑ i ∈ D.edges x,D.p x i)=1
    rw [hp0]
    exact (betaProb_moments x x.cells.card (rowLen_card_zero x) (Nat.ne_zero_of_lt hx)).1
  · intro x hx
    change avg (D.edges x) (D.p x) (D.y x)=_
    rw [hp]
    exact (betaProb_moments x x.cells.card (rowLen_card_zero x) (Nat.ne_zero_of_lt hx)).2.1
  · intro x hx
    change avg (D.edges x) (D.p x) (fun i => D.y x i ^ 2)=_
    rw [hp]
    exact (betaProb_moments x x.cells.card (rowLen_card_zero x) (Nat.ne_zero_of_lt hx)).2.2

end YoungBand

end


/- Module TableauContent -/
section
open scoped BigOperators
namespace YoungBand

noncomputable def tableauProcess : DeletionProcess YoungDiagram ℕ :=
  canonicalProcess betaCount betaCount_zero
    (fun μ k => betaCount_step μ (rowLen_card_zero μ) k)

theorem tableauProcess_moments : tableauProcess.Moments :=
  canonicalProcess_moments betaCount _ _ (fun μ _ hl => betaCount_eq_dim μ hl)

theorem tableau_same_box_content (small : tableauProcess.Small)
    {μ ν : YoungDiagram} (h4 : 4 ≤ μ.cells.card) (hn : μ.cells.card = ν.cells.card)
    (hs : ∀ k : ℕ, (publishedDeletions μ k).ncard = (publishedDeletions ν k).ncard) :
    (∑ c ∈ μ.cells, (boxContent c)^2) = (∑ c ∈ ν.cells, (boxContent c)^2) ∧
    |∑ c ∈ μ.cells, boxContent c| = |∑ c ∈ ν.cells, boxContent c| := by
  have hc (k : ℕ) : tableauProcess.count μ k = tableauProcess.count ν k :=
    congrArg Nat.cast (hs k)
  have h3 : 3 ≤ tableauProcess.size μ := by change 3 ≤ μ.cells.card; omega
  exact ⟨tableauProcess.same_C tableauProcess_moments small h3 hn hc,
    (sq_eq_sq_iff_abs_eq_abs _ _).mp
      (tableauProcess.same_JSq tableauProcess_moments small h4 hn hc)⟩

end YoungBand

end


/- Module SmallTable -/
section
open scoped BigOperators
open Finset YoungDiagram

namespace YoungBand

/-- Padding bound independent of the choice of legal row cut-off. -/
theorem tiny_pad (μ : YoungDiagram) (h : μ.cells.card ≤ 4) : μ.rowLen 4 = 0 := by
  have hcol : μ.colLen 0 ≤ 4 := by
    rw [colLen_eq_card]
    exact (card_filter_le _ _).trans h
  by_contra hn
  have hcell : (4,0) ∈ μ := mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hn)
  exact (not_lt.mpr hcol) (mem_iff_lt_colLen.mp hcell)

theorem tiny_size (μ : YoungDiagram) (h : μ.rowLen 4 = 0) :
    μ.rowLen 0 + μ.rowLen 1 + μ.rowLen 2 + μ.rowLen 3 = μ.cells.card := by
  rw [← betaCells_map μ 4 h, card_map, betaCells, card_sigma]
  simp [sum_range_succ]

def tinySum (g : ℚ → ℚ) (a b c d : ℕ) : ℚ :=
    (∑ j ∈ range a, g ((j : ℚ) - 0)) + (∑ j ∈ range b, g ((j : ℚ) - 1)) +
    (∑ j ∈ range c, g ((j : ℚ) - 2)) + (∑ j ∈ range d, g ((j : ℚ) - 3))

theorem tiny_sum (μ : YoungDiagram) (h : μ.rowLen 4 = 0) (g : ℚ → ℚ) :
    (∑ c ∈ μ.cells, g (boxContent c)) =
    tinySum g (μ.rowLen 0) (μ.rowLen 1) (μ.rowLen 2) (μ.rowLen 3) := by
  rw [← betaCells_sum μ 4 h, betaCells, sum_sigma]
  simp [sum_range_succ, tinySum, betaContent]

/-- Exact recurrence for any diagram with at most four rows. -/
def tinyCount : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ
  | 0, _, _, _, _ => 1
  | k+1, a, b, c, d =>
    (if b < a then tinyCount k (a-1) b c d else 0) +
    (if c < b then tinyCount k a (b-1) c d else 0) +
    (if d < c then tinyCount k a b (c-1) d else 0) +
    (if 0 < d then tinyCount k a b c (d-1) else 0)

variable (D : DeletionProcess YoungDiagram ℕ)
  (hs : ∀ μ, D.size μ = μ.cells.card)
  (he : ∀ μ i, i ∈ D.edges μ ↔ μ.rowLen (i+1) < μ.rowLen i)
  (hd : ∀ μ i hc, D.down μ i = betaPred μ i hc)

include he hd in
theorem tiny_count (k : ℕ) (μ : YoungDiagram) (hl : μ.rowLen 4 = 0) (hk : k ≤ D.size μ) :
    D.count μ k = tinyCount k (μ.rowLen 0) (μ.rowLen 1) (μ.rowLen 2) (μ.rowLen 3) := by
  induction k generalizing μ with
  | zero => rw [D.zero, tinyCount]
  | succ k ih =>
    have ee : D.edges μ = betaCorners μ 4 := by
      ext i
      rw [he, betaCorners_mem]
      refine ⟨fun hc => ⟨?_,hc⟩,fun h => h.2⟩
      by_contra! h
      have ht := μ.rowLen_anti 4 i h
      omega
    have hb (i : ℕ) (hi : i < 4) :
        (if μ.rowLen (i+1) < μ.rowLen i then D.count (D.down μ i) k else 0) =
        (if μ.rowLen (i+1) < μ.rowLen i then
          let t := Function.update μ.rowLen i (μ.rowLen i - 1)
          tinyCount k (t 0) (t 1) (t 2) (t 3) else 0) := by
      split
      · rename_i h
        have hh := D.drop μ i ((he μ i).mpr h)
        rw [hd μ i h] at hh ⊢
        rw [ih _ (betaPred_padding μ hl hi h) (by omega),betaPred_rowLen]
      · rfl
    rw [D.step μ k hk,ee,betaCorners,sum_filter]
    simp only [sum_range_succ, sum_range_zero,zero_add]
    rw [hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]
    simp [tinyCount,hl]

def tinyThree (a b c d : ℕ) : Prop :=
  let f := tinyCount 3 a b c d
  let C := tinySum (fun t => t ^ 2) a b c d
  (f = 1 ∧ C = 5) ∨ (f = 2 ∧ C = 2)

def tinyFour (a b c d : ℕ) : Prop :=
  let f := tinyCount 4 a b c d
  let C := tinySum (fun t => t ^ 2) a b c d
  let J := tinySum id a b c d
  (f = 1 ∧ C = 14 ∧ J ^ 2 = 36) ∨ (f = 3 ∧ C = 6 ∧ J ^ 2 = 4) ∨
  (f = 2 ∧ C = 2 ∧ J ^ 2 = 0)

theorem three_checked (a b c d : ℕ) (ha : b ≤ a) (hb : c ≤ b) (hc : d ≤ c)
    (hn : a + b + c + d = 3) : tinyThree a b c d := by
  have h : (a=3 ∧ b=0 ∧ c=0 ∧ d=0) ∨ (a=2 ∧ b=1 ∧ c=0 ∧ d=0) ∨
      (a=1 ∧ b=1 ∧ c=1 ∧ d=0) := by omega
  rcases h with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;>
    unfold tinyThree <;> decide +kernel

theorem four_checked (a b c d : ℕ) (ha : b ≤ a) (hb : c ≤ b) (hc : d ≤ c)
    (hn : a + b + c + d = 4) : tinyFour a b c d := by
  have h : (a=4 ∧ b=0 ∧ c=0 ∧ d=0) ∨ (a=3 ∧ b=1 ∧ c=0 ∧ d=0) ∨
      (a=2 ∧ b=2 ∧ c=0 ∧ d=0) ∨ (a=2 ∧ b=1 ∧ c=1 ∧ d=0) ∨
      (a=1 ∧ b=1 ∧ c=1 ∧ d=1) := by omega
  rcases h with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;> unfold tinyFour <;> decide +kernel

include hs he hd in
theorem smallTable
    (hj : ∀ μ, D.J μ = ∑ c ∈ μ.cells, boxContent c)
    (hc : ∀ μ, D.C μ = ∑ c ∈ μ.cells, (boxContent c)^2) : D.Small := by
  constructor
  · intro μ hx
    have hl := tiny_pad μ (by rw [← hs,hx]; decide)
    have hsum := tiny_size μ hl
    rw [← hs,hx] at hsum
    unfold DeletionProcess.full
    rw [tiny_count D he hd _ μ hl le_rfl,hx,hc,tiny_sum μ hl (fun t => t^2)]
    exact three_checked _ _ _ _ (μ.rowLen_anti 0 1 (by decide))
      (μ.rowLen_anti 1 2 (by decide)) (μ.rowLen_anti 2 3 (by decide)) hsum
  · intro μ hx
    have hl := tiny_pad μ (by rw [← hs,hx])
    have hsum := tiny_size μ hl
    rw [← hs,hx] at hsum
    unfold DeletionProcess.full
    have eq := tiny_sum μ hl id
    simp only [id_eq] at eq
    rw [tiny_count D he hd _ μ hl le_rfl,hx,hc,hj,tiny_sum μ hl (fun t => t^2),eq]
    exact four_checked _ _ _ _ (μ.rowLen_anti 0 1 (by decide))
      (μ.rowLen_anti 1 2 (by decide)) (μ.rowLen_anti 2 3 (by decide)) hsum

end YoungBand

end


/- Module TableauInvariant -/
section
open scoped BigOperators
namespace YoungBand

theorem tableauProcess_small : tableauProcess.Small :=
  smallTable tableauProcess (fun _ => rfl) mem_betaCorners_card_iff
    (fun _ _ h => betaDown_eq h) (fun _ => rfl) (fun _ => rfl)

/-- Equal deletion profiles of equal-size Young diagrams determine total squared
content and the magnitude of total signed content, without using characters. -/
theorem deletion_profile_content_invariants
    {μ ν : YoungDiagram} (h4 : 4 ≤ μ.cells.card) (hn : μ.cells.card = ν.cells.card)
    (hs : ∀ k : ℕ, (publishedDeletions μ k).ncard = (publishedDeletions ν k).ncard) :
    (∑ c ∈ μ.cells, (boxContent c)^2) = (∑ c ∈ ν.cells, (boxContent c)^2) ∧
    |∑ c ∈ μ.cells, boxContent c| = |∑ c ∈ ν.cells, boxContent c| :=
  tableau_same_box_content tableauProcess_small h4 hn hs

end YoungBand

end


/- Module TinyContent -/
section
open scoped BigOperators
namespace YoungBand

/-- Terminal invariants at ranks strictly below four, including the empty shape. -/
def lowContent (n : ℕ) (f : ℚ) : ℚ × ℚ :=
  if n < 2 then (0,0) else if n = 2 then (1,1)
  else if f = 1 then (5,9) else (2,0)

theorem low_checked (a b c d : ℕ) (ha : b ≤ a) (hb : c ≤ b) (hc : d ≤ c)
    (hn : a+b+c+d < 4) :
    (tinySum (fun t => t ^ 2) a b c d, (tinySum id a b c d)^2) =
    lowContent (a+b+c+d) (tinyCount (a+b+c+d) a b c d) := by
  have h : (a=0 ∧ b=0 ∧ c=0 ∧ d=0) ∨ (a=1 ∧ b=0 ∧ c=0 ∧ d=0) ∨
      (a=2 ∧ b=0 ∧ c=0 ∧ d=0) ∨ (a=1 ∧ b=1 ∧ c=0 ∧ d=0) ∨
      (a=3 ∧ b=0 ∧ c=0 ∧ d=0) ∨ (a=2 ∧ b=1 ∧ c=0 ∧ d=0) ∨
      (a=1 ∧ b=1 ∧ c=1 ∧ d=0) := by omega
  rcases h with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ <;> decide +kernel

variable (D : DeletionProcess YoungDiagram ℕ)
  (hs : ∀ μ, D.size μ = μ.cells.card)
  (he : ∀ μ i, i ∈ D.edges μ ↔ μ.rowLen (i+1) < μ.rowLen i)
  (hd : ∀ μ i hc, D.down μ i = betaPred μ i hc)
  (hj : ∀ μ, D.J μ = ∑ c ∈ μ.cells, boxContent c)
  (hc : ∀ μ, D.C μ = ∑ c ∈ μ.cells, (boxContent c)^2)

include hs he hd hj hc in
theorem tiny_content (μ : YoungDiagram) (hx : D.size μ < 4) :
    (D.C μ, D.J μ ^ 2) = lowContent (D.size μ) (D.full μ) := by
  have hl := tiny_pad μ (by rw [← hs]; omega)
  have hsum := tiny_size μ hl
  rw [← hs] at hsum
  have eq := tiny_sum μ hl id
  simp only [id_eq] at eq
  unfold DeletionProcess.full
  rw [tiny_count D he hd _ μ hl le_rfl,hc,hj,tiny_sum μ hl (fun t => t^2),eq,← hsum]
  exact low_checked _ _ _ _ (μ.rowLen_anti 0 1 (by decide))
    (μ.rowLen_anti 1 2 (by decide)) (μ.rowLen_anti 2 3 (by decide)) (by omega)

include hs he hd hj hc in
theorem all_content (M : D.Moments) {μ ν : YoungDiagram}
    (hsize : D.size μ = D.size ν) (hcounts : ∀ k, D.count μ k = D.count ν k) :
    D.C μ = D.C ν ∧ D.J μ ^ 2 = D.J ν ^ 2 := by
  by_cases hn : 4 ≤ D.size μ
  · have B := smallTable D hs he hd hj hc
    exact ⟨D.same_C M B (by omega) hsize hcounts,D.same_JSq M B hn hsize hcounts⟩
  · have hm := tiny_content D hs he hd hj hc μ (by omega)
    rw [hsize,D.same_full hsize hcounts,← tiny_content D hs he hd hj hc ν (by omega)] at hm
    exact Prod.mk.inj hm

/-- The content invariants also hold for the empty diagram and at sizes 1–3. -/
theorem deletion_profile_content_any_size
    {μ ν : YoungDiagram} (hn : μ.cells.card = ν.cells.card)
    (hs : ∀ k : ℕ, (publishedDeletions μ k).ncard = (publishedDeletions ν k).ncard) :
    (∑ c ∈ μ.cells, (boxContent c)^2) = (∑ c ∈ ν.cells, (boxContent c)^2) ∧
    |∑ c ∈ μ.cells, boxContent c| = |∑ c ∈ ν.cells, boxContent c| := by
  have hc (k : ℕ) : tableauProcess.count μ k = tableauProcess.count ν k :=
    congrArg Nat.cast (hs k)
  obtain ⟨h1,h2⟩ := all_content tableauProcess (fun _ => rfl) mem_betaCorners_card_iff
    (fun _ _ h => betaDown_eq h) (fun _ => rfl) (fun _ => rfl) tableauProcess_moments
      (μ := μ) (ν := ν) hn hc
  exact ⟨h1, (sq_eq_sq_iff_abs_eq_abs _ _).mp h2⟩

end YoungBand

end


/- Module RankBranchActual -/
section
open scoped BigOperators
namespace YoungBand

theorem deletion_profile_early_branch {μ ν : YoungDiagram}
    (hn : μ.cells.card = ν.cells.card)
    (hs : ∀ k : ℕ, (publishedDeletions μ k).ncard = (publishedDeletions ν k).ncard)
    (hJ : boxPow μ 1 = boxPow ν 1)
    (hQ : boxPow μ 4 = boxPow ν 4) :
    let n := boxPow μ 0
    let J := boxPow μ 1
    let C2 := boxPow μ 2
    let C3 := boxPow μ 3
    let δ := boxPow ν 3-boxPow μ 3
    let ε := boxPow ν 6-boxPow μ 6
    let χ := boxPow ν 5-boxPow μ 5
    ε=16*J*δ ∧ (δ=0 ∨ δ=(4*n+82)*J-2*C3 ∧
      (J ≠ 0 → (-6*C2+3*n^2+265*n+15666)*δ=90*χ)) := by
  dsimp only
  have hN : boxPow μ 0 = boxPow ν 0 := by simp [hn]
  have hC : boxPow μ 2 = boxPow ν 2 := (deletion_profile_content_any_size hn hs).1
  let δ := boxPow ν 3-boxPow μ 3
  let ε := boxPow ν 6-boxPow μ 6
  let χ := boxPow ν 5-boxPow μ 5
  let ψ := boxPow ν 8-boxPow μ 8
  have eδ : boxPow μ 3+δ=boxPow ν 3 := by dsimp [δ]; ring
  have eε : boxPow μ 6+ε=boxPow ν 6 := by dsimp [ε]; ring
  have eχ : boxPow μ 5+χ=boxPow ν 5 := by dsimp [χ]; ring
  have eψ : boxPow μ 8+ψ=boxPow ν 8 := by dsimp [ψ]; ring
  apply rankTwo_branch_offsets (boxPow μ 0) (boxPow μ 1) (boxPow μ 2) (boxPow μ 3) (boxPow μ 4) (boxPow μ 5) (boxPow μ 6) (boxPow μ 7) (boxPow μ 8) (boxPow μ 9) δ ε χ ψ
  · rw [eδ,eε,eχ,eψ]
    have h := rankChart7_by_census hn hs
    unfold rankChart7 at h
    rw [← hN,← hJ,← hC,← hQ] at h
    exact h.symm
  · rw [eδ,eε,eχ,eψ]
    have h := rankChart8_by_census hn hs
    unfold rankChart8 at h
    rw [← hN,← hJ,← hC,← hQ] at h
    exact h.symm
  · rw [eδ,eε,eχ,eψ]
    have h := rankChart9_by_census hn hs
    unfold rankChart9 at h
    rw [← hN,← hJ,← hC,← hQ] at h
    exact h.symm
  · rw [eδ,eε,eχ,eψ]
    have h := rankChart10_by_census hn hs
    unfold rankChart10 at h
    rw [← hN,← hJ,← hC,← hQ] at h
    exact h.symm

end YoungBand

end


/- Module CellJet6 -/
section
open scoped Polynomial BigOperators
open Polynomial Finset
namespace YoungBand

noncomputable def cellFactor6 (u : ℚ) : ℚ[X] :=
  cellFactor u - C (4*u^3)*X^5 - C (5*u^4)*X^6

set_option maxHeartbeats 2000000 in
theorem cellFactor6_low (u : ℚ) (p : ℚ[X]) :
    ((cellFactor6 u*p).coeff 0=p.coeff 0) ∧
    ((cellFactor6 u*p).coeff 1=p.coeff 1) ∧
    ((cellFactor6 u*p).coeff 2=p.coeff 2-p.coeff 0) ∧
    ((cellFactor6 u*p).coeff 3=p.coeff 3-p.coeff 1-2*u*p.coeff 0) ∧
    ((cellFactor6 u*p).coeff 4=p.coeff 4-p.coeff 2-2*u*p.coeff 1-3*u^2*p.coeff 0) ∧
    ((cellFactor6 u*p).coeff 5=p.coeff 5-p.coeff 3-2*u*p.coeff 2-3*u^2*p.coeff 1-4*u^3*p.coeff 0) ∧
    ((cellFactor6 u*p).coeff 6=p.coeff 6-p.coeff 4-2*u*p.coeff 3-3*u^2*p.coeff 2-4*u^3*p.coeff 1-5*u^4*p.coeff 0) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>
    norm_num [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
      cellFactor6,cellFactor,coeff_sub,coeff_one,coeff_X_pow,coeff_C_mul,coeff_zero_eq_eval_zero,coeff_C] <;>
    norm_num only [← map_pow,coeff_C,zero_mul,mul_zero,sub_zero,if_false] <;> ring

theorem cell_product_jet6 {α : Type*} (S : Finset α) (u : α → ℚ) :
    let p := ∏ i ∈ S, cellFactor6 (u i)
    let n : ℚ := S.card
    let J := ∑ i ∈ S,u i
    let c2 := ∑ i ∈ S,(u i)^2
    let c3 := ∑ i ∈ S,(u i)^3
    let c4 := ∑ i ∈ S,(u i)^4
    p.coeff 0=1 ∧ p.coeff 1=0 ∧ p.coeff 2= -n ∧
      p.coeff 3= -2*J ∧ p.coeff 4=n*(n-1)/2-3*c2 ∧
      p.coeff 5=2*(n-1)*J-4*c3 ∧
      p.coeff 6= -5*c4+(3*n-5)*c2+2*J^2-n*(n-1)*(n-2)/6 := by
  classical
  induction S using Finset.induction_on with
  | empty => norm_num [coeff_one]
  | @insert i S hi ih =>
    simp only [prod_insert hi]
    obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := ih
    have ⟨p0,p1,p2,p3,p4,p5,p6⟩ := cellFactor6_low (u i) (∏ j ∈ S, cellFactor6 (u j))
    rw [p0,p1,p2,p3,p4,p5,p6,h0,h1,h2,h3,h4,h5,h6]
    simp only [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,sum_insert hi]
    repeat' apply And.intro
    all_goals first | trivial | ring

end YoungBand

end


/- Module RationalJet6 -/
section
open scoped Polynomial BigOperators
open Polynomial Finset

namespace YoungBand

noncomputable def nodeJet6 (u r : ℚ) : ℚ[X] := nodeJet u r + C (r*u^3)*X^5 + C (r*u^4)*X^6


theorem jet_sub_mul6 {a b c d : ℚ[X]} (h : ((X : ℚ[X])^7) ∣ a-b) (k : ((X : ℚ[X])^7) ∣ c-d) :
    ((X : ℚ[X])^7) ∣ a*c-b*d := by
  rw [show a*c-b*d=(a-b)*c+b*(c-d) by ring]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right k _)

theorem jet_sub_prod6 {α : Type*} (s : Finset α) (a b : α → ℚ[X])
    (h : ∀ i ∈ s, ((X : ℚ[X])^7) ∣ a i - b i) : ((X : ℚ[X])^7) ∣ (∏ i ∈ s,a i) - ∏ i ∈ s,b i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simpa only [prod_insert hi] using
      jet_sub_mul6 (h i (mem_insert_self i s)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem cell_residual6 (u : ℚ) :
    ((X : ℚ[X])^7) ∣ (jetLin u)^2 - X^2 - cellFactor6 u * (jetLin u)^2 := by
  refine ⟨C (-(6*u^5)) + C (5*u^6)*X, ?_⟩
  unfold jetLin cellFactor6 cellFactor
  simp only [map_mul, map_pow, map_neg, map_ofNat]
  ring

theorem node_residual6 (u r : ℚ) : ((X : ℚ[X])^7) ∣ C r * X^2 - nodeJet6 u r * jetLin u := by
  refine ⟨C (r*u^5), ?_⟩
  unfold nodeJet6 nodeJet jetLin
  simp only [map_mul, map_pow]
  ring

theorem clear_jet_const6 {p q : ℚ[X]} (hq : q.coeff 0 = 1) (h : ((X : ℚ[X])^7) ∣ p*q) : ((X : ℚ[X])^7) ∣ p := by
  have h' : X ∣ q-1 := by
    rw [X_dvd_iff,coeff_sub,hq]
    simp
  obtain ⟨r,hr⟩ := h'
  have hc : IsCoprime (X:ℚ[X]) q := ⟨-r,1,by linear_combination hr⟩
  exact (hc.pow_left (m := 7)).dvd_of_dvd_mul_right h

theorem nodeJet_sum6 {α : Type*} (s : Finset α) (y r : α → ℚ) :
    (∑ i ∈ s,nodeJet6 (y i) (r i)) =
     C (∑ i ∈ s,r i)*X^2 + C (∑ i ∈ s,r i*y i)*X^3 + C (∑ i ∈ s,r i*(y i)^2)*X^4 +
      C (∑ i ∈ s,r i*(y i)^3)*X^5 + C (∑ i ∈ s,r i*(y i)^4)*X^6 := by
  simp only [nodeJet6,nodeJet, sum_add_distrib, map_sum, sum_mul]

theorem rational_jet_moments6 {α β : Type*} (s : Finset α) (t : Finset β)
    [DecidableEq α] (y r : α → ℚ) (u : β → ℚ)
    (h :
       let P := ∏ i ∈ s,jetLin (y i)
       let Q := ∏ i ∈ t,(jetLin (u i))^2
       let N := ∑ i ∈ s,C (r i)*X^2 * ∏ j ∈ s.erase i,jetLin (y j)
       let M := ∏ i ∈ t,((jetLin (u i))^2-X^2)
       N*Q = (Q-M)*P) :
       (∑ i ∈ s,r i*(y i)^3) =
         4*(∑ i ∈ t,(u i)^3)-2*((t.card:ℚ)-1)*(∑ i ∈ t,u i) ∧
       (∑ i ∈ s,r i*(y i)^4) =
         5*(∑ i ∈ t,(u i)^4)-(3*(t.card:ℚ)-5)*(∑ i ∈ t,(u i)^2)-
           2*(∑ i ∈ t,u i)^2+(t.card:ℚ)*(t.card-1)*(t.card-2)/6 := by
  let P := ∏ i ∈ s,jetLin (y i)
  let Q := ∏ i ∈ t,(jetLin (u i))^2
  let N := ∑ i ∈ s,C (r i)*X^2 * ∏ j ∈ s.erase i,jetLin (y j)
  let M := ∏ i ∈ t,((jetLin (u i))^2-X^2)
  let T := ∑ i ∈ s,nodeJet6 (y i) (r i)
  let U := ∏ i ∈ t,cellFactor6 (u i)
  change N*Q = (Q-M)*P at h
  have hn : ((X : ℚ[X])^7) ∣ N-T*P := by
    dsimp only [N,T]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i hi
    rw [show nodeJet6 (y i) (r i) * P =
      nodeJet6 (y i) (r i) * jetLin (y i) * (∏ j ∈ s.erase i, jetLin (y j)) from by
        rw [mul_assoc, s.mul_prod_erase (fun j => jetLin (y j)) hi]]
    rw [← sub_mul]
    exact dvd_mul_of_dvd_left (node_residual6 _ _) _
  have hm : ((X : ℚ[X])^7) ∣ M-U*Q := by
    dsimp only [M,U,Q]
    rw [← Finset.prod_mul_distrib]
    exact jet_sub_prod6 _ _ _ (fun i _ => cell_residual6 (u i))
  have hk : ((X : ℚ[X])^7) ∣ (T-(1-U))*(P*Q) := by
    have ha := dvd_mul_of_dvd_left hn Q
    have hb := dvd_mul_of_dvd_left hm P
    convert dvd_sub (dvd_neg.mpr hb) ha using 1
    linear_combination h
  have h0 : (P*Q).coeff 0 = 1 := by
    simp [P,Q, jetLin,coeff_zero_eq_eval_zero,eval_prod]
  have hd := X_pow_dvd_iff.mp (clear_jet_const6 h0 hk)
  have ⟨_,_,_,_,_,u5,u6⟩ := cell_product_jet6 t u
  change U.coeff 5 = _ at u5
  change U.coeff 6 = _ at u6
  have f5 := hd 5 (by decide)
  have f6 := hd 6 (by decide)
  dsimp only [T] at f5 f6
  rw [nodeJet_sum6] at f5 f6
  norm_num only [coeff_sub,coeff_add,coeff_one,coeff_C_mul,coeff_X_pow,u5,u6] at f5 f6
  simp at f5 f6
  exact ⟨by linarith,by linarith⟩

end YoungBand

end


/- Module BetaHigherMoments -/
section
open scoped Polynomial BigOperators
open Polynomial Finset
namespace YoungBand

theorem beta_row_moments6 (rowLen : ℕ → ℕ) (l : ℕ)
    (hy : Set.InjOn (betaRow rowLen) (range l)) :
    let s := range l
    let t := betaCells rowLen l
    let r := betaResidue rowLen l
    (∑ i ∈ s,r i*(betaRow rowLen i)^3) =
      4*(∑ c ∈ t,(betaContent c)^3)-2*((t.card:ℚ)-1)*(∑ c ∈ t,betaContent c) ∧
    (∑ i ∈ s,r i*(betaRow rowLen i)^4) =
      5*(∑ c ∈ t,(betaContent c)^4)-(3*(t.card:ℚ)-5)*(∑ c ∈ t,(betaContent c)^2)-
        2*(∑ c ∈ t,betaContent c)^2+(t.card:ℚ)*(t.card-1)*(t.card-2)/6 := by
  dsimp only
  apply rational_jet_moments6
  let z : ℕ → ℚ := fun n => (n:ℚ)+1/2
  have hzn (n : ℕ) (a : ℤ) : z n+(a:ℚ) ≠ 0 := by
    intro e
    have H : (((2*(n:ℤ)+2*a):ℤ):ℚ) = -1 := by
      push_cast
      dsimp [z] at e
      linarith
    have H' : (2*(n:ℤ)+2*a:ℤ) = -1 := by exact_mod_cast H
    omega
  have hzz (n : ℕ) : z n ≠ 0 := by simpa using hzn n 0
  let w : ℕ → ℚ := fun n => (z n)⁻¹
  have hw : Function.Injective w := by
    intro n m h
    have e : z n = z m := inv_injective h
    dsimp [z] at e
    exact_mod_cast add_right_cancel e
  apply rational_jet_identity _ _ _ _ _ (Set.range w) (Set.infinite_range_of_injective hw)
  rintro _ ⟨n,rfl⟩
  let a := z n
  have ha : a ≠ 0 := hzz n
  have lin (b : ℚ) : 1-b*w n=(a-b)/a := by
    change 1-b*a⁻¹=(a-b)/a
    field_simp
  have hn (i : ℕ) : a ≠ betaRow rowLen i := by
    apply sub_ne_zero.mp
    rw [show a-betaRow rowLen i = a+(((i:ℤ)+1-rowLen i:ℤ):ℚ) by unfold betaRow; push_cast; ring]
    exact hzn n _
  have hc (c : Σ _ : ℕ, ℕ) : a ≠ betaContent c := by
    apply sub_ne_zero.mp
    rw [show a-betaContent c=a+(((c.1:ℤ)-c.2:ℤ):ℚ) by unfold betaContent; push_cast; ring]
    exact hzn n _
  refine ⟨fun i _ => by rw [lin]; exact div_ne_zero (sub_ne_zero.mpr (hn i)) ha,
    fun c _ => by rw [lin]; exact div_ne_zero (sub_ne_zero.mpr (hc c)) ha, ?_⟩
  have h1 := betaD_partial_fractions (range l) (betaRow rowLen) hy (fun i _ => hn i)
  have h2 := beta_eval_product a (hzn n) rowLen l
  rw [h2] at h1
  have hSum :
      (∑ i ∈ range l, betaResidue rowLen l i*w n^2/(1-betaRow rowLen i*w n)) =
      w n * ∑ i ∈ range l, betaResidue rowLen l i/(a-betaRow rowLen i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [lin]
    change _ * a⁻¹^2 / _ = a⁻¹ * _
    field_simp [sub_ne_zero.mpr (hn i)]
  have hProd :
      (∏ c ∈ betaCells rowLen l, (1-w n^2/(1-betaContent c*w n)^2)) =
      ∏ i ∈ range l, ∏ k ∈ range (rowLen i), (1-1/(a+(i+1:ℕ)-(k+1:ℕ))^2) := by
    rw [betaCells,prod_sigma]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro k _
    rw [lin]
    change 1-a⁻¹^2/((a-betaContent ⟨i,k⟩)/a)^2=_
    rw [show a+(i+1:ℕ)-(k+1:ℕ)=a-betaContent ⟨i,k⟩ by unfold betaContent; push_cast; ring]
    field_simp [sub_ne_zero.mpr (hc ⟨i,k⟩)]
  rw [hSum,hProd]
  change a * _ = (∑ i ∈ range l,betaResidue rowLen l i/(a-betaRow rowLen i)) at h1
  rw [← h1]
  change a⁻¹ * (a * _) = _
  rw [← mul_assoc, inv_mul_cancel₀ ha,one_mul]

theorem beta_diagram_moments6 (μ : YoungDiagram) (l : ℕ) (hl : μ.rowLen l = 0) :
    let s := betaCorners μ l
    let r := betaCornerWeight μ.rowLen l
    (∑ i ∈ s,r i*(betaRow μ.rowLen i)^3) =
      4*(∑ c ∈ μ.cells,(boxContent c)^3)-2*((μ.cells.card:ℚ)-1)*(∑ c ∈ μ.cells,boxContent c) ∧
    (∑ i ∈ s,r i*(betaRow μ.rowLen i)^4) =
      5*(∑ c ∈ μ.cells,(boxContent c)^4)-(3*(μ.cells.card:ℚ)-5)*(∑ c ∈ μ.cells,(boxContent c)^2)-
        2*(∑ c ∈ μ.cells,boxContent c)^2+(μ.cells.card:ℚ)*(μ.cells.card-1)*(μ.cells.card-2)/6 := by
  dsimp only
  have hAnti : Antitone μ.rowLen := fun _ _ h => μ.rowLen_anti _ _ h
  have h := beta_row_moments6 μ.rowLen l (betaRow_strictAnti hAnti).injective.injOn
  have he : (betaCells μ.rowLen l).card = μ.cells.card := by
    rw [← betaCells_map μ l hl, card_map]
  obtain ⟨h3,h4⟩ := h
  change (∑ i ∈ range l,betaCornerWeight μ.rowLen l i*(betaRow μ.rowLen i)^3) = _ at h3
  change (∑ i ∈ range l,betaCornerWeight μ.rowLen l i*(betaRow μ.rowLen i)^4) = _ at h4
  rw [he] at h3 h4
  have hy := betaCells_sum μ l hl id
  simp only [id_eq] at hy
  rw [hy,betaCells_sum μ l hl (fun x => x^3)] at h3
  rw [hy,betaCells_sum μ l hl (fun x => x^2),betaCells_sum μ l hl (fun x => x^4)] at h4
  rw [betaCorners_sum μ hl] at h3 h4
  exact ⟨h3,h4⟩

end YoungBand

end


/- Module TableauFourth -/
section
open scoped BigOperators
open Finset
namespace YoungBand

theorem tableau_fourth_moment (μ : YoungDiagram) (hn : 0 < μ.cells.card) :
    avg (tableauProcess.edges μ) (tableauProcess.p μ) (fun i => (tableauProcess.y μ i)^4) =
      (5*(∑ c ∈ μ.cells,(boxContent c)^4) - (3*(μ.cells.card:ℚ)-5)*tableauProcess.C μ -
        2*(tableauProcess.J μ)^2 + fall3 μ.cells.card / 6) / μ.cells.card := by
  let n : ℚ := μ.cells.card
  let s := betaCorners μ μ.cells.card
  let y := betaRow μ.rowLen
  have he := (beta_diagram_moments6 μ μ.cells.card (rowLen_card_zero μ)).2
  have h (i : ℕ) (hi : i ∈ s) : tableauProcess.p μ i = betaProb μ μ.cells.card i :=
    canonical_prob betaCount (fun x _ h0 => betaCount_eq_dim x h0) μ i hi
  change (∑ i ∈ s,tableauProcess.p μ i*y i^4) =
    (5*(∑ c ∈ μ.cells,(boxContent c)^4) - (3*n-5)*(∑ c ∈ μ.cells,(boxContent c)^2) -
        2*(∑ c ∈ μ.cells,boxContent c)^2 + fall3 n/6)/n
  calc
    _ = ∑ i ∈ s, betaProb μ μ.cells.card i * y i^4 := sum_congr rfl (fun i hi => by rw [h i hi])
    _ = _ := by
      change (∑ i ∈ s, (betaCornerWeight μ.rowLen μ.cells.card i/n) * y i^4) = _
      simp only [div_eq_mul_inv]
      simp only [mul_right_comm _ n⁻¹, ← Finset.sum_mul]
      exact congrArg (fun x : ℚ => x*n⁻¹) he

end YoungBand

end


/- Module FifthPath -/
section
open scoped BigOperators
open Finset YoungDiagram
namespace YoungBand

def fourthSum (μ : YoungDiagram) : ℚ := ∑ c ∈ μ.cells, (boxContent c)^4

def L5 (n J C Q : ℚ) : ℚ := Q + (10-3*n)*C - 2*J^2 + n*(n-1)*(5*n-19)/6

def fall5 (n : ℚ) := fall4 n * (n-4)

def fourthMoment (n J C Q : ℚ) := (5*Q - (3*n-5)*C - 2*J^2 + fall3 n / 6) / n

theorem avg_subtract {ι : Type*} (s : Finset ι) (p g : ι → ℚ) (a : ℚ)
    (hp : ∑ i ∈ s, p i = 1) :
    avg s p (fun i => a - g i) = a - avg s p g := by
  simp only [avg,mul_sub,sum_sub_distrib,← sum_mul,hp,one_mul]

theorem avg_combine {ι : Type*} (s : Finset ι) (p f g h : ι → ℚ) (a b c : ℚ)
    (hp : ∑ i ∈ s, p i = 1) :
    avg s p (fun i => f i + a * g i - b * h i + c) =
      avg s p f + a * avg s p g - b * avg s p h + c := by
  unfold avg
  simp only [mul_add,mul_sub,mul_left_comm _ a,mul_left_comm _ b,
    sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,hp,one_mul]

theorem erase_L5 {ι : Type*} (s : Finset ι) (p y : ι → ℚ) (n J C Q : ℚ)
    (hn : n ≠ 0) (p0 : ∑ i ∈ s, p i = 1)
    (p1 : avg s p y = 2*J/n)
    (p2 : avg s p (fun i => y i^2) = (3*C-pick2 n)/n)
    (p4 : avg s p (fun i => y i^4) = fourthMoment n J C Q) :
    avg s p (fun i => L5 (n-1) (J-y i) (C-y i^2) (Q-y i^4)) =
      (n-5)/n * L5 n J C Q := by
  have j2 := erase_JSq s p y n J C hn p0 p1 p2
  unfold L5
  rw [avg_combine s p (fun i => Q-y i^4) (fun i => C-y i^2) (fun i => (J-y i)^2) _ _ _ p0,
    avg_subtract s p (fun i => y i^4) _ p0, avg_subtract s p (fun i => y i^2) _ p0, j2,p4,p2]
  unfold fourthMoment pick2 fall3
  field_simp
  ring

theorem constant_ratio5 (n L L' : ℚ)
    (h0 : n≠0) (h1 : n-1≠0) (h2 : n-2≠0) (h3 : n-3≠0) (h4 : n-4≠0) (h5 : n-5≠0)
    (hk : L'=(n-5)/n*L) :
    L'/fall5 (n-1)=L/fall5 n := by
  rw [hk]
  unfold fall5 fall4 fall3
  rw [show n-1-1=n-2 by ring, show n-1-2=n-3 by ring,
    show n-1-3=n-4 by ring, show n-1-4=n-5 by ring]
  field_simp

noncomputable def t5 (μ : YoungDiagram) : ℚ :=
  L5 μ.cells.card (tableauProcess.J μ) (tableauProcess.C μ) (fourthSum μ) / fall5 μ.cells.card

noncomputable def G5 (μ : YoungDiagram) : ℚ :=
  26 + 120 * tableauProcess.t3 μ + 120 * tableauProcess.t4 μ + 120 * t5 μ

def FourthInput : Prop := ∀ μ : YoungDiagram, 0 < μ.cells.card →
  avg (tableauProcess.edges μ) (tableauProcess.p μ) (fun i => (tableauProcess.y μ i)^4) =
    fourthMoment μ.cells.card (tableauProcess.J μ) (tableauProcess.C μ) (fourthSum μ)

theorem down_fourth (μ : YoungDiagram) (i : ℕ) (hi : i ∈ tableauProcess.edges μ) :
    fourthSum (tableauProcess.down μ i) = fourthSum μ - (tableauProcess.y μ i)^4 := by
  have h := (mem_betaCorners_card_iff μ i).mp hi
  change fourthSum (betaDown μ i) = _
  rw [betaDown_eq h]
  exact betaPred_content_sum μ i h (fun t => t^4)

theorem t5_harmonic (M4 : FourthInput) (μ : YoungDiagram) (hx : 5 < tableauProcess.size μ) :
    avg (tableauProcess.edges μ) (tableauProcess.p μ)
      (fun i => t5 (tableauProcess.down μ i)) = t5 μ := by
  let D := tableauProcess
  let n : ℚ := D.size μ
  have hn : (5 : ℚ) < n := by dsimp only [n,D]; exact_mod_cast hx
  have hz : 0 < D.size μ := by change 0 < tableauProcess.size μ; omega
  let R (i : ℕ) := L5 (n-1) (D.J μ-D.y μ i) (D.C μ-D.y μ i ^ 2)
                       (fourthSum μ-D.y μ i ^ 4)
  calc
    _ = avg (D.edges μ) (D.p μ) (fun i => R i / fall5 (n-1)) := by
      apply Finset.sum_congr rfl
      intro i hi
      let ν := D.down μ i
      change D.p μ i * (L5 (D.size ν) (D.J ν) (D.C ν) (fourthSum ν) / fall5 (D.size ν)) = _
      dsimp only [ν,R,n]
      rw [D.down_size μ i hi,D.dropJ μ i hi,D.dropC μ i hi,down_fourth μ i hi]
    _ = t5 μ := by
      rw [DeletionProcess.avg_div _ _ R]
      apply constant_ratio5 n _ _ (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith)
      have M := tableauProcess_moments
      exact erase_L5 (D.edges μ) (D.p μ) (D.y μ) n (D.J μ) (D.C μ) (fourthSum μ)
        (by linarith) (M.p0 μ hz) (M.p1 μ hz) (M.p2 μ hz) (M4 μ hz)

theorem G5_harmonic (M4 : FourthInput) (μ : YoungDiagram) (hx : 5 < tableauProcess.size μ) :
    avg (tableauProcess.edges μ) (tableauProcess.p μ) (fun i => G5 (tableauProcess.down μ i)) =
    G5 μ := by
  let D := tableauProcess
  have h := tableauProcess_moments
  unfold G5
  rw [DeletionProcess.affine _ _ (fun i => 26 + 120 * D.t3 (D.down μ i) + 120 * D.t4 (D.down μ i))
        (fun i => t5 (D.down μ i)),
    DeletionProcess.affine _ _ (fun i => 26+120 * D.t3 (D.down μ i)) (fun i => D.t4 (D.down μ i)),
    DeletionProcess.affine _ _ (fun _ => 26) (fun i => D.t3 (D.down μ i)),
    tableauProcess.avg_const h μ (by omega), tableauProcess.t3_harmonic h μ (by omega),
    tableauProcess.t4_harmonic h μ (by omega), t5_harmonic M4 μ hx]



/-- Padding bound independent of the choice of legal row cut-off. -/
theorem five_pad (μ : YoungDiagram) (h : μ.cells.card ≤ 5) : μ.rowLen 5 = 0 := by
  have hcol : μ.colLen 0 ≤ 5 := by
    rw [colLen_eq_card]
    exact (card_filter_le _ _).trans h
  by_contra hn
  have hcell : (5,0) ∈ μ := mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hn)
  exact (not_lt.mpr hcol) (mem_iff_lt_colLen.mp hcell)

theorem five_size (μ : YoungDiagram) (h : μ.rowLen 5 = 0) :
    μ.rowLen 0 + μ.rowLen 1 + μ.rowLen 2 + μ.rowLen 3 + μ.rowLen 4 = μ.cells.card := by
  rw [← betaCells_map μ 5 h, card_map, betaCells, card_sigma]
  simp [sum_range_succ]

def fiveSum (g : ℚ → ℚ) (a b c d e : ℕ) : ℚ :=
    (∑ j ∈ range a, g ((j : ℚ) - 0)) + (∑ j ∈ range b, g ((j : ℚ) - 1)) +
    (∑ j ∈ range c, g ((j : ℚ) - 2)) + (∑ j ∈ range d, g ((j : ℚ) - 3)) +
    (∑ j ∈ range e, g ((j : ℚ) - 4))

theorem five_sum (μ : YoungDiagram) (h : μ.rowLen 5 = 0) (g : ℚ → ℚ) :
    (∑ c ∈ μ.cells, g (boxContent c)) =
    fiveSum g (μ.rowLen 0) (μ.rowLen 1) (μ.rowLen 2) (μ.rowLen 3) (μ.rowLen 4) := by
  rw [← betaCells_sum μ 5 h, betaCells, sum_sigma]
  simp [sum_range_succ, fiveSum, betaContent]

/-- Exact recurrence for any diagram with at most five rows. -/
def fiveCount : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℚ
  | 0, _, _, _, _, _ => 1
  | k+1, a, b, c, d, e =>
    (if b < a then fiveCount k (a-1) b c d e else 0) +
    (if c < b then fiveCount k a (b-1) c d e else 0) +
    (if d < c then fiveCount k a b (c-1) d e else 0) +
    (if e < d then fiveCount k a b c (d-1) e else 0) +
    (if 0 < e then fiveCount k a b c d (e-1) else 0)

variable (D : DeletionProcess YoungDiagram ℕ)
  (he : ∀ μ i, i ∈ D.edges μ ↔ μ.rowLen (i+1) < μ.rowLen i)
  (hd : ∀ μ i hc, D.down μ i = betaPred μ i hc)

include he hd in
theorem five_count (k : ℕ) (μ : YoungDiagram) (hl : μ.rowLen 5 = 0) (hk : k ≤ D.size μ) :
    D.count μ k = fiveCount k (μ.rowLen 0) (μ.rowLen 1) (μ.rowLen 2) (μ.rowLen 3) (μ.rowLen 4) := by
  induction k generalizing μ with
  | zero => rw [D.zero, fiveCount]
  | succ k ih =>
    have ee : D.edges μ = betaCorners μ 5 := by
      ext i
      rw [he, betaCorners_mem]
      refine ⟨fun hc => ⟨?_,hc⟩,fun h => h.2⟩
      by_contra! h
      have ht := μ.rowLen_anti 5 i h
      omega
    have hb (i : ℕ) (hi : i < 5) :
        (if μ.rowLen (i+1) < μ.rowLen i then D.count (D.down μ i) k else 0) =
        (if μ.rowLen (i+1) < μ.rowLen i then
          let t := Function.update μ.rowLen i (μ.rowLen i - 1)
          fiveCount k (t 0) (t 1) (t 2) (t 3) (t 4) else 0) := by
      split
      · rename_i h
        have hh := D.drop μ i ((he μ i).mpr h)
        rw [hd μ i h] at hh ⊢
        rw [ih _ (betaPred_padding μ hl hi h) (by omega),betaPred_rowLen]
      · rfl
    rw [D.step μ k hk,ee,betaCorners,sum_filter]
    simp only [sum_range_succ, sum_range_zero,zero_add]
    rw [hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide), hb 4 (by decide)]
    simp [fiveCount,hl]


theorem five_checked (a b c d e : ℕ) (ha : b ≤ a) (hb : c ≤ b) (hc : d ≤ c)
    (hd : e ≤ d) (hn : a+b+c+d+e = 5) :
    fiveCount 5 a b c d e *
      (46 + fiveSum (fun t => t^4) a b c d e - 6 * fiveSum (fun t => t^2) a b c d e -
        (fiveSum id a b c d e)^2) = 120 := by
  have h : (a=5 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0) ∨ (a=4 ∧ b=1 ∧ c=0 ∧ d=0 ∧ e=0) ∨
      (a=3 ∧ b=2 ∧ c=0 ∧ d=0 ∧ e=0) ∨ (a=3 ∧ b=1 ∧ c=1 ∧ d=0 ∧ e=0) ∨
      (a=2 ∧ b=2 ∧ c=1 ∧ d=0 ∧ e=0) ∨ (a=2 ∧ b=1 ∧ c=1 ∧ d=1 ∧ e=0) ∨
      (a=1 ∧ b=1 ∧ c=1 ∧ d=1 ∧ e=1) := by
    have hh : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
    rcases hh with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> omega
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ <;> decide +kernel


theorem G5_base (μ : YoungDiagram) (hm : tableauProcess.size μ = 5) :
    tableauProcess.full μ * G5 μ = 120 := by
  have hn : μ.cells.card = 5 := hm
  have hl := five_pad μ hn.le
  have hsum := (five_size μ hl).trans hn
  have heq : G5 μ = 46 + fourthSum μ - 6 * tableauProcess.C μ - (tableauProcess.J μ)^2 := by
    unfold G5 DeletionProcess.t3 DeletionProcess.t4 t5
    rw [hm,hn]
    norm_num [L5,H,K,pick2,fall5,fall4,fall3]
    ring
  have hj := five_sum μ hl id
  simp only [id_eq] at hj
  rw [heq,DeletionProcess.full,hm,five_count tableauProcess mem_betaCorners_card_iff
    (fun _ _ h => betaDown_eq h) 5 μ hl hm.ge]
  change _ * (46 + (∑ c ∈ μ.cells, (boxContent c)^4) - 6 * (∑ c ∈ μ.cells, (boxContent c)^2)
    - (∑ c ∈ μ.cells, boxContent c)^2) = 120
  rw [five_sum μ hl (fun t => t^4), five_sum μ hl (fun t => t^2),hj]
  exact five_checked _ _ _ _ _ (μ.rowLen_anti 0 1 (by decide))
    (μ.rowLen_anti 1 2 (by decide)) (μ.rowLen_anti 2 3 (by decide))
    (μ.rowLen_anti 3 4 (by decide)) hsum

theorem G5_count (M4 : FourthInput) (μ : YoungDiagram) (hm : 5 ≤ tableauProcess.size μ) :
    tableauProcess.full μ * G5 μ = 120 * tableauProcess.count μ (tableauProcess.size μ - 5) :=
  tableauProcess.lift tableauProcess_moments 5 120 G5 G5_base (G5_harmonic M4) μ hm

theorem same_fourth_large (M4 : FourthInput) {μ ν : YoungDiagram}
    (hm : 5 ≤ tableauProcess.size μ) (hs : tableauProcess.size μ = tableauProcess.size ν)
    (heq : ∀ k, tableauProcess.count μ k = tableauProcess.count ν k) :
    fourthSum μ = fourthSum ν := by
  let D := tableauProcess
  have M := tableauProcess_moments
  have B := tableauProcess_small
  have h := G5_count M4 μ hm
  rw [D.same_full hs heq,hs,heq,← G5_count M4 ν (by omega)] at h
  have hh := mul_left_cancel₀ (tableauProcess.full_ne M ν (by omega)) h
  have hk := tableauProcess.same_C M B (by omega) hs heq
  have hj := tableauProcess.same_JSq M B (by omega) hs heq
  unfold G5 at hh
  rw [tableauProcess.same_t3 M B (by omega) hs heq] at hh
  unfold DeletionProcess.t4 H at hh
  rw [hs,hk,hj] at hh
  have ht : t5 μ = t5 ν := by linarith
  have hsize : μ.cells.card = ν.cells.card := hs
  have hn : (5 : ℚ) ≤ ν.cells.card := by
    exact_mod_cast (show 5 ≤ ν.cells.card from hm.trans hs.le)
  have hz : fall5 ν.cells.card ≠ 0 := by
    unfold fall5 fall4 fall3
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by linarith)
      (by linarith)) (by linarith)) (by linarith)) (by linarith)
  unfold t5 L5 at ht
  rw [hsize,hk,hj] at ht
  have hl := (div_left_inj' hz).mp ht
  linarith


def lowFourth (C : ℚ) : ℚ :=
  if C = 14 then 98 else if C = 6 then 18 else if C = 5 then 17 else C

theorem low_fourth_checked (a b c d : ℕ) (ha : b ≤ a) (hb : c ≤ b) (hc : d ≤ c)
    (hn : a+b+c+d < 5) :
    tinySum (fun t => t^4) a b c d = lowFourth (tinySum (fun t => t^2) a b c d) := by
  have h : (a=0 ∧ b=0 ∧ c=0 ∧ d=0) ∨
      (a=1 ∧ b=0 ∧ c=0 ∧ d=0) ∨
      (a=1 ∧ b=1 ∧ c=0 ∧ d=0) ∨
      (a=1 ∧ b=1 ∧ c=1 ∧ d=0) ∨
      (a=1 ∧ b=1 ∧ c=1 ∧ d=1) ∨
      (a=2 ∧ b=0 ∧ c=0 ∧ d=0) ∨
      (a=2 ∧ b=1 ∧ c=0 ∧ d=0) ∨
      (a=2 ∧ b=1 ∧ c=1 ∧ d=0) ∨
      (a=2 ∧ b=2 ∧ c=0 ∧ d=0) ∨
      (a=3 ∧ b=0 ∧ c=0 ∧ d=0) ∨
      (a=3 ∧ b=1 ∧ c=0 ∧ d=0) ∨
      (a=4 ∧ b=0 ∧ c=0 ∧ d=0) := by
    have hh : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
    rcases hh with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> omega
  rcases h with ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ <;> decide +kernel

theorem low_fourth_sum (μ : YoungDiagram) (h : μ.cells.card < 5) :
    fourthSum μ = lowFourth (∑ c ∈ μ.cells, (boxContent c)^2) := by
  have hl := tiny_pad μ (by omega)
  have hs := tiny_size μ hl
  unfold fourthSum
  rw [tiny_sum μ hl (fun t => t^4), tiny_sum μ hl (fun t => t^2)]
  exact low_fourth_checked _ _ _ _ (μ.rowLen_anti 0 1 (by decide))
    (μ.rowLen_anti 1 2 (by decide)) (μ.rowLen_anti 2 3 (by decide)) (by omega)

theorem deletion_profile_fourth_sum (M4 : FourthInput) {μ ν : YoungDiagram}
    (hn : μ.cells.card = ν.cells.card)
    (hs : ∀ k : ℕ, (publishedDeletions μ k).ncard = (publishedDeletions ν k).ncard) :
    (∑ c ∈ μ.cells, (boxContent c)^4) = (∑ c ∈ ν.cells, (boxContent c)^4) := by
  have hc (k : ℕ) : tableauProcess.count μ k = tableauProcess.count ν k :=
    congrArg Nat.cast (hs k)
  by_cases h : 5 ≤ μ.cells.card
  · exact same_fourth_large M4 (μ := μ) (ν := ν) h hn hc
  · change fourthSum μ = fourthSum ν
    rw [low_fourth_sum μ (by omega),low_fourth_sum ν (by omega),
      (deletion_profile_content_any_size hn hs).1]


theorem deletion_profile_fourth {μ ν : YoungDiagram}
    (hn : μ.cells.card = ν.cells.card)
    (hs : ∀ k : ℕ, (publishedDeletions μ k).ncard = (publishedDeletions ν k).ncard) :
    (∑ c ∈ μ.cells, (boxContent c)^4) = (∑ c ∈ ν.cells, (boxContent c)^4) :=
  deletion_profile_fourth_sum tableau_fourth_moment hn hs

end YoungBand

end


/- Module FrobeniusHooks -/
section
open scoped BigOperators
open Finset

namespace YoungBand

theorem exists_notDiag (μ : YoungDiagram) : ∃ i : ℕ, (i,i) ∉ μ := by
  refine ⟨μ.colLen 0,fun h => ?_⟩
  have he := YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le _) h)
  exact (Nat.lt_irrefl _ he)

def durfee (μ : YoungDiagram) := Nat.find (exists_notDiag μ)

theorem diag_mem_iff {μ : YoungDiagram} {i : ℕ} :
    (i,i) ∈ μ ↔ i < durfee μ := by
  rw [durfee,Nat.lt_find_iff]
  constructor
  · intro h j hj hn
    exact hn (μ.up_left_mem hj hj h)
  · intro h
    exact not_not.mp (h i le_rfl)

@[simp] theorem durfee_transpose (μ : YoungDiagram) : durfee μ.transpose = durfee μ := by
  have h : ∀ i, i < durfee μ.transpose ↔ i < durfee μ := by
    intro i
    simp [← diag_mem_iff]
  exact le_antisymm (le_of_not_gt (fun e => (lt_irrefl _ ((h _).mp e))))
    (le_of_not_gt (fun e => (lt_irrefl _ ((h _).mpr e))))

def frobArm (μ : YoungDiagram) (i : ℕ) := μ.rowLen i - (i+1)
def frobLeg (μ : YoungDiagram) (i : ℕ) := μ.colLen i - (i+1)
def frobX (μ : YoungDiagram) (i : ℕ) : ℚ := (frobArm μ i:ℚ) + 1/2
def frobY (μ : YoungDiagram) (i : ℕ) : ℚ := (frobLeg μ i:ℚ) + 1/2

@[simp] theorem frobArm_transpose (μ : YoungDiagram) (i : ℕ) :
    frobArm μ.transpose i = frobLeg μ i := by simp [frobArm,frobLeg]
@[simp] theorem frobLeg_transpose (μ : YoungDiagram) (i : ℕ) :
    frobLeg μ.transpose i = frobArm μ i := by simp [frobArm,frobLeg]
@[simp] theorem frobX_transpose (μ : YoungDiagram) (i : ℕ) :
    frobX μ.transpose i = frobY μ i := by simp [frobX,frobY]
@[simp] theorem frobY_transpose (μ : YoungDiagram) (i : ℕ) :
    frobY μ.transpose i = frobX μ i := by simp [frobX,frobY]

theorem frobX_pos (μ : YoungDiagram) (i : ℕ) : 0 < frobX μ i := by
  unfold frobX
  positivity
theorem frobY_pos (μ : YoungDiagram) (i : ℕ) : 0 < frobY μ i := by
  unfold frobY
  positivity

theorem frobArm_lt {μ : YoungDiagram} {i j : ℕ} (h : i < j) (hj : j < durfee μ) :
    frobArm μ j < frobArm μ i := by
  have hr := YoungDiagram.mem_iff_lt_rowLen.mp (diag_mem_iff.mpr hj)
  have hm := μ.rowLen_anti i j h.le
  unfold frobArm
  omega

theorem frobLeg_lt {μ : YoungDiagram} {i j : ℕ} (h : i < j) (hj : j < durfee μ) :
    frobLeg μ j < frobLeg μ i := by
  simpa using (frobArm_lt (μ:=μ.transpose) h (by simpa using hj))

theorem frobX_lt {μ : YoungDiagram} {i j : ℕ} (h : i < j) (hj : j < durfee μ) :
    frobX μ j < frobX μ i := by
  exact add_lt_add_left (Nat.cast_lt.mpr (frobArm_lt h hj)) _

theorem frobY_lt {μ : YoungDiagram} {i j : ℕ} (h : i < j) (hj : j < durfee μ) :
    frobY μ j < frobY μ i := by
  exact add_lt_add_left (Nat.cast_lt.mpr (frobLeg_lt h hj)) _

theorem mem_arm_iff (μ : YoungDiagram) {i j : ℕ} (h : i ≤ j) :
    (i,j) ∈ μ ↔ i < durfee μ ∧ j ≤ i + frobArm μ i := by
  rw [← diag_mem_iff, YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
  unfold frobArm
  omega

theorem mem_leg_iff (μ : YoungDiagram) {i j : ℕ} (h : j ≤ i) :
    (i,j) ∈ μ ↔ j < durfee μ ∧ i ≤ j + frobLeg μ j := by
  simpa using mem_arm_iff μ.transpose h

theorem frob_ext {μ ν : YoungDiagram} (hd : durfee μ = durfee ν)
    (hx : ∀ i < durfee μ, frobX μ i = frobX ν i)
    (hy : ∀ i < durfee μ, frobY μ i = frobY ν i) : μ = ν := by
  ext ⟨i,j⟩
  simp only [YoungDiagram.mem_cells]
  rcases le_total i j with h|h
  · rw [mem_arm_iff μ h, mem_arm_iff ν h, ← hd]
    refine and_congr_right fun hi => ?_
    have he : frobArm μ i = frobArm ν i := by simpa [frobX] using hx i hi
    rw [he]
  · rw [mem_leg_iff μ h, mem_leg_iff ν h, ← hd]
    refine and_congr_right fun hj => ?_
    have he : frobLeg μ j = frobLeg ν j := by simpa [frobY] using hy j hj
    rw [he]

/-- Run up the vertical leg, through the diagonal, then along the arm. -/
def hookCell (i b k : ℕ) : ℕ × ℕ := (i+(b-k),i+(k-b))

theorem hookCell_injective (i b : ℕ) : Function.Injective (hookCell i b) := by
  intro a c h
  simp only [hookCell,Prod.mk.injEq] at h
  omega

theorem boxContent_hookCell (i b k : ℕ) :
    boxContent (hookCell i b k) = (k:ℚ)-b := by
  simp only [boxContent,hookCell,Nat.cast_add]
  rcases le_total k b with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,Nat.cast_sub h]
    ring
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,Nat.cast_sub h]
    ring

theorem diagonal_hook_eq (μ : YoungDiagram) {i : ℕ} (hi : i < durfee μ) :
    μ.cells.filter (fun c => min c.1 c.2 = i) =
    (range (frobArm μ i + frobLeg μ i + 1)).image (hookCell i (frobLeg μ i)) := by
  ext ⟨a,b⟩
  simp only [mem_filter,YoungDiagram.mem_cells,mem_image,mem_range,hookCell,Prod.mk.injEq]
  constructor
  · rintro ⟨he,hm⟩
    rcases le_total a b with h|h
    · rw [min_eq_left h] at hm
      subst a
      have hA := (mem_arm_iff μ h).mp he
      exact ⟨frobLeg μ i + (b-i),by omega,by omega,by omega⟩
    · rw [min_eq_right h] at hm
      subst b
      have hB := (mem_leg_iff μ h).mp he
      exact ⟨frobLeg μ i - (a-i),by omega,by omega,by omega⟩
  · rintro ⟨k,hk,h₁,h₂⟩
    rcases le_total a b with h|h
    · rw [min_eq_left h,mem_arm_iff μ h]
      have ha : a=i := by omega
      rw [ha]
      exact ⟨⟨hi,by omega⟩,rfl⟩
    · rw [min_eq_right h,mem_leg_iff μ h]
      have hb : b=i := by omega
      rw [hb]
      exact ⟨⟨hi,by omega⟩,rfl⟩

theorem frob_diagonal_sum (μ : YoungDiagram) (f : ℚ → ℚ) :
    (∑ c ∈ μ.cells, f (boxContent c)) =
    ∑ i ∈ range (durfee μ), ∑ k ∈ range (frobArm μ i + frobLeg μ i + 1),
      f ((k:ℚ)-frobLeg μ i) := by
  have hm : ∀ c ∈ μ.cells, min c.1 c.2 ∈ range (durfee μ) := by
    rintro ⟨i,j⟩ hc
    exact mem_range.mpr (diag_mem_iff.mp (μ.up_left_mem (min_le_left i j) (min_le_right i j) hc))
  rw [← sum_fiberwise_of_maps_to (g:=fun c => min c.1 c.2) hm]
  refine sum_congr rfl fun i hi => ?_
  rw [diagonal_hook_eq μ (mem_range.mp hi), sum_image (hookCell_injective _ _).injOn]
  simp only [boxContent_hookCell]

theorem frob_telescoping (μ : YoungDiagram) (F : ℚ → ℚ) :
    (∑ c ∈ μ.cells, (F (boxContent c + 1/2) - F (boxContent c - 1/2))) =
    ∑ i ∈ range (durfee μ), (F (frobX μ i) - F (-frobY μ i)) := by
  rw [frob_diagonal_sum μ (fun x => F (x + 1/2) - F (x - 1/2))]
  refine sum_congr rfl fun i _ => ?_
  have he := sum_range_sub (fun k : ℕ => F ((k:ℚ) - frobLeg μ i - 1/2))
    (frobArm μ i + frobLeg μ i + 1)
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero] at he
  rw [show (frobArm μ i:ℚ) + frobLeg μ i + 1 - frobLeg μ i - 1/2 = frobX μ i
        by unfold frobX; ring,
      show 0 - (frobLeg μ i:ℚ) - 1/2 = -frobY μ i by unfold frobY; ring] at he
  refine Eq.trans ?_ he
  refine sum_congr rfl fun k _ => ?_
  rw [show (k:ℚ) - frobLeg μ i + 1/2 = k + 1 - frobLeg μ i - 1/2 by ring]

theorem frob_shifted_power (μ : YoungDiagram) (p : ℕ) :
    (∑ c ∈ μ.cells, ((boxContent c + 1/2)^p - (boxContent c - 1/2)^p)) =
    ∑ i ∈ range (durfee μ), ((frobX μ i)^p - (-frobY μ i)^p) :=
  frob_telescoping μ (fun x => x^p)

end YoungBand


end


/- Module FrobeniusQuartic -/
section
open scoped BigOperators
open Finset

namespace YoungBand

/-- The two half-integral roots enclose exactly the positive integer contents
on which the first diagram can have an extra cell. -/
def frobWindow (a b : ℕ) (x : ℚ) : ℚ :=
  (x - ((a:ℚ)+1/2)) * (x - ((min a b:ℕ)+1/2))

def frobSeparator (μ ν : YoungDiagram) (x : ℚ) : ℚ :=
    frobWindow (frobArm μ 0) (frobArm ν 1) x *
    frobWindow (frobLeg μ 0) (frobLeg ν 1) (-x)

theorem frobWindow_nonpos (a b : ℕ) {x : ℚ} (hx : x ≤ 0) :
    0 < frobWindow a b x := by
  unfold frobWindow
  exact mul_pos_of_neg_of_neg
    (sub_neg.mpr (lt_of_le_of_lt hx (by positivity)))
    (sub_neg.mpr (lt_of_le_of_lt hx (by positivity)))

theorem frobWindow_neg {a b k : ℕ} (ha : k ≤ a) (hb : b < k) :
    frobWindow a b k < 0 := by
  have ea : (k:ℚ) ≤ a := by exact_mod_cast ha
  have eb : ((min a b:ℕ):ℚ)+1 ≤ k := by
    exact_mod_cast (show min a b + 1 ≤ k by omega)
  unfold frobWindow
  exact mul_neg_of_neg_of_pos (by linarith) (by linarith)

theorem frobWindow_pos {a b k : ℕ} (h : k ≤ b ∨ a < k) :
    0 < frobWindow a b k := by
  unfold frobWindow
  rcases le_or_gt k a with ha|ha
  · have ea : (k:ℚ) ≤ a := by exact_mod_cast ha
    have eb : (k:ℚ) ≤ (min a b:ℕ) := by
      exact_mod_cast (show k ≤ min a b by omega)
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · have ea : (a:ℚ)+1 ≤ k := by exact_mod_cast ha
    have eb : ((min a b:ℕ):ℚ)+1 ≤ k := by
      exact_mod_cast (show min a b + 1 ≤ k by omega)
    exact mul_pos (by linarith) (by linarith)

theorem frob_only_upper_left {μ ν : YoungDiagram} (hμ : durfee μ ≤ 2)
    (hd : durfee μ ≤ durfee ν) {i j : ℕ} (h : i ≤ j)
    (hm : (i,j) ∈ μ) (hn : (i,j) ∉ ν) :
    j-i ≤ frobArm μ 0 ∧ frobArm ν 1 < j-i := by
  have hi := (mem_arm_iff μ h).mp hm |>.1
  have hν := YoungDiagram.mem_iff_lt_rowLen.mp (diag_mem_iff.mpr (hi.trans_le hd))
  have h0 := μ.rowLen_anti 0 i (Nat.zero_le i)
  have h1 := ν.rowLen_anti i 1 (by omega)
  rw [YoungDiagram.mem_iff_lt_rowLen] at hm hn
  unfold frobArm
  omega

theorem frob_only_upper_right {μ ν : YoungDiagram} {i j : ℕ} (h : i ≤ j)
    (hm : (i,j) ∈ ν) (hn : (i,j) ∉ μ) :
    j-i ≤ frobArm ν 1 ∨ frobArm μ 0 < j-i := by
  rw [YoungDiagram.mem_iff_lt_rowLen] at hm hn
  unfold frobArm
  by_cases hi : i=0
  · subst i
    omega
  · have h1 := ν.rowLen_anti 1 i (by omega)
    omega

theorem frobSeparator_left {μ ν : YoungDiagram} (hμ : durfee μ ≤ 2)
    (hd : durfee μ ≤ durfee ν) {c : ℕ × ℕ} (hc : c ∈ μ.cells \ ν.cells) :
    frobSeparator μ ν (boxContent c) < 0 := by
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hc
  obtain ⟨i,j⟩ := c
  unfold frobSeparator
  rcases le_total i j with h|h
  · have ⟨ha,hb⟩ := frob_only_upper_left hμ hd h hm hn
    rw [show boxContent (i,j) = ((j-i:ℕ):ℚ) by simp [boxContent,Nat.cast_sub h]]
    exact mul_neg_of_neg_of_pos (frobWindow_neg ha hb)
      (frobWindow_nonpos _ _ (by simp))
  · have hx := frob_only_upper_left (μ:=μ.transpose) (ν:=ν.transpose)
      (by simpa using hμ) (by simpa using hd) h (by simpa using hm) (by simpa using hn)
    simp only [frobArm_transpose] at hx
    rw [show boxContent (i,j) = -((i-j:ℕ):ℚ) by simp [boxContent,Nat.cast_sub h],neg_neg]
    exact mul_neg_of_pos_of_neg (frobWindow_nonpos _ _ (by simp))
      (frobWindow_neg hx.1 hx.2)

theorem frobSeparator_right {μ ν : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ ν.cells \ μ.cells) :
    0 < frobSeparator μ ν (boxContent c) := by
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hc
  obtain ⟨i,j⟩ := c
  unfold frobSeparator
  rcases le_total i j with h|h
  · have he := frob_only_upper_right (μ:=μ) (ν:=ν) h hm hn
    rw [show boxContent (i,j) = ((j-i:ℕ):ℚ) by simp [boxContent,Nat.cast_sub h]]
    exact mul_pos (frobWindow_pos he) (frobWindow_nonpos _ _ (by simp))
  · have hx := frob_only_upper_right (μ:=μ.transpose) (ν:=ν.transpose)
      h (by simpa using hm) (by simpa using hn)
    simp only [frobArm_transpose] at hx
    rw [show boxContent (i,j) = -((i-j:ℕ):ℚ) by simp [boxContent,Nat.cast_sub h],neg_neg]
    exact mul_pos (frobWindow_nonpos _ _ (by simp)) (frobWindow_pos hx)

theorem frob_quartic_sum_eq {μ ν : YoungDiagram}
    (hn : μ.cells.card = ν.cells.card)
    (h1 : (∑ c ∈ μ.cells, boxContent c) = ∑ c ∈ ν.cells, boxContent c)
    (h2 : (∑ c ∈ μ.cells, (boxContent c)^2) = ∑ c ∈ ν.cells, (boxContent c)^2)
    (h3 : (∑ c ∈ μ.cells, (boxContent c)^3) = ∑ c ∈ ν.cells, (boxContent c)^3)
    (h4 : (∑ c ∈ μ.cells, (boxContent c)^4) = ∑ c ∈ ν.cells, (boxContent c)^4)
    (a b c d : ℚ) :
    (∑ z ∈ μ.cells,
       (boxContent z - a)*(boxContent z - b)*((-boxContent z - c)*(-boxContent z - d))) =
    (∑ z ∈ ν.cells,
       (boxContent z - a)*(boxContent z - b)*((-boxContent z - c)*(-boxContent z - d))) := by
  have he (x : ℚ) : (x-a)*(x-b)*((-x-c)*(-x-d)) =
      x^4 + (c+d-a-b)*x^3 + (a*b+c*d-(a+b)*(c+d))*x^2 +
      (a*b*(c+d)-c*d*(a+b))*x + a*b*c*d := by ring
  simp only [he, sum_add_distrib, ← mul_sum, sum_const, hn,h1,h2,h3,h4]

theorem frob_ordered_identical {μ ν : YoungDiagram} (hμ : durfee μ ≤ 2)
    (hd : durfee μ ≤ durfee ν)
    (hn : μ.cells.card = ν.cells.card)
    (h1 : (∑ c ∈ μ.cells, boxContent c) = ∑ c ∈ ν.cells, boxContent c)
    (h2 : (∑ c ∈ μ.cells, (boxContent c)^2) = ∑ c ∈ ν.cells, (boxContent c)^2)
    (h3 : (∑ c ∈ μ.cells, (boxContent c)^3) = ∑ c ∈ ν.cells, (boxContent c)^3)
    (h4 : (∑ c ∈ μ.cells, (boxContent c)^4) = ∑ c ∈ ν.cells, (boxContent c)^4) :
    μ = ν := by
  have he : (∑ c ∈ μ.cells, frobSeparator μ ν (boxContent c)) =
      ∑ c ∈ ν.cells, frobSeparator μ ν (boxContent c) := by
    unfold frobSeparator frobWindow
    exact frob_quartic_sum_eq hn h1 h2 h3 h4 _ _ _ _
  by_contra hne
  have hl : (μ.cells \ ν.cells).Nonempty :=
    sdiff_nonempty.mpr (fun hs => hne (YoungDiagram.ext (eq_of_subset_of_card_le hs hn.ge)))
  have hneg : (∑ c ∈ μ.cells \ ν.cells, frobSeparator μ ν (boxContent c)) < 0 :=
    Finset.sum_neg (fun _ hc => frobSeparator_left hμ hd hc) hl
  have hnon : (0:ℚ) ≤ ∑ c ∈ ν.cells \ μ.cells, frobSeparator μ ν (boxContent c) :=
    sum_nonneg (fun _ hc => (frobSeparator_right hc).le)
  rw [sum_sdiff_eq_sum_sdiff_iff.mpr he] at hneg
  exact (not_lt_of_ge hnon) hneg

/-- A Durfee-at-most-two diagram is characterized against *unrestricted*
competitors by the first five signed content moments, including size. -/
theorem frob_small_identical {μ ν : YoungDiagram} (hμ : durfee μ ≤ 2)
    (hn : μ.cells.card = ν.cells.card)
    (h1 : (∑ c ∈ μ.cells, boxContent c) = ∑ c ∈ ν.cells, boxContent c)
    (h2 : (∑ c ∈ μ.cells, (boxContent c)^2) = ∑ c ∈ ν.cells, (boxContent c)^2)
    (h3 : (∑ c ∈ μ.cells, (boxContent c)^3) = ∑ c ∈ ν.cells, (boxContent c)^3)
    (h4 : (∑ c ∈ μ.cells, (boxContent c)^4) = ∑ c ∈ ν.cells, (boxContent c)^4) :
    μ = ν := by
  rcases le_total (durfee μ) (durfee ν) with h|h
  · exact frob_ordered_identical hμ h hn h1 h2 h3 h4
  · exact (frob_ordered_identical (h.trans hμ) h hn.symm h1.symm h2.symm h3.symm h4.symm).symm

end YoungBand


end


/- Module TerminalRecoveryCore -/
section
open scoped BigOperators
open Finset YoungDiagram
namespace YoungBand.TerminalCore

def terminalFlip (r : List ℕ) : List ℕ :=
  (List.range (rowEntry r 0)).map fun j =>
    ((range r.length).filter (fun i => j < rowEntry r i)).card

theorem terminalFlip_actual (μ : YoungDiagram) :
    terminalFlip μ.rowLens = μ.transpose.rowLens := by
  rw [terminalFlip,rowEntry_actual,YoungDiagram.length_rowLens,
      show μ.transpose.rowLens = (List.range (μ.transpose.colLen 0)).map μ.transpose.rowLen from rfl,
      YoungDiagram.colLen_transpose]
  apply congrArg (fun f : ℕ → ℕ => (List.range (μ.rowLen 0)).map f)
  funext j
  have h : (range (μ.colLen 0)).filter (fun i => j < μ.rowLen i) = range (μ.colLen j) := by
    ext i
    rw [mem_filter,mem_range,mem_range,← mem_iff_lt_rowLen,mem_iff_lt_colLen]
    exact and_iff_right_of_imp (fun x => x.trans_le (μ.colLen_anti 0 j (by omega)))
  rw [h,card_range,YoungDiagram.rowLen_transpose]

theorem terminal_rows_inj {μ ν : YoungDiagram} (h : μ.rowLens = ν.rowLens) : μ = ν := by
  apply YoungDiagram.equivListRowLens.injective
  exact Subtype.ext h

def terminalMatch (r s : List ℕ) : Bool :=
  if rowPower r 2 == rowPower s 2 && (rowPower r 1)^2 == (rowPower s 1)^2 then
    r == s || r == terminalFlip s
  else true

def terminalSeparated (n : ℕ) : Bool :=
  (terminalRows n).all (fun r => (terminalRows n).all (terminalMatch r))

theorem terminalSeparated_upto10 :
    (List.range 11).all terminalSeparated = true := by decide +kernel

theorem terminalShape_of_separated {μ ν : YoungDiagram}
    (hc : terminalSeparated μ.cells.card = true)
    (hn : μ.cells.card = ν.cells.card)
    (h2 : (∑ c ∈ μ.cells,(boxContent c)^2) = (∑ c ∈ ν.cells,(boxContent c)^2))
    (h1 : |∑ c ∈ μ.cells,boxContent c| = |∑ c ∈ ν.cells,boxContent c|) :
    μ = ν ∨ μ = ν.transpose := by
  have hC : rowPower μ.rowLens 2 = rowPower ν.rowLens 2 := by
    apply (Int.cast_inj (α := ℚ)).mp
    simpa only [rowPower_actual] using
      ((rowPower_actual μ 2).trans (h2.trans (rowPower_actual ν 2).symm))
  have hJ : (rowPower μ.rowLens 1)^2 = (rowPower ν.rowLens 1)^2 := by
    apply (Int.cast_inj (α := ℚ)).mp
    simp only [Int.cast_pow,rowPower_actual,pow_one]
    exact (sq_eq_sq_iff_abs_eq_abs _ _).mpr h1
  have hm := List.all_eq_true.mp hc _ (terminal_row_mem μ)
  rw [hn] at hm
  have ht := List.all_eq_true.mp hm _ (terminal_row_mem ν)
  simp only [terminalMatch,hC,hJ,beq_self_eq_true,Bool.and_self,if_true,
    Bool.or_eq_true,beq_iff_eq,terminalFlip_actual] at ht
  exact ht.imp terminal_rows_inj terminal_rows_inj

theorem deletion_shape_upto10 {μ ν : YoungDiagram} (h : μ.cells.card ≤ 10)
    (hn : μ.cells.card = ν.cells.card)
    (hs : ∀ k, (publishedDeletions μ k).ncard = (publishedDeletions ν k).ncard) :
    μ = ν ∨ μ = ν.transpose := by
  obtain ⟨h2,h1⟩ := deletion_profile_content_any_size hn hs
  exact terminalShape_of_separated
    (List.all_eq_true.mp terminalSeparated_upto10 _ (List.mem_range.mpr (by omega))) hn h2 h1

end YoungBand.TerminalCore

end


/- Module RankTwoOuterCore -/
section
open scoped BigOperators

namespace YoungBand

theorem rankTwo_oriented_separate
    (hOne : ∀ {x y : YoungDiagram}, durfee x ≤ 1 → x.cells.card = y.cells.card →
      boxPow x 1 = boxPow y 1 → boxPow x 2 = boxPow y 2 → x = y)
    (hReflect : ∀ {x y : YoungDiagram}, durfee x = 2 → 10 ≤ x.cells.card →
      x.cells.card = y.cells.card →
      (∀ j, (publishedDeletions x j).ncard = (publishedDeletions y j).ncard) →
      boxPow x 1 = boxPow y 1 → boxPow x 1 ≠ 0 → boxPow x 3 < boxPow y 3 → False)
    {μ ν : YoungDiagram} (hd : durfee μ ≤ 2) (ha : 10 ≤ μ.cells.card)
    (hn : μ.cells.card = ν.cells.card)
    (hs : ∀ j, (publishedDeletions μ j).ncard = (publishedDeletions ν j).ncard)
    (hJ : boxPow μ 1 = boxPow ν 1) :
    ν = μ ∨ ν = μ.transpose := by
  have h2 : boxPow μ 2 = boxPow ν 2 := (deletion_profile_content_any_size hn hs).1
  have h4 : boxPow μ 4 = boxPow ν 4 := deletion_profile_fourth hn hs
  have qSmall {x y : YoungDiagram} (hd' : durfee x ≤ 2)
      (hn' : x.cells.card = y.cells.card) (e1 : boxPow x 1 = boxPow y 1)
      (e2 : boxPow x 2 = boxPow y 2) (e3 : boxPow x 3 = boxPow y 3)
      (e4 : boxPow x 4 = boxPow y 4) : x = y :=
    frob_small_identical hd' hn' (by simpa only [boxPow,pow_one] using e1) e2 e3 e4
  by_cases hd1 : durfee μ ≤ 1
  · exact Or.inl (hOne hd1 hn hJ h2).symm
  have he : durfee μ = 2 := by omega
  have hbranch := (deletion_profile_early_branch hn hs hJ h4).2
  rcases hbranch with heq | ⟨href, _⟩
  · have h3 : boxPow μ 3 = boxPow ν 3 := by linarith
    exact Or.inl (qSmall hd hn hJ h2 h3 h4).symm
  by_cases hJ0 : boxPow μ 1 = 0
  · have h3 : boxPow μ 3 = boxPow ν.transpose 3 := by
      rw [young_boxPow_transpose]
      rw [hJ0,mul_zero] at href
      norm_num at *
      linarith
    have h1t : boxPow μ 1 = boxPow ν.transpose 1 := by
      rw [young_boxPow_transpose,← hJ,hJ0,mul_zero]
    have h2t : boxPow μ 2 = boxPow ν.transpose 2 := by
      rw [young_boxPow_transpose]
      simpa using h2
    have h4t : boxPow μ 4 = boxPow ν.transpose 4 := by
      rw [young_boxPow_transpose]
      norm_num; exact h4
    exact Or.inr (YoungDiagram.transpose_eq_iff_eq_transpose.mp
      (qSmall hd (by simpa only [young_card_transpose] using hn) h1t h2t h3 h4t).symm)
  rcases lt_trichotomy (boxPow μ 3) (boxPow ν 3) with hlt | hEq | hgt
  · exact (hReflect he ha hn hs hJ hJ0 hlt).elim
  · exact Or.inl (qSmall hd hn hJ h2 hEq h4).symm
  · have hlt' : boxPow μ.transpose 3 < boxPow ν.transpose 3 := by
      simp only [young_boxPow_transpose]
      norm_num
      linarith
    have hJ' : boxPow μ.transpose 1 = boxPow ν.transpose 1 := by
      simp only [young_boxPow_transpose,hJ]
    have hJ0' : boxPow μ.transpose 1 ≠ 0 := by
      rw [young_boxPow_transpose]
      norm_num
      exact hJ0
    exact (hReflect (by simpa only [durfee_transpose] using he)
      (by simpa only [young_card_transpose] using ha)
      (by simpa only [young_card_transpose] using hn)
      (fun j => by simpa only [publishedDeletions_transpose] using hs j)
      hJ' hJ0' hlt').elim

theorem rankTwo_deletion_reduce
    (hOne : ∀ {x y : YoungDiagram}, durfee x ≤ 1 → x.cells.card = y.cells.card →
      boxPow x 1 = boxPow y 1 → boxPow x 2 = boxPow y 2 → x = y)
    (hReflect : ∀ {x y : YoungDiagram}, durfee x = 2 → 10 ≤ x.cells.card →
      x.cells.card = y.cells.card →
      (∀ j, (publishedDeletions x j).ncard = (publishedDeletions y j).ncard) →
      boxPow x 1 = boxPow y 1 → boxPow x 1 ≠ 0 → boxPow x 3 < boxPow y 3 → False)
    {μ ν : YoungDiagram} (hd : durfee μ ≤ 2)
    (hn : μ.cells.card = ν.cells.card)
    (hs : ∀ k, (publishedDeletions μ k).ncard = (publishedDeletions ν k).ncard) :
    ν = μ ∨ ν = μ.transpose := by
  by_cases hS : μ.cells.card ≤ 10
  · rcases TerminalCore.deletion_shape_upto10 hS hn hs with h|h
    · exact Or.inl h.symm
    · exact Or.inr (YoungDiagram.transpose_eq_iff_eq_transpose.mpr h).symm
  have ha : 10 ≤ μ.cells.card := by omega
  have habs : |boxPow μ 1| = |boxPow ν 1| := by
    simpa only [boxPow,pow_one] using (deletion_profile_content_any_size hn hs).2
  have hsq := (sq_eq_sq_iff_abs_eq_abs _ _).mpr habs
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact rankTwo_oriented_separate @hOne @hReflect hd ha hn hs h
  · have h' : boxPow μ 1 = boxPow ν.transpose 1 := by
      rw [young_boxPow_transpose]
      simpa using h
    have hn' : μ.cells.card = ν.transpose.cells.card := by simpa only [young_card_transpose] using hn
    have hs' (k : ℕ) : (publishedDeletions μ k).ncard = (publishedDeletions ν.transpose k).ncard :=
      (hs k).trans (publishedDeletions_transpose ν k).symm
    rcases rankTwo_oriented_separate @hOne @hReflect hd ha hn' hs' h' with eq|eq
    · exact Or.inr (YoungDiagram.transpose_eq_iff_eq_transpose.mp eq)
    · exact Or.inl (YoungDiagram.transpose_eq_iff.mp eq)

end YoungBand

end


/- Module RankTwoResidue -/
section
open scoped BigOperators
namespace YoungBand

def fifthResiduePoly (x : ℤ) : ℤ := x^5-5*x^3+4*x

theorem fifthResidue_dvd (x : ℤ) : (120:ℤ) ∣ fifthResiduePoly x := by
  let y := x%120
  have hy : y ≡ x [ZMOD 120] := Int.mod_modEq ..
  have h : fifthResiduePoly y ≡ fifthResiduePoly x [ZMOD 120] :=
    ((hy.pow 5).sub ((Int.ModEq.refl 5).mul (hy.pow 3))).add
      ((Int.ModEq.refl 4).mul hy)
  have hmin : 0 ≤ y := Int.emod_nonneg _ (by decide)
  have hmax : y < 120 := Int.emod_lt_of_pos _ (by decide)
  let i : Fin 120 := ⟨y.toNat, by omega⟩
  have hi : (i.val:ℤ)=y := Int.toNat_of_nonneg hmin
  have hfin : ∀ i : Fin 120, fifthResiduePoly (i.val:ℤ)%120=0 := by decide
  have hz : fifthResiduePoly y ≡ 0 [ZMOD 120] := by
    have hk := hfin i
    rw [hi] at hk
    exact hk
  exact Int.modEq_zero_iff_dvd.mp (h.symm.trans hz)

def intMoment {ι : Type*} (S : Finset ι) (u : ι → ℤ) (k : ℕ) : ℤ := ∑ i ∈ S,u i^k

theorem fifthResidue_cells {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (u : ι → ℤ) (v : κ → ℤ) (h1 : intMoment S u 1 = intMoment T v 1)
    (δ ℓ : ℤ) (hδ : δ = intMoment T v 3 - intMoment S u 3)
    (hℓ : (ℓ-75)*δ = 90*(intMoment T v 5 - intMoment S u 5)) :
    (10800:ℤ) ∣ (ℓ-525)*δ := by
  have hT : (120:ℤ) ∣ ∑ i ∈ T,fifthResiduePoly (v i) :=
    Finset.dvd_sum fun i _ => fifthResidue_dvd (v i)
  have hS : (120:ℤ) ∣ ∑ i ∈ S,fifthResiduePoly (u i) :=
    Finset.dvd_sum fun i _ => fifthResidue_dvd (u i)
  obtain ⟨c,hc⟩ := dvd_sub hT hS
  have he : ∑ i ∈ T,fifthResiduePoly (v i) - ∑ i ∈ S,fifthResiduePoly (u i) =
      intMoment T v 5 - intMoment S u 5 - 5*δ := by
    rw [hδ]
    simp only [fifthResiduePoly,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
    unfold intMoment at *
    simp only [pow_one] at h1
    rw [h1]
    ring
  rw [he] at hc
  refine ⟨c,?_⟩
  calc
    (ℓ-525)*δ = (ℓ-75)*δ-450*δ := by ring
    _ = 90*(intMoment T v 5 - intMoment S u 5 - 5*δ) := by rw [hℓ]; ring
    _ = 10800*c := by rw [hc]; ring

end YoungBand

end


/- Module RankTwoEnumerate -/
section
namespace YoungBand
abbrev RankTwoSig := ℤ × ℤ × ℤ

def triZ (a : ℤ) : ℤ := a*(a+1)/2
def side2 (a b : ℤ) : RankTwoSig :=
  (triZ a+triZ b,(triZ a*(2*a+1)+triZ b*(2*b+1))/3,triZ a^2+triZ b^2)

def rankTwoScreen (n A a c : ℕ) : Option RankTwoSig := Id.run do
  let b : ℤ := (A:ℤ)-a-1
  let B : ℤ := (n:ℤ)-A
  let d : ℤ := B-c-1
  let (j1,q1,r1) := side2 a b
  let (j2,q2,r2) := side2 c d
  let J := j1-j2
  let q := q1+q2
  let δ := (4*(n:ℤ)+82)*J-2*(r1-r2)
  if J=0 || δ≤0 then return none
  let ell := -6*q+3*(n:ℤ)^2+265*n+15741
  if (ell-525)*δ%10800 ≠ 0 then return none
  let u := (2*(a:ℤ)+1)*(2*b+1)
  let v := (2*(c:ℤ)+1)*(2*d+1)
  let P := ((a:ℤ)+c+1)*((a:ℤ)+d+1)*(b+c+1)*(b+d+1)
  let b2 := (n:ℤ)^2+2*J
  let c2 := (n:ℤ)^2-2*J
  if (n:ℤ)*δ≤((A:ℤ)-B)*P then return none
  if (4*(A:ℤ)^2-u)*P<2*c2*δ || u*P<2*b2*δ then return none
  if 180*c2*δ+(4*ell-360*(A:ℤ)^2+90*(u+v))*P<0 then return none
  if 180*b2*δ+(360*B^2-90*(u+v)-4*ell)*P<0 then return none
  return some (J,q,r1-r2+δ)

def rankTwoSideIndices (A : ℕ) : List ℕ :=
  List.range' ((A+1)/2) (A-(A+1)/2)

def rankTwoEnumerate (n : ℕ) : List RankTwoSig :=
  (List.range' 2 (n-3)).flatMap fun A =>
    (rankTwoSideIndices A).flatMap fun a =>
      (rankTwoSideIndices (n-A)).filterMap (rankTwoScreen n A a)

def rankTwoExpected : ℕ → List RankTwoSig
  | 32 => [((-60),1108,(-5490))]
  | 36 => [((-216),2274,(-23436)),((-90),1590,(-7020)),((-25),1435,(-1725)),((-18),2274,(-666))]
  | 38 => [((-105),1703,(-10395))]
  | 39 => [((-163),2211,(-17247))]
  | 40 => [((-162),2036,(-19386)),((-25),2355,5075)]
  | 42 => [((-45),1693,(-5265))]
  | 43 => [((-135),2797,(-15795)),((-145),2297,(-15715))]
  | 44 => [((-174),2514,(-20988)),((-144),2514,(-12798)),((-102),2586,(-6408)),((-90),2514,(-3348))]
  | 45 => [((-144),2586,(-16398)),((-125),3115,(-13275)),((-90),2730,(-10440))]
  | 46 => [((-113),2959,(-4661)),((-73),3159,1199),((-27),2235,(-2241))]
  | 47 => [((-105),2423,(-13365))]
  | 48 => [((-125),2937,(-11625)),((-100),2712,(-10200)),((-90),2912,(-10530)),((-72),3608,(-3816))]
  | 49 => [((-108),2936,(-12312))]
  | 50 => [((-225),3625,(-23625)),((-225),3725,(-22275)),((-192),3586,(-20916)),((-150),3250,(-15750)),((-150),3850,(-10350)),((-141),4021,(-10431)),((-84),3586,(-10548)),((-75),2725,(-9225)),((-81),2893,(-7371)),((-75),3025,(-7875)),((-75),3325,(-6525))]
  | 51 => [((-167),3389,(-17649)),((-117),3289,(-11349))]
  | 52 => [((-180),4378,(-19620)),((-100),3338,(-11800)),((-90),3598,(-4140))]
  | 53 => [((-195),3927,(-20565)),((-150),4782,(-20700))]
  | 54 => [((-135),3627,(-14715)),((-153),4311,(-5247)),((-135),4707,(-6615))]
  | 55 => [((-225),4635,(-21825)),((-211),5011,(-20251)),((-184),4276,(-14824)),((-175),4135,(-18325)),((-121),4411,143)]
  | 56 => [((-252),4844,(-21924)),((-252),5012,(-19656)),((-228),5300,(-21384)),((-168),5292,(-6804)),((-132),4244,(-14904))]
  | 57 => [((-270),5168,(-22680)),((-180),5492,(-19800)),((-180),4628,(-17640))]
  | 58 => [((-155),4893,(-7595)),((-135),4793,(-14445))]
  | 60 => [((-225),5845,(-6525)),((-175),6095,(-20475))]
  | 63 => [((-225),6423,(-17505)),((-225),6927,(-11925)),((-216),6360,(-6372))]
  | 65 => [((-234),7436,5616)]
  | 66 => [((-243),7829,(-15021)),((-225),6965,(-15075))]
  | 70 => [((-305),8975,(-10655))]
  | 71 => [((-321),9759,(-8091))]
  | 72 => [((-360),9588,(-7380)),((-340),10108,(-10320)),((-290),9028,(-6330))]
  | 76 => [((-378),11114,(-216))]
  | _ => []


def rankTwoEnumerateSplit (n A : ℕ) : List RankTwoSig :=
    (rankTwoSideIndices A).flatMap fun a =>
      (rankTwoSideIndices (n-A)).filterMap (rankTwoScreen n A a)

set_option maxHeartbeats 0 in
theorem rankTwoEnumExample : rankTwoEnumerateSplit 107 53 = [] := by decide +kernel
end YoungBand

end


/- Module RankTwoFrontier -/
section
namespace YoungBand

def rankTwoDetPair (n A a c : ℕ) (swap : Bool) : ℤ × ℤ := Id.run do
  let B : ℕ := n-A
  let b : ℤ := (A:ℤ)-a-1
  let d : ℤ := (B:ℤ)-c-1
  let (j1,q1,r1) := side2 a b
  let (j2,q2,r2) := side2 c d
  let J := j1-j2
  let C := q1+q2
  let δ := (4*(n:ℤ)+82)*J-2*(r1-r2)
  let ell := -6*C+3*(n:ℤ)^2+265*n+15741
  let (E,u,J,δ) := if swap then
    (B,(2*(c:ℤ)+1)*(2*d+1),-J,-δ) else
    (A,(2*(a:ℤ)+1)*(2*b+1),J,δ)
  let h2 := 2*(n:ℤ)^2+4*J
  let h3 := 2*(E:ℤ)*h2-2*n*u
  let h4 := 2*(E:ℤ)*h3-u*h2
  let h5 := 2*(E:ℤ)*h4-u*h3
  let h6 := 2*(E:ℤ)*h5-u*h4
  let h4' := h4+16*δ
  let h5' := h5+32*n*δ
  let h6' := 90*(h6+16*h2*δ)+64*ell*δ
  return (h4'^2-h3*h5',
    90*(h4'^3-2*h3*h4'*h5'+h2*h5'^2)+(h3^2-h2*h4')*h6')

abbrev RankTwoRow := ℕ × ℕ × ℕ × ℕ

def rankTwoFrontierMalformed (r : RankTwoRow) : Bool :=
  let (n,A,a,c) := r
  let (p,q) := rankTwoDetPair n A a c false
  let (_,r) := rankTwoDetPair n A a c true
  decide (p<0 ∨ q<0 ∨ r<0)

def rankTwoFrontierChecked : List RankTwoRow :=
    [(32,13,8,13),
    (36,6,3,15),
    (36,14,8,15),
    (36,17,11,13),
    (36,17,14,15),
    (38,14,8,15),
    (39,11,8,16),
    (40,12,6,15),
    (40,21,12,16),
    (42,19,10,13),
    (43,14,12,16),
    (43,15,8,16),
    (44,14,8,15),
    (44,16,8,17),
    (44,18,11,17),
    (44,19,10,17),
    (45,16,10,16),
    (45,16,13,17),
    (45,18,13,16),
    (46,19,11,18),
    (46,21,13,18),
    (46,22,12,14),
    (47,19,10,14),
    (48,19,11,17),
    (48,20,11,16),
    (48,20,13,16),
    (48,21,15,18),
    (49,20,12,16),
    (50,16,8,17),
    (50,16,9,18),
    (50,17,11,17),
    (50,19,11,17),
    (50,19,13,19),
    (50,19,14,19),
    (50,21,15,17),
    (50,22,11,14),
    (50,22,11,16),
    (50,22,13,16),
    (50,22,14,17),
    (51,19,10,17),
    (51,21,12,17),
    (52,18,14,18),
    (52,22,13,16),
    (52,23,13,18),
    (53,19,11,17),
    (53,19,16,17),
    (54,22,11,16),
    (54,22,12,20),
    (54,22,15,20),
    (55,19,12,18),
    (55,19,14,19),
    (55,21,11,19),
    (55,21,12,17),
    (55,24,12,20),
    (56,19,10,19),
    (56,19,11,20),
    (56,19,14,19),
    (56,22,15,21),
    (56,23,14,17),
    (57,19,10,19),
    (57,21,16,19),
    (57,22,13,18),
    (58,24,13,20),
    (58,24,15,18),
    (60,23,12,22),
    (60,23,17,19),
    (63,24,15,20),
    (63,24,16,22),
    (63,25,13,22),
    (65,26,14,24),
    (66,25,17,22),
    (66,26,15,20),
    (70,26,16,23),
    (71,26,17,24),
    (72,26,13,23),
    (72,26,17,23),
    (72,28,14,23),
    (76,28,15,24)]

set_option maxHeartbeats 0 in
theorem rankTwoFrontierRejected :
    rankTwoFrontierChecked.all rankTwoFrontierMalformed = true := by decide +kernel

end YoungBand

end


/- Module RankTwoCoverage -/
section
namespace YoungBand

/-- The side list contains exactly the larger length of a strictly decreasing
pair with shifted sum A. The endpoint b=0 is included. -/
theorem rankTwoSideIndices_iff {A a : ℕ} :
    a ∈ rankTwoSideIndices A ↔ ∃ b : ℕ, b < a ∧ A = a+b+1 := by
  rw [rankTwoSideIndices, List.mem_range'_1]
  constructor
  · intro h
    exact ⟨A-a-1, by omega, by omega⟩
  · rintro ⟨b,hb,he⟩
    omega

theorem rankTwoSplitIndices_iff {n A : ℕ} :
    A ∈ List.range' 2 (n-3) ↔ 2 ≤ A ∧ A+2 ≤ n := by
  rw [List.mem_range'_1]
  omega

/-- A legal input at fixed n, without a computational size cutoff. -/
def RankTwoIndices (n A a c : ℕ) : Prop :=
  A ∈ List.range' 2 (n-3) ∧ a ∈ rankTwoSideIndices A ∧
    c ∈ rankTwoSideIndices (n-A)

theorem rankTwoIndices_iff {n A a c : ℕ} :
    RankTwoIndices n A a c ↔
      ∃ b d : ℕ, b < a ∧ d < c ∧ A = a+b+1 ∧ n = a+b+c+d+2 := by
  rw [RankTwoIndices, rankTwoSplitIndices_iff, rankTwoSideIndices_iff,
    rankTwoSideIndices_iff]
  constructor
  · rintro ⟨hA, ⟨b,hb,he⟩, ⟨d,hd,hf⟩⟩
    exact ⟨b,d,hb,hd,he,by omega⟩
  · rintro ⟨b,d,hb,hd,he,hf⟩
    exact ⟨by omega, ⟨b,hb,he⟩, ⟨d,hd,by omega⟩⟩

theorem rankTwoIndices_nat {n A a b c d : ℕ} (hab : b < a) (hcd : d < c)
    (hA : A = a+b+1) (hn : n = a+b+c+d+2) : RankTwoIndices n A a c :=
  rankTwoIndices_iff.mpr ⟨b,d,hab,hcd,hA,hn⟩

theorem rankTwoIndices_int {n A a b c d : ℤ} (hb : 0 ≤ b) (hab : b < a)
    (hd : 0 ≤ d) (hcd : d < c) (hA : A = a+b+1) (hn : n = a+b+c+d+2) :
    RankTwoIndices n.toNat A.toNat a.toNat c.toNat := by
  exact rankTwoIndices_nat (b := b.toNat) (d := d.toNat) (by omega) (by omega)
    (by omega) (by omega)

/-- The integer quantities reconstructed by the executable screen are the
original lengths; parameter conversion discards no information. -/
theorem rankTwoInputs_cast {n A a b c d : ℤ} (hb : 0 ≤ b) (hab : b < a)
    (hd : 0 ≤ d) (hcd : d < c) (hA : A = a+b+1) (hn : n = a+b+c+d+2) :
    (n.toNat : ℤ) = n ∧ (A.toNat : ℤ) = A ∧ (a.toNat : ℤ) = a ∧
    (c.toNat : ℤ) = c ∧ (A.toNat : ℤ)-a.toNat-1 = b ∧
    (n.toNat : ℤ)-A.toNat = c+d+1 ∧ (n.toNat : ℤ)-A.toNat-c.toNat-1 = d ∧
    ((n.toNat-A.toNat : ℕ) : ℤ) = c+d+1 := by
  omega

theorem rankTwoEnumerateSplit_iff {n A : ℕ} {s : RankTwoSig} :
    s ∈ rankTwoEnumerateSplit n A ↔
      ∃ a ∈ rankTwoSideIndices A, ∃ c ∈ rankTwoSideIndices (n-A),
        rankTwoScreen n A a c = some s := by
  simp only [rankTwoEnumerateSplit, List.mem_flatMap, List.mem_filterMap]

theorem rankTwoEnumerate_iff {n : ℕ} {s : RankTwoSig} :
    s ∈ rankTwoEnumerate n ↔
      ∃ A a c : ℕ, RankTwoIndices n A a c ∧ rankTwoScreen n A a c = some s := by
  simp only [rankTwoEnumerate, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨A,hA,a,ha,c,hc,hs⟩
    exact ⟨A,a,c,⟨hA,ha,hc⟩,hs⟩
  · rintro ⟨A,a,c,⟨hA,ha,hc⟩,hs⟩
    exact ⟨A,hA,a,ha,c,hc,hs⟩

theorem rankTwoScreen_mem {n A a c : ℕ} {s : RankTwoSig}
    (hi : RankTwoIndices n A a c) (hs : rankTwoScreen n A a c = some s) :
    s ∈ rankTwoEnumerateSplit n A ∧ s ∈ rankTwoEnumerate n :=
  ⟨rankTwoEnumerateSplit_iff.mpr ⟨a,hi.2.1,c,hi.2.2,hs⟩,
   rankTwoEnumerate_iff.mpr ⟨A,a,c,hi,hs⟩⟩

theorem rankTwoScreen_mem_int {n A a b c d : ℤ} {s : RankTwoSig}
    (hb : 0 ≤ b) (hab : b < a) (hd : 0 ≤ d) (hcd : d < c)
    (hA : A = a+b+1) (hn : n = a+b+c+d+2)
    (hs : rankTwoScreen n.toNat A.toNat a.toNat c.toNat = some s) :
    s ∈ rankTwoEnumerateSplit n.toNat A.toNat ∧ s ∈ rankTwoEnumerate n.toNat :=
  rankTwoScreen_mem (rankTwoIndices_int hb hab hd hcd hA hn) hs

/-- Coordinate-preserving version. It does not assume that signatures are
injective in the input: a successful screen retains its original row. -/
def rankTwoRowsSplit (n A : ℕ) : List RankTwoRow :=
  (rankTwoSideIndices A).flatMap fun a =>
    (rankTwoSideIndices (n-A)).filterMap fun c =>
      (rankTwoScreen n A a c).map (fun _ => (n,A,a,c))

theorem rankTwoRowsSplit_iff {n A : ℕ} {r : RankTwoRow} :
    r ∈ rankTwoRowsSplit n A ↔
      ∃ a ∈ rankTwoSideIndices A, ∃ c ∈ rankTwoSideIndices (n-A),
        ∃ s, rankTwoScreen n A a c = some s ∧ (n,A,a,c) = r := by
  simp only [rankTwoRowsSplit, List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff]

theorem rankTwoScreen_row {n A a c : ℕ} {s : RankTwoSig}
    (hi : RankTwoIndices n A a c) (hs : rankTwoScreen n A a c = some s) :
    (n,A,a,c) ∈ rankTwoRowsSplit n A :=
  rankTwoRowsSplit_iff.mpr ⟨a,hi.2.1,c,hi.2.2,s,hs,rfl⟩

theorem rankTwoRowsSplit_empty_iff {n A : ℕ} :
    rankTwoRowsSplit n A = [] ↔ rankTwoEnumerateSplit n A = [] := by
  constructor
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro s hs
    obtain ⟨a,ha,c,hc,he⟩ := rankTwoEnumerateSplit_iff.mp hs
    have hm : (n,A,a,c) ∈ rankTwoRowsSplit n A :=
      rankTwoRowsSplit_iff.mpr ⟨a,ha,c,hc,s,he,rfl⟩
    rw [h] at hm
    contradiction
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    obtain ⟨a,ha,c,hc,s,he,_⟩ := rankTwoRowsSplit_iff.mp hr
    have hm : s ∈ rankTwoEnumerateSplit n A :=
      rankTwoEnumerateSplit_iff.mpr ⟨a,ha,c,hc,he⟩
    rw [h] at hm
    contradiction

/-- The still finite computational obligation. Empty splits can use the
signature-only empty certificate by rankTwoRowsSplit_empty_iff. -/
def RankTwoSplitCoverage : Prop :=
  ∀ n ∈ List.range' 4 104, ∀ A ∈ List.range' 2 (n-3),
    rankTwoRowsSplit n A ⊆ rankTwoFrontierChecked

theorem rankTwoScreen_malformed (cover : RankTwoSplitCoverage)
    {n A a c : ℕ} {s : RankTwoSig} (hn : n ≤ 107)
    (hi : RankTwoIndices n A a c) (hs : rankTwoScreen n A a c = some s) :
    rankTwoFrontierMalformed (n,A,a,c) = true := by
  have hsize := rankTwoSplitIndices_iff.mp hi.1
  have hr : n ∈ List.range' 4 104 := List.mem_range'_1.mpr (by omega)
  exact List.all_eq_true.mp rankTwoFrontierRejected _
    (cover n hr A hi.1 (rankTwoScreen_row hi hs))

theorem rankTwoScreen_malformed_int (cover : RankTwoSplitCoverage)
    {n A a b c d : ℤ} {s : RankTwoSig} (hb : 0 ≤ b) (hab : b < a)
    (hd : 0 ≤ d) (hcd : d < c) (hA : A = a+b+1) (hn : n = a+b+c+d+2)
    (hle : n ≤ 107)
    (hs : rankTwoScreen n.toNat A.toNat a.toNat c.toNat = some s) :
    rankTwoFrontierMalformed (n.toNat,A.toNat,a.toNat,c.toNat) = true :=
  rankTwoScreen_malformed cover (by omega) (rankTwoIndices_int hb hab hd hcd hA hn) hs

end YoungBand

end


/- Module RankTwoWeakScreen -/
section
namespace YoungBand

/-- The four Schur bounds, with u=4U, v=4V, E=90ℓ, and no s333 test. -/
structure RankTwoTestsZ (n A B J δ E u v P : ℤ) : Prop where
  nzero : J ≠ 0
  pos : 0 < δ
  residue : (10800:ℤ) ∣ (E-525)*δ
  shape42 : 2*(n^2-2*J)*δ ≤ (4*A^2-u)*P
  shape33 : 2*(n^2+2*J)*δ ≤ u*P
  shape433 : 0 ≤ 180*(n^2-2*J)*δ+(4*E-360*A^2+90*(u+v))*P
  shape533 : 0 ≤ 180*(n^2+2*J)*δ+(360*B^2-90*(u+v)-4*E)*P

/-- An executable screen that intentionally does not require strict positivity of s333. -/
def rankTwoWeakTest (n A B J q R δ E u v P : ℤ) : Option RankTwoSig := Id.run do
  if J=0 || δ≤0 then return none
  if (E-525)*δ%10800 ≠ 0 then return none
  let b2 := n^2+2*J
  let c2 := n^2-2*J
  if (4*A^2-u)*P<2*c2*δ || u*P<2*b2*δ then return none
  if 180*c2*δ+(4*E-360*A^2+90*(u+v))*P<0 then return none
  if 180*b2*δ+(360*B^2-90*(u+v)-4*E)*P<0 then return none
  return some (J,q,R+δ)

def rankTwoJ (a b c d : ℤ) := (side2 a b).1-(side2 c d).1
def rankTwoC2 (a b c d : ℤ) := (side2 a b).2.1+(side2 c d).2.1
def rankTwoC3 (a b c d : ℤ) := (side2 a b).2.2-(side2 c d).2.2
def rankTwoDelta (n J R : ℤ) := (4*n+82)*J-2*R
def rankTwoEll90 (n q : ℤ) := -6*q+3*n^2+265*n+15741
def rankTwoProd4 (a b : ℤ) := (2*a+1)*(2*b+1)
def rankTwoCrossZ (a b c d : ℤ) := (a+c+1)*(a+d+1)*(b+c+1)*(b+d+1)

def rankTwoWeakScreen (n A a c : ℕ) : Option RankTwoSig :=
  let b : ℤ := (A:ℤ)-a-1
  let B : ℤ := (n:ℤ)-A
  let d : ℤ := B-c-1
  let J := rankTwoJ a b c d
  let q := rankTwoC2 a b c d
  let R := rankTwoC3 a b c d
  rankTwoWeakTest n A B J q R (rankTwoDelta n J R) (rankTwoEll90 n q)
    (rankTwoProd4 a b) (rankTwoProd4 c d) (rankTwoCrossZ a b c d)

theorem rankTwoWeakTest_accept {n A B J q R δ E u v P : ℤ}
    (h : RankTwoTestsZ n A B J δ E u v P) :
    rankTwoWeakTest n A B J q R δ E u v P = some (J,q,R+δ) := by
  have h₀ := Int.emod_eq_zero_of_dvd h.residue
  have h₁ := not_le.mpr h.pos
  have h₂ := not_lt.mpr h.shape42
  have h₃ := not_lt.mpr h.shape33
  have h₄ := not_lt.mpr h.shape433
  have h₅ := not_lt.mpr h.shape533
  simp [rankTwoWeakTest,h.nzero,h₀,h₁,h₂,h₃,h₄,h₅]

theorem rankTwoWeakScreen_accept {n A a b c d J q R δ E u v P : ℤ}
    (hb : 0 ≤ b) (hab : b < a) (hd : 0 ≤ d) (hcd : d < c)
    (hA : A = a+b+1) (hn : n = a+b+c+d+2)
    (hJ : J = rankTwoJ a b c d) (hq : q = rankTwoC2 a b c d)
    (hR : R = rankTwoC3 a b c d) (hδ : δ = rankTwoDelta n J R)
    (hE : E = rankTwoEll90 n q) (hu : u = rankTwoProd4 a b)
    (hv : v = rankTwoProd4 c d) (hP : P = rankTwoCrossZ a b c d)
    (tests : RankTwoTestsZ n A (c+d+1) J δ E u v P) :
    rankTwoWeakScreen n.toNat A.toNat a.toNat c.toNat = some (J,q,R+δ) := by
  obtain ⟨hn',hA',ha',hc',hb',hB',hd',_⟩ := rankTwoInputs_cast hb hab hd hcd hA hn
  dsimp only [rankTwoWeakScreen]
  rw [hb', hd', hB', hn', hA', ha', hc', ← hJ, ← hq, ← hR, ← hδ, ← hE, ← hu, ← hv, ← hP]
  exact rankTwoWeakTest_accept tests

/-- Keep coordinates in the finite certificate; signatures need not be injective. -/
def rankTwoWeakRowsSplit (n A : ℕ) : List RankTwoRow :=
  (rankTwoSideIndices A).flatMap fun a =>
    (rankTwoSideIndices (n-A)).filterMap fun c =>
      (rankTwoWeakScreen n A a c).map (fun _ => (n,A,a,c))

theorem rankTwoWeakScreen_row {n A a c : ℕ} {s : RankTwoSig}
    (hi : RankTwoIndices n A a c) (hs : rankTwoWeakScreen n A a c = some s) :
    (n,A,a,c) ∈ rankTwoWeakRowsSplit n A := by
  exact List.mem_flatMap.mpr ⟨a,hi.2.1, List.mem_filterMap.mpr
    ⟨c,hi.2.2, Option.map_eq_some_iff.mpr ⟨s,hs,rfl⟩⟩⟩

def RankTwoWeakCoverage : Prop :=
  ∀ n ∈ List.range' 4 104, ∀ A ∈ List.range' 2 (n-3),
    rankTwoWeakRowsSplit n A ⊆ rankTwoFrontierChecked

theorem rankTwoWeakScreen_malformed (cover : RankTwoWeakCoverage)
    {n A a c : ℕ} {s : RankTwoSig} (hn : n ≤ 107) (hi : RankTwoIndices n A a c)
    (hs : rankTwoWeakScreen n A a c = some s) :
    rankTwoFrontierMalformed (n,A,a,c) = true := by
  have hsize := rankTwoSplitIndices_iff.mp hi.1
  have hr : n ∈ List.range' 4 104 := List.mem_range'_1.mpr (by omega)
  exact List.all_eq_true.mp rankTwoFrontierRejected _
    (cover n hr A hi.1 (rankTwoWeakScreen_row hi hs))

def rankTwoWeakPass (r : RankTwoRow) : Bool :=
  rankTwoWeakScreen r.1 r.2.1 r.2.2.1 r.2.2.2 |>.isSome

set_option maxHeartbeats 0 in
theorem rankTwoWeakPass_frontier :
    rankTwoFrontierChecked.all rankTwoWeakPass = true := by decide +kernel

end YoungBand

end


/- Module RankTwoSchur -/
section
namespace YoungBand

def detThree (a b c d e f g h i : ℚ) :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

theorem rankTwo_schur (A B U V δ ℓ : ℚ) :
    let n := A+B
    let b := n*A-U+V
    let h3 := A*b-U*n
    let h4 := A*h3-U*b + δ
    let h5 := A*(A*h3-U*b)-U*h3+n*δ
    let h6 := A*(A*(A*h3-U*b)-U*h3)-U*(A*h3-U*b) +(b+ℓ)*δ
    let P := b^2-n*h3
    let s333 := detThree h3 h4 h5 b h3 h4 n b h3
    s333 = δ*(n*δ-(A-B)*P) ∧
    h4*b-h5*n = (A^2-U)*P-(n^2-b)*δ ∧
    h3^2-h4*b = U*P-b*δ ∧
    detThree h4 h5 h6 b h3 h4 n b h3 =
        δ*((n^2-b)*δ+(ℓ-A^2+U+V)*P) ∧
    n*s333-detThree h3 h4 h6 b h3 h5 n b h4 =
        δ*(b*δ+(B^2-U-V-ℓ)*P) := by
  dsimp [detThree]
  exact ⟨by ring,by ring,by ring,by ring,by ring⟩

theorem rankTwo_cross (x y z w : ℚ) :
    let A := x+y
    let B := z+w
    let U := x*y
    let V := z*w
    let n := A+B
    let b := n*A-U+V
    let h3 := A*b-U*n
    b^2-n*h3=(x+z)*(x+w)*(y+z)*(y+w) := by
  dsimp
  ring

end YoungBand

end


/- Module RankTwoCutoff -/
section
namespace YoungBand

def rankTwoBound (n B : ℚ) : ℚ :=
  -n^3 + 3*n*B*(n-B) + 6*n^2 + 531*n + 31482 + 45*B^2

theorem rankTwoBound_neg (n B : ℚ) (hn : 108 ≤ n) : rankTwoBound n B < 0 := by
  let t : ℚ := n-108
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hs : 0 ≤ (2*(n-15)*B-n^2)^2 := sq_nonneg _
  have hp : 0 ≤ 4873284*t + 123012*t^2+1044*t^3+3*t^4 := by positivity
  have hi : 12*(n-15)*rankTwoBound n B + 9*(2*(n-15)*B-n^2)^2 =
      -4162104 - (4873284*t + 123012*t^2 + 1044*t^3 + 3*t^4) := by
    unfold rankTwoBound t
    ring
  by_contra! h
  have hq : 0 ≤ 12*(n-15)*rankTwoBound n B := by
    have hi : 0 ≤ n-15 := by linarith
    positivity
  linarith

theorem rankTwo_cutoff (n A B U V P q δ C ℓ : ℚ)
    (hAB : n = A+B) (hP : 0 < P) (hδ : 0 < δ)
    (hc : (A^3+B^3-n)/12 ≤ C) (hV : V ≤ B^2/4)
    (hℓ : ℓ = (-6*C+3*n^2+265*n+15741)/90)
    (h42 : 0 ≤ (A^2-U)*P - (n^2-q)*δ)
    (h433 : 0 ≤ δ*((n^2-q)*δ + (ℓ-A^2+U+V)*P)) :
    n < 108 := by
  have he : 0 ≤ (n^2-q)*δ + (ℓ-A^2+U+V)*P := by
    by_contra! hh
    exact (not_lt_of_ge h433) (mul_neg_of_pos_of_neg hδ hh)
  have hf : 0 ≤ (ℓ+V)*P := by
    have e : (ℓ+V)*P =
      ((A^2-U)*P - (n^2-q)*δ) + ((n^2-q)*δ + (ℓ-A^2+U+V)*P) := by ring
    rw [e]
    exact add_nonneg h42 he
  have hg : 0 ≤ ℓ+V := by
    by_contra! hh
    exact (not_lt_of_ge hf) (mul_neg_of_neg_of_pos hh hP)
  have ha : A=n-B := by linarith
  have hj : rankTwoBound n B = -(A^3+B^3) + 6*n^2 + 531*n + 31482 + 45*B^2 := by
    rw [ha]
    unfold rankTwoBound
    ring
  have hz : 0 ≤ rankTwoBound n B := by
    rw [hj]
    linarith
  by_contra! hn
  exact (not_lt_of_ge hz) (rankTwoBound_neg n B hn)

end YoungBand

end


/- Module RankTwoSchurCast -/
section
namespace YoungBand

def halfShift (a : ℤ) : ℚ := a + 1/2

theorem triZ_cast (a : ℤ) : (triZ a : ℚ) = (a:ℚ)*(a+1)/2 := by
  rw [triZ, Int.cast_div_charZero (Int.two_dvd_mul_add_one _)]
  push_cast
  rfl

theorem side2_dvd (a : ℤ) : (3 : ℤ) ∣ triZ a * (2*a+1) := by
  have h : (3 : ℤ) ∣ 2*(triZ a*(2*a+1)) := by
    rw [← mul_assoc, triZ, Int.mul_ediv_cancel' (Int.two_dvd_mul_add_one _)]
    let k := a/3
    have hk : a=3*k ∨ a=3*k+1 ∨ a=3*k+2 := by omega
    rcases hk with he|he|he
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ⟨k,he⟩ _) _
    · exact dvd_mul_of_dvd_right (show (3:ℤ) ∣ 2*a+1 from ⟨2*k+1,by omega⟩) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (show (3:ℤ) ∣ a+1 from ⟨k+1,by omega⟩) _) _
  omega

/-- Integer divisions in side2 are exact, including when an arm or leg is zero. -/
theorem side2_cast (a b : ℤ) :
    let x := halfShift a
    let y := halfShift b
    ((side2 a b).1 : ℚ) = (x^2+y^2)/2-1/4 ∧
    ((side2 a b).2.1 : ℚ) = (x^3+y^3)/3-(x+y)/12 ∧
    ((side2 a b).2.2 : ℚ) = (x^4+y^4)/4-(x^2+y^2)/8+1/32 := by
  dsimp only [side2,halfShift]
  rw [Int.cast_div_charZero (dvd_add (side2_dvd a) (side2_dvd b))]
  push_cast
  rw [triZ_cast, triZ_cast]
  exact ⟨by ring,by ring,by ring⟩

def r2JQ (x y z w : ℚ) := (x^2+y^2-z^2-w^2)/2
def r2CQ (x y z w : ℚ) := (x^3+y^3+z^3+w^3)/3-(x+y+z+w)/12
def r2RQ (x y z w : ℚ) := (x^4+y^4-z^4-w^4)/4-(x^2+y^2-z^2-w^2)/8

theorem rankTwoMoments_cast (a b c d : ℤ) :
    let x := halfShift a
    let y := halfShift b
    let z := halfShift c
    let w := halfShift d
    (rankTwoJ a b c d : ℚ) = r2JQ x y z w ∧
    (rankTwoC2 a b c d : ℚ) = r2CQ x y z w ∧
    (rankTwoC3 a b c d : ℚ) = r2RQ x y z w := by
  obtain ⟨ha,hb,hc⟩ := side2_cast a b
  obtain ⟨hd,he,hf⟩ := side2_cast c d
  dsimp only [rankTwoJ,rankTwoC2,rankTwoC3,r2JQ,r2CQ,r2RQ]
  rw [Int.cast_sub, Int.cast_add, Int.cast_sub, ha,hb,hc,hd,he,hf]
  exact ⟨by ring,by ring,by ring⟩

/-- Exactly the last four right-hand sides of rankTwo_schur, allowing equality. -/
structure RankTwoSchurBounds (n A B U V P b δ ℓ : ℚ) : Prop where
  shape42 : 0 ≤ (A^2-U)*P - (n^2-b)*δ
  shape33 : 0 ≤ U*P-b*δ
  shape433 : 0 ≤ δ*((n^2-b)*δ + (ℓ-A^2+U+V)*P)
  shape533 : 0 ≤ δ*(b*δ+(B^2-U-V-ℓ)*P)

theorem rankTwoSchur_to_tests {n A B J δ E u v P : ℤ}
    (hJ : J ≠ 0) (hδ : 0 < δ) (hmod : (10800:ℤ) ∣ (E-525)*δ)
    (h : RankTwoSchurBounds n A B ((u:ℚ)/4) ((v:ℚ)/4) P
      (((n:ℚ)^2+2*J)/2) δ ((E:ℚ)/90)) :
    RankTwoTestsZ n A B J δ E u v P := by
  have hp : (0:ℚ) < δ := Int.cast_pos.mpr hδ
  have h₁ := h.shape42
  have h₂ := h.shape33
  have h₃ := nonneg_of_mul_nonneg_right h.shape433 hp
  have h₄ := nonneg_of_mul_nonneg_right h.shape533 hp
  refine ⟨hJ,hδ,hmod,?_,?_,?_,?_⟩
  · exact_mod_cast (show 2*((n:ℚ)^2-2*J)*δ ≤ (4*(A:ℚ)^2-u)*P by
      linarith only [h₁])
  · exact_mod_cast (show 2*((n:ℚ)^2+2*J)*δ ≤ (u:ℚ)*P by
      linarith only [h₂])
  · exact_mod_cast (show 0 ≤ 180*((n:ℚ)^2-2*J)*δ +
        (4*(E:ℚ)-360*(A:ℚ)^2+90*((u:ℚ)+v))*P by linarith only [h₃])
  · exact_mod_cast (show 0 ≤ 180*((n:ℚ)^2+2*J)*δ +
        (360*(B:ℚ)^2-90*((u:ℚ)+v)-4*E)*P by linarith only [h₄])


theorem rankTwoProd4_cast (a b : ℤ) :
    (rankTwoProd4 a b : ℚ)/4 = halfShift a * halfShift b := by
  unfold rankTwoProd4 halfShift
  push_cast
  ring

theorem rankTwoCrossZ_cast (a b c d : ℤ) :
    let x := halfShift a
    let y := halfShift b
    let z := halfShift c
    let w := halfShift d
    (rankTwoCrossZ a b c d : ℚ) = (x+z)*(x+w)*(y+z)*(y+w) := by
  dsimp [rankTwoCrossZ,halfShift]
  push_cast
  ring

theorem rankTwoSideSum_cast (a b : ℤ) :
    ((a+b+1 : ℤ) : ℚ) = halfShift a + halfShift b := by
  unfold halfShift
  push_cast
  ring

theorem rankTwoSize_cast (a b c d : ℤ) :
    ((a+b+c+d+2 : ℤ) : ℚ) = (halfShift a + halfShift b) + (halfShift c + halfShift d) := by
  unfold halfShift
  push_cast
  ring

theorem rankTwo_b2 (x y z w : ℚ) :
    let A := x+y
    let B := z+w
    let n := A+B
    (n^2+2*r2JQ x y z w)/2 = n*A-x*y+z*w := by
  dsimp [r2JQ]
  ring

/-- The rational shifted quantities in the candidate Schur inequalities. -/
def RankTwoShiftBounds (x y z w : ℚ) : Prop :=
  let A := x+y
  let B := z+w
  let n := A+B
  let U := x*y
  let V := z*w
  let P := (x+z)*(x+w)*(y+z)*(y+w)
  let J := r2JQ x y z w
  let q := r2CQ x y z w
  let R := r2RQ x y z w
  let δ := (4*n+82)*J-2*R
  let ℓ := (-6*q+3*n^2+265*n+15741)/90
  RankTwoSchurBounds n A B U V P (n*A-U+V) δ ℓ

theorem rankTwoDelta_cast (n J R : ℤ) :
    (rankTwoDelta n J R : ℚ) = (4*(n:ℚ)+82)*J - 2*R := by
  unfold rankTwoDelta
  push_cast
  rfl

theorem rankTwoEll90_cast (n q : ℤ) :
    (rankTwoEll90 n q : ℚ) = -6*(q:ℚ)+3*(n:ℚ)^2+265*n+15741 := by
  unfold rankTwoEll90
  push_cast
  rfl

theorem rankTwoShift_cast {n A a b c d : ℤ} (hA : A = a+b+1) (hn : n = a+b+c+d+2)
    (h : RankTwoShiftBounds (halfShift a) (halfShift b) (halfShift c) (halfShift d)) :
    let J := rankTwoJ a b c d
    let q := rankTwoC2 a b c d
    let R := rankTwoC3 a b c d
    let δ := rankTwoDelta n J R
    let E := rankTwoEll90 n q
    RankTwoSchurBounds n A ((c+d+1:ℤ):ℚ) ((rankTwoProd4 a b:ℚ)/4)
      ((rankTwoProd4 c d:ℚ)/4) (rankTwoCrossZ a b c d) (((n:ℚ)^2+2*J)/2) δ ((E:ℚ)/90) := by
  obtain ⟨hJ,hq,hR⟩ := rankTwoMoments_cast a b c d
  dsimp only
  rw [hA,hn,rankTwoDelta_cast,rankTwoEll90_cast,rankTwoProd4_cast,
    rankTwoProd4_cast,rankTwoCrossZ_cast,rankTwoSize_cast,rankTwoSideSum_cast,
    rankTwoSideSum_cast,hJ,hq,hR,rankTwo_b2]
  exact h

/-- No false negative: the rational shifted Schur inequalities and the necessary
integer congruence imply a successful return from the actual weak screen. -/
theorem rankTwoWeakScreen_shifted {n A a b c d : ℤ}
    (hb : 0 ≤ b) (hab : b < a) (hd : 0 ≤ d) (hcd : d < c)
    (hA : A = a+b+1) (hn : n = a+b+c+d+2)
    (h : RankTwoShiftBounds (halfShift a) (halfShift b) (halfShift c) (halfShift d)) :
    let J := rankTwoJ a b c d
    let q := rankTwoC2 a b c d
    let R := rankTwoC3 a b c d
    let δ := rankTwoDelta n J R
    let E := rankTwoEll90 n q
    J ≠ 0 → 0 < δ → (10800:ℤ) ∣ (E-525)*δ →
      rankTwoWeakScreen n.toNat A.toNat a.toNat c.toNat = some (J,q,R+δ) := by
  dsimp only
  intro hJ hδ hmod
  exact rankTwoWeakScreen_accept hb hab hd hcd hA hn rfl rfl rfl rfl rfl rfl rfl rfl
    (rankTwoSchur_to_tests hJ hδ hmod (rankTwoShift_cast hA hn h))


/-- The actual four nonnegativities before factoring the rank-two determinant
expressions. The s333 term is used algebraically, never assumed positive. -/
def RankTwoDetNonneg (A B U V δ ℓ : ℚ) : Prop :=
  let n := A+B
  let b := n*A-U+V
  let h3 := A*b-U*n
  let h4 := A*h3-U*b + δ
  let h5 := A*(A*h3-U*b)-U*h3+n*δ
  let h6 := A*(A*(A*h3-U*b)-U*h3)-U*(A*h3-U*b) +(b+ℓ)*δ
  let s333 := detThree h3 h4 h5 b h3 h4 n b h3
  0 ≤ h4*b-h5*n ∧ 0 ≤ h3^2-h4*b ∧
    0 ≤ detThree h4 h5 h6 b h3 h4 n b h3 ∧
    0 ≤ n*s333-detThree h3 h4 h6 b h3 h5 n b h4

theorem rankTwoShift_of_det (x y z w : ℚ) :
    let A := x+y
    let B := z+w
    let n := A+B
    let U := x*y
    let V := z*w
    let δ := (4*n+82)*r2JQ x y z w-2*r2RQ x y z w
    let ℓ := (-6*r2CQ x y z w+3*n^2+265*n+15741)/90
    RankTwoDetNonneg A B U V δ ℓ → RankTwoShiftBounds x y z w := by
  intro A B n U V δ ℓ h
  obtain ⟨_,h₁,h₂,h₃,h₄⟩ := rankTwo_schur A B U V δ ℓ
  have hp := rankTwo_cross x y z w
  change ((n*A-U+V)^2 - n*(A*(n*A-U+V)-U*n)) =
    (x+z)*(x+w)*(y+z)*(y+w) at hp
  unfold RankTwoDetNonneg at h
  dsimp only at h
  rw [h₁,h₂,h₃,h₄,hp] at h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩

theorem rankTwoShift_cutoff {x y z w : ℚ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w)
    (hδ : 0 < (4*((x+y)+(z+w))+82)*r2JQ x y z w-2*r2RQ x y z w)
    (h : RankTwoShiftBounds x y z w) :
    (x+y)+(z+w) < 108 := by
  let A := x+y
  let B := z+w
  let n := A+B
  let U := x*y
  let V := z*w
  let P := (x+z)*(x+w)*(y+z)*(y+w)
  let δ := (4*n+82)*r2JQ x y z w-2*r2RQ x y z w
  let ℓ := (-6*r2CQ x y z w+3*n^2+265*n+15741)/90
  have hp : 0 < P := by dsimp [P]; positivity
  have hc : (A^3+B^3-n)/12 ≤ r2CQ x y z w := by
    dsimp [n,A,B,r2CQ]
    linarith only [mul_nonneg (sq_nonneg (x-y)) (add_pos hx hy).le,
      mul_nonneg (sq_nonneg (z-w)) (add_pos hz hw).le]
  have hv : V ≤ B^2/4 := by dsimp [V,B]; linarith only [sq_nonneg (z-w)]
  change RankTwoSchurBounds n A B U V P (n*A-U+V) δ ℓ at h
  exact rankTwo_cutoff n A B U V P (n*A-U+V) δ (r2CQ x y z w) ℓ rfl hp hδ hc hv
    rfl h.shape42 h.shape433

theorem rankTwoShift_size {n a b c d : ℤ}
    (hb : 0 ≤ b) (hab : b < a) (hd : 0 ≤ d) (hcd : d < c)
    (hn : n = a+b+c+d+2)
    (hδ : 0 < rankTwoDelta n (rankTwoJ a b c d) (rankTwoC3 a b c d))
    (h : RankTwoShiftBounds (halfShift a) (halfShift b) (halfShift c) (halfShift d)) :
    n.toNat ≤ 107 := by
  have hsh (u : ℤ) (hu : 0 ≤ u) : 0 < halfShift u := by
    unfold halfShift
    have hcast : (0:ℚ) ≤ u := Int.cast_nonneg hu
    linarith
  obtain ⟨hJ,_,hR⟩ := rankTwoMoments_cast a b c d
  have hdq : (0:ℚ) < rankTwoDelta n (rankTwoJ a b c d) (rankTwoC3 a b c d) :=
    Int.cast_pos.mpr hδ
  rw [rankTwoDelta_cast, hn, rankTwoSize_cast, hJ, hR] at hdq
  have hsmall := rankTwoShift_cutoff (hsh a (by omega)) (hsh b hb)
    (hsh c (by omega)) (hsh d hd) hdq h
  rw [← rankTwoSize_cast, ← hn] at hsmall
  have hnat : n < 108 := by exact_mod_cast hsmall
  omega

/-- End-to-end implication subject only to the finite split coverage obligation,
the four rational Schur bounds, and the branch/residue conditions. -/
theorem rankTwoWeakShift_malformed (cover : RankTwoWeakCoverage)
    {n A a b c d : ℤ}
    (hb : 0 ≤ b) (hab : b < a) (hd : 0 ≤ d) (hcd : d < c)
    (hA : A = a+b+1) (hn : n = a+b+c+d+2)
    (h : RankTwoShiftBounds (halfShift a) (halfShift b) (halfShift c) (halfShift d)) :
    let J := rankTwoJ a b c d
    let q := rankTwoC2 a b c d
    let R := rankTwoC3 a b c d
    let δ := rankTwoDelta n J R
    let E := rankTwoEll90 n q
    J ≠ 0 → 0 < δ → (10800:ℤ) ∣ (E-525)*δ →
      rankTwoFrontierMalformed (n.toNat,A.toNat,a.toNat,c.toNat) = true := by
  dsimp only
  intro hJ hδ hmod
  exact rankTwoWeakScreen_malformed cover (rankTwoShift_size hb hab hd hcd hn hδ h)
    (rankTwoIndices_int hb hab hd hcd hA hn)
    (rankTwoWeakScreen_shifted hb hab hd hcd hA hn h hJ hδ hmod)

end YoungBand

end


/- Module FrobeniusTwo -/
section
open scoped BigOperators
open Finset

namespace YoungBand

theorem durfee_eq_two_iff {μ : YoungDiagram} :
    durfee μ = 2 ↔ (1,1) ∈ μ ∧ (2,2) ∉ μ := by
  rw [diag_mem_iff,diag_mem_iff]
  omega

theorem frobTwo_ext {μ ν : YoungDiagram} (hμ : durfee μ = 2) (hν : durfee ν = 2)
    (hx : frobX μ 0 = frobX ν 0) (hy : frobX μ 1 = frobX ν 1)
    (hz : frobY μ 0 = frobY ν 0) (hw : frobY μ 1 = frobY ν 1) : μ = ν := by
  apply frob_ext (hμ.trans hν.symm)
  · intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact hx
    · exact hy
  · intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact hz
    · exact hw

def frobShift (μ : YoungDiagram) (p : ℕ) : ℚ :=
  ∑ i ∈ range (durfee μ), ((frobX μ i)^p - (-frobY μ i)^p)

theorem frobShift_two {μ : YoungDiagram} (hd : durfee μ = 2) (p : ℕ) :
    frobShift μ p = (frobX μ 0)^p + (frobX μ 1)^p - (-frobY μ 0)^p - (-frobY μ 1)^p := by
  simp [frobShift,hd,sum_range_succ]
  ring

theorem frobShift_1 (μ : YoungDiagram) :
    frobShift μ 1 = (μ.cells.card:ℚ) := by
  unfold frobShift
  rw [← frob_shifted_power]
  have e : ∀ x : ℚ, (x+1/2)^1 - (x-1/2)^1 = 1 := by
    intro x
    ring
  simp only [e, sum_const, nsmul_eq_mul]
  ring

theorem frobTwo_p1 {μ : YoungDiagram} (hd : durfee μ = 2) :
    frobX μ 0 + frobX μ 1 + frobY μ 0 + frobY μ 1 =
      (μ.cells.card:ℚ) := by
  rw [← frobShift_1,frobShift_two hd]
  ring

theorem frobShift_2 (μ : YoungDiagram) :
    frobShift μ 2 = 2 * (∑ c ∈ μ.cells, boxContent c) := by
  unfold frobShift
  rw [← frob_shifted_power]
  have e : ∀ x : ℚ, (x+1/2)^2 - (x-1/2)^2 = 2 * x := by
    intro x
    ring
  simp only [e, ← mul_sum]

theorem frobTwo_p2 {μ : YoungDiagram} (hd : durfee μ = 2) :
    (frobX μ 0)^2 + (frobX μ 1)^2 - (frobY μ 0)^2 - (frobY μ 1)^2 =
      2 * (∑ c ∈ μ.cells, boxContent c) := by
  rw [← frobShift_2,frobShift_two hd]
  ring

theorem frobShift_3 (μ : YoungDiagram) :
    frobShift μ 3 = 3 * (∑ c ∈ μ.cells, (boxContent c)^2) +
      (1/4) * (μ.cells.card:ℚ) := by
  unfold frobShift
  rw [← frob_shifted_power]
  have e : ∀ x : ℚ, (x+1/2)^3 - (x-1/2)^3 = 3 * x^2 + (1/4) := by
    intro x
    ring
  simp only [e, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  ring

theorem frobTwo_p3 {μ : YoungDiagram} (hd : durfee μ = 2) :
    (frobX μ 0)^3 + (frobX μ 1)^3 + (frobY μ 0)^3 + (frobY μ 1)^3 =
      3 * (∑ c ∈ μ.cells, (boxContent c)^2) +
      (1/4) * (μ.cells.card:ℚ) := by
  rw [← frobShift_3,frobShift_two hd]
  ring

theorem frobShift_4 (μ : YoungDiagram) :
    frobShift μ 4 = 4 * (∑ c ∈ μ.cells, (boxContent c)^3) +
      (∑ c ∈ μ.cells, boxContent c) := by
  unfold frobShift
  rw [← frob_shifted_power]
  have e : ∀ x : ℚ, (x+1/2)^4 - (x-1/2)^4 = 4 * x^3 + x := by
    intro x
    ring
  simp only [e, sum_add_distrib, ← mul_sum]

theorem frobTwo_p4 {μ : YoungDiagram} (hd : durfee μ = 2) :
    (frobX μ 0)^4 + (frobX μ 1)^4 - (frobY μ 0)^4 - (frobY μ 1)^4 =
      4 * (∑ c ∈ μ.cells, (boxContent c)^3) +
      (∑ c ∈ μ.cells, boxContent c) := by
  rw [← frobShift_4,frobShift_two hd]
  ring

theorem frobShift_5 (μ : YoungDiagram) :
    frobShift μ 5 = 5 * (∑ c ∈ μ.cells, (boxContent c)^4) +
      (5/2) * (∑ c ∈ μ.cells, (boxContent c)^2) +
      (1/16) * (μ.cells.card:ℚ) := by
  unfold frobShift
  rw [← frob_shifted_power]
  have e : ∀ x : ℚ, (x+1/2)^5 - (x-1/2)^5 = 5 * x^4 + (5/2) * x^2 + (1/16) := by
    intro x
    ring
  simp only [e, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  ring

theorem frobTwo_p5 {μ : YoungDiagram} (hd : durfee μ = 2) :
    (frobX μ 0)^5 + (frobX μ 1)^5 + (frobY μ 0)^5 + (frobY μ 1)^5 =
      5 * (∑ c ∈ μ.cells, (boxContent c)^4) +
      (5/2) * (∑ c ∈ μ.cells, (boxContent c)^2) +
      (1/16) * (μ.cells.card:ℚ) := by
  rw [← frobShift_5,frobShift_two hd]
  ring

theorem frobShift_6 (μ : YoungDiagram) :
    frobShift μ 6 = 6 * (∑ c ∈ μ.cells, (boxContent c)^5) +
      5 * (∑ c ∈ μ.cells, (boxContent c)^3) +
      (3/8) * (∑ c ∈ μ.cells, boxContent c) := by
  unfold frobShift
  rw [← frob_shifted_power]
  have e : ∀ x : ℚ, (x+1/2)^6 - (x-1/2)^6 = 6 * x^5 + 5 * x^3 + (3/8) * x := by
    intro x
    ring
  simp only [e, sum_add_distrib, ← mul_sum]

theorem frobTwo_p6 {μ : YoungDiagram} (hd : durfee μ = 2) :
    (frobX μ 0)^6 + (frobX μ 1)^6 - (frobY μ 0)^6 - (frobY μ 1)^6 =
      6 * (∑ c ∈ μ.cells, (boxContent c)^5) +
      5 * (∑ c ∈ μ.cells, (boxContent c)^3) +
      (3/8) * (∑ c ∈ μ.cells, boxContent c) := by
  rw [← frobShift_6,frobShift_two hd]
  ring

theorem frobShift_7 (μ : YoungDiagram) :
    frobShift μ 7 = 7 * (∑ c ∈ μ.cells, (boxContent c)^6) +
      (35/4) * (∑ c ∈ μ.cells, (boxContent c)^4) +
      (21/16) * (∑ c ∈ μ.cells, (boxContent c)^2) +
      (1/64) * (μ.cells.card:ℚ) := by
  unfold frobShift
  rw [← frob_shifted_power]
  have e : ∀ x : ℚ, (x+1/2)^7 - (x-1/2)^7 = 7 * x^6 + (35/4) * x^4 + (21/16) * x^2 + (1/64) := by
    intro x
    ring
  simp only [e, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  ring

theorem frobTwo_p7 {μ : YoungDiagram} (hd : durfee μ = 2) :
    (frobX μ 0)^7 + (frobX μ 1)^7 + (frobY μ 0)^7 + (frobY μ 1)^7 =
      7 * (∑ c ∈ μ.cells, (boxContent c)^6) +
      (35/4) * (∑ c ∈ μ.cells, (boxContent c)^4) +
      (21/16) * (∑ c ∈ μ.cells, (boxContent c)^2) +
      (1/64) * (μ.cells.card:ℚ) := by
  rw [← frobShift_7,frobShift_two hd]
  ring

theorem frobShift_8 (μ : YoungDiagram) :
    frobShift μ 8 = 8 * (∑ c ∈ μ.cells, (boxContent c)^7) +
      14 * (∑ c ∈ μ.cells, (boxContent c)^5) +
      (7/2) * (∑ c ∈ μ.cells, (boxContent c)^3) +
      (1/8) * (∑ c ∈ μ.cells, boxContent c) := by
  unfold frobShift
  rw [← frob_shifted_power]
  have e : ∀ x : ℚ, (x+1/2)^8 - (x-1/2)^8 = 8 * x^7 + 14 * x^5 + (7/2) * x^3 + (1/8) * x := by
    intro x
    ring
  simp only [e, sum_add_distrib, ← mul_sum]

theorem frobTwo_p8 {μ : YoungDiagram} (hd : durfee μ = 2) :
    (frobX μ 0)^8 + (frobX μ 1)^8 - (frobY μ 0)^8 - (frobY μ 1)^8 =
      8 * (∑ c ∈ μ.cells, (boxContent c)^7) +
      14 * (∑ c ∈ μ.cells, (boxContent c)^5) +
      (7/2) * (∑ c ∈ μ.cells, (boxContent c)^3) +
      (1/8) * (∑ c ∈ μ.cells, boxContent c) := by
  rw [← frobShift_8,frobShift_two hd]
  ring

theorem frobShift_9 (μ : YoungDiagram) :
    frobShift μ 9 = 9 * (∑ c ∈ μ.cells, (boxContent c)^8) +
      21 * (∑ c ∈ μ.cells, (boxContent c)^6) +
      (63/8) * (∑ c ∈ μ.cells, (boxContent c)^4) +
      (9/16) * (∑ c ∈ μ.cells, (boxContent c)^2) +
      (1/256) * (μ.cells.card:ℚ) := by
  unfold frobShift
  rw [← frob_shifted_power]
  have e : ∀ x : ℚ, (x+1/2)^9 - (x-1/2)^9 = 9 * x^8 + 21 * x^6 + (63/8) * x^4 + (9/16) * x^2 + (1/256) := by
    intro x
    ring
  simp only [e, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  ring

theorem frobTwo_p9 {μ : YoungDiagram} (hd : durfee μ = 2) :
    (frobX μ 0)^9 + (frobX μ 1)^9 + (frobY μ 0)^9 + (frobY μ 1)^9 =
      9 * (∑ c ∈ μ.cells, (boxContent c)^8) +
      21 * (∑ c ∈ μ.cells, (boxContent c)^6) +
      (63/8) * (∑ c ∈ μ.cells, (boxContent c)^4) +
      (9/16) * (∑ c ∈ μ.cells, (boxContent c)^2) +
      (1/256) * (μ.cells.card:ℚ) := by
  rw [← frobShift_9,frobShift_two hd]
  ring

theorem frobShift_10 (μ : YoungDiagram) :
    frobShift μ 10 = 10 * (∑ c ∈ μ.cells, (boxContent c)^9) +
      30 * (∑ c ∈ μ.cells, (boxContent c)^7) +
      (63/4) * (∑ c ∈ μ.cells, (boxContent c)^5) +
      (15/8) * (∑ c ∈ μ.cells, (boxContent c)^3) +
      (5/128) * (∑ c ∈ μ.cells, boxContent c) := by
  unfold frobShift
  rw [← frob_shifted_power]
  have e : ∀ x : ℚ, (x+1/2)^10 - (x-1/2)^10 = 10 * x^9 + 30 * x^7 + (63/4) * x^5 + (15/8) * x^3 + (5/128) * x := by
    intro x
    ring
  simp only [e, sum_add_distrib, ← mul_sum]

theorem frobTwo_p10 {μ : YoungDiagram} (hd : durfee μ = 2) :
    (frobX μ 0)^10 + (frobX μ 1)^10 - (frobY μ 0)^10 - (frobY μ 1)^10 =
      10 * (∑ c ∈ μ.cells, (boxContent c)^9) +
      30 * (∑ c ∈ μ.cells, (boxContent c)^7) +
      (63/4) * (∑ c ∈ μ.cells, (boxContent c)^5) +
      (15/8) * (∑ c ∈ μ.cells, (boxContent c)^3) +
      (5/128) * (∑ c ∈ μ.cells, boxContent c) := by
  rw [← frobShift_10,frobShift_two hd]
  ring

theorem frobTwo_card {μ : YoungDiagram} (hd : durfee μ = 2) :
    μ.cells.card = frobArm μ 0 + frobArm μ 1 + frobLeg μ 0 + frobLeg μ 1 + 2 := by
  have h := frobTwo_p1 hd
  unfold frobX frobY at h
  have e : (μ.cells.card:ℚ) = (frobArm μ 0:ℚ)+frobArm μ 1+frobLeg μ 0+frobLeg μ 1+2 :=
    by linarith
  exact_mod_cast e

theorem frobTwo_lower_C2 {μ : YoungDiagram} (hd : durfee μ = 2) :
    ((frobX μ 0+frobX μ 1)^3+(frobY μ 0+frobY μ 1)^3-(μ.cells.card:ℚ))/12 ≤
    ∑ c ∈ μ.cells, (boxContent c)^2 := by
  have hp : ∀ x y : ℚ, 0 < x → 0 < y → (x+y)^3 ≤ 4*(x^3+y^3) := by
    intro x y hx hy
    have e : 0 ≤ 3*(x+y)*(x-y)^2 := by positivity
    linarith
  have ha := hp _ _ (frobX_pos μ 0) (frobX_pos μ 1)
  have hb := hp _ _ (frobY_pos μ 0) (frobY_pos μ 1)
  linarith [frobTwo_p3 hd]

end YoungBand


end


/- Module RankTwoCellInt -/
section
open scoped BigOperators
namespace YoungBand

def cellIntContent (c : ℕ × ℕ) : ℤ := (c.2:ℤ)-c.1

theorem intMoment_cast_boxPow (μ : YoungDiagram) (k : ℕ) :
    (intMoment μ.cells cellIntContent k : ℚ) = boxPow μ k := by
  simp [intMoment, cellIntContent, boxPow, boxContent]

theorem rankTwo_correct_shift {μ : YoungDiagram} (hd : durfee μ = 2) :
    r2JQ (frobX μ 0) (frobX μ 1) (frobY μ 0) (frobY μ 1) = boxPow μ 1 ∧
    r2CQ (frobX μ 0) (frobX μ 1) (frobY μ 0) (frobY μ 1) = boxPow μ 2 ∧
    r2RQ (frobX μ 0) (frobX μ 1) (frobY μ 0) (frobY μ 1) = boxPow μ 3 := by
  simp only [boxPow,pow_one]
  have e1 := frobTwo_p1 hd
  have e2 := frobTwo_p2 hd
  have e3 := frobTwo_p3 hd
  have e4 := frobTwo_p4 hd
  unfold r2JQ r2CQ r2RQ
  exact ⟨by linarith,by linarith,by linarith⟩

theorem rankTwo_coords_correct {μ : YoungDiagram} (hd : durfee μ = 2) :
    let a : ℤ := frobArm μ 0
    let b : ℤ := frobArm μ 1
    let c : ℤ := frobLeg μ 0
    let d : ℤ := frobLeg μ 1
    (rankTwoJ a b c d : ℚ) = boxPow μ 1 ∧
    (rankTwoC2 a b c d : ℚ) = boxPow μ 2 ∧
    (rankTwoC3 a b c d : ℚ) = boxPow μ 3 := by
  dsimp only
  have hh := rankTwoMoments_cast (frobArm μ 0) (frobArm μ 1) (frobLeg μ 0) (frobLeg μ 1)
  simp only [halfShift,Int.cast_natCast] at hh
  have hh' := rankTwo_correct_shift hd
  unfold frobX frobY at hh'
  exact ⟨hh.1.trans hh'.1,hh.2.1.trans hh'.2.1,hh.2.2.trans hh'.2.2⟩

theorem rankTwo_integral_branch {μ ν : YoungDiagram} (hd : durfee μ = 2)
    (h1 : boxPow μ 1 = boxPow ν 1)
    (h3 : boxPow ν 3-boxPow μ 3 = (4*(μ.cells.card:ℚ)+82)*boxPow μ 1-2*boxPow μ 3)
    (h5 : (-6*boxPow μ 2+3*(μ.cells.card:ℚ)^2+265*μ.cells.card+15666)*
        (boxPow ν 3-boxPow μ 3)=90*(boxPow ν 5-boxPow μ 5)) :
    let a : ℤ := frobArm μ 0
    let b : ℤ := frobArm μ 1
    let c : ℤ := frobLeg μ 0
    let d : ℤ := frobLeg μ 1
    let δ := rankTwoDelta μ.cells.card (rankTwoJ a b c d) (rankTwoC3 a b c d)
    let ell := rankTwoEll90 μ.cells.card (rankTwoC2 a b c d)
    (10800:ℤ) ∣ (ell-525)*δ := by
  intro a b c d δ ell
  have h1i : intMoment μ.cells cellIntContent 1 = intMoment ν.cells cellIntContent 1 := by
    apply Int.cast_injective (α:=ℚ)
    simpa only [intMoment_cast_boxPow] using h1
  obtain ⟨j,c2,c3⟩ := rankTwo_coords_correct hd
  change (rankTwoJ a b c d : ℚ)=boxPow μ 1 at j
  change (rankTwoC2 a b c d : ℚ)=boxPow μ 2 at c2
  change (rankTwoC3 a b c d : ℚ)=boxPow μ 3 at c3
  have de : (δ:ℚ)=boxPow ν 3-boxPow μ 3 := by
    dsimp only [δ]
    rw [rankTwoDelta_cast,j,c3,Int.cast_natCast,h3]
  have le : (ell:ℚ)=-6*boxPow μ 2+3*(μ.cells.card:ℚ)^2+265*μ.cells.card+15741 := by
    dsimp only [ell]
    rw [rankTwoEll90_cast,c2,Int.cast_natCast]
  have e3 : δ=intMoment ν.cells cellIntContent 3-intMoment μ.cells cellIntContent 3 := by
    apply Int.cast_injective (α:=ℚ)
    simpa only [Int.cast_sub,intMoment_cast_boxPow] using de
  have e5 : (ell-75)*δ=90*(intMoment ν.cells cellIntContent 5-intMoment μ.cells cellIntContent 5) := by
    apply Int.cast_injective (α:=ℚ)
    simp only [Int.cast_mul,Int.cast_sub,Int.cast_ofNat,intMoment_cast_boxPow, le,de]
    convert h5 using 1
    ring
  exact fifthResidue_cells _ _ _ _ h1i δ ell e3 e5

end YoungBand

end


/- Module RankTwoPositive -/
section
namespace YoungBand
namespace MinorPos

abbrev Row := ℚ × ℚ × ℚ

def D (x y z : Row) : ℚ :=
  detThree x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2 z.1 z.2.1 z.2.2

def Good (v : ℕ → Row) : Prop :=
  ∀ ⦃i j k⦄, i < j → j < k → 0 ≤ D (v i) (v j) (v k)

def StepA (a : ℚ) (v w : ℕ → Row) : Prop :=
  w 0 = v 0 ∧ ∀ i, w (i+1) = v (i+1) + a • w i

def StepB (b : ℚ) (v w : ℕ → Row) : Prop :=
  w 0 = v 0 ∧ ∀ i, w (i+1) = v (i+1) + b • v i

theorem addD1 (x y z t : Row) (a : ℚ) :
    D (x+a • t) y z = D x y z + a * D t y z := by
  simp [D,detThree]
  ring

theorem addD2 (x y z t : Row) (a : ℚ) :
    D x (y+a • t) z = D x y z + a * D x t z := by
  simp [D,detThree]
  ring

theorem addD3 (x y z t : Row) (a : ℚ) :
    D x y (z+a • t) = D x y z + a * D x y t := by
  simp [D,detThree]
  ring

@[simp] theorem same12 (x z : Row) : D x x z = 0 := by unfold D detThree; ring
@[simp] theorem same23 (x z : Row) : D x z z = 0 := by unfold D detThree; ring

section
variable {v w : ℕ → Row} {a : ℚ} (hv : Good v) (ha : 0 ≤ a) (hs : StepA a v w)
include hv ha hs

/-- Geometric update: change rows from left to right. -/
theorem a1 {i j k : ℕ} (hij : i < j) (hjk : j < k) :
    D (v i) (v j) (v k) ≤ D (w i) (v j) (v k) := by
  induction i with
  | zero => rw [hs.1]
  | succ i ih =>
    rw [hs.2, addD1]
    have hi : i < j := by omega
    exact le_add_of_nonneg_right (mul_nonneg ha ((hv hi hjk).trans (ih hi)))

theorem a2 {i j k : ℕ} (hij : i < j) (hjk : j < k) :
    D (w i) (v j) (v k) ≤ D (w i) (w j) (v k) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [hs.2, addD2]
    apply le_add_of_nonneg_right
    apply mul_nonneg ha
    rcases (show i ≤ j by omega).eq_or_lt with he | hi
    · rw [he,same12]
    · have hk : j < k := by omega
      exact ((hv hi hk).trans (a1 hv ha hs hi hk)).trans (ih hi hk)

theorem a3 {i j k : ℕ} (hij : i < j) (hjk : j < k) :
    D (w i) (w j) (v k) ≤ D (w i) (w j) (w k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [hs.2, addD3]
    apply le_add_of_nonneg_right
    apply mul_nonneg ha
    rcases (show j ≤ k by omega).eq_or_lt with he | hk
    · rw [he,same23]
    · exact (((hv hij hk).trans (a1 hv ha hs hij hk)).trans
        (a2 hv ha hs hij hk)).trans (ih hk)

theorem aMono {i j k : ℕ} (hij : i < j) (hjk : j < k) :
    D (v i) (v j) (v k) ≤ D (w i) (w j) (w k) :=
  ((a1 hv ha hs hij hjk).trans (a2 hv ha hs hij hjk)).trans (a3 hv ha hs hij hjk)

theorem aGood : Good w := by
  intro i j k hij hjk
  exact (hv hij hjk).trans (aMono hv ha hs hij hjk)

end

section
variable {v w : ℕ → Row} {b : ℚ} (hv : Good v) (hb : 0 ≤ b) (hs : StepB b v w)
include hv hb hs

/-- Linear numerator update: change rows in the opposite order. -/
theorem b3 {i j k : ℕ} (hij : i < j) (hjk : j < k) :
    D (v i) (v j) (v k) ≤ D (v i) (v j) (w k) := by
  cases k with
  | zero => omega
  | succ k =>
    rw [hs.2,addD3]
    apply le_add_of_nonneg_right
    apply mul_nonneg hb
    rcases (show j ≤ k by omega).eq_or_lt with he | hk
    · rw [he,same23]
    · exact hv hij hk

theorem b2 {i j k : ℕ} (hij : i < j) (hjk : j < k) :
    D (v i) (v j) (w k) ≤ D (v i) (w j) (w k) := by
  cases j with
  | zero => omega
  | succ j =>
    rw [hs.2,addD2]
    apply le_add_of_nonneg_right
    apply mul_nonneg hb
    rcases (show i ≤ j by omega).eq_or_lt with he | hi
    · rw [he,same12]
    · have hk : j < k := by omega
      exact (hv hi hk).trans (b3 hv hb hs hi hk)

theorem b1 {i j k : ℕ} (hij : i < j) (hjk : j < k) :
    D (v i) (w j) (w k) ≤ D (w i) (w j) (w k) := by
  cases i with
  | zero => rw [hs.1]
  | succ i =>
    rw [hs.2,addD1]
    have hi : i < j := by omega
    exact le_add_of_nonneg_right (mul_nonneg hb
      (((hv hi hjk).trans (b3 hv hb hs hi hjk)).trans (b2 hv hb hs hi hjk)))

theorem bMono {i j k : ℕ} (hij : i < j) (hjk : j < k) :
    D (v i) (v j) (v k) ≤ D (w i) (w j) (w k) :=
  ((b3 hv hb hs hij hjk).trans (b2 hv hb hs hij hjk)).trans (b1 hv hb hs hij hjk)

theorem bGood : Good w := by
  intro i j k hij hjk
  exact (hv hij hjk).trans (bMono hv hb hs hij hjk)

end



section Growth
variable {v w : ℕ → Row} {a : ℚ} (hv : Good v) (ha : 0 < a) (hs : StepA a v w)
include hv ha hs

theorem aGrow1 {i i' j k : ℕ} (hi : i ≤ i') (hij : i' < j) (hjk : j < k)
    (hp : 0 < D (v i) (v j) (v k)) : 0 < D (w i') (w j) (w k) := by
  have pr : 0 < D (w i') (v j) (v k) := by
    induction i', hi using Nat.le_induction with
    | base => exact hp.trans_le (a1 hv ha.le hs hij hjk)
    | succ m _ ih =>
      rw [hs.2,addD1]
      exact add_pos_of_nonneg_of_pos (hv hij hjk) (mul_pos ha (ih (by omega)))
  exact (pr.trans_le (a2 hv ha.le hs hij hjk)).trans_le (a3 hv ha.le hs hij hjk)

theorem aGrow2 {i j j' k : ℕ} (hij : i < j) (hj : j ≤ j') (hjk : j' < k)
    (hp : 0 < D (v i) (v j) (v k)) : 0 < D (w i) (w j') (w k) := by
  have pr : 0 < D (w i) (w j') (v k) := by
    induction j', hj using Nat.le_induction with
    | base => exact (hp.trans_le (a1 hv ha.le hs hij hjk)).trans_le (a2 hv ha.le hs hij hjk)
    | succ m hm ih =>
      rw [hs.2,addD2]
      have ht : i < m+1 := by omega
      exact add_pos_of_nonneg_of_pos ((hv ht hjk).trans (a1 hv ha.le hs ht hjk))
        (mul_pos ha (ih (by omega)))
  exact pr.trans_le (a3 hv ha.le hs (hij.trans_le hj) hjk)

theorem aGrow3 {i j k k' : ℕ} (hij : i < j) (hjk : j < k) (hk : k ≤ k')
    (hp : 0 < D (v i) (v j) (v k)) : 0 < D (w i) (w j) (w k') := by
  induction k', hk using Nat.le_induction with
  | base => exact hp.trans_le (aMono hv ha.le hs hij hjk)
  | succ m hm ih =>
    rw [hs.2,addD3]
    have ht : j < m+1 := by omega
    exact add_pos_of_nonneg_of_pos (((hv hij ht).trans (a1 hv ha.le hs hij ht)).trans
      (a2 hv ha.le hs hij ht)) (mul_pos ha ih)
end Growth

/-- The coefficient sequence, with zeros at negative subscripts. -/
def lag (h : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | i+1 => h i

def row (h : ℕ → ℚ) (i : ℕ) : Row := (h i,lag h i,lag (lag h) i)

def R (h : ℕ → ℚ) (i j k : ℕ) : ℚ := D (row h i) (row h j) (row h k)

def Update (a : ℚ) (h p g : ℕ → ℚ) : Prop :=
  g 0 = h 0 ∧ ∀ i, g (i+1) = h (i+1) + a * p i

theorem update_lag {a : ℚ} {h p g : ℕ → ℚ} (t : Update a h p g) :
    Update a (lag h) (lag p) (lag g) := by
  refine ⟨rfl,?_⟩
  intro i
  cases i with
  | zero => simp [lag,t.1]
  | succ i => exact t.2 i

theorem update_row {a : ℚ} {h p g : ℕ → ℚ} (t : Update a h p g) :
    row g 0 = row h 0 ∧ ∀ i, row g (i+1) = row h (i+1) + a • row p i := by
  refine ⟨by simp [row,lag,t.1],?_⟩
  intro i
  exact Prod.ext (t.2 i) (Prod.ext ((update_lag t).2 i)
      ((update_lag (update_lag t)).2 i))

/-- q tracks the number of strictly positive geometric factors seen so far. -/
structure Regular (q : ℕ) (h : ℕ → ℚ) : Prop where
  one : h 0 = 1
  good : Good (row h)
  first : 1 ≤ q → ∀ ⦃k : ℕ⦄, 1 < k → 0 < R h 0 1 k
  second : 2 ≤ q → ∀ ⦃j k : ℕ⦄, 0 < j → j < k → 0 < R h 0 j k
  third : 3 ≤ q → ∀ ⦃i j k : ℕ⦄, i < j → j < k → 0 < R h i j k

def unitSeq (i : ℕ) : ℚ := if i=0 then 1 else 0

theorem regular_unit : Regular 0 unitSeq := by
  refine ⟨rfl,?_, by omega, by omega, by omega⟩
  intro i j k hij hjk
  by_cases hk : k < 3
  · have hi : i=0 := by omega
    have hj : j=1 := by omega
    have he : k=2 := by omega
    subst i j k
    norm_num [D,detThree,row,lag,unitSeq]
  · obtain ⟨m,rfl⟩ : ∃ m : ℕ, k=m+3 := ⟨k-3, by omega⟩
    simp [D,detThree,row,lag,unitSeq]

theorem Regular.geometric {q : ℕ} {h g : ℕ → ℚ} {a : ℚ}
    (hh : Regular q h) (ha : 0 < a) (t : Update a h g g) :
    Regular (q+1) g := by
  have hs : StepA a (row h) (row g) := update_row t
  refine ⟨t.1.trans hh.one, aGood hh.good ha.le hs, ?_, ?_, ?_⟩
  · intro _ k hk
    have hp : 0 < D (row h 0) (row h 1) (row h 2) := by
      norm_num [row,D,detThree,lag,hh.one]
    exact aGrow3 hh.good ha hs (by decide : 0 < 1) (by decide : 1 < 2) hk hp
  · intro hq j k hj hjk
    exact aGrow2 hh.good ha hs (by decide : 0 < 1) hj hjk
      (hh.first (by omega) (show 1 < k by omega))
  · intro hq i j k hij hjk
    exact aGrow1 hh.good ha hs (Nat.zero_le i) hij hjk
      (hh.second (by omega) (show 0 < j by omega) hjk)

theorem Regular.linear {q : ℕ} {h g : ℕ → ℚ} {b : ℚ}
    (hh : Regular q h) (hb : 0 ≤ b) (t : Update b h h g) :
    Regular q g := by
  have hs : StepB b (row h) (row g) := update_row t
  refine ⟨t.1.trans hh.one, bGood hh.good hb hs, ?_, ?_, ?_⟩
  · intro hq k hk
    exact (hh.first hq hk).trans_le (bMono hh.good hb hs (by decide : 0 < 1) hk)
  · intro hq j k hj hjk
    exact (hh.second hq hj hjk).trans_le (bMono hh.good hb hs hj hjk)
  · intro hq i j k hij hjk
    exact (hh.third hq hij hjk).trans_le (bMono hh.good hb hs hij hjk)



theorem two_eq {h : ℕ → ℚ} (ho : h 0 = 1) (i j : ℕ) :
    R h 0 (i+1) (j+1) = h i * lag h j - lag h i * h j := by
  simp [R,D,detThree,row,lag,ho]

theorem Regular.two {q : ℕ} {h : ℕ → ℚ} (hh : Regular q h) {i j : ℕ} (hij : i < j) :
    0 ≤ h i * lag h j - lag h i * h j := by
  rw [← two_eq hh.one]
  exact hh.good (Nat.zero_lt_succ _) (Nat.succ_lt_succ hij)

theorem Regular.two_strict {q : ℕ} {h : ℕ → ℚ} (hh : Regular q h)
    (hq : 2 ≤ q) {i j : ℕ} (hij : i < j) :
    0 < h i * lag h j - lag h i * h j := by
  rw [← two_eq hh.one]
  exact hh.second hq (Nat.zero_lt_succ _) (Nat.succ_lt_succ hij)

theorem three_eq (h : ℕ → ℚ) (a b c : ℕ) :
    R h (c+2) (b+3) (a+4) =
      detThree (h (a+2)) (h (a+3)) (h (a+4))
        (h (b+1)) (h (b+2)) (h (b+3))
        (h c) (h (c+1)) (h (c+2)) := by
  simp only [R,D,detThree,row,lag]
  ring

theorem Regular.three {q : ℕ} {h : ℕ → ℚ} (hh : Regular q h)
    {a b c : ℕ} (hab : b ≤ a) (hbc : c ≤ b) :
    0 ≤ detThree (h (a+2)) (h (a+3)) (h (a+4))
        (h (b+1)) (h (b+2)) (h (b+3))
        (h c) (h (c+1)) (h (c+2)) := by
  rw [← three_eq]
  exact hh.good (by omega : c+2 < b+3) (by omega : b+3 < a+4)

theorem Regular.three_strict {q : ℕ} {h : ℕ → ℚ} (hh : Regular q h) (hq : 3 ≤ q)
    {a b c : ℕ} (hab : b ≤ a) (hbc : c ≤ b) :
    0 < detThree (h (a+2)) (h (a+3)) (h (a+4))
        (h (b+1)) (h (b+2)) (h (b+3))
        (h c) (h (c+1)) (h (c+2)) := by
  rw [← three_eq]
  exact hh.third hq (by omega : c+2 < b+3) (by omega : b+3 < a+4)

theorem Regular.squares {q : ℕ} {h : ℕ → ℚ} (hh : Regular q h) :
    (2 ≤ q → 0 < h 2 ^ 2 - h 1 * h 3) ∧
    (3 ≤ q → 0 < detThree (h 3) (h 4) (h 5) (h 2) (h 3) (h 4) (h 1) (h 2) (h 3)) := by
  constructor
  · intro hq
    rw [pow_two]
    exact hh.two_strict hq (by decide : 2 < 3)
  · intro hq
    exact hh.three_strict hq (le_refl 1) (le_refl 1)

/-- All minors used in the finite rank-two screen. Use the same result on the
transposed alphabets for the conjugate of (4,3,3) and (4,4,4). -/
theorem Regular.minors {q : ℕ} {h : ℕ → ℚ} (hh : Regular q h) :
    0 ≤ h 4 * h 2 - h 5 * h 1 ∧
    0 ≤ h 3 ^ 2 - h 4 * h 2 ∧
    0 ≤ detThree (h 4) (h 5) (h 6) (h 2) (h 3) (h 4) (h 1) (h 2) (h 3) ∧
    0 ≤ h 4 ^ 2 - h 3 * h 5 ∧
    0 ≤ detThree (h 4) (h 5) (h 6) (h 3) (h 4) (h 5) (h 2) (h 3) (h 4) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [mul_comm (h 4),mul_comm (h 5)]
    exact hh.two (by decide : 2 < 5)
  · rw [pow_two,mul_comm (h 4)]
    exact hh.two (by decide : 3 < 4)
  · exact hh.three (by decide : 1 ≤ 2) (le_refl 1)
  · rw [pow_two]
    exact hh.two (by decide : 4 < 5)
  · exact hh.three (le_refl 2) (le_refl 2)

/-- Multiplication by 1/(1-a*t). -/
def geom (a : ℚ) (h : ℕ → ℚ) : ℕ → ℚ
  | 0 => h 0
  | i+1 => h (i+1) + a * geom a h i

/-- Multiplication by 1+b*t. -/
def lin (b : ℚ) (h : ℕ → ℚ) : ℕ → ℚ
  | 0 => h 0
  | i+1 => h (i+1) + b * h i

def coeffs (as bs : List ℚ) : ℕ → ℚ := bs.foldr lin (as.foldr geom unitSeq)

theorem regular_coeffs (as bs : List ℚ)
    (ha : ∀ a ∈ as, 0 < a) (hb : ∀ b ∈ bs, 0 ≤ b) :
    Regular as.length (coeffs as bs) := by
  unfold coeffs
  induction bs with
  | nil =>
    simp only [List.foldr_nil]
    induction as with
    | nil => exact regular_unit
    | cons a l ih =>
      have h := ih (fun x hx => ha x (List.mem_cons_of_mem _ hx))
      exact h.geometric (ha a List.mem_cons_self) ⟨rfl,fun _ => rfl⟩
  | cons b l ih =>
    have h := ih (fun x hx => hb x (List.mem_cons_of_mem _ hx))
    exact h.linear (hb b List.mem_cons_self) ⟨rfl,fun _ => rfl⟩


end MinorPos

end YoungBand


end


/- Module RankTwoNewton -/
section
open Finset
namespace YoungBand.MinorPos

/-- The sequence is shifted: P 0 is the first power sum. -/
def conv (P h : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ range (n+1), P i * h (n-i)

def Newton (h P : ℕ → ℚ) : Prop :=
  ∀ n : ℕ, conv P h n = ((n+1 : ℕ) : ℚ) * h (n+1)

def zpowSeq (a : ℚ) (j : ℕ) := a^(j+1)

def powers (as bs : List ℚ) (i : ℕ) : ℚ :=
  (as.map (fun a => a^(i+1))).sum - (bs.map (fun b => (-b)^(i+1))).sum

theorem conv_add (P Q h : ℕ → ℚ) (n : ℕ) :
    conv (fun i => P i + Q i) h n = conv P h n + conv Q h n := by
  simp only [conv,add_mul,sum_add_distrib]

theorem conv_sub (P Q h : ℕ → ℚ) (n : ℕ) :
    conv (fun i => P i - Q i) h n = conv P h n - conv Q h n := by
  simp only [conv,sub_mul,sum_sub_distrib]

theorem conv_zero (P h : ℕ → ℚ) : conv P h 0 = P 0 * h 0 := by simp [conv]

theorem conv_update {a : ℚ} {h p g : ℕ → ℚ} (u : Update a h p g)
    (P : ℕ → ℚ) (n : ℕ) :
    conv P g (n+1) = conv P h (n+1) + a * conv P p n := by
  unfold conv
  rw [sum_range_succ, sum_range_succ (fun i => P i * h (n+1-i)),
    Nat.sub_self, u.1, add_right_comm, mul_sum, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [show n+1-i=(n-i)+1 by omega,u.2]
  ring

theorem conv_power (a : ℚ) (g : ℕ → ℚ) (n : ℕ) :
    conv (zpowSeq a) g (n+1) = a * g (n+1) + a * conv (zpowSeq a) g n := by
  unfold conv
  rw [sum_range_succ', Nat.sub_zero, show zpowSeq a 0 = a by simp [zpowSeq], add_comm,
     mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Nat.succ_sub_succ_eq_sub,zpowSeq,zpowSeq,pow_succ]
  ring

theorem Newton.geometric {a : ℚ} {h P g : ℕ → ℚ} (e : Newton h P)
    (u : Update a h g g) : Newton g (fun i => P i + zpowSeq a i) := by
  intro n
  induction n with
  | zero =>
    have e0 := e 0
    rw [conv_zero] at e0
    rw [conv_zero,u.2,u.1]
    simp only [zpowSeq, Nat.cast_one, zero_add,pow_one,one_mul] at e0 ⊢
    rw [add_mul,e0]
  | succ n ih =>
    rw [conv_add] at ih
    rw [conv_add,conv_update u,conv_power,e,u.2 (n+1)]
    push_cast at ih ⊢
    linear_combination a * ih

theorem Newton.linear {b : ℚ} {h P g : ℕ → ℚ} (e : Newton h P)
    (u : Update b h h g) : Newton g (fun i => P i - zpowSeq (-b) i) := by
  intro n
  cases n with
  | zero =>
    have e0 := e 0
    rw [conv_zero] at e0
    rw [conv_zero,u.2,u.1]
    simp only [zpowSeq,Nat.cast_one,zero_add,pow_one,one_mul] at e0 ⊢
    rw [sub_mul,e0]
    ring
  | succ n =>
    rw [conv_sub,conv_update u,conv_update u,conv_power,e,e,u.2]
    push_cast
    ring

theorem newton_coeffs (as bs : List ℚ) :
    Newton (coeffs as bs) (powers as bs) := by
  unfold coeffs
  induction bs with
  | nil =>
    simp only [List.foldr_nil]
    induction as with
    | nil =>
      intro n
      simp [powers,conv,unitSeq]
    | cons a l ih =>
      have hp : powers (a::l) [] = fun i => powers l [] i + zpowSeq a i := by
        funext i
        simp [powers,zpowSeq,add_comm]
      rw [hp]
      exact ih.geometric ⟨rfl,fun _ => rfl⟩
  | cons b l ih =>
    have hp : powers as (b::l) = fun i => powers as l i - zpowSeq (-b) i := by
      funext i
      simp only [powers,List.map_cons,List.sum_cons,zpowSeq]
      ring
    rw [hp]
    exact ih.linear ⟨rfl,fun _ => rfl⟩


theorem Newton.jet {h P : ℕ → ℚ} (e : Newton h P) (one : h 0 = 1) :
    h 1 = P 0 ∧
    2*h 2 = P 0*h 1 + P 1 ∧
    3*h 3 = P 0*h 2 + P 1*h 1 + P 2 ∧
    4*h 4 = P 0*h 3 + P 1*h 2 + P 2*h 1 + P 3 ∧
    5*h 5 = P 0*h 4 + P 1*h 3 + P 2*h 2 + P 3*h 1 + P 4 ∧
    6*h 6 = P 0*h 5 + P 1*h 4 + P 2*h 3 + P 3*h 2 + P 4*h 1 + P 5 := by
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  have e4 := e 4
  have e5 := e 5
  norm_num [conv,Finset.sum_range_succ,one] at e0 e1 e2 e3 e4 e5
  exact ⟨e0.symm,e1.symm,e2.symm,e3.symm,e4.symm,e5.symm⟩

theorem Newton.compare {h P g Q : ℕ → ℚ} {δ ℓ : ℚ}
    (e : Newton h P) (e' : Newton g Q) (one : h 0 = 1) (one' : g 0 = 1)
    (p0 : Q 0 = P 0) (p1 : Q 1 = P 1) (p2 : Q 2 = P 2)
    (p3 : Q 3 = P 3 + 4*δ) (p4 : Q 4 = P 4) (p5 : Q 5 = P 5 + 6*ℓ*δ) :
    g 1 = h 1 ∧ g 2 = h 2 ∧ g 3 = h 3 ∧
    g 4 = h 4 + δ ∧ g 5 = h 5 + h 1*δ ∧ g 6 = h 6 + (h 2+ℓ)*δ := by
  obtain ⟨a1,a2,a3,a4,a5,a6⟩ := e.jet one
  have t := e'.jet one'
  rw [p0,p1,p2,p3,p4,p5] at t
  obtain ⟨b1,b2,b3,b4,b5,b6⟩ := t
  have h1 : g 1 = h 1 := b1.trans a1.symm
  rw [h1] at b2 b3 b4 b5 b6
  have h2 : g 2 = h 2 := by linarith only [a2,b2]
  rw [h2] at b3 b4 b5 b6
  have h3 : g 3 = h 3 := by linarith only [a3,b3]
  rw [h3] at b4 b5 b6
  have h4 : g 4 = h 4 + δ := by linarith only [a4,b4]
  rw [h4] at b5 b6
  have h5 : g 5 = h 5 + h 1*δ := by
    linear_combination (b5 - a5 - δ*a1)/5
  rw [h5] at b6
  have h6 : g 6 = h 6 + (h 2+ℓ)*δ := by
    linear_combination (b6 - a6 - δ*a2)/6
  exact ⟨h1,h2,h3,h4,h5,h6⟩


end YoungBand.MinorPos


end


/- Module RankTwoSquare -/
section
namespace YoungBand

theorem schurSquare3_threeFactors (a b c : ℚ) :
    let e1 := a+b+c
    let e2 := a*b+a*c+b*c
    let e3 := a*b*c
    let h1 := e1
    let h2 := e1*h1-e2
    let h3 := e1*h2-e2*h1+e3
    let h4 := e1*h3-e2*h2+e3*h1
    let h5 := e1*h4-e2*h3+e3*h2
    detThree h3 h4 h5 h2 h3 h4 h1 h2 h3=(a*b*c)^3 := by
  dsimp [detThree]
  ring

theorem schurSquare3_twoFactors (A U h1 h2 : ℚ) :
    let h3 := A*h2-U*h1
    let h4 := A*h3-U*h2
    let h5 := A*h4-U*h3
    detThree h3 h4 h5 h2 h3 h4 h1 h2 h3=0 := by
  dsimp [detThree]
  ring

theorem schurSquare2_twoFactors (a b : ℚ) :
    let h1 := a+b
    let h2 := (a+b)*h1-a*b
    let h3 := (a+b)*h2-a*b*h1
    h2^2-h1*h3=(a*b)^2 := by
  dsimp
  ring

theorem schurSquare2_oneFactor (A h1 : ℚ) :
    let h2 := A*h1
    let h3 := A*h2
    h2^2-h1*h3=0 := by
  dsimp
  ring

end YoungBand

end


/- Module RankTwoActualPos -/
section
open Finset
namespace YoungBand
open MinorPos

def frobH (μ : YoungDiagram) : ℕ → ℚ :=
  coeffs ((List.range (durfee μ)).map (frobX μ)) ((List.range (durfee μ)).map (frobY μ))

theorem frobH_regular (μ : YoungDiagram) : Regular (durfee μ) (frobH μ) := by
  let as := (List.range (durfee μ)).map (frobX μ)
  let bs := (List.range (durfee μ)).map (frobY μ)
  have ha : ∀ a ∈ as, 0 < a := by
    intro a h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact frobX_pos μ i
  have hb : ∀ b ∈ bs, 0 ≤ b := by
    intro b h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact (frobY_pos μ i).le
  have h := regular_coeffs as bs ha hb
  rw [show as.length = durfee μ by simp [as]] at h
  exact h

private theorem range_map_sum (f : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

theorem frobH_newton (μ : YoungDiagram) :
    Newton (frobH μ) (fun i => frobShift μ (i+1)) := by
  have hh : powers ((List.range (durfee μ)).map (frobX μ))
      ((List.range (durfee μ)).map (frobY μ)) = fun i => frobShift μ (i+1) := by
    funext i
    simp only [powers,List.map_map,range_map_sum,Function.comp_apply,
      frobShift,Finset.sum_sub_distrib]
  rw [← hh]
  exact newton_coeffs _ _

theorem frobH_one (μ : YoungDiagram) : frobH μ 1 = μ.cells.card :=
  ((frobH_newton μ).jet (frobH_regular μ).one).1.trans (frobShift_1 μ)

theorem frobH_two (μ : YoungDiagram) :
    frobH μ 2 = (μ.cells.card:ℚ)^2/2 + boxPow μ 1 := by
  have h := ((frobH_newton μ).jet (frobH_regular μ).one).2.1
  rw [frobShift_1,frobH_one,frobShift_2] at h
  simp only [boxPow,pow_one]
  linarith

theorem frobH_compare {μ ν : YoungDiagram} {δ ℓ : ℚ}
    (hn : μ.cells.card = ν.cells.card)
    (h1 : boxPow μ 1 = boxPow ν 1)
    (h2 : boxPow μ 2 = boxPow ν 2)
    (h3 : boxPow ν 3 - boxPow μ 3 = δ)
    (h4 : boxPow μ 4 = boxPow ν 4)
    (h5 : boxPow ν 5 - boxPow μ 5 = (ℓ - 5/6)*δ) :
    frobH ν 1 = frobH μ 1 ∧ frobH ν 2 = frobH μ 2 ∧ frobH ν 3 = frobH μ 3 ∧
    frobH ν 4 = frobH μ 4 + δ ∧ frobH ν 5 = frobH μ 5 + frobH μ 1*δ ∧
    frobH ν 6 = frobH μ 6 + (frobH μ 2+ℓ)*δ := by
  simp only [boxPow,pow_one] at h1 h2 h3 h4 h5
  apply Newton.compare (frobH_newton μ) (frobH_newton ν)
      (frobH_regular μ).one (frobH_regular ν).one
  · rw [frobShift_1,frobShift_1,hn]
  · rw [frobShift_2,frobShift_2,h1]
  · rw [frobShift_3,frobShift_3,hn,h2]
  · rw [frobShift_4,frobShift_4,h1]
    linear_combination 4*h3
  · rw [frobShift_5,frobShift_5,hn,h2,h4]
  · rw [frobShift_6,frobShift_6,h1]
    linear_combination 6*h5 + 5*h3

theorem frobH_agree5 {μ ν : YoungDiagram} (hn : μ.cells.card = ν.cells.card)
    (h1 : boxPow μ 1 = boxPow ν 1) (h2 : boxPow μ 2 = boxPow ν 2)
    (h3 : boxPow μ 3 = boxPow ν 3) (h4 : boxPow μ 4 = boxPow ν 4) :
    frobH μ 1 = frobH ν 1 ∧ frobH μ 2 = frobH ν 2 ∧ frobH μ 3 = frobH ν 3 ∧
    frobH μ 4 = frobH ν 4 ∧ frobH μ 5 = frobH ν 5 := by
  have a := (frobH_newton μ).jet (frobH_regular μ).one
  have b := (frobH_newton ν).jet (frobH_regular ν).one
  simp only [boxPow,pow_one] at h1 h2 h3 h4
  norm_num only [frobShift_1,frobShift_2,frobShift_3,frobShift_4,frobShift_5,
    hn,h1,h2,h3,h4] at a b
  obtain ⟨a1,a2,a3,a4,a5,_⟩ := a
  obtain ⟨b1,b2,b3,b4,b5,_⟩ := b
  have e1 : frobH μ 1 = frobH ν 1 := a1.trans b1.symm
  rw [e1] at a2 a3 a4 a5
  have e2 : frobH μ 2 = frobH ν 2 := by linarith only [a2,b2]
  rw [e2] at a3 a4 a5
  have e3 : frobH μ 3 = frobH ν 3 := by linarith only [a3,b3]
  rw [e3] at a4 a5
  have e4 : frobH μ 4 = frobH ν 4 := by linarith only [a4,b4]
  rw [e4] at a5
  exact ⟨e1,e2,e3,e4,by linarith only [a5,b5]⟩


private theorem geom_succ (a : ℚ) (h : ℕ → ℚ) (i : ℕ) :
    geom a h (i+1) = h (i+1) + a*geom a h i := rfl

private theorem lin_succ (a : ℚ) (h : ℕ → ℚ) (i : ℕ) :
    lin a h (i+1) = h (i+1) + a*h i := rfl

private theorem lin_geom_comm (b a : ℚ) (h : ℕ → ℚ) :
    lin b (geom a h) = geom a (lin b h) := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [geom_succ a (lin b h) n, ← ih]
    cases n with
    | zero => simp [lin,geom]; ring
    | succ n =>
      rw [lin_succ b (geom a h) (n+1),geom_succ a h (n+1),
        lin_succ b h (n+1),lin_succ b (geom a h) n,geom_succ a h n]
      ring

private theorem two_geom_rec (a b : ℚ) (s : ℕ → ℚ) (m : ℕ) :
    let h := geom a (geom b s)
    h (m+2) = (a+b)*h (m+1) - a*b*h m + s (m+2) := by
  dsimp only
  rw [geom_succ a _ (m+1),geom_succ b _ (m+1),geom_succ a _ m]
  ring

theorem frobH_two_rec {μ : YoungDiagram} (hd : durfee μ = 2) (m : ℕ) :
    frobH μ (m+3) = (frobX μ 0 + frobX μ 1) * frobH μ (m+2) -
      (frobX μ 0 * frobX μ 1) * frobH μ (m+1) := by
  simp only [frobH,hd,show List.range 2 = [0,1] from rfl, List.map_cons,List.map_nil,
     coeffs,List.foldr_cons,List.foldr_nil,lin_geom_comm]
  have eq := two_geom_rec (frobX μ 0) (frobX μ 1)
      (lin (frobY μ 0) (lin (frobY μ 1) unitSeq)) (m+1)
  have hz : lin (frobY μ 0) (lin (frobY μ 1) unitSeq) (m+1+2) = 0 := by
    simp [lin,unitSeq]
  dsimp only at eq
  rw [hz,add_zero] at eq
  exact eq

theorem frobH_two_start {μ : YoungDiagram} (hd : durfee μ = 2) :
    frobH μ 1 = frobX μ 0 + frobX μ 1 + (frobY μ 0 + frobY μ 1) ∧
    frobH μ 2 = frobH μ 1 * (frobX μ 0 + frobX μ 1) -
      frobX μ 0 * frobX μ 1 + frobY μ 0 * frobY μ 1 := by
  simp only [frobH,hd,show List.range 2 = [0,1] from rfl,List.map_cons,List.map_nil,
    coeffs,List.foldr_cons,List.foldr_nil,lin,geom,unitSeq]
  norm_num
  constructor <;> ring

theorem frobH_s22_iff (μ : YoungDiagram) :
    0 < frobH μ 2 ^ 2 - frobH μ 1 * frobH μ 3 ↔ 2 ≤ durfee μ := by
  refine ⟨?_, (frobH_regular μ).squares.1⟩
  intro hp
  by_contra hn
  rcases (show durfee μ = 0 ∨ durfee μ = 1 by omega) with he | he
  · norm_num [frobH,he,coeffs,unitSeq] at hp
  · have z : frobH μ 2 ^ 2 - frobH μ 1 * frobH μ 3 = 0 := by
      simp only [frobH,he,show List.range 1 = [0] from rfl,List.map_cons,List.map_nil,
          coeffs,List.foldr_cons,List.foldr_nil,lin,geom,unitSeq]
      norm_num
      ring
    exact hp.ne' z

theorem frobH_s333_zero {μ : YoungDiagram} (hd : durfee μ = 2) :
    detThree (frobH μ 3) (frobH μ 4) (frobH μ 5)
      (frobH μ 2) (frobH μ 3) (frobH μ 4)
      (frobH μ 1) (frobH μ 2) (frobH μ 3) = 0 := by
  have he := schurSquare3_twoFactors (frobX μ 0 + frobX μ 1)
    (frobX μ 0 * frobX μ 1) (frobH μ 1) (frobH μ 2)
  rw [show frobH μ 5 = _ from frobH_two_rec hd 2,
      show frobH μ 4 = _ from frobH_two_rec hd 1,
      show frobH μ 3 = _ from frobH_two_rec hd 0]
  exact he

theorem frobH_rank_of_equal {μ ν : YoungDiagram} (hd : durfee μ = 2)
    (hn : μ.cells.card = ν.cells.card)
    (h1 : boxPow μ 1 = boxPow ν 1) (h2 : boxPow μ 2 = boxPow ν 2)
    (h3 : boxPow μ 3 = boxPow ν 3) (h4 : boxPow μ 4 = boxPow ν 4) :
    durfee ν = 2 := by
  obtain ⟨a,b,c,d,e⟩ := frobH_agree5 hn h1 h2 h3 h4
  have hp := (frobH_s22_iff μ).mpr hd.ge
  rw [a,b,c] at hp
  have hlo := (frobH_s22_iff ν).mp hp
  have hz := frobH_s333_zero hd
  rw [a,b,c,d,e] at hz
  by_contra hne
  exact ((frobH_regular ν).squares.2 (by omega)).ne' hz


end YoungBand


end


/- Module RankTwoKillScale -/
section
namespace YoungBand

def rankTwoScaledPair (n E u J δ ell : ℚ) : ℚ × ℚ :=
  let h2 := 2*n^2+4*J
  let h3 := 2*E*h2-2*n*u
  let h4 := 2*E*h3-u*h2
  let h5 := 2*E*h4-u*h3
  let h6 := 2*E*h5-u*h4
  let h4' := h4+16*δ
  let h5' := h5+32*n*δ
  let h6' := 90*(h6+16*h2*δ)+64*ell*δ
  (h4'^2-h3*h5',90*(h4'^3-2*h3*h4'*h5'+h2*h5'^2)+(h3^2-h2*h4')*h6')

theorem rankTwo_scaled_pair (n A U J δ ℓ : ℚ) :
    let h2 := n^2/2+J
    let h3 := A*h2-U*n
    let real4 := A*h3-U*h2
    let real5 := A*real4-U*h3
    let real6 := A*real5-U*real4
    let h4 := real4+δ
    let h5 := real5+n*δ
    let h6 := real6+(h2+ℓ)*δ
    rankTwoScaledPair n A (4*U) J δ (90*ℓ) =
      (256*(h4^2-h3*h5),368640*detThree h4 h5 h6 h3 h4 h5 h2 h3 h4) := by
  dsimp [rankTwoScaledPair,detThree]
  congr 1 <;> ring

def rankTwoUnshifted (n A a c : ℕ) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
    let B : ℕ := n-A
    let b : ℤ := (A:ℤ)-a-1
    let d : ℤ := (B:ℤ)-c-1
    let (j1,q1,r1) := side2 a b
    let (j2,q2,r2) := side2 c d
    let J := j1-j2
    let C := q1+q2
    let δ := (4*(n:ℤ)+82)*J-2*(r1-r2)
    let ell := -6*C+3*(n:ℤ)^2+265*n+15741
    ((2*(a:ℤ)+1)*(2*b+1),(2*(c:ℤ)+1)*(2*d+1),J,C,δ,ell)

theorem rankTwo_det_scaled (n A a c : ℕ) (swap : Bool) :
    let (u,v,J,_,δ,ell) := rankTwoUnshifted n A a c
    let x := rankTwoDetPair n A a c swap
    ((x.1:ℚ),(x.2:ℚ)) =
      (if swap then rankTwoScaledPair n (n-A:ℕ) v (-J) (-δ) ell
        else rankTwoScaledPair n A u J δ ell) := by
  cases swap <;> simp only [rankTwoDetPair,rankTwoUnshifted,rankTwoScaledPair,
    Bool.false_eq_true, ite_false, ite_true, Id.run_pure, pure, bind, Id.run,
    Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_pow,Int.cast_neg,Int.cast_ofNat,
    Int.cast_natCast, Int.cast_ofNat_Int]

end YoungBand


end


/- Module RankTwoActualDet -/
section
namespace YoungBand

def RankMinorPayload (n b A U δ ℓ : ℚ) : Prop :=
  let h3 := A*b-U*n
  let c4 := A*h3-U*b
  let c5 := A*c4-U*h3
  let c6 := A*c5-U*c4
  let h4 := c4 + δ
  let h5 := c5 + n*δ
  let h6 := c6 + (b+ℓ)*δ
  0 ≤ h4*b-h5*n ∧ 0 ≤ h3^2-h4*b ∧
  0 ≤ detThree h4 h5 h6 b h3 h4 n b h3 ∧
  0 ≤ h4^2-h3*h5 ∧ 0 ≤ detThree h4 h5 h6 h3 h4 h5 b h3 h4

theorem payload_to_det {A B U V δ ℓ : ℚ}
    (p : RankMinorPayload (A+B) ((A+B)*A-U+V) A U δ ℓ)
    (q : RankMinorPayload (B+A) ((B+A)*B-V+U) B V (-δ) ℓ) :
    RankTwoDetNonneg A B U V δ ℓ := by
  unfold RankMinorPayload at p q
  unfold RankTwoDetNonneg
  dsimp only at p q ⊢
  refine ⟨p.1,p.2.1,p.2.2.1,?_⟩
  have h := q.2.2.1
  have e₁ := (rankTwo_schur A B U V δ ℓ).2.2.2.2
  have e₂ := (rankTwo_schur B A V U (-δ) ℓ).2.2.2.1
  rw [e₁]
  rw [e₂] at h
  convert h using 1
  ring

theorem payload_to_scaled {n A U J δ ℓ : ℚ}
    (p : RankMinorPayload n (n^2/2+J) A U δ ℓ) :
    0 ≤ (rankTwoScaledPair n A (4*U) J δ (90*ℓ)).1 ∧
    0 ≤ (rankTwoScaledPair n A (4*U) J δ (90*ℓ)).2 := by
  have h := rankTwo_scaled_pair n A U J δ ℓ
  dsimp only at h
  rw [h]
  exact ⟨mul_nonneg (by norm_num) p.2.2.2.1, mul_nonneg (by norm_num) p.2.2.2.2⟩

section
variable {μ ν : YoungDiagram} {δ ℓ : ℚ}
    (hd : durfee μ = 2)
    (hn : μ.cells.card = ν.cells.card)
    (h1 : boxPow μ 1 = boxPow ν 1)
    (h2 : boxPow μ 2 = boxPow ν 2)
    (h3 : boxPow ν 3 - boxPow μ 3 = δ)
    (h4 : boxPow μ 4 = boxPow ν 4)
    (h5 : boxPow ν 5 - boxPow μ 5 = (ℓ - 5/6)*δ)
include hd hn h1 h2 h3 h4 h5

theorem frobH_payload :
    RankMinorPayload (frobH μ 1) (frobH μ 2)
      (frobX μ 0 + frobX μ 1) (frobX μ 0 * frobX μ 1) δ ℓ := by
  obtain ⟨a,b,c,d,e,f⟩ := frobH_compare hn h1 h2 h3 h4 h5
  have ht := (frobH_regular ν).minors
  rw [a,b,c,d,e,f] at ht
  have h₆ : frobH μ 6 = (frobX μ 0 + frobX μ 1)*frobH μ 5 -
      (frobX μ 0 * frobX μ 1)*frobH μ 4 := frobH_two_rec hd 3
  have h₅ : frobH μ 5 = (frobX μ 0 + frobX μ 1)*frobH μ 4 -
      (frobX μ 0 * frobX μ 1)*frobH μ 3 := frobH_two_rec hd 2
  have h₄ : frobH μ 4 = (frobX μ 0 + frobX μ 1)*frobH μ 3 -
      (frobX μ 0 * frobX μ 1)*frobH μ 2 := frobH_two_rec hd 1
  have h₃ : frobH μ 3 = (frobX μ 0 + frobX μ 1)*frobH μ 2 -
      (frobX μ 0 * frobX μ 1)*frobH μ 1 := frobH_two_rec hd 0
  rw [h₆,h₅,h₄,h₃] at ht
  exact ht

theorem frobH_payload_swap :
    RankMinorPayload (frobH μ.transpose 1) (frobH μ.transpose 2)
      (frobY μ 0 + frobY μ 1) (frobY μ 0 * frobY μ 1) (-δ) ℓ := by
  rw [← frobX_transpose,← frobX_transpose]
  apply frobH_payload (ν:=ν.transpose)
  · rw [durfee_transpose,hd]
  · rw [young_card_transpose,young_card_transpose,hn]
  · rw [young_boxPow_transpose,young_boxPow_transpose,h1]
  · rw [young_boxPow_transpose,young_boxPow_transpose,h2]
  · rw [young_boxPow_transpose,young_boxPow_transpose]
    linear_combination -h3
  · rw [young_boxPow_transpose,young_boxPow_transpose,h4]
  · rw [young_boxPow_transpose,young_boxPow_transpose]
    linear_combination -h5

theorem frobH_det_nonneg :
    RankTwoDetNonneg (frobX μ 0+frobX μ 1) (frobY μ 0+frobY μ 1)
      (frobX μ 0*frobX μ 1) (frobY μ 0*frobY μ 1) δ ℓ := by
  have p := frobH_payload hd hn h1 h2 h3 h4 h5
  have q := frobH_payload_swap hd hn h1 h2 h3 h4 h5
  obtain ⟨a,b⟩ := frobH_two_start hd
  obtain ⟨c,d⟩ := frobH_two_start (show durfee μ.transpose = 2 by simpa using hd)
  rw [b,a] at p
  rw [d,c,frobX_transpose,frobX_transpose,frobY_transpose,frobY_transpose] at q
  exact payload_to_det p q

theorem frobH_kill_nonneg :
    let n : ℚ := μ.cells.card
    let J := boxPow μ 1
    let A := frobX μ 0+frobX μ 1
    let U := frobX μ 0*frobX μ 1
    let B := frobY μ 0+frobY μ 1
    let V := frobY μ 0*frobY μ 1
    0 ≤ (rankTwoScaledPair n A (4*U) J δ (90*ℓ)).1 ∧
    0 ≤ (rankTwoScaledPair n A (4*U) J δ (90*ℓ)).2 ∧
    0 ≤ (rankTwoScaledPair n B (4*V) (-J) (-δ) (90*ℓ)).2 := by
  have p := frobH_payload hd hn h1 h2 h3 h4 h5
  have q := frobH_payload_swap hd hn h1 h2 h3 h4 h5
  rw [frobH_one,frobH_two] at p q
  rw [young_card_transpose,young_boxPow_transpose,pow_one,neg_one_mul] at q
  exact ⟨(payload_to_scaled p).1,(payload_to_scaled p).2,(payload_to_scaled q).2⟩
end

end YoungBand


end


/- Module RankTwoSmallPos -/
section
open Finset
namespace YoungBand

theorem frobH_agree3 {μ ν : YoungDiagram} (hn : μ.cells.card = ν.cells.card)
    (h1 : boxPow μ 1 = boxPow ν 1) (h2 : boxPow μ 2 = boxPow ν 2) :
    frobH μ 1 = frobH ν 1 ∧ frobH μ 2 = frobH ν 2 ∧ frobH μ 3 = frobH ν 3 := by
  have e1 : frobH μ 1 = frobH ν 1 := by rw [frobH_one,frobH_one,hn]
  have e2 : frobH μ 2 = frobH ν 2 := by rw [frobH_two,frobH_two,hn,h1]
  have a := ((frobH_newton μ).jet (frobH_regular μ).one).2.2.1
  have b := ((frobH_newton ν).jet (frobH_regular ν).one).2.2.1
  simp only [boxPow,pow_one] at h1 h2
  norm_num only [frobShift_1,frobShift_2,frobShift_3,hn,h1,h2,e1,e2] at a b
  exact ⟨e1,e2,by linarith only [a,b]⟩

theorem rank_bound_one {μ ν : YoungDiagram} (hd : durfee μ ≤ 1)
    (hn : μ.cells.card = ν.cells.card) (h1 : boxPow μ 1 = boxPow ν 1)
    (h2 : boxPow μ 2 = boxPow ν 2) : durfee ν ≤ 1 := by
  obtain ⟨a,b,c⟩ := frobH_agree3 hn h1 h2
  by_contra! h
  have hp := (frobH_s22_iff ν).mpr h
  rw [← a,← b,← c] at hp
  have hq := (frobH_s22_iff μ).mp hp
  omega

private theorem small_power {μ : YoungDiagram} (hd : durfee μ = 1) :
    frobX μ 0 + frobY μ 0 = μ.cells.card ∧
    frobX μ 0 ^ 2 - frobY μ 0 ^ 2 = 2 * boxPow μ 1 := by
  have h := frobShift_1 μ
  have k := frobShift_2 μ
  simp [frobShift,hd] at h k
  simp only [boxPow,pow_one]
  exact ⟨h,k⟩

theorem rank_equal_one {μ ν : YoungDiagram} (hd : durfee μ ≤ 1)
    (hn : μ.cells.card = ν.cells.card) (h1 : boxPow μ 1 = boxPow ν 1)
    (h2 : boxPow μ 2 = boxPow ν 2) : μ = ν := by
  have he := rank_bound_one hd hn h1 h2
  have hzero (x : YoungDiagram) (hx : durfee x = 0) : (x.cells.card : ℚ) = 0 := by
    rw [← frobShift_1]
    simp [frobShift,hx]
  have hpos (x : YoungDiagram) (hx : durfee x = 1) : 0 < (x.cells.card : ℚ) := by
    rw [← (small_power hx).1]
    exact add_pos (frobX_pos _ _) (frobY_pos _ _)
  have hd' : durfee μ = durfee ν := by
    rcases (show durfee μ = 0 ∨ durfee μ = 1 by omega) with hμ | hμ <;>
      rcases (show durfee ν = 0 ∨ durfee ν = 1 by omega) with hν | hν
    · exact hμ.trans hν.symm
    · have t := hzero μ hμ
      rw [hn] at t
      exact ((hpos ν hν).ne' t).elim
    · have t := hzero ν hν
      rw [← hn] at t
      exact ((hpos μ hμ).ne' t).elim
    · exact hμ.trans hν.symm
  by_cases hμ : durfee μ = 0
  · exact frob_ext hd' (by intro i hi; omega) (by intro i hi; omega)
  have hμ1 : durfee μ = 1 := by omega
  have hν1 : durfee ν = 1 := by omega
  obtain ⟨a,b⟩ := small_power hμ1
  obtain ⟨c,d⟩ := small_power hν1
  rw [hn] at a
  rw [h1] at b
  have hdiff : frobX μ 0 - frobY μ 0 = frobX ν 0 - frobY ν 0 := by
    apply mul_left_cancel₀ (hpos ν hν1).ne'
    conv_lhs => rw [← a]
    conv_rhs => rw [← c]
    linear_combination b-d
  apply frob_ext hd'
  · intro i hi
    rw [show i=0 by omega]
    linarith only [a,c,hdiff]
  · intro i hi
    rw [show i=0 by omega]
    linarith only [a,c,hdiff]

end YoungBand


end


/- Module RankTwoKillCast -/
section
namespace YoungBand

theorem rankTwo_integer_det_nonneg {n A a b c d : ℤ}
    (hb : 0 ≤ b) (hab : b < a) (hd : 0 ≤ d) (hcd : d < c)
    (hA : A = a+b+1) (hn : n = a+b+c+d+2)
    (h :
     let J := rankTwoJ a b c d
     let q := rankTwoC2 a b c d
     let δ := rankTwoDelta n J (rankTwoC3 a b c d)
     let L := rankTwoEll90 n q
     0 ≤ (rankTwoScaledPair n A (4*(halfShift a*halfShift b)) J δ L).1 ∧
     0 ≤ (rankTwoScaledPair n A (4*(halfShift a*halfShift b)) J δ L).2 ∧
     0 ≤ (rankTwoScaledPair n (c+d+1:ℤ) (4*(halfShift c*halfShift d)) (-(J:ℚ)) (-(δ:ℚ)) L).2) :
    rankTwoFrontierMalformed (n.toNat,A.toNat,a.toNat,c.toNat) = false := by
  obtain ⟨hnz,hAz,haz,hcz,hbz,hBz,hdz,hBNz⟩ := rankTwoInputs_cast hb hab hd hcd hA hn
  have hNew : rankTwoUnshifted n.toNat A.toNat a.toNat c.toNat =
    (rankTwoProd4 a b, rankTwoProd4 c d, rankTwoJ a b c d, rankTwoC2 a b c d,
      rankTwoDelta n (rankTwoJ a b c d) (rankTwoC3 a b c d),
      rankTwoEll90 n (rankTwoC2 a b c d)) := by
    unfold rankTwoUnshifted
    dsimp only
    have hdz' : ((n.toNat-A.toNat : ℕ):ℤ)-c.toNat-1=d := by rw [hBNz,hcz]; ring
    rw [hbz,hdz',haz,hcz,hnz]
    rfl
  have hF := rankTwo_det_scaled n.toNat A.toNat a.toNat c.toNat false
  have hT := rankTwo_det_scaled n.toNat A.toNat a.toNat c.toNat true
  simp only [hNew,Bool.false_eq_true,ite_false,ite_true,← Int.cast_natCast (R:=ℚ),hnz,hAz,hBNz] at hF hT
  have ep := congrArg Prod.fst hF
  have eq := congrArg Prod.snd hF
  have er := congrArg Prod.snd hT
  dsimp only at ep eq er h
  have ep4 : (rankTwoProd4 a b:ℚ)=4*(halfShift a*halfShift b) := by
    linarith [rankTwoProd4_cast a b]
  have es4 : (rankTwoProd4 c d:ℚ)=4*(halfShift c*halfShift d) := by
    linarith [rankTwoProd4_cast c d]
  rw [ep4] at ep eq
  rw [es4] at er
  have p : 0 ≤ (rankTwoDetPair n.toNat A.toNat a.toNat c.toNat false).1 :=
    (Int.cast_nonneg_iff (R:=ℚ)).mp (by rw [ep]; exact h.1)
  have q : 0 ≤ (rankTwoDetPair n.toNat A.toNat a.toNat c.toNat false).2 :=
    (Int.cast_nonneg_iff (R:=ℚ)).mp (by rw [eq]; exact h.2.1)
  have r : 0 ≤ (rankTwoDetPair n.toNat A.toNat a.toNat c.toNat true).2 :=
    (Int.cast_nonneg_iff (R:=ℚ)).mp (by rw [er]; exact h.2.2)
  simp only [rankTwoFrontierMalformed,decide_eq_false_iff_not,not_or]
  exact ⟨not_lt.mpr p,not_lt.mpr q,not_lt.mpr r⟩

end YoungBand

end


/- Module RankTwoAssembly -/
section
open scoped BigOperators
namespace YoungBand

def RankTwoDirectCertificate : Prop :=
  ∀ {n A a c : ℕ} {s : RankTwoSig}, n ≤ 107 → RankTwoIndices n A a c →
    rankTwoWeakScreen n A a c = some s → rankTwoFrontierMalformed (n,A,a,c) = true

theorem rankTwo_no_reflected (cover : RankTwoDirectCertificate)
    {μ ν : YoungDiagram} (hd : durfee μ = 2) (_ha : 10 ≤ μ.cells.card)
    (hn : μ.cells.card = ν.cells.card)
    (hs : ∀ j, (publishedDeletions μ j).ncard = (publishedDeletions ν j).ncard)
    (h1 : boxPow μ 1 = boxPow ν 1) (hJ : boxPow μ 1 ≠ 0)
    (hdlt : boxPow μ 3 < boxPow ν 3) : False := by
  have h2 : boxPow μ 2 = boxPow ν 2 := (deletion_profile_content_any_size hn hs).1
  have h4 : boxPow μ 4 = boxPow ν 4 := deletion_profile_fourth hn hs
  have hbase := (deletion_profile_early_branch hn hs h1 h4).2
  rcases hbase with heq | ⟨h3,h5'⟩
  · linarith
  rw [boxPow_zero] at h3 h5'
  have h5 := h5' hJ
  let δ := boxPow ν 3-boxPow μ 3
  let ℓ := (-6*boxPow μ 2+3*(μ.cells.card:ℚ)^2+265*μ.cells.card+15741)/90
  have hf : boxPow ν 5 - boxPow μ 5 = (ℓ-5/6)*δ := by
    dsimp [ℓ,δ]
    linear_combination -h5/90
  have hdet := frobH_det_nonneg hd hn h1 h2 (show boxPow ν 3-boxPow μ 3=δ from rfl) h4 hf
  have hkill := frobH_kill_nonneg hd hn h1 h2 (show boxPow ν 3-boxPow μ 3=δ from rfl) h4 hf
  have hall := rankTwo_integral_branch hd h1 h3 h5
  let n : ℤ := μ.cells.card
  let a : ℤ := frobArm μ 0
  let b : ℤ := frobArm μ 1
  let c : ℤ := frobLeg μ 0
  let d : ℤ := frobLeg μ 1
  let A := a+b+1
  let J := rankTwoJ a b c d
  let Q := rankTwoC2 a b c d
  let R := rankTwoC3 a b c d
  let dz := rankTwoDelta n J R
  let ez := rankTwoEll90 n Q
  have hnc : n = a+b+c+d+2 := by
    dsimp [n,a,b,c,d]
    exact_mod_cast frobTwo_card hd
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hdd : 0 ≤ d := by dsimp [d]; positivity
  have hab : b < a := by
    dsimp [a,b]
    exact_mod_cast frobArm_lt (μ:=μ) (show 0<1 by decide) (by omega : 1<durfee μ)
  have hcd : d < c := by
    dsimp [c,d]
    exact_mod_cast frobLeg_lt (μ:=μ) (show 0<1 by decide) (by omega : 1<durfee μ)
  obtain ⟨eJ,eQ,eR⟩ : (J:ℚ)=boxPow μ 1 ∧ (Q:ℚ)=boxPow μ 2 ∧ (R:ℚ)=boxPow μ 3 :=
    rankTwo_coords_correct hd
  have eN : (n:ℚ) = (μ.cells.card:ℚ) := by simp [n]
  have eδ : (dz:ℚ)=δ := by
    unfold dz
    rw [rankTwoDelta_cast,eN,eJ,eR]
    exact h3.symm
  have eℓ : (ez:ℚ)=90*ℓ := by
    unfold ez
    rw [rankTwoEll90_cast,eN,eQ]
    dsimp [ℓ]
    ring
  have x0 : halfShift a=frobX μ 0 := by simp [halfShift,frobX,a]
  have x1 : halfShift b=frobX μ 1 := by simp [halfShift,frobX,b]
  have y0 : halfShift c=frobY μ 0 := by simp [halfShift,frobY,c]
  have y1 : halfShift d=frobY μ 1 := by simp [halfShift,frobY,d]
  have eA : (A:ℚ)=frobX μ 0+frobX μ 1 := by
    rw [show A=a+b+1 from rfl,rankTwoSideSum_cast,x0,x1]
  have eB : ((c+d+1:ℤ):ℚ)=frobY μ 0+frobY μ 1 := by
    rw [rankTwoSideSum_cast,y0,y1]
  have hJz : J ≠ 0 := by
    intro hh
    rw [hh,Int.cast_zero] at eJ
    exact hJ eJ.symm
  have hdz : 0 < dz := by
    have h : 0 < (dz:ℚ) := by rw [eδ]; exact sub_pos.mpr hdlt
    exact_mod_cast h
  have hdet' : RankTwoShiftBounds (halfShift a) (halfShift b) (halfShift c) (halfShift d) := by
    rw [x0,x1,y0,y1]
    apply rankTwoShift_of_det
    have eδ' := frobTwo_p1 hd
    rw [show (frobX μ 0+frobX μ 1)+(frobY μ 0+frobY μ 1)=(μ.cells.card:ℚ) by linarith [eδ']]
    obtain ⟨hJ',hQ',hR'⟩ := rankTwo_correct_shift hd
    rw [hJ',hQ',hR',← h3]
    exact hdet
  have h107 := rankTwoShift_size hb hab hdd hcd hnc hdz hdet'
  have hidx := rankTwoIndices_int hb hab hdd hcd (show A=a+b+1 from rfl) hnc
  have hscr := rankTwoWeakScreen_shifted hb hab hdd hcd (show A=a+b+1 from rfl) hnc hdet' hJz hdz hall
  have ht := cover h107 hidx hscr
  have hnneg := rankTwo_integer_det_nonneg hb hab hdd hcd (show A=a+b+1 from rfl) hnc (by
    dsimp only
    change 0 ≤ (rankTwoScaledPair n A (4*(halfShift a*halfShift b)) J dz ez).1 ∧
      0 ≤ (rankTwoScaledPair n A (4*(halfShift a*halfShift b)) J dz ez).2 ∧
      0 ≤ (rankTwoScaledPair n (c+d+1:ℤ) (4*(halfShift c*halfShift d)) (-(J:ℚ)) (-(dz:ℚ)) ez).2
    rw [eN,eA,eB,eJ,eδ,eℓ,x0,x1,y0,y1]
    exact hkill)
  rw [hnneg] at ht
  exact Bool.noConfusion ht

theorem rankTwo_deletion_of_certificate (cover : RankTwoDirectCertificate)
    {μ ν : YoungDiagram} (hd : durfee μ ≤ 2)
    (hn : μ.cells.card = ν.cells.card)
    (h : ∀ k, (publishedDeletions μ k).ncard = (publishedDeletions ν k).ncard) :
    ν=μ ∨ ν=μ.transpose :=
  rankTwo_deletion_reduce @rank_equal_one (fun hd ha hn hs h1 hJ hlt =>
    rankTwo_no_reflected cover hd ha hn hs h1 hJ hlt) hd hn h

end YoungBand

end


/- Module BetaSupport -/
section
namespace YoungBand

theorem betaDeletion_rank {μ : YoungDiagram} {k : ℕ} (p : publishedDeletions μ k)
    (i : Fin (k+1)) : (p.1 i).cells.card + i.val = μ.cells.card := by
  induction i using Fin.induction with
  | zero => rw [p.2.1, Fin.val_zero, Nat.add_zero]
  | succ i ih =>
    rw [Fin.val_succ, add_comm i.val, ← add_assoc, ← (p.2.2 i).2]
    exact ih

theorem betaDeletion_length {μ : YoungDiagram} {k : ℕ} (p : publishedDeletions μ k) :
    k ≤ μ.cells.card := by
  have h := betaDeletion_rank p (Fin.last k)
  rw [Fin.val_last] at h
  omega

def betaPrefix {μ : YoungDiagram} {k m : ℕ} (h : k ≤ m) (p : publishedDeletions μ m) :
    publishedDeletions μ k :=
  ⟨fun j => p.1 (Fin.castLE (Nat.succ_le_succ h) j), p.2.1,
    fun i => p.2.2 (Fin.castLE h i)⟩

theorem betaCount_pos_iff (μ : YoungDiagram) (k : ℕ) :
    0 < betaCount μ k ↔ k ≤ μ.cells.card := by
  have hp (m : ℕ) : 0 < betaCount μ m ↔ Nonempty (publishedDeletions μ m) := by
    change 0 < (Nat.card (publishedDeletions μ m) : ℚ) ↔ _
    rw [Nat.cast_pos, Nat.card_pos_iff]
    exact and_iff_left (betaDeletion_finite μ m)
  rw [hp]
  constructor
  · rintro ⟨p⟩
    exact betaDeletion_length p
  · intro hk
    obtain ⟨p⟩ := (hp _).mp (betaCount_full_pos μ)
    exact ⟨betaPrefix hk p⟩

theorem betaCount_zero_iff (μ : YoungDiagram) (k : ℕ) :
    betaCount μ k = 0 ↔ μ.cells.card < k := by
  rw [← not_le, ← betaCount_pos_iff, not_lt]
  exact ⟨fun h => h.le, fun h => le_antisymm h (Nat.cast_nonneg _)⟩

theorem betaCount_size_eq {μ ν : YoungDiagram} (h : ∀ k, betaCount μ k = betaCount ν k) :
    μ.cells.card = ν.cells.card := by
  apply le_antisymm
  · rw [← betaCount_pos_iff, ← h]
    exact betaCount_full_pos μ
  · rw [← betaCount_pos_iff, h]
    exact betaCount_full_pos ν

theorem betaCount_eq_of_ncard_eq {μ ν : YoungDiagram}
    (h : ∀ k, (publishedDeletions μ k).ncard = (publishedDeletions ν k).ncard) :
    ∀ k, betaCount μ k = betaCount ν k := by
  intro k
  exact congrArg (Nat.cast : ℕ → ℚ) (h k)

theorem betaDim_eq_of_ncard_eq {μ ν : YoungDiagram} {l m : ℕ}
    (hl : μ.rowLen l = 0) (hm : ν.rowLen m = 0)
    (h : ∀ k, (publishedDeletions μ k).ncard = (publishedDeletions ν k).ncard) :
    μ.cells.card = ν.cells.card ∧
      betaDim l μ.cells.card μ.rowLen = betaDim m ν.cells.card ν.rowLen := by
  have he := betaCount_eq_of_ncard_eq h
  have hs := betaCount_size_eq he
  exact ⟨hs, by rw [← betaCount_eq_dim μ hl, ← betaCount_eq_dim ν hm, hs, he]⟩

end YoungBand

end


/- Module RankTwoProspective -/
section
open scoped BigOperators
namespace YoungBand

theorem capped_census_eq {μ ν : YoungDiagram} {n : ℕ}
    (hμ : μ.cells.card = n) (hν : ν.cells.card = n)
    (h : ∀ k≤n, (publishedDeletions μ k).ncard = (publishedDeletions ν k).ncard) :
    ∀ k, (publishedDeletions μ k).ncard = (publishedDeletions ν k).ncard := by
  intro k
  by_cases hk : k≤n
  · exact h k hk
  have hlt := Nat.lt_of_not_ge hk
  have ha := (betaCount_zero_iff μ k).mpr (by simpa only [hμ] using hlt)
  have hb := (betaCount_zero_iff ν k).mpr (by simpa only [hν] using hlt)
  have he : betaCount μ k=betaCount ν k := ha.trans hb.symm
  change ((publishedDeletions μ k).ncard:ℚ) = ((publishedDeletions ν k).ncard:ℚ) at he
  exact_mod_cast he

/-- This is definitionally the proposed leaf in upstream PR #249602.
Until that reduction is on main this is a local preparation only. -/
def rankTwoProposedLeaf : Prop :=
  let g (D : YoungDiagram) (k : ℕ) :=
    {c : Fin (k+1) → YoungDiagram | c 0=D ∧ ∀ i : Fin k,
      c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card=(c i.succ).cells.card+1}.ncard
  let rich (D : YoungDiagram) := (1,1)∈D ∧ (0,2)∈D ∧ (2,0)∈D ∧ ((0,3)∈D ∨ (3,0)∈D)
  ∀ n (D E : YoungDiagram), D.cells.card=n → E.cells.card=n → 2≤g D 1 → 2≤g E 1 →
    rich D → rich E → ((2,2)∉D ∨ (2,2)∉E) → (∀ k≤n, g D k=g E k) → E=D ∨ E=D.transpose

theorem rankTwo_prospective_leaf (cover : RankTwoDirectCertificate) : rankTwoProposedLeaf := by
  intro n D E hD hE _ _ _ _ hd heq
  have hx := capped_census_eq hD hE heq
  rcases hd with hd | he
  · have hDorig := hD.trans hE.symm
    have hD : durfee D ≤ 2 := by
      simpa only [diag_mem_iff,not_lt] using hd
    exact rankTwo_deletion_of_certificate cover hD hDorig hx
  · have hEorig := hE.trans hD.symm
    have hE : durfee E ≤ 2 := by
      simpa only [diag_mem_iff,not_lt] using he
    rcases rankTwo_deletion_of_certificate cover hE hEorig (fun k => (hx k).symm) with hr|hr
    · exact Or.inl hr.symm
    · exact Or.inr (YoungDiagram.transpose_eq_iff_eq_transpose.mp hr.symm)

end YoungBand

end


/- Module RankTwoPruned -/
section
namespace YoungBand

/-- The cost of the two spreads is bounded before the modular or Schur screen.
This version is over the rationals. -/
def r2BudgetQ (n A B : ℚ) :=
  2*((n+2*A)*rankTwoBound n B-360*A^3)

def r2CostQ (n A B X Y : ℚ) :=
  (n+2*A)*((6*A+90)*X^2 + (6*B+45)*Y^2)

theorem rankTwoSchur_budget (A B U V P δ ℓ : ℚ) (hA : 0 < A) (hB : 0 < B)
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hδ : 0 < δ)
    (hE : 0 ≤ A^2/4-U) (hD : 0 ≤ B^2/4-V)
    (hℓ : rankTwoBound (A+B) B =
      180*ℓ+12*A*(A^2/4-U)+12*B*(B^2/4-V)+45*B^2)
    (h : RankTwoSchurBounds (A+B) A B U V P ((A+B)*A-U+V) δ ℓ) :
    ((A+B)+2*A)*((6*A+90)*(A^2-4*U)+(6*B+45)*(B^2-4*V)) ≤
      r2BudgetQ (A+B) A B := by
  let n := A+B
  let T := n+2*A
  let b := n*A-U+V
  let E := A^2/4-U
  let D := B^2/4-V
  have hn : 0 < n := add_pos hA hB
  have ht : 0 < T := by dsimp [T]; positivity
  have hb : 0 < b := by
    dsimp [b,n]
    linarith only [hE,hV,mul_pos hA hB,sq_nonneg A]
  have hc : 0 < n^2-b := by
    dsimp [b,n]
    linarith only [hD,hU,mul_pos hA hB,sq_nonneg B]
  have hd : 0 ≤ T*b-2*n*A^2 := by
    have e : T*b-2*n*A^2 = T*(E+V)+n*A*B+A^2*(n/4+B/2) := by
      dsimp [T,b,E,n]
      ring
    rw [e]
    have he : 0 ≤ E := hE
    positivity
  have hineq : 0 ≤ b*(ℓ+V-A^2)+n^2*U := by
    have h₁ : 0 ≤ (n^2-b)*δ+(ℓ-A^2+U+V)*P :=
      nonneg_of_mul_nonneg_right h.shape433 hδ
    have h₂ : 0 ≤ U*P-b*δ := h.shape33
    have ht₁ := add_nonneg (mul_nonneg hb.le h₁) (mul_nonneg hc.le h₂)
    rw [show b*((n^2-b)*δ+(ℓ-A^2+U+V)*P)+(n^2-b)*(U*P-b*δ) =
      (b*(ℓ+V-A^2)+n^2*U)*P by ring] at ht₁
    exact nonneg_of_mul_nonneg_left ht₁ hP
  have he : 0 ≤ E := hE
  have hf : 0 ≤ D := hD
  have htotal : 0 ≤ T*(b*(ℓ+V-A^2)+n^2*U) +
      (T*(n^2-b)+n*A^2)*E + (T*b-2*n*A^2)/2*D := by positivity
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ hb
  have eq : b*(r2BudgetQ (A+B) A B -
      ((A+B)+2*A)*((6*A+90)*(A^2-4*U)+(6*B+45)*(B^2-4*V))) =
      360*(T*(b*(ℓ+V-A^2)+n^2*U) +
        (T*(n^2-b)+n*A^2)*E + (T*b-2*n*A^2)/2*D) := by
    rw [r2BudgetQ,hℓ]
    dsimp [T,b,E,D,n]
    ring
  rw [eq]
  exact mul_nonneg (by norm_num) htotal

theorem rankTwoShift_budget {x y z w : ℚ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w)
    (hδ : 0 < (4*((x+y)+(z+w))+82)*r2JQ x y z w-2*r2RQ x y z w)
    (h : RankTwoShiftBounds x y z w) :
    r2CostQ ((x+y)+(z+w)) (x+y) (z+w) (x-y) (z-w) ≤
      r2BudgetQ ((x+y)+(z+w)) (x+y) (z+w) := by
  let A := x+y
  let B := z+w
  let n := A+B
  let U := x*y
  let V := z*w
  let P := (x+z)*(x+w)*(y+z)*(y+w)
  let δ := (4*n+82)*r2JQ x y z w-2*r2RQ x y z w
  let ℓ := (-6*r2CQ x y z w+3*n^2+265*n+15741)/90
  have hE : 0 ≤ A^2/4-U := by dsimp [A,U]; linarith only [sq_nonneg (x-y)]
  have hD : 0 ≤ B^2/4-V := by dsimp [B,V]; linarith only [sq_nonneg (z-w)]
  have hℓ : rankTwoBound (A+B) B =
      180*ℓ+12*A*(A^2/4-U)+12*B*(B^2/4-V)+45*B^2 := by
    dsimp [rankTwoBound,ℓ,r2CQ,n,A,B,U,V]
    ring
  have hP : 0 < P := by dsimp [P]; positivity
  have hi := rankTwoSchur_budget A B U V P δ ℓ (add_pos hx hy) (add_pos hz hw)
    (mul_pos hx hy) (mul_pos hz hw) hP hδ hE hD hℓ h
  rw [show A^2-4*U=(x-y)^2 by dsimp [A,U]; ring,
      show B^2-4*V=(z-w)^2 by dsimp [B,V]; ring] at hi
  exact hi


def r2BudgetZ (n A B : ℤ) : ℤ :=
  2*((n+2*A)*(-n^3+3*n*B*(n-B)+6*n^2+531*n+31482+45*B^2)-360*A^3)

def r2CostZ (n A B X Y : ℤ) : ℤ :=
  (n+2*A)*((6*A+90)*X^2+(6*B+45)*Y^2)

theorem r2BudgetZ_cast (n A B : ℤ) :
    (r2BudgetZ n A B : ℚ) = r2BudgetQ n A B := by
  unfold r2BudgetZ r2BudgetQ rankTwoBound
  push_cast
  rfl

theorem r2CostZ_cast (n A B X Y : ℤ) :
    (r2CostZ n A B X Y : ℚ) = r2CostQ n A B X Y := by
  unfold r2CostZ r2CostQ
  push_cast
  rfl

theorem rankTwoShift_budgetZ {n A a b c d : ℤ}
    (hb : 0 ≤ b) (hab : b < a) (hd : 0 ≤ d) (hcd : d < c)
    (hA : A = a+b+1) (hn : n = a+b+c+d+2)
    (hδ : 0 < rankTwoDelta n (rankTwoJ a b c d) (rankTwoC3 a b c d))
    (h : RankTwoShiftBounds (halfShift a) (halfShift b) (halfShift c) (halfShift d)) :
    r2CostZ n A (c+d+1) (a-b) (c-d) ≤ r2BudgetZ n A (c+d+1) := by
  have hsh (u : ℤ) (hu : 0 ≤ u) : 0 < halfShift u := by
    unfold halfShift
    have hcast : (0:ℚ) ≤ u := Int.cast_nonneg hu
    linarith
  obtain ⟨hJ,_,hR⟩ := rankTwoMoments_cast a b c d
  have hdq : (0:ℚ) < rankTwoDelta n (rankTwoJ a b c d) (rankTwoC3 a b c d) :=
    Int.cast_pos.mpr hδ
  rw [rankTwoDelta_cast, hn, rankTwoSize_cast, hJ, hR] at hdq
  have hs := rankTwoShift_budget (hsh a (by omega)) (hsh b hb)
    (hsh c (by omega)) (hsh d hd) hdq h
  apply (Int.cast_le (R := ℚ)).mp
  have hdiff (u v : ℤ) : ((u-v : ℤ) : ℚ) = halfShift u - halfShift v := by
    unfold halfShift
    push_cast
    ring
  rw [r2CostZ_cast, r2BudgetZ_cast, hA, hn, rankTwoSize_cast, rankTwoSideSum_cast,
    rankTwoSideSum_cast, hdiff, hdiff]
  exact hs

def r2Budget (n A : ℕ) : ℕ := (r2BudgetZ n A (↑(n-A : ℕ))).toNat

def r2SideCost (A coeff a : ℕ) : ℕ := coeff*(2*a+1-A)^2

def r2ArmCoeff (n A : ℕ) := (n+2*A)*(6*A+90)
def r2LegCoeff (n A : ℕ) := (n+2*A)*(6*(n-A)+45)

def RankTwoAffordable (n A a c : ℕ) : Prop :=
  r2SideCost A (r2ArmCoeff n A) a + r2SideCost (n-A) (r2LegCoeff n A) c ≤
    r2Budget n A

theorem rankTwoShift_affordable {n A a b c d : ℤ}
    (hb : 0 ≤ b) (hab : b < a) (hd : 0 ≤ d) (hcd : d < c)
    (hA : A = a+b+1) (hn : n = a+b+c+d+2)
    (hδ : 0 < rankTwoDelta n (rankTwoJ a b c d) (rankTwoC3 a b c d))
    (h : RankTwoShiftBounds (halfShift a) (halfShift b) (halfShift c) (halfShift d)) :
    RankTwoAffordable n.toNat A.toNat a.toNat c.toNat := by
  have hs := rankTwoShift_budgetZ hb hab hd hcd hA hn hδ h
  have hn' : (n.toNat : ℤ) = n := by omega
  have hA' : (A.toNat : ℤ) = A := by omega
  have hB : ((n.toNat-A.toNat : ℕ) : ℤ) = c+d+1 := by omega
  have hx : ((2*a.toNat+1-A.toNat : ℕ) : ℤ) = a-b := by omega
  have hy : ((2*c.toNat+1-(n.toNat-A.toNat) : ℕ) : ℤ) = c-d := by omega
  have hc : ((r2SideCost A.toNat (r2ArmCoeff n.toNat A.toNat) a.toNat +
        r2SideCost (n.toNat-A.toNat) (r2LegCoeff n.toNat A.toNat) c.toNat : ℕ) : ℤ) =
      r2CostZ n A (c+d+1) (a-b) (c-d) := by
    simp only [r2SideCost,r2ArmCoeff,r2LegCoeff,Int.natCast_add,Int.natCast_mul,
      Int.natCast_pow,hx,hy,hB,hn',hA',r2CostZ]
    push_cast
    ring
  unfold RankTwoAffordable r2Budget
  rw [hn', hA', hB]
  rw [← hc] at hs
  exact Int.toNat_le_toNat hs


/-- A fully natural version of the split budget to reduce kernel evaluation time. -/
def r2FastBudget (n A : ℕ) : ℕ :=
  let B := n-A
  2*((n+2*A)*(3*n*B*A+6*n^2+531*n+31482+45*B^2)) -
    2*((n+2*A)*n^3+360*A^3)

theorem r2FastBudget_eq {n A : ℕ} (hle : A ≤ n) : r2FastBudget n A = r2Budget n A := by
  let u := 2*((n+2*A)*(3*n*(n-A)*A+6*n^2+531*n+31482+45*(n-A)^2))
  let v := 2*((n+2*A)*n^3+360*A^3)
  have he : r2BudgetZ n A (↑(n-A : ℕ)) = (u:ℤ)-v := by
    unfold r2BudgetZ u v
    push_cast [hle]
    ring
  change u-v = (r2BudgetZ n A (↑(n-A : ℕ))).toNat
  rw [he]
  omega

def r2SidePrefix (A coeff budget : ℕ) : List ℕ :=
  (rankTwoSideIndices A).takeWhile (fun a => decide (r2SideCost A coeff a ≤ budget))

theorem mem_r2SidePrefix {A coeff budget a : ℕ} (ha : a ∈ rankTwoSideIndices A)
    (hc : r2SideCost A coeff a ≤ budget) : a ∈ r2SidePrefix A coeff budget := by
  let ok := fun k => decide (r2SideCost A coeff k ≤ budget)
  suffices H : ∀ l : List ℕ, l.Pairwise (· ≤ ·) → a ∈ l → a ∈ l.takeWhile ok from
    H (rankTwoSideIndices A) (List.pairwise_le_range' 1) ha
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    intro hord hm
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hord
    have hia : i ≤ a := by
      rcases List.mem_cons.mp hm with h|h
      · exact h.ge
      · exact hhead _ h
    have hi : ok i = true := by
      apply decide_eq_true
      exact le_trans (Nat.mul_le_mul_left coeff
        (Nat.pow_le_pow_left (show 2*i+1-A ≤ 2*a+1-A by omega) 2)) hc
    rw [List.takeWhile_cons_of_pos hi, List.mem_cons]
    exact (List.mem_cons.mp hm).imp_right (ih htail)

/-- Only visit the two sorted prefixes paid for by the Schur budget. -/
def rankTwoPrunedRowsSplit (n A : ℕ) : List RankTwoRow :=
  let budget := r2FastBudget n A
  let ca := r2ArmCoeff n A
  let cc := r2LegCoeff n A
  (r2SidePrefix A ca budget).flatMap fun a =>
    (r2SidePrefix (n-A) cc (budget-r2SideCost A ca a)).filterMap fun c =>
      (rankTwoWeakScreen n A a c).map (fun _ => (n,A,a,c))

theorem rankTwoPruned_mem {n A a c : ℕ} {s : RankTwoSig}
    (hi : RankTwoIndices n A a c) (hb : RankTwoAffordable n A a c)
    (hs : rankTwoWeakScreen n A a c = some s) :
    (n,A,a,c) ∈ rankTwoPrunedRowsSplit n A := by
  have hA := rankTwoSplitIndices_iff.mp hi.1
  unfold RankTwoAffordable at hb
  rw [← r2FastBudget_eq (show A ≤ n by omega)] at hb
  refine List.mem_flatMap.mpr ⟨a,mem_r2SidePrefix hi.2.1 ?_,?_⟩
  · exact le_trans (Nat.le_add_right _ _) hb
  · exact List.mem_filterMap.mpr ⟨c,mem_r2SidePrefix hi.2.2 (Nat.le_sub_of_add_le' hb),
      Option.map_eq_some_iff.mpr ⟨s,hs,rfl⟩⟩

def rankTwoPrunedAt (n : ℕ) : List RankTwoRow :=
  (List.range' 2 (n-3)).flatMap (rankTwoPrunedRowsSplit n)

/-- A closed, interval-composable obligation. It checks the obstruction on the
actual row rather than relying on injectivity of any three-number signature. -/
def rankTwoPrunedGroup (lo len : ℕ) : Bool :=
  (List.range' lo len).all fun n => (rankTwoPrunedAt n).all rankTwoFrontierMalformed

theorem rankTwoPrunedGroup_add {lo i j : ℕ}
    (hi : rankTwoPrunedGroup lo i = true) (hj : rankTwoPrunedGroup (lo+i) j = true) :
    rankTwoPrunedGroup lo (i+j) = true := by
  rw [rankTwoPrunedGroup, ← List.range'_append_1, List.all_append, Bool.and_eq_true]
  exact ⟨hi,hj⟩

theorem rankTwoPruned_malformed (cert : rankTwoPrunedGroup 4 104 = true)
    {n A a b c d : ℤ}
    (hb : 0 ≤ b) (hab : b < a) (hd : 0 ≤ d) (hcd : d < c)
    (hA : A = a+b+1) (hn : n = a+b+c+d+2)
    (h : RankTwoShiftBounds (halfShift a) (halfShift b) (halfShift c) (halfShift d)) :
    let J := rankTwoJ a b c d
    let q := rankTwoC2 a b c d
    let R := rankTwoC3 a b c d
    let δ := rankTwoDelta n J R
    let E := rankTwoEll90 n q
    J ≠ 0 → 0 < δ → (10800:ℤ) ∣ (E-525)*δ →
      rankTwoFrontierMalformed (n.toNat,A.toNat,a.toNat,c.toNat) = true := by
  dsimp only
  intro hJ hδ hmod
  have hsize := rankTwoShift_size hb hab hd hcd hn hδ h
  have hidx := rankTwoIndices_int hb hab hd hcd hA hn
  have hp := rankTwoShift_affordable hb hab hd hcd hA hn hδ h
  have hs := rankTwoWeakScreen_shifted hb hab hd hcd hA hn h hJ hδ hmod
  have hm := rankTwoPruned_mem hidx hp hs
  have hmem : n.toNat ∈ List.range' 4 104 := List.mem_range'_1.mpr (by omega)
  have hall := List.all_eq_true.mp cert n.toNat hmem
  exact List.all_eq_true.mp hall _ (List.mem_flatMap.mpr ⟨A.toNat,hidx.1,hm⟩)

end YoungBand

end


/- Module RankTwoPrunedFast -/
section
namespace YoungBand
private theorem r2Guard_weakTest_implies {n A B J q R δ E u v P : ℤ} {s : RankTwoSig}
    (hs : rankTwoWeakTest n A B J q R δ E u v P = some s) :
    RankTwoTestsZ n A B J δ E u v P := by
  dsimp only [rankTwoWeakTest, Id.run] at hs
  split_ifs at hs with h₀ h₁ h₂ h₃ h₄
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le, not_lt] at h₀ h₂
  exact ⟨h₀.1,h₀.2,Int.dvd_of_emod_eq_zero (not_not.mp h₁),h₂.1,h₂.2,
    not_lt.mp h₃,not_lt.mp h₄⟩

private def r2triN (a : ℕ) : ℕ := a*(a+1)/2

private def r2jumpN (n a b c d : ℕ) : ℕ :=
  (4*n+82)*(r2triN a+r2triN b) + 2*(r2triN c^2+r2triN d^2)

private def r2sideN (a b : ℕ) : ℕ :=
  (r2triN a*(2*a+1)+r2triN b*(2*b+1))/3

/-- Most candidates fail the residue test. Compute it first on natural
numbers, then run the full integer test only where still needed. -/
private def r2Guard (n A a c : ℕ) : Bool :=
  let b := A-a-1
  let d := n-A-c-1
  let x := r2jumpN n a b c d
  let y := r2jumpN n c d a b
  decide (y<x) &&
    decide ((6*(r2sideN a b+r2sideN c d)*(x-y))%10800 =
      ((3*n^2+265*n+15216)*(x-y))%10800)

private theorem r2Guard_cast {n A a b c d : ℕ}
    (hA : A = a+b+1) (hn : n = a+b+c+d+2)
    (hp : 0 < rankTwoDelta n (rankTwoJ a b c d) (rankTwoC3 a b c d))
    (hm : (10800:ℤ) ∣ (rankTwoEll90 n (rankTwoC2 a b c d)-525) *
      rankTwoDelta n (rankTwoJ a b c d) (rankTwoC3 a b c d)) :
    r2Guard n A a c = true := by
  let x := r2jumpN n a b c d
  let y := r2jumpN n c d a b
  have htri (k : ℕ) : (r2triN k : ℤ) = triZ k := by
    unfold r2triN triZ
    push_cast
    rfl
  have hδ : rankTwoDelta n (rankTwoJ a b c d) (rankTwoC3 a b c d) =
      (x:ℤ)-y := by
    dsimp only [rankTwoDelta,rankTwoJ,rankTwoC3,side2,x,y,r2jumpN]
    push_cast
    simp only [htri]
    ring
  rw [hδ] at hp hm
  have hxy : y < x := by omega
  have hq : rankTwoC2 a b c d = ((r2sideN a b+r2sideN c d : ℕ):ℤ) := by
    dsimp only [rankTwoC2,side2,r2sideN]
    push_cast
    simp only [htri]
  rw [hq, rankTwoEll90] at hm
  dsimp only [r2Guard]
  rw [show A-a-1 = b by omega,show n-A-c-1 = d by omega,
    Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  refine ⟨hxy,?_⟩
  change (6*(r2sideN a b+r2sideN c d)*(x-y))%10800 =
      ((3*n^2+265*n+15216)*(x-y))%10800
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod,Int.natCast_emod]
  apply Int.modEq_iff_dvd.mpr
  rw [Int.natCast_mul,Int.natCast_mul,Int.natCast_sub hxy.le]
  push_cast
  push_cast at hm
  convert hm using 1
  ring

private theorem r2Guard_needed {n A a c : ℕ} {s : RankTwoSig}
    (hi : RankTwoIndices n A a c) (hs : rankTwoWeakScreen n A a c = some s) :
    r2Guard n A a c = true := by
  obtain ⟨b,d,hab,hcd,hA,hn⟩ := rankTwoIndices_iff.mp hi
  dsimp only [rankTwoWeakScreen] at hs
  rw [show (A:ℤ)-a-1 = b by omega, show (n:ℤ)-A-c-1 = d by omega] at hs
  have ht := r2Guard_weakTest_implies hs
  exact r2Guard_cast hA hn ht.pos ht.residue

/-- Only visit the two sorted prefixes paid for by the Schur budget. -/
private def rgRowsSplit (n A : ℕ) : List RankTwoRow :=
  let budget := r2FastBudget n A
  let ca := r2ArmCoeff n A
  let cc := r2LegCoeff n A
  (r2SidePrefix A ca budget).flatMap fun a =>
    (r2SidePrefix (n-A) cc (budget-r2SideCost A ca a)).filterMap fun c =>
      if r2Guard n A a c then (rankTwoWeakScreen n A a c).map (fun _ => (n,A,a,c)) else none

private def rgAt (n : ℕ) : List RankTwoRow :=
  (List.range' 2 (n-3)).flatMap (rgRowsSplit n)

/-- A closed, interval-composable obligation. It checks the obstruction on the
actual row rather than relying on injectivity of any three-number signature. -/
private def rgGroup (lo len : ℕ) : Bool :=
  (List.range' lo len).all fun n => (rgAt n).all rankTwoFrontierMalformed

private theorem rgGroup_add {lo i j : ℕ}
    (hi : rgGroup lo i = true) (hj : rgGroup (lo+i) j = true) :
    rgGroup lo (i+j) = true := by
  rw [rgGroup, ← List.range'_append_1, List.all_append, Bool.and_eq_true]
  exact ⟨hi,hj⟩


end YoungBand


namespace YoungBand

/-- A horizontal segment for a single area. The cut locations below are chosen
only to bound the amount of arithmetic held in each kernel reduction. -/
private def r2Segment (n lo len : ℕ) : Bool :=
  ((List.range' lo len).flatMap (rgRowsSplit n)).all rankTwoFrontierMalformed

private theorem r2Segment_add {n lo i j : ℕ}
    (hl : r2Segment n lo i = true) (hr : r2Segment n (lo+i) j = true) :
    r2Segment n lo (i+j) = true := by
  rw [r2Segment, ← List.range'_append_1, List.flatMap_append, List.all_append,
    Bool.and_eq_true]
  exact ⟨hl,hr⟩

private theorem r2Segment_whole {n : ℕ} (h : r2Segment n 2 (n-3) = true) :
    rgGroup n 1 = true := by
  simpa only [rgGroup, List.range'_succ, List.range'_zero, List.all_cons,
    List.all_nil, Bool.and_true] using (show (rgAt n).all rankTwoFrontierMalformed = true from h)

/- One proof keeps the independent local kernel reductions sequential. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem rg_certificate : rgGroup 4 104 = true :=
  (rgGroup_add (lo:=4) (i:=52) (j:=52)
    (rgGroup_add (lo:=4) (i:=31) (j:=21)
      (rgGroup_add (lo:=4) (i:=21) (j:=10)
        (rgGroup_add (lo:=4) (i:=16) (j:=5)
          (rgGroup_add (lo:=4) (i:=12) (j:=4)
            (rgGroup_add (lo:=4) (i:=10) (j:=2) (by decide +kernel) (by decide +kernel))
            (rgGroup_add (lo:=16) (i:=2) (j:=2)
              (by decide +kernel)
              (rgGroup_add (lo:=18) (i:=1) (j:=1) (by decide +kernel) (by decide +kernel))))
          (rgGroup_add (lo:=20) (i:=2) (j:=3)
            (rgGroup_add (lo:=20) (i:=1) (j:=1) (by decide +kernel) (by decide +kernel))
            (rgGroup_add (lo:=22) (i:=1) (j:=2)
              (by decide +kernel)
              (rgGroup_add (lo:=23) (i:=1) (j:=1)
                (r2Segment_whole (n:=23)
                  (r2Segment_add (n:=23) (lo:=2) (i:=16) (j:=4) (by decide +kernel) (by decide +kernel)))
                (r2Segment_whole (n:=24)
                  (r2Segment_add (n:=24) (lo:=2) (i:=14) (j:=7) (by decide +kernel) (by decide +kernel)))))))
        (rgGroup_add (lo:=25) (i:=5) (j:=5)
          (rgGroup_add (lo:=25) (i:=2) (j:=3)
            (rgGroup_add (lo:=25) (i:=1) (j:=1)
              (r2Segment_whole (n:=25)
                (r2Segment_add (n:=25) (lo:=2) (i:=13) (j:=9) (by decide +kernel) (by decide +kernel)))
              (r2Segment_whole (n:=26)
                (r2Segment_add (n:=26) (lo:=2) (i:=12) (j:=11) (by decide +kernel) (by decide +kernel))))
            (rgGroup_add (lo:=27) (i:=1) (j:=2)
              (r2Segment_whole (n:=27)
                (r2Segment_add (n:=27) (lo:=2) (i:=12) (j:=12) (by decide +kernel) (by decide +kernel)))
              (rgGroup_add (lo:=28) (i:=1) (j:=1)
                (r2Segment_whole (n:=28)
                  (r2Segment_add (n:=28) (lo:=2) (i:=12) (j:=13) (by decide +kernel) (by decide +kernel)))
                (r2Segment_whole (n:=29)
                  (r2Segment_add (n:=29) (lo:=2) (i:=11) (j:=15) (by decide +kernel) (by decide +kernel))))))
          (rgGroup_add (lo:=30) (i:=2) (j:=3)
            (rgGroup_add (lo:=30) (i:=1) (j:=1)
              (r2Segment_whole (n:=30)
                (r2Segment_add (n:=30) (lo:=2) (i:=11) (j:=16) (by decide +kernel) (by decide +kernel)))
              (r2Segment_whole (n:=31)
                (r2Segment_add (n:=31) (lo:=2) (i:=11) (j:=17) (by decide +kernel) (by decide +kernel))))
            (rgGroup_add (lo:=32) (i:=1) (j:=2)
              (r2Segment_whole (n:=32)
                (r2Segment_add (n:=32) (lo:=2) (i:=10) (j:=19)
                  (by decide +kernel)
                  (r2Segment_add (n:=32) (lo:=12) (i:=6) (j:=13) (by decide +kernel) (by decide +kernel))))
              (rgGroup_add (lo:=33) (i:=1) (j:=1)
                (r2Segment_whole (n:=33)
                  (r2Segment_add (n:=33) (lo:=2) (i:=10) (j:=20)
                    (by decide +kernel)
                    (r2Segment_add (n:=33) (lo:=12) (i:=6) (j:=14) (by decide +kernel) (by decide +kernel))))
                (r2Segment_whole (n:=34)
                  (r2Segment_add (n:=34) (lo:=2) (i:=10) (j:=21)
                    (by decide +kernel)
                    (r2Segment_add (n:=34) (lo:=12) (i:=6) (j:=15) (by decide +kernel) (by decide +kernel)))))))))
      (rgGroup_add (lo:=35) (i:=10) (j:=11)
        (rgGroup_add (lo:=35) (i:=5) (j:=5)
          (rgGroup_add (lo:=35) (i:=2) (j:=3)
            (rgGroup_add (lo:=35) (i:=1) (j:=1)
              (r2Segment_whole (n:=35)
                (r2Segment_add (n:=35) (lo:=2) (i:=10) (j:=22)
                  (by decide +kernel)
                  (r2Segment_add (n:=35) (lo:=12) (i:=5) (j:=17) (by decide +kernel) (by decide +kernel))))
              (r2Segment_whole (n:=36)
                (r2Segment_add (n:=36) (lo:=2) (i:=10) (j:=23)
                  (by decide +kernel)
                  (r2Segment_add (n:=36) (lo:=12) (i:=5) (j:=18) (by decide +kernel) (by decide +kernel)))))
            (rgGroup_add (lo:=37) (i:=1) (j:=2)
              (r2Segment_whole (n:=37)
                (r2Segment_add (n:=37) (lo:=2) (i:=10) (j:=24)
                  (by decide +kernel)
                  (r2Segment_add (n:=37) (lo:=12) (i:=5) (j:=19) (by decide +kernel) (by decide +kernel))))
              (rgGroup_add (lo:=38) (i:=1) (j:=1)
                (r2Segment_whole (n:=38)
                  (r2Segment_add (n:=38) (lo:=2) (i:=10) (j:=25)
                    (by decide +kernel)
                    (r2Segment_add (n:=38) (lo:=12) (i:=5) (j:=20) (by decide +kernel) (by decide +kernel))))
                (r2Segment_whole (n:=39)
                  (r2Segment_add (n:=39) (lo:=2) (i:=10) (j:=26)
                    (by decide +kernel)
                    (r2Segment_add (n:=39) (lo:=12) (i:=5) (j:=21) (by decide +kernel) (by decide +kernel)))))))
          (rgGroup_add (lo:=40) (i:=2) (j:=3)
            (rgGroup_add (lo:=40) (i:=1) (j:=1)
              (r2Segment_whole (n:=40)
                (r2Segment_add (n:=40) (lo:=2) (i:=10) (j:=27)
                  (by decide +kernel)
                  (r2Segment_add (n:=40) (lo:=12) (i:=5) (j:=22) (by decide +kernel) (by decide +kernel))))
              (r2Segment_whole (n:=41)
                (r2Segment_add (n:=41) (lo:=2) (i:=15) (j:=23)
                  (r2Segment_add (n:=41) (lo:=2) (i:=10) (j:=5) (by decide +kernel) (by decide +kernel))
                  (r2Segment_add (n:=41) (lo:=17) (i:=11) (j:=12) (by decide +kernel) (by decide +kernel)))))
            (rgGroup_add (lo:=42) (i:=1) (j:=2)
              (r2Segment_whole (n:=42)
                (r2Segment_add (n:=42) (lo:=2) (i:=15) (j:=24)
                  (r2Segment_add (n:=42) (lo:=2) (i:=10) (j:=5) (by decide +kernel) (by decide +kernel))
                  (r2Segment_add (n:=42) (lo:=17) (i:=7) (j:=17) (by decide +kernel) (by decide +kernel))))
              (rgGroup_add (lo:=43) (i:=1) (j:=1)
                (r2Segment_whole (n:=43)
                  (r2Segment_add (n:=43) (lo:=2) (i:=15) (j:=25)
                    (r2Segment_add (n:=43) (lo:=2) (i:=10) (j:=5) (by decide +kernel) (by decide +kernel))
                    (r2Segment_add (n:=43) (lo:=17) (i:=6) (j:=19) (by decide +kernel) (by decide +kernel))))
                (r2Segment_whole (n:=44)
                  (r2Segment_add (n:=44) (lo:=2) (i:=15) (j:=26)
                    (r2Segment_add (n:=44) (lo:=2) (i:=10) (j:=5) (by decide +kernel) (by decide +kernel))
                    (r2Segment_add (n:=44) (lo:=17) (i:=5) (j:=21) (by decide +kernel) (by decide +kernel))))))))
        (rgGroup_add (lo:=45) (i:=5) (j:=6)
          (rgGroup_add (lo:=45) (i:=2) (j:=3)
            (rgGroup_add (lo:=45) (i:=1) (j:=1)
              (r2Segment_whole (n:=45)
                (r2Segment_add (n:=45) (lo:=2) (i:=15) (j:=27)
                  (r2Segment_add (n:=45) (lo:=2) (i:=10) (j:=5) (by decide +kernel) (by decide +kernel))
                  (r2Segment_add (n:=45) (lo:=17) (i:=5) (j:=22) (by decide +kernel) (by decide +kernel))))
              (r2Segment_whole (n:=46)
                (r2Segment_add (n:=46) (lo:=2) (i:=15) (j:=28)
                  (r2Segment_add (n:=46) (lo:=2) (i:=10) (j:=5) (by decide +kernel) (by decide +kernel))
                  (r2Segment_add (n:=46) (lo:=17) (i:=5) (j:=23) (by decide +kernel) (by decide +kernel)))))
            (rgGroup_add (lo:=47) (i:=1) (j:=2)
              (r2Segment_whole (n:=47)
                (r2Segment_add (n:=47) (lo:=2) (i:=15) (j:=29)
                  (r2Segment_add (n:=47) (lo:=2) (i:=10) (j:=5) (by decide +kernel) (by decide +kernel))
                  (r2Segment_add (n:=47) (lo:=17) (i:=5) (j:=24) (by decide +kernel) (by decide +kernel))))
              (rgGroup_add (lo:=48) (i:=1) (j:=1)
                (r2Segment_whole (n:=48)
                  (r2Segment_add (n:=48) (lo:=2) (i:=15) (j:=30)
                    (r2Segment_add (n:=48) (lo:=2) (i:=10) (j:=5) (by decide +kernel) (by decide +kernel))
                    (r2Segment_add (n:=48) (lo:=17) (i:=5) (j:=25) (by decide +kernel) (by decide +kernel))))
                (r2Segment_whole (n:=49)
                  (r2Segment_add (n:=49) (lo:=2) (i:=15) (j:=31)
                    (r2Segment_add (n:=49) (lo:=2) (i:=10) (j:=5) (by decide +kernel) (by decide +kernel))
                    (r2Segment_add (n:=49) (lo:=17) (i:=5) (j:=26) (by decide +kernel) (by decide +kernel)))))))
          (rgGroup_add (lo:=50) (i:=3) (j:=3)
            (rgGroup_add (lo:=50) (i:=1) (j:=2)
              (r2Segment_whole (n:=50)
                (r2Segment_add (n:=50) (lo:=2) (i:=15) (j:=32)
                  (r2Segment_add (n:=50) (lo:=2) (i:=10) (j:=5) (by decide +kernel) (by decide +kernel))
                  (r2Segment_add (n:=50) (lo:=17) (i:=5) (j:=27) (by decide +kernel) (by decide +kernel))))
              (rgGroup_add (lo:=51) (i:=1) (j:=1)
                (r2Segment_whole (n:=51)
                  (r2Segment_add (n:=51) (lo:=2) (i:=16) (j:=32)
                    (r2Segment_add (n:=51) (lo:=2) (i:=11) (j:=5) (by decide +kernel) (by decide +kernel))
                    (r2Segment_add (n:=51) (lo:=18) (i:=5) (j:=27) (by decide +kernel) (by decide +kernel))))
                (r2Segment_whole (n:=52)
                  (r2Segment_add (n:=52) (lo:=2) (i:=16) (j:=33)
                    (r2Segment_add (n:=52) (lo:=2) (i:=11) (j:=5) (by decide +kernel) (by decide +kernel))
                    (r2Segment_add (n:=52) (lo:=18) (i:=5) (j:=28) (by decide +kernel) (by decide +kernel))))))
            (rgGroup_add (lo:=53) (i:=1) (j:=2)
              (r2Segment_whole (n:=53)
                (r2Segment_add (n:=53) (lo:=2) (i:=16) (j:=34)
                  (r2Segment_add (n:=53) (lo:=2) (i:=11) (j:=5) (by decide +kernel) (by decide +kernel))
                  (r2Segment_add (n:=53) (lo:=18) (i:=5) (j:=29) (by decide +kernel) (by decide +kernel))))
              (rgGroup_add (lo:=54) (i:=1) (j:=1)
                (r2Segment_whole (n:=54)
                  (r2Segment_add (n:=54) (lo:=2) (i:=16) (j:=35)
                    (r2Segment_add (n:=54) (lo:=2) (i:=11) (j:=5) (by decide +kernel) (by decide +kernel))
                    (r2Segment_add (n:=54) (lo:=18) (i:=5) (j:=30) (by decide +kernel) (by decide +kernel))))
                (r2Segment_whole (n:=55)
                  (r2Segment_add (n:=55) (lo:=2) (i:=16) (j:=36)
                    (r2Segment_add (n:=55) (lo:=2) (i:=11) (j:=5) (by decide +kernel) (by decide +kernel))
                    (r2Segment_add (n:=55) (lo:=18) (i:=5) (j:=31) (by decide +kernel) (by decide +kernel))))))))))
    (rgGroup_add (lo:=56) (i:=21) (j:=31)
      (rgGroup_add (lo:=56) (i:=10) (j:=11)
        (rgGroup_add (lo:=56) (i:=5) (j:=5)
          (rgGroup_add (lo:=56) (i:=2) (j:=3)
            (rgGroup_add (lo:=56) (i:=1) (j:=1)
              (r2Segment_whole (n:=56)
                (r2Segment_add (n:=56) (lo:=2) (i:=16) (j:=37)
                  (r2Segment_add (n:=56) (lo:=2) (i:=11) (j:=5) (by decide +kernel) (by decide +kernel))
                  (r2Segment_add (n:=56) (lo:=18) (i:=5) (j:=32) (by decide +kernel) (by decide +kernel))))
              (r2Segment_whole (n:=57)
                (r2Segment_add (n:=57) (lo:=2) (i:=16) (j:=38)
                  (r2Segment_add (n:=57) (lo:=2) (i:=11) (j:=5) (by decide +kernel) (by decide +kernel))
                  (r2Segment_add (n:=57) (lo:=18) (i:=5) (j:=33) (by decide +kernel) (by decide +kernel)))))
            (rgGroup_add (lo:=58) (i:=1) (j:=2)
              (r2Segment_whole (n:=58)
                (r2Segment_add (n:=58) (lo:=2) (i:=16) (j:=39)
                  (r2Segment_add (n:=58) (lo:=2) (i:=11) (j:=5) (by decide +kernel) (by decide +kernel))
                  (r2Segment_add (n:=58) (lo:=18) (i:=5) (j:=34) (by decide +kernel) (by decide +kernel))))
              (rgGroup_add (lo:=59) (i:=1) (j:=1)
                (r2Segment_whole (n:=59)
                  (r2Segment_add (n:=59) (lo:=2) (i:=16) (j:=40)
                    (r2Segment_add (n:=59) (lo:=2) (i:=11) (j:=5) (by decide +kernel) (by decide +kernel))
                    (r2Segment_add (n:=59) (lo:=18) (i:=5) (j:=35) (by decide +kernel) (by decide +kernel))))
                (r2Segment_whole (n:=60)
                  (r2Segment_add (n:=60) (lo:=2) (i:=17) (j:=40)
                    (r2Segment_add (n:=60) (lo:=2) (i:=12) (j:=5) (by decide +kernel) (by decide +kernel))
                    (r2Segment_add (n:=60) (lo:=19) (i:=5) (j:=35) (by decide +kernel) (by decide +kernel)))))))
          (rgGroup_add (lo:=61) (i:=2) (j:=3)
            (rgGroup_add (lo:=61) (i:=1) (j:=1)
              (r2Segment_whole (n:=61)
                (r2Segment_add (n:=61) (lo:=2) (i:=17) (j:=41)
                  (r2Segment_add (n:=61) (lo:=2) (i:=12) (j:=5) (by decide +kernel) (by decide +kernel))
                  (r2Segment_add (n:=61) (lo:=19) (i:=5) (j:=36) (by decide +kernel) (by decide +kernel))))
              (r2Segment_whole (n:=62)
                (r2Segment_add (n:=62) (lo:=2) (i:=17) (j:=42)
                  (r2Segment_add (n:=62) (lo:=2) (i:=12) (j:=5) (by decide +kernel) (by decide +kernel))
                  (r2Segment_add (n:=62) (lo:=19) (i:=5) (j:=37) (by decide +kernel) (by decide +kernel)))))
            (rgGroup_add (lo:=63) (i:=1) (j:=2)
              (r2Segment_whole (n:=63)
                (r2Segment_add (n:=63) (lo:=2) (i:=17) (j:=43)
                  (r2Segment_add (n:=63) (lo:=2) (i:=12) (j:=5) (by decide +kernel) (by decide +kernel))
                  (r2Segment_add (n:=63) (lo:=19) (i:=5) (j:=38) (by decide +kernel) (by decide +kernel))))
              (rgGroup_add (lo:=64) (i:=1) (j:=1)
                (r2Segment_whole (n:=64)
                  (r2Segment_add (n:=64) (lo:=2) (i:=17) (j:=44)
                    (r2Segment_add (n:=64) (lo:=2) (i:=12) (j:=5) (by decide +kernel) (by decide +kernel))
                    (r2Segment_add (n:=64) (lo:=19) (i:=5) (j:=39) (by decide +kernel) (by decide +kernel))))
                (r2Segment_whole (n:=65)
                  (r2Segment_add (n:=65) (lo:=2) (i:=17) (j:=45)
                    (r2Segment_add (n:=65) (lo:=2) (i:=12) (j:=5) (by decide +kernel) (by decide +kernel))
                    (r2Segment_add (n:=65) (lo:=19) (i:=5) (j:=40) (by decide +kernel) (by decide +kernel))))))))
        (rgGroup_add (lo:=66) (i:=5) (j:=6)
          (rgGroup_add (lo:=66) (i:=2) (j:=3)
            (rgGroup_add (lo:=66) (i:=1) (j:=1)
              (r2Segment_whole (n:=66)
                (r2Segment_add (n:=66) (lo:=2) (i:=18) (j:=45)
                  (r2Segment_add (n:=66) (lo:=2) (i:=13) (j:=5) (by decide +kernel) (by decide +kernel))
                  (r2Segment_add (n:=66) (lo:=20) (i:=6) (j:=39) (by decide +kernel) (by decide +kernel))))
              (r2Segment_whole (n:=67)
                (r2Segment_add (n:=67) (lo:=2) (i:=18) (j:=46)
                  (r2Segment_add (n:=67) (lo:=2) (i:=13) (j:=5) (by decide +kernel) (by decide +kernel))
                  (r2Segment_add (n:=67) (lo:=20) (i:=6) (j:=40) (by decide +kernel) (by decide +kernel)))))
            (rgGroup_add (lo:=68) (i:=1) (j:=2)
              (r2Segment_whole (n:=68)
                (r2Segment_add (n:=68) (lo:=2) (i:=19) (j:=46)
                  (r2Segment_add (n:=68) (lo:=2) (i:=13) (j:=6) (by decide +kernel) (by decide +kernel))
                  (r2Segment_add (n:=68) (lo:=21) (i:=7) (j:=39) (by decide +kernel) (by decide +kernel))))
              (rgGroup_add (lo:=69) (i:=1) (j:=1)
                (r2Segment_whole (n:=69)
                  (r2Segment_add (n:=69) (lo:=2) (i:=19) (j:=47)
                    (r2Segment_add (n:=69) (lo:=2) (i:=14) (j:=5) (by decide +kernel) (by decide +kernel))
                    (r2Segment_add (n:=69) (lo:=21) (i:=8) (j:=39) (by decide +kernel) (by decide +kernel))))
                (r2Segment_whole (n:=70)
                  (r2Segment_add (n:=70) (lo:=2) (i:=20) (j:=47)
                    (r2Segment_add (n:=70) (lo:=2) (i:=14) (j:=6) (by decide +kernel) (by decide +kernel))
                    (r2Segment_add (n:=70) (lo:=22) (i:=33) (j:=14) (by decide +kernel) (by decide +kernel)))))))
          (rgGroup_add (lo:=71) (i:=3) (j:=3)
            (rgGroup_add (lo:=71) (i:=1) (j:=2)
              (r2Segment_whole (n:=71)
                (r2Segment_add (n:=71) (lo:=2) (i:=15) (j:=53)
                  (by decide +kernel)
                  (r2Segment_add (n:=71) (lo:=17) (i:=6) (j:=47) (by decide +kernel) (by decide +kernel))))
              (rgGroup_add (lo:=72) (i:=1) (j:=1)
                (r2Segment_whole (n:=72)
                  (r2Segment_add (n:=72) (lo:=2) (i:=15) (j:=54)
                    (by decide +kernel)
                    (r2Segment_add (n:=72) (lo:=17) (i:=6) (j:=48) (by decide +kernel) (by decide +kernel))))
                (r2Segment_whole (n:=73)
                  (r2Segment_add (n:=73) (lo:=2) (i:=16) (j:=54)
                    (by decide +kernel)
                    (r2Segment_add (n:=73) (lo:=18) (i:=7) (j:=47) (by decide +kernel) (by decide +kernel))))))
            (rgGroup_add (lo:=74) (i:=1) (j:=2)
              (r2Segment_whole (n:=74)
                (r2Segment_add (n:=74) (lo:=2) (i:=16) (j:=55)
                  (by decide +kernel)
                  (r2Segment_add (n:=74) (lo:=18) (i:=7) (j:=48) (by decide +kernel) (by decide +kernel))))
              (rgGroup_add (lo:=75) (i:=1) (j:=1)
                (r2Segment_whole (n:=75)
                  (r2Segment_add (n:=75) (lo:=2) (i:=17) (j:=55)
                    (by decide +kernel)
                    (r2Segment_add (n:=75) (lo:=19) (i:=8) (j:=47) (by decide +kernel) (by decide +kernel))))
                (r2Segment_whole (n:=76)
                  (r2Segment_add (n:=76) (lo:=2) (i:=18) (j:=55)
                    (by decide +kernel)
                    (r2Segment_add (n:=76) (lo:=20) (i:=16) (j:=39) (by decide +kernel) (by decide +kernel)))))))))
      (rgGroup_add (lo:=77) (i:=11) (j:=20)
        (rgGroup_add (lo:=77) (i:=5) (j:=6)
          (rgGroup_add (lo:=77) (i:=2) (j:=3)
            (rgGroup_add (lo:=77) (i:=1) (j:=1)
              (r2Segment_whole (n:=77)
                (r2Segment_add (n:=77) (lo:=2) (i:=19) (j:=55) (by decide +kernel) (by decide +kernel)))
              (r2Segment_whole (n:=78)
                (r2Segment_add (n:=78) (lo:=2) (i:=21) (j:=54) (by decide +kernel) (by decide +kernel))))
            (rgGroup_add (lo:=79) (i:=1) (j:=2)
              (r2Segment_whole (n:=79)
                (r2Segment_add (n:=79) (lo:=2) (i:=22) (j:=54) (by decide +kernel) (by decide +kernel)))
              (rgGroup_add (lo:=80) (i:=1) (j:=1)
                (r2Segment_whole (n:=80)
                  (r2Segment_add (n:=80) (lo:=2) (i:=25) (j:=52) (by decide +kernel) (by decide +kernel)))
                (r2Segment_whole (n:=81)
                  (r2Segment_add (n:=81) (lo:=2) (i:=45) (j:=33) (by decide +kernel) (by decide +kernel))))))
          (rgGroup_add (lo:=82) (i:=2) (j:=4)
            (rgGroup_add (lo:=82) (i:=1) (j:=1) (by decide +kernel) (by decide +kernel))
            (rgGroup_add (lo:=84) (i:=1) (j:=3)
              (by decide +kernel)
              (rgGroup_add (lo:=85) (i:=1) (j:=2) (by decide +kernel) (by decide +kernel)))))
        (rgGroup_add (lo:=88) (i:=10) (j:=10)
          (rgGroup_add (lo:=88) (i:=4) (j:=6)
            (rgGroup_add (lo:=88) (i:=2) (j:=2) (by decide +kernel) (by decide +kernel))
            (rgGroup_add (lo:=92) (i:=2) (j:=4)
              (by decide +kernel)
              (rgGroup_add (lo:=94) (i:=2) (j:=2) (by decide +kernel) (by decide +kernel))))
          (rgGroup_add (lo:=98) (i:=6) (j:=4)
            (rgGroup_add (lo:=98) (i:=2) (j:=4)
              (by decide +kernel)
              (rgGroup_add (lo:=100) (i:=2) (j:=2) (by decide +kernel) (by decide +kernel)))
            (rgGroup_add (lo:=104) (i:=2) (j:=2)
              (by decide +kernel)
              (rgGroup_add (lo:=106) (i:=1) (j:=1) (by decide +kernel) (by decide +kernel))))))))



private theorem rgRowsSplit_sub {n A : ℕ} (hA : A ∈ List.range' 2 (n-3)) :
    rankTwoPrunedRowsSplit n A ⊆ rgRowsSplit n A := by
  intro row hrow
  obtain ⟨a,ha,hac⟩ := List.mem_flatMap.mp hrow
  obtain ⟨c,hc,he⟩ := List.mem_filterMap.mp hac
  obtain ⟨s,hs,_⟩ := Option.map_eq_some_iff.mp he
  have hi : RankTwoIndices n A a c :=
    ⟨hA, List.takeWhile_subset _ ha, List.takeWhile_subset _ hc⟩
  refine List.mem_flatMap.mpr ⟨a,ha,List.mem_filterMap.mpr ⟨c,hc,?_⟩⟩
  rw [if_pos (r2Guard_needed hi hs)]
  exact he

theorem rankTwoPruned_certificate : rankTwoPrunedGroup 4 104 = true := by
  apply List.all_eq_true.mpr
  intro n hn
  have hall := List.all_eq_true.mp rg_certificate n hn
  apply List.all_eq_true.mpr
  intro row hrow
  obtain ⟨A,hA,hr⟩ := List.mem_flatMap.mp hrow
  exact List.all_eq_true.mp hall row (List.mem_flatMap.mpr ⟨A,hA,rgRowsSplit_sub hA hr⟩)

end YoungBand

end


/- Module RankTwoPrunedDirect -/
section
namespace YoungBand

theorem rankTwoWeakTest_implies {n A B J q R δ E u v P : ℤ} {s : RankTwoSig}
    (hs : rankTwoWeakTest n A B J q R δ E u v P = some s) :
    RankTwoTestsZ n A B J δ E u v P := by
  dsimp only [rankTwoWeakTest, Id.run] at hs
  split_ifs at hs with h₀ h₁ h₂ h₃ h₄
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le, not_lt] at h₀ h₂
  exact ⟨h₀.1,h₀.2,Int.dvd_of_emod_eq_zero (not_not.mp h₁),h₂.1,h₂.2,
    not_lt.mp h₃,not_lt.mp h₄⟩

theorem rankTwoSchur_of_tests {n A B J δ E u v P : ℤ}
    (h : RankTwoTestsZ n A B J δ E u v P) :
    RankTwoSchurBounds n A B ((u:ℚ)/4) ((v:ℚ)/4) P
      (((n:ℚ)^2+2*J)/2) δ ((E:ℚ)/90) := by
  have hp : (0:ℚ) < δ := Int.cast_pos.mpr h.pos
  have h₁ : 2*((n:ℚ)^2-2*J)*δ ≤ (4*(A:ℚ)^2-u)*P := by exact_mod_cast h.shape42
  have h₂ : 2*((n:ℚ)^2+2*J)*δ ≤ (u:ℚ)*P := by exact_mod_cast h.shape33
  have h₃ : 0 ≤ 180*((n:ℚ)^2-2*J)*δ + (4*(E:ℚ)-360*(A:ℚ)^2+90*((u:ℚ)+v))*P := by
    exact_mod_cast h.shape433
  have h₄ : 0 ≤ 180*((n:ℚ)^2+2*J)*δ + (360*(B:ℚ)^2-90*((u:ℚ)+v)-4*E)*P := by
    exact_mod_cast h.shape533
  exact ⟨by linarith only [h₁],by linarith only [h₂],
      mul_nonneg hp.le (by linarith only [h₃]),mul_nonneg hp.le (by linarith only [h₄])⟩

theorem rankTwoWeakShift_of_pass {n A a b c d : ℤ} {s : RankTwoSig}
    (hb : 0 ≤ b) (hab : b < a) (hd : 0 ≤ d) (hcd : d < c)
    (hA : A = a+b+1) (hn : n = a+b+c+d+2)
    (hs : rankTwoWeakScreen n.toNat A.toNat a.toNat c.toNat = some s) :
    0 < rankTwoDelta n (rankTwoJ a b c d) (rankTwoC3 a b c d) ∧
    RankTwoShiftBounds (halfShift a) (halfShift b) (halfShift c) (halfShift d) := by
  obtain ⟨hn',hA',ha',hc',hb',hB',hd',_⟩ := rankTwoInputs_cast hb hab hd hcd hA hn
  dsimp only [rankTwoWeakScreen] at hs
  rw [hb', hd', hB', hn', hA', ha', hc'] at hs
  have ht := rankTwoWeakTest_implies hs
  refine ⟨ht.pos,?_⟩
  have h := rankTwoSchur_of_tests ht
  obtain ⟨hJ,hq,hR⟩ := rankTwoMoments_cast a b c d
  rw [hA,hn,rankTwoDelta_cast,rankTwoEll90_cast,rankTwoProd4_cast,
    rankTwoProd4_cast,rankTwoCrossZ_cast,rankTwoSize_cast,rankTwoSideSum_cast,
    rankTwoSideSum_cast,hJ,hq,hR,rankTwo_b2] at h
  exact h

theorem rankTwoWeak_affordable {n A a c : ℕ} {s : RankTwoSig}
    (hi : RankTwoIndices n A a c) (hs : rankTwoWeakScreen n A a c = some s) :
    RankTwoAffordable n A a c := by
  obtain ⟨b,d,hab,hcd,hA,hn⟩ := rankTwoIndices_iff.mp hi
  have hb' : (0:ℤ) ≤ b := by omega
  have hd' : (0:ℤ) ≤ d := by omega
  have hab' : (b:ℤ) < a := by omega
  have hcd' : (d:ℤ) < c := by omega
  have hA' : (A:ℤ) = a+b+1 := by omega
  have hn' : (n:ℤ) = a+b+c+d+2 := by omega
  obtain ⟨hp,h⟩ := rankTwoWeakShift_of_pass hb' hab' hd' hcd' hA' hn' (by simpa using hs)
  simpa using rankTwoShift_affordable hb' hab' hd' hcd' hA' hn' hp h

theorem rankTwoPruned_direct (cert : rankTwoPrunedGroup 4 104 = true)
    {n A a c : ℕ} {s : RankTwoSig} (hn : n ≤ 107) (hi : RankTwoIndices n A a c)
    (hs : rankTwoWeakScreen n A a c = some s) :
    rankTwoFrontierMalformed (n,A,a,c) = true := by
  have hsize := rankTwoSplitIndices_iff.mp hi.1
  have hmem : n ∈ List.range' 4 104 := List.mem_range'_1.mpr (by omega)
  have hm := rankTwoPruned_mem hi (rankTwoWeak_affordable hi hs) hs
  have hall := List.all_eq_true.mp cert n hmem
  exact List.all_eq_true.mp hall _ (List.mem_flatMap.mpr ⟨A,hi.1,hm⟩)

end YoungBand

end


/- Module RankTwoLeafComplete -/
section
namespace YoungBand
theorem rankTwoFullDirectCertificate : RankTwoDirectCertificate := by
  intro n A a c s hn hi hs
  exact rankTwoPruned_direct rankTwoPruned_certificate hn hi hs

theorem rankTwo_exact_leaf : rankTwoProposedLeaf :=
  rankTwo_prospective_leaf rankTwoFullDirectCertificate

end YoungBand

end




open scoped BigOperators

/-! The extension-to-deletion triangular transform is from @dogaozden,
PR #214208; the rank-at-most-two deletion reconstruction is from @WahajAB,
PR #288385. This theorem combines those accepted arguments at the exact
R3.H1 statement, without assuming the rich-shape or number-of-corners conditions. -/
private theorem sameDeletionData (μ ν : YoungDiagram)
    (he : ∀ k : ℕ, OMA.S_mo_444983.ext μ k = OMA.S_mo_444983.ext ν k) :
    μ.cells.card = ν.cells.card ∧
      ∀ k, (YoungBand.publishedDeletions μ k).ncard = (YoungBand.publishedDeletions ν k).ncard := by
  obtain ⟨A,tri⟩ := Dec02Young.triangular _ _
    (Dec02Young.updown _ _ (Dec02Young.comm_of_deg Dec02Young.gDeg) Dec02Young.gDeg)
  have down (k : ℕ) : Dec02Young.walk Dec02Young.lower k μ = Dec02Young.walk Dec02Young.lower k ν := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have e := he k
      rw [Dec02Young.upEq,Dec02Young.upEq,tri,tri] at e
      have lo : (∑ j ∈ Finset.range k, A k j * Dec02Young.walk Dec02Young.lower j μ) =
        ∑ j ∈ Finset.range k, A k j * Dec02Young.walk Dec02Young.lower j ν := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [ih j (Finset.mem_range.mp hj)]
      rw [lo] at e
      exact Nat.add_right_cancel e
  have area : μ.cells.card = ν.cells.card := by
    apply le_antisymm
    · by_contra! lt
      have hp := Dec02Young.fullDepth μ
      rw [down,Dec02Young.noDepth _ _ lt] at hp
      omega
    · by_contra! lt
      have hp := Dec02Young.fullDepth ν
      rw [←down,Dec02Young.noDepth _ _ lt] at hp
      omega
  refine ⟨area,?_⟩
  intro k
  change Dec02Young.downCount μ k = Dec02Young.downCount ν k
  rw [Dec02Young.downEq,Dec02Young.downEq,down]

theorem OMA.solution : OMA.R_mo_444983_R3.H1 := by
  intro μ ν h he
  obtain ⟨area,down⟩ := sameDeletionData μ ν he
  rcases h with hμ|hν
  · have hd : YoungBand.durfee μ ≤ 2 := by
      simpa only [YoungBand.diag_mem_iff,not_lt] using hμ
    exact YoungBand.rankTwo_deletion_of_certificate YoungBand.rankTwoFullDirectCertificate hd area down
  · have hd : YoungBand.durfee ν ≤ 2 := by
      simpa only [YoungBand.diag_mem_iff,not_lt] using hν
    rcases YoungBand.rankTwo_deletion_of_certificate YoungBand.rankTwoFullDirectCertificate hd area.symm (fun k => (down k).symm) with eq|eq
    · exact Or.inl eq.symm
    · exact Or.inr (YoungDiagram.transpose_eq_iff_eq_transpose.mp eq.symm)
