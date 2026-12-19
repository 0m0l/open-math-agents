import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib.Tactic

/-! Exclude two simultaneous exterior joins on heavy line zero in each of
the first 28 marked weight-nineteen representatives. Each forced pair alone
is compatible with all relevant interior supports. Together the two pairs
use every remaining possible partner of a third medium line. -/
namespace MarkedExteriorPairs
open Finset
open private layout representativeRow markedMiddle column Valid HasLayout Recorded from OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

abbrev R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
abbrev P := Fin 19 ⊕ Fin 92
abbrev Model := R → P → Bool
abbrev heavy (a : Fin 6) : R := .inl a
abbrev med (b : Fin 37) : R := .inr (.inl b)
def Join (M : Model) (a : Fin 6) (b c : Fin 37) : Prop :=
  ∃ q : Fin 92, M (heavy a) (.inr q) = true ∧ M (med b) (.inr q) = true ∧ M (med c) (.inr q) = true

theorem Join.symm {M : Model} {a b c} (j : Join M a b c) : Join M a c b := by
  obtain ⟨q,h,k,l⟩ := j
  exact ⟨q,h,l,k⟩

private theorem unique_intersection {M : Model} (h : Valid M) {l k : R} (ne : l ≠ k)
    {p q : P} (hlp : M l p = true) (hkp : M k p = true)
    (hlq : M l q = true) (hkq : M k q = true) : p=q := by
  obtain ⟨_,_,only⟩ := h.2.2.1 l k ne
  exact (only _ ⟨hlp,hkp⟩).trans (only _ ⟨hlq,hkq⟩).symm

private theorem two {M : Model} (h : Valid M) {q a b}
    (ha : M (heavy a) (.inr q) = true) (hb : M (med b) (.inr q) = true) :
    (univ.filter fun k : Fin 37 => M (med k) (.inr q) = true).card = 2 := by
  have posA : 0 < (univ.filter fun j : Fin 6 => M (heavy j) (.inr q) = true).card :=
    card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  have posB : 0 < (univ.filter fun k : Fin 37 => M (med k) (.inr q) = true).card :=
    card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,hb⟩⟩
  have eq := h.2.2.2.2.2.2.2.2 q
  change (univ.filter fun k : Fin 37 => M (med k) (.inr q) = true).card +
    2 * (univ.filter fun j : Fin 6 => M (heavy j) (.inr q) = true).card = 4 at eq
  omega

theorem unique_mate {M : Model} (h : Valid M) {a b c d} (bc : b≠c) (bd : b≠d)
    (j₁ : Join M a b c) (j₂ : Join M a b d) : c=d := by
  obtain ⟨q,hA,hB,hC⟩:=j₁
  obtain ⟨q',hA',hB',hD⟩:=j₂
  have same := unique_intersection h (l:=heavy a) (k:=med b) (by simp) hA hB hA' hB'
  have eq : q=q' := Sum.inr.inj same
  subst q'
  by_contra cd
  let T:=univ.filter fun k : Fin 37 => M (med k) (.inr q) = true
  have small : T.card=2 := two h hA hB
  have sub : ({b,c,d} : Finset (Fin 37)) ⊆ T := by
    intro k hk
    rcases mem_insert.mp hk with rfl|hk
    · exact mem_filter.mpr ⟨mem_univ _,hB⟩
    rcases mem_insert.mp hk with rfl|hk
    · exact mem_filter.mpr ⟨mem_univ _,hC⟩
    rw [mem_singleton.mp hk]
    exact mem_filter.mpr ⟨mem_univ _,hD⟩
  have := card_le_card sub
  have size : ({b,c,d} : Finset (Fin 37)).card = 3 := by simp [bc,bd,cd]
  omega

structure Witness where
  b : Fin 37
  u : Fin 37
  v : Fin 37
  x : Fin 37
  y : Fin 37
  deriving DecidableEq, Inhabited

def witness : Fin 28 → Witness :=
  ![⟨32,14,30,22,24⟩,⟨26,13,22,20,30⟩,⟨26,13,22,20,30⟩,⟨26,13,22,20,30⟩,
    ⟨32,14,30,22,24⟩,⟨26,13,22,20,30⟩,⟨30,14,32,20,26⟩,⟨32,14,30,22,24⟩,
    ⟨30,14,32,20,26⟩,⟨32,14,30,22,24⟩,⟨22,13,26,24,32⟩,⟨22,13,26,24,32⟩,
    ⟨22,13,26,24,32⟩,⟨30,14,32,20,26⟩,⟨30,14,32,20,26⟩,⟨35,13,20,14,24⟩,
    ⟨30,14,32,20,26⟩,⟨30,14,32,20,26⟩,⟨22,13,26,24,32⟩,⟨22,13,26,24,32⟩,
    ⟨30,14,32,20,26⟩,⟨32,14,30,22,24⟩,⟨26,13,22,20,30⟩,⟨26,13,22,20,30⟩,
    ⟨30,14,32,20,26⟩,⟨32,14,30,22,24⟩,⟨22,13,26,24,32⟩,⟨22,13,26,24,32⟩]
abbrev idx (i : Fin 28) : Fin 50 := ⟨i.val,by omega⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem table : ∀ i : Fin 28,
    let w := witness i
    (w.b≠w.u ∧ w.b≠w.v ∧ w.b≠w.x ∧ w.b≠w.y ∧ w.u≠w.v ∧ w.x≠w.y) ∧
    (∀ p ∈ representativeRow (idx i) w.b, (0 : Fin 6) ∉ layout p) ∧
    ∀ c : Fin 37, c≠w.b →
      (∀ p ∈ representativeRow (idx i) c, (0 : Fin 6) ∉ layout p) →
      Disjoint (representativeRow (idx i) w.b) (representativeRow (idx i) c) →
      c=w.u ∨ c=w.v ∨ c=w.x ∨ c=w.y := by decide +kernel

theorem forbidden_pairs {M : Model} (valid : Valid M) (i : Fin 28)
    (move : Equiv.Perm (Fin 19)) (rows : Equiv.Perm (Fin 6)) (middle : Equiv.Perm (Fin 37))
    (heavyMap : ∀ p a, a ∈ layout p ↔ M (heavy (rows a)) (.inl (move p)) = true)
    (middleMap : ∀ b, markedMiddle M b = (representativeRow (idx i) (middle b)).map move.toEmbedding) :
    let w:=witness i
    ¬(Join M (rows 0) (middle.symm w.u) (middle.symm w.v) ∧
      Join M (rows 0) (middle.symm w.x) (middle.symm w.y)) := by
  dsimp only
  let w:=witness i
  obtain ⟨distinct,apart,cover⟩:=table i
  obtain ⟨bu,bv,bx,byy,uvne,xyne⟩ := distinct
  have marked (b : Fin 37) (p : Fin 19) :
      M (med (middle.symm b)) (.inl (move p)) = true ↔ p ∈ representativeRow (idx i) b := by
    have m := Finset.ext_iff.mp (middleMap (middle.symm b)) (move p)
    simpa [markedMiddle] using m
  rintro ⟨uv,xy⟩
  obtain ⟨p,⟨ha,hb⟩,_⟩ := valid.2.2.1 (heavy (rows 0)) (med (middle.symm w.b)) (by simp)
  cases p with
  | inl p =>
    let v := move.symm p
    have h1 : (0 : Fin 6) ∈ layout v := (heavyMap v 0).mpr (by simpa [v] using ha)
    have h2 : v ∈ representativeRow (idx i) w.b := (marked w.b v).mp (by simpa [v] using hb)
    exact apart v h2 h1
  | inr q =>
    let T := univ.filter fun k : Fin 37 => M (med k) (.inr q) = true
    have hB : middle.symm w.b ∈ T := mem_filter.mpr ⟨mem_univ _,hb⟩
    have sz : T.card=2 := two valid ha hb
    have nne : (T.erase (middle.symm w.b)).Nonempty := card_pos.mp (by rw [card_erase_of_mem hB,sz]; decide)
    obtain ⟨d,hd⟩ := nne
    obtain ⟨db,hm⟩ := mem_erase.mp hd
    let c := middle d
    have dc : middle.symm c=d := middle.symm_apply_apply _
    have cb : c≠w.b := fun h => db (by simpa [←h] using dc.symm)
    have hdq : M (med (middle.symm c)) (.inr q) = true := by simpa [dc] using (mem_filter.mp hm).2
    have avoid (l k : R) (ne : l≠k) (hl : M l (.inr q)=true) (hk : M k (.inr q)=true)
        (p : Fin 19) (lp : M l (.inl (move p))=true) (kp : M k (.inl (move p))=true) : False := by
      cases unique_intersection valid ne hl hk lp kp
    have ac : ∀ p ∈ representativeRow (idx i) c, (0 : Fin 6) ∉ layout p := by
      intro p hp ah
      exact avoid _ _ (by simp) ha hdq p ((heavyMap p 0).mp ah) ((marked c p).mpr hp)
    have bc : Disjoint (representativeRow (idx i) w.b) (representativeRow (idx i) c) := by
      rw [disjoint_left]
      intro p h₁ h₂
      exact avoid _ _ (by simp [cb.symm]) hb hdq p ((marked _ p).mpr h₁) ((marked c p).mpr h₂)
    have j : Join M (rows 0) (middle.symm c) (middle.symm w.b) := ⟨q,ha,hdq,hb⟩
    have blocked {r s t : Fin 37} (rs : r ≠ s) (rt : r ≠ t) (st : s ≠ t)
        (js : Join M (rows 0) (middle.symm r) (middle.symm s))
        (jt : Join M (rows 0) (middle.symm r) (middle.symm t)) : False :=
      st (middle.symm.injective (unique_mate valid (middle.symm.injective.ne rs)
        (middle.symm.injective.ne rt) js jt))
    rcases cover c cb ac bc with h|h|h|h
    · rw [h] at j
      exact blocked bu.symm uvne bv j uv
    · rw [h] at j
      exact blocked bv.symm uvne.symm bu j uv.symm
    · rw [h] at j
      exact blocked bx.symm xyne byy j xy
    · rw [h] at j
      exact blocked byy.symm xyne.symm bx j xy.symm

end MarkedExteriorPairs

private theorem witness_lookup : ∀ i : Fin 14,
    let d : Fin 37 × Fin 37 × Fin 37 × Fin 37 :=
      if i.val ∈ ([1,2,3,5] : List Nat) then (13,22,20,30) else
      if i.val ∈ ([6,8,13] : List Nat) then (14,32,20,26) else
      if 10 ≤ i.val then (13,26,24,32) else (14,30,22,24)
    let w := MarkedExteriorPairs.witness ⟨i.val,by omega⟩
    d = (w.u,w.v,w.x,w.y) := by decide +kernel

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro M i hl move rows middle hm ht
  dsimp only
  rw [witness_lookup i]
  exact MarkedExteriorPairs.forbidden_pairs hl.1 ⟨i.val,by omega⟩ move rows middle hm ht
