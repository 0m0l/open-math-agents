import FormalConjectures.ErdosProblems.«1175»
import Mathlib.SetTheory.Cardinal.Aleph

-- Problem: Erdős Problem 1175 — aleph one
-- The sequence-tree counterexample is due to Johan Land (2026).
open Cardinal SimpleGraph
universe u
namespace OMA

abbrev Index : Type u := (ℵ_ 1 : Cardinal.{u}).ord.ToType

structure Vertex : Type u where
  level : Index.{u}
  value : Set.Iio level → ℕ
  distinct : Function.Injective value

def Below (a b : Vertex.{u}) : Prop :=
  ∃ h : a.level < b.level, ∀ i : Set.Iio a.level, a.value i = b.value ⟨i.1, i.2.trans h⟩

def host : SimpleGraph Vertex.{u} where
  Adj a b := Below a b ∨ Below b a
  symm := ⟨by intro a b h; exact h.symm⟩
  loopless := ⟨fun a h => h.elim (fun h => (lt_irrefl a.level) h.1) (fun h => (lt_irrefl a.level) h.1)⟩

lemma index_card : #(Index.{u}) = ℵ_ 1 := mk_ord_toType _

lemma no_nat (c : host.{u}.Coloring ℕ) : False := by
  classical
  let wf : WellFounded (fun a b : Index.{u} => a < b) := wellFounded_lt
  let step (i : Index.{u}) (p : ∀ j : Index.{u}, j < i → ℕ) : ℕ :=
    let v : Set.Iio i → ℕ := fun j => p j.1 j.2
    if h : Function.Injective v then c ⟨i, v, h⟩ else 0
  let f : Index.{u} → ℕ := wf.fix step
  let trunc (i : Index.{u}) := fun j : Set.Iio i => f j.1
  have eval (i : Index.{u}) (hi : Function.Injective (trunc i)) : f i = c ⟨i, trunc i, hi⟩ := by
    change wf.fix step i = _
    rw [WellFounded.fix_eq]
    exact dif_pos hi
  have sep (i j : Index.{u}) (hij : i < j)
      (hi : Function.Injective (trunc i)) (hj : Function.Injective (trunc j)) : f i ≠ f j := by
    rw [eval i hi, eval j hj]
    exact c.valid (show host.Adj ⟨i, trunc i, hi⟩ ⟨j, trunc j, hj⟩ from Or.inl ⟨hij, fun _ => rfl⟩)
  have inj (i : Index.{u}) : Function.Injective (trunc i) := by
    induction i using wf.induction with
    | _ i ih =>
      intro a b he
      apply Subtype.ext
      rcases lt_trichotomy a.1 b.1 with h | h | h
      · exact False.elim (sep a.1 b.1 h (ih a.1 a.2) (ih b.1 b.2) he)
      · exact h
      · exact False.elim (sep b.1 a.1 h (ih b.1 b.2) (ih a.1 a.2) he.symm)
  have hf : Function.Injective f := by
    intro a b he
    rcases lt_trichotomy a b with h | h | h
    · exact False.elim (sep a b h (inj a) (inj b) he)
    · exact h
    · exact False.elim (sep b a h (inj b) (inj a) he.symm)
  have hle : #(Index.{u}) ≤ #(ULift.{u} ℕ) :=
    mk_le_of_injective (show Function.Injective (fun i => ULift.up (f i) : Index.{u} → ULift.{u} ℕ) from
      fun _ _ h => hf (congrArg ULift.down h))
  rw [index_card, mk_uLift, mk_nat, lift_aleph0] at hle
  exact (not_le_of_gt aleph0_lt_aleph_one) hle

lemma host_card : host.{u}.chromaticCardinal = ℵ_ 1 := by
  let c : host.{u}.Coloring Index.{u} := by
    refine ⟨Vertex.level, ?_⟩
    intro a b h
    change Below a b ∨ Below b a at h
    exact h.elim (fun h => ne_of_lt h.1) (fun h => ne_of_gt h.1)
  apply le_antisymm
  · apply csInf_le
    · exact ⟨0, fun _ _ => zero_le⟩
    · exact ⟨Index, index_card, ⟨c⟩⟩
  · apply le_csInf
    · exact ⟨_, Index, index_card, ⟨c⟩⟩
    · rintro k ⟨C, rfl, ⟨cc⟩⟩
      by_contra! hk
      have hle : #C ≤ #(ULift.{u} ℕ) := by
        simpa using (lt_aleph_one_iff.mp hk)
      obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hle
      apply no_nat
      refine ⟨fun v => (e (cc v)).down, ?_⟩
      intro a b hab he
      apply cc.valid hab
      exact e.injective (ULift.ext _ _ he)

lemma below_trans {a b c : Vertex.{u}} (h : Below a b) (k : Below b c) : Below a c :=
  ⟨h.1.trans k.1, fun i => (h.2 i).trans (k.2 ⟨i.1, i.2.trans h.1⟩)⟩

lemma below_unique {a b c : Vertex.{u}} (ha : Below a c) (hb : Below b c)
    (he : a.level = b.level) : a = b := by
  cases a with
  | mk a fa hfa =>
    cases b with
    | mk b fb hfb =>
      change a = b at he
      subst b
      have heq : fa = fb := funext fun i => (ha.2 i).trans (hb.2 i).symm
      subst fb
      rfl

lemma sub_card (H : host.{u}.Subgraph) (hH : H.coe.CliqueFree 3) :
    H.coe.chromaticCardinal ≤ ℵ₀ := by
  classical
  let P (b : H.verts) := ∃ a : H.verts, H.coe.Adj a b ∧ Below a.1 b.1
  let color (b : H.verts) : ℕ :=
    if h : P b then b.1.value ⟨(Classical.choose h).1.level, (Classical.choose_spec h).2.1⟩ + 1 else 0
  have ordered {s t : H.verts} (hst : H.coe.Adj s t) (ht : Below s.1 t.1) : color s ≠ color t := by
    intro he
    have pt : P t := ⟨s, hst, ht⟩
    have et : color t = t.1.value ⟨(Classical.choose pt).1.level, (Classical.choose_spec pt).2.1⟩ + 1 := dif_pos pt
    by_cases ps : P s
    · have es : color s = s.1.value ⟨(Classical.choose ps).1.level, (Classical.choose_spec ps).2.1⟩ + 1 := dif_pos ps
      let a := Classical.choose ps
      let b := Classical.choose pt
      have ha : H.coe.Adj a s ∧ Below a.1 s.1 := Classical.choose_spec ps
      have hb : H.coe.Adj b t ∧ Below b.1 t.1 := Classical.choose_spec pt
      have ev : s.1.value ⟨a.1.level, ha.2.1⟩ = t.1.value ⟨b.1.level, hb.2.1⟩ :=
        Nat.succ.inj (es.symm.trans (he.trans et))
      have ev' := (ht.2 ⟨a.1.level, ha.2.1⟩).symm.trans ev
      have el : a.1.level = b.1.level := congrArg Subtype.val (t.1.distinct ev')
      have eab : a = b := Subtype.ext (below_unique (below_trans ha.2 ht) hb.2 el)
      have hat : H.coe.Adj a t := eab ▸ hb.1
      apply hH ({a, s, t} : Finset H.verts)
      exact is3Clique_triple_iff.mpr ⟨ha.1, hat, hst⟩
    · have es : color s = 0 := dif_neg ps
      rw [es, et] at he
      exact Nat.noConfusion he
  let c : H.coe.Coloring (ULift.{u} ℕ) := by
    refine ⟨fun a => ULift.up (color a), ?_⟩
    intro a b hab he
    have hh : Below a.1 b.1 ∨ Below b.1 a.1 := H.adj_sub hab
    rcases hh with h | h
    · exact ordered hab h (congrArg ULift.down he)
    · exact ordered hab.symm h (congrArg ULift.down he.symm)
  apply csInf_le
  · exact ⟨0, fun _ _ => zero_le⟩
  · exact ⟨ULift.{u} ℕ, by simp, ⟨c⟩⟩

end OMA

theorem OMA.disproof : ¬ (type_of% @Erdos1175.erdos_1175.variants.aleph_one) := by
  intro h
  obtain ⟨H, hH, he⟩ := h OMA.Vertex OMA.host OMA.host_card
  have hc := OMA.sub_card H hH
  rw [he] at hc
  exact (not_le_of_gt aleph0_lt_aleph_one) hc
