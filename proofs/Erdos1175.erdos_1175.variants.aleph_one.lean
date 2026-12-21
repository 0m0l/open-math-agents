import FormalConjectures.ErdosProblems.«1175»
import Mathlib.SetTheory.Cardinal.Aleph

/-! Counterexample due to Johan Land (2026); shortening of the merged proof. -/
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
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ h => h.elim (·.1.false) (·.1.false)⟩

lemma index_card : #(Index.{u}) = ℵ_ 1 := mk_ord_toType _

lemma no_nat (c : host.{u}.Coloring ℕ) : False := by
  classical
  let wf : WellFounded (fun a b : Index.{u} => a < b) := wellFounded_lt
  let step (i : Index.{u}) (p : ∀ j : Index.{u}, j < i → ℕ) : ℕ :=
    if h : Function.Injective fun j : Set.Iio i => p j.1 j.2 then c ⟨i, _, h⟩ else 0
  let f : Index.{u} → ℕ := wf.fix step
  let trunc (i : Index.{u}) (j : Set.Iio i) := f j.1
  have eval (i) (hi : Function.Injective (trunc i)) : f i = c ⟨i, trunc i, hi⟩ :=
    (wf.fix_eq step i).trans (dif_pos hi)
  have sep {i j : Index.{u}} (hij : i < j)
      (hi : Function.Injective (trunc i)) (hj : Function.Injective (trunc j)) : f i ≠ f j := by
    rw [eval i hi, eval j hj]
    exact c.valid (Or.inl ⟨hij, fun _ => rfl⟩)
  have inj (i : Index.{u}) : Function.Injective (trunc i) := by
    induction i using wf.induction with
    | _ i ih => exact Function.Injective.of_lt_imp_ne fun a b h => sep h (ih _ a.2) (ih _ b.2)
  have hf : Function.Injective f := Function.Injective.of_lt_imp_ne fun a b h => sep h (inj a) (inj b)
  have := lift_mk_le_lift_mk_of_injective hf
  simp [Index] at this

lemma host_card : host.{u}.chromaticCardinal = ℵ_ 1 := by
  let c : host.{u}.Coloring Index.{u} :=
    ⟨Vertex.level, fun h => h.elim (·.1.ne) (·.1.ne')⟩
  refine le_antisymm (csInf_le' ⟨Index, index_card, ⟨c⟩⟩) (le_csInf ⟨_, Index, index_card, ⟨c⟩⟩ ?_)
  rintro k ⟨C, rfl, ⟨cc⟩⟩
  by_contra! hk
  obtain ⟨e⟩ := (Cardinal.le_def C (ULift.{u} ℕ)).mp (by simpa using lt_aleph_one_iff.mp hk)
  exact no_nat ⟨fun v => (e (cc v)).down, fun hab he => cc.valid hab (e.injective (ULift.ext _ _ he))⟩

lemma below_unique {a b c : Vertex.{u}} (ha : Below a c) (hb : Below b c)
    (he : a.level = b.level) : a = b := by
  obtain ⟨a, fa, _⟩ := a
  obtain ⟨b, fb, _⟩ := b
  cases he
  obtain rfl : fa = fb := funext fun i => (ha.2 i).trans (hb.2 i).symm
  rfl

lemma sub_card (H : host.{u}.Subgraph) (hH : H.coe.CliqueFree 3) :
    H.coe.chromaticCardinal ≤ ℵ₀ := by
  classical
  let P (b : H.verts) := ∃ a : H.verts, H.coe.Adj a b ∧ Below a.1 b.1
  let color (b : H.verts) : ℕ :=
    if h : P b then b.1.value ⟨h.choose.1.level, h.choose_spec.2.1⟩ + 1 else 0
  have ordered {s t : H.verts} (hst : H.coe.Adj s t) (ht : Below s.1 t.1) : color s ≠ color t := by
    have pt : P t := ⟨s, hst, ht⟩
    simp only [color, dif_pos pt]
    split_ifs with ps
    · intro he
      obtain ⟨ha, ha'⟩ := ps.choose_spec
      obtain ⟨hb, hb'⟩ := pt.choose_spec
      have hab : Below ps.choose.1 t.1 := ⟨ha'.1.trans ht.1, fun i => (ha'.2 i).trans (ht.2 _)⟩
      have := below_unique hab hb' (congrArg Subtype.val
        (t.1.distinct ((ht.2 _).symm.trans (Nat.succ.inj he))))
      exact hH _ (is3Clique_triple_iff.mpr ⟨ha, Subtype.ext this ▸ hb, hst⟩)
    · exact (Nat.succ_ne_zero _).symm
  refine csInf_le' ⟨ULift.{u} ℕ, by simp, ⟨⟨fun a => ULift.up (color a), fun {a b} hab he => ?_⟩⟩⟩
  rcases H.adj_sub hab with h | h
  · exact ordered hab h (congrArg ULift.down he)
  · exact ordered hab.symm h (congrArg ULift.down he.symm)

end OMA

theorem OMA.disproof : ¬ (type_of% @Erdos1175.erdos_1175.variants.aleph_one) := fun h => by
  obtain ⟨H, hH, he⟩ := h OMA.Vertex OMA.host OMA.host_card
  exact (he ▸ OMA.sub_card H hH).not_gt aleph0_lt_aleph_one
