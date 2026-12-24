import OMAStatements.S_mo_440338

/-!
The forward direction pulls back well-founded membership. The reverse
direction uses well-founded recursion. For the model construction,
reverse longer and longer pieces of an ascending chain in an ultrapower.
Keep its descending chain when passing to a countable elementary
substructure and transport that structure onto the natural numbers.
-/

namespace Henkin

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open Filter Cardinal OMA.S_mo_440338

private lemma criterion (E : ℕ → ℕ → Prop) :
    (∃ F, Collapse E F) ↔ WellFounded E := by
  constructor
  · rintro ⟨F,hF⟩
    exact Subrelation.wf (q := E) (r := InvImage (· ∈ ·) F)
      (fun {m n} h => (hF n (F m)).2 ⟨m,h,rfl⟩)
      (InvImage.wf F (IsWellFounded.wf : WellFounded (fun x y : ZFSet.{0} => x ∈ y)))
  · intro h
    let body : (n : ℕ) → ((m : ℕ) → E m n → ZFSet.{0}) → ZFSet.{0} :=
      fun n recu => ZFSet.range (fun m : {m // E m n} => recu m m.property)
    refine ⟨h.fix body, ?_⟩
    intro n z
    conv_lhs => rw [WellFounded.fix_eq]
    unfold body
    rw [ZFSet.mem_range]
    exact ⟨fun ⟨m,hm⟩ => ⟨m,m.property,hm⟩,fun ⟨m,h1,h2⟩ => ⟨⟨m,h1⟩,h2⟩⟩

private lemma language_small : Language.graph.card ≤ ℵ₀ := by
  exact Cardinal.mk_le_aleph0

private lemma downward (U : Type) [Language.graph.Structure U] [Infinite U]
    (d : ℕ → U) (hd : ∀ i, belongs (d (i+1)) (d i)) :
    ∃ B : Language.graph.Structure ℕ,
      letI := B
      (U ≅[Language.graph] ℕ) ∧ (∃ e : ℕ → ℕ, ∀ i, belongs (e (i+1)) (e i)) := by
  obtain ⟨S,hs,hc⟩ := Language.graph.exists_elementarySubstructure_card_eq
    (Set.range d) (ℵ₀ : Cardinal.{0}) le_rfl (by simpa using (mk_range_le (f := d)))
    (by simpa using language_small) (by simp)
  have hc' : #S = #ℕ := by simpa using hc
  obtain ⟨e⟩ := Cardinal.eq.mp hc'
  let _ : Language.graph.Structure ℕ := e.inducedStructure
  let f : S ≃[Language.graph] ℕ := e.inducedStructureEquiv
  let t (i : ℕ) : S := ⟨d i,hs (Set.mem_range_self i)⟩
  refine ⟨inferInstance,?_,fun i => f (t i),?_⟩
  · exact S.elementarilyEquivalent.symm.trans (StrongHomClass.elementarilyEquivalent f)
  intro i
  have h : belongs (t (i+1)) (t i) := (S.subtype.map_rel adj ![t (i+1),t i]).mp (by
    have q : S.subtype ∘ ![t (i+1),t i] = ![d (i+1),d i] := by
      funext j
      fin_cases j <;> rfl
    rw [q]
    exact hd i)
  have q : f ∘ ![t (i+1),t i] = ![f (t (i+1)),f (t i)] := by
    funext j
    fin_cases j <;> rfl
  unfold belongs
  rw [← q]
  exact (f.map_rel adj _).mpr h

private lemma ascend (M : Type) [Language.graph.Structure M] [Infinite M]
    (h : ∀ x : M, ∃ y : M, belongs x y) :
    ∃ (U : Type) (_ : Language.graph.Structure U), Infinite U ∧
      (M ≅[Language.graph] U) ∧ (∃ d : ℕ → U, ∀ i, belongs (d (i+1)) (d i)) := by
  classical
  choose f hf using h
  let x := Classical.arbitrary M
  let c (n : ℕ) := f^[n] x
  have hstep (n : ℕ) : belongs (c n) (c (n+1)) := by
    simpa [c,Function.iterate_succ_apply'] using hf (c n)
  let u := hyperfilter ℕ
  let U := (u : Filter ℕ).Product fun _ => M
  let a (n i : ℕ) := c (i - n)
  let d (n : ℕ) : U := ↑(a n)
  refine ⟨U,inferInstance,?_,?_,d,?_⟩
  · let j : M → U := fun x => ↑(fun _ : ℕ => x)
    exact Infinite.of_injective j (fun _ _ h => Germ.const_inj (l := (u : Filter ℕ)) |>.mp h)
  · apply elementarilyEquivalent_iff.mpr
    intro φ
    exact ((Ultraproduct.sentence_realize (M := fun _ : ℕ => M) (u := u) φ).trans
      eventually_const).symm
  intro n
  have H : ∀ᶠ i in (u : Filter ℕ), belongs (a (n+1) i) (a n i) := by
    filter_upwards [(eventually_ge_atTop (n+1)).filter_mono Nat.hyperfilter_le_atTop] with i hi
    unfold a
    have e : i - n = i - (n+1) + 1 := by omega
    rw [e]
    exact hstep _
  let b : Fin 2 → ℕ → M := ![a (n+1),a n]
  have hb : ![d (n+1), d n] = (fun i => (b i : U)) := by
    funext i
    fin_cases i <;> rfl
  unfold belongs
  rw [hb]
  apply (relMap_quotient_mk' ((u : Filter ℕ).productSetoid (fun _ => M)) adj b).mpr
  change ∀ᶠ i in (u : Filter ℕ), RelMap adj (fun j => b j i)
  filter_upwards [H] with i hi
  have he : (fun j => b j i) = ![a (n+1) i, a n i] := by
    funext j
    fin_cases j <;> rfl
  rw [he]
  exact hi

end Henkin

open Henkin OMA.S_mo_440338

theorem OMA.solution : type_of% @OMA.S_mo_440338.main := by
  refine ⟨criterion, ?_⟩
  intro M _ _ h
  obtain ⟨U,inst,hU,he,d,hd⟩ := ascend M h
  obtain ⟨B,hB,e,he'⟩ := downward U d hd
  refine ⟨B,he.trans hB,⟨e,he'⟩,?_⟩
  intro hf
  exact (wellFounded_iff_isEmpty_descending_chain.mp
    ((criterion belongs).mp hf)).false ⟨e,he'⟩
