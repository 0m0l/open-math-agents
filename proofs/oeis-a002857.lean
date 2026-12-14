import OMAStatements.S_oeis_a002857
import Mathlib

/-! Boolean functions on `Fin n` correspond to families of subsets of `Fin n`
(the sets of their true points), compatibly with permuting variables. Post
functions correspond to families without `∅` containing `univ`, which are exactly
the improper covers; so Post classes are the cover classes minus the proper ones. -/

namespace OMA.P_oeis_a002857

open OMA.S_oeis_a002857 Finset
open scoped Classical

def E (n : ℕ) : ((Fin n → Bool) → Bool) ≃ Finset (Finset (Fin n)) where
  toFun f := univ.filter fun s => f (· ∈ s)
  invFun H v := ({i | v i} : Finset _) ∈ H
  left_inv f := by ext v; simp
  right_inv H := by ext s; simp

lemma mem_act {n : ℕ} (σ : Equiv.Perm (Fin n)) (H : Finset (Finset (Fin n))) (s) :
    s ∈ permActHypergraph σ H ↔ s.map σ.symm.toEmbedding ∈ H := by
  simp only [permActHypergraph, mem_image]
  exact ⟨by rintro ⟨t, ht, rfl⟩; simpa [map_map], fun h => ⟨_, h, by ext; simp⟩⟩

lemma equiv_iff {n : ℕ} (f g : (Fin n → Bool) → Bool) :
    boolFnEquiv n f g ↔ hypergraphEquiv n (E n f) (E n g) :=
  exists_congr fun σ => by
    have : E n (permActBoolFn σ f) = permActHypergraph σ (E n f) := by
      ext s; simp [E, mem_act, permActBoolFn, Function.comp_def]
      exact mem_filter.trans (and_iff_right (mem_univ _))
    rw [← this, (E n).apply_eq_iff_eq]

lemma post_iff {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsPostBoolFn n f ↔ IsCover n (E n f) ∧ univ ∈ E n f := by
  simp [IsPostBoolFn, IsCover, E]
  exact fun h _ i => ⟨univ, by simpa, mem_univ i⟩

theorem solve (n : ℕ) : a002857 n = a055621 n - a055152 n := by
  let r {p : Finset (Finset (Fin n)) → Prop} (x y : Subtype p) := hypergraphEquiv n x.1 y.1
  let e : Quot (@r (IsCover n)) ≃ Quot (@r (IsProperCover n)) ⊕ Quot (@r fun H => IsCover n H ∧ univ ∈ H) :=
  { toFun := Quot.lift (fun x => if hu : univ ∈ x.1 then .inr (Quot.mk _ ⟨x.1, x.2, hu⟩)
      else .inl (Quot.mk _ ⟨x.1, x.2, hu⟩)) fun x y h => by
        have : univ ∈ x.1 ↔ univ ∈ y.1 := by obtain ⟨σ, h⟩ := h; simp [← h, mem_act]
        split_ifs <;> first | exact congrArg _ (Quot.sound h) | tauto
    invFun := Sum.elim (Quot.map (fun x => ⟨x.1, x.2.1⟩) fun _ _ => id)
      (Quot.map (fun x => ⟨x.1, x.2.1⟩) fun _ _ => id)
    left_inv := Quot.ind fun x => by by_cases h : univ ∈ x.1 <;> simp [h] <;> rfl
    right_inv := by rintro (q | q) <;> induction q using Quot.ind <;> rename_i x <;> simp [Quot.map, x.2.2] }
  have : Finite (Quot (@r fun H => IsCover n H ∧ univ ∈ H)) := Finite.of_surjective _ Quot.mk_surjective
  have := Nat.card_congr e
  rw [Nat.card_sum] at this
  rw [a002857, Nat.card_congr (Quot.congr (rb := r) ((E n).subtypeEquiv (q := fun H => IsCover n H ∧ univ ∈ H) post_iff) fun f g => equiv_iff f.1 g.1),
    a055621, a055152]
  exact (Nat.sub_eq_of_eq_add' this).symm

end OMA.P_oeis_a002857

theorem OMA.solution : type_of% @OMA.S_oeis_a002857.main := fun n _ => OMA.P_oeis_a002857.solve n
