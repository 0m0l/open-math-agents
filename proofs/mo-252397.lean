import OMAStatements.S_mo_252397
import Mathlib.Tactic.Tauto
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Order.WellFounded

/-!
Credit: @PianothShaveck (astra63-campaign5-A, gpt-6.3-astra)

Crux. In upward-closure coordinates, the PID gates are intersection
and union. Distributivity is exactly the mixed crossing law. In contrast
a reversible one-way update on a finite poset cannot move any colour,
since each orbit is a cycle. The final inversion is triangular.
-/

open Finset OMA.S_mo_252397
noncomputable section
namespace PID

variable {n : ℕ}

lemma below {q : Colour n} {B : Set (Fin n)} (h : B ∈ q.val) :
    ∃ A ∈ sources q, A ⊆ B := by
  obtain ⟨A,hA,hmin⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ q.val) B h
  exact ⟨A,hmin,hA⟩

lemma le_iff (a b : Colour n) :
    b.val ⊆ a.val ↔ ∀ B ∈ sources b, ∃ A ∈ sources a, A ⊆ B := by
  refine ⟨fun h B hB => below (h hB.1), ?_⟩
  intro h s hs
  obtain ⟨B,hB,e⟩ := below (q := b) hs
  obtain ⟨A,hA,d⟩ := h B hB
  exact a.property.2.2 _ _ hA.1 (d.trans e)

lemma wires (s : Finset (Fin n)) (hs : s.Nonempty) :
    ∃ q : Colour n, Built q ∧ ∀ t, t ∈ q.val ↔ ∀ i ∈ s, i ∈ t := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    refine ⟨input i, .leaf i, fun t => ?_⟩
    simp [input]
  | cons i s hi hs ih =>
    obtain ⟨q,hq,hmem⟩ := ih
    refine ⟨update .joint (input i) q, .cross _ (.leaf i) hq, fun t => ?_⟩
    change i ∈ t ∧ t ∈ q.val ↔ _
    simp [hmem]

lemma layers (s : Finset (Set (Fin n))) (hs : s.Nonempty) (he : ∅ ∉ s) :
    ∃ q : Colour n, Built q ∧ ∀ t, t ∈ q.val ↔ ∃ A ∈ s, A ⊆ t := by
  classical
  have one (A : Set (Fin n)) (ha : A ≠ ∅) :
      ∃ q : Colour n, Built q ∧ ∀ t, t ∈ q.val ↔ A ⊆ t := by
    obtain ⟨q,hq,hmem⟩ := wires A.toFinset (Set.toFinset_nonempty.mpr
      (Set.nonempty_iff_ne_empty.mpr ha))
    refine ⟨q,hq,fun t => ?_⟩
    simpa [Set.subset_def] using hmem t
  induction hs using Finset.Nonempty.cons_induction with
  | singleton A =>
    obtain ⟨q,hq,hmem⟩ := one A (by rintro rfl; simp at he)
    exact ⟨q,hq,fun t => by simp [hmem]⟩
  | cons A s hA hs ih =>
    obtain ⟨q,hq,hmem⟩ := ih (fun h => he (mem_cons.mpr (.inr h)))
    obtain ⟨r,hr,hrm⟩ := one A (by rintro rfl; simp at he)
    refine ⟨update .redundant r q, .cross _ hr hq, fun t => ?_⟩
    change t ∈ r.val ∨ t ∈ q.val ↔ _
    simp [hrm, hmem, or_and_right, exists_or]

lemma all (a : Colour n) : Built a := by
  classical
  obtain ⟨q,hq,hmem⟩ := layers a.val.toFinset
    (Set.toFinset_nonempty.mpr ⟨_, a.property.2.1⟩) (by simpa using a.property.1)
  have he : q = a := by
    apply Subtype.ext
    ext t
    rw [hmem]
    exact ⟨fun ⟨A,hA,ht⟩ => a.property.2.2 _ _ (Set.mem_toFinset.mp hA) ht,
      fun h => ⟨t, Set.mem_toFinset.mpr h, Set.Subset.rfl⟩⟩
  exact he ▸ hq

open scoped Classical in
def totals (n : ℕ) : (Colour n → ℝ) →ₗ[ℝ] (Colour n → ℝ) where
  toFun p a := ∑ b : Colour n with a.val ⊆ b.val, p b
  map_add' p q := by ext a; simp [sum_add_distrib]
  map_smul' k p := by ext a; simp [mul_sum]

lemma invert (R : Colour n → ℝ) : ∃! p, reads R p := by
  classical
  have inj : Function.Injective (totals n) := by
    intro f g h
    by_contra ne
    obtain ⟨x,hx,maxx⟩ := exists_maximal_of_wellFoundedGT (fun a => f a ≠ g a)
      (Function.ne_iff.mp ne)
    let s := univ.filter (fun b : Colour n => x.val ⊆ b.val)
    have mem : x ∈ s := mem_filter.mpr ⟨mem_univ _, Set.Subset.rfl⟩
    have same : ∑ b ∈ s.erase x, f b = ∑ b ∈ s.erase x, g b := by
      apply sum_congr rfl
      intro b hb
      obtain ⟨hne,hb⟩ := mem_erase.mp hb
      have le : x ≤ b := (mem_filter.mp hb).2
      by_contra hbg
      exact hne (le_antisymm (maxx hbg le) le)
    have he : ∑ b ∈ s, f b = ∑ b ∈ s, g b := congrFun h x
    rw [← sum_erase_add _ _ mem, ← sum_erase_add _ g mem, same] at he
    exact hx (add_left_cancel he)
  obtain ⟨p,hp⟩ := LinearMap.surjective_of_injective inj R
  exact ⟨p, fun a _ => congrFun hp.symm a, fun q hq =>
    inj ((funext fun a => (hq a (all a)).symm : totals n q = R).trans hp.symm)⟩

lemma fixed {α : Type} [PartialOrder α] [Finite α] (f : α → α)
    (hi : Function.Injective f) (h : ∀ a, a ≤ f a) (a : α) : f a = a := by
  obtain ⟨k,hk,hper⟩ := hi.mem_periodicPts a
  cases k with
  | zero => omega
  | succ k =>
    have step (m : ℕ) : f a ≤ f^[m+1] a := by
      induction m with
      | zero => exact le_rfl
      | succ m ih => rw [Function.iterate_succ_apply']; exact ih.trans (h _)
    exact le_antisymm ((step k).trans_eq hper) (h a)

lemma rigid (f : Colour n → Colour n → Colour n)
    (h : (∀ a b, a.val ⊆ (f a b).val) ∨ (∀ a b, (f a b).val ⊆ a.val))
    (hi : ∀ b, Function.Injective (fun a => f a b)) (a b : Colour n) : f a b = a := by
  rcases h with h | h
  · exact fixed (fun x => f x b) (hi b) (fun x => h x b) a
  · exact fixed (α := (Colour n)ᵒᵈ) (fun x => f x b) (hi b) (fun x => h x b) a

lemma reversible (hn : 2 ≤ n) (g : Gate) :
    (∃ undo : Colour n → Colour n → Colour n, ∀ a b, undo (update g a b) b = a) ↔
      g = .keep := by
  constructor
  · rintro ⟨u,hu⟩
    have inj (b : Colour n) : Function.Injective (fun a => update g a b) :=
      Function.LeftInverse.injective (g := fun a => u a b) (fun a => hu a b)
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have ne : i ≠ j := by simp [i,j]
    cases g with
    | keep => rfl
    | joint =>
      have he := rigid (update .joint) (Or.inr (fun _ _ => Set.inter_subset_left)) inj
        (input i) (input j)
      have hm : ({i} : Set (Fin n)) ∈ (input i).val := Set.mem_singleton i
      rw [← he] at hm
      exact False.elim (ne (Set.mem_singleton_iff.mp hm.2).symm)
    | redundant =>
      have he := rigid (update .redundant) (Or.inl (fun _ _ => Set.subset_union_left)) inj
        (input i) (input j)
      have hm : ({j} : Set (Fin n)) ∈ (update .redundant (input i) (input j)).val :=
        Or.inr (Set.mem_singleton j)
      rw [he] at hm
      exact False.elim (ne (Set.mem_singleton_iff.mp hm))
  · rintro rfl
    exact ⟨fun a _ => a, fun _ _ => rfl⟩

end PID

open PID

theorem OMA.solution : type_of% @OMA.S_mo_252397.main := by
  intro n
  refine ⟨le_iff, fun _ => rfl, ?_, ?_, PID.all, invert, fun _ _ _ => invert _, rigid, reversible⟩
  · intro g a
    apply Subtype.ext
    cases g <;> simp [update]
  · intro g h a b c
    apply Subtype.ext
    ext x
    cases g <;> cases h <;> simp [update] <;> tauto
