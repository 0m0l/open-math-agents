import OMAStatements.S_mo_356867
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_356867 OMA.S_mo_356867.LocalLogic

theorem closed_eval {L : Sig} (M : Red L) {n : ℕ} {p : F L n} (h : Constraint p) :
    ∀ a : Fin n → M.D, IsClosed {P : M.D → Bool | eval M P p a} := by
  induction h with
  | @guard n p h =>
    intro a
    have : {P : M.D → Bool | eval M P p a} = {_P | eval M (fun _ => true) p a} := by
      ext P
      exact h M a P _
    rw [this]
    exact isClosed_const
  | pos i =>
    intro a
    exact isClosed_eq (continuous_apply (a i)) continuous_const
  | neg i =>
    intro a
    have : {P : M.D → Bool | eval M P (.neg (.pred i)) a} = {P | P (a i) = false} := by
      ext P
      simp [eval]
    rw [this]
    exact isClosed_eq (continuous_apply (a i)) continuous_const
  | disj _ _ h1 h2 =>
    intro a
    exact (h1 a).union (h2 a)
  | conj _ ih =>
    intro a
    simp only [eval, Set.setOf_forall]
    exact isClosed_iInter fun i => ih i a
  | all _ ih =>
    intro a
    simp only [eval, Set.setOf_forall]
    exact isClosed_iInter fun x => ih _

theorem comp_cons {A B : Type} (e : A → B) {n : ℕ} (x : A) (a : Fin n → A) :
    e ∘ (Fin.cons x a : Fin (n+1) → A) = Fin.cons (e x) (e ∘ a) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem eval_iso {L : Sig} (M N : Red L) (e : M.D ≃ N.D)
    (he : ∀ r t, M.rel r t ↔ N.rel r (e ∘ t)) (Q : N.D → Bool) {n : ℕ} (p : F L n) :
    ∀ a : Fin n → M.D, eval M (Q ∘ e) p a ↔ eval N Q p (e ∘ a) := by
  induction p with
  | eq i j => intro a; simp [eval]
  | atom r t => intro a; exact he r _
  | pred i => intro a; simp [eval]
  | neg p ih => intro a; exact not_congr (ih a)
  | disj p q h1 h2 => intro a; exact or_congr (h1 a) (h2 a)
  | conj I p ih => intro a; exact forall_congr' fun i => ih i a
  | all p ih =>
    intro a
    simp only [eval, ih, comp_cons]
    exact e.forall_congr_left.trans (by simp)
  | unc p ih =>
    intro a
    simp only [eval, ih, comp_cons]
    refine not_congr ?_
    have : {x : M.D | eval N Q p (Fin.cons (e x) (e ∘ a))}
        = e ⁻¹' {y | eval N Q p (Fin.cons y (e ∘ a))} := rfl
    rw [this]
    constructor
    · intro h
      have := h.image e
      rwa [Set.image_preimage_eq _ e.surjective] at this
    · intro h
      exact h.preimage e.injective

def triv (L : Sig) (D : Type) (h : Nonempty D) : Red L := ⟨D, h, fun _ _ => False⟩

theorem ext_step {A B : Type} [Infinite B] {n : ℕ} (a : Fin n → A) (b : Fin n → B)
    (h : ∀ i j, a i = a j ↔ b i = b j) (x : A) :
    ∃ y : B, ∀ i j, (Fin.cons x a : Fin (n+1) → A) i = (Fin.cons x a : Fin (n+1) → A) j ↔
      (Fin.cons y b : Fin (n+1) → B) i = (Fin.cons y b : Fin (n+1) → B) j := by
  have key : ∃ y : B, ∀ i, x = a i ↔ y = b i := by
    by_cases hx : ∃ k, x = a k
    · obtain ⟨k, rfl⟩ := hx
      exact ⟨b k, fun i => h k i⟩
    · obtain ⟨y, hy⟩ := (Set.finite_range b).exists_notMem
      exact ⟨y, fun i => ⟨fun q => (hx ⟨i, q⟩).elim, fun q => (hy ⟨i, q.symm⟩).elim⟩⟩
  obtain ⟨y, hy⟩ := key
  refine ⟨y, fun i j => ?_⟩
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · simpa using hy j
  · simpa [eq_comm] using hy i
  · simpa using h i j

theorem ord_equiv {L : Sig} {A B : Type} [Infinite A] [Infinite B] (hA : Nonempty A)
    (hB : Nonempty B) {n : ℕ} (p : F L n) :
    Ordinary p → ∀ (a : Fin n → A) (b : Fin n → B), (∀ i j, a i = a j ↔ b i = b j) →
      (eval (triv L A hA) (fun _ => true) p a ↔ eval (triv L B hB) (fun _ => true) p b) := by
  induction p with
  | eq i j => intro _ a b h; exact h i j
  | atom r t => intro _ a b h; exact Iff.rfl
  | pred i => intro _ a b h; simp [eval]
  | neg p ih => intro o a b h; exact not_congr (ih o a b h)
  | disj p q h1 h2 => intro o a b h; exact or_congr (h1 o.1 a b h) (h2 o.2 a b h)
  | conj I p ih => intro o a b h; exact forall_congr' fun i => ih i (o i) a b h
  | all p ih =>
    intro o a b h
    constructor
    · intro H y
      obtain ⟨x, hx⟩ := ext_step b a (fun i j => (h i j).symm) y
      exact (ih o _ _ fun i j => (hx i j).symm).1 (H x)
    · intro H x
      obtain ⟨y, hy⟩ := ext_step a b h x
      exact (ih o _ _ hy).2 (H y)
  | unc p ih => intro o; exact o.elim

theorem stronger (L : Sig) : StrictlyStronger L := by
  refine ⟨.unc (.eq 0 0), fun q hq H => ?_⟩
  have h1 := H (triv L ℕ ⟨0⟩) (fun _ => true)
  have h2 := H (triv L ℝ ⟨0⟩) (fun _ => true)
  have h3 := ord_equiv (L := L) (A := ℕ) (B := ℝ) ⟨0⟩ ⟨0⟩ q hq Fin.elim0 Fin.elim0
    (fun i => i.elim0)
  have h4 : holds (triv L ℝ ⟨0⟩) (fun _ => true) (.unc (.eq 0 0)) := by
    intro h
    have h' : (Set.univ : Set ℝ).Countable := h.mono fun x _ => rfl
    exact Cardinal.not_countable_real h'
  have h5 : ¬ holds (triv L ℕ ⟨0⟩) (fun _ => true) (.unc (.eq 0 0)) := by
    intro h
    exact h (Set.to_countable (α := ℕ) _)
  exact h5 (h1.2 (h3.2 (h2.1 h4)))

theorem compactness (L : Sig) : LocalCompactness L := by
  intro I _ T ⟨hT, b, hb, A, hA⟩ hD
  by_contra hS
  have key : ∀ i, ∃ u : Set (F L 0), u ⊆ T ∧ u.Finite ∧
      ∀ P : (A i).D → Bool, ¬ ∀ p ∈ u, holds (A i) P p := by
    intro i
    obtain ⟨u, hu⟩ := (isCompact_univ (X := (A i).D → Bool)).elim_finite_subfamily_closed
      (fun p : T => {P | holds (A i) P p.1}) (fun p => closed_eval (A i) (hT p.1 p.2) _) (by
        rw [Set.univ_inter, Set.eq_empty_iff_forall_notMem]
        intro P hP
        exact hS ⟨A i, P, fun p hp => Set.mem_iInter.1 hP ⟨p, hp⟩⟩)
    refine ⟨Subtype.val '' (u : Set T), ?_, u.finite_toSet.image _, fun P hP => ?_⟩
    · rintro _ ⟨p, _, rfl⟩
      exact p.2
    · have : P ∈ Set.univ ∩ ⋂ p ∈ u, {P | holds (A i) P p.1} :=
        ⟨trivial, Set.mem_iInter₂.2 fun p hp => hP _ ⟨p, hp, rfl⟩⟩
      rw [hu] at this
      exact this
  choose u hu hf hn using key
  obtain ⟨M, P, hP⟩ := hD (insert b (⋃ i, u i))
    (Set.insert_subset hb (Set.iUnion_subset hu))
    ((Set.countable_iUnion fun i => (hf i).countable).insert b)
    (fun _ => (Set.finite_iUnion hf).insert b)
  obtain ⟨i, e, he⟩ := hA M P (hP b (Set.mem_insert _ _))
  refine hn i (P ∘ e) fun p hp => ?_
  have h := hP p (Set.mem_insert_of_mem _ (Set.mem_iUnion.2 ⟨i, hp⟩))
  refine (eval_iso (A i) M e he P p Fin.elim0).2 ?_
  have h0 : e ∘ (Fin.elim0 : Fin 0 → (A i).D) = Fin.elim0 := funext fun i => i.elim0
  rw [h0]
  exact h

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_356867.main := by
  intro L
  exact ⟨OMA_Helpers.stronger L, OMA_Helpers.compactness L⟩
