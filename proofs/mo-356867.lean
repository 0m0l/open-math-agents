import OMAStatements.S_mo_356867
import Mathlib

-- ID: mo-356867
-- UTC: 2026-12-23T22:17:09Z
-- SHA: d88ff78ba8df0d3ebf532b1778c8691df19c4cb4
-- Model: GPT-6

open OMA.S_mo_356867.LocalLogic

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_356867.main := by
  classical
  intro L
  constructor
  · let M : Red L := ⟨ℕ, inferInstance, fun _ _ => False⟩
    let N : Red L := ⟨ℝ, inferInstance, fun _ _ => False⟩
    let P : M.D → Bool := fun _ => false
    let R : N.D → Bool := fun _ => false
    have extend : ∀ {X Y : Type} [Infinite Y] {n : ℕ} (a : Fin n → X) (b : Fin n → Y),
        (∀ i j, a i = a j ↔ b i = b j) → ∀ x : X, ∃ y : Y,
        ∀ i j : Fin (n+1), (Fin.cons x a : Fin (n+1) → X) i = (Fin.cons x a : Fin (n+1) → X) j ↔
          (Fin.cons y b : Fin (n+1) → Y) i = (Fin.cons y b : Fin (n+1) → Y) j := by
      intro X Y _ n a b h x
      have ex : ∃ y : Y, ∀ i, x = a i ↔ y = b i := by
        by_cases hx : x ∈ Set.range a
        · obtain ⟨i, rfl⟩ := hx
          exact ⟨b i, h i⟩
        obtain ⟨y, hy⟩ := (Set.finite_range b).exists_notMem
        exact ⟨y, fun i => iff_of_false (fun e => hx ⟨i,e.symm⟩) (fun e => hy ⟨i,e.symm⟩)⟩
      obtain ⟨y,hy⟩ := ex
      refine ⟨y, ?_⟩
      intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
      · apply hy
      · exact (eq_comm.trans (hy _)).trans eq_comm
      · apply h
    have cmp : ∀ {n} (p : F L n), Ordinary p → ∀ (a : Fin n → ℕ) (b : Fin n → ℝ),
        (∀ i j, a i = a j ↔ b i = b j) → (eval M P p a ↔ eval N R p b) := by
      intro n p
      induction p with
      | eq i j => intro _ a b h; simpa only [eval] using h i j
      | atom r t => intro _ a b h; simp only [eval]; rfl
      | pred i => intro _ a b h; simp only [eval]; rfl
      | neg p ih => intro hp a b h; rw [Ordinary] at hp; simp only [eval]; exact not_congr (ih hp a b h)
      | disj p q ih jh =>
        intro hp a b h
        rw [Ordinary] at hp
        simp only [eval]
        exact or_congr (ih hp.1 a b h) (jh hp.2 a b h)
      | conj I p ih =>
        intro hp a b h
        rw [Ordinary] at hp
        simp only [eval]
        exact forall_congr' fun i => ih i (hp i) a b h
      | all p ih =>
        intro hp a b h
        rw [Ordinary] at hp
        simp only [eval]
        constructor
        · intro ha y
          obtain ⟨x,hx⟩ := extend b a (fun i j => (h i j).symm) y
          exact (ih hp _ _ (fun i j => (hx i j).symm)).mp (ha x)
        · intro hb x
          obtain ⟨y,hy⟩ := extend a b h x
          exact (ih hp _ _ hy).mpr (hb y)
      | unc p ih => simp [Ordinary]
    refine ⟨.unc (.eq 0 0), ?_⟩
    intro q hq he
    have e := (he M P).trans ((cmp q hq Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)).trans (he N R).symm)
    simp [holds, eval, M, N, Set.not_countable_univ, Set.countable_univ] at e
  · intro I inst T hsmall hsat
    obtain ⟨hc,b,hb,A,hA⟩ := hsmall
    have transfer : ∀ (M N : Red L) (e : M.D ≃ N.D),
        (∀ r t, M.rel r t ↔ N.rel r (e ∘ t)) → ∀ P : N.D → Bool,
        ∀ {n} (p : F L n) (a : Fin n → M.D),
        eval M (P ∘ e) p a ↔ eval N P p (e ∘ a) := by
      intro M N e hr P
      have cons : ∀ {n} (a : Fin n → M.D) (x : M.D),
          e ∘ (Fin.cons x a : Fin (n+1) → M.D) = Fin.cons (e x) (e ∘ a) := by
        intro n a x
        funext i
        cases i using Fin.cases <;> simp
      intro n p
      induction p with
      | eq i j => simp [eval]
      | atom r t => intro a; rw [eval, eval]; exact hr r (a ∘ t)
      | pred i => intro a; rw [eval, eval]; rfl
      | neg p ih => intro a; rw [eval, eval]; exact not_congr (ih a)
      | disj p q ih jh => intro a; rw [eval, eval]; exact or_congr (ih a) (jh a)
      | conj J p ih => intro a; rw [eval, eval]; exact forall_congr' fun i => ih i a
      | all p ih =>
        intro a
        rw [eval, eval]
        conv_rhs => rw [e.surjective.forall]
        exact forall_congr' fun x => by rw [ih, cons]
      | unc p ih =>
        intro a
        rw [eval, eval]
        apply not_congr
        constructor
        · intro h
          apply (h.image e).mono
          intro y hy
          obtain ⟨x,rfl⟩ := e.surjective y
          refine ⟨x, ?_, rfl⟩
          simp only [Set.mem_ofPred_eq, ih, cons]
          exact hy
        · intro h
          apply (h.preimage e.injective).mono
          intro x hx
          simp only [Set.mem_ofPred_eq, ih, cons] at hx
          exact hx
    have closed : ∀ (M : Red L) {n} (p : F L n), Constraint p →
        ∀ a, IsClosed {P : M.D → Bool | eval M P p a} := by
      intro M n p hp
      induction hp with
      | @guard n p h =>
        intro a
        by_cases ht : eval M (fun _ => false) p a
        · convert (isClosed_univ : IsClosed (Set.univ : Set (M.D → Bool))) using 1
          exact Set.eq_univ_of_forall fun P => (h M a _ P).mp ht
        · convert (isClosed_empty : IsClosed (∅ : Set (M.D → Bool))) using 1
          exact Set.eq_empty_of_forall_notMem fun P hP => ht ((h M a P _).mp hP)
      | pos i =>
        intro a
        simp only [eval]
        exact isClosed_eq (continuous_apply (a i)) continuous_const
      | neg i =>
        intro a
        simp only [eval, Bool.not_eq_true]
        exact isClosed_eq (continuous_apply (a i)) continuous_const
      | disj _ _ ih jh =>
        intro a
        simp only [eval]
        exact (ih a).union (jh a)
      | conj h ih =>
        intro a
        simp only [eval, Set.ofPred_forall]
        exact isClosed_iInter fun i => ih i a
      | all h ih =>
        intro a
        simp only [eval, Set.ofPred_forall]
        exact isClosed_iInter fun x => ih (Fin.cons x a)
    by_contra hn
    have bad : ∀ i : I, ∃ D : Set (F L 0), D ⊆ T ∧ D.Finite ∧
        ∀ P : (A i).D → Bool, ∃ p ∈ D, ¬ holds (A i) P p := by
      intro i
      let U := fun p : T => {P : (A i).D → Bool | holds (A i) P p.val}ᶜ
      have ho : ∀ p, IsOpen (U p) := fun p => (closed (A i) _ (hc _ p.property) Fin.elim0).isOpen_compl
      have cover : Set.univ ⊆ ⋃ p, U p := by
        intro P _
        by_contra h
        apply hn
        refine ⟨A i, P, fun p hp => ?_⟩
        by_contra h'
        exact h (Set.mem_iUnion.mpr ⟨⟨p,hp⟩,h'⟩)
      obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho cover
      refine ⟨Subtype.val '' (s : Set T), ?_, s.finite_toSet.image _, ?_⟩
      · rintro _ ⟨p,_,rfl⟩
        exact p.property
      · intro P
        obtain ⟨p,hp⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ P))
        obtain ⟨hps,hP⟩ := Set.mem_iUnion.mp hp
        exact ⟨p.val,⟨p,hps,rfl⟩,hP⟩
    choose D sub fin fail using bad
    obtain ⟨M,P,hP⟩ := hsat (insert b (⋃ i, D i))
      (Set.insert_subset hb (Set.iUnion_subset sub))
      ((Set.countable_iUnion fun i => (fin i).countable).insert b)
      (fun _ => (Set.finite_iUnion fin).insert b)
    obtain ⟨i,e,hr⟩ := hA M P (hP b (Set.mem_insert _ _))
    obtain ⟨p,hp,hno⟩ := fail i (P ∘ e)
    apply hno
    unfold holds
    rw [transfer _ _ e hr P p, show e ∘ (Fin.elim0 : Fin 0 → (A i).D) = Fin.elim0 from funext fun j => Fin.elim0 j]
    exact hP p (Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i,hp⟩))
