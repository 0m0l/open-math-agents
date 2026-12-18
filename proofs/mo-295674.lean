import OMAStatements.S_mo_295674

/-!
# Proof for MathOverflow #295674: (Co)Monad Extension of Lawvere Theories and the Tails Bimonad

We prove all four parts of `OMA.S_mo_295674.main` using only standard axioms
`[propext, Classical.choice, Quot.sound]`:
1. Nullary obstruction for `SetComonad` and impossibility of extending `List` to a comonad.
2. Explicit bijection `CoendCounit L ≃ LawvereCounit L` (and `IsEmpty (L.op 0)`).
3. Canonical construction of `SetComonad (coendFunctor L)` from any `LawvereComonadTheory L`.
4. Full `LawvereComonadTheory` on `semigroupFamily`, natural equivalence
   `CoendObj semigroupFamily X ≃ NEList X`, full `SetMonad` and `SetComonad` on `neListFunctor`,
   and all bimonad compatibility laws.
-/

namespace OMA.S_mo_295674_Proof

open OMA.S_mo_295674

/-! ### Part 1: Nullary Obstruction on `Set` -/

theorem part1_obstruction :
    (∀ (F : SetFunctor), Nonempty (SetComonad F) → IsEmpty (F.obj PEmpty)) ∧
    IsEmpty (SetComonad listSetFunctor) := by
  refine ⟨fun F ⟨C⟩ => ⟨fun x => (C.eps x).elim⟩, ⟨fun C => (C.eps ([] : List PEmpty)).elim⟩⟩

/-! ### Part 2: Exact Characterization of Counits `CoendCounit L ≃ LawvereCounit L` -/

def coendCounitEquiv (L : FinArityFamily) : CoendCounit L ≃ LawvereCounit L where
  toFun E :=
    { sel := fun {n} α => E.app (Quot.mk (CoendRel L (Fin n)) ⟨n, α, id⟩)
      sel_nat := fun {m n} σ α => by
        have hrel : Quot.mk (CoendRel L (Fin n)) ⟨n, L.ren σ α, id⟩ =
            Quot.mk (CoendRel L (Fin n)) ⟨m, α, σ⟩ :=
          Quot.sound (CoendRel.step σ α id)
        have hnat := E.nat σ (Quot.mk (CoendRel L (Fin m)) ⟨m, α, id⟩)
        change E.app (Quot.mk (CoendRel L (Fin n)) ⟨n, L.ren σ α, id⟩) =
          σ (E.app (Quot.mk (CoendRel L (Fin m)) ⟨m, α, id⟩))
        rw [hrel]
        exact hnat }
  invFun e :=
    { app := fun {X} =>
        Quot.lift (fun r => r.args (e.sel r.oper))
          (fun _ _ h => by
            cases h with
            | step σ α v => exact congrArg v (e.sel_nat σ α))
      nat := fun _ x => by
        induction x using Quot.ind with
        | _ r => rfl }
  left_inv E := by
    cases E with
    | mk app nat =>
      dsimp only
      congr 1
      funext X x
      induction x using Quot.ind with
      | _ r =>
        exact (nat r.args (Quot.mk (CoendRel L (Fin r.arity)) ⟨r.arity, r.oper, id⟩)).symm
  right_inv e := by
    cases e
    rfl

theorem part2_counits (L : FinArityFamily) :
    Nonempty (CoendCounit L ≃ LawvereCounit L) ∧
    (Nonempty (CoendCounit L) → IsEmpty (L.op 0)) :=
  ⟨⟨coendCounitEquiv L⟩, fun ⟨E⟩ => ⟨fun α => Fin.elim0 ((coendCounitEquiv L E).sel α)⟩⟩

/-! ### Part 3: Lawvere Comonad Theory → `SetComonad (coendFunctor L)` -/

def comonadOfLawvereTheory (L : FinArityFamily) (T : LawvereComonadTheory L) :
    SetComonad (coendFunctor L) where
  eps := ((coendCounitEquiv L).symm T.toLawvereCounit).app
  delta {X} :=
    Quot.lift
      (fun r =>
        Quot.mk (CoendRel L (CoendObj L X))
          ⟨T.coArity r.oper, T.coOuter r.oper,
            fun i => Quot.mk (CoendRel L X) ⟨r.arity, T.coInner r.oper i, r.args⟩⟩)
      (fun _ _ h => by
        cases h with
        | step σ α v =>
          exact congrArg (coendMap L (coendMap L v)) (T.coSubst_nat σ α))
  eps_nat := ((coendCounitEquiv L).symm T.toLawvereCounit).nat
  delta_nat f x := by
    induction x using Quot.ind with
    | _ r => rfl
  left_counit x := by
    induction x using Quot.ind with
    | _ r =>
      dsimp only [coendFunctor, coendMap, coendCounitEquiv, Equiv.symm]
      exact congrArg (coendMap L r.args) (T.left_counit_law r.oper)
  right_counit x := by
    induction x using Quot.ind with
    | _ r =>
      dsimp only [coendFunctor, coendMap, coendCounitEquiv, Equiv.symm]
      exact congrArg (coendMap L r.args) (T.right_counit_law r.oper)
  coassoc x := by
    induction x using Quot.ind with
    | _ r =>
      dsimp only [coendFunctor, coendMap, coendCounitEquiv, Equiv.symm]
      exact congrArg (coendMap L (coendMap L (coendMap L r.args))) (T.coassoc_law r.oper)

/-! ### Part 4: Exact Theory of the NonEmptyList / Tails Bimonad -/

section Part4Tails

private lemma neList_map_id {α : Type 0} (xs : NEList α) : NEList.map id xs = xs := by
  cases xs; simp [NEList.map]

private lemma neList_map_comp {α β γ : Type 0} (f : α → β) (g : β → γ) (xs : NEList α) :
    NEList.map (g ∘ f) xs = NEList.map g (NEList.map f xs) := by
  cases xs; simp [NEList.map, List.map_map]

private lemma neList_tails_head {α : Type 0} (xs : NEList α) :
    (NEList.tails xs).head = xs := by
  cases xs with
  | mk h t =>
    cases t <;> simp [NEList.tails]

private lemma neList_tails_length {α : Type 0} (xs : NEList α) :
    (NEList.tails xs).tail.length = xs.tail.length := by
  cases xs with
  | mk h t =>
    induction t generalizing h with
    | nil => simp [NEList.tails]
    | cons a t ih =>
      simp only [NEList.tails, List.length_cons]
      exact congrArg Nat.succ (ih a)

private lemma neList_tails_nat {α β : Type 0} (f : α → β) (xs : NEList α) :
    NEList.tails (NEList.map f xs) = NEList.map (NEList.map f) (NEList.tails xs) := by
  cases xs with
  | mk h t =>
    induction t generalizing h with
    | nil => simp [NEList.tails, NEList.map]
    | cons a t ih =>
      have hih := ih a
      simp only [NEList.map, List.map_cons, NEList.tails] at hih ⊢
      congr 1
      · exact congrArg (fun u => u.head :: u.tail) hih

private lemma neList_map_head_tails {α : Type 0} (xs : NEList α) :
    NEList.map NEList.head (NEList.tails xs) = xs := by
  cases xs with
  | mk h t =>
    induction t generalizing h with
    | nil => simp [NEList.tails, NEList.map]
    | cons a t ih =>
      have hih := ih a
      simp only [NEList.tails, NEList.map, List.map_cons] at hih ⊢
      congr 1
      exact congrArg (fun u => u.head :: u.tail) hih

private lemma neList_tails_tails {α : Type 0} (xs : NEList α) :
    NEList.tails (NEList.tails xs) = NEList.map NEList.tails (NEList.tails xs) := by
  cases xs with
  | mk h t =>
    induction t generalizing h with
    | nil => simp [NEList.tails, NEList.map]
    | cons a t ih =>
      have hih := ih a
      simp only [NEList.tails, NEList.map, List.map_cons] at hih ⊢
      congr 1
      exact congrArg (fun u => u.head :: u.tail) hih

private lemma neList_tails_append {α : Type 0} (xs ys : NEList α) :
    NEList.tails (NEList.append xs ys) =
      NEList.append (NEList.map (fun u => NEList.append u ys) (NEList.tails xs))
        (NEList.tails ys) := by
  cases xs with
  | mk h t =>
    induction t generalizing h with
    | nil =>
      simp only [NEList.append, List.nil_append, NEList.tails, NEList.map, List.map_nil]
    | cons a t ih =>
      have hih := ih a
      simp only [NEList.append, List.cons_append, NEList.tails, NEList.map, List.map_cons] at hih ⊢
      congr 1
      exact congrArg (fun u => u.head :: u.tail) hih

/-- Canonical nonempty list `[0, 1, ..., n]` in `NEList (Fin (n + 1))`. -/
private def neRange (n : Nat) : NEList (Fin (n + 1)) :=
  ⟨⟨0, Nat.zero_lt_succ n⟩, (List.finRange (n + 1)).tail⟩

private lemma list_finRange_cons (n : Nat) :
    List.finRange (n + 1) = ⟨0, Nat.zero_lt_succ n⟩ :: (List.finRange (n + 1)).tail := by
  rw [List.finRange_succ]
  rfl

private lemma neList_map_get_neRange {α : Type 0} (xs : NEList α) :
    NEList.map (fun i : Fin (xs.tail.length + 1) =>
        (xs.head :: xs.tail).get (i.cast (by simp))) (neRange xs.tail.length) = xs := by
  cases xs with
  | mk h t =>
    have hfin := list_finRange_cons t.length
    have hmap : List.map (fun i : Fin (t.length + 1) => (h :: t).get (i.cast (by simp)))
        (List.finRange (t.length + 1)) = h :: t := by
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂
        simp
    rw [hfin, List.map_cons] at hmap
    exact congrArg (NEList.mk h) (List.cons.inj hmap).2

/-- Explicit equivalence `CoendObj semigroupFamily X ≃ NEList X`. -/
def coendSemigroupEquiv (X : Type 0) : CoendObj semigroupFamily X ≃ NEList X where
  toFun :=
    Quot.lift (fun r => NEList.map r.args r.oper)
      (fun _ _ h => by
        cases h with
        | step σ α v => exact (neList_map_comp σ v α).symm)
  invFun xs :=
    Quot.mk (CoendRel semigroupFamily X)
      ⟨xs.tail.length + 1, neRange xs.tail.length,
        fun i => (xs.head :: xs.tail).get (i.cast (by simp))⟩
  left_inv x := by
    induction x using Quot.ind with
    | _ r =>
      rcases r with ⟨n, w, args⟩
      let σ : Fin (w.tail.length + 1) → Fin n :=
        fun i => (w.head :: w.tail).get (i.cast (by simp))
      have hw : semigroupFamily.ren σ (neRange w.tail.length) = w :=
        neList_map_get_neRange w
      have hstep : Quot.mk (CoendRel semigroupFamily X) ⟨n, semigroupFamily.ren σ (neRange w.tail.length), args⟩ =
          Quot.mk (CoendRel semigroupFamily X) ⟨w.tail.length + 1, neRange w.tail.length, args ∘ σ⟩ :=
        Quot.sound (@CoendRel.step semigroupFamily X _ _ σ (neRange w.tail.length) args)
      rw [hw] at hstep
      have hlen : (NEList.map args w).tail.length = w.tail.length := by
        cases w; simp [NEList.map]
      have hmk : ∀ (k₁ k₂ : Nat) (hk : k₁ = k₂)
          (f₁ : Fin (k₁ + 1) → X) (f₂ : Fin (k₂ + 1) → X),
          (∀ i, f₁ i = f₂ (i.cast (congrArg Nat.succ hk))) →
          Quot.mk (CoendRel semigroupFamily X) ⟨k₁ + 1, neRange k₁, f₁⟩ =
          Quot.mk (CoendRel semigroupFamily X) ⟨k₂ + 1, neRange k₂, f₂⟩ := by
        intro k₁ k₂ hk f₁ f₂ hf
        subst hk
        exact congrArg (fun f => Quot.mk (CoendRel semigroupFamily X) ⟨k₁ + 1, neRange k₁, f⟩)
          (funext hf)
      have hinv : Quot.mk (CoendRel semigroupFamily X)
          ⟨(NEList.map args w).tail.length + 1, neRange (NEList.map args w).tail.length,
            fun i => ((NEList.map args w).head :: (NEList.map args w).tail).get (i.cast (by simp))⟩ =
          Quot.mk (CoendRel semigroupFamily X) ⟨w.tail.length + 1, neRange w.tail.length, args ∘ σ⟩ := by
        apply hmk _ _ hlen
        intro i
        cases w with
        | mk h t =>
          cases i with
          | mk k hk =>
            cases k with
            | zero => rfl
            | succ k' =>
              dsimp only [σ, NEList.map, Function.comp, Fin.cast]
              simp only [List.get_eq_getElem, List.getElem_cons_succ, List.getElem_map]
      exact hinv.trans hstep.symm
  right_inv xs := neList_map_get_neRange xs

private lemma coendSemigroupEquiv_nat {X Y : Type 0} (f : X → Y)
    (x : CoendObj semigroupFamily X) :
    coendSemigroupEquiv Y (coendMap semigroupFamily f x) =
      NEList.map f (coendSemigroupEquiv X x) := by
  induction x using Quot.ind with
  | _ r => exact neList_map_comp r.args f r.oper

private lemma neList_map_get_comp {α β : Type 0} (f : α → β) (xs : NEList α)
    {k : Nat} (hk : xs.tail.length = k) :
    NEList.map (fun i : Fin (k + 1) => f ((xs.head :: xs.tail).get (i.cast (by simp [hk]))))
      (neRange k) = NEList.map f xs := by
  subst hk
  change NEList.map (f ∘ fun i : Fin (xs.tail.length + 1) => (xs.head :: xs.tail).get (i.cast (by simp))) (neRange xs.tail.length) = NEList.map f xs
  rw [neList_map_comp, neList_map_get_neRange]

private lemma neList_map_inj {α β : Type 0} {f : α → β} (hf : Function.Injective f)
    {xs ys : NEList α} (h : NEList.map f xs = NEList.map f ys) : xs = ys := by
  cases xs with
  | mk xh xt =>
    cases ys with
    | mk yh yt =>
      have h₁ : f xh = f yh := congrArg NEList.head h
      have h₂ : xt.map f = yt.map f := congrArg NEList.tail h
      rw [hf h₁, (List.map_inj_right (f := f) (fun _ _ h => hf h)).mp h₂]

/-- The Semigroup Lawvere Comonad Theory (`sel = head`, `coSubst = tails`). -/
def semigroupComonadTheory : LawvereComonadTheory semigroupFamily where
  sel w := w.head
  sel_nat _ _ := rfl
  coArity w := w.tail.length + 1
  coOuter w := neRange w.tail.length
  coInner w i :=
    let ts := NEList.tails w
    (ts.head :: ts.tail).get (i.cast (by rw [List.length_cons]; exact congrArg Nat.succ (neList_tails_length _).symm))
  coSubst_nat {m n} σ w := by
    apply (coendSemigroupEquiv (CoendObj semigroupFamily (Fin n))).injective
    let w' : NEList (Fin m) := w
    have hL := neList_map_get_comp
      (fun u : NEList (Fin n) => Quot.mk (CoendRel semigroupFamily (Fin n)) ⟨n, u, id⟩)
      (NEList.tails (NEList.map σ w')) (neList_tails_length (NEList.map σ w'))
    have hR := neList_map_get_comp
      (fun u : NEList (Fin m) => Quot.mk (CoendRel semigroupFamily (Fin n)) ⟨m, u, σ⟩)
      (NEList.tails w') (neList_tails_length w')
    have hStep : (fun u : NEList (Fin m) =>
        Quot.mk (CoendRel semigroupFamily (Fin n)) ⟨n, NEList.map σ u, id⟩) =
        (fun u : NEList (Fin m) => Quot.mk (CoendRel semigroupFamily (Fin n)) ⟨m, u, σ⟩) := by
      funext u
      exact Quot.sound (@CoendRel.step semigroupFamily (Fin n) m n σ u id)
    have hMid :
        NEList.map (fun u : NEList (Fin n) => Quot.mk (CoendRel semigroupFamily (Fin n)) ⟨n, u, id⟩)
          (NEList.tails (NEList.map σ w')) =
        NEList.map (fun u : NEList (Fin m) => Quot.mk (CoendRel semigroupFamily (Fin n)) ⟨m, u, σ⟩)
          (NEList.tails w') := by
      rw [neList_tails_nat, ← neList_map_comp]
      exact congrArg (fun f => NEList.map f (NEList.tails w')) hStep
    exact (hL.trans hMid).trans hR.symm
  left_counit_law {n} w := by
    apply (coendSemigroupEquiv (Fin n)).injective
    let w' : NEList (Fin n) := w
    change NEList.map id (NEList.tails w').head = NEList.map id w'
    exact congrArg (NEList.map id) (neList_tails_head w')
  right_counit_law {n} w := by
    apply (coendSemigroupEquiv (Fin n)).injective
    let w' : NEList (Fin n) := w
    have h := neList_map_get_comp NEList.head (NEList.tails w') (neList_tails_length w')
    exact (h.trans (neList_map_head_tails w')).trans (neList_map_id w').symm
  coassoc_law {n} w := by
    apply (coendSemigroupEquiv (CoendObj semigroupFamily (CoendObj semigroupFamily (Fin n)))).injective
    apply neList_map_inj (coendSemigroupEquiv (CoendObj semigroupFamily (Fin n))).injective
    let w' : NEList (Fin n) := w
    let emb : NEList (Fin n) → CoendObj semigroupFamily (Fin n) :=
      fun u => Quot.mk (CoendRel semigroupFamily (Fin n)) ⟨n, u, id⟩
    have hL1 : NEList.map (coendSemigroupEquiv (CoendObj semigroupFamily (Fin n)))
        (coendSemigroupEquiv (CoendObj semigroupFamily (CoendObj semigroupFamily (Fin n)))
          (Quot.mk (CoendRel semigroupFamily (CoendObj semigroupFamily (CoendObj semigroupFamily (Fin n))))
            ⟨(neRange w'.tail.length).tail.length + 1, neRange (neRange w'.tail.length).tail.length,
              fun i => Quot.mk (CoendRel semigroupFamily (CoendObj semigroupFamily (Fin n)))
                ⟨w'.tail.length + 1,
                  ((NEList.tails (neRange w'.tail.length)).head ::
                    (NEList.tails (neRange w'.tail.length)).tail).get
                    (i.cast (by rw [List.length_cons]; exact congrArg Nat.succ (neList_tails_length _).symm)),
                  fun j => emb (((NEList.tails w').head :: (NEList.tails w').tail).get
                    (j.cast (by rw [List.length_cons]; exact congrArg Nat.succ (neList_tails_length _).symm)))⟩⟩)) =
        NEList.map (NEList.map emb) (NEList.tails (NEList.tails w')) := by
      have hOuter := neList_map_get_comp
        (fun u : NEList (Fin (w'.tail.length + 1)) =>
          NEList.map (fun j => emb (((NEList.tails w').head :: (NEList.tails w').tail).get
            (j.cast (by rw [List.length_cons]; exact congrArg Nat.succ (neList_tails_length _).symm)))) u)
        (NEList.tails (neRange w'.tail.length))
        (neList_tails_length (neRange w'.tail.length))
      rw [show coendSemigroupEquiv (CoendObj semigroupFamily (CoendObj semigroupFamily (Fin n)))
          (Quot.mk (CoendRel semigroupFamily (CoendObj semigroupFamily (CoendObj semigroupFamily (Fin n)))) _) =
          NEList.map _ (neRange (neRange w'.tail.length).tail.length) from rfl]
      rw [← neList_map_comp]
      change NEList.map (fun i =>
        NEList.map (fun j => emb (((NEList.tails w').head :: (NEList.tails w').tail).get
            (j.cast (by rw [List.length_cons]; exact congrArg Nat.succ (neList_tails_length _).symm))))
          (((NEList.tails (neRange w'.tail.length)).head ::
            (NEList.tails (neRange w'.tail.length)).tail).get
            (i.cast (by rw [List.length_cons]; exact congrArg Nat.succ (neList_tails_length _).symm))))
        (neRange (neRange w'.tail.length).tail.length) =
        NEList.map (NEList.map emb) (NEList.tails (NEList.tails w'))
      rw [hOuter, ← neList_tails_nat, neList_map_get_comp emb (NEList.tails w') (neList_tails_length w'),
          neList_tails_nat]
    have hR1 : NEList.map (coendSemigroupEquiv (CoendObj semigroupFamily (Fin n)))
        (coendSemigroupEquiv (CoendObj semigroupFamily (CoendObj semigroupFamily (Fin n)))
          (Quot.mk (CoendRel semigroupFamily (CoendObj semigroupFamily (CoendObj semigroupFamily (Fin n))))
            ⟨w'.tail.length + 1, neRange w'.tail.length,
              fun i =>
                let ui := ((NEList.tails w').head :: (NEList.tails w').tail).get
                  (i.cast (by rw [List.length_cons]; exact congrArg Nat.succ (neList_tails_length _).symm))
                Quot.mk (CoendRel semigroupFamily (CoendObj semigroupFamily (Fin n)))
                  ⟨ui.tail.length + 1, neRange ui.tail.length,
                    fun j => emb (((NEList.tails ui).head :: (NEList.tails ui).tail).get
                      (j.cast (by rw [List.length_cons]; exact congrArg Nat.succ (neList_tails_length _).symm)))⟩⟩)) =
        NEList.map (NEList.map emb) (NEList.map NEList.tails (NEList.tails w')) := by
      have hEach : ∀ (u : NEList (Fin n)),
          NEList.map (fun j => emb (((NEList.tails u).head :: (NEList.tails u).tail).get
            (j.cast (by rw [List.length_cons]; exact congrArg Nat.succ (neList_tails_length _).symm)))) (neRange u.tail.length) =
          NEList.map emb (NEList.tails u) := fun u =>
        neList_map_get_comp emb (NEList.tails u) (neList_tails_length u)
      have hOuter := neList_map_get_comp
        (fun u : NEList (Fin n) =>
          NEList.map (fun j => emb (((NEList.tails u).head :: (NEList.tails u).tail).get
            (j.cast (by rw [List.length_cons]; exact congrArg Nat.succ (neList_tails_length _).symm)))) (neRange u.tail.length))
        (NEList.tails w') (neList_tails_length w')
      rw [show coendSemigroupEquiv (CoendObj semigroupFamily (CoendObj semigroupFamily (Fin n)))
          (Quot.mk (CoendRel semigroupFamily (CoendObj semigroupFamily (CoendObj semigroupFamily (Fin n)))) _) =
          NEList.map _ (neRange w'.tail.length) from rfl]
      rw [← neList_map_comp]
      change NEList.map (fun i =>
        let ui := ((NEList.tails w').head :: (NEList.tails w').tail).get
          (i.cast (by rw [List.length_cons]; exact congrArg Nat.succ (neList_tails_length _).symm))
        NEList.map (fun j => emb (((NEList.tails ui).head :: (NEList.tails ui).tail).get
            (j.cast (by rw [List.length_cons]; exact congrArg Nat.succ (neList_tails_length _).symm)))) (neRange ui.tail.length))
        (neRange w'.tail.length) =
        NEList.map (NEList.map emb) (NEList.map NEList.tails (NEList.tails w'))
      rw [hOuter, ← neList_map_comp]
      exact congrArg (fun f => NEList.map f (NEList.tails w')) (funext hEach)
    rw [hL1, hR1]
    exact congrArg (NEList.map (NEList.map emb)) (neList_tails_tails w')

/-- Full `SetMonad` on `neListFunctor` (`singleton`, `join`). -/
def neListMonad : SetMonad neListFunctor where
  eta := NEList.singleton
  mu := NEList.join
  eta_nat _ _ := rfl
  mu_nat f xss := by
    cases xss with
    | mk h t =>
      cases h with
      | mk hh ht =>
        simp only [neListFunctor, NEList.map, NEList.join, List.map_append]
        congr 1
        congr 1
        induction t with
        | nil => rfl
        | cons a l ih =>
          cases a with
          | mk ah atail =>
            change List.map f ((ah :: atail) ++ List.flatMap (fun xs : NEList _ => xs.head :: xs.tail) l) =
              (f ah :: List.map f atail) ++ List.flatMap (fun xs : NEList _ => xs.head :: xs.tail) (List.map (NEList.map f) l)
            rw [List.map_append, ih]
            rfl
  left_unit xs := by
    cases xs with
    | mk h t =>
      exact congrArg (NEList.mk h) (List.append_nil t)
  right_unit xs := by
    cases xs with
    | mk h t =>
      simp only [neListFunctor, NEList.map, NEList.singleton, NEList.join, List.nil_append]
      congr 1
      induction t with
      | nil => rfl
      | cons a l ih =>
        simp only [List.map_cons, List.flatMap_cons, NEList.singleton, List.cons_append,
                   List.nil_append, ih]
  assoc {X} xsss := by
    cases xsss with
    | mk h t =>
      cases h with
      | mk h1 t1 =>
        cases h1 with
        | mk h2 t2 =>
          let t1' : List (NEList X) := t1
          let t' : List (NEList (NEList X)) := t
          change NEList.mk h2
              (t2 ++ List.flatMap (fun xs : NEList X => xs.head :: xs.tail)
                (t1' ++ List.flatMap (fun xs : NEList (NEList X) => xs.head :: xs.tail) t')) =
            NEList.mk h2
              ((t2 ++ List.flatMap (fun xs : NEList X => xs.head :: xs.tail) t1') ++
                List.flatMap (fun xs : NEList X => xs.head :: xs.tail) (List.map NEList.join t'))
          rw [List.flatMap_append, List.append_assoc]
          congr 1
          congr 1
          congr 1
          induction t' with
          | nil => rfl
          | cons a l ih =>
            cases a with
            | mk ah atail =>
              cases ah with
              | mk ah1 ah2 =>
                simp only [List.map_cons, List.flatMap_cons, NEList.join, List.cons_append,
                           List.append_assoc]
                rw [List.flatMap_append, ih]

/-- Full `SetComonad` on `neListFunctor` (`head`, `tails`). -/
def neListComonad : SetComonad neListFunctor where
  eps := NEList.head
  delta := NEList.tails
  eps_nat _ _ := rfl
  delta_nat := neList_tails_nat
  left_counit := neList_tails_head
  right_counit := neList_map_head_tails
  coassoc := neList_tails_tails

end Part4Tails

end OMA.S_mo_295674_Proof

theorem OMA.solution : type_of% @OMA.S_mo_295674.main :=
  ⟨OMA.S_mo_295674_Proof.part1_obstruction,
   OMA.S_mo_295674_Proof.part2_counits,
   fun L T => ⟨OMA.S_mo_295674_Proof.comonadOfLawvereTheory L T⟩,
   ⟨⟨OMA.S_mo_295674_Proof.semigroupComonadTheory⟩,
    fun X => ⟨OMA.S_mo_295674_Proof.coendSemigroupEquiv X⟩,
    ⟨OMA.S_mo_295674_Proof.neListMonad⟩,
    ⟨OMA.S_mo_295674_Proof.neListComonad⟩,
    fun _ => rfl,
    fun _ => by simp [OMA.S_mo_295674.NEList.singleton, OMA.S_mo_295674.NEList.tails],
    fun _ => rfl,
    OMA.S_mo_295674_Proof.neList_tails_append⟩⟩
