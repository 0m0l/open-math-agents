import OMAStatements.S_mo_206926
import Mathlib

/-! The relation `R` is symmetric and transitive by induction on derivations (a position of
`a` is also a position of any `a' ≈ a`). The fold is defined by structural recursion on trees,
applying `h` whenever the recursive values respect the setoid on positions (and otherwise
returning an arbitrary recursive value); on related trees the values are related by induction,
so on `W f` the first branch is always taken, which gives the computation rule, and uniqueness
up to `r` follows by induction on the tree. -/

namespace OMA.P206926

open OMA.S_mo_206926

variable {A B : Type} [Setoid A] [Setoid B] {f : B → A}

theorem R_symm {t t' : T f} (h : R t t') : R t' t := by
  induction h with
  | node ha _ ih => exact R.node (Setoid.symm ha) (fun i j hij => ih j i (Setoid.symm hij))

theorem R_trans {t1 t2 : T f} (h12 : R t1 t2) : ∀ {t3 : T f}, R t2 t3 → R t1 t3 := by
  induction h12 with
  | @node a a' k k' ha _ ih =>
    intro t3 h23
    cases h23 with
    | @node _ a'' _ k'' ha' hk' =>
      refine R.node (Setoid.trans ha ha') (fun i l hil => ?_)
      let j : Pos f a' := ⟨i.val, Setoid.trans i.property ha⟩
      exact ih i j (Setoid.refl _) (hk' j l hil)

open Classical in
noncomputable def fold0 {X : Type} (r : X → X → Prop) (h : P f X r → X) : T f → X
  | .sup a k =>
    if hp : ∀ i j : Pos f a, i.val ≈ j.val → r (fold0 r h (k i)) (fold0 r h (k j)) then
      h ⟨a, ⟨fun i => fold0 r h (k i), hp⟩⟩
    else
      fold0 r h (k (Classical.choose (not_forall.mp hp)))

theorem fold0_sup {X : Type} (r : X → X → Prop) (h : P f X r → X) (a : A) (k : Pos f a → T f)
    (hp : ∀ i j : Pos f a, i.val ≈ j.val → r (fold0 r h (k i)) (fold0 r h (k j))) :
    fold0 r h (T.sup a k) = h ⟨a, ⟨fun i => fold0 r h (k i), hp⟩⟩ := by
  rw [fold0, dif_pos hp]

theorem fold0_resp {X : Type} {r : X → X → Prop} (hr : Equivalence r) {h : P f X r → X}
    (hh : ∀ u v : P f X r, PR u v → r (h u) (h v)) {t t' : T f} (hR : R t t') :
    r (fold0 r h t) (fold0 r h t') := by
  induction hR with
  | @node a a' k k' ha _ ih =>
    have p1 : ∀ i j : Pos f a, i.val ≈ j.val → r (fold0 r h (k i)) (fold0 r h (k j)) := by
      intro i j hij
      let j' : Pos f a' := ⟨j.val, Setoid.trans j.property ha⟩
      exact hr.trans (ih i j' hij) (hr.symm (ih j j' (Setoid.refl _)))
    have p2 : ∀ i j : Pos f a', i.val ≈ j.val → r (fold0 r h (k' i)) (fold0 r h (k' j)) := by
      intro i j hij
      let i' : Pos f a := ⟨i.val, Setoid.trans i.property (Setoid.symm ha)⟩
      exact hr.trans (hr.symm (ih i' i (Setoid.refl _))) (ih i' j hij)
    rw [fold0_sup r h a k p1, fold0_sup r h a' k' p2]
    exact hh _ _ ⟨ha, fun i j hij => ih i j hij⟩

end OMA.P206926

open OMA.S_mo_206926 OMA.P206926 in
theorem OMA.solution : type_of% @OMA.S_mo_206926.main := by
  intro A B _ _ f _
  refine ⟨⟨fun x => x.property, fun h => R_symm h, fun h1 h2 => R_trans h1 h2⟩, ?_⟩
  let s : P f (W f) WR → W f := fun u =>
    ⟨T.sup u.1 (fun i => (u.2.val i).val),
      R.node (Setoid.refl _) (fun i j hij => u.2.property i j hij)⟩
  refine ⟨s, fun u => rfl, fun u v huv => R.node huv.1 huv.2, ?_⟩
  intro X r hr h hh
  refine ⟨fun w => fold0 r h w.val, fun x y hxy => fold0_resp hr hh hxy, ?_, ?_⟩
  · intro u
    have p : ∀ i j : Pos f u.1, i.val ≈ j.val →
        r (fold0 r h ((u.2.val i).val)) (fold0 r h ((u.2.val j).val)) :=
      fun i j hij => fold0_resp hr hh (u.2.property i j hij)
    show r (fold0 r h (T.sup u.1 (fun i => (u.2.val i).val))) _
    rw [fold0_sup r h u.1 _ p]
    exact hr.refl _
  · intro g eg hg w
    obtain ⟨t, ht⟩ := w
    revert ht
    induction t with
    | sup a k ih =>
      intro ht
      have hk : ∀ i j : Pos f a, i.val ≈ j.val → R (k i) (k j) := by
        cases ht with
        | node _ hk => exact hk
      let kk : Pos f a → W f := fun i => ⟨k i, hk i i (Setoid.refl _)⟩
      let u : P f (W f) WR := ⟨a, ⟨kk, fun i j hij => hk i j hij⟩⟩
      have h1 : r (g ⟨T.sup a k, ht⟩)
          (h ⟨a, ⟨fun i => g (kk i), fun i j q => eg _ _ (hk i j q)⟩⟩) := hg u
      have p : ∀ i j : Pos f a, i.val ≈ j.val → r (fold0 r h (k i)) (fold0 r h (k j)) :=
        fun i j hij => fold0_resp hr hh (hk i j hij)
      have h2 : r (h ⟨a, ⟨fun i => g (kk i), fun i j q => eg _ _ (hk i j q)⟩⟩)
          (h ⟨a, ⟨fun i => fold0 r h (k i), p⟩⟩) := by
        apply hh
        refine ⟨Setoid.refl _, fun i j hij => ?_⟩
        exact hr.trans (ih i (hk i i (Setoid.refl _))) (p i j hij)
      show r (g ⟨T.sup a k, ht⟩) (fold0 r h (T.sup a k))
      rw [fold0_sup r h a k p]
      exact hr.trans h1 h2
