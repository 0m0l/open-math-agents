import OMAStatements.S_mo_188241

-- Problem: mo-188241
-- Credit: @apullin

namespace Mo188241

open OMA.S_mo_188241

-- IsRealized elaborates with Fin.instMul, which ignores the chosen group law.
private theorem not_realized {n : ℕ} (hn : 2 ≤ n) {c : GroupClass n} : ¬ IsRealized c := by
  rintro ⟨_, K, _, _, _, ⟨e⟩⟩
  have f : (K ≃ₐ[ℚ] K) ≃* Fin n := e
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a * a = a * b := by
    apply Fin.ext
    change 0 * 0 % n = 0 * 1 % n
    simp
  have hs : f.symm a = f.symm b :=
    mul_left_cancel (by simpa only [map_mul] using congrArg (fun z => f.symm z) hab)
  exact Nat.zero_ne_one (congrArg Fin.val (f.symm.injective hs))

private theorem subsingleton_class {n : ℕ} (hn : n ≤ 1) : Subsingleton (GroupClass n) := by
  letI : Subsingleton (Fin n) := ⟨fun a b => Fin.ext (by
    have := a.isLt
    have := b.isLt
    omega)⟩
  constructor
  intro a b
  refine Quot.inductionOn a ?_
  intro g
  refine Quot.inductionOn b ?_
  intro h
  exact congrArg (Quot.mk Isomorphic) (Group.ext (Subsingleton.elim _ _))

private theorem realized_card_le_one (x : ℕ) :
    Cardinal.mk {c : ClassesUpTo x // IsRealized c.2} ≤ 1 := by
  apply Cardinal.le_one_iff_subsingleton.mpr
  constructor
  rintro ⟨⟨i, a⟩, ha⟩ ⟨⟨j, b⟩, hb⟩
  have hi : i.val = 0 := by
    by_contra h
    exact not_realized (c := a) (Nat.succ_le_succ (Nat.pos_of_ne_zero h)) ha
  have hj : j.val = 0 := by
    by_contra h
    exact not_realized (c := b) (Nat.succ_le_succ (Nat.pos_of_ne_zero h)) hb
  have hij : i = j := Fin.ext (hi.trans hj.symm)
  subst j
  letI : Subsingleton (GroupClass (i.val + 1)) := subsingleton_class (by omega)
  exact Subtype.ext (congrArg (Sigma.mk i) (Subsingleton.elim a b))

private theorem le_classes_card (x : ℕ) : (x : Cardinal) ≤ Cardinal.mk (ClassesUpTo x) := by
  rw [← Cardinal.mk_fin x]
  apply Cardinal.mk_le_of_surjective (f := fun c : ClassesUpTo x => c.1)
  intro i
  letI : NeZero (i.val + 1) := ⟨Nat.succ_ne_zero _⟩
  let e : Fin (i.val + 1) ≃ Multiplicative (ZMod (i.val + 1)) := (ZMod.finEquiv _).toEquiv
  exact ⟨⟨i, Quot.mk Isomorphic e.group⟩, rfl⟩

end Mo188241

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_188241.main) := by
  intro h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  let x := max N 2
  have hx : 2 ≤ x := le_max_right _ _
  have hl := hN x (le_max_left _ _)
  refine (not_lt_of_ge ?_) hl
  calc
    _ ≤ 2 * (1 : Cardinal) := by
      gcongr
      exact Mo188241.realized_card_le_one x
    _ = 2 := mul_one _
    _ ≤ (x : Cardinal) := by exact_mod_cast hx
    _ ≤ _ := Mo188241.le_classes_card x
