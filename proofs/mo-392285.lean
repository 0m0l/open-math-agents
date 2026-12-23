import OMAStatements.S_mo_392285
import Mathlib

-- Problem: mo-392285
-- Upstream: https://mathoverflow.net/questions/392285
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_392285
open OMA.S_mo_392285

variable {A B C : AbGrp}

lemma cancel (G : AbGrp) (x y : G.Carrier) :
    G.add x (G.neg y) = G.zero ↔ x = y := by
  constructor
  · intro h
    have e := congrArg (fun z => G.add z y) h
    simpa only [G.add_assoc, G.add_left_neg, G.add_zero, G.zero_add] using e
  · rintro rfl
    rw [G.add_comm, G.add_left_neg]

lemma diff (f : AbHom A B) (x y : A.Carrier) :
    f.toFun (A.add x (A.neg y)) = B.zero ↔ f.toFun x = f.toFun y := by
  have e : B.add (f.toFun (A.neg y)) (f.toFun y) = B.zero := by
    rw [← f.map_add, A.add_left_neg, f.map_zero]
  have h : f.toFun (A.neg y) = B.neg (f.toFun y) := by
    calc
      _ = B.add (f.toFun (A.neg y)) B.zero := (B.add_zero _).symm
      _ = _ := by
        rw [← (cancel B (f.toFun y) (f.toFun y)).mpr rfl, ← B.add_assoc, e, B.zero_add]
  rw [f.map_add, h, cancel]

def comp (g : AbHom B C) (f : AbHom A B) : AbHom A C where
  toFun x := g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add x y := by rw [f.map_add, g.map_add]

lemma descend (d : AbHom A A) (f : AbHom A B) (h : IsExact d f) :
    ∃ i : AbHom (CokerAb d) B,
      (∀ x y, i.toFun x = i.toFun y → x = y) ∧
      ∀ x, i.toFun (Quot.mk (CokerRel d) x) = f.toFun x := by
  have rel : ∀ x y, CokerRel d x y ↔ f.toFun x = f.toFun y := by
    intro x y
    rw [← diff]
    exact ⟨fun ⟨z, hz⟩ => hz.symm ▸ h.1 z, fun e => by
      obtain ⟨z, hz⟩ := h.2 _ e
      exact ⟨z, hz.symm⟩⟩
  let i : AbHom (CokerAb d) B :=
    { toFun := Quot.lift f.toFun (fun x y => (rel x y).mp)
      map_zero := f.map_zero
      map_add := by
        intro x y
        induction x using Quot.ind with
        | _ a =>
          induction y using Quot.ind with
          | _ b => exact f.map_add a b }
  refine ⟨i, ?_, fun _ => rfl⟩
  intro x y
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b => exact fun e => Quot.sound ((rel a b).mpr e)

lemma seq (T U : Tower) (L : FiberLES)
    (k : AbIso L.P1 (CountableProd T.obj)) (l : AbIso L.P0 (CountableProd U.obj))
    (hk : ∀ x, k.toHom.toFun (L.d1.toFun x) = (milnorDiff T).toFun (k.toHom.toFun x))
    (hl : ∀ x, l.toHom.toFun (L.d0.toFun x) = (milnorDiff U).toFun (l.toHom.toFun x)) :
    ∃ (i : AbHom (TowerLim1 T) L.Hn) (p : AbHom L.Hn (TowerLim U)), IsShortExact i p := by
  have inj : ∀ x y, l.toHom.toFun x = l.toHom.toFun y → x = y :=
    fun x y e => (l.left_inv x).symm.trans ((congrArg l.invHom.toFun e).trans (l.left_inv y))
  have ex : IsExact (milnorDiff T) (comp L.bdry k.invHom) := by
    constructor
    · intro x
      change L.bdry.toFun (k.invHom.toFun ((milnorDiff T).toFun x)) = _
      have e := hk (k.invHom.toFun x)
      rw [k.right_inv] at e
      rw [← e, k.left_inv, L.exact_P1.1]
    · intro y hy
      obtain ⟨x, hx⟩ := L.exact_P1.2 _ hy
      exact ⟨k.toHom.toFun x, by rw [← hk, hx, k.right_inv]⟩
  obtain ⟨i, hi, ei⟩ := descend _ _ ex
  let p : AbHom L.Hn (TowerLim U) :=
    { toFun := fun x => ⟨l.toHom.toFun (L.j.toFun x), by
        rw [← hl, L.exact_P0.1, l.toHom.map_zero]⟩
      map_zero := Subtype.ext (comp l.toHom L.j).map_zero
      map_add := fun x y => Subtype.ext ((comp l.toHom L.j).map_add x y) }
  refine ⟨i, p, hi, ⟨?_, ?_⟩, ?_⟩
  · intro q
    induction q using Quot.ind with
    | _ a =>
      rw [ei]
      apply Subtype.ext
      change l.toHom.toFun (L.j.toFun (L.bdry.toFun (k.invHom.toFun a))) = (CountableProd U.obj).zero
      rw [L.exact_Hn.1, l.toHom.map_zero]
  · intro y hy
    have e : l.toHom.toFun (L.j.toFun y) = (CountableProd U.obj).zero :=
      congrArg Subtype.val hy
    obtain ⟨x, hx⟩ := L.exact_Hn.2 y (inj _ _ (e.trans l.toHom.map_zero.symm))
    refine ⟨Quot.mk (CokerRel (milnorDiff T)) (k.toHom.toFun x), ?_⟩
    rw [ei]
    exact (congrArg L.bdry.toFun (k.left_inv x)).trans hx
  · intro z
    have e : L.d0.toFun (l.invHom.toFun z.val) = L.P0.zero := by
      apply inj
      rw [hl, l.right_inv, z.property, l.toHom.map_zero]
    obtain ⟨y, hy⟩ := L.exact_P0.2 _ e
    exact ⟨y, Subtype.ext ((congrArg l.toHom.toFun hy).trans (l.right_inv z.val))⟩

lemma vanish (T : Tower) (s : SplitSurjectiveTower T) : IsTrivialAb (TowerLim1 T) := by
  have sur : ∀ y : (CountableProd T.obj).Carrier, ∃ x, (milnorDiff T).toFun x = y := by
    intro y
    let x : ∀ n, (T.obj n).Carrier := Nat.rec (motive := fun n => (T.obj n).Carrier)
      (T.obj 0).zero (fun n a => (s.sec n).toFun ((T.obj n).add ((T.obj n).neg (y n)) a))
    refine ⟨x, funext fun n => ?_⟩
    let G := T.obj n
    change G.add (x n) (G.neg ((T.trans n).toFun ((s.sec n).toFun
      (G.add (G.neg (y n)) (x n))))) = y n
    rw [s.right_inv, ← cancel G _ (y n), G.add_comm (x n), G.add_assoc,
      G.add_comm (x n), G.add_left_neg]
  intro q
  induction q using Quot.ind with
  | _ a =>
    apply Quot.sound
    obtain ⟨x, hx⟩ := sur ((CountableProd T.obj).add a
      ((CountableProd T.obj).neg (CountableProd T.obj).zero))
    exact ⟨x, hx.symm⟩

lemma onto (d : AbHom A A) (h : IsTrivialAb (CokerAb d)) (a : A.Carrier) :
    ∃ x, d.toFun x = a := by
  let P := fun y => ∃ x, d.toFun x = y
  have step : ∀ u v w, A.add u (A.neg v) = d.toFun w → P v → P u := by
    rintro u v w e ⟨x, hx⟩
    exact ⟨A.add w x, by rw [d.map_add, hx, ← e, A.add_assoc, A.add_left_neg, A.add_zero]⟩
  let Q : Quot (CokerRel d) → Prop := Quot.lift P (by
    rintro u v ⟨w, e⟩
    apply propext
    refine ⟨?_, step u v w e⟩
    rintro ⟨x, hx⟩
    refine ⟨A.add (A.neg w) x, ?_⟩
    have eq : u = A.add (d.toFun w) v := by
      rw [← e, A.add_assoc, A.add_left_neg, A.add_zero]
    rw [d.map_add, hx, eq, ← A.add_assoc, ← d.map_add, A.add_left_neg, d.map_zero, A.zero_add])
  change Q (Quot.mk (CokerRel d) a)
  rw [h (Quot.mk (CokerRel d) a)]
  exact ⟨A.zero, d.map_zero⟩

abbrev Z : AbGrp where
  Carrier := ℤ
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  add_left_neg := neg_add_cancel
  add_comm := add_comm

abbrev tower (m : ℤ) : Tower where
  obj _ := Z
  trans _ :=
    { toFun := fun x => m * (x : ℤ)
      map_zero := mul_zero m
      map_add := fun x y => mul_add m (x : ℤ) (y : ℤ) }

lemma shrink (x : ℕ → ℤ) (h : ∀ n, x n = 3 * x (n+1)) (n : ℕ) : x n = 0 := by
  by_contra hn
  have aux : ∀ k : ℕ, x (n+k) ≠ 0 ∧ (x (n+k)).natAbs + k ≤ (x n).natAbs := by
    intro k
    induction k with
    | zero => exact ⟨hn, le_rfl⟩
    | succ k ih =>
      rw [← Nat.add_assoc]
      have := h (n+k)
      omega
  have := aux ((x n).natAbs + 1)
  omega

lemma exampleTower : IsTrivialAb (TowerLim (tower 3)) ∧ ¬ IsTrivialAb (TowerLim1 (tower 3)) := by
  constructor
  · intro x
    apply Subtype.ext
    apply funext
    let y : ℕ → ℤ := x.val
    apply shrink y
    intro n
    have e := congrFun x.property n
    change y n + -(3 * y (n+1)) = 0 at e
    omega
  · intro h
    obtain ⟨x, hx⟩ := onto (milnorDiff (tower 3)) h (fun _ => (1 : ℤ))
    change ℕ → ℤ at x
    have e := shrink (fun n => 2 * (x n : ℤ) + 1) (by
      intro n
      have eq := congrFun hx n
      change (x n : ℤ) + -(3 * (x (n+1) : ℤ)) = 1 at eq
      omega) 0
    omega

lemma comparison :
    ∃ (T : Tower) (P : AbGrp) (d : AbHom P P) (k : AbHom P (CountableProd T.obj)),
       (∀ x, k.toFun (d.toFun x) = (milnorDiff T).toFun (k.toFun x)) ∧
       (∀ x y, k.toFun x = k.toFun y → x = y) ∧
       IsTrivialAb (KerAb d) ∧ ¬ IsTrivialAb (TowerLim T) := by
  let d : AbHom Z Z := ⟨id, rfl, fun _ _ => rfl⟩
  let k : AbHom Z (CountableProd (tower 1).obj) :=
    { toFun := fun x n => if n = 0 then x else Z.zero
      map_zero := funext fun _ => ite_self _
      map_add := by
        intro x y
        funext n
        cases n with
        | zero => rfl
        | succ n => exact (Z.zero_add Z.zero).symm }
  refine ⟨tower 1, Z, d, k, ?_, fun _ _ e => congrFun e 0, fun x => Subtype.ext x.property, ?_⟩
  · intro x
    funext n
    change k.toFun x n = Z.add (k.toFun x n) Z.zero
    exact (Z.add_zero _).symm
  · intro h
    let a : (TowerLim (tower 1)).Carrier := ⟨fun _ => (1 : ℤ), funext fun _ => by
      change (1 : ℤ) + -(1 * 1) = 0
      norm_num⟩
    have e : (1 : ℤ) = 0 := congrFun (congrArg Subtype.val (h a)) 0
    contradiction

end OMA.Aux_mo_392285

open OMA.S_mo_392285 OMA.Aux_mo_392285

theorem OMA.solution : type_of% @OMA.S_mo_392285.main := by
  refine ⟨seq, ?_, ⟨tower 3, exampleTower⟩, ?_, comparison⟩
  · intro T U L k l hk hl s
    obtain ⟨i, p, _, ex, sur⟩ := seq T U L k l hk hl
    have h := vanish T s
    refine ⟨h, p, ?_, sur⟩
    intro x y e
    obtain ⟨z, hz⟩ := ex.2 _ ((diff p x y).mpr e)
    rw [h z, i.map_zero] at hz
    exact (cancel L.Hn x y).mp hz.symm
  · intro T P d k hk
    let f : AbHom (KerAb d) (TowerLim T) :=
      { toFun := fun x => ⟨k.toFun x.val, by rw [← hk, x.property, k.map_zero]⟩
        map_zero := Subtype.ext k.map_zero
        map_add := fun x y => Subtype.ext (k.map_add x.val y.val) }
    exact ⟨f, fun _ => rfl⟩
