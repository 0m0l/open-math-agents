import OMAStatements.S_mo_275773
import Mathlib

open OMA.S_mo_275773

namespace OMA.P_mo_275773

theorem tower {A B C : Type} (a : CommRingStr A) (b : CommRingStr B) (c : CommRingStr C)
    (f : RingHomStr a b) (g : RingHomStr b c) :
    IsSeparable a c (compHom g f) → IsSeparable b c g := by
  rintro ⟨e, hm, hb⟩
  refine ⟨e, hm, ?_⟩
  intro M m β r
  exact hb M m ⟨β.fn, β.map_zero_left, β.map_zero_right, β.map_add_left,
    β.map_add_right, fun i x y => β.map_smul_mid (f.toFun i) x y⟩ r

theorem eval_map {R S M : Type} (f : R → S) (m : AbGroupStr M) (β : S → S → M)
    (e : List (R × R)) :
    evalBilin m β (e.map fun p => (f p.1, f p.2)) =
    evalBilin m (fun x y => β (f x) (f y)) e := by
  induction e with
  | nil => rfl
  | cons p e ih => rcases p with ⟨x,y⟩; simp [evalBilin, ih]

theorem surj {A B C : Type} (a : CommRingStr A) (b : CommRingStr B) (c : CommRingStr C)
    (f : RingHomStr a b) (g : RingHomStr a c) (p : RingHomStr b c)
    (comm : ∀ i, p.toFun (f.toFun i) = g.toFun i)
    (hs : Function.Surjective p.toFun) :
    IsSeparable a b f → IsSeparable a c g := by
  rintro ⟨e, hm, hb⟩
  refine ⟨e.map (fun q => (p.toFun q.1, p.toFun q.2)), ?_, ?_⟩
  · have h : ∀ l : List (B × B),
          evalMul c (l.map fun q => (p.toFun q.1, p.toFun q.2)) = p.toFun (evalMul b l) := by
      intro l
      induction l with
      | nil => exact p.map_zero.symm
      | cons q l ih => rcases q with ⟨x,y⟩; simp [evalMul, ih, p.map_add, p.map_mul]
    rw [h, hm, p.map_one]
  · intro M m β r
    obtain ⟨v, rfl⟩ := hs r
    let γ : BilinOver a b f m := ⟨fun x y => β.fn (p.toFun x) (p.toFun y),
      fun y => by rw [p.map_zero, β.map_zero_left],
      fun x => by rw [p.map_zero, β.map_zero_right],
      fun x y z => by rw [p.map_add, β.map_add_left],
      fun x y z => by rw [p.map_add, β.map_add_right],
      fun i x y => by rw [p.map_mul, p.map_mul, comm, β.map_smul_mid]⟩
    rw [eval_map, eval_map]
    simpa only [γ, p.map_mul] using hb M m γ v

theorem mul_zero' {R : Type} (r : CommRingStr R) (x : R) : r.mul x r.zero = r.zero := by
  have h : r.add (r.mul x r.zero) (r.mul x r.zero) = r.mul x r.zero := by
    rw [← r.left_distrib, r.zero_add]
  have hh := congrArg (r.add (r.neg (r.mul x r.zero))) h
  rw [← r.add_assoc, r.add_left_neg, r.zero_add] at hh
  exact hh

theorem add_zero' {R : Type} (r : CommRingStr R) (x : R) : r.add x r.zero = x := by
  rw [r.add_comm, r.zero_add]

theorem prod_sep {A C D : Type} (a : CommRingStr A) (c : CommRingStr C) (d : CommRingStr D)
    (f : RingHomStr a c) (g : RingHomStr a d) :
    IsSeparable a c f → IsSeparable a d g →
    IsSeparable a (prodRing c d) (diagHom f g) := by
  rintro ⟨e, he, ebe⟩ ⟨l, hl, lbl⟩
  let i : C → C × D := fun x => (x, d.zero)
  let j : D → C × D := fun x => (c.zero, x)
  refine ⟨(e.map fun p => (i p.1, i p.2)) ++ (l.map fun p => (j p.1, j p.2)), ?_, ?_⟩
  · have H : ∀ (u : List (C × C)) (v : List (D × D)),
        evalMul (prodRing c d) ((u.map fun p => (i p.1, i p.2)) ++ (v.map fun p => (j p.1, j p.2))) =
        (evalMul c u, evalMul d v) := by
      intro u v
      induction u with
      | nil =>
        induction v with
        | nil => rfl
        | cons p v ih =>
          rcases p with ⟨x,y⟩
          simp [evalMul, i, j, prodRing, mul_zero', c.zero_add] at *
          rw [ih]
          exact ⟨rfl, rfl⟩
      | cons p u ih =>
        rcases p with ⟨x,y⟩
        simp only [List.map_cons, List.cons_append, evalMul, ih]
        simp [i, prodRing, mul_zero', d.zero_add]
    rw [H, he, hl]
    rfl
  · intro M m β r
    let γ : BilinOver a c f m := ⟨fun x y => β.fn (i x) (i y),
      fun y => β.map_zero_left _,
      fun x => β.map_zero_right _,
      fun x y z => by simpa [i, prodRing, d.zero_add] using β.map_add_left (i x) (i y) (i z),
      fun x y z => by simpa [i, prodRing, d.zero_add] using β.map_add_right (i x) (i y) (i z),
      fun k x y => by simpa [i, prodRing, diagHom, mul_zero'] using β.map_smul_mid k (i x) (i y)⟩
    let δ : BilinOver a d g m := ⟨fun x y => β.fn (j x) (j y),
      fun y => β.map_zero_left _,
      fun x => β.map_zero_right _,
      fun x y z => by simpa [j, prodRing, c.zero_add] using β.map_add_left (j x) (j y) (j z),
      fun x y z => by simpa [j, prodRing, c.zero_add] using β.map_add_right (j x) (j y) (j z),
      fun k x y => by simpa [j, prodRing, diagHom, mul_zero'] using β.map_smul_mid k (j x) (j y)⟩
    have app : ∀ (F : C × D → C × D → M) u v,
        evalBilin m F (u ++ v) = m.add (evalBilin m F u) (evalBilin m F v) := by
      intro F u v
      induction u with
      | nil => exact (m.zero_add _).symm
      | cons p u ih => rcases p with ⟨x,y⟩; simp [evalBilin, ih, m.add_assoc]
    rw [app, app, eval_map, eval_map, eval_map, eval_map]
    have h₁ := ebe M m γ r.1
    have h₂ := lbl M m δ r.2
    simpa [γ, δ, i, j, prodRing, mul_zero'] using congrArg₂ m.add h₁ h₂

theorem int_sep (f : RingHomStr intRing intRing) (h : ∀ x, f.toFun x = x) :
    IsSeparable intRing intRing f := by
  refine ⟨[(1,1)], by decide, ?_⟩
  intro M m β r
  have hh := β.map_smul_mid r 1 1
  simpa [evalBilin, intRing, h] using congrArg (fun x => m.add x m.zero) hh

def intGroup : AbGroupStr Int := ⟨0, Int.add, Int.neg, Int.add_assoc, Int.zero_add,
  Int.add_comm, Int.add_left_neg⟩

def testBilin : BilinOver intRing subParityRing intToSubParity intGroup where
  fn x y := x.2 * y.1
  map_zero_left := by intro y; simp [subParityRing, intGroup]
  map_zero_right := by intro x; simp [subParityRing, intGroup]
  map_add_left := by intros; simp [subParityRing, intGroup, add_mul]
  map_add_right := by intros; simp [subParityRing, intGroup, mul_add]
  map_smul_mid := by intros; simp [subParityRing, intToSubParity]; ring

theorem not_sep : ¬ IsSeparable intRing subParityRing intToSubParity := by
  rintro ⟨e, hm, hb⟩
  have h := hb Int intGroup testBilin (0,1)
  have H : ∀ l : List ((Int × Int) × (Int × Int)),
      evalBilin intGroup (fun x y => testBilin.fn (subParityRing.mul (0,1) x) y) l =
        (evalMul subParityRing l).1 + 2 * evalBilin intGroup testBilin.fn l ∧
      evalBilin intGroup (fun x y => testBilin.fn x (subParityRing.mul (0,1) y)) l = 0 := by
    intro l
    induction l with
    | nil => exact ⟨rfl,rfl⟩
    | cons p l ih =>
      rcases p with ⟨x,y⟩
      simp only [evalBilin, evalMul, ih.1, ih.2]
      constructor
      · change (0 * x.2 + 1 * x.1 + 2 * 1 * x.2) * y.1 +
          ((evalMul subParityRing l).1 + 2 * evalBilin intGroup testBilin.fn l) =
          x.1 * y.1 + (evalMul subParityRing l).1 +
            2 * (x.2 * y.1 + evalBilin intGroup testBilin.fn l)
        ring
      · simp [intGroup, testBilin, subParityRing]
  rw [(H e).1, (H e).2, hm] at h
  change 1 + 2 * _ = 0 at h
  omega

theorem hom_eq {A B : Type} {a : CommRingStr A} {b : CommRingStr B}
    (f g : RingHomStr a b) (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  cases h
  rfl

end OMA.P_mo_275773

open OMA.P_mo_275773

theorem OMA.solution : type_of% @OMA.S_mo_275773.main := by
  have intS : IsSeparable intRing intRing (compHom subParityProj intToSubParity) :=
    int_sep _ (fun _ => rfl)
  have prodS : IsSeparable intRing (prodRing intRing intRing) (compHom subParityToProd intToSubParity) := by
    have h : compHom subParityToProd intToSubParity =
        diagHom (compHom subParityProj intToSubParity) (compHom subParityProj intToSubParity) := by
      apply hom_eq
      funext x
      simp [compHom, subParityToProd, intToSubParity, subParityProj, diagHom]
    rw [h]
    exact prod_sep _ _ _ _ _ intS intS
  refine ⟨@tower, ?_, ⟨@surj, @prod_sep⟩, ⟨?_, ?_, prodS, tower _ _ _ _ _ prodS, not_sep⟩,
    ⟨fun x => ⟨(x,0), rfl⟩, fun _ => rfl, intS, not_sep⟩⟩
  · intro A B C a b c f g p h hs
    exact surj a c b (compHom g f) f p (fun x => h (f.toFun x)) (fun x => ⟨g.toFun x, h x⟩) hs
  · intro x y h
    exact congrArg Prod.fst h
  · intro x y h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change x.1 = y.1 at h₁
    change x.1 + 2 * x.2 = y.1 + 2 * y.2 at h₂
    exact Prod.ext h₁ (by omega)
