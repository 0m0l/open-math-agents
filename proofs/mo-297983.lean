import OMAStatements.S_mo_297983
import Mathlib

-- Problem: mo-297983
-- Upstream: https://mathoverflow.net/questions/297983
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_297983
namespace OMA.Aux_mo_297983

local instance (A : AbGroupData) : AddCommGroup A.carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  add_comm := A.add_comm
  zero_add := A.zero_add
  add_zero := A.add_zero
  neg_add_cancel := A.add_left_neg
  nsmul := natSmul A
  zsmul := intSmul A
  nsmul_succ n x := A.add_comm x (natSmul A n x)
  zsmul_succ' n x := A.add_comm x (natSmul A n x)

variable (A : AbGroupData) {X Y : Type} (a : X → A.carrier)

lemma cons (m : ℤ) (x : X) (c : Chain X) :
    evalChain A a ((m,x)::c) = m • a x + evalChain A a c := rfl

lemma nil : evalChain A a [] = 0 := rfl

lemma append (c d : Chain X) :
    evalChain A a (chainAdd c d) = evalChain A a c + evalChain A a d := by
  induction c with
  | nil => exact (zero_add _).symm
  | cons p c ih =>
    obtain ⟨m,x⟩ := p
    unfold chainAdd at *
    rw [List.cons_append, cons, ih, cons, add_assoc]

lemma scale (m : ℤ) (c : Chain X) :
    evalChain A a (c.map fun p => (m*p.1,p.2)) = m • evalChain A a c := by
  induction c with
  | nil => simp [nil]
  | cons p c ih =>
    obtain ⟨n,x⟩ := p
    simp only [List.map_cons, cons, ih, smul_add, mul_smul]

lemma bind (f : Y → Chain X) (c : Chain Y) :
    evalChain A a (chainBind f c) = evalChain A (fun y => evalChain A a (f y)) c := by
  induction c with
  | nil => rfl
  | cons p c ih =>
    obtain ⟨m,y⟩ := p
    rw [chainBind, append, scale, ih, cons]

lemma diff (c d : Chain X) :
    evalChain A a (chainSub c d) = A.add (evalChain A a c) (A.neg (evalChain A a d)) := by
  rw [chainSub, append]
  have h := scale A a (-1) d
  simp only [neg_one_mul, neg_one_smul] at h
  rw [chainNeg, h]
  rfl

lemma vanishes (h : ∀ x, a x = A.zero) (c : Chain X) : evalChain A a c = A.zero := by
  change evalChain A a c = 0
  change ∀ x, a x = 0 at h
  induction c with
  | nil => rfl
  | cons p c ih =>
    obtain ⟨m,x⟩ := p
    rw [cons, h, ih, smul_zero, zero_add]

lemma face (G : GroupData) (η : BarTuple G 1 → A.carrier) (x y : G.carrier) :
    barCoboundary G A 1 η (pair2 x y) =
      η (single1 x) + -(η (single1 (G.mul x y))) + η (single1 y) := by
  have hb : barBoundary G 1 (pair2 x y) =
      [(1,single1 x),(-1,single1 (G.mul x y)),(1,single1 y)] := by
    simp only [barBoundary, barBoundaryAux, List.cons.injEq, Prod.mk.injEq]
    refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, trivial⟩ <;> funext i <;> fin_cases i <;> rfl
  rw [barCoboundary, hb]
  simp [cons, nil, add_assoc]

lemma telescope (G : GroupData) (η : BarTuple G 1 → A.carrier)
    (φ : X → G.carrier) (w : List (Bool × X)) (x : G.carrier) :
    evalChain A (barCoboundary G A 1 η) (fill2Aux G φ x w) =
      η (single1 x) - η (single1 (G.mul x (wordHolonomy G φ w))) +
      evalChain A (fun e => η (single1 (φ e))) (wordToChain w) := by
  induction w generalizing x with
  | nil => simp [wordHolonomy, G.mul_one, fill2Aux, wordToChain, nil]
  | cons p w ih =>
    obtain ⟨b,e⟩ := p
    cases b <;>
      simp only [fill2Aux, wordHolonomy, wordToChain, cons, face, ih, G.mul_assoc,
        G.mul_left_inv, G.mul_one, one_smul, neg_one_smul] <;> abel

lemma flat (G : GroupData) (φ : X → G.carrier) (w : List (Bool × X))
    (h : wordHolonomy G φ w = G.one) (η : BarTuple G 1 → A.carrier) :
    pullback2Handle G A φ (barCoboundary G A 1 η) w =
      evalChain A (fun e => η (single1 (φ e))) (wordToChain w) := by
  rw [pullback2Handle, fill2, telescope, h, G.mul_one, sub_self, zero_add]

lemma fills (G : GroupData) (φ : X → G.carrier) (w : List (Bool × X))
    (h : wordHolonomy G φ w = G.one) :
    ChainEq (chainBind (barBoundary G 1) (fill2 G φ w))
      (chainBind (fun e => [(1,single1 (φ e))]) (wordToChain w)) := by
  intro B η
  rw [bind, bind]
  simp only [cons, nil, one_smul, add_zero]
  exact flat B G φ w h η

def torMap : (k : Nat) → torusHandleComplex.cell k → Chain (BarTuple v4Group k)
  | 0, _ => []
  | 1, e => [(1,single1 (torusPhi e))]
  | 2, _ => fill2 v4Group torusPhi torusWord
  | _ + 3, c => Empty.elim c

def liftT : BarChainMap torusHandleComplex v4Group where
  map := torMap
  comm := by
    intro k c
    match k with
    | 0 =>
      intro B η
      rw [bind]
      change evalChain B (barCoboundary v4Group B 0 η) [(1,single1 (torusPhi c))] =
        evalChain B η []
      simp only [cons, nil, one_smul, add_zero, barCoboundary, barBoundary,
        barBoundaryAux]
      have he : ∀ x y : BarTuple v4Group 0, x = y := fun x y => funext fun i => Fin.elim0 i
      rw [he (barFace _ _ _) (barFace _ ⟨0, by decide⟩ (single1 (torusPhi c)))]
      change (-1 : ℤ) • _ + ((1 : ℤ) • _) = (0 : B.carrier)
      simp
    | 1 => exact fills v4Group torusPhi torusWord rfl
    | _ + 2 => exact Empty.elim c

lemma cup : IsGroupCocycle v4Group z2AbGroup 2 v4CupCocycle := by
  intro t
  let u := fun b : Bool => xor b false
  change xor (u ((t 0).1 && (t 1).2))
    (xor (u ((t 0).1 && xor (t 1).2 (t 2).2))
    (xor (u (xor (t 0).1 (t 1).1 && (t 2).2))
    (u (u ((t 1).1 && (t 2).2))))) = false
  cases (t 0).1 <;> cases (t 1).2 <;> cases (t 2).2 <;> cases (t 1).1 <;> rfl

end OMA.Aux_mo_297983
open OMA.Aux_mo_297983

theorem OMA.solution : type_of% @OMA.S_mo_297983.main := by
  refine ⟨?_, ?_, ?_, rfl, cup, liftT, fun _ => rfl, rfl, ?_⟩
  · intro M G A f k
    constructor
    · intro ω h c
      have e := f.comm k c A ω
      rw [bind, bind] at e
      exact e.symm.trans (vanishes A _ h _)
    · rintro ω ⟨η,h⟩
      refine ⟨pullbackCochain A f k η, ?_⟩
      intro c
      have e := f.comm k c A η
      rw [bind, bind] at e
      rw [funext h]
      exact e
  · intro M G A f g s k ω h
    refine ⟨fun x => evalChain A ω (s.hom k x), ?_⟩
    intro c
    have e := s.cond_succ k c A ω
    unfold IsGroupCocycle barCoboundary at h
    rw [diff, append, bind, bind, vanishes A _ h] at e
    exact e.trans (A.zero_add _)
  · intro G X φ w h
    exact ⟨fills G φ w h, fun A => flat A G φ w h⟩
  · rintro ⟨β,h⟩
    have e := h ()
    let u := fun b : Bool => xor b false
    change true = xor (u (β false)) (xor (u (β true)) (xor (u (β false)) (u (u (β true))))) at e
    generalize β false = x, β true = y at e
    cases x <;> cases y <;> contradiction
