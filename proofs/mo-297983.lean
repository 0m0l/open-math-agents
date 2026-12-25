import OMAStatements.S_mo_297983
import Mathlib

namespace OMA.MO297983

open OMA.S_mo_297983

open OMA.S_mo_297983

instance instACG (A : AbGroupData) : AddCommGroup A.carrier where
  add := A.add
  add_assoc := A.add_assoc
  zero := A.zero
  zero_add := A.zero_add
  add_zero := A.add_zero
  nsmul := fun n a => natSmul A n a
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun n a => A.add_comm a (natSmul A n a)
  neg := A.neg
  zsmul := intSmul A
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun n a => A.add_comm a (natSmul A n a)
  zsmul_neg' := fun _ _ => rfl
  neg_add_cancel := A.add_left_neg
  add_comm := A.add_comm

theorem ev_cons (A : AbGroupData) {X : Type} (α : X → A.carrier) (m : ℤ) (x : X)
    (rest : Chain X) : evalChain A α ((m, x) :: rest) = m • α x + evalChain A α rest := rfl

theorem ev_append (A : AbGroupData) {X : Type} (α : X → A.carrier) (c1 c2 : Chain X) :
    evalChain A α (c1 ++ c2) = evalChain A α c1 + evalChain A α c2 := by
  induction c1 with
  | nil => exact (zero_add _).symm
  | cons p l ih =>
    obtain ⟨m, x⟩ := p
    show evalChain A α ((m, x) :: (l ++ c2)) = evalChain A α ((m, x) :: l) + evalChain A α c2
    rw [ev_cons, ev_cons, ih, add_assoc]

theorem ev_scale (A : AbGroupData) {X : Type} (α : X → A.carrier) (m : ℤ) (c : Chain X) :
    evalChain A α (c.map (fun p => (m * p.1, p.2))) = m • evalChain A α c := by
  induction c with
  | nil => exact (zsmul_zero m).symm
  | cons p l ih =>
    obtain ⟨n, x⟩ := p
    show evalChain A α ((m * n, x) :: l.map (fun p => (m * p.1, p.2))) =
      m • evalChain A α ((n, x) :: l)
    rw [ev_cons, ev_cons, ih, zsmul_add, mul_smul]

theorem ev_bind (A : AbGroupData) {X Y : Type} (α : Y → A.carrier) (f : X → Chain Y)
    (c : Chain X) :
    evalChain A α (chainBind f c) = evalChain A (fun x => evalChain A α (f x)) c := by
  induction c with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨m, x⟩ := p
    show evalChain A α (((f x).map (fun p => (m * p.1, p.2))) ++ chainBind f l) =
      m • evalChain A α (f x) + evalChain A (fun x => evalChain A α (f x)) l
    rw [ev_append, ev_scale, ih]

theorem ev_neg (A : AbGroupData) {X : Type} (α : X → A.carrier) (c : Chain X) :
    evalChain A α (chainNeg c) = -evalChain A α c := by
  induction c with
  | nil => exact neg_zero.symm
  | cons p l ih =>
    obtain ⟨m, x⟩ := p
    show evalChain A α ((-m, x) :: chainNeg l) = -evalChain A α ((m, x) :: l)
    rw [ev_cons, ev_cons, ih, neg_zsmul, neg_add]

theorem ev_zero (A : AbGroupData) {X : Type} (c : Chain X) :
    evalChain A (fun _ => A.zero) c = 0 := by
  induction c with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨m, x⟩ := p
    show m • (0 : A.carrier) + evalChain A (fun _ => A.zero) l = 0
    rw [ih, zsmul_zero, add_zero]

theorem pull_cocycle (M : HandleComplex) (G : GroupData) (A : AbGroupData)
    (f : BarChainMap M G) (k : Nat) (ω : BarTuple G k → A.carrier)
    (h : IsGroupCocycle G A k ω) : IsMorseCocycle M A k (pullbackCochain A f k ω) := by
  intro c
  have h' : ∀ t, evalChain A ω (barBoundary G k t) = A.zero := h
  exact (ev_bind A ω (f.map k) (M.bdry k c)).symm.trans ((f.comm k c A ω).symm.trans
    ((ev_bind A ω (barBoundary G k) (f.map (k + 1) c)).trans
      ((congrArg (fun g => evalChain A g (f.map (k + 1) c)) (funext h')).trans
        (ev_zero A (f.map (k + 1) c)))))

theorem pull_cobdry (M : HandleComplex) (G : GroupData) (A : AbGroupData)
    (f : BarChainMap M G) (k : Nat) (ω : BarTuple G (k + 1) → A.carrier)
    (h : IsGroupCoboundary G A k ω) :
    IsMorseCoboundary M A k (pullbackCochain A f (k + 1) ω) := by
  obtain ⟨η, hη⟩ := h
  refine ⟨pullbackCochain A f k η, fun c => ?_⟩
  have e : ω = fun t => evalChain A η (barBoundary G k t) := funext hη
  show evalChain A ω (f.map (k + 1) c) =
    evalChain A (fun c' => evalChain A η (f.map k c')) (M.bdry k c)
  rw [e]
  exact ((ev_bind A η (barBoundary G k) (f.map (k + 1) c)).symm.trans (f.comm k c A η)).trans
    (ev_bind A η (f.map k) (M.bdry k c))

theorem pull_homotopy (M : HandleComplex) (G : GroupData) (A : AbGroupData)
    (f f' : BarChainMap M G) (s : BarChainHomotopy f f') (k : Nat)
    (ω : BarTuple G (k + 1) → A.carrier) (h : IsGroupCocycle G A (k + 1) ω) :
    IsMorseCoboundary M A k
      (fun c => A.add (pullbackCochain A f' (k + 1) ω c)
        (A.neg (pullbackCochain A f (k + 1) ω c))) := by
  refine ⟨fun c' => evalChain A ω (s.hom k c'), fun c => ?_⟩
  have h' : ∀ t, evalChain A ω (barBoundary G (k + 1) t) = A.zero := h
  have e1 : evalChain A ω (chainSub (f'.map (k + 1) c) (f.map (k + 1) c)) =
      evalChain A ω (f'.map (k + 1) c) + -evalChain A ω (f.map (k + 1) c) := by
    show evalChain A ω (f'.map (k + 1) c ++ chainNeg (f.map (k + 1) c)) =
      evalChain A ω (f'.map (k + 1) c) + -evalChain A ω (f.map (k + 1) c)
    rw [ev_append, ev_neg]
  have e2 := s.cond_succ k c A ω
  have e3 : evalChain A ω (chainAdd (chainBind (barBoundary G (k + 1)) (s.hom (k + 1) c))
      (chainBind (s.hom k) (M.bdry k c))) =
      evalChain A (fun c' => evalChain A ω (s.hom k c')) (M.bdry k c) := by
    show evalChain A ω (chainBind (barBoundary G (k + 1)) (s.hom (k + 1) c) ++
      chainBind (s.hom k) (M.bdry k c)) =
      evalChain A (fun c' => evalChain A ω (s.hom k c')) (M.bdry k c)
    rw [ev_append, ev_bind, ev_bind, funext h', ev_zero, zero_add]
  exact e1.symm.trans (e2.trans e3)

theorem bdry_pair (G : GroupData) (A : AbGroupData) (α : BarTuple G 1 → A.carrier)
    (a b : G.carrier) :
    evalChain A α (barBoundary G 1 (pair2 a b)) =
      α (single1 a) - α (single1 (G.mul a b)) + α (single1 b) := by
  have f2 : barFace G (k := 1) ⟨2, by decide⟩ (pair2 a b) = single1 a := by
    funext j
    obtain ⟨j, hj⟩ := j
    have h0 : j = 0 := by omega
    subst h0
    rfl
  have f1 : barFace G (k := 1) ⟨1, by decide⟩ (pair2 a b) = single1 (G.mul a b) := by
    funext j
    obtain ⟨j, hj⟩ := j
    have h0 : j = 0 := by omega
    subst h0
    rfl
  have f0 : barFace G (k := 1) ⟨0, by decide⟩ (pair2 a b) = single1 b := by
    funext j
    obtain ⟨j, hj⟩ := j
    have h0 : j = 0 := by omega
    subst h0
    rfl
  have e : evalChain A α (barBoundary G 1 (pair2 a b)) =
      (1 : ℤ) • α (barFace G (k := 1) ⟨2, by decide⟩ (pair2 a b)) +
        ((-1 : ℤ) • α (barFace G (k := 1) ⟨1, by decide⟩ (pair2 a b)) +
          ((1 : ℤ) • α (barFace G (k := 1) ⟨0, by decide⟩ (pair2 a b)) + 0)) := rfl
  rw [e, f2, f1, f0]
  abel

theorem fill_eval (G : GroupData) (A : AbGroupData) {H₁ : Type} (φ : H₁ → G.carrier)
    (α : BarTuple G 1 → A.carrier) (w : List (Bool × H₁)) : ∀ acc : G.carrier,
    evalChain A (fun t => evalChain A α (barBoundary G 1 t)) (fill2Aux G φ acc w) =
      α (single1 acc) + evalChain A (fun e => α (single1 (φ e))) (wordToChain w) -
        α (single1 (G.mul acc (wordHolonomy G φ w))) := by
  induction w with
  | nil =>
    intro acc
    show (0 : A.carrier) = α (single1 acc) + 0 - α (single1 (G.mul acc G.one))
    rw [G.mul_one]
    abel
  | cons p rest ih =>
    intro acc
    obtain ⟨s, e⟩ := p
    cases s with
    | true =>
      show (1 : ℤ) • evalChain A α (barBoundary G 1 (pair2 acc (φ e))) +
          evalChain A (fun t => evalChain A α (barBoundary G 1 t))
            (fill2Aux G φ (G.mul acc (φ e)) rest) =
        α (single1 acc) + ((1 : ℤ) • α (single1 (φ e)) +
            evalChain A (fun e => α (single1 (φ e))) (wordToChain rest)) -
          α (single1 (G.mul acc (G.mul (φ e) (wordHolonomy G φ rest))))
      rw [ih, bdry_pair, G.mul_assoc]
      abel
    | false =>
      have hc : G.mul (G.mul acc (G.inv (φ e))) (φ e) = acc := by
        rw [G.mul_assoc, G.mul_left_inv, G.mul_one]
      show (-1 : ℤ) • evalChain A α (barBoundary G 1 (pair2 (G.mul acc (G.inv (φ e))) (φ e))) +
          evalChain A (fun t => evalChain A α (barBoundary G 1 t))
            (fill2Aux G φ (G.mul acc (G.inv (φ e))) rest) =
        α (single1 acc) + ((-1 : ℤ) • α (single1 (φ e)) +
            evalChain A (fun e => α (single1 (φ e))) (wordToChain rest)) -
          α (single1 (G.mul acc (G.mul (G.inv (φ e)) (wordHolonomy G φ rest))))
      rw [ih, bdry_pair, hc, G.mul_assoc]
      abel

theorem fill_core (G : GroupData) {H₁ : Type} (φ : H₁ → G.carrier) (w : List (Bool × H₁))
    (hw : wordHolonomy G φ w = G.one) (A : AbGroupData) (α : BarTuple G 1 → A.carrier) :
    evalChain A (fun t => evalChain A α (barBoundary G 1 t)) (fill2 G φ w) =
      evalChain A (fun e => α (single1 (φ e))) (wordToChain w) := by
  have e1 := fill_eval G A φ α w G.one
  rw [hw, G.mul_one] at e1
  refine e1.trans ?_
  abel

theorem fill_i (G : GroupData) {H₁ : Type} (φ : H₁ → G.carrier) (w : List (Bool × H₁))
    (hw : wordHolonomy G φ w = G.one) (A : AbGroupData) (α : BarTuple G 1 → A.carrier) :
    evalChain A α (chainBind (barBoundary G 1) (fill2 G φ w)) =
      evalChain A α (chainBind (fun e => [((1 : ℤ), single1 (φ e))]) (wordToChain w)) := by
  have e2 : (fun e : H₁ => evalChain A α [((1 : ℤ), single1 (φ e))]) =
      fun e => α (single1 (φ e)) := by
    funext e
    show (1 : ℤ) • α (single1 (φ e)) + 0 = α (single1 (φ e))
    rw [one_zsmul, add_zero]
  rw [ev_bind, ev_bind, e2]
  exact fill_core G φ w hw A α

theorem fin0_eq {α : Type} (u v : Fin 0 → α) : u = v := funext (fun j => j.elim0)

theorem bdry0 (G : GroupData) (A : AbGroupData) (α : BarTuple G 0 → A.carrier)
    (t : BarTuple G 1) : evalChain A α (barBoundary G 0 t) = 0 := by
  have hu : barFace G (k := 0) ⟨1, by decide⟩ t = barFace G (k := 0) ⟨0, by decide⟩ t :=
    fin0_eq _ _
  have e : evalChain A α (barBoundary G 0 t) =
      (-1 : ℤ) • α (barFace G (k := 0) ⟨1, by decide⟩ t) +
        ((1 : ℤ) • α (barFace G (k := 0) ⟨0, by decide⟩ t) + 0) := rfl
  rw [e, hu]
  abel

def torusMap : (k : Nat) → torusHandleComplex.cell k → Chain (BarTuple v4Group k)
  | 0, _ => [((1 : ℤ), fun j => j.elim0)]
  | 1, e => [((1 : ℤ), single1 (torusPhi e))]
  | 2, _ => fill2 v4Group torusPhi torusWord
  | _ + 3, c => Empty.elim c

def torusF : BarChainMap torusHandleComplex v4Group where
  map := torusMap
  comm := by
    intro k c
    cases k with
    | zero =>
      intro A α
      refine (ev_bind A α (barBoundary v4Group 0) (torusMap 1 c)).trans ?_
      have e0 : (fun x => evalChain A α (barBoundary v4Group 0 x)) = fun _ => A.zero :=
        funext (fun x => bdry0 v4Group A α x)
      rw [e0]
      exact ev_zero A _
    | succ k =>
      cases k with
      | zero => exact fun A α => fill_i v4Group torusPhi torusWord rfl A α
      | succ k => exact Empty.elim c

theorem torus_cob (A : AbGroupData) (β : Bool → A.carrier) :
    evalChain A β (wordToChain torusWord) = 0 := by
  show (1 : ℤ) • β false + ((1 : ℤ) • β true + ((-1 : ℤ) • β false +
    ((-1 : ℤ) • β true + 0))) = 0
  abel

theorem tuple3 {α : Type} (t : Fin 3 → α) :
    t = fun j => if j.val = 0 then t ⟨0, by decide⟩ else
      if j.val = 1 then t ⟨1, by decide⟩ else t ⟨2, by decide⟩ := by
  funext j
  obtain ⟨j, hj⟩ := j
  have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases h with rfl | rfl | rfl <;> rfl

theorem cup_cocycle (g1 g2 g3 : v4Group.carrier) :
    barCoboundary v4Group z2AbGroup 2 v4CupCocycle
      (fun j => if j.val = 0 then g1 else if j.val = 1 then g2 else g3) = z2AbGroup.zero := by
  obtain ⟨a1, a2⟩ := g1
  obtain ⟨b1, b2⟩ := g2
  obtain ⟨c1, c2⟩ := g3
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl

theorem main' : 
    (∀ (M : HandleComplex) (G : GroupData) (A : AbGroupData)
        (f : BarChainMap M G) (k : Nat),
      (∀ ω : BarTuple G k → A.carrier,
        IsGroupCocycle G A k ω →
        IsMorseCocycle M A k (pullbackCochain A f k ω)) ∧
      (∀ ω : BarTuple G (k + 1) → A.carrier,
        IsGroupCoboundary G A k ω →
        IsMorseCoboundary M A k (pullbackCochain A f (k + 1) ω))) ∧
    (∀ (M : HandleComplex) (G : GroupData) (A : AbGroupData)
        (f f' : BarChainMap M G) (_s : BarChainHomotopy f f')
        (k : Nat) (ω : BarTuple G (k + 1) → A.carrier),
      IsGroupCocycle G A (k + 1) ω →
      IsMorseCoboundary M A k
        (fun c => A.add (pullbackCochain A f' (k + 1) ω c)
                        (A.neg (pullbackCochain A f (k + 1) ω c)))) ∧
    (∀ (G : GroupData) (H₁ : Type) (φ : H₁ → G.carrier) (w : List (Bool × H₁)),
      wordHolonomy G φ w = G.one →
      ChainEq (chainBind (barBoundary G 1) (fill2 G φ w))
              (chainBind (fun e => [(1, single1 (φ e))]) (wordToChain w)) ∧
      (∀ (A : AbGroupData) (η : BarTuple G 1 → A.carrier),
        pullback2Handle G A φ (barCoboundary G A 1 η) w =
          evalChain A (fun e => η (single1 (φ e))) (wordToChain w))) ∧
    (wordHolonomy v4Group torusPhi torusWord = v4Group.one ∧
      IsGroupCocycle v4Group z2AbGroup 2 v4CupCocycle ∧
      ∃ f : BarChainMap torusHandleComplex v4Group,
        (∀ e : Bool, f.map 1 e = [(1, single1 (torusPhi e))]) ∧
        pullbackCochain z2AbGroup f 2 v4CupCocycle () = true ∧
        ¬ IsMorseCoboundary torusHandleComplex z2AbGroup 1
            (pullbackCochain z2AbGroup f 2 v4CupCocycle))
    := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M G A f k
    exact ⟨fun ω h => pull_cocycle M G A f k ω h, fun ω h => pull_cobdry M G A f k ω h⟩
  · intro M G A f f' s k ω h
    exact pull_homotopy M G A f f' s k ω h
  · intro G H₁ φ w hw
    exact ⟨fun A α => fill_i G φ w hw A α, fun A η => fill_core G φ w hw A η⟩
  · refine ⟨rfl, ?_, torusF, fun e => rfl, rfl, ?_⟩
    · intro t
      rw [tuple3 t]
      exact cup_cocycle _ _ _
    · rintro ⟨β, hβ⟩
      have h := hβ ()
      have e1 : pullbackCochain z2AbGroup torusF 2 v4CupCocycle () = true := rfl
      have e2 : morseCoboundary torusHandleComplex z2AbGroup 1 β () = false :=
        torus_cob z2AbGroup β
      have key : (true : Bool) = false := e1.symm.trans (h.trans e2)
      exact absurd key (by decide)

end OMA.MO297983

theorem OMA.solution : type_of% @OMA.S_mo_297983.main := by
  exact OMA.MO297983.main'
