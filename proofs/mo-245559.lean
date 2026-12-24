import OMAStatements.S_mo_245559
import Mathlib

-- Problem: mo-245559
-- Upstream: https://mathoverflow.net/questions/245559
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_245559
namespace OMA.Aux_mo_245559

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] {n : ℕ}

lemma fsadd (f g : Fin n → M) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => exact (zero_add 0).symm
  | succ n ih =>
    rw [finSum, finSum.eq_2 n f, finSum.eq_2 n g, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    exact add_add_add_comm _ _ _ _

lemma fsmap (p : M → N) (hp : ∀ a b, p (a+b) = p a + p b) (f : Fin n → M) :
    p (finSum f) = finSum (fun i => p (f i)) := by
  induction n with
  | zero =>
    have h := hp 0 0
    rw [zero_add] at h
    exact (add_left_cancel (h.symm.trans (add_zero _).symm))
  | succ n ih => rw [finSum, hp, ih, finSum.eq_2 n]

lemma first (f : Fin (n+1) → M) :
    finSum f = f 0 + finSum (fun i : Fin n => f i.succ) := by
  induction n with
  | zero => exact (zero_add _).trans (add_zero _).symm
  | succ n ih =>
    rw [finSum, ih, add_assoc, finSum.eq_2 n (fun i => f i.succ)]
    rfl

lemma cancel (f : Fin (n+1) → Fin n → M)
    (h : ∀ i j : Fin n, i.val ≤ j.val → f j.succ i = -f i.castSucc j) :
    finSum (fun j => finSum (f j)) = 0 := by
  induction n with
  | zero => exact zero_add 0
  | succ n ih =>
    have a := ih (fun j i => f j.castSucc i.castSucc)
      (fun i j hij => h i.castSucc j.castSucc hij)
    have b : f (Fin.last (n+1)) = fun i => -f i.castSucc (Fin.last n) :=
      funext fun i => h i (Fin.last n) (Nat.le_of_lt_succ i.isLt)
    rw [finSum, b, ← fsmap Neg.neg (fun a b : M => neg_add a b) (fun i => f i.castSucc (Fin.last n))]
    have e (j : Fin (n+1)) := finSum.eq_2 n (f j.castSucc)
    simp only [e]
    rw [fsadd (fun j : Fin (n+1) => finSum (fun i : Fin n => f j.castSucc i.castSucc))
      (fun j => f j.castSucc (Fin.last n)), a, zero_add, add_neg_cancel]

variable {B : DeltaSet} (L : LocalSystem B) {k : ℕ}

lemma edges (x : B.simplex (k+2)) :
    (∀ i : Fin (k+1), leadEdge B (B.face i.succ.succ x) = leadEdge B x) ∧
    (∀ m, L.transport (leadEdge B x) (L.transport (leadEdge B (B.face 0 x)) m) =
      L.transport (leadEdge B (B.face (0 : Fin (k+2)).succ x)) m) := by
  induction k with
  | zero =>
    constructor
    · intro i
      have : i = 0 := Fin.ext (by omega)
      subst i
      rfl
    · exact L.transport_cocycle x
  | succ k ih =>
    have e (i : Fin (k+3)) :
        leadEdge B (B.face i.castSucc x) =
        leadEdge B (B.face i (B.face (Fin.last (k+3)) x)) := by
      rw [leadEdge, ← B.face_face i (Fin.last (k+2)) (Nat.le_of_lt_succ i.isLt)]
      rfl
    obtain ⟨a,b⟩ := ih (B.face (Fin.last (k+3)) x)
    constructor
    · intro i
      induction i using Fin.lastCases with
      | last => rfl
      | cast i => exact (e i.succ.succ).trans (a i)
    · intro m
      specialize b m
      rw [← e, ← e] at b
      exact b

local instance grp {D : DeltaSet} (P : LocalSystem D) : AddCommGroup P.Fiber := P.instGroup

def coeff (x : B.simplex (k+1)) (i : Fin (k+2)) (m : L.Fiber) :=
  altSign i.val (if i.val = 0 then L.transport (leadEdge B x) m else m)

lemma ca (x : B.simplex (k+1)) (i : Fin (k+2)) (a b : L.Fiber) :
    coeff L x i (a+b) = coeff L x i a + coeff L x i b := by
  unfold coeff altSign
  split <;> split <;> simp only [L.transport_add, neg_add]

lemma expand (x : B.simplex (k+1)) (m : Fin (k+2) → L.Fiber) :
    faceBoundarySum L x m = finSum (fun i => coeff L x i (m i)) := by
  rw [first]
  rfl

lemma cn (x : B.simplex (k+1)) (i : Fin (k+2)) (a : L.Fiber) :
    coeff L x i (-a) = -coeff L x i a := by
  have z := ca L x i 0 0
  rw [zero_add] at z
  have hz : coeff L x i 0 = 0 := add_left_cancel (z.symm.trans (add_zero _).symm)
  have h := ca L x i (-a) a
  rw [neg_add_cancel, hz] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma pair (x : B.simplex (k+2)) (i j : Fin (k+2)) (h : i.val ≤ j.val) (m : L.Fiber) :
    coeff L x j.succ (coeff L (B.face j.succ x) i m) =
    -coeff L x i.castSucc (coeff L (B.face i.castSucc x) j m) := by
  induction j using Fin.cases with
  | zero =>
    have : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero h)
    subst i
    exact congrArg Neg.neg ((edges L x).2 m).symm
  | succ j =>
    have e : coeff L (B.face j.succ.succ x) i m = coeff L x i.castSucc m := by
      unfold coeff
      rw [(edges L x).1]
      rfl
    rw [e]
    have s {t : ℕ} (y : B.simplex (t+1)) (r : Fin (t+1)) (v : L.Fiber) :
        coeff L y r.succ v = altSign (r.val+1) v := by
      simp only [coeff, Fin.val_succ, Nat.succ_ne_zero, if_false]
    rw [s, s]
    simp only [Fin.val_succ, altSign]
    split <;> split <;> first | rfl | omega | rw [cn, neg_neg]

lemma square (c : B.simplex k → L.Fiber) (x : B.simplex (k+2)) :
    coboundary L (coboundary L c) x = 0 := by
  simp only [coboundary, expand, fsmap _ (ca L _ _)]
  apply cancel
  intro i j hij
  rw [B.face_face i j hij]
  exact pair L x i j hij _

lemma fsub (x : B.simplex (k+1)) (a b : Fin (k+2) → L.Fiber) :
    faceBoundarySum L x (fun i => a i - b i) =
      faceBoundarySum L x a - faceBoundarySum L x b := by
  simp only [expand, sub_eq_add_neg, ca, cn]
  rw [fsadd (fun i => coeff L x i (a i)) (fun i => -coeff L x i (b i)),
    fsmap Neg.neg (fun u v : L.Fiber => neg_add u v)]

lemma fill (E : TwistedFibration B L k) (x : B.simplex (k+1)) :
    Nonempty (TotalSimplexQ1 E x) := by
  refine ⟨⟨fun i => if i.val = 1 then -E.twist.val x else 0, ?_⟩⟩
  have z : L.transport (leadEdge B x) 0 = 0 := by
    have h := L.transport_add (leadEdge B x) 0 0
    rw [zero_add] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have fz (n : ℕ) : finSum (fun _ : Fin n => (0 : L.Fiber)) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [finSum, ih, add_zero]
  unfold faceBoundarySum
  rw [first]
  simp [Fin.val_succ, altSign, z, fz]

lemma pushSum {P : LocalSystem B} (p : LocalSystemHom P L)
    (x : B.simplex (k+1)) (a : Fin (k+2) → P.Fiber) :
    p.toFun (faceBoundarySum P x a) = faceBoundarySum L x (fun i => p.toFun (a i)) := by
  have neg (v : P.Fiber) : p.toFun (-v) = -p.toFun v := by
    have z := p.map_add 0 0
    rw [zero_add] at z
    have hz : p.toFun 0 = 0 := add_left_cancel (z.symm.trans (add_zero _).symm)
    have h := p.map_add (-v) v
    rw [neg_add_cancel, hz] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  rw [expand, expand, fsmap _ p.map_add]
  apply congrArg finSum
  funext i
  unfold coeff altSign
  split <;> split <;> simp only [neg, p.equivariant]

lemma extension (E : TwistedFibration B L k) :
    Nonempty (SectionQ1 E) ↔ primaryObstruction E = zeroCohomology L k := by
  unfold primaryObstruction zeroCohomology
  constructor
  · rintro ⟨s⟩
    apply Quotient.sound
    refine ⟨s.sec, fun x => ?_⟩
    change E.twist.val x - 0 = coboundary L s.sec x
    rw [sub_zero, ← (s.lift x).filling, show (s.lift x).faces = _ from funext (s.lift_face x)]
    rfl
  · intro h
    obtain ⟨d,hd⟩ := Quotient.exact h
    refine ⟨⟨d, fun x => ⟨fun i => d (B.face i x), ?_⟩, fun _ _ => rfl⟩⟩
    specialize hd x
    change E.twist.val x - 0 = coboundary L d x at hd
    rw [sub_zero] at hd
    exact hd.symm

variable {D : DeltaSet} {P : LocalSystem D} {L} {g : DeltaMap D B}
  {F : TwistedFibration D P k} {E : TwistedFibration B L k}

lemma pullSum (x : D.simplex (k+1)) (a : Fin (k+2) → L.Fiber) :
    faceBoundarySum (pullbackLocalSystem g L) x a = faceBoundarySum L (g.map x) a := by
  have hedge : ∀ {m : Nat} (y : D.simplex (m + 1)),
      g.map (leadEdge D y) = leadEdge B (g.map y) := by
    intro m
    induction m with
    | zero => intro y; rfl
    | succ m ih =>
      intro y
      simp only [leadEdge, ih (D.face (Fin.last (m + 2)) y), g.map_face]
  unfold faceBoundarySum
  simp only [pullbackLocalSystem, hedge]
  rfl

lemma natural (f : FiberPreservingMap F E g) :
    pullbackCohom g L (primaryObstruction E) =
      pushforwardCohom f.fiberHom (primaryObstruction F) := by
  change Quotient.mk (cohomSetoid (pullbackLocalSystem g L) k) (pullbackCocycle g L E.twist) =
    Quotient.mk _ (pushforwardCocycle f.fiberHom F.twist)
  apply Quotient.sound
  refine ⟨fun a => f.mapQ a 0, fun x => ?_⟩
  obtain ⟨u⟩ := fill P F x
  change @HSub.hSub _ _ _ (@instHSub _ (pullbackLocalSystem g L).instGroup.toSub) (E.twist.val (g.map x)) (f.fiberHom.toFun (F.twist.val x)) =
    faceBoundarySum (pullbackLocalSystem g L) x (fun i => f.mapQ (D.face i x) 0)
  rw [← u.filling, pushSum, ← (f.mapQ1 x u).filling,
    ← pullSum (g := g) x]
  refine (fsub (pullbackLocalSystem g L) x (f.mapQ1 x u).faces (fun i => f.fiberHom.toFun (u.faces i))).symm.trans ?_
  apply congrArg (faceBoundarySum (pullbackLocalSystem g L) x)
  funext i
  change @HSub.hSub _ _ _ (@instHSub _ L.instGroup.toSub) ((f.mapQ1 x u).faces i) (f.fiberHom.toFun (u.faces i)) = _
  rw [f.face_comm]
  exact (congrArg (fun v : L.Fiber => f.mapQ (D.face i x) (u.faces i) - v)
    (f.fiber_equivariant (D.face i x) (u.faces i)).symm).trans (sub_sub_cancel _ _)

lemma kill (f : FiberPreservingMap F E g) (h : Nonempty (SectionQ1 F)) :
    pullbackCohom g L (primaryObstruction E) = zeroCohomology (pullbackLocalSystem g L) k := by
  apply (extension _ (pullbackFibration g E)).mp
  obtain ⟨s⟩ := h
  refine ⟨⟨fun a => f.mapQ a (s.sec a), fun x =>
    ⟨(f.mapQ1 x (s.lift x)).faces, ?_⟩, ?_⟩⟩
  · rw [pullSum]
    exact (f.mapQ1 x (s.lift x)).filling
  · intro x i
    exact (f.face_comm x (s.lift x) i).trans (congrArg _ (s.lift_face x i))

end OMA.Aux_mo_245559
open OMA.Aux_mo_245559

theorem OMA.solution : type_of% @OMA.S_mo_245559.main := by
  refine ⟨fun _ L _ => square L, ?_, fun _ L _ => extension L,
    fun _ _ _ _ _ _ _ _ f => natural f, fun _ _ _ _ _ _ f => natural f,
    fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ f => kill f, ?_⟩
  · intro B L q E hs s t
    let := L.instGroup
    have ind (u : SectionQ E) :
        Quotient.mk (cohomSetoid L q) (obstructionCocycle E u hs) = primaryObstruction E := by
      symm
      unfold primaryObstruction
      apply Quotient.sound
      refine ⟨u.sec, fun x => ?_⟩
      exact sub_sub_cancel _ _
    refine ⟨?_, ind s, ind _⟩
    intro x
    change E.twist.val x - coboundary L t.sec x - (E.twist.val x - coboundary L s.sec x) =
      coboundary L (fun a => s.sec a - t.sec a) x
    rw [sub_sub_sub_cancel_left]
    exact (fsub L x (fun i => s.sec (B.face i x)) (fun i => t.sec (B.face i x))).symm
  · intro B P L q F E f h
    exact (extension L E).mpr (kill f h)
