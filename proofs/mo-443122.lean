import OMAStatements.S_mo_443122
import Mathlib

-- Problem: mo-443122
-- Upstream: https://mathoverflow.net/questions/443122
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_443122
open OMA.S_mo_443122 FreeAbelianGroup

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

lemma extQ {p q : QuadMap A B} (h : ∀ x, p.toFun x = q.toFun x) : p = q := by
  cases p
  cases q
  exact QuadMap.mk.injEq .. |>.mpr (funext h)

def forward : (WhiteheadGamma A →+ B) →+ QuadMap A B where
  toFun f :=
    { toFun := fun x => f (whiteheadMk x)
      map_neg' := by
        intro x
        have h : of (-x) - of x ∈ whiteheadRel A :=
          AddSubgroup.subset_closure (Or.inl ⟨x, rfl⟩)
        have t : (f.comp (QuotientAddGroup.mk' (whiteheadRel A))) (of (-x) - of x) = 0 := by
          rw [AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
            (QuotientAddGroup.eq_zero_iff _).mpr h, map_zero]
        rw [map_sub] at t
        exact sub_eq_zero.mp t
      cross_add_left' := by
        intro x y z
        have h : of (x+y+z) - of (x+y) - of (x+z) - of (y+z) + of x + of y + of z ∈
            whiteheadRel A := AddSubgroup.subset_closure (Or.inr ⟨x,y,z,rfl⟩)
        have t := congrArg f ((QuotientAddGroup.eq_zero_iff _).mpr h)
        rw [map_zero] at t
        simp only [whiteheadMk, ← QuotientAddGroup.mk'_apply, map_add, map_sub] at t ⊢
        linear_combination (norm := abel) t }
  map_zero' := by apply extQ; intro x; rfl
  map_add' := by intros; apply extQ; intro x; rfl

lemma bij : Function.Bijective (forward (A := A) (B := B)) := by
  constructor
  · intro f g h
    have e : f.comp (QuotientAddGroup.mk' (whiteheadRel A)) =
        g.comp (QuotientAddGroup.mk' (whiteheadRel A)) := by
      ext x
      exact congrArg (fun q : QuadMap A B => q.toFun x) h
    apply AddMonoidHom.ext
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H z => exact DFunLike.congr_fun e z
  · intro q
    have h : whiteheadRel A ≤ (lift q.toFun).ker := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ (⟨x,rfl⟩ | ⟨x,y,z,rfl⟩)
      · simp [q.map_neg']
      · simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_add, map_sub, lift_apply_of]
        linear_combination (norm := abel) q.cross_add_left' x y z
    refine ⟨QuotientAddGroup.lift _ _ h, extQ fun x => ?_⟩
    exact lift_apply_of q.toFun x

lemma cross (u : AbelianThreeCocycle A B) (x y : A) :
    u.c (x+y) (x+y) - u.c x x - u.c y y = u.c x y + u.c y x := by
  have t := u.cocycle x y x y
  rw [add_comm y x] at t
  linear_combination (norm := abel) u.hex₁ x y (x+y) - u.hex₂ x x y - u.hex₂ y x y + t

lemma symadd (u : AbelianThreeCocycle A B) (x y z : A) :
    u.c (x+y) z + u.c z (x+y) = (u.c x z + u.c z x) + (u.c y z + u.c z y) := by
  linear_combination (norm := abel) u.hex₁ x y z - u.hex₂ z x y

def diag : AbelianThreeCocycle A B →+ QuadMap A B where
  toFun u :=
    { toFun := fun x => u.c x x
      map_neg' := by
        intro x
        have a := symadd u 0 0 x
        have b := symadd u x (-x) x
        have d := cross u x (-x)
        have e := cross u 0 0
        simp only [add_neg_cancel, zero_add] at a b d e
        have z := symadd u 0 0 0
        simp only [zero_add] at z
        linear_combination (norm := abel) b + a - d - e + z
      cross_add_left' := by
        intro x y z
        rw [cross, cross, cross, symadd] }
  map_zero' := by apply extQ; intro x; rfl
  map_add' := by intros; apply extQ; intro x; rfl

lemma kills : AbelianThreeCoboundary A B ≤ (diag (A := A) (B := B)).ker := by
  rintro _ ⟨f,rfl⟩
  apply extQ
  intro x
  exact sub_self (f x x)

def pol (q : QuadMap A B) (x y : A) := q.toFun (x+y) - q.toFun x - q.toFun y

lemma sym (q : QuadMap A B) (x y : A) : pol q x y = pol q y x := by
  unfold pol
  rw [add_comm x y]
  abel

def row (q : QuadMap A B) (y : A) : A →+ B :=
  AddMonoidHom.mk' (fun x => pol q x y) (fun x z => q.cross_add_left' x z y)

lemma qzero (q : QuadMap A B) : q.toFun 0 = 0 := by
  have t := map_zero (row q 0)
  change q.toFun (0+0) - q.toFun 0 - q.toFun 0 = 0 at t
  simpa using t

lemma twice (q : QuadMap A B) (x : A) : pol q x x = q.toFun x + q.toFun x := by
  have t := map_neg (row q x) x
  change pol q (-x) x = -pol q x x at t
  unfold pol at *
  rw [neg_add_cancel, qzero, q.map_neg'] at t
  linear_combination (norm := abel) t

variable {I : Type*}

lemma extend (q : QuadMap (FreeAbelianGroup I) B)
    (c : FreeAbelianGroup I →+ FreeAbelianGroup I →+ B) (y : FreeAbelianGroup I)
    (h : ∀ i : I, pol q (of i) y = c (of i) y + c y (of i)) (x : FreeAbelianGroup I) :
    pol q x y = c x y + c y x := by
  have e : row q y = c.flip y + c y := by
    ext i
    exact h i
  exact DFunLike.congr_fun e x

lemma realize (q : QuadMap (FreeAbelianGroup I) B) :
    ∃ z : AbelianThreeCocycle (FreeAbelianGroup I) B, ∀ x, z.c x x = q.toFun x := by
  let : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  let m := fun i j : I => if i = j then q.toFun (of i)
    else if i < j then pol q (of i) (of j) else 0
  let c : FreeAbelianGroup I →+ FreeAbelianGroup I →+ B := lift fun i => lift (m i)
  have gen (i j : I) : c (of i) (of j) = m i j := by simp [c]
  have base (i j : I) : pol q (of i) (of j) = c (of i) (of j) + c (of j) (of i) := by
    rw [gen, gen]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [m,h.ne,h.ne',h,h.not_gt]
    · simp [m,twice]
    · rw [sym]
      simp [m,h.ne,h.ne',h,h.not_gt]
  have allpairs (x y : FreeAbelianGroup I) : pol q x y = c x y + c y x := by
    apply extend q c y _ x
    intro i
    rw [sym, add_comm]
    exact extend q c (of i) (fun j => base j i) y
  refine ⟨{ h := fun _ _ _ => 0
            c := fun x y => c x y
            cocycle := by intros; simp
            hex₁ := by intros; simp
            hex₂ := by intros; simp }, ?_⟩
  intro x
  change c x x = q.toFun x
  induction x using FreeAbelianGroup.induction_on with
  | zero => simp [qzero]
  | of i => simp [gen,m]
  | neg i ih => simp [q.map_neg', ih]
  | add x y hx hy =>
    simp only [map_add, AddMonoidHom.add_apply, hx, hy]
    have t := allpairs x y
    unfold pol at t
    linear_combination (norm := abel) -t

end OMA.Aux_mo_443122

open OMA.S_mo_443122 OMA.Aux_mo_443122 in
theorem OMA.solution : type_of% @OMA.S_mo_443122.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B _ _
    exact ⟨AddEquiv.ofBijective forward bij, fun _ _ => rfl⟩
  · intro A B _ _
    exact ⟨QuotientAddGroup.lift _ diag kills, fun _ _ => rfl, cross⟩
  · intro I B _ q
    exact realize q
