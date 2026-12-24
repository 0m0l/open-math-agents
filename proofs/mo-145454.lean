import OMAStatements.S_mo_145454
import Mathlib

-- Credit: @pankajarm

namespace OMA.X145

open OMA.S_mo_145454

section Infra

variable {α : Type*} {R : FormalSum α → FormalSum α → Prop}

def xmk (R : FormalSum α → FormalSum α → Prop) (l : FormalSum α) : PresGroup R := Quot.mk _ l

theorem xmk_append (l m : FormalSum α) :
    xmk R (l ++ m) = PresGroup.add (xmk R l) (xmk R m) := rfl

theorem xmk_cons (a : Bool × α) (m : FormalSum α) :
    xmk R (a :: m) = PresGroup.add (xmk R [a]) (xmk R m) := rfl

theorem xadd_assoc (x y z : PresGroup R) :
    PresGroup.add (PresGroup.add x y) z = PresGroup.add x (PresGroup.add y z) := by
  induction x using Quot.ind; induction y using Quot.ind; induction z using Quot.ind
  exact congrArg (Quot.mk _) (List.append_assoc _ _ _)

theorem xadd_comm (x y : PresGroup R) : PresGroup.add x y = PresGroup.add y x := by
  induction x using Quot.ind; induction y using Quot.ind
  exact Quot.sound (RelClosure.add_comm _ _)

theorem xzero_add (x : PresGroup R) : PresGroup.add PresGroup.zero x = x := by
  induction x using Quot.ind; rfl

theorem xadd_zero (x : PresGroup R) : PresGroup.add x PresGroup.zero = x := by
  induction x using Quot.ind
  exact congrArg (Quot.mk _) (List.append_nil _)

def xflip (l : FormalSum α) : FormalSum α := l.map (fun p => (!p.1, p.2))

theorem xflip_cancel (l : FormalSum α) :
    PresGroup.add (xmk R (xflip l)) (xmk R l) = PresGroup.zero := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have h1 : xmk R (xflip (a :: t)) = PresGroup.add (xmk R [(!a.1, a.2)]) (xmk R (xflip t)) := rfl
    have h2 : PresGroup.add (xmk R [(!a.1, a.2)]) (xmk R [a]) = (PresGroup.zero : PresGroup R) := by
      obtain ⟨b, x⟩ := a
      cases b
      · exact Quot.sound (RelClosure.add_neg x)
      · exact Quot.sound (RelClosure.trans (RelClosure.add_comm _ _) (RelClosure.add_neg x))
    rw [h1, xmk_cons a t]
    calc PresGroup.add (PresGroup.add (xmk R [(!a.1, a.2)]) (xmk R (xflip t)))
          (PresGroup.add (xmk R [a]) (xmk R t))
        = PresGroup.add (PresGroup.add (xmk R [(!a.1, a.2)]) (xmk R [a]))
            (PresGroup.add (xmk R (xflip t)) (xmk R t)) := by
          rw [xadd_assoc, xadd_assoc]; congr 1
          rw [← xadd_assoc, ← xadd_assoc, xadd_comm (xmk R (xflip t)) (xmk R [a])]
      _ = PresGroup.zero := by rw [h2, ih]; rfl

theorem xflip_wd {x y : FormalSum α} (h : RelClosure R x y) :
    xmk R (xflip x) = xmk R (xflip y) := by
  have hx := xflip_cancel (R := R) x
  have hy := xflip_cancel (R := R) y
  have e : xmk R x = xmk R y := Quot.sound h
  calc xmk R (xflip x) = PresGroup.add (xmk R (xflip x)) PresGroup.zero := (xadd_zero _).symm
    _ = PresGroup.add (xmk R (xflip x)) (PresGroup.add (xmk R y) (xmk R (xflip y))) := by
        rw [xadd_comm (xmk R y), hy]
    _ = PresGroup.add (PresGroup.add (xmk R (xflip x)) (xmk R x)) (xmk R (xflip y)) := by
        rw [xadd_assoc, e]
    _ = xmk R (xflip y) := by rw [hx, xzero_add]

def xneg (x : PresGroup R) : PresGroup R :=
  Quot.lift (fun l => xmk R (xflip l)) (fun _ _ h => xflip_wd h) x

instance xinstZ : Zero (PresGroup R) := ⟨PresGroup.zero⟩
instance xinstA : Add (PresGroup R) := ⟨PresGroup.add⟩
instance xinstN : Neg (PresGroup R) := ⟨xneg⟩

instance xinst : AddCommGroup (PresGroup R) where
  add_assoc := xadd_assoc
  zero_add := xzero_add
  add_zero := xadd_zero
  add_comm := xadd_comm
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel x := by
    induction x using Quot.ind
    exact xflip_cancel _

theorem xadd_def (x y : PresGroup R) : x + y = PresGroup.add x y := rfl
theorem xzero_def : (0 : PresGroup R) = PresGroup.zero := rfl

theorem xmk_cons' (a : Bool × α) (m : FormalSum α) :
    xmk R (a :: m) = xmk R [a] + xmk R m := rfl

theorem xmk_true (x : α) : xmk R [(true, x)] = PresGroup.of x := rfl

theorem xmk_false (x : α) : xmk R [(false, x)] = -(PresGroup.of x : PresGroup R) := rfl

theorem xmk_nil : xmk R [] = (0 : PresGroup R) := rfl

/-- Extensionality for homomorphisms out of a presented group. -/
theorem xext {A : Type*} [AddCommGroup A] (f g : PresGroup R →+ A)
    (h : ∀ x : α, f (PresGroup.of x) = g (PresGroup.of x)) : f = g := by
  ext y
  induction y using Quot.ind with
  | mk l =>
    show f (xmk R l) = g (xmk R l)
    induction l with
    | nil => rw [xmk_nil, map_zero, map_zero]
    | cons a t ih =>
      rw [xmk_cons', map_add, map_add, ih]
      obtain ⟨b, x⟩ := a
      cases b
      · rw [xmk_false, map_neg, map_neg, h]
      · rw [xmk_true, h]

def xev {A : Type*} [AddCommGroup A] (F : α → A) (l : FormalSum α) : A :=
  (l.map (fun p => if p.1 then F p.2 else -F p.2)).sum

theorem xev_append {A : Type*} [AddCommGroup A] (F : α → A) (l m : FormalSum α) :
    xev F (l ++ m) = xev F l + xev F m := by
  simp [xev, List.map_append, List.sum_append]

theorem xev_wd {A : Type*} [AddCommGroup A] (F : α → A)
    (hR : ∀ x y, R x y → xev F x = xev F y) {x y : FormalSum α} (h : RelClosure R x y) :
    xev F x = xev F y := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | rel h => exact hR _ _ h
  | add_congr _ _ ih1 ih2 => rw [xev_append, xev_append, ih1, ih2]
  | add_comm x y => rw [xev_append, xev_append, add_comm]
  | add_neg x => simp [xev]

def xlift {A : Type*} [AddCommGroup A] (F : α → A)
    (hR : ∀ x y, R x y → xev F x = xev F y) : PresGroup R →+ A where
  toFun := Quot.lift (xev F) (fun _ _ h => xev_wd F hR h)
  map_zero' := rfl
  map_add' x y := by
    induction x using Quot.ind; induction y using Quot.ind
    exact xev_append F _ _

theorem xlift_of {A : Type*} [AddCommGroup A] (F : α → A)
    (hR : ∀ x y, R x y → xev F x = xev F y) (x : α) :
    xlift F hR (PresGroup.of x) = F x := by
  show xev F [(true, x)] = F x
  simp [xev]

theorem xlift_mk {A : Type*} [AddCommGroup A] (F : α → A)
    (hR : ∀ x y, R x y → xev F x = xev F y) (l : FormalSum α) :
    xlift F hR (xmk R l) = xev F l := rfl

theorem xev_hom {A : Type*} [AddCommGroup A] (f : PresGroup R →+ A) (l : FormalSum α) :
    xev (fun x => f (PresGroup.of x)) l = f (xmk R l) := by
  induction l with
  | nil => simp [xev, xmk_nil]
  | cons a t ih =>
    rw [xmk_cons', map_add, ← ih]
    obtain ⟨b, x⟩ := a
    cases b
    · rw [xmk_false, map_neg]; simp [xev]
    · rw [xmk_true]; simp [xev]

theorem xev_single {A : Type*} [AddCommGroup A] (F : α → A) (x : α) :
    xev F [(true, x)] = F x := by simp [xev]

def xhom {A : Type*} [AddCommGroup A] (f : PresGroup R → A) (hf : IsPresHom f) :
    PresGroup R →+ A := AddMonoidHom.mk' f hf.2

theorem xhom_isPres {A : Type*} [AddCommGroup A] (f : PresGroup R →+ A) :
    IsPresHom (⇑f) := ⟨map_zero f, fun x y => map_add f x y⟩

theorem xmap_isPres {β : Type*} {S : FormalSum β → FormalSum β → Prop}
    (f : PresGroup R →+ PresGroup S) : IsPresMap (⇑f) := ⟨map_zero f, fun x y => map_add f x y⟩

/-- Map between presented groups induced by the identity on generators. -/
def xid {S : FormalSum α → FormalSum α → Prop}
    (h : ∀ x y, R x y → xmk S x = xmk S y) : PresGroup R →+ PresGroup S :=
  xlift (fun x => (PresGroup.of x : PresGroup S))
    (fun x y hxy =>
      (xev_hom (AddMonoidHom.id (PresGroup S)) x).trans
        ((h x y hxy).trans (xev_hom (AddMonoidHom.id (PresGroup S)) y).symm))

theorem xid_mk {S : FormalSum α → FormalSum α → Prop}
    (h : ∀ x y, R x y → xmk S x = xmk S y) (l : FormalSum α) : xid h (xmk R l) = xmk S l := by
  rw [xid, xlift_mk]; exact xev_hom (AddMonoidHom.id _) l

theorem xid_of {S : FormalSum α → FormalSum α → Prop}
    (h : ∀ x y, R x y → xmk S x = xmk S y) (x : α) :
    xid h (PresGroup.of x) = PresGroup.of x := xid_mk h [(true, x)]

theorem xid_surj {S : FormalSum α → FormalSum α → Prop}
    (h : ∀ x y, R x y → xmk S x = xmk S y) : Function.Surjective (xid h) := by
  intro y; induction y using Quot.ind with
  | mk l => exact ⟨xmk R l, xid_mk h l⟩

end Infra

end OMA.X145

namespace OMA.X145

open OMA.S_mo_145454

theorem x_part1A : ∀ (P A : Type*) [AddCommGroup A] (S : PolytopeSystem P) (φ : P → A),
      IsValuation S φ →
      ∃! f : EGroup S → A, IsPresHom f ∧ ∀ x : P, f (PresGroup.of x) = φ x := by
  intro P A _ S φ hv
  have hR : ∀ x y, ValuationRel S x y → xev φ x = xev φ y := by
    intro x y h
    cases h with
    | cong h => simp [xev, hv.2.1 _ _ h]
    | incl_excl h1 h2 => simp [xev, hv.2.2 _ _ _ _ h1 h2]; abel
    | empty => simp [xev, hv.1]
  refine ⟨xlift φ hR, ⟨xhom_isPres _, xlift_of φ hR⟩, ?_⟩
  rintro g ⟨hg, hgen⟩
  have := xext (xhom g hg) (xlift φ hR) (fun x => by
    rw [xlift_of]; exact hgen x)
  exact funext fun y => DFunLike.congr_fun this y

theorem x_part1B : ∀ (P A : Type*) [AddCommGroup A] (S : PolytopeSystem P) (Lower : P → Prop),
      ∃ π : EGroup S → PGroup S Lower,
        IsPresMap π ∧
        (∀ x : P, π (PresGroup.of x) = PresGroup.of x) ∧
        (∀ f : EGroup S → A, IsPresHom f →
          ((∀ x : P, Lower x → f (PresGroup.of x) = 0) ↔
           ∃! g : PGroup S Lower → A, IsPresHom g ∧ ∀ y : EGroup S, g (π y) = f y)) := by
  intro P A _ S Lower
  have hπ : ∀ x y, ValuationRel S x y → xmk (ScissorsRel S Lower) x = xmk _ y :=
    fun x y h => Quot.sound (RelClosure.rel (ScissorsRel.base h))
  refine ⟨xid hπ, xmap_isPres _, xid_of hπ, ?_⟩
  intro f hf
  constructor
  · intro hL
    have hR : ∀ x y, ScissorsRel S Lower x y →
        xev (fun p => f (PresGroup.of p)) x = xev (fun p => f (PresGroup.of p)) y := by
      intro x y h
      cases h with
      | base h =>
        exact (xev_hom (xhom f hf) x).trans
          ((congrArg f (Quot.sound (RelClosure.rel h))).trans (xev_hom (xhom f hf) y).symm)
      | lower h => simp [xev, hL _ h]
    have hcomp : (xlift _ hR).comp (xid hπ) = xhom f hf := xext _ _ (fun x => by
      rw [AddMonoidHom.comp_apply, xid_of, xlift_of]; rfl)
    refine ⟨xlift _ hR, ⟨xhom_isPres _, fun y => DFunLike.congr_fun hcomp y⟩, ?_⟩
    rintro g' ⟨hg', hg'π⟩
    have : xhom g' hg' = xlift _ hR := xext _ _ (fun x => by
      show g' (PresGroup.of x) = _
      rw [xlift_of, ← hg'π, xid_of])
    exact funext fun y => DFunLike.congr_fun this y
  · rintro ⟨g, ⟨hg, hgπ⟩, _⟩ x hx
    rw [← hgπ, xid_of]
    have : (PresGroup.of x : PGroup S Lower) = PresGroup.zero :=
      Quot.sound (RelClosure.rel (ScissorsRel.lower hx))
    rw [this]; exact hg.1

section Boxes

variable {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]

theorem x_perm {n : ℕ} (b : Box K n) (σ : Equiv.Perm (Fin n)) :
    (PresGroup.of (b ∘ σ) : EBox K n) = PresGroup.of b :=
  Quot.sound (RelClosure.rel (BoxRel.perm b σ))

theorem x_cut {n : ℕ} (b : Box K n) (i : Fin n) (a c : {x : K // 0 ≤ x}) :
    (PresGroup.of (Function.update b i ⟨a.1 + c.1, add_nonneg a.2 c.2⟩) : EBox K n) =
      PresGroup.of (Function.update b i a) + PresGroup.of (Function.update b i c)
        - PresGroup.of (Function.update b i ⟨0, le_rfl⟩) := by
  have h : (PresGroup.of (Function.update b i ⟨a.1 + c.1, add_nonneg a.2 c.2⟩) : EBox K n) =
      PresGroup.of (Function.update b i a) + (PresGroup.of (Function.update b i c) +
        (-PresGroup.of (Function.update b i ⟨0, le_rfl⟩) + 0)) :=
    Quot.sound (RelClosure.rel (BoxRel.cut b i a c))
  rw [h]; abel

theorem x_permP {n : ℕ} (b : Box K n) (σ : Equiv.Perm (Fin n)) :
    (PresGroup.of (b ∘ σ) : PBox K n) = PresGroup.of b :=
  Quot.sound (RelClosure.rel (BoxScissorsRel.base (BoxRel.perm b σ)))

theorem x_cutP {n : ℕ} (b : Box K n) (i : Fin n) (a c : {x : K // 0 ≤ x}) :
    (PresGroup.of (Function.update b i ⟨a.1 + c.1, add_nonneg a.2 c.2⟩) : PBox K n) =
      PresGroup.of (Function.update b i a) + PresGroup.of (Function.update b i c)
        - PresGroup.of (Function.update b i ⟨0, le_rfl⟩) := by
  have h : (PresGroup.of (Function.update b i ⟨a.1 + c.1, add_nonneg a.2 c.2⟩) : PBox K n) =
      PresGroup.of (Function.update b i a) + (PresGroup.of (Function.update b i c) +
        (-PresGroup.of (Function.update b i ⟨0, le_rfl⟩) + 0)) :=
    Quot.sound (RelClosure.rel (BoxScissorsRel.base (BoxRel.cut b i a c)))
  rw [h]; abel

theorem x_degenP {n : ℕ} (b : Box K n) (hb : b.IsDegenerate) :
    (PresGroup.of b : PBox K n) = 0 :=
  Quot.sound (RelClosure.rel (BoxScissorsRel.degen hb))

/-- The projection `E_n → P_n`. -/
def xpi (n : ℕ) : EBox K n →+ PBox K n :=
  xid (fun x y h => Quot.sound (RelClosure.rel (BoxScissorsRel.base h)))

theorem xpi_of {n : ℕ} (b : Box K n) : xpi n (PresGroup.of b) = PresGroup.of b := xid_of _ b

/-- Lifting a function on boxes respecting permutations and cuts to `E_n`. -/
def xboxLift {A : Type*} [AddCommGroup A] {n : ℕ} (F : Box K n → A)
    (hp : ∀ b (σ : Equiv.Perm (Fin n)), F (b ∘ σ) = F b)
    (hc : ∀ b i a c, F (Function.update b i ⟨a.1 + c.1, add_nonneg a.2 c.2⟩) =
      F (Function.update b i a) + F (Function.update b i c)
        - F (Function.update b i ⟨0, le_rfl⟩)) : EBox K n →+ A :=
  xlift F (fun x y h => by
    cases h with
    | perm b σ => simp [xev, hp]
    | cut b i a c => simp [xev, hc]; abel)

theorem xboxLift_of {A : Type*} [AddCommGroup A] {n : ℕ} (F : Box K n → A) hp hc (b : Box K n) :
    xboxLift (A := A) F hp hc (PresGroup.of b) = F b := xlift_of _ _ b

def xboxLiftP {A : Type*} [AddCommGroup A] {n : ℕ} (F : Box K n → A)
    (hp : ∀ b (σ : Equiv.Perm (Fin n)), F (b ∘ σ) = F b)
    (hc : ∀ b i a c, F (Function.update b i ⟨a.1 + c.1, add_nonneg a.2 c.2⟩) =
      F (Function.update b i a) + F (Function.update b i c)
        - F (Function.update b i ⟨0, le_rfl⟩))
    (hd : ∀ b : Box K n, b.IsDegenerate → F b = 0) : PBox K n →+ A :=
  xlift F (fun x y h => by
    cases h with
    | base h =>
      cases h with
      | perm b σ => simp [xev, hp]
      | cut b i a c => simp [xev, hc]; abel
    | degen h => simp [xev, hd _ h])

theorem xboxLiftP_of {A : Type*} [AddCommGroup A] {n : ℕ} (F : Box K n → A) hp hc hd
    (b : Box K n) : xboxLiftP (A := A) F hp hc hd (PresGroup.of b) = F b := xlift_of _ _ b

theorem x_part2A : ∃ χ : EBox K 0 → ℤ,
        IsPresHom χ ∧ Function.Bijective χ ∧
        ∀ b : Box K 0, χ (PresGroup.of b) = 1 := by
  let χ : EBox K 0 →+ ℤ := xboxLift (fun _ => (1 : ℤ)) (fun _ _ => rfl)
    (fun _ i => i.elim0)
  let b0 : Box K 0 := fun i => i.elim0
  let ψ : ℤ →+ EBox K 0 := zmultiplesHom _ (PresGroup.of b0)
  have h1 : ψ.comp χ = AddMonoidHom.id _ := xext _ _ (fun b => by
    have : b = b0 := funext fun i => i.elim0
    subst this
    simp [ψ, χ, xboxLift_of])
  have h2 : ∀ k, χ (ψ k) = k := fun k => by
    simp [ψ, χ, xboxLift_of]
  refine ⟨χ, xhom_isPres χ, ?_, fun b => xboxLift_of _ _ _ b⟩
  refine Function.bijective_iff_has_inverse.mpr ⟨ψ, fun x => ?_, h2⟩
  exact DFunLike.congr_fun h1 x

end Boxes

end OMA.X145

namespace OMA.X145

open OMA.S_mo_145454

section Dim1

variable {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]

def xbx (t : {x : K // 0 ≤ x}) : Box K 1 := fun _ => t

theorem xbx_eq (b : Box K 1) : b = xbx (b 0) := funext fun i => by
  rw [Subsingleton.elim i 0]; rfl

theorem xupd1 (b : Box K 1) (i : Fin 1) (v : {x : K // 0 ≤ x}) :
    Function.update b i v = xbx v := funext fun j => by
  rw [Subsingleton.elim j i]; simp [xbx]

def xz : {x : K // 0 ≤ x} := ⟨0, le_rfl⟩

def xPhi : EBox K 1 →+ ℤ × K :=
  xboxLift (fun b => ((1 : ℤ), (b 0).1))
    (fun b σ => by simp [Subsingleton.elim (σ 0) 0])
    (fun b i a c => by
      rw [xupd1, xupd1, xupd1, xupd1]
      ext <;> simp [xbx])

theorem xPhi_of (b : Box K 1) : xPhi (PresGroup.of b) = ((1 : ℤ), (b 0).1) :=
  xboxLift_of _ _ _ b

def xh (t : {x : K // 0 ≤ x}) : EBox K 1 := PresGroup.of (xbx t) - PresGroup.of (xbx xz)

theorem xh_add (a c : {x : K // 0 ≤ x}) :
    xh ⟨a.1 + c.1, add_nonneg a.2 c.2⟩ = xh a + xh c := by
  have := x_cut (xbx xz) 0 a c
  rw [xupd1, xupd1, xupd1, xupd1] at this
  unfold xh; rw [this]; unfold xz; abel

theorem xh_zero : xh (xz : {x : K // 0 ≤ x}) = 0 := sub_self _

theorem xh_congr {a b : {x : K // 0 ≤ x}} (h : a.1 = b.1) : xh a = xh b := by
  rw [Subtype.ext h]

def xpos (t : K) : {x : K // 0 ≤ x} := ⟨max t 0, le_max_right _ _⟩
def xneg' (t : K) : {x : K // 0 ≤ x} := ⟨max (-t) 0, le_max_right _ _⟩

theorem xpos_neg (t : K) : max t 0 - max (-t) 0 = t := by
  rcases le_total t 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

def xg (t : K) : EBox K 1 := xh (xpos t) - xh (xneg' t)

theorem xg_add (t u : K) : xg (t + u) = xg t + xg u := by
  have e : xh (xpos (t + u)) + xh (xneg' t) + xh (xneg' u) =
      xh (xpos t) + xh (xpos u) + xh (xneg' (t + u)) := by
    rw [← xh_add, ← xh_add, ← xh_add, ← xh_add]
    apply xh_congr
    simp only [xpos, xneg']
    have h1 := xpos_neg (t + u); have h2 := xpos_neg t; have h3 := xpos_neg u
    linarith
  unfold xg
  rw [sub_eq_iff_eq_add]
  have : xh (xpos (t + u)) = xh (xpos t) + xh (xpos u) + xh (xneg' (t + u))
      - xh (xneg' t) - xh (xneg' u) := by rw [← e]; abel
  rw [this]; abel

def xG : K →+ EBox K 1 := AddMonoidHom.mk' xg xg_add

def xPsi : ℤ × K →+ EBox K 1 :=
  (zmultiplesHom _ (PresGroup.of (xbx (xz : {x : K // 0 ≤ x})))).coprod xG

theorem xg_nonneg (s : {x : K // 0 ≤ x}) : xg s.1 = xh s := by
  unfold xg
  have h1 : xh (xpos s.1) = xh s := xh_congr (by simp [xpos, max_eq_left s.2])
  have h2 : xh (xneg' s.1) = xh xz := xh_congr (by simp [xneg', xz]; linarith [s.2])
  rw [h1, h2, xh_zero, sub_zero]

theorem xPhi_h (s : {x : K // 0 ≤ x}) : xPhi (xh s) = (0, s.1) := by
  unfold xh; rw [map_sub, xPhi_of, xPhi_of]; ext <;> simp [xbx, xz]

theorem xPhi_g (t : K) : xPhi (xg t) = (0, t) := by
  unfold xg; rw [map_sub, xPhi_h, xPhi_h]
  ext
  · simp
  · simp only [Prod.snd_sub, xpos, xneg']; exact xpos_neg t

theorem xPsi_Phi : xPsi.comp xPhi = AddMonoidHom.id (EBox K 1) := xext _ _ (fun b => by
  rw [AddMonoidHom.comp_apply, xPhi_of]
  simp only [xPsi, AddMonoidHom.coprod_apply, zmultiplesHom_apply, one_smul, AddMonoidHom.id_apply]
  show _ + xg (b 0).1 = _
  rw [xg_nonneg, xh, ← xbx_eq]; abel)

theorem xPhi_Psi (p : ℤ × K) : xPhi (xPsi p) = p := by
  obtain ⟨k, t⟩ := p
  simp only [xPsi, AddMonoidHom.coprod_apply, zmultiplesHom_apply, map_add, map_zsmul]
  show _ + xPhi (xg t) = _
  rw [xPhi_g, xPhi_of]
  ext <;> simp [xbx, xz]

def xLP : PBox K 1 →+ K :=
  xboxLiftP (fun b => (b 0).1)
    (fun b σ => by simp [Subsingleton.elim (σ 0) 0])
    (fun b i a c => by
      rw [xupd1, xupd1, xupd1, xupd1]; simp [xbx])
    (fun b ⟨i, hi⟩ => by rw [Subsingleton.elim i 0] at hi; exact hi)

theorem xLP_of (b : Box K 1) : xLP (PresGroup.of b) = (b 0).1 := xboxLiftP_of _ _ _ _ b

theorem xLP_pi (y : EBox K 1) : xLP (xpi 1 y) = (xPhi y).2 := by
  have : xLP.comp (xpi 1) = (AddMonoidHom.snd ℤ K).comp xPhi := xext _ _ (fun b => by
    simp only [AddMonoidHom.comp_apply, xpi_of, xLP_of, xPhi_of]; rfl)
  exact DFunLike.congr_fun this y

theorem x_part2B : (∃ Φ : EBox K 1 → ℤ × K,
        IsPresHom Φ ∧ Function.Bijective Φ ∧
        ∀ b : Box K 1, Φ (PresGroup.of b) = (1, (b 0).1)) ∧
      (∃ L : PBox K 1 → K,
        IsPresHom L ∧ Function.Bijective L ∧
        ∀ b : Box K 1, L (PresGroup.of b) = (b 0).1) := by
  refine ⟨⟨xPhi, xhom_isPres _, ?_, xPhi_of⟩, ⟨xLP, xhom_isPres _, ?_, xLP_of⟩⟩
  · exact Function.bijective_iff_has_inverse.mpr
      ⟨xPsi, fun y => DFunLike.congr_fun xPsi_Phi y, xPhi_Psi⟩
  · refine Function.bijective_iff_has_inverse.mpr ⟨fun t => xpi 1 (xg t), ?_, ?_⟩
    · have : (xpi 1).comp ((xG (K := K)).comp xLP) = AddMonoidHom.id (PBox K 1) :=
        xext _ _ (fun b => by
        show xpi 1 (xg (xLP (PresGroup.of b))) = PresGroup.of b
        rw [xLP_of, xg_nonneg, xh, map_sub, xpi_of, xpi_of, ← xbx_eq,
          x_degenP (xbx (xz : {x : K // 0 ≤ x})) ⟨0, rfl⟩, sub_zero])
      exact fun y => DFunLike.congr_fun this y
    · intro t
      show xLP (xpi 1 (xg t)) = t
      rw [xLP_pi, xPhi_g]

end Dim1

end OMA.X145

namespace OMA.X145

open OMA.S_mo_145454 Finset

section Dim3A

variable {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]

theorem x_prod_upd {n : ℕ} (b : Box K n) (i : Fin n) (v : {x : K // 0 ≤ x})
    (h : Fin n → {x : K // 0 ≤ x} → K) :
    ∏ j, h j (Function.update b i v j) = h i v * ∏ j ∈ univ.erase i, h j (b j) := by
  rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
  simp only [Function.update_self]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (ne_of_mem_erase hj)]

theorem x_elem_upd {n : ℕ} (k : ℕ) (b : Box K n) (i : Fin n) (v : {x : K // 0 ≤ x}) :
    elemSymm k (Function.update b i v) =
      ∑ S : Fin n → Bool, if (univ.filter (fun j : Fin n => S j = true)).card = k
        then (if S i then v.1 else 1) * ∏ j ∈ univ.erase i, (if S j then (b j).1 else 1)
        else 0 := by
  unfold elemSymm
  apply sum_congr rfl
  intro S _
  by_cases h : (univ.filter (fun j : Fin n => S j = true)).card = k
  · rw [if_pos h, if_pos h]; exact x_prod_upd b i v (fun j w => if S j then w.1 else 1)
  · rw [if_neg h, if_neg h]

theorem x_elem_cut {n : ℕ} (k : ℕ) (b : Box K n) (i : Fin n) (a c : {x : K // 0 ≤ x}) :
    elemSymm k (Function.update b i ⟨a.1 + c.1, add_nonneg a.2 c.2⟩) =
      elemSymm k (Function.update b i a) + elemSymm k (Function.update b i c)
        - elemSymm k (Function.update b i ⟨0, le_rfl⟩) := by
  rw [x_elem_upd, x_elem_upd, x_elem_upd, x_elem_upd, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro S _
  split_ifs <;> ring

theorem x_card_perm {n : ℕ} (S : Fin n → Bool) (σ : Equiv.Perm (Fin n)) :
    (univ.filter (fun j : Fin n => S (σ.symm j) = true)).card =
      (univ.filter (fun j : Fin n => S j = true)).card := by
  apply Finset.card_nbij' (fun j => σ.symm j) (fun j => σ j)
  · intro j hj; simpa using hj
  · intro j hj; simpa using hj
  · intro j _; simp
  · intro j _; simp

theorem x_elem_perm {n : ℕ} (k : ℕ) (b : Box K n) (σ : Equiv.Perm (Fin n)) :
    elemSymm k (b ∘ σ) = elemSymm k b := by
  unfold elemSymm
  refine Fintype.sum_equiv (σ.arrowCongr (Equiv.refl Bool)) _ _ (fun S => ?_)
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id]
  rw [x_card_perm]
  congr 1
  exact (Equiv.prod_comp σ (fun i => if S (σ.symm i) then (b i).1 else 1)).symm.trans
    (by simp) |>.symm

theorem x_cube_term {n : ℕ} (j : ℕ) (S : Fin n → Bool) :
    (∏ i : Fin n, if S i then ((unitCube n j : Box K n) i).1 else 1) =
      if (∀ i, S i = true → i.1 < j) then 1 else 0 := by
  split_ifs with h
  · apply prod_eq_one
    intro i _
    by_cases hs : S i = true
    · simp [hs, unitCube, h i hs]
    · simp [hs]
  · push Not at h
    obtain ⟨i, hs, hi⟩ := h
    apply prod_eq_zero (mem_univ i)
    simp [hs, unitCube, not_lt.mpr hi]

theorem x_cube_count {n : ℕ} (j k : ℕ) (hj : j ≤ n) :
    (univ.filter (fun S : Fin n → Bool =>
      (univ.filter (fun i => S i = true)).card = k ∧ ∀ i, S i = true → i.1 < j)).card =
      Nat.choose j k := by
  have hA : (univ.filter (fun i : Fin n => i.1 < j)).card = j := by
    have := Fin.card_filter_val_lt (n := n) (m := j)
    rw [this]; omega
  rw [show Nat.choose j k = ((univ.filter (fun i : Fin n => i.1 < j)).powersetCard k).card by
    rw [Finset.card_powersetCard, hA]]
  apply Finset.card_nbij' (fun S => univ.filter (fun i => S i = true))
    (fun T => fun i => decide (i ∈ T))
  · intro S hS
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hS
    simp only [Finset.mem_coe, mem_powersetCard]
    refine ⟨?_, hS.1⟩
    intro i hi; simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hS.2 i hi
  · intro T hT
    simp only [Finset.mem_coe, mem_powersetCard] at hT
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · rw [← hT.2]; congr 1; ext i; simp
    · intro i hi; have := hT.1 hi; simpa using this
  · intro S _; funext i; simp
  · intro T _; ext i; simp

theorem x_elem_cube {n : ℕ} (k j : ℕ) (hj : j ≤ n) :
    elemSymm k (unitCube n j : Box K n) = (Nat.choose j k : K) := by
  unfold elemSymm
  simp_rw [x_cube_term]
  rw [← x_cube_count j k hj, Finset.card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro S _
  by_cases h1 : (univ.filter (fun i => S i = true)).card = k <;>
    by_cases h2 : ∀ i, S i = true → i.1 < j <;> simp [h1, h2]

def xV (n k : ℕ) : EBox K n →+ K :=
  xboxLift (elemSymm k) (fun b σ => x_elem_perm k b σ) (fun b i a c => x_elem_cut k b i a c)

def xVol (n : ℕ) : PBox K n →+ K :=
  xboxLiftP (fun b => ∏ i : Fin n, (b i).1)
    (fun b σ => Equiv.prod_comp σ (fun i => (b i).1))
    (fun b i a c => by
      rw [x_prod_upd b i _ (fun _ w => w.1), x_prod_upd b i _ (fun _ w => w.1),
        x_prod_upd b i _ (fun _ w => w.1), x_prod_upd b i _ (fun _ w => w.1)]
      ring)
    (fun b ⟨i, hi⟩ => prod_eq_zero (mem_univ i) hi)

theorem x_part3A (n : ℕ) :
      (∀ k : ℕ, ∃ V : EBox K n → K,
        IsPresHom V ∧
        (∀ b : Box K n, V (PresGroup.of b) = elemSymm k b) ∧
        (∀ j : ℕ, j ≤ n → V (PresGroup.of (unitCube n j)) = (Nat.choose j k : K))) ∧
      (∃ Vol : PBox K n → K,
        IsPresHom Vol ∧
        ∀ b : Box K n, Vol (PresGroup.of b) = ∏ i : Fin n, (b i).1) := by
  refine ⟨fun k => ⟨xV n k, xhom_isPres _, fun b => xboxLift_of _ _ _ b, fun j hj => ?_⟩,
    ⟨xVol n, xhom_isPres _, fun b => xboxLiftP_of _ _ _ _ b⟩⟩
  rw [xV, xboxLift_of]; exact x_elem_cube k j hj

end Dim3A

end OMA.X145

namespace OMA.X145

open OMA.S_mo_145454 Finset

section Sorting

variable {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]

def xms {m : ℕ} (f : Box K m) : Multiset {x : K // 0 ≤ x} := Finset.univ.val.map f

def x0 : {x : K // 0 ≤ x} := ⟨0, le_rfl⟩

theorem x_of_ms {m : ℕ} (f g : Box K m) (h : xms f = xms g) :
    (PresGroup.of f : EBox K m) = PresGroup.of g := by
  have hf := x_perm f (Tuple.sort f)
  have hg := x_perm g (Tuple.sort g)
  have e : f ∘ Tuple.sort f = g ∘ Tuple.sort g := by
    apply List.ofFn_injective
    apply List.Perm.eq_of_sortedLE ((Tuple.monotone_sort f).sortedLE_ofFn)
      ((Tuple.monotone_sort g).sortedLE_ofFn)
    have h1 := (Tuple.sort f).ofFn_comp_perm f
    have h2 := (Tuple.sort g).ofFn_comp_perm g
    unfold xms at h
    rw [Fin.univ_val_map, Fin.univ_val_map, Multiset.coe_eq_coe] at h
    exact h1.trans (h.trans h2.symm)
  rw [← hf, ← hg, e]

theorem x_ms_perm {m : ℕ} (f : Box K m) (σ : Equiv.Perm (Fin m)) : xms (f ∘ σ) = xms f := by
  unfold xms
  rw [Fin.univ_val_map, Fin.univ_val_map, Multiset.coe_eq_coe]
  exact σ.ofFn_comp_perm f

theorem x_ms_removeNth {m : ℕ} (f : Box K (m + 1)) (j : Fin (m + 1)) :
    xms f = f j ::ₘ xms (Fin.removeNth j f) := by
  unfold xms
  rw [Fin.univ_succAbove m j, Finset.cons_val, Multiset.map_cons, Finset.map_val,
    Multiset.map_map]
  rfl

theorem x_ms_snoc {m : ℕ} (f : Box K m) (v : {x : K // 0 ≤ x}) :
    xms (Fin.snoc f v : Box K (m + 1)) = v ::ₘ xms f := by
  rw [x_ms_removeNth _ (Fin.last m), Fin.snoc_last, Fin.removeNth_last, Fin.init_snoc]

def xcanon {m : ℕ} (f : Box K m) : Box K m := f ∘ Tuple.sort f

theorem x_ms_canon {m : ℕ} (f : Box K m) : xms (xcanon f) = xms f := x_ms_perm f _

/-- Drop the smallest side (a zero side, when one exists). -/
def xTheta {n : ℕ} (B : Box K (n + 1)) : EBox K n := PresGroup.of (Fin.tail (xcanon B))

theorem x_canon_zero {n : ℕ} (B : Box K (n + 1)) (j : Fin (n + 1)) (hj : (B j).1 = 0) :
    xcanon B 0 = x0 := by
  have hmono : Monotone (xcanon B) := Tuple.monotone_sort B
  have : xcanon B ((Tuple.sort B).symm j) = B j := by simp [xcanon]
  apply le_antisymm
  · rw [show (x0 : {x : K // 0 ≤ x}) = B j from Subtype.ext hj.symm, ← this]
    exact hmono (Fin.zero_le _)
  · exact (xcanon B 0).2

theorem x_ms_tail {n : ℕ} (B : Box K (n + 1)) (j : Fin (n + 1)) (hj : (B j).1 = 0) :
    xms (Fin.tail (xcanon B)) = xms (Fin.removeNth j B) := by
  have h1 := x_ms_removeNth (xcanon B) 0
  rw [x_ms_canon, x_canon_zero B j hj, Fin.removeNth_zero] at h1
  have h2 := x_ms_removeNth B j
  rw [show B j = x0 from Subtype.ext hj] at h2
  rw [h1] at h2
  exact (Multiset.cons_inj_right _).mp h2

theorem x_Theta_eq {n : ℕ} (B : Box K (n + 1)) (j : Fin (n + 1)) (hj : (B j).1 = 0) :
    xTheta B = PresGroup.of (Fin.removeNth j B) := x_of_ms _ _ (x_ms_tail B j hj)

theorem x_Theta_perm {n : ℕ} (B : Box K (n + 1)) (σ : Equiv.Perm (Fin (n + 1))) :
    xTheta (B ∘ σ) = xTheta B := by
  unfold xTheta xcanon
  rw [Tuple.comp_perm_comp_sort_eq_comp_sort]

theorem x_embed_Theta {n : ℕ} (B : Box K (n + 1)) (j : Fin (n + 1)) (hj : (B j).1 = 0) :
    (PresGroup.of (embedBox (Fin.removeNth j B)) : EBox K (n + 1)) = PresGroup.of B := by
  apply x_of_ms
  unfold embedBox
  rw [x_ms_snoc, x_ms_removeNth B j, show B j = x0 from Subtype.ext hj]
  rfl

end Sorting

end OMA.X145

namespace OMA.X145

open OMA.S_mo_145454 Finset

section Split

variable {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]

def xres {m : ℕ} (B : Box K m) (T : Finset (Fin m)) : Box K m :=
  fun i => if i ∈ T then B i else x0

def xeps (n : ℕ) (T : Finset (Fin (n + 1))) : ℤ := (-1) ^ ((n + 1) + T.card)

theorem x_res_perm {m : ℕ} (B : Box K m) (σ : Equiv.Perm (Fin m)) (T : Finset (Fin m)) :
    xres (B ∘ σ) T = (xres B (σ.finsetCongr T)) ∘ σ := by
  funext i
  simp [xres, Equiv.finsetCongr_apply]

theorem x_res_upd_mem {m : ℕ} (B : Box K m) (T : Finset (Fin m)) (i : Fin m) (hi : i ∈ T)
    (v : {x : K // 0 ≤ x}) : xres (Function.update B i v) T = Function.update (xres B T) i v := by
  funext j
  by_cases h : j = i
  · subst h; simp [xres, hi]
  · simp [xres, Function.update_of_ne h]

theorem x_res_upd_not {m : ℕ} (B : Box K m) (T : Finset (Fin m)) (i : Fin m) (hi : i ∉ T)
    (v : {x : K // 0 ≤ x}) : xres (Function.update B i v) T = xres B T := by
  funext j
  by_cases h : j = i
  · subst h; simp [xres, hi]
  · simp [xres, Function.update_of_ne h]

theorem x_res_univ {m : ℕ} (B : Box K m) : xres B univ = B := by
  funext j; simp [xres]

theorem x_res_zero {m : ℕ} (B : Box K m) (T : Finset (Fin m)) (hT : T ≠ univ) :
    ∃ j, j ∉ T ∧ (xres B T j).1 = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, j ∉ T := by
    by_contra h; push Not at h; exact hT (eq_univ_of_forall h)
  exact ⟨j, hj, by simp [xres, hj, x0]⟩

theorem x_eps_insert {n : ℕ} (T : Finset (Fin (n + 1))) (i : Fin (n + 1)) (hi : i ∉ T) :
    xeps n (insert i T) = -xeps n T := by
  unfold xeps; rw [card_insert_of_notMem hi, ← add_assoc, pow_succ]; ring

theorem x_eps_univ (n : ℕ) : xeps n univ = 1 := by
  unfold xeps; rw [card_univ, Fintype.card_fin]; exact Even.neg_one_pow ⟨n + 1, rfl⟩

theorem x_sum_split {m : ℕ} {M : Type*} [AddCommMonoid M] (i : Fin m)
    (F : Finset (Fin m) → M) :
    ∑ T, F T = ∑ t ∈ (univ.erase i).powerset, (F t + F (insert i t)) := by
  rw [← powerset_univ, ← insert_erase (mem_univ i), sum_powerset_insert (notMem_erase i _),
    sum_add_distrib, insert_erase (mem_univ i)]

theorem x_sum_perm {m : ℕ} {M : Type*} [AddCommMonoid M] (σ : Equiv.Perm (Fin m))
    (F : Finset (Fin m) → M) : ∑ T, F (σ.finsetCongr T) = ∑ T, F T :=
  Equiv.sum_comp _ F

theorem x_congr_univ {m : ℕ} (σ : Equiv.Perm (Fin m)) (T : Finset (Fin m)) :
    σ.finsetCongr T = univ ↔ T = univ := by
  constructor
  · intro h
    have := congrArg σ.finsetCongr.symm h
    rw [Equiv.symm_apply_apply] at this
    rw [this]; ext; simp
  · rintro rfl; ext; simp

theorem x_card_congr {m : ℕ} (σ : Equiv.Perm (Fin m)) (T : Finset (Fin m)) :
    (σ.finsetCongr T).card = T.card := by simp

def xiota (n : ℕ) : EBox K n →+ EBox K (n + 1) :=
  xboxLift (fun b => PresGroup.of (embedBox b))
    (fun b σ => by
      apply x_of_ms; unfold embedBox; rw [x_ms_snoc, x_ms_snoc, x_ms_perm])
    (fun b i a c => by
      simp only [embedBox, Fin.snoc_update]
      exact x_cut _ _ a c)

theorem xiota_of {n : ℕ} (b : Box K n) : xiota n (PresGroup.of b) = PresGroup.of (embedBox b) :=
  xboxLift_of _ _ _ b

def xsigF {n : ℕ} (b : Box K (n + 1)) : EBox K (n + 1) :=
  ∑ T, xeps n T • PresGroup.of (xres b T)

theorem xsigF_perm {n : ℕ} (b : Box K (n + 1)) (σ : Equiv.Perm (Fin (n + 1))) :
    xsigF (b ∘ σ) = xsigF b := by
  unfold xsigF
  simp_rw [x_res_perm, x_perm]
  rw [← x_sum_perm σ (fun T => xeps n T • (PresGroup.of (xres b T) : EBox K (n + 1)))]
  apply sum_congr rfl; intro T _
  unfold xeps; rw [x_card_congr]

theorem xsigF_cut {n : ℕ} (b : Box K (n + 1)) (i : Fin (n + 1)) (a c : {x : K // 0 ≤ x}) :
    xsigF (Function.update b i ⟨a.1 + c.1, add_nonneg a.2 c.2⟩) =
      xsigF (Function.update b i a) + xsigF (Function.update b i c)
        - xsigF (Function.update b i ⟨0, le_rfl⟩) := by
  unfold xsigF
  rw [← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl; intro T _
  by_cases hi : i ∈ T
  · rw [x_res_upd_mem _ _ _ hi, x_res_upd_mem _ _ _ hi, x_res_upd_mem _ _ _ hi,
      x_res_upd_mem _ _ _ hi, x_cut, smul_sub, smul_add]
  · rw [x_res_upd_not _ _ _ hi, x_res_upd_not _ _ _ hi, x_res_upd_not _ _ _ hi,
      x_res_upd_not _ _ _ hi]
    abel

theorem xsigF_degen {n : ℕ} (b : Box K (n + 1)) (hb : b.IsDegenerate) : xsigF b = 0 := by
  obtain ⟨i, hi⟩ := hb
  unfold xsigF
  rw [x_sum_split i]
  apply sum_eq_zero
  intro t ht
  have hit : i ∉ t := fun h => by
    have := mem_powerset.mp ht h; simp at this
  have e : xres b (insert i t) = xres b t := by
    funext j
    by_cases h : j = i
    · subst h; simp [xres, hit, x0]; exact Subtype.ext hi
    · simp [xres, h]
  rw [e, x_eps_insert t i hit, neg_smul, add_neg_cancel]

def xsig (n : ℕ) : PBox K (n + 1) →+ EBox K (n + 1) :=
  xboxLiftP xsigF xsigF_perm xsigF_cut xsigF_degen

theorem xsig_of {n : ℕ} (b : Box K (n + 1)) : xsig n (PresGroup.of b) = xsigF b :=
  xboxLiftP_of _ _ _ _ b

def xrF {n : ℕ} (b : Box K (n + 1)) : EBox K n :=
  -∑ T, if T = univ then 0 else xeps n T • xTheta (xres b T)

theorem xrF_perm {n : ℕ} (b : Box K (n + 1)) (σ : Equiv.Perm (Fin (n + 1))) :
    xrF (b ∘ σ) = xrF b := by
  unfold xrF
  simp_rw [x_res_perm, x_Theta_perm]
  rw [← x_sum_perm σ (fun T => if T = univ then (0 : EBox K n) else
    xeps n T • xTheta (xres b T))]
  congr 1
  apply sum_congr rfl; intro T _
  unfold xeps; rw [x_card_congr]; simp only [x_congr_univ]

theorem x_Theta_cut {n : ℕ} (R : Box K (n + 1)) (i j : Fin (n + 1)) (hij : j ≠ i)
    (hj : (R j).1 = 0) (a c : {x : K // 0 ≤ x}) :
    xTheta (Function.update R i ⟨a.1 + c.1, add_nonneg a.2 c.2⟩) =
      xTheta (Function.update R i a) + xTheta (Function.update R i c)
        - xTheta (Function.update R i ⟨0, le_rfl⟩) := by
  have hz : ∀ v, (Function.update R i v j).1 = 0 := fun v => by
    rw [Function.update_of_ne hij]; exact hj
  obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
  rw [x_Theta_eq _ j (hz _), x_Theta_eq _ j (hz _), x_Theta_eq _ j (hz _), x_Theta_eq _ j (hz _)]
  subst hi'
  rw [Fin.removeNth_update_succAbove, Fin.removeNth_update_succAbove,
    Fin.removeNth_update_succAbove, Fin.removeNth_update_succAbove]
  exact x_cut _ _ a c

theorem xrF_cut {n : ℕ} (b : Box K (n + 1)) (i : Fin (n + 1)) (a c : {x : K // 0 ≤ x}) :
    xrF (Function.update b i ⟨a.1 + c.1, add_nonneg a.2 c.2⟩) =
      xrF (Function.update b i a) + xrF (Function.update b i c)
        - xrF (Function.update b i ⟨0, le_rfl⟩) := by
  unfold xrF
  rw [← neg_add, ← neg_sub', ← sum_add_distrib, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl; intro T _
  by_cases hT : T = univ
  · simp [hT]
  · simp only [hT, if_false]
    by_cases hi : i ∈ T
    · rw [x_res_upd_mem _ _ _ hi, x_res_upd_mem _ _ _ hi, x_res_upd_mem _ _ _ hi,
        x_res_upd_mem _ _ _ hi]
      obtain ⟨j, hjT, hj⟩ := x_res_zero b T hT
      have hij : j ≠ i := fun h => hjT (h ▸ hi)
      rw [x_Theta_cut _ i j hij hj, smul_sub, smul_add]
    · rw [x_res_upd_not _ _ _ hi, x_res_upd_not _ _ _ hi, x_res_upd_not _ _ _ hi,
        x_res_upd_not _ _ _ hi]
      abel

def xr (n : ℕ) : EBox K (n + 1) →+ EBox K n := xboxLift xrF xrF_perm xrF_cut

theorem xr_of {n : ℕ} (b : Box K (n + 1)) : xr n (PresGroup.of b) = xrF b := xboxLift_of _ _ _ b

end Split

end OMA.X145

namespace OMA.X145

open OMA.S_mo_145454 Finset

section Final

variable {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]

theorem x_r_iota {n : ℕ} (b : Box K n) : xr n (xiota n (PresGroup.of b)) = PresGroup.of b := by
  rw [xiota_of, xr_of]
  set B : Box K (n + 1) := embedBox b with hB
  have hBl : (B (Fin.last n)).1 = 0 := by simp [hB, embedBox]
  unfold xrF
  rw [x_sum_split (Fin.last n)]
  have key : ∀ t ∈ (univ.erase (Fin.last n)).powerset,
      ((if t = univ then (0 : EBox K n) else xeps n t • xTheta (xres B t)) +
        (if insert (Fin.last n) t = univ then 0 else
          xeps n (insert (Fin.last n) t) • xTheta (xres B (insert (Fin.last n) t)))) =
      if t = univ.erase (Fin.last n) then xeps n t • xTheta (xres B t) else 0 := by
    intro t ht
    have hlt : Fin.last n ∉ t := fun h => by
      have := mem_powerset.mp ht h; simp at this
    have htu : t ≠ univ := fun h => hlt (h ▸ mem_univ _)
    have e : xres B (insert (Fin.last n) t) = xres B t := by
      funext j
      by_cases h : j = Fin.last n
      · subst h; simp [xres, hlt, x0]; exact Subtype.ext hBl
      · simp [xres, h]
    have hiff : insert (Fin.last n) t = univ ↔ t = univ.erase (Fin.last n) := by
      constructor
      · intro h; rw [← h, erase_insert hlt]
      · intro h; rw [h, insert_erase (mem_univ _)]
    rw [e, x_eps_insert t _ hlt, if_neg htu]
    by_cases h : t = univ.erase (Fin.last n)
    · rw [if_pos (hiff.mpr h), if_pos h, add_zero]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, neg_smul, add_neg_cancel]
  rw [sum_congr rfl key, sum_ite_eq' _ _ _, if_pos (mem_powerset_self _)]
  have hres : xres B (univ.erase (Fin.last n)) = B := by
    funext j
    by_cases h : j = Fin.last n
    · subst h; simp [xres, x0]; exact (Subtype.ext hBl).symm
    · simp [xres, h]
  have heps : xeps n (univ.erase (Fin.last n)) = -1 := by
    unfold xeps
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    exact Odd.neg_one_pow ⟨n, by ring⟩
  rw [hres, heps, x_Theta_eq B (Fin.last n) hBl, Fin.removeNth_last, hB, embedBox,
    Fin.init_snoc, neg_smul, one_smul, neg_neg]

theorem x_pi_sig {n : ℕ} (b : Box K (n + 1)) :
    xpi (n + 1) (xsig n (PresGroup.of b)) = PresGroup.of b := by
  rw [xsig_of, xsigF, map_sum]
  rw [sum_eq_single univ]
  · rw [map_zsmul, x_eps_univ, one_smul, x_res_univ, xpi_of]
  · intro T _ hT
    obtain ⟨j, _, hj⟩ := x_res_zero b T hT
    rw [map_zsmul, xpi_of, x_degenP _ ⟨j, hj⟩, smul_zero]
  · intro h; exact absurd (mem_univ _) h

theorem x_iota_r_sig {n : ℕ} (b : Box K (n + 1)) :
    xiota n (xr n (PresGroup.of b)) + xsig n (xpi (n + 1) (PresGroup.of b)) =
      PresGroup.of b := by
  rw [xr_of, xpi_of, xsig_of, xrF, xsigF, map_neg, map_sum, neg_add_eq_sub, ← sum_sub_distrib]
  have key : ∀ T ∈ (univ : Finset (Finset (Fin (n + 1)))),
      xeps n T • (PresGroup.of (xres b T) : EBox K (n + 1)) -
        xiota n (if T = univ then 0 else xeps n T • xTheta (xres b T)) =
      if T = univ then xeps n T • PresGroup.of (xres b T) else 0 := by
    intro T _
    by_cases hT : T = univ
    · rw [if_pos hT, if_pos hT, map_zero, sub_zero]
    · rw [if_neg hT, if_neg hT, map_zsmul]
      obtain ⟨j, _, hj⟩ := x_res_zero b T hT
      rw [x_Theta_eq _ j hj, xiota_of, x_embed_Theta _ j hj, sub_self]
  rw [sum_congr rfl key, sum_ite_eq' _ _ _, if_pos (mem_univ _), x_eps_univ, one_smul,
    x_res_univ]

theorem x_pi_iota {n : ℕ} (b : Box K n) : xpi (n + 1) (xiota n (PresGroup.of b)) = 0 := by
  rw [xiota_of, xpi_of]
  exact x_degenP _ ⟨Fin.last n, by simp [embedBox]⟩

theorem x_part3B (n : ℕ) :
      ∃ (ι : EBox K n → EBox K (n + 1))
        (r : EBox K (n + 1) → EBox K n)
        (π : EBox K (n + 1) → PBox K (n + 1))
        (σ : PBox K (n + 1) → EBox K (n + 1)),
        IsPresMap ι ∧ IsPresMap r ∧ IsPresMap π ∧ IsPresMap σ ∧
        (∀ b : Box K n, ι (PresGroup.of b) = PresGroup.of (embedBox b)) ∧
        (∀ b : Box K (n + 1), π (PresGroup.of b) = PresGroup.of b) ∧
        (∀ x : EBox K n, r (ι x) = x) ∧
        (∀ z : PBox K (n + 1), π (σ z) = z) ∧
        (∀ y : EBox K (n + 1), PresGroup.add (ι (r y)) (σ (π y)) = y) ∧
        (∀ y : EBox K (n + 1), π y = PresGroup.zero ↔ ∃ x : EBox K n, ι x = y) := by
  have h1 : (xr n).comp (xiota n) = AddMonoidHom.id (EBox K n) := xext _ _ (fun b => x_r_iota b)
  have h2 : (xpi (n + 1)).comp (xsig n) = AddMonoidHom.id (PBox K (n + 1)) :=
    xext _ _ (fun b => x_pi_sig b)
  have h3 : (xiota n).comp (xr n) + (xsig n).comp (xpi (n + 1)) =
      AddMonoidHom.id (EBox K (n + 1)) := xext _ _ (fun b => x_iota_r_sig b)
  have h4 : (xpi (n + 1)).comp (xiota n) = (0 : EBox K n →+ PBox K (n + 1)) := xext _ _ (fun b => x_pi_iota b)
  have e3 : ∀ y, xiota n (xr n y) + xsig n (xpi (n + 1) y) = y := fun y =>
    DFunLike.congr_fun h3 y
  refine ⟨xiota n, xr n, xpi (n + 1), xsig n, xmap_isPres _, xmap_isPres _, xmap_isPres _,
    xmap_isPres _, xiota_of, xpi_of, fun x => DFunLike.congr_fun h1 x,
    fun z => DFunLike.congr_fun h2 z, e3, fun y => ⟨fun hy => ?_, ?_⟩⟩
  · refine ⟨xr n y, ?_⟩
    have := e3 y
    rw [show xpi (n + 1) y = 0 from hy, map_zero, add_zero] at this
    exact this
  · rintro ⟨x, rfl⟩
    exact DFunLike.congr_fun h4 x

end Final

theorem x_all : type_of% @OMA.S_mo_145454.main :=
  ⟨x_part1A, x_part1B, fun _ _ _ _ => x_part2A, fun _ _ _ _ => x_part2B,
    fun _ _ _ _ n => x_part3A n, fun _ _ _ _ n => x_part3B n⟩

end OMA.X145

theorem OMA.solution : type_of% @OMA.S_mo_145454.main := OMA.X145.x_all
