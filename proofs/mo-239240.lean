import OMAStatements.S_mo_239240
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Prod

open OMA.S_mo_239240

namespace OMA.P_mo_239240

universe u
variable {A B C D : CochainComplex.{u}}

instance groups (E : CochainComplex.{u}) (n : Nat) : AddCommGroup (E.X n) :=
  letI : Add (E.X n) := ⟨E.add n⟩
  letI : Zero (E.X n) := ⟨E.zero n⟩
  letI : Neg (E.X n) := ⟨E.neg n⟩
  { AddGroup.ofLeftAxioms (E.add_assoc n) (E.zero_add n) (E.neg_add_cancel n) with
    add_comm := E.add_comm n }

def dm (E : CochainComplex.{u}) (n : Nat) : E.X n →+ E.X (n + 1) :=
  AddMonoidHom.mk' (E.d n) (E.d_add n)

def fm (f : CochainMap A B) (n : Nat) : A.X n →+ B.X n :=
  AddMonoidHom.mk' (f.toFun n) (f.map_add n)

lemma equalHom (f g : CochainMap A B) (e : MapEq f g) : ChainHomotopic f g := by
  refine ⟨fun _ _ => 0, ?_, ?_⟩
  · intro x
    change (0 : B.X 0) = f.toFun 0 x + -g.toFun 0 x
    rw [e 0 x, add_neg_cancel]
  · intro n x
    change dm B n 0 + 0 = f.toFun (n + 1) x + -g.toFun (n + 1) x
    rw [e (n + 1) x, map_zero, zero_add, add_neg_cancel]

lemma splitQI (i : CochainMap A B) (r : CochainMap B A)
    (e : MapEq (r.comp i) (CochainMap.id A))
    (H : ∀ n, B.X (n + 1) → B.X n)
    (hz : ∀ n, H n 0 = 0)
    (h₀ : ∀ y, H 0 (B.d 0 y) = i.toFun 0 (r.toFun 0 y) + -y)
    (hs : ∀ n y, B.d n (H n y) + H (n+1) (B.d (n+1) y) =
      i.toFun (n+1) (r.toFun (n+1) y) + -y) : IsQuasiIso i := by
  intro n
  constructor
  · intro x _ hx
    cases n with
    | zero =>
      change i.toFun 0 x = 0 at hx
      change x = 0
      have he : r.toFun 0 (i.toFun 0 x) = x := e 0 x
      rw [← he, hx]
      exact map_zero (fm r 0)
    | succ n =>
      obtain ⟨y, hy⟩ := hx
      exact ⟨r.toFun n y, (r.comm_d n y).trans ((congrArg (r.toFun (n+1)) hy).trans (e (n+1) x))⟩
  · intro y hy
    change B.d n y = 0 at hy
    refine ⟨r.toFun n y, (r.comm_d n y).trans (hy ▸ map_zero (fm r (n+1))), ?_⟩
    cases n with
    | zero =>
      change i.toFun 0 (r.toFun 0 y) + -y = 0
      simpa only [hy, hz] using (h₀ y).symm
    | succ n =>
      refine ⟨H n y, ?_⟩
      change B.d n (H n y) = i.toFun (n+1) (r.toFun (n+1) y) + -y
      simpa only [hy, hz, add_zero] using hs n y

def K (C : CochainComplex.{u}) : Nat → Type u
  | 0 => C.X 0
  | n + 1 => C.X (n+1) × C.X n

instance kg (C : CochainComplex.{u}) : ∀ n, AddCommGroup (K C n)
  | 0 => groups C 0
  | n + 1 => inferInstanceAs (AddCommGroup (C.X (n+1) × C.X n))

def kd (C : CochainComplex.{u}) : ∀ n, K C n → K C (n+1)
  | 0, x => (0, x)
  | _ + 1, x => (0, x.1)

def ev (C : CochainComplex.{u}) : ∀ n, K C n → C.X n
  | 0, x => x
  | n + 1, x => x.1 + dm C n x.2

def P (A C : CochainComplex.{u}) : CochainComplex.{u} where
  X n := A.X n × K C n
  zero _ := 0
  add _ x y := x + y
  neg _ x := -x
  add_assoc _ := add_assoc
  zero_add _ := zero_add
  add_comm _ := add_comm
  neg_add_cancel _ := neg_add_cancel
  d n x := (A.d n x.1, kd C n x.2)
  d_add n x y := Prod.ext (A.d_add n _ _) (by
    cases n <;> exact Prod.ext (zero_add _).symm rfl)
  d_sq n x := Prod.ext (A.d_sq n _) (by cases n <;> rfl)

def inc (A C : CochainComplex.{u}) : CochainMap A (P A C) where
  toFun _ x := (x, 0)
  map_add _ _ _ := Prod.ext rfl (zero_add _).symm
  comm_d n _ := Prod.ext rfl (by cases n <;> rfl)

def ret (A C : CochainComplex.{u}) : CochainMap (P A C) A where
  toFun _ x := x.1
  map_add _ _ _ := rfl
  comm_d _ _ := rfl

def contraction (A C : CochainComplex.{u}) : ∀ n, (P A C).X (n+1) → (P A C).X n
  | 0, x => (0, -x.2.2)
  | _ + 1, x => (0, (-x.2.2, 0))

lemma factor (f : CochainMap A C) :
    ∃ (E : CochainComplex.{u}) (i : CochainMap A E) (p : CochainMap E C),
      MapEq (p.comp i) f ∧ IsChainHomotopyEquiv i ∧ IsQuasiIso i ∧ IsDegreewiseSurj p := by
  let p : CochainMap (P A C) C := {
    toFun := fun n x => f.toFun n x.1 + ev C n x.2
    map_add := by
      intro n x y
      change fm f n (x.1 + y.1) + ev C n (x.2 + y.2) =
        (fm f n x.1 + ev C n x.2) + (fm f n y.1 + ev C n y.2)
      rw [map_add, add_add_add_comm]
      congr 1
      cases n with
      | zero => rfl
      | succ n =>
        change (x.2.1 + y.2.1) + dm C n (x.2.2 + y.2.2) =
          (x.2.1 + dm C n x.2.2) + (y.2.1 + dm C n y.2.2)
        rw [map_add, add_add_add_comm]
    comm_d := by
      intro n x
      change dm C n (f.toFun n x.1 + ev C n x.2) =
        f.toFun (n+1) (A.d n x.1) + ev C (n+1) (kd C n x.2)
      rw [map_add, show dm C n (f.toFun n x.1) = _ from f.comm_d n x.1]
      congr 1
      cases n with
      | zero => exact (zero_add _).symm
      | succ n =>
        change dm C (n+1) (x.2.1 + dm C n x.2.2) = 0 + dm C (n+1) x.2.1
        rw [map_add, show dm C (n+1) (dm C n x.2.2) = 0 from C.d_sq n _, add_zero, zero_add] }
  have h₀ : ∀ x, contraction A C 0 ((P A C).d 0 x) =
      (inc A C).toFun 0 ((ret A C).toFun 0 x) + -x := by
    intro x
    exact Prod.ext (add_neg_cancel _).symm (zero_add _).symm
  have hs : ∀ n x, (P A C).d n (contraction A C n x) +
      contraction A C (n+1) ((P A C).d (n+1) x) =
      (inc A C).toFun (n+1) ((ret A C).toFun (n+1) x) + -x := by
    intro n x
    apply Prod.ext
    · cases n <;> change dm A _ 0 + 0 = x.1 + -x.1 <;>
        rw [map_zero, zero_add, add_neg_cancel]
    · cases n <;> exact Prod.ext rfl ((add_zero _).trans (zero_add _).symm)
  refine ⟨P A C, inc A C, p, ?_, ⟨ret A C, equalHom _ _ (fun _ _ => rfl), ⟨_, h₀, hs⟩⟩,
    splitQI (inc A C) (ret A C) (fun _ _ => rfl) (contraction A C) ?_ h₀ hs, ?_⟩
  · intro n x
    change f.toFun n x + ev C n 0 = f.toFun n x
    cases n with
    | zero => exact add_zero _
    | succ n =>
      change f.toFun (n+1) x + (0 + dm C n 0) = f.toFun (n+1) x
      rw [map_zero, zero_add, add_zero]
  · intro n
    cases n with
    | zero => exact Prod.ext rfl (neg_zero)
    | succ n => exact Prod.ext rfl (Prod.ext neg_zero rfl)
  · intro n y
    cases n with
    | zero =>
      refine ⟨(0, y), ?_⟩
      change fm f 0 0 + y = y
      rw [map_zero, zero_add]
    | succ n =>
      refine ⟨(0, (y, 0)), ?_⟩
      change fm f (n+1) 0 + (y + dm C n 0) = y
      rw [map_zero, map_zero, zero_add, add_zero]

def lift (f : CochainMap A C) (g : CochainMap B C) (a : CochainMap D A) (b : CochainMap D B)
    (h : MapEq (f.comp a) (g.comp b)) : CochainMap D (strictPullback f g) where
  toFun n x := ⟨(a.toFun n x, b.toFun n x), h n x⟩
  map_add n x y := Subtype.ext (Prod.ext (a.map_add n x y) (b.map_add n x y))
  comm_d n x := Subtype.ext (Prod.ext (a.comm_d n x) (b.comm_d n x))

end OMA.P_mo_239240

open OMA.P_mo_239240

theorem OMA.solution : type_of% @OMA.S_mo_239240.main := by
  refine ⟨fun _ _ f => factor f, ?_, ?_⟩
  · intro A B C D₁ D₂ f g u₁ v₁ u₂ v₂ h₁ h₂
    obtain ⟨A', i, p, ep, hi, _, hp⟩ := factor f
    obtain ⟨B', j, q, eq, hj, _, hq⟩ := factor g
    let w₁ := lift p q (i.comp u₁) (j.comp v₁) (fun n x =>
      (ep n (u₁.toFun n x)).trans ((h₁ n x).trans (eq n (v₁.toFun n x)).symm))
    let w₂ := lift p q (i.comp u₂) (j.comp v₂) (fun n x =>
      (ep n (u₂.toFun n x)).trans ((h₂ n x).trans (eq n (v₂.toFun n x)).symm))
    obtain ⟨E₁, k₁, p₁, e₁, hk₁, _, hp₁⟩ := factor w₁
    obtain ⟨E₂, k₂, p₂, e₂, hk₂, _, hp₂⟩ := factor w₂
    exact ⟨A', B', i, p, j, q, E₁, E₂, k₁, p₁, k₂, p₂, ep, eq, hi, hj,
      hp, hq, hk₁, hk₂, hp₁, hp₂,
      fun n x => congrArg (fun z => z.val.1) (e₁ n x),
      fun n x => congrArg (fun z => z.val.2) (e₁ n x),
      fun n x => congrArg (fun z => z.val.1) (e₂ n x),
      fun n x => congrArg (fun z => z.val.2) (e₂ n x)⟩
  · intro A B C f g _
    refine ⟨strictPullback f g, strictPullbackFst f g, strictPullbackSnd f g, CochainMap.id _,
      equalHom _ _ (fun _ x => x.property), (fun _ _ => rfl), (fun _ _ => rfl), ?_⟩
    intro n
    exact ⟨fun _ _ h => h, fun y hy => ⟨y, hy, by
      change IsCoboundary (strictPullback f g) n (y + -y)
      rw [add_neg_cancel]
      cases n with
      | zero => rfl
      | succ n => exact ⟨0, map_zero (dm (strictPullback f g) n)⟩⟩⟩
