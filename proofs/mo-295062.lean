import OMAStatements.S_mo_295062
import Mathlib

open OMA.S_mo_295062

namespace OMA.P_mo_295062

variable (C : ExactCat)

lemma addZero {A B : C.Obj} (f : C.Hom A B) : C.add f (C.zeroHom A B) = f := by
  rw [C.add_comm, C.zero_add]

lemma fi {A B X : C.Obj} (f : C.Hom X A) :
    C.comp (C.fst A B) (C.comp (C.inl A B) f) = f := by
  rw [← C.comp_assoc, C.fst_inl, C.id_comp]

lemma fr {A B X : C.Obj} (f : C.Hom X B) :
    C.comp (C.fst A B) (C.comp (C.inr A B) f) = C.zeroHom X A := by
  rw [← C.comp_assoc, C.fst_inr, C.comp_zero]

lemma si {A B X : C.Obj} (f : C.Hom X A) :
    C.comp (C.snd A B) (C.comp (C.inl A B) f) = C.zeroHom X B := by
  rw [← C.comp_assoc, C.snd_inl, C.comp_zero]

lemma sr {A B X : C.Obj} (f : C.Hom X B) :
    C.comp (C.snd A B) (C.comp (C.inr A B) f) = f := by
  rw [← C.comp_assoc, C.snd_inr, C.id_comp]

def splitIso {A B D : C.Obj} (i : C.Hom A B) (p : C.Hom B D)
    (r : C.Hom B A) (s : C.Hom D B)
    (hri : C.comp r i = C.id A) (hps : C.comp p s = C.id D)
    (hrs : C.comp r s = C.zeroHom D A)
    (hpi : C.comp p i = C.zeroHom A D)
    (hsum : C.add (C.comp i r) (C.comp s p) = C.id B) :
    Iso C (C.biproduct A D) B where
  hom := C.add (C.comp i (C.fst A D)) (C.comp s (C.snd A D))
  inv := C.add (C.comp (C.inl A D) r) (C.comp (C.inr A D) p)
  hom_inv := by
    simp only [C.add_comp,C.comp_add,C.comp_assoc,fi,fr,si,sr,C.zero_comp,addZero,C.zero_add,hsum]
  inv_hom := by
    simp only [C.add_comp,C.comp_add,C.comp_assoc]
    rw [← C.comp_assoc r i,hri,C.id_comp,← C.comp_assoc r s,hrs,C.comp_zero,
        ← C.comp_assoc p i,hpi,C.comp_zero,← C.comp_assoc p s,hps,C.id_comp]
    simp only [C.zero_comp,addZero,C.zero_add,C.biproduct_id]

lemma backRel (hs : AllExactSplit C) {x y} (h : ExactRel C x y) : MonoidalRel C x y := by
  induction h with
  | refl x => exact .refl x
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | iso h₁ h₂ => exact .iso h₁ h₂
  | cancel A B E => exact .cancel A B E
  | add_cong _ _ ih₁ ih₂ => exact .add_cong ih₁ ih₂
  | exact i p he =>
    obtain ⟨r,s,hri,hps,hrs,hss⟩ := hs i p he
    exact .iso ⟨(splitIso C i p r s hri hps hrs (C.exact_comp_zero he) hss).symm⟩ ⟨Iso.refl C C.zeroObj⟩

lemma comparison : Function.Surjective (compK0 C) ∧
    (AllExactSplit C → Function.Bijective (compK0 C)) := by
  have surj : Function.Surjective (compK0 C) := by
    intro y
    induction y using Quot.ind with
    | _ p => exact ⟨k0MonMk C p,rfl⟩
  refine ⟨surj,fun hs => ⟨?_,surj⟩⟩
  let inverse : K0Exact C → K0Monoidal C :=
    Quot.lift (k0MonMk C) (fun _ _ h => Quot.sound (backRel C hs h))
  intro x y h
  have hl (z : K0Monoidal C) : inverse (compK0 C z) = z := by
    induction z using Quot.ind with | _ p => rfl
  simpa only [hl] using congrArg inverse h

lemma isoExt {A B : C.Obj} (u v : Iso C A B) (h : u.hom = v.hom) : u = v := by
  have hi : u.inv = v.inv := calc
    u.inv = C.comp u.inv (C.id B) := (C.comp_id _).symm
    _ = C.comp u.inv (C.comp v.hom v.inv) := by rw [v.hom_inv]
    _ = v.inv := by rw [← h,← C.comp_assoc,u.inv_hom,C.id_comp]
  cases u; cases v; cases h; cases hi; rfl

lemma sExt {E F : S2Obj C} (u v : S2Iso C E F)
    (ha : u.isoA.hom = v.isoA.hom) (hb : u.isoB.hom = v.isoB.hom)
    (hd : u.isoD.hom = v.isoD.hom) : u = v := by
  have ha' := isoExt C _ _ ha
  have hb' := isoExt C _ _ hb
  have hd' := isoExt C _ _ hd
  cases u; cases v; cases ha'; cases hb'; cases hd'; rfl

lemma cols {A D X : C.Obj} (f g : C.Hom (C.biproduct A D) X)
    (hl : C.comp f (C.inl A D) = C.comp g (C.inl A D))
    (hr : C.comp f (C.inr A D) = C.comp g (C.inr A D)) : f = g := by
  calc
    f = C.comp f (C.id _) := (C.comp_id _).symm
    _ = C.comp g (C.id _) := by rw [← C.biproduct_id,C.comp_add,C.comp_add,← C.comp_assoc,hl,← C.comp_assoc,hr,C.comp_assoc,C.comp_assoc]
    _ = g := C.comp_id _

lemma shearZero (A D : C.Obj) :
    shearIso C A D (C.zeroHom D A) = S2Iso.id C (phi2Obj C A D) := by
  apply sExt C
  · rfl
  · dsimp [shearIso,S2Iso.id,Iso.refl,phi2Obj]
    simp only [C.comp_zero,C.zero_comp,addZero]
  · rfl

lemma shearAdd (A D : C.Obj) (h k : C.Hom D A) :
    shearIso C A D (C.add h k) = S2Iso.comp C (shearIso C A D h) (shearIso C A D k) := by
  apply sExt C _ _
  · exact (C.id_comp _).symm
  · dsimp [shearIso,S2Iso.comp,Iso.trans,phi2Obj]
    simp only [C.comp_add,C.add_comp,C.comp_assoc,C.id_comp,C.comp_id,si,C.zero_comp,addZero,C.add_assoc]
  · exact (C.id_comp _).symm

lemma essential (hs : AllExactSplit C) (E : S2Obj C) :
    Nonempty (S2Iso C (phi2Obj C E.A E.D) E) := by
  obtain ⟨r,s,hri,hps,hrs,hsum⟩ := hs E.i E.p E.exact
  have hpi := C.exact_comp_zero E.exact
  refine ⟨⟨Iso.refl C E.A,splitIso C E.i E.p r s hri hps hrs hpi hsum,Iso.refl C E.D,?_,?_⟩⟩
  · dsimp [splitIso,phi2Obj,Iso.refl]
    simp only [C.add_comp,C.comp_assoc,C.fst_inl,C.snd_inl,C.zero_comp,C.comp_id,addZero]
  · dsimp [splitIso,phi2Obj,Iso.refl]
    rw [C.comp_add,← C.comp_assoc,hpi,C.comp_zero,C.zero_add,← C.comp_assoc,hps,C.id_comp]

lemma factor (A D : C.Obj) (u : S2Iso C (phi2Obj C A D) (phi2Obj C A D)) :
    ∃! h : C.Hom D A, u = S2Iso.comp C (shearIso C A D h) (phi2Iso C (retract2Iso C u)) := by
  let a : C.Hom A A := u.isoA.hom
  let d : C.Hom D D := u.isoD.hom
  let v : C.Hom D D := u.isoD.inv
  let f : C.Hom (C.biproduct A D) (C.biproduct A D) := u.isoB.hom
  let k := C.comp (C.fst A D) (C.comp f (C.inr A D))
  have hv : C.comp v d = C.id D := u.isoD.inv_hom
  have hd : C.comp d v = C.id D := u.isoD.hom_inv
  have hl : C.comp f (C.inl A D) = C.comp (C.inl A D) a := u.comm_left
  have hr : C.comp (C.snd A D) f = C.comp d (C.snd A D) := u.comm_right
  have hf : C.comp f (C.inr A D) = C.add (C.comp (C.inl A D) k) (C.comp (C.inr A D) d) := by
    calc
      _ = C.comp (C.id _) (C.comp f (C.inr A D)) := (C.id_comp _).symm
      _ = _ := by
        rw [← C.biproduct_id,C.add_comp,C.comp_assoc,C.comp_assoc]
        change C.add (C.comp (C.inl A D) k) _ = _
        rw [← C.comp_assoc (C.snd A D),hr,C.comp_assoc,C.snd_inr,C.comp_id]
  let g (h : C.Hom D A) : S2Iso C (phi2Obj C A D) (phi2Obj C A D) := S2Iso.comp C (shearIso C A D h) (phi2Iso C (retract2Iso C u))
  have gl (h : C.Hom D A) : C.comp (g h).isoB.hom (C.inl A D) = C.comp (C.inl A D) a := by
    change C.comp (C.comp (C.add (C.id _) (C.comp (C.inl A D) (C.comp h (C.snd A D))))
      (biproductMap C a d)) (C.inl A D) = _
    simp only [biproductMap,C.comp_assoc,C.add_comp,C.comp_add,C.fst_inl,C.snd_inl,C.id_comp,C.comp_id,C.zero_comp,C.comp_zero,addZero,C.zero_add,si]
  have gr (h : C.Hom D A) : C.comp (g h).isoB.hom (C.inr A D) =
      C.add (C.comp (C.inr A D) d) (C.comp (C.inl A D) (C.comp h d)) := by
    change C.comp (C.comp (C.add (C.id _) (C.comp (C.inl A D) (C.comp h (C.snd A D))))
      (biproductMap C a d)) (C.inr A D) = _
    simp only [biproductMap,C.comp_assoc,C.add_comp,C.comp_add,C.fst_inr,C.snd_inr,C.id_comp,C.comp_id,C.zero_comp,C.comp_zero,addZero,C.zero_add,si,sr]
  refine ⟨C.comp k v,?_,?_⟩
  · change u = g (C.comp k v)
    apply sExt C
    · exact (C.id_comp _).symm
    · apply cols C
      · exact hl.trans (gl _).symm
      · have hEq : C.add (C.comp (C.inl A D) k) (C.comp (C.inr A D) d) =
            C.add (C.comp (C.inr A D) d) (C.comp (C.inl A D) (C.comp (C.comp k v) d)) := by
          rw [C.comp_assoc,hv,C.comp_id,C.add_comm]
        exact hf.trans (hEq.trans (gr (C.comp k v)).symm)
    · exact (C.id_comp _).symm
  · intro h hh
    change u = g h at hh
    have hc := congrArg (fun w : S2Iso C (phi2Obj C A D) (phi2Obj C A D) =>
      C.comp (C.fst A D) (C.comp w.isoB.hom (C.inr A D))) hh
    change k = C.comp (C.fst A D) (C.comp (g h).isoB.hom (C.inr A D)) at hc
    have hc' := hc.trans (congrArg (fun z : C.Hom D (C.biproduct A D) => C.comp (C.fst A D) z) (gr h))
    change k = C.comp (C.fst A D) (C.add (C.comp (C.inr A D) d) (C.comp (C.inl A D) (C.comp h d))) at hc'
    rw [C.comp_add,fr,fi,C.zero_add] at hc'
    rw [hc',C.comp_assoc,hd,C.comp_id]

lemma observable (f : C.Obj → Int) (hi : ∀ {A B}, Iso C A B → f A = f B)
    (ha : ∀ A B, f (C.biproduct A B) = f A + f B) :
    ∀ {x y}, MonoidalRel C x y → f x.1 - f x.2 = f y.1 - f y.2 := by
  intro x y h
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | iso h₁ h₂ => obtain ⟨e₁⟩ := h₁; obtain ⟨e₂⟩ := h₂; simp only [hi e₁,hi e₂]
  | cancel => simp only [ha]; omega
  | add_cong _ _ ih₁ ih₂ => simp only [ha] at *; omega

lemma f2split : AllExactSplit f2VecCat := by
  intro A B D i p he
  obtain ⟨r,s,hr,hs,hrs,hsum⟩ := he
  refine ⟨r,s,?_,?_,?_,?_⟩
  all_goals change F2Lin.mk _ _ _ = F2Lin.mk _ _ _; congr; funext x
  · exact hr x
  · exact hs x
  · exact hrs x
  · funext j; exact hsum x j

lemma f2iso {A B : Nat} (e : Iso f2VecCat A B) : A = B := by
  let eqv : (Fin A → Bool) ≃ (Fin B → Bool) :=
    ⟨e.hom.toFun,e.inv.toFun,
      fun x => congrArg (fun g : F2Lin A A => g.toFun x) e.inv_hom,
      fun x => congrArg (fun g : F2Lin B B => g.toFun x) e.hom_inv⟩
  have h := Fintype.card_congr eqv
  exact Nat.pow_right_injective (a := 2) (by decide) (by simpa using h)

lemma f2nonzero : k0MonMk f2VecCat (f2One,f2Zero) ≠ k0MonMk f2VecCat (f2Zero,f2Zero) := by
  let obs : K0Monoidal f2VecCat → Int :=
    Quot.lift (fun p => Int.ofNat p.1 - Int.ofNat p.2)
      (fun _ _ h => observable f2VecCat Int.ofNat (fun e => congrArg Int.ofNat (f2iso e))
        (by intro A B; exact Int.natCast_add (show Nat from A) (show Nat from B)) h)
  intro h
  have hh := congrArg obs h
  change (1 : Int) - 0 = 0 - 0 at hh
  omega

lemma f2shear : ∃ h : f2VecCat.Hom f2One f2One, shearIso f2VecCat f2One f2One h ≠
          S2Iso.id f2VecCat (phi2Obj f2VecCat f2One f2One) := by
  refine ⟨f2VecCat.id _,?_⟩
  intro h
  have h' := congrArg (fun u : S2Iso f2VecCat (phi2Obj f2VecCat f2One f2One)
    (phi2Obj f2VecCat f2One f2One) => u.isoB.hom.toFun (fun j => j.val == 1) ⟨0,show 0 < 2 by decide⟩) h
  change true = false at h'
  exact Bool.noConfusion h'

def Torsion (p : Nat × Nat) := {x : Z4Carrier p // z4Add x x = z4Zero p}

def torsionEqv (p : Nat × Nat) : Torsion p ≃ ((Fin p.1 → Fin 2) × (Fin p.2 → Fin 2)) where
  toFun x := (x.val.1, fun j => ⟨(x.val.2 j).val / 2, by have := (x.val.2 j).isLt; omega⟩)
  invFun y := ⟨(y.1,fun j => ⟨2 * (y.2 j).val, by have := (y.2 j).isLt; omega⟩),by
    apply Prod.ext <;> funext j <;> apply Fin.ext
    · dsimp [z4Add,z4Zero]; omega
    · dsimp [z4Add,z4Zero]; omega⟩
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext j
      apply Fin.ext
      have h := congrArg (fun y : Z4Carrier p => (y.2 j).val) x.property
      change ((x.val.2 j).val + (x.val.2 j).val) % 4 = 0 at h
      change 2 * ((x.val.2 j).val / 2) = (x.val.2 j).val
      have := (x.val.2 j).isLt
      omega
  right_inv y := by
    apply Prod.ext
    · rfl
    · funext j
      apply Fin.ext
      change 2 * (y.2 j).val / 2 = (y.2 j).val
      omega

def torsionMap {p q : Nat × Nat} (e : Z4Hom p q) (x : Torsion p) : Torsion q :=
  ⟨e.toFun x.val,by rw [← e.map_add,x.property,e.map_zero]⟩

def torsionIso {p q : Nat × Nat} (e : Iso z4ModCat p q) : Torsion p ≃ Torsion q where
  toFun := torsionMap e.hom
  invFun := torsionMap e.inv
  left_inv x := by
    apply Subtype.ext
    exact congrArg (fun g : Z4Hom p p => g.toFun x.val) e.inv_hom
  right_inv x := by
    apply Subtype.ext
    exact congrArg (fun g : Z4Hom q q => g.toFun x.val) e.hom_inv

lemma torsionCard (p : Nat × Nat) : Nat.card (Torsion p) = 2 ^ (p.1 + p.2) := by
  rw [Nat.card_congr (torsionEqv p),Nat.card_eq_fintype_card]
  simp [pow_add]

lemma z4iso {p q : Nat × Nat} (e : Iso z4ModCat p q) : p.1 + p.2 = q.1 + q.2 := by
  have h := Nat.card_congr (torsionIso e)
  rw [torsionCard,torsionCard] at h
  exact Nat.pow_right_injective (a := 2) (by decide) h

abbrev c2 : Nat × Nat := (1,0)

def inclusion : Z4Hom c2 (0,1) where
  toFun x := (Fin.elim0,fun _ => ⟨2 * (x.1 0).val,by have := (x.1 0).isLt; omega⟩)
  map_zero := by
    apply Prod.ext
    · funext j; exact Fin.elim0 j
    · rfl
  map_add := by
    intro x y
    apply Prod.ext
    · funext j; exact Fin.elim0 j
    · funext j; apply Fin.ext
      change 2 * (((x.1 0).val + (y.1 0).val) % 2) = (2 * (x.1 0).val + 2 * (y.1 0).val) % 4
      omega

def projection : Z4Hom (0,1) c2 where
  toFun x := (fun _ => ⟨(x.2 0).val % 2,by omega⟩,Fin.elim0)
  map_zero := by
    apply Prod.ext
    · rfl
    · funext j; exact Fin.elim0 j
  map_add := by
    intro x y
    apply Prod.ext
    · funext j; apply Fin.ext
      change (((x.2 0).val + (y.2 0).val) % 4) % 2 =
        ((x.2 0).val % 2 + (y.2 0).val % 2) % 2
      omega
    · funext j; exact Fin.elim0 j

lemma exampleExact : z4ModCat.IsExact inclusion projection := by
  change (∀ x, projection.toFun (inclusion.toFun x) = z4Zero c2) ∧
    (∀ x₁ x₂, inclusion.toFun x₁ = inclusion.toFun x₂ → x₁ = x₂) ∧
    (∀ y, ∃ z, projection.toFun z = y) ∧
    (∀ z, projection.toFun z = z4Zero c2 → ∃ x, inclusion.toFun x = z)
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    apply Prod.ext
    · funext j; apply Fin.ext
      change (2 * (x.1 0).val) % 2 = 0
      omega
    · funext j; exact Fin.elim0 j
  · intro x y h
    apply Prod.ext
    · funext j
      have hj : j = 0 := Subsingleton.elim _ _
      rw [hj]
      apply Fin.ext
      have hh := congrArg (fun z : Z4Carrier (0,1) => (z.2 0).val) h
      change 2 * (x.1 0).val = 2 * (y.1 0).val at hh
      omega
    · funext j; exact Fin.elim0 j
  · intro y
    refine ⟨(Fin.elim0,fun _ => ⟨(y.1 0).val,by have := (y.1 0).isLt; omega⟩),?_⟩
    apply Prod.ext
    · funext j
      have hj : j = 0 := Subsingleton.elim _ _
      rw [hj]
      apply Fin.ext
      change (y.1 0).val % 2 = (y.1 0).val
      have := (y.1 0).isLt
      omega
    · funext j; exact Fin.elim0 j
  · intro z hz
    have hh := congrArg (fun y : Z4Carrier c2 => (y.1 0).val) hz
    change (z.2 0).val % 2 = 0 at hh
    refine ⟨(fun _ => ⟨(z.2 0).val / 2,by have := (z.2 0).isLt; omega⟩,Fin.elim0),?_⟩
    apply Prod.ext
    · funext j; exact Fin.elim0 j
    · funext j
      have hj : j = 0 := Subsingleton.elim _ _
      rw [hj]
      apply Fin.ext
      change 2 * ((z.2 0).val / 2) = (z.2 0).val
      omega

def zObs (p : Nat × Nat) : Int := (p.1 : Int) + (p.2 : Int)

lemma z4nonzero : k0MonMk z4ModCat (z4C4,z4ZeroObj) ≠ k0MonMk z4ModCat (z4C2C2,z4ZeroObj) := by
  let obs : K0Monoidal z4ModCat → Int :=
    Quot.lift (fun p => zObs p.1 - zObs p.2)
      (fun _ _ h => observable z4ModCat zObs
        (by intro A B e; have h := congrArg (fun n : Nat => (n : Int)) (z4iso e); simpa only [zObs,Int.natCast_add] using h)
        (by intro A B; change zObs (A.1+B.1,A.2+B.2) = _; simp only [zObs,Int.natCast_add]; ring) h)
  intro h
  have hh := congrArg obs h
  change (1 : Int) - 0 = 2 - 0 at hh
  omega

lemma z4nonsplit : ¬ AllExactSplit z4ModCat := by
  intro h
  obtain ⟨r,s,hr,hs,hrs,hss⟩ := h _ _ exampleExact
  have e := splitIso z4ModCat inclusion projection r s hr hs hrs (z4ModCat.exact_comp_zero exampleExact) hss
  have contra := z4iso e
  change 2 = 1 at contra
  omega

lemma z4eq : compK0 z4ModCat (k0MonMk z4ModCat (z4C4,z4ZeroObj)) =
    compK0 z4ModCat (k0MonMk z4ModCat (z4C2C2,z4ZeroObj)) := by
  exact Quot.sound (ExactRel.exact (C := z4ModCat) inclusion projection exampleExact)

end OMA.P_mo_295062

open OMA.P_mo_295062

theorem OMA.solution : type_of% @OMA.S_mo_295062.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro C
    refine ⟨rfl,?_,comparison C⟩
    intro x y
    induction x using Quot.ind with | _ x =>
      induction y using Quot.ind with | _ y => rfl
  · intro C
    refine ⟨fun _ _ => rfl,fun _ => rfl,?_,essential C⟩
    intro A D
    refine ⟨fun _ => rfl,shearZero C A D,shearAdd C A D,?_⟩
    exact factor C A D
  · exact ⟨f2split,f2nonzero,(comparison f2VecCat).2 f2split,f2shear⟩
  · exact ⟨z4nonsplit,z4nonzero,z4eq⟩
