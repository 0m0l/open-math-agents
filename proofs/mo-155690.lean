import OMAStatements.S_mo_155690
import Mathlib
-- Credit: @pankajarm

namespace OMA.X240w2D

open OMA.S_mo_155690

theorem i0proj {Obj : Type} (S : A1SiteData Obj) (F : Presheaf S) (X : Obj) (a : F.val X) :
    F.map (S.i0 X) (F.map (S.proj X) a) = a := by
  rw [← F.map_comp, S.proj_i0, F.map_id]

theorem i1proj {Obj : Type} (S : A1SiteData Obj) (F : Presheaf S) (X : Obj) (a : F.val X) :
    F.map (S.i1 X) (F.map (S.proj X) a) = a := by
  rw [← F.map_comp, S.proj_i1, F.map_id]

theorem p1a {Obj : Type} (S : A1SiteData Obj) (F : Presheaf S) :
    (IsA1Invariant F ↔
        ∀ X : Obj,
          (∀ a : F.val X, F.map (S.i0 X) (F.map (S.proj X) a) = a) ∧
          (∀ b : F.val (S.cyl X), F.map (S.proj X) (F.map (S.i0 X) b) = b)) := by
  constructor
  · intro h X
    refine ⟨i0proj S F X, fun b => ?_⟩
    obtain ⟨a, rfl⟩ := (h X).2 b
    rw [i0proj]
  · intro h X
    refine ⟨fun a b hab => ?_, fun b => ⟨_, (h X).2 b⟩⟩
    rw [← i0proj S F X a, hab, i0proj]

theorem p1b {Obj : Type} (S : A1SiteData Obj) (F : Presheaf S) (h : IsA1Invariant F) :
    (∀ (X : Obj) (b : F.val (S.cyl X)), F.map (S.i0 X) b = F.map (S.i1 X) b) ∧
    (∀ {X Y : Obj} (f g : S.Hom X Y),
      ElemA1Homotopic f g → ∀ a : F.val Y, F.map f a = F.map g a) := by
  have key : ∀ (X : Obj) (b : F.val (S.cyl X)), F.map (S.i0 X) b = F.map (S.i1 X) b := by
    intro X b
    obtain ⟨a, rfl⟩ := (h X).2 b
    rw [i0proj, i1proj]
  refine ⟨key, ?_⟩
  intro X Y f g ⟨H, h0, h1⟩ a
  rw [← h0, ← h1, F.map_comp, F.map_comp, key]

theorem p1c {Obj : Type} (S : A1SiteData Obj) (F : Presheaf S) (h : ProjectionsInverted S) :
    IsA1Invariant F := by
  intro X
  obtain ⟨s, hs1, hs2⟩ := h X
  refine ⟨fun a b hab => ?_, fun b => ⟨F.map s b, ?_⟩⟩
  · have e : ∀ c : F.val X, F.map s (F.map (S.proj X) c) = c := by
      intro c; rw [← F.map_comp, hs1, F.map_id]
    rw [← e a, hab, e]
  · rw [← F.map_comp, hs2, F.map_id]

theorem part1 : Part1A1Invariance := by
  refine ⟨fun S F => ⟨p1a S F, p1b S F⟩, fun S F h => p1c S F h, ?_, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have := congrFun hc 1
    simp [constPoly, polyT] at this
  · intro p q h
    exact Int.eq_one_or_neg_one_of_mul_eq_one h
  · intro p q
    rfl

def bij1 (X : Type) (Y : PointedType) : Bijection (PointedMap (addBasepoint X) Y) (X → Y.Carrier) where
  toFun f := fun x => f.toFun (some x)
  invFun g := ⟨fun o => Option.elim o Y.pt g, rfl⟩
  left_inv f := by
    obtain ⟨f, hf⟩ := f
    congr 1
    funext o
    cases o with
    | none => exact hf.symm
    | some x => rfl
  right_inv g := rfl

def smashL (X : PointedType) : (smashProd sphereZero X).Carrier → X.Carrier :=
  Quot.lift (fun p : Option Unit × X.Carrier => Option.elim p.1 X.pt (fun _ => p.2)) (by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
    rcases h with h | ⟨ha, hb⟩
    · rw [h]
    · have e1 : Option.elim a1 X.pt (fun _ => a2) = X.pt := by
        rcases ha with ha | ha
        · simp only at ha; subst ha; rfl
        · simp only at ha; subst ha; cases a1 <;> rfl
      have e2 : Option.elim b1 X.pt (fun _ => b2) = X.pt := by
        rcases hb with hb | hb
        · simp only at hb; subst hb; rfl
        · simp only at hb; subst hb; cases b1 <;> rfl
      simp only
      rw [e1, e2])

def bij2 (X : PointedType) : Bijection (smashProd sphereZero X).Carrier X.Carrier where
  toFun := smashL X
  invFun x := Quot.mk _ (some (), x)
  left_inv q := by
    induction q using Quot.ind with
    | mk p =>
      obtain ⟨o, x⟩ := p
      cases o with
      | none =>
        apply Quot.sound
        right
        exact ⟨Or.inr rfl, Or.inl rfl⟩
      | some u => rfl
  right_inv x := rfl

def pairF (X Y : Type) : Option X × Option Y → Option (X × Y)
  | (some x, some y) => some (x, y)
  | _ => none

theorem pairF_deg (X Y : Type) (u : Option X) (v : Option Y) (h : u = none ∨ v = none) :
    pairF X Y (u, v) = none := by
  rcases h with h | h <;> subst h
  · rfl
  · cases u <;> rfl

def smashR (X Y : Type) :
    (smashProd (addBasepoint X) (addBasepoint Y)).Carrier → (addBasepoint (X × Y)).Carrier :=
  Quot.lift (pairF X Y) (by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
    rcases h with h | ⟨ha, hb⟩
    · rw [h]
    · exact (pairF_deg X Y a1 a2 ha).trans (pairF_deg X Y b1 b2 hb).symm)

def bij3 (X Y : Type) : Bijection (addBasepoint (X × Y)).Carrier
    (smashProd (addBasepoint X) (addBasepoint Y)).Carrier where
  toFun o := match o with
    | none => (smashProd (addBasepoint X) (addBasepoint Y)).pt
    | some (x, y) => Quot.mk _ (some x, some y)
  invFun := smashR X Y
  left_inv o := by
    cases o with
    | none => rfl
    | some p => rfl
  right_inv q := by
    induction q using Quot.ind with
    | mk p =>
      obtain ⟨u, v⟩ := p
      cases u with
      | none =>
        apply Quot.sound
        right
        exact ⟨Or.inl rfl, Or.inl rfl⟩
      | some x =>
        cases v with
        | none =>
          apply Quot.sound
          right
          exact ⟨Or.inl rfl, Or.inr rfl⟩
        | some y => rfl

theorem part2 : Part2PointedVsUnpointed := by
  refine ⟨fun X Y => ⟨bij1 X Y⟩, ⟨fun X => ⟨⟨⟨fun _ => X.pt, rfl⟩, fun g => ?_⟩,
    ⟨⟨fun _ => (), rfl⟩, fun g => ?_⟩⟩, fun ⟨f⟩ => (f ()).elim⟩,
    ⟨fun X => ⟨bij2 X⟩, fun X Y => ⟨bij3 X Y⟩⟩, ?_, ?_, ?_, ⟨S3.r, rfl⟩⟩
  · obtain ⟨g, hg⟩ := g
    congr 1
    funext u
    exact hg
  · obtain ⟨g, hg⟩ := g
    congr 1
  · intro a b c
    cases a <;> cases b <;> cases c <;> rfl
  · intro a
    cases a <;> rfl
  · decide

end OMA.X240w2D

open OMA.X240w2D in
theorem OMA.solution : type_of% @OMA.S_mo_155690.main := ⟨part1, part2⟩
