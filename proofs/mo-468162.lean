import OMAStatements.S_mo_468162

open OMA.S_mo_468162

namespace OMA_mo_468162

universe u

/-! ### Section 1: Basic helper lemmas for `Cat`, `ExhibitsTrunc`, `IsLimitCone`, `PostnikovPretower` -/

private lemma pretowerMor_ext {C : PostnikovCat.{u}} {S T : PostnikovPretower C}
    {f g : PretowerMor S T} (h : ∀ n, f.app n = g.app n) : f = g := by
  cases f; cases g
  have happ : (fun n => _) = (fun n => _) := funext h
  congr 1

private lemma isIso_id {C : Cat.{u}} (X : C.Obj) : IsIso (C.id X) :=
  ⟨C.id X, C.id_comp _, C.id_comp _⟩

private lemma isIso_comp {C : Cat.{u}} {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z}
    (hg : IsIso g) (hf : IsIso f) : IsIso (C.comp g f) := by
  rcases hg with ⟨g', hg'1, hg'2⟩
  rcases hf with ⟨f', hf'1, hf'2⟩
  refine ⟨C.comp f' g', ?_, ?_⟩
  · calc C.comp (C.comp f' g') (C.comp g f)
        = C.comp f' (C.comp (C.comp g' g) f) := by rw [C.assoc, ← C.assoc g' g f]
      _ = C.comp f' f := by rw [hg'1, C.id_comp]
      _ = C.id X := hf'1
  · calc C.comp (C.comp g f) (C.comp f' g')
        = C.comp g (C.comp (C.comp f f') g') := by rw [C.assoc, ← C.assoc f f' g']
      _ = C.comp g g' := by rw [hf'2, C.id_comp]
      _ = C.id Z := hg'2

private lemma isIso_symm {C : Cat.{u}} {X Y : C.Obj} {f : C.Hom X Y} {g : C.Hom Y X}
    (h1 : C.comp g f = C.id X) (h2 : C.comp f g = C.id Y) : IsIso g :=
  ⟨f, h2, h1⟩

private lemma isTrunc_of_le (C : PostnikovCat.{u}) {m n : Nat} (h : m ≤ n) {X : C.Obj}
    (hX : C.IsTrunc m X) : C.IsTrunc n X := by
  induction h with
  | refl => exact hX
  | step _ ih => exact C.isTrunc_mono ih

private lemma exhibitsTrunc_unique_iso (C : PostnikovCat.{u}) (n : Nat) {X Y Z : C.Obj}
    {p : C.Hom X Y} {q : C.Hom X Z}
    (hp : ExhibitsTrunc C n p) (hq : ExhibitsTrunc C n q) :
    ∃ (e : C.Hom Y Z) (e' : C.Hom Z Y),
      C.comp e p = q ∧ C.comp e' q = p ∧ C.comp e' e = C.id Y ∧ C.comp e e' = C.id Z := by
  rcases hp.2 Z hq.1 q with ⟨e, he, he_uniq⟩
  rcases hq.2 Y hp.1 p with ⟨e', he', he'_uniq⟩
  have h1 : C.comp e' e = C.id Y := by
    have hcomp : C.comp (C.comp e' e) p = p := by rw [C.assoc, he, he']
    have hid : C.comp (C.id Y) p = p := C.id_comp p
    rcases hp.2 Y hp.1 p with ⟨u, _, hu_uniq⟩
    exact (hu_uniq _ hcomp).trans (hu_uniq _ hid).symm
  have h2 : C.comp e e' = C.id Z := by
    have hcomp : C.comp (C.comp e e') q = q := by rw [C.assoc, he', he]
    have hid : C.comp (C.id Z) q = q := C.id_comp q
    rcases hq.2 Z hq.1 q with ⟨u, _, hu_uniq⟩
    exact (hu_uniq _ hcomp).trans (hu_uniq _ hid).symm
  exact ⟨e, e', he, he', h1, h2⟩

private lemma exhibitsTrunc_comp_iso (C : PostnikovCat.{u}) (n : Nat) {X Y Z : C.Obj}
    {p : C.Hom X Y} {e : C.Hom Y Z} (hp : ExhibitsTrunc C n p)
    (he : IsIso e) (hZ : C.IsTrunc n Z) :
    ExhibitsTrunc C n (C.comp e p) := by
  rcases he with ⟨e', he'1, he'2⟩
  refine ⟨hZ, fun W hW f => ?_⟩
  rcases hp.2 W hW f with ⟨g, hg, hg_uniq⟩
  refine ⟨C.comp g e', ?_, ?_⟩
  · rw [C.assoc, ← C.assoc e' e p, he'1, C.id_comp, hg]
  · intro g' hg'
    have h1 : C.comp (C.comp g' e) p = f := by rw [C.assoc]; exact hg'
    have h2 : C.comp g' e = g := hg_uniq _ h1
    calc g' = C.comp g' (C.id Z) := (C.comp_id g').symm
      _ = C.comp g' (C.comp e e') := by rw [he'2]
      _ = C.comp (C.comp g' e) e' := (C.assoc _ _ _).symm
      _ = C.comp g e' := by rw [h2]

private lemma isLimitCone_of_iso {C : Cat.{u}} {T : Tower C} {L₁ L₂ : C.Obj}
    {c₁ : Cone T L₁} {c₂ : Cone T L₂} (hc₁ : IsLimitCone c₁)
    (e : C.Hom L₂ L₁) (he : IsIso e) (hcomm : ∀ n, C.comp (c₁.leg n) e = c₂.leg n) :
    IsLimitCone c₂ := by
  rcases he with ⟨e', he'1, he'2⟩
  intro W d
  rcases hc₁ W d with ⟨u, hu, hu_uniq⟩
  refine ⟨C.comp e' u, ?_, ?_⟩
  · intro n
    rw [← hcomm n, C.assoc, ← C.assoc e e' u, he'2, C.id_comp, hu n]
  · intro u' hu'
    have h1 : C.comp e u' = u := hu_uniq (C.comp e u') (fun n => by
      rw [← C.assoc, hcomm n, hu' n])
    calc u' = C.comp (C.id L₂) u' := (C.id_comp u').symm
      _ = C.comp (C.comp e' e) u' := by rw [he'1]
      _ = C.comp e' (C.comp e u') := C.assoc _ _ _
      _ = C.comp e' u := by rw [h1]

private lemma isLimitCone_limCone (C : PostnikovCat.{u}) (T : Tower C.toCat) :
    IsLimitCone (C.limCone T) := by
  intro W d
  exact ⟨C.limLift d, C.limLift_comp d, C.limLift_uniq d⟩

private lemma isIso_limLift_of_isLimitCone (C : PostnikovCat.{u}) {T : Tower C.toCat}
    {X : C.Obj} {c : Cone T X} (hc : IsLimitCone c) :
    IsIso (C.limLift c) := by
  rcases hc (C.limObj T) (C.limCone T) with ⟨v, hv, hv_uniq⟩
  refine ⟨v, ?_, ?_⟩
  · have h1 : ∀ n, C.comp (c.leg n) (C.comp v (C.limLift c)) = c.leg n := fun n => by
      rw [← C.assoc, hv n, C.limLift_comp]
    have h2 : ∀ n, C.comp (c.leg n) (C.id X) = c.leg n := fun n => C.comp_id _
    rcases hc X c with ⟨u, _, hu_uniq⟩
    exact (hu_uniq _ h1).trans (hu_uniq _ h2).symm
  · have h1 : ∀ n, C.comp ((C.limCone T).leg n) (C.comp (C.limLift c) v) = (C.limCone T).leg n := fun n => by
      rw [← C.assoc, C.limLift_comp, hv n]
    have h2 : ∀ n, C.comp ((C.limCone T).leg n) (C.id (C.limObj T)) = (C.limCone T).leg n := fun n => C.comp_id _
    exact (C.limLift_uniq (C.limCone T) _ h1).trans (C.limLift_uniq (C.limCone T) _ h2).symm

/-! ### Section 2: Conjunct 1 — HTT Proposition 5.5.6.26 -/

private def canonTower (C : PostnikovCat.{u}) (X : C.Obj) : PostnikovPretower C where
  toTower := {
    obj := fun n => C.truncObj n X
    proj := fun n => C.truncLift (n + 1) (C.isTrunc_mono (C.trunc_isTrunc n X)) (C.truncUnit n X)
  }
  exhibits := fun n => by
    refine ⟨C.trunc_isTrunc n X, fun Z hZ f => ?_⟩
    let g := C.truncLift n hZ (C.comp f (C.truncUnit (n + 1) X))
    refine ⟨g, ?_, ?_⟩
    · have h1 : C.comp (C.comp g (C.truncLift (n + 1) (C.isTrunc_mono (C.trunc_isTrunc n X)) (C.truncUnit n X)))
          (C.truncUnit (n + 1) X) = C.comp f (C.truncUnit (n + 1) X) := by
        rw [C.assoc, C.truncLift_comp, C.truncLift_comp]
      have h2 := C.truncLift_uniq (n + 1) (C.isTrunc_mono hZ) (C.comp f (C.truncUnit (n + 1) X))
        (C.comp g (C.truncLift (n + 1) (C.isTrunc_mono (C.trunc_isTrunc n X)) (C.truncUnit n X))) h1
      have h3 := C.truncLift_uniq (n + 1) (C.isTrunc_mono hZ) (C.comp f (C.truncUnit (n + 1) X)) f rfl
      exact h2.trans h3.symm
    · intro g' hg'
      apply C.truncLift_uniq n hZ
      calc C.comp g' (C.truncUnit n X)
          = C.comp g' (C.comp (C.truncLift (n + 1) (C.isTrunc_mono (C.trunc_isTrunc n X)) (C.truncUnit n X))
              (C.truncUnit (n + 1) X)) := by rw [C.truncLift_comp]
        _ = C.comp (C.comp g' (C.truncLift (n + 1) (C.isTrunc_mono (C.trunc_isTrunc n X)) (C.truncUnit n X)))
              (C.truncUnit (n + 1) X) := (C.assoc _ _ _).symm
        _ = C.comp f (C.truncUnit (n + 1) X) := by rw [hg']

private def canonCone (C : PostnikovCat.{u}) (X : C.Obj) : Cone (canonTower C X).toTower X where
  leg := fun n => C.truncUnit n X
  comm := fun n => C.truncLift_comp (n + 1) (C.isTrunc_mono (C.trunc_isTrunc n X)) (C.truncUnit n X)

private lemma canonCone_isPostnikovTower (C : PostnikovCat.{u}) (X : C.Obj) :
    IsPostnikovTowerCone C (canonCone C X) := fun n =>
  ⟨C.trunc_isTrunc n X, fun Z hZ f =>
    ⟨C.truncLift n hZ f, C.truncLift_comp n hZ f, C.truncLift_uniq n hZ f⟩⟩

private lemma part1 (C : PostnikovCat.{u}) :
    (∀ X : C.Obj, ∃ (T : PostnikovPretower C) (c : Cone T.toTower X), IsPostnikovTowerCone C c) ∧
    (PostnikovConvergent C →
      ∀ (X Y : C.Obj) (S T : PostnikovPretower C)
        (cX : Cone S.toTower X) (cY : Cone T.toTower Y),
        IsPostnikovTowerCone C cX → IsPostnikovTowerCone C cY →
        (∀ f g : C.Hom X Y,
          (∀ n : Nat, C.comp (cY.leg n) f = C.comp (cY.leg n) g) → f = g) ∧
        (∀ m : PretowerMor S T,
          ∃ f : C.Hom X Y, ∀ n : Nat, C.comp (m.app n) (cX.leg n) = C.comp (cY.leg n) f)) ∧
    (PostnikovEquiv C ↔ PostnikovConvergent C ∧ PretowersEffective C) := by
  have h1a : ∀ X : C.Obj, ∃ (T : PostnikovPretower C) (c : Cone T.toTower X), IsPostnikovTowerCone C c :=
    fun X => ⟨canonTower C X, canonCone C X, canonCone_isPostnikovTower C X⟩
  have h1b : PostnikovConvergent C →
      ∀ (X Y : C.Obj) (S T : PostnikovPretower C)
        (cX : Cone S.toTower X) (cY : Cone T.toTower Y),
        IsPostnikovTowerCone C cX → IsPostnikovTowerCone C cY →
        (∀ f g : C.Hom X Y,
          (∀ n : Nat, C.comp (cY.leg n) f = C.comp (cY.leg n) g) → f = g) ∧
        (∀ m : PretowerMor S T,
          ∃ f : C.Hom X Y, ∀ n : Nat, C.comp (m.app n) (cX.leg n) = C.comp (cY.leg n) f) := by
    intro hconv X Y S T cX cY _ hcY
    have hlimY : IsLimitCone cY := hconv Y T cY hcY
    constructor
    · intro f g hfg
      let d : Cone T.toTower X := {
        leg := fun n => C.comp (cY.leg n) f
        comm := fun n => by rw [← C.assoc, cY.comm n]
      }
      rcases hlimY X d with ⟨u, _, hu_uniq⟩
      exact (hu_uniq f (fun _ => rfl)).trans (hu_uniq g (fun n => (hfg n).symm)).symm
    · intro m
      let d : Cone T.toTower X := {
        leg := fun n => C.comp (m.app n) (cX.leg n)
        comm := fun n => by
          calc C.comp (T.toTower.proj n) (C.comp (m.app (n + 1)) (cX.leg (n + 1)))
              = C.comp (C.comp (T.toTower.proj n) (m.app (n + 1))) (cX.leg (n + 1)) := (C.assoc _ _ _).symm
            _ = C.comp (C.comp (m.app n) (S.toTower.proj n)) (cX.leg (n + 1)) := by rw [m.comm n]
            _ = C.comp (m.app n) (C.comp (S.toTower.proj n) (cX.leg (n + 1))) := C.assoc _ _ _
            _ = C.comp (m.app n) (cX.leg n) := by rw [cX.comm n]
      }
      rcases hlimY X d with ⟨f, hf, _⟩
      exact ⟨f, fun n => (hf n).symm⟩
  refine ⟨h1a, h1b, ?_⟩
  constructor
  · rintro ⟨F, c, hc, hu, hε, _⟩
    constructor
    · -- PostnikovConvergent C
      intro X T c' hc'
      rcases hu X with ⟨u, hu_comm, hu_iso⟩
      -- `c X` is a limit cone since `u : X → limObj (F X)` is an iso
      have hlim_cX : IsLimitCone (c X) :=
        isLimitCone_of_iso (isLimitCone_limCone C (F X).toTower) u hu_iso hu_comm
      -- Build levelwise iso `φ_n : (F X).obj n ≅ T.obj n` commuting with `c X` and `c'`
      have hφ : ∀ n, ∃ (e : C.Hom ((F X).toTower.obj n) (T.toTower.obj n))
          (e' : C.Hom (T.toTower.obj n) ((F X).toTower.obj n)),
          C.comp e ((c X).leg n) = c'.leg n ∧
          C.comp e' (c'.leg n) = (c X).leg n ∧
          C.comp e' e = C.id _ ∧ C.comp e e' = C.id _ :=
        fun n => exhibitsTrunc_unique_iso C n (hc X n) (hc' n)
      -- Use `hlim_cX` to prove `IsLimitCone c'`
      intro W d
      let e : ∀ n, C.Hom ((F X).toTower.obj n) (T.toTower.obj n) := fun n => Classical.choose (hφ n)
      let e' : ∀ n, C.Hom (T.toTower.obj n) ((F X).toTower.obj n) := fun n => Classical.choose (Classical.choose_spec (hφ n))
      have he_spec : ∀ n,
          C.comp (e n) ((c X).leg n) = c'.leg n ∧
          C.comp (e' n) (c'.leg n) = (c X).leg n ∧
          C.comp (e' n) (e n) = C.id _ ∧ C.comp (e n) (e' n) = C.id _ :=
        fun n => Classical.choose_spec (Classical.choose_spec (hφ n))
      have he'_comm : ∀ n, C.comp ((F X).toTower.proj n) (e' (n + 1)) = C.comp (e' n) (T.toTower.proj n) := by
        intro n
        have h1 : C.comp (C.comp ((F X).toTower.proj n) (e' (n + 1))) (c'.leg (n + 1)) = (c X).leg n := by
          rw [C.assoc, (he_spec (n + 1)).2.1, (c X).comm n]
        have h2 : C.comp (C.comp (e' n) (T.toTower.proj n)) (c'.leg (n + 1)) = (c X).leg n := by
          rw [C.assoc, c'.comm n, (he_spec n).2.1]
        rcases (hc' (n + 1)).2 ((F X).toTower.obj n) (C.isTrunc_mono (hc X n).1) ((c X).leg n) with ⟨v, _, hv_uniq⟩
        exact (hv_uniq _ h1).trans (hv_uniq _ h2).symm
      let d' : Cone (F X).toTower W := {
        leg := fun n => C.comp (e' n) (d.leg n)
        comm := fun n => by
          rw [← C.assoc, he'_comm n, C.assoc, d.comm n]
      }
      rcases hlim_cX W d' with ⟨v, hv, hv_uniq⟩
      refine ⟨v, ?_, ?_⟩
      · intro n
        calc C.comp (c'.leg n) v
            = C.comp (C.comp (e n) ((c X).leg n)) v := by rw [(he_spec n).1]
          _ = C.comp (e n) (C.comp ((c X).leg n) v) := C.assoc _ _ _
          _ = C.comp (e n) (C.comp (e' n) (d.leg n)) := by rw [hv n]
          _ = C.comp (C.comp (e n) (e' n)) (d.leg n) := (C.assoc _ _ _).symm
          _ = d.leg n := by rw [(he_spec n).2.2.2, C.id_comp]
      · intro v' hv'
        apply hv_uniq
        intro n
        calc C.comp ((c X).leg n) v'
            = C.comp (C.comp (e' n) (c'.leg n)) v' := by rw [(he_spec n).2.1]
          _ = C.comp (e' n) (C.comp (c'.leg n) v') := C.assoc _ _ _
          _ = C.comp (e' n) (d.leg n) := by rw [hv' n]
    · -- PretowersEffective C
      intro T n
      rcases hε T with ⟨ε, hε_comm, ⟨ε', hε'1, hε'2⟩⟩
      have hiso : IsIso (ε.app n) := ⟨ε'.app n, by
        have := congrArg (fun m => m.app n) hε'1; exact this, by
        have := congrArg (fun m => m.app n) hε'2; exact this⟩
      rw [← hε_comm n]
      exact exhibitsTrunc_comp_iso C n (hc (C.limObj T.toTower) n) hiso (T.exhibits n).1
  · rintro ⟨hconv, heff⟩
    refine ⟨canonTower C, canonCone C, canonCone_isPostnikovTower C, ?_, ?_, ?_⟩
    · intro X
      exact ⟨C.limLift (canonCone C X), C.limLift_comp (canonCone C X),
        isIso_limLift_of_isLimitCone C (hconv X (canonTower C X) (canonCone C X) (canonCone_isPostnikovTower C X))⟩
    · intro T
      have hiso : ∀ n, ∃ (e : C.Hom ((canonTower C (C.limObj T.toTower)).toTower.obj n) (T.toTower.obj n))
          (e' : C.Hom (T.toTower.obj n) ((canonTower C (C.limObj T.toTower)).toTower.obj n)),
          C.comp e ((canonCone C (C.limObj T.toTower)).leg n) = (C.limCone T.toTower).leg n ∧
          C.comp e' ((C.limCone T.toTower).leg n) = (canonCone C (C.limObj T.toTower)).leg n ∧
          C.comp e' e = C.id _ ∧ C.comp e e' = C.id _ :=
        fun n => exhibitsTrunc_unique_iso C n (canonCone_isPostnikovTower C (C.limObj T.toTower) n) (heff T n)
      let e : ∀ n, C.Hom ((canonTower C (C.limObj T.toTower)).toTower.obj n) (T.toTower.obj n) :=
        fun n => Classical.choose (hiso n)
      let e' : ∀ n, C.Hom (T.toTower.obj n) ((canonTower C (C.limObj T.toTower)).toTower.obj n) :=
        fun n => Classical.choose (Classical.choose_spec (hiso n))
      have hspec : ∀ n,
          C.comp (e n) ((canonCone C (C.limObj T.toTower)).leg n) = (C.limCone T.toTower).leg n ∧
          C.comp (e' n) ((C.limCone T.toTower).leg n) = (canonCone C (C.limObj T.toTower)).leg n ∧
          C.comp (e' n) (e n) = C.id _ ∧ C.comp (e n) (e' n) = C.id _ :=
        fun n => Classical.choose_spec (Classical.choose_spec (hiso n))
      let ε : PretowerMor (canonTower C (C.limObj T.toTower)) T := {
        app := e
        comm := fun n => by
          have h1 : C.comp (C.comp (T.toTower.proj n) (e (n + 1))) ((canonCone C (C.limObj T.toTower)).leg (n + 1)) =
              (C.limCone T.toTower).leg n := by
            rw [C.assoc, (hspec (n + 1)).1, (C.limCone T.toTower).comm n]
          have h2 : C.comp (C.comp (e n) ((canonTower C (C.limObj T.toTower)).toTower.proj n))
              ((canonCone C (C.limObj T.toTower)).leg (n + 1)) = (C.limCone T.toTower).leg n := by
            rw [C.assoc, (canonCone C (C.limObj T.toTower)).comm n, (hspec n).1]
          rcases (canonCone_isPostnikovTower C (C.limObj T.toTower) (n + 1)).2
              (T.toTower.obj n) (C.isTrunc_mono (T.exhibits n).1) ((C.limCone T.toTower).leg n) with ⟨v, _, hv_uniq⟩
          exact (hv_uniq _ h1).trans (hv_uniq _ h2).symm
      }
      let ε' : PretowerMor T (canonTower C (C.limObj T.toTower)) := {
        app := e'
        comm := fun n => by
          have h1 : C.comp (C.comp ((canonTower C (C.limObj T.toTower)).toTower.proj n) (e' (n + 1)))
              ((C.limCone T.toTower).leg (n + 1)) = (canonCone C (C.limObj T.toTower)).leg n := by
            rw [C.assoc, (hspec (n + 1)).2.1, (canonCone C (C.limObj T.toTower)).comm n]
          have h2 : C.comp (C.comp (e' n) (T.toTower.proj n)) ((C.limCone T.toTower).leg (n + 1)) =
              (canonCone C (C.limObj T.toTower)).leg n := by
            rw [C.assoc, (C.limCone T.toTower).comm n, (hspec n).2.1]
          rcases (heff T (n + 1)).2 ((canonTower C (C.limObj T.toTower)).toTower.obj n)
              (C.isTrunc_mono (canonCone_isPostnikovTower C (C.limObj T.toTower) n).1)
              ((canonCone C (C.limObj T.toTower)).leg n) with ⟨v, _, hv_uniq⟩
          exact (hv_uniq _ h1).trans (hv_uniq _ h2).symm
      }
      refine ⟨ε, fun n => (hspec n).1, ⟨ε', ?_, ?_⟩⟩
      · exact pretowerMor_ext (fun n => (hspec n).2.2.1)
      · exact pretowerMor_ext (fun n => (hspec n).2.2.2)
    · intro X Y
      exact h1b hconv X Y (canonTower C X) (canonTower C Y) (canonCone C X) (canonCone C Y)
        (canonCone_isPostnikovTower C X) (canonCone_isPostnikovTower C Y)

/-! ### Section 3: Conjunct 2 — Separation Counterexample (`PostnikovCat.{0}`) -/

private def counterCat : PostnikovCat.{0} where
  Obj := Nat → Prop
  Hom := fun X Y => PLift (∀ k, X k → Y k)
  id := fun _ => ⟨fun _ h => h⟩
  comp := fun g f => ⟨fun k h => g.down k (f.down k h)⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl
  IsTrunc := fun n X => ∀ k, n < k → (∃ m, n < m ∧ X m) → X k
  isTrunc_mono := fun hX k hk ⟨m, hm, hXm⟩ =>
    hX k (Nat.lt_trans (Nat.lt_succ_self _) hk) ⟨m, Nat.lt_trans (Nat.lt_succ_self _) hm, hXm⟩
  truncObj := fun n X k => X k ∨ (n < k ∧ ∃ m, n < m ∧ X m)
  trunc_isTrunc := fun n X k hk ⟨m, hm, hXm⟩ => by
    right
    refine ⟨hk, ?_⟩
    rcases hXm with hXm | ⟨_, m', hm', hXm'⟩
    · exact ⟨m, hm, hXm⟩
    · exact ⟨m', hm', hXm'⟩
  truncUnit := fun _ _ => ⟨fun _ h => Or.inl h⟩
  truncLift := fun _ _ _ hY f => ⟨fun k hk => by
    rcases hk with hXk | ⟨hkn, m, hmn, hXm⟩
    · exact f.down k hXk
    · exact hY k hkn ⟨m, hmn, f.down m hXm⟩⟩
  truncLift_comp := fun _ _ _ _ _ => rfl
  truncLift_uniq := fun _ _ _ _ _ _ _ => rfl
  limObj := fun T k => ∀ n, T.obj n k
  limCone := fun T => {
    leg := fun n => ⟨fun k h => h n⟩
    comm := fun _ => rfl
  }
  limLift := fun d => ⟨fun k h n => (d.leg n).down k h⟩
  limLift_comp := fun _ _ => rfl
  limLift_uniq := fun _ _ _ => rfl

private lemma part2 :
    ∃ C : PostnikovCat.{0},
      PostnikovConvergent C ∧
      ¬ PretowersEffective C ∧
      ¬ PostnikovEquiv C ∧
      ∃ T : PostnikovPretower C, ∀ n : Nat, ¬ ExhibitsTrunc C n ((C.limCone T.toTower).leg n) := by
  refine ⟨counterCat, ?_, ?_, ?_, ?_⟩
  · -- PostnikovConvergent counterCat
    intro X T c hc W d
    refine ⟨⟨fun k hWk => ?_⟩, fun _ => rfl, fun _ _ => rfl⟩
    -- At level `n = k`, `c.leg k : X → T.obj k` exhibits `k`-truncation of `X`.
    -- Since `c.leg k` and `truncUnit k X` both exhibit `k`-truncation, `T.obj k ↔ truncObj k X`.
    rcases exhibitsTrunc_unique_iso counterCat k (hc k) (canonCone_isPostnikovTower counterCat X k) with
      ⟨e, _, _, _, _, _⟩
    have hTk : T.toTower.obj k k := (d.leg k).down k hWk
    have htr : counterCat.truncObj k X k := e.down k hTk
    rcases htr with hXk | ⟨hkk, _⟩
    · exact hXk
    · exact False.elim (Nat.lt_irrefl k hkk)
  · -- ¬ PretowersEffective counterCat
    intro heff
    let T : PostnikovPretower counterCat := {
      toTower := {
        obj := fun n k => n < k
        proj := fun _ => ⟨fun _ hk => Nat.lt_trans (Nat.lt_succ_self _) hk⟩
      }
      exhibits := fun n => by
        refine ⟨fun k hk _ => hk, fun Z hZ f => ⟨⟨fun k hkn => ?_⟩, rfl, fun _ _ => rfl⟩⟩
        exact hZ k hkn ⟨n + 2, Nat.lt_trans (Nat.lt_succ_self n) (Nat.lt_succ_self (n + 1)),
          f.down (n + 2) (Nat.lt_succ_self (n + 1))⟩
    }
    have h0 := heff T 0
    have hempty_trunc : counterCat.IsTrunc 0 (fun _ => False) := fun _ _ ⟨_, _, h⟩ => h
    rcases h0.2 (fun _ => False) hempty_trunc ⟨fun k hk => Nat.lt_irrefl k (hk k)⟩ with ⟨g, _, _⟩
    exact g.down 1 (Nat.zero_lt_one)
  · -- ¬ PostnikovEquiv counterCat
    intro heq
    have heff : PretowersEffective counterCat := ((part1 counterCat).2.2.mp heq).2
    let T : PostnikovPretower counterCat := {
      toTower := {
        obj := fun n k => n < k
        proj := fun _ => ⟨fun _ hk => Nat.lt_trans (Nat.lt_succ_self _) hk⟩
      }
      exhibits := fun n => by
        refine ⟨fun k hk _ => hk, fun Z hZ f => ⟨⟨fun k hkn => ?_⟩, rfl, fun _ _ => rfl⟩⟩
        exact hZ k hkn ⟨n + 2, Nat.lt_trans (Nat.lt_succ_self n) (Nat.lt_succ_self (n + 1)),
          f.down (n + 2) (Nat.lt_succ_self (n + 1))⟩
    }
    have h0 := heff T 0
    have hempty_trunc : counterCat.IsTrunc 0 (fun _ => False) := fun _ _ ⟨_, _, h⟩ => h
    rcases h0.2 (fun _ => False) hempty_trunc ⟨fun k hk => Nat.lt_irrefl k (hk k)⟩ with ⟨g, _, _⟩
    exact g.down 1 (Nat.zero_lt_one)
  · -- Explicit pretower `T` failing `ExhibitsTrunc` at every `n`
    let T : PostnikovPretower counterCat := {
      toTower := {
        obj := fun n k => n < k
        proj := fun _ => ⟨fun _ hk => Nat.lt_trans (Nat.lt_succ_self _) hk⟩
      }
      exhibits := fun n => by
        refine ⟨fun k hk _ => hk, fun Z hZ f => ⟨⟨fun k hkn => ?_⟩, rfl, fun _ _ => rfl⟩⟩
        exact hZ k hkn ⟨n + 2, Nat.lt_trans (Nat.lt_succ_self n) (Nat.lt_succ_self (n + 1)),
          f.down (n + 2) (Nat.lt_succ_self (n + 1))⟩
    }
    refine ⟨T, fun n hn => ?_⟩
    have hempty_trunc : counterCat.IsTrunc n (fun _ => False) := fun _ _ ⟨_, _, h⟩ => h
    rcases hn.2 (fun _ => False) hempty_trunc ⟨fun k hk => Nat.lt_irrefl k (hk k)⟩ with ⟨g, _, _⟩
    exact g.down (n + 1) (Nat.lt_succ_self n)

/-! ### Section 4: Conjunct 3 — Positive Benchmark (`PostnikovCat.{0}`) -/

private def posCat0 : PostnikovCat.{0} where
  Obj := Nat → Prop
  Hom := fun X Y => PLift (∀ k, X k → Y k)
  id := fun _ => ⟨fun _ h => h⟩
  comp := fun g f => ⟨fun k h => g.down k (f.down k h)⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl
  IsTrunc := fun n X => ∀ k, n < k → X k
  isTrunc_mono := fun hX k hk => hX k (Nat.lt_trans (Nat.lt_succ_self _) hk)
  truncObj := fun n X k => X k ∨ n < k
  trunc_isTrunc := fun _ _ _ hk => Or.inr hk
  truncUnit := fun _ _ => ⟨fun _ h => Or.inl h⟩
  truncLift := fun _ _ _ hY f => ⟨fun k hk => hk.elim (f.down k) (hY k)⟩
  truncLift_comp := fun _ _ _ _ _ => rfl
  truncLift_uniq := fun _ _ _ _ _ _ _ => rfl
  limObj := fun T k => ∀ n, T.obj n k
  limCone := fun T => {
    leg := fun n => ⟨fun k h => h n⟩
    comm := fun _ => rfl
  }
  limLift := fun d => ⟨fun k h n => (d.leg n).down k h⟩
  limLift_comp := fun _ _ => rfl
  limLift_uniq := fun _ _ _ => rfl

private lemma part3 :
    ∃ C : PostnikovCat.{0}, PostnikovEquiv C ∧ ∃ X : C.Obj, ¬ C.IsTrunc 0 X := by
  refine ⟨posCat0, (part1 posCat0).2.2.mpr ⟨?_, ?_⟩, fun _ => False, fun h => h 1 Nat.zero_lt_one⟩
  · -- PostnikovConvergent posCat0
    intro X T c hc W d
    refine ⟨⟨fun k hWk => ?_⟩, fun _ => rfl, fun _ _ => rfl⟩
    rcases exhibitsTrunc_unique_iso posCat0 k (hc k) (canonCone_isPostnikovTower posCat0 X k) with
      ⟨e, _, _, _, _, _⟩
    rcases e.down k ((d.leg k).down k hWk) with hXk | hkk
    · exact hXk
    · exact False.elim (Nat.lt_irrefl k hkk)
  · -- PretowersEffective posCat0
    intro T n
    refine ⟨(T.exhibits n).1, fun Z hZ f => ⟨⟨fun k hTk => ?_⟩, rfl, fun _ _ => rfl⟩⟩
    by_cases hkn : n < k
    · exact hZ k hkn
    · have hle : k ≤ n := Nat.le_of_not_lt hkn
      -- Show `∀ m, T.obj m k`
      have hall : ∀ m, T.toTower.obj m k := by
        intro m
        by_cases hmn : m ≤ n
        · -- Go down from `n` to `m` using `T.proj`
          have hdown : ∀ d, T.toTower.obj (m + d) k → T.toTower.obj m k := by
            intro d
            induction d with
            | zero => exact id
            | succ d ih => intro h; exact ih ((T.toTower.proj (m + d)).down k h)
          have hadd : m + (n - m) = n := Nat.add_sub_of_le hmn
          exact hdown (n - m) (Eq.mp (congrArg (fun x => T.toTower.obj x k) hadd.symm) hTk)
        · -- Go up from `n` to `m` using `T.exhibits`
          have hnm : n ≤ m := Nat.le_of_lt (Nat.lt_of_not_le hmn)
          have hup : ∀ d, T.toTower.obj (n + d) k := by
            intro d
            induction d with
            | zero => exact hTk
            | succ d ih =>
              rcases exhibitsTrunc_unique_iso posCat0 (n + d) (T.exhibits (n + d))
                (canonCone_isPostnikovTower posCat0 (T.toTower.obj (n + d + 1)) (n + d)) with
                ⟨e, _, _, _, _, _⟩
              rcases e.down k ih with h | hlt
              · exact h
              · exact False.elim (Nat.not_lt_of_le (Nat.le_trans hle (Nat.le_add_right n d)) hlt)
          have hadd : n + (m - n) = m := Nat.add_sub_of_le hnm
          exact hadd ▸ hup (m - n)
      exact f.down k hall

/-! ### Section 5: Conjunct 4 — Non-thin Positive Benchmark (`PostnikovCat.{1}`) -/

private lemma ulift_ext {α : Type 0} {a b : ULift.{1, 0} α} (h : a.down = b.down) : a = b := by
  cases a; cases b; exact congrArg ULift.up h

private def GradedTruncObj (n : Nat) (X : Nat → Type 0) (k : Nat) : Type 0 :=
  if k ≤ n then X k else PUnit

private def gradedTruncUnit (n : Nat) (X : Nat → Type 0) (k : Nat) (x : X k) : GradedTruncObj n X k :=
  if h : k ≤ n then (by unfold GradedTruncObj; rw [if_pos h] : X k = GradedTruncObj n X k) ▸ x
  else (by unfold GradedTruncObj; rw [if_neg h] : PUnit = GradedTruncObj n X k) ▸ PUnit.unit

private noncomputable def gradedCat : PostnikovCat.{1} where
  Obj := Nat → Type 0
  Hom := fun X Y => ULift.{1, 0} (∀ k : Nat, X k → Y k)
  id := fun _ => ULift.up (fun _ x => x)
  comp := fun g f => ULift.up (fun k x => g.down k (f.down k x))
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl
  IsTrunc := fun n X => ∀ k, n < k → Nonempty (X k) ∧ ∀ a b : X k, a = b
  isTrunc_mono := fun hX k hk => hX k (Nat.lt_trans (Nat.lt_succ_self _) hk)
  truncObj := GradedTruncObj
  trunc_isTrunc := fun n X k hk => by
    have hnot : ¬ k ≤ n := Nat.not_le_of_gt hk
    unfold GradedTruncObj
    rw [if_neg hnot]
    exact ⟨⟨PUnit.unit⟩, fun _ _ => rfl⟩
  truncUnit := fun n X => ULift.up (gradedTruncUnit n X)
  truncLift := fun n X Y hY f => ULift.up fun k y =>
    if h : k ≤ n then f.down k ((by unfold GradedTruncObj; rw [if_pos h] : GradedTruncObj n X k = X k) ▸ y)
    else Classical.choice (hY k (Nat.lt_of_not_le h)).1
  truncLift_comp := fun n X Y hY f => by
    apply ulift_ext; funext k x
    by_cases h : k ≤ n
    · dsimp only [gradedTruncUnit]
      rw [dif_pos h, dif_pos h]
      have heq : GradedTruncObj n X k = X k := by unfold GradedTruncObj; rw [if_pos h]
      have aux : ∀ (T : Type 0) (h1 : X k = T) (h2 : T = X k), h2 ▸ (h1 ▸ x) = x := by
        rintro _ rfl _; rfl
      exact congrArg (f.down k) (aux (GradedTruncObj n X k) heq.symm heq)
    · exact (hY k (Nat.lt_of_not_le h)).2 _ _
  truncLift_uniq := fun n X Y hY f g hg => by
    apply ulift_ext; funext k y
    dsimp only
    by_cases h : k ≤ n
    · rw [dif_pos h]
      have hgk := congrFun (congrFun (congrArg ULift.down hg) k)
      have heq : GradedTruncObj n X k = X k := by unfold GradedTruncObj; rw [if_pos h]
      have h1 := hgk (heq ▸ y)
      dsimp only [gradedTruncUnit] at h1
      rw [dif_pos h] at h1
      have aux : ∀ (T : Type 0) (y' : T) (h1 : T = X k) (h2 : X k = T), h2 ▸ (h1 ▸ y') = y' := by
        rintro _ _ rfl _; rfl
      rw [aux (GradedTruncObj n X k) y heq heq.symm] at h1
      exact h1
    · exact (hY k (Nat.lt_of_not_le h)).2 _ _
  limObj := fun T k => { f : ∀ n, T.obj n k // ∀ n, (T.proj n).down k (f (n + 1)) = f n }
  limCone := fun T => {
    leg := fun n => ULift.up (fun k x => x.1 n)
    comm := fun n => by apply ulift_ext; funext k x; exact x.2 n
  }
  limLift := fun d => ULift.up fun k w => ⟨fun n => (d.leg n).down k w, fun n => congrFun (congrFun (congrArg ULift.down (d.comm n)) k) w⟩
  limLift_comp := fun _ _ => rfl
  limLift_uniq := fun d u hu => by
    apply ulift_ext; funext k w
    apply Subtype.ext; funext n
    exact congrFun (congrFun (congrArg ULift.down (hu n)) k) w

private def gradedProjAdd (T : PostnikovPretower gradedCat) (k m : Nat) :
    ∀ d, T.toTower.obj (m + d) k → T.toTower.obj m k
  | 0, x => x
  | d + 1, x => gradedProjAdd T k m d ((T.toTower.proj (m + d)).down k x)

private def gradedLiftAdd (T : PostnikovPretower gradedCat) (n k : Nat) (hkn : k ≤ n)
    (inv : ∀ m k, k ≤ m → T.toTower.obj m k → T.toTower.obj (m + 1) k)
    (y : T.toTower.obj n k) : ∀ d, T.toTower.obj (n + d) k
  | 0 => y
  | d + 1 => inv (n + d) k (Nat.le_trans hkn (Nat.le_add_right n d)) (gradedLiftAdd T n k hkn inv y d)

private lemma part4 :
    ∃ C : PostnikovCat.{1},
      PostnikovEquiv C ∧
      (∃ X : C.Obj, ¬ C.IsTrunc 0 X) ∧
      (∃ (X Y : C.Obj) (f g : C.Hom X Y), f ≠ g) := by
  refine ⟨gradedCat, (part1 gradedCat).2.2.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · -- PostnikovConvergent gradedCat
    intro (X : Nat → Type 0) T c hc (W : Nat → Type 0) d
    have hiso : ∀ n, ∃ (e : gradedCat.Hom (T.toTower.obj n) (GradedTruncObj n X))
        (e' : gradedCat.Hom (GradedTruncObj n X) (T.toTower.obj n)),
        gradedCat.comp e (c.leg n) = gradedCat.truncUnit n X ∧
        gradedCat.comp e' (gradedCat.truncUnit n X) = c.leg n ∧
        gradedCat.comp e' e = gradedCat.id _ ∧ gradedCat.comp e e' = gradedCat.id _ :=
      fun n => exhibitsTrunc_unique_iso gradedCat n (hc n) (canonCone_isPostnikovTower gradedCat X n)
    let e : ∀ n, gradedCat.Hom (T.toTower.obj n) (GradedTruncObj n X) := fun n => Classical.choose (hiso n)
    let e' : ∀ n, gradedCat.Hom (GradedTruncObj n X) (T.toTower.obj n) := fun n => Classical.choose (Classical.choose_spec (hiso n))
    have hspec : ∀ n,
        gradedCat.comp (e n) (c.leg n) = gradedCat.truncUnit n X ∧
        gradedCat.comp (e' n) (gradedCat.truncUnit n X) = c.leg n ∧
        gradedCat.comp (e' n) (e n) = gradedCat.id _ ∧ gradedCat.comp (e n) (e' n) = gradedCat.id _ :=
      fun n => Classical.choose_spec (Classical.choose_spec (hiso n))
    have hcast : ∀ n k, k ≤ n → GradedTruncObj n X k = X k := fun n k hkn => by unfold GradedTruncObj; rw [if_pos hkn]
    let u : gradedCat.Hom W X := ULift.up fun k w => (hcast k k (Nat.le_refl k)) ▸ ((e k).down k ((d.leg k).down k w))
    have hcompat : ∀ n k w (hkn : k ≤ n),
        (hcast n k hkn) ▸ ((e n).down k ((d.leg n).down k w)) = u.down k w := by
      intro n k w hkn
      have hcomm_e : ∀ m, gradedCat.comp ((canonTower gradedCat X).toTower.proj m) (e (m + 1)) =
          gradedCat.comp (e m) (T.toTower.proj m) := by
        intro m
        have h1 : gradedCat.comp (gradedCat.comp ((canonTower gradedCat X).toTower.proj m) (e (m + 1))) (c.leg (m + 1)) =
            gradedCat.truncUnit m X :=
          (gradedCat.assoc _ _ _).trans
            ((congrArg (gradedCat.comp ((canonTower gradedCat X).toTower.proj m)) (hspec (m + 1)).1).trans
              ((canonCone gradedCat X).comm m))
        have h2 : gradedCat.comp (gradedCat.comp (e m) (T.toTower.proj m)) (c.leg (m + 1)) =
            gradedCat.truncUnit m X :=
          (gradedCat.assoc _ _ _).trans
            ((congrArg (gradedCat.comp (e m)) (c.comm m)).trans (hspec m).1)
        rcases (hc (m + 1)).2 (GradedTruncObj m X) (gradedCat.isTrunc_mono (gradedCat.trunc_isTrunc m X))
            (gradedCat.truncUnit m X) with ⟨v, _, hv_uniq⟩
        exact (hv_uniq _ h1).trans (hv_uniq _ h2).symm
      have hind : ∀ j,
          (hcast (k + j) k (Nat.le_add_right k j)) ▸ ((e (k + j)).down k ((d.leg (k + j)).down k w)) = u.down k w := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih =>
          have hstep := congrFun (congrFun (congrArg ULift.down (hcomm_e (k + j))) k) ((d.leg (k + j + 1)).down k w)
          have hd := congrFun (congrFun (congrArg ULift.down (d.comm (k + j))) k) w
          change ((canonTower gradedCat X).toTower.proj (k + j)).down k ((e (k + j + 1)).down k ((d.leg (k + j + 1)).down k w)) =
            (e (k + j)).down k ((T.toTower.proj (k + j)).down k ((d.leg (k + j + 1)).down k w)) at hstep
          change (T.toTower.proj (k + j)).down k ((d.leg (k + j + 1)).down k w) = (d.leg (k + j)).down k w at hd
          rw [hd] at hstep
          rw [← ih, ← hstep]
          have hle1 : k ≤ k + j := Nat.le_add_right k j
          have hle2 : k ≤ k + j + 1 := Nat.le_add_right k (j + 1)
          have hval : ((canonTower gradedCat X).toTower.proj (k + j)).down k ((e (k + j + 1)).down k ((d.leg (k + j + 1)).down k w)) =
              gradedTruncUnit (k + j) X k ((hcast (k + j + 1) k hle2) ▸ ((e (k + j + 1)).down k ((d.leg (k + j + 1)).down k w))) :=
            dif_pos hle2
          have hval2 : gradedTruncUnit (k + j) X k ((hcast (k + j + 1) k hle2) ▸ ((e (k + j + 1)).down k ((d.leg (k + j + 1)).down k w))) =
              (hcast (k + j) k hle1).symm ▸ ((hcast (k + j + 1) k hle2) ▸ ((e (k + j + 1)).down k ((d.leg (k + j + 1)).down k w))) :=
            dif_pos hle1
          rw [hval, hval2]
          have aux : ∀ (T : Type 0) (a : X k) (h1 : X k = T) (h2 : T = X k), a = h2 ▸ (h1 ▸ a) := by
            rintro _ _ rfl _; rfl
          exact aux (GradedTruncObj (k + j) X k) _ (hcast (k + j) k hle1).symm (hcast (k + j) k hle1)
      have hadd : k + (n - k) = n := Nat.add_sub_of_le hkn
      have aux : ∀ m (hm : k ≤ m) (heq : k + (n - k) = m),
          (hcast m k hm) ▸ ((e m).down k ((d.leg m).down k w)) = u.down k w := by
        rintro _ _ rfl; exact hind (n - k)
      exact aux n hkn hadd
    refine ⟨u, ?_, ?_⟩
    · intro n
      apply ulift_ext; funext k w
      by_cases hkn : k ≤ n
      · have he_inj : ∀ a b : T.toTower.obj n k, (e n).down k a = (e n).down k b → a = b := fun a b hab => by
          have h1 := congrFun (congrFun (congrArg ULift.down (hspec n).2.2.1) k) a
          have h2 := congrFun (congrFun (congrArg ULift.down (hspec n).2.2.1) k) b
          change (e' n).down k ((e n).down k a) = a at h1
          change (e' n).down k ((e n).down k b) = b at h2
          rw [← h1, ← h2, hab]
        apply he_inj
        have h1 := congrFun (congrFun (congrArg ULift.down (hspec n).1) k) (u.down k w)
        change (e n).down k ((c.leg n).down k (u.down k w)) = gradedTruncUnit n X k (u.down k w) at h1
        change (e n).down k ((c.leg n).down k (u.down k w)) = (e n).down k ((d.leg n).down k w)
        rw [h1, ← hcompat n k w hkn]
        dsimp only [gradedTruncUnit]
        rw [dif_pos hkn]
        have aux : ∀ (T : Type 0) (y : T) (h1 : T = X k) (h2 : X k = T), h2 ▸ (h1 ▸ y) = y := by
          rintro _ _ rfl _; rfl
        exact aux (GradedTruncObj n X k) _ (hcast n k hkn) (hcast n k hkn).symm
      · exact ((T.exhibits n).1 k (Nat.lt_of_not_le hkn)).2 _ _
    · intro u' hu'
      apply ulift_ext; funext k w
      have h1 := congrFun (congrFun (congrArg ULift.down (hspec k).1) k) (u'.down k w)
      have h2 := congrFun (congrFun (congrArg ULift.down (hu' k)) k) w
      change (e k).down k ((c.leg k).down k (u'.down k w)) = gradedTruncUnit k X k (u'.down k w) at h1
      change (c.leg k).down k (u'.down k w) = (d.leg k).down k w at h2
      rw [h2] at h1
      change u'.down k w = (hcast k k (Nat.le_refl k)) ▸ ((e k).down k ((d.leg k).down k w))
      rw [h1]
      dsimp only [gradedTruncUnit]
      rw [dif_pos (Nat.le_refl k)]
      have aux : ∀ (T : Type 0) (a : X k) (h1 : X k = T) (h2 : T = X k), a = h2 ▸ (h1 ▸ a) := by
        rintro _ _ rfl _; rfl
      exact aux (GradedTruncObj k X k) _ (hcast k k (Nat.le_refl k)).symm (hcast k k (Nat.le_refl k))
  · -- PretowersEffective gradedCat
    intro T n
    refine ⟨(T.exhibits n).1, fun Z hZ f => ?_⟩
    have hproj_bij : ∀ m k, k ≤ m → ∃ inv : T.toTower.obj m k → T.toTower.obj (m + 1) k,
        (∀ x, inv ((T.toTower.proj m).down k x) = x) ∧ (∀ y, (T.toTower.proj m).down k (inv y) = y) := by
      intro m k hkm
      rcases exhibitsTrunc_unique_iso gradedCat m (T.exhibits m)
        (canonCone_isPostnikovTower gradedCat (T.toTower.obj (m + 1)) m) with
        ⟨e, e', he, he', hee'1, _⟩
      have hcast : GradedTruncObj m (T.toTower.obj (m + 1)) k = T.toTower.obj (m + 1) k := by
        unfold GradedTruncObj; rw [if_pos hkm]
      refine ⟨fun y => hcast ▸ (e.down k y), ?_, ?_⟩
      · intro x
        dsimp only
        have h1 := congrFun (congrFun (congrArg ULift.down he) k) x
        change e.down k ((T.toTower.proj m).down k x) = gradedTruncUnit m (T.toTower.obj (m + 1)) k x at h1
        rw [h1]
        dsimp only [gradedTruncUnit]
        rw [dif_pos hkm]
        have aux : ∀ (A : Type 0) (a : T.toTower.obj (m + 1) k) (h1 : T.toTower.obj (m + 1) k = A) (h2 : A = T.toTower.obj (m + 1) k),
            h2 ▸ (h1 ▸ a) = a := by rintro _ _ rfl _; rfl
        exact aux (GradedTruncObj m (T.toTower.obj (m + 1)) k) x hcast.symm hcast
      · intro y
        have h1 := congrFun (congrFun (congrArg ULift.down hee'1) k) y
        change e'.down k (e.down k y) = y at h1
        have h4 : gradedTruncUnit m (T.toTower.obj (m + 1)) k (hcast ▸ (e.down k y)) = e.down k y := by
          dsimp only [gradedTruncUnit]; rw [dif_pos hkm]
          have aux : ∀ (A : Type 0) (a : A) (h1 : A = T.toTower.obj (m + 1) k) (h2 : T.toTower.obj (m + 1) k = A),
              h2 ▸ (h1 ▸ a) = a := by rintro _ _ rfl _; rfl
          exact aux (GradedTruncObj m (T.toTower.obj (m + 1)) k) (e.down k y) hcast hcast.symm
        have h5 := congrFun (congrFun (congrArg ULift.down he') k) (hcast ▸ (e.down k y))
        change e'.down k (gradedTruncUnit m (T.toTower.obj (m + 1)) k (hcast ▸ (e.down k y))) =
          (T.toTower.proj m).down k (hcast ▸ (e.down k y)) at h5
        rw [h4, h1] at h5
        exact h5.symm
    let inv : ∀ m k, k ≤ m → T.toTower.obj m k → T.toTower.obj (m + 1) k :=
      fun m k hkm => Classical.choose (hproj_bij m k hkm)
    have hinv : ∀ m k (hkm : k ≤ m),
        (∀ x, inv m k hkm ((T.toTower.proj m).down k x) = x) ∧
        (∀ y, (T.toTower.proj m).down k (inv m k hkm y) = y) :=
      fun m k hkm => Classical.choose_spec (hproj_bij m k hkm)
    have hprojAdd_left : ∀ k m d (x : T.toTower.obj (m + 1 + d) k),
        (T.toTower.proj m).down k (gradedProjAdd T k (m + 1) d x) =
          gradedProjAdd T k m (d + 1) (Eq.mp (congrArg (fun a => T.toTower.obj a k) (Nat.succ_add m d)) x) := by
      intro k m d
      induction d with
      | zero => intro x; rfl
      | succ d ih =>
        intro x
        dsimp only [gradedProjAdd]
        rw [ih ((T.toTower.proj (m + 1 + d)).down k x)]
        have hadd : m + 1 + d = m + (d + 1) := Nat.succ_add m d
        have aux : ∀ a (ha : a = m + (d + 1)) (y : T.toTower.obj (a + 1) k),
            gradedProjAdd T k m (d + 1) (Eq.mp (congrArg (fun b => T.toTower.obj b k) ha) ((T.toTower.proj a).down k y)) =
              gradedProjAdd T k m (d + 1) ((T.toTower.proj (m + (d + 1))).down k (Eq.mp (congrArg (fun b => T.toTower.obj b k) (congrArg Nat.succ ha)) y)) := by
          rintro _ rfl _; rfl
        exact aux (m + 1 + d) hadd x
    have hprojAdd_cone : ∀ k (x : gradedCat.limObj T.toTower k) m d,
        gradedProjAdd T k m d (x.1 (m + d)) = x.1 m := by
      intro k x m d
      induction d with
      | zero => rfl
      | succ d ih =>
        dsimp only [gradedProjAdd]
        exact (congrArg (gradedProjAdd T k m d) (x.2 (m + d))).trans ih
    have hliftAdd_step : ∀ k (hkn : k ≤ n) y d,
        (T.toTower.proj (n + d)).down k (gradedLiftAdd T n k hkn inv y (d + 1)) = gradedLiftAdd T n k hkn inv y d :=
      fun k hkn y d => (hinv (n + d) k (Nat.le_trans hkn (Nat.le_add_right n d))).2 _
    have hliftAdd_cone : ∀ k (hkn : k ≤ n) (x : gradedCat.limObj T.toTower k) d,
        gradedLiftAdd T n k hkn inv (x.1 n) d = x.1 (n + d) := by
      intro k hkn x d
      induction d with
      | zero => rfl
      | succ d ih =>
        dsimp only [gradedLiftAdd]
        rw [ih, ← x.2, (hinv (n + d) k (Nat.le_trans hkn (Nat.le_add_right n d))).1]
        rfl
    let sec (k : Nat) (hkn : k ≤ n) (y : T.toTower.obj n k) : gradedCat.limObj T.toTower k :=
      ⟨fun m =>
        if h : m ≤ n then gradedProjAdd T k m (n - m) (Eq.mp (congrArg (fun a => T.toTower.obj a k) (Nat.add_sub_of_le h).symm) y)
        else Eq.mp (congrArg (fun a => T.toTower.obj a k) (Nat.add_sub_of_le (Nat.le_of_not_lt (fun h' => h (Nat.le_of_lt h')))))
          (gradedLiftAdd T n k hkn inv y (m - n)),
       fun m => by
        dsimp only
        by_cases h1 : m + 1 ≤ n
        · have h0 : m ≤ n := Nat.le_trans (Nat.le_succ m) h1
          rw [dif_pos h1, dif_pos h0]
          rw [hprojAdd_left k m (n - (m + 1))]
          have hsub : n - (m + 1) + 1 = n - m := by
            have := Nat.sub_add_cancel h1
            have := Nat.sub_add_cancel h0
            omega
          have aux : ∀ d (hd : n - (m + 1) + 1 = d) (h1' : m + (n - (m + 1) + 1) = n) (h2' : m + d = n),
              gradedProjAdd T k m (n - (m + 1) + 1) (Eq.mp (congrArg (fun a => T.toTower.obj a k) h1'.symm) y) =
                gradedProjAdd T k m d (Eq.mp (congrArg (fun a => T.toTower.obj a k) h2'.symm) y) := by
            rintro _ rfl _ _; rfl
          have hcast_eq : Eq.mp (congrArg (fun a => T.toTower.obj a k) (Nat.succ_add m (n - (m + 1))))
              (Eq.mp (congrArg (fun a => T.toTower.obj a k) (Nat.add_sub_of_le h1).symm) y) =
              Eq.mp (congrArg (fun a => T.toTower.obj a k) ((Nat.succ_add m (n - (m + 1))).symm.trans (Nat.add_sub_of_le h1)).symm) y := by
            have aux2 : ∀ a b (p : b = a) (q : b = n),
                Eq.mp (congrArg (fun c => T.toTower.obj c k) p) (Eq.mp (congrArg (fun c => T.toTower.obj c k) q.symm) y) =
                  Eq.mp (congrArg (fun c => T.toTower.obj c k) (p.symm.trans q).symm) y := by
              rintro _ _ rfl rfl; rfl
            exact aux2 (m + (n - (m + 1) + 1)) (m + 1 + (n - (m + 1))) (Nat.succ_add m (n - (m + 1))) (Nat.add_sub_of_le h1)
          rw [hcast_eq]
          exact aux (n - m) hsub ((Nat.succ_add m (n - (m + 1))).symm.trans (Nat.add_sub_of_le h1)) (Nat.add_sub_of_le h0)
        · by_cases h0 : m ≤ n
          · have hmn : m = n := Nat.le_antisymm h0 (Nat.le_of_not_lt (fun h => h1 h))
            subst m
            rw [dif_neg h1, dif_pos (Nat.le_refl n)]
            have aux1 : ∀ d (hd : d = 0) (hp : n + d = n),
                gradedProjAdd T k n d (Eq.mp (congrArg (fun a => T.toTower.obj a k) hp.symm) y) = y := by
              rintro _ rfl _; rfl
            have aux2 : ∀ d (hd : d = 1) (hp : n + d = n + 1),
                (T.toTower.proj n).down k (Eq.mp (congrArg (fun a => T.toTower.obj a k) hp) (gradedLiftAdd T n k hkn inv y d)) = y := by
              rintro _ rfl _; exact hliftAdd_step k hkn y 0
            rw [aux1 (n - n) (Nat.sub_self n) (Nat.add_sub_of_le (Nat.le_refl n)),
              aux2 (n + 1 - n) (Nat.add_sub_cancel_left n 1) (Nat.add_sub_of_le (Nat.le_succ n))]
          · rw [dif_neg h1, dif_neg h0]
            have hnm : n ≤ m := Nat.le_of_not_lt (fun h => h0 (Nat.le_of_lt h))
            have hsub : m + 1 - n = (m - n) + 1 := Nat.succ_sub hnm
            have aux : ∀ d₁ d₂ (hd : d₂ = d₁ + 1) (h1' : n + d₁ = m) (h2' : n + d₂ = m + 1),
                (T.toTower.proj m).down k (Eq.mp (congrArg (fun a => T.toTower.obj a k) h2') (gradedLiftAdd T n k hkn inv y d₂)) =
                  Eq.mp (congrArg (fun a => T.toTower.obj a k) h1') (gradedLiftAdd T n k hkn inv y d₁) := by
              rintro d₁ _ rfl rfl _; exact hliftAdd_step k hkn y d₁
            exact aux (m - n) (m + 1 - n) hsub (Nat.add_sub_of_le hnm) (Nat.add_sub_of_le (Nat.le_trans hnm (Nat.le_succ m)))⟩
    refine ⟨ULift.up fun k y => if h : k ≤ n then f.down k (sec k h y) else Classical.choice (hZ k (Nat.lt_of_not_le h)).1,
      ?_, ?_⟩
    · apply ulift_ext; funext k x
      dsimp only [gradedCat]
      by_cases h : k ≤ n
      · rw [dif_pos h]
        apply congrArg (f.down k)
        apply Subtype.ext; funext m
        dsimp only [sec]
        by_cases hm : m ≤ n
        · rw [dif_pos hm]
          have aux : ∀ a (ha : m + (n - m) = a),
              gradedProjAdd T k m (n - m) (Eq.mp (congrArg (fun c => T.toTower.obj c k) ha.symm) (x.1 a)) = x.1 m := by
            rintro _ rfl; exact hprojAdd_cone k x m (n - m)
          exact aux n (Nat.add_sub_of_le hm)
        · rw [dif_neg hm]
          have hnm : n ≤ m := Nat.le_of_not_lt (fun h' => hm (Nat.le_of_lt h'))
          have aux : ∀ a (ha : n + (m - n) = a),
              Eq.mp (congrArg (fun c => T.toTower.obj c k) ha) (gradedLiftAdd T n k h inv (x.1 n) (m - n)) = x.1 a := by
            rintro _ rfl; exact hliftAdd_cone k h x (m - n)
          exact aux m (Nat.add_sub_of_le hnm)
      · exact (hZ k (Nat.lt_of_not_le h)).2 _ _
    · intro g' hg'
      apply ulift_ext; funext k y
      dsimp only [gradedCat]
      by_cases h : k ≤ n
      · rw [dif_pos h]
        have h1 := congrFun (congrFun (congrArg ULift.down hg') k) (sec k h y)
        change g'.down k ((sec k h y).1 n) = f.down k (sec k h y) at h1
        have h2 : (sec k h y).1 n = y := by
          dsimp only [sec]; rw [dif_pos (Nat.le_refl n)]
          have aux : ∀ d (hd : d = 0) (hp : n + d = n),
              gradedProjAdd T k n d (Eq.mp (congrArg (fun c => T.toTower.obj c k) hp.symm) y) = y := by
            rintro _ rfl _; rfl
          exact aux (n - n) (Nat.sub_self n) (Nat.add_sub_of_le (Nat.le_refl n))
        rw [h2] at h1; exact h1
      · exact (hZ k (Nat.lt_of_not_le h)).2 _ _
  · refine ⟨fun _ : Nat => Bool, fun h => ?_⟩
    have hfalse := (h 1 Nat.zero_lt_one).2 true false
    exact Bool.noConfusion hfalse
  · refine ⟨fun _ : Nat => Bool, fun _ : Nat => Bool, ULift.up (fun _ _ => true), ULift.up (fun _ _ => false), fun h => ?_⟩
    have hfalse := congrFun (congrFun (congrArg ULift.down h) 0) true
    exact Bool.noConfusion hfalse

/-! ### Section 6: Conjunct 5 — Postnikov Completion Property (SAG Warning A.7.2.2) -/

/-- Transition map `T.obj (n + d) → T.obj n` by recursion on `d`. -/
private def towerProjAdd {C : Cat.{u}} (T : Tower C) (n : Nat) : ∀ d : Nat, C.Hom (T.obj (n + d)) (T.obj n)
  | 0 => C.id (T.obj n)
  | d + 1 => C.comp (towerProjAdd T n d) (T.proj (n + d))

/-- Transition map `T.obj m → T.obj n` for `n ≤ m` in any tower `T`. -/
private def towerProjLe {C : Cat.{u}} (T : Tower C) {m n : Nat} (h : n ≤ m) : C.Hom (T.obj m) (T.obj n) :=
  (Nat.add_sub_of_le h) ▸ towerProjAdd T n (m - n)

private lemma towerProjLe_refl {C : Cat.{u}} (T : Tower C) (n : Nat) :
    towerProjLe T (Nat.le_refl n) = C.id (T.obj n) := by
  unfold towerProjLe
  have hsub : n - n = 0 := Nat.sub_self n
  have aux : ∀ (d : Nat) (hd : n + d = n) (heq : d = 0),
      Eq.rec (motive := fun x _ => C.Hom (T.obj x) (T.obj n)) (towerProjAdd T n d) hd = C.id (T.obj n) := by
    rintro _ _ rfl; rfl
  exact aux (n - n) (Nat.add_sub_of_le (Nat.le_refl n)) hsub

private lemma towerProjLe_step {C : Cat.{u}} (T : Tower C) {m n : Nat} (h : n ≤ m) :
    towerProjLe T (Nat.le.step h) = C.comp (towerProjLe T h) (T.proj m) := by
  unfold towerProjLe
  have hsub : m + 1 - n = (m - n) + 1 := Nat.succ_sub h
  have aux : ∀ (d₁ d₂ : Nat) (h1 : n + d₁ = m) (h2 : n + d₂ = m + 1) (hd : d₂ = d₁ + 1),
      h2 ▸ towerProjAdd T n d₂ = C.comp (h1 ▸ towerProjAdd T n d₁) (T.proj m) := by
    rintro d₁ _ h1 h2 rfl
    subst h1
    rfl
  exact aux (m - n) (m + 1 - n) (Nat.add_sub_of_le h) (Nat.add_sub_of_le (Nat.le.step h)) hsub

private lemma towerProjLe_comp {C : Cat.{u}} (T : Tower C) {k m n : Nat} (h1 : k ≤ m) (h2 : m ≤ n) :
    C.comp (towerProjLe T h1) (towerProjLe T h2) = towerProjLe T (Nat.le_trans h1 h2) := by
  induction h2 with
  | refl => rw [towerProjLe_refl, C.comp_id]
  | step h2 ih =>
    rw [towerProjLe_step T h2, ← C.assoc, ih]
    exact (towerProjLe_step T (Nat.le_trans h1 h2)).symm

private lemma towerProjLe_succ_self {C : Cat.{u}} (T : Tower C) (n : Nat) :
    towerProjLe T (Nat.le_succ n) = T.proj n := by
  rw [towerProjLe_step T (Nat.le_refl n), towerProjLe_refl, C.id_comp]

private lemma towerProjLe_cone {C : Cat.{u}} {T : Tower C} {W : C.Obj} (c : Cone T W)
    {m n : Nat} (h : n ≤ m) :
    C.comp (towerProjLe T h) (c.leg m) = c.leg n := by
  induction h with
  | refl => rw [towerProjLe_refl, C.id_comp]
  | step h ih => rw [towerProjLe_step T h, C.assoc, c.comm, ih]

private lemma towerProjLe_mor {C : PostnikovCat.{u}} {S T : PostnikovPretower C}
    (f : PretowerMor S T) {m n : Nat} (h : n ≤ m) :
    C.comp (towerProjLe T.toTower h) (f.app m) = C.comp (f.app n) (towerProjLe S.toTower h) := by
  induction h with
  | refl => rw [towerProjLe_refl, towerProjLe_refl, C.id_comp, C.comp_id]
  | step h ih =>
    rw [towerProjLe_step T.toTower h, towerProjLe_step S.toTower h, C.assoc, f.comm, ← C.assoc, ih, C.assoc]

private lemma towerProjLe_isIso {C : PostnikovCat.{u}} {T : PostnikovPretower C} {k : Nat}
    (hT : IsPostTrunc k T) {m n : Nat} (hkn : k ≤ n) (hnm : n ≤ m) :
    IsIso (towerProjLe T.toTower hnm) := by
  induction hnm with
  | refl => rw [towerProjLe_refl]; exact isIso_id _
  | step hnm ih =>
    rw [towerProjLe_step T.toTower hnm]
    exact isIso_comp ih (hT _ (Nat.le_trans hkn hnm))

private lemma exhibitsTrunc_towerProjLe {C : PostnikovCat.{u}} (S : PostnikovPretower C)
    {m n : Nat} (hnm : n ≤ m) :
    ExhibitsTrunc C n (towerProjLe S.toTower hnm) := by
  induction hnm with
  | refl =>
    rw [towerProjLe_refl]
    refine ⟨(S.exhibits n).1, fun Z _ f => ⟨f, C.comp_id f, fun g' hg' => by rw [C.comp_id] at hg'; exact hg'⟩⟩
  | step hnm ih =>
    rename_i m'
    refine ⟨(S.exhibits n).1, fun Z hZ f => ?_⟩
    -- `towerProjLe (step hnm) = comp (towerProjLe hnm) (S.proj m')`
    -- Since `Z` is `n`-truncated and `n ≤ m'`, `Z` is `m'`-truncated!
    have hZm' : C.IsTrunc m' Z := isTrunc_of_le C hnm hZ
    rcases (S.exhibits m').2 Z hZm' f with ⟨g1, hg1, hg1_uniq⟩
    rcases ih.2 Z hZ g1 with ⟨g2, hg2, hg2_uniq⟩
    refine ⟨g2, ?_, ?_⟩
    · rw [towerProjLe_step S.toTower hnm, ← C.assoc, hg2, hg1]
    · intro g' hg'
      rw [towerProjLe_step S.toTower hnm, ← C.assoc] at hg'
      exact hg2_uniq g' (hg1_uniq _ hg')

private lemma min_le_min_left (n : Nat) {a b : Nat} (h : a ≤ b) : Nat.min n a ≤ Nat.min n b :=
  Nat.le_min.mpr ⟨Nat.min_le_left _ _, Nat.le_trans (Nat.min_le_right _ _) h⟩

private lemma min_le_min_right (k : Nat) {a b : Nat} (h : a ≤ b) : Nat.min a k ≤ Nat.min b k :=
  Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) h, Nat.min_le_right _ _⟩

private lemma pretowerMor_assoc {C : PostnikovCat.{u}} {W X Y Z : PostnikovPretower C}
    (h : PretowerMor Y Z) (g : PretowerMor X Y) (f : PretowerMor W X) :
    PretowerMor.comp (PretowerMor.comp h g) f = PretowerMor.comp h (PretowerMor.comp g f) :=
  (PostCat C).assoc h g f

private lemma pretowerMor_id_comp {C : PostnikovCat.{u}} {X Y : PostnikovPretower C}
    (f : PretowerMor X Y) : PretowerMor.comp (PretowerMor.id Y) f = f :=
  (PostCat C).id_comp f

private lemma pretowerMor_comp_id {C : PostnikovCat.{u}} {X Y : PostnikovPretower C}
    (f : PretowerMor X Y) : PretowerMor.comp f (PretowerMor.id X) = f :=
  (PostCat C).comp_id f

private lemma towerProjLe_eq_inv {C : Cat.{u}} (T : Tower C) {a b : Nat} (h1 : b ≤ a) (h2 : a ≤ b) :
    C.comp (towerProjLe T h2) (towerProjLe T h1) = C.id (T.obj a) := by
  have heq : a = b := Nat.le_antisymm h2 h1
  subst heq
  rw [towerProjLe_refl, C.id_comp]

private lemma towerProjLe_isIso_of_le_ge {C : Cat.{u}} (T : Tower C) {a b : Nat} (h1 : b ≤ a) (h2 : a ≤ b) :
    IsIso (towerProjLe T h1) :=
  ⟨towerProjLe T h2, towerProjLe_eq_inv T h1 h2, towerProjLe_eq_inv T h2 h1⟩

/-- `k`-stabilization of a Postnikov pretower `S`. -/
private def stabPretower {C : PostnikovCat.{u}} (S : PostnikovPretower C) (k : Nat) :
    PostnikovPretower C where
  toTower := {
    obj := fun n => S.toTower.obj (Nat.min n k)
    proj := fun n => towerProjLe S.toTower (min_le_min_right k (Nat.le_succ n))
  }
  exhibits := fun n => by
    by_cases h : n < k
    · have hmin : Nat.min n k = n := Nat.min_eq_left (Nat.le_of_lt h)
      have h1 := exhibitsTrunc_towerProjLe S (min_le_min_right k (Nat.le_succ n))
      change ExhibitsTrunc C n (towerProjLe S.toTower (min_le_min_right k (Nat.le_succ n)))
      exact Eq.mp (congrArg (fun m => ExhibitsTrunc C m (towerProjLe S.toTower (min_le_min_right k (Nat.le_succ n)))) hmin) h1
    · have hkn : k ≤ n := Nat.le_of_not_lt h
      have hge : Nat.min (n + 1) k ≤ Nat.min n k :=
        Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_right _ _) hkn, Nat.min_le_right _ _⟩
      have hiso : IsIso (towerProjLe S.toTower (min_le_min_right k (Nat.le_succ n))) :=
        towerProjLe_isIso_of_le_ge S.toTower _ hge
      refine ⟨isTrunc_of_le C (Nat.min_le_left n k) (S.exhibits (Nat.min n k)).1, fun Z _ f => ?_⟩
      rcases hiso with ⟨e', he'1, he'2⟩
      refine ⟨C.comp f e', ?_, ?_⟩
      · rw [C.assoc, he'1, C.comp_id]
      · intro g' hg'
        calc g' = C.comp g' (C.id _) := (C.comp_id _).symm
          _ = C.comp g' (C.comp _ e') := by rw [he'2]
          _ = C.comp (C.comp g' _) e' := (C.assoc _ _ _).symm
          _ = C.comp f e' := by rw [hg']

private lemma isPostTrunc_stab {C : PostnikovCat.{u}} (S : PostnikovPretower C) (k : Nat) :
    IsPostTrunc k (stabPretower S k) := fun m hkm =>
  towerProjLe_isIso_of_le_ge S.toTower (min_le_min_right k (Nat.le_succ m))
    (Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_right _ _) hkm, Nat.min_le_right _ _⟩)

private def stabLeg {C : PostnikovCat.{u}} (S : PostnikovPretower C) (k : Nat) :
    PretowerMor S (stabPretower S k) where
  app := fun n => towerProjLe S.toTower (Nat.min_le_left n k)
  comm := fun n => by
    dsimp [stabPretower]
    rw [towerProjLe_comp, ← towerProjLe_succ_self S.toTower n, towerProjLe_comp]

private lemma exhibitsPostTrunc_stabLeg {C : PostnikovCat.{u}} (S : PostnikovPretower C) (k : Nat) :
    ExhibitsPostTrunc k (stabLeg S k) := by
  refine ⟨isPostTrunc_stab S k, fun Z hZ f => ?_⟩
  have hiso : ∀ n (hkn : k ≤ n), ∃ inv : C.Hom (Z.toTower.obj k) (Z.toTower.obj n),
      C.comp inv (towerProjLe Z.toTower hkn) = C.id _ ∧
      C.comp (towerProjLe Z.toTower hkn) inv = C.id _ :=
    fun n hkn => towerProjLe_isIso hZ (Nat.le_refl k) hkn
  let inv : ∀ n, k ≤ n → C.Hom (Z.toTower.obj k) (Z.toTower.obj n) :=
    fun n hkn => Classical.choose (hiso n hkn)
  have hinv : ∀ n (hkn : k ≤ n),
      C.comp (inv n hkn) (towerProjLe Z.toTower hkn) = C.id _ ∧
      C.comp (towerProjLe Z.toTower hkn) (inv n hkn) = C.id _ :=
    fun n hkn => Classical.choose_spec (hiso n hkn)
  have hinv_proj : ∀ n (hkn : k ≤ n),
      C.comp (Z.toTower.proj n) (inv (n + 1) (Nat.le_trans hkn (Nat.le_succ n))) = inv n hkn := by
    intro n hkn
    have h1 : C.comp (towerProjLe Z.toTower hkn) (C.comp (Z.toTower.proj n) (inv (n + 1) (Nat.le_trans hkn (Nat.le_succ n)))) =
        C.id (Z.toTower.obj k) := by
      rw [← C.assoc, ← towerProjLe_step Z.toTower hkn]
      exact (hinv (n + 1) (Nat.le_trans hkn (Nat.le_succ n))).2
    calc C.comp (Z.toTower.proj n) (inv (n + 1) (Nat.le_trans hkn (Nat.le_succ n)))
        = C.comp (C.id _) (C.comp (Z.toTower.proj n) (inv (n + 1) (Nat.le_trans hkn (Nat.le_succ n)))) := (C.id_comp _).symm
      _ = C.comp (C.comp (inv n hkn) (towerProjLe Z.toTower hkn)) (C.comp (Z.toTower.proj n) (inv (n + 1) (Nat.le_trans hkn (Nat.le_succ n)))) := by
          rw [(hinv n hkn).1]
      _ = C.comp (inv n hkn) (C.comp (towerProjLe Z.toTower hkn) (C.comp (Z.toTower.proj n) (inv (n + 1) (Nat.le_trans hkn (Nat.le_succ n))))) := C.assoc _ _ _
      _ = C.comp (inv n hkn) (C.id _) := by rw [h1]
      _ = inv n hkn := C.comp_id _
  have hinv_k : inv k (Nat.le_refl k) = C.id (Z.toTower.obj k) := by
    have h1 := (hinv k (Nat.le_refl k)).1
    rw [towerProjLe_refl, C.comp_id] at h1
    exact h1
  -- Define `gApp` using `towerProjLe` (ZERO `▸`!)
  let gApp : ∀ n, C.Hom ((stabPretower S k).toTower.obj n) (Z.toTower.obj n) := fun n =>
    if h : n ≤ k then
      C.comp (f.app n) (towerProjLe S.toTower (Nat.le_min.mpr ⟨Nat.le_refl n, h⟩))
    else
      have hkn : k ≤ n := Nat.le_of_not_lt (fun h' => h (Nat.le_of_lt h'))
      C.comp (inv n hkn) (C.comp (f.app k) (towerProjLe S.toTower (Nat.le_min.mpr ⟨hkn, Nat.le_refl k⟩)))
  have hg_comm : ∀ n, C.comp (Z.toTower.proj n) (gApp (n + 1)) = C.comp (gApp n) ((stabPretower S k).toTower.proj n) := by
    intro n
    by_cases h1 : n + 1 ≤ k
    · have h0 : n ≤ k := Nat.le_trans (Nat.le_succ n) h1
      dsimp only [gApp, stabPretower]
      rw [dif_pos h1, dif_pos h0, ← C.assoc, f.comm n, C.assoc, C.assoc,
        ← towerProjLe_succ_self S.toTower n, towerProjLe_comp, towerProjLe_comp]
    · by_cases h0 : n ≤ k
      · have hnk : n = k := Nat.le_antisymm h0 (Nat.le_of_not_lt (fun h => h1 h))
        subst hnk
        dsimp only [gApp, stabPretower]
        rw [dif_neg h1, dif_pos (Nat.le_refl n), ← C.assoc, hinv_proj n (Nat.le_refl n), hinv_k, C.id_comp,
          C.assoc, towerProjLe_comp]
      · have hkn : k ≤ n := Nat.le_of_not_lt (fun h => h0 (Nat.le_of_lt h))
        dsimp only [gApp, stabPretower]
        rw [dif_neg h1, dif_neg h0, ← C.assoc, hinv_proj n hkn, C.assoc, C.assoc, towerProjLe_comp]
  let g : PretowerMor (stabPretower S k) Z := ⟨gApp, hg_comm⟩
  refine ⟨g, ?_, ?_⟩
  · apply pretowerMor_ext; intro n
    change C.comp (gApp n) ((stabLeg S k).app n) = f.app n
    by_cases h : n ≤ k
    · dsimp only [gApp, stabLeg, stabPretower]
      rw [dif_pos h, C.assoc, towerProjLe_eq_inv S.toTower, C.comp_id]
    · have hkn : k ≤ n := Nat.le_of_not_lt (fun h' => h (Nat.le_of_lt h'))
      dsimp only [gApp, stabLeg, stabPretower]
      rw [dif_neg h, C.assoc, C.assoc, towerProjLe_comp, ← towerProjLe_mor f hkn, ← C.assoc, (hinv n hkn).1, C.id_comp]
  · intro g' hg'
    apply pretowerMor_ext; intro n
    have hn := congrArg (fun m => m.app n) hg'
    change C.comp (g'.app n) ((stabLeg S k).app n) = f.app n at hn
    change g'.app n = gApp n
    by_cases h : n ≤ k
    · dsimp only [gApp]
      rw [dif_pos h, ← hn]
      exact (C.comp_id (g'.app n)).symm.trans
        ((congrArg (C.comp (g'.app n)) (towerProjLe_eq_inv S.toTower (Nat.le_min.mpr ⟨Nat.le_refl n, h⟩) (Nat.min_le_left n k)).symm).trans
          (C.assoc _ _ _).symm)
    · have hkn : k ≤ n := Nat.le_of_not_lt (fun h' => h (Nat.le_of_lt h'))
      have hk := congrArg (fun m => m.app k) hg'
      change C.comp (g'.app k) ((stabLeg S k).app k) = f.app k at hk
      have hmor := towerProjLe_mor g' hkn
      have hstab_proj : ∀ {a b : Nat} (hab : a ≤ b),
          towerProjLe (stabPretower S k).toTower hab = towerProjLe S.toTower (min_le_min_right k hab) := by
        intro a b hab
        induction hab with
        | refl => rw [towerProjLe_refl, towerProjLe_refl]; rfl
        | step hab ih =>
          rw [towerProjLe_step (stabPretower S k).toTower hab, ih]
          exact towerProjLe_comp S.toTower (min_le_min_right k hab) (min_le_min_right k (Nat.le_succ _))
      rw [hstab_proj hkn] at hmor
      dsimp only [gApp]
      rw [dif_neg h, ← hk]
      dsimp only [stabLeg]
      exact (C.id_comp _).symm.trans
        ((congrArg (fun x => C.comp x _) (hinv n hkn).1.symm).trans
          ((C.assoc _ _ _).trans
            ((congrArg (C.comp (inv n hkn)) hmor).trans
              (congrArg (C.comp (inv n hkn))
                ((congrArg (C.comp (g'.app k)) (towerProjLe_comp S.toTower (Nat.min_le_left k k) (Nat.le_min.mpr ⟨hkn, Nat.le_refl k⟩)).symm).trans
                  (C.assoc _ _ _).symm)))))

private lemma exhibitsPostTrunc_unique_iso {C : PostnikovCat.{u}} (k : Nat)
    {S T₁ T₂ : PostnikovPretower C} {p : PretowerMor S T₁} {q : PretowerMor S T₂}
    (hp : ExhibitsPostTrunc k p) (hq : ExhibitsPostTrunc k q) :
    ∃ (e : PretowerMor T₁ T₂) (e' : PretowerMor T₂ T₁),
      PretowerMor.comp e p = q ∧ PretowerMor.comp e' q = p ∧
      PretowerMor.comp e' e = PretowerMor.id T₁ ∧ PretowerMor.comp e e' = PretowerMor.id T₂ := by
  rcases hp.2 T₂ hq.1 q with ⟨e, he, _⟩
  rcases hq.2 T₁ hp.1 p with ⟨e', he', _⟩
  have h1 : PretowerMor.comp e' e = PretowerMor.id T₁ := by
    have hcomp : PretowerMor.comp (PretowerMor.comp e' e) p = p := by
      rw [pretowerMor_assoc, he, he']
    have hid : PretowerMor.comp (PretowerMor.id T₁) p = p := pretowerMor_id_comp p
    rcases hp.2 T₁ hp.1 p with ⟨u, _, hu_uniq⟩
    exact (hu_uniq _ hcomp).trans (hu_uniq _ hid).symm
  have h2 : PretowerMor.comp e e' = PretowerMor.id T₂ := by
    have hcomp : PretowerMor.comp (PretowerMor.comp e e') q = q := by
      rw [pretowerMor_assoc, he', he]
    have hid : PretowerMor.comp (PretowerMor.id T₂) q = q := pretowerMor_id_comp q
    rcases hq.2 T₂ hq.1 q with ⟨u, _, hu_uniq⟩
    exact (hu_uniq _ hcomp).trans (hu_uniq _ hid).symm
  exact ⟨e, e', he, he', h1, h2⟩

private lemma part5 (C : PostnikovCat.{u}) :
    (∀ S : PostnikovPretower C,
      ∃ (τ : Tower (PostCat C)) (c : Cone τ S),
        (∀ k : Nat, ExhibitsPostTrunc k (τ.proj k)) ∧
        (∀ k : Nat, ExhibitsPostTrunc k (c.leg k)) ∧
        IsLimitCone c) ∧
    (∀ (τ : Tower (PostCat C)),
      (∀ k : Nat, ExhibitsPostTrunc k (τ.proj k)) →
      ∃ (D : PostnikovPretower C) (c : Cone τ D),
        IsLimitCone c ∧ ∀ k : Nat, ExhibitsPostTrunc k (c.leg k)) := by
  constructor
  · -- (5a) Stabilization tower of `S`
    intro S
    let τ : Tower (PostCat C) := {
      obj := fun k => stabPretower S k
      proj := fun k => {
        app := fun n => towerProjLe S.toTower (min_le_min_left n (Nat.le_succ k))
        comm := fun n => by
          dsimp [stabPretower]
          rw [towerProjLe_comp, towerProjLe_comp]
      }
    }
    let c : Cone τ S := {
      leg := fun k => stabLeg S k
      comm := fun k => by
        apply pretowerMor_ext; intro n
        change C.comp (towerProjLe S.toTower (min_le_min_left n (Nat.le_succ k)))
          (towerProjLe S.toTower (Nat.min_le_left n (k + 1))) =
          towerProjLe S.toTower (Nat.min_le_left n k)
        rw [towerProjLe_comp]
    }
    have hτ_projLe : ∀ {a b : Nat} (hab : a ≤ b) (n : Nat),
        (towerProjLe τ hab).app n = towerProjLe S.toTower (min_le_min_left n hab) := by
      intro a b hab n
      induction hab with
      | refl =>
        rw [towerProjLe_refl, towerProjLe_refl]; rfl
      | step hab ih =>
        rw [towerProjLe_step τ hab]
        change C.comp ((towerProjLe τ hab).app n) ((τ.proj _).app n) = _
        rw [ih]
        exact towerProjLe_comp S.toTower (min_le_min_left n hab) (min_le_min_left n (Nat.le_succ _))
    refine ⟨τ, c, ?_, fun k => exhibitsPostTrunc_stabLeg S k, ?_⟩
    · -- ExhibitsPostTrunc k (τ.proj k)
      intro k
      refine ⟨isPostTrunc_stab S k, fun Z hZ f => ?_⟩
      rcases (exhibitsPostTrunc_stabLeg S k).2 Z hZ (PretowerMor.comp f (stabLeg S (k + 1))) with
        ⟨g, hg, hg_uniq⟩
      have hZ1 : IsPostTrunc (k + 1) Z := fun m hm => hZ m (Nat.le_trans (Nat.le_succ k) hm)
      refine ⟨g, ?_, ?_⟩
      · rcases (exhibitsPostTrunc_stabLeg S (k + 1)).2 Z hZ1 (PretowerMor.comp f (stabLeg S (k + 1))) with
          ⟨u, _, hu_uniq⟩
        have hcomm_k : PretowerMor.comp (τ.proj k) (stabLeg S (k + 1)) = stabLeg S k := c.comm k
        have h1 : PretowerMor.comp (PretowerMor.comp g (τ.proj k)) (stabLeg S (k + 1)) =
            PretowerMor.comp f (stabLeg S (k + 1)) := by
          rw [pretowerMor_assoc, hcomm_k, hg]
        exact (hu_uniq _ h1).trans (hu_uniq f rfl).symm
      · intro g' hg'
        apply hg_uniq
        have hcomm_k : PretowerMor.comp (τ.proj k) (stabLeg S (k + 1)) = stabLeg S k := c.comm k
        rw [← hcomm_k, ← pretowerMor_assoc, hg']
    · -- IsLimitCone c
      intro (W : PostnikovPretower C) d
      let dn (k n : Nat) : C.Hom (W.toTower.obj n) (S.toTower.obj (Nat.min n k)) := (d.leg k).app n
      let uApp : ∀ n, C.Hom (W.toTower.obj n) (S.toTower.obj n) :=
        fun n => C.comp (towerProjLe S.toTower (Nat.le_min.mpr ⟨Nat.le_refl n, Nat.le_refl n⟩)) (dn n n)
      have hu_comm : ∀ n, C.comp (S.toTower.proj n) (uApp (n + 1)) = C.comp (uApp n) (W.toTower.proj n) := by
        intro n
        have h1 : C.comp (towerProjLe S.toTower (min_le_min_left n (Nat.le_succ n))) (dn (n + 1) n) = dn n n :=
          congrArg (fun m => m.app n) (d.comm n)
        have h2 : C.comp (towerProjLe S.toTower (min_le_min_right (n + 1) (Nat.le_succ n))) (dn (n + 1) (n + 1)) =
            C.comp (dn (n + 1) n) (W.toTower.proj n) := (d.leg (n + 1)).comm n
        dsimp only [uApp]
        have hle_diag : C.comp (towerProjLe S.toTower (Nat.le_succ n)) (towerProjLe S.toTower (Nat.le_min.mpr ⟨Nat.le_refl (n + 1), Nat.le_refl (n + 1)⟩)) =
            C.comp (towerProjLe S.toTower (Nat.le_min.mpr ⟨Nat.le_refl n, Nat.le_refl n⟩))
              (C.comp (towerProjLe S.toTower (min_le_min_left n (Nat.le_succ n)))
                (towerProjLe S.toTower (min_le_min_right (n + 1) (Nat.le_succ n)))) := by
          rw [towerProjLe_comp, towerProjLe_comp, towerProjLe_comp]
        rw [← towerProjLe_succ_self S.toTower n, ← C.assoc, hle_diag, C.assoc, C.assoc, h2]
        rw [← C.assoc (towerProjLe S.toTower (min_le_min_left n (Nat.le_succ n))), h1, ← C.assoc]
      let u : PretowerMor W S := ⟨uApp, hu_comm⟩
      refine ⟨u, ?_, ?_⟩
      · intro k
        apply pretowerMor_ext; intro n
        change C.comp (towerProjLe S.toTower (Nat.min_le_left n k)) (uApp n) = dn k n
        dsimp only [uApp]
        rw [← C.assoc, towerProjLe_comp]
        by_cases h : n ≤ k
        · have hd : C.comp ((towerProjLe τ h).app n) (dn k n) = dn n n :=
            congrArg (fun m => m.app n) (towerProjLe_cone d h)
          rw [hτ_projLe h n] at hd
          rw [← hd]
          exact (C.assoc _ _ _).symm.trans ((congrArg (fun x => C.comp x _) (towerProjLe_eq_inv S.toTower _ _)).trans (C.id_comp _))
        · have hkn : k ≤ n := Nat.le_of_not_lt (fun h' => h (Nat.le_of_lt h'))
          have hd : C.comp ((towerProjLe τ hkn).app n) (dn n n) = dn k n :=
            congrArg (fun m => m.app n) (towerProjLe_cone d hkn)
          rw [hτ_projLe hkn n] at hd
          exact hd
      · intro (u' : PretowerMor W S) hu'
        apply pretowerMor_ext; intro n
        have hn : C.comp (towerProjLe S.toTower (Nat.min_le_left n n)) (u'.app n) = dn n n :=
          congrArg (fun m => m.app n) (hu' n)
        change u'.app n = uApp n
        dsimp only [uApp]
        rw [← hn, ← C.assoc, towerProjLe_eq_inv S.toTower, C.id_comp]
  · -- (5b) Diagonal limit of a tower of pretowers `τ`
    intro τ hτ
    have hτ_proj_iso : ∀ k m, m ≤ k → IsIso ((τ.proj k).app m) := by
      intro k m hmk
      rcases exhibitsPostTrunc_unique_iso k (hτ k) (exhibitsPostTrunc_stabLeg (τ.obj (k + 1)) k) with
        ⟨e, e', _, he', hee'1, hee'2⟩
      have h2 := congrArg (fun f => f.app m) he'
      have h3 := congrArg (fun f => f.app m) hee'1
      have h4 := congrArg (fun f => f.app m) hee'2
      change C.comp (e'.app m) ((stabLeg (τ.obj (k + 1)) k).app m) = (τ.proj k).app m at h2
      change C.comp (e'.app m) (e.app m) = C.id _ at h3
      change C.comp (e.app m) (e'.app m) = C.id _ at h4
      have hstab_iso : IsIso ((stabLeg (τ.obj (k + 1)) k).app m) :=
        towerProjLe_isIso_of_le_ge (τ.obj (k + 1)).toTower (Nat.min_le_left m k)
          (Nat.le_min.mpr ⟨Nat.le_refl m, hmk⟩)
      rw [← h2]
      exact isIso_comp ⟨e.app m, h4, h3⟩ hstab_iso
    have hτ_projLe_iso : ∀ {a b : Nat} (hab : a ≤ b) (m : Nat), m ≤ a → IsIso ((towerProjLe τ hab).app m) := by
      intro a b hab m hma
      induction hab with
      | refl =>
        rw [towerProjLe_refl]
        exact isIso_id ((τ.obj a).toTower.obj m)
      | step hab ih =>
        rw [towerProjLe_step τ hab]
        exact isIso_comp ih (hτ_proj_iso _ m (Nat.le_trans hma hab))
    let D : PostnikovPretower C := {
      toTower := {
        obj := fun n => (τ.obj n).toTower.obj n
        proj := fun n => C.comp ((τ.proj n).app n) ((τ.obj (n + 1)).toTower.proj n)
      }
      exhibits := fun n =>
        exhibitsTrunc_comp_iso C n ((τ.obj (n + 1)).exhibits n) (hτ_proj_iso n n (Nat.le_refl n))
          ((τ.obj n).exhibits n).1
    }
    let invTau : ∀ {n k : Nat}, n ≤ k → C.Hom ((τ.obj n).toTower.obj n) ((τ.obj k).toTower.obj n) :=
      fun h => Classical.choose (hτ_projLe_iso h _ (Nat.le_refl _))
    have hinvTau : ∀ {n k : Nat} (h : n ≤ k),
        C.comp (invTau h) ((towerProjLe τ h).app n) = C.id _ ∧
        C.comp ((towerProjLe τ h).app n) (invTau h) = C.id _ :=
      fun h => Classical.choose_spec (hτ_projLe_iso h _ (Nat.le_refl _))
    let cLegApp (k n : Nat) : C.Hom (D.toTower.obj n) ((τ.obj k).toTower.obj n) :=
      if h : n ≤ k then invTau h
      else (towerProjLe τ (Nat.le_of_not_lt (fun h' => h (Nat.le_of_lt h')))).app n
    have hcLeg_comm : ∀ k n,
        C.comp ((τ.obj k).toTower.proj n) (cLegApp k (n + 1)) = C.comp (cLegApp k n) (D.toTower.proj n) := by
      intro k n
      by_cases h1 : n + 1 ≤ k
      · have h0 : n ≤ k := Nat.le_trans (Nat.le_succ n) h1
        dsimp only [cLegApp, D]
        rw [dif_pos h1, dif_pos h0]
        have hpost : C.comp ((towerProjLe τ h0).app n) (C.comp ((τ.obj k).toTower.proj n) (invTau h1)) =
            C.comp ((towerProjLe τ h0).app n) (C.comp (invTau h0) (C.comp ((τ.proj n).app n) ((τ.obj (n + 1)).toTower.proj n))) := by
          have hsplit : towerProjLe τ h0 = PretowerMor.comp (τ.proj n) (towerProjLe τ h1) := by
            have := towerProjLe_comp τ (Nat.le_succ n) h1
            rw [towerProjLe_succ_self] at this
            exact this.symm
          have hsplit_app := congrArg (fun m => m.app (n + 1)) hsplit
          change (towerProjLe τ h0).app (n + 1) = C.comp ((τ.proj n).app (n + 1)) ((towerProjLe τ h1).app (n + 1)) at hsplit_app
          calc C.comp ((towerProjLe τ h0).app n) (C.comp ((τ.obj k).toTower.proj n) (invTau h1))
              = C.comp (C.comp ((towerProjLe τ h0).app n) ((τ.obj k).toTower.proj n)) (invTau h1) := (C.assoc _ _ _).symm
            _ = C.comp (C.comp ((τ.obj n).toTower.proj n) ((towerProjLe τ h0).app (n + 1))) (invTau h1) := by rw [← (towerProjLe τ h0).comm n]
            _ = C.comp ((τ.obj n).toTower.proj n) (C.comp ((towerProjLe τ h0).app (n + 1)) (invTau h1)) := C.assoc _ _ _
            _ = C.comp ((τ.obj n).toTower.proj n) (C.comp (C.comp ((τ.proj n).app (n + 1)) ((towerProjLe τ h1).app (n + 1))) (invTau h1)) := by rw [hsplit_app]
            _ = C.comp ((τ.obj n).toTower.proj n) (C.comp ((τ.proj n).app (n + 1)) (C.comp ((towerProjLe τ h1).app (n + 1)) (invTau h1))) := by rw [C.assoc ((τ.proj n).app (n + 1))]
            _ = C.comp ((τ.obj n).toTower.proj n) ((τ.proj n).app (n + 1)) := by rw [(hinvTau h1).2, C.comp_id]
            _ = C.comp ((τ.proj n).app n) ((τ.obj (n + 1)).toTower.proj n) := (τ.proj n).comm n
            _ = C.comp (C.id _) (C.comp ((τ.proj n).app n) ((τ.obj (n + 1)).toTower.proj n)) := (C.id_comp _).symm
            _ = C.comp (C.comp ((towerProjLe τ h0).app n) (invTau h0)) (C.comp ((τ.proj n).app n) ((τ.obj (n + 1)).toTower.proj n)) := by rw [(hinvTau h0).2]
            _ = C.comp ((towerProjLe τ h0).app n) (C.comp (invTau h0) (C.comp ((τ.proj n).app n) ((τ.obj (n + 1)).toTower.proj n))) := C.assoc _ _ _
        calc C.comp ((τ.obj k).toTower.proj n) (invTau h1)
            = C.comp (C.id _) (C.comp ((τ.obj k).toTower.proj n) (invTau h1)) := (C.id_comp _).symm
          _ = C.comp (C.comp (invTau h0) ((towerProjLe τ h0).app n)) (C.comp ((τ.obj k).toTower.proj n) (invTau h1)) := by
              rw [(hinvTau h0).1]
          _ = C.comp (invTau h0) (C.comp ((towerProjLe τ h0).app n) (C.comp ((τ.obj k).toTower.proj n) (invTau h1))) := C.assoc _ _ _
          _ = C.comp (invTau h0) (C.comp ((towerProjLe τ h0).app n) (C.comp (invTau h0) (C.comp ((τ.proj n).app n) ((τ.obj (n + 1)).toTower.proj n)))) := by rw [hpost]
          _ = C.comp (C.comp (invTau h0) ((towerProjLe τ h0).app n)) (C.comp (invTau h0) (C.comp ((τ.proj n).app n) ((τ.obj (n + 1)).toTower.proj n))) := (C.assoc _ _ _).symm
          _ = C.comp (invTau h0) (C.comp ((τ.proj n).app n) ((τ.obj (n + 1)).toTower.proj n)) := by rw [(hinvTau h0).1, C.id_comp]
      · by_cases h0 : n ≤ k
        · have hnk : n = k := Nat.le_antisymm h0 (Nat.le_of_not_lt (fun h => h1 h))
          subst hnk
          dsimp only [cLegApp, D]
          rw [dif_neg h1, dif_pos (Nat.le_refl n)]
          have hinv_id : invTau (Nat.le_refl n) = C.id _ := by
            have := (hinvTau (Nat.le_refl n)).1
            rw [towerProjLe_refl] at this
            change C.comp (invTau (Nat.le_refl n)) (C.id _) = C.id _ at this
            rw [C.comp_id] at this; exact this
          rw [hinv_id, C.id_comp, towerProjLe_succ_self]
          exact (τ.proj n).comm n
        · have hkn : k ≤ n := Nat.le_of_not_lt (fun h => h0 (Nat.le_of_lt h))
          dsimp only [cLegApp, D]
          rw [dif_neg h1, dif_neg h0]
          rw [towerProjLe_step τ hkn]
          change C.comp ((τ.obj k).toTower.proj n) (C.comp ((towerProjLe τ hkn).app (n + 1)) ((τ.proj n).app (n + 1))) =
            C.comp ((towerProjLe τ hkn).app n) (C.comp ((τ.proj n).app n) ((τ.obj (n + 1)).toTower.proj n))
          rw [← C.assoc, (towerProjLe τ hkn).comm n, C.assoc, (τ.proj n).comm n, ← C.assoc]
    let c : Cone τ D := {
      leg := fun k => ⟨cLegApp k, hcLeg_comm k⟩
      comm := fun k => by
        apply pretowerMor_ext; intro n
        change C.comp ((τ.proj k).app n) (cLegApp (k + 1) n) = cLegApp k n
        by_cases h0 : n ≤ k
        · have h1 : n ≤ k + 1 := Nat.le_trans h0 (Nat.le_succ k)
          dsimp only [cLegApp]
          rw [dif_pos h1, dif_pos h0]
          have hpost : C.comp ((towerProjLe τ h0).app n) (C.comp ((τ.proj k).app n) (invTau h1)) =
              C.comp ((towerProjLe τ h0).app n) (invTau h0) := by
            rw [← C.assoc]
            have : C.comp ((towerProjLe τ h0).app n) ((τ.proj k).app n) = (towerProjLe τ h1).app n := by
              have hcomp := towerProjLe_comp τ h0 (Nat.le_succ k)
              rw [towerProjLe_succ_self] at hcomp
              exact congrArg (fun m => m.app n) hcomp
            rw [this, (hinvTau h1).2, (hinvTau h0).2]
          calc C.comp ((τ.proj k).app n) (invTau h1)
              = C.comp (C.id _) (C.comp ((τ.proj k).app n) (invTau h1)) := (C.id_comp _).symm
            _ = C.comp (C.comp (invTau h0) ((towerProjLe τ h0).app n)) (C.comp ((τ.proj k).app n) (invTau h1)) := by rw [(hinvTau h0).1]
            _ = C.comp (invTau h0) (C.comp ((towerProjLe τ h0).app n) (C.comp ((τ.proj k).app n) (invTau h1))) := C.assoc _ _ _
            _ = C.comp (invTau h0) (C.comp ((towerProjLe τ h0).app n) (invTau h0)) := by rw [hpost]
            _ = C.comp (C.comp (invTau h0) ((towerProjLe τ h0).app n)) (invTau h0) := (C.assoc _ _ _).symm
            _ = invTau h0 := by rw [(hinvTau h0).1, C.id_comp]
        · by_cases h1 : n ≤ k + 1
          · have hnk : n = k + 1 := Nat.le_antisymm h1 (Nat.le_of_not_lt (fun h => h0 (Nat.le_of_lt_succ h)))
            subst hnk
            dsimp only [cLegApp]
            rw [dif_pos (Nat.le_refl _), dif_neg h0]
            have hinv_id : invTau (Nat.le_refl (k + 1)) = C.id _ := by
              have := (hinvTau (Nat.le_refl (k + 1))).1
              rw [towerProjLe_refl] at this
              change C.comp (invTau (Nat.le_refl (k + 1))) (C.id _) = C.id _ at this
              rw [C.comp_id] at this; exact this
            rw [hinv_id, C.comp_id, towerProjLe_succ_self]
          · have hkn1 : k + 1 ≤ n := Nat.le_of_not_lt (fun h => h1 (Nat.le_of_lt h))
            dsimp only [cLegApp]
            rw [dif_neg h1, dif_neg h0]
            have hcomp := towerProjLe_comp τ (Nat.le_succ k) hkn1
            rw [towerProjLe_succ_self] at hcomp
            exact congrArg (fun m => m.app n) hcomp
    }
    refine ⟨D, c, ?_, ?_⟩
    · -- IsLimitCone c
      intro (W : PostnikovPretower C) d
      let uApp : ∀ n, C.Hom (W.toTower.obj n) (D.toTower.obj n) := fun n => (d.leg n).app n
      have hu_comm : ∀ n, C.comp (D.toTower.proj n) (uApp (n + 1)) = C.comp (uApp n) (W.toTower.proj n) := by
        intro n
        have h1 := congrArg (fun m => m.app n) (d.comm n)
        have h2 := (d.leg (n + 1)).comm n
        change C.comp ((τ.proj n).app n) ((d.leg (n + 1)).app n) = (d.leg n).app n at h1
        dsimp only [D, uApp]
        rw [C.assoc, h2, ← C.assoc, h1]
      let u : PretowerMor W D := ⟨uApp, hu_comm⟩
      refine ⟨u, ?_, ?_⟩
      · intro k
        apply pretowerMor_ext; intro n
        change C.comp (cLegApp k n) ((d.leg n).app n) = (d.leg k).app n
        by_cases h : n ≤ k
        · dsimp only [cLegApp]; rw [dif_pos h]
          have hd := congrArg (fun m => m.app n) (towerProjLe_cone d h)
          change C.comp ((towerProjLe τ h).app n) ((d.leg k).app n) = (d.leg n).app n at hd
          rw [← hd, ← C.assoc, (hinvTau h).1, C.id_comp]
        · have hkn : k ≤ n := Nat.le_of_not_lt (fun h' => h (Nat.le_of_lt h'))
          dsimp only [cLegApp]; rw [dif_neg h]
          exact congrArg (fun m => m.app n) (towerProjLe_cone d hkn)
      · intro u' hu'
        apply pretowerMor_ext; intro n
        have hn := congrArg (fun m => m.app n) (hu' n)
        change C.comp (cLegApp n n) (u'.app n) = (d.leg n).app n at hn
        dsimp only [cLegApp] at hn
        rw [dif_pos (Nat.le_refl n)] at hn
        have hinv_id : invTau (Nat.le_refl n) = C.id _ := by
          have := (hinvTau (Nat.le_refl n)).1
          rw [towerProjLe_refl] at this
          change C.comp (invTau (Nat.le_refl n)) (C.id _) = C.id _ at this
          rw [C.comp_id] at this; exact this
        rw [hinv_id, C.id_comp] at hn
        exact hn
    · -- ∀ k, ExhibitsPostTrunc k (c.leg k)
      intro k
      rcases (exhibitsPostTrunc_stabLeg D k).2 (τ.obj k) (hτ k).1 (c.leg k) with ⟨e, he, _⟩
      have he_iso : ∀ n, IsIso (e.app n) := by
        intro n
        by_cases h : n ≤ k
        · have hn := congrArg (fun m => m.app n) he
          change C.comp (e.app n) ((stabLeg D k).app n) = cLegApp k n at hn
          dsimp only [stabLeg, cLegApp] at hn
          rw [dif_pos h] at hn
          have hcomp : e.app n = C.comp (invTau h) (towerProjLe D.toTower (Nat.le_min.mpr ⟨Nat.le_refl n, h⟩)) :=
            (C.comp_id (e.app n)).symm.trans
              ((congrArg (C.comp (e.app n)) (towerProjLe_eq_inv D.toTower (Nat.le_min.mpr ⟨Nat.le_refl n, h⟩) (Nat.min_le_left n k)).symm).trans
                ((C.assoc _ _ _).symm.trans (congrArg (fun x => C.comp x _) hn)))
          rw [hcomp]
          exact isIso_comp (isIso_symm (hinvTau h).1 (hinvTau h).2)
            (towerProjLe_isIso_of_le_ge D.toTower _ (Nat.min_le_left n k))
        · have hkn : k ≤ n := Nat.le_of_not_lt (fun h' => h (Nat.le_of_lt h'))
          have hmor := towerProjLe_mor e hkn
          have hleft_iso : IsIso (towerProjLe (τ.obj k).toTower hkn) := towerProjLe_isIso (hτ k).1 (Nat.le_refl k) hkn
          have hright_iso : IsIso (towerProjLe (stabPretower D k).toTower hkn) :=
            towerProjLe_isIso (isPostTrunc_stab D k) (Nat.le_refl k) hkn
          have hek_iso : IsIso (e.app k) := by
            have hk := congrArg (fun m => m.app k) he
            change C.comp (e.app k) ((stabLeg D k).app k) = cLegApp k k at hk
            dsimp only [stabLeg, cLegApp] at hk
            rw [dif_pos (Nat.le_refl k)] at hk
            have hcomp : e.app k = C.comp (invTau (Nat.le_refl k)) (towerProjLe D.toTower (Nat.le_min.mpr ⟨Nat.le_refl k, Nat.le_refl k⟩)) :=
              (C.comp_id (e.app k)).symm.trans
                ((congrArg (C.comp (e.app k)) (towerProjLe_eq_inv D.toTower (Nat.le_min.mpr ⟨Nat.le_refl k, Nat.le_refl k⟩) (Nat.min_le_left k k)).symm).trans
                  ((C.assoc _ _ _).symm.trans (congrArg (fun x => C.comp x _) hk)))
            rw [hcomp]
            exact isIso_comp (isIso_symm (hinvTau (Nat.le_refl k)).1 (hinvTau (Nat.le_refl k)).2)
              (towerProjLe_isIso_of_le_ge D.toTower _ (Nat.min_le_left k k))
          rcases hleft_iso with ⟨l', hl'1, hl'2⟩
          have hcomp_eq : e.app n = C.comp l' (C.comp (e.app k) (towerProjLe (stabPretower D k).toTower hkn)) := by
            rw [← hmor, ← C.assoc, hl'1, C.id_comp]
          rw [hcomp_eq]
          exact isIso_comp (isIso_symm hl'1 hl'2) (isIso_comp hek_iso hright_iso)
      let e'App : ∀ n, C.Hom ((τ.obj k).toTower.obj n) ((stabPretower D k).toTower.obj n) :=
        fun n => Classical.choose (he_iso n)
      have he'Spec : ∀ n, C.comp (e'App n) (e.app n) = C.id _ ∧ C.comp (e.app n) (e'App n) = C.id _ :=
        fun n => Classical.choose_spec (he_iso n)
      let e' : PretowerMor (τ.obj k) (stabPretower D k) := {
        app := e'App
        comm := fun n => by
          calc C.comp ((stabPretower D k).toTower.proj n) (e'App (n + 1))
              = C.comp (C.id _) (C.comp ((stabPretower D k).toTower.proj n) (e'App (n + 1))) := (C.id_comp _).symm
            _ = C.comp (C.comp (e'App n) (e.app n)) (C.comp ((stabPretower D k).toTower.proj n) (e'App (n + 1))) := by rw [(he'Spec n).1]
            _ = C.comp (e'App n) (C.comp (C.comp (e.app n) ((stabPretower D k).toTower.proj n)) (e'App (n + 1))) := by rw [C.assoc, ← C.assoc (e.app n)]
            _ = C.comp (e'App n) (C.comp (C.comp ((τ.obj k).toTower.proj n) (e.app (n + 1))) (e'App (n + 1))) := by rw [e.comm n]
            _ = C.comp (e'App n) (C.comp ((τ.obj k).toTower.proj n) (C.comp (e.app (n + 1)) (e'App (n + 1)))) := by rw [C.assoc ((τ.obj k).toTower.proj n)]
            _ = C.comp (e'App n) ((τ.obj k).toTower.proj n) := by rw [(he'Spec (n + 1)).2, C.comp_id]
      }
      have hee'1 : PretowerMor.comp e' e = PretowerMor.id _ := pretowerMor_ext (fun n => (he'Spec n).1)
      have hee'2 : PretowerMor.comp e e' = PretowerMor.id _ := pretowerMor_ext (fun n => (he'Spec n).2)
      refine ⟨(hτ k).1, fun Z hZ f => ?_⟩
      rcases (exhibitsPostTrunc_stabLeg D k).2 Z hZ f with ⟨g, hg, hg_uniq⟩
      refine ⟨PretowerMor.comp g e', ?_, ?_⟩
      · calc PretowerMor.comp (PretowerMor.comp g e') (c.leg k)
            = PretowerMor.comp (PretowerMor.comp g e') (PretowerMor.comp e (stabLeg D k)) := by rw [← he]
          _ = PretowerMor.comp g (PretowerMor.comp e' (PretowerMor.comp e (stabLeg D k))) :=
              pretowerMor_assoc g e' (PretowerMor.comp e (stabLeg D k))
          _ = PretowerMor.comp g (PretowerMor.comp (PretowerMor.comp e' e) (stabLeg D k)) := by
              rw [pretowerMor_assoc e' e (stabLeg D k)]
          _ = PretowerMor.comp g (PretowerMor.comp (PretowerMor.id _) (stabLeg D k)) := by rw [hee'1]
          _ = PretowerMor.comp g (stabLeg D k) := by rw [pretowerMor_id_comp]
          _ = f := hg
      · intro g' hg'
        have h1 : PretowerMor.comp (PretowerMor.comp g' e) (stabLeg D k) = f :=
          (pretowerMor_assoc g' e (stabLeg D k)).trans (by rw [he, hg'])
        have h2 : PretowerMor.comp g' e = g := hg_uniq _ h1
        calc g' = PretowerMor.comp g' (PretowerMor.id _) := (pretowerMor_comp_id g').symm
          _ = PretowerMor.comp g' (PretowerMor.comp e e') := by rw [hee'2]
          _ = PretowerMor.comp (PretowerMor.comp g' e) e' := (pretowerMor_assoc g' e e').symm
          _ = PretowerMor.comp g e' := by rw [h2]

end OMA_mo_468162

theorem OMA.solution : type_of% @OMA.S_mo_468162.main :=
  ⟨OMA_mo_468162.part1, OMA_mo_468162.part2, OMA_mo_468162.part3, OMA_mo_468162.part4, OMA_mo_468162.part5⟩
