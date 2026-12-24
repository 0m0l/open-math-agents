import OMAStatements.S_mo_431009

open OMA.S_mo_431009

namespace Kelly
variable {O : Type} (B : BicatOn O) {A C D : O}

lemma cancelL {x y z : B.Hom A C} (i : TwoIso B.TwoMor B.id₂ B.vcomp y z)
    {p q : B.TwoMor x y} (h : B.vcomp i.to p = B.vcomp i.to q) : p = q := by
  have t := congrArg (B.vcomp i.inv) h
  rwa [← B.vcomp_assoc, ← B.vcomp_assoc, i.inv_to, B.vcomp_id_left, B.vcomp_id_left] at t

lemma cancelR {x y z : B.Hom A C} (i : TwoIso B.TwoMor B.id₂ B.vcomp x y)
    {p q : B.TwoMor y z} (h : B.vcomp p i.to = B.vcomp q i.to) : p = q := by
  have t := congrArg (fun a => B.vcomp a i.inv) h
  simp only [B.vcomp_assoc, i.to_inv, B.vcomp_id_right] at t
  exact t

lemma faithL {x y : B.Hom A C} {p q : B.TwoMor x y}
    (h : B.hcomp₂ (B.id₂ (B.id₁ C)) p = B.hcomp₂ (B.id₂ (B.id₁ C)) q) : p = q := by
  apply cancelR B (B.lunit x)
  rw [← B.lunit_nat, ← B.lunit_nat, h]

lemma faithR {x y : B.Hom A C} {p q : B.TwoMor x y}
    (h : B.hcomp₂ p (B.id₂ (B.id₁ A)) = B.hcomp₂ q (B.id₂ (B.id₁ A))) : p = q := by
  apply cancelR B (B.runit x)
  rw [← B.runit_nat, ← B.runit_nat, h]

lemma wl (g : B.Hom C D) {x y z : B.Hom A C} (p : B.TwoMor y z) (q : B.TwoMor x y) :
    B.hcomp₂ (B.id₂ g) (B.vcomp p q) =
      B.vcomp (B.hcomp₂ (B.id₂ g) p) (B.hcomp₂ (B.id₂ g) q) := by
  rw [← B.interchange, B.vcomp_id_left]

lemma wr (f : B.Hom A C) {x y z : B.Hom C D} (p : B.TwoMor y z) (q : B.TwoMor x y) :
    B.hcomp₂ (B.vcomp p q) (B.id₂ f) =
      B.vcomp (B.hcomp₂ p (B.id₂ f)) (B.hcomp₂ q (B.id₂ f)) := by
  rw [← B.interchange, B.vcomp_id_left]

def whisk (f : B.Hom A C) {x y : B.Hom C D} (a : TwoIso B.TwoMor B.id₂ B.vcomp x y) :
    TwoIso B.TwoMor B.id₂ B.vcomp (B.hcomp x f) (B.hcomp y f) where
  to := B.hcomp₂ a.to (B.id₂ f)
  inv := B.hcomp₂ a.inv (B.id₂ f)
  to_inv := by rw [← wr, a.to_inv, B.hcomp₂_id]
  inv_to := by rw [← wr, a.inv_to, B.hcomp₂_id]

lemma left (g : B.Hom C D) (f : B.Hom A C) :
    B.vcomp (B.lunit (B.hcomp g f)).to (B.assoc (B.id₁ D) g f).to =
      B.hcomp₂ (B.lunit g).to (B.id₂ f) := by
  let i := B.id₁ D
  apply faithL B
  apply cancelR B (B.assoc i (B.hcomp i g) f)
  apply cancelR B (whisk B f (B.assoc i i g))
  dsimp only [whisk]
  rw [wl, B.vcomp_assoc, B.vcomp_assoc, B.vcomp_assoc, B.pentagon,
      ← B.vcomp_assoc, B.triangle]
  rw [← B.vcomp_assoc (B.hcomp₂ (B.id₂ i) (B.hcomp₂ (B.lunit g).to (B.id₂ f))) ,
      ← B.assoc_nat, B.vcomp_assoc, ← wr, B.triangle]
  have t := B.assoc_nat (B.runit i).to (B.id₂ g) (B.id₂ f)
  rw [B.hcomp₂_id] at t
  exact t.symm

lemma right (g : B.Hom C D) (f : B.Hom A C) :
    B.vcomp (B.hcomp₂ (B.id₂ g) (B.runit f).to) (B.assoc g f (B.id₁ A)).to =
      (B.runit (B.hcomp g f)).to := by
  let i := B.id₁ A
  apply faithR B
  apply cancelL B (B.assoc g f i)
  rw [wr, ← B.vcomp_assoc, B.assoc_nat, B.vcomp_assoc,
      ← B.triangle f i, wl, B.vcomp_assoc, B.pentagon,
      ← B.vcomp_assoc, ← B.assoc_nat, B.hcomp₂_id, B.vcomp_assoc, B.triangle]

lemma same (A : O) : (B.lunit (B.id₁ A)).to = (B.runit (B.id₁ A)).to := by
  let i := B.id₁ A
  have t := cancelL B (B.lunit i) (B.lunit_nat (B.lunit i).to)
  apply faithR B
  rw [← left, ← t, B.triangle]

variable (U : AltUnit B A)

def phi : TwoIso B.TwoMor B.id₂ B.vcomp (B.id₁ A) U.e where
  to := B.vcomp (B.lunit U.e).to (U.runit' (B.id₁ A)).inv
  inv := B.vcomp (U.runit' (B.id₁ A)).to (B.lunit U.e).inv
  to_inv := by
    rw [B.vcomp_assoc, ← B.vcomp_assoc (U.runit' _).inv, (U.runit' (B.id₁ A)).inv_to,
        B.vcomp_id_left, (B.lunit U.e).to_inv]
  inv_to := by
    rw [B.vcomp_assoc, ← B.vcomp_assoc (B.lunit _).inv, (B.lunit U.e).inv_to,
        B.vcomp_id_left, (U.runit' (B.id₁ A)).to_inv]

lemma base :
    B.vcomp (U.runit' (B.id₁ A)).to (B.hcomp₂ (B.id₂ (B.id₁ A)) (phi B U).to) =
      (B.runit (B.id₁ A)).to := by
  let i := B.id₁ A
  have t : B.vcomp (phi B U).to (U.runit' i).to = (B.lunit U.e).to := by
    dsimp only [phi, i]
    rw [B.vcomp_assoc, (U.runit' (B.id₁ A)).inv_to, B.vcomp_id_right]
  apply cancelL B (phi B U)
  rw [← B.vcomp_assoc, t, B.lunit_nat, same]

lemma altLeft (f : B.Hom C A) :
    B.vcomp (U.lunit' f).to (B.hcomp₂ (phi B U).to (B.id₂ f)) = (B.lunit f).to := by
  let i := B.id₁ A
  apply faithL B
  apply cancelR B (B.assoc i i f)
  rw [wl, B.vcomp_assoc, ← B.assoc_nat, ← B.vcomp_assoc, U.triangle',
      ← wr, base, B.triangle]

lemma altRight (g : B.Hom A C) :
    B.vcomp (U.runit' g).to (B.hcomp₂ (B.id₂ g) (phi B U).to) = (B.runit g).to := by
  apply faithR B
  rw [wr, ← U.triangle', B.vcomp_assoc, B.assoc_nat,
      ← B.vcomp_assoc, ← wl, altLeft, B.triangle]

def weak : BicatOn Unit where
  Hom := fun _ _ => Bool
  TwoMor := fun _ _ => Unit
  id₂ := fun _ => ()
  vcomp := fun _ _ => ()
  vcomp_id_left := by intros; rfl
  vcomp_id_right := by intros; rfl
  vcomp_assoc := by intros; rfl
  id₁ := fun _ => false
  hcomp := fun _ _ => true
  hcomp₂ := fun _ _ => ()
  hcomp₂_id := by intros; rfl
  interchange := by intros; rfl
  assoc := fun _ _ _ => ⟨(), (), rfl, rfl⟩
  assoc_nat := by intros; rfl
  pentagon := by intros; rfl
  lunit := fun _ => ⟨(), (), rfl, rfl⟩
  runit := fun _ => ⟨(), (), rfl, rfl⟩
  lunit_nat := by intros; rfl
  runit_nat := by intros; rfl
  triangle := by intros; rfl

def double : DoubleBicat where
  Obj := Unit
  H := weak
  V := weak
  Sq := fun _ _ _ _ => Unit
  hSqComp := fun _ _ => ()
  vSqComp := fun _ _ => ()
  hSqId := fun _ => ()
  vSqId := fun _ => ()
  act := fun _ _ _ _ _ => ()
  act_id := by intros; rfl
  act_comp := by intros; rfl
  sq_interchange := by intros; rfl
  hSq_lunit := by intros; rfl
  hSq_runit := by intros; rfl
  vSq_lunit := by intros; rfl
  vSq_runit := by intros; rfl
  id_sq_compat := by intros; rfl

end Kelly

open Kelly

theorem OMA.solution : type_of% @OMA.S_mo_431009.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro O B
    exact ⟨fun g f => left B g f, fun g f => right B g f, same B⟩
  · intro O B A U
    refine ⟨phi B U, fun f => altLeft B U f, fun g => altRight B U g, ?_⟩
    intro ψ h
    apply faithR B
    apply cancelL B (U.lunit' (B.id₁ A))
    rw [h, altLeft]
  · intro D
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro A B C E h k v w σ
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [D.hSq_lunit, D.act_comp, (D.H.lunit h).to_inv, (D.H.lunit k).to_inv,
          D.V.vcomp_id_left, D.V.vcomp_id_left, D.act_id]
      · rw [D.hSq_runit, D.act_comp, (D.H.runit h).to_inv, (D.H.runit k).to_inv,
          D.V.vcomp_id_left, D.V.vcomp_id_left, D.act_id]
      · rw [D.vSq_lunit, D.act_comp, (D.V.lunit v).to_inv, (D.V.lunit w).to_inv,
          D.H.vcomp_id_left, D.H.vcomp_id_left, D.act_id]
      · rw [D.vSq_runit, D.act_comp, (D.V.runit v).to_inv, (D.V.runit w).to_inv,
          D.H.vcomp_id_left, D.H.vcomp_id_left, D.act_id]
    · intro A
      rw [D.id_sq_compat]
    · intro A B h
      exact D.act_id _
    · intro A B h k l β α
      unfold embedH
      rw [D.act_comp, D.H.vcomp_id_left, D.V.vcomp_id_left, D.V.vcomp_id_left]
    · intros
      exact D.sq_interchange _ _ _ _
  · exact ⟨Kelly.double, (), (), false, false, by change true ≠ false; decide,
      by change true ≠ false; decide⟩
