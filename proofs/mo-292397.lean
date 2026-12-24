import OMAStatements.S_mo_292397
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_292397

namespace OMA.S_mo_292397.Aux

theorem eq_neg {G : AbGroup} {x y : G.Carrier} (h : G.add x y = G.zero) : y = G.neg x := by
  have e1 : G.add (G.add (G.neg x) x) y = G.add (G.neg x) (G.add x y) := G.add_assoc _ _ _
  rw [h, G.add_comm (G.neg x) x, G.add_neg, G.zero_add, G.add_comm, G.zero_add] at e1
  exact e1

theorem eq_of_sub {G : AbGroup} {a b : G.Carrier} (h : G.add a (G.neg b) = G.zero) : a = b := by
  have e1 : G.add (G.add a (G.neg b)) b = G.add a (G.add (G.neg b) b) := G.add_assoc _ _ _
  rw [h, G.zero_add, G.add_comm (G.neg b) b, G.add_neg, G.add_comm, G.zero_add] at e1
  exact e1.symm

theorem hom_neg {G H : AbGroup} (f : AbHom G H) (a : G.Carrier) :
    f.toFun (G.neg a) = H.neg (f.toFun a) := by
  apply eq_neg
  rw [← f.map_add, G.add_neg, f.map_zero]

theorem hom_sub {G H : AbGroup} (f : AbHom G H) (a b : G.Carrier) :
    f.toFun (G.add a (G.neg b)) = H.add (f.toFun a) (H.neg (f.toFun b)) := by
  rw [f.map_add, hom_neg]

theorem full_of_cof (B : StableHomotopyCat) {X Y Z : B.Obj} {f : B.Hom X Y} {g : B.Hom Y Z}
    (T : B.IsCofiberTriangle f g) : HasFullLES B f g :=
  ⟨fun n => B.exact_at_Y n T, fun n => ⟨B.bdry n T, B.exact_at_Z n T, B.exact_at_X n T⟩,
    B.pi0_epi T⟩

theorem exY (B : StableHomotopyCat) {X Y Q Z : B.Obj} {f : B.Hom X Y} {p : B.Hom Y Q}
    (q : B.Hom Q Z) (T : B.IsCofiberTriangle f p) (n : Nat) (hq : IsAbIso (B.piMap n q)) :
    IsExactAt (B.piMap n f) (B.piMap n (B.comp q p)) := by
  obtain ⟨qi, h1, _⟩ := hq
  constructor
  · intro x
    rw [B.piMap_comp, (B.exact_at_Y n T).1 x, (B.piMap n q).map_zero]
  · intro y hy
    rw [B.piMap_comp] at hy
    apply (B.exact_at_Y n T).2 y
    rw [← h1 ((B.piMap n p).toFun y), hy, qi.map_zero]

theorem exD (B : StableHomotopyCat) {X Y Q Z : B.Obj} {f : B.Hom X Y} {p : B.Hom Y Q}
    (q : B.Hom Q Z) (T : B.IsCofiberTriangle f p) (n : Nat) (hq : IsAbIso (B.piMap (n + 1) q)) :
    ∃ δ : AbHom (B.pi (n + 1) Z) (B.pi n X),
      IsExactAt (B.piMap (n + 1) (B.comp q p)) δ ∧ IsExactAt δ (B.piMap n f) := by
  obtain ⟨qi, h1, h2⟩ := hq
  refine ⟨AbHom.comp (B.bdry n T) qi, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro y
    show (B.bdry n T).toFun (qi.toFun ((B.piMap (n + 1) (B.comp q p)).toFun y)) = _
    rw [B.piMap_comp, h1]
    exact (B.exact_at_Z n T).1 y
  · intro z hz
    obtain ⟨y, hy⟩ := (B.exact_at_Z n T).2 (qi.toFun z) hz
    refine ⟨y, ?_⟩
    rw [B.piMap_comp, hy, h2]
  · intro z
    exact (B.exact_at_X n T).1 (qi.toFun z)
  · intro x hx
    obtain ⟨w, hw⟩ := (B.exact_at_X n T).2 x hx
    refine ⟨(B.piMap (n + 1) q).toFun w, ?_⟩
    show (B.bdry n T).toFun (qi.toFun ((B.piMap (n + 1) q).toFun w)) = x
    rw [h1, hw]

theorem five (B : StableHomotopyCat) {X Y Q Z : B.Obj} {f : B.Hom X Y} {p : B.Hom Y Q}
    (q : B.Hom Q Z) (T : B.IsCofiberTriangle f p)
    (δ : ∀ n : Nat, AbHom (B.pi (n + 1) Z) (B.pi n X))
    (hδ : ∀ n x, (δ n).toFun ((B.piMap (n + 1) q).toFun x) = (B.bdry n T).toFun x)
    (hY : ∀ n, IsExactAt (B.piMap n f) (B.piMap n (B.comp q p)))
    (hZ : ∀ n, IsExactAt (B.piMap (n + 1) (B.comp q p)) (δ n))
    (hX : ∀ n, IsExactAt (δ n) (B.piMap n f))
    (n : Nat) : IsBijectiveAbHom (B.piMap (n + 1) q) := by
  have ker : ∀ w, (B.piMap (n + 1) q).toFun w = (B.pi (n + 1) Z).zero →
      w = (B.pi (n + 1) Q).zero := by
    intro w hw
    have h1 : (B.bdry n T).toFun w = (B.pi n X).zero := by
      rw [← hδ, hw, (δ n).map_zero]
    obtain ⟨y, hy⟩ := (B.exact_at_Z n T).2 w h1
    have h2 : (B.piMap (n + 1) (B.comp q p)).toFun y = (B.pi (n + 1) Z).zero := by
      rw [B.piMap_comp, hy]; exact hw
    obtain ⟨x, hx⟩ := (hY (n + 1)).2 y h2
    rw [← hy, ← hx]
    exact (B.exact_at_Y (n + 1) T).1 x
  constructor
  · intro a b hab
    apply eq_of_sub
    apply ker
    rw [hom_sub, hab, (B.pi (n + 1) Z).add_neg]
  · intro z
    obtain ⟨w, hw⟩ := (B.exact_at_X n T).2 ((δ n).toFun z) ((hX n).1 z)
    let qw := (B.piMap (n + 1) q).toFun w
    have hd : (δ n).toFun ((B.pi (n + 1) Z).add z ((B.pi (n + 1) Z).neg qw)) =
        (B.pi n X).zero := by
      rw [hom_sub, hδ, hw, (B.pi n X).add_neg]
    obtain ⟨y, hy⟩ := (hZ n).2 _ hd
    rw [B.piMap_comp] at hy
    refine ⟨(B.pi (n + 1) Q).add ((B.piMap (n + 1) p).toFun y) w, ?_⟩
    rw [(B.piMap (n + 1) q).map_add, hy, (B.pi (n + 1) Z).add_assoc,
      (B.pi (n + 1) Z).add_comm _ qw, (B.pi (n + 1) Z).add_neg,
      (B.pi (n + 1) Z).add_comm, (B.pi (n + 1) Z).zero_add]

theorem part3 (A : ModelHomotopyCat) (B : StableHomotopyCat) (F : LeftDerivedFunctor A B)
    {X Y Z Q : A.Obj} (f : A.Hom X Y) (g : A.Hom Y Z)
    (p : A.Hom Y Q) (q : A.Hom Q Z) (k : Nat) (hp : A.IsCofiberSeq f p) (hg : A.comp q p = g) :
    ((∀ n, n < k → IsAbIso (B.piMap n (F.map q))) →
      HasTruncatedLES B (F.map f) (F.map g) k) ∧
    ((∀ n, IsAbIso (B.piMap n (F.map q))) →
      HasFullLES B (F.map f) (F.map g)) := by
  subst hg
  rw [F.map_comp]
  have T := F.map_cofiber hp
  refine ⟨fun hq => ⟨fun n hn => exY B _ T n (hq n hn),
    fun n hn => exD B _ T n (hq (n + 1) hn)⟩, fun hq => ⟨fun n => exY B _ T n (hq n),
    fun n => exD B _ T n (hq (n + 1)), ?_⟩⟩
  intro z
  obtain ⟨qi, _, h2⟩ := hq 0
  obtain ⟨y, hy⟩ := B.pi0_epi T (qi.toFun z)
  exact ⟨y, by rw [B.piMap_comp, hy, h2]⟩

theorem loopCof : GradedF2Cofiber mapOmegaToPt mapPtToSusp := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n; rfl
  · intro n hpt; cases hpt
  · intro n hz _
    have hge : n + 1 ≥ 2 := of_decide_eq_true hz
    have hge1 : n ≥ 1 := Nat.le_of_succ_le_succ hge
    exact ⟨decide_eq_true hge1, rfl⟩
  · intro n hx _
    have hge1 : n ≥ 1 := of_decide_eq_true hx
    have hge2 : n + 1 ≥ 2 := Nat.succ_le_succ hge1
    exact ⟨decide_eq_true hge2, rfl⟩
  · intro hz; cases hz

theorem loopComp : UnstableLoopModel.comp mapSuspToS2 mapPtToSusp = mapPtToS2 := rfl

def revS2 : GradedF2Hom s2Obj suspOmegaS2Obj where
  fn n := decide (n = 2)
  valid n hn := by
    have h2 : n = 2 := of_decide_eq_true hn
    subst h2
    exact ⟨rfl, rfl⟩

theorem isoLow (n : Nat) (hn : n < 3) :
    IsAbIso (GradedF2Stable.piMap n (homologyLeftDerived.map mapSuspToS2)) := by
  refine ⟨GradedF2Stable.piMap n revS2, fun x => ?_, fun y => ?_⟩
  · obtain ⟨b, hb⟩ := x
    apply Subtype.ext
    show ((b && decide (n = 2)) && decide (n = 2)) = b
    cases b with
    | false => rfl
    | true =>
      have h : n ≥ 2 := of_decide_eq_true (hb rfl)
      have : n = 2 := by omega
      subst this; rfl
  · obtain ⟨b, hb⟩ := y
    apply Subtype.ext
    show ((b && decide (n = 2)) && decide (n = 2)) = b
    cases b with
    | false => rfl
    | true =>
      have h : n = 2 := of_decide_eq_true (hb rfl)
      subst h; rfl

end OMA.S_mo_292397.Aux

open OMA.S_mo_292397.Aux in
theorem OMA.S_mo_292397.solution_aux : type_of% @OMA.S_mo_292397.main := by
  refine ⟨fun A B F X Y Z f g h => full_of_cof B (F.map_cofiber h),
    fun A B F hst X Y Z f g h => full_of_cof B (F.map_cofiber (hst h)),
    fun A B F X Y Z Q f g p q k hp hg => part3 A B F f g p q k hp hg, ?_, ?_⟩
  · intro A B F X Y Z Q f g p q hp hg δ hδ hY hZ hX
    subst hg
    rw [F.map_comp] at hY hZ
    exact fun n => five B (F.map q) (F.map_cofiber hp) δ hδ hY hZ hX n
  · refine ⟨fun h => h, Or.inr ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩, isoLow,
      (part3 UnstableLoopModel GradedF2Stable homologyLeftDerived mapOmegaToPt mapPtToS2
        mapPtToSusp mapSuspToS2 3 loopCof loopComp).1 isoLow, ?_, ?_⟩
    · rintro ⟨g, h1, _⟩
      have e1 := h1 ⟨true, fun _ => rfl⟩
      have e2 := h1 ⟨false, fun h => Bool.noConfusion h⟩
      have e3 : (GradedF2Stable.piMap 3 (homologyLeftDerived.map mapSuspToS2)).toFun
          ⟨true, fun _ => rfl⟩ =
          (GradedF2Stable.piMap 3 (homologyLeftDerived.map mapSuspToS2)).toFun
          ⟨false, fun h => Bool.noConfusion h⟩ := rfl
      rw [e3, e2] at e1
      exact Bool.noConfusion (congrArg Subtype.val e1)
    · rintro δ ⟨_, h⟩
      obtain ⟨⟨b, hb⟩, hx⟩ := h ⟨true, fun _ => rfl⟩ rfl
      cases b with
      | true => exact Bool.noConfusion (hb rfl)
      | false =>
        have e := δ.map_zero
        have e' : (⟨false, hb⟩ : (GradedF2Stable.pi 3 s2Obj).Carrier) =
            (GradedF2Stable.pi 3 s2Obj).zero := rfl
        rw [e', e] at hx
        exact Bool.noConfusion (congrArg Subtype.val hx)

theorem OMA.solution : type_of% @OMA.S_mo_292397.main := OMA.S_mo_292397.solution_aux
