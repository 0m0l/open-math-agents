import OMAStatements.S_mo_379277

open OMA.S_mo_379277

namespace OMA.P_mo_379277

universe u v

theorem iso_exact {C : Groupoid.{u}} {X Y : C.Obj}
    (h : Quot.mk (IsoRel C) X = Quot.mk (IsoRel C) Y) : IsoRel C X Y := by
  let s : Setoid C.Obj := ⟨IsoRel C, ⟨fun x => ⟨C.id x⟩,
    fun ⟨f⟩ => ⟨C.inv f⟩, fun ⟨f⟩ ⟨g⟩ => ⟨C.comp f g⟩⟩⟩
  exact @Quotient.exact _ s _ _ h

theorem crit {C : Groupoid.{u}} {D : Groupoid.{v}} (F : GrpoidFunctor C D) :
    IsEquivFunctor F ↔ (Bijective (pi0Map F) ∧
      ∀ X : C.Obj, Bijective (fun (a : C.Hom X X) => F.map a)) := by
  constructor
  · rintro ⟨ff, es⟩
    refine ⟨⟨?_, ?_⟩, fun X => ⟨?_, ?_⟩⟩
    · intro a b
      refine Quot.inductionOn a (fun X => ?_)
      refine Quot.inductionOn b (fun Y h => ?_)
      obtain ⟨g⟩ := iso_exact h
      obtain ⟨f, _, _⟩ := ff X Y g
      exact Quot.sound ⟨f⟩
    · intro b
      refine Quot.inductionOn b (fun Y => ?_)
      obtain ⟨X, hX⟩ := es Y
      exact ⟨Quot.mk _ X, Quot.sound hX⟩
    · intro a b h
      obtain ⟨f, _, hf⟩ := ff X X (F.map b)
      exact (hf a h).trans (hf b rfl).symm
    · intro a
      obtain ⟨f, hf, _⟩ := ff X X a
      exact ⟨f, hf⟩
  · rintro ⟨⟨hi, hs⟩, ha⟩
    constructor
    · intro X Y g
      have hx : pi0Map F (Quot.mk _ X) = pi0Map F (Quot.mk _ Y) := Quot.sound ⟨g⟩
      obtain ⟨p⟩ := iso_exact (hi _ _ hx)
      obtain ⟨a, h⟩ := (ha X).2 (D.comp g (D.inv (F.map p)))
      change F.map a = D.comp g (D.inv (F.map p)) at h
      let f := C.comp a p
      have hf : F.map f = g := by
        dsimp [f]
        rw [F.map_comp, h, D.comp_assoc, D.inv_comp, D.comp_id]
      refine ⟨f, hf, fun f' h' => ?_⟩
      have he : C.comp f' (C.inv p) = C.comp f (C.inv p) :=
        (ha X).1 _ _ (by
          change F.map (C.comp f' (C.inv p)) = F.map (C.comp f (C.inv p))
          rw [F.map_comp, F.map_comp, h', hf])
      have hh := congrArg (fun t => C.comp t p) he
      rwa [C.comp_assoc, C.comp_assoc, C.inv_comp, C.comp_id, C.comp_id] at hh
    · intro Y
      obtain ⟨a, ha⟩ := hs (Quot.mk _ Y)
      revert ha
      refine Quot.inductionOn a (fun X h => ?_)
      exact ⟨X, iso_exact h⟩

theorem ch_ext {G : Grp.{u}} {M : Groupoid.{u}} {f f' : ClassifyingFun G M}
    {a b : ClassifyingHom f f'} (h : a.atObj = b.atObj) : a = b := by
  cases a
  cases b
  cases h
  rfl

theorem hom_ext {G : Grp.{u}} {M : Groupoid.{u}} {P Q : PBun G M}
    {a b : PBunHom P Q} (h : a.map = b.map) : a = b := by
  cases a
  cases b
  cases h
  rfl

theorem iso_ext {G : Grp.{u}} {M : Groupoid.{u}} {P Q : PBun G M}
    {a b : PBunIso P Q} (h : a.toFun.map = b.toFun.map) : a = b := by
  have hi : a.invFun.map = b.invFun.map := by
    funext x q
    calc
      a.invFun.map x q = a.invFun.map x (b.toFun.map x (b.invFun.map x q)) :=
        congrArg (a.invFun.map x) (b.right_inv x q).symm
      _ = b.invFun.map x q := by rw [← h, a.left_inv]
  have h₁ := hom_ext h
  have h₂ := hom_ext hi
  cases a
  cases b
  cases h₁
  cases h₂
  rfl

theorem pull_bij {G : Grp.{u}} {M : Groupoid.{u}} (f f' : ClassifyingFun G M) :
    Bijective (fun a : ClassifyingHom f f' => (pullbackFunctor G M).map a) := by
  constructor
  · intro a b h
    apply ch_ext
    funext x
    have hh := congrArg (fun z : (PBunGrpoid G M).Hom (pullbackPBun f) (pullbackPBun f') =>
      z.down.toFun.map x G.one) h
    change G.mul (a.atObj x) G.one = G.mul (b.atObj x) G.one at hh
    simpa only [G.mul_one] using hh
  · rintro ⟨φ⟩
    have hm (x : M.Obj) (p : G.Carrier) :
        φ.toFun.map x p = G.mul (φ.toFun.map x G.one) p := by
      have h := φ.toFun.equivar x G.one p
      change φ.toFun.map x (G.mul G.one p) = G.mul (φ.toFun.map x G.one) p at h
      simpa only [G.one_mul] using h
    let a : ClassifyingHom f f' :=
      ⟨fun x => φ.toFun.map x G.one, fun {x y} γ => by
        have h := φ.toFun.comm_trans γ G.one
        change φ.toFun.map y (G.mul (f.map γ) G.one) = G.mul (f'.map γ) (φ.toFun.map x G.one) at h
        rw [G.mul_one, hm y] at h
        exact h⟩
    refine ⟨a, ?_⟩
    apply congrArg ULift.up
    apply iso_ext
    funext x p
    exact (hm x p).symm

theorem pull_es {G : Grp.{u}} {M : Groupoid.{u}} (P : PBun G M) :
    ∃ f : ClassifyingFun G M, Nonempty (PBunIso (pullbackPBun f) P) := by
  classical
  let b (x : M.Obj) := Classical.choice (P.fiber x).nonempty
  let c (x : M.Obj) (p : (P.fiber x).Carrier) :=
    Classical.choose ((P.fiber x).free_trans (b x) p)
  have hd (x : M.Obj) (p : (P.fiber x).Carrier) : (P.fiber x).act (b x) (c x p) = p :=
    (Classical.choose_spec ((P.fiber x).free_trans (b x) p)).1
  have hc (x : M.Obj) (p : (P.fiber x).Carrier) (g : G.Carrier)
      (h : (P.fiber x).act (b x) g = p) : c x p = g :=
    ((Classical.choose_spec ((P.fiber x).free_trans (b x) p)).2 g h).symm
  let f : ClassifyingFun G M :=
    { map := fun {_ y} γ => c y (P.trans γ (b _))
      map_id := fun x => by apply hc; rw [P.trans_id, (P.fiber x).act_one]
      map_comp := fun {x y z} γ δ => by
        apply hc
        rw [← (P.fiber z).act_mul, hd, ← P.trans_act, hd, P.trans_comp] }
  refine ⟨f, ⟨{ toFun := ?_, invFun := ?_, left_inv := ?_, right_inv := ?_ }⟩⟩
  · refine ⟨fun x g => (P.fiber x).act (b x) g, ?_, ?_⟩
    · intro x p g
      exact ((P.fiber x).act_mul (b x) p g).symm
    · intro x y γ p
      change G.Carrier at p
      change (P.fiber y).act (b y) (G.mul (c y (P.trans γ (b x))) p) = _
      rw [← (P.fiber y).act_mul, hd, P.trans_act]
  · refine ⟨c, ?_, ?_⟩
    · intro x p g
      change c x ((P.fiber x).act p g) = G.mul (c x p) g
      apply hc
      rw [← (P.fiber x).act_mul, hd]
    · intro x y γ p
      change c y (P.trans γ p) = G.mul (c y (P.trans γ (b x))) (c x p)
      apply hc
      rw [← (P.fiber y).act_mul, hd, ← P.trans_act, hd]
  · intro x g
    exact hc x _ _ rfl
  · exact hd

theorem pull_equiv (G : Grp.{u}) (M : Groupoid.{u}) :
    IsEquivFunctor (pullbackFunctor G M) := by
  constructor
  · intro f f' g
    obtain ⟨a, ha⟩ := (pull_bij f f').2 g
    exact ⟨a, ha, fun a' h' => (pull_bij f f').1 _ _ (h'.trans ha.symm)⟩
  · intro P
    obtain ⟨f, ⟨a⟩⟩ := pull_es P
    exact ⟨f, ⟨ULift.up a⟩⟩

theorem rc (G : Grp.{u}) {a b : G.Carrier} (c : G.Carrier)
    (h : G.mul a c = G.mul b c) : a = b := by
  have hh := congrArg (fun t => G.mul t (G.inv c)) h
  rwa [G.mul_assoc, G.mul_inv_cancel, G.mul_one, G.mul_assoc, G.mul_inv_cancel, G.mul_one] at hh

theorem center_bij {G : Grp.{u}} {M : Groupoid.{u}} (x₀ : M.Obj)
    (conn : ∀ x y : M.Obj, Nonempty (M.Hom x y)) (f : ClassifyingFun G M) :
    Bijective (fun a : ClassifyingHom f f => (⟨a.atObj x₀, fun γ => a.nat γ⟩ : MonodromyCentralizer f x₀)) := by
  classical
  let p (x : M.Obj) := Classical.choice (conn x₀ x)
  constructor
  · intro a b h
    apply ch_ext
    funext x
    apply rc G (f.map (p x))
    rw [a.nat, b.nat]
    exact congrArg (G.mul (f.map (p x))) (congrArg Subtype.val h)
  · intro g
    let t (x : M.Obj) := G.mul (G.mul (f.map (p x)) g.val) (G.inv (f.map (p x)))
    have ht (x : M.Obj) : G.mul (t x) (f.map (p x)) = G.mul (f.map (p x)) g.val := by
      dsimp [t]
      rw [G.mul_assoc, G.inv_mul_cancel, G.mul_one]
    let a : ClassifyingHom f f :=
      ⟨t, fun {x y} γ => by
        let l := M.comp (M.comp (p x) γ) (M.inv (p y))
        have hl : G.mul (f.map γ) (f.map (p x)) = G.mul (f.map (p y)) (f.map l) := by
          rw [← f.map_comp, ← f.map_comp]
          dsimp [l]
          rw [M.comp_assoc, M.inv_comp, M.comp_id]
        apply rc G (f.map (p x))
        calc
          G.mul (G.mul (t y) (f.map γ)) (f.map (p x)) =
              G.mul (t y) (G.mul (f.map (p y)) (f.map l)) := by rw [G.mul_assoc, hl]
          _ = G.mul (G.mul (f.map (p y)) g.val) (f.map l) := by rw [← G.mul_assoc, ht]
          _ = G.mul (G.mul (f.map (p y)) (f.map l)) g.val := by
            rw [G.mul_assoc, g.property l, ← G.mul_assoc]
          _ = G.mul (f.map γ) (G.mul (t x) (f.map (p x))) := by rw [← hl, G.mul_assoc, ht]
          _ = G.mul (G.mul (f.map γ) (t x)) (f.map (p x)) := (G.mul_assoc _ _ _).symm⟩
    refine ⟨a, Subtype.ext ?_⟩
    change t x₀ = g.val
    apply rc G (f.map (p x₀))
    rw [ht, g.property (p x₀)]

theorem center_final {G : Grp.{u}} {M : Groupoid.{u}} (x₀ : M.Obj)
    (conn : ∀ x y : M.Obj, Nonempty (M.Hom x y)) (f : ClassifyingFun G M) :
    ∃ e : (PBunGrpoid G M).Hom (pullbackPBun f) (pullbackPBun f) → MonodromyCentralizer f x₀,
      Bijective e := by
  classical
  let k (b : (PBunGrpoid G M).Hom (pullbackPBun f) (pullbackPBun f)) :=
    Classical.choose ((pull_bij f f).2 b)
  have hk b : (pullbackFunctor G M).map (k b) = b := Classical.choose_spec ((pull_bij f f).2 b)
  let ev (a : ClassifyingHom f f) : MonodromyCentralizer f x₀ := ⟨a.atObj x₀, fun γ => a.nat γ⟩
  refine ⟨fun b => ev (k b), ⟨?_, ?_⟩⟩
  · intro b c h
    have hh := (center_bij x₀ conn f).1 _ _ h
    rw [← hk b, ← hk c]
    exact congrArg (fun z : ClassifyingHom f f => (pullbackFunctor G M).map z) hh
  · intro g
    obtain ⟨a, ha⟩ := (center_bij x₀ conn f).2 g
    refine ⟨(pullbackFunctor G M).map a, ?_⟩
    have he : k ((pullbackFunctor G M).map a) = a := (pull_bij f f).1 _ _ (hk _)
    change ev (k ((pullbackFunctor G M).map a)) = g
    rw [he]
    exact ha

end OMA.P_mo_379277

theorem OMA.solution : type_of% @OMA.S_mo_379277.main := by
  exact ⟨fun _ _ F => OMA.P_mo_379277.crit F,
    OMA.P_mo_379277.pull_equiv, fun _ _ x h f => OMA.P_mo_379277.center_final x h f⟩
