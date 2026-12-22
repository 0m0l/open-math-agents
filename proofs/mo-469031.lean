import OMAStatements.S_mo_469031

namespace OMA.P_mo_469031

open OMA.S_mo_469031

private theorem leftHom_ext {M : Mon} {X Y : LeftAct M} {f g : LeftHom X Y}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr 1; funext x; exact h x

private theorem rightHom_ext {M : Mon} {X Y : RightAct M} {f g : RightHom X Y}
    (h : ∀ y, f.toFun y = g.toFun y) : f = g := by
  cases f; cases g; congr 1; funext y; exact h y

/-! ### Part 1: Contravariant Isbell adjunction -/

private def isbellAdj (M : Mon) (X : LeftAct M) (Y : RightAct M) :
    RightHom Y (isbellO M X) ≃ LeftHom X (isbellSpec M Y) where
  toFun φ :=
    { toFun := fun x =>
        { toFun := fun y => (φ.toFun y).toFun x
          map_act := fun y a => congrArg (fun t => t.toFun x) (φ.map_act y a) }
      map_act := fun a x => rightHom_ext fun y => (φ.toFun y).map_act a x }
  invFun ψ :=
    { toFun := fun y =>
        { toFun := fun x => (ψ.toFun x).toFun y
          map_act := fun a x => congrArg (fun t => t.toFun y) (ψ.map_act a x) }
      map_act := fun y a => leftHom_ext fun x => (ψ.toFun x).map_act y a }
  left_inv _ := rightHom_ext fun _ => leftHom_ext fun _ => rfl
  right_inv _ := leftHom_ext fun _ => rightHom_ext fun _ => rfl

/-! ### Part 2: Idempotent left ideals `M e` are Isbell self-dual -/

private theorem idemLeftAct_selfDual (M : Mon) (e : M.Carrier) (he : M.mul e e = e) :
    IsIsbellSelfDual M (idemLeftAct M e) := by
  let incl : LeftHom (idemLeftAct M e) (leftReg M) :=
    { toFun := fun x => x.1
      map_act := fun _ _ => rfl }
  have hincl_e : (isbellO M (idemLeftAct M e)).act incl e = incl :=
    leftHom_ext fun x => x.2
  refine ⟨{
    toFun := fun Φ => ⟨Φ.toFun incl, by
      have h := Φ.map_act incl e
      rw [hincl_e] at h
      exact h.symm⟩
    map_act := fun a Φ => Subtype.ext rfl
  }, ?_, ?_⟩
  · intro x
    exact Subtype.ext rfl
  · intro Φ
    apply rightHom_ext
    intro f
    have hf : f = (isbellO M (idemLeftAct M e)).act incl (f.toFun ⟨e, he⟩) := by
      apply leftHom_ext
      intro x
      change f.toFun x = M.mul x.1 (f.toFun ⟨e, he⟩)
      have hx : (idemLeftAct M e).act x.1 ⟨e, he⟩ = x := Subtype.ext x.2
      exact (congrArg f.toFun hx.symm).trans (f.map_act x.1 ⟨e, he⟩)
    change f.toFun ⟨Φ.toFun incl, _⟩ = Φ.toFun f
    rw [hf]
    have hmap := Φ.map_act incl (f.toFun ⟨e, he⟩)
    exact hmap.symm

/-! ### Part 3: Group stabilizer obstruction -/

private theorem grp_nontriv_stab_empty (G : Grp) (X : LeftAct G.toMon)
    (hStab : ∃ (x : X.Carrier) (g : G.Carrier), g ≠ G.one ∧ X.act g x = x)
    (f : (isbellO G.toMon X).Carrier) : False := by
  rcases hStab with ⟨x, g, hne, hact⟩
  have h1 : G.mul g (f.toFun x) = f.toFun x :=
    (f.map_act g x).symm.trans (congrArg f.toFun hact)
  have h2 : g = G.one := by
    let y : G.Carrier := f.toFun x
    have h3 : G.mul (G.mul g y) (G.inv y) = G.mul y (G.inv y) :=
      congrArg (fun t => G.mul t (G.inv y)) h1
    rw [G.mul_assoc, G.mul_inv, G.mul_one] at h3
    exact h3
  exact hne h2

/-! ### Part 4: Concrete separation on `z2Grp` (`Unit` vs `Bool`) -/

private theorem z2_separation :
    IsIsbellSelfDual z2Grp.toMon (trivLeftAct z2Grp.toMon Unit) ∧
    ¬ IsIsbellSelfDual z2Grp.toMon (trivLeftAct z2Grp.toMon Bool) := by
  have hUnitEmpty : (isbellO z2Grp.toMon (trivLeftAct z2Grp.toMon Unit)).Carrier → False :=
    grp_nontriv_stab_empty z2Grp (trivLeftAct z2Grp.toMon Unit)
      ⟨(), true, fun h => Bool.noConfusion h, rfl⟩
  have hBoolEmpty : (isbellO z2Grp.toMon (trivLeftAct z2Grp.toMon Bool)).Carrier → False :=
    grp_nontriv_stab_empty z2Grp (trivLeftAct z2Grp.toMon Bool)
      ⟨false, true, fun h => Bool.noConfusion h, rfl⟩
  refine ⟨⟨{ toFun := fun _ => (), map_act := fun _ _ => rfl },
    fun _ => rfl,
    fun Φ => rightHom_ext fun f => False.elim (hUnitEmpty f)⟩, ?_⟩
  rintro ⟨inv, hleft, _⟩
  have heq : (isbellUnit z2Grp.toMon (trivLeftAct z2Grp.toMon Bool)).toFun false =
      (isbellUnit z2Grp.toMon (trivLeftAct z2Grp.toMon Bool)).toFun true :=
    rightHom_ext fun f => False.elim (hBoolEmpty f)
  have hft : false = true := (hleft false).symm.trans ((congrArg inv.toFun heq).trans (hleft true))
  exact Bool.noConfusion hft

end OMA.P_mo_469031

open OMA.S_mo_469031 OMA.P_mo_469031 in
theorem OMA.solution : type_of% @OMA.S_mo_469031.main :=
  ⟨fun M X Y => ⟨isbellAdj M X Y⟩,
   idemLeftAct_selfDual,
   grp_nontriv_stab_empty,
   z2_separation⟩
