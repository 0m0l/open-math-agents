import Mathlib

/-!
Source: https://mathoverflow.net/questions/106436
Credit: @kent234535
-/

namespace OMA.S_mo_106436

universe u

structure CrossedModule where
  F : Type u
  G : Type u
  instF : Group F
  instG : Group G
  d : F →* G
  act : F → G → F
  act_one : ∀ f : F, act f 1 = f
  act_mul : ∀ (f : F) (g₁ g₂ : G), act (act f g₁) g₂ = act f (g₁ * g₂)
  mul_act : ∀ (f₁ f₂ : F) (g : G), act (f₁ * f₂) g = act f₁ g * act f₂ g
  d_act : ∀ (f : F) (g : G), d (act f g) = g⁻¹ * d f * g
  peiffer : ∀ f₁ f₂ : F, act f₁ (d f₂) = f₂⁻¹ * f₁ * f₂

instance instF (M : CrossedModule) : Group M.F := M.instF
instance instG (M : CrossedModule) : Group M.G := M.instG

def actHom (M : CrossedModule) (g : M.G) : M.F →* M.F where
  toFun f := M.act f g
  map_one' := by
    have h : M.act 1 g = M.act 1 g * M.act 1 g := by
      simpa [one_mul] using M.mul_act 1 1 g
    exact mul_left_cancel (a := M.act 1 g) (by simpa using h.symm)
  map_mul' f₁ f₂ := M.mul_act f₁ f₂ g

instance rangeNormal (M : CrossedModule) : M.d.range.Normal where
  conj_mem x hx g := by
    rcases hx with ⟨f, rfl⟩
    refine ⟨M.act f g⁻¹, ?_⟩
    simpa [inv_inv, mul_assoc] using M.d_act f g⁻¹

structure Hom (M₁ M₂ : CrossedModule.{u}) where
  toFunF : M₁.F →* M₂.F
  toFunG : M₁.G →* M₂.G
  comm : ∀ f : M₁.F, toFunG (M₁.d f) = M₂.d (toFunF f)
  equivariant : ∀ (f : M₁.F) (g : M₁.G), toFunF (M₁.act f g) = M₂.act (toFunF f) (toFunG g)

def kerMap {M₁ M₂ : CrossedModule.{u}} (φ : Hom M₁ M₂) : M₁.d.ker →* M₂.d.ker where
  toFun x := ⟨φ.toFunF x.1, by
    change M₂.d (φ.toFunF x.1) = 1
    rw [← φ.comm, x.2, map_one]⟩
  map_one' := by ext; exact map_one φ.toFunF
  map_mul' x y := by ext; exact map_mul φ.toFunF x.1 y.1

def cokerMap {M₁ M₂ : CrossedModule.{u}} (φ : Hom M₁ M₂) :
    (M₁.G ⧸ M₁.d.range) →* (M₂.G ⧸ M₂.d.range) :=
  QuotientGroup.map M₁.d.range M₂.d.range φ.toFunG (by
    rintro _ ⟨f, rfl⟩
    exact ⟨φ.toFunF f, (φ.comm f).symm⟩)

def IsQuasiIso {M₁ M₂ : CrossedModule.{u}} (φ : Hom M₁ M₂) : Prop :=
  Function.Bijective (kerMap φ) ∧ Function.Bijective (cokerMap φ)

def ZF (M : CrossedModule) : Subgroup M.F where
  carrier := { f : M.F | ∀ g : M.G, M.act f g = f }
  one_mem' g := (actHom M g).map_one
  mul_mem' hf₁ hf₂ g := by rw [M.mul_act, hf₁ g, hf₂ g]
  inv_mem' hf g := by
    change actHom M g _⁻¹ = _
    rw [map_inv]
    exact congrArg Inv.inv (hf g)

def ZG (M : CrossedModule) : Subgroup M.G where
  carrier := { g : M.G | (∀ h : M.G, h * g = g * h) ∧ (∀ f : M.F, M.act f g = f) }
  one_mem' := ⟨fun h => by simp, fun f => M.act_one f⟩
  mul_mem' {g₁ g₂} hg₁ hg₂ :=
    ⟨fun h => by
      calc h * (g₁ * g₂) = (h * g₁) * g₂ := (mul_assoc h g₁ g₂).symm
        _ = (g₁ * h) * g₂ := by rw [hg₁.1 h]
        _ = g₁ * (h * g₂) := mul_assoc g₁ h g₂
        _ = g₁ * (g₂ * h) := by rw [hg₂.1 h]
        _ = (g₁ * g₂) * h := (mul_assoc g₁ g₂ h).symm,
     fun f => by rw [← M.act_mul, hg₁.2 f, hg₂.2 f]⟩
  inv_mem' {g} hg :=
    ⟨fun h => by
      have h1 : h * g = g * h := hg.1 h
      calc h * g⁻¹ = g⁻¹ * (g * h) * g⁻¹ := by group
        _ = g⁻¹ * (h * g) * g⁻¹ := by rw [← h1]
        _ = g⁻¹ * h := by group,
     fun f => by
      have hfg : M.act f g = f := hg.2 f
      calc M.act f g⁻¹ = M.act (M.act f g) g⁻¹ := by rw [hfg]
        _ = M.act f (g * g⁻¹) := M.act_mul f g g⁻¹
        _ = M.act f 1 := by simp
        _ = f := M.act_one f⟩

def centerCrossedModule (M : CrossedModule.{u}) : CrossedModule.{u} where
  F := ZF M
  G := ZG M
  instF := inferInstance
  instG := inferInstance
  d :=
    { toFun := fun f => ⟨M.d f.1,
        fun h => by
          have := M.d_act f.1 h
          rw [f.2 h] at this
          calc h * M.d f.1 = h * (h⁻¹ * M.d f.1 * h) := by rw [← this]
            _ = M.d f.1 * h := by group,
        fun f' => by
          have h1 : M.act f.1 (M.d f') = f.1 := f.2 (M.d f')
          rw [M.peiffer] at h1
          have hcomm : f' * f.1 = f.1 * f' := by
            calc f' * f.1 = f' * (f'⁻¹ * f.1 * f') := by rw [h1]
              _ = f.1 * f' := by group
          rw [M.peiffer]
          calc f.1⁻¹ * f' * f.1 = f.1⁻¹ * (f' * f.1) := by group
            _ = f.1⁻¹ * (f.1 * f') := by rw [← hcomm]
            _ = f' := by group⟩
      map_one' := by ext; exact M.d.map_one
      map_mul' x y := by ext; exact M.d.map_mul x.1 y.1 }
  act x _ := x
  act_one _ := rfl
  act_mul _ _ _ := rfl
  mul_act _ _ _ := rfl
  d_act f g := by
    ext
    have hc : g.1⁻¹ * M.d f.1 * g.1 = M.d f.1 := by
      have hg := g.2.1 (M.d f.1)
      calc g.1⁻¹ * M.d f.1 * g.1 = g.1⁻¹ * (M.d f.1 * g.1) := by group
        _ = g.1⁻¹ * (g.1 * M.d f.1) := by rw [← hg]
        _ = M.d f.1 := by group
    exact hc.symm
  peiffer f₁ f₂ := by
    ext
    have h1 : M.act f₂.1 (M.d f₁.1) = f₂.1 := f₂.2 (M.d f₁.1)
    rw [M.peiffer] at h1
    have hcomm : f₁.1 * f₂.1 = f₂.1 * f₁.1 := by
      calc f₁.1 * f₂.1 = f₁.1 * (f₁.1⁻¹ * f₂.1 * f₁.1) := by rw [h1]
        _ = f₂.1 * f₁.1 := by group
    calc f₁.1 = f₂.1⁻¹ * (f₂.1 * f₁.1) := by group
      _ = f₂.1⁻¹ * (f₁.1 * f₂.1) := by rw [← hcomm]
      _ = f₂.1⁻¹ * f₁.1 * f₂.1 := by group

def centerIncl (M : CrossedModule.{u}) : Hom (centerCrossedModule M) M where
  toFunF := (ZF M).subtype
  toFunG := (ZG M).subtype
  comm _ := rfl
  equivariant f g := (f.2 g.1).symm

def IsQuasiAbelian (M : CrossedModule.{u}) : Prop :=
  IsQuasiIso (centerIncl M)

def QuasiIsoRelated (M₁ M₂ : CrossedModule.{u}) : Prop :=
  Relation.EqvGen (fun A B => Nonempty { φ : Hom A B // IsQuasiIso φ }) M₁ M₂

def pi1Act (M : CrossedModule) (q : M.G ⧸ M.d.range) (x : M.d.ker) : M.d.ker :=
  Quotient.liftOn q
    (fun g => ⟨M.act x.1 g, by
      change M.d (M.act x.1 g) = 1
      rw [M.d_act, show M.d x.1 = 1 from x.2]
      group⟩)
    (by
      intro g₁ g₂ hr
      ext
      have hrel : g₁⁻¹ * g₂ ∈ M.d.range := (QuotientGroup.leftRel_apply).mp hr
      rcases hrel with ⟨f, hf⟩
      let y : M.F := M.act x.1 g₁
      have hy_ker : M.d y = 1 := by
        change M.d (M.act x.1 g₁) = 1
        rw [M.d_act, show M.d x.1 = 1 from x.2]
        group
      have hpeif : M.act f (M.d y) = f := by rw [hy_ker, M.act_one]
      rw [M.peiffer] at hpeif
      have hcomm : f * y = y * f := by
        calc f * y = y * (y⁻¹ * f * y) := by group
          _ = y * f := by rw [hpeif]
      have hact_df : M.act y (M.d f) = y := by
        rw [M.peiffer]
        calc f⁻¹ * y * f = f⁻¹ * (y * f) := by group
          _ = f⁻¹ * (f * y) := by rw [← hcomm]
          _ = y := by group
      have hg2 : g₂ = g₁ * M.d f := by
        calc g₂ = g₁ * (g₁⁻¹ * g₂) := by group
          _ = g₁ * M.d f := by rw [hf]
      dsimp only
      rw [hg2, ← M.act_mul]
      exact hact_df.symm)

theorem main : ∀ (M₁ M₂ : CrossedModule.{u}),
    QuasiIsoRelated M₁ M₂ →
    IsQuasiAbelian M₂ →
    (∀ a b : M₁.G ⧸ M₁.d.range, a * b = b * a) ∧
      (∀ (q : M₁.G ⧸ M₁.d.range) (x : M₁.d.ker), pi1Act M₁ q x = x) := by
  sorry

end OMA.S_mo_106436
