import OMAStatements.S_mo_514746

/-!
# Proof of mo-514746

We answer MathOverflow 514746 in the affirmative:
for any finite-dimensional simple complex Lie algebra `g`, there exists a finite-dimensional
2-step nilpotent complex Lie algebra `h` such that `g` is isomorphic to a Levi subalgebra
of `LieDerivation ℂ h h`.

- If `g` has Cartan rank `1`, then `g ≃ₗ⁅ℂ⁆ sl₂(ℂ)`, and the 3-dimensional Heisenberg
  Lie algebra `Heis3` has `Der(Heis3) ≃ gl₂(ℂ) ⋉ ℂ²`, whose Levi subalgebra is `sl₂(ℂ)`.
- If `g` has Cartan rank `≥ 2`, we take `h = DoubleLie g := g × g` with Lie bracket
  `⁅(x₁, y₁), (x₂, y₂)⁆ = (0, ⁅x₁, x₂⁆)`.
-/

namespace OMA.P_mo_514746

open LieModule Module

section Common

/-- Any derivation `D : LieDerivation ℂ h h` is determined by its underlying linear map,
so `LieDerivation ℂ h h` is finite-dimensional whenever `h` is. -/
lemma finiteDimensional_lieDerivation (h : Type) [LieRing h] [LieAlgebra ℂ h]
    [FiniteDimensional ℂ h] : FiniteDimensional ℂ (LieDerivation ℂ h h) := by
  let f : LieDerivation ℂ h h →ₗ[ℂ] (h →ₗ[ℂ] h) :=
    { toFun := LieDerivation.toLinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := fun D₁ D₂ hD => by
    ext x; exact LinearMap.congr_fun hD x
  exact FiniteDimensional.of_injective f hf

/-- If `D` is a finite-dimensional Lie algebra over `ℂ` containing a solvable ideal `R` and a
simple Lie subalgebra `L` such that `D = L ⊕ R` as vector spaces, then `R = radical ℂ D`. -/
lemma radical_eq_of_isCompl_simple (D : Type) [LieRing D] [LieAlgebra ℂ D]
    [FiniteDimensional ℂ D] (R : LieIdeal ℂ D) (hR : LieAlgebra.IsSolvable R)
    (L : LieSubalgebra ℂ D) (hL : LieAlgebra.IsSimple ℂ L)
    (hcompl : IsCompl (L : Submodule ℂ D) (R : Submodule ℂ D)) :
    R = LieAlgebra.radical ℂ D := by
  refine le_antisymm ((LieAlgebra.LieIdeal.solvable_iff_le_radical (R := ℂ) (L := D) R).mp hR) ?_
  have hexists : ∀ d : D, ∃ l : L, ∃ r : R, d = (l : D) + (r : D) := fun d => by
    have hd : d ∈ (L : Submodule ℂ D) ⊔ (R : Submodule ℂ D) := by
      rw [hcompl.sup_eq_top]; trivial
    obtain ⟨l, hl, r, hr, rfl⟩ := Submodule.mem_sup.mp hd
    exact ⟨⟨l, hl⟩, ⟨r, hr⟩, rfl⟩
  let p : D → L := fun d => (hexists d).choose
  have hp_spec : ∀ d : D, ∃ r : R, d = (p d : D) + (r : D) := fun d =>
    (hexists d).choose_spec
  have hp_uniq : ∀ (d : D) (l : L) (r : R), d = (l : D) + (r : D) → p d = l := by
    intro d l r hdr
    obtain ⟨r', hr'⟩ := hp_spec d
    have hdiff : ((p d - l : L) : D) = (r - r' : R) := by
      have hsum : (p d : D) + (r' : D) = (l : D) + (r : D) := hr'.symm.trans hdr
      change (p d : D) - (l : D) = (r : D) - (r' : D)
      rw [sub_eq_sub_iff_add_eq_add]
      simpa [add_comm] using hsum
    have hmem : ((p d - l : L) : D) ∈ (L : Submodule ℂ D) ⊓ (R : Submodule ℂ D) :=
      ⟨(p d - l).2, hdiff ▸ (r - r').2⟩
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
    exact sub_eq_zero.mp (Subtype.ext hmem)
  let π : D →ₗ⁅ℂ⁆ L :=
    { toFun := p
      map_add' := fun x y => by
        obtain ⟨rx, hx⟩ := hp_spec x
        obtain ⟨ry, hy⟩ := hp_spec y
        exact hp_uniq (x + y) (p x + p y) (rx + ry) (by
          change x + y = ((p x : D) + (p y : D)) + ((rx : D) + (ry : D))
          conv_lhs => rw [hx, hy]
          abel)
      map_smul' := fun c x => by
        obtain ⟨rx, hx⟩ := hp_spec x
        exact hp_uniq (c • x) (c • p x) (c • rx) (by
          change c • x = c • (p x : D) + c • (rx : D)
          rw [← smul_add, ← hx])
      map_lie' := fun {x y} => by
        obtain ⟨rx, hx⟩ := hp_spec x
        obtain ⟨ry, hy⟩ := hp_spec y
        let rxy : R := ⟨⁅(p x : D), (ry : D)⁆ + ⁅(rx : D), (p y : D)⁆ + ⁅(rx : D), (ry : D)⁆,
          R.add_mem (R.add_mem (R.lie_mem ry.2) (by rw [← lie_skew]; exact R.neg_mem (R.lie_mem rx.2)))
            (R.lie_mem ry.2)⟩
        exact hp_uniq ⁅x, y⁆ ⁅p x, p y⁆ rxy (by
          change ⁅x, y⁆ = (⁅(p x : D), (p y : D)⁆) +
            (⁅(p x : D), (ry : D)⁆ + ⁅(rx : D), (p y : D)⁆ + ⁅(rx : D), (ry : D)⁆)
          conv_lhs => rw [hx, hy]
          simp only [add_lie, lie_add]
          abel) }
  let K := LieAlgebra.radical ℂ D
  have hK_solv : LieAlgebra.IsSolvable (π.comp K.incl).range := inferInstance
  let J : LieIdeal ℂ L :=
    { toSubmodule := (π.comp K.incl).range.toSubmodule
      lie_mem := fun {a b} hb => by
        obtain ⟨x, hx⟩ := hb
        obtain ⟨d, rfl⟩ := show ∃ d : D, π d = a from ⟨(a : D), hp_uniq (a : D) a 0 (by simp)⟩
        refine ⟨⟨⁅d, (x : D)⁆, K.lie_mem x.2⟩, ?_⟩
        change π ⁅d, (x : D)⁆ = ⁅π d, b⁆
        have hx' : π (x : D) = b := hx
        rw [LieHom.map_lie, hx'] }
  have hJ_solv : LieAlgebra.IsSolvable J := hK_solv
  have hJ_bot : J = ⊥ := LieAlgebra.HasTrivialRadical.eq_bot_of_isSolvable J
  intro d hd
  have hmem : π d ∈ J := ⟨⟨d, hd⟩, rfl⟩
  rw [hJ_bot, LieSubmodule.mem_bot] at hmem
  obtain ⟨r, hr⟩ := hp_spec d
  change d = (π d : D) + (r : D) at hr
  rw [hmem, ZeroMemClass.coe_zero, zero_add] at hr
  exact hr ▸ r.2

lemma isSimple_of_lieEquiv {L₁ L₂ : Type} [LieRing L₁] [LieAlgebra ℂ L₁]
    [LieRing L₂] [LieAlgebra ℂ L₂] [LieAlgebra.IsSimple ℂ L₁] (e : L₁ ≃ₗ⁅ℂ⁆ L₂) :
    LieAlgebra.IsSimple ℂ L₂ where
  eq_bot_or_eq_top I := by
    let J : LieIdeal ℂ L₁ := LieIdeal.comap e.toLieHom I
    rcases LieAlgebra.IsSimple.eq_bot_or_eq_top J with hbot | htop
    · left
      rw [eq_bot_iff]
      intro y hy
      obtain ⟨x, rfl⟩ := e.surjective y
      have hx : x ∈ J := hy
      rw [hbot, LieSubmodule.mem_bot] at hx
      subst hx
      simp
    · right
      rw [eq_top_iff]
      intro y _
      obtain ⟨x, rfl⟩ := e.surjective y
      have hx : x ∈ J := by rw [htop]; trivial
      exact hx
  non_abelian := by
    intro hAb
    apply LieAlgebra.IsSimple.non_abelian (R := ℂ) (L := L₁)
    refine ⟨fun x y => e.injective ?_⟩
    rw [LieHom.map_lie, map_zero]
    exact hAb.trivial (e x) (e y)

end Common

section HeisenbergCase

/-- The 3-dimensional complex Heisenberg Lie algebra. -/
structure Heis3 : Type where
  x : ℂ
  y : ℂ
  z : ℂ

private lemma Heis3.ext {a b : Heis3} (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) :
    a = b := by
  cases a; cases b; congr

instance : Zero Heis3 := ⟨⟨0, 0, 0⟩⟩
instance : Add Heis3 := ⟨fun a b => ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩⟩
instance : Neg Heis3 := ⟨fun a => ⟨-a.x, -a.y, -a.z⟩⟩
instance : Sub Heis3 := ⟨fun a b => ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩⟩
instance : SMul ℂ Heis3 := ⟨fun c a => ⟨c * a.x, c * a.y, c * a.z⟩⟩

@[simp] lemma heis3_zero_x : (0 : Heis3).x = 0 := rfl
@[simp] lemma heis3_zero_y : (0 : Heis3).y = 0 := rfl
@[simp] lemma heis3_zero_z : (0 : Heis3).z = 0 := rfl
@[simp] lemma heis3_add_x (a b : Heis3) : (a + b).x = a.x + b.x := rfl
@[simp] lemma heis3_add_y (a b : Heis3) : (a + b).y = a.y + b.y := rfl
@[simp] lemma heis3_add_z (a b : Heis3) : (a + b).z = a.z + b.z := rfl
@[simp] lemma heis3_neg_x (a : Heis3) : (-a).x = -a.x := rfl
@[simp] lemma heis3_neg_y (a : Heis3) : (-a).y = -a.y := rfl
@[simp] lemma heis3_neg_z (a : Heis3) : (-a).z = -a.z := rfl
@[simp] lemma heis3_sub_x (a b : Heis3) : (a - b).x = a.x - b.x := rfl
@[simp] lemma heis3_sub_y (a b : Heis3) : (a - b).y = a.y - b.y := rfl
@[simp] lemma heis3_sub_z (a b : Heis3) : (a - b).z = a.z - b.z := rfl
@[simp] lemma heis3_smul_x (c : ℂ) (a : Heis3) : (c • a).x = c * a.x := rfl
@[simp] lemma heis3_smul_y (c : ℂ) (a : Heis3) : (c • a).y = c * a.y := rfl
@[simp] lemma heis3_smul_z (c : ℂ) (a : Heis3) : (c • a).z = c * a.z := rfl

instance : AddCommGroup Heis3 where
  add_assoc a b c := by apply Heis3.ext <;> simp [add_assoc]
  zero_add a := by apply Heis3.ext <;> simp
  add_zero a := by apply Heis3.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply Heis3.ext <;> simp
  add_comm a b := by apply Heis3.ext <;> simp [add_comm]
  sub_eq_add_neg a b := by apply Heis3.ext <;> simp [sub_eq_add_neg]

instance : Module ℂ Heis3 where
  one_smul a := by apply Heis3.ext <;> simp
  mul_smul c₁ c₂ a := by apply Heis3.ext <;> simp [mul_assoc]
  smul_zero c := by apply Heis3.ext <;> simp
  smul_add c a b := by apply Heis3.ext <;> simp [mul_add]
  add_smul c₁ c₂ a := by apply Heis3.ext <;> simp [add_mul]
  zero_smul a := by apply Heis3.ext <;> simp

private def heis3LinearEquiv : Heis3 ≃ₗ[ℂ] (ℂ × ℂ × ℂ) where
  toFun a := (a.x, a.y, a.z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : FiniteDimensional ℂ Heis3 :=
  FiniteDimensional.of_injective heis3LinearEquiv.toLinearMap heis3LinearEquiv.injective

instance : Bracket Heis3 Heis3 := ⟨fun a b => ⟨0, 0, a.x * b.y - b.x * a.y⟩⟩

@[simp] lemma heis3_lie_x (a b : Heis3) : ⁅a, b⁆.x = 0 := rfl
@[simp] lemma heis3_lie_y (a b : Heis3) : ⁅a, b⁆.y = 0 := rfl
@[simp] lemma heis3_lie_z (a b : Heis3) : ⁅a, b⁆.z = a.x * b.y - b.x * a.y := rfl

instance : LieRing Heis3 where
  add_lie a b c := by apply Heis3.ext <;> (simp; try ring)
  lie_add a b c := by apply Heis3.ext <;> (simp; try ring)
  lie_self a := by apply Heis3.ext <;> simp
  leibniz_lie a b c := by apply Heis3.ext <;> simp

instance : LieAlgebra ℂ Heis3 where
  lie_smul c a b := by apply Heis3.ext <;> (simp; try ring)

lemma heis3_lcs_two : LieModule.lowerCentralSeries ℂ Heis3 Heis3 2 = ⊥ := by
  rw [eq_bot_iff]
  intro w hw
  rw [LieModule.lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
    LieSubmodule.lieIdeal_oper_eq_linear_span'] at hw
  refine Submodule.span_induction (R := ℂ) (M := Heis3) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨a, _, b, hb, rfl⟩
    rw [LieModule.lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hb
    have hb_xy : b.x = 0 ∧ b.y = 0 := by
      refine Submodule.span_induction (R := ℂ) (M := Heis3) ?_ ⟨rfl, rfl⟩ ?_ ?_ hb
      · rintro _ ⟨u, _, v, _, rfl⟩; exact ⟨rfl, rfl⟩
      · intro u v _ _ hu hv; exact ⟨by simp [hu.1, hv.1], by simp [hu.2, hv.2]⟩
      · intro c u _ hu; exact ⟨by simp [hu.1], by simp [hu.2]⟩
    rw [LieSubmodule.mem_bot]
    apply Heis3.ext <;> simp [hb_xy.1, hb_xy.2]
  · exact (⊥ : LieSubmodule ℂ Heis3 Heis3).zero_mem
  · intro u v _ _ hu hv; exact (⊥ : LieSubmodule ℂ Heis3 Heis3).add_mem hu hv
  · intro c u _ hu; exact (⊥ : LieSubmodule ℂ Heis3 Heis3).smul_mem c hu

lemma heis3_lcs_one_ne_bot : LieModule.lowerCentralSeries ℂ Heis3 Heis3 1 ≠ ⊥ := by
  intro hbot
  have hmem : ⁅(⟨1, 0, 0⟩ : Heis3), (⟨0, 1, 0⟩ : Heis3)⁆ ∈
      LieModule.lowerCentralSeries ℂ Heis3 Heis3 1 := by
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  rw [hbot, LieSubmodule.mem_bot] at hmem
  have hval := congrArg Heis3.z hmem
  simp at hval

private def heisDer (a b c d p q : ℂ) : LieDerivation ℂ Heis3 Heis3 where
  toFun v := ⟨a * v.x + b * v.y, c * v.x + d * v.y, p * v.x + q * v.y + (a + d) * v.z⟩
  map_add' u v := by apply Heis3.ext <;> simp <;> ring
  map_smul' k u := by apply Heis3.ext <;> simp <;> ring
  leibniz' u v := by apply Heis3.ext <;> (simp; try ring)

@[simp] lemma heisDer_apply (a b c d p q : ℂ) (v : Heis3) :
    heisDer a b c d p q v = ⟨a * v.x + b * v.y, c * v.x + d * v.y, p * v.x + q * v.y + (a + d) * v.z⟩ :=
  rfl

private def heisE : LieDerivation ℂ Heis3 Heis3 := heisDer 0 1 0 0 0 0
private def heisF : LieDerivation ℂ Heis3 Heis3 := heisDer 0 0 1 0 0 0
private def heisH : LieDerivation ℂ Heis3 Heis3 := heisDer 1 0 0 (-1) 0 0

private lemma heis_sl2 : IsSl2Triple heisH heisE heisF where
  h_ne_zero := by
    intro h0
    have := congrArg (fun D : LieDerivation ℂ Heis3 Heis3 => (D ⟨1, 0, 0⟩).x) h0
    simp [heisH] at this
  lie_e_f := by
    ext v; apply Heis3.ext <;> simp [heisE, heisF, heisH]
  lie_h_e_nsmul := by
    ext v; apply Heis3.ext <;> simp [heisE, heisH, two_nsmul]
  lie_h_f_nsmul := by
    ext v; apply Heis3.ext <;> (simp [heisF, heisH, two_nsmul]; try ring)

private def heisL : LieSubalgebra ℂ (LieDerivation ℂ Heis3 Heis3) where
  carrier := {D | ∃ a b c : ℂ, D = heisDer a b c (-a) 0 0}
  zero_mem' := ⟨0, 0, 0, by ext v; apply Heis3.ext <;> simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, c₁, rfl⟩ ⟨a₂, b₂, c₂, rfl⟩
    refine ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, ?_⟩
    ext v; apply Heis3.ext <;> simp <;> ring
  smul_mem' := by
    rintro k _ ⟨a, b, c, rfl⟩
    refine ⟨k * a, k * b, k * c, ?_⟩
    ext v; apply Heis3.ext <;> simp <;> ring
  lie_mem' := by
    rintro _ _ ⟨a₁, b₁, c₁, rfl⟩ ⟨a₂, b₂, c₂, rfl⟩
    refine ⟨b₁ * c₂ - c₁ * b₂, 2 * (a₁ * b₂ - b₁ * a₂), 2 * (c₁ * a₂ - a₁ * c₂), ?_⟩
    ext v; apply Heis3.ext <;> simp <;> ring

private def heisR : LieIdeal ℂ (LieDerivation ℂ Heis3 Heis3) where
  carrier := {D | ∃ t p q : ℂ, D = heisDer t 0 0 t p q}
  zero_mem' := ⟨0, 0, 0, by ext v; apply Heis3.ext <;> simp⟩
  add_mem' := by
    rintro _ _ ⟨t₁, p₁, q₁, rfl⟩ ⟨t₂, p₂, q₂, rfl⟩
    refine ⟨t₁ + t₂, p₁ + p₂, q₁ + q₂, ?_⟩
    ext v; apply Heis3.ext <;> simp <;> ring
  smul_mem' := by
    rintro k _ ⟨t, p, q, rfl⟩
    refine ⟨k * t, k * p, k * q, ?_⟩
    ext v; apply Heis3.ext <;> simp <;> ring
  lie_mem := by
    rintro D _ ⟨t, p, q, rfl⟩
    have hD_e3 : D ⟨0, 0, 1⟩ = ⟨0, 0, (D ⟨1, 0, 0⟩).x + (D ⟨0, 1, 0⟩).y⟩ := by
      have hbr : (⟨0, 0, 1⟩ : Heis3) = ⁅(⟨1, 0, 0⟩ : Heis3), (⟨0, 1, 0⟩ : Heis3)⁆ := by
        apply Heis3.ext <;> simp
      rw [hbr, D.apply_lie_eq_add]
      apply Heis3.ext <;> (simp; try ring)
    have hD_form : ∀ v : Heis3, D v =
        ⟨(D ⟨1, 0, 0⟩).x * v.x + (D ⟨0, 1, 0⟩).x * v.y,
         (D ⟨1, 0, 0⟩).y * v.x + (D ⟨0, 1, 0⟩).y * v.y,
         (D ⟨1, 0, 0⟩).z * v.x + (D ⟨0, 1, 0⟩).z * v.y + ((D ⟨1, 0, 0⟩).x + (D ⟨0, 1, 0⟩).y) * v.z⟩ := by
      intro v
      have hv : v = v.x • (⟨1, 0, 0⟩ : Heis3) + v.y • (⟨0, 1, 0⟩ : Heis3) + v.z • (⟨0, 0, 1⟩ : Heis3) := by
        apply Heis3.ext <;> simp
      conv_lhs => rw [hv]
      simp only [map_add, map_smul, hD_e3]
      apply Heis3.ext <;> simp <;> ring
    refine ⟨0, p * (D ⟨0, 1, 0⟩).y - q * (D ⟨1, 0, 0⟩).y - t * (D ⟨1, 0, 0⟩).z,
      q * (D ⟨1, 0, 0⟩).x - p * (D ⟨0, 1, 0⟩).x - t * (D ⟨0, 1, 0⟩).z, ?_⟩
    ext v; apply Heis3.ext
    · simp only [LieDerivation.lie_apply, heis3_sub_x, heisDer_apply]
      rw [hD_form v, hD_form _]
      simp [heisDer_apply]; ring
    · simp only [LieDerivation.lie_apply, heis3_sub_y, heisDer_apply]
      rw [hD_form v, hD_form _]
      simp [heisDer_apply]; ring
    · simp only [LieDerivation.lie_apply, heis3_sub_z, heisDer_apply]
      rw [hD_form v, hD_form _]
      simp [heisDer_apply]; ring

private lemma heisR_solvable : LieAlgebra.IsSolvable heisR := by
  rw [LieAlgebra.isSolvable_iff ℂ]
  refine ⟨2, ?_⟩
  rw [eq_bot_iff]
  intro D hD
  rw [LieSubmodule.mem_bot]
  have h1 : ∀ X ∈ LieAlgebra.derivedSeriesOfIdeal ℂ (LieDerivation ℂ Heis3 Heis3) 1 heisR,
      ∃ p q : ℂ, (X : LieDerivation ℂ Heis3 Heis3) = heisDer 0 0 0 0 p q := by
    intro X hX
    rw [LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero,
      ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hX
    refine Submodule.span_induction (R := ℂ) (M := LieDerivation ℂ Heis3 Heis3)
      ?_ ⟨0, 0, by ext v; apply Heis3.ext <;> simp⟩ ?_ ?_ hX
    · rintro _ ⟨A, ⟨t₁, p₁, q₁, rfl⟩, B, ⟨t₂, p₂, q₂, rfl⟩, rfl⟩
      refine ⟨t₁ * p₂ - t₂ * p₁, t₁ * q₂ - t₂ * q₁, ?_⟩
      ext v; apply Heis3.ext <;> simp <;> ring
    · rintro A B _ _ ⟨p₁, q₁, hA⟩ ⟨p₂, q₂, hB⟩
      exact ⟨p₁ + p₂, q₁ + q₂, by rw [hA, hB]; ext v; apply Heis3.ext <;> simp <;> ring⟩
    · rintro c A _ ⟨p₁, q₁, hA⟩
      exact ⟨c * p₁, c * q₁, by rw [hA]; ext v; apply Heis3.ext <;> simp <;> ring⟩
  have hD' : (D : LieDerivation ℂ Heis3 Heis3) ∈
      LieAlgebra.derivedSeriesOfIdeal ℂ (LieDerivation ℂ Heis3 Heis3) 2 heisR := by
    have hcomap : D ∈ (LieAlgebra.derivedSeriesOfIdeal ℂ (LieDerivation ℂ Heis3 Heis3) 2 heisR).comap
        heisR.incl := by
      rwa [← LieIdeal.derivedSeries_eq_derivedSeriesOfIdeal_comap]
    exact hcomap
  rw [LieAlgebra.derivedSeriesOfIdeal_succ, ← LieSubmodule.mem_toSubmodule,
    LieSubmodule.lieIdeal_oper_eq_linear_span'] at hD'
  have h0 : (D : LieDerivation ℂ Heis3 Heis3) = 0 := by
    refine Submodule.span_induction (R := ℂ) (M := LieDerivation ℂ Heis3 Heis3) ?_ rfl ?_ ?_ hD'
    · rintro _ ⟨A, hA, B, hB, rfl⟩
      obtain ⟨p₁, q₁, hA'⟩ := h1 A hA
      obtain ⟨p₂, q₂, hB'⟩ := h1 B hB
      rw [hA', hB']
      ext v; apply Heis3.ext <;> simp <;> ring
    · intro A B _ _ hA hB; simp [hA, hB]
    · intro c A _ hA; simp [hA]
  exact Subtype.ext h0

private lemma heisL_isCompl_heisR :
    IsCompl (heisL : Submodule ℂ (LieDerivation ℂ Heis3 Heis3))
      (heisR : Submodule ℂ (LieDerivation ℂ Heis3 Heis3)) := by
  constructor
  · rw [disjoint_iff, eq_bot_iff]
    intro D ⟨hDL, hDR⟩
    obtain ⟨a, b, c, rfl⟩ := hDL
    obtain ⟨t, p, q, hEq⟩ := hDR
    have hx := congrArg (fun X : LieDerivation ℂ Heis3 Heis3 => (X ⟨1, 0, 0⟩).x) hEq
    have hy := congrArg (fun X : LieDerivation ℂ Heis3 Heis3 => (X ⟨0, 1, 0⟩).y) hEq
    have hb := congrArg (fun X : LieDerivation ℂ Heis3 Heis3 => (X ⟨0, 1, 0⟩).x) hEq
    have hc := congrArg (fun X : LieDerivation ℂ Heis3 Heis3 => (X ⟨1, 0, 0⟩).y) hEq
    simp at hx hy hb hc
    have ha0 : a = 0 := by linear_combination (hx - hy) / 2
    subst ha0
    have ht0 : t = 0 := by simpa using hx.symm
    subst ht0; subst hb; subst hc
    rw [Submodule.mem_bot]
    ext v; apply Heis3.ext <;> simp
  · rw [codisjoint_iff, eq_top_iff]
    intro D _
    have hD_e3 : D ⟨0, 0, 1⟩ = ⟨0, 0, (D ⟨1, 0, 0⟩).x + (D ⟨0, 1, 0⟩).y⟩ := by
      have hbr : (⟨0, 0, 1⟩ : Heis3) = ⁅(⟨1, 0, 0⟩ : Heis3), (⟨0, 1, 0⟩ : Heis3)⁆ := by
        apply Heis3.ext <;> simp
      rw [hbr, D.apply_lie_eq_add]
      apply Heis3.ext <;> (simp; try ring)
    let a := (D ⟨1, 0, 0⟩).x
    let b := (D ⟨0, 1, 0⟩).x
    let c := (D ⟨1, 0, 0⟩).y
    let d := (D ⟨0, 1, 0⟩).y
    let p := (D ⟨1, 0, 0⟩).z
    let q := (D ⟨0, 1, 0⟩).z
    let a' := (a - d) / 2
    let t := (a + d) / 2
    have hD_eq : D = heisDer a' b c (-a') 0 0 + heisDer t 0 0 t p q := by
      ext v; apply Heis3.ext
      · have hv : v = v.x • (⟨1, 0, 0⟩ : Heis3) + v.y • (⟨0, 1, 0⟩ : Heis3) + v.z • (⟨0, 0, 1⟩ : Heis3) := by
          apply Heis3.ext <;> simp
        conv_lhs => rw [hv]
        simp only [map_add, map_smul, hD_e3]
        simp [a, b, c, d, a', t]; ring
      · have hv : v = v.x • (⟨1, 0, 0⟩ : Heis3) + v.y • (⟨0, 1, 0⟩ : Heis3) + v.z • (⟨0, 0, 1⟩ : Heis3) := by
          apply Heis3.ext <;> simp
        conv_lhs => rw [hv]
        simp only [map_add, map_smul, hD_e3]
        simp [a, b, c, d, a', t]; ring
      · have hv : v = v.x • (⟨1, 0, 0⟩ : Heis3) + v.y • (⟨0, 1, 0⟩ : Heis3) + v.z • (⟨0, 0, 1⟩ : Heis3) := by
          apply Heis3.ext <;> simp
        conv_lhs => rw [hv]
        simp only [map_add, map_smul, hD_e3]
        simp [a, b, c, d, p, q, a', t]; ring
    rw [hD_eq]
    exact Submodule.add_mem_sup ⟨a', b, c, rfl⟩ ⟨t, p, q, rfl⟩

private lemma heisL_equiv_of_sl2Triple (g : Type) [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g]
    (h e f : g) (ht : IsSl2Triple h e f) (hspan : Submodule.span ℂ ({h, e, f} : Set g) = ⊤) :
    Nonempty (g ≃ₗ⁅ℂ⁆ heisL) := by
  have hli : LinearIndependent ℂ ![h, e, f] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : ⁅h, ∑ i, c i • ![h, e, f] i⁆ = 0 := by rw [hc, lie_zero]
    have h1 : ⁅h, ∑ i, c i • ![h, e, f] i⁆ = (2 : ℂ) • c 1 • e - (2 : ℂ) • c 2 • f := by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, lie_add, lie_smul, lie_self, smul_zero, zero_add,
        ht.lie_h_e_smul ℂ, ht.lie_lie_smul_f ℂ, smul_neg]
      module
    have h2 : ⁅h, ⁅h, ∑ i, c i • ![h, e, f] i⁆⁆ = (4 : ℂ) • c 1 • e + (4 : ℂ) • c 2 • f := by
      rw [h1, lie_sub, lie_smul, lie_smul, lie_smul, lie_smul, ht.lie_h_e_smul ℂ,
        ht.lie_lie_smul_f ℂ]
      module
    have h10 : (2 : ℂ) • c 1 • e - (2 : ℂ) • c 2 • f = 0 := h1.symm.trans h0
    have h20 : (4 : ℂ) • c 1 • e + (4 : ℂ) • c 2 • f = 0 := by
      rw [← h2, hc, lie_zero, lie_zero]
    have he0 : c 1 • e = 0 := by
      have : (8 : ℂ) • c 1 • e = 0 := by
        calc (8 : ℂ) • c 1 • e = (2 : ℂ) • ((2 : ℂ) • c 1 • e - (2 : ℂ) • c 2 • f) +
            ((4 : ℂ) • c 1 • e + (4 : ℂ) • c 2 • f) := by module
          _ = 0 := by rw [h10, h20, smul_zero, add_zero]
      exact (smul_eq_zero.mp this).resolve_left (by norm_num)
    have hf0 : c 2 • f = 0 := by
      have : (8 : ℂ) • c 2 • f = 0 := by
        calc (8 : ℂ) • c 2 • f = ((4 : ℂ) • c 1 • e + (4 : ℂ) • c 2 • f) -
            (2 : ℂ) • ((2 : ℂ) • c 1 • e - (2 : ℂ) • c 2 • f) := by module
          _ = 0 := by rw [h10, h20, smul_zero, sub_zero]
      exact (smul_eq_zero.mp this).resolve_left (by norm_num)
    have hc1 : c 1 = 0 := (smul_eq_zero.mp he0).resolve_right ht.e_ne_zero
    have hc2 : c 2 = 0 := (smul_eq_zero.mp hf0).resolve_right ht.f_ne_zero
    have hc0 : c 0 = 0 := by
      have hh0 : c 0 • h = 0 := by
        simpa [Fin.sum_univ_three, hc1, hc2] using hc
      exact (smul_eq_zero.mp hh0).resolve_right ht.h_ne_zero
    intro i; fin_cases i <;> assumption
  let B : Basis (Fin 3) ℂ g := Basis.mk hli (by
    have hrange : Set.range ![h, e, f] = {h, e, f} := by
      ext x
      simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      tauto
    rw [hrange, hspan])
  let h' : heisL := ⟨heisH, 1, 0, 0, by ext v; apply Heis3.ext <;> simp [heisH]⟩
  let e' : heisL := ⟨heisE, 0, 1, 0, by ext v; apply Heis3.ext <;> simp [heisE]⟩
  let f' : heisL := ⟨heisF, 0, 0, 1, by ext v; apply Heis3.ext <;> simp [heisF]⟩
  let φ : g →ₗ[ℂ] heisL := B.constr ℂ ![h', e', f']
  have hφ_h : φ h = h' := by
    have : h = B 0 := (Basis.coe_mk hli _ ▸ rfl : B 0 = h).symm
    rw [this, Basis.constr_basis]; rfl
  have hφ_e : φ e = e' := by
    have : e = B 1 := (Basis.coe_mk hli _ ▸ rfl : B 1 = e).symm
    rw [this, Basis.constr_basis]; rfl
  have hφ_f : φ f = f' := by
    have : f = B 2 := (Basis.coe_mk hli _ ▸ rfl : B 2 = f).symm
    rw [this, Basis.constr_basis]; rfl
  have hφ_lie : ∀ x y : g, φ ⁅x, y⁆ = ⁅φ x, φ y⁆ := by
    have hB0 : B 0 = h := Basis.coe_mk hli _ ▸ rfl
    have hB1 : B 1 = e := Basis.coe_mk hli _ ▸ rfl
    have hB2 : B 2 = f := Basis.coe_mk hli _ ▸ rfl
    have hgens : ∀ i j : Fin 3, φ ⁅B i, B j⁆ = ⁅φ (B i), φ (B j)⁆ := by
      intro i j
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
        simp only [hB0, hB1, hB2]
      · simp
      · rw [ht.lie_h_e_smul ℂ, map_smul, hφ_h, hφ_e]
        ext v; apply Heis3.ext <;> (simp [h', e', heisE, heisH]; try ring)
      · rw [ht.lie_lie_smul_f ℂ, map_neg, map_smul, hφ_h, hφ_f]
        ext v; apply Heis3.ext <;> (simp [h', f', heisF, heisH]; try ring)
      · rw [← lie_skew, ht.lie_h_e_smul ℂ, map_neg, map_smul, hφ_h, hφ_e]
        ext v; apply Heis3.ext <;> (simp [h', e', heisE, heisH]; try ring)
      · simp
      · rw [ht.lie_e_f, hφ_h, hφ_e, hφ_f]
        ext v; apply Heis3.ext <;> (simp [h', e', f', heisE, heisF, heisH]; try ring)
      · rw [← lie_skew, ht.lie_lie_smul_f ℂ, neg_neg, map_smul, hφ_h, hφ_f]
        ext v; apply Heis3.ext <;> (simp [h', f', heisF, heisH]; try ring)
      · rw [← lie_skew, ht.lie_e_f, map_neg, hφ_h, hφ_e, hφ_f]
        ext v; apply Heis3.ext <;> (simp [h', e', f', heisE, heisF, heisH]; try ring)
      · simp
    let Lmap : g →ₗ[ℂ] (g →ₗ[ℂ] heisL) :=
      { toFun := fun u => φ.comp (LieModule.toEnd ℂ g g u)
        map_add' := fun u₁ u₂ => by
          apply LinearMap.ext; intro v
          simp only [LinearMap.comp_apply, LinearMap.add_apply, LieModule.toEnd_apply_apply,
            add_lie, map_add]
        map_smul' := fun c u => by
          apply LinearMap.ext; intro v
          simp only [LinearMap.comp_apply, RingHom.id_apply, LinearMap.smul_apply,
            LieModule.toEnd_apply_apply, smul_lie, map_smul] }
    let Rmap : g →ₗ[ℂ] (g →ₗ[ℂ] heisL) :=
      { toFun := fun u => (LieModule.toEnd ℂ heisL heisL (φ u)).comp φ
        map_add' := fun u₁ u₂ => by
          apply LinearMap.ext; intro v
          simp only [LinearMap.comp_apply, LinearMap.add_apply, LieModule.toEnd_apply_apply,
            map_add, add_lie]
        map_smul' := fun c u => by
          apply LinearMap.ext; intro v
          simp only [LinearMap.comp_apply, RingHom.id_apply, LinearMap.smul_apply,
            LieModule.toEnd_apply_apply, map_smul, smul_lie] }
    have hLR : Lmap = Rmap := B.ext fun i => B.ext fun j => hgens i j
    intro x y
    exact LinearMap.congr_fun (LinearMap.congr_fun hLR x) y
  let ψ : g →ₗ⁅ℂ⁆ heisL := { φ with map_lie' := @hφ_lie }
  have hψ_inj : Function.Injective ψ := by
    rw [← LieHom.ker_eq_bot]
    rcases LieAlgebra.IsSimple.eq_bot_or_eq_top ψ.ker with hbot | htop
    · exact hbot
    · exfalso
      have : ψ e = 0 := by rw [← LieHom.mem_ker, htop]; trivial
      change φ e = 0 at this
      rw [hφ_e] at this
      have hcontra := congrArg (fun X : heisL => (X.1 ⟨0, 1, 0⟩).x) this
      simp [e', heisE] at hcontra
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨D, a, b, c, rfl⟩
    refine ⟨a • h + b • e + c • f, ?_⟩
    apply Subtype.ext
    change (φ (a • h + b • e + c • f) : LieDerivation ℂ Heis3 Heis3) = heisDer a b c (-a) 0 0
    simp only [map_add, map_smul, hφ_h, hφ_e, hφ_f]
    ext v; apply Heis3.ext <;> simp [h', e', f', heisH, heisE, heisF] <;> ring
  exact ⟨LieEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩⟩

private lemma exists_unique_scale_of_finrank_eq_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hdim : Module.finrank ℂ V = 1) {v : V} (hv : v ≠ 0) (w : V) : ∃ c : ℂ, c • v = w := by
  let T : ℂ →ₗ[ℂ] V := LinearMap.toSpanSingleton ℂ V v
  have hT_inj : Function.Injective T := by
    intro a b hab
    by_contra hne
    have h0 : (a - b) • v = 0 := by
      change T a = T b at hab
      simp only [T, LinearMap.toSpanSingleton_apply] at hab
      rw [sub_smul, hab, sub_self]
    exact hv ((smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne))
  have hrange : LinearMap.range T = ⊤ := by
    haveI : FiniteDimensional ℂ V := Module.finite_of_finrank_eq_succ hdim
    apply Submodule.eq_top_of_finrank_eq
    rw [T.finrank_range_of_inj hT_inj, Module.finrank_self, hdim]
  have hw : w ∈ LinearMap.range T := by rw [hrange]; trivial
  exact hw

lemma rank_cartan_pos (g : Type) [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [LieAlgebra.IsSimple ℂ g] (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra] :
    0 < Module.finrank ℂ H := by
  by_contra hle
  have h0 : Module.finrank ℂ H = 0 := by omega
  have hbot : (H : Submodule ℂ g) = ⊥ := Submodule.finrank_eq_zero.mp h0
  have htop : (⊤ : Submodule ℂ g) ≤ ⊥ := by
    have hsup : (⊤ : Submodule ℂ g) = ⨆ α : LieModule.Weight ℂ H g,
        (LieModule.genWeightSpace g (α : H → ℂ) : Submodule ℂ g) := by
      rw [← LieSubmodule.iSup_toSubmodule, LieModule.iSup_genWeightSpace_eq_top' ℂ H g,
        LieSubmodule.top_toSubmodule]
    rw [hsup, iSup_le_iff]
    intro α
    have hα0 : (α : H → ℂ) = 0 := by
      ext ⟨x, hx⟩
      have hx0 : x = 0 := by
        rw [← Submodule.mem_bot (R := ℂ), ← hbot]
        exact hx
      subst hx0
      exact map_zero α.toLinear
    change (LieModule.genWeightSpace g (α : H → ℂ) : Submodule ℂ g) ≤ ⊥
    rw [hα0]
    change (LieAlgebra.rootSpace H (0 : H → ℂ) : Submodule ℂ g) ≤ ⊥
    rw [LieAlgebra.rootSpace_zero_eq ℂ g H]
    exact hbot.le
  have hsub : Subsingleton g := (Submodule.subsingleton_iff ℂ).mp (subsingleton_of_bot_eq_top (top_le_iff.mp htop))
  apply LieAlgebra.IsSimple.non_abelian (R := ℂ) (L := g)
  exact ⟨fun x y => Subsingleton.elim _ _⟩

private lemma exists_sl2_triple_of_finrank_cartan_eq_one (g : Type) [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g]
    (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra] (hrank : Module.finrank ℂ H = 1) :
    ∃ h e f : g, IsSl2Triple h e f ∧ Submodule.span ℂ ({h, e, f} : Set g) = ⊤ := by
  have hex_root : ∃ α : LieModule.Weight ℂ H g, α.IsNonZero := by
    by_contra! hall
    have hle : (⊤ : Submodule ℂ g) ≤ (H : Submodule ℂ g) := by
      have hsup : (⊤ : Submodule ℂ g) = ⨆ α : LieModule.Weight ℂ H g,
          (LieModule.genWeightSpace g (α : H → ℂ) : Submodule ℂ g) := by
        rw [← LieSubmodule.iSup_toSubmodule, LieModule.iSup_genWeightSpace_eq_top' ℂ H g,
          LieSubmodule.top_toSubmodule]
      rw [hsup, iSup_le_iff]
      intro α
      have hα0 : (α : H → ℂ) = 0 := by simpa [LieModule.Weight.IsNonZero] using hall α
      change (LieModule.genWeightSpace g (α : H → ℂ) : Submodule ℂ g) ≤ _
      rw [hα0]
      change (LieAlgebra.rootSpace H (0 : H → ℂ) : Submodule ℂ g) ≤ _
      rw [LieAlgebra.rootSpace_zero_eq ℂ g H]
      exact le_rfl
    have hfg1 : Module.finrank ℂ g = 1 := by
      have htopH : (H : Submodule ℂ g) = ⊤ := top_le_iff.mp hle
      have heq_fin : Module.finrank ℂ g = Module.finrank ℂ H := by
        have htop_dim : Module.finrank ℂ (⊤ : Submodule ℂ g) = Module.finrank ℂ H := by
          rw [← htopH]; rfl
        rwa [finrank_top] at htop_dim
      omega
    obtain ⟨e, he0⟩ : ∃ e : g, e ≠ 0 := by
      by_contra! hall0
      apply LieAlgebra.IsSimple.non_abelian (R := ℂ) (L := g)
      exact ⟨fun x y => by rw [hall0 x, zero_lie]⟩
    apply LieAlgebra.IsSimple.non_abelian (R := ℂ) (L := g)
    refine ⟨fun x y => ?_⟩
    obtain ⟨cx, rfl⟩ := exists_unique_scale_of_finrank_eq_one hfg1 he0 x
    obtain ⟨cy, rfl⟩ := exists_unique_scale_of_finrank_eq_one hfg1 he0 y
    simp [lie_smul, smul_lie]
  obtain ⟨α, hα⟩ := hex_root
  obtain ⟨h, e, f, ht, heα, hfα⟩ := LieAlgebra.IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
  refine ⟨h, e, f, ht, ?_⟩
  have hsup_top : (⊤ : Submodule ℂ g) = ⨆ β : LieModule.Weight ℂ H g,
      (LieModule.genWeightSpace g (β : H → ℂ) : Submodule ℂ g) := by
    rw [← LieSubmodule.iSup_toSubmodule, LieModule.iSup_genWeightSpace_eq_top' ℂ H g,
      LieSubmodule.top_toSubmodule]
  rw [eq_top_iff, hsup_top, iSup_le_iff]
  intro β v hv
  by_cases hβ : β.IsNonZero
  · have hdual1 : Module.finrank ℂ (H →ₗ[ℂ] ℂ) = 1 := by
      rw [Subspace.dual_finrank_eq, hrank]
    have hαlin : α.toLinear ≠ 0 := by
      intro h0
      exact hα (by ext x; exact LinearMap.congr_fun h0 x)
    obtain ⟨k, hk⟩ := exists_unique_scale_of_finrank_eq_one hdual1 hαlin β.toLinear
    have hβeq : (β : H → ℂ) = k • (α : H → ℂ) := by
      ext x; exact DFunLike.congr_fun hk.symm x
    rcases LieAlgebra.IsKilling.eq_neg_or_eq_of_eq_smul α β hβ k hβeq with hneg | hpos
    · have hdim_f : Module.finrank ℂ (LieAlgebra.rootSpace H (-α)) = 1 :=
        LieAlgebra.IsKilling.finrank_rootSpace_eq_one (-α) hα.neg
      have hf_ne : (⟨f, hfα⟩ : LieAlgebra.rootSpace H (-α)) ≠ 0 :=
        fun h0 => ht.f_ne_zero (congrArg Subtype.val h0)
      have hv_f : v ∈ LieAlgebra.rootSpace H (-α) := by
        rwa [← LieModule.Weight.coe_neg, ← hneg]
      obtain ⟨c, hc⟩ := exists_unique_scale_of_finrank_eq_one hdim_f hf_ne ⟨v, hv_f⟩
      have hvc : c • f = v := congrArg (fun x : LieAlgebra.rootSpace H (-α) => (x : g)) hc
      rw [← hvc]
      exact Submodule.smul_mem _ c (Submodule.subset_span (by simp))
    · have hdim_e : Module.finrank ℂ (LieAlgebra.rootSpace H α) = 1 :=
        LieAlgebra.IsKilling.finrank_rootSpace_eq_one α hα
      have he_ne : (⟨e, heα⟩ : LieAlgebra.rootSpace H α) ≠ 0 :=
        fun h0 => ht.e_ne_zero (congrArg Subtype.val h0)
      have hv_e : v ∈ LieAlgebra.rootSpace H α := by rwa [← hpos]
      obtain ⟨c, hc⟩ := exists_unique_scale_of_finrank_eq_one hdim_e he_ne ⟨v, hv_e⟩
      have hvc : c • e = v := congrArg Subtype.val hc
      rw [← hvc]
      exact Submodule.smul_mem _ c (Submodule.subset_span (by simp))
  · have hβ0 : (β : H → ℂ) = 0 := not_not.mp hβ
    have hv0 : v ∈ LieAlgebra.rootSpace H (0 : H → ℂ) := by
      change v ∈ LieModule.genWeightSpace g (0 : H → ℂ)
      rw [← hβ0]; exact hv
    rw [← LieSubmodule.mem_toSubmodule, LieAlgebra.rootSpace_zero_eq ℂ g H] at hv0
    have hhH : h ∈ H := by
      rw [ht.h_eq_coroot hα heα hfα]
      exact (LieAlgebra.IsKilling.coroot α).2
    have hh_ne : (⟨h, hhH⟩ : H) ≠ 0 := by
      simpa [Subtype.ext_iff] using ht.h_ne_zero
    obtain ⟨c, hc⟩ := exists_unique_scale_of_finrank_eq_one hrank hh_ne ⟨v, hv0⟩
    have hvc : c • h = v := congrArg Subtype.val hc
    rw [← hvc]
    exact Submodule.smul_mem _ c (Submodule.subset_span (by simp))

lemma solve_rank_one (g : Type) [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [LieAlgebra.IsSimple ℂ g] (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra]
    (hrank : Module.finrank ℂ H = 1) :
    ∃ (h : Type) (_ : LieRing h) (_ : LieAlgebra ℂ h),
      FiniteDimensional ℂ h ∧
      LieModule.lowerCentralSeries ℂ h h 2 = ⊥ ∧
      LieModule.lowerCentralSeries ℂ h h 1 ≠ ⊥ ∧
      ∃ L : LieSubalgebra ℂ (LieDerivation ℂ h h),
        IsCompl (L : Submodule ℂ (LieDerivation ℂ h h))
          (LieAlgebra.radical ℂ (LieDerivation ℂ h h) : Submodule ℂ (LieDerivation ℂ h h)) ∧
        Nonempty (g ≃ₗ⁅ℂ⁆ L) := by
  obtain ⟨h₀, e₀, f₀, ht, hspan⟩ := exists_sl2_triple_of_finrank_cartan_eq_one g H hrank
  obtain ⟨eqv⟩ := heisL_equiv_of_sl2Triple g h₀ e₀ f₀ ht hspan
  have hL_simple : LieAlgebra.IsSimple ℂ heisL := isSimple_of_lieEquiv eqv
  have hfin : FiniteDimensional ℂ (LieDerivation ℂ Heis3 Heis3) := finiteDimensional_lieDerivation Heis3
  haveI := hfin
  have hrad : heisR = LieAlgebra.radical ℂ (LieDerivation ℂ Heis3 Heis3) :=
    radical_eq_of_isCompl_simple (LieDerivation ℂ Heis3 Heis3) heisR heisR_solvable
      heisL hL_simple heisL_isCompl_heisR
  refine ⟨Heis3, inferInstance, inferInstance, inferInstance, heis3_lcs_two, heis3_lcs_one_ne_bot,
    heisL, ?_, ⟨eqv⟩⟩
  rw [← hrad]
  exact heisL_isCompl_heisR

end HeisenbergCase

section RankGeTwoCase

/-- `DoubleLie g` is `g × g` equipped with the 2-step nilpotent bracket
`⁅(x₁, y₁), (x₂, y₂)⁆ = (0, ⁅x₁, x₂⁆)`. -/
structure DoubleLie (g : Type) : Type where
  fst : g
  snd : g

private lemma DoubleLie.ext {g : Type} {a b : DoubleLie g} (hf : a.fst = b.fst)
    (hs : a.snd = b.snd) : a = b := by
  cases a; cases b; congr

instance (g : Type) [Zero g] : Zero (DoubleLie g) := ⟨⟨0, 0⟩⟩
instance (g : Type) [Add g] : Add (DoubleLie g) := ⟨fun a b => ⟨a.fst + b.fst, a.snd + b.snd⟩⟩
instance (g : Type) [Neg g] : Neg (DoubleLie g) := ⟨fun a => ⟨-a.fst, -a.snd⟩⟩
instance (g : Type) [Sub g] : Sub (DoubleLie g) := ⟨fun a b => ⟨a.fst - b.fst, a.snd - b.snd⟩⟩
instance (g : Type) [SMul ℂ g] : SMul ℂ (DoubleLie g) := ⟨fun c a => ⟨c • a.fst, c • a.snd⟩⟩

@[simp] lemma dl_zero_fst {g : Type} [Zero g] : (0 : DoubleLie g).fst = 0 := rfl
@[simp] lemma dl_zero_snd {g : Type} [Zero g] : (0 : DoubleLie g).snd = 0 := rfl
@[simp] lemma dl_add_fst {g : Type} [Add g] (a b : DoubleLie g) : (a + b).fst = a.fst + b.fst := rfl
@[simp] lemma dl_add_snd {g : Type} [Add g] (a b : DoubleLie g) : (a + b).snd = a.snd + b.snd := rfl
@[simp] lemma dl_neg_fst {g : Type} [Neg g] (a : DoubleLie g) : (-a).fst = -a.fst := rfl
@[simp] lemma dl_neg_snd {g : Type} [Neg g] (a : DoubleLie g) : (-a).snd = -a.snd := rfl
@[simp] lemma dl_sub_fst {g : Type} [Sub g] (a b : DoubleLie g) : (a - b).fst = a.fst - b.fst := rfl
@[simp] lemma dl_sub_snd {g : Type} [Sub g] (a b : DoubleLie g) : (a - b).snd = a.snd - b.snd := rfl
@[simp] lemma dl_smul_fst {g : Type} [SMul ℂ g] (c : ℂ) (a : DoubleLie g) : (c • a).fst = c • a.fst := rfl
@[simp] lemma dl_smul_snd {g : Type} [SMul ℂ g] (c : ℂ) (a : DoubleLie g) : (c • a).snd = c • a.snd := rfl

instance (g : Type) [AddCommGroup g] : AddCommGroup (DoubleLie g) where
  add_assoc a b c := by apply DoubleLie.ext <;> simp [add_assoc]
  zero_add a := by apply DoubleLie.ext <;> simp
  add_zero a := by apply DoubleLie.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply DoubleLie.ext <;> simp
  add_comm a b := by apply DoubleLie.ext <;> simp [add_comm]
  sub_eq_add_neg a b := by apply DoubleLie.ext <;> simp [sub_eq_add_neg]

instance (g : Type) [AddCommGroup g] [Module ℂ g] : Module ℂ (DoubleLie g) where
  one_smul a := by apply DoubleLie.ext <;> simp
  mul_smul c₁ c₂ a := by apply DoubleLie.ext <;> simp [mul_smul]
  smul_zero c := by apply DoubleLie.ext <;> simp
  smul_add c a b := by apply DoubleLie.ext <;> simp [smul_add]
  add_smul c₁ c₂ a := by apply DoubleLie.ext <;> simp [add_smul]
  zero_smul a := by apply DoubleLie.ext <;> simp

private def doubleLieEquiv (g : Type) [AddCommGroup g] [Module ℂ g] :
    DoubleLie g ≃ₗ[ℂ] (g × g) where
  toFun a := (a.fst, a.snd)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (g : Type) [AddCommGroup g] [Module ℂ g] [FiniteDimensional ℂ g] :
    FiniteDimensional ℂ (DoubleLie g) :=
  FiniteDimensional.of_injective (doubleLieEquiv g).toLinearMap (doubleLieEquiv g).injective

instance (g : Type) [LieRing g] : Bracket (DoubleLie g) (DoubleLie g) :=
  ⟨fun a b => ⟨0, ⁅a.fst, b.fst⁆⟩⟩

@[simp] lemma dl_lie_fst {g : Type} [LieRing g] (a b : DoubleLie g) : ⁅a, b⁆.fst = 0 := rfl
@[simp] lemma dl_lie_snd {g : Type} [LieRing g] (a b : DoubleLie g) : ⁅a, b⁆.snd = ⁅a.fst, b.fst⁆ := rfl

instance (g : Type) [LieRing g] : LieRing (DoubleLie g) where
  add_lie a b c := by apply DoubleLie.ext <;> simp [add_lie]
  lie_add a b c := by apply DoubleLie.ext <;> simp [lie_add]
  lie_self a := by apply DoubleLie.ext <;> simp
  leibniz_lie a b c := by apply DoubleLie.ext <;> simp

instance (g : Type) [LieRing g] [LieAlgebra ℂ g] : LieAlgebra ℂ (DoubleLie g) where
  lie_smul c a b := by apply DoubleLie.ext <;> simp [lie_smul]

lemma doubleLie_lcs_two (g : Type) [LieRing g] [LieAlgebra ℂ g] :
    LieModule.lowerCentralSeries ℂ (DoubleLie g) (DoubleLie g) 2 = ⊥ := by
  rw [eq_bot_iff]
  intro w hw
  rw [LieModule.lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
    LieSubmodule.lieIdeal_oper_eq_linear_span'] at hw
  refine Submodule.span_induction (R := ℂ) (M := DoubleLie g) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨a, _, b, hb, rfl⟩
    rw [LieModule.lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hb
    have hbfst : b.fst = 0 := by
      refine Submodule.span_induction (R := ℂ) (M := DoubleLie g) ?_ rfl ?_ ?_ hb
      · rintro _ ⟨_, _, _, _, rfl⟩; rfl
      · intro u v _ _ hu hv; simp [hu, hv]
      · intro c u _ hu; simp [hu]
    rw [LieSubmodule.mem_bot]
    apply DoubleLie.ext <;> simp [hbfst]
  · exact (⊥ : LieSubmodule ℂ (DoubleLie g) (DoubleLie g)).zero_mem
  · intro u v _ _ hu hv; exact (⊥ : LieSubmodule ℂ (DoubleLie g) (DoubleLie g)).add_mem hu hv
  · intro c u _ hu; exact (⊥ : LieSubmodule ℂ (DoubleLie g) (DoubleLie g)).smul_mem c hu

lemma doubleLie_lcs_one_ne_bot (g : Type) [LieRing g] [LieAlgebra ℂ g]
    [LieAlgebra.IsSimple ℂ g] :
    LieModule.lowerCentralSeries ℂ (DoubleLie g) (DoubleLie g) 1 ≠ ⊥ := by
  intro hbot
  have hnon : ∃ x y : g, ⁅x, y⁆ ≠ 0 := by
    by_contra! hall
    apply LieAlgebra.IsSimple.non_abelian (R := ℂ) (L := g)
    exact ⟨fun x y => hall x y⟩
  obtain ⟨x, y, hxy⟩ := hnon
  have hmem : ⁅(⟨x, 0⟩ : DoubleLie g), (⟨y, 0⟩ : DoubleLie g)⁆ ∈
      LieModule.lowerCentralSeries ℂ (DoubleLie g) (DoubleLie g) 1 := by
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  rw [hbot, LieSubmodule.mem_bot] at hmem
  exact hxy (congrArg DoubleLie.snd hmem)

lemma derived_one_eq_top_of_isSimple (g : Type) [LieRing g] [LieAlgebra ℂ g]
    [LieAlgebra.IsSimple ℂ g] :
    LieAlgebra.derivedSeriesOfIdeal ℂ g 1 ⊤ = ⊤ := by
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top (LieAlgebra.derivedSeriesOfIdeal ℂ g 1 ⊤) with hb | ht
  · exfalso
    apply LieAlgebra.IsSimple.non_abelian (R := ℂ) (L := g)
    have htop : IsLieAbelian (⊤ : LieIdeal ℂ g) :=
      (LieAlgebra.abelian_iff_derived_one_eq_bot (R := ℂ) (L := g) (I := ⊤)).mpr hb
    exact ⟨fun x y => congrArg Subtype.val (htop.trivial ⟨x, trivial⟩ ⟨y, trivial⟩)⟩
  · exact ht

private def doubleDerL {g : Type} [LieRing g] [LieAlgebra ℂ g] (z : g) :
    LieDerivation ℂ (DoubleLie g) (DoubleLie g) where
  toFun a := ⟨⁅z, a.fst⁆, ⁅z, a.snd⁆⟩
  map_add' u v := by apply DoubleLie.ext <;> simp [lie_add]
  map_smul' c u := by apply DoubleLie.ext <;> simp [lie_smul]
  leibniz' u v := by
    apply DoubleLie.ext
    · change ⁅z, (0 : g)⁆ = 0 - 0; simp [lie_zero]
    · change ⁅z, ⁅u.fst, v.fst⁆⁆ = ⁅u.fst, ⁅z, v.fst⁆⁆ - ⁅v.fst, ⁅z, u.fst⁆⁆
      rw [leibniz_lie z u.fst v.fst, ← lie_skew ⁅z, u.fst⁆ v.fst]
      abel

@[simp] private lemma doubleDerL_apply {g : Type} [LieRing g] [LieAlgebra ℂ g] (z : g)
    (a : DoubleLie g) : doubleDerL z a = ⟨⁅z, a.fst⁆, ⁅z, a.snd⁆⟩ := rfl

private def doubleDerR {g : Type} [LieRing g] [LieAlgebra ℂ g] (c : ℂ) (φ : g →ₗ[ℂ] g) :
    LieDerivation ℂ (DoubleLie g) (DoubleLie g) where
  toFun a := ⟨c • a.fst, φ a.fst + (2 * c) • a.snd⟩
  map_add' u v := by apply DoubleLie.ext <;> simp [smul_add, add_smul]; abel
  map_smul' k u := by apply DoubleLie.ext <;> simp [smul_comm k c, smul_add, smul_comm k (2 * c)]
  leibniz' u v := by
    apply DoubleLie.ext
    · change c • (0 : g) = 0 - 0; simp [smul_zero]
    · change φ 0 + (2 * c) • ⁅u.fst, v.fst⁆ = ⁅u.fst, c • v.fst⁆ - ⁅v.fst, c • u.fst⁆
      rw [map_zero, zero_add, lie_smul, lie_smul, ← lie_skew v.fst u.fst, smul_neg, sub_neg_eq_add,
        two_mul, add_smul]

@[simp] private lemma doubleDerR_apply {g : Type} [LieRing g] [LieAlgebra ℂ g]
    (c : ℂ) (φ : g →ₗ[ℂ] g) (a : DoubleLie g) :
    doubleDerR c φ a = ⟨c • a.fst, φ a.fst + (2 * c) • a.snd⟩ := rfl

private lemma doubleLie_der_snd_fst_eq_zero {g : Type} [LieRing g] [LieAlgebra ℂ g]
    [LieAlgebra.IsSimple ℂ g] (D : LieDerivation ℂ (DoubleLie g) (DoubleLie g)) (y : g) :
    (D ⟨0, y⟩).fst = 0 := by
  have hy : y ∈ LieAlgebra.derivedSeriesOfIdeal ℂ g 1 ⊤ := by
    rw [derived_one_eq_top_of_isSimple g]; trivial
  rw [LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero,
    ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hy
  refine Submodule.span_induction (R := ℂ) (M := g)
    (p := fun m _ => (D ⟨0, m⟩).fst = 0) ?_ (by change (D 0).fst = 0; simp) ?_ ?_ hy
  · rintro _ ⟨u, _, v, _, rfl⟩
    have hbr : (⟨0, ⁅u, v⁆⟩ : DoubleLie g) = ⁅(⟨u, 0⟩ : DoubleLie g), (⟨v, 0⟩ : DoubleLie g)⁆ := by
      apply DoubleLie.ext <;> simp
    rw [hbr, D.apply_lie_eq_add]
    simp
  · intro a b _ _ ha hb
    have hsum : (⟨0, a + b⟩ : DoubleLie g) = ⟨0, a⟩ + ⟨0, b⟩ := by apply DoubleLie.ext <;> simp
    rw [hsum, map_add, dl_add_fst, ha, hb, add_zero]
  · intro c a _ ha
    have hsm : (⟨0, c • a⟩ : DoubleLie g) = c • ⟨0, a⟩ := by apply DoubleLie.ext <;> simp
    rw [hsm, map_smul, dl_smul_fst, ha, smul_zero]

private def doubleL (g : Type) [LieRing g] [LieAlgebra ℂ g] :
    LieSubalgebra ℂ (LieDerivation ℂ (DoubleLie g) (DoubleLie g)) where
  carrier := {D | ∃ z : g, D = doubleDerL z}
  zero_mem' := ⟨0, by ext a; apply DoubleLie.ext <;> simp⟩
  add_mem' := by
    rintro _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩
    refine ⟨z₁ + z₂, ?_⟩
    ext a; apply DoubleLie.ext
    · change ⁅z₁, a.fst⁆ + ⁅z₂, a.fst⁆ = ⁅z₁ + z₂, a.fst⁆; rw [add_lie]
    · change ⁅z₁, a.snd⁆ + ⁅z₂, a.snd⁆ = ⁅z₁ + z₂, a.snd⁆; rw [add_lie]
  smul_mem' := by
    rintro k _ ⟨z, rfl⟩
    refine ⟨k • z, ?_⟩
    ext a; apply DoubleLie.ext <;> simp [smul_lie]
  lie_mem' := by
    rintro _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩
    refine ⟨⁅z₁, z₂⁆, ?_⟩
    ext a; apply DoubleLie.ext
    · change ⁅z₁, ⁅z₂, a.fst⁆⁆ - ⁅z₂, ⁅z₁, a.fst⁆⁆ = ⁅⁅z₁, z₂⁆, a.fst⁆
      rw [leibniz_lie, add_sub_cancel_right]
    · change ⁅z₁, ⁅z₂, a.snd⁆⁆ - ⁅z₂, ⁅z₁, a.snd⁆⁆ = ⁅⁅z₁, z₂⁆, a.snd⁆
      rw [leibniz_lie, add_sub_cancel_right]

private def doubleR (g : Type) [LieRing g] [LieAlgebra ℂ g] [LieAlgebra.IsSimple ℂ g] :
    LieIdeal ℂ (LieDerivation ℂ (DoubleLie g) (DoubleLie g)) where
  carrier := {D | ∃ (c : ℂ) (φ : g →ₗ[ℂ] g), D = doubleDerR c φ}
  zero_mem' := ⟨0, 0, by ext a; apply DoubleLie.ext <;> simp⟩
  add_mem' := by
    rintro _ _ ⟨c₁, φ₁, rfl⟩ ⟨c₂, φ₂, rfl⟩
    refine ⟨c₁ + c₂, φ₁ + φ₂, ?_⟩
    ext a; apply DoubleLie.ext <;> (simp only [LieDerivation.coe_add, Pi.add_apply, doubleDerR_apply,
      dl_add_fst, dl_add_snd, LinearMap.add_apply]; module)
  smul_mem' := by
    rintro k _ ⟨c, φ, rfl⟩
    refine ⟨k * c, k • φ, ?_⟩
    ext a; apply DoubleLie.ext <;> (simp only [LieDerivation.coe_smul, Pi.smul_apply,
      doubleDerR_apply, dl_smul_fst, dl_smul_snd, LinearMap.smul_apply, smul_add]; module)
  lie_mem := by
    rintro D _ ⟨c, φ, rfl⟩
    let ψ : g →ₗ[ℂ] g :=
      { toFun := fun x => (⁅D, doubleDerR c φ⁆ ⟨x, 0⟩).snd
        map_add' := fun x₁ x₂ => by
          have hsum : (⟨x₁ + x₂, 0⟩ : DoubleLie g) = ⟨x₁, 0⟩ + ⟨x₂, 0⟩ := by
            apply DoubleLie.ext <;> simp
          rw [hsum, map_add, dl_add_snd]
        map_smul' := fun k x => by
          have hsm : (⟨k • x, 0⟩ : DoubleLie g) = k • ⟨x, 0⟩ := by
            apply DoubleLie.ext <;> simp
          rw [hsm, map_smul, dl_smul_snd]; rfl }
    refine ⟨0, ψ, ?_⟩
    ext a; apply DoubleLie.ext
    · have ha : a = ⟨a.fst, 0⟩ + ⟨0, a.snd⟩ := by apply DoubleLie.ext <;> simp
      conv_lhs => rw [ha, map_add, dl_add_fst]
      have hf1 : (⁅D, doubleDerR c φ⁆ ⟨a.fst, 0⟩).fst = 0 := by
        change (D (doubleDerR c φ ⟨a.fst, 0⟩)).fst - (doubleDerR c φ (D ⟨a.fst, 0⟩)).fst = 0
        have hdecomp : (⟨c • a.fst, φ a.fst⟩ : DoubleLie g) = c • ⟨a.fst, 0⟩ + ⟨0, φ a.fst⟩ := by
          apply DoubleLie.ext <;> simp
        simp only [doubleDerR_apply, smul_zero, add_zero]
        rw [hdecomp, map_add, map_smul, dl_add_fst, dl_smul_fst, doubleLie_der_snd_fst_eq_zero D]
        simp
      have hf2 : (⁅D, doubleDerR c φ⁆ ⟨0, a.snd⟩).fst = 0 := by
        change (D (doubleDerR c φ ⟨0, a.snd⟩)).fst - (doubleDerR c φ (D ⟨0, a.snd⟩)).fst = 0
        simp only [doubleDerR_apply, smul_zero, map_zero, zero_add]
        have hsm : (⟨0, (2 * c) • a.snd⟩ : DoubleLie g) = (2 * c) • ⟨0, a.snd⟩ := by
          apply DoubleLie.ext <;> simp
        rw [hsm, map_smul, dl_smul_fst, doubleLie_der_snd_fst_eq_zero D, smul_zero]
        simp [doubleLie_der_snd_fst_eq_zero D]
      rw [hf1, hf2, add_zero]; simp
    · have ha : a = ⟨a.fst, 0⟩ + ⟨0, a.snd⟩ := by apply DoubleLie.ext <;> simp
      conv_lhs => rw [ha, map_add, dl_add_snd]
      have hs2 : (⁅D, doubleDerR c φ⁆ ⟨0, a.snd⟩).snd = 0 := by
        change (D (doubleDerR c φ ⟨0, a.snd⟩)).snd - (doubleDerR c φ (D ⟨0, a.snd⟩)).snd = 0
        simp only [doubleDerR_apply, smul_zero, map_zero, zero_add, doubleLie_der_snd_fst_eq_zero D]
        have hsm : (⟨0, (2 * c) • a.snd⟩ : DoubleLie g) = (2 * c) • ⟨0, a.snd⟩ := by
          apply DoubleLie.ext <;> simp
        rw [hsm, map_smul, dl_smul_snd, sub_self]
      rw [hs2, add_zero]
      simp [ψ]

private lemma doubleR_solvable (g : Type) [LieRing g] [LieAlgebra ℂ g] [LieAlgebra.IsSimple ℂ g] :
    LieAlgebra.IsSolvable (doubleR g) := by
  rw [LieAlgebra.isSolvable_iff ℂ]
  refine ⟨2, ?_⟩
  rw [eq_bot_iff]
  intro D hD
  rw [LieSubmodule.mem_bot]
  have h1 : ∀ X ∈ LieAlgebra.derivedSeriesOfIdeal ℂ
      (LieDerivation ℂ (DoubleLie g) (DoubleLie g)) 1 (doubleR g),
      ∃ φ : g →ₗ[ℂ] g, X = doubleDerR 0 φ := by
    intro X hX
    rw [LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero,
      ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hX
    refine Submodule.span_induction (R := ℂ)
      (M := LieDerivation ℂ (DoubleLie g) (DoubleLie g))
      ?_ ⟨0, by ext a; apply DoubleLie.ext <;> simp⟩ ?_ ?_ hX
    · rintro _ ⟨A, ⟨c₁, φ₁, rfl⟩, B, ⟨c₂, φ₂, rfl⟩, rfl⟩
      refine ⟨c₁ • φ₂ - c₂ • φ₁, ?_⟩
      ext a; apply DoubleLie.ext
      · rw [LieDerivation.lie_apply]
        simp only [doubleDerR_apply, dl_sub_fst, smul_zero, zero_add, LinearMap.zero_apply]
        rw [smul_smul, smul_smul, mul_comm c₁ c₂, sub_self, zero_smul]
      · rw [LieDerivation.lie_apply]
        simp only [doubleDerR_apply, dl_sub_snd, map_smul, LinearMap.sub_apply,
          LinearMap.smul_apply, smul_add, smul_zero, zero_add]
        module
    · rintro A B _ _ ⟨φ₁, hA⟩ ⟨φ₂, hB⟩
      exact ⟨φ₁ + φ₂, by rw [hA, hB]; ext a; apply DoubleLie.ext <;> simp⟩
    · rintro k A _ ⟨φ, hA⟩
      exact ⟨k • φ, by rw [hA]; ext a; apply DoubleLie.ext <;> simp [smul_add]⟩
  have hD' : (D : LieDerivation ℂ (DoubleLie g) (DoubleLie g)) ∈
      LieAlgebra.derivedSeriesOfIdeal ℂ (LieDerivation ℂ (DoubleLie g) (DoubleLie g)) 2 (doubleR g) := by
    have hcomap : D ∈ (LieAlgebra.derivedSeriesOfIdeal ℂ
        (LieDerivation ℂ (DoubleLie g) (DoubleLie g)) 2 (doubleR g)).comap (doubleR g).incl := by
      rwa [← LieIdeal.derivedSeries_eq_derivedSeriesOfIdeal_comap]
    exact hcomap
  rw [LieAlgebra.derivedSeriesOfIdeal_succ, ← LieSubmodule.mem_toSubmodule,
    LieSubmodule.lieIdeal_oper_eq_linear_span'] at hD'
  have h0 : (D : LieDerivation ℂ (DoubleLie g) (DoubleLie g)) = 0 := by
    refine Submodule.span_induction (R := ℂ)
      (M := LieDerivation ℂ (DoubleLie g) (DoubleLie g)) ?_ rfl ?_ ?_ hD'
    · rintro _ ⟨A, hA, B, hB, rfl⟩
      obtain ⟨φ₁, hA'⟩ := h1 A hA
      obtain ⟨φ₂, hB'⟩ := h1 B hB
      rw [hA', hB']
      ext a; apply DoubleLie.ext
      · change (doubleDerR 0 φ₁ (doubleDerR 0 φ₂ a)).fst -
          (doubleDerR 0 φ₂ (doubleDerR 0 φ₁ a)).fst = 0
        simp
      · change (doubleDerR 0 φ₁ (doubleDerR 0 φ₂ a)).snd -
          (doubleDerR 0 φ₂ (doubleDerR 0 φ₁ a)).snd = 0
        simp
    · intro A B _ _ hA hB; simp [hA, hB]
    · intro k A _ hA; simp [hA]
  exact Subtype.ext h0

/-- Quasi-derivation pairs `(A, B)` satisfying `B ⁅x, y⁆ = ⁅A x, y⁆ + ⁅x, A y⁆`. -/
private structure QDer (g : Type) [LieRing g] [LieAlgebra ℂ g] : Type where
  A : g →ₗ[ℂ] g
  B : g →ₗ[ℂ] g
  qder' : ∀ x y : g, B ⁅x, y⁆ = ⁅A x, y⁆ + ⁅x, A y⁆

private lemma QDer.ext {g : Type} [LieRing g] [LieAlgebra ℂ g] {P Q : QDer g}
    (hA : P.A = Q.A) (hB : P.B = Q.B) : P = Q := by
  cases P; cases Q; congr

instance (g : Type) [LieRing g] [LieAlgebra ℂ g] : Zero (QDer g) :=
  ⟨⟨0, 0, fun x y => by simp⟩⟩
instance (g : Type) [LieRing g] [LieAlgebra ℂ g] : Add (QDer g) :=
  ⟨fun P Q => ⟨P.A + Q.A, P.B + Q.B, fun x y => by
    simp only [LinearMap.add_apply, P.qder', Q.qder', add_lie, lie_add]; abel⟩⟩
instance (g : Type) [LieRing g] [LieAlgebra ℂ g] : Neg (QDer g) :=
  ⟨fun P => ⟨-P.A, -P.B, fun x y => by
    simp only [LinearMap.neg_apply, P.qder', neg_lie, lie_neg]; abel⟩⟩
instance (g : Type) [LieRing g] [LieAlgebra ℂ g] : Sub (QDer g) :=
  ⟨fun P Q => ⟨P.A - Q.A, P.B - Q.B, fun x y => by
    simp only [LinearMap.sub_apply, P.qder', Q.qder', sub_lie, lie_sub]; abel⟩⟩
instance (g : Type) [LieRing g] [LieAlgebra ℂ g] : SMul ℂ (QDer g) :=
  ⟨fun c P => ⟨c • P.A, c • P.B, fun x y => by
    simp only [LinearMap.smul_apply, P.qder', smul_lie, lie_smul, smul_add]⟩⟩

@[simp] private lemma qder_zero_A {g : Type} [LieRing g] [LieAlgebra ℂ g] : (0 : QDer g).A = 0 := rfl
@[simp] private lemma qder_zero_B {g : Type} [LieRing g] [LieAlgebra ℂ g] : (0 : QDer g).B = 0 := rfl
@[simp] private lemma qder_add_A {g : Type} [LieRing g] [LieAlgebra ℂ g] (P Q : QDer g) :
    (P + Q).A = P.A + Q.A := rfl
@[simp] private lemma qder_add_B {g : Type} [LieRing g] [LieAlgebra ℂ g] (P Q : QDer g) :
    (P + Q).B = P.B + Q.B := rfl
@[simp] private lemma qder_neg_A {g : Type} [LieRing g] [LieAlgebra ℂ g] (P : QDer g) :
    (-P).A = -P.A := rfl
@[simp] private lemma qder_neg_B {g : Type} [LieRing g] [LieAlgebra ℂ g] (P : QDer g) :
    (-P).B = -P.B := rfl
@[simp] private lemma qder_sub_A {g : Type} [LieRing g] [LieAlgebra ℂ g] (P Q : QDer g) :
    (P - Q).A = P.A - Q.A := rfl
@[simp] private lemma qder_sub_B {g : Type} [LieRing g] [LieAlgebra ℂ g] (P Q : QDer g) :
    (P - Q).B = P.B - Q.B := rfl
@[simp] private lemma qder_smul_A {g : Type} [LieRing g] [LieAlgebra ℂ g] (c : ℂ) (P : QDer g) :
    (c • P).A = c • P.A := rfl
@[simp] private lemma qder_smul_B {g : Type} [LieRing g] [LieAlgebra ℂ g] (c : ℂ) (P : QDer g) :
    (c • P).B = c • P.B := rfl

instance (g : Type) [LieRing g] [LieAlgebra ℂ g] : AddCommGroup (QDer g) where
  add_assoc a b c := by apply QDer.ext <;> simp [add_assoc]
  zero_add a := by apply QDer.ext <;> simp
  add_zero a := by apply QDer.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply QDer.ext <;> simp
  add_comm a b := by apply QDer.ext <;> simp [add_comm]
  sub_eq_add_neg a b := by apply QDer.ext <;> simp [sub_eq_add_neg]

instance (g : Type) [LieRing g] [LieAlgebra ℂ g] : Module ℂ (QDer g) where
  one_smul a := by apply QDer.ext <;> simp
  mul_smul c₁ c₂ a := by apply QDer.ext <;> simp [mul_smul]
  smul_zero c := by apply QDer.ext <;> simp
  smul_add c a b := by apply QDer.ext <;> simp [smul_add]
  add_smul c₁ c₂ a := by apply QDer.ext <;> simp [add_smul]
  zero_smul a := by apply QDer.ext <;> simp

instance (g : Type) [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] :
    FiniteDimensional ℂ (QDer g) := by
  let f : QDer g →ₗ[ℂ] (g →ₗ[ℂ] g) × (g →ₗ[ℂ] g) :=
    { toFun := fun Q => (Q.A, Q.B)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := fun P Q h => by
    apply QDer.ext
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  exact FiniteDimensional.of_injective f hf

instance (g : Type) [LieRing g] [LieAlgebra ℂ g] : Bracket g (QDer g) where
  bracket x Q :=
    ⟨⁅x, Q.A⁆, ⁅x, Q.B⁆, fun y z => by
      change ⁅x, Q.B ⁅y, z⁆⁆ - Q.B ⁅x, ⁅y, z⁆⁆ =
        ⁅⁅x, Q.A y⁆ - Q.A ⁅x, y⁆, z⁆ + ⁅y, ⁅x, Q.A z⁆ - Q.A ⁅x, z⁆⁆
      rw [leibniz_lie x y z, map_add, Q.qder' y z, Q.qder' ⁅x, y⁆ z, Q.qder' y ⁅x, z⁆,
        lie_add, leibniz_lie x (Q.A y) z, leibniz_lie x y (Q.A z), sub_lie, lie_sub]
      abel⟩

@[simp] private lemma qder_lie_A {g : Type} [LieRing g] [LieAlgebra ℂ g] (x : g) (Q : QDer g) :
    (⁅x, Q⁆).A = ⁅x, Q.A⁆ := rfl
@[simp] private lemma qder_lie_B {g : Type} [LieRing g] [LieAlgebra ℂ g] (x : g) (Q : QDer g) :
    (⁅x, Q⁆).B = ⁅x, Q.B⁆ := rfl

instance (g : Type) [LieRing g] [LieAlgebra ℂ g] : LieRingModule g (QDer g) where
  add_lie x y Q := by apply QDer.ext <;> simp only [qder_lie_A, qder_lie_B, qder_add_A, qder_add_B, add_lie]
  lie_add x P Q := by apply QDer.ext <;> simp only [qder_lie_A, qder_lie_B, qder_add_A, qder_add_B, lie_add]
  leibniz_lie x y Q := by
    apply QDer.ext
    · exact leibniz_lie x y Q.A
    · exact leibniz_lie x y Q.B

instance (g : Type) [LieRing g] [LieAlgebra ℂ g] : LieModule ℂ g (QDer g) where
  smul_lie c x Q := by apply QDer.ext <;> simp only [qder_lie_A, qder_lie_B, qder_smul_A, qder_smul_B, smul_lie]
  lie_smul c x Q := by apply QDer.ext <;> simp only [qder_lie_A, qder_lie_B, qder_smul_A, qder_smul_B, lie_smul]

private lemma toEnd_linearMap_isSemisimple (g : Type) [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g]
    (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra] (h : H) :
    Module.End.IsSemisimple (LieModule.toEnd ℂ H (g →ₗ[ℂ] g) h) := by
  letI : LieRing (Module.End ℂ g) := LieRing.ofAssociativeRing
  letI : LieAlgebra ℂ (Module.End ℂ g) := LieAlgebra.ofAssociativeAlgebra
  have hss : (LieAlgebra.ad ℂ g (h : g)).IsSemisimple :=
    LieAlgebra.IsKilling.isSemisimple_ad_of_mem_isCartanSubalgebra h.2
  have heq : LieModule.toEnd ℂ H (g →ₗ[ℂ] g) h =
      LieAlgebra.ad ℂ (Module.End ℂ g) (LieAlgebra.ad ℂ g (h : g)) := by
    ext T x
    rfl
  rw [heq]
  exact LieAlgebra.ad_isSemisimple_of_isSemisimple hss

private lemma mem_weightSpace_QDer_of_mem_genWeightSpace (g : Type) [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g]
    (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra]
    {μ : H → ℂ} {Q : QDer g} (hQ : Q ∈ LieModule.genWeightSpace (QDer g) μ) :
    ∀ h : H, ⁅h, Q.A⁆ = μ h • Q.A ∧ ⁅h, Q.B⁆ = μ h • Q.B := by
  intro h
  have hmax : ∃ k : ℕ, ((LieModule.toEnd ℂ H (QDer g) h - μ h • 1) ^ k) Q = 0 :=
    (LieModule.mem_genWeightSpace _ _ _).mp hQ h
  obtain ⟨k, hk⟩ := hmax
  have hpow : ∀ (n : ℕ) (P : QDer g),
      (((LieModule.toEnd ℂ H (QDer g) h - μ h • 1) ^ n) P).A =
        ((LieModule.toEnd ℂ H (g →ₗ[ℂ] g) h - μ h • 1) ^ n) P.A ∧
      (((LieModule.toEnd ℂ H (QDer g) h - μ h • 1) ^ n) P).B =
        ((LieModule.toEnd ℂ H (g →ₗ[ℂ] g) h - μ h • 1) ^ n) P.B := by
    intro n P
    induction n generalizing P with
    | zero => simp
    | succ n ih =>
      have hstepA : ∀ R : QDer g, ((LieModule.toEnd ℂ H (QDer g) h - μ h • 1) R).A =
          (LieModule.toEnd ℂ H (g →ₗ[ℂ] g) h - μ h • 1) R.A := fun _ => rfl
      have hstepB : ∀ R : QDer g, ((LieModule.toEnd ℂ H (QDer g) h - μ h • 1) R).B =
          (LieModule.toEnd ℂ H (g →ₗ[ℂ] g) h - μ h • 1) R.B := fun _ => rfl
      constructor
      · calc (((LieModule.toEnd ℂ H (QDer g) h - μ h • 1) ^ (n + 1)) P).A
            = ((LieModule.toEnd ℂ H (QDer g) h - μ h • 1)
                (((LieModule.toEnd ℂ H (QDer g) h - μ h • 1) ^ n) P)).A := by
                  rw [pow_succ', Module.End.mul_apply]
          _ = (LieModule.toEnd ℂ H (g →ₗ[ℂ] g) h - μ h • 1)
                ((((LieModule.toEnd ℂ H (QDer g) h - μ h • 1) ^ n) P).A) := hstepA _
          _ = ((LieModule.toEnd ℂ H (g →ₗ[ℂ] g) h - μ h • 1) ^ (n + 1)) P.A := by
                rw [(ih P).1, pow_succ', Module.End.mul_apply]
      · calc (((LieModule.toEnd ℂ H (QDer g) h - μ h • 1) ^ (n + 1)) P).B
            = ((LieModule.toEnd ℂ H (QDer g) h - μ h • 1)
                (((LieModule.toEnd ℂ H (QDer g) h - μ h • 1) ^ n) P)).B := by
                  rw [pow_succ', Module.End.mul_apply]
          _ = (LieModule.toEnd ℂ H (g →ₗ[ℂ] g) h - μ h • 1)
                ((((LieModule.toEnd ℂ H (QDer g) h - μ h • 1) ^ n) P).B) := hstepB _
          _ = ((LieModule.toEnd ℂ H (g →ₗ[ℂ] g) h - μ h • 1) ^ (n + 1)) P.B := by
                rw [(ih P).2, pow_succ', Module.End.mul_apply]
  have hkA : ((LieModule.toEnd ℂ H (g →ₗ[ℂ] g) h - μ h • 1) ^ k) Q.A = 0 := by
    rw [← (hpow k Q).1, hk]; rfl
  have hkB : ((LieModule.toEnd ℂ H (g →ₗ[ℂ] g) h - μ h • 1) ^ k) Q.B = 0 := by
    rw [← (hpow k Q).2, hk]; rfl
  have hss := (toEnd_linearMap_isSemisimple g H h).isFinitelySemisimple
  have hA_eig : Q.A ∈ (LieModule.toEnd ℂ H (g →ₗ[ℂ] g) h).eigenspace (μ h) := by
    rw [← hss.maxGenEigenspace_eq_eigenspace (μ h), Module.End.mem_maxGenEigenspace]
    exact ⟨k, hkA⟩
  have hB_eig : Q.B ∈ (LieModule.toEnd ℂ H (g →ₗ[ℂ] g) h).eigenspace (μ h) := by
    rw [← hss.maxGenEigenspace_eq_eigenspace (μ h), Module.End.mem_maxGenEigenspace]
    exact ⟨k, hkB⟩
  rw [Module.End.mem_eigenspace_iff] at hA_eig hB_eig
  exact ⟨hA_eig, hB_eig⟩

private lemma apply_mem_rootSpace_of_weight (g : Type) [LieRing g] [LieAlgebra ℂ g]
    {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra] {μ : H → ℂ} {T : g →ₗ[ℂ] g}
    (hT : ∀ h : H, ⁅h, T⁆ = μ h • T) {α : H → ℂ} {x : g}
    (hx : x ∈ LieAlgebra.rootSpace H α) :
    T x ∈ LieAlgebra.rootSpace H (α + μ) := by
  change T x ∈ LieModule.genWeightSpace g (α + μ)
  rw [LieModule.mem_genWeightSpace]
  intro h
  have hax : x ∈ (LieModule.toEnd ℂ H g h).maxGenEigenspace (α h) := by
    rw [Module.End.mem_maxGenEigenspace]
    exact (LieModule.mem_genWeightSpace _ _ _).mp hx h
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hax
  refine ⟨k, ?_⟩
  have hcomm : ∀ n : ℕ, ∀ y : g,
      ((LieModule.toEnd ℂ H g h - (α h + μ h) • 1) ^ n) (T y) =
        T (((LieModule.toEnd ℂ H g h - α h • 1) ^ n) y) := by
    intro n y
    induction n generalizing y with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ih]
      set z := ((LieModule.toEnd ℂ H g h - α h • 1) ^ n) y
      have hht : ⁅(h : g), T z⁆ - T ⁅(h : g), z⁆ = μ h • T z := by
        simpa [LieHom.lie_apply] using LinearMap.congr_fun (hT h) z
      change ⁅(h : g), T z⁆ - (α h + μ h) • T z = T (⁅(h : g), z⁆ - α h • z)
      rw [map_sub, map_smul, add_smul, ← hht]
      abel
  have _ := hcomm k x
  change ((LieModule.toEnd ℂ H g h - (α h + μ h) • 1) ^ k) (T x) = 0
  rw [hcomm k x, hk, map_zero]

private lemma exists_bracket_ne_zero_of_add_root (g : Type) [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g]
    (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra]
    {α β γ : LieModule.Weight ℂ H g} (hα : α.IsNonZero)
    (hγ_eq : (γ : H → ℂ) = (α : H → ℂ) + (β : H → ℂ)) :
    ∃ x ∈ LieAlgebra.rootSpace H α, ∃ y ∈ LieAlgebra.rootSpace H β, ⁅x, y⁆ ≠ 0 := by
  have hne : LieAlgebra.rootSpace H ((1 : ℤ) • (α : H → ℂ) + (β : H → ℂ)) ≠ ⊥ := by
    rw [one_smul, ← hγ_eq]
    exact γ.genWeightSpace_ne_bot
  have h1le : (1 : ℤ) ≤ LieModule.chainTopCoeff α β :=
    ((LieAlgebra.IsKilling.rootSpace_zsmul_add_ne_bot_iff α β hα 1).mp hne).1
  set N : ℕ := LieModule.chainTopCoeff α β with hN_def
  have hN_pos : 1 ≤ N := by omega
  let k : ℕ := N - 1
  have hk_succ : k + 1 = N := Nat.sub_add_cancel hN_pos
  obtain ⟨x₀, hx₀, x₀_ne0⟩ := (LieModule.chainTop (R := ℂ) (L := H) (M := g) α β).exists_ne_zero
  obtain ⟨h, e, f, isSl2, heα, hfα⟩ :=
    LieAlgebra.IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
  have hcor := isSl2.h_eq_coroot hα heα hfα
  have prim : isSl2.HasPrimitiveVectorWith x₀ (LieAlgebra.IsKilling.chainLength α β : ℂ) := by
    have htop := LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace heα hx₀
    have hcl := LieAlgebra.IsKilling.chainLength_smul α β hx₀
    change _ = ⁅(LieAlgebra.IsKilling.coroot α : g), x₀⁆ at hcl
    rw [← hcor] at hcl
    refine ⟨x₀_ne0, hcl.symm, ?_⟩
    have hbot_top : LieAlgebra.rootSpace H
        ((α : H → ℂ) + (LieModule.chainTop (R := ℂ) (L := H) (M := g) α β : H → ℂ)) = ⊥ := by
      by_contra hne_top
      have hne_z : LieAlgebra.rootSpace H
          (((N : ℤ) + 1) • (α : H → ℂ) + (β : H → ℂ)) ≠ ⊥ := by
        convert hne_top using 2
        ext z
        rw [Pi.add_apply, Pi.add_apply, LieModule.coe_chainTop' α β]
        simp only [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, Int.cast_add, Int.cast_one,
          Int.cast_natCast]
        rw [hN_def]
        ring
      have hle := ((LieAlgebra.IsKilling.rootSpace_zsmul_add_ne_bot_iff α β hα ((N : ℤ) + 1)).mp hne_z).1
      omega
    change ⁅e, x₀⁆ ∈ LieAlgebra.rootSpace H
      ((α : H → ℂ) + (LieModule.chainTop (R := ℂ) (L := H) (M := g) α β : H → ℂ)) at htop
    rw [hbot_top, LieSubmodule.mem_bot] at htop
    exact htop
  let y := ((LieModule.toEnd ℂ g g f) ^ (k + 1)) x₀
  have hpow_mem : ∀ n : ℕ, ((LieModule.toEnd ℂ g g f) ^ n) x₀ ∈
      LieModule.genWeightSpace g (fun z : H => (n : ℂ) * (-α z) +
        (LieModule.chainTop (R := ℂ) (L := H) (M := g) α β) z) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, Module.End.one_apply]
      have hweq : (fun z : H => ((0 : ℕ) : ℂ) * (-α z) +
            (LieModule.chainTop (R := ℂ) (L := H) (M := g) α β) z) =
          (LieModule.chainTop (R := ℂ) (L := H) (M := g) α β : H → ℂ) := by
        ext z; simp
      rw [hweq]
      exact hx₀
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, LieModule.toEnd_apply_apply]
      have hweq : (fun z : H => ((n + 1 : ℕ) : ℂ) * (-α z) +
            (LieModule.chainTop (R := ℂ) (L := H) (M := g) α β) z) =
          ((-α : LieModule.Weight ℂ H g) : H → ℂ) +
            (fun z : H => (n : ℂ) * (-α z) +
              (LieModule.chainTop (R := ℂ) (L := H) (M := g) α β) z) := by
        ext z
        change ((n + 1 : ℕ) : ℂ) * (-α z) + _ = (-α z) + ((n : ℂ) * (-α z) + _)
        push_cast
        ring
      rw [hweq]
      exact LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace hfα ih
  have hy_mem : y ∈ LieAlgebra.rootSpace H β := by
    have hm := hpow_mem (k + 1)
    have hweq : (fun z : H => ((k + 1 : ℕ) : ℂ) * (-α z) +
          (LieModule.chainTop (R := ℂ) (L := H) (M := g) α β) z) = (β : H → ℂ) := by
      ext z
      have hct := congrFun (LieModule.coe_chainTop' α β) z
      rw [hk_succ, hct]
      simp only [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul]
      ring
    rwa [hweq] at hm
  refine ⟨e, heα, y, hy_mem, ?_⟩
  have hlie := prim.lie_e_pow_succ_toEnd_f k
  change ⁅e, y⁆ = (((k : ℂ) + 1) * ((LieAlgebra.IsKilling.chainLength α β : ℂ) - k)) •
    ((LieModule.toEnd ℂ g g f) ^ k) x₀ at hlie
  rw [hlie]
  have hk_le : k ≤ LieAlgebra.IsKilling.chainLength α β :=
    Nat.le_trans (Nat.sub_le N 1) (LieAlgebra.IsKilling.chainTopCoeff_le_chainLength α β)
  have hfk_ne : ((LieModule.toEnd ℂ g g f) ^ k) x₀ ≠ 0 :=
    prim.pow_toEnd_f_ne_zero_of_eq_nat rfl hk_le
  have hk_lt : k < LieAlgebra.IsKilling.chainLength α β := by
    have hle := LieAlgebra.IsKilling.chainTopCoeff_le_chainLength α β
    omega
  have hc1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hc2 : ((LieAlgebra.IsKilling.chainLength α β : ℂ) - k) ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast hk_lt.ne'
  exact smul_ne_zero (mul_ne_zero hc1 hc2) hfk_ne

private lemma root_isNonZero {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [LieAlgebra.IsSimple ℂ g] {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra] (α : H.root) :
    α.1.IsNonZero := by
  intro h0
  apply (LieAlgebra.IsKilling.rootSystem H).ne_zero α
  ext x
  exact congrFun h0 x

private lemma exists_add_root_of_rank_ge_two (g : Type) [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g]
    (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra] (hrank : 2 ≤ Module.finrank ℂ H)
    (α : H.root) :
    ∃ β : H.root, (LieAlgebra.IsKilling.rootSystem H).root α +
        (LieAlgebra.IsKilling.rootSystem H).root β ∈
      Set.range (LieAlgebra.IsKilling.rootSystem H).root := by
  let P := LieAlgebra.IsKilling.rootSystem H
  letI := P.indexNeg
  by_contra! hnone
  have hnone_sub : ∀ β : H.root, P.root α - P.root β ∉ Set.range P.root := by
    intro β hsub
    have := hnone (-β)
    apply this
    convert hsub using 1
    have hneg_r : P.root (-β) = -P.root β := by
      change P.root (P.reflectionPerm β β) = -P.root β
      rw [P.root_reflectionPerm, P.reflection_apply_self]
    rw [hneg_r, sub_eq_add_neg]
  let V₁ : Submodule ℂ (Module.Dual ℂ H) := Submodule.span ℂ {P.root α}
  have hinv : ∀ β : H.root, V₁ ∈ Module.End.invtSubmodule (P.reflection β) := by
    intro β v hv
    rw [Submodule.mem_span_singleton] at hv
    obtain ⟨c, rfl⟩ := hv
    change (P.reflection β) (c • P.root α) ∈ V₁
    rw [map_smul]
    refine Submodule.smul_mem V₁ c ?_
    by_cases h1 : β = α
    · subst h1
      rw [P.reflection_apply_self]
      exact Submodule.neg_mem V₁ (Submodule.subset_span rfl)
    · by_cases h2 : β = -α
      · subst h2
        have hneg_r : P.root (-α) = -P.root α := by
          change P.root (P.reflectionPerm α α) = -P.root α
          rw [P.root_reflectionPerm, P.reflection_apply_self]
        rw [P.reflection_apply, hneg_r]
        exact V₁.sub_mem (Submodule.subset_span rfl)
          (V₁.smul_mem _ (V₁.neg_mem (Submodule.subset_span rfl)))
      · have hp : P.pairing α β = 0 := by
          apply P.pairing_eq_zero_of_add_notMem_of_sub_notMem
          · exact Ne.symm h1
          · intro heq
            apply h2
            have heq' : P.root β = -P.root α := by
              ext x
              have := LinearMap.congr_fun heq x
              simp only [LinearMap.neg_apply] at this ⊢
              linear_combination this
            have hneg_r : P.root (-α) = -P.root α := by
              change P.root (P.reflectionPerm α α) = -P.root α
              rw [P.root_reflectionPerm, P.reflection_apply_self]
            exact P.root.injective (heq'.trans hneg_r.symm)
          · exact hnone β
          · exact hnone_sub β
        rw [P.reflection_apply_root, hp, zero_smul, sub_zero]
        exact Submodule.subset_span rfl
  let q : P.invtRootSubmodule := ⟨V₁, P.mem_invtRootSubmodule_iff.mpr hinv⟩
  have hne_bot : q ≠ ⊥ := by
    intro hb
    rw [RootPairing.invtRootSubmodule.eq_bot_iff q] at hb
    exact hb α (Submodule.subset_span rfl)
  haveI : Nontrivial (Module.Dual ℂ H) :=
    Module.finrank_pos_iff.mp (by rw [Subspace.dual_finrank_eq]; omega)
  have hsimp_ord : IsSimpleOrder P.invtRootSubmodule :=
    (RootPairing.isIrreducible_iff_invtRootSubmodule P).mp inferInstance
  have htop : q = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top q).resolve_left hne_bot
  have hV1_top : V₁ = ⊤ := congrArg Subtype.val htop
  have hdim_le : Module.finrank ℂ (Module.Dual ℂ H) ≤ 1 := by
    rw [← finrank_top ℂ (Module.Dual ℂ H), ← hV1_top]
    exact (finrank_span_le_card ({P.root α} : Set (Module.Dual ℂ H))).trans (by simp)
  rw [Subspace.dual_finrank_eq] at hdim_le
  omega

private lemma exists_support_add_root_of_rank_ge_two (g : Type) [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g]
    (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra] (hrank : 2 ≤ Module.finrank ℂ H)
    (b : (LieAlgebra.IsKilling.rootSystem H).Base)
    {i : H.root} (hi : i ∈ b.support) :
    ∃ j ∈ b.support, j ≠ i ∧
      (LieAlgebra.IsKilling.rootSystem H).root i +
          (LieAlgebra.IsKilling.rootSystem H).root j ∈
        Set.range (LieAlgebra.IsKilling.rootSystem H).root := by
  let P := LieAlgebra.IsKilling.rootSystem H
  by_contra! hnone
  have hp_zero : ∀ j ∈ b.support, j ≠ i → P.pairing i j = 0 := by
    intro j hj hji
    apply P.pairing_eq_zero_of_add_notMem_of_sub_notMem hji.symm
    · exact b.root_ne_neg_of_ne hi hj hji.symm
    · exact hnone j hj hji
    · exact b.sub_notMem_range_root hi hj
  let V₁ : Submodule ℂ (Module.Dual ℂ H) := Submodule.span ℂ {P.root i}
  let S : Submodule ℂ (Module.Dual ℂ H) :=
    Submodule.span ℂ (P.root '' {j : H.root | j ∈ b.support ∧ j ≠ i})
  have hS_ker : S ≤ LinearMap.ker (P.coroot' i) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, ⟨hj, hji⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, P.root_coroot'_eq_pairing, P.pairing_eq_zero_iff']
    exact hp_zero j hj hji
  have hsplit : ∀ k : H.root, P.root k ∈ V₁ ∨ P.root k ∈ S := by
    intro k
    refine b.induction_reflect k (p := fun k : H.root => P.root k ∈ V₁ ∨ P.root k ∈ S) ?_ ?_ ?_
    · intro r hr
      change P.root (P.reflectionPerm r r) ∈ V₁ ∨ P.root (P.reflectionPerm r r) ∈ S
      rw [P.root_reflectionPerm, P.reflection_apply_self]
      rcases hr with hr | hr
      · left; exact V₁.neg_mem hr
      · right; exact S.neg_mem hr
    · intro r hr
      by_cases hri : r = i
      · subst hri; left; exact Submodule.subset_span rfl
      · right; exact Submodule.subset_span ⟨r, ⟨hr, hri⟩, rfl⟩
    · intro r j hr hj
      rw [P.root_reflectionPerm]
      rcases hr with hr | hr
      · left
        obtain ⟨c, hcr⟩ := Submodule.mem_span_singleton.mp hr
        rw [← hcr, map_smul]
        refine Submodule.smul_mem V₁ c ?_
        by_cases hji : j = i
        · subst hji; rw [P.reflection_apply_self]; exact V₁.neg_mem (Submodule.subset_span rfl)
        · rw [P.reflection_apply_root, hp_zero j hj hji, zero_smul, sub_zero]
          exact Submodule.subset_span rfl
      · right
        by_cases hji : j = i
        · subst hji
          have hker := hS_ker hr
          rw [LinearMap.mem_ker] at hker
          rw [P.reflection_apply, hker, zero_smul, sub_zero]
          exact hr
        · rw [P.reflection_apply]
          exact S.sub_mem hr (S.smul_mem _ (Submodule.subset_span ⟨j, ⟨hj, hji⟩, rfl⟩))
  have hinv : ∀ k : H.root, V₁ ∈ Module.End.invtSubmodule (P.reflection k) := by
    intro k v hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    change (P.reflection k) (c • P.root i) ∈ V₁
    rw [map_smul]
    refine Submodule.smul_mem V₁ c ?_
    rcases hsplit k with hk | hk
    · rw [P.reflection_apply]
      exact V₁.sub_mem (Submodule.subset_span rfl) (V₁.smul_mem _ hk)
    · have hki : P.pairing k i = 0 := by
        rw [← P.root_coroot'_eq_pairing]
        exact LinearMap.mem_ker.mp (hS_ker hk)
      have hik : P.pairing i k = 0 := P.pairing_eq_zero_iff'.mp hki
      rw [P.reflection_apply_root, hik, zero_smul, sub_zero]
      exact Submodule.subset_span rfl
  let q : P.invtRootSubmodule := ⟨V₁, P.mem_invtRootSubmodule_iff.mpr hinv⟩
  have hne_bot : q ≠ ⊥ := by
    intro hb
    rw [RootPairing.invtRootSubmodule.eq_bot_iff q] at hb
    exact hb i (Submodule.subset_span rfl)
  haveI : Nontrivial (Module.Dual ℂ H) :=
    Module.finrank_pos_iff.mp (by rw [Subspace.dual_finrank_eq]; omega)
  have hsimp_ord : IsSimpleOrder P.invtRootSubmodule :=
    (RootPairing.isIrreducible_iff_invtRootSubmodule P).mp inferInstance
  have htop : q = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top q).resolve_left hne_bot
  have hV1_top : V₁ = ⊤ := congrArg Subtype.val htop
  have hdim_le : Module.finrank ℂ (Module.Dual ℂ H) ≤ 1 := by
    rw [← finrank_top ℂ (Module.Dual ℂ H), ← hV1_top]
    exact (finrank_span_le_card ({P.root i} : Set (Module.Dual ℂ H))).trans (by simp)
  rw [Subspace.dual_finrank_eq] at hdim_le
  omega

private lemma linear_pair_eq_zero_of_not_prop {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (f g : V →ₗ[ℂ] ℂ) (hf : f ≠ 0)
    (hnp : ∀ c : ℂ, g ≠ c • f) {x y : W} (hxy : ∀ v : V, f v • x = g v • y) :
    x = 0 ∧ y = 0 := by
  have hx0 : x = 0 := by
    by_contra hx
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, f v₀ ≠ 0 := by
      by_contra! hall
      apply hf; ext v; exact hall v
    let v₁ := (f v₀)⁻¹ • v₀
    have hv1 : f v₁ = 1 := by simp [v₁, map_smul, inv_mul_cancel₀ hv₀]
    have hx_eq : x = g v₁ • y := by simpa [hv1] using hxy v₁
    have hy0 : y ≠ 0 := by
      intro hy
      rw [hy, smul_zero] at hx_eq
      exact hx hx_eq
    apply hnp (g v₁)
    ext v
    have heq := hxy v
    rw [hx_eq, smul_smul] at heq
    have hsc := smul_left_injective ℂ hy0 heq
    simpa [mul_comm] using hsc.symm
  refine ⟨hx0, ?_⟩
  by_contra hy
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, g v₀ ≠ 0 := by
    by_contra! hall
    apply hnp 0; ext v; simp [hall v]
  have heq := hxy v₀
  rw [hx0, smul_zero] at heq
  exact hv₀ ((smul_eq_zero.mp heq.symm).resolve_right hy)

private lemma ad_eq_smul_id_imp_zero {g : Type} [LieRing g] [LieAlgebra ℂ g]
    [LieAlgebra.IsSimple ℂ g] {z : g} {c : ℂ}
    (h : ∀ x : g, ⁅z, x⁆ = c • x) : z = 0 ∧ c = 0 := by
  have hcz : c • z = 0 := by simpa [lie_self] using (h z).symm
  have hne : ∃ u : g, u ≠ 0 := by
    by_contra! hall
    apply LieAlgebra.IsSimple.non_abelian (R := ℂ) (L := g)
    exact ⟨fun x y => by rw [hall x, zero_lie]⟩
  rcases smul_eq_zero.mp hcz with rfl | rfl
  · refine ⟨?_, rfl⟩
    by_contra hz0
    let Z : LieIdeal ℂ g :=
      { carrier := {x | ∀ y : g, ⁅x, y⁆ = 0}
        zero_mem' := fun y => zero_lie y
        add_mem' := fun hx₁ hx₂ y => by rw [add_lie, hx₁ y, hx₂ y, add_zero]
        smul_mem' := fun k x hx y => by rw [smul_lie, hx y, smul_zero]
        lie_mem := fun {a x} hx y => by
          have hleib := leibniz_lie a x y
          rw [hx y, hx ⁅a, y⁆, lie_zero, add_zero] at hleib
          exact hleib.symm }
    have hzZ : z ∈ Z := fun x => by simpa using h x
    rcases LieAlgebra.IsSimple.eq_bot_or_eq_top Z with hbot | htop
    · exact hz0 (by rwa [hbot, LieSubmodule.mem_bot] at hzZ)
    · apply LieAlgebra.IsSimple.non_abelian (R := ℂ) (L := g)
      refine ⟨fun x y => ?_⟩
      have hxZ : x ∈ Z := by rw [htop]; trivial
      exact hxZ y
  · obtain ⟨u, hu⟩ := hne
    have hcu : c • u = 0 := by simpa using (h u).symm
    exact ⟨rfl, (smul_eq_zero.mp hcu).resolve_right hu⟩

private lemma qder_zero_weight (g : Type) [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g]
    (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra] (hrank : 2 ≤ Module.finrank ℂ H)
    (Q : QDer g) (hQ : ∀ h : H, ⁅h, Q.A⁆ = 0 ∧ ⁅h, Q.B⁆ = 0) :
    ∃ (z : g) (c : ℂ), z ∈ H ∧
      (∀ x : g, Q.A x = ⁅z, x⁆ + c • x) ∧
      (∀ x : g, Q.B x = ⁅z, x⁆ + (2 * c) • x) := by
  let P := LieAlgebra.IsKilling.rootSystem H
  letI := P.indexNeg
  have hA_root : ∀ α : H.root, ∃ a : ℂ, ∀ v ∈ LieAlgebra.rootSpace H α.1, Q.A v = a • v := by
    intro α
    have hα : α.1.IsNonZero := root_isNonZero α
    obtain ⟨e, he, he0⟩ := α.1.exists_ne_zero
    have hAe : Q.A e ∈ LieAlgebra.rootSpace H α.1 := by
      have hm := apply_mem_rootSpace_of_weight g (μ := 0) (fun h => by rw [(hQ h).1, Pi.zero_apply, zero_smul]) he
      simpa using hm
    have hdim := LieAlgebra.IsKilling.finrank_rootSpace_eq_one α.1 hα
    have he_ne : (⟨e, he⟩ : LieAlgebra.rootSpace H α.1) ≠ 0 :=
      fun h0 => he0 (congrArg Subtype.val h0)
    obtain ⟨a, ha⟩ := exists_unique_scale_of_finrank_eq_one hdim he_ne ⟨Q.A e, hAe⟩
    refine ⟨a, fun v hv => ?_⟩
    obtain ⟨t, ht⟩ := exists_unique_scale_of_finrank_eq_one hdim he_ne ⟨v, hv⟩
    have htv : t • e = v := congrArg (fun x : LieAlgebra.rootSpace H α.1 => (x : g)) ht
    have hae : a • e = Q.A e := congrArg (fun x : LieAlgebra.rootSpace H α.1 => (x : g)) ha
    rw [← htv, map_smul, ← hae, smul_comm]
  have hB_root : ∀ α : H.root, ∃ b : ℂ, ∀ v ∈ LieAlgebra.rootSpace H α.1, Q.B v = b • v := by
    intro α
    have hα : α.1.IsNonZero := root_isNonZero α
    obtain ⟨e, he, he0⟩ := α.1.exists_ne_zero
    have hBe : Q.B e ∈ LieAlgebra.rootSpace H α.1 := by
      have hm := apply_mem_rootSpace_of_weight g (μ := 0) (fun h => by rw [(hQ h).2, Pi.zero_apply, zero_smul]) he
      simpa using hm
    have hdim := LieAlgebra.IsKilling.finrank_rootSpace_eq_one α.1 hα
    have he_ne : (⟨e, he⟩ : LieAlgebra.rootSpace H α.1) ≠ 0 :=
      fun h0 => he0 (congrArg Subtype.val h0)
    obtain ⟨b, hb⟩ := exists_unique_scale_of_finrank_eq_one hdim he_ne ⟨Q.B e, hBe⟩
    refine ⟨b, fun v hv => ?_⟩
    obtain ⟨t, ht⟩ := exists_unique_scale_of_finrank_eq_one hdim he_ne ⟨v, hv⟩
    have htv : t • e = v := congrArg (fun x : LieAlgebra.rootSpace H α.1 => (x : g)) ht
    have hbe : b • e = Q.B e := congrArg (fun x : LieAlgebra.rootSpace H α.1 => (x : g)) hb
    rw [← htv, map_smul, ← hbe, smul_comm]
  choose a_fn ha_fn using hA_root
  choose b_fn hb_fn using hB_root
  have hAH : ∀ h : H, Q.A (h : g) ∈ H := by
    intro h
    have hh0 : (h : g) ∈ LieAlgebra.rootSpace H (0 : H → ℂ) := by
      rw [← LieSubmodule.mem_toSubmodule, LieAlgebra.rootSpace_zero_eq ℂ g H]
      exact h.2
    have hAh := apply_mem_rootSpace_of_weight g (μ := 0) (fun k => by rw [(hQ k).1, Pi.zero_apply, zero_smul]) hh0
    rw [add_zero, ← LieSubmodule.mem_toSubmodule, LieAlgebra.rootSpace_zero_eq ℂ g H] at hAh
    exact hAh
  let TH : H →ₗ[ℂ] H :=
    { toFun := fun h => ⟨Q.A h, hAH h⟩
      map_add' := fun h₁ h₂ => by ext; simp
      map_smul' := fun k h => by ext; simp }
  let c_fn : H.root → ℂ := fun α => b_fn α - a_fn α
  have hTH_eig : ∀ α : H.root, TH.dualMap α.1.toLinear = c_fn α • α.1.toLinear := by
    intro α
    ext h
    simp only [LinearMap.dualMap_apply, LinearMap.smul_apply, smul_eq_mul,
      LieModule.Weight.toLinear_apply]
    obtain ⟨e, he, he0⟩ := α.1.exists_ne_zero
    have hq := Q.qder' (h : g) e
    have h1 : Q.B ⁅(h : g), e⁆ = (α.1 h * b_fn α) • e := by
      change Q.B ⁅h, e⁆ = (α.1 h * b_fn α) • e
      rw [LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace he h, map_smul, hb_fn α e he, smul_smul, mul_comm]
    have h2 : ⁅Q.A (h : g), e⁆ = α.1 (TH h) • e :=
      LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace he (TH h)
    have h3 : ⁅(h : g), Q.A e⁆ = (α.1 h * a_fn α) • e := by
      rw [ha_fn α e he, lie_smul]
      change a_fn α • ⁅h, e⁆ = (α.1 h * a_fn α) • e
      rw [LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace he h, smul_smul, mul_comm]
    rw [h1, h2, h3, ← add_smul] at hq
    have hsc := smul_left_injective ℂ he0 hq
    change α.1 (TH h) = (b_fn α - a_fn α) * α.1 h
    linear_combination -hsc
  have hneg_root : ∀ α : H.root, P.root (-α) = -P.root α := by
    intro α
    change P.root (P.reflectionPerm α α) = -P.root α
    rw [P.root_reflectionPerm, P.reflection_apply_self]
  have hadd_eq : ∀ α β γ : H.root, P.root γ = P.root α + P.root β → c_fn α = c_fn γ ∧ c_fn β = c_fn γ := by
    intro α β γ hsum
    have hne_neg : α ≠ -β := by
      intro heq
      have h0 : P.root γ = 0 := by rw [hsum, heq, hneg_root]; abel
      exact P.ne_zero γ h0
    have hne_pos : α ≠ β := by
      intro heq
      have h2 : P.root γ = 2 • P.root α := by rw [hsum, heq, two_nsmul]
      have hα_nz : α.1.IsNonZero := root_isNonZero α
      have hbot := LieAlgebra.IsKilling.rootSpace_two_smul α.1 hα_nz
      have heq' : (2 • (α.1 : H → ℂ)) = (γ.1 : H → ℂ) := by
        ext x
        have hx := LinearMap.congr_fun h2.symm x
        change 2 • α.1 x = γ.1 x
        exact hx
      rw [heq'] at hbot
      exact absurd hbot γ.1.genWeightSpace_ne_bot
    have hli : LinearIndependent ℂ ![P.root α, P.root β] := by
      rw [LinearIndependent.pair_iff' (P.ne_zero α)]
      intro u hu
      have heq : (β.1 : H → ℂ) = u • (α.1 : H → ℂ) := by
        ext x; exact LinearMap.congr_fun hu.symm x
      rcases LieAlgebra.IsKilling.eq_neg_or_eq_of_eq_smul α.1 β.1 (root_isNonZero β) u heq with hneg | hpos
      · apply hne_neg
        apply P.root.injective
        rw [hneg_root]
        ext x
        have hx := DFunLike.congr_fun hneg x
        change α.1 x = -β.1 x
        change β.1 x = -α.1 x at hx
        linear_combination hx
      · apply hne_pos
        apply P.root.injective
        ext x; exact DFunLike.congr_fun hpos.symm x
    have h1 : TH.dualMap (P.root γ) = c_fn γ • P.root γ := hTH_eig γ
    have h2 : TH.dualMap (P.root γ) = c_fn α • P.root α + c_fn β • P.root β := by
      change TH.dualMap (P.root γ) = c_fn α • α.1.toLinear + c_fn β • β.1.toLinear
      rw [hsum, map_add]
      congr 1 <;> exact hTH_eig _
    have hcomb : (c_fn γ - c_fn α) • P.root α + (c_fn γ - c_fn β) • P.root β = 0 := by
      have hsub_smul (x y : H.root) (v : Module.Dual ℂ H) :
          (c_fn x - c_fn y) • v = c_fn x • v - c_fn y • v := sub_smul (c_fn x) (c_fn y) v
      rw [hsub_smul γ α, hsub_smul γ β, sub_add_sub_comm, ← smul_add, ← hsum, ← h1, h2, sub_self]
    rw [Fintype.linearIndependent_iff] at hli
    have hzero := hli ![c_fn γ - c_fn α, c_fn γ - c_fn β] (by
      simpa [Fin.sum_univ_two] using hcomb)
    exact ⟨(sub_eq_zero.mp (hzero 0)).symm, (sub_eq_zero.mp (hzero 1)).symm⟩
  have hc_neg : ∀ α : H.root, c_fn (-α) = c_fn α := by
    intro α
    have h1 := hTH_eig (-α)
    have hneg_lin : (-α).1.toLinear = -α.1.toLinear := hneg_root α
    rw [hneg_lin, map_neg, hTH_eig α, smul_neg, neg_inj] at h1
    have hα_lin : α.1.toLinear ≠ 0 := by
      intro h0
      exact root_isNonZero α (by ext x; exact LinearMap.congr_fun h0 x)
    exact smul_left_injective ℂ hα_lin h1.symm
  haveI : Nonempty H.root := by
    by_contra! hne
    have hall : ∀ α : LieModule.Weight ℂ H g, ¬ α.IsNonZero := fun α hα =>
      hne.false ⟨α, by simpa using hα⟩
    have hle : (⊤ : Submodule ℂ g) ≤ (H : Submodule ℂ g) := by
      have hsup : (⊤ : Submodule ℂ g) = ⨆ α : LieModule.Weight ℂ H g,
          (LieModule.genWeightSpace g (α : H → ℂ) : Submodule ℂ g) := by
        rw [← LieSubmodule.iSup_toSubmodule, LieModule.iSup_genWeightSpace_eq_top' ℂ H g,
          LieSubmodule.top_toSubmodule]
      rw [hsup, iSup_le_iff]
      intro α
      have hα0 : (α : H → ℂ) = 0 := not_not.mp (hall α)
      change (LieModule.genWeightSpace g (α : H → ℂ) : Submodule ℂ g) ≤ _
      rw [hα0]
      change (LieAlgebra.rootSpace H (0 : H → ℂ) : Submodule ℂ g) ≤ _
      rw [LieAlgebra.rootSpace_zero_eq ℂ g H]
      exact le_rfl
    apply LieAlgebra.IsSimple.non_abelian (R := ℂ) (L := g)
    refine ⟨fun x y => ?_⟩
    have hxH : x ∈ H := hle trivial
    have hyH : y ∈ H := hle trivial
    have hy0 : y ∈ LieAlgebra.rootSpace H (0 : H → ℂ) := by
      rw [← LieSubmodule.mem_toSubmodule, LieAlgebra.rootSpace_zero_eq ℂ g H]
      exact hyH
    have hbr := LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace hy0 ⟨x, hxH⟩
    simpa using hbr
  obtain ⟨b⟩ := RootPairing.nonempty_base P
  have hsup_ne := b.support_nonempty
  obtain ⟨α₀, _⟩ := hsup_ne
  let c : ℂ := c_fn α₀
  let qsub : Submodule ℂ (Module.Dual ℂ H) :=
    Submodule.span ℂ {r : Module.Dual ℂ H | ∃ α : H.root, P.root α = r ∧ c_fn α = c}
  have hq_inv : ∀ j : H.root, qsub ∈ Module.End.invtSubmodule (P.reflection j) := by
    intro j
    rw [Module.End.mem_invtSubmodule, Submodule.span_le]
    rintro _ ⟨α, rfl, hcα⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    change (P.reflection j) (P.root α) ∈ qsub
    by_cases hp0 : P.pairing α j = 0
    · rw [P.reflection_apply_root, hp0, zero_smul, sub_zero]
      exact Submodule.subset_span ⟨α, rfl, hcα⟩
    · have hp_int : P.pairingIn ℤ α j ≠ 0 := by
        intro h0
        apply hp0
        rw [← P.algebraMap_pairingIn ℤ, h0, map_zero]
      have hcj : c_fn j = c := by
        rcases lt_or_gt_of_ne hp_int with hlt | hgt
        · by_cases heq : P.root α = -P.root j
          · have hαj : α = -j := P.root.injective (heq.trans (hneg_root j).symm)
            rw [← hcα, hαj, hc_neg]
          · obtain ⟨γ, hγ⟩ := P.root_add_root_mem_of_pairingIn_neg hlt heq
            rw [← hcα]
            have := hadd_eq α j γ hγ
            exact this.2.trans this.1.symm
        · by_cases heq : α = j
          · rw [← hcα, heq]
          · obtain ⟨γ, hγ⟩ := P.root_sub_root_mem_of_pairingIn_pos hgt heq
            have hadd : P.root α = P.root γ + P.root j := by
              rw [hγ]; abel
            have := hadd_eq γ j α hadd
            rw [← hcα]
            exact this.2
      rw [P.reflection_apply_root]
      exact qsub.sub_mem (Submodule.subset_span ⟨α, rfl, hcα⟩)
        (qsub.smul_mem _ (Submodule.subset_span ⟨j, rfl, hcj⟩))
  let qinv : P.invtRootSubmodule := ⟨qsub, P.mem_invtRootSubmodule_iff.mpr hq_inv⟩
  have hq_ne_bot : qinv ≠ ⊥ := by
    intro hb
    rw [RootPairing.invtRootSubmodule.eq_bot_iff qinv] at hb
    exact hb α₀ (Submodule.subset_span ⟨α₀, rfl, rfl⟩)
  haveI : Nontrivial (Module.Dual ℂ H) :=
    Module.finrank_pos_iff.mp (by rw [Subspace.dual_finrank_eq]; omega)
  have hsimp_ord : IsSimpleOrder P.invtRootSubmodule :=
    (RootPairing.isIrreducible_iff_invtRootSubmodule P).mp inferInstance
  have hq_top : qsub = ⊤ := congrArg Subtype.val ((IsSimpleOrder.eq_bot_or_eq_top qinv).resolve_left hq_ne_bot)
  have hE_le : qsub ≤ Module.End.eigenspace TH.dualMap c := by
    rw [Submodule.span_le]
    rintro _ ⟨α, rfl, hcα⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, ← hcα]
    exact hTH_eig α
  have hTH_dual : ∀ f : Module.Dual ℂ H, TH.dualMap f = c • f := by
    intro f
    have hf : f ∈ Module.End.eigenspace TH.dualMap c := hE_le (hq_top.symm ▸ trivial)
    exact (Module.End.mem_eigenspace_iff.mp hf)
  have hTH_eq : ∀ h : H, TH h = c • h := by
    intro h
    apply (Module.evalEquiv ℂ H).injective
    ext f
    simp only [Module.evalEquiv_apply, Module.Dual.eval_apply, map_smul]
    have hf := LinearMap.congr_fun (hTH_dual f) h
    simpa [LinearMap.dualMap_apply, LinearMap.smul_apply, smul_eq_mul] using hf
  have hc_const : ∀ α : H.root, b_fn α - a_fn α = c := by
    intro α
    have h1 := hTH_eig α
    have h2 : TH.dualMap α.1.toLinear = c • α.1.toLinear := hTH_dual α.1.toLinear
    rw [h1] at h2
    have hα_lin : α.1.toLinear ≠ 0 := by
      intro h0
      exact root_isNonZero α (by ext x; exact LinearMap.congr_fun h0 x)
    exact smul_left_injective ℂ hα_lin h2
  let Q' : QDer g := Q - ⟨c • LinearMap.id, (2 * c) • LinearMap.id, fun x y => by
    dsimp; rw [smul_lie, lie_smul, two_mul, add_smul]⟩
  have hQ'_weight : ∀ h : H, ⁅h, Q'.A⁆ = 0 ∧ ⁅h, Q'.B⁆ = 0 := by
    intro h
    have hid : ⁅h, (LinearMap.id : g →ₗ[ℂ] g)⁆ = 0 := by
      ext x; simp [LieHom.lie_apply]
    constructor
    · ext x
      have hA : Q'.A = Q.A - c • (LinearMap.id : g →ₗ[ℂ] g) := rfl
      rw [hA, lie_sub, lie_smul, (hQ h).1, hid, smul_zero, sub_zero]
    · ext x
      have hB : Q'.B = Q.B - (2 * c) • (LinearMap.id : g →ₗ[ℂ] g) := rfl
      rw [hB, lie_sub, lie_smul, (hQ h).2, hid, smul_zero, sub_zero]
  let a' : H.root → ℂ := fun α => a_fn α - c
  have hQ'A_root : ∀ α : H.root, ∀ v ∈ LieAlgebra.rootSpace H α.1, Q'.A v = a' α • v := by
    intro α v hv
    have hA : Q'.A v = Q.A v - c • v := rfl
    rw [hA, ha_fn α v hv]
    exact (sub_smul (a_fn α) c v).symm
  have hQ'B_root : ∀ α : H.root, ∀ v ∈ LieAlgebra.rootSpace H α.1, Q'.B v = a' α • v := by
    intro α v hv
    have hB : Q'.B v = Q.B v - (2 * c) • v := rfl
    have hcoef : b_fn α - 2 * c = a_fn α - c := by linear_combination hc_const α
    have hs : b_fn α • v - (2 * c) • v = (b_fn α - 2 * c) • v :=
      (sub_smul (b_fn α) (2 * c) v).symm
    rw [hB, hb_fn α v hv, hs, hcoef]
  have ha'_add : ∀ α β γ : H.root, P.root γ = P.root α + P.root β →
      a' γ = a' α + a' β := by
    intro α β γ hsum
    have hγ_eq : (γ.1 : H → ℂ) = (α.1 : H → ℂ) + (β.1 : H → ℂ) := by
      ext x; exact LinearMap.congr_fun hsum x
    obtain ⟨x, hx, y, hy, hxy_ne⟩ :=
      exists_bracket_ne_zero_of_add_root g H (root_isNonZero α) hγ_eq
    have hxy_mem : ⁅x, y⁆ ∈ LieAlgebra.rootSpace H γ.1 := by
      have hm := LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace hx hy
      convert hm using 2
    have hq := Q'.qder' x y
    rw [hQ'B_root γ ⁅x, y⁆ hxy_mem, hQ'A_root α x hx, hQ'A_root β y hy,
      smul_lie, lie_smul, ← add_smul] at hq
    exact smul_left_injective ℂ hxy_ne hq
  let h₀ : H := (Module.evalEquiv ℂ H).symm
    (b.toWeightBasis.constr ℂ (fun i : b.support => a' i.1))
  have hh₀_base : ∀ i : H.root, i ∈ b.support → i.1 h₀ = a' i := by
    intro i hi
    have hev : (Module.evalEquiv ℂ H h₀) (P.root i) =
        (b.toWeightBasis.constr ℂ (fun j : b.support => a' j.1)) (b.toWeightBasis ⟨i, hi⟩) := by
      simp only [h₀, LinearEquiv.apply_symm_apply, b.toWeightBasis_apply]
    rw [Module.evalEquiv_apply, Module.Dual.eval_apply, Basis.constr_basis] at hev
    exact hev
  have hh₀_neg_base : ∀ i : H.root, i ∈ b.support → (-i).1 h₀ = a' (-i) := by
    intro i hi
    obtain ⟨j, hj, hji, γ, hγ⟩ := exists_support_add_root_of_rank_ge_two g H hrank b hi
    change P.root γ = P.root i + P.root j at hγ
    have h1 : a' γ = a' i + a' j := ha'_add i j γ hγ
    have hsum2 : P.root j = P.root γ + P.root (-i) := by
      rw [hneg_root i, hγ]; abel
    have h2 : a' j = a' γ + a' (-i) := ha'_add γ (-i) j hsum2
    have hneg_i : a' (-i) = -a' i := by linear_combination -(h1 + h2)
    have hval_neg : (-i).1 h₀ = -(i.1 h₀) := LinearMap.congr_fun (hneg_root i) h₀
    rw [hval_neg, hneg_i, hh₀_base i hi]
  have ha'_all : ∀ α : H.root, a' α = α.1 h₀ ∧ a' (-α) = (-α).1 h₀ := by
    intro α
    refine b.induction_add α (p := fun α : H.root => a' α = α.1 h₀ ∧ a' (-α) = (-α).1 h₀) ?_ ?_ ?_
    · intro i hi
      have hneg_idem : -(-i) = i := by
        apply P.root.injective
        rw [hneg_root, hneg_root, neg_neg]
      change a' (-i) = (-i).1 h₀ ∧ a' (-(-i)) = (-(-i)).1 h₀
      rw [hneg_idem]
      exact ⟨hi.2, hi.1⟩
    · intro i hi
      exact ⟨(hh₀_base i hi).symm, (hh₀_neg_base i hi).symm⟩
    · intro i j k hsum hi hj
      have h1 : a' k = a' i + a' j := ha'_add i j k hsum
      have hsum_neg : P.root (-k) = P.root (-i) + P.root (-j) := by
        rw [hneg_root, hneg_root, hneg_root, hsum]; abel
      have h2 : a' (-k) = a' (-i) + a' (-j) := ha'_add (-i) (-j) (-k) hsum_neg
      have hval1 : k.1 h₀ = i.1 h₀ + j.1 h₀ := LinearMap.congr_fun hsum h₀
      have hval2 : (-k).1 h₀ = (-i).1 h₀ + (-j).1 h₀ := LinearMap.congr_fun hsum_neg h₀
      exact ⟨by linear_combination h1 + hi.1 - hh₀_base j hj - hval1,
             by linear_combination h2 + hi.2 - hh₀_neg_base j hj - hval2⟩
  let A'' : g →ₗ[ℂ] g := Q'.A - LieAlgebra.ad ℂ g (h₀ : g)
  let B'' : g →ₗ[ℂ] g := Q'.B - LieAlgebra.ad ℂ g (h₀ : g)
  have hA''_zero : A'' = 0 := by
    ext x
    simp only [LinearMap.zero_apply]
    have hx : x ∈ ⨆ α : LieModule.Weight ℂ H g, LieAlgebra.rootSpace H α := by
      rw [LieModule.iSup_genWeightSpace_eq_top']; trivial
    refine LieSubmodule.iSup_induction (fun (α : LieModule.Weight ℂ H g) => LieAlgebra.rootSpace H α)
      hx ?_ (map_zero A'') ?_ (motive := fun x => A'' x = 0)
    · intro α y hy
      by_cases hα : α.IsNonZero
      · let αr : H.root := ⟨α, by simpa using hα⟩
        have hQA : Q'.A y = α.1 h₀ • y := by
          rw [hQ'A_root αr y hy, (ha'_all αr).1]; rfl
        have had : LieAlgebra.ad ℂ g (h₀ : g) y = α.1 h₀ • y :=
          LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace hy h₀
        change Q'.A y - LieAlgebra.ad ℂ g (h₀ : g) y = 0
        rw [hQA, had, sub_self]
      · have hα0 : (α : H → ℂ) = 0 := not_not.mp hα
        have hy0 : y ∈ LieAlgebra.rootSpace H (0 : H → ℂ) := by
          change y ∈ LieModule.genWeightSpace g (0 : H → ℂ)
          rw [← hα0]; exact hy
        have hyH : y ∈ H := by
          rwa [← LieSubmodule.mem_toSubmodule, LieAlgebra.rootSpace_zero_eq ℂ g H] at hy0
        have hQA : Q'.A y = 0 := by
          have := hTH_eq ⟨y, hyH⟩
          have hval := congrArg Subtype.val this
          change Q.A y = c • y at hval
          change Q.A y - c • y = 0
          rw [hval, sub_self]
        have had : LieAlgebra.ad ℂ g (h₀ : g) y = 0 := by
          simpa using LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace hy0 h₀
        change Q'.A y - LieAlgebra.ad ℂ g (h₀ : g) y = 0
        rw [hQA, had, sub_self]
    · intro u v hu hv
      rw [map_add, hu, hv, add_zero]
  have hB''_bracket : ∀ x y : g, B'' ⁅x, y⁆ = 0 := by
    intro x y
    have hq' := Q'.qder' x y
    have had : (LieAlgebra.ad ℂ g (h₀ : g)) ⁅x, y⁆ =
        ⁅(LieAlgebra.ad ℂ g (h₀ : g)) x, y⁆ + ⁅x, (LieAlgebra.ad ℂ g (h₀ : g)) y⁆ := by
      rw [LieAlgebra.ad_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply, leibniz_lie]
    have hAx : Q'.A x = (LieAlgebra.ad ℂ g (h₀ : g)) x :=
      sub_eq_zero.mp (LinearMap.congr_fun hA''_zero x)
    have hAy : Q'.A y = (LieAlgebra.ad ℂ g (h₀ : g)) y :=
      sub_eq_zero.mp (LinearMap.congr_fun hA''_zero y)
    change Q'.B ⁅x, y⁆ - (LieAlgebra.ad ℂ g (h₀ : g)) ⁅x, y⁆ = 0
    rw [hq', had, hAx, hAy, sub_self]
  have hB''_zero : B'' = 0 := by
    ext y
    have hy : y ∈ LieAlgebra.derivedSeriesOfIdeal ℂ g 1 ⊤ := by
      rw [derived_one_eq_top_of_isSimple g]; trivial
    rw [LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero,
      ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hy
    refine Submodule.span_induction (R := ℂ) (M := g) (p := fun m _ => B'' m = 0)
      ?_ (map_zero B'') ?_ ?_ hy
    · rintro _ ⟨u, _, v, _, rfl⟩
      exact hB''_bracket u v
    · intro u v _ _ hu hv; rw [map_add, hu, hv, add_zero]
    · intro k u _ hu; rw [map_smul, hu, smul_zero]
  refine ⟨(h₀ : g), c, h₀.2, fun x => ?_, fun x => ?_⟩
  · have hAx : Q.A x - c • x = ⁅(h₀ : g), x⁆ :=
      sub_eq_zero.mp (LinearMap.congr_fun hA''_zero x)
    rw [← hAx]; abel
  · have hBx : Q.B x - (2 * c) • x = ⁅(h₀ : g), x⁆ :=
      sub_eq_zero.mp (LinearMap.congr_fun hB''_zero x)
    rw [← hBx]; abel

private lemma qder_nonzero_weight (g : Type) [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g]
    (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra] (hrank : 2 ≤ Module.finrank ℂ H)
    {μ : H → ℂ} (hμ_nz : μ ≠ 0)
    (Q : QDer g) (hQ : ∀ h : H, ⁅h, Q.A⁆ = μ h • Q.A ∧ ⁅h, Q.B⁆ = μ h • Q.B) :
    ∃ z : g, (∀ x : g, Q.A x = ⁅z, x⁆) ∧ (∀ x : g, Q.B x = ⁅z, x⁆) := by
  let P := LieAlgebra.IsKilling.rootSystem H
  by_cases hμ_root : LieAlgebra.rootSpace H μ = ⊥
  · have hAH_zero : ∀ h : H, Q.A (h : g) = 0 := by
      intro h
      have hh0 : (h : g) ∈ LieAlgebra.rootSpace H (0 : H → ℂ) := by
        rw [← LieSubmodule.mem_toSubmodule, LieAlgebra.rootSpace_zero_eq ℂ g H]
        exact h.2
      have hAh := apply_mem_rootSpace_of_weight g (fun k => (hQ k).1) hh0
      rw [zero_add, hμ_root, LieSubmodule.mem_bot] at hAh
      exact hAh
    have hA_not_root : ∀ α : LieModule.Weight ℂ H g, α.IsNonZero →
        (∀ v ∈ LieAlgebra.rootSpace H α, Q.A v = 0 ∧ Q.B v = 0) := by
      let good (α : LieModule.Weight ℂ H g) : Prop :=
        α.IsNonZero → ∀ v ∈ LieAlgebra.rootSpace H α,
          (∃ w : LieModule.Weight ℂ H g, (w : H → ℂ) = (α : H → ℂ) + μ ∧
            (w : H → ℂ) = (-1 : ℂ) • (α : H → ℂ)) ∨ (Q.A v = 0 ∧ Q.B v = 0)
      have hgood : ∀ α : LieModule.Weight ℂ H g, good α := by
        intro α hα v hv
        by_cases hbot : LieAlgebra.rootSpace H ((α : H → ℂ) + μ) = ⊥
        · right
          have hAv := apply_mem_rootSpace_of_weight g (fun k => (hQ k).1) hv
          have hBv := apply_mem_rootSpace_of_weight g (fun k => (hQ k).2) hv
          rw [hbot, LieSubmodule.mem_bot] at hAv hBv
          exact ⟨hAv, hBv⟩
        · let γ : LieModule.Weight ℂ H g := ⟨(α : H → ℂ) + μ, hbot⟩
          have hγ_nz : γ.IsNonZero := by
            intro h0
            have hmeq : μ = ((-α : LieModule.Weight ℂ H g) : H → ℂ) := by
              ext h
              have := congrFun h0 h
              simp only [LieModule.Weight.coe_neg, Pi.neg_apply] at this ⊢
              change α h + μ h = 0 at this
              linear_combination this
            rw [hmeq] at hμ_root
            exact absurd hμ_root (-α).genWeightSpace_ne_bot
          by_cases hprop : ∃ k : ℂ, γ.toLinear = k • α.toLinear
          · obtain ⟨k, hk⟩ := hprop
            have heq : (γ : H → ℂ) = k • (α : H → ℂ) := by
              ext x; exact DFunLike.congr_fun hk x
            rcases LieAlgebra.IsKilling.eq_neg_one_or_eq_zero_or_eq_one_of_eq_smul
                α γ hα k heq with rfl | rfl | rfl
            · left; exact ⟨γ, rfl, heq⟩
            · exfalso; apply hγ_nz; simpa using heq
            · exfalso; apply hμ_nz; ext x
              have hx : α x + μ x = α x := by simpa [γ, one_smul] using congrFun heq x
              change μ x = 0
              linear_combination hx
          · right
            have hnp : ∀ k : ℂ, γ.toLinear ≠ k • α.toLinear := fun k hk => hprop ⟨k, hk⟩
            have hα_lin : α.toLinear ≠ 0 := by
              intro h0
              exact hα (by ext x; exact LinearMap.congr_fun h0 x)
            let αL : H →ₗ[ℂ] ℂ := α.toLinear
            let γL : H →ₗ[ℂ] ℂ := γ.toLinear
            have hrel : ∀ h : H, αL h • Q.B v = γL h • Q.A v := by
              intro h
              have hq := Q.qder' (h : g) v
              rw [hAH_zero h, zero_lie, zero_add] at hq
              have h1 : Q.B ⁅(h : g), v⁆ = α.1 h • Q.B v := by
                change Q.B ⁅h, v⁆ = α.1 h • Q.B v
                rw [LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace hv h, map_smul]; rfl
              have hAv := apply_mem_rootSpace_of_weight g (fun k => (hQ k).1) hv
              have h2 : ⁅(h : g), Q.A v⁆ = γ.1 h • Q.A v := by
                exact LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace hAv h
              change α.1 h • Q.B v = γ.1 h • Q.A v
              rw [← h1, hq, h2]
            have h0 := linear_pair_eq_zero_of_not_prop α.toLinear γ.toLinear hα_lin hnp hrel
            exact ⟨h0.2, h0.1⟩
      intro α hα v hv
      rcases hgood α hα v hv with ⟨γ, hγ_eq, hγ_neg⟩ | hzero
      · obtain ⟨βr, δr, hδ_eq⟩ :=
          exists_add_root_of_rank_ge_two g H hrank ⟨α, by simpa using hα⟩
        have hμ_eq' : μ = (-2 : ℂ) • (α : H → ℂ) := by
          ext x
          have h1 : (α : H → ℂ) x + μ x = (γ : H → ℂ) x := (congrFun hγ_eq x).symm
          have h2 : (γ : H → ℂ) x = (-1 : ℂ) * (α : H → ℂ) x := congrFun hγ_neg x
          simp only [Pi.smul_apply, smul_eq_mul]
          linear_combination h1 + h2
        have hnot_pm : ∀ ψ : H.root, ψ.1 ≠ α → ψ.1 ≠ -α →
            ∀ w ∈ LieAlgebra.rootSpace H ψ.1, Q.A w = 0 ∧ Q.B w = 0 := by
          intro ψ hψ1 hψ2 w hw
          rcases hgood ψ.1 (root_isNonZero ψ) w hw with ⟨ω, hω1, hω2⟩ | h0
          · exfalso
            have h2eq : (2 : ℂ) • (ψ.1 : H → ℂ) = (2 : ℂ) • (α : H → ℂ) := by
              ext x
              have a1 : (ψ.1 : H → ℂ) x + μ x = (ω : H → ℂ) x := (congrFun hω1 x).symm
              have a2 : (ω : H → ℂ) x = (-1 : ℂ) * (ψ.1 : H → ℂ) x := congrFun hω2 x
              have a3 : μ x = (-2 : ℂ) * (α : H → ℂ) x := congrFun hμ_eq' x
              simp only [Pi.smul_apply, smul_eq_mul]
              linear_combination a1 + a2 - a3
            have hpeq : (ψ.1 : H → ℂ) = (1 : ℂ) • (α : H → ℂ) := by
              ext x
              have h2x := congrFun h2eq x
              simp only [Pi.smul_apply, smul_eq_mul] at h2x ⊢
              linear_combination h2x / 2
            rcases LieAlgebra.IsKilling.eq_neg_or_eq_of_eq_smul α ψ.1 (root_isNonZero ψ) 1 hpeq with hneg | hpos
            · exact hψ2 hneg
            · exact hψ1 hpos
          · exact h0
        have hδ_ne_pos : δr.1 ≠ α := by
          intro h0
          have hβ0 : P.root βr = 0 := by
            have hda : P.root δr = P.root ⟨α, by simpa using hα⟩ := by
              ext x; exact congrArg (fun u : LieModule.Weight ℂ H g => u x) h0
            ext x
            have hx1 : δr.1 x = α x + βr.1 x := LinearMap.congr_fun hδ_eq x
            have hx2 : δr.1 x = α x := LinearMap.congr_fun hda x
            change βr.1 x = 0
            linear_combination -hx1 + hx2
          exact P.ne_zero βr hβ0
        have hδ_ne_neg : δr.1 ≠ -α := by
          intro h0
          have hβ2 : (βr.1 : H → ℂ) = (-2 : ℂ) • (α : H → ℂ) := by
            ext x
            have h1 := LinearMap.congr_fun hδ_eq x
            have h2 : (δr.1 : H → ℂ) x = (-α) x := DFunLike.congr_fun h0 x
            have h1' : (δr.1 : H → ℂ) x = (α : H → ℂ) x + (βr.1 : H → ℂ) x := h1
            have h2' : (δr.1 : H → ℂ) x = - (α : H → ℂ) x := h2
            simp only [Pi.smul_apply, smul_eq_mul]
            linear_combination -h1' + h2'
          rcases LieAlgebra.IsKilling.eq_neg_one_or_eq_zero_or_eq_one_of_eq_smul
              α βr.1 hα (-2) hβ2 with hk | hk | hk <;> norm_num at hk
        have hsum_neg : (βr.1 : H → ℂ) = ((-α : LieModule.Weight ℂ H g) : H → ℂ) + (δr.1 : H → ℂ) := by
          ext x
          have h1 : (δr.1 : H → ℂ) x = (α : H → ℂ) x + (βr.1 : H → ℂ) x := LinearMap.congr_fun hδ_eq x
          simp only [Pi.add_apply, LieModule.Weight.coe_neg, Pi.neg_apply]
          linear_combination -h1
        obtain ⟨f₁, hf₁, eδ, heδ, hfe_ne⟩ :=
          exists_bracket_ne_zero_of_add_root g H hα.neg hsum_neg
        have hAv_neg : Q.A v ∈ LieAlgebra.rootSpace H (-α) := by
          have hm := apply_mem_rootSpace_of_weight g (fun k => (hQ k).1) hv
          convert hm using 2
          ext x
          have hux : μ x = -2 * α x := congrFun hμ_eq' x
          simp only [Pi.neg_apply, Pi.add_apply]
          linear_combination -hux
        have hdim_neg := LieAlgebra.IsKilling.finrank_rootSpace_eq_one (-α) hα.neg
        have hf₁_ne : (⟨f₁, hf₁⟩ : LieAlgebra.rootSpace H (-α)) ≠ 0 := by
          intro h0
          apply hfe_ne
          rw [show f₁ = 0 from congrArg Subtype.val h0, zero_lie]
        obtain ⟨s, hs⟩ := exists_unique_scale_of_finrank_eq_one hdim_neg hf₁_ne ⟨Q.A v, hAv_neg⟩
        have hAv_eq : Q.A v = s • f₁ := congrArg (fun x : LieAlgebra.rootSpace H (-α) => (x : g)) hs.symm
        have hAeδ : Q.A eδ = 0 := (hnot_pm δr hδ_ne_pos hδ_ne_neg eδ heδ).1
        have hBbr : Q.B ⁅v, eδ⁆ = 0 := by
          have hmem := LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace hv heδ
          by_cases hbot : LieAlgebra.rootSpace H ((α : H → ℂ) + (δr.1 : H → ℂ)) = ⊥
          · have : ⁅v, eδ⁆ = 0 := by
              rw [← LieSubmodule.mem_bot (R := ℂ) (L := H) (M := g), ← hbot]
              exact hmem
            rw [this, map_zero]
          · let ω : LieModule.Weight ℂ H g := ⟨(α : H → ℂ) + (δr.1 : H → ℂ), hbot⟩
            have hω_nz : ω.IsNonZero := by
              intro h0
              apply hδ_ne_neg
              ext x
              have h0x : α x + δr.1 x = 0 := congrFun h0 x
              simp only [LieModule.Weight.coe_neg, Pi.neg_apply]
              linear_combination h0x
            have hω_ne_pos : ω ≠ α := by
              intro h0
              have : (δr.1 : H → ℂ) = 0 := by
                ext x
                have h0x : α x + δr.1 x = α x := by
                  simpa [ω] using DFunLike.congr_fun h0 x
                change δr.1 x = 0
                linear_combination h0x
              exact root_isNonZero δr this
            have hω_ne_neg : ω ≠ -α := by
              intro h0
              have hdeq : (δr.1 : H → ℂ) = (-2 : ℂ) • (α : H → ℂ) := by
                ext x
                have h0x : α x + δr.1 x = -α x := DFunLike.congr_fun h0 x
                simp only [Pi.smul_apply, smul_eq_mul]
                linear_combination h0x
              rcases LieAlgebra.IsKilling.eq_neg_one_or_eq_zero_or_eq_one_of_eq_smul
                  α δr.1 hα (-2) hdeq with hk | hk | hk <;> norm_num at hk
            exact (hnot_pm ⟨ω, by simpa using hω_nz⟩ hω_ne_pos hω_ne_neg ⁅v, eδ⁆ hmem).2
        have hq := Q.qder' v eδ
        rw [hBbr, hAv_eq, hAeδ, lie_zero, add_zero, smul_lie] at hq
        have hs0 : s = 0 := (smul_eq_zero.mp hq.symm).resolve_right hfe_ne
        have hAv0 : Q.A v = 0 := by rw [hAv_eq, hs0, zero_smul]
        have hrel : ∀ h : H, α.1 h • Q.B v = 0 := by
          intro h
          have hq2 := Q.qder' (h : g) v
          rw [hAH_zero h, zero_lie, hAv0, lie_zero, add_zero] at hq2
          change Q.B ⁅h, v⁆ = 0 at hq2
          rw [LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace hv h, map_smul] at hq2
          exact hq2
        obtain ⟨h, hh⟩ : ∃ h : H, α.1 h ≠ 0 := by
          by_contra! hall
          apply hα; ext h; exact hall h
        have hBv0 : Q.B v = 0 := (smul_eq_zero.mp (hrel h)).resolve_left hh
        exact ⟨hAv0, hBv0⟩
      · exact hzero
    have hA_zero : Q.A = 0 := by
      ext x
      simp only [LinearMap.zero_apply]
      have hx : x ∈ ⨆ α : LieModule.Weight ℂ H g, LieAlgebra.rootSpace H α := by
        rw [LieModule.iSup_genWeightSpace_eq_top']; trivial
      refine LieSubmodule.iSup_induction (fun (α : LieModule.Weight ℂ H g) => LieAlgebra.rootSpace H α)
        hx ?_ (map_zero Q.A) ?_ (motive := fun x => Q.A x = 0)
      · intro α y hy
        by_cases hα : α.IsNonZero
        · exact (hA_not_root α hα y hy).1
        · have hα0 : (α : H → ℂ) = 0 := not_not.mp hα
          have hy0 : y ∈ LieAlgebra.rootSpace H (0 : H → ℂ) := by
            change y ∈ LieModule.genWeightSpace g (0 : H → ℂ)
            rw [← hα0]; exact hy
          have hAy := apply_mem_rootSpace_of_weight g (fun k => (hQ k).1) hy0
          rw [zero_add, hμ_root, LieSubmodule.mem_bot] at hAy
          exact hAy
      · intro u v hu hv; rw [map_add, hu, hv, add_zero]
    have hB_zero : Q.B = 0 := by
      ext y
      have hy : y ∈ LieAlgebra.derivedSeriesOfIdeal ℂ g 1 ⊤ := by
        rw [derived_one_eq_top_of_isSimple g]; trivial
      rw [LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero,
        ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hy
      refine Submodule.span_induction (R := ℂ) (M := g) (p := fun m _ => Q.B m = 0)
        ?_ (map_zero Q.B) ?_ ?_ hy
      · rintro _ ⟨u, _, v, _, rfl⟩
        rw [Q.qder', hA_zero]; simp
      · intro u v _ _ hu hv; rw [map_add, hu, hv, add_zero]
      · intro k u _ hu; rw [map_smul, hu, smul_zero]
    exact ⟨0, fun x => by simp [hA_zero], fun x => by simp [hB_zero]⟩
  · let μw : LieModule.Weight ℂ H g := ⟨μ, hμ_root⟩
    have hμw_nz : μw.IsNonZero := hμ_nz
    let μr : H.root := ⟨μw, by simpa using hμw_nz⟩
    obtain ⟨eμ, heμ, heμ_ne⟩ := μw.exists_ne_zero
    have hdim_μ := LieAlgebra.IsKilling.finrank_rootSpace_eq_one μw hμw_nz
    have hAH_scale : ∀ h : H, ∃ cA : ℂ, Q.A (h : g) = cA • eμ := by
      intro h
      have hh0 : (h : g) ∈ LieAlgebra.rootSpace H (0 : H → ℂ) := by
        rw [← LieSubmodule.mem_toSubmodule, LieAlgebra.rootSpace_zero_eq ℂ g H]
        exact h.2
      have hAh := apply_mem_rootSpace_of_weight g (fun k => (hQ k).1) hh0
      rw [zero_add] at hAh
      have heμ_sub : (⟨eμ, heμ⟩ : LieAlgebra.rootSpace H μw) ≠ 0 :=
        fun h0 => heμ_ne (congrArg Subtype.val h0)
      obtain ⟨cA, hcA⟩ := exists_unique_scale_of_finrank_eq_one hdim_μ heμ_sub ⟨Q.A (h : g), hAh⟩
      exact ⟨cA, congrArg (fun x : LieAlgebra.rootSpace H μw => (x : g)) hcA.symm⟩
    choose cA hcA using hAH_scale
    obtain ⟨h₀, hh₀_ne⟩ : ∃ h₀ : H, μ h₀ ≠ 0 := by
      by_contra! hall
      apply hμ_nz; ext h; exact hall h
    let c : ℂ := -(cA h₀) / μ h₀
    have hc_eq : ∀ h : H, Q.A (h : g) = c • ⁅eμ, (h : g)⁆ := by
      intro h
      have hq := Q.qder' (h₀ : g) (h : g)
      have hbr : ⁅(h₀ : g), (h : g)⁆ = 0 := by
        have hh_w : (h : g) ∈ LieAlgebra.rootSpace H (0 : H → ℂ) := by
          rw [← LieSubmodule.mem_toSubmodule, LieAlgebra.rootSpace_zero_eq ℂ g H]
          exact h.2
        simpa using LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace hh_w h₀
      rw [hbr, map_zero, hcA h₀, hcA h, smul_lie, lie_smul] at hq
      change 0 = cA h₀ • ⁅eμ, (h : g)⁆ + cA h • ⁅h₀, eμ⁆ at hq
      rw [← lie_skew eμ (h : g)] at hq
      change 0 = cA h₀ • -⁅h, eμ⁆ + cA h • ⁅h₀, eμ⁆ at hq
      rw [LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace heμ h,
        LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace heμ h₀, smul_neg, smul_smul, smul_smul,
        ← neg_smul, ← add_smul, ← zero_smul ℂ eμ] at hq
      have hsc := smul_left_injective ℂ heμ_ne hq.symm
      have hlam : cA h = -c * μ h := by
        have hcalc : cA h * μ h₀ = (-c * μ h) * μ h₀ := by
          dsimp [c]
          field_simp [hh₀_ne]
          linear_combination hsc
        exact mul_right_cancel₀ hh₀_ne hcalc
      rw [hcA h, hlam, ← lie_skew eμ (h : g)]
      change (-c * μ h) • eμ = c • -⁅h, eμ⁆
      rw [LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace heμ h, smul_neg, smul_smul, ← neg_smul,
        neg_mul]
      rfl
    let Qad : QDer g := ⟨LieAlgebra.ad ℂ g eμ, LieAlgebra.ad ℂ g eμ, fun x y => by
      rw [LieAlgebra.ad_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply, leibniz_lie]⟩
    have hQad_wt : ∀ h : H, ⁅h, Qad.A⁆ = μ h • Qad.A ∧ ⁅h, Qad.B⁆ = μ h • Qad.B := by
      intro h
      have hid : ∀ x : g, ⁅(h : g), ⁅eμ, x⁆⁆ - ⁅eμ, ⁅(h : g), x⁆⁆ = μ h • ⁅eμ, x⁆ := by
        intro x
        have heq : ⁅(h : g), ⁅eμ, x⁆⁆ - ⁅eμ, ⁅(h : g), x⁆⁆ = ⁅⁅(h : g), eμ⁆, x⁆ := by
          rw [leibniz_lie, add_sub_cancel_right]
        rw [heq]
        change ⁅(⁅h, eμ⁆ : g), x⁆ = μ h • ⁅eμ, x⁆
        rw [LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace heμ h, smul_lie]; rfl
      exact ⟨by ext x; exact hid x, by ext x; exact hid x⟩
    let Q' : QDer g := Q - c • Qad
    have hQ'_wt : ∀ h : H, ⁅h, Q'.A⁆ = μ h • Q'.A ∧ ⁅h, Q'.B⁆ = μ h • Q'.B := by
      intro h
      constructor
      · ext x
        have hA : Q'.A = Q.A - c • Qad.A := rfl
        rw [hA, lie_sub, lie_smul, (hQ h).1, (hQad_wt h).1]
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_sub]
        rw [smul_comm c (μ h)]
      · ext x
        have hB : Q'.B = Q.B - c • Qad.B := rfl
        rw [hB, lie_sub, lie_smul, (hQ h).2, (hQad_wt h).2]
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_sub]
        rw [smul_comm c (μ h)]
    have hQ'A_H : ∀ h : H, Q'.A (h : g) = 0 := by
      intro h
      change Q.A (h : g) - c • ⁅eμ, (h : g)⁆ = 0
      rw [hc_eq h, sub_self]
    have hQ'_pm : ∀ α : LieModule.Weight ℂ H g, α.IsNonZero → α ≠ μw → α ≠ -μw →
        ∀ v ∈ LieAlgebra.rootSpace H α, Q'.A v = 0 ∧ Q'.B v = 0 := by
      intro α hα hne1 hne2 v hv
      by_cases hbot : LieAlgebra.rootSpace H ((α : H → ℂ) + μ) = ⊥
      · have hAv := apply_mem_rootSpace_of_weight g (fun k => (hQ'_wt k).1) hv
        have hBv := apply_mem_rootSpace_of_weight g (fun k => (hQ'_wt k).2) hv
        rw [hbot, LieSubmodule.mem_bot] at hAv hBv
        exact ⟨hAv, hBv⟩
      · let γ : LieModule.Weight ℂ H g := ⟨(α : H → ℂ) + μ, hbot⟩
        have hα_lin : α.toLinear ≠ 0 := by
          intro h0
          exact hα (by ext x; exact LinearMap.congr_fun h0 x)
        have hnp : ∀ k : ℂ, γ.toLinear ≠ k • α.toLinear := by
          intro k hk
          have heq : (μw : H → ℂ) = (k - 1) • (α : H → ℂ) := by
            ext x
            have hx : α.1 x + μ x = k * α.1 x := DFunLike.congr_fun hk x
            simp only [Pi.smul_apply, smul_eq_mul]
            change μ x = (k - 1) * α.1 x
            linear_combination hx
          rcases LieAlgebra.IsKilling.eq_neg_or_eq_of_eq_smul α μw hμw_nz (k - 1) heq with hneg | hpos
          · exact hne2 (by
              ext x
              have hx := DFunLike.congr_fun hneg x
              change α.1 x = -μw.1 x
              change μw.1 x = -α.1 x at hx
              linear_combination hx)
          · exact hne1 (by ext x; exact DFunLike.congr_fun hpos.symm x)
        let αL : H →ₗ[ℂ] ℂ := α.toLinear
        let γL : H →ₗ[ℂ] ℂ := γ.toLinear
        have hrel : ∀ h : H, αL h • Q'.B v = γL h • Q'.A v := by
          intro h
          have hq := Q'.qder' (h : g) v
          rw [hQ'A_H h, zero_lie, zero_add] at hq
          have h1 : Q'.B ⁅(h : g), v⁆ = α.1 h • Q'.B v := by
            change Q'.B ⁅h, v⁆ = α.1 h • Q'.B v
            rw [LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace hv h, map_smul]; rfl
          have hAv := apply_mem_rootSpace_of_weight g (fun k => (hQ'_wt k).1) hv
          have h2 : ⁅(h : g), Q'.A v⁆ = γ.1 h • Q'.A v :=
            LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace hAv h
          change α.1 h • Q'.B v = γ.1 h • Q'.A v
          rw [← h1, hq, h2]
        have h0 := linear_pair_eq_zero_of_not_prop α.toLinear γ.toLinear hα_lin hnp hrel
        exact ⟨h0.2, h0.1⟩
    have hQ'_pos : ∀ v ∈ LieAlgebra.rootSpace H μw, Q'.A v = 0 ∧ Q'.B v = 0 := by
      intro v hv
      have hAv : Q'.A v = 0 := by
        have hm := apply_mem_rootSpace_of_weight g (fun k => (hQ'_wt k).1) hv
        have h2 : (μw : H → ℂ) + μ = 2 • (μw : H → ℂ) := by
          ext x; rw [Pi.add_apply, Pi.smul_apply, two_nsmul]; rfl
        rw [h2, LieAlgebra.IsKilling.rootSpace_two_smul μw hμw_nz, LieSubmodule.mem_bot] at hm
        exact hm
      have hBv : Q'.B v = 0 := by
        have hq := Q'.qder' (h₀ : g) v
        rw [hQ'A_H h₀, zero_lie, hAv, lie_zero, add_zero] at hq
        change Q'.B ⁅h₀, v⁆ = 0 at hq
        rw [LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace hv h₀, map_smul] at hq
        exact (smul_eq_zero.mp hq).resolve_left hh₀_ne
      exact ⟨hAv, hBv⟩
    have hQ'B_neg : ∀ v ∈ LieAlgebra.rootSpace H (-μw), Q'.B v = 0 := by
      intro v hv
      have hq := Q'.qder' (h₀ : g) v
      have hAv := apply_mem_rootSpace_of_weight g (fun k => (hQ'_wt k).1) hv
      have hsum0 : (-(μw : H → ℂ)) + μ = (0 : H → ℂ) := by
        ext x; simp [μw]
      rw [hsum0] at hAv
      have had : ⁅(h₀ : g), Q'.A v⁆ = 0 := by
        simpa using LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace hAv h₀
      rw [hQ'A_H h₀, zero_lie, had, add_zero] at hq
      change Q'.B ⁅h₀, v⁆ = 0 at hq
      rw [LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace hv h₀, map_smul] at hq
      exact (smul_eq_zero.mp hq).resolve_left (neg_ne_zero.mpr hh₀_ne)
    have hQ'B_roots : ∀ ψ : H.root, ∀ w ∈ LieAlgebra.rootSpace H ψ.1, Q'.B w = 0 := by
      intro ψ w hw
      by_cases h1 : ψ.1 = μw
      · exact (hQ'_pos w (h1 ▸ hw)).2
      · by_cases h2 : ψ.1 = -μw
        · exact hQ'B_neg w (by rwa [← LieModule.Weight.coe_neg, ← h2])
        · exact (hQ'_pm ψ.1 (root_isNonZero ψ) h1 h2 w hw).2
    have hQ'A_neg : ∀ v ∈ LieAlgebra.rootSpace H (-μw), Q'.A v = 0 := by
      intro v hv
      have hAv_H : Q'.A v ∈ H := by
        have hm := apply_mem_rootSpace_of_weight g (fun k => (hQ'_wt k).1) hv
        have hsum0 : (-(μw : H → ℂ)) + μ = (0 : H → ℂ) := by
          ext x; simp [μw]
        rw [hsum0, ← LieSubmodule.mem_toSubmodule, LieAlgebra.rootSpace_zero_eq ℂ g H] at hm
        exact hm
      let hA : H := ⟨Q'.A v, hAv_H⟩
      have hkill_nonpm : ∀ ψ : H.root, ψ.1 ≠ μw → ψ.1 ≠ -μw → ψ.1 hA = 0 := by
        intro ψ hψ1 hψ2
        obtain ⟨w, hw, hw_ne⟩ := ψ.1.exists_ne_zero
        have hAw := (hQ'_pm ψ.1 (root_isNonZero ψ) hψ1 hψ2 w hw).1
        have hBvw : Q'.B ⁅v, w⁆ = 0 := by
          have hmem := LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace hv hw
          by_cases hbot : LieAlgebra.rootSpace H (((-μw : LieModule.Weight ℂ H g) : H → ℂ) + ψ.1) = ⊥
          · have : ⁅v, w⁆ = 0 := by
              rw [← LieSubmodule.mem_bot (R := ℂ) (L := H) (M := g), ← hbot]
              exact hmem
            rw [this, map_zero]
          · let ω : LieModule.Weight ℂ H g := ⟨((-μw : LieModule.Weight ℂ H g) : H → ℂ) + ψ.1, hbot⟩
            have hω_nz : ω.IsNonZero := by
              intro h0
              apply hψ1
              ext x
              have hx : -(μw : H → ℂ) x + ψ.1 x = 0 := by
                simpa [ω] using congrFun h0 x
              change ψ.1 x = μ x
              linear_combination hx
            exact hQ'B_roots ⟨ω, by simpa using hω_nz⟩ ⁅v, w⁆ hmem
        have hq := Q'.qder' v w
        rw [hBvw, hAw, lie_zero, add_zero] at hq
        change 0 = ⁅hA, w⁆ at hq
        rw [LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace hw hA] at hq
        exact (smul_eq_zero.mp hq.symm).resolve_right hw_ne
      obtain ⟨βr, δr, hδ_eq⟩ := exists_add_root_of_rank_ge_two g H hrank μr
      have hβ1 : βr.1 ≠ μw := by
        intro h0
        have h2 : P.root δr = 2 • P.root μr := by
          rw [hδ_eq, two_nsmul]
          congr 1
          ext x
          exact congrArg (fun u : LieModule.Weight ℂ H g => u x) h0 ▸ rfl
        have hbot := LieAlgebra.IsKilling.rootSpace_two_smul μw hμw_nz
        have heq2 : (2 • (μw : H → ℂ)) = (δr.1 : H → ℂ) := by
          ext x; exact LinearMap.congr_fun h2.symm x
        rw [heq2] at hbot
        exact absurd hbot δr.1.genWeightSpace_ne_bot
      have hβ2 : βr.1 ≠ -μw := by
        intro h0
        have h0' : P.root δr = 0 := by
          rw [hδ_eq]
          ext x
          have hx := congrArg (fun u : LieModule.Weight ℂ H g => u x) h0
          simp only [LinearMap.add_apply, LieAlgebra.IsKilling.rootSystem_root_apply,
            LieModule.Weight.toLinear_apply, LieModule.Weight.coe_neg, Pi.neg_apply,
            LinearMap.zero_apply] at hx ⊢
          linear_combination hx
        exact P.ne_zero δr h0'
      have hδ1 : δr.1 ≠ μw := by
        intro h0
        have hβ0 : P.root βr = 0 := by
          ext x
          have h1 : δr.1 x = μ x + βr.1 x := LinearMap.congr_fun hδ_eq x
          have h2 : δr.1 x = μ x := congrArg (fun u : LieModule.Weight ℂ H g => u x) h0
          change βr.1 x = 0
          linear_combination -h1 + h2
        exact P.ne_zero βr hβ0
      have hδ2 : δr.1 ≠ -μw := by
        intro h0
        have hβ2' : (βr.1 : H → ℂ) = (-2 : ℂ) • (μw : H → ℂ) := by
          ext x
          have h1 : δr.1 x = μ x + βr.1 x := LinearMap.congr_fun hδ_eq x
          have h2 : δr.1 x = -μ x := congrArg (fun u : LieModule.Weight ℂ H g => u x) h0
          simp only [Pi.smul_apply, smul_eq_mul]
          linear_combination -h1 + h2
        rcases LieAlgebra.IsKilling.eq_neg_one_or_eq_zero_or_eq_one_of_eq_smul
            μw βr.1 hμw_nz (-2) hβ2' with hk | hk | hk <;> norm_num at hk
      have hμ_zero : μw hA = 0 := by
        have h1 := hkill_nonpm βr hβ1 hβ2
        have h2 := hkill_nonpm δr hδ1 hδ2
        have h3 : δr.1 hA = μw hA + βr.1 hA := LinearMap.congr_fun hδ_eq hA
        linear_combination -h3 + h2 - h1
      have hall_roots : ∀ ψ : H.root, P.root ψ hA = 0 := by
        intro ψ
        by_cases h1 : ψ.1 = μw
        · change ψ.1 hA = 0; rw [h1]; exact hμ_zero
        · by_cases h2 : ψ.1 = -μw
          · change ψ.1 hA = 0; rw [h2]; simp [hμ_zero]
          · exact hkill_nonpm ψ h1 h2
      have hspan : ∀ f : Module.Dual ℂ H, f hA = 0 := by
        intro f
        have hf : f ∈ Submodule.span ℂ (Set.range P.root) := by
          rw [RootPairing.IsRootSystem.span_root_eq_top (P := P)]; trivial
        refine Submodule.span_induction (R := ℂ) (M := Module.Dual ℂ H)
          (p := fun φ _ => φ hA = 0) ?_ rfl ?_ ?_ hf
        · rintro _ ⟨ψ, rfl⟩; exact hall_roots ψ
        · intro u v _ _ hu hv; simp [hu, hv]
        · intro k u _ hu; simp [hu]
      have hhA0 : hA = 0 := by
        apply (Module.evalEquiv ℂ H).injective
        ext f; simp [hspan f]
      exact congrArg Subtype.val hhA0
    have hQ'A_zero : Q'.A = 0 := by
      ext x
      simp only [LinearMap.zero_apply]
      have hx : x ∈ ⨆ α : LieModule.Weight ℂ H g, LieAlgebra.rootSpace H α := by
        rw [LieModule.iSup_genWeightSpace_eq_top']; trivial
      refine LieSubmodule.iSup_induction (fun (α : LieModule.Weight ℂ H g) => LieAlgebra.rootSpace H α)
        hx ?_ (map_zero Q'.A) ?_ (motive := fun x => Q'.A x = 0)
      · intro α y hy
        by_cases hα : α.IsNonZero
        · by_cases h1 : α = μw
          · exact (hQ'_pos y (h1 ▸ hy)).1
          · by_cases h2 : α = -μw
            · exact hQ'A_neg y (by rwa [← LieModule.Weight.coe_neg, ← h2])
            · exact (hQ'_pm α hα h1 h2 y hy).1
        · have hα0 : (α : H → ℂ) = 0 := not_not.mp hα
          have hy0 : y ∈ LieAlgebra.rootSpace H (0 : H → ℂ) := by
            change y ∈ LieModule.genWeightSpace g (0 : H → ℂ)
            rw [← hα0]; exact hy
          rw [← LieSubmodule.mem_toSubmodule, LieAlgebra.rootSpace_zero_eq ℂ g H] at hy0
          exact hQ'A_H ⟨y, hy0⟩
      · intro u v hu hv; rw [map_add, hu, hv, add_zero]
    have hQ'B_zero : Q'.B = 0 := by
      ext y
      have hy : y ∈ LieAlgebra.derivedSeriesOfIdeal ℂ g 1 ⊤ := by
        rw [derived_one_eq_top_of_isSimple g]; trivial
      rw [LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero,
        ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hy
      refine Submodule.span_induction (R := ℂ) (M := g) (p := fun m _ => Q'.B m = 0)
        ?_ (map_zero Q'.B) ?_ ?_ hy
      · rintro _ ⟨u, _, v, _, rfl⟩
        rw [Q'.qder', hQ'A_zero]; simp
      · intro u v _ _ hu hv; rw [map_add, hu, hv, add_zero]
      · intro k u _ hu; rw [map_smul, hu, smul_zero]
    refine ⟨c • eμ, fun x => ?_, fun x => ?_⟩
    · have h0 := sub_eq_zero.mp (LinearMap.congr_fun hQ'A_zero x)
      simpa [Q', Qad, LieAlgebra.ad_apply, smul_lie] using h0
    · have h0 := sub_eq_zero.mp (LinearMap.congr_fun hQ'B_zero x)
      simpa [Q', Qad, LieAlgebra.ad_apply, smul_lie] using h0

private lemma qder_eq (g : Type) [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g]
    (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra] (hrank : 2 ≤ Module.finrank ℂ H)
    (Q : QDer g) :
    ∃ (z : g) (c : ℂ),
      (∀ x : g, Q.A x = ⁅z, x⁆ + c • x) ∧
      (∀ x : g, Q.B x = ⁅z, x⁆ + (2 * c) • x) := by
  have htop : Q ∈ ⨆ μ : H → ℂ, LieModule.genWeightSpace (QDer g) μ := by
    rw [LieModule.iSup_genWeightSpace_eq_top]
    trivial
  refine LieSubmodule.iSup_induction
    (fun μ => LieModule.genWeightSpace (QDer g) μ) htop ?_ ?_ ?_
    (motive := fun Q : QDer g => ∃ (z : g) (c : ℂ),
      (∀ x : g, Q.A x = ⁅z, x⁆ + c • x) ∧
      (∀ x : g, Q.B x = ⁅z, x⁆ + (2 * c) • x))
  · intro μ P hP
    have hwt := mem_weightSpace_QDer_of_mem_genWeightSpace g H hP
    by_cases hμ : μ = 0
    · have hwt0 : ∀ h : H, ⁅h, P.A⁆ = 0 ∧ ⁅h, P.B⁆ = 0 := by
        intro h; simpa [hμ] using hwt h
      obtain ⟨z, c, _, hzA, hzB⟩ := qder_zero_weight g H hrank P hwt0
      exact ⟨z, c, hzA, hzB⟩
    · obtain ⟨z, hzA, hzB⟩ := qder_nonzero_weight g H hrank hμ P hwt
      exact ⟨z, 0, fun x => by simp [hzA x], fun x => by simp [hzB x]⟩
  · exact ⟨0, 0, fun x => by simp, fun x => by simp⟩
  · rintro P₁ P₂ ⟨z₁, c₁, h1A, h1B⟩ ⟨z₂, c₂, h2A, h2B⟩
    refine ⟨z₁ + z₂, c₁ + c₂, fun x => ?_, fun x => ?_⟩
    · simp only [qder_add_A, LinearMap.add_apply, h1A x, h2A x, add_lie, add_smul]; abel
    · simp only [qder_add_B, LinearMap.add_apply, h1B x, h2B x, add_lie, mul_add, add_smul]; abel

private lemma doubleL_isCompl_doubleR (g : Type) [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g]
    (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra] (hrank : 2 ≤ Module.finrank ℂ H) :
    IsCompl (doubleL g : Submodule ℂ (LieDerivation ℂ (DoubleLie g) (DoubleLie g)))
      (doubleR g : Submodule ℂ (LieDerivation ℂ (DoubleLie g) (DoubleLie g))) := by
  constructor
  · rw [disjoint_iff, eq_bot_iff]
    intro D ⟨hDL, hDR⟩
    obtain ⟨z, rfl⟩ := hDL
    obtain ⟨c, φ, hEq⟩ := hDR
    have had : ∀ x : g, ⁅z, x⁆ = c • x := fun x => by
      have hx := congrArg (fun X : LieDerivation ℂ (DoubleLie g) (DoubleLie g) => (X ⟨x, 0⟩).fst) hEq
      simpa using hx
    obtain ⟨rfl, rfl⟩ := ad_eq_smul_id_imp_zero had
    rw [Submodule.mem_bot]
    ext a; apply DoubleLie.ext <;> simp
  · rw [codisjoint_iff, eq_top_iff]
    intro D _
    let A : g →ₗ[ℂ] g :=
      { toFun := fun x => (D ⟨x, 0⟩).fst
        map_add' := fun x₁ x₂ => by
          have h : (⟨x₁ + x₂, 0⟩ : DoubleLie g) = ⟨x₁, 0⟩ + ⟨x₂, 0⟩ := by
            apply DoubleLie.ext <;> simp
          rw [h, map_add, dl_add_fst]
        map_smul' := fun k x => by
          have h : (⟨k • x, 0⟩ : DoubleLie g) = k • ⟨x, 0⟩ := by
            apply DoubleLie.ext <;> simp
          rw [h, map_smul, dl_smul_fst]; rfl }
    let B : g →ₗ[ℂ] g :=
      { toFun := fun y => (D ⟨0, y⟩).snd
        map_add' := fun y₁ y₂ => by
          have h : (⟨0, y₁ + y₂⟩ : DoubleLie g) = ⟨0, y₁⟩ + ⟨0, y₂⟩ := by
            apply DoubleLie.ext <;> simp
          rw [h, map_add, dl_add_snd]
        map_smul' := fun k y => by
          have h : (⟨0, k • y⟩ : DoubleLie g) = k • ⟨0, y⟩ := by
            apply DoubleLie.ext <;> simp
          rw [h, map_smul, dl_smul_snd]; rfl }
    let φ : g →ₗ[ℂ] g :=
      { toFun := fun x => (D ⟨x, 0⟩).snd
        map_add' := fun x₁ x₂ => by
          have h : (⟨x₁ + x₂, 0⟩ : DoubleLie g) = ⟨x₁, 0⟩ + ⟨x₂, 0⟩ := by
            apply DoubleLie.ext <;> simp
          rw [h, map_add, dl_add_snd]
        map_smul' := fun k x => by
          have h : (⟨k • x, 0⟩ : DoubleLie g) = k • ⟨x, 0⟩ := by
            apply DoubleLie.ext <;> simp
          rw [h, map_smul, dl_smul_snd]; rfl }
    let Q : QDer g := ⟨A, B, fun x y => by
      have hbr' : (⟨0, ⁅x, y⁆⟩ : DoubleLie g) = ⁅(⟨x, 0⟩ : DoubleLie g), (⟨y, 0⟩ : DoubleLie g)⁆ := by
        apply DoubleLie.ext <;> simp
      change (D ⟨0, ⁅x, y⁆⟩).snd = ⁅(D ⟨x, 0⟩).fst, y⁆ + ⁅x, (D ⟨y, 0⟩).fst⁆
      rw [hbr', D.apply_lie_eq_add]
      simp [A, B]; abel⟩
    obtain ⟨z, c, hzA, hzB⟩ := qder_eq g H hrank Q
    have hD_eq : D = doubleDerL z + doubleDerR c φ := by
      ext a; apply DoubleLie.ext
      · have ha : a = ⟨a.fst, 0⟩ + ⟨0, a.snd⟩ := by apply DoubleLie.ext <;> simp
        conv_lhs => rw [ha, map_add, dl_add_fst, doubleLie_der_snd_fst_eq_zero D, add_zero]
        have hfst := hzA a.fst
        change (D ⟨a.fst, 0⟩).fst = ⁅z, a.fst⁆ + c • a.fst
        exact hfst
      · have ha : a = ⟨a.fst, 0⟩ + ⟨0, a.snd⟩ := by apply DoubleLie.ext <;> simp
        conv_lhs => rw [ha, map_add, dl_add_snd]
        have hsnd := hzB a.snd
        change (D ⟨a.fst, 0⟩).snd + B a.snd = ⁅z, a.snd⁆ + (φ a.fst + (2 * c) • a.snd)
        rw [hsnd]
        change φ a.fst + (⁅z, a.snd⁆ + (2 * c) • a.snd) = _
        abel
    rw [hD_eq]
    exact Submodule.add_mem_sup ⟨z, rfl⟩ ⟨c, φ, rfl⟩

private lemma doubleL_equiv (g : Type) [LieRing g] [LieAlgebra ℂ g]
    [LieAlgebra.IsSimple ℂ g] :
    Nonempty (g ≃ₗ⁅ℂ⁆ doubleL g) := by
  let ψ : g →ₗ⁅ℂ⁆ doubleL g :=
    { toFun := fun z => ⟨doubleDerL z, z, rfl⟩
      map_add' := fun z₁ z₂ => by
        apply Subtype.ext; ext a; apply DoubleLie.ext <;> simp [add_lie]
      map_smul' := fun c z => by
        apply Subtype.ext; ext a; apply DoubleLie.ext <;> simp [smul_lie]
      map_lie' := fun {z₁ z₂} => by
        apply Subtype.ext
        ext a; apply DoubleLie.ext
        · change ⁅⁅z₁, z₂⁆, a.fst⁆ = ⁅z₁, ⁅z₂, a.fst⁆⁆ - ⁅z₂, ⁅z₁, a.fst⁆⁆
          exact eq_sub_of_add_eq (leibniz_lie z₁ z₂ a.fst).symm
        · change ⁅⁅z₁, z₂⁆, a.snd⁆ = ⁅z₁, ⁅z₂, a.snd⁆⁆ - ⁅z₂, ⁅z₁, a.snd⁆⁆
          exact eq_sub_of_add_eq (leibniz_lie z₁ z₂ a.snd).symm }
  have hψ_inj : Function.Injective ψ := by
    rw [← LieHom.ker_eq_bot]
    rcases LieAlgebra.IsSimple.eq_bot_or_eq_top ψ.ker with hbot | htop
    · exact hbot
    · exfalso
      apply LieAlgebra.IsSimple.non_abelian (R := ℂ) (L := g)
      refine ⟨fun x y => ?_⟩
      have hx : ψ x = 0 := by rw [← LieHom.mem_ker, htop]; trivial
      have hx_val := congrArg (fun X : doubleL g => (X.1 ⟨y, 0⟩).fst) hx
      simpa [ψ] using hx_val
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨D, z, rfl⟩
    exact ⟨z, rfl⟩
  exact ⟨LieEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩⟩

lemma solve_rank_ge_two (g : Type) [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [LieAlgebra.IsSimple ℂ g] (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra]
    (hrank : 2 ≤ Module.finrank ℂ H) :
    ∃ (h : Type) (_ : LieRing h) (_ : LieAlgebra ℂ h),
      FiniteDimensional ℂ h ∧
      LieModule.lowerCentralSeries ℂ h h 2 = ⊥ ∧
      LieModule.lowerCentralSeries ℂ h h 1 ≠ ⊥ ∧
      ∃ L : LieSubalgebra ℂ (LieDerivation ℂ h h),
        IsCompl (L : Submodule ℂ (LieDerivation ℂ h h))
          (LieAlgebra.radical ℂ (LieDerivation ℂ h h) : Submodule ℂ (LieDerivation ℂ h h)) ∧
        Nonempty (g ≃ₗ⁅ℂ⁆ L) := by
  obtain ⟨eqv⟩ := doubleL_equiv g
  have hL_simple : LieAlgebra.IsSimple ℂ (doubleL g) := isSimple_of_lieEquiv eqv
  have hfin : FiniteDimensional ℂ (LieDerivation ℂ (DoubleLie g) (DoubleLie g)) :=
    finiteDimensional_lieDerivation (DoubleLie g)
  haveI := hfin
  have hcompl := doubleL_isCompl_doubleR g H hrank
  have hrad : doubleR g = LieAlgebra.radical ℂ (LieDerivation ℂ (DoubleLie g) (DoubleLie g)) :=
    radical_eq_of_isCompl_simple (LieDerivation ℂ (DoubleLie g) (DoubleLie g))
      (doubleR g) (doubleR_solvable g) (doubleL g) hL_simple hcompl
  refine ⟨DoubleLie g, inferInstance, inferInstance, inferInstance, doubleLie_lcs_two g,
    doubleLie_lcs_one_ne_bot g, doubleL g, ?_, ⟨eqv⟩⟩
  rw [← hrad]
  exact hcompl

end RankGeTwoCase

end OMA.P_mo_514746

theorem OMA.solution : type_of% @OMA.S_mo_514746.main := by
  intro g _ _ _ _
  obtain ⟨xH, hH⟩ := LieAlgebra.exists_isCartanSubalgebra_engel ℂ g
  let H := LieSubalgebra.engel ℂ xH
  haveI : H.IsCartanSubalgebra := hH
  have hpos := OMA.P_mo_514746.rank_cartan_pos g H
  by_cases hr : Module.finrank ℂ H = 1
  · exact OMA.P_mo_514746.solve_rank_one g H hr
  · exact OMA.P_mo_514746.solve_rank_ge_two g H (by omega)
