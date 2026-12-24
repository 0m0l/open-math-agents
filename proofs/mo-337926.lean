import OMAStatements.S_mo_337926

open OMA.S_mo_337926

namespace SimpleLines

universe u
variable {G : Type u} [Group G]

private theorem cancel {ω : Associator G} {n : ℕ} (M : ModuleData G ω n)
    (g : G) (f : Fin n → ℂ) (i : Fin n) :
    diagonal M g f i = f (M.action g⁻¹ i) := by
  unfold diagonal
  rw [mul_right_comm, Units.inv_mul, one_mul]

private theorem coordinates {V : Type u} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : Realized (untwisted G) ρ ↔ PermutedBasis ρ := by
  constructor
  · rintro ⟨n, M, e, h⟩
    let b := Module.Basis.ofEquivFun e
    have hb (i j : Fin n) : e (b i) j = if i = j then 1 else 0 := by
      simpa only [b, Module.Basis.equivFun_ofEquivFun] using b.equivFun_self i j
    refine ⟨n, b, M.action, fun g i => e.injective ?_⟩
    funext j
    rw [h, cancel, hb, hb, map_inv]
    exact if_congr (Equiv.eq_symm_apply (M.action g)) rfl rfl
  · rintro ⟨n, b, p, hp⟩
    let M : ModuleData G (untwisted G) n :=
      { action := p
        compare := fun _ _ _ => 1
        one_left := by intros; rfl
        one_right := by intros; rfl
        pentagon := by simp [untwisted] }
    refine ⟨n, M, b.equivFun, ?_⟩
    intro g v i
    rw [cancel]
    let c (j : Fin n) := (LinearMap.proj j : (Fin n → ℂ) →ₗ[ℂ] ℂ).comp b.equivFun.toLinearMap
    have H : (c i).comp (ρ g) = c (p g⁻¹ i) := by
      apply b.ext
      intro j
      change b.equivFun (ρ g (b j)) i = b.equivFun (b j) (p g⁻¹ i)
      rw [hp, b.equivFun_self, b.equivFun_self, map_inv]
      exact if_congr (Equiv.eq_symm_apply (p g)).symm rfl rfl
    exact DFunLike.congr_fun H v

-- Right translation on functions of sum zero has no nonzero fixed vector.
private theorem obstruction [Finite G]
    (h : ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V), Realized (untwisted G) ρ) : Subsingleton G := by
  classical
  let := Fintype.ofFinite G
  let W : Submodule ℂ (G → ℂ) :=
    { carrier := {f | ∑ x, f x = 0}
      zero_mem' := by simp
      add_mem' := by
        intro f g hf hg
        change ∑ x, (f x + g x) = 0
        rw [Finset.sum_add_distrib, show ∑ x, f x = 0 from hf, show ∑ x, g x = 0 from hg, add_zero]
      smul_mem' := by
        intro z f hf
        change ∑ x, z * f x = 0
        rw [← Finset.mul_sum, show ∑ x, f x = 0 from hf, mul_zero] }
  let ρ : Representation ℂ G W :=
    { toFun := fun g =>
        { toFun := fun f => ⟨fun x => f.val (x * g), (Equiv.sum_comp (Equiv.mulRight g) f.val).trans
            (show ∑ x, f.val x = 0 from f.property)⟩
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      map_one' := by
        apply LinearMap.ext
        intro f
        exact Subtype.ext (funext fun x => congrArg f.val (mul_one x))
      map_mul' := by
        intro g k
        apply LinearMap.ext
        intro f
        exact Subtype.ext (funext fun x => congrArg f.val (mul_assoc x g k).symm) }
  obtain ⟨n, M, e, he⟩ := h W ρ
  let v := e.symm (fun _ => 1)
  have ev : e v = fun _ => 1 := e.apply_symm_apply _
  have hv (g : G) : ρ g v = v := by
    apply e.injective
    funext i
    rw [he, cancel, ev]
  have hc (g : G) : v.val g = v.val 1 := by
    have hh : v.val (1 * g) = v.val 1 := congrArg (fun w : W => w.val 1) (hv g)
    rwa [one_mul] at hh
  have hz : ∑ x, v.val x = 0 := v.property
  simp [hc, nsmul_eq_mul] at hz
  have vz : v = 0 := Subtype.ext (funext fun x => (hc x).trans hz)
  have empty (i : Fin n) : False := by
    rw [vz, map_zero] at ev
    exact zero_ne_one (congrFun ev i : (0 : ℂ) = 1)
  constructor
  intro a b
  by_contra hab
  let w : W := ⟨fun x => (if x = a then 1 else 0) - (if x = b then 1 else 0),
    by change ∑ x : G, ((if x = a then (1 : ℂ) else 0) - (if x = b then 1 else 0)) = 0
       simp [Finset.sum_sub_distrib]⟩
  have hw : w = 0 := e.injective (funext fun i => (empty i).elim)
  have hh : w.val a = 0 := congrArg (fun z : W => z.val a) hw
  simp [w, hab] at hh

private noncomputable def phase : ℂˣ →* Circle where
  toFun z := ⟨(z : ℂ) / (‖(z : ℂ)‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by simp)⟩
  map_one' := by apply Circle.ext; simp
  map_mul' := by
    intro x y
    apply Circle.ext
    change ((x * y : ℂˣ) : ℂ) / (‖((x * y : ℂˣ) : ℂ)‖ : ℂ) =
      ((x : ℂ) / (‖(x : ℂ)‖ : ℂ)) * ((y : ℂ) / (‖(y : ℂ)‖ : ℂ))
    rw [Units.val_mul, norm_mul, Complex.ofReal_mul, div_mul_div_comm]

private theorem rankOne (ω : Associator G) :
    Nonempty (ModuleData G ω 1) ↔ IsCoboundary ω := by
  constructor
  · rintro ⟨M⟩
    refine ⟨fun g h => phase (M.compare g h 0), by simp [M.one_left], by simp [M.one_right], ?_⟩
    intro g h k
    have hp (z : Circle) : phase (Circle.toUnits z) = z := by
      apply Circle.ext
      change (z : ℂ) / (‖(z : ℂ)‖ : ℂ) = (z : ℂ)
      rw [Circle.norm_coe, Complex.ofReal_one, div_one]
    have H := congrArg phase (M.pentagon g h k 0)
    rw [Subsingleton.elim (M.action k 0) 0] at H
    simpa only [map_mul, hp] using H
  · rintro ⟨c, hl, hr, hc⟩
    exact ⟨{ action := 1
             compare := fun g h _ => Circle.toUnits (c g h)
             one_left := by simp [hl]
             one_right := by simp [hr]
             pentagon := by
               intro g h k _
               simpa only [map_mul] using congrArg Circle.toUnits (hc g h k) }⟩

end SimpleLines

open SimpleLines

theorem OMA.solution : type_of% @OMA.S_mo_337926.main := by
  intro G _ _
  refine ⟨fun _ _ _ _ ρ => coordinates ρ, ⟨obstruction, ?_⟩, fun ω => ⟨rankOne ω, fun _ => cancel⟩⟩
  intro h V _ _ _ ρ
  apply (coordinates ρ).mpr
  refine ⟨_, Module.finBasis ℂ V, 1, ?_⟩
  intro g i
  rw [Subsingleton.elim g 1, map_one]
  rfl
