import OMAStatements.S_mo_257665

-- Credit: @bigdegenenergy.
namespace OMA.R_mo_257665_R2

open OMA.S_mo_257665 (Sphere WhiteheadProductsVanish HasSplitPostnikovTower mapLoop)
open scoped Topology Quaternion unitInterval

/-- All Whitehead products on the unit three-sphere vanish. -/
def H1 : Prop := WhiteheadProductsVanish (Sphere 3)

/-- The based cube presentation: the map is onto, with exactly the boundary
identified to one point. Compactness and Hausdorffness give the quotient topology. -/
def H2 : Prop :=
  ∃ (x : Sphere 3) (r : C(I^(Fin 3), Sphere 3)), Function.Surjective r ∧
    (∀ u, r u = x ↔ u ∈ Cube.boundary (Fin 3)) ∧
    (∀ u v, r u = r v → u = v ∨ (u ∈ Cube.boundary (Fin 3) ∧ v ∈ Cube.boundary (Fin 3)))

/-- The fourth homotopy group is nontrivial, in particular at the collapsed point. -/
def H3 : Prop := ∀ x : Sphere 3, ¬ Subsingleton (HomotopyGroup.Pi 4 (Sphere 3) x)

theorem whitehead_on_three_sphere : H1 := by
  intro p q a b f g hab
  let e := Quaternion.linearIsometryEquivTuple
  let F := fun u => e.symm (f u).val
  let G := fun v => e.symm (g v).val
  let c := F a
  have hF (u) : ‖F u‖ = 1 := by
    exact (e.symm.norm_map _).trans (mem_sphere_zero_iff_norm.mp (f u).property)
  have hG (v) : ‖G v‖ = 1 := by
    exact (e.symm.norm_map _).trans (mem_sphere_zero_iff_norm.mp (g v).property)
  have hc : ‖c‖ = 1 := hF a
  have hc0 : c ≠ 0 := by
    intro h
    simp [h] at hc
  have hcb : G b = c := congrArg (fun z : Sphere 3 => e.symm z.val) hab.symm
  have cF : Continuous F := e.symm.continuous.comp (continuous_subtype_val.comp f.continuous)
  have cG : Continuous G := e.symm.continuous.comp (continuous_subtype_val.comp g.continuous)
  let h : C(Sphere (p + 1) × Sphere (q + 1), Sphere 3) :=
    ⟨fun z => ⟨e (F z.1 * c⁻¹ * G z.2), mem_sphere_zero_iff_norm.mpr (by
      rw [e.norm_map, norm_mul, norm_mul, norm_inv, hF, hG, hc, inv_one, mul_one, mul_one])⟩,
      (e.continuous.comp (((cF.comp continuous_fst).mul continuous_const).mul
        (cG.comp continuous_snd))).subtype_mk _⟩
  refine ⟨h, ?_, ?_⟩
  · intro u
    apply Subtype.ext
    change e (F u * c⁻¹ * G b) = (f u).val
    rw [hcb, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
    exact e.apply_symm_apply _
  · intro v
    apply Subtype.ext
    change e (c * c⁻¹ * G v) = (g v).val
    rw [mul_inv_cancel₀ hc0, one_mul]
    exact e.apply_symm_apply _

/-- Nullhomotopies of maps out of the cube descend if they fix the boundary. -/
private theorem null_from_cube {X Y : Type} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] {x : X} (r : C(I^(Fin 3), X))
    (hr : Function.Surjective r) (hx : ∀ u, r u = x ↔ u ∈ Cube.boundary (Fin 3))
    (hfib : ∀ u v, r u = r v → u = v ∨ (u ∈ Cube.boundary (Fin 3) ∧ v ∈ Cube.boundary (Fin 3)))
    (g : C(X, Y)) (hs : Subsingleton (HomotopyGroup.Pi 3 Y (g x))) :
    g.HomotopicRel (ContinuousMap.const X (g x)) {x} := by
  let p : GenLoop (Fin 3) Y (g x) := ⟨g.comp r, fun u hu => congrArg g ((hx u).2 hu)⟩
  have he : (Quotient.mk _ p : HomotopyGroup.Pi 3 Y (g x)) = Quotient.mk _ GenLoop.const :=
    hs.elim _ _
  obtain ⟨H⟩ : GenLoop.Homotopic p GenLoop.const := Quotient.exact he
  let R : C(I × I^(Fin 3), I × X) := (ContinuousMap.id I).prodMap r
  have hRsurj : Function.Surjective R := fun ⟨t, y⟩ => by
    obtain ⟨u, hu⟩ := hr y
    exact ⟨(t,u), by change (t, r u) = (t, y); rw [hu]⟩
  have hR : Topology.IsQuotientMap R :=
    Topology.IsQuotientMap.of_surjective_continuous hRsurj R.continuous
  let A : C(I × I^(Fin 3), Y) := ⟨H, H.continuous⟩
  have hA : Function.FactorsThrough A R := by
    intro a b hab
    rcases a with ⟨s,u⟩
    rcases b with ⟨t,v⟩
    change (s, r u) = (t, r v) at hab
    have ht : s = t := congrArg Prod.fst hab
    subst t
    rcases hfib u v (congrArg Prod.snd hab) with huv | ⟨hu, hv⟩
    · subst v
      rfl
    · exact (H.eq_snd s hu).trans (H.eq_snd s hv).symm
  let B := hR.lift A hA
  have hB (t : I) (u : I^(Fin 3)) : B (t, r u) = H (t, u) :=
    DFunLike.congr_fun (hR.lift_comp A hA) (t, u)
  refine ⟨{ toHomotopy := { toContinuousMap := B, map_zero_left := ?_, map_one_left := ?_ },
             prop' := ?_ }⟩
  · intro y
    obtain ⟨u, rfl⟩ := hr y
    exact (hB 0 u).trans (H.apply_zero u)
  · intro y
    obtain ⟨u, rfl⟩ := hr y
    exact (hB 1 u).trans (H.apply_one u)
  · intro t y hy
    have hy' : y = x := hy
    obtain ⟨u, rfl⟩ := hr y
    exact (hB t u).trans (H.eq_fst t ((hx u).1 hy'))

/-- Coordinatewise nullhomotopies combine in the product topology. -/
private theorem product_null {K : ℕ → TopCat.{0}} {y : ∀ i, K i}
    (p : GenLoop (Fin 4) (∀ i, K i) y)
    (hp : ∀ i, GenLoop.Homotopic
      (mapLoop (ContinuousMap.eval i) p) GenLoop.const) :
    GenLoop.Homotopic p GenLoop.const := by
  classical
  let H := fun i => Classical.choice (hp i)
  refine ⟨{ toHomotopy := {
    toContinuousMap := ⟨fun z i => H i z, continuous_pi fun i => (H i).continuous⟩
    map_zero_left := ?_
    map_one_left := ?_ }, prop' := ?_ }⟩
  · intro u
    funext i
    exact (H i).apply_zero u
  · intro u
    funext i
    exact (H i).apply_one u
  · intro t u hu
    funext i
    exact (H i).eq_fst t hu

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_257665.main := by
  intro h1 h2 h3
  refine ⟨h1, ?_⟩
  rintro ⟨K, hK, f, hf⟩
  obtain ⟨x, r, hr, hx, hfib⟩ := h2
  obtain ⟨e, he⟩ := hf x 4
  have hkill (p : GenLoop (Fin 4) (Sphere 3) x) :
      e (Quotient.mk _ p) = Quotient.mk _ GenLoop.const := by
    rw [he]
    apply Quotient.sound
    apply product_null
    intro i
    let g : C(Sphere 3, K i) := (ContinuousMap.eval i).comp f
    let gp : GenLoop (Fin 4) (K i) (g x) := mapLoop g p
    change GenLoop.Homotopic gp GenLoop.const
    by_cases hi : 3 = i + 1
    · have hq : (Quotient.mk _ gp : HomotopyGroup.Pi 4 (K i) (g x)) =
          Quotient.mk _ GenLoop.const := ((hK i).2 (g x) 4 (by omega)).elim _ _
      exact Quotient.exact hq
    · obtain ⟨H⟩ := null_from_cube r hr hx hfib g ((hK i).2 (g x) 3 hi)
      refine ⟨{ toHomotopy := {
        toContinuousMap := (⟨H, H.continuous⟩ : C(I × Sphere 3, K i)).comp
          ((ContinuousMap.id I).prodMap p.val)
        map_zero_left := fun u => H.apply_zero (p u)
        map_one_left := fun u => H.apply_one (p u) }, prop' := ?_ }⟩
      intro t u hu
      exact H.eq_fst t (Set.mem_singleton_iff.mpr (p.property u hu))
  apply h3 x
  constructor
  intro a b
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b => exact e.injective ((hkill a).trans (hkill b).symm)

end OMA.R_mo_257665_R2
