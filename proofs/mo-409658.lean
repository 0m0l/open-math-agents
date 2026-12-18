import OMAStatements.S_mo_409658

-- Credit: @deepqntm

open Filter Set
open scoped Topology Uniformity

open OMA.S_mo_409658

noncomputable section

private abbrev Color := ZMod 2 × ZMod 2
private abbrev Angle := AddCircle (1 : ℝ)
private def Loop := Color × Angle × Angle

local instance : UniformSpace (ZMod 2) := ⊥
local instance : UniformSpace Loop := inferInstanceAs (UniformSpace (Color × Angle × Angle))
local instance : CompactSpace Loop := inferInstanceAs (CompactSpace (Color × Angle × Angle))
local instance : T2Space Loop := inferInstanceAs (T2Space (Color × Angle × Angle))
local instance : MeasurableSpace Loop := borel Loop
local instance : BorelSpace Loop := ⟨rfl⟩
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

private def red : Color := (1, 0)
private def green : Color := (0, 1)
private def blue : Color := (1, 1)

/-- For three distinct nonzero colors, select the circle coordinate
of red from the triple with coordinates u, v, and -u-v. -/
private def twist (a b : Color) (u v : Angle) : Angle :=
  if a = 0 ∨ b = 0 ∨ a = b then 0
  else (if a = red then u else 0) + (if b = red then v else 0) +
    (if a + b = red then -(u + v) else 0)

private theorem color_cancel (a b : Color) : a + (a + b) = b := by
  have ha : a + a = 0 := by
    apply Prod.ext <;> change _ + _ = (0 : ZMod 2) <;>
      rw [← two_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rw [← add_assoc, ha, zero_add]

private theorem twist_comm (a b : Color) (u v : Angle) : twist a b u v = twist b a v u := by
  have h : (a = 0 ∨ b = 0 ∨ a = b) ↔ (b = 0 ∨ a = 0 ∨ b = a) := by
    simp only [eq_comm (a := b) (b := a)]
    tauto
  simp only [twist, ← h, add_comm b a, add_comm v u]
  split_ifs <;> abel

private theorem twist_inverse (a b : Color) (u v : Angle) :
    twist a (a + b) (-u) (u + v) = -twist a b u v := by
  have hzero : a + b = 0 ↔ a = b := by
    constructor
    · intro h
      simpa only [h, add_zero] using color_cancel a b
    · rintro rfl
      simpa only [add_zero] using color_cancel a 0
  have hsame : a = a + b ↔ b = 0 := by
    constructor
    · intro he
      exact (add_left_cancel ((add_zero a).trans he)).symm
    · rintro rfl
      simp
  have hbad : (a = 0 ∨ a + b = 0 ∨ a = a + b) ↔ (a = 0 ∨ b = 0 ∨ a = b) := by
    rw [hzero, hsame]
    tauto
  simp only [twist, hbad, color_cancel]
  split_ifs <;> abel

private def product (x y : Loop) : Loop :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2 + twist x.1 y.1 x.2.1 y.2.1)

private def inverse (x : Loop) : Loop := (x.1, -x.2.1, -x.2.2)

private theorem product_comm (x y : Loop) : product x y = product y x := by
  refine Prod.ext (add_comm _ _) (Prod.ext (add_comm _ _) ?_)
  change x.2.2 + y.2.2 + twist x.1 y.1 x.2.1 y.2.1 =
    y.2.2 + x.2.2 + twist y.1 x.1 y.2.1 x.2.1
  rw [twist_comm x.1 y.1, add_comm x.2.2 y.2.2]

private theorem inverse_product (x y : Loop) : product (inverse x) (product x y) = y := by
  refine Prod.ext (color_cancel _ _) (Prod.ext (neg_add_cancel_left _ _) ?_)
  change -x.2.2 + (x.2.2 + y.2.2 + twist x.1 y.1 x.2.1 y.2.1) +
    twist x.1 (x.1 + y.1) (-x.2.1) (x.2.1 + y.2.1) = y.2.2
  rw [twist_inverse]
  abel

local instance : IPLoop Loop where
  one := (0, 0, 0)
  mul := product
  inv := inverse
  one_mul x := by
    change (0 + x.1, 0 + x.2.1, 0 + x.2.2 + twist 0 x.1 0 x.2.1) = x
    simp [twist]
    rfl
  mul_one x := by
    change (x.1 + 0, x.2.1 + 0, x.2.2 + 0 + twist x.1 0 x.2.1 0) = x
    simp [twist]
    rfl
  mul_inv_cancel_left := inverse_product
  mul_inv_cancel_right x y := by
    change product (product x y) (inverse y) = x
    rw [product_comm (product x y), product_comm x y]
    exact inverse_product y x

private theorem continuous_if_color {X : Type} [TopologicalSpace X]
    {c : X → Color × Color} (hc : Continuous c) (p : Color × Color → Prop)
    [DecidablePred p] {f g : X → Angle} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => if p (c x) then f x else g x) := by
  apply hf.if _ hg
  have h := (isClopen_discrete {z : Color × Color | p z}).preimage hc
  have he : frontier {x : X | p (c x)} = ∅ := h.frontier_eq
  rw [he]
  simp

local instance : ContinuousMul Loop where
  continuous_mul := by
    let c : Loop × Loop → Color × Color := fun p => (p.1.1, p.2.1)
    let u : Loop × Loop → Angle := fun p => p.1.2.1
    let v : Loop × Loop → Angle := fun p => p.2.2.1
    have hc : Continuous c := by dsimp [c]; fun_prop
    have hu : Continuous u := by dsimp [u]; fun_prop
    have hv : Continuous v := by dsimp [v]; fun_prop
    have ht : Continuous (fun p => twist (c p).1 (c p).2 (u p) (v p)) := by
      unfold twist
      apply continuous_if_color hc (fun z => z.1 = 0 ∨ z.2 = 0 ∨ z.1 = z.2) continuous_const
      apply Continuous.add
      · exact (continuous_if_color hc (fun z => z.1 = red) hu continuous_const).add
          (continuous_if_color hc (fun z => z.2 = red) hv continuous_const)
      · exact continuous_if_color hc (fun z => z.1 + z.2 = red) (hu.add hv).neg continuous_const
    have hcolor : Continuous (fun p => (c p).1 + (c p).2) := hc.fst.add hc.snd
    have hcenter : Continuous (fun p : Loop × Loop => p.1.2.2 + p.2.2.2) := by fun_prop
    change Continuous (fun p : Loop × Loop => product p.1 p.2)
    exact hcolor.prodMk ((hu.add hv).prodMk (hcenter.add ht))

local instance : ContinuousInv Loop where
  continuous_inv := by
    change Continuous (fun x : Loop => inverse x)
    unfold inverse
    fun_prop

private def coloredOrigin (c : Color) : Loop := (c, 0, 0)

private def planePoint (u v : Angle) : Loop := (0, u, v)

private def shear (x : Loop) : Loop :=
  coloredOrigin blue * (coloredOrigin green * (coloredOrigin red * x))

private theorem shear_apply (u v : Angle) :
    shear (planePoint u v) = planePoint u (v + u) := by
  change product (blue, 0, 0) (product (green, 0, 0) (product (red, 0, 0) (0, u, v))) =
    (0, u, v + u)
  have hA : product (red, 0, 0) (0, u, v) = (red, u, v) := by
    simp [product, twist]
    rfl
  have hB : product (green, 0, 0) (red, u, v) = (blue, u, v + u) := by
    have hsum : green + red = blue := by decide
    simp [product, twist, hsum, show green ≠ 0 by decide, show red ≠ 0 by decide,
      show green ≠ red by decide, show blue ≠ red by decide]
    rfl
  have hC : product (blue, 0, 0) (blue, u, v + u) = (0, u, v + u) := by
    simp [product, twist, show blue + blue = 0 by decide]
    rfl
  rw [hA, hB, hC]

private theorem shear_iterate (n : ℕ) (u v : Angle) :
    (shear^[n]) (planePoint u v) = planePoint u (v + n • u) := by
  induction n with
  | zero => simp only [Function.iterate_zero_apply, zero_nsmul, add_zero]
  | succ n ih => rw [Function.iterate_succ_apply', ih, shear_apply, succ_nsmul, add_assoc]

private def halfTurn : Angle := ((1 / 2 : ℝ) : Angle)

private def smallAngle (n : ℕ) : Angle :=
  (((1 / 2 : ℝ) * (1 / ((n : ℝ) + 1))) : Angle)

private theorem smallAngle_nsmul (n : ℕ) : (n + 1) • smallAngle n = halfTurn := by
  rw [smallAngle, halfTurn, ← AddCircle.coe_nsmul]
  apply congrArg (fun r : ℝ => (r : Angle))
  rw [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  field_simp

private theorem smallAngle_tendsto : Tendsto smallAngle atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2 : ℝ)
  have hcoe : Continuous (fun r : ℝ => (r : Angle)) := AddCircle.continuous_mk' 1
  have ht := (hcoe.tendsto 0).comp h
  change Tendsto smallAngle atTop (𝓝 ((0 : ℝ) : Angle)) at ht
  rwa [AddCircle.coe_zero] at ht

/-- Left translations generate iterates that separate pairs converging to the diagonal. -/
private theorem no_left_invariant_basis : ¬ HasLeftInvariantUniformity Loop := by
  intro h
  have hhalf : halfTurn ≠ 0 := by
    intro hz
    have hmem : (1 / 2 : ℝ) ∈ Ico 0 1 := by norm_num
    have hh := (AddCircle.coe_eq_zero_iff_of_mem_Ico hmem).mp hz
    norm_num at hh
  let U : SetRel Loop Loop := {p | dist p.1.2.2 p.2.2.2 < dist 0 halfTurn}
  have hc : UniformContinuous (fun x : Loop => x.2.2) :=
    uniformContinuous_snd.comp uniformContinuous_snd
  have hU : U ∈ 𝓤 Loop :=
    uniformContinuous_def.mp hc _ (Metric.dist_mem_uniformity (dist_pos.mpr hhalf.symm))
  obtain ⟨E, hE, hsub, hleft⟩ := h U hU
  have hinv {x y : Loop} (hxy : (x, y) ∈ E) (n : ℕ) :
      ((shear^[n]) x, (shear^[n]) y) ∈ E := by
    induction n with
    | zero => exact hxy
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      simpa only [shear] using hleft (coloredOrigin blue) _ _
        (hleft (coloredOrigin green) _ _ (hleft (coloredOrigin red) _ _ ih))
  let p := planePoint 0 0
  let q (n : ℕ) := planePoint (smallAngle n) 0
  have hq : Tendsto q atTop (𝓝 p) :=
    tendsto_const_nhds.prodMk_nhds (smallAngle_tendsto.prodMk_nhds tendsto_const_nhds)
  obtain ⟨n, hn⟩ := (hq.eventually (mem_nhds_left p hE)).exists
  have bad := hsub (hinv hn (n + 1))
  change ((shear^[n + 1]) (planePoint 0 0), (shear^[n + 1]) (planePoint (smallAngle n) 0)) ∈ U at bad
  rw [shear_iterate, shear_iterate] at bad
  change dist (0 + (n + 1) • (0 : Angle)) (0 + (n + 1) • smallAngle n) <
    dist 0 halfTurn at bad
  simp only [nsmul_zero, add_zero, zero_add, smallAngle_nsmul, lt_self_iff_false] at bad

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_409658.main) := by
  intro h
  exact no_left_invariant_basis (h (L := Loop)).1

end
