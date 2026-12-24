import OMAStatements.S_mo_330388

open Topology Set

namespace PMC

universe u v w

/-- conjugation family, extended by one for nonpositive parameter -/
noncomputable def hc {K : Type w} [Group K] (q : Multiplicative ℚ →* K) (w : ℝ → K) (t : ℝ) (x : ℚ) : K :=
  open Classical in if t ≤ 0 then 1 else w t * q (Multiplicative.ofAdd x) * (w t)⁻¹

/-- The relations: a group with a rational subgroup, two families of conjugators and a disc. -/
structure Good {K : Type w} [Group K] [TopologicalSpace K] (q : Multiplicative ℚ →* K)
    (w v : ℝ → K) (b : ℝ → ℝ → K) : Prop where
  w_one : ∀ t, 1 ≤ t → w t = 1
  v_one : ∀ t, 1 ≤ t → v t = 1
  b_left : ∀ s y, s ≤ 0 → b s y = 1
  b_bot : ∀ s y, y ≤ 0 → b s y = 1
  b_top : ∀ s y, 0 < s → 1 ≤ y → b s y = v s * q (Multiplicative.ofAdd 1) * (v s)⁻¹
  b_right : ∀ s y, 1 ≤ s → 0 < y → b s y = w y * q (Multiplicative.ofAdd 1) * (w y)⁻¹
  cont_w : ContinuousOn w (Ioi 0)
  cont_v : ContinuousOn v (Ioi 0)
  cont_b : Continuous fun p : ℝ × ℝ => b p.1 p.2
  cont_h : Continuous fun p : ℝ × ℚ => hc q w p.1 p.2

abbrev Gen := (Ioo (0:ℝ) 1 ⊕ Ioo (0:ℝ) 1) ⊕ (Ioo (0:ℝ) 1 × Ioo (0:ℝ) 1)

/-- the group -/
abbrev G : Type u := Monoid.Coprod (Multiplicative ℚ) (FreeGroup (ULift.{u} Gen))

noncomputable def gx (x : Gen) : G.{u} := Monoid.Coprod.inr (FreeGroup.of (ULift.up x))

noncomputable def gq : Multiplicative ℚ →* G.{u} := Monoid.Coprod.inl

noncomputable def gw (t : ℝ) : G.{u} :=
  open Classical in if h : t ∈ Ioo (0:ℝ) 1 then gx (Sum.inl (Sum.inl ⟨t, h⟩)) else 1

noncomputable def gv (t : ℝ) : G.{u} :=
  open Classical in if h : t ∈ Ioo (0:ℝ) 1 then gx (Sum.inl (Sum.inr ⟨t, h⟩)) else 1

noncomputable def gb (s y : ℝ) : G.{u} :=
  open Classical in
  if s ≤ 0 ∨ y ≤ 0 then 1 else
  if 1 ≤ y then gv s * gq (Multiplicative.ofAdd 1) * (gv s)⁻¹ else
  if 1 ≤ s then gw y * gq (Multiplicative.ofAdd 1) * (gw y)⁻¹ else
  if h : s ∈ Ioo (0:ℝ) 1 ∧ y ∈ Ioo (0:ℝ) 1 then gx (Sum.inr (⟨s, h.1⟩, ⟨y, h.2⟩)) else 1

/-- the finest group topology satisfying the relations -/
noncomputable instance topG : TopologicalSpace G.{u} :=
  sInf {t : TopologicalSpace G.{u} | @IsTopologicalGroup G.{u} t _ ∧ @Good G.{u} _ t gq gw gv gb}

instance topGroupG : IsTopologicalGroup G.{u} :=
  topologicalGroup_sInf fun _ ht => ht.1

theorem gw_one (t : ℝ) (h : 1 ≤ t) : gw.{u} t = 1 := by
  simp [gw, not_lt.mpr h]

theorem gv_one (t : ℝ) (h : 1 ≤ t) : gv.{u} t = 1 := by
  simp [gv, not_lt.mpr h]

theorem gb_left (s y : ℝ) (h : s ≤ 0) : gb.{u} s y = 1 := by simp [gb, h]

theorem gb_bot (s y : ℝ) (h : y ≤ 0) : gb.{u} s y = 1 := by simp [gb, h]

theorem gb_top (s y : ℝ) (h : 0 < s) (h' : 1 ≤ y) :
    gb.{u} s y = gv s * gq (Multiplicative.ofAdd 1) * (gv s)⁻¹ := by
  have : ¬ (s ≤ 0 ∨ y ≤ 0) := by rintro (h1 | h1) <;> linarith
  simp only [gb, if_neg this, if_pos h']

theorem gb_right (s y : ℝ) (h : 1 ≤ s) (h' : 0 < y) :
    gb.{u} s y = gw y * gq (Multiplicative.ofAdd 1) * (gw y)⁻¹ := by
  have : ¬ (s ≤ 0 ∨ y ≤ 0) := by rintro (h1 | h1) <;> linarith
  by_cases h2 : 1 ≤ y
  · simp only [gb, if_neg this, if_pos h2, gv_one s h, gw_one y h2]
  · simp only [gb, if_neg this, if_neg h2, if_pos h]

theorem goodG : Good gq.{u} gw gv gb where
  w_one := gw_one
  v_one := gv_one
  b_left := gb_left
  b_bot := gb_bot
  b_top := gb_top
  b_right := gb_right
  cont_w := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_sInf_rng.2 fun t ht => by
      letI := t
      exact continuousOn_iff_continuous_domRestrict.1 ht.2.cont_w
  cont_v := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_sInf_rng.2 fun t ht => by
      letI := t
      exact continuousOn_iff_continuous_domRestrict.1 ht.2.cont_v
  cont_b := continuous_sInf_rng.2 fun t ht => ht.2.cont_b
  cont_h := continuous_sInf_rng.2 fun t ht => ht.2.cont_h

/-- the homomorphism with prescribed values -/
noncomputable def mk {K : Type w} [Group K] (q : Multiplicative ℚ →* K) (w v : ℝ → K) (b : ℝ → ℝ → K) :
    G.{u} →* K :=
  Monoid.Coprod.lift q (FreeGroup.lift fun x : ULift.{u} Gen =>
    match x.down with
    | Sum.inl (Sum.inl t) => w t
    | Sum.inl (Sum.inr t) => v t
    | Sum.inr p => b p.1 p.2)

section
variable {K : Type w} [Group K] (q : Multiplicative ℚ →* K) (w v : ℝ → K) (b : ℝ → ℝ → K)

theorem mk_gq (x : Multiplicative ℚ) : mk.{u} q w v b (gq x) = q x := by
  simp [mk, gq]

theorem mk_gw' (t : ℝ) (h : t ∈ Ioo (0:ℝ) 1) : mk.{u} q w v b (gw t) = w t := by
  simp only [mk, gw, dif_pos h, gx, Monoid.Coprod.lift_apply_inr, FreeGroup.lift_apply_of]

theorem mk_gv' (t : ℝ) (h : t ∈ Ioo (0:ℝ) 1) : mk.{u} q w v b (gv t) = v t := by
  simp only [mk, gv, dif_pos h, gx, Monoid.Coprod.lift_apply_inr, FreeGroup.lift_apply_of]

theorem mk_gb' (s y : ℝ) (h : s ∈ Ioo (0:ℝ) 1) (h' : y ∈ Ioo (0:ℝ) 1) :
    mk.{u} q w v b (gb s y) = b s y := by
  have h1 : ¬ (s ≤ 0 ∨ y ≤ 0) := by rintro (h1 | h1) <;> linarith [h.1, h'.1]
  have h2 : ¬ (1 ≤ y) := not_le.2 h'.2
  have h3 : ¬ (1 ≤ s) := not_le.2 h.2
  simp only [gb, if_neg h1, if_neg h2, if_neg h3, dif_pos (And.intro h h'), mk, gx,
    Monoid.Coprod.lift_apply_inr, FreeGroup.lift_apply_of]
end

section
variable {K : Type w} [Group K] [TopologicalSpace K] {q : Multiplicative ℚ →* K}
  {w v : ℝ → K} {b : ℝ → ℝ → K}

theorem mk_gw (H : Good q w v b) (t : ℝ) (h : 0 < t) : mk.{u} q w v b (gw t) = w t := by
  by_cases h1 : 1 ≤ t
  · rw [gw_one t h1, H.w_one t h1, map_one]
  · exact mk_gw' q w v b t ⟨h, not_le.1 h1⟩

theorem mk_gv (H : Good q w v b) (t : ℝ) (h : 0 < t) : mk.{u} q w v b (gv t) = v t := by
  by_cases h1 : 1 ≤ t
  · rw [gv_one t h1, H.v_one t h1, map_one]
  · exact mk_gv' q w v b t ⟨h, not_le.1 h1⟩

theorem mk_gb (H : Good q w v b) (s y : ℝ) : mk.{u} q w v b (gb s y) = b s y := by
  by_cases h1 : s ≤ 0
  · rw [gb_left s y h1, H.b_left s y h1, map_one]
  by_cases h2 : y ≤ 0
  · rw [gb_bot s y h2, H.b_bot s y h2, map_one]
  rw [not_le] at h1 h2
  by_cases h3 : 1 ≤ y
  · rw [gb_top s y h1 h3, H.b_top s y h1 h3, map_mul, map_mul, map_inv, mk_gq, mk_gv H s h1]
  by_cases h4 : 1 ≤ s
  · rw [gb_right s y h4 h2, H.b_right s y h4 h2, map_mul, map_mul, map_inv, mk_gq, mk_gw H y h2]
  exact mk_gb' q w v b s y ⟨h1, not_le.1 h4⟩ ⟨h2, not_le.1 h3⟩

theorem mk_hc (H : Good q w v b) (t : ℝ) (x : ℚ) : mk.{u} q w v b (hc gq gw t x) = hc q w t x := by
  unfold hc
  split_ifs with h
  · exact map_one _
  · rw [map_mul, map_mul, map_inv, mk_gq, mk_gw H t (not_le.1 h)]

/-- the universal property -/
theorem mk_cont [IsTopologicalGroup K] (H : Good q w v b) : Continuous (mk.{u} q w v b) := by
  rw [continuous_iff_le_induced]
  refine sInf_le ⟨topologicalGroup_induced _, ?_⟩
  letI : TopologicalSpace G.{u} := TopologicalSpace.induced (mk.{u} q w v b) inferInstance
  exact
  { w_one := gw_one
    v_one := gv_one
    b_left := gb_left
    b_bot := gb_bot
    b_top := gb_top
    b_right := gb_right
    cont_w := by
      rw [continuousOn_iff_continuous_domRestrict, continuous_induced_rng]
      refine (continuousOn_iff_continuous_domRestrict.1 H.cont_w).congr fun t => ?_
      exact (mk_gw H t.1 t.2).symm
    cont_v := by
      rw [continuousOn_iff_continuous_domRestrict, continuous_induced_rng]
      refine (continuousOn_iff_continuous_domRestrict.1 H.cont_v).congr fun t => ?_
      exact (mk_gv H t.1 t.2).symm
    cont_b := by
      rw [continuous_induced_rng]
      exact H.cont_b.congr fun p => (mk_gb H p.1 p.2).symm
    cont_h := by
      rw [continuous_induced_rng]
      exact H.cont_h.congr fun p => (mk_hc H p.1 p.2).symm }
end

theorem hom_ext {K : Type w} [Monoid K] {f g : G.{u} →* K} (hq : ∀ x, f (gq x) = g (gq x))
    (hw : ∀ t ∈ Ioo (0:ℝ) 1, f (gw t) = g (gw t)) (hv : ∀ t ∈ Ioo (0:ℝ) 1, f (gv t) = g (gv t))
    (hb : ∀ s ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1, f (gb s y) = g (gb s y)) : f = g := by
  refine Monoid.Coprod.hom_ext (MonoidHom.ext hq) (FreeGroup.ext_hom _ _ fun x => ?_)
  obtain ⟨(t | t) | ⟨s, y⟩⟩ := x
  · have := hw t.1 t.2
    simp only [gw, dif_pos t.2] at this
    exact this
  · have := hv t.1 t.2
    simp only [gv, dif_pos t.2] at this
    exact this
  · have := hb s.1 s.2 y.1 y.2
    have h1 : ¬ (s.1 ≤ 0 ∨ y.1 ≤ 0) := by rintro (h1 | h1) <;> linarith [s.2.1, y.2.1]
    simp only [gb, if_neg h1, if_neg (not_le.2 y.2.2), if_neg (not_le.2 s.2.2),
      dif_pos (And.intro s.2 y.2)] at this
    exact this

theorem G_induction {P : G.{u} → Prop} (one : P 1) (mul : ∀ a b, P a → P b → P (a * b))
    (inv : ∀ a, P a → P a⁻¹) (hq : ∀ x, P (gq x)) (hw : ∀ t ∈ Ioo (0:ℝ) 1, P (gw t))
    (hv : ∀ t ∈ Ioo (0:ℝ) 1, P (gv t))
    (hb : ∀ s ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1, P (gb s y)) (g : G.{u}) : P g := by
  let S : Subgroup G.{u} :=
    { carrier := {g | P g}, one_mem' := one, mul_mem' := fun {a b} ha hb => mul a b ha hb,
      inv_mem' := fun {a} ha => inv a ha }
  let f : G.{u} →* S := mk (gq.codRestrict S hq)
    (fun t => open Classical in if h : t ∈ Ioo (0:ℝ) 1 then ⟨gw t, hw t h⟩ else 1)
    (fun t => open Classical in if h : t ∈ Ioo (0:ℝ) 1 then ⟨gv t, hv t h⟩ else 1)
    (fun s y => open Classical in if h : s ∈ Ioo (0:ℝ) 1 ∧ y ∈ Ioo (0:ℝ) 1 then ⟨gb s y, hb s h.1 y h.2⟩ else 1)
  have : S.subtype.comp f = MonoidHom.id _ := by
    refine hom_ext (fun x => ?_) (fun t ht => ?_) (fun t ht => ?_) (fun s hs y hy => ?_)
    · simp only [MonoidHom.comp_apply, f, mk_gq]; rfl
    · simp only [MonoidHom.comp_apply, f, mk_gw' _ _ _ _ t ht, dif_pos ht]; rfl
    · simp only [MonoidHom.comp_apply, f, mk_gv' _ _ _ _ t ht, dif_pos ht]; rfl
    · simp only [MonoidHom.comp_apply, f, mk_gb' _ _ _ _ s y hs hy, dif_pos (And.intro hs hy)]; rfl
  have h2 := DFunLike.congr_fun this g
  have h3 : ((f g : S) : G.{u}) = g := h2
  rw [← h3]
  exact (f g).2

end PMC


namespace PMC
namespace A

abbrev P : Type u := C(ℝ × ℝ, G.{u}) × (ℝ × ℝ)

/-- pairs of a function and an affine map, given by a log scale and a translation -/
def J : Type u := P.{u}

noncomputable def toP (x : J.{u}) : P.{u} := x
noncomputable def ofP (x : P.{u}) : J.{u} := x

noncomputable instance : TopologicalSpace J.{u} := inferInstanceAs (TopologicalSpace P.{u})

noncomputable def act (a : ℝ × ℝ) (v : ℝ) : ℝ := Real.exp a.1 * v + a.2

noncomputable def am (a a' : ℝ × ℝ) : ℝ × ℝ := (a.1 + a'.1, Real.exp a'.1 * a.2 + a'.2)

noncomputable def ai (a : ℝ × ℝ) : ℝ × ℝ := (-a.1, -(Real.exp (-a.1) * a.2))

theorem act_am (a a' : ℝ × ℝ) (v : ℝ) : act (am a a') v = act a' (act a v) := by
  simp only [act, am, Real.exp_add]; ring

theorem act_ai (a : ℝ × ℝ) (v : ℝ) : act a (act (ai a) v) = v := by
  have : Real.exp a.1 * Real.exp (-a.1) = 1 := by rw [← Real.exp_add]; simp
  simp only [act, ai]
  linear_combination (v - a.2) * this

theorem ai_act (a : ℝ × ℝ) (v : ℝ) : act (ai a) (act a v) = v := by
  have : Real.exp a.1 * Real.exp (-a.1) = 1 := by rw [← Real.exp_add]; simp
  simp only [act, ai]
  linear_combination v * this

theorem act_zero (v : ℝ) : act (0, 0) v = v := by simp [act]

theorem cont_act {X : Type*} [TopologicalSpace X] {a : X → ℝ × ℝ} {v : X → ℝ}
    (ha : Continuous a) (hv : Continuous v) : Continuous fun x => act (a x) (v x) := by
  unfold act; fun_prop

theorem cont_am {X : Type*} [TopologicalSpace X] {a b : X → ℝ × ℝ}
    (ha : Continuous a) (hb : Continuous b) : Continuous fun x => am (a x) (b x) := by
  unfold am; fun_prop

theorem cont_ai {X : Type*} [TopologicalSpace X] {a : X → ℝ × ℝ}
    (ha : Continuous a) : Continuous fun x => ai (a x) := by
  unfold ai; fun_prop

noncomputable def ph (x : J.{u}) (v t : ℝ) : G.{u} := (toP x).1 (v, t)
noncomputable def af (x : J.{u}) : ℝ × ℝ := (toP x).2

noncomputable def mkJ (f : ℝ → ℝ → G.{u}) (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2) (a : ℝ × ℝ) : J.{u} :=
  ofP (⟨fun p => f p.1 p.2, hf⟩, a)

theorem ph_mkJ (f : ℝ → ℝ → G.{u}) (hf) (a : ℝ × ℝ) (v t : ℝ) : ph (mkJ f hf a) v t = f v t := rfl
theorem af_mkJ (f : ℝ → ℝ → G.{u}) (hf) (a : ℝ × ℝ) : af (mkJ f hf a) = a := rfl

theorem J_ext {x y : J.{u}} (h1 : ∀ v t, ph x v t = ph y v t) (h2 : af x = af y) : x = y :=
  Prod.ext (ContinuousMap.ext fun p => h1 p.1 p.2) h2

theorem cont_ph {X : Type*} [TopologicalSpace X] {f : X → J.{u}} {v t : X → ℝ}
    (hf : Continuous f) (hv : Continuous v) (ht : Continuous t) :
    Continuous fun x => ph (f x) (v x) (t x) := by
  have h0 : Continuous fun x => toP (f x) := hf
  have h1 : Continuous fun x => (toP (f x)).1 := continuous_fst.comp h0
  exact h1.eval (hv.prodMk ht)

theorem cont_af {X : Type*} [TopologicalSpace X] {f : X → J.{u}}
    (hf : Continuous f) : Continuous fun x => af (f x) := by
  have h0 : Continuous fun x => toP (f x) := hf
  exact continuous_snd.comp h0

theorem cont_into {X : Type*} [TopologicalSpace X] (f : X → J.{u})
    (h1 : Continuous fun p : X × (ℝ × ℝ) => ph (f p.1) p.2.1 p.2.2)
    (h2 : Continuous fun x => af (f x)) : Continuous f := by
  have : Continuous fun x => ((toP (f x)).1, (toP (f x)).2) :=
    (ContinuousMap.continuous_of_continuous_uncurry _ h1).prodMk h2
  exact this

noncomputable instance : Mul J.{u} := ⟨fun x y =>
  mkJ (fun v t => ph x v t * ph y (act (af x) v) t)
    ((cont_ph continuous_const continuous_fst continuous_snd).mul
      (cont_ph continuous_const (cont_act continuous_const continuous_fst) continuous_snd))
    (am (af x) (af y))⟩

noncomputable instance : Inv J.{u} := ⟨fun x =>
  mkJ (fun v t => (ph x (act (ai (af x)) v) t)⁻¹)
    (cont_ph continuous_const (cont_act continuous_const continuous_fst) continuous_snd).inv
    (ai (af x))⟩

noncomputable instance : One J.{u} := ⟨mkJ (fun _ _ => 1) continuous_const (0, 0)⟩

theorem ph_mul (x y : J.{u}) (v t : ℝ) : ph (x * y) v t = ph x v t * ph y (act (af x) v) t := rfl
theorem af_mul (x y : J.{u}) : af (x * y) = am (af x) (af y) := rfl
theorem ph_inv (x : J.{u}) (v t : ℝ) : ph x⁻¹ v t = (ph x (act (ai (af x)) v) t)⁻¹ := rfl
theorem af_inv (x : J.{u}) : af x⁻¹ = ai (af x) := rfl
theorem ph_one (v t : ℝ) : ph (1 : J.{u}) v t = 1 := rfl
theorem af_one : af (1 : J.{u}) = (0, 0) := rfl

noncomputable instance : Group J.{u} := Group.ofLeftAxioms
  (fun x y z => by
    refine J_ext (fun v t => ?_) ?_
    · simp only [ph_mul, af_mul, act_am, mul_assoc]
    · simp only [af_mul, am, Real.exp_add]
      refine Prod.ext (add_assoc _ _ _) ?_
      simp only; ring)
  (fun x => by
    refine J_ext (fun v t => ?_) ?_
    · simp only [ph_mul, af_one, act_zero, ph_one, one_mul]
    · simp only [af_mul, af_one, am]
      refine Prod.ext (zero_add _) ?_
      simp only; ring)
  (fun x => by
    refine J_ext (fun v t => ?_) ?_
    · simp only [ph_mul, ph_inv, af_inv, ph_one, inv_mul_cancel]
    · simp only [af_mul, af_one, af_inv, am, ai]
      have : Real.exp (af x).1 * Real.exp (-(af x).1) = 1 := by rw [← Real.exp_add]; simp
      refine Prod.ext (neg_add_cancel _) ?_
      simp only
      linear_combination (-(af x).2) * this)

instance : IsTopologicalGroup J.{u} where
  continuous_mul := by
    refine cont_into _ ?_ ?_
    · exact (cont_ph (continuous_fst.comp continuous_fst) (continuous_fst.comp continuous_snd)
        (continuous_snd.comp continuous_snd)).mul
        (cont_ph (continuous_snd.comp continuous_fst)
          (cont_act (cont_af (continuous_fst.comp continuous_fst)) (continuous_fst.comp continuous_snd))
        (continuous_snd.comp continuous_snd))
    · exact cont_am (cont_af continuous_fst) (cont_af continuous_snd)
  continuous_inv := by
    refine cont_into _ ?_ ?_
    · exact (cont_ph continuous_fst
          (cont_act (cont_ai (cont_af continuous_fst)) (continuous_fst.comp continuous_snd))
        (continuous_snd.comp continuous_snd)).inv
    · exact cont_ai (cont_af continuous_id)

/-- a cocycle on the unit interval extends to the line -/
theorem glue {X : Type*} [TopologicalSpace X] {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] (E : ℝ → X → K) (D h : X → K)
    (hE : Continuous fun p : ℝ × X => E p.1 p.2) (hD : Continuous D) (hh : Continuous h)
    (he : ∀ x, E 1 x = (D x)⁻¹ * E 0 x * h x) :
    Continuous fun p : ℝ × X => D p.2 ^ (-⌊p.1⌋) * E (p.1 - ⌊p.1⌋) p.2 * h p.2 ^ ⌊p.1⌋ := by
  let F : ℤ → ℝ × X → K := fun n p => D p.2 ^ (-n) * E (p.1 - n) p.2 * h p.2 ^ n
  have hF : ∀ n, Continuous (F n) := fun n =>
    (((hD.comp continuous_snd).zpow (-n)).mul
      (hE.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd))).mul
      ((hh.comp continuous_snd).zpow n)
  rw [continuous_iff_continuousAt]
  rintro ⟨y, x⟩
  let n : ℤ := ⌊y + 1 / 2⌋
  have h1 : (n : ℝ) ≤ y + 1 / 2 := Int.floor_le _
  have h2 : y + 1 / 2 < n + 1 := Int.lt_floor_add_one _
  have hc : Continuous fun p : ℝ × X => if (n : ℝ) ≤ p.1 then F n p else F (n - 1) p := by
    refine Continuous.if_le (hF n) (hF (n - 1)) continuous_const continuous_fst ?_
    rintro ⟨z, x'⟩ hz
    simp only at hz
    subst hz
    simp only [F]
    have e1 : (n : ℝ) - n = 0 := sub_self _
    have e2 : (n : ℝ) - ((n - 1 : ℤ) : ℝ) = 1 := by push_cast; ring
    rw [e1, e2, he]
    group
  refine hc.continuousAt.congr ?_
  have o1 : ∀ᶠ p : ℝ × X in 𝓝 (y, x), (n : ℝ) - 1 < p.1 :=
    continuous_fst.continuousAt.eventually (lt_mem_nhds (show (n : ℝ) - 1 < y by linarith))
  have o2 : ∀ᶠ p : ℝ × X in 𝓝 (y, x), p.1 < (n : ℝ) + 1 :=
    continuous_fst.continuousAt.eventually (gt_mem_nhds (show y < (n : ℝ) + 1 by linarith))
  filter_upwards [o1, o2] with p p1 p2
  by_cases h3 : (n : ℝ) ≤ p.1
  · have : ⌊p.1⌋ = n := Int.floor_eq_iff.2 ⟨h3, p2⟩
    rw [if_pos h3, this]
  · have : ⌊p.1⌋ = n - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [if_neg h3, this]

section
variable {K : Type w} [Group K] (q : Multiplicative ℚ →* K) (w : ℝ → K)

theorem hc_pos {t : ℝ} (h : 0 < t) (x : ℚ) :
    hc q w t x = w t * q (Multiplicative.ofAdd x) * (w t)⁻¹ := by
  rw [hc, if_neg (not_le.2 h)]

theorem hc_nonpos {t : ℝ} (h : t ≤ 0) (x : ℚ) : hc q w t x = 1 := by
  rw [hc, if_pos h]

theorem hc_zero (t : ℝ) : hc q w t 0 = 1 := by
  rcases le_or_gt t 0 with h | h
  · exact hc_nonpos q w h 0
  · rw [hc_pos q w h, ofAdd_zero, map_one, mul_one, mul_inv_cancel]

theorem hc_add (t : ℝ) (x y : ℚ) : hc q w t (x + y) = hc q w t x * hc q w t y := by
  rcases le_or_gt t 0 with h | h
  · simp only [hc_nonpos q w h, mul_one]
  · simp only [hc_pos q w h, ofAdd_add, map_mul]; group
end

theorem gb_hc (s y : ℝ) (h : 1 ≤ s) : gb.{u} s y = hc gq gw y 1 := by
  rcases le_or_gt y 0 with h1 | h1
  · rw [gb_bot s y h1, hc_nonpos _ _ h1]
  · rw [gb_right s y h h1, hc_pos _ _ h1]

noncomputable def kk (t : ℝ) : ℝ := min (2 * t) 1
noncomputable def eta (th t : ℝ) : ℝ := max th (min 1 (2 - 2 * t))
noncomputable def cl (t : ℝ) : ℝ := max 0 (min t 1)
noncomputable def sc (th : ℝ) : ℝ × ℝ := (-Real.log (min th 1), 0)

theorem cont_kk : Continuous kk := by unfold kk; fun_prop
theorem cont_cl : Continuous cl := by unfold cl; fun_prop
theorem kk_le (t : ℝ) : kk t ≤ 1 := min_le_right _ _
theorem kk_one : kk 1 = 1 := by norm_num [kk]
theorem kk_zero : kk 0 = 0 := by norm_num [kk]

theorem cont_sc : Continuous fun th : Ioi (0:ℝ) => sc th.1 := by
  unfold sc
  refine Continuous.prodMk (Continuous.neg (Continuous.log (by fun_prop) fun x => ?_)) continuous_const
  exact (lt_min x.2 one_pos).ne'

theorem sc_conj (th : ℝ) (h : 0 < th) (x : ℝ) : am (am (sc th) (0, x)) (ai (sc th)) = (0, cl th * x) := by
  have h1 : 0 < min th 1 := lt_min h one_pos
  simp only [am, ai, sc, neg_neg, Real.exp_log h1, cl, max_eq_right h1.le]
  refine Prod.ext ?_ ?_
  · simp only; ring
  · simp only; ring

theorem act_sc (th v : ℝ) (x : ℝ) : act (am (sc th) (0, x)) v = act (sc th) v + x := by
  rw [act_am]; simp [act]

noncomputable def fw (th t : ℝ) : G.{u} :=
  open Classical in if kk t ≤ 0 then 1 else gw (min (kk t) th) * (gw (kk t))⁻¹

theorem cw {a : ℝ} (h : 0 < a) : ContinuousAt gw.{u} a := goodG.cont_w.continuousAt (Ioi_mem_nhds h)

theorem cont_fw : Continuous fun p : Ioi (0:ℝ) × ℝ => fw.{u} p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨th, t⟩
  have ck : Continuous fun p : Ioi (0:ℝ) × ℝ => kk p.2 := cont_kk.comp continuous_snd
  have ct : Continuous fun p : Ioi (0:ℝ) × ℝ => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  by_cases h : 0 < kk t
  · have h1 : ContinuousAt (fun p : Ioi (0:ℝ) × ℝ => gw.{u} (min (kk p.2) p.1) * (gw (kk p.2))⁻¹) (th, t) := by
      refine ContinuousAt.mul ?_ (ContinuousAt.inv ?_)
      · exact ContinuousAt.comp (g := gw.{u}) (f := fun p : Ioi (0:ℝ) × ℝ => min (kk p.2) p.1)
          (cw (lt_min h th.2)) (ck.min ct).continuousAt
      · exact ContinuousAt.comp (g := gw.{u}) (f := fun p : Ioi (0:ℝ) × ℝ => kk p.2)
          (cw h) ck.continuousAt
    refine h1.congr ?_
    filter_upwards [ck.continuousAt.eventually (lt_mem_nhds h)] with p hp
    rw [fw, if_neg (not_le.2 hp)]
  · have h1 : kk t < th := lt_of_le_of_lt (not_lt.1 h) th.2
    refine (continuousAt_const (y := (1 : G.{u}))).congr ?_
    filter_upwards [(isOpen_lt ck ct).mem_nhds h1] with p hp
    have hp : kk p.2 < p.1 := hp
    rw [fw]
    split_ifs
    · rfl
    · rw [min_eq_left hp.le, mul_inv_cancel]

noncomputable def EE (r th t : ℝ) : G.{u} :=
  (gb th (kk t))⁻¹ * gb ((1 - r) * th + r * eta th t) (kk t) * gv (eta th t)

noncomputable def PP (y th t : ℝ) : G.{u} :=
  gb th (kk t) ^ (-⌊y⌋) * EE (y - ⌊y⌋) th t * hc gq gw (kk t) 1 ^ ⌊y⌋

theorem eta_pos (th t : ℝ) (h : 0 < th) : 0 < eta th t := lt_of_lt_of_le h (le_max_left _ _)

theorem cont_hk {X : Type*} [TopologicalSpace X] {f : X → ℝ} {g : X → ℚ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => hc gq.{u} gw (f x) (g x) :=
  goodG.cont_h.comp (hf.prodMk hg)

theorem cont_gb {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => gb.{u} (f x) (g x) :=
  goodG.cont_b.comp (hf.prodMk hg)

theorem cont_EE : Continuous fun p : ℝ × (Ioi (0:ℝ) × ℝ) => EE.{u} p.1 p.2.1 p.2.2 := by
  have ck : Continuous fun p : ℝ × (Ioi (0:ℝ) × ℝ) => kk p.2.2 :=
    cont_kk.comp (continuous_snd.comp continuous_snd)
  have ce : Continuous fun p : ℝ × (Ioi (0:ℝ) × ℝ) => eta p.2.1 p.2.2 := by unfold eta; fun_prop
  refine ((cont_gb (by fun_prop) ck).inv.mul (cont_gb (by fun_prop) ck)).mul ?_
  exact goodG.cont_v.comp_continuous ce fun p => eta_pos _ _ p.2.1.2

theorem EE_one (th t : ℝ) (h : 0 < th) :
    EE.{u} 1 th t = (gb th (kk t))⁻¹ * EE 0 th t * hc gq gw (kk t) 1 := by
  have key : gb.{u} (eta th t) (kk t) * gv (eta th t) = gv (eta th t) * hc gq gw (kk t) 1 := by
    rcases le_total (2 * t) 1 with h1 | h1
    · have h2 : 1 ≤ eta th t := le_trans (le_min le_rfl (by linarith)) (le_max_right _ _)
      rw [gb_hc _ _ h2, gv_one _ h2, one_mul, mul_one]
    · have h2 : kk t = 1 := min_eq_right h1
      rw [h2, gb_top _ _ (eta_pos th t h) le_rfl, hc_pos _ _ one_pos, gw_one _ le_rfl]
      group
  have e1 : (1 - 1) * th + 1 * eta th t = eta th t := by ring
  have e0 : (1 - 0) * th + 0 * eta th t = th := by ring
  rw [EE, EE, e1, e0, inv_mul_cancel, one_mul, mul_assoc, key, mul_assoc]

theorem cont_PP : Continuous fun p : ℝ × (Ioi (0:ℝ) × ℝ) => PP.{u} p.1 p.2.1 p.2.2 :=
  glue (fun r (x : Ioi (0:ℝ) × ℝ) => EE.{u} r x.1 x.2) (fun x => gb.{u} x.1 (kk x.2))
    (fun x => hc gq.{u} gw (kk x.2) 1) cont_EE
    (cont_gb (continuous_subtype_val.comp continuous_fst) (cont_kk.comp continuous_snd))
    (cont_hk (cont_kk.comp continuous_snd) continuous_const)
    (fun x => EE_one _ _ x.1.2)

theorem PP_step (y th t : ℝ) :
    PP.{u} y th t * hc gq gw (kk t) 1 * (PP (y + 1) th t)⁻¹ = gb th (kk t) := by
  have e : y + 1 - ((⌊y⌋ + 1 : ℤ) : ℝ) = y - ⌊y⌋ := by push_cast; ring
  rw [PP, PP, Int.floor_add_one, e]
  group

theorem PP_ge (y th t : ℝ) (h : 1 ≤ th) : PP.{u} y th t = 1 := by
  have h1 : th ≤ eta th t := le_max_left _ _
  have h0 : 0 ≤ y - ⌊y⌋ := sub_nonneg.2 (Int.floor_le y)
  have h3 : 1 ≤ (1 - (y - ⌊y⌋)) * th + (y - ⌊y⌋) * eta th t := by
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]
  rw [PP, EE, gb_hc _ _ h, gb_hc _ _ h3, gv_one _ (h.trans h1)]
  group

theorem PP_t1 (y th : ℝ) (h : 0 < th) : PP.{u} y th 1 = gv th := by
  have e : eta th 1 = th := by
    rw [eta]; exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have e1 : (1 - (y - ⌊y⌋)) * th + (y - ⌊y⌋) * th = th := by ring
  rw [PP, EE, e, e1, kk_one, inv_mul_cancel, one_mul, gb_top _ _ h le_rfl, hc_pos _ _ one_pos,
    gw_one _ le_rfl, conj_zpow]
  group

theorem PP_t0 (y th : ℝ) : PP.{u} y th 0 = 1 := by
  have e : 1 ≤ eta th 0 := le_trans (le_min le_rfl (by norm_num)) (le_max_right _ _)
  rw [PP, EE, kk_zero, gb_bot _ _ le_rfl, gb_bot _ _ le_rfl, gv_one _ e, hc_nonpos _ _ le_rfl]
  group

noncomputable def qJ : Multiplicative ℚ →* J.{u} where
  toFun x := mkJ (fun _ t => hc gq gw (kk t) x.toAdd)
    (cont_hk (cont_kk.comp continuous_snd) continuous_const) (0, (x.toAdd : ℝ))
  map_one' := J_ext (fun v t => hc_zero _ _ _) (by simp [af_mkJ, af_one])
  map_mul' x y := J_ext (fun v t => hc_add _ _ _ _ _) (by simp [af_mkJ, af_mul, am])

theorem ph_qJ (x : ℚ) (v t : ℝ) :
    ph (qJ.{u} (Multiplicative.ofAdd x)) v t = hc gq gw (kk t) x := rfl
theorem af_qJ (x : ℚ) : af (qJ.{u} (Multiplicative.ofAdd x)) = (0, (x : ℝ)) := rfl

noncomputable def wJ (th : ℝ) : J.{u} :=
  open Classical in if h : 0 < th then mkJ (fun _ t => fw th t)
    (cont_fw.comp ((continuous_const (y := (⟨th, h⟩ : Ioi (0:ℝ)))).prodMk continuous_snd)) (sc th) else 1

theorem cont_PPa (th : ℝ) (h : 0 < th) :
    Continuous fun p : ℝ × ℝ => PP.{u} (act (sc th) p.1) th p.2 := by
  have h1 : Continuous fun p : ℝ × ℝ => ((act (sc th) p.1, ((⟨th, h⟩ : Ioi (0:ℝ)), p.2)) :
      ℝ × (Ioi (0:ℝ) × ℝ)) :=
    (cont_act continuous_const continuous_fst).prodMk (continuous_const.prodMk continuous_snd)
  have h2 := cont_PP.{u}.comp h1
  exact h2

noncomputable def vJ (th : ℝ) : J.{u} :=
  open Classical in if h : 0 < th then mkJ (fun v t => PP (act (sc th) v) th t)
    (cont_PPa th h) (sc th) else 1

theorem ph_wJ {th : ℝ} (h : 0 < th) (v t : ℝ) : ph (wJ.{u} th) v t = fw th t := by
  rw [wJ, dif_pos h, ph_mkJ]
theorem af_wJ {th : ℝ} (h : 0 < th) : af (wJ.{u} th) = sc th := by
  rw [wJ, dif_pos h, af_mkJ]
theorem ph_vJ {th : ℝ} (h : 0 < th) (v t : ℝ) : ph (vJ.{u} th) v t = PP (act (sc th) v) th t := by
  rw [vJ, dif_pos h, ph_mkJ]
theorem af_vJ {th : ℝ} (h : 0 < th) : af (vJ.{u} th) = sc th := by
  rw [vJ, dif_pos h, af_mkJ]

noncomputable def bJ (s y : ℝ) : J.{u} :=
  mkJ (fun _ t => gb s (min y (kk t)))
    (cont_gb continuous_const (continuous_const.min (cont_kk.comp continuous_snd))) (0, cl s * cl y)

theorem cl_nonpos {t : ℝ} (h : t ≤ 0) : cl t = 0 := max_eq_left ((min_le_left _ _).trans h)
theorem cl_one {t : ℝ} (h : 1 ≤ t) : cl t = 1 := by simp [cl, h]
theorem sc_one {t : ℝ} (h : 1 ≤ t) : sc t = (0, 0) := by simp [sc, h]

theorem hcJ (th : ℝ) (x : ℚ) : hc qJ.{u} wJ th x =
    mkJ (fun _ t => hc gq gw (min (kk t) th) x)
      (cont_hk ((cont_kk.comp continuous_snd).min continuous_const) continuous_const) (0, cl th * x) := by
  rcases le_or_gt th 0 with h | h
  · rw [hc_nonpos _ _ h]
    refine J_ext (fun v t => ?_) ?_
    · rw [ph_mkJ, ph_one, hc_nonpos _ _ ((min_le_right _ _).trans h)]
    · rw [af_mkJ, af_one, cl_nonpos h, zero_mul]
  · rw [hc_pos _ _ h]
    refine J_ext (fun v t => ?_) ?_
    · rw [ph_mul, ph_mul, ph_inv, ph_wJ h, ph_wJ h, ph_qJ, ph_mkJ, fw]
      split_ifs with h1
      · rw [hc_nonpos _ _ h1, hc_nonpos _ _ ((min_le_left _ _).trans h1)]; group
      · rw [hc_pos _ _ (not_le.1 h1), hc_pos _ _ (lt_min (not_le.1 h1) h)]; group
    · rw [af_mul, af_mul, af_inv, af_wJ h, af_qJ, af_mkJ, sc_conj th h]

theorem goodJ : Good qJ.{u} wJ vJ bJ where
  w_one := fun t h => by
    have h0 : 0 < t := lt_of_lt_of_le one_pos h
    refine J_ext (fun v s => ?_) ?_
    · rw [ph_wJ h0, ph_one, fw, min_eq_left ((kk_le s).trans h), mul_inv_cancel, ite_self]
    · rw [af_wJ h0, sc_one h, af_one]
  v_one := fun t h => by
    have h0 : 0 < t := lt_of_lt_of_le one_pos h
    refine J_ext (fun v s => ?_) ?_
    · rw [ph_vJ h0, ph_one, PP_ge _ _ _ h]
    · rw [af_vJ h0, sc_one h, af_one]
  b_left := fun s y h => by
    refine J_ext (fun v t => ?_) ?_
    · rw [bJ, ph_mkJ, gb_left _ _ h, ph_one]
    · rw [bJ, af_mkJ, cl_nonpos h, zero_mul, af_one]
  b_bot := fun s y h => by
    refine J_ext (fun v t => ?_) ?_
    · rw [bJ, ph_mkJ, gb_bot _ _ ((min_le_left _ _).trans h), ph_one]
    · rw [bJ, af_mkJ, cl_nonpos h, mul_zero, af_one]
  b_top := fun s y h h1 => by
    refine J_ext (fun v t => ?_) ?_
    · rw [ph_mul, ph_mul, ph_inv, ph_vJ h, ph_vJ h, ph_qJ, bJ, ph_mkJ, af_mul, af_vJ h, act_ai,
        af_qJ, act_sc, min_eq_right ((kk_le t).trans h1), Rat.cast_one, PP_step]
    · rw [af_mul, af_mul, af_inv, af_vJ h, af_qJ, bJ, af_mkJ, sc_conj s h, cl_one h1, Rat.cast_one]
  b_right := fun s y h h1 => by
    rw [← hc_pos qJ.{u} wJ h1, hcJ]
    refine J_ext (fun v t => ?_) ?_
    · rw [bJ, ph_mkJ, ph_mkJ, gb_hc _ _ h, min_comm]
    · rw [bJ, af_mkJ, af_mkJ, cl_one h, Rat.cast_one, one_mul, mul_one]
  cont_w := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine cont_into _ ?_ ?_
    · refine (cont_fw.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).congr fun p => ?_
      exact (ph_wJ p.1.2 _ _).symm
    · exact cont_sc.congr fun p => (af_wJ p.2).symm
  cont_v := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine cont_into _ ?_ ?_
    · refine (cont_PP.comp ((cont_act (cont_sc.comp continuous_fst) (continuous_fst.comp continuous_snd)).prodMk
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).congr fun p => ?_
      exact (ph_vJ p.1.2 _ _).symm
    · exact cont_sc.congr fun p => (af_vJ p.2).symm
  cont_b := by
    refine cont_into _ ?_ ?_
    · exact cont_gb (continuous_fst.comp continuous_fst) ((continuous_snd.comp continuous_fst).min
        (cont_kk.comp (continuous_snd.comp continuous_snd)))
    · exact continuous_const.prodMk ((cont_cl.comp continuous_fst).mul (cont_cl.comp continuous_snd))
  cont_h := by
    simp only [hcJ]
    refine cont_into _ ?_ ?_
    · exact cont_hk ((cont_kk.comp (continuous_snd.comp continuous_snd)).min
        (continuous_fst.comp continuous_fst)) (continuous_snd.comp continuous_fst)
    · exact continuous_const.prodMk ((cont_cl.comp continuous_fst).mul
        (Rat.continuous_coe_real.comp continuous_snd))

noncomputable def Psi : G.{u} →* J.{u} := mk qJ wJ vJ bJ

theorem cont_Psi : Continuous Psi.{u} := mk_cont goodJ

theorem Psi_ends (g : G.{u}) : ∀ v, ph (Psi g) v 1 = g ∧ ph (Psi g) v 0 = 1 := by
  refine G_induction (P := fun g => ∀ v, ph (Psi g) v 1 = g ∧ ph (Psi g) v 0 = 1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ g
  · intro v
    rw [map_one]
    exact ⟨rfl, rfl⟩
  · intro a b ha hb v
    rw [map_mul, ph_mul, ph_mul, (ha _).1, (ha _).2, (hb _).1, (hb _).2, mul_one]
    exact ⟨rfl, rfl⟩
  · intro a ha v
    rw [map_inv, ph_inv, ph_inv, (ha _).1, (ha _).2, inv_one]
    exact ⟨rfl, rfl⟩
  · intro x v
    have : Psi.{u} (gq x) = qJ x := mk_gq _ _ _ _ x
    rw [this]
    obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
    rw [ph_qJ, ph_qJ, kk_one, kk_zero, hc_nonpos _ _ le_rfl, hc_pos _ _ one_pos, gw_one _ le_rfl]
    simp
  · intro t ht v
    have : Psi.{u} (gw t) = wJ t := mk_gw goodJ t ht.1
    rw [this, ph_wJ ht.1, ph_wJ ht.1, fw, fw, kk_one, kk_zero, if_pos le_rfl,
      if_neg (not_le.2 one_pos), min_eq_right ht.2.le, gw_one _ le_rfl]
    simp
  · intro t ht v
    have : Psi.{u} (gv t) = vJ t := mk_gv goodJ t ht.1
    rw [this, ph_vJ ht.1, ph_vJ ht.1, PP_t1 _ _ ht.1, PP_t0]
    exact ⟨rfl, rfl⟩
  · intro s hs y hy v
    have : Psi.{u} (gb s y) = bJ s y := mk_gb goodJ s y
    rw [this, bJ, ph_mkJ, ph_mkJ, kk_one, kk_zero, min_eq_left hy.2.le, min_eq_right hy.1.le,
      gb_bot _ _ le_rfl]
    exact ⟨rfl, rfl⟩

end A

theorem contractibleG : ContractibleSpace G.{u} := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨1, ContinuousMap.Homotopic.symm ⟨?_⟩⟩
  exact
  { toFun := fun p => A.ph (A.Psi p.2) 0 p.1
    continuous_toFun := A.cont_ph (A.cont_Psi.comp continuous_snd) continuous_const
      (continuous_subtype_val.comp continuous_fst)
    map_zero_left := fun g => (A.Psi_ends g 0).2
    map_one_left := fun g => (A.Psi_ends g 0).1 }

end PMC

namespace PMC
namespace D

open MeasureTheory

/-- maps from a compact space can be lifted along a homomorphism with local sections -/
theorem lift {E K X : Type*} [CommGroup E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [TopologicalSpace X] [CompactSpace X]
    (Q : E →* K) (hQ : Continuous Q) (U : Set K) (hU : U ∈ 𝓝 (1:K)) (σ : K → E)
    (hσ : ContinuousOn σ U) (hs : ∀ k ∈ U, Q (σ k) = k) (Φ : C(unitInterval × X, K)) :
    ∃ L : C(X, E), ∀ x, Q (L x) = Φ (1, x) * (Φ (0, x))⁻¹ := by
  let R : Subgroup C(X, K) := (Q.compLeftContinuous X hQ).range
  obtain ⟨V, hVU, hV, h1V⟩ := mem_nhds_iff.1 hU
  have hR : (R : Set C(X, K)) ∈ 𝓝 (1 : C(X, K)) := by
    have ho : IsOpen {f : C(X, K) | MapsTo f univ V} :=
      ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hV
    refine Filter.mem_of_superset (ho.mem_nhds (fun x _ => h1V)) ?_
    intro f hf
    refine ⟨⟨fun x => σ (f x), hσ.comp_continuous f.continuous fun x => hVU (hf (mem_univ x))⟩, ?_⟩
    exact ContinuousMap.ext fun x => hs _ (hVU (hf (mem_univ x)))
  have ho : IsOpen (R : Set C(X, K)) := R.isOpen_of_mem_nhds hR
  have hc : IsClosed (R : Set C(X, K)) := R.isClosed_of_isOpen ho
  let c : unitInterval → C(X, K) := fun t => Φ.curry t * (Φ.curry 0)⁻¹
  have hcc : Continuous c := Φ.curry.continuous.mul continuous_const
  have hcl : IsClopen (c ⁻¹' R) := ⟨hc.preimage hcc, ho.preimage hcc⟩
  have h0 : (0 : unitInterval) ∈ c ⁻¹' R := by
    show Φ.curry 0 * (Φ.curry 0)⁻¹ ∈ R
    rw [mul_inv_cancel]; exact R.one_mem
  have hu := hcl.eq_univ ⟨0, h0⟩
  have h1 : (1 : unitInterval) ∈ c ⁻¹' R := hu ▸ mem_univ _
  obtain ⟨L, hL⟩ := h1
  exact ⟨L, fun x => DFunLike.congr_fun hL x⟩

theorem ccoe : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val

theorem circ_ind : IsInducing fun z : Circle => (z : ℂ) := IsInducing.subtypeVal

theorem sq_half (z : Circle) : (Circle.exp (Complex.arg z / 2)) ^ 2 = z := by
  rw [← Circle.exp_nsmul]
  have : (2 : ℕ) • (Complex.arg z / 2) = Complex.arg z := by simp; ring
  rw [this, Circle.exp_arg]

theorem sqrt_lift {X : Type*} [TopologicalSpace X] [CompactSpace X] (Φ : C(unitInterval × X, Circle)) :
    ∃ L : C(X, Circle), ∀ x, (L x) ^ 2 = Φ (1, x) * (Φ (0, x))⁻¹ := by
  refine lift (powMonoidHom 2 : Circle →* Circle) (continuous_pow 2)
    {z | (z : ℂ) ∈ Complex.slitPlane} ?_ (fun z => Circle.exp (Complex.arg z / 2)) ?_ ?_ Φ
  · exact (Complex.isOpen_slitPlane.preimage ccoe).mem_nhds (by simp)
  · intro z hz
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (fun z : Circle => Complex.arg (z : ℂ)) z :=
      ContinuousAt.comp (g := Complex.arg) (f := fun z : Circle => (z : ℂ))
        (Complex.continuousAt_arg hz) ccoe.continuousAt
    exact Circle.exp.continuous.continuousAt.comp (h1.div_const 2)
  · intro z _
    exact sq_half z

noncomputable def ES : Subgroup (unitInterval → Circle) where
  carrier := {f | Measurable fun x => (f x : ℂ)}
  mul_mem' := fun {a b} ha hb => by
    have : Measurable fun x => (a x : ℂ) * (b x : ℂ) := Measurable.mul ha hb
    exact this
  one_mem' := by
    have : Measurable fun _ : unitInterval => (1 : ℂ) := measurable_const
    exact this
  inv_mem' := fun {a} ha => by
    have : Measurable fun x => (a x : ℂ)⁻¹ := Measurable.inv ha
    exact this

/-- measurable circle valued functions -/
def E : Type := ES

noncomputable instance : CommGroup E := inferInstanceAs (CommGroup ES)

noncomputable def ev (f : E) (x : unitInterval) : ℂ := ((f.1 x : Circle) : ℂ)

theorem ev_mul (f g : E) (x) : ev (f * g) x = ev f x * ev g x := rfl
theorem ev_inv (f : E) (x) : ev f⁻¹ x = (ev f x)⁻¹ := rfl
theorem ev_one (x) : ev 1 x = 1 := rfl
theorem ev_div (f g : E) (x) : ev (f / g) x = ev f x / ev g x := by
  rw [div_eq_mul_inv, ev_mul, ev_inv, div_eq_mul_inv]
theorem ev_meas (f : E) : Measurable (ev f) := f.2
theorem ev_norm (f : E) (x) : ‖ev f x‖ = 1 := Circle.norm_coe _
theorem ev_ne (f : E) (x) : ev f x ≠ 0 := Circle.coe_ne_zero _
theorem E_ext {f g : E} (h : ∀ x, ev f x = ev g x) : f = g :=
  Subtype.ext (funext fun x => Circle.ext (h x))

theorem ev_int (f : E) : Integrable (ev f) volume :=
  Integrable.of_bound (ev_meas f).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => (ev_norm f x).le)

noncomputable def nrm (f : E) : ℝ := ∫ x, ‖ev f x - 1‖

theorem nrm_int (f : E) : Integrable (fun x => ‖ev f x - 1‖) volume :=
  ((ev_int f).sub (integrable_const 1)).norm

noncomputable def gs : GroupSeminorm E where
  toFun := nrm
  map_one' := by simp [nrm, ev_one]
  mul_le' := fun f g => by
    unfold nrm
    rw [← integral_add (nrm_int f) (nrm_int g)]
    refine integral_mono (nrm_int _) ((nrm_int f).add (nrm_int g)) fun x => ?_
    have e : ev (f * g) x - 1 = (ev f x - 1) + ev f x * (ev g x - 1) := by rw [ev_mul]; ring
    show ‖ev (f * g) x - 1‖ ≤ ‖ev f x - 1‖ + ‖ev g x - 1‖
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, ev_norm, one_mul]
  inv' := fun f => by
    unfold nrm
    congr 1
    funext x
    have e : ev f⁻¹ x - 1 = -((ev f x)⁻¹ * (ev f x - 1)) := by
      rw [ev_inv, mul_sub, inv_mul_cancel₀ (ev_ne f x)]; ring
    rw [e, norm_neg, norm_mul, norm_inv, ev_norm, inv_one, one_mul]

noncomputable instance : SeminormedCommGroup E := gs.toSeminormedCommGroup

theorem norm_def (f : E) : ‖f‖ = ∫ x, ‖ev f x - 1‖ := rfl

noncomputable def cE : Circle →* E where
  toFun z := ⟨fun _ => z, by
    have : Measurable fun _ : unitInterval => (z : ℂ) := measurable_const
    exact this⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem ev_cE (z : Circle) (x) : ev (cE z) x = z := rfl

theorem cont_cE : Continuous cE := by
  rw [continuous_iff_continuousAt]
  intro w
  refine tendsto_iff_norm_div_tendsto_zero.2 ?_
  have h : ∀ z, ‖cE z / cE w‖ = ‖(z : ℂ) / w - 1‖ := fun z => by
    simp only [norm_def, ev_div, ev_cE]; simp
  simp only [h]
  have hc : Continuous fun z : Circle => ‖(z : ℂ) / w - 1‖ := ((ccoe.div_const _).sub continuous_const).norm
  have := hc.tendsto w
  simpa using this

noncomputable def Jf (f : E) : ℂ := ∫ x, ev f x

theorem cont_Jf : Continuous Jf := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun f g => ?_)
  rw [NNReal.coe_one, one_mul, dist_eq_norm_div, norm_def, dist_eq_norm, Jf, Jf,
    ← integral_sub (ev_int f) (ev_int g)]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1
  funext x
  have e : ev f x - ev g x = ev g x * (ev (f / g) x - 1) := by
    rw [ev_div, mul_sub, mul_div_cancel₀ _ (ev_ne g x), mul_one]
  rw [e, norm_mul, ev_norm, one_mul]

theorem Jf_mul (f : E) (z : Circle) : Jf (f * cE z) = Jf f * z := by
  simp only [Jf, ev_mul, ev_cE]
  exact integral_mul_const _ _

theorem Jf_cE (z : Circle) : Jf (cE z) = z := by
  simp only [Jf, ev_cE]; simp

noncomputable def phase (w : ℂ) : Circle := Circle.exp (Complex.arg w)

theorem coe_phase {w : ℂ} (h : w ≠ 0) : (phase w : ℂ) = w / ‖w‖ := by
  have h1 : (‖w‖ : ℂ) ≠ 0 := by simpa using h
  rw [phase, Circle.coe_exp, eq_div_iff h1, mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I w

theorem phase_mul {w : ℂ} (h : w ≠ 0) (z : Circle) : phase (w * z) = phase w * z := by
  refine Circle.ext ?_
  rw [Circle.coe_mul, coe_phase h, coe_phase (mul_ne_zero h (Circle.coe_ne_zero z)), norm_mul,
    Circle.norm_coe, mul_one]
  ring

theorem phase_cont {w : ℂ} (h : w ≠ 0) : ContinuousAt phase w := by
  rw [circ_ind.continuousAt_iff]
  have h1 : (‖w‖ : ℂ) ≠ 0 := by simpa using h
  have h2 : ContinuousAt (fun w : ℂ => w / (‖w‖ : ℂ)) w :=
    continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt h1
  refine h2.congr ?_
  filter_upwards [isOpen_ne.mem_nhds h] with z hz
  exact (coe_phase hz).symm

noncomputable abbrev T : Subgroup E := cE.range
abbrev K : Type := E ⧸ T

noncomputable def Qm : E →* K := QuotientGroup.mk' T

theorem cont_Qm : Continuous Qm := continuous_quot_mk

theorem Qm_cE (z : Circle) : Qm (cE z) = 1 := (QuotientGroup.eq_one_iff _).2 ⟨z, rfl⟩

theorem Qm_eq_one {f : E} (h : Qm f = 1) : ∃ z, cE z = f := (QuotientGroup.eq_one_iff _).1 h

noncomputable def sec0 (f : E) : E :=
  open Classical in if Jf f = 0 then 1 else f * (cE (phase (Jf f)))⁻¹

theorem sec0_mul (f : E) (z : Circle) : sec0 (f * cE z) = sec0 f := by
  unfold sec0
  rw [Jf_mul]
  by_cases h : Jf f = 0
  · rw [h, zero_mul, if_pos rfl, if_pos rfl]
  · rw [if_neg h, if_neg (mul_ne_zero h (Circle.coe_ne_zero z)), phase_mul h, map_mul, mul_inv,
      mul_mul_mul_comm, mul_inv_cancel, mul_one]

noncomputable def sec (k : K) : E := Quotient.liftOn' k sec0 fun a b hab => by
  obtain ⟨z, hz⟩ := QuotientGroup.leftRel_apply.1 hab
  have : b = a * cE z := by rw [hz, mul_inv_cancel_left]
  rw [this, sec0_mul]

theorem lift_E {X : Type*} [TopologicalSpace X] [CompactSpace X] (Φ : C(unitInterval × X, K)) :
    ∃ L : C(X, E), ∀ x, Qm (L x) = Φ (1, x) * (Φ (0, x))⁻¹ := by
  have hop : IsOpen {f : E | Jf f ≠ 0} := isOpen_ne.preimage cont_Jf
  refine lift Qm cont_Qm (Qm '' {f | Jf f ≠ 0}) ?_ sec ?_ ?_ Φ
  · refine (QuotientGroup.isOpenQuotientMap_mk.isOpenMap _ hop).mem_nhds ⟨1, ?_, rfl⟩
    have : Jf 1 = 1 := by simp [Jf, ev_one]
    show Jf 1 ≠ 0
    rw [this]; exact one_ne_zero
  · rintro _ ⟨f, hf, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    refine (QuotientGroup.isOpenQuotientMap_mk (N := T)).continuousAt_comp_iff.1 ?_
    have h1 : ContinuousAt (fun f => phase (Jf f)) f :=
      ContinuousAt.comp (g := phase) (f := Jf) (phase_cont hf) cont_Jf.continuousAt
    have h2 : ContinuousAt (fun f => f * (cE (phase (Jf f)))⁻¹) f :=
      continuousAt_id.mul (ContinuousAt.comp (g := cE) (f := fun f => phase (Jf f))
        cont_cE.continuousAt h1).inv
    refine h2.congr ?_
    filter_upwards [hop.mem_nhds hf] with g hg
    have hg : Jf g ≠ 0 := hg
    show _ = sec0 g
    rw [sec0, if_neg hg]
  · rintro _ ⟨f, hf, rfl⟩
    have hf : Jf f ≠ 0 := hf
    show Qm (sec0 f) = Qm f
    rw [sec0, if_neg hf, map_mul, map_inv, Qm_cE, inv_one, mul_one]

theorem desc {Y : Type*} [TopologicalSpace Y] (f : C(Y, E)) (h : ∀ y, Qm (f y) = 1) :
    ∃ g : C(Y, Circle), ∀ y, cE (g y) = f y := by
  choose g hg using fun y => Qm_eq_one (h y)
  refine ⟨⟨g, ?_⟩, hg⟩
  rw [circ_ind.continuous_iff]
  refine (cont_Jf.comp f.continuous).congr fun y => ?_
  show Jf (f y) = g y
  rw [← hg y, Jf_cE]

/-- the disc -/
noncomputable def bE (s y : ℝ) : E :=
  ⟨fun x => open Classical in if (x : ℝ) < s ∨ 1 ≤ s then Circle.exp (2 * Real.pi * A.cl y) else 1, by
    classical
    have h1 : MeasurableSet {x : unitInterval | (x : ℝ) < s ∨ 1 ≤ s} :=
      (measurableSet_lt measurable_subtype_coe measurable_const).union (MeasurableSet.const _)
    have h2 : Measurable fun x : unitInterval =>
        if (x : ℝ) < s ∨ 1 ≤ s then (Circle.exp (2 * Real.pi * A.cl y) : ℂ) else 1 :=
      Measurable.ite h1 measurable_const measurable_const
    refine (congrArg Measurable (funext fun x => ?_)).mpr h2
    beta_reduce
    split_ifs <;> rfl⟩

theorem ev_bE_pos {s : ℝ} (y : ℝ) {x : unitInterval} (h : (x : ℝ) < s ∨ 1 ≤ s) :
    ev (bE s y) x = Circle.exp (2 * Real.pi * A.cl y) := by
  simp only [ev, bE, if_pos h]

theorem ev_bE_neg {s : ℝ} (y : ℝ) {x : unitInterval} (h : ¬ ((x : ℝ) < s ∨ 1 ≤ s)) :
    ev (bE s y) x = 1 := by
  simp only [ev, bE, if_neg h, Circle.coe_one]

theorem ev_bE_cont (p0 : ℝ × ℝ) (x : unitInterval) (h : (x : ℝ) ≠ p0.1) :
    ContinuousAt (fun p : ℝ × ℝ => ev (bE p.1 p.2) x) p0 := by
  rcases lt_or_gt_of_ne h with h | h
  · have h1 : Continuous fun p : ℝ × ℝ => (Circle.exp (2 * Real.pi * A.cl p.2) : ℂ) :=
      ccoe.comp (Circle.exp.continuous.comp (continuous_const.mul (A.cont_cl.comp continuous_snd)))
    refine h1.continuousAt.congr ?_
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h] with p hp
    exact (ev_bE_pos _ (Or.inl hp)).symm
  · refine (continuousAt_const (y := (1 : ℂ))).congr ?_
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h] with p hp
    have hp : p.1 < x := hp
    refine (ev_bE_neg _ ?_).symm
    have := x.2.2
    rintro (h1 | h1) <;> linarith

theorem cont_bE : Continuous fun p : ℝ × ℝ => bE p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  intro p0
  refine tendsto_iff_norm_div_tendsto_zero.2 ?_
  have h : ContinuousAt (fun p : ℝ × ℝ => ∫ x, ‖ev (bE p.1 p.2 / bE p0.1 p0.2) x - 1‖) p0 := by
    refine continuousAt_of_dominated (bound := fun _ => 2)
      (Filter.Eventually.of_forall fun p => (nrm_int _).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p => Filter.Eventually.of_forall fun x => ?_)
      (integrable_const _) ?_
    · rw [norm_norm]
      refine (norm_sub_le _ _).trans ?_
      rw [ev_norm, norm_one]; norm_num
    · have h1 : (volume : Measure unitInterval) {x | (x : ℝ) = p0.1} = 0 :=
        Set.Subsingleton.measure_zero (fun a ha b hb => Subtype.ext (Eq.trans ha (Eq.symm hb))) _
      have h2 : ∀ᵐ x : unitInterval, (x : ℝ) ≠ p0.1 := by
        rw [ae_iff]; simpa using h1
      filter_upwards [h2] with x hx
      simp only [ev_div]
      exact (((ev_bE_cont p0 x hx).div_const _).sub continuousAt_const).norm
  have h3 : (∫ x, ‖ev (bE p0.1 p0.2 / bE p0.1 p0.2) x - 1‖) = 0 := by
    rw [div_self']; simp [ev_one]
  have h4 := h.tendsto
  rw [h3] at h4
  exact h4

theorem bE_left (s y : ℝ) (h : s ≤ 0) : bE s y = 1 := E_ext fun x => by
  rw [ev_one, ev_bE_neg]
  have := x.2.1
  rintro (h1 | h1) <;> linarith

theorem bE_triv (s y : ℝ) (h : Circle.exp (2 * Real.pi * A.cl y) = 1) : bE s y = 1 := E_ext fun x => by
  by_cases h1 : (x : ℝ) < s ∨ 1 ≤ s
  · rw [ev_bE_pos y h1, h]; rfl
  · rw [ev_bE_neg y h1]; rfl

theorem bE_bot (s y : ℝ) (h : y ≤ 0) : bE s y = 1 :=
  bE_triv s y (by rw [A.cl_nonpos h, mul_zero, Circle.exp_zero])

theorem bE_top (s y : ℝ) (h : 1 ≤ y) : bE s y = 1 :=
  bE_triv s y (by rw [A.cl_one h, mul_one, Circle.exp_two_pi])

theorem bE_right (s y : ℝ) (h : 1 ≤ s) : bE s y = cE (Circle.exp (2 * Real.pi * A.cl y)) :=
  E_ext fun x => by rw [ev_bE_pos y (Or.inr h), ev_cE]

theorem goodK : Good (1 : Multiplicative ℚ →* K) (fun _ => 1) (fun _ => 1) (fun s y => Qm (bE s y)) where
  w_one := fun _ _ => rfl
  v_one := fun _ _ => rfl
  b_left := fun s y h => by rw [bE_left s y h, map_one]
  b_bot := fun s y h => by rw [bE_bot s y h, map_one]
  b_top := fun s y _ h => by rw [bE_top s y h, map_one]; simp
  b_right := fun s y h _ => by rw [bE_right s y h, Qm_cE]; simp
  cont_w := continuousOn_const
  cont_v := continuousOn_const
  cont_b := cont_Qm.comp cont_bE
  cont_h := by
    have : (fun p : ℝ × ℚ => hc (1 : Multiplicative ℚ →* K) (fun _ => 1) p.1 p.2) = fun _ => 1 := by
      funext p; simp [hc]
    rw [this]; exact continuous_const

abbrev B := {c : Fin 2 → unitInterval // c ∈ Cube.boundary (Fin 2)}

theorem side (γ : C(B, Circle)) (a b : unitInterval → unitInterval) (ha : Continuous a) (hb : Continuous b)
    (hB : ∀ t, ![a t, b t] ∈ Cube.boundary (Fin 2)) (g : unitInterval → ℂ) (hg : Continuous g)
    (hg0 : ∀ t, g t ≠ 0) (hs : ∀ t, (γ ⟨_, hB t⟩ : ℂ) ^ 2 = g t ^ 2) :
    (γ ⟨_, hB 1⟩ : ℂ) * g 0 = (γ ⟨_, hB 0⟩ : ℂ) * g 1 := by
  have hc : Continuous fun t => (γ ⟨_, hB t⟩ : ℂ) := by
    refine ccoe.comp (γ.continuous.comp (Continuous.subtype_mk (continuous_pi fun i => ?_) _))
    fin_cases i
    · exact ha
    · exact hb
  rcases isPreconnected_univ.eq_or_eq_neg_of_sq_eq hc.continuousOn hg.continuousOn
    (fun t _ => hs t) (fun {t} _ => hg0 t) with h | h
  · have h0 := h (mem_univ 0)
    have h1 := h (mem_univ 1)
    simp only at h0 h1
    rw [h0, h1]; ring
  · have h0 := h (mem_univ 0)
    have h1 := h (mem_univ 1)
    simp only [Pi.neg_apply] at h0 h1
    rw [h0, h1]; ring

theorem no_root (γ : C(B, Circle)) (h : ∀ c : B, cE (γ c ^ 2) = bE (c.1 0) (c.1 1)) : False := by
  have key : ∀ c : B, (γ c : ℂ) ^ 2 = ev (bE (c.1 0) (c.1 1)) 0 := fun c => by
    rw [← h c, ev_cE, Circle.coe_pow]
  have b1 : ∀ t : unitInterval, ![0, t] ∈ Cube.boundary (Fin 2) := fun t => ⟨0, Or.inl rfl⟩
  have b2 : ∀ t : unitInterval, ![t, 0] ∈ Cube.boundary (Fin 2) := fun t => ⟨1, Or.inl rfl⟩
  have b3 : ∀ t : unitInterval, ![t, 1] ∈ Cube.boundary (Fin 2) := fun t => ⟨1, Or.inr rfl⟩
  have b4 : ∀ t : unitInterval, ![1, t] ∈ Cube.boundary (Fin 2) := fun t => ⟨0, Or.inr rfl⟩
  have h1 := side γ (fun _ => 0) id continuous_const continuous_id b1 (fun _ => 1) continuous_const
    (fun _ => one_ne_zero) (fun t => by
      refine (key _).trans ?_
      show ev (bE ((0 : unitInterval) : ℝ) (t : ℝ)) 0 = _
      rw [bE_left _ _ (show ((0 : unitInterval) : ℝ) ≤ 0 from le_rfl), ev_one, one_pow])
  have h2 := side γ id (fun _ => 0) continuous_id continuous_const b2 (fun _ => 1) continuous_const
    (fun _ => one_ne_zero) (fun t => by
      refine (key _).trans ?_
      show ev (bE (t : ℝ) ((0 : unitInterval) : ℝ)) 0 = _
      rw [bE_bot _ _ (show ((0 : unitInterval) : ℝ) ≤ 0 from le_rfl), ev_one, one_pow])
  have h3 := side γ id (fun _ => 1) continuous_id continuous_const b3 (fun _ => 1) continuous_const
    (fun _ => one_ne_zero) (fun t => by
      refine (key _).trans ?_
      show ev (bE (t : ℝ) ((1 : unitInterval) : ℝ)) 0 = _
      rw [bE_top _ _ (show 1 ≤ ((1 : unitInterval) : ℝ) from le_rfl), ev_one, one_pow])
  have h4 := side γ (fun _ => 1) id continuous_const continuous_id b4
    (fun t => Complex.exp (Real.pi * (t : ℝ) * Complex.I)) (by fun_prop)
    (fun _ => Complex.exp_ne_zero _) (fun t => by
      refine (key _).trans ?_
      show ev (bE ((1 : unitInterval) : ℝ) (t : ℝ)) 0 = _
      rw [bE_right _ _ (show 1 ≤ ((1 : unitInterval) : ℝ) from le_rfl), ev_cE, Circle.coe_exp, ← Complex.exp_nat_mul]
      have : A.cl (t : ℝ) = t := by
        rw [A.cl, min_eq_left t.2.2, max_eq_right t.2.1]
      show Complex.exp (((2 * Real.pi * A.cl (t : ℝ) : ℝ) : ℂ) * Complex.I) = _
      rw [this]
      congr 1
      push_cast; ring)
  simp only [id, mul_one] at h1 h2 h3 h4
  have e0 : Complex.exp (Real.pi * ((0 : unitInterval) : ℝ) * Complex.I) = 1 := by simp
  have e1 : Complex.exp (Real.pi * ((1 : unitInterval) : ℝ) * Complex.I) = -1 := by
    simp [Complex.exp_pi_mul_I]
  rw [e0, e1, mul_one] at h4
  have hne := Circle.coe_ne_zero (γ ⟨_, b1 0⟩)
  have h5 : (γ ⟨_, b4 1⟩ : ℂ) = γ ⟨_, b1 0⟩ := h3.trans h1
  have h6 : (γ ⟨_, b4 0⟩ : ℂ) = γ ⟨_, b1 0⟩ := h2
  rw [h5, h6] at h4
  have : (2 : ℂ) * γ ⟨_, b1 0⟩ = 0 := by linear_combination h4
  rcases mul_eq_zero.1 this with h7 | h7
  · exact two_ne_zero h7
  · exact hne h7

theorem closed_bd : IsClosed (Cube.boundary (Fin 2)) := by
  have : Cube.boundary (Fin 2) =
      ⋃ i : Fin 2, ({y | y i = 0} ∪ {y | y i = 1} : Set (Fin 2 → unitInterval)) := by
    ext y; simp [Cube.boundary]
  rw [this]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const)

instance : CompactSpace B := isCompact_iff_compactSpace.1 closed_bd.isCompact

theorem comm_id {M : Type*} [CommGroup M] (b p l t : M) :
    p ^ 2 * l * (b⁻¹ * p ^ 2 * l * t⁻¹)⁻¹ * t⁻¹ = b := by
  have : ∀ x : M, x * (b⁻¹ * x * t⁻¹)⁻¹ * t⁻¹ = b := fun x => by
    rw [mul_inv, mul_inv, inv_inv, inv_inv, mul_comm b, ← mul_assoc, mul_inv_cancel_left,
      mul_inv_cancel_right]
  rw [mul_assoc b⁻¹]
  exact this _

theorem comm_id2 {M : Type*} [CommGroup M] (x y : M) :
    x⁻¹ * y * (x * y⁻¹ * (y * y⁻¹)⁻¹) = 1 := by
  rw [mul_inv_cancel, inv_one, mul_one, mul_mul_mul_comm, inv_mul_cancel, mul_inv_cancel, one_mul]

theorem no_sq (p : C(Fin 2 → unitInterval, K)) (h : C(unitInterval × (Fin 2 → unitInterval), K))
    (h0 : ∀ c, h (0, c) = p c ^ 2) (h1 : ∀ c, h (1, c) = Qm (bE (c 0) (c 1)))
    (hp : ∀ c ∈ Cube.boundary (Fin 2), p c = 1)
    (hb : ∀ t, ∀ c ∈ Cube.boundary (Fin 2), h (t, c) = 1) : False := by
  have hz : (fun _ : Fin 2 => (0 : unitInterval)) ∈ Cube.boundary (Fin 2) := ⟨0, Or.inl rfl⟩
  have hm : Continuous fun q : unitInterval × (Fin 2 → unitInterval) => fun i => q.1 * q.2 i := by
    fun_prop
  obtain ⟨P, hP⟩ := lift_E ⟨fun q : unitInterval × (Fin 2 → unitInterval) =>
    p (fun i => q.1 * q.2 i), p.continuous.comp hm⟩
  have hP : ∀ c, Qm (P c) = p c := fun c => by
    rw [hP c]
    simp only [ContinuousMap.coe_mk, one_mul, zero_mul]
    rw [hp _ hz, inv_one, mul_one]
  obtain ⟨L, hL⟩ := lift_E ⟨fun q : unitInterval × (unitInterval × (Fin 2 → unitInterval)) =>
    h (q.1 * q.2.1, q.2.2), h.continuous.comp (by fun_prop)⟩
  have hL : ∀ s c, Qm (L (s, c)) = h (s, c) * (h (0, c))⁻¹ := fun s c => by
    rw [hL (s, c)]
    simp only [ContinuousMap.coe_mk, one_mul, zero_mul]
  obtain ⟨l, hl⟩ := desc (⟨fun q : unitInterval × B => L (q.1, q.2.1), L.continuous.comp (by fun_prop)⟩ :
    C(unitInterval × B, E)) (fun q => by
      show Qm (L (q.1, q.2.1)) = 1
      rw [hL, hb _ _ q.2.2, hb _ _ q.2.2, inv_one, mul_one])
  have hl : ∀ t (c : B), cE (l (t, c)) = L (t, c.1) := fun t c => hl (t, c)
  obtain ⟨r, hr⟩ := sqrt_lift l
  have cb : Continuous fun c : Fin 2 → unitInterval => bE (c 0) (c 1) :=
    cont_bE.comp (f := fun c : Fin 2 → unitInterval => ((c 0 : ℝ), (c 1 : ℝ))) (by fun_prop)
  have cL : ∀ t, Continuous fun c : Fin 2 → unitInterval => L (t, c) := fun t =>
    L.continuous.comp (by fun_prop)
  obtain ⟨τ, hτ⟩ := desc (⟨fun c => (bE (c 0) (c 1))⁻¹ * P c ^ 2 * (L (1, c) * (L (0, c))⁻¹),
    (cb.inv.mul (P.continuous.pow 2)).mul ((cL 1).mul (cL 0).inv)⟩ : C(Fin 2 → unitInterval, E))
    (fun c => by
      show Qm ((bE (c 0) (c 1))⁻¹ * P c ^ 2 * (L (1, c) * (L (0, c))⁻¹)) = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_pow, hP, hL, hL, ← h1 c, h0 c]
      exact comm_id2 _ _)
  have hτ : ∀ c, cE (τ c) = (bE (c 0) (c 1))⁻¹ * P c ^ 2 * (L (1, c) * (L (0, c))⁻¹) := hτ
  obtain ⟨k, hk⟩ := sqrt_lift ⟨fun q : unitInterval × (Fin 2 → unitInterval) =>
    τ (fun i => q.1 * q.2 i), τ.continuous.comp hm⟩
  have hk : ∀ c, k c ^ 2 = τ c * (τ fun _ => 0)⁻¹ := fun c => by
    rw [hk c]
    simp only [ContinuousMap.coe_mk, one_mul, zero_mul]
  obtain ⟨o, ho⟩ := desc (⟨fun c : B => P c.1, P.continuous.comp continuous_subtype_val⟩ : C(B, E))
    (fun c => by
      show Qm (P c.1) = 1
      rw [hP, hp _ c.2])
  have ho : ∀ c : B, cE (o c) = P c.1 := ho
  obtain ⟨a, ha⟩ : ∃ a : Circle, a ^ 2 = τ fun _ => 0 := ⟨_, sq_half _⟩
  refine no_root ⟨fun c : B => o c * r c * (k c.1)⁻¹ * a⁻¹,
    ((o.continuous.mul r.continuous).mul (k.continuous.comp continuous_subtype_val).inv).mul
      continuous_const⟩ fun c => ?_
  show cE ((o c * r c * (k c.1)⁻¹ * a⁻¹) ^ 2) = _
  rw [mul_pow, mul_pow, mul_pow, inv_pow, inv_pow, hr, hk, ha]
  simp only [map_mul, map_inv, map_pow]
  rw [ho, hl, hl, hτ]
  exact comm_id _ _ _ _

abbrev H : Type u := OMA.S_mo_330388.PushoutGroup (MulEquiv.refl PMC.G.{u})

theorem fac (x : ℚ) : OMA.S_mo_330388.rationalFactor (MulEquiv.refl PMC.G.{u}) x =
    gq (Multiplicative.ofAdd x) := rfl

noncomputable def th : H.{u} →* K :=
  QuotientGroup.lift _ (mk.{u} (1 : Multiplicative ℚ →* K) (fun _ => 1) (fun _ => 1) (fun s y => Qm (bE s y)))
    (by
      intro x hx
      have : Subgroup.normalClosure (Set.range (OMA.S_mo_330388.rationalFactor (MulEquiv.refl PMC.G.{u}))) ≤
          (mk.{u} (1 : Multiplicative ℚ →* K) (fun _ => 1) (fun _ => 1) (fun s y => Qm (bE s y))).ker := by
        refine Subgroup.normalClosure_le_normal ?_
        rintro _ ⟨x, rfl⟩
        rw [fac]
        show mk.{u} _ _ _ _ _ = 1
        rw [mk_gq]; rfl
      exact this hx)

theorem cont_th : Continuous th.{u} := by
  rw [← QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff]
  exact mk_cont goodK

noncomputable def cls : G.{u} →* H.{u} := QuotientGroup.mk' _

theorem cont_cls : Continuous cls.{u} := continuous_quot_mk

theorem th_gb (s y : ℝ) : th.{u} (cls (gb s y)) = Qm (bE s y) := mk_gb goodK s y

theorem cls_gq (x : ℚ) : cls.{u} (gq (Multiplicative.ofAdd x)) = 1 :=
  (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨x, rfl⟩)

theorem cls_bd (c : Fin 2 → unitInterval) (hc : c ∈ Cube.boundary (Fin 2)) :
    cls.{u} (gb (c 0) (c 1)) = 1 := by
  by_cases h1 : (c 0 : ℝ) ≤ 0
  · rw [gb_left _ _ h1, map_one]
  by_cases h2 : (c 1 : ℝ) ≤ 0
  · rw [gb_bot _ _ h2, map_one]
  rw [not_le] at h1 h2
  obtain ⟨i, hi⟩ := hc
  fin_cases i
  · rcases hi with hi | hi
    · have hi : c 0 = 0 := hi
      rw [hi] at h1; exact absurd h1 (lt_irrefl _)
    · have hi : c 0 = 1 := hi
      rw [gb_right _ _ (by rw [hi]; exact le_rfl) h2, map_mul, map_mul, cls_gq, mul_one, map_inv,
        mul_inv_cancel]
  · rcases hi with hi | hi
    · have hi : c 1 = 0 := hi
      rw [hi] at h2; exact absurd h2 (lt_irrefl _)
    · have hi : c 1 = 1 := hi
      rw [gb_top _ _ h1 (by rw [hi]; exact le_rfl), map_mul, map_mul, cls_gq, mul_one, map_inv,
        mul_inv_cancel]

noncomputable def loop : GenLoop (Fin 2) H.{u} (1 ^ 2) :=
  ⟨⟨fun c => cls (gb (c 0) (c 1)), cont_cls.comp (A.cont_gb (by fun_prop) (by fun_prop))⟩,
    fun c hc => (cls_bd c hc).trans (one_pow 2).symm⟩

end D

theorem not_weakH : ¬ OMA.S_mo_330388.PowerIsWeakEquivalence
    (OMA.S_mo_330388.PushoutGroup (MulEquiv.refl PMC.G.{u})) 2 := by
  intro hw
  obtain ⟨p, ⟨h⟩⟩ := (hw 1 2).2 D.loop
  refine D.no_sq ⟨fun c => D.th (p.val c), D.cont_th.comp p.val.continuous⟩
    ⟨fun q => D.th (h q), D.cont_th.comp h.continuous⟩ (fun c => ?_) (fun c => ?_) (fun c hc => ?_)
    (fun t c hc => ?_)
  · show D.th (h (0, c)) = D.th (p.val c) ^ 2
    rw [h.apply_zero, ← map_pow]; rfl
  · show D.th (h (1, c)) = _
    rw [h.apply_one]
    exact D.th_gb _ _
  · show D.th (p.val c) = 1
    rw [p.property c hc, map_one]
  · show D.th (h (t, c)) = 1
    rw [h.eq_fst t hc]
    show D.th (p.val c ^ 2) = 1
    rw [p.property c hc, one_pow, map_one]

end PMC


namespace PMC

namespace B

abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℝ

def E (a : ℝ) : SL := ⟨!![1, a; 0, 1], by simp [Matrix.det_fin_two]⟩

def F (b : ℝ) : SL := ⟨!![1, 0; b, 1], by simp [Matrix.det_fin_two]⟩

noncomputable def D (a : ℝ) : SL :=
  open Classical in
  if h : a = 0 then 1 else ⟨!![a, 0; 0, a⁻¹], by simp [Matrix.det_fin_two, h]⟩

theorem sl_ext {A B : SL} (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0)
    (h11 : A 1 1 = B 1 1) : A = B := by
  refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

theorem mul_e (A B : SL) (i j : Fin 2) : (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem E00 (a : ℝ) : E a 0 0 = 1 := rfl
@[simp] theorem E01 (a : ℝ) : E a 0 1 = a := rfl
@[simp] theorem E10 (a : ℝ) : E a 1 0 = 0 := rfl
@[simp] theorem E11 (a : ℝ) : E a 1 1 = 1 := rfl
@[simp] theorem F00 (a : ℝ) : F a 0 0 = 1 := rfl
@[simp] theorem F01 (a : ℝ) : F a 0 1 = 0 := rfl
@[simp] theorem F10 (a : ℝ) : F a 1 0 = a := rfl
@[simp] theorem F11 (a : ℝ) : F a 1 1 = 1 := rfl

theorem o00 : (1 : SL) 0 0 = 1 := by simp
theorem o01 : (1 : SL) 0 1 = 0 := by simp
theorem o10 : (1 : SL) 1 0 = 0 := by simp
theorem o11 : (1 : SL) 1 1 = 1 := by simp

theorem E_zero : E 0 = 1 := by
  apply sl_ext <;> simp

theorem F_zero : F 0 = 1 := by
  apply sl_ext <;> simp

theorem E_add (a b : ℝ) : E (a + b) = E a * E b := by
  apply sl_ext <;> simp only [mul_e, E00, E01, E10, E11] <;> ring

theorem F_add (a b : ℝ) : F (a + b) = F a * F b := by
  apply sl_ext <;> simp only [mul_e, F00, F01, F10, F11] <;> ring

theorem E_inv (a : ℝ) : (E a)⁻¹ = E (-a) := by
  rw [inv_eq_iff_mul_eq_one, ← E_add, add_neg_cancel, E_zero]

theorem F_inv (a : ℝ) : (F a)⁻¹ = F (-a) := by
  rw [inv_eq_iff_mul_eq_one, ← F_add, add_neg_cancel, F_zero]

theorem D_one : D 1 = 1 := by
  apply sl_ext <;> simp [D]

theorem D_conj (a x : ℝ) (h : a ≠ 0) : D a * E x * (D a)⁻¹ = E (a ^ 2 * x) := by
  rw [mul_inv_eq_iff_eq_mul]
  have d00 : D a 0 0 = a := by simp [D, h]
  have d01 : D a 0 1 = 0 := by simp [D, h]
  have d10 : D a 1 0 = 0 := by simp [D, h]
  have d11 : D a 1 1 = a⁻¹ := by simp [D, h]
  apply sl_ext <;> simp only [mul_e, E00, E01, E10, E11, d00, d01, d10, d11] <;> field_simp <;> ring

theorem contE {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) :
    Continuous fun x => E (f x) := by
  refine Matrix.SpecialLinearGroup.isClosedEmbedding_val.isInducing.continuous_iff.2 ?_
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact continuous_const
  · exact hf
  · exact continuous_const
  · exact continuous_const

theorem contF {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) :
    Continuous fun x => F (f x) := by
  refine Matrix.SpecialLinearGroup.isClosedEmbedding_val.isInducing.continuous_iff.2 ?_
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact continuous_const
  · exact continuous_const
  · exact hf
  · exact continuous_const

theorem contD {d : ℝ → ℝ} {s : Set ℝ} (hd : ContinuousOn d s) (h0 : ∀ t ∈ s, d t ≠ 0) :
    ContinuousOn (fun t => D (d t)) s := by
  have h : ContinuousOn (fun t => (!![d t, 0; 0, (d t)⁻¹] : Matrix (Fin 2) (Fin 2) ℝ)) s := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    fin_cases i <;> fin_cases j
    · exact hd
    · exact continuousOn_const
    · exact continuousOn_const
    · exact hd.inv₀ h0
  refine Matrix.SpecialLinearGroup.isClosedEmbedding_val.isInducing.continuousOn_iff.2
    (h.congr fun t ht => ?_)
  have h1 : D (d t) = ⟨!![d t, 0; 0, (d t)⁻¹], by simp [Matrix.det_fin_two, h0 t ht]⟩ :=
    dif_neg (h0 t ht)
  exact congrArg Subtype.val h1

def Eh : Multiplicative ℚ →* SL where
  toFun q := E ((Multiplicative.toAdd q : ℚ) : ℝ)
  map_one' := by simp [E_zero]
  map_mul' a b := by simp [E_add]

theorem Eh_apply (q : ℚ) : Eh (Multiplicative.ofAdd q) = E (q : ℝ) := rfl

noncomputable def cl (ε t : ℝ) : ℝ := max 0 (min 1 (t / ε))

theorem cl_nonpos {ε t : ℝ} (hε : 0 < ε) (h : t ≤ 0) : cl ε t = 0 :=
  max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg h hε.le))

theorem cl_pos {ε t : ℝ} (hε : 0 < ε) (h : 0 < t) : 0 < cl ε t :=
  lt_max_of_lt_right (lt_min one_pos (div_pos h hε))

theorem cl_one {ε t : ℝ} (hε : 0 < ε) (h : ε ≤ t) : cl ε t = 1 := by
  have : 1 ≤ t / ε := (one_le_div hε).2 h
  simp [cl, min_eq_left this]

theorem cl_cont (ε : ℝ) : Continuous (cl ε) :=
  continuous_const.max (continuous_const.min (continuous_id.div_const ε))

noncomputable def wf (ε : ℝ) (U : ℝ → SL) (t : ℝ) : SL := U t * D (cl ε t)

noncomputable def bf (ε : ℝ) (U V : ℝ → SL) (ζ : ℝ × ℝ → ℝ) (P : ℝ × ℝ → SL) (s y : ℝ) : SL :=
  V s * U y * E (cl ε s ^ 2 * cl ε y ^ 2 * ζ (s, y)) * (U y)⁻¹ * (V s)⁻¹ * P (s, y)

theorem wf_conj {ε : ℝ} (hε : 0 < ε) (U : ℝ → SL) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    wf ε U t * E x * (wf ε U t)⁻¹ = U t * E (cl ε t ^ 2 * x) * (U t)⁻¹ := by
  rw [← D_conj _ _ (cl_pos hε ht).ne', wf]
  group

theorem hc_wf {ε : ℝ} (hε : 0 < ε) (U : ℝ → SL) (t : ℝ) (x : ℚ) :
    hc Eh (wf ε U) t x = U t * E (cl ε t ^ 2 * x) * (U t)⁻¹ := by
  unfold hc
  split_ifs with h
  · simp [cl_nonpos hε h, E_zero]
  · rw [Eh_apply, wf_conj hε U (not_le.1 h)]

theorem good {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {U V : ℝ → SL} {ζ : ℝ × ℝ → ℝ} {P : ℝ × ℝ → SL}
    (hU : Continuous U) (hV : Continuous V) (hζ : Continuous ζ) (hP : Continuous P)
    (U1 : ∀ t ∉ Ioo (0:ℝ) 1, U t = 1) (V1 : ∀ t ∉ Ioo (0:ℝ) 1, V t = 1)
    (ζ1 : ∀ p ∉ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1, ζ p = 1)
    (P1 : ∀ p ∉ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1, P p = 1) :
    Good Eh (wf ε U) (wf ε V) (bf ε U V ζ P) := by
  have n1 : ∀ t : ℝ, 1 ≤ t → t ∉ Ioo (0:ℝ) 1 := fun t h h' => absurd h'.2 (not_lt.2 h)
  have n0 : ∀ t : ℝ, t ≤ 0 → t ∉ Ioo (0:ℝ) 1 := fun t h h' => absurd h'.1 (not_lt.2 h)
  have c1 : ∀ t : ℝ, 1 ≤ t → cl ε t = 1 := fun t h => cl_one hε (hε1.trans h)
  constructor
  · intro t h
    rw [wf, U1 t (n1 t h), c1 t h, D_one, one_mul]
  · intro t h
    rw [wf, V1 t (n1 t h), c1 t h, D_one, one_mul]
  · intro s y h
    rw [bf, P1 (s, y) (fun h' => n0 s h h'.1), cl_nonpos hε h]
    simp [E_zero]
  · intro s y h
    rw [bf, P1 (s, y) (fun h' => n0 y h h'.2), cl_nonpos hε h]
    simp [E_zero]
  · intro s y hs h
    rw [Eh_apply, wf_conj hε V hs, bf, P1 (s, y) (fun h' => n1 y h h'.2),
      ζ1 (s, y) (fun h' => n1 y h h'.2), c1 y h, U1 y (n1 y h)]
    simp
  · intro s y h hy
    rw [Eh_apply, wf_conj hε U hy, bf, P1 (s, y) (fun h' => n1 s h h'.1),
      ζ1 (s, y) (fun h' => n1 s h h'.1), c1 s h, V1 s (n1 s h)]
    simp
  · exact hU.continuousOn.mul (contD (cl_cont ε).continuousOn fun t ht => (cl_pos hε ht).ne')
  · exact hV.continuousOn.mul (contD (cl_cont ε).continuousOn fun t ht => (cl_pos hε ht).ne')
  · have h1 := (cl_cont ε).comp (continuous_fst (X := ℝ) (Y := ℝ))
    have h2 := (cl_cont ε).comp (continuous_snd (X := ℝ) (Y := ℝ))
    have h3 := contE (((h1.pow 2).mul (h2.pow 2)).mul hζ)
    have h4 := hV.comp (continuous_fst (X := ℝ) (Y := ℝ))
    have h5 := hU.comp (continuous_snd (X := ℝ) (Y := ℝ))
    exact ((((h4.mul h5).mul h3).mul h5.inv).mul h4.inv).mul hP
  · have h1 := (cl_cont ε).comp (continuous_fst (X := ℝ) (Y := ℚ))
    have h2 := Rat.continuous_coe_real.comp (continuous_snd (X := ℝ) (Y := ℚ))
    have h3 := contE ((h1.pow 2).mul h2)
    have h5 := hU.comp (continuous_fst (X := ℝ) (Y := ℚ))
    exact ((h5.mul h3).mul h5.inv).congr fun p => (hc_wf hε U p.1 p.2).symm

theorem interp0 {X : Type*} [TopologicalSpace X] [NormalSpace X] [T1Space X] {O : Set X}
    (hO : IsOpen O) (f : X → ℝ) (S : Finset X) : (∀ x ∈ S, x ∈ O) →
    ∃ g : X → ℝ, Continuous g ∧ (∀ x ∈ S, g x = f x) ∧ ∀ x ∉ O, g x = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨fun _ => 0, continuous_const, by simp, by simp⟩
  | insert a S ha ih =>
    intro h
    obtain ⟨g, g1, g2, g3⟩ := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    obtain ⟨φ, p1, p2, -⟩ := exists_continuous_zero_one_of_isClosed
      (s := Oᶜ ∪ (S : Set X)) (t := {a}) (hO.isClosed_compl.union S.finite_toSet.isClosed)
      isClosed_singleton (by
        rw [Set.disjoint_singleton_right]
        rintro (h' | h')
        · exact h' (h a (Finset.mem_insert_self a S))
        · exact ha h')
    have p2' : φ a = 1 := p2 rfl
    refine ⟨fun x => g x + (f a - g a) * φ x, g1.add (continuous_const.mul φ.continuous), ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · simp only [p2']; ring
      · have : φ x = 0 := p1 (Or.inr hx)
        simp only [this, g2 x hx]; ring
    · intro x hx
      have : φ x = 0 := p1 (Or.inl hx)
      simp only [this, g3 x hx]; ring

theorem interp {Z X : Type*} [TopologicalSpace X] [NormalSpace X] [T1Space X] {O : Set X}
    (hO : IsOpen O) (j : Z → X) (hj : Function.Injective j) (hjO : ∀ z, j z ∈ O) {S : Set Z}
    (hS : S.Finite) (f : Z → ℝ) :
    ∃ g : X → ℝ, Continuous g ∧ (∀ z ∈ S, g (j z) = f z) ∧ ∀ x ∉ O, g x = 0 := by
  classical
  obtain ⟨g, g1, g2, g3⟩ := interp0 hO (Function.extend j f 0) (hS.toFinset.image j) (by
    intro x hx
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hx
    exact hjO z)
  refine ⟨g, g1, fun z hz => ?_, g3⟩
  rw [g2 _ (Finset.mem_image_of_mem j (hS.mem_toFinset.2 hz)), hj.extend_apply]

theorem interpM {Z X : Type*} [TopologicalSpace X] [NormalSpace X] [T1Space X] {O : Set X}
    (hO : IsOpen O) (j : Z → X) (hj : Function.Injective j) (hjO : ∀ z, j z ∈ O) {S : Set Z}
    (hS : S.Finite) (a b c : Z → ℝ) :
    ∃ U : X → SL, Continuous U ∧ (∀ z ∈ S, U (j z) = E (a z) * F (b z) * E (c z)) ∧
      ∀ x ∉ O, U x = 1 := by
  obtain ⟨g, g1, g2, g3⟩ := interp hO j hj hjO hS a
  obtain ⟨h, h1, h2, h3⟩ := interp hO j hj hjO hS b
  obtain ⟨k, k1, k2, k3⟩ := interp hO j hj hjO hS c
  refine ⟨fun x => E (g x) * F (h x) * E (k x), ((contE g1).mul (contF h1)).mul (contE k1),
    fun z hz => ?_, fun x hx => ?_⟩
  · simp only [g2 z hz, h2 z hz, k2 z hz]
  · simp only [g3 x hx, h3 x hx, k3 x hx, E_zero, F_zero, one_mul]

theorem eps {S : Set (Ioo (0:ℝ) 1)} (hS : S.Finite) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ t ∈ S, ε ≤ t.1 := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, le_rfl, by simp⟩
  | @insert a S _ _ ih =>
    obtain ⟨ε, h1, h2, h3⟩ := ih
    refine ⟨min ε a.1, lt_min h1 a.2.1, (min_le_left _ _).trans h2, ?_⟩
    rintro t (rfl | ht)
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h3 t ht)

theorem gx_w (t : Ioo (0:ℝ) 1) : gx.{u} (Sum.inl (Sum.inl t)) = gw t.1 := by
  unfold gw
  rw [dif_pos t.2]

theorem gx_v (t : Ioo (0:ℝ) 1) : gx.{u} (Sum.inl (Sum.inr t)) = gv t.1 := by
  unfold gv
  rw [dif_pos t.2]

theorem gx_b (p : Ioo (0:ℝ) 1 × Ioo (0:ℝ) 1) : gx.{u} (Sum.inr p) = gb p.1.1 p.2.1 := by
  have h1 : ¬ (p.1.1 ≤ 0 ∨ p.2.1 ≤ 0) := by rintro (h1 | h1) <;> linarith [p.1.2.1, p.2.2.1]
  unfold gb
  rw [if_neg h1, if_neg (not_le.2 p.2.2.2), if_neg (not_le.2 p.1.2.2), dif_pos (And.intro p.1.2 p.2.2)]

theorem rep {S : Set Gen} (hS : S.Finite) (a b c : Gen → ℝ) :
    ∃ φ : G.{u} →* SL, Continuous φ ∧ (∀ q : ℚ, φ (gq (Multiplicative.ofAdd q)) = E q) ∧
      ∀ x ∈ S, φ (gx x) = E (a x) * F (b x) * E (c x) := by
  have iw : Function.Injective fun t : Ioo (0:ℝ) 1 => (Sum.inl (Sum.inl t) : Gen) :=
    Sum.inl_injective.comp Sum.inl_injective
  have iv : Function.Injective fun t : Ioo (0:ℝ) 1 => (Sum.inl (Sum.inr t) : Gen) :=
    Sum.inl_injective.comp Sum.inr_injective
  have ib : Function.Injective fun p : Ioo (0:ℝ) 1 × Ioo (0:ℝ) 1 => (Sum.inr p : Gen) :=
    Sum.inr_injective
  have fw := hS.preimage iw.injOn
  have fv := hS.preimage iv.injOn
  have fb := hS.preimage ib.injOn
  obtain ⟨ε, e0, e1, e2⟩ := eps (fw.union fv)
  have j2 : Function.Injective fun p : Ioo (0:ℝ) 1 × Ioo (0:ℝ) 1 => (p.1.1, p.2.1) := by
    rintro ⟨p, q⟩ ⟨p', q'⟩ h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have o2 : IsOpen (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) := isOpen_Ioo.prod isOpen_Ioo
  obtain ⟨U, u1, u2, u3⟩ := interpM (isOpen_Ioo (a := (0:ℝ)) (b := 1)) Subtype.val
    Subtype.val_injective (fun z => z.2) fw (fun t => a (Sum.inl (Sum.inl t)))
    (fun t => b (Sum.inl (Sum.inl t))) (fun t => c (Sum.inl (Sum.inl t)))
  obtain ⟨V, v1, v2, v3⟩ := interpM (isOpen_Ioo (a := (0:ℝ)) (b := 1)) Subtype.val
    Subtype.val_injective (fun z => z.2) fv (fun t => a (Sum.inl (Sum.inr t)))
    (fun t => b (Sum.inl (Sum.inr t))) (fun t => c (Sum.inl (Sum.inr t)))
  obtain ⟨P, p1, p2, p3⟩ := interpM o2 (fun p : Ioo (0:ℝ) 1 × Ioo (0:ℝ) 1 => (p.1.1, p.2.1)) j2
    (fun z => ⟨z.1.2, z.2.2⟩) fb (fun t => a (Sum.inr t))
    (fun t => b (Sum.inr t)) (fun t => c (Sum.inr t))
  obtain ⟨z, z1, z2, z3⟩ := interp o2 (fun p : Ioo (0:ℝ) 1 × Ioo (0:ℝ) 1 => (p.1.1, p.2.1)) j2
    (fun z => ⟨z.1.2, z.2.2⟩) fb (fun _ => 1)
  have H := good e0 e1 u1 v1 (continuous_const.sub z1 : Continuous fun p => 1 - z p) p1 u3 v3
    (fun p hp => by simp [z3 p hp]) p3
  refine ⟨mk Eh (wf ε U) (wf ε V) (bf ε U V (fun p => 1 - z p) P), mk_cont H, fun q => ?_, ?_⟩
  · rw [mk_gq, Eh_apply]
  · rintro ((t | t) | p) hx
    · rw [gx_w, mk_gw' _ _ _ _ _ t.2, wf, cl_one e0 (e2 t (Or.inl hx)), D_one, mul_one]
      exact u2 t hx
    · rw [gx_v, mk_gv' _ _ _ _ _ t.2, wf, cl_one e0 (e2 t (Or.inr hx)), D_one, mul_one]
      exact v2 t hx
    · have hz : z (p.1.1, p.2.1) = 1 := z2 p hx
      rw [gx_b, mk_gb' _ _ _ _ _ _ p.1.2 p.2.2, bf, hz, sub_self, mul_zero, E_zero, ← p2 p hx]
      group

end B

theorem embG : IsEmbedding (OMA.S_mo_330388.rationalFactor (X := ULift.{u} Gen)
    (MulEquiv.refl G.{u})) := by
  obtain ⟨φ, h1, h2, -⟩ := B.rep.{u} (S := ∅) Set.finite_empty 0 0 0
  have hc : Continuous fun q : ℚ => gq.{u} (Multiplicative.ofAdd q) := by
    have := goodG.{u}.cont_h.comp (Continuous.prodMk (continuous_const (y := (1:ℝ))) continuous_id)
    refine this.congr fun q => ?_
    simp [hc, gw_one]
  have he : IsEmbedding (fun a : ℝ => B.E a) := by
    refine Function.LeftInverse.isEmbedding (f := fun A : B.SL => A 0 1) (fun a => rfl) ?_
      (B.contE continuous_id)
    fun_prop
  refine IsEmbedding.of_comp (f := OMA.S_mo_330388.rationalFactor (X := ULift.{u} Gen)
    (MulEquiv.refl G.{u})) hc h1 ?_
  convert he.comp Rat.isEmbedding_coe_real using 1
  funext q
  exact h2 q

namespace B

abbrev W := List (Gen × Bool × ℚ)

noncomputable def pw (x : Gen) : Bool → G.{u}
  | true => gx x
  | false => (gx x)⁻¹

theorem pw_not (x : Gen) (e : Bool) : pw.{u} x e * pw x (!e) = 1 := by
  cases e <;> simp [pw]

noncomputable def ev : W → G.{u}
  | [] => 1
  | (x, e, q) :: l => pw x e * gq (Multiplicative.ofAdd q) * ev l

def Red : W → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => ¬ (a.2.2 = 0 ∧ a.1 = b.1 ∧ b.2.1 = !a.2.1) ∧ Red (b :: l)

theorem Red.tail {a : Gen × Bool × ℚ} {l : W} (h : Red (a :: l)) : Red l := by
  cases l with
  | nil => trivial
  | cons b l => exact h.2

def NF (g : G.{u}) : Prop := ∃ (q : ℚ) (l : W), Red l ∧ g = gq (Multiplicative.ofAdd q) * ev l

theorem gq0 : gq.{u} (Multiplicative.ofAdd 0) = 1 := by simp

theorem nf_q {g : G.{u}} (h : NF g) (q : ℚ) : NF (gq (Multiplicative.ofAdd q) * g) := by
  obtain ⟨q', l, h1, rfl⟩ := h
  exact ⟨q + q', l, h1, by rw [ofAdd_add, map_mul, mul_assoc]⟩

theorem nf_pw {g : G.{u}} (h : NF g) (x : Gen) (e : Bool) : NF (pw x e * g) := by
  obtain ⟨q, l, h1, rfl⟩ := h
  rcases l with _ | ⟨⟨x', e', q'⟩, l⟩
  · exact ⟨0, [(x, e, q)], trivial, by simp [ev]⟩
  · by_cases hh : q = 0 ∧ x = x' ∧ e' = !e
    · obtain ⟨rfl, rfl, rfl⟩ := hh
      refine ⟨q', l, h1.tail, ?_⟩
      rw [gq0, one_mul, ev, ← mul_assoc, ← mul_assoc, pw_not, one_mul]
    · refine ⟨0, (x, e, q) :: (x', e', q') :: l, ⟨hh, h1⟩, ?_⟩
      rw [gq0, one_mul, ← mul_assoc]
      rfl

theorem nf_all (g : G.{u}) : NF g := by
  have key : ∀ x : Gen, (∀ h, NF h → NF (gx.{u} x * h)) ∧ (∀ h, NF h → NF ((gx.{u} x)⁻¹ * h)) :=
    fun x => ⟨fun h hh => nf_pw hh x true, fun h hh => nf_pw hh x false⟩
  have : (∀ h, NF h → NF (g * h)) ∧ (∀ h, NF h → NF (g⁻¹ * h)) := by
    refine G_induction (P := fun g => (∀ h, NF h → NF (g * h)) ∧ (∀ h, NF h → NF (g⁻¹ * h)))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ g
    · simp
    · rintro a b ⟨a1, a2⟩ ⟨b1, b2⟩
      refine ⟨fun h hh => ?_, fun h hh => ?_⟩
      · rw [mul_assoc]; exact a1 _ (b1 _ hh)
      · rw [mul_inv_rev, mul_assoc]; exact b2 _ (a2 _ hh)
    · rintro a ⟨a1, a2⟩
      exact ⟨a2, by simpa using a1⟩
    · intro q
      refine ⟨fun h hh => nf_q hh (Multiplicative.toAdd q), fun h hh => ?_⟩
      rw [← map_inv]
      exact nf_q hh (Multiplicative.toAdd q⁻¹)
    · intro t ht
      rw [← gx_w ⟨t, ht⟩]; exact key _
    · intro t ht
      rw [← gx_v ⟨t, ht⟩]; exact key _
    · intro s hs y hy
      rw [← gx_b (⟨s, hs⟩, ⟨y, hy⟩)]; exact key _
  simpa using this.1 1 ⟨0, [], trivial, by simp [ev]⟩

def Lc (a c : Gen → ℝ) (x : Gen) : Bool → ℝ
  | true => a x
  | false => - c x

def Rc (a c : Gen → ℝ) (x : Gen) : Bool → ℝ
  | true => c x
  | false => - a x

def sg (β : ℝ) : Bool → ℝ
  | true => β
  | false => - β

def Sep (a c : Gen → ℝ) (μ : ℝ) : W → Prop
  | [] => True
  | [_] => True
  | y :: z :: l => μ ≤ |Rc a c y.1 y.2.1 + y.2.2 + Lc a c z.1 z.2.1| ∧ Sep a c μ (z :: l)

theorem Sep.mono {a c : Gen → ℝ} {μ ν : ℝ} (h : ν ≤ μ) : ∀ l : W, Sep a c μ l → Sep a c ν l
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: z :: l, h' => ⟨h.trans h'.1, Sep.mono h (z :: l) h'.2⟩

theorem exists_sep {a c : Gen → ℝ} {S : Set Gen}
    (H : ∀ x ∈ S, ∀ x' ∈ S, ∀ (e e' : Bool) (q : ℚ), ¬ (q = 0 ∧ x = x' ∧ e' = !e) →
      Rc a c x e + q + Lc a c x' e' ≠ 0) :
    ∀ l : W, (∀ y ∈ l, y.1 ∈ S) → Red l → ∃ μ : ℝ, 0 < μ ∧ Sep a c μ l
  | [], _, _ => ⟨1, one_pos, trivial⟩
  | [_], _, _ => ⟨1, one_pos, trivial⟩
  | y :: z :: l, hS, hR => by
    obtain ⟨μ, h1, h2⟩ := exists_sep H (z :: l) (fun y hy => hS y (List.mem_cons_of_mem _ hy)) hR.2
    have h3 := H y.1 (hS y (by simp)) z.1 (hS z (by simp)) y.2.1 z.2.1 y.2.2 hR.1
    exact ⟨min μ _, lt_min h1 (abs_pos.2 h3), min_le_right _ _, Sep.mono (min_le_left _ _) _ h2⟩

theorem sqrt_ne {n : ℤ} {q : ℚ} (h : ¬ (q = 0 ∧ n = 0)) : (n : ℝ) * √2 + q ≠ 0 := by
  intro h0
  by_cases hn : n = 0
  · subst hn
    apply h
    refine ⟨?_, rfl⟩
    simpa using h0
  · have := (irrational_sqrt_two.intCast_mul hn).add_ratCast q
    exact this.ne_zero h0

theorem coef {S : Set Gen} (hS : S.Finite) : ∃ a c : Gen → ℝ,
    ∀ x ∈ S, ∀ x' ∈ S, ∀ (e e' : Bool) (q : ℚ), ¬ (q = 0 ∧ x = x' ∧ e' = !e) →
      Rc a c x e + q + Lc a c x' e' ≠ 0 := by
  obtain ⟨k, hk⟩ := Set.countable_iff_exists_injOn.1 hS.countable
  refine ⟨fun x => (2 * k x : ℕ) * √2, fun x => (2 * k x + 1 : ℕ) * √2, ?_⟩
  intro x hx x' hx' e e' q h h0
  have key : ∀ n : ℤ, (n = 0 → x = x' ∧ e' = !e) → (n : ℝ) * √2 + q ≠ 0 :=
    fun n hn => sqrt_ne fun h' => h ⟨h'.1, hn h'.2⟩
  cases e <;> cases e' <;> simp only [Rc, Lc] at h0
  · refine key (-(2 * k x) - (2 * k x' + 1)) (fun h => by omega) ?_
    push_cast at h0 ⊢
    linarith
  · refine key (-(2 * k x) + 2 * k x') (fun h => ⟨hk hx hx' (by omega), rfl⟩) ?_
    push_cast at h0 ⊢
    linarith
  · refine key ((2 * k x + 1) - (2 * k x' + 1)) (fun h => ⟨hk hx hx' (by omega), rfl⟩) ?_
    push_cast at h0 ⊢
    linarith
  · refine key ((2 * k x + 1) + 2 * k x') (fun h => by omega) ?_
    push_cast at h0 ⊢
    linarith

theorem col0 (L s R q : ℝ) (N : SL) : (E L * F s * E R * E q * N) 0 0 =
    (N 0 0 + (R + q) * N 1 0) + L * (N 1 0 + s * (N 0 0 + (R + q) * N 1 0)) := by
  simp only [mul_e, E00, E01, E10, E11, F00, F01, F10, F11]
  ring

theorem col1 (L s R q : ℝ) (N : SL) : (E L * F s * E R * E q * N) 1 0 =
    N 1 0 + s * (N 0 0 + (R + q) * N 1 0) := by
  simp only [mul_e, E00, E01, E10, E11, F00, F01, F10, F11]
  ring

theorem est {φ : G.{u} →* SL} {S : Set Gen} {a c : Gen → ℝ} {β μ : ℝ} (hμ : 0 < μ) (hβ : 0 < β)
    (hb : 4 ≤ μ * β) (hq : ∀ q : ℚ, φ (gq (Multiplicative.ofAdd q)) = E q)
    (hx : ∀ x ∈ S, φ (gx x) = E (a x) * F β * E (c x)) :
    ∀ (l : W) (x : Gen) (e : Bool) (q : ℚ), (∀ y ∈ (x, e, q) :: l, y.1 ∈ S) →
      Sep a c μ ((x, e, q) :: l) →
      ∃ p r : ℝ, φ (ev ((x, e, q) :: l)) 0 0 = p + Lc a c x e * r ∧
        φ (ev ((x, e, q) :: l)) 1 0 = r ∧ r ≠ 0 ∧ |p| ≤ μ / 2 * |r| := by
  have hpw : ∀ x ∈ S, ∀ e, φ (pw x e) = E (Lc a c x e) * F (sg β e) * E (Rc a c x e) := by
    intro x h e
    cases e
    · simp only [pw, Lc, sg, Rc, map_inv, hx x h, mul_inv_rev, E_inv, F_inv, mul_assoc]
    · exact hx x h
  have hsg : ∀ e, |sg β e| = β := by
    intro e
    cases e <;> simp [sg, abs_of_pos hβ]
  intro l
  induction l with
  | nil =>
    intro x e q hS _
    have h1 : φ (ev [(x, e, q)]) =
        E (Lc a c x e) * F (sg β e) * E (Rc a c x e) * E q * 1 := by
      rw [ev, ev, map_mul, map_mul, map_one, hpw x (hS (x, e, q) (by simp)), hq]
    refine ⟨1, sg β e, ?_, ?_, ?_, ?_⟩
    · rw [h1, col0, o00, o10]; ring
    · rw [h1, col1, o00, o10]; ring
    · rw [← abs_pos, hsg]; exact hβ
    · rw [hsg, abs_one]; linarith
  | cons z l ih =>
    obtain ⟨x', e', q'⟩ := z
    intro x e q hS hsep
    obtain ⟨p, r, h1, h2, h3, h4⟩ := ih x' e' q' (fun y hy => hS y (List.mem_cons_of_mem _ hy)) hsep.2
    have h5 : μ ≤ |Rc a c x e + q + Lc a c x' e'| := hsep.1
    have h6 : φ (ev ((x, e, q) :: (x', e', q') :: l)) =
        E (Lc a c x e) * F (sg β e) * E (Rc a c x e) * E q * φ (ev ((x', e', q') :: l)) := by
      rw [ev, map_mul, map_mul, hpw x (hS (x, e, q) (by simp)), hq]
    set m := Rc a c x e + q + Lc a c x' e' with hm
    set s := sg β e with hs
    have hr : 0 < |r| := abs_pos.2 h3
    have hP : μ / 2 * |r| ≤ |p + m * r| := by
      have t1 : |m * r| ≤ |p + m * r| + |p| := by
        have := abs_sub (p + m * r) p
        rwa [add_sub_cancel_left] at this
      have t2 : μ * |r| ≤ |m * r| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right h5 hr.le
      linarith
    have hP0 : 0 < |p + m * r| := lt_of_lt_of_le (by positivity) hP
    have hf : |p + m * r| ≤ μ / 2 * |r + s * (p + m * r)| := by
      have t1 : |s * (p + m * r)| ≤ |r + s * (p + m * r)| + |r| := by
        have := abs_sub (r + s * (p + m * r)) r
        rwa [add_sub_cancel_left] at this
      rw [abs_mul, hs, hsg, ← hs] at t1
      have t2 : μ / 2 * (β * |p + m * r|) ≤ μ / 2 * (|r + s * (p + m * r)| + |r|) :=
        mul_le_mul_of_nonneg_left t1 (by positivity)
      have t3 : 4 * |p + m * r| ≤ μ * β * |p + m * r| := mul_le_mul_of_nonneg_right hb hP0.le
      nlinarith
    refine ⟨p + m * r, r + s * (p + m * r), ?_, ?_, ?_, hf⟩
    · rw [h6, col0, h1, h2, hm]; ring
    · rw [h6, col1, h1, h2, hm]; ring
    · intro h0
      rw [h0, abs_zero, mul_zero] at hf
      linarith

theorem separate (g : G.{u}) (hg : g ≠ 1) : ∃ φ : G.{u} →* SL, Continuous φ ∧ φ g ≠ 1 := by
  obtain ⟨q, l, hl, rfl⟩ := nf_all g
  have hS : {x : Gen | ∃ y ∈ l, y.1 = x}.Finite := by
    refine ((List.finite_toSet l).image Prod.fst).subset ?_
    rintro x ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩
  obtain ⟨a, c, H⟩ := coef hS
  obtain ⟨μ, m1, m2⟩ := exists_sep H l (fun y hy => ⟨y, hy, rfl⟩) hl
  obtain ⟨φ, f1, f2, f3⟩ := rep.{u} hS a (fun _ => 4 / μ) c
  refine ⟨φ, f1, fun h => ?_⟩
  rcases l with _ | ⟨⟨x, e, q'⟩, l⟩
  · rw [ev, mul_one, f2] at h
    have h1 : E (q : ℝ) 0 1 = (1 : SL) 0 1 := by rw [h]
    rw [E01, o01] at h1
    have h2 : q = 0 := by exact_mod_cast h1
    apply hg
    rw [h2, gq0, ev, mul_one]
  · obtain ⟨p, r, -, h2, h3, -⟩ := est m1 (by positivity) (by field_simp; exact le_rfl) f2 f3 l x e q'
      (fun y hy => ⟨y, hy, rfl⟩) m2
    apply h3
    have h1 : (φ (gq (Multiplicative.ofAdd q) * ev ((x, e, q') :: l))) 1 0 = (1 : SL) 1 0 := by rw [h]
    rw [map_mul, f2, mul_e, E10, E11, o10, h2] at h1
    linarith

end B

theorem t2G : T2Space G.{u} := by
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨φ, h1, h2⟩ := B.separate.{u} (x * y⁻¹) (fun h => hxy (mul_inv_eq_one.1 h))
  refine separated_by_continuous h1 fun h => h2 ?_
  rw [map_mul, map_inv, h, mul_inv_cancel]

end PMC


namespace PMC.C

open Topology Set OMA.S_mo_330388

universe u v w

section free
variable (Y : Type v) [TopologicalSpace Y]

noncomputable abbrev tF : TopologicalSpace (FreeGroup Y) :=
  sInf {t | @IsTopologicalGroup (FreeGroup Y) t _ ∧ @Continuous Y (FreeGroup Y) _ t FreeGroup.of}

theorem tF_group : @IsTopologicalGroup (FreeGroup Y) (tF Y) _ :=
  topologicalGroup_sInf fun _ ht => ht.1

theorem tF_of : @Continuous Y (FreeGroup Y) _ (tF Y) FreeGroup.of :=
  continuous_sInf_rng.2 fun _ ht => ht.2

theorem tF_lift {K : Type w} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] (f : Y → K)
    (hf : Continuous f) : @Continuous _ _ (tF Y) _ (FreeGroup.lift f) := by
  rw [continuous_iff_le_induced]
  refine sInf_le ⟨topologicalGroup_induced _, ?_⟩
  rw [continuous_induced_rng]
  exact hf.congr fun y => (FreeGroup.lift_apply_of).symm

theorem tF_free : @IsFreeGroupTopology Y _ (tF Y) (tF_group Y) :=
  letI := tF Y
  ⟨tF_of Y, fun _ _ _ _ f => tF_lift Y f f.continuous⟩
end free

section sphere
noncomputable def mm (p : ℝ × ℝ) : ℝ := max 0 (min (min p.1 (1 - p.1)) (min p.2 (1 - p.2)))

noncomputable def phi (p : ℝ × ℝ) : ℝ × ℝ × ℝ := (mm p, mm p * p.1, mm p * p.2)

abbrev S : Type := Set.range phi

noncomputable def ph (p : ℝ × ℝ) : S := ⟨phi p, p, rfl⟩

theorem ph_cont : Continuous ph := by
  refine Continuous.subtype_mk ?_ _
  unfold phi mm
  fun_prop

theorem mm_pos {p : ℝ × ℝ} (h : 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 1) : 0 < mm p := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold mm
  refine lt_max_of_lt_right (lt_min (lt_min h1 ?_) (lt_min h3 ?_)) <;> linarith

theorem mm_zero {p : ℝ × ℝ} (h : p.1 ≤ 0 ∨ 1 ≤ p.1 ∨ p.2 ≤ 0 ∨ 1 ≤ p.2) : mm p = 0 := by
  unfold mm
  refine max_eq_left ?_
  rcases h with h | h | h | h
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans h)
  · exact (min_le_left _ _).trans ((min_le_right _ _).trans (by linarith))
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans h)
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))

theorem in_or_out (p : ℝ × ℝ) : (0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 1) ∨
    (p.1 ≤ 0 ∨ 1 ≤ p.1 ∨ p.2 ≤ 0 ∨ 1 ≤ p.2) := by
  by_cases h1 : 0 < p.1
  · by_cases h2 : p.1 < 1
    · by_cases h3 : 0 < p.2
      · by_cases h4 : p.2 < 1
        · exact Or.inl ⟨h1, h2, h3, h4⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (not_lt.1 h4))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (not_lt.1 h3))))
    · exact Or.inr (Or.inr (Or.inl (not_lt.1 h2)))
  · exact Or.inr (Or.inl (not_lt.1 h1))

theorem ph_zero {p : ℝ × ℝ} (h : p.1 ≤ 0 ∨ 1 ≤ p.1 ∨ p.2 ≤ 0 ∨ 1 ≤ p.2) : ph p = ph (0, 0) := by
  have h0 : mm (0, 0) = 0 := mm_zero (Or.inl le_rfl)
  exact Subtype.ext (by simp [ph, phi, mm_zero h, h0])

theorem ph_sq (x : S) : ∃ p ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, ph p = x := by
  obtain ⟨_, p, rfl⟩ := x
  rcases in_or_out p with h | h
  · exact ⟨p, ⟨⟨h.1.le, h.2.1.le⟩, ⟨h.2.2.1.le, h.2.2.2.le⟩⟩, rfl⟩
  · exact ⟨(0, 0), by simp, (ph_zero h).symm⟩

theorem cont_of_ph {Z : Type w} [TopologicalSpace Z] (F : S → Z) (h : Continuous fun p => F (ph p)) :
    Continuous F := by
  rw [continuous_iff_isClosed]
  intro C hC
  have h2 : F ⁻¹' C = ph '' ((fun p => F (ph p)) ⁻¹' C ∩ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := by
    ext x
    constructor
    · intro hx
      obtain ⟨p, hp, rfl⟩ := ph_sq x
      exact ⟨p, ⟨hx, hp⟩, rfl⟩
    · rintro ⟨p, ⟨hx, _⟩, rfl⟩
      exact hx
  rw [h2]
  exact (((isCompact_Icc.prod isCompact_Icc).inter_left (hC.preimage h)).image ph_cont).isClosed
end sphere

section balls
variable {n : ℕ} {x : Fin n → ℝ}

theorem ball_mem (h : x ∈ Metric.ball (0 : Fin n → ℝ) 1) (i : Fin n) : -1 < x i ∧ x i < 1 := by
  have := (pi_norm_lt_iff one_pos).1 (mem_ball_zero_iff.1 h) i
  rwa [Real.norm_eq_abs, abs_lt] at this

theorem mem_ball (h : ∀ i, -1 < x i ∧ x i < 1) : x ∈ Metric.ball (0 : Fin n → ℝ) 1 := by
  refine mem_ball_zero_iff.2 ((pi_norm_lt_iff one_pos).2 fun i => ?_)
  rw [Real.norm_eq_abs, abs_lt]
  exact h i

theorem cball_mem (h : x ∈ Metric.closedBall (0 : Fin n → ℝ) 1) (i : Fin n) : -1 ≤ x i ∧ x i ≤ 1 := by
  have := (pi_norm_le_iff_of_nonneg zero_le_one).1 (mem_closedBall_zero_iff.1 h) i
  rwa [Real.norm_eq_abs, abs_le] at this

theorem mem_cball (h : ∀ i, -1 ≤ x i ∧ x i ≤ 1) : x ∈ Metric.closedBall (0 : Fin n → ℝ) 1 := by
  refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact h i

theorem sphere_mem (h : x ∈ Metric.sphere (0 : Fin n → ℝ) 1) : ∃ i, x i = -1 ∨ x i = 1 := by
  by_contra hc
  push Not at hc
  have h1 : x ∈ Metric.ball (0 : Fin n → ℝ) 1 := mem_ball fun i =>
    ⟨lt_of_le_of_ne (cball_mem (Metric.sphere_subset_closedBall h) i).1 (hc i).1.symm,
      lt_of_le_of_ne (cball_mem (Metric.sphere_subset_closedBall h) i).2 (hc i).2⟩
  rw [Metric.mem_ball] at h1
  rw [Metric.mem_sphere] at h
  linarith
end balls

section cw

abbrev Y : Type v := ULift.{v} (ℝ ⊕ S)

def yl (x : ℝ) : Y.{v} := ULift.up (Sum.inl x)

noncomputable def ys (p : ℝ × ℝ) : Y.{v} := ULift.up (Sum.inr (ph p))

theorem yl_cont : Continuous yl.{v} := continuous_uliftUp.comp continuous_inl

theorem ys_cont : Continuous ys.{v} := continuous_uliftUp.comp (continuous_inr.comp ph_cont)

def cel (n : ℕ) : Type v :=
  match n with
  | 0 => ULift.{v} (ℤ ⊕ Unit)
  | 1 => ULift.{v} ℤ
  | 2 => PUnit
  | _ + 3 => PEmpty

noncomputable def cf (n : ℕ) (i : cel.{v} n) (x : Fin n → ℝ) : Y.{v} :=
  match n, i, x with
  | 0, ⟨Sum.inl n⟩, _ => yl n
  | 0, ⟨Sum.inr _⟩, _ => ys (0, 0)
  | 1, ⟨n⟩, x => yl (n + (x 0 + 1) / 2)
  | 2, _, x => ys ((x 0 + 1) / 2, (x 1 + 1) / 2)
  | _ + 3, i, _ => PEmpty.elim i

noncomputable def pl (y : Y.{v}) : ℝ := Sum.elim id (fun _ => 0) y.down

noncomputable def ps (y : Y.{v}) : ℝ × ℝ × ℝ := Sum.elim (fun _ => (0, 0, 0)) Subtype.val y.down

theorem pl_cont : Continuous pl.{v} :=
  (Continuous.sumElim continuous_id continuous_const).comp continuous_uliftDown

theorem ps_cont : Continuous ps.{v} :=
  (Continuous.sumElim continuous_const continuous_subtype_val).comp continuous_uliftDown

noncomputable def cg (n : ℕ) (i : cel.{v} n) (y : Y.{v}) : Fin n → ℝ :=
  match n, i with
  | 0, _ => 0
  | 1, ⟨n⟩ => fun _ => 2 * (pl y - n) - 1
  | 2, _ => ![2 * ((ps y).2.1 / (ps y).1) - 1, 2 * ((ps y).2.2 / (ps y).1) - 1]
  | _ + 3, i => PEmpty.elim i

theorem half {x : Fin 2 → ℝ} (h : x ∈ Metric.ball (0 : Fin 2 → ℝ) 1) :
    0 < mm ((x 0 + 1) / 2, (x 1 + 1) / 2) := by
  have h0 := ball_mem h 0
  have h1 := ball_mem h 1
  apply mm_pos
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith

theorem cgf (n : ℕ) (i : cel.{v} n) (x : Fin n → ℝ) (h : x ∈ Metric.ball (0 : Fin n → ℝ) 1) :
    cg n i (cf n i x) = x := by
  match n, i, x, h with
  | 0, _, _, _ => exact Subsingleton.elim _ _
  | 1, ⟨n⟩, x, _ =>
    funext k
    fin_cases k
    simp only [cg, cf, pl, yl, Sum.elim_inl, id]
    simp only [Fin.zero_eta]
    ring
  | 2, _, x, h =>
    have hm := (half h).ne'
    funext k
    fin_cases k
    · simp only [cg, cf, ps, ys, Sum.elim_inr, ph, phi, mul_div_cancel_left₀ _ hm]
      simp only [Fin.zero_eta, Matrix.cons_val_zero]
      ring
    · simp only [cg, cf, ps, ys, Sum.elim_inr, ph, phi, mul_div_cancel_left₀ _ hm]
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      ring
  | _ + 3, i, _, _ => exact PEmpty.elim i

noncomputable def pe (n : ℕ) (i : cel.{v} n) : PartialEquiv (Fin n → ℝ) Y.{v} where
  toFun := cf n i
  invFun := cg n i
  source := Metric.ball 0 1
  target := cf n i '' Metric.ball 0 1
  map_source' := fun _ hx => mem_image_of_mem _ hx
  map_target' := by
    rintro _ ⟨x, hx, rfl⟩
    rw [cgf n i x hx]
    exact hx
  left_inv' := fun x hx => cgf n i x hx
  right_inv' := by
    rintro _ ⟨x, hx, rfl⟩
    rw [cgf n i x hx]

theorem cf_cont (n : ℕ) (i : cel.{v} n) : Continuous (cf n i) := by
  match n, i with
  | 0, _ => exact continuous_of_const fun x y => by rw [Subsingleton.elim x y]
  | 1, ⟨n⟩ => exact yl_cont.comp (by fun_prop)
  | 2, _ => exact ys_cont.comp (by fun_prop)
  | _ + 3, i => exact PEmpty.elim i

theorem cg_cont (n : ℕ) (i : cel.{v} n) : ContinuousOn (cg n i) (cf n i '' Metric.ball 0 1) := by
  match n, i with
  | 0, _ => exact continuousOn_const
  | 1, ⟨n⟩ =>
    have := pl_cont.{v}
    have h2 : Continuous fun y : Y.{v} => (fun _ : Fin 1 => 2 * (pl y - n) - 1) := by fun_prop
    exact h2.continuousOn
  | 2, i =>
    have h0 : ∀ y ∈ cf.{v} 2 i '' Metric.ball 0 1, (ps y).1 ≠ 0 := by
      rintro _ ⟨x, hx, rfl⟩
      exact (half hx).ne'
    have h1 := (continuous_fst.comp ps_cont.{v}).continuousOn (s := cf.{v} 2 i '' Metric.ball 0 1)
    have h2 := (continuous_fst.comp (continuous_snd.comp ps_cont.{v})).continuousOn
      (s := cf.{v} 2 i '' Metric.ball 0 1)
    have h3 := (continuous_snd.comp (continuous_snd.comp ps_cont.{v})).continuousOn
      (s := cf.{v} 2 i '' Metric.ball 0 1)
    refine continuousOn_pi.2 fun k => ?_
    fin_cases k
    · exact ((h2.div h1 h0).const_mul 2 |>.sub continuousOn_const)
    · exact ((h3.div h1 h0).const_mul 2 |>.sub continuousOn_const)
  | _ + 3, i => exact PEmpty.elim i

noncomputable def key (y : Y.{v}) : Σ n, cel.{v} n :=
  open Classical in
  match y.down with
  | Sum.inl r => if (⌊r⌋ : ℝ) = r then ⟨0, ⟨Sum.inl ⌊r⌋⟩⟩ else ⟨1, ⟨⌊r⌋⟩⟩
  | Sum.inr p => if p.1.1 = 0 then ⟨0, ⟨Sum.inr ()⟩⟩ else ⟨2, PUnit.unit⟩

theorem key_cf (n : ℕ) (i : cel.{v} n) (x : Fin n → ℝ) (h : x ∈ Metric.ball (0 : Fin n → ℝ) 1) :
    key (cf n i x) = ⟨n, i⟩ := by
  match n, i, x, h with
  | 0, ⟨Sum.inl n⟩, _, _ => simp [key, cf, yl]
  | 0, ⟨Sum.inr _⟩, _, _ =>
    have h0 : mm (0, 0) = 0 := mm_zero (Or.inl le_rfl)
    simp [key, cf, ys, ph, phi, h0]
  | 1, ⟨n⟩, x, h =>
    have h0 := ball_mem h 0
    have h1 : ⌊(n : ℝ) + (x 0 + 1) / 2⌋ = n := by
      rw [Int.floor_eq_iff]
      constructor <;> linarith
    have h2 : ¬ ((n : ℝ) = n + (x 0 + 1) / 2) := by
      intro h3
      linarith
    simp only [key, cf, yl, h1, if_neg h2]
  | 2, _, x, h =>
    have hm := (half h).ne'
    simp only [key, cf, ys, ph, phi, if_neg hm]
    rfl
  | _ + 3, i, _, _ => exact PEmpty.elim i

theorem cover (y : Y.{v}) : ∃ n i, ∃ x ∈ Metric.ball (0 : Fin n → ℝ) 1, cf.{v} n i x = y := by
  obtain ⟨r | ⟨_, p, rfl⟩⟩ := y
  · by_cases h : (⌊r⌋ : ℝ) = r
    · refine ⟨0, ⟨Sum.inl ⌊r⌋⟩, 0, by simp, ?_⟩
      simp only [cf, yl, h]
    · refine ⟨1, ⟨⌊r⌋⟩, fun _ => 2 * (r - ⌊r⌋) - 1, mem_ball fun _ => ?_, ?_⟩
      · have h1 := lt_of_le_of_ne (Int.floor_le r) h
        have h2 := Int.lt_floor_add_one r
        constructor <;> linarith
      · simp only [cf, yl]
        congr 2
        ring
  · rcases in_or_out p with h | h
    · refine ⟨2, PUnit.unit, ![2 * p.1 - 1, 2 * p.2 - 1], mem_ball fun k => ?_, ?_⟩
      · fin_cases k
        · simp
          constructor <;> linarith
        · simp
          constructor <;> linarith
      · simp [cf, ys, ph]
    · refine ⟨0, ⟨Sum.inr ()⟩, 0, by simp, ?_⟩
      simp only [cf, ys, ← ph_zero h]
      rfl

theorem bdry (n : ℕ) (i : cel.{v} n) : ∃ I : (m : ℕ) → Finset (cel.{v} m),
    MapsTo (cf n i) (Metric.sphere 0 1)
      (⋃ (m < n) (j ∈ I m), cf m j '' Metric.closedBall 0 1) := by
  classical
  match n, i with
  | 0, _ =>
    refine ⟨fun _ => ∅, fun x hx => ?_⟩
    obtain ⟨i, _⟩ := sphere_mem hx
    exact i.elim0
  | 1, ⟨n⟩ =>
    refine ⟨fun m => match m with
      | 0 => {⟨Sum.inl n⟩, ⟨Sum.inl (n + 1)⟩}
      | _ + 1 => ∅, fun x hx => ?_⟩
    simp only [mem_iUnion]
    obtain ⟨i, hi⟩ := sphere_mem hx
    have hi0 : i = 0 := Subsingleton.elim _ _
    subst hi0
    rcases hi with hi | hi
    · refine ⟨0, one_pos, ⟨Sum.inl n⟩, Finset.mem_insert_self _ _, 0, by simp, ?_⟩
      simp [cf, hi]
    · refine ⟨0, one_pos, ⟨Sum.inl (n + 1)⟩,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _), 0, by simp, ?_⟩
      simp only [cf, hi]
      congr 1
      push_cast
      ring
  | 2, _ =>
    refine ⟨fun m => match m with
      | 0 => {⟨Sum.inr ()⟩}
      | _ + 1 => ∅, fun x hx => ?_⟩
    simp only [mem_iUnion]
    refine ⟨0, two_pos, ⟨Sum.inr ()⟩, Finset.mem_singleton_self _, 0, by simp, ?_⟩
    simp only [cf, ys]
    refine congrArg _ (congrArg _ (ph_zero ?_).symm)
    obtain ⟨i, hi⟩ := sphere_mem hx
    fin_cases i
    · rcases hi with hi | hi
      · left
        simp at hi
        simp [hi]
      · right; left
        simp at hi
        simp [hi]
    · rcases hi with hi | hi
      · right; right; left
        simp at hi
        simp [hi]
      · right; right; right
        simp at hi
        simp [hi]
  | _ + 3, i => exact PEmpty.elim i

theorem lf : LocallyFinite fun n : ℤ => Icc (n : ℝ) (n + 1) := by
  intro x
  refine ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith),
    (Set.finite_Icc (⌊x⌋ - 2) (⌊x⌋ + 2)).subset ?_⟩
  rintro n ⟨z, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
  have h5 := Int.floor_le x
  have h6 := Int.lt_floor_add_one x
  constructor
  · have : ((⌊x⌋ - 2 : ℤ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  · have : (n : ℝ) ≤ ((⌊x⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

theorem weak (A : Set Y.{v}) (h : ∀ n i, IsClosed (A ∩ cf.{v} n i '' Metric.closedBall 0 1)) :
    IsClosed A := by
  have h1 : IsClosed (yl ⁻¹' A) := by
    have : yl ⁻¹' A = ⋃ n : ℤ, yl ⁻¹' (A ∩ cf.{v} 1 ⟨n⟩ '' Metric.closedBall 0 1) := by
      ext x
      simp only [mem_iUnion]
      constructor
      · intro hx
        refine ⟨⌊x⌋, hx, fun _ => 2 * (x - ⌊x⌋) - 1, mem_cball fun _ => ?_, ?_⟩
        · have h1 := Int.floor_le x
          have h2 := Int.lt_floor_add_one x
          constructor <;> linarith
        · simp only [cf]
          congr 1
          ring
      · rintro ⟨_, hx⟩
        exact hx.1
    rw [this]
    refine LocallyFinite.isClosed_iUnion (lf.subset fun n => ?_) fun n => (h 1 ⟨n⟩).preimage yl_cont
    rintro x ⟨_, z, hz, hx⟩
    have hz := cball_mem hz 0
    have hx : (n : ℝ) + (z 0 + 1) / 2 = x := Sum.inl_injective (ULift.up_injective hx)
    constructor <;> linarith
  have h2 : IsClosed ((fun x : S => (ULift.up (Sum.inr x) : Y.{v})) ⁻¹' A) := by
    have : (fun x : S => (ULift.up (Sum.inr x) : Y.{v})) ⁻¹' A =
        (fun x : S => (ULift.up (Sum.inr x) : Y.{v})) ⁻¹'
          (A ∩ cf.{v} 2 PUnit.unit '' Metric.closedBall 0 1) := by
      ext x
      refine ⟨fun hx => ⟨hx, ?_⟩, fun hx => hx.1⟩
      obtain ⟨p, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩ := ph_sq x
      refine ⟨![2 * p.1 - 1, 2 * p.2 - 1], mem_cball fun k => ?_, ?_⟩
      · fin_cases k
        · simp
          constructor <;> linarith
        · simp
          constructor <;> linarith
      · simp [cf, ys]
    rw [this]
    exact (h 2 PUnit.unit).preimage (continuous_uliftUp.comp continuous_inr)
  have h3 : IsClosed ((ULift.up : ℝ ⊕ S → Y.{v}) ⁻¹' A) := isClosed_sum_iff.2 ⟨h1, h2⟩
  exact h3.preimage continuous_uliftDown

noncomputable def cwY : Topology.CWComplex (Set.univ : Set Y.{v}) where
  cell := cel.{v}
  map := pe
  source_eq := fun _ _ => rfl
  continuousOn := fun n i => (cf_cont n i).continuousOn
  continuousOn_symm := cg_cont
  pairwiseDisjoint' := by
    rintro ⟨n, i⟩ _ ⟨m, j⟩ _ hne
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨z, hz, hzx⟩
    exact hne ((key_cf n i x hx).symm.trans ((congrArg key hzx.symm).trans (key_cf m j z hz)))
  mapsTo' := bdry
  closed' := fun A _ h => weak A h
  union' := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨n, i, x, hx, rfl⟩ := cover y
    exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨i, x, Metric.ball_subset_closedBall hx, rfl⟩⟩

end cw

section main

abbrev H : Type u := PushoutGroup (X := ULift.{u} Gen) (MulEquiv.refl G.{u})

noncomputable def cl : G.{u} →* H.{u} := QuotientGroup.mk' _

theorem cl_cont : Continuous cl.{u} := QuotientGroup.continuous_mk

theorem cl_gq (x : Multiplicative ℚ) : cl.{u} (gq x) = 1 :=
  (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨Multiplicative.toAdd x, rfl⟩)

theorem cl_gb (s y : ℝ) (h : s ≤ 0 ∨ 1 ≤ s ∨ y ≤ 0 ∨ 1 ≤ y) : cl.{u} (gb s y) = 1 := by
  by_cases h1 : s ≤ 0
  · rw [gb_left s y h1, map_one]
  by_cases h2 : y ≤ 0
  · rw [gb_bot s y h2, map_one]
  rw [not_le] at h1 h2
  by_cases h3 : 1 ≤ y
  · rw [gb_top s y h1 h3, map_mul, map_mul, cl_gq, mul_one, map_inv, mul_inv_cancel]
  by_cases h4 : 1 ≤ s
  · rw [gb_right s y h4 h2, map_mul, map_mul, cl_gq, mul_one, map_inv, mul_inv_cancel]
  rcases h with h | h | h | h <;> linarith

noncomputable def fS (x : S) : H.{u} := cl (gb (x.1.2.1 / x.1.1) (x.1.2.2 / x.1.1))

theorem fS_ph (p : ℝ × ℝ) : fS.{u} (ph p) = cl (gb p.1 p.2) := by
  rcases in_or_out p with h | h
  · have hm := (mm_pos h).ne'
    simp only [fS, ph, phi, mul_div_cancel_left₀ _ hm]
  · rw [cl_gb _ _ h]
    simp only [fS, ph, phi, mm_zero h, div_zero]
    exact cl_gb _ _ (Or.inl le_rfl)

theorem fS_cont : Continuous fS.{u} := by
  refine cont_of_ph _ ?_
  simp only [fS_ph]
  exact cl_cont.comp goodG.cont_b

noncomputable def fL (x : ℝ) : H.{u} := cl (gw (Real.exp x)) * cl (gv (Real.exp (-x)))

theorem fL_cont : Continuous fL.{u} := by
  have h1 : Continuous fun x : ℝ => gw.{u} (Real.exp x) :=
    goodG.cont_w.comp_continuous Real.continuous_exp fun x => Real.exp_pos x
  have h2 : Continuous fun x : ℝ => gv.{u} (Real.exp (-x)) :=
    goodG.cont_v.comp_continuous (Real.continuous_exp.comp continuous_neg) fun x => Real.exp_pos _
  exact (cl_cont.comp h1).mul (cl_cont.comp h2)

noncomputable def fY (y : Y.{v}) : H.{u} := Sum.elim fL fS y.down

theorem fY_cont : Continuous fY.{u, v} :=
  (Continuous.sumElim fL_cont fS_cont).comp continuous_uliftDown

noncomputable def bw (t : ℝ) : FreeGroup Y.{v} :=
  FreeGroup.of (yl (min (Real.log t) 0)) * (FreeGroup.of (yl 0))⁻¹

noncomputable def bv (t : ℝ) : FreeGroup Y.{v} :=
  FreeGroup.of (yl (max (-Real.log t) 0)) * (FreeGroup.of (yl 0))⁻¹

noncomputable def bb (s y : ℝ) : FreeGroup Y.{v} :=
  FreeGroup.of (ys (s, y)) * (FreeGroup.of (ys (0, 0)))⁻¹

theorem bb_one (s y : ℝ) (h : s ≤ 0 ∨ 1 ≤ s ∨ y ≤ 0 ∨ 1 ≤ y) : bb.{v} s y = 1 := by
  have : ph (s, y) = ph (0, 0) := ph_zero h
  simp only [bb, ys, this, mul_inv_cancel]

theorem goodF : letI := tF Y.{v}; Good (1 : Multiplicative ℚ →* FreeGroup Y.{v}) bw bv bb := by
  letI := tF Y.{v}
  haveI := tF_group Y.{v}
  have hof := tF_of Y.{v}
  have hlog : ContinuousOn Real.log (Ioi 0) :=
    Real.continuousOn_log.mono fun x (hx : 0 < x) => hx.ne'
  exact
  { w_one := fun t ht => by
      simp only [bw, min_eq_right (Real.log_nonneg ht), mul_inv_cancel]
    v_one := fun t ht => by
      simp only [bv, max_eq_right (neg_nonpos.2 (Real.log_nonneg ht)), mul_inv_cancel]
    b_left := fun s y h => bb_one s y (Or.inl h)
    b_bot := fun s y h => bb_one s y (Or.inr (Or.inr (Or.inl h)))
    b_top := fun s y _ h => by
      rw [bb_one s y (Or.inr (Or.inr (Or.inr h)))]
      simp
    b_right := fun s y h _ => by
      rw [bb_one s y (Or.inr (Or.inl h))]
      simp
    cont_w := ((hof.comp yl_cont).comp_continuousOn ((continuous_id.min continuous_const).comp_continuousOn hlog)).mul
      continuousOn_const
    cont_v := ((hof.comp yl_cont).comp_continuousOn ((continuous_neg.max continuous_const).comp_continuousOn hlog)).mul
      continuousOn_const
    cont_b := (hof.comp ys_cont).mul continuous_const
    cont_h := by
      have : (fun p : ℝ × ℚ => hc (1 : Multiplicative ℚ →* FreeGroup Y.{v}) bw p.1 p.2) =
          fun _ => 1 := by
        funext p
        simp [hc]
      rw [this]
      exact continuous_const }

noncomputable def ii : G.{u} →* FreeGroup Y.{v} := mk 1 bw bv bb

theorem ii_cont : @Continuous _ _ _ (tF Y.{v}) ii.{u, v} := by
  letI := tF Y.{v}
  haveI := tF_group Y.{v}
  exact mk_cont goodF

theorem ii_ker : Subgroup.normalClosure
    (Set.range (rationalFactor (X := ULift.{u} Gen) (MulEquiv.refl G.{u}))) ≤ ii.{u, v}.ker := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨x, rfl⟩
  exact mk_gq 1 bw bv bb (Multiplicative.ofAdd x)

noncomputable def iH : H.{u} →* FreeGroup Y.{v} := QuotientGroup.lift _ ii.{u, v} ii_ker

theorem iH_cl (g : G.{u}) : iH.{u, v} (cl g) = ii g := rfl

theorem iH_cont : @Continuous _ _ _ (tF Y.{v}) iH.{u, v} := by
  letI := tF Y.{v}
  exact (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 ii_cont

theorem comp_eq : (FreeGroup.lift fY.{u, v}).comp ii.{u, v} = cl.{u} := by
  have h1 : fL.{u} 0 = 1 := by
    simp only [fL, neg_zero, Real.exp_zero, gw_one 1 le_rfl, gv_one 1 le_rfl, map_one, mul_one]
  have h2 : fS.{u} (ph (0, 0)) = 1 := by
    rw [fS_ph]
    exact cl_gb _ _ (Or.inl le_rfl)
  refine hom_ext (fun x => ?_) (fun t ht => ?_) (fun t ht => ?_) (fun s hs y hy => ?_)
  · rw [MonoidHom.comp_apply, ii, mk_gq, cl_gq]
    simp
  · have h3 : Real.log t ≤ 0 := Real.log_nonpos ht.1.le ht.2.le
    have h4 : 1 ≤ Real.exp (-Real.log t) := Real.one_le_exp (neg_nonneg.2 h3)
    rw [MonoidHom.comp_apply, ii, mk_gw' _ _ _ _ t ht]
    simp only [bw, map_mul, map_inv, FreeGroup.lift_apply_of, fY, yl, Sum.elim_inl, h1, min_eq_left h3]
    simp only [fL, Real.exp_log ht.1, gv_one _ h4, map_one, mul_one, inv_one]
  · have h3 : Real.log t ≤ 0 := Real.log_nonpos ht.1.le ht.2.le
    have h4 : 1 ≤ Real.exp (-Real.log t) := Real.one_le_exp (neg_nonneg.2 h3)
    rw [MonoidHom.comp_apply, ii, mk_gv' _ _ _ _ t ht]
    simp only [bv, map_mul, map_inv, FreeGroup.lift_apply_of, fY, yl, Sum.elim_inl, h1,
      max_eq_left (neg_nonneg.2 h3)]
    simp only [fL, neg_neg, Real.exp_log ht.1, gw_one _ h4, map_one, mul_one, one_mul, inv_one]
  · rw [MonoidHom.comp_apply, ii, mk_gb' _ _ _ _ s y hs hy]
    simp only [bb, map_mul, map_inv, FreeGroup.lift_apply_of, fY, ys, Sum.elim_inr, h2, fS_ph,
      mul_one, inv_one]

end main

end PMC.C

open OMA.S_mo_330388 in
theorem PMC.retractH : IsFreeGroupRetract.{u, v}
    (PushoutGroup (X := ULift.{u} PMC.Gen) (MulEquiv.refl PMC.G.{u})) :=
  letI := PMC.C.tF PMC.C.Y.{v}
  letI := PMC.C.tF_group PMC.C.Y.{v}
  ⟨PMC.C.Y.{v}, inferInstance, inferInstance, PMC.C.cwY.{v}, PMC.C.tF _, PMC.C.tF_group _,
    PMC.C.tF_free _,
    ⟨PMC.C.iH, PMC.C.iH_cont⟩, ⟨FreeGroup.lift PMC.C.fY, PMC.C.tF_lift _ _ PMC.C.fY_cont⟩, by
      intro x
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      exact DFunLike.congr_fun PMC.C.comp_eq g⟩

open OMA.S_mo_330388 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_330388.main) := by
  intro h
  have h1 := PMC.contractibleG
  have h2 := PMC.t2G
  exact PMC.not_weakH ((h PMC.G (ULift PMC.Gen) (MulEquiv.refl _) PMC.embG PMC.retractH 2 two_pos).2)
