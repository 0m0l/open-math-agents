import OMAStatements.S_mo_422305

namespace OMA.S_mo_422305

open Projectivization Classical

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

private def InLine (e x : V) : Prop := ∃ a : k, a • e = x

private theorem line_plane (e x : V) :
    InLine (k := k) e x ↔ InPlane (k := k) e e x := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, 0, by simp⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨a + b, add_smul ..⟩

private theorem line_zero (e : V) : InLine (k := k) e 0 :=
  ⟨0, zero_smul _ _⟩

private theorem outside_ne {e x : V} (h : ¬ InLine (k := k) e x) : x ≠ 0 :=
  fun hx => h (hx ▸ line_zero e)

private theorem translate_outside {e x : V} (h : ¬ InLine (k := k) e x) (a : k) :
    ¬ InLine (k := k) e (x + a • e) := by
  rintro ⟨b, hb⟩
  apply h
  refine ⟨b - a, ?_⟩
  rw [sub_smul, hb]
  abel

private theorem scale_outside {e x : V} (h : ¬ InLine (k := k) e x) {a : k} (ha : a ≠ 0) :
    ¬ InLine (k := k) e (a • x) := by
  rintro ⟨b, hb⟩
  apply h
  refine ⟨a⁻¹ * b, ?_⟩
  rw [mul_smul, hb, ← mul_smul, inv_mul_cancel₀ ha, one_smul]

private theorem pair_coeff {e x : V} (he : e ≠ 0) (hx : ¬ InLine (k := k) e x)
    {a b c d : k} (h : a • e + b • x = c • e + d • x) : a = c ∧ b = d := by
  have hsub : (b - d) • x = (c - a) • e := by
    simp only [sub_smul]
    calc
      _ = (a • e + b • x) - (a • e + d • x) := by abel
      _ = _ := by rw [h]; abel
  have hbd : b = d := by
    by_contra hn
    exact scale_outside hx (sub_ne_zero.mpr hn) ⟨c - a, hsub.symm⟩
  subst d
  have hs : a • e = c • e := add_right_cancel h
  have hz : (a - c) • e = 0 := by rw [sub_smul, hs, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right he) |> fun hac => ⟨hac, rfl⟩

private theorem three_coeff {e x y : V} (he : e ≠ 0)
    (hx : ¬ InLine (k := k) e x) (hy : ¬ InPlane (k := k) e x y)
    {a b c d p q : k} (h : a • e + b • x + c • y = d • e + p • x + q • y) :
    a = d ∧ b = p ∧ c = q := by
  have hcq : c = q := by
    by_contra hn
    have hsub : (c - q) • y = (d - a) • e + (p - b) • x := by
      simp only [sub_smul]
      calc
        _ = (a • e + b • x + c • y) - (a • e + b • x + q • y) := by abel
        _ = _ := by rw [h]; abel
    apply hy
    refine ⟨(c - q)⁻¹ * (d - a), (c - q)⁻¹ * (p - b), ?_⟩
    rw [mul_smul, mul_smul, ← smul_add, ← hsub, ← mul_smul,
      inv_mul_cancel₀ (sub_ne_zero.mpr hn), one_smul]
  subst q
  have hh := pair_coeff he hx (add_right_cancel h)
  exact ⟨hh.1, hh.2, rfl⟩

variable {f : Projectivization k V ≃ Projectivization k V}

private theorem rep_exists (f : Projectivization k V ≃ Projectivization k V) {x : V} (hx : x ≠ 0) :
    ∃ y, Represents f x y := by
  have h : ∀ p : Projectivization k V, ∃ (y : V) (hy : y ≠ 0), p = mk k y hy :=
    Projectivization.ind fun y hy => ⟨y, hy, rfl⟩
  obtain ⟨y, hy, h⟩ := h (f (mk k x hx))
  exact ⟨y, hx, hy, h⟩

private theorem flip_rep {x y : V} (h : Represents f x y) :
    Represents f.symm y x := by
  obtain ⟨hx, hy, h⟩ := h
  exact ⟨hy, hx, by rw [← h, f.symm_apply_apply]⟩

private theorem same_ray {x y z : V} (h : Represents f x y) (g : Represents f x z) :
    InLine (k := k) y z := by
  obtain ⟨hx, hy, h⟩ := h
  obtain ⟨_, hz, g⟩ := g
  exact (mk_eq_mk_iff' k z y hz hy).mp (g.symm.trans h)

private theorem rep_scale {x y : V} (h : Represents f x y) {a b : k}
    (ha : a ≠ 0) (hb : b ≠ 0) : Represents f (a • x) (b • y) := by
  obtain ⟨hx, hy, h⟩ := h
  refine ⟨smul_ne_zero ha hx, smul_ne_zero hb hy, ?_⟩
  rw [(mk_eq_mk_iff' k _ _ _ hx).mpr ⟨a, rfl⟩,
    (mk_eq_mk_iff' k _ _ _ hy).mpr ⟨b, rfl⟩]
  exact h

private theorem line_iff (hf : PreservesLines f) {e x e' x' : V}
    (he : Represents f e e') (hx : Represents f x x') :
    InLine (k := k) e x ↔ InLine (k := k) e' x' := by
  rw [line_plane, line_plane]
  exact hf he he hx

private def Normalized (f : Projectivization k V ≃ Projectivization k V) (e e' x y : V) : Prop :=
  Represents f x y ∧ Represents f (e + x) (e' + y)

private theorem normal_exists (hf : PreservesLines f) {e e' x : V}
    (he : Represents f e e') (hx : ¬ InLine (k := k) e x) :
    ∃ y, Normalized f e e' x y := by
  obtain ⟨u, hu⟩ := rep_exists f (outside_ne hx)
  have hex : ¬ InLine (k := k) e (e + x) := by
    simpa only [one_smul, add_comm] using translate_outside hx (1 : k)
  obtain ⟨v, hv⟩ := rep_exists f (outside_ne hex)
  have hvp : InPlane (k := k) e' u v := (hf he hu hv).mp ⟨1, 1, by simp⟩
  obtain ⟨a, b, hab⟩ := hvp
  have hb : b ≠ 0 := by
    intro hb
    apply hex ((line_iff hf he hv).mpr ⟨a, by simpa [hb] using hab⟩)
  have ha : a ≠ 0 := by
    intro ha
    have h : InLine (k := k) x (e + x) :=
      (line_iff hf hu hv).mpr ⟨b, by simpa [ha] using hab⟩
    obtain ⟨c, hc⟩ := h
    have h' : (1 : k) • e + (1 : k) • x = (0 : k) • e + c • x := by simpa using hc.symm
    exact one_ne_zero ((pair_coeff he.1 hx h').1)
  refine ⟨(a⁻¹ * b) • u, ?_, ?_⟩
  · simpa using rep_scale hu (one_ne_zero (α := k)) (mul_ne_zero (inv_ne_zero ha) hb)
  · have hscaled := rep_scale hv (one_ne_zero (α := k)) (inv_ne_zero ha)
    rw [one_smul, ← hab, smul_add, ← mul_smul, ← mul_smul, inv_mul_cancel₀ ha,
      one_smul] at hscaled
    exact hscaled

private theorem normal_unique (hf : PreservesLines f) {e e' x u v : V}
    (he : Represents f e e') (hx : ¬ InLine (k := k) e x)
    (hu : Normalized f e e' x u) (hv : Normalized f e e' x v) : u = v := by
  obtain ⟨b, hb⟩ := same_ray hu.1 hv.1
  obtain ⟨a, ha⟩ := same_ray hu.2 hv.2
  have hu' := fun h => hx ((line_iff hf he hu.1).mpr h)
  rw [smul_add, ← hb] at ha
  have h : a • e' + a • u = (1 : k) • e' + b • u := by simpa using ha
  obtain ⟨h1, h2⟩ := pair_coeff he.2.1 hu' h
  rw [← hb, ← h2, h1, one_smul]

/-- This subspace is used only through its two specified generators. -/
private def planeSubmodule (e x : V) : Submodule k V where
  carrier := {z | InPlane (k := k) e x z}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, by module⟩
  smul_mem' := by
    rintro t _ ⟨a, b, rfl⟩
    exact ⟨t * a, t * b, by module⟩

private theorem plane_left (e x : V) : e ∈ planeSubmodule (k := k) e x :=
  ⟨1, 0, by simp⟩

private theorem plane_right (e x : V) : x ∈ planeSubmodule (k := k) e x :=
  ⟨0, 1, by simp⟩

private theorem line_subset (e x : V) {z : V} (h : InLine (k := k) e z) :
    z ∈ planeSubmodule (k := k) e x := by
  obtain ⟨a, rfl⟩ := h
  exact (planeSubmodule e x).smul_mem a (plane_left e x)

private theorem plane_subset {e x y : V} (hy : y ∈ planeSubmodule (k := k) e x) :
    planeSubmodule (k := k) e y ≤ planeSubmodule (k := k) e x := by
  rintro _ ⟨a, b, rfl⟩
  exact (planeSubmodule e x).add_mem ((planeSubmodule e x).smul_mem a (plane_left e x))
    ((planeSubmodule e x).smul_mem b hy)

private theorem plane_add_outside {e x y z : V}
    (hy : y ∈ planeSubmodule (k := k) e x) (hz : z ∉ planeSubmodule (k := k) e x) :
    y + z ∉ planeSubmodule (k := k) e x := by
  intro h
  have hs := (planeSubmodule e x).sub_mem h hy
  exact hz (by convert hs using 1; abel)

private theorem normal_add (hf : PreservesLines f) {e e' x y u v w : V}
    (he : Represents f e e') (hx : ¬ InLine (k := k) e x)
    (hy : y ∉ planeSubmodule (k := k) e x)
    (hu : Normalized f e e' x u) (hv : Normalized f e e' y v)
    (hw : Normalized f e e' (x + y) w) : w = u + v := by
  have hu' : ¬ InLine (k := k) e' u := fun h => hx ((line_iff hf he hu.1).mpr h)
  have hv' : ¬ InPlane (k := k) e' u v := fun h => hy ((hf he hu.1 hv.1).mpr h)
  obtain ⟨a, b, hab⟩ := (hf hu.1 hv.1 hw.1).mp ⟨1, 1, by simp⟩
  obtain ⟨c, d, hcd⟩ := (hf hu.2 hv.1 hw.2).mp ⟨1, 1, by simp [add_assoc]⟩
  obtain ⟨p, q, hpq⟩ := (hf hv.2 hu.1 hw.2).mp
    ⟨1, 1, by simp only [one_smul]; abel⟩
  have h1 : c • e' + c • u + d • v = (1 : k) • e' + a • u + b • v := by
    simp only [one_smul]
    rw [smul_add] at hcd
    rw [← hab] at hcd
    simpa [add_assoc] using hcd
  have h2 : p • e' + q • u + p • v = (1 : k) • e' + a • u + b • v := by
    simp only [one_smul]
    rw [← hab, smul_add] at hpq
    calc
      _ = p • e' + p • v + q • u := by abel
      _ = _ := by simpa [add_assoc] using hpq
  obtain ⟨hc, hca, _⟩ := three_coeff he.2.1 hu' hv' h1
  obtain ⟨hp, _, hpb⟩ := three_coeff he.2.1 hu' hv' h2
  rw [← hab, ← hca, ← hpb, hc, hp, one_smul, one_smul]

/-- Outside the distinguished one-dimensional subspace the representative is unique. -/
private noncomputable def normalizedLift (hf : PreservesLines f) {e e' : V}
    (he : Represents f e e') (x : V) : V :=
  if hx : ¬ InLine (k := k) e x then (normal_exists hf he hx).choose else 0

private theorem normalized_lift (hf : PreservesLines f) {e e' : V} (he : Represents f e e')
    {x : V} (hx : ¬ InLine (k := k) e x) :
    Normalized f e e' x (normalizedLift hf he x) := by
  rw [normalizedLift, dif_pos hx]
  exact (normal_exists hf he hx).choose_spec

section Lift

variable (hf : PreservesLines f) {e e' d : V}
variable (he : Represents f e e') (hd : ¬ InLine (k := k) e d)

private theorem generic_add {x y : V} (hx : ¬ InLine (k := k) e x)
    (hy : y ∉ planeSubmodule (k := k) e x) : normalizedLift hf he (x + y) = normalizedLift hf he x + normalizedLift hf he y := by
  have hy' : ¬ InLine (k := k) e y := fun h => hy (line_subset e x h)
  have hxy : ¬ InLine (k := k) e (x + y) :=
    fun h => plane_add_outside (plane_right e x) hy (line_subset e x h)
  exact normal_add hf he hx hy (normalized_lift hf he hx) (normalized_lift hf he hy')
    (normalized_lift hf he hxy)

private theorem outside_add_line {x y : V} (hx : InLine (k := k) e x)
    (hy : ¬ InLine (k := k) e y) : ¬ InLine (k := k) e (x + y) := by
  obtain ⟨a, rfl⟩ := hx
  rw [add_comm]
  exact translate_outside hy a

private theorem translate_compare {x y z : V} (hx : InLine (k := k) e x)
    (hy : ¬ InLine (k := k) e y) (hz : z ∉ planeSubmodule (k := k) e y) :
    normalizedLift hf he (x + y) - normalizedLift hf he y = normalizedLift hf he (x + z) - normalizedLift hf he z := by
  have hz' : ¬ InLine (k := k) e z := fun h => hz (line_subset e y h)
  have hyx : x + y ∈ planeSubmodule (k := k) e y :=
    (planeSubmodule e y).add_mem (line_subset e y hx) (plane_right e y)
  have h₁ := generic_add hf he (outside_add_line hx hy) (fun h => hz (plane_subset hyx h))
  have h₂ := generic_add hf he hy (plane_add_outside (line_subset e y hx) hz)
  have hsum : normalizedLift hf he (x + y) + normalizedLift hf he z = normalizedLift hf he y + normalizedLift hf he (x + z) := by
    rw [← h₁, ← h₂]
    congr 1
    abel
  exact (sub_eq_sub_iff_add_eq_add).mpr (by simpa only [add_comm] using hsum)

include hd in
private theorem translates {x z : V} (hx : InLine (k := k) e x)
    (hz : ¬ InLine (k := k) e z) (dim : ∀ u v : V, ∃ w, ¬ InPlane (k := k) u v w) :
    normalizedLift hf he (x + z) = (normalizedLift hf he (x + d) - normalizedLift hf he d) + normalizedLift hf he z := by
  have h : normalizedLift hf he (x + d) - normalizedLift hf he d = normalizedLift hf he (x + z) - normalizedLift hf he z := by
    by_cases hzd : z ∈ planeSubmodule (k := k) e d
    · obtain ⟨y, hy⟩ := dim e d
      exact (translate_compare hf he hx hd hy).trans
        (translate_compare hf he hx hz (fun h => hy (plane_subset hzd h))).symm
    · exact translate_compare hf he hx hd hzd
  rw [h, sub_add_cancel]

private noncomputable def lift (hf : PreservesLines f) {e e' : V} (he : Represents f e e')
    (d x : V) : V := if InLine (k := k) e x then normalizedLift hf he (x + d) -
      normalizedLift hf he d else normalizedLift hf he x

private theorem lift_out {x : V} (hx : ¬ InLine (k := k) e x) : lift hf he d x = normalizedLift hf he x := by
  simp only [lift, if_neg hx]

private theorem lift_in {x : V} (hx : InLine (k := k) e x) : lift hf he d x = normalizedLift hf he (x + d) - normalizedLift hf he d := by
  simp only [lift, if_pos hx]

include hd in
private theorem add_line {x y : V} (hx : InLine (k := k) e x)
    (hy : ¬ InLine (k := k) e y) (dim : ∀ u v : V, ∃ w, ¬ InPlane (k := k) u v w) :
    lift hf he d (x + y) = lift hf he d x + lift hf he d y := by
  rw [lift_out hf he (outside_add_line hx hy), lift_in hf he hx, lift_out hf he hy]
  exact translates hf he hd hx hy dim

include hd in
private theorem add_out_plane {x y z : V} (hy : y ∈ planeSubmodule (k := k) e x)
    (hz : z ∉ planeSubmodule (k := k) e x)
    (dim : ∀ u v : V, ∃ w, ¬ InPlane (k := k) u v w) :
    lift hf he d (y + z) = lift hf he d y + lift hf he d z := by
  have hz' : ¬ InLine (k := k) e z := fun h => hz (line_subset e x h)
  by_cases h : InLine (k := k) e y
  · exact add_line hf he hd h hz' dim
  · have hyz : ¬ InLine (k := k) e (y + z) :=
      fun hn => plane_add_outside hy hz (line_subset e x hn)
    rw [lift_out hf he hyz, lift_out hf he h, lift_out hf he hz']
    exact generic_add hf he h (fun hp => hz (plane_subset hy hp))

include hd in
private theorem lift_add (dim : ∀ u v : V, ∃ w, ¬ InPlane (k := k) u v w) (x y : V) :
    lift hf he d (x + y) = lift hf he d x + lift hf he d y := by
  by_cases hy : InLine (k := k) e y
  · by_cases hx : InLine (k := k) e x
    · have hxy : InLine (k := k) e (x + y) := by
        obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, rfl⟩ := hy
        exact ⟨a + b, add_smul ..⟩
      rw [lift_in hf he hxy, lift_in hf he hx, lift_in hf he hy, add_assoc,
        translates hf he hd hx (outside_add_line hy hd) dim]
      abel
    · rw [add_comm x y, add_comm (lift hf he d x) (lift hf he d y)]
      exact add_line hf he hd hy hx dim
  · by_cases hxy : y ∈ planeSubmodule (k := k) e x
    · obtain ⟨z, hz⟩ := dim e x
      have h₁ := add_out_plane hf he hd ((planeSubmodule e x).add_mem (plane_right e x) hxy) hz dim
      have h₂ := add_out_plane hf he hd hxy hz dim
      have h₃ := add_out_plane hf he hd (plane_right e x) (plane_add_outside hxy hz) dim
      apply add_right_cancel (b := lift hf he d z)
      rw [← h₁, add_assoc, h₃, h₂, add_assoc]
    · exact add_out_plane hf he hd (plane_right e x) hxy dim

private theorem lift_normal {x : V} (hx : ¬ InLine (k := k) e x) :
    Normalized f e e' x (lift hf he d x) := by
  rw [lift_out hf he hx]
  exact normalized_lift hf he hx

private theorem lift_outside {x : V} (hx : ¬ InLine (k := k) e x) :
    ¬ InLine (k := k) e' (lift hf he d x) :=
  fun h => hx ((line_iff hf he (lift_normal hf he hx).1).mpr h)

private theorem translate_in_plane {x y : V} (hx : InLine (k := k) e x)
    (hy : ¬ InLine (k := k) e y) : normalizedLift hf he (x + y) - normalizedLift hf he y ∈ planeSubmodule (k := k) e' (normalizedLift hf he y) := by
  have h := normalized_lift hf he hy
  have hxy := normalized_lift hf he (outside_add_line hx hy)
  have hmem : normalizedLift hf he (x + y) ∈ planeSubmodule (k := k) e' (normalizedLift hf he y) :=
    (hf he h.1 hxy.1).mp ((planeSubmodule e y).add_mem (line_subset e y hx) (plane_right e y))
  exact (planeSubmodule e' (normalizedLift hf he y)).sub_mem hmem (plane_right e' (normalizedLift hf he y))

include hd in
private theorem lift_to_line (dim : ∀ u v : V, ∃ w, ¬ InPlane (k := k) u v w)
    {x : V} (hx : InLine (k := k) e x) : InLine (k := k) e' (lift hf he d x) := by
  obtain ⟨z, hz⟩ := dim e d
  have hz' : ¬ InLine (k := k) e z := fun h => hz (line_subset e d h)
  have hdg := normalized_lift hf he hd
  have hzg := normalized_lift hf he hz'
  have hgd : ¬ InLine (k := k) e' (normalizedLift hf he d) := fun h => hd ((line_iff hf he hdg.1).mpr h)
  have hgz : ¬ InPlane (k := k) e' (normalizedLift hf he d) (normalizedLift hf he z) := fun h => hz ((hf he hdg.1 hzg.1).mpr h)
  have h₁ : InPlane (k := k) e' (normalizedLift hf he d) (lift hf he d x) := by
    rw [lift_in hf he hx]
    exact translate_in_plane hf he hx hd
  have h₂ : InPlane (k := k) e' (normalizedLift hf he z) (lift hf he d x) := by
    rw [lift_in hf he hx, translate_compare hf he hx hd hz]
    exact translate_in_plane hf he hx hz'
  obtain ⟨a, b, hab⟩ := h₁
  obtain ⟨c, l, hcl⟩ := h₂
  have h : a • e' + b • normalizedLift hf he d + (0 : k) • normalizedLift hf he z = c • e' + (0 : k) • normalizedLift hf he d + l • normalizedLift hf he z := by
    simpa only [zero_smul, add_zero] using hab.trans hcl.symm
  have hb := (three_coeff he.2.1 hgd hgz h).2.1
  exact ⟨a, by simpa only [hb, zero_smul, add_zero] using hab⟩

include hd in
private theorem lift_anchor (dim : ∀ u v : V, ∃ w, ¬ InPlane (k := k) u v w) :
    lift hf he d e = e' := by
  have hel : InLine (k := k) e e := ⟨1, one_smul _ _⟩
  obtain ⟨a, ha⟩ := lift_to_line hf he hd dim hel
  have hdg := normalized_lift hf he hd
  have hgd : ¬ InLine (k := k) e' (normalizedLift hf he d) := fun h => hd ((line_iff hf he hdg.1).mpr h)
  have h := (normalized_lift hf he (outside_add_line hel hd)).1
  rw [translates hf he hd hel hd dim, ← lift_in hf he hel, ← ha] at h
  obtain ⟨b, hb⟩ := same_ray hdg.2 h
  have h' : b • e' + b • normalizedLift hf he d = a • e' + (1 : k) • normalizedLift hf he d := by
    simpa only [smul_add, one_smul] using hb
  obtain ⟨hba, hb1⟩ := pair_coeff he.2.1 hgd h'
  have ha1 : a = 1 := hba.symm.trans hb1
  rw [← ha, ha1, one_smul]

private theorem scalarUnique {e : V} (he : e ≠ 0) {a b : k}
    (h : a • e = b • e) : a = b := by
  have hz : (a - b) • e = 0 := by rw [sub_smul, h, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right he)

include hd in
private theorem lift_smul_out (dim : ∀ u v : V, ∃ w, ¬ InPlane (k := k) u v w)
    {a c : k} (ha : a ≠ 0) (hc : lift hf he d (a • e) = c • e')
    {x : V} (hx : ¬ InLine (k := k) e x) : lift hf he d (a • x) = c • lift hf he d x := by
  have hl : InLine (k := k) e e := ⟨1, one_smul _ _⟩
  have hax := (lift_normal hf he (d := d) (scale_outside hx ha)).1
  have hxe := outside_add_line hl hx
  have haex := (lift_normal hf he (d := d) (scale_outside hxe ha)).1
  have hr : Represents f (a • x) (lift hf he d x) := by
    simpa only [one_smul] using rep_scale (lift_normal hf he (d := d) hx).1 ha (one_ne_zero (α := k))
  have hr' : Represents f (a • (e + x)) (lift hf he d (e + x)) := by
    simpa only [one_smul] using rep_scale (lift_normal hf he (d := d) hxe).1 ha (one_ne_zero (α := k))
  obtain ⟨b, hb⟩ := same_ray hr hax
  obtain ⟨t, ht⟩ := same_ray hr' haex
  rw [smul_add, lift_add hf he hd dim, lift_add hf he hd dim, lift_anchor hf he hd dim,
    hc, ← hb, smul_add] at ht
  have h' : t • e' + t • lift hf he d x = c • e' + b • lift hf he d x := ht
  obtain ⟨htc, htb⟩ := pair_coeff he.2.1 (lift_outside hf he hx) h'
  rw [← hb, ← htb, htc]

private theorem lift_surj_out {y : V} (hy : ¬ InLine (k := k) e' y) :
    ∃ x, lift hf he d x = y := by
  have hf' : PreservesLines f.symm := by
    intro a b c a' b' c' ha hb hc
    exact (hf (flip_rep ha) (flip_rep hb) (flip_rep hc)).symm
  obtain ⟨x, hx⟩ := normal_exists hf' (flip_rep he) hy
  have hx' : ¬ InLine (k := k) e x := fun h => hy ((line_iff hf' (flip_rep he) hx.1).mpr h)
  exact ⟨x, normal_unique hf he hx' (lift_normal hf he hx') ⟨flip_rep hx.1, flip_rep hx.2⟩⟩

end Lift

/-!
The two anchor vectors and their comparison vectors are picked within finite
existential arguments. The normalized representative is uniquely specified,
and the scalar assigned to each field element is uniquely specified as well.
In a set-theoretic proof these two families are therefore graphs obtained by
separation, using no selection from a family of non-singleton sets.
-/

end OMA.S_mo_422305

open OMA.S_mo_422305 in
theorem OMA.solution : type_of% @OMA.S_mo_422305.main := by
  intro k V _ _ _ dim f hf
  obtain ⟨e, he₀⟩ := dim 0 0
  have he : e ≠ 0 := by
    intro h
    exact he₀ ⟨0, 0, by simp [h]⟩
  obtain ⟨e', he'⟩ := rep_exists f he
  obtain ⟨d, hd⟩ := dim e e
  have hd' : ¬ InLine (k := k) e d := fun h => hd ((line_plane e d).mp h)
  let A : V →+ V :=
    { toFun := lift hf he' d
      map_zero' := by rw [lift_in hf he' (line_zero e), zero_add, sub_self]
      map_add' := lift_add hf he' hd' dim }
  have heA : A e = e' := lift_anchor hf he' hd' dim
  have hnormal (x : V) (hx : ¬ InLine (k := k) e x) : Normalized f e e' x (A x) :=
    lift_normal hf he' hx
  have hline (x : V) (hx : InLine (k := k) e x) : InLine (k := k) e' (A x) :=
    lift_to_line hf he' hd' dim hx
  have hout (x : V) (hx : ¬ InLine (k := k) e x) : ¬ InLine (k := k) e' (A x) :=
    lift_outside hf he' hx
  have hkernel (x : V) (hx : A x = 0) : x = 0 := by
    by_cases h : InLine (k := k) e x
    · obtain ⟨a, ha⟩ := h
      have hxd := (hnormal (x + d) (outside_add_line ⟨a, ha⟩ hd')).1
      rw [map_add, hx, zero_add] at hxd
      obtain ⟨b, hb⟩ := same_ray (flip_rep (hnormal d hd').1) (flip_rep hxd)
      have h' : (0 : k) • e + b • d = a • e + (1 : k) • d := by
        simpa only [zero_smul, zero_add, one_smul, ha] using hb
      have h0 := ((pair_coeff he hd' h').1).symm
      rw [← ha, h0, zero_smul]
    · exact False.elim (hout x h (hx ▸ line_zero e'))
  have hinj : Function.Injective A := by
    intro x y h
    have h' : A (x - y) = 0 := by rw [map_sub, h, sub_self]
    exact sub_eq_zero.mp (hkernel _ h')
  have hsurjOut (y : V) (hy : ¬ InLine (k := k) e' y) : ∃ x, A x = y :=
    lift_surj_out hf he' hy
  have hsurj : Function.Surjective A := by
    intro y
    by_cases hy : InLine (k := k) e' y
    · obtain ⟨x, hx⟩ := hsurjOut (y + A d) (outside_add_line hy (hout d hd'))
      exact ⟨x - d, by rw [map_sub, hx, add_sub_cancel_right]⟩
    · exact hsurjOut y hy
  let σ : k → k := fun a => (hline (a • e) ⟨a, rfl⟩).choose
  have hσ (a : k) : σ a • e' = A (a • e) := (hline (a • e) ⟨a, rfl⟩).choose_spec
  have hσ0 : σ 0 = 0 := by
    apply scalarUnique he'.2.1
    simp only [hσ, zero_smul, map_zero]
  have hσ1 : σ 1 = 1 := by
    apply scalarUnique he'.2.1
    rw [hσ, one_smul, one_smul, heA]
  have hσadd (a b : k) : σ (a + b) = σ a + σ b := by
    apply scalarUnique he'.2.1
    rw [hσ, add_smul, add_smul, map_add, hσ, hσ]
  have hσinj : Function.Injective σ := by
    intro a b hab
    apply scalarUnique he
    apply hinj
    rw [← hσ, ← hσ, hab]
  have hσsurj : Function.Surjective σ := by
    intro b
    obtain ⟨x, hx⟩ := hsurj (b • e')
    have h : InLine (k := k) e x := by
      by_contra hl
      exact hout x hl ⟨b, hx.symm⟩
    obtain ⟨a, rfl⟩ := h
    exact ⟨a, scalarUnique he'.2.1 ((hσ a).trans hx)⟩
  have hscale (a : k) (x : V) (hx : ¬ InLine (k := k) e x) :
      A (a • x) = σ a • A x := by
    by_cases ha : a = 0
    · simp [ha, hσ0]
    · exact lift_smul_out hf he' hd' dim ha (hσ a).symm hx
  have hσmul (a b : k) : σ (a * b) = σ a * σ b := by
    by_cases hb : b = 0
    · simp [hb, hσ0]
    · apply scalarUnique (outside_ne (hout d hd'))
      rw [← hscale (a * b) d hd', mul_smul, hscale a (b • d) (scale_outside hd' hb),
        hscale b d hd', mul_smul]
  let σh : k →+* k :=
    { toFun := σ
      map_zero' := hσ0
      map_one' := hσ1
      map_add' := hσadd
      map_mul' := hσmul }
  refine ⟨RingEquiv.ofBijective σh ⟨hσinj, hσsurj⟩,
    AddEquiv.ofBijective A ⟨hinj, hsurj⟩, ?_, ?_⟩
  · change ∀ (a : k) (x : V), A (a • x) = σ a • A x
    intro a x
    by_cases hx : InLine (k := k) e x
    · obtain ⟨b, rfl⟩ := hx
      rw [← mul_smul, ← hσ, hσmul, mul_smul, hσ]
    · exact hscale a x hx
  · change ∀ x : V, x ≠ 0 → Represents f x (A x)
    intro x hx
    by_cases hl : InLine (k := k) e x
    · obtain ⟨a, rfl⟩ := hl
      have ha : a ≠ 0 := fun h => hx (by simp [h])
      have hsa : σ a ≠ 0 := fun h => ha (hσinj (h.trans hσ0.symm))
      rw [← hσ]
      exact rep_scale he' ha hsa
    · exact (hnormal x hl).1
