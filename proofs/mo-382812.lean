import OMAStatements.S_mo_382812
import Mathlib

open Set Metric MeasureTheory Manifold
open scoped ContDiff ENNReal

namespace M382
noncomputable section

abbrev E3 := EuclideanSpace ℝ (Fin 3)
/-- Lorentz space `(t, v)`. -/
abbrev LL := ℝ × E3
def B (x y : LL) : ℝ := inner ℝ x.2 y.2 - x.1 * y.1
def Cone : Set LL := {x | 0 < x.1 ∧ B x x < 0}
/-- hyperboloid -/
def HH : Set LL := {x | 0 < x.1 ∧ B x x = -1}

/-- linear automorphisms preserving the form and the future cone -/
def OO : Subgroup (LL ≃ₗ[ℝ] LL) where
  carrier := {g | (∀ x y, B (g x) (g y) = B x y) ∧ ∀ x, g x ∈ Cone ↔ x ∈ Cone}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨fun x y => by simp [ha, hb], fun x => by simp [ha', hb']⟩
  one_mem' := ⟨fun _ _ => rfl, fun _ => Iff.rfl⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · have := ha (a⁻¹ x) (a⁻¹ y)
      simpa using this.symm
    · have := ha' (a⁻¹ x)
      simpa using this.symm

/-- ball model → cone -/
def P (x : E3) : LL := (1 + ‖x‖ ^ 2, (2 : ℝ) • x)
/-- cone → ball model -/
def Q (y : LL) : E3 := (y.1 + Real.sqrt (-B y y))⁻¹ • y.2
def act (g : LL ≃ₗ[ℝ] LL) (x : E3) : E3 := Q (g (P x))

/-- interface: what the arithmetic part delivers (hyperboloid form) -/
def ArithH (m : ℕ) (c : ℝ) (G : Subgroup (LL ≃ₗ[ℝ] LL)) (h : Fin m → (LL ≃ₗ[ℝ] LL)) : Prop :=
  G ≤ OO ∧ (∀ i, h i ∈ OO) ∧
  (∀ i, ∀ γ ∈ G, γ ≠ 1 → ∀ y ∈ HH, ∀ z ∈ HH, y.1 < c → z.1 < c → γ (h i y) ≠ h i z) ∧
  (∀ z ∈ HH, ∃ i, ∃ γ ∈ G, ∃ y ∈ HH, y.1 < c ∧ γ (h i y) = z) ∧
  (∀ c' : ℝ, {γ | γ ∈ G ∧ ∃ y ∈ HH, y.1 ≤ c' ∧ (γ y).1 ≤ c'}.Finite)

/-- interface: the same in the ball model -/
def ArithB (m : ℕ) (r : ℝ) (G : Subgroup (LL ≃ₗ[ℝ] LL)) (h : Fin m → (LL ≃ₗ[ℝ] LL)) : Prop :=
  G ≤ OO ∧ (∀ i, h i ∈ OO) ∧
  (∀ i, ∀ γ ∈ G, γ ≠ 1 → ∀ x ∈ ball (0 : E3) r, ∀ y ∈ ball (0 : E3) r,
      act γ (act (h i) x) ≠ act (h i) y) ∧
  (∀ z ∈ ball (0 : E3) 1, ∃ i, ∃ γ ∈ G, ∃ x ∈ ball (0 : E3) r, act γ (act (h i) x) = z) ∧
  (∀ s < 1, {γ | γ ∈ G ∧ ∃ x ∈ closedBall (0 : E3) s, act γ x ∈ closedBall (0 : E3) s}.Finite)

theorem chamber (w a b c : ℝ) (hw : 0 ≤ w) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h0 : 2*a ≤ w) (h1 : 2*a+3*b ≤ 2*w) (h2 : 2*a+3*c ≤ 2*w) (h3 : 6*b ≤ 3*w) (h4 : 6*c ≤ 3*w)
    (h5 : 9*b+6*c ≤ 6*w) (h6 : 6*b+9*c ≤ 6*w) (h7 : 2*a+6*b+3*c ≤ 4*w) (h8 : 2*a+3*b+6*c ≤ 4*w)
    (h9 : 2*a+6*b+6*c ≤ 5*w) (h10 : 6*a+6*b+6*c ≤ 6*w) :
    2*a^2+3*b^2+3*c^2 ≤ (99/100) * w^2 := by
  wlog hbc : c ≤ b generalizing b c
  · have := this c b hc hb h2 h1 h4 h3 (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (le_of_not_ge hbc)
    linarith
  rw [← sub_nonneg] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hbc
  have hw2 := mul_nonneg hw hw
  rcases le_total a (w/4) with ka | ka <;> rw [← sub_nonneg] at ka
  · rcases le_total c (w/4) with kc | kc <;> rw [← sub_nonneg] at kc
    · linarith [mul_nonneg ha h7, mul_nonneg ha ka, mul_nonneg hc h7, mul_nonneg hc kc,
        mul_nonneg h3 h4, mul_nonneg h3 hbc, mul_nonneg h5 ka, mul_nonneg ka kc]
    · linarith [mul_nonneg hw h5, mul_nonneg ha h7, mul_nonneg ha h9, mul_nonneg h3 h9,
        mul_nonneg h5 ka, mul_nonneg h6 kc, mul_nonneg h7 hbc, mul_nonneg h9 kc,
        mul_nonneg hbc kc]
  · rcases le_total c (w/5) with kc | kc <;> rw [← sub_nonneg] at kc
    · linarith [mul_nonneg hb h1, mul_nonneg hc h7, mul_nonneg hc kc, mul_nonneg h0 h3,
        mul_nonneg h0 h7, mul_nonneg h0 ka, mul_nonneg h1 hbc, mul_nonneg h3 h10,
        mul_nonneg h10 ka]
    · linarith [mul_nonneg ha h10, mul_nonneg hb h7, mul_nonneg hc h10, mul_nonneg h0 h7,
        mul_nonneg h0 ka, mul_nonneg h3 h10, mul_nonneg h7 hbc, mul_nonneg h9 kc,
        mul_nonneg ka kc]

namespace PA
-- BEGIN partA1
theorem B_comm (x y : LL) : B x y = B y x := by
  unfold B; rw [real_inner_comm]; ring
theorem B_add_left (x y z : LL) : B (x + y) z = B x z + B y z := by
  simp only [B, Prod.snd_add, Prod.fst_add, inner_add_left]; ring
theorem B_smul_left (c : ℝ) (x y : LL) : B (c • x) y = c * B x y := by
  simp only [B, Prod.smul_snd, Prod.smul_fst, real_inner_smul_left, smul_eq_mul]; ring
theorem B_neg_left (x y : LL) : B (-x) y = -B x y := by
  simp only [B, Prod.snd_neg, Prod.fst_neg, inner_neg_left]; ring
theorem B_sub_left (x y z : LL) : B (x - y) z = B x z - B y z := by
  rw [sub_eq_add_neg, B_add_left, B_neg_left]; ring
theorem B_add_right (x y z : LL) : B x (y + z) = B x y + B x z := by
  rw [B_comm, B_add_left, B_comm y, B_comm z]
theorem B_smul_right (c : ℝ) (x y : LL) : B x (c • y) = c * B x y := by
  rw [B_comm, B_smul_left, B_comm y]
theorem B_neg_right (x y : LL) : B x (-y) = -B x y := by
  rw [B_comm, B_neg_left, B_comm y]
theorem B_sub_right (x y z : LL) : B x (y - z) = B x y - B x z := by
  rw [B_comm, B_sub_left, B_comm y, B_comm z]
theorem B_self (x : LL) : B x x = ‖x.2‖ ^ 2 - x.1 ^ 2 := by
  unfold B; rw [real_inner_self_eq_norm_sq]; ring

theorem norm_le_of_causal {w : LL} (h0 : 0 ≤ w.1) (hw : B w w ≤ 0) : ‖w.2‖ ≤ w.1 := by
  rw [B_self] at hw
  exact abs_le_of_sq_le_sq' (by linarith) h0 |>.2

/-- a future timelike and a future causal vector have nonpositive product -/
theorem causal {x w : LL} (hx : x ∈ Cone) (h0 : 0 ≤ w.1) (hw : B w w ≤ 0) : B x w ≤ 0 := by
  have h1 := norm_le_of_causal hx.1.le hx.2.le
  have h2 := norm_le_of_causal h0 hw
  have h3 := real_inner_le_norm x.2 w.2
  have h4 : ‖x.2‖ * ‖w.2‖ ≤ x.1 * w.1 := mul_le_mul h1 h2 (norm_nonneg _) hx.1.le
  unfold B; linarith

theorem causal' {x w : LL} (hx : x ∈ Cone) (h0 : w.1 ≤ 0) (hw : B w w ≤ 0) : 0 ≤ B x w := by
  have := causal (w := -w) hx (by simpa using h0) (by rw [B_neg_left, B_neg_right]; linarith)
  rw [B_neg_right] at this; linarith

/-- nested walls -/
theorem nest {u v x : LL} (hu : B u u = 1) (hv : B v v = 1) (huv : 1 ≤ B u v) (h : u.1 ≤ v.1)
    (hx : x ∈ Cone) : B x v ≤ B x u := by
  have := causal' (w := u - v) hx (by simpa using h)
    (by rw [B_sub_left, B_sub_right, B_sub_right, B_comm v u]; linarith)
  rw [B_sub_right] at this; linarith

/-- walls with product at most `-1`: no point is beyond both -/
theorem not_both {u v x : LL} (hu : B u u = 1) (hv : B v v = 1) (huv : B u v ≤ -1)
    (h : 0 ≤ u.1 + v.1) (hx : x ∈ Cone) : B x u + B x v ≤ 0 := by
  have := causal (w := u + v) hx (by simpa using h)
    (by rw [B_add_left, B_add_right, B_add_right, B_comm v u]; linarith)
  rwa [B_add_right] at this

theorem eq_of_same_height {u v : LL} (hu : B u u = 1) (hv : B v v = 1) (huv : 1 ≤ B u v)
    (h : u.1 = v.1) : u = v := by
  have h1 : B (u - v) (u - v) ≤ 0 := by
    rw [B_sub_left, B_sub_right, B_sub_right, B_comm v u]; linarith
  have h2 := norm_le_of_causal (w := u - v) (by simp [h]) h1
  have h3 : (u - v).2 = 0 := by
    rw [← norm_le_zero_iff]; simpa [h] using h2
  exact Prod.ext h (sub_eq_zero.1 (by simpa using h3))

/-- reflection in a unit spacelike vector -/
def Rf (u : LL) (hu : B u u = 1) : LL ≃ₗ[ℝ] LL :=
  LinearEquiv.ofInvolutive
    { toFun := fun x => x - (2 * B x u) • u
      map_add' := fun x y => by rw [B_add_left]; module
      map_smul' := fun c x => by rw [B_smul_left]; simp only [RingHom.id_apply]; module }
    (fun x => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [B_sub_left, B_smul_left, hu]; module)

theorem Rf_apply (u : LL) (hu : B u u = 1) (x : LL) : Rf u hu x = x - (2 * B x u) • u := rfl

theorem Rf_B (u : LL) (hu : B u u = 1) (x y : LL) : B (Rf u hu x) (Rf u hu y) = B x y := by
  simp only [Rf_apply, B_sub_left, B_sub_right, B_smul_left, B_smul_right, hu, B_comm u y]; ring

theorem Rf_cone (u : LL) (hu : B u u = 1) {x : LL} (hx : x ∈ Cone) : Rf u hu x ∈ Cone := by
  have h1 : B (Rf u hu x) (Rf u hu x) < 0 := by rw [Rf_B]; exact hx.2
  refine ⟨?_, h1⟩
  by_contra h
  have h2 := causal' hx (not_lt.1 h) h1.le
  rw [Rf_apply, B_sub_right, B_smul_right] at h2
  nlinarith [hx.2, sq_nonneg (B x u)]

/-- a set of outward unit normals which are pairwise orthogonal or have product `≤ -1` -/
structure Good (S : Set LL) : Prop where
  unit : ∀ u ∈ S, B u u = 1
  pos : ∀ u ∈ S, 0 < u.1
  ra : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → B u v = 0 ∨ B u v ≤ -1

/-- group generated by the reflections -/
def Gc (S : Set LL) : Subgroup (LL ≃ₗ[ℝ] LL) :=
  Subgroup.closure {g | ∃ u, ∃ h : B u u = 1, u ∈ S ∧ g = Rf u h}

def Step (S : Set LL) (x y : LL) : Prop :=
  x ∈ Cone ∧ ∃ u, ∃ h : B u u = 1, u ∈ S ∧ 0 < B x u ∧ y = Rf u h x

theorem Good.diamond {S : Set LL} (hS : Good S) (a b c : LL) (h1 : Step S a b) (h2 : Step S a c) :
    ∃ d, Relation.ReflGen (Step S) b d ∧ Relation.ReflTransGen (Step S) c d := by
  obtain ⟨ha, u, hu, huS, hau, rfl⟩ := h1
  obtain ⟨-, v, hv, hvS, hav, rfl⟩ := h2
  by_cases huv : u = v
  · subst huv; exact ⟨_, .refl, .refl⟩
  have h0 : B u v = 0 := by
    rcases hS.ra u huS v hvS huv with h | h
    · exact h
    · have := not_both hu hv h (by linarith [hS.pos u huS, hS.pos v hvS]) ha
      linarith
  have h0' : B v u = 0 := by rw [B_comm]; exact h0
  refine ⟨Rf v hv (Rf u hu a), .single ⟨Rf_cone u hu ha, v, hv, hvS, ?_, rfl⟩,
    .single ⟨Rf_cone v hv ha, u, hu, huS, ?_, ?_⟩⟩
  · rw [Rf_apply, B_sub_left, B_smul_left, h0]; simpa using hav
  · rw [Rf_apply, B_sub_left, B_smul_left, h0']; simpa using hau
  · simp only [Rf_apply, B_sub_left, B_smul_left, h0, h0']; module

theorem Good.equiv {S : Set LL} (hS : Good S) :
    Equivalence (Relation.Join (Relation.ReflTransGen (Step S))) :=
  Relation.equivalence_join_reflTransGen hS.diamond

theorem Gc_props {S : Set LL} {g : LL ≃ₗ[ℝ] LL} (hg : g ∈ Gc S) :
    (∀ x y, B (g x) (g y) = B x y) ∧ (∀ x, g x ∈ Cone ↔ x ∈ Cone) := by
  induction hg using Subgroup.closure_induction with
  | mem g h =>
    obtain ⟨u, hu, -, rfl⟩ := h
    refine ⟨Rf_B u hu, fun x => ⟨fun h => ?_, Rf_cone u hu⟩⟩
    have := Rf_cone u hu h
    rwa [show Rf u hu (Rf u hu x) = x from (Rf u hu).left_inv x] at this
  | one => exact ⟨fun _ _ => rfl, fun _ => Iff.rfl⟩
  | mul a b _ _ ha hb =>
    exact ⟨fun x y => by simp [ha.1, hb.1], fun x => by simp [ha.2, hb.2]⟩
  | inv a _ ha =>
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · simpa using (ha.1 (a⁻¹ x) (a⁻¹ y)).symm
    · simpa using (ha.2 (a⁻¹ x)).symm

theorem Good.orbit {S : Set LL} (hS : Good S) {g : LL ≃ₗ[ℝ] LL} (hg : g ∈ Gc S) :
    ∀ x ∈ Cone, Relation.Join (Relation.ReflTransGen (Step S)) x (g x) := by
  induction hg using Subgroup.closure_induction with
  | mem g h =>
    obtain ⟨u, hu, huS, rfl⟩ := h
    intro x hx
    rcases lt_trichotomy (B x u) 0 with h | h | h
    · refine hS.equiv.symm ⟨x, .single ⟨Rf_cone u hu hx, u, hu, huS, ?_, ?_⟩, .refl⟩
      · rw [Rf_apply, B_sub_left, B_smul_left, hu]; linarith
      · exact ((Rf u hu).left_inv x).symm
    · have : Rf u hu x = x := by rw [Rf_apply, h]; module
      rw [this]; exact hS.equiv.refl x
    · exact ⟨Rf u hu x, .single ⟨hx, u, hu, huS, h, rfl⟩, .refl⟩
  | one => exact fun x _ => hS.equiv.refl x
  | mul a b ha hb iha ihb =>
    intro x hx
    exact hS.equiv.trans (ihb x hx) (iha (b x) (((Gc_props hb).2 x).2 hx))
  | inv a ha iha =>
    intro x hx
    have h1 : a⁻¹ x ∈ Cone := ((Gc_props (Subgroup.inv_mem _ ha)).2 x).2 hx
    have := iha (a⁻¹ x) h1
    rw [show a (a⁻¹ x) = x from a.apply_symm_apply x] at this
    exact hS.equiv.symm this

/-- the closed chamber of `S` -/
def Ch (S : Set LL) : Set LL := {x | x ∈ Cone ∧ ∀ u ∈ S, B x u ≤ 0}

theorem Ch_normal {S : Set LL} {x y : LL} (hx : x ∈ Ch S)
    (h : Relation.ReflTransGen (Step S) x y) : y = x := by
  rcases h.cases_head with h | ⟨z, ⟨-, u, -, hu, h0, -⟩, -⟩
  · exact h.symm
  · exact absurd (hx.2 u hu) (not_le.2 h0)

/-- the chamber is a strict fundamental domain -/
theorem Good.strict {S : Set LL} (hS : Good S) {g : LL ≃ₗ[ℝ] LL} (hg : g ∈ Gc S) {x : LL}
    (hx : x ∈ Ch S) (hgx : g x ∈ Ch S) : g x = x := by
  obtain ⟨z, h1, h2⟩ := hS.orbit hg x hx.1
  exact (Ch_normal hgx h2).symm.trans (Ch_normal hx h1)

-- BEGIN partA2
/-- lattice vectors of `-x₀² + 2x₁² + 3x₂² + 3x₃²` inside Lorentz space -/
def lat (r : Fin 4 → ℤ) : LL :=
  ((r 0 : ℝ), !₂[Real.sqrt 2 * r 1, Real.sqrt 3 * r 2, Real.sqrt 3 * r 3])
def qz (r s : Fin 4 → ℤ) : ℤ :=
  -(r 0 * s 0) + 2 * (r 1 * s 1) + 3 * (r 2 * s 2) + 3 * (r 3 * s 3)

theorem B_lat (r s : Fin 4 → ℤ) : B (lat r) (lat s) = qz r s := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp only [B, lat, qz, PiLp.inner_apply, Fin.sum_univ_three]
  simp
  linear_combination ((r 1 : ℝ) * s 1) * h2 + ((r 2 : ℝ) * s 2 + (r 3 : ℝ) * s 3) * h3

theorem qz_comm (r s : Fin 4 → ℤ) : qz r s = qz s r := by unfold qz; ring

theorem lat_add (r s : Fin 4 → ℤ) : lat (r + s) = lat r + lat s := by
  refine Prod.ext (by simp [lat]) ?_
  ext i; fin_cases i <;> simp [lat] <;> ring
theorem lat_smul (z : ℤ) (r : Fin 4 → ℤ) : lat (z • r) = (z : ℝ) • lat r := by
  refine Prod.ext (by simp [lat]) ?_
  ext i; fin_cases i <;> simp [lat] <;> ring
theorem lat_injective : Function.Injective lat := by
  intro r s h
  have h0 : (r 0 : ℝ) = s 0 := congrArg Prod.fst h
  have h1 := congrArg (fun x : LL => x.2 0) h
  have h2 := congrArg (fun x : LL => x.2 1) h
  have h3 := congrArg (fun x : LL => x.2 2) h
  simp [lat] at h1 h2 h3
  funext i; fin_cases i
  · exact_mod_cast h0
  · exact h1
  · exact h2
  · exact h3

/-- the form is anisotropic (descent mod 3) -/
theorem aniso {r : Fin 4 → ℤ} (h : qz r r = 0) : r = 0 := by
  have key : ∀ s : Fin 4 → ℤ, qz s s = 0 → ∀ i, (3 : ℤ) ∣ s i := by
    intro s hs
    unfold qz at hs
    have h01 : (3 : ℤ) ∣ s 0 ∧ (3 : ℤ) ∣ s 1 := by
      have h' : (s 0 * s 0 - 2 * (s 1 * s 1)) % 3 = 0 := by omega
      have a0 := Int.emod_emod_of_dvd (s 0) (dvd_refl 3)
      rcases (by omega : s 0 % 3 = 0 ∨ s 0 % 3 = 1 ∨ s 0 % 3 = 2) with a | a | a <;>
      rcases (by omega : s 1 % 3 = 0 ∨ s 1 % 3 = 1 ∨ s 1 % 3 = 2) with b | b | b <;>
      simp [Int.sub_emod, Int.mul_emod, a, b] at h' <;>
      exact ⟨Int.dvd_of_emod_eq_zero a, Int.dvd_of_emod_eq_zero b⟩
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h01
    have h23 : (s 2 * s 2 + s 3 * s 3) % 3 = 0 := by
      have : s 2 * s 2 + s 3 * s 3 = 3 * (a * a - 2 * (b * b)) := by
        rw [ha, hb] at hs; linarith
      omega
    have h23' : (3 : ℤ) ∣ s 2 ∧ (3 : ℤ) ∣ s 3 := by
      rcases (by omega : s 2 % 3 = 0 ∨ s 2 % 3 = 1 ∨ s 2 % 3 = 2) with a | a | a <;>
      rcases (by omega : s 3 % 3 = 0 ∨ s 3 % 3 = 1 ∨ s 3 % 3 = 2) with b | b | b <;>
      simp [Int.add_emod, Int.mul_emod, a, b] at h23 <;>
      exact ⟨Int.dvd_of_emod_eq_zero a, Int.dvd_of_emod_eq_zero b⟩
    intro i; fin_cases i
    · exact ⟨a, ha⟩
    · exact ⟨b, hb⟩
    · exact h23'.1
    · exact h23'.2
  have pow : ∀ n : ℕ, ∀ i, (3 : ℤ) ^ n ∣ r i := by
    intro n
    induction n with
    | zero => intro i; simp
    | succ n ih =>
      choose s hs using ih
      have h1 : qz s s = 0 := by
        have : (3 : ℤ) ^ n * 3 ^ n * qz s s = 0 := by
          rw [← h]; unfold qz; rw [hs 0, hs 1, hs 2, hs 3]; ring
        exact (mul_eq_zero.1 this).resolve_left (by positivity)
      intro i
      obtain ⟨t, ht⟩ := key s h1 i
      exact ⟨t, by rw [hs i, ht]; ring⟩
  funext i
  by_contra hi
  have h1 := Int.le_of_dvd (abs_pos.2 hi) ((dvd_abs _ _).2 (pow (r i).natAbs i))
  have h2 : (r i).natAbs < 3 ^ (r i).natAbs := Nat.lt_pow_self (by norm_num)
  have h3 : ((r i).natAbs : ℤ) = |r i| := Int.natCast_natAbs _
  have h4 : ((r i).natAbs : ℤ) < 3 ^ (r i).natAbs := by exact_mod_cast h2
  omega

def IsRoot (r : Fin 4 → ℤ) : Prop := 0 < qz r r ∧ ∀ s, qz r r ∣ qz r s
def nr (r : Fin 4 → ℤ) : LL := (Real.sqrt (qz r r : ℝ))⁻¹ • lat r
/-- normalized roots -/
def NR : Set LL := {u | ∃ r, IsRoot r ∧ u = nr r}

theorem IsRoot.le_six {r : Fin 4 → ℤ} (h : IsRoot r) : qz r r ≤ 6 := by
  obtain ⟨hk, hd⟩ := h
  obtain ⟨a, ha⟩ := hd ![1, 0, 0, 0]
  obtain ⟨b, hb⟩ := hd ![0, 1, 0, 0]
  obtain ⟨c, hc⟩ := hd ![0, 0, 1, 0]
  obtain ⟨d, hd⟩ := hd ![0, 0, 0, 1]
  set k := qz r r with hkdef
  simp [qz] at ha hb hc hd
  have hk' : k = -(r 0 * r 0) + 2 * (r 1 * r 1) + 3 * (r 2 * r 2) + 3 * (r 3 * r 3) := hkdef
  have h6 : k * 6 = k * (k * (-(6 * a ^ 2) + 3 * b ^ 2 + 2 * c ^ 2 + 2 * d ^ 2)) := by
    have e0 : r 0 = -(k * a) := by linarith
    have : k * 6 = -6 * (r 0) ^ 2 + 3 * (2 * r 1) ^ 2 + 2 * (3 * r 2) ^ 2 + 2 * (3 * r 3) ^ 2 := by
      rw [hk']; ring
    rw [this, e0, hb, hc, hd]; ring
  exact Int.le_of_dvd (by norm_num) ⟨_, mul_left_cancel₀ hk.ne' h6⟩

theorem B_nr (r s : Fin 4 → ℤ) :
    B (nr r) (nr s) = (Real.sqrt (qz r r : ℝ))⁻¹ * ((Real.sqrt (qz s s : ℝ))⁻¹ * qz r s) := by
  rw [nr, nr, B_smul_left, B_smul_right, B_lat]

theorem NR_unit {u : LL} (hu : u ∈ NR) : B u u = 1 := by
  obtain ⟨r, ⟨hr, -⟩, rfl⟩ := hu
  have hk : (0 : ℝ) < qz r r := by exact_mod_cast hr
  rw [B_nr, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hk.le, inv_mul_cancel₀ hk.ne']

/-- walls of roots are orthogonal or disjoint -/
theorem NR_ra {u v : LL} (hu : u ∈ NR) (hv : v ∈ NR) : B u v = 0 ∨ 1 ≤ |B u v| := by
  obtain ⟨r, ⟨hr, hr'⟩, rfl⟩ := hu
  obtain ⟨s, ⟨hs, hs'⟩, rfl⟩ := hv
  by_cases h0 : qz r s = 0
  · left; rw [B_nr, h0]; simp
  right
  obtain ⟨a, ha⟩ := hr' s
  obtain ⟨b, hb⟩ := hs' r
  rw [qz_comm s r] at hb
  have hk : (0 : ℝ) < qz r r := by exact_mod_cast hr
  have hl : (0 : ℝ) < qz s s := by exact_mod_cast hs
  have h1 : qz r r * qz s s ≤ qz r s ^ 2 := by
    have e : qz r s ^ 2 = (qz r r * qz s s) * (a * b) := by
      calc qz r s ^ 2 = qz r s * qz r s := sq _
        _ = (qz r r * a) * (qz s s * b) := by rw [← ha, ← hb]
        _ = _ := by ring
    have hp : 0 < qz r r * qz s s := mul_pos hr hs
    have hq : 0 < qz r s ^ 2 := by positivity
    have : 0 < a * b := by
      rw [e] at hq; exact (mul_pos_iff_of_pos_left hp).1 hq
    rw [e]; nlinarith
  have h2 : (qz r r : ℝ) * qz s s ≤ (qz r s : ℝ) ^ 2 := by exact_mod_cast h1
  have h3 : (B (nr r) (nr s)) ^ 2 = (qz r s : ℝ) ^ 2 / (qz r r * qz s s) := by
    rw [B_nr, mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hk.le, Real.sq_sqrt hl.le]
    field_simp
  have h4 : 1 ≤ (B (nr r) (nr s)) ^ 2 := by
    rw [h3, le_div_iff₀ (mul_pos hk hl)]; linarith
  exact (one_le_sq_iff_one_le_abs _).1 h4

theorem fin_lat (K C : ℤ) : {r : Fin 4 → ℤ | qz r r ≤ K ∧ |r 0| ≤ C}.Finite := by
  refine (Set.finite_Icc (fun _ : Fin 4 => -(|K| + C ^ 2 + |C| + 1))
    (fun _ => |K| + C ^ 2 + |C| + 1)).subset ?_
  rintro r ⟨h1, h2⟩
  have hK := le_abs_self K
  have hC := le_abs_self C
  have hK0 := abs_nonneg K
  have hC0 := abs_nonneg C
  have h3 : r 0 * r 0 ≤ C ^ 2 := by
    have := abs_le.1 h2; nlinarith [abs_nonneg (r 0)]
  unfold qz at h1
  have b : ∀ x : ℤ, x * x ≤ |K| + C ^ 2 → -(|K| + C ^ 2 + |C| + 1) ≤ x ∧ x ≤ |K| + C ^ 2 + |C| + 1 := by
    intro x hx; constructor <;> nlinarith [sq_nonneg C]
  have g1 := b (r 1) (by nlinarith [mul_self_nonneg (r 1), mul_self_nonneg (r 2), mul_self_nonneg (r 3)])
  have g2 := b (r 2) (by nlinarith [mul_self_nonneg (r 1), mul_self_nonneg (r 2), mul_self_nonneg (r 3)])
  have g3 := b (r 3) (by nlinarith [mul_self_nonneg (r 1), mul_self_nonneg (r 2), mul_self_nonneg (r 3)])
  have g0 := b (r 0) (by nlinarith)
  constructor <;> intro i <;> fin_cases i <;> simp <;> linarith [g0.1, g0.2, g1.1, g1.2, g2.1, g2.2, g3.1, g3.2]

/-- finitely many normalized roots of bounded height -/
theorem fin_NR (C : ℝ) : {u | u ∈ NR ∧ |u.1| ≤ C}.Finite := by
  refine ((fin_lat 6 ⌈3 * C⌉).image nr).subset ?_
  rintro u ⟨⟨r, hr, rfl⟩, h⟩
  refine ⟨r, ⟨hr.le_six, ?_⟩, rfl⟩
  have hk : (0 : ℝ) < qz r r := by exact_mod_cast hr.1
  have hk6 : (qz r r : ℝ) ≤ 6 := by exact_mod_cast hr.le_six
  have hs : 0 < Real.sqrt (qz r r : ℝ) := Real.sqrt_pos.2 hk
  have hs3 : Real.sqrt (qz r r : ℝ) ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have h1 : |(nr r).1| = (Real.sqrt (qz r r : ℝ))⁻¹ * |(r 0 : ℝ)| := by
    simp only [nr, lat, Prod.smul_fst, smul_eq_mul, abs_mul]
    rw [abs_of_pos (inv_pos.2 hs)]
  rw [h1, inv_mul_le_iff₀ hs] at h
  have hC : 0 ≤ C := by
    by_contra hC
    nlinarith [abs_nonneg (r 0 : ℝ)]
  have h2 : (|r 0| : ℝ) ≤ 3 * C := h.trans (by nlinarith)
  have : ((|r 0| : ℤ) : ℝ) ≤ (⌈3 * C⌉ : ℝ) := by push_cast; exact h2.trans (Int.le_ceil _)
  exact_mod_cast this

/-- faces of the chamber cut out by all walls of height at least `n` -/
def Sn (n : ℝ) : Set LL :=
  {u | u ∈ NR ∧ n ≤ u.1 ∧ ∀ v ∈ NR, n ≤ v.1 → 1 ≤ B u v → u.1 ≤ v.1}

theorem Sn_good {n : ℝ} (hn : 0 < n) : Good (Sn n) where
  unit u hu := NR_unit hu.1
  pos u hu := hn.trans_le hu.2.1
  ra u hu v hv huv := by
    rcases NR_ra hu.1 hv.1 with h | h
    · exact Or.inl h
    rcases le_abs.1 h with h | h
    · exact absurd (eq_of_same_height (NR_unit hu.1) (NR_unit hv.1) h
        (le_antisymm (hu.2.2 v hv.1 hv.2.1 h) (hv.2.2 u hu.1 hu.2.1 (by rwa [B_comm])))) huv
    · right; linarith

/-- a point beyond some wall of height `≥ n` is beyond a face -/
theorem Sn_face {n : ℝ} (hn : 0 < n) {x v : LL} (hx : x ∈ Cone) (hv : v ∈ NR) (hvn : n ≤ v.1)
    (h : 0 < B x v) : ∃ u ∈ Sn n, 0 < B x u := by
  have hfin : {u | u ∈ NR ∧ n ≤ u.1 ∧ u.1 ≤ v.1 ∧ 0 < B x u}.Finite :=
    (fin_NR v.1).subset fun u hu => ⟨hu.1, abs_le.2 ⟨by linarith [hu.2.1], hu.2.2.1⟩⟩
  obtain ⟨u, ⟨hu, hun, huv, hxu⟩, hmin⟩ :=
    Set.exists_min_image _ (fun u : LL => u.1) hfin ⟨v, hv, hvn, le_rfl, h⟩
  refine ⟨u, ⟨hu, hun, fun w hw hwn huw => ?_⟩, hxu⟩
  by_contra hlt
  have hlt := not_le.1 hlt
  have := nest (NR_unit hw) (NR_unit hu) (by rwa [B_comm]) hlt.le hx
  exact absurd (hmin w ⟨hw, hwn, hlt.le.trans huv, hxu.trans_le this⟩) (not_le.2 hlt)
-- END partA2

-- BEGIN partA3
def pt : LL := (1, 0)
theorem B_pt (x : LL) : B x pt = -x.1 := by simp [B, pt]
theorem pt_cone : pt ∈ Cone := by simp [Cone, B, pt]

/-- the ball of radius `arsinh n` about `pt` lies in the chamber -/
theorem ball_Ch {n : ℝ} (hn : 0 < n) {x : LL} (hx : x ∈ Cone)
    (h : x.1 ^ 2 ≤ (1 + n ^ 2) * (-B x x)) : x ∈ Ch (Sn n) := by
  refine ⟨hx, fun u hu => ?_⟩
  have hu1 := NR_unit hu.1
  have hun := hu.2.1
  have hx2 := hx.2
  rw [B_self] at hu1 h hx2
  have h3 := real_inner_le_norm x.2 u.2
  have hN : n ^ 2 ≤ u.1 ^ 2 := by nlinarith
  have hY : ‖x.2‖ ^ 2 ≤ u.1 ^ 2 * (x.1 ^ 2 - ‖x.2‖ ^ 2) := by
    have : n ^ 2 * (x.1 ^ 2 - ‖x.2‖ ^ 2) ≤ u.1 ^ 2 * (x.1 ^ 2 - ‖x.2‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hN (by linarith)
    linarith
  have h4 : ‖x.2‖ * ‖u.2‖ ≤ x.1 * u.1 := by
    refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg hx.1.le (hn.le.trans hun))).2
    have : ‖u.2‖ ^ 2 = 1 + u.1 ^ 2 := by linarith
    rw [mul_pow, mul_pow, this]; linarith
  unfold B; linarith

/-- no wall of the group comes closer to `pt` than height `n` -/
theorem wall_height {n : ℝ} (hn : 0 < n) {g : LL ≃ₗ[ℝ] LL} (hg : g ∈ Gc (Sn n)) {u : LL}
    (hu : u ∈ Sn n) : n ≤ |(g u).1| := by
  by_contra hlt
  have hlt := not_le.1 hlt
  have hu1 := NR_unit hu.1
  set w := g u with hw
  have hw1 : B w w = 1 := by rw [hw, (Gc_props hg).1]; exact hu1
  have hmem : Rf w hw1 ∈ Gc (Sn n) := by
    have e : Rf w hw1 = g * Rf u hu1 * g⁻¹ := by
      ext1 x
      have hx : g (g⁻¹ x) = x := g.apply_symm_apply x
      have hb : B x w = B (g⁻¹ x) u := by
        rw [← (Gc_props hg).1 (g⁻¹ x) u, hx]
      simp only [LinearEquiv.mul_apply, Rf_apply, map_sub, map_smul, hx, hw]
      rw [← hb]
    rw [e]
    exact mul_mem (mul_mem hg (Subgroup.subset_closure ⟨u, hu1, hu, rfl⟩)) (inv_mem hg)
  set a := w.1 with ha
  have haD : a ^ 2 < n ^ 2 := by
    have := abs_nonneg a; rw [← sq_abs a]; nlinarith
  set ε := (n ^ 2 - a ^ 2) / (4 * (1 + n ^ 2)) with hε
  have hp : 0 < 1 + n ^ 2 := by positivity
  have hε0 : 0 < ε := div_pos (by linarith) (by positivity)
  have hε4 : ε * (4 * (1 + n ^ 2)) = n ^ 2 - a ^ 2 := div_mul_cancel₀ _ (by positivity)
  have hε1 : ε ≤ 1 / 4 := by
    rw [hε, div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg a]
  have key : ∀ e : ℝ, e ^ 2 = ε ^ 2 → pt + (a + e) • w ∈ Ch (Sn n) := by
    intro e he
    have hBB : B (pt + (a + e) • w) (pt + (a + e) • w) = -1 - a ^ 2 + e ^ 2 := by
      have h1 : B pt w = -a := by rw [B_comm, B_pt]
      have h2 : B pt pt = -1 := by rw [B_pt]; rfl
      have h3 : B w pt = -a := B_pt w
      simp only [B_add_left, B_add_right, B_smul_left, B_smul_right, hw1, h1, h2, h3]
      ring
    have h1 : (pt + (a + e) • w).1 = 1 + a ^ 2 + e * a := by
      simp only [pt, Prod.fst_add, Prod.smul_fst, smul_eq_mul, ← ha]; ring
    have he1 : |e| = ε := by rw [← abs_of_pos hε0]; exact (sq_eq_sq_iff_abs_eq_abs _ _).1 he
    have hea : |e * a| ≤ ε * ((1 + a ^ 2) / 2) := by
      rw [abs_mul, he1]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (|a| - 1), sq_abs a]) hε0.le
    have hea' := abs_le.1 hea
    have hA : 1 ≤ 1 + a ^ 2 := by nlinarith [sq_nonneg a]
    refine ball_Ch hn ⟨?_, ?_⟩ ?_
    · rw [h1]; nlinarith
    · rw [hBB, he]; nlinarith
    · rw [h1, hBB, he]
      have e1 : (e * a) ^ 2 = ε ^ 2 * a ^ 2 := by rw [mul_pow, he]
      have e2 : (1 + a ^ 2 + e * a) ^ 2
          = (1 + a ^ 2) ^ 2 + 2 * (1 + a ^ 2) * (e * a) + ε ^ 2 * a ^ 2 := by rw [← e1]; ring
      have e3 : 2 * (1 + a ^ 2) * (e * a) ≤ (1 + a ^ 2) * (ε * (1 + a ^ 2)) := by nlinarith
      have e4 : ε ^ 2 * (a ^ 2 + (1 + n ^ 2)) ≤ ε * (1 + n ^ 2) / 2 := by nlinarith
      have e5 : (1 + a ^ 2) * (ε * (1 + a ^ 2)) ≤ (1 + a ^ 2) * (ε * (1 + n ^ 2)) := by gcongr
      have e6 : ε * (1 + n ^ 2) ≤ (1 + a ^ 2) * (ε * (1 + n ^ 2)) := by
        nlinarith [mul_pos hε0 hp]
      have e7 : (1 + n ^ 2) * (1 + a ^ 2)
          = (1 + a ^ 2) ^ 2 + (1 + a ^ 2) * (ε * (4 * (1 + n ^ 2))) := by rw [hε4]; ring
      rw [e2]
      nlinarith
  have hz : Rf w hw1 (pt + (a + ε) • w) = pt + (a + -ε) • w := by
    have h1 : B (pt + (a + ε) • w) w = ε := by
      rw [B_add_left, B_smul_left, hw1, B_comm, B_pt, ← ha]; ring
    rw [Rf_apply, h1]; module
  have hfix := (Sn_good hn).strict hmem (key ε rfl) (by rw [hz]; exact key (-ε) (by ring))
  rw [hz] at hfix
  have h0 : (2 * ε) • w = 0 := by
    have := sub_eq_zero.2 hfix.symm
    rw [← this]; module
  have hw0 : w = 0 := (smul_eq_zero.1 h0).resolve_left (by positivity)
  rw [hw0] at hw1; simp [B] at hw1

/-- an element fixing `pt` is trivial -/
theorem fix_pt {n : ℝ} (hn : 0 < n) {g : LL ≃ₗ[ℝ] LL} (hg : g ∈ Gc (Sn n)) (h : g pt = pt) :
    g = 1 := by
  have hgx : ∀ x : LL, (g x).1 = x.1 := fun x => by
    have := (Gc_props hg).1 x pt
    rw [h, B_pt, B_pt] at this; linarith
  have hfix : ∀ x ∈ Cone, x.1 ^ 2 ≤ (1 + n ^ 2) * (-B x x) → g x = x := fun x hx hb =>
    (Sn_good hn).strict hg (ball_Ch hn hx hb)
      (ball_Ch hn (((Gc_props hg).2 x).2 hx) (by rw [hgx, (Gc_props hg).1]; exact hb))
  ext1 v
  have c1 : Continuous fun e : ℝ => (pt + e • v).1 := by fun_prop
  have c2 : Continuous fun e : ℝ => B (pt + e • v) (pt + e • v) := by unfold B; fun_prop
  have hB0 : B (pt + (0 : ℝ) • v) (pt + (0 : ℝ) • v) = -1 := by
    rw [zero_smul, add_zero, B_pt]; rfl
  have h10 : (pt + (0 : ℝ) • v).1 = 1 := by rw [zero_smul, add_zero]; rfl
  have ev : ∀ᶠ e : ℝ in nhds 0, 0 < (pt + e • v).1 ∧ B (pt + e • v) (pt + e • v) < 0 ∧
      (pt + e • v).1 ^ 2 < (1 + n ^ 2) * (-B (pt + e • v) (pt + e • v)) := by
    refine (c1.continuousAt.eventually_const_lt
      (by show (0 : ℝ) < (pt + (0 : ℝ) • v).1; rw [h10]; norm_num)).and
      ((c2.continuousAt.eventually_lt_const
        (by show B (pt + (0 : ℝ) • v) (pt + (0 : ℝ) • v) < 0; rw [hB0]; norm_num)).and ?_)
    refine ((c1.pow 2).continuousAt).eventually_lt ((c2.neg.const_mul _).continuousAt) ?_
    show (pt + (0 : ℝ) • v).1 ^ 2 < (1 + n ^ 2) * (-B (pt + (0 : ℝ) • v) (pt + (0 : ℝ) • v))
    rw [h10, hB0]; nlinarith [pow_pos hn 2]
  obtain ⟨e, he, he0⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ nhdsWithin 0 (Ioi 0))).exists
  have := hfix _ ⟨he.1, he.2.1⟩ he.2.2.le
  rw [map_add, h, map_smul] at this
  exact smul_right_injective LL (ne_of_gt he0) (add_left_cancel this)

/-- a nontrivial group element moves `pt` beyond some face -/
theorem exists_face {n : ℝ} (hn : 0 < n) {g : LL ≃ₗ[ℝ] LL} (hg : g ∈ Gc (Sn n)) (h : g ≠ 1) :
    ∃ u ∈ Sn n, 0 < B (g pt) u := by
  by_contra hc
  push Not at hc
  refine h (fix_pt hn hg ((Sn_good hn).strict hg ⟨pt_cone, fun u hu => ?_⟩
    ⟨((Gc_props hg).2 _).2 pt_cone, hc⟩))
  rw [B_comm, B_pt]; linarith [hu.2.1]
-- END partA3

-- BEGIN partA5
/-- group of isometries preserving the lattice, generated by all root reflections -/
def GL' : Subgroup (LL ≃ₗ[ℝ] LL) :=
  Subgroup.closure {g | ∃ u, ∃ h : B u u = 1, u ∈ NR ∧ g = Rf u h}

theorem GL'_eq : GL' = Gc NR := rfl

/-- a root reflection preserves the lattice -/
theorem Rf_lat {u : LL} (hu : u ∈ NR) (h : B u u = 1) (s : Fin 4 → ℤ) :
    ∃ t, Rf u h (lat s) = lat t := by
  obtain ⟨r, ⟨hr, hr'⟩, rfl⟩ := hu
  obtain ⟨a, ha⟩ := hr' s
  have hk : (0 : ℝ) < qz r r := by exact_mod_cast hr
  refine ⟨s + (-(2 * a)) • r, ?_⟩
  have ha' : (qz r s : ℝ) = qz r r * a := by exact_mod_cast ha
  have h1 : B (lat s) (nr r) = (Real.sqrt (qz r r : ℝ))⁻¹ * qz r s := by
    rw [nr, B_smul_right, B_lat, qz_comm s r]
  have h2 : (2 * B (lat s) (nr r)) • nr r = ((2 * a : ℤ) : ℝ) • lat r := by
    rw [h1, nr, smul_smul, ha']
    congr 1
    have hs : Real.sqrt (qz r r : ℝ) ≠ 0 := (Real.sqrt_pos.2 hk).ne'
    push_cast; field_simp; rw [Real.sq_sqrt hk.le]
  rw [Rf_apply, h2, lat_add, lat_smul]; push_cast; module

theorem GL'_lat {g : LL ≃ₗ[ℝ] LL} (hg : g ∈ GL') : ∀ s, ∃ t, g (lat s) = lat t := by
  have : ∀ g ∈ GL', (∀ s, ∃ t, g (lat s) = lat t) ∧ ∀ s, ∃ t, g⁻¹ (lat s) = lat t := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem g h =>
      obtain ⟨u, hu, huN, rfl⟩ := h
      refine ⟨Rf_lat huN hu, fun s => ?_⟩
      obtain ⟨t, ht⟩ := Rf_lat huN hu s
      exact ⟨t, by rw [← ht]; rfl⟩
    | one => exact ⟨fun s => ⟨s, rfl⟩, fun s => ⟨s, by simp⟩⟩
    | mul a b _ _ ha hb =>
      refine ⟨fun s => ?_, fun s => ?_⟩
      · obtain ⟨t, ht⟩ := hb.1 s; obtain ⟨t', ht'⟩ := ha.1 t
        exact ⟨t', by rw [LinearEquiv.mul_apply, ht, ht']⟩
      · obtain ⟨t, ht⟩ := ha.2 s; obtain ⟨t', ht'⟩ := hb.2 t
        exact ⟨t', by rw [mul_inv_rev, LinearEquiv.mul_apply, ht, ht']⟩
    | inv a _ ha => exact ⟨ha.2, by simpa using ha.1⟩
  exact (this g hg).1

theorem pt_lat : pt = lat ![1, 0, 0, 0] := by
  refine Prod.ext (by simp [pt, lat]) ?_
  ext i; fin_cases i <;> simp [pt, lat]

/-- lattice isometries map roots to roots -/
theorem GL'_NR {g : LL ≃ₗ[ℝ] LL} (hg : g ∈ GL') {u : LL} (hu : u ∈ NR) : g u ∈ NR := by
  obtain ⟨r, ⟨hr, hr'⟩, rfl⟩ := hu
  obtain ⟨t, ht⟩ := GL'_lat hg r
  have hB := (Gc_props (S := NR) hg).1
  have e : ∀ s s' x y, g (lat s) = lat x → g (lat s') = lat y → qz x y = qz s s' := by
    intro s s' x y hx hy
    have := hB (lat s) (lat s')
    rw [hx, hy, B_lat, B_lat] at this; exact_mod_cast this
  have ett := e r r t t ht ht
  refine ⟨t, ⟨by rw [ett]; exact hr, fun s => ?_⟩, ?_⟩
  · obtain ⟨s', hs'⟩ := GL'_lat (inv_mem hg) s
    have h1 : g (lat s') = lat s := by rw [← hs']; exact g.apply_symm_apply _
    rw [ett, e r s' t s ht h1]; exact hr' s'
  · rw [nr, map_smul, ht, nr, ett]

/-- among the images of `x` under a group of lattice isometries one has minimal height -/
theorem exists_min_height {H : Subgroup (LL ≃ₗ[ℝ] LL)} (hH : H ≤ GL') {x : LL} (hx : x ∈ Cone) :
    ∃ g ∈ H, ∀ k ∈ H, (g x).1 ≤ (k x).1 := by
  have hxn : ‖x.2‖ < x.1 := by
    have := hx.2; rw [B_self] at this
    exact abs_lt_of_sq_lt_sq' (by linarith) hx.1.le |>.2
  have hd : 0 < x.1 - ‖x.2‖ := by linarith
  -- height of `g x` read off from the lattice vector `g⁻¹ pt`
  have hh : ∀ g ∈ H, (g x).1 = -B x (g⁻¹ pt) := fun g hg => by
    have h1 := (Gc_props (S := NR) (hH hg)).1 x (g⁻¹ pt)
    rw [show g (g⁻¹ pt) = pt from g.apply_symm_apply pt, B_pt] at h1; linarith
  have hfin : {r : Fin 4 → ℤ | qz r r ≤ -1 ∧ |r 0| ≤ ⌈x.1 / (x.1 - ‖x.2‖)⌉}.Finite := fin_lat _ _
  let T : Set LL := {w | (∃ g ∈ H, w = g⁻¹ pt) ∧ -B x w ≤ x.1}
  have hT : T.Finite := by
    refine (hfin.image lat).subset ?_
    rintro w ⟨⟨g, hg, rfl⟩, hw⟩
    obtain ⟨t, ht⟩ := GL'_lat (inv_mem (hH hg)) ![1, 0, 0, 0]
    rw [← pt_lat] at ht
    have hc : g⁻¹ pt ∈ Cone := ((Gc_props (S := NR) (inv_mem (hH hg))).2 _).2 pt_cone
    have hBB : B (g⁻¹ pt) (g⁻¹ pt) = -1 := by
      rw [(Gc_props (S := NR) (inv_mem (hH hg))).1, B_pt]; rfl
    rw [ht] at hc hBB hw ⊢
    refine ⟨t, ⟨?_, ?_⟩, rfl⟩
    · rw [B_lat] at hBB; have : qz t t = -1 := by exact_mod_cast hBB
      omega
    · have h0 : 0 < (t 0 : ℝ) := hc.1
      have h2 := norm_le_of_causal hc.1.le hc.2.le
      have h3 := real_inner_le_norm x.2 (lat t).2
      have h4 : ‖x.2‖ * ‖(lat t).2‖ ≤ ‖x.2‖ * (t 0 : ℝ) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      have h5 : (t 0 : ℝ) * (x.1 - ‖x.2‖) ≤ x.1 := by
        have : -B x (lat t) = x.1 * (t 0 : ℝ) - inner ℝ x.2 (lat t).2 := by
          unfold B; simp only [lat]; ring
        rw [this] at hw; nlinarith
      have h6 : (t 0 : ℝ) ≤ x.1 / (x.1 - ‖x.2‖) := (le_div_iff₀ hd).2 h5
      have h7 : (t 0 : ℝ) ≤ (⌈x.1 / (x.1 - ‖x.2‖)⌉ : ℝ) := h6.trans (Int.le_ceil _)
      have h8 : 0 < t 0 := by exact_mod_cast h0
      rw [abs_of_pos h8]; exact_mod_cast h7
  have hne : T.Nonempty := ⟨pt, ⟨1, one_mem _, by simp⟩, by rw [B_pt]; simp⟩
  obtain ⟨w, ⟨⟨g, hg, rfl⟩, hgx⟩, hmin⟩ := Set.exists_min_image T (fun w => -B x w) hT hne
  refine ⟨g, hg, fun k hk => ?_⟩
  rw [hh g hg, hh k hk]
  by_cases hkx : -B x (k⁻¹ pt) ≤ x.1
  · exact hmin _ ⟨⟨k, hk, rfl⟩, hkx⟩
  · exact hgx.trans (not_le.1 hkx).le
-- END partA5

-- BEGIN partA6
/-- the seven wall types of the chamber, with the coordinate swap and all signs -/
def wall (t : ℤ × ℤ × ℤ × ℤ) (σ : Fin 3 → ℤ) : Fin 4 → ℤ :=
  ![t.1, σ 0 * t.2.1, σ 1 * t.2.2.1, σ 2 * t.2.2.2]

def Walls : List (ℤ × ℤ × ℤ × ℤ) :=
  [(1,1,0,0), (2,1,1,0), (2,1,0,1), (3,0,2,0), (3,0,0,2), (6,0,3,2), (6,0,2,3), (4,1,2,1), (4,1,1,2),
   (5,1,2,2), (6,3,2,2)]

theorem wall_root {t : ℤ × ℤ × ℤ × ℤ} (ht : t ∈ Walls) {σ : Fin 3 → ℤ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    IsRoot (wall t σ) := by
  have h0 : σ 0 * σ 0 = 1 := by rcases hσ 0 with h | h <;> rw [h] <;> rfl
  have h1 : σ 1 * σ 1 = 1 := by rcases hσ 1 with h | h <;> rw [h] <;> rfl
  have h2 : σ 2 * σ 2 = 1 := by rcases hσ 2 with h | h <;> rw [h] <;> rfl
  have hq : qz (wall t σ) (wall t σ)
      = -(t.1 * t.1) + 2 * (t.2.1 * t.2.1) + 3 * (t.2.2.1 * t.2.2.1) + 3 * (t.2.2.2 * t.2.2.2) := by
    simp only [qz, wall, Matrix.cons_val]
    linear_combination (2 * (t.2.1 * t.2.1)) * h0 + (3 * (t.2.2.1 * t.2.2.1)) * h1
      + (3 * (t.2.2.2 * t.2.2.2)) * h2
  have hs : ∀ s, qz (wall t σ) s = -(t.1 * s 0) + 2 * t.2.1 * (σ 0 * s 1) + 3 * t.2.2.1 * (σ 1 * s 2)
      + 3 * t.2.2.2 * (σ 2 * s 3) := by
    intro s; simp only [qz, wall, Matrix.cons_val]; ring
  refine ⟨?_, fun s => ?_⟩
  · rw [hq]; revert t; simp [Walls]
  · rw [hq, hs]
    simp only [Walls, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> omega
-- END partA6

-- BEGIN partA7
theorem wall_B (z : LL) (t : ℤ × ℤ × ℤ × ℤ) (σ : Fin 3 → ℤ) :
    B z (lat (wall t σ)) = 2 * t.2.1 * (σ 0 * (Real.sqrt 2 * z.2 0 / 2))
      + 3 * t.2.2.1 * (σ 1 * (Real.sqrt 3 * z.2 1 / 3))
      + 3 * t.2.2.2 * (σ 2 * (Real.sqrt 3 * z.2 2 / 3)) - t.1 * z.1 := by
  simp only [B, lat, wall, PiLp.inner_apply, Fin.sum_univ_three]
  simp
  ring

/-- compactness of the chamber, with slack `δ` -/
theorem chamber_LL {z : LL} (hz : 0 ≤ z.1) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ t ∈ Walls, ∀ σ : Fin 3 → ℤ, (∀ i, σ i = 1 ∨ σ i = -1) →
      B z (lat (wall t σ)) ≤ δ * z.1) :
    ‖z.2‖ ^ 2 ≤ 99 / 100 * ((1 + δ) * z.1) ^ 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set a := Real.sqrt 2 * z.2 0 / 2 with ha
  set b := Real.sqrt 3 * z.2 1 / 3 with hb
  set c := Real.sqrt 3 * z.2 2 / 3 with hc
  have sg : ∀ x : ℝ, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (s : ℝ) * x = |x| := fun x => by
    rcases le_total 0 x with hx | hx
    · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg hx]; simp⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos hx]; simp⟩
  obtain ⟨s0, hs0, e0⟩ := sg a
  obtain ⟨s1, hs1, e1⟩ := sg b
  obtain ⟨s2, hs2, e2⟩ := sg c
  have key : ∀ t ∈ Walls, 2 * (t.2.1 : ℝ) * |a| + 3 * t.2.2.1 * |b| + 3 * t.2.2.2 * |c|
      ≤ t.1 * z.1 + δ * z.1 := by
    intro t ht
    have := h t ht ![s0, s1, s2] (by intro i; fin_cases i <;> assumption)
    rw [wall_B] at this
    simp only [Matrix.cons_val, ← ha, ← hb, ← hc, e0, e1, e2] at this
    linarith
  have hδz : 0 ≤ δ * z.1 := mul_nonneg hδ hz
  have k0 := key (1,1,0,0) (by simp [Walls])
  have k1 := key (2,1,1,0) (by simp [Walls])
  have k2 := key (2,1,0,1) (by simp [Walls])
  have k3 := key (3,0,2,0) (by simp [Walls])
  have k4 := key (3,0,0,2) (by simp [Walls])
  have k5 := key (6,0,3,2) (by simp [Walls])
  have k6 := key (6,0,2,3) (by simp [Walls])
  have k7 := key (4,1,2,1) (by simp [Walls])
  have k8 := key (4,1,1,2) (by simp [Walls])
  have k9 := key (5,1,2,2) (by simp [Walls])
  have k10 := key (6,3,2,2) (by simp [Walls])
  norm_num at k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10
  have := chamber ((1 + δ) * z.1) |a| |b| |c| (by positivity) (abs_nonneg _) (abs_nonneg _)
    (abs_nonneg _) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hn : ‖z.2‖ ^ 2 = 2 * |a| ^ 2 + 3 * |b| ^ 2 + 3 * |c| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, ha, hb, hc, div_pow, mul_pow, h2, h3]
    ring
  rw [hn]; exact this

/-- the hull of the ball of radius `arsinh n` stays within a fixed distance of the ball -/
theorem hull {n : ℝ} (hn : 1 ≤ n) {x : LL} (hx : x ∈ HH) (hxC : x ∈ Ch (Sn n)) :
    x.1 ≤ 240000 * n := by
  have hn0 : 0 < n := by linarith
  have hx1 : 1 ≤ x.1 := by
    have := hx.2; rw [B_self] at this
    nlinarith [hx.1, sq_nonneg ‖x.2‖]
  have hi : 0 < 1 / x.1 := by positivity
  have hix : 1 / x.1 * x.1 = 1 := by field_simp
  have hi1 : 1 / x.1 ≤ 1 := by rw [div_le_one hx.1]; exact hx1
  set x' := x + (1 / x.1) • pt with hx'
  have hpp : B pt pt = -1 := by rw [B_pt]; rfl
  have hBx' : B x' x' = -3 - (1 / x.1) ^ 2 := by
    have h1 : B pt x = -x.1 := by rw [B_comm, B_pt]
    simp only [hx', B_add_left, B_add_right, B_smul_left, B_smul_right, h1, hpp, hx.2, B_pt x]
    linear_combination (-2 : ℝ) * hix
  have hx'1 : x'.1 = x.1 + 1 / x.1 := by simp [hx', pt]
  have hx'C : x' ∈ Cone := ⟨by rw [hx'1]; linarith, by rw [hBx']; nlinarith [sq_nonneg (1 / x.1)]⟩
  have strict : ∀ u ∈ NR, n ≤ u.1 → B x' u < 0 := by
    intro u hu hun
    have h1 : B x u ≤ 0 := by
      by_contra h
      obtain ⟨v, hv, hxv⟩ := Sn_face hn0 hxC.1 hu hun (not_le.1 h)
      exact absurd (hxC.2 v hv) (not_le.2 hxv)
    have h2 : B pt u = -u.1 := by rw [B_comm, B_pt]
    rw [hx', B_add_left, B_smul_left, h2]
    have : 0 < 1 / x.1 * u.1 := mul_pos hi (by linarith)
    linarith
  obtain ⟨g, hg, hmin⟩ := exists_min_height le_rfl hx'C
  have hGB := (Gc_props (S := NR) hg).1
  set y := g x' with hy
  have hyC : y ∈ Cone := ((Gc_props (S := NR) hg).2 _).2 hx'C
  have hyB : B y y = -3 - (1 / x.1) ^ 2 := by rw [hy, hGB, hBx']
  have hyle : ∀ u ∈ NR, 0 < u.1 → B y u ≤ 0 := by
    intro u hu hu0
    by_contra h
    have h := not_le.1 h
    have hm := hmin (Rf u (NR_unit hu) * g)
      (mul_mem (Subgroup.subset_closure ⟨u, NR_unit hu, hu, rfl⟩) hg)
    rw [LinearEquiv.mul_apply, Rf_apply] at hm
    simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul, ← hy] at hm
    nlinarith [mul_pos h hu0]
  -- roots of the walls
  have hw0 : ∀ t ∈ Walls, 1 ≤ t.1 := by simp [Walls]
  have nrB : ∀ (z : LL) (t : Fin 4 → ℤ), B z (nr t) = (Real.sqrt (qz t t : ℝ))⁻¹ * B z (lat t) :=
    fun z t => by rw [nr, B_smul_right]
  have hsq : ∀ t : Fin 4 → ℤ, IsRoot t → 0 < Real.sqrt (qz t t : ℝ) ∧ Real.sqrt (qz t t : ℝ) ≤ 3 :=
    fun t ht => ⟨Real.sqrt_pos.2 (by exact_mod_cast ht.1),
      Real.sqrt_le_iff.2 ⟨by norm_num, by
        have : (qz t t : ℝ) ≤ 6 := by exact_mod_cast ht.le_six
        linarith⟩⟩
  have hylat : ∀ t ∈ Walls, ∀ σ : Fin 3 → ℤ, (∀ i, σ i = 1 ∨ σ i = -1) →
      B y (lat (wall t σ)) ≤ 0 * y.1 := by
    intro t ht σ hσ
    have hr := wall_root ht hσ
    have hs := (hsq _ hr).1
    have := hyle _ ⟨_, hr, rfl⟩ (by
      simp only [nr, lat, wall, Prod.smul_fst, smul_eq_mul, Matrix.cons_val_zero]
      exact mul_pos (inv_pos.2 hs) (by exact_mod_cast lt_of_lt_of_le one_pos (hw0 t ht)))
    rw [nrB] at this
    rw [zero_mul]
    exact nonpos_of_mul_nonpos_right this (inv_pos.2 hs)
  have hy2 := chamber_LL hyC.1.le le_rfl hylat
  rw [B_self] at hyB
  have hy20 : y.1 ≤ 20 := by
    have : y.1 ^ 2 ≤ 400 := by nlinarith [sq_nonneg (1 / x.1)]
    nlinarith [hyC.1]
  set w := g pt with hw
  have hwC : w ∈ Cone := ((Gc_props (S := NR) hg).2 _).2 pt_cone
  have hwB : B w w = -1 := by rw [hw, hGB, hpp]
  have hxw : x.1 ≤ 40 * w.1 := by
    have h1 : -B y w = x'.1 := by rw [hy, hw, hGB, B_pt]; ring
    have h2 := norm_le_of_causal hyC.1.le hyC.2.le
    have h3 := norm_le_of_causal hwC.1.le hwC.2.le
    have h4 := abs_real_inner_le_norm y.2 w.2
    have h5 : ‖y.2‖ * ‖w.2‖ ≤ y.1 * w.1 := mul_le_mul h2 h3 (norm_nonneg _) hyC.1.le
    have h6 := (abs_le.1 (h4.trans h5)).1
    have h7 : y.1 * w.1 ≤ 20 * w.1 := mul_le_mul_of_nonneg_right hy20 hwC.1.le
    unfold B at h1; rw [hx'1] at h1; linarith
  have hw1 : w.1 ≤ 6000 * n := by
    by_contra hbig
    have hbig := not_le.1 hbig
    by_cases hall : ∀ t ∈ Walls, ∀ σ : Fin 3 → ℤ, (∀ i, σ i = 1 ∨ σ i = -1) →
        B w (lat (wall t σ)) ≤ 1 / 1000 * w.1
    · have h1 := chamber_LL hwC.1.le (by norm_num) hall
      rw [B_self] at hwB
      nlinarith
    · push Not at hall
      obtain ⟨t, ht, σ, hσ, hlt⟩ := hall
      have hr := wall_root ht hσ
      obtain ⟨hs, hs3⟩ := hsq _ hr
      set u := nr (wall t σ) with hu
      have huN : u ∈ NR := ⟨_, hr, rfl⟩
      have hgu : g⁻¹ u ∈ NR := GL'_NR (inv_mem hg) huN
      have hneg : -(g⁻¹ u) ∈ NR := by
        have h1 := GL'_NR (Subgroup.subset_closure ⟨_, NR_unit hgu, hgu, rfl⟩ : Rf (g⁻¹ u) _ ∈ GL') hgu
        have h2 : Rf (g⁻¹ u) (NR_unit hgu) (g⁻¹ u) = -(g⁻¹ u) := by
          rw [Rf_apply, NR_unit hgu]; module
        rwa [h2] at h1
      have hgg : g (g⁻¹ u) = u := g.apply_symm_apply u
      have h1 : (-(g⁻¹ u)).1 = B w u := by
        have := hGB pt (g⁻¹ u)
        rw [hgg, ← hw] at this
        rw [this, B_comm, B_pt]; rfl
      have h2 : B x' (-(g⁻¹ u)) = -B y u := by
        have := hGB x' (g⁻¹ u)
        rw [hgg, ← hy] at this
        rw [B_neg_right, this]
      have hut : B w u = (Real.sqrt (qz (wall t σ) (wall t σ) : ℝ))⁻¹ * B w (lat (wall t σ)) := nrB _ _
      have h3 : w.1 / 3000 ≤ B w u := by
        rw [hut, inv_mul_eq_div, div_le_div_iff₀ (by norm_num) hs]
        nlinarith [hwC.1]
      have h4 : n ≤ (-(g⁻¹ u)).1 := by rw [h1]; linarith
      have h5 := strict _ hneg h4
      have h6 := hylat t ht σ hσ
      have h7 : B y u ≤ 0 := by
        rw [hu, nrB]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hs).le (by linarith)
      rw [h2] at h5; linarith
  linarith
-- END partA7

-- BEGIN partA8
theorem Gc_le {n : ℝ} : Gc (Sn n) ≤ GL' :=
  Subgroup.closure_mono (by rintro g ⟨u, h, hu, e⟩; exact ⟨u, h, hu.1, e⟩)

/-- all walls of the group -/
def WW (n : ℝ) : Set LL := {w | ∃ g ∈ Gc (Sn n), ∃ u ∈ Sn n, w = g u}

theorem WW_NR {n : ℝ} {w : LL} (hw : w ∈ WW n) : w ∈ NR := by
  obtain ⟨g, hg, u, hu, rfl⟩ := hw; exact GL'_NR (Gc_le hg) hu.1

theorem WW_smul {n : ℝ} {g : LL ≃ₗ[ℝ] LL} (hg : g ∈ Gc (Sn n)) {w : LL} (hw : w ∈ WW n) :
    g w ∈ WW n := by
  obtain ⟨k, hk, u, hu, rfl⟩ := hw; exact ⟨g * k, mul_mem hg hk, u, hu, rfl⟩

theorem WW_height {n : ℝ} (hn : 0 < n) {g : LL ≃ₗ[ℝ] LL} (hg : g ∈ Gc (Sn n)) {w : LL}
    (hw : w ∈ WW n) : n ≤ |B (g pt) w| := by
  obtain ⟨k, hk, u, hu, rfl⟩ := hw
  have h1 := wall_height hn (mul_mem (inv_mem hg) hk) hu
  have h2 : B (g pt) (k u) = -((g⁻¹ * k) u).1 := by
    have h3 := (Gc_props hg).1 pt ((g⁻¹ * k) u)
    rw [show g ((g⁻¹ * k) u) = k u from g.apply_symm_apply (k u)] at h3
    rw [h3, B_comm, B_pt]
  rwa [h2, abs_neg]

def sg (x w : LL) : ℤˣ := if 0 < B x w then 1 else -1

/-- walls whose root has class `c` modulo `N` -/
def Wc (n : ℝ) (N : ℕ) (c : Fin 4 → ZMod N) : Set LL :=
  {w | w ∈ WW n ∧ ∃ r, IsRoot r ∧ w = nr r ∧ (fun i => (r i : ZMod N)) = c}

/-- parity of the number of walls of class `c` between `x` and `y` -/
def PP (n : ℝ) (N : ℕ) (c : Fin 4 → ZMod N) (x y : LL) : ℤˣ := ∏ᶠ w ∈ Wc n N c, sg x w * sg y w

theorem sep_bound {x y w : LL} (hx : x ∈ Cone) (hy : y ∈ Cone) (hw : B w w = 1) (h1 : B x w ≤ 0)
    (h2 : 0 < B y w) :
    |w.1| ≤ ‖x.2‖ / (x.1 - ‖x.2‖) + ‖y.2‖ / (y.1 - ‖y.2‖) := by
  have lt : ∀ z ∈ Cone, ‖z.2‖ < z.1 := fun z hz => by
    have := hz.2; rw [B_self] at this
    exact abs_lt_of_sq_lt_sq' (by linarith) hz.1.le |>.2
  have hx' := lt x hx
  have hy' := lt y hy
  have hw2 : ‖w.2‖ ≤ 1 + |w.1| := by
    rw [B_self] at hw
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    nlinarith [abs_nonneg w.1, sq_abs w.1]
  have p1 : 0 ≤ ‖x.2‖ / (x.1 - ‖x.2‖) := div_nonneg (norm_nonneg _) (by linarith)
  have p2 : 0 ≤ ‖y.2‖ / (y.1 - ‖y.2‖) := div_nonneg (norm_nonneg _) (by linarith)
  have c1 := (abs_le.1 (abs_real_inner_le_norm x.2 w.2)).1
  have c2 := real_inner_le_norm y.2 w.2
  have d1 := mul_le_mul_of_nonneg_left hw2 (norm_nonneg x.2)
  have d2 := mul_le_mul_of_nonneg_left hw2 (norm_nonneg y.2)
  unfold B at h1 h2
  rcases le_total w.1 0 with h | h
  · rw [abs_of_nonpos h] at *
    have : -w.1 ≤ ‖x.2‖ / (x.1 - ‖x.2‖) := by rw [le_div_iff₀ (by linarith)]; nlinarith
    linarith
  · rw [abs_of_nonneg h] at *
    have : w.1 ≤ ‖y.2‖ / (y.1 - ‖y.2‖) := by rw [le_div_iff₀ (by linarith)]; nlinarith
    linarith

theorem PP_fin {n : ℝ} {N : ℕ} {c : Fin 4 → ZMod N} {x y : LL} (hx : x ∈ Cone) (hy : y ∈ Cone) :
    (Wc n N c ∩ Function.mulSupport fun w => sg x w * sg y w).Finite := by
  refine (fin_NR (‖x.2‖ / (x.1 - ‖x.2‖) + ‖y.2‖ / (y.1 - ‖y.2‖))).subset ?_
  rintro w ⟨hw, h⟩
  have hN := WW_NR hw.1
  refine ⟨hN, ?_⟩
  simp only [Function.mem_mulSupport, sg] at h
  by_cases h1 : 0 < B x w <;> by_cases h2 : 0 < B y w
  · simp [h1, h2] at h
  · have := sep_bound hy hx (NR_unit hN) (not_lt.1 h2) h1; linarith
  · exact sep_bound hx hy (NR_unit hN) (not_lt.1 h1) h2
  · simp [h1, h2] at h

theorem PP_comm (n : ℝ) (N : ℕ) (c : Fin 4 → ZMod N) (x y : LL) : PP n N c x y = PP n N c y x := by
  unfold PP; simp only [mul_comm]

theorem PP_trans {n : ℝ} {N : ℕ} {c : Fin 4 → ZMod N} {x y z : LL} (hx : x ∈ Cone) (hy : y ∈ Cone)
    (hz : z ∈ Cone) : PP n N c x y * PP n N c y z = PP n N c x z := by
  unfold PP
  rw [← finprod_mem_mul_distrib' (PP_fin hx hy) (PP_fin hy hz)]
  refine finprod_mem_congr rfl fun w _ => ?_
  calc sg x w * sg y w * (sg y w * sg z w) = sg x w * (sg y w * sg y w) * sg z w := by
        simp only [mul_assoc]
    _ = _ := by rw [Int.units_mul_self, mul_one]

/-- congruent to the identity modulo `N` -/
def Cg (N : ℕ) (g : LL ≃ₗ[ℝ] LL) : Prop := ∀ r, ∃ t : Fin 4 → ℤ, g (lat r) = lat (r + (N : ℤ) • t)

theorem Cg_inv {N : ℕ} {g : LL ≃ₗ[ℝ] LL} (hg : g ∈ GL') (h : Cg N g) : Cg N g⁻¹ := by
  intro r
  obtain ⟨s, hs⟩ := GL'_lat (inv_mem hg) r
  obtain ⟨t, ht⟩ := h s
  have h1 : g (lat s) = lat r := by rw [← hs]; exact g.apply_symm_apply _
  have h2 : r = s + (N : ℤ) • t := lat_injective (h1.symm.trans ht)
  exact ⟨-t, by rw [hs, h2]; congr 1; module⟩

theorem Wc_smul {n : ℝ} {N : ℕ} {c : Fin 4 → ZMod N} {g : LL ≃ₗ[ℝ] LL} (hg : g ∈ Gc (Sn n))
    (h : Cg N g) {w : LL} (hw : w ∈ Wc n N c) : g w ∈ Wc n N c := by
  obtain ⟨hw, r, hr, rfl, hc⟩ := hw
  obtain ⟨t, ht⟩ := h r
  have hB := (Gc_props hg).1 (lat r) (lat r)
  have hq : qz (r + (N : ℤ) • t) (r + (N : ℤ) • t) = qz r r := by
    rw [ht, B_lat, B_lat] at hB; exact_mod_cast hB
  have hG := Gc_le hg
  have e : g (nr r) = nr (r + (N : ℤ) • t) := by rw [nr, map_smul, ht, nr, hq]
  refine ⟨WW_smul hg hw, r + (N : ℤ) • t, ⟨by rw [hq]; exact hr.1, fun s => ?_⟩, e, ?_⟩
  · obtain ⟨s', hs'⟩ := GL'_lat (inv_mem hG) s
    have h1 : g (lat s') = lat s := by rw [← hs']; exact g.apply_symm_apply _
    have h2 := (Gc_props hg).1 (lat r) (lat s')
    rw [h1, ht, B_lat, B_lat] at h2
    have h3 : qz (r + (N : ℤ) • t) s = qz r s' := by exact_mod_cast h2
    rw [hq, h3]; exact hr.2 s'
  · rw [← hc]; funext i; simp

theorem PP_smul {n : ℝ} {N : ℕ} {c : Fin 4 → ZMod N} {g : LL ≃ₗ[ℝ] LL} (hg : g ∈ Gc (Sn n))
    (h : Cg N g) (x y : LL) : PP n N c (g x) (g y) = PP n N c x y := by
  symm
  refine finprod_mem_eq_of_bijOn (fun w => g w) ⟨fun w hw => Wc_smul hg h hw,
    g.injective.injOn, fun w hw => ⟨g⁻¹ w, Wc_smul (inv_mem hg) (Cg_inv (Gc_le hg) h) hw,
      g.apply_symm_apply w⟩⟩ fun w _ => ?_
  simp only [sg, (Gc_props hg).1]

theorem Gc_cone {n : ℝ} {g : LL ≃ₗ[ℝ] LL} (hg : g ∈ Gc (Sn n)) : g pt ∈ Cone :=
  ((Gc_props hg).2 _).2 pt_cone

/-- the bounded-index subgroup -/
def GG (n : ℝ) (N : ℕ) : Subgroup (LL ≃ₗ[ℝ] LL) where
  carrier := {g | g ∈ Gc (Sn n) ∧ Cg N g ∧ ∀ c, PP n N c pt (g pt) = 1}
  mul_mem' := by
    rintro a b ⟨ha, ha1, ha2⟩ ⟨hb, hb1, hb2⟩
    refine ⟨mul_mem ha hb, fun r => ?_, fun c => ?_⟩
    · obtain ⟨t, ht⟩ := hb1 r
      obtain ⟨t', ht'⟩ := ha1 (r + (N : ℤ) • t)
      exact ⟨t + t', by rw [LinearEquiv.mul_apply, ht, ht']; congr 1; module⟩
    · rw [← PP_trans pt_cone (Gc_cone ha) (Gc_cone (mul_mem ha hb)), ha2 c, one_mul,
        LinearEquiv.mul_apply, PP_smul ha ha1, hb2 c]
  one_mem' := by
    refine ⟨one_mem _, fun r => ⟨0, by simp⟩, fun c => ?_⟩
    unfold PP
    refine finprod_mem_eq_one_of_forall_eq_one fun w _ => ?_
    exact Int.units_mul_self _
  inv_mem' := by
    rintro a ⟨ha, ha1, ha2⟩
    refine ⟨inv_mem ha, Cg_inv (Gc_le ha) ha1, fun c => ?_⟩
    rw [← PP_smul ha ha1, show a (a⁻¹ pt) = pt from a.apply_symm_apply pt, PP_comm]; exact ha2 c

/-- vectors orthogonal to a timelike vector are spacelike -/
theorem ortho_pos {f z : LL} (hf : B f f < 0) (h : B z f = 0) : 0 ≤ B z z := by
  by_contra hz
  have hz := not_le.1 hz
  rw [B_self] at hf hz
  have h1 : inner ℝ z.2 f.2 = z.1 * f.1 := by unfold B at h; linarith
  have h2 := abs_real_inner_le_norm z.2 f.2
  rw [h1] at h2
  have h3 : (z.1 * f.1) ^ 2 ≤ (‖z.2‖ * ‖f.2‖) ^ 2 := by
    rw [← sq_abs (z.1 * f.1)]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [mul_pow, mul_pow] at h3
  nlinarith [sq_nonneg ‖z.2‖, sq_nonneg ‖f.2‖, sq_nonneg z.1, sq_nonneg f.1]

theorem two_walls {a w v : LL} {n : ℝ} (hn : 0 < n) (ha : B a a = -1) (hw : B w w = 1)
    (hv : B v v = 1) (hc : 1 < B w v) (h1 : B a w ≤ -n) (h2 : B a v ≤ -n) :
    B a (w + v) ≤ -((B w v + 1) * n) := by
  set c := B w v with hcdef
  have hvw : B v w = c := by rw [B_comm]
  obtain ⟨A, hA⟩ : ∃ A, A = -B a w := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A', A' = -B a v := ⟨_, rfl⟩
  have hD : 0 < c ^ 2 - 1 := by nlinarith
  have hwa : B w a = -A := by rw [B_comm]; linarith
  have hva : B v a = -A' := by rw [B_comm]; linarith
  have haw : B a w = -A := by linarith
  have hav : B a v = -A' := by linarith
  have hz := ortho_pos (f := w - v) (z := (c ^ 2 - 1) • a - (A - c * A') • w - (A' - c * A) • v)
    (by simp only [B_sub_left, B_sub_right, hw, hv, hvw, ← hcdef]; linarith)
    (by simp only [B_sub_left, B_sub_right, B_smul_left, hw, hv, hvw, haw, hav, ← hcdef]; ring)
  have hz2 : B ((c ^ 2 - 1) • a - (A - c * A') • w - (A' - c * A) • v)
      ((c ^ 2 - 1) • a - (A - c * A') • w - (A' - c * A) • v)
      = (c ^ 2 - 1) * (A ^ 2 + A' ^ 2 - 2 * c * A * A' - (c ^ 2 - 1)) := by
    simp only [B_sub_left, B_sub_right, B_smul_left, B_smul_right, hw, hv, hvw, haw, hav, hwa, hva,
      ha, ← hcdef]
    ring
  rw [hz2] at hz
  have hq : 0 < A ^ 2 + A' ^ 2 - 2 * c * A * A' := by
    have := nonneg_of_mul_nonneg_right hz hD; linarith
  have hAn : n ≤ A := by linarith
  have hAn' : n ≤ A' := by linarith
  rw [B_add_right, haw, hav]
  -- one of the two is at least `c` times the other
  have big : ∀ X Y : ℝ, n ≤ Y → Y ≤ X → 0 < X ^ 2 + Y ^ 2 - 2 * c * X * Y → c * Y ≤ X := by
    intro X Y hY hXY hQ
    by_contra hlt
    have hlt := not_le.1 hlt
    have hY0 : 0 < Y := by linarith
    nlinarith [mul_nonneg (sub_nonneg.2 hXY) hY0.le, mul_pos hY0 hY0,
      mul_nonneg (sub_nonneg.2 hXY) (sub_pos.2 hlt).le]
  rcases le_total A' A with h | h
  · have := big A A' hAn' h hq
    nlinarith
  · have := big A' A hAn h (by linarith)
    nlinarith

theorem rcs {x y : LL} (hx : x ∈ HH) (hy : y ∈ Cone) : -B y y ≤ (B x y) ^ 2 := by
  have hxC : x ∈ Cone := ⟨hx.1, by rw [hx.2]; norm_num⟩
  have h1 := norm_le_of_causal hxC.1.le hxC.2.le
  have h2 := norm_le_of_causal hy.1.le hy.2.le
  have h3 := real_inner_le_norm x.2 y.2
  have h4 : ‖x.2‖ * ‖y.2‖ ≤ x.1 * y.1 := mul_le_mul h1 h2 (norm_nonneg _) hxC.1.le
  have h5 := hx.2
  rw [B_self] at h5 ⊢
  have h6 : (x.1 * y.1 - ‖x.2‖ * ‖y.2‖) ^ 2 ≤ (B x y) ^ 2 := by
    rw [← sq_abs (B x y)]
    refine pow_le_pow_left₀ (by linarith) ?_ 2
    refine le_trans ?_ (neg_le_abs _)
    unfold B; linarith
  refine le_trans ?_ h6
  have h7 : ‖x.2‖ ^ 2 = x.1 ^ 2 - 1 := by linarith
  nlinarith [sq_nonneg (x.1 * ‖y.2‖ - y.1 * ‖x.2‖)]

/-- distance to a plane separating `a` from `x` -/
theorem plane_far {a x M : LL} {T q : ℝ} (ha : a ∈ HH) (hx : x ∈ HH) (hq : 0 < q) (hM : B M M = q)
    (hT : 0 ≤ T) (h1 : B a M ≤ -T) (h2 : 0 ≤ B x M) : T ^ 2 ≤ q * (B x a) ^ 2 := by
  obtain ⟨t, ht⟩ : ∃ t, t = -B a M := ⟨_, rfl⟩
  have htT : T ≤ t := by linarith
  have haC : a ∈ Cone := ⟨ha.1, by rw [ha.2]; norm_num⟩
  have haM : B a M = -t := by linarith
  have hMa : B M a = -t := by rw [B_comm]; exact haM
  set z := a + (t / q) • M with hz
  have hzz : B z z = -1 - t ^ 2 / q := by
    simp only [hz, B_add_left, B_add_right, B_smul_left, B_smul_right, ha.2, haM, hMa, hM]
    field_simp; ring
  have haz : B a z = -1 - t ^ 2 / q := by
    simp only [hz, B_add_right, B_smul_right, ha.2, haM]
    field_simp; ring
  have hp : 0 ≤ t ^ 2 / q := by positivity
  have hzC : z ∈ Cone := by
    refine ⟨?_, by rw [hzz]; linarith⟩
    by_contra h
    have := causal' haC (not_lt.1 h) (by rw [hzz]; linarith)
    linarith
  have hxC : x ∈ Cone := ⟨hx.1, by rw [hx.2]; norm_num⟩
  have h3 := rcs hx hzC
  have h4 := causal hxC hzC.1.le hzC.2.le
  have h5 : B x z = B x a + t / q * B x M := by simp only [hz, B_add_right, B_smul_right]
  have h6 : 0 ≤ t / q * B x M := mul_nonneg (div_nonneg (hT.trans htT) hq.le) h2
  have h7 : (B x z) ^ 2 ≤ (B x a) ^ 2 := by nlinarith
  have h8 : t ^ 2 / q ≤ (B x a) ^ 2 := by rw [hzz] at h3; linarith
  rw [div_le_iff₀ hq] at h8
  nlinarith

/-- two roots in the same class modulo `N` -/
theorem cls {N : ℕ} (hN : 8 ≤ N) {r r' : Fin 4 → ℤ} (hr : IsRoot r) (hr' : IsRoot r')
    (hc : ∀ i, (r' i : ZMod N) = r i) :
    (∃ j : ℤ, B (nr r) (nr r') = 1 + N * j) ∧ (B (nr r) (nr r') = 1 → nr r' = nr r) := by
  have hdiv : ∀ i, ∃ t : ℤ, r' i = r i + N * t := by
    intro i
    obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (hc i).symm
    exact ⟨t, by linarith⟩
  choose t ht using hdiv
  have e1 : r' = r + (N : ℤ) • t := by funext i; simp [ht]
  obtain ⟨d, hd⟩ := hr.2 t
  have q1 : qz r' r' = qz r r + N * (2 * qz r t + N * qz t t) := by rw [e1]; unfold qz; simp; ring
  have q2 : qz r r' = qz r r + N * qz r t := by rw [e1]; unfold qz; simp; ring
  have hkk : qz r' r' = qz r r := by
    have a1 := hr.1; have a2 := hr'.1; have a3 := hr.le_six; have a4 := hr'.le_six
    have hdvd : (N : ℤ) ∣ qz r' r' - qz r r := ⟨2 * qz r t + N * qz t t, by rw [q1]; ring⟩
    have h8 : (8 : ℤ) ≤ N := by exact_mod_cast hN
    have : qz r' r' - qz r r = 0 := Int.eq_zero_of_abs_lt_dvd hdvd (by
      rw [abs_lt]; constructor <;> linarith)
    linarith
  have hk0 : (0 : ℝ) < qz r r := by exact_mod_cast hr.1
  have hs : Real.sqrt (qz r r : ℝ) ≠ 0 := (Real.sqrt_pos.2 hk0).ne'
  refine ⟨⟨d, ?_⟩, fun h1 => ?_⟩
  · rw [B_nr, hkk, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hk0.le, q2, hd]
    push_cast; field_simp
  · have h2 : B (nr r - nr r') (nr r - nr r') = 0 := by
      rw [B_sub_left, B_sub_right, B_sub_right, B_comm (nr r') (nr r), h1, NR_unit ⟨r, hr, rfl⟩,
        NR_unit ⟨r', hr', rfl⟩]; ring
    have h3 : nr r - nr r' = (Real.sqrt (qz r r : ℝ))⁻¹ • lat (r - r') := by
      have : lat (r - r') = lat r - lat r' := by
        have := lat_add (r - r') r'; rw [sub_add_cancel] at this; rw [this]; abel
      rw [nr, nr, hkk, this, smul_sub]
    rw [h3, B_smul_left, B_smul_right, B_lat] at h2
    have h4 : (qz (r - r') (r - r') : ℝ) = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact absurd h (inv_ne_zero hs)
      · exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero hs)
    have h5 := aniso (by exact_mod_cast h4 : qz (r - r') (r - r') = 0)
    rw [sub_eq_zero.1 h5]

/-- two walls far from `a` and `b` and separating them push every point far from `a` or from `b` -/
theorem far_walls {a b x w v : LL} {n N : ℝ} (hn : 0 < n) (hN : 8 ≤ N) (ha : a ∈ HH) (hb : b ∈ HH)
    (hx : x ∈ HH) (hw : B w w = 1) (hv : B v v = 1) (hc : N - 1 ≤ B w v) (haw : B a w ≤ -n)
    (hav : B a v ≤ -n) (hbw : n ≤ B b w) (hbv : n ≤ B b v) :
    N * n ^ 2 ≤ 2 * (B x a) ^ 2 ∨ N * n ^ 2 ≤ 2 * (B x b) ^ 2 := by
  have hA := two_walls hn ha.2 hw hv (by linarith) haw hav
  have hnn : B (-w) (-v) = B w v := by rw [B_neg_left, B_neg_right]; ring
  have hBB := two_walls (a := b) (w := -w) (v := -v) hn hb.2
    (by rw [B_neg_left, B_neg_right, neg_neg]; exact hw)
    (by rw [B_neg_left, B_neg_right, neg_neg]; exact hv) (by rw [hnn]; linarith)
    (by rw [B_neg_right]; linarith) (by rw [B_neg_right]; linarith)
  rw [hnn, ← neg_add] at hBB
  have hMM : B (w + v) (w + v) = 2 + 2 * B w v := by
    rw [B_add_left, B_add_right, B_add_right, B_comm v w, hw, hv]; ring
  have hT : 0 ≤ (B w v + 1) * n := mul_nonneg (by linarith) hn.le
  have fin : ∀ s : ℝ, ((B w v + 1) * n) ^ 2 ≤ (2 + 2 * B w v) * s ^ 2 → N * n ^ 2 ≤ 2 * s ^ 2 := by
    intro s hs
    have h1 : 0 < B w v + 1 := by linarith
    have h2 : (B w v + 1) * ((B w v + 1) * n ^ 2) ≤ (B w v + 1) * (2 * s ^ 2) := by linarith
    have h3 := le_of_mul_le_mul_left h2 h1
    have h4 : N * n ^ 2 ≤ (B w v + 1) * n ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg n)
    linarith
  rcases le_total 0 (B x (w + v)) with h0 | h0
  · exact Or.inl (fin _ (plane_far ha hx (by linarith) hMM hT hA h0))
  · refine Or.inr (fin _ (plane_far (M := -(w + v)) hb hx (by linarith) ?_ hT hBB ?_))
    · rw [B_neg_left, B_neg_right, neg_neg]; exact hMM
    · rw [B_neg_right]; linarith

/-- a second wall of the same class separating `a` from `b` -/
theorem second_wall {n : ℝ} {N : ℕ} {c : Fin 4 → ZMod N} {a b w : LL} (hP : PP n N c a b = 1)
    (hwc : w ∈ Wc n N c) (haw : B a w < 0) (hbw : 0 < B b w) :
    ∃ w' ∈ Wc n N c, w' ≠ w ∧ sg a w' * sg b w' ≠ 1 := by
  by_contra hcon
  push Not at hcon
  have h1 : PP n N c a b = sg a w * sg b w := by
    unfold PP
    rw [finprod_mem_def, finprod_eq_single _ w, Set.mulIndicator_of_mem hwc]
    intro x hx
    by_cases hxc : x ∈ Wc n N c
    · rw [Set.mulIndicator_of_mem hxc]; exact hcon x hxc hx
    · exact Set.mulIndicator_of_notMem hxc _
  rw [hP] at h1
  simp [sg, hbw, not_lt.2 haw.le] at h1

theorem same_class {n : ℝ} (hn : 0 < n) {N : ℕ} (hN : 8 ≤ N) {c : Fin 4 → ZMod N} {a b x w : LL}
    (ha : a ∈ HH) (hb : b ∈ HH) (hx : x ∈ HH) (hP : PP n N c a b = 1) (hwc : w ∈ Wc n N c)
    (hWa : ∀ u ∈ WW n, n ≤ |B a u|) (hWb : ∀ u ∈ WW n, n ≤ |B b u|)
    (haw : B a w < 0) (hbw : 0 < B b w) :
    N * n ^ 2 ≤ 2 * (B x a) ^ 2 ∨ N * n ^ 2 ≤ 2 * (B x b) ^ 2 := by
  obtain ⟨w', hw'c, hw'w, hsg⟩ := second_wall hP hwc haw hbw
  have haC : a ∈ Cone := ⟨ha.1, by rw [ha.2]; norm_num⟩
  have hbC : b ∈ Cone := ⟨hb.1, by rw [hb.2]; norm_num⟩
  have hNa := hWa w hwc.1
  have hNb := hWb w hwc.1
  have hNa' := hWa w' hw'c.1
  have hNb' := hWb w' hw'c.1
  rw [abs_of_neg haw] at hNa
  rw [abs_of_pos hbw] at hNb
  have hw1 := NR_unit (WW_NR hwc.1)
  have hu' := NR_unit (WW_NR hw'c.1)
  obtain ⟨-, r, hr, hwr, hcr⟩ := hwc
  obtain ⟨-, r', hr', hwr', hcr'⟩ := hw'c
  obtain ⟨⟨j, hj⟩, hne⟩ := cls hN hr hr' fun i => (congrFun hcr' i).trans (congrFun hcr i).symm
  rw [← hwr, ← hwr'] at hj hne
  have hne1 : B w w' ≠ 1 := fun h => hw'w (hne h)
  -- orient the second wall like the first
  obtain ⟨v, hv1, hav, hbv, hwv⟩ : ∃ v, B v v = 1 ∧ B a v ≤ -n ∧ n ≤ B b v ∧
      (B w v = B w w' ∨ B w v = -B w w') := by
    rcases le_abs.1 hNa' with h1 | h1 <;> rcases le_abs.1 hNb' with h2 | h2
    · exact absurd (by simp [sg, show 0 < B a w' by linarith, show 0 < B b w' by linarith]) hsg
    · exact ⟨-w', by rw [B_neg_left, B_neg_right, hu']; ring, by rw [B_neg_right]; linarith,
        by rw [B_neg_right]; linarith, Or.inr (B_neg_right _ _)⟩
    · exact ⟨w', hu', by linarith, by linarith, Or.inl rfl⟩
    · exact absurd (by simp [sg, show ¬0 < B a w' by linarith, show ¬0 < B b w' by linarith]) hsg
  have hNR : (8 : ℝ) ≤ N := by exact_mod_cast hN
  have hgt : -1 < B w v := by
    by_contra hle
    have hle := not_lt.1 hle
    have hM : B (w + v) (w + v) ≤ 0 := by
      rw [B_add_left, B_add_right, B_add_right, B_comm v w, hw1, hv1]; linarith
    rcases le_total 0 (w + v).1 with h0 | h0
    · have := causal hbC h0 hM; rw [B_add_right] at this; linarith
    · have := causal' haC h0 hM; rw [B_add_right] at this; linarith
  have hc0 : (N : ℝ) - 1 ≤ B w v := by
    rcases lt_trichotomy j 0 with h | h | h
    · have h3 : (j : ℝ) ≤ -1 := by exact_mod_cast (by omega : j ≤ -1)
      have h4 : (N : ℝ) * j ≤ N * (-1) := mul_le_mul_of_nonneg_left h3 (by linarith)
      rcases hwv with h1 | h1 <;> rw [h1, hj] at hgt ⊢ <;> linarith
    · exact absurd (by rw [hj, h]; simp) hne1
    · have h3 : (1 : ℝ) ≤ j := by exact_mod_cast h
      have h4 : (N : ℝ) * 1 ≤ N * j := mul_le_mul_of_nonneg_left h3 (by linarith)
      rcases hwv with h1 | h1 <;> rw [h1, hj] at hgt ⊢ <;> linarith
  exact far_walls hn hNR ha hb hx hw1 hv1 hc0 (by linarith) hav hNb hbv

theorem displaced {n : ℝ} (hn : 1 ≤ n) {N : ℕ} (hN : 8 ≤ N) {γ h : LL ≃ₗ[ℝ] LL} (hγ : γ ∈ GG n N)
    (hne : γ ≠ 1) (hh : h ∈ Gc (Sn n)) {y z : LL} (hz : z ∈ HH)
    (e : γ (h y) = h z) : N * n ^ 2 ≤ 2 * y.1 ^ 2 ∨ N * n ^ 2 ≤ 2 * z.1 ^ 2 := by
  obtain ⟨hγG, hγC, hγP⟩ := hγ
  have hn0 : 0 < n := by linarith
  have hBh := (Gc_props hh).1
  have hBγ := (Gc_props hγG).1
  have hkG : h⁻¹ * γ * h ∈ Gc (Sn n) := mul_mem (mul_mem (inv_mem hh) hγG) hh
  have hk1 : h⁻¹ * γ * h ≠ 1 := fun h1 => hne (by
    have : γ = h * (h⁻¹ * γ * h) * h⁻¹ := by group
    rw [this, h1]; group)
  have hhk : h ((h⁻¹ * γ * h) pt) = γ (h pt) := h.apply_symm_apply _
  obtain ⟨u, hu, hku⟩ := exists_face hn0 hkG hk1
  have hγh : γ * h ∈ Gc (Sn n) := mul_mem hγG hh
  have hpp : B pt pt = -1 := by rw [B_pt]; rfl
  have haC : h pt ∈ Cone := Gc_cone hh
  have hbC : γ (h pt) ∈ Cone := Gc_cone hγh
  have hwW : h u ∈ WW n := ⟨h, hh, u, hu, rfl⟩
  obtain ⟨r, hr, hwr⟩ := WW_NR hwW
  have hPab : PP n N (fun i => (r i : ZMod N)) (h pt) (γ (h pt)) = 1 := by
    rw [← PP_trans haC pt_cone hbC, ← PP_trans pt_cone (Gc_cone hγG) hbC, hγP, one_mul,
      PP_smul hγG hγC, PP_comm n N _ (h pt) pt, Int.units_mul_self]
  have hzC : h z ∈ Cone := ((Gc_props hh).2 _).2 ⟨hz.1, by rw [hz.2]; norm_num⟩
  have key := same_class (x := h z) hn0 hN ⟨haC.1, by rw [hBh, hpp]⟩
    ⟨hbC.1, by rw [hBγ, hBh, hpp]⟩ ⟨hzC.1, by rw [hBh, hz.2]⟩ hPab ⟨hwW, r, hr, hwr, rfl⟩
    (fun u hu => WW_height hn0 hh hu) (fun u hu => WW_height hn0 hγh hu)
    (by rw [hBh, B_comm, B_pt]; linarith [hu.2.1]) (by rw [← hhk, hBh]; exact hku)
  have hxa : B (h z) (h pt) = -z.1 := by rw [hBh, B_pt]
  have hxb : B (h z) (γ (h pt)) = -y.1 := by rw [← e, hBγ, hBh, B_pt]
  rw [hxa, hxb, neg_sq, neg_sq] at key
  exact key.symm
-- END partA8

-- BEGIN partA9
/-- two elements with the same lattice images modulo `N` differ by a congruence element -/
theorem Cg_quot {n : ℝ} {N : ℕ} {g g' : LL ≃ₗ[ℝ] LL} (hg' : g' ∈ Gc (Sn n))
    {A A' : Fin 4 → Fin 4 → ℤ} (hA : ∀ i, g (lat (Pi.single i 1)) = lat (A i))
    (hA' : ∀ i, g' (lat (Pi.single i 1)) = lat (A' i)) (h : ∀ i j, (A i j : ZMod N) = A' i j) :
    Cg N (g * g'⁻¹) := by
  have lin : ∀ (k : LL ≃ₗ[ℝ] LL) (M : Fin 4 → Fin 4 → ℤ),
      (∀ i, k (lat (Pi.single i 1)) = lat (M i)) →
      ∀ s : Fin 4 → ℤ, k (lat s) = lat (∑ i, s i • M i) := by
    intro k M hM s
    have e : s = ∑ i, s i • (Pi.single i 1 : Fin 4 → ℤ) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    have hs : ∀ f : Fin 4 → Fin 4 → ℤ, lat (∑ i, s i • f i) = ∑ i, (s i : ℝ) • lat (f i) := by
      intro f; simp only [Fin.sum_univ_four, lat_add, lat_smul]
    conv_lhs => rw [e]
    rw [hs, hs, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hM]
  intro r
  obtain ⟨s, hs⟩ := GL'_lat (inv_mem (Gc_le hg')) r
  have h1 : g' (lat s) = lat r := by rw [← hs]; exact g'.apply_symm_apply _
  rw [lin g' A' hA' s] at h1
  have h2 := lat_injective h1
  have h3 : ∀ i j, ∃ t : ℤ, A i j = A' i j + N * t := by
    intro i j
    obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (h i j).symm
    exact ⟨t, by linarith⟩
  choose t ht using h3
  refine ⟨∑ i, s i • t i, ?_⟩
  rw [LinearEquiv.mul_apply, hs, lin g A hA s, ← h2]
  congr 1
  funext j
  simp only [Finset.sum_apply, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ht]
  ring

theorem GG_quot {n : ℝ} {N : ℕ} {g g' : LL ≃ₗ[ℝ] LL} (hg : g ∈ Gc (Sn n)) (hg' : g' ∈ Gc (Sn n))
    (hC : Cg N (g * g'⁻¹)) (hP : ∀ c, PP n N c pt (g pt) = PP n N c pt (g' pt)) :
    g * g'⁻¹ ∈ GG n N := by
  have hG : g * g'⁻¹ ∈ Gc (Sn n) := mul_mem hg (inv_mem hg')
  refine ⟨hG, hC, fun c => ?_⟩
  have h1 : (g * g'⁻¹) (g' pt) = g pt := congrArg g (g'.symm_apply_apply pt)
  have h2 : PP n N c (g pt) ((g * g'⁻¹) pt) = PP n N c pt (g' pt) := by
    rw [← h1, PP_smul hG hC, PP_comm]
  rw [← PP_trans pt_cone (Gc_cone hg) (Gc_cone hG), h2, hP c, Int.units_mul_self]

theorem height_bound {x w : LL} {C : ℝ} (hx : x ∈ HH) (hw : w ∈ Cone) (h1 : x.1 ≤ C)
    (h2 : -B x w ≤ C) : w.1 ≤ 2 * C ^ 2 := by
  have hxC : x ∈ Cone := ⟨hx.1, by rw [hx.2]; norm_num⟩
  have h3 := norm_le_of_causal hw.1.le hw.2.le
  have h4 := norm_le_of_causal hxC.1.le hxC.2.le
  have h5 := real_inner_le_norm x.2 w.2
  have h6 : ‖x.2‖ * ‖w.2‖ ≤ ‖x.2‖ * w.1 := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
  have h7 := hx.2
  rw [B_self] at h7
  have h8 : w.1 * (x.1 - ‖x.2‖) ≤ C := by unfold B at h2; linarith
  have h9 : (x.1 - ‖x.2‖) * (x.1 + ‖x.2‖) = 1 := by linarith
  have h0 := norm_nonneg x.2
  calc w.1 = w.1 * (x.1 - ‖x.2‖) * (x.1 + ‖x.2‖) := by rw [mul_assoc, h9, mul_one]
    _ ≤ C * (x.1 + ‖x.2‖) := mul_le_mul_of_nonneg_right h8 (by linarith [hx.1])
    _ ≤ C * (2 * C) := mul_le_mul_of_nonneg_left (by linarith) (hx.1.le.trans h1)
    _ = _ := by ring

theorem fin_clause {n : ℝ} (hn : 0 < n) (c' : ℝ) :
    {γ | γ ∈ Gc (Sn n) ∧ ∃ y ∈ HH, y.1 ≤ c' ∧ (γ y).1 ≤ c'}.Finite := by
  refine Set.Finite.of_finite_image (f := fun γ : LL ≃ₗ[ℝ] LL => γ pt) ?_ ?_
  · refine ((fin_lat 0 ⌈2 * c' ^ 2⌉).image lat).subset ?_
    rintro w ⟨γ, ⟨hγ, y, hy, h1, h2⟩, rfl⟩
    obtain ⟨t, ht⟩ := GL'_lat (Gc_le hγ) ![1, 0, 0, 0]
    rw [← pt_lat] at ht
    have hwC : γ pt ∈ Cone := Gc_cone hγ
    have hwB : B (γ pt) (γ pt) = -1 := by rw [(Gc_props hγ).1, B_pt]; rfl
    have hx : γ y ∈ Cone := ((Gc_props hγ).2 _).2 ⟨hy.1, by rw [hy.2]; norm_num⟩
    have hxB : B (γ y) (γ y) = -1 := by rw [(Gc_props hγ).1, hy.2]
    have hxw : -B (γ y) (γ pt) = y.1 := by rw [(Gc_props hγ).1, B_pt]; ring
    have hb := height_bound ⟨hx.1, hxB⟩ hwC h2 (by rw [hxw]; exact h1)
    rw [ht] at hwC hwB hb
    refine ⟨t, ⟨?_, ?_⟩, ht.symm⟩
    · rw [B_lat] at hwB
      have : qz t t = -1 := by exact_mod_cast hwB
      omega
    · have h0 : 0 < (t 0 : ℝ) := hwC.1
      have h8 : 0 < t 0 := by exact_mod_cast h0
      have h7 : (t 0 : ℝ) ≤ (⌈2 * c' ^ 2⌉ : ℝ) :=
        (show (t 0 : ℝ) ≤ 2 * c' ^ 2 from hb).trans (Int.le_ceil _)
      rw [abs_of_pos h8]; exact_mod_cast h7
  · intro a ha b hb hab
    have h1 : a⁻¹ * b = 1 := fix_pt hn (mul_mem (inv_mem ha.1) hb.1) (by
      rw [LinearEquiv.mul_apply, ← show a pt = b pt from hab]; exact a.symm_apply_apply pt)
    exact inv_mul_eq_one.1 h1

/-- every orbit of the big group meets the ball of height `240000 n` -/
theorem covers {n : ℝ} (hn : 1 ≤ n) {z : LL} (hz : z ∈ HH) :
    ∃ g ∈ Gc (Sn n), g z ∈ HH ∧ (g z).1 ≤ 240000 * n := by
  have hzC : z ∈ Cone := ⟨hz.1, by rw [hz.2]; norm_num⟩
  obtain ⟨g, hg, hmin⟩ := exists_min_height (H := Gc (Sn n)) Gc_le hzC
  have hgC : g z ∈ Cone := ((Gc_props hg).2 z).2 hzC
  have hgH : g z ∈ HH := ⟨hgC.1, by rw [(Gc_props hg).1, hz.2]⟩
  refine ⟨g, hg, hgH, hull hn hgH ⟨hgC, fun u hu => ?_⟩⟩
  by_contra h
  have h := not_le.1 h
  have hm := hmin (Rf u (NR_unit hu.1) * g)
    (mul_mem (Subgroup.subset_closure ⟨u, NR_unit hu.1, hu, rfl⟩) hg)
  rw [LinearEquiv.mul_apply, Rf_apply] at hm
  simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul] at hm
  have h1 : 0 < u.1 := lt_of_lt_of_le (by linarith) hu.2.1
  nlinarith [mul_pos h h1]

theorem partA' : ∃ m : ℕ, ∀ c₀ : ℝ, ∃ c ≥ c₀, 1 < c ∧ ∃ (G : Subgroup (LL ≃ₗ[ℝ] LL))
    (h : Fin m → (LL ≃ₗ[ℝ] LL)),
    (∀ g ∈ G, (∀ x y, B (g x) (g y) = B x y) ∧ ∀ x, g x ∈ Cone ↔ x ∈ Cone) ∧
    (∀ i, (∀ x y, B (h i x) (h i y) = B x y) ∧ ∀ x, h i x ∈ Cone ↔ x ∈ Cone) ∧
    (∀ i, ∀ γ ∈ G, γ ≠ 1 → ∀ y ∈ HH, ∀ z ∈ HH, y.1 < c → z.1 < c → γ (h i y) ≠ h i z) ∧
    (∀ z ∈ HH, ∃ i, ∃ γ ∈ G, ∃ y ∈ HH, y.1 < c ∧ γ (h i y) = z) ∧
    (∀ c' : ℝ, {γ | γ ∈ G ∧ ∃ y ∈ HH, y.1 ≤ c' ∧ (γ y).1 ≤ c'}.Finite) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2 * 240001 ^ 2 := ⟨_, rfl⟩
  have hN8 : 8 ≤ N := by rw [hN]; norm_num
  have hNR : (N : ℝ) = 2 * 240001 ^ 2 := by rw [hN]; push_cast; ring
  haveI : NeZero N := ⟨by omega⟩
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin
    ((Fin 4 → Fin 4 → ZMod N) × ((Fin 4 → ZMod N) → ℤˣ))
  refine ⟨m, fun c₀ => ?_⟩
  obtain ⟨n, hn1, hnc⟩ : ∃ n : ℝ, 1 ≤ n ∧ c₀ ≤ n := ⟨max 1 c₀, le_max_left _ _, le_max_right _ _⟩
  have hn0 : 0 < n := by linarith
  let Q : ((Fin 4 → Fin 4 → ZMod N) × ((Fin 4 → ZMod N) → ℤˣ)) → (LL ≃ₗ[ℝ] LL) → Prop :=
    fun f g => g ∈ Gc (Sn n) ∧
      (∃ A : Fin 4 → Fin 4 → ℤ, (∀ i, g (lat (Pi.single i 1)) = lat (A i)) ∧
        ∀ i j, (A i j : ZMod N) = f.1 i j) ∧ ∀ c, PP n N c pt (g pt) = f.2 c
  have hQ : ∀ g ∈ Gc (Sn n), ∃ f, Q f g := by
    intro g hg
    choose A hA using fun i : Fin 4 => GL'_lat (Gc_le hg) (Pi.single i 1)
    exact ⟨(fun i j => (A i j : ZMod N), fun c => PP n N c pt (g pt)), hg,
      ⟨A, hA, fun _ _ => rfl⟩, fun _ => rfl⟩
  have hh : ∀ f, ∃ k ∈ Gc (Sn n), ∀ g, Q f g → Q f k := by
    intro f
    by_cases hf : ∃ g, Q f g
    · obtain ⟨g, hg⟩ := hf; exact ⟨g, hg.1, fun _ _ => hg⟩
    · exact ⟨1, one_mem _, fun g hg => absurd ⟨g, hg⟩ hf⟩
  choose k hk1 hk2 using hh
  refine ⟨240001 * n, by linarith, by linarith, GG n N, fun i => k (e.symm i),
    fun g hg => Gc_props hg.1, fun i => Gc_props (hk1 _), ?_, ?_, fun c' =>
      (fin_clause hn0 c').subset fun γ hγ => ⟨hγ.1.1, hγ.2⟩⟩
  · intro i γ hγ hne y hy z hz hyc hzc heq
    have far : ∀ s : ℝ, 0 < s → s < 240001 * n → ¬ (N * n ^ 2 ≤ 2 * s ^ 2) := by
      intro s hs hsc hle
      rw [hNR] at hle
      have := mul_self_lt_mul_self hs.le hsc
      nlinarith
    rcases displaced hn1 hN8 hγ hne (hk1 _) hz heq with h | h
    · exact far _ hy.1 hyc h
    · exact far _ hz.1 hzc h
  · intro z hz
    obtain ⟨g, hg, hgH, hle⟩ := covers hn1 hz
    obtain ⟨f, hf⟩ := hQ g⁻¹ (inv_mem hg)
    obtain ⟨hk1', ⟨A', hA', hA2'⟩, hk3⟩ := hk2 f _ hf
    obtain ⟨hf1, ⟨A, hA, hA2⟩, hf3⟩ := hf
    have hC : Cg N (g⁻¹ * (k f)⁻¹) :=
      Cg_quot hk1' hA hA' fun i j => (hA2 i j).trans (hA2' i j).symm
    refine ⟨e f, g⁻¹ * (k f)⁻¹, GG_quot hf1 hk1' hC fun c => (hf3 c).trans (hk3 c).symm,
      g z, hgH, by linarith, ?_⟩
    simp only [Equiv.symm_apply_apply]
    rw [LinearEquiv.mul_apply, show (k f)⁻¹ (k f (g z)) = g z from (k f).symm_apply_apply _]
    exact g.symm_apply_apply z
-- END partA9

end PA

/-- Part A -/
theorem partA : ∃ m : ℕ, ∀ c₀ : ℝ, ∃ c ≥ c₀, 1 < c ∧ ∃ G h, ArithH m c G h := by
  obtain ⟨m, hm⟩ := PA.partA'
  refine ⟨m, fun c₀ => ?_⟩
  obtain ⟨c, hc, hc1, G, h, h1, h2, h3, h4, h5⟩ := hm c₀
  exact ⟨c, hc, hc1, G, h, fun g hg => h1 g hg, h2, h3, h4, h5⟩

/-! ## Part B begins here (paste after the definitions of Base.lean) -/

theorem B_smul_smul (a b : ℝ) (x y : LL) : B (a • x) (b • y) = a * b * B x y := by
  simp only [B, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, real_inner_smul_right,
    smul_eq_mul]
  ring

theorem B_P_P (x y : E3) :
    B (P x) (P y) = -((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) + 2 * ‖x - y‖ ^ 2) := by
  have h := norm_sub_sq_real x y
  simp only [B, P, real_inner_smul_left, real_inner_smul_right]
  rw [h]; ring

theorem sq_lt_one {x : E3} (hx : x ∈ ball (0 : E3) 1) : ‖x‖ ^ 2 < 1 := by
  have := mem_ball_zero_iff.1 hx
  nlinarith [norm_nonneg x]

/-- normalised lift of the ball to the hyperboloid -/
def N (x : E3) : LL := (1 - ‖x‖ ^ 2)⁻¹ • P x

theorem N_fst (x : E3) : (N x).1 = (1 + ‖x‖ ^ 2) / (1 - ‖x‖ ^ 2) := by
  simp only [N, P, Prod.smul_fst, smul_eq_mul]; ring

theorem N_mem {x : E3} (hx : x ∈ ball (0 : E3) 1) : N x ∈ HH := by
  have h := sq_lt_one hx
  have h' : 0 < 1 - ‖x‖ ^ 2 := by linarith
  refine ⟨?_, ?_⟩
  · rw [N_fst]; positivity
  · rw [N, B_smul_smul, B_P_P, sub_self, norm_zero]; field_simp; ring

theorem Q_HH {u : LL} (hu : u ∈ HH) : Q u = (u.1 + 1)⁻¹ • u.2 := by
  rw [Q, hu.2]; simp

theorem Q_smul {c : ℝ} (hc : 0 < c) (y : LL) : Q (c • y) = Q y := by
  have h1 : Real.sqrt (-B (c • y) (c • y)) = c * Real.sqrt (-B y y) := by
    rw [B_smul_smul, show -(c * c * B y y) = c ^ 2 * -B y y by ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  rw [Q, h1, Q, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← mul_add, mul_inv, smul_smul]
  congr 1
  field_simp

theorem Q_N {x : E3} (hx : x ∈ ball (0 : E3) 1) : Q (N x) = x := by
  have h := sq_lt_one hx
  have h' : 0 < 1 - ‖x‖ ^ 2 := by linarith
  rw [Q_HH (N_mem hx), N_fst]
  simp only [N, P, Prod.smul_snd, smul_smul]
  have : ((1 + ‖x‖ ^ 2) / (1 - ‖x‖ ^ 2) + 1)⁻¹ * ((1 - ‖x‖ ^ 2)⁻¹ * 2) = 1 := by
    rw [show (1 + ‖x‖ ^ 2) / (1 - ‖x‖ ^ 2) + 1 = 2 / (1 - ‖x‖ ^ 2) by field_simp; ring]
    field_simp
  rw [← mul_assoc] at this
  simpa [mul_assoc] using congrArg (fun a : ℝ => a • x) this

theorem sq_snd {u : LL} (hu : u ∈ HH) : ‖u.2‖ ^ 2 = u.1 ^ 2 - 1 := by
  have := hu.2
  rw [B, real_inner_self_eq_norm_sq] at this
  linarith

theorem norm_Q {u : LL} (hu : u ∈ HH) : ‖Q u‖ ^ 2 = (u.1 - 1) / (u.1 + 1) := by
  have h0 : 0 < u.1 + 1 := by linarith [hu.1]
  rw [Q_HH hu, norm_smul, mul_pow, sq_snd hu, norm_inv, Real.norm_of_nonneg h0.le]
  field_simp; ring

theorem N_Q {u : LL} (hu : u ∈ HH) : Q u ∈ ball (0 : E3) 1 ∧ N (Q u) = u := by
  have h0 : 0 < u.1 + 1 := by linarith [hu.1]
  have h1 : 1 - ‖Q u‖ ^ 2 = 2 / (u.1 + 1) := by rw [norm_Q hu]; field_simp; ring
  have h2 : 0 < 1 - ‖Q u‖ ^ 2 := by rw [h1]; positivity
  refine ⟨?_, ?_⟩
  · rw [mem_ball_zero_iff]; nlinarith [norm_nonneg (Q u)]
  · refine Prod.ext ?_ ?_
    · rw [N_fst, h1, norm_Q hu]; field_simp; ring
    · simp only [N, P, Prod.smul_snd]
      rw [h1, Q_HH hu, smul_smul, smul_smul]
      have : (2 / (u.1 + 1))⁻¹ * 2 * (u.1 + 1)⁻¹ = 1 := by field_simp
      rw [this, one_smul]

theorem OO_HH {g : LL ≃ₗ[ℝ] LL} (hg : g ∈ OO) {u : LL} (hu : u ∈ HH) : g u ∈ HH :=
  ⟨((hg.2 u).2 ⟨hu.1, by rw [hu.2]; norm_num⟩).1, by rw [hg.1, hu.2]⟩

theorem act_eq {g : LL ≃ₗ[ℝ] LL} {x : E3} (hx : x ∈ ball (0 : E3) 1) : act g x = Q (g (N x)) := by
  have h' : 0 < (1 - ‖x‖ ^ 2)⁻¹ := inv_pos.2 (by linarith [sq_lt_one hx])
  rw [N, map_smul, Q_smul h', act]

theorem N_act {g : LL ≃ₗ[ℝ] LL} (hg : g ∈ OO) {x : E3} (hx : x ∈ ball (0 : E3) 1) :
    act g x ∈ ball (0 : E3) 1 ∧ N (act g x) = g (N x) := by
  rw [act_eq hx]; exact N_Q (OO_HH hg (N_mem hx))

theorem act_mul {g k : LL ≃ₗ[ℝ] LL} (hg : g ∈ OO) (hk : k ∈ OO) {x : E3}
    (hx : x ∈ ball (0 : E3) 1) : act (g * k) x = act g (act k x) := by
  rw [act_eq hx, act_eq (N_act hk hx).1, (N_act hk hx).2]; rfl

theorem act_one {x : E3} (hx : x ∈ ball (0 : E3) 1) : act 1 x = x := by
  rw [act_eq hx]; exact Q_N hx

theorem act_mem {g : LL ≃ₗ[ℝ] LL} (hg : g ∈ OO) {x : E3} (hx : x ∈ ball (0 : E3) 1) :
    act g x ∈ ball (0 : E3) 1 := (N_act hg hx).1

theorem act_contDiffOn {g : LL ≃ₗ[ℝ] LL} (hg : g ∈ OO) :
    ContDiffOn ℝ ∞ (act g) (ball (0 : E3) 1) := by
  have hN : ContDiffOn ℝ ∞ N (ball (0 : E3) 1) := by
    have hi : ContDiffOn ℝ ∞ (fun x : E3 => (1 - ‖x‖ ^ 2)⁻¹) (ball (0 : E3) 1) := by
      have h0 : ContDiffOn ℝ ∞ (fun x : E3 => 1 - ‖x‖ ^ 2) (ball (0 : E3) 1) :=
        (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn
      exact h0.inv fun x hx => ne_of_gt (by linarith [sq_lt_one hx])
    have hp : ContDiff ℝ ∞ P :=
      (contDiff_const.add (contDiff_norm_sq ℝ)).prodMk (contDiff_const_smul (2 : ℝ))
    exact hi.smul hp.contDiffOn
  have hgN : ContDiffOn ℝ ∞ (fun x => g (N x)) (ball (0 : E3) 1) :=
    g.toContinuousLinearEquiv.contDiff.comp_contDiffOn hN
  have h : ContDiffOn ℝ ∞ (fun x => ((g (N x)).1 + 1)⁻¹ • (g (N x)).2) (ball (0 : E3) 1) := by
    refine ContDiffOn.smul (ContDiffOn.inv (hgN.fst.add contDiffOn_const) ?_) hgN.snd
    intro x hx
    have := (OO_HH hg (N_mem hx)).1
    exact ne_of_gt (by linarith)
  refine h.congr fun x hx => ?_
  rw [act_eq hx, Q_HH (OO_HH hg (N_mem hx))]

theorem act_dist {g : LL ≃ₗ[ℝ] LL} (hg : g ∈ OO) {x y : E3} (hx : x ∈ ball (0 : E3) 1)
    (hy : y ∈ ball (0 : E3) 1) :
    ‖act g x - act g y‖ ^ 2 = ((1 - ‖act g x‖ ^ 2) / (1 - ‖x‖ ^ 2)) *
      ((1 - ‖act g y‖ ^ 2) / (1 - ‖y‖ ^ 2)) * ‖x - y‖ ^ 2 := by
  have h := hg.1 (N x) (N y)
  rw [← (N_act hg hx).2, ← (N_act hg hy).2] at h
  simp only [N, B_smul_smul, B_P_P] at h
  have h1 : 0 < 1 - ‖x‖ ^ 2 := by linarith [sq_lt_one hx]
  have h2 : 0 < 1 - ‖y‖ ^ 2 := by linarith [sq_lt_one hy]
  have h3 : 0 < 1 - ‖act g x‖ ^ 2 := by linarith [sq_lt_one (act_mem hg hx)]
  have h4 : 0 < 1 - ‖act g y‖ ^ 2 := by linarith [sq_lt_one (act_mem hg hy)]
  generalize 1 - ‖x‖ ^ 2 = a at *
  generalize 1 - ‖y‖ ^ 2 = b at *
  generalize 1 - ‖act g x‖ ^ 2 = c at *
  generalize 1 - ‖act g y‖ ^ 2 = d at *
  generalize ‖act g x - act g y‖ ^ 2 = e at *
  generalize ‖x - y‖ ^ 2 = f at *
  have h5 : e / (c * d) = f / (a * b) := by
    have e1 : c⁻¹ * d⁻¹ * -(c * d + 2 * e) = -1 - 2 * (e / (c * d)) := by field_simp; ring
    have e2 : a⁻¹ * b⁻¹ * -(a * b + 2 * f) = -1 - 2 * (f / (a * b)) := by field_simp; ring
    rw [e1, e2] at h; linarith
  rw [div_eq_div_iff (by positivity) (by positivity)] at h5
  field_simp
  linarith

theorem act_isom {g : LL ≃ₗ[ℝ] LL} (hg : g ∈ OO) {x : E3} (hx : x ∈ ball (0 : E3) 1) (v w : E3) :
    4 / (1 - ‖act g x‖ ^ 2) ^ 2 * inner ℝ (fderiv ℝ (act g) x v) (fderiv ℝ (act g) x w)
      = 4 / (1 - ‖x‖ ^ 2) ^ 2 * inner ℝ v w := by
  have hnhds : ball (0 : E3) 1 ∈ nhds x := isOpen_ball.mem_nhds hx
  have hd : DifferentiableAt ℝ (act g) x :=
    ((act_contDiffOn hg).contDiffAt hnhds).differentiableAt (by simp)
  have h1 : 0 < 1 - ‖x‖ ^ 2 := by linarith [sq_lt_one hx]
  have h3 : 0 < 1 - ‖act g x‖ ^ 2 := by linarith [sq_lt_one (act_mem hg hx)]
  have key : ∀ v, ‖fderiv ℝ (act g) x v‖ ^ 2 =
      ((1 - ‖act g x‖ ^ 2) / (1 - ‖x‖ ^ 2)) ^ 2 * ‖v‖ ^ 2 := by
    intro v
    have t1 := (hd.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero
    have t2 := (t1.norm).pow 2
    have hline : ContinuousAt (fun t : ℝ => x + t • v) 0 := by fun_prop
    have hx0 : x + (0 : ℝ) • v = x := by simp
    have c1 : ContinuousAt (fun t : ℝ => act g (x + t • v)) 0 :=
      ContinuousAt.comp (g := act g) (by rw [hx0]; exact hd.continuousAt) hline
    have c2 : ContinuousAt (fun t : ℝ => ((1 - ‖act g x‖ ^ 2) / (1 - ‖x‖ ^ 2)) *
        ((1 - ‖act g (x + t • v)‖ ^ 2) / (1 - ‖x + t • v‖ ^ 2)) * ‖v‖ ^ 2) 0 := by
      refine (continuousAt_const.mul (ContinuousAt.div ?_ ?_ ?_)).mul continuousAt_const
      · exact continuousAt_const.sub (c1.norm.pow 2)
      · exact continuousAt_const.sub (hline.norm.pow 2)
      · rw [hx0]; exact h1.ne'
    have t3 := c2.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simp only [hx0] at t3
    have ev : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ, ((1 - ‖act g x‖ ^ 2) / (1 - ‖x‖ ^ 2)) *
        ((1 - ‖act g (x + t • v)‖ ^ 2) / (1 - ‖x + t • v‖ ^ 2)) * ‖v‖ ^ 2 =
        ‖t⁻¹ • (act g (x + t • v) - act g x)‖ ^ 2 := by
      have hb : ∀ᶠ t : ℝ in nhds 0, x + t • v ∈ ball (0 : E3) 1 :=
        hline.eventually (by beta_reduce; rw [hx0]; exact hnhds)
      filter_upwards [nhdsWithin_le_nhds hb, self_mem_nhdsWithin] with t ht ht0
      have ht0' : t ≠ 0 := ht0
      rw [norm_smul, mul_pow, norm_sub_rev, act_dist hg hx ht]
      rw [show x - (x + t • v) = -(t • v) by abel, norm_neg, norm_smul, mul_pow, norm_inv,
        Real.norm_eq_abs, inv_pow, sq_abs]
      field_simp
    have := tendsto_nhds_unique t2 (t3.congr' ev)
    rw [this]; ring
  have pol : inner ℝ (fderiv ℝ (act g) x v) (fderiv ℝ (act g) x w) =
      ((1 - ‖act g x‖ ^ 2) / (1 - ‖x‖ ^ 2)) ^ 2 * inner ℝ v w := by
    have a1 := key (v + w)
    rw [map_add, norm_add_sq_real, norm_add_sq_real, key v, key w] at a1
    linarith
  rw [pol]
  field_simp

/-- Part B: hyperboloid to ball, `c = (1+r²)/(1-r²)` -/
theorem partB_transfer (m : ℕ) (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (G h)
    (H : ArithH m ((1 + r ^ 2) / (1 - r ^ 2)) G h) : ArithB m r G h := by
  obtain ⟨hG, hh, h1, h2, h3⟩ := H
  have hr2 : r ^ 2 < 1 := by nlinarith
  have sub : ∀ x ∈ ball (0 : E3) r, x ∈ ball (0 : E3) 1 ∧
      (N x).1 < (1 + r ^ 2) / (1 - r ^ 2) := by
    intro x hx
    have hx' := mem_ball_zero_iff.1 hx
    have hx1 : x ∈ ball (0 : E3) 1 := mem_ball_zero_iff.2 (hx'.trans hr1)
    refine ⟨hx1, ?_⟩
    have h4 := sq_lt_one hx1
    rw [N_fst, div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [norm_nonneg x]
  refine ⟨hG, hh, ?_, ?_, ?_⟩
  · intro i γ hγ hne x hx y hy he
    have ax := N_act (hh i) (sub x hx).1
    have e := congrArg N he
    rw [(N_act (hG hγ) ax.1).2, ax.2, (N_act (hh i) (sub y hy).1).2] at e
    exact h1 i γ hγ hne _ (N_mem (sub x hx).1) _ (N_mem (sub y hy).1) (sub x hx).2 (sub y hy).2 e
  · intro z hz
    obtain ⟨i, γ, hγ, y, hy, hyc, e⟩ := h2 (N z) (N_mem hz)
    obtain ⟨hb, hN⟩ := N_Q hy
    refine ⟨i, γ, hγ, Q y, ?_, ?_⟩
    · have h4 := sq_lt_one hb
      have h5 : (N (Q y)).1 < (1 + r ^ 2) / (1 - r ^ 2) := by rw [hN]; exact hyc
      rw [N_fst, div_lt_div_iff₀ (by linarith) (by linarith)] at h5
      rw [mem_ball_zero_iff]
      exact lt_of_pow_lt_pow_left₀ 2 hr.le (by nlinarith)
    · have a1 := N_act (hh i) hb
      have a2 := N_act (hG hγ) a1.1
      have : N (act γ (act (h i) (Q y))) = N z := by rw [a2.2, a1.2, hN, e]
      rw [← Q_N a2.1, this, Q_N hz]
  · intro s hs
    refine (h3 ((1 + s ^ 2) / (1 - s ^ 2))).subset ?_
    rintro γ ⟨hγ, x, hx, hx'⟩
    have le : ∀ x ∈ closedBall (0 : E3) s, x ∈ ball (0 : E3) 1 ∧
        (N x).1 ≤ (1 + s ^ 2) / (1 - s ^ 2) := by
      intro x hx
      have hx' := mem_closedBall_zero_iff.1 hx
      have hx1 : x ∈ ball (0 : E3) 1 := mem_ball_zero_iff.2 (hx'.trans_lt hs)
      refine ⟨hx1, ?_⟩
      have h4 := sq_lt_one hx1
      have h5 : ‖x‖ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx' 2
      have h6 : s ^ 2 < 1 := by nlinarith [norm_nonneg x]
      rw [N_fst, div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    refine ⟨hγ, N x, N_mem (le x hx).1, (le x hx).2, ?_⟩
    rw [← (N_act (hG hγ) (le x hx).1).2]
    exact (le _ hx').2


/-- hyperbolic volume density -/
def dens (x : E3) : ℝ := (2 / (1 - ‖x‖ ^ 2)) ^ 3

/-! ### BEGIN PART C (body to merge) -/
section PartC
open Filter Topology Bundle
open scoped Pointwise
open OMA.S_mo_382812 (SmoothMetric riemannBall IsRoundBall CoveredByRoundBalls volumeDensity
  IsRiemannianVolume)

/-- the data delivered by the arithmetic part -/
structure Dat where
  m : ℕ
  r : ℝ
  hr : 0 < r
  hr1 : r < 1
  G : Subgroup (LL ≃ₗ[ℝ] LL)
  h : Fin m → (LL ≃ₗ[ℝ] LL)
  H : ArithB m r G h

/-- the unit ball as a type -/
abbrev XX : Type := ball (0 : E3) 1

lemma act_contDiffAt {g : LL ≃ₗ[ℝ] LL} (hg : g ∈ OO) {x : E3} (hx : x ∈ ball (0 : E3) 1) :
    ContDiffAt ℝ ∞ (act g) x := (act_contDiffOn hg).contDiffAt (isOpen_ball.mem_nhds hx)

instance : LocallyCompactSpace XX := isOpen_ball.locallyCompactSpace
instance : ConnectedSpace XX := isConnected_iff_connectedSpace.1
  ((convex_ball (0 : E3) 1).isConnected ⟨0, by simp⟩)
instance : ChartedSpace E3 XX :=
  haveI : Nonempty XX := ⟨⟨0, by simp⟩⟩
  (isOpen_ball.isOpenEmbedding_subtypeVal).singletonChartedSpace

variable (D : Dat)

instance actX : MulAction D.G XX where
  smul γ x := ⟨act γ x, act_mem (D.H.1 γ.2) x.2⟩
  one_smul x := Subtype.ext (act_one x.2)
  mul_smul γ δ x := Subtype.ext (act_mul (D.H.1 γ.2) (D.H.1 δ.2) x.2)

lemma smul_val (γ : D.G) (x : XX) : ((γ • x : XX) : E3) = act γ x := rfl

instance : ContinuousConstSMul D.G XX where
  continuous_const_smul γ :=
    Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1
      (act_contDiffOn (D.H.1 γ.2)).continuousOn) _

lemma compact_bd {K : Set XX} (hK : IsCompact K) : ∃ s < 1, ∀ x ∈ K, ‖(x : E3)‖ ≤ s := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, one_pos, by simp⟩
  · obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne (f := fun x : XX => ‖(x : E3)‖) (by fun_prop)
    exact ⟨‖(x : E3)‖, mem_ball_zero_iff.1 x.2, fun y hy => hmax hy⟩

instance : ProperlyDiscontinuousSMul D.G XX where
  finite_disjoint_inter_image := by
    intro K L hK hL
    obtain ⟨s, hs, hsK⟩ := compact_bd hK
    obtain ⟨t, ht, htL⟩ := compact_bd hL
    refine Set.Finite.of_injOn (f := fun γ : D.G => (γ : LL ≃ₗ[ℝ] LL)) ?_
      Subtype.val_injective.injOn (D.H.2.2.2.2 (max s t) (max_lt hs ht))
    rintro γ ⟨y, ⟨x, hx, rfl⟩, hy⟩
    exact ⟨γ.2, x, mem_closedBall_zero_iff.2 ((hsK x hx).trans (le_max_left _ _)),
      mem_closedBall_zero_iff.2 ((htL _ hy).trans (le_max_right _ _))⟩

instance : IsCancelSMul D.G XX where
  left_cancel' γ b c h := by simpa using congrArg (γ⁻¹ • ·) h
  right_cancel' a b c h := by
    by_contra hab
    obtain ⟨i, γ₀, hγ₀, x, hx, hxc⟩ := D.H.2.2.2.1 c c.2
    let y : XX := ⟨act (D.h i) x, act_mem (D.H.2.1 i) (ball_subset_ball D.hr1.le hx)⟩
    set g₀ : D.G := ⟨γ₀, hγ₀⟩
    have hy : g₀ • y = c := Subtype.ext hxc
    have h1 : (g₀⁻¹ * (b⁻¹ * a) * g₀) • y = y := by
      rw [mul_smul, hy, mul_smul, mul_smul, h, inv_smul_smul, ← hy, inv_smul_smul]
    have h2 : g₀⁻¹ * (b⁻¹ * a) * g₀ ≠ 1 := by
      intro h3
      have h4 : b⁻¹ * a = g₀ * (g₀⁻¹ * (b⁻¹ * a) * g₀) * g₀⁻¹ := by group
      rw [h3, mul_one, mul_inv_cancel] at h4
      exact hab (inv_mul_eq_one.1 h4).symm
    exact D.H.2.2.1 i _ (g₀⁻¹ * (b⁻¹ * a) * g₀).2 (fun h => h2 (Subtype.ext h)) x hx x hx
      (congrArg Subtype.val h1)

abbrev QQ := MulAction.orbitRel.Quotient D.G XX
/-- the closed hyperbolic manifold -/
abbrev MM.{u} (D : Dat) : Type u := ULift.{u, 0} (QQ D)

lemma qcov : IsCoveringMap (Quotient.mk (MulAction.orbitRel D.G XX)) :=
  (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := D.G) (E := XX)).isCoveringMap

def pr.{u} (x : XX) : MM.{u} D := ULift.up (Quotient.mk _ x)

lemma pr_lh : IsLocalHomeomorph (pr.{u} D) :=
  Homeomorph.ulift.symm.isLocalHomeomorph.comp (qcov D).isLocalHomeomorph
lemma pr_surj : Function.Surjective (pr.{u} D) := by
  rintro ⟨q⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  exact ⟨x, rfl⟩
lemma pr_eq {x y : XX} : pr.{u} D x = pr.{u} D y ↔ ∃ γ ∈ D.G, act γ x = y := by
  have h1 : pr.{u} D x = pr.{u} D y ↔
      Quotient.mk (MulAction.orbitRel D.G XX) x = Quotient.mk (MulAction.orbitRel D.G XX) y :=
    ULift.up_injective.eq_iff
  rw [h1, eq_comm, Quotient.eq]
  constructor
  · rintro ⟨γ, hγ⟩; exact ⟨γ, γ.2, congrArg Subtype.val hγ⟩
  · rintro ⟨γ, hγ, h⟩; exact ⟨⟨γ, hγ⟩, Subtype.ext h⟩

open Classical in
/-- the projection, extended to all of `E3` by a junk value -/
def pE.{u} (z : E3) : MM.{u} D :=
  if hz : z ∈ ball (0 : E3) 1 then pr D ⟨z, hz⟩ else pr D ⟨0, by simp⟩
lemma pE_of {z : E3} (hz : z ∈ ball (0 : E3) 1) : pE.{u} D z = pr D ⟨z, hz⟩ := dif_pos hz
lemma pE_eq {x y : E3} (hx : x ∈ ball (0 : E3) 1) (hy : y ∈ ball (0 : E3) 1) :
    pE.{u} D x = pE.{u} D y ↔ ∃ γ ∈ D.G, act γ x = y := by
  rw [pE_of D hx, pE_of D hy, pr_eq]
lemma pE_act {x : E3} (hx : x ∈ ball (0 : E3) 1) {γ : LL ≃ₗ[ℝ] LL} (hγ : γ ∈ D.G) :
    pE.{u} D (act γ x) = pE.{u} D x :=
  ((pE_eq D hx (act_mem (D.H.1 hγ) hx)).2 ⟨γ, hγ, rfl⟩).symm
lemma pE_surj (q : MM.{u} D) : ∃ x ∈ ball (0 : E3) 1, pE D x = q := by
  obtain ⟨x, rfl⟩ := pr_surj D q
  exact ⟨x, x.2, pE_of D x.2⟩
lemma pE_contOn : ContinuousOn (pE.{u} D) (ball (0 : E3) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine ((pr_lh.{u} D).continuous).congr fun x => ?_
  exact (pE_of D x.2).symm
lemma pE_contAt {x : E3} (hx : x ∈ ball (0 : E3) 1) : ContinuousAt (pE.{u} D) x :=
  (pE_contOn D).continuousAt (isOpen_ball.mem_nhds hx)

instance cs.{u} : ChartedSpace E3 (MM.{u} D) := (pr_lh D).chartedSpace (pr_surj D)

lemma chart_target (q : MM.{u} D) : (chartAt E3 q).target ⊆ ball (0 : E3) 1 := by
  intro z hz
  set x₀ : XX := (pr_surj D).hasRightInverse.choose q
  have hz' : z ∈ (((pr_lh D).localInverseAt x₀).trans (chartAt E3 x₀)).target := hz
  rw [OpenPartialHomeomorph.trans_target] at hz'
  obtain ⟨x, -, rfl⟩ := (hz'.1 : z ∈ (Subtype.val : XX → E3) '' univ)
  exact x.2

lemma chart_symm (q : MM.{u} D) {z : E3} (hz : z ∈ (chartAt E3 q).target) :
    (chartAt E3 q).symm z = pE D z := by
  set x₀ : XX := (pr_surj D).hasRightInverse.choose q
  have hz' : z ∈ (((pr_lh D).localInverseAt x₀).trans (chartAt E3 x₀)).target := hz
  rw [OpenPartialHomeomorph.trans_target] at hz'
  have h2 : (((chartAt E3 x₀).symm z : XX) : E3) = z := (chartAt E3 x₀).right_inv hz'.1
  have h3 : (chartAt E3 q).symm z = pr D ((chartAt E3 x₀).symm z) := by
    change ((pr_lh D).localInverseAt x₀).symm _ = _
    rw [(pr_lh D).localInverseAt_symm]
    rfl
  rw [h3, pE_of D (chart_target D q hz)]
  exact congrArg _ (Subtype.ext h2)

/-- near a point of the ball, a chart of `M` composed with the projection is a deck transformation -/
lemma trans_act (q : MM.{u} D) {x : E3} (hx : x ∈ ball (0 : E3) 1)
    (h : pE D x ∈ (chartAt E3 q).source) :
    ∃ γ ∈ D.G, act γ x = chartAt E3 q (pE D x) ∧
      ∀ᶠ x' in 𝓝 x, chartAt E3 q (pE D x') = act γ x' := by
  have hw := (chartAt E3 q).map_source h
  have h1 : pE D (chartAt E3 q (pE D x)) = pE D x := by
    rw [← chart_symm D q hw]; exact (chartAt E3 q).left_inv h
  obtain ⟨γ, hγ, h2⟩ := (pE_eq D hx (chart_target D q hw)).1 h1.symm
  refine ⟨γ, hγ, h2, ?_⟩
  have h3 : ContinuousAt (act γ) x := (act_contDiffAt (D.H.1 hγ) hx).continuousAt
  have h4 := h3.preimage_mem_nhds ((chartAt E3 q).open_target.mem_nhds (h2 ▸ hw))
  filter_upwards [h4, isOpen_ball.mem_nhds hx] with x' h5 h6
  rw [← pE_act D h6 hγ, ← chart_symm D q h5]
  exact (chartAt E3 q).right_inv h5

instance mf.{u} : IsManifold (𝓡 3) ∞ (MM.{u} D) := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨q, rfl⟩ ⟨q', rfl⟩
  change ContDiffOn ℝ ∞ ((𝓡 3) ∘ ((chartAt E3 q).symm ≫ₕ chartAt E3 q') ∘ (𝓡 3).symm)
    ((𝓡 3).symm ⁻¹' ((chartAt E3 q).symm ≫ₕ chartAt E3 q').source ∩ range (𝓡 3))
  intro z hz
  simp only [mfld_simps] at hz
  have hb := chart_target D q hz.1
  have h1 : pE D z ∈ (chartAt E3 q').source := by rw [← chart_symm D q hz.1]; exact hz.2
  obtain ⟨γ, hγ, -, h2⟩ := trans_act D q' hb h1
  refine ContDiffAt.contDiffWithinAt ?_
  refine (act_contDiffAt (D.H.1 hγ) hb).congr_of_eventuallyEq ?_
  filter_upwards [h2, (chartAt E3 q).open_target.mem_nhds hz.1] with z' h3 h4
  simp only [mfld_simps]
  rw [← h3, chart_symm D q h4]

lemma pE_smooth {x : E3} (hx : x ∈ ball (0 : E3) 1) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (pE.{u} D) x := by
  rw [contMDiffAt_iff]
  refine ⟨pE_contAt D hx, ?_⟩
  obtain ⟨γ, hγ, -, h2⟩ := trans_act D (pE D x) hx (mem_chart_source _ _)
  refine ContDiffAt.contDiffWithinAt ?_
  simp only [mfld_simps]
  exact (act_contDiffAt (D.H.1 hγ) hx).congr_of_eventuallyEq h2

lemma pE_mfderiv {x : E3} (hx : x ∈ ball (0 : E3) 1) :
    ∃ γ ∈ D.G, act γ x = chartAt E3 (pE.{u} D x) (pE D x) ∧
      ∀ v : E3, (mfderiv (𝓡 3) (𝓡 3) (pE.{u} D) x v : E3) = fderiv ℝ (act γ) x v := by
  obtain ⟨γ, hγ, h1, h2⟩ := trans_act D (pE D x) hx (mem_chart_source _ _)
  refine ⟨γ, hγ, h1, fun v => ?_⟩
  have h3 := ((pE_smooth D hx).mdifferentiableAt (by simp)).mfderiv
  have h4 : fderivWithin ℝ (writtenInExtChartAt (𝓡 3) (𝓡 3) x (pE.{u} D)) (range (𝓡 3))
      (extChartAt (𝓡 3) x x) = fderiv ℝ (act γ) x := by
    simp only [mfld_simps, fderivWithin_univ]
    exact Filter.EventuallyEq.fderiv_eq h2
  exact DFunLike.congr_fun (h3.trans h4) v

lemma dens_pos {x : E3} (hx : x ∈ ball (0 : E3) 1) : 0 < dens x := by
  have := mem_ball_zero_iff.1 hx
  have h1 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  unfold dens; positivity

/-- conformal factor -/
def lam2 (x : E3) : ℝ := 4 / (1 - ‖x‖ ^ 2) ^ 2
lemma lam2_eq (x : E3) : lam2 x = (2 / (1 - ‖x‖ ^ 2)) ^ 2 := by
  unfold lam2; rw [div_pow]; norm_num
lemma lam2_pos {x : E3} (hx : x ∈ ball (0 : E3) 1) : 0 < lam2 x := by
  have := mem_ball_zero_iff.1 hx
  have h1 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  unfold lam2; positivity
lemma lam2_smooth {x : E3} (hx : x ∈ ball (0 : E3) 1) : ContDiffAt ℝ ∞ lam2 x := by
  have := mem_ball_zero_iff.1 hx
  have h1 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  unfold lam2
  exact contDiffAt_const.div ((contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).pow 2)
    (by positivity)

lemma chart_mem (q : MM.{u} D) : chartAt E3 q q ∈ ball (0 : E3) 1 :=
  chart_target D q ((chartAt E3 q).map_source (mem_chart_source _ _))


/-! #### topology of `M` -/
instance t2.{u} : T2Space (MM.{u} D) := Homeomorph.ulift.symm.t2Space
instance sc.{u} : SecondCountableTopology (MM.{u} D) :=
  haveI : SecondCountableTopology (QQ D) := ContinuousConstSMul.secondCountableTopology
  Homeomorph.ulift.secondCountableTopology
instance conn.{u} : ConnectedSpace (MM.{u} D) := (pr_surj D).connectedSpace (pr_lh D).continuous

/-- the parametrised round balls -/
def ff.{u} (i : Fin D.m) (x : E3) : MM.{u} D := pE D (act (D.h i) x)
lemma ball_r {x : E3} (hx : x ∈ ball (0 : E3) D.r) : x ∈ ball (0 : E3) 1 :=
  ball_subset_ball D.hr1.le hx
lemma AA_inv' (i : Fin D.m) {y : E3} (hy : y ∈ ball (0 : E3) 1) :
    act (D.h i)⁻¹ (act (D.h i) y) = y := by
  rw [← act_mul (OO.inv_mem (D.H.2.1 i)) (D.H.2.1 i) hy, inv_mul_cancel, act_one hy]
lemma ff_cover.{u} (q : MM.{u} D) : ∃ i, ∃ x ∈ ball (0 : E3) D.r, ff D i x = q := by
  obtain ⟨z, hz, rfl⟩ := pE_surj D q
  obtain ⟨i, γ, hγ, x, hx, rfl⟩ := D.H.2.2.2.1 z hz
  exact ⟨i, x, hx, (pE_act D (act_mem (D.H.2.1 i) (ball_r D hx)) hγ).symm⟩
instance cpt.{u} : CompactSpace (MM.{u} D) := by
  have h1 : IsCompact (⋃ i : Fin D.m, ff.{u} D i '' closedBall (0 : E3) D.r) := by
    refine isCompact_iUnion fun i => (isCompact_closedBall _ _).image_of_continuousOn ?_
    have h2 : closedBall (0 : E3) D.r ⊆ ball 0 1 := closedBall_subset_ball D.hr1
    exact (pE_contOn D).comp ((act_contDiffOn (D.H.2.1 i)).continuousOn.mono h2)
      fun x hx => act_mem (D.H.2.1 i) (h2 hx)
  refine ⟨h1.of_isClosed_subset isClosed_univ fun q _ => ?_⟩
  obtain ⟨i, x, hx, rfl⟩ := ff_cover D q
  exact mem_iUnion.2 ⟨i, x, ball_subset_closedBall hx, rfl⟩

/-! #### the metric -/
section
variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HB X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : X → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, TopologicalSpace (V b)] [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
  [∀ b, IsTopologicalAddGroup (V b)] [∀ b, ContinuousConstSMul ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- a field of bilinear forms is smooth if it is smooth when read in the trivialization -/
lemma bundle_smooth (g : ∀ b, V b →L[ℝ] V b →L[ℝ] ℝ) (x0 : X) (G : X → F →L[ℝ] F →L[ℝ] ℝ)
    (hG : ContMDiffAt IB (modelWithCornersSelf ℝ (F →L[ℝ] F →L[ℝ] ℝ)) n G x0)
    (h : ∀ᶠ b in 𝓝 x0, ∀ v w : F, g b ((trivializationAt F V x0).symmL ℝ b v)
      ((trivializationAt F V x0).symmL ℝ b w) = G b v w) :
    ContMDiffAt IB (IB.prod (modelWithCornersSelf ℝ (F →L[ℝ] F →L[ℝ] ℝ))) n
      (fun b => TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) (E := fun b => V b →L[ℝ] V b →L[ℝ] ℝ) b (g b)) x0 := by
  rw [contMDiffAt_section]
  refine hG.congr_of_eventuallyEq ?_
  filter_upwards [h, (trivializationAt F V x0).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt F V x0)] with b hb hbase
  ext v w
  rw [← hb]
  have hb2 : b ∈ (trivializationAt (F →L[ℝ] ℝ) (fun x => V x →L[ℝ] ℝ) x0).baseSet := by
    rw [hom_trivializationAt_baseSet]; exact ⟨hbase, mem_univ _⟩
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]
  simp only [ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_apply]
  rw [Trivialization.linearMapAt_apply, if_pos hb2, hom_trivializationAt_apply]
  simp [ContinuousLinearMap.inCoordinates]
end

/-- the Euclidean inner product as a bilinear form on `E3` -/
abbrev ip : E3 →L[ℝ] E3 →L[ℝ] ℝ := innerSL ℝ

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
lemma gM_smooth.{u} : ContMDiff (𝓡 3) ((𝓡 3).prod (modelWithCornersSelf ℝ (E3 →L[ℝ] E3 →L[ℝ] ℝ))) ∞
    (fun q : MM.{u} D => TotalSpace.mk' (E3 →L[ℝ] E3 →L[ℝ] ℝ)
      (E := fun q : MM.{u} D => TangentSpace (𝓡 3) q →L[ℝ] TangentSpace (𝓡 3) q →L[ℝ] ℝ) q
      (lam2 (chartAt E3 q q) • ip)) := by
  intro q0
  refine bundle_smooth (F := E3) (V := (TangentSpace (𝓡 3) : MM.{u} D → Type))
    (fun q => lam2 (chartAt E3 q q) • ip) q0 (fun q => lam2 (chartAt E3 q0 q) • ip) ?_ ?_
  · have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (chartAt E3 q0) q0 := by
      simpa only [mfld_simps] using (contMDiffAt_extChartAt (I := 𝓡 3) (n := ∞) (x := q0))
    have h2 : ContMDiffAt (𝓡 3) (modelWithCornersSelf ℝ ℝ) ∞
        (fun q => lam2 (chartAt E3 q0 q)) q0 :=
      (lam2_smooth (chart_mem D q0)).contMDiffAt.comp q0 h1
    exact h2.smul contMDiffAt_const
  · filter_upwards [(chartAt E3 q0).open_source.mem_nhds (mem_chart_source _ q0)] with q hq v w
    have h1 := TangentBundle.symmL_trivializationAt_eq_core (I := 𝓡 3) (b₀ := q0) (b := q) hq
    have h2 := tangentBundleCore_coordChange_achart (I := 𝓡 3) q0 q q
    have ht := (chartAt E3 q0).map_source hq
    have hx : chartAt E3 q0 q ∈ ball (0 : E3) 1 := chart_target D q0 ht
    have hxq : pE D (chartAt E3 q0 q) = q := by
      rw [← chart_symm D q0 ht]; exact (chartAt E3 q0).left_inv hq
    obtain ⟨γ, hγ, h3, h4⟩ := trans_act D q hx (by rw [hxq]; exact mem_chart_source _ _)
    rw [hxq] at h3
    have h5 : fderivWithin ℝ (extChartAt (𝓡 3) q ∘ (extChartAt (𝓡 3) q0).symm) (range (𝓡 3))
        (extChartAt (𝓡 3) q0 q) = fderiv ℝ (act γ) (chartAt E3 q0 q) := by
      simp only [mfld_simps, fderivWithin_univ]
      apply Filter.EventuallyEq.fderiv_eq
      filter_upwards [h4, (chartAt E3 q0).open_target.mem_nhds ht] with x' h6 h7
      simp only [Function.comp_apply]
      rw [chart_symm D q0 h7, h6]
    have hD : ∀ v : E3, ((trivializationAt E3 (TangentSpace (𝓡 3)) q0).symmL ℝ q v : E3) =
        fderiv ℝ (act γ) (chartAt E3 q0 q) v :=
      fun v => DFunLike.congr_fun (h1.trans (h2.trans h5)) v
    refine (congrArg₂ (fun v w : E3 => lam2 (chartAt E3 q q) * inner ℝ v w) (hD v) (hD w)).trans ?_
    rw [← h3]
    exact act_isom (D.H.1 hγ) hx v w

/-- the hyperbolic metric of `M` -/
def gM.{u} : SmoothMetric (n := 3) (M := MM.{u} D) where
  inner q := lam2 (chartAt E3 q q) • ip
  symm q v w := by
    change lam2 _ * inner ℝ (show E3 from v) (show E3 from w) =
      lam2 _ * inner ℝ (show E3 from w) (show E3 from v)
    rw [real_inner_comm]
  pos q v hv := mul_pos (lam2_pos (chart_mem D q)) (real_inner_self_pos.2 (show (show E3 from v) ≠ 0 from hv))
  isVonNBounded q := by
    change Bornology.IsVonNBounded ℝ {v : E3 | lam2 (chartAt E3 q q) * inner ℝ v v < 1}
    refine (NormedSpace.isVonNBounded_ball ℝ E3 1).subset fun v hv => ?_
    have h1 := mem_ball_zero_iff.1 (chart_mem D q)
    have h2 : 0 < 1 - ‖chartAt E3 q q‖ ^ 2 := by nlinarith [norm_nonneg (chartAt E3 q q)]
    have h3 : 1 ≤ lam2 (chartAt E3 q q) := by
      unfold lam2
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg ‖chartAt E3 q q‖]
    have h4 : lam2 (chartAt E3 q q) * inner ℝ v v < 1 := hv
    rw [real_inner_self_eq_norm_sq] at h4
    rw [mem_ball_zero_iff]
    nlinarith [norm_nonneg v, sq_nonneg ‖v‖]
  contMDiff := gM_smooth D

lemma gM_apply.{u} (q : MM.{u} D) (v w : E3) :
    (gM D).inner q v w = lam2 (chartAt E3 q q) * inner ℝ v w := rfl

lemma gM_pE.{u} {x : E3} (hx : x ∈ ball (0 : E3) 1) (v w : E3) :
    (gM.{u} D).inner (pE.{u} D x) (mfderiv (𝓡 3) (𝓡 3) (pE.{u} D) x v)
      (mfderiv (𝓡 3) (𝓡 3) (pE.{u} D) x w) = lam2 x * inner ℝ v w := by
  obtain ⟨γ, hγ, h1, h2⟩ := pE_mfderiv.{u} D hx
  refine (gM_apply D (pE.{u} D x) _ _).trans ?_
  refine (congrArg₂ (fun a b : E3 => lam2 (chartAt E3 (pE.{u} D x) (pE D x)) * inner ℝ a b)
    (h2 v) (h2 w)).trans ?_
  rw [← h1]
  exact act_isom (D.H.1 hγ) hx v w

lemma volDens.{u} (p : MM.{u} D) {z : E3} (hz : z ∈ (extChartAt (𝓡 3) p).target) :
    volumeDensity (gM D) p z = dens z := by
  have hz' : z ∈ (chartAt E3 p).target := by simpa only [mfld_simps] using hz
  have hb := chart_target D p hz'
  have h1 : (extChartAt (𝓡 3) p).symm =ᶠ[𝓝 z] pE D := by
    filter_upwards [(chartAt E3 p).open_target.mem_nhds hz'] with z' h
    simpa only [mfld_simps] using chart_symm D p h
  have h3 : (extChartAt (𝓡 3) p).symm z = pE D z := h1.eq_of_nhds
  have h4 : ∀ v : E3, (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) p).symm z v : E3) =
      mfderiv (𝓡 3) (𝓡 3) (pE.{u} D) z v := fun v => DFunLike.congr_fun h1.mfderiv_eq v
  have h2 : ∀ v w : E3, (gM D).inner ((extChartAt (𝓡 3) p).symm z)
      (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) p).symm z v)
      (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) p).symm z w) = lam2 z * inner ℝ v w := by
    intro v w
    refine Eq.trans ?_ (gM_pE D hb v w)
    exact congrArg₂ (· * ·) (congrArg (fun q => lam2 (chartAt E3 q q)) h3)
      (congrArg₂ (fun a b : E3 => (inner ℝ a b : ℝ)) (h4 v) (h4 w))
  have h6 : volumeDensity (gM D) p z =
      Real.sqrt (Matrix.det (lam2 z • (1 : Matrix (Fin 3) (Fin 3) ℝ))) := by
    unfold volumeDensity
    refine congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => Real.sqrt A.det) ?_
    ext i j
    refine (h2 _ _).trans ?_
    simp [Matrix.one_apply, EuclideanSpace.inner_single_left, Pi.single_apply]
  have h7 : lam2 z ^ 3 = dens z ^ 2 := by
    rw [lam2_eq, dens, ← pow_mul, ← pow_mul]
  rw [h6, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, h7,
    Real.sqrt_sq (dens_pos hb).le]

/-! #### round balls -/
lemma ff_smooth.{u} (i : Fin D.m) {x : E3} (hx : x ∈ ball (0 : E3) 1) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (ff.{u} D i) x :=
  (pE_smooth D (act_mem (D.H.2.1 i) hx)).comp x (act_contDiffAt (D.H.2.1 i) hx).contMDiffAt

lemma gM_ff.{u} (i : Fin D.m) {x : E3} (hx : x ∈ ball (0 : E3) 1) (v w : E3) :
    (gM.{u} D).inner (ff.{u} D i x) (mfderiv (𝓡 3) (𝓡 3) (ff.{u} D i) x v)
      (mfderiv (𝓡 3) (𝓡 3) (ff.{u} D i) x w) = lam2 x * inner ℝ v w := by
  have h1 := act_contDiffAt (D.H.2.1 i) hx
  have hb := act_mem (D.H.2.1 i) hx
  have h2 : ∀ v : E3, (mfderiv (𝓡 3) (𝓡 3) (ff.{u} D i) x v : E3) =
      mfderiv (𝓡 3) (𝓡 3) (pE.{u} D) (act (D.h i) x) (fderiv ℝ (act (D.h i)) x v) := by
    intro v
    have h3 := mfderiv_comp x ((pE_smooth.{u} D hb).mdifferentiableAt (by simp))
      (h1.contMDiffAt.mdifferentiableAt (by simp))
    have h4 := DFunLike.congr_fun h3 v
    rw [mfderiv_eq_fderiv] at h4
    exact h4
  refine (gM_apply D (ff.{u} D i x) _ _).trans ?_
  refine (congrArg₂ (fun a b : E3 => lam2 (chartAt E3 (ff.{u} D i x) (ff D i x)) * inner ℝ a b)
    (h2 v) (h2 w)).trans ?_
  exact (gM_pE.{u} D hb _ _).trans (act_isom (D.H.2.1 i) hx v w)

lemma ff_inj.{u} (i : Fin D.m) : InjOn (ff.{u} D i) (ball (0 : E3) D.r) := by
  intro x hx y hy h
  obtain ⟨γ, hγ, h1⟩ := (pE_eq D (act_mem (D.H.2.1 i) (ball_r D hx))
    (act_mem (D.H.2.1 i) (ball_r D hy))).1 h
  by_cases hγ1 : γ = 1
  · rw [hγ1, act_one (act_mem (D.H.2.1 i) (ball_r D hx))] at h1
    have h2 := congrArg (act (D.h i)⁻¹) h1
    have h3 : (D.h i)⁻¹ ∈ OO := OO.inv_mem (D.H.2.1 i)
    rwa [← act_mul h3 (D.H.2.1 i) (ball_r D hx), ← act_mul h3 (D.H.2.1 i) (ball_r D hy),
      inv_mul_cancel, act_one (ball_r D hx), act_one (ball_r D hy)] at h2
  · exact absurd h1 (D.H.2.2.1 i γ hγ hγ1 x hx y hy)

def RR : ℝ := Real.log ((1 + D.r) / (1 - D.r))
lemma RR_pos : 0 < RR D := Real.log_pos (by
  rw [lt_div_iff₀ (by linarith [D.hr1])]; linarith [D.hr])
lemma RR_exp : (Real.exp (RR D) - 1) / (Real.exp (RR D) + 1) = D.r := by
  have h := D.hr
  have h' := D.hr1
  rw [RR, Real.exp_log (div_pos (by linarith) (by linarith))]
  have h1 : 1 - D.r ≠ 0 := by linarith
  field_simp
  ring

/-- tangent norms of `gM` -/
abbrev rb.{u} : RiemannianBundle (TangentSpace (𝓡 3) (M := MM.{u} D)) :=
  ⟨(gM D).toRiemannianMetric⟩

lemma mem_rball.{u} (p y : MM.{u} D) (R : ℝ) : y ∈ riemannBall (gM D) p R ↔
    letI := rb D; Manifold.riemannianEDist (𝓡 3) p y < ENNReal.ofReal R := by
  letI := rb D
  have h : y ∈ riemannBall (gM D) p R ↔
    Manifold.riemannianEDist (𝓡 3) y p < ENNReal.ofReal R := Iff.rfl
  rw [h, Manifold.riemannianEDist_comm]

lemma nrm.{u} : letI := rb.{u} D
    ∀ (q : MM.{u} D) (v : TangentSpace (𝓡 3) q),
      ‖v‖ₑ = ENNReal.ofReal √((gM D).inner q v v) := by
  letI := rb.{u} D
  intro q v
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  rfl

/-- hyperbolic length of a path in the ball -/
def hlen (c : ℝ → E3) : ℝ≥0∞ :=
  ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (2 / (1 - ‖c t‖ ^ 2) * ‖derivWithin c (Icc 0 1) t‖)

lemma len_ff.{u} (i : Fin D.m) {c : ℝ → E3} (hc : ContDiffOn ℝ 1 c (Icc 0 1))
    (hcb : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ ball (0 : E3) 1) :
    letI := rb.{u} D
    Manifold.pathELength (𝓡 3) (ff.{u} D i ∘ c) 0 1 = hlen c := by
  letI := rb.{u} D
  rw [Manifold.pathELength_eq_lintegral_mfderivWithin_Icc, hlen]
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  have h1 : MDifferentiableWithinAt (modelWithCornersSelf ℝ ℝ) (𝓡 3) c (Icc 0 1) t :=
    ((hc t ht).differentiableWithinAt one_ne_zero).mdifferentiableWithinAt
  have h2 := mfderiv_comp_mfderivWithin (I := modelWithCornersSelf ℝ ℝ) t
    ((ff_smooth.{u} D i (hcb t ht)).mdifferentiableAt (by simp)) h1
    ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn t ht)
  have h3 : (mfderivWithin (modelWithCornersSelf ℝ ℝ) (𝓡 3) (ff.{u} D i ∘ c) (Icc 0 1) t (1 : ℝ) : E3)
      = mfderiv (𝓡 3) (𝓡 3) (ff.{u} D i) (c t) (derivWithin c (Icc 0 1) t) := by
    refine (DFunLike.congr_fun h2 (1 : ℝ)).trans ?_
    rw [mfderivWithin_eq_fderivWithin]
    rfl
  have h4 := nrm.{u} D (ff.{u} D i (c t))
    (mfderiv (𝓡 3) (𝓡 3) (ff.{u} D i) (c t) (derivWithin c (Icc 0 1) t))
  refine (congrArg (fun a : TangentSpace (𝓡 3) (ff.{u} D i (c t)) => ‖a‖ₑ) h3).trans (h4.trans ?_)
  refine (congrArg (fun a : ℝ => ENNReal.ofReal √a) (gM_ff.{u} D i (hcb t ht)
    (derivWithin c (Icc 0 1) t) (derivWithin c (Icc 0 1) t))).trans ?_
  have h8 : (inner ℝ (derivWithin c (Icc 0 1) t) (derivWithin c (Icc 0 1) t) : ℝ) =
    ‖derivWithin c (Icc 0 1) t‖ ^ 2 := real_inner_self_eq_norm_sq _
  refine (congrArg (fun a : ℝ => ENNReal.ofReal √(lam2 (c t) * a)) h8).trans ?_
  have h5 := mem_ball_zero_iff.1 (hcb t ht)
  have h6 : 0 < 1 - ‖c t‖ ^ 2 := by nlinarith [norm_nonneg (c t)]
  have h7 : lam2 (c t) * ‖derivWithin c (Icc 0 1) t‖ ^ 2 =
      (2 / (1 - ‖c t‖ ^ 2) * ‖derivWithin c (Icc 0 1) t‖) ^ 2 := by rw [lam2_eq, mul_pow]
  rw [h7, Real.sqrt_sq (by positivity)]

/-- a `C¹` path of `M` issued from the centre lifts to the ball -/
lemma lift_path.{u} (i : Fin D.m) {γ : ℝ → MM.{u} D}
    (hγ : ContMDiffOn (modelWithCornersSelf ℝ ℝ) (𝓡 3) 1 γ (Icc 0 1)) (h0 : γ 0 = ff D i 0) :
    ∃ c : ℝ → E3, c 0 = 0 ∧ ContDiffOn ℝ 1 c (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, c t ∈ ball (0 : E3) 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, ff D i (c t) = γ t := by
  have hi := D.H.2.1 i
  have hi' := OO.inv_mem hi
  have h00 : (0 : E3) ∈ ball (0 : E3) 1 := by simp
  let γ' : C(unitInterval, QQ D) := ⟨fun t => (γ t).down,
    continuous_uliftDown.comp (continuousOn_iff_continuous_domRestrict.1 hγ.continuousOn)⟩
  have hstart : γ' 0 = Quotient.mk (MulAction.orbitRel D.G XX) ⟨act (D.h i) 0, act_mem hi h00⟩ := by
    change (γ 0).down = _
    rw [h0, ff, pE_of D (act_mem hi h00)]
    rfl
  obtain ⟨Γ, hΓ, hΓ0⟩ := (qcov D).exists_path_lifts γ' _ hstart
  let w : ℝ → E3 := fun t => Γ (projIcc 0 1 zero_le_one t)
  have hw : Continuous w := continuous_subtype_val.comp (Γ.continuous.comp continuous_projIcc)
  have hwb : ∀ t, w t ∈ ball (0 : E3) 1 := fun t => (Γ (projIcc 0 1 zero_le_one t)).2
  have hwγ : ∀ t ∈ Icc (0 : ℝ) 1, pE D (w t) = γ t := fun t ht => by
    rw [pE_of D (hwb t)]
    have h1 := congrFun hΓ ⟨t, ht⟩
    have h2 : projIcc (0 : ℝ) 1 zero_le_one t = ⟨t, ht⟩ := projIcc_of_mem _ ht
    refine ULift.down_injective ?_
    simp only [w, h2]
    exact h1
  refine ⟨fun t => act (D.h i)⁻¹ (w t), ?_, ?_, fun t _ => act_mem hi' (hwb t), fun t ht => ?_⟩
  · have h1 : w 0 = act (D.h i) 0 := by
      simp only [w, projIcc_left]
      exact congrArg Subtype.val hΓ0
    simp only [h1]
    exact AA_inv' D i h00
  · intro t ht
    suffices h : ContDiffWithinAt ℝ 1 w (Icc 0 1) t from
      ((act_contDiffAt hi' (hwb t)).of_le (by simp)).comp_contDiffWithinAt t h
    obtain ⟨δ, hδ, -, h2⟩ := trans_act D (γ t) (hwb t)
      (by rw [hwγ t ht]; exact mem_chart_source _ _)
    have hδ1 := D.H.1 hδ
    have hδ' := OO.inv_mem hδ1
    have h3 : ContDiffWithinAt ℝ 1 (fun s => chartAt E3 (γ t) (γ s)) (Icc 0 1) t :=
      contMDiffWithinAt_iff_contDiffWithinAt.1 (contMDiffWithinAt_iff_target.1 (hγ t ht)).2
    have h4 : ContDiffWithinAt ℝ 1 (fun s => act δ⁻¹ (chartAt E3 (γ t) (γ s))) (Icc 0 1) t :=
      ContDiffAt.comp_contDiffWithinAt (g := act δ⁻¹) (f := fun s => chartAt E3 (γ t) (γ s)) t
        ((act_contDiffAt hδ' (chart_mem D (γ t))).of_le (by simp)) h3
    refine h4.congr_of_eventuallyEq_of_mem ?_ ht
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hw.continuousAt.eventually h2)]
      with s hs h5
    rw [← hwγ s hs, h5, ← act_mul hδ' hδ1 (hwb s), inv_mul_cancel, act_one (hwb s)]
  · rw [ff, ← act_mul hi hi' (hwb t), mul_inv_cancel, act_one (hwb t)]
    exact hwγ t ht

lemma frac_id {a : ℝ} (d : ℝ) (h : 1 + a ≠ 0) (h' : 1 - a ≠ 0) :
    d / (1 + a) - -d / (1 - a) = 2 / (1 - a ^ 2) * d := by
  have h3 : 1 - a ^ 2 = (1 + a) * (1 - a) := by ring
  rw [h3]
  field_simp
  ring

/-- calculus: length of a path from the origin -/
lemma hlen_lower {c : ℝ → E3} (hc : ContDiffOn ℝ 1 c (Icc 0 1))
    (hcb : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ ball (0 : E3) 1) (h0 : c 0 = 0) :
    ENNReal.ofReal (Real.log ((1 + ‖c 1‖) / (1 - ‖c 1‖))) ≤ hlen c := by
  rcases eq_or_ne (c 1) 0 with h1 | h1
  · simp [h1]
  have hn : 0 < ‖c 1‖ := norm_pos_iff.2 h1
  obtain ⟨u, hu1, hu2⟩ : ∃ u : E3, ‖u‖ = 1 ∧ inner ℝ u (c 1) = ‖c 1‖ := by
    refine ⟨‖c 1‖⁻¹ • c 1, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp
  have hφ : ∀ t, |inner ℝ u (c t)| ≤ ‖c t‖ := fun t => by
    simpa [hu1] using abs_real_inner_le_norm u (c t)
  have hφlt : ∀ t ∈ Icc (0 : ℝ) 1, |inner ℝ u (c t)| < 1 := fun t ht =>
    (hφ t).trans_lt (mem_ball_zero_iff.1 (hcb t ht))
  have hφd : ContDiffOn ℝ 1 (fun t => inner ℝ u (c t)) (Icc 0 1) := contDiffOn_const.inner ℝ hc
  let F : ℝ → ℝ := fun t => Real.log (1 + inner ℝ u (c t)) - Real.log (1 - inner ℝ u (c t))
  have hF : ContDiffOn ℝ 1 F (Icc 0 1) :=
    ((contDiffOn_const.add hφd).log fun t ht => by linarith [(abs_lt.1 (hφlt t ht)).1]).sub
      ((contDiffOn_const.sub hφd).log fun t ht => by linarith [(abs_lt.1 (hφlt t ht)).2])
  have h5 : ‖F 1 - F 0‖ₑ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ‖derivWithin F (Icc 0 1) t‖ₑ :=
    enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hF zero_le_one
  have hb1 := mem_ball_zero_iff.1 (hcb 1 (right_mem_Icc.2 zero_le_one))
  have hF1 : Real.log ((1 + ‖c 1‖) / (1 - ‖c 1‖)) = F 1 - F 0 := by
    rw [Real.log_div (by linarith) (by linarith)]
    simp [F, h0, hu2]
  have h6 : ENNReal.ofReal (F 1 - F 0) ≤ ‖F 1 - F 0‖ₑ := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  rw [hF1]
  refine h6.trans (h5.trans (setLIntegral_mono' measurableSet_Icc fun t ht => ?_))
  have hd := (hc t ht).differentiableWithinAt one_ne_zero |>.hasDerivWithinAt
  have hd2 : HasDerivWithinAt (fun t => (inner ℝ u (c t) : ℝ))
      (inner ℝ u (derivWithin c (Icc 0 1) t)) (Icc 0 1) t := by
    simpa using (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) u).inner ℝ hd
  obtain ⟨h7, h8⟩ := abs_lt.1 (hφlt t ht)
  have hd3 := ((hd2.const_add 1).log (by linarith)).sub ((hd2.const_sub 1).log (by linarith))
  have h9 : ‖derivWithin F (Icc 0 1) t‖ₑ = ENNReal.ofReal |derivWithin F (Icc 0 1) t| := by
    rw [← Real.norm_eq_abs, ofReal_norm]
  refine h9.trans_le (ENNReal.ofReal_le_ofReal ?_)
  have hd4 : derivWithin F (Icc 0 1) t = _ := hd3.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  rw [hd4]
  have h10 : |inner ℝ u (derivWithin c (Icc 0 1) t)| ≤ ‖derivWithin c (Icc 0 1) t‖ := by
    simpa [hu1] using abs_real_inner_le_norm u (derivWithin c (Icc 0 1) t)
  have h11 := mem_ball_zero_iff.1 (hcb t ht)
  have h12 : (inner ℝ u (c t) : ℝ) ^ 2 ≤ ‖c t‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ t) 2
  have h13 : 0 < 1 - ‖c t‖ ^ 2 := by nlinarith [norm_nonneg (c t)]
  rw [frac_id _ (by linarith) (by linarith), abs_mul, abs_of_pos (div_pos two_pos (by linarith))]
  exact mul_le_mul (div_le_div_of_nonneg_left two_pos.le h13 (by linarith)) h10 (abs_nonneg _)
    (by positivity)

/-- calculus: length of a radius -/
lemma hlen_radial {x : E3} (hx : x ∈ ball (0 : E3) 1) :
    hlen (fun t => t • x) ≤ ENNReal.ofReal (Real.log ((1 + ‖x‖) / (1 - ‖x‖))) := by
  have hs1 := mem_ball_zero_iff.1 hx
  have hs0 := norm_nonneg x
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 + t * ‖x‖ ∧ 0 < 1 - t * ‖x‖ := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.1, ht.2]⟩
  let G' : ℝ → ℝ := fun t => ‖x‖ / (1 + t * ‖x‖) - -‖x‖ / (1 - t * ‖x‖)
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun t => Real.log (1 + t * ‖x‖) - Real.log (1 - t * ‖x‖)) (G' t) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    obtain ⟨h1, h2⟩ := hpos t ht
    have h3 : HasDerivAt (fun t : ℝ => t * ‖x‖) ‖x‖ t := by
      simpa using (hasDerivAt_id t).mul_const ‖x‖
    exact ((h3.const_add 1).log h1.ne').sub ((h3.const_sub 1).log h2.ne')
  have hcont : ContinuousOn G' (Icc 0 1) := by
    refine ContinuousOn.sub (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_)
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_)
    · exact (hpos t ht).1.ne'
    · exact (hpos t ht).2.ne'
  have hint : IntegrableOn G' (Icc 0 1) := hcont.integrableOn_Icc
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hcont.intervalIntegrable_of_Icc zero_le_one)
  have hnn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ G' t := fun t ht => by
    obtain ⟨h1, h2⟩ := hpos t ht
    simp only [G', neg_div, sub_neg_eq_add]
    positivity
  have h4 : hlen (fun t => t • x) = ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (G' t) := by
    refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    obtain ⟨h1, h2⟩ := hpos t ht
    have h5 : derivWithin (fun t : ℝ => t • x) (Icc 0 1) t = x := by
      have : HasDerivAt (fun t : ℝ => t • x) ((1 : ℝ) • x) t := (hasDerivAt_id t).smul_const x
      rw [one_smul] at this
      exact this.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
    simp only
    rw [h5, norm_smul, Real.norm_of_nonneg ht.1]
    exact congrArg ENNReal.ofReal (frac_id ‖x‖ h1.ne' h2.ne').symm
  rw [h4, ← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hnn)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, hFTC,
    Real.log_div (by linarith) (by linarith)]
  simp

lemma log_lt_iff {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) :
    Real.log ((1 + s) / (1 - s)) < RR D ↔ s < D.r := by
  have h := D.hr
  have h' := D.hr1
  rw [RR, Real.log_lt_log_iff (div_pos (by linarith) (by linarith))
    (div_pos (by linarith) (by linarith)), div_lt_div_iff₀ (by linarith) (by linarith)]
  constructor <;> intro h1 <;> nlinarith

lemma upper.{u} (i : Fin D.m) {x : E3} (hx : x ∈ ball (0 : E3) D.r) :
    ff.{u} D i x ∈ riemannBall (gM D) (ff D i 0) (RR D) := by
  rw [mem_rball]
  letI := rb.{u} D
  have hx1 := ball_r D hx
  have hc : ContDiff ℝ 1 (fun t : ℝ => t • x) := contDiff_id.smul contDiff_const
  have hcb : ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ ball (0 : E3) 1 := by
    intro t ht
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
    nlinarith [ht.2, norm_nonneg x, mem_ball_zero_iff.1 hx1]
  have h1 : ContMDiffOn (modelWithCornersSelf ℝ ℝ) (𝓡 3) 1 (ff.{u} D i ∘ fun t : ℝ => t • x)
      (Icc 0 1) := fun t ht =>
    (((ff_smooth D i (hcb t ht)).of_le (by simp)).comp t hc.contMDiff.contMDiffAt).contMDiffWithinAt
  refine (Manifold.riemannianEDist_le_pathELength h1 (x := ff D i 0) (y := ff D i x)
    (by simp) (by simp) zero_le_one).trans_lt ?_
  rw [len_ff D i hc.contDiffOn hcb]
  refine (hlen_radial hx1).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (RR_pos D)).2 ?_)
  exact (log_lt_iff D (norm_nonneg x) (mem_ball_zero_iff.1 hx1)).2 (mem_ball_zero_iff.1 hx)

lemma lower.{u} (i : Fin D.m) {y : MM.{u} D} (hy : y ∈ riemannBall (gM D) (ff D i 0) (RR D)) :
    ∃ x ∈ ball (0 : E3) D.r, ff D i x = y := by
  rw [mem_rball] at hy
  letI := rb.{u} D
  obtain ⟨γ, h0, rfl, hγ, hl⟩ := Manifold.exists_lt_of_riemannianEDist_lt hy
  obtain ⟨c, c0, hc, hcb, hcγ⟩ := lift_path D i hγ h0
  have h1 : Manifold.pathELength (𝓡 3) γ 0 1 = hlen c := by
    rw [← len_ff D i hc hcb]
    exact Manifold.pathELength_congr fun t ht => (hcγ t ht).symm
  have hb := mem_ball_zero_iff.1 (hcb 1 (right_mem_Icc.2 zero_le_one))
  refine ⟨c 1, mem_ball_zero_iff.2 ?_, hcγ 1 (right_mem_Icc.2 zero_le_one)⟩
  rw [← log_lt_iff D (norm_nonneg _) hb]
  have h2 := (hlen_lower hc hcb c0).trans_lt (h1 ▸ hl)
  exact (ENNReal.ofReal_lt_ofReal_iff (RR_pos D)).1 h2

lemma round.{u} (i : Fin D.m) : IsRoundBall (gM.{u} D) (ff D i 0) (RR D) := by
  refine ⟨RR_pos D, ?_⟩
  rw [RR_exp]
  refine ⟨ff D i, rfl, fun x hx => (ff_smooth D i (ball_r D hx)).contMDiffWithinAt,
    ⟨fun x hx => upper D i hx, ff_inj D i, fun y hy => ?_⟩, fun x hx v w => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := lower D i hy
    exact ⟨x, hx, rfl⟩
  · have h1 : mfderivWithin (𝓡 3) (𝓡 3) (ff.{u} D i) (ball (0 : E3) D.r) x =
        mfderiv (𝓡 3) (𝓡 3) (ff D i) x := mfderivWithin_of_isOpen isOpen_ball hx
    simp only [h1]
    exact gM_ff D i (ball_r D hx) v w

lemma covered.{u} : CoveredByRoundBalls (gM.{u} D) D.m :=
  ⟨fun i => ff D i 0, fun _ => RR D, fun i => round D i, fun q => by
    obtain ⟨i, x, hx, rfl⟩ := ff_cover D q
    exact ⟨i, upper D i hx⟩⟩

/-! #### volume -/
instance mM.{u} : MeasurableSpace (MM.{u} D) := borel _
instance bM.{u} : BorelSpace (MM.{u} D) := ⟨rfl⟩

/-- hyperbolic volume on the ball, as a measure on `E3` -/
def nu : Measure E3 := volume.withDensity fun x => ENNReal.ofReal (dens x)

/-- determinant of a conformal linear map -/
lemma det_conf {T : E3 →L[ℝ] E3} {a : ℝ} (ha : 0 < a)
    (h : ∀ v w : E3, inner ℝ (T v) (T w) = a ^ 2 * inner ℝ v w) : |T.det| = a ^ 3 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let A : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix b b (T : E3 →ₗ[ℝ] E3)
  have hA : ∀ k i, A k i = T (EuclideanSpace.single i 1) k := fun k i => by
    simp [A, b, LinearMap.toMatrix_apply]
  have h1 : A.transpose * A = a ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    have h5 := h (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    rw [PiLp.inner_apply, EuclideanSpace.inner_single_left] at h5
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, hA, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp only [RCLike.inner_apply, conj_trivial, EuclideanSpace.single_apply, one_mul] at h5
    rw [← h5]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have h2 : T.det = A.det := (LinearMap.det_toMatrix b (T : E3 →ₗ[ℝ] E3)).symm
  have h3 := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one, Fintype.card_fin,
    mul_one] at h3
  have h4 : A.det ^ 2 = (a ^ 3) ^ 2 := by rw [sq, h3]; ring
  rw [h2, (sq_eq_sq_iff_abs_eq_abs _ _).1 h4, abs_of_pos (by positivity)]

/-- hyperbolic volume is invariant -/
lemma act_vol {g : LL ≃ₗ[ℝ] LL} (hg : g ∈ OO) {A : Set E3} (hA : MeasurableSet A)
    (hAb : A ⊆ ball (0 : E3) 1) : nu (act g '' A) = nu A := by
  have hg' := OO.inv_mem hg
  have hinj : InjOn (act g) A := fun x hx y hy hxy => by
    have h2 := congrArg (act g⁻¹) hxy
    rwa [← act_mul hg' hg (hAb hx), ← act_mul hg' hg (hAb hy), inv_mul_cancel,
      act_one (hAb hx), act_one (hAb hy)] at h2
  have hd : ∀ x ∈ A, HasFDerivWithinAt (act g) (fderiv ℝ (act g) x) A x := fun x hx =>
    ((act_contDiffAt hg (hAb hx)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hmeas : MeasurableSet (act g '' A) := measurable_image_of_fderivWithin hA hd hinj
  rw [nu, withDensity_apply _ hmeas, withDensity_apply _ hA,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA hd hinj]
  refine setLIntegral_congr_fun hA fun x hx => ?_
  have hx1 := mem_ball_zero_iff.1 (hAb hx)
  have hy1 := mem_ball_zero_iff.1 (act_mem hg (hAb hx))
  have hs : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have ht : 0 < 1 - ‖act g x‖ ^ 2 := by nlinarith [norm_nonneg (act g x)]
  have h3 : |(fderiv ℝ (act g) x).det| = ((1 - ‖act g x‖ ^ 2) / (1 - ‖x‖ ^ 2)) ^ 3 := by
    refine det_conf (div_pos ht hs) fun v w => ?_
    have h4 := act_isom hg (hAb hx) v w
    have h5 : ∀ a b I J : ℝ, 0 < a → 0 < b → 4 / a ^ 2 * I = 4 / b ^ 2 * J →
        I = (a / b) ^ 2 * J := by
      intro a b I J ha hb h
      field_simp at h ⊢
      linarith
    exact h5 _ _ _ _ ht hs h4
  rw [h3, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold dens
  field_simp

def nuX : Measure XX := nu.comap Subtype.val
lemma nuX_apply (A : Set XX) : nuX A = nu (Subtype.val '' A) :=
  (MeasurableEmbedding.subtype_coe measurableSet_ball).comap_apply _ _

instance : SMulInvariantMeasure D.G XX nuX where
  measure_preimage_smul γ A hA := by
    have hS : MeasurableSet ((fun x : XX => γ • x) ⁻¹' A) := hA.preimage (measurable_const_smul γ)
    rw [nuX_apply, nuX_apply, ← act_vol (D.H.1 γ.2) (measurableSet_ball.subtype_image hS)
      (by rintro _ ⟨x, -, rfl⟩; exact x.2)]
    congr 1
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨γ • x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨γ⁻¹ • x, by simpa using hx, rfl⟩, congrArg Subtype.val (smul_inv_smul γ x)⟩

instance cntG : Countable D.G := by
  have h1 : ∀ n : ℕ, {γ | γ ∈ D.G ∧ ∃ x ∈ closedBall (0 : E3) (1 - 1 / ((n : ℝ) + 1)),
      act γ x ∈ closedBall (0 : E3) (1 - 1 / ((n : ℝ) + 1))}.Countable := fun n =>
    (D.H.2.2.2.2 _ (by have : 0 < 1 / ((n : ℝ) + 1) := by positivity
                       linarith)).countable
  refine ((countable_iUnion h1).mono fun γ hγ => ?_ : (D.G : Set (LL ≃ₗ[ℝ] LL)).Countable).to_subtype
  have h3 := mem_ball_zero_iff.1 (act_mem (D.H.1 hγ) (show (0 : E3) ∈ ball 0 1 by simp))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h3)
  refine mem_iUnion.2 ⟨n, hγ, 0, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_zero]
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    linarith
  · rw [mem_closedBall_zero_iff]; linarith

/-- the pieces covering `M`, upstairs -/
def AA (i : Fin D.m) : Set XX := {x | act (D.h i)⁻¹ x ∈ ball (0 : E3) D.r}
lemma AA_open (i : Fin D.m) : IsOpen (AA D i) :=
  isOpen_ball.preimage (continuousOn_iff_continuous_domRestrict.1
    (act_contDiffOn (OO.inv_mem (D.H.2.1 i))).continuousOn)
lemma AA_inv (i : Fin D.m) (z : XX) : act (D.h i) (act (D.h i)⁻¹ z) = z := by
  rw [← act_mul (D.H.2.1 i) (OO.inv_mem (D.H.2.1 i)) z.2, mul_inv_cancel, act_one z.2]
lemma AA_sep (i : Fin D.m) {x y : XX} (hx : x ∈ AA D i) (hy : y ∈ AA D i) {γ : D.G}
    (h : γ • x = y) : γ = 1 := by
  by_contra h1
  refine D.H.2.2.1 i γ γ.2 (fun h2 => h1 (Subtype.ext h2)) _ hx _ hy ?_
  rw [AA_inv, AA_inv]
  exact congrArg Subtype.val h
lemma AA_cover (x : XX) : ∃ i, ∃ γ : D.G, γ • x ∈ AA D i := by
  obtain ⟨i, γ, hγ, y, hy, h⟩ := D.H.2.2.2.1 x x.2
  have hy1 := ball_r D hy
  refine ⟨i, (⟨γ, hγ⟩ : D.G)⁻¹, ?_⟩
  have h1 : (⟨γ, hγ⟩ : D.G)⁻¹ • x = ⟨act (D.h i) y, act_mem (D.H.2.1 i) hy1⟩ := by
    rw [inv_smul_eq_iff]; exact Subtype.ext h.symm
  rw [h1]
  change act (D.h i)⁻¹ (act (D.h i) y) ∈ ball (0 : E3) D.r
  rwa [AA_inv' D i hy1]

/-- a Borel fundamental domain -/
lemma exFD : ∃ s : Set XX, MeasurableSet s ∧ IsFundamentalDomain D.G s nuX := by
  have hm : MeasurableSet {x : XX | ∃ i, x ∈ AA D i ∧ ∀ j < i, ∀ γ : D.G, γ • x ∉ AA D j} := by
    have h1 : {x : XX | ∃ i, x ∈ AA D i ∧ ∀ j < i, ∀ γ : D.G, γ • x ∉ AA D j} =
        ⋃ i, (AA D i ∩ ⋂ j, ⋂ (_ : j < i), ⋂ γ : D.G, {x : XX | γ • x ∉ AA D j}) := by
      ext x
      simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_iInter]
    rw [h1]
    refine MeasurableSet.iUnion fun i => (AA_open D i).measurableSet.inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun γ => ?_)
    have hc : Continuous fun x : XX => γ • x := continuous_const_smul γ
    have ho : IsOpen ((fun x : XX => γ • x) ⁻¹' AA D j) := (AA_open D j).preimage hc
    exact ho.measurableSet.compl
  refine ⟨_, hm, IsFundamentalDomain.mk' hm.nullMeasurableSet fun x => ?_⟩
  obtain ⟨i, ⟨γ, hγ⟩, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin D.m))
    {i | ∃ γ : D.G, γ • x ∈ AA D i} (AA_cover D x)
  refine ⟨γ, ⟨i, hγ, fun j hj γ' h' => hmin j ⟨γ' * γ, by rwa [mul_smul]⟩ hj⟩, ?_⟩
  rintro γ' ⟨i', h1, h2⟩
  have h3 : (γ * γ'⁻¹) • (γ' • x) = γ • x := by rw [mul_smul, inv_smul_smul]
  have h4 : i' = i := by
    rcases lt_trichotomy i' i with h | h | h
    · exact absurd h (hmin i' ⟨γ', h1⟩)
    · exact h
    · exact absurd (h3 ▸ hγ) (h2 i h (γ * γ'⁻¹))
  subst h4
  exact (mul_inv_eq_one.1 (AA_sep D i' h1 hγ h3)).symm

def muM.{u} : Measure (MM.{u} D) := Measure.map (pr D) (nuX.restrict (exFD D).choose)

/-- the measure of an injectively embedded piece -/
lemma muM_inj.{u} {A : Set XX} (hA : MeasurableSet A) (hinj : InjOn (pr.{u} D) A) :
    muM D (pr.{u} D '' A) = nuX A := by
  haveI : PolishSpace XX := isOpen_ball.polishSpace
  have hT : MeasurableSet (pr.{u} D '' A) :=
    hA.image_of_continuousOn_injOn (pr_lh D).continuous.continuousOn hinj
  have hs := (exFD D).choose_spec
  have hpm := (pr_lh.{u} D).continuous.measurable
  rw [muM, Measure.map_apply hpm hT, Measure.restrict_apply (hpm hT), hs.2.measure_eq_tsum A]
  have h1 : pr.{u} D ⁻¹' (pr D '' A) ∩ (exFD D).choose = ⋃ γ : D.G, (γ • A ∩ (exFD D).choose) := by
    rw [← iUnion_inter]
    congr 1
    ext x
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨a, ha, h⟩
      obtain ⟨γ, hγ, h2⟩ := (pr_eq D).1 h
      exact ⟨⟨γ, hγ⟩, a, ha, Subtype.ext h2⟩
    · rintro ⟨γ, a, ha, rfl⟩
      exact ⟨a, ha, (pr_eq D).2 ⟨γ, γ.2, rfl⟩⟩
  rw [h1, measure_iUnion ?_ fun γ => (hA.const_smul γ).inter hs.1]
  intro γ δ hγδ
  refine Disjoint.mono inter_subset_left inter_subset_left (disjoint_left.2 ?_)
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, h⟩
  have h' : δ • b = γ • a := h
  have h3 : a = b := hinj ha hb ((pr_eq D).2 ⟨(δ⁻¹ * γ : D.G), (δ⁻¹ * γ).2,
    congrArg Subtype.val (show (δ⁻¹ * γ) • a = b by rw [mul_smul, ← h', inv_smul_smul])⟩)
  subst h3
  exact hγδ (IsCancelSMul.right_cancel _ _ _ h'.symm)

lemma muM_vol.{u} : IsRiemannianVolume (gM.{u} D) (muM D) := by
  intro p
  refine Measure.ext fun S hS => ?_
  have hco : (extChartAt (𝓡 3) p).source = (chartAt E3 p).source := extChartAt_source _ p
  have ht : (extChartAt (𝓡 3) p).target = (chartAt E3 p).target := by simp only [mfld_simps]
  have hSt := hS.inter (chartAt E3 p).open_target.measurableSet
  have hm : AEMeasurable (extChartAt (𝓡 3) p) ((muM D).restrict (extChartAt (𝓡 3) p).source) :=
    (continuousOn_extChartAt p).aemeasurable (isOpen_extChartAt_source p).measurableSet
  rw [Measure.map_apply_of_aemeasurable hm hS,
    Measure.restrict_apply' (isOpen_extChartAt_source p).measurableSet]
  have hAm : MeasurableSet ((Subtype.val : XX → E3) ⁻¹' (S ∩ (chartAt E3 p).target)) :=
    hSt.preimage measurable_subtype_coe
  have h1 : (extChartAt (𝓡 3) p) ⁻¹' S ∩ (extChartAt (𝓡 3) p).source =
      pr D '' ((Subtype.val : XX → E3) ⁻¹' (S ∩ (chartAt E3 p).target)) := by
    ext q
    constructor
    · rintro ⟨h2, h3⟩
      rw [hco] at h3
      have h4 := (chartAt E3 p).map_source h3
      refine ⟨⟨_, chart_target D p h4⟩, ⟨by simpa only [mfld_simps] using h2, h4⟩, ?_⟩
      rw [← pE_of D (chart_target D p h4), ← chart_symm D p h4]
      exact (chartAt E3 p).left_inv h3
    · rintro ⟨x, ⟨h2, h3⟩, rfl⟩
      have h4 : pr D x = (chartAt E3 p).symm x := by rw [chart_symm D p h3, pE_of D x.2]
      rw [h4, hco]
      refine ⟨?_, (chartAt E3 p).map_target h3⟩
      simp only [mem_preimage, mfld_simps]
      rw [(chartAt E3 p).right_inv h3]
      exact h2
  have hinj : InjOn (pr.{u} D) ((Subtype.val : XX → E3) ⁻¹' (S ∩ (chartAt E3 p).target)) := by
    rintro x ⟨-, hx⟩ y ⟨-, hy⟩ h
    refine Subtype.ext ((chartAt E3 p).symm.injOn hx hy ?_)
    rw [chart_symm D p hx, chart_symm D p hy, pE_of D x.2, pE_of D y.2]
    exact h
  rw [h1, muM_inj D hAm hinj, nuX_apply, Subtype.image_preimage_coe,
    inter_eq_self_of_subset_right (inter_subset_right.trans (chart_target D p)), nu,
    withDensity_apply _ hSt, withDensity_apply _ hS, Measure.restrict_restrict hS, ht]
  refine setLIntegral_congr_fun hSt fun z hz => ?_
  rw [volDens D p (ht ▸ hz.2)]

lemma muM_ge.{u} : ∫⁻ x in ball (0 : E3) D.r, ENNReal.ofReal (dens x) ≤ muM.{u} D univ := by
  obtain ⟨i, -⟩ := AA_cover D ⟨0, by simp⟩
  have hinj : InjOn (pr.{u} D) (AA D i) := by
    intro x hx y hy h
    obtain ⟨γ, hγ, h1⟩ := (pr_eq D).1 h
    have h2 : (⟨γ, hγ⟩ : D.G) • x = y := Subtype.ext h1
    rw [AA_sep D i hx hy h2, one_smul] at h2
    exact h2
  have h1 : (Subtype.val : XX → E3) '' AA D i = act (D.h i) '' ball (0 : E3) D.r := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨_, hx, AA_inv D i x⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨_, act_mem (D.H.2.1 i) (ball_r D hy)⟩,
        show act (D.h i)⁻¹ (act (D.h i) y) ∈ _ by rwa [AA_inv' D i (ball_r D hy)], rfl⟩
  refine le_trans (le_of_eq ?_) (measure_mono (subset_univ (pr.{u} D '' AA D i)))
  rw [muM_inj D (AA_open D i).measurableSet hinj, nuX_apply, h1,
    act_vol (D.H.2.1 i) measurableSet_ball (fun x hx => ball_r D hx), nu,
    withDensity_apply _ measurableSet_ball]

/-- the assembled closed hyperbolic manifold -/
lemma final.{u} (V : ℝ)
    (hV : ∀ (M : Type u) [TopologicalSpace M] [T3Space M] [SecondCountableTopology M]
        [ConnectedSpace M] [CompactSpace M] [ChartedSpace (OMA.S_mo_382812.E 3) M]
        [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
        (g : OMA.S_mo_382812.SmoothMetric (n := 3) (M := M)) (μ : Measure M),
        OMA.S_mo_382812.IsRiemannianVolume g μ → OMA.S_mo_382812.CoveredByRoundBalls g D.m →
          μ univ ≤ ENNReal.ofReal V) :
    ∫⁻ x in ball (0 : E3) D.r, ENNReal.ofReal (dens x) ≤ ENNReal.ofReal V :=
  (muM_ge.{u} D).trans (hV (MM.{u} D) (gM D) (muM D) (muM_vol D) (covered D))

theorem partCD.{u} (m : ℕ) (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (G h) (H : ArithB m r G h)
    (V : ℝ)
    (hV : ∀ (M : Type u) [TopologicalSpace M] [T3Space M] [SecondCountableTopology M]
        [ConnectedSpace M] [CompactSpace M] [ChartedSpace (OMA.S_mo_382812.E 3) M]
        [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
        (g : OMA.S_mo_382812.SmoothMetric (n := 3) (M := M)) (μ : Measure M),
        OMA.S_mo_382812.IsRiemannianVolume g μ → OMA.S_mo_382812.CoveredByRoundBalls g m →
          μ univ ≤ ENNReal.ofReal V) :
    ∫⁻ x in ball (0 : E3) r, ENNReal.ofReal (dens x) ≤ ENNReal.ofReal V :=
  final ⟨m, r, hr, hr1, G, h, H⟩ V hV

end PartC
/-- Part D' -/
theorem vol_unbounded (V : ℝ) : ∃ r₀ < 1, ∀ r, r₀ ≤ r → r < 1 →
    ENNReal.ofReal V < ∫⁻ x in ball (0 : E3) r, ENNReal.ofReal (dens x) := by
  set k := (volume (ball (0 : E3) 1)).toReal with hk
  have hkpos : 0 < k :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hvol : ∀ s : ℝ, 0 ≤ s → volume (ball (0 : E3) s) = ENNReal.ofReal (s ^ 3 * k) := by
    intro s hs
    rw [Measure.addHaar_ball volume (0 : E3) hs, ENNReal.ofReal_mul (by positivity), hk,
      ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    simp
  have hA : 0 < |V| + 1 := by positivity
  refine ⟨1 - min (1 / 4) (k / (16 * (|V| + 1))), ?_, fun r hr hr1 => ?_⟩
  · have : 0 < min (1 / 4) (k / (16 * (|V| + 1))) := lt_min (by norm_num) (by positivity)
    linarith
  obtain ⟨u, rfl⟩ : ∃ u, r = 1 - u := ⟨1 - r, by ring⟩
  have hu0 : 0 < u := by linarith
  have hu1 : u ≤ 1 / 4 := by linarith [min_le_left (1 / 4 : ℝ) (k / (16 * (|V| + 1)))]
  have hu2 : u ≤ k / (16 * (|V| + 1)) := by
    linarith [min_le_right (1 / 4 : ℝ) (k / (16 * (|V| + 1)))]
  have hs : 0 ≤ (1 - 2 * u) ^ 3 * k := mul_nonneg (pow_nonneg (by linarith) 3) hkpos.le
  have hS : volume (ball (0 : E3) (1 - u) \ ball 0 (1 - 2 * u))
      = ENNReal.ofReal (((1 - u) ^ 3 - (1 - 2 * u) ^ 3) * k) := by
    rw [measure_diff (ball_subset_ball (by linarith)) measurableSet_ball.nullMeasurableSet
      measure_ball_lt_top.ne, hvol _ (by linarith), hvol _ (by linarith),
      ← ENNReal.ofReal_sub _ hs, sub_mul]
  have e1 : u / 2 ≤ (1 - u) ^ 3 - (1 - 2 * u) ^ 3 := by
    nlinarith [mul_nonneg hu0.le (sub_nonneg.2 hu1), pow_pos hu0 3]
  have e2 : u * (16 * (|V| + 1)) ≤ k := (le_div_iff₀ (by positivity)).1 hu2
  have e3 : |V| + 1 ≤ (1 / (2 * u)) ^ 3 * (u / 2 * k) := by
    have : (1 / (2 * u)) ^ 3 * (u / 2 * k) = k / (16 * u ^ 2) := by field_simp; ring
    rw [this, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hA.le hu0.le) (show (0 : ℝ) ≤ 1 - u by linarith)]
  have key : V < (1 / (2 * u)) ^ 3 * (((1 - u) ^ 3 - (1 - 2 * u) ^ 3) * k) := by
    have : (1 / (2 * u)) ^ 3 * (u / 2 * k)
        ≤ (1 / (2 * u)) ^ 3 * (((1 - u) ^ 3 - (1 - 2 * u) ^ 3) * k) := by gcongr
    linarith [le_abs_self V]
  calc ENNReal.ofReal V
      < ENNReal.ofReal ((1 / (2 * u)) ^ 3 * (((1 - u) ^ 3 - (1 - 2 * u) ^ 3) * k)) :=
        (ENNReal.ofReal_lt_ofReal_iff (by
          have : 0 < (1 - u) ^ 3 - (1 - 2 * u) ^ 3 := by linarith
          positivity)).2 key
    _ = ENNReal.ofReal ((1 / (2 * u)) ^ 3) *
          volume (ball (0 : E3) (1 - u) \ ball 0 (1 - 2 * u)) := by
        rw [hS, ENNReal.ofReal_mul (by positivity)]
    _ = ∫⁻ _ in ball (0 : E3) (1 - u) \ ball 0 (1 - 2 * u),
          ENNReal.ofReal ((1 / (2 * u)) ^ 3) := by rw [setLIntegral_const]
    _ ≤ ∫⁻ x in ball (0 : E3) (1 - u) \ ball 0 (1 - 2 * u), ENNReal.ofReal (dens x) := by
        refine setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) fun x hx => ?_
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ 3)
        have h1 : ‖x‖ < 1 - u := by simpa using hx.1
        have h2 : 1 - 2 * u ≤ ‖x‖ := by simpa using hx.2
        have h3 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
        rw [div_le_div_iff₀ (by positivity) h3]
        nlinarith [norm_nonneg x]
    _ ≤ _ := lintegral_mono_set diff_subset


end
end M382

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_382812.main) := by
  rintro ⟨V, hV⟩
  obtain ⟨m, hm⟩ := M382.partA
  obtain ⟨r₀, hr₀, hvol⟩ := M382.vol_unbounded (V 3 m)
  -- choose c large enough that the corresponding r is ≥ r₀
  set r₁ := max r₀ (1 / 2) with hr₁
  have h1 : r₁ < 1 := max_lt hr₀ (by norm_num)
  have h0 : 0 < r₁ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  obtain ⟨c, hc, hc1, G, h, H⟩ := hm ((1 + r₁ ^ 2) / (1 - r₁ ^ 2))
  set r := Real.sqrt ((c - 1) / (c + 1)) with hrdef
  have hq : 0 < (c - 1) / (c + 1) := div_pos (by linarith) (by linarith)
  have hr2 : r ^ 2 = (c - 1) / (c + 1) := Real.sq_sqrt hq.le
  have hrpos : 0 < r := Real.sqrt_pos.2 hq
  have hrlt : r < 1 := by
    have : r ^ 2 < 1 := by rw [hr2, div_lt_one (by linarith)]; linarith
    nlinarith
  have hrr : r₁ ≤ r := by
    have h2 : 0 < 1 - r₁ ^ 2 := by nlinarith
    have h3 : 1 + r₁ ^ 2 ≤ c * (1 - r₁ ^ 2) := by rwa [ge_iff_le, div_le_iff₀ h2] at hc
    have : r₁ ^ 2 ≤ r ^ 2 := by rw [hr2, le_div_iff₀ (by linarith)]; nlinarith
    exact abs_le_of_sq_le_sq' this hrpos.le |>.2
  have hcr : (1 + r ^ 2) / (1 - r ^ 2) = c := by
    rw [hr2]; have : c + 1 ≠ 0 := by linarith
    field_simp; ring
  have HB := M382.partB_transfer m r hrpos hrlt G h (by rw [hcr]; exact H)
  refine absurd (M382.partCD m r hrpos hrlt G h HB (V 3 m) ?_)
    (not_le.2 (hvol r ((le_max_left _ _).trans hrr) hrlt))
  intro M _ _ _ _ _ _ _ _ _ g μ h1 h2
  exact hV 3 m le_rfl M g μ h1 h2
