import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H2_R1
import Mathlib

/-
Dimension 16, at most five anticommuting complex structures: a cyclic family of infinitesimal
rotations of a Clifford curvature tensor is zero. The cases are m = 0, m = 1, a quaternionic
triple (m = 2 is completed to a triple), and 3 <= m with 3 m < 16.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H2_R1_H2.CC

open scoped BigOperators
open Module

variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {m : ℕ}

/-- Anticommuting skew complex structures for a positive form. -/
structure Cl (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (J : Fin m → V →ₗ[ℝ] V) : Prop where
  sym : ∀ u v, B u v = B v u
  pos : ∀ u, u ≠ 0 → 0 < B u u
  sk : ∀ s u v, B (J s u) v = -B u (J s v)
  sq : ∀ s v, J s (J s v) = -v
  an : ∀ s t, s ≠ t → ∀ v, J s (J t v) = -J t (J s v)

/-- Linear combination of the structures. -/
def C (J : Fin m → V →ₗ[ℝ] V) (a : Fin m → ℝ) : V →ₗ[ℝ] V := ∑ s, a s • J s

lemma C_apply (J : Fin m → V →ₗ[ℝ] V) (a : Fin m → ℝ) (v : V) :
    C J a v = ∑ s, a s • J s v := by
  simp [C, LinearMap.sum_apply]

lemma ex {ι : Type} [Fintype ι] (f : ι → V →ₗ[ℝ] ℝ) (h : Fintype.card ι < finrank ℝ V) :
    ∃ y : V, y ≠ 0 ∧ ∀ i, f i y = 0 := by
  have hk := LinearMap.ker_ne_bot_of_finrank_lt (f := LinearMap.pi f) (by simpa using h)
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 hk
  exact ⟨u, hu0, fun i => congrFun (LinearMap.mem_ker.1 hu) i⟩

variable {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {J : Fin m → V →ₗ[ℝ] V}

lemma Cl.cc (h : Cl B J) (a b : Fin m → ℝ) (v : V) :
    C J a (C J b v) + C J b (C J a v) = (-2 * ∑ s, a s * b s) • v := by
  simp only [C_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm (f := fun s t => (b s * a t) • J t (J s v)), ← Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_eq_single s]
  · rw [h.sq, mul_comm (b s), ← add_smul, smul_neg, ← neg_smul]
    congr 1; ring
  · intro t _ hts
    rw [h.an t s hts, mul_comm (b t), smul_neg, add_neg_cancel]
  · simp

lemma Cl.C0 (h : Cl B J) {a : Fin m → ℝ} {v : V} (hv : v ≠ 0) (e : C J a v = 0) : ∀ s, a s = 0 := by
  have := h.cc a a v
  rw [e, map_zero, add_zero] at this
  have h1 := (smul_eq_zero.1 this.symm).resolve_right hv
  have h2 : ∑ s, a s * a s = 0 := by linarith
  intro s
  exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (a i)).1 h2
    s (Finset.mem_univ s))

lemma Cl.nd (h : Cl B J) {v : V} (e : ∀ x, B x v = 0) : v = 0 := by
  by_contra hv
  exact (h.pos v hv).ne' (e v)

lemma BC (a : Fin m → ℝ) (x v : V) : B x (C J a v) = ∑ s, a s * B x (J s v) := by
  simp [C_apply, map_sum]

lemma Cl.sw (h : Cl B J) (s : Fin m) (u v : V) : B u (J s v) = -B v (J s u) := by
  rw [h.sym, h.sk]

lemma Cl.w0 (h : Cl B J) (s : Fin m) (u : V) : B u (J s u) = 0 := by
  linarith [h.sw s u u]

/-- Values on the frame of x. -/
lemma Cl.wJ (h : Cl B J) (s t : Fin m) (x : V) :
    B x (J s (J t x)) = if s = t then -B x x else 0 := by
  split_ifs with e
  · rw [e, h.sq, map_neg]
  · have h1 : B x (J s (J t x)) = -B x (J t (J s x)) := by rw [h.an s t e, map_neg]
    have h2 : B x (J s (J t x)) = B x (J t (J s x)) := by
      have a1 := h.sk s x (J t x)
      have a2 := h.sk t x (J s x)
      have a3 := h.sym (J s x) (J t x)
      linarith
    linarith

lemma Cl.small (h : Cl B J) (hn : 2 * m < finrank ℝ V) (a : Fin m → ℝ) (x1 x2 : V)
    (H : ∀ z y, (∀ t, B x1 (J t y) = 0) → (∀ t, B x2 (J t y) = 0) →
      ∑ t, a t * B z (J t y) = 0) : ∀ t, a t = 0 := by
  obtain ⟨y, hy, h0⟩ := ex (ι := Fin m ⊕ Fin m)
    (Sum.elim (fun t => (B x1).comp (J t)) (fun t => (B x2).comp (J t)))
    (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  refine h.C0 hy (h.nd fun z => ?_)
  rw [BC]
  exact H z y (fun t => h0 (Sum.inl t)) (fun t => h0 (Sum.inr t))

/-- A functional that vanishes on the complement of the frame of x. -/
lemma Cl.val (h : Cl B J) (g : V →ₗ[ℝ] ℝ) (x : V)
    (H : ∀ y, (∀ t, B x (J t y) = 0) → g y = 0) (y : V) :
    B x x * g y + ∑ t, B x (J t y) * g (J t x) = 0 := by
  have := H (B x x • y + ∑ t, B x (J t y) • J t x) (fun r => by
    simp only [map_add, map_smul, map_sum, h.wJ, smul_eq_mul]
    simp
    ring)
  simpa only [map_add, map_smul, map_sum, smul_eq_mul] using this

lemma Cl.der1 (h : Cl B J) (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (H : ∀ x y, (∀ t, B x (J t y) = 0) → g x y = 0) (x z y : V) (hy : ∀ t, B x (J t y) = 0) :
    B x x * g z y + ∑ t, B z (J t y) * g x (J t x) = 0 := by
  have P := fun x y => h.val (g x) x (H x) y
  have h1 := P (x + z) y
  have h2 := P (x + (-1 : ℝ) • z) y
  have h3 := P (x + (2 : ℝ) • z) y
  have h4 := P (x + (-2 : ℝ) • z) y
  have h0 := H x y hy
  have key : 8 * (∑ t, B (x + z) (J t y) * g (x + z) (J t (x + z)) -
      ∑ t, B (x + (-1 : ℝ) • z) (J t y) * g (x + (-1 : ℝ) • z) (J t (x + (-1 : ℝ) • z))) -
      (∑ t, B (x + (2 : ℝ) • z) (J t y) * g (x + (2 : ℝ) • z) (J t (x + (2 : ℝ) • z)) -
      ∑ t, B (x + (-2 : ℝ) • z) (J t y) * g (x + (-2 : ℝ) • z) (J t (x + (-2 : ℝ) • z))) =
      12 * ∑ t, B z (J t y) * g x (J t x) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hy t]
    ring
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h0]
    at h1 h2 h3 h4 key
  linear_combination (8 * (h1 - h2) - (h3 - h4) - key) / 12

lemma Cl.der2 (h : Cl B J) (k : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (H : ∀ x y, (∀ t, B x (J t y) = 0) → k x x y = 0) (x z y : V) (hy : ∀ t, B x (J t y) = 0) :
    B x x * (k z x y + k x z y) + ∑ t, B z (J t y) * k x x (J t x) = 0 := by
  have P := fun x y => h.val (k x x) x (H x) y
  have h1 := P (x + z) y
  have h2 := P (x + (-1 : ℝ) • z) y
  have h3 := P (x + (2 : ℝ) • z) y
  have h4 := P (x + (-2 : ℝ) • z) y
  have h0 := H x y hy
  have key : 8 * (∑ t, B (x + z) (J t y) * k (x + z) (x + z) (J t (x + z)) -
      ∑ t, B (x + (-1 : ℝ) • z) (J t y) *
        k (x + (-1 : ℝ) • z) (x + (-1 : ℝ) • z) (J t (x + (-1 : ℝ) • z))) -
      (∑ t, B (x + (2 : ℝ) • z) (J t y) *
        k (x + (2 : ℝ) • z) (x + (2 : ℝ) • z) (J t (x + (2 : ℝ) • z)) -
      ∑ t, B (x + (-2 : ℝ) • z) (J t y) *
        k (x + (-2 : ℝ) • z) (x + (-2 : ℝ) • z) (J t (x + (-2 : ℝ) • z))) =
      12 * ∑ t, B z (J t y) * k x x (J t x) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hy t]
    ring
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h0]
    at h1 h2 h3 h4 key
  linear_combination (8 * (h1 - h2) - (h3 - h4) - key) / 12

/-- The data of a cyclic family. -/
structure Cy (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (J : Fin m → V →ₗ[ℝ] V)
    (k : Fin m → V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop where
  ks : ∀ s x u v, k s x u v = -k s x v u
  kJ : ∀ s x u v, k s x u (J s v) = k s x (J s u) v
  bi : ∀ x y u, ∑ s, (2 * (k s u x y * B x (J s y)) + k s x y x * B u (J s y) +
    B y (J s x) * k s x u y + k s y u x * B x (J s y) + B u (J s x) * k s y x y) = 0

variable {k : Fin m → V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}

lemma Cy.stA (c : Cy B J k) (h : Cl B J) (hn : 3 * m < finrank ℝ V) (x y : V)
    (hy : ∀ t, B x (J t y) = 0) (s : Fin m) : k s x x y = 0 := by
  have main : ∀ s, k s x y x = 0 := by
    obtain ⟨a, ha⟩ : ∃ a : Fin m → ℝ, a = fun s => k s x y x := ⟨_, rfl⟩
    obtain ⟨z, hz, h0⟩ := ex (ι := Fin m ⊕ Fin m ⊕ Fin m)
      (Sum.elim (fun t => (B x).comp (J t)) (Sum.elim (fun t => (k t x).flip x)
        (fun t => ((B x).comp (J t)).comp (C J a))))
      (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    have z1 : ∀ t, B x (J t z) = 0 := fun t => h0 (Sum.inl t)
    have z2 : ∀ t, k t x z x = 0 := fun t => h0 (Sum.inr (Sum.inl t))
    have z3 : ∀ t, B x (J t (C J a z)) = 0 := fun t => h0 (Sum.inr (Sum.inr t))
    have e : ∀ y, (∀ t, B x (J t y) = 0) → ∑ s, k s x y x * B (C J a z) (J s y) = 0 := by
      intro y hy
      rw [← c.bi x y (C J a z)]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hy s, h.sw s y x, hy s, h.sw s _ x, z3 s]
      ring
    have e1 := e y hy
    have e2 := e z z1
    have e3 := e (y + z) (fun t => by simp only [map_add, hy t, z1 t, add_zero])
    have e4 : B (C J a z) (C J a z) = 0 := by
      rw [BC]
      have : ∑ s, a s * B (C J a z) (J s z) =
          ∑ s, k s x (y + z) x * B (C J a z) (J s (y + z)) - ∑ s, k s x y x * B (C J a z) (J s y) -
          ∑ s, k s x z x * B (C J a z) (J s z) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [map_add, LinearMap.add_apply, z2 s, ha]
        ring
      rw [this, e1, e2, e3]; ring
    have e5 : C J a z = 0 := by
      by_contra hc
      exact (h.pos _ hc).ne' e4
    have := h.C0 hz e5
    simpa [ha] using this
  rw [c.ks, main s, neg_zero]

/-- The linear connection coefficients. -/
lemma Cy.exb (c : Cy B J k) (h : Cl B J) (hn : 3 * m < finrank ℝ V) :
    ∃ b : Fin m → Fin m → V →ₗ[ℝ] ℝ, (∀ s, b s s = 0) ∧
      ∀ s x y, k s x x y = ∑ t, b s t x * B x (J t y) := by
  obtain ⟨β, hβ⟩ : ∃ β : Fin m → Fin m → V → ℝ, ∀ s t x, β s t x = -(k s x x (J t x) / B x x) :=
    ⟨fun s t x => -(k s x x (J t x) / B x x), fun _ _ _ => rfl⟩
  have b0 : ∀ s t, β s t 0 = 0 := fun s t => by rw [hβ]; simp
  have bx : ∀ s t x, β s t x * B x x = -k s x x (J t x) := by
    intro s t x
    by_cases hx : x = 0
    · simp [hx]
    · rw [hβ]; field_simp [(h.pos x hx).ne']
  have P : ∀ s x z y, (∀ t, B x (J t y) = 0) →
      k s z x y + k s x z y = ∑ t, β s t x * B z (J t y) := by
    intro s x z y hy
    by_cases hx : x = 0
    · simp [hx, b0]
    refine mul_left_cancel₀ (h.pos x hx).ne' ?_
    have := h.der2 (k s) (fun x y hy => c.stA h hn x y hy s) x z y hy
    rw [eq_neg_of_add_eq_zero_left this, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    linear_combination (-B z (J t y)) * bx s t x
  have ad : ∀ s t x z, β s t (x + z) = β s t x + β s t z := by
    intro s t x z
    have := h.small (by omega) (fun t => β s t (x + z) - β s t x - β s t z) x z (by
      intro v y h1 h2
      have e1 := P s x v y h1
      have e2 := P s z v y h2
      have e3 := P s (x + z) v y (fun t => by
        simp only [map_add, LinearMap.add_apply, h1 t, h2 t, add_zero])
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [← e1, ← e2, ← e3]
      simp only [map_add, LinearMap.add_apply]
      ring) t
    linarith
  have sm : ∀ s t (r : ℝ) x, β s t (r • x) = r * β s t x := by
    intro s t r x
    have := h.small (by omega) (fun t => β s t (r • x) - r * β s t x) x x (by
      intro v y h1 h2
      have e1 := P s x v y h1
      have e3 := P s (r • x) v y (fun t => by
        simp only [map_smul, LinearMap.smul_apply, h1 t, smul_zero])
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      rw [← e1, ← e3]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring) t
    linarith
  refine ⟨fun s t => { toFun := β s t, map_add' := ad s t, map_smul' := sm s t }, ?_, ?_⟩
  · intro s
    ext x
    change β s s x = 0
    have := c.kJ s x x x
    have h2 := c.ks s x (J s x) x
    rw [hβ, show k s x x (J s x) = 0 by linarith]
    simp
  · intro s x y
    change _ = ∑ t, β s t x * B x (J t y)
    by_cases hx : x = 0
    · simp [hx]
    refine mul_left_cancel₀ (h.pos x hx).ne' ?_
    have := h.val (k s x x) x (fun y hy => c.stA h hn x y hy s) y
    rw [eq_neg_of_add_eq_zero_left this, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    linear_combination (-B x (J t y)) * bx s t x

lemma mk3 (F : V → V → V → ℝ) (a1 : ∀ x y u v, F (x + y) u v = F x u v + F y u v)
    (a2 : ∀ x u y v, F x (u + y) v = F x u v + F x y v)
    (a3 : ∀ x u v y, F x u (v + y) = F x u v + F x u y)
    (s1 : ∀ (r : ℝ) x u v, F (r • x) u v = r * F x u v)
    (s2 : ∀ (r : ℝ) x u v, F x (r • u) v = r * F x u v)
    (s3 : ∀ (r : ℝ) x u v, F x u (r • v) = r * F x u v) :
    ∃ G : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ, ∀ x u v, G x u v = F x u v :=
  ⟨LinearMap.mk₂ ℝ (fun x u => { toFun := F x u, map_add' := a3 x u, map_smul' := fun r v => s3 r x u v })
    (fun x y u => by ext v; exact a1 x y u v) (fun r x u => by ext v; exact s1 r x u v)
    (fun x u y => by ext v; exact a2 x u y v) (fun r x u => by ext v; exact s2 r x u v),
    fun _ _ _ => rfl⟩

/-- A totally skew family that is orthogonal to the structures is zero. -/
lemma Cl.tot (h : Cl B J) (hn : 2 * m < finrank ℝ V) (G : Fin m → V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (g1 : ∀ s x u v, G s x u v = -G s u x v)
    (o : ∀ u x y, ∑ s, B x (J s y) * G s u x y = 0) (s : Fin m) (u x v : V) : G s u x v = 0 := by
  have i1 : ∀ s u x z, (∀ t, B x (J t z) = 0) → G s u x z = 0 := by
    intro s u x z hz
    by_cases hx : x = 0
    · simp [hx]
    have e1 := o u x (J s x)
    have e2 := o u x z
    have e3 := o u x (J s x + z)
    have : ∑ t, B x (J t (J s x)) * G t u x z = 0 := by
      have e4 : ∑ t, B x (J t (J s x)) * G t u x z =
          ∑ t, B x (J t (J s x + z)) * G t u x (J s x + z) -
          ∑ t, B x (J t (J s x)) * G t u x (J s x) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [map_add, hz t]
        ring
      rw [e4, e1, e3, sub_zero]
    simp only [h.wJ, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    exact (mul_eq_zero.1 this).resolve_left (neg_ne_zero.2 (h.pos x hx).ne')
  by_cases hx : x = 0
  · simp [hx]
  have i2 := h.small hn (fun t => G s u x (J t x)) x u (by
    intro z y h1 h2
    have := h.der1 (G s u) (fun x y hy => i1 s u x y hy) x z y h1
    rw [g1 s u z y, i1 s z u y h2, neg_zero, mul_zero, zero_add] at this
    rw [← this]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  have i3 := h.val (G s u x) x (fun y hy => i1 s u x y hy) v
  simp only [i2, mul_zero, Finset.sum_const_zero, add_zero] at i3
  exact (mul_eq_zero.1 i3).resolve_left (h.pos x hx).ne'

/-- The rotation form is determined by the symmetric part of the coefficients. -/
lemma Cy.form (c : Cy B J k) (h : Cl B J) (hn : 2 * m < finrank ℝ V)
    {b : Fin m → Fin m → V →ₗ[ℝ] ℝ} (hb : ∀ s x y, k s x x y = ∑ t, b s t x * B x (J t y))
    (s : Fin m) (x u v : V) :
    4 * k s x u v = ∑ t, (4 * (b s t x * B u (J t v)) - (b s t x + b t s x) * B u (J t v) -
      (b s t u + b t s u) * B v (J t x) - (b s t v + b t s v) * B x (J t u)) := by
  have hT : ∀ s, ∃ T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ, ∀ x u v,
      T x u v = k s x u v - ∑ t, b s t x * B u (J t v) := by
    intro s
    refine mk3 _ ?_ ?_ ?_ ?_ ?_ ?_
    iterate 3 (intros; simp only [map_add, LinearMap.add_apply, add_mul, mul_add,
      Finset.sum_add_distrib]; ring)
    iterate 3 (intros; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_sub,
      Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring)
  choose T hT using hT
  have t1 : ∀ s x u v, T s x u v = -T s x v u := by
    intro s x u v
    rw [hT, hT, c.ks, neg_sub, sub_eq_add_neg, ← Finset.sum_neg_distrib, add_comm, sub_eq_add_neg]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by rw [h.sw t u v]; ring
  have t2 : ∀ s x v, T s x x v = 0 := by
    intro s x v
    rw [hT, hb, sub_self]
  have t3 : ∀ s x u v, T s x u v = -T s u x v := by
    intro s x u v
    have := t2 s (x + u) v
    simp only [map_add, LinearMap.add_apply, t2] at this
    linarith
  have hG : ∀ s, ∃ G : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ, ∀ x u v,
      G x u v = 4 * T s x u v + ∑ t, ((b s t x + b t s x) * B u (J t v) +
        (b s t u + b t s u) * B v (J t x) + (b s t v + b t s v) * B x (J t u)) := by
    intro s
    refine mk3 _ ?_ ?_ ?_ ?_ ?_ ?_
    iterate 3 (intros; simp only [map_add, LinearMap.add_apply, add_mul, mul_add,
      Finset.sum_add_distrib]; ring)
    iterate 3 (intros; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_add,
      Finset.mul_sum]; congr 1; · ring
               exact Finset.sum_congr rfl fun _ _ => by ring)
  choose G hG using hG
  have G0 := h.tot hn G (by
    intro s x u v
    rw [hG, hG, t3 s x u v, neg_add, ← Finset.sum_neg_distrib]
    congr 1
    · ring
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [h.sw t u v, h.sw t x u, h.sw t x v]; ring) (by
    intro u x y
    have hk : ∀ s x u v, k s x u v = T s x u v + ∑ t, b s t x * B u (J t v) := fun s x u v => by
      rw [hT]; ring
    have e := c.bi x y u
    have sw := Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))
      (t := (Finset.univ : Finset (Fin m)))
      (f := fun s t => b s t u * B x (J t y) * B x (J s y) + b s t x * B u (J t y) * B y (J s x) * (-1) * (-1)
        - b s t x * B y (J t x) * B u (J s y) + b s t x * B u (J s y) * B y (J t x)
        + b s t y * B x (J t y) * B u (J s x))
    have e2 : ∀ s, 2 * (k s u x y * B x (J s y)) + k s x y x * B u (J s y) +
        B y (J s x) * k s x u y + k s y u x * B x (J s y) + B u (J s x) * k s y x y =
        4 * (B x (J s y) * T s u x y) + ∑ t, (2 * (b s t u * B x (J t y) * B x (J s y)) +
          b s t x * B y (J t x) * B u (J s y) + b s t x * B u (J t y) * B y (J s x) +
          b s t y * B u (J t x) * B x (J s y) + b s t y * B x (J t y) * B u (J s x)) := by
      intro s
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      have q1 : T s x y x = 0 := by rw [t1, t2, neg_zero]
      have q2 : T s y x y = 0 := by rw [t1, t2, neg_zero]
      have q3 : T s x u y = -T s u x y := t3 s x u y
      have q4 : T s y u x = T s u x y := by rw [t3, t1, neg_neg]
      rw [hk s u, hk s x y x, hk s x u y, hk s y u x, hk s y x y, q1, q2, q3, q4, h.sw s y x]
      ring
    simp only [e2, Finset.sum_add_distrib] at e
    have r1 := Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))
      (t := (Finset.univ : Finset (Fin m)))
      (f := fun s t => b s t u * B x (J t y) * B x (J s y))
    have r2 := Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))
      (t := (Finset.univ : Finset (Fin m)))
      (f := fun s t => b s t x * B y (J t x) * B u (J s y))
    have r3 := Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))
      (t := (Finset.univ : Finset (Fin m)))
      (f := fun s t => b s t y * B x (J t y) * B u (J s x))
    have e5 : ∀ s, B x (J s y) * G s u x y = 4 * (B x (J s y) * T s u x y) +
        ∑ t, (b s t u * B x (J t y) * B x (J s y) + b t s u * B x (J s y) * B x (J t y) +
          b s t x * B u (J t y) * B y (J s x) + b t s x * B y (J s x) * B u (J t y) +
          b s t y * B u (J t x) * B x (J s y) + b t s y * B x (J s y) * B u (J t x)) := by
      intro s
      rw [hG, mul_add, Finset.mul_sum]
      congr 1
      · ring
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [h.sw t y u, h.sw s y x]
      ring
    simp only [e5, Finset.sum_add_distrib, ← Finset.mul_sum] at e ⊢
    linarith) s x u v
  rw [hG, hT] at G0
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at G0 ⊢
  linarith

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H2_R1_H2.CC


namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H2_R1_H2.CC

open scoped BigOperators
open Module

variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {m : ℕ}
variable {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {J : Fin m → V →ₗ[ℝ] V}

/-- Four or more structures: a second frame relation is impossible. -/
lemma Cl.four (h : Cl B J) (hn : 2 * m < finrank ℝ V) (hm : 4 ≤ m) (s : Fin m)
    (σ : Fin m → V →ₗ[ℝ] ℝ) (a b : Fin m → ℝ)
    (R : ∀ u, (∀ t, σ t u = 0) → C J b u = C J a (J s u)) : ∀ t, a t = 0 := by
  obtain ⟨e, he, e0⟩ := ex (V := Fin m → ℝ) (ι := Fin 3)
    ![LinearMap.proj s, ∑ t, a t • LinearMap.proj t, ∑ t, b t • LinearMap.proj t]
    (by simp only [Fintype.card_fin, finrank_fin_fun]; omega)
  have e1 : e s = 0 := e0 0
  have e2 : ∑ t, a t * e t = 0 := by simpa [LinearMap.sum_apply] using e0 1
  have e3 : ∑ t, b t * e t = 0 := by simpa [LinearMap.sum_apply] using e0 2
  obtain ⟨u, hu, u0⟩ := ex (ι := Fin m ⊕ Fin m)
    (Sum.elim σ (fun t => (σ t).comp (C J e)))
    (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  have r1 := R u (fun t => u0 (Sum.inl t))
  have r2 := R (C J e u) (fun t => u0 (Sum.inr t))
  have c1 : J s (C J e u) = -C J e (J s u) := by
    simp only [C_apply, map_sum, map_smul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hst : s = t
    · rw [← hst, e1]; simp
    · rw [h.an s t hst, smul_neg]
  have c2 := h.cc b e u
  have c3 := h.cc a e (J s u)
  rw [e3, mul_zero, zero_smul] at c2
  rw [e2, mul_zero, zero_smul] at c3
  rw [c1, map_neg, eq_neg_of_add_eq_zero_left c2, r1, eq_neg_of_add_eq_zero_left c3, neg_neg] at r2
  have c4 : C J e (C J a (J s u)) = 0 := by
    have h2 : (2 : ℝ) • C J e (C J a (J s u)) = 0 := by
      rw [two_smul]; nth_rewrite 1 [← r2]; exact neg_add_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have c5 : C J a (J s u) = 0 := by
    by_contra hc
    exact he (funext (h.C0 hc c4))
  have c6 : J s u ≠ 0 := fun hc => hu (by
    have := h.sq s u
    rw [hc, map_zero] at this
    exact neg_eq_zero.1 this.symm)
  exact h.C0 c6 c5

/-- Three structures that are not a quaternionic triple. -/
lemma three {J : Fin 3 → V →ₗ[ℝ] V} (h : Cl B J) {s p q : Fin 3} (hsp : s ≠ p) (hpq : p ≠ q)
    (hsq : s ≠ q) (n1 : ∃ x, J p (J q x) ≠ J s x) (n2 : ∃ x, J p (J q x) ≠ -J s x)
    (σ : Fin 3 → V →ₗ[ℝ] ℝ) (hσ : σ s = 0) (a b : Fin 3 → ℝ) (ha : a s = 0) (hb : b s = 0)
    (R : ∀ u, (∀ t, σ t u = 0) → C J b u = C J a (J s u)) : ∀ t, a t = 0 := by
  have hu : ∀ s p q : Fin 3, s ≠ p → p ≠ q → s ≠ q → (Finset.univ : Finset (Fin 3)) = {s, p, q} := by
    decide
  have hS : ∀ {M : Type} [AddCommMonoid M] (f : Fin 3 → M), ∑ t, f t = f s + (f p + f q) :=
    fun f => by
      rw [hu s p q hsp hpq hsq, Finset.sum_insert (by simp [hsp, hsq]),
        Finset.sum_insert (by simp [hpq]), Finset.sum_singleton]
  have hA : ∀ {P : Fin 3 → Prop}, P s → P p → P q → ∀ t, P t := by
    intro P h1 h2 h3 t
    have := Finset.mem_univ t
    rw [hu s p q hsp hpq hsq] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl <;> assumption
  have WW : ∀ x, J p (J q (J s (J p (J q (J s x))))) = x := by
    intro x
    rw [h.an s p hsp, h.an s q hsq]
    simp only [map_neg, neg_neg, h.sq]
    rw [h.an q p hpq.symm]
    simp only [map_neg, neg_neg, h.sq]
  -- an eigenvector gives a relation
  have key : ∀ (ε : ℝ) (v : V), v ≠ 0 → J p (J q (J s v)) = ε • v → ε * ε = 1 →
      b p + ε * a q = 0 ∧ b q - ε * a p = 0 := by
    intro ε v hv hW hε
    obtain ⟨c, hc, c0⟩ := ex (V := Fin 3 → ℝ) (ι := Fin 2)
      ![∑ i, (![σ p v, σ p (J p v), σ p (J q v)] i) • LinearMap.proj i,
        ∑ i, (![σ q v, σ q (J p v), σ q (J q v)] i) • LinearMap.proj i]
      (by simp only [Fintype.card_fin, finrank_fin_fun]; omega)
    have c1 := c0 0
    have c2 := c0 1
    simp [Fin.sum_univ_three] at c1 c2
    obtain ⟨y, hy⟩ : ∃ y, y = c 0 • v + c 1 • J p v + c 2 • J q v := ⟨_, rfl⟩
    have y0 : y ≠ 0 := by
      intro hy0
      have e1 : B v (J p v) = 0 := h.w0 p v
      have e2 : B v (J q v) = 0 := h.w0 q v
      have e3 : B (J p v) (J q v) = 0 := by rw [h.sk, h.wJ, if_neg hpq, neg_zero]
      have e4 : B (J p v) v = 0 := by rw [h.sym, e1]
      have e5 : B (J q v) v = 0 := by rw [h.sym, e2]
      have e6 : B (J q v) (J p v) = 0 := by rw [h.sym, e3]
      have e7 : B (J p v) (J p v) = B v v := by rw [h.sk, h.sq, map_neg, neg_neg]
      have e8 : B (J q v) (J q v) = B v v := by rw [h.sk, h.sq, map_neg, neg_neg]
      have hp := (h.pos v hv).ne'
      apply hc
      rw [hy] at hy0
      have f0 := congrArg (B v) hy0
      have f1 := congrArg (B (J p v)) hy0
      have f2 := congrArg (B (J q v)) hy0
      simp only [map_add, map_smul, map_zero, smul_eq_mul, e1, e2, e3, e4, e5, e6, e7, e8, mul_zero,
        add_zero, zero_add] at f0 f1 f2
      funext i
      fin_cases i
      · exact (mul_eq_zero.1 f0).resolve_right hp
      · exact (mul_eq_zero.1 f1).resolve_right hp
      · exact (mul_eq_zero.1 f2).resolve_right hp
    have yW : J p (J q (J s y)) = ε • y := by
      have w1 : J p (J q (J s (J p v))) = ε • J p v := by
        rw [h.an s p hsp, map_neg, h.an q p hpq.symm, neg_neg, hW, map_smul]
      have w2 : J p (J q (J s (J q v))) = ε • J q v := by
        rw [h.an s q hsq, map_neg, map_neg, h.an p q hpq, neg_neg, hW, map_smul]
      rw [hy]
      simp only [map_add, map_smul, hW, w1, w2]
      module
    have yr := R y (hA (by rw [hσ]; rfl)
      (by rw [hy]; simp only [map_add, map_smul, smul_eq_mul]; linarith)
      (by rw [hy]; simp only [map_add, map_smul, smul_eq_mul]; linarith))
    have g1 : J q (J s y) = -(ε • J p y) := by
      have := congrArg (J p) yW
      rw [h.sq, map_smul] at this
      rw [← this, neg_neg]
    have g2 : J p (J s y) = ε • J q y := by
      have h3 := yW
      rw [h.an p q hpq] at h3
      have := congrArg (J q) h3
      rw [map_neg, h.sq, neg_neg, map_smul] at this
      exact this
    have g3 : C J (fun t => if t = p then b p + ε * a q else if t = q then b q - ε * a p else 0) y
        = 0 := by
      rw [C_apply, hS]
      simp only [if_neg hsp, if_neg hsq, if_neg hpq.symm, if_true]
      rw [C_apply, C_apply, hS, hS, ha, hb, g1, g2] at yr
      have yr' : b p • J p y + b q • J q y = a p • ε • J q y + a q • -(ε • J p y) := by
        simpa using yr
      have : (0 : ℝ) • J s y + ((b p + ε * a q) • J p y + (b q - ε * a p) • J q y) =
          (b p • J p y + b q • J q y) - (a p • ε • J q y + a q • -(ε • J p y)) := by module
      rw [this, yr', sub_self]
    have g4 := h.C0 y0 g3
    have g5 := g4 p
    have g6 := g4 q
    simp only [if_true, if_neg hpq.symm] at g5 g6
    exact ⟨g5, g6⟩
  have k1 : b p + 1 * a q = 0 ∧ b q - 1 * a p = 0 := by
    by_contra hc
    obtain ⟨x, hx⟩ := n1
    refine hc (key 1 (J s x + J p (J q (J s (J s x)))) ?_ ?_ (by norm_num))
    · intro h0
      apply hx
      rw [h.sq, map_neg, map_neg] at h0
      exact (add_neg_eq_zero.1 h0).symm
    · simp only [map_add, WW, one_smul]
      rw [add_comm]
  have k2 : b p + (-1) * a q = 0 ∧ b q - (-1) * a p = 0 := by
    by_contra hc
    obtain ⟨x, hx⟩ := n2
    refine hc (key (-1) (J s x - J p (J q (J s (J s x)))) ?_ ?_ (by norm_num))
    · intro h0
      apply hx
      rw [h.sq, map_neg, map_neg, sub_neg_eq_add] at h0
      exact eq_neg_of_add_eq_zero_right h0
    · simp only [map_sub, WW]
      module
  exact hA ha (by linarith [k1.2, k2.2]) (by linarith [k1.1, k2.1])

variable {k : Fin m → V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}

/-- The derived Jacobi operators vanish. -/
theorem Cy.jac (c : Cy B J k) (h : Cl B J) (hn : 3 * m < finrank ℝ V) (hm : 3 ≤ m)
    (hq : m = 3 → ∀ s p q : Fin m, s ≠ p → p ≠ q → s ≠ q →
      (∃ x, J p (J q x) ≠ J s x) ∧ (∃ x, J p (J q x) ≠ -J s x)) (x y : V) :
    ∑ s, k s x x y * B x (J s y) = 0 := by
  obtain ⟨b, b0, hb⟩ := c.exb h hn
  have S0 : ∀ s t, b s t + b t s = 0 := by
    intro s
    obtain ⟨σ, hσ⟩ : ∃ σ : Fin m → V →ₗ[ℝ] ℝ, ∀ t, σ t = b s t + b t s := ⟨_, fun _ => rfl⟩
    have σs : σ s = 0 := by rw [hσ, b0, add_zero]
    have H : ∀ u x z, ∑ t, (σ t u * B (J s z) (J t x) + σ t (J s z) * B x (J t u)) =
        ∑ t, (σ t (J s u) * B z (J t x) + σ t z * B x (J t (J s u))) := by
      intro u x z
      have e1 := c.form h (by omega) hb s x u (J s z)
      have e2 := c.form h (by omega) hb s x (J s u) z
      rw [c.kJ, e2, ← sub_eq_zero, ← Finset.sum_sub_distrib] at e1
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← e1]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [hσ, LinearMap.add_apply]
      by_cases hst : s = t
      · subst hst
        rw [b0]
        simp only [LinearMap.zero_apply]
        ring
      · rw [h.sk s u, h.an s t hst, map_neg]
        ring
    have R1 : ∀ z u, (∀ t, σ t u = 0) → (∀ t, σ t (J s u) = 0) →
        C J (fun t => σ t (J s z)) u = C J (fun t => σ t z) (J s u) := by
      intro z u h1 h2
      rw [← sub_eq_zero]
      refine h.nd fun x => ?_
      rw [map_sub, BC, BC, sub_eq_zero]
      have := H u x z
      simpa only [h1, h2, zero_mul, zero_add] using this
    have R2 : ∀ z, (∀ t, σ t z = 0) → ∀ t, σ t (J s z) = 0 := by
      intro z hz
      obtain ⟨u, hu, u0⟩ := ex (ι := Fin m ⊕ Fin m)
        (Sum.elim σ (fun t => (σ t).comp (J s)))
        (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
      have := R1 z u (fun t => u0 (Sum.inl t)) (fun t => u0 (Sum.inr t))
      refine h.C0 hu (this.trans ?_)
      rw [C_apply]
      simp [hz]
    have R3 : ∀ z u, (∀ t, σ t u = 0) →
        C J (fun t => σ t (J s z)) u = C J (fun t => σ t z) (J s u) :=
      fun z u hu => R1 z u hu (R2 u hu)
    have fin : ∀ z t, σ t z = 0 := by
      intro z
      rcases Nat.lt_or_ge m 4 with hm4 | hm4
      · obtain rfl : m = 3 := by omega
        obtain ⟨p, q, hsp, hpq, hsq⟩ : ∃ p q : Fin 3, s ≠ p ∧ p ≠ q ∧ s ≠ q := by
          have : ∀ s : Fin 3, ∃ p q : Fin 3, s ≠ p ∧ p ≠ q ∧ s ≠ q := by decide
          exact this s
        obtain ⟨n1, n2⟩ := hq rfl s p q hsp hpq hsq
        exact three h hsp hpq hsq n1 n2 σ σs _ _ (by rw [σs]; rfl) (by rw [σs]; rfl) (R3 z)
      · exact h.four (by omega) hm4 s σ _ _ (R3 z)
    intro t
    ext z
    rw [← hσ]
    exact fin z t
  have e1 : ∑ s, k s x x y * B x (J s y) =
      ∑ s, ∑ t, b s t x * B x (J t y) * B x (J s y) := by
    simp only [hb, Finset.sum_mul]
  have e2 : ∑ s, ∑ t, b s t x * B x (J t y) * B x (J s y) =
      ∑ s, ∑ t, b t s x * B x (J t y) * B x (J s y) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have e3 : ∑ s, ∑ t, b s t x * B x (J t y) * B x (J s y) +
      ∑ s, ∑ t, b t s x * B x (J t y) * B x (J s y) = 0 := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => ?_
    have := LinearMap.congr_fun (S0 s t) x
    simp only [LinearMap.add_apply, LinearMap.zero_apply] at this
    linear_combination (B x (J t y) * B x (J s y)) * this
  linarith

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H2_R1_H2.CC

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H2_R1_H2.CC

open scoped BigOperators
open Matrix

variable {n : ℕ}

/-- The rotated structure K = J A - A J as a form, for a skew trilinear form of the A's. -/
def Ka (J : Matrix (Fin n) (Fin n) ℝ)
    (α : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ) (x u v : Fin n → ℝ) : ℝ :=
  -(α x (J *ᵥ u) v + α x u (J *ᵥ v))

/-- The derivative form for one structure. -/
def Dv (J : Matrix (Fin n) (Fin n) ℝ)
    (α : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ) (x p q r b : Fin n → ℝ) : ℝ :=
  Ka J α x p b * (q ⬝ᵥ J *ᵥ r) + (p ⬝ᵥ J *ᵥ b) * Ka J α x q r -
      (Ka J α x q b * (p ⬝ᵥ J *ᵥ r) + (q ⬝ᵥ J *ᵥ b) * Ka J α x p r) -
      2 * (Ka J α x p q * (r ⬝ᵥ J *ᵥ b) + (p ⬝ᵥ J *ᵥ q) * Ka J α x r b)

lemma form (A : Fin n → Matrix (Fin n) (Fin n) ℝ) :
    ∃ α : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ,
      ∀ x u v, α x u v = ∑ l, x l * (u ⬝ᵥ A l *ᵥ v) := by
  refine ⟨∑ l, (LinearMap.proj l : (Fin n → ℝ) →ₗ[ℝ] ℝ).smulRight (Matrix.toBilin' (A l)),
    fun x u v => ?_⟩
  simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun l _ => congrArg _ (Matrix.toBilin'_apply' (A l) u v)

variable (J : Matrix (Fin n) (Fin n) ℝ)
    (α : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ)

lemma dv1 (x y p q r b : Fin n → ℝ) :
    Dv J α (x + y) p q r b = Dv J α x p q r b + Dv J α y p q r b := by
  simp only [Dv, Ka, map_add, LinearMap.add_apply]; ring
lemma dv2 (x p y q r b : Fin n → ℝ) :
    Dv J α x (p + y) q r b = Dv J α x p q r b + Dv J α x y q r b := by
  simp only [Dv, Ka, map_add, LinearMap.add_apply, Matrix.mulVec_add, dotProduct_add,
    add_dotProduct]; ring
lemma dv3 (x p q y r b : Fin n → ℝ) :
    Dv J α x p (q + y) r b = Dv J α x p q r b + Dv J α x p y r b := by
  simp only [Dv, Ka, map_add, LinearMap.add_apply, Matrix.mulVec_add, dotProduct_add,
    add_dotProduct]; ring
lemma dv4 (x p q r y b : Fin n → ℝ) :
    Dv J α x p q (r + y) b = Dv J α x p q r b + Dv J α x p q y b := by
  simp only [Dv, Ka, map_add, LinearMap.add_apply, Matrix.mulVec_add, dotProduct_add,
    add_dotProduct]; ring
lemma dv5 (x p q r b y : Fin n → ℝ) :
    Dv J α x p q r (b + y) = Dv J α x p q r b + Dv J α x p q r y := by
  simp only [Dv, Ka, map_add, LinearMap.add_apply, Matrix.mulVec_add, dotProduct_add,
    add_dotProduct]; ring
lemma ds1 (t : ℝ) (x p q r b : Fin n → ℝ) : Dv J α (t • x) p q r b = t * Dv J α x p q r b := by
  simp only [Dv, Ka, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
lemma ds2 (t : ℝ) (x p q r b : Fin n → ℝ) : Dv J α x (t • p) q r b = t * Dv J α x p q r b := by
  simp only [Dv, Ka, map_smul, LinearMap.smul_apply, smul_eq_mul, Matrix.mulVec_smul,
    dotProduct_smul, smul_dotProduct]; ring
lemma ds3 (t : ℝ) (x p q r b : Fin n → ℝ) : Dv J α x p (t • q) r b = t * Dv J α x p q r b := by
  simp only [Dv, Ka, map_smul, LinearMap.smul_apply, smul_eq_mul, Matrix.mulVec_smul,
    dotProduct_smul, smul_dotProduct]; ring
lemma ds4 (t : ℝ) (x p q r b : Fin n → ℝ) : Dv J α x p q (t • r) b = t * Dv J α x p q r b := by
  simp only [Dv, Ka, map_smul, LinearMap.smul_apply, smul_eq_mul, Matrix.mulVec_smul,
    dotProduct_smul, smul_dotProduct]; ring
lemma ds5 (t : ℝ) (x p q r b : Fin n → ℝ) : Dv J α x p q r (t • b) = t * Dv J α x p q r b := by
  simp only [Dv, Ka, map_smul, LinearMap.smul_apply, smul_eq_mul, Matrix.mulVec_smul,
    dotProduct_smul, smul_dotProduct]; ring

variable {J α}

lemma sd {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = -A) (u v : Fin n → ℝ) :
    u ⬝ᵥ A *ᵥ v = -(v ⬝ᵥ A *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, Matrix.neg_mulVec,
    neg_dotProduct, dotProduct_comm]

lemma dbasis (hJ : J.transpose = -J) {A : Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hα : ∀ x u v, α x u v = ∑ l, x l * (u ⬝ᵥ A l *ᵥ v)) (q i j k l : Fin n) :
    Dv J α (Pi.single q 1) (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) (Pi.single l 1) =
      (J * A q - A q * J) i l * J j k + J i l * (J * A q - A q * J) j k -
        ((J * A q - A q * J) j l * J i k + J j l * (J * A q - A q * J) i k) -
        2 * ((J * A q - A q * J) i j * J k l + J i j * (J * A q - A q * J) k l) := by
  have h1 : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n),
      (Pi.single i 1 : Fin n → ℝ) ⬝ᵥ M *ᵥ Pi.single j 1 = M i j := fun M i j => by simp
  have h2 : ∀ (u v : Fin n → ℝ), α (Pi.single q 1) u v = u ⬝ᵥ A q *ᵥ v := fun u v => by
    rw [hα]; simp [Pi.single_apply]
  have h3 : ∀ i j : Fin n, Ka J α (Pi.single q 1) (Pi.single i 1) (Pi.single j 1) =
      (J * A q - A q * J) i j := by
    intro i j
    rw [Ka, h2, h2, Matrix.sub_apply, ← h1 (J * A q), ← h1 (A q * J), ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, sd hJ (Pi.single i 1), dotProduct_comm (A q *ᵥ _)]
    ring
  simp only [Dv, h1, h3]

lemma d_a (hJ : ∀ u v, u ⬝ᵥ J *ᵥ v = -(v ⬝ᵥ J *ᵥ u)) (sk : ∀ z u v, α z u v = -α z v u)
    (x p q r b : Fin n → ℝ) : Dv J α x p q r b + Dv J α x q p r b = 0 := by
  have k : ∀ x u v, Ka J α x u v = -Ka J α x v u := fun x u v => by
    simp only [Ka]; linarith [sk x (J *ᵥ u) v, sk x u (J *ᵥ v)]
  simp only [Dv]
  rw [k x q p, hJ q p]; ring
lemma d_s (hJ : ∀ u v, u ⬝ᵥ J *ᵥ v = -(v ⬝ᵥ J *ᵥ u)) (sk : ∀ z u v, α z u v = -α z v u)
    (x p q r b : Fin n → ℝ) : Dv J α x p q r b - Dv J α x r b p q = 0 := by
  have k : ∀ x u v, Ka J α x u v = -Ka J α x v u := fun x u v => by
    simp only [Ka]; linarith [sk x (J *ᵥ u) v, sk x u (J *ᵥ v)]
  simp only [Dv]
  rw [k x r q, hJ r q, k x b p, hJ b p, k x b q, hJ b q, k x r p, hJ r p]; ring
lemma d_b (hJ : ∀ u v, u ⬝ᵥ J *ᵥ v = -(v ⬝ᵥ J *ᵥ u)) (sk : ∀ z u v, α z u v = -α z v u)
    (x p q r b : Fin n → ℝ) :
    Dv J α x p q r b + Dv J α x q r p b + Dv J α x r p q b = 0 := by
  have k : ∀ x u v, Ka J α x u v = -Ka J α x v u := fun x u v => by
    simp only [Ka]; linarith [sk x (J *ᵥ u) v, sk x u (J *ᵥ v)]
  simp only [Dv]
  rw [k x r q, hJ r q, k x q p, hJ q p, k x r p, hJ r p]; ring
lemma d_t (hJ : ∀ u v, u ⬝ᵥ J *ᵥ v = -(v ⬝ᵥ J *ᵥ u)) (sk : ∀ z u v, α z u v = -α z v u)
    (x y : Fin n → ℝ) : Dv J α x y x x y = 6 * (Ka J α x y x * (y ⬝ᵥ J *ᵥ x)) := by
  have k : ∀ x u v, Ka J α x u v = -Ka J α x v u := fun x u v => by
    simp only [Ka]; linarith [sk x (J *ᵥ u) v, sk x u (J *ᵥ v)]
  have k0 : ∀ x u, Ka J α x u u = 0 := fun x u => by linarith [k x u u]
  have w0 : ∀ u, u ⬝ᵥ J *ᵥ u = 0 := fun u => by linarith [hJ u u]
  simp only [Dv, k0, w0]
  rw [k x x y, hJ x y]; ring

/-- A five-linear form with the symmetries of a covariant derivative of a curvature tensor
vanishes when its derived Jacobi operators vanish. -/
lemma polar {V : Type} [AddCommGroup V] {G : V → V → V → V → V → ℝ}
    (a1 : ∀ x y p q r b, G (x + y) p q r b = G x p q r b + G y p q r b)
    (a2 : ∀ x p y q r b, G x (p + y) q r b = G x p q r b + G x y q r b)
    (a3 : ∀ x p q y r b, G x p (q + y) r b = G x p q r b + G x p y r b)
    (a4 : ∀ x p q r y b, G x p q (r + y) b = G x p q r b + G x p q y b)
    (a5 : ∀ x p q r b y, G x p q r (b + y) = G x p q r b + G x p q r y)
    (a : ∀ x p q r b, G x p q r b + G x q p r b = 0)
    (s : ∀ x p q r b, G x p q r b - G x r b p q = 0)
    (b1 : ∀ x p q r b, G x p q r b + G x q r p b + G x r p q b = 0)
    (b2 : ∀ x p q r b, G x p q r b + G p q x r b + G q x p r b = 0)
    (T : ∀ x y, G x y x x y = 0) (e0 e1 e2 e3 e4 : V) : G e0 e1 e2 e3 e4 = 0 := by
  have t2 : ∀ x p b, G x p x x b = 0 := by
    intro x p b
    have h := T x (p + b)
    simp only [a2, a5] at h
    linarith [T x p, T x b, s x b x x p, a x x p b x, a x x p x b, s x x p b x, a x b x x p,
      s x x p x b, a x p x b x, s x p x b x]
  have t3 : ∀ y w x1 x2 x3, G x1 y x2 x3 w + G x1 y x3 x2 w + G x2 y x1 x3 w + G x2 y x3 x1 w +
      G x3 y x1 x2 w + G x3 y x2 x1 w = 0 := by
    intro y w x1 x2 x3
    have h1 := t2 (x1 + x2 + x3) y w
    have h2 := t2 (x1 + x2) y w
    have h3 := t2 (x1 + x3) y w
    have h4 := t2 (x2 + x3) y w
    simp only [a1, a3, a4] at h1 h2 h3 h4
    linarith [t2 x1 y w, t2 x2 y w, t2 x3 y w]
  linear_combination (1/3) * a e0 e1 e2 e3 e4 +
    (1/3) * s e0 e1 e2 e3 e4 +
    (1/6) * b1 e0 e1 e2 e3 e4 +
    (1/12) * b2 e0 e1 e2 e3 e4 +
    (1/6) * s e0 e1 e2 e4 e3 +
    (-1/12) * b2 e0 e1 e2 e4 e3 +
    (-1/12) * a e0 e1 e3 e2 e4 +
    (1/12) * s e0 e1 e3 e2 e4 +
    (-1/12) * b1 e0 e1 e3 e2 e4 +
    (1/12) * s e0 e1 e4 e2 e3 +
    (-1/12) * b2 e0 e3 e1 e2 e4 +
    (1/12) * b2 e0 e3 e2 e1 e4 +
    (1/6) * a e0 e3 e4 e1 e2 +
    (1/6) * b2 e0 e3 e4 e1 e2 +
    (-1/12) * a e0 e3 e4 e2 e1 +
    (1/6) * s e0 e3 e4 e2 e1 +
    (-1/12) * b2 e0 e3 e4 e2 e1 +
    (1/12) * s e0 e4 e3 e2 e1 +
    (1/12) * s e1 e0 e3 e2 e4 +
    (1/12) * b2 e1 e2 e3 e0 e4 +
    (-1/12) * a e2 e0 e1 e3 e4 +
    (1/12) * a e2 e0 e1 e4 e3 +
    (-1/12) * a e2 e1 e3 e0 e4 +
    (1/12) * s e2 e1 e4 e0 e3 +
    (-1/6) * a e3 e0 e4 e1 e2 +
    (1/6) * s e3 e0 e4 e1 e2 +
    (1/12) * a e3 e0 e4 e2 e1 +
    (1/12) * s e3 e2 e1 e0 e4 +
    (1/12) * a e4 e0 e1 e2 e3 +
    (-1/12) * b1 e4 e0 e1 e2 e3 +
    (1/12) * s e4 e0 e3 e2 e1 +
    (1/6) * s e4 e1 e2 e0 e3 +
    (-1/12) * t3 e1 e3 e0 e2 e4 +
    (1/12) * t3 e1 e4 e0 e2 e3 +
    (1/12) * t3 e2 e3 e0 e1 e4 +
    (-1/12) * t3 e2 e4 e0 e1 e3

lemma lin0 {f : (Fin n → ℝ) →ₗ[ℝ] ℝ} (h : ∀ i, f (Pi.single i 1) = 0) (x : Fin n → ℝ) :
    f x = 0 := by
  have : f = 0 := LinearMap.pi_ext' fun i => by
    ext
    simpa using h i
  rw [this, LinearMap.zero_apply]

lemma lin1 {f : (Fin n → ℝ) → ℝ} (ha : ∀ x y, f (x + y) = f x + f y)
    (hs : ∀ (r : ℝ) x, f (r • x) = r * f x) (h : ∀ i, f (Pi.single i 1) = 0) (x : Fin n → ℝ) :
    f x = 0 :=
  lin0 (f := { toFun := f, map_add' := ha, map_smul' := hs }) h x

lemma ext5 {F : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (a1 : ∀ x y p q r b, F (x + y) p q r b = F x p q r b + F y p q r b)
    (a2 : ∀ x p y q r b, F x (p + y) q r b = F x p q r b + F x y q r b)
    (a3 : ∀ x p q y r b, F x p (q + y) r b = F x p q r b + F x p y r b)
    (a4 : ∀ x p q r y b, F x p q (r + y) b = F x p q r b + F x p q y b)
    (a5 : ∀ x p q r b y, F x p q r (b + y) = F x p q r b + F x p q r y)
    (s1 : ∀ (t : ℝ) x p q r b, F (t • x) p q r b = t * F x p q r b)
    (s2 : ∀ (t : ℝ) x p q r b, F x (t • p) q r b = t * F x p q r b)
    (s3 : ∀ (t : ℝ) x p q r b, F x p (t • q) r b = t * F x p q r b)
    (s4 : ∀ (t : ℝ) x p q r b, F x p q (t • r) b = t * F x p q r b)
    (s5 : ∀ (t : ℝ) x p q r b, F x p q r (t • b) = t * F x p q r b)
    (h : ∀ l i j k w, F (Pi.single l 1) (Pi.single i 1) (Pi.single j 1) (Pi.single k 1)
      (Pi.single w 1) = 0) (x p q r b : Fin n → ℝ) : F x p q r b = 0 :=
  lin1 (f := fun x => F x p q r b) (fun _ _ => a1 _ _ _ _ _ _) (fun _ _ => s1 _ _ _ _ _ _)
    (fun l => lin1 (f := fun p => F _ p q r b) (fun _ _ => a2 _ _ _ _ _ _)
      (fun _ _ => s2 _ _ _ _ _ _)
      (fun i => lin1 (f := fun q => F _ _ q r b) (fun _ _ => a3 _ _ _ _ _ _)
        (fun _ _ => s3 _ _ _ _ _ _)
        (fun j => lin1 (f := fun r => F _ _ _ r b) (fun _ _ => a4 _ _ _ _ _ _)
          (fun _ _ => s4 _ _ _ _ _ _)
          (fun k => lin1 (f := fun b => F _ _ _ _ b) (fun _ _ => a5 _ _ _ _ _ _)
            (fun _ _ => s5 _ _ _ _ _ _) (fun w => h l i j k w) b) r) q) p) x


/-- The matrix form of the theorem. -/
theorem fin_main {m : ℕ} (hn : 3 * m < n) {c : Fin m → ℝ}
    {J : Fin m → Matrix (Fin n) (Fin n) ℝ}
    {A : Fin n → Matrix (Fin n) (Fin n) ℝ} {D : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ}
    (hm : 3 ≤ m)
    (hJ1 : ∀ s, (J s).transpose = -J s) (hJ2 : ∀ s, J s * J s = -1)
    (hJ3 : ∀ s t, s ≠ t → J s * J t = -(J t * J s))
    (hq : m = 3 → ∀ s t r, s ≠ t → t ≠ r → s ≠ r → J s * J t ≠ J r ∧ J s * J t ≠ -J r)
    (hA : ∀ q, (A q).transpose = -A q)
    (hD : ∀ q i j k l, D q i j k l =
        ∑ s, c s * ((J s * A q - A q * J s) i l * J s j k + J s i l * (J s * A q - A q * J s) j k -
          ((J s * A q - A q * J s) j l * J s i k + J s j l * (J s * A q - A q * J s) i k) -
          2 * ((J s * A q - A q * J s) i j * J s k l + J s i j * (J s * A q - A q * J s) k l)))
    (hB : ∀ q i j k l, D q i j k l + D i j q k l + D j q i k l = 0) :
    ∀ q i j k l, D q i j k l = 0 := by
  obtain ⟨α, hα⟩ := form A
  have sk : ∀ z u v, α z u v = -α z v u := fun z u v => by
    rw [hα, hα, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [sd (hA l) u v]; ring
  have w := fun s => sd (hJ1 s)
  have dG : ∀ q i j k l, ∑ s, c s * Dv (J s) α (Pi.single q 1) (Pi.single i 1) (Pi.single j 1)
      (Pi.single k 1) (Pi.single l 1) = D q i j k l := by
    intro q i j k l
    rw [hD]
    exact Finset.sum_congr rfl fun s _ => by rw [dbasis (hJ1 s) hα]
  have B5 : ∀ x p q r b, ∑ s, c s * Dv (J s) α x p q r b + ∑ s, c s * Dv (J s) α p q x r b +
      ∑ s, c s * Dv (J s) α q x p r b = 0 := by
    refine ext5 (F := fun x p q r b => ∑ s, c s * Dv (J s) α x p q r b +
      ∑ s, c s * Dv (J s) α p q x r b + ∑ s, c s * Dv (J s) α q x p r b)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    iterate 5 (intros; simp only [dv1, dv2, dv3, dv4, dv5, mul_add, Finset.sum_add_distrib]; ring)
    iterate 5 (intros; simp only [ds1, ds2, ds3, ds4, ds5, mul_left_comm (c _), ← Finset.mul_sum]
               ring)
    intro l i j k b
    rw [dG, dG, dG]
    exact hB l i j k b
  obtain ⟨β, hβ⟩ : ∃ β : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ, ∀ u v, β u v = u ⬝ᵥ v :=
    ⟨Matrix.toBilin' 1, fun u v => by rw [Matrix.toBilin'_apply', Matrix.one_mulVec]⟩
  have sq : ∀ s v, J s *ᵥ (J s *ᵥ v) = -v := fun s v => by
    rw [Matrix.mulVec_mulVec, hJ2, Matrix.neg_mulVec, Matrix.one_mulVec]
  have hC : Cl β (fun s => (J s).mulVecLin) := by
    refine ⟨fun u v => ?_, fun u hu => ?_, fun s u v => ?_, fun s v => ?_, fun s t hst v => ?_⟩
    · rw [hβ, hβ, dotProduct_comm]
    · rw [hβ]
      exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i))
        fun h => hu (dotProduct_self_eq_zero.1 h.symm)
    · rw [hβ, hβ, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, dotProduct_comm]
      exact w s v u
    · exact sq s v
    · simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hJ3 s t hst, Matrix.neg_mulVec]
  have hk : ∀ s, ∃ k : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ,
      ∀ x u v, k x u v = c s * Ka (J s) α x u v := by
    intro s
    refine mk3 _ ?_ ?_ ?_ ?_ ?_ ?_
    iterate 3 (intros; simp only [Ka, map_add, LinearMap.add_apply, Matrix.mulVec_add]; ring)
    iterate 3 (intros; simp only [Ka, map_smul, LinearMap.smul_apply, Matrix.mulVec_smul,
                 smul_eq_mul]; ring)
  choose k hk using hk
  have ka : ∀ s x u v, Ka (J s) α x u v = -Ka (J s) α x v u := fun s x u v => by
    simp only [Ka]; linarith [sk x (J s *ᵥ u) v, sk x u (J s *ᵥ v)]
  have k0 : ∀ s x u, Ka (J s) α x u u = 0 := fun s x u => by linarith [ka s x u u]
  have w0 : ∀ s u, u ⬝ᵥ J s *ᵥ u = 0 := fun s u => by linarith [w s u u]
  have hY : Cy β (fun s => (J s).mulVecLin) k := by
    refine ⟨fun s x u v => ?_, fun s x u v => ?_, fun x y u => ?_⟩
    · rw [hk, hk, ka]; ring
    · simp only [hk, Ka, Matrix.mulVecLin_apply, sq, map_neg, LinearMap.neg_apply]
      ring
    · have := B5 u x y y x
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at this
      refine (mul_eq_zero.1 (?_ : (3 : ℝ) * _ = 0)).resolve_left (by norm_num)
      rw [← this, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [hk, hβ, Matrix.mulVecLin_apply, Dv, k0, w0]
      rw [w s y x, w s y u, ka s u y x, ka s x y u, ka s y y x]
      ring
  have hfr : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
  have hnm : 3 * m < Module.finrank ℝ (Fin n → ℝ) := by rwa [hfr]
  intro q i j r l
  rw [← dG]
  refine polar (G := fun x p q r b => ∑ s, c s * Dv (J s) α x p q r b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    _ _ _ _ _
  iterate 5 (intros; simp only [dv1, dv2, dv3, dv4, dv5, mul_add, Finset.sum_add_distrib])
  · intro x p q r b
    simp only [← Finset.sum_add_distrib, ← mul_add, d_a (w _) sk, mul_zero, Finset.sum_const_zero]
  · intro x p q r b
    simp only [← Finset.sum_sub_distrib, ← mul_sub, d_s (w _) sk, mul_zero, Finset.sum_const_zero]
  · intro x p q r b
    simp only [← Finset.sum_add_distrib, ← mul_add, d_b (w _) sk, mul_zero, Finset.sum_const_zero]
  · exact B5
  · intro x y
    simp only [d_t (w _) sk]
    have := hY.jac hC hnm hm (by
      intro h3 s p q hsp hpq hsq
      obtain ⟨n1, n2⟩ := hq h3 p q s hpq hsq.symm hsp.symm
      constructor
      · by_contra hc
        push Not at hc
        refine n1 (Matrix.toLin'.injective (LinearMap.ext fun x => ?_))
        rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
        exact hc x
      · by_contra hc
        push Not at hc
        refine n2 (Matrix.toLin'.injective (LinearMap.ext fun x => ?_))
        rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, Matrix.neg_mulVec]
        exact hc x) x y
    simp only [hk, hβ, Matrix.mulVecLin_apply] at this
    have e : ∑ s, c s * (6 * (Ka (J s) α x y x * (y ⬝ᵥ J s *ᵥ x))) =
        6 * ∑ s, c s * Ka (J s) α x x y * (x ⬝ᵥ J s *ᵥ y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [ka s x y x, w s y x]; ring
    rw [e, this, mul_zero]

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H2_R1_H2.CC


namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H2_R1_H2.QQ

open scoped BigOperators
open Matrix

variable {n : ℕ}

lemma lin0 {f : (Fin n → ℝ) →ₗ[ℝ] ℝ} (h : ∀ i, f (Pi.single i 1) = 0) (x : Fin n → ℝ) :
    f x = 0 := by
  have : f = 0 := LinearMap.pi_ext' fun i => by
    ext
    simpa using h i
  rw [this, LinearMap.zero_apply]

lemma lin1 {f : (Fin n → ℝ) → ℝ} (ha : ∀ x y, f (x + y) = f x + f y)
    (hs : ∀ (r : ℝ) x, f (r • x) = r * f x) (h : ∀ i, f (Pi.single i 1) = 0) (x : Fin n → ℝ) :
    f x = 0 :=
  lin0 (f := { toFun := f, map_add' := ha, map_smul' := hs }) h x

lemma ext5 {F : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (a1 : ∀ x y p q r b, F (x + y) p q r b = F x p q r b + F y p q r b)
    (a2 : ∀ x p y q r b, F x (p + y) q r b = F x p q r b + F x y q r b)
    (a3 : ∀ x p q y r b, F x p (q + y) r b = F x p q r b + F x p y r b)
    (a4 : ∀ x p q r y b, F x p q (r + y) b = F x p q r b + F x p q y b)
    (a5 : ∀ x p q r b y, F x p q r (b + y) = F x p q r b + F x p q r y)
    (s1 : ∀ (t : ℝ) x p q r b, F (t • x) p q r b = t * F x p q r b)
    (s2 : ∀ (t : ℝ) x p q r b, F x (t • p) q r b = t * F x p q r b)
    (s3 : ∀ (t : ℝ) x p q r b, F x p (t • q) r b = t * F x p q r b)
    (s4 : ∀ (t : ℝ) x p q r b, F x p q (t • r) b = t * F x p q r b)
    (s5 : ∀ (t : ℝ) x p q r b, F x p q r (t • b) = t * F x p q r b)
    (h : ∀ l i j k w, F (Pi.single l 1) (Pi.single i 1) (Pi.single j 1) (Pi.single k 1)
      (Pi.single w 1) = 0) (x p q r b : Fin n → ℝ) : F x p q r b = 0 :=
  lin1 (f := fun x => F x p q r b) (fun _ _ => a1 _ _ _ _ _ _) (fun _ _ => s1 _ _ _ _ _ _)
    (fun l => lin1 (f := fun p => F _ p q r b) (fun _ _ => a2 _ _ _ _ _ _)
      (fun _ _ => s2 _ _ _ _ _ _)
      (fun i => lin1 (f := fun q => F _ _ q r b) (fun _ _ => a3 _ _ _ _ _ _)
        (fun _ _ => s3 _ _ _ _ _ _)
        (fun j => lin1 (f := fun r => F _ _ _ r b) (fun _ _ => a4 _ _ _ _ _ _)
          (fun _ _ => s4 _ _ _ _ _ _)
          (fun k => lin1 (f := fun b => F _ _ _ _ b) (fun _ _ => a5 _ _ _ _ _ _)
            (fun _ _ => s5 _ _ _ _ _ _) (fun w => h l i j k w) b) r) q) p) x

section

/-- The rotated structure K = J A - A J as a form, for a skew trilinear form of the A's. -/
def Ka (J : Matrix (Fin n) (Fin n) ℝ)
    (α : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ) (x u v : Fin n → ℝ) : ℝ :=
  -(α x (J *ᵥ u) v + α x u (J *ᵥ v))

/-- The cyclic sum for one structure. -/
def Ph (J : Matrix (Fin n) (Fin n) ℝ)
    (α : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ) (x p q r b : Fin n → ℝ) : ℝ :=
  (Ka J α x p b * (q ⬝ᵥ J *ᵥ r) + (p ⬝ᵥ J *ᵥ b) * Ka J α x q r -
      (Ka J α x q b * (p ⬝ᵥ J *ᵥ r) + (q ⬝ᵥ J *ᵥ b) * Ka J α x p r) -
      2 * (Ka J α x p q * (r ⬝ᵥ J *ᵥ b) + (p ⬝ᵥ J *ᵥ q) * Ka J α x r b)) +
    (Ka J α p q b * (x ⬝ᵥ J *ᵥ r) + (q ⬝ᵥ J *ᵥ b) * Ka J α p x r -
      (Ka J α p x b * (q ⬝ᵥ J *ᵥ r) + (x ⬝ᵥ J *ᵥ b) * Ka J α p q r) -
      2 * (Ka J α p q x * (r ⬝ᵥ J *ᵥ b) + (q ⬝ᵥ J *ᵥ x) * Ka J α p r b)) +
    (Ka J α q x b * (p ⬝ᵥ J *ᵥ r) + (x ⬝ᵥ J *ᵥ b) * Ka J α q p r -
      (Ka J α q p b * (x ⬝ᵥ J *ᵥ r) + (p ⬝ᵥ J *ᵥ b) * Ka J α q x r) -
      2 * (Ka J α q x p * (r ⬝ᵥ J *ᵥ b) + (x ⬝ᵥ J *ᵥ p) * Ka J α q r b))

set_option maxHeartbeats 2000000 in
lemma u1 {J1 J2 J3 : Matrix (Fin n) (Fin n) ℝ} (m11 : ∀ v, J1 *ᵥ (J1 *ᵥ v) = -v)
    (m12 : ∀ v, J1 *ᵥ (J2 *ᵥ v) = J3 *ᵥ v) (m13 : ∀ v, J1 *ᵥ (J3 *ᵥ v) = -(J2 *ᵥ v))
    (m21 : ∀ v, J2 *ᵥ (J1 *ᵥ v) = -(J3 *ᵥ v)) (m22 : ∀ v, J2 *ᵥ (J2 *ᵥ v) = -v)
    (m23 : ∀ v, J2 *ᵥ (J3 *ᵥ v) = J1 *ᵥ v) (m31 : ∀ v, J3 *ᵥ (J1 *ᵥ v) = J2 *ᵥ v)
    (m32 : ∀ v, J3 *ᵥ (J2 *ᵥ v) = -(J1 *ᵥ v)) (m33 : ∀ v, J3 *ᵥ (J3 *ᵥ v) = -v)
    (g1 : ∀ u v, (J1 *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J1 *ᵥ v)) (g2 : ∀ u v, (J2 *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J2 *ᵥ v))
    (g3 : ∀ u v, (J3 *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J3 *ᵥ v))
    {α : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ}
    (sk : ∀ z u v, α z u v = -α z v u) {c1 c2 c3 : ℝ}
    (B : ∀ x p q r b, c1 * Ph J1 α x p q r b + c2 * Ph J2 α x p q r b +
      c3 * Ph J3 α x p q r b = 0)
    {p : ℝ} (hp : p ≠ 0) {x u : Fin n → ℝ} (gx : x ⬝ᵥ x = p) (gu : u ⬝ᵥ u = p) (gux : u ⬝ᵥ x = 0)
    (u1 : u ⬝ᵥ J1 *ᵥ x = 0) (u2 : u ⬝ᵥ J2 *ᵥ x = 0) (u3 : u ⬝ᵥ J3 *ᵥ x = 0) :
    c1 * Ka J1 α x u x = 0 := by
  have gxu : x ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact gux
  have q0 : ∀ {J : Matrix (Fin n) (Fin n) ℝ}, (∀ u v, (J *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J *ᵥ v)) →
      ∀ u, u ⬝ᵥ J *ᵥ u = 0 := fun h u => by
    have := h u u
    rw [dotProduct_comm] at this
    linarith
  have q1 : ∀ {J : Matrix (Fin n) (Fin n) ℝ}, (∀ u v, (J *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J *ᵥ v)) →
      u ⬝ᵥ J *ᵥ x = 0 → x ⬝ᵥ J *ᵥ u = 0 := fun h h' => by
    have := h x u
    rw [dotProduct_comm, h'] at this
    linarith
  have x1 := q0 g1 x
  have x2 := q0 g2 x
  have x3 := q0 g3 x
  have y1 := q0 g1 u
  have y2 := q0 g2 u
  have y3 := q0 g3 u
  have z1 := q1 g1 u1
  have z2 := q1 g2 u2
  have z3 := q1 g3 u3
  have s0 : ∀ z v, α z v v = 0 := fun z v => by linarith [sk z v v]
  have s10 := fun z => sk z (J1 *ᵥ x) x
  have s20 := fun z => sk z (J2 *ᵥ x) x
  have s21 := fun z => sk z (J2 *ᵥ x) (J1 *ᵥ x)
  have s30 := fun z => sk z (J3 *ᵥ x) x
  have s31 := fun z => sk z (J3 *ᵥ x) (J1 *ᵥ x)
  have s32 := fun z => sk z (J3 *ᵥ x) (J2 *ᵥ x)
  have s40 := fun z => sk z u x
  have s41 := fun z => sk z u (J1 *ᵥ x)
  have s42 := fun z => sk z u (J2 *ᵥ x)
  have s43 := fun z => sk z u (J3 *ᵥ x)
  have s50 := fun z => sk z (J1 *ᵥ u) x
  have s51 := fun z => sk z (J1 *ᵥ u) (J1 *ᵥ x)
  have s52 := fun z => sk z (J1 *ᵥ u) (J2 *ᵥ x)
  have s53 := fun z => sk z (J1 *ᵥ u) (J3 *ᵥ x)
  have s54 := fun z => sk z (J1 *ᵥ u) u
  have s60 := fun z => sk z (J2 *ᵥ u) x
  have s61 := fun z => sk z (J2 *ᵥ u) (J1 *ᵥ x)
  have s62 := fun z => sk z (J2 *ᵥ u) (J2 *ᵥ x)
  have s63 := fun z => sk z (J2 *ᵥ u) (J3 *ᵥ x)
  have s64 := fun z => sk z (J2 *ᵥ u) u
  have s65 := fun z => sk z (J2 *ᵥ u) (J1 *ᵥ u)
  have s70 := fun z => sk z (J3 *ᵥ u) x
  have s71 := fun z => sk z (J3 *ᵥ u) (J1 *ᵥ x)
  have s72 := fun z => sk z (J3 *ᵥ u) (J2 *ᵥ x)
  have s73 := fun z => sk z (J3 *ᵥ u) (J3 *ᵥ x)
  have s74 := fun z => sk z (J3 *ᵥ u) u
  have s75 := fun z => sk z (J3 *ᵥ u) (J1 *ᵥ u)
  have s76 := fun z => sk z (J3 *ᵥ u) (J2 *ᵥ u)
  refine (mul_eq_zero.1 (?_ : p * _ = 0)).resolve_left hp
  have h0 := B x u (J1 *ᵥ u) (J1 *ᵥ x) (J1 *ᵥ u)
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h0
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub]
  linear_combination (1/3) * h0

set_option maxHeartbeats 2000000 in
lemma r1 {J1 J2 J3 : Matrix (Fin n) (Fin n) ℝ} (m11 : ∀ v, J1 *ᵥ (J1 *ᵥ v) = -v)
    (m12 : ∀ v, J1 *ᵥ (J2 *ᵥ v) = J3 *ᵥ v) (m13 : ∀ v, J1 *ᵥ (J3 *ᵥ v) = -(J2 *ᵥ v))
    (m21 : ∀ v, J2 *ᵥ (J1 *ᵥ v) = -(J3 *ᵥ v)) (m22 : ∀ v, J2 *ᵥ (J2 *ᵥ v) = -v)
    (m23 : ∀ v, J2 *ᵥ (J3 *ᵥ v) = J1 *ᵥ v) (m31 : ∀ v, J3 *ᵥ (J1 *ᵥ v) = J2 *ᵥ v)
    (m32 : ∀ v, J3 *ᵥ (J2 *ᵥ v) = -(J1 *ᵥ v)) (m33 : ∀ v, J3 *ᵥ (J3 *ᵥ v) = -v)
    (g1 : ∀ u v, (J1 *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J1 *ᵥ v)) (g2 : ∀ u v, (J2 *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J2 *ᵥ v))
    (g3 : ∀ u v, (J3 *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J3 *ᵥ v))
    {α : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ}
    (sk : ∀ z u v, α z u v = -α z v u) {c1 c2 c3 : ℝ}
    (B : ∀ x p q r b, c1 * Ph J1 α x p q r b + c2 * Ph J2 α x p q r b +
      c3 * Ph J3 α x p q r b = 0)
    {p : ℝ} (hp : p ≠ 0) {x u : Fin n → ℝ} (gx : x ⬝ᵥ x = p) (gu : u ⬝ᵥ u = p) (gux : u ⬝ᵥ x = 0)
    (u1 : u ⬝ᵥ J1 *ᵥ x = 0) (u2 : u ⬝ᵥ J2 *ᵥ x = 0) (u3 : u ⬝ᵥ J3 *ᵥ x = 0) :
    (c1 * Ka J1 α x (J2 *ᵥ x) x + c2 * Ka J2 α x (J1 *ᵥ x) x) - (c2 * Ka J2 α (J2 *ᵥ x) (J3 *ᵥ (J2 *ᵥ x)) (J2 *ᵥ x) + c3 * Ka J3 α (J2 *ᵥ x) (J2 *ᵥ (J2 *ᵥ x)) (J2 *ᵥ x)) = 0 := by
  have gxu : x ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact gux
  have q0 : ∀ {J : Matrix (Fin n) (Fin n) ℝ}, (∀ u v, (J *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J *ᵥ v)) →
      ∀ u, u ⬝ᵥ J *ᵥ u = 0 := fun h u => by
    have := h u u
    rw [dotProduct_comm] at this
    linarith
  have q1 : ∀ {J : Matrix (Fin n) (Fin n) ℝ}, (∀ u v, (J *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J *ᵥ v)) →
      u ⬝ᵥ J *ᵥ x = 0 → x ⬝ᵥ J *ᵥ u = 0 := fun h h' => by
    have := h x u
    rw [dotProduct_comm, h'] at this
    linarith
  have x1 := q0 g1 x
  have x2 := q0 g2 x
  have x3 := q0 g3 x
  have y1 := q0 g1 u
  have y2 := q0 g2 u
  have y3 := q0 g3 u
  have z1 := q1 g1 u1
  have z2 := q1 g2 u2
  have z3 := q1 g3 u3
  have s0 : ∀ z v, α z v v = 0 := fun z v => by linarith [sk z v v]
  have s10 := fun z => sk z (J1 *ᵥ x) x
  have s20 := fun z => sk z (J2 *ᵥ x) x
  have s21 := fun z => sk z (J2 *ᵥ x) (J1 *ᵥ x)
  have s30 := fun z => sk z (J3 *ᵥ x) x
  have s31 := fun z => sk z (J3 *ᵥ x) (J1 *ᵥ x)
  have s32 := fun z => sk z (J3 *ᵥ x) (J2 *ᵥ x)
  have s40 := fun z => sk z u x
  have s41 := fun z => sk z u (J1 *ᵥ x)
  have s42 := fun z => sk z u (J2 *ᵥ x)
  have s43 := fun z => sk z u (J3 *ᵥ x)
  have s50 := fun z => sk z (J1 *ᵥ u) x
  have s51 := fun z => sk z (J1 *ᵥ u) (J1 *ᵥ x)
  have s52 := fun z => sk z (J1 *ᵥ u) (J2 *ᵥ x)
  have s53 := fun z => sk z (J1 *ᵥ u) (J3 *ᵥ x)
  have s54 := fun z => sk z (J1 *ᵥ u) u
  have s60 := fun z => sk z (J2 *ᵥ u) x
  have s61 := fun z => sk z (J2 *ᵥ u) (J1 *ᵥ x)
  have s62 := fun z => sk z (J2 *ᵥ u) (J2 *ᵥ x)
  have s63 := fun z => sk z (J2 *ᵥ u) (J3 *ᵥ x)
  have s64 := fun z => sk z (J2 *ᵥ u) u
  have s65 := fun z => sk z (J2 *ᵥ u) (J1 *ᵥ u)
  have s70 := fun z => sk z (J3 *ᵥ u) x
  have s71 := fun z => sk z (J3 *ᵥ u) (J1 *ᵥ x)
  have s72 := fun z => sk z (J3 *ᵥ u) (J2 *ᵥ x)
  have s73 := fun z => sk z (J3 *ᵥ u) (J3 *ᵥ x)
  have s74 := fun z => sk z (J3 *ᵥ u) u
  have s75 := fun z => sk z (J3 *ᵥ u) (J1 *ᵥ u)
  have s76 := fun z => sk z (J3 *ᵥ u) (J2 *ᵥ u)
  refine (mul_eq_zero.1 (?_ : p * _ = 0)).resolve_left hp
  have h0 := B x (J2 *ᵥ x) (J3 *ᵥ x) (J1 *ᵥ x) (J3 *ᵥ x)
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h0
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub]
  linear_combination (1/3) * h0

set_option maxHeartbeats 2000000 in
lemma r2 {J1 J2 J3 : Matrix (Fin n) (Fin n) ℝ} (m11 : ∀ v, J1 *ᵥ (J1 *ᵥ v) = -v)
    (m12 : ∀ v, J1 *ᵥ (J2 *ᵥ v) = J3 *ᵥ v) (m13 : ∀ v, J1 *ᵥ (J3 *ᵥ v) = -(J2 *ᵥ v))
    (m21 : ∀ v, J2 *ᵥ (J1 *ᵥ v) = -(J3 *ᵥ v)) (m22 : ∀ v, J2 *ᵥ (J2 *ᵥ v) = -v)
    (m23 : ∀ v, J2 *ᵥ (J3 *ᵥ v) = J1 *ᵥ v) (m31 : ∀ v, J3 *ᵥ (J1 *ᵥ v) = J2 *ᵥ v)
    (m32 : ∀ v, J3 *ᵥ (J2 *ᵥ v) = -(J1 *ᵥ v)) (m33 : ∀ v, J3 *ᵥ (J3 *ᵥ v) = -v)
    (g1 : ∀ u v, (J1 *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J1 *ᵥ v)) (g2 : ∀ u v, (J2 *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J2 *ᵥ v))
    (g3 : ∀ u v, (J3 *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J3 *ᵥ v))
    {α : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ}
    (sk : ∀ z u v, α z u v = -α z v u) {c1 c2 c3 : ℝ}
    (B : ∀ x p q r b, c1 * Ph J1 α x p q r b + c2 * Ph J2 α x p q r b +
      c3 * Ph J3 α x p q r b = 0)
    {p : ℝ} (hp : p ≠ 0) {x u : Fin n → ℝ} (gx : x ⬝ᵥ x = p) (gu : u ⬝ᵥ u = p) (gux : u ⬝ᵥ x = 0)
    (u1 : u ⬝ᵥ J1 *ᵥ x = 0) (u2 : u ⬝ᵥ J2 *ᵥ x = 0) (u3 : u ⬝ᵥ J3 *ᵥ x = 0) :
    (c1 * Ka J1 α x (J2 *ᵥ x) x + c2 * Ka J2 α x (J1 *ᵥ x) x) + (c1 * Ka J1 α (J1 *ᵥ x) (J3 *ᵥ (J1 *ᵥ x)) (J1 *ᵥ x) + c3 * Ka J3 α (J1 *ᵥ x) (J1 *ᵥ (J1 *ᵥ x)) (J1 *ᵥ x)) = 0 := by
  have gxu : x ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact gux
  have q0 : ∀ {J : Matrix (Fin n) (Fin n) ℝ}, (∀ u v, (J *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J *ᵥ v)) →
      ∀ u, u ⬝ᵥ J *ᵥ u = 0 := fun h u => by
    have := h u u
    rw [dotProduct_comm] at this
    linarith
  have q1 : ∀ {J : Matrix (Fin n) (Fin n) ℝ}, (∀ u v, (J *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J *ᵥ v)) →
      u ⬝ᵥ J *ᵥ x = 0 → x ⬝ᵥ J *ᵥ u = 0 := fun h h' => by
    have := h x u
    rw [dotProduct_comm, h'] at this
    linarith
  have x1 := q0 g1 x
  have x2 := q0 g2 x
  have x3 := q0 g3 x
  have y1 := q0 g1 u
  have y2 := q0 g2 u
  have y3 := q0 g3 u
  have z1 := q1 g1 u1
  have z2 := q1 g2 u2
  have z3 := q1 g3 u3
  have s0 : ∀ z v, α z v v = 0 := fun z v => by linarith [sk z v v]
  have s10 := fun z => sk z (J1 *ᵥ x) x
  have s20 := fun z => sk z (J2 *ᵥ x) x
  have s21 := fun z => sk z (J2 *ᵥ x) (J1 *ᵥ x)
  have s30 := fun z => sk z (J3 *ᵥ x) x
  have s31 := fun z => sk z (J3 *ᵥ x) (J1 *ᵥ x)
  have s32 := fun z => sk z (J3 *ᵥ x) (J2 *ᵥ x)
  have s40 := fun z => sk z u x
  have s41 := fun z => sk z u (J1 *ᵥ x)
  have s42 := fun z => sk z u (J2 *ᵥ x)
  have s43 := fun z => sk z u (J3 *ᵥ x)
  have s50 := fun z => sk z (J1 *ᵥ u) x
  have s51 := fun z => sk z (J1 *ᵥ u) (J1 *ᵥ x)
  have s52 := fun z => sk z (J1 *ᵥ u) (J2 *ᵥ x)
  have s53 := fun z => sk z (J1 *ᵥ u) (J3 *ᵥ x)
  have s54 := fun z => sk z (J1 *ᵥ u) u
  have s60 := fun z => sk z (J2 *ᵥ u) x
  have s61 := fun z => sk z (J2 *ᵥ u) (J1 *ᵥ x)
  have s62 := fun z => sk z (J2 *ᵥ u) (J2 *ᵥ x)
  have s63 := fun z => sk z (J2 *ᵥ u) (J3 *ᵥ x)
  have s64 := fun z => sk z (J2 *ᵥ u) u
  have s65 := fun z => sk z (J2 *ᵥ u) (J1 *ᵥ u)
  have s70 := fun z => sk z (J3 *ᵥ u) x
  have s71 := fun z => sk z (J3 *ᵥ u) (J1 *ᵥ x)
  have s72 := fun z => sk z (J3 *ᵥ u) (J2 *ᵥ x)
  have s73 := fun z => sk z (J3 *ᵥ u) (J3 *ᵥ x)
  have s74 := fun z => sk z (J3 *ᵥ u) u
  have s75 := fun z => sk z (J3 *ᵥ u) (J1 *ᵥ u)
  have s76 := fun z => sk z (J3 *ᵥ u) (J2 *ᵥ u)
  refine (mul_eq_zero.1 (?_ : p * _ = 0)).resolve_left hp
  have h0 := B x (J1 *ᵥ x) (J3 *ᵥ x) x (J1 *ᵥ x)
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h0
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub]
  linear_combination (1/3) * h0

end

section

set_option maxHeartbeats 2000000 in
lemma g12 {J1 J2 J3 : Matrix (Fin n) (Fin n) ℝ} (m11 : ∀ v, J1 *ᵥ (J1 *ᵥ v) = -v)
    (m12 : ∀ v, J1 *ᵥ (J2 *ᵥ v) = J3 *ᵥ v) (m13 : ∀ v, J1 *ᵥ (J3 *ᵥ v) = -(J2 *ᵥ v))
    (m21 : ∀ v, J2 *ᵥ (J1 *ᵥ v) = -(J3 *ᵥ v)) (m22 : ∀ v, J2 *ᵥ (J2 *ᵥ v) = -v)
    (m23 : ∀ v, J2 *ᵥ (J3 *ᵥ v) = J1 *ᵥ v) (m31 : ∀ v, J3 *ᵥ (J1 *ᵥ v) = J2 *ᵥ v)
    (m32 : ∀ v, J3 *ᵥ (J2 *ᵥ v) = -(J1 *ᵥ v)) (m33 : ∀ v, J3 *ᵥ (J3 *ᵥ v) = -v)
    (g1 : ∀ u v, (J1 *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J1 *ᵥ v)) (g2 : ∀ u v, (J2 *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J2 *ᵥ v))
    (g3 : ∀ u v, (J3 *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J3 *ᵥ v))
    {α : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ}
    (sk : ∀ z u v, α z u v = -α z v u) {c1 c2 c3 : ℝ}
    (B : ∀ x p q r b, c1 * Ph J1 α x p q r b + c2 * Ph J2 α x p q r b +
      c3 * Ph J3 α x p q r b = 0)
    {p : ℝ} (hp : p ≠ 0) {x u : Fin n → ℝ} (gx : x ⬝ᵥ x = p) (gu : u ⬝ᵥ u = p) (gux : u ⬝ᵥ x = 0)
    (u1 : u ⬝ᵥ J1 *ᵥ x = 0) (u2 : u ⬝ᵥ J2 *ᵥ x = 0) (u3 : u ⬝ᵥ J3 *ᵥ x = 0) :
    4 * (c1 * Ka J1 α x (J2 *ᵥ u) u) - 3 * (c1 * Ka J1 α x (J2 *ᵥ x) x) + c2 * Ka J2 α x (J1 *ᵥ x) x = 0 := by
  have gxu : x ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact gux
  have q0 : ∀ {J : Matrix (Fin n) (Fin n) ℝ}, (∀ u v, (J *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J *ᵥ v)) →
      ∀ u, u ⬝ᵥ J *ᵥ u = 0 := fun h u => by
    have := h u u
    rw [dotProduct_comm] at this
    linarith
  have q1 : ∀ {J : Matrix (Fin n) (Fin n) ℝ}, (∀ u v, (J *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J *ᵥ v)) →
      u ⬝ᵥ J *ᵥ x = 0 → x ⬝ᵥ J *ᵥ u = 0 := fun h h' => by
    have := h x u
    rw [dotProduct_comm, h'] at this
    linarith
  have x1 := q0 g1 x
  have x2 := q0 g2 x
  have x3 := q0 g3 x
  have y1 := q0 g1 u
  have y2 := q0 g2 u
  have y3 := q0 g3 u
  have z1 := q1 g1 u1
  have z2 := q1 g2 u2
  have z3 := q1 g3 u3
  have s0 : ∀ z v, α z v v = 0 := fun z v => by linarith [sk z v v]
  have s10 := fun z => sk z (J1 *ᵥ x) x
  have s20 := fun z => sk z (J2 *ᵥ x) x
  have s21 := fun z => sk z (J2 *ᵥ x) (J1 *ᵥ x)
  have s30 := fun z => sk z (J3 *ᵥ x) x
  have s31 := fun z => sk z (J3 *ᵥ x) (J1 *ᵥ x)
  have s32 := fun z => sk z (J3 *ᵥ x) (J2 *ᵥ x)
  have s40 := fun z => sk z u x
  have s41 := fun z => sk z u (J1 *ᵥ x)
  have s42 := fun z => sk z u (J2 *ᵥ x)
  have s43 := fun z => sk z u (J3 *ᵥ x)
  have s50 := fun z => sk z (J1 *ᵥ u) x
  have s51 := fun z => sk z (J1 *ᵥ u) (J1 *ᵥ x)
  have s52 := fun z => sk z (J1 *ᵥ u) (J2 *ᵥ x)
  have s53 := fun z => sk z (J1 *ᵥ u) (J3 *ᵥ x)
  have s54 := fun z => sk z (J1 *ᵥ u) u
  have s60 := fun z => sk z (J2 *ᵥ u) x
  have s61 := fun z => sk z (J2 *ᵥ u) (J1 *ᵥ x)
  have s62 := fun z => sk z (J2 *ᵥ u) (J2 *ᵥ x)
  have s63 := fun z => sk z (J2 *ᵥ u) (J3 *ᵥ x)
  have s64 := fun z => sk z (J2 *ᵥ u) u
  have s65 := fun z => sk z (J2 *ᵥ u) (J1 *ᵥ u)
  have s70 := fun z => sk z (J3 *ᵥ u) x
  have s71 := fun z => sk z (J3 *ᵥ u) (J1 *ᵥ x)
  have s72 := fun z => sk z (J3 *ᵥ u) (J2 *ᵥ x)
  have s73 := fun z => sk z (J3 *ᵥ u) (J3 *ᵥ x)
  have s74 := fun z => sk z (J3 *ᵥ u) u
  have s75 := fun z => sk z (J3 *ᵥ u) (J1 *ᵥ u)
  have s76 := fun z => sk z (J3 *ᵥ u) (J2 *ᵥ u)
  refine (mul_eq_zero.1 (?_ : p * _ = 0)).resolve_left hp
  have h0 := B x (J1 *ᵥ x) (J3 *ᵥ x) u (J1 *ᵥ u)
  have h1 := B x (J2 *ᵥ x) (J3 *ᵥ x) (J1 *ᵥ u) (J3 *ᵥ u)
  have h2 := B x u (J1 *ᵥ u) x (J2 *ᵥ x)
  have h3 := B x u (J1 *ᵥ u) (J1 *ᵥ x) (J3 *ᵥ x)
  have h4 := B x u (J1 *ᵥ u) u (J2 *ᵥ u)
  have h5 := B x u (J1 *ᵥ u) (J1 *ᵥ u) (J3 *ᵥ u)
  have h6 := B x u (J2 *ᵥ u) (J2 *ᵥ x) (J3 *ᵥ x)
  have h7 := B x (J1 *ᵥ u) (J3 *ᵥ u) (J2 *ᵥ x) (J3 *ᵥ x)
  have h8 := B x (J2 *ᵥ u) (J3 *ᵥ u) x (J2 *ᵥ x)
  have h9 := B x (J2 *ᵥ u) (J3 *ᵥ u) u (J2 *ᵥ u)
  have h10 := B x (J2 *ᵥ u) (J3 *ᵥ u) (J1 *ᵥ u) (J3 *ᵥ u)
  have h11 := B (J1 *ᵥ x) (J2 *ᵥ x) (J3 *ᵥ x) x (J3 *ᵥ x)
  have h12 := B (J1 *ᵥ x) (J2 *ᵥ x) (J3 *ᵥ x) u (J3 *ᵥ u)
  have h13 := B (J1 *ᵥ x) u (J3 *ᵥ u) u (J1 *ᵥ u)
  have h14 := B (J1 *ᵥ x) u (J3 *ᵥ u) (J2 *ᵥ u) (J3 *ᵥ u)
  have h15 := B (J1 *ᵥ x) (J1 *ᵥ u) (J2 *ᵥ u) u (J1 *ᵥ u)
  have h16 := B (J1 *ᵥ x) (J1 *ᵥ u) (J2 *ᵥ u) (J2 *ᵥ u) (J3 *ᵥ u)
  have h17 := B (J2 *ᵥ x) u (J3 *ᵥ u) u (J2 *ᵥ u)
  have h18 := B (J2 *ᵥ x) (J1 *ᵥ u) (J2 *ᵥ u) (J1 *ᵥ u) (J3 *ᵥ u)
  have h19 := B (J3 *ᵥ x) u (J3 *ᵥ u) x (J3 *ᵥ x)
  have h20 := B (J3 *ᵥ x) (J1 *ᵥ u) (J2 *ᵥ u) x (J3 *ᵥ x)
  have h21 := B (J1 *ᵥ u) (J2 *ᵥ u) (J3 *ᵥ u) x (J3 *ᵥ u)
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h0
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h1
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h2
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h3
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h4
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h5
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h6
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h7
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h8
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h9
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h10
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h11
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h12
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h13
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h14
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h15
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h16
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h17
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h18
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h19
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h20
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h21
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub]
  linear_combination (-3/8) * h0 +
    (3/8) * h1 +
    (15/32) * h2 +
    (-1/8) * h3 +
    (-9/32) * h4 +
    (9/32) * h5 +
    (-1/32) * h6 +
    (3/32) * h7 +
    (17/32) * h8 +
    (-9/32) * h9 +
    (5/32) * h10 +
    (-1/4) * h11 +
    (3/8) * h12 +
    (-1/32) * h13 +
    (-3/32) * h14 +
    (-3/32) * h15 +
    (-1/32) * h16 +
    (-1/8) * h17 +
    (1/8) * h18 +
    (-3/32) * h19 +
    (-3/32) * h20 +
    (1/16) * h21

end

section

set_option maxHeartbeats 2000000 in
lemma g21 {J1 J2 J3 : Matrix (Fin n) (Fin n) ℝ} (m11 : ∀ v, J1 *ᵥ (J1 *ᵥ v) = -v)
    (m12 : ∀ v, J1 *ᵥ (J2 *ᵥ v) = J3 *ᵥ v) (m13 : ∀ v, J1 *ᵥ (J3 *ᵥ v) = -(J2 *ᵥ v))
    (m21 : ∀ v, J2 *ᵥ (J1 *ᵥ v) = -(J3 *ᵥ v)) (m22 : ∀ v, J2 *ᵥ (J2 *ᵥ v) = -v)
    (m23 : ∀ v, J2 *ᵥ (J3 *ᵥ v) = J1 *ᵥ v) (m31 : ∀ v, J3 *ᵥ (J1 *ᵥ v) = J2 *ᵥ v)
    (m32 : ∀ v, J3 *ᵥ (J2 *ᵥ v) = -(J1 *ᵥ v)) (m33 : ∀ v, J3 *ᵥ (J3 *ᵥ v) = -v)
    (g1 : ∀ u v, (J1 *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J1 *ᵥ v)) (g2 : ∀ u v, (J2 *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J2 *ᵥ v))
    (g3 : ∀ u v, (J3 *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J3 *ᵥ v))
    {α : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ}
    (sk : ∀ z u v, α z u v = -α z v u) {c1 c2 c3 : ℝ}
    (B : ∀ x p q r b, c1 * Ph J1 α x p q r b + c2 * Ph J2 α x p q r b +
      c3 * Ph J3 α x p q r b = 0)
    {p : ℝ} (hp : p ≠ 0) {x u : Fin n → ℝ} (gx : x ⬝ᵥ x = p) (gu : u ⬝ᵥ u = p) (gux : u ⬝ᵥ x = 0)
    (u1 : u ⬝ᵥ J1 *ᵥ x = 0) (u2 : u ⬝ᵥ J2 *ᵥ x = 0) (u3 : u ⬝ᵥ J3 *ᵥ x = 0) :
    4 * (c2 * Ka J2 α x (J1 *ᵥ u) u) - 3 * (c2 * Ka J2 α x (J1 *ᵥ x) x) + c1 * Ka J1 α x (J2 *ᵥ x) x = 0 := by
  have gxu : x ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact gux
  have q0 : ∀ {J : Matrix (Fin n) (Fin n) ℝ}, (∀ u v, (J *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J *ᵥ v)) →
      ∀ u, u ⬝ᵥ J *ᵥ u = 0 := fun h u => by
    have := h u u
    rw [dotProduct_comm] at this
    linarith
  have q1 : ∀ {J : Matrix (Fin n) (Fin n) ℝ}, (∀ u v, (J *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J *ᵥ v)) →
      u ⬝ᵥ J *ᵥ x = 0 → x ⬝ᵥ J *ᵥ u = 0 := fun h h' => by
    have := h x u
    rw [dotProduct_comm, h'] at this
    linarith
  have x1 := q0 g1 x
  have x2 := q0 g2 x
  have x3 := q0 g3 x
  have y1 := q0 g1 u
  have y2 := q0 g2 u
  have y3 := q0 g3 u
  have z1 := q1 g1 u1
  have z2 := q1 g2 u2
  have z3 := q1 g3 u3
  have s0 : ∀ z v, α z v v = 0 := fun z v => by linarith [sk z v v]
  have s10 := fun z => sk z (J1 *ᵥ x) x
  have s20 := fun z => sk z (J2 *ᵥ x) x
  have s21 := fun z => sk z (J2 *ᵥ x) (J1 *ᵥ x)
  have s30 := fun z => sk z (J3 *ᵥ x) x
  have s31 := fun z => sk z (J3 *ᵥ x) (J1 *ᵥ x)
  have s32 := fun z => sk z (J3 *ᵥ x) (J2 *ᵥ x)
  have s40 := fun z => sk z u x
  have s41 := fun z => sk z u (J1 *ᵥ x)
  have s42 := fun z => sk z u (J2 *ᵥ x)
  have s43 := fun z => sk z u (J3 *ᵥ x)
  have s50 := fun z => sk z (J1 *ᵥ u) x
  have s51 := fun z => sk z (J1 *ᵥ u) (J1 *ᵥ x)
  have s52 := fun z => sk z (J1 *ᵥ u) (J2 *ᵥ x)
  have s53 := fun z => sk z (J1 *ᵥ u) (J3 *ᵥ x)
  have s54 := fun z => sk z (J1 *ᵥ u) u
  have s60 := fun z => sk z (J2 *ᵥ u) x
  have s61 := fun z => sk z (J2 *ᵥ u) (J1 *ᵥ x)
  have s62 := fun z => sk z (J2 *ᵥ u) (J2 *ᵥ x)
  have s63 := fun z => sk z (J2 *ᵥ u) (J3 *ᵥ x)
  have s64 := fun z => sk z (J2 *ᵥ u) u
  have s65 := fun z => sk z (J2 *ᵥ u) (J1 *ᵥ u)
  have s70 := fun z => sk z (J3 *ᵥ u) x
  have s71 := fun z => sk z (J3 *ᵥ u) (J1 *ᵥ x)
  have s72 := fun z => sk z (J3 *ᵥ u) (J2 *ᵥ x)
  have s73 := fun z => sk z (J3 *ᵥ u) (J3 *ᵥ x)
  have s74 := fun z => sk z (J3 *ᵥ u) u
  have s75 := fun z => sk z (J3 *ᵥ u) (J1 *ᵥ u)
  have s76 := fun z => sk z (J3 *ᵥ u) (J2 *ᵥ u)
  refine (mul_eq_zero.1 (?_ : p * _ = 0)).resolve_left hp
  have h0 := B x (J1 *ᵥ x) (J3 *ᵥ x) u (J1 *ᵥ u)
  have h1 := B x (J2 *ᵥ x) (J3 *ᵥ x) u (J2 *ᵥ u)
  have h2 := B x u (J1 *ᵥ u) (J1 *ᵥ x) (J3 *ᵥ x)
  have h3 := B x u (J2 *ᵥ u) x (J1 *ᵥ x)
  have h4 := B x u (J2 *ᵥ u) (J2 *ᵥ x) (J3 *ᵥ x)
  have h5 := B x u (J2 *ᵥ u) u (J1 *ᵥ u)
  have h6 := B x u (J2 *ᵥ u) (J2 *ᵥ u) (J3 *ᵥ u)
  have h7 := B x (J1 *ᵥ u) (J3 *ᵥ u) x (J1 *ᵥ x)
  have h8 := B x (J1 *ᵥ u) (J3 *ᵥ u) u (J1 *ᵥ u)
  have h9 := B x (J1 *ᵥ u) (J3 *ᵥ u) (J2 *ᵥ u) (J3 *ᵥ u)
  have h10 := B x (J2 *ᵥ u) (J3 *ᵥ u) (J1 *ᵥ x) (J3 *ᵥ x)
  have h11 := B (J1 *ᵥ x) (J2 *ᵥ x) (J3 *ᵥ x) x (J3 *ᵥ x)
  have h12 := B (J1 *ᵥ x) (J2 *ᵥ x) (J3 *ᵥ x) u (J3 *ᵥ u)
  have h13 := B (J1 *ᵥ x) u (J3 *ᵥ u) u (J1 *ᵥ u)
  have h14 := B (J1 *ᵥ x) (J1 *ᵥ u) (J2 *ᵥ u) (J2 *ᵥ u) (J3 *ᵥ u)
  have h15 := B (J2 *ᵥ x) u (J3 *ᵥ u) u (J2 *ᵥ u)
  have h16 := B (J2 *ᵥ x) u (J3 *ᵥ u) (J1 *ᵥ u) (J3 *ᵥ u)
  have h17 := B (J2 *ᵥ x) (J1 *ᵥ u) (J2 *ᵥ u) u (J2 *ᵥ u)
  have h18 := B (J2 *ᵥ x) (J1 *ᵥ u) (J2 *ᵥ u) (J1 *ᵥ u) (J3 *ᵥ u)
  have h19 := B (J3 *ᵥ x) u (J3 *ᵥ u) x (J3 *ᵥ x)
  have h20 := B (J3 *ᵥ x) (J1 *ᵥ u) (J2 *ᵥ u) x (J3 *ᵥ x)
  have h21 := B u (J2 *ᵥ u) (J3 *ᵥ u) x (J2 *ᵥ u)
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h0
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h1
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h2
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h3
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h4
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h5
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h6
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h7
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h8
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h9
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h10
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h11
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h12
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h13
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h14
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h15
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h16
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h17
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h18
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h19
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h20
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub] at h21
  simp only [Ph, Ka, Matrix.mulVec_neg, m11, m12, m13, m21, m22, m23, m31, m32, m33, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_dotProduct, g1, g2, g3, gx, gu, gux, gxu, x1, x2, x3, u1, u2, u3, y1, y2, y3, z1, z2, z3, s0, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43, s50, s51, s52, s53, s54, s60, s61, s62, s63, s64, s65, s70, s71, s72, s73, s74, s75, s76, mul_zero, zero_mul, neg_zero, neg_neg, add_zero, zero_add, sub_zero, zero_sub]
  linear_combination (3/8) * h0 +
    (3/8) * h1 +
    (1/32) * h2 +
    (13/32) * h3 +
    (1/8) * h4 +
    (-9/32) * h5 +
    (-5/32) * h6 +
    (-19/32) * h7 +
    (9/32) * h8 +
    (9/32) * h9 +
    (3/32) * h10 +
    (1/4) * h11 +
    (-3/8) * h12 +
    (1/8) * h13 +
    (1/8) * h14 +
    (1/32) * h15 +
    (-3/32) * h16 +
    (3/32) * h17 +
    (-1/32) * h18 +
    (3/32) * h19 +
    (3/32) * h20 +
    (1/16) * h21

end

section

/-- A five-linear form with the symmetries of a covariant derivative of a curvature tensor
vanishes when its derived Jacobi operators vanish. -/
lemma polar {V : Type} [AddCommGroup V] {G : V → V → V → V → V → ℝ}
    (a1 : ∀ x y p q r b, G (x + y) p q r b = G x p q r b + G y p q r b)
    (a2 : ∀ x p y q r b, G x (p + y) q r b = G x p q r b + G x y q r b)
    (a3 : ∀ x p q y r b, G x p (q + y) r b = G x p q r b + G x p y r b)
    (a4 : ∀ x p q r y b, G x p q (r + y) b = G x p q r b + G x p q y b)
    (a5 : ∀ x p q r b y, G x p q r (b + y) = G x p q r b + G x p q r y)
    (a : ∀ x p q r b, G x p q r b + G x q p r b = 0)
    (s : ∀ x p q r b, G x p q r b - G x r b p q = 0)
    (b1 : ∀ x p q r b, G x p q r b + G x q r p b + G x r p q b = 0)
    (b2 : ∀ x p q r b, G x p q r b + G p q x r b + G q x p r b = 0)
    (T : ∀ x y, G x y x x y = 0) (e0 e1 e2 e3 e4 : V) : G e0 e1 e2 e3 e4 = 0 := by
  have t2 : ∀ x p b, G x p x x b = 0 := by
    intro x p b
    have h := T x (p + b)
    simp only [a2, a5] at h
    linarith [T x p, T x b, s x b x x p, a x x p b x, a x x p x b, s x x p b x, a x b x x p,
      s x x p x b, a x p x b x, s x p x b x]
  have t3 : ∀ y w x1 x2 x3, G x1 y x2 x3 w + G x1 y x3 x2 w + G x2 y x1 x3 w + G x2 y x3 x1 w +
      G x3 y x1 x2 w + G x3 y x2 x1 w = 0 := by
    intro y w x1 x2 x3
    have h1 := t2 (x1 + x2 + x3) y w
    have h2 := t2 (x1 + x2) y w
    have h3 := t2 (x1 + x3) y w
    have h4 := t2 (x2 + x3) y w
    simp only [a1, a3, a4] at h1 h2 h3 h4
    linarith [t2 x1 y w, t2 x2 y w, t2 x3 y w]
  linear_combination (1/3) * a e0 e1 e2 e3 e4 +
    (1/3) * s e0 e1 e2 e3 e4 +
    (1/6) * b1 e0 e1 e2 e3 e4 +
    (1/12) * b2 e0 e1 e2 e3 e4 +
    (1/6) * s e0 e1 e2 e4 e3 +
    (-1/12) * b2 e0 e1 e2 e4 e3 +
    (-1/12) * a e0 e1 e3 e2 e4 +
    (1/12) * s e0 e1 e3 e2 e4 +
    (-1/12) * b1 e0 e1 e3 e2 e4 +
    (1/12) * s e0 e1 e4 e2 e3 +
    (-1/12) * b2 e0 e3 e1 e2 e4 +
    (1/12) * b2 e0 e3 e2 e1 e4 +
    (1/6) * a e0 e3 e4 e1 e2 +
    (1/6) * b2 e0 e3 e4 e1 e2 +
    (-1/12) * a e0 e3 e4 e2 e1 +
    (1/6) * s e0 e3 e4 e2 e1 +
    (-1/12) * b2 e0 e3 e4 e2 e1 +
    (1/12) * s e0 e4 e3 e2 e1 +
    (1/12) * s e1 e0 e3 e2 e4 +
    (1/12) * b2 e1 e2 e3 e0 e4 +
    (-1/12) * a e2 e0 e1 e3 e4 +
    (1/12) * a e2 e0 e1 e4 e3 +
    (-1/12) * a e2 e1 e3 e0 e4 +
    (1/12) * s e2 e1 e4 e0 e3 +
    (-1/6) * a e3 e0 e4 e1 e2 +
    (1/6) * s e3 e0 e4 e1 e2 +
    (1/12) * a e3 e0 e4 e2 e1 +
    (1/12) * s e3 e2 e1 e0 e4 +
    (1/12) * a e4 e0 e1 e2 e3 +
    (-1/12) * b1 e4 e0 e1 e2 e3 +
    (1/12) * s e4 e0 e3 e2 e1 +
    (1/6) * s e4 e1 e2 e0 e3 +
    (-1/12) * t3 e1 e3 e0 e2 e4 +
    (1/12) * t3 e1 e4 e0 e2 e3 +
    (1/12) * t3 e2 e3 e0 e1 e4 +
    (-1/12) * t3 e2 e4 e0 e1 e3

end

section

/-- The derivative form for one structure. -/
def Dv (J : Matrix (Fin n) (Fin n) ℝ)
    (α : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ) (x p q r b : Fin n → ℝ) : ℝ :=
  Ka J α x p b * (q ⬝ᵥ J *ᵥ r) + (p ⬝ᵥ J *ᵥ b) * Ka J α x q r -
      (Ka J α x q b * (p ⬝ᵥ J *ᵥ r) + (q ⬝ᵥ J *ᵥ b) * Ka J α x p r) -
      2 * (Ka J α x p q * (r ⬝ᵥ J *ᵥ b) + (p ⬝ᵥ J *ᵥ q) * Ka J α x r b)

lemma ph_eq (J : Matrix (Fin n) (Fin n) ℝ) (α) (x p q r b : Fin n → ℝ) :
    Ph J α x p q r b = Dv J α x p q r b + Dv J α p q x r b + Dv J α q x p r b := by
  simp only [Ph, Dv]

lemma form (A : Fin n → Matrix (Fin n) (Fin n) ℝ) :
    ∃ α : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ,
      ∀ x u v, α x u v = ∑ l, x l * (u ⬝ᵥ A l *ᵥ v) := by
  refine ⟨∑ l, (LinearMap.proj l : (Fin n → ℝ) →ₗ[ℝ] ℝ).smulRight (Matrix.toBilin' (A l)),
    fun x u v => ?_⟩
  simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun l _ => congrArg _ (Matrix.toBilin'_apply' (A l) u v)

variable (J : Matrix (Fin n) (Fin n) ℝ)
    (α : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ)

lemma dv1 (x y p q r b : Fin n → ℝ) :
    Dv J α (x + y) p q r b = Dv J α x p q r b + Dv J α y p q r b := by
  simp only [Dv, Ka, map_add, LinearMap.add_apply]; ring
lemma dv2 (x p y q r b : Fin n → ℝ) :
    Dv J α x (p + y) q r b = Dv J α x p q r b + Dv J α x y q r b := by
  simp only [Dv, Ka, map_add, LinearMap.add_apply, Matrix.mulVec_add, dotProduct_add,
    add_dotProduct]; ring
lemma dv3 (x p q y r b : Fin n → ℝ) :
    Dv J α x p (q + y) r b = Dv J α x p q r b + Dv J α x p y r b := by
  simp only [Dv, Ka, map_add, LinearMap.add_apply, Matrix.mulVec_add, dotProduct_add,
    add_dotProduct]; ring
lemma dv4 (x p q r y b : Fin n → ℝ) :
    Dv J α x p q (r + y) b = Dv J α x p q r b + Dv J α x p q y b := by
  simp only [Dv, Ka, map_add, LinearMap.add_apply, Matrix.mulVec_add, dotProduct_add,
    add_dotProduct]; ring
lemma dv5 (x p q r b y : Fin n → ℝ) :
    Dv J α x p q r (b + y) = Dv J α x p q r b + Dv J α x p q r y := by
  simp only [Dv, Ka, map_add, LinearMap.add_apply, Matrix.mulVec_add, dotProduct_add,
    add_dotProduct]; ring
lemma ds1 (t : ℝ) (x p q r b : Fin n → ℝ) : Dv J α (t • x) p q r b = t * Dv J α x p q r b := by
  simp only [Dv, Ka, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
lemma ds2 (t : ℝ) (x p q r b : Fin n → ℝ) : Dv J α x (t • p) q r b = t * Dv J α x p q r b := by
  simp only [Dv, Ka, map_smul, LinearMap.smul_apply, smul_eq_mul, Matrix.mulVec_smul,
    dotProduct_smul, smul_dotProduct]; ring
lemma ds3 (t : ℝ) (x p q r b : Fin n → ℝ) : Dv J α x p (t • q) r b = t * Dv J α x p q r b := by
  simp only [Dv, Ka, map_smul, LinearMap.smul_apply, smul_eq_mul, Matrix.mulVec_smul,
    dotProduct_smul, smul_dotProduct]; ring
lemma ds4 (t : ℝ) (x p q r b : Fin n → ℝ) : Dv J α x p q (t • r) b = t * Dv J α x p q r b := by
  simp only [Dv, Ka, map_smul, LinearMap.smul_apply, smul_eq_mul, Matrix.mulVec_smul,
    dotProduct_smul, smul_dotProduct]; ring
lemma ds5 (t : ℝ) (x p q r b : Fin n → ℝ) : Dv J α x p q r (t • b) = t * Dv J α x p q r b := by
  simp only [Dv, Ka, map_smul, LinearMap.smul_apply, smul_eq_mul, Matrix.mulVec_smul,
    dotProduct_smul, smul_dotProduct]; ring

variable {J α}

lemma sd {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = -A) (u v : Fin n → ℝ) :
    u ⬝ᵥ A *ᵥ v = -(v ⬝ᵥ A *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, Matrix.neg_mulVec,
    neg_dotProduct, dotProduct_comm]

lemma dbasis (hJ : J.transpose = -J) {A : Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hα : ∀ x u v, α x u v = ∑ l, x l * (u ⬝ᵥ A l *ᵥ v)) (q i j k l : Fin n) :
    Dv J α (Pi.single q 1) (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) (Pi.single l 1) =
      (J * A q - A q * J) i l * J j k + J i l * (J * A q - A q * J) j k -
        ((J * A q - A q * J) j l * J i k + J j l * (J * A q - A q * J) i k) -
        2 * ((J * A q - A q * J) i j * J k l + J i j * (J * A q - A q * J) k l) := by
  have h1 : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n),
      (Pi.single i 1 : Fin n → ℝ) ⬝ᵥ M *ᵥ Pi.single j 1 = M i j := fun M i j => by simp
  have h2 : ∀ (u v : Fin n → ℝ), α (Pi.single q 1) u v = u ⬝ᵥ A q *ᵥ v := fun u v => by
    rw [hα]; simp [Pi.single_apply]
  have h3 : ∀ i j : Fin n, Ka J α (Pi.single q 1) (Pi.single i 1) (Pi.single j 1) =
      (J * A q - A q * J) i j := by
    intro i j
    rw [Ka, h2, h2, Matrix.sub_apply, ← h1 (J * A q), ← h1 (A q * J), ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, sd hJ (Pi.single i 1), dotProduct_comm (A q *ᵥ _)]
    ring
  simp only [Dv, h1, h3]

lemma d_a (hJ : ∀ u v, u ⬝ᵥ J *ᵥ v = -(v ⬝ᵥ J *ᵥ u)) (sk : ∀ z u v, α z u v = -α z v u)
    (x p q r b : Fin n → ℝ) : Dv J α x p q r b + Dv J α x q p r b = 0 := by
  have k : ∀ x u v, Ka J α x u v = -Ka J α x v u := fun x u v => by
    simp only [Ka]; linarith [sk x (J *ᵥ u) v, sk x u (J *ᵥ v)]
  simp only [Dv]
  rw [k x q p, hJ q p]; ring
lemma d_s (hJ : ∀ u v, u ⬝ᵥ J *ᵥ v = -(v ⬝ᵥ J *ᵥ u)) (sk : ∀ z u v, α z u v = -α z v u)
    (x p q r b : Fin n → ℝ) : Dv J α x p q r b - Dv J α x r b p q = 0 := by
  have k : ∀ x u v, Ka J α x u v = -Ka J α x v u := fun x u v => by
    simp only [Ka]; linarith [sk x (J *ᵥ u) v, sk x u (J *ᵥ v)]
  simp only [Dv]
  rw [k x r q, hJ r q, k x b p, hJ b p, k x b q, hJ b q, k x r p, hJ r p]; ring
lemma d_b (hJ : ∀ u v, u ⬝ᵥ J *ᵥ v = -(v ⬝ᵥ J *ᵥ u)) (sk : ∀ z u v, α z u v = -α z v u)
    (x p q r b : Fin n → ℝ) :
    Dv J α x p q r b + Dv J α x q r p b + Dv J α x r p q b = 0 := by
  have k : ∀ x u v, Ka J α x u v = -Ka J α x v u := fun x u v => by
    simp only [Ka]; linarith [sk x (J *ᵥ u) v, sk x u (J *ᵥ v)]
  simp only [Dv]
  rw [k x r q, hJ r q, k x q p, hJ q p, k x r p, hJ r p]; ring
lemma d_t (hJ : ∀ u v, u ⬝ᵥ J *ᵥ v = -(v ⬝ᵥ J *ᵥ u)) (sk : ∀ z u v, α z u v = -α z v u)
    (x y : Fin n → ℝ) : Dv J α x y x x y = 6 * (Ka J α x y x * (y ⬝ᵥ J *ᵥ x)) := by
  have k : ∀ x u v, Ka J α x u v = -Ka J α x v u := fun x u v => by
    simp only [Ka]; linarith [sk x (J *ᵥ u) v, sk x u (J *ᵥ v)]
  have k0 : ∀ x u, Ka J α x u u = 0 := fun x u => by linarith [k x u u]
  have w0 : ∀ u, u ⬝ᵥ J *ᵥ u = 0 := fun u => by linarith [hJ u u]
  simp only [Dv, k0, w0]
  rw [k x x y, hJ x y]; ring

end

section

/-- A quaternionic triple with a cyclic family of rotations. -/
structure Tr (J1 J2 J3 : Matrix (Fin n) (Fin n) ℝ)
    (α : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ) (c1 c2 c3 : ℝ) : Prop where
  m11 : ∀ v, J1 *ᵥ (J1 *ᵥ v) = -v
  m12 : ∀ v, J1 *ᵥ (J2 *ᵥ v) = J3 *ᵥ v
  m13 : ∀ v, J1 *ᵥ (J3 *ᵥ v) = -(J2 *ᵥ v)
  m21 : ∀ v, J2 *ᵥ (J1 *ᵥ v) = -(J3 *ᵥ v)
  m22 : ∀ v, J2 *ᵥ (J2 *ᵥ v) = -v
  m23 : ∀ v, J2 *ᵥ (J3 *ᵥ v) = J1 *ᵥ v
  m31 : ∀ v, J3 *ᵥ (J1 *ᵥ v) = J2 *ᵥ v
  m32 : ∀ v, J3 *ᵥ (J2 *ᵥ v) = -(J1 *ᵥ v)
  m33 : ∀ v, J3 *ᵥ (J3 *ᵥ v) = -v
  g1 : ∀ u v, (J1 *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J1 *ᵥ v)
  g2 : ∀ u v, (J2 *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J2 *ᵥ v)
  g3 : ∀ u v, (J3 *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J3 *ᵥ v)
  sk : ∀ z u v, α z u v = -α z v u
  B : ∀ x p q r b, c1 * Ph J1 α x p q r b + c2 * Ph J2 α x p q r b + c3 * Ph J3 α x p q r b = 0

variable {J1 J2 J3 : Matrix (Fin n) (Fin n) ℝ}
  {α : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ} {c1 c2 c3 : ℝ}

lemma Tr.cyc (h : Tr J1 J2 J3 α c1 c2 c3) : Tr J2 J3 J1 α c2 c3 c1 :=
  ⟨h.m22, h.m23, h.m21, h.m32, h.m33, h.m31, h.m12, h.m13, h.m11, h.g2, h.g3, h.g1, h.sk,
    fun x p q r b => by linarith [h.B x p q r b]⟩

lemma pos {u : Fin n → ℝ} (hu : u ≠ 0) : 0 < u ⬝ᵥ u :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i))
    fun h => hu (dotProduct_self_eq_zero.1 h.symm)

lemma scale {x u : Fin n → ℝ} (hx : x ≠ 0) (hu : u ≠ 0) :
    ∃ t : ℝ, t ≠ 0 ∧ (t • u) ⬝ᵥ (t • u) = x ⬝ᵥ x := by
  have h1 := pos hx
  have h2 := pos hu
  have h3 : 0 < (x ⬝ᵥ x) / (u ⬝ᵥ u) := div_pos h1 h2
  refine ⟨Real.sqrt ((x ⬝ᵥ x) / (u ⬝ᵥ u)), (Real.sqrt_pos.2 h3).ne', ?_⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.mul_self_sqrt h3.le, div_mul_cancel₀ _ h2.ne']

lemma exu (hn : 4 < n) (J1 J2 J3 : Matrix (Fin n) (Fin n) ℝ) {x : Fin n → ℝ} (hx : x ≠ 0) :
    ∃ u : Fin n → ℝ, u ⬝ᵥ u = x ⬝ᵥ x ∧ u ⬝ᵥ x = 0 ∧ u ⬝ᵥ J1 *ᵥ x = 0 ∧ u ⬝ᵥ J2 *ᵥ x = 0 ∧
      u ⬝ᵥ J3 *ᵥ x = 0 := by
  have hk := LinearMap.ker_ne_bot_of_finrank_lt
    (f := (Matrix.of ![x, J1 *ᵥ x, J2 *ᵥ x, J3 *ᵥ x]).mulVecLin) (by simpa using hn)
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 hk
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu
  have h0 : x ⬝ᵥ u = 0 := congrFun hu 0
  have h1 : (J1 *ᵥ x) ⬝ᵥ u = 0 := congrFun hu 1
  have h2 : (J2 *ᵥ x) ⬝ᵥ u = 0 := congrFun hu 2
  have h3 : (J3 *ᵥ x) ⬝ᵥ u = 0 := congrFun hu 3
  rw [dotProduct_comm] at h0 h1 h2 h3
  obtain ⟨t, -, ht⟩ := scale hx hu0
  exact ⟨t • u, ht, by rw [smul_dotProduct, h0, smul_zero], by rw [smul_dotProduct, h1, smul_zero],
    by rw [smul_dotProduct, h2, smul_zero], by rw [smul_dotProduct, h3, smul_zero]⟩

lemma Tr.anti (h : Tr J1 J2 J3 α c1 c2 c3) (x u : Fin n → ℝ) :
    Ka J2 α x (J1 *ᵥ u) u = -Ka J1 α x (J2 *ᵥ u) u := by
  simp only [Ka, h.m21, h.m12, map_neg, LinearMap.neg_apply]
  linarith [h.sk x (J1 *ᵥ u) (J2 *ᵥ u)]

lemma Tr.L1 (h : Tr J1 J2 J3 α c1 c2 c3) (hn : 4 < n) (x : Fin n → ℝ) :
    (c1 + c2) * (c1 * Ka J1 α x (J2 *ᵥ x) x + c2 * Ka J2 α x (J1 *ᵥ x) x) = 0 := by
  by_cases hx : x = 0
  · simp [hx, Ka]
  obtain ⟨u, gu, gux, u1, u2, u3⟩ := exu hn J1 J2 J3 hx
  have a := g12 h.m11 h.m12 h.m13 h.m21 h.m22 h.m23 h.m31 h.m32 h.m33 h.g1 h.g2 h.g3 h.sk h.B
    (pos hx).ne' rfl gu gux u1 u2 u3
  have b := g21 h.m11 h.m12 h.m13 h.m21 h.m22 h.m23 h.m31 h.m32 h.m33 h.g1 h.g2 h.g3 h.sk h.B
    (pos hx).ne' rfl gu gux u1 u2 u3
  rw [h.anti] at a
  rw [h.anti, h.anti] at b
  rw [h.anti]
  linear_combination c2 * a + c1 * b

lemma Tr.gam (h : Tr J1 J2 J3 α c1 c2 c3) (hn : 4 < n) (x : Fin n → ℝ) :
    c1 * Ka J1 α x (J2 *ᵥ x) x + c2 * Ka J2 α x (J1 *ᵥ x) x = 0 := by
  by_cases hx : x = 0
  · simp [hx, Ka]
  obtain ⟨u, gu, gux, u1, u2, u3⟩ := exu hn J1 J2 J3 hx
  have a := r1 h.m11 h.m12 h.m13 h.m21 h.m22 h.m23 h.m31 h.m32 h.m33 h.g1 h.g2 h.g3 h.sk h.B
    (pos hx).ne' rfl gu gux u1 u2 u3
  have b := r2 h.m11 h.m12 h.m13 h.m21 h.m22 h.m23 h.m31 h.m32 h.m33 h.g1 h.g2 h.g3 h.sk h.B
    (pos hx).ne' rfl gu gux u1 u2 u3
  have e1 := h.L1 hn x
  have e2 := h.cyc.L1 hn (J2 *ᵥ x)
  have e3 := h.cyc.cyc.L1 hn (J1 *ᵥ x)
  have e4 := h.anti x x
  generalize Ka J1 α x (J2 *ᵥ x) x = b1 at *
  generalize Ka J2 α x (J1 *ᵥ x) x = b2 at *
  generalize hγ : c1 * b1 + c2 * b2 = γ at *
  have f2 : (c2 + c3) * γ = 0 := by linear_combination (c2 + c3) * a + e2
  have f3 : (c3 + c1) * γ = 0 := by linear_combination (c3 + c1) * b - e3
  have h1 : c1 * γ = 0 := by linear_combination (e1 + f3 - f2) / 2
  have h2 : c2 * γ = 0 := by linear_combination (e1 + f2 - f3) / 2
  have : γ * γ = 0 := by linear_combination (-γ) * hγ + b1 * h1 + b2 * h2
  exact mul_self_eq_zero.1 this

lemma Tr.per (h : Tr J1 J2 J3 α c1 c2 c3) {x u : Fin n → ℝ} (hx : x ≠ 0) (gux : u ⬝ᵥ x = 0)
    (h1 : u ⬝ᵥ J1 *ᵥ x = 0) (h2 : u ⬝ᵥ J2 *ᵥ x = 0) (h3 : u ⬝ᵥ J3 *ᵥ x = 0) :
    c1 * Ka J1 α x u x = 0 := by
  by_cases hu : u = 0
  · simp [hu, Ka]
  obtain ⟨t, ht, gu⟩ := scale hx hu
  have a := OMA.P_wp_osserman_conjecture_R2_H3_R1_H2_R1_H2.QQ.u1 h.m11 h.m12 h.m13 h.m21 h.m22 h.m23 h.m31 h.m32 h.m33 h.g1 h.g2 h.g3 h.sk h.B
    (pos hx).ne' rfl gu (by rw [smul_dotProduct, gux, smul_zero])
    (by rw [smul_dotProduct, h1, smul_zero]) (by rw [smul_dotProduct, h2, smul_zero])
    (by rw [smul_dotProduct, h3, smul_zero])
  refine (mul_eq_zero.1 (?_ : t * _ = 0)).resolve_left ht
  rw [← a]
  simp only [Ka, Matrix.mulVec_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The value of the first structure on a general vector. -/
lemma Tr.val (h : Tr J1 J2 J3 α c1 c2 c3) {x : Fin n → ℝ} (hx : x ≠ 0) (y : Fin n → ℝ) :
    c1 * Ka J1 α x y x * (x ⬝ᵥ x) = c1 * ((y ⬝ᵥ J2 *ᵥ x) * Ka J1 α x (J2 *ᵥ x) x +
      (y ⬝ᵥ J3 *ᵥ x) * Ka J1 α x (J3 *ᵥ x) x) := by
  have hp := (pos hx).ne'
  have w0 : ∀ {J : Matrix (Fin n) (Fin n) ℝ}, (∀ u v, (J *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J *ᵥ v)) →
      x ⬝ᵥ J *ᵥ x = 0 := fun h => by
    have := h x x
    rw [dotProduct_comm] at this
    linarith
  have x1 := w0 h.g1
  have x2 := w0 h.g2
  have x3 := w0 h.g3
  obtain ⟨u, hu⟩ : ∃ u, u = (x ⬝ᵥ x) • y - (y ⬝ᵥ x) • x - (y ⬝ᵥ J1 *ᵥ x) • (J1 *ᵥ x) -
    (y ⬝ᵥ J2 *ᵥ x) • (J2 *ᵥ x) - (y ⬝ᵥ J3 *ᵥ x) • (J3 *ᵥ x) := ⟨_, rfl⟩
  have k := h.per (u := u) hx
    (by simp only [hu, sub_dotProduct, smul_dotProduct, smul_eq_mul, h.g1, h.g2, h.g3, x1, x2, x3]
        ring)
    (by simp only [hu, sub_dotProduct, smul_dotProduct, smul_eq_mul, h.g1, h.g2, h.g3, x1, x2, x3,
          h.m11, h.m21, h.m31, dotProduct_neg]
        ring)
    (by simp only [hu, sub_dotProduct, smul_dotProduct, smul_eq_mul, h.g1, h.g2, h.g3, x1, x2, x3,
          h.m12, h.m22, h.m32, dotProduct_neg]
        ring)
    (by simp only [hu, sub_dotProduct, smul_dotProduct, smul_eq_mul, h.g1, h.g2, h.g3, x1, x2, x3,
          h.m13, h.m23, h.m33, dotProduct_neg]
        ring)
  have s0 : ∀ v, α x v v = 0 := fun v => by linarith [h.sk x v v]
  have k1 : Ka J1 α x (J1 *ᵥ x) x = 0 := by
    simp only [Ka, h.m11, map_neg, LinearMap.neg_apply, s0]; ring
  have k2 : Ka J1 α x x x = 0 := by
    simp only [Ka]; linarith [h.sk x (J1 *ᵥ x) x]
  have k3 : Ka J1 α x u x = (x ⬝ᵥ x) * Ka J1 α x y x - (y ⬝ᵥ x) * Ka J1 α x x x -
      (y ⬝ᵥ J1 *ᵥ x) * Ka J1 α x (J1 *ᵥ x) x - (y ⬝ᵥ J2 *ᵥ x) * Ka J1 α x (J2 *ᵥ x) x -
      (y ⬝ᵥ J3 *ᵥ x) * Ka J1 α x (J3 *ᵥ x) x := by
    simp only [hu, Ka, Matrix.mulVec_sub, Matrix.mulVec_smul, map_sub, map_smul,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [k3, k1, k2] at k
  linear_combination k

lemma Tr.jac (h : Tr J1 J2 J3 α c1 c2 c3) (hn : 4 < n) (x y : Fin n → ℝ) :
    c1 * (Ka J1 α x y x * (y ⬝ᵥ J1 *ᵥ x)) + c2 * (Ka J2 α x y x * (y ⬝ᵥ J2 *ᵥ x)) +
      c3 * (Ka J3 α x y x * (y ⬝ᵥ J3 *ᵥ x)) = 0 := by
  by_cases hx : x = 0
  · simp [hx, Ka]
  refine (mul_eq_zero.1 (?_ : (x ⬝ᵥ x) * _ = 0)).resolve_left (pos hx).ne'
  linear_combination (y ⬝ᵥ J1 *ᵥ x) * h.val hx y + (y ⬝ᵥ J2 *ᵥ x) * h.cyc.val hx y +
    (y ⬝ᵥ J3 *ᵥ x) * h.cyc.cyc.val hx y +
    (y ⬝ᵥ J1 *ᵥ x) * (y ⬝ᵥ J2 *ᵥ x) * h.gam hn x +
    (y ⬝ᵥ J2 *ᵥ x) * (y ⬝ᵥ J3 *ᵥ x) * h.cyc.gam hn x +
    (y ⬝ᵥ J3 *ᵥ x) * (y ⬝ᵥ J1 *ᵥ x) * h.cyc.cyc.gam hn x

lemma main3 (hn : 4 < n) (a1 : J1.transpose = -J1) (a2 : J2.transpose = -J2)
    (b1 : J1 * J1 = -1) (b2 : J2 * J2 = -1) (b3 : J1 * J2 = -(J2 * J1)) (e : J3 = J1 * J2)
    {A : Fin n → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ q, (A q).transpose = -A q)
    {D : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ}
    (hD : ∀ q i j k l, D q i j k l =
      c1 * ((J1 * A q - A q * J1) i l * J1 j k + J1 i l * (J1 * A q - A q * J1) j k -
        ((J1 * A q - A q * J1) j l * J1 i k + J1 j l * (J1 * A q - A q * J1) i k) -
        2 * ((J1 * A q - A q * J1) i j * J1 k l + J1 i j * (J1 * A q - A q * J1) k l)) +
      c2 * ((J2 * A q - A q * J2) i l * J2 j k + J2 i l * (J2 * A q - A q * J2) j k -
        ((J2 * A q - A q * J2) j l * J2 i k + J2 j l * (J2 * A q - A q * J2) i k) -
        2 * ((J2 * A q - A q * J2) i j * J2 k l + J2 i j * (J2 * A q - A q * J2) k l)) +
      c3 * ((J3 * A q - A q * J3) i l * J3 j k + J3 i l * (J3 * A q - A q * J3) j k -
        ((J3 * A q - A q * J3) j l * J3 i k + J3 j l * (J3 * A q - A q * J3) i k) -
        2 * ((J3 * A q - A q * J3) i j * J3 k l + J3 i j * (J3 * A q - A q * J3) k l)))
    (hB : ∀ q i j k l, D q i j k l + D i j q k l + D j q i k l = 0) (q i j k l : Fin n) :
    D q i j k l = 0 := by
  obtain ⟨α, hα⟩ := form A
  have a3 : J3.transpose = -J3 := by
    rw [e, Matrix.transpose_mul, a1, a2, neg_mul_neg, b3, neg_neg]
  have m31 : J3 * J1 = J2 := by
    rw [e, b3, neg_mul, mul_assoc, b1]; simp
  have m13 : J1 * J3 = -J2 := by rw [e, ← mul_assoc, b1]; simp
  have m23 : J2 * J3 = J1 := by
    rw [e, b3, mul_neg, ← mul_assoc, b2]; simp
  have m32 : J3 * J2 = -J1 := by rw [e, mul_assoc, b2]; simp
  have m33 : J3 * J3 = -1 := by
    calc J3 * J3 = J3 * J1 * J2 := by rw [mul_assoc, ← e]
      _ = -1 := by rw [m31, b2]
  have m21 : J2 * J1 = -J3 := by rw [e, b3, neg_neg]
  have gg : ∀ {J : Matrix (Fin n) (Fin n) ℝ}, J.transpose = -J →
      ∀ u v, (J *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ J *ᵥ v) := fun hJ u v => by
    rw [dotProduct_comm]; exact sd hJ v u
  have sk : ∀ z u v, α z u v = -α z v u := fun z u v => by
    rw [hα, hα, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [sd (hA l) u v]; ring
  have dG : ∀ q i j k l, c1 * Dv J1 α (Pi.single q 1) (Pi.single i 1) (Pi.single j 1)
      (Pi.single k 1) (Pi.single l 1) + c2 * Dv J2 α (Pi.single q 1) (Pi.single i 1)
      (Pi.single j 1) (Pi.single k 1) (Pi.single l 1) + c3 * Dv J3 α (Pi.single q 1)
      (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) (Pi.single l 1) = D q i j k l := by
    intro q i j k l
    rw [dbasis a1 hα, dbasis a2 hα, dbasis a3 hα, hD]
  have hT : Tr J1 J2 J3 α c1 c2 c3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, gg a1, gg a2, gg a3, sk, ?_⟩
    · intro v; rw [Matrix.mulVec_mulVec, b1, Matrix.neg_mulVec, Matrix.one_mulVec]
    · intro v; rw [Matrix.mulVec_mulVec, ← e]
    · intro v; rw [Matrix.mulVec_mulVec, m13, Matrix.neg_mulVec]
    · intro v; rw [Matrix.mulVec_mulVec, m21, Matrix.neg_mulVec]
    · intro v; rw [Matrix.mulVec_mulVec, b2, Matrix.neg_mulVec, Matrix.one_mulVec]
    · intro v; rw [Matrix.mulVec_mulVec, m23]
    · intro v; rw [Matrix.mulVec_mulVec, m31]
    · intro v; rw [Matrix.mulVec_mulVec, m32, Matrix.neg_mulVec]
    · intro v; rw [Matrix.mulVec_mulVec, m33, Matrix.neg_mulVec, Matrix.one_mulVec]
    · simp only [ph_eq]
      refine ext5 (F := fun x p q r b =>
        c1 * (Dv J1 α x p q r b + Dv J1 α p q x r b + Dv J1 α q x p r b) +
        c2 * (Dv J2 α x p q r b + Dv J2 α p q x r b + Dv J2 α q x p r b) +
        c3 * (Dv J3 α x p q r b + Dv J3 α p q x r b + Dv J3 α q x p r b))
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      iterate 5 (intros; simp only [dv1, dv2, dv3, dv4, dv5]; ring)
      iterate 5 (intros; simp only [ds1, ds2, ds3, ds4, ds5]; ring)
      intro l i j k b
      have := hB l i j k b
      rw [← dG, ← dG, ← dG] at this
      linear_combination this
  have w1 := sd a1
  have w2 := sd a2
  have w3 := sd a3
  rw [← dG]
  refine polar (G := fun x p q r b => c1 * Dv J1 α x p q r b + c2 * Dv J2 α x p q r b +
    c3 * Dv J3 α x p q r b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
  · intros; simp only [dv1]; ring
  · intros; simp only [dv2]; ring
  · intros; simp only [dv3]; ring
  · intros; simp only [dv4]; ring
  · intros; simp only [dv5]; ring
  · intro x p q r b
    linear_combination c1 * d_a w1 sk x p q r b + c2 * d_a w2 sk x p q r b +
      c3 * d_a w3 sk x p q r b
  · intro x p q r b
    linear_combination c1 * d_s w1 sk x p q r b + c2 * d_s w2 sk x p q r b +
      c3 * d_s w3 sk x p q r b
  · intro x p q r b
    linear_combination c1 * d_b w1 sk x p q r b + c2 * d_b w2 sk x p q r b +
      c3 * d_b w3 sk x p q r b
  · intro x p q r b
    have := hT.B x p q r b
    simp only [ph_eq] at this
    linear_combination this
  · intro x y
    simp only [d_t w1 sk, d_t w2 sk, d_t w3 sk]
    linear_combination 6 * hT.jac hn x y

lemma final (hn : 4 < n) {c : Fin 3 → ℝ} {J : Fin 3 → Matrix (Fin n) (Fin n) ℝ}
    {A : Fin n → Matrix (Fin n) (Fin n) ℝ} {D : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ}
    (hJ1 : ∀ s, (J s).transpose = -J s) (hJ2 : ∀ s, J s * J s = -1)
    (hJ3 : ∀ s t, s ≠ t → J s * J t = -(J t * J s))
    (hq : ∃ s t r, s ≠ t ∧ t ≠ r ∧ s ≠ r ∧ (J s * J t = J r ∨ J s * J t = -J r))
    (hA : ∀ q, (A q).transpose = -A q)
    (hD : ∀ q i j k l, D q i j k l =
        ∑ s, c s * ((J s * A q - A q * J s) i l * J s j k + J s i l * (J s * A q - A q * J s) j k -
          ((J s * A q - A q * J s) j l * J s i k + J s j l * (J s * A q - A q * J s) i k) -
          2 * ((J s * A q - A q * J s) i j * J s k l + J s i j * (J s * A q - A q * J s) k l)))
    (hB : ∀ q i j k l, D q i j k l + D i j q k l + D j q i k l = 0) :
    ∀ q i j k l, D q i j k l = 0 := by
  obtain ⟨s, t, r, hst, htr, hsr, h⟩ := hq
  have hu : ∀ s t r : Fin 3, s ≠ t → t ≠ r → s ≠ r → (Finset.univ : Finset (Fin 3)) = {s, t, r} := by
    decide
  have hs : ∀ f : Fin 3 → ℝ, ∑ s, f s = f s + f t + f r := fun f => by
    rw [hu s t r hst htr hsr, Finset.sum_insert (by simp [hst, hsr]),
      Finset.sum_insert (by simp [htr]), Finset.sum_singleton, add_assoc]
  refine main3 (c1 := c s) (c2 := c t) (c3 := c r) (J1 := J s) (J2 := J t) (J3 := J s * J t) hn
    (hJ1 s) (hJ1 t) (hJ2 s) (hJ2 t) (hJ3 s t hst) rfl hA (fun q i j k l => ?_) hB
  rw [hD, hs]
  rcases h with h | h
  · rw [h]
  · rw [h]
    simp only [neg_mul, mul_neg, Matrix.sub_apply, Matrix.neg_apply]
    ring

end

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H2_R1_H2.QQ

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H2_R1_H2

open scoped BigOperators
open Matrix

variable {n m : ℕ}

/-- The action of a skew matrix on a Clifford curvature tensor. -/
lemma act_phi {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = -A) (a : ℝ) (c : Fin m → ℝ)
    (J : Fin m → Matrix (Fin n) (Fin n) ℝ) {R : Fin n → Fin n → Fin n → Fin n → ℝ}
    (hR : ∀ i j k l, R i j k l = a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
        (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
        ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)))
    (i j k l : Fin n) :
    ∑ w, (A w i * R w j k l + A w j * R i w k l + A w k * R i j w l + A w l * R i j k w) =
      ∑ s, c s * ((J s * A - A * J s) i l * J s j k + J s i l * (J s * A - A * J s) j k -
        ((J s * A - A * J s) j l * J s i k + J s j l * (J s * A - A * J s) i k) -
        2 * ((J s * A - A * J s) i j * J s k l + J s i j * (J s * A - A * J s) k l)) := by
  have sk : ∀ i j, A i j = -A j i := fun i j => by
    have := congrFun (congrFun hA j) i
    simpa using this
  have e1 : ∀ (M : Matrix (Fin n) (Fin n) ℝ) i l, ∑ w, A w i * M w l + ∑ w, A w l * M i w =
      (M * A - A * M) i l := by
    intro M i l
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    rw [add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · exact Finset.sum_congr rfl fun w _ => by rw [sk w i]; ring
  have e2 : ∀ i l, ∑ w, A w i * (if w = l then (1 : ℝ) else 0) +
      ∑ w, A w l * (if i = w then 1 else 0) = 0 := by
    intro i l
    simp [sk l i]
  have h0 : ∑ w, (A w i * R w j k l + A w j * R i w k l + A w k * R i j w l + A w l * R i j k w) =
      a * ((∑ w, A w i * (if w = l then (1 : ℝ) else 0) + ∑ w, A w l * (if i = w then 1 else 0)) *
          (if j = k then 1 else 0) +
        (if i = l then 1 else 0) * (∑ w, A w j * (if w = k then (1 : ℝ) else 0) +
          ∑ w, A w k * (if j = w then 1 else 0)) -
        ((∑ w, A w j * (if w = l then (1 : ℝ) else 0) + ∑ w, A w l * (if j = w then 1 else 0)) *
          (if i = k then 1 else 0) +
        (if j = l then 1 else 0) * (∑ w, A w i * (if w = k then (1 : ℝ) else 0) +
          ∑ w, A w k * (if i = w then 1 else 0)))) +
      ∑ s, c s * ((∑ w, A w i * J s w l + ∑ w, A w l * J s i w) * J s j k +
        J s i l * (∑ w, A w j * J s w k + ∑ w, A w k * J s j w) -
        ((∑ w, A w j * J s w l + ∑ w, A w l * J s j w) * J s i k +
        J s j l * (∑ w, A w i * J s w k + ∑ w, A w k * J s i w)) -
        2 * ((∑ w, A w i * J s w j + ∑ w, A w j * J s i w) * J s k l +
        J s i j * (∑ w, A w k * J s w l + ∑ w, A w l * J s k w))) := by
    simp only [← Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m))), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [hR, mul_add, Finset.mul_sum]
    have e4 : ∀ p q r t x y z v : ℝ, p + x + (q + y) + (r + z) + (t + v) =
      (p + q + r + t) + (x + y + z + v) := by intros; ring
    rw [e4]
    congr 1
    · ring
    · simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
  rw [h0]
  simp only [e2, e1]
  simp

lemma lin0 {f : (Fin n → ℝ) →ₗ[ℝ] ℝ} (h : ∀ i, f (Pi.single i 1) = 0) (x : Fin n → ℝ) :
    f x = 0 := by
  have : f = 0 := LinearMap.pi_ext' fun i => by
    ext
    simpa using h i
  rw [this, LinearMap.zero_apply]

lemma lin1 {f : (Fin n → ℝ) → ℝ} (ha : ∀ x y, f (x + y) = f x + f y)
    (hs : ∀ (r : ℝ) x, f (r • x) = r * f x) (h : ∀ i, f (Pi.single i 1) = 0) (x : Fin n → ℝ) :
    f x = 0 :=
  lin0 (f := { toFun := f, map_add' := ha, map_smul' := hs }) h x

lemma ext5 {F : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (a1 : ∀ x y p q r b, F (x + y) p q r b = F x p q r b + F y p q r b)
    (a2 : ∀ x p y q r b, F x (p + y) q r b = F x p q r b + F x y q r b)
    (a3 : ∀ x p q y r b, F x p (q + y) r b = F x p q r b + F x p y r b)
    (a4 : ∀ x p q r y b, F x p q (r + y) b = F x p q r b + F x p q y b)
    (a5 : ∀ x p q r b y, F x p q r (b + y) = F x p q r b + F x p q r y)
    (s1 : ∀ (t : ℝ) x p q r b, F (t • x) p q r b = t * F x p q r b)
    (s2 : ∀ (t : ℝ) x p q r b, F x (t • p) q r b = t * F x p q r b)
    (s3 : ∀ (t : ℝ) x p q r b, F x p (t • q) r b = t * F x p q r b)
    (s4 : ∀ (t : ℝ) x p q r b, F x p q (t • r) b = t * F x p q r b)
    (s5 : ∀ (t : ℝ) x p q r b, F x p q r (t • b) = t * F x p q r b)
    (h : ∀ l i j k w, F (Pi.single l 1) (Pi.single i 1) (Pi.single j 1) (Pi.single k 1)
      (Pi.single w 1) = 0) (x p q r b : Fin n → ℝ) : F x p q r b = 0 :=
  lin1 (f := fun x => F x p q r b) (fun _ _ => a1 _ _ _ _ _ _) (fun _ _ => s1 _ _ _ _ _ _)
    (fun l => lin1 (f := fun p => F _ p q r b) (fun _ _ => a2 _ _ _ _ _ _)
      (fun _ _ => s2 _ _ _ _ _ _)
      (fun i => lin1 (f := fun q => F _ _ q r b) (fun _ _ => a3 _ _ _ _ _ _)
        (fun _ _ => s3 _ _ _ _ _ _)
        (fun j => lin1 (f := fun r => F _ _ _ r b) (fun _ _ => a4 _ _ _ _ _ _)
          (fun _ _ => s4 _ _ _ _ _ _)
          (fun k => lin1 (f := fun b => F _ _ _ _ b) (fun _ _ => a5 _ _ _ _ _ _)
            (fun _ _ => s5 _ _ _ _ _ _) (fun w => h l i j k w) b) r) q) p) x

/-- The cyclic identity for one complex structure, on vectors. -/
lemma vec (J : Matrix (Fin n) (Fin n) ℝ) (K : Fin n → Matrix (Fin n) (Fin n) ℝ)
    {D : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ}
    (hD : ∀ q i j k l, D q i j k l = K q i l * J j k + J i l * K q j k -
        (K q j l * J i k + J j l * K q i k) - 2 * (K q i j * J k l + J i j * K q k l))
    (hB : ∀ q i j k l, D q i j k l + D i j q k l + D j q i k l = 0) :
    ∃ (w : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ)
      (κ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ),
      (∀ u v, w u v = u ⬝ᵥ J *ᵥ v) ∧ (∀ x u v, κ x u v = ∑ l, x l * (u ⬝ᵥ K l *ᵥ v)) ∧
      ∀ x p q r b, (κ x p b * w q r + w p b * κ x q r - (κ x q b * w p r + w q b * κ x p r) -
          2 * (κ x p q * w r b + w p q * κ x r b)) +
        (κ p q b * w x r + w q b * κ p x r - (κ p x b * w q r + w x b * κ p q r) -
          2 * (κ p q x * w r b + w q x * κ p r b)) +
        (κ q x b * w p r + w x b * κ q p r - (κ q p b * w x r + w p b * κ q x r) -
          2 * (κ q x p * w r b + w x p * κ q r b)) = 0 := by
  obtain ⟨w, hw⟩ : ∃ w : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ, ∀ u v, w u v = u ⬝ᵥ J *ᵥ v :=
    ⟨Matrix.toBilin' J, fun u v => Matrix.toBilin'_apply' J u v⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ,
      ∀ x u v, κ x u v = ∑ l, x l * (u ⬝ᵥ K l *ᵥ v) := by
    refine ⟨∑ l, (LinearMap.proj l : (Fin n → ℝ) →ₗ[ℝ] ℝ).smulRight (Matrix.toBilin' (K l)),
      fun x u v => ?_⟩
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun l _ => congrArg _ (Matrix.toBilin'_apply' (K l) u v)
  refine ⟨w, κ, hw, hκ, ?_⟩
  have w1 : ∀ i j, w (Pi.single i 1) (Pi.single j 1) = J i j := fun i j => by
    rw [hw]; simp
  have k1 : ∀ l i j, κ (Pi.single l 1) (Pi.single i 1) (Pi.single j 1) = K l i j :=
    fun l i j => by
      rw [hκ]
      simp [Pi.single_apply]
  refine ext5 (F := fun x p q r b =>
      (κ x p b * w q r + w p b * κ x q r - (κ x q b * w p r + w q b * κ x p r) -
          2 * (κ x p q * w r b + w p q * κ x r b)) +
        (κ p q b * w x r + w q b * κ p x r - (κ p x b * w q r + w x b * κ p q r) -
          2 * (κ p q x * w r b + w q x * κ p r b)) +
        (κ q x b * w p r + w x b * κ q p r - (κ q p b * w x r + w p b * κ q x r) -
          2 * (κ q x p * w r b + w x p * κ q r b))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  iterate 5 (intros; simp only [map_add, LinearMap.add_apply]; ring)
  iterate 5 (intros; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
  intro l i j k b
  simp only [w1, k1]
  have h := hB l i j k b
  simp only [hD] at h
  exact h

/-- One complex structure: the cyclic identity forces K to vanish. -/
lemma one {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.transpose = -J) (hJJ : J * J = -1)
    {K : Fin n → Matrix (Fin n) (Fin n) ℝ} (hK : ∀ q, (K q).transpose = -K q)
    (hKJ : ∀ q, K q * J = -(J * K q)) {D : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ}
    (hD : ∀ q i j k l, D q i j k l = K q i l * J j k + J i l * K q j k -
        (K q j l * J i k + J j l * K q i k) - 2 * (K q i j * J k l + J i j * K q k l))
    (hB : ∀ q i j k l, D q i j k l + D i j q k l + D j q i k l = 0) (q : Fin n) : K q = 0 := by
  obtain ⟨w, κ, hw, hκ, B⟩ := vec J K hD hB
  have sd : ∀ {A : Matrix (Fin n) (Fin n) ℝ}, A.transpose = -A → ∀ u v,
      u ⬝ᵥ A *ᵥ v = -(v ⬝ᵥ A *ᵥ u) := by
    intro A hA u v
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, Matrix.neg_mulVec,
      neg_dotProduct, dotProduct_comm]
  have ws : ∀ u v, w u v = -w v u := fun u v => by rw [hw, hw]; exact sd hJ u v
  have ks : ∀ x u v, κ x u v = -κ x v u := fun x u v => by
    rw [hκ, hκ, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [sd (hK l) u v]; ring
  have wJ : ∀ u v, w u (J *ᵥ v) = -(u ⬝ᵥ v) := fun u v => by
    rw [hw, Matrix.mulVec_mulVec, hJJ, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg]
  have kJ : ∀ x u v, κ x u (J *ᵥ v) = κ x (J *ᵥ u) v := fun x u v => by
    rw [hκ, hκ]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    rw [Matrix.mulVec_mulVec, hKJ, Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec,
      sd hJ u, neg_neg, dotProduct_comm]
  have k0 : ∀ x u, κ x u u = 0 := fun x u => by linarith [ks x u u]
  have w0 : ∀ u, w u u = 0 := fun u => by linarith [ws u u]
  have kJ0 : ∀ x u, κ x u (J *ᵥ u) = 0 := fun x u => by linarith [kJ x u u, ks x u (J *ᵥ u)]
  have pos : ∀ u : Fin n → ℝ, u ≠ 0 → u ⬝ᵥ u ≠ 0 := fun u hu h => hu (dotProduct_self_eq_zero.1 h)
  -- the diagonal part vanishes
  have d1 : ∀ x u, u ⬝ᵥ x = 0 → w u x = 0 → κ x u x = 0 := by
    intro x u h1 h2
    by_cases hu : u = 0
    · rw [hu]; simp
    have h := B (J *ᵥ u) x u u x
    have e1 := ws x u
    have e2 := wJ x u
    have e3 := wJ u u
    have e4 := ws (J *ᵥ u) x
    have e5 := ws (J *ᵥ u) u
    have e6 := w0 x
    have e7 := w0 u
    rw [dotProduct_comm] at h1
    rw [h1, neg_zero] at e2
    rw [h2, neg_zero] at e1
    rw [e2, neg_zero] at e4
    rw [e3, neg_neg] at e5
    have e8 := ks x u x
    simp only [e1, e2, e3, e4, e5, e6, e7, h2, k0] at h
    have h3 : κ x u x * (u ⬝ᵥ u) = 0 := by linarith
    exact (mul_eq_zero.1 h3).resolve_right (pos u hu)
  have d2 : ∀ x u, κ x u x = 0 := by
    intro x u
    by_cases hx : x = 0
    · rw [hx]; simp
    have hp := pos x hx
    have h := d1 x (u - ((u ⬝ᵥ x) / (x ⬝ᵥ x)) • x - ((w u x) / (x ⬝ᵥ x)) • (J *ᵥ x)) (by
        have e1 : J *ᵥ x ⬝ᵥ x = 0 := by
          rw [dotProduct_comm, ← hw]; exact w0 x
        rw [sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct, e1]
        simp only [smul_eq_mul]
        field_simp
        ring) (by
        have e1 : w (J *ᵥ x) x = x ⬝ᵥ x := by rw [ws, wJ, neg_neg]
        simp only [map_sub, map_smul, LinearMap.sub_apply,
          LinearMap.smul_apply, smul_eq_mul, e1, w0]
        rw [div_mul_cancel₀ _ hp]
        ring)
    have e1 : κ x (J *ᵥ x) x = 0 := by rw [ks, kJ0, neg_zero]
    simpa only [map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, e1, k0, mul_zero, sub_zero] using h
  have d3 : ∀ x y u, κ x u y = -κ y u x := by
    intro x y u
    have h := d2 (x + y) u
    simp only [map_add, LinearMap.add_apply, d2] at h
    linarith
  -- the totally skew part vanishes
  have d4 : ∀ z u x, κ z u x * w u x = 0 := by
    intro z u x
    have h := B z x u u x
    have e1 := ws x u
    have e2 := ks z x u
    have e3 : κ x u z = -κ z u x := d3 x z u
    have e4 : κ x z u = κ z u x := by rw [ks, e3, neg_neg]
    have e5 : κ u z x = -κ z u x := by rw [ks, d3 u z x, e2, neg_neg]
    have e9 := d2 x u
    have e10 := d2 u x
    have e11 : κ u u x = 0 := by rw [ks, e10, neg_zero]
    simp only [k0, w0, e1, e2, e3, e4, e5, e9, e10, e11] at h
    linarith
  have d5 : ∀ z u x, κ z u x = 0 := by
    intro z u x
    by_cases hu : u = 0
    · rw [hu]; simp
    have h1 := d4 z u x
    have h2 := d4 z u (x + J *ᵥ u)
    simp only [map_add, kJ0, wJ, add_zero] at h2
    have h3 : κ z u x * (u ⬝ᵥ u) = 0 := by linarith
    exact (mul_eq_zero.1 h3).resolve_right (pos u hu)
  ext i j
  have h := d5 (Pi.single q 1) (Pi.single i 1) (Pi.single j 1)
  rw [hκ] at h
  simpa [Pi.single_apply] using h


theorem gen (hn : 4 < n) (hnm : 3 * m < n) {a : ℝ} {c : Fin m → ℝ}
    {J : Fin m → Matrix (Fin n) (Fin n) ℝ} {R : Fin n → Fin n → Fin n → Fin n → ℝ}
    {A : Fin n → Matrix (Fin n) (Fin n) ℝ} {D : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ}
    (hJ1 : ∀ s, (J s).transpose = -J s) (hJ2 : ∀ s, J s * J s = -1)
    (hJ3 : ∀ s t, s ≠ t → J s * J t = -(J t * J s))
    (hR : ∀ i j k l, R i j k l =
          a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
            (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
          ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)))
    (hA : ∀ q, (A q).transpose = -A q)
    (hD : ∀ q i j k l, D q i j k l =
        ∑ p, (A q p i * R p j k l + A q p j * R i p k l + A q p k * R i j p l + A q p l * R i j k p))
    (hB : ∀ q i j k l, D q i j k l + D i j q k l + D j q i k l = 0) :
    ∀ q i j k l, D q i j k l = 0 := by
  have hD' := fun q i j k l => (hD q i j k l).trans (act_phi (hA q) a c J hR i j k l)
  have hs : m = 0 ∨ m = 1 ∨ m = 2 ∨ 3 ≤ m := by omega
  rcases hs with rfl | rfl | rfl | hm
  · intro q i j k l
    rw [hD']
    simp
  · by_cases hc : c 0 = 0
    · intro q i j k l
      rw [hD']
      simp [hc]
    · have hK := one (hJ1 0) (hJ2 0) (K := fun q => J 0 * A q - A q * J 0)
        (fun q => by
          simp only [Matrix.transpose_sub, Matrix.transpose_mul, hA, hJ1]
          noncomm_ring)
        (fun q => by
          calc (J 0 * A q - A q * J 0) * J 0 = J 0 * A q * J 0 - A q * (J 0 * J 0) := by
                noncomm_ring
            _ = -((J 0 * J 0) * A q - J 0 * A q * J 0) := by rw [hJ2]; noncomm_ring
            _ = -(J 0 * (J 0 * A q - A q * J 0)) := by noncomm_ring)
        (D := fun q i j k l => (c 0)⁻¹ * D q i j k l)
        (fun q i j k l => by
          simp only [hD', Fin.sum_univ_one]
          rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul])
        (fun q i j k l => by linear_combination (c 0)⁻¹ * hB q i j k l)
      intro q i j k l
      simp only [hD', Fin.sum_univ_one, hK q]
      simp
  · have h01 : J 0 * J 1 = -(J 1 * J 0) := hJ3 0 1 (by decide)
    have e0 : J 0 * (J 0 * J 1) = -J 1 := by rw [← mul_assoc, hJ2]; simp
    have e1 : (J 0 * J 1) * J 0 = J 1 := by
      rw [h01, neg_mul, mul_assoc, hJ2]; simp
    have e2 : J 1 * (J 0 * J 1) = J 0 := by
      rw [h01, mul_neg, ← mul_assoc, hJ2]; simp
    have e3 : (J 0 * J 1) * J 1 = -J 0 := by rw [mul_assoc, hJ2]; simp
    refine QQ.final hn (c := ![c 0, c 1, 0]) (J := ![J 0, J 1, J 0 * J 1]) (A := A) (D := D) ?_ ?_ ?_
      ⟨0, 1, 2, by decide, by decide, by decide, Or.inl rfl⟩ hA ?_ hB
    · intro s
      fin_cases s
      · exact hJ1 0
      · exact hJ1 1
      · change (J 0 * J 1).transpose = -(J 0 * J 1)
        rw [Matrix.transpose_mul, hJ1, hJ1, neg_mul_neg, h01, neg_neg]
    · intro s
      fin_cases s
      · exact hJ2 0
      · exact hJ2 1
      · change (J 0 * J 1) * (J 0 * J 1) = -1
        rw [← mul_assoc, e1, hJ2]
    · intro s t hst
      fin_cases s <;> fin_cases t
      · exact absurd rfl hst
      · exact h01
      · change J 0 * (J 0 * J 1) = -((J 0 * J 1) * J 0)
        rw [e0, e1]
      · exact hJ3 1 0 (by decide)
      · exact absurd rfl hst
      · change J 1 * (J 0 * J 1) = -((J 0 * J 1) * J 1)
        rw [e2, e3, neg_neg]
      · change (J 0 * J 1) * J 0 = -(J 0 * (J 0 * J 1))
        rw [e0, e1, neg_neg]
      · change (J 0 * J 1) * J 1 = -(J 1 * (J 0 * J 1))
        rw [e2, e3]
      · exact absurd rfl hst
    · intro q i j k l
      rw [hD', Fin.sum_univ_two, Fin.sum_univ_three]
      simp
  · by_cases hq : m = 3 → ∀ s t r, s ≠ t → t ≠ r → s ≠ r → J s * J t ≠ J r ∧ J s * J t ≠ -J r
    · exact CC.fin_main hnm hm hJ1 hJ2 hJ3 hq hA hD' hB
    · push Not at hq
      obtain ⟨rfl, s, t, r, hst, htr, hsr, h⟩ := hq
      refine QQ.final hn (c := c) (J := J) (A := A) (D := D) hJ1 hJ2 hJ3 ⟨s, t, r, hst, htr, hsr, ?_⟩ hA hD' hB
      by_cases h' : J s * J t = J r
      · exact Or.inl h'
      · exact Or.inr (h h')


end OMA.P_wp_osserman_conjecture_R2_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1_H2_R1.H2 := by
  intro m a c J R A D hm hJ1 hJ2 hJ3 hR hA hD hB
  exact OMA.P_wp_osserman_conjecture_R2_H3_R1_H2_R1_H2.gen (by norm_num) (by omega) hJ1 hJ2 hJ3 hR hA hD hB
