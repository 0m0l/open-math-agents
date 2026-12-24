import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

/-
At least three anticommuting complex structures J_s, not a quaternionic triple, in even dimension
n >= 6 with n different from 8 and 16: a cyclic family of infinitesimal rotations is zero.

1. Dimension (DD.bound): commuting involutions built from triples of structures give
   4 | n, 8 | n for m >= 4 and n >= 16 (m - 7) for m >= 8, hence 3 m < n.
2. For 3 m < n the rotated structure K_s(x) x lies in the span of the J_t x, with coefficients
   b_st(x) that are linear in x.
3. The cyclic identity then fixes each K_s by the symmetric part S_st = b_st + b_ts.
4. K_s anticommutes with J_s. This forces S = 0 when the structures are not a quaternionic triple.
5. The derived Jacobi operators vanish, and a polarization gives D = 0.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H3_R1_H2.CC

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

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H3_R1_H2.CC

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H3_R1_H2.DD

open Module
open scoped Quaternion

variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- A quaternionic space has real dimension divisible by four. -/
lemma four (I K : Module.End ℝ V) (h1 : I * I = -1) (h2 : K * K = -1) (h3 : I * K = -(K * I)) :
    4 ∣ finrank ℝ V := by
  let q : QuaternionAlgebra.Basis (Module.End ℝ V) (-1 : ℝ) 0 (-1) :=
    { i := I, j := K, k := I * K,
      i_mul_i := by rw [h1]; simp
      j_mul_j := by rw [h2]; simp
      i_mul_j := rfl
      j_mul_i := by rw [h3]; simp }
  let φ : ℍ[ℝ] →ₐ[ℝ] Module.End ℝ V := q.liftHom
  letI : Module ℍ[ℝ] V := Module.compHom V φ.toRingHom
  have hs : ∀ (a : ℍ[ℝ]) (v : V), a • v = φ a v := fun _ _ => rfl
  haveI : IsScalarTower ℝ ℍ[ℝ] V := ⟨fun r a v => by rw [hs, hs, map_smul]; rfl⟩
  have := Module.finrank_mul_finrank ℝ ℍ[ℝ] V
  rw [Quaternion.finrank_eq_four] at this
  exact ⟨_, this.symm⟩

/-- A quaternionic pair that commutes with a projection. -/
lemma four_range (I K P : Module.End ℝ V) (h1 : I * I = -1) (h2 : K * K = -1)
    (h3 : I * K = -(K * I)) (p1 : I * P = P * I) (p2 : K * P = P * K) :
    4 ∣ finrank ℝ (LinearMap.range P) := by
  have r1 : ∀ x ∈ LinearMap.range P, I x ∈ LinearMap.range P := by
    rintro _ ⟨y, rfl⟩
    exact ⟨I y, (LinearMap.congr_fun p1 y).symm⟩
  have r2 : ∀ x ∈ LinearMap.range P, K x ∈ LinearMap.range P := by
    rintro _ ⟨y, rfl⟩
    exact ⟨K y, (LinearMap.congr_fun p2 y).symm⟩
  refine four (I.restrict r1) (K.restrict r2) ?_ ?_ ?_
  · ext x; exact LinearMap.congr_fun h1 (x : V)
  · ext x; exact LinearMap.congr_fun h2 (x : V)
  · ext x; exact LinearMap.congr_fun h3 (x : V)

lemma tr0 (P E U : Module.End ℝ V) (h1 : U * U = -1) (h2 : U * P = P * U)
    (h3 : U * E = -(E * U)) : LinearMap.trace ℝ V (P * E) = 0 := by
  have a : LinearMap.trace ℝ V (U * (P * E * U)) = LinearMap.trace ℝ V (P * E * U * U) :=
    LinearMap.trace_mul_comm ℝ _ _
  have b : U * (P * E * U) = P * E := by
    calc U * (P * E * U) = (U * P) * E * U := by noncomm_ring
      _ = P * (U * E) * U := by rw [h2]; noncomm_ring
      _ = -(P * E * (U * U)) := by rw [h3]; noncomm_ring
      _ = P * E := by rw [h1]; simp
  have c : P * E * U * U = -(P * E) := by rw [mul_assoc, h1]; simp
  rw [b, c, map_neg] at a
  linarith

lemma rk (P : Module.End ℝ V) (h : P * P = P) :
    LinearMap.trace ℝ V P = (finrank ℝ (LinearMap.range P) : ℝ) :=
  (LinearMap.IsIdempotentElem.isProj_range P h).trace

/-- One halving step. -/
lemma halve (P E U : Module.End ℝ V) (hP : P * P = P) (hE : E * E = 1) (hPE : E * P = P * E)
    (h1 : U * U = -1) (h2 : U * P = P * U) (h3 : U * E = -(E * U)) :
    ∃ Q : Module.End ℝ V, Q * Q = Q ∧
      finrank ℝ (LinearMap.range P) = 2 * finrank ℝ (LinearMap.range Q) ∧
      ∀ X : Module.End ℝ V, X * P = P * X → X * E = E * X → X * Q = Q * X := by
  have e1 : P * E * (P * E) = P := by
    calc P * E * (P * E) = P * (E * P) * E := by noncomm_ring
      _ = P * P * (E * E) := by rw [hPE]; noncomm_ring
      _ = P := by rw [hP, hE, mul_one]
  have e2 : P * (P * E) = P * E := by rw [← mul_assoc, hP]
  have e3 : P * E * P = P * E := by rw [mul_assoc, hPE, ← mul_assoc, hP]
  have hQ : ((1 / 2 : ℝ) • (P + P * E)) * ((1 / 2 : ℝ) • (P + P * E)) = (1 / 2 : ℝ) • (P + P * E) := by
    rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, hP, e1, e2, e3, add_comm (P * E) P,
      ← two_smul ℝ (P + P * E), smul_smul]
    norm_num
  refine ⟨(1 / 2 : ℝ) • (P + P * E), hQ, ?_, ?_⟩
  · have a := rk P hP
    have b := rk _ hQ
    rw [map_smul, map_add, tr0 P E U h1 h2 h3, a] at b
    have : (finrank ℝ (LinearMap.range P) : ℝ) =
        2 * (finrank ℝ (LinearMap.range ((1 / 2 : ℝ) • (P + P * E))) : ℝ) := by
      rw [← b]; simp
    exact_mod_cast this
  · intro X x1 x2
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, x1, ← mul_assoc, x1, mul_assoc, x2,
      mul_assoc]

/-- Commutation up to a sign. -/
def Sg (e : ℤ) (x y : Module.End ℝ V) : Prop := x * y = e • (y * x)

lemma Sg.mul {e f : ℤ} {x x' y : Module.End ℝ V} (h : Sg e x y) (h' : Sg f x' y) :
    Sg (e * f) (x * x') y := by
  unfold Sg at *
  rw [mul_assoc, h', mul_smul_comm, ← mul_assoc, h, smul_mul_assoc, smul_smul, mul_assoc,
    mul_comm f e]

lemma Sg.symm {e : ℤ} (he : e * e = 1) {x y : Module.End ℝ V} (h : Sg e x y) : Sg e y x := by
  unfold Sg at *
  rw [h, smul_smul, he, one_smul]

lemma trip {a b c : Module.End ℝ V} (ha : a * a = -1) (hb : b * b = -1) (hc : c * c = -1)
    (hab : b * a = -(a * b)) (hac : c * a = -(a * c)) (hbc : c * b = -(b * c)) :
    a * b * c * (a * b * c) = 1 := by
  calc a * b * c * (a * b * c) = a * b * (c * a) * b * c := by noncomm_ring
    _ = -(a * (b * a) * (c * b) * c) := by rw [hac]; noncomm_ring
    _ = -(a * a * (b * b) * (c * c)) := by rw [hab, hbc]; noncomm_ring
    _ = 1 := by rw [ha, hb, hc]; noncomm_ring

variable {m : ℕ} {j : Fin m → Module.End ℝ V}

def sg (s t : Fin m) : ℤ := if s = t then 1 else -1

lemma hsg (h1 : ∀ s, j s * j s = -1) (h2 : ∀ s t, s ≠ t → j s * j t = -(j t * j s)) (s t : Fin m) :
    Sg (sg s t) (j s) (j t) := by
  unfold Sg sg
  split_ifs with h
  · rw [h, one_smul]
  · rw [h2 s t h, neg_smul, one_smul]

/-- The number of structures is small. -/
theorem bound (h1 : ∀ s, j s * j s = -1) (h2 : ∀ s t, s ≠ t → j s * j t = -(j t * j s))
    (hm : 3 ≤ m) (h6 : 6 ≤ finrank ℝ V) (h8 : finrank ℝ V ≠ 8) (h16 : finrank ℝ V ≠ 16)
    (inj : ∀ (a : Fin m → ℝ) (v : V), v ≠ 0 → ∑ s, a s • j s v = 0 → ∀ s, a s = 0) :
    3 * m < finrank ℝ V := by
  have hT : ∀ a b c : Fin m, a ≠ b → a ≠ c → b ≠ c → j a * j b * j c * (j a * j b * j c) = 1 :=
    fun a b c hab hac hbc => trip (h1 a) (h1 b) (h1 c) (h2 _ _ hab.symm) (h2 _ _ hac.symm)
      (h2 _ _ hbc.symm)
  have S1 : ∀ d a b c : Fin m, Sg (sg a d * sg b d * sg c d) (j a * j b * j c) (j d) :=
    fun d a b c => ((hsg h1 h2 a d).mul (hsg h1 h2 b d)).mul (hsg h1 h2 c d)
  have sq : ∀ s t : Fin m, sg s t * sg s t = 1 := fun s t => by unfold sg; split_ifs <;> rfl
  have S2 : ∀ d a b c : Fin m, Sg (sg a d * sg b d * sg c d) (j d) (j a * j b * j c) :=
    fun d a b c => (S1 d a b c).symm (by linear_combination (sq a d) * (sg b d * sg b d) * (sg c d * sg c d) + (sq b d) * (sg c d * sg c d) + sq c d)
  have one : (1 : Module.End ℝ V) * 1 = 1 := one_mul 1
  have r1 : finrank ℝ (LinearMap.range (1 : Module.End ℝ V)) = finrank ℝ V := by
    rw [Module.End.one_eq_id, LinearMap.range_id, finrank_top]
  have com : ∀ {x y : Module.End ℝ V} {e : ℤ}, Sg e x y → e = 1 → x * y = y * x := by
    intro x y e h he
    unfold Sg at h
    rw [h, he, one_smul]
  have ant : ∀ {x y : Module.End ℝ V} {e : ℤ}, Sg e x y → e = -1 → x * y = -(y * x) := by
    intro x y e h he
    unfold Sg at h
    rw [h, he, neg_smul, one_smul]
  rcases Nat.lt_or_ge m 4 with hm4 | hm4
  · have := four (j ⟨0, by omega⟩) (j ⟨1, by omega⟩) (h1 _) (h1 _) (h2 _ _ (by simp))
    omega
  rcases Nat.lt_or_ge m 8 with hm8 | hm8
  · obtain ⟨i, hi⟩ : ∃ i : Fin 4 → Fin m, Function.Injective i :=
      ⟨Fin.castLE hm4, Fin.castLE_injective hm4⟩
    have es : ∀ s t, sg (i s) (i t) = sg s t := fun s t => by simp [sg, hi.eq_iff]
    have ne : ∀ s t, s ≠ t → i s ≠ i t := fun s t h => hi.ne h
    obtain ⟨Q, -, q2, q3⟩ := halve 1 (j (i 0) * j (i 1) * j (i 2)) (j (i 3)) one
      (hT _ _ _ (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide)))
      (by rw [one_mul, mul_one]) (h1 _) (by rw [one_mul, mul_one])
      (ant (S2 _ _ _ _) (by simp only [es]; decide))
    have := four_range (j (i 0)) (j (i 1)) Q (h1 _) (h1 _) (h2 _ _ (ne _ _ (by decide)))
      (q3 _ (by rw [one_mul, mul_one]) (com (S2 _ _ _ _) (by simp only [es]; decide)))
      (q3 _ (by rw [one_mul, mul_one]) (com (S2 _ _ _ _) (by simp only [es]; decide)))
    omega
  · let i : Fin 8 → Fin m := Fin.castLE hm8
    have hi : Function.Injective i := Fin.castLE_injective hm8
    have es : ∀ s t, sg (i s) (i t) = sg s t := fun s t => by simp [sg, hi.eq_iff]
    have ne : ∀ s t, s ≠ t → i s ≠ i t := fun s t h => hi.ne h
    have ST : ∀ a b c a' b' c', Sg ((sg a a' * sg b a' * sg c a') * (sg a b' * sg b b' * sg c b') *
        (sg a c' * sg b c' * sg c c')) (j (i a') * j (i b') * j (i c'))
        (j (i a) * j (i b) * j (i c)) := by
      intro a b c a' b' c'
      simp only [← es]
      exact ((S2 _ _ _ _).mul (S2 _ _ _ _)).mul (S2 _ _ _ _)
    obtain ⟨P1, a1, b1, c1⟩ := halve 1 (j (i 0) * j (i 1) * j (i 2)) (j (i 3)) one
      (hT _ _ _ (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide)))
      (by rw [one_mul, mul_one]) (h1 _) (by rw [one_mul, mul_one])
      (ant (S2 _ _ _ _) (by simp only [es]; decide))
    replace c1 := fun X => c1 X (by rw [one_mul, mul_one])
    obtain ⟨P2, a2, b2, c2⟩ := halve P1 (j (i 0) * j (i 3) * j (i 4)) (j (i 1)) a1
      (hT _ _ _ (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide)))
      (c1 _ (com (ST _ _ _ _ _ _) (by decide))) (h1 _)
      (c1 _ (com (S2 _ _ _ _) (by simp only [es]; decide)))
      (ant (S2 _ _ _ _) (by simp only [es]; decide))
    replace c2 := fun X h h' => c2 X (c1 X h) h'
    obtain ⟨P3, a3, b3, c3⟩ := halve P2 (j (i 0) * j (i 5) * j (i 6)) (j (i 5) * j (i 7)) a2
      (hT _ _ _ (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide)))
      (c2 _ (com (ST _ _ _ _ _ _) (by decide)) (com (ST _ _ _ _ _ _) (by decide)))
      (by
        calc j (i 5) * j (i 7) * (j (i 5) * j (i 7)) = j (i 5) * (j (i 7) * j (i 5)) * j (i 7) := by
              noncomm_ring
          _ = -((j (i 5) * j (i 5)) * (j (i 7) * j (i 7))) := by
              rw [h2 (i 7) (i 5) (ne _ _ (by decide))]; noncomm_ring
          _ = -1 := by rw [h1, h1]; noncomm_ring)
      (c2 _ (com ((S2 _ _ _ _).mul (S2 _ _ _ _)) (by simp only [es]; decide))
        (com ((S2 _ _ _ _).mul (S2 _ _ _ _)) (by simp only [es]; decide)))
      (ant ((S2 _ _ _ _).mul (S2 _ _ _ _)) (by simp only [es]; decide))
    replace c3 := fun X h h' h'' => c3 X (c2 X h h') h''
    obtain ⟨P4, a4, b4, c4⟩ := halve P3 (j (i 1) * j (i 3) * j (i 5)) (j (i 0)) a3
      (hT _ _ _ (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide)))
      (c3 _ (com (ST _ _ _ _ _ _) (by decide)) (com (ST _ _ _ _ _ _) (by decide))
        (com (ST _ _ _ _ _ _) (by decide))) (h1 _)
      (c3 _ (com (S2 _ _ _ _) (by simp only [es]; decide))
        (com (S2 _ _ _ _) (by simp only [es]; decide)) (com (S2 _ _ _ _) (by simp only [es]; decide)))
      (ant (S2 _ _ _ _) (by simp only [es]; decide))
    replace c4 := fun X h h' h'' h3 => c4 X (c3 X h h' h'') h3
    have far : ∀ r : Fin (m - 7), ∀ s : Fin 7,
        sg (i (Fin.castSucc s)) (⟨r.1 + 7, by omega⟩ : Fin m) = -1 := by
      intro r s
      unfold sg
      rw [if_neg]
      intro e
      have := congrArg Fin.val e
      simp only [i, Fin.val_castLE, Fin.val_castSucc] at this
      omega
    have pass : ∀ r : Fin (m - 7), ∀ a b c : Fin 7,
        j (i 7) * j (⟨r.1 + 7, by omega⟩ : Fin m) *
          (j (i (Fin.castSucc a)) * j (i (Fin.castSucc b)) * j (i (Fin.castSucc c))) =
        (j (i (Fin.castSucc a)) * j (i (Fin.castSucc b)) * j (i (Fin.castSucc c))) *
          (j (i 7) * j (⟨r.1 + 7, by omega⟩ : Fin m)) := by
      intro r a b c
      have h7 := far ⟨0, by omega⟩
      have e7 : (⟨(⟨0, by omega⟩ : Fin (m - 7)).1 + 7, by omega⟩ : Fin m) = i 7 := by
        ext; simp [i]
      simp only [e7] at h7
      exact com ((S2 _ _ _ _).mul (S2 _ _ _ _)) (by rw [far, far, far, h7, h7, h7]; rfl)
    have cP : ∀ r : Fin (m - 7), j (i 7) * j (⟨r.1 + 7, by omega⟩ : Fin m) * P4 =
        P4 * (j (i 7) * j (⟨r.1 + 7, by omega⟩ : Fin m)) := fun r =>
      c4 _ (pass r 0 1 2) (pass r 0 3 4) (pass r 0 5 6) (pass r 1 3 5)
    have hpos : 0 < finrank ℝ (LinearMap.range P4) := by omega
    obtain ⟨⟨_, y, rfl⟩, hy⟩ := (finrank_pos_iff_exists_ne_zero (R := ℝ)).1 hpos
    have hy0 : P4 y ≠ 0 := fun h => hy (Subtype.ext h)
    let f : (Fin (m - 7) → ℝ) →ₗ[ℝ] LinearMap.range P4 :=
      ∑ r, (LinearMap.proj r : (Fin (m - 7) → ℝ) →ₗ[ℝ] ℝ).smulRight
        (⟨j (i 7) (j (⟨r.1 + 7, by omega⟩ : Fin m) (P4 y)),
          ⟨j (i 7) (j (⟨r.1 + 7, by omega⟩ : Fin m) y), (LinearMap.congr_fun (cP r) y).symm⟩⟩ :
          LinearMap.range P4)
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro a ha
      have h3 : ∑ r, a r • j (i 7) (j (⟨r.1 + 7, by omega⟩ : Fin m) (P4 y)) = 0 := by
        have := congrArg Subtype.val ha
        simpa [f, LinearMap.sum_apply] using this
      have h4 : ∑ r, a r • j (⟨r.1 + 7, by omega⟩ : Fin m) (P4 y) = 0 := by
        have h5 := congrArg (j (i 7)) h3
        have h6 : ∀ v, j (i 7) (j (i 7) v) = -v := fun v => LinearMap.congr_fun (h1 (i 7)) v
        simp only [map_sum, map_smul, h6, smul_neg, Finset.sum_neg_distrib, map_zero] at h5
        exact neg_eq_zero.1 h5
      let a' : Fin m → ℝ := fun s => if h : 7 ≤ s.1 then a ⟨s.1 - 7, by omega⟩ else 0
      have h7 := inj a' (P4 y) hy0 (by
        rw [← h4]
        refine (Finset.sum_of_injOn (fun r : Fin (m - 7) => (⟨r.1 + 7, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_).symm
        · intro r _ r' _ h
          have := congrArg Fin.val h
          ext
          simpa using this
        · intro r _; simp
        · intro s _ hs
          have : ¬ 7 ≤ s.1 := fun h => hs ⟨⟨s.1 - 7, by omega⟩, by simp, by ext; simp; omega⟩
          simp [a', this]
        · intro r _
          simp [a'])
      funext r
      have := h7 ⟨r.1 + 7, by omega⟩
      simpa [a'] using this
    have := LinearMap.finrank_le_finrank_of_injective hf
    rw [finrank_fin_fun] at this
    omega

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H3_R1_H2.DD

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H3_R1_H2.CC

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

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H3_R1_H2.CC

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H3_R1_H2.CC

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
theorem fin_main {m : ℕ} (hn : 6 ≤ n) (h8 : n ≠ 8) (h16 : n ≠ 16) {c : Fin m → ℝ}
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
  have hnm : 3 * m < Module.finrank ℝ (Fin n → ℝ) := by
    refine DD.bound (j := fun s => ((J s).mulVecLin : Module.End ℝ (Fin n → ℝ))) ?_ ?_ hm
      (by rwa [hfr]) (by rwa [hfr]) (by rwa [hfr]) ?_
    · intro s
      exact LinearMap.ext fun v => sq s v
    · intro s t hst
      refine LinearMap.ext fun v => ?_
      exact hC.an s t hst v
    · intro a v hv h
      exact hC.C0 hv (by rw [C_apply]; exact h)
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

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H3_R1_H2.CC

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro n hn _ h8 h16 m c J A D hm hJ1 hJ2 hJ3 hq hA hD hB
  exact OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H3_R1_H2.CC.fin_main hn h8 h16 hm hJ1 hJ2 hJ3 hq hA hD hB
