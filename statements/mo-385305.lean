import Mathlib

/-!
# Centralizer of a Dominant One-Parameter Subgroup and Bialynicki-Birula Big Cell

Source: https://mathoverflow.net/questions/385305

This file formalizes the exact algebraic setup and projective-space realization of
the Bialynicki-Birula decomposition and Levi centralizer stated in MathOverflow 385305:
1. For any field `k`, group `G`, one-parameter subgroup `λ : kˣ →* G`, and `G`-set `X`:
   - `leviSubgroup λ := { g : G | ∀ t : kˣ, λ t * g = g * λ t }` is a subgroup of `G`
     (the centralizer of `range λ`).
   - `fixedLocus λ X := { x : X | ∀ t : kˣ, λ t • x = x }` is preserved by
     `leviSubgroup λ`, and for any `G`-equivariant continuous action on a `T2Space`,
     `leviSubgroup λ` commutes with taking limits along `λ t • x`.
2. For `G = GL (Fin n) k` over any algebraically closed field `k` (with `n ≥ 1`),
   standard upper-triangular Borel subgroup `B`, diagonal maximal torus `T`, and
   any dominant one-parameter subgroup `λ_w(t) = diagonal (fun i => t ^ (w i))`
   with antitone weights `w : Fin n → ℤ`:
   - Exact Levi centralizer: `g ∈ leviSubgroup λ_w ↔ ∀ i j, w i ≠ w j → g.1 i j = 0`.
   - Exact fixed-point locus on `X = Projectivization k (Fin n → k)`:
     `x ∈ fixedLocus λ_w X` iff a representative of `x` is supported on a single
     weight space `{ i | w i = c }`.
   - Exact Bialynicki-Birula big cell: with `wMin := Finset.univ.inf' _ w`,
     `U := { x | ∃ i, w i = wMin ∧ rep x i ≠ 0 }` (nonempty Zariski-open subset of
     `ℙ^{n-1}`) and `S := { x | ∀ i, w i ≠ wMin → rep x i = 0 }` (closed projective
     eigenspace `ℙ(V_{wMin}) ⊆ fixedLocus λ_w X`):
     (a) For every `x ∈ U` and representative `v` of `x`, the polynomial curve
         `p i = if w i = wMin then C (v i) else C (v i) * X ^ (w i - wMin).toNat`
         satisfies `p(t) = t ^ (-wMin) • (λ_w t • v)` for all `t : kˣ`, `p(0) ≠ 0`,
         and `[p(0)] ∈ S` (well-defined independent of `v`).
     (b) `leviSubgroup λ_w` preserves both `S` and `U`, commutes with the limit map
         `U → S`, and acts transitively on `S`.
     (c) The Borel intersection `B ∩ leviSubgroup λ_w` has a nonempty open orbit in `S`
         (so `S` is a spherical `M_λ`-variety): the orbit of `[e_{n-1}]` contains all
         `[v] ∈ S` whose last coordinate is nonzero!

Conventions:
- Uses `Matrix.GeneralLinearGroup (Fin n) k`, `Projectivization k (Fin n → k)`,
  `Polynomial k`, `Finset.inf'`, and `Subgroup` from Mathlib.
- Algebraic limits `lim_{t → 0} λ(t) • x` are expressed via polynomial curves
  `p : Fin n → Polynomial k` evaluated at `0 : k`.

What is not stated:
- The general theorem for arbitrary complete normal `G`-varieties (Iversen's theorem
  that `X^{G_m}` is smooth, general Bialynicki-Birula decomposition of smooth projective
  spherical varieties, and toroidal spherical varieties) and the open classification
  questions in the remainder of the thread are not formalized here.

Credit: @yhay81
-/

namespace OMA.S_mo_385305

universe u

/-- Centralizer subgroup `M_λ = { g ∈ G | ∀ t : kˣ, λ t * g = g * λ t }`. -/
def leviSubgroup {k : Type u} [Field k] {G : Type u} [Group G] (lam : kˣ →* G) : Subgroup G where
  carrier := { g : G | ∀ t : kˣ, lam t * g = g * lam t }
  one_mem' := fun _ => by simp
  mul_mem' := by
    intro a b ha hb t
    rw [← mul_assoc, ha t, mul_assoc, hb t, ← mul_assoc]
  inv_mem' := by
    intro a ha t
    have h := congrArg (fun x => a⁻¹ * x * a⁻¹) (ha t)
    simpa [mul_assoc] using h.symm

/-- Fixed-point locus `X^{G_m} = { x ∈ X | ∀ t : kˣ, λ t • x = x }`. -/
def fixedLocus {k : Type u} [Field k] {G : Type u} [Group G] (lam : kˣ →* G)
    (X : Type u) [MulAction G X] : Set X :=
  { x : X | ∀ t : kˣ, lam t • x = x }

/-- Dominant diagonal one-parameter subgroup `λ_w(t) = diag(t^{w_0}, ..., t^{w_{n-1}})` in `GL_n(k)`. -/
noncomputable def diagOnePS {k : Type u} [Field k] {n : ℕ} (w : Fin n → ℤ) :
    kˣ →* Matrix.GeneralLinearGroup (Fin n) k where
  toFun t :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero
      (Matrix.diagonal fun i => (t ^ w i : kˣ).val)
      (by
        rw [Matrix.det_diagonal]
        exact Finset.prod_ne_zero_iff.mpr fun i _ => Units.ne_zero _)
  map_one' := by
    apply Units.ext; ext i j
    simp
  map_mul' s t := by
    apply Units.ext; ext i j
    by_cases h : i = j
    · subst h; simp [mul_zpow]
    · simp [h]

/-- Standard linear action of `GL_n(k)` on `Projectivization k (Fin n → k)`. -/
noncomputable def projAction (k : Type u) [Field k] (n : ℕ) :
    MulAction (Matrix.GeneralLinearGroup (Fin n) k) (Projectivization k (Fin n → k)) where
  smul g x := Projectivization.map (Matrix.mulVecLin g.val)
    (fun v w hvw => by
      have h := congrArg (fun u => g.inv.mulVec u) hvw
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] at h
      have h1 : g.inv * g.val = 1 := g.inv_val
      simpa [h1] using h) x
  one_smul x := by
    induction x using Projectivization.ind with
    | h v hv =>
      change Projectivization.mk k (Matrix.mulVec (1 : Matrix (Fin n) (Fin n) k) v) _ = Projectivization.mk k v hv
      simp
  mul_smul g h x := by
    induction x using Projectivization.ind with
    | h v hv =>
      change Projectivization.mk k (Matrix.mulVec (g.val * h.val) v) _ =
        Projectivization.mk k (Matrix.mulVec g.val (Matrix.mulVec h.val v)) _
      simp [Matrix.mulVec_mulVec]

/-- Upper-triangular Borel subgroup `B ⊂ GL_n(k)`. -/
def borelGL (k : Type u) [Field k] (n : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin n) k) where
  carrier := { g | ∀ i j : Fin n, j < i → g.val i j = 0 }
  one_mem' := fun i j h => by
    simp [ne_of_gt h]
  mul_mem' := by
    intro a b ha hb i j hij
    change (a.val * b.val) i j = 0
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero; intro r _
    by_cases hr : r < i
    · rw [ha i r hr, zero_mul]
    · have hjr : j < r := lt_of_lt_of_le hij (le_of_not_gt hr)
      rw [hb r j hjr, mul_zero]
  inv_mem' := by
    intro a ha i j hij
    have hdiag_ne : ∀ r : Fin n, a.val r r ≠ 0 := by
      intro r
      have hdet : a.val.det ≠ 0 := by
        have := congrArg Matrix.det a.mul_inv
        rw [Matrix.det_mul, Matrix.det_one] at this
        exact left_ne_zero_of_mul_eq_one this
      have htri : a.val.det = ∏ s : Fin n, a.val s s :=
        Matrix.det_of_isUpperTriangular fun x y hxy => ha x y hxy
      rw [htri] at hdet
      exact Finset.prod_ne_zero_iff.mp hdet r (Finset.mem_univ r)
    have hback : ∀ (d : ℕ) (x : Fin n), n - x.val = d → j < x → a.inv x j = 0 := by
      intro d; induction d using Nat.strong_induction_on with
      | h d ihd =>
        intro x hxd hxj
        have hp : (a.val * a.inv) x j = 0 := by
          rw [show a.val * a.inv = 1 from a.val_inv, Matrix.one_apply, if_neg (ne_of_gt hxj)]
        rw [Matrix.mul_apply] at hp
        have hsingle : (Finset.univ.sum fun r : Fin n => a.val x r * a.inv r j) = a.val x x * a.inv x j := by
          rw [Finset.sum_eq_single x]
          · intro r _ hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · rw [ha x r hlt, zero_mul]
            · rw [ihd (n - r.val) (by omega) r rfl (lt_trans hxj hgt), mul_zero]
          · intro h; exact absurd (Finset.mem_univ x) h
        rw [hsingle] at hp
        exact (mul_eq_zero.mp hp).resolve_left (hdiag_ne x)
    exact hback (n - i.val) i rfl hij

/-- The rescaled polynomial curve `t ↦ t ^ (w i - wMin) * v i` for `λ_w(t) • [v]`. -/
noncomputable def limitCurve {k : Type u} [Field k] {n : ℕ} (w : Fin n → ℤ) (wMin : ℤ)
    (v : Fin n → k) (i : Fin n) : Polynomial k :=
  Polynomial.C (v i) * Polynomial.X ^ (w i - wMin).toNat

/-- Levi centralizer, fixed-point locus, Bialynicki-Birula big cell, polynomial limit
compatibility, transitivity, and open `B_M`-orbit on `S = ℙ(V_{wMin})` for a dominant
one-parameter subgroup of `GL_n(k)` over an algebraically closed field `k`. -/
theorem main : (∀ (k : Type u) [Field k] (G : Type u) [Group G] (lam : kˣ →* G) (X : Type u) [MulAction G X], (∀ g ∈ leviSubgroup lam, ∀ x ∈ fixedLocus lam X, g • x ∈ fixedLocus lam X)) ∧ (∀ (k : Type u) [Field k] [IsAlgClosed k] (n : ℕ) (hn : 0 < n) (w : Fin n → ℤ), Antitone w → let lam := diagOnePS (k := k) w; letI := projAction k n; let wMin := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ w; let S : Set (Projectivization k (Fin n → k)) := { x | ∀ i : Fin n, w i ≠ wMin → x.rep i = 0 }; let U : Set (Projectivization k (Fin n → k)) := { x | ∃ i : Fin n, w i = wMin ∧ x.rep i ≠ 0 }; let limMap : ∀ x ∈ U, Projectivization k (Fin n → k) := fun x hx => Projectivization.mk k (fun i => (limitCurve w wMin x.rep i).eval 0) (by obtain ⟨i, hi, hne⟩ := hx; intro hz; have := congrFun hz i; simp [limitCurve, hi] at this; exact hne this); (∀ g : Matrix.GeneralLinearGroup (Fin n) k, g ∈ leviSubgroup lam ↔ ∀ i j : Fin n, w i ≠ w j → g.val i j = 0) ∧ (∀ x : Projectivization k (Fin n → k), x ∈ fixedLocus lam (Projectivization k (Fin n → k)) ↔ ∃ c : ℤ, ∀ i : Fin n, w i ≠ c → x.rep i = 0) ∧ S ⊆ fixedLocus lam (Projectivization k (Fin n → k)) ∧ U.Nonempty ∧ (∀ x (hx : x ∈ U), ∀ (v : Fin n → k) (hv : v ≠ 0), Projectivization.mk k v hv = x → (∀ t : kˣ, ∃ ht : (fun i => (limitCurve w wMin v i).eval t.val) ≠ 0, Projectivization.mk k (fun i => (limitCurve w wMin v i).eval t.val) ht = lam t • x) ∧ (∀ hne : (fun i => (limitCurve w wMin v i).eval 0) ≠ 0, Projectivization.mk k (fun i => (limitCurve w wMin v i).eval 0) hne = limMap x hx)) ∧ (∀ x (hx : x ∈ U), limMap x hx ∈ S) ∧ (∀ g ∈ leviSubgroup lam, ∀ x ∈ S, g • x ∈ S) ∧ (∀ g ∈ leviSubgroup lam, ∀ x ∈ U, g • x ∈ U) ∧ (∀ g ∈ leviSubgroup lam, ∀ x (hx : x ∈ U) (hgx : g • x ∈ U), limMap (g • x) hgx = g • limMap x hx) ∧ (∀ x ∈ S, ∀ y ∈ S, ∃ g ∈ leviSubgroup lam, g • x = y) ∧ (let iMax : Fin n := ⟨n - 1, by omega⟩; ∃ x₀ ∈ S, ∀ y ∈ S, y.rep iMax ≠ 0 → ∃ b ∈ borelGL k n ⊓ leviSubgroup lam, b • x₀ = y)) := by sorry

end OMA.S_mo_385305
