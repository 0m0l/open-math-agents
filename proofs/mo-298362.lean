import OMAStatements.S_mo_298362

-- Problem: Finding a cyclic cubic extension of a field
-- Credit: @agi2029

namespace CubicDescent

open Matrix
open Polynomial

variable {E : Type} [Field E]

private def cyclicMatrix (sigma : E ≃+* E) (x a b c : E) : Matrix (Fin 3) (Fin 3) E :=
  !![a, b, c;
     x * sigma c, sigma a, sigma b;
     x * sigma (sigma b), x * sigma (sigma c), sigma (sigma a)]

private def descentMatrix (x : E) : Matrix (Fin 3) (Fin 3) E :=
  !![1, 0, 0;
     0, 0, x;
     0, x, 0]

private theorem descent_intertwines (sigma tau : E ≃+* E) (x a b c : E)
    (hx : x ≠ 0) (hs : sigma x = x) (ht : tau x = x⁻¹)
    (h₃ : ∀ z, sigma (sigma (sigma z)) = z)
    (hcomm : ∀ z, tau (sigma z) = sigma (sigma (tau z))) :
    cyclicMatrix sigma x (tau a) (tau c * x⁻¹) (tau b * x⁻¹) * descentMatrix x =
      descentMatrix x * (cyclicMatrix sigma x a b c).map tau := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cyclicMatrix, descentMatrix, Matrix.mul_apply, Fin.sum_univ_succ,
      hs, ht, hcomm, h₃, hx] <;> field_simp [hx]

private theorem descent_invertible (x : E) (hx : x ≠ 0) :
    descentMatrix x * descentMatrix x⁻¹ = 1 ∧ descentMatrix x⁻¹ * descentMatrix x = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [descentMatrix, Matrix.mul_apply, Fin.sum_univ_succ, hx]

private theorem product_fixes {K : Type} [Field K] [Algebra K E]
    (s t : E ≃ₐ[K] E) (x : E) (hs : s x = x⁻¹) (ht : t x = x⁻¹) : (s * t) x = x := by
  change s (t x) = x
  rw [ht, map_inv₀, hs, inv_inv]

/-- A stable line gives a norm by iterating the semilinear map on a nonzero vector. -/
private theorem norm_of_stable_line {V : Type} [AddCommGroup V] [Module E V]
    (rho : E ≃+* E) (x : E) (T : V → V)
    (hsmul : ∀ (c : E) (v : V), T (c • v) = rho c • T v)
    (hcube : ∀ v, T (T (T v)) = x • v)
    (W : Submodule E V) (hdim : Module.finrank E W = 1)
    (hstable : ∀ v ∈ W, T v ∈ W) :
    ∃ y : E, y * rho y * rho (rho y) = x := by
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank E W)
  obtain ⟨v, hv⟩ := exists_ne (0 : W)
  obtain ⟨y, hy⟩ := ((finrank_eq_one_iff_of_nonzero' v hv).mp hdim)
      (⟨T v, hstable v v.property⟩ : W)
  have hv' : (v : V) ≠ 0 := by
    intro hv₀
    exact hv (Subtype.ext hv₀)
  have hy' : y • (v : V) = T v := congrArg Subtype.val hy
  refine ⟨y, smul_left_injective E hv' ?_⟩
  change (y * rho y * rho (rho y)) • (v : V) = x • (v : V)
  calc
    _ = rho (rho y) • (rho y • (y • (v : V))) := by
      simp only [smul_smul]
      congr 1
      ring
    _ = T (T (T (v : V))) := by
      symm
      calc
        _ = T (T (y • (v : V))) := congrArg (fun w => T (T w)) hy'.symm
        _ = T (rho y • T (v : V)) := congrArg T (hsmul y v)
        _ = rho (rho y) • T (T (v : V)) := hsmul (rho y) _
        _ = rho (rho y) • (rho y • (y • (v : V))) := by
          apply congrArg (rho (rho y) • ·)
          exact (congrArg T hy'.symm).trans
            ((hsmul y v).trans (congrArg (rho y • ·) hy'.symm))
    _ = _ := hcube v

/-- A nonzero singular map in dimension three has a one-dimensional image or kernel. -/
private theorem norm_of_singular_map {V : Type} [AddCommGroup V] [Module E V]
    [FiniteDimensional E V]
    (rho : E ≃+* E) (x : E) (T : V → V)
    (hsmul : ∀ (c : E) (v : V), T (c • v) = rho c • T v)
    (hcube : ∀ v, T (T (T v)) = x • v)
    (hdim : Module.finrank E V = 3)
    (f : V →ₗ[E] V) (hf : f ≠ 0) (hdet : f.det = 0)
    (hcomm : ∀ v, T (f v) = f (T v)) :
    ∃ y : E, y * rho y * rho (rho y) = x := by
  have hrange : 0 < Module.finrank E (LinearMap.range f) := by
    exact Nat.pos_of_ne_zero (Submodule.finrank_eq_zero.not.mpr (LinearMap.range_eq_bot.not.mpr hf))
  have hker : 0 < Module.finrank E (LinearMap.ker f) := by
    exact Nat.pos_of_ne_zero (Submodule.finrank_eq_zero.not.mpr
      (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hdet))
  have hrank := LinearMap.finrank_range_add_finrank_ker f
  have hzero : T 0 = 0 := by simpa using hsmul 0 0
  by_cases hone : Module.finrank E (LinearMap.range f) = 1
  · apply norm_of_stable_line rho x T hsmul hcube (LinearMap.range f) hone
    rintro _ ⟨v, rfl⟩
    exact ⟨T v, (hcomm v).symm⟩
  · apply norm_of_stable_line rho x T hsmul hcube (LinearMap.ker f) (by omega)
    intro v hv
    have hv₀ : f v = 0 := hv
    change f (T v) = 0
    rw [← hcomm, hv₀, hzero]

private def cycle (x : E) : Matrix (Fin 3) (Fin 3) E :=
  !![0, 1, 0;
     0, 0, 1;
     x, 0, 0]

private def twist (rho : E ≃+* E) (x : E) (v : Fin 3 → E) : Fin 3 → E :=
  cycle x *ᵥ (rho ∘ v)

private theorem twist_smul (rho : E ≃+* E) (x c : E) (v : Fin 3 → E) :
    twist rho x (c • v) = rho c • twist rho x v := by
  have h : rho ∘ (c • v) = rho c • (rho ∘ v) := by
    ext i
    exact map_mul rho c (v i)
  rw [twist, h, Matrix.mulVec_smul]
  rfl

private theorem twist_coords (rho : E ≃+* E) (x : E) (v : Fin 3 → E) :
    twist rho x v = ![rho (v 1), rho (v 2), x * rho (v 0)] := by
  ext i
  fin_cases i <;> simp [twist, cycle, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private theorem twist_cube (rho : E ≃+* E) (x : E) (hx : rho x = x)
    (hrho : ∀ z, rho (rho (rho z)) = z) (v : Fin 3 → E) :
    twist rho x (twist rho x (twist rho x v)) = x • v := by
  ext i
  rw [twist_coords, twist_coords, twist_coords]
  fin_cases i <;> simp [hx, hrho]

private theorem map_mulVec_eq (rho : E ≃+* E) (X : Matrix (Fin 3) (Fin 3) E)
    (v : Fin 3 → E) :
    rho ∘ (X *ᵥ v) = X.map rho *ᵥ (rho ∘ v) := by
  ext i
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

private theorem twist_commutes (rho : E ≃+* E) (x : E) (X : Matrix (Fin 3) (Fin 3) E)
    (hX : cycle x * X.map rho = X * cycle x) (v : Fin 3 → E) :
    twist rho x (X *ᵥ v) = X *ᵥ twist rho x v := by
  rw [twist, map_mulVec_eq, Matrix.mulVec_mulVec, hX, ← Matrix.mulVec_mulVec]
  rfl

private theorem cycle_intertwines (sigma : E ≃+* E) (x a b c : E)
    (hs : sigma x = x) (h₃ : ∀ z, sigma (sigma (sigma z)) = z) :
    (cyclicMatrix sigma x a b c).map sigma * cycle x =
      cycle x * cyclicMatrix sigma x a b c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cyclicMatrix, cycle, Matrix.mul_apply, Fin.sum_univ_succ, hs, h₃] <;> ring

private theorem map_symm_intertwines (sigma : E ≃+* E) (x : E)
    (hs : sigma x = x) (A : Matrix (Fin 3) (Fin 3) E)
    (hA : A.map sigma * cycle x = cycle x * A) :
    cycle x * A.map sigma.symm = A * cycle x := by
  have hc : (cycle x).map sigma.symm = cycle x := by
    have hs' : sigma.symm x = x := sigma.symm_apply_eq.mpr hs.symm
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cycle, hs']
  have h := congrArg (Matrix.map · sigma.symm) hA
  have hmap : (A.map sigma).map sigma.symm = A := by
    ext i j
    exact sigma.symm_apply_apply (A i j)
  simpa only [Matrix.map_mul, hmap, hc] using h.symm

private theorem det_ne_zero_of_norm_obstruction (sigma : E ≃+* E) (x : E)
    (hs : sigma x = x) (h₃ : ∀ z, sigma (sigma (sigma z)) = z)
    (hno : ¬ ∃ y : E, y * sigma y * sigma (sigma y) = x)
    (A : Matrix (Fin 3) (Fin 3) E) (hA : A.map sigma * cycle x = cycle x * A)
    (hnz : A ≠ 0) : A.det ≠ 0 := by
  intro hd
  have hsymm (z : E) : sigma.symm z = sigma (sigma z) :=
    sigma.symm_apply_eq.mpr (h₃ z).symm
  have hsymm₂ (z : E) : sigma.symm (sigma.symm z) = sigma z := by
    rw [hsymm z, sigma.symm_apply_apply]
  have hsymm₃ (z : E) : sigma.symm (sigma.symm (sigma.symm z)) = z := by
    rw [hsymm₂ (sigma.symm z), sigma.apply_symm_apply]
  have hxs : sigma.symm x = x := sigma.symm_apply_eq.mpr hs.symm
  have hf : A.toLin' ≠ 0 := by
    intro he
    apply hnz
    apply Matrix.toLin'.injective
    simpa using he
  obtain ⟨y, hy⟩ := norm_of_singular_map sigma.symm x (twist sigma.symm x)
    (twist_smul sigma.symm x) (twist_cube sigma.symm x hxs hsymm₃)
    (by simp) A.toLin' hf (by simpa only [LinearMap.det_toLin'] using hd)
    (twist_commutes sigma.symm x A (map_symm_intertwines sigma x hs A hA))
  apply hno
  refine ⟨y, ?_⟩
  rw [hsymm₂ y, hsymm y] at hy
  simpa only [mul_right_comm] using hy

private theorem charpoly_conj_of_intertwines (A B Z W : Matrix (Fin 3) (Fin 3) E)
    (hZW : Z * W = 1) (hWZ : W * Z = 1) (h : A * Z = Z * B) :
    A.charpoly = B.charpoly := by
  have he : A = Z * B * W := by rw [← h, mul_assoc, hZW, mul_one]
  rw [he, Matrix.charpoly_mul_comm (Z * B) W, ← mul_assoc, hWZ, one_mul]

private def cycleInv (x : E) : Matrix (Fin 3) (Fin 3) E :=
  !![0, 0, x⁻¹;
     1, 0, 0;
     0, 1, 0]

private theorem cycle_invertible (x : E) (hx : x ≠ 0) :
    cycle x * cycleInv x = 1 ∧ cycleInv x * cycle x = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [cycle, cycleInv, Matrix.mul_apply, Fin.sum_univ_succ, hx]

/-- The two covariance relations give the matrices descending to the base field. -/
private def descentAlgebra {K : Type} [Field K] [Algebra K E]
    (sigma tau : E ≃ₐ[K] E) (x : E) : Subalgebra K (Matrix (Fin 3) (Fin 3) E) where
  carrier := {A | A.map sigma * cycle x = cycle x * A ∧
    A * descentMatrix x = descentMatrix x * A.map tau}
  add_mem' := by
    rintro A B ⟨hA, hA'⟩ ⟨hB, hB'⟩
    exact ⟨by rw [Matrix.map_add sigma (map_add sigma) A B, add_mul, mul_add, hA, hB],
      by rw [Matrix.map_add tau (map_add tau) A B, add_mul, mul_add, hA', hB']⟩
  mul_mem' := by
    rintro A B ⟨hA, hA'⟩ ⟨hB, hB'⟩
    constructor
    · show (A * B).map sigma * cycle x = cycle x * (A * B)
      rw [Matrix.map_mul, mul_assoc, hB, ← mul_assoc, hA, mul_assoc]
    · show A * B * descentMatrix x = descentMatrix x * (A * B).map tau
      rw [mul_assoc, hB', ← mul_assoc, hA', mul_assoc, Matrix.map_mul]
  algebraMap_mem' := by
    intro c
    let C := algebraMap K (Matrix (Fin 3) (Fin 3) E) c
    have hm (r : E ≃ₐ[K] E) : C.map r = C := by
      ext i j
      by_cases h : i = j <;> simp [C, Matrix.algebraMap_eq_diagonal, h]
    exact ⟨by rw [hm]; exact Algebra.commutes c (cycle x),
      by rw [hm]; exact Algebra.commutes c (descentMatrix x)⟩

private theorem fixed_charpoly {K : Type} [Field K] [Algebra K E]
    (sigma tau : E ≃ₐ[K] E) (x : E) (hx : x ≠ 0) (A : descentAlgebra sigma tau x) :
    A.val.charpoly.map sigma.toRingHom = A.val.charpoly ∧
    A.val.charpoly.map tau.toRingHom = A.val.charpoly := by
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_map]
  obtain ⟨hs, ht⟩ := A.property
  obtain ⟨hZ, hW⟩ := cycle_invertible x hx
  obtain ⟨hS, hT⟩ := descent_invertible x hx
  exact ⟨charpoly_conj_of_intertwines _ _ _ _ hZ hW hs,
    (charpoly_conj_of_intertwines _ _ _ _ hS hT ht).symm⟩

/-- A simple root fixed by the automorphism provides a stable eigenline. -/
private theorem norm_of_simple_eigenvalue (sigma : E ≃+* E) (x lambda : E)
    (hs : sigma x = x) (h₃ : ∀ z, sigma (sigma (sigma z)) = z)
    (hlambda : sigma lambda = lambda)
    (A : Matrix (Fin 3) (Fin 3) E) (hA : A.map sigma * cycle x = cycle x * A)
    (hroot : Polynomial.IsRoot A.charpoly lambda)
    (hsimple : A.charpoly.rootMultiplicity lambda ≤ 1) :
    ∃ y : E, y * sigma y * sigma (sigma y) = x := by
  let W := Module.End.eigenspace A.toLin' lambda
  have heig : Module.End.HasEigenvalue A.toLin' lambda := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact hroot
  have hpos : 0 < Module.finrank E W := by
    apply Nat.pos_of_ne_zero
    exact Submodule.finrank_eq_zero.not.mpr heig
  have hle := LinearMap.finrank_eigenspace_le A.toLin' lambda
  rw [Matrix.charpoly_toLin'] at hle
  change Module.finrank E W ≤ _ at hle
  have hdim : Module.finrank E W = 1 := by omega
  have hsymm (z : E) : sigma.symm z = sigma (sigma z) :=
    sigma.symm_apply_eq.mpr (h₃ z).symm
  have hsymm₂ (z : E) : sigma.symm (sigma.symm z) = sigma z := by
    rw [hsymm z, sigma.symm_apply_apply]
  have hsymm₃ (z : E) : sigma.symm (sigma.symm (sigma.symm z)) = z := by
    rw [hsymm₂ (sigma.symm z), sigma.apply_symm_apply]
  have hxs : sigma.symm x = x := sigma.symm_apply_eq.mpr hs.symm
  have hls : sigma.symm lambda = lambda := sigma.symm_apply_eq.mpr hlambda.symm
  obtain ⟨y, hy⟩ := norm_of_stable_line sigma.symm x (twist sigma.symm x)
    (twist_smul sigma.symm x) (twist_cube sigma.symm x hxs hsymm₃) W hdim (by
      intro v hv
      have hv' : A *ᵥ v = lambda • v := Module.End.mem_eigenspace_iff.mp hv
      apply Module.End.mem_eigenspace_iff.mpr
      change A *ᵥ twist sigma.symm x v = lambda • twist sigma.symm x v
      rw [← twist_commutes sigma.symm x A (map_symm_intertwines sigma x hs A hA),
        hv', twist_smul, hls])
  refine ⟨y, ?_⟩
  rw [hsymm₂ y, hsymm y] at hy
  simpa only [mul_right_comm] using hy

private theorem inv_intertwines (A B Z A' B' : Matrix (Fin 3) (Fin 3) E)
    (hA : A' * A = 1) (hB : B * B' = 1) (h : A * Z = Z * B) :
    A' * Z = Z * B' := by
  calc
    A' * Z = A' * (Z * B) * B' := by rw [mul_assoc, mul_assoc, hB, mul_one]
    _ = Z * B' := by rw [← h, ← mul_assoc A' A Z, hA, one_mul]

private theorem isUnit_of_det_ne_zero {K : Type} [Field K] [Algebra K E]
    (sigma tau : E ≃ₐ[K] E) (x : E) (A : descentAlgebra sigma tau x) (hA : A.val.det ≠ 0) :
    IsUnit A := by
  let B := A.val⁻¹
  have hAB : A.val * B = 1 := A.val.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hA)
  have hBA : B * A.val = 1 := A.val.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hA)
  have hABm (r : E ≃ₐ[K] E) : A.val.map r * B.map r = 1 := by
    have h := congrArg (Matrix.map · r) hAB
    rwa [Matrix.map_mul, Matrix.map_one r (map_zero r) (map_one r)] at h
  have hBAm (r : E ≃ₐ[K] E) : B.map r * A.val.map r = 1 := by
    have h := congrArg (Matrix.map · r) hBA
    rwa [Matrix.map_mul, Matrix.map_one r (map_zero r) (map_one r)] at h
  have hB : B ∈ descentAlgebra sigma tau x :=
    ⟨inv_intertwines _ _ _ _ _ (hBAm sigma) hAB A.property.1,
     inv_intertwines _ _ _ _ _ hBA (hABm tau) A.property.2⟩
  let u : (descentAlgebra sigma tau x)ˣ :=
    ⟨A, ⟨B, hB⟩, Subtype.ext hAB, Subtype.ext hBA⟩
  exact ⟨u, rfl⟩

private theorem lift_charpoly {K : Type} [Field K] [Algebra K E] [FiniteDimensional K E]
    [IsGalois K E] (sigma tau : E ≃ₐ[K] E) (x : E) (hx : x ≠ 0)
    (hfixed : ∀ z : E, sigma z = z → tau z = z → ∀ g : E ≃ₐ[K] E, g z = z)
    (A : descentAlgebra sigma tau x) :
    ∃ p : K[X], p.map (algebraMap K E) = A.val.charpoly := by
  apply (lifts_iff_set_range _).mp
  apply (lifts_iff_coeff_lifts _).mpr
  intro n
  apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
  obtain ⟨hs, ht⟩ := fixed_charpoly sigma tau x hx A
  apply hfixed
  · simpa [coeff_map] using congrArg (fun p : E[X] => p.coeff n) hs
  · simpa [coeff_map] using congrArg (fun p : E[X] => p.coeff n) ht

private theorem lifted_charpoly_irreducible {K : Type} [Field K] [Algebra K E]
    (sigma tau : E ≃ₐ[K] E) (x : E)
    (hd : ∀ B : descentAlgebra sigma tau x, B ≠ 0 → B.val.det ≠ 0)
    (A : descentAlgebra sigma tau x)
    (hA : ∀ c : K, A ≠ algebraMap K (descentAlgebra sigma tau x) c)
    {p : Polynomial K} (hp : p.map (algebraMap K E) = A.val.charpoly) :
    Irreducible p := by
  have hdeg : p.natDegree = 3 := by
    rw [← natDegree_map_eq_of_injective (algebraMap K E).injective, hp,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  apply irreducible_of_degree_le_three_of_not_isRoot (by simp [hdeg])
  intro c hc
  let B := algebraMap K (descentAlgebra sigma tau x) c - A
  have hB : B ≠ 0 := sub_ne_zero.mpr (Ne.symm (hA c))
  apply hd B hB
  have hz : (p.map (algebraMap K E)).eval (algebraMap K E c) = 0 := by
    rw [eval_map, eval₂_at_apply, hc.eq_zero, map_zero]
  rwa [hp, Matrix.eval_charpoly] at hz

private theorem charpoly_coeff_one_of_det_one (A : Matrix (Fin 3) (Fin 3) E)
    (hdet : A.det = 1) :
    A.charpoly.coeff 1 = A⁻¹.trace := by
  have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (by simp [hdet])
  have hc := congrArg (fun p : E[X] => p.coeff 2) (Matrix.charpoly_inv A hunit)
  have htrace : A⁻¹.trace = -(A⁻¹.charpoly.coeff 2) := by
    simpa using Matrix.trace_eq_neg_charpoly_coeff A⁻¹
  have hdeg : A.charpoly.natDegree = 3 := by simp
  rw [htrace, hc, hdet, ← Matrix.reverse_charpoly, Fintype.card_fin]
  simp only [Ring.inverse_one, C_1, mul_one]
  rw [show (-1 : E[X]) ^ 3 = -1 by ring, neg_one_mul, coeff_neg, neg_neg,
    Polynomial.coeff_reverse, hdeg]
  rfl

private def permThreeProp (s t : Equiv.Perm (Fin 3)) : Prop :=
  (s ≠ 1 ∧ s * s = 1 ∧ t ≠ 1 ∧ t * t = 1 ∧ s ≠ t) →
    let r := s * t
    r * (r * r) = 1 ∧ s * r = r * (r * s) ∧ r ≠ 1 ∧
    ∀ g : Equiv.Perm (Fin 3), g = 1 ∨ g = r ∨ g = r * r ∨
      g = s ∨ g = r * s ∨ g = r * (r * s)

set_option maxHeartbeats 1000000 in
private theorem permThree : ∀ s t : Equiv.Perm (Fin 3), permThreeProp s t := by
  let : Fintype (Equiv.Perm (Fin 3)) := fintypePerm
  let h (s t : Equiv.Perm (Fin 3)) : Decidable (permThreeProp s t) := by
    unfold permThreeProp
    dsimp only
    infer_instance
  let h' (s : Equiv.Perm (Fin 3)) : Decidable (∀ t, permThreeProp s t) :=
    Fintype.decidableForallFintype
  exact of_decide_eq_true rfl

private theorem galoisPermThree {G : Type} [Group G]
    (e : G ≃* Equiv.Perm (Fin 3)) (s t : G)
    (hs : s ≠ 1) (hs₂ : s * s = 1) (ht : t ≠ 1) (ht₂ : t * t = 1) (hst : s ≠ t) :
    let r := s * t
    r * (r * r) = 1 ∧ s * r = r * (r * s) ∧ r ≠ 1 ∧
    ∀ g : G, g = 1 ∨ g = r ∨ g = r * r ∨ g = s ∨ g = r * s ∨ g = r * (r * s) := by
  obtain ⟨h₃, hconj, hne, hgen⟩ := permThree (e s) (e t)
    ⟨by simpa using hs, by simpa only [← map_mul, ← map_one e, e.injective.eq_iff] using hs₂,
     by simpa using ht, by simpa only [← map_mul, ← map_one e, e.injective.eq_iff] using ht₂,
     by simpa using hst⟩
  have he (a b : G) : e a = e b ↔ a = b := e.injective.eq_iff
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply e.injective
    simpa only [map_mul, map_one] using h₃
  · apply e.injective
    simpa only [map_mul] using hconj
  · intro h
    apply hne
    rw [← map_mul, h, map_one]
  · intro g
    simpa only [← map_mul, ← map_one e, he] using hgen (e g)

private theorem all_fixed_of_galoisPermThree {K : Type} [Field K] [Algebra K E]
    (sigma tau : E ≃ₐ[K] E)
    (hgen : ∀ g : E ≃ₐ[K] E, g = 1 ∨ g = sigma ∨ g = sigma * sigma ∨
      g = tau ∨ g = sigma * tau ∨ g = sigma * (sigma * tau))
    (z : E) (hs : sigma z = z) (ht : tau z = z) (g : E ≃ₐ[K] E) : g z = z := by
  rcases hgen g with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [AlgEquiv.mul_apply, hs, ht]

/-- The normal basis gives a trace-zero element fixed by the transposition. -/
private theorem exists_trace_zero_from_cubic {K : Type} [Field K] [Algebra K E]
    [FiniteDimensional K E] [IsGalois K E] (sigma tau : E ≃ₐ[K] E)
    (hs : sigma ≠ 1) (ht : tau ≠ 1) (ht₂ : tau * tau = 1)
    (hs₃ : sigma * (sigma * sigma) = 1)
    (hconj : tau * sigma = sigma * (sigma * tau)) :
    ∃ t : E, tau t = t ∧ sigma t ≠ t ∧ t + sigma t + sigma (sigma t) = 0 := by
  classical
  let b := IsGalois.normalBasis K E
  let a := b 1
  let d := a - sigma a
  let t := d + tau d
  have htau₂ (z : E) : tau (tau z) = z := by
    change (tau * tau) z = z
    rw [ht₂]
    rfl
  have hσ₃ (z : E) : sigma (sigma (sigma z)) = z := by
    change (sigma * (sigma * sigma)) z = z
    rw [hs₃]
    rfl
  have hτσ (z : E) : tau (sigma z) = sigma (sigma (tau z)) :=
    congrArg (fun g : E ≃ₐ[K] E => g z) hconj
  have hσ₂ : sigma * sigma ≠ 1 := by
    intro he
    apply hs
    simpa [he] using hs₃
  have hτσ₁ : tau * sigma ≠ 1 := by
    intro he
    have hh : sigma = tau := by
      calc
        sigma = tau * (tau * sigma) := by rw [← mul_assoc, ht₂, one_mul]
        _ = tau := by rw [he, mul_one]
    exact hσ₂ (hh ▸ ht₂)
  have hστ₁ : sigma * tau ≠ 1 := by
    intro he
    have hh : sigma = tau := by
      calc
        sigma = (sigma * tau) * tau := by rw [mul_assoc, ht₂, mul_one]
        _ = tau := by rw [he, one_mul]
    exact hσ₂ (hh ▸ ht₂)
  have hστσ : sigma * (tau * sigma) = tau := by
    rw [hconj, ← mul_assoc sigma sigma tau, ← mul_assoc, hs₃, one_mul]
  have hb (g : E ≃ₐ[K] E) : g a = b g := (IsGalois.normalBasis_apply g).symm
  have hb₁ : b.repr (b 1) 1 = 1 := by simp
  have hbt (g : E ≃ₐ[K] E) (hg : g ≠ 1) : b.repr (b g) 1 = 0 := by
    simp [Finsupp.single_eq_of_ne (Ne.symm hg)]
  refine ⟨t, ?_, ?_, ?_⟩
  · simp [t, htau₂, add_comm]
  · intro he
    have hl : t = b 1 - b sigma + (b tau - b (tau * sigma)) := by
      dsimp only [t, d]
      rw [map_sub tau]
      rw [← AlgEquiv.mul_apply, hb, hb, hb]
    have hr : sigma t = b sigma - b (sigma * sigma) +
        (b (sigma * tau) - b tau) := by
      simp only [t, d, map_add, map_sub]
      rw [← AlgEquiv.mul_apply sigma sigma, ← AlgEquiv.mul_apply tau sigma,
        ← AlgEquiv.mul_apply sigma tau, ← AlgEquiv.mul_apply sigma (tau * sigma), hστσ,
        hb, hb, hb, hb]
    rw [hr, hl] at he
    have h := congrArg (fun z => b.repr z 1) he
    change b.repr (_ - _ + (_ - _)) 1 = b.repr (_ - _ + (_ - _)) 1 at h
    simp only [map_add, map_sub, Finsupp.add_apply, Finsupp.sub_apply,
      hb₁, hbt sigma hs, hbt tau ht, hbt (tau * sigma) hτσ₁, hbt _ hσ₂, hbt _ hστ₁,
      sub_zero, add_zero] at h
    exact one_ne_zero h.symm
  · simp only [t, d, map_add, map_sub, hτσ, hσ₃]
    ring

private theorem charpoly_cubic (A : Matrix (Fin 3) (Fin 3) E) :
    A.charpoly = X ^ 3 - C A.trace * X ^ 2 + C (A.charpoly.coeff 1) * X - C A.det := by
  have hn : A.charpoly.natDegree = 3 := by simp
  have hc₀ : A.charpoly.coeff 0 = - A.det := by
    have h := Matrix.det_eq_sign_charpoly_coeff A
    rw [Fintype.card_fin, show (-1 : E) ^ 3 = -1 by ring, neg_one_mul] at h
    linear_combination h
  have hc₂ : A.charpoly.coeff 2 = - A.trace := by
    have h : A.trace = -A.charpoly.coeff 2 := by
      simpa using Matrix.trace_eq_neg_charpoly_coeff A
    linear_combination h
  have hc₃ := A.charpoly_monic.coeff_natDegree
  rw [hn] at hc₃
  ext n
  by_cases h : n ≤ 3
  · interval_cases n <;> simp [Polynomial.coeff_C_mul, hc₀, hc₂, hc₃]
  · have h₀ : 0 < n := by omega
    have h₁ : n ≠ 1 := by omega
    have h₂ : n ≠ 2 := by omega
    have h₃ : n ≠ 3 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : A.charpoly.natDegree < n)]
    simp [coeff_C, Polynomial.coeff_C_mul, coeff_X, coeff_X_pow, h₀.ne', Ne.symm h₁, h₂, h₃]

private theorem conjugate_cubic_relation {D : Type} [DivisionRing D]
    (a b₀ p q : D) (ha : a ^ 3 + p * a = q) (hb₀ : b₀ ^ 3 + p * b₀ = q)
    (hne : b₀ ≠ a) :
    let d := b₀ - a
    let b := d * b₀ * d⁻¹
    let c := -a - b
    b ^ 2 + a * b + a ^ 2 + p = 0 ∧ c * b * a = q := by
  let d := b₀ - a
  let b := d * b₀ * d⁻¹
  let c := -a - b
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  have hbd : b * d = d * b₀ := by simp [b, mul_assoc, hd]
  have hmul : (b ^ 2 + a * b + a ^ 2 + p) * d = 0 := by
    calc
      _ = d * b₀ ^ 2 + a * (d * b₀) + a ^ 2 * d + p * d := by
        simp only [add_mul, pow_two]
        rw [mul_assoc b b d, hbd, ← mul_assoc b d b₀, hbd, mul_assoc d b₀ b₀]
        rw [mul_assoc a b d, hbd]
      _ = (b₀ ^ 3 + p * b₀) - (a ^ 3 + p * a) := by
        dsimp only [d]
        noncomm_ring
      _ = 0 := by rw [ha, hb₀, sub_self]
  have hrel : b ^ 2 + a * b + a ^ 2 + p = 0 := (mul_eq_zero.mp hmul).resolve_right hd
  refine ⟨hrel, ?_⟩
  have hcb : c * b = a ^ 2 + p := by
    apply eq_of_sub_eq_zero
    calc
      _ = -(b ^ 2 + a * b + a ^ 2 + p) := by dsimp only [c]; noncomm_ring
      _ = 0 := by rw [hrel, neg_zero]
  rw [hcb, add_mul, ← pow_succ, ha]

private theorem conjugate_cubic_inv_relation {D : Type} [DivisionRing D]
    (a b c p q : D) (ha : a ≠ 0) (hq : q ≠ 0)
    (hqa : Commute q a) (hqp : Commute q p) (hq₀ : c * b * a = q) (ha₀ : a ^ 3 + p * a = q) :
    a * b⁻¹ = -(p * q⁻¹) * c + a⁻¹ * c := by
  have hrot : a * c * b = q := by
    apply mul_right_cancel₀ ha
    rw [mul_assoc (a * c), mul_assoc a c, ← mul_assoc c, hq₀, hqa.eq]
  have hb : b⁻¹ = q⁻¹ * a * c := by
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [mul_assoc (q⁻¹ * a), mul_assoc q⁻¹, ← mul_assoc a c, hrot, inv_mul_cancel₀ hq]
  have ha₂ : a ^ 2 = q * a⁻¹ - p := by
    apply eq_sub_of_add_eq
    calc
      _ = (a ^ 3 + p * a) * a⁻¹ := by
        rw [add_mul, show a ^ 3 = a ^ 2 * a by rw [← pow_succ],
          mul_assoc (a ^ 2), mul_assoc p, mul_inv_cancel₀ ha, mul_one, mul_one]
      _ = q * a⁻¹ := by rw [ha₀]
  calc
    a * b⁻¹ = a * (q⁻¹ * a * c) := by rw [hb]
    _ = (q⁻¹ * a ^ 2) * c := by
      simp only [pow_two, mul_assoc]
      rw [← mul_assoc a q⁻¹, ← hqa.inv_left₀.eq, mul_assoc]
    _ = (a⁻¹ - p * q⁻¹) * c := by
      rw [ha₂, mul_sub, ← mul_assoc q⁻¹ q, inv_mul_cancel₀ hq, one_mul, hqp.inv_left₀.eq]
    _ = _ := by noncomm_ring

private theorem cyclicMatrix_mem_descent {K : Type} [Field K] [Algebra K E]
    (sigma tau : E ≃ₐ[K] E) (x a b c : E)
    (hx : x ≠ 0) (hs : sigma x = x) (ht : tau x = x⁻¹)
    (h₃ : ∀ z, sigma (sigma (sigma z)) = z)
    (hcomm : ∀ z, tau (sigma z) = sigma (sigma (tau z)))
    (ha : tau a = a) (hb : tau c * x⁻¹ = b) (hc : tau b * x⁻¹ = c) :
    cyclicMatrix sigma.toRingEquiv x a b c ∈ descentAlgebra sigma tau x := by
  refine ⟨cycle_intertwines _ _ _ _ _ hs h₃, ?_⟩
  have h := descent_intertwines sigma.toRingEquiv tau.toRingEquiv x a b c hx hs ht h₃ hcomm
  change cyclicMatrix sigma.toRingEquiv x (tau a) (tau c * x⁻¹) (tau b * x⁻¹) * descentMatrix x
    = descentMatrix x * (cyclicMatrix sigma.toRingEquiv x a b c).map tau at h
  simpa only [ha, hb, hc] using h

private theorem cyclicMatrix_diag (sigma : E ≃+* E) (x t : E) :
    cyclicMatrix sigma x t 0 0 = diagonal ![t, sigma t, sigma (sigma t)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cyclicMatrix]

private theorem cyclicMatrix_trace_coeff (sigma : E ≃+* E) (x t : E)
    (htr : t + sigma t + sigma (sigma t) = 0) :
    (cyclicMatrix sigma x t 0 0).trace = 0 ∧
    (cyclicMatrix sigma x t 0 0).charpoly.coeff 1 + t ^ 2 = sigma t * sigma (sigma t) := by
  rw [cyclicMatrix_diag]
  constructor
  · simpa [trace, Fin.sum_univ_succ, add_assoc] using htr
  · rw [Matrix.charpoly_diagonal]
    have hprod :
        (∏ i : Fin 3, (X - C (![t, sigma t, sigma (sigma t)] i))) =
        X ^ 3 - C (t + sigma t + sigma (sigma t)) * X ^ 2 +
          C (t * sigma t + t * sigma (sigma t) + sigma t * sigma (sigma t)) * X -
          C (t * sigma t * sigma (sigma t)) := by
      simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
        Matrix.cons_val_succ, mul_one, map_add, map_mul]
      ring
    rw [hprod, htr]
    simp [coeff_X_pow, coeff_C]
    linear_combination t * htr

private theorem cubic_diagonal_ne_scalar_ratio (sigma tau : E ≃+* E) (t p : E)
    (ht : tau t = t) (hσt : sigma t ≠ t)
    (hconj : ∀ z, tau (sigma z) = sigma (sigma (tau z)))
    (h₃ : ∀ z, sigma (sigma (sigma z)) = z)
    (htr : t + sigma t + sigma (sigma t) = 0)
    (hp : p + t ^ 2 = sigma t * sigma (sigma t)) :
    ∀ k : E, tau (k * t) = k * t →
      (k * t) ^ 2 + t * (k * t) + t ^ 2 + p ≠ 0 := by
  intro k hk he
  have hp₁ : (k * t - sigma t) * (k * t - sigma (sigma t)) = 0 := by
    linear_combination he - k * t * htr + hp.symm
  have hne : sigma t ≠ sigma (sigma t) := fun h => hσt (sigma.injective h).symm
  rcases mul_eq_zero.mp hp₁ with h | h <;> rw [sub_eq_zero] at h
  · rw [h, hconj, ht] at hk
    exact hne hk.symm
  · have hh : tau (sigma (sigma t)) = sigma t := by rw [hconj, hconj, ht, h₃]
    rw [h, hh] at hk
    exact hne hk

private theorem charpoly_conj_of_inverse (A B Binv : Matrix (Fin 3) (Fin 3) E)
    (hB : Binv * B = 1) : (B * A * Binv).charpoly = A.charpoly := by
  rw [Matrix.charpoly_mul_comm (B * A), ← mul_assoc, hB, one_mul]

private theorem matrix_scalar_apply {K : Type} [Field K] [Algebra K E] (k : K)
    (i j : Fin 3) :
    (algebraMap K (Matrix (Fin 3) (Fin 3) E) k) i j =
      if i = j then algebraMap K E k else 0 := by
  simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]

private theorem fixed_entry₀₀ {K : Type} [Field K] [Algebra K E]
    (sigma tau : E ≃ₐ[K] E) (x : E) (A : descentAlgebra sigma tau x) :
    tau (A.val 0 0) = A.val 0 0 := by
  have hh := congrArg (fun M : Matrix (Fin 3) (Fin 3) E => M 0 0) A.property.2
  simpa [descentMatrix, Matrix.mul_apply, Fin.sum_univ_succ] using hh.symm

private theorem cubicRelation_of_charpoly {K : Type} [Field K] [Algebra K E]
    {sigma tau : E ≃ₐ[K] E} {x : E} (A : descentAlgebra sigma tau x) (p q : K)
    (hp : A.val.charpoly = (X ^ 3 + C p * X - C q : K[X]).map (algebraMap K E)) :
    A ^ 3 + algebraMap K (descentAlgebra sigma tau x) p * A =
      algebraMap K (descentAlgebra sigma tau x) q := by
  apply Subtype.ext
  have h := Matrix.aeval_self_charpoly A.val
  rw [hp, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    map_X, map_C, map_C] at h
  simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C] at h
  exact eq_of_sub_eq_zero h

/- Apply the cubic conjugation calculation to a diagonal trace-zero element. -/
set_option maxHeartbeats 800000 in
private theorem exists_shanks_matrix {K : Type} [Field K] [Algebra K E]
    [FiniteDimensional K E] [IsGalois K E]
    (sigma tau : E ≃ₐ[K] E) (x : E) (hx : x ≠ 0) (hs : sigma x = x) (ht : tau x = x⁻¹)
    (h₃ : ∀ z, sigma (sigma (sigma z)) = z)
    (hcomm : ∀ z, tau (sigma z) = sigma (sigma (tau z)))
    (hfixed : ∀ z : E, sigma z = z → tau z = z → ∀ g : E ≃ₐ[K] E, g z = z)
    (hno : ¬ ∃ y : E, y * sigma y * sigma (sigma y) = x)
    (t : E) (htt : tau t = t) (hst : sigma t ≠ t)
    (htr : t + sigma t + sigma (sigma t) = 0) :
    ∃ (s : K) (U : descentAlgebra sigma tau x),
      Irreducible (X ^ 3 - C s * X ^ 2 - C (s + 3) * X - 1 : K[X]) ∧
      U.val.charpoly = (X ^ 3 - C s * X ^ 2 - C (s + 3) * X - 1 : K[X]).map (algebraMap K E) := by
  classical
  let D := descentAlgebra sigma tau x
  let m : D →ₐ[K] Matrix (Fin 3) (Fin 3) E := (descentAlgebra sigma tau x).val
  have hd (a : D) (ha : a ≠ 0) : (m a).det ≠ 0 :=
    det_ne_zero_of_norm_obstruction sigma.toRingEquiv x hs h₃ hno _ a.property.1
      (fun he => ha (Subtype.ext he))
  let : DivisionRing D := DivisionRing.ofIsUnitOrEqZero fun a =>
    if h : a = 0 then Or.inr h else Or.inl (isUnit_of_det_ne_zero sigma tau x a (hd a h))
  have minv (a : D) (ha : a ≠ 0) : m a⁻¹ = (m a)⁻¹ := by
    symm
    apply Matrix.inv_eq_left_inv
    rw [← map_mul, inv_mul_cancel₀ ha, map_one]
  have hscalar (k : K) (M : Matrix (Fin 3) (Fin 3) E) :
      algebraMap K (Matrix (Fin 3) (Fin 3) E) k * M = algebraMap K E k • M := by
    rw [Matrix.algebraMap_eq_diagonal, Matrix.smul_eq_diagonal_mul]
    rfl
  let a : D := ⟨cyclicMatrix sigma.toRingEquiv x t 0 0,
    cyclicMatrix_mem_descent sigma tau x t 0 0 hx hs ht h₃ hcomm htt (by simp) (by simp)⟩
  let w : D := ⟨cyclicMatrix sigma.toRingEquiv x 0 1 x⁻¹,
    cyclicMatrix_mem_descent sigma tau x 0 1 x⁻¹ hx hs ht h₃ hcomm (by simp)
      (by rw [map_inv₀, ht, inv_inv, mul_inv_cancel₀ hx]) (by simp)⟩
  have ha : a ≠ 0 := by
    intro he
    have hh := congrArg (fun u : D => m u 0 0) he
    simp [m, a, cyclicMatrix] at hh
    exact hst (by simp [hh])
  have hw : w ≠ 0 := by
    intro he
    have hh := congrArg (fun u : D => m u 0 1) he
    simp [m, w, cyclicMatrix] at hh
  have hncomm : w * a ≠ a * w := by
    intro he
    have hh := congrArg (fun u : D => m u 0 1) he
    change (m (w * a)) 0 1 = (m (a * w)) 0 1 at hh
    rw [map_mul, map_mul] at hh
    exact hst (by simpa [m, a, w, cyclicMatrix, Matrix.mul_apply, Fin.sum_univ_succ] using hh)
  have hmtrace : (m a).trace = 0 := (cyclicMatrix_trace_coeff sigma.toRingEquiv x t htr).1
  obtain ⟨f, hf⟩ := lift_charpoly sigma tau x hx hfixed a
  change f.map (algebraMap K E) = (m a).charpoly at hf
  let pK := f.coeff 1
  let qK := -f.coeff 0
  have hpK : algebraMap K E pK = (m a).charpoly.coeff 1 := by rw [← hf, coeff_map]
  have hqK : algebraMap K E qK = (m a).det := by
    have hh := Matrix.det_eq_sign_charpoly_coeff (m a)
    rw [Fintype.card_fin, show (-1 : E) ^ 3 = -1 by ring, neg_one_mul] at hh
    rw [hh, ← hf, coeff_map, map_neg]
  let p := algebraMap K D pK
  let q := algebraMap K D qK
  have hq : q ≠ 0 := by
    intro he
    have hh := congrArg (fun v : D => m v 0 0) he
    have hzero : (algebraMap K (Matrix (Fin 3) (Fin 3) E) qK) 0 0 = 0 := by
      simpa only [q, AlgHom.commutes, map_zero, Matrix.zero_apply] using hh
    rw [matrix_scalar_apply, if_pos rfl, hqK] at hzero
    exact hd a ha hzero
  have hf' : (m a).charpoly = (X ^ 3 + C pK * X - C qK : K[X]).map (algebraMap K E) := by
    rw [charpoly_cubic, hmtrace]
    simp [hpK, hqK]
  have harel : a ^ 3 + p * a = q := cubicRelation_of_charpoly a pK qK hf'
  let b₀ := w * a * w⁻¹
  have hb₀ : b₀ ≠ a := by
    intro he
    apply hncomm
    have hh := congrArg (· * w) he
    simpa [b₀, mul_assoc, hw] using hh
  have hconj_poly (v u : D) (hv : v ≠ 0) : (m (v * u * v⁻¹)).charpoly = (m u).charpoly := by
    rw [map_mul, map_mul]
    apply charpoly_conj_of_inverse
    rw [← map_mul, inv_mul_cancel₀ hv, map_one]
  have hb₀rel : b₀ ^ 3 + p * b₀ = q :=
    cubicRelation_of_charpoly b₀ pK qK ((hconj_poly w a hw).trans hf')
  let d := b₀ - a
  let b := d * b₀ * d⁻¹
  let c := -a - b
  have hd₀ : d ≠ 0 := sub_ne_zero.mpr hb₀
  have hb : b ≠ 0 := by
    have : b₀ ≠ 0 := mul_ne_zero (mul_ne_zero hw ha) (inv_ne_zero hw)
    exact mul_ne_zero (mul_ne_zero hd₀ this) (inv_ne_zero hd₀)
  obtain ⟨hrel, hqrel⟩ := conjugate_cubic_relation a b₀ p q harel hb₀rel hb₀
  change b ^ 2 + a * b + a ^ 2 + p = 0 at hrel
  change c * b * a = q at hqrel
  let u := b * a⁻¹
  have hunonscalar (k : K) : u ≠ algebraMap K D k := by
    intro he
    have hb' : b = algebraMap K D k * a := by
      have hh := congrArg (· * a) he
      simpa [u, mul_assoc, ha] using hh
    have hmb : m b = algebraMap K E k • m a := by rw [hb', map_mul, m.commutes, hscalar]
    have hma : m a = diagonal ![t, sigma t, sigma (sigma t)] :=
      cyclicMatrix_diag sigma.toRingEquiv x t
    have hβ : tau (algebraMap K E k * t) = algebraMap K E k * t := by
      have hh : tau (m b 0 0) = m b 0 0 := fixed_entry₀₀ sigma tau x b
      simpa [hmb, hma] using hh
    have hp : algebraMap K E pK + t ^ 2 = sigma t * sigma (sigma t) := by
      rw [hpK]
      exact (cyclicMatrix_trace_coeff sigma.toRingEquiv x t htr).2
    have hh := congrArg m hrel
    simp only [map_add, map_pow, map_mul, map_zero, p, m.commutes] at hh
    rw [hmb, hma] at hh
    have hdiag := congrArg (fun X : Matrix (Fin 3) (Fin 3) E => X 0 0) hh
    apply cubic_diagonal_ne_scalar_ratio sigma.toRingEquiv tau.toRingEquiv t _
      htt hst hcomm h₃ htr hp (algebraMap K E k) hβ
    simpa [matrix_scalar_apply, pow_two, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.diagonal_apply, mul_assoc, Algebra.smul_def] using hdiag
  have hbpoly : (m b).charpoly = (m a).charpoly :=
    (hconj_poly d b₀ hd₀).trans (hconj_poly w a hw)
  have hbtrace : (m b).trace = 0 := by
    rw [Matrix.trace_eq_neg_charpoly_coeff, hbpoly, ← Matrix.trace_eq_neg_charpoly_coeff, hmtrace]
  have hbdet : (m b).det = (m a).det := by
    rw [Matrix.det_eq_sign_charpoly_coeff, hbpoly, ← Matrix.det_eq_sign_charpoly_coeff]
  have hctrace : (m c).trace = 0 := by simp [c, Matrix.trace_sub, Matrix.trace_neg, hmtrace, hbtrace]
  have hdetu : (m u).det = 1 := by
    rw [show (m u).det = (m b * m a⁻¹).det by rw [show u = b * a⁻¹ by rfl, map_mul],
      Matrix.det_mul, hbdet, ← Matrix.det_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, Matrix.det_one]
  have hinv := conjugate_cubic_inv_relation a b c p q ha hq
    (Algebra.commutes qK a) (Algebra.commutes qK p) hqrel harel
  have hcoef₁ : (m u).charpoly.coeff 1 = -(m u).trace - 3 := by
    rw [charpoly_coeff_one_of_det_one _ hdetu, ← minv u (mul_ne_zero hb (inv_ne_zero ha))]
    have hui : u⁻¹ = a * b⁻¹ := by simp [u, _root_.mul_inv_rev]
    rw [hui, hinv]
    have hscalar_coef : m (-(p * q⁻¹)) = algebraMap K (Matrix (Fin 3) (Fin 3) E) (-(pK * qK⁻¹)) := by
      have hqi : q⁻¹ = algebraMap K D qK⁻¹ := (map_inv₀ (algebraMap K D) qK).symm
      rw [hqi, show p = algebraMap K D pK by rfl, ← map_mul, ← map_neg, m.commutes]
    rw [map_add, map_mul, map_mul, hscalar_coef, hscalar, Matrix.trace_add, Matrix.trace_smul,
      hctrace, smul_zero, zero_add, Matrix.trace_mul_comm, ← map_mul]
    have hca : c * a⁻¹ = -1 - u := by simp [c, u, sub_mul, ha]
    rw [hca, map_sub, map_neg, map_one, Matrix.trace_sub, Matrix.trace_neg, Matrix.trace_one]
    norm_num
    abel
  obtain ⟨g, hg⟩ := lift_charpoly sigma tau x hx hfixed u
  change g.map (algebraMap K E) = (m u).charpoly at hg
  let s := -g.coeff 2
  have hs₀ : algebraMap K E s = (m u).trace := by
    rw [Matrix.trace_eq_neg_charpoly_coeff, ← hg]
    simp [s, coeff_map]
  have hshanks : (m u).charpoly = (X ^ 3 - C s * X ^ 2 - C (s + 3) * X - 1 : K[X]).map (algebraMap K E) := by
    rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_sub, Polynomial.map_sub,
      Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow,
      map_X, map_C, map_C, map_add, map_ofNat, hs₀, charpoly_cubic, hcoef₁, hdetu, C_1]
    simp only [map_sub, map_neg, map_add, map_ofNat]
    ring
  exact ⟨s, u, lifted_charpoly_irreducible sigma tau x hd u hunonscalar hshanks.symm, hshanks⟩

end CubicDescent

open Polynomial
namespace CubicShanks

variable {K : Type} [Field K]

private noncomputable def shanks (s : K) : K[X] := X ^ 3 - C s * X ^ 2 - C (s + 3) * X - 1

private theorem shanks_degree (s : K) : (shanks s).natDegree = 3 := by
  have h₂ : (C s * (X : K[X]) ^ 2).natDegree < 3 :=
    lt_of_le_of_lt (natDegree_mul_le ..) (by simp)
  have h₁ : (C (s + 3) * X).natDegree < 3 :=
    lt_of_le_of_lt (natDegree_mul_le ..) (by simp)
  have hd₂ : ((X : K[X]) ^ 3 - C s * X ^ 2).natDegree = 3 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using h₂), natDegree_X_pow]
  have hd₁ : ((X : K[X]) ^ 3 - C s * X ^ 2 - C (s + 3) * X).natDegree = 3 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (hd₂.symm ▸ h₁), hd₂]
  exact (natDegree_sub_eq_left_of_natDegree_lt (hd₁.symm ▸ (by simp : (1 : K[X]).natDegree < 3))).trans hd₁

private theorem shanks_monic (s : K) : (shanks s).Monic := by
  unfold Monic
  rw [← coeff_natDegree, shanks_degree]
  simp [shanks, coeff_X_pow, coeff_one]

private theorem shanks_separable (s : K) (hi : Irreducible (shanks s)) :
    (shanks s).Separable := by
  rw [separable_iff_derivative_ne_zero hi]
  intro h
  have hc₂ := congrArg (fun p : K[X] => p.coeff 2) h
  have hc₀ := congrArg (fun p : K[X] => p.coeff 0) h
  change (shanks s).derivative.coeff 2 = (0 : K[X]).coeff 2 at hc₂
  change (shanks s).derivative.coeff 0 = (0 : K[X]).coeff 0 at hc₀
  rw [coeff_derivative, coeff_zero] at hc₂ hc₀
  have h₂ : (shanks s).coeff 3 = 1 := by simp [shanks, coeff_X_pow, coeff_one]
  have h₁ : (shanks s).coeff 1 = -(s + 3) := by simp [shanks, coeff_X_pow, coeff_one]
  have h₃ : (3 : K) = 0 := by
    norm_num [h₂] at hc₂
    exact hc₂
  have hs : s = 0 := by simpa [h₁, h₃] using hc₀
  have hr : IsRoot (shanks s) 1 := by
    rw [IsRoot]
    simp [shanks, hs, h₃]
  have hz := (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three
    (p := shanks s) (by simp [shanks_degree]) (by simp [shanks_degree])).mp hi
  have hm := (Polynomial.mem_roots hi.ne_zero).mpr hr
  rw [hz] at hm
  exact Multiset.notMem_zero 1 hm

private theorem cubic_splits_of_two_roots {p : K[X]} (hd : p.natDegree = 3)
    {a b : K} (ha : p.IsRoot a) (hb : p.IsRoot b) (hne : a ≠ b) : p.Splits := by
  have hp : p ≠ 0 := by rintro rfl; simp at hd
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr ha
  have hqn : q ≠ 0 := by rintro rfl; simp [hq] at hp
  have hbq : q.IsRoot b := by
    have hh := hb.eq_zero
    rw [hq, eval_mul, eval_sub, eval_X, eval_C] at hh
    exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hne.symm)
  obtain ⟨r, hr⟩ := dvd_iff_isRoot.mpr hbq
  have hrn : r ≠ 0 := by rintro rfl; simp [hr] at hqn
  rw [hq, natDegree_mul (X_sub_C_ne_zero a) hqn, hr,
    natDegree_mul (X_sub_C_ne_zero b) hrn, natDegree_X_sub_C, natDegree_X_sub_C] at hd
  rw [hq, hr]
  exact (Splits.X_sub_C a).mul ((Splits.X_sub_C b).mul (Splits.of_natDegree_eq_one (by omega)))

private theorem shanks_other_root (s a : K) (hn : a + 1 ≠ 0)
    (ha : (shanks s).IsRoot a) : (shanks s).IsRoot (-(a + 1)⁻¹) := by
  have ha' : a ^ 3 - s * a ^ 2 - (s + 3) * a - 1 = 0 := by
    simpa [shanks, IsRoot] using ha
  change (shanks s).eval (-(a + 1)⁻¹) = 0
  simp only [shanks, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one]
  field_simp [hn]
  linear_combination -ha'

private theorem shanks_map {F : Type} [Field F] (f : K →+* F) (s : K) :
    (shanks s).map f = shanks (f s) := by simp [shanks, map_ofNat]

private theorem shanks_adjoinRoot_splits (s : K) (hi : Irreducible (shanks s)) :
    ((shanks s).map (algebraMap K (AdjoinRoot (shanks s)))).Splits := by
  let : Fact (Irreducible (shanks s)) := ⟨hi⟩
  let M := AdjoinRoot (shanks s)
  let a : M := AdjoinRoot.root (shanks s)
  let t : M := algebraMap K M s
  let p := (shanks s).map (algebraMap K M)
  have hp : p = shanks t := shanks_map _ _
  have ha : p.IsRoot a := AdjoinRoot.isRoot_root _
  have hmin : minpoly K a = shanks s := by
    simp [a, AdjoinRoot.minpoly_root hi.ne_zero, (shanks_monic s).leadingCoeff]
  have hlower (q : K[X]) (hqn : q ≠ 0) (hd : q.natDegree < 3) :
      aeval a q ≠ 0 := by
    intro hq
    have := natDegree_le_of_dvd (minpoly.dvd K a hq) hqn
    rw [hmin, shanks_degree] at this
    omega
  have hne : a + 1 ≠ 0 := by
    have hd : (X + 1 : K[X]).natDegree = 1 := by
      simpa only [C_1] using (natDegree_X_add_C (1 : K))
    have h := hlower (X + 1) (by intro h0; rw [h0, natDegree_zero] at hd; contradiction) (by omega)
    simpa using h
  let b := -(a + 1)⁻¹
  have hab : a ≠ b := by
    intro h
    have hh : a * (a + 1) = -1 := by
      calc
        _ = b * (a + 1) := congrArg (· * (a + 1)) h
        _ = _ := by
          change (-(a + 1)⁻¹) * (a + 1) = -1
          rw [neg_mul, inv_mul_cancel₀ hne]
    have hq : aeval a (X ^ 2 + X + 1 : K[X]) = 0 := by
      simp only [map_add, map_pow, aeval_X, map_one]
      linear_combination hh
    have h₁ : (X ^ 2 + X : K[X]).natDegree = 2 := by
      rw [natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]
    have hd : (X ^ 2 + X + 1 : K[X]).natDegree = 2 := by
      rw [natDegree_add_eq_left_of_natDegree_lt (by simp [h₁]), h₁]
    exact hlower _ (by intro h0; rw [h0, natDegree_zero] at hd; contradiction) (by omega) hq
  have hb : p.IsRoot b := by
    rw [hp]
    exact shanks_other_root t a hne (hp ▸ ha)
  change p.Splits
  exact cubic_splits_of_two_roots (by rw [hp, shanks_degree]) ha hb hab

private theorem cubic_adjoinRoot_galois (p : K[X]) (hi : Irreducible p)
    (hsep : p.Separable) (hs : (p.map (algebraMap K (AdjoinRoot p))).Splits) :
    letI : Fact (Irreducible p) := ⟨hi⟩
    IsGalois K (AdjoinRoot p) := by
  let : Fact (Irreducible p) := ⟨hi⟩
  let : p.IsSplittingField K (AdjoinRoot p) :=
    ⟨hs, by
      apply top_unique
      rw [← AdjoinRoot.adjoinRoot_eq_top (f := p)]
      apply Algebra.adjoin_mono
      rw [Set.singleton_subset_iff, mem_rootSet]
      exact ⟨hi.ne_zero, by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]⟩⟩
  exact IsGalois.of_separable_splitting_field hsep

end CubicShanks

open Polynomial
namespace CubicBaseChange

private theorem eq_one_of_square_eq_one {G : Type} [Group G]
    (hcard : Nat.card G = 3) (g : G) (hg : g * g = 1) : g = 1 := by
  have h₃ : orderOf g ∣ 3 := hcard ▸ orderOf_dvd_natCard g
  have h₂ : orderOf g ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr (by simpa [pow_two] using hg)
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (Nat.dvd_gcd h₃ h₂))

private theorem no_cubic_quotient {G H : Type} [Group G] [Group H]
    (s t : G) (hs : s * s = 1) (ht : t * t = 1)
    (hgen : ∀ g : G, g = 1 ∨ g = s * t ∨ g = s * t * (s * t) ∨
      g = s ∨ g = s * t * s ∨ g = s * t * (s * t * s))
    (hcard : Nat.card H = 3) (f : G →* H) : ¬ Function.Surjective f := by
  have hsi : f s = 1 := eq_one_of_square_eq_one hcard (f s) (by rw [← map_mul, hs, map_one])
  have hti : f t = 1 := eq_one_of_square_eq_one hcard (f t) (by rw [← map_mul, ht, map_one])
  have hfix (g : G) : f g = 1 := by
    rcases hgen g with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hsi, hti]
  intro hf
  let : Unique H := ⟨⟨1⟩, fun h => by obtain ⟨g, rfl⟩ := hf h; exact hfix g⟩
  have : Nat.card H = 1 := Nat.card_unique
  omega

variable {K E : Type} [Field K] [Field E] [Algebra K E]

private theorem map_irreducible_cubic [FiniteDimensional K E] [IsGalois K E]
    (s t : E ≃ₐ[K] E) (hs : s * s = 1) (ht : t * t = 1)
    (hgen : ∀ g : E ≃ₐ[K] E, g = 1 ∨ g = s * t ∨ g = s * t * (s * t) ∨
      g = s ∨ g = s * t * s ∨ g = s * t * (s * t * s))
    (p : K[X]) (hp : Irreducible p) (hdeg : p.natDegree = 3)
    (hgal : letI : Fact (Irreducible p) := ⟨hp⟩; IsGalois K (AdjoinRoot p)) :
    Irreducible (p.map (algebraMap K E)) := by
  let : Fact (Irreducible p) := ⟨hp⟩
  let : IsGalois K (AdjoinRoot p) := hgal
  let M := AdjoinRoot p
  let : FiniteDimensional K M := Module.Finite.of_basis (AdjoinRoot.powerBasisAux hp.ne_zero)
  have hdim : Module.finrank K M = 3 := (AdjoinRoot.powerBasis hp.ne_zero).finrank.trans hdeg
  have hcard : Nat.card (M ≃ₐ[K] M) = 3 := (IsGalois.card_aut_eq_finrank K M).trans hdim
  apply irreducible_of_degree_le_three_of_not_isRoot (by
    simp [natDegree_map_eq_of_injective (algebraMap K E).injective, hdeg])
  intro z hz
  have hz' : p.eval₂ (algebraMap K E) z = 0 := by rwa [← eval_map]
  let f : M →ₐ[K] E := AdjoinRoot.liftAlgHom p (Algebra.ofId K E) z hz'
  let : Algebra M E := f.toRingHom.toAlgebra
  let : IsScalarTower K M E := IsScalarTower.of_algebraMap_eq fun k => (f.commutes k).symm
  let r : (E ≃ₐ[K] E) →* (M ≃ₐ[K] M) := AlgEquiv.restrictNormalHom M
  exact no_cubic_quotient s t hs ht hgen hcard r (AlgEquiv.restrictNormalHom_surjective E)

private structure CubicExtension (K E : Type) [Field K] [Field E] [Algebra K E]
    (p : K[X]) where
  L : Type
  [instField : Field L]
  [instAlgK : Algebra K L]
  [instAlgE : Algebra E L]
  [instTower : IsScalarTower K E L]
  [instFinite : FiniteDimensional E L]
  galois : IsGalois K L
  dim : Module.finrank E L = 3
  iso : (L ≃ₐ[K] L) ≃* Multiplicative (ZMod 3) × (E ≃ₐ[K] E)
  restrict_eq : ∀ (u : L ≃ₐ[K] L) (z : E),
    u (algebraMap E L z) = algebraMap E L ((iso u).2 z)
  lambda : L
  root : (p.map (algebraMap K L)).IsRoot lambda
  fixes_lambda : ∀ r : E ≃ₐ[K] E, iso.symm (1, r) lambda = lambda

set_option maxHeartbeats 600000 in
private theorem build_cubic_extension [FiniteDimensional K E] [IsGalois K E]
    (p : K[X]) (hp : Irreducible p) (hdeg : p.natDegree = 3)
    (hq : Irreducible (p.map (algebraMap K E)))
    (hM : letI : Fact (Irreducible p) := ⟨hp⟩; IsGalois K (AdjoinRoot p))
    (hL : letI : Fact (Irreducible (p.map (algebraMap K E))) := ⟨hq⟩
          IsGalois E (AdjoinRoot (p.map (algebraMap K E)))) :
    Nonempty (CubicExtension K E p) := by
  classical
  let q := p.map (algebraMap K E)
  let : Fact (Irreducible p) := ⟨hp⟩
  let : Fact (Irreducible q) := ⟨hq⟩
  let M := AdjoinRoot p
  let L := AdjoinRoot q
  let : IsGalois K M := hM
  let : IsGalois E L := hL
  let : FiniteDimensional K M := Module.Finite.of_basis (AdjoinRoot.powerBasisAux hp.ne_zero)
  let : FiniteDimensional E L := Module.Finite.of_basis (AdjoinRoot.powerBasisAux hq.ne_zero)
  let : FiniteDimensional K L := Module.Finite.trans E L
  have dimM : Module.finrank K M = 3 := (AdjoinRoot.powerBasis hp.ne_zero).finrank.trans hdeg
  have dimL : Module.finrank E L = 3 := (AdjoinRoot.powerBasis hq.ne_zero).finrank.trans
    ((natDegree_map_eq_of_injective (algebraMap K E).injective _).trans hdeg)
  have cardM : Nat.card (M ≃ₐ[K] M) = 3 := (IsGalois.card_aut_eq_finrank K M).trans dimM
  have cardL : Nat.card (L ≃ₐ[E] L) = 3 := (IsGalois.card_aut_eq_finrank E L).trans dimL
  let j : M →ₐ[K] L := AdjoinRoot.mapAlgHom (Algebra.ofId K E) p q dvd_rfl
  let : Algebra M L := j.toRingHom.toAlgebra
  let : IsScalarTower K M L := IsScalarTower.of_algebraMap_eq fun z => (j.commutes z).symm
  let lam : L := AdjoinRoot.root q
  have hj : algebraMap M L (AdjoinRoot.root p) = lam := by
    change j (AdjoinRoot.root p) = lam
    exact AdjoinRoot.map_root (algebraMap K E) p q dvd_rfl
  let rM : (L ≃ₐ[K] L) →* (M ≃ₐ[K] M) := AlgEquiv.restrictNormalHom M
  let rE : (L ≃ₐ[K] L) →* (E ≃ₐ[K] E) := AlgEquiv.restrictNormalHom E
  let r := rM.prod rE
  have hrM (u : L ≃ₐ[K] L) (z : M) :
      u (algebraMap M L z) = algebraMap M L (rM u z) :=
    (AlgEquiv.restrictNormal_commutes u M z).symm
  have hrE (u : L ≃ₐ[K] L) (z : E) :
      u (algebraMap E L z) = algebraMap E L (rE u z) :=
    (AlgEquiv.restrictNormal_commutes u E z).symm
  have hext (u v : L ≃ₐ[K] L)
      (he : ∀ z : E, u (algebraMap E L z) = v (algebraMap E L z))
      (hlam : u lam = v lam) : u = v := by
    have hh : u.toRingHom = v.toRingHom := AdjoinRoot.ringHom_ext (RingHom.ext he) hlam
    exact AlgEquiv.ext fun z => DFunLike.congr_fun hh z
  have r_inj : Function.Injective r := by
    intro u v huv
    have hM' : rM u = rM v := congrArg Prod.fst huv
    have hE' : rE u = rE v := congrArg Prod.snd huv
    apply hext
    · intro z
      rw [hrE, hrE, hE']
    · rw [← hj, hrM, hrM, hM']
  let incl : (L ≃ₐ[E] L) →* (L ≃ₐ[K] L) := AlgEquiv.restrictScalarsHom K
  have incl_rE (u : L ≃ₐ[E] L) : rE (incl u) = 1 := by
    apply AlgEquiv.ext
    intro z
    apply (algebraMap E L).injective
    rw [← hrE]
    change u (algebraMap E L z) = algebraMap E L z
    exact u.commutes z
  have incl_rM_inj : Function.Injective (rM ∘ incl) := by
    intro u v h
    have he : incl u = incl v := r_inj (Prod.ext h (by
      change rE (incl u) = rE (incl v)
      rw [incl_rE, incl_rE]))
    exact AlgEquiv.ext fun z => DFunLike.congr_fun he z
  have incl_rM_surj : Function.Surjective (rM ∘ incl) :=
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨incl_rM_inj, cardL.trans cardM.symm⟩).2
  have hmap (s : E ≃ₐ[K] E) : q.map s.toRingHom = q := by
    have hh : s.toRingHom.comp (algebraMap K E) = algebraMap K E := RingHom.ext s.commutes
    rw [show q = p.map (algebraMap K E) by rfl, map_map, hh]
  let lift (s : E ≃ₐ[K] E) : L ≃ₐ[K] L :=
    AdjoinRoot.mapAlgEquiv s q q (by
      change Associated (q.map s.toRingHom) q
      rw [hmap])
  have lift_root (s : E ≃ₐ[K] E) : lift s lam = lam := by
    change AdjoinRoot.mapAlgEquiv s q q _ (AdjoinRoot.root q) = AdjoinRoot.root q
    simp only [AdjoinRoot.coe_mapAlgEquiv, AdjoinRoot.map_root]
  have lift_rE (s : E ≃ₐ[K] E) : rE (lift s) = s := by
    apply AlgEquiv.ext
    intro z
    apply (algebraMap E L).injective
    rw [← hrE]
    change lift s (AdjoinRoot.of q z) = AdjoinRoot.of q (s z)
    change AdjoinRoot.mapAlgEquiv s q q _ (AdjoinRoot.of q z) = AdjoinRoot.of q (s z)
    simp only [AdjoinRoot.coe_mapAlgEquiv, AdjoinRoot.map_of]
    rfl
  have lift_rM (s : E ≃ₐ[K] E) : rM (lift s) = 1 := by
    have h : (rM (lift s)).toAlgHom = (AlgHom.id K M) := by
      apply AdjoinRoot.algHom_ext
      apply (algebraMap M L).injective
      change algebraMap M L (rM (lift s) (AdjoinRoot.root p)) =
        algebraMap M L (AdjoinRoot.root p)
      rw [← hrM, hj, lift_root]
    exact AlgEquiv.ext fun z => DFunLike.congr_fun h z
  have r_surj : Function.Surjective r := by
    rintro ⟨u, s⟩
    obtain ⟨v, hv⟩ := incl_rM_surj u
    refine ⟨incl v * lift s, Prod.ext ?_ ?_⟩
    · change rM (incl v * lift s) = u
      rw [map_mul, lift_rM, mul_one]
      exact hv
    · change rE (incl v * lift s) = s
      rw [map_mul, incl_rE, lift_rE, one_mul]
  let e := MulEquiv.ofBijective r ⟨r_inj, r_surj⟩
  have hKL : IsGalois K L := by
    apply IsGalois.of_card_aut_eq_finrank
    rw [Nat.card_congr e.toEquiv, Nat.card_prod, cardM, IsGalois.card_aut_eq_finrank,
      ← Module.finrank_mul_finrank K E L, dimL, mul_comm]
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let eM : (M ≃ₐ[K] M) ≃* Multiplicative (ZMod 3) :=
    mulEquivOfPrimeCardEq cardM (by simp [Nat.card_eq_fintype_card, ZMod.card])
  let iso := e.trans (MulEquiv.prodCongr eM (MulEquiv.refl _))
  refine ⟨{
    L := L
    galois := hKL
    dim := dimL
    iso := iso
    restrict_eq := hrE
    lambda := lam
    root := ?_
    fixes_lambda := ?_ }⟩
  · rw [IsScalarTower.algebraMap_eq K E L, ← Polynomial.map_map]
    exact AdjoinRoot.isRoot_root q
  · intro s
    have hh : iso (lift s) = (1, s) := by
      change (eM (rM (lift s)), rE (lift s)) = _
      rw [lift_rM, lift_rE, map_one]
    rw [← hh, iso.symm_apply_apply, lift_root]

end CubicBaseChange


theorem OMA.solution : type_of% @OMA.S_mo_298362.main := by
  classical
  intro K E _ _ _ _ _ e s₁ s₂ x hs₁ hs₁₂ hs₂ hs₂₂ hne hx h₁x h₂x hno
  let sigma := s₁ * s₂
  obtain ⟨h₃, hconj, hσne, hgen⟩ :=
    CubicDescent.galoisPermThree e s₁ s₂ hs₁ hs₁₂ hs₂ hs₂₂ hne
  change sigma * (sigma * sigma) = 1 at h₃
  change s₁ * sigma = sigma * (sigma * s₁) at hconj
  have hσ₃ (z : E) : sigma (sigma (sigma z)) = z := by
    change (sigma * (sigma * sigma)) z = z
    rw [h₃]
    rfl
  have hcomm (z : E) : s₁ (sigma z) = sigma (sigma (s₁ z)) :=
    congrArg (fun u : E ≃ₐ[K] E => u z) hconj
  have hσx : sigma x = x := CubicDescent.product_fixes s₁ s₂ x h₁x h₂x
  obtain ⟨t, htt, hst, htr⟩ := CubicDescent.exists_trace_zero_from_cubic sigma s₁
    hσne hs₁ hs₁₂ h₃ hconj
  obtain ⟨s, u, hp, hu⟩ := CubicDescent.exists_shanks_matrix sigma s₁ x hx hσx h₁x
    hσ₃ hcomm (CubicDescent.all_fixed_of_galoisPermThree sigma s₁ hgen) hno t htt hst htr
  let p := CubicShanks.shanks s
  change Irreducible p at hp
  change u.val.charpoly = p.map (algebraMap K E) at hu
  have hdp : p.natDegree = 3 := CubicShanks.shanks_degree s
  have hpsep : p.Separable := CubicShanks.shanks_separable s hp
  have hM : letI : Fact (Irreducible p) := ⟨hp⟩; IsGalois K (AdjoinRoot p) :=
    CubicShanks.cubic_adjoinRoot_galois p hp hpsep (CubicShanks.shanks_adjoinRoot_splits s hp)
  have hq := CubicBaseChange.map_irreducible_cubic s₁ s₂ hs₁₂ hs₂₂ hgen p hp hdp hM
  have hqeq : p.map (algebraMap K E) = CubicShanks.shanks (algebraMap K E s) :=
    CubicShanks.shanks_map _ _
  have hL : letI : Fact (Irreducible (p.map (algebraMap K E))) := ⟨hq⟩
      IsGalois E (AdjoinRoot (p.map (algebraMap K E))) := by
    apply CubicShanks.cubic_adjoinRoot_galois _ hq hpsep.map
    rw [hqeq]
    exact CubicShanks.shanks_adjoinRoot_splits _ (hqeq ▸ hq)
  obtain ⟨F⟩ := CubicBaseChange.build_cubic_extension p hp hdp hq hM hL
  let L := F.L
  let : Field L := F.instField
  let : Algebra K L := F.instAlgK
  let : Algebra E L := F.instAlgE
  let : IsScalarTower K E L := F.instTower
  let : FiniteDimensional E L := F.instFinite
  let sigmaL : L ≃ₐ[K] L := F.iso.symm (1, sigma)
  have hlift (z : E) : sigmaL (algebraMap E L z) = algebraMap E L (sigma z) := by
    simpa [sigmaL] using F.restrict_eq sigmaL z
  have hLs₃ (z : L) : sigmaL (sigmaL (sigmaL z)) = z := by
    have hh : sigmaL * (sigmaL * sigmaL) = 1 := by
      apply F.iso.injective
      simp only [map_mul, map_one, sigmaL, MulEquiv.apply_symm_apply, Prod.mk_mul_mk, one_mul, h₃]
      rfl
    change (sigmaL * (sigmaL * sigmaL)) z = z
    rw [hh]
    rfl
  have hLx : sigmaL (algebraMap E L x) = algebraMap E L x := by rw [hlift, hσx]
  let lam : L := F.lambda
  have hlam : sigmaL lam = lam := F.fixes_lambda sigma
  let U := u.val.map (algebraMap E L)
  have hmatmap : (u.val.map sigma).map (algebraMap E L) = U.map sigmaL := by
    ext i j
    exact (hlift (u.val i j)).symm
  have hcycle : (CubicDescent.cycle x).map (algebraMap E L) =
      CubicDescent.cycle (algebraMap E L x) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [CubicDescent.cycle]
  have hU : U.map sigmaL * CubicDescent.cycle (algebraMap E L x) =
      CubicDescent.cycle (algebraMap E L x) * U := by
    have hh := congrArg (Matrix.map · (algebraMap E L)) u.property.1
    simpa only [Matrix.map_mul, hmatmap, hcycle] using hh
  have huL : U.charpoly = p.map (algebraMap K L) := by
    rw [Matrix.charpoly_map, hu, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have hroot : U.charpoly.IsRoot lam := huL.symm ▸ F.root
  have hsimple : U.charpoly.rootMultiplicity lam ≤ 1 :=
    Polynomial.rootMultiplicity_le_one_of_separable (huL.symm ▸ hpsep.map) lam
  have hU' : U.map sigmaL.toRingEquiv * CubicDescent.cycle (algebraMap E L x) =
      CubicDescent.cycle (algebraMap E L x) * U := hU
  obtain ⟨y, hy⟩ := CubicDescent.norm_of_simple_eigenvalue sigmaL.toRingEquiv
    (algebraMap E L x) lam hLx hLs₃ hlam U hU' hroot hsimple
  let galIso := F.iso.trans (MulEquiv.prodCongr (MulEquiv.refl _) e)
  refine ⟨{
    L := L
    isGalois := F.galois
    finrank_eq := F.dim
    galIso := galIso
    galIso_restrict := ?_
    y := y
    norm_eq := ?_ }⟩
  · intro r z
    rw [F.restrict_eq]
    change algebraMap E L ((F.iso r).2 z) = algebraMap E L ((e.symm (e (F.iso r).2)) z)
    rw [e.symm_apply_apply]
  · have hh : galIso sigmaL = (1, e (s₁ * s₂)) := by
      change MulEquiv.prodCongr (MulEquiv.refl _) e (F.iso (F.iso.symm (1, sigma))) = _
      rw [F.iso.apply_symm_apply]
      rfl
    dsimp only
    rw [← hh, galIso.symm_apply_apply]
    exact hy
