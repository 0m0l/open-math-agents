import OMAStatements.S_mo_398284

open scoped Quaternion
open OMA.S_mo_398284

namespace MO398284

/- The generators of this presentation of the quaternion algebra `(-1,-7)`
are `h = (1 + j) / 2` and `i`, where `j² = -7` and `i² = -1`. -/
private abbrev H (R : Type) [CommRing R] := ℍ[R, -2, 1, -1]

private def mapH {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : H R →+* H S where
  toFun x := ⟨f x.re, f x.imI, f x.imJ, f x.imK⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [map_ofNat]

private def incl : H ℤ →ₐ[ℤ] H ℚ :=
  (mapH (Int.castRingHom ℚ)).toIntAlgHom

private theorem incl_injective : Function.Injective incl := by
  intro x y he
  apply QuaternionAlgebra.ext
  · exact Int.cast_injective (α := ℚ) (congrArg QuaternionAlgebra.re he)
  · exact Int.cast_injective (α := ℚ) (congrArg QuaternionAlgebra.imI he)
  · exact Int.cast_injective (α := ℚ) (congrArg QuaternionAlgebra.imJ he)
  · exact Int.cast_injective (α := ℚ) (congrArg QuaternionAlgebra.imK he)

private def order : Subalgebra ℤ (H ℚ) := incl.range

private noncomputable def orderEquiv : H ℤ ≃+* order :=
  (AlgEquiv.ofInjective incl incl_injective).toRingEquiv

private def norm {R : Type} [CommRing R] : H R →*₀ R where
  toFun x := (x * star x).re
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by
    change (x * y * star (x * y)).re = (x * star x).re * (y * star y).re
    calc
      _ = (x * (y * star y) * star x).re := by simp only [star_mul, mul_assoc]
      _ = (((y * star y).re : H R) * (x * star x)).re := by
        rw [QuaternionAlgebra.mul_star_eq_coe y, ← QuaternionAlgebra.coe_commutes _ x, mul_assoc]
        simp only [QuaternionAlgebra.re_coe]
      _ = _ := by
        rw [QuaternionAlgebra.mul_star_eq_coe x, ← QuaternionAlgebra.coe_mul,
          QuaternionAlgebra.re_coe, mul_comm]
        simp only [QuaternionAlgebra.re_coe]

private theorem norm_formula {R : Type} [CommRing R] (x : H R) :
    norm x = x.re ^ 2 + x.re * x.imI + 2 * x.imI ^ 2 +
      (x.imJ ^ 2 + x.imJ * x.imK + 2 * x.imK ^ 2) := by
  change (x * star x).re = _
  simp
  ring

private theorem norm_four {R : Type} [CommRing R] (x : H R) :
    4 * norm x = (2 * x.re + x.imI) ^ 2 + (2 * x.imJ + x.imK) ^ 2 +
      7 * (x.imI ^ 2 + x.imK ^ 2) := by
  rw [norm_formula]
  ring

private theorem norm_pos {x : H ℚ} (hx : x ≠ 0) : 0 < norm x := by
  by_contra! h
  have hn := norm_four x
  have hi : x.imI = 0 := by
    by_contra hi
    nlinarith [sq_pos_of_ne_zero hi, sq_nonneg x.imK,
      sq_nonneg (2 * x.re + x.imI), sq_nonneg (2 * x.imJ + x.imK)]
  have hk : x.imK = 0 := by
    by_contra hk
    nlinarith [sq_pos_of_ne_zero hk, sq_nonneg x.imI,
      sq_nonneg (2 * x.re + x.imI), sq_nonneg (2 * x.imJ + x.imK)]
  have hr : x.re = 0 := by
    rw [hi, hk, add_zero, add_zero] at hn
    by_contra hr
    nlinarith [sq_pos_of_ne_zero hr, sq_nonneg x.imJ]
  have hj : x.imJ = 0 := by
    rw [hi, hk, hr] at hn
    by_contra hj
    nlinarith [sq_pos_of_ne_zero hj]
  exact hx (QuaternionAlgebra.ext hr hi hj hk)

private theorem simple : IsSimpleRing (H ℚ) :=
  .of_eq_bot_or_eq_top fun I => by
    rw [or_iff_not_imp_left, ← I.one_mem_iff]
    intro hI
    obtain ⟨x, hx, hx0 : x ≠ 0⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr hI : ⊥ < I)
    have hmul : ((norm x)⁻¹ • star x) * x = 1 := by
      rw [Algebra.smul_mul_assoc, star_comm_self', QuaternionAlgebra.mul_star_eq_coe,
        ← show norm x = (x * star x).re from rfl,
        QuaternionAlgebra.smul_coe, inv_mul_cancel₀ (norm_pos hx0).ne',
        QuaternionAlgebra.coe_one]
    rw [← hmul]
    exact I.mul_mem_left _ _ hx

private theorem center (x : H ℚ) (hx : ∀ y : H ℚ, Commute x y) :
    ∃ q : ℚ, x = algebraMap ℚ (H ℚ) q := by
  have hi := congrArg QuaternionAlgebra.imK (hx ⟨0, 0, 1, 0⟩).eq
  have hj := congrArg QuaternionAlgebra.imJ (hx ⟨0, 1, 0, 0⟩).eq
  have hk := congrArg QuaternionAlgebra.imK (hx ⟨0, 1, 0, 0⟩).eq
  simp at hi hj hk
  refine ⟨x.re, ?_⟩
  rw [QuaternionAlgebra.algebraMap_eq]
  ext <;> first | rfl | linarith

private theorem order_full : IsFullOrder order := by
  constructor
  · exact Module.Finite.of_surjective incl.rangeRestrict.toLinearMap orderEquiv.surjective
  · let S := Submodule.span ℚ (order : Set (H ℚ))
    change S = ⊤
    rw [eq_top_iff]
    intro x _
    have mem (a : H ℤ) : incl a ∈ S := Submodule.subset_span ⟨a, rfl⟩
    have h := S.add_mem
      (S.add_mem (S.add_mem (S.smul_mem x.re (mem ⟨1, 0, 0, 0⟩))
        (S.smul_mem x.imI (mem ⟨0, 1, 0, 0⟩)))
        (S.smul_mem x.imJ (mem ⟨0, 0, 1, 0⟩)))
      (S.smul_mem x.imK (mem ⟨0, 0, 0, 1⟩))
    convert h using 1
    ext <;> simp [incl, mapH]

open scoped IsMulCommutative in
private theorem integral_trace_norm (x : H ℚ) (hx : IsIntegral ℤ x) :
    (∃ z : ℤ, (z : ℚ) = 2 * x.re + x.imI) ∧ (∃ z : ℤ, (z : ℚ) = norm x) := by
  let B := Algebra.adjoin ℚ ({x} : Set (H ℚ))
  let e : B →ₐ[ℤ] H ℚ := B.val.restrictScalars ℤ
  have he : Function.Injective e := Subtype.val_injective
  have hxs : IsIntegral ℤ (star x) := by
    obtain ⟨f, hf, hfx⟩ := hx
    change Polynomial.aeval x f = 0 at hfx
    let s := (QuaternionAlgebra.starAe (R := ℚ) (c₁ := -2) (c₂ := 1) (c₃ := -1)).toAlgHom.restrictScalars ℤ
    have h : Polynomial.aeval (MulOpposite.op (star x)) f = 0 := by
      change Polynomial.aeval (s x) f = 0
      rw [Polynomial.aeval_algHom_apply, hfx, map_zero]
    rw [Polynomial.aeval_op_apply, ← MulOpposite.op_zero, MulOpposite.op_inj] at h
    exact ⟨f, hf, h⟩
  have hxb : x ∈ B := Algebra.subset_adjoin (Set.mem_singleton x)
  have hxsb : star x ∈ B := by
    rw [QuaternionAlgebra.star_eq_two_re_sub]
    apply B.sub_mem _ hxb
    exact B.algebraMap_mem _
  let a : B := ⟨x, hxb⟩
  let b : B := ⟨star x, hxsb⟩
  have ha : IsIntegral ℤ a := (isIntegral_algHom_iff e he).mp hx
  have hb : IsIntegral ℤ b := (isIntegral_algHom_iff e he).mp hxs
  have hs : IsIntegral ℤ (x + star x) := (ha.add hb).map e
  have hm : IsIntegral ℤ (x * star x) := (ha.mul hb).map e
  rw [QuaternionAlgebra.self_add_star', one_mul] at hs
  rw [QuaternionAlgebra.mul_star_eq_coe x, ← show norm x = (x * star x).re from rfl] at hm
  let g := IsScalarTower.toAlgHom ℤ ℚ (H ℚ)
  exact ⟨IsIntegrallyClosed.algebraMap_eq_of_integral
      ((isIntegral_algHom_iff g QuaternionAlgebra.algebraMap_injective).mp hs),
    IsIntegrallyClosed.algebraMap_eq_of_integral
      ((isIntegral_algHom_iff g QuaternionAlgebra.algebraMap_injective).mp hm)⟩

private theorem squares_mod_seven (a b : ℤ) (h : (a : ZMod 7) ^ 2 + (b : ZMod 7) ^ 2 = 0) :
    (7 : ℤ) ∣ a ∧ (7 : ℤ) ∣ b := by
  have hzero : ∀ x y : ZMod 7, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
  obtain ⟨ha, hb⟩ := hzero _ _ h
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 7).mp ha,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b 7).mp hb⟩

private theorem order_max : IsMaxOrder order := by
  refine ⟨order_full, ?_⟩
  intro O hO hle
  have : Module.Finite ℤ O := hO.1
  apply le_antisymm _ hle
  intro x hx
  have integrals (y : H ℚ) (hy : y ∈ O) :=
    integral_trace_norm y ((IsIntegral.of_finite ℤ (⟨y, hy⟩ : O)).map O.val)
  have hgen : ∀ t : H ℤ, incl t ∈ O := fun t => hle ⟨t, rfl⟩
  obtain ⟨⟨a, ha⟩, ⟨m, hm⟩⟩ := integrals x hx
  obtain ⟨⟨b, hb⟩, _⟩ := integrals (incl ⟨0, 1, 0, 0⟩ * x) (O.mul_mem (hgen _) hx)
  obtain ⟨⟨c, hc⟩, _⟩ := integrals (incl ⟨0, 0, 1, 0⟩ * x) (O.mul_mem (hgen _) hx)
  obtain ⟨⟨d, hd⟩, _⟩ := integrals (incl ⟨0, 0, 0, 1⟩ * x) (O.mul_mem (hgen _) hx)
  have hb' : (b : ℚ) = x.re - 3 * x.imI := by
    simp [incl, mapH] at hb
    linarith
  have hc' : (c : ℚ) = -(2 * x.imJ + x.imK) := by
    simp [incl, mapH] at hc
    linarith
  have hd' : (d : ℚ) = -x.imJ - 4 * x.imK := by
    simp [incl, mapH] at hd
    linarith
  let s : ℤ := a - 2 * b
  let t : ℤ := c - 2 * d
  have hs : (s : ℚ) = 7 * x.imI := by
    simp [s]
    linarith
  have ht : (t : ℚ) = 7 * x.imK := by
    simp [t]
    linarith
  have hid : 7 * a ^ 2 + 7 * c ^ 2 + s ^ 2 + t ^ 2 = 28 * m := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [ha, hc', hs, ht, hm]
    linear_combination 7 * (norm_four x).symm
  have hmod := congrArg (Int.castRingHom (ZMod 7)) hid
  have h7 : (7 : ZMod 7) = 0 := by decide
  have h28 : (28 : ZMod 7) = 0 := by decide
  simp [h7, h28] at hmod
  obtain ⟨⟨s', hds⟩, ⟨t', hdt⟩⟩ := squares_mod_seven s t hmod
  have hsi : (s' : ℚ) = x.imI := by
    rw [hds] at hs
    push_cast at hs
    linarith
  have hti : (t' : ℚ) = x.imK := by
    rw [hdt] at ht
    push_cast at ht
    linarith
  refine ⟨⟨b + 3 * s', s', -d - 4 * t', t'⟩, ?_⟩
  ext <;> simp [incl, mapH, hb', hd', hsi, hti]

private theorem unit_coords (x : H ℤ) (hx : IsUnit x) : x.imI = 0 ∧ x.imK = 0 := by
  obtain ⟨u, rfl⟩ := hx
  have hm : norm (u : H ℤ) * norm (↑(u⁻¹) : H ℤ) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  let x : H ℤ := u
  change norm x * _ = 1 at hm
  have hf := norm_four x
  have hr := sq_nonneg (2 * x.re + x.imI)
  have ht := sq_nonneg (2 * x.imJ + x.imK)
  have hs := sq_nonneg x.imI
  have hk := sq_nonneg x.imK
  have hn : norm x = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hm with h | h
    · exact h.1
    · linarith [h.1]
  rw [hn] at hf
  have small (z : ℤ) (hz : z ^ 2 < 1) : z = 0 := by
    by_contra h
    have := sq_pos_of_ne_zero h
    omega
  exact ⟨small _ (by linarith), small _ (by linarith)⟩

private def modH (p : ℕ) : H ℤ →+* H (ZMod p) :=
  mapH (Int.castRingHom (ZMod p))

private theorem modH_surjective (p : ℕ) : Function.Surjective (modH p) := by
  rintro ⟨a, b, c, d⟩
  obtain ⟨a', rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨b', rfl⟩ := ZMod.intCast_surjective b
  obtain ⟨c', rfl⟩ := ZMod.intCast_surjective c
  obtain ⟨d', rfl⟩ := ZMod.intCast_surjective d
  exact ⟨⟨a', b', c', d'⟩, rfl⟩

private theorem modH_zero (p : ℕ) (x : H ℤ) :
    modH p x = 0 ↔ ∃ y : H ℤ, x = (p : H ℤ) * y := by
  constructor
  · intro hx
    have dvd (f : H (ZMod p) → ZMod p) (z : ℤ) (hf : f (modH p x) = z)
        (h0 : f 0 = 0) : (p : ℤ) ∣ z :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp (hf.symm.trans (hx ▸ h0))
    obtain ⟨a, ha⟩ := dvd QuaternionAlgebra.re x.re rfl rfl
    obtain ⟨b, hb⟩ := dvd QuaternionAlgebra.imI x.imI rfl rfl
    obtain ⟨c, hc⟩ := dvd QuaternionAlgebra.imJ x.imJ rfl rfl
    obtain ⟨d, hd⟩ := dvd QuaternionAlgebra.imK x.imK rfl rfl
    exact ⟨⟨a, b, c, d⟩, by ext <;> simp [ha, hb, hc, hd]⟩
  · rintro ⟨y, rfl⟩
    have hp : (p : H (ZMod p)) = 0 := by ext <;> simp
    rw [map_mul, map_natCast, hp, zero_mul]

section Split

variable {F : Type} [Field F]

private abbrev Mat (F : Type) := Matrix (Fin 2) (Fin 2) F

private def lower (b : F) : F := b - 2 - b ^ 2

private def hMat (b : F) : Mat F := !![b, 1; lower b, b]

private def iMat (a : F) : Mat F := !![a, 0; 0, -a]

private def splitBasis (b a : F) (hb : 2 * b = 1) (ha : a * a = -1) :
    QuaternionAlgebra.Basis (Mat F) (-2 : F) 1 (-1) where
  i := hMat b
  j := iMat a
  k := hMat b * iMat a
  i_mul_i := by
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [hMat, lower, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first
      | linear_combination hb
      | linear_combination (b - 2 - b ^ 2) * hb
      | ring
  j_mul_j := by
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [iMat, Matrix.mul_apply, Fin.sum_univ_two, ha]
  i_mul_j := rfl
  j_mul_i := by
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [hMat, iMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination a * hb | linear_combination -a * hb | ring

private def split (b a : F) (hb : 2 * b = 1) (ha : a * a = -1) :
    H F →ₐ[F] Mat F := (splitBasis b a hb ha).liftHom

private theorem split_entries (b a : F) (hb : 2 * b = 1) (ha : a * a = -1) (x : H F) :
    split b a hb ha x =
      !![x.re + b * x.imI + a * x.imJ + b * a * x.imK, x.imI - a * x.imK;
         lower b * (x.imI + a * x.imK), x.re + b * x.imI - a * x.imJ - b * a * x.imK] := by
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [split, splitBasis, QuaternionAlgebra.Basis.lift, hMat, iMat,
      Matrix.algebraMap_matrix_apply] <;> ring

private theorem split_injective (b a : F) (hb : 2 * b = 1) (ha : a * a = -1)
    (h7 : (7 : F) ≠ 0) : Function.Injective (split b a hb ha) := by
  have h2 : (2 : F) ≠ 0 := by rintro h; simp [h] at hb
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have hl : lower b ≠ 0 := by
    intro hl
    apply h7
    dsimp [lower] at hl
    linear_combination (1 - 2 * b) * hb - 4 * hl
  apply (injective_iff_map_eq_zero (split b a hb ha)).mpr
  intro x hx
  rw [split_entries] at hx
  have h01 := congrFun (congrFun hx (0 : Fin 2)) (1 : Fin 2)
  have h10 := congrFun (congrFun hx (1 : Fin 2)) (0 : Fin 2)
  have h00 := congrFun (congrFun hx (0 : Fin 2)) (0 : Fin 2)
  have h11 := congrFun (congrFun hx (1 : Fin 2)) (1 : Fin 2)
  simp at h01 h10 h00 h11
  have h10' := h10.resolve_left hl
  have hk : x.imK = 0 := by
    apply (mul_eq_zero.mp ((mul_eq_zero.mp (show 2 * (a * x.imK) = 0 by
      linear_combination h10' - h01)).resolve_left h2)).resolve_left ha0
  have hi : x.imI = 0 := by simpa [hk] using h01
  simp only [hi, hk, mul_zero, add_zero, sub_zero] at h00 h11
  have hj : x.imJ = 0 := by
    apply (mul_eq_zero.mp ((mul_eq_zero.mp (show 2 * (a * x.imJ) = 0 by
      linear_combination h00 - h11)).resolve_left h2)).resolve_left ha0
  have hr : x.re = 0 := by simpa [hj] using h00
  exact QuaternionAlgebra.ext hr hi hj hk

private theorem split_surjective (b a : F) (hb : 2 * b = 1) (ha : a * a = -1)
    (h7 : (7 : F) ≠ 0) : Function.Surjective (split b a hb ha) := by
  have hi := split_injective b a hb ha h7
  have hr : Module.finrank F (H F) = Module.finrank F (Mat F) := by
    rw [QuaternionAlgebra.finrank_eq_four, Module.finrank_matrix]
    simp
  change Function.Surjective (split b a hb ha).toLinearMap
  exact LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq ((LinearMap.finrank_range_of_inj hi).trans hr))

end Split

private theorem split_order (p : ℕ) [Fact p.Prime] (b a : ZMod p)
    (hb : 2 * b = 1) (ha : a * a = -1) (h7 : (7 : ZMod p) ≠ 0) :
    ∃ ρ : order →+* Mat (ZMod p), SplitReduction order p 2 ρ ∧
      ∀ u : orderˣ, ∀ i j : Fin 2, j < i → ρ (u : order) i j = 0 := by
  let f := orderEquiv.symm.toRingHom
  let ρ := (split b a hb ha).toRingHom.comp ((modH p).comp f)
  refine ⟨ρ, ⟨(split_surjective b a hb ha h7).comp
    ((modH_surjective p).comp orderEquiv.symm.surjective), ?_⟩, ?_⟩
  · intro x
    change split b a hb ha (modH p (f x)) = 0 ↔ _
    rw [← map_zero (split b a hb ha),
      (split_injective b a hb ha h7).eq_iff, modH_zero]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨orderEquiv y, orderEquiv.symm.injective ?_⟩
      simpa [f] using hy
    · rintro ⟨y, rfl⟩
      exact ⟨f y, by simp⟩
  · intro u i j hij
    obtain ⟨hs, ht⟩ := unit_coords (f (u : order)) (u.isUnit.map f)
    have hzero : ρ (u : order) 1 0 = 0 := by
      change split b a hb ha (modH p (f (u : order))) 1 0 = 0
      rw [split_entries]
      simp [modH, mapH, hs, ht]
    have indices : ∀ i j : Fin 2, j < i → i = 1 ∧ j = 0 := by decide
    obtain ⟨rfl, rfl⟩ := indices i j hij
    exact hzero

end MO398284

open MO398284 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_398284.main) := by
  intro h
  let : IsSimpleRing (H ℚ) := simple
  have hr : Module.finrank ℚ (H ℚ) = 2 ^ 2 := by
    rw [QuaternionAlgebra.finrank_eq_four]
    rfl
  obtain ⟨N, hN⟩ := h 2 (by decide) (H ℚ) center hr order order_max
  obtain ⟨p, hp, hpgt, hpmod⟩ :=
    Nat.exists_prime_gt_modEq_one (k := 4) (max N 7) (by decide)
  have hpN := (le_max_left N 7).trans_lt hpgt
  have hp7 := (le_max_right N 7).trans_lt hpgt
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h7 : (7 : ZMod p) ≠ 0 := by
    change ((7 : ℕ) : ZMod p) ≠ 0
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp7
  have hsq : IsSquare (-1 : ZMod p) := by
    apply ZMod.exists_sq_eq_neg_one_iff.mpr
    change p % 4 = 1 % 4 at hpmod
    omega
  obtain ⟨a, ha⟩ := hsq
  obtain ⟨ρ, hρ, hdiag⟩ := split_order p (2 : ZMod p)⁻¹ a (mul_inv_cancel₀ h2) ha.symm h7
  obtain ⟨u, i, j, hij, hu⟩ := hN p hp hpN ρ hρ
  exact hu (hdiag u i j hij)
