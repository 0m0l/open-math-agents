import OMAStatements.S_mo_118260

open OMA.S_mo_118260
open Polynomial

namespace OMA.P_mo_118260

variable {k : Type} [Field k] [CharZero k]

noncomputable abbrev I (k : Type) [Field k] := Ideal.comap (Polynomial.evalRingHom (0 : k)) ⊥

lemma unit_u (a : k) : IsUnit (unitAt a) := by
  apply (IsLocalization.AtPrime.isUnit_to_map_iff (LocalRingAtZero k) (I k) _).2
  simp [I, Ideal.mem_primeCompl_iff, Ideal.mem_comap]

lemma no_square (a b : k) (ha : a ≠ 0) (hab : a ≠ b) (z : LocalRingAtZero k) :
    unitAt a ≠ unitAt b * z ^ 2 := by
  intro h
  classical
  obtain ⟨⟨n,d⟩, hn⟩ := IsLocalization.surj (I k).primeCompl z
  let f := fun c : k => (1 - C c * X : k[X])
  have hf (c : k) : f c ≠ 0 := by
    intro e
    have := congrArg (eval 0) e
    simp [f] at this
  have hd : (d : k[X]) ≠ 0 := by
    intro e
    have := d.property
    simp [e, Ideal.mem_primeCompl_iff] at this
  have hn0 : n ≠ 0 := by
    intro e
    rw [e, map_zero] at hn
    have hz : z = 0 := (mul_eq_zero.mp hn).resolve_right
      (by simpa only [map_zero] using
        (IsLocalization.injective (LocalRingAtZero k) (I k).primeCompl_le_nonZeroDivisors |>.ne hd))
    exact (unit_u a).ne_zero (by simpa [hz] using h)
  have hp : f a * (d : k[X]) ^ 2 = f b * n ^ 2 := by
    apply IsLocalization.injective (LocalRingAtZero k) (I k).primeCompl_le_nonZeroDivisors
    simp only [map_mul, map_pow]
    change unitAt a * _ = unitAt b * _
    rw [h, ← hn]
    ring
  have hfa : rootMultiplicity a⁻¹ (f a) = 1 := by
    have e : f a = C (-a) * (X - C a⁻¹) := by
      simp only [f, mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ ha, C_neg, C_1]
      ring
    rw [e, rootMultiplicity_mul (mul_ne_zero (by simp [ha]) (X_sub_C_ne_zero _)),
      rootMultiplicity_C, rootMultiplicity_X_sub_C_self]
  have hfb : rootMultiplicity a⁻¹ (f b) = 0 := by
    apply rootMultiplicity_eq_zero
    intro hroot
    have h' : 1 - b * a⁻¹ = 0 := by simpa [f, IsRoot] using hroot
    have he : b * a⁻¹ = 1 := by linear_combination -h'
    apply hab
    calc
      a = 1 * a := by simp
      _ = (b * a⁻¹) * a := by rw [he]
      _ = b := by rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]
  have hm := congrArg (rootMultiplicity a⁻¹) hp
  simp only [rootMultiplicity_mul (mul_ne_zero (hf a) (pow_ne_zero _ hd)),
    rootMultiplicity_mul (mul_ne_zero (hf b) (pow_ne_zero _ hn0)), hfa, hfb] at hm
  rw [pow_two, pow_two, rootMultiplicity_mul (mul_ne_zero hd hd),
    rootMultiplicity_mul (mul_ne_zero hn0 hn0)] at hm
  omega

lemma quad_etale {R : Type*} [CommRing R] (u : R) (hu : IsUnit u) (h2 : IsUnit (2 : R)) :
    Algebra.Etale R (AdjoinRoot (X ^ 2 - C u)) := by
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp h2
  let P : StandardEtalePair R := {
    f := X ^ 2 - C u
    monic_f := monic_X_pow_sub_C u (by decide)
    g := 1
    cond := by
      refine ⟨C (w * v) * X, -C v, 0, ?_⟩
      simp only [derivative_sub, derivative_C, sub_zero, derivative_X_pow, show 2 - 1 = 1 by decide,
        pow_one, pow_zero, ← C_mul]
      have h' : C ((2 : ℕ) : R) * C (w * v) = C v := by
        rw [← C_mul, Nat.cast_ofNat, ← mul_assoc, hw, one_mul]
      have h'' : C u * C v = (1 : R[X]) := by rw [← C_mul, hv, C_1]
      linear_combination (X ^ 2) * h' + h''
  }
  have he : IsUnit (AdjoinRoot.mk P.f P.g) := by simp [P]
  exact Algebra.Etale.of_equiv (P.equivAwayAdjoinRoot.trans
    ((IsLocalization.atUnit (AdjoinRoot P.f) _ _ he).symm.restrictScalars R))

lemma no_hom (a b : k) (ha : a ≠ 0) (hab : a ≠ b)
    (e : Cover a →ₐ[LocalRingAtZero k] Cover b) : False := by
  let R := LocalRingAtZero k
  let f := fun c : k => (X ^ 2 - C (unitAt c) : R[X])
  let r := fun c : k => AdjoinRoot.root (f c)
  let m := algebraMap R (Cover b)
  have hr (c : k) : r c ^ 2 = algebraMap R (Cover c) (unitAt c) := by
    have h := AdjoinRoot.aeval_eq (f := f c) (f c)
    rw [AdjoinRoot.mk_self] at h
    simpa [f, r, sub_eq_zero] using h
  let pb := AdjoinRoot.powerBasis' (monic_X_pow_sub_C (unitAt b) (by decide : 2 ≠ 0))
  have hd : pb.dim = 2 := natDegree_X_pow_sub_C
  let B := pb.basis.reindex (finCongr hd)
  have hB0 : B 0 = (1 : Cover b) := by
    rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
    simp
  have hB1 : B 1 = r b := by
    rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
    simp [pb, r, f]
  let x := B.repr (e (r a)) 0
  let y := B.repr (e (r a)) 1
  have hxy : m x + m y * r b = e (r a) := by
    simpa [Fin.sum_univ_two, hB0, hB1, Algebra.smul_def, x, y, m] using B.sum_repr (e (r a))
  have hh : m (x ^ 2 + y ^ 2 * unitAt b) + m (2 * x * y) * r b = m (unitAt a) := by
    have h := congrArg e (hr a)
    have hm : e (algebraMap R (Cover a) (unitAt a)) = m (unitAt a) := e.commutes _
    rw [map_pow, hm] at h
    rw [← hxy] at h
    rw [← h]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    have hroot : m (unitAt b) = r b ^ 2 := (hr b).symm
    rw [hroot]
    ring
  have hc (s t v : R) (h : m s + m t * r b = m v) : s = v ∧ t = 0 := by
    have H : s • B 0 + t • B 1 = v • B 0 := by simpa [hB0, hB1, Algebra.smul_def, m] using h
    constructor
    · have h0 := congrArg (fun z => B.repr z 0) H
      simpa [Module.Basis.repr_self] using h0
    · have h1 := congrArg (fun z => B.repr z 1) H
      simpa [Module.Basis.repr_self] using h1
  obtain ⟨h₁,h₂⟩ := hc _ _ _ hh
  have ht : (2 : R) ≠ 0 := by
    have hi := IsLocalization.injective (LocalRingAtZero k) (I k).primeCompl_le_nonZeroDivisors
    simpa only [map_ofNat, map_zero] using hi.ne (two_ne_zero : (2 : k[X]) ≠ 0)
  rcases mul_eq_zero.mp h₂ with h | h
  · have hx : x = 0 := (mul_eq_zero.mp h).resolve_left ht
    apply no_square a b ha hab y
    rw [← h₁, hx]
    ring
  · apply no_square a 0 ha ha x
    have hzero : unitAt (0 : k) = 1 := by simp [unitAt]
    rw [← h₁, h, hzero]
    ring

end OMA.P_mo_118260

open OMA.P_mo_118260

theorem OMA.solution : type_of% @OMA.S_mo_118260.main := by
  intro k _ _ _
  refine ⟨?_, ?_, ?_⟩
  · apply IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (P := I k)
    intro h
    have hm : (X : k[X]) ∈ I k := by simp [I, Ideal.mem_comap]
    simpa [h] using hm
  · intro a
    have hm := monic_X_pow_sub_C (unitAt a) (by decide : 2 ≠ 0)
    have h2 : IsUnit (2 : LocalRingAtZero k) := by
      rw [← map_ofNat (algebraMap k[X] (LocalRingAtZero k)) 2]
      apply (IsLocalization.AtPrime.isUnit_to_map_iff (LocalRingAtZero k) (I k) _).2
      simp [I, Ideal.mem_primeCompl_iff, Ideal.mem_comap]
    exact ⟨quad_etale _ (unit_u a) h2, hm.free_adjoinRoot, (AdjoinRoot.powerBasis' hm).finrank.trans natDegree_X_pow_sub_C⟩
  · intro a b hab
    constructor
    intro e
    by_cases ha : a = 0
    · exact no_hom b a (by aesop) hab.symm e.symm.toAlgHom
    · exact no_hom a b ha hab e.toAlgHom
