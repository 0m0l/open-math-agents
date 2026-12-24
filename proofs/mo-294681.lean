import OMAStatements.S_mo_294681

open OMA.S_mo_294681
open MvPolynomial

namespace OMA.P_mo_294681

private noncomputable def shift (a : K) : Plane →ₐ[K] Plane :=
  aeval fun i => if i = 0 then X 0 else X 1 + C a * X 0 ^ 2

private lemma shift_x (a : K) : shift a (X 0) = X 0 := by
  simp [shift]

private lemma shift_y (a : K) :
    shift a (X 1) = X 1 + C a * X 0 ^ 2 := by
  simp [shift]

private lemma shift_zero : shift 0 = AlgHom.id K Plane := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · exact shift_x 0
  · change shift 0 (X 1) = X 1
    simp [shift_y]

private lemma shift_comp (a b : K) : (shift a).comp (shift b) = shift (a + b) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · change shift a (shift b (X 0)) = shift (a + b) (X 0)
    simp only [shift_x]
  · change shift a (shift b (X 1)) = shift (a + b) (X 1)
    simp only [shift_y, map_add, map_mul, map_pow, shift_x]
    rw [show shift a (C b) = C b from (shift a).commutes b]
    ring

private noncomputable def shiftEquiv (a : K) : Plane ≃ₐ[K] Plane :=
  AlgEquiv.ofAlgHom (shift a) (shift (-a))
    (by rw [shift_comp, add_neg_cancel, shift_zero])
    (by rw [shift_comp, neg_add_cancel, shift_zero])

private noncomputable def action : G →* (Plane ≃ₐ[K] Plane) where
  toFun g := shiftEquiv g.toAdd
  map_one' := by
    apply AlgEquiv.ext
    intro r
    change shift 0 r = r
    rw [shift_zero]
    rfl
  map_mul' g h := by
    apply AlgEquiv.ext
    intro r
    change shift (g.toAdd + h.toAdd) r = shift g.toAdd (shift h.toAdd r)
    exact (AlgHom.congr_fun (shift_comp g.toAdd h.toAdd) r).symm

private abbrev B := Polynomial K ⧸
  Ideal.span ({(Polynomial.X : Polynomial K) ^ 4} : Set (Polynomial K))

private noncomputable def t : B := Ideal.Quotient.mk _ Polynomial.X

private noncomputable def J : Ideal B := Ideal.span ({t ^ 2} : Set B)

private lemma t_fourth : t ^ 4 = 0 := by
  change Ideal.Quotient.mk _ Polynomial.X ^ 4 = 0
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

private lemma t_square_ne_zero : t ^ 2 ≠ 0 := by
  intro ht
  change Ideal.Quotient.mk _ Polynomial.X ^ 2 = 0 at ht
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at ht
  have hc := (Polynomial.X_pow_dvd_iff.mp ht) 2 (by omega)
  simp at hc

private lemma J_square : J ^ 2 = ⊥ := by
  rw [J, Ideal.span_singleton_pow, ← pow_mul]
  change Ideal.span ({t ^ 4} : Set B) = ⊥
  simp [t_fourth]

private lemma square_zero_of_mem {d : B} (hd : d ∈ J) : d ^ 2 = 0 := by
  have hm : d ^ 2 ∈ J ^ 2 := by
    simpa only [pow_two] using Ideal.mul_mem_mul hd hd
  simpa [J_square] using hm

private lemma q_t_ne_zero : Ideal.Quotient.mk J t ≠ 0 :=
  fun ht => t_square_ne_zero (square_zero_of_mem (Ideal.Quotient.eq_zero_iff_mem.mp ht))

private lemma fixedRing_obstructions (σ : Plane ≃ₐ[K] Plane)
    (hx : σ (X 0) = X 0) (hy : σ (X 1) = X 1 + X 0 ^ 2) :
    ¬ Algebra.Smooth K (fixedRing σ) ∧ ¬ IsReduced (fixedRing σ) := by
  let q := Ideal.Quotient.mkₐ K J
  let f : Plane →ₐ[K] B ⧸ J := aeval fun i => if i = 0 then q t else 0
  have hqt : (q t) ^ 2 = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hfx : f (X 0) = q t := by simp [f]
  have heq : f.comp σ.toAlgHom = f := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change f (σ (X 0)) = f (X 0)
      rw [hx]
    · change f (σ (X 1)) = f (X 1)
      rw [hy, map_add, map_pow, hfx, hqt, add_zero]
  have hker : fixedIdeal σ ≤ RingHom.ker f.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨a, rfl⟩
    change f (σ a - a) = 0
    rw [map_sub, sub_eq_zero]
    exact AlgHom.congr_fun heq a
  let F : fixedRing σ →ₐ[K] B ⧸ J :=
    Ideal.Quotient.liftₐ (fixedIdeal σ) f (fun _ ha => hker ha)
  let x : fixedRing σ := Ideal.Quotient.mk _ (X 0)
  have hx_sq : x ^ 2 = 0 := by
    change Ideal.Quotient.mk (fixedIdeal σ) (X 0) ^ 2 = 0
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    have hm : σ (X 1) - X 1 ∈ fixedIdeal σ := Ideal.subset_span ⟨X 1, rfl⟩
    simpa [hy] using hm
  have hFx : F x = q t := hfx
  constructor
  · intro h
    obtain ⟨L, hL⟩ := Algebra.FormallySmooth.comp_surjective K (fixedRing σ) J J_square F
    have hq : q (L x) = q t := (AlgHom.congr_fun hL x).trans hFx
    have hd : L x - t ∈ J := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q (L x - t) = 0
      rw [map_sub, hq, sub_self]
    have hd_sq := square_zero_of_mem hd
    have hL_sq : (L x) ^ 2 = 0 := by rw [← map_pow, hx_sq, map_zero]
    have htwo : (2 : B) = 0 := by
      have hk : (2 : K) = 0 := by decide
      simpa only [map_ofNat, map_zero] using congrArg (algebraMap K B) hk
    apply t_square_ne_zero
    calc
      t ^ 2 = (L x - t) ^ 2 - (L x) ^ 2 + 2 * (L x * t) := by ring
      _ = 0 := by rw [hd_sq, hL_sq, htwo]; simp
  · intro h
    have hz : x = 0 := isNilpotent_iff_eq_zero.mp ⟨2, hx_sq⟩
    exact q_t_ne_zero (hFx.symm.trans (by rw [hz, map_zero]))

end OMA.P_mo_294681

open OMA.P_mo_294681 in
theorem OMA.solution : type_of% @OMA.S_mo_294681.main := by
  have hx : action (Multiplicative.ofAdd 1) (X 0) = X 0 := shift_x 1
  have hy : action (Multiplicative.ofAdd 1) (X 1) = X 1 + X 0 ^ 2 := by
    change shift (1 : K) (X 1) = _
    simp [shift_y]
  exact ⟨action, hx, hy, ⟨inferInstance, inferInstance⟩, inferInstance,
    fixedRing_obstructions _ hx hy⟩
