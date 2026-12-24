import OMAReductions.R_arxiv_2405_01166_R1

namespace OMA.P_arxiv_2405_01166_R1_H1

open OMA.S_arxiv_2405_01166

private noncomputable abbrev R (N : ℕ) := MvPolynomial (Fin N) ℚ
private noncomputable abbrev e (N : ℕ) (k : ℕ) : R N := MvPolynomial.esymm (Fin N) ℚ k
private noncomputable abbrev ps (N : ℕ) (k : ℕ) : R N := MvPolynomial.psum (Fin N) ℚ k
private noncomputable abbrev xVar {N : ℕ} (c : Fin N) : R N := MvPolynomial.X c
private noncomputable abbrev T (N : ℕ) : PowerSeries (R N) := PowerSeries.X

private noncomputable def E (N : ℕ) : PowerSeries (R N) :=
  ∏ c : Fin N, (1 + PowerSeries.C (xVar c) * T N)

private noncomputable def E' (N : ℕ) : PowerSeries (R N) :=
  PowerSeries.derivative (R N) (E N)

private noncomputable def E'' (N : ℕ) : PowerSeries (R N) :=
  PowerSeries.derivative (R N) (E' N)

private noncomputable def D (N : ℕ) : PowerSeries (R N) :=
  E N - T N * E' N

private noncomputable def E_c {N : ℕ} (c : Fin N) : PowerSeries (R N) :=
  ∏ i ∈ Finset.univ.erase c, (1 + PowerSeries.C (xVar i) * T N)

private noncomputable def E_cj {N : ℕ} (c j : Fin N) : PowerSeries (R N) :=
  ∏ i ∈ (Finset.univ.erase c).erase j, (1 + PowerSeries.C (xVar i) * T N)

private noncomputable def P (N : ℕ) (r : ℕ) : PowerSeries (R N) :=
  ∑ c : Fin N, PowerSeries.C (xVar c ^ r) * E_c c

private noncomputable def Q (N : ℕ) (r s : ℕ) : PowerSeries (R N) :=
  ∑ c : Fin N, ∑ j ∈ Finset.univ.erase c, PowerSeries.C (xVar c ^ r * xVar j ^ s) * E_cj c j

private lemma coeff_C_mul_T_pow {A : Type*} [CommRing A] (r : A) (m k : ℕ) :
    PowerSeries.coeff k (PowerSeries.C r * (PowerSeries.X : PowerSeries A) ^ m) =
      if k = m then r else 0 := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs <;> simp

private lemma coeff_T_pow_mul {A : Type*} [CommRing A] (m k : ℕ) (f : PowerSeries A) :
    PowerSeries.coeff (k + m) ((PowerSeries.X : PowerSeries A) ^ m * f) =
      PowerSeries.coeff k f := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, ← Nat.add_assoc, PowerSeries.coeff_succ_X_mul, ih]

private lemma coeff_T_pow_mul_lt {A : Type*} [CommRing A] {m k : ℕ} (h : k < m)
    (f : PowerSeries A) :
    PowerSeries.coeff k ((PowerSeries.X : PowerSeries A) ^ m * f) = 0 := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero =>
      rw [pow_succ', mul_assoc]
      simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    | succ k =>
      rw [pow_succ', mul_assoc, PowerSeries.coeff_succ_X_mul]
      exact ih (by omega)

private lemma coeff_E (N k : ℕ) : PowerSeries.coeff k (E N) = e N k := by
  have hprod : E N = ∑ t ∈ (Finset.univ : Finset (Fin N)).powerset,
      PowerSeries.C (∏ c ∈ t, xVar c) * T N ^ t.card := by
    rw [E, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, map_prod]
  rw [hprod, map_sum]
  simp only [coeff_C_mul_T_pow]
  unfold e
  rw [MvPolynomial.esymm, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext t
  simp [Finset.mem_powersetCard, eq_comm]

private lemma constantCoeff_D (N : ℕ) : PowerSeries.constantCoeff (D N) = 1 := by
  rw [D, map_sub, map_mul, PowerSeries.constantCoeff_X, zero_mul, sub_zero,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_E, e, MvPolynomial.esymm_zero]

private lemma isUnit_D (N : ℕ) : IsUnit (D N) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_D]; exact isUnit_one)

private lemma deriv_prod {ι : Type*} [DecidableEq ι] {A : Type*} [CommRing A]
    (s : Finset ι) (f : ι → PowerSeries A) :
    PowerSeries.derivative A (∏ i ∈ s, f i) =
      ∑ i ∈ s, PowerSeries.derivative A (f i) * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp [Derivation.map_one_eq_zero]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul,
      Finset.mul_sum, Finset.sum_insert ha, Finset.erase_insert ha, add_comm,
      mul_comm (∏ i ∈ s, f i)]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (by simp [ha]), mul_left_comm]

private lemma deriv_factor {N : ℕ} (c : Fin N) :
    PowerSeries.derivative (R N) (1 + PowerSeries.C (xVar c) * T N) = PowerSeries.C (xVar c) := by
  rw [map_add, PowerSeries.derivative_one, zero_add, Derivation.leibniz,
    PowerSeries.derivative_C, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul,
    mul_one, mul_zero, add_zero]

private lemma E'_eq_P_one (N : ℕ) : E' N = P N 1 := by
  rw [E', E, deriv_prod]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [deriv_factor, E_c, pow_one]

private lemma E_cj_symm {N : ℕ} (c j : Fin N) : E_cj c j = E_cj j c := by
  rw [E_cj, E_cj, Finset.erase_right_comm]

private lemma E_eq_mul_E_c {N : ℕ} (c : Fin N) :
    E N = (1 + PowerSeries.C (xVar c) * T N) * E_c c := by
  rw [E, E_c, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c)]

private lemma E_c_eq_mul_E_cj {N : ℕ} {c j : Fin N} (h : j ≠ c) :
    E_c c = (1 + PowerSeries.C (xVar j) * T N) * E_cj c j := by
  rw [E_c, E_cj,
    ← Finset.mul_prod_erase (Finset.univ.erase c) _ (Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩)]

private lemma E''_eq_Q_one_one (N : ℕ) : E'' N = Q N 1 1 := by
  rw [E'', E'_eq_P_one, P, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Derivation.leibniz, PowerSeries.derivative_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
    E_c, deriv_prod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [deriv_factor, E_cj, pow_one, pow_one, map_mul, mul_assoc]

private lemma sum_erase_comm {α : Type*} [Fintype α] [DecidableEq α] {M : Type*} [AddCommMonoid M]
    (f : α → α → M) :
    (∑ c : α, ∑ j ∈ Finset.univ.erase c, f c j) =
      ∑ j : α, ∑ c ∈ Finset.univ.erase j, f c j := by
  have herase : ∀ x : α, Finset.univ.erase x = Finset.univ.filter (· ≠ x) := fun x => by
    ext y; simp [Finset.mem_erase]
  simp only [herase, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => ?_
  simp [eq_comm]

private lemma Q_symm (N r s : ℕ) : Q N r s = Q N s r := by
  rw [Q, Q, sum_erase_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => ?_
  rw [E_cj_symm, mul_comm (xVar c ^ r) (xVar j ^ s)]

private lemma P_rec (N r : ℕ) : P N r + T N * P N (r + 1) = PowerSeries.C (ps N r) * E N := by
  have h1 : ∀ c : Fin N,
      PowerSeries.C (xVar c ^ r) * E_c c + T N * (PowerSeries.C (xVar c ^ (r + 1)) * E_c c) =
        PowerSeries.C (xVar c ^ r) * E N := by
    intro c
    rw [E_eq_mul_E_c c, pow_succ, map_mul]
    ring
  calc P N r + T N * P N (r + 1)
      = ∑ c : Fin N, (PowerSeries.C (xVar c ^ r) * E_c c +
          T N * (PowerSeries.C (xVar c ^ (r + 1)) * E_c c)) := by
        rw [P, P, Finset.mul_sum, Finset.sum_add_distrib]
    _ = ∑ c : Fin N, PowerSeries.C (xVar c ^ r) * E N := Finset.sum_congr rfl fun c _ => h1 c
    _ = PowerSeries.C (ps N r) * E N := by
        rw [← Finset.sum_mul, ps, MvPolynomial.psum, map_sum]

private lemma Q_rec (N r s : ℕ) :
    Q N r s + T N * Q N (r + 1) s = PowerSeries.C (ps N r) * P N s - P N (r + s) := by
  have h1 : ∀ j : Fin N,
      (∑ c ∈ Finset.univ.erase j,
        (PowerSeries.C (xVar c ^ r * xVar j ^ s) * E_cj c j +
          T N * (PowerSeries.C (xVar c ^ (r + 1) * xVar j ^ s) * E_cj c j))) =
      PowerSeries.C (ps N r) * (PowerSeries.C (xVar j ^ s) * E_c j) -
        PowerSeries.C (xVar j ^ (r + s)) * E_c j := by
    intro j
    have hterm : ∀ c ∈ Finset.univ.erase j,
        PowerSeries.C (xVar c ^ r * xVar j ^ s) * E_cj c j +
          T N * (PowerSeries.C (xVar c ^ (r + 1) * xVar j ^ s) * E_cj c j) =
        PowerSeries.C (xVar c ^ r) * (PowerSeries.C (xVar j ^ s) * E_c j) := by
      intro c hc
      have hcj : c ≠ j := (Finset.mem_erase.mp hc).1
      rw [E_cj_symm c j, E_c_eq_mul_E_cj hcj, pow_succ, map_mul, map_mul, map_mul]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
      eq_sub_iff_add_eq.mpr (Finset.sum_erase_add Finset.univ (fun c => PowerSeries.C (xVar c ^ r)) (Finset.mem_univ j)),
      ps, MvPolynomial.psum, map_sum, sub_mul, pow_add, map_mul]
    ring
  have swap_sum :
      Q N r s + T N * Q N (r + 1) s =
      ∑ j : Fin N, ∑ c ∈ Finset.univ.erase j,
        (PowerSeries.C (xVar c ^ r * xVar j ^ s) * E_cj c j +
          T N * (PowerSeries.C (xVar c ^ (r + 1) * xVar j ^ s) * E_cj c j)) := by
    rw [Q, Q, Finset.mul_sum, ← Finset.sum_add_distrib]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact sum_erase_comm _
  rw [swap_sum, Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib,
    ← Finset.mul_sum, P, P]

private lemma ps_one (N : ℕ) : ps N 1 = e N 1 := by
  have h := MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) ℚ 1 (by omega)
  have hf : (Finset.HasAntidiagonal.antidiagonal (1 : ℕ)).filter
      (fun a : ℕ × ℕ => a.1 ∈ Set.Ioo 0 1) = ∅ := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_Ioo,
      Finset.notMem_empty, iff_false, not_and]
    omega
  rw [hf, Finset.sum_empty, sub_zero] at h
  simp [ps, e, h]

private lemma ps_two (N : ℕ) : ps N 2 = e N 1 ^ 2 - 2 * e N 2 := by
  have h := MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) ℚ 2 (by omega)
  have hf : (Finset.HasAntidiagonal.antidiagonal (2 : ℕ)).filter
      (fun a : ℕ × ℕ => a.1 ∈ Set.Ioo 0 2) = {(1, 1)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_Ioo,
      Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [hf, Finset.sum_singleton] at h
  change ps N 2 = _ at h
  rw [h, show MvPolynomial.psum (Fin N) ℚ 1 = e N 1 from ps_one N]
  change (-1 : R N) ^ (2 + 1) * ↑(2 : ℕ) * e N 2 - (-1 : R N) ^ 1 * e N 1 * e N 1 = _
  ring

private lemma ps_three (N : ℕ) : ps N 3 = e N 1 ^ 3 - 3 * e N 1 * e N 2 + 3 * e N 3 := by
  have h := MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) ℚ 3 (by omega)
  have hf : (Finset.HasAntidiagonal.antidiagonal (3 : ℕ)).filter
      (fun a : ℕ × ℕ => a.1 ∈ Set.Ioo 0 3) = {(1, 2), (2, 1)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_Ioo,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [hf, Finset.sum_pair (by decide)] at h
  change ps N 3 = _ at h
  rw [h, show MvPolynomial.psum (Fin N) ℚ 2 = ps N 2 from rfl,
    show MvPolynomial.psum (Fin N) ℚ 1 = ps N 1 from rfl, ps_one, ps_two]
  change (-1 : R N) ^ (3 + 1) * ↑(3 : ℕ) * e N 3 -
    ((-1 : R N) ^ 1 * e N 1 * (e N 1 ^ 2 - 2 * e N 2) +
      (-1 : R N) ^ 2 * e N 2 * e N 1) = _
  ring

private lemma ps_four (N : ℕ) :
    ps N 4 = e N 1 ^ 4 - 4 * e N 1 ^ 2 * e N 2 + 4 * e N 1 * e N 3 + 2 * e N 2 ^ 2 - 4 * e N 4 := by
  have h := MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) ℚ 4 (by omega)
  have hf : (Finset.HasAntidiagonal.antidiagonal (4 : ℕ)).filter
      (fun a : ℕ × ℕ => a.1 ∈ Set.Ioo 0 4) = {(1, 3), (2, 2), (3, 1)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_Ioo,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [hf, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h
  change ps N 4 = _ at h
  rw [h, show MvPolynomial.psum (Fin N) ℚ 3 = ps N 3 from rfl,
    show MvPolynomial.psum (Fin N) ℚ 2 = ps N 2 from rfl,
    show MvPolynomial.psum (Fin N) ℚ 1 = ps N 1 from rfl, ps_one, ps_two, ps_three]
  change (-1 : R N) ^ (4 + 1) * ↑(4 : ℕ) * e N 4 -
    ((-1 : R N) ^ 1 * e N 1 * (e N 1 ^ 3 - 3 * e N 1 * e N 2 + 3 * e N 3) +
      ((-1 : R N) ^ 2 * e N 2 * (e N 1 ^ 2 - 2 * e N 2) +
        (-1 : R N) ^ 3 * e N 3 * e N 1)) = _
  ring

private noncomputable def N_t (N : ℕ) : PowerSeries (R N) :=
  (5 * T N ^ 2 + 4 * T N ^ 3 * PowerSeries.C (e N 1) + 4 * T N ^ 4 * PowerSeries.C (e N 2)) * E'' N
  + (-16 * T N - 16 * T N ^ 2 * PowerSeries.C (e N 1) - 16 * T N ^ 3 * PowerSeries.C (e N 2)
     - 6 * T N ^ 4 * PowerSeries.C (e N 3) - 2 * T N ^ 4 * PowerSeries.C (e N 1 * e N 2)
     + 8 * T N ^ 5 * PowerSeries.C (e N 4) + 4 * T N ^ 5 * PowerSeries.C (e N 1 * e N 3)) * E' N
  + (16 * T N * PowerSeries.C (e N 1) + 22 * T N ^ 2 * PowerSeries.C (e N 2)
     + 18 * T N ^ 3 * PowerSeries.C (e N 3) + 2 * T N ^ 3 * PowerSeries.C (e N 1 * e N 2)
     + 4 * T N ^ 4 * PowerSeries.C (e N 4) + 2 * T N ^ 4 * PowerSeries.C (e N 2 ^ 2)
     - 4 * T N ^ 4 * PowerSeries.C (e N 1 * e N 3)) * E N

private lemma poly_part2 {A : Type*} [CommRing A]
    (T E E1 E2 e1 e2 e3 e4 p1 p2 p3 p4 TP1 TP2 TP3 TP4 TP5
      TQ11 TQ21 TQ31 TQ41 TQ51 TQ22 TQ32 TQ42 TQ33 : A)
    (hp1 : p1 = e1)
    (hp2 : p2 = e1 ^ 2 - 2 * e2)
    (hp3 : p3 = e1 ^ 3 - 3 * e1 * e2 + 3 * e3)
    (hp4 : p4 = e1 ^ 4 - 4 * e1 ^ 2 * e2 + 4 * e1 * e3 + 2 * e2 ^ 2 - 4 * e4)
    (hTP1 : TP1 = E1)
    (hTP2 : TP2 = p1 * E - TP1)
    (hTP3 : TP3 = p2 * T * E - TP2)
    (hTP4 : TP4 = p3 * T ^ 2 * E - TP3)
    (hTP5 : TP5 = p4 * T ^ 3 * E - TP4)
    (hTQ11 : TQ11 = T ^ 2 * E2)
    (hTQ21 : TQ21 = p1 * T ^ 2 * TP1 - T * TP2 - TQ11)
    (hTQ31 : TQ31 = p2 * T ^ 3 * TP1 - T * TP3 - TQ21)
    (hTQ41 : TQ41 = p3 * T ^ 4 * TP1 - T * TP4 - TQ31)
    (hTQ51 : TQ51 = p4 * T ^ 5 * TP1 - T * TP5 - TQ41)
    (hTQ22 : TQ22 = p1 * T ^ 2 * TP2 - T * TP3 - TQ21)
    (hTQ32 : TQ32 = p2 * T ^ 3 * TP2 - T * TP4 - TQ22)
    (hTQ42 : TQ42 = p3 * T ^ 4 * TP2 - T * TP5 - TQ32)
    (hTQ33 : TQ33 = p2 * T ^ 3 * TP3 - T * TP5 - TQ32) :
    (4 * e2 ^ 2 * (T ^ 5 * TP1) - 8 * e1 * e2 * (T ^ 4 * TP2) +
      (4 * e1 ^ 2 + 8 * e2) * (T ^ 3 * TP3) - 8 * e1 * (T ^ 2 * TP4) + 4 * (T * TP5)) -
    (4 * e2 ^ 2 * (T ^ 4 * TQ11) - 8 * e1 * e2 * (T ^ 3 * TQ21) +
      (4 * e1 ^ 2 + 8 * e2) * (T ^ 2 * TQ31) - 8 * e1 * (T * TQ41) + 4 * TQ51) +
    (4 * e2 ^ 2 * (T ^ 4 * TQ11) - 8 * e1 * e2 * (T ^ 3 * TQ21) +
      (8 * e2 + 2 * e1 ^ 2) * (T ^ 2 * TQ31) - 4 * e1 * (T * TQ41) + 2 * TQ51 +
      (4 * e2 + 2 * e1 ^ 2) * (T ^ 2 * TQ22) - 8 * e1 * (T * TQ32) + 4 * TQ42 + 3 * TQ33) =
    (5 * T ^ 2 + 4 * T ^ 3 * e1 + 4 * T ^ 4 * e2) * E2 +
    (-16 * T - 16 * T ^ 2 * e1 - 16 * T ^ 3 * e2 - 6 * T ^ 4 * e3 - 2 * T ^ 4 * (e1 * e2) +
      8 * T ^ 5 * e4 + 4 * T ^ 5 * (e1 * e3)) * E1 +
    (16 * T * e1 + 22 * T ^ 2 * e2 + 18 * T ^ 3 * e3 + 2 * T ^ 3 * (e1 * e2) +
      4 * T ^ 4 * e4 + 2 * T ^ 4 * e2 ^ 2 - 4 * T ^ 4 * (e1 * e3)) * E := by
  subst hTQ33 hTQ42 hTQ32 hTQ22 hTQ51 hTQ41 hTQ31 hTQ21 hTQ11
  subst hTP5 hTP4 hTP3 hTP2 hTP1 hp4 hp3 hp2 hp1
  ring

private lemma poly_part3 {A : Type*} [CommRing A]
    (T E E1 E2 e1 e2 e3 e4 G : A)
    (hDG : (E - T * E1) * G = 1) :
    let D := E - T * E1
    let a := 1 - D
    let sp := E - 1 - e1 * T
    let sk := T * E1 - e1 * T
    let su := T ^ 2 * E2 - 2 * a
    let e2T2 := T ^ 2 * e2
    let e3T3 := T ^ 3 * e3
    let e4T4 := T ^ 4 * e4
    let lyz := 10 * a * a - (12 * e4T4 + 12 * e3T3 + 6 * e2T2) * a - 2 * e2T2 * e2T2
    let m0p1 := 5 * su + 4 * a - 6 * sp + 8 * e2T2
    let m0p2 := 2 * e2T2 * (2 * su + 3 * a) + (5 * su + 4 * a - 6 * sp + 2 * e2T2) * a
    let m0l1 := 10 * sk - (16 * e2T2 + 18 * e3T3 + 16 * e4T4)
    let m0l2 := 10 * sk * a - (12 * e4T4 + 12 * e3T3 + 6 * e2T2) * sk - 4 * e2T2 * e2T2
    let m1g := 4 * su + 2 * a
    let m1l1 := 10 * a - (8 * e2T2 + 12 * e3T3 + 12 * e4T4)
    let fsmall := 2 + 2 * e2T2 + T ^ 4 * (12 * e4 + 4 * (e1 * e3) + 2 * e2 ^ 2)
    D * (2 + m0p1 + m0p2 * G - m0l1 - m0l2 - sk * G * lyz +
        T * e1 * (m1g * G - m1l1 - G * lyz) - fsmall) =
      (5 * T ^ 2 + 4 * T ^ 3 * e1 + 4 * T ^ 4 * e2) * E2 +
      (-16 * T - 16 * T ^ 2 * e1 - 16 * T ^ 3 * e2 - 6 * T ^ 4 * e3 - 2 * T ^ 4 * (e1 * e2) +
        8 * T ^ 5 * e4 + 4 * T ^ 5 * (e1 * e3)) * E1 +
      (16 * T * e1 + 22 * T ^ 2 * e2 + 18 * T ^ 3 * e3 + 2 * T ^ 3 * (e1 * e2) +
        4 * T ^ 4 * e4 + 2 * T ^ 4 * e2 ^ 2 - 4 * T ^ 4 * (e1 * e3)) * E := by
  intro D a sp sk su e2T2 e3T3 e4T4 lyz m0p1 m0p2 m0l1 m0l2 m1g m1l1 fsmall
  have h1 : D * (2 + m0p1 + m0p2 * G - m0l1 - m0l2 - sk * G * lyz +
      T * e1 * (m1g * G - m1l1 - G * lyz) - fsmall) =
      (m0p2 - sk * lyz + T * e1 * (m1g - lyz)) * (D * G) +
      D * (2 + m0p1 - m0l1 - m0l2 - T * e1 * m1l1 - fsmall) := by
    ring
  rw [h1, hDG]
  dsimp only [D, a, sp, sk, su, e2T2, e3T3, e4T4, lyz, m0p1, m0p2, m0l1, m0l2, m1g, m1l1, fsmall]
  ring

/-! ## Part 2: Graph side (`D * L = N_t`) -/

private noncomputable def M (N : ℕ) : Matrix (Fin N) (Fin N) (R N) :=
  Matrix.of fun i j => if i = j then 0 else xVar i

private noncomputable def A_mat (N : ℕ) : Matrix (Fin N) (Fin N) (PowerSeries (R N)) :=
  1 - T N • (M N).map PowerSeries.C

private noncomputable def S_mat (N : ℕ) : Matrix (Fin N) (Fin N) (PowerSeries (R N)) :=
  Matrix.of fun i j => PowerSeries.mk fun a => (M N ^ a) i j

private noncomputable def B_mat (N : ℕ) : Matrix (Fin N) (Fin N) (PowerSeries (R N)) :=
  Matrix.of fun i k =>
    if i = k then E_c k - T N * ∑ j ∈ Finset.univ.erase k, PowerSeries.C (xVar j) * E_cj k j
    else T N * PowerSeries.C (xVar i) * E_cj i k

private lemma S_mul_A (N : ℕ) : S_mat N * A_mat N = 1 := by
  refine Matrix.ext fun i k => ?_
  apply PowerSeries.ext
  intro n
  rw [Matrix.mul_apply]
  have hentry : ∀ j : Fin N,
      S_mat N i j * A_mat N j k =
        S_mat N i j * (1 : Matrix (Fin N) (Fin N) (PowerSeries (R N))) j k -
          T N * (S_mat N i j * PowerSeries.C (M N j k)) := by
    intro j
    simp only [A_mat, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    ring
  simp_rw [hentry, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : (∑ j : Fin N, S_mat N i j * (1 : Matrix (Fin N) (Fin N) (PowerSeries (R N))) j k) =
      S_mat N i k := by
    simp [Matrix.one_apply]
  rw [h1, map_sub]
  cases n with
  | zero =>
    simp only [S_mat, Matrix.of_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      PowerSeries.constantCoeff_X, zero_mul, sub_zero, PowerSeries.constantCoeff_mk, pow_zero,
      Matrix.one_apply]
    split_ifs <;> simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, map_sum]
    simp_rw [PowerSeries.coeff_mul_C, S_mat, Matrix.of_apply, PowerSeries.coeff_mk, pow_succ,
      Matrix.mul_apply]
    have hzero : PowerSeries.coeff (n + 1)
        ((1 : Matrix (Fin N) (Fin N) (PowerSeries (R N))) i k) = 0 := by
      simp only [Matrix.one_apply]
      split_ifs <;> simp
    rw [hzero, sub_self]

private lemma A_mul_B (N : ℕ) : A_mat N * B_mat N = D N • 1 := by
  refine Matrix.ext fun i k => ?_
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hii : A_mat N i i * B_mat N i k = B_mat N i k := by
    simp [A_mat, M]
  have hij : ∀ j ∈ Finset.univ.erase i,
      A_mat N i j * B_mat N j k = -(T N * PowerSeries.C (xVar i)) * B_mat N j k := by
    intro j hj
    have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    simp [A_mat, M, hji]
  rw [hii, Finset.sum_congr rfl hij]
  by_cases hik : i = k
  · subst k
    simp only [↓reduceIte, mul_one]
    have hterm : ∀ j ∈ Finset.univ.erase i,
        -(T N * PowerSeries.C (xVar i)) * B_mat N j i =
          -(T N * PowerSeries.C (xVar i)) * (T N * PowerSeries.C (xVar j) * E_cj j i) := by
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [B_mat, hji]
    rw [Finset.sum_congr rfl hterm]
    have hcomb : ∀ j ∈ Finset.univ.erase i,
        (-(T N * (PowerSeries.C (xVar j) * E_cj i j)) +
          -(T N * PowerSeries.C (xVar i)) * (T N * PowerSeries.C (xVar j) * E_cj j i)) =
          -(T N * (PowerSeries.C (xVar j) * E_c j)) := by
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      rw [E_cj_symm i j, E_c_eq_mul_E_cj hji.symm]
      ring
    have hBii : B_mat N i i = E_c i - T N * ∑ j ∈ Finset.univ.erase i, PowerSeries.C (xVar j) * E_cj i j := by
      simp [B_mat]
    rw [hBii, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, add_assoc,
      ← Finset.sum_add_distrib, Finset.sum_congr rfl hcomb, Finset.sum_neg_distrib, ← Finset.mul_sum]
    have hE' : E' N = PowerSeries.C (xVar i) * E_c i +
        ∑ j ∈ Finset.univ.erase i, PowerSeries.C (xVar j) * E_c j := by
      rw [E'_eq_P_one, P, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [pow_one]
    have hE : E N = E_c i + T N * PowerSeries.C (xVar i) * E_c i := by
      rw [E_eq_mul_E_c i]; ring
    rw [D]
    linear_combination -hE + T N * hE'
  · simp only [hik, ↓reduceIte, mul_zero, ← Finset.mul_sum]
    have hki : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hki]
    have hBkk : B_mat N k k =
        E_cj k i + T N * PowerSeries.C (xVar i) * E_cj k i -
          (T N * PowerSeries.C (xVar i) * E_cj k i +
            T N * ∑ m ∈ (Finset.univ.erase k).erase i, PowerSeries.C (xVar m) * E_cj k m) := by
      have hik' : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩
      simp only [B_mat, Matrix.of_apply, ↓reduceIte]
      rw [E_c_eq_mul_E_cj hik, ← Finset.add_sum_erase (Finset.univ.erase k) _ hik', mul_add]
      ring
    have hBjk : ∀ j ∈ (Finset.univ.erase i).erase k,
        B_mat N j k = T N * (PowerSeries.C (xVar j) * E_cj k j) := by
      intro j hj
      have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
      simp [B_mat, hjk, E_cj_symm j k, mul_assoc]
    rw [hBkk, Finset.sum_congr rfl hBjk, Finset.erase_right_comm, ← Finset.mul_sum]
    have hBik : B_mat N i k = T N * PowerSeries.C (xVar i) * E_cj k i := by
      simp [B_mat, hik, E_cj_symm i k]
    rw [hBik]
    ring

private lemma D_mul_S (N : ℕ) (i k : Fin N) : D N * S_mat N i k = B_mat N i k := by
  have h := congrArg (fun X => (X * B_mat N) i k) (S_mul_A N)
  rw [Matrix.mul_assoc, A_mul_B, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul] at h
  simpa [Matrix.smul_apply, smul_eq_mul] using h

private lemma e_one_eq_sum (N : ℕ) : e N 1 = ∑ u : Fin N, xVar u := by
  unfold e
  rw [MvPolynomial.esymm, Finset.powersetCard_one, Finset.sum_map]
  simp [xVar]

private noncomputable def S_eq (N : ℕ) (c : Fin N) : R N :=
  2 * e N 2 - 2 * e N 1 * xVar c + 2 * xVar c ^ 2

private noncomputable def S_ne (N : ℕ) (c₁ c₂ : Fin N) : R N :=
  2 * e N 2 - e N 1 * (xVar c₁ + xVar c₂) + xVar c₁ ^ 2 + xVar c₂ ^ 2 + xVar c₁ * xVar c₂

private noncomputable def W (N : ℕ) (c₁ c₂ : Fin N) : R N :=
  if c₁ = c₂ then S_eq N c₁ ^ 2 else S_ne N c₁ c₂ ^ 2

private lemma S3_eq (N : ℕ) (c₁ c₂ : Fin N) :
    (∑ u : Fin N, ∑ v : Fin N, if u ≠ c₁ ∧ u ≠ v ∧ v ≠ c₂ then xVar u * xVar v else 0) =
      if c₁ = c₂ then S_eq N c₁ else S_ne N c₁ c₂ := by
  have hsplit : ∀ u v : Fin N,
      (if u ≠ c₁ ∧ u ≠ v ∧ v ≠ c₂ then xVar u * xVar v else (0 : R N)) =
        (if u ≠ c₁ then xVar u else 0) * (if v ≠ c₂ then xVar v else 0) -
          (if u = v ∧ u ≠ c₁ ∧ v ≠ c₂ then xVar u * xVar v else 0) := by
    intro u v
    by_cases h1 : u = c₁ <;> by_cases h2 : u = v <;> by_cases h3 : v = c₂ <;> simp [h1, h2, h3]
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul_sum]
  have hne : ∀ c : Fin N, (∑ u : Fin N, if u ≠ c then xVar u else (0 : R N)) = e N 1 - xVar c := by
    intro c
    rw [e_one_eq_sum]
    conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)]
    conv_lhs => rw [← Finset.add_sum_erase Finset.univ (fun u => if u ≠ c then xVar u else 0) (Finset.mem_univ c)]
    have h1 : ∀ u ∈ Finset.univ.erase c, (if u ≠ c then xVar u else (0 : R N)) = xVar u := by
      intro u hu; simp [(Finset.mem_erase.mp hu).1]
    have h0 : (if c ≠ c then xVar c else (0 : R N)) = 0 := by simp
    rw [h0, zero_add, Finset.sum_congr rfl h1]
    ring
  rw [hne c₁, hne c₂]
  have hdiag : (∑ u : Fin N, ∑ v : Fin N, if u = v ∧ u ≠ c₁ ∧ v ≠ c₂ then xVar u * xVar v else (0 : R N)) =
      ∑ u : Fin N, if u ≠ c₁ ∧ u ≠ c₂ then xVar u ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    have hsingle : ∀ v : Fin N,
        (if u = v ∧ u ≠ c₁ ∧ v ≠ c₂ then xVar u * xVar v else (0 : R N)) =
          if v = u then (if u ≠ c₁ ∧ u ≠ c₂ then xVar u ^ 2 else 0) else 0 := by
      intro v
      by_cases h : v = u
      · subst h; simp [sq]
      · simp [h, Ne.symm h]
    simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hdiag]
  have hps2 : ps N 2 = ∑ u : Fin N, xVar u ^ 2 := by rw [ps, MvPolynomial.psum]
  by_cases hc : c₁ = c₂
  · subst hc
    simp only [↓reduceIte, and_self]
    have hsum : (∑ u : Fin N, if u ≠ c₁ then xVar u ^ 2 else (0 : R N)) = ps N 2 - xVar c₁ ^ 2 := by
      have h0 : (∑ u : Fin N, if u ≠ c₁ then xVar u ^ 2 else (0 : R N)) =
          ∑ u ∈ Finset.univ.erase c₁, xVar u ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₁), if_neg (not_not.mpr rfl),
          zero_add]
        exact Finset.sum_congr rfl fun u hu => if_pos (Finset.mem_erase.mp hu).1
      rw [h0, hps2]
      conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₁)]
      ring
    rw [hsum, ps_two, S_eq]
    ring
  · simp only [hc, ↓reduceIte]
    have hsum : (∑ u : Fin N, if u ≠ c₁ ∧ u ≠ c₂ then xVar u ^ 2 else (0 : R N)) =
        ps N 2 - xVar c₁ ^ 2 - xVar c₂ ^ 2 := by
      have hc2 : c₂ ∈ Finset.univ.erase c₁ := Finset.mem_erase.mpr ⟨Ne.symm hc, Finset.mem_univ c₂⟩
      have h0 : (∑ u : Fin N, if u ≠ c₁ ∧ u ≠ c₂ then xVar u ^ 2 else (0 : R N)) =
          ∑ u ∈ (Finset.univ.erase c₁).erase c₂, xVar u ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₁),
          if_neg (fun h => h.1 rfl), zero_add,
          ← Finset.add_sum_erase (Finset.univ.erase c₁) _ hc2,
          if_neg (fun h => h.2 rfl), zero_add]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hu2 : u ≠ c₂ := (Finset.mem_erase.mp hu).1
        have hu1 : u ≠ c₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
        exact if_pos ⟨hu1, hu2⟩
      rw [h0, hps2]
      conv_rhs =>
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₁),
          ← Finset.add_sum_erase (Finset.univ.erase c₁) _ hc2]
      ring
    rw [hsum, ps_two, S_ne]
    ring

private def vertexEquiv (a : ℕ) (ha : 3 ≤ a) :
    Fin (a + 1) ⊕ Fin 2 ⊕ Fin 2 ≃ Fin (a + 3 + 3 - 1) where
  toFun := Sum.elim (fun i => ⟨i.1, by omega⟩)
    (Sum.elim (fun j => if j = 0 then ⟨a + 2, by omega⟩ else ⟨a + 1, by omega⟩)
      (fun k => if k = 0 then ⟨a + 3, by omega⟩ else ⟨a + 4, by omega⟩))
  invFun := fun v =>
    if h1 : v.1 ≤ a then Sum.inl ⟨v.1, by omega⟩
    else if h2 : v.1 = a + 2 then Sum.inr (Sum.inl 0)
    else if h3 : v.1 = a + 1 then Sum.inr (Sum.inl 1)
    else if h4 : v.1 = a + 3 then Sum.inr (Sum.inr 0)
    else Sum.inr (Sum.inr 1)
  left_inv := fun x => by
    rcases x with i | (j | k)
    · have hi : i.1 ≤ a := Nat.lt_succ_iff.mp i.2
      dsimp only [Sum.elim_inl]
      rw [dif_pos hi]
    · fin_cases j
      · simp [show ¬(a + 2 ≤ a) by omega]
      · simp [show ¬(a + 1 ≤ a) by omega]
    · fin_cases k
      · simp [show ¬(a + 3 ≤ a) by omega]
      · simp [show ¬(a + 4 ≤ a) by omega]
  right_inv := fun v => by
    ext
    dsimp
    split_ifs <;> simp <;> omega

private lemma theta_adj_iff (a : ℕ) (ha : 3 ≤ a) (N : ℕ) (κ : Fin (a + 3 + 3 - 1) → Fin N) :
    (∀ x y, (theta a 3 3).Adj x y → κ x ≠ κ y) ↔
      ((∀ i : Fin a, κ ⟨i.1, by omega⟩ ≠ κ ⟨i.1 + 1, by omega⟩) ∧
        (κ ⟨0, by omega⟩ ≠ κ ⟨a + 2, by omega⟩ ∧
         κ ⟨a + 2, by omega⟩ ≠ κ ⟨a + 1, by omega⟩ ∧
         κ ⟨a + 1, by omega⟩ ≠ κ ⟨a, by omega⟩) ∧
        (κ ⟨0, by omega⟩ ≠ κ ⟨a + 3, by omega⟩ ∧
         κ ⟨a + 3, by omega⟩ ≠ κ ⟨a + 4, by omega⟩ ∧
         κ ⟨a + 4, by omega⟩ ≠ κ ⟨a, by omega⟩)) := by
  constructor
  · intro h
    refine ⟨fun i => h _ _ ⟨by simp [Fin.ext_iff], Or.inl (Or.inl ⟨rfl, by dsimp; omega⟩)⟩,
      ⟨h _ _ ⟨by simp [Fin.ext_iff], Or.inl (Or.inr (Or.inl ⟨rfl, by dsimp⟩))⟩,
       h _ _ ⟨by simp [Fin.ext_iff], Or.inr (Or.inl ⟨by dsimp, by dsimp; omega⟩)⟩,
       h _ _ ⟨by simp [Fin.ext_iff], Or.inr (Or.inl ⟨by dsimp, by dsimp; omega⟩)⟩⟩,
      ⟨h _ _ ⟨by simp [Fin.ext_iff], Or.inl (Or.inr (Or.inr ⟨0, by omega, by simp [pathVertex], by simp [pathVertex]⟩))⟩,
       h _ _ ⟨by simp [Fin.ext_iff], Or.inl (Or.inr (Or.inr ⟨1, by omega, by simp [pathVertex], by simp [pathVertex]⟩))⟩,
       h _ _ ⟨by simp [Fin.ext_iff], Or.inl (Or.inr (Or.inr ⟨2, by omega, by simp [pathVertex], by simp [pathVertex]⟩))⟩⟩⟩
  · rintro ⟨h1, ⟨h20, h21, h22⟩, ⟨h30, h31, h32⟩⟩ x y hxy
    have hrel : ∀ u v : Fin (a + 3 + 3 - 1), thetaRel a 3 3 u.1 v.1 → κ u ≠ κ v := by
      intro u v huv
      rcases huv with ⟨hv, hlt⟩ | ⟨hu, hv⟩ | ⟨k, hk, hu, hv⟩
      · by_cases hua : u.1 < a
        · have := h1 ⟨u.1, hua⟩
          have hv' : (⟨u.1 + 1, by omega⟩ : Fin (a + 3 + 3 - 1)) = v := Fin.ext hv.symm
          simpa [hv'] using this
        · have hu_cases : u.1 = a ∨ u.1 = a + 1 := by omega
          rcases hu_cases with hu_a | hu_a1
          · have hku : κ u = κ ⟨a, by omega⟩ := congrArg κ (Fin.ext (by dsimp; omega))
            have hkv : κ v = κ ⟨a + 1, by omega⟩ := congrArg κ (Fin.ext (by dsimp; omega))
            rw [hku, hkv]
            exact h22.symm
          · have hku : κ u = κ ⟨a + 1, by omega⟩ := congrArg κ (Fin.ext (by dsimp; omega))
            have hkv : κ v = κ ⟨a + 2, by omega⟩ := congrArg κ (Fin.ext (by dsimp; omega))
            rw [hku, hkv]
            exact h21.symm
      · have hku : κ u = κ ⟨0, by omega⟩ := congrArg κ (Fin.ext (by dsimp; omega))
        have hkv : κ v = κ ⟨a + 2, by omega⟩ := congrArg κ (Fin.ext (by dsimp; omega))
        rw [hku, hkv]
        exact h20
      · have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hk_cases with rfl | rfl | rfl
        · simp only [pathVertex] at hu hv
          have hu_val : u.1 = 0 := by simpa using hu
          have hv_val : v.1 = a + 3 := by simp at hv; omega
          have hku : κ u = κ ⟨0, by omega⟩ := congrArg κ (Fin.ext (by dsimp; omega))
          have hkv : κ v = κ ⟨a + 3, by omega⟩ := congrArg κ (Fin.ext (by dsimp; omega))
          rw [hku, hkv]
          exact h30
        · simp only [pathVertex] at hu hv
          have hu_val : u.1 = a + 3 := by simp at hu; omega
          have hv_val : v.1 = a + 4 := by simp at hv; omega
          have hku : κ u = κ ⟨a + 3, by omega⟩ := congrArg κ (Fin.ext (by dsimp; omega))
          have hkv : κ v = κ ⟨a + 4, by omega⟩ := congrArg κ (Fin.ext (by dsimp; omega))
          rw [hku, hkv]
          exact h31
        · simp only [pathVertex] at hu hv
          have hu_val : u.1 = a + 4 := by simp at hu; omega
          have hv_val : v.1 = a := by simpa using hv
          have hku : κ u = κ ⟨a + 4, by omega⟩ := congrArg κ (Fin.ext (by dsimp; omega))
          have hkv : κ v = κ ⟨a, by omega⟩ := congrArg κ (Fin.ext (by dsimp; omega))
          rw [hku, hkv]
          exact h32
    rcases hxy with ⟨_, hxy | hyx⟩
    · exact hrel x y hxy
    · exact (hrel y x hyx).symm

private lemma chain_sum (N m : ℕ) (c₁ c₂ : Fin N) :
    (∑ f ∈ (Finset.univ : Finset (Fin (m + 1) → Fin N)).filter
        (fun f => (∀ i : Fin m, f i.castSucc ≠ f i.succ) ∧ f 0 = c₁ ∧ f (Fin.last m) = c₂),
      ∏ i : Fin (m + 1), xVar (f i)) = xVar c₁ * (M N ^ m) c₂ c₁ := by
  induction m generalizing c₂ with
  | zero =>
    have hfilt : (Finset.univ : Finset (Fin 1 → Fin N)).filter
        (fun f => (∀ i : Fin 0, f i.castSucc ≠ f i.succ) ∧ f 0 = c₁ ∧ f (Fin.last 0) = c₂) =
        if c₁ = c₂ then {fun _ => c₁} else ∅ := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsEmpty.forall_iff, Fin.last_zero]
      split_ifs with h
      · subst h
        simp only [Finset.mem_singleton, funext_iff, Fin.forall_fin_one]
        tauto
      · simp only [Finset.notMem_empty, iff_false]
        rintro ⟨rfl, h2⟩
        exact h h2
    rw [hfilt]
    split_ifs with h
    · subst h; simp
    · simp [Ne.symm h]
  | succ m ih =>
    let e : (Fin (m + 1) → Fin N) × Fin N ≃ (Fin (m + 2) → Fin N) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun f => (Fin.init f, f (Fin.last (m + 1)))
        left_inv := fun ⟨g, y⟩ => Prod.ext (by ext i; simp) (by simp)
        right_inv := fun f => Fin.snoc_init_self f }
    have hsum :
        (∑ f ∈ (Finset.univ : Finset (Fin (m + 2) → Fin N)).filter
            (fun f => (∀ i : Fin (m + 1), f i.castSucc ≠ f i.succ) ∧
              f 0 = c₁ ∧ f (Fin.last (m + 1)) = c₂),
          ∏ i : Fin (m + 2), xVar (f i)) =
        ∑ p ∈ (Finset.univ : Finset ((Fin (m + 1) → Fin N) × Fin N)).filter
            (fun p => (∀ i : Fin m, p.1 i.castSucc ≠ p.1 i.succ) ∧
              p.1 0 = c₁ ∧ p.1 (Fin.last m) ≠ p.2 ∧ p.2 = c₂),
          (∏ i : Fin (m + 1), xVar (p.1 i)) * xVar p.2 := by
      refine Finset.sum_nbij' e.symm e ?_ ?_ (fun _ _ => e.right_inv _) (fun _ _ => e.left_inv _) ?_
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
        rcases hf with ⟨hadj, h0, hlast⟩
        refine ⟨fun i => hadj i.castSucc, ?_, ?_, hlast⟩
        · simpa [e, Fin.init] using h0
        · simpa [e, Fin.init, Fin.last] using hadj (Fin.last m)
      · intro ⟨g, y⟩ hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        rcases hg with ⟨hadj, h0, hne, hy⟩
        have he : e (g, y) = Fin.snoc g y := rfl
        simp_rw [he]
        refine ⟨fun i => ?_, ?_, ?_⟩
        · refine Fin.lastCases ?_ (fun j => ?_) i
          · rw [Fin.snoc_castSucc, show (Fin.last m).succ = Fin.last (m + 1) from rfl, Fin.snoc_last]
            exact hne
          · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
            exact hadj j
        · rw [show (0 : Fin (m + 2)) = Fin.castSucc (0 : Fin (m + 1)) from rfl, Fin.snoc_castSucc]
          exact h0
        · rw [Fin.snoc_last]
          exact hy
      · intro f _
        rw [Fin.prod_univ_castSucc]
        simp [e, Fin.init]
    rw [hsum]
    have hdecomp :
        (Finset.univ : Finset ((Fin (m + 1) → Fin N) × Fin N)).filter
            (fun p => (∀ i : Fin m, p.1 i.castSucc ≠ p.1 i.succ) ∧
              p.1 0 = c₁ ∧ p.1 (Fin.last m) ≠ p.2 ∧ p.2 = c₂) =
          ((Finset.univ : Finset (Fin (m + 1) → Fin N)).filter
            (fun g => (∀ i : Fin m, g i.castSucc ≠ g i.succ) ∧ g 0 = c₁ ∧ g (Fin.last m) ≠ c₂)) ×ˢ
            {c₂} := by
      ext ⟨g, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton]
      constructor
      · rintro ⟨a1, a2, a3, rfl⟩; exact ⟨⟨a1, a2, a3⟩, rfl⟩
      · rintro ⟨⟨a1, a2, a3⟩, rfl⟩; exact ⟨a1, a2, a3, rfl⟩
    rw [hdecomp, Finset.sum_product]
    simp_rw [Finset.sum_singleton]
    have hsplit :
        (∑ g ∈ (Finset.univ : Finset (Fin (m + 1) → Fin N)).filter
            (fun g => (∀ i : Fin m, g i.castSucc ≠ g i.succ) ∧ g 0 = c₁ ∧ g (Fin.last m) ≠ c₂),
          (∏ i : Fin (m + 1), xVar (g i)) * xVar c₂) =
        ∑ y : Fin N, if y ≠ c₂ then
          (∑ g ∈ (Finset.univ : Finset (Fin (m + 1) → Fin N)).filter
              (fun g => (∀ i : Fin m, g i.castSucc ≠ g i.succ) ∧ g 0 = c₁ ∧ g (Fin.last m) = y),
            ∏ i : Fin (m + 1), xVar (g i)) * xVar c₂
        else 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Fin (m + 1) → Fin N)).filter
          (fun g => (∀ i : Fin m, g i.castSucc ≠ g i.succ) ∧ g 0 = c₁ ∧ g (Fin.last m) ≠ c₂))
        (t := (Finset.univ : Finset (Fin N))) (g := fun g => g (Fin.last m))
        (f := fun g => (∏ i : Fin (m + 1), xVar (g i)) * xVar c₂)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y = c₂
      · subst hy
        rw [if_neg (not_not.mpr rfl)]
        refine Finset.sum_eq_zero fun g hg => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
        exact absurd hg.2 hg.1.2.2
      · rw [if_pos hy, Finset.sum_mul, Finset.filter_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨a1, a2, _⟩, rfl⟩; exact ⟨a1, a2, rfl⟩
        · rintro ⟨a1, a2, rfl⟩; exact ⟨⟨a1, a2, hy⟩, rfl⟩
    rw [hsplit]
    simp_rw [ih, pow_succ', Matrix.mul_apply, M, Matrix.of_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y = c₂
    · subst hy; simp
    · have hne : c₂ ≠ y := Ne.symm hy
      simp [hy, hne]
      ring

private lemma chromSymm_theta (N a : ℕ) (ha : 3 ≤ a) :
    chromSymm (theta a 3 3) N =
      ∑ c₁ : Fin N, ∑ c₂ : Fin N, xVar c₁ * (M N ^ a) c₂ c₁ * W N c₁ c₂ := by
  classical
  let eκ : (Fin (a + 3 + 3 - 1) → Fin N) ≃
      (Fin (a + 1) → Fin N) × (Fin 2 → Fin N) × (Fin 2 → Fin N) :=
    { toFun := fun κ =>
        (fun i => κ (vertexEquiv a ha (Sum.inl i)),
         fun j => κ (vertexEquiv a ha (Sum.inr (Sum.inl j))),
         fun k => κ (vertexEquiv a ha (Sum.inr (Sum.inr k))))
      invFun := fun p v => match (vertexEquiv a ha).symm v with
        | Sum.inl i => p.1 i
        | Sum.inr (Sum.inl j) => p.2.1 j
        | Sum.inr (Sum.inr k) => p.2.2 k
      left_inv := fun κ => by
        funext v
        have hv := (vertexEquiv a ha).apply_symm_apply v
        rcases h : (vertexEquiv a ha).symm v with i | (j | k)
        · rw [h] at hv
          dsimp
          rw [h]
          exact congrArg κ hv
        · rw [h] at hv
          dsimp
          rw [h]
          exact congrArg κ hv
        · rw [h] at hv
          dsimp
          rw [h]
          exact congrArg κ hv
      right_inv := fun ⟨f, g, h⟩ => by
        refine Prod.ext (funext fun x => ?_) (Prod.ext (funext fun x => ?_) (funext fun x => ?_))
        · dsimp only
          rw [(vertexEquiv a ha).symm_apply_apply (Sum.inl x)]
        · dsimp only
          rw [(vertexEquiv a ha).symm_apply_apply (Sum.inr (Sum.inl x))]
        · dsimp only
          rw [(vertexEquiv a ha).symm_apply_apply (Sum.inr (Sum.inr x))] }
  calc chromSymm (theta a 3 3) N
      = ∑ κ : Fin (a + 3 + 3 - 1) → Fin N,
          if ∀ x y, (theta a 3 3).Adj x y → κ x ≠ κ y then
            ∏ v : Fin (a + 3 + 3 - 1), MvPolynomial.X (κ v)
          else 0 := by rw [chromSymm, Finset.sum_filter]; convert rfl
    _ = ∑ p : (Fin (a + 1) → Fin N) × (Fin 2 → Fin N) × (Fin 2 → Fin N),
          if ∀ x y, (theta a 3 3).Adj x y → eκ.symm p x ≠ eκ.symm p y then
            ∏ v : Fin (a + 3 + 3 - 1), MvPolynomial.X (eκ.symm p v)
          else 0 := by rw [← Equiv.sum_comp eκ.symm]
    _ = ∑ f ∈ (Finset.univ : Finset (Fin (a + 1) → Fin N)).filter
            (fun f => ∀ i : Fin a, f i.castSucc ≠ f i.succ),
          (∏ i : Fin (a + 1), xVar (f i)) *
            ((∑ g : Fin 2 → Fin N, if g 0 ≠ f 0 ∧ g 0 ≠ g 1 ∧ g 1 ≠ f ⟨a, Nat.lt_succ_self a⟩
                then xVar (g 0) * xVar (g 1) else 0) *
             (∑ h : Fin 2 → Fin N, if h 0 ≠ f 0 ∧ h 0 ≠ h 1 ∧ h 1 ≠ f ⟨a, Nat.lt_succ_self a⟩
                then xVar (h 0) * xVar (h 1) else 0)) := by
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Fintype.sum_prod_type]
        have hterm : ∀ g h : Fin 2 → Fin N,
            (if ∀ x y, (theta a 3 3).Adj x y → eκ.symm (f, g, h) x ≠ eκ.symm (f, g, h) y then
                ∏ v : Fin (a + 3 + 3 - 1), MvPolynomial.X (eκ.symm (f, g, h) v)
              else 0) =
            if ∀ i : Fin a, f i.castSucc ≠ f i.succ then
              (∏ i : Fin (a + 1), xVar (f i)) *
                ((if g 0 ≠ f 0 ∧ g 0 ≠ g 1 ∧ g 1 ≠ f ⟨a, Nat.lt_succ_self a⟩ then xVar (g 0) * xVar (g 1) else 0) *
                 (if h 0 ≠ f 0 ∧ h 0 ≠ h 1 ∧ h 1 ≠ f ⟨a, Nat.lt_succ_self a⟩ then xVar (h 0) * xVar (h 1) else 0))
            else 0 := by
          intro g h
          have hf := eκ.right_inv (f, g, h)
          have h1 : ∀ i, eκ.symm (f, g, h) (vertexEquiv a ha (Sum.inl i)) = f i :=
            fun i => congrFun (congrArg Prod.fst hf) i
          have h2 : ∀ j, eκ.symm (f, g, h) (vertexEquiv a ha (Sum.inr (Sum.inl j))) = g j :=
            fun j => congrFun (congrArg (Prod.fst ∘ Prod.snd) hf) j
          have h3 : ∀ k, eκ.symm (f, g, h) (vertexEquiv a ha (Sum.inr (Sum.inr k))) = h k :=
            fun k => congrFun (congrArg (Prod.snd ∘ Prod.snd) hf) k
          have h_0 : eκ.symm (f, g, h) ⟨0, by omega⟩ = f 0 := h1 0
          have h_a : eκ.symm (f, g, h) ⟨a, by omega⟩ = f ⟨a, Nat.lt_succ_self a⟩ := h1 ⟨a, Nat.lt_succ_self a⟩
          have h_i : ∀ i : Fin a, eκ.symm (f, g, h) ⟨i.1, by omega⟩ = f i.castSucc := fun i => h1 i.castSucc
          have h_is : ∀ i : Fin a, eκ.symm (f, g, h) ⟨i.1 + 1, by omega⟩ = f i.succ := fun i => h1 i.succ
          have h_20 : eκ.symm (f, g, h) ⟨a + 2, by omega⟩ = g 0 := h2 0
          have h_21 : eκ.symm (f, g, h) ⟨a + 1, by omega⟩ = g 1 := h2 1
          have h_30 : eκ.symm (f, g, h) ⟨a + 3, by omega⟩ = h 0 := h3 0
          have h_31 : eκ.symm (f, g, h) ⟨a + 4, by omega⟩ = h 1 := h3 1
          have hcond : (∀ x y, (theta a 3 3).Adj x y → eκ.symm (f, g, h) x ≠ eκ.symm (f, g, h) y) ↔
              ((∀ i : Fin a, f i.castSucc ≠ f i.succ) ∧
                (g 0 ≠ f 0 ∧ g 0 ≠ g 1 ∧ g 1 ≠ f ⟨a, Nat.lt_succ_self a⟩) ∧
                (h 0 ≠ f 0 ∧ h 0 ≠ h 1 ∧ h 1 ≠ f ⟨a, Nat.lt_succ_self a⟩)) := by
            rw [theta_adj_iff a ha N, h_20, h_21, h_30, h_31, h_0, h_a]
            simp_rw [h_i, h_is, ne_comm (a := f 0) (b := g 0), ne_comm (a := f 0) (b := h 0)]
          have hprod : (∏ v : Fin (a + 3 + 3 - 1), MvPolynomial.X (eκ.symm (f, g, h) v)) =
              (∏ i : Fin (a + 1), xVar (f i)) * ((xVar (g 0) * xVar (g 1)) * (xVar (h 0) * xVar (h 1))) := by
            rw [← Equiv.prod_comp (vertexEquiv a ha), Fintype.prod_sum_type, Fintype.prod_sum_type,
              Fin.prod_univ_two, Fin.prod_univ_two]
            simp_rw [xVar, h1, h2, h3]
          by_cases c1 : ∀ i : Fin a, f i.castSucc ≠ f i.succ <;>
            by_cases c2 : g 0 ≠ f 0 ∧ g 0 ≠ g 1 ∧ g 1 ≠ f ⟨a, Nat.lt_succ_self a⟩ <;>
            by_cases c3 : h 0 ≠ f 0 ∧ h 0 ≠ h 1 ∧ h 1 ≠ f ⟨a, Nat.lt_succ_self a⟩
          · rw [if_pos (hcond.mpr ⟨c1, c2, c3⟩), if_pos c1, if_pos c2, if_pos c3, hprod, mul_assoc]
          · rw [if_neg (mt hcond.mp (fun hx => c3 hx.2.2)), if_pos c1, if_pos c2, if_neg c3, mul_zero, mul_zero]
          · rw [if_neg (mt hcond.mp (fun hx => c2 hx.2.1)), if_pos c1, if_neg c2, zero_mul, mul_zero]
          · rw [if_neg (mt hcond.mp (fun hx => c2 hx.2.1)), if_pos c1, if_neg c2, zero_mul, mul_zero]
          · rw [if_neg (mt hcond.mp (fun hx => c1 hx.1)), if_neg c1]
          · rw [if_neg (mt hcond.mp (fun hx => c1 hx.1)), if_neg c1]
          · rw [if_neg (mt hcond.mp (fun hx => c1 hx.1)), if_neg c1]
          · rw [if_neg (mt hcond.mp (fun hx => c1 hx.1)), if_neg c1]
        simp_rw [hterm]
        split_ifs with hf
        · simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        · simp
    _ = ∑ f ∈ (Finset.univ : Finset (Fin (a + 1) → Fin N)).filter
            (fun f => ∀ i : Fin a, f i.castSucc ≠ f i.succ),
          (∏ i : Fin (a + 1), xVar (f i)) * W N (f 0) (f ⟨a, Nat.lt_succ_self a⟩) := by
        have hS3_fin2 : ∀ c₁ c₂ : Fin N,
            (∑ g : Fin 2 → Fin N, if g 0 ≠ c₁ ∧ g 0 ≠ g 1 ∧ g 1 ≠ c₂ then xVar (g 0) * xVar (g 1) else 0) =
              if c₁ = c₂ then S_eq N c₁ else S_ne N c₁ c₂ := by
          intro c₁ c₂
          let ep : Fin N × Fin N ≃ (Fin 2 → Fin N) :=
            { toFun := fun p => ![p.1, p.2]
              invFun := fun g => (g 0, g 1)
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun g => by funext i; fin_cases i <;> rfl }
          rw [← Equiv.sum_comp ep, Fintype.sum_prod_type]
          simpa [ep] using S3_eq N c₁ c₂
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [hS3_fin2, W]
        split_ifs <;> rw [sq]
    _ = ∑ c₁ : Fin N, ∑ c₂ : Fin N,
          (∑ f ∈ ((Finset.univ : Finset (Fin (a + 1) → Fin N)).filter
              (fun f => ∀ i : Fin a, f i.castSucc ≠ f i.succ)).filter
                (fun f => (f 0, f (Fin.last a)) = (c₁, c₂)),
            (∏ i : Fin (a + 1), xVar (f i)) * W N (f 0) (f ⟨a, Nat.lt_succ_self a⟩)) := by
        have hfib := (Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (Fin (a + 1) → Fin N)).filter
            (fun f => ∀ i : Fin a, f i.castSucc ≠ f i.succ))
          (t := (Finset.univ : Finset (Fin N × Fin N)))
          (g := fun f => (f 0, f (Fin.last a)))
          (f := fun f => (∏ i : Fin (a + 1), xVar (f i)) * W N (f 0) (f ⟨a, Nat.lt_succ_self a⟩))
          (fun _ _ => Finset.mem_univ _)).symm
        rw [Fintype.sum_prod_type] at hfib
        exact hfib
    _ = ∑ c₁ : Fin N, ∑ c₂ : Fin N, xVar c₁ * (M N ^ a) c₂ c₁ * W N c₁ c₂ := by
        refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
        have h_eq :
            (∑ f ∈ ((Finset.univ : Finset (Fin (a + 1) → Fin N)).filter
                (fun f => ∀ i : Fin a, f i.castSucc ≠ f i.succ)).filter
                  (fun f => (f 0, f (Fin.last a)) = (c₁, c₂)),
              (∏ i : Fin (a + 1), xVar (f i)) * W N (f 0) (f ⟨a, Nat.lt_succ_self a⟩)) =
            (∑ f ∈ (Finset.univ : Finset (Fin (a + 1) → Fin N)).filter
                (fun f => (∀ i : Fin a, f i.castSucc ≠ f i.succ) ∧ f 0 = c₁ ∧ f (Fin.last a) = c₂),
              ∏ i : Fin (a + 1), xVar (f i)) * W N c₁ c₂ := by
          rw [Finset.sum_mul, Finset.filter_filter]
          refine Finset.sum_congr (by ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]) fun f hf => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
          have hlast : (⟨a, Nat.lt_succ_self a⟩ : Fin (a + 1)) = Fin.last a := rfl
          rw [hlast, hf.2.1, hf.2.2]
        rw [h_eq, chain_sum]

private noncomputable def L (N : ℕ) : PowerSeries (R N) :=
  T N ^ 5 * ∑ c₁ : Fin N, ∑ c₂ : Fin N, PowerSeries.C (xVar c₁ * W N c₁ c₂) * S_mat N c₂ c₁

private lemma coeff_L (N a : ℕ) (ha : 3 ≤ a) :
    PowerSeries.coeff (a + 5) (L N) = chromSymm (theta a 3 3) N := by
  rw [L, coeff_T_pow_mul 5 a, map_sum]
  simp_rw [map_sum, PowerSeries.coeff_C_mul, S_mat, Matrix.of_apply, PowerSeries.coeff_mk]
  rw [chromSymm_theta N a ha]
  refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
  rw [mul_assoc, mul_comm (W N c₁ c₂), ← mul_assoc]

private lemma seq_sq_expand {A : Type*} [CommRing A] (e1 e2 x : A) :
    x * (2 * e2 - 2 * e1 * x + 2 * x ^ 2) ^ 2 =
      4 * e2 ^ 2 * x ^ 1 - 8 * e1 * e2 * x ^ 2 + (4 * e1 ^ 2 + 8 * e2) * x ^ 3 -
        8 * e1 * x ^ 4 + 4 * x ^ 5 := by ring

private lemma sne_sq_expand {A : Type*} [CommRing A] (e1 e2 x y : A) :
    x * y * (2 * e2 - e1 * (x + y) + x ^ 2 + y ^ 2 + x * y) ^ 2 =
      4 * e2 ^ 2 * (x ^ 1 * y ^ 1) - 4 * e1 * e2 * (x ^ 1 * y ^ 2) -
        4 * e1 * e2 * (x ^ 2 * y ^ 1) + (4 * e2 + e1 ^ 2) * (x ^ 1 * y ^ 3) +
        (4 * e2 + e1 ^ 2) * (x ^ 3 * y ^ 1) - 2 * e1 * (x ^ 1 * y ^ 4) -
        2 * e1 * (x ^ 4 * y ^ 1) + x ^ 1 * y ^ 5 + x ^ 5 * y ^ 1 +
        (4 * e2 + 2 * e1 ^ 2) * (x ^ 2 * y ^ 2) - 4 * e1 * (x ^ 2 * y ^ 3) -
        4 * e1 * (x ^ 3 * y ^ 2) + 2 * (x ^ 2 * y ^ 4) + 2 * (x ^ 4 * y ^ 2) +
        3 * (x ^ 3 * y ^ 3) := by ring

private lemma diag_dist {A : Type*} [CommRing A] (c1 c2 c3 c4 c5 E1 E2 : A) :
    (c1 - c2 + c3 - c4 + c5) * (E1 - E2) =
      (c1 * E1 - c2 * E1 + c3 * E1 - c4 * E1 + c5 * E1) -
      (c1 * E2 - c2 * E2 + c3 * E2 - c4 * E2 + c5 * E2) := by ring

private lemma hoff_combine {A : Type*} [CommRing A]
    (e1 e2 q11 q21 q31 q41 q51 q22 q32 q42 q33 : A) :
    4 * e2 ^ 2 * q11 - 4 * e1 * e2 * q21 - 4 * e1 * e2 * q21 + (4 * e2 + e1 ^ 2) * q31 +
      (4 * e2 + e1 ^ 2) * q31 - 2 * e1 * q41 - 2 * e1 * q41 + q51 + q51 +
      (4 * e2 + 2 * e1 ^ 2) * q22 - 4 * e1 * q32 - 4 * e1 * q32 + 2 * q42 + 2 * q42 + 3 * q33 =
    4 * e2 ^ 2 * q11 - 8 * e1 * e2 * q21 + (8 * e2 + 2 * e1 ^ 2) * q31 -
      4 * e1 * q41 + 2 * q51 + (4 * e2 + 2 * e1 ^ 2) * q22 - 8 * e1 * q32 + 4 * q42 + 3 * q33 := by
  ring

private lemma d_mul_l_factor {A : Type*} [CommRing A]
    (t e1 e2 P1 P2 P3 P4 P5 Q11 Q21 Q31 Q41 Q51 Q22 Q32 Q42 Q33 : A) :
    t ^ 5 * ((4 * e2 ^ 2 * P1 - 8 * e1 * e2 * P2 + (4 * e1 ^ 2 + 8 * e2) * P3 - 8 * e1 * P4 + 4 * P5) -
      t * (4 * e2 ^ 2 * Q11 - 8 * e1 * e2 * Q21 + (4 * e1 ^ 2 + 8 * e2) * Q31 - 8 * e1 * Q41 + 4 * Q51) +
      t * (4 * e2 ^ 2 * Q11 - 8 * e1 * e2 * Q21 + (8 * e2 + 2 * e1 ^ 2) * Q31 - 4 * e1 * Q41 + 2 * Q51 +
        (4 * e2 + 2 * e1 ^ 2) * Q22 - 8 * e1 * Q32 + 4 * Q42 + 3 * Q33)) =
    (4 * e2 ^ 2 * (t ^ 5 * P1) - 8 * e1 * e2 * (t ^ 4 * (t * P2)) +
      (4 * e1 ^ 2 + 8 * e2) * (t ^ 3 * (t ^ 2 * P3)) - 8 * e1 * (t ^ 2 * (t ^ 3 * P4)) + 4 * (t * (t ^ 4 * P5))) -
    (4 * e2 ^ 2 * (t ^ 4 * (t ^ 2 * Q11)) - 8 * e1 * e2 * (t ^ 3 * (t ^ 3 * Q21)) +
      (4 * e1 ^ 2 + 8 * e2) * (t ^ 2 * (t ^ 4 * Q31)) - 8 * e1 * (t * (t ^ 5 * Q41)) + 4 * (t ^ 6 * Q51)) +
    (4 * e2 ^ 2 * (t ^ 4 * (t ^ 2 * Q11)) - 8 * e1 * e2 * (t ^ 3 * (t ^ 3 * Q21)) +
      (8 * e2 + 2 * e1 ^ 2) * (t ^ 2 * (t ^ 4 * Q31)) - 4 * e1 * (t * (t ^ 5 * Q41)) + 2 * (t ^ 6 * Q51) +
      (4 * e2 + 2 * e1 ^ 2) * (t ^ 2 * (t ^ 4 * Q22)) - 8 * e1 * (t * (t ^ 5 * Q32)) + 4 * (t ^ 6 * Q42) + 3 * (t ^ 6 * Q33)) := by
  ring

private lemma step_P {A : Type*} [CommRing A] (k : ℕ) (t c e p0 p1 : A)
    (h : p0 + t * p1 = c * e) :
    t ^ (k + 1) * p1 = c * t ^ k * e - t ^ k * p0 := by
  have h1 := congrArg (t ^ k * ·) h
  rw [pow_succ']
  linear_combination h1

private lemma step_Q {A : Type*} [CommRing A] (a b : ℕ) (t c ps prs q0 q1 : A)
    (h : q0 + t * q1 = c * ps - prs) :
    t ^ (a + 1 + b + 1) * q1 =
      c * t ^ (a + 1) * (t ^ b * ps) - t * (t ^ (a + b) * prs) - t ^ (a + 1 + b) * q0 := by
  have h1 := congrArg (t ^ (a + 1 + b) * ·) h
  have hp1 : t ^ (a + 1 + b + 1) = t ^ (a + 1 + b) * t := pow_succ _ _
  have hp2 : t ^ (a + 1 + b) = t ^ (a + 1) * t ^ b := pow_add _ _ _
  have hp3 : t ^ (a + 1 + b) = t * t ^ (a + b) := by
    rw [Nat.add_right_comm a 1 b, Nat.add_comm (a + b) 1, pow_add, pow_one]
  rw [hp1, mul_assoc]
  have h1' : t ^ (a + 1 + b) * q0 + t ^ (a + 1 + b) * (t * q1) =
      c * t ^ (a + 1) * (t ^ b * ps) - t * (t ^ (a + b) * prs) := by
    calc t ^ (a + 1 + b) * q0 + t ^ (a + 1 + b) * (t * q1)
        = t ^ (a + 1 + b) * (q0 + t * q1) := by ring
      _ = t ^ (a + 1 + b) * (c * ps - prs) := h1
      _ = c * (t ^ (a + 1) * t ^ b) * ps - (t * t ^ (a + b)) * prs := by
          rw [← hp2, ← hp3]; ring
      _ = c * t ^ (a + 1) * (t ^ b * ps) - t * (t ^ (a + b) * prs) := by ring
  linear_combination h1'

private lemma comm2_aux {A : Type*} [CommRing A] (a b c t d : A) :
    a * b * (t * c * d) = t * (a * c * b * d) := by ring

private lemma D_mul_L (N : ℕ) : D N * L N = N_t N := by
  have h1 : D N * L N = T N ^ 5 * ∑ c₁ : Fin N, ∑ c₂ : Fin N,
      PowerSeries.C (xVar c₁ * W N c₁ c₂) * B_mat N c₂ c₁ := by
    rw [L, mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₂ _ => ?_
    rw [mul_left_comm, D_mul_S]
  have hsplit : ∀ c₁ : Fin N,
      (∑ c₂ : Fin N, PowerSeries.C (xVar c₁ * W N c₁ c₂) * B_mat N c₂ c₁) =
        PowerSeries.C (xVar c₁ * S_eq N c₁ ^ 2) *
            (E_c c₁ - T N * ∑ j ∈ Finset.univ.erase c₁, PowerSeries.C (xVar j) * E_cj c₁ j) +
          T N * ∑ c₂ ∈ Finset.univ.erase c₁,
            PowerSeries.C (xVar c₁ * xVar c₂ * S_ne N c₁ c₂ ^ 2) * E_cj c₂ c₁ := by
    intro c₁
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₁)]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp only [W, B_mat, Matrix.of_apply, ↓reduceIte]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c₂ hc₂ => ?_
      have hne : c₂ ≠ c₁ := (Finset.mem_erase.mp hc₂).1
      simp only [W, B_mat, Matrix.of_apply, hne, hne.symm, ↓reduceIte, map_mul]
      exact comm2_aux _ _ _ _ _
  rw [Finset.sum_congr rfl fun c₁ _ => hsplit c₁, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  have hdiag :
      (∑ c₁ : Fin N, PowerSeries.C (xVar c₁ * S_eq N c₁ ^ 2) *
          (E_c c₁ - T N * ∑ j ∈ Finset.univ.erase c₁, PowerSeries.C (xVar j) * E_cj c₁ j)) =
      (4 * PowerSeries.C (e N 2) ^ 2 * P N 1 -
        8 * PowerSeries.C (e N 1) * PowerSeries.C (e N 2) * P N 2 +
        (4 * PowerSeries.C (e N 1) ^ 2 + 8 * PowerSeries.C (e N 2)) * P N 3 -
        8 * PowerSeries.C (e N 1) * P N 4 + 4 * P N 5) -
      T N * (4 * PowerSeries.C (e N 2) ^ 2 * Q N 1 1 -
        8 * PowerSeries.C (e N 1) * PowerSeries.C (e N 2) * Q N 2 1 +
        (4 * PowerSeries.C (e N 1) ^ 2 + 8 * PowerSeries.C (e N 2)) * Q N 3 1 -
        8 * PowerSeries.C (e N 1) * Q N 4 1 + 4 * Q N 5 1) := by
    have hpoly : ∀ c₁ : Fin N,
        PowerSeries.C (xVar c₁ * S_eq N c₁ ^ 2) =
          4 * PowerSeries.C (e N 2) ^ 2 * PowerSeries.C (xVar c₁ ^ 1) -
            8 * PowerSeries.C (e N 1) * PowerSeries.C (e N 2) * PowerSeries.C (xVar c₁ ^ 2) +
            (4 * PowerSeries.C (e N 1) ^ 2 + 8 * PowerSeries.C (e N 2)) * PowerSeries.C (xVar c₁ ^ 3) -
            8 * PowerSeries.C (e N 1) * PowerSeries.C (xVar c₁ ^ 4) +
            4 * PowerSeries.C (xVar c₁ ^ 5) := by
      intro c₁
      rw [S_eq, seq_sq_expand]
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    have hsum1 : ∀ r : ℕ,
        (∑ c₁ : Fin N, PowerSeries.C (xVar c₁ ^ r) * E_c c₁) = P N r := fun _ => rfl
    have hsum2 : ∀ r : ℕ,
        (∑ c₁ : Fin N, PowerSeries.C (xVar c₁ ^ r) *
          ∑ j ∈ Finset.univ.erase c₁, PowerSeries.C (xVar j) * E_cj c₁ j) = Q N r 1 := by
      intro r
      rw [Q]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_one, map_mul, mul_assoc]
    have hterm1 : ∀ c₁ : Fin N,
        PowerSeries.C (xVar c₁ * S_eq N c₁ ^ 2) * E_c c₁ =
          4 * PowerSeries.C (e N 2) ^ 2 * (PowerSeries.C (xVar c₁ ^ 1) * E_c c₁) -
            8 * PowerSeries.C (e N 1) * PowerSeries.C (e N 2) * (PowerSeries.C (xVar c₁ ^ 2) * E_c c₁) +
            (4 * PowerSeries.C (e N 1) ^ 2 + 8 * PowerSeries.C (e N 2)) * (PowerSeries.C (xVar c₁ ^ 3) * E_c c₁) -
            8 * PowerSeries.C (e N 1) * (PowerSeries.C (xVar c₁ ^ 4) * E_c c₁) +
            4 * (PowerSeries.C (xVar c₁ ^ 5) * E_c c₁) := by
      intro c₁
      rw [hpoly c₁]
      simp only [sub_mul, add_mul, mul_assoc]
    have hterm2 : ∀ c₁ : Fin N,
        PowerSeries.C (xVar c₁ * S_eq N c₁ ^ 2) *
            ∑ j ∈ Finset.univ.erase c₁, PowerSeries.C (xVar j) * E_cj c₁ j =
          4 * PowerSeries.C (e N 2) ^ 2 *
              (PowerSeries.C (xVar c₁ ^ 1) * ∑ j ∈ Finset.univ.erase c₁, PowerSeries.C (xVar j) * E_cj c₁ j) -
            8 * PowerSeries.C (e N 1) * PowerSeries.C (e N 2) *
              (PowerSeries.C (xVar c₁ ^ 2) * ∑ j ∈ Finset.univ.erase c₁, PowerSeries.C (xVar j) * E_cj c₁ j) +
            (4 * PowerSeries.C (e N 1) ^ 2 + 8 * PowerSeries.C (e N 2)) *
              (PowerSeries.C (xVar c₁ ^ 3) * ∑ j ∈ Finset.univ.erase c₁, PowerSeries.C (xVar j) * E_cj c₁ j) -
            8 * PowerSeries.C (e N 1) *
              (PowerSeries.C (xVar c₁ ^ 4) * ∑ j ∈ Finset.univ.erase c₁, PowerSeries.C (xVar j) * E_cj c₁ j) +
            4 * (PowerSeries.C (xVar c₁ ^ 5) * ∑ j ∈ Finset.univ.erase c₁, PowerSeries.C (xVar j) * E_cj c₁ j) := by
      intro c₁
      rw [hpoly c₁]
      simp only [sub_mul, add_mul, mul_assoc]
    simp_rw [mul_sub, mul_left_comm _ (T N)]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp_rw [hterm1, hterm2]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp_rw [hsum1, hsum2]
  have hoff :
      (∑ c₁ : Fin N, ∑ c₂ ∈ Finset.univ.erase c₁,
          PowerSeries.C (xVar c₁ * xVar c₂ * S_ne N c₁ c₂ ^ 2) * E_cj c₂ c₁) =
      4 * PowerSeries.C (e N 2) ^ 2 * Q N 1 1 -
        8 * PowerSeries.C (e N 1) * PowerSeries.C (e N 2) * Q N 2 1 +
        (8 * PowerSeries.C (e N 2) + 2 * PowerSeries.C (e N 1) ^ 2) * Q N 3 1 -
        4 * PowerSeries.C (e N 1) * Q N 4 1 + 2 * Q N 5 1 +
        (4 * PowerSeries.C (e N 2) + 2 * PowerSeries.C (e N 1) ^ 2) * Q N 2 2 -
        8 * PowerSeries.C (e N 1) * Q N 3 2 + 4 * Q N 4 2 + 3 * Q N 3 3 := by
    have hpoly : ∀ c₁ c₂ : Fin N,
        PowerSeries.C (xVar c₁ * xVar c₂ * S_ne N c₁ c₂ ^ 2) * E_cj c₂ c₁ =
          4 * PowerSeries.C (e N 2) ^ 2 * (PowerSeries.C (xVar c₁ ^ 1 * xVar c₂ ^ 1) * E_cj c₁ c₂) -
          4 * PowerSeries.C (e N 1) * PowerSeries.C (e N 2) * (PowerSeries.C (xVar c₁ ^ 1 * xVar c₂ ^ 2) * E_cj c₁ c₂) -
          4 * PowerSeries.C (e N 1) * PowerSeries.C (e N 2) * (PowerSeries.C (xVar c₁ ^ 2 * xVar c₂ ^ 1) * E_cj c₁ c₂) +
          (4 * PowerSeries.C (e N 2) + PowerSeries.C (e N 1) ^ 2) * (PowerSeries.C (xVar c₁ ^ 1 * xVar c₂ ^ 3) * E_cj c₁ c₂) +
          (4 * PowerSeries.C (e N 2) + PowerSeries.C (e N 1) ^ 2) * (PowerSeries.C (xVar c₁ ^ 3 * xVar c₂ ^ 1) * E_cj c₁ c₂) -
          2 * PowerSeries.C (e N 1) * (PowerSeries.C (xVar c₁ ^ 1 * xVar c₂ ^ 4) * E_cj c₁ c₂) -
          2 * PowerSeries.C (e N 1) * (PowerSeries.C (xVar c₁ ^ 4 * xVar c₂ ^ 1) * E_cj c₁ c₂) +
          PowerSeries.C (xVar c₁ ^ 1 * xVar c₂ ^ 5) * E_cj c₁ c₂ +
          PowerSeries.C (xVar c₁ ^ 5 * xVar c₂ ^ 1) * E_cj c₁ c₂ +
          (4 * PowerSeries.C (e N 2) + 2 * PowerSeries.C (e N 1) ^ 2) * (PowerSeries.C (xVar c₁ ^ 2 * xVar c₂ ^ 2) * E_cj c₁ c₂) -
          4 * PowerSeries.C (e N 1) * (PowerSeries.C (xVar c₁ ^ 2 * xVar c₂ ^ 3) * E_cj c₁ c₂) -
          4 * PowerSeries.C (e N 1) * (PowerSeries.C (xVar c₁ ^ 3 * xVar c₂ ^ 2) * E_cj c₁ c₂) +
          2 * (PowerSeries.C (xVar c₁ ^ 2 * xVar c₂ ^ 4) * E_cj c₁ c₂) +
          2 * (PowerSeries.C (xVar c₁ ^ 4 * xVar c₂ ^ 2) * E_cj c₁ c₂) +
          3 * (PowerSeries.C (xVar c₁ ^ 3 * xVar c₂ ^ 3) * E_cj c₁ c₂) := by
      intro c₁ c₂
      rw [S_ne, sne_sq_expand, E_cj_symm c₂ c₁]
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
      simp only [sub_mul, add_mul, mul_assoc]
    have hsumQ : ∀ r s : ℕ,
        (∑ c₁ : Fin N, ∑ c₂ ∈ Finset.univ.erase c₁,
          PowerSeries.C (xVar c₁ ^ r * xVar c₂ ^ s) * E_cj c₁ c₂) = Q N r s := fun _ _ => rfl
    simp_rw [hpoly]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp_rw [hsumQ]
    rw [Q_symm N 1 2, Q_symm N 1 3, Q_symm N 1 4, Q_symm N 1 5, Q_symm N 2 3, Q_symm N 2 4]
    exact hoff_combine _ _ _ _ _ _ _ _ _ _ _
  rw [h1, hdiag, hoff, d_mul_l_factor]
  have hTP1 : P N 1 = E' N := (E'_eq_P_one N).symm
  have hTP2 : T N * P N 2 = PowerSeries.C (ps N 1) * E N - P N 1 := by
    simpa using step_P 0 (T N) (PowerSeries.C (ps N 1)) (E N) (P N 1) (P N 2) (P_rec N 1)
  have hTP3 : T N ^ 2 * P N 3 = PowerSeries.C (ps N 2) * T N * E N - T N * P N 2 := by
    simpa using step_P 1 (T N) (PowerSeries.C (ps N 2)) (E N) (P N 2) (P N 3) (P_rec N 2)
  have hTP4 : T N ^ 3 * P N 4 = PowerSeries.C (ps N 3) * T N ^ 2 * E N - T N ^ 2 * P N 3 :=
    step_P 2 (T N) (PowerSeries.C (ps N 3)) (E N) (P N 3) (P N 4) (P_rec N 3)
  have hTP5 : T N ^ 4 * P N 5 = PowerSeries.C (ps N 4) * T N ^ 3 * E N - T N ^ 3 * P N 4 :=
    step_P 3 (T N) (PowerSeries.C (ps N 4)) (E N) (P N 4) (P N 5) (P_rec N 4)
  have hTQ11 : T N ^ 2 * Q N 1 1 = T N ^ 2 * E'' N := by rw [E''_eq_Q_one_one]
  have hTQ21 : T N ^ 3 * Q N 2 1 = PowerSeries.C (ps N 1) * T N ^ 2 * P N 1 - T N * (T N * P N 2) - T N ^ 2 * Q N 1 1 := by
    simpa using step_Q 1 0 (T N) (PowerSeries.C (ps N 1)) (P N 1) (P N 2) (Q N 1 1) (Q N 2 1) (Q_rec N 1 1)
  have hTQ31 : T N ^ 4 * Q N 3 1 = PowerSeries.C (ps N 2) * T N ^ 3 * P N 1 - T N * (T N ^ 2 * P N 3) - T N ^ 3 * Q N 2 1 := by
    simpa using step_Q 2 0 (T N) (PowerSeries.C (ps N 2)) (P N 1) (P N 3) (Q N 2 1) (Q N 3 1) (Q_rec N 2 1)
  have hTQ41 : T N ^ 5 * Q N 4 1 = PowerSeries.C (ps N 3) * T N ^ 4 * P N 1 - T N * (T N ^ 3 * P N 4) - T N ^ 4 * Q N 3 1 := by
    simpa using step_Q 3 0 (T N) (PowerSeries.C (ps N 3)) (P N 1) (P N 4) (Q N 3 1) (Q N 4 1) (Q_rec N 3 1)
  have hTQ51 : T N ^ 6 * Q N 5 1 = PowerSeries.C (ps N 4) * T N ^ 5 * P N 1 - T N * (T N ^ 4 * P N 5) - T N ^ 5 * Q N 4 1 := by
    simpa using step_Q 4 0 (T N) (PowerSeries.C (ps N 4)) (P N 1) (P N 5) (Q N 4 1) (Q N 5 1) (Q_rec N 4 1)
  have hTQ22 : T N ^ 4 * Q N 2 2 = PowerSeries.C (ps N 1) * T N ^ 2 * (T N * P N 2) - T N * (T N ^ 2 * P N 3) - T N ^ 3 * Q N 2 1 := by
    have h := Q_rec N 1 2
    rw [Q_symm N 1 2] at h
    simpa using step_Q 1 1 (T N) (PowerSeries.C (ps N 1)) (P N 2) (P N 3) (Q N 2 1) (Q N 2 2) h
  have hTQ32 : T N ^ 5 * Q N 3 2 = PowerSeries.C (ps N 2) * T N ^ 3 * (T N * P N 2) - T N * (T N ^ 3 * P N 4) - T N ^ 4 * Q N 2 2 := by
    simpa using step_Q 2 1 (T N) (PowerSeries.C (ps N 2)) (P N 2) (P N 4) (Q N 2 2) (Q N 3 2) (Q_rec N 2 2)
  have hTQ42 : T N ^ 6 * Q N 4 2 = PowerSeries.C (ps N 3) * T N ^ 4 * (T N * P N 2) - T N * (T N ^ 4 * P N 5) - T N ^ 5 * Q N 3 2 := by
    simpa using step_Q 3 1 (T N) (PowerSeries.C (ps N 3)) (P N 2) (P N 5) (Q N 3 2) (Q N 4 2) (Q_rec N 3 2)
  have hTQ33 : T N ^ 6 * Q N 3 3 = PowerSeries.C (ps N 2) * T N ^ 3 * (T N ^ 2 * P N 3) - T N * (T N ^ 4 * P N 5) - T N ^ 5 * Q N 3 2 := by
    have h := Q_rec N 2 3
    rw [Q_symm N 2 3] at h
    simpa using step_Q 2 2 (T N) (PowerSeries.C (ps N 2)) (P N 3) (P N 5) (Q N 3 2) (Q N 3 3) h
  have hp1 : PowerSeries.C (ps N 1) = PowerSeries.C (e N 1) := by rw [ps_one]
  have hp2 : PowerSeries.C (ps N 2) = PowerSeries.C (e N 1) ^ 2 - 2 * PowerSeries.C (e N 2) := by
    rw [ps_two]; simp [map_sub, map_mul, map_pow, map_ofNat]
  have hp3 : PowerSeries.C (ps N 3) = PowerSeries.C (e N 1) ^ 3 - 3 * PowerSeries.C (e N 1) * PowerSeries.C (e N 2) + 3 * PowerSeries.C (e N 3) := by
    rw [ps_three]; simp [map_add, map_sub, map_mul, map_pow, map_ofNat]
  have hp4 : PowerSeries.C (ps N 4) = PowerSeries.C (e N 1) ^ 4 - 4 * PowerSeries.C (e N 1) ^ 2 * PowerSeries.C (e N 2) +
      4 * PowerSeries.C (e N 1) * PowerSeries.C (e N 3) + 2 * PowerSeries.C (e N 2) ^ 2 - 4 * PowerSeries.C (e N 4) := by
    rw [ps_four]; simp [map_add, map_sub, map_mul, map_pow, map_ofNat]
  have hmain := poly_part2 (T N) (E N) (E' N) (E'' N)
    (PowerSeries.C (e N 1)) (PowerSeries.C (e N 2)) (PowerSeries.C (e N 3)) (PowerSeries.C (e N 4))
    (PowerSeries.C (ps N 1)) (PowerSeries.C (ps N 2)) (PowerSeries.C (ps N 3)) (PowerSeries.C (ps N 4))
    (P N 1) (T N * P N 2) (T N ^ 2 * P N 3) (T N ^ 3 * P N 4) (T N ^ 4 * P N 5)
    (T N ^ 2 * Q N 1 1) (T N ^ 3 * Q N 2 1) (T N ^ 4 * Q N 3 1) (T N ^ 5 * Q N 4 1) (T N ^ 6 * Q N 5 1)
    (T N ^ 4 * Q N 2 2) (T N ^ 5 * Q N 3 2) (T N ^ 6 * Q N 4 2) (T N ^ 6 * Q N 3 3)
    hp1 hp2 hp3 hp4 hTP1 hTP2 hTP3 hTP4 hTP5 hTQ11 hTQ21 hTQ31 hTQ41 hTQ51 hTQ22 hTQ32 hTQ42 hTQ33
  rw [N_t]
  simp only [map_mul, map_pow]
  exact hmain

/-! ## Part 3: Composition side (`D * (R_H1_raw - F_small) = N_t`) -/

private def cFront (s : List ℕ) : ℕ := s.headD 0
private def cNeighbor (s : List ℕ) : ℕ := (s.drop 1).headD (cFront s)

private def cGain (x z : ℕ) : ℚ :=
  if x = 0 then 2 * (z : ℚ) + 3 else 5 * (x : ℚ) - 1

private def cLoss (x z : ℕ) : ℚ :=
  if x = 0 then (if z = 0 then 2 else 4)
  else if x = 1 then 4 else if x = 2 then 6 else 10

private def cRatio (x : ℕ) : ℚ := ((x : ℚ) + 2) / ((x : ℚ) + 1)
private def cSingleGain (x : ℕ) : ℚ := 4 * (x : ℚ) + 2
private def cOrderings (s : List ℕ) : Finset (List ℕ) := s.permutations.toFinset
private def cPref (s : List ℕ) : ℚ := cGain (cFront s) (cNeighbor s)
private def cSuffixCost (s : List ℕ) : ℚ := cLoss (cFront s) (cNeighbor s)
private def cOrdinary (s : List ℕ) : ℚ := cRatio (cFront s) * (cPref s - cSuffixCost s.reverse)
private def cWithOne (s : List ℕ) : ℚ := cSingleGain (cFront s) - cSuffixCost s.reverse

private noncomputable def cCoeff {n : ℕ} (l : Nat.Partition n) : ℚ :=
  let m := l.parts.count 1
  let s := ((l.parts.filter (fun i => 2 ≤ i)).toList).map (fun i => i - 2)
  let p : ℕ := (s.map (fun i => i + 1)).prod
  if m = 0 then (p : ℚ) * ∑ w ∈ cOrderings s, cOrdinary w
  else if m = 1 then (p : ℚ) * ∑ w ∈ cOrderings s, cWithOne w
  else 0

private def comps : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | 1 => ∅
  | n + 2 => (Finset.range (n + 1)).biUnion fun u => (comps (n - u)).image (u :: ·)

private lemma mem_comps (n : ℕ) (w : List ℕ) :
    w ∈ comps n ↔ (w.map (· + 2)).sum = n := by
  revert w
  refine Nat.strongRecOn (motive := fun n => ∀ w, w ∈ comps n ↔ (w.map (· + 2)).sum = n)
    n (fun n ih w => ?_)
  match n with
  | 0 =>
    simp only [comps, Finset.mem_singleton]
    cases w with
    | nil => simp
    | cons u r => simp
  | 1 =>
    simp only [comps, Finset.notMem_empty, false_iff]
    cases w with
    | nil => simp
    | cons u r => simp; omega
  | m + 2 =>
    rw [comps, Finset.mem_biUnion]
    constructor
    · rintro ⟨u, hu, hw⟩
      rw [Finset.mem_image] at hw
      rcases hw with ⟨r, hr, rfl⟩
      have hm : m - u < m + 2 := by omega
      have hsum := (ih (m - u) hm r).mp hr
      rw [Finset.mem_range] at hu
      simp only [List.map_cons, List.sum_cons, hsum]
      omega
    · intro hsum
      cases w with
      | nil => simp at hsum
      | cons u r =>
        simp only [List.map_cons, List.sum_cons] at hsum
        have hu : u < m + 1 := by omega
        refine ⟨u, Finset.mem_range.mpr hu, Finset.mem_image.mpr ⟨r, ?_, rfl⟩⟩
        exact (ih (m - u) (by omega) r).mpr (by omega)

private lemma comps_reverse_iff (n : ℕ) (w : List ℕ) :
    w.reverse ∈ comps n ↔ w ∈ comps n := by
  simp only [mem_comps, List.map_reverse, List.sum_reverse]

private lemma sum_comps_add_two (n : ℕ) {M : Type*} [AddCommMonoid M] (f : List ℕ → M) :
    (∑ w ∈ comps (n + 2), f w) =
      ∑ u ∈ Finset.range (n + 1), ∑ r ∈ comps (n - u), f (u :: r) := by
  rw [comps, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_image]
    intro r₁ _ r₂ _ h
    exact (List.cons.inj h).2
  · intro u₁ _ u₂ _ hne s h1 h2 w hw
    rcases Finset.mem_image.mp (h1 hw) with ⟨r₁, _, hr₁⟩
    rcases Finset.mem_image.mp (h2 hw) with ⟨r₂, _, hr₂⟩
    have hcons : u₁ :: r₁ = u₂ :: r₂ := hr₁.trans hr₂.symm
    exact absurd (List.cons.inj hcons).1 hne

private lemma sum_comps_reverse (n : ℕ) {M : Type*} [AddCommMonoid M] (f : List ℕ → M) :
    (∑ w ∈ comps n, f w.reverse) = ∑ w ∈ comps n, f w := by
  refine Finset.sum_nbij' List.reverse List.reverse
    (fun w hw => (comps_reverse_iff n w).mpr hw)
    (fun w hw => (comps_reverse_iff n w).mpr hw)
    (fun w _ => List.reverse_reverse w)
    (fun w _ => List.reverse_reverse w)
    (fun _ _ => rfl)

private noncomputable def listWt (N : ℕ) (w : List ℕ) : R N :=
  (w.map fun (u : ℕ) => ((u : ℚ) + 1) • e N (u + 2)).prod

private lemma listWt_nil (N : ℕ) : listWt N [] = 1 := rfl

private lemma listWt_cons (N u : ℕ) (r : List ℕ) :
    listWt N (u :: r) = (((u : ℚ) + 1) • e N (u + 2)) * listWt N r := by
  simp [listWt]

private lemma listWt_reverse (N : ℕ) (w : List ℕ) : listWt N w.reverse = listWt N w := by
  induction w with
  | nil => rfl
  | cons u r ih =>
    rw [listWt, List.reverse_cons, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, ← listWt, ih, listWt_cons, mul_comm]

private lemma listWt_eq_prod_smul (N : ℕ) (w : List ℕ) :
    listWt N w = ((w.map fun (u : ℕ) => u + 1).prod : ℚ) • (w.map fun (u : ℕ) => e N (u + 2)).prod := by
  induction w with
  | nil => simp [listWt]
  | cons u r ih =>
    rw [listWt_cons, ih, smul_mul_smul_comm]
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul, Nat.cast_add, Nat.cast_one]

private noncomputable def sOf {n : ℕ} (l : Nat.Partition n) : List ℕ :=
  ((l.parts.filter (fun i => 2 ≤ i)).toList).map (fun i => i - 2)

private noncomputable def pOf {n : ℕ} (l : Nat.Partition n) : ℕ :=
  ((sOf l).map (fun i => i + 1)).prod

private lemma sOf_coe {n : ℕ} (l : Nat.Partition n) :
    (sOf l : Multiset ℕ) = (l.parts.filter (fun i => 2 ≤ i)).map (fun i => i - 2) := by
  rw [sOf, ← Multiset.map_coe, Multiset.coe_toList]

private lemma parts_decomp_partition {n : ℕ} (l : Nat.Partition n) :
    l.parts = Multiset.replicate (l.parts.count 1) 1 +
      ((sOf l : Multiset ℕ).map (fun u => u + 2)) := by
  have h1 : l.parts.filter (fun i => ¬ 2 ≤ i) = Multiset.replicate (l.parts.count 1) 1 := by
    ext a
    by_cases ha0 : a = 0
    · subst ha0
      have h0 : (0 : ℕ) ∉ l.parts := fun h => Nat.not_lt_zero 0 (l.parts_pos h)
      rw [Multiset.count_filter_of_pos (by omega), Multiset.count_eq_zero.mpr h0,
        Multiset.count_replicate, if_neg (by omega)]
    · by_cases ha1 : a = 1
      · subst ha1
        rw [Multiset.count_filter_of_pos (by omega), Multiset.count_replicate]
        simp
      · have ha2 : 2 ≤ a := by omega
        rw [Multiset.count_filter_of_neg (by omega), Multiset.count_replicate, if_neg (Ne.symm ha1)]
  have h2 : (sOf l : Multiset ℕ).map (fun u => u + 2) = l.parts.filter (fun i => 2 ≤ i) := by
    rw [sOf_coe, Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id (l.parts.filter (fun i => 2 ≤ i))]
    refine Multiset.map_congr rfl fun i hi => ?_
    have hi2 : 2 ≤ i := (Multiset.mem_filter.mp hi).2
    dsimp only [Function.comp_apply, id_eq]
    omega
  rw [← h1, h2, add_comm, Multiset.filter_add_not]

private lemma sum_sigma_partition_eq_sum_comps (n m : ℕ) (hmn : m ≤ n)
    {M : Type*} [AddCommMonoid M] (f : List ℕ → M) :
    (∑ l ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun l => l.parts.count 1 = m),
        ∑ w ∈ cOrderings (sOf l), f w) =
      ∑ w ∈ comps (n - m), f w := by
  have hsig :
      (∑ l ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun l => l.parts.count 1 = m),
          ∑ w ∈ cOrderings (sOf l), f w) =
        ∑ x ∈ ((Finset.univ : Finset (Nat.Partition n)).filter
          (fun l => l.parts.count 1 = m)).sigma (fun l => cOrderings (sOf l)), f x.2 :=
    (Finset.sum_sigma (s := _) (t := _) (f := fun x : (Σ _ : Nat.Partition n, List ℕ) => f x.2)).symm
  rw [hsig]
  let partOf : ∀ (w : List ℕ), w ∈ comps (n - m) → Nat.Partition n := fun w hw =>
    { parts := Multiset.replicate m 1 + ((w.map (· + 2)) : Multiset ℕ)
      parts_pos := by
        intro i hi
        rcases Multiset.mem_add.mp hi with h1 | h2
        · rw [Multiset.eq_of_mem_replicate h1]
          omega
        · rw [Multiset.mem_coe, List.mem_map] at h2
          rcases h2 with ⟨u, _, rfl⟩
          omega
      parts_sum := by
        have hwsum := (mem_comps (n - m) w).mp hw
        rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one,
          Multiset.sum_coe, hwsum]
        omega }
  let dummy : Nat.Partition n :=
    { parts := Multiset.replicate n 1
      parts_pos := fun hi => by rw [Multiset.eq_of_mem_replicate hi]; omega
      parts_sum := by simp }
  refine Finset.sum_nbij'
    (fun x : (Σ l : Nat.Partition n, List ℕ) => x.2)
    (fun w => if hw : w ∈ comps (n - m) then ⟨partOf w hw, w⟩ else ⟨dummy, []⟩)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨l, w⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, cOrderings,
      List.mem_toFinset, List.mem_permutations] at hx
    have hperm : (w : Multiset ℕ) = (sOf l : Multiset ℕ) := Multiset.coe_eq_coe.mpr hx.2
    have hsum_parts := congrArg Multiset.sum (parts_decomp_partition l)
    rw [l.parts_sum, hx.1, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one,
      ← hperm, Multiset.map_coe, Multiset.sum_coe] at hsum_parts
    exact (mem_comps (n - m) w).mpr (by omega)
  · intro w hw
    rw [dif_pos hw]
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, cOrderings,
      List.mem_toFinset, List.mem_permutations]
    constructor
    · have hcnt : (((w.map (· + 2)) : Multiset ℕ)).count 1 = 0 := by
        rw [Multiset.count_eq_zero]
        intro hmem
        rw [Multiset.mem_coe, List.mem_map] at hmem
        rcases hmem with ⟨u, _, hu⟩
        omega
      simp only [partOf, Multiset.count_add, Multiset.count_replicate, ↓reduceIte, hcnt, add_zero]
    · rw [← Multiset.coe_eq_coe, sOf_coe]
      have hflt : (partOf w hw).parts.filter (fun i => 2 ≤ i) = ((w.map (· + 2)) : Multiset ℕ) := by
        ext a
        by_cases ha2 : 2 ≤ a
        · rw [Multiset.count_filter_of_pos ha2]
          simp only [partOf, Multiset.count_add, Multiset.count_replicate, if_neg (by omega : 1 ≠ a),
            zero_add]
        · rw [Multiset.count_filter_of_neg ha2, Multiset.count_eq_zero.mpr]
          intro hmem
          rw [Multiset.mem_coe, List.mem_map] at hmem
          rcases hmem with ⟨u, _, rfl⟩
          omega
      have hid : ∀ l : List ℕ, List.map ((fun i => i - 2) ∘ (· + 2)) l = l := fun l => by
        induction l with
        | nil => rfl
        | cons _ _ ih => simp [ih]
      rw [hflt, Multiset.map_coe, List.map_map, hid w]
  · rintro ⟨l, w⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, cOrderings,
      List.mem_toFinset, List.mem_permutations] at hx
    have hw : w ∈ comps (n - m) := by
      have hperm : (w : Multiset ℕ) = (sOf l : Multiset ℕ) := Multiset.coe_eq_coe.mpr hx.2
      have hsum_parts := congrArg Multiset.sum (parts_decomp_partition l)
      rw [l.parts_sum, hx.1, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one,
        ← hperm, Multiset.map_coe, Multiset.sum_coe] at hsum_parts
      exact (mem_comps (n - m) w).mpr (by omega)
    rw [dif_pos hw]
    refine Sigma.ext ?_ (heq_of_eq rfl)
    ext1
    have hperm : (w : Multiset ℕ) = (sOf l : Multiset ℕ) := Multiset.coe_eq_coe.mpr hx.2
    rw [parts_decomp_partition l, hx.1, ← hperm, Multiset.map_coe]
  · intro w hw
    rw [dif_pos hw]

private lemma sum_partition_eq_sum_comps (N n : ℕ) :
    (∑ l : Nat.Partition n, cCoeff l • eProd N l) =
      (∑ w ∈ comps n, cOrdinary w • listWt N w) +
      (if n = 0 then 0 else e N 1 * ∑ w ∈ comps (n - 1), cWithOne w • listWt N w) := by
  have hterm : ∀ l : Nat.Partition n,
      cCoeff l • eProd N l =
        (if l.parts.count 1 = 0 then ∑ w ∈ cOrderings (sOf l), cOrdinary w • listWt N w else 0) +
        (if l.parts.count 1 = 1 then e N 1 * ∑ w ∈ cOrderings (sOf l), cWithOne w • listWt N w else 0) := by
    intro l
    have hwt : ∀ w ∈ cOrderings (sOf l),
        ((pOf l : ℚ) • eProd N l) =
          (e N 1) ^ (l.parts.count 1) * listWt N w := by
      intro w hw
      rw [cOrderings, List.mem_toFinset, List.mem_permutations] at hw
      have hp : pOf l = (w.map fun (u : ℕ) => u + 1).prod := (hw.symm.map (· + 1)).prod_eq
      have he : eProd N l = (e N 1) ^ (l.parts.count 1) * (w.map fun (u : ℕ) => e N (u + 2)).prod := by
        rw [eProd]
        conv_lhs => rw [parts_decomp_partition l]
        rw [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate,
          ← Multiset.coe_eq_coe.mpr hw, Multiset.map_coe, Multiset.map_coe, Multiset.prod_coe,
          List.map_map]
        rfl
      rw [hp, he, ← mul_smul_comm, ← listWt_eq_prod_smul]
    simp only [cCoeff]
    change (if l.parts.count 1 = 0 then (pOf l : ℚ) * ∑ w ∈ cOrderings (sOf l), cOrdinary w
      else if l.parts.count 1 = 1 then (pOf l : ℚ) * ∑ w ∈ cOrderings (sOf l), cWithOne w
      else 0) • eProd N l = _
    by_cases hm0 : l.parts.count 1 = 0
    · rw [if_pos hm0, if_pos hm0, if_neg (by omega), add_zero, Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [mul_comm, mul_smul, hwt w hw, hm0, pow_zero, one_mul]
    · by_cases hm1 : l.parts.count 1 = 1
      · rw [if_neg hm0, if_pos hm1, if_neg hm0, if_pos hm1, zero_add, Finset.mul_sum,
          Finset.sum_smul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [mul_comm, mul_smul, hwt w hw, hm1, pow_one, mul_smul_comm]
      · rw [if_neg hm0, if_neg hm1, if_neg hm0, if_neg hm1, zero_smul, add_zero]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_filter]
  congr 1
  · simpa using sum_sigma_partition_eq_sum_comps n 0 (Nat.zero_le n)
      (fun w => cOrdinary w • listWt N w)
  · split_ifs with hn
    · subst hn
      refine Finset.sum_eq_zero fun l hl => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      have hcnt : l.parts.count 1 = 0 := Multiset.count_eq_zero.mpr fun hmem => by
        have hle := Multiset.le_sum_of_mem hmem
        rw [l.parts_sum] at hle
        omega
      rw [hl] at hcnt
      exact absurd hcnt Nat.one_ne_zero
    · rw [← Finset.mul_sum]
      congr 1
      exact sum_sigma_partition_eq_sum_comps n 1 (Nat.one_le_iff_ne_zero.mpr hn)
        (fun w => cWithOne w • listWt N w)

private lemma mul_natCast_eq_qsmul (N k : ℕ) (x : R N) :
    x * (k : R N) = (k : ℚ) • x := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [mul_add, mul_one, add_smul, one_smul, ih]

private lemma coeff_ofNat_mul (N k : ℕ) [Nat.AtLeastTwo k] (f : PowerSeries (R N)) (n : ℕ) :
    PowerSeries.coeff n ((OfNat.ofNat k : PowerSeries (R N)) * f) =
      (OfNat.ofNat k : ℚ) • PowerSeries.coeff n f := by
  rw [← map_ofNat PowerSeries.C k, PowerSeries.coeff_C_mul, ← map_ofNat MvPolynomial.C k,
    ← MvPolynomial.smul_eq_C_mul]

private lemma coeff_C_mul_T {A : Type*} [CommRing A] (r : A) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.C r * (PowerSeries.X : PowerSeries A)) =
      if k = 1 then r else 0 := by
  simpa using coeff_C_mul_T_pow r 1 k

private lemma coeff_T_pow_mul_C {A : Type*} [CommRing A] (m k : ℕ) (r : A) :
    PowerSeries.coeff k ((PowerSeries.X : PowerSeries A) ^ m * PowerSeries.C r) =
      if k = m then r else 0 := by
  rw [mul_comm, coeff_C_mul_T_pow]

private noncomputable def A_ser (N : ℕ) : PowerSeries (R N) := 1 - D N
private noncomputable def S_part (N : ℕ) : PowerSeries (R N) := E N - 1 - PowerSeries.C (e N 1) * T N
private noncomputable def S_k_part (N : ℕ) : PowerSeries (R N) := T N * E' N - PowerSeries.C (e N 1) * T N
private noncomputable def S_u_wt (N : ℕ) : PowerSeries (R N) := T N ^ 2 * E'' N - 2 * A_ser N
private noncomputable def G_ser (N : ℕ) : PowerSeries (R N) :=
  PowerSeries.mk fun n => ∑ w ∈ comps n, listWt N w
private noncomputable def e2T2 (N : ℕ) : PowerSeries (R N) := T N ^ 2 * PowerSeries.C (e N 2)
private noncomputable def e3T3 (N : ℕ) : PowerSeries (R N) := T N ^ 3 * PowerSeries.C (e N 3)
private noncomputable def e4T4 (N : ℕ) : PowerSeries (R N) := T N ^ 4 * PowerSeries.C (e N 4)

private lemma coeff_E'_at (N n : ℕ) :
    PowerSeries.coeff n (E' N) = ((n : ℚ) + 1) • e N (n + 1) := by
  rw [E', PowerSeries.coeff_derivative, coeff_E, ← Nat.cast_succ, mul_natCast_eq_qsmul]
  push_cast
  rfl

private lemma coeff_E''_at (N n : ℕ) :
    PowerSeries.coeff n (E'' N) = (((n : ℚ) + 1) * ((n : ℚ) + 2)) • e N (n + 2) := by
  rw [E'', PowerSeries.coeff_derivative, coeff_E'_at, ← Nat.cast_succ n, mul_natCast_eq_qsmul,
    ← mul_smul]
  congr 1
  push_cast
  ring

private lemma coeff_T_mul {A : Type*} [CommRing A] (n : ℕ) (f : PowerSeries A) :
    PowerSeries.coeff n ((PowerSeries.X : PowerSeries A) * f) =
      match n with | 0 => 0 | m + 1 => PowerSeries.coeff m f := by
  rw [← pow_one (PowerSeries.X : PowerSeries A)]
  cases n with
  | zero => exact coeff_T_pow_mul_lt Nat.one_pos f
  | succ m => exact coeff_T_pow_mul 1 m f

private lemma coeff_T_sq_mul {A : Type*} [CommRing A] (n : ℕ) (f : PowerSeries A) :
    PowerSeries.coeff n ((PowerSeries.X : PowerSeries A) ^ 2 * f) =
      match n with | 0 => 0 | 1 => 0 | u + 2 => PowerSeries.coeff u f := by
  match n with
  | 0 => exact coeff_T_pow_mul_lt (by omega) f
  | 1 => exact coeff_T_pow_mul_lt (by omega) f
  | u + 2 => exact coeff_T_pow_mul 2 u f

private lemma coeff_A_ser (N n : ℕ) :
    PowerSeries.coeff n (A_ser N) = match n with
      | 0 => 0
      | 1 => 0
      | u + 2 => ((u : ℚ) + 1) • e N (u + 2) := by
  rw [A_ser, D, map_sub, map_sub, PowerSeries.coeff_one, coeff_E, coeff_T_mul]
  match n with
  | 0 => simp [e, MvPolynomial.esymm_zero]
  | 1 => dsimp only; simp [coeff_E'_at]
  | u + 2 =>
    dsimp only
    rw [coeff_E'_at, if_neg (by omega), zero_sub, neg_sub]
    have h1 : e N (u + 2) = (1 : ℚ) • e N (u + 2) := (one_smul ℚ _).symm
    conv_lhs => rhs; rw [h1]
    rw [← sub_smul]
    congr 1
    push_cast
    ring

private lemma coeff_S_part (N n : ℕ) :
    PowerSeries.coeff n (S_part N) = match n with
      | 0 => 0
      | 1 => 0
      | u + 2 => e N (u + 2) := by
  rw [S_part, map_sub, map_sub, PowerSeries.coeff_one, coeff_E, coeff_C_mul_T (e N 1) n]
  match n with
  | 0 => simp [e, MvPolynomial.esymm_zero]
  | 1 => simp
  | u + 2 => simp

private lemma coeff_S_k_part (N n : ℕ) :
    PowerSeries.coeff n (S_k_part N) = match n with
      | 0 => 0
      | 1 => 0
      | u + 2 => ((u : ℚ) + 2) • e N (u + 2) := by
  rw [S_k_part, map_sub, coeff_T_mul, coeff_C_mul_T (e N 1) n]
  match n with
  | 0 => simp
  | 1 => dsimp only; simp [coeff_E'_at]
  | u + 2 =>
    dsimp only
    rw [coeff_E'_at, if_neg (by omega), sub_zero]
    congr 1
    push_cast
    ring

private lemma coeff_S_u_wt (N n : ℕ) :
    PowerSeries.coeff n (S_u_wt N) = match n with
      | 0 => 0
      | 1 => 0
      | u + 2 => ((u : ℚ) * ((u : ℚ) + 1)) • e N (u + 2) := by
  rw [S_u_wt, map_sub, coeff_T_sq_mul, coeff_ofNat_mul, coeff_A_ser]
  match n with
  | 0 => simp
  | 1 => simp
  | u + 2 =>
    dsimp only
    rw [coeff_E''_at, smul_smul, ← sub_smul]
    congr 1
    ring

private lemma coeff_mul_comps_conv (N : ℕ) (S H : PowerSeries (R N))
    (F : ℕ → R N) (g : List ℕ → R N)
    (hS0 : PowerSeries.coeff 0 S = 0)
    (hS1 : PowerSeries.coeff 1 S = 0)
    (hSu : ∀ u : ℕ, PowerSeries.coeff (u + 2) S = F u)
    (hH : ∀ m : ℕ, PowerSeries.coeff m H = ∑ r ∈ comps m, g r)
    (n : ℕ) :
    PowerSeries.coeff n (S * H) = match n with
      | 0 => 0
      | 1 => 0
      | m + 2 => ∑ w ∈ comps (m + 2), match w with
        | [] => 0
        | u :: r => F u * g r := by
  rw [PowerSeries.coeff_mul]
  match n with
  | 0 => simp [hS0]
  | 1 =>
    have h1 : (Finset.HasAntidiagonal.antidiagonal (1 : ℕ)) = {(0, 1), (1, 0)} := by decide
    rw [h1]
    simp [hS0, hS1]
  | m + 2 =>
    dsimp only
    rw [sum_comps_add_two]
    have hflt :
        (∑ x ∈ Finset.HasAntidiagonal.antidiagonal (m + 2),
            PowerSeries.coeff x.1 S * PowerSeries.coeff x.2 H) =
        ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (m + 2)).filter (fun x => 2 ≤ x.1),
          PowerSeries.coeff x.1 S * PowerSeries.coeff x.2 H := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.HasAntidiagonal.antidiagonal (m + 2))
        (fun x => 2 ≤ x.1)]
      have hzero :
          (∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (m + 2)).filter (fun x => ¬ 2 ≤ x.1),
            PowerSeries.coeff x.1 S * PowerSeries.coeff x.2 H) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hlt : x.1 < 2 := Nat.lt_of_not_le (Finset.mem_filter.mp hx).2
        have hx0 : x.1 = 0 ∨ x.1 = 1 := by omega
        rcases hx0 with hx0 | hx1
        · rw [hx0, hS0, zero_mul]
        · rw [hx1, hS1, zero_mul]
      rw [hzero, add_zero]
    rw [hflt]
    refine Finset.sum_nbij'
      (fun x : ℕ × ℕ => x.1 - 2)
      (fun u : ℕ => (u + 2, m - u))
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
      exact Finset.mem_range.mpr (by omega)
    · intro u hu
      rw [Finset.mem_range] at hu
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
      omega
    · intro x hx
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
      exact Prod.ext (by omega) (by omega)
    · intro u _
      simp
    · intro x hx
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have h1 : x.1 = (x.1 - 2) + 2 := by omega
      have h2 : x.2 = m - (x.1 - 2) := by omega
      rw [h1, h2, hSu, hH, Finset.mul_sum]
      simp only [Nat.add_sub_cancel]

private lemma coeff_single_eq_sum_comps (N : ℕ) (S : PowerSeries (R N)) (h : ℕ → R N)
    (h0 : PowerSeries.coeff 0 S = 0)
    (h1 : PowerSeries.coeff 1 S = 0)
    (hu : ∀ u : ℕ, PowerSeries.coeff (u + 2) S = h u)
    (n : ℕ) :
    PowerSeries.coeff n S = ∑ w ∈ comps n, match w with | [u] => h u | _ => 0 := by
  match n with
  | 0 => simp [comps, h0]
  | 1 => simp [comps, h1]
  | m + 2 =>
    rw [hu m, sum_comps_add_two]
    have hinner : ∀ u ∈ Finset.range (m + 1),
        (∑ r ∈ comps (m - u), match u :: r with | [x] => h x | _ => 0) =
          if u = m then h m else 0 := by
      intro u hu'
      by_cases hum : u = m
      · subst hum
        simp [comps]
      · rw [if_neg hum]
        refine Finset.sum_eq_zero fun r hr => ?_
        have hrsum := (mem_comps (m - u) r).mp hr
        rw [Finset.mem_range] at hu'
        cases r with
        | nil => simp at hrsum; omega
        | cons _ _ => rfl
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (Nat.lt_succ_self m))]

private lemma coeff_mul_comps_nonempty (N : ℕ) (S H : PowerSeries (R N))
    (F : ℕ → R N) (g : List ℕ → R N)
    (hS0 : PowerSeries.coeff 0 S = 0)
    (hS1 : PowerSeries.coeff 1 S = 0)
    (hSu : ∀ u : ℕ, PowerSeries.coeff (u + 2) S = F u)
    (hH : ∀ m : ℕ, PowerSeries.coeff m H = ∑ r ∈ comps m, g r)
    (n : ℕ) :
    PowerSeries.coeff n (S * H) = ∑ w ∈ comps n, match w with | [] => 0 | u :: r => F u * g r := by
  rw [coeff_mul_comps_conv N S H F g hS0 hS1 hSu hH n]
  match n with
  | 0 => simp [comps]
  | 1 => simp [comps]
  | m + 2 => rfl

private lemma D_mul_G (N : ℕ) : D N * G_ser N = 1 := by
  have hAG : G_ser N = 1 + A_ser N * G_ser N := by
    apply PowerSeries.ext
    intro n
    rw [map_add, PowerSeries.coeff_one, coeff_mul_comps_nonempty N (A_ser N) (G_ser N)
      (fun u => ((u : ℚ) + 1) • e N (u + 2)) (listWt N)
      (coeff_A_ser N 0) (coeff_A_ser N 1) (fun u => coeff_A_ser N (u + 2))
      (fun m => by rw [G_ser, PowerSeries.coeff_mk]) n]
    rw [G_ser, PowerSeries.coeff_mk]
    match n with
    | 0 => simp [comps, listWt]
    | 1 => simp [comps]
    | m + 2 =>
      rw [if_neg (by omega), zero_add]
      refine Finset.sum_congr rfl fun w hw => ?_
      cases w with
      | nil => exact absurd ((mem_comps (m + 2) []).mp hw) (by simp)
      | cons u r => rw [listWt_cons]
  calc D N * G_ser N
      = (1 - A_ser N) * G_ser N := by rw [A_ser, sub_sub_cancel]
    _ = G_ser N - A_ser N * G_ser N := by rw [sub_mul, one_mul]
    _ = (1 + A_ser N * G_ser N) - A_ser N * G_ser N := by conv_lhs => lhs; rw [hAG]
    _ = 1 := add_sub_cancel_right _ _

private lemma coeff_A_mul_G (N n : ℕ) :
    PowerSeries.coeff n (A_ser N * G_ser N) =
      ∑ w ∈ comps n, match w with | [] => 0 | _ :: _ => listWt N w := by
  rw [coeff_mul_comps_nonempty N (A_ser N) (G_ser N)
    (fun u => ((u : ℚ) + 1) • e N (u + 2)) (listWt N)
    (coeff_A_ser N 0) (coeff_A_ser N 1) (fun u => coeff_A_ser N (u + 2))
    (fun m => by rw [G_ser, PowerSeries.coeff_mk]) n]
  refine Finset.sum_congr rfl fun w _ => ?_
  cases w with
  | nil => rfl
  | cons u r => rw [listWt_cons]

private noncomputable def Y_loss (N : ℕ) : PowerSeries (R N) :=
  10 * A_ser N - (12 * e4T4 N + 12 * e3T3 N + 6 * e2T2 N)

private noncomputable def L_yz (N : ℕ) : PowerSeries (R N) :=
  10 * A_ser N * A_ser N - (12 * e4T4 N + 12 * e3T3 N + 6 * e2T2 N) * A_ser N - 2 * e2T2 N * e2T2 N

private lemma L_yz_eq (N : ℕ) :
    L_yz N = Y_loss N * A_ser N - 2 * e2T2 N * e2T2 N := by
  rw [L_yz, Y_loss, sub_mul, mul_assoc (10 : PowerSeries (R N))]

private noncomputable def M0_pref_1 (N : ℕ) : PowerSeries (R N) :=
  5 * S_u_wt N + 4 * A_ser N - 6 * S_part N + 8 * e2T2 N

private noncomputable def M0_pref_2 (N : ℕ) : PowerSeries (R N) :=
  2 * e2T2 N * (2 * S_u_wt N + 3 * A_ser N) +
    (5 * S_u_wt N + 4 * A_ser N - 6 * S_part N + 2 * e2T2 N) * A_ser N

private noncomputable def M0_loss_1 (N : ℕ) : PowerSeries (R N) :=
  10 * S_k_part N - (16 * e2T2 N + 18 * e3T3 N + 16 * e4T4 N)

private noncomputable def M0_loss_2 (N : ℕ) : PowerSeries (R N) :=
  10 * S_k_part N * A_ser N - (12 * e4T4 N + 12 * e3T3 N + 6 * e2T2 N) * S_k_part N -
    4 * e2T2 N * e2T2 N

private lemma m0l2_ring {A : Type*} [CommRing A] (a b c d : A) :
    10 * a * b - c * a - d = (10 * b - c) * a - d := by ring

private lemma M0_loss_2_eq (N : ℕ) :
    M0_loss_2 N = Y_loss N * S_k_part N - 4 * e2T2 N * e2T2 N := by
  rw [M0_loss_2, Y_loss]
  exact m0l2_ring _ _ _ _

private noncomputable def M1_gain (N : ℕ) : PowerSeries (R N) :=
  4 * S_u_wt N + 2 * A_ser N

private noncomputable def M1_loss_1 (N : ℕ) : PowerSeries (R N) :=
  10 * A_ser N - (8 * e2T2 N + 12 * e3T3 N + 12 * e4T4 N)

private noncomputable def F_small (N : ℕ) : PowerSeries (R N) :=
  2 + 2 * e2T2 N +
    T N ^ 4 * (12 * PowerSeries.C (e N 4) + 4 * (PowerSeries.C (e N 1) * PowerSeries.C (e N 3)) +
      2 * PowerSeries.C (e N 2) ^ 2)

private lemma coeff_e2T2 (N n : ℕ) :
    PowerSeries.coeff n (e2T2 N) = match n with | 2 => e N 2 | _ => 0 := by
  rw [e2T2, coeff_T_pow_mul_C]
  match n with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | n + 3 => simp

private lemma coeff_e3T3 (N n : ℕ) :
    PowerSeries.coeff n (e3T3 N) = match n with | 3 => e N 3 | _ => 0 := by
  rw [e3T3, coeff_T_pow_mul_C]
  match n with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | 3 => simp
  | n + 4 => simp

private lemma coeff_e4T4 (N n : ℕ) :
    PowerSeries.coeff n (e4T4 N) = match n with | 4 => e N 4 | _ => 0 := by
  rw [e4T4, coeff_T_pow_mul_C]
  match n with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | 3 => simp
  | 4 => simp
  | n + 5 => simp

private lemma smul_cRatio_listWt (N x : ℕ) (r : List ℕ) (q : ℚ) :
    (cRatio x * q) • listWt N (x :: r) =
      (((x : ℚ) + 2) * q) • (e N (x + 2) * listWt N r) := by
  rw [listWt_cons, smul_mul_assoc, ← mul_smul, cRatio]
  have hx : (x : ℚ) + 1 ≠ 0 := by positivity
  congr 1
  field_simp [hx]

private lemma coeff_Y_loss (N n : ℕ) :
    PowerSeries.coeff n (Y_loss N) = match n with
      | 0 => 0
      | 1 => 0
      | y + 2 =>
        (10 * ((y : ℚ) + 1) -
          (if y = 2 then 12 else if y = 1 then 12 else if y = 0 then 6 else 0)) • e N (y + 2) := by
  rw [Y_loss, map_sub, coeff_ofNat_mul, map_add, map_add,
    coeff_ofNat_mul, coeff_ofNat_mul, coeff_ofNat_mul,
    coeff_A_ser, coeff_e4T4, coeff_e3T3, coeff_e2T2]
  rcases n with _ | _ | y
  · simp
  · simp
  · rcases y with _ | _ | _ | y
    · simp only [Nat.reduceAdd, ↓reduceIte, Nat.cast_zero, zero_add, smul_smul, smul_zero, add_zero]
      rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul,
        ← sub_mul, ← map_sub]
      norm_num
    · simp only [Nat.reduceAdd, ↓reduceIte, Nat.cast_one, smul_smul, smul_zero, add_zero, zero_add,
        ← sub_smul]
      rw [if_neg (by omega)]
    · simp only [Nat.reduceAdd, ↓reduceIte, Nat.cast_ofNat, smul_smul, smul_zero, add_zero,
        ← sub_smul]
    · have h0 : ¬ (y + 3 = 2) := by omega
      have h1 : ¬ (y + 3 = 1) := by omega
      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte, h0, h1,
        smul_zero, add_zero, sub_zero, Nat.cast_add, Nat.cast_ofNat, smul_smul]

private lemma coeff_M0_pref_1 (N n : ℕ) :
    PowerSeries.coeff n (M0_pref_1 N) =
      ∑ w ∈ comps n, match w with
        | [x] => (cRatio x * cPref [x]) • listWt N [x]
        | _ => 0 := by
  have h0 : PowerSeries.coeff 0 (M0_pref_1 N) = 0 := by
    rw [M0_pref_1, map_add, map_sub, map_add, coeff_ofNat_mul, coeff_ofNat_mul, coeff_ofNat_mul,
      coeff_ofNat_mul, coeff_S_u_wt, coeff_A_ser, coeff_S_part, coeff_e2T2]
    simp
  have h1 : PowerSeries.coeff 1 (M0_pref_1 N) = 0 := by
    rw [M0_pref_1, map_add, map_sub, map_add, coeff_ofNat_mul, coeff_ofNat_mul, coeff_ofNat_mul,
      coeff_ofNat_mul, coeff_S_u_wt, coeff_A_ser, coeff_S_part, coeff_e2T2]
    simp
  have hu : ∀ u : ℕ, PowerSeries.coeff (u + 2) (M0_pref_1 N) =
      (cRatio u * cPref [u]) • listWt N [u] := by
    intro u
    rw [smul_cRatio_listWt, listWt_nil, mul_one]
    rw [M0_pref_1, map_add, map_sub, map_add,
      coeff_ofNat_mul, coeff_ofNat_mul, coeff_ofNat_mul, coeff_ofNat_mul,
      coeff_S_u_wt, coeff_A_ser, coeff_S_part, coeff_e2T2]
    rcases u with _ | u
    · simp only [Nat.cast_zero, zero_add,
        cPref, cGain, cNeighbor, cFront, List.headD_cons, ↓reduceIte, smul_smul, ← add_smul, ← sub_smul]
      congr 1
      norm_num
    · have hu1 : u + 1 ≠ 0 := by omega
      simp only [cPref, cGain, cFront, List.headD_cons, hu1, ↓reduceIte,
        Nat.cast_add, Nat.cast_one, smul_zero, add_zero, smul_smul, ← add_smul, ← sub_smul]
      congr 1
      ring
  exact coeff_single_eq_sum_comps N (M0_pref_1 N) (fun u => (cRatio u * cPref [u]) • listWt N [u])
    h0 h1 hu n

private lemma coeff_M0_pref_2_mul_G (N n : ℕ) :
    PowerSeries.coeff n (M0_pref_2 N * G_ser N) =
      ∑ w ∈ comps n, match w with
        | [] => 0
        | [_] => 0
        | x :: z :: t => (cRatio x * cPref (x :: z :: t)) • listWt N (x :: z :: t) := by
  let S_x0 := 2 * e2T2 N
  let H_x0 := (2 * S_u_wt N + 3 * A_ser N) * G_ser N
  let S_xge1 := 5 * S_u_wt N + 4 * A_ser N - 6 * S_part N + 2 * e2T2 N
  let H_xge1 := A_ser N * G_ser N
  have hdecomp : M0_pref_2 N * G_ser N = S_x0 * H_x0 + S_xge1 * H_xge1 := by
    dsimp only [S_x0, H_x0, S_xge1, H_xge1]
    rw [M0_pref_2, add_mul, mul_assoc, mul_assoc, mul_assoc]
  have hHx0 : ∀ m : ℕ, PowerSeries.coeff m H_x0 =
      ∑ r ∈ comps m, match r with
        | [] => 0
        | z :: t => cGain 0 z • listWt N (z :: t) := by
    intro m
    have h0 : PowerSeries.coeff 0 (2 * S_u_wt N + 3 * A_ser N) = 0 := by
      rw [map_add, coeff_ofNat_mul, coeff_ofNat_mul, coeff_S_u_wt, coeff_A_ser]
      simp
    have h1 : PowerSeries.coeff 1 (2 * S_u_wt N + 3 * A_ser N) = 0 := by
      rw [map_add, coeff_ofNat_mul, coeff_ofNat_mul, coeff_S_u_wt, coeff_A_ser]
      simp
    have hu : ∀ z : ℕ, PowerSeries.coeff (z + 2) (2 * S_u_wt N + 3 * A_ser N) =
        (cGain 0 z * ((z : ℚ) + 1)) • e N (z + 2) := by
      intro z
      rw [map_add, coeff_ofNat_mul, coeff_ofNat_mul, coeff_S_u_wt, coeff_A_ser,
        smul_smul, smul_smul, ← add_smul]
      congr 1
      simp only [cGain, ↓reduceIte]
      ring
    rw [coeff_mul_comps_nonempty N _ (G_ser N) _ (listWt N) h0 h1 hu
      (fun k => by rw [G_ser, PowerSeries.coeff_mk]) m]
    refine Finset.sum_congr rfl fun r _ => ?_
    cases r with
    | nil => rfl
    | cons z t =>
      dsimp only
      rw [listWt_cons]
      conv_lhs => rw [mul_smul, smul_mul_assoc]
  have hSx0_0 : PowerSeries.coeff 0 S_x0 = 0 := by
    dsimp only [S_x0]
    rw [coeff_ofNat_mul, coeff_e2T2]
    simp
  have hSx0_1 : PowerSeries.coeff 1 S_x0 = 0 := by
    dsimp only [S_x0]
    rw [coeff_ofNat_mul, coeff_e2T2]
    simp
  have hSx0_u : ∀ u : ℕ, PowerSeries.coeff (u + 2) S_x0 =
      if u = 0 then (2 : ℚ) • e N 2 else 0 := by
    intro u
    dsimp only [S_x0]
    rw [coeff_ofNat_mul, coeff_e2T2]
    cases u with
    | zero => simp
    | succ u => simp
  have hSxge1_0 : PowerSeries.coeff 0 S_xge1 = 0 := by
    dsimp only [S_xge1]
    rw [map_add, map_sub, map_add, coeff_ofNat_mul, coeff_ofNat_mul, coeff_ofNat_mul,
      coeff_ofNat_mul, coeff_S_u_wt, coeff_A_ser, coeff_S_part, coeff_e2T2]
    simp
  have hSxge1_1 : PowerSeries.coeff 1 S_xge1 = 0 := by
    dsimp only [S_xge1]
    rw [map_add, map_sub, map_add, coeff_ofNat_mul, coeff_ofNat_mul, coeff_ofNat_mul,
      coeff_ofNat_mul, coeff_S_u_wt, coeff_A_ser, coeff_S_part, coeff_e2T2]
    simp
  have hSxge1_u : ∀ u : ℕ, PowerSeries.coeff (u + 2) S_xge1 =
      if u = 0 then 0 else (((u : ℚ) + 2) * (5 * (u : ℚ) - 1)) • e N (u + 2) := by
    intro u
    dsimp only [S_xge1]
    rw [map_add, map_sub, map_add,
      coeff_ofNat_mul, coeff_ofNat_mul, coeff_ofNat_mul, coeff_ofNat_mul,
      coeff_S_u_wt, coeff_A_ser, coeff_S_part, coeff_e2T2]
    cases u with
    | zero =>
      simp only [Nat.cast_zero, zero_add, ↓reduceIte,
        smul_smul, ← sub_smul, ← add_smul, ← zero_smul ℚ (e N 2)]
      congr 1
      norm_num
    | succ u =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one, smul_zero, add_zero,
        smul_smul, ← add_smul, ← sub_smul]
      congr 1
      ring
  rw [hdecomp, map_add,
    coeff_mul_comps_nonempty N S_x0 H_x0 _ _ hSx0_0 hSx0_1 hSx0_u hHx0 n,
    coeff_mul_comps_nonempty N S_xge1 H_xge1 _ _ hSxge1_0 hSxge1_1 hSxge1_u (coeff_A_mul_G N) n,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  cases w with
  | nil => simp
  | cons x r =>
    cases r with
    | nil => simp
    | cons z t =>
      cases x with
      | zero =>
        simp only [↓reduceIte, zero_mul, add_zero, smul_cRatio_listWt]
        simp only [cPref, cGain, cNeighbor, cFront, List.drop_succ_cons, List.drop_zero,
          List.headD_cons, ↓reduceIte, smul_mul_assoc, mul_smul_comm, smul_smul]
        congr 1
        ring
      | succ x =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, zero_mul, zero_add, smul_cRatio_listWt]
        simp [cPref, cGain, cFront]

private lemma coeff_M0_loss_1 (N n : ℕ) :
    PowerSeries.coeff n (M0_loss_1 N) =
      ∑ w ∈ comps n, match w with
        | [x] => (cRatio x * cSuffixCost [x].reverse) • listWt N [x]
        | _ => 0 := by
  have h0 : PowerSeries.coeff 0 (M0_loss_1 N) = 0 := by
    rw [M0_loss_1, map_sub, map_add, map_add, coeff_ofNat_mul, coeff_ofNat_mul, coeff_ofNat_mul,
      coeff_ofNat_mul, coeff_S_k_part, coeff_e2T2, coeff_e3T3, coeff_e4T4]
    simp
  have h1 : PowerSeries.coeff 1 (M0_loss_1 N) = 0 := by
    rw [M0_loss_1, map_sub, map_add, map_add, coeff_ofNat_mul, coeff_ofNat_mul, coeff_ofNat_mul,
      coeff_ofNat_mul, coeff_S_k_part, coeff_e2T2, coeff_e3T3, coeff_e4T4]
    simp
  have hu : ∀ u : ℕ, PowerSeries.coeff (u + 2) (M0_loss_1 N) =
      (cRatio u * cSuffixCost [u].reverse) • listWt N [u] := by
    intro u
    rw [smul_cRatio_listWt, listWt_nil, mul_one, M0_loss_1, map_sub, map_add, map_add,
      coeff_ofNat_mul, coeff_ofNat_mul, coeff_ofNat_mul, coeff_ofNat_mul,
      coeff_S_k_part, coeff_e2T2, coeff_e3T3, coeff_e4T4]
    rcases u with _ | _ | _ | u
    · simp [cSuffixCost, cLoss, cFront, cNeighbor, smul_smul, ← sub_smul]
      congr 1; norm_num
    · simp [cSuffixCost, cLoss, cFront, smul_smul, ← sub_smul]
      congr 1; norm_num
    · simp [cSuffixCost, cLoss, cFront, smul_smul, ← sub_smul]
      congr 1; norm_num
    · simp [cSuffixCost, cLoss, cFront, smul_smul]
      congr 1; ring
  exact coeff_single_eq_sum_comps N (M0_loss_1 N) _ h0 h1 hu n

private lemma four_e2T2_sq {A : Type*} [CommRing A] (t x : A) :
    4 * (t ^ 2 * x) * (t ^ 2 * x) = t ^ 4 * (4 * (x * x)) := by ring

private lemma coeff_M0_loss_2 (N n : ℕ) :
    PowerSeries.coeff n (M0_loss_2 N) =
      ∑ w ∈ comps n, match w with
        | [x, y] => (cRatio x * cSuffixCost [x, y].reverse) • listWt N [x, y]
        | _ => 0 := by
  have h4 : PowerSeries.coeff n (4 * e2T2 N * e2T2 N) =
      ∑ w ∈ comps n, match w with
        | [0, 0] => (4 : ℚ) • (e N 2 * e N 2)
        | _ => 0 := by
    have heq : 4 * e2T2 N * e2T2 N = T N ^ 4 * PowerSeries.C ((4 : ℚ) • (e N 2 * e N 2)) := by
      rw [e2T2, four_e2T2_sq, ← map_ofNat PowerSeries.C 4, ← map_ofNat MvPolynomial.C 4,
        ← map_mul PowerSeries.C, ← map_mul PowerSeries.C, ← MvPolynomial.smul_eq_C_mul]
    rw [heq, coeff_T_pow_mul_C]
    have h4w : ∀ w : List ℕ, (match w with | [0, 0] => (4 : ℚ) • (e N 2 * e N 2) | _ => 0) =
        if w = [0, 0] then (4 : ℚ) • (e N 2 * e N 2) else 0 := by
      intro w
      rcases w with _ | ⟨a, _ | ⟨b, _ | c⟩⟩ <;> simp
      · cases a <;> cases b <;> simp
    simp_rw [h4w]
    rw [Finset.sum_ite_eq']
    rcases eq_or_ne n 4 with rfl | hn
    · have hmem : [0, 0] ∈ comps 4 := (mem_comps 4 [0, 0]).mpr (by simp)
      rw [if_pos hmem, if_pos rfl]
    · have hmem : [0, 0] ∉ comps n := fun h => by
        have hs := (mem_comps n [0, 0]).mp h
        simp at hs
        exact hn hs.symm
      rw [if_neg hmem, if_neg hn]
  have hY_0 : PowerSeries.coeff 0 (Y_loss N) = 0 := coeff_Y_loss N 0
  have hY_1 : PowerSeries.coeff 1 (Y_loss N) = 0 := coeff_Y_loss N 1
  have hY_u : ∀ y : ℕ, PowerSeries.coeff (y + 2) (Y_loss N) =
      (10 * ((y : ℚ) + 1) -
        (if y = 2 then 12 else if y = 1 then 12 else if y = 0 then 6 else 0)) • e N (y + 2) :=
    fun y => coeff_Y_loss N (y + 2)
  have hSk : ∀ m : ℕ, PowerSeries.coeff m (S_k_part N) =
      ∑ r ∈ comps m, match r with | [x] => ((x : ℚ) + 2) • e N (x + 2) | _ => 0 :=
    fun m => coeff_single_eq_sum_comps N (S_k_part N) _ (coeff_S_k_part N 0) (coeff_S_k_part N 1)
      (fun u => coeff_S_k_part N (u + 2)) m
  rw [M0_loss_2_eq, map_sub, coeff_mul_comps_nonempty N (Y_loss N) (S_k_part N) _ _ hY_0 hY_1 hY_u hSk n,
    h4, ← Finset.sum_sub_distrib]
  conv_lhs => rw [← sum_comps_reverse n]
  refine Finset.sum_congr rfl fun w _ => ?_
  rcases w with _ | ⟨x, _ | ⟨y, _ | ⟨z, tail⟩⟩⟩
  · simp
  · simp
  · simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    rw [smul_cRatio_listWt, listWt_cons, listWt_nil, mul_one]
    simp only [cSuffixCost, cFront, cNeighbor, List.headD_cons, List.drop_succ_cons,
      List.drop_zero, cLoss, smul_smul, smul_mul_assoc, mul_smul_comm]
    rcases y with _ | _ | _ | y <;> rcases x with _ | x <;>
      · norm_num
        repeat rw [if_neg (by omega)]
        try push_cast
        try rw [sub_zero]
        try (rw [← sub_smul]; norm_num)
        try (conv_lhs => arg 2; rw [mul_comm])
        try exact mul_comm _ _
        try rfl
        try (exact congrArg₂ (· • ·) (by ring) rfl)
  · rcases hrev : (x :: y :: z :: tail).reverse with _ | ⟨a, _ | ⟨b, _ | ⟨c, d⟩⟩⟩
    · have hl : (x :: y :: z :: tail).reverse.length = (x :: y :: z :: tail).length := List.length_reverse
      rw [hrev] at hl; simp at hl
    · have hl : (x :: y :: z :: tail).reverse.length = (x :: y :: z :: tail).length := List.length_reverse
      rw [hrev] at hl; simp at hl
    · have hl : (x :: y :: z :: tail).reverse.length = (x :: y :: z :: tail).length := List.length_reverse
      rw [hrev] at hl; simp at hl
    · simp only [List.reverse_cons] at hrev
      simp

private lemma coeff_G_mul_L_yz (N n : ℕ) :
    PowerSeries.coeff n (G_ser N * L_yz N) =
      ∑ w ∈ comps n, if 2 ≤ w.length then cSuffixCost w.reverse • listWt N w else 0 := by
  rw [mul_comm, L_yz_eq, sub_mul, mul_assoc (Y_loss N), mul_assoc (2 * e2T2 N)]
  have he2G : ∀ m : ℕ, PowerSeries.coeff m (e2T2 N * G_ser N) =
      ∑ r ∈ comps m, match r with | [] => 0 | z :: t => (if z = 0 then e N 2 else 0) * listWt N t :=
    fun m => coeff_mul_comps_nonempty N (e2T2 N) (G_ser N)
      (fun z => if z = 0 then e N 2 else 0) (listWt N)
      (coeff_e2T2 N 0) (coeff_e2T2 N 1)
      (fun z => by rw [coeff_e2T2]; cases z <;> simp)
      (fun k => by rw [G_ser, PowerSeries.coeff_mk]) m
  have h2e2_0 : PowerSeries.coeff 0 (2 * e2T2 N) = 0 := by
    rw [coeff_ofNat_mul, coeff_e2T2]
    simp
  have h2e2_1 : PowerSeries.coeff 1 (2 * e2T2 N) = 0 := by
    rw [coeff_ofNat_mul, coeff_e2T2]
    simp
  have h2e2_u : ∀ y : ℕ, PowerSeries.coeff (y + 2) (2 * e2T2 N) =
      if y = 0 then (2 : ℚ) • e N 2 else 0 := by
    intro y
    rw [coeff_ofNat_mul, coeff_e2T2]
    cases y <;> simp
  rw [map_sub,
    coeff_mul_comps_nonempty N (Y_loss N) (A_ser N * G_ser N) _ _
      (coeff_Y_loss N 0) (coeff_Y_loss N 1) (fun y => coeff_Y_loss N (y + 2)) (coeff_A_mul_G N) n,
    coeff_mul_comps_nonempty N (2 * e2T2 N) (e2T2 N * G_ser N) _ _
      h2e2_0 h2e2_1 h2e2_u he2G n,
    ← Finset.sum_sub_distrib]
  conv_rhs =>
    rw [← sum_comps_reverse n]
    arg 2; ext w
    rw [List.length_reverse, List.reverse_reverse, listWt_reverse]
  refine Finset.sum_congr rfl fun w _ => ?_
  cases w with
  | nil => simp
  | cons y r =>
    cases r with
    | nil => simp
    | cons z t =>
      have hlen : 2 ≤ (y :: z :: t).length := by simp
      rw [if_pos hlen]
      simp_rw [listWt_cons]
      have hsc : cSuffixCost (y :: z :: t) = cLoss y z := rfl
      rw [hsc]
      simp only [cLoss, smul_smul, smul_mul_assoc, mul_smul_comm, ← mul_assoc]
      rcases y with _ | _ | _ | y <;> rcases z with _ | z <;>
        · norm_num
          repeat rw [if_neg (by omega)]
          try rw [zero_mul]
          try rw [zero_mul]
          try rw [sub_zero]
          try push_cast
          try (rw [← sub_smul]; norm_num)
          try (congr 1; ring)

private lemma cSuffixCost_reverse_cons (x : ℕ) (r : List ℕ) (hr : 2 ≤ r.length) :
    cSuffixCost (x :: r).reverse = cSuffixCost r.reverse := by
  rcases hrev : r.reverse with _ | ⟨y, _ | ⟨z, t⟩⟩
  · have hl : r.reverse.length = r.length := List.length_reverse
    rw [hrev] at hl; simp at hl; omega
  · have hl : r.reverse.length = r.length := List.length_reverse
    rw [hrev] at hl; simp at hl; omega
  · simp [cSuffixCost, cFront, cNeighbor, hrev]

private lemma coeff_M0_loss_ge3 (N n : ℕ) :
    PowerSeries.coeff n (S_k_part N * G_ser N * L_yz N) =
      ∑ w ∈ comps n, if 3 ≤ w.length then
        match w with
        | [] => 0
        | x :: _ => (cRatio x * cSuffixCost w.reverse) • listWt N w
      else 0 := by
  rw [mul_assoc, coeff_mul_comps_nonempty N (S_k_part N) (G_ser N * L_yz N)
    (fun x => ((x : ℚ) + 2) • e N (x + 2))
    (fun r => if 2 ≤ r.length then cSuffixCost r.reverse • listWt N r else 0)
    (coeff_S_k_part N 0) (coeff_S_k_part N 1) (fun x => coeff_S_k_part N (x + 2))
    (coeff_G_mul_L_yz N) n]
  refine Finset.sum_congr rfl fun w _ => ?_
  cases w with
  | nil => simp
  | cons x r =>
    dsimp only
    by_cases hr : 2 ≤ r.length
    · have hw : 3 ≤ (x :: r).length := by simp; omega
      rw [if_pos hr, if_pos hw, smul_mul_smul_comm, smul_cRatio_listWt,
        cSuffixCost_reverse_cons x r hr]
    · have hw : ¬ 3 ≤ (x :: r).length := by simp; omega
      rw [if_neg hr, if_neg hw, mul_zero]

private noncomputable def M0_total (N : ℕ) : PowerSeries (R N) :=
  2 + M0_pref_1 N + M0_pref_2 N * G_ser N - M0_loss_1 N - M0_loss_2 N -
    S_k_part N * G_ser N * L_yz N

private lemma coeff_M0_total (N n : ℕ) :
    PowerSeries.coeff n (M0_total N) = ∑ w ∈ comps n, cOrdinary w • listWt N w := by
  have h2 : PowerSeries.coeff n (2 : PowerSeries (R N)) =
      ∑ w ∈ comps n, if w = [] then (2 : R N) else 0 := by
    have hc2 : (2 : PowerSeries (R N)) = PowerSeries.C (2 : R N) := (map_ofNat PowerSeries.C 2).symm
    rw [hc2, PowerSeries.coeff_C]
    cases n with
    | zero => simp [comps]
    | succ n =>
      rw [if_neg (Nat.succ_ne_zero n)]
      symm
      refine Finset.sum_eq_zero fun w hw => ?_
      cases w with
      | nil => exact absurd ((mem_comps (n + 1) []).mp hw) (by simp)
      | cons _ _ => simp
  rw [M0_total, map_sub, map_sub, map_sub, map_add, map_add, h2, coeff_M0_pref_1,
    coeff_M0_pref_2_mul_G, coeff_M0_loss_1, coeff_M0_loss_2, coeff_M0_loss_ge3]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rcases w with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩
  · dsimp only
    simp [cOrdinary, cRatio, cPref, cGain, cSuffixCost, cLoss, cFront, cNeighbor, listWt]
    rw [show (2 : R N) = (2 : ℚ) • (1 : R N) by
      rw [MvPolynomial.smul_eq_C_mul, mul_one, map_ofNat]]
    congr 1
    norm_num
  · dsimp only
    simp [cOrdinary, cFront, ← sub_smul, ← mul_sub]
  · dsimp only
    simp [cOrdinary, cFront, ← sub_smul, ← mul_sub]
  · dsimp only
    simp [cOrdinary, cFront, List.length_cons, ← sub_smul, ← mul_sub]

private noncomputable def M1_inner (N : ℕ) : PowerSeries (R N) :=
  M1_gain N * G_ser N - M1_loss_1 N - G_ser N * L_yz N

private noncomputable def M1_total (N : ℕ) : PowerSeries (R N) :=
  T N * PowerSeries.C (e N 1) * M1_inner N

private lemma coeff_M1_gain_mul_G (N n : ℕ) :
    PowerSeries.coeff n (M1_gain N * G_ser N) =
      ∑ w ∈ comps n, match w with | [] => 0 | x :: r => cSingleGain x • listWt N (x :: r) := by
  have h0 : PowerSeries.coeff 0 (M1_gain N) = 0 := by
    rw [M1_gain, map_add, coeff_ofNat_mul, coeff_ofNat_mul, coeff_S_u_wt, coeff_A_ser]
    simp
  have h1 : PowerSeries.coeff 1 (M1_gain N) = 0 := by
    rw [M1_gain, map_add, coeff_ofNat_mul, coeff_ofNat_mul, coeff_S_u_wt, coeff_A_ser]
    simp
  have hu : ∀ x : ℕ, PowerSeries.coeff (x + 2) (M1_gain N) =
      (cSingleGain x * ((x : ℚ) + 1)) • e N (x + 2) := by
    intro x
    rw [M1_gain, map_add, coeff_ofNat_mul, coeff_ofNat_mul, coeff_S_u_wt, coeff_A_ser,
      smul_smul, smul_smul, ← add_smul]
    congr 1
    simp only [cSingleGain]
    ring
  rw [coeff_mul_comps_nonempty N (M1_gain N) (G_ser N) _ (listWt N) h0 h1 hu
    (fun k => by rw [G_ser, PowerSeries.coeff_mk]) n]
  refine Finset.sum_congr rfl fun w _ => ?_
  cases w with
  | nil => rfl
  | cons x r =>
    dsimp only
    rw [listWt_cons]
    conv_lhs => rw [mul_smul, smul_mul_assoc]

private lemma coeff_M1_loss_1 (N n : ℕ) :
    PowerSeries.coeff n (M1_loss_1 N) =
      ∑ w ∈ comps n, match w with
        | [x] => cSuffixCost [x].reverse • listWt N [x]
        | _ => 0 := by
  have h0 : PowerSeries.coeff 0 (M1_loss_1 N) = 0 := by
    rw [M1_loss_1, map_sub, map_add, map_add, coeff_ofNat_mul, coeff_ofNat_mul, coeff_ofNat_mul,
      coeff_ofNat_mul, coeff_A_ser, coeff_e2T2, coeff_e3T3, coeff_e4T4]
    simp
  have h1 : PowerSeries.coeff 1 (M1_loss_1 N) = 0 := by
    rw [M1_loss_1, map_sub, map_add, map_add, coeff_ofNat_mul, coeff_ofNat_mul, coeff_ofNat_mul,
      coeff_ofNat_mul, coeff_A_ser, coeff_e2T2, coeff_e3T3, coeff_e4T4]
    simp
  have hu : ∀ u : ℕ, PowerSeries.coeff (u + 2) (M1_loss_1 N) =
      cSuffixCost [u].reverse • listWt N [u] := by
    intro u
    rw [listWt_cons, listWt_nil, mul_one, ← mul_smul, M1_loss_1, map_sub, map_add, map_add,
      coeff_ofNat_mul, coeff_ofNat_mul, coeff_ofNat_mul, coeff_ofNat_mul,
      coeff_A_ser, coeff_e2T2, coeff_e3T3, coeff_e4T4]
    rcases u with _ | _ | _ | u
    · simp [cSuffixCost, cLoss, cFront, cNeighbor, ← sub_smul]
      congr 1; norm_num
    · simp [cSuffixCost, cLoss, cFront, smul_smul, ← sub_smul]
      congr 1; norm_num
    · simp [cSuffixCost, cLoss, cFront, smul_smul, ← sub_smul]
      congr 1; norm_num
    · simp [cSuffixCost, cLoss, cFront, smul_smul]
      congr 1; ring
  exact coeff_single_eq_sum_comps N (M1_loss_1 N) _ h0 h1 hu n

private lemma coeff_M1_inner (N n : ℕ) :
    PowerSeries.coeff n (M1_inner N) = ∑ w ∈ comps n, cWithOne w • listWt N w := by
  rw [M1_inner, map_sub, map_sub, coeff_M1_gain_mul_G, coeff_M1_loss_1, coeff_G_mul_L_yz,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rcases w with _ | ⟨x, _ | ⟨y, t⟩⟩
  · simp [cWithOne, cSingleGain, cSuffixCost, cLoss, cFront, cNeighbor]
  · simp [cWithOne, cFront, ← sub_smul]
  · simp [cWithOne, cFront, ← sub_smul]

private lemma coeff_M1_total (N n : ℕ) :
    PowerSeries.coeff n (M1_total N) =
      if n = 0 then 0 else e N 1 * ∑ w ∈ comps (n - 1), cWithOne w • listWt N w := by
  rw [M1_total, mul_assoc, coeff_T_mul]
  cases n with
  | zero => simp
  | succ m =>
    dsimp only
    rw [PowerSeries.coeff_C_mul, coeff_M1_inner]
    simp

private noncomputable def R_H1_raw (N : ℕ) : PowerSeries (R N) :=
  PowerSeries.mk fun n => ∑ l : Nat.Partition n, cCoeff l • eProd N l

private lemma R_H1_raw_eq (N : ℕ) : R_H1_raw N = M0_total N + M1_total N := by
  apply PowerSeries.ext
  intro n
  rw [R_H1_raw, PowerSeries.coeff_mk, map_add, coeff_M0_total, coeff_M1_total,
    sum_partition_eq_sum_comps]

private lemma D_mul_R_sub_F_small (N : ℕ) :
    D N * (R_H1_raw N - F_small N) = N_t N := by
  rw [R_H1_raw_eq, M0_total, M1_total, F_small]
  have hmain := poly_part3 (T N) (E N) (E' N) (E'' N)
    (PowerSeries.C (e N 1)) (PowerSeries.C (e N 2)) (PowerSeries.C (e N 3))
    (PowerSeries.C (e N 4)) (G_ser N) (D_mul_G N)
  dsimp only at hmain
  rw [N_t]
  simp only [map_mul, map_pow]
  exact hmain

/-! ## Part 4: Conclusion -/

private lemma coeff_F_small_gt (N k : ℕ) (hk : 5 ≤ k) :
    PowerSeries.coeff k (F_small N) = 0 := by
  have hk4 : k = (k - 4) + 4 := by omega
  have h4 : PowerSeries.coeff k (T N ^ 4 *
      (12 * PowerSeries.C (e N 4) + 4 * (PowerSeries.C (e N 1) * PowerSeries.C (e N 3)) +
        2 * PowerSeries.C (e N 2) ^ 2)) = 0 := by
    rw [hk4, coeff_T_pow_mul 4 (k - 4), map_add, map_add,
      coeff_ofNat_mul, coeff_ofNat_mul, coeff_ofNat_mul,
      ← PowerSeries.C.map_mul, ← PowerSeries.C.map_pow,
      PowerSeries.coeff_C, PowerSeries.coeff_C, PowerSeries.coeff_C]
    simp [show k - 4 ≠ 0 by omega]
  have hc2 : PowerSeries.coeff k (2 : PowerSeries (R N)) = 0 := by
    have h2 : (2 : PowerSeries (R N)) = PowerSeries.C (2 : R N) := (map_ofNat PowerSeries.C 2).symm
    rw [h2, PowerSeries.coeff_C, if_neg (by omega)]
  rw [F_small, map_add, map_add, coeff_ofNat_mul, coeff_e2T2, hc2, h4]
  rcases k with _ | _ | _ | _ | _ | k
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp

private lemma h1_thm : OMA.R_arxiv_2405_01166_R1.H1 := by
  intro a ha
  let N := a + 5
  change chromSymm (theta a 3 3) N = ∑ l : Nat.Partition N, cCoeff l • eProd N l
  have hDL : D N * L N = D N * (R_H1_raw N - F_small N) :=
    (D_mul_L N).trans (D_mul_R_sub_F_small N).symm
  have hLR : L N = R_H1_raw N - F_small N := (isUnit_D N).mul_left_cancel hDL
  have hcoeff := congrArg (PowerSeries.coeff (a + 5)) hLR
  rw [coeff_L N a ha, map_sub, R_H1_raw, PowerSeries.coeff_mk, coeff_F_small_gt N (a + 5) (by omega),
    sub_zero] at hcoeff
  exact hcoeff

end OMA.P_arxiv_2405_01166_R1_H1

theorem OMA.solution : OMA.R_arxiv_2405_01166_R1.H1 :=
  OMA.P_arxiv_2405_01166_R1_H1.h1_thm
