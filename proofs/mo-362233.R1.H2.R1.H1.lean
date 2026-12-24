import OMAReductions.R_mo_362233_R1_H2_R1

open PowerSeries

namespace MO362233Alg

section Basic
variable {R : Type*} [CommRing R]

/-- The operator `q ↦ 2 z q' - N q`, written on coefficients. -/
noncomputable def g (N : ℕ) (q : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun j => (2 * (j : R) - N) * coeff j q

/-- `qs S n` is the series `q_{n+1}` of the notes. -/
noncomputable def qs (S : R⟦X⟧) : ℕ → R⟦X⟧
  | 0 => S
  | n + 1 => S * g (n + 1) (qs S n)

/-- All coefficients of `q_{n+1}` above degree `n+1` vanish for `n ≥ n₀`. -/
def Rel (n₀ : ℕ) (S : R⟦X⟧) : Prop :=
  ∀ n, n₀ ≤ n → ∀ j, n + 1 < j → coeff j (qs S n) = 0

@[simp] lemma coeff_g (N j : ℕ) (q : R⟦X⟧) :
    coeff j (g N q) = (2 * (j : R) - N) * coeff j q := by
  simp [g]

lemma g_eq (N : ℕ) (q : R⟦X⟧) :
    g N q = 2 * (X * PowerSeries.derivative R q) - (N : R⟦X⟧) * q := by
  ext j
  have h2 : (2 : R⟦X⟧) = C (2 : R) := (map_ofNat C 2).symm
  have hN : (N : R⟦X⟧) = C (N : R) := by simp
  rw [coeff_g, map_sub, h2, hN, coeff_C_mul, coeff_C_mul]
  cases j with
  | zero => simp
  | succ j => rw [coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring

lemma g_add (N : ℕ) (p q : R⟦X⟧) : g N (p + q) = g N p + g N q := by
  ext j; simp [mul_add]

lemma map_qs {T : Type*} [CommRing T] (φ : R →+* T) (S : R⟦X⟧) (n : ℕ) :
    qs (PowerSeries.map φ S) n = PowerSeries.map φ (qs S n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [qs, map_mul, ih]
    congr 1
    ext j
    simp [map_ofNat]

lemma Rel.map {T : Type*} [CommRing T] (φ : R →+* T) {S : R⟦X⟧} {n₀ : ℕ} (h : Rel n₀ S) :
    Rel n₀ (PowerSeries.map φ S) := by
  intro n hn j hj
  rw [map_qs, coeff_map, h n hn j hj, map_zero]

lemma coeff_zero_qs {S : R⟦X⟧} (h : coeff 0 S = 1) (n : ℕ) :
    coeff 0 (qs S n) = (-1) ^ n * (n.factorial : R) := by
  induction n with
  | zero => simpa [qs] using h
  | succ n ih =>
    have hm : ∀ a b : R⟦X⟧, coeff 0 (a * b) = coeff 0 a * coeff 0 b := fun a b => by
      simp [coeff_mul]
    rw [qs, hm, h, coeff_g, ih, Nat.factorial_succ]
    push_cast; ring

end Basic

section Field
lemma coe_nat' {R : Type*} [CommRing R] (n : ℕ) :
    (((n : ℕ) : Polynomial R) : R⟦X⟧) = (n : R⟦X⟧) :=
  map_natCast (Polynomial.coeToPowerSeries.ringHom (R := R)) n

lemma coe_two' {R : Type*} [CommRing R] : ((2 : Polynomial R) : R⟦X⟧) = 2 :=
  map_ofNat (Polynomial.coeToPowerSeries.ringHom (R := R)) 2

open Polynomial in
/-- Polynomial version of `g`. -/
noncomputable def gp {R : Type*} [CommRing R] (N : ℕ) (p : Polynomial R) : Polynomial R :=
  2 * (Polynomial.X * Polynomial.derivative p) - (N : Polynomial R) * p

lemma coeff_gp {R : Type*} [CommRing R] (N j : ℕ) (p : Polynomial R) :
    (gp N p).coeff j = (2 * (j : R) - N) * p.coeff j := by
  have h2 : (2 : Polynomial R) = Polynomial.C (2 : R) := (map_ofNat Polynomial.C 2).symm
  have hN : (N : Polynomial R) = Polynomial.C (N : R) := by simp
  rw [gp, Polynomial.coeff_sub, h2, hN, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  cases j with
  | zero => simp
  | succ j => rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; push_cast; ring

lemma g_coe {R : Type*} [CommRing R] (N : ℕ) (p : Polynomial R) :
    g N (p : R⟦X⟧) = (gp N p : R⟦X⟧) := by
  ext j; rw [coeff_g, Polynomial.coeff_coe, Polynomial.coeff_coe, coeff_gp]

variable {K : Type*} [Field K] [CharZero K]

lemma pole {S : K⟦X⟧} {u v v₁ : Polynomial K} {y : K} {μ : ℕ} (hS : S * (v : K⟦X⟧) = u)
    (hy : y ≠ 0) (hv : v = (Polynomial.X - Polynomial.C y) ^ (μ + 1) * v₁)
    (hv₁ : v₁.eval y ≠ 0) (hu : u.eval y ≠ 0) (n : ℕ) :
    ∃ (e : ℕ) (w h : Polynomial K), w.eval y ≠ 0 ∧ h.eval y ≠ 0 ∧
      qs S n * (((Polynomial.X - Polynomial.C y) ^ (e + 1) * w : Polynomial K) : K⟦X⟧) = h := by
  induction n with
  | zero => exact ⟨μ, v₁, u, hv₁, hu, by rw [← hv]; exact hS⟩
  | succ n ih =>
    obtain ⟨e, w, h, hw, hh, H⟩ := ih
    set L : Polynomial K := Polynomial.X - Polynomial.C y with hL
    have hLy : L.eval y = 0 := by simp [hL]
    have hdL : Polynomial.derivative L = 1 := by simp [hL]
    set E : Polynomial K := ((e : Polynomial K) + 1) * w + L * Polynomial.derivative w with hE
    set k : Polynomial K := 2 * (Polynomial.X * (Polynomial.derivative h * (L * w) - h * E))
      - ((n + 1 : ℕ) : Polynomial K) * (h * (L * w)) with hk
    refine ⟨μ + e + 2, v₁ * w ^ 2, u * k, ?_, ?_, ?_⟩
    · simp [hv₁, hw]
    · have : k.eval y = -(2 * (y * (h.eval y * ((e + 1) * w.eval y)))) := by
        simp [hk, hE, hLy]
      rw [Polynomial.eval_mul, this]
      have he : (e : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero e
      simp [hu, hy, hh, hw, he]
    · have H' := congrArg (PowerSeries.derivative K) H
      have hD : Polynomial.derivative (L ^ (e + 1) * w) = L ^ e * E := by
        rw [Polynomial.derivative_mul, Polynomial.derivative_pow, hdL, hE]
        simp only [Nat.add_sub_cancel, map_natCast, mul_one]
        push_cast; ring
      rw [Derivation.leibniz, PowerSeries.derivative_coe, PowerSeries.derivative_coe, hD] at H'
      simp only [smul_eq_mul, Polynomial.coe_mul, Polynomial.coe_pow] at H' H
      have hk' : (k : K⟦X⟧) = 2 * (X * (((Polynomial.derivative h : Polynomial K) : K⟦X⟧) *
          ((L : K⟦X⟧) * (w : K⟦X⟧)) - (h : K⟦X⟧) * (E : K⟦X⟧)))
          - ((n + 1 : ℕ) : K⟦X⟧) * ((h : K⟦X⟧) * ((L : K⟦X⟧) * (w : K⟦X⟧))) := by
        rw [hk]
        simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_X, coe_two', coe_nat']
      rw [hv] at hS
      simp only [Polynomial.coe_mul, Polynomial.coe_pow] at hS ⊢
      rw [qs, g_eq, hk', ← hS]
      linear_combination S * (L : K⟦X⟧) ^ (μ + 1) * (v₁ : K⟦X⟧) *
        (2 * X * ((L : K⟦X⟧) * (w : K⟦X⟧)) * H' - 2 * X * (E : K⟦X⟧) * H
          - ((n + 1 : ℕ) : K⟦X⟧) * ((L : K⟦X⟧) * (w : K⟦X⟧)) * H)

omit [CharZero K] in
lemma Rel.poly {S : K⟦X⟧} {n₀ : ℕ} (hr : Rel n₀ S) (n : ℕ) (hn : n₀ ≤ n) :
    ∃ p : Polynomial K, p.natDegree ≤ n + 1 ∧ (p : K⟦X⟧) = qs S n := by
  have key : ((trunc (n + 2) (qs S n) : Polynomial K) : K⟦X⟧) = qs S n := by
    ext j
    rw [Polynomial.coeff_coe, coeff_trunc]
    split_ifs with h
    · rfl
    · exact (hr n hn j (by omega)).symm
  exact ⟨_, Nat.lt_succ_iff.mp (natDegree_trunc_lt _ _), key⟩

lemma top_coeff {S : K⟦X⟧} {s : Polynomial K} (hs : (s : K⟦X⟧) = S) (hd : 1 ≤ s.natDegree)
    (n : ℕ) : ∃ P : Polynomial K, (P : K⟦X⟧) = qs S n ∧ P.natDegree ≤ (n + 1) * s.natDegree ∧
      P.coeff ((n + 1) * s.natDegree) ≠ 0 := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hd
  induction n with
  | zero => exact ⟨s, hs, by simp, by simpa using hs0⟩
  | succ n ih =>
    obtain ⟨P, hP, hdeg, hc⟩ := ih
    have hG : (gp (n + 1) P).natDegree ≤ (n + 1) * s.natDegree := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [coeff_gp, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hN), mul_zero]
    have e : (n + 1 + 1) * s.natDegree = s.natDegree + (n + 1) * s.natDegree := by ring
    refine ⟨s * gp (n + 1) P, ?_, ?_, ?_⟩
    · rw [qs, Polynomial.coe_mul, hs, ← hP, g_coe]
    · rw [e]; exact (Polynomial.natDegree_mul_le).trans (by omega)
    · rw [e, Polynomial.coeff_mul_add_eq_of_natDegree_le le_rfl hG, coeff_gp]
      refine mul_ne_zero (by simpa using hs0) (mul_ne_zero ?_ hc)
      have : (2 * (((n + 1) * s.natDegree : ℕ) : K) - ((n + 1 : ℕ) : K)) =
          (((n + 1) * (2 * s.natDegree - 1) : ℕ) : K) := by
        rw [Nat.cast_mul (n + 1) (2 * s.natDegree - 1), Nat.cast_sub (by omega)]
        push_cast; ring
      rw [this, Nat.cast_ne_zero]
      exact Nat.mul_ne_zero (by omega) (by omega)

/-- Step (a): over an algebraically closed field the relations force the signature. -/
theorem field_case [IsAlgClosed K] {S : K⟦X⟧} {n₀ : ℕ} (h0 : coeff 0 S = 1) (hr : Rel n₀ S) :
    ∀ j, 2 ≤ j → coeff j S = 0 := by
  obtain ⟨p, -, hp⟩ := hr.poly n₀ le_rfl
  obtain ⟨r, -, hrr⟩ := hr.poly (n₀ + 1) (by omega)
  set G := gp (n₀ + 1) p with hG
  have hSG : S * (G : K⟦X⟧) = r := by rw [hrr, qs, ← hp, g_coe]
  have hG0 : G ≠ 0 := by
    intro h
    have h1 := congrArg (fun q => Polynomial.coeff q 0) h
    simp only [hG, coeff_gp, Polynomial.coeff_zero] at h1
    rw [← Polynomial.coeff_coe, hp, coeff_zero_qs h0] at h1
    have h2 : ((n₀ + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n₀
    have h3 : ((n₀.factorial : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n₀
    have h4 : ((-1 : K)) ^ n₀ ≠ 0 := pow_ne_zero _ (by simp)
    simp only [Nat.cast_zero, mul_zero, zero_sub] at h1
    exact mul_ne_zero (neg_ne_zero.mpr h2) (mul_ne_zero h4 h3) h1
  classical
  set d := EuclideanDomain.gcd G r with hd
  obtain ⟨v, hv⟩ : d ∣ G := EuclideanDomain.gcd_dvd_left G r
  obtain ⟨u, hu⟩ : d ∣ r := EuclideanDomain.gcd_dvd_right G r
  have hd0 : d ≠ 0 := by rintro h; rw [h, zero_mul] at hv; exact hG0 hv
  obtain ⟨a, b, hab⟩ : ∃ a b, v * a + u * b = 1 := by
    refine ⟨EuclideanDomain.gcdA G r, EuclideanDomain.gcdB G r, mul_left_cancel₀ hd0 ?_⟩
    have := EuclideanDomain.gcd_eq_gcd_ab G r
    rw [← hd] at this
    linear_combination -this - EuclideanDomain.gcdA G r * hv - EuclideanDomain.gcdB G r * hu
  have hSv : S * (v : K⟦X⟧) = u := by
    have hd0' : (d : K⟦X⟧) ≠ 0 := by simpa using hd0
    apply mul_left_cancel₀ hd0'
    rw [← Polynomial.coe_mul d u, ← hu, ← hSG]
    conv_rhs => rw [hv]
    rw [Polynomial.coe_mul]; ring
  have hv0 : v ≠ 0 := by rintro rfl; exact hG0 (by rw [hv, mul_zero])
  have hvdeg : v.degree = 0 := by
    by_contra hne
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root v hne
    have huy : u.eval y ≠ 0 := by
      intro h
      have := congrArg (Polynomial.eval y) hab
      simp [hy.eq_zero, h] at this
    have hy0 : y ≠ 0 := by
      rintro rfl
      apply huy
      have h1 := congrArg (coeff 0) hSv
      rw [Polynomial.coeff_coe] at h1
      rw [← Polynomial.coeff_zero_eq_eval_zero, ← h1]
      have h2 : v.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero]; exact hy
      simp [coeff_mul, h2]
    obtain ⟨v₁, hv₁, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd v hv0 y
    have hpos : 0 < v.rootMultiplicity y := (Polynomial.rootMultiplicity_pos hv0).mpr hy
    obtain ⟨μ, hμ⟩ : ∃ μ, v.rootMultiplicity y = μ + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    rw [hμ] at hv₁
    have hv₁y : v₁.eval y ≠ 0 := fun h => hnd (Polynomial.dvd_iff_isRoot.mpr h)
    obtain ⟨e, w, h, hw, hh, H⟩ := pole hSv hy0 hv₁ hv₁y huy n₀
    rw [← hp, ← Polynomial.coe_mul, Polynomial.coe_inj] at H
    apply hh
    rw [← H]; simp
  obtain ⟨c, hc⟩ : ∃ c, v = Polynomial.C c := ⟨_, Polynomial.eq_C_of_degree_eq_zero hvdeg⟩
  have hc0 : c ≠ 0 := by rintro rfl; exact hv0 (by simpa using hc)
  have hs : ((Polynomial.C c⁻¹ * u : Polynomial K) : K⟦X⟧) = S := by
    rw [Polynomial.coe_mul, ← hSv, hc, Polynomial.coe_C, Polynomial.coe_C]
    have : (C c⁻¹ : K⟦X⟧) * C c = 1 := by rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
    linear_combination S * this
  set s := Polynomial.C c⁻¹ * u with hsdef
  intro j hj
  by_contra hne
  have hjd : j ≤ s.natDegree := by
    apply Polynomial.le_natDegree_of_ne_zero
    rwa [← Polynomial.coeff_coe, hs]
  obtain ⟨P, hP, -, hc'⟩ := top_coeff hs (by omega) n₀
  apply hc'
  rw [← Polynomial.coeff_coe, hP]
  apply hr n₀ le_rfl
  nlinarith

/-- Polynomial version of `qs`. -/
noncomputable def qp {R : Type*} [CommRing R] (s : Polynomial R) : ℕ → Polynomial R
  | 0 => s
  | n + 1 => s * gp (n + 1) (qp s n)

lemma qp_coe {R : Type*} [CommRing R] (s : Polynomial R) (n : ℕ) :
    ((qp s n : Polynomial R) : R⟦X⟧) = qs (s : R⟦X⟧) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [qp, qs, Polynomial.coe_mul, ← ih, g_coe]

omit [CharZero K] in
lemma gp_eval (N : ℕ) (p : Polynomial K) (y : K) :
    (gp N p).eval y = 2 * (y * (Polynomial.derivative p).eval y) - N * p.eval y := by
  simp [gp]

lemma no_common_root {b y : K} (hb : b ≠ 0) {s : Polynomial K}
    (hs : s = 1 + Polynomial.C b * Polynomial.X) (n₀ : ℕ)
    (h : ∀ n, n₀ ≤ n → (gp (n + 1) (qp s n)).eval y = 0) : False := by
  have hs0 : s.coeff 0 = 1 := by simp [hs]
  have hds : Polynomial.derivative s = Polynomial.C b := by simp [hs]
  have hQ0 : ∀ n, (qp s n).coeff 0 = (-1) ^ n * (n.factorial : K) := fun n => by
    rw [← Polynomial.coeff_coe, qp_coe, coeff_zero_qs (by rw [Polynomial.coeff_coe, hs0])]
  have hQ0' : ∀ n, (qp s n).coeff 0 ≠ 0 := fun n => by
    rw [hQ0]
    exact mul_ne_zero (pow_ne_zero _ (by simp)) (by exact_mod_cast Nat.factorial_ne_zero n)
  have hy : y ≠ 0 := by
    rintro rfl
    have h1 := h n₀ le_rfl
    rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_gp] at h1
    have h2 : ((n₀ + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n₀
    simp only [Nat.cast_zero, mul_zero, zero_sub] at h1
    exact mul_ne_zero (neg_ne_zero.mpr h2) (hQ0' n₀) h1
  by_cases hsy : s.eval y = 0
  · have key : ∀ n, ∃ r : Polynomial K, qp s n = s * r ∧ r.eval y ≠ 0 := by
      intro n
      induction n with
      | zero => exact ⟨1, by simp [qp], by simp⟩
      | succ n ih =>
        obtain ⟨r, hr, hry⟩ := ih
        refine ⟨gp (n + 1) (qp s n), rfl, ?_⟩
        rw [gp_eval, hr]
        simp [hds, hsy, hy, hb, hry]
    obtain ⟨r, hr, hry⟩ := key n₀
    have h1 := h n₀ le_rfl
    rw [gp_eval, hr] at h1
    simp [hds, hsy, hy, hb, hry] at h1
  · set L : Polynomial K := Polynomial.X - Polynomial.C y with hL
    have hdL : Polynomial.derivative L = 1 := by simp [hL]
    have hLp : Prime L := Polynomial.prime_X_sub_C y
    have hL0 : L ≠ 0 := hLp.ne_zero
    have hLs : ¬ L ∣ s := fun hh => hsy (Polynomial.dvd_iff_isRoot.mp hh)
    have hLX : ¬ L ∣ Polynomial.X := fun hh => hy (by simpa using Polynomial.dvd_iff_isRoot.mp hh)
    have key : ∀ j n, n₀ + 1 ≤ n → L ^ (j + 1) ∣ qp s n := by
      intro j
      induction j with
      | zero =>
        intro n hn
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [zero_add, pow_one, qp]
        exact Dvd.dvd.mul_left (Polynomial.dvd_iff_isRoot.mpr (h m (by omega))) _
      | succ j ih =>
        intro n hn
        have h1 : L ^ (j + 1) ∣ s * gp (n + 1) (qp s n) := ih (n + 1) (by omega)
        have h2 : L ^ (j + 1) ∣ gp (n + 1) (qp s n) :=
          (hLp.coprime_iff_not_dvd.mpr hLs).pow_left.dvd_of_dvd_mul_left h1
        have h3 : L ^ (j + 1) ∣ 2 * (Polynomial.X * Polynomial.derivative (qp s n)) := by
          have := dvd_add h2 ((ih n hn).mul_left ((n + 1 : ℕ) : Polynomial K))
          rwa [gp, sub_add_cancel] at this
        have h4 : L ^ (j + 1) ∣ Polynomial.derivative (qp s n) := by
          have h5 : L ^ (j + 1) ∣ Polynomial.X * Polynomial.derivative (qp s n) := by
            have := h3.mul_left (Polynomial.C (2⁻¹ : K))
            rwa [← mul_assoc, ← map_ofNat Polynomial.C 2, ← map_mul,
              inv_mul_cancel₀ (two_ne_zero), map_one, one_mul] at this
          exact (hLp.coprime_iff_not_dvd.mpr hLX).pow_left.dvd_of_dvd_mul_left h5
        obtain ⟨q, hq⟩ := ih n hn
        have h6 : L ∣ q := by
          rw [hq, Polynomial.derivative_mul, Polynomial.derivative_pow, hdL, Nat.add_sub_cancel,
            mul_one] at h4
          obtain ⟨t, ht⟩ := h4
          have hc : ((j + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
          have h8 : Polynomial.C ((j + 1 : ℕ) : K) * q = L * (t - Polynomial.derivative q) := by
            apply mul_left_cancel₀ (pow_ne_zero j hL0)
            linear_combination ht
          refine ⟨Polynomial.C (((j + 1 : ℕ) : K)⁻¹) * (t - Polynomial.derivative q), ?_⟩
          have h9 : Polynomial.C (((j + 1 : ℕ) : K)⁻¹) * Polynomial.C ((j + 1 : ℕ) : K) = 1 := by
            rw [← map_mul, inv_mul_cancel₀ hc, map_one]
          linear_combination Polynomial.C (((j + 1 : ℕ) : K)⁻¹) * h8 - q * h9
        rw [hq, pow_succ L (j + 1)]
        exact mul_dvd_mul_left _ h6
    have hz : qp s (n₀ + 1) = 0 := by
      by_contra hne
      have := Polynomial.natDegree_le_of_dvd (key (qp s (n₀ + 1)).natDegree _ le_rfl) hne
      rw [Polynomial.natDegree_pow, hL, Polynomial.natDegree_X_sub_C] at this
      omega
    exact hQ0' (n₀ + 1) (by rw [hz]; simp)

/-- Step (b): the linearised relations at `1 + b X` have no solution of order at least two. -/
theorem lin_case [IsAlgClosed K] {b : K} (hb : b ≠ 0) {S₀ σ : K⟦X⟧} (hS : S₀ = 1 + C b * X)
    {n₀ : ℕ} (h0 : coeff 0 σ = 0) (h1 : coeff 1 σ = 0) (d : ℕ → K⟦X⟧)
    (hd : ∀ n, d (n + 1) = S₀ * g (n + 1) (d n) + σ * g (n + 1) (qs S₀ n))
    (hr : ∀ n, n₀ ≤ n → ∀ j, n + 1 < j → coeff j (d n) = 0) : σ = 0 := by
  set s : Polynomial K := 1 + Polynomial.C b * Polynomial.X with hs
  have hsS : (s : K⟦X⟧) = S₀ := by
    rw [hS, hs, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_one, Polynomial.coe_C,
      Polynomial.coe_X]
  have hsdeg : s.natDegree = 1 := by
    have : s = Polynomial.C b * Polynomial.X + Polynomial.C 1 := by rw [hs, map_one, add_comm]
    rw [this, Polynomial.natDegree_linear hb]
  have hD : ∀ n, n₀ ≤ n → ∃ p : Polynomial K, p.natDegree ≤ n + 1 ∧ (p : K⟦X⟧) = d n := by
    intro n hn
    have key : ((trunc (n + 2) (d n) : Polynomial K) : K⟦X⟧) = d n := by
      ext j
      rw [Polynomial.coeff_coe, coeff_trunc]
      split_ifs with h
      · rfl
      · exact (hr n hn j (by omega)).symm
    exact ⟨_, Nat.lt_succ_iff.mp (natDegree_trunc_lt _ _), key⟩
  have hE : ∀ n, n₀ ≤ n → ∃ e : Polynomial K, e.natDegree ≤ n + 2 ∧
      σ * ((gp (n + 1) (qp s n) : Polynomial K) : K⟦X⟧) = e := by
    intro n hn
    obtain ⟨p, hp, hp'⟩ := hD n hn
    obtain ⟨q, hq, hq'⟩ := hD (n + 1) (by omega)
    refine ⟨q - s * gp (n + 1) p, ?_, ?_⟩
    · refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by omega) ?_)
      refine Polynomial.natDegree_mul_le.trans ?_
      have : (gp (n + 1) p).natDegree ≤ n + 1 := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        rw [coeff_gp, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hN), mul_zero]
      omega
    · rw [Polynomial.coe_sub, Polynomial.coe_mul, hq', hd n, hsS, ← g_coe, ← g_coe, qp_coe, hsS, hp']
      ring
  let J : Ideal (Polynomial K) :=
    { carrier := {p | ∃ e : Polynomial K, σ * (p : K⟦X⟧) = e}
      add_mem' := by
        rintro p q ⟨e, he⟩ ⟨f, hf⟩
        exact ⟨e + f, by rw [Polynomial.coe_add, Polynomial.coe_add, mul_add, he, hf]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c p ⟨e, he⟩
        exact ⟨c * e, by rw [smul_eq_mul, Polynomial.coe_mul, Polynomial.coe_mul, ← he]; ring⟩ }
  obtain ⟨p, hp⟩ := (IsPrincipalIdealRing.principal J).principal
  have hp1 : p.degree = 0 := by
    by_contra hne
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root p hne
    refine no_common_root hb hs n₀ (y := y) fun n hn => ?_
    obtain ⟨e, -, he⟩ := hE n hn
    have hm : gp (n + 1) (qp s n) ∈ J := ⟨e, he⟩
    rw [hp] at hm
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hm
    rw [ht, Polynomial.eval_mul, hy.eq_zero, zero_mul]
  have h1J : (1 : Polynomial K) ∈ J := by
    have : IsUnit p := Polynomial.isUnit_iff_degree_eq_zero.mpr hp1
    have hpJ : p ∈ J := by rw [hp]; exact Submodule.mem_span_singleton_self p
    rw [Ideal.eq_top_of_isUnit_mem J hpJ this]
    trivial
  obtain ⟨τ, hτ⟩ := h1J
  rw [Polynomial.coe_one, mul_one] at hτ
  obtain ⟨e, he, he'⟩ := hE n₀ le_rfl
  rw [hτ, ← Polynomial.coe_mul, Polynomial.coe_inj] at he'
  obtain ⟨P, hP, hPd, hPc⟩ := top_coeff (S := S₀) hsS (by omega) n₀
  have hPq : P = qp s n₀ := by rw [← Polynomial.coe_inj, hP, qp_coe, hsS]
  rw [hsdeg, mul_one] at hPd hPc
  have hGc : (gp (n₀ + 1) (qp s n₀)).coeff (n₀ + 1) ≠ 0 := by
    rw [coeff_gp, ← hPq]
    refine mul_ne_zero ?_ hPc
    have : (2 * ((n₀ + 1 : ℕ) : K) - ((n₀ + 1 : ℕ) : K)) = ((n₀ + 1 : ℕ) : K) := by ring
    rw [this]; exact_mod_cast Nat.succ_ne_zero n₀
  have hGd := Polynomial.le_natDegree_of_ne_zero hGc
  have hG0 : gp (n₀ + 1) (qp s n₀) ≠ 0 := by rintro h; rw [h] at hGc; simp at hGc
  by_cases hτ0 : τ = 0
  · rw [hτ, hτ0, Polynomial.coe_zero]
  have hdeg := congrArg Polynomial.natDegree he'
  rw [Polynomial.natDegree_mul hτ0 hG0] at hdeg
  ext j
  rw [map_zero]
  rcases j with _ | _ | j
  · exact h0
  · exact h1
  · rw [hτ, Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

end Field

end MO362233Alg

open PowerSeries

namespace MO362233Alg

section Ann
variable {R : Type*} [CommRing R]

lemma coeff_lin_mul (a : R) (q : R⟦X⟧) (j : ℕ) :
    coeff (j + 1) ((1 + C a * X) * q) = coeff (j + 1) q + a * coeff j q := by
  rw [add_mul, one_mul, map_add, mul_assoc, coeff_C_mul, coeff_succ_X_mul]

lemma rel_lin (a : R) (n : ℕ) : ∀ j, n + 1 < j → coeff j (qs (1 + C a * X) n) = 0 := by
  induction n with
  | zero =>
    intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 + 1 := ⟨j - 2, by omega⟩
    have := coeff_lin_mul a 1 (i + 1)
    rw [mul_one] at this
    rw [qs, this]; simp [coeff_one]
  | succ n ih =>
    intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [qs, coeff_lin_mul, coeff_g, coeff_g, ih _ (by omega), ih _ (by omega)]
    simp

/-- The ideal generated by the coefficients of degree at least two. -/
def hi (S : R⟦X⟧) : Ideal R := Ideal.span {x | ∃ j, x = coeff (j + 2) S}

lemma coeff_mem_hi (S : R⟦X⟧) (j : ℕ) : coeff (j + 2) S ∈ hi S :=
  Ideal.subset_span ⟨j, rfl⟩

/-- The part of `S` of order at least two, with coefficients in `hi S`. -/
noncomputable def sg (S : R⟦X⟧) : ℕ → hi S
  | 0 => 0
  | 1 => 0
  | j + 2 => ⟨coeff (j + 2) S, coeff_mem_hi S j⟩

/-- Linearised recursion with values in the module `hi S`. -/
noncomputable def dd (S : R⟦X⟧) : ℕ → ℕ → hi S
  | 0 => sg S
  | n + 1 => fun j => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j,
      ((coeff p.1 (1 + C (coeff 1 S) * X) * (2 * (p.2 : R) - (n + 1 : ℕ))) • dd S n p.2 +
        coeff p.2 (g (n + 1) (qs (1 + C (coeff 1 S) * X) n)) • sg S p.1)

lemma sg_coe {S : R⟦X⟧} (h0 : coeff 0 S = 1) (j : ℕ) :
    coeff j S = coeff j (1 + C (coeff 1 S) * X) + (sg S j : R) := by
  rcases j with _ | _ | j
  · simp [sg, h0]
  · simp [sg, coeff_one]
  · have := rel_lin (coeff 1 S) 0 (j + 2) (by omega)
    rw [qs] at this
    rw [this]; simp [sg]

lemma dd_spec {S : R⟦X⟧} (h0 : coeff 0 S = 1) (n : ℕ) : ∀ j,
    coeff j (qs S n) - coeff j (qs (1 + C (coeff 1 S) * X) n) - (dd S n j : R) ∈ hi S ^ 2 := by
  induction n with
  | zero =>
    intro j
    rw [qs, qs, dd, sg_coe h0 j]
    simp
  | succ n ih =>
    intro j
    set T : R⟦X⟧ := 1 + C (coeff 1 S) * X with hT
    have e : coeff j (qs S (n + 1)) - coeff j (qs T (n + 1)) - (dd S (n + 1) j : R) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, (coeff p.1 S * (2 * (p.2 : R) - (n + 1 : ℕ)) *
          (coeff p.2 (qs S n) - coeff p.2 (qs T n) - (dd S n p.2 : R)) +
          (2 * (p.2 : R) - (n + 1 : ℕ)) * ((sg S p.1 : R) * (dd S n p.2 : R))) := by
      rw [qs, qs, coeff_mul, coeff_mul, dd, AddSubmonoidClass.coe_finsetSum,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, smul_eq_mul, smul_eq_mul,
        coeff_g, coeff_g, sg_coe h0 p.1, ← hT]
      ring
    rw [e]
    refine Ideal.sum_mem _ fun p _ => Ideal.add_mem _ (Ideal.mul_mem_left _ _ (ih _))
      (Ideal.mul_mem_left _ _ ?_)
    rw [pow_two]
    exact Ideal.mul_mem_mul (sg S p.1).2 (dd S n p.2).2

/-- Step (a) for prime ideals: the coefficients of degree at least two are nilpotent. -/
lemma hi_le_prime [Algebra ℚ R] {S : R⟦X⟧} {n₀ : ℕ} (h0 : coeff 0 S = 1) (hr : Rel n₀ S)
    (P : Ideal R) [P.IsPrime] : hi S ≤ P := by
  let F := FractionRing (R ⧸ P)
  let K := AlgebraicClosure F
  let φ : R →+* K := (algebraMap F K).comp ((algebraMap (R ⧸ P) F).comp (Ideal.Quotient.mk P))
  have : CharZero K := by
    let ψ : ℚ →+* K := φ.comp (algebraMap ℚ R)
    exact charZero_of_injective_ringHom ψ.injective
  have h := field_case (K := K) (S := PowerSeries.map φ S) (n₀ := n₀)
    (by rw [coeff_map, h0, map_one]) (hr.map φ)
  rw [hi, Ideal.span_le]
  rintro x ⟨j, rfl⟩
  have h1 := h (j + 2) (by omega)
  rw [coeff_map] at h1
  have h2 : algebraMap (R ⧸ P) F (Ideal.Quotient.mk P (coeff (j + 2) S)) = 0 :=
    (algebraMap F K).injective (by rw [map_zero]; exact h1)
  have h3 := IsFractionRing.injective (R ⧸ P) F (h2.trans (map_zero _).symm)
  exact Ideal.Quotient.eq_zero_iff_mem.mp h3

lemma hi_nilpotent [Algebra ℚ R] [IsNoetherianRing R] {S : R⟦X⟧} {n₀ : ℕ}
    (h0 : coeff 0 S = 1) (hr : Rel n₀ S) : IsNilpotent (hi S) := by
  rw [Ideal.FG.isNilpotent_iff_le_nilradical (IsNoetherian.noetherian _)]
  intro x hx
  rw [nilradical_eq_sInf, Ideal.mem_sInf]
  intro P hP
  have : P.IsPrime := hP
  exact hi_le_prime h0 hr P hx

/-- Step (b) for homomorphisms: a linear functional on `hi S` with values in a field vanishes. -/
lemma functional_zero {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] [Algebra R K]
    {S : R⟦X⟧} {n₀ : ℕ} (h0 : coeff 0 S = 1) (hr : Rel n₀ S)
    (hK : ∀ x ∈ hi S, algebraMap R K x = 0) (hb : algebraMap R K (coeff 1 S) ≠ 0)
    (l : hi S →ₗ[R] K) : l = 0 := by
  set T : R⟦X⟧ := 1 + C (coeff 1 S) * X with hT
  have hTm : PowerSeries.map (algebraMap R K) T = 1 + C (algebraMap R K (coeff 1 S)) * X := by
    rw [hT, map_add, map_mul, map_one, map_C, map_X]
  have hsq : ∀ x : hi S, (x : R) ∈ hi S ^ 2 → l x = 0 := by
    intro x hx
    have hx3 : x ∈ hi S • (⊤ : Submodule R (hi S)) := by
      rw [Submodule.mem_smul_top_iff, smul_eq_mul, ← pow_two]; exact hx
    refine Submodule.smul_induction_on hx3 ?_ ?_
    · intro r hr' n _
      rw [map_smul, Algebra.smul_def, hK r hr', zero_mul]
    · intro y z hy hz
      rw [map_add, hy, hz, add_zero]
  have key := lin_case (K := K) hb (S₀ := 1 + C (algebraMap R K (coeff 1 S)) * X)
    (σ := PowerSeries.mk fun j => l (sg S j)) rfl (n₀ := n₀) (by simp [sg]) (by simp [sg])
    (fun n => PowerSeries.mk fun j => l (dd S n j)) ?_ ?_
  · ext ⟨x, hx⟩
    rw [LinearMap.zero_apply]
    have : ∀ y ∈ hi S, ∀ hy : y ∈ hi S, l ⟨y, hy⟩ = 0 := by
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨j, rfl⟩ h
        have := congrArg (coeff (j + 2)) key
        rwa [coeff_mk, map_zero] at this
      · intro h; exact map_zero l
      · intro a b ha hb' h1 h2 h
        have e : (⟨a + b, h⟩ : hi S) = ⟨a, ha⟩ + ⟨b, hb'⟩ := rfl
        rw [e, map_add]
        exact (congrArg₂ (· + ·) (h1 ha) (h2 hb')).trans (add_zero 0)
      · intro r a ha h1 h
        have e : (⟨r • a, h⟩ : hi S) = r • ⟨a, ha⟩ := rfl
        rw [e, map_smul]
        exact (congrArg (r • ·) (h1 ha)).trans (smul_zero r)
    exact this x hx hx
  · intro n
    ext j
    rw [coeff_mk, dd, map_sum, map_add, coeff_mul, coeff_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_add, map_smul, map_smul, Algebra.smul_def, Algebra.smul_def, ← hTm, map_qs, ← hT]
    simp only [coeff_g, coeff_map, coeff_mk, map_mul, map_sub, map_natCast, map_ofNat]
    ring
  · intro n hn j hj
    rw [coeff_mk]
    apply hsq
    have h1 := dd_spec h0 n j
    rw [hr n hn j hj, rel_lin _ n j hj, sub_zero, zero_sub] at h1
    exact (Ideal.neg_mem_iff _).mp h1

theorem ann_case [Algebra ℚ R] [IsNoetherianRing R] [IsJacobsonRing R] {S : R⟦X⟧} {n₀ : ℕ}
    (h0 : coeff 0 S = 1) (hr : Rel n₀ S) : ∃ t : ℕ, ∀ x ∈ hi S, coeff 1 S ^ t * x = 0 := by
  have hfg : (hi S).FG := IsNoetherian.noetherian _
  set N : Ideal R := Submodule.annihilator (hi S) with hN
  have h1 : coeff 1 S ∈ N.jacobson := by
    rw [Ideal.jacobson, Ideal.mem_sInf]
    rintro M ⟨hNM, hM⟩
    by_contra hbM
    let _ := Ideal.Quotient.field M
    let K := AlgebraicClosure (R ⧸ M)
    have : CharZero K := by
      let ψ : ℚ →+* K := (algebraMap R K).comp (algebraMap ℚ R)
      exact charZero_of_injective_ringHom ψ.injective
    have hker : ∀ x : R, algebraMap R K x = 0 ↔ x ∈ M := by
      intro x
      rw [IsScalarTower.algebraMap_apply R (R ⧸ M) K, map_eq_zero_iff _ (algebraMap (R ⧸ M) K).injective,
        Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
    have hle : hi S ≤ M • hi S := by
      intro x hx
      have hz : (M • (⊤ : Submodule R (hi S))).mkQ ⟨x, hx⟩ = 0 := by
        rw [← Module.forall_dual_apply_eq_zero_iff (R ⧸ M)]
        intro f
        let l : hi S →ₗ[R] K := ((Algebra.linearMap (R ⧸ M) K).restrictScalars R).comp
          ((f.restrictScalars R).comp (M • (⊤ : Submodule R (hi S))).mkQ)
        have hl : l = 0 := functional_zero h0 hr
          (fun x hx => (hker x).mpr (hi_le_prime h0 hr M hx)) (fun h => hbM ((hker _).mp h)) l
        have h2 : l ⟨x, hx⟩ = 0 := by rw [hl, LinearMap.zero_apply]
        exact (algebraMap (R ⧸ M) K).injective (h2.trans (map_zero _).symm)
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_top_iff] at hz
      exact hz
    obtain ⟨r, hr1, hr2⟩ :=
      Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul M (hi S) hfg hle
    have hrN : r ∈ N := by
      rw [hN, Submodule.mem_annihilator]; exact hr2
    have : (1 : R) ∈ M := by
      have := M.sub_mem (hNM hrN) hr1
      rwa [sub_sub_cancel] at this
    exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr this)
  rw [← Ideal.radical_eq_jacobson] at h1
  obtain ⟨t, ht⟩ := h1
  exact ⟨t, fun x hx => (Submodule.mem_annihilator.mp ht) x hx⟩

end Ann

section Weights
open Finset.HasAntidiagonal (antidiagonal)

/-- The coefficient of `s_m` in the `m`-th coefficient of `qs S n`. -/
def dc (m : ℕ) : ℕ → ℤ
  | 0 => 1
  | n + 1 => (2 * (m : ℤ) - (n + 1 : ℕ)) * dc m n + (-1) ^ (n + 1) * ((n + 1).factorial : ℤ)

lemma dc_ge (m : ℕ) : ∀ n, n + 1 ≤ m → ((n + 1).factorial : ℤ) ≤ dc m n := by
  intro n
  induction n with
  | zero => intro _; simp [dc]
  | succ n ih =>
    intro hn
    have h := ih (by omega)
    have hf : (0 : ℤ) < ((n + 1).factorial : ℤ) := by exact_mod_cast Nat.factorial_pos _
    have h1 : -((n + 1).factorial : ℤ) ≤ (-1) ^ (n + 1) * ((n + 1).factorial : ℤ) := by
      rcases neg_one_pow_eq_or ℤ (n + 1) with h2 | h2 <;> rw [h2] <;> linarith
    have h3 : ((n + 1 + 1 : ℕ) : ℤ) + 1 ≤ 2 * (m : ℤ) - (n + 1 : ℕ) := by
      have : ((n + 1 + 1 : ℕ) : ℤ) ≤ m := by exact_mod_cast hn
      push_cast at *; linarith
    rw [dc, Nat.factorial_succ (n + 1)]
    push_cast at *
    nlinarith

variable {R : Type*} [CommRing R]

lemma qs_shift {S S' : R⟦X⟧} {m : ℕ} (hm : 1 ≤ m) (h0 : coeff 0 S = 1) (c : R)
    (hlt : ∀ j, j < m → coeff j S = coeff j S') (hS : coeff m S = coeff m S' + c) (n : ℕ) :
    (∀ j, j < m → coeff j (qs S n) = coeff j (qs S' n)) ∧
      coeff m (qs S n) = coeff m (qs S' n) + (dc m n : R) * c := by
  induction n with
  | zero => exact ⟨hlt, by simpa [qs, dc] using hS⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [qs, qs, coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [hlt p.1 (by omega), coeff_g, coeff_g, ih1 p.2 (by omega)]
    · have h0' : coeff 0 S' = 1 := by rw [← hlt 0 (by omega), h0]
      have hz : coeff 0 (qs S' n) = (-1) ^ n * (n.factorial : R) := coeff_zero_qs h0' n
      rw [← sub_eq_iff_eq_add', qs, qs, coeff_mul, coeff_mul, ← Finset.sum_sub_distrib,
        Finset.sum_eq_add (0, m) (m, 0)]
      · simp only [coeff_g]
        rw [ih2, ih1 0 (by omega), hS, h0, h0', hz, dc, Nat.factorial_succ]
        push_cast; ring
      · intro h; have := congrArg Prod.fst h; simp only at this; omega
      · rintro ⟨a, b⟩ hp ⟨h1, h2⟩
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        simp only at hp
        have ha : a ≠ 0 := by rintro rfl; exact h1 (by rw [← hp, zero_add])
        have hb : b ≠ 0 := by rintro rfl; exact h2 (by rw [← hp, add_zero])
        simp only [coeff_g]
        rw [hlt a (by omega), ih1 b (by omega), sub_self]
      · intro h; simp at h
      · intro h; simp at h

variable [Algebra ℚ R]

lemma qs_mem {W : ℕ → Submodule ℚ R} (hW : ∀ a b x y, x ∈ W a → y ∈ W b → x * y ∈ W (a + b))
    {S : R⟦X⟧} (hS : ∀ j, coeff j S ∈ W j) (n : ℕ) : ∀ j, coeff j (qs S n) ∈ W j := by
  induction n with
  | zero => exact hS
  | succ n ih =>
    intro j
    rw [qs, coeff_mul]
    refine Submodule.sum_mem _ fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [← hp]
    refine hW _ _ _ _ (hS _) ?_
    have : coeff p.2 (g (n + 1) (qs S n)) =
        (2 * (p.2 : ℚ) - (n + 1 : ℕ)) • coeff p.2 (qs S n) := by
      rw [coeff_g, Algebra.smul_def]
      simp only [map_mul, map_sub, map_natCast, map_ofNat]
    rw [this]
    exact Submodule.smul_mem _ _ (ih _)

/-- Weight spaces spanned by the monomials in `s_1, …, s_N`. -/
noncomputable def wt (S : R⟦X⟧) (N a : ℕ) : Submodule ℚ R :=
  (MvPolynomial.weightedHomogeneousSubmodule ℚ (fun i : Fin N => (i : ℕ) + 1) a).map
    (MvPolynomial.aeval fun i : Fin N => coeff ((i : ℕ) + 1) S).toLinearMap

lemma wt_mul (S : R⟦X⟧) (N a b : ℕ) (x y : R) (hx : x ∈ wt S N a) (hy : y ∈ wt S N b) :
    x * y ∈ wt S N (a + b) := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, hq, rfl⟩ := hy
  exact ⟨p * q, MvPolynomial.IsWeightedHomogeneous.mul hp hq, by simp⟩

/-- Step (c): under the relations every `s_m` lies in the weight space of weight `m`. -/
lemma coeff_mem_wt {S : R⟦X⟧} {n₀ : ℕ} (h0 : coeff 0 S = 1) (hr : Rel n₀ S) :
    ∀ m, coeff m S ∈ wt S (n₀ + 1) m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [h0]
      exact ⟨1, MvPolynomial.isWeightedHomogeneous_one ℚ _, by simp⟩
    by_cases hmn : m ≤ n₀ + 1
    · have h1 : m - 1 + 1 = m := by omega
      refine ⟨MvPolynomial.X ⟨m - 1, by omega⟩, ?_, by simp [h1]⟩
      have := MvPolynomial.isWeightedHomogeneous_X ℚ (fun i : Fin (n₀ + 1) => (i : ℕ) + 1)
        ⟨m - 1, by omega⟩
      simp only [h1] at this
      exact this
    · have hT : ∀ j, coeff j ((trunc m S : Polynomial R) : R⟦X⟧) = if j < m then coeff j S else 0 :=
        fun j => by rw [Polynomial.coeff_coe, coeff_trunc]
      have h2 := qs_mem (wt_mul S (n₀ + 1)) (S := ((trunc m S : Polynomial R) : R⟦X⟧))
        (fun j => by
          rw [hT]; split_ifs with h
          · exact ih j h
          · exact Submodule.zero_mem _) n₀ m
      have h3 := (qs_shift hm h0 (coeff m S) (S' := ((trunc m S : Polynomial R) : R⟦X⟧))
        (fun j hj => by rw [hT, if_pos hj]) (by rw [hT, if_neg (lt_irrefl m), zero_add]) n₀).2
      rw [hr n₀ le_rfl m (by omega)] at h3
      have hd : (dc m n₀ : ℚ) ≠ 0 := by
        have h4 := dc_ge m n₀ (by omega)
        have h5 : (0 : ℤ) < ((n₀ + 1).factorial : ℤ) := by exact_mod_cast Nat.factorial_pos _
        exact_mod_cast (lt_of_lt_of_le h5 h4).ne'
      have h6 : coeff m S = (-(dc m n₀ : ℚ)⁻¹) • coeff m (qs ((trunc m S : Polynomial R) : R⟦X⟧) n₀) := by
        have h7 : (dc m n₀ : ℚ) • coeff m S = (dc m n₀ : R) * coeff m S := by
          rw [Algebra.smul_def, map_intCast]
        have h8 : coeff m (qs ((trunc m S : Polynomial R) : R⟦X⟧) n₀) =
            -((dc m n₀ : ℚ) • coeff m S) := by rw [h7]; linear_combination -h3
        rw [h8, neg_smul, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hd, one_smul]
      rw [h6]
      exact Submodule.smul_mem _ _ h2

end Weights

section Main
open MvPolynomial (aeval IsWeightedHomogeneous)

/-- The generic series `1 + s_1 X + s_2 X^2 + …`; the variable `i` is `s_{i+1}`. -/
noncomputable def Sg : (MvPolynomial ℕ ℚ)⟦X⟧ :=
  PowerSeries.mk fun j => match j with
    | 0 => 1
    | j + 1 => MvPolynomial.X j

/-- The ideal of relations. -/
noncomputable def relIdeal (n₀ : ℕ) : Ideal (MvPolynomial ℕ ℚ) :=
  Ideal.span {x | ∃ n j, n₀ ≤ n ∧ n + 1 < j ∧ x = coeff j (qs Sg n)}

/-- The signature: `s_1 ↦ 1`, all other variables to zero. -/
noncomputable def sig : MvPolynomial ℕ ℚ →ₐ[ℚ] ℚ := aeval fun i => if i = 0 then 1 else 0

lemma relIdeal_le_sig (n₀ : ℕ) : ∀ x ∈ relIdeal n₀, sig x = 0 := by
  have h : PowerSeries.map (sig : MvPolynomial ℕ ℚ →+* ℚ) Sg = 1 + C (1 : ℚ) * X := by
    ext j
    rcases j with _ | _ | j <;> simp [Sg, sig, coeff_one, coeff_X]
  have : relIdeal n₀ ≤ RingHom.ker (sig : MvPolynomial ℕ ℚ →+* ℚ) := by
    rw [relIdeal, Ideal.span_le]
    rintro x ⟨n, j, _, hj, rfl⟩
    have h1 := rel_lin (1 : ℚ) n j hj
    rw [← h, map_qs, coeff_map] at h1
    exact h1
  exact fun x hx => this hx

lemma prod_mem_hi {R : Type*} [CommRing R] (S : R⟦X⟧) (N : ℕ) (d : Fin N → ℕ) :
    ∏ i : Fin N, coeff ((i : ℕ) + 2) S ^ d i ∈ hi S ^ (∑ i, d i) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (coeff_mem_hi S i) _

/-- The algebraic core: in large weight every element of signature zero is a relation. -/
theorem main_alg (n₀ : ℕ) : ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ p : MvPolynomial ℕ ℚ,
    IsWeightedHomogeneous (fun i : ℕ => i + 1) p m →
    p - sig p • MvPolynomial.X 0 ^ m ∈ relIdeal n₀ := by
  let A := relIdeal n₀
  let R := MvPolynomial ℕ ℚ ⧸ A
  let π : MvPolynomial ℕ ℚ →ₐ[ℚ] R := Ideal.Quotient.mkₐ ℚ A
  let S : R⟦X⟧ := PowerSeries.map (π : MvPolynomial ℕ ℚ →+* R) Sg
  have h0 : coeff 0 S = 1 := by simp [S, Sg]
  have hs : ∀ i, coeff (i + 1) S = π (MvPolynomial.X i) := fun i => by simp [S, Sg]
  have hr : Rel n₀ S := by
    intro n hn j hj
    rw [map_qs, coeff_map]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨n, j, hn, hj, rfl⟩)
  let W := wt S (n₀ + 1)
  have hW1 : (1 : R) ∈ W 0 := ⟨1, MvPolynomial.isWeightedHomogeneous_one ℚ _, by simp⟩
  have hWp : ∀ (d : ℕ →₀ ℕ), π (MvPolynomial.monomial d 1) ∈
      W (Finsupp.weight (fun i : ℕ => i + 1) d) := by
    intro d
    induction d using Finsupp.induction_linear with
    | zero => simpa using hW1
    | add a b ha hb =>
      have e : MvPolynomial.monomial (a + b) (1 : ℚ) =
          MvPolynomial.monomial a 1 * MvPolynomial.monomial b 1 := by
        rw [MvPolynomial.monomial_mul, one_mul]
      rw [e, map_mul, map_add]
      exact wt_mul S _ _ _ _ _ ha hb
    | single i c =>
      induction c with
      | zero => simpa using hW1
      | succ c ih =>
        have e : MvPolynomial.monomial (Finsupp.single i (c + 1)) (1 : ℚ) =
            MvPolynomial.monomial (Finsupp.single i c) 1 * MvPolynomial.X i := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, ← Finsupp.single_add]
        have e2 : Finsupp.weight (fun i : ℕ => i + 1) (Finsupp.single i (c + 1)) =
            Finsupp.weight (fun i : ℕ => i + 1) (Finsupp.single i c) + (i + 1) := by
          rw [Finsupp.single_add, map_add]
          simp [Finsupp.weight_single]
        rw [e, map_mul, e2, ← hs]
        exact wt_mul S _ _ _ _ _ ih (coeff_mem_wt h0 hr (i + 1))
  have hWh : ∀ m (p : MvPolynomial ℕ ℚ), IsWeightedHomogeneous (fun i : ℕ => i + 1) p m →
      π p ∈ W m := by
    intro m p hp
    rw [MvPolynomial.as_sum p, map_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    have e : MvPolynomial.monomial d (MvPolynomial.coeff d p) =
        MvPolynomial.coeff d p • MvPolynomial.monomial d (1 : ℚ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [e, map_smul, ← hp (MvPolynomial.mem_support_iff.mp hd)]
    exact Submodule.smul_mem _ _ (hWp d)
  have hsurj : Function.Surjective (aeval (R := ℚ) fun i : Fin (n₀ + 1) => coeff ((i : ℕ) + 1) S) := by
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change π p ∈ (aeval (R := ℚ) fun i : Fin (n₀ + 1) => coeff ((i : ℕ) + 1) S).range
    induction p using MvPolynomial.induction_on with
    | C a => rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ a
    | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
    | mul_X p i hp =>
      rw [map_mul, ← hs]
      refine Subalgebra.mul_mem _ hp ?_
      obtain ⟨q, -, hq⟩ := coeff_mem_wt h0 hr (i + 1)
      exact ⟨q, hq⟩
  have hft : Algebra.FiniteType ℚ R := Algebra.FiniteType.of_surjective _ hsurj
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℚ R
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := ℚ)
  obtain ⟨t, ht⟩ := ann_case h0 hr
  obtain ⟨e, he⟩ := hi_nilpotent h0 hr
  refine ⟨t + (n₀ + 1) * e, fun m hm p hp => ?_⟩
  have hmon : ∀ d : Fin (n₀ + 1) →₀ ℕ, Finsupp.weight (fun i : Fin (n₀ + 1) => (i : ℕ) + 1) d = m →
      ∃ c : ℚ, aeval (R := ℚ) (fun i : Fin (n₀ + 1) => coeff ((i : ℕ) + 1) S) (MvPolynomial.monomial d 1) =
        c • coeff 1 S ^ m := by
    intro d hd
    have hw : m = d 0 + ∑ i : Fin n₀, d i.succ * ((i : ℕ) + 2) := by
      rw [← hd, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_succ]
      simp [add_assoc]
    have hprod : aeval (R := ℚ) (fun i : Fin (n₀ + 1) => coeff ((i : ℕ) + 1) S) (MvPolynomial.monomial d 1) =
        coeff 1 S ^ d 0 * ∏ i : Fin n₀, coeff ((i : ℕ) + 2) S ^ d i.succ := by
      rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp),
        Fin.prod_univ_succ]
      simp [add_assoc]
    have hmem := prod_mem_hi S n₀ (fun i => d i.succ)
    rw [hprod]
    by_cases hz : ∑ i : Fin n₀, d i.succ = 0
    · have hz' : ∀ i : Fin n₀, d i.succ = 0 := fun i =>
        (Finset.sum_eq_zero_iff.mp hz) i (Finset.mem_univ i)
      refine ⟨1, ?_⟩
      have : m = d 0 := by rw [hw]; simp [hz']
      simp [hz', this]
    · refine ⟨0, ?_⟩
      rw [zero_smul]
      by_cases hte : e ≤ ∑ i : Fin n₀, d i.succ
      · have := Ideal.pow_le_pow_right hte hmem
        rw [he] at this
        rw [show ∏ i : Fin n₀, coeff ((i : ℕ) + 2) S ^ d i.succ = 0 from this, mul_zero]
      · have h1 : ∑ i : Fin n₀, d i.succ * ((i : ℕ) + 2) ≤ (∑ i : Fin n₀, d i.succ) * (n₀ + 1) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (by omega)
        have h2 : (∑ i : Fin n₀, d i.succ) * (n₀ + 1) ≤ e * (n₀ + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        have h3 : t ≤ d 0 := by
          have : (n₀ + 1) * e = e * (n₀ + 1) := mul_comm _ _
          omega
        obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le h3
        rw [hu, pow_add, mul_right_comm, ht _ (Ideal.pow_le_self hz hmem), zero_mul]
  have hc : ∃ c : ℚ, π p = c • coeff 1 S ^ m := by
    obtain ⟨q, hq, hq'⟩ := hWh m p hp
    rw [← hq']
    change ∃ c : ℚ, aeval (R := ℚ) (fun i : Fin (n₀ + 1) => coeff ((i : ℕ) + 1) S) q = c • coeff 1 S ^ m
    have hsub : aeval (R := ℚ) (fun i : Fin (n₀ + 1) => coeff ((i : ℕ) + 1) S) q ∈
        Submodule.span ℚ {coeff 1 S ^ m} := by
      rw [MvPolynomial.as_sum q, map_sum]
      refine Submodule.sum_mem _ fun d hd => ?_
      have e : MvPolynomial.monomial d (MvPolynomial.coeff d q) =
          MvPolynomial.coeff d q • MvPolynomial.monomial d (1 : ℚ) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      obtain ⟨c, hc⟩ := hmon d (hq (MvPolynomial.mem_support_iff.mp hd))
      rw [e, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hsub
    exact ⟨c, hc.symm⟩
  obtain ⟨c, hc⟩ := hc
  have hmem : p - c • MvPolynomial.X 0 ^ m ∈ relIdeal n₀ := by
    have h1 : π (p - c • MvPolynomial.X 0 ^ m) = 0 := by
      rw [map_sub, hc, map_smul, map_pow, ← hs, sub_self]
    exact Ideal.Quotient.eq_zero_iff_mem.mp h1
  have h2 := relIdeal_le_sig n₀ _ hmem
  have h3 : sig (MvPolynomial.X 0) = 1 := by simp [sig]
  rw [map_sub, map_smul, map_pow, h3, one_pow, smul_eq_mul, mul_one, sub_eq_zero] at h2
  rwa [h2]

end Main

end MO362233Alg

open MO362233Alg

theorem OMA.solution : OMA.R_mo_362233_R1_H2_R1.H1 := by
  intro k
  let R := MvPolynomial ℕ ℚ
  let S : R⟦X⟧ := PowerSeries.mk fun j ↦ Nat.casesOn j 1 MvPolynomial.X
  let q := Nat.rec (motive := fun _ ↦ R⟦X⟧) S fun n u ↦
    S * PowerSeries.mk fun j ↦ (2*(j : R) - ↑(n+1)) * coeff j u
  have hS : S = Sg := by
    ext j
    cases j <;> simp [S, Sg]
  have he : q = qs Sg := by
    funext n
    induction n with
    | zero => exact hS
    | succ n ih =>
      change S * g (n+1) (q n) = _
      rw [hS, ih, qs]
  change ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ p : R,
    MvPolynomial.IsWeightedHomogeneous (fun i : ℕ ↦ i+1) p m →
    p - sig p • MvPolynomial.X 0 ^ m ∈
      Ideal.span {x | ∃ n j, k ≤ n ∧ n+1 < j ∧ x = coeff j (q n)}
  rw [he]
  exact main_alg k
