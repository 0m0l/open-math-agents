import OMAReductions.R_mo_39801_R1
import Mathlib

/-!
# Proof for MO 39801 Reduction Step H2

This file proves `OMA.R_mo_39801_R1.H2`: if `D < 0` is squarefree with `D % 4 ≠ 1`,
and `I` is a non-principal ideal of `ℤ[√D]` such that `I^3 = (u)` for some `u ≠ 0`,
then the binary cubic `(u * (x + y√D)^3).im = 0` has no nonzero rational solution `(x, y)`.

The proof clears denominators to reduce to `u * z^3 = k ∈ ℤ \ {0}`, sets `J = I * (z)`,
establishes `Jbar = J` via cube integrality in `ℤ[√D]`, deduces `J^2 = (N(J))` is
principal by elementary divisor arithmetic on norms, and concludes `J` (hence `I`) is principal.
-/

namespace OMA.P_mo_39801_R1_H2

private def nm (D : ℤ) (z : Zsqrtd D) : ℤ :=
  z.re ^ 2 - D * z.im ^ 2

private def conj (D : ℤ) : Zsqrtd D →+* Zsqrtd D where
  toFun z := ⟨z.re, -z.im⟩
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]; ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp; ring

private lemma conj_comp_conj (D : ℤ) : (conj D).comp (conj D) = RingHom.id _ := by
  ext <;> simp [conj]

private lemma zsqrtd_natCast (D : ℤ) (n : ℕ) : (n : Zsqrtd D) = ⟨n, 0⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    push_cast
    rw [ih]
    ext <;> simp

private lemma zsqrtd_intCast (D k : ℤ) : (k : Zsqrtd D) = ⟨k, 0⟩ := by
  by_cases hk : 0 ≤ k
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, k = n := ⟨k.toNat, (Int.toNat_of_nonneg hk).symm⟩
    subst hn
    simpa using zsqrtd_natCast D n
  · have hk' : 0 ≤ -k := by omega
    obtain ⟨n, hn⟩ : ∃ n : ℕ, -k = n := ⟨(-k).toNat, (Int.toNat_of_nonneg hk').symm⟩
    have hkeq : k = -(n : ℤ) := by omega
    rw [hkeq, Int.cast_neg, Int.cast_natCast, zsqrtd_natCast]
    ext <;> simp

private lemma mul_conj_eq_nm {D : ℤ} (z : Zsqrtd D) :
    z * conj D z = ((nm D z : ℤ) : Zsqrtd D) := by
  rw [zsqrtd_intCast]
  ext <;> simp [nm, conj] <;> ring

private lemma nm_mul {D : ℤ} (a b : Zsqrtd D) : nm D (a * b) = nm D a * nm D b := by
  simp [nm]
  ring

private lemma nm_add_conj {D : ℤ} (x y : Zsqrtd D) :
    nm D (x + conj D y) = nm D x + nm D y + 2 * (x * y).re := by
  simp [nm, conj]
  ring

private lemma zsqrtd_eq_zero_of_nm {D : ℤ} (hD : D < 0) {z : Zsqrtd D}
    (h : nm D z = 0) : z = 0 := by
  dsimp [nm] at h
  have h1 : z.re = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have h2 : z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  ext <;> simp [h1, h2]

private lemma zsqrtd_mul_eq_zero {D : ℤ} (hD : D < 0) {a b : Zsqrtd D}
    (h : a * b = 0) : a = 0 ∨ b = 0 := by
  have hnm : nm D a * nm D b = 0 := by
    rw [← nm_mul, h]
    simp [nm]
  rcases mul_eq_zero.mp hnm with ha | hb
  · exact Or.inl (zsqrtd_eq_zero_of_nm hD ha)
  · exact Or.inr (zsqrtd_eq_zero_of_nm hD hb)

private lemma zsqrtd_mul_right_cancel {D : ℤ} (hD : D < 0) {a b c : Zsqrtd D}
    (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have hsub : (a - b) * c = 0 := by linear_combination h
  rcases zsqrtd_mul_eq_zero hD hsub with hab | hcz
  · exact sub_eq_zero.mp hab
  · exact absurd hcz hc

private def idealMulSingleton {D : ℤ} (A : Ideal (Zsqrtd D)) (c : Zsqrtd D) :
    Ideal (Zsqrtd D) where
  carrier := {y | ∃ a ∈ A, y = a * c}
  add_mem' := by
    rintro _ _ ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, rfl⟩
    exact ⟨a₁ + a₂, A.add_mem ha₁ ha₂, by ring⟩
  zero_mem' := ⟨0, A.zero_mem, by ring⟩
  smul_mem' := by
    rintro r _ ⟨a, ha, rfl⟩
    exact ⟨r • a, A.smul_mem r ha, by simp [smul_eq_mul]; ring⟩

private lemma ideal_mul_span_eq {D : ℤ} (A : Ideal (Zsqrtd D)) (c : Zsqrtd D) :
    A * Ideal.span {c} = idealMulSingleton A c := by
  apply le_antisymm
  · rw [Ideal.mul_le]
    intro a ha b hb
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hb
    exact ⟨r * a, A.mul_mem_left r ha, by ring⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact Ideal.mul_mem_mul ha (Ideal.subset_span (Set.mem_singleton c))

private lemma ideal_mul_span_cancel_le {D : ℤ} (hD : D < 0)
    (A B : Ideal (Zsqrtd D)) {c : Zsqrtd D} (hc : c ≠ 0)
    (h : A * Ideal.span {c} ≤ B * Ideal.span {c}) : A ≤ B := by
  intro a ha
  have h1 : a * c ∈ A * Ideal.span {c} := by
    rw [ideal_mul_span_eq]
    exact ⟨a, ha, rfl⟩
  have h2 : a * c ∈ B * Ideal.span {c} := h h1
  rw [ideal_mul_span_eq] at h2
  obtain ⟨b, hb, heq⟩ := h2
  rwa [zsqrtd_mul_right_cancel hD hc heq]

private lemma ideal_mul_span_principal {D : ℤ} (hD : D < 0)
    (A : Ideal (Zsqrtd D)) {c w : Zsqrtd D} (hc : c ≠ 0)
    (h : A * Ideal.span {c} = Ideal.span {w}) : ∃ t : Zsqrtd D, A = Ideal.span {t} := by
  have hw : w ∈ A * Ideal.span {c} := h.symm ▸ Ideal.subset_span (Set.mem_singleton w)
  rw [ideal_mul_span_eq] at hw
  obtain ⟨t, ht, heq⟩ := hw
  refine ⟨t, le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht))⟩
  intro a ha
  have hac : a * c ∈ A * Ideal.span {c} := by
    rw [ideal_mul_span_eq]
    exact ⟨a, ha, rfl⟩
  rw [h, Ideal.mem_span_singleton] at hac
  obtain ⟨r, hr⟩ := hac
  have hmul : a * c = (t * r) * c := by rw [hr, heq]; ring
  have hat : a = t * r := zsqrtd_mul_right_cancel hD hc hmul
  rw [Ideal.mem_span_singleton]
  exact ⟨r, hat⟩

private lemma prime_dvd_of_sq_dvd_mul_sq {D b : ℤ} {p : ℕ} (hp : p.Prime)
    (hsf : Squarefree D) (h : ((p : ℤ) ^ 2) ∣ D * b ^ 2) : (p : ℤ) ∣ b := by
  by_contra hnb
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnb2 : ¬ (p : ℤ) ∣ b ^ 2 :=
    fun hb2 => hnb (hpz.dvd_or_dvd (by simpa [sq] using hb2) |>.elim id id)
  have hpD : (p : ℤ) ∣ D := by
    have h1 : (p : ℤ) ∣ D * b ^ 2 := dvd_trans (dvd_pow_self _ (by decide)) h
    exact (hpz.dvd_or_dvd h1).resolve_right hnb2
  obtain ⟨D₁, rfl⟩ := hpD
  obtain ⟨q, hq⟩ := h
  have hpne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h2 : D₁ * b ^ 2 = (p : ℤ) * q := by
    apply mul_left_cancel₀ hpne
    nlinarith
  have hpD₁ : (p : ℤ) ∣ D₁ := (hpz.dvd_or_dvd ⟨q, h2⟩).resolve_right hnb2
  obtain ⟨D₂, rfl⟩ := hpD₁
  have hsq : (p : ℤ) * (p : ℤ) ∣ (p : ℤ) * ((p : ℤ) * D₂) := ⟨D₂, by ring⟩
  have hunit : IsUnit (p : ℤ) := hsf (p : ℤ) hsq
  rcases Int.isUnit_iff.mp hunit with h1 | h1
  · have := hp.two_le; omega
  · have := hp.two_le; omega

private lemma prime_cube_dvd_zsqrtd {D : ℤ} (hsf : Squarefree D) (h4 : D % 4 ≠ 1)
    {p : ℕ} (hp : p.Prime) (w : Zsqrtd D)
    (hre : (p : ℤ) ^ 3 ∣ (w ^ 3).re) (him : (p : ℤ) ^ 3 ∣ (w ^ 3).im) :
    (p : ℤ) ∣ w.re ∧ (p : ℤ) ∣ w.im := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hwre : (w ^ 3).re = w.re * (w.re ^ 2 + 3 * D * w.im ^ 2) := by
    simp only [pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul]
    ring
  have hwim : (w ^ 3).im = w.im * (3 * w.re ^ 2 + D * w.im ^ 2) := by
    simp only [pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul]
    ring
  rw [hwre] at hre
  rw [hwim] at him
  by_cases ha : (p : ℤ) ∣ w.re <;> by_cases hb : (p : ℤ) ∣ w.im
  · exact ⟨ha, hb⟩
  · exfalso
    obtain ⟨a₁, ha₁⟩ := ha
    have him2 : (p : ℤ) ^ 2 ∣ w.im * (3 * w.re ^ 2 + D * w.im ^ 2) :=
      dvd_trans ⟨(p : ℤ), by ring⟩ him
    have him3 : (p : ℤ) ^ 2 ∣ 3 * w.re ^ 2 + D * w.im ^ 2 := by
      have hp1 : (p : ℤ) ∣ w.im * (3 * w.re ^ 2 + D * w.im ^ 2) :=
        dvd_trans (dvd_pow_self _ (by decide)) him2
      have hdiv1 : (p : ℤ) ∣ 3 * w.re ^ 2 + D * w.im ^ 2 :=
        (hpz.dvd_or_dvd hp1).resolve_left hb
      obtain ⟨k₁, hk₁⟩ := hdiv1
      obtain ⟨k₂, hk₂⟩ := him2
      have hk : w.im * k₁ = (p : ℤ) * k₂ := by
        apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero)
        calc (p : ℤ) * (w.im * k₁) = w.im * ((p : ℤ) * k₁) := by ring
          _ = w.im * (3 * w.re ^ 2 + D * w.im ^ 2) := by rw [hk₁]
          _ = (p : ℤ) * ((p : ℤ) * k₂) := by rw [hk₂]; ring
      have hdiv2 : (p : ℤ) ∣ k₁ := (hpz.dvd_or_dvd ⟨k₂, hk⟩).resolve_left hb
      obtain ⟨k₃, hk₃⟩ := hdiv2
      exact ⟨k₃, by rw [hk₁, hk₃]; ring⟩
    have ha2 : (p : ℤ) ^ 2 ∣ 3 * w.re ^ 2 := ⟨3 * a₁ ^ 2, by rw [ha₁]; ring⟩
    have hDb : (p : ℤ) ^ 2 ∣ D * w.im ^ 2 := by
      have hsub : (p : ℤ) ^ 2 ∣ (3 * w.re ^ 2 + D * w.im ^ 2) - 3 * w.re ^ 2 :=
        dvd_sub him3 ha2
      simpa using hsub
    exact hb (prime_dvd_of_sq_dvd_mul_sq hp hsf hDb)
  · exfalso
    obtain ⟨b₁, hb₁⟩ := hb
    have hre1 : (p : ℤ) ∣ w.re * (w.re ^ 2 + 3 * D * w.im ^ 2) :=
      dvd_trans (dvd_pow_self _ (by decide)) hre
    have hfac : (p : ℤ) ∣ w.re ^ 2 + 3 * D * w.im ^ 2 :=
      (hpz.dvd_or_dvd hre1).resolve_left ha
    have hb2 : (p : ℤ) ∣ 3 * D * w.im ^ 2 := ⟨3 * D * (p : ℤ) * b₁ ^ 2, by rw [hb₁]; ring⟩
    have ha2 : (p : ℤ) ∣ w.re ^ 2 := by
      have := dvd_sub hfac hb2
      simpa using this
    exact ha ((hpz.dvd_or_dvd (by simpa [sq] using ha2)).elim id id)
  · exfalso
    by_cases hp2 : p = 2
    · subst hp2
      have hre4 : (4 : ℤ) ∣ w.re * (w.re ^ 2 + 3 * D * w.im ^ 2) :=
        dvd_trans ⟨2, by norm_num⟩ hre
      have ha4 : ¬ (2 : ℤ) ∣ w.re := ha
      have hfac4 : (4 : ℤ) ∣ w.re ^ 2 + 3 * D * w.im ^ 2 := by
        have h21 : (2 : ℤ) ∣ w.re ^ 2 + 3 * D * w.im ^ 2 :=
          (hpz.dvd_or_dvd (dvd_trans ⟨2, by norm_num⟩ hre4)).resolve_left ha4
        obtain ⟨k₁, hk₁⟩ := h21
        obtain ⟨k₂, hk₂⟩ := hre4
        have hk : w.re * k₁ = 2 * k₂ := by
          apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
          calc (2 : ℤ) * (w.re * k₁) = w.re * (2 * k₁) := by ring
            _ = w.re * (w.re ^ 2 + 3 * D * w.im ^ 2) := by rw [hk₁]
            _ = 2 * (2 * k₂) := by rw [hk₂]; ring
        have h2k : (2 : ℤ) ∣ k₁ := (hpz.dvd_or_dvd ⟨k₂, hk⟩).resolve_left ha4
        obtain ⟨k₃, hk₃⟩ := h2k
        exact ⟨k₃, by rw [hk₁, hk₃]; ring⟩
      have ha_odd : w.re % 2 = 1 := by omega
      have hb_odd : w.im % 2 = 1 := by omega
      obtain ⟨q₁, hq₁⟩ : ∃ q₁, w.re = 2 * q₁ + 1 := ⟨w.re / 2, by omega⟩
      obtain ⟨q₂, hq₂⟩ : ∃ q₂, w.im = 2 * q₂ + 1 := ⟨w.im / 2, by omega⟩
      obtain ⟨t, ht⟩ := hfac4
      have ht' : 4 * t = 4 * (q₁ ^ 2 + q₁ + 3 * D * (q₂ ^ 2 + q₂)) + (1 + 3 * D) := by
        rw [← ht, hq₁, hq₂]; ring
      omega
    · have hp1_re : (p : ℤ) ∣ w.re * (w.re ^ 2 + 3 * D * w.im ^ 2) :=
        dvd_trans (dvd_pow_self _ (by decide)) hre
      have hp1_im : (p : ℤ) ∣ w.im * (3 * w.re ^ 2 + D * w.im ^ 2) :=
        dvd_trans (dvd_pow_self _ (by decide)) him
      have hf1 : (p : ℤ) ∣ w.re ^ 2 + 3 * D * w.im ^ 2 :=
        (hpz.dvd_or_dvd hp1_re).resolve_left ha
      have hf2 : (p : ℤ) ∣ 3 * w.re ^ 2 + D * w.im ^ 2 :=
        (hpz.dvd_or_dvd hp1_im).resolve_left hb
      have hf8 : (p : ℤ) ∣ -8 * w.re ^ 2 := by
        have hcomb : -8 * w.re ^ 2 =
            (w.re ^ 2 + 3 * D * w.im ^ 2) - 3 * (3 * w.re ^ 2 + D * w.im ^ 2) := by ring
        rw [hcomb]
        exact dvd_sub hf1 (dvd_mul_of_dvd_right hf2 3)
      have hnp2 : ¬ (p : ℤ) ∣ 2 := by
        intro h2
        have := Int.le_of_dvd (by decide) h2
        have := hp.two_le
        omega
      have hnp8 : ¬ (p : ℤ) ∣ -8 := by
        have h8eq : (-8 : ℤ) = (-1) * (2 * 2 * 2) := by norm_num
        intro h8
        rw [h8eq] at h8
        rcases hpz.dvd_or_dvd h8 with hneg | h222
        · have := Int.le_of_dvd (by decide) (dvd_neg.mp hneg)
          have := hp.two_le; omega
        · rcases hpz.dvd_or_dvd h222 with h22 | h2
          · rcases hpz.dvd_or_dvd h22 with h2a | h2b
            · exact hnp2 h2a
            · exact hnp2 h2b
          · exact hnp2 h2
      have hpa2 : (p : ℤ) ∣ w.re ^ 2 := (hpz.dvd_or_dvd hf8).resolve_left hnp8
      exact ha ((hpz.dvd_or_dvd (by simpa [sq] using hpa2)).elim id id)

private lemma zsqrtd_cube_dvd {D : ℤ} (hsf : Squarefree D) (h4 : D % 4 ≠ 1) :
    ∀ n : ℕ, ∀ d : ℤ, d.natAbs = n → d ≠ 0 → ∀ w : Zsqrtd D,
      (d ^ 3 ∣ (w ^ 3).re ∧ d ^ 3 ∣ (w ^ 3).im) → (d ∣ w.re ∧ d ∣ w.im) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro d hdn hd0 w ⟨hre, him⟩
    by_cases hn1 : n ≤ 1
    · have hunit : d = 1 ∨ d = -1 := by omega
      rcases hunit with rfl | rfl <;> simp
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd_d : (p : ℤ) ∣ d := Int.natCast_dvd.mpr (hdn ▸ Nat.minFac_dvd n)
      obtain ⟨d₁, rfl⟩ := hp_dvd_d
      have hpne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hd₁0 : d₁ ≠ 0 := right_ne_zero_of_mul hd0
      have hlt : d₁.natAbs < n := by
        have hm : n = p * d₁.natAbs := by
          rw [← hdn, Int.natAbs_mul, Int.natAbs_natCast]
        have hpos : 0 < d₁.natAbs := Int.natAbs_pos.mpr hd₁0
        nlinarith [hp.two_le]
      have hpre : (p : ℤ) ^ 3 ∣ (w ^ 3).re :=
        dvd_trans ⟨d₁ ^ 3, by ring⟩ hre
      have hpim : (p : ℤ) ^ 3 ∣ (w ^ 3).im :=
        dvd_trans ⟨d₁ ^ 3, by ring⟩ him
      obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := prime_cube_dvd_zsqrtd hsf h4 hp w hpre hpim
      let w' : Zsqrtd D := ⟨u, v⟩
      have hw_eq : w = ⟨(p : ℤ), 0⟩ * w' := by
        ext <;> simp [w', hu, hv, Zsqrtd.re_mul, Zsqrtd.im_mul]
      have hw3_eq : w ^ 3 = ⟨(p : ℤ) ^ 3, 0⟩ * (w' ^ 3) := by
        rw [hw_eq, mul_pow]
        congr 1
        ext <;> simp [pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul]
      have hre' : d₁ ^ 3 ∣ (w' ^ 3).re := by
        rw [hw3_eq] at hre
        have h1 : (p : ℤ) ^ 3 * d₁ ^ 3 ∣ (p : ℤ) ^ 3 * (w' ^ 3).re := by
          simpa [Zsqrtd.re_mul, mul_pow] using hre
        exact (mul_dvd_mul_iff_left (pow_ne_zero 3 hpne)).mp h1
      have him' : d₁ ^ 3 ∣ (w' ^ 3).im := by
        rw [hw3_eq] at him
        have h1 : (p : ℤ) ^ 3 * d₁ ^ 3 ∣ (p : ℤ) ^ 3 * (w' ^ 3).im := by
          simpa [Zsqrtd.im_mul, mul_pow] using him
        exact (mul_dvd_mul_iff_left (pow_ne_zero 3 hpne)).mp h1
      obtain ⟨hu', hv'⟩ := ih d₁.natAbs hlt d₁ rfl hd₁0 w' ⟨hre', him'⟩
      refine ⟨?_, ?_⟩
      · obtain ⟨x, hx⟩ := hu'
        change u = d₁ * x at hx
        exact ⟨x, by rw [hu, hx]; ring⟩
      · obtain ⟨y, hy⟩ := hv'
        change v = d₁ * y at hy
        exact ⟨y, by rw [hv, hy]; ring⟩

private lemma int_norm_dvd {D : ℤ} (hsf : Squarefree D) (h4 : D % 4 ≠ 1) :
    ∀ n : ℕ, ∀ d : ℤ, d.natAbs = n → d ≠ 0 → ∀ a b : ℤ,
      d ∣ 2 * a → d ^ 2 ∣ a ^ 2 - D * b ^ 2 → d ∣ a ∧ d ∣ b := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro d hdn hd0 a b h2a hnorm
    by_cases hn1 : n ≤ 1
    · have hunit : d = 1 ∨ d = -1 := by omega
      rcases hunit with rfl | rfl <;> simp
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hp_dvd_d : (p : ℤ) ∣ d := Int.natCast_dvd.mpr (hdn ▸ Nat.minFac_dvd n)
      obtain ⟨d₁, rfl⟩ := hp_dvd_d
      have hpne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hd₁0 : d₁ ≠ 0 := right_ne_zero_of_mul hd0
      have hlt : d₁.natAbs < n := by
        have hm : n = p * d₁.natAbs := by
          rw [← hdn, Int.natAbs_mul, Int.natAbs_natCast]
        have hpos : 0 < d₁.natAbs := Int.natAbs_pos.mpr hd₁0
        nlinarith [hp.two_le]
      have hp2_norm : (p : ℤ) ^ 2 ∣ a ^ 2 - D * b ^ 2 :=
        dvd_trans ⟨d₁ ^ 2, by ring⟩ hnorm
      have hpa_hb : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
        by_cases hp2 : p = 2
        · have hp_eq : (p : ℤ) = 2 := by exact_mod_cast hp2
          have hp2_norm' : (2 : ℤ) ^ 2 ∣ a ^ 2 - D * b ^ 2 := by simpa [hp_eq] using hp2_norm
          have hp_two : Nat.Prime 2 := hp2 ▸ hp
          rw [hp_eq]
          by_cases ha2 : (2 : ℤ) ∣ a
          · refine ⟨ha2, ?_⟩
            obtain ⟨a₁, rfl⟩ := ha2
            have hDb : (2 : ℤ) ^ 2 ∣ D * b ^ 2 := by
              have hsub : (2 : ℤ) ^ 2 ∣ (2 * a₁) ^ 2 - ((2 * a₁) ^ 2 - D * b ^ 2) :=
                dvd_sub ⟨a₁ ^ 2, by ring⟩ hp2_norm'
              simpa using hsub
            exact prime_dvd_of_sq_dvd_mul_sq hp_two hsf hDb
          · exfalso
            by_cases hb2 : (2 : ℤ) ∣ b
            · obtain ⟨b₁, rfl⟩ := hb2
              obtain ⟨t, ht⟩ := hp2_norm'
              have ha_odd : a % 2 = 1 := by omega
              obtain ⟨q₁, hq₁⟩ : ∃ q₁, a = 2 * q₁ + 1 := ⟨a / 2, by omega⟩
              have ht' : 4 * t = 4 * (q₁ ^ 2 + q₁ - D * b₁ ^ 2) + 1 := by
                have h22 : (4 : ℤ) * t = a ^ 2 - D * (2 * b₁) ^ 2 := by linarith
                rw [h22, hq₁]; ring
              omega
            · obtain ⟨t, ht⟩ := hp2_norm'
              have ha_odd : a % 2 = 1 := by omega
              have hb_odd : b % 2 = 1 := by omega
              obtain ⟨q₁, hq₁⟩ : ∃ q₁, a = 2 * q₁ + 1 := ⟨a / 2, by omega⟩
              obtain ⟨q₂, hq₂⟩ : ∃ q₂, b = 2 * q₂ + 1 := ⟨b / 2, by omega⟩
              have ht' : 4 * t = 4 * (q₁ ^ 2 + q₁ - D * (q₂ ^ 2 + q₂)) + (1 - D) := by
                have h22 : (4 : ℤ) * t = a ^ 2 - D * b ^ 2 := by linarith
                rw [h22, hq₁, hq₂]; ring
              omega
        · have hp_2a : (p : ℤ) ∣ 2 * a := dvd_trans ⟨d₁, by ring⟩ h2a
          have hnp2 : ¬ (p : ℤ) ∣ 2 := by
            intro h2
            have := Int.le_of_dvd (by decide) h2
            have := hp.two_le; omega
          have hpa : (p : ℤ) ∣ a := (hpz.dvd_or_dvd hp_2a).resolve_left hnp2
          refine ⟨hpa, ?_⟩
          obtain ⟨a₁, rfl⟩ := hpa
          have hDb : (p : ℤ) ^ 2 ∣ D * b ^ 2 := by
            have hsub : (p : ℤ) ^ 2 ∣ ((p : ℤ) * a₁) ^ 2 - (((p : ℤ) * a₁) ^ 2 - D * b ^ 2) :=
              dvd_sub ⟨a₁ ^ 2, by ring⟩ hp2_norm
            simpa using hsub
          exact prime_dvd_of_sq_dvd_mul_sq hp hsf hDb
      obtain ⟨⟨a₁, rfl⟩, ⟨b₁, rfl⟩⟩ := hpa_hb
      have h2a' : d₁ ∣ 2 * a₁ := by
        have h1 : (p : ℤ) * d₁ ∣ (p : ℤ) * (2 * a₁) := by
          simpa [mul_left_comm, mul_assoc] using h2a
        exact (mul_dvd_mul_iff_left hpne).mp h1
      have hnorm' : d₁ ^ 2 ∣ a₁ ^ 2 - D * b₁ ^ 2 := by
        have h1 : (p : ℤ) ^ 2 * d₁ ^ 2 ∣ (p : ℤ) ^ 2 * (a₁ ^ 2 - D * b₁ ^ 2) := by
          simpa [show ((p : ℤ) * d₁) ^ 2 = (p : ℤ) ^ 2 * d₁ ^ 2 by ring,
            show ((p : ℤ) * a₁) ^ 2 - D * ((p : ℤ) * b₁) ^ 2 =
              (p : ℤ) ^ 2 * (a₁ ^ 2 - D * b₁ ^ 2) by ring] using hnorm
        exact (mul_dvd_mul_iff_left (pow_ne_zero 2 hpne)).mp h1
      obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := ih d₁.natAbs hlt d₁ rfl hd₁0 a₁ b₁ h2a' hnorm'
      exact ⟨⟨x, by rw [hx]; ring⟩, ⟨y, by rw [hy]; ring⟩⟩

end OMA.P_mo_39801_R1_H2

theorem OMA.solution : OMA.R_mo_39801_R1.H2 := by
  intro D hD hsf h4 I u hu hI hnp x y hroot
  by_contra hxy
  have hdenx : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
  have hdeny : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_ne_zero
  let rx : ℤ := x.num * y.den
  let ry : ℤ := y.num * x.den
  let z : Zsqrtd D := ⟨rx, ry⟩
  have hz : z ≠ 0 := by
    intro hz0
    have hrx : rx = 0 := congrArg Zsqrtd.re hz0
    have hry : ry = 0 := congrArg Zsqrtd.im hz0
    have hxnum : x.num = 0 :=
      (mul_eq_zero.mp hrx).resolve_right (Int.natCast_ne_zero.mpr y.den_ne_zero)
    have hynum : y.num = 0 :=
      (mul_eq_zero.mp hry).resolve_right (Int.natCast_ne_zero.mpr x.den_ne_zero)
    have hx0 : x = 0 := Rat.num_eq_zero.mp hxnum
    have hy0 : y = 0 := Rat.num_eq_zero.mp hynum
    exact hxy ⟨hx0, hy0⟩
  have hqrx : ((rx : ℤ) : ℚ) = x * (x.den : ℚ) * (y.den : ℚ) := by
    calc ((rx : ℤ) : ℚ) = (x.num : ℚ) * (y.den : ℚ) := by dsimp [rx]; push_cast; ring
      _ = ((x.num : ℚ) / x.den) * (x.den : ℚ) * (y.den : ℚ) := by field_simp
      _ = x * (x.den : ℚ) * (y.den : ℚ) := by rw [Rat.num_div_den x]
  have hqry : ((ry : ℤ) : ℚ) = y * (x.den : ℚ) * (y.den : ℚ) := by
    calc ((ry : ℤ) : ℚ) = (y.num : ℚ) * (x.den : ℚ) := by dsimp [ry]; push_cast; ring
      _ = ((y.num : ℚ) / y.den) * (y.den : ℚ) * (x.den : ℚ) := by field_simp
      _ = y * (x.den : ℚ) * (y.den : ℚ) := by rw [Rat.num_div_den y]; ring
  have him_q : (((u * z ^ 3).im : ℤ) : ℚ) = 0 := by
    rw [OMA.R_mo_39801_R1.cubic_is_im]
    dsimp [z]
    push_cast
    rw [hqrx, hqry]
    have hcalc : (u.im : ℚ) * (x * x.den * y.den) ^ 3 +
        3 * u.re * (x * x.den * y.den) ^ 2 * (y * x.den * y.den) +
        3 * D * u.im * (x * x.den * y.den) * (y * x.den * y.den) ^ 2 +
        D * u.re * (y * x.den * y.den) ^ 3 =
        (u.im * x ^ 3 + 3 * u.re * x ^ 2 * y +
          3 * D * u.im * x * y ^ 2 + D * u.re * y ^ 3) *
          ((x.den : ℚ) * y.den) ^ 3 := by ring
    rw [hcalc, hroot, zero_mul]
  have him : (u * z ^ 3).im = 0 := Int.cast_injective (α := ℚ) him_q
  let k : ℤ := (u * z ^ 3).re
  have huz_eq : u * z ^ 3 = (k : Zsqrtd D) := by
    rw [OMA.P_mo_39801_R1_H2.zsqrtd_intCast]
    ext <;> simp [k, him]
  have hk0 : k ≠ 0 := by
    intro hk
    rw [hk, Int.cast_zero] at huz_eq
    have hz2 : z * z ≠ 0 := fun h => (OMA.P_mo_39801_R1_H2.zsqrtd_mul_eq_zero hD h).elim hz hz
    have hz3 : z ^ 3 ≠ 0 := by
      rw [show z ^ 3 = z * (z * z) by ring]
      exact fun h => (OMA.P_mo_39801_R1_H2.zsqrtd_mul_eq_zero hD h).elim hz hz2
    rcases OMA.P_mo_39801_R1_H2.zsqrtd_mul_eq_zero hD huz_eq with hu0 | hz30
    · exact hu hu0
    · exact hz3 hz30
  let J : Ideal (Zsqrtd D) := I * Ideal.span {z}
  have hJnp : ¬ ∃ t : Zsqrtd D, J = Ideal.span {t} := by
    rintro ⟨t, ht⟩
    exact hnp (OMA.P_mo_39801_R1_H2.ideal_mul_span_principal hD I hz ht)
  have hJ3 : J ^ 3 = Ideal.span {(k : Zsqrtd D)} := by
    dsimp [J]
    rw [mul_pow, hI, Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton, huz_eq]
  let Jbar : Ideal (Zsqrtd D) := J.map (OMA.P_mo_39801_R1_H2.conj D)
  have hJbar3 : Jbar ^ 3 = Ideal.span {(k : Zsqrtd D)} := by
    dsimp [Jbar]
    rw [← Ideal.map_pow, hJ3, Ideal.map_span, Set.image_singleton, OMA.P_mo_39801_R1_H2.zsqrtd_intCast]
    rw [show OMA.P_mo_39801_R1_H2.conj D ⟨k, 0⟩ = ⟨k, 0⟩ by
      ext <;> simp [OMA.P_mo_39801_R1_H2.conj]]
  have hJbar_mul_J2 : Jbar * J ^ 2 ≤ Ideal.span {(k : Zsqrtd D)} := by
    rw [Ideal.mul_le]
    intro a ha m hm
    have ha3 : a ^ 3 ∈ Jbar ^ 3 := Ideal.pow_mem_pow ha 3
    rw [hJbar3, Ideal.mem_span_singleton] at ha3
    obtain ⟨ra, hra⟩ := ha3
    have hm3 : m ^ 3 ∈ (J ^ 2) ^ 3 := Ideal.pow_mem_pow hm 3
    have hJ23 : (J ^ 2) ^ 3 = Ideal.span {(k : Zsqrtd D) ^ 2} := by
      rw [← pow_mul, mul_comm 2 3, pow_mul, hJ3, Ideal.span_singleton_pow]
    rw [hJ23, Ideal.mem_span_singleton] at hm3
    obtain ⟨rm, hrm⟩ := hm3
    let w : Zsqrtd D := a * m
    have hw3 : w ^ 3 = ((k ^ 3 : ℤ) : Zsqrtd D) * (ra * rm) := by
      calc w ^ 3 = a ^ 3 * m ^ 3 := by dsimp [w]; ring
        _ = ((k : Zsqrtd D) * ra) * ((k : Zsqrtd D) ^ 2 * rm) := by rw [hra, hrm]
        _ = ((k ^ 3 : ℤ) : Zsqrtd D) * (ra * rm) := by push_cast; ring
    have hre_dvd : k ^ 3 ∣ (w ^ 3).re := by
      rw [hw3, OMA.P_mo_39801_R1_H2.zsqrtd_intCast]
      exact ⟨(ra * rm).re, by simp⟩
    have him_dvd : k ^ 3 ∣ (w ^ 3).im := by
      rw [hw3, OMA.P_mo_39801_R1_H2.zsqrtd_intCast]
      exact ⟨(ra * rm).im, by simp⟩
    obtain ⟨⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩⟩ :=
      OMA.P_mo_39801_R1_H2.zsqrtd_cube_dvd hsf h4 k.natAbs k rfl hk0 w ⟨hre_dvd, him_dvd⟩
    rw [Ideal.mem_span_singleton]
    refine ⟨⟨u₁, v₁⟩, ?_⟩
    rw [OMA.P_mo_39801_R1_H2.zsqrtd_intCast]
    ext <;> simp [w, hu₁, hv₁]
  have hJbar_le_J : Jbar ≤ J := by
    apply OMA.P_mo_39801_R1_H2.ideal_mul_span_cancel_le hD Jbar J (c := (k : Zsqrtd D))
    · intro hk0'
      have hre0 : k = 0 := by
        have := congrArg Zsqrtd.re hk0'
        rw [OMA.P_mo_39801_R1_H2.zsqrtd_intCast] at this
        exact this
      exact hk0 hre0
    · calc Jbar * Ideal.span {(k : Zsqrtd D)}
          = Jbar * J ^ 3 := by rw [hJ3]
        _ = (Jbar * J ^ 2) * J := by rw [show J ^ 3 = J ^ 2 * J by ring, mul_assoc]
        _ ≤ Ideal.span {(k : Zsqrtd D)} * J := Ideal.mul_mono_left hJbar_mul_J2
        _ = J * Ideal.span {(k : Zsqrtd D)} := mul_comm _ _
  have hJ_le_Jbar : J ≤ Jbar := by
    have h1 : Jbar.map (OMA.P_mo_39801_R1_H2.conj D) ≤ J.map (OMA.P_mo_39801_R1_H2.conj D) :=
      Ideal.map_mono hJbar_le_J
    simpa [Jbar, Ideal.map_map, OMA.P_mo_39801_R1_H2.conj_comp_conj, Ideal.map_id] using h1
  have hJbar_eq : Jbar = J := le_antisymm hJbar_le_J hJ_le_Jbar
  let A : Ideal ℤ := Ideal.span { m : ℤ | ∃ w ∈ J, OMA.P_mo_39801_R1_H2.nm D w = m }
  obtain ⟨d, hd⟩ := (inferInstance : A.IsPrincipal).principal
  have hk_in_J : (k : Zsqrtd D) ∈ J := by
    have hk_in_J3 : (k : Zsqrtd D) ∈ J ^ 3 :=
      hJ3.symm ▸ Ideal.subset_span (Set.mem_singleton _)
    have hJ3_le_J : J ^ 3 ≤ J := by
      rw [show J ^ 3 = J ^ 2 * J by ring]
      exact Ideal.mul_le_right
    exact hJ3_le_J hk_in_J3
  have hk2_in_A : k ^ 2 ∈ A := by
    apply Ideal.subset_span
    refine ⟨(k : Zsqrtd D), hk_in_J, ?_⟩
    rw [OMA.P_mo_39801_R1_H2.zsqrtd_intCast]
    simp [OMA.P_mo_39801_R1_H2.nm]
  have hd0 : d ≠ 0 := by
    rw [hd, Ideal.mem_span_singleton] at hk2_in_A
    obtain ⟨t, ht⟩ := hk2_in_A
    intro hd_zero
    rw [hd_zero, zero_mul] at ht
    exact hk0 (sq_eq_zero_iff.mp ht)
  have hd_in_J2 : (d : Zsqrtd D) ∈ J ^ 2 := by
    let B : Ideal ℤ := (J ^ 2).comap (Int.castRingHom (Zsqrtd D))
    have hAB : A ≤ B := by
      rw [Ideal.span_le]
      rintro m ⟨w, hw, rfl⟩
      change ((OMA.P_mo_39801_R1_H2.nm D w : ℤ) : Zsqrtd D) ∈ J ^ 2
      rw [← OMA.P_mo_39801_R1_H2.mul_conj_eq_nm]
      have hwbar : OMA.P_mo_39801_R1_H2.conj D w ∈ J := by
        rw [← hJbar_eq]
        exact Ideal.mem_map_of_mem (OMA.P_mo_39801_R1_H2.conj D) hw
      simpa [sq] using Ideal.mul_mem_mul hw hwbar
    have hdA : d ∈ A := hd.symm ▸ Ideal.subset_span (Set.mem_singleton d)
    exact hAB hdA
  have hJ2_le_d : J ^ 2 ≤ Ideal.span {(d : Zsqrtd D)} := by
    rw [sq, Ideal.mul_le]
    intro w₁ hw₁ w₂ hw₂
    have hw2bar : OMA.P_mo_39801_R1_H2.conj D w₂ ∈ J := by
      rw [← hJbar_eq]
      exact Ideal.mem_map_of_mem (OMA.P_mo_39801_R1_H2.conj D) hw₂
    have hsum : w₁ + OMA.P_mo_39801_R1_H2.conj D w₂ ∈ J := J.add_mem hw₁ hw2bar
    have hnm1 : d ∣ OMA.P_mo_39801_R1_H2.nm D w₁ := by
      have : OMA.P_mo_39801_R1_H2.nm D w₁ ∈ A := Ideal.subset_span ⟨w₁, hw₁, rfl⟩
      rwa [hd, Ideal.mem_span_singleton] at this
    have hnm2 : d ∣ OMA.P_mo_39801_R1_H2.nm D w₂ := by
      have : OMA.P_mo_39801_R1_H2.nm D w₂ ∈ A := Ideal.subset_span ⟨w₂, hw₂, rfl⟩
      rwa [hd, Ideal.mem_span_singleton] at this
    have hnmsum : d ∣ OMA.P_mo_39801_R1_H2.nm D (w₁ + OMA.P_mo_39801_R1_H2.conj D w₂) := by
      have : OMA.P_mo_39801_R1_H2.nm D (w₁ + OMA.P_mo_39801_R1_H2.conj D w₂) ∈ A :=
        Ideal.subset_span ⟨w₁ + OMA.P_mo_39801_R1_H2.conj D w₂, hsum, rfl⟩
      rwa [hd, Ideal.mem_span_singleton] at this
    have h2a : d ∣ 2 * (w₁ * w₂).re := by
      have heq2a : 2 * (w₁ * w₂).re =
          OMA.P_mo_39801_R1_H2.nm D (w₁ + OMA.P_mo_39801_R1_H2.conj D w₂) -
            OMA.P_mo_39801_R1_H2.nm D w₁ - OMA.P_mo_39801_R1_H2.nm D w₂ := by
        rw [OMA.P_mo_39801_R1_H2.nm_add_conj]; ring
      rw [heq2a]
      exact dvd_sub (dvd_sub hnmsum hnm1) hnm2
    have hnorm : d ^ 2 ∣ (w₁ * w₂).re ^ 2 - D * (w₁ * w₂).im ^ 2 := by
      change d ^ 2 ∣ OMA.P_mo_39801_R1_H2.nm D (w₁ * w₂)
      rw [OMA.P_mo_39801_R1_H2.nm_mul, sq]
      exact mul_dvd_mul hnm1 hnm2
    obtain ⟨⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩⟩ :=
      OMA.P_mo_39801_R1_H2.int_norm_dvd hsf h4 d.natAbs d rfl hd0
        (w₁ * w₂).re (w₁ * w₂).im h2a hnorm
    rw [Ideal.mem_span_singleton]
    refine ⟨⟨u₁, v₁⟩, ?_⟩
    rw [OMA.P_mo_39801_R1_H2.zsqrtd_intCast]
    ext <;> simp [hu₁, hv₁]
  have hJ2_eq : J ^ 2 = Ideal.span {(d : Zsqrtd D)} :=
    le_antisymm hJ2_le_d (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hd_in_J2))
  have hJd : J * Ideal.span {(d : Zsqrtd D)} = Ideal.span {(k : Zsqrtd D)} := by
    rw [← hJ2_eq, ← show J ^ 3 = J * J ^ 2 by ring, hJ3]
  have hd_cast_ne : (d : Zsqrtd D) ≠ 0 := by
    intro h0
    have := congrArg Zsqrtd.re h0
    rw [OMA.P_mo_39801_R1_H2.zsqrtd_intCast] at this
    exact hd0 this
  exact hJnp (OMA.P_mo_39801_R1_H2.ideal_mul_span_principal hD J hd_cast_ne hJd)
