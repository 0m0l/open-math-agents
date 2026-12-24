import OMAStatements.S_mo_288868
import Mathlib

/-!
# Disproof of MO 288868

We prove that for every prime `p` and every perfect field `k` of characteristic `p` strictly
larger than its prime field `𝔽_p`, the fraction field `Frac(W(k))` of the Witt vectors does not
eliminate quantifiers in the Macintyre language (`macintyreLanguage`).
-/

namespace OMA.Mo288868Proof

noncomputable section

open Polynomial FirstOrder FirstOrder.Language WittVector OMA.S_mo_288868

universe u

section Helpers

lemma isUnit_mul_inv {R : Type*} [CommRing R] {x : R} (hx : IsUnit x) :
    x * ((hx.unit⁻¹ : Rˣ) : R) = 1 := by
  have h := Units.mul_inv hx.unit
  rw [hx.unit_spec] at h
  exact h

lemma isUnit_inv_mul {R : Type*} [CommRing R] {x : R} (hx : IsUnit x) :
    ((hx.unit⁻¹ : Rˣ) : R) * x = 1 := by
  rw [mul_comm, isUnit_mul_inv hx]

end Helpers

section WittBasics

abbrev W (p : ℕ) (k : Type u) [CommRing k] := WittVector p k
abbrev K (p : ℕ) (k : Type u) [Fact p.Prime] [Field k] [CharP k p] [PerfectRing k p] :=
  FractionRing (WittVector p k)

abbrev res {p : ℕ} [Fact p.Prime] {k : Type u} [CommRing k] : W p k →+* k :=
  WittVector.constantCoeff
abbrev toK {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p] :
    W p k →+* K p k :=
  algebraMap (W p k) (K p k)

lemma res_teich {p : ℕ} [Fact p.Prime] {k : Type u} [CommRing k] (c : k) :
    res (WittVector.teichmuller p c) = c := by
  simp [res]

section WittCharP

variable {p : ℕ} [hp : Fact p.Prime] {k : Type u} [Field k] [CharP k p]

lemma p_ne_zero_W : (p : W p k) ≠ 0 :=
  WittVector.p_nonzero p k

lemma res_p : res (p : W p k) = 0 := by
  simp [res]

lemma res_two {k : Type u} [Field k] [CharP k 2] : res (2 : W 2 k) = 0 := by
  have := res_p (p := 2) (k := k)
  simpa only [Nat.cast_ofNat] using this

lemma two_ne_zero_W {k : Type u} [Field k] [CharP k 2] : (2 : W 2 k) ≠ 0 := by
  have := p_ne_zero_W (p := 2) (k := k)
  simpa only [Nat.cast_ofNat] using this

lemma res_one_add_p_mul (x : W p k) : res (1 + (p : W p k) * x) = 1 := by
  rw [map_add, map_one, map_mul, res_p, zero_mul, add_zero]

lemma res_one_add_four_mul {k : Type u} [Field k] [CharP k 2] (x : W 2 k) :
    res (1 + (2 : W 2 k) ^ 2 * x) = 1 := by
  rw [map_add, map_one, map_mul, map_pow, res_two, zero_pow (by norm_num), zero_mul, add_zero]

lemma res_odd_int {k : Type u} [Field k] [CharP k 2] {w : ℤ} (hw : ¬ (2 : ℤ) ∣ w) :
    res (w : W 2 k) = 1 := by
  have hdiv : w = 1 + 2 * (w / 2) := by omega
  have hW : (w : W 2 k) = 1 + (2 : W 2 k) * ((w / 2 : ℤ) : W 2 k) := by
    have := congrArg (fun z : ℤ => (z : W 2 k)) hdiv
    simpa only [Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_ofNat] using this
  rw [hW, map_add, map_one, map_mul, res_two, zero_mul, add_zero]

lemma p_not_isUnit : ¬ IsUnit (p : W p k) :=
  (WittVector.irreducible p).not_isUnit

lemma isUnit_iff_res_ne_zero (x : W p k) : IsUnit x ↔ res x ≠ 0 := by
  constructor
  · intro hx
    have h := hx.map (res : W p k →+* k)
    exact isUnit_iff_ne_zero.mp h
  · intro hx
    exact WittVector.isUnit_of_coeff_zero_ne_zero x hx

lemma p_pow_dvd_mul_unit_iff {m n : ℕ} {u : W p k} (hu : IsUnit u) :
    (p : W p k) ^ m ∣ (p : W p k) ^ n * u ↔ m ≤ n := by
  constructor
  · intro h
    by_contra hlt
    have hlt' : n < m := Nat.lt_of_not_le hlt
    obtain ⟨d, hd⟩ := h
    have hsplit : m = n + (m - n) := (Nat.add_sub_of_le (le_of_lt hlt')).symm
    rw [hsplit, pow_add, mul_assoc] at hd
    have hpn : (p : W p k) ^ n ≠ 0 := pow_ne_zero n p_ne_zero_W
    have hcancel : u = (p : W p k) ^ (m - n) * d := mul_left_cancel₀ hpn hd
    have hpos : 0 < m - n := Nat.sub_pos_of_lt hlt'
    have hres : res u = 0 := by
      rw [hcancel, map_mul, map_pow, res_p, zero_pow (Nat.ne_of_gt hpos), zero_mul]
    exact (isUnit_iff_res_ne_zero u).mp hu hres
  · intro hle
    exact dvd_mul_of_dvd_left (pow_dvd_pow (p : W p k) hle) u

lemma eq_pow_p_mul_unit_unique {m₁ m₂ : ℕ} {u₁ u₂ : W p k} (hu₁ : IsUnit u₁) (hu₂ : IsUnit u₂)
    (h : (p : W p k) ^ m₁ * u₁ = (p : W p k) ^ m₂ * u₂) : m₁ = m₂ ∧ u₁ = u₂ := by
  have h12 : m₁ ≤ m₂ := (p_pow_dvd_mul_unit_iff hu₂).mp ⟨u₁, h.symm⟩
  have h21 : m₂ ≤ m₁ := (p_pow_dvd_mul_unit_iff hu₁).mp ⟨u₂, h⟩
  have hm : m₁ = m₂ := le_antisymm h12 h21
  subst hm
  exact ⟨rfl, mul_left_cancel₀ (pow_ne_zero m₁ p_ne_zero_W) h⟩

lemma exists_pow_mul_of_coprime_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    {u : W p k} (hu : IsUnit u) :
    (∃ v : W p k, v ^ (a * b) = u) ↔ (∃ v₁ : W p k, v₁ ^ a = u) ∧ (∃ v₂ : W p k, v₂ ^ b = u) := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨⟨v ^ b, by rw [← pow_mul, mul_comm, hv]⟩, ⟨v ^ a, by rw [← pow_mul, hv]⟩⟩
  · rintro ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩
    have hv₁u : IsUnit v₁ := (isUnit_iff_res_ne_zero v₁).mpr fun h0 =>
      (isUnit_iff_res_ne_zero u).mp hu (by rw [← hv₁, map_pow, h0, zero_pow (Nat.ne_of_gt ha)])
    have hv₂u : IsUnit v₂ := (isUnit_iff_res_ne_zero v₂).mpr fun h0 =>
      (isUnit_iff_res_ne_zero u).mp hu (by rw [← hv₂, map_pow, h0, zero_pow (Nat.ne_of_gt hb)])
    let uU : (W p k)ˣ := hu.unit
    let v₁U : (W p k)ˣ := hv₁u.unit
    let v₂U : (W p k)ˣ := hv₂u.unit
    have hv₁U : v₁U ^ a = uU := Units.ext (by simpa [v₁U, uU] using hv₁)
    have hv₂U : v₂U ^ b = uU := Units.ext (by simpa [v₂U, uU] using hv₂)
    have hbez : (1 : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b := by
      have := Nat.gcd_eq_gcd_ab a b
      rw [hab.gcd_eq_one] at this
      simpa using this
    let wU : (W p k)ˣ := v₂U ^ (Nat.gcdA a b) * v₁U ^ (Nat.gcdB a b)
    refine ⟨(wU : W p k), ?_⟩
    have hwU : wU ^ (a * b) = uU := by
      calc
        wU ^ (a * b)
          = (v₂U ^ (Nat.gcdA a b)) ^ (a * b) * (v₁U ^ (Nat.gcdB a b)) ^ (a * b) := mul_pow _ _ _
        _ = (v₂U ^ (Nat.gcdA a b)) ^ ((a * b : ℕ) : ℤ) *
              (v₁U ^ (Nat.gcdB a b)) ^ ((a * b : ℕ) : ℤ) := by
            rw [zpow_natCast, zpow_natCast]
        _ = (v₂U ^ (b : ℤ)) ^ ((a : ℤ) * Nat.gcdA a b) *
              (v₁U ^ (a : ℤ)) ^ ((b : ℤ) * Nat.gcdB a b) := by
            rw [← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, Nat.cast_mul]
            congr 2 <;> ring
        _ = uU ^ ((a : ℤ) * Nat.gcdA a b) * uU ^ ((b : ℤ) * Nat.gcdB a b) := by
            rw [zpow_natCast, hv₂U, zpow_natCast, hv₁U]
        _ = uU ^ ((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b) := (zpow_add _ _ _).symm
        _ = uU ^ (1 : ℤ) := by rw [← hbez]
        _ = uU := zpow_one uU
    exact congrArg Units.val hwU

/-- Canonical ring embedding `W(𝔽_p) →+* W(k)`. -/
def zpHom (p : ℕ) [Fact p.Prime] (k : Type u) [CommRing k] [CharP k p] :
    W p (ZMod p) →+* W p k :=
  WittVector.map (ZMod.castHom (dvd_refl p) k)

lemma intCast_mem_range_zpHom (w : ℤ) :
    (w : W p k) ∈ Set.range (zpHom p k) :=
  ⟨(w : W p (ZMod p)), map_intCast (zpHom p k) w⟩

lemma teich_intCast_mem_range_zpHom (w : ℤ) :
    WittVector.teichmuller p (w : k) ∈ Set.range (zpHom p k) := by
  refine ⟨WittVector.teichmuller p (w : ZMod p), ?_⟩
  rw [zpHom, WittVector.map_teichmuller, map_intCast]

lemma inv_unit_mem_range_zpHom {x : W p k}
    (hx : x ∈ Set.range (zpHom p k)) (hu : IsUnit x) :
    ((hu.unit⁻¹ : (W p k)ˣ) : W p k) ∈ Set.range (zpHom p k) := by
  obtain ⟨y, rfl⟩ := hx
  have hy0 : y.coeff 0 ≠ 0 := by
    intro h0
    have h1 : res (zpHom p k y) = 0 := by
      simp [res, zpHom, h0]
    exact (isUnit_iff_res_ne_zero _).mp hu h1
  have hyu : IsUnit y := WittVector.isUnit_of_coeff_zero_ne_zero y hy0
  refine ⟨((hyu.unit⁻¹ : (W p (ZMod p))ˣ) : W p (ZMod p)), ?_⟩
  have hmul : zpHom p k ((hyu.unit⁻¹ : (W p (ZMod p))ˣ) : W p (ZMod p)) * zpHom p k y = 1 := by
    rw [← map_mul, isUnit_inv_mul hyu, map_one]
  have hmul2 : ((hu.unit⁻¹ : (W p k)ˣ) : W p k) * zpHom p k y = 1 := isUnit_inv_mul hu
  exact mul_right_cancel₀ hu.ne_zero (hmul.trans hmul2.symm)

end WittCharP

variable {p : ℕ} [hp : Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]

lemma toK_injective : Function.Injective (toK : W p k →+* K p k) :=
  IsFractionRing.injective (W p k) (K p k)

lemma p_ne_zero_K : (p : K p k) ≠ 0 := by
  intro h
  have h1 : toK (p : W p k) = 0 := by rw [map_natCast]; exact h
  exact p_ne_zero_W (toK_injective (h1.trans (map_zero toK).symm))

lemma p_dvd_iff_res_eq_zero (x : W p k) : (p : W p k) ∣ x ↔ res x = 0 := by
  rw [← Ideal.mem_span_singleton, WittVector.mem_span_p_iff_coeff_zero_eq_zero]
  rfl

lemma exists_zpow_p_mul_unit_K (x : K p k) (hx : x ≠ 0) :
    ∃ (z : ℤ) (u : (W p k)ˣ), x = (p : K p k) ^ z * toK (u : W p k) := by
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (W p k)) x
  have hb0 : (b : W p k) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have ha0 : a ≠ 0 := by
    intro ha
    rw [ha, map_zero] at hab
    have hbx : toK (b : W p k) ≠ 0 := fun h0 => hb0 (toK_injective (h0.trans (map_zero toK).symm))
    exact hx (mul_eq_zero.mp hab |>.resolve_right hbx)
  obtain ⟨ma, ua, rfl⟩ := WittVector.exists_eq_pow_p_mul' a ha0
  obtain ⟨mb, ub, hbeq⟩ := WittVector.exists_eq_pow_p_mul' (b : W p k) hb0
  refine ⟨(ma : ℤ) - (mb : ℤ), ua * ub⁻¹, ?_⟩
  have hK : x * ((p : K p k) ^ mb * toK (ub : W p k)) =
      (p : K p k) ^ ma * toK (ua : W p k) := by
    rw [← map_natCast toK p, ← map_pow, ← map_mul, ← hbeq, hab, map_mul, map_pow, map_natCast]
  have hpK : (p : K p k) ≠ 0 := p_ne_zero_K
  have hubK : toK (ub : W p k) ≠ 0 := fun h0 =>
    ub.ne_zero (toK_injective (h0.trans (map_zero toK).symm))
  have hmul : (p : K p k) ^ ((ma : ℤ) - (mb : ℤ)) * toK ((ua * ub⁻¹ : (W p k)ˣ) : W p k) *
      ((p : K p k) ^ mb * toK (ub : W p k)) = (p : K p k) ^ ma * toK (ua : W p k) := by
    rw [Units.val_mul, map_mul]
    have hinv : toK ((ub⁻¹ : (W p k)ˣ) : W p k) * toK (ub : W p k) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    have hpow : (p : K p k) ^ ((ma : ℤ) - (mb : ℤ)) * (p : K p k) ^ mb = (p : K p k) ^ ma := by
      rw [← zpow_natCast (p : K p k) mb, ← zpow_add₀ hpK, sub_add_cancel, zpow_natCast]
    calc
      (p : K p k) ^ ((ma : ℤ) - (mb : ℤ)) *
          (toK (ua : W p k) * toK ((ub⁻¹ : (W p k)ˣ) : W p k)) *
          ((p : K p k) ^ mb * toK (ub : W p k))
        = ((p : K p k) ^ ((ma : ℤ) - (mb : ℤ)) * (p : K p k) ^ mb) *
            (toK (ua : W p k) * (toK ((ub⁻¹ : (W p k)ˣ) : W p k) * toK (ub : W p k))) := by ring
      _ = (p : K p k) ^ ma * toK (ua : W p k) := by rw [hpow, hinv, mul_one]
  exact mul_right_cancel₀ (mul_ne_zero (pow_ne_zero mb hpK) hubK) (hK.trans hmul.symm)

lemma zpow_p_mul_unit_K_unique {z₁ z₂ : ℤ} {u₁ u₂ : (W p k)ˣ}
    (h : (p : K p k) ^ z₁ * toK (u₁ : W p k) = (p : K p k) ^ z₂ * toK (u₂ : W p k)) :
    z₁ = z₂ ∧ u₁ = u₂ := by
  have hpK : (p : K p k) ≠ 0 := p_ne_zero_K
  wlog hle : z₁ ≤ z₂ generalizing z₁ z₂ u₁ u₂
  · have h' := this h.symm (le_of_not_ge hle)
    exact ⟨h'.1.symm, h'.2.symm⟩
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hle)
  have hz2 : z₂ = z₁ + (d : ℤ) := by omega
  rw [hz2, zpow_add₀ hpK, zpow_natCast, mul_assoc] at h
  have h1 : toK (u₁ : W p k) = (p : K p k) ^ d * toK (u₂ : W p k) :=
    mul_left_cancel₀ (zpow_ne_zero z₁ hpK) h
  have hW : (p : W p k) ^ 0 * (u₁ : W p k) = (p : W p k) ^ d * (u₂ : W p k) := by
    apply toK_injective
    simpa [toK, map_mul, map_pow, map_natCast] using h1
  have hu := eq_pow_p_mul_unit_unique u₁.isUnit u₂.isUnit hW
  have hd0 : d = 0 := hu.1.symm
  refine ⟨by omega, Units.ext hu.2⟩

lemma mem_range_toK_iff_nonneg {z : ℤ} {u : (W p k)ˣ} :
    (p : K p k) ^ z * toK (u : W p k) ∈ Set.range (toK : W p k →+* K p k) ↔ 0 ≤ z := by
  constructor
  · rintro ⟨w, hw⟩
    have hw0 : w ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hw
      have hne : (p : K p k) ^ z * toK (u : W p k) ≠ 0 :=
        mul_ne_zero (zpow_ne_zero z p_ne_zero_K)
          (fun h => u.ne_zero (toK_injective (h.trans (map_zero toK).symm)))
      exact hne hw.symm
    obtain ⟨m, v, rfl⟩ := WittVector.exists_eq_pow_p_mul' w hw0
    have hK : (p : K p k) ^ (m : ℤ) * toK (v : W p k) = (p : K p k) ^ z * toK (u : W p k) := by
      simpa [toK, map_mul, map_pow, map_natCast, zpow_natCast] using hw
    have hm := (zpow_p_mul_unit_K_unique hK).1
    omega
  · intro hz
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    refine ⟨(p : W p k) ^ m * (u : W p k), ?_⟩
    simp [toK, map_mul, map_pow, map_natCast, zpow_natCast]

lemma exists_pow_K_iff_W {n : ℕ} (hn : 0 < n) {z : ℤ} {u : (W p k)ˣ} :
    (∃ y : K p k, y ^ n = (p : K p k) ^ z * toK (u : W p k)) ↔
      ((n : ℤ) ∣ z ∧ ∃ v : W p k, v ^ n = (u : W p k)) := by
  constructor
  · rintro ⟨y, hy⟩
    have hy0 : y ≠ 0 := by
      intro h0
      rw [h0, zero_pow (Nat.ne_of_gt hn)] at hy
      have hne : (p : K p k) ^ z * toK (u : W p k) ≠ 0 :=
        mul_ne_zero (zpow_ne_zero z p_ne_zero_K)
          (fun h => u.ne_zero (toK_injective (h.trans (map_zero toK).symm)))
      exact hne hy.symm
    obtain ⟨w, v, rfl⟩ := exists_zpow_p_mul_unit_K y hy0
    have hy' : (p : K p k) ^ (w * (n : ℤ)) * toK ((v ^ n : (W p k)ˣ) : W p k) =
        (p : K p k) ^ z * toK (u : W p k) := by
      rw [mul_pow, ← zpow_natCast ((p : K p k) ^ w) n, ← zpow_mul, ← map_pow] at hy
      simpa only [Units.val_pow_eq_pow_val] using hy
    have huniq := zpow_p_mul_unit_K_unique hy'
    refine ⟨⟨w, by linarith [huniq.1]⟩, (v : W p k), ?_⟩
    exact congrArg Units.val huniq.2
  · rintro ⟨⟨w, hw⟩, v, hv⟩
    refine ⟨(p : K p k) ^ w * toK v, ?_⟩
    rw [mul_pow, ← zpow_natCast ((p : K p k) ^ w) n, ← zpow_mul, ← map_pow, hv, hw,
      mul_comm (n : ℤ) w]

lemma res_div_pow_p_of_mem_range_zpHom {x c : W p k} {t : ℕ}
    (hx : x ∈ Set.range (zpHom p k)) (h : x = (p : W p k) ^ t * c) :
    ∃ m : ℕ, (m : k) = res c := by
  obtain ⟨y, rfl⟩ := hx
  have hcoeff : ∀ i < t, y.coeff i = 0 := by
    intro i hi
    have hmem : zpHom p k y ∈ Ideal.span {(p : W p k) ^ t} :=
      Ideal.mem_span_singleton.mpr ⟨c, h⟩
    have hxi : (zpHom p k y).coeff i = 0 :=
      (WittVector.mem_span_p_pow_iff_le_coeff_eq_zero (zpHom p k y) t).mp hmem i hi
    simp only [zpHom, WittVector.map_coeff] at hxi
    exact RingHom.injective (ZMod.castHom (dvd_refl p) k) (hxi.trans (map_zero _).symm)
  have hymem : y ∈ Ideal.span {(p : W p (ZMod p)) ^ t} :=
    (WittVector.mem_span_p_pow_iff_le_coeff_eq_zero y t).mpr hcoeff
  obtain ⟨y', hy'⟩ := Ideal.mem_span_singleton.mp hymem
  have hc : c = zpHom p k y' := by
    apply mul_left_cancel₀ (pow_ne_zero t p_ne_zero_W)
    calc
      (p : W p k) ^ t * c = zpHom p k y := h.symm
      _ = zpHom p k ((p : W p (ZMod p)) ^ t * y') := by rw [hy']
      _ = (p : W p k) ^ t * zpHom p k y' := by rw [map_mul, map_pow, map_natCast]
  refine ⟨(y'.coeff 0).val, ?_⟩
  rw [hc]
  have hres_eq : res (zpHom p k y') = ZMod.castHom (dvd_refl p) k (y'.coeff 0) := rfl
  conv_rhs => rw [hres_eq, ← ZMod.natCast_zmod_val (y'.coeff 0), map_natCast]

lemma eq_zero_of_forall_p_pow_dvd {y : W p k} (h : ∀ n : ℕ, (p : W p k) ^ n ∣ y) : y = 0 := by
  ext n
  rw [WittVector.zero_coeff]
  have hmem : y ∈ Ideal.span {(p : W p k) ^ (n + 1)} := Ideal.mem_span_singleton.mpr (h (n + 1))
  exact (WittVector.mem_span_p_pow_iff_le_coeff_eq_zero y (n + 1)).mp hmem n (Nat.lt_succ_self n)

lemma exists_limit_of_cauchy {x : ℕ → W p k}
    (h : ∀ n : ℕ, (p : W p k) ^ (n + 1) ∣ (x (n + 1) - x n)) :
    ∃ w : W p k, ∀ n : ℕ, (p : W p k) ^ n ∣ (w - x n) := by
  refine ⟨WittVector.mk p (fun i => (x (i + 1)).coeff i), ?_⟩
  intro n
  rw [← Ideal.mem_span_singleton, WittVector.mem_span_p_pow_iff_le_coeff_eq_zero,
      ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero]
  intro i hi
  simp only [WittVector.coeff_mk]
  have hstep : ∀ m : ℕ, i < m → (x (i + 1)).coeff i = (x m).coeff i := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hEq : i = m
      · subst hEq; rfl
      · have him : i < m := by omega
        have hprev := ih him
        have hmem : x (m + 1) - x m ∈ Ideal.span {(p : W p k) ^ (m + 1)} :=
          Ideal.mem_span_singleton.mpr (h m)
        have hcoeff := (WittVector.mem_span_p_pow_iff_le_coeff_eq_zero _ (m + 1)).mp hmem
        have heq := (WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero.mpr hcoeff) i (by omega)
        exact hprev.trans heq.symm
  exact hstep n hi

end WittBasics

section HenselAndPowers

lemma pow_add_taylor {R : Type*} [CommRing R] (n : ℕ) (x h : R) :
    ∃ q : R, (x + h) ^ n = x ^ n + (n : R) * x ^ (n - 1) * h + h ^ 2 * q := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    cases n with
    | zero => exact ⟨0, by simp⟩
    | succ m =>
      refine ⟨(m + 1 : R) * x ^ m + q * (x + h), ?_⟩
      rw [pow_succ, hq]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring

lemma poly_taylor_sq {R : Type*} [CommRing R] (g : R[X]) (x h : R) :
    ∃ q : R, g.eval (x + h) = g.eval x + g.derivative.eval x * h + h ^ 2 * q := by
  induction g using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    obtain ⟨q₁, hq₁⟩ := ih₁
    obtain ⟨q₂, hq₂⟩ := ih₂
    refine ⟨q₁ + q₂, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.derivative_add, hq₁, hq₂]
    ring
  | monomial n a =>
    obtain ⟨q, hq⟩ := pow_add_taylor n x h
    refine ⟨a * q, ?_⟩
    simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial, hq]
    ring

lemma poly_eval_sub_dvd {R : Type*} [CommRing R] (g : R[X]) (x y : R) :
    (x - y) ∣ (g.eval x - g.eval y) := by
  obtain ⟨q, hq⟩ := poly_taylor_sq g y (x - y)
  have hxy : y + (x - y) = x := by ring
  rw [hxy] at hq
  refine ⟨g.derivative.eval y + (x - y) * q, ?_⟩
  rw [hq]
  ring

/-- For odd prime `p`, `(1 + p^t * y)^p = 1 + p^(t+1) * y + p^(t+2) * d` for `t ≥ 1`. -/
lemma one_add_p_pow_step_odd {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R]
    (hp3 : 3 ≤ p) (t : ℕ) (ht : 1 ≤ t) (y : R) :
    ∃ d : R, (1 + (p : R) ^ t * y) ^ p =
      1 + (p : R) ^ (t + 1) * y + (p : R) ^ (t + 2) * d := by
  have hbin : (1 + (p : R) ^ t * y) ^ p =
      ∑ i ∈ Finset.range (p + 1), ((p : R) ^ t * y) ^ i * 1 ^ (p - i) * (p.choose i : R) := by
    rw [add_comm, add_pow]
  have hsplit : ∑ i ∈ Finset.range (p + 1), ((p : R) ^ t * y) ^ i * (p.choose i : R) =
      1 + (p : R) ^ (t + 1) * y +
      ∑ i ∈ Finset.Ico 2 (p + 1), ((p : R) ^ t * y) ^ i * (p.choose i : R) := by
    have h01 : Finset.range (p + 1) = {0, 1} ∪ Finset.Ico 2 (p + 1) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Ico]
      omega
    have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Ico 2 (p + 1)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi1
      simp only [Finset.mem_Ico] at hi2
      omega
    rw [h01, Finset.sum_union hdisj, Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      Nat.choose_one_right, pow_succ']
    ring
  have hdvd : (p : R) ^ (t + 2) ∣
      ∑ i ∈ Finset.Ico 2 (p + 1), ((p : R) ^ t * y) ^ i * (p.choose i : R) := by
    apply Finset.dvd_sum
    intro i hi
    simp only [Finset.mem_Ico] at hi
    rw [mul_pow, ← pow_mul]
    by_cases hip : i = p
    · rw [hip]
      have hle : t + 2 ≤ t * p := by nlinarith
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow (p : R) hle) _) _
    · have hip' : i < p := by omega
      have hch : p ∣ p.choose i := hp.1.dvd_choose_self (by omega) hip'
      obtain ⟨c, hc⟩ := hch
      rw [hc, Nat.cast_mul]
      have hrew : (p : R) ^ (t * i) * y ^ i * ((p : R) * (c : R)) =
          (p : R) ^ (t * i + 1) * (y ^ i * (c : R)) := by rw [pow_succ]; ring
      rw [hrew]
      have hle : t + 2 ≤ t * i + 1 := by nlinarith
      exact dvd_mul_of_dvd_left (pow_dvd_pow (p : R) hle) _
  obtain ⟨d, hd⟩ := hdvd
  refine ⟨d, ?_⟩
  rw [hbin]
  simp only [one_pow, mul_one]
  rw [hsplit, hd]

def wp (k : Type u) [CommRing k] : Set k := {x : k | ∃ c : k, c ^ 2 + c = x}

lemma exists_pth_root_iter_k {p : ℕ} {k : Type u} [Field k] [PerfectRing k p]
    (c : k) (r : ℕ) : ∃ x : k, x ^ (p ^ r) = c := by
  induction r with
  | zero => exact ⟨c, by simp⟩
  | succ r ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨x, hx⟩ := (PerfectRing.bijective_frobenius (R := k) (p := p)).surjective z
    refine ⟨x, ?_⟩
    rw [pow_succ', pow_mul, ← hz]
    exact congrArg (· ^ (p ^ r)) hx

lemma res_pow_p_iter_eq_one_iff {p : ℕ} {k : Type u} [Field k] [PerfectRing k p]
    {x : k} {r : ℕ} : x ^ (p ^ r) = 1 ↔ x = 1 := by
  have hinj : ∀ s : ℕ, Function.Injective (fun y : k => y ^ (p ^ s)) := by
    intro s
    induction s with
    | zero =>
      intro a b hab
      simpa using hab
    | succ s ih =>
      intro a b hab
      dsimp only at hab
      rw [pow_succ', pow_mul, pow_mul] at hab
      exact (PerfectRing.bijective_frobenius (R := k) (p := p)).injective (ih hab)
  constructor
  · intro h
    exact hinj r (by simpa using h)
  · intro h
    rw [h, one_pow]

lemma one_add_p_pow_poly_odd {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p]
    (hp3 : 3 ≤ p) (r : ℕ) (hr : 1 ≤ r) :
    ∃ h : (W p k)[X],
      (1 + Polynomial.C (p : W p k) * Polynomial.X) ^ (p ^ r) =
        1 + Polynomial.C ((p : W p k) ^ (r + 1)) * h ∧
      h.map res = Polynomial.X := by
  induction r, hr using Nat.le_induction with
  | base =>
    obtain ⟨d, hd⟩ := one_add_p_pow_step_odd (R := (W p k)[X]) hp3 1 (le_refl 1) Polynomial.X
    have hcast : (p : (W p k)[X]) = Polynomial.C (p : W p k) := by simp
    rw [hcast, pow_one] at hd
    refine ⟨Polynomial.X + Polynomial.C (p : W p k) * d, ?_, ?_⟩
    · rw [pow_one, hd, map_pow]
      ring
    · simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
        res_p, map_zero, zero_mul, add_zero]
  | succ r hr ih =>
    obtain ⟨h, hh, hmap⟩ := ih
    obtain ⟨d, hd⟩ := one_add_p_pow_step_odd (R := (W p k)[X]) hp3 (r + 1) (by omega) h
    have hcast : (p : (W p k)[X]) = Polynomial.C (p : W p k) := by simp
    rw [hcast] at hd
    refine ⟨h + Polynomial.C (p : W p k) * d, ?_, ?_⟩
    · rw [pow_succ, pow_mul, hh, map_pow, hd, map_pow]
      ring
    · simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, res_p, map_zero,
        zero_mul, add_zero, hmap]

lemma one_add_two_pow_poly {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p]
    (hp2 : p = 2) (r : ℕ) (hr : 1 ≤ r) :
    ∃ h : (W p k)[X],
      (1 + Polynomial.C (p : W p k) * Polynomial.X) ^ (p ^ r) =
        1 + Polynomial.C ((p : W p k) ^ (r + 1)) * h ∧
      h.map res = Polynomial.X + Polynomial.X ^ 2 := by
  subst hp2
  have hC2 : Polynomial.C ((2 : ℕ) : W 2 k) = (2 : (W 2 k)[X]) := by
    rw [Nat.cast_ofNat, map_ofNat]
  have hC2' : Polynomial.C (2 : W 2 k) = (2 : (W 2 k)[X]) := map_ofNat Polynomial.C 2
  induction r, hr using Nat.le_induction with
  | base =>
    refine ⟨Polynomial.X + Polynomial.X ^ 2, ?_, ?_⟩
    · rw [pow_one, map_pow, hC2]
      ring
    · simp [Polynomial.map_add, Polynomial.map_pow]
  | succ r hr ih =>
    obtain ⟨h, hh, hmap⟩ := ih
    refine ⟨h + Polynomial.C ((2 : W 2 k) ^ r) * h ^ 2, ?_, ?_⟩
    · rw [pow_succ, pow_mul, hh]
      simp only [Nat.cast_ofNat, map_pow, hC2']
      have hpow : ((2 : (W 2 k)[X]) ^ (r + 1)) ^ 2 =
          (2 : (W 2 k)[X]) ^ (r + 2) * (2 : (W 2 k)[X]) ^ r := by
        rw [← pow_mul, ← pow_add]
        congr 1; omega
      calc
        (1 + (2 : (W 2 k)[X]) ^ (r + 1) * h) ^ 2
          = 1 + (2 : (W 2 k)[X]) ^ (r + 2) * h + ((2 : (W 2 k)[X]) ^ (r + 1)) ^ 2 * h ^ 2 := by
            rw [pow_succ (2 : (W 2 k)[X]) (r + 1)]; ring
        _ = 1 + (2 : (W 2 k)[X]) ^ (r + 2) * (h + (2 : (W 2 k)[X]) ^ r * h ^ 2) := by
            rw [hpow]; ring
    · simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        map_pow, hmap, res_two, map_zero, zero_pow (by omega : r ≠ 0), zero_mul, add_zero]

variable {p : ℕ} [hp : Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]

lemma hensel_root (g : (W p k)[X]) (a₀ : W p k)
    (h0 : res (g.eval a₀) = 0) (h1 : res (g.derivative.eval a₀) ≠ 0) :
    ∃ a : W p k, g.eval a = 0 ∧ res a = res a₀ := by
  have hu : IsUnit (g.derivative.eval a₀) := (isUnit_iff_res_ne_zero _).mpr h1
  let c : W p k := ((hu.unit⁻¹ : (W p k)ˣ) : W p k)
  have hc : c * g.derivative.eval a₀ = 1 := isUnit_inv_mul hu
  let x : ℕ → W p k := fun n => Nat.rec a₀ (fun _ prev => prev - c * g.eval prev) n
  have hx : ∀ n : ℕ, (p : W p k) ^ (n + 1) ∣ g.eval (x n) ∧
      (p : W p k) ∣ (x n - a₀) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, by simp [x]⟩
      simpa [x, pow_one] using (p_dvd_iff_res_eq_zero _).mpr h0
    | succ n ih =>
      obtain ⟨hg, hxa⟩ := ih
      have hstep : x (n + 1) = x n + (-c * g.eval (x n)) := by
        show x n - c * g.eval (x n) = x n + (-c * g.eval (x n))
        ring
      obtain ⟨q, hq⟩ := poly_taylor_sq g (x n) (-c * g.eval (x n))
      rw [← hstep] at hq
      have hdvd_diff : (p : W p k) ∣ (g.derivative.eval (x n) - g.derivative.eval a₀) :=
        dvd_trans hxa (poly_eval_sub_dvd g.derivative (x n) a₀)
      have h1mc : (p : W p k) ∣ (1 - c * g.derivative.eval (x n)) := by
        have : 1 - c * g.derivative.eval (x n) =
            -c * (g.derivative.eval (x n) - g.derivative.eval a₀) := by
          rw [mul_sub, neg_mul, neg_mul, sub_neg_eq_add]
          linear_combination -hc
        rw [this]
        exact dvd_mul_of_dvd_right hdvd_diff (-c)
      have hterm1 : (p : W p k) ^ (n + 2) ∣
          (g.eval (x n) + g.derivative.eval (x n) * (-c * g.eval (x n))) := by
        have hrew : g.eval (x n) + g.derivative.eval (x n) * (-c * g.eval (x n)) =
            (1 - c * g.derivative.eval (x n)) * g.eval (x n) := by ring
        rw [hrew, pow_succ']
        exact mul_dvd_mul h1mc hg
      have hterm2 : (p : W p k) ^ (n + 2) ∣ (-c * g.eval (x n)) ^ 2 * q := by
        have hsq : (p : W p k) ^ (2 * (n + 1)) ∣ (g.eval (x n)) ^ 2 := by
          rw [mul_comm, pow_mul]
          exact pow_dvd_pow_of_dvd hg 2
        have hle : n + 2 ≤ 2 * (n + 1) := by omega
        have hrew : (-c * g.eval (x n)) ^ 2 * q = (g.eval (x n)) ^ 2 * (c ^ 2 * q) := by ring
        rw [hrew]
        exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow _ hle) hsq) _
      refine ⟨?_, ?_⟩
      · rw [hq]
        exact dvd_add hterm1 hterm2
      · have : x (n + 1) - a₀ = (x n - a₀) - c * g.eval (x n) := by
          show x n - c * g.eval (x n) - a₀ = (x n - a₀) - c * g.eval (x n)
          ring
        rw [this]
        exact dvd_sub hxa (dvd_mul_of_dvd_right (dvd_trans (dvd_pow_self _ (by omega)) hg) c)
  have hcauchy : ∀ n : ℕ, (p : W p k) ^ (n + 1) ∣ (x (n + 1) - x n) := by
    intro n
    have : x (n + 1) - x n = -c * g.eval (x n) := by
      show x n - c * g.eval (x n) - x n = -c * g.eval (x n)
      ring
    rw [this]
    exact dvd_mul_of_dvd_right (hx n).1 (-c)
  obtain ⟨a, ha⟩ := exists_limit_of_cauchy hcauchy
  refine ⟨a, ?_, ?_⟩
  · apply eq_zero_of_forall_p_pow_dvd
    intro n
    have hdiff : (p : W p k) ^ n ∣ (g.eval a - g.eval (x n)) :=
      dvd_trans (ha n) (poly_eval_sub_dvd g a (x n))
    have hxn : (p : W p k) ^ n ∣ g.eval (x n) :=
      dvd_trans (pow_dvd_pow _ (Nat.le_succ n)) (hx n).1
    have hadd := dvd_add hdiff hxn
    rwa [sub_add_cancel] at hadd
  · have h1a : (p : W p k) ∣ (a - a₀) := by
      have := ha 1
      rw [pow_one] at this
      have h10 : (p : W p k) ∣ (x 1 - a₀) := (hx 1).2
      have := dvd_add this h10
      rwa [sub_add_sub_cancel] at this
    have hres := (p_dvd_iff_res_eq_zero _).mp h1a
    rw [map_sub, sub_eq_zero] at hres
    exact hres

lemma exists_root_of_not_dvd_p {m : ℕ} (hm : ¬ p ∣ m) {u : W p k} (hu : res u = 1) :
    ∃ v : W p k, v ^ m = u := by
  let g : (W p k)[X] := Polynomial.X ^ m - Polynomial.C u
  have h0 : res (g.eval 1) = 0 := by
    simp only [g, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      one_pow, map_sub, map_one, hu, sub_self]
  have h1 : res (g.derivative.eval 1) ≠ 0 := by
    simp only [g, Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C,
      sub_zero, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow,
      Polynomial.eval_X, one_pow, mul_one, map_natCast]
    intro hzero
    exact hm ((CharP.cast_eq_zero_iff k p m).mp hzero)
  obtain ⟨v, hv, _⟩ := hensel_root g 1 h0 h1
  refine ⟨v, ?_⟩
  simp only [g, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    sub_eq_zero] at hv
  exact hv

lemma exists_root_coprime_iff {m : ℕ} (hm : ¬ p ∣ m) {u : W p k} (hu : IsUnit u) :
    (∃ v : W p k, v ^ m = u) ↔ ∃ c : k, c ^ m = res u := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨res v, by rw [map_pow]⟩
  · rintro ⟨c, hc⟩
    let v₀ : W p k := WittVector.teichmuller p c
    have hv₀u : IsUnit (v₀ ^ m) := (isUnit_iff_res_ne_zero _).mpr (by
      rw [map_pow, res_teich, hc]
      exact (isUnit_iff_res_ne_zero u).mp hu)
    let w : W p k := u * ((hv₀u.unit⁻¹ : (W p k)ˣ) : W p k)
    have hw : res w = 1 := by
      have hmul : w * v₀ ^ m = u := by
        simp only [w, mul_assoc, isUnit_inv_mul hv₀u, mul_one]
      have hres := congrArg res hmul
      rw [map_mul, map_pow, res_teich, hc] at hres
      have hru : res u ≠ 0 := (isUnit_iff_res_ne_zero u).mp hu
      exact mul_right_cancel₀ hru (by rw [hres, one_mul])
    obtain ⟨v₁, hv₁⟩ := exists_root_of_not_dvd_p hm hw
    refine ⟨v₀ * v₁, ?_⟩
    rw [mul_pow, hv₁]
    simp only [w]
    calc
      v₀ ^ m * (u * ((hv₀u.unit⁻¹ : (W p k)ˣ) : W p k))
        = u * (v₀ ^ m * ((hv₀u.unit⁻¹ : (W p k)ˣ) : W p k)) := by ring
      _ = u * 1 := by rw [isUnit_mul_inv hv₀u]
      _ = u := mul_one u

lemma is_p_pow_iter_odd_iff (hp3 : 3 ≤ p) {r : ℕ} (hr : 1 ≤ r) {u : W p k} (hu : res u = 1) :
    (∃ y : W p k, y ^ (p ^ r) = u) ↔ (p : W p k) ^ (r + 1) ∣ (u - 1) := by
  obtain ⟨h, hh, hmap⟩ := one_add_p_pow_poly_odd (k := k) hp3 r hr
  constructor
  · rintro ⟨y, rfl⟩
    have hry : res y = 1 := res_pow_p_iter_eq_one_iff.mp (by rw [← map_pow, hu])
    have hy1 : (p : W p k) ∣ (y - 1) :=
      (p_dvd_iff_res_eq_zero _).mpr (by rw [map_sub, hry, map_one, sub_self])
    obtain ⟨v, hv⟩ := hy1
    have hy : y = 1 + (p : W p k) * v := by linear_combination hv
    have hev := congrArg (Polynomial.eval v) hh
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X] at hev
    rw [hy, hev]
    exact ⟨h.eval v, by ring⟩
  · rintro ⟨z, hz⟩
    let g : (W p k)[X] := h - Polynomial.C z
    have hgm : g.map res = Polynomial.X - Polynomial.C (res z) := by
      simp [g, hmap]
    have h0 : res (g.eval (WittVector.teichmuller p (res z))) = 0 := by
      rw [← Polynomial.eval_map_apply, hgm]
      simp
    have h1 : res (g.derivative.eval (WittVector.teichmuller p (res z))) ≠ 0 := by
      rw [← Polynomial.eval_map_apply, ← Polynomial.derivative_map, hgm]
      simp
    obtain ⟨v, hv, _⟩ := hensel_root g (WittVector.teichmuller p (res z)) h0 h1
    have hhv : h.eval v = z := by
      simp only [g, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at hv
      exact hv
    refine ⟨1 + (p : W p k) * v, ?_⟩
    have hev := congrArg (Polynomial.eval v) hh
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X] at hev
    rw [hev, hhv]
    linear_combination -hz

lemma is_two_pow_iter_iff (hp2 : p = 2) {r : ℕ} (hr : 1 ≤ r) {u : W p k} (hu : res u = 1) :
    (∃ y : W p k, y ^ (p ^ r) = u) ↔
      ∃ z : W p k, u = 1 + (p : W p k) ^ (r + 1) * z ∧ res z ∈ wp k := by
  obtain ⟨h, hh, hmap⟩ := one_add_two_pow_poly (k := k) hp2 r hr
  constructor
  · rintro ⟨y, rfl⟩
    have hry : res y = 1 := res_pow_p_iter_eq_one_iff.mp (by rw [← map_pow, hu])
    have hy1 : (p : W p k) ∣ (y - 1) :=
      (p_dvd_iff_res_eq_zero _).mpr (by rw [map_sub, hry, map_one, sub_self])
    obtain ⟨v, hv⟩ := hy1
    have hy : y = 1 + (p : W p k) * v := by linear_combination hv
    have hev := congrArg (Polynomial.eval v) hh
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X] at hev
    refine ⟨h.eval v, by rw [hy, hev], res v, ?_⟩
    rw [← Polynomial.eval_map_apply, hmap]
    simp [add_comm]
  · rintro ⟨z, rfl, c, hc⟩
    let g : (W p k)[X] := h - Polynomial.C z
    have hgm : g.map res = Polynomial.X + Polynomial.X ^ 2 - Polynomial.C (res z) := by
      simp [g, hmap]
    have h0 : res (g.eval (WittVector.teichmuller p c)) = 0 := by
      rw [← Polynomial.eval_map_apply, hgm]
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_pow,
        Polynomial.eval_C, res_teich]
      rw [add_comm, hc, sub_self]
    have h1 : res (g.derivative.eval (WittVector.teichmuller p c)) ≠ 0 := by
      rw [← Polynomial.eval_map_apply, ← Polynomial.derivative_map, hgm]
      simp only [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_X,
        Polynomial.derivative_pow, Nat.cast_ofNat, mul_one, Polynomial.derivative_C,
        sub_zero, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_C]
      have h20 : (2 : k) = 0 := by
        have := CharP.cast_eq_zero k p
        rw [hp2] at this
        simpa using this
      rw [h20, zero_mul, add_zero]
      exact one_ne_zero
    obtain ⟨v, hv, _⟩ := hensel_root g (WittVector.teichmuller p c) h0 h1
    have hhv : h.eval v = z := by
      simp only [g, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at hv
      exact hv
    refine ⟨1 + (p : W p k) * v, ?_⟩
    have hev := congrArg (Polynomial.eval v) hh
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X] at hev
    rw [hev, hhv]

lemma exists_nth_root_one_add_p_pow {n : ℕ} (hn : 0 < n) (d : W p k) :
    ∃ v : W p k, v ^ n = 1 + (p : W p k) ^ (n.factorization p + 2) * d := by
  set r := n.factorization p
  set m := n / p ^ r
  have hpr_dvd : p ^ r ∣ n := Nat.ordProj_dvd n p
  have hn_eq : p ^ r * m = n := Nat.mul_div_cancel' hpr_dvd
  have hpr_pos : 0 < p ^ r := pow_pos hp.1.pos r
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hn_eq
    omega
  have hm_ndvd : ¬ p ∣ m := by
    intro hpm
    have hpr1 : p ^ (r + 1) ∣ n := by
      rw [pow_succ, ← hn_eq]
      exact mul_dvd_mul_left (p ^ r) hpm
    have hle : r + 1 ≤ n.factorization p :=
      (hp.1.pow_dvd_iff_le_factorization (Nat.ne_of_gt hn)).mp hpr1
    omega
  have hcop : Nat.Coprime (p ^ r) m :=
    (hp.1.coprime_iff_not_dvd.mpr hm_ndvd).pow_left r
  set u : W p k := 1 + (p : W p k) ^ (r + 2) * d
  have hru : res u = 1 := by
    simp only [u, map_add, map_one, map_mul, map_pow, res_p, zero_pow (by omega : r + 2 ≠ 0),
      zero_mul, add_zero]
  have hu : IsUnit u := (isUnit_iff_res_ne_zero u).mpr (by rw [hru]; exact one_ne_zero)
  rw [← hn_eq, exists_pow_mul_of_coprime_pos hpr_pos hm_pos hcop hu]
  refine ⟨?_, exists_root_of_not_dvd_p hm_ndvd hru⟩
  by_cases hr0 : r = 0
  · rw [hr0, pow_zero]
    exact ⟨u, pow_one u⟩
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    by_cases hp2 : p = 2
    · rw [is_two_pow_iter_iff hp2 hr1 hru]
      refine ⟨(p : W p k) * d, ?_, 0, ?_⟩
      · simp only [u, pow_succ, mul_assoc]
      · rw [map_mul, res_p, zero_mul]; simp
    · have hp3 : 3 ≤ p := by
        have := hp.1.two_le
        omega
      rw [is_p_pow_iter_odd_iff hp3 hr1 hru]
      refine ⟨(p : W p k) * d, ?_⟩
      simp only [u, add_sub_cancel_left, pow_succ, mul_assoc]

lemma mem_range_toK_iff_pow (x : K p k) :
    x ∈ Set.range (toK : W p k →+* K p k) ↔
      ∃ y : K p k, y ^ (if p = 2 then 3 else 2) =
        1 + (p : K p k) * x ^ (if p = 2 then 3 else 2) := by
  set q : ℕ := if p = 2 then 3 else 2
  have hq2 : 2 ≤ q := by by_cases hp2 : p = 2 <;> simp [q, hp2]
  have hqp : ¬ p ∣ q := by
    by_cases hp2 : p = 2
    · subst hp2; simp [q]
    · simp only [q, hp2, ↓reduceIte]
      have hp3 : 3 ≤ p := by have := hp.1.two_le; omega
      exact Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)
  constructor
  · rintro ⟨w, rfl⟩
    have hres : res (1 + (p : W p k) * w ^ q) = 1 := by
      rw [map_add, map_one, map_mul, res_p, zero_mul, add_zero]
    obtain ⟨v, hv⟩ := exists_root_of_not_dvd_p hqp hres
    refine ⟨toK v, ?_⟩
    rw [← map_pow, hv, map_add, map_one, map_mul, map_natCast, map_pow]
  · rintro ⟨y, hy⟩
    by_contra hx
    have hx0 : x ≠ 0 := fun h0 => hx ⟨0, by simp [h0]⟩
    obtain ⟨z, u, rfl⟩ := exists_zpow_p_mul_unit_K x hx0
    have hz : z < 0 := lt_of_not_ge (fun h => hx (mem_range_toK_iff_nonneg.mpr h))
    have hqz : (q : ℤ) * z + 1 < 0 := by nlinarith
    have hpos : 0 < -((q : ℤ) * z + 1) := by omega
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hpos)
    have hm_pos : 0 < m := by omega
    have h1 : (p : K p k) ^ ((q : ℤ) * z + 1) * (p : K p k) ^ (m : ℤ) = 1 := by
      rw [← zpow_add₀ p_ne_zero_K]
      have : (q : ℤ) * z + 1 + (m : ℤ) = 0 := by omega
      rw [this, zpow_zero]
    have hvu : IsUnit ((u : W p k) ^ q + (p : W p k) ^ m) := by
      apply (isUnit_iff_res_ne_zero _).mpr
      rw [map_add, map_pow, map_pow, res_p, zero_pow (Nat.ne_of_gt hm_pos), add_zero]
      exact pow_ne_zero q ((isUnit_iff_res_ne_zero _).mp u.isUnit)
    have hrew : 1 + (p : K p k) * ((p : K p k) ^ z * toK (u : W p k)) ^ q =
        (p : K p k) ^ ((q : ℤ) * z + 1) * toK (hvu.unit : W p k) := by
      rw [mul_pow, ← zpow_natCast ((p : K p k) ^ z) q, ← zpow_mul]
      have hp1 : (p : K p k) * (p : K p k) ^ (z * (q : ℤ)) = (p : K p k) ^ ((q : ℤ) * z + 1) := by
        calc
          (p : K p k) * (p : K p k) ^ (z * (q : ℤ))
            = (p : K p k) ^ (1 : ℤ) * (p : K p k) ^ (z * (q : ℤ)) := by rw [zpow_one]
          _ = (p : K p k) ^ (1 + z * (q : ℤ)) := (zpow_add₀ p_ne_zero_K _ _).symm
          _ = (p : K p k) ^ ((q : ℤ) * z + 1) := by congr 1; ring
      rw [IsUnit.unit_spec, map_add, map_pow, map_pow, map_natCast]
      calc
        1 + (p : K p k) * ((p : K p k) ^ (z * (q : ℤ)) * toK (u : W p k) ^ q)
          = (p : K p k) ^ ((q : ℤ) * z + 1) * (p : K p k) ^ (m : ℤ) +
              ((p : K p k) * (p : K p k) ^ (z * (q : ℤ))) * toK (u : W p k) ^ q := by
            rw [h1]; ring
        _ = (p : K p k) ^ ((q : ℤ) * z + 1) * (toK (u : W p k) ^ q + (p : K p k) ^ m) := by
            rw [hp1, zpow_natCast]; ring
    rw [hrew] at hy
    have hdvd : (q : ℤ) ∣ ((q : ℤ) * z + 1) :=
      ((exists_pow_K_iff_W (by omega : 0 < q)).mp ⟨y, hy⟩).1
    have hdvd1 : (q : ℤ) ∣ 1 := by
      have := dvd_sub hdvd (dvd_mul_right (q : ℤ) z)
      simpa using this
    have hqle : (q : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) hdvd1
    omega

end HenselAndPowers

section ModelTheoryQF

/-- Convert a 1-variable `macintyreLanguage` term into an integer polynomial. -/
def termPoly : macintyreLanguage.Term (Fin 1 ⊕ Fin 0) → ℤ[X]
  | .var _ => Polynomial.X
  | .func .add ts => termPoly (ts 0) + termPoly (ts 1)
  | .func .mul ts => termPoly (ts 0) * termPoly (ts 1)
  | .func .neg ts => -termPoly (ts 0)
  | .func .zero _ => 0
  | .func .one _ => 1

lemma realize_termPoly {R : Type u} [CommRing R] (t : macintyreLanguage.Term (Fin 1 ⊕ Fin 0))
    (x : R) (xs : Fin 0 → R) :
    t.realize (Sum.elim ![x] xs) = (termPoly t).eval₂ (Int.castRingHom R) x := by
  induction t with
  | var v =>
    rcases v with i | j
    · fin_cases i
      simp [termPoly]
    · exact Fin.elim0 j
  | func f ts ih =>
    cases f with
    | add =>
      simp only [termPoly, Polynomial.eval₂_add]
      change (ts 0).realize _ + (ts 1).realize _ = _
      rw [ih 0, ih 1]
    | mul =>
      simp only [termPoly, Polynomial.eval₂_mul]
      change (ts 0).realize _ * (ts 1).realize _ = _
      rw [ih 0, ih 1]
    | neg =>
      simp only [termPoly, Polynomial.eval₂_neg]
      change -(ts 0).realize _ = _
      rw [ih 0]
    | zero =>
      simp only [termPoly, Polynomial.eval₂_zero]
      rfl
    | one =>
      simp only [termPoly, Polynomial.eval₂_one]
      rfl

lemma int_poly_factor_X (f : ℤ[X]) (hf : f ≠ 0) :
    ∃ (j : ℕ) (c : ℤ) (g : ℤ[X]), c ≠ 0 ∧
      f = Polynomial.X ^ j * (Polynomial.C c + Polynomial.X * g) := by
  set j := f.natTrailingDegree
  have hcoeff : f.coeff j ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hf
  have hX : Polynomial.X ^ j ∣ f := Polynomial.X_pow_dvd_iff.mpr fun i hi =>
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hi
  obtain ⟨h, hh⟩ := hX
  have h0 : h.coeff 0 = f.coeff j := by
    rw [hh, Polynomial.coeff_X_pow_mul']
    simp
  refine ⟨j, h.coeff 0, h.divX, h0 ▸ hcoeff, ?_⟩
  rw [hh]
  congr 1
  rw [add_comm, mul_comm]
  exact (Polynomial.divX_mul_X_add h).symm

lemma int_factor_p {p : ℕ} [hp : Fact p.Prime] (c : ℤ) (hc : c ≠ 0) :
    ∃ (e : ℕ) (w : ℤ), ¬ (p : ℤ) ∣ w ∧ c = (p : ℤ) ^ e * w := by
  have hnat : c.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hc
  set e := c.natAbs.factorization p
  have hdvd : (p : ℤ) ^ e ∣ c := by
    have h1 : p ^ e ∣ c.natAbs := Nat.ordProj_dvd c.natAbs p
    exact Int.natCast_dvd.mpr h1
  obtain ⟨w, hw⟩ := hdvd
  refine ⟨e, w, ?_, hw⟩
  intro hpw
  have hpe1 : (p : ℤ) ^ (e + 1) ∣ c := by
    rw [pow_succ, hw]
    exact mul_dvd_mul_left _ hpw
  have hnat1 : p ^ (e + 1) ∣ c.natAbs := Int.natCast_dvd.mp hpe1
  have hle : e + 1 ≤ c.natAbs.factorization p :=
    (hp.1.pow_dvd_iff_le_factorization hnat).mp hnat1
  omega

section QFWitt

variable {p : ℕ} [hp : Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]

omit [PerfectRing k p] in
lemma eval_int_poly_factor (f : ℤ[X]) (hf : f ≠ 0) :
    ∃ (j e : ℕ) (w : ℤ), ¬ (p : ℤ) ∣ w ∧
      ∀ (u : (W p k)ˣ) (N : ℕ), e < N →
        ∃ d : W p k,
          f.eval₂ (Int.castRingHom (W p k)) ((p : W p k) ^ N * (u : W p k)) =
            (p : W p k) ^ (j * N + e) * ((w : W p k) * (u : W p k) ^ j) *
              (1 + (p : W p k) ^ (N - e) * d) := by
  obtain ⟨j, c, g, hc, rfl⟩ := int_poly_factor_X f hf
  obtain ⟨e, w, hpw, rfl⟩ := int_factor_p (p := p) c hc
  have hwu : IsUnit (w : W p k) := by
    apply (isUnit_iff_res_ne_zero _).mpr
    rw [map_intCast]
    intro h0
    exact hpw ((CharP.intCast_eq_zero_iff k p w).mp h0)
  refine ⟨j, e, w, hpw, ?_⟩
  intro u N hN
  set xW : W p k := (p : W p k) ^ N * (u : W p k)
  refine ⟨((hwu.unit⁻¹ : (W p k)ˣ) : W p k) * (u : W p k) *
      g.eval₂ (Int.castRingHom (W p k)) xW, ?_⟩
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_add,
    Polynomial.eval₂_C, Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  have hsplit : (p : W p k) ^ N = (p : W p k) ^ e * (p : W p k) ^ (N - e) := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hN)]
  have hinv : (w : W p k) * ((hwu.unit⁻¹ : (W p k)ˣ) : W p k) = 1 := isUnit_mul_inv hwu
  calc
    xW ^ j * ((p : W p k) ^ e * (w : W p k) + xW * g.eval₂ (Int.castRingHom (W p k)) xW)
      = ((p : W p k) ^ N) ^ j * (u : W p k) ^ j *
          ((p : W p k) ^ e * (w : W p k) +
            (p : W p k) ^ e * (p : W p k) ^ (N - e) * (u : W p k) *
              g.eval₂ (Int.castRingHom (W p k)) xW) := by
        simp only [xW, mul_pow, hsplit]
    _ = (p : W p k) ^ (j * N + e) * ((w : W p k) * (u : W p k) ^ j) *
          (1 + (p : W p k) ^ (N - e) *
            (((hwu.unit⁻¹ : (W p k)ˣ) : W p k) * (u : W p k) *
              g.eval₂ (Int.castRingHom (W p k)) xW)) := by
        rw [pow_add, mul_comm j N, pow_mul]
        linear_combination
          -((p : W p k) ^ N) ^ j * (u : W p k) ^ j * (p : W p k) ^ e * (p : W p k) ^ (N - e) *
            (u : W p k) * g.eval₂ (Int.castRingHom (W p k)) xW * hinv

omit [PerfectRing k p] in
lemma eval_int_poly_ne_zero_eventually (f : ℤ[X]) (hf : f ≠ 0) :
    ∃ N₀ : ℕ, ∀ (u : (W p k)ˣ) (N : ℕ), N₀ ≤ N →
      f.eval₂ (Int.castRingHom (W p k)) ((p : W p k) ^ N * (u : W p k)) ≠ 0 := by
  obtain ⟨j, e, w, hpw, hfac⟩ := eval_int_poly_factor (p := p) (k := k) f hf
  have hwu : IsUnit (w : W p k) := (isUnit_iff_res_ne_zero _).mpr fun h0 =>
    hpw ((CharP.intCast_eq_zero_iff k p w).mp (by simpa using h0))
  refine ⟨e + 1, fun u N hN => ?_⟩
  obtain ⟨d, hd⟩ := hfac u N (by omega)
  rw [hd]
  have h1 : (p : W p k) ^ (j * N + e) ≠ 0 := pow_ne_zero _ p_ne_zero_W
  have h2 : (w : W p k) * (u : W p k) ^ j ≠ 0 :=
    mul_ne_zero hwu.ne_zero (pow_ne_zero j u.ne_zero)
  have h3 : 1 + (p : W p k) ^ (N - e) * d ≠ 0 := by
    intro hz
    have := congrArg res hz
    rw [map_add, map_one, map_mul, map_pow, res_p, zero_pow (by omega), zero_mul,
      add_zero, map_zero] at this
    exact one_ne_zero this
  exact mul_ne_zero (mul_ne_zero h1 h2) h3

lemma qf_equal_eventually_iff (a b : (W p k)ˣ)
    (t₁ t₂ : macintyreLanguage.Term (Fin 1 ⊕ Fin 0)) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) (xs : Fin 0 → K p k), N₀ ≤ N →
      ((t₁.bdEqual t₂).Realize ![(p : K p k) ^ N * toK (a : W p k)] xs ↔
       (t₁.bdEqual t₂).Realize ![(p : K p k) ^ N * toK (b : W p k)] xs) := by
  set f : ℤ[X] := termPoly t₁ - termPoly t₂
  have heval : ∀ (u : (W p k)ˣ) (N : ℕ) (xs : Fin 0 → K p k),
      (t₁.bdEqual t₂).Realize ![(p : K p k) ^ N * toK (u : W p k)] xs ↔
        f.eval₂ (Int.castRingHom (W p k)) ((p : W p k) ^ N * (u : W p k)) = 0 := by
    intro u N xs
    rw [BoundedFormula.realize_bdEqual, realize_termPoly, realize_termPoly, ← sub_eq_zero,
      ← Polynomial.eval₂_sub]
    have hcomp : (Int.castRingHom (K p k)) = toK.comp (Int.castRingHom (W p k)) := by ext; simp
    have hx : (p : K p k) ^ N * toK (u : W p k) = toK ((p : W p k) ^ N * (u : W p k)) := by
      simp [map_mul, map_pow, map_natCast]
    rw [hx, hcomp, ← Polynomial.hom_eval₂]
    exact ⟨fun h => toK_injective (h.trans (map_zero toK).symm), fun h => by rw [h, map_zero]⟩
  by_cases hf : f = 0
  · refine ⟨0, fun N xs _ => ?_⟩
    simp only [heval, hf, Polynomial.eval₂_zero]
  · obtain ⟨N₀, hne⟩ := eval_int_poly_ne_zero_eventually (p := p) (k := k) f hf
    refine ⟨N₀, fun N xs hN => ?_⟩
    rw [heval, heval]
    exact ⟨fun h => absurd h (hne a N hN), fun h => absurd h (hne b N hN)⟩

lemma qf_powPred_eventually_iff {a b : (W p k)ˣ}
    (hpow : ∀ (w : ℤ), ¬ (p : ℤ) ∣ w → ∀ (j n : ℕ), 0 < n →
      ((∃ v : W p k, v ^ n = (w : W p k) * (a : W p k) ^ j) ↔
       (∃ v : W p k, v ^ n = (w : W p k) * (b : W p k) ^ j)))
    (n : ℕ) (ts : Fin 1 → macintyreLanguage.Term (Fin 1 ⊕ Fin 0)) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) (xs : Fin 0 → K p k), N₀ ≤ N →
      ((BoundedFormula.rel (MacintyreRel.powPred n) ts).Realize
          ![(p : K p k) ^ N * toK (a : W p k)] xs ↔
       (BoundedFormula.rel (MacintyreRel.powPred n) ts).Realize
          ![(p : K p k) ^ N * toK (b : W p k)] xs) := by
  set f : ℤ[X] := termPoly (ts 0)
  have hrel : ∀ (u : (W p k)ˣ) (N : ℕ) (xs : Fin 0 → K p k),
      (BoundedFormula.rel (MacintyreRel.powPred n) ts).Realize
          ![(p : K p k) ^ N * toK (u : W p k)] xs ↔
        ∃ y : K p k, y ^ n =
          toK (f.eval₂ (Int.castRingHom (W p k)) ((p : W p k) ^ N * (u : W p k))) := by
    intro u N xs
    change (∃ y : K p k,
      y ^ n = (ts 0).realize (Sum.elim ![(p : K p k) ^ N * toK (u : W p k)] xs)) ↔ _
    rw [realize_termPoly]
    have hcomp : (Int.castRingHom (K p k)) = toK.comp (Int.castRingHom (W p k)) := by ext; simp
    have hx : (p : K p k) ^ N * toK (u : W p k) = toK ((p : W p k) ^ N * (u : W p k)) := by
      simp [map_mul, map_pow, map_natCast]
    rw [hx, hcomp, ← Polynomial.hom_eval₂]
  by_cases hn0 : n = 0
  · subst hn0
    set g : ℤ[X] := f - 1
    by_cases hg : g = 0
    · refine ⟨0, fun N xs _ => ?_⟩
      rw [hrel, hrel]
      have hf1 : f = 1 := sub_eq_zero.mp hg
      simp [hf1]
    · obtain ⟨N₀, hne⟩ := eval_int_poly_ne_zero_eventually (p := p) (k := k) g hg
      refine ⟨N₀, fun N xs hN => ?_⟩
      rw [hrel, hrel]
      have hne1 : ∀ u : (W p k)ˣ,
          ¬ ∃ y : K p k, y ^ 0 =
            toK (f.eval₂ (Int.castRingHom (W p k)) ((p : W p k) ^ N * (u : W p k))) := by
        intro u ⟨y, hy⟩
        rw [pow_zero] at hy
        have hf1 : f.eval₂ (Int.castRingHom (W p k)) ((p : W p k) ^ N * (u : W p k)) = 1 :=
          toK_injective (hy.symm.trans (map_one toK).symm)
        exact hne u N hN (by simp [g, hf1])
      exact ⟨fun h => absurd h (hne1 a), fun h => absurd h (hne1 b)⟩
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    by_cases hf : f = 0
    · refine ⟨0, fun N xs _ => ?_⟩
      simp only [hrel, hf, Polynomial.eval₂_zero, map_zero]
    · obtain ⟨j, e, w, hpw, hfac⟩ := eval_int_poly_factor (p := p) (k := k) f hf
      have hwu : IsUnit (w : W p k) := (isUnit_iff_res_ne_zero _).mpr fun h0 =>
        hpw ((CharP.intCast_eq_zero_iff k p w).mp (by simpa using h0))
      refine ⟨e + n.factorization p + 2, fun N xs hN => ?_⟩
      rw [hrel, hrel]
      have hred : ∀ u : (W p k)ˣ,
          (∃ y : K p k, y ^ n =
            toK (f.eval₂ (Int.castRingHom (W p k)) ((p : W p k) ^ N * (u : W p k)))) ↔
          ((n : ℤ) ∣ ((j * N + e : ℕ) : ℤ) ∧
            ∃ v : W p k, v ^ n = (w : W p k) * (u : W p k) ^ j) := by
        intro u
        obtain ⟨d, hd⟩ := hfac u N (by omega)
        rw [hd]
        have hsub : N - e = (n.factorization p + 2) + (N - e - (n.factorization p + 2)) := by omega
        have hex : ∃ r : W p k, r ^ n = 1 + (p : W p k) ^ (N - e) * d := by
          rw [hsub, pow_add, mul_assoc]
          exact exists_nth_root_one_add_p_pow hn _
        obtain ⟨r, hr⟩ := hex
        have hr0 : toK r ≠ 0 := by
          intro h0
          have hrW : r = 0 := toK_injective (h0.trans (map_zero toK).symm)
          rw [hrW, zero_pow (Nat.ne_of_gt hn)] at hr
          have := congrArg res hr
          rw [map_zero, map_add, map_one, map_mul, map_pow, res_p,
            zero_pow (by omega), zero_mul, add_zero] at this
          exact zero_ne_one this
        let wuU : (W p k)ˣ := hwu.unit * u ^ j
        have hval : (wuU : W p k) = (w : W p k) * (u : W p k) ^ j := by simp [wuU]
        have hKeq : toK ((p : W p k) ^ (j * N + e) * ((w : W p k) * (u : W p k) ^ j) *
            (1 + (p : W p k) ^ (N - e) * d)) =
            ((p : K p k) ^ ((j * N + e : ℕ) : ℤ) * toK (wuU : W p k)) * (toK r) ^ n := by
          rw [← hr, map_mul, map_mul, map_pow, map_pow, map_natCast, zpow_natCast, hval]
        rw [hKeq]
        have hcancel : (∃ y : K p k, y ^ n =
            ((p : K p k) ^ ((j * N + e : ℕ) : ℤ) * toK (wuU : W p k)) * (toK r) ^ n) ↔
            (∃ y : K p k, y ^ n =
              (p : K p k) ^ ((j * N + e : ℕ) : ℤ) * toK (wuU : W p k)) := by
          constructor
          · rintro ⟨y, hy⟩
            refine ⟨y * (toK r)⁻¹, ?_⟩
            rw [mul_pow, hy, mul_assoc, ← mul_pow, mul_inv_cancel₀ hr0, one_pow, mul_one]
          · rintro ⟨y, hy⟩
            refine ⟨y * toK r, ?_⟩
            rw [mul_pow, hy]
        rw [hcancel, exists_pow_K_iff_W hn, hval]
      rw [hred a, hred b, hpow w hpw j n hn]

lemma qf_realize_eventually_iff_general {M : Type u} [macintyreLanguage.Structure M]
    (x y : ℕ → M)
    (heq : ∀ t₁ t₂ : macintyreLanguage.Term (Fin 1 ⊕ Fin 0),
      ∃ N₀ : ℕ, ∀ (N : ℕ) (xs : Fin 0 → M), N₀ ≤ N →
        ((t₁.bdEqual t₂).Realize ![x N] xs ↔ (t₁.bdEqual t₂).Realize ![y N] xs))
    (hrel : ∀ (n : ℕ) (ts : Fin 1 → macintyreLanguage.Term (Fin 1 ⊕ Fin 0)),
      ∃ N₀ : ℕ, ∀ (N : ℕ) (xs : Fin 0 → M), N₀ ≤ N →
        ((BoundedFormula.rel (MacintyreRel.powPred n) ts).Realize ![x N] xs ↔
         (BoundedFormula.rel (MacintyreRel.powPred n) ts).Realize ![y N] xs))
    (ψ : macintyreLanguage.BoundedFormula (Fin 1) 0) (hψ : ψ.IsQF) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) (xs : Fin 0 → M), N₀ ≤ N →
      (ψ.Realize ![x N] xs ↔ ψ.Realize ![y N] xs) := by
  induction hψ with
  | falsum => exact ⟨0, fun _ _ _ => Iff.rfl⟩
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨N₁, hN₁⟩ := ih₁
    obtain ⟨N₂, hN₂⟩ := ih₂
    refine ⟨max N₁ N₂, fun N xs hN => ?_⟩
    simp only [BoundedFormula.realize_imp]
    rw [hN₁ N xs (le_trans (le_max_left _ _) hN), hN₂ N xs (le_trans (le_max_right _ _) hN)]
  | of_isAtomic hatom =>
    cases hatom with
    | equal t₁ t₂ => exact heq t₁ t₂
    | rel R ts =>
      cases R with
      | powPred n => exact hrel n ts

lemma qf_realize_eventually_iff {a b : (W p k)ˣ}
    (hpow : ∀ (w : ℤ), ¬ (p : ℤ) ∣ w → ∀ (j n : ℕ), 0 < n →
      ((∃ v : W p k, v ^ n = (w : W p k) * (a : W p k) ^ j) ↔
       (∃ v : W p k, v ^ n = (w : W p k) * (b : W p k) ^ j)))
    (ψ : macintyreLanguage.BoundedFormula (Fin 1) 0) (hψ : ψ.IsQF) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) (xs : Fin 0 → K p k), N₀ ≤ N →
      (ψ.Realize ![(p : K p k) ^ N * toK (a : W p k)] xs ↔
       ψ.Realize ![(p : K p k) ^ N * toK (b : W p k)] xs) :=
  qf_realize_eventually_iff_general
    (fun N => (p : K p k) ^ N * toK (a : W p k))
    (fun N => (p : K p k) ^ N * toK (b : W p k))
    (qf_equal_eventually_iff a b)
    (qf_powPred_eventually_iff hpow)
    ψ hψ

/-- Master refutation criterion: if `a, b : (W p k)ˣ` satisfy `hpow` and some formula `φ`
separates `p^N * a` from `p^N * b` whenever `M ∣ N` (`0 < M`), then `K p k` does not eliminate
quantifiers in `macintyreLanguage`. -/
lemma not_elim_quantifiers_of_sep {a b : (W p k)ˣ} {M : ℕ} (hM : 0 < M)
    (hpow : ∀ (w : ℤ), ¬ (p : ℤ) ∣ w → ∀ (j n : ℕ), 0 < n →
      ((∃ v : W p k, v ^ n = (w : W p k) * (a : W p k) ^ j) ↔
       (∃ v : W p k, v ^ n = (w : W p k) * (b : W p k) ^ j)))
    (φ : macintyreLanguage.Formula (Fin 1))
    (hsep : ∀ N : ℕ, M ∣ N →
      (φ.Realize ![(p : K p k) ^ N * toK (a : W p k)] ↔
       ¬ φ.Realize ![(p : K p k) ^ N * toK (b : W p k)])) :
    ¬ EliminatesQuantifiers (K p k) := by
  intro hqe
  obtain ⟨ψ, hψ, hiff⟩ := hqe 1 φ
  obtain ⟨N₀, hN₀⟩ := qf_realize_eventually_iff hpow ψ hψ
  set N := (N₀ + 1) * M
  have hge : N₀ ≤ N := by
    change N₀ ≤ (N₀ + 1) * M
    nlinarith
  have hdvd : M ∣ N := dvd_mul_left M (N₀ + 1)
  have hψN : ψ.Realize ![(p : K p k) ^ N * toK (a : W p k)] ↔
      ψ.Realize ![(p : K p k) ^ N * toK (b : W p k)] := hN₀ N _ hge
  have h1 := (hiff ![(p : K p k) ^ N * toK (a : W p k)]).trans
    (hψN.trans (hiff ![(p : K p k) ^ N * toK (b : W p k)]).symm)
  have h2 := hsep N hdvd
  tauto

end QFWitt

end ModelTheoryQF

/-! ### Reusable first-order term and formula builders in `macintyreLanguage` -/

section FormulaBuilders

variable {α : Type*}

def tZero : macintyreLanguage.Term α :=
  Term.func FirstOrder.ringFunc.zero Fin.elim0

def tOne : macintyreLanguage.Term α :=
  Term.func FirstOrder.ringFunc.one Fin.elim0

def tAdd (t₁ t₂ : macintyreLanguage.Term α) : macintyreLanguage.Term α :=
  Term.func FirstOrder.ringFunc.add ![t₁, t₂]

def tMul (t₁ t₂ : macintyreLanguage.Term α) : macintyreLanguage.Term α :=
  Term.func FirstOrder.ringFunc.mul ![t₁, t₂]

def tNeg (t : macintyreLanguage.Term α) : macintyreLanguage.Term α :=
  Term.func FirstOrder.ringFunc.neg ![t]

def tSub (t₁ t₂ : macintyreLanguage.Term α) : macintyreLanguage.Term α :=
  tAdd t₁ (tNeg t₂)

def tNat : ℕ → macintyreLanguage.Term α
  | 0 => tZero
  | n + 1 => tAdd (tNat n) tOne

def tInt : ℤ → macintyreLanguage.Term α
  | .ofNat n => tNat n
  | .negSucc n => tNeg (tNat (n + 1))

def tPow (t : macintyreLanguage.Term α) : ℕ → macintyreLanguage.Term α
  | 0 => tOne
  | n + 1 => tMul (tPow t n) t

/-- Term evaluating an integer polynomial `m : ℤ[X]` at a term `t`. -/
def tPoly (m : ℤ[X]) (t : macintyreLanguage.Term α) : macintyreLanguage.Term α :=
  (List.range (m.natDegree + 1)).foldr
    (fun i acc => tAdd (tMul (tInt (m.coeff i)) (tPow t i)) acc) tZero

lemma realize_tZero {R : Type u} [CommRing R] (v : α → R) :
    (tZero : macintyreLanguage.Term α).realize v = 0 := rfl

lemma realize_tOne {R : Type u} [CommRing R] (v : α → R) :
    (tOne : macintyreLanguage.Term α).realize v = 1 := rfl

lemma realize_tAdd {R : Type u} [CommRing R] (v : α → R) (t₁ t₂ : macintyreLanguage.Term α) :
    (tAdd t₁ t₂).realize v = t₁.realize v + t₂.realize v := rfl

lemma realize_tMul {R : Type u} [CommRing R] (v : α → R) (t₁ t₂ : macintyreLanguage.Term α) :
    (tMul t₁ t₂).realize v = t₁.realize v * t₂.realize v := rfl

lemma realize_tNeg {R : Type u} [CommRing R] (v : α → R) (t : macintyreLanguage.Term α) :
    (tNeg t).realize v = -t.realize v := rfl

lemma realize_tSub {R : Type u} [CommRing R] (v : α → R) (t₁ t₂ : macintyreLanguage.Term α) :
    (tSub t₁ t₂).realize v = t₁.realize v - t₂.realize v := by
  rw [tSub, realize_tAdd, realize_tNeg, sub_eq_add_neg]

lemma realize_tNat {R : Type u} [CommRing R] (v : α → R) (n : ℕ) :
    (tNat n : macintyreLanguage.Term α).realize v = (n : R) := by
  induction n with
  | zero => simp [tNat, realize_tZero]
  | succ n ih => rw [tNat, realize_tAdd, ih, realize_tOne, Nat.cast_succ]

lemma realize_tInt {R : Type u} [CommRing R] (v : α → R) (z : ℤ) :
    (tInt z : macintyreLanguage.Term α).realize v = (z : R) := by
  cases z with
  | ofNat n => simp [tInt, realize_tNat]
  | negSucc n =>
    rw [tInt, realize_tNeg, realize_tNat]
    simp [Int.cast_negSucc]

lemma realize_tPow {R : Type u} [CommRing R] (v : α → R) (t : macintyreLanguage.Term α) (n : ℕ) :
    (tPow t n).realize v = (t.realize v) ^ n := by
  induction n with
  | zero => simp [tPow, realize_tOne]
  | succ n ih => rw [tPow, realize_tMul, ih, pow_succ]

lemma realize_tPoly {R : Type u} [CommRing R] (v : α → R) (m : ℤ[X])
    (t : macintyreLanguage.Term α) :
    (tPoly m t).realize v = m.eval₂ (Int.castRingHom R) (t.realize v) := by
  have hfold : ∀ (l : List ℕ),
      (l.foldr (fun i acc => tAdd (tMul (tInt (m.coeff i)) (tPow t i)) acc) tZero).realize v =
        (l.map (fun i => (m.coeff i : R) * (t.realize v) ^ i)).sum := by
    intro l
    induction l with
    | nil => simp [realize_tZero]
    | cons a l ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons, realize_tAdd, realize_tMul,
        realize_tInt, realize_tPow, ih]
  rw [tPoly, hfold]
  rw [Polynomial.eval₂_eq_sum_range]
  simp only [Int.coe_castRingHom]
  have hsum : ∀ (n : ℕ) (g : ℕ → R),
      ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
    intro n g
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, ih, Finset.sum_range_succ]
  exact hsum (m.natDegree + 1) (fun i => (m.coeff i : R) * (t.realize v) ^ i)

def fPow {l : ℕ} (n : ℕ) (t : macintyreLanguage.Term (Fin 1 ⊕ Fin l)) :
    macintyreLanguage.BoundedFormula (Fin 1) l :=
  BoundedFormula.rel (MacintyreRel.powPred n) ![t]

lemma realize_fPow {R : Type u} [CommRing R] {l : ℕ} (n : ℕ)
    (t : macintyreLanguage.Term (Fin 1 ⊕ Fin l)) (v : Fin 1 → R) (xs : Fin l → R) :
    (fPow n t).Realize v xs ↔ ∃ y : R, y ^ n = t.realize (Sum.elim v xs) := Iff.rfl

def fInW {l : ℕ} (p : ℕ) (t : macintyreLanguage.Term (Fin 1 ⊕ Fin l)) :
    macintyreLanguage.BoundedFormula (Fin 1) l :=
  let q := if p = 2 then 3 else 2
  fPow q (tAdd tOne (tMul (tNat p) (tPow t q)))

def sepScaleFormula (p M c : ℕ)
    (extra : macintyreLanguage.BoundedFormula (Fin 1) 4) :
    macintyreLanguage.Formula (Fin 1) :=
  let u : macintyreLanguage.Term (Fin 1 ⊕ Fin 4) := Term.var (Sum.inl 0)
  let y : macintyreLanguage.Term (Fin 1 ⊕ Fin 4) := Term.var (Sum.inr 0)
  let v₁ : macintyreLanguage.Term (Fin 1 ⊕ Fin 4) := Term.var (Sum.inr 1)
  let v₂ : macintyreLanguage.Term (Fin 1 ⊕ Fin 4) := Term.var (Sum.inr 2)
  let z : macintyreLanguage.Term (Fin 1 ⊕ Fin 4) := Term.var (Sum.inr 3)
  let body : macintyreLanguage.BoundedFormula (Fin 1) 4 :=
    fInW p v₁ ⊓ fInW p v₂ ⊓
    y.bdEqual (tMul u v₁) ⊓ u.bdEqual (tMul y v₂) ⊓
    fPow M y ⊓ fInW p z ⊓
    (tMul (tMul (tNat c) y) z).bdEqual (tSub u y) ⊓
    extra
  body.ex.ex.ex.ex

end FormulaBuilders

section FormulaRealize

variable {p : ℕ} [hp : Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]

lemma realize_fInW {l : ℕ} (t : macintyreLanguage.Term (Fin 1 ⊕ Fin l))
    (v : Fin 1 → K p k) (xs : Fin l → K p k) :
    (fInW p t).Realize v xs ↔
      t.realize (Sum.elim v xs) ∈ Set.range (toK : W p k →+* K p k) := by
  rw [fInW, realize_fPow, realize_tAdd, realize_tOne, realize_tMul, realize_tNat, realize_tPow,
    ← mem_range_toK_iff_pow]

lemma realize_sepScaleFormula (M c : ℕ)
    (extra : macintyreLanguage.BoundedFormula (Fin 1) 4) (u0 : K p k) :
    (sepScaleFormula p M c extra).Realize ![u0] ↔
      ∃ (y v₁ v₂ z : K p k),
        v₁ ∈ Set.range (toK : W p k →+* K p k) ∧
        v₂ ∈ Set.range (toK : W p k →+* K p k) ∧
        y = u0 * v₁ ∧ u0 = y * v₂ ∧
        (∃ t : K p k, t ^ M = y) ∧
        z ∈ Set.range (toK : W p k →+* K p k) ∧
        (c : K p k) * y * z = u0 - y ∧
        extra.Realize ![u0] ![y, v₁, v₂, z] := by
  simp only [sepScaleFormula, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, realize_fInW, realize_fPow,
    realize_tMul, realize_tNat, realize_tSub, Term.realize_var]
  constructor
  · rintro ⟨y, v₁, v₂, z, h⟩
    have hsnoc : ∀ (xs0 : Fin 0 → K p k),
        Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs0 y) v₁) v₂) z = ![y, v₁, v₂, z] := by
      intro xs0; ext i; fin_cases i <;> rfl
    rw [hsnoc] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨hv₁, hv₂⟩, hy1⟩, hy2⟩, hpow⟩, hz⟩, heq⟩, hextra⟩
    exact ⟨y, v₁, v₂, z, hv₁, hv₂, hy1, hy2, hpow, hz, heq, hextra⟩
  · rintro ⟨y, v₁, v₂, z, hv₁, hv₂, hy1, hy2, hpow, hz, heq, hextra⟩
    refine ⟨y, v₁, v₂, z, ?_⟩
    have hsnoc : ∀ (xs0 : Fin 0 → K p k),
        Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs0 y) v₁) v₂) z = ![y, v₁, v₂, z] := by
      intro xs0; ext i; fin_cases i <;> rfl
    rw [hsnoc]
    exact ⟨⟨⟨⟨⟨⟨⟨hv₁, hv₂⟩, hy1⟩, hy2⟩, hpow⟩, hz⟩, heq⟩, hextra⟩

/-- Helper extracting `y = p^N * u_y` with `u_y = v^M` from the valuation/power clauses. -/
lemma extract_unit_pow {M N : ℕ} (hM : 0 < M) {a : (W p k)ˣ} {y v₁ v₂ : K p k}
    (hv₁ : v₁ ∈ Set.range (toK : W p k →+* K p k))
    (hv₂ : v₂ ∈ Set.range (toK : W p k →+* K p k))
    (hy1 : y = (p : K p k) ^ N * toK (a : W p k) * v₁)
    (hy2 : (p : K p k) ^ N * toK (a : W p k) = y * v₂)
    (hpow : ∃ t : K p k, t ^ M = y) :
    ∃ (u_y : (W p k)ˣ) (v : W p k),
      y = (p : K p k) ^ N * toK (u_y : W p k) ∧ v ^ M = (u_y : W p k) := by
  have hu0 : (p : K p k) ^ N * toK (a : W p k) ≠ 0 :=
    mul_ne_zero (pow_ne_zero N p_ne_zero_K)
      (fun h => a.ne_zero (toK_injective (h.trans (map_zero toK).symm)))
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hy2
    exact hu0 hy2
  obtain ⟨zy, uy, rfl⟩ := exists_zpow_p_mul_unit_K y hy0
  have hv₁' : (p : K p k) ^ (zy - (N : ℤ)) * toK ((uy * a⁻¹ : (W p k)ˣ) : W p k) = v₁ := by
    have hmul : (p : K p k) ^ N * toK (a : W p k) *
        ((p : K p k) ^ (zy - (N : ℤ)) * toK ((uy * a⁻¹ : (W p k)ˣ) : W p k)) =
        (p : K p k) ^ zy * toK (uy : W p k) := by
      rw [Units.val_mul, map_mul]
      have hinv : toK (a : W p k) * toK ((a⁻¹ : (W p k)ˣ) : W p k) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      have hpowp : (p : K p k) ^ N * (p : K p k) ^ (zy - (N : ℤ)) = (p : K p k) ^ zy := by
        rw [← zpow_natCast, ← zpow_add₀ p_ne_zero_K, add_sub_cancel]
      calc
        (p : K p k) ^ N * toK (a : W p k) *
            ((p : K p k) ^ (zy - (N : ℤ)) *
              (toK (uy : W p k) * toK ((a⁻¹ : (W p k)ˣ) : W p k)))
          = ((p : K p k) ^ N * (p : K p k) ^ (zy - (N : ℤ))) *
              toK (uy : W p k) * (toK (a : W p k) * toK ((a⁻¹ : (W p k)ˣ) : W p k)) := by ring
        _ = (p : K p k) ^ zy * toK (uy : W p k) := by rw [hpowp, hinv, mul_one]
    exact mul_left_cancel₀ hu0 (hmul.trans hy1)
  have hv₂' : (p : K p k) ^ ((N : ℤ) - zy) * toK ((a * uy⁻¹ : (W p k)ˣ) : W p k) = v₂ := by
    have hmul : (p : K p k) ^ zy * toK (uy : W p k) *
        ((p : K p k) ^ ((N : ℤ) - zy) * toK ((a * uy⁻¹ : (W p k)ˣ) : W p k)) =
        (p : K p k) ^ N * toK (a : W p k) := by
      rw [Units.val_mul, map_mul]
      have hinv : toK (uy : W p k) * toK ((uy⁻¹ : (W p k)ˣ) : W p k) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      have hpowp : (p : K p k) ^ zy * (p : K p k) ^ ((N : ℤ) - zy) = (p : K p k) ^ N := by
        rw [← zpow_add₀ p_ne_zero_K, add_sub_cancel, zpow_natCast]
      calc
        (p : K p k) ^ zy * toK (uy : W p k) *
            ((p : K p k) ^ ((N : ℤ) - zy) *
              (toK (a : W p k) * toK ((uy⁻¹ : (W p k)ˣ) : W p k)))
          = ((p : K p k) ^ zy * (p : K p k) ^ ((N : ℤ) - zy)) *
              toK (a : W p k) * (toK (uy : W p k) * toK ((uy⁻¹ : (W p k)ˣ) : W p k)) := by ring
        _ = (p : K p k) ^ N * toK (a : W p k) := by rw [hpowp, hinv, mul_one]
    exact mul_left_cancel₀ hy0 (hmul.trans hy2)
  have h1 : 0 ≤ zy - (N : ℤ) := mem_range_toK_iff_nonneg.mp (hv₁'.symm ▸ hv₁)
  have h2 : 0 ≤ (N : ℤ) - zy := mem_range_toK_iff_nonneg.mp (hv₂'.symm ▸ hv₂)
  have hzy : zy = (N : ℤ) := by omega
  obtain ⟨_, v, hv⟩ := (exists_pow_K_iff_W hM).mp hpow
  refine ⟨uy, v, ?_, hv⟩
  rw [hzy, zpow_natCast]

end FormulaRealize

section CaseAnalysis

section CaseHelpers

lemma not_prime_field_iff_ne_zmod {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p]
    (x : k) :
    (∀ n : ℕ, (n : k) ≠ x) ↔ ∀ z : ZMod p, (ZMod.castHom (dvd_refl p) k z) ≠ x := by
  constructor
  · intro h z hz
    have hval : (z.val : ZMod p) = z := ZMod.natCast_zmod_val z
    rw [← hval, map_natCast] at hz
    exact h z.val hz
  · intro h n hn
    exact h (n : ZMod p) (by rw [map_natCast]; exact hn)

/-- Lift a polynomial over `ZMod p` to an integer polynomial with identical image in `k[X]`. -/
def liftZModPoly {p : ℕ} (f : (ZMod p)[X]) : ℤ[X] :=
  ∑ i ∈ f.support, Polynomial.monomial i ((f.coeff i).val : ℤ)

lemma eval_liftZModPoly {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p]
    (f : (ZMod p)[X]) (x : k) :
    (liftZModPoly f).eval₂ (Int.castRingHom k) x =
      f.eval₂ (ZMod.castHom (dvd_refl p) k) x := by
  rw [liftZModPoly, Polynomial.eval₂_finsetSum]
  rw [Polynomial.eval₂_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval₂_monomial]
  simp only [Int.coe_castRingHom, Int.cast_natCast]
  have hval : ((f.coeff i).val : ZMod p) = f.coeff i := ZMod.natCast_zmod_val (f.coeff i)
  conv_rhs => rw [← hval, map_natCast]

/-- `x : k` is algebraic over the prime field `𝔽_p = ZMod p`. -/
def IsAlgZMod (p : ℕ) [Fact p.Prime] {k : Type u} [Field k] [CharP k p] (x : k) : Prop :=
  ∃ f : (ZMod p)[X], f ≠ 0 ∧ f.eval₂ (ZMod.castHom (dvd_refl p) k) x = 0

lemma exists_min_poly_zmod {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p]
    {α : k} (hα : ∀ n : ℕ, (n : k) ≠ α) (halg : IsAlgZMod p α) :
    ∃ (f : (ZMod p)[X]),
      f ≠ 0 ∧ 2 ≤ f.natDegree ∧
      f.eval₂ (ZMod.castHom (dvd_refl p) k) α = 0 ∧
      ∀ g : (ZMod p)[X], g ≠ 0 → g.eval₂ (ZMod.castHom (dvd_refl p) k) α = 0 →
        f.natDegree ≤ g.natDegree := by
  classical
  let P : ℕ → Prop := fun d =>
    ∃ f : (ZMod p)[X], f ≠ 0 ∧ f.natDegree = d ∧ f.eval₂ (ZMod.castHom (dvd_refl p) k) α = 0
  have hP : ∃ d, P d := by
    obtain ⟨f, hf, hroot⟩ := halg
    exact ⟨f.natDegree, f, hf, rfl, hroot⟩
  set d := Nat.find hP
  obtain ⟨f, hf, hdeg, hroot⟩ := Nat.find_spec hP
  have hmin : ∀ g : (ZMod p)[X], g ≠ 0 → g.eval₂ (ZMod.castHom (dvd_refl p) k) α = 0 →
      d ≤ g.natDegree := fun g hg hgr => Nat.find_min' hP ⟨g, hg, rfl, hgr⟩
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 0 ∨ d = 1 := by omega
    rcases hd1 with hd0 | hd1
    · have hfC : f = Polynomial.C (f.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (hdeg.trans hd0)
      have hc0 : f.coeff 0 ≠ 0 := fun hc => hf (by rw [hfC, hc, map_zero])
      rw [hfC, Polynomial.eval₂_C] at hroot
      exact hc0 (RingHom.injective (ZMod.castHom (dvd_refl p) k) (hroot.trans (map_zero _).symm))
    · have hf1 : f = Polynomial.C (f.coeff 1) * Polynomial.X + Polynomial.C (f.coeff 0) := by
        have h := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq (hdeg.trans hd1))
        simpa [Polynomial.coeff_one] using h
      have hc1 : f.coeff 1 ≠ 0 := by
        have hdeg1 : f.natDegree = 1 := hdeg.trans hd1
        have hne : f.coeff f.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
        rwa [hdeg1] at hne
      rw [hf1, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X, Polynomial.eval₂_C] at hroot
      have hc1k : (ZMod.castHom (dvd_refl p) k) (f.coeff 1) ≠ 0 := fun h0 =>
        hc1 (RingHom.injective (ZMod.castHom (dvd_refl p) k) (h0.trans (map_zero _).symm))
      have hα_eq : (ZMod.castHom (dvd_refl p) k) (-(f.coeff 0) * (f.coeff 1)⁻¹) = α := by
        rw [map_mul, map_neg, map_inv₀]
        have h1 : (ZMod.castHom (dvd_refl p) k) (f.coeff 1) * α =
            -(ZMod.castHom (dvd_refl p) k) (f.coeff 0) := eq_neg_of_add_eq_zero_left hroot
        calc
          -(ZMod.castHom (dvd_refl p) k) (f.coeff 0) *
              ((ZMod.castHom (dvd_refl p) k) (f.coeff 1))⁻¹
            = (ZMod.castHom (dvd_refl p) k) (f.coeff 1) * α *
                ((ZMod.castHom (dvd_refl p) k) (f.coeff 1))⁻¹ := by rw [h1]
          _ = α * ((ZMod.castHom (dvd_refl p) k) (f.coeff 1) *
                ((ZMod.castHom (dvd_refl p) k) (f.coeff 1))⁻¹) := by ring
          _ = α := by rw [mul_inv_cancel₀ hc1k, mul_one]
      exact (not_prime_field_iff_ne_zmod α).mp hα _ hα_eq
  exact ⟨f, hf, hdeg.symm ▸ hd2, hroot, fun g hg hgr => hdeg.symm ▸ hmin g hg hgr⟩

lemma eval_vec_injective {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p]
    {α : k} {d : ℕ}
    (hmin : ∀ g : (ZMod p)[X], g ≠ 0 → g.eval₂ (ZMod.castHom (dvd_refl p) k) α = 0 →
      d ≤ g.natDegree) :
    Function.Injective (fun v : Fin d → ZMod p =>
      ∑ i : Fin d, (ZMod.castHom (dvd_refl p) k (v i)) * α ^ (i : ℕ)) := by
  intro v₁ v₂ h
  by_contra hne
  let g : (ZMod p)[X] := ∑ i : Fin d, Polynomial.monomial (i : ℕ) (v₁ i - v₂ i)
  have hg_ne : g ≠ 0 := by
    intro hg0
    apply hne
    funext i
    have hi : g.coeff (i : ℕ) = 0 := by rw [hg0, Polynomial.coeff_zero]
    simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa [sub_eq_zero] using hi
    · intro j _ hji
      simp [Fin.val_ne_of_ne hji]
    · intro hi'; exact absurd (Finset.mem_univ i) hi'
  have hg_root : g.eval₂ (ZMod.castHom (dvd_refl p) k) α = 0 := by
    rw [Polynomial.eval₂_finsetSum]
    have hterm : ∀ i : Fin d,
        (Polynomial.monomial (i : ℕ) (v₁ i - v₂ i)).eval₂ (ZMod.castHom (dvd_refl p) k) α =
          (ZMod.castHom (dvd_refl p) k (v₁ i)) * α ^ (i : ℕ) -
          (ZMod.castHom (dvd_refl p) k (v₂ i)) * α ^ (i : ℕ) := by
      intro i
      rw [Polynomial.eval₂_monomial, map_sub, sub_mul]
    simp_rw [hterm, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h
  have hg_deg : g.natDegree < d := by
    by_contra hge
    have hcoeff_ne : g.coeff g.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
    have hcoeff_zero : g.coeff g.natDegree = 0 := by
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Polynomial.coeff_monomial]
      have hlt : (i : ℕ) ≠ g.natDegree := by omega
      simp [hlt]
    exact hcoeff_ne hcoeff_zero
  have := hmin g hg_ne hg_root
  omega

/-- Formula clause `∃ w ∈ W, p * w = m(z)` over `Fin 1 ⊕ Fin 4` (where `z` is bound var 3). -/
def fPolyDivP (p : ℕ) (m : ℤ[X]) : macintyreLanguage.BoundedFormula (Fin 1) 4 :=
  let z : macintyreLanguage.Term (Fin 1 ⊕ Fin 5) := Term.var (Sum.inr 3)
  let w : macintyreLanguage.Term (Fin 1 ⊕ Fin 5) := Term.var (Sum.inr 4)
  (fInW p w ⊓ (tMul (tNat p) w).bdEqual (tPoly m z)).ex

lemma one_add_p_pow_iter_odd {p : ℕ} [Fact p.Prime] {k : Type u} [CommRing k]
    (hp3 : 3 ≤ p) (x : W p k) (s : ℕ) :
    ∃ d : W p k, (1 + (p : W p k) * x) ^ (p ^ s) =
      1 + (p : W p k) ^ (s + 1) * x + (p : W p k) ^ (s + 2) * d := by
  induction s with
  | zero => exact ⟨0, by simp⟩
  | succ s ih =>
    obtain ⟨d, hd⟩ := ih
    rw [pow_succ, pow_mul, hd]
    have hrew : 1 + (p : W p k) ^ (s + 1) * x + (p : W p k) ^ (s + 2) * d =
        1 + (p : W p k) ^ (s + 1) * (x + (p : W p k) * d) := by
      rw [pow_succ]; ring
    rw [hrew]
    obtain ⟨d', hd'⟩ := one_add_p_pow_step_odd (R := W p k) hp3 (s + 1) (by omega)
      (x + (p : W p k) * d)
    refine ⟨d + d', ?_⟩
    rw [hd', pow_succ (p : W p k) (s + 2)]
    ring

lemma one_add_p_pow_mul_odd {p : ℕ} [Fact p.Prime] {k : Type u} [CommRing k]
    (hp3 : 3 ≤ p) (x : W p k) (s j₀ : ℕ) :
    ∃ d : W p k, (1 + (p : W p k) * x) ^ (p ^ s * j₀) =
      1 + (p : W p k) ^ (s + 1) * ((j₀ : W p k) * x) + (p : W p k) ^ (s + 2) * d := by
  obtain ⟨d₀, hd₀⟩ := one_add_p_pow_iter_odd (k := k) hp3 x s
  rw [pow_mul, hd₀]
  induction j₀ with
  | zero => exact ⟨0, by simp⟩
  | succ j₀ ih =>
    obtain ⟨d, hd⟩ := ih
    rw [pow_succ, hd]
    set A := (p : W p k) ^ (s + 1)
    set B := (p : W p k) ^ (s + 2)
    have hAA : A * A = B * (p : W p k) ^ s := by
      simp only [A, B, ← pow_add]
      congr 1; omega
    refine ⟨d + d₀ + (p : W p k) ^ s * ((j₀ : W p k) * x) * x +
        A * ((j₀ : W p k) * x) * d₀ + A * d * x + B * d * d₀, ?_⟩
    have hmul : (1 + A * ((j₀ : W p k) * x) + B * d) * (1 + A * x + B * d₀) =
        1 + A * (((j₀ : W p k) + 1) * x) +
        (A * A) * (((j₀ : W p k) * x) * x) +
        B * (d + d₀ + A * ((j₀ : W p k) * x) * d₀ + A * d * x + B * d * d₀) := by ring
    rw [hmul, hAA, Nat.cast_succ]
    ring

lemma char2_two_eq_zero {p : ℕ} {k : Type u} [CommRing k] [CharP k p] (hp2 : p = 2) :
    (2 : k) = 0 := by
  have := CharP.cast_eq_zero k p
  rw [hp2] at this
  exact_mod_cast this

lemma char2_add_self {p : ℕ} {k : Type u} [CommRing k] [CharP k p] (hp2 : p = 2) (x : k) :
    x + x = 0 := by
  have h2 : (2 : k) = 0 := char2_two_eq_zero hp2
  calc x + x = (2 : k) * x := by ring
  _ = 0 := by rw [h2, zero_mul]

lemma char2_neg_eq {p : ℕ} {k : Type u} [CommRing k] [CharP k p] (hp2 : p = 2) (x : k) :
    -x = x := by
  have := char2_add_self hp2 x
  exact eq_of_sub_eq_zero (by linear_combination -this)

lemma wp_zero {k : Type u} [CommRing k] : (0 : k) ∈ wp k := ⟨0, by simp⟩

lemma wp_add {p : ℕ} {k : Type u} [CommRing k] [CharP k p] (hp2 : p = 2)
    {x y : k} (hx : x ∈ wp k) (hy : y ∈ wp k) : x + y ∈ wp k := by
  obtain ⟨c₁, rfl⟩ := hx
  obtain ⟨c₂, rfl⟩ := hy
  refine ⟨c₁ + c₂, ?_⟩
  have h2 : (2 : k) = 0 := char2_two_eq_zero hp2
  linear_combination c₁ * c₂ * h2

lemma one_add_four_pow_two_iter {p : ℕ} [Fact p.Prime] {k : Type u} [CommRing k]
    (hp2 : p = 2) (x : W p k) (s : ℕ) :
    ∃ d : W p k, (1 + (p : W p k) ^ 2 * x) ^ (p ^ s) =
      1 + (p : W p k) ^ (s + 2) * x + (p : W p k) ^ (s + 3) * d := by
  subst hp2
  simp only [Nat.cast_ofNat]
  induction s with
  | zero => exact ⟨0, by simp⟩
  | succ s ih =>
    obtain ⟨d, hd⟩ := ih
    rw [pow_succ 2 s, pow_mul, hd]
    set y : W 2 k := x + (2 : W 2 k) * d
    have hy : 1 + (2 : W 2 k) ^ (s + 2) * x + (2 : W 2 k) ^ (s + 3) * d =
        1 + (2 : W 2 k) ^ (s + 2) * y := by
      simp only [y, pow_succ]; ring
    rw [hy]
    refine ⟨d + (2 : W 2 k) ^ s * y ^ 2, ?_⟩
    have h1 : (2 : W 2 k) * (2 : W 2 k) ^ (s + 2) = (2 : W 2 k) ^ (s + 3) := by
      rw [pow_succ' (2 : W 2 k) (s + 2)]
    have h2 : ((2 : W 2 k) ^ (s + 2)) ^ 2 = (2 : W 2 k) ^ (s + 4) * (2 : W 2 k) ^ s := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have h3 : (2 : W 2 k) ^ (s + 3) * y =
        (2 : W 2 k) ^ (s + 3) * x + (2 : W 2 k) ^ (s + 4) * d := by
      simp only [y, pow_succ]; ring
    calc
      (1 + (2 : W 2 k) ^ (s + 2) * y) ^ 2
        = 1 + ((2 : W 2 k) * (2 : W 2 k) ^ (s + 2)) * y +
            ((2 : W 2 k) ^ (s + 2)) ^ 2 * y ^ 2 := by ring
      _ = 1 + (2 : W 2 k) ^ (s + 3) * y +
            (2 : W 2 k) ^ (s + 4) * ((2 : W 2 k) ^ s * y ^ 2) := by
          rw [h1, h2]; ring
      _ = 1 + (2 : W 2 k) ^ (s + 3) * x +
            (2 : W 2 k) ^ (s + 4) * (d + (2 : W 2 k) ^ s * y ^ 2) := by
          rw [h3]; ring

lemma one_add_four_pow_mul_odd {p : ℕ} [Fact p.Prime] {k : Type u} [CommRing k]
    (hp2 : p = 2) (x : W p k) (s j₀ : ℕ) (hj₀ : ¬ 2 ∣ j₀) :
    ∃ d : W p k, (1 + (p : W p k) ^ 2 * x) ^ (p ^ s * j₀) =
      1 + (p : W p k) ^ (s + 2) * x + (p : W p k) ^ (s + 3) * d := by
  subst hp2
  simp only [Nat.cast_ofNat]
  obtain ⟨d₀, hd₀⟩ := one_add_four_pow_two_iter (k := k) rfl x s
  simp only [Nat.cast_ofNat] at hd₀
  rw [pow_mul, hd₀]
  have hgen : ∀ m : ℕ, ∃ d : W 2 k,
      (1 + (2 : W 2 k) ^ (s + 2) * x + (2 : W 2 k) ^ (s + 3) * d₀) ^ m =
        1 + (2 : W 2 k) ^ (s + 2) * ((m : W 2 k) * x) + (2 : W 2 k) ^ (s + 3) * d := by
    intro m
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨d, hd⟩ := ih
      rw [pow_succ, hd]
      set A := (2 : W 2 k) ^ (s + 2)
      set B := (2 : W 2 k) ^ (s + 3)
      have hAA : A * A = B * (2 : W 2 k) ^ (s + 1) := by
        simp only [A, B, ← pow_add]; congr 1; omega
      refine ⟨d + d₀ + (2 : W 2 k) ^ (s + 1) * ((m : W 2 k) * x) * x +
          A * ((m : W 2 k) * x) * d₀ + A * d * x + B * d * d₀, ?_⟩
      have hmul : (1 + A * ((m : W 2 k) * x) + B * d) * (1 + A * x + B * d₀) =
          1 + A * (((m : W 2 k) + 1) * x) +
          (A * A) * (((m : W 2 k) * x) * x) +
          B * (d + d₀ + A * ((m : W 2 k) * x) * d₀ + A * d * x + B * d * d₀) := by ring
      rw [hmul, hAA, Nat.cast_succ]; ring
  obtain ⟨d, hd⟩ := hgen j₀
  have hodd : ∃ t : ℕ, j₀ = 1 + 2 * t := ⟨j₀ / 2, by omega⟩
  obtain ⟨t, ht⟩ := hodd
  refine ⟨(t : W 2 k) * x + d, ?_⟩
  rw [hd, ht, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
  rw [pow_succ (2 : W 2 k) (s + 2)]
  ring

end CaseHelpers

variable {p : ℕ} [hp : Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]

/-! ### Case 1: Odd prime `p ≥ 3` -/

lemma hpow_odd_of_not_prime_field (hp3 : 3 ≤ p) {α β : k}
    (hα : ∀ n : ℕ, (n : k) ≠ α) (hβ : ∀ n : ℕ, (n : k) ≠ β)
    (aU bU : (W p k)ˣ)
    (haU : (aU : W p k) = 1 + (p : W p k) * WittVector.teichmuller p α)
    (hbU : (bU : W p k) = 1 + (p : W p k) * WittVector.teichmuller p β) :
    ∀ (w : ℤ), ¬ (p : ℤ) ∣ w → ∀ (j n : ℕ), 0 < n →
      ((∃ v : W p k, v ^ n = (w : W p k) * (aU : W p k) ^ j) ↔
       (∃ v : W p k, v ^ n = (w : W p k) * (bU : W p k) ^ j)) := by
  intro w hpw j n hn
  have hwu : IsUnit (w : W p k) := (isUnit_iff_res_ne_zero _).mpr fun h0 =>
    hpw ((CharP.intCast_eq_zero_iff k p w).mp (by simpa using h0))
  set r := n.factorization p
  set m := n / p ^ r
  have hn_eq : p ^ r * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
  have hpr_pos : 0 < p ^ r := pow_pos hp.1.pos r
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hn_eq; omega
  have hm_ndvd : ¬ p ∣ m := by
    intro hpm
    have hle : r + 1 ≤ n.factorization p :=
      (hp.1.pow_dvd_iff_le_factorization (Nat.ne_of_gt hn)).mp
        (by rw [pow_succ, ← hn_eq]; exact mul_dvd_mul_left _ hpm)
    omega
  have hcop : Nat.Coprime (p ^ r) m := (hp.1.coprime_iff_not_dvd.mpr hm_ndvd).pow_left r
  have hua : IsUnit ((w : W p k) * (aU : W p k) ^ j) := hwu.mul (aU.isUnit.pow j)
  have hub : IsUnit ((w : W p k) * (bU : W p k) ^ j) := hwu.mul (bU.isUnit.pow j)
  rw [← hn_eq, exists_pow_mul_of_coprime_pos hpr_pos hm_pos hcop hua,
    exists_pow_mul_of_coprime_pos hpr_pos hm_pos hcop hub]
  have hres_aU : res (aU : W p k) = 1 := by rw [haU, res_one_add_p_mul]
  have hres_bU : res (bU : W p k) = 1 := by rw [hbU, res_one_add_p_mul]
  have hm_iff : (∃ v : W p k, v ^ m = (w : W p k) * (aU : W p k) ^ j) ↔
      (∃ v : W p k, v ^ m = (w : W p k) * (bU : W p k) ^ j) := by
    rw [exists_root_coprime_iff hm_ndvd hua, exists_root_coprime_iff hm_ndvd hub]
    rw [map_mul, map_pow, hres_aU, one_pow, mul_one, map_mul, map_pow, hres_bU, one_pow, mul_one]
  refine and_congr ?_ hm_iff
  by_cases hr0 : r = 0
  · rw [hr0, pow_zero]
    simp
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
  by_cases hj0 : j = 0
  · subst hj0
    simp
  have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
  -- Factor `w = teich (w : k) * w₁` with `res w₁ = 1` and `w₁ ∈ range (zpHom p k)`
  have htwu : IsUnit (WittVector.teichmuller p (w : k)) := (isUnit_iff_res_ne_zero _).mpr (by
    rw [res_teich]
    exact fun h0 => hpw ((CharP.intCast_eq_zero_iff k p w).mp h0))
  let w₁ : W p k := (w : W p k) * ((htwu.unit⁻¹ : (W p k)ˣ) : W p k)
  have hw₁_res : res w₁ = 1 := by
    have hmul : w₁ * WittVector.teichmuller p (w : k) = (w : W p k) := by
      simp only [w₁, mul_assoc, isUnit_inv_mul htwu, mul_one]
    have hres := congrArg res hmul
    rw [map_mul, res_teich, map_intCast] at hres
    have hne : (w : k) ≠ 0 := fun h0 => hpw ((CharP.intCast_eq_zero_iff k p w).mp h0)
    exact mul_right_cancel₀ hne (by rw [hres, one_mul])
  have hw₁_zp : w₁ ∈ Set.range (zpHom p k) := by
    obtain ⟨y₁, hy₁⟩ := intCast_mem_range_zpHom (p := p) (k := k) w
    obtain ⟨y₂, hy₂⟩ := inv_unit_mem_range_zpHom (teich_intCast_mem_range_zpHom w) htwu
    exact ⟨y₁ * y₂, by rw [map_mul, hy₁, hy₂]⟩
  obtain ⟨c_w, hcw⟩ := exists_pth_root_iter_k (p := p) (w : k) r
  have htw_pow : (WittVector.teichmuller p c_w) ^ (p ^ r) = WittVector.teichmuller p (w : k) := by
    rw [← map_pow, hcw]
  have htw_u : IsUnit (WittVector.teichmuller p c_w) := (isUnit_iff_res_ne_zero _).mpr fun h0 => by
    have : res (WittVector.teichmuller p (w : k)) = 0 := by
      rw [← htw_pow, map_pow, h0, zero_pow (Nat.ne_of_gt hpr_pos)]
    exact (isUnit_iff_res_ne_zero _).mp htwu this
  have hcancel_tw : ∀ x : W p k,
      (∃ v : W p k, v ^ (p ^ r) = (w : W p k) * x) ↔ (∃ v : W p k, v ^ (p ^ r) = w₁ * x) := by
    intro x
    have hwx : (w : W p k) * x = (WittVector.teichmuller p c_w) ^ (p ^ r) * (w₁ * x) := by
      rw [htw_pow]
      simp only [w₁]
      calc
        (w : W p k) * x = (w : W p k) * 1 * x := by ring
        _ = (w : W p k) * (WittVector.teichmuller p (w : k) *
              ((htwu.unit⁻¹ : (W p k)ˣ) : W p k)) * x := by rw [isUnit_mul_inv htwu]
        _ = WittVector.teichmuller p (w : k) *
              ((w : W p k) * ((htwu.unit⁻¹ : (W p k)ˣ) : W p k) * x) := by ring
    rw [hwx]
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨v * ((htw_u.unit⁻¹ : (W p k)ˣ) : W p k), ?_⟩
      rw [mul_pow, hv]
      calc
        WittVector.teichmuller p c_w ^ p ^ r * (w₁ * x) *
            (((htw_u.unit⁻¹ : (W p k)ˣ) : W p k)) ^ p ^ r
          = (WittVector.teichmuller p c_w *
              ((htw_u.unit⁻¹ : (W p k)ˣ) : W p k)) ^ p ^ r * (w₁ * x) := by
            rw [mul_pow]; ring
        _ = w₁ * x := by rw [isUnit_mul_inv htw_u, one_pow, one_mul]
    · rintro ⟨v, hv⟩
      exact ⟨WittVector.teichmuller p c_w * v, by rw [mul_pow, hv]⟩
  rw [hcancel_tw, hcancel_tw]
  have hres_wa : res (w₁ * (aU : W p k) ^ j) = 1 := by
    rw [map_mul, map_pow, hw₁_res, hres_aU, one_pow, mul_one]
  have hres_wb : res (w₁ * (bU : W p k) ^ j) = 1 := by
    rw [map_mul, map_pow, hw₁_res, hres_bU, one_pow, mul_one]
  rw [is_p_pow_iter_odd_iff hp3 hr1 hres_wa, is_p_pow_iter_odd_iff hp3 hr1 hres_wb]
  -- Write `j = p^s * j₀` with `¬ p ∣ j₀`
  set s := j.factorization p
  set j₀ := j / p ^ s
  have hj_eq : p ^ s * j₀ = j := Nat.mul_div_cancel' (Nat.ordProj_dvd j p)
  have hj₀_ndvd : ¬ p ∣ j₀ := by
    intro hpj
    have hle : s + 1 ≤ j.factorization p :=
      (hp.1.pow_dvd_iff_le_factorization (Nat.ne_of_gt hj_pos)).mp
        (by rw [pow_succ, ← hj_eq]; exact mul_dvd_mul_left _ hpj)
    omega
  obtain ⟨da, hda⟩ := one_add_p_pow_mul_odd (k := k) hp3 (WittVector.teichmuller p α) s j₀
  obtain ⟨db, hdb⟩ := one_add_p_pow_mul_odd (k := k) hp3 (WittVector.teichmuller p β) s j₀
  have ha_eq : (aU : W p k) ^ j =
      1 + (p : W p k) ^ (s + 1) * ((j₀ : W p k) * WittVector.teichmuller p α) +
      (p : W p k) ^ (s + 2) * da := by
    rw [haU, ← hj_eq]; exact hda
  have hb_eq : (bU : W p k) ^ j =
      1 + (p : W p k) ^ (s + 1) * ((j₀ : W p k) * WittVector.teichmuller p β) +
      (p : W p k) ^ (s + 2) * db := by
    rw [hbU, ← hj_eq]; exact hdb
  by_cases hrs : r ≤ s
  · have hda_dvd : (p : W p k) ^ (r + 1) ∣ ((aU : W p k) ^ j - 1) := by
      rw [ha_eq]
      have h1 : (p : W p k) ^ (r + 1) ∣ (p : W p k) ^ (s + 1) := pow_dvd_pow _ (by omega)
      have h2 : (p : W p k) ^ (r + 1) ∣ (p : W p k) ^ (s + 2) := pow_dvd_pow _ (by omega)
      have : 1 + (p : W p k) ^ (s + 1) * ((j₀ : W p k) * WittVector.teichmuller p α) +
          (p : W p k) ^ (s + 2) * da - 1 =
          (p : W p k) ^ (s + 1) * ((j₀ : W p k) * WittVector.teichmuller p α) +
          (p : W p k) ^ (s + 2) * da := by ring
      rw [this]
      exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
    have hdb_dvd : (p : W p k) ^ (r + 1) ∣ ((bU : W p k) ^ j - 1) := by
      rw [hb_eq]
      have h1 : (p : W p k) ^ (r + 1) ∣ (p : W p k) ^ (s + 1) := pow_dvd_pow _ (by omega)
      have h2 : (p : W p k) ^ (r + 1) ∣ (p : W p k) ^ (s + 2) := pow_dvd_pow _ (by omega)
      have : 1 + (p : W p k) ^ (s + 1) * ((j₀ : W p k) * WittVector.teichmuller p β) +
          (p : W p k) ^ (s + 2) * db - 1 =
          (p : W p k) ^ (s + 1) * ((j₀ : W p k) * WittVector.teichmuller p β) +
          (p : W p k) ^ (s + 2) * db := by ring
      rw [this]
      exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
    have hstep : ∀ x : W p k, (p : W p k) ^ (r + 1) ∣ (x - 1) →
        ((p : W p k) ^ (r + 1) ∣ (w₁ * x - 1) ↔ (p : W p k) ^ (r + 1) ∣ (w₁ - 1)) := by
      intro x hx
      have hrew : w₁ * x - 1 = (w₁ - 1) + w₁ * (x - 1) := by ring
      rw [hrew, dvd_add_left (dvd_mul_of_dvd_right hx w₁)]
    rw [hstep _ hda_dvd, hstep _ hdb_dvd]
  · have hsr : s + 2 ≤ r + 1 := by omega
    have hnot : ∀ (w_el : W p k) (s' j0' r' : ℕ) (γ : k) (dγ x : W p k),
        w_el ∈ Set.range (zpHom p k) → ¬ p ∣ j0' → s' + 2 ≤ r' + 1 →
        (∀ m : ℕ, (m : k) ≠ γ) →
        x = 1 + (p : W p k) ^ (s' + 1) * ((j0' : W p k) * WittVector.teichmuller p γ) +
            (p : W p k) ^ (s' + 2) * dγ →
        ¬ (p : W p k) ^ (r' + 1) ∣ (w_el * x - 1) := by
      intro w_el s' j0' r' γ dγ x hw_zp hj0' hsr' hγ hx hdvd
      have hdvd2 : (p : W p k) ^ (s' + 2) ∣ (w_el * x - 1) :=
        dvd_trans (pow_dvd_pow _ hsr') hdvd
      have hx1 : (p : W p k) ^ (s' + 1) ∣ (x - 1) := by
        rw [hx]
        have : 1 + (p : W p k) ^ (s' + 1) * ((j0' : W p k) * WittVector.teichmuller p γ) +
            (p : W p k) ^ (s' + 2) * dγ - 1 =
            (p : W p k) ^ (s' + 1) * ((j0' : W p k) * WittVector.teichmuller p γ +
              (p : W p k) * dγ) := by rw [pow_succ (p : W p k) (s' + 1)]; ring
        rw [this]
        exact dvd_mul_right _ _
      have hw1_dvd : (p : W p k) ^ (s' + 1) ∣ (w_el - 1) := by
        have hrew : w_el - 1 = (w_el * x - 1) - w_el * (x - 1) := by ring
        rw [hrew]
        exact dvd_sub (dvd_trans (pow_dvd_pow _ (Nat.le_succ _)) hdvd2)
          (dvd_mul_of_dvd_right hx1 w_el)
      obtain ⟨c, hc⟩ := hw1_dvd
      have hw1_sub_zp : w_el - 1 ∈ Set.range (zpHom p k) := by
        obtain ⟨y, hy⟩ := hw_zp
        exact ⟨y - 1, by rw [map_sub, map_one, hy]⟩
      obtain ⟨m₀, hm₀⟩ := res_div_pow_p_of_mem_range_zpHom hw1_sub_zp hc
      have hwx : w_el * x - 1 =
          (p : W p k) ^ (s' + 1) * (c + (j0' : W p k) * WittVector.teichmuller p γ) +
          (p : W p k) ^ (s' + 2) * (dγ + (p : W p k) ^ s' * c *
            ((j0' : W p k) * WittVector.teichmuller p γ) +
            (p : W p k) ^ (s' + 1) * c * dγ) := by
        have hw1eq : w_el = 1 + (p : W p k) ^ (s' + 1) * c := by linear_combination hc
        rw [hw1eq, hx]
        have h1 : (p : W p k) ^ (s' + 1) * (p : W p k) ^ (s' + 1) =
            (p : W p k) ^ (s' + 2) * (p : W p k) ^ s' := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        have h2 : (p : W p k) ^ (s' + 1) * (p : W p k) ^ (s' + 2) =
            (p : W p k) ^ (s' + 2) * (p : W p k) ^ (s' + 1) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        calc
          (1 + (p : W p k) ^ (s' + 1) * c) *
              (1 + (p : W p k) ^ (s' + 1) * ((j0' : W p k) * WittVector.teichmuller p γ) +
                (p : W p k) ^ (s' + 2) * dγ) - 1
            = (p : W p k) ^ (s' + 1) * (c + (j0' : W p k) * WittVector.teichmuller p γ) +
              (p : W p k) ^ (s' + 2) * dγ +
              ((p : W p k) ^ (s' + 1) * (p : W p k) ^ (s' + 1)) *
                (c * ((j0' : W p k) * WittVector.teichmuller p γ)) +
              ((p : W p k) ^ (s' + 1) * (p : W p k) ^ (s' + 2)) * (c * dγ) := by ring
          _ = (p : W p k) ^ (s' + 1) * (c + (j0' : W p k) * WittVector.teichmuller p γ) +
              (p : W p k) ^ (s' + 2) * (dγ + (p : W p k) ^ s' * c *
                ((j0' : W p k) * WittVector.teichmuller p γ) +
                (p : W p k) ^ (s' + 1) * c * dγ) := by rw [h1, h2]; ring
      rw [hwx] at hdvd2
      have hcdvd : (p : W p k) ^ (s' + 2) ∣
          (p : W p k) ^ (s' + 1) * (c + (j0' : W p k) * WittVector.teichmuller p γ) :=
        (dvd_add_left (dvd_mul_right _ _)).mp hdvd2
      obtain ⟨e, he⟩ := hcdvd
      rw [pow_succ (p : W p k) (s' + 1), mul_assoc] at he
      have hpdvd : (p : W p k) ∣ (c + (j0' : W p k) * WittVector.teichmuller p γ) :=
        ⟨e, mul_left_cancel₀ (pow_ne_zero (s' + 1) p_ne_zero_W) he⟩
      have hres0 := (p_dvd_iff_res_eq_zero _).mp hpdvd
      rw [map_add, map_mul, map_natCast, res_teich, ← hm₀] at hres0
      have hj0k : (j0' : k) ≠ 0 := fun h0 => hj0' ((CharP.cast_eq_zero_iff k p j0').mp h0)
      have hzmod :
          ZMod.castHom (dvd_refl p) k (-(m₀ : ZMod p) * (j0' : ZMod p)⁻¹) = γ := by
        rw [map_mul, map_neg, map_inv₀, map_natCast, map_natCast]
        have hγeq : (j0' : k) * γ = -(m₀ : k) := eq_neg_of_add_eq_zero_right hres0
        calc
          -(m₀ : k) * (j0' : k)⁻¹ = (j0' : k) * γ * (j0' : k)⁻¹ := by rw [hγeq]
          _ = γ * ((j0' : k) * (j0' : k)⁻¹) := by ring
          _ = γ := by rw [mul_inv_cancel₀ hj0k, mul_one]
      exact (not_prime_field_iff_ne_zmod γ).mp hγ _ hzmod
    exact ⟨fun h => absurd h (hnot w₁ s j₀ r α da _ hw₁_zp hj₀_ndvd hsr hα ha_eq),
           fun h => absurd h (hnot w₁ s j₀ r β db _ hw₁_zp hj₀_ndvd hsr hβ hb_eq)⟩

lemma extract_res_z_odd (hp3 : 3 ≤ p) {γ : k} {N : ℕ}
    {y v₁ v₂ z : K p k}
    (hv₁ : v₁ ∈ Set.range (toK : W p k →+* K p k))
    (hv₂ : v₂ ∈ Set.range (toK : W p k →+* K p k))
    (hy1 : y = (p : K p k) ^ N * toK (1 + (p : W p k) * WittVector.teichmuller p γ) * v₁)
    (hy2 : (p : K p k) ^ N * toK (1 + (p : W p k) * WittVector.teichmuller p γ) = y * v₂)
    (hpow : ∃ t : K p k, t ^ p = y)
    (hz : z ∈ Set.range (toK : W p k →+* K p k))
    (heq : (p : K p k) * y * z =
      (p : K p k) ^ N * toK (1 + (p : W p k) * WittVector.teichmuller p γ) - y) :
    ∃ zW : W p k, z = toK zW ∧ res zW = γ := by
  let aU : (W p k)ˣ :=
    ((isUnit_iff_res_ne_zero (1 + (p : W p k) * WittVector.teichmuller p γ)).mpr
      (by rw [res_one_add_p_mul]; exact one_ne_zero)).unit
  obtain ⟨u_y, v, rfl, hv⟩ := extract_unit_pow (a := aU) hp.1.pos hv₁ hv₂ hy1 hy2 hpow
  obtain ⟨zW, rfl⟩ := hz
  refine ⟨zW, rfl, ?_⟩
  have hW : (p : W p k) * (u_y : W p k) * zW = (aU : W p k) - (u_y : W p k) := by
    apply toK_injective
    apply mul_left_cancel₀ (pow_ne_zero N p_ne_zero_K)
    simp only [map_mul, map_sub, map_natCast]
    calc
      (p : K p k) ^ N * ((p : K p k) * toK (u_y : W p k) * toK zW)
        = (p : K p k) * ((p : K p k) ^ N * toK (u_y : W p k)) * toK zW := by ring
      _ = (p : K p k) ^ N * toK (aU : W p k) - (p : K p k) ^ N * toK (u_y : W p k) := heq
      _ = (p : K p k) ^ N * (toK (aU : W p k) - toK (u_y : W p k)) := by ring
  have hres_uy : res (u_y : W p k) = 1 := by
    have := congrArg res hW
    rw [map_mul, map_mul, res_p, zero_mul, zero_mul, map_sub,
      show res (aU : W p k) = 1 from res_one_add_p_mul _] at this
    exact (sub_eq_zero.mp this.symm).symm
  have hpow2 : (p : W p k) ^ 2 ∣ ((u_y : W p k) - 1) :=
    (is_p_pow_iter_odd_iff hp3 (le_refl 1) hres_uy).mp ⟨v, by simpa using hv⟩
  obtain ⟨c, hc⟩ := hpow2
  have huy_eq : (u_y : W p k) = 1 + (p : W p k) ^ 2 * c := by linear_combination hc
  have hW2 : (p : W p k) * ((u_y : W p k) * zW) =
      (p : W p k) * (WittVector.teichmuller p γ - (p : W p k) * c) := by
    calc
      (p : W p k) * ((u_y : W p k) * zW) = (aU : W p k) - (u_y : W p k) := by
        rw [← mul_assoc]; exact hW
      _ = (1 + (p : W p k) * WittVector.teichmuller p γ) - (1 + (p : W p k) ^ 2 * c) := by
        rw [huy_eq]; rfl
      _ = (p : W p k) * (WittVector.teichmuller p γ - (p : W p k) * c) := by
        rw [sq]; ring
  have hcancel := mul_left_cancel₀ p_ne_zero_W hW2
  have hrc := congrArg res hcancel
  rw [map_mul, hres_uy, one_mul, map_sub, res_teich, map_mul, res_p, zero_mul, sub_zero] at hrc
  exact hrc

lemma realize_fPolyDivP (m : ℤ[X]) (u0 y v₁ v₂ z : K p k) :
    (fPolyDivP p m).Realize ![u0] ![y, v₁, v₂, z] ↔
      ∃ w : K p k, w ∈ Set.range (toK : W p k →+* K p k) ∧
        (p : K p k) * w = m.eval₂ (Int.castRingHom (K p k)) z := by
  simp only [fPolyDivP, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_fInW,
    BoundedFormula.realize_bdEqual, realize_tMul, realize_tNat, realize_tPoly, Term.realize_var]
  constructor
  · rintro ⟨w, hw, heq⟩
    exact ⟨w, hw, heq⟩
  · rintro ⟨w, hw, heq⟩
    exact ⟨w, hw, heq⟩

lemma fPolyDivP_iff_eval_res {m : ℤ[X]} {zW : W p k} :
    (∃ w : K p k, w ∈ Set.range (toK : W p k →+* K p k) ∧
      (p : K p k) * w = m.eval₂ (Int.castRingHom (K p k)) (toK zW)) ↔
      m.eval₂ (Int.castRingHom k) (res zW) = 0 := by
  have hcompK : Int.castRingHom (K p k) = toK.comp (Int.castRingHom (W p k)) := by ext; simp
  have hcompk : Int.castRingHom k = res.comp (Int.castRingHom (W p k)) := by ext; simp
  rw [hcompK, ← Polynomial.hom_eval₂, hcompk, ← Polynomial.hom_eval₂, ← p_dvd_iff_res_eq_zero]
  constructor
  · rintro ⟨_, ⟨wW, rfl⟩, heq⟩
    refine ⟨wW, ?_⟩
    apply toK_injective
    simpa [map_mul, map_natCast] using heq.symm
  · rintro ⟨wW, hw⟩
    refine ⟨toK wW, ⟨wW, rfl⟩, ?_⟩
    rw [hw, map_mul, map_natCast]

lemma not_qe_odd_alg_sep (hp3 : 3 ≤ p) {α β : k} (m : ℤ[X])
    (hα : ∀ n : ℕ, (n : k) ≠ α) (hβ : ∀ n : ℕ, (n : k) ≠ β)
    (hmα : m.eval₂ (Int.castRingHom k) α = 0)
    (hmβ : m.eval₂ (Int.castRingHom k) β ≠ 0) :
    ¬ EliminatesQuantifiers (K p k) := by
  let aU : (W p k)ˣ :=
    ((isUnit_iff_res_ne_zero (1 + (p : W p k) * WittVector.teichmuller p α)).mpr
      (by rw [res_one_add_p_mul]; exact one_ne_zero)).unit
  let bU : (W p k)ˣ :=
    ((isUnit_iff_res_ne_zero (1 + (p : W p k) * WittVector.teichmuller p β)).mpr
      (by rw [res_one_add_p_mul]; exact one_ne_zero)).unit
  let φ : macintyreLanguage.Formula (Fin 1) := sepScaleFormula p p p (fPolyDivP p m)
  refine not_elim_quantifiers_of_sep (a := aU) (b := bU) hp.1.pos
    (hpow_odd_of_not_prime_field hp3 hα hβ aU bU rfl rfl) φ ?_
  intro N hN
  have hT : φ.Realize ![(p : K p k) ^ N * toK (aU : W p k)] := by
    rw [realize_sepScaleFormula]
    obtain ⟨q, rfl⟩ := hN
    refine ⟨(p : K p k) ^ (p * q), toK ((aU⁻¹ : (W p k)ˣ) : W p k), toK (aU : W p k),
      toK (WittVector.teichmuller p α), ⟨_, rfl⟩, ⟨_, rfl⟩, ?_, ?_, ?_, ⟨_, rfl⟩, ?_, ?_⟩
    · rw [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
    · rfl
    · exact ⟨(p : K p k) ^ q, by rw [← pow_mul, mul_comm]⟩
    · simp only [aU, IsUnit.unit_spec, map_add, map_one, map_mul, map_natCast]
      ring
    · rw [realize_fPolyDivP, fPolyDivP_iff_eval_res, res_teich]
      exact hmα
  have hF : ¬ φ.Realize ![(p : K p k) ^ N * toK (bU : W p k)] := by
    rw [realize_sepScaleFormula]
    rintro ⟨y, v₁, v₂, z, hv₁, hv₂, hy1, hy2, hpow, hz, heq, hextra⟩
    obtain ⟨zW, rfl, hrz⟩ := extract_res_z_odd hp3 hv₁ hv₂ hy1 hy2 hpow hz heq
    rw [realize_fPolyDivP, fPolyDivP_iff_eval_res, hrz] at hextra
    exact hmβ hextra
  exact ⟨fun _ => hF, fun _ => hT⟩

lemma not_qe_odd (hp3 : 3 ≤ p) (hbig : ∃ x : k, ∀ n : ℕ, (n : k) ≠ x) :
    ¬ EliminatesQuantifiers (K p k) := by
  classical
  by_cases halg : ∃ α : k, (∀ n : ℕ, (n : k) ≠ α) ∧ IsAlgZMod p α
  · -- Subcase 1a: some `α ∈ k \ 𝔽_p` is algebraic over `𝔽_p`
    obtain ⟨α, hα, halgα⟩ := halg
    obtain ⟨f, hf, hd2, hroot, hmin⟩ := exists_min_poly_zmod hα halgα
    set d := f.natDegree
    let ev : (Fin d → ZMod p) → k :=
      fun v => ∑ i : Fin d, (ZMod.castHom (dvd_refl p) k (v i)) * α ^ (i : ℕ)
    have hev_inj : Function.Injective ev := eval_vec_injective hmin
    let E : Finset k := Finset.univ.image ev
    let Fp : Finset k := Finset.univ.image (ZMod.castHom (dvd_refl p) k)
    let R : Finset k := (f.map (ZMod.castHom (dvd_refl p) k)).roots.toFinset
    have hE_card : E.card = p ^ d := by
      rw [Finset.card_image_of_injective _ hev_inj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, ZMod.card]
    have hFp_card : Fp.card ≤ p := by
      calc Fp.card ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_image_le
      _ = p := by rw [Finset.card_univ, ZMod.card]
    have hfmap_ne : f.map (ZMod.castHom (dvd_refl p) k) ≠ 0 := by
      intro h0
      apply hf
      ext i
      have hi : (f.map (ZMod.castHom (dvd_refl p) k)).coeff i = 0 := by
        rw [h0, Polynomial.coeff_zero]
      rw [Polynomial.coeff_map] at hi
      exact RingHom.injective (ZMod.castHom (dvd_refl p) k) (hi.trans (map_zero _).symm)
    have hR_card : R.card ≤ d := by
      calc R.card ≤ (f.map (ZMod.castHom (dvd_refl p) k)).roots.card :=
            Multiset.toFinset_card_le _
        _ ≤ (f.map (ZMod.castHom (dvd_refl p) k)).natDegree := Polynomial.card_roots' _
        _ ≤ d := Polynomial.natDegree_map_le
    have hlt_gen : ∀ n : ℕ, 2 ≤ n → p + n < p ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => nlinarith
      | succ n hn ih =>
        rw [pow_succ]
        nlinarith
    have hlt : p + d < p ^ d := hlt_gen d hd2
    have hsub_ne : (E \ (Fp ∪ R)).Nonempty := by
      rw [← Finset.card_pos]
      have hle : (Fp ∪ R).card ≤ p + d :=
        le_trans (Finset.card_union_le _ _) (Nat.add_le_add hFp_card hR_card)
      have hcard : E.card - (Fp ∪ R).card ≤ (E \ (Fp ∪ R)).card := Finset.le_card_sdiff _ _
      omega
    obtain ⟨β, hβ_mem⟩ := hsub_ne
    simp only [Finset.mem_sdiff, Finset.mem_union] at hβ_mem
    have hβ_not_Fp : ∀ n : ℕ, (n : k) ≠ β := by
      rw [not_prime_field_iff_ne_zmod]
      intro z hz
      exact hβ_mem.2 (Or.inl (Finset.mem_image.mpr ⟨z, Finset.mem_univ z, hz⟩))
    have hβ_not_root : f.eval₂ (ZMod.castHom (dvd_refl p) k) β ≠ 0 := by
      intro hz
      have hrmem : β ∈ (f.map (ZMod.castHom (dvd_refl p) k)).roots := by
        rw [Polynomial.mem_roots hfmap_ne, Polynomial.IsRoot, Polynomial.eval_map]
        exact hz
      exact hβ_mem.2 (Or.inr (Multiset.mem_toFinset.mpr hrmem))
    let m : ℤ[X] := liftZModPoly f
    refine not_qe_odd_alg_sep hp3 m hα hβ_not_Fp ?_ ?_
    · rw [eval_liftZModPoly]; exact hroot
    · rw [eval_liftZModPoly]; exact hβ_not_root
  · -- Subcase 1b: every `x ∈ k \ 𝔽_p` is transcendental over `𝔽_p`
    obtain ⟨t, ht⟩ := hbig
    -- Find a non-square `c ≠ 0` in `ZMod p` (since `x ↦ x^2` on `(ZMod p)ˣ` is not injective)
    have hnonsq : ∃ c : ZMod p, c ≠ 0 ∧ ∀ s : ZMod p, s ^ 2 ≠ c := by
      have hnotinj : ¬ Function.Injective (fun x : (ZMod p)ˣ => x ^ 2) := by
        intro hinj
        have h1 : ((-1 : (ZMod p)ˣ) ^ 2) = (1 : (ZMod p)ˣ) ^ 2 := by simp
        have hneg := hinj h1
        have hval : (-1 : ZMod p) = 1 := congrArg Units.val hneg
        have h2 : (2 : ZMod p) = 0 := by
          have : (1 : ZMod p) + 1 = 0 := by linear_combination -hval
          simpa [one_add_one_eq_two] using this
        have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
        have hle := Nat.le_of_dvd (by norm_num) hdvd
        omega
      have hnotsurj : ¬ Function.Surjective (fun x : (ZMod p)ˣ => x ^ 2) := by
        intro hsurj
        exact hnotinj ((Finite.injective_iff_surjective).mpr hsurj)
      rw [Function.Surjective, not_forall] at hnotsurj
      obtain ⟨cU, hcU⟩ := hnotsurj
      refine ⟨(cU : ZMod p), cU.ne_zero, ?_⟩
      intro s hs
      have hs0 : s ≠ 0 := fun h0 => cU.ne_zero (by rw [← hs, h0, zero_pow (by norm_num)])
      let sU : (ZMod p)ˣ := Units.mk0 s hs0
      exact hcU ⟨sU, Units.ext (by simpa [sU] using hs)⟩
    obtain ⟨c, hc0, hcsq⟩ := hnonsq
    have hck0 : (ZMod.castHom (dvd_refl p) k c) ≠ 0 := fun h0 =>
      hc0 (RingHom.injective (ZMod.castHom (dvd_refl p) k) (by simpa using h0))
    have ht0 : t ≠ 0 := fun h0 => ht 0 (by simp [h0])
    set α : k := t ^ 2
    set β : k := (ZMod.castHom (dvd_refl p) k c) * t ^ 2
    have hα : ∀ n : ℕ, (n : k) ≠ α := by
      rw [not_prime_field_iff_ne_zmod]
      intro z hz
      apply halg
      refine ⟨t, ht, Polynomial.X ^ 2 - Polynomial.C z, ?_, ?_⟩
      · intro h0
        have := congrArg (fun q : (ZMod p)[X] => q.coeff 2) h0
        simp at this
      · simp [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
          hz, α]
    have hβ : ∀ n : ℕ, (n : k) ≠ β := by
      rw [not_prime_field_iff_ne_zmod]
      intro z hz
      apply halg
      refine ⟨t, ht, Polynomial.C c * Polynomial.X ^ 2 - Polynomial.C z, ?_, ?_⟩
      · intro h0
        have := congrArg (fun q : (ZMod p)[X] => q.coeff 2) h0
        simp [hc0] at this
      · simp [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
          Polynomial.eval₂_C, hz, β]
    have hβ_nonsq : ∀ s : k, s ^ 2 ≠ β := by
      intro s hs
      have hst : (s / t) ^ 2 = ZMod.castHom (dvd_refl p) k c := by
        rw [div_pow, hs]
        simp only [β]
        field_simp [ht0]
      have hst_alg : IsAlgZMod p (s / t) := by
        refine ⟨Polynomial.X ^ 2 - Polynomial.C c, ?_, ?_⟩
        · intro h0
          have := congrArg (fun q : (ZMod p)[X] => q.coeff 2) h0
          simp at this
        · simp [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
            hst]
      have hst_fp : ¬ ∀ n : ℕ, (n : k) ≠ s / t := fun h => halg ⟨s / t, h, hst_alg⟩
      push Not at hst_fp
      obtain ⟨n, hn⟩ := hst_fp
      have hsqz : (n : ZMod p) ^ 2 = c := by
        apply RingHom.injective (ZMod.castHom (dvd_refl p) k)
        rw [map_pow, map_natCast, hn, hst]
      exact hcsq (n : ZMod p) hsqz
    let aU : (W p k)ˣ :=
      ((isUnit_iff_res_ne_zero (1 + (p : W p k) * WittVector.teichmuller p α)).mpr
        (by rw [res_one_add_p_mul]; exact one_ne_zero)).unit
    let bU : (W p k)ˣ :=
      ((isUnit_iff_res_ne_zero (1 + (p : W p k) * WittVector.teichmuller p β)).mpr
        (by rw [res_one_add_p_mul]; exact one_ne_zero)).unit
    let extra : macintyreLanguage.BoundedFormula (Fin 1) 4 := fPow 2 (Term.var (Sum.inr 3))
    let φ : macintyreLanguage.Formula (Fin 1) := sepScaleFormula p p p extra
    refine not_elim_quantifiers_of_sep (a := aU) (b := bU) hp.1.pos
      (hpow_odd_of_not_prime_field hp3 hα hβ aU bU rfl rfl) φ ?_
    intro N hN
    have hT : φ.Realize ![(p : K p k) ^ N * toK (aU : W p k)] := by
      rw [realize_sepScaleFormula]
      obtain ⟨q, rfl⟩ := hN
      refine ⟨(p : K p k) ^ (p * q), toK ((aU⁻¹ : (W p k)ˣ) : W p k), toK (aU : W p k),
        toK (WittVector.teichmuller p α), ⟨_, rfl⟩, ⟨_, rfl⟩, ?_, ?_, ?_, ⟨_, rfl⟩, ?_, ?_⟩
      · rw [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
      · rfl
      · exact ⟨(p : K p k) ^ q, by rw [← pow_mul, mul_comm]⟩
      · simp only [aU, IsUnit.unit_spec, map_add, map_one, map_mul, map_natCast]
        ring
      · simp only [extra, realize_fPow, Term.realize_var]
        refine ⟨toK (WittVector.teichmuller p t), ?_⟩
        rw [← map_pow, ← map_pow]
        rfl
    have hF : ¬ φ.Realize ![(p : K p k) ^ N * toK (bU : W p k)] := by
      rw [realize_sepScaleFormula]
      rintro ⟨y, v₁, v₂, z, hv₁, hv₂, hy1, hy2, hpow, hz, heq, hextra⟩
      obtain ⟨zW, rfl, hrz⟩ := extract_res_z_odd hp3 hv₁ hv₂ hy1 hy2 hpow hz heq
      simp only [extra, realize_fPow, Term.realize_var] at hextra
      have hzW_u : IsUnit zW := (isUnit_iff_res_ne_zero zW).mpr (by
        rw [hrz]
        exact mul_ne_zero hck0 (pow_ne_zero 2 ht0))
      have hKpow : ∃ s : K p k, s ^ 2 = (p : K p k) ^ (0 : ℤ) * toK (hzW_u.unit : W p k) := by
        simpa using hextra
      obtain ⟨_, sW, hsW⟩ := (exists_pow_K_iff_W (by norm_num : 0 < 2)).mp hKpow
      have hres_s : (res sW) ^ 2 = β := by
        rw [← map_pow, hsW, IsUnit.unit_spec, hrz]
      exact hβ_nonsq (res sW) hres_s
    exact ⟨fun _ => hF, fun _ => hT⟩

/-! ### Case 2: Characteristic `p = 2` -/

omit hp in
lemma wp_sq_iff (hp2 : p = 2) (x : k) : x ^ 2 ∈ wp k ↔ x ∈ wp k := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨d, hd⟩ := exists_pth_root_iter_k (p := p) c 1
    rw [hp2, pow_one] at hd
    refine ⟨d, ?_⟩
    have h2 : (2 : k) = 0 := char2_two_eq_zero hp2
    have hsq : (d ^ 2 + d) ^ 2 = x ^ 2 := by
      calc (d ^ 2 + d) ^ 2 = (d ^ 2) ^ 2 + d ^ 2 + (2 : k) * (d ^ 2 * d) := by ring
      _ = c ^ 2 + c := by rw [hd, h2, zero_mul, add_zero]
      _ = x ^ 2 := hc
    have hsub : (d ^ 2 + d - x) ^ 2 = 0 := by
      linear_combination hsq + (x ^ 2 - (d ^ 2 + d) * x) * h2
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsub)
  · rintro ⟨c, rfl⟩
    refine ⟨c ^ 2, ?_⟩
    have h2 : (2 : k) = 0 := char2_two_eq_zero hp2
    linear_combination -c ^ 3 * h2

/-- Subcase 2a: `p = 2` and `∃ α : k, α ∉ wp k ∧ 1 + α ∉ wp k`. -/
lemma not_qe_two_case2a (hp2 : p = 2) {α : k} (hα1 : α ∉ wp k) (hα2 : 1 + α ∉ wp k) :
    ¬ EliminatesQuantifiers (K p k) := by
  subst hp2
  let aW : W 2 k := 1 + (2 : W 2 k) ^ 2 * WittVector.teichmuller 2 α
  have ha_res : res aW = 1 := res_one_add_four_mul _
  have hb_res : res (-aW) = 1 := by
    rw [map_neg, ha_res, char2_neg_eq rfl]
  let aU : (W 2 k)ˣ := ((isUnit_iff_res_ne_zero aW).mpr (by rw [ha_res]; exact one_ne_zero)).unit
  let bU : (W 2 k)ˣ := ((isUnit_iff_res_ne_zero (-aW)).mpr (by rw [hb_res]; exact one_ne_zero)).unit
  have hnot_sq : ∀ (w : ℤ), ¬ (2 : ℤ) ∣ w → ∀ (j : ℕ), ¬ 2 ∣ j →
      ¬ ∃ v : W 2 k, v ^ 2 = (w : W 2 k) * aW ^ j := by
    intro w hw j hj ⟨v, hv⟩
    have hres_w : res (w : W 2 k) = 1 := res_odd_int hw
    have hres_wa : res ((w : W 2 k) * aW ^ j) = 1 := by
      rw [map_mul, map_pow, hres_w, ha_res, one_pow, mul_one]
    have h2pow : ∃ z : W 2 k, (w : W 2 k) * aW ^ j = 1 + (2 : W 2 k) ^ 2 * z ∧ res z ∈ wp k :=
      (is_two_pow_iter_iff (p := 2) (k := k) rfl (le_refl 1) hres_wa).mp ⟨v, by simpa using hv⟩
    obtain ⟨z, hz, hz_wp⟩ := h2pow
    obtain ⟨d, hd⟩ := one_add_four_pow_mul_odd (p := 2) (k := k) rfl
      (WittVector.teichmuller 2 α) 0 j hj
    have haj : aW ^ j = 1 + (2 : W 2 k) ^ 2 * WittVector.teichmuller 2 α + (2 : W 2 k) ^ 3 * d := by
      simpa [aW] using hd
    have hmod8 : w % 8 = 1 ∨ w % 8 = 3 ∨ w % 8 = 5 ∨ w % 8 = 7 := by omega
    have hneg_mod4 : ∀ (q : ℤ), (w : W 2 k) = -1 + (2 : W 2 k) ^ 2 * (q : W 2 k) → False := by
      intro q hw_eq
      have h1 : (w : W 2 k) * aW ^ j - (1 + (2 : W 2 k) ^ 2 * z) = 0 := sub_eq_zero.mpr hz
      have h2 : (2 : W 2 k) * (-1 + (2 : W 2 k) * ((q : W 2 k) * aW ^ j -
          WittVector.teichmuller 2 α - (2 : W 2 k) * d - z)) =
          (w : W 2 k) * aW ^ j - (1 + (2 : W 2 k) ^ 2 * z) := by
        rw [hw_eq]
        have hstep : (-1 + (2 : W 2 k) ^ 2 * (q : W 2 k)) * aW ^ j =
            -aW ^ j + (2 : W 2 k) ^ 2 * (q : W 2 k) * aW ^ j := by ring
        rw [hstep, haj]; ring
      have hsub : (2 : W 2 k) * (-1 + (2 : W 2 k) * ((q : W 2 k) * aW ^ j -
          WittVector.teichmuller 2 α - (2 : W 2 k) * d - z)) = (2 : W 2 k) * 0 := by
        rw [h2, h1, mul_zero]
      have hcancel := mul_left_cancel₀ two_ne_zero_W hsub
      have hrc := congrArg res hcancel
      rw [map_add, map_neg, map_one, map_mul, res_two, zero_mul, add_zero, map_zero] at hrc
      exact neg_ne_zero.mpr one_ne_zero hrc
    rcases hmod8 with h1 | h3 | h5 | h7
    · have hw_eq : (w : W 2 k) = 1 + (2 : W 2 k) ^ 3 * ((w / 8 : ℤ) : W 2 k) := by
        have hdiv : w = 1 + 8 * (w / 8) := by omega
        have := congrArg (fun u : ℤ => (u : W 2 k)) hdiv
        simp only [Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_ofNat] at this
        have h8 : (8 : W 2 k) = (2 : W 2 k) ^ 3 := by norm_num
        rw [← h8]; exact this
      have hprod : (w : W 2 k) * aW ^ j =
          1 + (2 : W 2 k) ^ 2 * (WittVector.teichmuller 2 α +
            (2 : W 2 k) * (d + ((w / 8 : ℤ) : W 2 k) * aW ^ j)) := by
        rw [hw_eq]
        calc
          (1 + (2 : W 2 k) ^ 3 * ((w / 8 : ℤ) : W 2 k)) * aW ^ j
            = aW ^ j + (2 : W 2 k) ^ 3 * (((w / 8 : ℤ) : W 2 k) * aW ^ j) := by ring
          _ = 1 + (2 : W 2 k) ^ 2 * (WittVector.teichmuller 2 α +
                (2 : W 2 k) * (d + ((w / 8 : ℤ) : W 2 k) * aW ^ j)) := by
              rw [haj]; ring
      have hzeq : z = WittVector.teichmuller 2 α +
          (2 : W 2 k) * (d + ((w / 8 : ℤ) : W 2 k) * aW ^ j) := by
        apply mul_left_cancel₀ (pow_ne_zero 2 two_ne_zero_W)
        linear_combination -hz + hprod
      rw [hzeq, map_add, res_teich, map_mul, res_two, zero_mul, add_zero] at hz_wp
      exact hα1 hz_wp
    · refine hneg_mod4 ((w + 1) / 4) ?_
      have hdiv : w = -1 + 4 * ((w + 1) / 4) := by omega
      have := congrArg (fun u : ℤ => (u : W 2 k)) hdiv
      simp only [Int.cast_add, Int.cast_neg, Int.cast_one, Int.cast_mul, Int.cast_ofNat] at this
      have h4 : (4 : W 2 k) = (2 : W 2 k) ^ 2 := by norm_num
      rw [← h4]; exact this
    · have hw_eq : (w : W 2 k) =
          1 + (2 : W 2 k) ^ 2 + (2 : W 2 k) ^ 3 * ((w / 8 : ℤ) : W 2 k) := by
        have hdiv : w = 1 + 4 + 8 * (w / 8) := by omega
        have := congrArg (fun u : ℤ => (u : W 2 k)) hdiv
        simp only [Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_ofNat] at this
        have h4 : (4 : W 2 k) = (2 : W 2 k) ^ 2 := by norm_num
        have h8 : (8 : W 2 k) = (2 : W 2 k) ^ 3 := by norm_num
        rw [← h4, ← h8]; exact this
      have hprod : (w : W 2 k) * aW ^ j =
          1 + (2 : W 2 k) ^ 2 * (1 + WittVector.teichmuller 2 α +
            (2 : W 2 k) * (d + (2 : W 2 k) * WittVector.teichmuller 2 α +
              (2 : W 2 k) ^ 2 * d + ((w / 8 : ℤ) : W 2 k) * aW ^ j)) := by
        rw [hw_eq]
        calc
          (1 + (2 : W 2 k) ^ 2 + (2 : W 2 k) ^ 3 * ((w / 8 : ℤ) : W 2 k)) * aW ^ j
            = aW ^ j + (2 : W 2 k) ^ 2 * aW ^ j +
                (2 : W 2 k) ^ 3 * (((w / 8 : ℤ) : W 2 k) * aW ^ j) := by ring
          _ = 1 + (2 : W 2 k) ^ 2 * (1 + WittVector.teichmuller 2 α +
                (2 : W 2 k) * (d + (2 : W 2 k) * WittVector.teichmuller 2 α +
                  (2 : W 2 k) ^ 2 * d + ((w / 8 : ℤ) : W 2 k) * aW ^ j)) := by
              rw [haj]; ring
      have hzeq : z = 1 + WittVector.teichmuller 2 α +
          (2 : W 2 k) * (d + (2 : W 2 k) * WittVector.teichmuller 2 α +
            (2 : W 2 k) ^ 2 * d + ((w / 8 : ℤ) : W 2 k) * aW ^ j) := by
        apply mul_left_cancel₀ (pow_ne_zero 2 two_ne_zero_W)
        linear_combination -hz + hprod
      rw [hzeq, map_add, map_add, map_one, res_teich, map_mul, res_two, zero_mul, add_zero] at hz_wp
      exact hα2 hz_wp
    · refine hneg_mod4 ((w + 1) / 4) ?_
      have hdiv : w = -1 + 4 * ((w + 1) / 4) := by omega
      have := congrArg (fun u : ℤ => (u : W 2 k)) hdiv
      simp only [Int.cast_add, Int.cast_neg, Int.cast_one, Int.cast_mul, Int.cast_ofNat] at this
      have h4 : (4 : W 2 k) = (2 : W 2 k) ^ 2 := by norm_num
      rw [← h4]; exact this
  have hpow : ∀ (w : ℤ), ¬ (2 : ℤ) ∣ w → ∀ (j n : ℕ), 0 < n →
      ((∃ v : W 2 k, v ^ n = (w : W 2 k) * (aU : W 2 k) ^ j) ↔
       (∃ v : W 2 k, v ^ n = (w : W 2 k) * (bU : W 2 k) ^ j)) := by
    intro w hw j n hn
    by_cases hj : 2 ∣ j
    · obtain ⟨t, rfl⟩ := hj
      have hbpow : (bU : W 2 k) ^ (2 * t) = (aU : W 2 k) ^ (2 * t) := by
        simp only [aU, bU, IsUnit.unit_spec, pow_mul, neg_sq]
      rw [hbpow]
    · set r := n.factorization 2
      set m := n / 2 ^ r
      have hn_eq : 2 ^ r * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)
      have hpr_pos : 0 < 2 ^ r := pow_pos (by norm_num) r
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hn_eq; omega
      have hm_ndvd : ¬ 2 ∣ m := by
        intro hpm
        have hle : r + 1 ≤ n.factorization 2 :=
          ((Nat.prime_two).pow_dvd_iff_le_factorization (Nat.ne_of_gt hn)).mp
            (by rw [pow_succ, ← hn_eq]; exact mul_dvd_mul_left _ hpm)
        omega
      have hcop : Nat.Coprime (2 ^ r) m :=
        ((Nat.prime_two).coprime_iff_not_dvd.mpr hm_ndvd).pow_left r
      have hwu : IsUnit (w : W 2 k) := (isUnit_iff_res_ne_zero _).mpr fun h0 =>
        hw ((CharP.intCast_eq_zero_iff k 2 w).mp (by simpa using h0))
      have hua : IsUnit ((w : W 2 k) * (aU : W 2 k) ^ j) := hwu.mul (aU.isUnit.pow j)
      have hub : IsUnit ((w : W 2 k) * (bU : W 2 k) ^ j) := hwu.mul (bU.isUnit.pow j)
      rw [← hn_eq, exists_pow_mul_of_coprime_pos hpr_pos hm_pos hcop hua,
        exists_pow_mul_of_coprime_pos hpr_pos hm_pos hcop hub]
      have hm_iff : (∃ v : W 2 k, v ^ m = (w : W 2 k) * (aU : W 2 k) ^ j) ↔
          (∃ v : W 2 k, v ^ m = (w : W 2 k) * (bU : W 2 k) ^ j) := by
        rw [exists_root_coprime_iff hm_ndvd hua, exists_root_coprime_iff hm_ndvd hub]
        have h1 : res ((w : W 2 k) * (aU : W 2 k) ^ j) = 1 := by
          rw [map_mul, map_pow, res_odd_int hw, show res (aU : W 2 k) = 1 from ha_res,
            one_pow, mul_one]
        have h2 : res ((w : W 2 k) * (bU : W 2 k) ^ j) = 1 := by
          rw [map_mul, map_pow, res_odd_int hw, show res (bU : W 2 k) = 1 from hb_res,
            one_pow, mul_one]
        rw [h1, h2]
      refine and_congr ?_ hm_iff
      by_cases hr0 : r = 0
      · rw [hr0, pow_zero]; simp
      · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
        have hno_a : ¬ ∃ v : W 2 k, v ^ (2 ^ r) = (w : W 2 k) * (aU : W 2 k) ^ j := by
          rintro ⟨v, hv⟩
          have hr_split : 2 ^ r = 2 ^ (r - 1) * 2 := by
            rw [← pow_succ, Nat.sub_add_cancel hr1]
          rw [hr_split, pow_mul] at hv
          exact hnot_sq w hw j hj ⟨v ^ (2 ^ (r - 1)), hv⟩
        have hno_b : ¬ ∃ v : W 2 k, v ^ (2 ^ r) = (w : W 2 k) * (bU : W 2 k) ^ j := by
          rintro ⟨v, hv⟩
          have hr_split : 2 ^ r = 2 ^ (r - 1) * 2 := by
            rw [← pow_succ, Nat.sub_add_cancel hr1]
          rw [hr_split, pow_mul] at hv
          have hbj : (w : W 2 k) * (bU : W 2 k) ^ j = ((-w : ℤ) : W 2 k) * aW ^ j := by
            have hodd : Odd j := Nat.not_even_iff_odd.mp (fun ⟨t, ht⟩ => hj ⟨t, by omega⟩)
            simp only [bU, IsUnit.unit_spec, hodd.neg_pow, Int.cast_neg]
            ring
          rw [hbj] at hv
          have hnw : ¬ (2 : ℤ) ∣ -w := fun h => hw (dvd_neg.mp h)
          exact hnot_sq (-w) hnw j hj ⟨v ^ (2 ^ (r - 1)), hv⟩
        exact ⟨fun h => absurd h hno_a, fun h => absurd h hno_b⟩
  let φ : macintyreLanguage.Formula (Fin 1) := sepScaleFormula 2 4 4 ⊤
  refine not_elim_quantifiers_of_sep (a := aU) (b := bU) (by norm_num : 0 < 4) hpow φ ?_
  intro N hN
  have hT : φ.Realize ![(2 : K 2 k) ^ N * toK (aU : W 2 k)] := by
    rw [realize_sepScaleFormula]
    obtain ⟨q, rfl⟩ := hN
    refine ⟨(2 : K 2 k) ^ (4 * q), toK ((aU⁻¹ : (W 2 k)ˣ) : W 2 k), toK (aU : W 2 k),
      toK (WittVector.teichmuller 2 α), ⟨_, rfl⟩, ⟨_, rfl⟩, ?_, ?_, ?_, ⟨_, rfl⟩, ?_, ?_⟩
    · rw [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
    · rfl
    · exact ⟨(2 : K 2 k) ^ q, by rw [← pow_mul, mul_comm]⟩
    · simp only [aU, aW, IsUnit.unit_spec, map_add, map_one, map_mul, map_pow, map_ofNat]
      ring
    · simp
  have hF : ¬ φ.Realize ![(2 : K 2 k) ^ N * toK (bU : W 2 k)] := by
    rw [realize_sepScaleFormula]
    rintro ⟨y, v₁, v₂, z, hv₁, hv₂, hy1, hy2, hpowy, hz, heq, _⟩
    obtain ⟨u_y, v, rfl, hv⟩ :=
      extract_unit_pow (a := bU) (by norm_num : 0 < 4) hv₁ hv₂ hy1 hy2 hpowy
    obtain ⟨zW, rfl⟩ := hz
    have hW : (4 : W 2 k) * (u_y : W 2 k) * zW = (bU : W 2 k) - (u_y : W 2 k) := by
      apply toK_injective
      apply mul_left_cancel₀ (pow_ne_zero N (p_ne_zero_K (p := 2) (k := k)))
      simp only [map_mul, map_sub, map_ofNat]
      calc
        (2 : K 2 k) ^ N * ((4 : K 2 k) * toK (u_y : W 2 k) * toK zW)
          = (4 : K 2 k) * ((2 : K 2 k) ^ N * toK (u_y : W 2 k)) * toK zW := by ring
        _ = (2 : K 2 k) ^ N * toK (bU : W 2 k) - (2 : K 2 k) ^ N * toK (u_y : W 2 k) := heq
        _ = (2 : K 2 k) ^ N * (toK (bU : W 2 k) - toK (u_y : W 2 k)) := by ring
    have hres_uy : res (u_y : W 2 k) = 1 := by
      have := congrArg res hW
      have h4 : res (4 : W 2 k) = 0 := by
        have : (4 : W 2 k) = (2 : W 2 k) ^ 2 := by norm_num
        rw [this, map_pow, res_two, zero_pow (by norm_num)]
      rw [map_mul, map_mul, h4, zero_mul, zero_mul, map_sub] at this
      have hb1 : res (bU : W 2 k) = 1 := hb_res
      rw [hb1] at this
      exact (sub_eq_zero.mp this.symm).symm
    obtain ⟨c, hc, _⟩ :=
      (is_two_pow_iter_iff (p := 2) (k := k) rfl (by norm_num : 1 ≤ 2) hres_uy).mp
        ⟨v, by simpa using hv⟩
    have h2eq : (2 : W 2 k) * (-1 - (2 : W 2 k) * (WittVector.teichmuller 2 α +
        (2 : W 2 k) * c + (u_y : W 2 k) * zW)) = (2 : W 2 k) * 0 := by
      have h0 : (bU : W 2 k) - (u_y : W 2 k) - (4 : W 2 k) * (u_y : W 2 k) * zW = 0 :=
        sub_eq_zero.mpr hW.symm
      have hbval : (bU : W 2 k) = -(1 + (2 : W 2 k) ^ 2 * WittVector.teichmuller 2 α) := rfl
      have hstep : (2 : W 2 k) * (-1 - (2 : W 2 k) * (WittVector.teichmuller 2 α +
          (2 : W 2 k) * c + (u_y : W 2 k) * zW)) =
          (bU : W 2 k) - (u_y : W 2 k) - (4 : W 2 k) * (u_y : W 2 k) * zW := by
        rw [hbval]
        conv_rhs => arg 1; arg 2; rw [hc]
        simp only [Nat.cast_ofNat]; ring
      rw [hstep, h0, mul_zero]
    have hcancel := mul_left_cancel₀ two_ne_zero_W h2eq
    have hrc := congrArg res hcancel
    rw [map_sub, map_neg, map_one, map_mul, res_two, zero_mul, sub_zero, map_zero] at hrc
    exact neg_ne_zero.mpr one_ne_zero hrc
  exact ⟨fun _ => hF, fun _ => hT⟩

/-- Shared `hpow` for `p = 2` and `a = 1 + 4 * teich α`, `b = 1 + 4 * teich β` with
`α, β ∈ wp k \ 𝔽_2`. -/
lemma hpow_two_of_wp_not_prime (hp2 : p = 2) {α β : k}
    (hα_wp : α ∈ wp k) (hβ_wp : β ∈ wp k)
    (hα : ∀ n : ℕ, (n : k) ≠ α) (hβ : ∀ n : ℕ, (n : k) ≠ β)
    (aU bU : (W p k)ˣ)
    (haU : (aU : W p k) = 1 + (p : W p k) ^ 2 * WittVector.teichmuller p α)
    (hbU : (bU : W p k) = 1 + (p : W p k) ^ 2 * WittVector.teichmuller p β) :
    ∀ (w : ℤ), ¬ (p : ℤ) ∣ w → ∀ (j n : ℕ), 0 < n →
      ((∃ v : W p k, v ^ n = (w : W p k) * (aU : W p k) ^ j) ↔
       (∃ v : W p k, v ^ n = (w : W p k) * (bU : W p k) ^ j)) := by
  subst hp2
  simp only [Nat.cast_ofNat] at haU hbU
  intro w hw j n hn
  have hwu : IsUnit (w : W 2 k) := (isUnit_iff_res_ne_zero _).mpr fun h0 =>
    hw ((CharP.intCast_eq_zero_iff k 2 w).mp (by simpa using h0))
  set r := n.factorization 2
  set m := n / 2 ^ r
  have hn_eq : 2 ^ r * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)
  have hpr_pos : 0 < 2 ^ r := pow_pos (by norm_num) r
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hn_eq; omega
  have hm_ndvd : ¬ 2 ∣ m := by
    intro hpm
    have hle : r + 1 ≤ n.factorization 2 :=
      ((Nat.prime_two).pow_dvd_iff_le_factorization (Nat.ne_of_gt hn)).mp
        (by rw [pow_succ, ← hn_eq]; exact mul_dvd_mul_left _ hpm)
    omega
  have hcop : Nat.Coprime (2 ^ r) m :=
    ((Nat.prime_two).coprime_iff_not_dvd.mpr hm_ndvd).pow_left r
  have hua : IsUnit ((w : W 2 k) * (aU : W 2 k) ^ j) := hwu.mul (aU.isUnit.pow j)
  have hub : IsUnit ((w : W 2 k) * (bU : W 2 k) ^ j) := hwu.mul (bU.isUnit.pow j)
  rw [← hn_eq, exists_pow_mul_of_coprime_pos hpr_pos hm_pos hcop hua,
    exists_pow_mul_of_coprime_pos hpr_pos hm_pos hcop hub]
  have hres_w : res (w : W 2 k) = 1 := res_odd_int hw
  have hres_aU : res (aU : W 2 k) = 1 := by rw [haU, res_one_add_four_mul]
  have hres_bU : res (bU : W 2 k) = 1 := by rw [hbU, res_one_add_four_mul]
  have hres_wa : res ((w : W 2 k) * (aU : W 2 k) ^ j) = 1 := by
    rw [map_mul, map_pow, hres_w, hres_aU, one_pow, mul_one]
  have hres_wb : res ((w : W 2 k) * (bU : W 2 k) ^ j) = 1 := by
    rw [map_mul, map_pow, hres_w, hres_bU, one_pow, mul_one]
  have hm_iff : (∃ v : W 2 k, v ^ m = (w : W 2 k) * (aU : W 2 k) ^ j) ↔
      (∃ v : W 2 k, v ^ m = (w : W 2 k) * (bU : W 2 k) ^ j) := by
    rw [exists_root_coprime_iff hm_ndvd hua, exists_root_coprime_iff hm_ndvd hub, hres_wa, hres_wb]
  refine and_congr ?_ hm_iff
  by_cases hr0 : r = 0
  · rw [hr0, pow_zero]; simp
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
  by_cases hj0 : j = 0
  · subst hj0; simp
  have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
  rw [is_two_pow_iter_iff (p := 2) rfl hr1 hres_wa,
    is_two_pow_iter_iff (p := 2) rfl hr1 hres_wb]
  simp only [Nat.cast_ofNat]
  set s := j.factorization 2
  set j₀ := j / 2 ^ s
  have hj_eq : 2 ^ s * j₀ = j := Nat.mul_div_cancel' (Nat.ordProj_dvd j 2)
  have hj₀_ndvd : ¬ 2 ∣ j₀ := by
    intro hpj
    have hle : s + 1 ≤ j.factorization 2 :=
      ((Nat.prime_two).pow_dvd_iff_le_factorization (Nat.ne_of_gt hj_pos)).mp
        (by rw [pow_succ, ← hj_eq]; exact mul_dvd_mul_left _ hpj)
    omega
  obtain ⟨da, hda⟩ := one_add_four_pow_mul_odd (p := 2) (k := k) rfl
    (WittVector.teichmuller 2 α) s j₀ hj₀_ndvd
  obtain ⟨db, hdb⟩ := one_add_four_pow_mul_odd (p := 2) (k := k) rfl
    (WittVector.teichmuller 2 β) s j₀ hj₀_ndvd
  have ha_eq : (aU : W 2 k) ^ j =
      1 + (2 : W 2 k) ^ (s + 2) * WittVector.teichmuller 2 α + (2 : W 2 k) ^ (s + 3) * da := by
    rw [haU, ← hj_eq]; simpa only [Nat.cast_ofNat] using hda
  have hb_eq : (bU : W 2 k) ^ j =
      1 + (2 : W 2 k) ^ (s + 2) * WittVector.teichmuller 2 β + (2 : W 2 k) ^ (s + 3) * db := by
    rw [hbU, ← hj_eq]; simpa only [Nat.cast_ofNat] using hdb
  by_cases hrs : r ≤ s
  · have hstep : ∀ x : W 2 k, (2 : W 2 k) ^ (r + 2) ∣ (x - 1) →
        ((∃ z : W 2 k, (w : W 2 k) * x = 1 + (2 : W 2 k) ^ (r + 1) * z ∧ res z ∈ wp k) ↔
         (∃ z₀ : W 2 k, (w : W 2 k) = 1 + (2 : W 2 k) ^ (r + 1) * z₀ ∧ res z₀ ∈ wp k)) := by
      intro x ⟨e, he⟩
      have hx : x = 1 + (2 : W 2 k) ^ (r + 2) * e := by linear_combination he
      constructor
      · rintro ⟨z, hz, hz_wp⟩
        refine ⟨z - (2 : W 2 k) * ((w : W 2 k) * e), ?_, ?_⟩
        · rw [hx, pow_succ (2 : W 2 k) (r + 1)] at hz
          linear_combination hz
        · rw [map_sub, map_mul, res_two, zero_mul, sub_zero]; exact hz_wp
      · rintro ⟨z₀, hz₀, hz₀_wp⟩
        refine ⟨z₀ + (2 : W 2 k) * ((w : W 2 k) * e), ?_, ?_⟩
        · rw [hx, pow_succ (2 : W 2 k) (r + 1)]
          linear_combination hz₀
        · rw [map_add, map_mul, res_two, zero_mul, add_zero]; exact hz₀_wp
    have ha_dvd : (2 : W 2 k) ^ (r + 2) ∣ ((aU : W 2 k) ^ j - 1) := by
      rw [ha_eq]
      have : 1 + (2 : W 2 k) ^ (s + 2) * WittVector.teichmuller 2 α +
          (2 : W 2 k) ^ (s + 3) * da - 1 =
          (2 : W 2 k) ^ (s + 2) * WittVector.teichmuller 2 α + (2 : W 2 k) ^ (s + 3) * da := by ring
      rw [this]
      exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
        (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
    have hb_dvd : (2 : W 2 k) ^ (r + 2) ∣ ((bU : W 2 k) ^ j - 1) := by
      rw [hb_eq]
      have : 1 + (2 : W 2 k) ^ (s + 2) * WittVector.teichmuller 2 β +
          (2 : W 2 k) ^ (s + 3) * db - 1 =
          (2 : W 2 k) ^ (s + 2) * WittVector.teichmuller 2 β + (2 : W 2 k) ^ (s + 3) * db := by ring
      rw [this]
      exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
        (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
    rw [hstep _ ha_dvd, hstep _ hb_dvd]
  · by_cases hrs1 : r = s + 1
    · rw [hrs1, show s + 1 + 1 = s + 2 by omega]
      have hstep : ∀ (γ : k) (dγ : W 2 k) (x : W 2 k),
          γ ∈ wp k →
          x = 1 + (2 : W 2 k) ^ (s + 2) * WittVector.teichmuller 2 γ + (2 : W 2 k) ^ (s + 3) * dγ →
          ((∃ z : W 2 k, (w : W 2 k) * x = 1 + (2 : W 2 k) ^ (s + 2) * z ∧ res z ∈ wp k) ↔
           (∃ c : W 2 k, (w : W 2 k) = 1 + (2 : W 2 k) ^ (s + 2) * c ∧ res c ∈ wp k)) := by
        intro γ dγ x hγ_wp hx
        have hwp_add_iff : ∀ u : k, u + γ ∈ wp k ↔ u ∈ wp k := by
          intro u
          constructor
          · intro hu
            have := wp_add (p := 2) rfl hu hγ_wp
            rwa [add_assoc, char2_add_self (p := 2) rfl γ, add_zero] at this
          · intro hu
            exact wp_add (p := 2) rfl hu hγ_wp
        constructor
        · rintro ⟨z, hz, hz_wp⟩
          have hwdvd : (2 : W 2 k) ^ (s + 2) ∣ ((w : W 2 k) - 1) := by
            have hx1 : (2 : W 2 k) ^ (s + 2) ∣ (x - 1) := by
              rw [hx]
              have : 1 + (2 : W 2 k) ^ (s + 2) * WittVector.teichmuller 2 γ +
                  (2 : W 2 k) ^ (s + 3) * dγ - 1 =
                  (2 : W 2 k) ^ (s + 2) * (WittVector.teichmuller 2 γ + (2 : W 2 k) * dγ) := by
                rw [pow_succ]; ring
              rw [this]; exact dvd_mul_right _ _
            have hrew : (w : W 2 k) - 1 = ((w : W 2 k) * x - 1) - (w : W 2 k) * (x - 1) := by ring
            rw [hrew, hz, add_sub_cancel_left]
            exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right hx1 _)
          obtain ⟨c, hc⟩ := hwdvd
          have hw_eq : (w : W 2 k) = 1 + (2 : W 2 k) ^ (s + 2) * c := by linear_combination hc
          have hzeq : z = c + WittVector.teichmuller 2 γ +
              (2 : W 2 k) * (dγ + (2 : W 2 k) ^ (s + 1) * c * WittVector.teichmuller 2 γ +
                (2 : W 2 k) ^ (s + 2) * c * dγ) := by
            apply mul_left_cancel₀ (pow_ne_zero (s + 2) two_ne_zero_W)
            have h1 : (2 : W 2 k) ^ (s + 2) * (2 : W 2 k) ^ (s + 2) =
                (2 : W 2 k) ^ (s + 2) * ((2 : W 2 k) * (2 : W 2 k) ^ (s + 1)) := by
              rw [pow_succ' (2 : W 2 k) (s + 1)]
            have h2 : (2 : W 2 k) ^ (s + 2) * (2 : W 2 k) ^ (s + 3) =
                (2 : W 2 k) ^ (s + 2) * ((2 : W 2 k) * (2 : W 2 k) ^ (s + 2)) := by
              rw [pow_succ' (2 : W 2 k) (s + 2)]
            rw [hw_eq, hx] at hz
            linear_combination -hz + c * WittVector.teichmuller 2 γ * h1 + c * dγ * h2
              + dγ * (pow_succ (2 : W 2 k) (s + 2))
          refine ⟨c, hw_eq, ?_⟩
          rw [hzeq, map_add, map_add, res_teich, map_mul, res_two, zero_mul, add_zero] at hz_wp
          exact (hwp_add_iff (res c)).mp hz_wp
        · rintro ⟨c, hw_eq, hc_wp⟩
          refine ⟨c + WittVector.teichmuller 2 γ +
              (2 : W 2 k) * (dγ + (2 : W 2 k) ^ (s + 1) * c * WittVector.teichmuller 2 γ +
                (2 : W 2 k) ^ (s + 2) * c * dγ), ?_, ?_⟩
          · rw [hw_eq, hx]
            have h1 : (2 : W 2 k) ^ (s + 2) * (2 : W 2 k) ^ (s + 2) =
                (2 : W 2 k) ^ (s + 2) * ((2 : W 2 k) * (2 : W 2 k) ^ (s + 1)) := by
              rw [pow_succ' (2 : W 2 k) (s + 1)]
            have h2 : (2 : W 2 k) ^ (s + 2) * (2 : W 2 k) ^ (s + 3) =
                (2 : W 2 k) ^ (s + 2) * ((2 : W 2 k) * (2 : W 2 k) ^ (s + 2)) := by
              rw [pow_succ' (2 : W 2 k) (s + 2)]
            linear_combination c * WittVector.teichmuller 2 γ * h1 + c * dγ * h2
              + dγ * (pow_succ (2 : W 2 k) (s + 2))
          · rw [map_add, map_add, res_teich, map_mul, res_two, zero_mul, add_zero]
            exact (hwp_add_iff (res c)).mpr hc_wp
      rw [hstep α da _ hα_wp ha_eq, hstep β db _ hβ_wp hb_eq]
    · have hsr : s + 3 ≤ r + 1 := by omega
      have hnot : ∀ (s' r' : ℕ) (γ : k) (dγ x : W 2 k),
          s' + 3 ≤ r' + 1 → (∀ t : ℕ, (t : k) ≠ γ) →
          x = 1 + (2 : W 2 k) ^ (s' + 2) * WittVector.teichmuller 2 γ +
              (2 : W 2 k) ^ (s' + 3) * dγ →
          ¬ ∃ z : W 2 k, (w : W 2 k) * x = 1 + (2 : W 2 k) ^ (r' + 1) * z ∧ res z ∈ wp k := by
        intro s' r' γ dγ x hsr' hγ hx ⟨z, hz, _⟩
        have hdvd3 : (2 : W 2 k) ^ (s' + 3) ∣ ((w : W 2 k) * x - 1) := by
          rw [hz, add_sub_cancel_left]
          exact dvd_mul_of_dvd_left (pow_dvd_pow _ hsr') z
        have hx1 : (2 : W 2 k) ^ (s' + 2) ∣ (x - 1) := by
          rw [hx]
          have : 1 + (2 : W 2 k) ^ (s' + 2) * WittVector.teichmuller 2 γ +
              (2 : W 2 k) ^ (s' + 3) * dγ - 1 =
              (2 : W 2 k) ^ (s' + 2) * (WittVector.teichmuller 2 γ + (2 : W 2 k) * dγ) := by
            rw [pow_succ (2 : W 2 k) (s' + 2)]; ring
          rw [this]; exact dvd_mul_right _ _
        have hwdvd : (2 : W 2 k) ^ (s' + 2) ∣ ((w : W 2 k) - 1) := by
          have hrew : (w : W 2 k) - 1 = ((w : W 2 k) * x - 1) - (w : W 2 k) * (x - 1) := by ring
          rw [hrew]
          exact dvd_sub (dvd_trans (pow_dvd_pow _ (Nat.le_succ _)) hdvd3)
            (dvd_mul_of_dvd_right hx1 _)
        obtain ⟨c, hc⟩ := hwdvd
        have hwsub_zp : (w : W 2 k) - 1 ∈ Set.range (zpHom 2 k) := by
          obtain ⟨y, hy⟩ := intCast_mem_range_zpHom (p := 2) (k := k) w
          exact ⟨y - 1, by rw [map_sub, map_one, hy]⟩
        obtain ⟨m₀, hm₀⟩ := res_div_pow_p_of_mem_range_zpHom hwsub_zp hc
        have hw_eq : (w : W 2 k) = 1 + (2 : W 2 k) ^ (s' + 2) * c := by linear_combination hc
        have hwx : (w : W 2 k) * x - 1 =
            (2 : W 2 k) ^ (s' + 2) * (c + WittVector.teichmuller 2 γ) +
            (2 : W 2 k) ^ (s' + 3) * (dγ + (2 : W 2 k) ^ (s' + 1) * c * WittVector.teichmuller 2 γ +
              (2 : W 2 k) ^ (s' + 2) * c * dγ) := by
          rw [hw_eq, hx]
          have h1 : (2 : W 2 k) ^ (s' + 2) * (2 : W 2 k) ^ (s' + 2) =
              (2 : W 2 k) ^ (s' + 3) * (2 : W 2 k) ^ (s' + 1) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          have h2 : (2 : W 2 k) ^ (s' + 2) * (2 : W 2 k) ^ (s' + 3) =
              (2 : W 2 k) ^ (s' + 3) * (2 : W 2 k) ^ (s' + 2) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          calc
            (1 + (2 : W 2 k) ^ (s' + 2) * c) *
                (1 + (2 : W 2 k) ^ (s' + 2) * WittVector.teichmuller 2 γ +
                  (2 : W 2 k) ^ (s' + 3) * dγ) - 1
              = (2 : W 2 k) ^ (s' + 2) * (c + WittVector.teichmuller 2 γ) +
                (2 : W 2 k) ^ (s' + 3) * dγ +
                ((2 : W 2 k) ^ (s' + 2) * (2 : W 2 k) ^ (s' + 2)) *
                  (c * WittVector.teichmuller 2 γ) +
                ((2 : W 2 k) ^ (s' + 2) * (2 : W 2 k) ^ (s' + 3)) * (c * dγ) := by ring
            _ = (2 : W 2 k) ^ (s' + 2) * (c + WittVector.teichmuller 2 γ) +
                (2 : W 2 k) ^ (s' + 3) * (dγ + (2 : W 2 k) ^ (s' + 1) * c *
                  WittVector.teichmuller 2 γ + (2 : W 2 k) ^ (s' + 2) * c * dγ) := by
                rw [h1, h2]; ring
        rw [hwx] at hdvd3
        have hcdvd : (2 : W 2 k) ^ (s' + 3) ∣
            (2 : W 2 k) ^ (s' + 2) * (c + WittVector.teichmuller 2 γ) :=
          (dvd_add_left (dvd_mul_right _ _)).mp hdvd3
        obtain ⟨e, he⟩ := hcdvd
        rw [pow_succ (2 : W 2 k) (s' + 2), mul_assoc] at he
        have h2dvd : (2 : W 2 k) ∣ (c + WittVector.teichmuller 2 γ) :=
          ⟨e, mul_left_cancel₀ (pow_ne_zero (s' + 2) two_ne_zero_W) he⟩
        have hres0 :=
          (p_dvd_iff_res_eq_zero (p := 2) _).mp (by simpa only [Nat.cast_ofNat] using h2dvd)
        rw [map_add, res_teich, ← hm₀] at hres0
        have hγeq : (m₀ : k) = γ := by
          have := eq_neg_of_add_eq_zero_left hres0
          rw [char2_neg_eq (p := 2) rfl] at this
          exact this
        exact hγ m₀ hγeq
      exact ⟨fun h => absurd h (hnot s r α da _ hsr hα ha_eq),
             fun h => absurd h (hnot s r β db _ hsr hβ hb_eq)⟩

lemma extract_res_z_two_four (hp2 : p = 2) {γ : k} {N : ℕ}
    {y v₁ v₂ z : K p k}
    (hv₁ : v₁ ∈ Set.range (toK : W p k →+* K p k))
    (hv₂ : v₂ ∈ Set.range (toK : W p k →+* K p k))
    (hy1 : y = (p : K p k) ^ N * toK (1 + (p : W p k) ^ 2 * WittVector.teichmuller p γ) * v₁)
    (hy2 : (p : K p k) ^ N * toK (1 + (p : W p k) ^ 2 * WittVector.teichmuller p γ) = y * v₂)
    (hpow : ∃ t : K p k, t ^ 4 = y)
    (hz : z ∈ Set.range (toK : W p k →+* K p k))
    (heq : (4 : K p k) * y * z =
      (p : K p k) ^ N * toK (1 + (p : W p k) ^ 2 * WittVector.teichmuller p γ) - y) :
    ∃ zW : W p k, z = toK zW ∧ res zW = γ := by
  subst hp2
  let aU : (W 2 k)ˣ :=
    ((isUnit_iff_res_ne_zero (1 + (2 : W 2 k) ^ 2 * WittVector.teichmuller 2 γ)).mpr
      (by rw [res_one_add_four_mul]; exact one_ne_zero)).unit
  obtain ⟨u_y, v, rfl, hv⟩ :=
    extract_unit_pow (a := aU) (by norm_num : 0 < 4) hv₁ hv₂ hy1 hy2 hpow
  obtain ⟨zW, rfl⟩ := hz
  refine ⟨zW, rfl, ?_⟩
  have hW : (4 : W 2 k) * (u_y : W 2 k) * zW = (aU : W 2 k) - (u_y : W 2 k) := by
    apply toK_injective
    apply mul_left_cancel₀ (pow_ne_zero N (p_ne_zero_K (p := 2) (k := k)))
    simp only [map_mul, map_sub, map_ofNat]
    calc
      (2 : K 2 k) ^ N * ((4 : K 2 k) * toK (u_y : W 2 k) * toK zW)
        = (4 : K 2 k) * ((2 : K 2 k) ^ N * toK (u_y : W 2 k)) * toK zW := by ring
      _ = (2 : K 2 k) ^ N * toK (aU : W 2 k) - (2 : K 2 k) ^ N * toK (u_y : W 2 k) := heq
      _ = (2 : K 2 k) ^ N * (toK (aU : W 2 k) - toK (u_y : W 2 k)) := by ring
  have hres_uy : res (u_y : W 2 k) = 1 := by
    have := congrArg res hW
    have h4 : res (4 : W 2 k) = 0 := by
      have : (4 : W 2 k) = (2 : W 2 k) ^ 2 := by norm_num
      rw [this, map_pow, res_two, zero_pow (by norm_num)]
    rw [map_mul, map_mul, h4, zero_mul, zero_mul, map_sub,
      show res (aU : W 2 k) = 1 from res_one_add_four_mul _] at this
    exact (sub_eq_zero.mp this.symm).symm
  obtain ⟨c, hc, _⟩ :=
    (is_two_pow_iter_iff (p := 2) (k := k) rfl (by norm_num : 1 ≤ 2) hres_uy).mp
      ⟨v, by simpa using hv⟩
  have hW2 : (2 : W 2 k) ^ 2 * ((u_y : W 2 k) * zW) =
      (2 : W 2 k) ^ 2 * (WittVector.teichmuller 2 γ - (2 : W 2 k) * c) := by
    calc
      (2 : W 2 k) ^ 2 * ((u_y : W 2 k) * zW) = (4 : W 2 k) * (u_y : W 2 k) * zW := by ring
      _ = (aU : W 2 k) - (u_y : W 2 k) := hW
      _ = (1 + (2 : W 2 k) ^ 2 * WittVector.teichmuller 2 γ) - (1 + (2 : W 2 k) ^ 3 * c) := by
        rw [hc]; simp only [Nat.cast_ofNat]; rfl
      _ = (2 : W 2 k) ^ 2 * (WittVector.teichmuller 2 γ - (2 : W 2 k) * c) := by ring
  have hcancel := mul_left_cancel₀ (pow_ne_zero 2 two_ne_zero_W) hW2
  have hrc := congrArg res hcancel
  rw [map_mul, hres_uy, one_mul, map_sub, res_teich, map_mul, res_two, zero_mul, sub_zero] at hrc
  exact hrc

/-- Subcase 2b-alg separator using an integer polynomial `m` with `m(α) = 0 ≠ m(β)`. -/
lemma not_qe_two_alg_sep (hp2 : p = 2) {α β : k} (m : ℤ[X])
    (hα_wp : α ∈ wp k) (hβ_wp : β ∈ wp k)
    (hα : ∀ n : ℕ, (n : k) ≠ α) (hβ : ∀ n : ℕ, (n : k) ≠ β)
    (hmα : m.eval₂ (Int.castRingHom k) α = 0)
    (hmβ : m.eval₂ (Int.castRingHom k) β ≠ 0) :
    ¬ EliminatesQuantifiers (K p k) := by
  subst hp2
  let aU : (W 2 k)ˣ :=
    ((isUnit_iff_res_ne_zero (1 + (2 : W 2 k) ^ 2 * WittVector.teichmuller 2 α)).mpr
      (by rw [res_one_add_four_mul]; exact one_ne_zero)).unit
  let bU : (W 2 k)ˣ :=
    ((isUnit_iff_res_ne_zero (1 + (2 : W 2 k) ^ 2 * WittVector.teichmuller 2 β)).mpr
      (by rw [res_one_add_four_mul]; exact one_ne_zero)).unit
  let φ : macintyreLanguage.Formula (Fin 1) := sepScaleFormula 2 4 4 (fPolyDivP 2 m)
  refine not_elim_quantifiers_of_sep (a := aU) (b := bU) (by norm_num : 0 < 4)
    (hpow_two_of_wp_not_prime rfl hα_wp hβ_wp hα hβ aU bU rfl rfl) φ ?_
  intro N hN
  have hT : φ.Realize ![(2 : K 2 k) ^ N * toK (aU : W 2 k)] := by
    rw [realize_sepScaleFormula]
    obtain ⟨q, rfl⟩ := hN
    refine ⟨(2 : K 2 k) ^ (4 * q), toK ((aU⁻¹ : (W 2 k)ˣ) : W 2 k), toK (aU : W 2 k),
      toK (WittVector.teichmuller 2 α), ⟨_, rfl⟩, ⟨_, rfl⟩, ?_, ?_, ?_, ⟨_, rfl⟩, ?_, ?_⟩
    · rw [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
    · rfl
    · exact ⟨(2 : K 2 k) ^ q, by rw [← pow_mul, mul_comm]⟩
    · simp only [aU, IsUnit.unit_spec, map_add, map_one, map_mul, map_pow, map_ofNat]
      ring
    · rw [realize_fPolyDivP, fPolyDivP_iff_eval_res, res_teich]
      exact hmα
  have hF : ¬ φ.Realize ![(2 : K 2 k) ^ N * toK (bU : W 2 k)] := by
    rw [realize_sepScaleFormula]
    rintro ⟨y, v₁, v₂, z, hv₁, hv₂, hy1, hy2, hpowy, hz, heq, hextra⟩
    obtain ⟨zW, rfl, hrz⟩ := extract_res_z_two_four rfl hv₁ hv₂ hy1 hy2 hpowy hz heq
    rw [realize_fPolyDivP, fPolyDivP_iff_eval_res, hrz] at hextra
    exact hmβ hextra
  exact ⟨fun _ => hF, fun _ => hT⟩

/-- Subcase 2b-F8: `p = 2`, `∀ x : k, x = 0 ∨ x^7 = 1`, and `∃ γ : k, γ^3 + γ + 1 = 0`. -/
lemma not_qe_two_F8 (hp2 : p = 2) (hpow7 : ∀ x : k, x = 0 ∨ x ^ 7 = 1)
    {γ : k} (hγ : γ ^ 3 + γ + 1 = 0) :
    ¬ EliminatesQuantifiers (K p k) := by
  subst hp2
  have h2k : (2 : k) = 0 := char2_two_eq_zero rfl
  have hγ0 : γ ≠ 0 := by
    intro h0; rw [h0] at hγ; norm_num at hγ
  have hγ1 : γ ≠ 1 := by
    intro h1
    rw [h1] at hγ
    have : (1 : k) = 0 := by linear_combination hγ - h2k
    exact one_ne_zero this
  have hγ7 : γ ^ 7 = 1 := (hpow7 γ).resolve_left hγ0
  set δ : k := γ + 1
  have hδ_eq : δ = γ ^ 3 := by
    have : γ ^ 3 + (γ + 1) = 0 := by linear_combination hγ
    have hneg := eq_neg_of_add_eq_zero_left this
    rw [char2_neg_eq (p := 2) rfl] at hneg
    exact hneg.symm
  have hδ0 : δ ≠ 0 := by rw [hδ_eq]; exact pow_ne_zero 3 hγ0
  have hδ_not_root : δ ^ 3 + δ + 1 ≠ 0 := by
    intro h0
    have hcalc : δ ^ 3 + δ + 1 = γ ^ 2 + γ := by
      simp only [δ]
      linear_combination hγ + (γ ^ 2 + γ + 1) * h2k
    rw [hcalc] at h0
    have hfac : γ * (γ + 1) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp hfac with hg0 | hg1
    · exact hγ0 hg0
    · exact hγ1 (by
        have := eq_neg_of_add_eq_zero_left hg1
        rwa [char2_neg_eq (p := 2) rfl] at this)
  have hγ_ord : ∀ t : ℕ, γ ^ t = 1 ↔ 7 ∣ t := by
    intro t
    constructor
    · intro ht
      by_contra hndvd
      have hcop : Nat.Coprime 7 t := (by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr hndvd
      have hbez : (1 : ℤ) = (7 : ℤ) * Nat.gcdA 7 t + (t : ℤ) * Nat.gcdB 7 t := by
        have := Nat.gcd_eq_gcd_ab 7 t
        rw [hcop.gcd_eq_one] at this
        simpa using this
      have h1 : γ = 1 := by
        calc
          γ = γ ^ (1 : ℤ) := (zpow_one γ).symm
          _ = γ ^ ((7 : ℤ) * Nat.gcdA 7 t + (t : ℤ) * Nat.gcdB 7 t) := by rw [← hbez]
          _ = (γ ^ (7 : ℤ)) ^ Nat.gcdA 7 t * (γ ^ (t : ℤ)) ^ Nat.gcdB 7 t := by
              rw [zpow_add₀ hγ0, zpow_mul, zpow_mul]
          _ = 1 := by rw [zpow_ofNat, zpow_natCast, hγ7, ht, one_zpow, one_zpow, mul_one]
      exact hγ1 h1
    · rintro ⟨q, rfl⟩
      rw [pow_mul, hγ7, one_pow]
  let aU : (W 2 k)ˣ :=
    ((isUnit_iff_res_ne_zero (WittVector.teichmuller 2 γ)).mpr (by rw [res_teich]; exact hγ0)).unit
  let bU : (W 2 k)ˣ :=
    ((isUnit_iff_res_ne_zero (WittVector.teichmuller 2 δ)).mpr (by rw [res_teich]; exact hδ0)).unit
  have hpow : ∀ (w : ℤ), ¬ (2 : ℤ) ∣ w → ∀ (j n : ℕ), 0 < n →
      ((∃ v : W 2 k, v ^ n = (w : W 2 k) * (aU : W 2 k) ^ j) ↔
       (∃ v : W 2 k, v ^ n = (w : W 2 k) * (bU : W 2 k) ^ j)) := by
    intro w hw j n hn
    have hwu : IsUnit (w : W 2 k) := (isUnit_iff_res_ne_zero _).mpr fun h0 =>
      hw ((CharP.intCast_eq_zero_iff k 2 w).mp (by simpa using h0))
    set r := n.factorization 2
    set m := n / 2 ^ r
    have hn_eq : 2 ^ r * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)
    have hpr_pos : 0 < 2 ^ r := pow_pos (by norm_num) r
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hn_eq; omega
    have hm_ndvd : ¬ 2 ∣ m := by
      intro hpm
      have hle : r + 1 ≤ n.factorization 2 :=
        ((Nat.prime_two).pow_dvd_iff_le_factorization (Nat.ne_of_gt hn)).mp
          (by rw [pow_succ, ← hn_eq]; exact mul_dvd_mul_left _ hpm)
      omega
    have hcop : Nat.Coprime (2 ^ r) m :=
      ((Nat.prime_two).coprime_iff_not_dvd.mpr hm_ndvd).pow_left r
    have hua : IsUnit ((w : W 2 k) * (aU : W 2 k) ^ j) := hwu.mul (aU.isUnit.pow j)
    have hub : IsUnit ((w : W 2 k) * (bU : W 2 k) ^ j) := hwu.mul (bU.isUnit.pow j)
    rw [← hn_eq, exists_pow_mul_of_coprime_pos hpr_pos hm_pos hcop hua,
      exists_pow_mul_of_coprime_pos hpr_pos hm_pos hcop hub]
    have h2r_iff : (∃ v : W 2 k, v ^ (2 ^ r) = (w : W 2 k) * (aU : W 2 k) ^ j) ↔
        (∃ v : W 2 k, v ^ (2 ^ r) = (w : W 2 k) * (bU : W 2 k) ^ j) := by
      have hteich_cancel : ∀ (c : k), c ≠ 0 →
          ((∃ v : W 2 k, v ^ (2 ^ r) = (w : W 2 k) * (WittVector.teichmuller 2 c) ^ j) ↔
           (∃ v : W 2 k, v ^ (2 ^ r) = (w : W 2 k))) := by
        intro c hc0
        obtain ⟨c₀, hc₀⟩ := exists_pth_root_iter_k (p := 2) (c ^ j) r
        have htc_pow : (WittVector.teichmuller 2 c₀) ^ (2 ^ r) =
            (WittVector.teichmuller 2 c) ^ j := by
          rw [← map_pow, ← map_pow, hc₀]
        have htc_u : IsUnit (WittVector.teichmuller 2 c₀) :=
          (isUnit_iff_res_ne_zero _).mpr fun h0 => by
            have : c ^ j = 0 := by
              rw [← hc₀, ← res_teich (p := 2) c₀, h0, zero_pow (Nat.ne_of_gt hpr_pos)]
            exact pow_ne_zero j hc0 this
        rw [← htc_pow]
        constructor
        · rintro ⟨v, hv⟩
          refine ⟨v * ((htc_u.unit⁻¹ : (W 2 k)ˣ) : W 2 k), ?_⟩
          rw [mul_pow, hv]
          calc
            (w : W 2 k) * WittVector.teichmuller 2 c₀ ^ 2 ^ r *
                (((htc_u.unit⁻¹ : (W 2 k)ˣ) : W 2 k)) ^ 2 ^ r
              = (w : W 2 k) * (WittVector.teichmuller 2 c₀ *
                  ((htc_u.unit⁻¹ : (W 2 k)ˣ) : W 2 k)) ^ 2 ^ r := by rw [mul_pow]; ring
            _ = (w : W 2 k) := by rw [isUnit_mul_inv htc_u, one_pow, mul_one]
        · rintro ⟨v, hv⟩
          exact ⟨v * WittVector.teichmuller 2 c₀, by rw [mul_pow, hv]⟩
      simp only [aU, bU, IsUnit.unit_spec]
      rw [hteich_cancel γ hγ0, hteich_cancel δ hδ0]
    refine and_congr h2r_iff ?_
    rw [exists_root_coprime_iff hm_ndvd hua, exists_root_coprime_iff hm_ndvd hub]
    have hres_w : res (w : W 2 k) = 1 := res_odd_int hw
    have hresa : res ((w : W 2 k) * (aU : W 2 k) ^ j) = γ ^ j := by
      rw [map_mul, map_pow, hres_w, one_mul]
      exact congrArg (· ^ j) (res_teich (p := 2) γ)
    have hresb : res ((w : W 2 k) * (bU : W 2 k) ^ j) = γ ^ (3 * j) := by
      rw [map_mul, map_pow, hres_w, one_mul,
        show res (bU : W 2 k) = δ from res_teich (p := 2) δ, hδ_eq, ← pow_mul]
    rw [hresa, hresb]
    have hpow_m : ∀ t : ℕ, (∃ c : k, c ^ m = γ ^ t) ↔ (7 ∣ t ∨ ¬ 7 ∣ m) := by
      intro t
      constructor
      · rintro ⟨c, hc⟩
        by_cases h7m : 7 ∣ m
        · left
          obtain ⟨q, hq⟩ := h7m
          have hc0 : c ≠ 0 := fun h0 =>
            pow_ne_zero t hγ0 (by rw [← hc, h0, zero_pow (Nat.ne_of_gt hm_pos)])
          have hc7 : c ^ 7 = 1 := (hpow7 c).resolve_left hc0
          have h1 : γ ^ t = 1 := by rw [← hc, hq, pow_mul, hc7, one_pow]
          exact (hγ_ord t).mp h1
        · exact Or.inr h7m
      · rintro (h7t | h7m)
        · exact ⟨1, by rw [one_pow, (hγ_ord t).mpr h7t]⟩
        · have hcop7 : Nat.Coprime 7 m := (by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h7m
          have hbez : (1 : ℤ) = (7 : ℤ) * Nat.gcdA 7 m + (m : ℤ) * Nat.gcdB 7 m := by
            have := Nat.gcd_eq_gcd_ab 7 m
            rw [hcop7.gcd_eq_one] at this
            simpa using this
          let q : ℕ := (Nat.gcdB 7 m % 7).toNat
          have hmq : ∃ l : ℤ, (m : ℤ) * (q : ℤ) = 1 + 7 * l := by
            have hmod : (q : ℤ) = Nat.gcdB 7 m % 7 :=
              Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
            refine ⟨(m : ℤ) * (-(Nat.gcdB 7 m / 7)) - Nat.gcdA 7 m, ?_⟩
            have hdiv : Nat.gcdB 7 m = 7 * (Nat.gcdB 7 m / 7) + Nat.gcdB 7 m % 7 := by omega
            linear_combination -hbez - (m : ℤ) * hdiv + (m : ℤ) * hmod
          obtain ⟨l, hl⟩ := hmq
          refine ⟨γ ^ (t * q), ?_⟩
          rw [← pow_mul]
          have h1 : γ ^ (t * q * m) = γ ^ ((t : ℤ) * ((m : ℤ) * (q : ℤ))) := by
            rw [← zpow_natCast]; congr 1; push_cast; ring
          rw [h1, hl, mul_add, mul_one, zpow_add₀ hγ0, zpow_natCast]
          have h7l : γ ^ ((t : ℤ) * (7 * l)) = 1 := by
            have : (t : ℤ) * (7 * l) = (7 : ℤ) * ((t : ℤ) * l) := by ring
            rw [this, zpow_mul, zpow_ofNat, hγ7, one_zpow]
          rw [h7l, mul_one]
    rw [hpow_m j, hpow_m (3 * j)]
    have h7_3 : 7 ∣ 3 * j ↔ 7 ∣ j := by
      constructor
      · intro h
        exact ((by decide : Nat.Prime 7).dvd_mul.mp h).resolve_left (by decide)
      · exact fun h => dvd_mul_of_dvd_right h 3
    rw [h7_3]
  -- Separating formula for `𝔽_8`: `M = 7`, `y * z = u`, `2 * w = z^3 + z + 1`
  let mF8 : ℤ[X] := Polynomial.X ^ 3 + Polynomial.X + 1
  let φ : macintyreLanguage.Formula (Fin 1) :=
    let u : macintyreLanguage.Term (Fin 1 ⊕ Fin 4) := Term.var (Sum.inl 0)
    let y : macintyreLanguage.Term (Fin 1 ⊕ Fin 4) := Term.var (Sum.inr 0)
    let v₁ : macintyreLanguage.Term (Fin 1 ⊕ Fin 4) := Term.var (Sum.inr 1)
    let v₂ : macintyreLanguage.Term (Fin 1 ⊕ Fin 4) := Term.var (Sum.inr 2)
    let z : macintyreLanguage.Term (Fin 1 ⊕ Fin 4) := Term.var (Sum.inr 3)
    (fInW 2 v₁ ⊓ fInW 2 v₂ ⊓ y.bdEqual (tMul u v₁) ⊓ u.bdEqual (tMul y v₂) ⊓
      fPow 7 y ⊓ fInW 2 z ⊓ (tMul y z).bdEqual u ⊓ fPolyDivP 2 mF8).ex.ex.ex.ex
  have hreal : ∀ u0 : K 2 k, φ.Realize ![u0] ↔
      ∃ (y v₁ v₂ z : K 2 k),
        v₁ ∈ Set.range (toK : W 2 k →+* K 2 k) ∧
        v₂ ∈ Set.range (toK : W 2 k →+* K 2 k) ∧
        y = u0 * v₁ ∧ u0 = y * v₂ ∧
        (∃ t : K 2 k, t ^ 7 = y) ∧
        z ∈ Set.range (toK : W 2 k →+* K 2 k) ∧
        y * z = u0 ∧
        (∃ w : K 2 k, w ∈ Set.range (toK : W 2 k →+* K 2 k) ∧
          (2 : K 2 k) * w = mF8.eval₂ (Int.castRingHom (K 2 k)) z) := by
    intro u0
    simp only [φ, Formula.Realize, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_bdEqual, realize_fInW, realize_fPow, realize_tMul, Term.realize_var]
    constructor
    · rintro ⟨y, v₁, v₂, z, h⟩
      have hsnoc : ∀ (xs0 : Fin 0 → K 2 k),
          Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs0 y) v₁) v₂) z = ![y, v₁, v₂, z] := by
        intro xs0; ext i; fin_cases i <;> rfl
      rw [hsnoc, realize_fPolyDivP] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨hv₁, hv₂⟩, hy1⟩, hy2⟩, hpow⟩, hz⟩, heq⟩, hextra⟩
      exact ⟨y, v₁, v₂, z, hv₁, hv₂, hy1, hy2, hpow, hz, heq, hextra⟩
    · rintro ⟨y, v₁, v₂, z, hv₁, hv₂, hy1, hy2, hpow, hz, heq, hextra⟩
      refine ⟨y, v₁, v₂, z, ?_⟩
      have hsnoc : ∀ (xs0 : Fin 0 → K 2 k),
          Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs0 y) v₁) v₂) z = ![y, v₁, v₂, z] := by
        intro xs0; ext i; fin_cases i <;> rfl
      rw [hsnoc, realize_fPolyDivP]
      exact ⟨⟨⟨⟨⟨⟨⟨hv₁, hv₂⟩, hy1⟩, hy2⟩, hpow⟩, hz⟩, heq⟩, hextra⟩
  refine not_elim_quantifiers_of_sep (a := aU) (b := bU) (by norm_num : 0 < 7) hpow φ ?_
  intro N hN
  have hT : φ.Realize ![(2 : K 2 k) ^ N * toK (aU : W 2 k)] := by
    rw [hreal]
    obtain ⟨q, rfl⟩ := hN
    refine ⟨(2 : K 2 k) ^ (7 * q), toK ((aU⁻¹ : (W 2 k)ˣ) : W 2 k), toK (aU : W 2 k),
      toK (aU : W 2 k), ⟨_, rfl⟩, ⟨_, rfl⟩, ?_, ?_, ?_, ⟨_, rfl⟩, rfl, ?_⟩
    · rw [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
    · rfl
    · exact ⟨(2 : K 2 k) ^ q, by rw [← pow_mul, mul_comm]⟩
    · change ∃ w : K 2 k, w ∈ Set.range (toK : W 2 k →+* K 2 k) ∧
        ((2 : ℕ) : K 2 k) * w = mF8.eval₂ (Int.castRingHom (K 2 k)) (toK (aU : W 2 k))
      rw [fPolyDivP_iff_eval_res]
      simp only [mF8, aU, IsUnit.unit_spec, res_teich, Polynomial.eval₂_add, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_one]
      exact hγ
  have hF : ¬ φ.Realize ![(2 : K 2 k) ^ N * toK (bU : W 2 k)] := by
    rw [hreal]
    rintro ⟨y, v₁, v₂, z, hv₁, hv₂, hy1, hy2, hpowy, hz, heq, hextra⟩
    obtain ⟨u_y, v, rfl, hv⟩ :=
      extract_unit_pow (a := bU) (by norm_num : 0 < 7) hv₁ hv₂ hy1 hy2 hpowy
    obtain ⟨zW, rfl⟩ := hz
    have hW : (u_y : W 2 k) * zW = (bU : W 2 k) := by
      apply toK_injective
      apply mul_left_cancel₀ (pow_ne_zero N (p_ne_zero_K (p := 2) (k := k)))
      simpa [map_mul, mul_assoc] using heq
    have hrv0 : res v ≠ 0 := fun h0 =>
      (isUnit_iff_res_ne_zero _).mp u_y.isUnit (by rw [← hv, map_pow, h0, zero_pow (by norm_num)])
    have hres_uy : res (u_y : W 2 k) = 1 := by
      rw [← hv, map_pow]
      exact (hpow7 (res v)).resolve_left hrv0
    have hrz : res zW = δ := by
      have := congrArg res hW
      rw [map_mul, hres_uy, one_mul] at this
      simpa [bU, res_teich] using this
    change ∃ w : K 2 k, w ∈ Set.range (toK : W 2 k →+* K 2 k) ∧
      ((2 : ℕ) : K 2 k) * w = mF8.eval₂ (Int.castRingHom (K 2 k)) (toK zW) at hextra
    rw [fPolyDivP_iff_eval_res, hrz] at hextra
    simp only [mF8, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_one] at hextra
    exact hδ_not_root hextra
  exact ⟨fun _ => hF, fun _ => hT⟩

/-- Subcase 2b-trans: `p = 2`, `1 ∉ wp k`, `∀ x, x ∈ wp k ∨ 1 + x ∈ wp k`, every `x ∈ k \ 𝔽_2`
is transcendental over `𝔽_2`. -/
lemma not_qe_two_trans (hp2 : p = 2) (hbig : ∃ x : k, ∀ n : ℕ, (n : k) ≠ x)
    (h1 : (1 : k) ∉ wp k) (hcov : ∀ x : k, x ∈ wp k ∨ 1 + x ∈ wp k)
    (htrans : ∀ x : k, (∀ n : ℕ, (n : k) ≠ x) → ¬ IsAlgZMod p x) :
    ¬ EliminatesQuantifiers (K p k) := by
  subst hp2
  have h2k : (2 : k) = 0 := char2_two_eq_zero rfl
  have hwp_add_not : ∀ {x y : k}, x ∉ wp k → y ∉ wp k → x + y ∈ wp k := by
    intro x y hx hy
    have hx' : 1 + x ∈ wp k := (hcov x).resolve_left hx
    have hy' : 1 + y ∈ wp k := (hcov y).resolve_left hy
    have hsum := wp_add (p := 2) rfl hx' hy'
    have hrew : (1 + x) + (1 + y) = x + y := by linear_combination h2k
    rwa [hrew] at hsum
  have hwp_not_prime : ∀ x : k, x ∈ wp k → x ≠ 0 → ∀ n : ℕ, (n : k) ≠ x := by
    intro x hx hx0 n hn
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hmod with h0 | h1m
    · have : (n : k) = 0 := (CharP.cast_eq_zero_iff k 2 n).mpr (by omega)
      exact hx0 (hn.symm.trans this)
    · have hdiv : n = 2 * (n / 2) + 1 := by omega
      have : (n : k) = 1 := by
        rw [hdiv, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, h2k, zero_mul, zero_add]
      rw [this] at hn
      exact h1 (hn ▸ hx)
  -- Pick `a ∈ wp k \ {0}`
  obtain ⟨t, ht⟩ := hbig
  have ha_ex : ∃ a : k, a ∈ wp k ∧ a ≠ 0 := by
    rcases hcov t with ht_wp | h1t_wp
    · exact ⟨t, ht_wp, fun h0 => ht 0 (by simp [h0])⟩
    · refine ⟨1 + t, h1t_wp, fun h0 => ht 1 ?_⟩
      have := eq_neg_of_add_eq_zero_left h0
      rw [char2_neg_eq (p := 2) rfl] at this
      simpa using this
  obtain ⟨a, ha_wp, ha0⟩ := ha_ex
  -- Prove `∃ α β ∈ wp k \ {0}, α^3 ∈ wp k ∧ β^3 ∉ wp k`
  obtain ⟨r, hr⟩ := exists_pth_root_iter_k (p := 2) a 1
  rw [pow_one] at hr
  have hr_wp : r ∈ wp k := (wp_sq_iff (p := 2) rfl r).mp (hr.symm ▸ ha_wp)
  have hr0 : r ≠ 0 := fun h0 => ha0 (by rw [← hr, h0, zero_pow (by norm_num)])
  set c : k := a ^ 2 + r
  have hc_wp : c ∈ wp k := wp_add (p := 2) rfl ((wp_sq_iff (p := 2) rfl a).mpr ha_wp) hr_wp
  have hc0 : c ≠ 0 := by
    intro h0
    have hr4 : r ^ 4 = r := by
      have : a ^ 2 = r := by
        have := eq_neg_of_add_eq_zero_left h0
        rwa [char2_neg_eq (p := 2) rfl] at this
      calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = a ^ 2 := by rw [hr]
      _ = r := this
    have hr3 : r ^ 3 = 1 := mul_left_cancel₀ hr0 (by linear_combination hr4)
    have hr1 : r ≠ 1 := fun h => h1 (by rw [← hr, h, one_pow] at ha_wp; exact ha_wp)
    have hfac : (r + 1) * (r ^ 2 + r + 1) = 0 := by
      linear_combination hr3 + (r ^ 2 + r + 1) * h2k
    have hr2 : r ^ 2 + r + 1 = 0 := (mul_eq_zero.mp hfac).resolve_left (fun h =>
      hr1 (by
        have := eq_neg_of_add_eq_zero_left h
        rwa [char2_neg_eq (p := 2) rfl] at this))
    exact h1 ⟨r, by
      have := eq_neg_of_add_eq_zero_left hr2
      rwa [char2_neg_eq (p := 2) rfl] at this⟩
  have hcb_iff : ∀ b : k, a ^ 2 * b + a * b ^ 2 ∈ wp k ↔ c * b ∈ wp k := by
    intro b
    have hrb : a * b ^ 2 = (r * b) ^ 2 := by rw [← hr]; ring
    have h1_iff : a * b ^ 2 ∈ wp k ↔ r * b ∈ wp k := by
      rw [hrb]; exact wp_sq_iff (p := 2) rfl (r * b)
    have hrew : c * b = a ^ 2 * b + r * b := by simp only [c]; ring
    rw [hrew]
    by_cases hrb_wp : r * b ∈ wp k
    · have hab_wp : a * b ^ 2 ∈ wp k := h1_iff.mpr hrb_wp
      constructor
      · intro h
        have h1' := wp_add (p := 2) rfl h hab_wp
        have : a ^ 2 * b + a * b ^ 2 + a * b ^ 2 = a ^ 2 * b := by
          rw [add_assoc, char2_add_self (p := 2) rfl, add_zero]
        rw [this] at h1'
        exact wp_add (p := 2) rfl h1' hrb_wp
      · intro h
        have h1' := wp_add (p := 2) rfl h hrb_wp
        have : a ^ 2 * b + r * b + r * b = a ^ 2 * b := by
          rw [add_assoc, char2_add_self (p := 2) rfl, add_zero]
        rw [this] at h1'
        exact wp_add (p := 2) rfl h1' hab_wp
    · have hab_nwp : a * b ^ 2 ∉ wp k := fun h => hrb_wp (h1_iff.mp h)
      constructor
      · intro h
        by_contra hcb
        have hsum := hwp_add_not hcb hrb_wp
        have : a ^ 2 * b + r * b + r * b = a ^ 2 * b := by
          rw [add_assoc, char2_add_self (p := 2) rfl, add_zero]
        rw [this] at hsum
        have h2' := wp_add (p := 2) rfl h hsum
        have : a ^ 2 * b + a * b ^ 2 + a ^ 2 * b = a * b ^ 2 := by
          linear_combination a ^ 2 * b * h2k
        rw [this] at h2'
        exact hab_nwp h2'
      · intro h
        by_contra hab
        have hsum := hwp_add_not hab hab_nwp
        have : a ^ 2 * b + a * b ^ 2 + a * b ^ 2 = a ^ 2 * b := by
          rw [add_assoc, char2_add_self (p := 2) rfl, add_zero]
        rw [this] at hsum
        have h2' := wp_add (p := 2) rfl h hsum
        have : a ^ 2 * b + r * b + a ^ 2 * b = r * b := by
          linear_combination a ^ 2 * b * h2k
        rw [this] at h2'
        exact hrb_wp h2'
  have hβ_ex : ∃ β : k, β ∈ wp k ∧ β ≠ 0 ∧ β ^ 3 ∉ wp k := by
    by_contra hall
    push Not at hall
    have hcb_all : ∀ b : k, b ∈ wp k → c * b ∈ wp k := by
      intro b hb_wp
      have ha3 : a ^ 3 ∈ wp k := hall a ha_wp ha0
      have hb3 : b ^ 3 ∈ wp k := by
        by_cases hb0 : b = 0
        · rw [hb0, zero_pow (by norm_num)]; exact wp_zero
        · exact hall b hb_wp hb0
      have hab3 : (a + b) ^ 3 ∈ wp k := by
        by_cases hab0 : a + b = 0
        · rw [hab0, zero_pow (by norm_num)]; exact wp_zero
        · exact hall (a + b) (wp_add (p := 2) rfl ha_wp hb_wp) hab0
      have hsum : (a + b) ^ 3 + (a ^ 3 + b ^ 3) ∈ wp k :=
        wp_add (p := 2) rfl hab3 (wp_add (p := 2) rfl ha3 hb3)
      have hrew : (a + b) ^ 3 + (a ^ 3 + b ^ 3) = a ^ 2 * b + a * b ^ 2 := by
        linear_combination (a ^ 3 + b ^ 3 + a ^ 2 * b + a * b ^ 2) * h2k
      rw [hrew] at hsum
      exact (hcb_iff b).mp hsum
    rcases hcov c⁻¹ with hci | h1ci
    · have := hcb_all c⁻¹ hci
      rw [mul_inv_cancel₀ hc0] at this
      exact h1 this
    · have := hcb_all (1 + c⁻¹) h1ci
      rw [mul_add, mul_one, mul_inv_cancel₀ hc0] at this
      have h1' := wp_add (p := 2) rfl this hc_wp
      have hrew : c + 1 + c = 1 := by linear_combination c * h2k
      rw [hrew] at h1'
      exact h1 h1'
  have hα_ex : ∃ α : k, α ∈ wp k ∧ α ≠ 0 ∧ α ^ 3 ∈ wp k := by
    by_contra hall
    push Not at hall
    have hcb_not : ∀ b : k, b ∈ wp k → b ≠ 0 → b ≠ a → c * b ∉ wp k := by
      intro b hb_wp hb0 hba hcb_in
      have ha3 : a ^ 3 ∉ wp k := hall a ha_wp ha0
      have hb3 : b ^ 3 ∉ wp k := hall b hb_wp hb0
      have hab0 : a + b ≠ 0 := fun h0 => hba (by
        have := eq_neg_of_add_eq_zero_right h0
        rwa [char2_neg_eq (p := 2) rfl] at this)
      have hab3 : (a + b) ^ 3 ∉ wp k := hall (a + b) (wp_add (p := 2) rfl ha_wp hb_wp) hab0
      have hab_in : a ^ 2 * b + a * b ^ 2 ∈ wp k := (hcb_iff b).mpr hcb_in
      have ha3b3 : a ^ 3 + b ^ 3 ∈ wp k := hwp_add_not ha3 hb3
      have hsum := wp_add (p := 2) rfl hab_in ha3b3
      have hrew : a ^ 2 * b + a * b ^ 2 + (a ^ 3 + b ^ 3) = (a + b) ^ 3 := by
        linear_combination -(a ^ 2 * b + a * b ^ 2) * h2k
      rw [hrew] at hsum
      exact hab3 hsum
    have ha_np : ∀ n : ℕ, (n : k) ≠ a := hwp_not_prime a ha_wp ha0
    have hb1_wp : a ^ 2 ∈ wp k := (wp_sq_iff (p := 2) rfl a).mpr ha_wp
    have hb2_wp : a ^ 4 ∈ wp k := by
      have : a ^ 4 = (a ^ 2) ^ 2 := by ring
      rw [this]; exact (wp_sq_iff (p := 2) rfl (a ^ 2)).mpr hb1_wp
    have hb1_ne0 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha0
    have hb2_ne0 : a ^ 4 ≠ 0 := pow_ne_zero 4 ha0
    have hb1_nea : a ^ 2 ≠ a := fun h => htrans a ha_np ⟨Polynomial.X ^ 2 + Polynomial.X, by
      intro h0; have := congrArg (fun q : (ZMod 2)[X] => q.coeff 2) h0
      simp [Polynomial.coeff_X] at this, by
      simp [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, h, char2_add_self rfl]⟩
    have hb2_nea : a ^ 4 ≠ a := fun h => htrans a ha_np ⟨Polynomial.X ^ 4 + Polynomial.X, by
      intro h0; have := congrArg (fun q : (ZMod 2)[X] => q.coeff 4) h0
      simp [Polynomial.coeff_X] at this, by
      simp [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, h, char2_add_self rfl]⟩
    have hb12_ne0 : a ^ 2 + a ^ 4 ≠ 0 := fun h => htrans a ha_np
      ⟨Polynomial.X ^ 2 + Polynomial.X ^ 4, by
        intro h0; have := congrArg (fun q : (ZMod 2)[X] => q.coeff 4) h0; simp at this, by
        simp [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, h]⟩
    have hb12_nea : a ^ 2 + a ^ 4 ≠ a := fun h => htrans a ha_np
      ⟨Polynomial.X ^ 2 + Polynomial.X ^ 4 + Polynomial.X, by
        intro h0; have := congrArg (fun q : (ZMod 2)[X] => q.coeff 4) h0
        simp [Polynomial.coeff_X] at this, by
        simp [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, h,
          char2_add_self rfl]⟩
    have hcb1 : c * a ^ 2 ∉ wp k := hcb_not (a ^ 2) hb1_wp hb1_ne0 hb1_nea
    have hcb2 : c * a ^ 4 ∉ wp k := hcb_not (a ^ 4) hb2_wp hb2_ne0 hb2_nea
    have hcb12 : c * (a ^ 2 + a ^ 4) ∉ wp k :=
      hcb_not (a ^ 2 + a ^ 4) (wp_add (p := 2) rfl hb1_wp hb2_wp) hb12_ne0 hb12_nea
    rw [mul_add] at hcb12
    exact hcb12 (hwp_add_not hcb1 hcb2)
  obtain ⟨α, hα_wp, hα0, hα3⟩ := hα_ex
  obtain ⟨β, hβ_wp, hβ0, hβ3⟩ := hβ_ex
  have hα_np : ∀ n : ℕ, (n : k) ≠ α := hwp_not_prime α hα_wp hα0
  have hβ_np : ∀ n : ℕ, (n : k) ≠ β := hwp_not_prime β hβ_wp hβ0
  let aU : (W 2 k)ˣ :=
    ((isUnit_iff_res_ne_zero (1 + (2 : W 2 k) ^ 2 * WittVector.teichmuller 2 α)).mpr
      (by rw [res_one_add_four_mul]; exact one_ne_zero)).unit
  let bU : (W 2 k)ˣ :=
    ((isUnit_iff_res_ne_zero (1 + (2 : W 2 k) ^ 2 * WittVector.teichmuller 2 β)).mpr
      (by rw [res_one_add_four_mul]; exact one_ne_zero)).unit
  let extra : macintyreLanguage.BoundedFormula (Fin 1) 4 :=
    fPow 2 (tAdd tOne (tMul (tNat 4) (tPow (Term.var (Sum.inr 3)) 3)))
  let φ : macintyreLanguage.Formula (Fin 1) := sepScaleFormula 2 4 4 extra
  refine not_elim_quantifiers_of_sep (a := aU) (b := bU) (by norm_num : 0 < 4)
    (hpow_two_of_wp_not_prime rfl hα_wp hβ_wp hα_np hβ_np aU bU rfl rfl) φ ?_
  intro N hN
  have hT : φ.Realize ![(2 : K 2 k) ^ N * toK (aU : W 2 k)] := by
    rw [realize_sepScaleFormula]
    obtain ⟨q, rfl⟩ := hN
    refine ⟨(2 : K 2 k) ^ (4 * q), toK ((aU⁻¹ : (W 2 k)ˣ) : W 2 k), toK (aU : W 2 k),
      toK (WittVector.teichmuller 2 α), ⟨_, rfl⟩, ⟨_, rfl⟩, ?_, ?_, ?_, ⟨_, rfl⟩, ?_, ?_⟩
    · rw [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
    · rfl
    · exact ⟨(2 : K 2 k) ^ q, by rw [← pow_mul, mul_comm]⟩
    · simp only [aU, IsUnit.unit_spec, map_add, map_one, map_mul, map_pow, map_ofNat]
      ring
    · change ∃ y_1 : K 2 k, y_1 ^ 2 = 1 + (4 : K 2 k) * (toK (WittVector.teichmuller 2 α)) ^ 3
      have hres1 : res (1 + (2 : W 2 k) ^ 2 * (WittVector.teichmuller 2 α) ^ 3) = 1 :=
        res_one_add_four_mul _
      obtain ⟨v, hv⟩ :=
        (is_two_pow_iter_iff (p := 2) (k := k) rfl (le_refl 1) hres1).mpr
          ⟨(WittVector.teichmuller 2 α) ^ 3, rfl, by
            rw [map_pow, res_teich]; exact hα3⟩
      refine ⟨toK v, ?_⟩
      rw [← map_pow]
      have hv2 : v ^ 2 = 1 + (4 : W 2 k) * (WittVector.teichmuller 2 α) ^ 3 := by
        simpa [show (4 : W 2 k) = (2 : W 2 k) ^ 2 by norm_num] using hv
      rw [hv2, map_add, map_one, map_mul, map_ofNat, map_pow]
  have hF : ¬ φ.Realize ![(2 : K 2 k) ^ N * toK (bU : W 2 k)] := by
    rw [realize_sepScaleFormula]
    rintro ⟨y, v₁, v₂, z, hv₁, hv₂, hy1, hy2, hpowy, hz, heq, hextra⟩
    obtain ⟨zW, rfl, hrz⟩ := extract_res_z_two_four rfl hv₁ hv₂ hy1 hy2 hpowy hz heq
    change ∃ y_1 : K 2 k, y_1 ^ 2 = 1 + (4 : K 2 k) * (toK zW) ^ 3 at hextra
    let uW : W 2 k := 1 + (2 : W 2 k) ^ 2 * zW ^ 3
    have hruW : res uW = 1 := res_one_add_four_mul _
    have huW : IsUnit uW := (isUnit_iff_res_ne_zero uW).mpr (by rw [hruW]; exact one_ne_zero)
    have hKeq : (1 : K 2 k) + (4 : K 2 k) * (toK zW) ^ 3 =
        (2 : K 2 k) ^ (0 : ℤ) * toK (huW.unit : W 2 k) := by
      simp only [uW, IsUnit.unit_spec, zpow_zero, one_mul, map_add, map_one, map_mul,
        map_pow, map_ofNat]
      norm_num
    rw [hKeq] at hextra
    obtain ⟨_, v, hv⟩ := (exists_pow_K_iff_W (by norm_num : 0 < 2)).mp hextra
    obtain ⟨z', hz', hz'_wp⟩ :=
      (is_two_pow_iter_iff (p := 2) (k := k) rfl (le_refl 1) hruW).mp ⟨v, by simpa using hv⟩
    have hz'eq : z' = zW ^ 3 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 two_ne_zero_W)
      simpa [uW] using hz'.symm
    rw [hz'eq, map_pow, hrz] at hz'_wp
    exact hβ3 hz'_wp
  exact ⟨fun _ => hF, fun _ => hT⟩

lemma not_qe_two (hp2 : p = 2) (hbig : ∃ x : k, ∀ n : ℕ, (n : k) ≠ x) :
    ¬ EliminatesQuantifiers (K p k) := by
  classical
  by_cases h2a : ∃ α : k, α ∉ wp k ∧ 1 + α ∉ wp k
  · obtain ⟨α, h1, h2⟩ := h2a
    exact not_qe_two_case2a hp2 h1 h2
  push Not at h2a
  have hcov : ∀ x : k, x ∈ wp k ∨ 1 + x ∈ wp k := fun x =>
    Classical.or_iff_not_imp_left.mpr (h2a x)
  by_cases h1 : (1 : k) ∈ wp k
  · -- `1 ∈ wp k` and `hcov` imply `wp k = Set.univ`!
    have hwp_all : ∀ x : k, x ∈ wp k := by
      intro x
      rcases hcov x with hx | h1x
      · exact hx
      · have hsum := wp_add hp2 h1x h1
        have h2k : (2 : k) = 0 := char2_two_eq_zero hp2
        have hrew : 1 + x + 1 = x := by linear_combination h2k
        rwa [hrew] at hsum
    obtain ⟨x, hx⟩ := h1
    obtain ⟨c, hc⟩ := hwp_all x
    have h2k : (2 : k) = 0 := char2_two_eq_zero hp2
    have hx_np : ∀ n : ℕ, (n : k) ≠ x := by
      intro n hn
      have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases hmod with h0 | h1m
      · have : (n : k) = 0 := (CharP.cast_eq_zero_iff k p n).mpr (by rw [hp2]; omega)
        rw [this] at hn
        rw [← hn] at hx; norm_num at hx
      · have hdiv : n = 2 * (n / 2) + 1 := by omega
        have : (n : k) = 1 := by
          rw [hdiv, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, h2k,
            zero_mul, zero_add]
        rw [this] at hn
        rw [← hn] at hx
        have : (1 : k) = 0 := by linear_combination -hx + h2k
        exact one_ne_zero this
    have hc_np : ∀ n : ℕ, (n : k) ≠ c := by
      intro n hn
      have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases hmod with h0 | h1m
      · have : (n : k) = 0 := (CharP.cast_eq_zero_iff k p n).mpr (by rw [hp2]; omega)
        rw [this] at hn
        rw [← hn] at hc
        exact hx_np 0 (by simpa using hc)
      · have hdiv : n = 2 * (n / 2) + 1 := by omega
        have : (n : k) = 1 := by
          rw [hdiv, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, h2k,
            zero_mul, zero_add]
        rw [this] at hn
        rw [← hn] at hc
        have : x = 0 := by linear_combination -hc + h2k
        exact hx_np 0 (by simpa using this.symm)
    let m : ℤ[X] := Polynomial.X ^ 2 + Polynomial.X + 1
    refine not_qe_two_alg_sep hp2 m (hwp_all x) (hwp_all c) hx_np hc_np ?_ ?_
    · simp only [m, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_one]
      rw [hx]
      exact char2_add_self hp2 1
    · simp only [m, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_one]
      rw [hc]
      intro h0
      exact hx_np 1 (by
        have := eq_neg_of_add_eq_zero_left h0
        rw [char2_neg_eq hp2] at this
        simpa using this.symm)
  · -- Now `1 ∉ wp k`
    subst hp2
    have h2k : (2 : k) = 0 := char2_two_eq_zero rfl
    by_cases halg : ∃ x : k, (∀ n : ℕ, (n : k) ≠ x) ∧ IsAlgZMod 2 x
    · obtain ⟨x₀, hx₀, halg₀⟩ := halg
      -- Move `x₀` into `wp k \ 𝔽_2` (taking `x₀` or `1 + x₀`)
      have hα_ex : ∃ α : k, α ∈ wp k ∧ (∀ n : ℕ, (n : k) ≠ α) ∧ IsAlgZMod 2 α := by
        rcases hcov x₀ with hwp0 | hwp1
        · exact ⟨x₀, hwp0, hx₀, halg₀⟩
        · refine ⟨1 + x₀, hwp1, ?_, ?_⟩
          · intro n hn
            have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
            rcases hmod with h0 | h1m
            · have : (n : k) = 0 := (CharP.cast_eq_zero_iff k 2 n).mpr (by omega)
              rw [this] at hn
              exact hx₀ 1 (by
                have := eq_neg_of_add_eq_zero_right hn.symm
                rw [char2_neg_eq (p := 2) rfl] at this
                simpa using this.symm)
            · have hdiv : n = 2 * (n / 2) + 1 := by omega
              have : (n : k) = 1 := by
                rw [hdiv, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, h2k,
                  zero_mul, zero_add]
              rw [this] at hn
              have hx00 : x₀ = 0 := by linear_combination -hn
              exact hx₀ 0 (by simpa using hx00.symm)
          · obtain ⟨f, hf, hroot⟩ := halg₀
            let g : (ZMod 2)[X] := f.comp (Polynomial.X + 1)
            refine ⟨g, ?_, ?_⟩
            · intro hg0
              apply hf
              have hcomp : g.comp (Polynomial.X + 1) = f := by
                simp only [g, Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp,
                  Polynomial.one_comp]
                have h2z : (1 : (ZMod 2)[X]) + 1 = 0 := by
                  rw [← Polynomial.C_1, ← map_add]
                  have h11 : (1 : ZMod 2) + 1 = 0 := by
                    rw [show (1 : ZMod 2) + 1 = ((2 : ℕ) : ZMod 2) by norm_num, ZMod.natCast_self]
                  rw [h11, map_zero]
                rw [add_assoc, h2z, add_zero, Polynomial.comp_X]
              rw [hg0, Polynomial.zero_comp] at hcomp
              exact hcomp.symm
            · rw [← Polynomial.eval_map, Polynomial.map_comp, Polynomial.eval_comp]
              simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_one,
                Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
              have hrew : 1 + x₀ + 1 = x₀ := by linear_combination h2k
              rw [hrew, Polynomial.eval_map]
              exact hroot
      obtain ⟨α, hα_wp, hα_np, halgα⟩ := hα_ex
      obtain ⟨f, hf, hd2, hroot, hmin⟩ := exists_min_poly_zmod hα_np halgα
      set d := f.natDegree
      by_cases hβ_ex : ∃ β : k, β ∈ wp k ∧ β ≠ 0 ∧ f.eval₂ (ZMod.castHom (dvd_refl 2) k) β ≠ 0
      · obtain ⟨β, hβ_wp, hβ0, hβ_nr⟩ := hβ_ex
        have hβ_np : ∀ n : ℕ, (n : k) ≠ β := by
          intro n hn
          have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
          rcases hmod with h0 | h1m
          · have : (n : k) = 0 := (CharP.cast_eq_zero_iff k 2 n).mpr (by omega)
            exact hβ0 (hn.symm.trans this)
          · have hdiv : n = 2 * (n / 2) + 1 := by omega
            have : (n : k) = 1 := by
              rw [hdiv, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, h2k,
                zero_mul, zero_add]
            exact h1 ((hn ▸ this) ▸ hβ_wp)
        let m : ℤ[X] := liftZModPoly f
        refine not_qe_two_alg_sep (p := 2) rfl m hα_wp hβ_wp hα_np hβ_np ?_ ?_
        · rw [eval_liftZModPoly]; exact hroot
        · rw [eval_liftZModPoly]; exact hβ_nr
      · -- Every `β ∈ wp k \ {0}` is a root of `f`! Prove `d = 3` and `k ≅ 𝔽_8`!
        push Not at hβ_ex
        have hfmap_ne : f.map (ZMod.castHom (dvd_refl 2) k) ≠ 0 := by
          intro h0
          apply hf
          ext i
          have hi : (f.map (ZMod.castHom (dvd_refl 2) k)).coeff i = 0 := by
            rw [h0, Polynomial.coeff_zero]
          rw [Polynomial.coeff_map] at hi
          exact RingHom.injective (ZMod.castHom (dvd_refl 2) k) (by simpa using hi)
        let R : Finset k := (f.map (ZMod.castHom (dvd_refl 2) k)).roots.toFinset
        let S : Finset k := insert 0 R
        let T : Finset k := S ∪ S.image (fun x => 1 + x)
        have hwp_sub_S : ∀ x : k, x ∈ wp k → x ∈ S := by
          intro x hx
          by_cases hx0 : x = 0
          · exact Finset.mem_insert.mpr (Or.inl hx0)
          · refine Finset.mem_insert.mpr (Or.inr (Multiset.mem_toFinset.mpr ?_))
            rw [Polynomial.mem_roots hfmap_ne, Polynomial.IsRoot, Polynomial.eval_map]
            exact hβ_ex x hx hx0
        have hall_T : ∀ x : k, x ∈ T := by
          intro x
          rcases hcov x with hx | h1x
          · exact Finset.mem_union_left _ (hwp_sub_S x hx)
          · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨1 + x, hwp_sub_S _ h1x, ?_⟩)
            linear_combination h2k
        let ev : (Fin d → ZMod 2) → k :=
          fun v => ∑ i : Fin d, (ZMod.castHom (dvd_refl 2) k (v i)) * α ^ (i : ℕ)
        have hev_inj : Function.Injective ev := eval_vec_injective hmin
        let E : Finset k := Finset.univ.image ev
        have hE_card : E.card = 2 ^ d := by
          rw [Finset.card_image_of_injective _ hev_inj, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, ZMod.card]
        have hR_card : R.card ≤ d := by
          calc R.card ≤ (f.map (ZMod.castHom (dvd_refl 2) k)).roots.card :=
                Multiset.toFinset_card_le _
            _ ≤ (f.map (ZMod.castHom (dvd_refl 2) k)).natDegree := Polynomial.card_roots' _
            _ ≤ d := Polynomial.natDegree_map_le
        have hS_card : S.card ≤ d + 1 :=
          le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right hR_card 1)
        have hT_card : T.card ≤ 2 * (d + 1) := by
          calc T.card ≤ S.card + (S.image (fun x => 1 + x)).card := Finset.card_union_le _ _
            _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
            _ = 2 * S.card := by ring
            _ ≤ 2 * (d + 1) := Nat.mul_le_mul_left 2 hS_card
        have hE_sub_T : E ⊆ T := fun x _ => hall_T x
        have hineq : 2 ^ d ≤ 2 * (d + 1) :=
          hE_card ▸ le_trans (Finset.card_le_card hE_sub_T) hT_card
        have hd_le3 : d ≤ 3 := by
          by_contra hgt
          have hd4 : 4 ≤ d := by omega
          have hpow_gt : ∀ n : ℕ, 4 ≤ n → 2 * (n + 1) < 2 ^ n := by
            intro n hn
            induction n, hn using Nat.le_induction with
            | base => norm_num
            | succ n hn ih => rw [pow_succ]; omega
          have := hpow_gt d hd4
          omega
        -- Exclude `d = 2` (since the only degree-2 minimal polynomial over `ZMod 2` is `X^2+X+1`,
        -- which forces `1 = α^2 + α ∈ wp k`!)
        have hd_ne2 : d ≠ 2 := by
          intro hd2eq
          have hc2 : f.coeff 2 = 1 := by
            have hne : f.coeff 2 ≠ 0 := by
              have hlc : f.coeff f.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
              have hdeg2 : f.natDegree = 2 := hd2eq
              rwa [hdeg2] at hlc
            have h2val : f.coeff 2 = 0 ∨ f.coeff 2 = 1 := by
              have : (f.coeff 2).val < 2 := ZMod.val_lt _
              have hval : ((f.coeff 2).val : ZMod 2) = f.coeff 2 := ZMod.natCast_zmod_val _
              rcases (by omega : (f.coeff 2).val = 0 ∨ (f.coeff 2).val = 1) with h0 | h1'
              · left; rw [← hval, h0]; rfl
              · right; rw [← hval, h1']; rfl
            exact h2val.resolve_left hne
          have hfeq : f = Polynomial.X ^ 2 + Polynomial.C (f.coeff 1) * Polynomial.X +
              Polynomial.C (f.coeff 0) := by
            ext i
            by_cases hi : i ≤ 2
            · interval_cases i <;> simp [hc2]
            · have hgt : f.natDegree < i := by omega
              simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
                Polynomial.coeff_X, Polynomial.coeff_C,
                Polynomial.coeff_eq_zero_of_natDegree_lt hgt,
                show i ≠ 2 by omega, show 1 ≠ i by omega, show i ≠ 0 by omega,
                ↓reduceIte, mul_zero, add_zero]
          have hc0_ne : f.coeff 0 ≠ 0 := by
            intro hc0
            rw [hfeq, hc0, map_zero, add_zero] at hroot
            simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_mul,
              Polynomial.eval₂_C, Polynomial.eval₂_X] at hroot
            have hα0 : α ≠ 0 := fun h => hα_np 0 (by simp [h])
            have h1' : α + ZMod.castHom (dvd_refl 2) k (f.coeff 1) = 0 :=
              mul_left_cancel₀ hα0 (by linear_combination hroot)
            exact (not_prime_field_iff_ne_zmod α).mp hα_np (f.coeff 1) (by
              have := eq_neg_of_add_eq_zero_right h1'
              rwa [char2_neg_eq (p := 2) rfl] at this)
          have hc1_ne : f.coeff 1 ≠ 0 := by
            intro hc1
            have hc01 : f.coeff 0 = 1 := by
              have h2val : f.coeff 0 = 0 ∨ f.coeff 0 = 1 := by
                have : (f.coeff 0).val < 2 := ZMod.val_lt _
                have hval : ((f.coeff 0).val : ZMod 2) = f.coeff 0 := ZMod.natCast_zmod_val _
                rcases (by omega : (f.coeff 0).val = 0 ∨ (f.coeff 0).val = 1) with h0 | h1'
                · left; rw [← hval, h0]; rfl
                · right; rw [← hval, h1']; rfl
              exact h2val.resolve_left hc0_ne
            rw [hfeq, hc1, hc01, map_zero, zero_mul, add_zero, map_one] at hroot
            simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
              Polynomial.eval₂_one] at hroot
            have hsq : (α + 1) ^ 2 = 0 := by linear_combination hroot + α * h2k
            exact hα_np 1 (by
              have := eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hsq)
              rw [char2_neg_eq (p := 2) rfl] at this
              simpa using this.symm)
          have hc01 : f.coeff 0 = 1 := by
            have : (f.coeff 0).val < 2 := ZMod.val_lt _
            have hval : ((f.coeff 0).val : ZMod 2) = f.coeff 0 := ZMod.natCast_zmod_val _
            rcases (by omega : (f.coeff 0).val = 0 ∨ (f.coeff 0).val = 1) with h0 | h1'
            · exact absurd (by rw [← hval, h0]; rfl) hc0_ne
            · rw [← hval, h1']; rfl
          have hc11 : f.coeff 1 = 1 := by
            have : (f.coeff 1).val < 2 := ZMod.val_lt _
            have hval : ((f.coeff 1).val : ZMod 2) = f.coeff 1 := ZMod.natCast_zmod_val _
            rcases (by omega : (f.coeff 1).val = 0 ∨ (f.coeff 1).val = 1) with h0 | h1'
            · exact absurd (by rw [← hval, h0]; rfl) hc1_ne
            · rw [← hval, h1']; rfl
          rw [hfeq, hc01, hc11, map_one, one_mul] at hroot
          simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
            Polynomial.eval₂_one] at hroot
          exact h1 ⟨α, by
            have := eq_neg_of_add_eq_zero_left hroot
            rwa [char2_neg_eq (p := 2) rfl] at this⟩
        have hd3 : d = 3 := by omega
        have hET : E = T := by
          refine Finset.eq_of_subset_of_card_le hE_sub_T ?_
          rw [hd3] at hE_card hT_card
          norm_num at hE_card hT_card
          omega
        have hall_E : ∀ x : k, x ∈ E := fun x => hET ▸ hall_T x
        -- Classify `f` of degree 3 over `ZMod 2`: `α^3 + α + 1 = 0` or `α^3 + α^2 + 1 = 0`
        have hzmod2_cases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by
          intro z
          have : z.val < 2 := ZMod.val_lt z
          have hval : (z.val : ZMod 2) = z := ZMod.natCast_zmod_val z
          rcases (by omega : z.val = 0 ∨ z.val = 1) with h0 | h1'
          · left; rw [← hval, h0]; rfl
          · right; rw [← hval, h1']; rfl
        have hc3 : f.coeff 3 = 1 := by
          have hne : f.coeff 3 ≠ 0 := by
            have hlc : f.coeff f.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
            have hdeg3 : f.natDegree = 3 := hd3
            rwa [hdeg3] at hlc
          exact (hzmod2_cases _).resolve_left hne
        have hfeq : f = Polynomial.X ^ 3 + Polynomial.C (f.coeff 2) * Polynomial.X ^ 2 +
            Polynomial.C (f.coeff 1) * Polynomial.X + Polynomial.C (f.coeff 0) := by
          ext i
          by_cases hi : i ≤ 3
          · interval_cases i <;> simp [hc3]
          · have hgt : f.natDegree < i := by omega
            simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
              Polynomial.coeff_X, Polynomial.coeff_C,
              Polynomial.coeff_eq_zero_of_natDegree_lt hgt,
              show i ≠ 3 by omega, show i ≠ 2 by omega, show 1 ≠ i by omega, show i ≠ 0 by omega,
              ↓reduceIte, mul_zero, add_zero]
        have hα0 : α ≠ 0 := fun h => hα_np 0 (by simp [h])
        have hα1 : α ≠ 1 := fun h => hα_np 1 (by simp [h])
        have hα_cub : α ^ 3 + α + 1 = 0 ∨ α ^ 3 + α ^ 2 + 1 = 0 := by
          rcases hzmod2_cases (f.coeff 0) with hc0 | hc0
          · -- `c₀ = 0` gives a degree-2 polynomial vanishing at `α`!
            exfalso
            let g : (ZMod 2)[X] := Polynomial.X ^ 2 + Polynomial.C (f.coeff 2) * Polynomial.X +
              Polynomial.C (f.coeff 1)
            have hg_ne : g ≠ 0 := fun h0 => by
              have := congrArg (fun q : (ZMod 2)[X] => q.coeff 2) h0; simp [g] at this
            have hg_deg : g.natDegree ≤ 2 := by
              refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
              refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
              exact le_trans (Polynomial.natDegree_mul_le) (by simp)
            have hg_root : g.eval₂ (ZMod.castHom (dvd_refl 2) k) α = 0 := by
              rw [hfeq, hc0, map_zero, add_zero] at hroot
              simp only [g, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_mul,
                Polynomial.eval₂_C, Polynomial.eval₂_X] at hroot ⊢
              exact mul_left_cancel₀ hα0 (by linear_combination hroot)
            have := hmin g hg_ne hg_root
            omega
          · rcases hzmod2_cases (f.coeff 2) with hc2 | hc2 <;>
              rcases hzmod2_cases (f.coeff 1) with hc1 | hc1
            · -- `X^3 + 1 = (X + 1)(X^2 + X + 1)`
              exfalso
              rw [hfeq, hc0, hc1, hc2] at hroot
              simp only [map_zero, zero_mul, add_zero, map_one, Polynomial.eval₂_add,
                Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one] at hroot
              have hfac : (α + 1) * (α ^ 2 + α + 1) = 0 := by
                linear_combination hroot + (α ^ 2 + α) * h2k
              have h2r : α ^ 2 + α + 1 = 0 := (mul_eq_zero.mp hfac).resolve_left (fun h =>
                hα1 (by
                  have := eq_neg_of_add_eq_zero_left h
                  rwa [char2_neg_eq (p := 2) rfl] at this))
              exact h1 ⟨α, by
                have := eq_neg_of_add_eq_zero_left h2r
                rwa [char2_neg_eq (p := 2) rfl] at this⟩
            · left
              rw [hfeq, hc0, hc1, hc2, map_zero, zero_mul, add_zero, map_one, one_mul] at hroot
              simpa [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
                Polynomial.eval₂_one] using hroot
            · right
              rw [hfeq, hc0, hc1, hc2, map_zero, zero_mul, add_zero, map_one, one_mul] at hroot
              simpa [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
                Polynomial.eval₂_one] using hroot
            · -- `X^3 + X^2 + X + 1 = (X + 1)^3`
              exfalso
              rw [hfeq, hc0, hc1, hc2, map_one, one_mul, one_mul] at hroot
              simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
                Polynomial.eval₂_one] at hroot
              have hcub : (α + 1) ^ 3 = 0 := by linear_combination hroot + (α ^ 2 + α) * h2k
              exact hα1 (by
                have h0 : α + 1 = 0 := by
                  have h1 : (α + 1) * (α + 1) ^ 2 = 0 := by linear_combination hcub
                  rcases mul_eq_zero.mp h1 with h | h
                  · exact h
                  · exact sq_eq_zero_iff.mp h
                have := eq_neg_of_add_eq_zero_left h0
                rwa [char2_neg_eq (p := 2) rfl] at this)
        -- Every element of `k` is `a₀ + a₁ * α + a₂ * α^2` with `aᵢ ∈ {0, 1}`
        have hall_lin : ∀ x : k, ∃ a₀ a₁ a₂ : ZMod 2,
            x = (ZMod.castHom (dvd_refl 2) k a₀) +
                (ZMod.castHom (dvd_refl 2) k a₁) * α +
                (ZMod.castHom (dvd_refl 2) k a₂) * α ^ 2 := by
          intro x
          obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (hall_E x)
          refine ⟨v ⟨0, by omega⟩, v ⟨1, by omega⟩, v ⟨2, by omega⟩, ?_⟩
          simp only [ev]
          have hset : (Finset.univ : Finset (Fin d)) =
              {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
            ext i
            simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
              Fin.ext_iff]
            omega
          rw [hset, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
          · simp; ring
          · simp [Fin.ext_iff]
          · simp [Fin.ext_iff]
        have hpow7 : ∀ x : k, x = 0 ∨ x ^ 7 = 1 := by
          intro x
          obtain ⟨a₀, a₁, a₂, rfl⟩ := hall_lin x
          rcases hα_cub with hrel | hrel
          · have hα3 : α ^ 3 = α + 1 := by
              have h0 : α ^ 3 + (α + 1) = 0 := by linear_combination hrel
              have := eq_neg_of_add_eq_zero_left h0
              rwa [char2_neg_eq (p := 2) rfl] at this
            have hα4 : α ^ 4 = α ^ 2 + α := by
              calc α ^ 4 = α * α ^ 3 := by ring
              _ = α * (α + 1) := by rw [hα3]
              _ = α ^ 2 + α := by ring
            have hα5 : α ^ 5 = α ^ 2 + α + 1 := by
              calc α ^ 5 = α * α ^ 4 := by ring
              _ = α ^ 3 + α ^ 2 := by rw [hα4]; ring
              _ = α ^ 2 + α + 1 := by rw [hα3]; ring
            have hα6 : α ^ 6 = α ^ 2 + 1 := by
              calc α ^ 6 = α * α ^ 5 := by ring
              _ = α ^ 3 + α ^ 2 + α := by rw [hα5]; ring
              _ = α ^ 2 + 1 := by rw [hα3]; linear_combination α * h2k
            have hα7 : α ^ 7 = 1 := by
              calc α ^ 7 = α * α ^ 6 := by ring
              _ = α ^ 3 + α := by rw [hα6]; ring
              _ = 1 := by rw [hα3]; linear_combination α * h2k
            have hpowk : ∀ m : ℕ, (α ^ m) ^ 7 = 1 := fun m => by
              rw [← pow_mul, mul_comm, pow_mul, hα7, one_pow]
            rcases hzmod2_cases a₀ with rfl | rfl <;>
              rcases hzmod2_cases a₁ with rfl | rfl <;>
              rcases hzmod2_cases a₂ with rfl | rfl
            · left; simp
            · right; simpa using hpowk 2
            · right; simpa using hpowk 1
            · right
              simp only [map_zero, map_one, one_mul, zero_add]
              rw [show α + α ^ 2 = α ^ 4 by rw [hα4]; ring]
              exact hpowk 4
            · right; simp
            · right
              simp only [map_zero, map_one, zero_mul, one_mul, add_zero]
              rw [show (1 : k) + α ^ 2 = α ^ 6 by rw [hα6]; ring]
              exact hpowk 6
            · right
              simp only [map_zero, map_one, zero_mul, one_mul, add_zero]
              rw [show (1 : k) + α = α ^ 3 by rw [hα3]; ring]
              exact hpowk 3
            · right
              simp only [map_one, one_mul]
              rw [show (1 : k) + α + α ^ 2 = α ^ 5 by rw [hα5]; ring]
              exact hpowk 5
          · have hα3 : α ^ 3 = α ^ 2 + 1 := by
              have h0 : α ^ 3 + (α ^ 2 + 1) = 0 := by linear_combination hrel
              have := eq_neg_of_add_eq_zero_left h0
              rwa [char2_neg_eq (p := 2) rfl] at this
            have hα4 : α ^ 4 = α ^ 2 + α + 1 := by
              calc α ^ 4 = α * α ^ 3 := by ring
              _ = α * (α ^ 2 + 1) := by rw [hα3]
              _ = α ^ 3 + α := by ring
              _ = α ^ 2 + α + 1 := by rw [hα3]; ring
            have hα5 : α ^ 5 = α + 1 := by
              calc α ^ 5 = α * α ^ 4 := by ring
              _ = α ^ 3 + α ^ 2 + α := by rw [hα4]; ring
              _ = α + 1 := by rw [hα3]; linear_combination α ^ 2 * h2k
            have hα6 : α ^ 6 = α ^ 2 + α := by
              calc α ^ 6 = α * α ^ 5 := by ring
              _ = α ^ 2 + α := by rw [hα5]; ring
            have hα7 : α ^ 7 = 1 := by
              calc α ^ 7 = α * α ^ 6 := by ring
              _ = α ^ 3 + α ^ 2 := by rw [hα6]; ring
              _ = 1 := by rw [hα3]; linear_combination α ^ 2 * h2k
            have hpowk : ∀ m : ℕ, (α ^ m) ^ 7 = 1 := fun m => by
              rw [← pow_mul, mul_comm, pow_mul, hα7, one_pow]
            rcases hzmod2_cases a₀ with rfl | rfl <;>
              rcases hzmod2_cases a₁ with rfl | rfl <;>
              rcases hzmod2_cases a₂ with rfl | rfl
            · left; simp
            · right; simpa using hpowk 2
            · right; simpa using hpowk 1
            · right
              simp only [map_zero, map_one, one_mul, zero_add]
              rw [show α + α ^ 2 = α ^ 6 by rw [hα6]; ring]
              exact hpowk 6
            · right; simp
            · right
              simp only [map_zero, map_one, zero_mul, one_mul, add_zero]
              rw [show (1 : k) + α ^ 2 = α ^ 3 by rw [hα3]; ring]
              exact hpowk 3
            · right
              simp only [map_zero, map_one, zero_mul, one_mul, add_zero]
              rw [show (1 : k) + α = α ^ 5 by rw [hα5]; ring]
              exact hpowk 5
            · right
              simp only [map_one, one_mul]
              rw [show (1 : k) + α + α ^ 2 = α ^ 4 by rw [hα4]; ring]
              exact hpowk 4
        rcases hα_cub with hrel | hrel
        · exact not_qe_two_F8 (p := 2) rfl hpow7 hrel
        · refine not_qe_two_F8 (p := 2) rfl hpow7 (γ := α⁻¹) ?_
          have : α ^ 3 * (α⁻¹ ^ 3 + α⁻¹ + 1) = 0 := by
            have hinv : α * α⁻¹ = 1 := mul_inv_cancel₀ hα0
            calc
              α ^ 3 * (α⁻¹ ^ 3 + α⁻¹ + 1)
                = (α * α⁻¹) ^ 3 + α ^ 2 * (α * α⁻¹) + α ^ 3 := by ring
              _ = α ^ 3 + α ^ 2 + 1 := by rw [hinv]; ring
              _ = 0 := hrel
          exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hα0)
    · -- Every `x ∈ k \ 𝔽_2` is transcendental over `𝔽_2`
      push Not at halg
      exact not_qe_two_trans (p := 2) rfl hbig h1 hcov halg

lemma not_qe_all (hbig : ∃ x : k, ∀ n : ℕ, (n : k) ≠ x) :
    ¬ EliminatesQuantifiers (K p k) := by
  by_cases hp2 : p = 2
  · exact not_qe_two hp2 hbig
  · have hp3 : 3 ≤ p := by have := hp.1.two_le; omega
    exact not_qe_odd hp3 hbig

end CaseAnalysis

end

end OMA.Mo288868Proof


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_288868.main) := by
  rintro ⟨p, hp, k, hfield, hchar, hperf, hbig, hqe⟩
  exact OMA.Mo288868Proof.not_qe_all hbig hqe
