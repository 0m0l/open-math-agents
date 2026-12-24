import OMAStatements.S_mo_508282
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
The polar form pairs a fixed vector with every displacement x - T x to zero.
A fixed isotropic vector therefore makes the quadratic form on displacements
a square of a rational linear functional. Integrality and a second fixed
vector give the divisibilities needed to classify the coefficient.
-/

open OMA.S_mo_508282

namespace SplitPlane

def polar (d : ℤ) (v w : Triple) :=
  2 * v.1 * w.1 + d * (v.2.1 * w.2.2 + v.2.2 * w.2.1)

variable {d : ℤ} {T : Triple →+ Triple}

lemma polar_map (h : ∀ x, form d (T x) = form d x) (x y : Triple) :
    polar d (T x) (T y) = polar d x y := by
  have hxy := h (x + y)
  rw [map_add] at hxy
  have hx := h x
  have hy := h y
  simp only [form, polar, Prod.fst_add, Prod.snd_add] at hxy hx hy ⊢
  linear_combination hxy - hx - hy

lemma orthog (h : ∀ x, form d (T x) = form d x)
    {w : Triple} (hw : T w = w) (x : Triple) : polar d (x - T x) w = 0 := by
  have e := polar_map h x w
  rw [hw] at e
  simp only [polar, Prod.fst_sub, Prod.snd_sub] at e ⊢
  linear_combination -e

lemma displaced (h : ∀ x, form d (T x) = form d x) (x : Triple) :
    polar d x (x - T x) = form d (x - T x) := by
  have e := h x
  simp only [form, polar, Prod.fst_sub, Prod.snd_sub] at e ⊢
  linear_combination -e

lemma level (h : ∀ x, form d (T x) = form d x)
    {w : Triple} (hw : T w = w) (hc : IsCoprime (form d w) d) (x : Triple) :
    d ∣ form d (x - T x) := by
  rw [← displaced h]
  obtain ⟨r, s, he⟩ := hc
  have ho := orthog h hw x
  generalize x - T x = v at ho ⊢
  have hdv : d ∣ 2 * v.1 := by
    refine ⟨2 * v.1 * (r * w.2.1 * w.2.2 + s) -
      r * w.1 * (v.2.1 * w.2.2 + v.2.2 * w.2.1), ?_⟩
    unfold form at he
    unfold polar at ho
    linear_combination -2 * v.1 * he + r * w.1 * ho
  obtain ⟨t, ht⟩ := hdv
  refine ⟨x.1 * t + x.2.1 * v.2.2 + x.2.2 * v.2.1, ?_⟩
  unfold polar
  linear_combination x.1 * ht

/-- The functional can be chosen uniformly, including when the middle
coordinate of the isotropic vector is zero. -/
lemma split {p : Triple} (hp : p ≠ 0) (hpq : form d p = 0) :
    ∃ (t : ℤ) (L : Triple → ℤ), t ≠ 0 ∧ (∀ u v, L (u + v) = L u + L v) ∧
      ∀ v, polar d v p = 0 → L v ^ 2 = t ^ 2 * form d v := by
  by_cases hy : p.2.1 = 0
  · have hz : p.2.2 ≠ 0 := by
      intro hz
      have hx : p.1 = 0 := by
        simp [form, hy] at hpq
        exact hpq
      exact hp (Prod.ext hx (Prod.ext hy hz))
    refine ⟨p.2.2, fun v => v.1 * p.2.2 - v.2.2 * p.1, hz, ?_, ?_⟩
    · intro u v
      simp only [Prod.fst_add, Prod.snd_add]
      ring
    · intro v hv
      unfold form at hpq ⊢
      unfold polar at hv
      linear_combination v.2.2 ^ 2 * hpq - v.2.2 * p.2.2 * hv
  · refine ⟨p.2.1, fun v => v.1 * p.2.1 - v.2.1 * p.1, hy, ?_, ?_⟩
    · intro u v
      simp only [Prod.fst_add, Prod.snd_add]
      ring
    · intro v hv
      unfold form at hpq ⊢
      unfold polar at hv
      linear_combination v.2.1 ^ 2 * hpq - v.2.1 * p.2.1 * hv

lemma scaled (t s q : ℤ) (ht : t ≠ 0) (he : s ^ 2 = t ^ 2 * q) :
    ∃ m : ℤ, s = t * m ∧ q = m ^ 2 := by
  obtain ⟨m, hm⟩ := (Int.pow_dvd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
    (show t ^ 2 ∣ s ^ 2 from ⟨q, he⟩)
  rw [hm, mul_pow] at he
  exact ⟨m, hm, (mul_left_cancel₀ (pow_ne_zero 2 ht) he).symm⟩

/-- Pair an arbitrary lattice point with one nonzero displacement v.
The factor m is the same for all three coordinate tests below. -/
lemma pair (hi : Function.Involutive T) (h : ∀ x, form d (T x) = form d x)
    {p w : Triple} (hp : p ≠ 0) (hpf : T p = p) (hpq : form d p = 0)
    (hw : T w = w) (hc : IsCoprime (form d w) d) (y : Triple) :
    ∃ m : ℤ, form d (y - T y) = m ^ 2 ∧
      ∀ x, ∃ n : ℤ, polar d x (y - T y) = m * n ∧ d ∣ n ^ 2 := by
  obtain ⟨t, L, ht, hadd, hs⟩ := split hp hpq
  obtain ⟨m, hm, hmq⟩ := scaled _ _ _ ht (hs _ (orthog h hpf y))
  refine ⟨m, hmq, fun x => ?_⟩
  obtain ⟨n, hn, hnq⟩ := scaled _ _ _ ht (hs _ (orthog h hpf x))
  refine ⟨n, ?_, hnq ▸ level h hw hc x⟩
  have hx := orthog h hpf x
  have hy := orthog h hpf y
  have e : polar d ((x - T x) + (y - T y)) p = 0 := by
    simp only [polar, Prod.fst_add, Prod.snd_add] at hx hy ⊢
    linear_combination hx + hy
  have es := hs _ e
  rw [hadd, hn, hm] at es
  have et := polar_map h x y
  have eu := polar_map h x (T y)
  rw [hi y] at eu
  apply mul_left_cancel₀ (show (2 : ℤ) * t ^ 2 ≠ 0 from
    mul_ne_zero (by decide) (pow_ne_zero 2 ht))
  simp only [form, polar, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    at es et eu hnq hmq ⊢
  linear_combination -es - t ^ 2 * hnq - t ^ 2 * hmq - t ^ 2 * et + t ^ 2 * eu

lemma common_square {a b : ℤ} (ha : d ∣ a ^ 2) (hb : d ∣ b ^ 2) :
    d ∣ (Int.gcd a b : ℤ) ^ 2 := by
  have hab : d ∣ a * b := by
    apply (Int.pow_dvd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
    rw [mul_pow, sq d]
    exact mul_dvd_mul ha hb
  rw [Int.gcd_eq_gcd_ab]
  generalize Int.gcdA a b = u
  generalize Int.gcdB a b = v
  rw [show (a * u + b * v) ^ 2 = a ^ 2 * u ^ 2 + b ^ 2 * v ^ 2 +
    a * b * (2 * u * v) by ring]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _))
    (dvd_mul_of_dvd_left hab _)

lemma arithmetic (hd : 0 < d) {A B C : ℤ}
    (hA : d ∣ A ^ 2) (hB : d ∣ B ^ 2) (hC : d ∣ C ^ 2)
    (eq : 4 * d = d * A ^ 2 + 4 * B * C) :
    ∃ m : ℤ, d = m ^ 2 ∨ (Odd m ∧ d = 2 * m ^ 2) := by
  let g : ℤ := Int.gcd A (Int.gcd B C : ℤ)
  have hg : d ∣ g ^ 2 := common_square hA (common_square hB hC)
  obtain ⟨a, ha⟩ : g ∣ A := Int.gcd_dvd_left _ _
  obtain ⟨b, hb⟩ : g ∣ B := dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _)
  obtain ⟨c, hc⟩ : g ∣ C := dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _)
  obtain ⟨k, hk⟩ := hg
  have e : 4 = k * (d * a ^ 2 + 4 * b * c) := by
    apply mul_left_cancel₀ hd.ne'
    rw [← mul_assoc, ← hk]
    rw [ha, hb, hc] at eq
    linear_combination eq
  have hkp : 0 < k := by
    have hn : k ≠ 0 := by intro h0; rw [h0, zero_mul] at e; contradiction
    have hpos : 0 ≤ d * k := hk ▸ sq_nonneg g
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right hpos hd) (Ne.symm hn)
  have hk4 : k ≤ 4 := Int.le_of_dvd (by decide) ⟨_, e⟩
  have cases : k = 1 ∨ k = 2 ∨ k = 4 := by
    generalize d * a ^ 2 + 4 * b * c = r at e
    by_cases h3 : k = 3
    · rw [h3] at e
      omega
    omega
  rcases cases with rfl | rfl | rfl
  · exact ⟨g, Or.inl (by simpa using hk.symm)⟩
  · obtain ⟨m, hm⟩ := (Int.even_pow.mp
      (show Even (g ^ 2) from ⟨d, by rw [hk]; ring⟩)).1
    rw [hm] at hk
    have hdm : d = 2 * m ^ 2 := by linarith only [hk]
    refine ⟨m, Or.inr ⟨?_, hdm⟩⟩
    apply Int.not_even_iff_odd.mp
    rintro ⟨j, hj⟩
    rw [hdm, hj] at e
    have bad : 1 = 2 * (2 * j ^ 2 * a ^ 2 + b * c) := by
      linarith only [e]
    omega
  · obtain ⟨m, _, h⟩ := scaled 2 g d (by decide) (by linarith only [hk])
    exact ⟨m, Or.inl h⟩

lemma necessity (hd : 0 < d) (h : HasSplitInvolution d) :
    ∃ m : ℤ, d = m ^ 2 ∨ (Odd m ∧ d = 2 * m ^ 2) := by
  obtain ⟨T, hi, he, ⟨y, hy⟩, ⟨p, hp, hpf, hpq⟩, w, _, _, _, hw, hc⟩ := h
  obtain ⟨m, hq, hm⟩ := pair hi he hp hpf hpq hw hc y
  have hne : y - T y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
  obtain ⟨A, hA, hAd⟩ := hm (1, 0, 0)
  obtain ⟨B, hB, hBd⟩ := hm (0, 1, 0)
  obtain ⟨C, hC, hCd⟩ := hm (0, 0, 1)
  generalize y - T y = v at hne hA hB hC hq
  simp only [polar, mul_zero, mul_one, zero_mul, one_mul, zero_add, add_zero] at hA hB hC
  have hm0 : m ≠ 0 := by
    intro ez
    simp only [ez, zero_mul, mul_eq_zero, hd.ne', OfNat.ofNat_ne_zero, false_or] at hA hB hC
    exact hne (Prod.ext hA (Prod.ext hC hB))
  apply arithmetic hd hAd hBd hCd
  apply mul_left_cancel₀ (pow_ne_zero 2 hm0)
  unfold form at hq
  linear_combination -4 * d * hq + d * (2 * v.1 + m * A) * hA +
    4 * d * v.2.1 * hB + 4 * m * B * hC

/-- A lattice reflection with normal (a,1,c) and integral covector (A,B,C). -/
def mirror (a c A B C : ℤ) : Triple →+ Triple :=
  AddMonoidHom.mk' (fun p : Triple =>
    let u := A * p.1 + B * p.2.1 + C * p.2.2
    (p.1 - u * a, p.2.1 - u, p.2.2 - u * c)) (by
      intro p r
      apply Prod.ext
      · simp only [Prod.fst_add, Prod.snd_add]
        ring
      · apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring)

lemma mirror_apply (a c A B C : ℤ) (p : Triple) :
    mirror a c A B C p =
      (p.1 - (A * p.1 + B * p.2.1 + C * p.2.2) * a,
       p.2.1 - (A * p.1 + B * p.2.1 + C * p.2.2),
       p.2.2 - (A * p.1 + B * p.2.1 + C * p.2.2) * c) := rfl

lemma mirror_fixed (a c A B C : ℤ) (p : Triple)
    (h : A * p.1 + B * p.2.1 + C * p.2.2 = 0) : mirror a c A B C p = p := by
  simp [mirror_apply, h]

lemma twice (a c A B C : ℤ) (h : A * a + B + C * c = 2) :
    Function.Involutive (mirror a c A B C) := by
  intro p
  rw [mirror_apply, mirror_apply]
  generalize hu : A * p.1 + B * p.2.1 + C * p.2.2 = u
  have e : A * (p.1 - u * a) + B * (p.2.1 - u) + C * (p.2.2 - u * c) = -u := by
    linear_combination hu - u * h
  simp only [e]
  apply Prod.ext
  · ring
  · apply Prod.ext <;> ring

lemma preserves (q a c A B C : ℤ) (h : a ^ 2 + d * c = q)
    (hA : 2 * a = q * A) (hB : d * c = q * B) (hC : d = q * C) (p : Triple) :
    form d (mirror a c A B C p) = form d p := by
  rw [mirror_apply]
  generalize hu : A * p.1 + B * p.2.1 + C * p.2.2 = u
  simp only [form]
  linear_combination u ^ 2 * h - u * p.1 * hA - u * p.2.1 * hB - u * p.2.2 * hC -
    q * u * hu

/-- The parameters satisfy d = r m², r c = 1 - 9 m² and r s = 6.
The normal (3m²,1,c) then has norm m². -/
lemma construct (r m c s : ℤ) (hr : 0 < r) (hc : r * c = 1 - 9 * m ^ 2)
    (hs : r * s = 6) (hz : 0 < -c - s) : HasSplitInvolution (r * m ^ 2) := by
  let a := 3 * m ^ 2
  let T := mirror a c 6 (r * c) r
  refine ⟨T, twice _ _ _ _ _ ?_, preserves (m ^ 2) _ _ _ _ _ ?_ ?_ ?_ ?_, ?_, ?_, ?_⟩
  · unfold a
    linear_combination 2 * hc
  · unfold a
    linear_combination m ^ 2 * hc
  · unfold a
    ring
  · ring
  · ring
  · refine ⟨(0, 0, 1), ?_⟩
    intro h
    have e := congrArg (fun t : Triple => t.2.1) h
    simp [T, mirror_apply] at e
    omega
  · refine ⟨(r * (a + m), r, -6 * (a + m) - r * c), ?_, mirror_fixed _ _ _ _ _ _ ?_, ?_⟩
    · intro h
      exact hr.ne' (congrArg (fun t : Triple => t.2.1) h)
    · ring
    · simp only [form, a]
      linear_combination -r ^ 2 * m ^ 2 * hc
  · refine ⟨(1, 1, -c - s), zero_lt_one, zero_lt_one, hz, mirror_fixed _ _ _ _ _ _ ?_, ?_⟩
    · linear_combination -hs
    · refine ⟨1, c + s, ?_⟩
      simp only [form]
      ring

lemma sufficiency (hd : 0 < d) (h : ∃ m : ℤ, d = m ^ 2 ∨ (Odd m ∧ d = 2 * m ^ 2)) :
    HasSplitInvolution d := by
  obtain ⟨m, h | ⟨⟨j, hj⟩, h⟩⟩ := h
  · rw [h] at hd ⊢
    simpa only [one_mul] using
      construct 1 m (1 - 9 * m ^ 2) 6 (by decide) (by ring) (by decide) (by omega)
  · rw [h] at hd ⊢
    have e : 2 * (-18 * j ^ 2 - 18 * j - 4) = 1 - 9 * m ^ 2 := by rw [hj]; ring
    exact construct 2 m (-18 * j ^ 2 - 18 * j - 4) 3 (by decide) e (by decide) (by omega)

end SplitPlane

theorem OMA.solution : type_of% @OMA.S_mo_508282.main := by
  intro d hd
  exact ⟨SplitPlane.necessity hd, SplitPlane.sufficiency hd⟩
