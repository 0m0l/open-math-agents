import FormalConjectures.ErdosProblems.«66»
import Mathlib

/-!
# Erdos Problem 66: prescribed logarithmic limits for additive representations

Answer to Erdos problem 66 (https://www.erdosproblems.com/66): for every prescribed real
`c > 0` there is an infinite set `A` of positive integers with
`#{(a, b) in A x A : a + b = n} / log n -> c`; taking `c = 1` settles the question.

Source: https://github.com/F1Justin/MathLab, `papers/editions/erdos-66-limit/lean`
(MIT License, Copyright (c) 2026 Chengyi Fang), Palomar Registry entry
PALOMAR-2026-12-14-000045, https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-14-000045
(theorem `Erdos66.erdos_66` of that development). The development was written by Chengyi Fang
with OpenAI Codex; this file only flattens its 198 modules into one file for the checker, using the
author's own Lean 4.33.1 port (`research/index/erdos-66-limit/recheck/port/compat.patch`), renames
its `erdos_66` to `erdos_66_proof` to avoid the clash with the upstream declaration, and replaces
the single `attribute [instance]` line by explicit instances. All mathematics is the author's.
-/

section F0


/-!
Section 2. Integral quadratic steps. A rational square in a quadratic extension
comes either from the base or from the new square class. The proof by norm and
coordinates works in integral orders, without passing to fraction fields.
-/

section

namespace Erdos66.Radicals

open QuadraticAlgebra

def NoSquare (R : Type*) [CommRing R] (n : ℕ) : Prop :=
  ∀ x y : R, y ≠ 0 → x ^ 2 ≠ (n : R) * y ^ 2

abbrev Adjoin (R : Type*) [CommRing R] (n : ℕ) := QuadraticAlgebra R (n : R) 0

variable {R : Type*} [CommRing R] {n m : ℕ}

theorem generator_sq (R : Type*) [CommRing R] (n : ℕ) :
    (QuadraticAlgebra.omega : Adjoin R n) ^ 2 = (n : Adjoin R n) := by
  rw [sq, omega_mul_omega_eq_algebraMap]
  simp

def qEval {F : Type*} [CommRing F] (φ : R →+* F) (r : F) (hr : r ^ 2 = (n : F)) :
    Adjoin R n →+* F where
  toFun x := φ x.re + r * φ x.im
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp only [re_add, im_add, map_add]; ring
  map_mul' x y := by
    simp only [re_mul, im_mul, map_mul, map_add, map_zero, map_natCast]
    rw [← hr]
    ring

variable [IsDomain R]

theorem norm_eq_zero (hn : NoSquare R n) (x : Adjoin R n) : x.norm = 0 ↔ x = 0 := by
  constructor
  · intro he
    simp only [norm_def, zero_mul, add_zero, sub_eq_zero, mul_assoc] at he
    have hi : x.im = 0 := by
      by_contra h
      exact hn x.re x.im h (by simpa only [sq] using he)
    rw [hi, zero_mul, mul_zero, mul_self_eq_zero] at he
    exact QuadraticAlgebra.ext he hi
  · rintro rfl
    exact QuadraticAlgebra.norm_zero

theorem domain (hn : NoSquare R n) : IsDomain (Adjoin R n) := by
  let : NoZeroDivisors (Adjoin R n) := ⟨by
    intro x y h
    have hh := congrArg QuadraticAlgebra.norm h
    rwa [map_mul, QuadraticAlgebra.norm_zero, mul_eq_zero, norm_eq_zero hn, norm_eq_zero hn] at hh⟩
  exact NoZeroDivisors.to_isDomain _

theorem descend [CharZero R] (hn : NoSquare R n) (hm : NoSquare R m)
    (hnm : NoSquare R (n * m)) : NoSquare (Adjoin R n) m := by
  intro x y hy he
  have ht : y.norm ≠ 0 := mt (norm_eq_zero hn y).mp hy
  let z := x * star y
  have hz : z ^ 2 = algebraMap R (Adjoin R n) ((m : R) * y.norm ^ 2) := by
    rw [map_mul, map_natCast, map_pow, algebraMap_norm_eq_mul_star,
      mul_pow, mul_pow, he, mul_assoc]
  have hr := congrArg QuadraticAlgebra.re hz
  have hi := congrArg QuadraticAlgebra.im hz
  simp only [sq, re_mul, algebraMap_re, mul_assoc] at hr
  simp only [sq, im_mul, algebraMap_im, zero_mul, add_zero] at hi
  have h2 : (2 : R) * (z.re * z.im) = 0 := by
    rw [mul_comm z.im] at hi
    exact (two_mul _).trans hi
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left two_ne_zero) with h | h
  · apply hnm ((n : R) * z.im) y.norm ht
    rw [h, zero_mul, zero_add] at hr
    rw [Nat.cast_mul, sq, sq]
    calc
      _ = (n : R) * ((n : R) * (z.im * z.im)) := by ring
      _ = _ := by rw [hr, mul_assoc]
  · apply hm z.re y.norm ht
    simpa only [h, mul_zero, add_zero, sq] using hr

end Erdos66.Radicals
end
end F0
section F1


/-!
Section 2. Coordinate bounds for integral orders. The kernel lower bound follows
by iterating the quadratic norm. No choice of a geometry-of-numbers constant is needed.
-/

section

namespace Erdos66.Radicals

def Box {R J : Type*} [AddCommGroup R] (e : R ≃+ (J → ℤ)) (x : R) (B : ℕ) : Prop :=
  ∀ j, |e x j| ≤ (B : ℤ)

namespace Box

variable {R J : Type*} [CommRing R] {e : R ≃+ (J → ℤ)} {x y : R} {B D : ℕ}

theorem mono (h : Box e x B) (hle : B ≤ D) : Box e x D :=
  fun j ↦ (h j).trans (Int.ofNat_le.mpr hle)

theorem add (h : Box e x B) (g : Box e y D) : Box e (x + y) (B + D) := by
  intro j
  rw [map_add, Pi.add_apply, Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (h j) (g j))

theorem neg (h : Box e x B) : Box e (-x) B := by
  intro j
  rw [map_neg, Pi.neg_apply, abs_neg]
  exact h j

theorem sub (h : Box e x B) (g : Box e y D) : Box e (x - y) (B + D) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem scale (h : Box e x B) (n : ℕ) : Box e (n * x) (n * B) := by
  intro j
  rw [← nsmul_eq_mul, map_nsmul, Pi.smul_apply, nsmul_eq_mul, abs_mul,
    abs_of_nonneg (Int.natCast_nonneg n), Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (h j) (Int.natCast_nonneg _)

end Box

structure Model where
  R : Type
  J : Type
  [ring : CommRing R]
  [dom : IsDomain R]
  [cz : CharZero R]
  [ft : Fintype J]
  [ne : Nonempty J]
  e : R ≃+ (J → ℤ)
  C : ℕ
  hC : 1 ≤ C
  mul : ∀ {x y : R} {B D : ℕ}, Box e x B → Box e y D → Box e (x * y) (C * B * D)
  small : ∀ {p : ℕ} (φ : R →+* ZMod p) {x : R} {B : ℕ},
    Box e x B → φ x = 0 → (C * B) ^ Fintype.card J < p → x = 0

instance (M : Model) : CommRing M.R := M.ring
instance (M : Model) : IsDomain M.R := M.dom
instance (M : Model) : CharZero M.R := M.cz
instance (M : Model) : Fintype M.J := M.ft
instance (M : Model) : Nonempty M.J := M.ne

namespace Model

def Splits (M : Model) (p : ℕ) : Prop :=
  ∃ ev : M.J → M.R →+* ZMod p,
    ∀ x : M.R, (∀ j, ev j x = 0) → ∀ b, (M.e x b : ZMod p) = 0

def integerCoords : ℤ ≃+ (Unit → ℤ) where
  toFun x _ := x
  invFun f := f ()
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem small_int {p : ℕ} {x : ℤ} (hx : |x| < (p : ℤ)) (hz : (x : ZMod p) = 0) :
    x = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hz)
  rw [abs_lt] at hx
  omega

def integers : Model where
  R := ℤ
  J := Unit
  e := integerCoords
  C := 1
  hC := le_rfl
  mul := by
    intro x y B D hx hy j
    change |x * y| ≤ ((1 * B * D : ℕ) : ℤ)
    rw [abs_mul, one_mul, Nat.cast_mul]
    exact mul_le_mul (hx j) (hy j) (abs_nonneg _) (Int.natCast_nonneg _)
  small := by
    intro p φ x B hx hz hp
    simp only [one_mul, Fintype.card_unit, pow_one] at hp
    apply small_int (p := p) ((hx ()).trans_lt (Int.ofNat_lt.mpr hp))
    exact (eq_intCast φ x).symm.trans hz

theorem integers_split (p : ℕ) : integers.Splits p := by
  exact ⟨fun _ ↦ Int.castRingHom (ZMod p), fun _ h _ ↦ h ()⟩

variable (M : Model) (n : ℕ)

def quadCoords : Adjoin M.R n ≃+ (Bool × M.J → ℤ) where
  toFun x j := if j.1 then M.e x.im j.2 else M.e x.re j.2
  invFun f := ⟨M.e.symm (fun j ↦ f (false, j)), M.e.symm (fun j ↦ f (true, j))⟩
  left_inv x := by ext <;> simp
  right_inv f := by
    funext ⟨a, j⟩
    cases a <;> simp
  map_add' x y := by
    funext ⟨a, j⟩
    cases a <;> simp

theorem quad_box {x : Adjoin M.R n} {B : ℕ} :
    Box (M.quadCoords n) x B ↔ Box M.e x.re B ∧ Box M.e x.im B := by
  constructor
  · intro h
    exact ⟨fun j ↦ h (false, j), fun j ↦ h (true, j)⟩
  · rintro ⟨h, g⟩ ⟨a, j⟩
    cases a
    · exact h j
    · exact g j

def quadC : ℕ := (n + 2) * M.C

theorem quadC_le : M.C ≤ M.quadC n :=
  Nat.le_mul_of_pos_left _ (by omega : 0 < n + 2)

theorem quad_mul {x y : Adjoin M.R n} {B D : ℕ}
    (hx : Box (M.quadCoords n) x B) (hy : Box (M.quadCoords n) y D) :
    Box (M.quadCoords n) (x * y) (M.quadC n * B * D) := by
  obtain ⟨xr, xi⟩ := (M.quad_box n).mp hx
  obtain ⟨yr, yi⟩ := (M.quad_box n).mp hy
  rw [quad_box, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, zero_mul,
    add_zero, mul_assoc (n : M.R)]
  constructor
  · apply ((M.mul xr yr).add ((M.mul xi yi).scale n)).mono
    unfold quadC
    ring_nf
    omega
  · apply ((M.mul xr yi).add (M.mul xi yr)).mono
    unfold quadC
    ring_nf
    omega

theorem quad_small (hn : NoSquare M.R n) {p : ℕ} (φ : Adjoin M.R n →+* ZMod p)
    {x : Adjoin M.R n} {B : ℕ} (hx : Box (M.quadCoords n) x B)
    (hz : φ x = 0) (hp : (M.quadC n * B) ^ Fintype.card (Bool × M.J) < p) : x = 0 := by
  obtain ⟨xr, xi⟩ := (M.quad_box n).mp hx
  have hnorm : Box M.e x.norm (M.quadC n * B * B) := by
    rw [QuadraticAlgebra.norm_def, zero_mul, zero_mul, add_zero, mul_assoc (n : M.R)]
    apply ((M.mul xr xr).sub ((M.mul xi xi).scale n)).mono
    unfold quadC
    ring_nf
    omega
  apply (norm_eq_zero hn x).mp
  apply M.small (φ.comp (algebraMap M.R _)) hnorm
  · rw [RingHom.comp_apply, QuadraticAlgebra.algebraMap_norm_eq_mul_star, map_mul, hz, zero_mul]
  · rw [Fintype.card_prod, Fintype.card_bool, pow_mul] at hp
    refine lt_of_le_of_lt (Nat.pow_le_pow_left ?_ _) hp
    calc
      _ ≤ M.quadC n * (M.quadC n * B * B) := Nat.mul_le_mul_right _ (M.quadC_le n)
      _ = _ := by ring

def extend (hn : NoSquare M.R n) : Model where
  R := Adjoin M.R n
  J := Bool × M.J
  dom := domain hn
  e := M.quadCoords n
  C := M.quadC n
  hC := M.hC.trans (M.quadC_le n)
  mul := M.quad_mul n
  small := M.quad_small n hn

end Model

end Erdos66.Radicals
end
end F1
section F2


/-!
Section 2. A short box injects into the prime field by the kernel bound.
Cauchy–Davenport applied to its iterated sums gives bounded lifts of every residue.
-/

section

namespace Erdos66.Radicals.Model

open Finset
open scoped Pointwise

abbrev D (M : Model) := Fintype.card M.J

theorem dim_pos (M : Model) : 0 < M.D := Fintype.card_pos

def coverC (M : Model) : ℕ := 2 * (2 * M.C) ^ M.D

theorem coverC_pos (M : Model) : 0 < M.coverC :=
  Nat.mul_pos (by decide) (pow_pos (Nat.mul_pos (by decide) M.hC) _)

variable {M : Model} {p N : ℕ}

theorem short_box (φ : M.R →+* ZMod p) (hp : (M.C * N) ^ M.D < p) :
    ∃ s : Finset (ZMod p), s.card = N ^ M.D ∧
      ∀ x ∈ s, ∃ y : M.R, φ y = x ∧ Box M.e y N := by
  classical
  let lift : (M.J → Fin N) → M.R := fun a ↦ M.e.symm (fun j ↦ (a j).val)
  have coord (a : M.J → Fin N) (j : M.J) : M.e (lift a) j = (a j).val := by
    simp [lift]
  have hinj : Function.Injective (φ ∘ lift) := by
    intro a b hab
    have hbox : Box M.e (lift a - lift b) N := by
      intro j
      rw [map_sub, Pi.sub_apply, coord, coord, abs_le]
      have ha := (a j).isLt
      have hb := (b j).isLt
      omega
    have hh := M.small φ hbox (by rw [map_sub]; exact sub_eq_zero.mpr hab) hp
    have he := sub_eq_zero.mp hh
    funext j
    apply Fin.ext
    exact Int.ofNat_inj.mp (by rw [← coord, ← coord, he])
  refine ⟨univ.image (φ ∘ lift), ?_, ?_⟩
  · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fun, Fintype.card_fin]
  · intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    refine ⟨lift a, rfl, ?_⟩
    intro j
    rw [coord, abs_of_nonneg (Int.natCast_nonneg _)]
    exact Int.ofNat_le.mpr (a j).isLt.le

theorem sum_boxes [Fact p.Prime] (φ : M.R →+* ZMod p)
    (hp : (M.C * N) ^ M.D < p) (hN : 2 ≤ N) (i : ℕ) :
    ∃ s : Finset (ZMod p), s.Nonempty ∧ min p (i * (N ^ M.D - 1) + 1) ≤ s.card ∧
      ∀ x ∈ s, ∃ y : M.R, φ y = x ∧ Box M.e y (i * N) := by
  classical
  obtain ⟨t, hcard, hbox⟩ := short_box φ hp
  have hpow := hN.trans (Nat.le_self_pow M.dim_pos.ne' N)
  have ht : t.Nonempty := card_pos.mp (by omega)
  induction i with
  | zero =>
    refine ⟨{0}, singleton_nonempty _, by simp, ?_⟩
    intro x hx
    have he : x = 0 := mem_singleton.mp hx
    exact ⟨0, by simp [he], by intro j; simp⟩
  | succ i ih =>
    obtain ⟨s, hs, hc, hl⟩ := ih
    refine ⟨s + t, add_nonempty.mpr ⟨hs, ht⟩, ?_, ?_⟩
    · refine le_trans ?_ (ZMod.cauchy_davenport Fact.out hs ht)
      rw [hcard, Nat.succ_mul]
      omega
    · intro x hx
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hx
      obtain ⟨a, ha, hba⟩ := hl u hu
      obtain ⟨b, hb, hbb⟩ := hbox v hv
      rw [Nat.succ_mul]
      exact ⟨a + b, by rw [map_add, ha, hb], hba.add hbb⟩

theorem cover [Fact p.Prime] (φ : M.R →+* ZMod p)
    (hp : (M.C * N) ^ M.D < p) (hp' : p ≤ (2 * M.C * N) ^ M.D)
    (hN : 2 ≤ N) (x : ZMod p) :
    ∃ y : M.R, φ y = x ∧ Box M.e y (M.coverC * N) := by
  obtain ⟨s, _, hc, hl⟩ := sum_boxes φ hp hN M.coverC
  have hpow := hN.trans (Nat.le_self_pow M.dim_pos.ne' N)
  have hu : p ≤ M.coverC * (N ^ M.D - 1) + 1 := by
    refine hp'.trans ?_
    rw [mul_pow, coverC, mul_comm 2 ((2 * M.C) ^ M.D), mul_assoc]
    exact le_trans (Nat.mul_le_mul_left _ (show N ^ M.D ≤ 2 * (N ^ M.D - 1) by omega))
      (Nat.le_succ _)
  rw [min_eq_left hu] at hc
  have he : s = univ := by
    apply s.eq_univ_of_card
    exact le_antisymm (card_le_univ _) (by rwa [ZMod.card])
  exact hl x (by rw [he]; exact mem_univ _)

theorem width (M : Model) (B : ℕ) (hB : 2 ≤ B) (hp : (M.C * B) ^ M.D < p) :
    ∃ N : ℕ, B ≤ N ∧ (M.C * N) ^ M.D < p ∧ p ≤ (2 * M.C * N) ^ M.D := by
  have h : ∃ i : ℕ, (M.C * (B + i + 1)) ^ M.D ≥ p := by
    refine ⟨p, ?_⟩
    exact le_trans (by omega : p ≤ B + p + 1)
      ((Nat.le_mul_of_pos_left _ M.hC).trans (Nat.le_self_pow M.dim_pos.ne' _))
  let i := Nat.find h
  have hmin : p ≤ (M.C * (B + i + 1)) ^ M.D := Nat.find_spec h
  refine ⟨B + i, Nat.le_add_right _ _, ?_, hmin.trans (Nat.pow_le_pow_left ?_ _)⟩
  · by_cases hi : i = 0
    · simpa [hi] using hp
    · have he : i - 1 < Nat.find h := by change i - 1 < i; omega
      have hn := lt_of_not_ge (Nat.find_min h he)
      rwa [show B + (i - 1) + 1 = B + i by omega] at hn
  · rw [mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)

end Erdos66.Radicals.Model
end
end F2
section F3


/-!
Section 2. Choose a minimum-energy lift, resolving ties by the same
translation-invariant order in every coset. An integral midpoint is then
the chosen lift of its own residue.
-/

section

namespace Erdos66.Radicals.Model

open Finset

def energy (M : Model) (x : M.R) : ℤ := ∑ j, M.e x j ^ 2

noncomputable def key (M : Model) (x : M.R) : Lex (Fin M.D → ℤ) :=
  toLex (M.e x ∘ (Fintype.equivFin M.J).symm)

theorem key_add (M : Model) (x y : M.R) : M.key (x + y) = M.key x + M.key y := by
  unfold key
  rw [map_add]
  rfl

theorem key_inj (M : Model) : Function.Injective M.key := by
  intro x y he
  apply M.e.injective
  funext j
  have h := congrFun (congrArg ofLex he) (Fintype.equivFin M.J j)
  simpa [key] using h

variable {M : Model} {p N B : ℕ}

theorem energy_bound {x : M.R} (hx : Box M.e x B) :
    M.energy x ≤ (M.D : ℤ) * B ^ 2 := by
  have hh (j : M.J) (_ : j ∈ (univ : Finset M.J)) : M.e x j ^ 2 ≤ (B : ℤ) ^ 2 :=
    sq_le_sq.mpr ((hx j).trans (le_abs_self _))
  simpa only [energy, D, nsmul_eq_mul, card_univ] using univ.sum_le_card_nsmul _ _ hh

theorem energy_box {x : M.R} (hx : M.energy x ≤ (M.D : ℤ) * B ^ 2) :
    Box M.e x (M.D * B) := by
  intro j
  have h : M.e x j ^ 2 ≤ M.energy x :=
    single_le_sum (f := fun j ↦ M.e x j ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ j)
  apply abs_le_of_sq_le_sq _ (Int.natCast_nonneg _)
  rw [Nat.cast_mul, mul_pow]
  have hd : (1 : ℤ) ≤ M.D := Int.ofNat_le.mpr M.dim_pos
  exact (h.trans hx).trans (mul_le_mul_of_nonneg_right
    (by nlinarith : (M.D : ℤ) ≤ M.D ^ 2) (sq_nonneg _))

theorem min_lift (φ : M.R →+* ZMod p) (a : ZMod p)
    (hc : ∃ x : M.R, φ x = a ∧ Box M.e x B) :
    ∃ y : M.R, φ y = a ∧ Box M.e y (M.D * B) ∧
      ∀ x : M.R, φ x = a → M.energy y ≤ M.energy x ∧
        (M.energy y = M.energy x → M.key y ≤ M.key x) := by
  classical
  let S := (Fintype.piFinset (fun _ : M.J ↦
    Finset.Icc (-((M.D * B : ℕ) : ℤ)) ((M.D * B : ℕ) : ℤ))).image M.e.symm
  let T := S.filter (fun x ↦ φ x = a)
  have memT {x : M.R} (ha : φ x = a) (hb : M.energy x ≤ (M.D : ℤ) * B ^ 2) :
      x ∈ T := by
    refine mem_filter.mpr ⟨mem_image.mpr ⟨M.e x, ?_, M.e.symm_apply_apply _⟩, ha⟩
    exact Fintype.mem_piFinset.mpr (fun j ↦ mem_Icc.mpr (abs_le.mp (energy_box hb j)))
  obtain ⟨w, hw, hbw⟩ := hc
  have hh := energy_bound hbw
  have hw' := memT hw hh
  obtain ⟨z, hz, hmin⟩ := T.exists_min_image M.energy ⟨w, hw'⟩
  let U := T.filter (fun x ↦ M.energy x = M.energy z)
  have hn : U.Nonempty := ⟨z, mem_filter.mpr ⟨hz, rfl⟩⟩
  obtain ⟨y, hy, htie⟩ := U.exists_min_image M.key hn
  obtain ⟨hyT, hyz⟩ := mem_filter.mp hy
  have hyb := hyz.le.trans ((hmin _ hw').trans hh)
  refine ⟨y, (mem_filter.mp hyT).2, energy_box hyb, ?_⟩
  intro x hx
  by_cases he : M.energy x ≤ M.energy y
  · have hxT := memT hx (he.trans hyb)
    exact ⟨hyz.le.trans (hmin _ hxT), fun heq ↦
      htie x (mem_filter.mpr ⟨hxT, heq.symm.trans hyz⟩)⟩
  · exact ⟨le_of_not_ge he, fun heq ↦ (he heq.ge).elim⟩

theorem energy_midpoint {x y m z : M.R} (h : x + y = m + m) :
    M.energy (x + (z - m)) + M.energy (y + (z - m)) =
      M.energy x + M.energy y + 2 * (M.energy z - M.energy m) := by
  unfold energy
  rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have he := congrFun (congrArg M.e h) j
  simp only [map_add, Pi.add_apply] at he
  have hy : M.e y j = M.e m j + M.e m j - M.e x j := by omega
  simp only [map_add, map_sub, Pi.add_apply, Pi.sub_apply, hy]
  ring

theorem coherent_lifts (φ : M.R →+* ZMod p)
    (hc : ∀ a, ∃ x : M.R, φ x = a ∧ Box M.e x B) :
    ∃ v : ZMod p → M.R, (∀ a, φ (v a) = a ∧ Box M.e (v a) (M.D * B)) ∧
      ∀ a b m, v a + v b = m + m → v (φ m) = m := by
  choose v hv hb hmin using fun a ↦ min_lift φ a (hc a)
  refine ⟨v, fun a ↦ ⟨hv a, hb a⟩, ?_⟩
  intro a b m hm
  let z := v (φ m)
  have hz : φ z = φ m := hv _
  have htr (u : ZMod p) : φ (v u + (z - m)) = u := by
    rw [map_add, map_sub, hv, hz, sub_self, add_zero]
  obtain ⟨ha, hta⟩ := hmin a _ (htr a)
  have hb' := (hmin b _ (htr b)).1
  obtain ⟨hzm, htz⟩ := hmin (φ m) m rfl
  change M.energy z ≤ M.energy m at hzm
  have he := energy_midpoint (z := z) hm
  have hae : M.energy (v a) = M.energy (v a + (z - m)) := by omega
  have hze : M.energy z = M.energy m := by omega
  have hka := hta hae
  have hkz : M.key z ≤ M.key m := htz hze
  rw [key_add] at hka
  have hd : 0 ≤ M.key (z - m) := le_of_add_le_add_left (by simpa using hka :
    M.key (v a) + 0 ≤ M.key (v a) + M.key (z - m))
  have hmk : M.key m ≤ M.key z := by
    simpa only [add_zero, ← key_add, add_sub_cancel] using add_le_add_right hd (M.key m)
  exact M.key_inj (le_antisymm hkz hmk)

def radius (M : Model) : ℕ := M.D * M.coverC

theorem radius_pos (M : Model) : 0 < M.radius := Nat.mul_pos M.dim_pos M.coverC_pos

theorem lifting [Fact p.Prime] (φ : M.R →+* ZMod p)
    (hp : (M.C * N) ^ M.D < p) (hp' : p ≤ (2 * M.C * N) ^ M.D) (hN : 2 ≤ N) :
    ∃ v : ZMod p → M.R, (∀ a, φ (v a) = a ∧ Box M.e (v a) (M.radius * N)) ∧
      ∀ a b m, v a + v b = m + m → v (φ m) = m := by
  simpa only [radius, mul_assoc] using coherent_lifts φ (cover φ hp hp' hN)

end Erdos66.Radicals.Model
end
end F3
section F4


/-!
Section 2. Integer base expansions and the strict signed-digit uniqueness
needed to transfer a relation from a whole lift to each digit.
-/

section

namespace Erdos66.Radicals

open Finset

def assemble {R : Type*} [CommRing R] {d : ℕ} (l : ℕ) (v : Fin d → R) : R :=
  ∑ i, ((l ^ i.val : ℕ) : R) * v i

variable {d l : ℕ}

theorem assemble_add {R : Type*} [CommRing R] (l : ℕ) (x y : Fin d → R) :
    assemble l (x + y) = assemble l x + assemble l y := by
  simp only [assemble, Pi.add_apply, mul_add, sum_add_distrib]

theorem assemble_sub {R : Type*} [CommRing R] (l : ℕ) (x y : Fin d → R) :
    assemble l (x - y) = assemble l x - assemble l y := by
  simp only [assemble, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem assemble_mul {R : Type*} [CommRing R] (l : ℕ) (x : R) (v : Fin d → R) :
    assemble l (fun i ↦ x * v i) = x * assemble l v := by
  simp only [assemble, mul_sum]
  exact sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

theorem expand_int {x : ℤ} (h0 : 0 ≤ x) (hx : x < ((l ^ d : ℕ) : ℤ)) :
    ∃ v : Fin d → ℤ, assemble l v = x ∧ ∀ i, 0 ≤ v i ∧ v i < (l : ℤ) := by
  let t : Fin (l ^ d) := ⟨x.toNat, by omega⟩
  obtain ⟨v, hv⟩ := finFunctionFinEquiv.surjective t
  refine ⟨fun i ↦ (v i).val, ?_, fun i ↦ ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (v i).isLt⟩⟩
  have he : ∑ i, (v i).val * l ^ i.val = x.toNat := congrArg Fin.val hv
  have h := congrArg (Nat.cast : ℕ → ℤ) he
  rw [Nat.cast_sum, Int.toNat_of_nonneg h0] at h
  rw [← h]
  exact sum_congr rfl fun i _ ↦ by rw [Nat.cast_mul, mul_comm]

theorem signed_zero_int (hl : 0 < l) {v : Fin d → ℤ}
    (hb : ∀ i, |v i| < (l : ℤ)) (he : assemble l v = 0) : ∀ i, v i = 0 := by
  induction d with
  | zero => exact fun i ↦ i.elim0
  | succ d ih =>
    let w := fun i : Fin d ↦ v i.succ
    have h : v 0 + (l : ℤ) * assemble l w = 0 := by
      simpa only [assemble, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, pow_zero,
        Nat.cast_one, one_mul, pow_succ', Nat.cast_mul, mul_assoc, mul_sum, w] using he
    have hdiv : (l : ℤ) ∣ v 0 := ⟨-assemble l w, by rw [mul_neg]; omega⟩
    have hz : v 0 = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv
      have hh := abs_lt.mp (hb 0)
      omega
    rw [hz, zero_add] at h
    have he' := (mul_eq_zero.mp h).resolve_left (Int.ofNat_ne_zero.mpr hl.ne')
    exact Fin.forall_fin_succ.mpr ⟨hz, ih (v := w) (fun i ↦ hb i.succ) he'⟩

namespace Model

def Digits (M : Model) (l : ℕ) (v : Fin d → M.R) : Prop :=
  ∀ i j, 0 ≤ M.e (v i) j ∧ M.e (v i) j < (l : ℤ)

variable {M : Model}

theorem assemble_coord (M : Model) (l : ℕ) (v : Fin d → M.R) (j : M.J) :
    M.e (assemble l v) j = assemble l (fun i ↦ M.e (v i) j) := by
  unfold assemble
  rw [map_sum, Finset.sum_apply]
  exact sum_congr rfl fun i _ ↦ by
    rw [← nsmul_eq_mul, map_nsmul, Pi.smul_apply, nsmul_eq_mul]

theorem expand {x : M.R} (hx : ∀ j, 0 ≤ M.e x j ∧ M.e x j < ((l ^ d : ℕ) : ℤ)) :
    ∃ v : Fin d → M.R, assemble l v = x ∧ M.Digits l v := by
  choose a ha hb using fun j ↦ expand_int (hx j).1 (hx j).2
  let v := fun i ↦ M.e.symm (fun j ↦ a j i)
  have hv (i : Fin d) (j : M.J) : M.e (v i) j = a j i := by simp [v]
  refine ⟨v, M.e.injective ?_, ?_⟩
  · funext j
    rw [assemble_coord]
    simpa only [hv] using ha j
  · intro i j
    rw [hv]
    exact hb j i

theorem signed_zero (hl : 0 < l) {v : Fin d → M.R}
    (hb : ∀ i j, |M.e (v i) j| < (l : ℤ)) (he : assemble l v = 0) : ∀ i, v i = 0 := by
  intro i
  apply M.e.injective
  funext j
  rw [map_zero, Pi.zero_apply]
  refine signed_zero_int hl (v := fun i ↦ M.e (v i) j) (fun i ↦ hb i j) ?_ i
  rw [← assemble_coord, he, map_zero, Pi.zero_apply]

theorem unique_digits (hl : 0 < l) {v w : Fin d → M.R}
    (hv : M.Digits l v) (hw : M.Digits l w) (he : assemble l v = assemble l w) : v = w := by
  have hb : ∀ i j, |M.e ((v - w) i) j| < (l : ℤ) := by
    intro i j
    rw [Pi.sub_apply, map_sub, Pi.sub_apply, abs_lt]
    have h := hv i j
    have h' := hw i j
    omega
  have hz := signed_zero hl hb (by rw [assemble_sub, he, sub_self])
  exact sub_eq_zero.mp (funext hz)

def shift (M : Model) (B : ℕ) := M.e.symm (fun _ ↦ (B : ℤ))

theorem shifted_expand {x : M.R} {B : ℕ} (hx : Box M.e x B) (hB : 2 * B < l ^ d) :
    ∃ v : Fin d → M.R, assemble l v = x + M.shift B ∧ M.Digits l v := by
  apply expand
  intro j
  simp only [shift, map_add, Pi.add_apply, AddEquiv.apply_symm_apply]
  have hj := abs_le.mp (hx j)
  omega

end Model

end Erdos66.Radicals
end
end F4
section F5


/-!
Section 2. The parity of each digit forces the integral midpoint, and the
interval containing that digit bounds the scaled difference strictly.
-/

section

namespace Erdos66.Radicals.Model

variable {M : Model} {p d l N W : ℕ}

structure Expansion (M : Model) (d l p : ℕ) where
  φ : M.R →+* ZMod p
  g : ZMod p → Fin d → M.R
  digits : ∀ a, M.Digits l (g a)
  diff : ∀ a b, φ (assemble l (g a - g b)) = a - b
  center : ∀ a b t u, a + b = t + t → M.Digits l u → g a + g b = u + u → g t = u

theorem two_ne (p : ℕ) (hp : 2 < p) : (2 : ZMod p) ≠ 0 := by
  simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp
    (Nat.not_dvd_of_pos_of_lt (by decide) hp)

theorem expansion [Fact p.Prime] (φ : M.R →+* ZMod p)
    (hp : 2 < p) (hps : (M.C * N) ^ M.D < p) (hpl : p ≤ (2 * M.C * N) ^ M.D)
    (hN : 2 ≤ N) (hl : 0 < l) (hl' : 2 * (M.radius * N) < l ^ d) :
    ∃ E : Expansion M d l p, E.φ = φ := by
  obtain ⟨v, hv, hmid⟩ := lifting φ hps hpl hN
  choose g hg hd using fun a ↦ shifted_expand (hv a).2 hl'
  let T := M.shift (M.radius * N)
  have hg' (a : ZMod p) : assemble l (g a) = v a + T := hg a
  refine ⟨⟨φ, g, hd, ?_, ?_⟩, rfl⟩
  · intro a b
    rw [assemble_sub, hg', hg', add_sub_add_right_eq_sub, map_sub, (hv a).1, (hv b).1]
  · intro a b t u hsum hu hgu
    let m := assemble l u - T
    have he : v a + v b = m + m := by
      have hh := congrArg (assemble l) hgu
      rw [assemble_add, assemble_add, hg', hg'] at hh
      calc
        _ = (v a + T + (v b + T)) - T - T := by ring
        _ = _ := by rw [hh]; unfold m; ring
    have hm : φ m = t := by
      have hh := congrArg φ he
      rw [map_add, map_add, (hv a).1, (hv b).1, hsum, ← two_mul, ← two_mul] at hh
      exact (mul_left_cancel₀ (two_ne p hp) hh).symm
    apply unique_digits hl (hd _) hu
    rw [hg', ← hm, hmid a b m he]
    exact sub_add_cancel _ _

def tag (l : ℕ) (hW : 0 < W) (x : ℤ) : Fin 2 × Fin W :=
  (⟨x.toNat % 2, Nat.mod_lt _ (by decide)⟩,
    ⟨(W * x.toNat / l) % W, Nat.mod_lt _ hW⟩)

theorem tag_eq (hl : 0 < l) (hW : 0 < W) {x y : ℤ}
    (hx : 0 ≤ x ∧ x < (l : ℤ)) (hy : 0 ≤ y ∧ y < (l : ℤ))
    (h : tag l hW x = tag l hW y) :
    |(W : ℤ) * (x - y)| < (l : ℤ) ∧
      ∃ z : ℤ, x + y = z + z ∧ 0 ≤ z ∧ z < (l : ℤ) := by
  have he : x.toNat % 2 = y.toNat % 2 := congrArg (fun t ↦ t.1.val) h
  have hf : (W * x.toNat / l) % W = (W * y.toNat / l) % W :=
    congrArg (fun t ↦ t.2.val) h
  have bnd {z : ℤ} (hz : z < (l : ℤ)) : W * z.toNat / l < W :=
    (Nat.div_lt_iff_lt_mul hl).mpr (Nat.mul_lt_mul_of_pos_left (by omega) hW)
  rw [Nat.mod_eq_of_lt (bnd hx.2), Nat.mod_eq_of_lt (bnd hy.2)] at hf
  constructor
  · have ha := Nat.mod_add_div (W * x.toNat) l
    have hb := Nat.mod_add_div (W * y.toNat) l
    rw [hf] at ha
    have ha' := Nat.mod_lt (W * x.toNat) hl
    have hb' := Nat.mod_lt (W * y.toNat) hl
    have hc : |((W * x.toNat : ℕ) : ℤ) - ((W * y.toNat : ℕ) : ℤ)| < (l : ℤ) := by
      rw [abs_lt]
      omega
    rw [Nat.cast_mul, Nat.cast_mul, Int.toNat_of_nonneg hx.1, Int.toNat_of_nonneg hy.1,
      ← mul_sub] at hc
    exact hc
  · exact ⟨(x + y) / 2, by omega, by omega, by omega⟩

namespace Expansion

def pre (E : Expansion M d l p) (hW : 0 < W) (a : ZMod p) :
    Fin d → M.J → Fin 2 × Fin W :=
  fun i j ↦ tag l hW (M.e (E.g a i) j)

theorem pre_eq (E : Expansion M d l p) (hl : 0 < l) (hW : 0 < W)
    {a b t : ZMod p} (hs : a + b = t + t) (h : E.pre hW a = E.pre hW b) :
    (∀ i j, |(W : ℤ) * M.e ((E.g a - E.g b) i) j| < (l : ℤ)) ∧
      E.g a + E.g b = E.g t + E.g t := by
  have hh (i : Fin d) (j : M.J) := tag_eq hl hW (E.digits a i j) (E.digits b i j)
    (congrFun (congrFun h i) j)
  constructor
  · intro i j
    rw [Pi.sub_apply, map_sub, Pi.sub_apply]
    exact (hh i j).1
  · choose z hz h0 hb using fun i j ↦ (hh i j).2
    let u := fun i ↦ M.e.symm (z i)
    have hu (i : Fin d) : M.e (u i) = z i := M.e.apply_symm_apply _
    have hd : M.Digits l u := by
      intro i j
      rw [hu]
      exact ⟨h0 i j, hb i j⟩
    have he : E.g a + E.g b = u + u := by
      funext i
      apply M.e.injective
      funext j
      simp only [Pi.add_apply, map_add, hu]
      exact hz i j
    rw [E.center a b t u hs hd he]
    exact he

end Expansion

end Erdos66.Radicals.Model
end
end F5
section F6


/-!
Section 2. A congruence involving a fixed pair of multipliers becomes
a relation in the order, and then a relation in each digit separately.
-/

section

namespace Erdos66.Radicals.Model

open Finset

variable {M : Model} {p d l N K H W : ℕ}

theorem sum_box {v : Fin d → M.R} (hv : ∀ i, Box M.e (v i) H) :
    Box M.e (∑ i, v i) (d * H) := by
  intro j
  rw [map_sum, Finset.sum_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [nsmul_eq_mul, card_univ, Fintype.card_fin, Nat.cast_mul] using
    univ.sum_le_card_nsmul (fun i ↦ |M.e (v i) j|) (H : ℤ) (fun i _ ↦ hv i j)

theorem assemble_box (hl : 0 < l) {v : Fin d → M.R}
    (hv : ∀ i, Box M.e (v i) (H * l)) :
    Box M.e (assemble l v) (d * (H * l ^ d)) := by
  apply sum_box
  intro i
  apply ((hv i).scale (l ^ i.val)).mono
  calc
    _ = H * l ^ (i.val + 1) := by rw [pow_succ]; ring
    _ ≤ H * l ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hl i.isLt)

theorem scale_box {x : M.R} (h : ∀ j, |(W : ℤ) * M.e x j| < (l : ℤ)) :
    Box M.e ((W : M.R) * x) l := by
  intro j
  rw [← nsmul_eq_mul, map_nsmul, Pi.smul_apply, nsmul_eq_mul]
  exact (h j).le

theorem unscale_box {x : M.R} (hW : 0 < W) (h : Box M.e ((W : M.R) * x) (W * N)) :
    Box M.e x N := by
  intro j
  have hb := h j
  rw [← nsmul_eq_mul, map_nsmul, Pi.smul_apply, nsmul_eq_mul, abs_mul,
    abs_of_nonneg (Int.natCast_nonneg W), Nat.cast_mul] at hb
  exact le_of_mul_le_mul_left hb (Int.ofNat_lt.mpr hW)

theorem strict_unscale {x : M.R} (hW : H < W) (hl : 0 < l)
    (h : Box M.e ((W : M.R) * x) (H * l)) (j : M.J) :
    |M.e x j| < (l : ℤ) := by
  have hb := h j
  rw [← nsmul_eq_mul, map_nsmul, Pi.smul_apply, nsmul_eq_mul, abs_mul,
    abs_of_nonneg (Int.natCast_nonneg W), Nat.cast_mul] at hb
  have hW' : 0 < (W : ℤ) := by omega
  exact (mul_lt_mul_iff_right₀ hW').mp
    (hb.trans_lt (mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr hW) (Int.ofNat_lt.mpr hl)))

def bins (M : Model) (d H K : ℕ) : ℕ :=
  2 * M.C * H * (d * K + 1) + 1

theorem bins_pos (M : Model) (d H K : ℕ) : 0 < M.bins d H K := Nat.succ_pos _

theorem transfer (φ : M.R →+* ZMod p) (hps : (M.C * N) ^ M.D < p)
    (hl : 0 < l) (hlK : l ^ d ≤ K * N) {A B : M.R}
    (hA : Box M.e A H) (hB : Box M.e B H) {x y : Fin d → M.R}
    (hx : ∀ i j, |(M.bins d H K : ℤ) * M.e (x i) j| < (l : ℤ))
    (hy : ∀ i j, |(M.bins d H K : ℤ) * M.e (y i) j| < (l : ℤ))
    (he : φ B * φ (assemble l x) = φ A * φ (assemble l y)) :
    ∀ i, B * x i = A * y i := by
  let W := M.bins d H K
  let L := 2 * M.C * H
  let r := (fun i ↦ B * x i) - (fun i ↦ A * y i)
  have hW : L < W := by
    unfold W bins L
    rw [mul_add, mul_one]
    omega
  have hW' : d * L * K ≤ W := by
    unfold W bins L
    rw [mul_add, mul_one]
    have : d * (2 * M.C * H) * K = 2 * M.C * H * (d * K) := by ring
    omega
  have hb (i : Fin d) : Box M.e ((W : M.R) * r i) (L * l) := by
    change Box M.e ((W : M.R) * (B * x i - A * y i)) (L * l)
    rw [mul_sub, mul_left_comm _ B, mul_left_comm _ A]
    apply ((M.mul hB (scale_box (hx i))).sub (M.mul hA (scale_box (hy i)))).mono
    unfold L
    exact le_of_eq (by ring)
  have hsum := assemble_box hl (v := fun i ↦ (W : M.R) * r i) hb
  rw [assemble_mul] at hsum
  have hsize : d * (L * l ^ d) ≤ W * N := by
    calc
      _ ≤ d * (L * (K * N)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlK)
      _ = d * L * K * N := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hW'
  have hz : φ (assemble l r) = 0 := by
    unfold r
    rw [assemble_sub, assemble_mul, assemble_mul, map_sub, map_mul, map_mul, he, sub_self]
  have hzero := M.small φ (unscale_box (M.bins_pos d H K) (hsum.mono hsize)) hz hps
  have hj := signed_zero hl (fun i ↦ strict_unscale hW hl (hb i)) hzero
  exact fun i ↦ sub_eq_zero.mp (hj i)

end Erdos66.Radicals.Model
end
end F6
section F7


/-!
Section 2. The finite-field norm along a line and the odd layers.
The line polynomial is constructed from the characteristic polynomial of
multiplication by minus the base point divided by the direction.
-/

section

open Polynomial Finset

namespace Erdos66

section NormLine

variable (K : Type*) [Field K] {E : Type*} [Field E] [Algebra K E] [FiniteDimensional K E]

theorem norm_line_polynomial (u v : E) (hv : v ≠ 0) :
    ∃ P : K[X], (∀ t : K, P.eval t = Algebra.norm K (u + t • v)) ∧
      P.natDegree ≤ Module.finrank K E ∧ P.coeff (Module.finrank K E) = Algebra.norm K v := by
  let f := Algebra.lmul K E (-(u / v))
  refine ⟨C (Algebra.norm K v) * f.charpoly, ?_, ?_, ?_⟩
  · intro t
    have hm : algebraMap K (Module.End K E) t = Algebra.lmul K E (algebraMap K E t) :=
      ((Algebra.lmul K E).commutes t).symm
    have hfactor : v * (algebraMap K E t - -(u / v)) = u + t • v := by
      rw [sub_neg_eq_add, mul_add, mul_div_cancel₀ _ hv, Algebra.smul_def, mul_comm v, add_comm]
    rw [eval_mul, eval_C, LinearMap.eval_charpoly, hm]
    unfold f
    rw [← map_sub, ← Algebra.norm_apply, ← map_mul, hfactor]
  · exact (natDegree_C_mul_le _ _).trans f.charpoly_natDegree.le
  · rw [coeff_C_mul, ← f.charpoly_natDegree, f.charpoly_monic.coeff_natDegree, mul_one]

theorem odd_norm_difference_polynomial (u v : E) (hodd : Odd (Module.finrank K E)) :
    ∃ P : K[X],
      (∀ t : K, P.eval t = Algebra.norm K (u + t • v) - Algebra.norm K (u - t • v)) ∧
      P.natDegree ≤ Module.finrank K E ∧
      P.coeff (Module.finrank K E) = 2 * Algebra.norm K v ∧ (v = 0 → P = 0) := by
  by_cases hv : v = 0
  · subst v
    exact ⟨0, by simp⟩
  obtain ⟨P, hp, dp, cp⟩ := norm_line_polynomial K u v hv
  obtain ⟨Q, hq, dq, cq⟩ := norm_line_polynomial K u (-v) (neg_ne_zero.mpr hv)
  have hn : Algebra.norm K (-v) = -Algebra.norm K v := by
    calc
      _ = Algebra.norm K (algebraMap K E (-1) * v) := by simp
      _ = _ := by rw [map_mul, Algebra.norm_algebraMap, hodd.neg_one_pow, neg_one_mul]
  refine ⟨P - Q, ?_, (natDegree_sub_le _ _).trans (max_le dp dq), ?_, fun h ↦ (hv h).elim⟩
  · intro t
    rw [eval_sub, hp, hq, smul_neg, sub_eq_add_neg u]
  · rw [coeff_sub, cp, cq, hn, sub_neg_eq_add, two_mul]

end NormLine

section Layers

variable {K : Type*} [Field K] {k : ℕ}
    {E : Fin k → Type*} [∀ i, Field (E i)] [∀ i, Algebra K (E i)]
    [∀ i, FiniteDimensional K (E i)]

noncomputable def layeredNorm (K : Type*) [Field K] {k : ℕ} {E : Fin k → Type*}
    [∀ i, Field (E i)] [∀ i, Algebra K (E i)] (v : ∀ i, E i) : K :=
  ∑ i, Algebra.norm K (v i)

/-- If the direction is nonzero, the largest moving layer has an uncancelled odd term. -/
theorem layered_norm_difference (h2 : (2 : K) ≠ 0)
    (dims : ∀ i, Module.finrank K (E i) = 2 * i.val + 1)
    (y h : ∀ i, E i) (hh : h ≠ 0) :
    ∃ P : K[X], P ≠ 0 ∧ P.natDegree < 2 * k ∧
      ∀ t : K, P.eval t = layeredNorm K (y + t • h) - layeredNorm K (y - t • h) := by
  classical
  have block (i : Fin k) :
      ∃ P : K[X],
        (∀ t : K, P.eval t = Algebra.norm K (y i + t • h i) -
          Algebra.norm K (y i - t • h i)) ∧
        P.natDegree ≤ 2 * i.val + 1 ∧
        P.coeff (2 * i.val + 1) = 2 * Algebra.norm K (h i) ∧ (h i = 0 → P = 0) := by
    simpa only [dims i] using
      odd_norm_difference_polynomial K (y i) (h i) ⟨i.val, dims i⟩
  choose P he hd hc hz using block
  let J := univ.filter fun i ↦ h i ≠ 0
  have hJ : J.Nonempty := by
    by_contra hempty
    apply hh
    funext i
    by_contra hi
    exact hempty ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  obtain ⟨i, hi, hmax⟩ := J.exists_max_image Fin.val hJ
  have hi' : h i ≠ 0 := (mem_filter.mp hi).2
  have hcoeff : (∑ j, P j).coeff (2 * i.val + 1) = 2 * Algebra.norm K (h i) := by
    rw [finsetSum_coeff, sum_eq_single_of_mem i (mem_univ _), hc]
    intro j _ hji
    by_cases hj : h j = 0
    · rw [hz j hj, coeff_zero]
    have hle := hmax j (mem_filter.mpr ⟨mem_univ _, hj⟩)
    have hlt : j.val < i.val := lt_of_le_of_ne hle (fun e ↦ hji (Fin.ext e))
    exact coeff_eq_zero_of_natDegree_lt ((hd j).trans_lt (by omega))
  refine ⟨∑ i, P i, ?_, ?_, ?_⟩
  · intro heq
    rw [heq, coeff_zero] at hcoeff
    exact (mul_ne_zero h2 (Algebra.norm_ne_zero_iff.mpr hi')) hcoeff.symm
  · have hd' : (∑ j, P j).natDegree ≤ 2 * k - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun j _ ↦ (hd j).trans (by omega)
    exact hd'.trans_lt (Nat.sub_lt (by have := i.isLt; omega) (by decide))
  · intro t
    simp only [eval_finsetSum, he, layeredNorm, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      sum_sub_distrib]

end Layers

section Collision

variable {K : Type*} [Field K] {k : ℕ} {ι : Type*}

/-- A nonzero polynomial of degree below twice the threshold cannot vanish at
both signs of the radii of that many pairs with distinct nonzero squares. -/
theorem signed_roots_lt (h2 : (2 : K) ≠ 0) (P : K[X]) (hp : P ≠ 0)
    (hd : P.natDegree < 2 * k) (s : Finset ι) (r : ι → K)
    (hr : ∀ i ∈ s, r i ≠ 0)
    (hinj : Set.InjOn (fun i ↦ (r i)^2) (s : Set ι))
    (hroot : ∀ i ∈ s, P.eval (r i) = 0 ∧ P.eval (-r i) = 0) :
    s.card < k := by
  classical
  have hi : Set.InjOn r (s : Set ι) :=
    fun _ ha _ hb e ↦ hinj ha hb (congrArg (fun x : K ↦ x ^ 2) e)
  have hj : Set.InjOn (fun i ↦ -r i) (s : Set ι) :=
    fun _ ha _ hb e ↦ hi ha hb (neg_injective e)
  have dis : Disjoint (s.image r) (s.image fun i ↦ -r i) := by
    apply disjoint_left.mpr
    intro x ha hb
    obtain ⟨i, hsi, rfl⟩ := mem_image.mp ha
    obtain ⟨j, hsj, e⟩ := mem_image.mp hb
    have ej : i = j := hinj hsi hsj (by change r i ^ 2 = r j ^ 2; rw [← e, neg_sq])
    subst j
    exact (mul_ne_zero h2 (hr i hsi)) (by rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact e.symm)
  have hcard : (s.image r ∪ s.image fun i ↦ -r i).card ≤ P.natDegree := by
    apply card_le_degree_of_subset_roots
    intro x hx
    apply (mem_roots hp).mpr
    rcases mem_union.mp hx with ha | hb
    · obtain ⟨i, hsi, rfl⟩ := mem_image.mp ha
      exact (hroot i hsi).1
    · obtain ⟨i, hsi, rfl⟩ := mem_image.mp hb
      exact (hroot i hsi).2
  rw [card_union_of_disjoint dis, card_image_of_injOn hi, card_image_of_injOn hj] at hcard
  omega

end Collision

private theorem odd_block_dimensions (k : ℕ) : (∑ i : Fin k, (2 * i.val + 1)) = k ^ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ 2 * i + 1)]
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; ring

/-- The scalar coloring on exactly k² coordinates, for every odd prime.
The bound applies to every finite selection of symmetric pairs. -/
theorem exists_layered_coloring (p : ℕ) [Fact p.Prime] (hp : 2 < p) (k : ℕ) :
    ∃ C : (Fin (k ^ 2) → ZMod p) → ZMod p,
      ∀ (y h : Fin (k ^ 2) → ZMod p), h ≠ 0 →
      ∀ (s : Finset (ZMod p)), (∀ x ∈ s, x ≠ 0) →
        Set.InjOn (fun x ↦ x ^ 2) (s : Set (ZMod p)) →
        (∀ x ∈ s, C (y + x • h) = C (y - x • h)) → s.card < k := by
  let E := fun i : Fin k ↦ GaloisField p (2 * i.val + 1)
  have dims (i : Fin k) : Module.finrank (ZMod p) (E i) = 2 * i.val + 1 :=
    GaloisField.finrank p (by omega)
  have hdim : Module.finrank (ZMod p) (Fin (k ^ 2) → ZMod p) =
      Module.finrank (ZMod p) (∀ i, E i) := by
    rw [Module.finrank_pi, Fintype.card_fin, Module.finrank_pi_fintype]
    simp only [dims, odd_block_dimensions]
  let e := LinearEquiv.ofFinrankEq _ _ hdim
  have h2 : (2 : ZMod p) ≠ 0 := by
    have h := Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hp
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp h
  refine ⟨fun x ↦ layeredNorm (ZMod p) (e x), ?_⟩
  intro y h hh s hs hinj heq
  obtain ⟨P, hP, hd, he⟩ :=
    layered_norm_difference h2 dims (e y) (e h) (fun h0 ↦ hh (e.map_eq_zero_iff.mp h0))
  refine signed_roots_lt h2 P hP hd s id hs hinj ?_
  intro t ht
  have eq := heq t ht
  simp only [map_add, map_sub, map_smul] at eq
  rw [id, he, he, neg_smul, sub_neg_eq_add, ← sub_eq_add_neg]
  exact ⟨sub_eq_zero.mpr eq, sub_eq_zero.mpr eq.symm⟩

end Erdos66
end
end F7
section F8


/-!
Section 2. A color includes the preliminary digit data and a layered norm
for every split homomorphism. The norm input uses doubled digits, so the
direction of a symmetric pair is exactly the full digit difference.
-/

section

namespace Erdos66.Radicals.Model

open Finset

variable {M : Model} {p l d k W N H K : ℕ}

abbrev Packet (M : Model) (d W l : ℕ) :=
  (Fin d → M.J → Fin 2 × Fin W) × (M.J → ZMod l)

def count (M : Model) (d W l : ℕ) : ℕ :=
  ((2 * W) ^ M.D) ^ d * l ^ M.D

namespace Expansion

def vector (E : Expansion M d l p) (ψ : M.R →+* ZMod l) (a : ZMod p) :
    Fin d → ZMod l := fun i ↦ ψ (E.g a i + E.g a i)

def delta (E : Expansion M d l p) (t r : ZMod p) : Fin d → M.R :=
  E.g (t + r) - E.g (t - r)

def direction (E : Expansion M d l p) (ψ : M.R →+* ZMod l) (t r : ZMod p) :
    Fin d → ZMod l := fun i ↦ ψ (E.delta t r i)

def packet (E : Expansion M d l p) (hW : 0 < W) (ev : M.J → M.R →+* ZMod l)
    (C : (Fin d → ZMod l) → ZMod l) (a : ZMod p) : Packet M d W l :=
  (E.pre hW a, fun j ↦ C (E.vector (ev j) a))

theorem delta_eval (E : Expansion M d l p) (t r : ZMod p) :
    E.φ (assemble l (E.delta t r)) = 2 * r := by
  unfold delta
  rw [E.diff]
  ring

theorem direction_ne [Fact p.Prime] (E : Expansion M d l p) (hp : 2 < p)
    (ev : M.J → M.R →+* ZMod l)
    (he : ∀ x, (∀ j, ev j x = 0) → ∀ b, (M.e x b : ZMod l) = 0)
    (t z : ZMod p) (hz : z ≠ 0) :
    ∃ j : M.J, E.direction (ev j) t z ≠ 0 := by
  by_contra h
  push Not at h
  have hh (i : Fin d) : E.delta t z i = 0 := by
    apply M.e.injective
    funext b
    rw [map_zero, Pi.zero_apply]
    apply small_int (p := l) _ (he _ (fun j ↦ congrFun (h j) i) b)
    rw [delta, Pi.sub_apply, map_sub, Pi.sub_apply, abs_lt]
    have ha := E.digits (t + z) i b
    have hb := E.digits (t - z) i b
    omega
  have hz' := E.delta_eval t z
  simp only [assemble, hh, mul_zero, sum_const_zero, map_zero] at hz'
  exact mul_ne_zero (two_ne p hp) hz hz'.symm

theorem vectors [Fact l.Prime] (E : Expansion M d l p) (ψ : M.R →+* ZMod l)
    (t r z : ZMod p) (A B : M.R) (hB : ψ B ≠ 0)
    (hm : E.g (t + r) + E.g (t - r) = E.g t + E.g t)
    (hv : ∀ i, B * E.delta t r i = A * E.delta t z i) :
    E.vector ψ (t + r) = E.vector ψ t + (ψ A / ψ B) • E.direction ψ t z ∧
    E.vector ψ (t - r) = E.vector ψ t - (ψ A / ψ B) • E.direction ψ t z := by
  have he (i : Fin d) : ψ A / ψ B * ψ (E.delta t z i) = ψ (E.delta t r i) := by
    rw [div_mul_eq_mul_div, div_eq_iff hB, mul_comm (ψ (E.delta t r i)),
      ← map_mul, ← map_mul, hv]
  constructor
  · funext i
    simp only [vector, direction, Pi.add_apply, Pi.smul_apply, smul_eq_mul, he]
    rw [← map_add, ← show E.g (t + r) i + E.g (t - r) i = E.g t i + E.g t i from congrFun hm i]
    congr 1
    rw [delta, Pi.sub_apply]
    ring
  · funext i
    simp only [vector, direction, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, he]
    rw [← map_sub, ← show E.g (t + r) i + E.g (t - r) i = E.g t i + E.g t i from congrFun hm i]
    congr 1
    rw [delta, Pi.sub_apply]
    ring

theorem norm_collision [Fact p.Prime] [Fact l.Prime]
    (E : Expansion M d l p) (hps : (M.C * N) ^ M.D < p)
    (hl : 0 < l) (hlK : l ^ d ≤ K * N) (ev : M.J → M.R →+* ZMod l)
    (C : (Fin d → ZMod l) → ZMod l) (t z r : ZMod p) {A B : M.R}
    (hA : Box M.e A H) (hB : Box M.e B H)
    (hcZ : E.packet (M.bins_pos d H K) ev C (t + z) =
      E.packet (M.bins_pos d H K) ev C (t - z))
    (hcR : E.packet (M.bins_pos d H K) ev C (t + r) =
      E.packet (M.bins_pos d H K) ev C (t - r))
    (hr : (E.φ B * r) ^ 2 = (E.φ A * z) ^ 2)
    (j : M.J) (hj : ev j B ≠ 0) :
    C (E.vector (ev j) t + (ev j A / ev j B) • E.direction (ev j) t z) =
      C (E.vector (ev j) t - (ev j A / ev j B) • E.direction (ev j) t z) := by
  obtain ⟨hz, _⟩ := E.pre_eq hl (M.bins_pos d H K) (t := t)
    (a := t + z) (b := t - z) (by ring) (congrArg Prod.fst hcZ)
  obtain ⟨s, hs, hc⟩ : ∃ s : ZMod p, E.φ B * s = E.φ A * z ∧
      E.packet (M.bins_pos d H K) ev C (t + s) =
        E.packet (M.bins_pos d H K) ev C (t - s) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr with h | h
    · exact ⟨r, h, hcR⟩
    · exact ⟨-r, by rw [mul_neg, h, neg_neg],
        by rw [← sub_eq_add_neg, sub_neg_eq_add]; exact hcR.symm⟩
  obtain ⟨hx, hm⟩ := E.pre_eq hl (M.bins_pos d H K) (t := t)
    (a := t + s) (b := t - s) (by ring) (congrArg Prod.fst hc)
  have hφ : E.φ B * E.φ (assemble l (E.delta t s)) =
      E.φ A * E.φ (assemble l (E.delta t z)) := by
    rw [delta_eval, delta_eval, mul_left_comm _ (2 : ZMod p), hs, mul_left_comm]
  have hv := transfer E.φ hps hl hlK hA hB (x := E.delta t s) (y := E.delta t z) hx hz hφ
  obtain ⟨h1, h2⟩ := E.vectors (ev j) t s z A B hj hm hv
  rw [← h1, ← h2]
  exact congrFun (congrArg Prod.snd hc) j

end Expansion

end Erdos66.Radicals.Model
end
end F8
section F9


/-!
Section 2. Collision estimate for a whole family of multipliers.
The color set has size bounded by a constant times the d-th root of p.
-/

section

namespace Erdos66.Radicals.Model

open Finset

variable {M : Model} {p l k N H K : ℕ}

/-- The reference pair has radius z. The tested radii can be either sign of a
prescribed multiple of z. Distinct squares are tested in the auxiliary field. -/
def Controls {ι : Type} (φ : M.R →+* ZMod p) (l H k : ℕ) [Fact l.Prime]
    (C : ZMod p → ι) : Prop :=
  ∀ {I : Type} (T : Finset I) (t z : ZMod p) (r : I → ZMod p) (A B : I → M.R),
    z ≠ 0 → C (t + z) = C (t - z) →
    (∀ i ∈ T, C (t + r i) = C (t - r i)) →
    (∀ i ∈ T, Box M.e (A i) H ∧ Box M.e (B i) H) →
    (∀ i ∈ T, (φ (B i) * r i) ^ 2 = (φ (A i) * z) ^ 2) →
    (∀ ψ : M.R →+* ZMod l,
      (∀ i ∈ T, ψ (A i) ≠ 0 ∧ ψ (B i) ≠ 0) ∧
      Set.InjOn (fun i ↦ (ψ (A i) / ψ (B i)) ^ 2) (T : Set I)) →
    T.card < k

theorem controlled_packets [Fact p.Prime] [Fact l.Prime] (E : Expansion M (k ^ 2) l p)
    (hp : 2 < p) (hps : (M.C * N) ^ M.D < p) (hl : 2 < l)
    (hlK : l ^ (k ^ 2) ≤ K * N) (hs : M.Splits l) (H : ℕ) :
    ∃ C : ZMod p → Packet M (k ^ 2) (M.bins (k ^ 2) H K) l, Controls E.φ l H k C := by
  classical
  obtain ⟨ev, he⟩ := hs
  obtain ⟨C, hc⟩ := Erdos66.exists_layered_coloring l hl k
  refine ⟨E.packet (M.bins_pos _ H K) ev C, ?_⟩
  intro I T t z r A B hz hcZ hcR hbox heq hψ
  obtain ⟨j, hj⟩ := E.direction_ne hp ev he t z hz
  obtain ⟨hne, hi⟩ := hψ (ev j)
  let f := fun i ↦ ev j (A i) / ev j (B i)
  have hinj : Set.InjOn f (T : Set I) := by
    intro i h i' h' hf
    exact hi h h' (congrArg (fun x ↦ x ^ 2) hf)
  rw [← card_image_iff.mpr hinj]
  apply hc (E.vector (ev j) t) _ hj
  · intro x hx
    obtain ⟨i, h, rfl⟩ := mem_image.mp hx
    exact div_ne_zero (hne i h).1 (hne i h).2
  · intro x hx y hy hxy
    obtain ⟨i, h, rfl⟩ := mem_image.mp hx
    obtain ⟨i', h', rfl⟩ := mem_image.mp hy
    exact congrArg f (hi h h' hxy)
  · intro x hx
    obtain ⟨i, h, rfl⟩ := mem_image.mp hx
    exact E.norm_collision hps (by omega) hlK ev C t z (r i)
      (hbox i h).1 (hbox i h).2 hcZ (hcR i h) (heq i h) j (hne i h).2

theorem controlled_coloring [Fact p.Prime] [Fact l.Prime] (φ : M.R →+* ZMod p)
    (hp : 2 < p) (hps : (M.C * N) ^ M.D < p) (hpl : p ≤ (2 * M.C * N) ^ M.D)
    (hN : 2 ≤ N) (hl : 2 < l) (hls : 2 * (M.radius * N) < l ^ (k ^ 2))
    (hlK : l ^ (k ^ 2) ≤ K * N) (hs : M.Splits l) (H : ℕ) :
    ∃ C : ZMod p → Fin (M.count (k ^ 2) (M.bins (k ^ 2) H K) l),
      Controls φ l H k C := by
  classical
  let d := k ^ 2
  let W := M.bins d H K
  obtain ⟨E, hE⟩ := expansion φ hp hps hpl hN (by omega) hls
  obtain ⟨C, hc⟩ := controlled_packets E hp hps hl hlK hs H
  have hcard : Fintype.card (Packet M d W l) = M.count d W l := by
    simp only [Packet, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, count, D]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨fun a ↦ e (C a), ?_⟩
  intro I T t z r A B hz hZ hR hb he hψ
  apply hc T t z r A B hz (e.injective hZ) (fun i h ↦ e.injective (hR i h)) hb _ hψ
  rwa [hE]

def factor (M : Model) (d H K : ℕ) : ℕ :=
  (((2 * M.bins d H K) ^ M.D) ^ d) ^ d * K ^ M.D

theorem count_le {d : ℕ} (hps : (M.C * N) ^ M.D < p)
    (hlK : l ^ d ≤ K * N) (H : ℕ) :
    M.count d (M.bins d H K) l ^ d ≤ M.factor d H K * p := by
  unfold count factor
  rw [mul_pow, mul_assoc, ← pow_mul l, mul_comm M.D d, pow_mul l]
  apply Nat.mul_le_mul_left
  have hN := Nat.le_mul_of_pos_left N M.hC
  have hn : N ^ M.D ≤ p := (Nat.pow_le_pow_left hN _).trans hps.le
  exact (Nat.pow_le_pow_left hlK M.D).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left _ hn)

end Erdos66.Radicals.Model
end
end F9
section F10


/-!
Section 2. A finite family of radicals can be dependent. We adjoin only a
maximal independent subfamily, and clear integer denominators for the rest.
-/

section

namespace Erdos66.Radicals

open Finset

def SquareMod (p n : ℕ) : Prop :=
  ∃ r : ZMod p, r ≠ 0 ∧ r ^ 2 = (n : ZMod p)

theorem Model.extend_split {M : Model} {p n : ℕ} [Fact p.Prime]
    (hn : NoSquare M.R n) (hp : 2 < p) (hs : M.Splits p) (hr : SquareMod p n) :
    (M.extend n hn).Splits p := by
  obtain ⟨r, hr0, hr2⟩ := hr
  obtain ⟨ev, he⟩ := hs
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) hp)
  let ev' : Bool × M.J → Adjoin M.R n →+* ZMod p :=
    fun j ↦ if j.1 then qEval (ev j.2) r hr2
      else qEval (ev j.2) (-r) (by rw [neg_sq, hr2])
  refine ⟨ev', ?_⟩
  change ∀ x : Adjoin M.R n, (∀ j, ev' j x = 0) →
    ∀ b, (M.quadCoords n x b : ZMod p) = 0
  intro x hx
  have hh (j : M.J) : ev j x.re = 0 ∧ ev j x.im = 0 := by
    have ha : ev j x.re + r * ev j x.im = 0 := hx (true, j)
    have hb : ev j x.re + -r * ev j x.im = 0 := hx (false, j)
    rw [neg_mul, ← sub_eq_add_neg, sub_eq_zero] at hb
    rw [hb, ← two_mul] at ha
    have hi := (mul_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left h2)).resolve_left hr0
    exact ⟨by rw [hb, hi, mul_zero], hi⟩
  rintro ⟨a, b⟩
  cases a
  · exact he x.re (fun j ↦ (hh j).1) b
  · exact he x.im (fun j ↦ (hh j).2) b

variable {I : Type} (n : I → ℕ)

def Indep (s : Finset I) : Prop :=
  ∀ t ⊆ s, t.Nonempty → NoSquare ℤ (∏ i ∈ t, n i)

theorem family_tower {S : Finset I} (hS : Indep n S) (s : Finset I) (hs : s ⊆ S) :
    ∃ M : Model, ∃ v : I → M.R,
      (∀ i ∈ s, (v i) ^ 2 = (n i : M.R)) ∧
      (∀ p : ℕ, ∀ [Fact p.Prime], 2 < p → (∀ i ∈ s, SquareMod p (n i)) → M.Splits p) ∧
      ∀ t ⊆ S, Disjoint t s → t.Nonempty → NoSquare M.R (∏ i ∈ t, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Model.integers, fun _ ↦ 0, by simp, fun p _ _ _ ↦ Model.integers_split p,
      fun t ht _ hne ↦ hS t ht hne⟩
  | @insert i s hi ih =>
    obtain ⟨hiS, hsS⟩ := Finset.insert_subset_iff.mp hs
    obtain ⟨M, v, hv, hsplit, hns⟩ := ih hsS
    have hni : NoSquare M.R (n i) := by
      simpa using hns {i} (singleton_subset_iff.mpr hiS)
        (disjoint_singleton_left.mpr hi) (singleton_nonempty _)
    let v' : I → Adjoin M.R (n i) := fun j ↦
      if j = i then QuadraticAlgebra.omega else algebraMap M.R _ (v j)
    have hve : ∀ j ∈ insert i s, v' j ^ 2 = (n j : Adjoin M.R (n i)) := by
      intro j hj'
      rcases mem_insert.mp hj' with rfl | hj
      · simp [v', generator_sq]
      · have hji : j ≠ i := by rintro rfl; exact hi hj
        rw [show v' j = algebraMap M.R _ (v j) by simp [v', hji], ← map_pow, hv _ hj,
          map_natCast]
    refine ⟨M.extend (n i) hni, v', hve, ?_, ?_⟩
    · intro p h hp hr
      exact Model.extend_split hni hp (hsplit p hp (fun j hj ↦ hr j (mem_insert_of_mem hj)))
        (hr i (mem_insert_self _ _))
    · intro t ht hd hne
      obtain ⟨hi', hd'⟩ := disjoint_insert_right.mp hd
      have hn := hns (insert i t) (insert_subset hiS ht)
        (disjoint_insert_left.mpr ⟨hi, hd'⟩) (insert_nonempty _ _)
      rw [prod_insert hi'] at hn
      exact descend hni (hns t ht hd' hne) hn

theorem maximal_indep [Fintype I] [DecidableEq I] :
    ∃ S : Finset I, Indep n S ∧ ∀ i ∉ S, ¬Indep n (insert i S) := by
  classical
  let U := (univ : Finset I).powerset.filter (Indep n)
  have memU (s : Finset I) : s ∈ U ↔ Indep n s := by simp [U]
  have hU : U.Nonempty := by
    refine ⟨∅, (memU _).mpr ?_⟩
    intro t ht hne
    exact (hne.ne_empty (Finset.subset_empty.mp ht)).elim
  obtain ⟨S, hS, hmax⟩ := U.exists_max_image Finset.card hU
  refine ⟨S, (memU _).mp hS, ?_⟩
  intro i hi hs
  have hh := hmax _ ((memU _).mpr hs)
  rw [card_insert_of_notMem hi] at hh
  omega

theorem related [DecidableEq I] {S : Finset I} (hS : Indep n S) {i : I}
    (h : ¬Indep n (insert i S)) :
    ∃ t ⊆ S, ∃ x y : ℤ, y ≠ 0 ∧ x ^ 2 = ((n i * ∏ j ∈ t, n j : ℕ) : ℤ) * y ^ 2 := by
  unfold Indep NoSquare at h
  push Not at h
  obtain ⟨t, ht, hne, x, y, hy, he⟩ := h
  have hi : i ∈ t := by
    by_contra hh
    apply hS t (fun j hj ↦ (mem_insert.mp (ht hj)).resolve_left
      (by rintro rfl; exact hh hj)) hne x y hy he
  refine ⟨t.erase i, ?_, x, y, hy, ?_⟩
  · intro j hj
    exact (mem_insert.mp (ht (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
  · rwa [mul_prod_erase t n hi]

theorem family [Fintype I] (hpos : ∀ i, 0 < n i) :
    ∃ M : Model, ∃ β : I → M.R, ∃ b : I → ℤ,
      (∀ i, b i ≠ 0 ∧ β i ^ 2 = (n i : M.R) * (b i : M.R) ^ 2) ∧
      (∀ p : ℕ, ∀ [Fact p.Prime], 2 < p → (∀ i, SquareMod p (n i)) → M.Splits p) := by
  classical
  obtain ⟨S, hS, hmax⟩ := maximal_indep n
  obtain ⟨M, v, hv, hsplit, _⟩ := family_tower n hS S (Subset.refl _)
  have hs (i : I) :
      ∃ β : M.R, ∃ b : ℤ, b ≠ 0 ∧ β ^ 2 = (n i : M.R) * (b : M.R) ^ 2 := by
    by_cases hi : i ∈ S
    · exact ⟨v i, 1, one_ne_zero, by simpa using hv i hi⟩
    obtain ⟨t, ht, x, y, hy, he⟩ := related n hS (hmax i hi)
    let N := ∏ j ∈ t, n j
    have hn : N ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ ↦ (hpos j).ne')
    have hprod : (∏ j ∈ t, v j) ^ 2 = (N : M.R) := by
      unfold N
      rw [← prod_pow, Nat.cast_prod]
      exact prod_congr rfl fun j hj ↦ hv j (ht hj)
    have hx : (x : M.R) ^ 2 = (n i : M.R) * (N : M.R) * (y : M.R) ^ 2 := by
      change x ^ 2 = ((n i * N : ℕ) : ℤ) * y ^ 2 at he
      simpa only [Int.cast_pow, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
        using congrArg (Int.cast : ℤ → M.R) he
    refine ⟨(x : M.R) * ∏ j ∈ t, v j, y * (N : ℤ),
      mul_ne_zero hy (Int.ofNat_ne_zero.mpr hn), ?_⟩
    rw [mul_pow, hx, hprod, Int.cast_mul, Int.cast_natCast]
    ring
  choose β b hb using hs
  exact ⟨M, β, b, hb, fun p _ hp h ↦ hsplit p hp (fun i _ ↦ h i)⟩

end Erdos66.Radicals
end
end F10
section F11


/-!
Section 2. Clear denominators for a family of positive rational squared
multipliers. All size thresholds in this file depend only on that family.
-/

section

namespace Erdos66.Radicals

open Filter

variable {I : Type} {a b : I → ℕ} {M : Model} {p l k H : ℕ} {ι : Type}

def RatioBound (a b : I → ℕ) (k : ℕ) (C : ZMod p → ι) : Prop :=
  ∀ {J : Type} (T : Finset J) (f : J → I) (t z : ZMod p) (r : J → ZMod p),
    z ≠ 0 → C (t + z) = C (t - z) →
    (∀ i ∈ T, C (t + r i) = C (t - r i)) →
    (∀ i ∈ T, (b (f i) : ZMod p) * (r i) ^ 2 = (a (f i) : ZMod p) * z ^ 2) →
    (∀ i ∈ T, ∀ j ∈ T, a (f i) * b (f j) = a (f j) * b (f i) → i = j) →
    T.card < k

structure Coefficients (M : Model) (a b : I → ℕ) where
  A : I → M.R
  c : I → ℤ
  nc : ∀ i, c i ≠ 0
  sq : ∀ i, (A i) ^ 2 = ((a i * b i : ℕ) : M.R) * (c i : M.R) ^ 2

namespace Coefficients

def B (u : Coefficients M a b) (i : I) : M.R := (b i : M.R) * (u.c i : M.R)

def Regular (u : Coefficients M a b) (l : ℕ) : Prop :=
  (∀ i, (a i : ZMod l) ≠ 0) ∧ (∀ i, (b i : ZMod l) ≠ 0) ∧
    (∀ i, (u.c i : ZMod l) ≠ 0) ∧ ∀ i j, a i * b j < l

theorem regular [Fintype I] (u : Coefficients M a b)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) : ∀ᶠ l : ℕ in atTop, u.Regular l := by
  have hn (n : ℕ) (h : 0 < n) : ∀ᶠ l : ℕ in atTop, (n : ZMod l) ≠ 0 := by
    filter_upwards [eventually_gt_atTop n] with l hl
    exact mt (ZMod.natCast_eq_zero_iff n l).mp (Nat.not_dvd_of_pos_of_lt h hl)
  have hc (i : I) : ∀ᶠ l : ℕ in atTop, (u.c i : ZMod l) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (u.c i).natAbs] with l hl
    exact mt (Model.small_int (by rw [abs_lt]; omega : |u.c i| < (l : ℤ))) (u.nc i)
  exact (eventually_all.mpr (fun i ↦ hn _ (ha i))).and
    ((eventually_all.mpr (fun i ↦ hn _ (hb i))).and
      ((eventually_all.mpr hc).and
        (eventually_all.mpr (fun i ↦ eventually_all.mpr (fun j ↦
          eventually_gt_atTop (a i * b j))))))

theorem bounded [Fintype I] (u : Coefficients M a b) :
    ∃ H : ℕ, ∀ i, Box M.e (u.A i) H ∧ Box M.e (u.B i) H := by
  have h (x : M.R) : ∀ᶠ H : ℕ in atTop, Box M.e x H := by
    unfold Box
    apply eventually_all.mpr
    intro j
    filter_upwards [eventually_ge_atTop (M.e x j).natAbs] with H hH
    rw [abs_le]
    omega
  exact (eventually_all.mpr (fun i ↦ (h (u.A i)).and (h (u.B i)))).exists

variable (u : Coefficients M a b)

theorem map_A_sq (φ : M.R →+* ZMod p) (i : I) :
    (φ (u.A i)) ^ 2 = (a i : ZMod p) * b i * (u.c i : ZMod p) ^ 2 := by
  rw [← map_pow, u.sq, map_mul, map_natCast, Nat.cast_mul, map_pow, map_intCast]

theorem map_B (φ : M.R →+* ZMod p) (i : I) :
    φ (u.B i) = (b i : ZMod p) * (u.c i : ZMod p) := by
  rw [B, map_mul, map_natCast, map_intCast]

theorem scale_eq (φ : M.R →+* ZMod p) (i : I) {r z : ZMod p}
    (he : (b i : ZMod p) * r ^ 2 = a i * z ^ 2) :
    (φ (u.B i) * r) ^ 2 = (φ (u.A i) * z) ^ 2 := by
  rw [mul_pow, mul_pow (φ (u.A i)), u.map_A_sq, u.map_B]
  calc
    _ = (b i : ZMod p) * (u.c i : ZMod p) ^ 2 * (b i * r ^ 2) := by ring
    _ = _ := by rw [he]; ring

theorem units [Fact l.Prime] (hr : u.Regular l) (ψ : M.R →+* ZMod l) (i : I) :
    ψ (u.A i) ≠ 0 ∧ ψ (u.B i) ≠ 0 := by
  obtain ⟨ha, hb, hc, _⟩ := hr
  constructor
  · intro h
    have h0 := u.map_A_sq ψ i
    rw [h, zero_pow (by decide : 2 ≠ 0)] at h0
    exact mul_ne_zero (mul_ne_zero (ha i) (hb i)) (pow_ne_zero 2 (hc i)) h0.symm
  · rw [u.map_B]
    exact mul_ne_zero (hb i) (hc i)

theorem map_ratio [Fact l.Prime] (hr : u.Regular l) (ψ : M.R →+* ZMod l) (i : I) :
    (ψ (u.A i) / ψ (u.B i)) ^ 2 = (a i : ZMod l) / b i := by
  rw [div_pow, u.map_A_sq, u.map_B]
  have hb := hr.2.1 i
  have hc := hr.2.2.1 i
  field_simp

theorem cross [Fact l.Prime] (hr : u.Regular l) (ψ : M.R →+* ZMod l) (i j : I)
    (he : (ψ (u.A i) / ψ (u.B i)) ^ 2 = (ψ (u.A j) / ψ (u.B j)) ^ 2) :
    a i * b j = a j * b i := by
  rw [u.map_ratio hr, u.map_ratio hr,
    div_eq_div_iff (hr.2.1 i) (hr.2.1 j), ← Nat.cast_mul, ← Nat.cast_mul] at he
  have hh := congrArg ZMod.val he
  rwa [ZMod.val_natCast_of_lt (hr.2.2.2 i j), ZMod.val_natCast_of_lt (hr.2.2.2 j i)] at hh

theorem ratio_bound [Fact l.Prime] (hH : ∀ i, Box M.e (u.A i) H ∧ Box M.e (u.B i) H)
    (hr : u.Regular l) {φ : M.R →+* ZMod p} {C : ZMod p → ι}
    (hc : Model.Controls φ l H k C) : RatioBound a b k C := by
  intro J T f t z r hz hZ hR he hi
  apply hc T t z r (u.A ∘ f) (u.B ∘ f) hz hZ hR
  · exact fun i _ ↦ hH _
  · exact fun i h ↦ u.scale_eq φ _ (he i h)
  · intro ψ
    refine ⟨fun i _ ↦ u.units hr ψ _, ?_⟩
    intro i h j hj heq
    exact hi i h j hj (u.cross hr ψ _ _ heq)

end Coefficients

end Erdos66.Radicals
end
end F11
section F12


/-! Dirichlet's test with explicit uniform error on any translated interval. -/

section
noncomputable section
open Finset Filter Real
open scoped Topology Classical
namespace Erdos66.Progression
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem full_period (hχ : χ ≠ 1) (a : ℕ) :
    ∑ n ∈ Ioc a (a+q), χ n = 0 := by
  rw [← χ.sum_eq_zero_of_ne_one hχ]
  refine sum_bij' (fun n _ ↦ (n : ZMod q))
    (fun x _ ↦ (x - (↑(a+1 : ℕ) : ZMod q)).val + (a+1)) (fun _ _ ↦ mem_univ _) ?_ ?_ ?_
      (fun _ _ ↦ rfl)
  · intro x _
    have h := (x - (↑(a+1 : ℕ) : ZMod q)).val_lt
    rw [mem_Ioc]
    omega
  · intro n hn
    obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp hn
    rw [← Nat.cast_sub (show a+1 ≤ n by omega), ZMod.val_natCast_of_lt (by omega)]
    omega
  · intro x _
    rw [Nat.cast_add, ZMod.natCast_zmod_val, sub_add_cancel]

theorem period_bound (hχ : χ ≠ 1) (a b : ℕ) :
    ‖∑ n ∈ Ioc a b, χ n‖ ≤ q := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases hb : b ≤ a+q
    · calc
        _ ≤ ∑ _n ∈ Ioc a b, (1:ℝ) := norm_sum_le_of_le _ (fun n _ ↦ χ.norm_le_one n)
        _ ≤ _ := by
          rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
          exact_mod_cast (show b-a ≤ q by omega)
    · have h := NeZero.pos q
      rw [← sum_Ioc_consecutive _ (by omega : a ≤ b-q) (by omega : b-q ≤ b)]
      have he : (∑ n ∈ Ioc (b-q) b, χ n) = 0 := by
        simpa only [Nat.sub_add_cancel (by omega : q ≤ b)] using full_period hχ (b-q)
      rw [he, add_zero]
      exact ih (b-q) (by omega)

/-- A real decreasing weight against a character whose period sums to zero. -/
theorem dirichlet_bound (hχ : χ ≠ 1) {a b : ℕ} (hab : a ≤ b) {f : ℕ → ℝ}
    (hf : ∀ n > a, 0 ≤ f n) (hm : ∀ n > a, f (n+1) ≤ f n) :
    ‖∑ n ∈ Ioc a b, χ n * (f n : ℂ)‖ ≤ (q:ℝ) * f (a+1) := by
  have hp : ‖(∑ n ∈ Ioc a b, χ n * (f n : ℂ)) -
      (∑ n ∈ Ioc a b, χ n) * (f (b+1) : ℂ)‖ ≤
      (q:ℝ) * (f (a+1) - f (b+1)) := by
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      have hterm : ‖(∑ n ∈ Ioc a (b+1), χ n) * ((f (b+1) : ℂ) - (f (b+1+1) : ℂ))‖ ≤
          (q:ℝ) * (f (b+1) - f (b+1+1)) := by
        rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (hm _ (by omega)))]
        exact mul_le_mul_of_nonneg_right (period_bound hχ _ _) (sub_nonneg.mpr (hm _ (by omega)))
      apply le_trans _ ((norm_add_le _ _).trans (add_le_add ih hterm) |>.trans (le_of_eq ?_))
      · exact le_of_eq (congrArg norm (by rw [sum_Ioc_succ_top hab, sum_Ioc_succ_top hab]; ring))
      · ring
  have he : ‖(∑ n ∈ Ioc a b, χ n) * (f (b+1) : ℂ)‖ ≤ (q:ℝ) * f (b+1) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf _ (by omega))]
    exact mul_le_mul_of_nonneg_right (period_bound hχ _ _) (hf _ (by omega))
  exact le_trans (norm_le_norm_sub_add _ _) ((add_le_add hp he).trans (le_of_eq (by ring)))

end Erdos66.Progression
end
end
end F12
section F13


/-! Partial summation at real part one, using continuity from the right. -/

section
noncomputable section
open Finset Filter Real DirichletCharacter
open scoped Topology Classical
namespace Erdos66.Progression
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem weighted_log_bound (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Ioc 0 N, χ n * (log n : ℂ) / n‖ ≤ 2 * (q:ℝ) := by
  let f := fun n : ℕ ↦ (1 + log n) / (n:ℝ)
  have hm : ∀ n > 0, f (n+1) ≤ f n := by
    intro n hn
    have hp : 0 < (n : ℝ) := by positivity
    have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have h := log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
    rw [log_div (by positivity) hp.ne', le_sub_iff_add_le, le_div_iff₀ hp] at h
    simp only [f, Nat.cast_add, Nat.cast_one]
    rw [div_le_div_iff₀ (by positivity) hp]
    linarith [log_nonneg h1]
  have h₁ := dirichlet_bound (f := f) hχ (Nat.zero_le N)
    (fun n hn ↦ div_nonneg (add_nonneg zero_le_one
      (log_nonneg (by exact_mod_cast hn : 1 ≤ (n:ℝ)))) (Nat.cast_nonneg _)) hm
  have h₂ := dirichlet_bound hχ (Nat.zero_le N) (f := fun n ↦ (n:ℝ)⁻¹)
    (fun n _ ↦ by positivity) (fun n hn ↦ by
      exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.le_succ n))
  refine le_trans ?_ ((norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans (le_of_eq ?_)))
  · refine le_of_eq (congrArg norm ?_)
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun n _ ↦ ?_
    simp only [f, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_inv,
      Complex.ofReal_natCast, div_eq_mul_inv]
    ring
  · simp [f, two_mul]

def partialL (χ : DirichletCharacter ℂ q) (a : ℕ) (σ : ℝ) : ℂ :=
  ∑ n ∈ Ioc 0 a, χ n * (((n:ℝ)^σ)⁻¹ : ℝ)

omit [NeZero q] in
theorem partialL_continuous (χ : DirichletCharacter ℂ q) (a : ℕ) :
    Continuous (partialL χ a) := by
  unfold partialL
  refine continuous_finsetSum _ fun n hn ↦ ?_
  have h := (mem_Ioc.mp hn).1
  apply continuous_const.mul
  apply Complex.continuous_ofReal.comp
  exact ((continuous_const (y := (n:ℝ))).rpow continuous_id
    (fun _ ↦ Or.inl (by positivity))).inv₀ (fun _ ↦ by positivity)

theorem partialL_tendsto (χ : DirichletCharacter ℂ q) {σ : ℝ} (hs : 1 < σ) :
    Tendsto (fun a ↦ partialL χ a σ) atTop (𝓝 (LFunction χ σ)) := by
  have h : 1 < (σ : ℂ).re := by simpa
  rw [LFunction_eq_LSeries χ h]
  have hsum := (χ.LSeriesSummable_of_one_lt_re h).LSeriesHasSum
  have ht := (show HasSum _ _ from hsum).tendsto_sum_nat
  refine (ht.comp (tendsto_add_atTop_nat 1)).congr fun a ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Nat.range_succ_eq_Icc_zero, Icc_eq_cons_Ioc (Nat.zero_le _), sum_cons,
    LSeries.term_zero, zero_add]
  refine sum_congr rfl fun n hn ↦ ?_
  rw [LSeries.term_of_ne_zero (mem_Ioc.mp hn).1.ne', Complex.ofReal_inv,
    Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast, div_eq_mul_inv]

theorem partialL_tail (hχ : χ ≠ 1) (a : ℕ) {σ : ℝ} (hs : 1 < σ) :
    ‖LFunction χ σ - partialL χ a σ‖ ≤ (q:ℝ) / (↑a + 1) := by
  apply le_of_tendsto ((partialL_tendsto χ hs).sub_const (partialL χ a σ)).norm
  filter_upwards [eventually_ge_atTop a] with b hb
  rw [partialL, partialL, ← sum_Ioc_consecutive _ (Nat.zero_le a) hb, add_sub_cancel_left]
  have hm : ∀ n > a, (((n+1:ℕ):ℝ)^σ)⁻¹ ≤ ((n:ℝ)^σ)⁻¹ := by
    intro n hn
    have hn' : 0 < n := by omega
    exact inv_anti₀ (by positivity) (rpow_le_rpow (by positivity)
      (by exact_mod_cast Nat.le_succ n) (zero_le_one.trans hs.le))
  apply (dirichlet_bound hχ hb (f := fun n ↦ ((n:ℝ)^σ)⁻¹) (fun n _ ↦ by positivity) hm).trans
  rw [Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply inv_anti₀ (by positivity)
  simpa using rpow_le_rpow_of_exponent_le (show 1 ≤ (a:ℝ)+1 by simp) hs.le

theorem L_one_tail (hχ : χ ≠ 1) (a : ℕ) :
    ‖LFunction χ 1 - ∑ n ∈ Ioc 0 a, χ n / (n:ℂ)‖ ≤ (q:ℝ) / (↑a + 1) := by
  have h : Continuous (fun σ : ℝ ↦ ‖LFunction χ σ - partialL χ a σ‖) :=
    (((differentiable_LFunction hχ).continuous.comp Complex.continuous_ofReal).sub
      (partialL_continuous χ a)).norm
  have he := le_of_tendsto (h.continuousAt (x := (1:ℝ)) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1:ℝ))))
    (eventually_mem_nhdsWithin.mono fun _ hu ↦ partialL_tail hχ a (Set.mem_Ioi.mp hu))
  simpa only [partialL, rpow_one, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_one, div_eq_mul_inv] using he

end Erdos66.Progression
end
end
end F13
section F14


/-! The nonprincipal logarithmic sums are uniformly bounded. -/

section
noncomputable section
open Finset Filter Real DirichletCharacter
open ArithmeticFunction hiding log id
open scoped Topology Classical
namespace Erdos66.Progression
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem hyperbola_sum {R : Type*} [AddCommMonoid R] (N : ℕ) (f : ℕ → ℕ → R) :
    ∑ d ∈ Ioc 0 N, ∑ k ∈ Ioc 0 (N / d), f d k =
      ∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, f d (n/d) := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ ↦ ⟨p.1*p.2,p.1⟩) (fun p _ ↦ ⟨p.2,p.1/p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp hp
    obtain ⟨hd,_⟩ := mem_Ioc.mp h₁
    obtain ⟨hk,hk'⟩ := mem_Ioc.mp h₂
    have h := Nat.mul_pos hd hk
    exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨h,by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hk'⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,h.ne'⟩⟩
  · intro p hp
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp hp
    obtain ⟨hn,hn'⟩ := mem_Ioc.mp h₁
    have hd := Nat.pos_of_mem_divisors h₂
    have hdn := Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors h₂)
    exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hd,hdn.trans hn'⟩,mem_Ioc.mpr
      ⟨Nat.div_pos hdn hd, Nat.div_le_div_right hn'⟩⟩
  · intro p hp
    have hd := (mem_Ioc.mp (mem_sigma.mp hp).1).1
    simp only [Nat.mul_div_cancel_left _ hd]
  · intro p hp
    have hd := Nat.dvd_of_mem_divisors (mem_sigma.mp hp).2
    simp only [Nat.mul_div_cancel' hd]
  · intro p hp
    have hd := (mem_Ioc.mp (mem_sigma.mp hp).1).1
    simp only [Nat.mul_div_cancel_left _ hd]

def twist (χ : DirichletCharacter ℂ q) (n : ℕ) :=
  χ n * (vonMangoldt n : ℂ) / (n:ℂ)

omit [NeZero q] in
theorem twist_log_identity (χ : DirichletCharacter ℂ q) (N : ℕ) :
    ∑ d ∈ Ioc 0 N, twist χ d * (∑ k ∈ Ioc 0 (N/d), χ k / (k:ℂ)) =
      ∑ n ∈ Ioc 0 N, χ n * (log n : ℂ) / (n:ℂ) := by
  simp_rw [mul_sum]
  rw [hyperbola_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [← vonMangoldt_sum, Complex.ofReal_sum, mul_sum, sum_div]
  refine sum_congr rfl fun d hd ↦ ?_
  obtain ⟨k,hk⟩ := Nat.dvd_of_mem_divisors hd
  rw [hk, Nat.mul_div_cancel_left _ (Nat.pos_of_mem_divisors hd)]
  simp only [twist, Nat.cast_mul, map_mul, div_eq_mul_inv, mul_inv_rev]
  ring

theorem twist_error_term (hχ : χ ≠ 1) {d N : ℕ} (hd : 0 < d) (hN : 0 < N) :
    ‖twist χ d * (LFunction χ 1 - ∑ k ∈ Ioc 0 (N/d), χ k / (k:ℂ))‖ ≤
      (q:ℝ) / N * vonMangoldt d := by
  have he : ‖twist χ d‖ ≤ vonMangoldt d / (d:ℝ) := by
    rw [twist, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
       abs_of_nonneg vonMangoldt_nonneg]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)) (by positivity)
  rw [norm_mul]
  refine le_trans (mul_le_mul he (L_one_tail hχ (N/d)) (norm_nonneg _)
    (div_nonneg vonMangoldt_nonneg (by positivity))) ?_
  have h₁ : (N:ℝ) < d * (((N/d : ℕ):ℝ)+1) := by exact_mod_cast Nat.lt_mul_div_succ N hd
  calc
    _ = (q:ℝ) / (d * (((N/d : ℕ):ℝ)+1)) * vonMangoldt d := by
      simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
      (Nat.cast_nonneg _) (by positivity) h₁.le) vonMangoldt_nonneg

theorem twist_error (hχ : χ ≠ 1) {N : ℕ} (hN : 0 < N) :
    ‖(∑ d ∈ Ioc 0 N, twist χ d) * LFunction χ 1 -
      ∑ n ∈ Ioc 0 N, χ n * (log n : ℂ) / (n:ℂ)‖ ≤ (q:ℝ) * (log 4+4) := by
  rw [← twist_log_identity, sum_mul, ← sum_sub_distrib]
  have h := Chebyshev.psi_le_const_mul_self (x := (N:ℝ)) (Nat.cast_nonneg _)
  rw [Chebyshev.psi, Nat.floor_natCast] at h
  calc
    _ ≤ ∑ d ∈ Ioc 0 N, (q:ℝ) / N * vonMangoldt d := by
      apply norm_sum_le_of_le
      intro d hd
      rw [← mul_sub]
      exact twist_error_term hχ (mem_Ioc.mp hd).1 hN
    _ = _ := (mul_sum _ _ _).symm
    _ ≤ (q:ℝ)/N * ((log 4+4)*N) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

def twistBound (χ : DirichletCharacter ℂ q) :=
  ((q:ℝ) * (log 4+4) + 2*q) / ‖LFunction χ 1‖

theorem twist_bound (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ d ∈ Ioc 0 N, twist χ d‖ ≤ twistBound χ := by
  rw [twistBound, le_div_iff₀ (norm_pos_iff.mpr (LFunction_apply_one_ne_zero hχ)), ← norm_mul]
  by_cases hN : 0 < N
  · exact (norm_le_norm_sub_add _ _).trans (add_le_add (twist_error hχ hN)
      (weighted_log_bound hχ N))
  · have h := log_nonneg (by norm_num : (1:ℝ) ≤ 4)
    rw [show N = 0 by omega, Ioc_self, sum_empty, zero_mul, norm_zero]
    positivity

end Erdos66.Progression
end
end
end F14
section F15


/-! The principal character supplies arbitrarily large mass on a fixed number
of successive geometric intervals, uniformly in the initial endpoint. -/

section
noncomputable section
open Finset Filter Real Chebyshev
open ArithmeticFunction hiding log id
open scoped Topology Classical
namespace Erdos66.Progression

theorem theta_lower : ∀ᶠ n : ℕ in atTop, log 2 / 2 * n ≤ θ n := by
  obtain ⟨C,hC⟩ := psi_sub_theta_le_mul_sqrt
  have hl : 0 < log 2 := log_pos one_lt_two
  have hl' := isLittleO_log_id_atTop.bound (by positivity : (0:ℝ) < log 2 / 8)
  have hx : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ), hx.eventually hl',
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (C / (log 2 / 4)))] with n hn hlog hs
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (n:ℝ)+1 by positivity)] at hlog
  have h₁ := (le_abs_self _).trans hlog
  have h₂ : C ≤ √(n:ℝ) * (log 2 / 4) :=
    (div_le_iff₀ (by positivity : 0 < log 2 / 4)).mp hs
  have h₃ := mul_le_mul_of_nonneg_right h₂ (sqrt_nonneg (n:ℝ))
  rw [mul_right_comm _ (log 2 / 4), mul_self_sqrt (Nat.cast_nonneg _)] at h₃
  linarith [psi_ge n, hC n, mul_le_mul_of_nonneg_left hn' hl.le]

def principal (q n : ℕ) : ℝ :=
  if IsUnit (n : ZMod q) then vonMangoldt n / n else 0

theorem principal_nonneg (q n : ℕ) : 0 ≤ principal q n := by
  unfold principal
  split_ifs
  · exact div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
  · exact le_rfl

theorem theta_difference {N M : ℕ} (hle : N ≤ M) :
    θ M - θ N = ∑ p ∈ Ioc N M with p.Prime, log p := by
  simp only [theta, Nat.floor_natCast, sum_filter]
  rw [← sum_Ioc_consecutive _ (Nat.zero_le N) hle, add_sub_cancel_left]

theorem theta_le_principal {q N M : ℕ} (hq : 0 < q) (hN : q ≤ N) (hle : N ≤ M) :
    θ M - θ N ≤ M * ∑ n ∈ Ioc N M, principal q n := by
  rw [theta_difference hle, sum_filter, mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  obtain ⟨hp₁,hp₂⟩ := mem_Ioc.mp hp
  by_cases hpr : p.Prime
  · have hu : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr
      (hpr.coprime_iff_not_dvd.mpr (fun h ↦
        (Nat.not_le_of_gt (hN.trans_lt hp₁)) (Nat.le_of_dvd hq h)))
    have hpp : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    simp only [hpr, principal, hu, ↓reduceIte, vonMangoldt_apply_prime]
    rw [← mul_div_assoc, le_div_iff₀ hpp, mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp₂)
      (log_nonneg (by exact_mod_cast hpr.pos))
  · simp only [hpr, ↓reduceIte]
    exact mul_nonneg (Nat.cast_nonneg _) (principal_nonneg _ _)

theorem geometric_lower (q : ℕ) (hq : 0 < q) :
    ∃ K : ℕ, 1 < K ∧ ∀ᶠ N : ℕ in atTop,
      log 2 / 4 ≤ ∑ n ∈ Ioc N (K*N), principal q n := by
  have hl : 0 < log 2 / 4 := by positivity
  obtain ⟨k,hk⟩ := exists_nat_gt ((log 4 + 4) / (log 2 / 4))
  let K := k+2
  have hK : 1 < K := by omega
  have hk' : log 4 + 4 ≤ (K:ℝ) * (log 2 / 4) := by
    rw [← div_le_iff₀ hl]
    exact hk.le.trans (by exact_mod_cast (show k ≤ K by omega))
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp theta_lower
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop q, eventually_ge_atTop n₀] with N hN hN'
  have hle := Nat.le_mul_of_pos_left N (show 0 < K by omega)
  have hp : 0 < (↑(K*N : ℕ) : ℝ) := by exact_mod_cast (show 0 < K*N by omega)
  rw [← mul_le_mul_iff_right₀ hp]
  refine le_trans ?_ (theta_le_principal hq hN hle)
  have hupper := (theta_le_psi N).trans (psi_le_const_mul_self (Nat.cast_nonneg N))
  have hlower := hn₀ (K*N) (hN'.trans hle)
  rw [Nat.cast_mul] at hlower ⊢
  linarith [mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg (α := ℝ) N)]

theorem principal_growth {q : ℕ} (hq : 0 < q) (Z : ℝ) :
    ∃ C : ℕ, 1 < C ∧ ∀ᶠ N : ℕ in atTop, Z < ∑ n ∈ Ioc N (C*N), principal q n := by
  obtain ⟨K,hK,hh⟩ := geometric_lower q hq
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hh
  have hsteps (k N : ℕ) (hN : N₀ ≤ N) :
      k * (log 2 / 4) ≤ ∑ n ∈ Ioc N (K^k*N), principal q n := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h₁ := Nat.le_mul_of_pos_left N (pow_pos (show 0 < K by omega) k)
      have h₂ := Nat.le_mul_of_pos_left (K^k*N) (show 0 < K by omega)
      rw [pow_succ', mul_assoc, ← sum_Ioc_consecutive _ h₁ h₂, Nat.cast_succ, add_mul, one_mul]
      exact add_le_add ih (hN₀ (K^k*N) (hN.trans h₁))
  obtain ⟨k,hk⟩ := exists_nat_gt (Z / (log 2 / 4))
  refine ⟨K^(k+1), one_lt_pow₀ hK (by omega), ?_⟩
  filter_upwards [eventually_ge_atTop N₀] with N hN
  refine lt_of_lt_of_le ?_ (hsteps (k+1) N hN)
  rw [← div_lt_iff₀ (by positivity : (0:ℝ) < log 2 / 4)]
  exact hk.trans_le (by exact_mod_cast Nat.le_succ k)

end Erdos66.Progression
end
end
end F15
section F16


/-! Bounded multiplicative gaps for primes in every fixed reduced residue class.
    No uniformity in the modulus is required. -/

section
noncomputable section
open Finset Filter Real DirichletCharacter
open ArithmeticFunction hiding log id
open ArithmeticFunction.vonMangoldt
open scoped Topology Classical
namespace Erdos66
namespace Progression
variable {q : ℕ} [NeZero q] {a : ZMod q}

theorem principal_term (ha : IsUnit a) (n : ℕ) :
    (1 : DirichletCharacter ℂ q) a⁻¹ * twist 1 (q := q) n = (principal q n : ℂ) := by
  have hi : IsUnit a⁻¹ := IsUnit.of_mul_eq_one a (ZMod.inv_mul_of_unit _ ha)
  rw [MulChar.one_apply hi, one_mul, twist, principal]
  split_ifs with hu
  · rw [MulChar.one_apply hu, one_mul, Complex.ofReal_div, Complex.ofReal_natCast]
  · rw [MulChar.map_nonunit _ hu, zero_mul, zero_div, Complex.ofReal_zero]

theorem orthogonal (ha : IsUnit a) (n : ℕ) :
    (↑(q.totient : ℝ) * ↑(residueClass a n / (n:ℝ)) : ℂ) - (principal q n : ℂ) =
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, χ a⁻¹ * twist χ n := by
  apply sub_eq_iff_eq_add.mpr
  rw [← principal_term ha, sum_erase_add _ _ (mem_univ _), Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_natCast, residueClass_apply ha,
    ← mul_div_assoc, mul_inv_cancel_left₀ (by exact_mod_cast
      (Nat.totient_pos.mpr (NeZero.pos q)).ne' : (q.totient:ℂ) ≠ 0), sum_div]
  exact sum_congr rfl fun χ _ ↦ by unfold twist; ring

def characterError (q : ℕ) [NeZero q] : ℝ :=
  ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, 2 * twistBound χ

theorem class_error (ha : IsUnit a) {N M : ℕ} (hne : N ≤ M) :
    |(q.totient:ℝ) * (∑ n ∈ Ioc N M, residueClass a n / n) -
      ∑ n ∈ Ioc N M, principal q n| ≤ characterError q := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, mul_sum, ← sum_sub_distrib, Complex.ofReal_sum]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, orthogonal ha]
  rw [sum_comm]
  apply norm_sum_le_of_le
  intro χ hχ
  have hne' := (mem_erase.mp hχ).1
  rw [← mul_sum, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans ?_
  have he := sum_Ioc_consecutive (twist χ) (Nat.zero_le N) hne
  rw [show ∑ n ∈ Ioc N M, twist χ n = (∑ n ∈ Ioc 0 M, twist χ n) -
    ∑ n ∈ Ioc 0 N, twist χ n by rw [← he, add_sub_cancel_left], two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (twist_bound hne' M) (twist_bound hne' N))

def powerMass (a : ZMod q) : ℝ :=
  ∑' n : ℕ, (if n.Prime then 0 else residueClass a n) / n

omit [NeZero q] in
theorem class_mass_implies_prime {N M : ℕ}
    (h : powerMass a < ∑ n ∈ Ioc N M, residueClass a n / n) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p ≤ M ∧ (p : ZMod q) = a := by
  by_contra! hno
  apply not_le_of_gt h
  have h0 : ∀ n : ℕ, 0 ≤ (if n.Prime then 0 else residueClass a n) / n := by
    intro n
    apply div_nonneg _ (Nat.cast_nonneg _)
    split_ifs
    · exact le_rfl
    · exact residueClass_nonneg _ _
  refine le_trans ?_ ((summable_residueClass_non_primes_div a).sum_le_tsum
    (Ioc N M) (fun n _ ↦ h0 n))
  apply sum_le_sum
  intro n hn
  split_ifs with hpr
  · have he := hno n hpr (mem_Ioc.mp hn).1 (mem_Ioc.mp hn).2
    simp [residueClass, he]
  · exact le_rfl

end Progression

open Progression in
theorem eventual_prime_AP_interval {q a : ℕ} (hq : 0 < q) (h : a.Coprime q) :
    ∃ C : ℕ, 1 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      ∃ p : ℕ, p.Prime ∧ N < p ∧ p ≤ C * N ∧ p ≡ a [MOD q] := by
  let : NeZero q := ⟨hq.ne'⟩
  have hu := (ZMod.isUnit_iff_coprime a q).mpr h
  obtain ⟨C,hC,hh⟩ := principal_growth hq
    ((q.totient:ℝ) * powerMass (a : ZMod q) + characterError q)
  refine ⟨C,hC,?_⟩
  filter_upwards [hh] with N hN
  have he := (abs_le.mp (class_error hu (Nat.le_mul_of_pos_left N
    (show 0 < C by omega)))).1
  have hm : powerMass (a : ZMod q) < ∑ n ∈ Ioc N (C*N), residueClass (a : ZMod q) n / n := by
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) q.totient)
    linarith
  obtain ⟨p,hp,hp₁,hp₂,hp₃⟩ := class_mass_implies_prime hm
  exact ⟨p,hp,hp₁,hp₂,(ZMod.natCast_eq_natCast_iff p a q).mp hp₃⟩

end Erdos66
end
end
end F16
section F17


/-! Both uses of the progression lemma, with constants chosen before the scale. -/

section
noncomputable section
open Filter
open scoped Classical
namespace Erdos66

theorem scaled_power_bracket {D d : ℕ} (hD : 0 < D) (hd : 0 < d)
    (L : ℕ) : ∀ᶠ Q : ℕ in atTop, ∃ n ≥ L, D * n^d ≤ Q ∧ Q < D * (n+1)^d := by
  have hm : StrictMono (fun n : ℕ ↦ D * n^d) :=
    fun _ _ h ↦ Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h hd.ne') hD
  filter_upwards [eventually_ge_atTop (D * L^d)] with Q hQ
  have hh : ∃ n : ℕ, Q < D * (n+1)^d := ⟨Q, (Nat.lt_succ_self Q).trans_le (hm.id_le _)⟩
  let n := Nat.find hh
  have h : Q < D * (n+1)^d := Nat.find_spec hh
  have hL : L < n+1 := hm.lt_iff_lt.mp (hQ.trans_lt h)
  refine ⟨n,by omega,?_,h⟩
  by_cases h0 : n = 0
  · rw [h0, zero_pow hd.ne', mul_zero]
    exact Nat.zero_le _
  · have hh' : ¬ Q < D * (n-1+1)^d := Nat.find_min hh (show n-1 < n by omega)
    rwa [show n-1+1 = n by omega, not_lt] at hh'

theorem ap_auxiliary {q a A d : ℕ} (hq : 0 < q) (ha : a.Coprime q) (hA : 0 < A) (hd : 0 < d) :
    ∃ K : ℕ, 0 < K ∧ ∀ L : ℕ, ∀ᶠ n : ℕ in atTop,
      ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD q] ∧ L ≤ p ∧ A*n < p^d ∧ p^d ≤ K*n := by
  obtain ⟨C,hC,hh⟩ := eventual_prime_AP_interval hq ha
  obtain ⟨N,hN⟩ := eventually_atTop.1 hh
  have hC' : 0 < C := by omega
  refine ⟨C^d*A,by positivity,fun L ↦ ?_⟩
  have ht : Tendsto (fun n : ℕ ↦ A*n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n hA) tendsto_id
  filter_upwards [ht.eventually (scaled_power_bracket (D := 1) one_pos hd (max N L))] with n hn
  obtain ⟨b,hb,hlo,hhi⟩ := hn
  rw [one_mul] at hlo hhi
  obtain ⟨p,hp,hbp,hpc,hmod⟩ := hN b ((le_max_left _ _).trans hb)
  refine ⟨p,hp,hmod,((le_max_right _ _).trans hb).trans hbp.le,?_,?_⟩
  · exact hhi.trans_le (Nat.pow_le_pow_left (by omega) _)
  · rw [mul_assoc]
    have h := Nat.pow_le_pow_left hpc d
    rw [mul_pow] at h
    exact h.trans (Nat.mul_le_mul_left _ hlo)

theorem ap_inner_period {q a A d : ℕ} (hq : 0 < q) (ha : a.Coprime q)
    (hA : 0 < A) (hd : 0 < d) :
    ∃ K : ℕ, 1 < K ∧ ∀ L : ℕ, ∀ᶠ Q : ℕ in atTop,
      ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD q] ∧ L ≤ p ∧ A*p^d ≤ Q ∧ Q < K*(A*p^d) := by
  obtain ⟨C,hC,hh⟩ := eventual_prime_AP_interval hq ha
  obtain ⟨N,hN⟩ := eventually_atTop.1 hh
  have hC' : 0 < C := by omega
  refine ⟨C^d,one_lt_pow₀ hC hd.ne',fun L ↦ ?_⟩
  filter_upwards [scaled_power_bracket (D := A*C^d) (by positivity) hd (max N L)] with Q hQ
  obtain ⟨b,hb,hlo,hhi⟩ := hQ
  obtain ⟨p,hp,hbp,hpc,hmod⟩ := hN b ((le_max_left _ _).trans hb)
  refine ⟨p,hp,hmod,((le_max_right _ _).trans hb).trans hbp.le,?_,?_⟩
  · rw [mul_assoc, ← mul_pow] at hlo
    exact (Nat.mul_le_mul_left A (Nat.pow_le_pow_left hpc d)).trans hlo
  · rw [mul_left_comm, ← mul_assoc]
    exact hhi.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

end Erdos66
end
end
end F17
section F18


/-!
Section 2. The family, order, bounds and number of bins are all fixed
before the large prime. Only the auxiliary primes need the prescribed
progression. The final specialization uses the same one at both primes.
-/

section

namespace Erdos66.Radicals

open Filter

theorem ratio_coloring_split {I : Type} [Fintype I] {a b : I → ℕ} {q u k : ℕ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hq : 0 < q) (hu : u.Coprime q)
    (hk : 0 < k)
    (hs : ∀ p : ℕ, ∀ [Fact p.Prime], p ≡ u [MOD q] → ∀ i, SquareMod p (a i * b i)) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      (∀ i, SquareMod p (a i * b i)) → ∃ n : ℕ, ∃ C : ZMod p → Fin n,
        n ^ (k ^ 2) ≤ L * p ∧ RatioBound a b k C := by
  obtain ⟨M, β, c, hβ, hsplit⟩ := family (fun i ↦ a i * b i) (fun i ↦ Nat.mul_pos (ha i) (hb i))
  let w : Coefficients M a b := ⟨β, c, fun i ↦ (hβ i).1, fun i ↦ (hβ i).2⟩
  obtain ⟨H, hH⟩ := w.bounded
  obtain ⟨F, hF⟩ := eventually_atTop.mp (w.regular ha hb)
  obtain ⟨K, _, hK⟩ := ap_auxiliary hq hu (Nat.mul_pos (by decide : 0 < 2) M.radius_pos)
    (pow_pos hk 2)
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hK (max F 3))
  refine ⟨M.factor (k ^ 2) H K + 1, Nat.succ_pos _, ?_⟩
  filter_upwards [eventually_gt_atTop 2, eventually_gt_atTop ((M.C * max B 2) ^ M.D)]
    with p hp hsize
  intro _ hsplitp
  obtain ⟨N, hN, hps, hpl⟩ := M.width (max B 2) (le_max_right _ _) hsize
  obtain ⟨l, hprime, hlmod, hl, hls, hlK⟩ := hB N ((le_max_left _ _).trans hN)
  let : Fact l.Prime := ⟨hprime⟩
  have hl' : 2 < l := (le_max_right F 3).trans hl
  have hpSplit := hsplit p hp hsplitp
  have hlSplit := hsplit l hl' (hs l hlmod)
  obtain ⟨ev, _⟩ := hpSplit
  obtain ⟨j⟩ := M.ne
  rw [mul_assoc] at hls
  obtain ⟨C, hc⟩ := Model.controlled_coloring (ev j) hp hps hpl
    ((le_max_right _ _).trans hN) hl' hls hlK hlSplit H
  refine ⟨_, C, ?_, w.ratio_bound hH (hF l ((le_max_left _ _).trans hl)) hc⟩
  exact (Model.count_le hps hlK H).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem ratio_coloring {I : Type} [Fintype I] {a b : I → ℕ} {q u k : ℕ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hq : 0 < q) (hu : u.Coprime q)
    (hk : 0 < k)
    (hs : ∀ p : ℕ, ∀ [Fact p.Prime], p ≡ u [MOD q] → ∀ i, SquareMod p (a i * b i)) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], p ≡ u [MOD q] →
      ∃ n : ℕ, ∃ C : ZMod p → Fin n, n ^ (k ^ 2) ≤ L * p ∧ RatioBound a b k C := by
  obtain ⟨L, hL, h⟩ := ratio_coloring_split ha hb hq hu hk hs
  refine ⟨L, hL, ?_⟩
  filter_upwards [h] with p hp
  exact fun hmod ↦ hp (hs p hmod)

end Erdos66.Radicals
end
end F18
section F19


/-! The auxiliary modulus for split radicals and the distinguished odd primes. -/

section
noncomputable section
open scoped Classical
namespace Erdos66.Slope
variable {p : ℕ} [Fact p.Prime]

theorem reciprocal {r : ℕ} [Fact r.Prime] (h8 : p ≡ 1 [MOD 8]) (hr : r ≠ 2) :
    quadraticChar (ZMod p) (r : ZMod p) = quadraticChar (ZMod r) (p : ZMod r) := by
  have h4 : p % 4 = 1 := h8.of_dvd (by decide : 4 ∣ 8)
  simpa only [legendreSym, Int.cast_natCast] using
    (legendreSym.quadratic_reciprocity_one_mod_four h4 hr).symm

theorem character_one (h8 : p ≡ 1 [MOD 8]) {n : ℕ} (hn : 0 < n)
    (he : p ≡ 1 [MOD n]) : quadraticChar (ZMod p) (n : ZMod p) = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · rw [h1, Nat.cast_one, map_one]
    by_cases hp : n.Prime
    · by_cases he' : n = 2
      · subst n
        have h8' : p % 8 = 1 := h8
        have hp2 := (Fact.out : p.Prime).two_le
        have h2 : (2 : ZMod p) ≠ 0 := by
          have h : ¬ p ∣ 2 := fun h ↦ by
            have := Nat.le_of_dvd (by decide : 0 < 2) h
            omega
          simpa using (mt (ZMod.natCast_eq_zero_iff 2 p).mp h)
        rw [Nat.cast_ofNat, quadraticChar_one_iff_isSquare h2]
        exact (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mpr (Or.inl h8')
      · have : Fact n.Prime := ⟨hp⟩
        rw [reciprocal h8 he', (ZMod.natCast_eq_natCast_iff _ _ _).mpr he, Nat.cast_one, map_one]
    · obtain ⟨a,b,ha,hb,heq⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ n)).mp hp
      subst n
      have ha' := Nat.pos_of_mul_pos_right hn
      have hb' := Nat.pos_of_mul_pos_left hn
      rw [Nat.cast_mul, map_mul, ih a ha (by positivity) (he.of_dvd (dvd_mul_right _ _)),
        ih b hb (by positivity) (he.of_dvd (dvd_mul_left _ _)), mul_one]

theorem split_of_progression (n : ℕ) (h : p ≡ 1 [MOD 8*n]) (hn : 0 < n) :
    IsSquare (n : ZMod p) := by
  have hχ := character_one (h.of_dvd (dvd_mul_right _ _)) hn (h.of_dvd (dvd_mul_left _ _))
  by_cases hz : (n : ZMod p) = 0
  · rw [hz]
    exact IsSquare.zero
  exact (quadraticChar_one_iff_isSquare hz).mp hχ

omit [Fact p.Prime] in
theorem choose_symbol (hp : p.Prime) (hp2 : p ≠ 2) {ε : ℤ} (he : ε = 1 ∨ ε = -1) :
    ∃ a : ℕ, a.Coprime p ∧ ∀ [Fact p.Prime], quadraticChar (ZMod p) (a : ZMod p) = ε := by
  have : Fact p.Prime := ⟨hp⟩
  rcases he with rfl | rfl
  · exact ⟨1,Nat.coprime_one_left _, by intro; rw [Nat.cast_one, map_one]⟩
  have hc : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  obtain ⟨a,ha⟩ := quadraticChar_exists_neg_one' hc
  refine ⟨(a : ZMod p).val, (ZMod.isUnit_iff_coprime _ _).mp ?_, ?_⟩
  · rw [ZMod.natCast_zmod_val]
    exact a.isUnit
  · intro
    rwa [ZMod.natCast_zmod_val]

end Erdos66.Slope
end
end
end F19
section F20


/-!
Section 2. A single coloring for every list selected from a fixed finite
family of positive rational squares. Only the auxiliary prime is confined
to a progression. The center, offset and all signs may vary after coloring.
-/

section

namespace Erdos66

open Filter Finset

namespace Radicals

variable {I : Type} {a b : I → ℕ} {p k : ℕ}

theorem ratio_coloring_all [Fintype I] (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hk : 0 < k) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      (∀ i, SquareMod p (a i * b i)) → ∃ n : ℕ, ∃ C : ZMod p → Fin n,
        n ^ (k ^ 2) ≤ L * p ∧ RatioBound a b k C := by
  let N := ∏ i, a i * b i
  have hN : 0 < N := prod_pos (fun i _ ↦ Nat.mul_pos (ha i) (hb i))
  apply ratio_coloring_split ha hb (Nat.mul_pos (by decide : 0 < 8) hN)
    (Nat.coprime_one_left _) hk
  intro l _ hl i
  have hd : a i * b i ∣ N := dvd_prod_of_mem _ (mem_univ i)
  have hχ := Slope.character_one (hl.of_dvd (dvd_mul_right 8 N))
    (Nat.mul_pos (ha i) (hb i)) (hl.of_dvd (hd.trans (dvd_mul_left _ _)))
  have hn : ((a i * b i : ℕ) : ZMod l) ≠ 0 := by
    intro hz
    rw [hz, quadraticChar_zero] at hχ
    exact zero_ne_one hχ
  obtain ⟨r, hr⟩ := (quadraticChar_one_iff_isSquare hn).mp hχ
  exact ⟨r, fun h ↦ hn (by rw [hr, h, zero_mul]), by rw [sq, ← hr]⟩

theorem cast_fraction {K : Type} [DivisionRing K] {q : ℚ} (hq : 0 < q) :
    (q : K) = (q.num.natAbs : K) / q.den := by
  rw [Rat.cast_def, ← Int.cast_natCast q.num.natAbs, Int.natAbs_of_nonneg (Rat.num_pos.mpr hq).le]

theorem eventually_units [Fintype I] (ha : ∀ i, 0 < a i) :
    ∀ᶠ p : ℕ in atTop, ∀ i, (a i : ZMod p) ≠ 0 := by
  apply eventually_all.mpr
  intro i
  filter_upwards [eventually_gt_atTop (a i)] with p hp
  exact mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt (ha i) hp)

variable [Fact p.Prime]

theorem product_split {m n : ℕ} (hm : (m : ZMod p) ≠ 0) (hn : (n : ZMod p) ≠ 0)
    (hs : IsSquare ((m : ZMod p) / n)) : SquareMod p (m * n) := by
  obtain ⟨r, hr⟩ := hs
  have he : (r * n) ^ 2 = (m : ZMod p) * n := by
    rw [mul_pow, sq r, ← hr]
    field_simp
  refine ⟨r * n, ?_, by rw [Nat.cast_mul, he]⟩
  intro hz
  exact mul_ne_zero hm hn (by rw [← he, hz, zero_pow (by decide : 2 ≠ 0)])

theorem pair_split (hs : ∀ i, SquareMod p (a i * b i)) (i : I × I) :
    SquareMod p ((a i.1 * b i.2) * (b i.1 * a i.2)) := by
  obtain ⟨x, hx, hx'⟩ := hs i.1
  obtain ⟨y, hy, hy'⟩ := hs i.2
  refine ⟨x * y, mul_ne_zero hx hy, ?_⟩
  rw [mul_pow, hx', hy', ← Nat.cast_mul, mul_mul_mul_comm (a i.1) (b i.2), mul_comm (b i.2)]

theorem pair_bound {ι : Type} {C : ZMod p → ι} {J : Type} (hk : 0 < k)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hu : ∀ i, (a i : ZMod p) ≠ 0)
    (hc : RatioBound (fun i : I × I ↦ a i.1 * b i.2) (fun i ↦ b i.1 * a i.2) k C)
    (T : Finset J) (f : J → I) (r : J → ZMod p) (t z : ZMod p) (hz : z ≠ 0)
    (he : ∀ i ∈ T, (b (f i) : ZMod p) * (r i) ^ 2 = a (f i) * z ^ 2)
    (hi : ∀ i ∈ T, ∀ j ∈ T, a (f i) * b (f j) = a (f j) * b (f i) → i = j)
    (hr : ∀ i ∈ T, C (t + r i) = C (t - r i)) : T.card < k := by
  by_cases h : T.Nonempty
  · obtain ⟨j, hj⟩ := h
    have hj0 : r j ≠ 0 := by
      intro h0
      apply mul_ne_zero (hu (f j)) (pow_ne_zero 2 hz)
      rw [← he j hj, h0, zero_pow (by decide : 2 ≠ 0), mul_zero]
    apply hc T (fun i ↦ (f i, f j)) t (r j) r hj0 (hr j hj) hr
    · intro i h
      simp only [Nat.cast_mul]
      calc
        _ = (a (f j) : ZMod p) * (b (f i) * r i ^ 2) := by ring
        _ = (a (f i) : ZMod p) * (a (f j) * z ^ 2) := by rw [he i h]; ring
        _ = _ := by rw [← he j hj]; ring
    · intro i h v hv heq
      apply hi i h v hv
      apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (hb (f j)) (ha (f j)))
      rw [mul_mul_mul_comm, heq, mul_mul_mul_comm]
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    exact hk

end Radicals

open Radicals

/-- One coloring controls every sublist of pairwise distinct rational squares.
The exponent bound on the palette is given in integral form. -/
theorem symmetric_coloring {I : Type} [Fintype I] {q : I → ℚ} {k : ℕ}
    (hq : ∀ i, 0 < q i) (hk : 0 < k) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      (∀ i, IsSquare (q i : ZMod p)) → ∃ n : ℕ, ∃ C : ZMod p → Fin n,
        n ^ (k ^ 2) ≤ L * p ∧
        ∀ {J : Type} (T : Finset J) (f : J → I) (r : J → ZMod p) (t z : ZMod p),
          z ≠ 0 → Set.InjOn (q ∘ f) ↑T → (∀ i ∈ T, r i ^ 2 = (q (f i) : ZMod p)) →
          #(T.filter fun i ↦ C (t + r i * z) = C (t - r i * z)) < k := by
  let a := fun i ↦ (q i).num.natAbs
  let b := fun i ↦ (q i).den
  have ha (i : I) : 0 < a i := Int.natAbs_pos.mpr (Rat.num_pos.mpr (hq i)).ne'
  have hb (i : I) : 0 < b i := (q i).pos
  have hq' (i : I) : (a i : ℚ) / b i = q i := by
    simpa only [Rat.cast_id] using (cast_fraction (K := ℚ) (hq i)).symm
  obtain ⟨L, hL, hs⟩ := ratio_coloring_all
    (fun i : I × I ↦ Nat.mul_pos (ha i.1) (hb i.2))
    (fun i ↦ Nat.mul_pos (hb i.1) (ha i.2)) hk
  refine ⟨L, hL, ?_⟩
  filter_upwards [hs, eventually_units ha, eventually_units hb] with p hp hua hub
  intro _ hsplit
  have hu (i : I) : SquareMod p (a i * b i) :=
    product_split (hua i) (hub i) (by rw [← cast_fraction (hq i)]; exact hsplit i)
  obtain ⟨n, C, hn, hc⟩ := hp (pair_split hu)
  refine ⟨n, C, hn, ?_⟩
  intro J T f r t z hz hi hr
  apply pair_bound hk ha hb hua hc _ f (fun i ↦ r i * z) t z hz
  · intro i h
    rw [mul_pow, hr i (mem_filter.mp h).1, cast_fraction (hq (f i))]
    change (b (f i) : ZMod p) * (a (f i) / (b (f i) : ZMod p) * z ^ 2) = _
    have h0 := hub (f i)
    field_simp
  · intro i h j hj he
    apply hi (mem_filter.mp h).1 (mem_filter.mp hj).1
    change q (f i) = q (f j)
    rw [← hq', ← hq', div_eq_div_iff (by exact_mod_cast (hb (f i)).ne')
      (by exact_mod_cast (hb (f j)).ne')]
    exact_mod_cast he
  · exact fun i h ↦ (mem_filter.mp h).2

end Erdos66
end
end F20
section F21


/-! The common plane and prefix conventions of §§3 and 4.2. -/

section

open Finset
open scoped Classical

noncomputable section

namespace Erdos66.Remote

abbrev Planes (F : Type*) := Fin 16 → F × F

abbrev Shifts (F : Type*) := Fin 16 → Planes F → F × F

variable {F : Type*}

def Prefix (l : ℕ) (x y : Planes F) : Prop :=
  ∀ i : Fin 16, i.val < l → x i = y i

def PrefixShift (f : Shifts F) : Prop :=
  ∀ (i : Fin 16) (x y : Planes F), Prefix i.val x y → f i x = f i y

variable [Field F]

def planarWord (E : (i : Fin 16) → ℕ → Finset (F × F)) (f : Shifts F)
    (U : Planes F ≃ₗ[F] Planes F) (idx : Fin 16 → ℕ) (x : Planes F) : Prop :=
  ∀ i, U x i - f i (U x) ∈ E i (idx i)

def accepts (D : Fin 16 → Finset (F × F)) (f : Shifts F) (x : Planes F) : Prop :=
  ∀ i, x i - f i x ∈ D i

theorem planarWord_accepts {E : (i : Fin 16) → ℕ → Finset (F × F)} {f : Shifts F}
    {U : Planes F ≃ₗ[F] Planes F} {idx m : Fin 16 → ℕ} {x : Planes F}
    (hm : ∀ i, idx i < m i) (hw : planarWord E f U idx x) :
    accepts (fun i ↦ (range (m i)).biUnion (E i)) f (U x) :=
  fun i ↦ mem_biUnion.mpr ⟨idx i, mem_range.mpr (hm i), hw i⟩

end Erdos66.Remote
end
end
end F21
section F22


/-! The two properties of raw decoding needed by the tests in §4.3. -/

section
open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Remote

structure Decoder (F : Type*) [Field F] (q : ℕ) where
  π : ℕ → Planes F
  H : Finset (Planes F)
  K : ℕ
  borrow : ∀ x < q, ∀ y < q, ∃ h ∈ H, π (x+y) - π y - h = π x
  size : ∀ a : Planes F, ((range q).filter (fun x ↦ π x = a)).card ≤ K

end Erdos66.Remote
end
end
end F22
section F23


/-! Raw digits for the sixteen planes. The initial factor M includes
all slope indices and the buffer. No assumption on either summand being
in the accepted word set is needed for the borrow formula. -/

section
open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit.Raw
open Remote

def pos (p M f j : ℕ) := M * (p*f)^j

def tail (p M f x j : ℕ) := x / pos p M f j

def value (p M f x j : ℕ) : ZMod p := tail p M f x j

def proj (p M f x : ℕ) : Planes (ZMod p) :=
  fun i ↦ (value p M f x (2*i.val), value p M f x (2*i.val+1))

def carry (x y d : ℕ) : Bool := decide (d ≤ x % d + y % d)

def shifts (p : ℕ) : Finset (Planes (ZMod p)) :=
  (univ : Finset (Planes Bool)).image
    (fun b i ↦ (((b i).1.toNat : ZMod p), ((b i).2.toNat : ZMod p)))

theorem shifts_card (p : ℕ) : #(shifts p) ≤ 2^32 := by
  refine card_image_le.trans ?_
  change #(univ : Finset (Fin 16 → Bool × Bool)) ≤ 2^32
  rw [card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  exact le_rfl

variable {p M f K Q : ℕ}

theorem pos_pos (hp : 0 < p) (hM : 0 < M) (hf : 0 < f) (j : ℕ) :
    0 < pos p M f j := Nat.mul_pos hM (pow_pos (Nat.mul_pos hp hf) _)

theorem div_add (x y : ℕ) {d : ℕ} (hd : 0 < d) :
    (x+y)/d = x/d+y/d+(carry x y d).toNat := by
  rw [Nat.add_div hd]
  by_cases h : d ≤ x%d + y%d <;> simp [carry, h]

theorem value_add (hp : 0 < p) (hM : 0 < M) (hf : 0 < f) (x y j : ℕ) :
    value p M f (x+y) j - value p M f y j - (carry x y (pos p M f j)).toNat =
      value p M f x j := by
  unfold value tail
  rw [div_add x y (pos_pos hp hM hf j), Nat.cast_add, Nat.cast_add, add_sub_right_comm,
    add_sub_cancel_right, add_sub_cancel_right]

theorem borrow (hp : 0 < p) (hM : 0 < M) (hf : 0 < f) (x y : ℕ) :
    ∃ h ∈ shifts p, proj p M f (x+y) - proj p M f y - h = proj p M f x := by
  let b : Planes Bool := fun i ↦ (carry x y (pos p M f (2*i.val)),
    carry x y (pos p M f (2*i.val+1)))
  refine ⟨_, mem_image_of_mem _ (mem_univ b), ?_⟩
  funext i
  exact Prod.ext (value_add hp hM hf x y (2*i.val))
    (value_add hp hM hf x y (2*i.val+1))

def fillers (p M f : ℕ) (hf : 0 < f) (x : ℕ) : Fin 32 → Fin f :=
  fun j ↦ ⟨(tail p M f x j.val / p) % f, Nat.mod_lt _ hf⟩

theorem tail_succ (p M f x j : ℕ) :
    tail p M f x (j+1) = tail p M f x j / p / f := by
  simp only [tail, pos, pow_succ, Nat.div_div_eq_div_mul, Nat.mul_assoc]

theorem value_eq {x y : ℕ} (he : proj p M f x = proj p M f y)
    {j : ℕ} (hj : j < 32) : value p M f x j = value p M f y j := by
  let i : Fin 16 := ⟨j/2, by omega⟩
  have H := congrFun he i
  rcases (show j = 2*i.val ∨ j = 2*i.val+1 by unfold i; simp; omega) with h | h
  · rw [h]
    exact congrArg Prod.fst H
  · rw [h]
    exact congrArg Prod.snd H

theorem eq_of_mod_div {a b d : ℕ} (hm : a%d = b%d) (hd : a/d = b/d) : a = b := by
  calc
    _ = a%d + d*(a/d) := (Nat.mod_add_div _ _).symm
    _ = b := by rw [hm, hd, Nat.mod_add_div]

theorem tail_eq (hf : 0 < f) {x y : ℕ} (he : proj p M f x = proj p M f y)
    (hfill : fillers p M f hf x = fillers p M f hf y)
    (ht : tail p M f x 32 = tail p M f y 32) :
    ∀ j ≤ 32, tail p M f x j = tail p M f y j := by
  intro j hj
  induction hj using Nat.decreasingInduction with
  | of_succ j hj ih =>
    rw [tail_succ, tail_succ] at ih
    have H : tail p M f x j % p = tail p M f y j % p :=
      (ZMod.natCast_eq_natCast_iff' _ _ p).mp (value_eq he hj)
    have hval := congrArg Fin.val (congrFun hfill ⟨j,hj⟩)
    exact eq_of_mod_div H (eq_of_mod_div hval ih)
  | self => exact ht

theorem size (hp : 0 < p) (hM : 0 < M) (hf : 0 < f)
    (hQ : Q ≤ K * pos p M f 32) (a : Planes (ZMod p)) :
    #((range Q).filter (fun x ↦ proj p M f x = a)) ≤ K * (M * f^32) := by
  let T := range K ×ˢ range M ×ˢ (univ : Finset (Fin 32 → Fin f))
  have hc : #T = K*(M*f^32) := by
    simp [T]
  rw [← hc]
  refine card_le_card_of_injOn (fun x ↦ (tail p M f x 32, x%M, fillers p M f hf x)) ?_ ?_
  · intro x hx
    have hlt := (mem_range.mp (mem_filter.mp hx).1).trans_le hQ
    exact mk_mem_product (mem_range.mpr ((Nat.div_lt_iff_lt_mul (pos_pos hp hM hf 32)).mpr hlt))
      (mk_mem_product (mem_range.mpr (Nat.mod_lt x hM)) (mem_univ _))
  · intro x hx y hy hxy
    have he := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have ht := tail_eq hf he (congrArg (fun t ↦ t.2.2) hxy) (congrArg Prod.fst hxy) 0
      (Nat.zero_le _)
    simp only [tail, pos, pow_zero, Nat.mul_one] at ht
    exact eq_of_mod_div (congrArg (fun t ↦ t.2.1) hxy) ht

def decoder (p M f K Q : ℕ) [hp : Fact p.Prime] (hM : 0 < M) (hf : 0 < f)
    (hQ : Q ≤ K * pos p M f 32) : Decoder (ZMod p) Q where
  π := proj p M f
  H := shifts p
  K := K * (M * f^32)
  borrow x _ y _ := borrow hp.out.pos hM hf x y
  size a := by
    refine le_trans (le_of_eq ?_) (size hp.out.pos hM hf hQ a)
    exact congrArg Finset.card (filter_congr_decidable (range Q) (fun x ↦ proj p M f x = a) _)

end Erdos66.Digit.Raw
end
end
end F23
section F24


/-!
Section 4.1. Ordered pairs on two complete parabolas with a common
sum of slope parameters. The origin is still allowed in this file.
-/

section

open Finset

namespace Erdos66

variable {F : Type*} [Field F] {u v H a b : F}

/-- Completing the square is reversible, including the double-root case. -/
theorem parabola_discriminant (hu : u ≠ 0) (hv : v ≠ 0) (hH : H ≠ 0)
    (hs : u + v = H) (a b x : F) :
    x ^ 2 / u + (a - x) ^ 2 / v = b ↔
      (H * x / u - a) ^ 2 = (v / u) * (H * b - a ^ 2) := by
  have he : (H * x / u - a) ^ 2 - (v / u) * (H * b - a ^ 2) =
      H * v / u * (x ^ 2 / u + (a - x) ^ 2 / v - b) := by
    subst H
    field_simp
    ring
  rw [← sub_eq_zero (a := (H * x / u - a) ^ 2), he,
    mul_eq_zero, or_iff_right (div_ne_zero (mul_ne_zero hH hv) hu), sub_eq_zero]

theorem parabola_normalized_square (hu : u ≠ 0) (hv : v ≠ 0) (hH : H ≠ 0)
    (hs : u + v = H) (a b x : F) :
    x ^ 2 / u + (a - x) ^ 2 / v = b ↔
      (x / u - a / H) ^ 2 = (v / u) * (H * b - a ^ 2) / H ^ 2 := by
  have he : x / u - a / H = (H * x / u - a) / H := by field_simp
  rw [he, div_pow, div_left_inj' (pow_ne_zero 2 hH)]
  exact parabola_discriminant hu hv hH hs a b x

theorem parabola_pair_symmetric (hu : u ≠ 0) (hv : v ≠ 0) (hH : H ≠ 0)
    (hs : u + v = H) {x y : F} (hxy : x ≠ y)
    (hx : x ^ 2 / u + (a - x) ^ 2 / v = b)
    (hy : y ^ 2 / u + (a - y) ^ 2 / v = b) :
    y / u - a / H = -(x / u - a / H) ∧ x / u - a / H ≠ 0 := by
  have he := ((parabola_normalized_square hu hv hH hs a b y).mp hy).trans
    ((parabola_normalized_square hu hv hH hs a b x).mp hx).symm
  have hne : y / u - a / H ≠ x / u - a / H :=
    fun h ↦ hxy ((div_left_inj' hu).mp (sub_left_inj.mp h)).symm
  have hneg := (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left hne
  refine ⟨hneg, fun h ↦ hne ?_⟩
  rw [hneg, h, neg_zero]

section Counting

variable [DecidableEq F] [Fintype F]

theorem quadratic_char_div (v : F) (hu : u ≠ 0) :
    quadraticChar F (v / u) = quadraticChar F u * quadraticChar F v := by
  have h := quadraticChar_sq_one hu
  calc
    _ = quadraticChar F u ^ 2 * quadraticChar F (v / u) := by rw [h, one_mul]
    _ = _ := by rw [pow_two, mul_assoc, ← map_mul, mul_div_cancel₀ _ hu]

/-- The cardinality is that of first abscissae. The other abscissa is uniquely a-x. -/
theorem parabola_card (hF : ringChar F ≠ 2) (hu : u ≠ 0) (hv : v ≠ 0)
    (hH : H ≠ 0) (hs : u + v = H) (a b : F) :
    ((univ.filter fun x : F ↦ x ^ 2 / u + (a - x) ^ 2 / v = b).card : ℤ) =
      1 + quadraticChar F u * quadraticChar F v * quadraticChar F (H * b - a ^ 2) := by
  let D := (v / u) * (H * b - a ^ 2)
  let f := fun x : F ↦ H * x / u - a
  have hf : Function.Bijective f := by
    refine ⟨fun x y h ↦ ?_, fun z ↦ ⟨(z + a) * u / H, ?_⟩⟩
    · exact mul_left_cancel₀ hH ((div_left_inj' hu).mp (sub_left_inj.mp h))
    · unfold f
      field_simp
      ring
  have hc : (univ.filter fun x : F ↦ x ^ 2 / u + (a - x) ^ 2 / v = b).card =
      {x : F | x ^ 2 = D}.toFinset.card := by
    apply card_bijective f hf
    intro x
    simpa only [mem_filter, mem_univ, true_and, Set.mem_toFinset, Set.mem_ofPred_eq] using
      parabola_discriminant hu hv hH hs a b x
  rw [hc, quadraticChar_card_sqrts hF, add_comm]
  unfold D
  rw [map_mul, quadratic_char_div _ hu]

theorem parabola_fixed_sum {ι : Type*} (hF : ringChar F ≠ 2)
    (s : Finset ι) (u v : ι → F) (hH : H ≠ 0)
    (h : ∀ i ∈ s, u i ≠ 0 ∧ v i ≠ 0 ∧ u i + v i = H) (a b : F) :
    (∑ i ∈ s, ((univ.filter fun x : F ↦
      x ^ 2 / u i + (a - x) ^ 2 / v i = b).card : ℤ)) =
      (s.card : ℤ) + (∑ i ∈ s, quadraticChar F (u i) * quadraticChar F (v i)) *
        quadraticChar F (H * b - a ^ 2) := by
  calc
    _ = ∑ i ∈ s, (1 + quadraticChar F (u i) * quadraticChar F (v i) *
        quadraticChar F (H * b - a ^ 2)) := by
      refine sum_congr rfl fun i hi ↦ ?_
      obtain ⟨hu, hv, hs⟩ := h i hi
      exact parabola_card hF hu hv hH hs _ _
    _ = _ := by rw [sum_add_distrib, ← sum_mul]; simp

/-- Distinct first abscissae on fixed slopes cannot have multiplicity above two. -/
theorem parabola_card_le_two (hF : ringChar F ≠ 2) (hu : u ≠ 0) (hv : v ≠ 0)
    (hH : H ≠ 0) (hs : u + v = H) (a b : F) :
    (univ.filter fun x : F ↦ x ^ 2 / u + (a - x) ^ 2 / v = b).card ≤ 2 := by
  have he := parabola_card hF hu hv hH hs a b
  rw [← quadratic_char_div _ hu, ← map_mul] at he
  by_cases h : v / u * (H * b - a ^ 2) = 0
  · rw [h, quadraticChar_zero] at he
    omega
  rcases quadraticChar_dichotomy h with hχ | hχ <;> omega

end Counting

/-- Given a sign class and a square-root list, every pair of distinct roots
with matching first labels produces a collision in one common symmetric test.
No independence of the labels or of different slope pairs enters. -/
theorem parabola_group_collisions {ι Color : Type*} {k : ℕ} (hk : 0 < k)
    (C : F → Color) (u v r : ι → F) (ρ a b : F) (s : Finset ι) (hH : H ≠ 0)
    (h : ∀ i ∈ s, u i ≠ 0 ∧ v i ≠ 0 ∧ u i + v i = H ∧ r i ≠ 0 ∧ v i / u i = r i ^ 2 * ρ)
    (hsep : ∀ t z : F, z ≠ 0 → ∀ w ⊆ s,
      (∀ i ∈ w, C (t + r i * z) = C (t - r i * z)) → w.card < k)
    (w : Finset ι) (hw : w ⊆ s)
    (hits : ∀ i ∈ w, ∃ x y : F, x ≠ y ∧
      x ^ 2 / u i + (a - x) ^ 2 / v i = b ∧ y ^ 2 / u i + (a - y) ^ 2 / v i = b ∧
      C (x / u i) = C (y / u i)) :
    w.card < k := by
  rcases w.eq_empty_or_nonempty with hem | ⟨i, hi⟩
  · rw [hem, card_empty]
    exact hk
  obtain ⟨x, y, hxy, hx, hy, _⟩ := hits i hi
  obtain ⟨hu, hv, hs, hr, hρ⟩ := h i (hw hi)
  let z := (x / u i - a / H) / r i
  have hz : z ≠ 0 := div_ne_zero (parabola_pair_symmetric hu hv hH hs hxy hx hy).2 hr
  have hz2 : z ^ 2 = ρ * (H * b - a ^ 2) / H ^ 2 := by
    unfold z
    rw [div_pow, (parabola_normalized_square hu hv hH hs a b x).mp hx, hρ]
    field_simp
  apply hsep (a / H) z hz w hw
  intro j hj
  obtain ⟨x', y', hxy', hx', hy', hc⟩ := hits j hj
  obtain ⟨hu', hv', hs', _, hρ'⟩ := h j (hw hj)
  have hneg := (parabola_pair_symmetric hu' hv' hH hs' hxy' hx' hy').1
  have hsq : (x' / u j - a / H) ^ 2 = (r j * z) ^ 2 := by
    rw [(parabola_normalized_square hu' hv' hH hs' a b x').mp hx', hρ', mul_pow, hz2]
    ring
  have hyx : y' / u j = a / H - (x' / u j - a / H) := by
    rw [eq_sub_iff_add_eq]
    rw [sub_eq_iff_eq_add.mp hneg]
    ring
  rw [hyx] at hc
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he
  · rw [he, sub_eq_iff_eq_add.mp he, add_comm (r j * z)] at hc
    exact hc
  · rw [he, sub_neg_eq_add, sub_eq_iff_eq_add.mp he, add_comm (-(r j * z)),
      ← sub_eq_add_neg] at hc
    exact hc.symm

end Erdos66
end
end F24
section F25


/-!
Section 4.1. A deterministic version of the patch argument.
Take the new points on the vertical axis. A finite family of forbidden
linear relations suffices to control all nonzero targets simultaneously.
-/

section

open Finset

namespace Erdos66

/-- Evaluation can be made faithful on a fixed family of linear forms as long
as there are fewer forms than elements of the coefficient field. -/
theorem exists_faithful_evaluation {J F V : Type*} [Fintype J] [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] (f : J → Module.Dual F V)
    (hc : Fintype.card J < Fintype.card F) :
    ∃ z : V, ∀ i, f i z = 0 → f i = 0 := by
  classical
  let I := {i : J // f i ≠ 0}
  let p := fun i : I ↦ LinearMap.ker (f i.val)
  have hne (i : I) : p i ≠ ⊤ := fun e ↦ i.property (LinearMap.ker_eq_top.mp e)
  have hc' := (Fintype.card_le_of_injective (fun i : I ↦ i.val) Subtype.val_injective).trans_lt hc
  have hcard : (univ : Finset I).card < ENat.card F := by
    rw [card_univ, ENat.card_eq_coe_fintype_card]
    exact_mod_cast hc'
  obtain ⟨z, hz⟩ := Set.ssubset_univ_iff_nonempty_compl.mp
    (Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt univ p hne hcard)
  refine ⟨z, fun i hi ↦ ?_⟩
  by_contra h
  exact hz (Set.mem_iUnion.mpr ⟨⟨i, h⟩, Set.mem_iUnion.mpr ⟨mem_univ _, hi⟩⟩)

namespace Patch

variable {R I F : Type*} [Field F]

noncomputable def form (q : R × Bool) : Module.Dual F (R → F) :=
  if q.2 then LinearMap.proj q.1 else -(LinearMap.proj q.1)

theorem form_opposite (q : R × Bool) (z : R → F) :
    form (q.1, !q.2) z = -form q z := by
  rcases q with ⟨i, b⟩
  cases b <;> simp [form]

section Probe
variable [DecidableEq R]

def probe (F : Type*) [Field F] (q : R × Bool) (i : R) : F :=
  if i = q.1 then (if q.2 then 1 else -1) else 0

theorem at_self (q : R × Bool) : form q (probe F q) = 1 := by
  rcases q with ⟨i, b⟩
  cases b <;> simp [form, probe]

theorem at_other {q r : R × Bool} (hne : r.1 ≠ q.1) : form r (probe F q) = 0 := by
  unfold form
  split <;> simp [probe, hne]

theorem at_distinct {q r : R × Bool} (hne : r ≠ q) :
    form r (probe F q) = 0 ∨ form r (probe F q) = -1 := by
  by_cases h : r.1 = q.1
  · right
    rcases q with ⟨i, b⟩
    rcases r with ⟨j, d⟩
    change j = i at h
    subst j
    cases b <;> cases d <;> simp_all [form, probe]
  · exact Or.inl (at_other h)

end Probe

theorem forms_injective (h2 : (2 : F) ≠ 0) :
    Function.Injective (form (R := R) (F := F)) := by
  classical
  intro q r h
  by_contra hne
  have he : form q (probe F r) = 1 := by rw [h, at_self]
  rcases at_distinct (F := F) hne with hz | hn
  · exact zero_ne_one (hz.symm.trans he)
  · exact h2 (by rw [one_add_one_eq_two.symm, ← eq_neg_iff_add_eq_zero]; exact he.symm.trans hn)

/-- Equal formal two-term sums either cancel or have the same two indices. -/
theorem formal_pair {q r s t : R × Bool} (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (h4 : (4 : F) ≠ 0) (h : form (F := F) q + form r = form s + form t)
    (hn : form (F := F) q + form r ≠ 0) : q = s ∨ q = t := by
  classical
  by_contra hc
  obtain ⟨hqs, hqt⟩ := not_or.mp hc
  have he := DFunLike.congr_fun h (probe F q)
  rw [LinearMap.add_apply, LinearMap.add_apply, at_self] at he
  have hr : form r (probe F q) = 0 ∨ form r (probe F q) = 1 := by
    by_cases e : r.1 = q.1
    · right
      rcases q with ⟨i, b⟩
      rcases r with ⟨j, d⟩
      change j = i at e
      subst j
      cases b <;> cases d <;> simp_all [form, probe]
    · exact Or.inl (at_other e)
  rcases hr with hr | hr <;>
    rcases at_distinct (F := F) (Ne.symm hqs) with hs | hs <;>
      rcases at_distinct (F := F) (Ne.symm hqt) with ht | ht <;>
        rw [hr, hs, ht] at he
  all_goals
    first
    | exact (one_ne_zero : (1 : F) ≠ 0) (by linear_combination he)
    | exact h2 (by linear_combination he)
    | exact h3 (by linear_combination he)
    | exact h4 (by linear_combination he)

abbrev Tests (R I : Type*) :=
  (R × Bool) ⊕ ((R × Bool) × (R × Bool)) ⊕
    ((R × Bool) × (R × Bool) × (R × Bool) × (R × Bool)) ⊕
    ((R × Bool) × (R × Bool) × (R × Bool) × I × I × I)

noncomputable def relation (A : I → F) : Tests R I → Module.Dual F (R → F)
  | .inl q => form q
  | .inr (.inl (q, r)) => form q - form r
  | .inr (.inr (.inl (q, r, s, t))) => (form q + form r) - (form s + form t)
  | .inr (.inr (.inr (q, r, s, i, j, l))) =>
    (A j - A l) • form q + (A l - A i) • form r + (A i - A j) • form s

structure Good (A : I → F) (z : R → F) : Prop where
  nz : ∀ q, form q z ≠ 0
  inj : Function.Injective (fun q ↦ form q z)
  pair : ∀ q r s t, form q z + form r z = form s z + form t z →
    form q z + form r z ≠ 0 → q = s ∨ q = t
  triple : ∀ q r s, q.1 ≠ r.1 → q.1 ≠ s.1 → ∀ i j l, A j ≠ A l →
    (A j - A l) * form q z + (A l - A i) * form r z + (A i - A j) * form s z ≠ 0

theorem exists_good [Fintype R] [Fintype I] [Fintype F] (A : I → F)
    (hc : Fintype.card (Tests R I) < Fintype.card F) (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) (h4 : (4 : F) ≠ 0) : ∃ z : R → F, Good A z := by
  classical
  obtain ⟨z, hz⟩ := exists_faithful_evaluation (relation (R := R) A) hc
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · intro q he
    have h : form q = (0 : Module.Dual F (R → F)) := hz (.inl q) he
    exact one_ne_zero (by rw [← at_self (F := F) q, h]; rfl)
  · intro q r he
    have h : form q - form r = (0 : Module.Dual F (R → F)) :=
      hz (.inr (.inl (q, r))) (sub_eq_zero.mpr he)
    exact forms_injective h2 (sub_eq_zero.mp h)
  · intro q r s t he hn
    have h : (form q + form r) - (form s + form t) = (0 : Module.Dual F (R → F)) :=
      hz (.inr (.inr (.inl (q, r, s, t)))) (sub_eq_zero.mpr he)
    exact formal_pair h2 h3 h4 (sub_eq_zero.mp h)
      (fun h0 ↦ hn (DFunLike.congr_fun h0 z))
  · intro q r s hqr hqs i j l hne he
    have h := hz (.inr (.inr (.inr (q, r, s, i, j, l)))) he
    have e := DFunLike.congr_fun h (probe F q)
    have hzero : A j - A l = 0 := by
      simpa only [relation, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, at_self,
        at_other hqr.symm, at_other hqs.symm, mul_one, mul_zero, add_zero,
        LinearMap.zero_apply] using e
    exact hne (sub_eq_zero.mp hzero)

section Bounds
variable {A : I → F} {z : R → F}

/-- At most two signed patch points can contribute as the first point of
a patch-patch sum at a nonzero vertical target. -/
theorem Good.pair_bound (h : Good A z) (b : F) (hb : b ≠ 0)
    (s : Finset (R × Bool)) (hs : ∀ q ∈ s, ∃ r, form q z + form r z = b) :
    s.card ≤ 2 := by
  classical
  rcases s.eq_empty_or_nonempty with he | ⟨q, hq⟩
  · simp [he]
  obtain ⟨r, hr⟩ := hs q hq
  refine (card_le_card (t := {q, r}) ?_).trans card_le_two
  intro x hx
  obtain ⟨y, hy⟩ := hs x hx
  exact mem_insert.mpr ((h.pair x y q r (hy.trans hr.symm) (hy ▸ hb)).imp_right
    (fun e ↦ mem_singleton.mpr e))

/-- On a fixed nonvertical target, at most two keys, hence at most four
signed points, can connect to any of the ordinary parabolas. -/
theorem Good.mixed_bound (h : Good A z) (x b : F) (s : Finset (R × Bool))
    (hs : ∀ q ∈ s, ∃ i, form q z + x * A i = b) : s.card ≤ 4 := by
  classical
  have hkeys : (s.image Prod.fst).card ≤ 2 := by
    by_contra! hc
    obtain ⟨u, v, w, hu, hv, hw, huv, huw, hvw⟩ := two_lt_card_iff.mp hc
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hu
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hv
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hw
    obtain ⟨i, hi⟩ := hs q hq
    obtain ⟨j, hj⟩ := hs r hr
    obtain ⟨l, hl⟩ := hs t ht
    have hne : A j ≠ A l := by
      intro e
      rw [e] at hj
      exact hvw (congrArg Prod.fst (h.inj (add_right_cancel (hj.trans hl.symm))))
    apply h.triple q r t huv huw i j l hne
    rw [eq_sub_of_add_eq hi, eq_sub_of_add_eq hj, eq_sub_of_add_eq hl]
    ring
  have hsub : s ⊆ s.image Prod.fst ×ˢ (univ : Finset Bool) := by
    intro q hq
    exact mem_product.mpr ⟨mem_image_of_mem _ hq, mem_univ _⟩
  have hl := card_le_card hsub
  rw [card_product, card_univ, Fintype.card_bool] at hl
  omega

end Bounds

section Slopes
variable [LinearOrder I]

/-- The same key is used at both ends of an unordered pair of slopes. -/
def orient (q : I × I) : (I × I) × Bool :=
  if q.1 < q.2 then (q, true) else (q.swap, false)

theorem orient_injective : Function.Injective (orient (I := I)) := by
  intro q r e
  unfold orient at e
  split at e <;> split at e <;> simp_all

theorem orient_swap (q : I × I) (hq : q.1 ≠ q.2) :
    orient q.swap = ((orient q).1, !(orient q).2) := by
  rcases lt_or_gt_of_ne hq with h | h
  · simp [orient, h, h.not_gt]
  · simp [orient, h, h.not_gt]

noncomputable def value (z : I × I → F) (q : I × I) : F := form (orient q) z

variable {A : I → F} {z : I × I → F}

theorem value_swap (z : I × I → F) (q : I × I) (hq : q.1 ≠ q.2) :
    value z q.swap = -value z q := by
  unfold value
  rw [orient_swap q hq, form_opposite]

theorem Good.value_injective (h : Good A z) : Function.Injective (value z) :=
  h.inj.comp orient_injective

theorem Good.zero_iff (h : Good A z) (q r : I × I) (hq : q.1 ≠ q.2) :
    value z q + value z r = 0 ↔ r = q.swap := by
  rw [add_comm, ← eq_neg_iff_add_eq_zero, ← value_swap z q hq, h.value_injective.eq_iff]

theorem Good.vertical_bound (h : Good A z) (b : F) (hb : b ≠ 0)
    (s : Finset (I × I)) (hs : ∀ q ∈ s, ∃ r, value z q + value z r = b) :
    s.card ≤ 2 := by
  classical
  rw [← card_image_of_injective s orient_injective]
  apply h.pair_bound b hb
  intro q hq
  obtain ⟨q, hmem, rfl⟩ := mem_image.mp hq
  obtain ⟨r, hr⟩ := hs q hmem
  exact ⟨orient r, hr⟩

theorem Good.ordinary_bound (h : Good A z) (x b : F) (s : Finset (I × I))
    (hs : ∀ q ∈ s, ∃ i, value z q + x * A i = b) : s.card ≤ 4 := by
  classical
  rw [← card_image_of_injective s orient_injective]
  apply h.mixed_bound x b
  intro q hq
  obtain ⟨q, hmem, rfl⟩ := mem_image.mp hq
  exact hs q hmem

end Slopes

/-- The size threshold depends only on the number of slopes, uniformly in A. -/
theorem exists_vertical_patch {m p : ℕ} [Fact p.Prime] (hp : 4 < p)
    (hc : Fintype.card (Tests (Fin m × Fin m) (Fin m)) < p) (A : Fin m → ZMod p) :
    ∃ z : Fin m × Fin m → ZMod p, Good A z := by
  have hn (j : ℕ) (hj : 0 < j) (hj' : j ≤ 4) : (j : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt hj (hj'.trans_lt hp))
  apply exists_good A
  · rwa [ZMod.card]
  · simpa using hn 2 (by decide) (by decide)
  · simpa using hn 3 (by decide) (by decide)
  · simpa using hn 4 (by decide) (by decide)

end Patch
end Erdos66
end
end F25
section F26


/-!
Section 4.1. We average over the finite set of all sign strings. Flipping
one endpoint of an off-diagonal pair preserves every other pair at that sum.
This gives an exact exponential moment before the simultaneous estimate.
-/

section

open Finset Real

namespace Erdos66

def indexPairs (m h : ℕ) : Finset (Fin m × Fin m) :=
  univ.filter fun q ↦ q.1.val + q.2.val = h

@[simp] theorem mem_indexPairs {m h : ℕ} {q : Fin m × Fin m} :
    q ∈ indexPairs m h ↔ q.1.val + q.2.val = h := by
  simp [indexPairs]

namespace Signs

variable {m h : ℕ}

def upper (m h : ℕ) := (indexPairs m h).filter fun q ↦ q.1 < q.2

@[simp] theorem mem_upper {q : Fin m × Fin m} :
    q ∈ upper m h ↔ q.1.val + q.2.val = h ∧ q.1 < q.2 := by
  simp [upper]

theorem upper_card (m h : ℕ) : 2 * (upper m h).card ≤ m := by
  let s := upper m h
  have hf : Set.InjOn Prod.fst (s : Set (Fin m × Fin m)) := by
    intro x hx y hy e
    obtain ⟨ex, _⟩ := mem_upper.mp hx
    obtain ⟨ey, _⟩ := mem_upper.mp hy
    exact Prod.ext e (Fin.ext (by omega))
  have hg : Set.InjOn Prod.snd (s : Set (Fin m × Fin m)) := by
    intro x hx y hy e
    obtain ⟨ex, _⟩ := mem_upper.mp hx
    obtain ⟨ey, _⟩ := mem_upper.mp hy
    exact Prod.ext (Fin.ext (by omega)) e
  have dis : Disjoint (s.image Prod.fst) (s.image Prod.snd) := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy, e⟩ := mem_image.mp hb
    obtain ⟨ex, lx⟩ := mem_upper.mp hx
    obtain ⟨ey, ly⟩ := mem_upper.mp hy
    omega
  have hle := card_le_univ (s.image Prod.fst ∪ s.image Prod.snd)
  rw [card_union_of_disjoint dis, card_image_of_injOn hf, card_image_of_injOn hg,
    Fintype.card_fin] at hle
  rw [two_mul]
  exact hle

def sign (ω : Fin m → Bool) (i : Fin m) : ℤ := if ω i then 1 else -1

theorem sign_cases (ω : Fin m → Bool) (i : Fin m) : sign ω i = 1 ∨ sign ω i = -1 := by
  unfold sign
  split <;> simp

def flipAt (i : Fin m) : (Fin m → Bool) ≃ (Fin m → Bool) where
  toFun ω j := if j = i then !(ω j) else ω j
  invFun ω j := if j = i then !(ω j) else ω j
  left_inv ω := by funext j; by_cases e : j = i <;> simp [e]
  right_inv ω := by funext j; by_cases e : j = i <;> simp [e]

theorem sign_flip_same (i : Fin m) (ω : Fin m → Bool) :
    sign (flipAt i ω) i = -sign ω i := by
  cases e : ω i <;> simp [flipAt, sign, e]

theorem sign_flip_other {i j : Fin m} (h : j ≠ i) (ω : Fin m → Bool) :
    sign (flipAt i ω) j = sign ω j := by simp [flipAt, sign, h]

def term (ω : Fin m → Bool) (q : Fin m × Fin m) : ℝ :=
  (sign ω q.1 : ℝ) * (sign ω q.2 : ℝ)

theorem term_cases (ω : Fin m → Bool) (q : Fin m × Fin m) :
    term ω q = 1 ∨ term ω q = -1 := by
  rcases sign_cases ω q.1 with hx | hx <;>
    rcases sign_cases ω q.2 with hy | hy <;> simp [term, hx, hy]

theorem flip_other_term {x y : Fin m × Fin m} (hx : x ∈ upper m h)
    (hy : y ∈ upper m h) (hne : y ≠ x) (ω : Fin m → Bool) :
    term (flipAt x.1 ω) y = term ω y := by
  obtain ⟨ex, lx⟩ := mem_upper.mp hx
  obtain ⟨ey, ly⟩ := mem_upper.mp hy
  have h₁ : y.1 ≠ x.1 := fun e ↦ hne (Prod.ext e (Fin.ext (by omega)))
  have h₂ : y.2 ≠ x.1 := by omega
  unfold term
  rw [sign_flip_other h₁, sign_flip_other h₂]

theorem paired_exp {u : ℝ} (hu : u = 1 ∨ u = -1) (t q : ℝ) :
    exp (t * (u + q)) + exp (t * (-u + q)) = 2 * cosh t * exp (t * q) := by
  rw [mul_add, mul_add, exp_add, exp_add, cosh_eq]
  rcases hu with rfl | rfl <;> simp only [neg_neg, mul_one, mul_neg] <;> ring

theorem moment (t : ℝ) (s : Finset (Fin m × Fin m)) (hs : s ⊆ upper m h) :
    (∑ ω : Fin m → Bool, exp (t * ∑ q ∈ s, term ω q)) =
      Fintype.card (Fin m → Bool) * (cosh t) ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    have hx : x ∈ upper m h := hs (mem_insert_self _ _)
    have hs' := (insert_subset_iff.mp hs).2
    let f := fun ω : Fin m → Bool ↦ exp (t * ∑ q ∈ insert x s, term ω q)
    let g := fun ω : Fin m → Bool ↦ exp (t * ∑ q ∈ s, term ω q)
    have hf (ω : Fin m → Bool) : f ω + f (flipAt x.1 ω) = 2 * cosh t * g ω := by
      have he : term (flipAt x.1 ω) x = -term ω x := by
        unfold term
        rw [sign_flip_same, sign_flip_other (mem_upper.mp hx).2.ne', Int.cast_neg, neg_mul]
      have hg : (∑ q ∈ s, term (flipAt x.1 ω) q) = ∑ q ∈ s, term ω q :=
        sum_congr rfl fun q hq ↦ flip_other_term hx (hs' hq) (ne_of_mem_of_not_mem hq hxs) ω
      unfold f g
      rw [sum_insert hxs, sum_insert hxs, he, hg]
      exact paired_exp (term_cases ω x) _ _
    have ht := sum_congr (s₁ := univ) rfl (fun ω _ ↦ hf ω)
    rw [sum_add_distrib, Equiv.sum_comp (flipAt x.1) f, ← mul_sum] at ht
    unfold g at ht
    rw [ih hs'] at ht
    rw [card_insert_of_notMem hxs, pow_succ]
    change (∑ ω, f ω) = _
    linarith only [ht]

theorem ordered_sum (ω : Fin m → Bool) (h : ℕ) :
    (∑ q ∈ indexPairs m h, term ω q) =
      2 * (∑ q ∈ upper m h, term ω q) +
        (((indexPairs m h).filter fun q ↦ q.1 = q.2).card : ℝ) := by
  let s := indexPairs m h
  let lower := s.filter fun q ↦ q.2 < q.1
  let diag := s.filter fun q ↦ q.1 = q.2
  have hlower : (∑ q ∈ lower, term ω q) = ∑ q ∈ upper m h, term ω q := by
    refine sum_bij' (fun q _ ↦ q.swap) (fun q _ ↦ q.swap) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      obtain ⟨e, l⟩ := mem_filter.mp hq
      exact mem_upper.mpr ⟨(Nat.add_comm _ _).trans (mem_indexPairs.mp e), l⟩
    · intro q hq
      obtain ⟨e, l⟩ := mem_upper.mp hq
      exact mem_filter.mpr ⟨mem_indexPairs.mpr ((Nat.add_comm _ _).trans e), l⟩
    · intro q _; rfl
    · intro q _; rfl
    · intro q _; exact mul_comm _ _
  have hdiag : (∑ q ∈ diag, term ω q) = (diag.card : ℝ) := by
    calc
      _ = ∑ _ ∈ diag, (1 : ℝ) := by
        refine sum_congr rfl fun q hq ↦ ?_
        have e : q.1 = q.2 := (mem_filter.mp hq).2
        rcases sign_cases ω q.2 with he | he <;> simp [term, e, he]
      _ = _ := by simp
  have hdecomp : s = (upper m h ∪ lower) ∪ diag := by
    ext q
    simp only [s, lower, diag, mem_upper, mem_indexPairs, mem_filter, mem_union]
    omega
  have hd₁ : Disjoint (upper m h) lower := by
    apply disjoint_left.mpr
    intro q hq hl
    exact (mem_upper.mp hq).2.not_ge (mem_filter.mp hl).2.le
  have hd₂ : Disjoint (upper m h ∪ lower) diag := by
    apply disjoint_left.mpr
    intro q hq hqd
    have e : q.1 = q.2 := (mem_filter.mp hqd).2
    rcases mem_union.mp hq with hu | hl
    · exact (mem_upper.mp hu).2.ne e
    · exact (mem_filter.mp hl).2.ne e.symm
  change (∑ q ∈ s, term ω q) = _ + (diag.card : ℝ)
  rw [hdecomp, sum_union hd₂, sum_union hd₁, hdiag, hlower, two_mul]

theorem diag_card (m h : ℕ) :
    ((indexPairs m h).filter fun q ↦ q.1 = q.2).card ≤ 1 := by
  refine card_le_one.mpr fun x hx y hy ↦ ?_
  simp only [mem_filter, mem_indexPairs] at hx hy
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private theorem cosh_power_bound (m n : ℕ) (hm : (1 : ℝ) < m) (hn : 2 * n ≤ m)
    (t : ℝ) (ht : t ^ 2 * (m : ℝ) = 16 * log m) :
    (cosh t) ^ n ≤ (m : ℝ) ^ 4 := by
  have hm0 : (0 : ℝ) < m := zero_lt_one.trans hm
  have hn' : 2 * (n : ℝ) ≤ m := by exact_mod_cast hn
  calc
    _ ≤ (exp (t ^ 2 / 2)) ^ n :=
      pow_le_pow_left₀ (cosh_pos _).le (cosh_le_exp_half_sq t) n
    _ = exp ((n : ℝ) * (t ^ 2 / 2)) := (exp_nat_mul _ _).symm
    _ ≤ exp ((4 : ℕ) * log m) := by
      apply exp_le_exp.mpr
      norm_num
      nlinarith only [ht, mul_le_mul_of_nonneg_right hn' (sq_nonneg t)]
    _ = _ := by rw [exp_nat_mul, exp_log hm0]

private theorem exists_small_exponential_sum (hm : 2 ≤ m) (t : ℝ)
    (ht : t ^ 2 * (m : ℝ) = 16 * log m) :
    ∃ ω : Fin m → Bool, ∀ h < 2 * m,
      exp (t * ∑ q ∈ upper m h, term ω q) + exp (-t * ∑ q ∈ upper m h, term ω q)
        < (m : ℝ) ^ 8 := by
  let G := fun (ω : Fin m → Bool) (h : ℕ) ↦
    exp (t * ∑ q ∈ upper m h, term ω q) + exp (-t * ∑ q ∈ upper m h, term ω q)
  let N := (Fintype.card (Fin m → Bool) : ℝ)
  have hN : 0 < N := by unfold N; positivity
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) < m := by linarith
  have h₁ (h : ℕ) : (∑ ω, G ω h) ≤ N * (m : ℝ) ^ 4 + N * (m : ℝ) ^ 4 := by
    unfold G
    rw [sum_add_distrib, moment _ _ (Subset.refl (upper m h)),
      moment _ _ (Subset.refl (upper m h)), cosh_neg]
    have hle := mul_le_mul_of_nonneg_left (cosh_power_bound m _ hm1 (upper_card m h) t ht) hN.le
    exact add_le_add hle hle
  have h₃ : (4 : ℝ) < (m : ℝ) ^ 3 :=
    lt_of_lt_of_le (by norm_num : (4 : ℝ) < 2 ^ 3) (pow_le_pow_left₀ (by norm_num) hm' 3)
  have hs : (∑ ω, ∑ h ∈ range (2 * m), G ω h) < ∑ _ : Fin m → Bool, (m : ℝ) ^ 8 := by
    rw [sum_comm]
    refine lt_of_le_of_lt (sum_le_sum fun h _ ↦ h₁ h) ?_
    rw [sum_const, sum_const, card_univ, card_range, nsmul_eq_mul, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_ofNat]
    change 2 * (m : ℝ) * (N * _ + N * _) < N * _
    have hp : 0 < N * (m : ℝ) ^ 5 := by positivity
    linarith only [mul_lt_mul_of_pos_left h₃ hp]
  obtain ⟨ω, _, hω⟩ := exists_lt_of_sum_lt hs
  refine ⟨ω, fun h hh ↦ lt_of_le_of_lt ?_ hω⟩
  exact single_le_sum (f := G ω) (fun _ _ ↦ add_nonneg (exp_pos _).le (exp_pos _).le)
    (mem_range.mpr hh)

theorem exists_small_upper (hm : 2 ≤ m) :
    ∃ ω : Fin m → Bool, ∀ h < 2 * m,
      |∑ q ∈ upper m h, term ω q| < 2 * √((m : ℝ) * log m) := by
  have hm' : (1 : ℝ) < m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := zero_lt_one.trans hm'
  have hl := log_pos hm'
  let t : ℝ := 4 * √(log m) / √m
  have ht : 0 < t := by unfold t; positivity
  have ht₂ : t ^ 2 * (m : ℝ) = 16 * log m := by
    unfold t
    rw [div_pow, mul_pow, sq_sqrt hl.le, sq_sqrt hm0.le, div_mul_cancel₀ _ hm0.ne']
    norm_num
  have hnorm : exp (t * (2 * √((m : ℝ) * log m))) = (m : ℝ) ^ 8 := by
    have h : t * (2 * √((m : ℝ) * log m)) = (8 : ℕ) * log m := by
      unfold t
      rw [sqrt_mul hm0.le]
      field_simp
      rw [sq_sqrt hl.le]
      norm_num
      ring
    rw [h, exp_nat_mul, exp_log hm0]
  obtain ⟨ω, hω⟩ := exists_small_exponential_sum hm t ht₂
  refine ⟨ω, fun h hh ↦ ?_⟩
  specialize hω h hh
  rw [← hnorm, neg_mul, ← mul_neg] at hω
  have hp := exp_lt_exp.mp (lt_of_lt_of_le (lt_add_of_pos_right _ (exp_pos _)) hω.le)
  have hn := exp_lt_exp.mp (lt_of_lt_of_le (lt_add_of_pos_left _ (exp_pos _)) hω.le)
  exact abs_lt.mpr ⟨neg_lt.mp ((mul_lt_mul_iff_right₀ ht).mp hn),
    (mul_lt_mul_iff_right₀ ht).mp hp⟩

end Signs

/-- One fixed sign vector controls all ordinary integer sums, including the diagonal. -/
theorem exists_balanced_signs {m : ℕ} (hm : 2 ≤ m) :
    ∃ ε : Fin m → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ h : ℕ, |((∑ q ∈ indexPairs m h, ε q.1 * ε q.2 : ℤ) : ℝ)| ≤
        1 + 4 * √((m : ℝ) * log m) := by
  obtain ⟨ω, hω⟩ := Signs.exists_small_upper hm
  refine ⟨Signs.sign ω, Signs.sign_cases ω, fun h ↦ ?_⟩
  by_cases hh : h < 2 * m
  · push_cast
    change |∑ q ∈ indexPairs m h, Signs.term ω q| ≤ _
    rw [Signs.ordered_sum]
    have hd : (((indexPairs m h).filter fun q ↦ q.1 = q.2).card : ℝ) ≤ 1 := by
      exact_mod_cast Signs.diag_card m h
    have hdn : (0 : ℝ) ≤ ((indexPairs m h).filter fun q ↦ q.1 = q.2).card :=
      Nat.cast_nonneg _
    obtain ⟨hl, hu⟩ := abs_lt.mp (hω h hh)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have he : indexPairs m h = ∅ := by
      ext q
      simp only [mem_indexPairs, notMem_empty, iff_false]
      omega
    rw [he, sum_empty, Int.cast_zero, abs_zero]
    positivity

end Erdos66
end
end F26
section F27


/-!
Section 4.1. Ordered representations on one plane at a fixed residue of
the sum of the slope indices. The stored point is the first summand.
-/

section

open Finset Real

namespace Erdos66.Plane

variable {m h : ℕ}

def residues (m h : ℕ) : Finset (Fin m × Fin m) :=
  indexPairs m h ∪ indexPairs m (h + m)

@[simp] theorem mem_residues {q : Fin m × Fin m} :
    q ∈ residues m h ↔ q.1.val + q.2.val = h ∨ q.1.val + q.2.val = h + m := by
  simp [residues]

theorem residues_mod (hh : h < m) (q : Fin m × Fin m) :
    q ∈ residues m h ↔ (q.1.val + q.2.val) % m = h := by
  rw [mem_residues]
  by_cases hq : q.1.val + q.2.val < m
  · rw [Nat.mod_eq_of_lt hq]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem residues_swap {q : Fin m × Fin m} (hq : q ∈ residues m h) :
    q.swap ∈ residues m h := by
  simpa only [mem_residues, Prod.fst_swap, Prod.snd_swap, Nat.add_comm q.2.val] using hq

theorem fst_inj (m h : ℕ) : Set.InjOn Prod.fst (residues m h : Set (Fin m × Fin m)) := by
  intro q hq r hr he
  rw [mem_coe, mem_residues] at hq hr
  exact Prod.ext he (Fin.ext (by omega))

theorem snd_inj (m h : ℕ) : Set.InjOn Prod.snd (residues m h : Set (Fin m × Fin m)) := by
  intro q hq r hr he
  rw [mem_coe, mem_residues] at hq hr
  exact Prod.ext (Fin.ext (by omega)) he

theorem residues_card (hh : h < m) : (residues m h).card = m := by
  have he : (residues m h).image Prod.fst = univ := by
    apply eq_univ_of_forall
    intro i
    by_cases hi : i.val ≤ h
    · refine mem_image.mpr ⟨(i, ⟨h - i.val, by omega⟩), mem_residues.mpr (Or.inl ?_), rfl⟩
      dsimp
      omega
    · refine mem_image.mpr ⟨(i, ⟨h + m - i.val, by omega⟩), mem_residues.mpr (Or.inr ?_), rfl⟩
      dsimp
      omega
  rw [← card_image_of_injOn (fst_inj m h), he, card_univ, Fintype.card_fin]

theorem residues_diagonal (m h : ℕ) :
    ((residues m h).filter fun q ↦ q.1 = q.2).card ≤ 2 := by
  rw [residues, filter_union]
  exact (card_union_le _ _).trans (Nat.add_le_add (Signs.diag_card m h)
    (Signs.diag_card m (h + m)))

variable {F : Type*} [Field F] [DecidableEq F] [Fintype F]

def complete (u : Fin m → F) (i : Fin m) : Finset (F × F) :=
  univ.filter fun x ↦ x.2 = x.1 ^ 2 / u i

def ordinary (u : Fin m → F) (i : Fin m) : Finset (F × F) :=
  (complete u i).filter fun x ↦ x.1 ≠ 0

noncomputable def patch (z : Fin m × Fin m → F) (i : Fin m) : Finset (F × F) :=
  (univ.erase i).image fun j ↦ (0, Patch.value z (i, j))

noncomputable def support (u : Fin m → F) (z : Fin m × Fin m → F) (i : Fin m) :
    Finset (F × F) := ordinary u i ∪ patch z i

def reps (S : Finset (Fin m × Fin m)) (A B : Fin m → Finset (F × F)) (n : F × F) :
    Finset ((Fin m × Fin m) × (F × F)) :=
  (S ×ˢ univ).filter fun w ↦ w.2 ∈ A w.1.1 ∧ n - w.2 ∈ B w.1.2

variable {S : Finset (Fin m × Fin m)} {A B : Fin m → Finset (F × F)}
    {u : Fin m → F} {z : Fin m × Fin m → F} {i : Fin m} {x n : F × F}
    {w : (Fin m × Fin m) × (F × F)}

@[simp] theorem mem_complete : x ∈ complete u i ↔ x.2 = x.1 ^ 2 / u i := by
  simp [complete]

@[simp] theorem mem_ordinary :
    x ∈ ordinary u i ↔ x.2 = x.1 ^ 2 / u i ∧ x.1 ≠ 0 := by
  simp [ordinary]

omit [Fintype F] in
theorem mem_patch :
    x ∈ patch z i ↔ ∃ j, j ≠ i ∧ (0, Patch.value z (i, j)) = x := by
  simp [patch]

theorem mem_support : x ∈ support u z i ↔ x ∈ ordinary u i ∨ x ∈ patch z i := mem_union

@[simp] theorem mem_reps :
    w ∈ reps S A B n ↔ w.1 ∈ S ∧ w.2 ∈ A w.1.1 ∧ n - w.2 ∈ B w.1.2 := by
  simp [reps]

omit [Fintype F] in
theorem patch_fst (hx : x ∈ patch z i) : x.1 = 0 := by
  obtain ⟨_, _, rfl⟩ := mem_patch.mp hx
  rfl

theorem support_card (i : Fin m) (good : Patch.Good (fun i ↦ (u i)⁻¹) z) :
    (support u z i).card = Fintype.card F + m - 2 := by
  have ho : (ordinary u i).card = Fintype.card F - 1 := by
    have he : ordinary u i = (univ.erase (0 : F)).image (fun a ↦ (a, a ^ 2 / u i)) := by
      ext x
      rw [mem_ordinary, mem_image]
      constructor
      · rintro ⟨he, hn⟩
        exact ⟨x.1, mem_erase.mpr ⟨hn, mem_univ _⟩, Prod.ext rfl he.symm⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨rfl, (mem_erase.mp ha).1⟩
    rw [he, card_image_of_injective _ (fun _ _ e ↦ congrArg Prod.fst e),
      card_erase_of_mem (mem_univ _), card_univ]
  have hp : (patch z i).card = m - 1 := by
    have hin : Function.Injective (fun j ↦ ((0 : F), Patch.value z (i, j))) :=
      fun _ _ e ↦ congrArg Prod.snd (good.value_injective (congrArg Prod.snd e))
    rw [patch, card_image_of_injective _ hin, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin]
  have dis : Disjoint (ordinary u i) (patch z i) :=
    disjoint_left.mpr fun _ h₁ h₂ ↦ (mem_ordinary.mp h₁).2 (patch_fst h₂)
  rw [support, card_union_of_disjoint dis, ho, hp]
  have := Fintype.card_pos (α := F)
  have hm := i.isLt
  omega

theorem ordinary_slope_unique (hinj : Function.Injective u)
    {i j : Fin m} (hi : x ∈ ordinary u i) (hj : x ∈ ordinary u j) : i = j := by
  obtain ⟨he, hn⟩ := mem_ordinary.mp hi
  apply hinj
  rw [div_eq_mul_inv] at he
  have e := (mem_ordinary.mp hj).1
  rw [div_eq_mul_inv] at e
  exact inv_injective (mul_left_cancel₀ (pow_ne_zero 2 hn) (he.symm.trans e))

omit [Fintype F] in
theorem patch_slope_unique (good : Patch.Good (fun i ↦ (u i)⁻¹) z)
    {i j : Fin m} (hi : x ∈ patch z i) (hj : x ∈ patch z j) : i = j := by
  obtain ⟨r, _, er⟩ := mem_patch.mp hi
  obtain ⟨s, _, es⟩ := mem_patch.mp hj
  exact congrArg Prod.fst (good.value_injective (congrArg Prod.snd (er.trans es.symm)))

theorem support_slope_unique (hinj : Function.Injective u)
    (good : Patch.Good (fun i ↦ (u i)⁻¹) z) {i j : Fin m}
    (hi : x ∈ support u z i) (hj : x ∈ support u z j) : i = j := by
  rcases mem_support.mp hi with hi | hi <;> rcases mem_support.mp hj with hj | hj
  · exact ordinary_slope_unique hinj hi hj
  · exact ((mem_ordinary.mp hi).2 (patch_fst hj)).elim
  · exact ((mem_ordinary.mp hj).2 (patch_fst hi)).elim
  · exact patch_slope_unique good hi hj

theorem complete_reps_card (S : Finset (Fin m × Fin m)) (u : Fin m → F) (a b : F) :
    (reps S (complete u) (complete u) (a, b)).card =
      ∑ q ∈ S, (univ.filter fun x : F ↦ x ^ 2 / u q.1 + (a - x) ^ 2 / u q.2 = b).card := by
  rw [← card_sigma]
  refine card_bij' (fun w _ ↦ ⟨w.1, w.2.1⟩)
    (fun w _ ↦ (w.1, w.2, w.2 ^ 2 / u w.1.1)) ?_ ?_ ?_ ?_
  · rintro ⟨q, x, y⟩ hw
    simp only [mem_reps, mem_complete, Prod.fst_sub, Prod.snd_sub] at hw
    obtain ⟨hq, rfl, hy⟩ := hw
    exact mem_sigma.mpr ⟨hq, mem_filter.mpr ⟨mem_univ _, add_comm _ _ |>.trans
      (sub_eq_iff_eq_add.mp hy).symm⟩⟩
  · rintro ⟨q, x⟩ hw
    obtain ⟨hq, hx⟩ := mem_sigma.mp hw
    exact mem_reps.mpr ⟨hq, mem_complete.mpr rfl, mem_complete.mpr
      (sub_eq_iff_eq_add.mpr ((mem_filter.mp hx).2.symm.trans (add_comm _ _)))⟩
  · intro w hw
    exact Prod.ext rfl (Prod.ext rfl (mem_complete.mp (mem_reps.mp hw).2.1).symm)
  · intro w _
    rfl

theorem rep_swap_card (A B : Fin m → Finset (F × F)) (n : F × F) (h : ℕ) :
    (reps (residues m h) A B n).card = (reps (residues m h) B A n).card := by
  refine card_bij' (fun w _ ↦ (w.1.swap, n - w.2)) (fun w _ ↦ (w.1.swap, n - w.2))
    ?_ ?_ ?_ ?_
  · intro w hw
    obtain ⟨e, hx, hy⟩ := mem_reps.mp hw
    exact mem_reps.mpr ⟨residues_swap e, hy, by rw [sub_sub_cancel]; exact hx⟩
  · intro w hw
    obtain ⟨e, hx, hy⟩ := mem_reps.mp hw
    exact mem_reps.mpr ⟨residues_swap e, hy, by rw [sub_sub_cancel]; exact hx⟩
  · intro w _; simp
  · intro w _; simp

end Erdos66.Plane
end
end F27
section F28


/-!
Section 4.1. Exact accounting for the origin and the new points.
At every nonzero target at most two old pairs disappear, and the new
points add at most ten ordered pairs across all admissible index pairs.
-/

section

open Finset

namespace Erdos66.Plane

variable {m h : ℕ} {F : Type*} [Field F] [DecidableEq F] [Fintype F]
    {u : Fin m → F} {z : Fin m × Fin m → F}
    {i : Fin m} {x n : F × F} {B : Fin m → Finset (F × F)}

theorem complete_zero (hx : x ∈ complete u i) (he : x.1 = 0) : x = 0 := by
  exact Prod.ext he (by simpa [he] using mem_complete.mp hx)

theorem ordinary_of_complete (hx : x ∈ complete u i) (he : x ≠ 0) : x ∈ ordinary u i :=
  mem_ordinary.mpr ⟨mem_complete.mp hx, fun e ↦ he (complete_zero hx e)⟩

theorem delete_origins (hinj : Function.Injective u) (hn : n ≠ 0) (h : ℕ) :
    (reps (residues m h) (complete u) (complete u) n).card ≤
      (reps (residues m h) (ordinary u) (ordinary u) n).card + 2 := by
  let R := reps (residues m h) (complete u) (complete u) n
  let L := R.filter fun w ↦ w.2 = 0
  let U := R.filter fun w ↦ w.2 = n
  have hl : L.card ≤ 1 := by
    apply card_le_one.mpr
    intro w hw v hv
    obtain ⟨hw, ew⟩ := mem_filter.mp hw
    obtain ⟨hv, ev⟩ := mem_filter.mp hv
    obtain ⟨sw, _, bw⟩ := mem_reps.mp hw
    obtain ⟨sv, _, bv⟩ := mem_reps.mp hv
    rw [ew, sub_zero] at bw
    rw [ev, sub_zero] at bv
    exact Prod.ext (snd_inj m h sw sv (ordinary_slope_unique hinj
      (ordinary_of_complete bw hn) (ordinary_of_complete bv hn))) (ew.trans ev.symm)
  have hu : U.card ≤ 1 := by
    apply card_le_one.mpr
    intro w hw v hv
    obtain ⟨hw, ew⟩ := mem_filter.mp hw
    obtain ⟨hv, ev⟩ := mem_filter.mp hv
    obtain ⟨sw, bw, _⟩ := mem_reps.mp hw
    obtain ⟨sv, bv, _⟩ := mem_reps.mp hv
    rw [ew] at bw
    rw [ev] at bv
    exact Prod.ext (fst_inj m h sw sv (ordinary_slope_unique hinj
      (ordinary_of_complete bw hn) (ordinary_of_complete bv hn))) (ew.trans ev.symm)
  have hs : R ⊆ reps (residues m h) (ordinary u) (ordinary u) n ∪ (L ∪ U) := by
    intro w hw
    by_cases he : w.2 = 0
    · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hw, he⟩))))
    by_cases hf : w.2 = n
    · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hw, hf⟩))))
    obtain ⟨s, a, b⟩ := mem_reps.mp hw
    exact mem_union.mpr (Or.inl (mem_reps.mpr
      ⟨s, ordinary_of_complete a he, ordinary_of_complete b (sub_ne_zero.mpr (Ne.symm hf))⟩))
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le L U).trans (Nat.add_le_add hl hu)) _))

theorem patch_summand_inj (good : Patch.Good (fun i ↦ (u i)⁻¹) z) (h : ℕ)
    (B : Fin m → Finset (F × F)) (n : F × F) :
    Set.InjOn Prod.snd (reps (residues m h) (patch z) B n :
      Set ((Fin m × Fin m) × (F × F))) := by
  intro w hw v hv he
  obtain ⟨sw, aw, _⟩ := mem_reps.mp hw
  obtain ⟨sv, av, _⟩ := mem_reps.mp hv
  rw [he] at aw
  exact Prod.ext (fst_inj m h sw sv (patch_slope_unique good aw av)) he

theorem patch_ordinary_card (good : Patch.Good (fun i ↦ (u i)⁻¹) z)
    (h : ℕ) (n : F × F) :
    (reps (residues m h) (patch z) (ordinary u) n).card ≤ 4 := by
  let Q := univ.filter fun q : Fin m × Fin m ↦
    ∃ i, Patch.value z q + n.1 ^ 2 * (u i)⁻¹ = n.2
  have hq : Q.card ≤ 4 := good.ordinary_bound (n.1 ^ 2) n.2 Q
    (fun _ he ↦ (mem_filter.mp he).2)
  let f := fun q ↦ ((0 : F), Patch.value z q)
  refine (card_le_card_of_injOn (t := Q.image f) Prod.snd ?_
    (patch_summand_inj good h (ordinary u) n)).trans (card_image_le.trans hq)
  intro w hw
  obtain ⟨_, ha, hb⟩ := mem_reps.mp hw
  obtain ⟨j, _, e⟩ := mem_patch.mp ha
  have hy := (mem_ordinary.mp hb).1
  rw [← e, Prod.snd_sub, Prod.fst_sub, sub_zero, div_eq_mul_inv] at hy
  exact mem_image.mpr ⟨(w.1.1, j), mem_filter.mpr ⟨mem_univ _, w.1.2,
    (add_comm _ _).trans (sub_eq_iff_eq_add.mp hy).symm⟩, e⟩

theorem patch_patch_card (good : Patch.Good (fun i ↦ (u i)⁻¹) z)
    (h : ℕ) (hn : n ≠ 0) :
    (reps (residues m h) (patch z) (patch z) n).card ≤ 2 := by
  by_cases hfst : n.1 = 0
  · have hsnd : n.2 ≠ 0 := fun he ↦ hn (Prod.ext hfst he)
    let Q := univ.filter fun q : Fin m × Fin m ↦
      ∃ r, Patch.value z q + Patch.value z r = n.2
    have hq : Q.card ≤ 2 := good.vertical_bound n.2 hsnd Q (fun _ he ↦ (mem_filter.mp he).2)
    let f := fun q ↦ ((0 : F), Patch.value z q)
    refine (card_le_card_of_injOn (t := Q.image f) Prod.snd ?_
      (patch_summand_inj good h (patch z) n)).trans (card_image_le.trans hq)
    intro w hw
    obtain ⟨_, ha, hb⟩ := mem_reps.mp hw
    obtain ⟨j, _, e⟩ := mem_patch.mp ha
    obtain ⟨l, _, e'⟩ := mem_patch.mp hb
    rw [← e] at e'
    have he : n.2 - Patch.value z (w.1.1, j) = Patch.value z (w.1.2, l) :=
      congrArg Prod.snd e'.symm
    exact mem_image.mpr ⟨(w.1.1, j), mem_filter.mpr ⟨mem_univ _, (w.1.2, l),
      (add_comm _ _).trans (sub_eq_iff_eq_add.mp he).symm⟩, e⟩
  · have he : reps (residues m h) (patch z) (patch z) n = ∅ := by
      apply eq_empty_of_forall_notMem
      intro w hw
      obtain ⟨_, ha, hb⟩ := mem_reps.mp hw
      exact hfst ((sub_eq_zero.mp (patch_fst hb)).trans (patch_fst ha))
    simp [he]

theorem support_nonzero_upper (good : Patch.Good (fun i ↦ (u i)⁻¹) z)
    (h : ℕ) (hn : n ≠ 0) :
    (reps (residues m h) (support u z) (support u z) n).card ≤
      (reps (residues m h) (complete u) (complete u) n).card + 10 := by
  let S := residues m h
  let C := complete u
  let O := ordinary u
  let P := patch z
  have hs : reps S (support u z) (support u z) n ⊆
      reps S C C n ∪ ((reps S P O n ∪ reps S O P n) ∪ reps S P P n) := by
    intro w hw
    obtain ⟨e, hx, hy⟩ := mem_reps.mp hw
    simp only [mem_union, mem_reps]
    rcases mem_support.mp hx with hx | hx <;> rcases mem_support.mp hy with hy | hy
    · exact Or.inl ⟨e, (mem_filter.mp hx).1, (mem_filter.mp hy).1⟩
    · exact Or.inr (Or.inl (Or.inr ⟨e, hx, hy⟩))
    · exact Or.inr (Or.inl (Or.inl ⟨e, hx, hy⟩))
    · exact Or.inr (Or.inr ⟨e, hx, hy⟩)
  have hl := patch_ordinary_card good h n
  have hr : (reps S O P n).card ≤ 4 := (rep_swap_card O P n h).le.trans hl
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add hl hr)) (patch_patch_card good h hn))) _))

theorem support_nonzero_lower (hinj : Function.Injective u)
    (z : Fin m × Fin m → F) (h : ℕ) (hn : n ≠ 0) :
    (reps (residues m h) (complete u) (complete u) n).card ≤
      (reps (residues m h) (support u z) (support u z) n).card + 2 := by
  apply (delete_origins hinj hn h).trans
  apply Nat.add_le_add_right
  apply card_le_card
  intro w hw
  obtain ⟨e, hx, hy⟩ := mem_reps.mp hw
  exact mem_reps.mpr ⟨e, mem_support.mpr (Or.inl hx), mem_support.mpr (Or.inl hy)⟩

theorem support_zero_mem (good : Patch.Good (fun i ↦ (u i)⁻¹) z) (hu : ∀ i, u i ≠ 0)
    (hH : ∀ i j, u i + u j ≠ 0) (q : Fin m × Fin m) (x : F × F) :
    (q, x) ∈ reps (residues m h) (support u z) (support u z) 0 ↔
      q ∈ residues m h ∧ q.1 ≠ q.2 ∧ x = (0, Patch.value z q) := by
  rw [mem_reps]
  constructor
  · rintro ⟨hq, hx, hy⟩
    change x ∈ support u z q.1 at hx
    change 0 - x ∈ support u z q.2 at hy
    rcases mem_support.mp hx with hx | hx <;> rcases mem_support.mp hy with hy | hy
    · obtain ⟨ex, nx⟩ := mem_ordinary.mp hx
      have ey := (mem_ordinary.mp hy).1
      have he : x.1 ^ 2 / u q.1 + (0 - x.1) ^ 2 / u q.2 = 0 := by
        rw [← ex]
        change 0 - x.2 = (0 - x.1) ^ 2 / u q.2 at ey
        rw [← ey, zero_sub, add_neg_cancel]
      have hd := (parabola_discriminant (hu _) (hu _) (hH q.1 q.2) rfl 0 0 x.1).mp he
      have hh := div_ne_zero (mul_ne_zero (hH q.1 q.2) nx) (hu q.1)
      simp only [sub_zero, mul_zero, zero_pow (by decide : 2 ≠ 0), sq_eq_zero_iff] at hd
      exact (hh hd).elim
    · have he : 0 - x.1 = 0 := patch_fst hy
      exact ((mem_ordinary.mp hx).2 (sub_eq_zero.mp he).symm).elim
    · have he : 0 - x.1 ≠ 0 := (mem_ordinary.mp hy).2
      exact (he (by rw [patch_fst hx, sub_zero])).elim
    · obtain ⟨j, hj, e⟩ := mem_patch.mp hx
      obtain ⟨l, _, e'⟩ := mem_patch.mp hy
      rw [← e] at e'
      have ep : 0 - Patch.value z (q.1, j) = Patch.value z (q.2, l) :=
        congrArg Prod.snd e'.symm
      have hs := (good.zero_iff (q.1, j) (q.2, l) hj.symm).mp
        ((add_comm _ _).trans (sub_eq_iff_eq_add.mp ep).symm)
      have ej : j = q.2 := (congrArg Prod.fst hs).symm
      subst j
      exact ⟨hq, hj.symm, e.symm⟩
  · rintro ⟨hq, hne, rfl⟩
    refine ⟨hq, mem_support.mpr (Or.inr (mem_patch.mpr ⟨q.2, hne.symm, rfl⟩)),
      mem_support.mpr (Or.inr (mem_patch.mpr ⟨q.1, hne, ?_⟩))⟩
    change (0, Patch.value z q.swap) = 0 - ((0 : F), Patch.value z q)
    rw [Patch.value_swap z q hne, zero_sub]
    exact Prod.ext (neg_zero.symm) rfl

theorem support_zero_card (good : Patch.Good (fun i ↦ (u i)⁻¹) z) (hu : ∀ i, u i ≠ 0)
    (hH : ∀ i j, u i + u j ≠ 0) (h : ℕ) :
    (reps (residues m h) (support u z) (support u z) 0).card =
      ((residues m h).filter fun q ↦ q.1 ≠ q.2).card := by
  refine card_bij' (fun w _ ↦ w.1) (fun q _ ↦ (q, 0, Patch.value z q)) ?_ ?_ ?_ ?_
  · rintro ⟨q, x⟩ hw
    obtain ⟨hq, hne, _⟩ := (support_zero_mem good hu hH q x).mp hw
    exact mem_filter.mpr ⟨hq, hne⟩
  · intro q hq
    exact (support_zero_mem good hu hH q _).mpr
      ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2, rfl⟩
  · rintro ⟨q, x⟩ hw
    exact Prod.ext rfl ((support_zero_mem good hu hH q x).mp hw).2.2.symm
  · intro q _
    rfl

end Erdos66.Plane
end
end F28
section F29


/-!
Section 4.1. A uniform bound for the ordered sum count, with one sign string
governing both possible integer sums of indices and every planar target.
-/

section

open Finset Real

namespace Erdos66.Plane

variable {m h : ℕ} {F : Type*} [Field F] [DecidableEq F] [Fintype F]
    {u : Fin m → F} {z : Fin m × Fin m → F} {t₀ : F}

omit [DecidableEq F] [Fintype F] in
theorem slope_sum (hs : ∀ i, u i = t₀ + i.val) {q : Fin m × Fin m}
    (hq : q ∈ indexPairs m h) : u q.1 + u q.2 = t₀ + t₀ + h := by
  rw [hs, hs, ← mem_indexPairs.mp hq, Nat.cast_add]
  ring

private theorem char_abs (x : F) : |(quadraticChar F x : ℝ)| ≤ 1 := by
  by_cases e : x = 0
  · simp [e]
  rcases quadraticChar_dichotomy e with h | h <;> simp [h]

theorem complete_index_error (hF : ringChar F ≠ 2) (hs : ∀ i, u i = t₀ + i.val)
    (hu : ∀ i, u i ≠ 0) (hH : ∀ i j, u i + u j ≠ 0)
    (bal : ∀ j : ℕ, |((∑ q ∈ indexPairs m j,
      quadraticChar F (u q.1) * quadraticChar F (u q.2) : ℤ) : ℝ)| ≤
        1 + 4 * √((m : ℝ) * log m)) (h : ℕ) (n : F × F) :
    |((reps (indexPairs m h) (complete u) (complete u) n).card : ℝ) -
      (indexPairs m h).card| ≤ 1 + 4 * √((m : ℝ) * log m) := by
  obtain ⟨a, b⟩ := n
  rcases (indexPairs m h).eq_empty_or_nonempty with he | ⟨q, hq⟩
  · rw [complete_reps_card, he, sum_empty, card_empty, Nat.cast_zero, sub_zero, abs_zero]
    positivity
  have hn : t₀ + t₀ + (h : F) ≠ 0 := by
    rw [← slope_sum hs hq]
    exact hH _ _
  have hc : ((reps (indexPairs m h) (complete u) (complete u) (a, b)).card : ℤ) =
      ((indexPairs m h).card : ℤ) + (∑ q ∈ indexPairs m h,
        quadraticChar F (u q.1) * quadraticChar F (u q.2)) *
        quadraticChar F ((t₀ + t₀ + h) * b - a ^ 2) := by
    rw [complete_reps_card, Nat.cast_sum]
    exact parabola_fixed_sum hF (indexPairs m h) (fun q ↦ u q.1) (fun q ↦ u q.2) hn
      (fun _ hr ↦ ⟨hu _, hu _, slope_sum hs hr⟩) a b
  have hc' := congrArg (Int.cast (R := ℝ)) hc
  rw [Int.cast_natCast, Int.cast_add, Int.cast_natCast, Int.cast_mul] at hc'
  rw [hc', add_sub_cancel_left, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (char_abs _)).trans (bal h)

theorem index_disjoint (hh : h < m) :
    Disjoint (indexPairs m h) (indexPairs m (h + m)) := by
  apply disjoint_left.mpr
  intro q hq he
  rw [mem_indexPairs] at hq he
  omega

theorem split_reps {A B : Fin m → Finset (F × F)} (hh : h < m) (n : F × F) :
    (reps (residues m h) A B n).card =
      (reps (indexPairs m h) A B n).card + (reps (indexPairs m (h + m)) A B n).card := by
  have hs : reps (residues m h) A B n =
      reps (indexPairs m h) A B n ∪ reps (indexPairs m (h + m)) A B n := by
    ext w
    simp only [mem_reps, residues, mem_union, or_and_right]
  rw [hs, card_union_of_disjoint]
  exact disjoint_left.mpr fun _ hw hv ↦ disjoint_left.mp (index_disjoint hh)
    (mem_reps.mp hw).1 (mem_reps.mp hv).1

theorem complete_residue_error (hF : ringChar F ≠ 2) (hs : ∀ i, u i = t₀ + i.val)
    (hu : ∀ i, u i ≠ 0) (hH : ∀ i j, u i + u j ≠ 0)
    (bal : ∀ j : ℕ, |((∑ q ∈ indexPairs m j,
      quadraticChar F (u q.1) * quadraticChar F (u q.2) : ℤ) : ℝ)| ≤
        1 + 4 * √((m : ℝ) * log m)) (hh : h < m) (n : F × F) :
    |((reps (residues m h) (complete u) (complete u) n).card : ℝ) - m| ≤
      2 + 8 * √((m : ℝ) * log m) := by
  have hsum : (indexPairs m h).card + (indexPairs m (h + m)).card = m :=
    (card_union_of_disjoint (index_disjoint hh)).symm.trans (residues_card hh)
  have hc := congrArg (Nat.cast (R := ℝ)) hsum
  rw [Nat.cast_add] at hc
  rw [split_reps hh, Nat.cast_add]
  obtain ⟨h₁, h₂⟩ := abs_le.mp (complete_index_error hF hs hu hH bal h n)
  obtain ⟨h₃, h₄⟩ := abs_le.mp (complete_index_error hF hs hu hH bal (h + m) n)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The uniform planar count, with explicit constants and the patch at zero. -/
theorem planar_bound (hF : ringChar F ≠ 2) (hs : ∀ i, u i = t₀ + i.val)
    (hu : ∀ i, u i ≠ 0) (hH : ∀ i j, u i + u j ≠ 0) (hinj : Function.Injective u)
    (good : Patch.Good (fun i ↦ (u i)⁻¹) z)
    (bal : ∀ j : ℕ, |((∑ q ∈ indexPairs m j,
      quadraticChar F (u q.1) * quadraticChar F (u q.2) : ℤ) : ℝ)| ≤
        1 + 4 * √((m : ℝ) * log m)) (hh : h < m) (n : F × F) :
    |((reps (residues m h) (support u z) (support u z) n).card : ℝ) - m| ≤
      14 + 8 * √((m : ℝ) * log m) := by
  by_cases hn : n = 0
  · subst n
    rw [support_zero_card good hu hH]
    have hc := card_filter_add_card_filter_not (s := residues m h) (fun q ↦ q.1 = q.2)
    rw [residues_card hh] at hc
    have he := congrArg (Nat.cast (R := ℝ)) hc
    rw [Nat.cast_add] at he
    have hd : (((residues m h).filter fun q ↦ q.1 = q.2).card : ℝ) ≤ 2 := by
      exact_mod_cast residues_diagonal m h
    have hpos : (0 : ℝ) ≤ ((residues m h).filter fun q ↦ q.1 = q.2).card :=
      Nat.cast_nonneg _
    have hrt := sqrt_nonneg ((m : ℝ) * log m)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hupp : ((reps (residues m h) (support u z) (support u z) n).card : ℝ) ≤
        (reps (residues m h) (complete u) (complete u) n).card + (10 : ℝ) := by
      exact_mod_cast support_nonzero_upper good h hn
    have hlow : ((reps (residues m h) (complete u) (complete u) n).card : ℝ) ≤
        (reps (residues m h) (support u z) (support u z) n).card + (2 : ℝ) := by
      exact_mod_cast support_nonzero_lower hinj z h hn
    obtain ⟨hl, hr⟩ := abs_le.mp (complete_residue_error hF hs hu hH bal hh n)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end Erdos66.Plane
end
end F29
section F30


/-!
Section 4.1. A patch label identifies the point. Two ordinary solutions
sharing an index pair may collide only at two opposite normalized roots.
-/

section

open Finset

namespace Erdos66.Plane

variable {m k : ℕ} {F ι : Type*} [Field F] [DecidableEq F]

abbrev Row (m : ℕ) (F : Type*) := (Fin m × Fin m) × (F × F)
abbrev Label (m : ℕ) (F ι : Type*) := Fin m × (F ⊕ ι)

def label (u : Fin m → F) (C : F → ι) (i : Fin m) (x : F × F) : Label m F ι :=
  (i, if x.1 = 0 then .inl x.2 else .inr (C (x.1 / u i)))

def pairLabel (u : Fin m → F) (C : F → ι) (n : F × F) (w : Row m F) :
    Label m F ι × Label m F ι :=
  (label u C w.1.1 w.2, label u C w.1.2 (n - w.2))

variable {u : Fin m → F} {z : Fin m × Fin m → F} {C : F → ι}
    {i j : Fin m} {x y n : F × F} {w v : Row m F}

theorem label_distinct (hne : x ≠ y) (he : label u C i x = label u C j y) :
    x.1 ≠ 0 ∧ y.1 ≠ 0 ∧ C (x.1 / u i) = C (y.1 / u j) := by
  by_cases hx : x.1 = 0 <;> by_cases hy : y.1 = 0
  · simp only [label, hx, hy, ite_true, Prod.mk.injEq, Sum.inl.injEq] at he
    exact (hne (Prod.ext (hx.trans hy.symm) he.2)).elim
  · simp [label, hx, hy] at he
  · simp [label, hx, hy] at he
  · refine ⟨hx, hy, ?_⟩
    simpa only [label, hx, hy, ite_false, Sum.inr.injEq] using (Prod.mk.inj he).2

theorem label_fixes_index (he : pairLabel u C n w = pairLabel u C n v) : w.1 = v.1 :=
  congrArg (fun l ↦ (l.1.1, l.2.1)) he

variable [Fintype F] {S : Finset (Fin m × Fin m)}

theorem label_card [Fintype ι] [DecidableEq ι] (u : Fin m → F) (z : Fin m × Fin m → F)
    (C : F → ι) :
    (univ.biUnion fun i ↦ (support u z i).image (label u C i)).card ≤
      m * (m - 1 + Fintype.card ι) := by
  have hi (i : Fin m) : ((support u z i).image (label u C i)).card ≤
      m - 1 + Fintype.card ι := by
    let P := (univ.erase i).image (fun j ↦ ((i, Sum.inl (Patch.value z (i, j))) : Label m F ι))
    let O := univ.image (fun c : ι ↦ ((i, Sum.inr c) : Label m F ι))
    have hsub : (support u z i).image (label u C i) ⊆ P ∪ O := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      rcases mem_support.mp hx with hx | hx
      · exact mem_union.mpr (Or.inr (mem_image.mpr
          ⟨C (x.1 / u i), mem_univ _, by simp [label, (mem_ordinary.mp hx).2]⟩))
      · obtain ⟨j, hj, rfl⟩ := mem_patch.mp hx
        exact mem_union.mpr (Or.inl (mem_image.mpr
          ⟨j, mem_erase.mpr ⟨hj, mem_univ _⟩, by simp [label]⟩))
    refine (card_le_card hsub).trans ((card_union_le P O).trans
      (Nat.add_le_add (card_image_le.trans ?_) (card_image_le.trans ?_)))
    · rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    · rw [card_univ]
  simpa only [card_univ, Fintype.card_fin] using
    card_biUnion_le_card_mul univ (fun i ↦ (support u z i).image (label u C i))
      (m - 1 + Fintype.card ι) (fun i _ ↦ hi i)

theorem collision_ordinary (hw : w ∈ reps S (support u z) (support u z) n)
    (hne : w ≠ v) (he : pairLabel u C n w = pairLabel u C n v) :
    w.2 ∈ ordinary u w.1.1 ∧ n - w.2 ∈ ordinary u w.1.2 := by
  have hxy : w.2 ≠ v.2 := fun h ↦ hne (Prod.ext (label_fixes_index he) h)
  have hyx : n - w.2 ≠ n - v.2 := fun h ↦ hxy (sub_right_inj.mp h)
  have hx := (label_distinct hxy (Prod.mk.inj he).1).1
  have hy := (label_distinct hyx (Prod.mk.inj he).2).1
  obtain ⟨_, hx', hy'⟩ := mem_reps.mp hw
  exact ⟨(mem_support.mp hx').resolve_right (fun hp ↦ hx (patch_fst hp)),
    (mem_support.mp hy').resolve_right (fun hp ↦ hy (patch_fst hp))⟩

private theorem ordinary_equation (hx : w.2 ∈ ordinary u w.1.1)
    (hy : n - w.2 ∈ ordinary u w.1.2) :
    w.2.1 ^ 2 / u w.1.1 + (n.1 - w.2.1) ^ 2 / u w.1.2 = n.2 := by
  have e : n.2 - w.2.2 = (n.1 - w.2.1) ^ 2 / u w.1.2 := (mem_ordinary.mp hy).1
  rw [← (mem_ordinary.mp hx).1, ← e, add_sub_cancel]

theorem fixed_index_two (hF : ringChar F ≠ 2) (hu : ∀ i, u i ≠ 0)
    (hH : ∀ i j, u i + u j ≠ 0) (q : Fin m × Fin m) (n : F × F)
    (s : Finset (Row m F)) (hs : ∀ w ∈ s, w.1 = q ∧
      w.2 ∈ ordinary u w.1.1 ∧ n - w.2 ∈ ordinary u w.1.2) : s.card ≤ 2 := by
  have hc := parabola_card_le_two hF (hu _) (hu _) (hH q.1 q.2) rfl n.1 n.2
  refine le_trans ?_ hc
  apply card_le_card_of_injOn (fun w ↦ w.2.1)
  · intro w hw
    obtain ⟨e, hx, hy⟩ := hs w hw
    rw [← e]
    exact mem_filter.mpr ⟨mem_univ _, ordinary_equation hx hy⟩
  · intro w hw v hv h
    obtain ⟨ew, hx, _⟩ := hs w hw
    obtain ⟨ev, hy, _⟩ := hs v hv
    have e := ew.trans ev.symm
    refine Prod.ext e (Prod.ext h ?_)
    change w.2.1 = v.2.1 at h
    rw [(mem_ordinary.mp hx).1, (mem_ordinary.mp hy).1, e, h]

variable [DecidableEq ι]

/-- Maximum weight of a planar ordered label pair. -/
theorem label_weight (hF : ringChar F ≠ 2) (hu : ∀ i, u i ≠ 0)
    (hH : ∀ i j, u i + u j ≠ 0) (S : Finset (Fin m × Fin m))
    (z : Fin m × Fin m → F) (C : F → ι) (n : F × F) (L : Label m F ι × Label m F ι) :
    ((reps S (support u z) (support u z) n).filter fun w ↦ pairLabel u C n w = L).card ≤ 2 := by
  let T := (reps S (support u z) (support u z) n).filter fun w ↦ pairLabel u C n w = L
  by_cases hc : T.card ≤ 1
  · exact hc.trans (by decide)
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (lt_of_not_ge hc)
  apply fixed_index_two hF hu hH (L.1.1, L.2.1) n
  intro w hw
  obtain ⟨hr, he⟩ := mem_filter.mp hw
  refine ⟨congrArg (fun l ↦ (l.1.1, l.2.1)) he, ?_⟩
  by_cases hwa : w = a
  · exact collision_ordinary hr (fun e ↦ hab (hwa.symm.trans e))
      (he.trans (mem_filter.mp hb).2.symm)
  · exact collision_ordinary hr hwa (he.trans (mem_filter.mp ha).2.symm)

noncomputable def repeated (S : Finset (Fin m × Fin m)) (u : Fin m → F)
    (z : Fin m × Fin m → F) (C : F → ι) (n : F × F) : Finset (Row m F) :=
  let R := reps S (support u z) (support u z) n
  R.filter fun w ↦ ∃ v ∈ R, w ≠ v ∧ pairLabel u C n w = pairLabel u C n v

theorem mem_repeated : w ∈ repeated S u z C n ↔
    w ∈ reps S (support u z) (support u z) n ∧
      ∃ v ∈ reps S (support u z) (support u z) n,
        w ≠ v ∧ pairLabel u C n w = pairLabel u C n v := mem_filter

theorem repeated_card_le_twice (hF : ringChar F ≠ 2) (hu : ∀ i, u i ≠ 0)
    (hH : ∀ i j, u i + u j ≠ 0) (S : Finset (Fin m × Fin m))
    (z : Fin m × Fin m → F) (C : F → ι) (n : F × F) :
    (repeated S u z C n).card ≤ ((repeated S u z C n).image Prod.fst).card * 2 := by
  let T := repeated S u z C n
  calc
    _ = ∑ q ∈ T.image Prod.fst, (T.filter fun w ↦ w.1 = q).card :=
      card_eq_sum_card_image Prod.fst T
    _ ≤ ∑ _ ∈ T.image Prod.fst, 2 := by
      refine sum_le_sum fun q _ ↦ fixed_index_two hF hu hH q n _ ?_
      intro w hw
      obtain ⟨hw, he⟩ := mem_filter.mp hw
      obtain ⟨hr, v, _, hne, hc⟩ := mem_repeated.mp hw
      exact ⟨he, collision_ordinary hr hne hc⟩
    _ = _ := by rw [sum_const, smul_eq_mul]

/-- All radii at a fixed integer index sum have squares proportional to v/u.
The proportionality factor is allowed to depend on the target. -/
def Separated (u : Fin m → F) (C : F → ι) (k : ℕ) : Prop :=
  ∀ (j : ℕ) (T : Finset (Fin m × Fin m)), T ⊆ indexPairs m j →
    ∀ (d t : F) (r : Fin m × Fin m → F),
      (∀ q ∈ T, r q ≠ 0 ∧ (r q) ^ 2 = (u q.2 / u q.1) * d) →
      (∀ q ∈ T, C (t + r q) = C (t - r q)) → T.card < k

private theorem repeated_radius {H : F} (hu : ∀ i, u i ≠ 0) (hH : H ≠ 0)
    (hw : w ∈ repeated S u z C n) (hs : u w.1.1 + u w.1.2 = H) :
    ∃ r : F, (r ≠ 0 ∧ r ^ 2 = (u w.1.2 / u w.1.1) * ((H * n.2 - n.1 ^ 2) / H ^ 2)) ∧
      C (n.1 / H + r) = C (n.1 / H - r) := by
  obtain ⟨hr, v, hv, hne, he⟩ := mem_repeated.mp hw
  have hq := label_fixes_index he
  have hxy : w.2 ≠ v.2 := fun e ↦ hne (Prod.ext hq e)
  have hc := (label_distinct hxy (Prod.mk.inj he).1).2.2
  obtain ⟨hwx, hwy⟩ := collision_ordinary hr hne he
  obtain ⟨hvx, hvy⟩ := collision_ordinary hv hne.symm he.symm
  rw [← hq] at hvx hvy hc
  have hneq : w.2.1 ≠ v.2.1 := by
    intro e
    exact hxy (Prod.ext e (by rw [(mem_ordinary.mp hwx).1, (mem_ordinary.mp hvx).1, e]))
  have ey : v.2.1 ^ 2 / u w.1.1 + (n.1 - v.2.1) ^ 2 / u w.1.2 = n.2 := by
    rw [← (mem_ordinary.mp hvx).1, ← show n.2 - v.2.2 =
      (n.1 - v.2.1) ^ 2 / u w.1.2 from (mem_ordinary.mp hvy).1, add_sub_cancel]
  obtain ⟨hneg, hn⟩ := parabola_pair_symmetric (hu _) (hu _) hH hs hneq
    (ordinary_equation hwx hwy) ey
  refine ⟨w.2.1 / u w.1.1 - n.1 / H, ⟨hn, ?_⟩, ?_⟩
  · rw [← mul_div_assoc]
    exact (parabola_normalized_square (hu _) (hu _) hH hs _ _ _).mp
      (ordinary_equation hwx hwy)
  · have hright : n.1 / H - (w.2.1 / u w.1.1 - n.1 / H) = v.2.1 / u w.1.1 := by
      rw [sub_eq_add_neg, ← hneg]
      ring
    rw [hright, add_sub_cancel]
    exact hc

private theorem repeated_index_lt {t₀ : F} (sep : Separated u C k)
    (hs : ∀ i, u i = t₀ + i.val) (hu : ∀ i, u i ≠ 0)
    (hH : ∀ i j, u i + u j ≠ 0) (j : ℕ)
    (T : Finset (Fin m × Fin m)) (hT : T ⊆ indexPairs m j)
    (hrep : T ⊆ (repeated S u z C n).image Prod.fst) : T.card < k := by
  let H := t₀ + t₀ + j
  have hr (q : Fin m × Fin m) (hq : q ∈ T) :
      ∃ r : F, (r ≠ 0 ∧ r ^ 2 = (u q.2 / u q.1) * ((H * n.2 - n.1 ^ 2) / H ^ 2)) ∧
        C (n.1 / H + r) = C (n.1 / H - r) := by
    obtain ⟨w, hw, rfl⟩ := mem_image.mp (hrep hq)
    have e : u w.1.1 + u w.1.2 = H := slope_sum hs (hT hq)
    exact repeated_radius hu (e ▸ hH w.1.1 w.1.2) hw e
  choose! r hr₁ hr₂ using hr
  exact sep j T hT ((H * n.2 - n.1 ^ 2) / H ^ 2) (n.1 / H) r hr₁ hr₂

/-- A collision forces a nonzero discriminant, so all colliding slope pairs
with the same integer index sum already belong to one quadratic sign class.
This yields the factor four, sufficient for the manuscript's factor eight. -/
theorem repeated_mass {t₀ : F} (sep : Separated u C k)
    (hF : ringChar F ≠ 2) (hs : ∀ i, u i = t₀ + i.val)
    (hu : ∀ i, u i ≠ 0) (hH : ∀ i j, u i + u j ≠ 0)
    (z : Fin m × Fin m → F) (h : ℕ) (n : F × F) :
    (repeated (residues m h) u z C n).card ≤ 4 * (k - 1) := by
  let T := (repeated (residues m h) u z C n).image Prod.fst
  have hT : T ⊆ (T ∩ indexPairs m h) ∪ (T ∩ indexPairs m (h + m)) := by
    intro q hq
    obtain ⟨w, hw, e⟩ := mem_image.mp hq
    have hm := (mem_reps.mp (mem_repeated.mp hw).1).1
    rw [e] at hm
    exact mem_union.mpr ((mem_union.mp hm).imp
      (fun a ↦ mem_inter.mpr ⟨hq, a⟩) (fun b ↦ mem_inter.mpr ⟨hq, b⟩))
  have h₁ := repeated_index_lt sep hs hu hH h (T ∩ indexPairs m h)
    inter_subset_right (inter_subset_left (s₁ := T))
  have h₂ := repeated_index_lt sep hs hu hH (h + m) (T ∩ indexPairs m (h + m))
    inter_subset_right (inter_subset_left (s₁ := T))
  have hc := (card_le_card hT).trans (card_union_le _ _)
  apply (repeated_card_le_twice hF hu hH _ _ _ _).trans
  change T.card * 2 ≤ 4 * (k - 1)
  omega

end Erdos66.Plane
end
end F30
section F31


/-! Section 4.1. The two inputs to the projection bound, uniform in all translations. -/

section

open Finset

namespace Erdos66.Plane

variable {m : ℕ} {F : Type*} [Field F] [DecidableEq F] [Fintype F]
    {u : Fin m → F} {i : Fin m} {a b : F × F}

private theorem chord {r s : F} (hi : u i ≠ 0) (hrs : r ≠ s)
    (hr : a + r • b ∈ ordinary u i) (hs : a + s • b ∈ ordinary u i) :
    b.2 * u i = (2 * a.1 + (r + s) * b.1) * b.1 := by
  have er : (a.2 + r * b.2) * u i = (a.1 + r * b.1)^2 :=
    (eq_div_iff hi).mp (mem_ordinary.mp hr).1
  have es : (a.2 + s * b.2) * u i = (a.1 + s * b.1)^2 :=
    (eq_div_iff hi).mp (mem_ordinary.mp hs).1
  apply mul_left_cancel₀ (sub_ne_zero.mpr hrs)
  linear_combination er - es

theorem ordinary_line_card (hi : u i ≠ 0) (a b : F × F) (hb : b ≠ 0) :
    (univ.filter fun t : F ↦ a + t • b ∈ ordinary u i).card ≤ 2 := by
  by_contra! hc
  obtain ⟨r, s, t, hr, hs, ht, hrs, hrt, hst⟩ := two_lt_card_iff.mp hc
  have er := chord hi hrs (mem_filter.mp hr).2 (mem_filter.mp hs).2
  have es := chord hi hrt (mem_filter.mp hr).2 (mem_filter.mp ht).2
  have e : b.1 ^ 2 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hst)
    linear_combination es - er
  have he := sq_eq_zero_iff.mp e
  rw [he, mul_zero] at er
  exact hb (Prod.ext he ((mul_eq_zero.mp er).resolve_right hi))

omit [Fintype F] in
theorem patch_card_le (z : Fin m × Fin m → F) (i : Fin m) : (patch z i).card ≤ m - 1 := by
  unfold patch
  refine card_image_le.trans ?_
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

theorem support_line_card (hi : u i ≠ 0) (z : Fin m × Fin m → F) (a b : F × F)
    (hb : b ≠ 0) :
    (univ.filter fun t : F ↦ a + t • b ∈ support u z i).card ≤ m + 1 := by
  have hp : (univ.filter fun t : F ↦ a + t • b ∈ patch z i).card ≤ m - 1 := by
    refine (card_le_card_of_injOn (t := patch z i) (fun t ↦ a + t • b)
      (fun _ h ↦ (mem_filter.mp h).2) ?_).trans (patch_card_le z i)
    exact fun _ _ _ _ e ↦ smul_left_injective F hb (add_left_cancel e)
  have hsub : (univ.filter fun t : F ↦ a + t • b ∈ support u z i) ⊆
      (univ.filter fun t : F ↦ a + t • b ∈ ordinary u i) ∪
      (univ.filter fun t : F ↦ a + t • b ∈ patch z i) := by
    intro t ht
    simpa only [mem_union, mem_filter, mem_univ, true_and] using
      mem_support.mp (mem_filter.mp ht).2
  have hm := i.isLt
  refine (card_le_card hsub).trans ((card_union_le _ _).trans
    ((Nat.add_le_add (ordinary_line_card hi a b hb) hp).trans ?_))
  omega

theorem union_line_card (hu : ∀ i, u i ≠ 0) (z : Fin m × Fin m → F)
    (a b : F × F) (hb : b ≠ 0) :
    (univ.filter fun t : F ↦ a + t • b ∈ univ.biUnion (support u z)).card ≤ m * (m + 1) := by
  let T := fun i ↦ univ.filter fun t : F ↦ a + t • b ∈ support u z i
  have hsub : (univ.filter fun t : F ↦ a + t • b ∈ univ.biUnion (support u z)) ⊆
      univ.biUnion T := by
    intro t ht
    obtain ⟨i, hi, hmem⟩ := mem_biUnion.mp (mem_filter.mp ht).2
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, hmem⟩⟩
  have hbound := card_biUnion_le_card_mul univ T (m + 1)
    (fun i _ ↦ support_line_card (hu i) z a b hb)
  rw [card_univ, Fintype.card_fin] at hbound
  exact (card_le_card hsub).trans hbound

theorem union_card (u : Fin m → F) (z : Fin m × Fin m → F) :
    (univ.biUnion (support u z)).card ≤ m * (m + 1) * Fintype.card F := by
  have hc (i : Fin m) : (support u z i).card ≤ (m + 1) * Fintype.card F := by
    have ho : (ordinary u i).card ≤ Fintype.card F := by
      rw [← card_univ]
      apply card_le_card_of_injOn Prod.fst (fun _ _ ↦ mem_univ _)
      intro x hx y hy e
      exact Prod.ext e (by rw [(mem_ordinary.mp hx).1, e, (mem_ordinary.mp hy).1])
    have hm : m ≤ m * Fintype.card F := Nat.le_mul_of_pos_right _ Fintype.card_pos
    unfold support
    refine (card_union_le _ _).trans ((Nat.add_le_add ho (patch_card_le z i)).trans ?_)
    rw [Nat.add_mul, one_mul]
    omega
  have hbound := card_biUnion_le_card_mul univ (support u z) ((m + 1) * Fintype.card F)
    (fun i _ ↦ hc i)
  rw [card_univ, Fintype.card_fin, ← mul_assoc] at hbound
  exact hbound

end Erdos66.Plane
end
end F31
section F32


/-!
Sections 3–4.1. The finite plane data used by projection and mixed-radix
counting. Label values may be natural numbers. Only labels used by a point
in its own class count toward the cardinality.
-/

section

namespace Erdos66.Plane

open Finset

structure Chart (m : ℕ) (F : Type*) [Field F] [DecidableEq F] [Fintype F] where
  E : Fin m → Finset (F × F)
  label : Fin m → (F × F) → ℕ

namespace Chart

variable {m : ℕ} {F : Type*} [Field F] [DecidableEq F] [Fintype F]

def rows (A : Chart m F) (h : ℕ) (n : F × F) : Finset (Row m F) :=
  reps (residues m h) A.E A.E n

def code (A : Chart m F) (n : F × F) (w : Row m F) : ℕ × ℕ :=
  (A.label w.1.1 w.2, A.label w.1.2 (n - w.2))

def repeated (A : Chart m F) (h : ℕ) (n : F × F) : Finset (Row m F) :=
  (A.rows h n).filter fun w ↦ ∃ v ∈ A.rows h n, v ≠ w ∧ A.code n v = A.code n w

def labels (A : Chart m F) : Finset ℕ :=
  univ.biUnion fun i ↦ (A.E i).image (A.label i)

def domain (A : Chart m F) : Finset (F × F) := univ.biUnion A.E

structure Good (A : Chart m F) (ε : ℝ) : Prop where
  pos : 0 < m
  card : ∀ i, (A.E i).card = Fintype.card F + m - 2
  flat : ∀ h : ℕ, h < m → ∀ n : F × F,
    |((A.rows h n).card : ℝ) - m| ≤ ε * m
  weight : ∀ h : ℕ, h < m → ∀ (n : F × F) (b : ℕ × ℕ),
    ((A.rows h n).filter fun w ↦ A.code n w = b).card ≤ 2
  mass : ∀ h : ℕ, h < m → ∀ n : F × F, ((A.repeated h n).card : ℝ) ≤ ε * m
  total : A.domain.card ≤ m * (m + 1) * Fintype.card F
  line : ∀ a b : F × F, b ≠ 0 →
    (univ.filter fun t : F ↦ a + t • b ∈ A.domain).card ≤ m * (m + 1)

variable {A : Chart m F} {h : ℕ} {n : F × F} {w : Row m F} {i : Fin m} {x : F × F}

theorem mem_rows :
    w ∈ A.rows h n ↔ w.1 ∈ residues m h ∧ w.2 ∈ A.E w.1.1 ∧ n - w.2 ∈ A.E w.1.2 :=
  mem_reps

theorem mem_repeated :
    w ∈ A.repeated h n ↔ w ∈ A.rows h n ∧
      ∃ v ∈ A.rows h n, v ≠ w ∧ A.code n v = A.code n w := mem_filter

theorem mem_labels (hx : x ∈ A.E i) : A.label i x ∈ A.labels :=
  mem_biUnion.mpr ⟨i, mem_univ _, mem_image_of_mem _ hx⟩

theorem mem_domain (hx : x ∈ A.E i) : x ∈ A.domain :=
  mem_biUnion.mpr ⟨i, mem_univ _, hx⟩

theorem code_mem (hw : w ∈ A.rows h n) : A.code n w ∈ A.labels ×ˢ A.labels :=
  mem_product.mpr ⟨mem_labels (mem_rows.mp hw).2.1, mem_labels (mem_rows.mp hw).2.2⟩

end Chart

end Erdos66.Plane
end
end F32
section F33


/-!
Section 4.2. The first sixteen digits are the slope indices, in increasing
order of significance. The plane coordinates have already been transformed.
-/

section

namespace Erdos66.Plane

open Remote Finset
open scoped Classical

noncomputable section

abbrev Idx (m : Fin 16 → ℕ) := ∀ i, Fin (m i)

def idxCode (m : Fin 16 → ℕ) : Idx m ≃ Fin (∏ i, m i) := finPiFinEquiv

abbrev ChartWord (m : Fin 16 → ℕ) (F : Type*) := Idx m × Planes F

abbrev WordPair (m : Fin 16 → ℕ) (F : Type*) := ChartWord m F × ChartWord m F

abbrev Letters := (Fin 16 → ℕ) × (Fin 16 → ℕ)

variable {m : Fin 16 → ℕ} {F : Type*} [Field F] [DecidableEq F] [Fintype F]

abbrev Atlas (m : Fin 16 → ℕ) (F : Type*) [Field F] [DecidableEq F] [Fintype F] :=
  ∀ i, Chart (m i) F

variable (A : Atlas m F) (f : Shifts F)

def word (x : ChartWord m F) : Prop :=
  ∀ i, x.2 i - f i x.2 ∈ (A i).E (x.1 i)

def words : Finset (ChartWord m F) := univ.filter (word A f)

def wordCode (x : ChartWord m F) (i : Fin 16) : ℕ :=
  (A i).label (x.1 i) (x.2 i - f i x.2)

def wordPairs (t : ℕ) (N : Planes F) : Finset (WordPair m F) :=
  (words A f ×ˢ words A f).filter fun w ↦
    w.1.2 + w.2.2 = N ∧ ((idxCode m w.1.1).val + (idxCode m w.2.1).val) % (∏ i, m i) = t

def codes (w : WordPair m F) : Letters := (wordCode A f w.1, wordCode A f w.2)

def pairLetters (w : WordPair m F) (i : Fin 16) : ℕ × ℕ :=
  ((codes A f w).1 i, (codes A f w).2 i)

def repeatedPairs (t : ℕ) (N : Planes F) : Finset (WordPair m F) :=
  (wordPairs A f t N).filter fun w ↦
    ∃ v ∈ wordPairs A f t N, v ≠ w ∧ codes A f v = codes A f w

variable {A f} {t : ℕ} {N : Planes F} {x : ChartWord m F} {w : WordPair m F}

@[simp] theorem mem_words : x ∈ words A f ↔ word A f x := by
  simp only [words, mem_filter, mem_univ, true_and]

theorem mem_wordPairs : w ∈ wordPairs A f t N ↔
    word A f w.1 ∧ word A f w.2 ∧ w.1.2 + w.2.2 = N ∧
      ((idxCode m w.1.1).val + (idxCode m w.2.1).val) % (∏ i, m i) = t := by
  simp only [wordPairs, mem_filter, mem_product, mem_words, and_assoc]

theorem mem_repeatedPairs : w ∈ repeatedPairs A f t N ↔
    w ∈ wordPairs A f t N ∧
      ∃ v ∈ wordPairs A f t N, v ≠ w ∧ codes A f v = codes A f w := mem_filter

theorem wordCode_mem (hx : word A f x) (i : Fin 16) : wordCode A f x i ∈ (A i).labels :=
  Chart.mem_labels (hx i)

theorem pairLetters_mem (hw : w ∈ wordPairs A f t N) (i : Fin 16) :
    pairLetters A f w i ∈ (A i).labels ×ˢ (A i).labels :=
  mem_product.mpr ⟨wordCode_mem (mem_wordPairs.mp hw).1 i, wordCode_mem (mem_wordPairs.mp hw).2.1 i⟩

end

end Erdos66.Plane
end
end F33
section F34


/-! The exact integer support of §4.2. The upper cutoff Q can end in the
middle of a copy of the inner radix. -/

section
open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit
open Plane Remote

structure Encoding (m : Fin 16 → ℕ) (p : ℕ) [Fact p.Prime] where
  pos : ∀ i, 0 < m i
  f : ℕ
  two : 2 ≤ f
  A : Atlas m (ZMod p)
  U : Planes (ZMod p) ≃ₗ[ZMod p] Planes (ZMod p)
  shifts : Shifts (ZMod p)

namespace Encoding

variable {m : Fin 16 → ℕ} {p : ℕ} [hp : Fact p.Prime]

abbrev I (m : Fin 16 → ℕ) := ∏ i, m i

variable (E : Encoding m p)

include E in
theorem I_pos : 0 < I m := Finset.prod_pos fun i _ ↦ E.pos i

theorem f_pos : 0 < E.f := lt_of_lt_of_le (by decide) E.two

def M := I m * E.f

theorem M_pos : 0 < E.M := Nat.mul_pos E.I_pos E.f_pos

def q := Raw.pos p E.M E.f 32

theorem q_pos : 0 < E.q := Raw.pos_pos hp.out.pos E.M_pos E.f_pos _

def idx (x : ℕ) : Idx m := (idxCode m).symm ⟨x % I m, Nat.mod_lt x E.I_pos⟩

@[simp] theorem idx_val (x : ℕ) : (idxCode m (E.idx x)).val = x % I m := by
  rw [idx, Equiv.apply_symm_apply]

def read (x : ℕ) : ChartWord m (ZMod p) := (E.idx x, E.U (Raw.proj p E.M E.f x))

def D (Q : ℕ) := (range Q).filter (fun x ↦ word E.A E.shifts (E.read x))

theorem mem_D {Q x : ℕ} :
    x ∈ E.D Q ↔ x < Q ∧ word E.A E.shifts (E.read x) := by simp [D]

theorem accepts {Q : ℕ} (x : ℕ) (hx : x ∈ E.D Q) :
    Remote.accepts (fun i ↦ (E.A i).domain) E.shifts (E.U (Raw.proj p E.M E.f x)) :=
  fun i ↦ Chart.mem_domain ((E.mem_D.mp hx).2 i)

def buffer (x : ℕ) : Fin E.f := ⟨x / I m % E.f, Nat.mod_lt _ E.f_pos⟩

def coins (x : ℕ) : Fin 33 → Fin E.f :=
  Fin.cases (E.buffer x) (Raw.fillers p E.M E.f E.f_pos x)

@[simp] theorem coins_zero (x : ℕ) : E.coins x 0 = E.buffer x := rfl

@[simp] theorem coins_succ (x : ℕ) (i : Fin 32) :
    E.coins x i.succ = Raw.fillers p E.M E.f E.f_pos x i := rfl

theorem read_injective {x y : ℕ} (ht : x/E.q = y/E.q) (hr : E.read x = E.read y)
    (hc : E.coins x = E.coins y) : x = y := by
  have hi : E.idx x = E.idx y := congrArg Prod.fst hr
  have hidx : x%I m = y%I m := by rw [← E.idx_val x, ← E.idx_val y, hi]
  have hv : Raw.proj p E.M E.f x = Raw.proj p E.M E.f y :=
    E.U.injective (congrArg Prod.snd hr)
  have hf : Raw.fillers p E.M E.f E.f_pos x = Raw.fillers p E.M E.f E.f_pos y :=
    funext fun i ↦ congrFun hc i.succ
  have hb : x/I m % E.f = y/I m % E.f := congrArg Fin.val (congrFun hc 0)
  have he := Raw.tail_eq E.f_pos hv hf ht 0 (Nat.zero_le _)
  simp only [Raw.tail, Raw.pos, pow_zero, Nat.mul_one, M, ← Nat.div_div_eq_div_mul] at he
  exact Raw.eq_of_mod_div hidx (Raw.eq_of_mod_div hb he)

end Encoding
end Erdos66.Digit
end
end
end F34
section F35


/-!
Section 4.2. Subtracting the successive translations is a triangular
permutation. For fixed indices the unshifted choices form a Cartesian product.
-/

section

namespace Erdos66.Plane

open Remote Finset

variable {m : Fin 16 → ℕ} {F : Type*} [Field F] {f : Shifts F}

def residual (f : Shifts F) (x : Planes F) : Planes F := fun i ↦ x i - f i x

theorem residual_injective (hf : PrefixShift f) : Function.Injective (residual f) := by
  intro x y he
  have hs (n : ℕ) : Prefix n x y := by
    induction n with
    | zero => exact fun _ h ↦ (Nat.not_lt_zero _ h).elim
    | succ n ih =>
      intro i hi
      have h := congrFun he i
      unfold residual at h
      have hh := hf i x y (fun j hj ↦ ih j (by omega))
      simp only [hh, sub_left_inj] at h
      exact h
  exact funext (fun i ↦ hs 16 i i.isLt)

variable [DecidableEq F] [Fintype F] {A : Atlas m F} {ε : ℝ}

theorem words_fiber (hA : ∀ i, (A i).Good ε) (hf : PrefixShift f) (q : Idx m) :
    ((words A f).filter fun x ↦ x.1 = q).card =
      ∏ i, (Fintype.card F + m i - 2) := by
  classical
  let T := Fintype.piFinset (fun i ↦ (A i).E (q i))
  have hcard : T.card = ∏ i, (Fintype.card F + m i - 2) := by
    unfold T
    rw [Fintype.card_piFinset]
    exact prod_congr rfl fun i _ ↦ (hA i).card _
  rw [← hcard]
  apply card_bij (fun x _ ↦ residual f x.2)
  · intro x hx
    obtain ⟨hw, he⟩ := mem_filter.mp hx
    unfold T
    rw [← he]
    exact Fintype.mem_piFinset.mpr (mem_words.mp hw)
  · intro x hx y hy h
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
      (residual_injective hf h)
  · intro y hy
    obtain ⟨x, hx⟩ := Finite.surjective_of_injective (residual_injective hf) y
    rw [← hx] at hy
    exact ⟨(q, x), mem_filter.mpr ⟨mem_words.mpr (Fintype.mem_piFinset.mp hy), rfl⟩, hx⟩

theorem words_card (hA : ∀ i, (A i).Good ε) (hf : PrefixShift f) :
    (words A f).card = (∏ i, m i) * ∏ i, (Fintype.card F + m i - 2) := by
  classical
  have hs : Set.MapsTo Prod.fst (words A f : Set (ChartWord m F)) (univ : Finset (Idx m)) :=
    fun _ _ ↦ mem_univ _
  rw [card_eq_sum_card_fiberwise hs]
  simp only [words_fiber hA hf, sum_const, card_univ, Idx, Fintype.card_pi,
    Fintype.card_fin, smul_eq_mul]

end Erdos66.Plane
end
end F35
section F36


/-! Periodicity and exact enumeration before restricting to the outer
radix. The finite inverse is obtained from injectivity and equal sizes. -/

section
open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit
open Plane Remote

namespace Raw

theorem value_mod (p M f x : ℕ) {j : ℕ} (hj : j < 32) :
    value p M f (x % pos p M f 32) j = value p M f x j := by
  have hd : pos p M f j * p ∣ pos p M f 32 := by
    refine ⟨f * (p*f)^(32-(j+1)), ?_⟩
    unfold pos
    calc
      _ = M * (p*f)^((j+1)+(32-(j+1))) := by rw [Nat.add_sub_of_le hj]
      _ = _ := by rw [pow_add, pow_succ]; ac_rfl
  have HH := congrArg (fun y ↦ y / pos p M f j) (Nat.mod_mod_of_dvd x hd)
  simp only [Nat.mod_mul_right_div_self] at HH
  exact (ZMod.natCast_eq_natCast_iff' _ _ p).mpr HH

theorem proj_mod (p M f x : ℕ) :
    proj p M f (x % pos p M f 32) = proj p M f x := by
  funext i
  exact Prod.ext (value_mod _ _ _ _ (by omega : 2*i.val < 32))
    (value_mod _ _ _ _ (by omega : 2*i.val+1 < 32))

end Raw

namespace Encoding

variable {m : Fin 16 → ℕ} {p : ℕ} [hp : Fact p.Prime]
variable (E : Encoding m p)

theorem q_eq : E.q = I m * E.f^33 * p^32 := by
  unfold q Raw.pos M
  rw [mul_pow, show E.f^33 = E.f^32 * E.f by rw [pow_succ]]
  ac_rfl

theorem idx_mod (x : ℕ) : E.idx (x%E.q) = E.idx x := by
  apply (idxCode m).injective
  apply Fin.ext
  rw [idx_val, idx_val]
  exact Nat.mod_mod_of_dvd x (dvd_mul_of_dvd_left (dvd_mul_right (I m) E.f) _)

theorem read_mod (x : ℕ) : E.read (x%E.q) = E.read x := by
  unfold read
  rw [idx_mod, q, Raw.proj_mod]

theorem mem_D_mod (Q x : ℕ) : x ∈ E.D Q ↔ x < Q ∧ x%E.q ∈ E.D E.q := by
  rw [mem_D, mem_D, read_mod, and_iff_right (Nat.mod_lt x E.q_pos)]

theorem reader_card :
    Fintype.card (ChartWord m (ZMod p) × (Fin 33 → Fin E.f)) = E.q := by
  rw [Fintype.card_prod, Fintype.card_prod]
  have hi : Fintype.card (Idx m) = I m :=
    (Fintype.card_congr (idxCode m)).trans (Fintype.card_fin _)
  have hc : Fintype.card (Planes (ZMod p)) = p^32 := by
    change Fintype.card (Fin 16 → ZMod p × ZMod p) = _
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, ZMod.card, ← sq, ← pow_mul]
  rw [hi, hc, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, q_eq]
  ac_rfl

def reader : Fin E.q ≃ ChartWord m (ZMod p) × (Fin 33 → Fin E.f) :=
  Equiv.ofBijective (fun x ↦ (E.read x.val, E.coins x.val)) (by
    rw [Fintype.bijective_iff_injective_and_card, E.reader_card, Fintype.card_fin]
    refine ⟨?_,rfl⟩
    intro x y he
    apply Fin.ext
    exact E.read_injective (by rw [Nat.div_eq_of_lt x.isLt, Nat.div_eq_of_lt y.isLt])
      (congrArg Prod.fst he) (congrArg Prod.snd he))

def write (w : ChartWord m (ZMod p)) (u : Fin 33 → Fin E.f) := (E.reader.symm (w,u)).val

theorem write_lt (w : ChartWord m (ZMod p)) (u : Fin 33 → Fin E.f) : E.write w u < E.q :=
  (E.reader.symm (w,u)).isLt

@[simp] theorem read_write (w : ChartWord m (ZMod p)) (u : Fin 33 → Fin E.f) :
    E.read (E.write w u) = w := congrArg Prod.fst (E.reader.apply_symm_apply (w,u))

@[simp] theorem coins_write (w : ChartWord m (ZMod p)) (u : Fin 33 → Fin E.f) :
    E.coins (E.write w u) = u := congrArg Prod.snd (E.reader.apply_symm_apply (w,u))

theorem write_read {x : ℕ} (hx : x < E.q) : E.write (E.read x) (E.coins x) = x :=
  congrArg Fin.val (E.reader.symm_apply_apply ⟨x,hx⟩)

theorem inner_card {ε : ℝ} (hA : ∀ i, (E.A i).Good ε) (hf : PrefixShift E.shifts) :
    #(E.D E.q) = I m * E.f^33 * ∏ i, (p + m i - 2) := by
  have hh : #(E.D E.q) = #(words E.A E.shifts ×ˢ (univ : Finset (Fin 33 → Fin E.f))) := by
    refine card_bij' (fun x _ ↦ (E.read x,E.coins x)) (fun w _ ↦ E.write w.1 w.2)
      ?_ ?_ ?_ ?_
    · exact fun x hx ↦ mk_mem_product (mem_words.mpr (E.mem_D.mp hx).2) (mem_univ _)
    · intro w hw
      rw [E.mem_D, E.read_write]
      exact ⟨E.write_lt _ _,mem_words.mp (mem_product.mp hw).1⟩
    · exact fun x hx ↦ E.write_read (E.mem_D.mp hx).1
    · exact fun _ _ ↦ Prod.ext (E.read_write _ _) (E.coins_write _ _)
  rw [hh, card_product, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    words_card hA hf, ZMod.card]
  exact Nat.mul_right_comm _ _ _

end Encoding
end Erdos66.Digit
end
end
end F36
section F37


/-! Carry arithmetic in §§4.2 and 6. The low overflow at a position may
depend on the entire prescribed carry string. -/

section

open Finset
namespace Erdos66
namespace Digit

theorem bit_bound (b : Bool) : b.toNat ≤ 1 := by
  cases b <;> decide

/-- Target minus the input bit, reduced to the canonical representative. -/
def adjusted (q t : ℕ) (h : Bool) :=
  if h.toNat > t then q - 1 else t - h.toNat

theorem adjusted_lt {q t : ℕ} (ht : t < q) (h : Bool) : adjusted q t h < q := by
  unfold adjusted
  split <;> omega

/-- Carry from an entry of the list with no incoming bit. -/
theorem adjusted_carry {q t x y : ℕ} {h e : Bool}
    (hx : x < q) (hy : y < q)
    (hs : x + y = adjusted q t h + q * e.toNat) :
    x + y + h.toNat = t + q * (e.toNat + (if h.toNat > t then 1 else 0)) ∧
      e.toNat + (if h.toNat > t then 1 else 0) ≤ 1 := by
  by_cases ht : h.toNat > t
  · have hh := bit_bound h
    cases e <;> simp [adjusted, ht] at hs ⊢ <;> omega
  · simp only [adjusted, if_neg ht, Nat.add_zero] at hs ⊢
    exact ⟨by omega, bit_bound e⟩

/-- The bit marking which half contains each summand fixes the carry.
This also works for odd radices. -/
theorem carry_of_halves {q t x y z w : ℕ} {h e e' : Bool}
    (hx : x < q) (hy : y < q) (hz : z < q) (hw : w < q)
    (h₁ : 2*x < q ↔ 2*z < q) (h₂ : 2*y < q ↔ 2*w < q)
    (hs : x + y + h.toNat = t + q * e.toNat)
    (hs' : z + w + h.toNat = t + q * e'.toNat) : e = e' := by
  cases e <;> cases e' <;> first | rfl | (simp at hs hs'; omega)

/-- A recorded free digit, the target and the input bit determine
the opposite digit and output bit together. -/
theorem free_unique {q t x y z : ℕ} {h e e' : Bool}
    (hy : y < q) (hz : z < q)
    (hs : x + y + h.toNat = t + q * e.toNat)
    (hs' : x + z + h.toNat = t + q * e'.toNat) : y = z ∧ e = e' := by
  cases e <;> cases e' <;> simp at hs hs' ⊢ <;> omega

theorem free_exists {q t x : ℕ} (hx : x < q) (ht : t < q) (h : Bool) :
    ∃ y < q, ∃ e : Bool, x + y + h.toNat = t + q * e.toNat := by
  have hh := bit_bound h
  by_cases H : x + h.toNat ≤ t
  · refine ⟨t - (x + h.toNat), by omega, false, ?_⟩
    simp
    omega
  · refine ⟨t + q - (x + h.toNat), by omega, true, ?_⟩
    simp
    omega

/-- Fixed fillers determine both the low overflow and the full carry. -/
theorem filler_bits_unique {f j x y : ℕ} {d e d' e' : Bool}
    (hf : 2 ≤ f)
    (hs : x + y + d.toNat = j + f * e.toNat)
    (hs' : x + y + d'.toNat = j + f * e'.toNat) : d = d' ∧ e = e' := by
  have hd := bit_bound d
  have hd' := bit_bound d'
  have ee : e = e' := by
    cases e <;> cases e' <;> first | rfl | (simp at hs hs'; omega)
  subst e'
  cases d <;> cases d' <;> simp at hs hs' ⊢ <;> omega

/-- Ordered choices of fillers, including the buffer case. -/
def fillers (f j : ℕ) (d e : Bool) :=
  ((range f ×ˢ range f).filter fun p ↦
    p.1 + p.2 + d.toNat = j + f * e.toNat).card

theorem fillers_eq {f j : ℕ} (hj : j < f) (d e : Bool) :
    fillers f j d e =
      if e then f - j - 1 + d.toNat else j + 1 - d.toNat := by
  let s := j + f * e.toNat
  have hd := bit_bound d
  have H : fillers f j d e =
      #(Ico (s + 1 - (d.toNat + f)) (min f (s + 1 - d.toNat))) := by
    refine card_bij' (fun p _ ↦ p.1) (fun a _ ↦ (a, s - (a + d.toNat))) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_product, mem_range] at hp
      simp only [mem_Ico, lt_min_iff]
      unfold s
      omega
    · intro a ha
      simp only [mem_Ico, lt_min_iff] at ha
      simp only [mem_filter, mem_product, mem_range]
      unfold s at ha ⊢
      omega
    · rintro ⟨x, y⟩ hp
      simp only [mem_filter, mem_product, mem_range] at hp
      apply Prod.ext
      · rfl
      · change s - (x + d.toNat) = y
        unfold s
        omega
    · intro a _
      rfl
  rw [H, Nat.card_Ico]
  cases e <;> simp [s] <;> omega

def lower (f j : ℕ) (e : Bool) := if e then f - j - 1 else j

theorem fillers_between {f j : ℕ} (hj : j < f) (d e : Bool) :
    lower f j e ≤ fillers f j d e ∧ fillers f j d e ≤ lower f j e + 1 := by
  rw [fillers_eq hj]
  have hd := bit_bound d
  cases e <;> simp [lower] <;> omega

/-- Sum the separate bounds over all strings of carries. -/
theorem sum_filler_bounds {n f : ℕ} (j : Fin n → ℕ) (hj : ∀ i, j i < f) (a : ℕ) :
    (∑ e : Fin n → Bool, ∏ i, (lower f (j i) (e i) + a)) = (f - 1 + 2*a)^n := by
  rw [← Fintype.prod_sum (fun i b ↦ lower f (j i) b + a)]
  have H (i : Fin n) : (∑ b, (lower f (j i) b + a)) = f - 1 + 2*a := by
    rw [Fintype.sum_bool]
    have hi := hj i
    simp [lower]
    omega
  simp_rw [H]
  simp

/-- The lower and upper product bounds hold for arbitrary dependence
of every low overflow on all n bits. In the manuscript n = 33. -/
theorem filler_sum_between {n f : ℕ} (hf : 0 < f)
    (j : Fin n → ℕ) (hj : ∀ i, j i < f)
    (d : (Fin n → Bool) → Fin n → Bool) :
    (f-1)^n ≤ ∑ e : Fin n → Bool, ∏ i, fillers f (j i) (d e i) (e i) ∧
      (∑ e : Fin n → Bool, ∏ i, fillers f (j i) (d e i) (e i)) ≤ (f+1)^n := by
  have h₀ := sum_filler_bounds j hj 0
  have h₁ := sum_filler_bounds j hj 1
  rw [show f - 1 + 2*1 = f+1 by omega] at h₁
  simp only [Nat.mul_zero, Nat.add_zero] at h₀
  rw [← h₀, ← h₁]
  constructor
  · exact sum_le_sum fun e _ ↦ Finset.prod_le_prod (fun _ _ ↦ Nat.zero_le _)
      fun i _ ↦ (fillers_between (hj i) (d e i) (e i)).1
  · exact sum_le_sum fun e _ ↦ Finset.prod_le_prod (fun _ _ ↦ Nat.zero_le _)
      fun i _ ↦ (fillers_between (hj i) (d e i) (e i)).2

/-- The set of complete low-part solutions may vary with the prescribed
carry string. Each solution may have a different vector of low overflows. -/
theorem filler_branches {n f a b : ℕ} {α : Type*} (hf : 0 < f)
    (j : Fin n → ℕ) (hj : ∀ i, j i < f) (S : (Fin n → Bool) → Finset α)
    (hs : ∀ e, a ≤ #(S e) ∧ #(S e) ≤ b)
    (d : (Fin n → Bool) → α → Fin n → Bool) :
    let N := ∑ e : Fin n → Bool, ∑ x ∈ S e, ∏ i, fillers f (j i) (d e x i) (e i)
    a * (f-1)^n ≤ N ∧ N ≤ b * (f+1)^n := by
  dsimp only
  have h₀ := sum_filler_bounds j hj 0
  have h₁ := sum_filler_bounds j hj 1
  rw [show f - 1 + 2*1 = f+1 by omega] at h₁
  simp only [Nat.mul_zero, Nat.add_zero] at h₀
  rw [← h₀, ← h₁, mul_sum, mul_sum]
  constructor
  · refine sum_le_sum fun e _ ↦ ?_
    refine (Nat.mul_le_mul_right _ (hs e).1).trans ?_
    rw [← sum_const_nat (s := S e) (f := fun _ ↦ ∏ i, lower f (j i) (e i))
      (fun _ _ ↦ rfl)]
    exact sum_le_sum fun x _ ↦ Finset.prod_le_prod (fun _ _ ↦ Nat.zero_le _)
      fun i _ ↦ (fillers_between (hj i) (d e x i) (e i)).1
  · refine sum_le_sum fun e _ ↦ ?_
    refine le_trans ?_ (Nat.mul_le_mul_right _ (hs e).2)
    rw [← sum_const_nat (s := S e) (f := fun _ ↦ ∏ i, (lower f (j i) (e i) + 1))
      (fun _ _ ↦ rfl)]
    exact sum_le_sum fun x _ ↦ Finset.prod_le_prod (fun _ _ ↦ Nat.zero_le _)
      fun i _ ↦ (fillers_between (hj i) (d e x i) (e i)).2

end Digit
end Erdos66
end
end F37
section F38


/-! Mixed radix pairs of actual integers. Fully free blocks, restricted
blocks and joined blocks use the same finite convolution. -/

section

open Finset
namespace Erdos66.Digit

/-- Concatenate a low digit of radix q with a high digit. -/
def pack (q : ℕ) (p : ℕ × ℕ) := p.1 + q * p.2

theorem pack_mod {q x : ℕ} (hx : x < q) (a : ℕ) : (x + q*a) % q = x := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem pack_div {q x : ℕ} (hx : x < q) (a : ℕ) : (x + q*a) / q = a := by
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hx), Nat.div_eq_of_lt hx, Nat.zero_add]

theorem pack_inj {q x y a b : ℕ} (hx : x < q) (hy : y < q)
    (eq : x + q*a = y + q*b) : x = y ∧ a = b := by
  constructor
  · have hh := congrArg (fun i ↦ i % q) eq
    simpa only [pack_mod hx, pack_mod hy] using hh
  · have hh := congrArg (fun i ↦ i / q) eq
    simpa only [pack_div hx, pack_div hy] using hh

def packSet (q : ℕ) (X Y : Finset ℕ) := (X ×ˢ Y).image (pack q)

theorem mem_packSet {q x : ℕ} {X Y : Finset ℕ} (hx : ∀ a ∈ X, a < q) :
    x ∈ packSet q X Y ↔ x % q ∈ X ∧ x / q ∈ Y := by
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := mem_image.mp h
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    change (a + q*b) % q ∈ X ∧ (a + q*b) / q ∈ Y
    rw [pack_mod (hx _ ha), pack_div (hx _ ha)]
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    exact mem_image.mpr ⟨(x%q, x/q), mk_mem_product ha hb, Nat.mod_add_div x q⟩

theorem card_packSet {q : ℕ} {X Y : Finset ℕ} (hx : ∀ a ∈ X, a < q) :
    #(packSet q X Y) = #X * #Y := by
  rw [packSet, card_image_of_injOn, card_product]
  intro p hp p' hp' he
  have e := pack_inj (hx _ (mem_product.mp hp).1) (hx _ (mem_product.mp hp').1) he
  exact Prod.ext e.1 e.2

theorem lt_packSet {q m x : ℕ} {X Y : Finset ℕ}
    (hx : ∀ a ∈ X, a < q) (hy : ∀ b ∈ Y, b < m)
    (he : x ∈ packSet q X Y) : x < q*m := by
  obtain ⟨⟨a,b⟩, hp, rfl⟩ := mem_image.mp he
  obtain ⟨ha, hb⟩ := mem_product.mp hp
  calc
    pack q (a,b) < q + q*b := Nat.add_lt_add_right (hx _ ha) _
    _ = q * (b+1) := by ring
    _ ≤ q*m := Nat.mul_le_mul_left q (hy _ hb)

/-- Split an ordinary sum at the boundary between digits.
The intermediate carry is selected by comparing the low sum with q. -/
theorem split_sum {q u t a b : ℕ} (hu : u < 2*q) (ht : t < q) (z : Bool) :
    (u + q*a = t + q*b ∧ decide (q ≤ u) = z) ↔
      u = t + q * z.toNat ∧ a + z.toNat = b := by
  cases z
  · simp
    constructor
    · rintro ⟨h₁, h₂⟩
      exact pack_inj h₂ ht h₁
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, ht⟩
  · simp
    constructor
    · rintro ⟨h₁, h₂⟩
      have h₃ : (u-q) + q*(a+1) = t + q*b := by
        rw [Nat.mul_succ]
        omega
      have h₄ := pack_inj (show u-q < q by omega) ht h₃
      omega
    · rintro ⟨rfl, rfl⟩
      rw [Nat.mul_succ]
      omega

structure Block where
  q : ℕ
  pos : 0 < q
  left : Finset ℕ
  right : Finset ℕ
  left_lt : ∀ x ∈ left, x < q
  right_lt : ∀ x ∈ right, x < q

namespace Block

def join (A B : Block) : Block where
  q := A.q * B.q
  pos := Nat.mul_pos A.pos B.pos
  left := packSet A.q A.left B.left
  right := packSet A.q A.right B.right
  left_lt _ h := lt_packSet A.left_lt B.left_lt h
  right_lt _ h := lt_packSet A.right_lt B.right_lt h

theorem join_left (A B : Block) : #(A.join B).left = #A.left * #B.left :=
  card_packSet A.left_lt

theorem join_right (A B : Block) : #(A.join B).right = #A.right * #B.right :=
  card_packSet A.right_lt

/-- A carry-specific fiber of the ordinary ordered sum. -/
def pairs (A : Block) (t : ℕ) (h e : Bool) :=
  (A.left ×ˢ A.right).filter fun p ↦ p.1 + p.2 + h.toNat = t + A.q * e.toNat

theorem mem_pairs {A : Block} {t : ℕ} {h e : Bool} {p : ℕ × ℕ} :
    p ∈ A.pairs t h e ↔
    (p.1 ∈ A.left ∧ p.2 ∈ A.right) ∧ p.1 + p.2 + h.toNat = t + A.q * e.toNat := by
  rw [pairs, mem_filter, mem_product]

def mid (q : ℕ) (h : Bool) (p : ℕ × ℕ) :=
  decide (q ≤ p.1 % q + p.2 % q + h.toNat)

def lowPair (q : ℕ) (p : ℕ × ℕ) := (p.1 % q, p.2 % q)

def highPair (q : ℕ) (p : ℕ × ℕ) := (p.1 / q, p.2 / q)

def packPair (q : ℕ) (r : (ℕ × ℕ) × (ℕ × ℕ)) :=
  (r.1.1 + q*r.2.1, r.1.2 + q*r.2.2)

theorem split_packPair {q : ℕ} {x y : ℕ × ℕ} (hx : x.1 < q) (hy : x.2 < q) :
    lowPair q (packPair q (x,y)) = x ∧ highPair q (packPair q (x,y)) = y := by
  simp only [packPair, lowPair, highPair, pack_mod hx, pack_mod hy, pack_div hx,
    pack_div hy, Prod.mk.eta, and_self]

theorem pack_splitPair (q : ℕ) (p : ℕ × ℕ) :
    packPair q (lowPair q p, highPair q p) = p := by
  simp only [packPair, lowPair, highPair, Nat.mod_add_div, Prod.mk.eta]

theorem mem_join_filter (A B : Block) {t : ℕ} (ht : t < A.q) (s : ℕ) (h e z : Bool)
    (p : ℕ × ℕ) :
    p ∈ ((A.join B).pairs (t + A.q*s) h e).filter (fun r ↦ mid A.q h r = z) ↔
    (lowPair A.q p, highPair A.q p) ∈ A.pairs t h z ×ˢ B.pairs s z e := by
  have hx := Nat.mod_lt p.1 A.pos
  have hy := Nat.mod_lt p.2 A.pos
  have hh := bit_bound h
  have hu : p.1 % A.q + p.2 % A.q + h.toNat < 2*A.q := by omega
  have heq : p.1 + p.2 + h.toNat =
      (p.1 % A.q + p.2 % A.q + h.toNat) + A.q*(p.1/A.q + p.2/A.q) := by
    rw [Nat.mul_add]
    have hu₁ := Nat.mod_add_div p.1 A.q
    have hu₂ := Nat.mod_add_div p.2 A.q
    omega
  rw [mem_filter, mem_pairs]
  simp only [mem_pairs, join, mem_packSet A.left_lt, mem_packSet A.right_lt,
    mid, lowPair, highPair, mem_product]
  rw [heq, show t + A.q*s + A.q*B.q*e.toNat = t + A.q*(s + B.q*e.toNat) by ring]
  have H := split_sum (a := p.1 / A.q + p.2 / A.q) (b := s + B.q * e.toNat) hu ht z
  tauto

theorem card_join_filter (A B : Block) {t : ℕ} (ht : t < A.q) (s : ℕ) (h e z : Bool) :
    #(((A.join B).pairs (t + A.q*s) h e).filter (fun r ↦ mid A.q h r = z)) =
      #(A.pairs t h z) * #(B.pairs s z e) := by
  rw [← card_product]
  refine card_bij' (fun p _ ↦ (lowPair A.q p, highPair A.q p))
    (fun r _ ↦ packPair A.q r) ?_ ?_ ?_ ?_
  · exact fun p hp ↦ (mem_join_filter A B ht s h e z p).mp hp
  · rintro ⟨x,y⟩ hp
    have hx := (mem_pairs.mp (mem_product.mp hp).1).1
    have H := split_packPair (y := y) (A.left_lt _ hx.1) (A.right_lt _ hx.2)
    rw [mem_join_filter A B ht, H.1, H.2]
    exact hp
  · exact fun p _ ↦ pack_splitPair A.q p
  · rintro ⟨x,y⟩ hp
    have hx := (mem_pairs.mp (mem_product.mp hp).1).1
    have H := split_packPair (y := y) (A.left_lt _ hx.1) (A.right_lt _ hx.2)
    exact Prod.ext H.1 H.2

/-- Split the full integer representation count, with both incoming and
final carries fixed. There is no assumption on either support. -/
theorem card_join (A B : Block) {t : ℕ} (ht : t < A.q) (s : ℕ) (h e : Bool) :
    #((A.join B).pairs (t + A.q*s) h e) =
      ∑ z : Bool, #(A.pairs t h z) * #(B.pairs s z e) := by
  rw [Fintype.sum_bool, ← card_join_filter A B ht s h e true,
    ← card_join_filter A B ht s h e false]
  simpa only [Bool.not_eq_true] using
    (card_filter_add_card_filter_not (s := (A.join B).pairs (t + A.q*s) h e)
      (fun p ↦ mid A.q h p = true)).symm

end Block
end Erdos66.Digit
end
end F38
section F39


/-! Exact carry propagation through the initial index block, buffer,
and thirty-two raw coordinates. -/

section
open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit
open Plane Remote

namespace Raw

def digit (x d r : ℕ) := x/d%r

theorem carry_one (x y : ℕ) : carry x y 1 = false := by simp [carry, Nat.mod_one]

theorem digit_mod {x t d r : ℕ} (h : x % (d*r) = t % (d*r)) :
    digit x d r = digit t d r := by
  simpa only [Nat.mod_mul_right_div_self, digit] using congrArg (· / d) h

theorem digit_mod_of_dvd {x t d r q : ℕ} (hd : d*r ∣ q) (h : x%q = t%q) :
    digit x d r = digit t d r := by
  apply digit_mod
  rw [← Nat.mod_mod_of_dvd x hd, ← Nat.mod_mod_of_dvd t hd, h]

theorem mod_next {x t d r : ℕ} (h : x%d = t%d) (he : digit x d r = digit t d r) :
    x % (d*r) = t % (d*r) := by
  apply eq_of_mod_div (d := d)
  · rw [Nat.mod_mod_of_dvd x (dvd_mul_right _ _), Nat.mod_mod_of_dvd t (dvd_mul_right _ _), h]
  · rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self]
    exact he

theorem carry_digit {d r : ℕ} (hd : 0 < d) (hr : 0 < r) (x y : ℕ) :
    digit x d r + digit y d r + (carry x y d).toNat =
      digit (x+y) d r + r*(carry x y (d*r)).toNat := by
  have h₁ := Nat.mod_add_div (x/d) r
  have h₂ := Nat.mod_add_div (y/d) r
  have h₃ := Nat.mod_add_div ((x+y)/d) r
  have h₄ := div_add x y hd
  have h₅ := congrArg (fun z ↦ r*z) (div_add x y (Nat.mul_pos hd hr))
  simp only [Nat.div_div_eq_div_mul] at h₁ h₂ h₃
  simp only [Nat.mul_add] at h₅
  unfold digit
  omega

def bit (x y r : ℕ) (b : Bool) := decide (r ≤ x+y+b.toNat)

theorem split_bit {x y t r : ℕ} (hx : x < r) (hy : y < r) (h : Bool)
    (he : (x+y+h.toNat)%r = t) :
    x+y+h.toNat = t+r*(bit x y r h).toNat := by
  subst t
  have hb := bit_bound h
  by_cases hh : r ≤ x+y+h.toNat
  · simp only [bit, decide_eq_true hh, Bool.toNat_true, Nat.mul_one]
    rw [Nat.mod_eq_sub_mod hh, Nat.mod_eq_of_lt (show x+y+h.toNat-r < r by omega)]
    omega
  · simp [bit,hh,Nat.mod_eq_of_lt (lt_of_not_ge hh)]

theorem actual_bit {d r : ℕ} (hd : 0 < d) (hr : 0 < r) (x y : ℕ) :
    bit (digit x d r) (digit y d r) r (carry x y d) = carry x y (d*r) := by
  have hc := carry_digit hd hr x y
  have ht : digit (x+y) d r < r := Nat.mod_lt _ hr
  unfold bit
  rw [hc]
  cases carry x y (d*r) <;> simp [ht]

end Raw

namespace Encoding

variable {m : Fin 16 → ℕ} {p : ℕ} [hp : Fact p.Prime]
variable (E : Encoding m p)

def place : ℕ → ℕ
  | 0 => 1
  | i+1 => Raw.pos p E.M E.f i

def radix (m : Fin 16 → ℕ) (p : ℕ) : ℕ → ℕ
  | 0 => I m
  | _+1 => p

theorem place_pos (i : ℕ) : 0 < E.place i := by
  cases i
  · exact Nat.one_pos
  · exact Raw.pos_pos hp.out.pos E.M_pos E.f_pos _

include E in
theorem radix_pos (i : ℕ) : 0 < radix m p i := by
  cases i
  · exact E.I_pos
  · exact hp.out.pos

theorem place_succ (i : ℕ) : E.place (i+1) = E.place i * radix m p i * E.f := by
  cases i with
  | zero => simp [place, radix, Raw.pos, M]
  | succ i =>
    simp only [place, radix, Raw.pos, pow_succ, Nat.mul_assoc]

theorem place_dvd {i j : ℕ} (h : i ≤ j) : E.place i ∣ E.place j := by
  induction h with
  | refl => exact dvd_refl _
  | step h ih =>
    rw [E.place_succ]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ih _) _

theorem place_dvd_q (i : Fin 33) : E.place (i.val+1) ∣ E.q :=
  E.place_dvd i.isLt

def low (x : ℕ) (i : Fin 33) := Raw.digit x (E.place i) (radix m p i)

theorem low_lt (x : ℕ) (i : Fin 33) : E.low x i < radix m p i :=
  Nat.mod_lt _ (E.radix_pos i)

theorem low_zero (x : ℕ) : E.low x 0 = x%I m := by
  simp [low, Raw.digit, place, radix]

theorem coin_val (x : ℕ) (i : Fin 33) :
    (E.coins x i).val = Raw.digit x (E.place i * radix m p i) E.f := by
  cases i using Fin.cases with
  | zero => simp [coins_zero, buffer, Raw.digit, place, radix]
  | succ i => simp [Raw.fillers, Raw.tail, Raw.digit, place, radix, Nat.div_div_eq_div_mul]

abbrev Bits := Fin 33 → Bool

def incoming (b : Bits) : Bits := Fin.cases false (fun i ↦ b i.castSucc)

def bits (x y : ℕ) : Bits := fun i ↦ Raw.carry x y (E.place (i.val+1))

theorem incoming_bits (x y : ℕ) (i : Fin 33) :
    incoming (E.bits x y) i = Raw.carry x y (E.place i) := by
  cases i using Fin.cases with
  | zero => exact (Raw.carry_one x y).symm
  | succ i => rfl

def overflow (x y : ℕ) (b : Bits) (i : Fin 33) :=
  Raw.bit (E.low x i) (E.low y i) (radix m p i) (incoming b i)

theorem overflow_bits (x y : ℕ) (i : Fin 33) :
    E.overflow x y (E.bits x y) i = Raw.carry x y (E.place i * radix m p i) := by
  rw [overflow, incoming_bits]
  exact Raw.actual_bit (E.place_pos i) (E.radix_pos i) x y

def LowSum (t x y : ℕ) (b : Bits) : Prop :=
  ∀ i, (E.low x i + E.low y i + (incoming b i).toNat) % radix m p i = E.low t i

def CoinSum (t x y : ℕ) (b : Bits) : Prop :=
  ∀ i, (E.coins x i).val + (E.coins y i).val + (E.overflow x y b i).toNat =
    (E.coins t i).val + E.f * (b i).toNat

theorem lowSum_bits {t x y : ℕ} (he : (x+y)%E.q = t) : E.LowSum t x y (E.bits x y) := by
  intro i
  have hd := E.place_dvd_q i
  rw [E.place_succ] at hd
  have h := Raw.digit_mod_of_dvd (dvd_trans (dvd_mul_right _ E.f) hd)
    (show (x+y)%E.q = t%E.q by rw [← he, Nat.mod_mod])
  unfold low
  rw [incoming_bits, Raw.carry_digit (E.place_pos i) (E.radix_pos i), ← h]
  exact pack_mod (E.low_lt (x+y) i) _

theorem coinSum_bits {t x y : ℕ} (he : (x+y)%E.q = t) : E.CoinSum t x y (E.bits x y) := by
  intro i
  have hd := E.place_dvd_q i
  rw [E.place_succ] at hd
  have h := Raw.digit_mod_of_dvd hd (show (x+y)%E.q = t%E.q by rw [← he, Nat.mod_mod])
  rw [E.coin_val, E.coin_val, E.coin_val, E.overflow_bits, ← h, bits, E.place_succ]
  exact Raw.carry_digit (Nat.mul_pos (E.place_pos i) (E.radix_pos i)) E.f_pos x y

end Encoding
end Erdos66.Digit
end
end
end F39
section F40


/-! Local equations imply the global sum. At fixed fillers, there is
only one possible path of thirty-three output bits. -/

section
open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit

namespace Raw

theorem sum_step {d r t x y : ℕ} (hd : 0 < d) (hr : 0 < r) (h : (x+y)%d = t%d)
    {e : Bool} (he : digit x d r + digit y d r + (carry x y d).toNat =
      digit t d r + r*e.toNat) :
    (x+y)%(d*r) = t%(d*r) ∧ e = carry x y (d*r) := by
  rw [carry_digit hd hr] at he
  have H := pack_inj (show digit (x+y) d r < r from Nat.mod_lt _ hr)
    (show digit t d r < r from Nat.mod_lt _ hr) he
  refine ⟨mod_next h H.1, ?_⟩
  have H' := H.2
  cases he' : carry x y (d*r) <;> cases e <;> simp_all

end Raw

namespace Encoding

variable {m : Fin 16 → ℕ} {p : ℕ} [Fact p.Prime]
variable (E : Encoding m p) {t x y : ℕ} {b : Bits}

theorem unique_bits {x' y' : ℕ} {b' : Bits} (hc : E.CoinSum t x y b)
    (hc' : E.CoinSum t x' y' b') (hx : E.coins x = E.coins x')
    (hy : E.coins y = E.coins y') : b = b' := by
  funext i
  have H := hc i
  rw [hx,hy] at H
  exact (filler_bits_unique E.two H (hc' i)).2

theorem incoming_previous (i : Fin 33)
    (h : ∀ k : Fin 33, k.val+1 = i.val → b k = Raw.carry x y (E.place i.val)) :
    incoming b i = Raw.carry x y (E.place i.val) := by
  cases i using Fin.cases with
  | zero => exact (Raw.carry_one _ _).symm
  | succ i => exact h i.castSucc rfl

theorem sum_prefix (hl : E.LowSum t x y b) (hc : E.CoinSum t x y b)
    (j : ℕ) (hj : j ≤ 33) :
    (x+y)%E.place j = t%E.place j ∧
      ∀ k : Fin 33, k.val+1 = j → b k = Raw.carry x y (E.place j) := by
  induction j with
  | zero =>
    refine ⟨?_,fun k h ↦ (by omega)⟩
    simp [place, Nat.mod_one]
  | succ j ih =>
    let i : Fin 33 := ⟨j,hj⟩
    obtain ⟨hm,hi⟩ := ih (by omega)
    have hin := E.incoming_previous (x := x) (y := y) i hi
    have hlo := Raw.split_bit (E.low_lt x i) (E.low_lt y i) (incoming b i) (hl i)
    change E.low x i + E.low y i + (incoming b i).toNat =
      E.low t i + radix m p i * (E.overflow x y b i).toNat at hlo
    rw [hin] at hlo
    have hstep := Raw.sum_step (E.place_pos i) (E.radix_pos i) hm hlo
    have hco := hc i
    rw [coin_val, coin_val, coin_val, hstep.2] at hco
    have H := Raw.sum_step (Nat.mul_pos (E.place_pos i) (E.radix_pos i)) E.f_pos hstep.1 hco
    rw [place_succ]
    refine ⟨H.1,?_⟩
    intro k hk
    have he : k = i := Fin.ext (Nat.succ.inj hk)
    rw [he]
    exact H.2

theorem sum_iff (ht : t < E.q) :
    (x+y)%E.q = t ↔ ∃ b, E.LowSum t x y b ∧ E.CoinSum t x y b := by
  constructor
  · intro h
    exact ⟨E.bits x y,E.lowSum_bits h,E.coinSum_bits h⟩
  · rintro ⟨b,hl,hc⟩
    exact (E.sum_prefix hl hc 33 le_rfl).1.trans (Nat.mod_eq_of_lt ht)

theorem bits_eq (ht : t < E.q) (hl : E.LowSum t x y b) (hc : E.CoinSum t x y b) :
    b = E.bits x y := by
  have he := (E.sum_iff ht).mpr ⟨b,hl,hc⟩
  exact E.unique_bits hc (E.coinSum_bits he) rfl rfl

end Encoding
end Erdos66.Digit
end
end
end F40
section F41


/-! Cyclic totals, free positions, and the two input states of a digit. -/

section

open Finset
namespace Erdos66.Digit

theorem mod_eq_two {q t u : ℕ} (hu : u < 2*q) (ht : t < q) :
    u % q = t ↔ u = t + q ∨ u = t := by
  by_cases h : u < q
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : q ≤ u), Nat.mod_eq_of_lt (show u - q < q by omega)]
    omega

namespace Block

theorem extensionality {A B : Block} (hq : A.q = B.q)
    (hl : A.left = B.left) (hr : A.right = B.right) : A = B := by
  cases A
  cases B
  simp_all

def cyclic (A : Block) (t : ℕ) (h : Bool) := ∑ e, #(A.pairs t h e)

theorem cyclic_eq_card (A : Block) {t : ℕ} (ht : t < A.q) (h : Bool) :
    A.cyclic t h =
    #((A.left ×ˢ A.right).filter (fun p ↦ (p.1 + p.2 + h.toNat) % A.q = t)) := by
  have hp := A.pos
  have H : (A.left ×ˢ A.right).filter (fun p ↦ (p.1 + p.2 + h.toNat) % A.q = t) =
      A.pairs t h true ∪ A.pairs t h false := by
    ext p
    rw [mem_filter, mem_union, mem_pairs, mem_pairs, mem_product]
    by_cases hs : p.1 ∈ A.left ∧ p.2 ∈ A.right
    · have hx := A.left_lt _ hs.1
      have hy := A.right_lt _ hs.2
      have hh := bit_bound h
      rw [mod_eq_two (by omega) ht]
      simp [hs]
    · tauto
  have hd : Disjoint (A.pairs t h true) (A.pairs t h false) := by
    rw [disjoint_left]
    intro p h₁ h₂
    simp [mem_pairs] at h₁ h₂
    omega
  rw [H, card_union_of_disjoint hd, cyclic, Fintype.sum_bool]

/-- No loss of a carry state at zero. For a positive input bit and zero
target, the list at q - 1 is moved into the outgoing-one class. -/
theorem pairs_adjusted (A : Block) (t : ℕ) (h e : Bool) :
    A.pairs t h e =
      if h.toNat > t then
        if e then A.pairs (adjusted A.q t h) false false else ∅
      else A.pairs (adjusted A.q t h) false e := by
  have hq := A.pos
  have hh := bit_bound h
  by_cases hu : h.toNat > t
  · cases e <;> ext p <;> simp [hu, adjusted, mem_pairs] <;> omega
  · ext p
    simp only [if_neg hu, adjusted, mem_pairs, Bool.toNat_false]
    apply and_congr_right
    intro _
    omega

theorem cyclic_adjusted (A : Block) (t : ℕ) (h : Bool) :
    A.cyclic t h = A.cyclic (adjusted A.q t h) false := by
  have hq := A.pos
  have hh := bit_bound h
  unfold cyclic
  rw [Fintype.sum_bool, Fintype.sum_bool, pairs_adjusted A t h true, pairs_adjusted A t h false]
  by_cases hu : h.toNat > t
  · have H : A.pairs (A.q - 1) false true = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨⟨hx, hy⟩, hs⟩ := mem_pairs.mp hp
      have hx' := A.left_lt _ hx
      have hy' := A.right_lt _ hy
      simp at hs
      omega
    simp [hu, adjusted, H]
  · simp only [if_neg hu]

theorem cyclic_join (A B : Block) {t : ℕ} (ht : t < A.q) (s : ℕ) (h : Bool) :
    (A.join B).cyclic (t + A.q*s) h =
      ∑ z : Bool, #(A.pairs t h z) * B.cyclic s z := by
  unfold cyclic
  simp_rw [card_join A B ht, mul_sum]
  rw [sum_comm]

/-- Exactly one opposite digit per supported free-side partner. -/
theorem cyclic_right_free (A : Block) (hR : A.right = range A.q) {t : ℕ}
    (ht : t < A.q) (h : Bool) : A.cyclic t h = #A.left := by
  rw [cyclic_eq_card A ht, hR]
  refine card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
  · intro p hp
    exact (mem_product.mp (mem_filter.mp hp).1).1
  · rintro ⟨x,y⟩ hp ⟨x',z⟩ hp' he
    change x = x' at he
    subst x'
    simp only [mem_filter, mem_product, mem_range] at hp hp'
    have hx := A.left_lt _ hp.1.1
    have hh := bit_bound h
    have h₁ := (mod_eq_two (by omega) ht).mp hp.2
    have h₂ := (mod_eq_two (by omega) ht).mp hp'.2
    exact Prod.ext rfl (by omega)
  · intro x hx
    have hx' := A.left_lt _ hx
    obtain ⟨y, hy, e, he⟩ := free_exists hx' ht h
    refine ⟨(x,y), mem_filter.mpr ⟨mk_mem_product hx (mem_range.mpr hy), ?_⟩, rfl⟩
    exact he ▸ pack_mod ht e.toNat

def swap (A : Block) : Block where
  q := A.q
  pos := A.pos
  left := A.right
  right := A.left
  left_lt := A.right_lt
  right_lt := A.left_lt

theorem card_swap (A : Block) (t : ℕ) (h e : Bool) :
    #(A.swap.pairs t h e) = #(A.pairs t h e) := by
  refine card_bij' (fun p _ ↦ p.swap) (fun p _ ↦ p.swap) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨⟨hx, hy⟩, hs⟩ := mem_pairs.mp hp
    exact mem_pairs.mpr ⟨⟨hy, hx⟩, by rw [Prod.fst_swap, Prod.snd_swap, Nat.add_comm p.2]; exact hs⟩
  · intro p hp
    obtain ⟨⟨hx, hy⟩, hs⟩ := mem_pairs.mp hp
    exact mem_pairs.mpr ⟨⟨hy, hx⟩, by rw [Prod.fst_swap, Prod.snd_swap, Nat.add_comm p.2]; exact hs⟩
  · exact fun _ _ ↦ rfl
  · exact fun _ _ ↦ rfl

theorem cyclic_swap (A : Block) (t : ℕ) (h : Bool) :
    A.swap.cyclic t h = A.cyclic t h :=
  sum_congr rfl fun e _ ↦ A.card_swap t h e

theorem cyclic_left_free (A : Block) (hL : A.left = range A.q) {t : ℕ}
    (ht : t < A.q) (h : Bool) : A.cyclic t h = #A.right := by
  rw [← cyclic_swap]
  exact A.swap.cyclic_right_free hL ht h

end Block
end Erdos66.Digit
end
end F41
section F42


/-! Multiplying the four local bounds of table (*) in §7.
All radices, numbers of free strings, and per-position losses are explicit.
At the top position f is W₀, not W. -/

section

open Finset Real
open scoped Classical

noncomputable section

namespace Erdos66.Remote

variable {I J : Type*}

/-- A merged position can contain many old restricted digits. Each occurs
in exactly one factor of the product. -/
theorem old_charge (S : Finset I) (old : I → Finset J) (x : J → ℝ)
    (hd : Set.PairwiseDisjoint (S : Set I) old) :
    (∏ i ∈ S, ∏ j ∈ old i, x j) = ∏ j ∈ S.biUnion old, x j :=
  (prod_biUnion hd).symm

theorem old_charge_le (S : Finset I) (old : I → Finset J) (x : J → ℝ)
    (hd : Set.PairwiseDisjoint (S : Set I) old) {K : ℝ} {m : ℕ}
    (hK : 1 ≤ K) (hx : ∀ j ∈ S.biUnion old, x j ∈ Set.Icc (0 : ℝ) K)
    (hm : (S.biUnion old).card ≤ m) :
    (∏ i ∈ S, ∏ j ∈ old i, x j) ≤ K ^ m := by
  rw [old_charge S old x hd]
  calc
    _ ≤ ∏ _j ∈ S.biUnion old, K :=
      Finset.prod_le_prod (fun j hj ↦ (hx j hj).1) (fun j hj ↦ (hx j hj).2)
    _ = K ^ (S.biUnion old).card := prod_const _
    _ ≤ _ := pow_le_pow_right₀ hK hm

/-- An elementary two-factor version of the nonempty-subset expansion. -/
theorem two_hash_factors {x y T : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (ht : 1 ≤ T) :
    (1 + x / T) * (1 + y / T) ≤ 2 * (1 + x*y / T) := by
  have ht0 : 0 < T := zero_lt_one.trans_le ht
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hy0 : 0 ≤ y := zero_le_one.trans hy
  have h0 : 0 ≤ 1 - 1 / T := sub_nonneg.mpr ((div_le_one ht0).mpr ht)
  have h : 0 ≤ (1 - 1 / T) + ((x-1)*(y-1))/T + (x*y / T)*(1 - 1/T) :=
    add_nonneg (add_nonneg h0
      (div_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)) ht0.le))
      (mul_nonneg (by positivity) h0)
  exact sub_nonneg.mp (by convert h using 1; ring)

theorem hash_product (S : Finset I) {x : I → ℝ} (hx : ∀ i ∈ S, 1 ≤ x i)
    {T : ℝ} (ht : 1 ≤ T) :
    (∏ i ∈ S, (1 + x i / T)) ≤ 2 ^ S.card * (1 + (∏ i ∈ S, x i) / T) := by
  have ht0 : 0 ≤ T := zero_le_one.trans ht
  induction S using Finset.induction_on with
  | empty => simp [ht0]
  | @insert i S hi ih =>
    have hi' := hx i (mem_insert_self _ _)
    have hs : ∀ j ∈ S, 1 ≤ x j := fun j hj ↦ hx j (mem_insert_of_mem hj)
    have hn : 0 ≤ x i := zero_le_one.trans hi'
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi, pow_succ]
    calc
      _ ≤ (1 + x i / T) * (2 ^ S.card * (1 + (∏ j ∈ S, x j) / T)) :=
        mul_le_mul_of_nonneg_left (ih hs) (by positivity)
      _ = 2 ^ S.card * ((1 + x i / T) * (1 + (∏ j ∈ S, x j) / T)) := by ring
      _ ≤ 2 ^ S.card * (2 * (1 + (x i * ∏ j ∈ S, x j) / T)) :=
        mul_le_mul_of_nonneg_left (two_hash_factors hi' (Finset.one_le_prod hs) ht) (by positivity)
      _ = _ := by ring

theorem product_both_free (S : Finset I) {a k u f : I → ℝ} {B : ℝ}
    (ha : ∀ i ∈ S, 0 ≤ a i)
    (hu : ∀ i ∈ S, 0 ≤ u i) (hf : ∀ i ∈ S, 0 ≤ f i)
    (hb : ∀ i ∈ S, a i ≤ B * k i * √(u i * f i)) :
    (∏ i ∈ S, a i) ≤ B ^ S.card * (∏ i ∈ S, k i) *
      √((∏ i ∈ S, u i) * (∏ i ∈ S, f i)) := by
  refine (Finset.prod_le_prod ha hb).trans_eq ?_
  rw [prod_mul_distrib, prod_mul_distrib, prod_const,
    ← Real.sqrt_prod S (fun i hi ↦ mul_nonneg (hu i hi) (hf i hi)), prod_mul_distrib]

theorem product_old_fixed (S : Finset I) {a k f : I → ℝ} {B : ℝ}
    (ha : ∀ i ∈ S, 0 ≤ a i) (hf : ∀ i ∈ S, 0 ≤ f i)
    (hb : ∀ i ∈ S, a i ≤ B * k i * √(f i)) :
    (∏ i ∈ S, a i) ≤ B ^ S.card * (∏ i ∈ S, k i) * √(∏ i ∈ S, f i) := by
  refine (Finset.prod_le_prod ha hb).trans_eq ?_
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, Real.sqrt_prod S hf]

theorem product_new_fixed (S : Finset I) {a k u : I → ℝ} {P T : ℝ}
    (ha : ∀ i ∈ S, 0 ≤ a i) (hk : ∀ i ∈ S, 0 ≤ k i) (hu : ∀ i ∈ S, 1 ≤ u i)
    (hp : 0 ≤ P) (ht : 1 ≤ T)
    (hb : ∀ i ∈ S, a i ≤ P * k i * (1 + √(u i) / T)) :
    (∏ i ∈ S, a i) ≤ (2*P) ^ S.card * (∏ i ∈ S, k i) * (1 + √(∏ i ∈ S, u i) / T) := by
  refine (Finset.prod_le_prod ha hb).trans ?_
  rw [prod_mul_distrib, prod_mul_distrib, prod_const]
  have h := hash_product S (x := fun i ↦ √(u i))
    (fun i hi ↦ Real.one_le_sqrt.mpr (hu i hi)) ht
  rw [← Real.sqrt_prod S (fun i hi ↦ zero_le_one.trans (hu i hi))] at h
  refine (mul_le_mul_of_nonneg_left h
    (mul_nonneg (pow_nonneg hp _) (prod_nonneg hk))).trans_eq ?_
  rw [mul_pow]
  ring

theorem product_both_fixed (S : Finset I) {a k : I → ℝ} {P : ℝ}
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ i ∈ S, a i ≤ P * k i) :
    (∏ i ∈ S, a i) ≤ P ^ S.card * ∏ i ∈ S, k i := by
  refine (Finset.prod_le_prod ha hb).trans_eq ?_
  rw [prod_mul_distrib, prod_const]

/-- The four bounds of table (*), with U and VW₀/W expressed by the products
of the older free-string counts and of the later free radices. -/
theorem product_table (S : Finset I) {a b c e k u f : I → ℝ} {B P T U V W W₀ : ℝ}
    (hk : ∀ i ∈ S, 0 ≤ k i) (hu : ∀ i ∈ S, 1 ≤ u i) (hf : ∀ i ∈ S, 0 ≤ f i)
    (hp : 0 ≤ P) (ht : 1 ≤ T)
    (hU : (∏ i ∈ S, u i) = U) (hF : (∏ i ∈ S, f i) = V * W₀ / W)
    (ha : ∀ i ∈ S, a i ∈ Set.Icc (0 : ℝ) (B * k i * √(u i * f i)))
    (hb : ∀ i ∈ S, b i ∈ Set.Icc (0 : ℝ) (B * k i * √(f i)))
    (hc : ∀ i ∈ S, c i ∈ Set.Icc (0 : ℝ) (P * k i * (1 + √(u i) / T)))
    (he : ∀ i ∈ S, e i ∈ Set.Icc (0 : ℝ) (P * k i)) :
    (∏ i ∈ S, a i) ≤ B ^ S.card * (∏ i ∈ S, k i) * √(U * V * W₀ / W) ∧
    (∏ i ∈ S, b i) ≤ B ^ S.card * (∏ i ∈ S, k i) * √(V * W₀ / W) ∧
    (∏ i ∈ S, c i) ≤ (2*P) ^ S.card * (∏ i ∈ S, k i) * (1 + √U / T) ∧
    (∏ i ∈ S, e i) ≤ P ^ S.card * ∏ i ∈ S, k i := by
  have h₁ := product_both_free S (fun i hi ↦ (ha i hi).1)
    (fun i hi ↦ zero_le_one.trans (hu i hi)) hf (fun i hi ↦ (ha i hi).2)
  have h₂ := product_old_fixed S (fun i hi ↦ (hb i hi).1) hf (fun i hi ↦ (hb i hi).2)
  have h₃ := product_new_fixed S (fun i hi ↦ (hc i hi).1) hk hu hp ht (fun i hi ↦ (hc i hi).2)
  rw [hU, hF, ← mul_div_assoc, ← mul_assoc U] at h₁
  rw [hF] at h₂
  rw [hU] at h₃
  exact ⟨h₁, h₂, h₃, product_both_fixed S (fun i hi ↦ (he i hi).1) (fun i hi ↦ (he i hi).2)⟩

end Erdos66.Remote
end
end
end F42
section F43


/-! Cyclic upper bounds survive fixing old free bits, incoming carries,
and concatenation of arbitrarily many digit positions. -/

section

open Finset
open scoped Classical

noncomputable section

namespace Erdos66.Remote

open Digit

def cyclicPairs (q : ℕ) (X Y : Finset ℕ) (v : ℕ) : Finset (ℕ × ℕ) :=
  (X ×ˢ Y).filter fun a ↦ (a.1 + a.2) % q = v

def CyclicBound (q : ℕ) (X Y : Finset ℕ) (b : ℝ) : Prop :=
  ∀ v < q, ((cyclicPairs q X Y v).card : ℝ) ≤ b

variable {q : ℕ} {X Y X' Y' : Finset ℕ} {b c : ℝ}

theorem mem_cyclicPairs {a : ℕ × ℕ} {v : ℕ} :
    a ∈ cyclicPairs q X Y v ↔ (a.1 ∈ X ∧ a.2 ∈ Y) ∧ (a.1 + a.2) % q = v := by
  rw [cyclicPairs, mem_filter, mem_product]

theorem CyclicBound.weaken (h : CyclicBound q X Y b) (hle : b ≤ c) : CyclicBound q X Y c :=
  fun v hv ↦ (h v hv).trans hle

theorem CyclicBound.subsets (h : CyclicBound q X Y b) (hx : X' ⊆ X) (hy : Y' ⊆ Y) :
    CyclicBound q X' Y' b := by
  intro v hv
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h v hv)
  exact filter_subset_filter _ (product_subset_product hx hy)

theorem CyclicBound.swap (h : CyclicBound q X Y b) : CyclicBound q Y X b := by
  intro v hv
  refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn Prod.swap ?_ ?_)) (h v hv)
  · intro a ha
    obtain ⟨⟨ha₁, ha₂⟩, hs⟩ := mem_cyclicPairs.mp ha
    refine mem_cyclicPairs.mpr ⟨⟨ha₂, ha₁⟩, ?_⟩
    rw [Prod.fst_swap, Prod.snd_swap, Nat.add_comm a.2]
    exact hs
  · exact fun _ _ _ _ h' ↦ Prod.swap_injective h'

theorem cyclicBound_left (X : Finset ℕ) (hy : ∀ y ∈ Y, y < q) :
    CyclicBound q X Y (X.card : ℝ) := by
  intro v _
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn Prod.fst (fun _ he ↦ (mem_cyclicPairs.mp he).1.1) ?_
  rintro ⟨x,y⟩ he ⟨x',y'⟩ he' hxx
  change x = x' at hxx
  subst x'
  obtain ⟨⟨_, hy₁⟩, heq⟩ := mem_cyclicPairs.mp he
  obtain ⟨⟨_, hy₂⟩, heq'⟩ := mem_cyclicPairs.mp he'
  have hc : x + y ≡ x + y' [MOD q] := heq.trans heq'.symm
  exact Prod.ext rfl ((Nat.ModEq.add_left_cancel' x hc).eq_of_lt_of_lt (hy y hy₁) (hy y' hy₂))

theorem cyclicBound_right (Y : Finset ℕ) (hx : ∀ x ∈ X, x < q) :
    CyclicBound q X Y (Y.card : ℝ) :=
  (cyclicBound_left Y hx).swap

/-- Changing every old free bit adds the same shift to its zero-free projection.
For a nonempty fiber one witness identifies the shifted target. -/
theorem CyclicBound.translate (h : CyclicBound q X Y b) (d : ℕ)
    (hx : X' ⊆ X.image (· + d)) : CyclicBound q X' Y b := by
  intro v hv
  by_cases hn : (cyclicPairs q X' Y v).Nonempty
  · obtain ⟨⟨z,w⟩, hz⟩ := hn
    obtain ⟨⟨hz', _⟩, he⟩ := mem_cyclicPairs.mp hz
    obtain ⟨a, _, ha⟩ := mem_image.mp (hx hz')
    change a + d = z at ha
    change (z+w) % q = v at he
    subst z
    let t := (a+w) % q
    have ht : t < q := Nat.mod_lt _ (Nat.zero_lt_of_lt hv)
    let shift := fun p : ℕ × ℕ ↦ (p.1 + d, p.2)
    have hs : cyclicPairs q X' Y v ⊆ (cyclicPairs q X Y t).image shift := by
      rintro ⟨x,y⟩ hxy
      obtain ⟨⟨hx', hy⟩, he'⟩ := mem_cyclicPairs.mp hxy
      obtain ⟨u, hu, hu'⟩ := mem_image.mp (hx hx')
      change u + d = x at hu'
      change (x+y) % q = v at he'
      subst x
      have heq : u + y + d ≡ a + w + d [MOD q] := by
        rw [Nat.add_right_comm u, Nat.add_right_comm a]
        exact he'.trans he.symm
      exact mem_image.mpr ⟨(u,y), mem_cyclicPairs.mpr
        ⟨⟨hu, hy⟩, Nat.ModEq.add_right_cancel' d heq⟩, rfl⟩
    exact (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)).trans (h t ht)
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero]
    exact (Nat.cast_nonneg _).trans (h v hv)

theorem cyclicPairs_eq_block (A : Block) {v : ℕ} (hv : v < A.q) :
    (cyclicPairs A.q A.left A.right v).card = A.cyclic v false := by
  rw [A.cyclic_eq_card hv]
  simp [cyclicPairs]

theorem cyclicBound_with_carry (A : Block) (h : CyclicBound A.q A.left A.right b)
    {v : ℕ} (hv : v < A.q) (z : Bool) : (A.cyclic v z : ℝ) ≤ b := by
  rw [A.cyclic_adjusted, ← cyclicPairs_eq_block A (adjusted_lt hv z)]
  exact h _ (adjusted_lt hv z)

theorem joined_bound (A D : Block)
    (ha : CyclicBound A.q A.left A.right b)
    (hd : CyclicBound D.q D.left D.right c) :
    CyclicBound (A.join D).q (A.join D).left (A.join D).right (b*c) := by
  intro v hv
  have ht := Nat.mod_lt v A.pos
  have hu : v / A.q < D.q := (Nat.div_lt_iff_lt_mul A.pos).mpr
    (by rw [Nat.mul_comm]; exact hv)
  have hc : 0 ≤ c := (Nat.cast_nonneg _).trans (hd _ hu)
  rw [cyclicPairs_eq_block _ hv, ← Nat.mod_add_div v A.q, Block.cyclic_join A D ht,
    Nat.cast_sum]
  calc
    _ ≤ ∑ z : Bool, ((A.pairs (v%A.q) false z).card : ℝ) * c := by
      refine sum_le_sum fun z _ ↦ ?_
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (cyclicBound_with_carry D hd hu z) (Nat.cast_nonneg _)
    _ = (A.cyclic (v%A.q) false : ℝ) * c := by rw [← sum_mul, Block.cyclic, Nat.cast_sum]
    _ ≤ b*c := mul_le_mul_of_nonneg_right (cyclicBound_with_carry A ha ht false) hc

/-- Place 0 is the least significant position. -/
def concatenate (A : ℕ → Block) : ℕ → Block
  | 0 => ⟨1, by decide, {0}, {0}, by simp, by simp⟩
  | n+1 => (concatenate A n).join (A n)

theorem concatenate_bound (A : ℕ → Block) (n : ℕ) {B : ℕ → ℝ}
    (h : ∀ i < n, CyclicBound (A i).q (A i).left (A i).right (B i)) :
    CyclicBound (concatenate A n).q (concatenate A n).left (concatenate A n).right
      (∏ i ∈ range n, B i) := by
  induction n with
  | zero =>
    simp only [concatenate, range_zero, prod_empty]
    exact (cyclicBound_left {0} (Y := {0}) (q := 1) (by simp)).weaken (by simp)
  | succ n ih =>
    rw [concatenate, prod_range_succ]
    exact joined_bound _ _ (ih (fun i hi ↦ h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

def sumPairs (X Y : Finset ℕ) (v : ℕ) : Finset (ℕ × ℕ) :=
  (X ×ˢ Y).filter fun a ↦ a.1 + a.2 = v

theorem CyclicBound.ordinary (h : CyclicBound q X Y b) (hq : 0 < q) (v : ℕ) :
    ((sumPairs X Y v).card : ℝ) ≤ b := by
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h _ (Nat.mod_lt v hq))
  intro a ha
  obtain ⟨hs, he⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨hs, congrArg (· % q) he⟩

theorem concatenated_pairs (A : ℕ → Block) (n v : ℕ) {B : ℕ → ℝ}
    (h : ∀ i < n, CyclicBound (A i).q (A i).left (A i).right (B i)) :
    ((sumPairs (concatenate A n).left (concatenate A n).right v).card : ℝ) ≤
      ∏ i ∈ range n, B i :=
  (concatenate_bound A n h).ordinary (concatenate A n).pos v

end Erdos66.Remote
end
end
end F43
section F44


/-! Section 4.2. Ordered cyclic pairs at the actual cutoff, including a partial copy. -/

section

namespace Erdos66.Digit.Encoding

open Remote

variable {m : Fin 16 → ℕ} {p : ℕ} [Fact p.Prime]

noncomputable def outer_pairs (E : Encoding m p) (Q n : ℕ) : Finset (ℕ × ℕ) :=
  cyclicPairs Q (E.D Q) (E.D Q) n

theorem mem_outer_pairs {E : Encoding m p} {Q n : ℕ} {x : ℕ × ℕ} :
    x ∈ E.outer_pairs Q n ↔ (x.1 ∈ E.D Q ∧ x.2 ∈ E.D Q) ∧ (x.1 + x.2) % Q = n :=
  mem_cyclicPairs

end Erdos66.Digit.Encoding
end
end F44
section F45


/-! Fixing a carry path turns all low-part equations into a single
vector sum plus an index congruence. No independence among translated
planes is assumed. -/

section
open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit
open Remote Plane

namespace Raw

def even (i : Fin 16) : Fin 32 := ⟨2*i.val, by omega⟩
def odd (i : Fin 16) : Fin 32 := ⟨2*i.val+1, by omega⟩
def half (j : Fin 32) : Fin 16 := ⟨j.val/2, by omega⟩

def pick {F : Type*} (x : Planes F) (i : Fin 32) :=
  if i.val%2 = 0 then (x (half i)).1 else (x (half i)).2

def group {F : Type*} (x : Fin 32 → F) : Planes F :=
  fun i ↦ (x (even i),x (odd i))

theorem even_or_odd (j : Fin 32) : ∃ i, j = even i ∨ j = odd i := by
  refine ⟨half j,?_⟩
  simp only [Fin.ext_iff, half, even, odd]
  omega

theorem pick_even {F : Type*} (x : Planes F) (i : Fin 16) : pick x (even i) = (x i).1 := by
  have h : half (even i) = i := Fin.ext (by simp [half, even])
  rw [pick, h, if_pos (by simp [even])]

theorem pick_odd {F : Type*} (x : Planes F) (i : Fin 16) : pick x (odd i) = (x i).2 := by
  have h : half (odd i) = i := Fin.ext (by unfold half odd; simp; omega)
  rw [pick, h, if_neg (by unfold odd; simp)]

theorem pick_group {F : Type*} (x : Fin 32 → F) (j : Fin 32) : pick (group x) j = x j := by
  obtain ⟨i,rfl | rfl⟩ := even_or_odd j
  · rw [pick_even]; rfl
  · rw [pick_odd]; rfl

theorem planes_ext {F : Type*} {x y : Planes F} (h : ∀ i, pick x i = pick y i) : x = y := by
  funext i
  exact Prod.ext (by simpa only [pick_even] using h (even i))
    (by simpa only [pick_odd] using h (odd i))

theorem pick_add {F : Type*} [Add F] (x y : Planes F) (i : Fin 32) :
    pick (x+y) i = pick x i + pick y i := by
  unfold pick
  split <;> rfl

theorem pick_proj (p M f x : ℕ) (j : Fin 32) :
    pick (proj p M f x) j = value p M f x j.val := by
  obtain ⟨i,rfl | rfl⟩ := even_or_odd j
  · rw [pick_even]; rfl
  · rw [pick_odd]; rfl

end Raw

namespace Encoding
variable {m : Fin 16 → ℕ} {p : ℕ} [Fact p.Prime]
variable (E : Encoding m p)

def lowWord (w : ChartWord m (ZMod p)) : Fin 33 → ℕ :=
  Fin.cases (idxCode m w.1).val (fun j ↦ (Raw.pick (E.U.symm w.2) j).val)

theorem lowWord_read (x : ℕ) (i : Fin 33) : E.lowWord (E.read x) i = E.low x i := by
  cases i using Fin.cases with
  | zero =>
    rw [low_zero]
    exact E.idx_val x
  | succ i =>
    change (Raw.pick (E.U.symm (E.U (Raw.proj p E.M E.f x))) i).val = _
    rw [LinearEquiv.symm_apply_apply, Raw.pick_proj, Raw.value, ZMod.val_natCast]
    rfl

theorem pick_read (x : ℕ) (j : Fin 32) :
    Raw.pick (Raw.proj p E.M E.f x) j = (E.low x j.succ : ZMod p) := by
  rw [Raw.pick_proj]
  exact (ZMod.natCast_mod _ _).symm

def rawTarget (t : ℕ) (b : Bits) : Planes (ZMod p) :=
  Raw.group (fun j ↦ Raw.pick (Raw.proj p E.M E.f t) j - (b j.castSucc).toNat)

def target (t : ℕ) (b : Bits) := E.U (E.rawTarget t b)

theorem low_coord (x y t : ℕ) (b : Bits) (j : Fin 32) :
    Raw.pick (Raw.proj p E.M E.f x + Raw.proj p E.M E.f y) j =
      Raw.pick (E.rawTarget t b) j ↔
    (E.low x j.succ + E.low y j.succ + (incoming b j.succ).toNat) %
      radix m p j.succ = E.low t j.succ := by
  rw [Raw.pick_add, rawTarget, Raw.pick_group, pick_read, pick_read, pick_read,
    eq_sub_iff_add_eq, ← Nat.cast_add, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff']
  have hlo : E.low t j.succ < p := E.low_lt t j.succ
  rw [Nat.mod_eq_of_lt hlo]
  rfl

theorem low_iff (t x y : ℕ) (b : Bits) :
    E.LowSum t x y b ↔
    (E.read x).2 + (E.read y).2 = E.target t b ∧
      ((idxCode m (E.read x).1).val + (idxCode m (E.read y).1).val) % I m = t % I m := by
  change _ ↔ E.U (Raw.proj p E.M E.f x) + E.U (Raw.proj p E.M E.f y) = E.U (E.rawTarget t b) ∧
    ((idxCode m (E.idx x)).val + (idxCode m (E.idx y)).val) % I m = t % I m
  rw [← map_add, E.U.injective.eq_iff, E.idx_val, E.idx_val]
  have hzero :
      (E.low x 0 + E.low y 0 + (incoming b 0).toNat) % radix m p 0 = E.low t 0 ↔
        (x%I m + y%I m) % I m = t % I m := by
    rw [low_zero, low_zero, low_zero]
    simp [incoming, radix]
  constructor
  · intro h
    exact ⟨Raw.planes_ext fun j ↦ (E.low_coord x y t b j).mpr (h j.succ), hzero.mp (h 0)⟩
  · rintro ⟨hc,hz⟩ i
    cases i using Fin.cases with
    | zero => exact hzero.mpr hz
    | succ j => exact (E.low_coord x y t b j).mp (congrArg (fun x ↦ Raw.pick x j) hc)

def branches (t : ℕ) (b : Bits) := wordPairs E.A E.shifts (t % I m) (E.target t b)

def reads (x : ℕ × ℕ) : WordPair m (ZMod p) := (E.read x.1,E.read x.2)

theorem mem_branches (t x y : ℕ) (b : Bits) :
    E.reads (x,y) ∈ E.branches t b ↔
      word E.A E.shifts (E.read x) ∧ word E.A E.shifts (E.read y) ∧ E.LowSum t x y b := by
  rw [branches, mem_wordPairs, low_iff]
  rfl

theorem reads_mem {t : ℕ} {x : ℕ × ℕ} (hx : x ∈ E.outer_pairs E.q t) :
    E.reads x ∈ E.branches t (E.bits x.1 x.2) := by
  obtain ⟨⟨hx,hy⟩,he⟩ := mem_outer_pairs.mp hx
  exact (E.mem_branches _ _ _ _).mpr
    ⟨(E.mem_D.mp hx).2, (E.mem_D.mp hy).2, E.lowSum_bits he⟩

end Encoding
end Erdos66.Digit
end
end
end F45
section F46


/-! A bijection at each leaf of the prefix tree. The buffer is counted
as the first slot. Its overflow comes from the index sum. -/

section
open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit
open Plane Remote

def fillSlot (f j : ℕ) (d e : Bool) :=
  (univ : Finset (Fin f × Fin f)).filter (fun a ↦ a.1.val + a.2.val + d.toNat = j+f*e.toNat)

theorem fillSlot_card (f j : ℕ) (d e : Bool) : #(fillSlot f j d e) = fillers f j d e := by
  unfold fillers
  refine card_bij' (fun a _ ↦ (a.1.val,a.2.val))
    (fun b h ↦ (⟨b.1,mem_range.mp (mem_product.mp (mem_filter.mp h).1).1⟩,
      ⟨b.2,mem_range.mp (mem_product.mp (mem_filter.mp h).1).2⟩)) ?_ ?_ ?_ ?_
  · intro a ha
    exact mem_filter.mpr ⟨mk_mem_product (mem_range.mpr a.1.isLt) (mem_range.mpr a.2.isLt),
      (mem_filter.mp ha).2⟩
  · intro b hb
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2⟩
  · exact fun _ _ ↦ rfl
  · exact fun _ _ ↦ rfl

namespace Encoding

variable {m : Fin 16 → ℕ} {p : ℕ} [Fact p.Prime] (E : Encoding m p)

abbrev Slots (f : ℕ) := Fin 33 → Fin f × Fin f

def delta (b : Bits) (w : WordPair m (ZMod p)) (i : Fin 33) :=
  Raw.bit (E.lowWord w.1 i) (E.lowWord w.2 i) (radix m p i) (incoming b i)

def completions (t : ℕ) (b : Bits) (w : WordPair m (ZMod p)) : Finset (Slots E.f) :=
  Fintype.piFinset (fun i ↦ fillSlot E.f (E.coins t i).val (E.delta b w i) (b i))

theorem card_completions (t : ℕ) (b : Bits) (w : WordPair m (ZMod p)) :
    #(E.completions t b w) =
      ∏ i, fillers E.f (E.coins t i).val (E.delta b w i) (b i) := by
  simp only [completions, Fintype.card_piFinset, fillSlot_card]

def slots (x : ℕ × ℕ) : Slots E.f := fun i ↦ (E.coins x.1 i,E.coins x.2 i)

def writes (w : WordPair m (ZMod p)) (s : Slots E.f) :=
  (E.write w.1 (fun i ↦ (s i).1), E.write w.2 (fun i ↦ (s i).2))

theorem reads_writes (w : WordPair m (ZMod p)) (s : Slots E.f) :
    E.reads (E.writes w s) = w :=
  Prod.ext (E.read_write _ _) (E.read_write _ _)

theorem slots_writes (w : WordPair m (ZMod p)) (s : Slots E.f) :
    E.slots (E.writes w s) = s := by
  funext i
  simp [slots, writes]

theorem writes_reads {x : ℕ × ℕ} {t : ℕ} (hx : x ∈ E.outer_pairs E.q t) :
    E.writes (E.reads x) (E.slots x) = x := by
  obtain ⟨⟨hx,hy⟩,_⟩ := mem_outer_pairs.mp hx
  exact Prod.ext (E.write_read (E.mem_D.mp hx).1) (E.write_read (E.mem_D.mp hy).1)

theorem mem_completions (t : ℕ) (b : Bits) (x : ℕ × ℕ) :
    E.slots x ∈ E.completions t b (E.reads x) ↔ E.CoinSum t x.1 x.2 b := by
  rw [completions, Fintype.mem_piFinset]
  simp only [slots, fillSlot, mem_filter, mem_univ, true_and, delta, reads, lowWord_read]
  rfl

theorem writes_complete {t : ℕ} (ht : t < E.q) {b : Bits} {w : WordPair m (ZMod p)}
    (hw : w ∈ E.branches t b) {s : Slots E.f} (hs : s ∈ E.completions t b w) :
    E.writes w s ∈ E.outer_pairs E.q t ∧
      E.bits (E.writes w s).1 (E.writes w s).2 = b := by
  let x := E.writes w s
  have he : E.reads x = w := E.reads_writes w s
  have he' : E.slots x = s := E.slots_writes w s
  have hC := (E.mem_completions t b x).mp (by rw [he, he']; exact hs)
  have hB : E.reads x ∈ E.branches t b := by rw [he]; exact hw
  obtain ⟨hx,hy,hl⟩ := (E.mem_branches t x.1 x.2 b).mp hB
  exact ⟨mem_outer_pairs.mpr ⟨⟨(E.mem_D).mpr ⟨E.write_lt _ _,hx⟩,
    (E.mem_D).mpr ⟨E.write_lt _ _,hy⟩⟩, (E.sum_iff ht).mpr ⟨b,hl,hC⟩⟩,
    (E.bits_eq ht hl hC).symm⟩

def path (x : ℕ × ℕ) := E.bits x.1 x.2

def restrict (t : ℕ) (S : Bits → Finset (WordPair m (ZMod p))) :=
  (E.outer_pairs E.q t).filter (fun x ↦ E.reads x ∈ S (E.path x))

theorem restricted_fiber {t : ℕ} (ht : t < E.q) {S : Bits → Finset (WordPair m (ZMod p))}
    (hS : ∀ b, S b ⊆ E.branches t b) (b : Bits) {w : WordPair m (ZMod p)} (hw : w ∈ S b) :
    #(((E.restrict t S).filter (fun x ↦ E.path x = b)).filter (fun x ↦ E.reads x = w)) =
      #(E.completions t b w) := by
  refine card_bij' (fun x _ ↦ E.slots x) (fun s _ ↦ E.writes w s) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨hx,hb⟩ := mem_filter.mp hx
    rw [← he, ← hb]
    exact (E.mem_completions _ _ _).mpr
      (E.coinSum_bits (mem_outer_pairs.mp (mem_filter.mp hx).1).2)
  · intro s hs
    obtain ⟨hx,hb⟩ := E.writes_complete ht (hS b hw) hs
    have he := E.reads_writes w s
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hx,?_⟩,hb⟩,he⟩
    rw [he,path,hb]
    exact hw
  · intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    rw [← he]
    exact E.writes_reads (mem_filter.mp (mem_filter.mp hx).1).1
  · exact fun _ _ ↦ E.slots_writes _ _

theorem univ_fibers {α β : Type*} [Fintype β] [DecidableEq β] (s : Finset α) (f : α → β) :
    #s = ∑ b, #(s.filter (fun x ↦ f x = b)) :=
  card_eq_sum_card_fiberwise (s := s) (f := f) (t := univ) fun x _ ↦ mem_univ (f x)

theorem restrict_card {t : ℕ} (ht : t < E.q) {S : Bits → Finset (WordPair m (ZMod p))}
    (hS : ∀ b, S b ⊆ E.branches t b) :
    #(E.restrict t S) =
      ∑ b, ∑ w ∈ S b, ∏ i, fillers E.f (E.coins t i).val (E.delta b w i) (b i) := by
  rw [univ_fibers (E.restrict t S) E.path]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [card_eq_sum_card_fiberwise (f := E.reads) (t := S b)]
  · refine sum_congr rfl fun w hw ↦ ?_
    rw [E.restricted_fiber ht hS b hw, E.card_completions]
  · intro x hx
    obtain ⟨hx,hb⟩ := mem_filter.mp hx
    rw [← hb]
    exact (mem_filter.mp hx).2

end Encoding
end Erdos66.Digit
end
end
end F46
section F47


/-!
Section 4.2. A prescribed packed index sum fixes the second index word.
With the lower digits fixed, the carry into the next position is fixed as
well. This follows by reduction modulo the product through that position.
-/

section

namespace Erdos66.Plane.WordTree

open Finset

variable {m : Fin 16 → ℕ} {t n : ℕ}

def place (m : Fin 16 → ℕ) (i : Fin 16) : ℕ := ∏ j ∈ Iio i, m j

theorem idx_val (x : Idx m) :
    (idxCode m x).val = ∑ i, place m i * (x i).val := by
  rw [idxCode, finPiFinEquiv_apply]
  apply sum_congr rfl
  intro i _
  rw [mul_comm]
  congr 1
  unfold place
  apply prod_bij (fun j _ ↦ Fin.castLE i.isLt.le j)
  · exact fun j _ ↦ mem_Iio.mpr j.isLt
  · exact fun _ _ _ _ he ↦ Fin.ext (congrArg (fun j : Fin 16 ↦ j.val) he)
  · intro j hj
    exact ⟨⟨j.val, (show j < i from mem_Iio.mp hj)⟩, mem_univ _, rfl⟩
  · exact fun _ _ ↦ rfl

theorem place_next (m : Fin 16 → ℕ) (i : Fin 16) :
    place m i * m i = ∏ j ∈ Iic i, m j := by
  rw [mul_comm, ← Iio_insert, prod_insert (by simp)]
  rfl

theorem place_pos (x : Idx m) (i : Fin 16) : 0 < place m i :=
  Finset.prod_pos (fun j _ ↦ Nat.zero_lt_of_lt (x j).isLt)

theorem cut (i : Fin 16) (x y : Idx m) :
    (idxCode m x).val + (idxCode m y).val ≡
      place m i * ((x i).val + (y i).val) +
        ∑ j ∈ Iio i, place m j * ((x j).val + (y j).val) [MOD place m i * m i] := by
  let f := fun j ↦ place m j * ((x j).val + (y j).val)
  have he : (idxCode m x).val + (idxCode m y).val = ∑ j, f j := by
    rw [idx_val, idx_val, ← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ (mul_add _ _ _).symm
  have hdiv : place m i * m i ∣ ∑ j ∈ univ \ Iic i, f j := by
    apply dvd_sum
    intro j hj
    have hij := lt_of_not_ge (fun h ↦ (mem_sdiff.mp hj).2 (mem_Iic.mpr h))
    apply dvd_mul_of_dvd_left
    rw [place_next]
    exact prod_dvd_prod_of_subset _ _ m
      (fun b hb ↦ mem_Iio.mpr ((mem_Iic.mp hb).trans_lt hij))
  rw [he, ← sum_sdiff (Iic i).subset_univ]
  have h := (Nat.modEq_zero_iff_dvd.mpr hdiv).add_right (∑ j ∈ Iic i, f j)
  rw [zero_add] at h
  refine h.trans ?_
  rw [← Iio_insert, sum_insert (by simp)]

theorem step {i : Fin 16} {x y a b : Idx m}
    (hs : (idxCode m x).val + (idxCode m y).val ≡
      (idxCode m a).val + (idxCode m b).val [MOD ∏ j, m j])
    (hx : ∀ j : Fin 16, j < i → x j = a j)
    (hy : ∀ j : Fin 16, j < i → y j = b j) :
    (x i).val + (y i).val ≡ (a i).val + (b i).val [MOD m i] := by
  have hd : place m i * m i ∣ ∏ j, m j := by
    rw [place_next]
    exact prod_dvd_prod_of_subset _ _ _ (subset_univ _)
  have h := (cut i x y).symm.trans ((hs.of_dvd hd).trans (cut i a b))
  apply Nat.ModEq.mul_left_cancel' (place_pos x i).ne'
  refine Nat.ModEq.add_right_cancel ?_ h
  apply congrArg (fun b ↦ b % (place m i * m i))
  apply sum_congr rfl
  intro j hj
  rw [hx j (mem_Iio.mp hj), hy j (mem_Iio.mp hj)]

def complement (t : ℕ) (x : Idx m) : Idx m :=
  let z := idxCode m x
  let I := ∏ i, m i
  (idxCode m).symm ⟨(t + I - z.val) % I, Nat.mod_lt _ (Nat.zero_lt_of_lt z.isLt)⟩

theorem complement_sum (ht : t < ∏ i, m i) (x : Idx m) :
    ((idxCode m x).val + (idxCode m (complement t x)).val) % (∏ i, m i) = t := by
  unfold complement
  simp only [Equiv.apply_symm_apply]
  have hx := (idxCode m x).isLt
  rw [Nat.add_mod_mod, Nat.add_sub_cancel' (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt ht]

theorem fin_eq {m : ℕ} {a b : Fin m} (h : a.val ≡ b.val [MOD m]) : a = b := by
  unfold Nat.ModEq at h
  rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h
  exact Fin.ext h

theorem complement_unique (ht : t < ∏ i, m i) {x y : Idx m}
    (he : ((idxCode m x).val + (idxCode m y).val) % (∏ i, m i) = t) :
    y = complement t x := by
  apply (idxCode m).injective
  apply fin_eq
  exact Nat.ModEq.add_left_cancel' (idxCode m x).val (he.trans (complement_sum ht x).symm)

theorem complement_congr (ht : t < ∏ i, m i) (x y : Idx m) :
    (idxCode m x).val + (idxCode m (complement t x)).val ≡
      (idxCode m y).val + (idxCode m (complement t y)).val [MOD ∏ i, m i] :=
  (complement_sum ht x).trans (complement_sum ht y).symm

theorem complement_prefix (ht : t < ∏ i, m i) {x y : Idx m}
    (hx : ∀ j : Fin 16, j.val < n → x j = y j) :
    ∀ j : Fin 16, j.val < n → complement t x j = complement t y j := by
  induction n with
  | zero => exact fun _ h ↦ (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    have h := ih (fun j hj ↦ hx j (by omega))
    intro i hi
    have he := step (i := i) (complement_congr ht x y)
      (fun j hj ↦ hx j (by omega)) (fun j hj ↦ h j (by omega))
    rw [hx i hi] at he
    exact fin_eq (Nat.ModEq.add_left_cancel' _ he)

theorem next_residue (ht : t < ∏ i, m i) {x y : Idx m} {i : Fin 16}
    (hx : ∀ j : Fin 16, j.val < i.val → x j = y j) :
    ((x i).val + (complement t x i).val) % m i =
      ((y i).val + (complement t y i).val) % m i :=
  step (complement_congr ht x y) hx (complement_prefix ht hx)

end Erdos66.Plane.WordTree
end
end F47
section F48


/-!
Section 4.2. A word pair over a fixed target is parametrized by its first
word. The other word and every local sum target respect prefixes.
-/

section

namespace Erdos66.Plane.WordTree

open Remote Finset

variable {m : Fin 16 → ℕ} {F : Type*} {f : Shifts F} {n t : ℕ}
    {N : Planes F} {x y : ChartWord m F} {i : Fin 16}

def Same (n : ℕ) (x y : ChartWord m F) : Prop :=
  ∀ j : Fin 16, j.val < n → x.1 j = y.1 j ∧ x.2 j = y.2 j

theorem Same.mono {a : ℕ} (h : Same n x y) (ha : a ≤ n) : Same a x y :=
  fun j hj ↦ h j (hj.trans_le ha)

theorem Same.symm (h : Same n x y) : Same n y x :=
  fun j hj ↦ ⟨(h j hj).1.symm, (h j hj).2.symm⟩

theorem Same.trans {z : ChartWord m F} (h : Same n x y) (g : Same n y z) : Same n x z :=
  fun j hj ↦ ⟨(h j hj).1.trans (g j hj).1, (h j hj).2.trans (g j hj).2⟩

theorem Same.ext (h : Same 16 x y) : x = y :=
  Prod.ext (funext fun j ↦ (h j j.isLt).1) (funext fun j ↦ (h j j.isLt).2)

theorem Same.shift (hf : PrefixShift f) (h : Same i.val x y) : f i x.2 = f i y.2 :=
  hf i _ _ (fun j hj ↦ (h j hj).2)

variable [Field F]

def mate (t : ℕ) (N : Planes F) (x : ChartWord m F) : ChartWord m F :=
  (complement t x.1, N - x.2)

def pair (t : ℕ) (N : Planes F) (x : ChartWord m F) : WordPair m F := (x, mate t N x)

theorem pair_inj (m : Fin 16 → ℕ) (t : ℕ) (N : Planes F) :
    Function.Injective (pair (m := m) t N) := fun _ _ h ↦ congrArg Prod.fst h

theorem Same.mate_eq (ht : t < ∏ j, m j) (h : Same n x y) (N : Planes F) :
    Same n (mate t N x) (mate t N y) := by
  intro j hj
  refine ⟨complement_prefix ht (x := x.1) (y := y.1) (fun k hk ↦ (h k hk).1) j hj, ?_⟩
  simp only [mate, Pi.sub_apply, (h j hj).2]

def residue (t : ℕ) (x : ChartWord m F) (i : Fin 16) : ℕ :=
  ((x.1 i).val + (complement t x.1 i).val) % m i

omit [Field F] in
theorem residue_lt (t : ℕ) (x : ChartWord m F) (i : Fin 16) : residue t x i < m i :=
  Nat.mod_lt _ (Nat.zero_lt_of_lt (x.1 i).isLt)

omit [Field F] in
theorem Same.residue_eq (ht : t < ∏ j, m j) (h : Same i.val x y) :
    residue t x i = residue t y i :=
  next_residue ht (fun j hj ↦ (h j hj).1)

def target (f : Shifts F) (t : ℕ) (N : Planes F) (x : ChartWord m F) (i : Fin 16) : F × F :=
  N i - f i x.2 - f i (mate t N x).2

theorem Same.target_eq (ht : t < ∏ j, m j) (hf : PrefixShift f) (h : Same i.val x y)
    (N : Planes F) : target f t N x i = target f t N y i := by
  rw [target, target, h.shift hf, (h.mate_eq ht N).shift hf]

def entry (f : Shifts F) (t : ℕ) (x : ChartWord m F) (i : Fin 16) : Row (m i) F :=
  ((x.1 i, complement t x.1 i), x.2 i - f i x.2)

theorem entry_right (f : Shifts F) (t : ℕ) (N : Planes F) (x : ChartWord m F) (i : Fin 16) :
    target f t N x i - (entry f t x i).2 = (mate t N x).2 i - f i (mate t N x).2 := by
  simp only [entry, target, mate, Pi.sub_apply]
  abel

theorem Same.entry_eq (ht : t < ∏ j, m j) (hf : PrefixShift f) (h : Same n x y)
    (hi : i.val < n) : entry f t x i = entry f t y i := by
  have hy := (h i hi).1
  have hb := complement_prefix ht (x := x.1) (y := y.1) (fun j hj ↦ (h j hj).1) i hi
  simp only [entry, hy, hb, (h i hi).2, (h.mono hi.le).shift hf]

theorem Same.extend (hf : PrefixShift f) (h : Same i.val x y)
    (he : entry f t x i = entry f t y i) : Same (i.val + 1) x y := by
  intro j hj
  by_cases hji : j = i
  · subst j
    have hh := congrArg Prod.snd he
    simp only [entry, h.shift hf, sub_left_inj] at hh
    exact ⟨congrArg (fun w ↦ w.1.1) he, hh⟩
  · exact h j (by omega)

variable [DecidableEq F] [Fintype F] {A : Atlas m F}

theorem entry_mem (A : Atlas m F) (f : Shifts F) (t : ℕ) (N : Planes F)
    (x : ChartWord m F) (i : Fin 16) :
    entry f t x i ∈ (A i).rows (residue t x i) (target f t N x i) ↔
      x.2 i - f i x.2 ∈ (A i).E (x.1 i) ∧
        (mate t N x).2 i - f i (mate t N x).2 ∈ (A i).E ((mate t N x).1 i) := by
  rw [Chart.mem_rows, residues_mod (residue_lt _ _ _), entry_right]
  exact and_iff_right rfl

theorem entry_code (A : Atlas m F) (f : Shifts F) (t : ℕ) (N : Planes F)
    (x : ChartWord m F) (i : Fin 16) :
    (A i).code (target f t N x i) (entry f t x i) = pairLetters A f (pair t N x) i := by
  rw [Chart.code, entry_right]
  rfl

theorem pair_mem (ht : t < ∏ j, m j) :
    pair t N x ∈ wordPairs A f t N ↔
      ∀ i, entry f t x i ∈ (A i).rows (residue t x i) (target f t N x i) := by
  rw [mem_wordPairs]
  simp only [entry_mem, pair, mate, add_sub_cancel, complement_sum ht, and_true, word,
    forall_and]

theorem eq_pair (ht : t < ∏ j, m j) {w : WordPair m F} (hw : w ∈ wordPairs A f t N) :
    w = pair t N w.1 := by
  obtain ⟨_, _, hs, hi⟩ := mem_wordPairs.mp hw
  exact Prod.ext rfl (Prod.ext (complement_unique ht hi) (by
    change w.2.2 = N - w.1.2
    rw [← hs, add_sub_cancel_left]))

end Erdos66.Plane.WordTree
end
end F48
section F49


/-!
Section 4.2. Prefixes are stored as words whose unused suffix is fixed.
At the next position every allowed planar row has exactly one extension.
Restrictions on the available rows can depend on the plane and its local target.
-/

section

namespace Erdos66.Plane.WordTree

open Finset Remote
open scoped Classical

variable {m : Fin 16 → ℕ} {F : Type*} {n t : ℕ} {x y : ChartWord m F} {i : Fin 16}

def clip (base : ChartWord m F) (n : ℕ) (x : ChartWord m F) : ChartWord m F :=
  (fun j ↦ if j.val < n then x.1 j else base.1 j,
    fun j ↦ if j.val < n then x.2 j else base.2 j)

theorem clip_same (base : ChartWord m F) (n : ℕ) (x : ChartWord m F) :
    Same n (clip base n x) x := by
  intro j hj
  simp [clip, hj]

theorem Same.clip_eq (h : Same n x y) (base : ChartWord m F) :
    clip base n x = clip base n y := by
  apply Prod.ext
  · funext j
    by_cases hj : j.val < n
    · simp [clip, hj, (h j hj).1]
    · simp [clip, hj]
  · funext j
    by_cases hj : j.val < n
    · simp [clip, hj, (h j hj).2]
    · simp [clip, hj]

theorem clip_fix (base : ChartWord m F) (n : ℕ) (x : ChartWord m F) :
    clip base n (clip base n x) = clip base n x := (clip_same base n x).clip_eq base

theorem clip_zero (base x : ChartWord m F) : clip base 0 x = base := by
  simp [clip]

theorem clip_full (base x : ChartWord m F) : clip base 16 x = x :=
  (clip_same base 16 x).ext

variable [Field F] {f : Shifts F}

theorem extend_row (ht : t < ∏ j, m j) (hf : PrefixShift f) (base : ChartWord m F)
    {r : Row (m i) F} (hr : r.1 ∈ residues (m i) (residue t x i)) :
    ∃ y : ChartWord m F, Same i.val y x ∧ clip base (i.val + 1) y = y ∧
      entry f t y i = r := by
  let z : ChartWord m F :=
    (Function.update x.1 i r.1.1, Function.update x.2 i (r.2 + f i x.2))
  have hz : Same i.val z x := by
    intro j hj
    have hne : j ≠ i := by omega
    exact ⟨Function.update_of_ne hne _ _, Function.update_of_ne hne _ _⟩
  have hl : z.1 i = r.1.1 := Function.update_self _ _ _
  have hv : z.2 i = r.2 + f i x.2 := Function.update_self _ _ _
  have hu := (residues_mod (residue_lt t x i) r.1).mp hr
  have hg := (hz.residue_eq ht).trans hu.symm
  unfold residue at hg
  rw [hl] at hg
  have hj : complement t z.1 i = r.1.2 := fin_eq (Nat.ModEq.add_left_cancel' _ hg)
  have he : entry f t z i = r := by
    rw [entry, hl, hj, hz.shift hf, hv, add_sub_cancel_right]
  let y := clip base (i.val + 1) z
  have hy : Same (i.val + 1) y z := clip_same _ _ _
  exact ⟨y, (hy.mono (Nat.le_succ _)).trans hz, clip_fix _ _ _,
    (hy.entry_eq ht hf (Nat.lt_succ_self i.val)).trans he⟩

structure Process (m : Fin 16 → ℕ) (F : Type*) [Field F] where
  f : Shifts F
  t : ℕ
  N : Planes F
  ht : t < ∏ j, m j
  hf : PrefixShift f
  base : ChartWord m F

abbrev Selection (m : Fin 16 → ℕ) (F : Type*) :=
  (i : Fin 16) → ℕ → F × F → Finset (Row (m i) F)

def Valid (Q : Selection m F) : Prop :=
  ∀ i h s, ∀ r ∈ Q i h s, r.1 ∈ residues (m i) h

namespace Process

variable (P : Process m F) (Q : Selection m F)

def allowed (x : ChartWord m F) (i : Fin 16) : Finset (Row (m i) F) :=
  Q i (residue P.t x i) (target P.f P.t P.N x i)

theorem allowed_eq (h : Same i.val x y) : P.allowed Q x i = P.allowed Q y i := by
  rw [allowed, allowed, h.residue_eq P.ht, h.target_eq P.ht P.hf]

variable [DecidableEq F] [Fintype F]

noncomputable def nodes (n : ℕ) : Finset (ChartWord m F) :=
  univ.filter fun x ↦ clip P.base n x = x ∧
    ∀ i : Fin 16, i.val < n → entry P.f P.t x i ∈ P.allowed Q x i

noncomputable def children (i : Fin 16) (x : ChartWord m F) : Finset (ChartWord m F) :=
  (P.nodes Q (i.val + 1)).filter fun y ↦ clip P.base i.val y = x

theorem mem_nodes : x ∈ P.nodes Q n ↔ clip P.base n x = x ∧
    ∀ i : Fin 16, i.val < n → entry P.f P.t x i ∈ P.allowed Q x i := by
  simp only [nodes, mem_filter, mem_univ, true_and]

theorem zero_nodes : P.nodes Q 0 = {P.base} := by
  ext x
  simp only [mem_nodes, clip_zero, Nat.not_lt_zero, false_implies, implies_true,
    and_true, mem_singleton, eq_comm]

theorem lower_node {a : ℕ} (ha : a ≤ n) (hx : x ∈ P.nodes Q n) :
    clip P.base a x ∈ P.nodes Q a := by
  refine (P.mem_nodes Q).mpr ⟨clip_fix _ _ _, ?_⟩
  intro j hj
  have h := clip_same P.base a x
  rw [h.entry_eq P.ht P.hf hj, P.allowed_eq Q (h.mono hj.le)]
  exact ((P.mem_nodes Q).mp hx).2 j (hj.trans_le ha)

theorem mem_children (hx : x ∈ P.nodes Q i.val) :
    y ∈ P.children Q i x ↔
      Same i.val y x ∧ clip P.base (i.val + 1) y = y ∧
        entry P.f P.t y i ∈ P.allowed Q x i := by
  rw [children, mem_filter, mem_nodes]
  constructor
  · rintro ⟨⟨hy, hv⟩, he⟩
    have h : Same i.val y x := by rw [← he]; exact (clip_same _ _ _).symm
    rw [← P.allowed_eq Q h]
    exact ⟨h, hy, hv _ (Nat.lt_succ_self _)⟩
  · rintro ⟨h, hy, hv⟩
    obtain ⟨hfix, hall⟩ := (P.mem_nodes Q).mp hx
    refine ⟨⟨hy, ?_⟩, (h.clip_eq _).trans hfix⟩
    intro j hj
    by_cases he : j = i
    · subst j
      rw [P.allowed_eq Q h]
      exact hv
    · have hj' : j.val < i.val := by omega
      rw [h.entry_eq P.ht P.hf hj', P.allowed_eq Q (h.mono hj'.le)]
      exact hall j hj'

theorem children_card (hq : Valid Q) (hx : x ∈ P.nodes Q i.val) :
    (P.children Q i x).card = (P.allowed Q x i).card := by
  apply card_bij (fun y _ ↦ entry P.f P.t y i)
  · intro y hy
    exact ((P.mem_children Q hx).mp hy).2.2
  · intro y hy z hz he
    obtain ⟨hyx, hcy, _⟩ := (P.mem_children Q hx).mp hy
    obtain ⟨hzx, hcz, _⟩ := (P.mem_children Q hx).mp hz
    have hh := (hyx.trans hzx.symm).extend P.hf he
    exact hcy.symm.trans ((hh.clip_eq _).trans hcz)
  · intro r hr
    obtain ⟨y, hy, hc, he⟩ := extend_row P.ht P.hf P.base
      (x := x) (i := i) (r := r) (hq i _ _ r hr)
    exact ⟨y, (P.mem_children Q hx).mpr ⟨hy, hc, he ▸ hr⟩, he⟩

theorem next_card (hq : Valid Q) (i : Fin 16) :
    (P.nodes Q (i.val + 1)).card = ∑ x ∈ P.nodes Q i.val, (P.allowed Q x i).card := by
  have h : Set.MapsTo (clip P.base i.val) (P.nodes Q (i.val + 1)) (P.nodes Q i.val) :=
    fun _ hx ↦ P.lower_node Q (Nat.le_succ _) hx
  rw [card_eq_sum_card_fiberwise h]
  exact sum_congr rfl (fun _ hx ↦ P.children_card Q hq hx)

end Process

end Erdos66.Plane.WordTree
end
end F49
section F50


/-!
Section 4.2. Uniform lower and upper branch counts multiply along the tree.
These estimates do not require independence of successive targets.
-/

section

namespace Erdos66.Plane.WordTree

open Finset Remote

def levels (n : ℕ) := univ.filter (fun i : Fin 16 ↦ i.val < n)

@[simp] theorem mem_levels {n : ℕ} {i : Fin 16} : i ∈ levels n ↔ i.val < n := by
  simp [levels]

@[simp] theorem levels_zero : levels 0 = ∅ := by ext; simp

@[simp] theorem levels_full : levels 16 = univ := by
  ext i
  exact (mem_levels.trans (iff_true_intro i.isLt)).trans (iff_true_intro (mem_univ i)).symm

theorem levels_succ (i : Fin 16) : levels (i.val + 1) = insert i (levels i.val) := by
  ext j
  rw [mem_levels, mem_insert, mem_levels]
  omega

theorem levels_le (i : Fin 16) : levels (i.val + 1) = Iic i := by
  ext j
  rw [mem_levels, mem_Iic]
  omega

theorem prod_next (i : Fin 16) (a : Fin 16 → ℝ) :
    ∏ j ∈ levels (i.val + 1), a j = a i * ∏ j ∈ levels i.val, a j := by
  rw [levels_succ, prod_insert (by simp)]

variable {m : Fin 16 → ℕ} {F : Type*} [Field F] [DecidableEq F] [Fintype F]
    {n : ℕ} {i : Fin 16} {x : ChartWord m F} {Q : Selection m F}

namespace Process

variable (P : Process m F)

theorem next_lower (hq : Valid Q) {a : ℝ}
    (ha : ∀ h, h < m i → ∀ s, a ≤ ((Q i h s).card : ℝ)) :
    a * (P.nodes Q i.val).card ≤ ((P.nodes Q (i.val + 1)).card : ℝ) := by
  rw [P.next_card Q hq, Nat.cast_sum]
  calc
    _ = ∑ _ ∈ P.nodes Q i.val, a := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := sum_le_sum fun _ _ ↦ ha _ (residue_lt _ _ _) _

theorem next_upper (hq : Valid Q) {b : ℝ}
    (hb : ∀ h, h < m i → ∀ s, ((Q i h s).card : ℝ) ≤ b) :
    ((P.nodes Q (i.val + 1)).card : ℝ) ≤ b * (P.nodes Q i.val).card := by
  rw [P.next_card Q hq, Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ P.nodes Q i.val, b := sum_le_sum fun _ _ ↦ hb _ (residue_lt _ _ _) _
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

theorem nodes_lower (hq : Valid Q) {a : Fin 16 → ℝ} (h0 : ∀ j, 0 ≤ a j)
    (ha : ∀ j h, h < m j → ∀ s, a j ≤ ((Q j h s).card : ℝ)) (hn : n ≤ 16) :
    ∏ j ∈ levels n, a j ≤ ((P.nodes Q n).card : ℝ) := by
  induction n with
  | zero => simp [zero_nodes]
  | succ n ih =>
    let j : Fin 16 := ⟨n, hn⟩
    change ∏ i ∈ levels (j.val + 1), a i ≤ ((P.nodes Q (j.val + 1)).card : ℝ)
    rw [prod_next]
    have hg := P.next_lower (i := j) (a := a j) hq (ha j)
    exact le_trans (mul_le_mul_of_nonneg_left (ih (by omega)) (h0 j)) hg

theorem nodes_upper (hq : Valid Q) {b : Fin 16 → ℝ} (h0 : ∀ j, 0 ≤ b j)
    (hb : ∀ j h, h < m j → ∀ s, ((Q j h s).card : ℝ) ≤ b j) (hn : n ≤ 16) :
    ((P.nodes Q n).card : ℝ) ≤ ∏ j ∈ levels n, b j := by
  induction n with
  | zero => simp [zero_nodes]
  | succ n ih =>
    let j : Fin 16 := ⟨n, hn⟩
    change ((P.nodes Q (j.val + 1)).card : ℝ) ≤ ∏ i ∈ levels (j.val + 1), b i
    rw [prod_next]
    have hg := P.next_upper (i := j) (b := b j) hq (hb j)
    exact le_trans hg (mul_le_mul_of_nonneg_left (ih (by omega)) (h0 j))

end Process

variable (A : Atlas m F)

def allRows : Selection m F := fun i h s ↦ (A i).rows h s

def fixedRows (b : Letters) : Selection m F :=
  fun i h s ↦ ((A i).rows h s).filter fun w ↦ (A i).code s w = (b.1 i, b.2 i)

def markedRows (j : Fin 16) : Selection m F :=
  fun i h s ↦ if i = j then (A i).repeated h s else (A i).rows h s

theorem valid_all : Valid (allRows A) := fun _ _ _ _ h ↦ (Chart.mem_rows.mp h).1

theorem valid_fixed (b : Letters) : Valid (fixedRows A b) :=
  fun _ _ _ _ h ↦ (Chart.mem_rows.mp (mem_filter.mp h).1).1

theorem valid_marked (j : Fin 16) : Valid (markedRows A j) := by
  intro i h s r hr
  unfold markedRows at hr
  split at hr
  · exact (Chart.mem_rows.mp (Chart.mem_repeated.mp hr).1).1
  · exact (Chart.mem_rows.mp hr).1

namespace Process

variable (P : Process m F)

theorem mem_all : x ∈ P.nodes (allRows A) 16 ↔ pair P.t P.N x ∈ wordPairs A P.f P.t P.N := by
  rw [mem_nodes, clip_full, and_iff_right rfl, pair_mem P.ht]
  exact ⟨fun h i ↦ h i i.isLt, fun h i _ ↦ h i⟩

theorem mem_fixed (b : Letters) :
    x ∈ P.nodes (fixedRows A b) 16 ↔
      pair P.t P.N x ∈ wordPairs A P.f P.t P.N ∧ codes A P.f (pair P.t P.N x) = b := by
  rw [mem_nodes, clip_full, and_iff_right rfl, pair_mem P.ht]
  constructor
  · intro h
    refine ⟨fun i ↦ (mem_filter.mp (h i i.isLt)).1, ?_⟩
    have he (i : Fin 16) : pairLetters A P.f (pair P.t P.N x) i = (b.1 i, b.2 i) := by
      rw [← entry_code]
      exact (mem_filter.mp (h i i.isLt)).2
    exact Prod.ext (funext fun i ↦ congrArg Prod.fst (he i))
      (funext fun i ↦ congrArg Prod.snd (he i))
  · rintro ⟨h, he⟩ i _
    refine mem_filter.mpr ⟨h i, ?_⟩
    rw [entry_code, pairLetters, he]

theorem image_all :
    (P.nodes (allRows A) 16).image (pair P.t P.N) = wordPairs A P.f P.t P.N := by
  ext w
  rw [mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (P.mem_all A).mp hx
  · intro hw
    exact ⟨w.1, (P.mem_all A).mpr (by rwa [← eq_pair P.ht hw]), (eq_pair P.ht hw).symm⟩

theorem image_fixed (b : Letters) :
    (P.nodes (fixedRows A b) 16).image (pair P.t P.N) =
      (wordPairs A P.f P.t P.N).filter fun w ↦ codes A P.f w = b := by
  ext w
  rw [mem_image, mem_filter]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (P.mem_fixed A b).mp hx
  · rintro ⟨hw, he⟩
    exact ⟨w.1, (P.mem_fixed A b).mpr (by rw [← eq_pair P.ht hw]; exact ⟨hw, he⟩),
      (eq_pair P.ht hw).symm⟩

end Process

end Erdos66.Plane.WordTree
end
end F50
section F51


/-!
Section 4.2. The first differing row of two words with equal labels has
a repeated local code. A label at depth i depends only on the first i+1 rows.
-/

section

namespace Erdos66.Plane.WordTree

open Finset Remote

variable {m : Fin 16 → ℕ} {F : Type*} [Field F] {x y : ChartWord m F}

theorem first_difference {f : Shifts F} (hf : PrefixShift f) (t : ℕ) (hne : y ≠ x) :
    ∃ i : Fin 16, Same i.val y x ∧ entry f t y i ≠ entry f t x i := by
  by_contra h
  push Not at h
  have hh (n : ℕ) : Same n y x := by
    induction n with
    | zero => exact fun _ hn ↦ (Nat.not_lt_zero _ hn).elim
    | succ n ih =>
      intro i hi
      have hs := ih.mono (show i.val ≤ n by omega)
      exact (hs.extend hf (h i hs)) i (Nat.lt_succ_self _)
  exact hne (hh 16).ext

namespace Process

variable [DecidableEq F] [Fintype F] (P : Process m F) (A : Atlas m F)

theorem marked_node
    (hx : pair P.t P.N x ∈ wordPairs A P.f P.t P.N)
    (hy : pair P.t P.N y ∈ wordPairs A P.f P.t P.N) (hne : y ≠ x)
    (he : codes A P.f (pair P.t P.N y) = codes A P.f (pair P.t P.N x)) :
    ∃ i, x ∈ P.nodes (markedRows A i) 16 := by
  obtain ⟨i, h, hd⟩ := first_difference P.hf P.t hne
  have hr := (pair_mem P.ht).mp hy i
  rw [h.residue_eq P.ht, h.target_eq P.ht P.hf] at hr
  refine ⟨i, (P.mem_nodes _).mpr ⟨clip_full _ _, ?_⟩⟩
  intro j _
  rw [allowed, markedRows]
  split
  · rename_i hj
    subst j
    refine Chart.mem_repeated.mpr
      ⟨(pair_mem P.ht).mp hx i, entry P.f P.t y i, hr, hd, ?_⟩
    rw [entry_code, ← h.target_eq P.ht P.hf, entry_code, pairLetters, pairLetters, he]
  · exact (pair_mem P.ht).mp hx j

theorem cover_repeated :
    repeatedPairs A P.f P.t P.N ⊆
      univ.biUnion (fun i ↦ (P.nodes (markedRows A i) 16).image (pair P.t P.N)) := by
  intro w hw
  obtain ⟨hx, v, hy, hn, he⟩ := mem_repeatedPairs.mp hw
  have h1 := eq_pair P.ht hx
  have h2 := eq_pair P.ht hy
  have hne : v.1 ≠ w.1 := fun e ↦ hn (h2.trans ((congrArg (pair P.t P.N) e).trans h1.symm))
  have hxx : pair P.t P.N w.1 ∈ wordPairs A P.f P.t P.N := h1 ▸ hx
  have hyy : pair P.t P.N v.1 ∈ wordPairs A P.f P.t P.N := h2 ▸ hy
  have hcode : codes A P.f (pair P.t P.N v.1) = codes A P.f (pair P.t P.N w.1) := by
    rw [← h2, ← h1, he]
  obtain ⟨i, hi⟩ := P.marked_node A hxx hyy hne hcode
  exact mem_biUnion.mpr ⟨i, mem_univ _, mem_image.mpr ⟨w.1, hi, h1.symm⟩⟩

theorem letters_same {i : Fin 16} (hs : Same (i.val + 1) y x) :
    pairLetters A P.f (pair P.t P.N y) i = pairLetters A P.f (pair P.t P.N x) i := by
  rw [← entry_code, ← entry_code, (hs.mono (Nat.le_succ i.val)).target_eq P.ht P.hf,
    hs.entry_eq P.ht P.hf (Nat.lt_succ_self i.val)]

theorem letters_card (i : Fin 16) :
    ((wordPairs A P.f P.t P.N).image (fun w ↦ pairLetters A P.f w i)).card ≤
      (P.nodes (allRows A) (i.val + 1)).card := by
  let g := fun x : ChartWord m F ↦ pairLetters A P.f (pair P.t P.N x) i
  refine le_trans (card_le_card ?_) (card_image_le (f := g))
  intro b hb
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hb
  have he := eq_pair P.ht hw
  have hx := (P.mem_all A).mpr (show pair P.t P.N w.1 ∈ wordPairs A P.f P.t P.N by
    rwa [← he])
  refine mem_image.mpr ⟨_, P.lower_node _ i.isLt hx, ?_⟩
  exact (P.letters_same A (i := i) (clip_same _ _ _)).trans
    (congrArg (fun v ↦ pairLetters A P.f v i) he.symm)

end Process

end Erdos66.Plane.WordTree
end
end F51
section F52


/-!
Section 4.2. Bounds for the full tree of planar pairs, including an arbitrary
fixed pair of label words, the mass of repetitions, and the number of label
pairs seen at one level.
-/

section

namespace Erdos66.Plane

open Remote Finset WordTree

variable {m : Fin 16 → ℕ} {F : Type*} [Field F] [DecidableEq F] [Fintype F]
    {A : Atlas m F} {f : Shifts F} {t : ℕ} {ε : ℝ}

namespace WordTree

theorem product_sizes (m : Fin 16 → ℕ) (a : ℝ) :
    ∏ i, (a * m i) = a ^ 16 * ((∏ i, m i : ℕ) : ℝ) := by
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, Nat.cast_prod]

theorem rows_lower (hA : ∀ i, (A i).Good ε) (i : Fin 16) (h : ℕ)
    (hh : h < m i) (s : F × F) :
    (1 - ε) * m i ≤ ((allRows A i h s).card : ℝ) := by
  unfold allRows
  linarith [(abs_le.mp ((hA i).flat h hh s)).1]

theorem rows_upper (hA : ∀ i, (A i).Good ε) (i : Fin 16) (h : ℕ)
    (hh : h < m i) (s : F × F) :
    ((allRows A i h s).card : ℝ) ≤ (1 + ε) * m i := by
  unfold allRows
  linarith [(abs_le.mp ((hA i).flat h hh s)).2]

namespace Process

variable (P : Process m F)

theorem pair_card (A : Atlas m F) :
    (wordPairs A P.f P.t P.N).card = (P.nodes (allRows A) 16).card := by
  rw [← P.image_all A, card_image_of_injective _ (pair_inj _ _ _)]

theorem lower (hA : ∀ i, (A i).Good ε) (h1 : ε ≤ 1) :
    (1 - ε) ^ 16 * ((∏ i, m i : ℕ) : ℝ) ≤ ((wordPairs A P.f P.t P.N).card : ℝ) := by
  have h := P.nodes_lower (valid_all A) (a := fun i ↦ (1 - ε) * m i)
    (fun _ ↦ mul_nonneg (sub_nonneg.mpr h1) (Nat.cast_nonneg _))
    (rows_lower hA) (le_refl 16)
  rwa [levels_full, product_sizes, ← P.pair_card] at h

theorem upper (hA : ∀ i, (A i).Good ε) (h0 : 0 ≤ ε) :
    ((wordPairs A P.f P.t P.N).card : ℝ) ≤ (1 + ε) ^ 16 * ((∏ i, m i : ℕ) : ℝ) := by
  have h := P.nodes_upper (valid_all A) (b := fun i ↦ (1 + ε) * m i)
    (fun _ ↦ by positivity) (rows_upper hA) (le_refl 16)
  rwa [levels_full, product_sizes, ← P.pair_card] at h

theorem weight (hA : ∀ i, (A i).Good ε) (b : Letters) :
    ((wordPairs A P.f P.t P.N).filter fun w ↦ codes A P.f w = b).card ≤ 2 ^ 16 := by
  have h := P.nodes_upper (valid_fixed A b) (b := fun _ ↦ 2) (fun _ ↦ by norm_num)
    (fun i j hj s ↦ by exact_mod_cast (hA i).weight j hj s (b.1 i, b.2 i)) (le_refl 16)
  rw [levels_full, prod_const, card_univ, Fintype.card_fin] at h
  rw [← P.image_fixed A, card_image_of_injective _ (pair_inj _ _ _)]
  exact_mod_cast h

theorem marked (hA : ∀ i, (A i).Good ε) (h0 : 0 ≤ ε) (i : Fin 16) :
    ((P.nodes (markedRows A i) 16).card : ℝ) ≤
      ε * ((1 + ε) ^ 16 * ((∏ j, m j : ℕ) : ℝ)) := by
  let b (j : Fin 16) := (if j = i then ε else 1) * ((1 + ε) * m j)
  have hb (j : Fin 16) : 0 ≤ b j := by
    unfold b
    split <;> positivity
  have hu (j : Fin 16) (h : ℕ) (hh : h < m j) (s : F × F) :
      ((markedRows A i j h s).card : ℝ) ≤ b j := by
    by_cases hji : j = i
    · subst j
      simp only [markedRows, b, ite_true]
      refine ((hA i).mass h hh s).trans ?_
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Nat.cast_nonneg _)
        (le_add_of_nonneg_right h0)) h0
    · simp only [markedRows, b, hji, ite_false, one_mul]
      exact rows_upper hA _ _ hh _
  have h := P.nodes_upper (valid_marked A i) hb hu (le_refl 16)
  unfold b at h
  rw [levels_full, prod_mul_distrib, product_sizes] at h
  simpa only [prod_ite_eq', mem_univ, ite_true] using h

theorem mass (hA : ∀ i, (A i).Good ε) (h0 : 0 ≤ ε) :
    ((repeatedPairs A P.f P.t P.N).card : ℝ) ≤
      16 * ε * (1 + ε) ^ 16 * ((∏ i, m i : ℕ) : ℝ) := by
  have hc := (card_le_card (P.cover_repeated A)).trans card_biUnion_le
  refine le_trans (Nat.cast_le.mpr hc) ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _ : Fin 16, ε * ((1 + ε) ^ 16 * ((∏ j, m j : ℕ) : ℝ)) := by
      apply sum_le_sum
      intro i _
      exact (Nat.cast_le.mpr card_image_le).trans (P.marked hA h0 i)
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring

theorem letters (hA : ∀ i, (A i).Good ε) (h1 : ε ≤ 1) (i : Fin 16) :
    ((wordPairs A P.f P.t P.N).image (fun w ↦ pairLetters A P.f w i)).card ≤
      ∏ j ∈ Iic i, 2 * m j := by
  have hu (j : Fin 16) (h : ℕ) (hh : h < m j) (s : F × F) :
      ((allRows A j h s).card : ℝ) ≤ 2 * m j :=
    (rows_upper hA j h hh s).trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  have h := P.nodes_upper (valid_all A) (b := fun j ↦ 2 * m j) (fun _ ↦ by positivity) hu
    (show i.val + 1 ≤ 16 from i.isLt)
  rw [levels_le] at h
  refine (P.letters_card A i).trans ?_
  exact_mod_cast h

end Process

def run (hf : PrefixShift f) (ht : t < ∏ i, m i) (N : Planes F) : Process m F :=
  ⟨f, t, N, ht, hf, ((idxCode m).symm ⟨t, ht⟩, 0)⟩

end WordTree

theorem wordPairs_lower (hA : ∀ i, (A i).Good ε) (hf : PrefixShift f) (h1 : ε ≤ 1)
    (ht : t < ∏ i, m i) (N : Planes F) :
    (1 - ε) ^ 16 * ((∏ i, m i : ℕ) : ℝ) ≤ ((wordPairs A f t N).card : ℝ) :=
  (WordTree.run hf ht N).lower hA h1

theorem wordPairs_upper (hA : ∀ i, (A i).Good ε) (hf : PrefixShift f) (h0 : 0 ≤ ε)
    (ht : t < ∏ i, m i) (N : Planes F) :
    ((wordPairs A f t N).card : ℝ) ≤ (1 + ε) ^ 16 * ((∏ i, m i : ℕ) : ℝ) :=
  (WordTree.run hf ht N).upper hA h0

theorem wordPairs_weight (hA : ∀ i, (A i).Good ε) (hf : PrefixShift f)
    (ht : t < ∏ i, m i) (N : Planes F) (b : Letters) :
    ((wordPairs A f t N).filter fun w ↦ codes A f w = b).card ≤ 2 ^ 16 :=
  (WordTree.run hf ht N).weight hA b

theorem repeatedPairs_card (hA : ∀ i, (A i).Good ε) (hf : PrefixShift f) (h0 : 0 ≤ ε)
    (ht : t < ∏ i, m i) (N : Planes F) :
    ((repeatedPairs A f t N).card : ℝ) ≤
      16 * ε * (1 + ε) ^ 16 * ((∏ i, m i : ℕ) : ℝ) := (WordTree.run hf ht N).mass hA h0

theorem pairLetters_card (hA : ∀ i, (A i).Good ε) (hf : PrefixShift f) (h1 : ε ≤ 1)
    (ht : t < ∏ i, m i) (N : Planes F) (i : Fin 16) :
    ((wordPairs A f t N).image (fun w ↦ pairLetters A f w i)).card ≤
      ∏ j ∈ Iic i, 2 * m j := (WordTree.run hf ht N).letters hA h1 i

end Erdos66.Plane
end
end F52
section F53


/-! Summing the leaf counts separately for every path yields the two
flatness bounds and the repeated-pair bound for the inner period. -/

section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit
open Plane Remote

theorem branch_estimate {n f : ℕ} {α : Type*} {a b : ℝ} (hf : 0 < f)
    (j : Fin n → ℕ) (hj : ∀ i, j i < f) (S : (Fin n → Bool) → Finset α)
    (hs : ∀ e, a ≤ (#(S e):ℝ) ∧ (#(S e):ℝ) ≤ b)
    (d : (Fin n → Bool) → α → Fin n → Bool) :
    let N := ∑ e : Fin n → Bool, ∑ x ∈ S e, ∏ i, fillers f (j i) (d e x i) (e i)
    a * ((f:ℝ)-1)^n ≤ N ∧ (N:ℝ) ≤ b * ((f:ℝ)+1)^n := by
  dsimp only
  have h₀ := sum_filler_bounds j hj 0
  have h₁ := sum_filler_bounds j hj 1
  rw [show f - 1 + 2*1 = f+1 by omega] at h₁
  simp only [Nat.mul_zero, Nat.add_zero] at h₀
  have he₀ : ((f:ℝ)-1)^n = ((∑ e : Fin n → Bool, ∏ i, lower f (j i) (e i) : ℕ):ℝ) := by
    rw [h₀, Nat.cast_pow, Nat.cast_sub hf, Nat.cast_one]
  have he₁ : ((f:ℝ)+1)^n = ((∑ e : Fin n → Bool, ∏ i, (lower f (j i) (e i)+1) : ℕ):ℝ) := by
    rw [h₁, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  rw [he₀,he₁]
  simp only [Nat.cast_sum, mul_sum]
  constructor
  · refine sum_le_sum fun e _ ↦ ?_
    refine (mul_le_mul_of_nonneg_right (hs e).1 (Nat.cast_nonneg _)).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun x _ ↦ Nat.cast_le.mpr ?_
    exact Finset.prod_le_prod (fun _ _ ↦ Nat.zero_le _) fun i _ ↦ (fillers_between (hj i) (d e x i) (e i)).1
  · refine sum_le_sum fun e _ ↦ ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hs e).2 (Nat.cast_nonneg _))
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun x _ ↦ Nat.cast_le.mpr ?_
    exact Finset.prod_le_prod (fun _ _ ↦ Nat.zero_le _) fun i _ ↦ (fillers_between (hj i) (d e x i) (e i)).2

namespace Encoding
variable {m : Fin 16 → ℕ} {p : ℕ} [Fact p.Prime] (E : Encoding m p)

theorem restrict_bounds {t : ℕ} (ht : t < E.q)
    {S : Bits → Finset (WordPair m (ZMod p))} (hS : ∀ b, S b ⊆ E.branches t b)
    {a b : ℝ} (h : ∀ e, a ≤ (#(S e):ℝ) ∧ (#(S e):ℝ) ≤ b) :
    a * ((E.f:ℝ)-1)^33 ≤ #(E.restrict t S) ∧
      (#(E.restrict t S):ℝ) ≤ b * ((E.f:ℝ)+1)^33 := by
  rw [E.restrict_card ht hS]
  exact branch_estimate E.f_pos (fun i ↦ (E.coins t i).val)
    (fun i ↦ (E.coins t i).isLt) S h E.delta

theorem restrict_all (t : ℕ) : E.restrict t (E.branches t) = E.outer_pairs E.q t :=
  filter_true_of_mem fun _ hx ↦ E.reads_mem hx

def badBranches (t : ℕ) (b : Bits) :=
  repeatedPairs E.A E.shifts (t%I m) (E.target t b)

def bad (t : ℕ) := E.restrict t (E.badBranches t)

theorem bad_subset (t : ℕ) (b : Bits) : E.badBranches t b ⊆ E.branches t b :=
  filter_subset _ _

theorem inner_bounds {θ : ℝ} (hA : ∀ i, (E.A i).Good θ)
    (hf : PrefixShift E.shifts) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) {t : ℕ} (ht : t < E.q) :
    (1-θ)^16 * (I m:ℝ) * ((E.f:ℝ)-1)^33 ≤ #(E.outer_pairs E.q t) ∧
      (#(E.outer_pairs E.q t):ℝ) ≤ (1+θ)^16 * (I m:ℝ) * ((E.f:ℝ)+1)^33 := by
  rw [← E.restrict_all t]
  exact E.restrict_bounds ht (fun _ ↦ Subset.rfl) (fun b ↦
    ⟨wordPairs_lower hA hf h₁ (Nat.mod_lt t E.I_pos) (E.target t b),
      wordPairs_upper hA hf h₀ (Nat.mod_lt t E.I_pos) (E.target t b)⟩)

theorem inner_bad {θ : ℝ} (hA : ∀ i, (E.A i).Good θ)
    (hf : PrefixShift E.shifts) (h₀ : 0 ≤ θ) {t : ℕ} (ht : t < E.q) :
    (#(E.bad t):ℝ) ≤ 16*θ*((1+θ)^16 * (I m:ℝ) * ((E.f:ℝ)+1)^33) := by
  refine (E.restrict_bounds ht (E.bad_subset t) (fun b ↦ ⟨Nat.cast_nonneg _,
    repeatedPairs_card hA hf h₀ (Nat.mod_lt t E.I_pos) (E.target t b)⟩)).2.trans_eq ?_
  simp only [mul_assoc]

end Encoding
end Erdos66.Digit
end
end
end F53
section F54


/-! Reconstruct the full weighted graph on the actual labels. Each row is
the multiplicity function of a multiset, with the output carry as first
argument. Both input carries are retained in a graph. -/

section

open Finset
open scoped Classical
noncomputable section
namespace Erdos66.Digit

variable {α β γ δ : Type*}

structure Labeled (α β : Type*) extends Block where
  l : ℕ → α
  r : ℕ → β

abbrev Row (α β : Type*) := Bool → α → β → ℕ
abbrev Graph (α β : Type*) := Bool → Row α β

namespace Labeled

def fiber (A : Labeled α β) (u : α) (v : β) : Block where
  q := A.q
  pos := A.pos
  left := A.left.filter (fun x ↦ A.l x = u)
  right := A.right.filter (fun y ↦ A.r y = v)
  left_lt _ h := A.left_lt _ (mem_filter.mp h).1
  right_lt _ h := A.right_lt _ (mem_filter.mp h).1

theorem mem_fiber_left (A : Labeled α β) (u : α) (v : β) (x : ℕ) :
    x ∈ (A.fiber u v).left ↔ x ∈ A.left ∧ A.l x = u := mem_filter

theorem mem_fiber_right (A : Labeled α β) (u : α) (v : β) (x : ℕ) :
    x ∈ (A.fiber u v).right ↔ x ∈ A.right ∧ A.r x = v := mem_filter

def entry (A : Labeled α β) (t : ℕ) : Graph α β :=
  fun h e u v ↦ #((A.fiber u v).pairs t h e)

theorem entry_eq (A : Labeled α β) (t : ℕ) (h e : Bool) (u : α) (v : β) :
    A.entry t h e u v =
      #((A.pairs t h e).filter (fun p ↦ (A.l p.1, A.r p.2) = (u,v))) := by
  unfold entry
  congr 1
  ext p
  rw [mem_filter, Block.mem_pairs, Block.mem_pairs]
  simp only [fiber, mem_filter, Prod.mk.injEq]
  tauto

theorem entry_pos {A : Labeled α β} {t : ℕ} {h e : Bool} {u : α} {v : β} :
    0 < A.entry t h e u v ↔
    ∃ p ∈ A.pairs t h e, A.l p.1 = u ∧ A.r p.2 = v := by
  rw [entry_eq, card_pos]
  simp only [Finset.Nonempty, mem_filter, Prod.mk.injEq]

theorem sum_entries [Fintype α] [Fintype β] (A : Labeled α β) (t : ℕ) (h e : Bool) :
    (∑ u, ∑ v, A.entry t h e u v) = #(A.pairs t h e) := by
  have H := card_eq_sum_card_fiberwise (s := A.pairs t h e)
    (t := (univ : Finset (α × β))) (f := fun p ↦ (A.l p.1, A.r p.2))
    (fun _ _ ↦ mem_univ _)
  rw [Fintype.sum_prod_type] at H
  simp_rw [entry_eq]
  exact H.symm

/-- Record the two ordinary rows and a bit for target zero. -/
def record (A : Labeled α β) (t : ℕ) : Row α β × Row α β × Bool :=
  (A.entry t false, A.entry (adjusted A.q t true) false, decide (t = 0))

def replay (s : Row α β × Row α β × Bool) : Graph α β := fun h e u v ↦
  if h then
    if s.2.2 then (if e then s.2.1 false u v else 0)
    else s.2.1 e u v
  else s.1 e u v

theorem replay_record (A : Labeled α β) (t : ℕ) : replay (A.record t) = A.entry t := by
  funext h e u v
  cases h
  · rfl
  · change _ = #((A.fiber u v).pairs t true e)
    rw [Block.pairs_adjusted]
    cases t <;> cases e <;> simp [record, replay, entry, fiber]

def rows (A : Labeled α β) := (range A.q).image (fun t ↦ A.entry t false)

def graphs (A : Labeled α β) := (range A.q).image A.entry

theorem card_graphs_le_radix (A : Labeled α β) : #A.graphs ≤ A.q :=
  card_image_le.trans_eq (card_range _)

/-- One bit and two ordinary lists suffice, independently of the size
of the label alphabets. -/
theorem card_graphs_le_rows (A : Labeled α β) :
    #A.graphs ≤ #A.rows * (#A.rows * 2) := by
  have H : #A.graphs ≤ #(A.rows ×ˢ (A.rows ×ˢ (univ : Finset Bool))) := by
    refine card_le_card_of_surjOn replay ?_
    intro g hg
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hg
    refine ⟨A.record t, ?_, A.replay_record t⟩
    have ht' := adjusted_lt (mem_range.mp ht) true
    exact mk_mem_product (mem_image_of_mem _ ht)
      (mk_mem_product (mem_image_of_mem _ (mem_range.mpr ht')) (mem_univ _))
  simpa only [card_product, card_univ, Fintype.card_bool] using H

/-- Label the concatenation by the ordered pair of actual digit labels. -/
def join (A : Labeled α β) (B : Labeled γ δ) : Labeled (α × γ) (β × δ) where
  toBlock := A.toBlock.join B.toBlock
  l x := (A.l (x % A.q), B.l (x / A.q))
  r y := (A.r (y % A.q), B.r (y / A.q))

theorem fiber_join (A : Labeled α β) (B : Labeled γ δ) (u : α × γ) (v : β × δ) :
    (A.join B).fiber u v = (A.fiber u.1 v.1).join (B.fiber u.2 v.2) := by
  apply Block.extensionality
  · rfl
  · ext x
    rw [mem_fiber_left]
    change x ∈ packSet A.q A.left B.left ∧ _ ↔ x ∈ packSet _ _ _
    rw [mem_packSet A.left_lt, mem_packSet (A.fiber u.1 v.1).left_lt]
    simp only [mem_fiber_left, join, Prod.ext_iff]
    tauto
  · ext y
    rw [mem_fiber_right]
    change y ∈ packSet A.q A.right B.right ∧ _ ↔ y ∈ packSet _ _ _
    rw [mem_packSet A.right_lt, mem_packSet (A.fiber u.1 v.1).right_lt]
    simp only [mem_fiber_right, join, Prod.ext_iff]
    tauto

def compose (g : Graph α β) (g' : Graph γ δ) : Graph (α × γ) (β × δ) :=
  fun h e u v ↦ ∑ z : Bool, g h z u.1 v.1 * g' z e u.2 v.2

/-- Reconstructing from the two component graphs is an equality of
functions on the unchanged variables, including multiplicities. -/
theorem entry_join (A : Labeled α β) (B : Labeled γ δ) {t : ℕ} (ht : t < A.q) (s : ℕ) :
    (A.join B).entry (t + A.q*s) = compose (A.entry t) (B.entry s) := by
  funext h e u v
  unfold entry
  rw [fiber_join]
  exact Block.card_join (A.fiber u.1 v.1) (B.fiber u.2 v.2) ht s h e

theorem card_graphs_join (A : Labeled α β) (B : Labeled γ δ) :
    #(A.join B).graphs ≤ #A.graphs * #B.graphs := by
  rw [← card_product]
  refine card_le_card_of_surjOn (fun p ↦ compose p.1 p.2) ?_
  intro g hg
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hg
  have hn' : n < A.q * B.q := mem_range.mp hn
  have ht := Nat.mod_lt n A.pos
  have hs : n / A.q < B.q := (Nat.div_lt_iff_lt_mul A.pos).mpr (by rwa [Nat.mul_comm])
  refine ⟨(A.entry (n % A.q), B.entry (n / A.q)), ?_, ?_⟩
  · exact mk_mem_product (mem_image_of_mem _ (mem_range.mpr ht))
      (mem_image_of_mem _ (mem_range.mpr hs))
  · dsimp only
    rw [← A.entry_join B ht, Nat.mod_add_div]

end Labeled
end Erdos66.Digit
end
end
end F54
section F55


/-! One labelled support at a prescribed radix. The labels of a joined
tile are packed in the same low-to-high order as its digits. -/

section
open Finset
noncomputable section

namespace Erdos66.Digit

structure Tile (q : ℕ) where
  pos : 0 < q
  D : Finset ℕ
  lt : ∀ x ∈ D, x < q
  τ : ℕ → Fin q

namespace Tile
variable {q r : ℕ}

def free (q : ℕ) (hq : 0 < q) : Tile q where
  pos := hq
  D := range q
  lt _ h := mem_range.mp h
  τ x := ⟨x % q, Nat.mod_lt x hq⟩

def table (A B : Tile q) : Labeled (Fin q) (Fin q) where
  q := q
  pos := A.pos
  left := A.D
  right := B.D
  left_lt := A.lt
  right_lt := B.lt
  l := A.τ
  r := B.τ

def pair (q r : ℕ) : Fin q × Fin r ≃ Fin (q*r) :=
  (Equiv.prodComm (Fin q) (Fin r)).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm r q)))

theorem pair_val (u : Fin q) (v : Fin r) :
    (pair q r (u,v)).val = u.val + q*v.val := rfl

def join (A : Tile q) (B : Tile r) : Tile (q*r) where
  pos := Nat.mul_pos A.pos B.pos
  D := packSet q A.D B.D
  lt _ h := lt_packSet A.lt B.lt h
  τ x := pair q r (A.τ (x%q), B.τ (x/q))

@[simp] theorem mem_free (hq : 0 < q) {x : ℕ} : x ∈ (free q hq).D ↔ x < q := mem_range

theorem free_val (hq : 0 < q) (x : ℕ) : ((free q hq).τ x).val = x%q := rfl

theorem free_val_of_lt (hq : 0 < q) {x : ℕ} (hx : x < q) :
    ((free q hq).τ x).val = x := Nat.mod_eq_of_lt hx

theorem free_inj (hq : 0 < q) : Set.InjOn (free q hq).τ (free q hq).D := by
  intro x hx y hy h
  have hv := congrArg Fin.val h
  rwa [free_val_of_lt hq ((mem_free hq).mp hx), free_val_of_lt hq ((mem_free hq).mp hy)] at hv

@[simp] theorem mem_join (A : Tile q) (B : Tile r) {x : ℕ} :
    x ∈ (A.join B).D ↔ x%q ∈ A.D ∧ x/q ∈ B.D := mem_packSet A.lt

theorem mem_join_pack (A : Tile q) (B : Tile r) {x : ℕ} (hx : x < q) (y : ℕ) :
    x+q*y ∈ (A.join B).D ↔ x ∈ A.D ∧ y ∈ B.D := by
  rw [mem_join, pack_mod hx, pack_div hx]

theorem join_card (A : Tile q) (B : Tile r) : #(A.join B).D = #A.D * #B.D := card_packSet A.lt

theorem join_val (A : Tile q) (B : Tile r) (x : ℕ) :
    ((A.join B).τ x).val = (A.τ (x%q)).val + q*(B.τ (x/q)).val := rfl

theorem join_val_pack (A : Tile q) (B : Tile r) {x : ℕ} (hx : x < q) (y : ℕ) :
    ((A.join B).τ (x+q*y)).val = (A.τ x).val + q*(B.τ y).val := by
  rw [join_val, pack_mod hx, pack_div hx]

theorem join_eq (A : Tile q) (B : Tile r) (x y : ℕ) :
    (A.join B).τ x = (A.join B).τ y ↔
      A.τ (x%q) = A.τ (y%q) ∧ B.τ (x/q) = B.τ (y/q) := by
  rw [join, (pair q r).injective.eq_iff, Prod.mk.injEq]

end Tile
end Erdos66.Digit
end
end
end F55
section F56


/-! Deterministic output carries, bounds on a single edge and the total
mass of all repeated ordered label pairs. -/

section

open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit

/-- The entire mass of a repeated entry, not just the duplicate copies. -/
def repeated (n : ℕ) := if n ≤ 1 then 0 else n

theorem repeated_mul (a b : ℕ) :
    repeated (a*b) ≤ repeated a * b + a * repeated b := by
  by_cases ha : a ≤ 1
  · by_cases hb : b ≤ 1
    · have hab : a*b ≤ 1 := (Nat.mul_le_mul ha hb).trans (by decide)
      simp [repeated, hab]
    · have he : repeated b = b := by simp [repeated, hb]
      rw [he]
      unfold repeated
      split <;> omega
  · have he : repeated a = a := by simp [repeated, ha]
    rw [he]
    unfold repeated
    split <;> omega

variable {α β γ δ : Type*}

namespace Labeled

def Deterministic (A : Labeled α β) : Prop :=
  ∀ t < A.q, ∀ h e e' u v, 0 < A.entry t h e u v → 0 < A.entry t h e' u v → e = e'

def EdgeBound (A : Labeled α β) (m : ℕ) : Prop :=
  ∀ t < A.q, ∀ h e u v, A.entry t h e u v ≤ m

theorem deterministic_of_halves (A : Labeled α β)
    (hl : ∀ x ∈ A.left, ∀ z ∈ A.left, A.l x = A.l z → (2*x < A.q ↔ 2*z < A.q))
    (hr : ∀ y ∈ A.right, ∀ w ∈ A.right, A.r y = A.r w → (2*y < A.q ↔ 2*w < A.q)) :
    A.Deterministic := by
  intro t _ h e e' u v h₁ h₂
  obtain ⟨⟨x,y⟩, hp, hx, hy⟩ := entry_pos.mp h₁
  obtain ⟨⟨z,w⟩, hp', hz, hw⟩ := entry_pos.mp h₂
  obtain ⟨⟨hxl, hyr⟩, hs⟩ := Block.mem_pairs.mp hp
  obtain ⟨⟨hzl, hwr⟩, hs'⟩ := Block.mem_pairs.mp hp'
  exact carry_of_halves (A.left_lt _ hxl) (A.right_lt _ hyr)
    (A.left_lt _ hzl) (A.right_lt _ hwr)
    (hl _ hxl _ hzl (hx.trans hz.symm)) (hr _ hyr _ hwr (hy.trans hw.symm)) hs hs'

/-- At least one side records its entire digit, possibly encoded. -/
def FixedSide (A : Labeled α β) : Prop :=
  Set.InjOn A.l A.left ∨ Set.InjOn A.r A.right

theorem fixed_unique {A : Labeled α β} (ha : A.FixedSide) {t : ℕ}
    {h e e' : Bool} {x y z w : ℕ}
    (hp : (x,y) ∈ A.pairs t h e) (hp' : (z,w) ∈ A.pairs t h e')
    (hl : A.l x = A.l z) (hr : A.r y = A.r w) :
    x = z ∧ y = w ∧ e = e' := by
  obtain ⟨⟨hxl, hyr⟩, hs⟩ := Block.mem_pairs.mp hp
  obtain ⟨⟨hzl, hwr⟩, hs'⟩ := Block.mem_pairs.mp hp'
  change x + y + h.toNat = t + A.q*e.toNat at hs
  change z + w + h.toNat = t + A.q*e'.toNat at hs'
  rcases ha with ha | ha
  · have eq : x = z := ha hxl hzl hl
    subst z
    exact ⟨rfl, free_unique (A.right_lt _ hyr) (A.right_lt _ hwr) hs hs'⟩
  · have eq : y = w := ha hyr hwr hr
    subst w
    rw [Nat.add_comm x y] at hs
    rw [Nat.add_comm z y] at hs'
    have H := free_unique (A.left_lt _ hxl) (A.left_lt _ hzl) hs hs'
    exact ⟨H.1, rfl, H.2⟩

theorem FixedSide.deterministic {A : Labeled α β} (ha : A.FixedSide) :
    A.Deterministic := by
  intro t _ h e e' u v h₁ h₂
  obtain ⟨⟨x,y⟩, hp, hx, hy⟩ := entry_pos.mp h₁
  obtain ⟨⟨z,w⟩, hp', hz, hw⟩ := entry_pos.mp h₂
  exact (fixed_unique ha hp hp' (hx.trans hz.symm) (hy.trans hw.symm)).2.2

theorem FixedSide.edgeBound {A : Labeled α β} (ha : A.FixedSide) :
    A.EdgeBound 1 := by
  intro t _ h e u v
  rw [entry_eq, card_le_one]
  rintro ⟨x,y⟩ hp ⟨z,w⟩ hp'
  obtain ⟨hp, he⟩ := mem_filter.mp hp
  obtain ⟨hp', he'⟩ := mem_filter.mp hp'
  obtain ⟨hl, hr⟩ := Prod.mk.inj (he.trans he'.symm)
  have H := fixed_unique ha hp hp' hl hr
  exact Prod.ext H.1 H.2.1

/-- Detect which intermediate state can contribute to this label pair. -/
theorem Deterministic.zero {A : Labeled α β} (ha : A.Deterministic)
    {t : ℕ} (ht : t < A.q) (h : Bool) (u : α) (v : β) :
    A.entry t h false u v = 0 ∨ A.entry t h true u v = 0 := by
  by_contra! H
  have : false = true := ha t ht h false true u v (Nat.pos_of_ne_zero H.1) (Nat.pos_of_ne_zero H.2)
  cases this

/-- For fixed low labels the same intermediate state works simultaneously
for both values of the final carry and every choice of high labels. -/
theorem Deterministic.select {A : Labeled α β} (ha : A.Deterministic)
    (B : Labeled γ δ) {t : ℕ} (ht : t < A.q) (s : ℕ) (h : Bool) (u : α) (v : β) :
    ∃ z : Bool, ∀ (e : Bool) (w : γ) (r : δ),
      (A.join B).entry (t + A.q*s) h e (u,w) (v,r) =
        A.entry t h z u v * B.entry s z e w r := by
  rw [entry_join A B ht]
  rcases ha.zero ht h u v with h₀ | h₁
  · exact ⟨true, by simp [compose, h₀]⟩
  · exact ⟨false, by simp [compose, h₁]⟩

theorem Deterministic.join {A : Labeled α β} {B : Labeled γ δ}
    (ha : A.Deterministic) (hb : B.Deterministic) : (A.join B).Deterministic := by
  rintro n hn h e e' ⟨u,w⟩ ⟨v,r⟩ he he'
  have hs : n / A.q < B.q := (Nat.div_lt_iff_lt_mul A.pos).mpr (by
    rw [Nat.mul_comm]
    exact hn)
  obtain ⟨z,H⟩ := ha.select B (Nat.mod_lt n A.pos) (n/A.q) h u v
  rw [Nat.mod_add_div] at H
  rw [H] at he he'
  exact hb _ hs z e e' w r (Nat.pos_of_mul_pos_left he) (Nat.pos_of_mul_pos_left he')

theorem EdgeBound.join {A : Labeled α β} {B : Labeled γ δ} {m n : ℕ}
    (hma : A.EdgeBound m) (hmb : B.EdgeBound n) (ha : A.Deterministic) :
    (A.join B).EdgeBound (m*n) := by
  rintro k hk h e ⟨u,w⟩ ⟨v,r⟩
  have hs : k / A.q < B.q := (Nat.div_lt_iff_lt_mul A.pos).mpr (by
    rw [Nat.mul_comm]
    exact hk)
  have ht := Nat.mod_lt k A.pos
  obtain ⟨z,H⟩ := ha.select B ht (k/A.q) h u v
  rw [Nat.mod_add_div] at H
  rw [H]
  exact Nat.mul_le_mul (hma _ ht h z u v) (hmb _ hs z e w r)

theorem repeated_join_entry {A : Labeled α β} (ha : A.Deterministic)
    (B : Labeled γ δ) {t : ℕ} (ht : t < A.q) (s : ℕ) (h e : Bool)
    (u : α × γ) (v : β × δ) :
    repeated ((A.join B).entry (t + A.q*s) h e u v) ≤
      ∑ z : Bool, (repeated (A.entry t h z u.1 v.1) * B.entry s z e u.2 v.2 +
        A.entry t h z u.1 v.1 * repeated (B.entry s z e u.2 v.2)) := by
  obtain ⟨z, H⟩ := ha.select B ht s h u.1 v.1
  rw [H e u.2 v.2]
  refine (repeated_mul _ _).trans ?_
  rw [Fintype.sum_bool]
  cases z <;> omega

section Total

variable [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

def heavyRow (A : Labeled α β) (t : ℕ) (h e : Bool) :=
  ∑ u, ∑ v, repeated (A.entry t h e u v)

def heavy (A : Labeled α β) (t : ℕ) (h : Bool) := ∑ e, A.heavyRow t h e

theorem FixedSide.heavy_eq_zero {A : Labeled α β} (ha : A.FixedSide)
    {t : ℕ} (ht : t < A.q) (h : Bool) : A.heavy t h = 0 := by
  simp [heavy, heavyRow, repeated, ha.edgeBound t ht]

theorem sum_pairs_product (g : α → β → ℕ) (g' : γ → δ → ℕ) :
    (∑ p : α × γ, ∑ r : β × δ, g p.1 r.1 * g' p.2 r.2) =
     (∑ u, ∑ v, g u v) * ∑ w, ∑ z, g' w z := by
  simp only [Fintype.sum_prod_type, ← mul_sum, ← sum_mul]

theorem heavyRow_join {A : Labeled α β} (ha : A.Deterministic)
    (B : Labeled γ δ) {t : ℕ} (ht : t < A.q) (s : ℕ) (h e : Bool) :
    (A.join B).heavyRow (t + A.q*s) h e ≤
      ∑ z : Bool, (A.heavyRow t h z * #(B.pairs s z e) +
        #(A.pairs t h z) * B.heavyRow s z e) := by
  unfold heavyRow
  refine (sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦
    repeated_join_entry ha B ht s h e u v).trans_eq ?_
  simp_rw [sum_comm (s := (univ : Finset (β × δ))) (t := (univ : Finset Bool))]
  rw [sum_comm]
  refine sum_congr rfl fun z _ ↦ ?_
  simp_rw [sum_add_distrib]
  rw [sum_pairs_product (fun u v ↦ repeated (A.entry t h z u v)) (B.entry s z e),
    sum_pairs_product (A.entry t h z) (fun w r ↦ repeated (B.entry s z e w r)),
    sum_entries, sum_entries]

/-- Charge each repeated pair to a repeated entry in at least one block.
No independence of the two positions is required. -/
theorem heavy_join {A : Labeled α β} (ha : A.Deterministic)
    (B : Labeled γ δ) {t : ℕ} (ht : t < A.q) (s : ℕ) (h : Bool) :
    (A.join B).heavy (t + A.q*s) h ≤
      ∑ z : Bool, (A.heavyRow t h z * B.cyclic s z +
        #(A.pairs t h z) * B.heavy s z) := by
  refine (sum_le_sum fun e _ ↦ heavyRow_join ha B ht s h e).trans_eq ?_
  rw [sum_comm]
  simp only [sum_add_distrib, ← mul_sum, Block.cyclic, heavy]

end Total
end Labeled
end Erdos66.Digit
end
end
end F56
section F57


/-! Quantitative deterministic bounds for a column below the common cut.
The error and repeat estimates count only common restricted digits. -/

section

open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit

namespace Block

def mean (A : Block) : ℝ := (#A.left : ℝ) * #A.right / A.q

theorem mean_nonneg (A : Block) : 0 ≤ A.mean := by
  unfold mean
  positivity

theorem mean_join (A B : Block) : (A.join B).mean = A.mean * B.mean := by
  unfold mean
  rw [join_left, join_right, show (A.join B).q = A.q * B.q from rfl]
  push_cast
  rw [div_mul_div_comm]
  ring

theorem free_flat (A : Block) (hf : A.left = range A.q ∨ A.right = range A.q)
    {t : ℕ} (ht : t < A.q) (h : Bool) : (A.cyclic t h : ℝ) = A.mean := by
  have hq : (A.q : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast A.pos)
  unfold mean
  rcases hf with hf | hf
  · rw [cyclic_left_free A hf ht, hf, card_range]
    field_simp
  · rw [cyclic_right_free A hf ht, hf, card_range]
    field_simp

theorem cyclic_join_between (A B : Block) {t : ℕ} (ht : t < A.q) (s : ℕ) (h : Bool)
    {a b : ℝ} (hB : ∀ z, a ≤ (B.cyclic s z : ℝ) ∧ (B.cyclic s z : ℝ) ≤ b) :
    (A.cyclic t h : ℝ) * a ≤ ((A.join B).cyclic (t + A.q*s) h : ℝ) ∧
      ((A.join B).cyclic (t + A.q*s) h : ℝ) ≤ (A.cyclic t h : ℝ) * b := by
  rw [cyclic_join A B ht]
  simp only [cyclic, Nat.cast_sum] at hB
  simp only [cyclic, Nat.cast_sum, Nat.cast_mul, sum_mul]
  constructor
  · exact sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hB z).1 (Nat.cast_nonneg _)
  · exact sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hB z).2 (Nat.cast_nonneg _)

end Block

namespace Labeled

variable {α β γ δ : Type*}

theorem Deterministic.cyclic_entry {A : Labeled α β} (ha : A.Deterministic)
    {t : ℕ} (ht : t < A.q) (h : Bool) (u : α) (v : β) (g : ℕ → ℕ) (hg : g 0 = 0) :
    g ((A.fiber u v).cyclic t h) = ∑ e, g (A.entry t h e u v) := by
  change g (∑ e, A.entry t h e u v) = _
  rw [Fintype.sum_bool, Fintype.sum_bool]
  rcases ha.zero ht h u v with h₀ | h₁
  · simp [h₀, hg]
  · simp [h₁, hg]

theorem Deterministic.edgeBound {A : Labeled α β} (ha : A.Deterministic)
    {m : ℕ} (hm : ∀ t < A.q, ∀ e u v, A.entry t false e u v ≤ m) : A.EdgeBound m := by
  intro t ht h e u v
  have hu := adjusted_lt ht h
  calc
    A.entry t h e u v ≤ (A.fiber u v).cyclic t h := by
      change A.entry t h e u v ≤ ∑ b, A.entry t h b u v
      rw [Fintype.sum_bool]
      cases e <;> omega
    _ = (A.fiber u v).cyclic (adjusted A.q t h) false := Block.cyclic_adjusted _ _ _
    _ ≤ m := by
      change (∑ b, A.entry (adjusted A.q t h) false b u v) ≤ m
      rw [Fintype.sum_bool]
      have h₀ := hm _ hu false u v
      have h₁ := hm _ hu true u v
      have h₂ := ha.zero hu false u v
      omega

variable [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

theorem Deterministic.heavy_eq {A : Labeled α β} (ha : A.Deterministic)
    {t : ℕ} (ht : t < A.q) (h : Bool) :
    A.heavy t h = ∑ u, ∑ v, repeated ((A.fiber u v).cyclic t h) := by
  simp_rw [ha.cyclic_entry ht h _ _ repeated (by decide)]
  unfold heavy heavyRow
  simp_rw [sum_comm (s := (univ : Finset β)) (t := (univ : Finset Bool))]
  rw [sum_comm]

theorem Deterministic.heavy_adjusted {A : Labeled α β} (ha : A.Deterministic)
    {t : ℕ} (ht : t < A.q) (h : Bool) :
    A.heavy t h = A.heavy (adjusted A.q t h) false := by
  rw [ha.heavy_eq ht, ha.heavy_eq (adjusted_lt ht h)]
  refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
  exact congrArg repeated (Block.cyclic_adjusted (A.fiber u v) t h)

theorem heavy_join_le {A : Labeled α β} (ha : A.Deterministic)
    (B : Labeled γ δ) {t : ℕ} (ht : t < A.q) (s : ℕ) (h : Bool)
    {b d : ℝ} (hb : ∀ z, (B.cyclic s z : ℝ) ≤ b) (hd : ∀ z, (B.heavy s z : ℝ) ≤ d) :
    ((A.join B).heavy (t + A.q*s) h : ℝ) ≤
      (A.heavy t h : ℝ) * b + (A.cyclic t h : ℝ) * d := by
  have H := Nat.cast_le (α := ℝ) |>.mpr (heavy_join ha B ht s h)
  refine H.trans ?_
  simp only [Block.cyclic, Nat.cast_sum] at hb
  simp only [heavy, Nat.cast_sum] at hd
  simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, heavy, Block.cyclic, sum_mul,
    ← sum_add_distrib]
  exact sum_le_sum fun z _ ↦
    add_le_add (mul_le_mul_of_nonneg_left (hb z) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (hd z) (Nat.cast_nonneg _))

/-- Simultaneous bounds with n common restricted positions and at most
r distinct graphs below the common cut. -/
structure Profile (A : Labeled α β) (ε : ℝ) (n r : ℕ) : Prop where
  det : A.Deterministic
  edge : A.EdgeBound ((2^16)^n)
  records : #A.graphs ≤ r
  flat : ∀ t < A.q, ∀ h,
    (1-ε)^n * A.mean ≤ (A.cyclic t h : ℝ) ∧
      (A.cyclic t h : ℝ) ≤ (1+ε)^n * A.mean
  repeats : ∀ t < A.q, ∀ h,
    (A.heavy t h : ℝ) ≤ n * ε * ((1+ε)^n * A.mean)

theorem profile_free {A : Labeled α β} (ε : ℝ)
    (hf : A.left = range A.q ∨ A.right = range A.q) (ha : A.FixedSide) :
    A.Profile ε 0 A.q where
  det := ha.deterministic
  edge := by simpa using ha.edgeBound
  records := A.card_graphs_le_radix
  flat t ht h := by simp [A.free_flat hf ht h]
  repeats t ht h := by simp [ha.heavy_eq_zero ht h]

/-- The ordinary (input-zero) finite-digit hypotheses extend to
both input states, including target zero. -/
theorem profile_restricted {A : Labeled α β} {ε₀ ε : ℝ} (h₀ : 0 ≤ ε₀) (hle : ε₀ ≤ ε)
    (ha : A.Deterministic)
    (he : ∀ t < A.q, ∀ e u v, A.entry t false e u v ≤ 2^16)
    (hf : ∀ t < A.q, |(A.cyclic t false : ℝ) - A.mean| ≤ ε₀ * A.mean)
    (hr : ∀ t < A.q, (A.heavy t false : ℝ) ≤ ε₀ * A.mean) :
    A.Profile ε 1 (#A.rows * (#A.rows * 2)) where
  det := ha
  edge := by simpa only [pow_one] using ha.edgeBound he
  records := A.card_graphs_le_rows
  flat t ht h := by
    rw [Block.cyclic_adjusted]
    have H := abs_le.mp (hf _ (adjusted_lt ht h))
    have hm := mul_le_mul_of_nonneg_right hle A.mean_nonneg
    simp only [pow_one]
    constructor <;> linarith
  repeats t ht h := by
    rw [ha.heavy_adjusted ht, Nat.cast_one, one_mul, pow_one]
    have hε := h₀.trans hle
    refine (hr _ (adjusted_lt ht h)).trans ?_
    exact mul_le_mul hle (le_mul_of_one_le_left A.mean_nonneg (by linarith))
      A.mean_nonneg hε

theorem Profile.join {A : Labeled α β} {B : Labeled γ δ}
    {ε : ℝ} {n m r s : ℕ} (ha : A.Profile ε n r) (hb : B.Profile ε m s)
    (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) : (A.join B).Profile ε (n+m) (r*s) where
  det := ha.det.join hb.det
  edge := by rw [pow_add]; exact ha.edge.join hb.edge ha.det
  records := (A.card_graphs_join B).trans (Nat.mul_le_mul ha.records hb.records)
  flat k hk h := by
    have ht := Nat.mod_lt k A.pos
    have hs : k / A.q < B.q := (Nat.div_lt_iff_lt_mul A.pos).mpr (by
      rw [Nat.mul_comm]
      exact hk)
    have H := A.toBlock.cyclic_join_between B.toBlock ht (k/A.q) h (hb.flat _ hs)
    rw [Nat.mod_add_div] at H
    have Hl := (mul_le_mul_of_nonneg_right (ha.flat _ ht h).1
      (mul_nonneg (pow_nonneg (sub_nonneg.mpr h₁) m) B.mean_nonneg)).trans H.1
    have Hu := H.2.trans (mul_le_mul_of_nonneg_right (ha.flat _ ht h).2
      (mul_nonneg (pow_nonneg (by linarith : 0 ≤ 1+ε) m) B.mean_nonneg))
    change (1-ε)^(n+m) * (A.toBlock.join B.toBlock).mean ≤ _ ∧
      _ ≤ (1+ε)^(n+m) * (A.toBlock.join B.toBlock).mean
    rw [Block.mean_join, pow_add, pow_add, mul_mul_mul_comm _ _ A.mean,
      mul_mul_mul_comm _ _ A.mean]
    exact ⟨Hl, Hu⟩
  repeats k hk h := by
    have ht := Nat.mod_lt k A.pos
    have hs : k / A.q < B.q := (Nat.div_lt_iff_lt_mul A.pos).mpr (by
      rw [Nat.mul_comm]
      exact hk)
    have H := heavy_join_le ha.det B ht (k/A.q) h
      (fun z ↦ (hb.flat _ hs z).2) (hb.repeats _ hs)
    rw [Nat.mod_add_div] at H
    have hB := mul_nonneg (pow_nonneg (by linarith : 0 ≤ 1+ε) m) B.mean_nonneg
    refine H.trans ((add_le_add
      (mul_le_mul_of_nonneg_right (ha.repeats _ ht h) hB)
      (mul_le_mul_of_nonneg_right (ha.flat _ ht h).2
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) h₀) hB))).trans_eq ?_)
    change _ = ((n+m : ℕ) : ℝ) * ε * ((1+ε)^(n+m) * (A.toBlock.join B.toBlock).mean)
    rw [Block.mean_join, pow_add, Nat.cast_add]
    ring

end Labeled
end Erdos66.Digit
end
end
end F57
section F58


/-! The same product rule controls conditional degrees and loops, with
arbitrary separate predicates on the two labels in each position. -/

section

open Finset
open scoped Classical

noncomputable section
namespace Erdos66.Digit.Labeled

variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

/-- Weighted enumeration by actual ordered digit pairs equals weighted
enumeration by the table of label multiplicities. -/
theorem weighted_entries {R : Type*} [CommSemiring R]
    (A : Labeled α β) (t : ℕ) (h e : Bool) (w : α → β → R) :
    (∑ u, ∑ v, w u v * (A.entry t h e u v : R)) =
      ∑ p ∈ A.pairs t h e, w (A.l p.1) (A.r p.2) := by
  have H : (∑ z : α × β, ∑ p ∈ A.pairs t h e with (A.l p.1, A.r p.2) = z, w z.1 z.2) =
      ∑ p ∈ A.pairs t h e, w (A.l p.1) (A.r p.2) := by
    simp only [sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun p _ ↦ by simp
  rw [Fintype.sum_prod_type] at H
  rw [← H]
  refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
  rw [entry_eq, sum_const, nsmul_eq_mul, mul_comm]

def rowTally (A : Labeled α β) (P : α → β → Prop) (t : ℕ) (h e : Bool) :=
  ∑ u, ∑ v, if P u v then A.entry t h e u v else 0

def tally (A : Labeled α β) (P : α → β → Prop) (t : ℕ) (h : Bool) :=
  ∑ e, A.rowTally P t h e

theorem rowTally_card (A : Labeled α β) (P : α → β → Prop) (t : ℕ) (h e : Bool) :
    A.rowTally P t h e = #((A.pairs t h e).filter (fun p ↦ P (A.l p.1) (A.r p.2))) := by
  have H := A.weighted_entries t h e (fun u v ↦ if P u v then (1 : ℕ) else 0)
  simpa only [rowTally, ite_mul, one_mul, zero_mul, Nat.cast_id, sum_boole] using H

theorem rowTally_le (A : Labeled α β) (P : α → β → Prop) (t : ℕ) (h e : Bool) :
    A.rowTally P t h e ≤ #(A.pairs t h e) := by
  rw [rowTally_card]
  exact card_filter_le _ _

theorem tally_le (A : Labeled α β) (P : α → β → Prop) (t : ℕ) (h : Bool) :
    A.tally P t h ≤ A.cyclic t h :=
  sum_le_sum fun e _ ↦ rowTally_le A P t h e

theorem rowTally_tally (A : Labeled α β) (P : α → β → Prop) (t : ℕ) (h e : Bool) :
    A.rowTally P t h e ≤ A.tally P t h := by
  unfold tally
  rw [Fintype.sum_bool]
  cases e <;> omega

theorem rowTally_join (A : Labeled α β) (B : Labeled γ δ) (P : α → β → Prop)
    (Q : γ → δ → Prop) {t : ℕ} (ht : t < A.q) (s : ℕ) (h e : Bool) :
    (A.join B).rowTally (fun u v ↦ P u.1 v.1 ∧ Q u.2 v.2) (t+A.q*s) h e =
      ∑ z, A.rowTally P t h z * B.rowTally Q s z e := by
  have H (p : α × γ) (r : β × δ) :
      (@ite ℕ (P p.1 r.1 ∧ Q p.2 r.2) (Classical.propDecidable _)
        ((A.join B).entry (t + A.q*s) h e p r) 0) =
        ∑ z, ((if P p.1 r.1 then A.entry t h z p.1 r.1 else 0) *
          (if Q p.2 r.2 then B.entry s z e p.2 r.2 else 0)) := by
    rw [A.entry_join B ht]
    by_cases hp : P p.1 r.1 <;> by_cases hr : Q p.2 r.2 <;> simp [hp, hr, compose]
  unfold rowTally
  simp_rw [H, sum_comm (s := (univ : Finset (β × δ))) (t := (univ : Finset Bool))]
  rw [sum_comm]
  exact sum_congr rfl fun z _ ↦
    sum_pairs_product (fun u v ↦ if P u v then A.entry t h z u v else 0)
      (fun w r ↦ if Q w r then B.entry s z e w r else 0)

theorem tally_join (A : Labeled α β) (B : Labeled γ δ) (P : α → β → Prop)
    (Q : γ → δ → Prop) {t : ℕ} (ht : t < A.q) (s : ℕ) (h : Bool) :
    (A.join B).tally (fun u v ↦ P u.1 v.1 ∧ Q u.2 v.2) (t+A.q*s) h =
      ∑ z, A.rowTally P t h z * B.tally Q s z := by
  unfold tally
  simp_rw [A.rowTally_join B P Q ht, mul_sum]
  rw [sum_comm]

def LocalBound (A : Labeled α β) (P : α → β → Prop) (M : ℝ) : Prop :=
  ∀ t < A.q, ∀ h, (A.tally P t h : ℝ) ≤ M

theorem LocalBound.join {A : Labeled α β} {B : Labeled γ δ} {P : α → β → Prop}
    {Q : γ → δ → Prop} {M N : ℝ}
    (ha : A.LocalBound P M) (hb : B.LocalBound Q N) :
    (A.join B).LocalBound (fun u v ↦ P u.1 v.1 ∧ Q u.2 v.2) (M*N) := by
  intro k hk h
  have ht := Nat.mod_lt k A.pos
  have hs : k / A.q < B.q := (Nat.div_lt_iff_lt_mul A.pos).mpr (by
    rw [Nat.mul_comm]
    exact hk)
  have hN := (Nat.cast_nonneg (α := ℝ) _).trans (hb _ hs false)
  have H := A.tally_join B P Q ht (k/A.q) h
  rw [Nat.mod_add_div] at H
  rw [H, Nat.cast_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ha _ ht h) hN)
  rw [tally, Nat.cast_sum, sum_mul]
  refine sum_le_sum fun z _ ↦ ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (hb _ hs z) (Nat.cast_nonneg _)

/-- Per output state, the equal-value condition leaves at most one
ordered pair. There may be a different one for the other output bit. -/
theorem bound_diagonal (A : Labeled α β) (P : α → β → Prop)
    (he : ∀ x ∈ A.left, ∀ y ∈ A.right, P (A.l x) (A.r y) → x = y) :
    A.LocalBound P 2 := by
  intro t _ h
  have H (e : Bool) : A.rowTally P t h e ≤ 1 := by
    rw [rowTally_card, card_le_one]
    rintro ⟨x,y⟩ hp ⟨z,w⟩ hp'
    obtain ⟨hp, hxy⟩ := mem_filter.mp hp
    obtain ⟨hp', hzw⟩ := mem_filter.mp hp'
    obtain ⟨⟨hx, hy⟩, hs⟩ := Block.mem_pairs.mp hp
    obtain ⟨⟨hz, hw⟩, hs'⟩ := Block.mem_pairs.mp hp'
    have h₁ := he _ hx _ hy hxy
    have h₂ := he _ hz _ hw hzw
    exact Prod.ext (by omega) (by omega)
  rw [tally, Fintype.sum_bool]
  exact_mod_cast (show A.rowTally P t h true + A.rowTally P t h false ≤ 2 from
    Nat.add_le_add (H true) (H false))

theorem bound_unique (A : Labeled α β) (P : α → β → Prop)
    (hu : ∀ x ∈ A.left, ∀ y ∈ A.right, ∀ z ∈ A.left, ∀ w ∈ A.right,
      P (A.l x) (A.r y) → P (A.l z) (A.r w) → x = z ∨ y = w) :
    A.LocalBound P 1 := by
  intro t _ h
  let S := fun e ↦ (A.pairs t h e).filter (fun p ↦ P (A.l p.1) (A.r p.2))
  have H {e e' : Bool} {p p' : ℕ × ℕ} (hp : p ∈ S e) (hp' : p' ∈ S e') :
      p = p' ∧ e = e' := by
    obtain ⟨hp, hxy⟩ := mem_filter.mp hp
    obtain ⟨hp', hzw⟩ := mem_filter.mp hp'
    obtain ⟨⟨hx, hy⟩, hs⟩ := Block.mem_pairs.mp hp
    obtain ⟨⟨hz, hw⟩, hs'⟩ := Block.mem_pairs.mp hp'
    rcases hu _ hx _ hy _ hz _ hw hxy hzw with h₁ | h₂
    · rw [h₁] at hs
      have H := free_unique (A.right_lt _ hy) (A.right_lt _ hw) hs hs'
      exact ⟨Prod.ext h₁ H.1, H.2⟩
    · rw [Nat.add_comm p.1, h₂] at hs
      rw [Nat.add_comm p'.1] at hs'
      have H := free_unique (A.left_lt _ hx) (A.left_lt _ hz) hs hs'
      exact ⟨Prod.ext H.1 h₂, H.2⟩
  have hd : Disjoint (S true) (S false) := by
    rw [disjoint_left]
    intro p hp hp'
    cases (H hp hp').2
  have hc : #(S true ∪ S false) ≤ 1 := by
    rw [card_le_one]
    intro p hp p' hp'
    rcases mem_union.mp hp with hp | hp <;> rcases mem_union.mp hp' with hp' | hp' <;>
      exact (H hp hp').1
  rw [card_union_of_disjoint hd] at hc
  rw [tally, Fintype.sum_bool, rowTally_card, rowTally_card]
  exact_mod_cast hc

theorem bound_left (A : Labeled α β) (hi : Set.InjOn A.l A.left) (u : α) :
    A.LocalBound (fun x _ ↦ x = u) 1 :=
  A.bound_unique _ fun _ hx _ _ _ hz _ _ h₁ h₂ ↦ Or.inl (hi hx hz (h₁.trans h₂.symm))

theorem bound_right (A : Labeled α β) (hi : Set.InjOn A.r A.right) (v : β) :
    A.LocalBound (fun _ y ↦ y = v) 1 :=
  A.bound_unique _ fun _ _ _ hy _ _ _ hw h₁ h₂ ↦ Or.inr (hi hy hw (h₁.trans h₂.symm))

theorem bound_of_cyclic (A : Labeled α β) (P : α → β → Prop) {M : ℝ}
    (hb : ∀ t < A.q, ∀ h, (A.cyclic t h : ℝ) ≤ M) : A.LocalBound P M := by
  intro t ht h
  exact (Nat.cast_le.mpr (A.tally_le P t h)).trans (hb t ht h)

end Erdos66.Digit.Labeled
end
end
end F58
section F59


/-! Finite probability spaces and the weighted subset estimate used in §§6–7. -/

section

open Finset
open scoped Classical

noncomputable section

namespace Erdos66

variable {α V Ω : Type*}

/-- Bound the sum by reindexing over the image and adding nonnegative terms. -/
theorem sum_le_via_image {ι β : Type*} [DecidableEq β]
    {s : Finset ι} {t : Finset β} {f : ι → ℝ} {g : β → ℝ} (e : ι → β)
    (hi : Set.InjOn e s) (ht : s.image e ⊆ t) (h : ∀ i ∈ s, f i ≤ g (e i))
    (hg : ∀ a ∈ t, a ∉ s.image e → 0 ≤ g a) :
    ∑ i ∈ s, f i ≤ ∑ a ∈ t, g a := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ht hg)
  rw [sum_image hi]
  exact sum_le_sum h

/-- Sum over incidences in the two orders. -/
theorem incidence_sum {S : Finset V} {G : Finset (Finset V)}
    (hG : ∀ e ∈ G, e ⊆ S) (f : Finset V → ℝ) :
    (∑ v ∈ S, ∑ e ∈ G with v ∈ e, f e) =
      ∑ e ∈ G, (e.card : ℝ) * f e := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun e he ↦ ?_
  rw [← sum_filter]
  have h : S.filter (· ∈ e) = e := by
    ext x
    exact mem_filter.trans ⟨And.right, fun hx ↦ ⟨hG e he hx, hx⟩⟩
  rw [h, sum_const, nsmul_eq_mul]

/-- The elementary symmetric sum of order k is at most the kth power sum
of all ordered words divided by the number of permutations. -/
theorem sum_prod_powersetCard_le (S : Finset α) (p : α → ℝ)
    (hp : ∀ v ∈ S, 0 ≤ p v) (k : ℕ) :
    (∑ e ∈ S.powersetCard k, ∏ v ∈ e, p v) ≤
      (∑ v ∈ S, p v) ^ k / (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ((k : ℝ) + 1) * (∑ e ∈ S.powersetCard (k+1), ∏ v ∈ e, p v) ≤
        (∑ v ∈ S, p v) * ∑ e ∈ S.powersetCard k, ∏ v ∈ e, p v := by
      calc
        _ = ∑ e ∈ S.powersetCard (k+1), (e.card : ℝ) * ∏ v ∈ e, p v := by
          rw [mul_sum]
          exact sum_congr rfl fun e he ↦ by rw [(mem_powersetCard.mp he).2, Nat.cast_add,
            Nat.cast_one]
        _ = ∑ v ∈ S, ∑ e ∈ S.powersetCard (k+1) with v ∈ e, ∏ u ∈ e, p u :=
          (incidence_sum (fun _ he ↦ (mem_powersetCard.mp he).1) _).symm
        _ ≤ _ := by
          rw [sum_mul]
          refine sum_le_sum fun v hv ↦ ?_
          rw [mul_sum]
          refine sum_le_via_image (fun e : Finset α ↦ e.erase v) ?_ ?_ ?_ ?_
          · intro e he e' he' heq
            have hve := (mem_filter.mp he).2
            have hve' := (mem_filter.mp he').2
            change e.erase v = e'.erase v at heq
            rw [← insert_erase hve, ← insert_erase hve', heq]
          · refine image_subset_iff.mpr fun e he ↦ ?_
            obtain ⟨heS, hv'⟩ := mem_filter.mp he
            obtain ⟨hs, hc⟩ := mem_powersetCard.mp heS
            exact mem_powersetCard.mpr ⟨(erase_subset _ _).trans hs, by
              rw [card_erase_of_mem hv', hc, Nat.add_sub_cancel]⟩
          · intro e he
            exact (mul_prod_erase e p (mem_filter.mp he).2).symm.le
          · intro e he _
            exact mul_nonneg (hp _ hv) (prod_nonneg fun u hu ↦ hp _ ((mem_powersetCard.mp he).1 hu))
    have hb := hstep.trans (mul_le_mul_of_nonneg_left ih (sum_nonneg hp))
    rw [← mul_div_assoc, ← pow_succ'] at hb
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_mul_eq_div_div_swap]
    exact (le_div_iff₀' (by positivity : (0 : ℝ) < ↑k + 1)).mpr hb

/-- The total weight of outcomes in an event. -/
def eventMass (s : Finset Ω) (w : Ω → ℝ) (E : Ω → Prop) : ℝ :=
  ∑ ω ∈ s with E ω, w ω

theorem eventMass_mono {s : Finset Ω} {w : Ω → ℝ} (hw : ∀ ω ∈ s, 0 ≤ w ω)
    {E F : Ω → Prop} (h : ∀ ω ∈ s, E ω → F ω) :
    eventMass s w E ≤ eventMass s w F := by
  unfold eventMass
  exact sum_le_sum_of_subset_of_nonneg
    (monotone_filter_right _ h) fun ω hω _ ↦ hw ω (mem_filter.mp hω).1

theorem eventMass_union_bound {s : Finset Ω} {w : Ω → ℝ} (hw : ∀ ω ∈ s, 0 ≤ w ω)
    (T : Finset α) (E : α → Ω → Prop) :
    eventMass s w (fun ω ↦ ∃ i ∈ T, E i ω) ≤ ∑ i ∈ T, eventMass s w (E i) := by
  unfold eventMass
  simp only [sum_filter]
  rw [sum_comm (s := T)]
  refine sum_le_sum fun ω hω ↦ ?_
  have h0 : ∀ i ∈ T, 0 ≤ if E i ω then w ω else 0 := by
    intro i _
    split_ifs
    · exact hw ω hω
    · exact le_rfl
  split_ifs with h
  · obtain ⟨i, hi, hi'⟩ := h
    simpa only [hi', ↓reduceIte] using single_le_sum h0 hi
  · exact sum_nonneg h0

theorem eventMass_or {s : Finset Ω} {w : Ω → ℝ} (hw : ∀ ω ∈ s, 0 ≤ w ω)
    (E F : Ω → Prop) :
    eventMass s w (fun ω ↦ E ω ∨ F ω) ≤ eventMass s w E + eventMass s w F := by
  unfold eventMass
  simp only [sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun ω hω ↦ ?_
  have h := hw ω hω
  by_cases hE : E ω <;> by_cases hF : F ω <;> simp [hE, hF, h]

/-- Independence is only needed for simultaneous inclusions on the finite carrier U. -/
structure SelectionLaw (s : Finset Ω) (w : Ω → ℝ) (chosen : Ω → Finset V)
    (U : Finset V) (p : V → ℝ) : Prop where
  nonneg : ∀ ω ∈ s, 0 ≤ w ω
  prob_nonneg : ∀ v ∈ U, 0 ≤ p v
  joint : ∀ T ⊆ U, (∑ ω ∈ s with T ⊆ chosen ω, w ω) = ∏ v ∈ T, p v

end Erdos66
end
end
end F59
section F60


/-! Discrete arcsine weights for an endpoint-safe proof of the last
convolution limit.  The kernel b(n) is the central binomial coefficient
divided by 4^n. Only the recurrence and Wallis inequalities are used. -/

section

open Finset Real
open scoped Classical

noncomputable section
namespace Erdos66.Arcsine

def b : ℕ → ℝ
  | 0 => 1
  | n+1 => ((2*(n : ℝ) + 1) / (2*n + 2)) * b n

@[simp] theorem b_zero : b 0 = 1 := rfl

theorem step (n : ℕ) : ((n : ℝ) + 1) * b (n+1) = ((n : ℝ) + 1/2) * b n := by
  rw [b]
  field_simp

theorem pos (n : ℕ) : 0 < b n := by
  induction n with
  | zero => exact one_pos
  | succ n ih => rw [b]; exact mul_pos (by positivity) ih

theorem anti : Antitone b := by
  apply antitone_nat_of_succ_le
  intro n
  rw [b]
  exact mul_le_of_le_one_left (pos n).le
    ((div_le_one (by positivity)).mpr (by linarith))

theorem partial_sum (n : ℕ) : ∑ x ∈ range n, b x = 2 * n * b n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    linarith [step n]

theorem weighted_left (n : ℕ) :
    ∑ p ∈ antidiagonal (n+1), (p.1 : ℝ) * b p.1 * b p.2 =
      ∑ p ∈ antidiagonal n, ((p.1 : ℝ) + 1/2) * b p.1 * b p.2 := by
  rw [Finset.Nat.sum_antidiagonal_succ]
  simp [step]

theorem weighted_right (n : ℕ) :
    ∑ p ∈ antidiagonal (n+1), (p.2 : ℝ) * b p.2 * b p.1 =
      ∑ p ∈ antidiagonal n, ((p.2 : ℝ) + 1/2) * b p.2 * b p.1 := by
  rw [Finset.Nat.sum_antidiagonal_succ']
  simp [step]

/-- An exact unit mass on every antidiagonal, including zero. -/
theorem convolution (n : ℕ) : ∑ p ∈ antidiagonal n, b p.1 * b p.2 = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := congrArg₂ (· + ·) (weighted_left n) (weighted_right n)
    rw [← sum_add_distrib, ← sum_add_distrib] at h
    apply mul_left_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0)
    calc
      _ = ∑ p ∈ antidiagonal (n+1), ((p.1 : ℝ) * b p.1 * b p.2 +
            (p.2 : ℝ) * b p.2 * b p.1) := by
        rw [mul_sum]
        refine sum_congr rfl fun p hp ↦ ?_
        have h₁ : (p.1 : ℝ) + p.2 = (n : ℝ) + 1 := by
          exact_mod_cast HasAntidiagonal.mem_antidiagonal.mp hp
        rw [← h₁]
        ring
      _ = _ := h
      _ = ((n : ℝ) + 1) * ∑ p ∈ antidiagonal n, b p.1 * b p.2 := by
        rw [mul_sum]
        refine sum_congr rfl fun p hp ↦ ?_
        have h₁ : (p.1 : ℝ) + p.2 = n := by exact_mod_cast HasAntidiagonal.mem_antidiagonal.mp hp
        rw [← h₁]
        ring
      _ = _ := by rw [ih]

theorem wallis_identity (n : ℕ) : Wallis.W n * (2*(n : ℝ)+1) * b n ^ 2 = 1 := by
  induction n with
  | zero => simp [Wallis.W]
  | succ n ih =>
    rw [Wallis.W_succ, Nat.cast_succ, b]
    refine Eq.trans ?_ ih
    field_simp
    ring

theorem lower (n : ℕ) : 1 ≤ π * ((n : ℝ) + 1) * b n ^ 2 := by
  calc
    (1 : ℝ) = _ := (wallis_identity n).symm
    _ ≤ π * ((n : ℝ) + 1) * b n ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have h := mul_le_mul_of_nonneg_right (Wallis.W_le n)
        (by positivity : (0 : ℝ) ≤ 2*n + 1)
      linarith [pi_pos]

theorem upper (n : ℕ) : π * n * b n ^ 2 ≤ 1 := by
  refine le_trans ?_ (wallis_identity n).le
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Wallis.le_W n)
    (by positivity : (0 : ℝ) ≤ 2*n + 1))
  field_simp
  nlinarith

theorem coarse (n : ℕ) : (n : ℝ) * b n ^ 2 ≤ 1 := by
  have h : (1 : ℝ) ≤ π := by linarith [two_le_pi]
  exact le_trans (by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) h) (upper n)

/-- A cutoff m with m K² ≤ n-m costs at most 2/K on either side. -/
theorem tail_scale {m r K : ℕ} (h : K^2 * m ≤ r) :
    (K : ℝ) * (m * b m * b r) ≤ 1 := by
  have h₁ : (K : ℝ)^2 * m ≤ r := by exact_mod_cast h
  have h₂ : ((K : ℝ)^2 * m) * b r ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)).trans (coarse r)
  have h₃ := mul_le_mul (coarse m) h₂ (by positivity) (by norm_num)
  refine le_of_sq_le_sq ?_ zero_le_one
  calc
    _ = ((m : ℝ) * b m ^ 2) * (((K : ℝ)^2 * m) * b r ^ 2) := by ring
    _ ≤ 1 * (1 : ℝ) := h₃
    _ = (1 : ℝ)^2 := (sq _).symm

theorem left_tail {m n K : ℕ} (hk : 0 < K) (h : (K^2 + 1)*m ≤ n) :
    ∑ p ∈ antidiagonal n, (if p.1 < m then b p.1 * b p.2 else 0) ≤ 2 / (K : ℝ) := by
  have hkr : (0 : ℝ) < K := by exact_mod_cast hk
  have h' : K^2 * m ≤ n - m := by rw [add_mul, one_mul] at h; omega
  rw [← sum_filter]
  calc
    _ ≤ ∑ x ∈ range m, b x * b (n-m) := by
      refine sum_le_via_image Prod.fst ?_ ?_ ?_ ?_
      · rintro ⟨a,b⟩ hab ⟨u,v⟩ huv he
        simp only [mem_coe, mem_filter, HasAntidiagonal.mem_antidiagonal] at hab huv
        simp only [Prod.mk.injEq]
        dsimp at he
        omega
      · exact image_subset_iff.mpr fun p hp ↦ mem_range.mpr (mem_filter.mp hp).2
      · intro p hp
        simp only [mem_filter, HasAntidiagonal.mem_antidiagonal] at hp
        exact mul_le_mul_of_nonneg_left (anti (by omega)) (pos _).le
      · exact fun x _ _ ↦ mul_nonneg (pos x).le (pos _).le
    _ ≤ _ := by
      rw [← sum_mul, partial_sum, le_div_iff₀ hkr]
      linarith [tail_scale h']

theorem right_tail {m n K : ℕ} (hk : 0 < K) (h : (K^2 + 1)*m ≤ n) :
    ∑ p ∈ antidiagonal n, (if p.2 < m then b p.1 * b p.2 else 0) ≤ 2 / (K : ℝ) := by
  rw [← Finset.Nat.sum_antidiagonal_swap]
  simpa [mul_comm] using left_tail hk h

theorem central_mass {m n K : ℕ} (hk : 0 < K) (h : (K^2 + 1)*m ≤ n) :
    1 - 4 / (K : ℝ) ≤
      ∑ p ∈ antidiagonal n, if m ≤ p.1 ∧ m ≤ p.2 then b p.1 * b p.2 else 0 := by
  have he := add_le_add (left_tail hk h) (right_tail hk h)
  rw [← sum_add_distrib] at he
  rw [← convolution n]
  have h4 : 4 / (K : ℝ) = 2 / (K : ℝ) + 2 / (K : ℝ) := by ring
  rw [h4]
  refine (sub_le_sub_left he _).trans ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun p _ ↦ ?_
  have hp := mul_nonneg (pos p.1).le (pos p.2).le
  split_ifs <;> first | omega | linarith

end Erdos66.Arcsine
end
end
end F60
section F61


/-! Ordered counts, the diagonal correction, and the original quantifiers. -/

section

open Finset Filter
open scoped Topology Classical

namespace Erdos66

theorem ordered_eq_ncard (A : Set ℕ) (n : ℕ) :
    ((antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card =
      {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = n}.ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [mem_coe, mem_filter, HasAntidiagonal.mem_antidiagonal, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ ⟨h.2.1, h.2.2, h.1⟩, fun h ↦ ⟨h.2.2, h.1, h.2.1⟩⟩

theorem ordered_eq_convolution (A : Set ℕ) (n : ℕ) :
    ((antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card =
    ∑ p ∈ antidiagonal n, A.indicator (fun _ ↦ (1 : ℕ)) p.1 *
      A.indicator (fun _ ↦ (1 : ℕ)) p.2 := by
  rw [card_eq_sum_ones, sum_filter]
  refine sum_congr rfl fun p _ ↦ ?_
  by_cases ha : p.1 ∈ A <;> by_cases hb : p.2 ∈ A <;> simp [ha, hb]

theorem unordered_correction (A : Set ℕ) (n : ℕ) :
    2 * ((antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2)).card =
      ((antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card +
        ((antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 = p.2)).card := by
  let S := (antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)
  let U := (antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2)
  let V := (antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.2 ≤ p.1)
  let D := (antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 = p.2)
  have he : U.card = V.card := by
    apply card_equiv (Equiv.prodComm ℕ ℕ)
    rintro ⟨a, b⟩
    simp [U, V, add_comm, and_left_comm]
  have hu : U ∪ V = S := by
    ext p
    simp only [U, V, S, mem_union, mem_filter]
    grind
  have hi : U ∩ V = D := by
    ext p
    simp only [U, V, D, mem_inter, mem_filter]
    grind
  change 2 * U.card = S.card + D.card
  rw [two_mul, ← hu, ← hi, card_union_add_card_inter, he]

theorem diagonal_le_one (A : Set ℕ) (n : ℕ) :
    ((antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 = p.2)).card ≤ 1 := by
  rw [card_le_one]
  rintro ⟨x,y⟩ h ⟨u,v⟩ k
  simp only [mem_filter, HasAntidiagonal.mem_antidiagonal] at h k
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

theorem tendsto_log_nat : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem unordered_of_ordered {A : Set ℕ} {c : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
      (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) / Real.log n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
      (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2)).card : ℝ) / Real.log n)
      atTop (𝓝 (c / 2)) := by
  let D (n : ℕ) := ((antidiagonal n).filter
    (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 = p.2)).card
  have hd : Tendsto (fun n : ℕ ↦ (D n : ℝ) / Real.log n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_log_nat) ?_ ?_
    · filter_upwards [tendsto_log_nat.eventually (eventually_ge_atTop 0)] with n hn
      exact div_nonneg (Nat.cast_nonneg _) hn
    · filter_upwards [tendsto_log_nat.eventually (eventually_ge_atTop 0)] with n hn
      exact div_le_div_of_nonneg_right (by exact_mod_cast diagonal_le_one A n) hn
  have hsum := (h.add hd).div_const 2
  rw [add_zero] at hsum
  refine hsum.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp [D]
  rw [← add_div, ← Nat.cast_add, ← unordered_correction, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem prescribed_unordered_of_prescribed_ordered
    (h : ∀ c : ℝ, 0 < c → ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧
      Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
        (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) / Real.log n) atTop (𝓝 c))
    (c : ℝ) (hc : 0 < c) :
    ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧
      Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
        (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2)).card : ℝ) / Real.log n) atTop (𝓝 c) := by
  obtain ⟨A, ha, hA⟩ := h (2*c) (mul_pos two_pos hc)
  exact ⟨A, ha, by simpa using unordered_of_ordered hA⟩

theorem positive_limit_of_prescribed
    (h : ∀ c : ℝ, 0 < c → ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧
      Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
        (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) / Real.log n) atTop (𝓝 c)) :
    ∃ A : Set ℕ, ∃ c : ℝ, 0 < c ∧ (∀ a ∈ A, 0 < a) ∧
      Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
        (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) / Real.log n) atTop (𝓝 c) := by
  obtain ⟨A, ha, hA⟩ := h 1 one_pos
  exact ⟨A, 1, one_pos, ha, hA⟩

theorem original_of_prescribed
    (h : ∀ c : ℝ, 0 < c → ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧
      Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
        (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) / Real.log n) atTop (𝓝 c)) :
    ∃ (A : Set ℕ) (c : ℝ), c ≠ 0 ∧
      Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
        (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) / Real.log n) atTop (𝓝 c) := by
  obtain ⟨A, c, hc, _, hA⟩ := positive_limit_of_prescribed h
  exact ⟨A, c, hc.ne', hA⟩

end Erdos66
end
end F61
section F62


/-! The ideal weights of §§1, 6 and 8, including control of the omitted
ends of the antidiagonal. At zero the total division convention gives zero. -/

section
open Finset Real Filter
open scoped Topology Classical

noncomputable section
namespace Erdos66
open Arcsine

def weight (c : ℝ) (x : ℕ) : ℝ := √(c * log ((x : ℝ) + 2) / (π * x))

def ideal (c : ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ antidiagonal n, weight c p.1 * weight c p.2

@[simp] theorem weight_zero (c : ℝ) : weight c 0 = 0 := by simp [weight]
theorem weight_nonneg (c : ℝ) (x : ℕ) : 0 ≤ weight c x := sqrt_nonneg _

theorem weight_sq {c : ℝ} (hc : 0 < c) (x : ℕ) :
    weight c x ^ 2 = c * log ((x : ℝ) + 2) / (π * x) := by
  have hl : 0 ≤ log ((x : ℝ) + 2) := log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) x])
  exact sq_sqrt (by positivity)

theorem weight_lower {c : ℝ} (hc : 0 < c) {m x : ℕ} (hm : 0 < m) (hx : m ≤ x) :
    √(c * log ((m : ℝ) + 2)) * b x ≤ weight c x := by
  have hx0 : 0 < x := hm.trans_le hx
  have hl : 0 ≤ log ((m : ℝ) + 2) := log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have he := log_le_log (by positivity : 0 < (m : ℝ) + 2)
    (add_le_add_left (Nat.cast_le.mpr hx) 2)
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, sq_sqrt (by positivity), le_div_iff₀ (by positivity)]
  calc
    _ = c * log ((m : ℝ) + 2) * (π * x * b x ^ 2) := by ring
    _ ≤ c * log ((m : ℝ) + 2) := mul_le_of_le_one_right (by positivity) (upper x)
    _ ≤ _ := mul_le_mul_of_nonneg_left he hc.le

theorem weight_upper {c : ℝ} (hc : 0 < c) {x n : ℕ} (hx : x+1 ≤ n) :
    weight c (x+1) ≤ √(c * log ((n : ℝ) + 2)) * b x := by
  have hl : 0 ≤ log ((n : ℝ) + 2) := log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have he := log_le_log (by positivity : 0 < ((x+1 : ℕ) : ℝ) + 2)
    (add_le_add_left (Nat.cast_le.mpr hx) 2)
  apply (sqrt_le_left (mul_nonneg (sqrt_nonneg _) (pos x).le)).mpr
  rw [mul_pow, sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
  calc
    _ ≤ c * log ((n : ℝ) + 2) := mul_le_mul_of_nonneg_left he hc.le
    _ ≤ c * log ((n : ℝ) + 2) * (π * ((x : ℝ)+1) * b x ^ 2) :=
      le_mul_of_one_le_right (by positivity) (lower x)
    _ = _ := by rw [Nat.cast_succ]; ring

theorem ideal_shift (c : ℝ) (n : ℕ) :
    ideal c (n + 2) = ∑ p ∈ antidiagonal n, weight c (p.1+1) * weight c (p.2+1) := by
  rw [ideal, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
  simp

theorem shifted_product_le {c : ℝ} (hc : 0 < c) {p : ℕ × ℕ} {n : ℕ}
    (hp : p ∈ antidiagonal n) :
    weight c (p.1+1) * weight c (p.2+1) ≤
    (c * log (((n+2 : ℕ) : ℝ) + 2)) * (b p.1 * b p.2) := by
  have he := mem_antidiagonal.mp hp
  have h1 := weight_upper hc (by omega : p.1+1 ≤ n+2)
  have h2 := weight_upper hc (by omega : p.2+1 ≤ n+2)
  refine (mul_le_mul h1 h2 (weight_nonneg _ _) (mul_nonneg (sqrt_nonneg _) (pos _).le)).trans ?_
  rw [mul_mul_mul_comm, Real.mul_self_sqrt]
  exact mul_nonneg hc.le (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (n+2)]))

theorem ideal_upper {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 2 ≤ n) :
    ideal c n ≤ c * log ((n : ℝ) + 2) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [ideal_shift]
  refine (sum_le_sum fun _ hp ↦ shifted_product_le hc hp).trans ?_
  rw [← mul_sum, convolution, mul_one]

theorem ideal_lower {c : ℝ} (hc : 0 < c) {n m K : ℕ} (hk : 0 < K) (hm : 0 < m)
    (h : (K ^ 2 + 1) * m ≤ n) :
    c * log ((m : ℝ) + 2) * (1 - 4 / (K : ℝ)) ≤ ideal c n := by
  have hl : 0 ≤ log ((m : ℝ) + 2) := log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have h0 := mul_nonneg hc.le hl
  refine (mul_le_mul_of_nonneg_left (central_mass hk h) h0).trans ?_
  rw [mul_sum, ideal]
  refine sum_le_sum fun p _ ↦ ?_
  split_ifs with hp
  · have hh := mul_le_mul (weight_lower hc hm hp.1) (weight_lower hc hm hp.2)
      (mul_nonneg (sqrt_nonneg _) (pos _).le) (weight_nonneg _ _)
    rwa [mul_mul_mul_comm, Real.mul_self_sqrt h0] at hh
  · rw [mul_zero]
    exact mul_nonneg (weight_nonneg _ _) (weight_nonneg _ _)


theorem ideal_fixed_lower {c : ℝ} (hc : 0 < c) {n K : ℕ}
    (hk : 4 ≤ K) (hn : K^2 + 1 ≤ n) :
    c * (log n - log ((K^2+1 : ℕ) : ℝ)) * (1 - 4 / (K : ℝ)) ≤ ideal c n := by
  let d := K^2+1
  have hd : 0 < d := Nat.succ_pos _
  have hm : 0 < n / d := Nat.div_pos hn hd
  have hu : n ≤ d * (n/d + 2) := by
    rw [mul_add]
    have h := Nat.mod_add_div n d
    have h' := Nat.mod_lt n hd
    omega
  have hu' : (n : ℝ) ≤ (d : ℝ) * (((n/d : ℕ) : ℝ) + 2) := by exact_mod_cast hu
  have hl := log_le_log (show 0 < (n : ℝ) from by exact_mod_cast hd.trans_le hn) hu'
  rw [log_mul (by positivity) (by positivity)] at hl
  have hk' : (4 : ℝ) ≤ K := by exact_mod_cast hk
  have hk'' : 0 < (K : ℝ) := by linarith
  refine le_trans ?_ (ideal_lower hc (by omega : 0 < K) hm (Nat.mul_div_le n d))
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr ((div_le_one hk'').mpr hk'))
  apply mul_le_mul_of_nonneg_left _ hc.le
  change log n - log (d : ℝ) ≤ _
  linarith

theorem log_add_two_ratio :
    Tendsto (fun n : ℕ ↦ log ((n : ℝ) + 2) / log n) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ ↦ log ((n : ℝ) + 2) - log n) atTop (𝓝 0) :=
    (tendsto_log_comp_add_sub_log 2).comp tendsto_natCast_atTop_atTop
  have hh := (h.div_atTop tendsto_log_nat).add_const 1
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [tendsto_log_nat.eventually (eventually_gt_atTop 0)] with n hn
  rw [sub_div, div_self hn.ne', sub_add_cancel]

theorem tendsto_ideal {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ ideal c n / log n) atTop (𝓝 c) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hk : Tendsto (fun K : ℕ ↦ c * (1 - 4 / (K : ℝ))) atTop (𝓝 c) := by
      have h := (((tendsto_const_nhds (x := (4 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_sub 1).const_mul c
      simpa using h
    obtain ⟨K, hk4, hak⟩ :=
      ((eventually_ge_atTop (4 : ℕ)).and (hk.eventually (lt_mem_nhds ha))).exists
    let d : ℕ := K^2+1
    have hh : Tendsto (fun n : ℕ ↦ c * (1 - log d / log n) * (1 - 4 / (K : ℝ)))
        atTop (𝓝 (c * (1 - 4 / (K : ℝ)))) := by
      have h := ((((tendsto_const_nhds (x := log d)).div_atTop
        tendsto_log_nat).const_sub 1).const_mul c).mul_const (1 - 4 / (K : ℝ))
      simpa using h
    filter_upwards [hh.eventually (lt_mem_nhds hak), eventually_ge_atTop d,
      tendsto_log_nat.eventually (eventually_gt_atTop 0)] with n han hn hlog
    refine lt_of_lt_of_le han ?_
    refine le_trans ?_ (div_le_div_of_nonneg_right (ideal_fixed_lower hc hk4 hn) hlog.le)
    change c * (1 - log d / log n) * (1 - 4 / (K : ℝ)) ≤
      c * (log n - log d) * (1 - 4 / (K : ℝ)) / log n
    rw [show 1 - log d / log n = (log n - log d) / log n by
      rw [sub_div, div_self hlog.ne']]
    exact le_of_eq (by ring)
  · intro a ha
    have hh := log_add_two_ratio.const_mul c
    rw [mul_one] at hh
    filter_upwards [hh.eventually (gt_mem_nhds ha), eventually_ge_atTop (2 : ℕ),
      tendsto_log_nat.eventually (eventually_gt_atTop 0)] with n han hn hlog
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right (ideal_upper hc hn) hlog.le) ?_
    rwa [mul_div_assoc]

end Erdos66
end
end
end F62
section F63


/-! The two stages that can contain the larger summand. All intervals
are half-open. Neither the left endpoint nor the change of epoch is excluded. -/

section

open Finset Filter Real
open scoped Topology Classical
noncomputable section
namespace Erdos66

def conv (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ antidiagonal n, f p.1 * g p.2

def cut (f : ℕ → ℝ) (a b x : ℕ) : ℝ := if a ≤ x ∧ x < b then f x else 0

def memWeight (A : Set ℕ) (x : ℕ) : ℝ := if x ∈ A then 1 else 0

theorem conv_memWeight (A B : Set ℕ) (n : ℕ) :
    conv (memWeight A) (memWeight B) n =
      (((antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ B)).card : ℝ) := by
  rw [conv, card_eq_sum_ones, Nat.cast_sum, sum_filter]
  refine sum_congr rfl fun p _ ↦ ?_
  by_cases ha : p.1 ∈ A <;> by_cases hb : p.2 ∈ B <;> simp [memWeight, ha, hb]

theorem cut_memWeight (A : Set ℕ) (a b : ℕ) :
    cut (memWeight A) a b = memWeight (A ∩ Set.Ico a b) := by
  funext x
  by_cases h : a ≤ x ∧ x < b <;> simp [cut, memWeight, h]

theorem conv_comm (f g : ℕ → ℝ) (n : ℕ) : conv f g n = conv g f n := by
  unfold conv
  rw [← Finset.Nat.sum_antidiagonal_swap]
  exact sum_congr rfl fun p _ ↦ mul_comm _ _

theorem conv_nonneg {f g : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (n : ℕ) :
    0 ≤ conv f g n := sum_nonneg fun p _ ↦ mul_nonneg (hf p.1) (hg p.2)

theorem cut_nonneg {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) (a b x : ℕ) : 0 ≤ cut f a b x := by
  unfold cut
  split_ifs
  · exact hf x
  · exact le_rfl

theorem conv_cut_nonneg {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) (a b u v n : ℕ) :
    0 ≤ conv (cut f a b) (cut f u v) n :=
  conv_nonneg (cut_nonneg hf a b) (cut_nonneg hf u v) n

theorem cut_split (f : ℕ → ℝ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    cut f a c = cut f a b + cut f b c := by
  funext x
  simp only [cut, Pi.add_apply]
  split_ifs <;> first | omega | simp

theorem conv_add_left (f g h : ℕ → ℝ) (n : ℕ) :
    conv (f + g) h n = conv f h n + conv g h n := by
  simp [conv, add_mul, sum_add_distrib]

theorem conv_add_right (f g h : ℕ → ℝ) (n : ℕ) :
    conv f (g+h) n = conv f g n + conv f h n := by
  simp [conv, mul_add, sum_add_distrib]

theorem conv_cut_total (f : ℕ → ℝ) {n w : ℕ} (hn : n < w) :
    conv f f n = conv (cut f 0 w) (cut f 0 w) n := by
  refine sum_congr rfl fun p hp ↦ ?_
  have h := mem_antidiagonal.mp hp
  simp [cut, show p.1 < w by omega, show p.2 < w by omega]

theorem conv_cut_vanish (f : ℕ → ℝ) {n u : ℕ} (hu : 2*u ≤ n) :
    conv (cut f 0 u) (cut f 0 u) n = 0 := by
  refine sum_eq_zero fun p hp ↦ ?_
  have h := mem_antidiagonal.mp hp
  unfold cut
  split_ifs <;> first | omega | simp

theorem conv_initial_split (f : ℕ → ℝ) {u v : ℕ} (huv : u ≤ v) (n : ℕ) :
    conv (cut f 0 v) (cut f 0 v) n =
    conv (cut f u v) (cut f u v) n + 2 * conv (cut f 0 u) (cut f u v) n +
    conv (cut f 0 u) (cut f 0 u) n := by
  rw [cut_split f (Nat.zero_le u) huv, conv_add_left, conv_add_right, conv_add_right,
    conv_comm (cut f u v) (cut f 0 u)]
  ring

/-- Full ordered decomposition. The two last terms collect all earlier stages. -/
theorem full_tail_identity (f : ℕ → ℝ) {t u v w n : ℕ} (ht : t ≤ u) (hu : u ≤ v)
    (hv : v ≤ n) (hw : n < w) (hhalf : 2*u ≤ n) :
    conv f f n =
      conv (cut f v w) (cut f v w) n +
      2 * conv (cut f u v) (cut f v w) n +
      conv (cut f u v) (cut f u v) n +
      2 * conv (cut f t u) (cut f u v) n +
      2 * conv (cut f 0 u) (cut f v w) n +
      2 * conv (cut f 0 t) (cut f u v) n := by
  rw [conv_cut_total f hw, conv_initial_split f (hv.trans hw.le),
    conv_initial_split f hu, conv_cut_vanish f hhalf]
  have h₁ : conv (cut f 0 v) (cut f v w) n =
      conv (cut f 0 u) (cut f v w) n + conv (cut f u v) (cut f v w) n := by
    rw [cut_split f (Nat.zero_le u) hu, conv_add_left]
  have h₂ : conv (cut f 0 u) (cut f u v) n =
      conv (cut f 0 t) (cut f u v) n + conv (cut f t u) (cut f u v) n := by
    rw [cut_split f (Nat.zero_le t) ht, conv_add_left]
  rw [h₁, h₂]
  ring

end Erdos66
end
end
end F63
section F64


/-! Exact decomposition of an ordered integer convolution into whole
columns, with both orientations of a self convolution retained. -/

section

open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit

def masked (q : ℕ) (D L : Finset ℕ) (f : ℕ → ℝ) (x : ℕ) : ℝ :=
  if x % q ∈ D ∧ x / q ∈ L then f x else 0

theorem masked_Ico {q : ℕ} (hq : 0 < q) (D : Finset ℕ) (a b : ℕ) (f : ℕ → ℝ) :
    masked q D (Ico a b) f = cut (fun x ↦ if x % q ∈ D then f x else 0) (q*a) (q*b) := by
  funext x
  have H : x / q ∈ Ico a b ↔ q*a ≤ x ∧ x < q*b := by
    rw [mem_Ico, Nat.le_div_iff_mul_le hq, Nat.div_lt_iff_lt_mul hq,
      Nat.mul_comm a, Nat.mul_comm b]
  by_cases he : x % q ∈ D <;> simp [masked, cut, H, he]

theorem masked_full {q : ℕ} (hq : 0 < q) (a b : ℕ) (f : ℕ → ℝ) :
    masked q (range q) (Ico a b) f = cut f (q*a) (q*b) := by
  rw [masked_Ico hq]
  simp [Nat.mod_lt _ hq]

/-- Right column for a given input from the low positions. -/
def partner (s a : ℕ) (e : Bool) := s - a - e.toNat

theorem partner_eq {s a b : ℕ} {e : Bool} (hb : 0 < b) :
    a + b + e.toNat = s ↔ partner s a e = b := by
  unfold partner
  omega

theorem partner_inc (s a : ℕ) (he : 0 < partner s a true) :
    partner s a false = partner s a true + 1 := by
  simp [partner] at he ⊢
  omega

/-- No loss from targets at the edges of either stage: at most two
left columns have exactly one admissible right partner. -/
theorem one_partner_card (s B D : ℕ) (hB : 0 < B) (L : Finset ℕ) :
    #(L.filter fun a ↦ ¬ (partner s a false ∈ Ico B D ↔ partner s a true ∈ Ico B D)) ≤ 2 := by
  have hsub : (L.filter fun a ↦ ¬ (partner s a false ∈ Ico B D ↔
      partner s a true ∈ Ico B D)) ⊆ {s-B,s-D} := by
    intro a ha
    simp only [mem_filter, mem_Ico, partner, Bool.toNat_false, Bool.toNat_true] at ha
    simp only [mem_insert, mem_singleton]
    omega
  exact (card_le_card hsub).trans card_le_two

theorem self_unique {s a b : ℕ} {e e' : Bool}
    (ha : a + a + e.toNat = s) (hb : b + b + e'.toNat = s) : a = b ∧ e = e' := by
  cases e <;> cases e' <;> simp at ha hb ⊢ <;> omega

theorem columns_disjoint {s a b c d : ℕ} {e : Bool}
    (hab : a+b+e.toNat = s) (hcd : c+d+e.toNat = s)
    (hlt : a < b) (hlt' : c < d) (hne : a ≠ c) :
    a ≠ d ∧ b ≠ c ∧ b ≠ d := by omega

namespace Block

def full (q : ℕ) (hq : 0 < q) : Block where
  q := q
  pos := hq
  left := range q
  right := range q
  left_lt _ h := mem_range.mp h
  right_lt _ h := mem_range.mp h

theorem cyclic_full {q t : ℕ} (hq : 0 < q) (ht : t < q) (h : Bool) :
    (full q hq).cyclic t h = q := by
  rw [cyclic_left_free _ rfl ht]
  exact card_range _

def topPairs (A : Block) (n a b : ℕ) := (A.left ×ˢ A.right).filter
  (fun p ↦ (p.1+A.q*a) + (p.2+A.q*b) = n)

def pairValue (q a b : ℕ) (f g : ℕ → ℝ) (p : ℕ × ℕ) :=
  f (p.1 + q*a) * g (p.2 + q*b)

theorem conv_columns (A : Block) (L R : Finset ℕ) (f g : ℕ → ℝ) (n : ℕ) :
    conv (masked A.q A.left L f) (masked A.q A.right R g) n =
      ∑ a ∈ L, ∑ b ∈ R, ∑ p ∈ A.topPairs n a b, pairValue A.q a b f g p := by
  let S := (antidiagonal n).filter fun p ↦ p.1 % A.q ∈ A.left ∧ p.2 % A.q ∈ A.right
  let W := fun p : ℕ × ℕ ↦ f p.1 * g p.2
  have H : conv (masked A.q A.left L f) (masked A.q A.right R g) n =
      ∑ p ∈ S with Block.highPair A.q p ∈ L ×ˢ R, W p := by
    unfold conv S
    simp only [sum_filter, W, mem_product, highPair, masked]
    refine sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> first | rfl | tauto | simp
  rw [H, ← sum_fiberwise_eq_sum_filter S (L ×ˢ R) (highPair A.q) W, sum_product]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  refine sum_bij' (fun p _ ↦ lowPair A.q p)
    (fun p _ ↦ packPair A.q (p,(a,b))) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp, htop⟩ := mem_filter.mp hp
    obtain ⟨hdiag, hlow⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_product.mpr hlow, ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj htop
    simpa only [lowPair, Nat.mod_add_div] using mem_antidiagonal.mp hdiag
  · intro p hp
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    obtain ⟨hx, hy⟩ := mem_product.mp hp
    have h₁ := A.left_lt _ hx
    have h₂ := A.right_lt _ hy
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_antidiagonal.mpr he, ?_⟩, ?_⟩
    · simp only [packPair, pack_mod h₁, pack_mod h₂]
      exact ⟨hx, hy⟩
    · exact (split_packPair h₁ h₂).2
  · intro p hp
    rw [← (mem_filter.mp hp).2]
    exact pack_splitPair _ _
  · intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hp).1
    exact (split_packPair (A.left_lt _ hx) (A.right_lt _ hy)).1
  · intro p hp
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (mem_filter.mp hp).2
    simp only [pairValue, lowPair, Nat.mod_add_div, W]

def lowCarry (q : ℕ) (p : ℕ × ℕ) := decide (q ≤ p.1 + p.2)

theorem topPairs_filter (A : Block) {t : ℕ} (ht : t < A.q) (s a b : ℕ) (e : Bool) :
    ((A.topPairs (t+A.q*s) a b).filter fun p ↦ lowCarry A.q p = e) =
      if a+b+e.toNat = s then A.pairs t false e else ∅ := by
  ext p
  have H : (p.1 + A.q*a) + (p.2 + A.q*b) = p.1 + p.2 + A.q*(a+b) := by ring
  rw [mem_filter, topPairs, mem_filter, H]
  by_cases hs : p ∈ A.left ×ˢ A.right
  · obtain ⟨hx,hy⟩ := mem_product.mp hs
    have hxy := Nat.add_lt_add (A.left_lt _ hx) (A.right_lt _ hy)
    have he := split_sum (a := a+b) (b := s) (show p.1 + p.2 < 2*A.q by omega) ht e
    unfold lowCarry
    rw [and_assoc, he]
    split <;> simp [pairs, *]
  · split <;> simp [pairs, hs]

def component (A : Block) (t : ℕ) (e : Bool) (a b : ℕ) (f g : ℕ → ℝ) :=
  ∑ p ∈ A.pairs t false e, pairValue A.q a b f g p

theorem conv_carries (A : Block) (L R : Finset ℕ) (f g : ℕ → ℝ) {t : ℕ}
    (ht : t < A.q) (s : ℕ) :
    conv (masked A.q A.left L f) (masked A.q A.right R g) (t+A.q*s) =
      ∑ a ∈ L, ∑ b ∈ R, ∑ e : Bool,
        if a+b+e.toNat = s then A.component t e a b f g else 0 := by
  rw [conv_columns]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  rw [← sum_fiberwise _ (lowCarry A.q)]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [topPairs_filter A ht]
  split <;> simp [component]

def row (A : Block) (R : Finset ℕ) (s t a : ℕ) (f g : ℕ → ℝ) :=
  ∑ e : Bool, if partner s a e ∈ R then A.component t e a (partner s a e) f g else 0

theorem conv_rows (A : Block) (L R : Finset ℕ) (hR : ∀ b ∈ R, 0 < b)
    (f g : ℕ → ℝ) {t : ℕ} (ht : t < A.q) (s : ℕ) :
    conv (masked A.q A.left L f) (masked A.q A.right R g) (t+A.q*s) =
      ∑ a ∈ L, A.row R s t a f g := by
  rw [conv_carries A L R f g ht]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ ↦ ?_
  by_cases hb : partner s a e ∈ R
  · rw [sum_eq_single_of_mem _ hb]
    · simp [hb, (partner_eq (hR _ hb)).mpr rfl]
    · intro b hb' hbne
      simp [partner_eq (e := e) (hR _ hb'), Ne.symm hbne]
  · rw [sum_eq_zero, if_neg hb]
    intro b hb'
    have hne : partner s a e ≠ b := fun H ↦ hb (H.symm ▸ hb')
    simp [partner_eq (e := e) (hR _ hb'), hne]

end Block
end Erdos66.Digit
end
end
end F64
section F65


/-! Variation of the ideal weights on adjacent whole columns. -/

section

open Real
noncomputable section

namespace Erdos66.Digit

def rounded (d x : ℕ) := d * (x / d)

def InColumn (q a x : ℕ) : Prop := q*a ≤ x ∧ x < q*(a+1)

theorem in_column {q x : ℕ} (hx : x < q) (a : ℕ) :
    InColumn q a (x + q*a) := by
  unfold InColumn
  rw [Nat.mul_succ]
  omega

theorem InColumn.round {q a x d : ℕ} (h : InColumn q a x) (hd : d ∣ q) :
    InColumn q a (rounded d x) := by
  have hl : d ∣ q*a := dvd_mul_of_dvd_left hd a
  refine ⟨?_, lt_of_le_of_lt (Nat.mul_div_le _ _) h.2⟩
  unfold rounded
  calc
    q*a = d * (q*a / d) := (Nat.mul_div_cancel' hl).symm
    _ ≤ d * (x / d) := Nat.mul_le_mul_left _ (Nat.div_le_div_right h.1)

theorem InColumn.lower {q a x k : ℕ} (h : InColumn q a x) (hk : k ≤ a) : q*k ≤ x :=
  (Nat.mul_le_mul_left q hk).trans h.1

theorem InColumn.close {q a b x y : ℕ} (hx : InColumn q a x) (hy : InColumn q b y)
    (hab : a ≤ b+1) : x ≤ y + 2*q := by
  have hh := hx.2.trans_le (Nat.mul_le_mul_left q (Nat.succ_le_succ hab))
  rw [Nat.mul_succ, Nat.mul_succ] at hh
  have h := hy.1
  omega

theorem ratio_of_columns {q a b x y k : ℕ} {η : ℝ}
    (hη : 0 ≤ η) (hk : 2 ≤ η*k) (hkb : k ≤ b)
    (hx : InColumn q a x) (hy : InColumn q b y) (hab : a ≤ b+1) :
    (x : ℝ) ≤ (1+η) * y := by
  have hu : (x : ℝ) ≤ y + 2*(q : ℝ) := by exact_mod_cast hx.close hy hab
  have hl : (q : ℝ) * k ≤ (y : ℝ) := by exact_mod_cast hy.lower hkb
  have hc : 2*(q : ℝ) ≤ η*y := calc
    _ ≤ (η*(k : ℝ))*q := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg q)
    _ = η*(q*k : ℝ) := by ring
    _ ≤ η*y := mul_le_mul_of_nonneg_left hl hη
  linarith

theorem log_relative {x y η : ℝ} (hx : 0 ≤ x) (hy : 2 ≤ y)
    (hη : 0 ≤ η) (hxy : x ≤ (1+η) * y) :
    log (x+2) ≤ (1+η) * log (y+2) := by
  have h₂ : 1 ≤ log (y+2) := by
    calc
      1 ≤ log (2*2) := by
        rw [log_mul (by norm_num) (by norm_num)]
        linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
      _ ≤ _ := log_le_log (by norm_num) (by linarith)
  calc
    log (x+2) ≤ log ((1+η)*(y+2)) :=
      log_le_log (by linarith) (by linarith)
    _ = log (1+η) + log (y+2) := log_mul (by linarith) (by linarith)
    _ ≤ _ := by
      linarith [log_le_sub_one_of_pos (by linarith : 0 < 1+η),
        mul_le_mul_of_nonneg_left h₂ hη]

theorem weight_relative {c η : ℝ} (hc : 0 < c) (hη : 0 ≤ η)
    {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hxy : (x : ℝ) ≤ (1+η) * y)
    (hyx : (y : ℝ) ≤ (1+η) * x) :
    weight c x ≤ (1+η) * weight c y := by
  have hx' : (2:ℝ) ≤ x := by exact_mod_cast hx
  have hy' : (2:ℝ) ≤ y := by exact_mod_cast hy
  have hlog := log_relative (by linarith) hy' hη hxy
  have hl : 0 ≤ log ((y : ℝ)+2) := log_nonneg (by linarith)
  apply le_of_sq_le_sq _ (mul_nonneg (by linarith) (weight_nonneg _ _))
  rw [weight_sq hc, mul_pow, weight_sq hc, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ c * ((1+η) * log ((y : ℝ)+2)) * (π * ((1+η)*x)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hlog hc.le)
        (mul_le_mul_of_nonneg_left hyx pi_pos.le) (by positivity) (by positivity)
    _ = _ := by ring

theorem weight_close {c η : ℝ} (hc : 0 < c) (hη : 0 ≤ η)
    {q a b x y k : ℕ} (hq : 0 < q) (hk : 2 ≤ k) (he : 2 ≤ η*k)
    (hka : k ≤ a) (hkb : k ≤ b) (ha : a ≤ b+1) (hb : b ≤ a+1)
    (hx : InColumn q a x) (hy : InColumn q b y) :
    weight c x ≤ (1+η) * weight c y := by
  have hl : 2 ≤ q*k := hk.trans (Nat.le_mul_of_pos_left _ hq)
  exact weight_relative hc hη (hl.trans (hx.lower hka)) (hl.trans (hy.lower hkb))
    (ratio_of_columns hη he hkb hx hy ha) (ratio_of_columns hη he hka hy hx hb)

theorem weight_sq_small {c : ℝ} (hc : 0 < c) {x n d : ℕ}
    (hd : 0 < d) (hlo : d ≤ x) (hhi : x ≤ n) :
    weight c x ^ 2 ≤ c * log ((n : ℝ)+2) / d := by
  have hx := hd.trans_le hlo
  have hlo' : (d : ℝ) ≤ x := by exact_mod_cast hlo
  have hhi' : (x : ℝ) ≤ n := by exact_mod_cast hhi
  have hlog := log_le_log (by positivity : (0:ℝ) < x+2) (show (x:ℝ)+2 ≤ n+2 by linarith)
  have hl : 0 ≤ log ((n : ℝ)+2) := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hπ : (1:ℝ) ≤ π := by linarith [two_le_pi]
  rw [weight_sq hc, div_le_div_iff₀ (by positivity) (by positivity)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hlog hc.le)
    (hlo'.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hπ)) (by positivity) (by positivity)

theorem weight_pair_small {c : ℝ} (hc : 0 < c) {x y n q k : ℕ}
    (hq : 0 < q) (hk : 0 < k) (hx : q*k ≤ x) (hy : q*k ≤ y)
    (hxn : x ≤ n) (hyn : y ≤ n) :
    weight c x * weight c y ≤ (c * log ((n : ℝ)+2) / k) / q := by
  have h₁ := weight_sq_small hc (Nat.mul_pos hq hk) hx hxn
  have h₂ := weight_sq_small hc (Nat.mul_pos hq hk) hy hyn
  rw [div_div]
  rw [Nat.cast_mul] at h₁ h₂
  rw [mul_comm (k : ℝ) (q : ℝ)]
  nlinarith [sq_nonneg (weight c x - weight c y)]

end Erdos66.Digit
end
end
end F65
section F66


/-! A row consists of one whole left column and all its admissible right
partners. Compare any two low-support pairs in that row, including pairs
with different outgoing carries. -/

section

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos66.Digit

abbrev StripPoint := Σ _ : Bool, ℕ × ℕ

def StripPoint.x (q a : ℕ) (p : StripPoint) := p.2.1 + q*a

def StripPoint.y (q s a : ℕ) (p : StripPoint) := p.2.2 + q*partner s a p.1

def rate (c : ℝ) (d x : ℕ) := weight c (rounded d x)

theorem rate_one (c : ℝ) : rate c 1 = weight c := by
  funext x
  simp [rate, rounded]

theorem rate_nonneg (c : ℝ) (d x : ℕ) : 0 ≤ rate c d x := weight_nonneg _ _

namespace Block

def strip (A : Block) (R : Finset ℕ) (s t a : ℕ) : Finset StripPoint :=
  (univ : Finset Bool).sigma fun e ↦
    if partner s a e ∈ R then A.pairs t false e else ∅

variable {A : Block} {R : Finset ℕ} {s t a : ℕ} {p : StripPoint}

theorem mem_strip :
    p ∈ A.strip R s t a ↔ partner s a p.1 ∈ R ∧ p.2 ∈ A.pairs t false p.1 := by
  rw [strip, mem_sigma]
  split <;> simp [*]

theorem strip_x (hp : p ∈ A.strip R s t a) :
    InColumn A.q a (p.x A.q a) :=
  in_column (A.left_lt _ (mem_pairs.mp (mem_strip.mp hp).2).1.1) _

theorem strip_y (hp : p ∈ A.strip R s t a) :
    InColumn A.q (partner s a p.1) (p.y A.q s a) :=
  in_column (A.right_lt _ (mem_pairs.mp (mem_strip.mp hp).2).1.2) _

theorem strip_sum (hR : ∀ b ∈ R, 0 < b) (hp : p ∈ A.strip R s t a) :
    p.x A.q a + p.y A.q s a = t + A.q * s := by
  obtain ⟨h₁, h₂⟩ := mem_strip.mp hp
  have h₃ := (mem_pairs.mp h₂).2
  simp only [Bool.toNat_false, Nat.add_zero] at h₃
  have h₄ := (partner_eq (e := p.1) (hR _ h₁)).mpr (show partner s a p.1 = _ by rfl)
  calc
    _ = p.2.1 + p.2.2 + A.q * (a + partner s a p.1) := by
      unfold StripPoint.x StripPoint.y
      ring
    _ = t + A.q * (a + partner s a p.1 + p.1.toNat) := by rw [h₃]; ring
    _ = _ := by rw [h₄]

theorem row_eq_sum (A : Block) (R : Finset ℕ) (s t a : ℕ) (f g : ℕ → ℝ) :
    A.row R s t a f g =
      ∑ p ∈ A.strip R s t a, f (p.x A.q a) * g (p.y A.q s a) := by
  rw [strip, sum_sigma]
  refine sum_congr rfl fun e _ ↦ ?_
  by_cases h : partner s a e ∈ R
  · simp only [h, ↓reduceIte]
    rfl
  · simp [h]

theorem row_nonneg (A : Block) (R : Finset ℕ) (s t a : ℕ) {f g : ℕ → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    0 ≤ A.row R s t a f g := by
  rw [row_eq_sum]
  exact sum_nonneg fun _ _ ↦ mul_nonneg (hf _) (hg _)

theorem row_div (A : Block) (R : Finset ℕ) (s t a : ℕ) (f g : ℕ → ℝ) (ρ σ : ℝ) :
    A.row R s t a (fun x ↦ f x / ρ) (fun y ↦ g y / σ) =
      A.row R s t a f g / (ρ*σ) := by
  rw [row_eq_sum, row_eq_sum, sum_div]
  exact sum_congr rfl fun _ _ ↦ div_mul_div_comm _ _ _ _

theorem card_strip_le (A : Block) (R : Finset ℕ) (s t a : ℕ) :
    #(A.strip R s t a) ≤ A.cyclic t false := by
  rw [strip, card_sigma]
  refine sum_le_sum fun e _ ↦ ?_
  split <;> simp

theorem card_strip (A : Block) (t : ℕ) (hp : ∀ e, partner s a e ∈ R) :
    #(A.strip R s t a) = A.cyclic t false := by
  rw [strip, card_sigma]
  simp only [hp, ↓reduceIte, cyclic]

theorem row_empty (A : Block) (t : ℕ) (f g : ℕ → ℝ)
    (hp : ∀ e, partner s a e ∉ R) :
    A.row R s t a f g = 0 := by
  simp [row, hp]

theorem row_small {k d d' : ℕ} {c : ℝ}
    (hc : 0 < c) (hk : 0 < k) (hka : k ≤ a) (hR : ∀ b ∈ R, k ≤ b)
    (hd : d ∣ A.q) (hd' : d' ∣ A.q) (s t : ℕ) :
    A.row R s t a (rate c d) (rate c d') ≤
      (A.cyclic t false : ℝ) * ((c * log (((t + A.q * s : ℕ) : ℝ)+2) / k) / A.q) := by
  have hl : 0 ≤ log (((t + A.q * s : ℕ) : ℝ)+2) :=
    log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (t + A.q*s)])
  rw [row_eq_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (A.card_strip_le R s t a))
    (by positivity))
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp ↦ ?_
  have hkn := hR _ (mem_strip.mp hp).1
  have hsum := strip_sum (fun b hb ↦ hk.trans_le (hR b hb)) hp
  have hx := (strip_x hp).round hd
  have hy := (strip_y hp).round hd'
  exact weight_pair_small hc A.pos hk (hx.lower hka) (hy.lower hkn)
    ((Nat.mul_div_le _ _).trans (by omega)) ((Nat.mul_div_le _ _).trans (by omega))

theorem row_compare {B : Block} (hAB : A.q = B.q) {k d d' r r' : ℕ} {c η : ℝ}
    (hc : 0 < c) (hk : 2 ≤ k) (hη : 0 ≤ η) (he : 2 ≤ η*k)
    (hka : k ≤ a) (hR : ∀ b ∈ R, k ≤ b)
    (hd : d ∣ A.q) (hd' : d' ∣ A.q) (hr : r ∣ B.q) (hr' : r' ∣ B.q) (s t : ℕ) :
    (#(B.strip R s t a) : ℝ) * A.row R s t a (rate c d) (rate c d') ≤
      (#(A.strip R s t a) : ℝ) * ((1+η)^2 * B.row R s t a (rate c r) (rate c r')) := by
  rw [row_eq_sum, row_eq_sum, mul_sum, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp ↦ ?_
  rw [← nsmul_eq_mul, ← sum_const, mul_sum]
  refine sum_le_sum fun z hz ↦ ?_
  have hxa := (strip_x hp).round hd
  have hya := (strip_y hp).round hd'
  have hxb := (strip_x hz).round hr
  have hyb := (strip_y hz).round hr'
  rw [hAB] at hxa hya ⊢
  have h₁ := weight_close hc hη B.pos hk he hka hka (Nat.le_succ _) (Nat.le_succ _) hxa hxb
  have h₂ := weight_close hc hη B.pos hk he (hR _ (mem_strip.mp hp).1)
    (hR _ (mem_strip.mp hz).1)
    (by unfold partner; have hp' := bit_bound p.1; have hz' := bit_bound z.1; omega)
    (by unfold partner; have hp' := bit_bound p.1; have hz' := bit_bound z.1; omega) hya hyb
  exact (mul_le_mul h₁ h₂ (weight_nonneg _ _)
    (mul_nonneg (by linarith) (weight_nonneg _ _))).trans_eq
    (by unfold rate; ring)

end Block
end Erdos66.Digit
end
end
end F66
section F67


/-! Whole-row comparison at a change of scale. No flatness is needed for
a single output carry. The error is a relative error on complete rows
plus at most two endpoint rows. -/

section

open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit

def sample (c : ℝ) (d : ℕ) (ρ : ℝ) (x : ℕ) := rate c d x / ρ

theorem sample_nonneg (c : ℝ) (d : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (x : ℕ) :
    0 ≤ sample c d ρ x := div_nonneg (rate_nonneg _ _ _) hρ

def relError (l u η : ℝ) := u * (1+η)^2 - l

theorem relError_nonneg {l u η : ℝ} (hl : l ≤ 1) (hu : 1 ≤ u) (hη : 0 ≤ η) :
    0 ≤ relError l u η :=
  sub_nonneg.mpr (hl.trans (one_le_mul_of_one_le_of_one_le hu (one_le_pow₀ (by linarith))))

def cap (c u : ℝ) (k n : ℕ) := u * (c * log ((n:ℝ)+2) / k)

theorem cap_nonneg {c u : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) (k n : ℕ) :
    0 ≤ cap c u k n := by
  have hl : 0 ≤ log ((n:ℝ)+2) := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  unfold cap
  positivity

theorem row_algebra {l u η I S q D C : ℝ}
    (hl : l ≤ 1) (hu : 1 ≤ u) (hη : 0 ≤ η)
    (hI : 0 ≤ I) (hq : 0 < q) (hD : 0 < D)
    (hC : l * (q*D) ≤ C ∧ C ≤ u * (q*D))
    (h₁ : q*S ≤ C*((1+η)^2 * I)) (h₂ : C*I ≤ q*((1+η)^2 * S)) :
    |S/D - I| ≤ relError l u η * I := by
  let R := (1+η)^2
  have hR : 1 ≤ R := one_le_pow₀ (by linarith)
  have h' : 0 ≤ R := by linarith
  have hU : R ≤ u*R := le_mul_of_one_le_left h' hu
  have h₃ : S/D ≤ u*R*I := by
    apply (div_le_iff₀ hD).mpr
    apply (mul_le_mul_iff_right₀ hq).mp
    exact (h₁.trans (mul_le_mul_of_nonneg_right hC.2 (mul_nonneg h' hI))).trans_eq (by
      unfold R
      ring)
  have h₄ : l*I ≤ R*(S/D) := by
    rw [← mul_div_assoc, le_div_iff₀ hD]
    apply (mul_le_mul_iff_right₀ hq).mp
    exact le_trans (le_of_eq (show q*(l*I*D) = l*(q*D)*I by ring))
      ((mul_le_mul_of_nonneg_right hC.1 hI).trans h₂)
  change |S/D - I| ≤ (u*R-l)*I
  apply abs_le.mpr
  constructor
  · have hD' := mul_nonneg (sub_nonneg.mpr (hl.trans (hR.trans hU))) hI
    by_cases h : I ≤ S/D
    · linarith
    · have h₅ := mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr (le_of_not_ge h))
      have h₆ := mul_le_mul_of_nonneg_right hU hI
      linarith
  · linarith [mul_le_mul_of_nonneg_right hl hI]

namespace Block

/-- Lower and upper relative bounds for every cyclic total, with the
two stage densities factored out. -/
structure Flat (A : Block) (ρ σ l u : ℝ) : Prop where
  left_pos : 0 < ρ
  right_pos : 0 < σ
  mean_eq : A.mean = A.q * (ρ*σ)
  lower : l ≤ 1
  upper : 1 ≤ u
  estimate : ∀ t < A.q, l*A.mean ≤ (A.cyclic t false : ℝ) ∧ (A.cyclic t false : ℝ) ≤ u*A.mean

variable {A : Block} {R : Finset ℕ} {a s t k d d' : ℕ} {c ρ σ l u η : ℝ}

theorem full_flat (q : ℕ) (hq : 0 < q) : (full q hq).Flat 1 1 1 1 where
  left_pos := one_pos
  right_pos := one_pos
  lower := le_rfl
  upper := le_rfl
  mean_eq := by
    have H := (full q hq).free_flat (Or.inl rfl) (show 0 < (full q hq).q from hq) false
    rw [← H, cyclic_full hq hq]
    simp [full]
  estimate t ht := by
    have H := (full q hq).free_flat (Or.inl rfl) ht false
    rw [H, one_mul]
    exact ⟨le_rfl, le_rfl⟩

theorem Flat.row_upper (hA : A.Flat ρ σ l u) (hc : 0 < c)
    (hk : 0 < k) (hka : k ≤ a) (hR : ∀ b ∈ R, k ≤ b)
    (hd : d ∣ A.q) (hd' : d' ∣ A.q) (s : ℕ) (ht : t < A.q) :
    A.row R s t a (sample c d ρ) (sample c d' σ) ≤ cap c u k (t+A.q*s) := by
  have hD := mul_pos hA.left_pos hA.right_pos
  have hq : (0:ℝ) < A.q := by exact_mod_cast A.pos
  have hlog : 0 ≤ log (((t+A.q*s : ℕ):ℝ)+2) :=
    log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) (t+A.q*s)])
  unfold sample
  rw [row_div]
  apply (div_le_iff₀ hD).mpr
  refine (row_small hc hk hka hR hd hd' s t).trans ?_
  refine (mul_le_mul_of_nonneg_right (hA.estimate t ht).2 (by positivity)).trans_eq ?_
  rw [hA.mean_eq]
  unfold cap
  field_simp

theorem Flat.two_partners (hA : A.Flat ρ σ l u) (hc : 0 < c)
    (hk : 2 ≤ k) (hη : 0 ≤ η) (he : 2 ≤ η*k) (hka : k ≤ a)
    (hR : ∀ b ∈ R, k ≤ b) (hd : d ∣ A.q) (hd' : d' ∣ A.q)
    (ht : t < A.q) (hp : ∀ e, partner s a e ∈ R) :
    |A.row R s t a (sample c d ρ) (sample c d' σ) -
        (full A.q A.pos).row R s t a (weight c) (weight c)| ≤
      relError l u η * (full A.q A.pos).row R s t a (weight c) (weight c) := by
  let F := full A.q A.pos
  have hl : (1:ℕ) ∣ F.q := one_dvd _
  have H₁ := row_compare (A := A) (B := F) rfl hc hk hη he hka hR hd hd' hl hl s t
  have H₂ := row_compare (A := F) (B := A) rfl hc hk hη he hka hR hl hl hd hd' s t
  have hF : #(F.strip R s t a) = A.q := (F.card_strip t hp).trans (cyclic_full _ ht false)
  rw [hF, A.card_strip t hp, rate_one] at H₁ H₂
  have hC := hA.estimate t ht
  rw [hA.mean_eq] at hC
  unfold sample
  rw [row_div]
  exact row_algebra hA.lower hA.upper hη
    (F.row_nonneg R s t a (weight_nonneg c) (weight_nonneg c))
    (by exact_mod_cast A.pos) (mul_pos hA.left_pos hA.right_pos) hC H₁ H₂

theorem Flat.row_error (hA : A.Flat ρ σ l u) (hc : 0 < c)
    (hk : 2 ≤ k) (hη : 0 ≤ η) (he : 2 ≤ η*k) (hka : k ≤ a)
    (hR : ∀ b ∈ R, k ≤ b) (hd : d ∣ A.q) (hd' : d' ∣ A.q)
    (s : ℕ) (ht : t < A.q) :
    |A.row R s t a (sample c d ρ) (sample c d' σ) -
        (full A.q A.pos).row R s t a (weight c) (weight c)| ≤
      relError l u η * (full A.q A.pos).row R s t a (weight c) (weight c) +
      if ¬(partner s a false ∈ R ↔ partner s a true ∈ R) then cap c u k (t+A.q*s) else 0 := by
  let F := full A.q A.pos
  have hpos := F.row_nonneg R s t a (weight_nonneg c) (weight_nonneg c)
  have hu : 0 ≤ relError l u η := relError_nonneg hA.lower hA.upper hη
  by_cases hh : partner s a false ∈ R ↔ partner s a true ∈ R
  · rw [if_neg (not_not.mpr hh), add_zero]
    by_cases hf : partner s a false ∈ R
    · exact hA.two_partners hc hk hη he hka hR hd hd' ht (by
        rintro (_ | _)
        · exact hf
        · exact hh.mp hf)
    · have hnone : ∀ e, partner s a e ∉ R := by
        rintro (_ | _)
        · exact hf
        · exact fun h ↦ hf (hh.mpr h)
      simp only [row_empty _ _ _ _ hnone, sub_self, abs_zero, mul_zero, le_refl]
  · rw [if_pos hh]
    apply le_add_of_nonneg_of_le (mul_nonneg hu hpos)
    have hpos' := A.row_nonneg R s t a (sample_nonneg c d hA.left_pos.le)
      (sample_nonneg c d' hA.right_pos.le)
    have hk' : 0 < k := by omega
    have h₁ := hA.row_upper hc hk' hka hR hd hd' s ht
    have h₂ := (full_flat A.q A.pos).row_upper hc hk' hka hR (one_dvd _) (one_dvd _) s ht
    have hs : sample c 1 1 = weight c := by
      funext x
      simp [sample, rate, rounded]
    rw [hs] at h₂
    have hcmp : cap c 1 k (t+A.q*s) ≤ cap c u k (t+A.q*s) := by
      have hbase := cap_nonneg hc.le (show (0:ℝ) ≤ 1 by norm_num) k (t+A.q*s)
      unfold cap at hbase ⊢
      rw [one_mul] at hbase
      exact mul_le_mul_of_nonneg_right hA.upper hbase
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ hpos).trans h₁,
      (sub_le_self _ hpos').trans (h₂.trans hcmp)⟩

end Block
end Erdos66.Digit
end
end
end F67
section F68


/-! Uniform finite mean estimate for all target integers. Neither a
discontinuity in the support nor an exceptionally unbalanced carry split
requires deleting any target. -/

section

open Real Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit

theorem ideal_upper_all {c : ℝ} (hc : 0 < c) (n : ℕ) :
    ideal c n ≤ c * log ((n : ℝ)+2) := by
  by_cases hn : 2 ≤ n
  · exact ideal_upper hc hn
  · have h : ideal c n = 0 := by
      refine sum_eq_zero fun p hp ↦ ?_
      have hs := mem_antidiagonal.mp hp
      have hz : p.1 = 0 ∨ p.2 = 0 := by omega
      rcases hz with h | h <;> simp [h]
    rw [h]
    exact mul_nonneg hc.le (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))

theorem ideal_masked_upper {c : ℝ} (hc : 0 < c) (q : ℕ) (L R : Finset ℕ) (n : ℕ) :
    conv (masked q (range q) L (weight c)) (masked q (range q) R (weight c)) n ≤
      c * log ((n : ℝ)+2) := by
  refine le_trans ?_ (ideal_upper_all hc n)
  refine sum_le_sum fun p _ ↦ ?_
  unfold masked
  split_ifs <;> simp [mul_nonneg (weight_nonneg c p.1) (weight_nonneg c p.2)]

namespace Block

variable {A : Block} {k d d' a b i j : ℕ} {c ρ σ l u η : ℝ}

theorem Flat.conv_error (hA : A.Flat ρ σ l u) (hc : 0 < c) (hk : 2 ≤ k)
    (hη : 0 ≤ η) (he : 2 ≤ η*k) (hka : k ≤ a) (hki : k ≤ i)
    (hd : d ∣ A.q) (hd' : d' ∣ A.q) (n : ℕ) :
    |conv (masked A.q A.left (Ico a b) (sample c d ρ))
        (masked A.q A.right (Ico i j) (sample c d' σ)) n -
      conv (masked A.q (range A.q) (Ico a b) (weight c))
        (masked A.q (range A.q) (Ico i j) (weight c)) n| ≤
      (relError l u η + 2*u/k) * (c * log ((n:ℝ)+2)) := by
  let L := Ico a b
  let R := Ico i j
  let F := full A.q A.pos
  let s := n/A.q
  let t := n%A.q
  let P := fun x ↦ ¬(partner s x false ∈ R ↔ partner s x true ∈ R)
  let S := fun x ↦ A.row R s t x (sample c d ρ) (sample c d' σ)
  let I := fun x ↦ F.row R s t x (weight c) (weight c)
  have hR : ∀ y ∈ R, k ≤ y := fun _ hy ↦ hki.trans (mem_Ico.mp hy).1
  have hR' : ∀ y ∈ R, 0 < y := fun y hy ↦ (by omega : 0 < k).trans_le (hR y hy)
  have hn : t+A.q*s = n := Nat.mod_add_div _ _
  have ht : t < A.q := Nat.mod_lt _ A.pos
  have hS := A.conv_rows L R hR' (sample c d ρ) (sample c d' σ) ht s
  have hI := F.conv_rows L R hR' (weight c) (weight c) ht s
  change conv (masked A.q (range A.q) L (weight c)) (masked A.q (range A.q) R (weight c))
    (t+A.q*s) = ∑ x ∈ L, I x at hI
  rw [hn] at hS hI
  have hsum : (∑ x ∈ L, I x) ≤ c * log ((n:ℝ)+2) := hI.ge.trans (ideal_masked_upper hc _ _ _ _)
  have heps := relError_nonneg hA.lower hA.upper hη
  have hP : #(L.filter P) ≤ 2 := one_partner_card s i j (by omega) L
  have hpos : 0 ≤ cap c u k n := cap_nonneg hc.le (by linarith [hA.upper]) k n
  have hrow (x : ℕ) (hx : x ∈ L) :
      |S x - I x| ≤ relError l u η * I x + (if P x then cap c u k n else 0) := by
    have H := hA.row_error hc hk hη he (hka.trans (mem_Ico.mp hx).1) hR hd hd' s ht
    rw [hn] at H
    exact H
  rw [hS, hI, ← sum_sub_distrib]
  calc
    _ ≤ ∑ x ∈ L, |S x - I x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ L, (relError l u η * I x + (if P x then cap c u k n else 0)) :=
      sum_le_sum hrow
    _ = relError l u η * (∑ x ∈ L, I x) + (#(L.filter P) : ℝ) * cap c u k n := by
      rw [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ relError l u η * (c * log ((n:ℝ)+2)) + 2 * cap c u k n :=
      add_le_add (mul_le_mul_of_nonneg_left hsum heps)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hP) hpos)
    _ = _ := by unfold cap; ring

/-- In the notation of the manuscript d and d' are the two stage
rounding periods, both dividing the common cut A.q. -/
theorem Flat.cut_error (hA : A.Flat ρ σ l u) (hc : 0 < c) (hk : 2 ≤ k)
    (hη : 0 ≤ η) (he : 2 ≤ η*k) (hka : k ≤ a) (hki : k ≤ i)
    (hd : d ∣ A.q) (hd' : d' ∣ A.q) (n : ℕ) :
    |conv (cut (fun x ↦ if x % A.q ∈ A.left then sample c d ρ x else 0) (A.q*a) (A.q*b))
        (cut (fun y ↦ if y % A.q ∈ A.right then sample c d' σ y else 0) (A.q*i) (A.q*j)) n -
      conv (cut (weight c) (A.q*a) (A.q*b)) (cut (weight c) (A.q*i) (A.q*j)) n| ≤
      (relError l u η + 2*u/k) * (c * log ((n:ℝ)+2)) := by
  have H := hA.conv_error (b := b) (j := j) hc hk hη he hka hki hd hd' n
  rw [masked_full A.pos, masked_full A.pos, masked_Ico A.pos, masked_Ico A.pos] at H
  exact H

end Block

namespace Labeled

variable {α β : Type*} [Fintype α] [Fintype β]

theorem Profile.flatBlock {A : Labeled α β} {ε ρ σ : ℝ} {m r : ℕ} (ha : A.Profile ε m r)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hρ : 0 < ρ) (hσ : 0 < σ)
    (hmean : A.mean = A.q * (ρ*σ)) :
    A.toBlock.Flat ρ σ ((1-ε)^m) ((1+ε)^m) where
  left_pos := hρ
  right_pos := hσ
  mean_eq := hmean
  lower := pow_le_one₀ (sub_nonneg.mpr hε') (by linarith)
  upper := one_le_pow₀ (by linarith)
  estimate t ht := ha.flat t ht false

omit [Fintype α] [Fintype β] in
theorem densities (A : Labeled α β) :
    A.mean = A.q * (((#A.left : ℝ) / A.q) * ((#A.right : ℝ) / A.q)) := by
  have hq : (A.q : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast A.pos)
  unfold Block.mean
  field_simp

end Labeled
end Erdos66.Digit
end
end
end F68
section F69


/-! The matching and star obstructions in the edge tests of §6. -/

section

open Finset
open scoped Classical

noncomputable section

namespace Erdos66

variable {V Ω : Type*}

/-- Distinct edges are distinct two-element subsets. -/
structure TwoGraph (G : Finset (Finset V)) (U : Finset V) : Prop where
  contained : ∀ e ∈ G, e ⊆ U
  pair : ∀ e ∈ G, e.card = 2

def presentEdges (G : Finset (Finset V)) (C : Finset V) : Finset (Finset V) :=
  G.filter (· ⊆ C)

def incidentEdges (G : Finset (Finset V)) (v : V) : Finset (Finset V) :=
  G.filter (v ∈ ·)

def graphMean (G : Finset (Finset V)) (p : V → ℝ) : ℝ :=
  ∑ e ∈ G, ∏ v ∈ e, p v

def neighborMass (G : Finset (Finset V)) (p : V → ℝ) (v : V) : ℝ :=
  ∑ e ∈ incidentEdges G v, ∏ u ∈ e.erase v, p u

def HasMatching (G : Finset (Finset V)) (t : ℕ) : Prop :=
  ∃ M ∈ G.powersetCard t, Set.PairwiseDisjoint (M : Set (Finset V)) id

def HasStar (G : Finset (Finset V)) (U : Finset V) (t : ℕ) : Prop :=
  ∃ v ∈ U, t ≤ (incidentEdges G v).card

variable {s : Finset Ω} {w : Ω → ℝ} {chosen : Ω → Finset V}
    {U : Finset V} {p : V → ℝ} {G : Finset (Finset V)}

theorem SelectionLaw.mass_subset (law : SelectionLaw s w chosen U p) {T : Finset V}
    (ht : T ⊆ U) :
    eventMass s w (fun ω ↦ T ⊆ chosen ω) = ∏ v ∈ T, p v := by
  unfold eventMass
  rw [← law.joint _ ht]
  exact sum_congr (filter_congr_decidable s (fun ω ↦ T ⊆ chosen ω) _) (fun _ _ ↦ rfl)

theorem TwoGraph.subgraph (h : TwoGraph G U) {G' : Finset (Finset V)} (h' : G' ⊆ G) :
    TwoGraph G' U :=
  ⟨fun e he ↦ h.contained e (h' he), fun e he ↦ h.pair e (h' he)⟩

theorem TwoGraph.present (h : TwoGraph G U) (C : Finset V) : TwoGraph (presentEdges G C) U :=
  h.subgraph (filter_subset _ _)

theorem TwoGraph.incident_disjoint (h : TwoGraph G U) {v : V} {e f : Finset V}
    (he : e ∈ incidentEdges G v) (hf : f ∈ incidentEdges G v) (hne : e ≠ f) :
    Disjoint (e.erase v) (f.erase v) := by
  obtain ⟨heG, hve⟩ := mem_filter.mp he
  obtain ⟨hfG, hvf⟩ := mem_filter.mp hf
  obtain ⟨x, hx⟩ := card_eq_one.mp
    (show (e.erase v).card = 1 by rw [card_erase_of_mem hve, h.pair e heG])
  obtain ⟨y, hy⟩ := card_eq_one.mp
    (show (f.erase v).card = 1 by rw [card_erase_of_mem hvf, h.pair f hfG])
  have hxy : x ≠ y := by
    intro eq
    apply hne
    rw [← insert_erase hve, ← insert_erase hvf, hx, hy, eq]
  rw [hx, hy]
  simpa using hxy

theorem TwoGraph.incidence_identity (h : TwoGraph G U) (p : V → ℝ) :
    (∑ v ∈ U, p v * neighborMass G p v) = 2 * graphMean G p := by
  calc
    _ = ∑ v ∈ U, ∑ e ∈ G with v ∈ e, ∏ x ∈ e, p x := by
      refine sum_congr rfl fun v _ ↦ ?_
      unfold neighborMass incidentEdges
      rw [mul_sum]
      exact sum_congr rfl fun e he ↦ mul_prod_erase e p (mem_filter.mp he).2
    _ = _ := by
      rw [incidence_sum h.contained, graphMean, mul_sum]
      refine sum_congr rfl fun e he ↦ ?_
      rw [h.pair e he, Nat.cast_ofNat]

/-- Endpoints of a maximum matching meet every edge. -/
theorem TwoGraph.matching_cover (h : TwoGraph G U) :
    ∃ M ⊆ G, Set.PairwiseDisjoint (M : Set (Finset V)) id ∧
      G ⊆ (M.biUnion id).biUnion (incidentEdges G) := by
  let A := G.powerset.filter (fun M : Finset (Finset V) ↦ Set.PairwiseDisjoint (M : Set (Finset V)) id)
  have h0 : ∅ ∈ A := by simp [A]
  obtain ⟨M, hM, hmax⟩ := exists_max_image A card ⟨∅, h0⟩
  obtain ⟨hsub, hdis⟩ := mem_filter.mp hM
  have hMG := mem_powerset.mp hsub
  refine ⟨M, hMG, hdis, ?_⟩
  intro e he
  have hc : ¬Disjoint e (M.biUnion id) := by
    intro hd
    have hem : e ∉ M := by
      intro hem'
      have hpos : 0 < e.card := by rw [h.pair e he]; decide
      obtain ⟨v, hv⟩ := card_pos.mp hpos
      exact disjoint_left.mp hd hv (mem_biUnion.mpr ⟨e, hem', hv⟩)
    have hin : insert e M ∈ A := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset he hMG), ?_⟩
      rw [coe_insert]
      exact hdis.insert_of_notMem hem ((disjoint_biUnion_right _ _ _).mp hd)
    have hle := hmax (insert e M) hin
    rw [card_insert_of_notMem hem] at hle
    exact Nat.not_succ_le_self _ hle
  obtain ⟨v, hv, hvM⟩ := not_disjoint_iff.mp hc
  exact mem_biUnion.mpr ⟨v, hvM, mem_filter.mpr ⟨he, hv⟩⟩

theorem TwoGraph.few_edges (h : TwoGraph G U) {t : ℕ} (ht : 0 < t)
    (hm : ¬HasMatching G t) (hs : ¬HasStar G U t) :
    G.card < 2 * t ^ 2 := by
  obtain ⟨M, hMG, hdis, hcov⟩ := h.matching_cover
  have hmt : M.card < t := by
    by_contra! hle
    obtain ⟨N, hN⟩ := powersetCard_nonempty.mpr hle
    obtain ⟨hn, hc⟩ := mem_powersetCard.mp hN
    exact hm ⟨N, mem_powersetCard.mpr ⟨hn.trans hMG, hc⟩,
      fun _ he _ hf ↦ hdis (hn he) (hn hf)⟩
  have hc : (M.biUnion id).card = 2 * M.card := by
    rw [card_biUnion hdis]
    simp only [id_eq]
    rw [sum_const_nat (m := 2) (fun e he ↦ h.pair e (hMG he)), Nat.mul_comm]
  have hU : M.biUnion id ⊆ U := biUnion_subset.mpr fun e he ↦ h.contained e (hMG he)
  calc
    G.card ≤ _ := card_le_card hcov
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _v ∈ M.biUnion id, t := sum_le_sum fun v hv ↦
      (lt_of_not_ge (fun hge ↦ hs ⟨v, hU hv, hge⟩)).le
    _ = 2 * M.card * t := by rw [sum_const, smul_eq_mul, hc]
    _ < 2 * t ^ 2 := by
      rw [sq, ← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hmt (by decide)) ht

/-- Bound the probability of any t disjoint selected edges, including the factorial. -/
theorem SelectionLaw.matching_le (law : SelectionLaw s w chosen U p)
    (h : TwoGraph G U) (t : ℕ) :
    eventMass s w (fun ω ↦ HasMatching (presentEdges G (chosen ω)) t) ≤
      graphMean G p ^ t / (t.factorial : ℝ) := by
  let A := (G.powersetCard t).filter (fun M : Finset (Finset V) ↦ Set.PairwiseDisjoint (M : Set (Finset V)) id)
  let B := fun (M : Finset (Finset V)) (ω : Ω) ↦ M.biUnion id ⊆ chosen ω
  have h0 : ∀ e ∈ G, 0 ≤ ∏ v ∈ e, p v := fun e he ↦
    prod_nonneg fun v hv ↦ law.prob_nonneg v (h.contained e he hv)
  calc
    _ ≤ eventMass s w (fun ω ↦ ∃ M ∈ A, B M ω) := by
      apply eventMass_mono law.nonneg
      rintro ω _ ⟨M, hM, hd⟩
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp hM
      refine ⟨M, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hs.trans (filter_subset _ _), hc⟩, hd⟩,
        biUnion_subset.mpr (fun e he ↦ (mem_filter.mp (hs he)).2)⟩
    _ ≤ _ := eventMass_union_bound law.nonneg A B
    _ = ∑ M ∈ A, ∏ e ∈ M, ∏ v ∈ e, p v := by
      refine sum_congr rfl fun M hM ↦ ?_
      obtain ⟨hc, hd⟩ := mem_filter.mp hM
      have hs := (mem_powersetCard.mp hc).1
      have hu : M.biUnion id ⊆ U := biUnion_subset.mpr fun e he ↦ h.contained e (hs he)
      exact (law.mass_subset hu).trans (prod_biUnion hd)
    _ ≤ ∑ M ∈ G.powersetCard t, ∏ e ∈ M, ∏ v ∈ e, p v :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun M hM _ ↦
        prod_nonneg fun e he ↦ h0 e ((mem_powersetCard.mp hM).1 he)
    _ ≤ _ := sum_prod_powersetCard_le G (fun e ↦ ∏ v ∈ e, p v) h0 t

end Erdos66
end
end
end F69
section F70


/-! Sharp star and matching bounds, and the resulting tail for a weighted graph. -/

section

open Finset
open scoped Classical

noncomputable section

namespace Erdos66

variable {V Ω : Type*} {s : Finset Ω} {w : Ω → ℝ} {chosen : Ω → Finset V}
    {U : Finset V} {p : V → ℝ} {G : Finset (Finset V)}

theorem SelectionLaw.graphMean_nonneg (law : SelectionLaw s w chosen U p) (h : TwoGraph G U) :
    0 ≤ graphMean G p :=
  sum_nonneg fun e he ↦ prod_nonneg fun v hv ↦ law.prob_nonneg v (h.contained e he hv)

theorem SelectionLaw.neighborMass_nonneg (law : SelectionLaw s w chosen U p) (h : TwoGraph G U)
    (v : V) : 0 ≤ neighborMass G p v :=
  sum_nonneg fun e he ↦ prod_nonneg fun u hu ↦
    law.prob_nonneg u (h.contained e (mem_filter.mp he).1 (mem_erase.mp hu).2)

/-- The tail at one specified center. Only the leaves need be disjoint. -/
theorem SelectionLaw.center_le (law : SelectionLaw s w chosen U p)
    (h : TwoGraph G U) {v : V} (hv : v ∈ U) {t : ℕ} (ht : 0 < t) :
    eventMass s w (fun ω ↦ t ≤ (incidentEdges (presentEdges G (chosen ω)) v).card) ≤
      p v * (neighborMass G p v ^ t / (t.factorial : ℝ)) := by
  let A := (incidentEdges G v).powersetCard t
  let strip := fun e : Finset V ↦ e.erase v
  let B := fun (M : Finset (Finset V)) (ω : Ω) ↦ insert v (M.biUnion strip) ⊆ chosen ω
  have h0 : ∀ e ∈ incidentEdges G v, 0 ≤ ∏ x ∈ strip e, p x :=
    fun e he ↦ prod_nonneg fun x hx ↦
      law.prob_nonneg x (h.contained e (mem_filter.mp he).1 (mem_erase.mp hx).2)
  calc
    _ ≤ eventMass s w (fun ω ↦ ∃ M ∈ A, B M ω) := by
      refine eventMass_mono law.nonneg fun ω _ hge ↦ ?_
      obtain ⟨M, hM⟩ := powersetCard_nonempty.mpr hge
      obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hM
      have hM' : M ⊆ incidentEdges G v := by
        intro e he
        obtain ⟨he', hve⟩ := mem_filter.mp (hsub he)
        exact mem_filter.mpr ⟨(mem_filter.mp he').1, hve⟩
      obtain ⟨e, he⟩ := card_pos.mp (hc.symm ▸ ht : 0 < M.card)
      obtain ⟨he', hve⟩ := mem_filter.mp (hsub he)
      refine ⟨M, mem_powersetCard.mpr ⟨hM', hc⟩, insert_subset ((mem_filter.mp he').2 hve) ?_⟩
      exact biUnion_subset.mpr fun f hf ↦
        (erase_subset _ _).trans (mem_filter.mp (mem_filter.mp (hsub hf)).1).2
    _ ≤ _ := eventMass_union_bound law.nonneg A B
    _ = ∑ M ∈ A, p v * ∏ e ∈ M, ∏ x ∈ strip e, p x := by
      refine sum_congr rfl fun M hM ↦ ?_
      have hsub := (mem_powersetCard.mp hM).1
      have hd : Set.PairwiseDisjoint (M : Set (Finset V)) strip :=
        fun _ he _ hf ↦ h.incident_disjoint (hsub he) (hsub hf)
      have hnu : v ∉ M.biUnion strip := by simp [strip]
      have hu : insert v (M.biUnion strip) ⊆ U := insert_subset hv (biUnion_subset.mpr
        fun e he ↦ (erase_subset _ _).trans (h.contained e (mem_filter.mp (hsub he)).1))
      exact (law.mass_subset hu).trans (by rw [prod_insert hnu, prod_biUnion hd])
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_prod_powersetCard_le (incidentEdges G v) (fun e ↦ ∏ x ∈ strip e, p x) h0 t)
        (law.prob_nonneg v hv)

/-- The unconditioned mass of a selected star of size t+1. -/
theorem SelectionLaw.star_le (law : SelectionLaw s w chosen U p) (h : TwoGraph G U)
    {Δ : ℝ} (hd : ∀ v ∈ U, neighborMass G p v ≤ Δ) (t : ℕ) :
    eventMass s w (fun ω ↦ HasStar (presentEdges G (chosen ω)) U (t+1)) ≤
      2 * graphMean G p * Δ ^ t / ((t+1).factorial : ℝ) := by
  let E := fun v ω ↦ t + 1 ≤ (incidentEdges (presentEdges G (chosen ω)) v).card
  calc
    _ ≤ ∑ v ∈ U, eventMass s w (E v) := eventMass_union_bound law.nonneg U E
    _ ≤ ∑ v ∈ U, (p v * neighborMass G p v) * Δ ^ t / ((t+1).factorial : ℝ) := by
      refine sum_le_sum fun v hv ↦ (law.center_le h hv (Nat.succ_pos t)).trans ?_
      rw [pow_succ', ← mul_div_assoc, ← mul_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (law.neighborMass_nonneg h v) (hd v hv) _)
          (mul_nonneg (law.prob_nonneg v hv) (law.neighborMass_nonneg h v)))
        (Nat.cast_nonneg _)
    _ = _ := by
      simp only [div_eq_mul_inv]
      rw [← sum_mul, ← sum_mul, h.incidence_identity]

theorem SelectionLaw.many_edges_le (law : SelectionLaw s w chosen U p) (h : TwoGraph G U)
    {Δ : ℝ} (hd : ∀ v ∈ U, neighborMass G p v ≤ Δ) (t : ℕ) :
    eventMass s w (fun ω ↦ 2 * (t+1)^2 ≤ (presentEdges G (chosen ω)).card) ≤
      (graphMean G p ^ (t+1) + 2 * graphMean G p * Δ ^ t) / ((t+1).factorial : ℝ) := by
  let E := fun ω ↦ HasMatching (presentEdges G (chosen ω)) (t+1)
  let F := fun ω ↦ HasStar (presentEdges G (chosen ω)) U (t+1)
  calc
    _ ≤ eventMass s w (fun ω ↦ E ω ∨ F ω) := by
      refine eventMass_mono law.nonneg fun ω _ hge ↦ ?_
      by_contra! hno
      exact not_lt_of_ge hge ((h.present (chosen ω)).few_edges (Nat.succ_pos t) hno.1 hno.2)
    _ ≤ _ := eventMass_or law.nonneg E F
    _ ≤ _ := by
      rw [add_div]
      exact add_le_add (law.matching_le h (t+1)) (law.star_le h hd t)

/-- Each distinct edge may represent several ordered solutions. -/
def graphWeight (G : Finset (Finset V)) (C : Finset V) (b : Finset V → ℝ) : ℝ :=
  ∑ e ∈ presentEdges G C, b e

theorem graphWeight_le_card {b : Finset V → ℝ} {B : ℝ}
    (hb : ∀ e ∈ G, b e ≤ B) (C : Finset V) :
    graphWeight G C b ≤ ((presentEdges G C).card : ℝ) * B := by
  unfold graphWeight
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun e he ↦ hb e (mem_filter.mp he).1

theorem SelectionLaw.large_weight_le (law : SelectionLaw s w chosen U p) (h : TwoGraph G U)
    {Δ B : ℝ} (hd : ∀ v ∈ U, neighborMass G p v ≤ Δ) (hB : 0 ≤ B)
    {b : Finset V → ℝ} (hb : ∀ e ∈ G, b e ≤ B) (t : ℕ) :
    eventMass s w (fun ω ↦ (↑(2 * (t+1)^2 : ℕ) : ℝ) * B < graphWeight G (chosen ω) b) ≤
      (graphMean G p ^ (t+1) + 2 * graphMean G p * Δ ^ t) / ((t+1).factorial : ℝ) := by
  apply le_trans _ (law.many_edges_le h hd t)
  refine eventMass_mono law.nonneg fun ω _ hlt ↦ ?_
  by_contra! hs
  exact not_lt_of_ge ((graphWeight_le_card hb _).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs.le) hB)) hlt

end Erdos66
end
end
end F70
section F71


/-! The second factorial moment for arbitrary independent Bernoulli parameters.
The diagonal is removed before applying the inclusion law. -/

section

open Finset
open scoped Classical

noncomputable section

namespace Erdos66

variable {V Ω : Type*} {s : Finset Ω} {w : Ω → ℝ} {chosen : Ω → Finset V}
    {U : Finset V} {p : V → ℝ} {G : Finset (Finset V)}

theorem SelectionLaw.mean_graphWeight (law : SelectionLaw s w chosen U p)
    (h : TwoGraph G U) (b : Finset V → ℝ) :
    (∑ ω ∈ s, w ω * graphWeight G (chosen ω) b) =
      ∑ e ∈ G, (∏ v ∈ e, p v) * b e := by
  simp only [graphWeight, presentEdges, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun e he ↦ ?_
  rw [← law.joint _ (h.contained e he), sum_mul, sum_filter]

/-- Ordered distinct pairs in a fixed realization. -/
theorem present_second_factorial (G : Finset (Finset V)) (C : Finset V) :
    ((presentEdges G C).card : ℝ) * ((presentEdges G C).card - 1 : ℝ) =
      ∑ e ∈ G, ∑ f ∈ G.erase e, if e ∪ f ⊆ C then (1 : ℝ) else 0 := by
  let M := presentEdges G C
  have eq : ((presentEdges G C).card : ℝ) * ((presentEdges G C).card - 1 : ℝ) =
      ∑ e ∈ G, if e ⊆ C then ((M.card : ℝ) - 1) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  rw [eq]
  refine sum_congr rfl fun e he ↦ ?_
  by_cases h : e ⊆ C
  · have hm : e ∈ M := mem_filter.mpr ⟨he, h⟩
    simp only [union_subset_iff, h, true_and, ↓reduceIte, sum_boole]
    rw [filter_erase]
    change (M.card : ℝ) - 1 = ↑(M.erase e).card
    rw [← card_erase_add_one hm, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  · simp [union_subset_iff, h]

theorem SelectionLaw.second_factorial_identity (law : SelectionLaw s w chosen U p)
    (h : TwoGraph G U) :
    (∑ ω ∈ s, w ω * (((presentEdges G (chosen ω)).card : ℝ) *
      ((presentEdges G (chosen ω)).card - 1 : ℝ))) =
    ∑ e ∈ G, ∑ f ∈ G.erase e, ∏ v ∈ e ∪ f, p v := by
  simp only [present_second_factorial, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun e he ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun f hf ↦ ?_
  rw [← sum_filter]
  exact law.joint _ (union_subset (h.contained e he) (h.contained f (mem_erase.mp hf).2))

theorem TwoGraph.joint_pair_le (h : TwoGraph G U) (hp : ∀ v ∈ U, 0 ≤ p v)
    {e f : Finset V} (he : e ∈ G) (hf : f ∈ G) (hne : e ≠ f) :
    (∏ x ∈ e ∪ f, p x) ≤ (∏ x ∈ e, p x) *
      ((∏ x ∈ f, p x) + ∑ v ∈ e, if v ∈ f then ∏ x ∈ f.erase v, p x else 0) := by
  have h0 : 0 ≤ ∏ x ∈ e, p x := prod_nonneg fun x hx ↦ hp x (h.contained e he hx)
  have hf0 : 0 ≤ ∏ x ∈ f, p x := prod_nonneg fun x hx ↦ hp x (h.contained f hf hx)
  have hs : ∀ v ∈ e, 0 ≤ if v ∈ f then ∏ x ∈ f.erase v, p x else 0 := by
    intro v _
    split_ifs
    · exact prod_nonneg fun x hx ↦ hp x (h.contained f hf (mem_erase.mp hx).2)
    · exact le_rfl
  by_cases hd : Disjoint e f
  · rw [prod_union hd]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sum_nonneg hs)) h0
  obtain ⟨v, hve, hvf⟩ := not_disjoint_iff.mp hd
  have hd' := h.incident_disjoint (v := v) (mem_filter.mpr ⟨he, hve⟩)
    (mem_filter.mpr ⟨hf, hvf⟩) hne
  have hsep : Disjoint e (f.erase v) := by
    refine disjoint_left.mpr fun x hxe hxf ↦ ?_
    exact disjoint_left.mp hd' (mem_erase.mpr ⟨(mem_erase.mp hxf).1, hxe⟩) hxf
  rw [← union_erase_of_mem hve f, prod_union hsep]
  apply mul_le_mul_of_nonneg_left _ h0
  refine le_trans ?_ (le_add_of_nonneg_left hf0)
  simpa only [hvf, ↓reduceIte] using single_le_sum hs hve

theorem TwoGraph.sum_joint_pair_le (h : TwoGraph G U) (hp : ∀ v ∈ U, 0 ≤ p v)
    {Δ : ℝ} (hd : ∀ v ∈ U, neighborMass G p v ≤ Δ)
    {e : Finset V} (he : e ∈ G) :
    (∑ f ∈ G.erase e, ∏ v ∈ e ∪ f, p v) ≤
      (∏ v ∈ e, p v) * (graphMean G p + 2 * Δ) := by
  let q := fun f : Finset V ↦ (∏ x ∈ f, p x) +
    ∑ v ∈ e, if v ∈ f then ∏ x ∈ f.erase v, p x else 0
  have h0 : 0 ≤ ∏ x ∈ e, p x := prod_nonneg fun x hx ↦ hp x (h.contained e he hx)
  calc
    _ ≤ ∑ f ∈ G.erase e, (∏ v ∈ e, p v) * q f := by
      refine sum_le_sum fun f hf ↦ ?_
      exact h.joint_pair_le hp he (mem_erase.mp hf).2 (mem_erase.mp hf).1.symm
    _ = (∏ v ∈ e, p v) * ∑ f ∈ G.erase e, q f := (mul_sum _ _ _).symm
    _ ≤ (∏ v ∈ e, p v) * ∑ f ∈ G, q f := by
      refine mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (erase_subset e G) ?_) h0
      intro f hf _
      refine add_nonneg (prod_nonneg fun x hx ↦ hp x (h.contained f hf hx)) ?_
      refine sum_nonneg fun v _ ↦ ?_
      split_ifs
      · exact prod_nonneg fun x hx ↦ hp x (h.contained f hf (mem_erase.mp hx).2)
      · exact le_rfl
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ h0
      unfold q
      rw [sum_add_distrib, sum_comm (s := G) (t := e)]
      refine add_le_add le_rfl ?_
      calc
        _ ≤ ∑ _v ∈ e, Δ := by
          refine sum_le_sum fun v hv ↦ ?_
          rw [← sum_filter]
          exact hd v (h.contained e he hv)
        _ = _ := by rw [sum_const, nsmul_eq_mul, h.pair e he, Nat.cast_ofNat]

/-- Expected number of ordered pairs of different present edges. -/
theorem SelectionLaw.second_factorial_le (law : SelectionLaw s w chosen U p)
    (h : TwoGraph G U) {Δ : ℝ} (hd : ∀ v ∈ U, neighborMass G p v ≤ Δ) :
    (∑ ω ∈ s, w ω * (((presentEdges G (chosen ω)).card : ℝ) *
      ((presentEdges G (chosen ω)).card - 1 : ℝ))) ≤
      graphMean G p * (graphMean G p + 2 * Δ) := by
  rw [law.second_factorial_identity h]
  calc
    _ ≤ ∑ e ∈ G, (∏ v ∈ e, p v) * (graphMean G p + 2 * Δ) :=
      sum_le_sum fun e he ↦ h.sum_joint_pair_le law.prob_nonneg hd he
    _ = _ := (sum_mul _ _ _).symm

end Erdos66
end
end
end F71
section F72


/-! Independent Bernoulli choices, with arbitrary real success probabilities.
    All sums are on the original sample space, including the truncated tests. -/

section

open Finset
open scoped Classical

noncomputable section
namespace Erdos66
variable {V I : Type*}

/-- Probability of selecting exactly X among the coordinates in U. -/
def bernoulliWeight (U : Finset V) (p : V → ℝ) (X : Finset V) : ℝ :=
  (∏ v ∈ X, p v) * ∏ v ∈ U \ X, (1 - p v)

theorem bernoulli_total (U : Finset V) (p : V → ℝ) :
    ∑ X ∈ U.powerset, bernoulliWeight U p X = 1 := by
  unfold bernoulliWeight
  rw [← prod_add p (fun v ↦ 1 - p v)]
  simp

theorem bernoulli_joint {U T : Finset V} (p : V → ℝ) (ht : T ⊆ U) :
    ∑ X ∈ U.powerset with T ⊆ X, bernoulliWeight U p X = ∏ v ∈ T, p v := by
  let q (v : V) := if v ∈ T then (0 : ℝ) else 1 - p v
  have he : (∏ v ∈ U, (p v + q v)) = ∏ v ∈ T, p v := by
    calc
      _ = ∏ v ∈ U, if v ∈ T then p v else 1 := by
        refine prod_congr rfl fun v _ ↦ ?_
        by_cases hv : v ∈ T <;> simp [q, hv]
      _ = _ := by rw [prod_ite_mem, inter_eq_right.mpr ht]
  rw [← he, prod_add, sum_filter]
  refine sum_congr rfl fun X _ ↦ ?_
  by_cases h : T ⊆ X
  · simp only [h, ↓reduceIte, bernoulliWeight]
    congr 1
    refine prod_congr rfl fun v hv ↦ ?_
    have hvt : v ∉ T := fun hv' ↦ (mem_sdiff.mp hv).2 (h hv')
    simp [q, hvt]
  · obtain ⟨v, hv, hv'⟩ := not_subset.mp h
    have hz : (∏ i ∈ U \ X, q i) = 0 :=
      prod_eq_zero (mem_sdiff.mpr ⟨ht hv, hv'⟩) (by simp [q, hv])
    simp [h, hz]

theorem bernoulli_law (U : Finset V) (p : V → ℝ) (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1) :
    SelectionLaw U.powerset (bernoulliWeight U p) id U p where
  nonneg _ hX := mul_nonneg
    (prod_nonneg fun v hv ↦ (hp v (mem_powerset.mp hX hv)).1)
    (prod_nonneg fun v hv ↦ sub_nonneg.mpr (hp v (mem_sdiff.mp hv).1).2)
  prob_nonneg v hv := (hp v hv).1
  joint _ ht := bernoulli_joint p ht

/-- A statistic sees only the choices indexed by S. -/
def usesOnly (S : Finset V) (F : Finset V → ℝ) : Prop :=
  ∀ X Y : Finset V, (∀ v ∈ S, v ∈ X ↔ v ∈ Y) → F X = F Y

def bernoulliMean (U : Finset V) (p : V → ℝ) (F : Finset V → ℝ) : ℝ :=
  ∑ X ∈ U.powerset, bernoulliWeight U p X * F X

theorem bernoulli_const (U : Finset V) (p : V → ℝ) (x : ℝ) :
    bernoulliMean U p (fun _ ↦ x) = x := by
  rw [bernoulliMean, ← sum_mul, bernoulli_total, one_mul]

theorem bernoulli_split {S T : Finset V} (p : V → ℝ) (h : Disjoint S T)
    (F : Finset V → ℝ) :
    bernoulliMean (S ∪ T) p F =
      bernoulliMean S p (fun Y ↦ bernoulliMean T p (fun Z ↦ F (Y ∪ Z))) := by
  unfold bernoulliMean
  simp only [mul_sum]
  rw [← sum_product']
  have hd := disjoint_left.mp h
  refine sum_bij' (fun X _ ↦ (X ∩ S, X ∩ T)) (fun P _ ↦ P.1 ∪ P.2) ?_ ?_ ?_ ?_ ?_
  · intro X _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩
  · rintro ⟨Y, Z⟩ hP
    simp only [mem_product, mem_powerset] at hP
    exact mem_powerset.mpr (union_subset_union hP.1 hP.2)
  · intro X hX
    have hsub := mem_powerset.mp hX
    change X ∩ S ∪ X ∩ T = X
    rw [← inter_union_distrib_left, inter_eq_left.mpr hsub]
  · rintro ⟨Y,Z⟩ hP
    simp only [mem_product, mem_powerset] at hP
    apply Prod.ext <;> ext v <;> simp only [mem_union, mem_inter] <;> grind
  · intro X hX
    have hsub := mem_powerset.mp hX
    have hu : X ∩ S ∪ X ∩ T = X := by
      rw [← inter_union_distrib_left, inter_eq_left.mpr hsub]
    have hx : Disjoint (X ∩ S) (X ∩ T) := h.mono inter_subset_right inter_subset_right
    have hu' : (S ∪ T) \ X = (S \ (X ∩ S)) ∪ (T \ (X ∩ T)) := by
      ext v
      simp only [mem_union, mem_sdiff, mem_inter]
      tauto
    have hx' : Disjoint (S \ (X ∩ S)) (T \ (X ∩ T)) := h.mono sdiff_subset sdiff_subset
    have hprod : (∏ v ∈ X, p v) = (∏ v ∈ X ∩ S, p v) * ∏ v ∈ X ∩ T, p v := by
      rw [← prod_union hx, hu]
    simp only [bernoulliWeight, hu, hu', hprod, prod_union hx']
    ring

theorem bernoulli_restrict {U S : Finset V} (p : V → ℝ) {F : Finset V → ℝ}
    (hs : S ⊆ U) (hf : usesOnly S F) : bernoulliMean U p F = bernoulliMean S p F := by
  conv_lhs => rw [← union_sdiff_of_subset hs]
  rw [bernoulli_split p disjoint_sdiff]
  congr 1
  funext Y
  refine Eq.trans ?_ (bernoulli_const (U \ S) p (F Y))
  unfold bernoulliMean
  refine sum_congr rfl fun Z hZ ↦ congrArg _ (hf _ _ ?_)
  intro v hv
  have hn : v ∉ Z := fun h ↦ (mem_sdiff.mp (mem_powerset.mp hZ h)).2 hv
  simp [hn]


theorem bernoulli_independent {U S T : Finset V} (p : V → ℝ) {F G : Finset V → ℝ}
    (hs : S ⊆ U) (ht : T ⊆ U) (h : Disjoint S T) (hf : usesOnly S F) (hg : usesOnly T G) :
    bernoulliMean U p (fun X ↦ F X * G X) =
      bernoulliMean U p F * bernoulliMean U p G := by
  have hfg : usesOnly (S ∪ T) (fun X ↦ F X * G X) :=
    fun X Y he ↦ congrArg₂ (· * ·) (hf X Y fun v hv ↦ he v (mem_union_left _ hv))
      (hg X Y fun v hv ↦ he v (mem_union_right _ hv))
  rw [bernoulli_restrict p (union_subset hs ht) hfg, bernoulli_restrict p hs hf,
      bernoulli_restrict p ht hg, bernoulli_split p h]
  unfold bernoulliMean
  rw [sum_mul]
  refine sum_congr rfl fun Y hY ↦ ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun Z hZ ↦ ?_
  have hf' : F (Y ∪ Z) = F Y := by
    apply hf
    intro v hv
    have hn : v ∉ Z := fun hv' ↦ disjoint_left.mp h hv (mem_powerset.mp hZ hv')
    simp [hn]
  have hg' : G (Y ∪ Z) = G Z := by
    apply hg
    intro v hv
    have hn : v ∉ Y := fun hv' ↦ disjoint_left.mp h (mem_powerset.mp hY hv') hv
    simp [hn]
  dsimp only
  rw [hf', hg']
  ring

theorem bernoulli_product {U : Finset V} (p : V → ℝ) (s : Finset I)
    (S : I → Finset V) (F : I → Finset V → ℝ)
    (hs : ∀ i ∈ s, S i ⊆ U)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (S i) (S j))
    (hf : ∀ i ∈ s, usesOnly (S i) (F i)) :
    bernoulliMean U p (fun X ↦ ∏ i ∈ s, F i X) =
      ∏ i ∈ s, bernoulliMean U p (F i) := by
  induction s using Finset.induction_on with
  | empty => simp [bernoulli_const]
  | @insert a s ha ih =>
    have h1 := mem_insert_self a s
    have h2 : ∀ i ∈ s, i ∈ insert a s := fun _ hi ↦ mem_insert_of_mem hi
    have hsub : s.biUnion S ⊆ U := by
      intro v hv
      obtain ⟨i, hi, hv'⟩ := mem_biUnion.mp hv
      exact hs i (h2 i hi) hv'
    have hd' : Disjoint (S a) (s.biUnion S) := by
      refine disjoint_left.mpr fun v hv hv' ↦ ?_
      obtain ⟨i, hi, hv''⟩ := mem_biUnion.mp hv'
      exact disjoint_left.mp (hd a h1 i (h2 i hi) (by grind)) hv hv''
    have hf' : usesOnly (s.biUnion S) (fun X ↦ ∏ i ∈ s, F i X) := by
      intro X Y h
      exact prod_congr rfl fun i hi ↦ hf i (h2 i hi) X Y fun v hv ↦
        h v (mem_biUnion.mpr ⟨i, hi, hv⟩)
    simp only [prod_insert ha]
    rw [bernoulli_independent p (hs a h1) hsub hd' (hf a h1) hf']
    rw [ih (fun i hi ↦ hs i (h2 i hi))
      (fun i hi j hj ↦ hd i (h2 i hi) j (h2 j hj)) (fun i hi ↦ hf i (h2 i hi))]

end Erdos66
end
end
end F72
section F73


/-! Single-hit truncation on the original finite sample space, §6.3. -/

section

open Finset
open scoped Classical

noncomputable section

namespace Erdos66

variable {V Ω : Type*} {s : Finset Ω} {w : Ω → ℝ} {chosen : Ω → Finset V}
    {U : Finset V} {p : V → ℝ} {G : Finset (Finset V)} {B : ℝ} {b : Finset V → ℝ}

/-- A column pair contributes its edge weight exactly when there is a unique hit. -/
def singleHit (G : Finset (Finset V)) (b : Finset V → ℝ) (C : Finset V) : ℝ :=
  if (presentEdges G C).card = 1 then graphWeight G C b else 0

def multipleHit (G : Finset (Finset V)) (C : Finset V) : ℝ :=
  if 2 ≤ (presentEdges G C).card then 1 else 0

theorem TwoGraph.present_congr (h : TwoGraph G U) {C D : Finset V}
    (he : ∀ v ∈ U, v ∈ C ↔ v ∈ D) : presentEdges G C = presentEdges G D := by
  refine filter_congr fun e he' ↦ ?_
  exact ⟨fun h' v hv ↦ (he v (h.contained e he' hv)).mp (h' hv),
    fun h' v hv ↦ (he v (h.contained e he' hv)).mpr (h' hv)⟩

theorem TwoGraph.singleHit_local (h : TwoGraph G U) (b : Finset V → ℝ) :
    usesOnly U (singleHit G b) := by
  intro C D he
  unfold singleHit graphWeight
  rw [h.present_congr he]

theorem TwoGraph.multipleHit_local (h : TwoGraph G U) :
    usesOnly U (multipleHit G) := by
  intro C D he
  unfold multipleHit
  rw [h.present_congr he]

theorem graphWeight_nonneg (h0 : ∀ e ∈ G, 0 ≤ b e) (C : Finset V) :
    0 ≤ graphWeight G C b :=
  sum_nonneg fun e he ↦ h0 e (mem_filter.mp he).1

theorem singleHit_le_weight (h0 : ∀ e ∈ G, 0 ≤ b e) (C : Finset V) :
    singleHit G b C ≤ graphWeight G C b := by
  unfold singleHit
  split_ifs
  · exact le_rfl
  · exact graphWeight_nonneg h0 C

theorem singleHit_mem (hB : 0 ≤ B) (hb : ∀ e ∈ G, b e ∈ Set.Icc (0 : ℝ) B)
    (C : Finset V) : singleHit G b C ∈ Set.Icc (0 : ℝ) B := by
  unfold singleHit
  split_ifs with he
  · refine ⟨graphWeight_nonneg (fun e he ↦ (hb e he).1) C, ?_⟩
    simpa only [he, Nat.cast_one, one_mul] using
      graphWeight_le_card (fun e he ↦ (hb e he).2) C
  · exact ⟨le_rfl, hB⟩

theorem weight_sub_singleHit (G : Finset (Finset V)) (b : Finset V → ℝ) (C : Finset V) :
    graphWeight G C b - singleHit G b C = multipleHit G C * graphWeight G C b := by
  unfold singleHit multipleHit
  by_cases h : (presentEdges G C).card = 0
  · have h0 := card_eq_zero.mp h
    simp [graphWeight, h0]
  by_cases h1 : (presentEdges G C).card = 1
  · simp [h1]
  have h2 : 2 ≤ (presentEdges G C).card := by omega
  simp [h1, h2]

theorem multipleHit_le_factorial (G : Finset (Finset V)) (C : Finset V) :
    multipleHit G C ≤ ((presentEdges G C).card : ℝ) * ((presentEdges G C).card - 1 : ℝ) := by
  unfold multipleHit
  split_ifs with h
  · have h' : (2 : ℝ) ≤ (presentEdges G C).card := by exact_mod_cast h
    exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  · by_cases h0 : (presentEdges G C).card = 0
    · simp [h0]
    have h1 : (presentEdges G C).card = 1 := by omega
    simp [h1]

theorem weight_loss_le_factorial (hB : 0 ≤ B) (hb : ∀ e ∈ G, b e ≤ B) (C : Finset V) :
    graphWeight G C b - singleHit G b C ≤
      B * (((presentEdges G C).card : ℝ) * ((presentEdges G C).card - 1 : ℝ)) := by
  rw [weight_sub_singleHit]
  by_cases h : 2 ≤ (presentEdges G C).card
  · simp only [multipleHit, h, ↓reduceIte, one_mul]
    have h' : (2 : ℝ) ≤ (presentEdges G C).card := by exact_mod_cast h
    refine (graphWeight_le_card hb C).trans ?_
    rw [mul_comm _ B]
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)) hB
  · have h0 : multipleHit G C = 0 := by simp [multipleHit, h]
    rw [h0, zero_mul]
    exact mul_nonneg hB (h0 ▸ multipleHit_le_factorial G C)

theorem SelectionLaw.expected_multipleHit_le (law : SelectionLaw s w chosen U p)
    (h : TwoGraph G U) {Δ : ℝ} (hd : ∀ v ∈ U, neighborMass G p v ≤ Δ) :
    (∑ ω ∈ s, w ω * multipleHit G (chosen ω)) ≤
      graphMean G p * (graphMean G p + 2 * Δ) :=
  le_trans (sum_le_sum fun ω hω ↦
    mul_le_mul_of_nonneg_left (multipleHit_le_factorial G (chosen ω)) (law.nonneg ω hω))
      (law.second_factorial_le h hd)

theorem SelectionLaw.expected_singleHit_loss_le (law : SelectionLaw s w chosen U p)
    (h : TwoGraph G U) {Δ : ℝ} (hd : ∀ v ∈ U, neighborMass G p v ≤ Δ)
    (hB : 0 ≤ B) (hb : ∀ e ∈ G, b e ≤ B) :
    (∑ e ∈ G, (∏ v ∈ e, p v) * b e) -
      (∑ ω ∈ s, w ω * singleHit G b (chosen ω)) ≤
      B * (graphMean G p * (graphMean G p + 2 * Δ)) := by
  rw [← law.mean_graphWeight h b, ← sum_sub_distrib]
  apply le_trans _ (mul_le_mul_of_nonneg_left (law.second_factorial_le h hd) hB)
  rw [mul_sum]
  refine sum_le_sum fun ω hω ↦ ?_
  rw [← mul_sub, mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (weight_loss_le_factorial hB hb _) (law.nonneg ω hω)

theorem SelectionLaw.expected_singleHit_le (law : SelectionLaw s w chosen U p)
    (h : TwoGraph G U) (h0 : ∀ e ∈ G, 0 ≤ b e) :
    (∑ ω ∈ s, w ω * singleHit G b (chosen ω)) ≤
      ∑ e ∈ G, (∏ v ∈ e, p v) * b e := by
  rw [← law.mean_graphWeight h b]
  exact sum_le_sum fun ω hω ↦
    mul_le_mul_of_nonneg_left (singleHit_le_weight h0 _) (law.nonneg ω hω)

end Erdos66
end
end
end F73
section F74


/-! Turning a table of ordered multiplicities into a weighted graph.
The maps refer to the original random variables and need be injective
and disjoint only on the two finite sets of labels. -/

section

open Finset
open scoped Classical
noncomputable section

namespace Erdos66

structure BipartiteLabels (α β V : Type*) where
  left : Finset α
  right : Finset β
  l : α → V
  r : β → V
  l_inj : Set.InjOn l left
  r_inj : Set.InjOn r right
  sep : ∀ a ∈ left, ∀ b ∈ right, l a ≠ r b

namespace BipartiteLabels

variable {α β V : Type*} (A : BipartiteLabels α β V) (m : α → β → ℕ)

def vertices := A.left.image A.l ∪ A.right.image A.r

def pair (p : α × β) : Finset V := {A.l p.1, A.r p.2}

def active := (A.left ×ˢ A.right).filter (fun p ↦ 0 < m p.1 p.2)

def edges := (A.active m).image A.pair

def weight (e : Finset V) : ℝ :=
  ∑ p ∈ A.left ×ˢ A.right with A.pair p = e, (m p.1 p.2 : ℝ)

theorem l_mem {a : α} (ha : a ∈ A.left) : A.l a ∈ A.vertices :=
  mem_union_left _ (mem_image_of_mem _ ha)

theorem r_mem {b : β} (hb : b ∈ A.right) : A.r b ∈ A.vertices :=
  mem_union_right _ (mem_image_of_mem _ hb)

theorem pair_inj : Set.InjOn A.pair (A.left ×ˢ A.right : Finset (α × β)) := by
  intro x hx y hy h
  obtain ⟨hx₁,hx₂⟩ := mem_product.mp hx
  obtain ⟨hy₁,hy₂⟩ := mem_product.mp hy
  have hl : A.l x.1 ∈ A.pair y := h ▸ (show A.l x.1 ∈ A.pair x by simp [pair])
  have hr : A.r x.2 ∈ A.pair y := h ▸ (show A.r x.2 ∈ A.pair x by simp [pair])
  simp only [pair, mem_insert, mem_singleton] at hl hr
  exact Prod.ext (A.l_inj hx₁ hy₁ (hl.resolve_right (A.sep _ hx₁ _ hy₂)))
    (A.r_inj hx₂ hy₂ (hr.resolve_left (A.sep _ hy₁ _ hx₂).symm))

theorem mem_edges {e : Finset V} :
    e ∈ A.edges m ↔ ∃ a ∈ A.left, ∃ b ∈ A.right, 0 < m a b ∧ {A.l a, A.r b} = e := by
  constructor
  · intro he
    obtain ⟨⟨a,b⟩, hp, h⟩ := mem_image.mp he
    obtain ⟨hp, hm⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    exact ⟨a,ha,b,hb,hm,h⟩
  · rintro ⟨a,ha,b,hb,hm,h⟩
    exact mem_image.mpr ⟨(a,b), mem_filter.mpr ⟨mk_mem_product ha hb, hm⟩, h⟩

theorem twoGraph : TwoGraph (A.edges m) A.vertices where
  contained e he := by
    obtain ⟨a, ha, b, hb, _, rfl⟩ := (A.mem_edges m).mp he
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact A.l_mem ha
    · exact A.r_mem hb
  pair e he := by
    obtain ⟨a, ha, b, hb, _, rfl⟩ := (A.mem_edges m).mp he
    exact card_pair (A.sep _ ha _ hb)

theorem weight_pair {a : α} {b : β} (ha : a ∈ A.left) (hb : b ∈ A.right) :
    A.weight m {A.l a, A.r b} = m a b := by
  have H : (A.left ×ˢ A.right).filter (fun p ↦ A.pair p = {A.l a, A.r b}) = {(a,b)} := by
    ext p
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hp,he⟩
      exact A.pair_inj hp (mk_mem_product ha hb) he
    · rintro rfl
      exact ⟨mk_mem_product ha hb, rfl⟩
  rw [weight, H, sum_singleton]

theorem weight_bounds {M : ℝ} (hm : ∀ a ∈ A.left, ∀ b ∈ A.right, (m a b : ℝ) ≤ M) :
    ∀ e ∈ A.edges m, A.weight m e ∈ Set.Icc (1 : ℝ) M := by
  intro e he
  obtain ⟨a, ha, b, hb, h, rfl⟩ := (A.mem_edges m).mp he
  rw [A.weight_pair m ha hb]
  exact ⟨by exact_mod_cast (show 1 ≤ m a b from h), hm a ha b hb⟩

theorem sum_edges (f : Finset V → ℝ) :
    (∑ e ∈ A.edges m, f e) =
      ∑ a ∈ A.left, ∑ b ∈ A.right, if 0 < m a b then f {A.l a, A.r b} else 0 := by
  unfold edges active
  rw [sum_image (A.pair_inj.mono (filter_subset _ _)), sum_filter, sum_product]
  rfl

theorem weighted_sum (f : Finset V → ℝ) :
    (∑ e ∈ A.edges m, f e * A.weight m e) =
      ∑ a ∈ A.left, ∑ b ∈ A.right, f {A.l a, A.r b} * m a b := by
  rw [A.sum_edges m]
  refine sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ ?_
  rw [A.weight_pair m ha hb]
  by_cases h : 0 < m a b
  · simp [h]
  · simp [Nat.eq_zero_of_not_pos h]

theorem weightedMean (p : V → ℝ) :
    (∑ e ∈ A.edges m, (∏ v ∈ e, p v) * A.weight m e) =
      ∑ a ∈ A.left, ∑ b ∈ A.right, (p (A.l a) * p (A.r b)) * m a b := by
  rw [A.weighted_sum m]
  exact sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ by rw [prod_pair (A.sep a ha b hb)]

theorem graphWeight_eq (C : Finset V) :
    graphWeight (A.edges m) C (A.weight m) =
      ∑ a ∈ A.left, ∑ b ∈ A.right,
        if A.l a ∈ C ∧ A.r b ∈ C then (m a b : ℝ) else 0 := by
  unfold graphWeight presentEdges
  rw [sum_filter, A.sum_edges m]
  refine sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ ?_
  rw [A.weight_pair m ha hb]
  by_cases h : 0 < m a b
  · simp [h, insert_subset_iff]
  · simp [Nat.eq_zero_of_not_pos h]

end BipartiteLabels
end Erdos66
end
end
end F74
section F75


/-! Independence of disjoint columns survives truncation. We count the
multi-hit columns on the full probability space, without conditioning. -/

section

open Finset
open scoped Classical

noncomputable section

namespace Erdos66

variable {V Ω I : Type*} {s : Finset Ω} {w : Ω → ℝ} {chosen : Ω → Finset V}
    {U : Finset V} {p : V → ℝ} {J : Finset I} {S : I → Finset V}

/-- Used also for the smallest earlier summands in §7. -/
theorem SelectionLaw.many_selected (law : SelectionLaw s w chosen U p)
    {T : Finset V} (hT : T ⊆ U) (t : ℕ) :
    eventMass s w (fun ω ↦ t ≤ (T ∩ chosen ω).card) ≤
      (∑ i ∈ T, p i) ^ t / (t.factorial : ℝ) := by
  let E := fun (A : Finset V) ω ↦ A ⊆ chosen ω
  calc
    _ ≤ eventMass s w (fun ω ↦ ∃ A ∈ T.powersetCard t, E A ω) := by
      refine eventMass_mono law.nonneg fun ω _ h ↦ ?_
      obtain ⟨A, hA⟩ := powersetCard_nonempty.mpr h
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp hA
      exact ⟨A, mem_powersetCard.mpr ⟨hs.trans inter_subset_left, hc⟩, hs.trans inter_subset_right⟩
    _ ≤ _ := eventMass_union_bound law.nonneg _ E
    _ = ∑ A ∈ T.powersetCard t, ∏ i ∈ A, p i :=
      sum_congr rfl fun _ hA ↦ law.mass_subset ((mem_powersetCard.mp hA).1.trans hT)
    _ ≤ _ := sum_prod_powersetCard_le _ _ (fun i hi ↦ law.prob_nonneg i (hT hi)) t

/-- A family of binary local functions on disjoint coordinates is again an
independent selection, with one Bernoulli parameter for each function. -/
theorem bernoulli_binary_law (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1)
    (hs : ∀ i ∈ J, S i ⊆ U)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (S i) (S j))
    {F : I → Finset V → ℝ} (hl : ∀ i ∈ J, usesOnly (S i) (F i))
    (hb : ∀ i ∈ J, ∀ X ∈ U.powerset, F i X = 0 ∨ F i X = 1) :
    SelectionLaw U.powerset (bernoulliWeight U p) (fun X ↦ J.filter (fun i ↦ F i X = 1))
      J (fun i ↦ bernoulliMean U p (F i)) where
  nonneg := (bernoulli_law U p hp).nonneg
  prob_nonneg i hi := by
    refine sum_nonneg fun X hX ↦ mul_nonneg ((bernoulli_law U p hp).nonneg X hX) ?_
    rcases hb i hi X hX with h | h <;> simp [h]
  joint T ht := by
    rw [← bernoulli_product p T S F (fun i hi ↦ hs i (ht hi))
      (fun i hi j hj ↦ hd i (ht hi) j (ht hj)) (fun i hi ↦ hl i (ht hi))]
    rw [sum_filter, bernoulliMean]
    refine sum_congr rfl fun X hX ↦ ?_
    split_ifs with h
    · have he : (∏ i ∈ T, F i X) = 1 :=
        prod_eq_one fun i hi ↦ (mem_filter.mp (h hi)).2
      rw [he, mul_one]
    · obtain ⟨i, hi, hn⟩ := not_subset.mp h
      have hn' : F i X ≠ 1 := fun h1 ↦ hn (mem_filter.mpr ⟨ht hi, h1⟩)
      rw [prod_eq_zero hi ((hb i (ht hi) X hX).resolve_right hn'), mul_zero]

theorem TwoGraph.enlarge {G : Finset (Finset V)} (h : TwoGraph G U)
    {T : Finset V} (ht : U ⊆ T) : TwoGraph G T :=
  ⟨fun e he ↦ (h.contained e he).trans ht, h.pair⟩

/-- Column pairs are indexed by J, and S i is the set of variables read by i. -/
theorem many_multiple_columns_le (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1)
    (hs : ∀ i ∈ J, S i ⊆ U)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (S i) (S j))
    {G : I → Finset (Finset V)} (hg : ∀ i ∈ J, TwoGraph (G i) (S i))
    {Δ : I → ℝ} (hΔ : ∀ i ∈ J, ∀ v ∈ U, neighborMass (G i) p v ≤ Δ i)
    (t : ℕ) :
    eventMass U.powerset (bernoulliWeight U p)
      (fun X ↦ t ≤ (J.filter (fun i ↦ 2 ≤ (presentEdges (G i) X).card)).card) ≤
      (∑ i ∈ J, graphMean (G i) p * (graphMean (G i) p + 2 * Δ i)) ^ t /
        (t.factorial : ℝ) := by
  have law := bernoulli_law U p hp
  let F := fun i ↦ multipleHit (G i)
  have hl : ∀ i ∈ J, usesOnly (S i) (F i) := fun i hi ↦ (hg i hi).multipleHit_local
  have hb : ∀ i ∈ J, ∀ X ∈ U.powerset, F i X = 0 ∨ F i X = 1 := by
    intro i _ X _
    unfold F multipleHit
    split_ifs <;> simp
  have law' := bernoulli_binary_law hp hs hd hl hb
  calc
    _ ≤ eventMass U.powerset (bernoulliWeight U p)
        (fun X ↦ t ≤ (J ∩ J.filter (fun i ↦ F i X = 1)).card) := by
      refine eventMass_mono law.nonneg fun X _ h ↦ h.trans (card_le_card ?_)
      intro i hi
      obtain ⟨hij, h2⟩ := mem_filter.mp hi
      exact mem_inter.mpr ⟨hij, mem_filter.mpr ⟨hij, by simp [F, multipleHit, h2]⟩⟩
    _ ≤ _ := law'.many_selected (Subset.refl J) t
    _ ≤ _ := by
      refine div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (sum_nonneg law'.prob_nonneg) (sum_le_sum ?_) _) (Nat.cast_nonneg _)
      exact fun i hi ↦ law.expected_multipleHit_le ((hg i hi).enlarge (hs i hi)) (hΔ i hi)

/-- Deterministic error when no column has too many hits and few have multiple hits. -/
theorem column_truncation_cost {G : I → Finset (Finset V)} {b : I → Finset V → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ i ∈ J, ∀ e ∈ G i, b i e ≤ B)
    (C : Finset V) {k t : ℕ}
    (hk : (J.filter (fun i ↦ 2 ≤ (presentEdges (G i) C).card)).card ≤ k)
    (ht : ∀ i ∈ J, (presentEdges (G i) C).card ≤ t) :
    (∑ i ∈ J, graphWeight (G i) C (b i)) - (∑ i ∈ J, singleHit (G i) (b i) C)
      ≤ (k : ℝ) * (t * B) := by
  rw [← sum_sub_distrib]
  let M := J.filter (fun i ↦ 2 ≤ (presentEdges (G i) C).card)
  calc
    _ = ∑ i ∈ M, graphWeight (G i) C (b i) := by
      simp only [weight_sub_singleHit, multipleHit, M, sum_filter, ite_mul, one_mul, zero_mul]
    _ ≤ ∑ _i ∈ M, (t : ℝ) * B := by
      refine sum_le_sum fun i hi ↦ ?_
      have h' := (mem_filter.mp hi).1
      exact (graphWeight_le_card (hb i h') C).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ht i h')) hB)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (mul_nonneg (Nat.cast_nonneg t) hB)

end Erdos66
end
end
end F75
section F76


/-! Exponential bounds for the exceptional events in §§6–7. -/

section

open Finset Real
open scoped Classical

noncomputable section

namespace Erdos66

variable {V Ω I : Type*} {s : Finset Ω} {w : Ω → ℝ} {chosen : Ω → Finset V}
    {U : Finset V} {p : V → ℝ} {J : Finset I} {S : I → Finset V}

/-- Discarding the factorial is sufficient at the scales used here. -/
theorem power_factorial_le_exp {m R : ℝ} (hm : 0 ≤ m) (hr : m ≤ exp (-R)) (k : ℕ) :
    m ^ k / (k.factorial : ℝ) ≤ exp (-(k : ℝ) * R) := by
  have hfac : (1 : ℝ) ≤ (k.factorial : ℝ) := by
    exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos k)
  rw [neg_mul, ← mul_neg, exp_nat_mul]
  exact (div_le_self (pow_nonneg hm _) hfac).trans (pow_le_pow_left₀ hm hr k)

theorem graph_tail_le_exp {m Δ R : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ Δ)
    (hm' : m ≤ exp (-R)) (hd' : Δ ≤ exp (-R)) (t : ℕ) :
    (m ^ (t+1) + 2 * m * Δ ^ t) / ((t+1).factorial : ℝ) ≤
      3 * exp (-(↑(t+1 : ℕ) : ℝ) * R) := by
  have hfac : (1 : ℝ) ≤ ((t+1).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos (t+1))
  rw [neg_mul, ← mul_neg, exp_nat_mul]
  refine (div_le_self (by positivity) hfac).trans ?_
  calc
    _ ≤ exp (-R) ^ (t+1) + 2 * exp (-R) * exp (-R) ^ t :=
      add_le_add (pow_le_pow_left₀ hm hm' _)
        (mul_le_mul (mul_le_mul_of_nonneg_left hm' (by norm_num))
          (pow_le_pow_left₀ hd hd' _) (pow_nonneg hd _) (by positivity))
    _ = _ := by rw [pow_succ]; ring

theorem SelectionLaw.many_edges_exp (law : SelectionLaw s w chosen U p)
    {G : Finset (Finset V)} (h : TwoGraph G U) {R : ℝ}
    (hm : graphMean G p ≤ exp (-R)) (hd : ∀ v ∈ U, neighborMass G p v ≤ exp (-R)) (t : ℕ) :
    eventMass s w (fun ω ↦ 2 * (t+1)^2 ≤ (presentEdges G (chosen ω)).card) ≤
      3 * exp (-(↑(t+1 : ℕ) : ℝ) * R) :=
  (law.many_edges_le h hd t).trans
    (graph_tail_le_exp (law.graphMean_nonneg h) (exp_pos _).le hm le_rfl t)

theorem SelectionLaw.many_selected_exp (law : SelectionLaw s w chosen U p)
    {T : Finset V} (hT : T ⊆ U) {R : ℝ} (hm : (∑ v ∈ T, p v) ≤ exp (-R)) (t : ℕ) :
    eventMass s w (fun ω ↦ t ≤ (T ∩ chosen ω).card) ≤ exp (-(t : ℝ) * R) :=
  (law.many_selected hT t).trans
    (power_factorial_le_exp (sum_nonneg fun v hv ↦ law.prob_nonneg v (hT hv)) hm t)

/-- The only independence between columns is that their vertex sets are disjoint.
No independence is required between different targets or carries. -/
theorem column_truncation_tail (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1)
    (hs : ∀ i ∈ J, S i ⊆ U)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (S i) (S j))
    {G : I → Finset (Finset V)} (hg : ∀ i ∈ J, TwoGraph (G i) (S i))
    {b : I → Finset V → ℝ} {B R R' : ℝ}
    (hB : 0 ≤ B) (hb : ∀ i ∈ J, ∀ e ∈ G i, b i e ≤ B)
    (hμ : ∀ i ∈ J, graphMean (G i) p ≤ exp (-R))
    (hΔ : ∀ i ∈ J, ∀ v ∈ U, neighborMass (G i) p v ≤ exp (-R))
    (hm : (∑ i ∈ J, graphMean (G i) p * (graphMean (G i) p + 2 * exp (-R))) ≤ exp (-R'))
    (k t : ℕ) :
    eventMass U.powerset (bernoulliWeight U p)
      (fun C ↦ (k : ℝ) * (↑(2 * (t+1)^2 : ℕ) * B) <
        (∑ i ∈ J, graphWeight (G i) C (b i)) - ∑ i ∈ J, singleHit (G i) (b i) C) ≤
      exp (-(k : ℝ) * R') + (J.card : ℝ) * (3 * exp (-(↑(t+1 : ℕ) : ℝ) * R)) := by
  let E := fun C ↦ k ≤ (J.filter (fun i ↦ 2 ≤ (presentEdges (G i) C).card)).card
  let F := fun i C ↦ 2 * (t+1)^2 ≤ (presentEdges (G i) C).card
  have law := bernoulli_law U p hp
  have hm0 : 0 ≤ ∑ i ∈ J, graphMean (G i) p * (graphMean (G i) p + 2 * exp (-R)) := by
    refine sum_nonneg fun i hi ↦ ?_
    have h' := law.graphMean_nonneg ((hg i hi).enlarge (hs i hi))
    positivity
  calc
    _ ≤ eventMass U.powerset (bernoulliWeight U p) (fun C ↦ E C ∨ ∃ i ∈ J, F i C) := by
      refine eventMass_mono law.nonneg fun C _ h ↦ ?_
      by_contra! hno
      exact not_lt_of_ge (column_truncation_cost hB hb C (lt_of_not_ge hno.1).le
        (fun i hi ↦ (lt_of_not_ge (hno.2 i hi)).le)) h
    _ ≤ _ := eventMass_or law.nonneg E _
    _ ≤ _ := by
      apply add_le_add
      · exact (many_multiple_columns_le hp hs hd hg hΔ k).trans
          (power_factorial_le_exp hm0 hm k)
      · refine (eventMass_union_bound law.nonneg J F).trans ?_
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun i hi ↦ law.many_edges_exp
          ((hg i hi).enlarge (hs i hi)) (hμ i hi) (hΔ i hi) t

end Erdos66
end
end
end F76
section F77


/-! The directed multiplicity table and its simple graph have the same
weighted count. For the star estimate it suffices to dominate the two
one-vertex sums by the corresponding counts with multiplicities. -/

section

open Finset
open scoped Classical

noncomputable section

namespace Erdos66.BipartiteLabels

variable {α β V : Type*} (A : BipartiteLabels α β V) (m : α → β → ℕ) (p : V → ℝ)

theorem graphMean_le (hp : ∀ v ∈ A.vertices, 0 ≤ p v) :
    graphMean (A.edges m) p ≤
      ∑ a ∈ A.left, ∑ b ∈ A.right, p (A.l a) * p (A.r b) * m a b := by
  rw [← A.weightedMean m p]
  refine sum_le_sum fun e he ↦ ?_
  refine le_mul_of_one_le_right
    (prod_nonneg fun v hv ↦ hp v ((A.twoGraph m).contained e he hv)) ?_
  obtain ⟨a, ha, b, hb, hm, rfl⟩ := (A.mem_edges m).mp he
  rw [A.weight_pair m ha hb]
  exact_mod_cast (show 1 ≤ m a b from hm)

theorem neighborMass_left {a : α} (ha : a ∈ A.left) :
    neighborMass (A.edges m) p (A.l a) =
      ∑ b ∈ A.right with 0 < m a b, p (A.r b) := by
  rw [neighborMass, incidentEdges, sum_filter, A.sum_edges m, sum_eq_single_of_mem a ha]
  · rw [sum_filter]
    refine sum_congr rfl fun b hb ↦ ?_
    have hn : A.l a ∉ ({A.r b} : Finset V) := fun h ↦ A.sep a ha b hb (mem_singleton.mp h)
    simp [erase_insert hn]
  · intro x hx hne
    refine sum_eq_zero fun b hb ↦ ?_
    have h₁ : A.l a ≠ A.l x := fun h ↦ hne (A.l_inj hx ha h.symm)
    simp [h₁, A.sep a ha b hb]

theorem neighborMass_right {b : β} (hb : b ∈ A.right) :
    neighborMass (A.edges m) p (A.r b) =
      ∑ a ∈ A.left with 0 < m a b, p (A.l a) := by
  rw [neighborMass, incidentEdges, sum_filter, A.sum_edges m, sum_comm,
    sum_eq_single_of_mem b hb]
  · rw [sum_filter]
    refine sum_congr rfl fun a ha ↦ ?_
    have hn : A.r b ∉ ({A.l a} : Finset V) := fun h ↦ (A.sep a ha b hb).symm (mem_singleton.mp h)
    rw [pair_comm (A.l a) (A.r b)]
    simp [erase_insert hn]
  · intro y hy hne
    refine sum_eq_zero fun a ha ↦ ?_
    have h₁ : A.r b ≠ A.r y := fun h ↦ hne (A.r_inj hy hb h.symm)
    simp [h₁, (A.sep a ha b hb).symm]

theorem neighborMass_le (hp : ∀ v ∈ A.vertices, 0 ≤ p v) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hL : ∀ a ∈ A.left, (∑ b ∈ A.right, p (A.r b) * m a b) ≤ Δ)
    (hR : ∀ b ∈ A.right, (∑ a ∈ A.left, p (A.l a) * m a b) ≤ Δ) (v : V) :
    neighborMass (A.edges m) p v ≤ Δ := by
  by_cases hv : v ∈ A.vertices
  · rcases mem_union.mp hv with hl | hr
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp hl
      rw [A.neighborMass_left m p ha, sum_filter]
      refine le_trans (sum_le_sum ?_) (hL a ha)
      intro b hb
      have hn := hp _ (A.r_mem hb)
      split_ifs with h
      · exact le_mul_of_one_le_right hn (by exact_mod_cast (show 1 ≤ m a b from h))
      · exact mul_nonneg hn (Nat.cast_nonneg _)
    · obtain ⟨b, hb, rfl⟩ := mem_image.mp hr
      rw [A.neighborMass_right m p hb, sum_filter]
      refine le_trans (sum_le_sum ?_) (hR b hb)
      intro a ha
      have hn := hp _ (A.l_mem ha)
      split_ifs with h
      · exact le_mul_of_one_le_right hn (by exact_mod_cast (show 1 ≤ m a b from h))
      · exact mul_nonneg hn (Nat.cast_nonneg _)
  · have hz : incidentEdges (A.edges m) v = ∅ := by
      exact filter_eq_empty_iff.mpr fun e he hve ↦ hv ((A.twoGraph m).contained e he hve)
    rw [neighborMass, hz, sum_empty]
    exact hΔ

end Erdos66.BipartiteLabels
end
end
end F77
section F78


/-! The exponential-moment argument for bounded independent sums.
    The weights and the supports of the statistics are explicit. -/

section
open Finset Real
open scoped Classical

noncomputable section
namespace Erdos66
variable {Ω I V : Type*}

theorem exp_chord (t : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    exp (t*x) ≤ 1 + (exp t - 1) * x := by
  have h : 1 ≤ (1-x) * exp (-(t*x)) + x * exp (t - t*x) := by
    calc
      (1 : ℝ) = (1-x) * (-(t*x)+1) + x * (t - t*x + 1) := by ring
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (add_one_le_exp _) (sub_nonneg.mpr hx.2))
        (mul_le_mul_of_nonneg_left (add_one_le_exp _) hx.1)
  rw [exp_neg, exp_sub, ← one_div, ← mul_div_assoc, ← mul_div_assoc, ← add_div,
    le_div_iff₀ (exp_pos _)] at h
  linarith

theorem exponential_one_bound {s : Finset Ω} {w F : Ω → ℝ}
    (hw : ∀ x ∈ s, 0 ≤ w x) (hs : ∑ x ∈ s, w x = 1)
    {B : ℝ} (hb : 0 < B) (hf : ∀ x ∈ s, F x ∈ Set.Icc (0 : ℝ) B) (t : ℝ) :
    (∑ x ∈ s, w x * exp (t * (F x / B))) ≤
      exp ((exp t - 1) * ((∑ x ∈ s, w x * F x) / B)) := by
  calc
    _ ≤ ∑ x ∈ s, w x * (1 + (exp t - 1) * (F x / B)) := by
      exact sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (exp_chord t
        ⟨div_nonneg (hf x hx).1 hb.le, (div_le_one hb).mpr (hf x hx).2⟩) (hw x hx)
    _ = (exp t - 1) * ((∑ x ∈ s, w x * F x) / B) + 1 := by
      simp only [mul_add, mul_one, sum_add_distrib, hs]
      rw [add_comm, sum_div, mul_sum]
      congr 1
      exact sum_congr rfl fun x _ ↦ by ring
    _ ≤ _ := add_one_le_exp _

/-- Only the factorisation of the exponential moment is needed. -/
theorem bounded_sum_tail {s : Finset Ω} {w : Ω → ℝ} {J : Finset I} {F : I → Ω → ℝ}
    {B : ℝ} (hb : 0 < B)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hs : ∑ x ∈ s, w x = 1)
    (hf : ∀ i ∈ J, ∀ x ∈ s, F i x ∈ Set.Icc (0 : ℝ) B) (t a : ℝ)
    (hfactor : (∑ x ∈ s, w x * ∏ i ∈ J, exp (t * (F i x / B))) =
      ∏ i ∈ J, ∑ x ∈ s, w x * exp (t * (F i x / B))) :
    eventMass s w (fun x ↦ a ≤ t * ((∑ i ∈ J, F i x) / B)) ≤
      exp ((exp t - 1) * ((∑ i ∈ J, ∑ x ∈ s, w x * F i x) / B) - a) := by
  rw [exp_sub, le_div_iff₀ (exp_pos _)]
  calc
    _ ≤ ∑ x ∈ s, w x * ∏ i ∈ J, exp (t * (F i x / B)) := by
      rw [eventMass, sum_filter, sum_mul]
      refine sum_le_sum fun x hx ↦ ?_
      rw [← exp_sum, ← mul_sum, ← sum_div]
      split_ifs with he
      · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (hw x hx)
      · rw [zero_mul]
        exact mul_nonneg (hw x hx) (exp_pos _).le
    _ = _ := hfactor
    _ ≤ _ := by
      rw [sum_div, mul_sum, exp_sum]
      exact Finset.prod_le_prod (fun i _ ↦ sum_nonneg fun x hx ↦
        mul_nonneg (hw x hx) (exp_pos _).le)
        fun i hi ↦ exponential_one_bound hw hs hb (hf i hi) t

theorem bernoulli_sum_tail {U : Finset V} {p : V → ℝ} (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1)
    {J : Finset I} {F : I → Finset V → ℝ} {S : I → Finset V}
    (hs : ∀ i ∈ J, S i ⊆ U)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (S i) (S j))
    (hl : ∀ i ∈ J, usesOnly (S i) (F i)) {B : ℝ} (hb : 0 < B)
    (hf : ∀ i ∈ J, ∀ x ∈ U.powerset, F i x ∈ Set.Icc (0 : ℝ) B) (t a : ℝ) :
    eventMass U.powerset (bernoulliWeight U p)
      (fun x ↦ a ≤ t * ((∑ i ∈ J, F i x) / B)) ≤
      exp ((exp t - 1) * ((∑ i ∈ J, bernoulliMean U p (F i)) / B) - a) := by
  refine bounded_sum_tail hb (bernoulli_law U p hp).nonneg
    (bernoulli_total U p) hf t a ?_
  apply bernoulli_product p J S (fun i x ↦ exp (t * (F i x / B))) hs hd
  intro i hi x y h
  dsimp only
  rw [hl i hi x y h]


/-- If the proposed threshold is at least exp(t) times the mean,
the exponent is at most (1-t) z/B. This also covers mean zero. -/
theorem bounded_upper_tail {s : Finset Ω} {w : Ω → ℝ} {J : Finset I} {F : I → Ω → ℝ}
    {B : ℝ} (hb : 0 < B)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hs : ∑ x ∈ s, w x = 1)
    (hf : ∀ i ∈ J, ∀ x ∈ s, F i x ∈ Set.Icc (0 : ℝ) B)
    {t z : ℝ} (ht : 0 ≤ t)
    (hz : exp t * (∑ i ∈ J, ∑ x ∈ s, w x * F i x) ≤ z)
    (hfactor : (∑ x ∈ s, w x * ∏ i ∈ J, exp (t * (F i x / B))) =
      ∏ i ∈ J, ∑ x ∈ s, w x * exp (t * (F i x / B))) :
    eventMass s w (fun x ↦ z ≤ ∑ i ∈ J, F i x) ≤ exp ((1 - t) * (z / B)) := by
  apply le_trans _ ((bounded_sum_tail hb hw hs hf t (t * (z / B)) hfactor).trans ?_)
  · exact eventMass_mono hw fun _ _ hx ↦
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hx hb.le) ht
  · have h0 : 0 ≤ ∑ i ∈ J, ∑ x ∈ s, w x * F i x :=
      sum_nonneg fun i hi ↦ sum_nonneg fun x hx ↦ mul_nonneg (hw x hx) (hf i hi x hx).1
    rw [exp_le_exp, sub_mul (1 : ℝ), one_mul]
    refine sub_le_sub ?_ le_rfl
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hb.le

theorem bernoulli_upper_tail {U : Finset V} {p : V → ℝ} (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1)
    {J : Finset I} {F : I → Finset V → ℝ} {S : I → Finset V}
    (hs : ∀ i ∈ J, S i ⊆ U)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (S i) (S j))
    (hl : ∀ i ∈ J, usesOnly (S i) (F i)) {B : ℝ} (hb : 0 < B)
    (hf : ∀ i ∈ J, ∀ x ∈ U.powerset, F i x ∈ Set.Icc (0 : ℝ) B)
    {t z : ℝ} (ht : 0 ≤ t) (hz : exp t * (∑ i ∈ J, bernoulliMean U p (F i)) ≤ z) :
    eventMass U.powerset (bernoulliWeight U p)
      (fun x ↦ z ≤ ∑ i ∈ J, F i x) ≤ exp ((1 - t) * (z / B)) := by
  refine bounded_upper_tail hb (bernoulli_law U p hp).nonneg
    (bernoulli_total U p) hf ht hz ?_
  apply bernoulli_product p J S (fun i x ↦ exp (t * (F i x / B))) hs hd
  intro i hi x y h
  dsimp only
  rw [hl i hi x y h]

/-- A two-sided estimate for the weight-one part of the column sum. -/
theorem bernoulli_deviation {U : Finset V} {p : V → ℝ} (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1)
    {J : Finset I} {F : I → Finset V → ℝ} {S : I → Finset V}
    (hs : ∀ i ∈ J, S i ⊆ U)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (S i) (S j))
    (hl : ∀ i ∈ J, usesOnly (S i) (F i))
    (hf : ∀ i ∈ J, ∀ x ∈ U.powerset, F i x ∈ Set.Icc (0 : ℝ) 1)
    {t z μ : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hμ : μ = ∑ i ∈ J, bernoulliMean U p (F i)) :
    eventMass U.powerset (bernoulliWeight U p)
      (fun x ↦ z ≤ |(∑ i ∈ J, F i x) - μ|) ≤
      2 * exp (t^2 * μ - t*z) := by
  have hw := (bernoulli_law U p hp).nonneg
  have h0 : 0 ≤ μ := by
    rw [hμ]
    exact sum_nonneg fun i hi ↦ sum_nonneg fun x hx ↦ mul_nonneg (hw x hx) (hf i hi x hx).1
  let X (x : Finset V) := ∑ i ∈ J, F i x
  have hdir (u : ℝ) (hu : |u| ≤ 1) (hu' : u^2 = t^2) :
      eventMass U.powerset (bernoulliWeight U p)
        (fun x ↦ t*z ≤ u * (X x - μ)) ≤ exp (t^2 * μ - t*z) := by
    have h := bernoulli_sum_tail hp hs hd hl one_pos hf u (t*z + u*μ)
    simp only [div_one, ← hμ] at h
    refine (eventMass_mono hw ?_).trans (h.trans ?_)
    · intro x _ hx
      change t*z ≤ u * (X x - μ) at hx
      change t*z + u*μ ≤ u * X x
      linarith
    · apply exp_le_exp.mpr
      have hbound := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le hu)
      rw [hu'] at hbound
      linarith [mul_le_mul_of_nonneg_right hbound h0]
  have ht' : |t| ≤ 1 := (abs_of_nonneg ht.1).le.trans ht.2
  have hu := hdir t ht' rfl
  have hl' := hdir (-t) (by simpa using ht') (neg_sq t)
  rw [two_mul]
  refine (eventMass_mono hw ?_).trans ((eventMass_or hw _ _).trans (add_le_add hu hl'))
  intro x _ hx
  change z ≤ |X x - μ| at hx
  have hh := mul_le_mul_of_nonneg_left hx ht.1
  rcases le_total 0 (X x - μ) with h | h
  · left
    rwa [abs_of_nonneg h] at hh
  · right
    rwa [abs_of_nonpos h, mul_neg, ← neg_mul] at hh

end Erdos66
end
end
end F78
section F79


/-! One carry and one target. The supports are specified on the original
Bernoulli variables. A multiple hit is discarded in both parts simultaneously. -/

section
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos66

structure ColumnTest (I V : Type*) where
  indices : Finset I
  edges : I → Finset (Finset V)
  weight : I → Finset V → ℝ

namespace ColumnTest
variable {I V : Type*} (T : ColumnTest I V) {U : Finset V} {p : V → ℝ}

def raw (C : Finset V) := ∑ i ∈ T.indices, graphWeight (T.edges i) C (T.weight i)

def truncated (C : Finset V) := ∑ i ∈ T.indices, singleHit (T.edges i) (T.weight i) C

def productMean (p : V → ℝ) (b : I → Finset V → ℝ) :=
  ∑ i ∈ T.indices, ∑ e ∈ T.edges i, (∏ v ∈ e, p v) * b i e

def light (i : I) (e : Finset V) := if T.weight i e ≤ 1 then T.weight i e else 0

def heavy (i : I) (e : Finset V) := if T.weight i e ≤ 1 then 0 else T.weight i e

def part (b : I → Finset V → ℝ) (C : Finset V) :=
  ∑ i ∈ T.indices, singleHit (T.edges i) (b i) C

def partMean (U : Finset V) (p : V → ℝ) (b : I → Finset V → ℝ) :=
  ∑ i ∈ T.indices, bernoulliMean U p (singleHit (T.edges i) (b i))

theorem split_weight (i : I) (e : Finset V) : T.weight i e = T.light i e + T.heavy i e := by
  unfold light heavy
  split_ifs <;> simp

theorem split_single (i : I) (C : Finset V) :
    singleHit (T.edges i) (T.weight i) C = singleHit (T.edges i) (T.light i) C +
      singleHit (T.edges i) (T.heavy i) C := by
  unfold singleHit graphWeight
  split_ifs
  · rw [← sum_add_distrib]
    exact sum_congr rfl fun e _ ↦ T.split_weight i e
  · simp

theorem split_truncated (C : Finset V) : T.truncated C = T.part T.light C + T.part T.heavy C := by
  simp only [truncated, part, T.split_single, sum_add_distrib]

theorem split_mean (U : Finset V) (p : V → ℝ) :
    T.partMean U p T.weight = T.partMean U p T.light + T.partMean U p T.heavy := by
  simp only [partMean, bernoulliMean, T.split_single, mul_add, sum_add_distrib]

structure Valid (U : Finset V) (p : V → ℝ) (S : I → Finset V) (B M H R D : ℝ) : Prop where
  subset : ∀ i ∈ T.indices, S i ⊆ U
  disjoint : ∀ i ∈ T.indices, ∀ j ∈ T.indices, i ≠ j → Disjoint (S i) (S j)
  graph : ∀ i ∈ T.indices, TwoGraph (T.edges i) (S i)
  bounds : ∀ i ∈ T.indices, ∀ e ∈ T.edges i, T.weight i e ∈ Set.Icc (0 : ℝ) B
  total : T.productMean p T.weight ≤ M
  repeated : T.productMean p T.heavy ≤ H
  small : ∀ i ∈ T.indices, graphMean (T.edges i) p ≤ exp (-R)
  degree : ∀ i ∈ T.indices, ∀ v ∈ U, neighborMass (T.edges i) p v ≤ exp (-R)
  second : (∑ i ∈ T.indices, graphMean (T.edges i) p *
    (graphMean (T.edges i) p + 2 * exp (-R))) ≤ exp (-D)

variable {T} {S : I → Finset V} {B M H R D : ℝ}

namespace Valid

theorem light_bounds (h : T.Valid U p S B M H R D) {i : I} (hi : i ∈ T.indices)
    {e : Finset V} (he : e ∈ T.edges i) : T.light i e ∈ Set.Icc (0 : ℝ) 1 := by
  unfold light
  split_ifs with h'
  · exact ⟨(h.bounds i hi e he).1,h'⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem heavy_bounds (h : T.Valid U p S B M H R D) (hB : 0 ≤ B)
    {i : I} (hi : i ∈ T.indices) {e : Finset V} (he : e ∈ T.edges i) :
    T.heavy i e ∈ Set.Icc (0 : ℝ) B := by
  unfold heavy
  split_ifs
  · exact ⟨le_rfl,hB⟩
  · exact h.bounds i hi e he

theorem heavy_nonneg (h : T.Valid U p S B M H R D) (hB : 0 ≤ B)
    (C : Finset V) : 0 ≤ T.part T.heavy C :=
  sum_nonneg fun _ hi ↦ (singleHit_mem hB (fun _ he ↦ h.heavy_bounds hB hi he) C).1

theorem heavy_mean_nonneg (h : T.Valid U p S B M H R D) (hB : 0 ≤ B)
    (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1) : 0 ≤ T.partMean U p T.heavy :=
  sum_nonneg fun _ hi ↦ sum_nonneg fun C hC ↦
    mul_nonneg ((bernoulli_law U p hp).nonneg C hC)
      (singleHit_mem hB (fun _ he ↦ h.heavy_bounds hB hi he) C).1

theorem mean_upper (h : T.Valid U p S B M H R D)
    (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1) {b : I → Finset V → ℝ}
    (hb : ∀ i ∈ T.indices, ∀ e ∈ T.edges i, 0 ≤ b i e) :
    T.partMean U p b ≤ T.productMean p b :=
  sum_le_sum fun i hi ↦ (bernoulli_law U p hp).expected_singleHit_le
    ((h.graph i hi).enlarge (h.subset i hi)) (hb i hi)

theorem mean_lower (h : T.Valid U p S B M H R D) (hB : 0 ≤ B)
    (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1) :
    T.productMean p T.weight - T.partMean U p T.weight ≤ B * exp (-D) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left h.second hB)
  rw [productMean, partMean, ← sum_sub_distrib, mul_sum]
  exact sum_le_sum fun i hi ↦ (bernoulli_law U p hp).expected_singleHit_loss_le
    ((h.graph i hi).enlarge (h.subset i hi)) (h.degree i hi) hB
      (fun e he ↦ (h.bounds i hi e he).2)

theorem raw_loss (h : T.Valid U p S B M H R D) (hB : 0 ≤ B)
    (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1) (k t : ℕ) :
    eventMass U.powerset (bernoulliWeight U p)
      (fun C ↦ (k : ℝ) * (↑(2 * (t+1)^2 : ℕ) * B) < T.raw C - T.truncated C) ≤
      exp (-(k : ℝ) * D) + (T.indices.card : ℝ) * (3 * exp (-(↑(t+1 : ℕ) : ℝ) * R)) :=
  column_truncation_tail hp h.subset h.disjoint h.graph hB
    (fun i hi e he ↦ (h.bounds i hi e he).2) h.small h.degree h.second k t

theorem light_tail (h : T.Valid U p S B M H R D) (hB : 0 ≤ B)
    (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (z : ℝ) :
    eventMass U.powerset (bernoulliWeight U p)
      (fun C ↦ z ≤ |T.part T.light C - T.partMean U p T.light|) ≤
      2 * exp (t^2*M-t*z) := by
  have h₁ := h.mean_upper hp (b := T.weight) (fun i hi e he ↦ (h.bounds i hi e he).1)
  rw [T.split_mean] at h₁
  have h₂ : T.partMean U p T.light ≤ M :=
    (le_add_of_nonneg_right (h.heavy_mean_nonneg hB hp)).trans (h₁.trans h.total)
  refine (bernoulli_deviation hp h.subset h.disjoint (F := fun i ↦ singleHit (T.edges i) (T.light i))
    (fun i hi ↦ (h.graph i hi).singleHit_local _) (fun i hi C _ ↦
      singleHit_mem zero_le_one (fun _ he ↦ h.light_bounds hi he) C) ht
        (z := z) (μ := T.partMean U p T.light) rfl).trans ?_
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (sub_le_sub (mul_le_mul_of_nonneg_left h₂ (sq_nonneg t)) le_rfl)) (by norm_num)

theorem heavy_tail (h : T.Valid U p S B M H R D) (hB : 0 < B)
    (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1) {u z : ℝ} (hu : 0 ≤ u) (hz : exp u * H ≤ z) :
    eventMass U.powerset (bernoulliWeight U p) (fun C ↦ z ≤ T.part T.heavy C) ≤
      exp ((1-u)*(z/B)) := by
  have h₁ := h.mean_upper hp (b := T.heavy)
    (fun _ hi _ he ↦ (h.heavy_bounds hB.le hi he).1)
  refine bernoulli_upper_tail hp h.subset h.disjoint (F := fun i ↦ singleHit (T.edges i) (T.heavy i))
    (fun i hi ↦ (h.graph i hi).singleHit_local _) hB (fun _ hi C _ ↦
      singleHit_mem hB.le (fun _ he ↦ h.heavy_bounds hB.le hi he) C) hu ?_
  exact (mul_le_mul_of_nonneg_left (h₁.trans h.repeated) (exp_pos _).le).trans hz

theorem truncated_tail (h : T.Valid U p S B M H R D) (hB : 0 < B)
    (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1) {t u z y : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hu : 0 ≤ u) (hy : exp u * H ≤ y) :
    eventMass U.powerset (bernoulliWeight U p) (fun C ↦
      z+y+B*exp (-D) ≤ |T.truncated C - T.productMean p T.weight|) ≤
      2 * exp (t^2*M-t*z) + exp ((1-u)*(y/B)) := by
  have hw := (bernoulli_law U p hp).nonneg
  have hhigh := h.mean_upper hp (b := T.heavy)
    (fun _ hi _ he ↦ (h.heavy_bounds hB.le hi he).1)
  have hh0 := h.heavy_mean_nonneg hB.le hp
  have hh : T.partMean U p T.heavy ≤ y := by
    refine (hhigh.trans h.repeated).trans (le_trans ?_ hy)
    exact le_mul_of_one_le_left (hh0.trans (hhigh.trans h.repeated)) (one_le_exp_iff.mpr hu)
  have hlower := h.mean_lower hB.le hp
  have hupper := h.mean_upper hp (b := T.weight) (fun i hi e he ↦ (h.bounds i hi e he).1)
  rw [T.split_mean] at hlower hupper
  let E := fun C ↦ z ≤ |T.part T.light C - T.partMean U p T.light|
  let F := fun C ↦ y ≤ T.part T.heavy C
  refine le_trans ?_ ((eventMass_or hw (E := E) (F := F)).trans
    (add_le_add (h.light_tail hB.le hp ht z) (h.heavy_tail hB hp hu hy)))
  apply eventMass_mono hw
  intro C _ hC
  by_contra! hno
  have hie := abs_lt.mp (lt_of_not_ge (show ¬ E C from hno.1))
  have hih : T.part T.heavy C < y := lt_of_not_ge hno.2
  rw [T.split_truncated] at hC
  apply (not_lt_of_ge hC)
  rw [abs_lt]
  constructor <;> linarith only [hlower,hupper,hh,hh0,hie.1,hie.2,hih,
    h.heavy_nonneg hB.le C,mul_pos hB (exp_pos (-D))]

theorem truncated_le_raw (h : T.Valid U p S B M H R D) (C : Finset V) :
    T.truncated C ≤ T.raw C := sum_le_sum fun i hi ↦
      singleHit_le_weight (fun e he ↦ (h.bounds i hi e he).1) C

end Valid
end ColumnTest
end Erdos66
end
end
end F79
section F80


/-! Deterministic inputs to the near-scale probability estimate. -/

section

open Real Finset
open scoped Classical
noncomputable section

namespace Erdos66.BipartiteLabels

variable {α β V I : Type*}

def tableMean (A : BipartiteLabels α β V) (p : V → ℝ) (m : α → β → ℕ) :=
  ∑ a ∈ A.left, ∑ b ∈ A.right, p (A.l a) * p (A.r b) * m a b

theorem heavyMean (A : BipartiteLabels α β V) (p : V → ℝ) (m : α → β → ℕ) :
    (∑ e ∈ A.edges m, (∏ v ∈ e, p v) * (if A.weight m e ≤ 1 then 0 else A.weight m e)) =
      A.tableMean p (fun a b ↦ Digit.repeated (m a b)) := by
  rw [A.sum_edges m]
  refine sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ ?_
  rw [A.weight_pair m ha hb, prod_pair (A.sep _ ha _ hb)]
  by_cases h : m a b ≤ 1
  · have h' : (m a b : ℝ) ≤ 1 := by exact_mod_cast h
    simp [Digit.repeated, h, h']
  · have h' : ¬(m a b : ℝ) ≤ 1 := by exact_mod_cast h
    have hpos : 0 < m a b := by omega
    simp [Digit.repeated, h, h', hpos]

def columnTest (J : Finset I) (A : I → BipartiteLabels α β V) (m : I → α → β → ℕ) :
    ColumnTest I V where
  indices := J
  edges i := (A i).edges (m i)
  weight i := (A i).weight (m i)

theorem columnTest_mean (J : Finset I) (A : I → BipartiteLabels α β V)
    (m : I → α → β → ℕ) (p : V → ℝ) :
    (columnTest J A m).productMean p (columnTest J A m).weight =
      ∑ i ∈ J, (A i).tableMean p (m i) :=
  sum_congr rfl fun i _ ↦ (A i).weightedMean (m i) p

theorem columnTest_heavy (J : Finset I) (A : I → BipartiteLabels α β V)
    (m : I → α → β → ℕ) (p : V → ℝ) :
    (columnTest J A m).productMean p (columnTest J A m).heavy =
      ∑ i ∈ J, (A i).tableMean p (fun a b ↦ Digit.repeated (m i a b)) :=
  sum_congr rfl fun i _ ↦ (A i).heavyMean p (m i)

theorem columnTest_raw (J : Finset I) (A : I → BipartiteLabels α β V)
    (m : I → α → β → ℕ) (C : Finset V) :
    (columnTest J A m).raw C =
      ∑ i ∈ J, ∑ a ∈ (A i).left, ∑ b ∈ (A i).right,
        if (A i).l a ∈ C ∧ (A i).r b ∈ C then (m i a b : ℝ) else 0 :=
  sum_congr rfl fun i _ ↦ (A i).graphWeight_eq (m i) C

theorem second_bound {J : Finset I} {f g : I → ℝ} {M R D : ℝ}
    (hf : ∀ i ∈ J, 0 ≤ f i) (hfg : ∀ i ∈ J, f i ≤ g i)
    (hm : (∑ i ∈ J, g i) ≤ M) (hsmall : ∀ i ∈ J, g i ≤ exp (-R))
    (hd : 3 * M * exp (-R) ≤ exp (-D)) :
    (∑ i ∈ J, f i * (f i + 2 * exp (-R))) ≤ exp (-D) := by
  calc
    _ ≤ ∑ i ∈ J, g i * (3 * exp (-R)) := by
      refine sum_le_sum fun i hi ↦ ?_
      have hs := (hfg i hi).trans (hsmall i hi)
      have hp := hf i hi
      exact mul_le_mul (hfg i hi) (by linarith) (by positivity) (hp.trans (hfg i hi))
    _ ≤ M * (3 * exp (-R)) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hm (by positivity)
    _ ≤ _ := by linarith

/-- This passes from directed multiplicities to the hypotheses on the
actual undirected graph. The second moment budget is derived here. -/
theorem columnTest_valid (J : Finset I) (A : I → BipartiteLabels α β V)
    (m : I → α → β → ℕ) {p : V → ℝ} {U : Finset V} {B M H R D : ℝ}
    (hp : ∀ v ∈ U, 0 ≤ p v)
    (hsub : ∀ i ∈ J, (A i).vertices ⊆ U)
    (hdis : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (A i).vertices (A j).vertices)
    (hb : ∀ i ∈ J, ∀ a ∈ (A i).left, ∀ b ∈ (A i).right, (m i a b : ℝ) ≤ B)
    (hm : (∑ i ∈ J, (A i).tableMean p (m i)) ≤ M)
    (hh : (∑ i ∈ J, (A i).tableMean p (fun a b ↦ Digit.repeated (m i a b))) ≤ H)
    (hsmall : ∀ i ∈ J, (A i).tableMean p (m i) ≤ exp (-R))
    (hl : ∀ i ∈ J, ∀ a ∈ (A i).left, (∑ b ∈ (A i).right,
      p ((A i).r b) * m i a b) ≤ exp (-R))
    (hr : ∀ i ∈ J, ∀ b ∈ (A i).right, (∑ a ∈ (A i).left,
      p ((A i).l a) * m i a b) ≤ exp (-R))
    (hd : 3 * M * exp (-R) ≤ exp (-D)) :
    (columnTest J A m).Valid U p (fun i ↦ (A i).vertices) B M H R D := by
  have h0 (i) (hi : i ∈ J) (v) (hv : v ∈ (A i).vertices) : 0 ≤ p v := hp v (hsub i hi hv)
  have hc (i) (hi : i ∈ J) : graphMean ((A i).edges (m i)) p ≤ (A i).tableMean p (m i) :=
    (A i).graphMean_le (m i) p (h0 i hi)
  refine ⟨hsub, hdis, fun i _ ↦ (A i).twoGraph (m i), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi e he
    have H' := (A i).weight_bounds (m i) (hb i hi) e he
    exact ⟨zero_le_one.trans H'.1, H'.2⟩
  · rw [columnTest_mean]
    exact hm
  · rw [columnTest_heavy]
    exact hh
  · exact fun i hi ↦ (hc i hi).trans (hsmall i hi)
  · exact fun i hi v _ ↦ (A i).neighborMass_le (m i) p (h0 i hi) (exp_pos _).le
      (hl i hi) (hr i hi) v
  · refine second_bound ?_ hc hm hsmall hd
    intro i hi
    exact sum_nonneg fun e he ↦ prod_nonneg fun v hv ↦
      h0 i hi v (((A i).twoGraph (m i)).contained e he hv)

end Erdos66.BipartiteLabels
end
end
end F80
section F81


/-! Real variable identities, not just isomorphism classes of graphs.
The column projection permits a different top cut on the earlier side. -/

section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit
variable {α β V : Type*}

structure ColumnMaps (α β V : Type*) where
  left : ℕ → α → V
  right : ℕ → β → V
  col : V → ℕ
  left_inj : ∀ a, Function.Injective (left a)
  right_inj : ∀ b, Function.Injective (right b)
  left_col : ∀ a u, col (left a u) = a
  right_col : ∀ b v, col (right b v) = b

def indices (L R : Finset ℕ) (s : ℕ) (e : Bool) :=
  (L ×ˢ R).filter fun i ↦ i.1 < i.2 ∧ i.1 + i.2 + e.toNat = s

theorem mem_indices {L R : Finset ℕ} {s : ℕ} {e : Bool} {i : ℕ × ℕ} :
    i ∈ indices L R s e ↔ (i.1 ∈ L ∧ i.2 ∈ R) ∧ i.1 < i.2 ∧ i.1+i.2+e.toNat = s := by
  rw [indices, mem_filter, mem_product]

theorem indices_card (L R : Finset ℕ) (s : ℕ) (e : Bool) : #(indices L R s e) ≤ #L := by
  apply card_le_card_of_injOn Prod.fst
  · exact fun _ hi ↦ (mem_indices.mp hi).1.1
  · intro i hi j hj he
    have h₁ := (mem_indices.mp hi).2.2
    have h₂ := (mem_indices.mp hj).2.2
    exact Prod.ext he (by omega)

namespace ColumnMaps

theorem entry_mem (A : Labeled α β) {t : ℕ} (ht : t < A.q) :
    A.entry t ∈ A.graphs := mem_image_of_mem _ (mem_range.mpr ht)

variable [Fintype α] [Fintype β] (B : ColumnMaps α β V)

/-- Only the sorted column pairs are used, even in self tests. -/
def box (i : ℕ × ℕ) : BipartiteLabels α β V where
  left := if i.1 < i.2 then univ else ∅
  right := univ
  l := B.left i.1
  r := B.right i.2
  l_inj := (B.left_inj _).injOn
  r_inj := (B.right_inj _).injOn
  sep u hu v _ := by
    have h : i.1 < i.2 := by
      by_contra hn
      simp [hn] at hu
    intro he
    have he' := congrArg B.col he
    rw [B.left_col, B.right_col] at he'
    exact h.ne he'

theorem box_left {i : ℕ × ℕ} (hi : i.1 < i.2) : (B.box i).left = univ := by
  simp [box, hi]

theorem box_right (i : ℕ × ℕ) : (B.box i).right = univ := rfl

theorem box_col {i : ℕ × ℕ} {v : V} (hv : v ∈ (B.box i).vertices) :
    B.col v = i.1 ∨ B.col v = i.2 := by
  rcases mem_union.mp hv with hv | hv
  · obtain ⟨u, _, rfl⟩ := mem_image.mp hv
    exact Or.inl (B.left_col i.1 u)
  · obtain ⟨u, _, rfl⟩ := mem_image.mp hv
    exact Or.inr (B.right_col i.2 u)

theorem disjoint (L R : Finset ℕ) (s : ℕ) (e : Bool) :
    ∀ i ∈ indices L R s e, ∀ j ∈ indices L R s e, i ≠ j →
      Disjoint (B.box i).vertices (B.box j).vertices := by
  intro i hi j hj hne
  obtain ⟨_,h₁,h₂⟩ := mem_indices.mp hi
  obtain ⟨_,h₃,h₄⟩ := mem_indices.mp hj
  have hx : i.1 ≠ j.1 := fun hh ↦ hne (Prod.ext hh (by omega))
  obtain ⟨h₅,h₆,h₇⟩ := columns_disjoint h₂ h₄ h₁ h₃ hx
  rw [disjoint_left]
  intro v hv hw
  have ha := B.box_col hv
  have hb := B.box_col hw
  omega

theorem subset (L R : Finset ℕ) {U : Finset V}
    (hl : ∀ a ∈ L, ∀ u, B.left a u ∈ U) (hr : ∀ b ∈ R, ∀ v, B.right b v ∈ U)
    (s : ℕ) (e : Bool) : ∀ i ∈ indices L R s e, (B.box i).vertices ⊆ U := by
  intro i hi v hv
  obtain ⟨⟨ha,hb⟩, _⟩ := mem_indices.mp hi
  rcases mem_union.mp hv with hv | hv
  · obtain ⟨u, _, rfl⟩ := mem_image.mp hv
    exact hl i.1 ha u
  · obtain ⟨u, _, rfl⟩ := mem_image.mp hv
    exact hr i.2 hb u

def fromGraph (L R : Finset ℕ) (s : ℕ) (e : Bool) (G : Graph α β) :
    ColumnTest (ℕ × ℕ) V :=
  BipartiteLabels.columnTest (indices L R s e) B.box (fun _ ↦ G false e)

def test (A : Labeled α β) (L R : Finset ℕ) (e : Bool) (n : ℕ) :=
  B.fromGraph L R (n/A.q) e (A.entry (n%A.q))

theorem test_card (A : Labeled α β) (L R : Finset ℕ) (e : Bool) (n : ℕ) :
    #(B.test A L R e n).indices ≤ #L := indices_card _ _ _ _

/-- For any finite target set, the joint image is controlled by possible
top sums times possible low graphs. It need not equal the number of integers. -/
theorem test_image (A : Labeled α β) (L R : Finset ℕ) (e : Bool) (N : Finset ℕ)
    {K : ℕ} (hK : ∀ n ∈ N, n / A.q < K) :
    #(N.image (B.test A L R e)) ≤ K * #A.graphs := by
  have H : #(N.image (B.test A L R e)) ≤ #(range K ×ˢ A.graphs) := by
    refine card_le_card_of_surjOn (fun p ↦ B.fromGraph L R p.1 e p.2) ?_
    intro g hg
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hg
    exact ⟨(n / A.q, A.entry (n % A.q)),
      mk_mem_product (mem_range.mpr (hK _ hn))
        (entry_mem A (Nat.mod_lt _ A.pos)), rfl⟩
  rwa [card_product, card_range] at H

theorem test_mean (A : Labeled α β) (L R : Finset ℕ) (e : Bool) (n : ℕ) (p : V → ℝ) :
    (B.test A L R e n).productMean p (B.test A L R e n).weight =
      ∑ i ∈ indices L R (n/A.q) e, ∑ u, ∑ v,
        p (B.left i.1 u) * p (B.right i.2 v) * A.entry (n%A.q) false e u v := by
  rw [test, fromGraph, BipartiteLabels.columnTest_mean]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [BipartiteLabels.tableMean, B.box_left (mem_indices.mp hi).2.1, B.box_right]
  rfl

theorem test_raw (A : Labeled α β) (L R : Finset ℕ) (e : Bool) (n : ℕ) (C : Finset V) :
    (B.test A L R e n).raw C =
      ∑ i ∈ indices L R (n/A.q) e, ∑ u, ∑ v,
        if B.left i.1 u ∈ C ∧ B.right i.2 v ∈ C then
          (A.entry (n%A.q) false e u v : ℝ) else 0 := by
  rw [test, fromGraph, BipartiteLabels.columnTest_raw]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [B.box_left (mem_indices.mp hi).2.1, B.box_right]
  rfl

/-- Point weights use exactly the variables appearing in this test. -/
def Encodes (A : Labeled α β) (L R : Finset ℕ) (p : V → ℝ)
    (f g : ℕ → ℝ) : Prop :=
  (∀ a ∈ L, ∀ x ∈ A.left, p (B.left a (A.l x)) = f (x+A.q*a)) ∧
    (∀ b ∈ R, ∀ y ∈ A.right, p (B.right b (A.r y)) = g (y+A.q*b))

omit [Fintype α] [Fintype β] in
theorem encodes_rounding {A : Labeled α β} {L R : Finset ℕ} {p : V → ℝ}
    {f g : ℕ → ℝ} (H : B.Encodes A L R p f g) {a b x y : ℕ}
    (ha : a ∈ L) (hb : b ∈ R) (hx : x ∈ A.left) (hy : y ∈ A.right) :
    p (B.left a (A.l x)) * p (B.right b (A.r y)) = f (x+A.q*a) * g (y+A.q*b) := by
  rw [H.1 a ha x hx, H.2 b hb y hy]

variable {B}
theorem Encodes.component {A : Labeled α β} {L R : Finset ℕ} {p : V → ℝ}
    {f g : ℕ → ℝ} (H : B.Encodes A L R p f g) {a b : ℕ}
    (ha : a ∈ L) (hb : b ∈ R) (t : ℕ) (e : Bool) :
    (∑ u, ∑ v, p (B.left a u) * p (B.right b v) * A.entry t false e u v) =
      A.component t e a b f g := by
  rw [A.weighted_entries t false e (fun u v ↦ p (B.left a u) * p (B.right b v))]
  refine sum_congr rfl fun r hr ↦ ?_
  have hp := (Block.mem_pairs.mp hr).1
  exact B.encodes_rounding H ha hb hp.1 hp.2

def selected (C : Finset V) (v : V) : ℝ := if v ∈ C then 1 else 0

theorem raw_selected (B : ColumnMaps α β V) (A : Labeled α β) (L R : Finset ℕ)
    (C : Finset V) (n : ℕ) (e : Bool) :
    (B.test A L R e n).raw C = (B.test A L R e n).productMean
      (selected C) (B.test A L R e n).weight := by
  rw [test_raw, test_mean]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
  by_cases hu : B.left i.1 u ∈ C <;> by_cases hv : B.right i.2 v ∈ C <;> simp [selected, hu, hv]

end ColumnMaps
end Erdos66.Digit
end
end
end F81
section F82


/-! Restoring order and separating the single equal-column test. -/

section
open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit

def selfIndices (L : Finset ℕ) (s : ℕ) :=
  ((univ : Finset Bool) ×ˢ L).filter (fun p ↦ p.2+p.2+p.1.toNat = s)

theorem mem_selfIndices {L : Finset ℕ} {s : ℕ} {p : Bool × ℕ} :
    p ∈ selfIndices L s ↔ p.2 ∈ L ∧ p.2+p.2+p.1.toNat = s := by
  simp [selfIndices]

theorem selfIndices_card (L : Finset ℕ) (s : ℕ) : #(selfIndices L s) ≤ 1 := by
  rw [card_le_one]
  intro p hp p' hp'
  have H := self_unique (mem_selfIndices.mp hp).2 (mem_selfIndices.mp hp').2
  exact Prod.ext H.2 H.1

namespace Block

def orderedPart (A : Block) (L R : Finset ℕ) (n : ℕ) (e : Bool) (f g : ℕ → ℝ) :=
  ∑ i ∈ indices L R (n/A.q) e, A.component (n%A.q) e i.1 i.2 f g

def equalPart (A : Block) (L : Finset ℕ) (n : ℕ) (f g : ℕ → ℝ) :=
  ∑ p ∈ selfIndices L (n/A.q), A.component (n%A.q) p.1 p.2 p.2 f g

def term (A : Block) (n : ℕ) (e : Bool) (a b : ℕ) (f g : ℕ → ℝ) :=
  if a+b+e.toNat = n/A.q then A.component (n%A.q) e a b f g else 0

theorem conv_terms (A : Block) (L R : Finset ℕ) (f g : ℕ → ℝ) (n : ℕ) :
    conv (masked A.q A.left L f) (masked A.q A.right R g) n =
      ∑ e, ∑ a ∈ L, ∑ b ∈ R, A.term n e a b f g := by
  have H := A.conv_carries L R f g (Nat.mod_lt n A.pos) (n/A.q)
  rw [Nat.mod_add_div] at H
  rw [H, sum_comm (s := (univ : Finset Bool))]
  simp_rw [sum_comm (s := (univ : Finset Bool)) (t := R)]
  rfl

theorem ordered_terms (A : Block) (L R : Finset ℕ) (n : ℕ) (e : Bool) (f g : ℕ → ℝ) :
    A.orderedPart L R n e f g =
      ∑ a ∈ L, ∑ b ∈ R, if a < b then A.term n e a b f g else 0 := by
  rw [orderedPart, indices, sum_filter, sum_product]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  by_cases h : a < b <;> simp [h, term]

theorem equal_terms (A : Block) (L : Finset ℕ) (n : ℕ) (f g : ℕ → ℝ) :
    A.equalPart L n f g = ∑ e, ∑ a ∈ L, ∑ b ∈ L,
      if a = b then A.term n e a b f g else 0 := by
  rw [equalPart, selfIndices, sum_filter, sum_product]
  refine sum_congr rfl fun e _ ↦ sum_congr rfl fun a ha ↦ ?_
  simp [ha, term]

theorem term_nonneg (A : Block) (n : ℕ) (e : Bool) (a b : ℕ) {f g : ℕ → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) : 0 ≤ A.term n e a b f g := by
  unfold term
  split
  · exact sum_nonneg fun p _ ↦ mul_nonneg (hf _) (hg _)
  · exact le_rfl

theorem orderedPart_le (A : Block) (L R : Finset ℕ) (n : ℕ) (e : Bool) {f g : ℕ → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    A.orderedPart L R n e f g ≤ conv (masked A.q A.left L f) (masked A.q A.right R g) n := by
  rw [conv_terms, ordered_terms]
  refine le_trans ?_ (single_le_sum (f := fun z ↦ ∑ a ∈ L, ∑ b ∈ R, A.term n z a b f g)
    (fun z _ ↦ sum_nonneg fun a _ ↦ sum_nonneg fun b _ ↦ A.term_nonneg n z a b hf hg)
    (mem_univ e))
  exact sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ by
    split
    · exact le_rfl
    · exact A.term_nonneg n e a b hf hg

theorem conv_cross (A : Block) (L R : Finset ℕ) (f g : ℕ → ℝ) (n : ℕ)
    (h : ∀ a ∈ L, ∀ b ∈ R, a < b) :
    conv (masked A.q A.left L f) (masked A.q A.right R g) n =
      ∑ e, A.orderedPart L R n e f g := by
  rw [conv_terms]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [ordered_terms]
  exact sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ (if_pos (h a ha b hb)).symm

theorem component_comm {A : Block} (hA : A.left = A.right) (t : ℕ) (e : Bool)
    (a b : ℕ) (f : ℕ → ℝ) :
    A.component t e a b f f = A.component t e b a f f := by
  have H (p : ℕ × ℕ) (hp : p ∈ A.pairs t false e) : p.swap ∈ A.pairs t false e := by
    rw [mem_pairs, hA] at hp ⊢
    exact ⟨⟨hp.1.2,hp.1.1⟩, by rw [Prod.fst_swap, Prod.snd_swap, Nat.add_comm p.2]; exact hp.2⟩
  refine sum_bij' (fun p _ ↦ p.swap) (fun p _ ↦ p.swap) H H (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_
  exact fun _ _ ↦ mul_comm _ _

theorem term_comm {A : Block} (hA : A.left = A.right) (n : ℕ) (e : Bool)
    (a b : ℕ) (f : ℕ → ℝ) :
    A.term n e a b f f = A.term n e b a f f := by
  rw [term, term, Nat.add_comm a b, component_comm hA _ _ a b]

theorem conv_self {A : Block} (hA : A.left = A.right) (L : Finset ℕ) (f : ℕ → ℝ) (n : ℕ) :
    conv (masked A.q A.left L f) (masked A.q A.right L f) n =
      2 * (∑ e, A.orderedPart L L n e f f) + A.equalPart L n f f := by
  have H (e : Bool) :
      (∑ a ∈ L, ∑ b ∈ L, if b < a then A.term n e a b f f else 0) =
        A.orderedPart L L n e f f := by
    rw [sum_comm, ordered_terms]
    exact sum_congr rfl fun b _ ↦ sum_congr rfl fun a _ ↦ by rw [term_comm hA _ _ a b]
  rw [conv_terms, equal_terms, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [two_mul]
  conv_rhs =>
    lhs
    lhs
    rw [← H e]
  rw [ordered_terms, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun b _ ↦ ?_
  rcases lt_trichotomy b a with h | h | h
  · simp [h, not_lt.mpr h.le, h.ne']
  · simp [h]
  · simp [h, not_lt.mpr h.le, h.ne]

end Block

namespace ColumnMaps

variable {α β V : Type*} [Fintype α] [Fintype β]
variable {A : Labeled α β} {B : ColumnMaps α β V} {L R : Finset ℕ}
    {p : V → ℝ} {f g : ℕ → ℝ} {C : Finset V}

theorem Encodes.productMean (h : B.Encodes A L R p f g) (n : ℕ) (e : Bool) :
    (B.test A L R e n).productMean p (B.test A L R e n).weight =
      A.orderedPart L R n e f g := by
  rw [B.test_mean]
  refine sum_congr rfl fun i hi ↦ ?_
  exact h.component (mem_indices.mp hi).1.1 (mem_indices.mp hi).1.2 _ _

theorem Encodes.raw (h : B.Encodes A L R (selected C) f g) (n : ℕ) (e : Bool) :
    (B.test A L R e n).raw C = A.orderedPart L R n e f g := by
  rw [B.raw_selected, h.productMean]

theorem Encodes.cross (h : B.Encodes A L R p f g)
    (ho : ∀ a ∈ L, ∀ b ∈ R, a < b) (n : ℕ) :
    conv (masked A.q A.left L f) (masked A.q A.right R g) n =
      ∑ e, (B.test A L R e n).productMean p (B.test A L R e n).weight := by
  rw [A.conv_cross L R f g n ho]
  exact sum_congr rfl fun e _ ↦ (h.productMean n e).symm

theorem Encodes.self (h : B.Encodes A L L p f f)
    (hA : A.left = A.right) (n : ℕ) :
    conv (masked A.q A.left L f) (masked A.q A.right L f) n =
      2 * (∑ e, (B.test A L L e n).productMean p (B.test A L L e n).weight) +
        A.equalPart L n f f := by
  rw [Block.conv_self hA]
  simp_rw [h.productMean]

end ColumnMaps
end Erdos66.Digit
end
end
end F82
section F83


/-! Weighted mass estimates for a fixed carry. The comparison column has
the same top digits on both sides but accepts either output carry. This
bounds an arbitrary subset of the low representations, even when the
opposite carry would cross a stage endpoint. -/

section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit

def mass {α β : Type*} [Fintype α] [Fintype β] (p : α → ℝ) (p' : β → ℝ)
    (m : α → β → ℕ) := ∑ x, ∑ y, p x * p' y * m x y

theorem mass_le {α β : Type*} [Fintype α] [Fintype β] {p : α → ℝ} {p' : β → ℝ}
    {m : α → β → ℕ} {w U H : ℝ} (hw : 0 < w) (hh : 0 ≤ H)
    (hm : ((∑ x, ∑ y, m x y : ℕ) : ℝ) ≤ U*w)
    (h : ∀ x y, 0 < m x y → w * (p x * p' y) ≤ H) :
    mass p p' m ≤ U * H := by
  apply (mul_le_mul_iff_right₀ hw).mp
  calc
    _ ≤ ((∑ x, ∑ y, m x y : ℕ) : ℝ) * H := by
      simp only [mass, Nat.cast_sum, sum_mul, mul_sum]
      refine sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ ?_
      by_cases hz : 0 < m x y
      · rw [← mul_assoc, mul_comm (m x y : ℝ)]
        exact mul_le_mul_of_nonneg_right (h x y hz) (Nat.cast_nonneg _)
      · simp [Nat.eq_zero_of_not_pos hz]
    _ ≤ U*w*H := mul_le_mul_of_nonneg_right hm hh
    _ = _ := by ring

namespace Block

def idealColumn (A : Block) (c : ℝ) (t a b : ℕ) :=
  ∑ z, (full A.q A.pos).component t z a b (weight c) (weight c)

theorem idealColumn_nonneg (A : Block) (c : ℝ) (t a b : ℕ) : 0 ≤ A.idealColumn c t a b :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ mul_nonneg (weight_nonneg _ _) (weight_nonneg _ _)

theorem rate_compare_ideal {A : Block} {c η : ℝ} {t a b k d d' x y : ℕ}
    (hc : 0 < c) (hk : 2 ≤ k) (hη : 0 ≤ η) (he : 2 ≤ η*k)
    (hka : k ≤ a) (hkb : k ≤ b) (ht : t < A.q)
    (hd : d ∣ A.q) (hd' : d' ∣ A.q) (hx : x < A.q) (hy : y < A.q) :
    (A.q : ℝ) * (rate c d (x+A.q*a) * rate c d' (y+A.q*b)) ≤
      (1+η)^2 * A.idealColumn c t a b := by
  let F := full A.q A.pos
  have hcyc : ((F.cyclic t false : ℕ) : ℝ) = A.q := by
    rw [cyclic_full A.pos ht]
  rw [← hcyc, cyclic, Nat.cast_sum, sum_mul, idealColumn, mul_sum]
  refine sum_le_sum fun z _ ↦ ?_
  rw [← nsmul_eq_mul, ← sum_const, component, mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  obtain ⟨hx',hy'⟩ := (mem_pairs.mp hp).1
  have h₁ := weight_close hc hη A.pos hk he hka hka (Nat.le_succ _) (Nat.le_succ _)
    ((in_column hx a).round hd) (in_column (mem_range.mp hx') a)
  have h₂ := weight_close hc hη A.pos hk he hkb hkb (Nat.le_succ _) (Nat.le_succ _)
    ((in_column hy b).round hd') (in_column (mem_range.mp hy') b)
  refine (mul_le_mul h₁ h₂ (weight_nonneg _ _) (mul_nonneg (by linarith)
    (weight_nonneg _ _))).trans_eq ?_
  change _ = (1+η)^2 * (weight c (p.1 + A.q*a) * weight c (p.2 + A.q*b))
  ring

theorem shifted_indices {L R : Finset ℕ} {s : ℕ} (e z : Bool) :
    indices L R s e ⊆ indices L R (s-e.toNat+z.toNat) z := by
  intro i hi
  obtain ⟨hp, hl, hs⟩ := mem_indices.mp hi
  exact mem_indices.mpr ⟨hp, hl, by omega⟩

/-- The comparison with the two possible lower sums costs only two
ideal convolutions, at n and possibly n ± q. -/
theorem idealColumns_le (A : Block) (L R : Finset ℕ) {c : ℝ} (hc : 0 < c)
    (n : ℕ) (e : Bool) :
    (∑ i ∈ indices L R (n/A.q) e, A.idealColumn c (n%A.q) i.1 i.2) ≤
      2 * (c * log (((n+A.q : ℕ):ℝ)+2)) := by
  let F := full A.q A.pos
  let t := n % A.q
  let s := n / A.q
  have ht : t < A.q := Nat.mod_lt _ A.pos
  unfold idealColumn
  rw [sum_comm]
  have H (z : Bool) :
      (∑ i ∈ indices L R s e, F.component t z i.1 i.2 (weight c) (weight c)) ≤
        c * log (((n+A.q : ℕ):ℝ)+2) := by
    let s' := s-e.toNat+z.toNat
    let n' := t+A.q*s'
    have hq : n' ≤ n+A.q := by
      have hz := bit_bound z
      have hle : s' ≤ s+1 := Nat.add_le_add (Nat.sub_le _ _) hz
      have h₁ := Nat.mul_le_mul_left A.q hle
      rw [Nat.mul_succ] at h₁
      have h₂ : t+A.q*s = n := Nat.mod_add_div _ _
      unfold n'
      omega
    calc
      _ ≤ ∑ i ∈ indices L R s' z, F.component t z i.1 i.2 (weight c) (weight c) :=
        sum_le_sum_of_subset_of_nonneg (shifted_indices e z)
          (fun _ _ _ ↦ sum_nonneg fun _ _ ↦ mul_nonneg (weight_nonneg _ _) (weight_nonneg _ _))
      _ = F.orderedPart L R n' z (weight c) (weight c) := by
        change _ = ∑ i ∈ indices L R ((t+A.q*s')/A.q) z,
          F.component ((t+A.q*s')%A.q) z i.1 i.2 (weight c) (weight c)
        rw [pack_mod ht, pack_div ht]
      _ ≤ _ := by
        refine (F.orderedPart_le L R n' z (weight_nonneg c) (weight_nonneg c)).trans ?_
        refine (ideal_masked_upper hc A.q L R n').trans ?_
        exact mul_le_mul_of_nonneg_left (log_le_log (by positivity)
          (add_le_add_left (Nat.cast_le.mpr hq) 2)) hc.le
  rw [Fintype.sum_bool, two_mul]
  exact add_le_add (H true) (H false)

end Block

namespace ColumnMaps

variable {α β V : Type*} [Fintype α] [Fintype β]
variable {A : Labeled α β} {B : ColumnMaps α β V} {L R : Finset ℕ}
    {p : V → ℝ} {c ρ σ l u U η : ℝ} {k d d' n : ℕ} {e : Bool}

def Supported (A : Labeled α β) (n : ℕ) (e : Bool) (m : α → β → ℕ) (U : ℝ) : Prop :=
  (∀ x y, 0 < m x y → 0 < A.entry (n%A.q) false e x y) ∧
    ((∑ x, ∑ y, m x y : ℕ) : ℝ) ≤ U*A.mean

theorem Supported.nonneg {m : α → β → ℕ} (hm : Supported A n e m U)
    (hA : 0 < A.mean) : 0 ≤ U :=
  nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hm.2) hA

theorem Encodes.mass_bound
    (hp : B.Encodes A L R p (sample c d ρ) (sample c d' σ))
    (hA : A.toBlock.Flat ρ σ l u) {m : α → β → ℕ}
    (hm : Supported A n e m U) {i : ℕ × ℕ} (hi : i ∈ indices L R (n/A.q) e)
    {H : ℝ} (hH : 0 ≤ H)
    (hterm : ∀ x < A.q, ∀ y < A.q, x+y = n%A.q + A.q*e.toNat →
      (A.q : ℝ) * (rate c d (x+A.q*i.1) * rate c d' (y+A.q*i.2)) ≤ H) :
    (B.box i).tableMean p m ≤ U*H := by
  obtain ⟨⟨hL,hR⟩, hlt, _⟩ := mem_indices.mp hi
  rw [BipartiteLabels.tableMean, B.box_left hlt, B.box_right]
  have hmean : 0 < A.mean := by
    rw [hA.mean_eq]
    exact mul_pos (Nat.cast_pos.mpr A.pos) (mul_pos hA.left_pos hA.right_pos)
  refine mass_le (p := fun x ↦ p (B.left i.1 x)) (p' := fun y ↦ p (B.right i.2 y))
    hmean hH hm.2 ?_
  intro x y hxy
  obtain ⟨⟨a,b⟩, hpair, rfl, rfl⟩ := Labeled.entry_pos.mp (hm.1 x y hxy)
  obtain ⟨⟨ha,hb⟩, hs⟩ := Block.mem_pairs.mp hpair
  rw [B.encodes_rounding hp hL hR ha hb, hA.mean_eq]
  simp only [Bool.toNat_false, Nat.add_zero] at hs
  refine le_trans (le_of_eq ?_) (hterm _ (A.left_lt _ ha) _ (A.right_lt _ hb) hs)
  have hρ := hA.left_pos
  have hσ := hA.right_pos
  unfold sample
  field_simp

theorem Encodes.total_bound
    (hp : B.Encodes A L R p (sample c d ρ) (sample c d' σ))
    (hA : A.toBlock.Flat ρ σ l u) (hc : 0 < c) (hk : 2 ≤ k)
    (hη : 0 ≤ η) (he : 2 ≤ η*k) (hL : ∀ a ∈ L, k ≤ a) (hR : ∀ b ∈ R, k ≤ b)
    (hd : d ∣ A.q) (hd' : d' ∣ A.q) {m : α → β → ℕ}
    (hm : Supported A n e m U) :
    (∑ i ∈ indices L R (n/A.q) e, (B.box i).tableMean p m) ≤
      U * ((1+η)^2 * (2 * (c * log (((n+A.q : ℕ) : ℝ)+2)))) := by
  have hmean : 0 < A.mean := by
    rw [hA.mean_eq]
    exact mul_pos (Nat.cast_pos.mpr A.pos) (mul_pos hA.left_pos hA.right_pos)
  have hnonneg := hm.nonneg hmean
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (A.idealColumns_le L R hc n e) (sq_nonneg _)) hnonneg)
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun i hi ↦ ?_
  have hi' := (mem_indices.mp hi).1
  refine hp.mass_bound hA hm hi (mul_nonneg (sq_nonneg _) (A.idealColumn_nonneg _ _ _ _)) ?_
  intro _ hx _ hy _
  exact Block.rate_compare_ideal (A := A.toBlock) hc hk hη he (hL _ hi'.1)
    (hR _ hi'.2) (Nat.mod_lt _ A.pos) hd hd' hx hy

theorem Encodes.small_bound
    (hp : B.Encodes A L R p (sample c d ρ) (sample c d' σ))
    (hA : A.toBlock.Flat ρ σ l u) (hc : 0 < c) (hk : 0 < k)
    (hL : ∀ a ∈ L, k ≤ a) (hR : ∀ b ∈ R, k ≤ b) (hd : d ∣ A.q) (hd' : d' ∣ A.q)
    {m : α → β → ℕ} (hm : Supported A n e m U)
    {i : ℕ × ℕ} (hi : i ∈ indices L R (n/A.q) e) :
    (B.box i).tableMean p m ≤ cap c U k n := by
  have hlog := cap_nonneg hc.le (show (0:ℝ) ≤ 1 by norm_num) k n
  unfold cap at hlog ⊢
  rw [one_mul] at hlog
  refine hp.mass_bound hA hm hi hlog ?_
  intro x hx y hy hs
  obtain ⟨⟨ha,hb⟩, _, heq⟩ := mem_indices.mp hi
  have hsum : (x+A.q*i.1) + (y+A.q*i.2) = n := by
    calc
      _ = x+y + A.q*(i.1+i.2) := by ring
      _ = n%A.q + A.q*(i.1+i.2+e.toNat) := by rw [hs]; ring
      _ = n := by rw [heq, Nat.mod_add_div]
  have hx' := ((in_column hx i.1).round hd).lower (hL _ ha)
  have hy' := ((in_column hy i.2).round hd').lower (hR _ hb)
  rw [mul_comm, ← le_div_iff₀ (by exact_mod_cast A.pos : (0:ℝ) < A.q)]
  exact weight_pair_small hc A.pos hk hx' hy'
    ((Nat.mul_div_le _ _).trans (by omega)) ((Nat.mul_div_le _ _).trans (by omega))

end ColumnMaps
end Erdos66.Digit
end
end
end F83
section F84


/-! Carry-resolved mean, heavy-edge and conditional degree estimates for
the bipartite test on unequal columns. -/

section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit

variable {α β V : Type*} [Fintype α] [Fintype β]
variable {A : Labeled α β} {B : ColumnMaps α β V} {L R : Finset ℕ}
    {p : V → ℝ} {c ρ σ ε η U W D₁ D₂ P₁ P₂ : ℝ} {k d d' n z r : ℕ} {e : Bool}

namespace Labeled

structure Degree (A : Labeled α β) (D₁ D₂ : ℝ) : Prop where
  left : ∀ u, A.LocalBound (fun x _ ↦ x = u) D₁
  right : ∀ v, A.LocalBound (fun _ y ↦ y = v) D₂

theorem Degree.left_sum (h : A.Degree D₁ D₂) {t : ℕ} (ht : t < A.q)
    (b e : Bool) (u : α) :
    ((∑ v, A.entry t b e u v : ℕ) : ℝ) ≤ D₁ := by
  have H := (Nat.cast_le (α := ℝ) |>.mpr
    (A.rowTally_tally (fun x _ ↦ x = u) t b e)).trans (h.left u _ ht b)
  rw [rowTally, sum_comm] at H
  simpa using H

theorem Degree.right_sum (h : A.Degree D₁ D₂) {t : ℕ} (ht : t < A.q)
    (b e : Bool) (v : β) :
    ((∑ u, A.entry t b e u v : ℕ) : ℝ) ≤ D₂ := by
  have H := (Nat.cast_le (α := ℝ) |>.mpr
    (A.rowTally_tally (fun _ y ↦ y = v) t b e)).trans (h.right v _ ht b)
  simpa [rowTally] using H

theorem Profile.supported (h : A.Profile ε z r) (n : ℕ) (e : Bool) :
    ColumnMaps.Supported A n e (A.entry (n%A.q) false e) ((1+ε)^z) := by
  refine ⟨fun _ _ h ↦ h, ?_⟩
  rw [A.sum_entries]
  refine le_trans ?_ (h.flat _ (Nat.mod_lt n A.pos) false).2
  rw [Nat.cast_le, Block.cyclic, Fintype.sum_bool]
  cases e <;> omega

theorem Profile.heavySupported (h : A.Profile ε z r) (n : ℕ) (e : Bool) :
    ColumnMaps.Supported A n e (fun x y ↦ repeated (A.entry (n%A.q) false e x y))
      (z * ε * (1+ε)^z) := by
  constructor
  · intro x y hxy
    simp only [repeated] at hxy
    split at hxy <;> omega
  · rw [mul_assoc ((z:ℝ)*ε)]
    refine le_trans ?_ (h.repeats _ (Nat.mod_lt n A.pos) false)
    rw [Nat.cast_le, heavy, Fintype.sum_bool]
    change A.heavyRow _ _ _ ≤ _
    cases e <;> omega

end Labeled

theorem row_expectation {p : α → ℝ} {m : α → ℕ}
    (hP : 0 ≤ P₁) (hp : ∀ u, p u ≤ P₁) (hm : ((∑ u, m u : ℕ) : ℝ) ≤ D₁) :
    (∑ u, p u * m u) ≤ P₁*D₁ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm hP)
  rw [Nat.cast_sum, mul_sum]
  exact sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right (hp u) (Nat.cast_nonneg _)

namespace ColumnMaps

structure Bounded (B : ColumnMaps α β V) (L R : Finset ℕ) (S : Finset V)
    (p : V → ℝ) (P₁ P₂ : ℝ) : Prop where
  nonneg : ∀ v ∈ S, 0 ≤ p v
  mem_left : ∀ a ∈ L, ∀ u, B.left a u ∈ S
  mem_right : ∀ b ∈ R, ∀ v, B.right b v ∈ S
  left_nonneg : 0 ≤ P₁
  right_nonneg : 0 ≤ P₂
  left : ∀ a ∈ L, ∀ u, p (B.left a u) ≤ P₁
  right : ∀ b ∈ R, ∀ v, p (B.right b v) ≤ P₂

theorem test_valid {S : Finset V} {G M H T D : ℝ}
    (hp : B.Encodes A L R p (sample c d ρ) (sample c d' σ))
    (hb : B.Bounded L R S p P₁ P₂) (ha : A.Profile ε z r) (hg : A.Degree D₁ D₂)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hρ : 0 < ρ) (hσ : 0 < σ)
    (hmean : A.mean = A.q * (ρ*σ)) (hc : 0 < c) (hk : 2 ≤ k)
    (hη : 0 ≤ η) (he : 2 ≤ η*k) (hL : ∀ a ∈ L, k ≤ a) (hR : ∀ b ∈ R, k ≤ b)
    (hd : d ∣ A.q) (hd' : d' ∣ A.q)
    (hG : (((2^16)^z : ℕ) : ℝ) ≤ G)
    (hm : (1+ε)^z * ((1+η)^2 * (2 * (c * log (((n+A.q : ℕ) : ℝ)+2)))) ≤ M)
    (hh : (z * ε * (1+ε)^z) * ((1+η)^2 * (2 * (c * log (((n+A.q : ℕ) : ℝ)+2)))) ≤ H)
    (hs : cap c ((1+ε)^z) k n ≤ exp (-T))
    (hl : P₂*D₁ ≤ exp (-T)) (hr : P₁*D₂ ≤ exp (-T))
    (hD : 3 * M * exp (-T) ≤ exp (-D)) (e : Bool) :
    (B.test A L R e n).Valid S p (fun i ↦ (B.box i).vertices) G M H T D := by
  have hA := ha.flatBlock hε hε' hρ hσ hmean
  have ht := Nat.mod_lt n A.pos
  have hsupp := ha.supported n e
  refine BipartiteLabels.columnTest_valid _ B.box (fun _ ↦ A.entry (n%A.q) false e)
    hb.nonneg (B.subset L R hb.mem_left hb.mem_right _ _) (B.disjoint _ _ _ _) ?_
    ((hp.total_bound hA hc hk hη he hL hR hd hd' hsupp).trans hm)
    ((hp.total_bound hA hc hk hη he hL hR hd hd' (ha.heavySupported n e)).trans hh)
    (fun _ hi ↦ (hp.small_bound hA hc (by omega) hL hR hd hd' hsupp hi).trans hs) ?_ ?_ hD
  · intro i _ u _ v _
    exact (Nat.cast_le.mpr (ha.edge _ ht _ _ _ _)).trans hG
  · intro i hi u _
    rw [B.box_right]
    exact (row_expectation hb.right_nonneg (hb.right _ (mem_indices.mp hi).1.2)
      (hg.left_sum ht false e u)).trans hl
  · intro i hi v _
    rw [B.box_left (mem_indices.mp hi).2.1]
    exact (row_expectation hb.left_nonneg (hb.left _ (mem_indices.mp hi).1.1)
      (hg.right_sum ht false e v)).trans hr

end ColumnMaps
end Erdos66.Digit
end
end
end F84
section F85


/-! Packing product labels preserves every multiplicity, record bound
and restricted tally. -/

section
open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit.Labeled

variable {α β γ δ : Type*}

def relabel (A : Labeled α β) (φ : α ≃ γ) (ψ : β ≃ δ) : Labeled γ δ where
  toBlock := A.toBlock
  l := φ ∘ A.l
  r := ψ ∘ A.r

theorem relabel_entry (A : Labeled α β) (φ : α ≃ γ) (ψ : β ≃ δ)
    (t : ℕ) (h e : Bool) (u : γ) (v : δ) :
    (A.relabel φ ψ).entry t h e u v = A.entry t h e (φ.symm u) (ψ.symm v) := by
  rw [entry_eq, entry_eq]
  simp only [relabel, Function.comp_apply, Prod.mk.injEq, Equiv.eq_symm_apply]

theorem relabel_graphs (A : Labeled α β) (φ : α ≃ γ) (ψ : β ≃ δ) :
    #(A.relabel φ ψ).graphs ≤ #A.graphs := by
  refine card_le_card_of_surjOn
    (fun g h e u v ↦ g h e (φ.symm u) (ψ.symm v)) ?_
  intro g hg
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hg
  refine ⟨A.entry t, mem_image_of_mem _ ht, ?_⟩
  funext h e u v
  exact (A.relabel_entry φ ψ t h e u v).symm

variable [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
variable {A : Labeled α β} {B : Labeled γ δ}
    {P : α → β → Prop} {Q : γ → δ → Prop}
    {D₁ D₂ D₃ D₄ ε : ℝ} {n r : ℕ}

theorem relabel_heavy (A : Labeled α β) (φ : α ≃ γ) (ψ : β ≃ δ) (t : ℕ) (h : Bool) :
    (A.relabel φ ψ).heavy t h = A.heavy t h := by
  refine sum_congr rfl fun e _ ↦ ?_
  unfold heavyRow
  rw [← φ.sum_comp]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [← ψ.sum_comp]
  exact sum_congr rfl fun v _ ↦ by rw [relabel_entry, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem Profile.relabel (ha : A.Profile ε n r) (φ : α ≃ γ) (ψ : β ≃ δ) :
    (A.relabel φ ψ).Profile ε n r where
  det := by
    intro t ht h e e' u v h₁ h₂
    rw [relabel_entry] at h₁ h₂
    exact ha.det t ht h e e' _ _ h₁ h₂
  edge := by
    intro t ht h e u v
    rw [relabel_entry]
    exact ha.edge t ht h e _ _
  records := (A.relabel_graphs φ ψ).trans ha.records
  flat := ha.flat
  repeats t ht h := by
    rw [relabel_heavy]
    exact ha.repeats t ht h

theorem LocalBound.of_imp (ha : A.LocalBound P D₁) {P' : α → β → Prop}
    (h : ∀ u v, P' u v → P u v) : A.LocalBound P' D₁ := by
  intro t ht b
  refine le_trans ?_ (ha _ ht b)
  rw [Nat.cast_le]
  refine sum_le_sum fun e _ ↦ ?_
  rw [rowTally_card, rowTally_card]
  exact card_le_card fun _ hx ↦ mem_filter.mpr
    ⟨(mem_filter.mp hx).1, h _ _ (mem_filter.mp hx).2⟩

theorem LocalBound.relabel (ha : A.LocalBound P D₁) (φ : α ≃ γ) (ψ : β ≃ δ)
    (h : ∀ u v, Q (φ u) (ψ v) → P u v) : (A.relabel φ ψ).LocalBound Q D₁ := by
  intro t ht b
  refine le_trans ?_ (ha _ ht b)
  rw [Nat.cast_le]
  refine sum_le_sum fun e _ ↦ ?_
  rw [rowTally_card, rowTally_card]
  exact card_le_card fun _ hx ↦ mem_filter.mpr
    ⟨(mem_filter.mp hx).1, h _ _ (mem_filter.mp hx).2⟩

theorem Degree.relabel (ha : A.Degree D₁ D₂) (φ : α ≃ γ) (ψ : β ≃ δ) :
    (A.relabel φ ψ).Degree D₁ D₂ where
  left u := (ha.left (φ.symm u)).relabel φ ψ
    (fun _ _ h ↦ φ.eq_symm_apply.mpr h)
  right v := (ha.right (ψ.symm v)).relabel φ ψ
    (fun _ _ h ↦ ψ.eq_symm_apply.mpr h)

theorem Degree.join (ha : A.Degree D₁ D₂) (hb : B.Degree D₃ D₄) :
    (A.join B).Degree (D₁*D₃) (D₂*D₄) where
  left u := ((ha.left u.1).join (hb.left u.2)).of_imp (fun _ _ h ↦ Prod.ext_iff.mp h)
  right v := ((ha.right v.1).join (hb.right v.2)).of_imp (fun _ _ h ↦ Prod.ext_iff.mp h)

theorem LocalBound.join_eq {A : Labeled α α} {B : Labeled γ γ}
    (ha : A.LocalBound Eq D₁) (hb : B.LocalBound Eq D₂) :
    (A.join B).LocalBound Eq (D₁*D₂) :=
  (ha.join hb).of_imp fun _ _ h ↦ Prod.ext_iff.mp h

end Erdos66.Digit.Labeled
end
end
end F85
section F86


/-! Deviation simultaneously for all columns reconstructed from all records.
    The union is over distinct tests. No independence between tests is used. -/

section
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos66
variable {I V W : Type*}

theorem eventMass_image {Ω : Type*} {s : Finset Ω} {w : Ω → ℝ} (hw : ∀ x ∈ s, 0 ≤ w x)
    {A : Finset I} {T : I → W} {E : W → Ω → Prop} {P : ℝ}
    (h : ∀ i ∈ A, eventMass s w (E (T i)) ≤ P) :
    eventMass s w (fun x ↦ ∃ i ∈ A, E (T i) x) ≤ ((A.image T).card : ℝ) * P := by
  refine le_trans (eventMass_mono hw (fun _ _ hx ↦ ?_))
    ((eventMass_union_bound hw (A.image T) E).trans ?_)
  · obtain ⟨i,hi,hi'⟩ := hx
    exact ⟨T i,mem_image_of_mem T hi,hi'⟩
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro t ht
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  exact h i hi

namespace ColumnTest
variable {U : Finset V} {p : V → ℝ} {T : ColumnTest I V}
    {B M H R D : ℝ} {S : I → Finset V}

def allowance (B D z y : ℝ) (k t : ℕ) :=
  (k : ℝ) * (↑(2 * (t+1)^2 : ℕ) * B) + z + y + B * exp (-D)

def failure (B M R D N a u z y : ℝ) (k t : ℕ) :=
  exp (-(k : ℝ) * D) + N * (3 * exp (-(↑(t+1 : ℕ) : ℝ) * R)) +
    (2 * exp (a^2*M-a*z) + exp ((1-u)*(y/B)))

theorem Valid.deviation (h : T.Valid U p S B M H R D) (hB : 0 < B)
    (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1) {a u z y N : ℝ}
    (hN : (T.indices.card : ℝ) ≤ N)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hu : 0 ≤ u) (hy : exp u * H ≤ y) (k t : ℕ) :
    eventMass U.powerset (bernoulliWeight U p) (fun C ↦
      allowance B D z y k t < |T.raw C - T.productMean p T.weight|) ≤
      failure B M R D N a u z y k t := by
  let E := fun C ↦ (k : ℝ) * (↑(2 * (t+1)^2 : ℕ) * B) < T.raw C - T.truncated C
  let F := fun C ↦ z+y+B*exp (-D) ≤ |T.truncated C - T.productMean p T.weight|
  have hw := (bernoulli_law U p hp).nonneg
  apply le_trans _ ((eventMass_or hw (E := E) (F := F)).trans ?_)
  · apply eventMass_mono hw
    intro C _ hC
    by_contra! hno
    have h₁ := le_of_not_gt (show ¬ E C from hno.1)
    have h₂ := abs_lt.mp (lt_of_not_ge (show ¬ F C from hno.2))
    apply (not_le_of_gt hC)
    rw [abs_le, allowance]
    constructor <;> linarith only [h₁,h₂.1,h₂.2,h.truncated_le_raw C,
      (show 0 ≤ (k : ℝ) * (↑(2 * (t+1)^2 : ℕ) * B) by positivity)]
  · exact add_le_add ((h.raw_loss hB.le hp k t).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hN (by positivity))))
        (h.truncated_tail hB hp ha hu hy)

theorem all_records {A : Finset W} {T : W → ColumnTest I V}
    (hB : 0 < B) (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1) {a u z y N K : ℝ}
    (h : ∀ i ∈ A, ∃ S, (T i).Valid U p S B M H R D)
    (hN : ∀ i ∈ A, ((T i).indices.card : ℝ) ≤ N) (hN0 : 0 ≤ N)
    (hK : ((A.image T).card : ℝ) ≤ K)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hu : 0 ≤ u) (hy : exp u * H ≤ y) (k t : ℕ) :
    eventMass U.powerset (bernoulliWeight U p) (fun C ↦ ∃ i ∈ A,
      allowance B D z y k t < |(T i).raw C - (T i).productMean p (T i).weight|) ≤
      K * failure B M R D N a u z y k t := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hK (by unfold failure; positivity))
  apply eventMass_image (bernoulli_law U p hp).nonneg (A := A) (T := T)
    (E := fun T C ↦ allowance B D z y k t < |T.raw C - T.productMean p T.weight|)
  intro i hi
  obtain ⟨S,hS⟩ := h i hi
  exact hS.deviation hB hp (hN i hi) ha hu hy k t

end ColumnTest
end Erdos66
end
end
end F86
section F87


/-! Interface of the two-stage concentration estimate. Endpoints are
measured in columns of common length q. The sampling periods d and e
may be different divisors of q. -/

section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit

namespace Tile
variable {q : ℕ}

def scale (A : Tile q) := (#A.D : ℝ) / √(q : ℝ)
def density (A : Tile q) := (#A.D : ℝ) / q

structure Controlled (A B : Tile q) (ε P : ℝ) (z r : ℕ) : Prop where
  profile : (A.table B).Profile ε z r
  degree : (A.table B).Degree (P*B.scale) (P*A.scale)
  left : 1 ≤ A.scale
  right : 1 ≤ B.scale
  bound : 1 ≤ P

end Tile

structure NearData (V : Type*) (q : ℕ) where
  A : Tile q
  B : Tile q
  map : ColumnMaps (Fin q) (Fin q) V
  d : ℕ
  e : ℕ
  a : ℕ
  b : ℕ
  i : ℕ
  j : ℕ

namespace NearData

variable {V : Type*} {q : ℕ}
variable (N : NearData V q)

def left (C : Finset V) := cut (fun x ↦ if x%q ∈ N.A.D then
  ColumnMaps.selected C (N.map.left (x/q) (N.A.τ (x%q))) else 0) (q*N.a) (q*N.b)

def right (C : Finset V) := cut (fun x ↦ if x%q ∈ N.B.D then
  ColumnMaps.selected C (N.map.right (x/q) (N.B.τ (x%q))) else 0) (q*N.i) (q*N.j)

def error (c : ℝ) (C : Finset V) (n : ℕ) :=
  |conv (N.left C) (N.right C) n -
    conv (cut (weight c) (q*N.a) (q*N.b)) (cut (weight c) (q*N.i) (q*N.j)) n|

def Self (P : ℝ) : Prop :=
  N.A = N.B ∧ N.d = N.e ∧ N.a = N.i ∧ N.b = N.j ∧ N.map.left = N.map.right ∧
    (N.A.table N.B).LocalBound Eq P

structure Sampling (c : ℝ) (S : Finset V) (p : V → ℝ) : Prop where
  prob : ∀ v ∈ S, p v ∈ Set.Icc (0:ℝ) 1
  left_dvd : N.d ∣ q
  right_dvd : N.e ∣ q
  mem_left : ∀ a ∈ Ico N.a N.b, ∀ u, N.map.left a u ∈ S
  mem_right : ∀ b ∈ Ico N.i N.j, ∀ v, N.map.right b v ∈ S
  encodes : N.map.Encodes (N.A.table N.B) (Ico N.a N.b) (Ico N.i N.j) p
    (sample c N.d N.A.density) (sample c N.e N.B.density)
  upper_left : ∀ a ∈ Ico N.a N.b, ∀ u, ∃ x < q,
    p (N.map.left a u) ≤ sample c N.d N.A.density (x+q*a)
  upper_right : ∀ b ∈ Ico N.i N.j, ∀ v, ∃ y < q,
    p (N.map.right b v) ≤ sample c N.e N.B.density (y+q*b)

structure Sized (D : ℕ) (L P ε W : ℝ) (z r κ : ℕ) : Prop where
  data : N.A.Controlled N.B ε P z r
  shape : N.Self P ∨ N.b ≤ N.i
  positions : z ≤ 16*D
  tol_nonneg : 0 ≤ ε
  tol : ε ≤ exp (-((2:ℝ)^(512*D)))
  step_low : L ≤ 64 * D * W
  step_high : D * W ≤ 64 * L
  start : W ≤ log κ
  left : κ ≤ N.a
  right : κ ≤ N.i
  columns : log ((N.b:ℝ)+N.j+2) ≤ 64*W
  records : log r ≤ 64*W
  length : log (2*((q:ℝ)*N.b+q*N.j+q+2)) ≤ 64*L

end NearData
end Erdos66.Digit
end
end
end F87
section F88


/-! Conditional degrees are normalized by the opposite support size
divided by the square root of its radix. This normalization multiplies
on concatenation and cancels with the sampling density. -/

section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit

namespace Labeled
variable {α β : Type*} [Fintype α] [Fintype β] {A : Labeled α β}
    {P : α → β → Prop} {D E F G : ℝ}

theorem LocalBound.mono (h : A.LocalBound P D) (hle : D ≤ E) : A.LocalBound P E :=
  fun t ht b ↦ (h t ht b).trans hle

theorem Degree.mono (h : A.Degree D E) (hl : D ≤ F) (hr : E ≤ G) : A.Degree F G :=
  ⟨fun u ↦ (h.left u).mono hl, fun v ↦ (h.right v).mono hr⟩

end Labeled

namespace Tile

variable {q t z z' r r' : ℕ} {ε δ P P' C : ℝ} {A B : Tile q} {U V : Tile t}

structure Good (A : Tile q) (δ C : ℝ) : Prop where
  lo : 1 ≤ (A.table A).mean
  hi : (A.table A).mean ≤ C
  det : (A.table A).Deterministic
  edge : ∀ x < q, ∀ e u v, (A.table A).entry x false e u v ≤ 2^16
  flat : ∀ x < q, |((A.table A).cyclic x false : ℝ) - (A.table A).mean| ≤ δ * (A.table A).mean
  repeats : ∀ x < q, ((A.table A).heavy x false : ℝ) ≤ δ * (A.table A).mean
  records : log #(A.table A).rows ≤ δ * log q

theorem scale_nonneg (A : Tile q) : 0 ≤ A.scale := by unfold scale; positivity

theorem density_scale (A : Tile q) : A.density * √(q:ℝ) = A.scale := by
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr A.pos
  have hs := sqrt_pos.mpr hq
  rw [density, scale]
  field_simp
  rw [sq_sqrt hq.le]

theorem density_pos (h : 1 ≤ A.scale) : 0 < A.density := by
  rw [← density_scale] at h
  exact pos_of_mul_pos_left (zero_lt_one.trans_le h) (sqrt_nonneg _)

theorem mean_eq (A B : Tile q) : (A.table B).mean = (q:ℝ) * (A.density*B.density) :=
  Labeled.densities _

theorem scale_sq (A : Tile q) : A.scale^2 = (A.table A).mean := by
  rw [scale, div_pow, sq_sqrt (Nat.cast_nonneg _), sq]
  rfl

theorem scale_free (hq : 0 < q) : (free q hq).scale = √(q:ℝ) := by
  have hqr : (0:ℝ) < q := Nat.cast_pos.mpr hq
  rw [← density_scale, density]
  change ((#(range q) : ℝ)/q) * _ = _
  rw [card_range, div_self hqr.ne', one_mul]

theorem scale_join (A : Tile q) (B : Tile t) : (A.join B).scale = A.scale * B.scale := by
  rw [scale, scale, scale, join_card, Nat.cast_mul, Nat.cast_mul, sqrt_mul (Nat.cast_nonneg _),
    div_mul_div_comm]

theorem density_join (A : Tile q) (B : Tile t) :
    (A.join B).density = A.density * B.density := by
  rw [density, density, density, join_card, Nat.cast_mul, Nat.cast_mul, div_mul_div_comm]

theorem table_join (A B : Tile q) (U V : Tile t) :
    (A.join U).table (B.join V) =
      ((A.table B).join (U.table V)).relabel (pair q t) (pair q t) := rfl

theorem Controlled.join (h : A.Controlled B ε P z r) (h' : U.Controlled V ε P' z' r')
    (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) :
    (A.join U).Controlled (B.join V) ε (P*P') (z+z') (r*r') where
  profile := by
    rw [table_join]
    exact (h.profile.join h'.profile h₀ h₁).relabel _ _
  degree := by
    rw [table_join, scale_join, scale_join, mul_mul_mul_comm P P' B.scale,
      mul_mul_mul_comm P P' A.scale]
    exact (h.degree.join h'.degree).relabel _ _
  left := by rw [scale_join]; exact one_le_mul_of_one_le_of_one_le h.left h'.left
  right := by rw [scale_join]; exact one_le_mul_of_one_le_of_one_le h.right h'.right
  bound := one_le_mul_of_one_le_of_one_le h.bound h'.bound

theorem loops_join (h : (A.table A).LocalBound Eq P) (h' : (U.table U).LocalBound Eq P') :
    ((A.join U).table (A.join U)).LocalBound Eq (P*P') := by
  rw [table_join]
  exact (h.join_eq h').relabel _ _ fun _ _ he ↦ (pair q t).injective he

theorem Controlled.mono (h : A.Controlled B ε P z r) (hp : P ≤ P') (hr : r ≤ r') :
    A.Controlled B ε P' z r' where
  profile := { h.profile with records := h.profile.records.trans hr }
  degree := h.degree.mono (mul_le_mul_of_nonneg_right hp B.scale_nonneg)
    (mul_le_mul_of_nonneg_right hp A.scale_nonneg)
  left := h.left
  right := h.right
  bound := h.bound.trans hp

theorem Good.scale_lo (h : A.Good δ C) : 1 ≤ A.scale := by
  have hl := h.lo
  rw [← scale_sq] at hl
  nlinarith [A.scale_nonneg]

theorem Good.scale_hi (h : A.Good δ C) : A.scale ≤ C := by
  have hu := h.hi
  rw [← scale_sq] at hu
  nlinarith [h.scale_lo]

theorem Good.cap (h : A.Good δ C) : 1 ≤ C := h.lo.trans h.hi

theorem Good.localBound (h : A.Good δ C) (hδ : δ ≤ 1) (R : Fin q → Fin q → Prop) :
    (A.table A).LocalBound R (2*C) := by
  apply Labeled.bound_of_cyclic
  intro x hx b
  rw [Block.cyclic_adjusted]
  have hl := (abs_le.mp (h.flat _ (adjusted_lt hx b))).2
  nlinarith [h.hi, (A.table A).mean_nonneg]

theorem Good.common (h : A.Good δ C) (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hε : ε ≤ 1) :
    A.Controlled A ε (2*C) 1 (#(A.table A).rows * (#(A.table A).rows * 2)) where
  profile := Labeled.profile_restricted hδ hδε h.det h.edge h.flat h.repeats
  degree := by
    have hle := le_mul_of_one_le_right (show 0 ≤ 2*C by linarith [h.cap]) h.scale_lo
    exact ⟨fun _ ↦ (h.localBound (hδε.trans hε) _).mono hle,
      fun _ ↦ (h.localBound (hδε.trans hε) _).mono hle⟩
  left := h.scale_lo
  right := h.scale_lo
  bound := by linarith [h.cap]

theorem card_le_cap (h : A.scale ≤ P) : (#A.D : ℝ) ≤ P * (free q A.pos).scale := by
  rw [scale_free]
  exact (div_le_iff₀ (sqrt_pos.mpr (Nat.cast_pos.mpr A.pos))).mp h

theorem one_le_free (hq : 0 < q) : 1 ≤ (free q hq).scale := by
  rw [scale_free]
  exact one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ q from hq))

theorem left_free (A : Tile q) (h : 1 ≤ A.scale) (hP : A.scale ≤ P) (ε : ℝ) :
    (free q A.pos).Controlled A ε P 0 q where
  profile := Labeled.profile_free ε (.inl rfl) (.inl (free_inj A.pos))
  degree := by
    constructor
    · intro u
      exact (Labeled.bound_left _ (free_inj A.pos) u).mono
        (one_le_mul_of_one_le_of_one_le (h.trans hP) h)
    · intro v
      apply Labeled.bound_of_cyclic
      intro x hx b
      rw [Block.cyclic_left_free _ rfl hx]
      exact card_le_cap hP
  left := one_le_free _
  right := h
  bound := h.trans hP

theorem right_free (A : Tile q) (h : 1 ≤ A.scale) (hP : A.scale ≤ P) (ε : ℝ) :
    A.Controlled (free q A.pos) ε P 0 q where
  profile := Labeled.profile_free ε (.inr rfl) (.inr (free_inj A.pos))
  degree := by
    constructor
    · intro u
      apply Labeled.bound_of_cyclic
      intro x hx b
      rw [Block.cyclic_right_free _ rfl hx]
      exact card_le_cap hP
    · intro v
      exact (Labeled.bound_right _ (free_inj A.pos) v).mono
        (one_le_mul_of_one_le_of_one_le (h.trans hP) h)
  left := h
  right := one_le_free _
  bound := h.trans hP

theorem both_free (hq : 0 < q) (ε : ℝ) :
    (free q hq).Controlled (free q hq) ε 2 0 q where
  profile := Labeled.profile_free ε (.inl rfl) (.inl (free_inj hq))
  degree := by
    have hp := one_le_mul_of_one_le_of_one_le (show (1:ℝ) ≤ 2 by norm_num) (one_le_free hq)
    exact ⟨fun u ↦ (Labeled.bound_left _ (free_inj hq) u).mono hp,
      fun v ↦ (Labeled.bound_right _ (free_inj hq) v).mono hp⟩
  left := one_le_free _
  right := one_le_free _
  bound := by norm_num

theorem loops_free (hq : 0 < q) : ((free q hq).table (free q hq)).LocalBound Eq 2 :=
  Labeled.bound_diagonal _ _ fun _ hx _ hy h ↦ free_inj hq hx hy h

end Tile
end Erdos66.Digit
end
end
end F88
section F89


/-! Representatives of digit labels can be chosen periodic without
changing any list or any tally on the support. -/

section
open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit.Tile

variable {q r : ℕ} {A : Tile q} {B : Tile r}

def Periodic (A : Tile q) : Prop := ∀ x, A.τ (x%q) = A.τ x

def modulo (A : Tile q) : Tile q := { A with τ := fun x ↦ A.τ (x%q) }

theorem periodic_modulo (A : Tile q) : A.modulo.Periodic := by
  intro x
  simp [modulo]

theorem periodic_free (hq : 0 < q) : (free q hq).Periodic := by
  intro x
  apply Fin.ext
  rw [free_val, free_val, Nat.mod_mod]

theorem Periodic.join (_ha : A.Periodic) (hb : B.Periodic) : (A.join B).Periodic := by
  intro x
  rw [join_eq, Nat.mod_mod_of_dvd x (dvd_mul_right q r), Nat.mod_mul_right_div_self]
  exact ⟨rfl,hb _⟩

theorem modulo_eq (A : Tile q) {x : ℕ} (hx : x ∈ A.D) : A.modulo.τ x = A.τ x := by
  simp [modulo, Nat.mod_eq_of_lt (A.lt _ hx)]

theorem modulo_entry (A B : Tile q) :
    (A.modulo.table B.modulo).entry = (A.table B).entry := by
  funext t h e u v
  rw [Labeled.entry_eq, Labeled.entry_eq]
  congr 1
  ext x
  simp only [mem_filter]
  apply and_congr_right
  intro hx
  obtain ⟨hx,hy⟩ := (Block.mem_pairs.mp hx).1
  change (A.modulo.τ x.1,B.modulo.τ x.2) = (u,v) ↔ (A.τ x.1,B.τ x.2) = (u,v)
  rw [A.modulo_eq hx, B.modulo_eq hy]

theorem Good.modulo {δ C : ℝ} (h : A.Good δ C) : A.modulo.Good δ C where
  lo := h.lo
  hi := h.hi
  det := by
    unfold Labeled.Deterministic
    rw [modulo_entry]
    exact h.det
  edge := by rw [modulo_entry]; exact h.edge
  flat := h.flat
  repeats := by
    unfold Labeled.heavy Labeled.heavyRow
    rw [modulo_entry]
    exact h.repeats
  records := by
    unfold Labeled.rows
    rw [modulo_entry]
    exact h.records

end Erdos66.Digit.Tile
end
end
end F89
section F90


/-! Uniform independent row choices used for the shifts and the hash labels. -/

section
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos66
variable {I K : Type*} [Fintype I] [Fintype K]

theorem uniform_total (K : Type*) [Fintype K] [Nonempty K] :
    (∑ _x : K, (1 : ℝ) / Fintype.card K) = 1 := by
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  exact div_self (by positivity)

theorem uniform_product (f : I → K → ℝ) :
    (∑ x : I → K, (1 : ℝ) / Fintype.card (I → K) * ∏ i, f i (x i)) =
    ∏ i, ∑ y, (1 : ℝ) / Fintype.card K * f i y := by
  rw [Fintype.prod_sum (fun i k ↦ (1 : ℝ) / Fintype.card K * f i k)]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [prod_mul_distrib, prod_const, card_univ, div_pow, one_pow,
    Fintype.card_fun, Nat.cast_pow]

theorem uniform_sum_tail [Nonempty K] {F : I → K → ℝ} {B : ℝ} (hb : 0 < B)
    (hf : ∀ i k, F i k ∈ Set.Icc (0 : ℝ) B) {t : ℝ} (ht : 0 ≤ t) (z : ℝ) :
    eventMass univ (fun _ : I → K ↦ (1 : ℝ) / Fintype.card (I → K))
      (fun x ↦ z ≤ ∑ i, F i (x i)) ≤
    exp (((exp t - 1) * (∑ i, (∑ k, F i k) / Fintype.card K) - t*z) / B) := by
  rw [sub_div, exp_sub, le_div_iff₀ (exp_pos _)]
  calc
    _ ≤ ∑ x : I → K, (1 : ℝ) / Fintype.card (I → K) * ∏ i, exp (t * (F i (x i) / B)) := by
      rw [eventMass, sum_filter, sum_mul]
      refine sum_le_sum fun x _ ↦ ?_
      rw [← exp_sum, ← mul_sum, ← sum_div, ← mul_div_assoc]
      split_ifs with he
      · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he ht) hb.le)) (by positivity)
      · rw [zero_mul]
        positivity
    _ = _ := uniform_product (fun i k ↦ exp (t * (F i k / B)))
    _ ≤ _ := by
      rw [mul_sum, sum_div, exp_sum]
      refine Finset.prod_le_prod (fun i _ ↦ sum_nonneg fun k _ ↦ by positivity) fun i _ ↦ ?_
      have h := exponential_one_bound (fun k _ ↦ by positivity) (uniform_total K) hb
        (F := F i) (fun k _ ↦ hf i k) t
      simpa only [one_div, inv_mul_eq_div, mul_div_assoc, sum_div] using h

theorem uniform_upper_tail [Nonempty K] {F : I → K → ℝ} {B : ℝ} (hb : 0 < B)
    (hf : ∀ i k, F i k ∈ Set.Icc (0 : ℝ) B) {t z : ℝ} (ht : 0 ≤ t)
    (hz : exp t * (∑ i, (∑ k, F i k) / Fintype.card K) ≤ z) :
    eventMass univ (fun _ : I → K ↦ (1 : ℝ) / Fintype.card (I → K))
      (fun x ↦ z ≤ ∑ i, F i (x i)) ≤ exp ((1-t) * (z/B)) := by
  apply (uniform_sum_tail hb hf ht z).trans
  have h0 : 0 ≤ ∑ i, (∑ k, F i k) / Fintype.card K :=
    sum_nonneg fun i _ ↦ div_nonneg (sum_nonneg fun k _ ↦ (hf i k).1) (by positivity)
  rw [exp_le_exp, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) hb.le

end Erdos66
end
end
end F90
section F91


/-! Uniform finite experiments. The observation functions may depend
on every index of a finite family of tests. -/

section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

variable {Ω I K J : Type*}

def uniform (Ω : Type*) [Fintype Ω] (_ : Ω) := (1 : ℝ) / Fintype.card Ω

section
variable [Fintype Ω]

theorem uniform_nonneg (x : Ω) : 0 ≤ uniform Ω x := by
  unfold uniform
  positivity

theorem uniform_sum [Nonempty Ω] : ∑ x, uniform Ω x = 1 := uniform_total Ω

theorem uniform_exists [Nonempty Ω] {E : Ω → Prop}
    (h : eventMass univ (uniform Ω) E < 1) : ∃ ω, ¬ E ω := by
  by_contra! he
  have he' : univ.filter E = (univ : Finset Ω) := filter_true_of_mem fun x _ ↦ he x
  rw [eventMass, he', uniform_sum] at h
  exact lt_irrefl _ h

theorem uniform_avoid [Nonempty Ω] (S : Finset J) (E : J → Ω → Prop)
    {q : ℝ} (he : ∀ j ∈ S, eventMass univ (uniform Ω) (E j) ≤ q)
    (hq : (S.card : ℝ) * q < 1) : ∃ ω, ∀ j ∈ S, ¬ E j ω := by
  have h := eventMass_union_bound (s := univ) (w := uniform Ω)
    (fun x _ ↦ uniform_nonneg x) S E
  have h' : eventMass univ (uniform Ω) (fun ω ↦ ∃ j ∈ S, E j ω) < 1 := by
    apply lt_of_le_of_lt (h.trans (sum_le_sum he))
    rwa [sum_const, nsmul_eq_mul]
  obtain ⟨ω,hω⟩ := uniform_exists h'
  exact ⟨ω,fun j hj hj' ↦ hω ⟨j,hj,hj'⟩⟩

theorem uniform_markov {E : Ω → Prop} {f : Ω → ℝ} {x q : ℝ}
    (hf : ∀ ω, 0 ≤ f ω) (hx : 0 < x) (he : ∀ ω, E ω → x ≤ f ω)
    (hm : ∑ ω, uniform Ω ω * f ω ≤ q*x) :
    eventMass univ (uniform Ω) E ≤ q := by
  rw [← mul_le_mul_iff_left₀ hx, eventMass, sum_filter, sum_mul]
  refine le_trans (sum_le_sum ?_) hm
  intro ω _
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left (he ω h) (uniform_nonneg ω)
  · rw [zero_mul]
    exact mul_nonneg (uniform_nonneg ω) (hf ω)

end

variable [Fintype I] [Fintype K] [Nonempty K]

theorem uniform_choices {S : Finset J} (F : J → I → K → ℝ) (z : J → ℝ)
    {B t q : ℝ} (hb : 0 < B) (ht : 0 ≤ t)
    (hf : ∀ j ∈ S, ∀ i k, F j i k ∈ Set.Icc (0 : ℝ) B)
    (hm : ∀ j ∈ S, exp t * (∑ i, (∑ k, F j i k) / Fintype.card K) ≤ z j)
    (hz : ∀ j ∈ S, exp ((1-t)*(z j/B)) ≤ q) (hq : (S.card : ℝ) * q < 1) :
    ∃ x : I → K, ∀ j ∈ S, (∑ i, F j i (x i)) < z j := by
  obtain ⟨x,hx⟩ := uniform_avoid S (fun j (x : I → K) ↦ z j ≤ ∑ i, F j i (x i))
    (fun j hj ↦ (uniform_upper_tail hb (hf j hj) ht (hm j hj)).trans (hz j hj)) hq
  exact ⟨x,fun j hj ↦ lt_of_not_ge (hx j hj)⟩

end Erdos66.Remote
end
end
end F91
section F92


/-! The independent color refinement in §4.3. Each site in D has one
random color. A site determines the complementary summand uniquely. -/

section

open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

variable {q T : ℕ} {D P : Finset ℕ} {S : Finset (Finset ℕ)}

def hit (q : ℕ) (P : Finset ℕ) (v x : ℕ) : Prop :=
  ∃ y ∈ P, (y+x) % q = v

theorem cyclic_card_hit (hp : ∀ y ∈ P, y < q) (D : Finset ℕ) (v : ℕ) :
    (cyclicPairs q P D v).card = (D.filter (hit q P v)).card := by
  refine card_bij (fun z _ ↦ z.2) ?_ ?_ ?_
  · intro z hz
    obtain ⟨⟨hy,hx⟩,h⟩ := mem_cyclicPairs.mp hz
    exact mem_filter.mpr ⟨hx,z.1,hy,h⟩
  · rintro ⟨y,x⟩ hz ⟨y',x'⟩ hz' hxx
    change x = x' at hxx
    subst x'
    obtain ⟨⟨hy,_⟩,he⟩ := mem_cyclicPairs.mp hz
    obtain ⟨⟨hy',_⟩,he'⟩ := mem_cyclicPairs.mp hz'
    have h : y + x ≡ y' + x [MOD q] := he.trans he'.symm
    exact Prod.ext ((Nat.ModEq.add_right_cancel' x h).eq_of_lt_of_lt (hp y hy) (hp y' hy')) rfl
  · intro x hx
    obtain ⟨hx',y,hy,h⟩ := mem_filter.mp hx
    exact ⟨(y,x),mem_cyclicPairs.mpr ⟨⟨hy,hx'⟩,h⟩,rfl⟩

variable {K : Type*}

def coloredHit (q : ℕ) (D : Finset ℕ) (P : Finset ℕ) (v : ℕ) (c : K)
    (x : D) (k : K) : ℝ :=
  if k = c ∧ hit q P v x then 1 else 0

theorem coloredHit_bounds (q : ℕ) (D : Finset ℕ) (P : Finset ℕ) (v : ℕ) (c : K)
    (x : D) (k : K) : coloredHit q D P v c x k ∈ Set.Icc (0 : ℝ) 1 := by
  unfold coloredHit
  split_ifs <;> simp

theorem coloredHit_sum (hp : ∀ y ∈ P, y < q) (D : Finset ℕ) (v : ℕ) (c : K) (f : ℕ → K) :
    (∑ x : D, coloredHit q D P v c x (f x)) =
      ((cyclicPairs q P (D.filter (fun x ↦ f x = c)) v).card : ℝ) := by
  rw [cyclic_card_hit hp, filter_filter, univ_eq_attach]
  exact (sum_attach D (fun x ↦ if f x = c ∧ hit q P v x then (1 : ℝ) else 0)).trans
    (sum_boole _ _)

theorem coloredHit_mean [Fintype K] (hp : ∀ y ∈ P, y < q)
    (D : Finset ℕ) (v : ℕ) (c : K) :
    (∑ x : D, (∑ k, coloredHit q D P v c x k) / Fintype.card K) =
      (cyclicPairs q P D v).card / (Fintype.card K : ℝ) := by
  rw [← sum_div, cyclic_card_hit hp, univ_eq_attach]
  congr 1
  refine Eq.trans ?_ ((sum_attach D (fun x ↦ if hit q P v x then (1 : ℝ) else 0)).trans
    (sum_boole _ _))
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases h : hit q P v x <;> simp [coloredHit,h]

theorem hash_mean {T B x r y : ℝ} (hT : 1 ≤ T) (hB : exp 1 * B ≤ √T)
    (hx : 0 ≤ x) (hy : 1 ≤ y) (hr : r ≤ B*(1+x)) :
    exp (1+log T/2) * (r/T^2) ≤ 20*y + 20*(x/T) := by
  have h0 := zero_lt_one.trans_le hT
  calc
    _ ≤ exp (1+log T/2) * ((B*(1+x))/T^2) := by gcongr
    _ = exp 1 * B * √T * (1+x) / T^2 := by rw [exp_add, exp_half, exp_log h0]; ring
    _ ≤ √T * √T * (1+x) / T^2 := by gcongr
    _ = 1/T + x/T := by rw [Real.mul_self_sqrt h0.le]; field_simp
    _ ≤ _ := by
      have h1 : 1/T ≤ 1 := (div_le_one h0).mpr hT
      linarith only [h1,hy,div_nonneg hx h0.le]

theorem hash_exponent {T Q x y : ℝ} (hT : 1 ≤ T) (hx : 0 ≤ x)
    (hy : log Q ≤ log T * y) :
    exp ((1-(1+log T/2))*((20*y + 20*(x/T))/1)) ≤ exp (-(10*log Q)) := by
  rw [exp_le_exp, div_one]
  have h := mul_nonneg (log_nonneg hT) (div_nonneg hx (zero_le_one.trans hT))
  linarith

theorem hash_union {Q Z T : ℝ} (hQ : 1 < Q) (hT : 0 ≤ T) (hT' : T ≤ Q)
    (hZ : Z ≤ (log Q)^5) :
    Z * (Q*T^2) * exp (-(10*log Q)) < 1 := by
  have h0 := zero_lt_one.trans hQ
  have hz := hZ.trans (pow_le_pow_left₀ (log_nonneg hQ.le) (log_le_self h0.le) 5)
  calc
    _ ≤ Q^5 * (Q*Q^2) * exp (-(10*log Q)) := by gcongr
    _ = exp (8*log Q) * exp (-(10*log Q)) := by
      rw [show (8:ℝ)*log Q = log (Q^8) by rw [log_pow]; norm_num, exp_log (by positivity)]
      ring
    _ < _ := by rw [← exp_add, exp_lt_one_iff]; linarith only [log_pos hQ]

def hashClass (D : Finset ℕ) (f : ℕ → K) (c : K) : Finset ℕ := D.filter fun x ↦ f x = c

/-- The number T² of colors is fixed in advance, as are all the old tests. -/
theorem hash_exists {B : ℝ} (hQ : 1 < (q : ℝ)) (hT : 0 < T) (hT' : T ≤ q)
    (hy : 1 ≤ (log (log q))^2) (hlog : log q ≤ log T * (log (log q))^2)
    (hB : exp 1 * B ≤ √(T : ℝ)) (hs : (S.card : ℝ) ≤ (log q)^5)
    (hp : ∀ P ∈ S, ∀ y ∈ P, y < q)
    (h : ∀ P ∈ S, CyclicBound q P D (B * (1 + P.card / √(q : ℝ)))) :
    ∃ f : ℕ → Fin (T^2), ∀ P ∈ S, ∀ c,
      CyclicBound q P (hashClass D f c)
        (20*(log (log q))^2 + 20*(P.card / √(q : ℝ) / T)) := by
  let : NeZero (T^2) := ⟨(pow_pos hT _).ne'⟩
  let J := Finset ℕ × ℕ × Fin (T^2)
  let W : Finset J := S ×ˢ range q ×ˢ univ
  let F := fun j : J ↦ coloredHit q D j.1 j.2.1 j.2.2
  let z := fun j : J ↦ 20*(log (log q))^2 + 20*(j.1.card / √(q : ℝ) / T)
  have h1 : (1 : ℝ) ≤ T := by exact_mod_cast Nat.one_le_of_lt hT
  have ht : 0 ≤ 1 + log T / 2 := by linarith only [log_nonneg h1]
  have hw : (W.card : ℝ) * exp (-(10*log q)) < 1 := by
    dsimp only [W,J]
    simp only [card_product,card_range,card_univ,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
    exact hash_union hQ (Nat.cast_nonneg _) (Nat.cast_le.mpr hT') hs
  obtain ⟨g,hg⟩ := uniform_choices F z zero_lt_one ht
    (fun j _ ↦ coloredHit_bounds q D j.1 j.2.1 j.2.2)
    (by
      intro j hj
      obtain ⟨hp',hv⟩ := mem_product.mp hj
      have hv' := mem_range.mp (mem_product.mp hv).1
      unfold F z
      rw [coloredHit_mean (hp j.1 hp'), Fintype.card_fin, Nat.cast_pow]
      exact hash_mean h1 hB (by positivity) hy (h _ hp' _ hv'))
    (fun _ _ ↦ hash_exponent h1 (by positivity) hlog) hw
  let f := fun x ↦ if hx : x ∈ D then g ⟨x,hx⟩ else 0
  refine ⟨f, ?_⟩
  intro P hP c v hv
  have hh := hg (P,v,c) (mk_mem_product hP (mk_mem_product (mem_range.mpr hv) (mem_univ c)))
  rw [hashClass, ← coloredHit_sum (hp P hP)]
  refine le_trans (le_of_eq ?_) hh.le
  refine sum_congr rfl fun x _ ↦ ?_
  simp [F,f,x.property]

end Erdos66.Remote
end
end
end F92
section F93


/-! The exact hash size T_Q from §4 and its cost in the number of lists. -/

section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Erdos66.Remote

def hashSize (q : ℕ) : ℕ := ⌈exp (log q / (log (log q))^2)⌉₊

theorem hashSize_lower (q : ℕ) :
    exp (log q / (log (log q))^2) ≤ (hashSize q : ℝ) := Nat.le_ceil _

theorem hashSize_pos (q : ℕ) : 0 < hashSize q := by
  exact_mod_cast (exp_pos _).trans_le (hashSize_lower q)

theorem hashSize_log {q : ℕ} (h : 0 < log (log q)) :
    log q ≤ log (hashSize q) * (log (log q))^2 := by
  rw [← div_le_iff₀ (by positivity), ← exp_le_exp, exp_log (Nat.cast_pos.mpr (hashSize_pos q))]
  exact hashSize_lower q

theorem hashSize_upper {q : ℕ} (hQ : 1 ≤ (q : ℝ)) (h : 1 ≤ log (log q)) :
    hashSize q ≤ q := by
  rw [hashSize, Nat.ceil_le, ← Real.le_log_iff_exp_le (zero_lt_one.trans_le hQ)]
  exact div_le_self (log_nonneg hQ) (one_le_pow₀ h)

theorem hashSize_cost {q : ℕ} (hQ : 1 ≤ (q : ℝ)) :
    log (hashSize q) ≤ log 2 + log q / (log (log q))^2 := by
  let x := log q / (log (log q))^2
  have hx : 1 ≤ exp x := Real.one_le_exp (div_nonneg (log_nonneg hQ) (sq_nonneg _))
  rw [log_le_iff_le_exp (Nat.cast_pos.mpr (hashSize_pos q)), exp_add, exp_log (by norm_num)]
  exact (Nat.ceil_lt_add_one (exp_pos x).le).le.trans (by linarith only [hx])

theorem log_nat_atTop : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem loglog_nat_atTop : Tendsto (fun n : ℕ ↦ Real.log (Real.log n)) atTop atTop :=
  Real.tendsto_log_atTop.comp log_nat_atTop

theorem eventually_hash_cost {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, log (hashSize q) ≤ ε * log q := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ),
      log_nat_atTop.eventually_ge_atTop (2*log 2 / ε),
      loglog_nat_atTop.eventually_ge_atTop 1,
      loglog_nat_atTop.eventually_ge_atTop (2 / ε)] with q hq hq' hl hl'
  have hx : 2*log 2 ≤ ε*log q := (div_le_iff₀' h).mp hq'
  have hy : 2 ≤ ε*(log (log q))^2 := (div_le_iff₀' h).mp
    (hl'.trans (le_self_pow₀ hl (by decide)))
  have h0 := zero_lt_one.trans_le hl
  have hdiv : log q / (log (log q))^2 ≤ ε*log q / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right hy (log_nonneg hq)]
  exact (hashSize_cost hq).trans (by linarith only [hx,hdiv])

theorem eventually_cube : ∀ᶠ x : ℝ in atTop, 8*(log x)^3 ≤ x := by
  have hl := (isLittleO_log_rpow_rpow_atTop ((3 : ℕ) : ℝ) (s := 1) zero_lt_one).def
    (show (0 : ℝ) < 1/8 by norm_num)
  filter_upwards [hl, eventually_ge_atTop (1 : ℝ)] with x hx hx'
  rw [Real.rpow_natCast, Real.rpow_one, Real.norm_of_nonneg
    (pow_nonneg (log_nonneg hx') _), Real.norm_of_nonneg (zero_le_one.trans hx')] at hx
  linarith only [hx]

theorem eventually_hash_sqrt (B : ℝ) :
    ∀ᶠ q : ℕ in atTop, exp 1 * (B*(log q)^3) ≤ √(hashSize q : ℝ) := by
  filter_upwards [log_nat_atTop.eventually_ge_atTop (exp 1 * B),
    log_nat_atTop.eventually_ge_atTop 1, loglog_nat_atTop.eventually_ge_atTop 1,
    log_nat_atTop.eventually eventually_cube] with q hb h1 h2 hc
  have hx := zero_lt_one.trans_le h1
  have hy := zero_lt_one.trans_le h2
  calc
    _ = (exp 1 * B)*(log q)^3 := by rw [mul_assoc]
    _ ≤ log q * (log q)^3 := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = exp (4*log (log q)) := by
      rw [show (4 : ℝ)*log (log q) = log ((log q)^4) by rw [log_pow]; norm_num,
        exp_log (by positivity)]
      ring
    _ ≤ exp ((log q / (log (log q))^2)/2) := by
      rw [exp_le_exp, le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
      linarith only [hc]
    _ ≤ _ := by rw [exp_half]; exact Real.sqrt_le_sqrt (hashSize_lower q)

/-- The threshold is fixed before D and the tests are supplied. -/
theorem eventually_hash_exists (B : ℝ) :
    ∀ᶠ q : ℕ in atTop, ∀ (D : Finset ℕ) (S : Finset (Finset ℕ)),
      (S.card : ℝ) ≤ (log q)^5 → (∀ P ∈ S, ∀ y ∈ P, y < q) →
      (∀ P ∈ S, CyclicBound q P D (B*(log q)^3 * (1 + P.card / √(q : ℝ)))) →
      ∃ f : ℕ → Fin ((hashSize q)^2), ∀ P ∈ S, ∀ c,
        CyclicBound q P (hashClass D f c)
          (20*(log (log q))^2 + 20*(P.card / √(q : ℝ) / hashSize q)) := by
  filter_upwards [eventually_hash_sqrt B, loglog_nat_atTop.eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (1 : ℝ)] with q hb hy hq
  intro D S hs hp h
  exact hash_exists hq (hashSize_pos q) (hashSize_upper hq.le hy) (one_le_pow₀ hy)
    (hashSize_log (zero_lt_one.trans_le hy)) hb hs hp h

end Erdos66.Remote
end
end
end F93
section F94


/-! Quantifiers for the finite construction before instantiating the
prefix translations or hash. The same atlas works for every supplied
family of earlier sets. -/

section
open Finset Filter Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit
open Plane Remote

def WordInput : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/2 →
    ∃ ε : ℝ, 0 < ε ∧ ∃ m : Fin 16 → ℕ, ∃ f B k a : ℕ,
      (∀ i, 0 < m i) ∧ 2 ≤ f ∧ 0 < B ∧ 0 < k ∧ a.Coprime k ∧
      ∀ K : ℕ, 0 < K → ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
        p ≡ a [MOD k] → ∃ A : Atlas m (ZMod p), (∀ i, (A i).Good ε) ∧
        ∀ Q : ℕ, B * ((∏ i, m i)*f^33*p^32) ≤ Q → Q ≤ K * ((∏ i, m i)*f^33*p^32) →
        ∀ E : Encoding m p, E.f = f → E.A = A → PrefixShift E.shifts →
        ∀ g : ℕ → Fin (hashSize Q^2),
        ∃ T : Tile Q, T.D = E.D Q ∧ T.Good δ C ∧
          ∀ x ∈ T.D, ∀ y ∈ T.D, T.τ x = T.τ y → g x = g y

end Erdos66.Digit
end
end
end F94
section F95


/-! The label alphabet can be compressed to Fin Q by choosing a
representative of every realized label. Equality on the digit range
preserves all recorded data exactly. -/

section
open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit
open Plane Remote

def representative {α : Type*} {Q : ℕ} (hq : 0 < Q) (f : ℕ → α) (a : α) : Fin Q :=
  if h : ∃ x < Q, f x = a then ⟨h.choose,h.choose_spec.1⟩ else ⟨0,hq⟩

theorem representative_spec {α : Type*} {Q : ℕ} (hq : 0 < Q) (f : ℕ → α)
    {x : ℕ} (hx : x < Q) : f (representative hq f (f x)).val = f x := by
  have h : ∃ y < Q, f y = f x := ⟨x,hx,rfl⟩
  rw [representative,dif_pos h]
  exact h.choose_spec.2

namespace Encoding

abbrev Aux (m : Fin 16 → ℕ) (f K H : ℕ) :=
  Fin (I m) × (Fin 33 → Fin f) × Fin K × Bool × Fin H

variable {m : Fin 16 → ℕ} {p : ℕ} [Fact p.Prime] {E : Encoding m p}
    {Q K H : ℕ}

structure Labeling (E : Encoding m p) (Q K H : ℕ) where
  qpos : 0 < Q
  kpos : 0 < K
  cover : Q ≤ K * E.q
  g : ℕ → Fin H

def letters (E : Encoding m p) (x : ℕ) := wordCode E.A E.shifts (E.read (x%E.q))

namespace Labeling
variable (Z : E.Labeling Q K H)

def aux (x : ℕ) : Aux m E.f K H :=
  (idxCode m (E.idx x), E.coins (x%E.q), ⟨x/E.q % K,Nat.mod_lt _ Z.kpos⟩,
    decide (2*x < Q),Z.g x)

def key (x : ℕ) := (Z.aux x, E.letters x)

def encode (a : Aux m E.f K H) (u : Fin 16 → ℕ) : Fin Q :=
  representative Z.qpos Z.key (a,u)

def tile : Tile Q where
  pos := Z.qpos
  D := E.D Q
  lt _ hx := (E.mem_D.mp hx).1
  τ x := representative Z.qpos Z.key (Z.key (x%Q))

theorem tile_D : Z.tile.D = E.D Q := rfl

theorem periodic : Z.tile.Periodic := by
  intro x
  simp [tile]

theorem encode_eq {x : ℕ} (hx : x < Q) :
    Z.encode (Z.aux x) (E.letters x) = Z.tile.τ x := by
  simp only [tile, Nat.mod_eq_of_lt hx]
  rfl

theorem key_eq {x y : ℕ} (hx : x < Q) (hy : y < Q) (he : Z.tile.τ x = Z.tile.τ y) :
    Z.key x = Z.key y := by
  rw [← Z.encode_eq hx, ← Z.encode_eq hy] at he
  have H : representative Z.qpos Z.key (Z.key x) = representative Z.qpos Z.key (Z.key y) := he
  exact (representative_spec Z.qpos Z.key hx).symm.trans
    ((congrArg (fun i : Fin Q ↦ Z.key i.val) H).trans (representative_spec Z.qpos Z.key hy))

theorem aux_eq {x y : ℕ} (hx : x < Q) (hy : y < Q) (he : Z.tile.τ x = Z.tile.τ y) :
    Z.aux x = Z.aux y := by
  have h := Z.key_eq hx hy he
  unfold key at h
  exact (Prod.mk.inj h).1

theorem letters_eq {x y : ℕ} (hx : x < Q) (hy : y < Q) (he : Z.tile.τ x = Z.tile.τ y) :
    E.letters x = E.letters y := by
  have h := Z.key_eq hx hy he
  unfold key at h
  exact (Prod.mk.inj h).2

theorem coins_eq {x y : ℕ} (hx : x < Q) (hy : y < Q) (he : Z.tile.τ x = Z.tile.τ y) :
    E.coins (x%E.q) = E.coins (y%E.q) :=
  congrArg (fun a : Aux m E.f K H ↦ a.2.1) (Z.aux_eq hx hy he)

theorem hash_eq {x y : ℕ} (hx : x < Q) (hy : y < Q) (he : Z.tile.τ x = Z.tile.τ y) :
    Z.g x = Z.g y := congrArg (fun a : Aux m E.f K H ↦ a.2.2.2.2) (Z.aux_eq hx hy he)

theorem half_eq {x y : ℕ} (hx : x < Q) (hy : y < Q) (he : Z.tile.τ x = Z.tile.τ y) :
    2*x < Q ↔ 2*y < Q := by
  have H : decide (2*x<Q) = decide (2*y<Q) :=
    congrArg (fun a : Aux m E.f K H ↦ a.2.2.2.1) (Z.aux_eq hx hy he)
  simpa using H

include Z in
theorem copy_lt {x : ℕ} (hx : x < Q) : x/E.q < K :=
  (Nat.div_lt_iff_lt_mul E.q_pos).mpr (hx.trans_le Z.cover)

theorem copy_eq {x y : ℕ} (hx : x < Q) (hy : y < Q) (he : Z.tile.τ x = Z.tile.τ y) :
    x/E.q = y/E.q := by
  have H : x/E.q % K = y/E.q % K :=
    congrArg (fun a : Aux m E.f K H ↦ a.2.2.1.val) (Z.aux_eq hx hy he)
  rwa [Nat.mod_eq_of_lt (Z.copy_lt hx), Nat.mod_eq_of_lt (Z.copy_lt hy)] at H

theorem recover {x y : ℕ} (hx : x < Q) (hy : y < Q) (he : Z.tile.τ x = Z.tile.τ y)
    (hr : E.read (x%E.q) = E.read (y%E.q)) : x = y := by
  apply Raw.eq_of_mod_div _ (Z.copy_eq hx hy he)
  apply E.read_injective _ hr (Z.coins_eq hx hy he)
  rw [Nat.div_eq_of_lt (Nat.mod_lt x E.q_pos), Nat.div_eq_of_lt (Nat.mod_lt y E.q_pos)]

theorem deterministic : (Z.tile.table Z.tile).Deterministic := by
  apply Labeled.deterministic_of_halves
  · exact fun _ hx _ hy ↦ Z.half_eq (Z.tile.lt _ hx) (Z.tile.lt _ hy)
  · exact fun _ hx _ hy ↦ Z.half_eq (Z.tile.lt _ hx) (Z.tile.lt _ hy)

end Labeling
end Encoding
end Erdos66.Digit
end
end
end F95
section F96


/-! At a fixed ordinary integer sum, equal final labels force the same
path of carries and the same two word codes. The map to word pairs is
injective on each such class. -/

section
open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit.Encoding
open Plane Remote

variable {m : Fin 16 → ℕ} {p : ℕ} [Fact p.Prime] {Q K H : ℕ}
    {x y : ℕ × ℕ} {E : Encoding m p}

def remPair (E : Encoding m p) (x : ℕ × ℕ) := (x.1%E.q,x.2%E.q)

def readPair (E : Encoding m p) (x : ℕ × ℕ) := E.reads (E.remPair x)

def bitPair (E : Encoding m p) (x : ℕ × ℕ) := E.path (E.remPair x)

def atDigit (E : Encoding m p) (Q : ℕ) (x : ℕ × ℕ) := x.1 ∈ E.D Q ∧ x.2 ∈ E.D Q

theorem atDigit.lo (h : E.atDigit Q x) : x.1 < Q := (E.mem_D.mp h.1).1
theorem atDigit.hi (h : E.atDigit Q x) : x.2 < Q := (E.mem_D.mp h.2).1

theorem remPair_sum (E : Encoding m p) (x : ℕ × ℕ) :
    ((E.remPair x).1+(E.remPair x).2)%E.q = (x.1+x.2)%E.q := by
  exact (Nat.add_mod x.1 x.2 E.q).symm

theorem atDigit.mem (h : E.atDigit Q x) :
    E.remPair x ∈ E.outer_pairs E.q ((x.1+x.2)%E.q) :=
  mem_outer_pairs.mpr ⟨⟨((E.mem_D_mod _ _).mp h.1).2,
    ((E.mem_D_mod _ _).mp h.2).2⟩,E.remPair_sum x⟩

theorem atDigit.branch (h : E.atDigit Q x) :
    E.readPair x ∈ E.branches ((x.1+x.2)%E.q) (E.bitPair x) := E.reads_mem h.mem

namespace Labeling
variable (Z : E.Labeling Q K H)

structure Same (x y : ℕ × ℕ) : Prop where
  src : E.atDigit Q x
  dst : E.atDigit Q y
  add : x.1+x.2 = y.1+y.2
  left : Z.tile.τ x.1 = Z.tile.τ y.1
  right : Z.tile.τ x.2 = Z.tile.τ y.2

variable {Z}

theorem Same.path (h : Z.Same x y) : E.bitPair x = E.bitPair y := by
  have h₁ := E.coinSum_bits (E.remPair_sum x)
  have h₂ := E.coinSum_bits (E.remPair_sum y)
  rw [h.add] at h₁
  exact E.unique_bits h₁ h₂ (Z.coins_eq h.src.lo h.dst.lo h.left)
    (Z.coins_eq h.src.hi h.dst.hi h.right)

theorem Same.code (h : Z.Same x y) :
    codes E.A E.shifts (E.readPair x) = codes E.A E.shifts (E.readPair y) :=
  Prod.ext (Z.letters_eq h.src.lo h.dst.lo h.left) (Z.letters_eq h.src.hi h.dst.hi h.right)

theorem Same.recover (h : Z.Same x y) (hr : E.readPair x = E.readPair y) : x = y :=
  Prod.ext (Z.recover h.src.lo h.dst.lo h.left (congrArg Prod.fst hr))
    (Z.recover h.src.hi h.dst.hi h.right (congrArg Prod.snd hr))

theorem Same.branch (h : Z.Same x y) :
    E.readPair x ∈ E.branches ((y.1+y.2)%E.q) (E.bitPair y) := by
  have hx := h.src.branch
  rwa [h.add,h.path] at hx

theorem Same.repeated (h : Z.Same y x) (hne : y ≠ x) :
    E.remPair x ∈ E.bad ((x.1+x.2)%E.q) := by
  refine mem_filter.mpr ⟨h.dst.mem,?_⟩
  exact mem_repeatedPairs.mpr ⟨h.dst.branch,E.readPair y,h.branch,mt h.recover hne,h.code⟩

variable (Z)

theorem weight_class {θ : ℝ} (hA : ∀ i, (E.A i).Good θ) (hf : PrefixShift E.shifts)
    (S : Finset (ℕ × ℕ)) (hs : ∀ x ∈ S, ∀ y ∈ S, Z.Same x y) : #S ≤ 2^16 := by
  rcases S.eq_empty_or_nonempty with he | ⟨y,hy⟩
  · simp [he]
  let t := (y.1+y.2)%E.q
  have H := wordPairs_weight hA hf (Nat.mod_lt t E.I_pos) (E.target t (E.bitPair y))
    (codes E.A E.shifts (E.readPair y))
  refine le_trans (card_le_card_of_injOn E.readPair ?_ ?_) H
  · intro x hx
    have h := hs x hx y hy
    exact mem_filter.mpr ⟨h.branch,h.code⟩
  · exact fun x hx y hy ↦ (hs x hx y hy).recover

theorem edge {θ : ℝ} (hA : ∀ i, (E.A i).Good θ) (hf : PrefixShift E.shifts)
    (t : ℕ) (e : Bool) (u v : Fin Q) :
    (Z.tile.table Z.tile).entry t false e u v ≤ 2^16 := by
  let A := Z.tile.table Z.tile
  have hmem {x : ℕ × ℕ} (hx : x ∈ (A.fiber u v).pairs t false e) :
      E.atDigit Q x ∧ x.1+x.2 = t+Q*e.toNat ∧ Z.tile.τ x.1 = u ∧ Z.tile.τ x.2 = v := by
    obtain ⟨⟨ha,hb⟩,hs⟩ := Block.mem_pairs.mp hx
    obtain ⟨ha,hu⟩ := (A.mem_fiber_left u v _).mp ha
    obtain ⟨hb,hv⟩ := (A.mem_fiber_right u v _).mp hb
    exact ⟨⟨ha,hb⟩,hs,hu,hv⟩
  refine Z.weight_class hA hf ((A.fiber u v).pairs t false e) ?_
  intro x hx y hy
  obtain ⟨hx,hx',hl,hr⟩ := hmem hx
  obtain ⟨hy,hy',hl',hr'⟩ := hmem hy
  exact ⟨hx,hy,hx'.trans hy'.symm,hl.trans hl'.symm,hr.trans hr'.symm⟩

end Labeling
end Erdos66.Digit.Encoding
end
end
end F96
section F97


/-!
Section 4.2. Compare the mass of repeated table entries with the set of
ordered pairs having another pair at exactly the same ordinary sum.
-/

section

namespace Erdos66.Digit.Tile

open Finset Remote

variable {Q n : ℕ}

def duplicate (T : Tile Q) (n : ℕ) : Finset (ℕ × ℕ) :=
  (cyclicPairs Q T.D T.D n).filter fun x ↦
    ∃ y ∈ cyclicPairs Q T.D T.D n, y ≠ x ∧ y.1 + y.2 = x.1 + x.2 ∧
      T.τ y.1 = T.τ x.1 ∧ T.τ y.2 = T.τ x.2

private def signature (T : Tile Q) (x : ℕ × ℕ) : Bool × Fin Q × Fin Q :=
  (decide (Q ≤ x.1 + x.2), T.τ x.1, T.τ x.2)

private theorem signature_eq {T : Tile Q} (hn : n < Q) {e : Bool} {u v : Fin Q}
    {x : ℕ × ℕ} (hx : x ∈ (T.table T).pairs n false e)
    (hl : (T.τ x.1, T.τ x.2) = (u, v)) :
    x ∈ cyclicPairs Q T.D T.D n ∧ signature T x = (e, u, v) ∧
      x.1 + x.2 = n + Q * e.toNat := by
  obtain ⟨hD, hs⟩ := Block.mem_pairs.mp hx
  change x.1 + x.2 + 0 = n + Q * e.toNat at hs
  rw [add_zero] at hs
  refine ⟨mem_cyclicPairs.mpr ⟨hD, ?_⟩, Prod.ext ?_ hl, hs⟩
  · rw [hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn]
  · change decide (Q ≤ x.1 + x.2) = e
    rw [hs]
    cases e <;> simp [not_le.mpr hn]

private theorem repeat_le (T : Tile Q) (hn : n < Q) (e : Bool) (u v : Fin Q) :
    repeated ((T.table T).entry n false e u v) ≤
      ((T.duplicate n).filter fun x ↦ signature T x = (e, u, v)).card := by
  let S := ((T.table T).fiber u v).pairs n false e
  have hmem (x : ℕ × ℕ) (hx : x ∈ S) :
      x ∈ (T.table T).pairs n false e ∧ (T.τ x.1, T.τ x.2) = (u,v) := by
    obtain ⟨⟨ha,hb⟩,hs⟩ := Block.mem_pairs.mp hx
    obtain ⟨hx₁,he₁⟩ := ((T.table T).mem_fiber_left u v x.1).mp ha
    obtain ⟨hx₂,he₂⟩ := ((T.table T).mem_fiber_right u v x.2).mp hb
    exact ⟨Block.mem_pairs.mpr ⟨⟨hx₁,hx₂⟩,hs⟩, Prod.ext he₁ he₂⟩
  change repeated S.card ≤ _
  unfold repeated
  split
  · exact Nat.zero_le _
  · rename_i h
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (lt_of_not_ge h)
    apply card_le_card
    intro x hx
    obtain ⟨hx', hxL⟩ := hmem x hx
    obtain ⟨hcx, hsx, hex⟩ := signature_eq (T := T) hn hx' hxL
    obtain ⟨y, hy, hyx⟩ : ∃ y ∈ S, y ≠ x := by
      by_cases hax : a = x
      · exact ⟨b, hb, by rw [← hax]; exact Ne.symm hab⟩
      · exact ⟨a, ha, hax⟩
    obtain ⟨hy', hyL⟩ := hmem y hy
    obtain ⟨hcy, _, hey⟩ := signature_eq (T := T) hn hy' hyL
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hcx, y, hcy, hyx, hey.trans hex.symm,
      Prod.mk.inj (hyL.trans hxL.symm)⟩, hsx⟩

theorem heavy_le_duplicate (T : Tile Q) {n : ℕ} (hn : n < Q) :
    (T.table T).heavy n false ≤ (T.duplicate n).card := by
  have hs : Set.MapsTo (signature T) (T.duplicate n) (univ : Finset (Bool × Fin Q × Fin Q)) :=
    fun _ _ ↦ mem_univ _
  rw [card_eq_sum_card_fiberwise hs, Fintype.sum_prod_type]
  unfold Labeled.heavy Labeled.heavyRow
  apply sum_le_sum
  intro e _
  rw [Fintype.sum_prod_type]
  exact sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ repeat_le T hn e u v

end Erdos66.Digit.Tile
end
end F97
section F98


/-!
Section 4.2. A fixed residue occurs either the floor or the ceiling number
of times in an arbitrary integer interval. This includes empty intervals.
-/

section

namespace Erdos66.Digit.Cut

open Finset

variable {q u : ℕ}

def window (q a l u : ℕ) : Finset ℕ :=
  (range l).filter fun j ↦ (a + j) % q = u

theorem mem_window {a l j : ℕ} :
    j ∈ window q a l u ↔ j < l ∧ (a + j) % q = u := by
  rw [window, mem_filter, mem_range]

theorem window_lower (hq : 0 < q) (hu : u < q) (a l : ℕ) :
    l / q ≤ (window q a l u).card := by
  let r := (u + q - a % q) % q
  have hr : r < q := Nat.mod_lt _ hq
  have ha : (a + r) % q = u := by
    have ham := Nat.mod_lt a hq
    unfold r
    rw [← Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_sub_cancel' (by omega),
      Nat.add_mod_right, Nat.mod_eq_of_lt hu]
  rw [← card_range (l / q)]
  apply card_le_card_of_injOn (fun i ↦ r + q * i)
  · intro i hi
    have h := (Nat.le_div_iff_mul_le hq).mp (show i + 1 ≤ l / q from mem_range.mp hi)
    rw [Nat.succ_mul, mul_comm i] at h
    change r + q * i ∈ window q a l u
    rw [mem_window, ← add_assoc, Nat.add_mul_mod_self_left]
    exact ⟨by omega, ha⟩
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel he)

theorem window_upper (q a l u : ℕ) : (window q a l u).card ≤ l / q + 1 := by
  rw [← card_range (l / q + 1)]
  apply card_le_card_of_injOn (fun j ↦ j / q)
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_window.mp hi).1.le))
  · intro i hi j hj he
    have h : a + i ≡ a + j [MOD q] :=
      (mem_window.mp hi).2.trans (mem_window.mp hj).2.symm
    change i / q = j / q at he
    have hm : i % q = j % q := Nat.ModEq.add_left_cancel' a h
    calc
      _ = i % q + q * (i / q) := (Nat.mod_add_div _ _).symm
      _ = _ := by rw [hm, he, Nat.mod_add_div]

theorem quotient_bounds (hq : 0 < q) (l : ℕ) :
    (l : ℝ) / q - 1 ≤ (↑(l / q) : ℝ) ∧ (↑(l / q) : ℝ) ≤ (l : ℝ) / q := by
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ hq', add_mul, one_mul, mul_comm]
    have hh := Nat.mod_add_div l q
    have hr := Nat.mod_lt l hq
    exact_mod_cast (show l ≤ q * (l / q) + q by omega)
  · rw [le_div_iff₀ hq']
    exact_mod_cast Nat.div_mul_le_self l q

theorem window_bounds (hq : 0 < q) (hu : u < q) (a l : ℕ) :
    (l : ℝ) / q - 1 ≤ ((window q a l u).card : ℝ) ∧
      ((window q a l u).card : ℝ) ≤ (l : ℝ) / q + 1 := by
  obtain ⟨h1, h2⟩ := quotient_bounds hq l
  exact ⟨h1.trans (Nat.cast_le.mpr (window_lower hq hu a l)),
    le_trans (Nat.cast_le.mpr (window_upper q a l u))
      (by rw [Nat.cast_add, Nat.cast_one]; exact add_le_add_left h2 _)⟩

theorem lower_fibers {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    {g : α → β} {b : ℝ} (hm : Set.MapsTo g s t)
    (h : ∀ y ∈ t, b ≤ ((s.filter fun x ↦ g x = y).card : ℝ)) :
    b * t.card ≤ (s.card : ℝ) := by
  rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum]
  exact le_trans (le_of_eq (by rw [sum_const, nsmul_eq_mul, mul_comm] :
    b * t.card = ∑ _ ∈ t, b)) (sum_le_sum h)

theorem upper_fibers {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    {g : α → β} {b : ℝ} (hm : Set.MapsTo g s t)
    (h : ∀ y ∈ t, ((s.filter fun x ↦ g x = y).card : ℝ) ≤ b) :
    (s.card : ℝ) ≤ b * t.card := by
  rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum]
  exact (sum_le_sum h).trans (by rw [sum_const, nsmul_eq_mul, mul_comm])

end Erdos66.Digit.Cut
end
end F98
section F99


/-!
Section 4.2. At a fixed ordinary sum each inner pair lifts once for every
allowed first summand in its residue class. A subfamily of pairs can only
decrease that fiber size.
-/

section

namespace Erdos66.Digit

open Finset Remote

namespace Cut

def Segment (Q s a l : ℕ) : Prop :=
  ∀ x : ℕ, a ≤ x ∧ x < a + l ↔ x < Q ∧ x ≤ s ∧ s - x < Q

theorem left_segment {n Q : ℕ} (hn : n < Q) : Segment Q n 0 (n + 1) := by
  intro x
  omega

theorem right_segment {n Q : ℕ} (hn : n < Q) : Segment Q (n + Q) (n + 1) (Q - (n + 1)) := by
  intro x
  omega

theorem window_bound (q a l u : ℕ) (hq : 0 < q) :
    ((window q a l u).card : ℝ) ≤ (l : ℝ) / q + 1 := by
  refine le_trans (Nat.cast_le.mpr (window_upper q a l u)) ?_
  rw [Nat.cast_add, Nat.cast_one]
  exact add_le_add_left (quotient_bounds hq l).2 _

def reduce (q : ℕ) (w : ℕ × ℕ) : ℕ × ℕ := (w.1 % q, w.2 % q)

theorem mem_sum {S : Finset ℕ} {s : ℕ} {x : ℕ × ℕ} :
    x ∈ sumPairs S S s ↔ (x.1 ∈ S ∧ x.2 ∈ S) ∧ x.1 + x.2 = s := by
  rw [sumPairs, mem_filter, mem_product]

end Cut

namespace Encoding

open Cut

variable {m : Fin 16 → ℕ} {p Q n s a l : ℕ} [Fact p.Prime] (E : Encoding m p)

theorem outer_card (Q : ℕ) :
    ((Q : ℝ) / E.q - 1) * (E.D E.q).card ≤ ((E.D Q).card : ℝ) ∧
      ((E.D Q).card : ℝ) ≤ ((Q : ℝ) / E.q + 1) * (E.D E.q).card := by
  have hs : Set.MapsTo (fun x ↦ x % E.q) (E.D Q) (E.D E.q) :=
    fun x hx ↦ ((E.mem_D_mod _ _).mp hx).2
  have hwin (u : ℕ) (hu : u ∈ E.D E.q) :
      ((E.D Q).filter fun x ↦ x % E.q = u) = window E.q 0 Q u := by
    ext x
    rw [mem_filter, E.mem_D_mod, mem_window, zero_add]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.symm ▸ hu⟩, h.2⟩⟩
  constructor
  · apply lower_fibers hs
    intro u hu
    rw [hwin u hu]
    exact (window_bounds E.q_pos (E.mem_D.mp hu).1 0 Q).1
  · apply upper_fibers hs
    intro u hu
    rw [hwin u hu]
    exact window_bound _ _ _ _ E.q_pos

theorem reduce_sum :
    Set.MapsTo (reduce E.q) (sumPairs (E.D Q) (E.D Q) s) (E.outer_pairs E.q (s % E.q)) := by
  intro w hw
  obtain ⟨⟨hx, hy⟩, he⟩ := mem_sum.mp hw
  refine mem_outer_pairs.mpr ⟨⟨((E.mem_D_mod _ _).mp hx).2,
    ((E.mem_D_mod _ _).mp hy).2⟩, ?_⟩
  exact (Nat.add_mod _ _ _).symm.trans (congrArg (· % E.q) he)

theorem lift_sum (hs : Segment Q s a l) {b : ℕ × ℕ} (hb : b ∈ E.outer_pairs E.q (s % E.q))
    {j : ℕ} (hj : j ∈ window E.q a l b.1) :
    (a + j, s - (a + j)) ∈ sumPairs (E.D Q) (E.D Q) s ∧
      reduce E.q (a + j, s - (a + j)) = b := by
  obtain ⟨⟨h1, h2⟩, he⟩ := mem_outer_pairs.mp hb
  obtain ⟨hj, hx⟩ := mem_window.mp hj
  obtain ⟨hxQ, hxs, hyQ⟩ := (hs (a + j)).mp ⟨by omega, by omega⟩
  have hxy : a + j + (s - (a + j)) = s := Nat.add_sub_of_le hxs
  have hy : (s - (a + j)) % E.q = b.2 := by
    have h : b.1 + (s - (a + j)) ≡ b.1 + b.2 [MOD E.q] := by
      change (b.1 + (s - (a + j))) % E.q = (b.1 + b.2) % E.q
      rw [he, ← hx, Nat.mod_add_mod, hxy]
    have h' : (s - (a + j)) % E.q = b.2 % E.q := Nat.ModEq.add_left_cancel' _ h
    rwa [Nat.mod_eq_of_lt (E.mem_D.mp h2).1] at h'
  exact ⟨mem_sum.mpr ⟨⟨(E.mem_D_mod _ _).mpr ⟨hxQ, hx.symm ▸ h1⟩,
    (E.mem_D_mod _ _).mpr ⟨hyQ, hy.symm ▸ h2⟩⟩, hxy⟩, Prod.ext hx hy⟩

theorem segment_lower (hs : Segment Q s a l) {L : ℝ} (h0 : 0 ≤ L)
    (h : L ≤ ((E.outer_pairs E.q (s % E.q)).card : ℝ)) :
    ((l : ℝ) / E.q - 1) * L ≤ ((sumPairs (E.D Q) (E.D Q) s).card : ℝ) := by
  refine le_trans (mul_le_mul (quotient_bounds E.q_pos l).1 h h0 (Nat.cast_nonneg _))
    (lower_fibers E.reduce_sum ?_)
  intro b hb
  apply Nat.cast_le.mpr
  refine (window_lower E.q_pos (E.mem_D.mp (mem_outer_pairs.mp hb).1.1).1 a l).trans ?_
  apply card_le_card_of_injOn (fun j ↦ (a + j, s - (a + j)))
  · intro j hj
    exact mem_filter.mpr (E.lift_sum hs hb hj)
  · intro i _ j _ hij
    exact Nat.add_left_cancel (congrArg Prod.fst hij)

theorem segment_upper (hs : Segment Q s a l) (T Y : Finset (ℕ × ℕ))
    (hT : T ⊆ sumPairs (E.D Q) (E.D Q) s) (hm : Set.MapsTo (reduce E.q) T Y)
    {U : ℝ} (hu : (Y.card : ℝ) ≤ U) :
    (T.card : ℝ) ≤ ((l : ℝ) / E.q + 1) * U := by
  refine le_trans (upper_fibers hm ?_) (mul_le_mul_of_nonneg_left hu (by positivity))
  intro b _
  have hb (w : ℕ × ℕ) (hw : w ∈ T) : a ≤ w.1 ∧ w.1 < a + l ∧ w.1 + w.2 = s := by
    obtain ⟨⟨hx, hy⟩, he⟩ := mem_sum.mp (hT hw)
    have hxQ := (E.mem_D.mp hx).1
    have hyQ := (E.mem_D.mp hy).1
    have hh := (hs w.1).mpr ⟨hxQ, by omega, by omega⟩
    exact ⟨hh.1, hh.2, he⟩
  refine le_trans (Nat.cast_le.mpr ?_) (window_bound E.q a l b.1 E.q_pos)
  apply card_le_card_of_injOn (fun w ↦ w.1 - a)
  · intro w hw
    obtain ⟨hw, he⟩ := mem_filter.mp hw
    obtain ⟨h1, h2, _⟩ := hb w hw
    change w.1 - a ∈ window E.q a l b.1
    exact mem_window.mpr ⟨by omega, by rw [Nat.add_sub_of_le h1]; exact congrArg Prod.fst he⟩
  · intro v hv w hw he
    have hv' := hb v (mem_filter.mp hv).1
    have hw' := hb w (mem_filter.mp hw).1
    change v.1 - a = w.1 - a at he
    exact Prod.ext (by omega) (by omega)

end Encoding

end Erdos66.Digit
end
end F99
section F100


/-!
Section 4.2. At target n modulo Q, the first summand lies in [0,n] or
[n+1,Q) according as the ordinary sum is n or n+Q. Their lengths add to
Q. Each division by q loses or gains at most one copy.
-/

section

namespace Erdos66.Digit.Encoding

open Cut Remote Finset

variable {m : Fin 16 → ℕ} {p Q n : ℕ} [Fact p.Prime] (E : Encoding m p)

theorem outer_split (hn : n < Q) :
    E.outer_pairs Q n = sumPairs (E.D Q) (E.D Q) n ∪ sumPairs (E.D Q) (E.D Q) (n + Q) := by
  ext w
  rw [mem_outer_pairs, mem_union, mem_sum, mem_sum, ← and_or_left]
  apply and_congr_right
  intro h
  have hx := (E.mem_D.mp h.1).1
  have hy := (E.mem_D.mp h.2).1
  rw [mod_eq_two (by omega) hn, or_comm]

theorem outer_split_card (hn : n < Q) :
    (E.outer_pairs Q n).card =
      (sumPairs (E.D Q) (E.D Q) n).card + (sumPairs (E.D Q) (E.D Q) (n + Q)).card := by
  rw [E.outer_split hn, card_union_of_disjoint]
  rw [disjoint_left]
  intro w hx hy
  have hi := (mem_sum.mp hx).2
  have hj := (mem_sum.mp hy).2
  omega

theorem lengths (hn : n < Q) (q : ℕ) :
    ((n + 1 : ℕ) : ℝ) / q + ((Q - (n + 1) : ℕ) : ℝ) / q = (Q : ℝ) / q := by
  rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le hn]

theorem outer_lower {L : ℝ} (hn : n < Q) (h0 : 0 ≤ L)
    (h : ∀ v < E.q, L ≤ ((E.outer_pairs E.q v).card : ℝ)) :
    ((Q : ℝ) / E.q - 2) * L ≤ ((E.outer_pairs Q n).card : ℝ) := by
  have h1 := E.segment_lower (left_segment hn) h0 (h _ (Nat.mod_lt _ E.q_pos))
  have h2 := E.segment_lower (right_segment hn) h0 (h _ (Nat.mod_lt _ E.q_pos))
  rw [E.outer_split_card hn, Nat.cast_add]
  refine le_trans (le_of_eq ?_) (add_le_add h1 h2)
  rw [← add_mul, ← lengths hn E.q]
  ring

theorem outer_bad (hn : n < Q) (T : Finset (ℕ × ℕ)) (hT : T ⊆ E.outer_pairs Q n)
    (bad : ℕ → Finset (ℕ × ℕ))
    (hm : ∀ x ∈ T, (x.1 % E.q, x.2 % E.q) ∈ bad ((x.1 + x.2) % E.q))
    {U : ℝ} (_h0 : 0 ≤ U) (h : ∀ v < E.q, ((bad v).card : ℝ) ≤ U) :
    (T.card : ℝ) ≤ ((Q : ℝ) / E.q + 2) * U := by
  let X := fun s ↦ T ∩ sumPairs (E.D Q) (E.D Q) s
  have hx (s a l : ℕ) (hs : Segment Q s a l) :
      ((X s).card : ℝ) ≤ ((l : ℝ) / E.q + 1) * U := by
    apply E.segment_upper hs (X s) (bad (s % E.q)) inter_subset_right _ (h _ (Nat.mod_lt _ E.q_pos))
    intro w hw
    obtain ⟨hwT, hwS⟩ := mem_inter.mp hw
    rw [← (mem_sum.mp hwS).2]
    exact hm w hwT
  have he : T ⊆ X n ∪ X (n + Q) := by
    intro w hw
    have hh := hT hw
    rw [E.outer_split hn, mem_union] at hh
    exact mem_union.mpr (hh.imp (fun ha ↦ mem_inter.mpr ⟨hw, ha⟩)
      (fun hb ↦ mem_inter.mpr ⟨hw, hb⟩))
  refine le_trans (Nat.cast_le.mpr ((card_le_card he).trans (card_union_le _ _))) ?_
  rw [Nat.cast_add]
  refine (add_le_add (hx _ _ _ (left_segment hn)) (hx _ _ _ (right_segment hn))).trans (le_of_eq ?_)
  rw [← add_mul, ← lengths hn E.q]
  ring

theorem outer_upper {U : ℝ} (hn : n < Q) (h0 : 0 ≤ U)
    (h : ∀ v < E.q, ((E.outer_pairs E.q v).card : ℝ) ≤ U) :
    ((E.outer_pairs Q n).card : ℝ) ≤ ((Q : ℝ) / E.q + 2) * U := by
  apply E.outer_bad hn _ (Subset.refl _) (E.outer_pairs E.q) _ h0 h
  intro w hw
  have hmem := (mem_outer_pairs.mp hw).1
  exact E.reduce_sum (Q := Q) (s := w.1 + w.2) (mem_sum.mpr ⟨hmem, rfl⟩)

end Erdos66.Digit.Encoding
end
end F100
section F101


/-!
Section 4.2. Explicit margins. Bernoulli's inequality and
(1−θ)(1+θ) ≤ 1 suffice for both ratios, including the coefficient 110.
-/

section

namespace Erdos66.Digit.Cut

structure Margin (θ : ℝ) : Prop where
  pos : 0 < θ
  small : θ ≤ 1 / 2000

private theorem shuffle (a b c r i f : ℝ) :
    a * (b * c) * (r * (i * f)) = a * r * (b * i * (c * f)) := by ring

namespace Margin

variable {θ : ℝ} (h : Margin θ)

include h

theorem le_one : θ ≤ 1 := by linarith [h.small]

theorem lower_power (n : ℕ) : 1 - (n : ℝ) * θ ≤ (1 - θ) ^ n := by
  have hh := one_add_mul_le_pow (by linarith [h.small] : -2 ≤ -θ) n
  simpa only [mul_neg, sub_eq_add_neg] using hh

theorem reciprocal_power (n : ℕ) : (1 - (n : ℝ) * θ) * (1 + θ) ^ n ≤ 1 := by
  have h0 : 0 ≤ 1 + θ := by linarith [h.pos]
  have h1 : 0 ≤ 1 - θ := sub_nonneg.mpr h.le_one
  calc
    _ ≤ (1 - θ) ^ n * (1 + θ) ^ n :=
      mul_le_mul_of_nonneg_right (h.lower_power n) (pow_nonneg h0 _)
    _ = ((1 - θ) * (1 + θ)) ^ n := (mul_pow _ _ _).symm
    _ ≤ 1 := pow_le_one₀ (mul_nonneg h1 h0) (by nlinarith [sq_nonneg θ])

theorem power34 : (1 + θ) ^ 34 ≤ 4 := by
  have h0 : 0 ≤ 1 + θ := by linarith [h.pos]
  have hh := h.reciprocal_power 34
  norm_num only [Nat.cast_ofNat] at hh
  calc
    _ ≤ (4 * (1 - 34 * θ)) * (1 + θ) ^ 34 :=
      le_mul_of_one_le_left (pow_nonneg h0 _) (by linarith [h.small])
    _ ≤ 4 := by rw [mul_assoc]; exact mul_le_of_le_one_right (by norm_num) hh

theorem low_ratio :
    (1 - 85 * θ) * (1 + θ) ^ 34 ≤ (1 - 2 * θ) * (1 - θ) ^ 49 := by
  have h0 : 0 ≤ 1 + θ := by linarith [h.pos]
  have hh := h.reciprocal_power 34
  have hl := h.lower_power 49
  norm_num only [Nat.cast_ofNat] at hh hl
  calc
    _ ≤ ((1 - 51 * θ) * (1 - 34 * θ)) * (1 + θ) ^ 34 :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg θ]) (pow_nonneg h0 _)
    _ ≤ 1 - 51 * θ := by
      rw [mul_assoc]
      exact mul_le_of_le_one_right (by linarith [h.small]) hh
    _ ≤ (1 - 2 * θ) * (1 - 49 * θ) := by nlinarith [sq_nonneg θ]
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by linarith [h.small])

theorem high_ratio :
    (1 + 2 * θ) * (1 + θ) ^ 49 ≤ (1 + 110 * θ) * (1 - θ) ^ 2 := by
  have h0 : 0 ≤ 1 + θ := by linarith [h.pos]
  have hc : 0 ≤ 1 + 110 * θ := by linarith [h.pos]
  have hh := h.reciprocal_power 49
  norm_num only [Nat.cast_ofNat] at hh
  have haux : 1 + 2 * θ ≤ (1 + 110 * θ) * (1 - 51 * θ) := by
    nlinarith [h.pos, mul_nonneg h.pos.le (sub_nonneg.mpr h.small)]
  have hstep : 1 - 51 * θ ≤ (1 - θ) ^ 2 * (1 - 49 * θ) := by
    calc
      _ ≤ (1 - 2 * θ) * (1 - 49 * θ) := by nlinarith [sq_nonneg θ]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg θ]) (by linarith [h.small])
  calc
    _ ≤ ((1 + 110 * θ) * ((1 - θ) ^ 2 * (1 - 49 * θ))) * (1 + θ) ^ 49 :=
      mul_le_mul_of_nonneg_right (haux.trans (mul_le_mul_of_nonneg_left hstep hc)) (pow_nonneg h0 _)
    _ ≤ _ := by
      rw [← mul_assoc (1 + 110 * θ), mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg hc (sq_nonneg _)) hh

theorem high_ratio_two : (1 + 2 * θ) * (1 + θ) ^ 49 ≤ 2 * (1 - θ) ^ 2 :=
  h.high_ratio.trans (mul_le_mul_of_nonneg_right (by linarith [h.small]) (sq_nonneg _))

theorem scaled_low {r I f : ℝ} (hr : 1 ≤ θ * r) (hr0 : 0 ≤ r) (hI : 0 ≤ I)
    (hf : 1 ≤ θ * f) (hf0 : 0 ≤ f) :
    (1 - 2 * θ) * (1 - θ) ^ 49 * (r * (I * f ^ 33)) ≤
      (r - 2) * ((1 - θ) ^ 16 * I * (f - 1) ^ 33) := by
  have h1 : 0 ≤ 1 - θ := sub_nonneg.mpr h.le_one
  have h2 : 0 ≤ 1 - 2 * θ := by linarith [h.small]
  have hfr : (1 - θ) * f ≤ f - 1 := by nlinarith
  have hrr : (1 - 2 * θ) * r ≤ r - 2 := by nlinarith
  calc
    _ = ((1 - 2 * θ) * r) * ((1 - θ) ^ 16 * I * ((1 - θ) * f) ^ 33) := by
      rw [show 49 = 16 + 33 by decide, pow_add, mul_pow]
      exact shuffle _ _ _ _ _ _
    _ ≤ _ := mul_le_mul hrr
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg h1 hf0) hfr _)
        (mul_nonneg (pow_nonneg h1 _) hI))
      (by positivity) ((mul_nonneg h2 hr0).trans hrr)

theorem scaled_high {r I f : ℝ} (hr : 1 ≤ θ * r) (hr0 : 0 ≤ r) (hI : 0 ≤ I)
    (hf : 1 ≤ θ * f) (hf0 : 0 ≤ f) :
    (r + 2) * ((1 + θ) ^ 16 * I * (f + 1) ^ 33) ≤
      (1 + 2 * θ) * (1 + θ) ^ 49 * (r * (I * f ^ 33)) := by
  have h1 := h.pos
  have hfr : f + 1 ≤ (1 + θ) * f := by nlinarith
  have hrr : r + 2 ≤ (1 + 2 * θ) * r := by nlinarith
  calc
    _ ≤ ((1 + 2 * θ) * r) * ((1 + θ) ^ 16 * I * ((1 + θ) * f) ^ 33) :=
      mul_le_mul hrr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hfr _)
        (by positivity)) (by positivity) (by positivity)
    _ = _ := by
      rw [show 49 = 16 + 33 by decide, pow_add, mul_pow]
      exact (shuffle _ _ _ _ _ _).symm

end Margin

end Erdos66.Digit.Cut
end
end F101
section F102


/-!
Section 4.2. The actual density parameter is the square of the truncated
support size divided by Q. Keep the full scale factor r I f^33 throughout.
-/

section

namespace Erdos66.Digit.Cut

open Finset

variable {θ r b y d₀ d Q μ : ℝ}

theorem support_product {m : Fin 16 → ℕ} {p : ℕ}
    (hm : ∀ i, 2 ≤ m i) (hp : ∀ i, (m i : ℝ) - 2 ≤ θ * p) :
    (p : ℝ) ^ 16 ≤ ((∏ i, (p + m i - 2) : ℕ) : ℝ) ∧
      ((∏ i, (p + m i - 2) : ℕ) : ℝ) ≤ (1 + θ) ^ 16 * (p : ℝ) ^ 16 := by
  have hc (i : Fin 16) : ((p + m i - 2 : ℕ) : ℝ) ≤ (1 + θ) * p := by
    rw [Nat.cast_sub (by have := hm i; omega), Nat.cast_add, Nat.cast_ofNat]
    linarith [hp i]
  rw [Nat.cast_prod]
  constructor
  · calc
      _ = ∏ _ : Fin 16, (p : ℝ) := by rw [prod_const, card_univ, Fintype.card_fin]
      _ ≤ _ := Finset.prod_le_prod (fun _ _ ↦ Nat.cast_nonneg _) (fun i _ ↦
        Nat.cast_le.mpr (by have := hm i; omega))
  · calc
      _ ≤ ∏ _ : Fin 16, ((1 + θ) * p) := Finset.prod_le_prod (fun _ _ ↦ Nat.cast_nonneg _)
        (fun i _ ↦ hc i)
      _ = _ := by rw [prod_const, card_univ, Fintype.card_fin, mul_pow]

structure Normalized (θ r b μ : ℝ) : Prop where
  margin : Margin θ
  r0 : 0 ≤ r
  size : 1 ≤ θ * r
  b1 : 1 ≤ b
  lower : (1 - θ) ^ 2 * (r * b) ≤ μ
  upper : μ ≤ (1 + θ) ^ 34 * (r * b)

private theorem low_square (a r b y : ℝ) :
    (a * r * (b * y)) ^ 2 = a ^ 2 * (r * b) * (r * b * y ^ 2) := by ring

private theorem high_square (a r b y : ℝ) :
    (a * r * (a ^ 16 * (b * y))) ^ 2 = a ^ 34 * (r * b) * (r * b * y ^ 2) := by ring

theorem normalized (hθ : Margin θ) (hr : 0 ≤ r) (hs : 1 ≤ θ * r)
    (hb : 1 ≤ b) (hy : 0 ≤ y) (hQ : 0 < Q) (hscale : Q = r * b * y ^ 2)
    (h₀ : b * y ≤ d₀) (h₁ : d₀ ≤ (1 + θ) ^ 16 * (b * y))
    (hlo : (r - 1) * d₀ ≤ d) (hhi : d ≤ (r + 1) * d₀) :
    Normalized θ r b (d ^ 2 / Q) := by
  have hp := hθ.pos
  have hb0 := zero_le_one.trans hb
  have hd₀ := (mul_nonneg hb0 hy).trans h₀
  have hr' : (1 - θ) * r ≤ r - 1 := by nlinarith only [hs]
  have hr0 := mul_nonneg (sub_nonneg.mpr hθ.le_one) hr
  have hl := (mul_le_mul hr' h₀ (mul_nonneg hb0 hy) (hr0.trans hr')).trans hlo
  have h := mul_nonneg hr0 (mul_nonneg hb0 hy)
  refine ⟨hθ, hr, hs, hb, ?_, ?_⟩
  · rw [le_div_iff₀ hQ, hscale, ← low_square]
    exact pow_le_pow_left₀ h hl _
  · rw [div_le_iff₀ hQ, hscale, ← high_square]
    exact pow_le_pow_left₀ (h.trans hl) (hhi.trans
      (mul_le_mul (by nlinarith only [hs]) h₁ hd₀ (by positivity))) _

namespace Normalized

variable (h : Normalized θ r b μ)

include h

theorem base_nonneg : 0 ≤ r * b := mul_nonneg h.r0 (zero_le_one.trans h.b1)

theorem lo : 1 ≤ μ := by
  have hr4 : 4 ≤ r := by nlinarith only [h.margin.small, h.r0, h.size]
  have hs : 1 / 4 ≤ (1 - θ) ^ 2 := by nlinarith only [h.margin.small]
  calc
    _ = (1 / 4 : ℝ) * (4 * 1) := by norm_num
    _ ≤ (1 - θ) ^ 2 * (r * b) := mul_le_mul hs
      (mul_le_mul hr4 h.b1 zero_le_one h.r0) (by norm_num) (sq_nonneg _)
    _ ≤ μ := h.lower

theorem hi {K : ℝ} (hrK : r ≤ K) : μ ≤ 4 * K * b := by
  rw [mul_assoc]
  exact h.upper.trans (mul_le_mul h.margin.power34
    (mul_le_mul_of_nonneg_right hrK (zero_le_one.trans h.b1)) h.base_nonneg (by norm_num))

theorem scale_low :
    (1 - 85 * θ) * μ ≤ (1 - 2 * θ) * (1 - θ) ^ 49 * (r * b) := by
  have h0 : 0 ≤ 1 - 85 * θ := by linarith [h.margin.small]
  refine (mul_le_mul_of_nonneg_left h.upper h0).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.margin.low_ratio h.base_nonneg

theorem scale_high :
    (1 + 2 * θ) * (1 + θ) ^ 49 * (r * b) ≤ (1 + 110 * θ) * μ := by
  have h0 : 0 ≤ 1 + 110 * θ := by linarith [h.margin.pos]
  refine (mul_le_mul_of_nonneg_right h.margin.high_ratio h.base_nonneg).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h.lower h0

end Normalized

end Erdos66.Digit.Cut
end
end F102
section F103


/-! Section 4.2. Normalize the inner estimates and absorb upper and lower errors. -/

section

namespace Erdos66.Digit

open Finset Cut

namespace Cut.Normalized

variable {θ r I f μ δ R : ℝ}

theorem flat (h : Normalized θ r (I * f ^ 33) μ)
    (hθ : θ = δ / 1000) (hI : 0 ≤ I) (hf0 : 0 ≤ f) (hf : 1 ≤ θ * f)
    (hlo : (r - 2) * ((1 - θ) ^ 16 * I * (f - 1) ^ 33) ≤ R)
    (hhi : R ≤ (r + 2) * ((1 + θ) ^ 16 * I * (f + 1) ^ 33)) :
    |R - μ| ≤ δ * μ := by
  have hl := h.scale_low.trans ((h.margin.scaled_low h.size h.r0 hI hf hf0).trans hlo)
  have hu := hhi.trans ((h.margin.scaled_high h.size h.r0 hI hf hf0).trans h.scale_high)
  have hm := mul_nonneg h.margin.pos.le (zero_le_one.trans h.lo)
  have hd : δ = 1000 * θ := by linarith only [hθ]
  rw [hd, abs_le]
  constructor <;> nlinarith only [hl, hu, hm]

theorem bad (h : Normalized θ r (I * f ^ 33) μ)
    (hθ : θ = δ / 1000) (hI : 0 ≤ I) (hf0 : 0 ≤ f) (hf : 1 ≤ θ * f)
    (hhi : R ≤ (r + 2) * (16 * θ * ((1 + θ) ^ 16 * I * (f + 1) ^ 33))) :
    R ≤ δ * μ := by
  have hμ := zero_le_one.trans h.lo
  have hm : 0 ≤ 16 * θ := mul_nonneg (by norm_num) h.margin.pos.le
  have hu := (h.margin.scaled_high h.size h.r0 hI hf hf0).trans h.scale_high
  have hh : (1 + 110 * θ) * μ ≤ 2 * μ :=
    mul_le_mul_of_nonneg_right (by linarith [h.margin.small]) hμ
  rw [mul_left_comm] at hhi
  refine (hhi.trans (mul_le_mul_of_nonneg_left (hu.trans hh) hm)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [hθ, h.margin.pos]) hμ

end Cut.Normalized

namespace Encoding

variable {m : Fin 16 → ℕ} {p Q B K : ℕ} [Fact p.Prime] (E : Encoding m p)
    {θ : ℝ}

theorem norm_scale (hθ : Margin θ) (hm : ∀ i, 2 ≤ m i)
    (hp : ∀ i, (m i : ℝ) - 2 ≤ θ * p) (hB : 1 ≤ θ * B) (hQ : B * E.q ≤ Q)
    (hcard : (E.D E.q).card = I m * E.f ^ 33 * ∏ i, (p + m i - 2))
    (hq : E.q = I m * E.f ^ 33 * p ^ 32) :
    Normalized θ ((Q : ℝ) / E.q) ((I m : ℝ) * (E.f : ℝ) ^ 33)
      (((E.D Q).card : ℝ) ^ 2 / Q) := by
  have hq0 : 0 < (E.q : ℝ) := Nat.cast_pos.mpr E.q_pos
  have hB0 : 0 < B := Nat.pos_of_ne_zero (by
    intro h
    rw [h, Nat.cast_zero, mul_zero] at hB
    exact not_le.mpr zero_lt_one hB)
  have hQ0 : 0 < (Q : ℝ) := Nat.cast_pos.mpr ((Nat.mul_pos hB0 E.q_pos).trans_le hQ)
  have hr : (B : ℝ) ≤ (Q : ℝ) / E.q := (le_div_iff₀ hq0).mpr (by exact_mod_cast hQ)
  have hb : 1 ≤ (I m : ℝ) * (E.f : ℝ) ^ 33 := by
    exact_mod_cast (show 1 ≤ I m * E.f ^ 33 from Nat.mul_pos E.I_pos (pow_pos E.f_pos _))
  obtain ⟨hl, hu⟩ := support_product hm hp
  obtain ⟨hlo, hhi⟩ := E.outer_card Q
  apply normalized (y := (p : ℝ) ^ 16) hθ (div_nonneg hQ0.le hq0.le)
    (hB.trans (mul_le_mul_of_nonneg_left hr hθ.pos.le)) hb (pow_nonneg (Nat.cast_nonneg p) _) hQ0 _ _ _ hlo hhi
  · have he : (E.q : ℝ) = (I m : ℝ) * (E.f : ℝ) ^ 33 * ((p : ℝ) ^ 16) ^ 2 := by
      rw [hq, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ← pow_mul]
    rw [mul_assoc, ← he, div_mul_cancel₀ _ hq0.ne']
  · rw [hcard, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left hl (zero_le_one.trans hb)
  · rw [hcard, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, mul_left_comm ((1 + θ) ^ 16)]
    exact mul_le_mul_of_nonneg_left hu (zero_le_one.trans hb)

theorem scale_upper (hK : Q ≤ K * E.q) :
    (Q : ℝ) / E.q ≤ K := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr E.q_pos : 0 < (E.q : ℝ))]
  exact_mod_cast hK

end Encoding

end Erdos66.Digit
end
end F103
section F104


/-!
Section 4.2. The outer radix estimates for arbitrary truncation and any
subfamily supported on the exceptional inner pairs.
-/

section

namespace Erdos66.Digit.Encoding

open Finset Cut

variable {m : Fin 16 → ℕ} {p : ℕ} [Fact p.Prime]

structure OuterEstimates (E : Encoding m p) (Q K : ℕ) (θ δ : ℝ) : Prop where
  lo : 1 ≤ ((E.D Q).card : ℝ) ^ 2 / Q
  hi : ((E.D Q).card : ℝ) ^ 2 / Q ≤ 4 * K * (I m : ℝ) * (E.f : ℝ) ^ 33
  flat : ∀ n < Q, |((E.outer_pairs Q n).card : ℝ) - ((E.D Q).card : ℝ) ^ 2 / Q| ≤
    δ * (((E.D Q).card : ℝ) ^ 2 / Q)
  bad : ∀ n < Q, ∀ T : Finset (ℕ × ℕ), T ⊆ E.outer_pairs Q n →
    ∀ bad : ℕ → Finset (ℕ × ℕ),
      (∀ x ∈ T, (x.1 % E.q, x.2 % E.q) ∈ bad ((x.1 + x.2) % E.q)) →
      (∀ v < E.q, ((bad v).card : ℝ) ≤
        16 * θ * ((1 + θ) ^ 16 * (I m : ℝ) * ((E.f : ℝ) + 1) ^ 33)) →
      (T.card : ℝ) ≤ δ * (((E.D Q).card : ℝ) ^ 2 / Q)

theorem outer_estimates (E : Encoding m p) {δ θ : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hθ : θ = δ / 1000)
    (hm : ∀ i, 2 ≤ m i) (hf : 1 ≤ θ * E.f) (hp : ∀ i, (m i : ℝ) - 2 ≤ θ * p)
    {Q B K : ℕ} (hB : 1 ≤ θ * B) (hQ : B * E.q ≤ Q) (hK : Q ≤ K * E.q)
    (hcard : (E.D E.q).card = I m * E.f ^ 33 * ∏ i, (p + m i - 2))
    (hq : E.q = I m * E.f ^ 33 * p ^ 32)
    (hL : ∀ v < E.q, (1 - θ) ^ 16 * (I m : ℝ) * ((E.f : ℝ) - 1) ^ 33 ≤
      ((E.outer_pairs E.q v).card : ℝ))
    (hU : ∀ v < E.q, ((E.outer_pairs E.q v).card : ℝ) ≤
      (1 + θ) ^ 16 * (I m : ℝ) * ((E.f : ℝ) + 1) ^ 33) :
    E.OuterEstimates Q K θ δ := by
  have h : Margin θ := ⟨by linarith, by linarith⟩
  have hn := E.norm_scale h hm hp hB hQ hcard hq
  have h1 : 0 ≤ 1 - θ := sub_nonneg.mpr h.le_one
  have hf1 : 0 ≤ (E.f : ℝ) - 1 :=
    sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ E.f from E.f_pos))
  have hlo := mul_nonneg (mul_nonneg (pow_nonneg h1 16) (Nat.cast_nonneg (α := ℝ) (I m)))
    (pow_nonneg hf1 33)
  have hhi := (Nat.cast_nonneg _).trans (hU 0 E.q_pos)
  refine ⟨hn.lo, ?_, ?_, ?_⟩
  · rw [mul_assoc (4 * (K : ℝ))]
    exact hn.hi (E.scale_upper hK)
  · intro n hnt
    exact hn.flat hθ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hf
      (E.outer_lower hnt hlo hL) (E.outer_upper hnt hhi hU)
  · intro n hnt T hT bad hm' hU'
    exact hn.bad hθ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hf
      (E.outer_bad hnt T hT bad hm' ((Nat.cast_nonneg _).trans (hU' 0 E.q_pos)) hU')

end Erdos66.Digit.Encoding
end
end F104
section F105


/-! Repeated entries survive the reduction to the inner period. This
argument also includes appended hash labels and a partial final copy. -/

section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit.Encoding
open Plane Remote

variable {m : Fin 16 → ℕ} {p : ℕ} [Fact p.Prime] {Q K H B : ℕ}
    {E : Encoding m p} {θ δ : ℝ}

theorem estimates (E : Encoding m p) (hδ : 0 < δ) (hδ' : δ < 1/2)
    (hθ : θ = δ/1000) (hm : ∀ i, 2 ≤ m i) (hf : 1 ≤ θ * E.f)
    (hp : ∀ i, (m i : ℝ)-2 ≤ θ*p)
    (hB : 1 ≤ θ*B) (hQ : B*E.q ≤ Q) (hK : Q ≤ K*E.q)
    (hA : ∀ i, (E.A i).Good θ) (hsh : PrefixShift E.shifts) :
    E.OuterEstimates Q K θ δ := by
  have h₀ : 0 ≤ θ := by linarith
  have h₁ : θ ≤ 1 := by linarith
  exact E.outer_estimates hδ hδ' hθ hm hf hp hB hQ hK
    (E.inner_card hA hsh) E.q_eq
    (fun _ ht ↦ (E.inner_bounds hA hsh h₀ h₁ ht).1)
    (fun _ ht ↦ (E.inner_bounds hA hsh h₀ h₁ ht).2)

namespace Labeling

variable (Z : E.Labeling Q K H)

theorem mean_eq : (Z.tile.table Z.tile).mean = (#(E.D Q):ℝ)^2/Q := by rw [sq]; rfl

theorem cyclic_eq {n : ℕ} (hn : n < Q) :
    (Z.tile.table Z.tile).cyclic n false = #(E.outer_pairs Q n) := by
  rw [Block.cyclic_eq_card _ hn]
  rfl

theorem duplicate_bad {n : ℕ} {x : ℕ × ℕ} (hx : x ∈ Z.tile.duplicate n) :
    E.remPair x ∈ E.bad ((x.1+x.2)%E.q) := by
  obtain ⟨hx,y,hy,hne,hs,hl,hr⟩ := mem_filter.mp hx
  exact (show Z.Same y x from ⟨(mem_cyclicPairs.mp hy).1,(mem_cyclicPairs.mp hx).1,
    hs,hl,hr⟩).repeated hne

theorem repeated_bound (h : E.OuterEstimates Q K θ δ)
    (hA : ∀ i, (E.A i).Good θ) (hsh : PrefixShift E.shifts) (h₀ : 0 ≤ θ)
    {n : ℕ} (hn : n < Q) :
    ((Z.tile.table Z.tile).heavy n false : ℝ) ≤ δ * (Z.tile.table Z.tile).mean := by
  rw [Z.mean_eq]
  exact (Nat.cast_le.mpr (Z.tile.heavy_le_duplicate hn)).trans
    (h.bad n hn (Z.tile.duplicate n) (filter_subset _ _) E.bad
      (fun _ hx ↦ Z.duplicate_bad hx) (fun _ hv ↦ E.inner_bad hA hsh h₀ hv))

theorem good (h : E.OuterEstimates Q K θ δ) (hA : ∀ i, (E.A i).Good θ)
    (hsh : PrefixShift E.shifts) (h₀ : 0 ≤ θ)
    (hr : log #(Z.tile.table Z.tile).rows ≤ δ * log Q) :
    Z.tile.Good δ (4*K*(I m:ℝ)*(E.f:ℝ)^33) where
  lo := by rw [Z.mean_eq]; exact h.lo
  hi := by rw [Z.mean_eq]; exact h.hi
  det := Z.deterministic
  edge n _ := Z.edge hA hsh n
  flat n hn := by rw [Z.mean_eq,Z.cyclic_eq hn]; exact h.flat n hn
  repeats _ hn := Z.repeated_bound h hA hsh h₀ hn
  records := hr

def row (n : ℕ) := (Z.tile.table Z.tile).entry n false

theorem row_sum {n : ℕ} (hn : n < Q) :
    (∑ e, ∑ u, ∑ v, Z.row n e u v) = #(E.outer_pairs Q n) := by
  rw [← Z.cyclic_eq hn]
  exact sum_congr rfl fun e _ ↦ (Z.tile.table Z.tile).sum_entries n false e

def maxRows (m : Fin 16 → ℕ) (f K : ℕ) := 8*K*I m*f^33

theorem row_total (h : E.OuterEstimates Q K θ δ) (hδ : δ < 1/2)
    {n : ℕ} (hn : n < Q) :
    (∑ e, ∑ u, ∑ v, Z.row n e u v) ≤ maxRows m E.f K := by
  rw [Z.row_sum hn]
  have h₁ := (abs_le.mp (h.flat n hn)).2
  have h₂ := mul_le_mul_of_nonneg_right (show δ ≤ 1 by linarith) (zero_le_one.trans h.lo)
  apply Nat.cast_le (α := ℝ) |>.mp
  unfold maxRows
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  linarith [h.hi]

end Labeling
end Erdos66.Digit.Encoding
end
end
end F105
section F106


/-! A dictionary for each coordinate and one list of the nonzero entries.
The labels need no global inverse. An entry uses only local witnesses for
the preimages of its two labels. -/

section
open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Remote.Records

theorem slots {X Y : Type*} {S : Finset X} {L : ℕ} (hs : S.card ≤ L)
    (g : Y → X) (hg : ∀ x ∈ S, ∃ y, g y = x) :
    ∃ f : Fin L → Option Y, ∀ x, x ∈ S ↔ ∃ i y, f i = some y ∧ g y = x := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card S ≤ Fintype.card (Fin L) by simpa)
  choose b hb using (fun x : S ↦ hg x x.property)
  let f := Function.extend e (fun x ↦ some (b x)) (fun _ ↦ none)
  have he (x : S) : f (e x) = some (b x) := e.injective.extend_apply _ _ _
  refine ⟨f,fun x ↦ ⟨?_,?_⟩⟩
  · intro hx
    let z : S := ⟨x,hx⟩
    exact ⟨e z,b z,he z,hb z⟩
  · rintro ⟨i,y,hy,rfl⟩
    by_cases hi : ∃ z, e z = i
    · obtain ⟨z,rfl⟩ := hi
      rw [he] at hy
      rw [← Option.some.inj hy,hb]
      exact z.property
    · have h0 : f i = none := Function.extend_apply' _ _ _ hi
      simp [h0] at hy

theorem dictionary {X : Type*} {U A : Finset X} {K : ℕ}
    (ha : 0 < A.card) (hu : U ⊆ A) (hk : U.card ≤ K) :
    ∃ d : Fin K → A, ∀ x ∈ U, ∃ i, (d i).val = x := by
  obtain ⟨a,ha⟩ := card_pos.mp ha
  obtain ⟨f,hf⟩ := slots hk (fun y : A ↦ y.val) (fun x hx ↦ ⟨⟨x,hu hx⟩,rfl⟩)
  refine ⟨fun i ↦ (f i).getD ⟨a,ha⟩,?_⟩
  intro x hx
  obtain ⟨i,y,he,rfl⟩ := (hf x).mp hx
  exact ⟨i,by simp [he]⟩

abbrev Dict (K : Fin 16 → ℕ) (A : Fin 16 → Finset (ℕ × ℕ)) :=
  ∀ i, Fin (K i) → A i

abbrev Packet (K : Fin 16 → ℕ) (G : ℕ) (J : Type) :=
  Bool × J × J × (∀ i, Fin (K i)) × Fin (G+1)

abbrev Table (Q : ℕ) := Bool → Fin Q → Fin Q → ℕ

abbrev Data (Q : ℕ) := Bool × Fin Q × Fin Q × ℕ

abbrev Book (K : Fin 16 → ℕ) (A : Fin 16 → Finset (ℕ × ℕ)) (L G : ℕ) (J : Type) :=
  Dict K A × (Fin L → Option (Packet K G J))

variable {J : Type} {Q L G : ℕ} {K : Fin 16 → ℕ} {A : Fin 16 → Finset (ℕ × ℕ)}

def entries (r : Table Q) : Finset (Data Q) :=
  ((univ : Finset (Bool × Fin Q × Fin Q)).filter
    (fun x ↦ 0 < r x.1 x.2.1 x.2.2)).image
      (fun x ↦ (x.1,x.2.1,x.2.2,r x.1 x.2.1 x.2.2))

theorem mem_entries {r : Table Q} {e : Bool} {x y : Fin Q} {n : ℕ} :
    (e,x,y,n) ∈ entries r ↔ 0 < n ∧ r e x y = n := by
  constructor
  · intro h
    obtain ⟨⟨e',x',y'⟩,ha,he⟩ := mem_image.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    exact ⟨(mem_filter.mp ha).2,rfl⟩
  · rintro ⟨h,rfl⟩
    exact mem_image.mpr ⟨(e,x,y),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem entries_card (r : Table Q) :
    (entries r).card ≤ ∑ e, ∑ x, ∑ y, r e x y := by
  refine card_image_le.trans ?_
  rw [card_eq_sum_ones,sum_filter]
  have h : (∑ i : Bool × Fin Q × Fin Q, r i.1 i.2.1 i.2.2) = ∑ e, ∑ x, ∑ y, r e x y := by
    simp only [Fintype.sum_prod_type]
  refine le_trans ?_ h.le
  exact sum_le_sum fun _ _ ↦ by split_ifs <;> omega

def unpack (encode : J → (Fin 16 → ℕ) → Fin Q) (d : Dict K A) (z : Packet K G J) :
    Data Q :=
  let u := fun i ↦ (d i (z.2.2.2.1 i)).val
  (z.1,encode z.2.1 (fun i ↦ (u i).1),encode z.2.2.1 (fun i ↦ (u i).2),z.2.2.2.2.val)

def realizes (encode : J → (Fin 16 → ℕ) → Fin Q) (b : Book K A L G J) (r : Table Q) :=
  ∀ a, a ∈ entries r ↔ ∃ i z, b.2 i = some z ∧ unpack encode b.1 z = a

theorem unique {encode : J → (Fin 16 → ℕ) → Fin Q} {b : Book K A L G J} {r r' : Table Q}
    (h : realizes encode b r) (h' : realizes encode b r') : r = r' := by
  funext e x y
  have he (n : ℕ) := (h (e,x,y,n)).trans (h' (e,x,y,n)).symm
  simp only [mem_entries] at he
  by_cases hr : 0 < r e x y
  · exact ((he _).mp ⟨hr,rfl⟩).2.symm
  by_cases hr' : 0 < r' e x y
  · exact ((he _).mpr ⟨hr',rfl⟩).2
  omega

theorem book_exists {U : Fin 16 → Finset (ℕ × ℕ)} {r : Table Q}
    (encode : J → (Fin 16 → ℕ) → Fin Q)
    (ha : ∀ i, 0 < (A i).card) (hu : ∀ i, U i ⊆ A i ∧ (U i).card ≤ K i)
    (hl : (∑ e, ∑ x, ∑ y, r e x y) ≤ L) (hg : ∀ e x y, r e x y ≤ G)
    (hw : ∀ e x y, 0 < r e x y → ∃ a b : J, ∃ u v : Fin 16 → ℕ,
      encode a u = x ∧ encode b v = y ∧ ∀ i, (u i,v i) ∈ U i) :
    ∃ b : Book K A L G J, realizes encode b r := by
  choose d hd using fun i ↦ dictionary (ha i) (hu i).1 (hu i).2
  have h : ∀ z ∈ entries r, ∃ v : Packet K G J, unpack encode d v = z := by
    rintro ⟨e,x,y,n⟩ hz
    obtain ⟨hn,rfl⟩ := mem_entries.mp hz
    obtain ⟨a,b,u,v,hx,hy,huv⟩ := hw e x y hn
    choose t ht using fun i ↦ hd i _ (huv i)
    refine ⟨(e,a,b,t,⟨r e x y,Nat.lt_succ_of_le (hg e x y)⟩),?_⟩
    simp [unpack,ht,hx,hy]
  obtain ⟨f,hf⟩ := slots ((entries_card r).trans hl) (unpack encode d) h
  exact ⟨(d,f),hf⟩

end Erdos66.Remote.Records
end
end
end F106
section F107


/-! Record count in §4.3. A coordinate stores each active pair of planar
labels only once, however many completed digit pairs use it. -/

section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote
namespace Records

variable {J : Type} [Fintype J] {Q L G : ℕ} {K : Fin 16 → ℕ} {A : Fin 16 → Finset (ℕ × ℕ)}

theorem book_card (K : Fin 16 → ℕ) (A : Fin 16 → Finset (ℕ × ℕ)) (L G : ℕ) (J : Type)
    [Fintype J] :
    Fintype.card (Book K A L G J) = (∏ i, (A i).card ^ K i) *
      (2*(Fintype.card J*(Fintype.card J*((∏ i, K i)*(G+1))))+1)^L := by
  unfold Book Dict Packet
  rw [Fintype.card_prod,Fintype.card_pi,Fintype.card_fun,Fintype.card_option]
  simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_pi,Fintype.card_bool,
    Fintype.card_fin,Fintype.card_coe]

theorem image_le {T : Finset ℕ} {r : ℕ → Table Q}
    {encode : J → (Fin 16 → ℕ) → Fin Q}
    (h : ∀ t ∈ T, ∃ b : Book K A L G J, realizes encode b (r t)) :
    (T.image r).card ≤ Fintype.card (Book K A L G J) := by
  have he : ∀ x : T.image r, ∃ b : Book K A L G J, realizes encode b x.val := by
    intro x
    obtain ⟨t,ht,ht'⟩ := mem_image.mp x.property
    rw [← ht']
    exact h t ht
  choose b hb using he
  have hi : Function.Injective b := by
    intro x y hxy
    have hx := hb x
    rw [hxy] at hx
    exact Subtype.ext (unique hx (hb y))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective b hi

def unitCost (K : Fin 16 → ℕ) (G : ℕ) : ℝ := 2*((↑(∏ i, K i) : ℝ)*(G+1)) + 1

def overhead (K : Fin 16 → ℕ) (L G : ℕ) := 1 + (L : ℝ)*(log (unitCost K G)+2)

theorem unit_one (K : Fin 16 → ℕ) (G : ℕ) : 1 ≤ unitCost K G :=
  le_add_of_nonneg_left (by positivity)

theorem overhead_one (K : Fin 16 → ℕ) (L G : ℕ) : 1 ≤ overhead K L G :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (log_nonneg (unit_one _ _)) (by norm_num)))

theorem packet_cost {N : ℕ} (hN : 0 < N) (K : Fin 16 → ℕ) (L G : ℕ) :
    log (↑((2*(N*(N*((∏ i, K i)*(G+1))))+1)^L : ℕ) : ℝ) ≤
      overhead K L G * (1+log N) := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast Nat.one_le_of_lt hN
  have hn' := zero_lt_one.trans_le hn
  have hu := zero_lt_one.trans_le (unit_one K G)
  have hp : (↑(2*(N*(N*((∏ i,K i)*(G+1))))+1 : ℕ) : ℝ) ≤ unitCost K G * (N:ℝ)^2 := by
    have h2 := one_le_pow₀ hn (n := 2)
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    unfold unitCost
    linarith only [h2]
  rw [Nat.cast_pow, log_pow]
  have hbase : (0 : ℝ) < ↑(2*(N*(N*((∏ i,K i)*(G+1))))+1 : ℕ) :=
    Nat.cast_pos.mpr (Nat.succ_pos _)
  refine (mul_le_mul_of_nonneg_left (log_le_log hbase hp) (Nat.cast_nonneg _)).trans ?_
  rw [log_mul hu.ne' (by positivity), log_pow,Nat.cast_ofNat, overhead]
  have h0 := log_nonneg hn
  have h1 := log_nonneg (unit_one K G)
  linarith only [h0,Nat.cast_nonneg (α := ℝ) L,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (mul_nonneg h0 h1)]

theorem book_cost [Nonempty J] (ha : ∀ i, 0 < (A i).card) (K : Fin 16 → ℕ) (L G : ℕ) :
    log (Fintype.card (Book K A L G J)) ≤
      (∑ i, (K i : ℝ)*log (A i).card) + overhead K L G * (1+log (Fintype.card J)) := by
  have hd : 0 < ∏ i, (A i).card ^ K i := prod_pos fun i _ ↦ pow_pos (ha i) _
  have hfirst : (0 : ℝ) < ↑(∏ i, (A i).card ^ K i) := Nat.cast_pos.mpr hd
  have hlast : (0 : ℝ) <
      ↑((2*(Fintype.card J*(Fintype.card J*((∏ i,K i)*(G+1))))+1)^L : ℕ) :=
    Nat.cast_pos.mpr (pow_pos (Nat.succ_pos _) L)
  rw [book_card,Nat.cast_mul,log_mul hfirst.ne' hlast.ne',Nat.cast_prod,
    log_prod (by intro i _; exact_mod_cast (pow_pos (ha i) (K i)).ne')]
  simp only [Nat.cast_pow,log_pow]
  refine add_le_add le_rfl ?_
  simpa only [Nat.cast_pow,log_pow] using packet_cost (Fintype.card_pos (α := J)) K L G

theorem log_mono_card {a b : ℕ} (h : a ≤ b) :
    log a ≤ log b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [Nat.cast_zero,log_zero]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [Nat.cast_zero,log_zero]
    exact log_nonneg (by exact_mod_cast Nat.one_le_of_lt hb)
  exact log_le_log (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr h)

end Records

theorem records_bound (K : Fin 16 → ℕ) (L G : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (J : Type) [Fintype J] [Nonempty J] (Q : ℕ)
      (A : Fin 16 → Finset (ℕ × ℕ)) (T : Finset ℕ)
      (row : ℕ → Bool → Fin Q → Fin Q → ℕ) (encode : J → (Fin 16 → ℕ) → Fin Q)
      (U : ℕ → Fin 16 → Finset (ℕ × ℕ)),
      (∀ i, 0 < (A i).card) →
      (∀ t ∈ T, ∀ i, U t i ⊆ A i ∧ (U t i).card ≤ K i) →
      (∀ t ∈ T, (∑ e, ∑ x, ∑ y, row t e x y) ≤ L) →
      (∀ t ∈ T, ∀ e x y, row t e x y ≤ G) →
      (∀ t ∈ T, ∀ e x y, 0 < row t e x y → ∃ a b : J, ∃ u v : Fin 16 → ℕ,
        encode a u = x ∧ encode b v = y ∧ ∀ i, (u i,v i) ∈ U t i) →
      log (T.image row).card ≤
        (∑ i, (K i : ℝ)*log (A i).card) + C*(1+log (Fintype.card J)) := by
  refine ⟨Records.overhead K L G,Records.overhead_one K L G,?_⟩
  intro J _ _ Q A T row encode U ha hu hl hg hw
  have hc := Records.image_le (T := T) (r := row) (encode := encode)
    (fun t ht ↦ Records.book_exists encode ha (hu t ht) (hl t ht) (hg t ht) (hw t ht))
  exact (Records.log_mono_card hc).trans (Records.book_cost ha K L G)

end Erdos66.Remote
end
end
end F107
section F108


/-! The record at a target only needs a dictionary of active letters
at each depth. Its size is bounded by the number of prefixes, even
when many different complete words use the same letter. -/

section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit.Encoding
open Plane Remote

variable {m : Fin 16 → ℕ} {p : ℕ} [Fact p.Prime] {Q K H : ℕ}
    {E : Encoding m p} {θ δ : ℝ}

def depth (m : Fin 16 → ℕ) (i : Fin 16) := ∏ j ∈ Iic i, 2*m j

def capacity (m : Fin 16 → ℕ) (i : Fin 16) := 2^34 * depth m i

def alphabet (E : Encoding m p) (i : Fin 16) := (E.A i).labels ×ˢ (E.A i).labels

theorem labels_pos (hA : ∀ i, (E.A i).Good θ) (hm : ∀ i, 2 ≤ m i) (i : Fin 16) :
    0 < #(E.A i).labels := by
  let u : Fin (m i) := ⟨0,E.pos i⟩
  have hc : 0 < #((E.A i).E u) := by
    rw [(hA i).card u, ZMod.card]
    have hp : 0 < p := Fact.out (p := Nat.Prime p) |>.pos
    have hh := hm i
    omega
  obtain ⟨x,hx⟩ := card_pos.mp hc
  exact card_pos.mpr ⟨_, Chart.mem_labels hx⟩

theorem alphabet_pos (hA : ∀ i, (E.A i).Good θ) (hm : ∀ i, 2 ≤ m i) (i : Fin 16) :
    0 < #(E.alphabet i) := by
  rw [alphabet,card_product]
  exact Nat.mul_pos (labels_pos hA hm i) (labels_pos hA hm i)

def unionAll {α : Type*} (A : Finset (ℕ × ℕ)) (F : α → Finset (ℕ × ℕ)) :=
  A.filter (fun c ↦ ∃ i, c ∈ F i)

theorem mem_unionAll {α : Type*} {A : Finset (ℕ × ℕ)} {F : α → Finset (ℕ × ℕ)}
    {x : ℕ × ℕ} : x ∈ unionAll A F ↔ x ∈ A ∧ ∃ i, x ∈ F i := mem_filter

theorem unionAll_size {α : Type*} [Fintype α] (F : α → Finset (ℕ × ℕ)) {k : ℕ}
    {A : Finset (ℕ × ℕ)} (hc : ∀ i, #(F i) ≤ k) :
    unionAll A F ⊆ A ∧ #(unionAll A F) ≤ Fintype.card α * k := by
  constructor
  · exact fun _ h ↦ (mem_unionAll.mp h).1
  · rw [← card_univ]
    refine le_trans (card_le_card ?_) (card_biUnion_le_card_mul univ F k (fun i _ ↦ hc i))
    intro c h
    obtain ⟨i,hi⟩ := (mem_unionAll.mp h).2
    exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩

def entries (E : Encoding m p) (Q n : ℕ) (i : Fin 16) (h : Bool × Bits) :=
  (E.branches ((n+Q*h.1.toNat)%E.q) h.2).image (fun w ↦ pairLetters E.A E.shifts w i)

def dictionary (E : Encoding m p) (Q n : ℕ) (i : Fin 16) :=
  unionAll (E.alphabet i) (E.entries Q n i)

theorem path_count (k : ℕ) : Fintype.card (Bool × (Fin k → Bool)) = 2^(k+1) := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,pow_succ']

theorem dictionary_size (hA : ∀ i, (E.A i).Good θ)
    (hf : PrefixShift E.shifts) (h₁ : θ ≤ 1) (Q n : ℕ) (i : Fin 16) :
    E.dictionary Q n i ⊆ E.alphabet i ∧ #(E.dictionary Q n i) ≤ capacity m i := by
  rw [capacity, ← path_count 33]
  refine unionAll_size (E.entries Q n i) ?_
  intro h
  exact pairLetters_card hA hf h₁ (Nat.mod_lt _ E.I_pos) _ i

theorem membership {x : ℕ × ℕ} (hx : E.atDigit Q x)
    {n : ℕ} {e : Bool} (he : x.1+x.2 = n+Q*e.toNat) (i : Fin 16) :
    (E.letters x.1 i,E.letters x.2 i) ∈ E.entries Q n i (e,E.bitPair x) := by
  have h := hx.branch
  rw [he] at h
  unfold entries
  exact mem_image.mpr ⟨E.readPair x,h,rfl⟩

theorem mem_dictionary {x : ℕ × ℕ} (hx : E.atDigit Q x)
    {n : ℕ} {e : Bool} (he : x.1+x.2 = n+Q*e.toNat) (i : Fin 16) :
    (E.letters x.1 i,E.letters x.2 i) ∈ E.dictionary Q n i := by
  unfold dictionary
  refine mem_unionAll.mpr ⟨?_, (e,E.bitPair x), membership hx he i⟩
  exact pairLetters_mem hx.branch i

namespace Labeling
variable (Z : E.Labeling Q K H)

theorem dictionary_sound (n : ℕ) (e : Bool) (u v : Fin Q)
    (hr : 0 < Z.row n e u v) :
    ∃ a b : Aux m E.f K H, ∃ w z : Fin 16 → ℕ,
      Z.encode a w = u ∧ Z.encode b z = v ∧ ∀ i, (w i,z i) ∈ E.dictionary Q n i := by
  obtain ⟨x,hx,hu,hv⟩ := Labeled.entry_pos.mp hr
  obtain ⟨hs,he⟩ := Block.mem_pairs.mp hx
  have hh : E.atDigit Q x := hs
  exact ⟨Z.aux x.1,Z.aux x.2,E.letters x.1,E.letters x.2,
    (Z.encode_eq hh.lo).trans hu,(Z.encode_eq hh.hi).trans hv,
    mem_dictionary hh (n := n) (e := e) he⟩

theorem rows_eq :
    (Z.tile.table Z.tile).rows = (range Q).image Z.row := by
  ext r
  simp only [Labeled.rows,mem_image]
  rfl

end Labeling

theorem record_control (m : Fin 16 → ℕ) (f K : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {p Q H : ℕ} [Fact p.Prime] {E : Encoding m p}
      (Z : E.Labeling Q K H) {θ δ : ℝ}, E.f = f →
      (∀ i, 2 ≤ m i) → (∀ i, (E.A i).Good θ) → PrefixShift E.shifts →
      θ ≤ 1 → δ < 1/2 → E.OuterEstimates Q K θ δ →
      log #(Z.tile.table Z.tile).rows ≤
        (∑ i, (capacity m i:ℝ)*log #(E.alphabet i)) +
          C*(1+log (Fintype.card (Aux m E.f K H))) := by
  obtain ⟨C,hC,hr⟩ := records_bound (capacity m) (Labeling.maxRows m f K) (2^16)
  refine ⟨C,hC,?_⟩
  intro p Q H hp E Z θ δ hf hm hA hsh h₁ hδ he
  let _ : Nonempty (Aux m E.f K H) := ⟨Z.aux 0⟩
  rw [Z.rows_eq]
  refine hr (Aux m E.f K H) Q E.alphabet (range Q) Z.row Z.encode (E.dictionary Q)
    (alphabet_pos hA hm) (fun n _ ↦ dictionary_size hA hsh h₁ Q n)
    ?_ (fun n _ ↦ Z.edge hA hsh n) (fun n _ ↦ Z.dictionary_sound n)
  intro n hn
  rw [← hf]
  exact Z.row_total he hδ (mem_range.mp hn)

end Erdos66.Digit.Encoding
end
end
end F108
section F109


/-! Dictionary labels contribute a prescribed small multiple of log Q.
Everything else in the record has bounded cost apart from the two
appended hash labels per realized entry. -/

section
open Finset Real Filter
open scoped Classical
noncomputable section

namespace Erdos66.Digit.Encoding
open Plane Remote

variable {m : Fin 16 → ℕ} {p : ℕ} [hp : Fact p.Prime] {Q K H f : ℕ}
    {E : Encoding m p} {θ δ C : ℝ}

theorem alphabet_sum (hA : ∀ i, (E.A i).Good θ) (hm : ∀ i, 2 ≤ m i) :
    (∑ i, (capacity m i:ℝ) * log #(E.alphabet i)) =
      2^35 * ∑ i, (depth m i:ℝ) * log #(E.A i).labels := by
  rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have h₀ : (#(E.A i).labels:ℝ) ≠ 0 := (Nat.cast_pos.mpr (labels_pos hA hm i)).ne'
  rw [capacity, Nat.cast_mul, alphabet, card_product, Nat.cast_mul, log_mul h₀ h₀]
  norm_num
  ring

theorem alphabet_bound (hA : ∀ i, (E.A i).Good θ) (hm : ∀ i, 2 ≤ m i)
    (hδ : 0 < δ) (hQ : p ≤ Q)
    (hs : (∑ i, (depth m i:ℝ) * log #(E.A i).labels) ≤ δ / 2^36 * log p) :
    (∑ i, (capacity m i:ℝ) * log #(E.alphabet i)) ≤ δ/2 * log Q := by
  rw [alphabet_sum hA hm]
  refine le_trans (mul_le_mul_of_nonneg_left hs (by positivity)) ?_
  have hl := log_le_log (Nat.cast_pos.mpr hp.out.pos) (Nat.cast_le.mpr hQ)
  linarith [mul_le_mul_of_nonneg_left hl hδ.le]

def fixed (m : Fin 16 → ℕ) (f K : ℕ) := I m * f^33 * K * 2

theorem aux_card (m : Fin 16 → ℕ) (f K H : ℕ) :
    Fintype.card (Aux m f K H) = fixed m f K * H := by
  simp only [Aux, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_bool, fixed, Nat.mul_assoc]

theorem aux_cost (hm : ∀ i, 2 ≤ m i) (hf : 0 < f) (hk : 0 < K)
    (hδ : 0 < δ) (hc : 1 ≤ C) :
    ∀ᶠ Q : ℕ in atTop,
    C*(1 + log (Fintype.card (Aux m f K (hashSize Q ^ 2)))) ≤ δ/2 * log Q := by
  have hc₀ := zero_lt_one.trans_le hc
  have hI : 0 < I m := Finset.prod_pos fun i _ ↦ lt_of_lt_of_le (by decide) (hm i)
  have hfix : 0 < fixed m f K :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hI (pow_pos hf 33)) hk) (by decide)
  have hh := eventually_hash_cost (show 0 < δ/(8*C) by positivity)
  have hg := log_nat_atTop.eventually_ge_atTop (C*(1+log (fixed m f K))/(δ/4))
  filter_upwards [hh,hg] with Q hQ hQ'
  have hterm : C*(1+log (fixed m f K)) ≤ log Q * (δ/4) :=
    (div_le_iff₀ (by positivity : 0 < δ/4)).mp hQ'
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hQ
  have hp' : (0:ℝ) < hashSize Q := Nat.cast_pos.mpr (hashSize_pos Q)
  rw [aux_card, Nat.cast_mul, Nat.cast_pow, log_mul
    (Nat.cast_pos.mpr hfix).ne' (by positivity), log_pow]
  norm_num
  linarith

end Erdos66.Digit.Encoding
end
end
end F109
section F110


/-!
Section 4.1. Encode a structured label injectively by a natural number.
Only labels of actual points are counted, including individual patch labels.
-/

section

namespace Erdos66.Plane

open Finset Real

variable {m k n : ℕ} {F : Type*} [Field F] [DecidableEq F] [Fintype F]

noncomputable def labelNumber (x : Label m F (Fin n)) : ℕ :=
  (Fintype.equivFin _ x).val

omit [Field F] [DecidableEq F] in
theorem labelNumber_inj :
    Function.Injective (labelNumber (m := m) (F := F) (n := n)) := by
  intro x y h
  exact (Fintype.equivFin _).injective (Fin.ext h)

noncomputable def chart (u : Fin m → F) (z : Fin m × Fin m → F) (C : F → Fin n) :
    Chart m F where
  E := support u z
  label i x := labelNumber (label u C i x)

variable {u : Fin m → F} {z : Fin m × Fin m → F} {C : F → Fin n}

theorem chart_code_eq {s : F × F} {w v : Row m F} :
    (chart u z C).code s w = (chart u z C).code s v ↔
      pairLabel u C s w = pairLabel u C s v := by
  simp only [Chart.code, chart, pairLabel, Prod.mk.injEq, labelNumber_inj.eq_iff]

theorem chart_repeated (u : Fin m → F) (z : Fin m × Fin m → F)
    (C : F → Fin n) (h : ℕ) (s : F × F) :
    (chart u z C).repeated h s = repeated (residues m h) u z C s := by
  ext w
  rw [Chart.mem_repeated, mem_repeated]
  constructor
  · rintro ⟨hw, v, hv, hn, he⟩
    exact ⟨hw, v, hv, Ne.symm hn, (chart_code_eq.mp he).symm⟩
  · rintro ⟨hw, v, hv, hn, he⟩
    exact ⟨hw, v, hv, Ne.symm hn, chart_code_eq.mpr he.symm⟩

theorem chart_weight (hF : ringChar F ≠ 2) (hu : ∀ i, u i ≠ 0)
    (hH : ∀ i j, u i + u j ≠ 0) (z : Fin m × Fin m → F) (C : F → Fin n)
    (h : ℕ) (s : F × F) (b : ℕ × ℕ) :
    (((chart u z C).rows h s).filter fun w ↦ (chart u z C).code s w = b).card ≤ 2 := by
  let A := chart u z C
  let T := (A.rows h s).filter (fun w ↦ A.code s w = b)
  by_cases ht : T.Nonempty
  · obtain ⟨w, hw⟩ := ht
    refine le_trans (card_le_card ?_)
      (label_weight hF hu hH (residues m h) z C s (pairLabel u C s w))
    intro v hv
    obtain ⟨hr, he⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hr, chart_code_eq.mp (he.trans (mem_filter.mp hw).2.symm)⟩
  · change T.card ≤ 2
    rw [not_nonempty_iff_eq_empty.mp ht, card_empty]
    exact Nat.zero_le _

theorem chart_labels (hm : 0 < m) (u : Fin m → F)
    (z : Fin m × Fin m → F) (C : F → Fin n) :
    (chart u z C).labels.card ≤ m * m * n := by
  let S := univ.biUnion fun i ↦ (support u z i).image (label u C i)
  have hsub : (chart u z C).labels ⊆ S.image labelNumber := by
    intro a ha
    obtain ⟨i, hi, hx⟩ := mem_biUnion.mp ha
    obtain ⟨x, hxx, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨label u C i x,
      mem_biUnion.mpr ⟨i, hi, mem_image_of_mem _ hxx⟩, rfl⟩
  have hl := label_card u z C
  rw [Fintype.card_fin] at hl
  apply ((card_le_card hsub).trans card_image_le).trans (hl.trans _)
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  have hn : 0 < n := Nat.zero_lt_of_lt (C 0).isLt
  have hmn := Nat.le_mul_of_pos_left n hm
  have he := Nat.le_mul_of_pos_right (m - 1) hn
  rw [Nat.sub_mul, one_mul] at he
  omega

theorem good_chart {t₀ : F} {ε : ℝ}
    (hm : 0 < m) (hF : ringChar F ≠ 2) (hs : ∀ i, u i = t₀ + i.val)
    (hu : ∀ i, u i ≠ 0) (hH : ∀ i j, u i + u j ≠ 0) (hinj : Function.Injective u)
    (good : Patch.Good (fun i ↦ (u i)⁻¹) z)
    (bal : ∀ j : ℕ, |((∑ q ∈ indexPairs m j,
      quadraticChar F (u q.1) * quadraticChar F (u q.2) : ℤ) : ℝ)| ≤
        1 + 4 * √((m : ℝ) * log m))
    (sep : Separated u C k)
    (hflat : 14 + 8 * √((m : ℝ) * log m) ≤ ε * m)
    (hmass : 4 * (k : ℝ) ≤ ε * m) :
    (chart u z C).Good ε := by
  refine ⟨hm, fun i ↦ support_card i good, ?_, fun h _ ↦ chart_weight hF hu hH z C h,
    ?_, union_card u z, union_line_card hu z⟩
  · intro h hh s
    exact (planar_bound hF hs hu hH hinj good bal hh s).trans hflat
  · intro h _ s
    rw [chart_repeated]
    have hc := repeated_mass sep hF hs hu hH z h s
    refine le_trans ?_ hmass
    exact_mod_cast hc.trans (Nat.mul_le_mul_left 4 (Nat.sub_le k 1))

end Erdos66.Plane
end
end F110
section F111


/-!
Section 4.1. Normalize slope ratios by a reference pair. Pairs with unequal
character products can never have the required nonzero radii simultaneously.
They can therefore be assigned the square 1 in the fixed radical family.
-/

section

namespace Erdos66.Plane.Slopes

open Radicals Filter

abbrev Pair (m : ℕ) := Fin m × Fin m

variable {m k p q a : ℕ} {u : Fin m → ℕ} {ε : Fin m → ℤ}

def sign (ε : Fin m → ℤ) (i : Pair m) : ℤ := ε i.1 * ε i.2

def num (u : Fin m → ℕ) (ε : Fin m → ℤ) (w : Pair m × Pair m) : ℕ :=
  if sign ε w.1 = sign ε w.2 then u w.1.2 * u w.2.1 else 1

def den (u : Fin m → ℕ) (ε : Fin m → ℤ) (w : Pair m × Pair m) : ℕ :=
  if sign ε w.1 = sign ε w.2 then u w.1.1 * u w.2.2 else 1

theorem num_pos (hu : ∀ i, 0 < u i) (ε : Fin m → ℤ) (w : Pair m × Pair m) :
    0 < num u ε w := by
  unfold num
  split
  · exact Nat.mul_pos (hu _) (hu _)
  · exact one_pos

theorem den_pos (hu : ∀ i, 0 < u i) (ε : Fin m → ℤ) (w : Pair m × Pair m) :
    0 < den u ε w := by
  unfold den
  split
  · exact Nat.mul_pos (hu _) (hu _)
  · exact one_pos

theorem ratio_distinct {t h : ℕ} (hu : ∀ i, 0 < u i) (ht : ∀ i, u i = t + i.val)
    {i j r : Pair m} (hi : i ∈ indexPairs m h) (hj : j ∈ indexPairs m h)
    (hi' : sign ε i = sign ε r) (hj' : sign ε j = sign ε r)
    (he : num u ε (i, r) * den u ε (j, r) = num u ε (j, r) * den u ε (i, r)) :
    i = j := by
  simp only [num, den, hi', hj', ite_true] at he
  have hp := Nat.mul_pos (hu r.1) (hu r.2)
  have h : u i.2 * u j.1 = u j.2 * u i.1 := by
    apply Nat.eq_of_mul_eq_mul_right hp
    rw [mul_mul_mul_comm, he, mul_mul_mul_comm]
  have hs : u i.1 + u i.2 = u j.1 + u j.2 := by
    simp only [ht]
    have hi0 := mem_indexPairs.mp hi
    have hj0 := mem_indexPairs.mp hj
    omega
  have he' : (u i.1 + u i.2) * u j.1 = (u j.1 + u j.2) * u i.1 := by
    rw [add_mul, add_mul, h, mul_comm (u i.1)]
  rw [hs] at he'
  have hfst := Nat.eq_of_mul_eq_mul_left (Nat.add_pos_left (hu j.1) _) he'
  rw [ht, ht] at hfst
  have hi0 := mem_indexPairs.mp hi
  have hj0 := mem_indexPairs.mp hj
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

variable [Fact p.Prime]

theorem nonzero (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hχ : ∀ i, quadraticChar (ZMod p) (u i) = ε i) (i : Fin m) :
    (u i : ZMod p) ≠ 0 := by
  intro h
  have hz := hχ i
  rw [h, quadraticChar_zero] at hz
  rcases hε i with h | h <;> omega

theorem square (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hχ : ∀ i, quadraticChar (ZMod p) (u i) = ε i) (w : Pair m × Pair m) :
    SquareMod p (num u ε w * den u ε w) := by
  by_cases h : sign ε w.1 = sign ε w.2
  · have he : quadraticChar (ZMod p) (((num u ε w * den u ε w : ℕ) : ZMod p)) = 1 := by
      simp only [num, den, h, ite_true, Nat.cast_mul, map_mul, hχ]
      calc
        _ = sign ε w.1 * sign ε w.2 := by unfold sign; ring
        _ = sign ε w.2 ^ 2 := by rw [h, sq]
        _ = 1 := by
          unfold sign
          rcases hε w.2.1 with h₁ | h₁ <;> rcases hε w.2.2 with h₂ | h₂ <;>
            simp [h₁, h₂]
    have hn : ((num u ε w * den u ε w : ℕ) : ZMod p) ≠ 0 := by
      intro hz
      rw [hz, quadraticChar_zero] at he
      exact zero_ne_one he
    obtain ⟨r, hr⟩ := (quadraticChar_one_iff_isSquare hn).mp he
    exact ⟨r, fun hr0 ↦ hn (by rw [hr, hr0, zero_mul]), by rw [sq, ← hr]⟩
  · exact ⟨1, one_ne_zero, by simp [num, den, h]⟩

theorem sign_eq {d r : ZMod p} {i : Pair m}
    (hn : ∀ i, (u i : ZMod p) ≠ 0) (hχ : ∀ i, quadraticChar (ZMod p) (u i) = ε i)
    (hr : r ≠ 0 ∧ r ^ 2 = ((u i.2 : ZMod p) / u i.1) * d) :
    sign ε i * quadraticChar (ZMod p) d = 1 := by
  have hh := quadraticChar_sq_one' hr.1
  rwa [hr.2, map_mul, quadratic_char_div _ (hn _), hχ, hχ] at hh

theorem scale {d z x : ZMod p} {i r : Pair m} (hn : ∀ i, (u i : ZMod p) ≠ 0)
    (hs : sign ε i = sign ε r)
    (hx : x ^ 2 = ((u i.2 : ZMod p) / u i.1) * d)
    (hz : z ^ 2 = ((u r.2 : ZMod p) / u r.1) * d) :
    (den u ε (i, r) : ZMod p) * x ^ 2 = num u ε (i, r) * z ^ 2 := by
  simp only [den, num, hs, ite_true, Nat.cast_mul, hx, hz]
  have hi := hn i.1
  have hr := hn r.1
  field_simp

theorem separated {t : ℕ} {ι : Type} {C : ZMod p → ι}
    (hu : ∀ i, 0 < u i) (ht : ∀ i, u i = t + i.val)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hχ : ∀ i, quadraticChar (ZMod p) (u i) = ε i)
    (hk : 0 < k) (hc : RatioBound (num u ε) (den u ε) k C) :
    Separated (fun i ↦ (u i : ZMod p)) C k := by
  intro h T hT d y r hr he
  by_cases hne : T.Nonempty
  · obtain ⟨j, hj⟩ := hne
    have hn := nonzero hε hχ
    have hsj := sign_eq hn hχ (i := j) (hr j hj)
    have hd : quadraticChar (ZMod p) d ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hsj
      exact zero_ne_one hsj
    have hs (i : Pair m) (hi : i ∈ T) : sign ε i = sign ε j :=
      mul_right_cancel₀ hd ((sign_eq hn hχ (i := i) (hr i hi)).trans hsj.symm)
    apply hc T (fun i ↦ (i, j)) y (r j) r (hr j hj).1 (he j hj) he
    · exact fun i hi ↦ scale hn (hs i hi) (hr i hi).2 (hr j hj).2
    · exact fun i hi v hv ↦ ratio_distinct hu ht (hT hi) (hT hv) (hs i hi) (hs v hv)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact hk

omit [Fact p.Prime] in
theorem coloring {t : ℕ} (hu : ∀ i, 0 < u i) (ht : ∀ i, u i = t + i.val)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hq : 0 < q) (ha : a.Coprime q) (hk : 0 < k)
    (hχ : ∀ p : ℕ, ∀ [Fact p.Prime], p ≡ a [MOD q] →
      ∀ i, quadraticChar (ZMod p) (u i) = ε i) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], p ≡ a [MOD q] →
      ∃ n : ℕ, ∃ C : ZMod p → Fin n, n ^ (k ^ 2) ≤ L * p ∧
        Separated (fun i ↦ (u i : ZMod p)) C k := by
  obtain ⟨L, hL, hc⟩ := ratio_coloring (num_pos hu ε) (den_pos hu ε) hq ha hk
    (fun p _ h ↦ square hε (hχ p h))
  refine ⟨L, hL, ?_⟩
  filter_upwards [hc] with p h
  intro _ hp
  obtain ⟨n, C, hn, hC⟩ := h hp
  exact ⟨n, C, hn, separated hu ht hε (hχ p hp) hk hC⟩

end Erdos66.Plane.Slopes
end
end F111
section F112


/-! Assign one private prime to each slope, to exponent exactly one.
    All planes use the same family of moduli. -/

section
noncomputable section
open Finset
open scoped Classical
namespace Erdos66.Slope
variable {I : Type*} [Fintype I]

theorem positive_crt (x r : I → ℕ) (hr : ∀ i, 0 < r i)
    (hpair : ∀ i j, i ≠ j → (r i).Coprime (r j)) :
    ∃ t : ℕ, 0 < t ∧ ∀ i, t ≡ x i [MOD r i] := by
  obtain ⟨t,ht⟩ := Nat.chineseRemainderOfFinset x r univ
    (fun i _ ↦ (hr i).ne') (fun i _ j _ hij ↦ hpair i j hij)
  refine ⟨(∏ i, r i) + t, Nat.add_pos_left (prod_pos fun i _ ↦ hr i) _, ?_⟩
  intro i
  have he : r i ∣ ∏ j, r j := dvd_prod_of_mem _ (mem_univ i)
  simpa only [zero_add] using he.modEq_zero_nat.add (ht i (mem_univ _))

theorem large_primes (B : ℕ) :
    ∃ r : I → ℕ, Function.Injective r ∧ ∀ i, (r i).Prime ∧ B < r i := by
  let e := Fintype.equivFin I
  have hm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  refine ⟨fun i ↦ Nat.nth Nat.Prime (B + 1 + (e i).val), ?_, ?_⟩
  · intro i j hij
    exact e.injective (Fin.ext (Nat.add_left_cancel (hm.injective hij)))
  · intro i
    exact ⟨Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _,
      (show B < B + 1 + (e i).val by omega).trans_le (hm.id_le _)⟩

abbrev Idx (m : I → ℕ) := Σ i, Fin (m i)

structure Markers (m : I → ℕ) where
  t : I → ℕ
  r : Idx m → ℕ
  u : Idx m → ℕ
  large : ∀ i, 8 < r i
  prime : ∀ i, (r i).Prime
  inj : Function.Injective r
  pos : ∀ i, 0 < t i
  factor : ∀ i : Idx m, t i.1 + i.2.val = r i * u i
  coprime : ∀ i j, (r i).Coprime (u j)

theorem marker_exists (m : I → ℕ) : Nonempty (Markers m) := by
  obtain ⟨r,hrinj,hr⟩ := large_primes (I := Idx m) (univ.sup m + 8)
  have hrp (i : Idx m) := (hr i).1
  have hrl (i : Idx m) (l : I) : m l < r i :=
    (le_sup (f := m) (mem_univ l)).trans_lt ((Nat.le_add_right _ _).trans_lt (hr i).2)
  let residues := fun l : I ↦ fun i : Idx m ↦ if i.1 = l then r i - i.2.val else 1
  have ht' (l : I) := positive_crt (residues l) (fun i ↦ r i ^ 2)
    (fun i ↦ pow_pos (hrp i).pos _) (fun i j hij ↦
      (((Nat.coprime_primes (hrp i) (hrp j)).mpr (hrinj.ne hij)).pow_left _).pow_right _)
  choose t ht0 ht using ht'
  let z := fun i : Idx m ↦ t i.1 + i.2.val
  have hz (i : Idx m) : z i ≡ r i [MOD r i ^ 2] := by
    have h := (ht i.1 i).add_right i.2.val
    simp only [residues, ↓reduceIte, Nat.sub_add_cancel
      (i.2.isLt.trans (hrl i i.1)).le] at h
    exact h
  have hd (i : Idx m) : r i ∣ z i :=
    Nat.modEq_zero_iff_dvd.mp (((hz i).of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0))).trans
      (dvd_refl (r i)).modEq_zero_nat)
  choose u hu using hd
  have hother (i j : Idx m) (hne : i ≠ j) : ¬ r i ∣ z j := by
    intro h
    by_cases he : i.1 = j.1
    · have h₁ : r i ∣ t j.1 + i.2.val := by
        have : r i ∣ z i := ⟨u i,hu i⟩
        unfold z at this
        rwa [← he]
      have h₂ := Nat.ModEq.add_left_cancel' (t j.1)
        (h₁.modEq_zero_nat.trans h.modEq_zero_nat.symm)
      have hv := h₂.eq_of_lt_of_lt (i.2.isLt.trans (hrl i i.1))
        (j.2.isLt.trans (hrl i j.1))
      apply hne
      obtain ⟨i,a⟩ := i
      obtain ⟨j,b⟩ := j
      dsimp only at he hv
      subst j
      rw [Fin.ext hv]
    · have h₁ := (ht j.1 i).of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0))
      simp only [residues, he, ↓reduceIte] at h₁
      have hd' := Nat.modEq_zero_iff_dvd.mp
        ((h₁.add_right j.2.val).symm.trans h.modEq_zero_nat)
      have := Nat.le_of_dvd (by omega : 0 < 1 + j.2.val) hd'
      have := hrl i j.1
      omega
  refine ⟨⟨t,r,u,fun i ↦ (Nat.le_add_left _ _).trans_lt (hr i).2,hrp,hrinj,ht0,hu,?_⟩⟩
  intro i j
  apply (hrp i).coprime_iff_not_dvd.mpr
  intro h
  by_cases he : i = j
  · subst j
    have he := hz i
    rw [hu i, pow_two] at he
    have hdiv : r i * r i ∣ r i * u i := Nat.mul_dvd_mul_left _ h
    have he' := Nat.modEq_zero_iff_dvd.mp (he.symm.trans hdiv.modEq_zero_nat)
    have hle := Nat.le_of_dvd (hrp i).pos he'
    have := (hrp i).one_lt
    nlinarith
  · apply hother i j he
    rw [hu]
    exact dvd_mul_of_dvd_right h _

end Erdos66.Slope
end
end
end F112
section F113


/-! All sixteen arithmetic progressions can realize their signs simultaneously. -/

section
noncomputable section
open Finset Filter Real
open scoped Classical
namespace Erdos66
open Slope
variable {I : Type*} [Fintype I]

theorem slope_progression (m : I → ℕ) (ε : ∀ i, Fin (m i) → ℤ)
    (hsign : ∀ i j, ε i j = 1 ∨ ε i j = -1) :
    ∃ q a : ℕ, ∃ t : I → ℕ, 0 < q ∧ a.Coprime q ∧ (∀ i, 0 < t i) ∧
      ∀ p : ℕ, ∀ [Fact p.Prime], p ≡ a [MOD q] → p ≡ 1 [MOD 8] ∧
        ∀ i (j : Fin (m i)), quadraticChar (ZMod p) ((t i + j.val : ℕ) : ZMod p) = ε i j := by
  obtain ⟨M⟩ := marker_exists m
  have rpos (i : Idx m) := (M.prime i).pos
  have upos (i : Idx m) : 0 < M.u i := by
    have h := Nat.add_pos_left (M.pos i.1) i.2.val
    rw [M.factor] at h
    exact Nat.pos_of_mul_pos_left h
  have odd (i : Idx m) : M.r i ≠ 2 := by have := M.large i; omega
  have hchoose (i : Idx m) := choose_symbol (M.prime i) (odd i) (hsign i.1 i.2)
  choose c hc he using hchoose
  obtain ⟨b,_,hb⟩ := positive_crt c M.r rpos
    (fun i j hij ↦ (Nat.coprime_primes (M.prime i) (M.prime j)).mpr (M.inj.ne hij))
  let R := ∏ i, M.r i
  let D := 8 * ∏ i, M.u i
  have hR : 0 < R := prod_pos fun i _ ↦ rpos i
  have hD : 0 < D := Nat.mul_pos (by decide) (prod_pos fun i _ ↦ upos i)
  have hpair : R.Coprime D := by
    apply Nat.coprime_fintype_prod_left_iff.mpr
    intro i
    exact Nat.Coprime.mul_right ((M.prime i).coprime_iff_not_dvd.mpr
      (fun hd ↦ (M.large i).not_ge (Nat.le_of_dvd (by decide : 0 < 8) hd)))
      (Nat.coprime_fintype_prod_right_iff.mpr (M.coprime i))
  obtain ⟨a,haR,haD⟩ := Nat.chineseRemainder hpair b 1
  have hri (i : Idx m) : M.r i ∣ R := dvd_prod_of_mem _ (mem_univ i)
  have hu (i : Idx m) : M.u i ∣ D := dvd_mul_of_dvd_right (dvd_prod_of_mem _ (mem_univ i)) 8
  have hac : a.Coprime (R*D) := by
    apply Nat.Coprime.mul_right
    · apply Nat.coprime_fintype_prod_right_iff.mpr
      intro i
      rw [Nat.coprime_iff_gcd_eq_one, ((haR.of_dvd (hri i)).trans (hb i)).gcd_eq]
      exact hc i
    · rw [Nat.coprime_iff_gcd_eq_one, haD.gcd_eq, Nat.gcd_one_left]
  refine ⟨R*D,a,M.t,Nat.mul_pos hR hD,hac,M.pos, ?_⟩
  intro p hp hpa
  have hpD := (hpa.of_dvd (dvd_mul_left D R)).trans haD
  have hpR := (hpa.of_dvd (dvd_mul_right R D)).trans haR
  have h8 := hpD.of_dvd (show 8 ∣ D from dvd_mul_right _ _)
  refine ⟨h8,fun i j ↦ ?_⟩
  let x : Idx m := ⟨i,j⟩
  have hmod := (hpR.of_dvd (hri x)).trans (hb x)
  have : Fact (M.r x).Prime := ⟨M.prime x⟩
  change quadraticChar (ZMod p) (↑(M.t x.1 + x.2.val) : ZMod p) = ε x.1 x.2
  rw [M.factor x, Nat.cast_mul, map_mul, character_one h8 (upos x) (hpD.of_dvd (hu x)),
    mul_one, reciprocal h8 (odd x), (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod]
  exact he x

theorem balanced_progression (m : I → ℕ) (hm : ∀ i, 2 ≤ m i) :
    ∃ q a : ℕ, ∃ t : I → ℕ, ∃ ε : ∀ i, Fin (m i) → ℤ,
      0 < q ∧ a.Coprime q ∧ (∀ i, 0 < t i) ∧
      (∀ i j, ε i j = 1 ∨ ε i j = -1) ∧
      (∀ i h, |((∑ s ∈ indexPairs (m i) h, ε i s.1 * ε i s.2 : ℤ) : ℝ)| ≤
        1 + 4 * √((m i : ℝ)*log (m i))) ∧
      ∀ p : ℕ, ∀ [Fact p.Prime], p ≡ a [MOD q] → p ≡ 1 [MOD 8] ∧
        ∀ i (j : Fin (m i)), quadraticChar (ZMod p) ((t i + j.val : ℕ) : ZMod p) = ε i j := by
  choose ε hε hb using fun i ↦ exists_balanced_signs (hm i)
  obtain ⟨q,a,t,hq,ha,ht,h⟩ := slope_progression m ε hε
  exact ⟨q,a,t,ε,hq,ha,ht,hε,hb,h⟩

end Erdos66
end
end
end F113
section F114


/-!
Section 4.1. Construct all finite planes in one progression. The bound on
the number of actual labels is a power inequality with a fixed constant.
-/

section

namespace Erdos66.Plane

open Filter Finset Real

structure Feasible (m k : ℕ) (ε : ℝ) : Prop where
  length : 2 ≤ m
  layers : 0 < k
  flat : 14 + 8 * √((m : ℝ) * log m) ≤ ε * m
  mass : 4 * (k : ℝ) ≤ ε * m

variable {m k p q a t : ℕ} {ε : ℝ}

theorem slope_regular [Fact p.Prime] (ht : 0 < t) (hp : 2 * (t + m) < p) :
    (∀ i : Fin m, ((t + i.val : ℕ) : ZMod p) ≠ 0) ∧
    (∀ i j : Fin m, ((t + i.val : ℕ) : ZMod p) + ((t + j.val : ℕ) : ZMod p) ≠ 0) ∧
    Function.Injective (fun i : Fin m ↦ ((t + i.val : ℕ) : ZMod p)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact mt (ZMod.natCast_eq_zero_iff _ _).mp
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  · intro i j
    rw [← Nat.cast_add]
    exact mt (ZMod.natCast_eq_zero_iff _ _).mp
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  · intro i j he
    have h := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (by omega : t + i.val < p),
      ZMod.val_natCast_of_lt (by omega : t + j.val < p)] at h
    exact Fin.ext (by omega)

theorem one_chart (hf : Feasible m k ε) (ht : 0 < t) (hq : 0 < q) (ha : a.Coprime q)
    {σ : Fin m → ℤ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hb : ∀ h, |((∑ i ∈ indexPairs m h, σ i.1 * σ i.2 : ℤ) : ℝ)| ≤
      1 + 4 * √((m : ℝ) * log m))
    (hχ : ∀ p : ℕ, ∀ [Fact p.Prime], p ≡ a [MOD q] →
      ∀ i : Fin m, quadraticChar (ZMod p) ((t + i.val : ℕ) : ZMod p) = σ i) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], p ≡ a [MOD q] →
      ∃ A : Chart m (ZMod p), A.Good ε ∧ A.labels.card ^ (k ^ 2) ≤ L * p := by
  let u (i : Fin m) := t + i.val
  have hu : ∀ i, 0 < u i := fun i ↦ Nat.add_pos_left ht _
  obtain ⟨L, hL, hc⟩ := Slopes.coloring hu (t := t) (fun _ ↦ rfl) hσ hq ha hf.layers hχ
  have hm : 0 < m := lt_of_lt_of_le (by decide) hf.length
  refine ⟨(m * m) ^ (k ^ 2) * L, Nat.mul_pos (pow_pos (Nat.mul_pos hm hm) _) hL, ?_⟩
  filter_upwards [hc, eventually_gt_atTop 4, eventually_gt_atTop (2 * (t + m)),
    eventually_gt_atTop (Fintype.card (Patch.Tests (Fin m × Fin m) (Fin m)))] with
    p hcolor hp hsize hpatch
  intro _ hmod
  let U := fun i ↦ (u i : ZMod p)
  obtain ⟨hn, hH, hinj⟩ := slope_regular ht hsize
  obtain ⟨n, C, hn', hC⟩ := hcolor hmod
  obtain ⟨z, hz⟩ := Patch.exists_vertical_patch hp hpatch (fun i ↦ (U i)⁻¹)
  have hs (i : Fin m) : U i = (t : ZMod p) + i.val := Nat.cast_add _ _
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hb' (h : ℕ) :
      |((∑ i ∈ indexPairs m h, quadraticChar (ZMod p) (U i.1) *
        quadraticChar (ZMod p) (U i.2) : ℤ) : ℝ)| ≤ 1 + 4 * √((m : ℝ) * log m) := by
    simp only [U, u, hχ p hmod]
    exact hb h
  refine ⟨chart U z C, good_chart hm hF hs hn hH hinj hz hb' hC hf.flat hf.mass, ?_⟩
  refine (Nat.pow_le_pow_left (chart_labels hm U z C) _).trans ?_
  rw [mul_pow, mul_assoc]
  exact Nat.mul_le_mul_left _ hn'

theorem charts {I : Type*} [Fintype I] (m k : I → ℕ)
    (hf : ∀ i, Feasible (m i) (k i) ε) :
    ∃ q a : ℕ, ∃ L : I → ℕ, 0 < q ∧ a.Coprime q ∧ (∀ i, 0 < L i) ∧
      ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], p ≡ a [MOD q] →
        ∃ A : ∀ i, Chart (m i) (ZMod p),
          (∀ i, (A i).Good ε) ∧ ∀ i, (A i).labels.card ^ (k i ^ 2) ≤ L i * p := by
  obtain ⟨q, a, t, σ, hq, ha, ht, hσ, hb, hχ⟩ :=
    balanced_progression m (fun i ↦ (hf i).length)
  choose L hL h using fun i ↦ one_chart (hf i) (ht i) hq ha (hσ i) (hb i)
    (fun p _ hp ↦ (hχ p hp).2 i)
  refine ⟨q, a, L, hq, ha, hL, ?_⟩
  filter_upwards [eventually_all.mpr h] with p hp
  intro _ hmod
  choose A hA hsize using fun i ↦ hp i hmod
  exact ⟨A, hA, hsize⟩

end Erdos66.Plane
end
end F114
section F115


/-!
Sections 4.1 and 4.3. Choose fourth powers m and cube powers k in order.
All prefactors for earlier planes are fixed at the next choice. The resulting
power bounds absorb the constants before the final logarithmic estimate.
-/

section

namespace Erdos66.Plane

open Filter Finset Real

variable {ε δ : ℝ}

theorem choose_length (hε : 0 < ε) (hδ : 0 < δ) (B : ℝ) :
    ∃ m k : ℕ, Feasible m k ε ∧ B * (2 * m) ≤ δ * (k : ℝ) ^ 2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 2 (max (30 / ε) (2 * B / δ)))
  obtain ⟨hn2, hn'⟩ := max_lt_iff.mp hn
  obtain ⟨h1, h2⟩ := max_lt_iff.mp hn'
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : 1 ≤ (n : ℝ) := by linarith
  have hs : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have he : 30 ≤ ε * (n : ℝ) := by linarith [(div_lt_iff₀ hε).mp h1]
  have hd : 2 * B ≤ δ * (n : ℝ) ^ 2 := by
    exact le_trans (by linarith [(div_lt_iff₀ hδ).mp h2] : 2 * B ≤ δ * (n : ℝ))
      (mul_le_mul_of_nonneg_left hs hδ.le)
  have hsq : √((n : ℝ) ^ 4 * log ((n : ℝ) ^ 4)) ≤ 2 * n ^ 3 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [Real.log_pow]
    have hlog : Real.log n ≤ (n : ℝ) ^ 2 := by linarith [Real.log_le_sub_one_of_pos hn0]
    calc
      _ ≤ (n : ℝ) ^ 4 * (4 * n ^ 2) :=
        mul_le_mul_of_nonneg_left (by norm_num; linarith) (by positivity)
      _ = _ := by ring
  have hb : 30 * (n : ℝ) ^ 3 ≤ ε * (n : ℝ) ^ 4 := by
    calc
      _ ≤ ε * (n : ℝ) * (n : ℝ) ^ 3 := mul_le_mul_of_nonneg_right he (by positivity)
      _ = _ := by ring
  refine ⟨n ^ 4, n ^ 3, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · have hnat : 2 ≤ n := by exact_mod_cast hn2.le
    exact hnat.trans (Nat.le_self_pow (by decide) _)
  · exact pow_pos (by exact_mod_cast hn0) _
  · push_cast
    have h3 : 1 ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn1
    linarith
  · push_cast
    linarith [show 0 ≤ (n : ℝ) ^ 3 by positivity]
  · push_cast
    calc
      _ = 2 * B * (n : ℝ) ^ 4 := by ring
      _ ≤ δ * (n : ℝ) ^ 2 * (n : ℝ) ^ 4 := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = _ := by ring

theorem choose_lengths (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ m k : Fin 16 → ℕ, (∀ i, Feasible (m i) (k i) ε) ∧
      ∀ i, ((∏ j ∈ Iic i, 2 * m j : ℕ) : ℝ) ≤ δ * (k i : ℝ) ^ 2 := by
  have step (s : Finset (Fin 16)) :
      ∃ m k : Fin 16 → ℕ, ∀ i ∈ s, Feasible (m i) (k i) ε ∧
        ((∏ j ∈ Iic i, 2 * m j : ℕ) : ℝ) ≤ δ * (k i : ℝ) ^ 2 := by
    induction s using Finset.induction_on_max with
    | empty => exact ⟨fun _ ↦ 1, fun _ ↦ 1, by simp⟩
    | insert i s hi ih =>
      obtain ⟨m, k, hmk⟩ := ih
      obtain ⟨a, b, hf, hb⟩ := choose_length hε hδ ((∏ j ∈ Iio i, 2 * m j : ℕ) : ℝ)
      let m' := Function.update m i a
      have hprod (t : Finset (Fin 16)) (ht : ∀ j ∈ t, j < i) :
          ∏ j ∈ t, 2 * m' j = ∏ j ∈ t, 2 * m j := by
        apply prod_congr rfl
        intro j hj
        exact congrArg (2 * ·) (Function.update_of_ne (ht j hj).ne a m)
      refine ⟨m', Function.update k i b, ?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl | hj'
      · rw [Function.update_self, show m' j = a from Function.update_self _ _ _, ← Iio_insert,
          prod_insert (by simp), hprod _ (fun _ h ↦ mem_Iio.mp h),
          show m' j = a from Function.update_self _ _ _, mul_comm (2 * a), Nat.cast_mul,
          Nat.cast_mul, Nat.cast_ofNat]
        exact ⟨hf, hb⟩
      · rw [Function.update_of_ne (hi j hj').ne,
          show m' j = m j from Function.update_of_ne (hi j hj').ne _ _,
          hprod _ (fun _ h ↦ (mem_Iic.mp h).trans_lt (hi j hj'))]
        exact hmk j hj'
  obtain ⟨m, k, hm⟩ := step univ
  exact ⟨m, k, fun i ↦ (hm i (mem_univ _)).1, fun i ↦ (hm i (mem_univ _)).2⟩

theorem log_card_bound {n L p k : ℕ} (hL : L ≤ p) (h : n ^ (k ^ 2) ≤ L * p) :
    (k : ℝ) ^ 2 * log n ≤ 2 * log p := by
  by_cases hn : n = 0
  · rw [hn, Nat.cast_zero, Real.log_zero, mul_zero]
    exact mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)
  have hle : n ^ (k ^ 2) ≤ p ^ 2 :=
    h.trans (by rw [sq]; exact Nat.mul_le_mul_right _ hL)
  have hr : (n : ℝ) ^ (k ^ 2) ≤ (p : ℝ) ^ 2 := by exact_mod_cast hle
  have hlog := Real.log_le_log (pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) _) hr
  simpa only [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat] using hlog

theorem chosen_charts (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ m : Fin 16 → ℕ, ∃ q a : ℕ, (∀ i, 2 ≤ m i) ∧ 0 < q ∧ a.Coprime q ∧
      ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], p ≡ a [MOD q] →
        ∃ A : Atlas m (ZMod p), (∀ i, (A i).Good ε) ∧
          ∑ i, ((∏ j ∈ Iic i, 2 * m j : ℕ) : ℝ) * log (A i).labels.card ≤ δ * log p := by
  obtain ⟨m, k, hf, hk⟩ := choose_lengths hε (by positivity : 0 < δ / 32)
  obtain ⟨q, a, L, hq, ha, _, hcharts⟩ := charts m k hf
  refine ⟨m, q, a, fun i ↦ (hf i).length, hq, ha, ?_⟩
  filter_upwards [hcharts, eventually_all.mpr (fun i ↦ eventually_ge_atTop (L i))] with p hp hL
  intro _ hmod
  obtain ⟨A, hA, hl⟩ := hp hmod
  refine ⟨A, hA, ?_⟩
  calc
    _ ≤ ∑ _ : Fin 16, δ / 32 * (2 * log p) := by
      apply sum_le_sum
      intro i _
      refine (mul_le_mul_of_nonneg_right (hk i) (Real.log_natCast_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (log_card_bound (hL i) (hl i)) (by positivity)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num; ring

end Erdos66.Plane
end
end F115
section F116


/-! From the independent planar and arithmetic inputs to the full
integer construction. The numerator Q can stop anywhere in the last
copy. All thresholds are chosen before any prefix shift or hash. -/

section
open Finset Filter Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit
open Plane Remote Encoding

theorem prime_le_outer {m : Fin 16 → ℕ} {p B Q : ℕ} [Fact p.Prime]
    {E : Encoding m p} (hB : 0 < B) (hQ : B*E.q ≤ Q) : p ≤ Q := by
  apply le_trans _ ((Nat.le_mul_of_pos_left E.q hB).trans hQ)
  rw [E.q_eq]
  exact (Nat.le_self_pow (by decide : 32 ≠ 0) p).trans
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos E.I_pos (Nat.pow_pos E.f_pos)))

theorem lengths_small (m : Fin 16 → ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ p : ℕ in atTop, ∀ i, (m i:ℝ)-2 ≤ θ*p := by
  apply eventually_all.mpr
  intro i
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (((m i:ℝ)-2)/θ)] with p hp
  exact (div_le_iff₀' hθ).mp hp

theorem wordInput : WordInput := by
  intro δ hδ hδ'
  let θ := δ/1000
  have hθ : 0 < θ := by unfold θ; positivity
  have hθ' : θ ≤ 1 := by unfold θ; linarith
  obtain ⟨m,k,a,hm,hk,ha,hch⟩ := chosen_charts hθ (show 0 < δ/2^36 by positivity)
  obtain ⟨f,hf⟩ := exists_nat_gt (max 2 (1/θ))
  have hf₁ : 2 ≤ f := by
    exact_mod_cast (le_max_left (2:ℝ) _).trans hf.le
  have hf₂ : 1 ≤ θ*f := (div_le_iff₀' hθ).mp ((le_max_right _ _).trans hf.le)
  have hf₀ : 0 < f := by omega
  have hm₀ : ∀ i, 0 < m i := fun i ↦ lt_of_lt_of_le (by decide) (hm i)
  refine ⟨θ,hθ,m,f,f,k,a,hm₀,hf₁,hf₀,hk,ha,?_⟩
  intro K hK
  obtain ⟨C,hC,hr⟩ := record_control m f K
  have hI : 0 < I m := prod_pos fun i _ ↦ hm₀ i
  have hl : 1 ≤ 4*K*(I m:ℝ)*(f:ℝ)^33 := by
    exact_mod_cast (show 1 ≤ 4*K*I m*f^33 by
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hK) hI) (Nat.pow_pos hf₀))
  refine ⟨_,hl,?_⟩
  obtain ⟨Q₀,hcost⟩ := eventually_atTop.1 (aux_cost hm hf₀ hK hδ hC)
  filter_upwards [hch, lengths_small m hθ, eventually_ge_atTop Q₀] with p hch' hp hp₀
  intro inst hpa
  obtain ⟨A,hA,hlog⟩ := hch' hpa
  refine ⟨A,hA,?_⟩
  intro Q hQ hQ' E hef hea hsh g
  have he : E.q = (∏ i, m i)*f^33*p^32 := by rw [E.q_eq,hef]
  rw [← he] at hQ hQ'
  have hpQ := prime_le_outer hf₀ hQ
  have qpos := inst.out.pos.trans_le hpQ
  let Z : E.Labeling Q K (hashSize Q^2) := ⟨qpos,hK,hQ',g⟩
  have hA' : ∀ i, (E.A i).Good θ := by rw [hea]; exact hA
  have hest := E.estimates hδ hδ' rfl hm (by rw [hef]; exact hf₂) hp hf₂ hQ hQ' hA' hsh
  have hd := hr Z hef hm hA' hsh hθ' hδ' hest
  have hterm := alphabet_bound hA' hm hδ hpQ (by rw [hea]; exact hlog)
  have hsmall := hcost Q (hp₀.trans hpQ)
  have hrow : log #(Z.tile.table Z.tile).rows ≤ δ * log Q := by
    rw [hef] at hd
    linarith only [hd,hterm,hsmall]
  have hgood := Z.good hest hA' hsh hθ.le hrow
  rw [hef] at hgood
  refine ⟨Z.tile,rfl,hgood,?_⟩
  intro x hx y hy hxy
  exact Z.hash_eq (Z.tile.lt _ hx) (Z.tile.lt _ hy) hxy

end Erdos66.Digit
end
end
end F116
section F117


/-! Fibers in the weighted projection lemma. The sample space for the
first draw is the full space of linear maps. The singular ones will be
excluded together with the exceptional variance and triple events. -/

section

open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

abbrev Row (F : Type*) (l : ℕ) := Fin l → F × F

variable {F : Type*} {l : ℕ}

theorem row_card (F : Type*) [Fintype F] (l : ℕ) :
    Fintype.card (Row F l) = Fintype.card F ^ (2*l) := by
  unfold Row
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, pow_mul, sq]

theorem plane_card (F : Type*) [Fintype F] :
    Fintype.card (Planes F) = Fintype.card F ^ 32 := row_card F 16

variable [Field F]

abbrev Endo (F : Type*) [Field F] := Planes F →ₗ[F] Planes F

def trunc (hl : l ≤ 16) : Planes F →ₗ[F] Row F l :=
  LinearMap.pi (fun i : Fin l ↦ LinearMap.proj (i.castLE hl))

theorem trunc_apply (hl : l ≤ 16) (x : Planes F) (i : Fin l) :
    trunc hl x i = x (i.castLE hl) := rfl

theorem trunc_eq_iff (hl : l ≤ 16) (x y : Planes F) : trunc hl x = trunc hl y ↔ Prefix l x y := by
  constructor
  · intro h i hi
    exact congrFun h ⟨i.val,hi⟩
  · intro h
    exact funext fun i ↦ h (i.castLE hl) i.isLt

theorem trunc_surjective (hl : l ≤ 16) :
    Function.Surjective (trunc (F := F) hl) := by
  intro y
  refine ⟨fun i ↦ if h : i.val < l then y ⟨i.val,h⟩ else 0, ?_⟩
  exact funext fun i ↦ by simp [trunc_apply,i.isLt]

theorem exists_functional {x : Planes F} (hx : x ≠ 0) :
    ∃ f : Planes F →ₗ[F] F, f x = 1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have h : ∃ f : Planes F →ₗ[F] F, f x ≠ 0 := by
    let g : Planes F →ₗ[F] F × F := LinearMap.proj i
    by_cases h1 : (x i).1 = 0
    · refine ⟨(LinearMap.snd F F F).comp g, fun h2 ↦ hi ?_⟩
      exact Prod.ext h1 h2
    · exact ⟨(LinearMap.fst F F F).comp g,h1⟩
  obtain ⟨f,hf⟩ := h
  exact ⟨(f x)⁻¹ • f,inv_mul_cancel₀ hf⟩

theorem interpolate_one {x : Planes F} (hx : x ≠ 0) (a : Planes F) :
    ∃ U : Endo F, U x = a := by
  obtain ⟨f,hf⟩ := exists_functional hx
  exact ⟨f.smulRight a, by rw [LinearMap.smulRight_apply,hf,one_smul]⟩

theorem interpolate_two {x y : Planes F} (hx : x ≠ 0) (hy : ∀ t : F, y ≠ t • x)
    (a b : Planes F) : ∃ U : Endo F, U x = a ∧ U y = b := by
  obtain ⟨f,hf⟩ := exists_functional hx
  let r : Endo F := LinearMap.id - f.smulRight x
  have hr : r x = 0 := by simp [r,hf]
  have hry : r y ≠ 0 := sub_ne_zero.mpr (hy (f y))
  obtain ⟨g,hg⟩ := exists_functional hry
  refine ⟨f.smulRight a + (g.comp r).smulRight (b - f y • a),?_,?_⟩
  · simp [hf,hr]
  · simp [hg]

theorem uniform_fiber {Ω X : Type*} [Fintype Ω] [Nonempty Ω] [Fintype X] [Nonempty X]
    [DecidableEq X] [AddCommGroup Ω] [AddCommGroup X] (f : Ω → X) (hs : Function.Surjective f)
    (ha : ∀ x y, f (x+y) = f x + f y) (a : X) :
    (∑ z, if f z = a then uniform Ω z else 0) = 1 / Fintype.card X := by
  let m := fun b ↦ ∑ z, if f z = b then uniform Ω z else 0
  have he (b : X) : m a = m b := by
    obtain ⟨z,hz⟩ := hs (b-a)
    refine Fintype.sum_equiv (Equiv.addRight z) _ _ fun t ↦ ?_
    have h : f (t+z) = b ↔ f t = a := by rw [ha,hz,← eq_sub_iff_add_eq,sub_sub_cancel]
    change (if f t = a then uniform Ω t else 0) = if f (t+z) = b then uniform Ω (t+z) else 0
    simp only [h,uniform]
  rw [eq_div_iff (by positivity), mul_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  change (∑ _b : X, m a) = 1
  rw [sum_congr rfl (fun b _ ↦ he b)]
  unfold m
  rw [sum_comm]
  simp [uniform_sum]

section
variable [Fintype F] [Fintype (Endo F)]

theorem uniform_value {x : Planes F} (hx : x ≠ 0) (a : Planes F) :
    (∑ U : Endo F, if U x = a then uniform (Endo F) U else 0) =
      1 / (Fintype.card F : ℝ)^32 := by
  simpa only [plane_card, Nat.cast_pow] using
    uniform_fiber (fun U : Endo F ↦ U x) (interpolate_one hx) (fun _ _ ↦ rfl) a

theorem uniform_row (hl : l ≤ 16) {x : Planes F} (hx : x ≠ 0) (a : Row F l) :
    (∑ U : Endo F, if trunc hl (U x) = a then uniform (Endo F) U else 0) =
      1 / (Fintype.card F : ℝ)^(2*l) := by
  have hs : Function.Surjective (fun U : Endo F ↦ trunc hl (U x)) := by
    intro a
    obtain ⟨z,rfl⟩ := trunc_surjective hl a
    obtain ⟨U,hU⟩ := interpolate_one hx z
    exact ⟨U,congrArg (trunc hl) hU⟩
  simpa only [row_card, Nat.cast_pow] using
    uniform_fiber _ hs (fun U V ↦ map_add (trunc hl) (U x) (V x)) a

theorem uniform_two_rows (hl : l ≤ 16) {x y : Planes F}
    (hx : x ≠ 0) (hy : ∀ t : F, y ≠ t • x) (a b : Row F l) :
    (∑ U : Endo F, if trunc hl (U x) = a ∧ trunc hl (U y) = b then uniform (Endo F) U else 0) =
      1 / (Fintype.card F : ℝ)^(4*l) := by
  let f := fun U : Endo F ↦ (trunc hl (U x), trunc hl (U y))
  have hs : Function.Surjective f := by
    rintro ⟨a,b⟩
    obtain ⟨v,rfl⟩ := trunc_surjective hl a
    obtain ⟨w,rfl⟩ := trunc_surjective hl b
    obtain ⟨U,hx',hy'⟩ := interpolate_two hx hy v w
    exact ⟨U, by simp [f,hx',hy']⟩
  have ha (U V : Endo F) : f (U+V) = f U + f V :=
    Prod.ext (map_add (trunc hl) (U x) (V x)) (map_add (trunc hl) (U y) (V y))
  have h := uniform_fiber f hs ha (a,b)
  rw [Fintype.card_prod,row_card,Nat.cast_mul,Nat.cast_pow,← pow_add,
    show 2*l+2*l=4*l by omega] at h
  simpa only [f,Prod.mk.injEq] using h

end
end Erdos66.Remote
end
end
end F117
section F118


/-! A uniform endomorphism is singular only if it kills at least p−1
nonzero vectors. This event can be discarded in the simultaneous draw. -/

section
open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Remote

variable {F : Type*} [Field F] [Fintype F]

def killed (U : Endo F) : Finset (Planes F) := (univ.erase 0).filter (fun x ↦ U x = 0)

theorem killed_lower {U : Endo F} (hu : ¬ Function.Injective U) :
    Fintype.card F - 1 ≤ (killed U).card := by
  obtain ⟨x,y,h,hne⟩ := Function.not_injective_iff.mp hu
  let z := x-y
  have hz : z ≠ 0 := sub_ne_zero.mpr hne
  have hu' : U z = 0 := by rw [show z=x-y from rfl, map_sub, h,sub_self]
  obtain ⟨f,hf⟩ := exists_functional hz
  have h' (t : F) : f (t • z) = t := by simp [hf]
  rw [← card_univ, ← card_erase_of_mem (mem_univ (0 : F))]
  refine card_le_card_of_injOn (fun t ↦ t • z) ?_ ?_
  · intro t ht
    have ht' := (mem_erase.mp ht).1
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_,mem_univ _⟩,?_⟩
    · exact fun he ↦ ht' ((h' t).symm.trans ((congrArg f he).trans (map_zero _)))
    · rw [map_smul,hu',smul_zero]
  · exact fun t _ u _ he ↦ (h' t).symm.trans ((congrArg f he).trans (h' u))

variable [Fintype (Endo F)]

theorem killed_mean :
    (∑ U : Endo F, uniform (Endo F) U * (killed U).card) ≤ 1 := by
  let S := (univ.erase 0 : Finset (Planes F))
  have h0 : (0 : ℝ) < (Fintype.card F : ℝ)^32 := by positivity
  simp only [killed,← sum_boole, mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  calc
    _ = ∑ _x ∈ S, 1 / (Fintype.card F : ℝ)^32 :=
      sum_congr rfl fun _ hx ↦ uniform_value (mem_erase.mp hx).1 0
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_one h0]
      have hs := card_le_card (erase_subset (0 : Planes F) univ)
      rw [card_univ,plane_card] at hs
      exact_mod_cast hs

theorem singular_probability (hp : 5 ≤ Fintype.card F) :
    eventMass univ (uniform (Endo F)) (fun U ↦ ¬ Function.Injective U) ≤ 1/4 := by
  refine uniform_markov (f := fun U : Endo F ↦ ((killed U).card : ℝ)) (x := 4)
    (fun _ ↦ Nat.cast_nonneg _) (by norm_num) ?_ (killed_mean.trans (by norm_num))
  intro U h
  exact_mod_cast (show 4 ≤ Fintype.card F - 1 by omega).trans (killed_lower h)

end Erdos66.Remote
end
end
end F118
section F119


/-! Weighted collisions and variance of the depth-four projection. -/

section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

section
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

def fiber (f : X → Y) (a : Y) : Finset X := univ.filter fun x ↦ f x = a

omit [Fintype Y] in
theorem mem_fiber {x : X} {a : Y} {f : X → Y} : x ∈ fiber f a ↔ f x = a := by
  simp [fiber]

def mass (w : X → ℝ) (S : Finset X) := ∑ x ∈ S, w x

def variance (w : X → ℝ) (f : X → Y) :=
  ∑ a, (mass w (fiber f a) - (∑ x, w x) / Fintype.card Y)^2

def pairs (w : X → ℝ) (f : X → Y) :=
  ∑ x, ∑ y, if f y = f x then w x * w y else 0

omit [Fintype X] in
theorem mass_nonneg {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (S : Finset X) :
    0 ≤ mass w S := sum_nonneg fun x _ ↦ hw x

theorem mass_fibers (w : X → ℝ) (f : X → Y) :
    (∑ a, mass w (fiber f a)) = ∑ x, w x :=
  sum_fiberwise univ f w

omit [Fintype X] in
theorem mass_mono {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) {S T : Finset X} (hs : S ⊆ T) :
    mass w S ≤ mass w T := sum_le_sum_of_subset_of_nonneg hs fun x _ _ ↦ hw x

omit [Fintype X] in
theorem mass_le_card {w : X → ℝ} {C : ℝ} (hw : ∀ x, w x ≤ C) (S : Finset X) :
    mass w S ≤ S.card * C := by
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun x _ ↦ hw x

theorem pairs_eq (w : X → ℝ) (f : X → Y) :
    pairs w f = ∑ a, (mass w (fiber f a))^2 := by
  calc
    _ = ∑ x, w x * mass w (fiber f (f x)) := by
      simp only [pairs,mass,fiber,mul_sum,sum_filter,mul_ite,mul_zero]
    _ = _ := by
      rw [← sum_fiberwise univ f]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [sq]
      conv_rhs => lhs; unfold mass
      rw [sum_mul]
      exact sum_congr rfl fun x hx ↦ by rw [(mem_filter.mp hx).2]

theorem variance_nonneg (w : X → ℝ) (f : X → Y) : 0 ≤ variance w f :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

theorem variance_eq [Nonempty Y] (w : X → ℝ) (f : X → Y) :
    variance w f = pairs w f - (∑ x, w x)^2 / Fintype.card Y := by
  have hy : (0 : ℝ) < Fintype.card Y := by positivity
  simp only [variance, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul,
    ← mul_sum, sum_const, card_univ, nsmul_eq_mul,mass_fibers, pairs_eq]
  field_simp
  ring

theorem mass_le_of_variance (w : X → ℝ) (f : X → Y) {B : ℝ}
    (hb : 0 ≤ B) (h : variance w f ≤ B^2) (a : Y) :
    mass w (fiber f a) ≤ (∑ x, w x) / Fintype.card Y + B := by
  have ha : (mass w (fiber f a) - (∑ x, w x) / Fintype.card Y)^2 ≤ B^2 :=
    (single_le_sum (f := fun a ↦ (mass w (fiber f a) - (∑ x, w x) / Fintype.card Y)^2)
      (fun _ _ ↦ sq_nonneg _) (mem_univ a)).trans h
  have ht := le_of_sq_le_sq ha hb
  linarith only [ht]

end

variable {F : Type*} [Field F] [Fintype F] [Fintype (Endo F)] {l : ℕ}

def project (hl : l ≤ 16) (U : Endo F) (x : Planes F) : Row F l := trunc hl (U x)

theorem project_collision (hl : l ≤ 16) {x y : Planes F} (h : y ≠ x) :
    (∑ U : Endo F, if project hl U y = project hl U x then uniform (Endo F) U else 0) =
      1 / (Fintype.card (Row F l) : ℝ) := by
  rw [row_card,Nat.cast_pow,← uniform_row hl (sub_ne_zero.mpr h) 0]
  refine sum_congr rfl fun U _ ↦ ?_
  by_cases he : trunc hl (U y) = trunc hl (U x) <;> simp [project,map_sub,sub_eq_zero,he]

theorem collision_mean (hl : l ≤ 16) (w : Planes F → ℝ) (x y : Planes F) :
    (∑ U : Endo F, uniform (Endo F) U *
      (if project hl U y = project hl U x then w x * w y else 0)) ≤
      (if y = x then w x ^ 2 else 0) + w x * w y / Fintype.card (Row F l) := by
  by_cases h : y = x
  · subst y
    simp only [↓reduceIte, ← sum_mul, uniform_sum, one_mul, ← sq]
    exact le_add_of_nonneg_right (by positivity)
  · rw [if_neg h,zero_add]
    calc
      _ = (∑ U : Endo F, if project hl U y = project hl U x then uniform (Endo F) U else 0)
          * (w x * w y) := by simp only [sum_mul,mul_ite,ite_mul,mul_zero,zero_mul]
      _ ≤ _ := by rw [project_collision hl h]; exact le_of_eq (by ring)

theorem pairs_mean (hl : l ≤ 16) (w : Planes F → ℝ) :
    (∑ U : Endo F, uniform (Endo F) U * pairs w (project hl U)) ≤
      (∑ x, w x ^ 2) + (∑ x, w x)^2 / Fintype.card (Row F l) := by
  simp only [pairs,mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ x, ∑ y, ((if y = x then w x ^ 2 else 0) + w x * w y / Fintype.card (Row F l)) := by
      refine sum_le_sum fun x _ ↦ ?_
      rw [sum_comm]
      exact sum_le_sum fun y _ ↦ collision_mean hl w x y
    _ = _ := by
      simp only [sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte,← sum_div,← mul_sum,← sum_mul]
      rw [sq]

theorem variance_mean (hl : l ≤ 16) (w : Planes F → ℝ) :
    (∑ U : Endo F, uniform (Endo F) U * variance w (project hl U)) ≤ ∑ x, w x ^ 2 := by
  simp only [variance_eq, mul_sub, sum_sub_distrib, ← sum_mul, uniform_sum, one_mul]
  exact sub_le_iff_le_add.mpr (pairs_mean hl w)

end Erdos66.Remote
end
end
end F119
section F120


/-! Ordered noncollinear triples. The local expression keeps the
off-line mass visible for the final depth thirteen argument. -/

section
open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Remote

theorem sum_le_big {X : Type*} {s t : Finset X} {f g : X → ℝ}
    (hst : s ⊆ t) (hg : ∀ x, 0 ≤ g x) (h : ∀ x ∈ s, f x ≤ g x) :
    ∑ x ∈ s, f x ≤ ∑ x ∈ t, g x :=
  (sum_le_sum h).trans (sum_le_sum_of_subset_of_nonneg hst (fun x _ _ ↦ hg x))

variable {F Y : Type*} [Field F] [Fintype F] {w : Planes F → ℝ}

def line (x y : Planes F) : Finset (Planes F) :=
  univ.image fun t : F ↦ x + t • (y-x)

theorem outside_line {x y z : Planes F} (hz : z ∉ line x y) :
    ∀ t : F, z-x ≠ t • (y-x) := by
  intro t h
  exact hz (mem_image.mpr ⟨t,mem_univ _,by rw [← h,add_sub_cancel]⟩)

def localTriples (w : Planes F → ℝ) (S : Finset (Planes F)) :=
  ∑ x ∈ S, w x * ∑ y ∈ S.erase x, w y * mass w (S \ line x y)

variable [DecidableEq Y]

def triple (w : Planes F → ℝ) (f : Planes F → Y) (x y z : Planes F) : ℝ :=
  if y ≠ x ∧ z ∉ line x y ∧ f y = f x ∧ f z = f x then w x * (w y * w z) else 0

def triples (w : Planes F → ℝ) (f : Planes F → Y) :=
  ∑ x, ∑ y, ∑ z, triple w f x y z

theorem triple_nonneg (hw : ∀ x, 0 ≤ w x) (f : Planes F → Y) (x y z : Planes F) :
    0 ≤ triple w f x y z := by
  unfold triple
  split_ifs
  · exact mul_nonneg (hw x) (mul_nonneg (hw y) (hw z))
  · exact le_rfl

theorem triples_nonneg (hw : ∀ x, 0 ≤ w x) (f : Planes F → Y) :
    0 ≤ triples w f := sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦
  sum_nonneg fun z _ ↦ triple_nonneg hw f x y z

theorem localTriples_le (hw : ∀ x, 0 ≤ w x) (f : Planes F → Y)
    (S : Finset (Planes F)) (h : ∀ x ∈ S, ∀ y ∈ S, f x = f y) :
    localTriples w S ≤ triples w f := by
  unfold triples localTriples mass
  simp only [mul_sum]
  refine sum_le_big (subset_univ _) (fun x ↦ sum_nonneg fun y _ ↦
    sum_nonneg fun z _ ↦ triple_nonneg hw f x y z) fun x hx ↦ ?_
  refine sum_le_big (subset_univ _) (fun y ↦ sum_nonneg fun z _ ↦
    triple_nonneg hw f x y z) fun y hy ↦ ?_
  refine sum_le_big (subset_univ _) (triple_nonneg hw f x y) fun z hz ↦ ?_
  obtain ⟨hy',hy''⟩ := mem_erase.mp hy
  obtain ⟨hz',hz''⟩ := mem_sdiff.mp hz
  simp [triple,hy',hz'',h y hy'' x hx,h z hz' x hx]

variable [Fintype (Endo F)] {l : ℕ}

theorem triple_projection (hl : l ≤ 16) {x y z : Planes F}
    (hy : y ≠ x) (hz : z ∉ line x y) :
    (∑ U : Endo F, if project hl U y = project hl U x ∧ project hl U z = project hl U x
      then uniform (Endo F) U else 0) = 1 / (Fintype.card F : ℝ)^(4*l) := by
  rw [← uniform_two_rows hl (sub_ne_zero.mpr hy) (outside_line hz) 0 0]
  refine sum_congr rfl fun U _ ↦ ?_
  by_cases h₁ : trunc hl (U y) = trunc hl (U x) <;>
    by_cases h₂ : trunc hl (U z) = trunc hl (U x) <;>
    simp [project,map_sub,sub_eq_zero,h₁,h₂]

theorem triple_mean (hl : l ≤ 16) (hw : ∀ x, 0 ≤ w x) (x y z : Planes F) :
    (∑ U : Endo F, uniform (Endo F) U * triple w (project hl U) x y z) ≤
      w x * (w y * w z) / (Fintype.card F : ℝ)^(4*l) := by
  have h0 := div_nonneg (mul_nonneg (hw x) (mul_nonneg (hw y) (hw z)))
    (show (0 : ℝ) ≤ (Fintype.card F : ℝ)^(4*l) by positivity)
  by_cases hy : y = x
  · subst y
    simp [triple,h0]
  by_cases hz : z ∈ line x y
  · simp [triple,hz,h0]
  apply le_of_eq
  calc
    _ = (∑ U : Endo F, if project hl U y = project hl U x ∧ project hl U z = project hl U x
          then uniform (Endo F) U else 0) * (w x * (w y * w z)) := by
        simp only [triple,ne_eq,hy,hz,not_false_eq_true,true_and, sum_mul,mul_ite,ite_mul,
          zero_mul,mul_zero]
    _ = _ := by rw [triple_projection hl hy hz]; ring

theorem triples_mean (hl : l ≤ 16) (hw : ∀ x, 0 ≤ w x) :
    (∑ U : Endo F, uniform (Endo F) U * triples w (project hl U)) ≤
      (∑ x, w x)^3 / (Fintype.card F : ℝ)^(4*l) := by
  simp only [triples,mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ x, ∑ y, ∑ z, w x * (w y * w z) / (Fintype.card F : ℝ)^(4*l) := by
      refine sum_le_sum fun x _ ↦ ?_
      rw [sum_comm]
      refine sum_le_sum fun y _ ↦ ?_
      rw [sum_comm]
      exact sum_le_sum fun z _ ↦ triple_mean hl hw x y z
    _ = _ := by simp only [← sum_div,← mul_sum,← sum_mul]; ring

end Erdos66.Remote
end
end
end F120
section F121


/-! Recover a mass bound from the number of noncollinear triples. At
depth thirteen the sharper alternative retains a single affine line. -/

section

open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Remote

variable {F : Type*} [Field F] [Fintype F] {w : Planes F → ℝ}
    {S : Finset (Planes F)} {C b : ℝ}

theorem mass_split {X : Type*} [DecidableEq X] (w : X → ℝ) (S T : Finset X) :
    mass w (S ∩ T) + mass w (S \ T) = mass w S :=
  sum_inter_add_sum_sdiff S T w

theorem off_line (hc : 0 ≤ C) (hw : ∀ x, w x ≤ C) (S : Finset (Planes F)) (x y : Planes F) :
    mass w S - C*Fintype.card F ≤ mass w (S \ line x y) := by
  have hc' : (S ∩ line x y).card ≤ Fintype.card F :=
    (card_le_card inter_subset_right).trans (card_image_le.trans_eq card_univ)
  have h := (mass_le_card hw (S ∩ line x y)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc') hc)
  linarith only [mass_split w S (line x y),h]

theorem localTriples_lower (h0 : ∀ x, 0 ≤ w x) (hw : ∀ x, w x ≤ C) (hb : 0 ≤ b)
    (hoff : ∀ x ∈ S, ∀ y ∈ S, y ≠ x → b ≤ mass w (S \ line x y)) :
    mass w S * (mass w S-C) * b ≤ localTriples w S := by
  rw [mul_assoc]
  calc
    _ = ∑ x ∈ S, w x * ((mass w S-C)*b) := sum_mul S w _
    _ ≤ _ := by
      refine sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left ?_ (h0 x)
      have h : mass w S - C ≤ mass w (S.erase x) := by
        unfold mass
        linarith only [sum_erase_add S w hx, hw x]
      apply (mul_le_mul_of_nonneg_right h hb).trans
      rw [mass,sum_mul]
      exact sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left
        (hoff x hx y (mem_erase.mp hy).2 (mem_erase.mp hy).1) (h0 y)

theorem localTriples_cubic (hc : 0 ≤ C) (h0 : ∀ x, 0 ≤ w x) (hw : ∀ x, w x ≤ C)
    (h : 2*C*Fintype.card F ≤ mass w S) :
    (mass w S)^3 ≤ 4*localTriples w S := by
  have h1 : C ≤ C * Fintype.card F :=
    le_mul_of_one_le_right hc (by exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := F)))
  have hm := mass_nonneg h0 S
  have h2 : mass w S / 2 ≤ mass w S - C := by linarith
  have h3 : mass w S / 2 ≤ mass w S - C * Fintype.card F := by linarith
  have ht := localTriples_lower h0 hw (div_nonneg hm (show (0 : ℝ) ≤ 2 by norm_num))
    (fun x _ y _ _ ↦ h3.trans (off_line hc hw S x y))
  have ht' := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hm)
    (div_nonneg hm (by norm_num))).trans ht
  linarith only [ht']

theorem mass_of_localTriples (hc : 0 ≤ C) (h0 : ∀ x, 0 ≤ w x) (hw : ∀ x, w x ≤ C)
    (hb : 2*C*Fintype.card F ≤ b) (ht : 4*localTriples w S ≤ b^3) : mass w S ≤ b := by
  by_contra! h
  have hb' : 0 ≤ b := (by positivity : (0 : ℝ) ≤ 2*C*Fintype.card F).trans hb
  exact not_lt_of_ge ((localTriples_cubic hc h0 hw (hb.trans h.le)).trans ht)
    (pow_lt_pow_left₀ h hb' (by decide))

/-- In the second alternative the two points are distinct and belong to the
same fiber. This ensures that the varying coordinate is a remaining one. -/
theorem line_alternative (hc : 0 ≤ C) (h0 : ∀ x, 0 ≤ w x) (hw : ∀ x, w x ≤ C)
    (ht : localTriples w S ≤ 1) :
    mass w S ≤ 2*C+2 ∨ ∃ x ∈ S, ∃ y ∈ S, y ≠ x ∧ mass w (S \ line x y) ≤ 1 := by
  by_contra! h
  have ht' := (localTriples_lower h0 hw zero_le_one
    (fun x hx y hy hne ↦ (h.2 x hx y hy hne).le)).trans ht
  have h1 : 1 < mass w S := by linarith only [h.1,hc]
  have h2 : 1 < mass w S - C := by linarith only [h.1,hc]
  have h3 := mul_lt_mul_of_pos_right h1 (zero_lt_one.trans h2)
  linarith only [ht',h2,h3]

end Erdos66.Remote
end
end
end F121
section F122


/-! Simultaneous choice of a nonsingular map for every old weight.
For the uniform law on all linear maps a single and a double independent
difference have exact prefix probabilities. Singularity costs at most 1/4. -/

section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

def height (p : ℝ) := 1 + log p

def multiplier (p : ℝ) := 16 * (height p)^6

def depths : Finset (Fin 17) := {7,8,9,11,13}

theorem depths_card : depths.card = 5 := by decide

theorem height_one {p : ℝ} (hp : 1 ≤ p) : 1 ≤ height p :=
  le_add_of_nonneg_right (log_nonneg hp)

theorem multiplier_pos {p : ℝ} (hp : 1 ≤ p) : 0 < multiplier p := by
  have h := zero_lt_one.trans_le (height_one hp)
  unfold multiplier
  positivity

variable {F J : Type*} [Field F] [Fintype F] {C : ℝ}

structure WeightBound (w : Planes F → ℝ) (C : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ w x
  point : ∀ x, w x ≤ C
  total : (∑ x, w x) ≤ C * (Fintype.card F : ℝ)^16

def varianceLimit (C p : ℝ) := multiplier p * (C^2 * p^16)

def tripleLimit (C p : ℝ) (l : ℕ) := multiplier p * ((C*p^16)^3 / p^(4*l))

def GoodMap (w : Planes F → ℝ) (C : ℝ) (U : Endo F) : Prop :=
  variance w (project (l := 4) (by decide) U) ≤ varianceLimit C (Fintype.card F) ∧
  ∀ i ∈ depths, triples w (project (Nat.le_of_lt_succ i.isLt) U) ≤
    tripleLimit C (Fintype.card F) i.val

variable {w : Planes F → ℝ}

omit [Field F] in
theorem WeightBound.squares (h : WeightBound w C) (hc : 0 ≤ C) :
    (∑ x, w x ^ 2) ≤ C^2 * (Fintype.card F : ℝ)^16 := by
  calc
    _ ≤ ∑ x, C * w x := sum_le_sum fun x _ ↦ by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (h.point x) (h.nonneg x)
    _ ≤ _ := by
      rw [← mul_sum,sq,mul_assoc]
      exact mul_le_mul_of_nonneg_left h.total hc

section
variable [Fintype (Endo F)]

theorem bad_variance (h : WeightBound w C) (hc : 0 < C) :
    eventMass univ (uniform (Endo F)) (fun U ↦ ¬ variance w (project (l := 4) (by decide) U) ≤
      varianceLimit C (Fintype.card F)) ≤ 1 / multiplier (Fintype.card F) := by
  have hm := multiplier_pos (p := (Fintype.card F : ℝ))
    (by exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := F)))
  refine uniform_markov (f := fun U ↦ variance w (project (l := 4) (by decide) U))
    (x := varianceLimit C (Fintype.card F)) (fun U ↦ variance_nonneg _ _)
    (by unfold varianceLimit; positivity) (fun _ h ↦ (lt_of_not_ge h).le) ?_
  rw [varianceLimit,← mul_assoc,one_div,inv_mul_cancel₀ hm.ne',one_mul]
  exact (variance_mean _ w).trans (h.squares hc.le)

theorem bad_triples (h : WeightBound w C) (hc : 0 < C) (i : Fin 17) :
    eventMass univ (uniform (Endo F)) (fun U ↦ ¬ triples w (project (Nat.le_of_lt_succ i.isLt) U) ≤
      tripleLimit C (Fintype.card F) i.val) ≤ 1 / multiplier (Fintype.card F) := by
  have hm := multiplier_pos (p := (Fintype.card F : ℝ))
    (by exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := F)))
  refine uniform_markov (f := fun U ↦ triples w (project (Nat.le_of_lt_succ i.isLt) U))
    (x := tripleLimit C (Fintype.card F) i.val) (fun _ ↦ triples_nonneg h.nonneg _)
    (by unfold tripleLimit; positivity) (fun _ h ↦ (lt_of_not_ge h).le) ?_
  rw [tripleLimit,← mul_assoc,one_div,inv_mul_cancel₀ hm.ne',one_mul]
  exact (triples_mean _ h.nonneg).trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (sum_nonneg fun x _ ↦ h.nonneg x) h.total _) (by positivity))

theorem bad_map (h : WeightBound w C) (hc : 0 < C) :
    eventMass univ (uniform (Endo F)) (fun U ↦ ¬GoodMap w C U) ≤
      6 / multiplier (Fintype.card F) := by
  let E := fun U : Endo F ↦ ¬ variance w (project (l := 4) (by decide) U) ≤
    varianceLimit C (Fintype.card F)
  let L := fun (i : Fin 17) (U : Endo F) ↦ ¬ triples w (project (Nat.le_of_lt_succ i.isLt) U) ≤
    tripleLimit C (Fintype.card F) i.val
  let W := uniform (Endo F)
  have hw : ∀ U ∈ univ, 0 ≤ W U := fun U _ ↦ uniform_nonneg U
  calc
    _ ≤ eventMass univ W (fun U ↦ E U ∨ ∃ i ∈ depths, L i U) := by
      refine eventMass_mono hw fun U _ hu ↦ ?_
      by_cases he : E U
      · exact Or.inl he
      · right
        by_contra! h'
        exact hu ⟨not_not.mp he, fun i hi ↦ not_not.mp (h' i hi)⟩
    _ ≤ eventMass univ W E + ∑ i ∈ depths, eventMass univ W (L i) :=
      (eventMass_or hw E _).trans (add_le_add le_rfl (eventMass_union_bound hw depths L))
    _ ≤ 1 / multiplier (Fintype.card F) + ∑ _i ∈ depths, 1 / multiplier (Fintype.card F) :=
      add_le_add (bad_variance h hc) (sum_le_sum fun i _ ↦ bad_triples h hc i)
    _ = _ := by rw [sum_const,depths_card,nsmul_eq_mul,Nat.cast_ofNat]; ring

end

theorem map_union {S : Finset J} {p : ℝ} (hp : 1 ≤ p) (hs : (S.card : ℝ) ≤ (log p)^6) :
    1/4 + S.card * (6 / multiplier p) < 1 := by
  have ht : 0 < height p := zero_lt_one.trans_le (height_one hp)
  have hs' := hs.trans (pow_le_pow_left₀ (log_nonneg hp)
    (show log p ≤ height p by unfold height; linarith) 6)
  have h : (S.card : ℝ) * (6 / multiplier p) ≤ 6 / 16 := by
    unfold multiplier
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hs']
  linarith

theorem choose_linear (hp : 5 ≤ Fintype.card F) (hc : 1 ≤ C)
    {S : Finset J} {W : J → Planes F → ℝ} (hs : (S.card : ℝ) ≤ (log (Fintype.card F))^6)
    (hw : ∀ j ∈ S, WeightBound (W j) C) :
    ∃ U : Planes F ≃ₗ[F] Planes F, ∀ j ∈ S, GoodMap (W j) C U.toLinearMap := by
  let : Fintype (Endo F) := Fintype.ofInjective (fun U : Endo F ↦ (U : Planes F → Planes F))
    (fun _ _ h ↦ LinearMap.ext fun x ↦ congrFun h x)
  let E := fun U : Endo F ↦ ¬ Function.Injective U
  let L := fun j (U : Endo F) ↦ ¬GoodMap (W j) C U
  let u := uniform (Endo F)
  have hu : ∀ U ∈ univ, 0 ≤ u U := fun U _ ↦ uniform_nonneg U
  have hb : eventMass univ u (fun U ↦ E U ∨ ∃ j ∈ S, L j U) < 1 := by
    refine lt_of_le_of_lt (eventMass_or hu E _) ?_
    refine lt_of_le_of_lt (add_le_add (singular_probability hp)
      ((eventMass_union_bound hu S L).trans
        (sum_le_sum fun j hj ↦ bad_map (hw j hj) (zero_lt_one.trans_le hc)))) ?_
    rw [sum_const,nsmul_eq_mul]
    exact map_union (by exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := F))) hs
  obtain ⟨U,hU⟩ := uniform_exists hb
  have h : Function.Injective U := not_not.mp fun h ↦ hU (Or.inl h)
  exact ⟨LinearEquiv.ofBijective U ⟨h,Finite.injective_iff_surjective.mp h⟩,
    fun j hj ↦ not_not.mp fun hj' ↦ hU (Or.inr ⟨j,hj,hj'⟩)⟩

end Erdos66.Remote
end
end
end F122
section F123


/-! Bounds for the masses of the rows in the projection table. They hold
for every translation and use the same selected linear map. -/

section
open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Erdos66.Remote

theorem height_le {p : ℝ} (hp : 0 < p) : height p ≤ p := by
  unfold height
  linarith only [log_le_sub_one_of_pos hp]

theorem triple_scalar {p C : ℝ} (hp : 1 ≤ p) (hc : 0 ≤ C) {l k : ℕ}
    (hk : 1 ≤ k) (he : 48 ≤ 4*l + 3*k) :
    2*C*p ≤ 4*C*height p^2*p^k ∧
    4*tripleLimit C p l ≤ (4*C*height p^2*p^k)^3 := by
  have hp' := zero_lt_one.trans_le hp
  have hh := height_one hp
  constructor
  · have h1 := pow_le_pow_right₀ hp hk
    rw [pow_one] at h1
    have h2 : 2*C ≤ 4*C*height p^2 :=
      (show 2*C ≤ 4*C by linarith only [hc]).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hh))
    exact mul_le_mul h2 h1 hp'.le (by positivity)
  · unfold tripleLimit multiplier
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    calc
      _ = 64 * C^3 * height p^6 * p^48 := by ring
      _ ≤ 64 * C^3 * height p^6 * p^(4*l+3*k) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp he) (by positivity)
      _ = _ := by rw [pow_add,pow_mul p 3 k,← pow_mul, Nat.mul_comm 3 k,pow_mul]; ring

theorem triple_final {p C : ℝ} (hp : 0 < p) (h : 16*C^3*(height p)^6 ≤ p^4) :
    tripleLimit C p 13 ≤ 1 := by
  unfold tripleLimit multiplier
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  calc
    _ = (16*C^3*(height p)^6)*p^48 := by ring
    _ ≤ p^4*p^48 := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

theorem eventually_triple_final {C : ℝ} (hc : 1 ≤ C) :
    ∀ᶠ p : ℝ in atTop, tripleLimit C p 13 ≤ 1 := by
  have hc' := zero_lt_one.trans_le hc
  have hl := (isLittleO_log_rpow_rpow_atTop ((6 : ℕ) : ℝ) (s := (4 : ℕ))
    (by norm_num)).def (show (0 : ℝ) < 1/(1024*C^3) by positivity)
  filter_upwards [hl, tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (0 : ℝ)] with p h h1 hp
  have h2 : height p ≤ 2*log p := by unfold height; linarith
  have h3 : 0 ≤ height p := by unfold height; linarith
  rw [Real.rpow_natCast,Real.rpow_natCast,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)] at h
  apply triple_final hp
  calc
    _ ≤ 16*C^3*(2*log p)^6 := by gcongr
    _ = 1024*C^3*(log p)^6 := by ring
    _ ≤ 1024*C^3*(1/(1024*C^3)*p^4) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

variable {F : Type*} [Field F] [Fintype F] {w : Planes F → ℝ}
    {U : Endo F} {C : ℝ} {l : ℕ}

def cell (hl : l ≤ 16) (U : Endo F) (v : Planes F) (a : Row F l) : Finset (Planes F) :=
  fiber (fun x ↦ project hl U (v-x)) a

theorem cell_eq (hl : l ≤ 16) (U : Endo F) (v : Planes F) (a : Row F l) :
    cell hl U v a = fiber (project hl U) (project hl U v - a) := by
  ext x
  simp only [cell,mem_fiber,project,map_sub]
  constructor
  · intro he
    rw [← he,sub_sub_cancel]
  · intro he
    rw [he,sub_sub_cancel]

theorem mem_cell {hl : l ≤ 16} {v x : Planes F} {a : Row F l} :
    x ∈ cell hl U v a ↔ trunc hl (U (v-x)) = a := mem_fiber

theorem GoodMap.four (h : GoodMap w C U) (hc : 1 ≤ C) (hw : WeightBound w C)
    (v : Planes F) (a : Row F 4) :
    mass w (cell (by decide) U v a) ≤
      5*C*height (Fintype.card F)^3 * (Fintype.card F : ℝ)^8 := by
  let p := (Fintype.card F : ℝ)
  have hp : 1 ≤ p := by unfold p; exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := F))
  have hp' := zero_lt_one.trans_le hp
  have hH := height_one hp
  have hB : varianceLimit C p = (4*C*height p^3*p^8)^2 := by
    unfold varianceLimit multiplier
    ring
  have h' := h.1
  rw [← show p = (Fintype.card F : ℝ) by rfl,hB] at h'
  rw [cell_eq]
  refine (mass_le_of_variance _ _ (by positivity) h' _).trans ?_
  rw [row_card,Nat.cast_pow]
  have hm : (∑ x, w x) / p^(2*4) ≤ C*p^8 := by
    rw [div_le_iff₀ (by positivity)]
    exact hw.total.trans_eq (by change C*p^16 = C*p^8*p^(2*4); ring)
  have hb := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
    (zero_le_one.trans hc) (one_le_pow₀ hH (n := 3))) (pow_nonneg hp'.le 8)
  change _ + 4*C*height p^3*p^8 ≤ 5*C*height p^3*p^8
  linarith only [hm,hb]

theorem GoodMap.local_le (h : GoodMap w C U) (hw : WeightBound w C)
    {i : Fin 17} (hi : i ∈ depths) (v : Planes F) (a : Row F i.val) :
    localTriples w (cell (Nat.le_of_lt_succ i.isLt) U v a) ≤
      tripleLimit C (Fintype.card F) i.val := by
  rw [cell_eq]
  refine le_trans (localTriples_le hw.nonneg _ _ ?_) (h.2 i hi)
  exact fun _ hx _ hy ↦ (mem_fiber.mp hx).trans (mem_fiber.mp hy).symm

theorem GoodMap.middle (h : GoodMap w C U) (hc : 1 ≤ C) (hw : WeightBound w C)
    {i : Fin 17} (hi : i ∈ depths) {k : ℕ} (hk : 1 ≤ k)
    (he : 48 ≤ 4*i.val+3*k) (v : Planes F) (a : Row F i.val) :
    mass w (cell (Nat.le_of_lt_succ i.isLt) U v a) ≤
      4*C*height (Fintype.card F)^2 * (Fintype.card F : ℝ)^k := by
  have hp : (1 : ℝ) ≤ Fintype.card F := by
    exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := F))
  obtain ⟨h1,h2⟩ := triple_scalar hp (zero_le_one.trans hc) hk he
  exact mass_of_localTriples (zero_le_one.trans hc) hw.nonneg hw.point h1
    ((mul_le_mul_of_nonneg_left (h.local_le hw hi v a) (by norm_num)).trans h2)

end Erdos66.Remote
end
end
end F123
section F124


/-! A stage of the projection table uses s independent new plane shifts
for each prefix of length l. The same s shifts serve all its continuations. -/

section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

abbrev Tests (F : Type*) := Fin 16 → Finset (F × F)

variable {F : Type*} {l s : ℕ} {C : ℝ}

theorem box_card {X : Type*} (B : Fin l → Finset X) (hb : ∀ i, ((B i).card : ℝ) ≤ C) :
    ((Fintype.piFinset B).card : ℝ) ≤ C^l := by
  rw [Fintype.card_piFinset,Nat.cast_prod]
  calc
    _ ≤ ∏ _i : Fin l, C := Finset.prod_le_prod (fun _ _ ↦ Nat.cast_nonneg _) (fun i _ ↦ hb i)
    _ = _ := by rw [prod_const,card_univ,Fintype.card_fin]

theorem start_le (h : l+s ≤ 16) : l ≤ 16 := by omega

def index (h : l+s ≤ 16) (j : Fin s) : Fin 16 := ⟨l+j.val,by omega⟩

variable [Field F]

def passes (D : Tests F) (f : Shifts F) (l : ℕ) (z : Planes F) : Prop :=
  ∀ i : Fin 16, i.val < l → z i - f i z ∈ D i

def window (h : l+s ≤ 16) (D : Tests F) (z : Planes F) (k : Row F s) : Prop :=
  ∀ j : Fin s, z (index h j) - k j ∈ D (index h j)

def patch (h : l+s ≤ 16) (f : Shifts F) (g : Row F l → Row F s) : Shifts F :=
  fun i z ↦ if hi : l ≤ i.val ∧ i.val < l+s then
    g (trunc (start_le h) z) ⟨i.val-l,by omega⟩ else f i z

theorem patch_prefix (h : l+s ≤ 16) {f : Shifts F} (hf : PrefixShift f)
    (g : Row F l → Row F s) : PrefixShift (patch h f g) := by
  intro i x y hxy
  unfold patch
  split_ifs with hi
  · have ht := (trunc_eq_iff (start_le h) x y).mpr
      (fun j hj ↦ hxy j (hj.trans_le hi.1))
    rw [ht]
  · exact hf i x y hxy

theorem patch_passes {h : l+s ≤ 16} {f : Shifts F} {g : Row F l → Row F s}
    {D : Tests F} {z : Planes F} (hp : passes D (patch h f g) (l+s) z) :
    passes D f l z ∧ window h D z (g (trunc (start_le h) z)) := by
  constructor
  · intro i hi
    have hx := hp i (by omega)
    simpa [patch,not_le.mpr hi] using hx
  · intro j
    have hx := hp (index h j) (show l+j.val < l+s from Nat.add_lt_add_left j.isLt l)
    simpa [patch,index,j.isLt] using hx

variable [Fintype F] {D : Tests F} {U : Endo F} {w : Planes F → ℝ}

def live (D : Tests F) (f : Shifts F) (l : ℕ) (U : Endo F) (v : Planes F) :=
  univ.filter fun x ↦ passes D f l (U (v-x))

def prefixKey (h : l+s ≤ 16) (U : Endo F) (v x : Planes F) :=
  trunc (start_le h) (U (v-x))

def rowPart (h : l+s ≤ 16) (D : Tests F) (U : Endo F) (v : Planes F)
    (S : Finset (Planes F)) (a : Row F l) (k : Row F s) :=
  (S.filter fun x ↦ prefixKey h U v x = a).filter fun x ↦ window h D (U (v-x)) k

theorem rowPart_cell (h : l+s ≤ 16) (D : Tests F) (U : Endo F) (v : Planes F)
    (S : Finset (Planes F)) (a : Row F l) (k : Row F s) :
    rowPart h D U v S a k ⊆ cell (start_le h) U v a :=
  fun _ hx ↦ mem_cell.mpr (mem_filter.mp (mem_filter.mp hx).1).2

theorem live_le_rows (h : l+s ≤ 16) (D : Tests F) (f : Shifts F)
    (g : Row F l → Row F s) (U : Endo F) (v : Planes F) (hw : ∀ x, 0 ≤ w x) :
    mass w (live D (patch h f g) (l+s) U v) ≤
      ∑ a, mass w (rowPart h D U v (live D f l U v) a (g a)) := by
  let S := (live D f l U v).filter fun x ↦ window h D (U (v-x)) (g (prefixKey h U v x))
  have hs : live D (patch h f g) (l+s) U v ⊆ S := by
    intro x hx
    obtain ⟨h1,h2⟩ := patch_passes (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h1⟩,h2⟩
  apply (mass_mono hw hs).trans
  unfold mass
  rw [← sum_fiberwise S (prefixKey h U v)]
  refine sum_le_sum fun a _ ↦ sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ ↦ hw x)
  intro x hx
  obtain ⟨hx',he⟩ := mem_filter.mp hx
  obtain ⟨hx'',ht⟩ := mem_filter.mp hx'
  rw [he] at ht
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx'',he⟩,ht⟩

theorem window_card (h : l+s ≤ 16)
    (hd : ∀ i, ((D i).card : ℝ) ≤ C * Fintype.card F) (z : Planes F) :
    ((univ.filter (window h D z)).card : ℝ) ≤ (C * Fintype.card F)^s := by
  let B := fun j : Fin s ↦ D (index h j)
  refine (Nat.cast_le.mpr (card_le_card_of_injOn
    (fun k : Row F s ↦ fun j ↦ z (index h j) - k j) ?_ ?_)).trans (box_card B (fun _ ↦ hd _))
  · exact fun _ hk ↦ Fintype.mem_piFinset.mpr (mem_filter.mp hk).2
  · exact fun _ _ _ _ he ↦ funext fun j ↦ by simpa using congrFun he j

theorem window_sum (h : l+s ≤ 16) (hd : ∀ i, ((D i).card : ℝ) ≤ C * Fintype.card F)
    (hw : ∀ x, 0 ≤ w x) (U : Endo F) (v : Planes F) (S : Finset (Planes F)) :
    (∑ k, mass w (S.filter fun x ↦ window h D (U (v-x)) k)) ≤
      (C * Fintype.card F)^s * mass w S := by
  unfold mass
  simp only [sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (window_card h hd _) (hw x)

theorem row_mean (h : l+s ≤ 16) (hd : ∀ i, ((D i).card : ℝ) ≤ C * Fintype.card F)
    (hw : ∀ x, 0 ≤ w x) (U : Endo F) (v : Planes F) (S : Finset (Planes F)) :
    (∑ a, (∑ k, mass w (rowPart h D U v S a k)) / Fintype.card (Row F s)) ≤
      (C / Fintype.card F)^s * mass w S := by
  rw [← sum_div]
  calc
    _ ≤ (∑ a, (C * Fintype.card F)^s * mass w
        (S.filter fun x ↦ prefixKey h U v x = a)) / Fintype.card (Row F s) :=
      div_le_div_of_nonneg_right (sum_le_sum fun _ _ ↦ window_sum h hd hw U v _) (by positivity)
    _ = _ := by
      rw [← mul_sum]
      unfold mass
      rw [sum_fiberwise,row_card,Nat.cast_pow,Nat.mul_comm 2 s,pow_mul,div_pow,mul_pow]
      have hp : (0 : ℝ) < (Fintype.card F : ℝ)^s := by positivity
      field_simp

end Erdos66.Remote
end
end
end F124
section F125


/-! The zero shifts at the first four planes and the affine-line bound
at the last three planes. -/

section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

variable {F : Type*} [Field F] [Fintype F] {D : Tests F} {w : Planes F → ℝ}
    {U : Endo F} {C : ℝ} {l s : ℕ}

def SparseLines (D : Tests F) (C : ℝ) : Prop :=
  ∀ i, ∀ a b : F × F, b ≠ 0 →
    ((univ.filter fun t : F ↦ a + t • b ∈ D i).card : ℝ) ≤ C

theorem initial_mass (h : GoodMap w C U) (hc : 1 ≤ C) (hw : WeightBound w C)
    (hd : ∀ i, ((D i).card : ℝ) ≤ C * Fintype.card F) (v : Planes F) :
    mass w (live D 0 4 U v) ≤ 5*C^5*height (Fintype.card F)^3 * (Fintype.card F : ℝ)^12 := by
  let p := (Fintype.card F : ℝ)
  have hp : 1 ≤ p := by unfold p; exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := F))
  have hh := height_one hp
  let B := fun i : Fin 4 ↦ D (i.castLE (by decide))
  let f := fun x ↦ project (l := 4) (by decide) U (v-x)
  have hs : live D 0 4 U v ⊆ univ.filter (fun x ↦ f x ∈ Fintype.piFinset B) := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
    have ha := (mem_filter.mp hx).2 (i.castLE (by decide)) i.isLt
    simpa [B,f,project,trunc_apply] using ha
  apply (mass_mono hw.nonneg hs).trans
  unfold mass
  rw [← sum_fiberwise_eq_sum_filter]
  calc
    _ ≤ ∑ _a ∈ Fintype.piFinset B, 5*C*height p^3*p^8 :=
      sum_le_sum fun a _ ↦ h.four hc hw v a
    _ ≤ (C*p)^4 * (5*C*height p^3*p^8) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (box_card B fun i ↦ hd _) (by positivity)
    _ = 5*C^5*height p^3*p^12 := by ring

omit [Fintype F] in
theorem remaining_plane (h : l+s = 16) (hu : Function.Injective U) {x y v : Planes F}
    (hne : y ≠ x)
    (he : prefixKey h.le U v x = prefixKey h.le U v y) :
    ∃ j : Fin s, U (y-x) (index h.le j) ≠ 0 := by
  have hne' : U (y-x) ≠ 0 := by
    rw [map_sub]
    exact sub_ne_zero.mpr (hu.ne hne)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne'
  have hli : l ≤ i.val := by
    by_contra! hl
    have hp := (trunc_eq_iff (start_le h.le) _ _).mp he i hl
    simp only [map_sub,Pi.sub_apply] at hp
    apply hi
    rw [map_sub,Pi.sub_apply]
    change U y i - U x i = 0
    exact sub_eq_zero.mpr (by simpa using hp.symm)
  let j : Fin s := ⟨i.val-l,by omega⟩
  have hij : index h.le j = i := Fin.ext (Nat.add_sub_of_le hli)
  exact ⟨j, by rw [hij]; exact hi⟩

theorem selected_line {h : l+s ≤ 16} {v x y : Planes F} {k : Row F s}
    {S : Finset (Planes F)} (hd : SparseLines D C)
    (hs : ∀ z ∈ S, window h D (U (v-z)) k)
    (j : Fin s) (hj : U (y-x) (index h j) ≠ 0) :
    ((S ∩ line x y).card : ℝ) ≤ C := by
  let i := index h j
  let a := U (v-x) i - k j
  let b := -U (y-x) i
  let T := univ.filter fun t : F ↦ a + t • b ∈ D i
  have hsub : S ∩ line x y ⊆ T.image (fun t ↦ x + t • (y-x)) := by
    intro z hz
    obtain ⟨hz',hz''⟩ := mem_inter.mp hz
    obtain ⟨t,_,rfl⟩ := mem_image.mp hz''
    refine mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    have he : a + t • b = U (v-(x+t • (y-x))) i - k j := by
      unfold a b
      rw [smul_neg, ← sub_eq_add_neg, sub_right_comm,sub_add_eq_sub_sub,
        map_sub U (v-x) (t • (y-x)),map_smul,Pi.sub_apply,Pi.smul_apply]
    rw [he]
    exact hs _ hz' j
  exact (Nat.cast_le.mpr ((card_le_card hsub).trans card_image_le)).trans
    (hd i a b (neg_ne_zero.mpr hj))

theorem final_row (h : GoodMap w C U) (hc : 1 ≤ C) (hw : WeightBound w C)
    (hu : Function.Injective U) (hd : SparseLines D C)
    (ht : tripleLimit C (Fintype.card F) 13 ≤ 1)
    (v : Planes F) (S : Finset (Planes F)) (a : Row F 13) (k : Row F 3) :
    mass w (rowPart (by decide) D U v S a k) ≤ 4*C^2 := by
  let T := rowPart (by decide) D U v S a k
  have he : ∀ x ∈ T, prefixKey (l := 13) (s := 3) (by decide) U v x = a :=
    fun _ hx ↦ (mem_filter.mp (mem_filter.mp hx).1).2
  have he' : ∀ x ∈ T, ∀ y ∈ T,
      project (l := 13) (by decide) U x = project (l := 13) (by decide) U y := by
    intro x hx y hy
    have hxy := (he x hx).trans (he y hy).symm
    simp only [prefixKey,map_sub,sub_right_inj] at hxy
    exact hxy
  have hT : localTriples w T ≤ 1 := (localTriples_le hw.nonneg _ T he').trans
    ((h.2 (13 : Fin 17) (by decide)).trans ht)
  have hc0 := zero_le_one.trans hc
  have hc2 := le_self_pow₀ hc (show 2 ≠ 0 by decide)
  rcases line_alternative hc0 hw.nonneg hw.point hT with h' | ⟨x,hx,y,hy,hne,ho⟩
  · exact h'.trans (by linarith only [hc,hc2])
  obtain ⟨j,hj⟩ := remaining_plane (l := 13) (s := 3) rfl hu hne ((he x hx).trans (he y hy).symm)
  have hl := selected_line (S := T) (v := v) (k := k) hd
    (fun _ hz ↦ (mem_filter.mp hz).2) j hj
  have hL := (mass_le_card hw.point (T ∩ line x y)).trans (mul_le_mul_of_nonneg_right hl hc0)
  change mass w T ≤ 4*C^2
  rw [← mass_split w T (line x y)]
  linarith only [hL,ho,hc,hc2]

end Erdos66.Remote
end
end
end F125
section F126


/-! One simultaneous step of the projection table. The event family
consists of all old weights paired with all p^32 translated targets. -/

section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

def nextCoeff (C K : ℝ) (s : ℕ) := exp 2 * C^s * K + 500*C^2
def capacity (p K : ℝ) (n : ℕ) := K * height p^3 * p^n
def rowCap (p C : ℝ) (n : ℕ) := 5*C^2 * height p^2 * p^n

variable {p K C : ℝ} {n l s : ℕ}

theorem capacity_mean (hp : 1 ≤ p) (C K : ℝ) (n s : ℕ) :
    exp 2 * ((C/p)^s * capacity p K (n+s)) ≤ capacity p (nextCoeff C K s) n := by
  have h0 := zero_lt_one.trans_le hp
  have h1 := height_one hp
  unfold capacity nextCoeff
  have he : exp 2 * ((C/p)^s * (K * height p^3 * p^(n+s))) =
      exp 2 * C^s * K * height p^3 * p^n := by
    rw [div_pow,pow_add]
    field_simp
  rw [he,add_mul,add_mul]
  exact le_add_of_nonneg_right (by positivity)

theorem row_probability (hp : 1 ≤ p) (hc : 1 ≤ C) (hk : 0 ≤ K) (n s : ℕ) :
    exp ((1-2) * (capacity p (nextCoeff C K s) n / rowCap p C n)) ≤ exp (-(100*log p)) := by
  have hp' := zero_lt_one.trans_le hp
  have hc' := zero_lt_one.trans_le hc
  have hh := zero_lt_one.trans_le (height_one hp)
  have hb : 0 < rowCap p C n := by unfold rowCap; positivity
  rw [exp_le_exp,show (1:ℝ)-2 = -1 by norm_num,neg_one_mul,neg_le_neg_iff,le_div_iff₀ hb]
  calc
    _ ≤ 100*height p * rowCap p C n := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by unfold height; linarith) (by norm_num)) hb.le
    _ = 500*C^2 * height p^3 * p^n := by unfold rowCap; ring
    _ ≤ _ := by
      unfold capacity nextCoeff
      rw [add_mul,add_mul]
      exact le_add_of_nonneg_left (by positivity)

theorem row_union {Z : ℝ} (hp : 1 < p) (hz : Z ≤ (log p)^6) :
    Z*p^32 * exp (-(100*log p)) < 1 := by
  have hp' := zero_lt_one.trans hp
  have hz' := hz.trans (pow_le_pow_left₀ (log_nonneg hp.le) (log_le_self hp'.le) _)
  calc
    _ ≤ p^6*p^32 * exp (-(100*log p)) := by gcongr
    _ = exp (38*log p) * exp (-(100*log p)) := by
      rw [show (38:ℝ)*log p = log (p^38) by rw [log_pow]; norm_num,exp_log (by positivity)]
      ring
    _ < _ := by rw [← exp_add,exp_lt_one_iff]; linarith only [log_pos hp]

variable {J F : Type*} [Field F] [Fintype F]
    {S : Finset J} {W : J → Planes F → ℝ} {D : Tests F} {U : Endo F}

/-- A single family of shifts for the entire family of weights. -/
def BoundAt (S : Finset J) (W : J → Planes F → ℝ) (D : Tests F) (U : Endo F)
    (l n : ℕ) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∃ f : Shifts F, PrefixShift f ∧ ∀ j ∈ S, ∀ v,
    mass (W j) (live D f l U v) ≤ capacity (Fintype.card F) K n

def RowBound (S : Finset J) (W : J → Planes F → ℝ) (D : Tests F) (U : Endo F)
    (h : l+s ≤ 16) (n : ℕ) (C : ℝ) : Prop :=
  ∀ j ∈ S, ∀ v T a k, mass (W j) (rowPart h D U v T a k) ≤ rowCap (Fintype.card F) C n

theorem BoundAt.step (hp : 1 < (Fintype.card F : ℝ)) (hc : 1 ≤ C)
    (hs : (S.card : ℝ) ≤ (log (Fintype.card F))^6) (hw : ∀ j ∈ S, WeightBound (W j) C)
    (hd : ∀ i, ((D i).card : ℝ) ≤ C * Fintype.card F)
    (h : l+s ≤ 16) (hr : RowBound S W D U h n C) (hi : BoundAt S W D U l (n+s) K) :
    BoundAt S W D U (l+s) n (nextCoeff C K s) := by
  obtain ⟨hk,f,hf,hf'⟩ := hi
  have hc' := zero_lt_one.trans_le hc
  have hp' := zero_lt_one.trans hp
  have hh := zero_lt_one.trans_le (height_one hp.le)
  let T := S ×ˢ (univ : Finset (Planes F))
  let R := fun j : J × Planes F ↦ fun a k ↦
    mass (W j.1) (rowPart h D U j.2 (live D f l U j.2) a k)
  let z := fun _ : J × Planes F ↦ capacity (Fintype.card F) (nextCoeff C K s) n
  have ht : (T.card : ℝ) * exp (-(100*log (Fintype.card F))) < 1 := by
    rw [card_product,card_univ,plane_card,Nat.cast_mul,Nat.cast_pow]
    exact row_union hp hs
  have hb : 0 < rowCap (Fintype.card F) C n := by unfold rowCap; positivity
  have hR : ∀ j ∈ T, ∀ a k, R j a k ∈ Set.Icc (0 : ℝ) (rowCap (Fintype.card F) C n) := by
    intro j hj a k
    have hj' := (mem_product.mp hj).1
    exact ⟨mass_nonneg (hw _ hj').nonneg _,hr j.1 hj' _ _ _ _⟩
  have hm : ∀ j ∈ T, exp 2 * (∑ a, (∑ k, R j a k) / Fintype.card (Row F s)) ≤ z j := by
    intro j hj
    have hj' := (mem_product.mp hj).1
    refine le_trans ?_ (capacity_mean hp.le C K n s)
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    exact (row_mean h hd (hw _ hj').nonneg U j.2 _).trans
      (mul_le_mul_of_nonneg_left (hf' j.1 hj' j.2) (by positivity))
  obtain ⟨g,hg⟩ := uniform_choices R z hb (by norm_num : (0:ℝ) ≤ 2) hR hm
    (fun _ _ ↦ row_probability hp.le hc hk n s) ht
  refine ⟨by unfold nextCoeff; positivity,patch h f g,patch_prefix h hf g,?_⟩
  intro j hj v
  exact (live_le_rows h D f g U v (hw j hj).nonneg).trans
    (hg (j,v) (mk_mem_product hj (mem_univ v))).le

end Erdos66.Remote
end
end
end F126
section F127


/-! The weighted projection estimate of §3, with an explicit coefficient
depending only on C. The exponent in log p is three. -/

section
open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Erdos66.Remote

def projectionCoeff (C : ℝ) : ℝ :=
  let k4 := 5*C^5
  let k7 := nextCoeff C k4 3
  let k8 := nextCoeff C k7 1
  let k9 := nextCoeff C k8 1
  let k11 := nextCoeff C k9 2
  let k13 := nextCoeff C k11 2
  nextCoeff C k13 3 * 8

def Ready (C : ℝ) (p : ℕ) : Prop :=
  5 ≤ p ∧ 1 ≤ log p ∧ tripleLimit C p 13 ≤ 1

variable {C : ℝ}

theorem projectionCoeff_nonneg (hc : 1 ≤ C) : 0 ≤ projectionCoeff C := by
  have hc' := zero_lt_one.trans_le hc
  unfold projectionCoeff nextCoeff
  dsimp only
  positivity

theorem eventually_ready (hc : 1 ≤ C) : ∀ᶠ p : ℕ in atTop, Ready C p := by
  have hlog : Tendsto (fun n : ℕ ↦ log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (5 : ℕ),hlog.eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_triple_final hc)] with p hp hl ht
  exact ⟨hp,hl,ht⟩

variable {J F : Type*} [Field F] [Fintype F] {D : Tests F} {U : Endo F}
    {W : J → Planes F → ℝ} {S : Finset J}

theorem row_four (hc : 1 ≤ C) (hw : ∀ j ∈ S, WeightBound (W j) C)
    (hg : ∀ j ∈ S, GoodMap (W j) C U) (D : Tests F) :
    RowBound (l := 4) (s := 3) S W D U (by decide) 9 C := by
  intro j hj v T a k
  have hc' := zero_lt_one.trans_le hc
  have hc2 := le_self_pow₀ hc (show 2 ≠ 0 by decide)
  let p := (Fintype.card F : ℝ)
  have hp : 0 < p := by unfold p; positivity
  refine (mass_mono (hw j hj).nonneg (rowPart_cell _ _ _ _ _ _ _)).trans
    (((hg j hj).four hc (hw j hj) v a).trans ?_)
  calc
    5*C*height p^3*p^8 = 5*C*height p^2*(height p*p^8) := by ring
    _ ≤ 5*C^2*height p^2*(p*p^8) := by
      have hh := height_le hp
      have h0 := height_one (show 1 ≤ p by
        unfold p; exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := F)))
      gcongr
    _ = rowCap p C 9 := by unfold rowCap; ring

theorem row_middle (hc : 1 ≤ C) (hw : ∀ j ∈ S, WeightBound (W j) C)
    (hg : ∀ j ∈ S, GoodMap (W j) C U) (D : Tests F)
    (i : Fin 17) (hi : i ∈ depths) (s n k : ℕ) (h : i.val+s ≤ 16) (hk : 1 ≤ k)
    (he : 48 ≤ 4*i.val+3*k) (hn : k ≤ n) :
    RowBound S W D U h n C := by
  intro j hj v T a r
  have hc' := zero_lt_one.trans_le hc
  have hc2 := le_self_pow₀ hc (show 2 ≠ 0 by decide)
  have hp : (1 : ℝ) ≤ Fintype.card F := by
    exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := F))
  refine (mass_mono (hw j hj).nonneg (rowPart_cell _ _ _ _ _ _ _)).trans
    (((hg j hj).middle hc (hw j hj) hi hk he v a).trans ?_)
  unfold rowCap
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right (show 4*C ≤ 5*C^2 by linarith only [hc,hc2]) (sq_nonneg _))
    (pow_le_pow_right₀ hp hn) (by positivity) (by positivity)

theorem row_last (hc : 1 ≤ C) (hw : ∀ j ∈ S, WeightBound (W j) C)
    (hg : ∀ j ∈ S, GoodMap (W j) C U) (hu : Function.Injective U)
    (hd : SparseLines D C) (ht : tripleLimit C (Fintype.card F) 13 ≤ 1) :
    RowBound (l := 13) (s := 3) S W D U (by decide) 0 C := by
  intro j hj v T a k
  have hp : (1 : ℝ) ≤ Fintype.card F := by
    exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := F))
  refine (final_row (hg j hj) hc (hw j hj) hu hd ht v T a k).trans ?_
  rw [rowCap,pow_zero,mul_one]
  exact (show 4*C^2 ≤ 5*C^2 by linarith only [sq_nonneg C]).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (height_one hp)))

theorem shifts_exist (hc : 1 ≤ C) (hp : Ready C (Fintype.card F))
    (hs : (S.card : ℝ) ≤ (log (Fintype.card F))^6) (hw : ∀ j ∈ S, WeightBound (W j) C)
    (hd : ∀ i, ((D i).card : ℝ) ≤ C * Fintype.card F) (hl : SparseLines D C)
    (hu : Function.Injective U) (hg : ∀ j ∈ S, GoodMap (W j) C U) :
    ∃ f : Shifts F, PrefixShift f ∧ ∀ j ∈ S, ∀ v,
      mass (W j) (live D f 16 U v) ≤ projectionCoeff C * (log (Fintype.card F))^3 := by
  have hp' : 1 < (Fintype.card F : ℝ) := by
    exact_mod_cast (show 1 < Fintype.card F by exact lt_of_lt_of_le (by decide) hp.1)
  have hc' := zero_lt_one.trans_le hc
  have h4 : BoundAt S W D U 4 12 (5*C^5) := by
    refine ⟨by positivity,0,fun _ _ _ _ ↦ rfl,?_⟩
    exact fun j hj ↦ initial_mass (hg j hj) hc (hw j hj) hd
  have h7 := BoundAt.step hp' hc hs hw hd _ (row_four hc hw hg D) h4
  have h8 := BoundAt.step hp' hc hs hw hd _
    (row_middle hc hw hg D 7 (by decide) 1 8 7 (by decide) (by decide) (by decide) (by decide)) h7
  have h9 := BoundAt.step hp' hc hs hw hd _
    (row_middle hc hw hg D 8 (by decide) 1 7 6 (by decide) (by decide) (by decide) (by decide)) h8
  have h11 := BoundAt.step hp' hc hs hw hd _
    (row_middle hc hw hg D 9 (by decide) 2 5 4 (by decide) (by decide) (by decide) (by decide)) h9
  have h13 := BoundAt.step hp' hc hs hw hd _
    (row_middle hc hw hg D 11 (by decide) 2 3 2 (by decide) (by decide) (by decide) (by decide)) h11
  obtain ⟨hK,f,hf,hf'⟩ := BoundAt.step hp' hc hs hw hd _
    (row_last hc hw hg hu hl hp.2.2) h13
  let K := nextCoeff C (nextCoeff C (nextCoeff C (nextCoeff C (nextCoeff C
    (nextCoeff C (5*C^5) 3) 1) 1) 2) 2) 3
  have h0 : 0 ≤ K := hK
  have hh := height_one hp'.le
  have hb : height (Fintype.card F) ≤ 2 * log (Fintype.card F) := by
    unfold height
    linarith only [hp.2.1]
  refine ⟨f,hf,fun j hj v ↦ (hf' j hj v).trans ?_⟩
  change capacity (Fintype.card F) K 0 ≤ K*8 * (log (Fintype.card F))^3
  rw [capacity,pow_zero,mul_one]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hh) hb 3) h0).trans_eq
    (by ring)

/-- Lemma 3.1. The map and every row shift are selected before the
translated target v. No condition on the size of v is used. -/
theorem projection_estimate (hc : 1 ≤ C) (hp : Ready C (Fintype.card F))
    (hs : (S.card : ℝ) ≤ (log (Fintype.card F))^6) (hw : ∀ j ∈ S, WeightBound (W j) C)
    (hd : ∀ i, ((D i).card : ℝ) ≤ C * Fintype.card F) (hl : SparseLines D C) :
    ∃ (U : Planes F ≃ₗ[F] Planes F) (f : Shifts F), PrefixShift f ∧ ∀ j ∈ S, ∀ v,
      (∑ x, if accepts D f (U (v-x)) then W j x else 0) ≤
        projectionCoeff C * (log (Fintype.card F))^3 := by
  obtain ⟨U,hU⟩ := choose_linear hp.1 hc hs hw
  obtain ⟨f,hf,h⟩ := shifts_exist hc hp hs hw hd hl U.injective hU
  refine ⟨U,f,hf,?_⟩
  intro j hj v
  have he (z : Planes F) : passes D f 16 z ↔ accepts D f z :=
    ⟨fun h i ↦ h i i.isLt,fun h i _ ↦ h i⟩
  have h' := h j hj v
  simp only [mass,live,sum_filter,he] at h'
  exact h'

end Erdos66.Remote
end
end
end F127
section F128


/-! Weighted transport of old tests. All 32 borrows are allowed.
Multiplicities are retained in the transport even when the old points
or their translates have equal images. -/

section

open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

variable {q : ℕ} {P D : Finset ℕ} {F : Type*} [Field F]

def scale (q : ℕ) (P : Finset ℕ) : ℝ :=
  if (P.card : ℝ) ≤ √(q : ℝ) then 1 else √(q : ℝ) / P.card

theorem scale_pos (hq : 0 < q) (P : Finset ℕ) : 0 < scale q P := by
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  unfold scale
  split_ifs with h
  · exact zero_lt_one
  · exact div_pos (Real.sqrt_pos.mpr hq') ((Real.sqrt_nonneg _).trans_lt (lt_of_not_ge h))

theorem scale_bounds (q : ℕ) (P : Finset ℕ) : scale q P ∈ Set.Icc (0 : ℝ) 1 := by
  unfold scale
  split_ifs with h
  · exact ⟨zero_le_one,le_rfl⟩
  · have hs := (Real.sqrt_nonneg _).trans_lt (lt_of_not_ge h)
    exact ⟨by positivity, (div_le_one hs).mpr (le_of_not_ge h)⟩

theorem scale_total (q : ℕ) (P : Finset ℕ) : P.card * scale q P ≤ √(q : ℝ) := by
  unfold scale
  split_ifs with h
  · simpa using h
  · have hs := (Real.sqrt_nonneg _).trans_lt (lt_of_not_ge h)
    rw [mul_div_cancel₀ _ hs.ne']

theorem unscale {a b : ℝ} (hq : 0 < q) (hb : 0 ≤ b) (h : a*scale q P ≤ b) :
    a ≤ b * (1+P.card / √(q : ℝ)) := by
  have hsq : 0 < √(q : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)
  have hs : 1 ≤ (1+P.card / √(q : ℝ)) * scale q P := by
    unfold scale
    split_ifs with h'
    · rw [mul_one]
      exact le_add_of_nonneg_right (by positivity)
    · have hp := hsq.trans (lt_of_not_ge h')
      rw [add_mul, div_mul_div_cancel₀ hsq.ne', div_self hp.ne']
      exact le_add_of_nonneg_left (by positivity)
  rw [← mul_le_mul_iff_left₀ (scale_pos hq P), mul_assoc]
  exact h.trans (le_mul_of_one_le_right hb hs)

namespace Decoder

variable (R : Decoder F q)

def weight (P : Finset ℕ) (x : Planes F) : ℝ :=
  ∑ h ∈ R.H, ∑ y ∈ P, if R.π y + h = x then scale q P else 0

theorem weight_nonneg (P : Finset ℕ) (x : Planes F) : 0 ≤ R.weight P x :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by
    split_ifs <;> first | exact (scale_bounds q P).1 | exact le_rfl

theorem weight_le (hp : ∀ y ∈ P, y < q) (x : Planes F) :
    R.weight P x ≤ (R.H.card : ℝ) * R.K := by
  rw [weight, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun h _ ↦ ?_
  calc
    _ ≤ ∑ y ∈ P, if R.π y = x - h then (1 : ℝ) else 0 := by
      refine sum_le_sum fun y _ ↦ ?_
      simp only [← eq_sub_iff_add_eq]
      split_ifs <;> first | exact (scale_bounds q P).2 | exact le_rfl
    _ ≤ (R.K : ℝ) := by
      rw [sum_boole]
      exact Nat.cast_le.mpr ((card_le_card
        (filter_subset_filter _ (show P ⊆ range q from fun y hy ↦ mem_range.mpr (hp y hy)))).trans
          (R.size _))

variable [Fintype F]

theorem weight_sum (P : Finset ℕ) (g : Planes F → ℝ) :
    (∑ x, R.weight P x * g x) = ∑ y ∈ P, ∑ h ∈ R.H, scale q P * g (R.π y + h) := by
  simp only [weight,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun h _ ↦ ?_
  rw [sum_comm]
  simp

theorem weight_total (P : Finset ℕ) :
    (∑ x, R.weight P x) ≤ (R.H.card : ℝ) * √(q : ℝ) := by
  have h := R.weight_sum P (fun _ ↦ 1)
  simp only [mul_one,sum_const,nsmul_eq_mul] at h
  rw [h,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (scale_total q P) (Nat.cast_nonneg _)

/-- The ordinary target n ignores the slope indices. Each admissible pair
gives one actual borrow and contributes its full scaled weight. -/
theorem weighted_pairs (hd : ∀ x ∈ D, x < q) (hp : ∀ y ∈ P, y < q)
    {A : Planes F → Prop} (ha : ∀ x ∈ D, A (R.π x)) (n : ℕ) :
    (sumPairs D P n).card * scale q P ≤
      ∑ z, if A (R.π n - z) then R.weight P z else 0 := by
  let g := fun z ↦ if A (R.π n - z) then (1 : ℝ) else 0
  have hg (z : Planes F) : 0 ≤ g z := by unfold g; split_ifs <;> simp
  have he : (∑ z, if A (R.π n - z) then R.weight P z else 0) =
      ∑ z, R.weight P z * g z := by simp [g,mul_ite]
  rw [he,R.weight_sum,← nsmul_eq_mul,← sum_const]
  refine sum_le_via_image Prod.snd ?_ ?_ ?_ ?_
  · rintro ⟨x,y⟩ h ⟨x',y'⟩ h' he
    have he₁ : x+y=n := (mem_filter.mp h).2
    have he₂ : x'+y'=n := (mem_filter.mp h').2
    change y=y' at he
    exact Prod.ext (show x=x' by omega) he
  · exact image_subset_iff.mpr fun _ h ↦ (mem_product.mp (mem_filter.mp h).1).2
  · rintro ⟨x,y⟩ h
    obtain ⟨h',he⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp h'
    obtain ⟨u,hu,hu'⟩ := R.borrow x (hd x hx) y (hp y hy)
    change x+y=n at he
    rw [he,← sub_add_eq_sub_sub] at hu'
    refine le_trans ?_ (single_le_sum (f := fun u ↦ scale q P * g (R.π y + u))
      (fun u _ ↦ mul_nonneg (scale_bounds q P).1 (hg _)) hu)
    simp [g,hu',ha x hx]
  · exact fun _ _ _ ↦ sum_nonneg fun _ _ ↦ mul_nonneg (scale_bounds q P).1 (hg _)

theorem cyclic_of_weights (hq : 0 < q) (hd : ∀ x ∈ D, x < q) (hp : ∀ y ∈ P, y < q)
    {A : Planes F → Prop} (ha : ∀ x ∈ D, A (R.π x)) {B : ℝ} (hb : 0 ≤ B)
    (hw : ∀ v, (∑ z, if A (v - z) then R.weight P z else 0) ≤ B) :
    CyclicBound q P D (2*B * (1 + P.card / √(q : ℝ))) := by
  apply CyclicBound.swap
  intro v _
  have hs : cyclicPairs q D P v ⊆ sumPairs D P v ∪ sumPairs D P (v+q) := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨⟨hx,hy⟩,he⟩ := mem_cyclicPairs.mp hxy
    change (x+y)%q = v at he
    have hm := mk_mem_product hx hy
    by_cases hl : x+y < q
    · rw [Nat.mod_eq_of_lt hl] at he
      exact mem_union_left _ (mem_filter.mpr ⟨hm,he⟩)
    · have hx' := hd x hx
      have hy' := hp y hy
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (show x+y-q<q by omega)] at he
      exact mem_union_right _ (mem_filter.mpr ⟨hm,show x+y=v+q by omega⟩)
  apply unscale hq (by positivity)
  have hcard := (Nat.cast_le (α := ℝ)).mpr ((card_le_card hs).trans (card_union_le _ _))
  rw [Nat.cast_add] at hcard
  apply (mul_le_mul_of_nonneg_right hcard (scale_bounds q P).1).trans
  rw [add_mul, two_mul]
  exact add_le_add ((R.weighted_pairs hd hp ha v).trans (hw _))
    ((R.weighted_pairs hd hp ha (v+q)).trans (hw _))

end Decoder
end Erdos66.Remote
end
end
end F128
section F129


/-! The old-set tests and the hash refinement of §4.3. The threshold for q
is chosen before the prime, the family of tests, and the accepted digit. -/

section
open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Erdos66.Remote

variable {F : Type*} [Field F] [Fintype F] {q M : ℕ} {C B : ℝ}
    {S : Finset (Finset ℕ)} {D : Finset ℕ}

/-- A retained color class may be subdivided at will. -/
theorem refined_class {K J : Type*} [Nonempty K] [DecidableEq J] {g : ℕ → K} {τ : ℕ → J} {P : Finset ℕ}
    (hr : ∀ x ∈ D, ∀ y ∈ D, τ x = τ y → g x = g y)
    (h : ∀ c, CyclicBound q P (hashClass D g c) B) (u : J) :
    CyclicBound q P (D.filter fun x ↦ τ x = u) B := by
  rcases (D.filter fun x ↦ τ x = u).eq_empty_or_nonempty with he | ⟨x,hx⟩
  · rw [he]
    exact (h (Classical.arbitrary K)).subsets (Subset.refl _) (empty_subset _)
  · obtain ⟨hx',he⟩ := mem_filter.mp hx
    apply (h (g x)).subsets (Subset.refl _)
    intro y hy
    obtain ⟨hy',he'⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy',hr y hy' x hx' (he'.trans he.symm)⟩

def HashAvailable (B : ℝ) (q : ℕ) : Prop :=
  ∀ (D : Finset ℕ) (S : Finset (Finset ℕ)), (S.card : ℝ) ≤ (log q)^5 →
    (∀ P ∈ S, ∀ y ∈ P, y < q) →
    (∀ P ∈ S, CyclicBound q P D (B*(log q)^3 * (1 + P.card / √(q : ℝ)))) →
    ∃ f : ℕ → Fin ((hashSize q)^2), ∀ P ∈ S, ∀ c,
      CyclicBound q P (hashClass D f c)
        (20*(log (log q))^2 + 20*(P.card / √(q : ℝ) / hashSize q))

structure TestScale (C : ℝ) (q p : ℕ) : Prop where
  ready : Ready C p
  pq : p ≤ q
  count : (log q)^5 ≤ (log p)^6
  hash : HashAvailable (2*projectionCoeff C) q

theorem scaled_tests {p : ℕ} (hp : 0 < p) (hl : (33 : ℝ)^5 ≤ log p)
    (hm : M ≤ p) (hq : q ≤ M*p^32) (hpq : p ≤ q) : (log q)^5 ≤ (log p)^6 := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_of_lt (hp.trans_le hpq)
  have h : (q : ℝ) ≤ (p : ℝ)^33 := by
    exact_mod_cast hq.trans ((Nat.mul_le_mul_right _ hm).trans_eq (pow_succ' p 32).symm)
  have h' := log_le_log (zero_lt_one.trans_le hq') h
  rw [log_pow,Nat.cast_ofNat] at h'
  calc
    _ ≤ (33*log p)^5 := pow_le_pow_left₀ (log_nonneg hq') h' _
    _ ≤ _ := by
      rw [mul_pow,pow_succ' _ 5]
      exact mul_le_mul_of_nonneg_right hl (pow_nonneg ((by norm_num : (0:ℝ) ≤ 33^5).trans hl) _)

theorem eventually_test_scale (hc : 1 ≤ C) (M : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℕ, p ≤ q → q ≤ M*p^32 → TestScale C q p := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_ready hc).and
    ((eventually_ge_atTop M).and (log_nat_atTop.eventually_ge_atTop (33^5))))
  filter_upwards [eventually_hash_exists (2*projectionCoeff C),
    eventually_gt_atTop (M*N^32)] with q hh hq
  intro p hpq hqp
  have hn : N ≤ p := by
    by_contra! h
    exact not_lt_of_ge (hqp.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.le _))) hq
  obtain ⟨hp,hm,hl⟩ := hN p hn
  exact ⟨hp,hpq,scaled_tests ((by decide : 0 < 5).trans_le hp.1) hl hm hqp hpq,hh⟩

theorem sqrt_scaled (hm : 0 < M) (hq : q ≤ M*(Fintype.card F)^32) :
    √(q : ℝ) ≤ M * (Fintype.card F : ℝ)^16 := by
  have h : (M : ℝ) ≤ (M : ℝ)^2 := le_self_pow₀ (by exact_mod_cast Nat.one_le_of_lt hm) (by decide)
  calc
    _ ≤ √((M : ℝ)*(Fintype.card F : ℝ)^32) := Real.sqrt_le_sqrt (by exact_mod_cast hq)
    _ ≤ √(((M:ℝ)*(Fintype.card F : ℝ)^16)^2) := by
      rw [mul_pow,← pow_mul]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h (by positivity))
    _ = _ := Real.sqrt_sq (by positivity)

theorem Decoder.weightBound (R : Decoder F q)
    (hpoint : (R.H.card : ℝ) * R.K ≤ C)
    (htotal : (R.H.card : ℝ) * √(q : ℝ) ≤ C * (Fintype.card F : ℝ)^16)
    {P : Finset ℕ} (hp : P ⊆ range q) : WeightBound (R.weight P) C :=
  ⟨R.weight_nonneg P, fun x ↦ (R.weight_le (fun _ hy ↦ mem_range.mp (hp hy)) x).trans hpoint,
    (R.weight_total P).trans htotal⟩

/-- A single realization of U and f works for all supplied tests. The
optional hash is chosen only after the slope restrictions have been imposed. -/
theorem Decoder.choose (R : Decoder F q) (hc : 1 ≤ C)
    (hscale : TestScale C q (Fintype.card F))
    (hpoint : (R.H.card : ℝ) * R.K ≤ C)
    (htotal : (R.H.card : ℝ) * √(q : ℝ) ≤ C * (Fintype.card F : ℝ)^16)
    {A : Tests F} (ha : ∀ i, ((A i).card : ℝ) ≤ C * Fintype.card F)
    (hl : SparseLines A C) (hs : (S.card : ℝ) ≤ (log q)^5)
    (hp : ∀ P ∈ S, P ⊆ range q) :
    ∃ (U : Planes F ≃ₗ[F] Planes F) (f : Shifts F), PrefixShift f ∧
      ∀ D : Finset ℕ, (∀ x ∈ D, x < q) → (∀ x ∈ D, accepts A f (U (R.π x))) →
      ∃ g : ℕ → Fin ((hashSize q)^2),
        (∀ P ∈ S, CyclicBound q P D (2*projectionCoeff C*(log q)^3*(1 + P.card/√(q:ℝ)))) ∧
        ∀ P ∈ S, ∀ c, CyclicBound q P (hashClass D g c)
          (20*(log (log q))^2 + 20*(P.card/√(q:ℝ)/hashSize q)) := by
  obtain ⟨U,f,hf,h⟩ := projection_estimate hc hscale.ready (hs.trans hscale.count)
    (fun P hP ↦ R.weightBound hpoint htotal (hp P hP)) ha hl
  refine ⟨U,f,hf,?_⟩
  intro D hd hx
  have hq := Fintype.card_pos.trans_le hscale.pq
  have hp' : ∀ P ∈ S, ∀ y ∈ P, y < q := fun P hP _ hy ↦ mem_range.mp (hp P hP hy)
  have ha' := projectionCoeff_nonneg hc
  have hl' := zero_le_one.trans hscale.ready.2.1
  have hold : ∀ P ∈ S, CyclicBound q P D (2*projectionCoeff C*(log q)^3*(1+P.card/√(q:ℝ))) := by
    intro P hP
    refine (R.cyclic_of_weights hq hd (hp' P hP)
      (A := fun z ↦ accepts A f (U z)) hx (by positivity) (h P hP)).weaken ?_
    rw [← mul_assoc]
    have hlog := log_le_log (Nat.cast_pos.mpr (Fintype.card_pos (α := F)))
      (Nat.cast_le.mpr hscale.pq)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hl' hlog _) (by positivity)) (by positivity)
  obtain ⟨g,hg⟩ := hscale.hash D S hs hp' hold
  exact ⟨g,hold,hg⟩

end Erdos66.Remote
end
end
end F129
section F130


/-! Specialization to the raw integer words of §4.2. The projection-map
coefficient is uniform in the prime, the target radix and all old tests. -/

section
open Finset Real Filter
open scoped Classical
noncomputable section

namespace Erdos66.Remote

open Digit

def volume (m : Fin 16 → ℕ) (f : ℕ) := (∏ i, m i) * f^33

def sourceCost (m : Fin 16 → ℕ) (f K : ℕ) : ℝ :=
  max 1 (max ((↑(2^32 : ℕ) : ℝ) * ↑(K * volume m f))
    (∑ i, (↑(m i * (m i+1)) : ℝ)))

theorem source_one (m : Fin 16 → ℕ) (f K : ℕ) : 1 ≤ sourceCost m f K :=
  le_max_left _ _

theorem source_raw (m : Fin 16 → ℕ) (f K : ℕ) :
    ((↑(2^32 : ℕ) : ℝ) * ↑(K * volume m f)) ≤ sourceCost m f K :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem source_plane (m : Fin 16 → ℕ) (f K : ℕ) (i : Fin 16) :
    (↑(m i * (m i+1)) : ℝ) ≤ sourceCost m f K :=
  (single_le_sum (f := fun i ↦ (↑(m i * (m i+1)) : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
    (mem_univ i)).trans ((le_max_right _ _).trans (le_max_right _ _))

variable {m : Fin 16 → ℕ} {f K q p : ℕ} {ε : ℝ} {S : Finset (Finset ℕ)}

theorem volume_pos (hm : ∀ i, 0 < m i) (hf : 0 < f) : 0 < volume m f :=
  Nat.mul_pos (prod_pos fun i _ ↦ hm i) (pow_pos hf _)

theorem raw_period (p : ℕ) (m : Fin 16 → ℕ) (f : ℕ) :
    Raw.pos p ((∏ i, m i)*f) f 32 = volume m f * p^32 := by
  rw [Raw.pos,volume,mul_pow]
  ring

theorem choose_encoding [Fact p.Prime] (hm : ∀ i, 0 < m i) (hf : 2 ≤ f) (hK : 0 < K)
    (A : Plane.Atlas m (ZMod p)) (ha : ∀ i, (A i).Good ε)
    (hscale : TestScale (sourceCost m f K) q p)
    (hq : q ≤ K * (volume m f * p^32)) (hs : (S.card : ℝ) ≤ (log q)^5)
    (hp : ∀ P ∈ S, P ⊆ range q) :
    ∃ E : Encoding m p, E.f = f ∧ E.A = A ∧ PrefixShift E.shifts ∧
      ∃ g : ℕ → Fin ((hashSize q)^2),
        (∀ P ∈ S, CyclicBound q P (E.D q)
          (2*projectionCoeff (sourceCost m f K)*(log q)^3*(1 + P.card/√(q:ℝ)))) ∧
        ∀ P ∈ S, ∀ c, CyclicBound q P (hashClass (E.D q) g c)
          (20*(log (log q))^2 + 20*(P.card/√(q:ℝ)/hashSize q)) := by
  have hf' : 0 < f := lt_of_lt_of_le (by decide) hf
  have hi : 0 < ∏ i, m i := prod_pos fun i _ ↦ hm i
  have hM := Nat.mul_pos hi hf'
  have hq' := hq
  rw [← raw_period] at hq'
  let R := Raw.decoder p ((∏ i,m i)*f) f K q hM hf' hq'
  let C := sourceCost m f K
  have hK' : R.K = K * volume m f := by
    change K * ((∏ i,m i)*f * f^32) = K * ((∏ i,m i)*f^33)
    ring
  have hH : (R.H.card : ℝ) * ↑(K * volume m f) ≤ C :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Raw.shifts_card p)) (Nat.cast_nonneg _)).trans
      (source_raw _ _ _)
  have hsize : q ≤ (K * volume m f) * Fintype.card (ZMod p)^32 := by
    rw [ZMod.card,Nat.mul_assoc]
    exact hq
  have ht : (R.H.card : ℝ) * √(q : ℝ) ≤ C * (Fintype.card (ZMod p) : ℝ)^16 := by
    have hs' := sqrt_scaled (Nat.mul_pos hK (volume_pos hm hf')) hsize
    refine (mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg R.H.card)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hH (by positivity)
  have hd : ∀ i, ((A i).domain.card : ℝ) ≤ C * Fintype.card (ZMod p) := by
    intro i
    have h := (Nat.cast_le (α := ℝ)).mpr (ha i).total
    rw [Nat.cast_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (source_plane m f K i) (Nat.cast_nonneg _))
  have hl : SparseLines (fun i ↦ (A i).domain) C := by
    intro i a b hb
    refine le_trans (le_of_eq ?_)
      ((Nat.cast_le.mpr ((ha i).line a b hb)).trans (source_plane m f K i))
    exact congrArg (fun T : Finset (ZMod p) ↦ (T.card : ℝ))
      (filter_congr_decidable univ (fun t ↦ a + t • b ∈ (A i).domain) _)
  have hscale' : TestScale C q (Fintype.card (ZMod p)) := by rw [ZMod.card]; exact hscale
  obtain ⟨U,r,hr,h⟩ := R.choose (source_one m f K) hscale'
    (by rw [hK']; exact hH) ht hd hl hs hp
  let E : Encoding m p := ⟨hm,f,hf,A,U,r⟩
  exact ⟨E,rfl,rfl,hr,h (E.D q) (fun _ hx ↦ (E.mem_D.mp hx).1) E.accepts⟩

end Erdos66.Remote
end
end
end F130
section F131


/-! The finite proposition, before the independent choice of any stage.
    The threshold and the constant are uniform in all supplied sets. -/

section
noncomputable section
open Finset Filter Real
open scoped Classical
namespace Erdos66.Digit
open Remote

def FiniteInput : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/2 → ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ q : ℕ in atTop,
    ∀ S : Finset (Finset ℕ), (S.card : ℝ) ≤ (log q)^5 →
      (∀ P ∈ S, P ⊆ range q) →
    ∃ A : Tile q, A.Good δ C ∧
      (∀ P ∈ S, CyclicBound q P A.D (C*(log q)^3*(1 + (P.card:ℝ)/√(q:ℝ)))) ∧
      ∀ P ∈ S, ∀ u : Fin q, CyclicBound q P (A.D.filter fun x ↦ A.τ x = u)
        (20*(log (log q))^2 + 20*((P.card:ℝ)/√(q:ℝ)/(hashSize q:ℝ)))

end Erdos66.Digit
end
end
end F131
section F132


/-! The finite proposition from a family of plane encodings. The order
of choices is δ, the fixed word parameters, the prime interval factor,
the total coefficient, the radix threshold, and finally the old sets. -/

section
open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Erdos66.Digit

open Remote

theorem WordInput.finiteInput (h : WordInput) : FiniteInput := by
  intro δ hd hd'
  obtain ⟨ε,_,m,f,B,k,a,hm,hf,hB,hk,ha,ht⟩ := h δ hd hd'
  have hv := volume_pos hm (show 0 < f by omega)
  have hv' := Nat.mul_pos hB hv
  obtain ⟨K,hK,hp⟩ := ap_inner_period hk ha hv' (show 0 < 32 by decide)
  have hK' := Nat.mul_pos (Nat.zero_lt_of_lt hK) hB
  obtain ⟨C,hC,hc⟩ := ht (K*B) hK'
  obtain ⟨N,hN⟩ := eventually_atTop.mp hc
  let R := sourceCost m f (K*B)
  let C' := max C (2*projectionCoeff R)
  have hle : C ≤ C' := le_max_left _ _
  have hr : 2*projectionCoeff R ≤ C' := le_max_right _ _
  refine ⟨C',hC.trans hle,?_⟩
  filter_upwards [hp N, eventually_test_scale (source_one m f (K*B))
    ((K*B)*volume m f)] with q hp' hscale
  obtain ⟨p,hprime,hmod,hNp,hlo,hhi⟩ := hp'
  let : Fact p.Prime := ⟨hprime⟩
  obtain ⟨A,hA,hT⟩ := hN p hNp hmod
  have hpq : p ≤ q :=
    (Nat.le_self_pow (show 32 ≠ 0 by decide) p).trans
      ((Nat.le_mul_of_pos_left _ hv').trans hlo)
  have hlo' : B * (volume m f * p^32) ≤ q := by rw [← Nat.mul_assoc]; exact hlo
  have hhi' : q ≤ K*B * (volume m f * p^32) := by
    rw [Nat.mul_assoc,← Nat.mul_assoc B]
    exact hhi.le
  have hsc := hscale p hpq (by rw [Nat.mul_assoc]; exact hhi')
  intro S hs hS
  obtain ⟨E,hf',hA',hpre,g,hold,hg⟩ := choose_encoding hm hf hK' A hA hsc hhi' hs hS
  obtain ⟨T,hD,hgood,href⟩ := hT q hlo' hhi' E hf' hA' hpre g
  refine ⟨T,{ hgood with hi := hgood.hi.trans hle },?_,?_⟩
  · intro P hP
    rw [hD]
    have hlog : 0 ≤ log q := log_nonneg
      (by exact_mod_cast Nat.one_le_of_lt (hprime.pos.trans_le hpq))
    exact (hold P hP).weaken (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hr (by positivity)) (by positivity))
  · intro P hP u
    let : NeZero ((hashSize q)^2) := ⟨(pow_pos (hashSize_pos q) 2).ne'⟩
    rw [← hD] at hg
    exact refined_class (D := T.D) (g := g) (τ := T.τ) (P := P) href (hg P hP) u

end Erdos66.Digit
end
end
end F132
section F133


/-! Labelled words are concatenated from the low end. The radix is
stored with the word, so cuts need no choices of temporary label types. -/

section
noncomputable section
open Finset
open scoped Classical
namespace Erdos66
open Digit

structure Word where
  q : ℕ
  tile : Tile q
  periodic : tile.Periodic

namespace Word
variable (A B C : Word)

def D := A.tile.D
def code (x : ℕ) := (A.tile.τ x).val

theorem pos : 0 < A.q := A.tile.pos
theorem lt (x : ℕ) (hx : x ∈ A.D) : x < A.q := A.tile.lt x hx
theorem code_lt (x : ℕ) : A.code x < A.q := (A.tile.τ x).isLt
theorem code_mod (x : ℕ) : A.code (x%A.q) = A.code x := congrArg Fin.val (A.periodic x)

theorem ext {A B : Word} (hq : A.q = B.q) (hd : ∀ x, x ∈ A.D ↔ x ∈ B.D)
    (hc : ∀ x, A.code x = B.code x) : A = B := by
  cases A with | mk q F hp =>
    cases B with | mk r G hp' =>
      dsimp only at hq
      subst r
      cases F with | mk p D d τ =>
        cases G with | mk p' D' d' τ' =>
          have hD : D = D' := Finset.ext hd
          have hτ : τ = τ' := funext fun x ↦ Fin.ext (hc x)
          subst D'
          subst τ'
          rfl

def join : Word := ⟨A.q * B.q,A.tile.join B.tile,A.periodic.join B.periodic⟩

@[simp] theorem join_q : (A.join B).q = A.q*B.q := rfl

theorem join_D : (A.join B).D = packSet A.q A.D B.D := rfl

theorem join_card : #(A.join B).D = #A.D * #B.D := Tile.join_card A.tile B.tile

theorem join_mem (x : ℕ) : x ∈ (A.join B).D ↔ x%A.q ∈ A.D ∧ x/A.q ∈ B.D := Tile.mem_join _ _

theorem join_code (x : ℕ) : (A.join B).code x = A.code x + A.q*B.code (x/A.q) := by
  change ((A.tile.join B.tile).τ x).val = _
  rw [Tile.join_val, A.periodic]
  rfl

theorem join_assoc : (A.join B).join C = A.join (B.join C) := by
  refine ext (mul_assoc _ _ _) ?_ ?_
  · intro x
    rw [join_mem, join_mem, join_mem, join_mem, join_q, Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),
      Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, and_assoc]
  intro x
  simp only [join_code, join_q, Nat.div_div_eq_div_mul]
  ring

def free (w : ℕ) : Word :=
  ⟨2^w,Tile.free _ (by positivity),Tile.periodic_free _⟩

@[simp] theorem free_q (w : ℕ) : (free w).q = 2^w := rfl
theorem free_D (w : ℕ) : (free w).D = range (2^w) := rfl
theorem free_code (w x : ℕ) : (free w).code x = x%(2^w) := rfl

theorem free_join (w r : ℕ) : (free w).join (free r) = free (w+r) := by
  refine ext (pow_add _ _ _).symm ?_ ?_
  · intro x
    rw [join_mem, free_D, free_D, free_D, free_q, mem_range, mem_range, mem_range,
      and_iff_right (Nat.mod_lt _ (by positivity : 0 < (2:ℕ)^w)), pow_add,
      Nat.div_lt_iff_lt_mul (by positivity), mul_comm ((2:ℕ)^r)]
  intro x
  rw [join_code, free_code, free_code, free_code, free_q, pow_add]
  simpa only [Nat.mod_mod_of_dvd x (dvd_mul_right ((2:ℕ)^w) ((2:ℕ)^r)),
    Nat.mod_mul_right_div_self] using Nat.mod_add_div (x%(2^w * 2^r)) (2^w)

theorem empty_join : (free 0).join A = A := by
  refine ext (by simp) ?_ ?_
  · intro x
    simp [join_mem, free_D, Nat.mod_one]
  intro x
  simp [join_code, free_code, Nat.mod_one]

theorem join_empty : A.join (free 0) = A := by
  refine ext (by simp) ?_ ?_
  · intro x
    rw [join_mem, free_D, pow_zero, mem_range, Nat.div_lt_iff_lt_mul A.pos, one_mul]
    exact ⟨fun ⟨h,hx⟩ ↦ (Nat.mod_eq_of_lt hx) ▸ h, fun h ↦
      ⟨by rw [Nat.mod_eq_of_lt (A.lt _ h)]; exact h,A.lt _ h⟩⟩
  intro x
  simp [join_code, free_code, Nat.mod_one]

/-- Product of the factors indexed by [x,x+w). -/
def gather (f : ℕ → Word) (x : ℕ) : ℕ → Word
  | 0 => free 0
  | w+1 => (gather f x w).join (f (x+w))

theorem gather_add (f : ℕ → Word) (x w r : ℕ) :
    gather f x (w+r) = (gather f x w).join (gather f (x+w) r) := by
  induction r with
  | zero => rw [gather, join_empty, add_zero]
  | succ r ih =>
    rw [← Nat.add_assoc, gather, gather, ih, join_assoc, Nat.add_assoc x w]

theorem gather_one (f : ℕ → Word) (x : ℕ) : gather f x 1 = f x := by
  rw [gather, gather, empty_join, add_zero]

theorem gather_eq {f g : ℕ → Word} {x w : ℕ} (h : ∀ i, x ≤ i → i < x+w → f i = g i) :
    gather f x w = gather g x w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [gather, gather, ih (fun i hi hi' ↦ h i hi (by omega)), h _ (by omega) (by omega)]

theorem gather_const {f : ℕ → Word} {x w n : ℕ}
    (h : ∀ i, x ≤ i → i < x+w → f i = free n) :
    gather f x w = free (w*n) := by
  induction w with
  | zero => rw [gather,zero_mul]
  | succ w ih =>
    rw [gather, ih (fun i hi hi' ↦ h i hi (by omega)), h _ (by omega) (by omega),
      free_join, Nat.succ_mul]

end Word
end Erdos66
end
end
end F133
section F134


/-! A reverse-order implementation of the grid. At each stage a single
block is free. The lower a groups have not yet been visited. A group has
length h and consists of s short digits of length l, with s = 1 or 2.
The 2r upper groups are already restricted. The top starts at m. -/

section
open Filter
namespace Erdos66

structure Grid where
  l : ℕ
  s : ℕ
  a : ℕ
  r : ℕ

namespace Grid
variable (g : Grid)

def h := g.s * g.l
def d := g.a + 1 + g.r
def m := (g.a + 1 + 2*g.r) * g.h
def low := g.a * g.h
def high := g.low + g.h
def width := g.a * g.s + 1 + 2*g.r

structure Valid (g : Grid) : Prop where
  split : g.s = 1 ∨ g.s = 2
  big : 8 ≤ g.d
  delayed : g.d ≤ g.l

def seed (B : ℕ → ℕ) : Grid := ⟨max 8 (B 8), 1, 7, 0⟩

def advance (B : ℕ → ℕ) (g : Grid) : Grid :=
  if 0 < g.a then {g with a := g.a - 1, r := g.r + 1}
  else if 2*g.d ≤ g.h ∧ B (2*g.d) ≤ g.h then ⟨g.h,1,2*g.d-1,0⟩
  else ⟨g.h,2,g.d-1,0⟩

def schedule (B : ℕ → ℕ) : ℕ → Grid
  | 0 => seed B
  | j+1 => advance B (schedule B j)

theorem d_pos : 0 < g.d := by unfold d; omega

theorem m_decomp : g.m = g.low + g.h + 2*g.r*g.h := by unfold m low; ring

theorem high_le : g.high ≤ g.m := by rw [m_decomp, high]; omega

theorem m_lo : g.d * g.h ≤ g.m :=
  Nat.mul_le_mul_right _ (show g.d ≤ g.a+1+2*g.r by unfold d; omega)

theorem m_hi : g.m + g.h ≤ 2*g.d*g.h := by
  rw [m, ← Nat.succ_mul]
  apply Nat.mul_le_mul_right
  unfold d
  omega

variable {g} (B : ℕ → ℕ)

namespace Valid
variable (v : g.Valid)
include v

theorem l_pos : 0 < g.l := (by decide : 0 < 8).trans_le (v.big.trans v.delayed)

theorem l_le : g.l ≤ g.h := Nat.le_mul_of_pos_left _ (by have := v.split; omega)

theorem h_pos : 0 < g.h := v.l_pos.trans_le v.l_le

theorem h_le : g.h ≤ 2*g.l := Nat.mul_le_mul_right _ (by have := v.split; omega)

theorem d_le : g.d ≤ g.h := v.delayed.trans v.l_le

theorem width_le : g.width ≤ 2*g.d := by
  unfold width d
  rcases v.split with h | h <;> rw [h] <;> omega

theorem m_square : g.m ≤ 2*g.h^2 := by
  refine (Nat.le_add_right _ _).trans (g.m_hi.trans ?_)
  rw [pow_two, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ v.d_le)

theorem next : (advance B g).Valid := by
  have hb := v.big
  have hd := v.delayed
  have hh := v.d_le
  unfold advance
  split_ifs with ha h
  · exact ⟨v.split, by dsimp [d]; unfold d at hb; omega, by dsimp [d]; unfold d at hd; omega⟩
  · exact ⟨Or.inl rfl,by simp only [d] at *; omega,by simp only [d] at *; omega⟩
  · exact ⟨Or.inr rfl,by simp only [d] at *; omega,by simp only [d] at *; omega⟩

theorem next_delay (h0 : B g.d ≤ g.l) : B (advance B g).d ≤ (advance B g).l := by
  have hb := g.d_pos
  unfold advance
  split_ifs with ha h
  · dsimp only [d]
    rw [show g.a - 1 + 1 + (g.r + 1) = g.d by unfold d; omega]
    exact h0
  · change B (2*g.d-1+1+0) ≤ g.h
    rw [show 2*g.d-1+1+0 = 2*g.d by omega]
    exact h.2
  · change B (g.d-1+1+0) ≤ g.h
    rw [show g.d-1+1+0 = g.d by omega]
    exact h0.trans v.l_le

omit v

theorem next_m : (advance B g).m = g.m + g.h := by
  have hd := g.d_pos
  unfold advance
  split_ifs with ha h
  · change (g.a-1+1+2*(g.r+1))*g.h = _
    rw [show g.a-1+1+2*(g.r+1) = (g.a+1+2*g.r)+1 by omega, Nat.succ_mul]
    rfl
  · change (2*g.d-1+1+2*0)*(1*g.h) = _
    rw [show 2*g.d-1+1+2*0 = (g.a+1+2*g.r)+1 by unfold d; omega,
      one_mul, Nat.succ_mul]
    rfl
  · change (g.d-1+1+2*0)*(2*g.h) = _
    rw [← mul_assoc, show (g.d-1+1+2*0)*2 = (g.a+1+2*g.r)+1 by unfold d; omega, Nat.succ_mul]
    rfl

theorem next_d : g.d ≤ (advance B g).d ∧ (advance B g).d ≤ 2*g.d := by
  unfold advance
  split_ifs <;> dsimp [d] <;> omega

theorem next_h : g.h ≤ (advance B g).h ∧ (advance B g).h ≤ 2*g.h := by
  unfold advance
  split_ifs <;> dsimp [h] <;> omega

end Valid

theorem valid_delay (j : ℕ) :
    (schedule B j).Valid ∧ B (schedule B j).d ≤ (schedule B j).l := by
  induction j with
  | zero =>
    exact ⟨⟨Or.inl rfl,le_rfl,le_max_left _ _⟩, le_max_right _ _⟩
  | succ j ih =>
    rw [schedule]
    exact ⟨ih.1.next B, ih.1.next_delay B ih.2⟩

theorem valid (j : ℕ) : (schedule B j).Valid := (valid_delay B j).1

theorem step (j : ℕ) :
    (schedule B (j+1)).m = (schedule B j).m + (schedule B j).h :=
  Valid.next_m B

theorem strict_m : StrictMono (fun j ↦ (schedule B j).m) :=
  strictMono_nat_of_lt_succ fun j ↦ by
    rw [step]
    exact Nat.lt_add_of_pos_right (valid B j).h_pos

theorem mono_h : Monotone (fun j ↦ (schedule B j).h) :=
  monotone_nat_of_le_succ fun j ↦ (Valid.next_h (g := schedule B j) B).1

theorem mono_d : Monotone (fun j ↦ (schedule B j).d) :=
  monotone_nat_of_le_succ fun j ↦ (Valid.next_d (g := schedule B j) B).1

end Grid
end Erdos66
end
end F134
section F135


/-! The delays may be arbitrarily large. Every parameter is nevertheless
eventually attained, and a full interval is separated from the preceding cut. -/

section
open Filter
namespace Erdos66.Grid
variable (B : ℕ → ℕ)

theorem grow_h : Tendsto (fun j ↦ (schedule B j).h) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop (2*n^2+1)] with j hj
  have hu := ((strict_m B).id_le j).trans (valid B j).m_square
  by_contra! h
  exact (not_lt_of_ge (hu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.le 2)))) hj

theorem grow_l : Tendsto (fun j ↦ (schedule B j).l) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [(grow_h B).eventually (eventually_ge_atTop (2*n))] with j hj
  have h : 2*n ≤ 2*(schedule B j).l := hj.trans (valid B j).h_le
  omega

theorem wrap_after (j : ℕ) : ∃ k ≥ j, (schedule B k).a = 0 := by
  have h (i : ℕ) (hi : i ≤ (schedule B j).a) :
      (schedule B (j+i)).a = (schedule B j).a - i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hle := ih (by omega)
      have hpos : 0 < (schedule B (j+i)).a := by omega
      rw [← Nat.add_assoc, schedule, advance, if_pos hpos]
      dsimp only
      omega
  exact ⟨j+(schedule B j).a, Nat.le_add_right _ _, (h _ le_rfl).trans (Nat.sub_self _)⟩

theorem grow_d : Tendsto (fun j ↦ (schedule B j).d) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  induction n with
  | zero => exact Eventually.of_forall fun _ ↦ Nat.zero_le _
  | succ n ih =>
    obtain ⟨J,hJ⟩ := eventually_atTop.1
      (ih.and ((grow_h B).eventually (eventually_ge_atTop (max (2*n) (B (2*n))))))
    obtain ⟨k,hk,hwrap⟩ := wrap_after B J
    obtain ⟨hd,hh⟩ := hJ k hk
    have he : n+1 ≤ (schedule B (k+1)).d := by
      rcases hd.eq_or_lt with hd | hd
      · change n = (schedule B k).d at hd
        have hpos := (schedule B k).d_pos
        have h₁ : 2*(schedule B k).d ≤ (schedule B k).h ∧
            B (2*(schedule B k).d) ≤ (schedule B k).h := by
          rw [← hd]
          exact max_le_iff.mp hh
        rw [schedule, advance, if_neg (show ¬ 0 < (schedule B k).a by omega), if_pos h₁]
        change n+1 ≤ 2*(schedule B k).d-1+1+0
        omega
      · exact hd.trans_le ((mono_d B) (Nat.le_succ k))
    filter_upwards [eventually_ge_atTop (k+1)] with j hj
    exact he.trans (mono_d B hj)

def bits (j : ℕ) := (schedule B (j+2)).m

def X (j : ℕ) := 2^(bits B j)

theorem strict_bits : StrictMono (bits B) :=
  fun _ _ hij ↦ strict_m B (Nat.add_lt_add_right hij 2)

theorem strict_X : StrictMono (X B) :=
  fun _ _ hij ↦ Nat.pow_lt_pow_right (by decide : 1 < 2) (strict_bits B hij)

theorem X_pos (j : ℕ) : 0 < X B j := pow_pos (by decide : 0 < 2) _

theorem bits_step (j : ℕ) :
    bits B (j+1) = bits B j + (schedule B (j+2)).h := step B (j+2)

theorem X_step (j : ℕ) : X B (j+1) = X B j * 2^(schedule B (j+2)).h := by
  unfold X
  rw [bits_step, pow_add]

theorem gap_X (C : ℕ) : ∀ᶠ j in atTop, C * X B j + 2 ≤ X B (j+1) := by
  filter_upwards [(grow_h B).eventually (eventually_ge_atTop (C+2))] with j hj
  have he : C+2 ≤ 2^(schedule B (j+2)).h :=
    (hj.trans (mono_h B (Nat.le_add_right _ 2))).trans (Nat.lt_two_pow_self).le
  rw [X_step, mul_comm (X B j)]
  exact (show C*X B j+2 ≤ (C+2)*X B j by rw [add_mul]; have := X_pos B j; omega).trans
    (Nat.mul_le_mul_right _ he)

theorem m_bounds (j : ℕ) :
    let g := schedule B j
    g.m + 2*g.h ≤ bits B j ∧ bits B j ≤ g.m + 3*g.h ∧
      bits B (j+1) ≤ g.m + 7*g.h := by
  have h₁ : (schedule B (j+1)).h ≤ 2*(schedule B j).h :=
    (Valid.next_h (g := schedule B j) B).2
  have h₂ : (schedule B (j+2)).h ≤ 2*(schedule B (j+1)).h :=
    (Valid.next_h (g := schedule B (j+1)) B).2
  have h₃ : (schedule B j).h ≤ (schedule B (j+1)).h := mono_h B (Nat.le_succ _)
  rw [bits_step, bits, step B (j+1), step B j]
  dsimp only
  omega

theorem bits_bounds (j : ℕ) :
    let g := schedule B j
    g.d * g.h ≤ bits B j ∧ bits B (j+1) ≤ 3*g.d*g.h := by
  obtain ⟨h₁,_,h₂⟩ := m_bounds B j
  have h₃ := (schedule B j).m_hi
  have h₄ := Nat.mul_le_mul_right (schedule B j).h (valid B j).big
  have h₅ := (schedule B j).m_lo
  dsimp only
  simp only [mul_assoc] at h₃ ⊢
  omega

end Erdos66.Grid
end
end F135
section F136


/-! The lower partition and the actual boundaries of a stage. -/

section
namespace Erdos66.Grid
variable (g : Grid)

def Slot (x w : ℕ) : Prop :=
  (w = g.l ∧ g.l ∣ x ∧ x < g.low) ∨
  (w = g.h ∧ g.h ∣ x ∧ g.low ≤ x ∧ x < g.m)

def Restricted (x w : ℕ) : Prop := g.Slot x w ∧ x ≠ g.low

def Released (x w : ℕ) : Prop := g.m ≤ x ∨ (g.low ≤ x ∧ x+w ≤ g.high)

def Edge (y : ℕ) : Prop := ∀ x w, g.Slot x w → y ≤ x ∨ x+w ≤ y

def freeBits (y : ℕ) := min (y-g.low) g.h + (y-g.m)

theorem freeBits_mono : Monotone g.freeBits := by
  intro x y h
  unfold freeBits
  omega

theorem freeBits_m : g.freeBits g.m = g.h := by
  have := g.high_le
  unfold high at this
  unfold freeBits
  omega

theorem freeBits_top {x : ℕ} (hx : g.m ≤ x) :
    g.freeBits x = g.h + (x-g.m) := by
  have := g.high_le
  unfold high at this
  unfold freeBits
  omega

theorem h_dvd_low : g.h ∣ g.low := dvd_mul_left _ _
theorem h_dvd_high : g.h ∣ g.high := dvd_add g.h_dvd_low (dvd_refl _)
theorem h_dvd_m : g.h ∣ g.m := dvd_mul_left _ _
theorem l_dvd_h : g.l ∣ g.h := dvd_mul_left _ _

theorem between_multiples {w x y : ℕ} (hx : w ∣ x) (hy : w ∣ y) (h : x < y) :
    x + w ≤ y := by
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hy hx)
  omega

variable {g} {x y w z : ℕ}

theorem Slot.l_dvd (h : g.Slot x w) : g.l ∣ x :=
  h.elim (fun a ↦ a.2.1) (fun a ↦ g.l_dvd_h.trans a.2.1)

theorem Slot.range (h : g.Slot x w) (v : g.Valid) : g.l ≤ w ∧ w ≤ g.h := by
  rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> exact ⟨by first | exact le_rfl | exact v.l_le,
    by first | exact le_rfl | exact v.l_le⟩

theorem Slot.end_le (h : g.Slot x w) : x+w ≤ g.m := by
  rcases h with ⟨rfl,hx,hl⟩ | ⟨rfl,hx,_,hm⟩
  · have := between_multiples hx (g.l_dvd_h.trans g.h_dvd_low) hl
    have := g.high_le
    unfold high at this
    omega
  · exact between_multiples hx g.h_dvd_m hm

theorem Slot.unique (h : g.Slot x w) (h' : g.Slot x z) : w = z := by
  unfold Slot at h h'
  omega

theorem Slot.before (h : g.Slot x w) (h' : g.Slot y z) (hxy : x < y) : x+w ≤ y := by
  rcases h with ⟨rfl,hd,_⟩ | ⟨rfl,hd,hl,_⟩
  · exact between_multiples hd h'.l_dvd hxy
  · rcases h' with ⟨_,_,hl'⟩ | ⟨_,hd',_⟩
    · omega
    · exact between_multiples hd hd' hxy

theorem Slot.start_edge (h : g.Slot x w) : g.Edge x := by
  intro a b ha
  exact (le_or_gt x a).imp_right (ha.before h)

theorem Slot.end_edge (h : g.Slot x w) : g.Edge (x+w) := by
  intro a b ha
  rcases lt_trichotomy x a with hlt | rfl | hgt
  · exact Or.inl (h.before ha hlt)
  · rw [h.unique ha]
    exact Or.inr le_rfl
  · have := ha.before h hgt
    omega

theorem edge_top (hm : g.m ≤ x) : g.Edge x :=
  fun _ _ h ↦ Or.inr (h.end_le.trans hm)

theorem edge_zero (g : Grid) : g.Edge 0 := fun _ _ _ ↦ Or.inl (Nat.zero_le _)

theorem Slot.cases (h : g.Slot x w) :
    g.Restricted x w ∨ (x = g.low ∧ w = g.h) := by
  by_cases he : x = g.low
  · unfold Slot at h
    exact Or.inr ⟨he,by omega⟩
  · exact Or.inl ⟨h,he⟩

theorem Restricted.outside (h : g.Restricted x w) : x+w ≤ g.low ∨ g.high ≤ x := by
  obtain ⟨h,hn⟩ := h
  rcases h with ⟨rfl,hd,hl⟩ | ⟨rfl,hd,hl,_⟩
  · exact Or.inl (between_multiples hd (g.l_dvd_h.trans g.h_dvd_low) hl)
  · exact Or.inr (between_multiples g.h_dvd_low hd (lt_of_le_of_ne hl (Ne.symm hn)))

theorem Restricted.bits (h : g.Restricted x w) : g.freeBits (x+w) = g.freeBits x := by
  have he := h.1.end_le
  have ho := h.outside
  unfold high at ho
  unfold freeBits
  omega

theorem Released.bits (h : g.Released x w) : g.freeBits (x+w) = g.freeBits x + w := by
  have h' := g.high_le
  unfold Released high at h
  unfold high at h'
  unfold freeBits
  omega

theorem Released.excludes (h : g.Released x w) (hr : g.Restricted y z)
    (hy : x ≤ y) (hy' : y < x+w) (hz : 0 < z) : False := by
  have he := hr.1.end_le
  have ho := hr.outside
  unfold Released at h
  omega

theorem Valid.free_slot (v : g.Valid) : g.Slot g.low g.h :=
  Or.inr ⟨rfl,g.h_dvd_low,le_rfl,(Nat.lt_add_of_pos_right v.h_pos).trans_le g.high_le⟩

theorem Valid.cover (v : g.Valid) (hx : x < g.m) :
    ∃ a w, g.Slot a w ∧ a ≤ x ∧ x < a+w := by
  by_cases hl : x < g.low
  · refine ⟨g.l*(x/g.l),g.l,Or.inl ⟨rfl,dvd_mul_right _ _,
      (Nat.mul_div_le _ _).trans_lt hl⟩,Nat.mul_div_le _ _,?_⟩
    simpa only [Nat.mul_succ] using Nat.lt_mul_div_succ x v.l_pos
  · have hh := Nat.mul_div_le x g.h
    have hhd : g.h ∣ g.h*(x/g.h) := dvd_mul_right _ _
    have hh' : x < g.h*(x/g.h)+g.h := by
      simpa only [Nat.mul_succ] using Nat.lt_mul_div_succ x v.h_pos
    refine ⟨_,_,Or.inr ⟨rfl,hhd,?_,hh.trans_lt hx⟩,hh,hh'⟩
    by_contra! hn
    have := between_multiples hhd g.h_dvd_low hn
    omega

theorem Edge.begins (h : g.Edge x) (v : g.Valid) (hx : x < g.m) :
    ∃ w, g.Slot x w := by
  obtain ⟨a,w,ha,h₁,h₂⟩ := v.cover hx
  have := h a w ha
  exact ⟨w, (show a = x by omega) ▸ ha⟩

end Erdos66.Grid
end
end F136
section F137


/-! A merger only acts on released positions. All older slots remain
entirely in one slot, including across a change of the epoch parameter. -/

section
namespace Erdos66.Grid
variable {g g' : Grid} {x w : ℕ}

def SameOrFree (g : Grid) (x w : ℕ) : Prop :=
  g.Restricted x w ∨ (g.low ≤ x ∧ x+w ≤ g.high)

structure Aligned (g g' : Grid) : Prop where
  grows : g'.m = g.m + g.h
  old : ∀ x w, g.Slot x w → g'.SameOrFree x w
  extra : g'.SameOrFree g.m g.h

theorem align_inside (v : g.Valid)
    (hm : g'.m = g.m + g.h) (hl : g'.l = g.l) (hh : g'.h = g.h)
    (ha : g'.high = g.low) : g.Aligned g' := by
  have hp := v.h_pos
  have he : g'.low + g.h = g.low := by rw [← hh]; exact ha
  constructor
  · exact hm
  · intro x w h
    rcases h with ⟨rfl,hx,hlo⟩ | ⟨rfl,hx,hlo,hhi⟩
    · by_cases hx' : x < g'.low
      · exact Or.inl ⟨Or.inl ⟨hl.symm,hl.symm ▸ hx,hx'⟩,hx'.ne⟩
      · have hend := between_multiples hx (g.l_dvd_h.trans g.h_dvd_low) hlo
        exact Or.inr ⟨le_of_not_gt hx',hend.trans_eq ha.symm⟩
    · exact Or.inl ⟨Or.inr ⟨hh.symm,hh.symm ▸ hx,by omega,by omega⟩, by omega⟩
  · have := g.high_le
    unfold high at this
    exact Or.inl ⟨Or.inr ⟨hh.symm,hh.symm ▸ g.h_dvd_m,by omega,by omega⟩,by omega⟩

theorem align_wrap (v : g.Valid) (v' : g'.Valid) (ha : g.a = 0)
    (hm : g'.m = g.m + g.h) (hl : g'.l = g.h) (hr : g'.r = 0) :
    g.Aligned g' := by
  have hhi : g'.high = g'.m := by rw [g'.m_decomp,hr,high]; simp
  have hlo : g.low = 0 := by rw [low, ha, zero_mul]
  have hv := v'.l_le
  have hp := v.h_pos
  constructor
  · exact hm
  · intro x w h
    rcases h with ⟨_,_,hlo'⟩ | ⟨rfl,hx,_,hhi'⟩
    · omega
    by_cases hx' : x < g'.low
    · exact Or.inl ⟨Or.inl ⟨hl.symm,hl.symm ▸ hx,hx'⟩,hx'.ne⟩
    · exact Or.inr ⟨le_of_not_gt hx',by omega⟩
  · unfold high at hhi
    unfold SameOrFree high
    exact Or.inr ⟨by omega,by omega⟩

theorem Valid.align (v : g.Valid) (B : ℕ → ℕ) : g.Aligned (advance B g) := by
  have v' := v.next B
  have hm := Valid.next_m (g := g) B
  by_cases ha : 0 < g.a
  · refine align_inside v hm ?_ ?_ ?_
    · rw [advance, if_pos ha]
    · rw [advance, if_pos ha]
      rfl
    · rw [advance, if_pos ha]
      change (g.a-1)*g.h + g.h = g.a*g.h
      rw [← Nat.succ_mul, show (g.a-1).succ = g.a by omega]
  · refine align_wrap v v' (by omega) hm ?_ ?_ <;> rw [advance, if_neg ha] <;>
      split_ifs <;> rfl

theorem Aligned.edge (h : g.Aligned g') (v' : g'.Valid) {y : ℕ}
    (hc : g'.Edge y) : g.Edge y := by
  intro a b hab
  rcases h.old a b hab with h | ⟨h₁,h₂⟩
  · exact hc a b h.1
  · have h := hc _ _ v'.free_slot
    unfold high at h₂
    omega

theorem previous_edge {B : ℕ → ℕ} {i j x : ℕ} (hij : i ≤ j)
    (hx : (schedule B j).Edge x) : (schedule B i).Edge x := by
  induction j, hij using Nat.le_induction with
  | base => exact hx
  | succ j hij ih =>
    exact ih (((valid B j).align B).edge (valid B (j+1)) hx)

theorem earlier_edges {B : ℕ → ℕ} {i j x w : ℕ} (hij : i ≤ j)
    (hx : (schedule B j).Slot x w) :
    (schedule B i).Edge x ∧ (schedule B i).Edge (x+w) :=
  ⟨previous_edge hij hx.start_edge, previous_edge hij hx.end_edge⟩

theorem lower_step {B : ℕ → ℕ} {j : ℕ} :
    let a := schedule B j
    let b := schedule B (j+1)
    a.Aligned b ∧ a.l ≤ b.l ∧ b.h ≤ 2*a.h := by
  refine ⟨(valid B j).align B,?_,(Valid.next_h B).2⟩
  rw [schedule, advance]
  have := (valid B j).l_le
  split_ifs <;> first | exact le_rfl | exact this

end Erdos66.Grid
end
end F137
section F138


/-! Read a position of any earlier word. Restricted digits are placed
at their starting bit. Their remaining bits contribute identity factors.
The cutoff y only clips free bits. In particular y=0 gives the zero-free-bit
projection without imposing any condition on a restricted digit. -/

section
noncomputable section
open Finset
open scoped Classical
namespace Erdos66
open Digit

abbrev Library := ℕ → ℕ → Word

def Radices (A : Library) : Prop := ∀ x w, (A x w).q = 2^w

namespace Word

def frozen (w : ℕ) : Word :=
  let F := (free w)
  ⟨F.q, {F.tile with D := {0}, lt := fun x hx ↦ by rw [mem_singleton.mp hx]; exact F.pos}, F.periodic⟩

@[simp] theorem frozen_q (w : ℕ) : (frozen w).q = 2^w := rfl
theorem frozen_D (w : ℕ) : (frozen w).D = {0} := rfl
theorem frozen_code (w x : ℕ) : (frozen w).code x = x%(2^w) := rfl

theorem frozen_join (w r : ℕ) : (frozen w).join (frozen r) = frozen (w+r) := by
  refine ext (pow_add _ _ _).symm ?_ ?_
  · intro x
    simp [join_D, frozen_D, packSet, pack]
  intro x
  exact congrArg (fun W ↦ W.code x) (free_join w r)

theorem frozen_zero : frozen 0 = free 0 := by
  refine ext rfl (fun x ↦ ?_) (fun _ ↦ rfl)
  simp [frozen_D, free_D]

theorem gather_frozen {f : ℕ → Word} {x w : ℕ}
    (h : ∀ i, x ≤ i → i < x+w → f i = frozen 1) :
    gather f x w = frozen w := by
  induction w with
  | zero => rw [gather, frozen_zero]
  | succ w ih =>
    rw [gather, ih (fun i hi hi' ↦ h i hi (by omega)), h _ (by omega) (by omega), frozen_join]

end Word

namespace Grid
variable (g : Grid) (A : Library)

def inside (i : ℕ) : Prop := ∃ x w, g.Restricted x w ∧ x < i ∧ i < x+w

def atom (y i : ℕ) : Word :=
  if h : ∃ w, g.Restricted i w then A i h.choose
  else if g.inside i then Word.free 0
  else if i < y then Word.free 1 else Word.frozen 1

def slice (y x w : ℕ) : Word := Word.gather (g.atom A y) x w
def full (x w : ℕ) : Word := g.slice A (x+w) x w
def lower : Word := g.full A 0 g.m

theorem slice_add (y x w r : ℕ) :
    g.slice A y x (w+r) = (g.slice A y x w).join (g.slice A y (x+w) r) :=
  Word.gather_add _ _ _ _

theorem slice_zero (y x : ℕ) : g.slice A y x 0 = Word.free 0 := rfl

theorem full_zero (x : ℕ) : g.full A x 0 = Word.free 0 := rfl

theorem full_eq {x w y : ℕ} (h : x+w ≤ y) :
    g.full A x w = g.slice A y x w := by
  apply Word.gather_eq
  intro i _ hi
  simp only [atom, hi, hi.trans_le h, ↓reduceIte]

theorem full_add (x w r : ℕ) :
    g.full A x (w+r) = (g.full A x w).join (g.full A (x+w) r) := by
  rw [full, slice_add, full_eq g A (by omega : x+w ≤ x+(w+r)), full, add_assoc]

variable {g} {x w : ℕ}

theorem Restricted.start (hr : g.Restricted x w) (y : ℕ) : g.atom A y x = A x w := by
  have h : ∃ z, g.Restricted x z := ⟨w,hr⟩
  rw [atom, dif_pos h, h.choose_spec.1.unique hr.1]

theorem inside.atom_unit {i : ℕ} (h : g.inside i) (y : ℕ) :
    g.atom A y i = Word.free 0 := by
  have hn : ¬∃ w, g.Restricted i w := by
    obtain ⟨x,w,hr,h₁,h₂⟩ := h
    rintro ⟨z,hz⟩
    exact h₂.not_ge (hr.1.before hz.1 h₁)
  rw [atom, dif_neg hn, if_pos h]

theorem Restricted.word (hr : g.Restricted x w) (v : g.Valid) (y : ℕ) :
    g.slice A y x w = A x w := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (v.l_pos.trans_le (hr.1.range v).1).ne'
  rw [Nat.succ_eq_one_add] at hr ⊢
  rw [slice_add, slice, Word.gather_one, hr.start, slice,
    Word.gather_const (n := 0) (by
      intro i h₁ h₂
      exact inside.atom_unit A ⟨x,1+w,hr,by omega,by omega⟩ y), mul_zero, Word.join_empty]

theorem Restricted.full (hr : g.Restricted x w) (v : g.Valid) :
    g.full A x w = A x w := hr.word A v _

theorem Released.atom {i : ℕ} (hr : g.Released x w) (v : g.Valid)
    (h₁ : x ≤ i) (h₂ : i < x+w) (y : ℕ) :
    g.atom A y i = if i < y then Word.free 1 else Word.frozen 1 := by
  have hn : ¬∃ z, g.Restricted i z := by
    rintro ⟨z,hz⟩
    exact hr.excludes hz h₁ h₂ (v.l_pos.trans_le (hz.1.range v).1)
  have hi : ¬ g.inside i := by
    rintro ⟨a,z,hz,ha,hz'⟩
    have ho := hz.outside
    have he := hz.1.end_le
    unfold Released at hr
    omega
  rw [Grid.atom, dif_neg hn, if_neg hi]

theorem Released.all_free (hr : g.Released x w) (v : g.Valid) {y : ℕ} (hy : x+w ≤ y) :
    g.slice A y x w = Word.free w := by
  simpa only [slice, mul_one] using Word.gather_const (f := g.atom A y) (n := 1) (x := x) (w := w)
    (fun _ h₁ h₂ ↦ (hr.atom A v h₁ h₂ y).trans (if_pos (h₂.trans_le hy)))

theorem Released.full (hr : g.Released x w) (v : g.Valid) :
    g.full A x w = Word.free w := hr.all_free A v le_rfl

theorem Released.frozen (hr : g.Released x w) (v : g.Valid) {y : ℕ} (hy : y ≤ x) :
    g.slice A y x w = Word.frozen w := by
  apply Word.gather_frozen
  exact fun _ h₁ h₂ ↦ (hr.atom A v h₁ h₂ y).trans (if_neg (not_lt.mpr (hy.trans h₁)))

theorem Released.clip (hr : g.Released x w) (v : g.Valid) (y : ℕ) :
    let k := min w (y-x)
    g.slice A y x w = (Word.free k).join (Word.frozen (w-k)) := by
  dsimp only
  by_cases hy : y ≤ x
  · rw [hr.frozen A v hy, Nat.sub_eq_zero_of_le hy, Nat.min_zero, Nat.sub_zero, Word.empty_join]
  let k := min w (y-x)
  have e : k+(w-k) = w := by omega
  have hL : g.Released x k := by unfold Released at hr ⊢; omega
  have hR : g.Released (x+k) (w-k) := by unfold Released at hr ⊢; omega
  rw [← e, slice_add, e]
  rw [hL.all_free A v (by omega : x+k ≤ y)]
  by_cases hw : w ≤ y-x
  · have ek : k = w := min_eq_left hw
    rw [ek, min_eq_left hw, Nat.sub_self, slice_zero, Word.frozen_zero]
  · rw [hR.frozen A v (by omega : y ≤ x+k)]

end Grid
end Erdos66
end
end
end F138
section F139


/-! Induction on aligned segments, with both endpoints included as cuts. -/

section
noncomputable section
open Finset
open scoped Classical
namespace Erdos66.Grid
variable {g : Grid} {A A' : Library} {x w y : ℕ}

theorem segment_induction (v : g.Valid) {P : ℕ → ℕ → Prop}
    (empty : ∀ a, g.Edge a → P a 0)
    (atom : ∀ a z, g.Slot a z → P a z)
    (top : ∀ a z, g.m ≤ a → P a z)
    (join : ∀ a z r, g.Edge a → g.Edge (a+z) → g.Edge (a+(z+r)) →
      P a z → P (a+z) r → P a (z+r))
    (hx : g.Edge x) (hw : g.Edge (x+w)) : P x w := by
  induction w using Nat.strong_induction_on generalizing x with
  | h w ih =>
    by_cases hz : w = 0
    · exact hz.symm ▸ empty x hx
    by_cases htop : g.m ≤ x
    · exact top x w htop
    obtain ⟨z,ha⟩ := hx.begins v (lt_of_not_ge htop)
    have hp := v.l_pos.trans_le (ha.range v).1
    have hle := hw x z ha
    have hzr : z + (w-z) = w := by omega
    have h' : g.Edge (x+z+(w-z)) := by rwa [add_assoc,hzr]
    have h'' : g.Edge (x+(z+(w-z))) := by rwa [hzr]
    exact hzr ▸ join x z (w-z) hx ha.end_edge h'' (atom x z ha)
      (ih (w-z) (by omega) ha.end_edge h')

theorem lower_induction (v : g.Valid) {P : ℕ → ℕ → Prop}
    (empty : ∀ a, g.Edge a → P a 0)
    (atom : ∀ a z, g.Slot a z → P a z)
    (join : ∀ a z r, P a z → P (a+z) r → P a (z+r)) :
    P 0 g.m := by
  refine segment_induction v (P := fun a z ↦ a+z ≤ g.m → P a z)
    (fun a ha _ ↦ empty a ha) (fun a z h _ ↦ atom a z h) ?_ ?_ (edge_zero _)
    (edge_top (by omega)) (by omega)
  · intro a z ha h
    rw [show z=0 by omega]
    exact empty a (edge_top ha)
  intro a z r _ _ _ h₁ h₂ h
  exact join a z r (h₁ (by omega)) (h₂ (by omega))

theorem Released.radix (hr : g.Released x w) (A : Library) (v : g.Valid) (y : ℕ) :
    (g.slice A y x w).q = 2^w := by
  rw [hr.clip A v y, Word.join_q, Word.free_q, Word.frozen_q, ← pow_add]
  rw [Nat.add_sub_of_le (min_le_left _ _)]

theorem Slot.radix (h : g.Slot x w) (v : g.Valid) (hA : Radices A) (y : ℕ) :
    (g.slice A y x w).q = 2^w := by
  rcases h.cases with hr | ⟨h₁,h₂⟩
  · rw [hr.word A v y, hA]
  · exact Released.radix (g := g) (Or.inr ⟨h₁.ge,by rw [h₁,h₂]; exact le_rfl⟩) A v y

theorem slice_radix (v : g.Valid) (hA : Radices A) (y : ℕ)
    (hx : g.Edge x) (hw : g.Edge (x+w)) :
    (g.slice A y x w).q = 2^w := by
  refine segment_induction v (P := fun x w ↦ (g.slice A y x w).q = 2^w)
    (fun _ _ ↦ rfl) (fun _ _ h ↦ h.radix v hA y)
    (fun _ _ h ↦ Released.radix (g := g) (Or.inl h) A v y) ?_ hx hw
  intro a z r _ _ _ h₁ h₂
  rw [slice_add, Word.join_q, h₁, h₂, pow_add]

theorem full_radix (v : g.Valid) (hA : Radices A) (hx : g.Edge x) (hw : g.Edge (x+w)) :
    (g.full A x w).q = 2^w := slice_radix v hA _ hx hw

theorem lower_radix (v : g.Valid) (hA : Radices A) :
    (g.lower A).q = 2^g.m := full_radix v hA (edge_zero _) (edge_top (by omega))

theorem slice_congr (hw : g.Edge (x+w))
    (h : ∀ i r, x ≤ i → i+r ≤ x+w → g.Restricted i r → A i r = A' i r) :
    g.slice A y x w = g.slice A' y x w := by
  refine Word.gather_eq fun i hi hi' ↦ ?_
  unfold atom
  split_ifs with he
  · have hs := he.choose_spec.1
    have hend := hw _ _ hs
    exact h i _ hi (by omega) he.choose_spec
  all_goals rfl

theorem slice_smaller (hw : g.Edge (x+w)) (hne : ¬g.Restricted x w)
    (h : ∀ i r, r < w → A i r = A' i r) :
    g.slice A y x w = g.slice A' y x w := by
  apply slice_congr hw
  intro i r hi hr hrs
  apply h
  by_contra! h'
  have e : i = x := by omega
  have e' : r = w := by omega
  exact hne (e ▸ e' ▸ hrs)

end Erdos66.Grid
end
end
end F139
section F140


/-! Uniform cost of the initial segment in the ideal convolution.
    The cutoff may move arbitrarily with the target. -/

section
noncomputable section
open Finset Filter Real
open scoped Topology Classical
namespace Erdos66
open Arcsine

theorem ideal_left_cut {c : ℝ} (hc : 0 < c) {m n K : ℕ}
    (hk : 0 < K) (h : (K^2+1)*m + 2 ≤ n) :
    conv (cut (weight c) 0 m) (weight c) n ≤ c * log ((n : ℝ)+2) * (2 / (K : ℝ)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ n)
  have hc0 := mul_nonneg hc.le
    (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (r+2)] :
      1 ≤ ((r+2 : ℕ) : ℝ) + 2))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (left_tail hk
    (by omega : (K^2+1)*m ≤ r)) hc0)
  rw [conv, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ', mul_sum]
  simp only [cut, Nat.zero_le, true_and, weight_zero, ite_self, zero_mul, mul_zero, zero_add]
  refine sum_le_sum fun p hp ↦ ?_
  by_cases ht : p.1+1 < m
  · simp only [ht, show p.1 < m by omega, ↓reduceIte]
    exact shifted_product_le hc hp
  · simp only [ht, ↓reduceIte, zero_mul]
    exact mul_nonneg hc0 (by split_ifs; exact mul_nonneg (pos _).le (pos _).le; exact le_rfl)

theorem ideal_pair_cut {c : ℝ} (hc : 0 < c) {m n K : ℕ}
    (hk : 0 < K) (h : (K^2+1)*m + 2 ≤ n) {r : ℕ} (hr : r ≤ m) (a b : ℕ) :
    conv (cut (weight c) 0 r) (cut (weight c) a b) n ≤
      c * log ((n : ℝ)+2) * (2 / (K : ℝ)) := by
  refine le_trans ?_ (ideal_left_cut hc hk h)
  unfold conv
  refine sum_le_sum fun p _ ↦ ?_
  have h1 : cut (weight c) 0 r p.1 ≤ cut (weight c) 0 m p.1 := by
    have hp := weight_nonneg c p.1
    unfold cut
    split_ifs <;> first | omega | linarith
  have h2 : cut (weight c) a b p.2 ≤ weight c p.2 := by
    unfold cut
    split_ifs
    · exact le_rfl
    · exact weight_nonneg _ _
  exact mul_le_mul h1 h2 (cut_nonneg (weight_nonneg c) _ _ _) (cut_nonneg (weight_nonneg c) _ _ _)

theorem ideal_pair_uniform {c : ℝ} (hc : 0 < c) {X : ℕ → ℕ} (hX : StrictMono X)
    (hgap : ∀ C : ℕ, ∀ᶠ j in atTop, C * X j + 2 ≤ X (j+1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ n ≥ X (j+1), ∀ r ≤ X j, ∀ a b,
      conv (cut (weight c) 0 r) (cut (weight c) a b) n ≤ ε * log n := by
  obtain ⟨K,hK⟩ := exists_nat_gt (4*c / ε)
  have hk : 0 < (K : ℝ) := (by positivity : 0 < 4*c / ε).trans hK
  have hkn : 0 < K := by exact_mod_cast hk
  have he : 4*c / (K : ℝ) ≤ ε := by
    rw [div_le_iff₀ hk, mul_comm ε]
    exact ((div_lt_iff₀ hε).mp hK).le
  have hlog : ∀ᶠ n : ℕ in atTop, log ((n : ℝ)+2) ≤ 2 * log n ∧ 0 < log n := by
    filter_upwards [log_add_two_ratio.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      tendsto_log_nat.eventually (eventually_gt_atTop 0)] with n hn hn'
    exact ⟨((div_lt_iff₀ hn').mp hn).le, hn'⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hlog
  filter_upwards [hgap (K^2+1), hX.tendsto_atTop.eventually (eventually_ge_atTop N)]
    with j hj hj'
  intro n hn r hr a b
  obtain ⟨hn₁,hn₂⟩ := hN n (hj'.trans ((hX (Nat.lt_succ_self _)).le.trans hn))
  calc
    _ ≤ _ := ideal_pair_cut hc hkn (hj.trans hn) hr a b
    _ ≤ c * (2 * log n) * (2 / (K : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn₁ hc.le) (by positivity)
    _ = 4*c / (K : ℝ) * log n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he hn₂.le

end Erdos66
end
end
end F140
section F141


/-! The full tail from the two uniform estimates of Sections 6 and 7. -/

section
noncomputable section
open Finset Filter Real
open scoped Topology Classical
namespace Erdos66

def StageGood (c : ℝ) (X : ℕ → ℕ) (A : Set ℕ) (j : ℕ) (ε : ℝ) : Prop :=
  let t := X j
  let u := X (j+1)
  let v := X (j+2)
  let f := memWeight A
  let g := weight c
  ∀ n : ℕ,
    |conv (cut f u v) (cut f u v) n - conv (cut g u v) (cut g u v) n| ≤ ε * log u ∧
    |conv (cut f t u) (cut f u v) n - conv (cut g t u) (cut g u v) n| ≤ ε * log u ∧
    conv (cut f 0 t) (cut f u v) n ≤ ε * log u

theorem memWeight_nonneg (A : Set ℕ) (x : ℕ) : 0 ≤ memWeight A x := by
  unfold memWeight
  split_ifs <;> norm_num

theorem stageGood_mono {c : ℝ} {X : ℕ → ℕ} {A : Set ℕ} {j : ℕ} {ε δ : ℝ}
    (h : StageGood c X A j ε) (he : ε ≤ δ) (hx : 1 ≤ X (j+1)) :
    StageGood c X A j δ := by
  intro n
  have he' := mul_le_mul_of_nonneg_right he (log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ X (j+1)))
  exact ⟨(h n).1.trans he', (h n).2.1.trans he', (h n).2.2.trans he'⟩

theorem stageGood_estimate {c : ℝ} {X : ℕ → ℕ} (hX : StrictMono X)
    {A : Set ℕ} {j n : ℕ} {ε : ℝ} (he : 0 ≤ ε) (hn : X (j+1) ≤ n)
    (h : StageGood c X A j ε)
    (hi : conv (cut (weight c) 0 (X j)) (cut (weight c) (X (j+1)) (X (j+2))) n ≤ ε * log n) :
    let t := X j
    let u := X (j+1)
    let v := X (j+2)
    let f := memWeight A
    let g := weight c
    |(conv (cut f u v) (cut f u v) n + 2 * conv (cut f t u) (cut f u v) n +
      2 * conv (cut f 0 t) (cut f u v) n) -
     (conv (cut g u v) (cut g u v) n + 2 * conv (cut g t u) (cut g u v) n +
      2 * conv (cut g 0 t) (cut g u v) n)| ≤ 5 * (ε * log n) := by
  have hlog : ε * log (X (j+1)) ≤ ε * log n := by
    exact mul_le_mul_of_nonneg_left (log_le_log (Nat.cast_pos.mpr
      ((Nat.succ_pos j).trans_le (hX.id_le _))) (by exact_mod_cast hn)) he
  obtain ⟨h₁,h₂,h₃⟩ := h n
  have h₄ := conv_cut_nonneg (memWeight_nonneg A) 0 (X j) (X (j+1)) (X (j+2)) n
  have h₅ := conv_cut_nonneg (weight_nonneg c) 0 (X j) (X (j+1)) (X (j+2)) n
  rw [abs_le] at h₁ h₂
  dsimp only
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃,hi,h₄,h₅,hlog]

theorem exists_stage {X : ℕ → ℕ} (hX : StrictMono X)
    {J n : ℕ} (hn : X (J+2) ≤ n) :
    ∃ j ≥ J, X (j+2) ≤ n ∧ n < X (j+3) := by
  have h : ∃ i : ℕ, n < X (i+3) :=
    ⟨n, (show n < n+3 by omega).trans_le (hX.id_le _)⟩
  let j := Nat.find h
  have hj : n < X (j+3) := Nat.find_spec h
  refine ⟨j, ?_, ?_, hj⟩
  · have := hX.lt_iff_lt.mp (hn.trans_lt hj)
    omega
  by_cases hz : j = 0
  · exact (hX.monotone (by omega : j+2 ≤ J+2)).trans hn
  · have hmin : ¬ n < X (j-1+3) := Nat.find_min h (show j-1 < j by omega)
    rwa [show j-1+3 = j+2 by omega, not_lt] at hmin

theorem tail_estimate {c : ℝ} (hc : 0 < c) {X : ℕ → ℕ} (hX : StrictMono X)
    (hgap : ∀ C : ℕ, ∀ᶠ j in atTop, C * X j + 2 ≤ X (j+1))
    {A : Set ℕ} {ε : ℝ} (he : 0 < ε)
    (h : ∀ᶠ j in atTop, StageGood c X A j ε) :
    ∀ᶠ n : ℕ in atTop,
      |conv (memWeight A) (memWeight A) n - ideal c n| ≤ 10 * (ε * log n) := by
  obtain ⟨J,hJ⟩ := eventually_atTop.1 ((h.and (hgap 2)).and (ideal_pair_uniform hc hX hgap he))
  filter_upwards [eventually_ge_atTop (X (J+2))] with n hn
  obtain ⟨j,hj,hv,hw⟩ := exists_stage hX hn
  have hu := (hX (Nat.lt_succ_self (j+1))).le
  have ht := (hX (Nat.lt_succ_self j)).le
  obtain ⟨⟨h₁,_⟩,g₁⟩ := hJ j hj
  obtain ⟨⟨h₂,hgap'⟩,g₂⟩ := hJ (j+1) (by omega)
  have half : 2 * X (j+1) ≤ n := (Nat.le_add_right _ 2).trans (hgap'.trans hv)
  have h₃ := stageGood_estimate hX he.le (hu.trans hv) h₁
    (g₁ n (hu.trans hv) _ le_rfl _ _)
  have h₄ := stageGood_estimate hX he.le hv h₂ (g₂ n hv _ le_rfl _ _)
  change |conv (memWeight A) (memWeight A) n - conv (weight c) (weight c) n| ≤ _
  rw [full_tail_identity _ ht hu hv hw half, full_tail_identity (weight c) ht hu hv hw half]
  dsimp only at h₃ h₄
  rw [abs_le] at h₃ h₄ ⊢
  constructor <;> linarith only [h₃.1,h₃.2,h₄.1,h₄.2]

theorem ordered_limit_of_stage_estimates {c : ℝ} (hc : 0 < c) {X : ℕ → ℕ} (hX : StrictMono X)
    (hgap : ∀ C : ℕ, ∀ᶠ j in atTop, C * X j + 2 ≤ X (j+1))
    {A : Set ℕ} (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, StageGood c X A j ε) :
    Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
      (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) / log n) atTop (𝓝 c) := by
  have hd : Tendsto (fun n : ℕ ↦ (conv (memWeight A) (memWeight A) n - ideal c n) /
      log n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have he' : 0 < ε/20 := by positivity
    filter_upwards [tail_estimate hc hX hgap he' (h _ he'),
      tendsto_log_nat.eventually (eventually_gt_atTop 0)] with n hn hn'
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hn', div_lt_iff₀ hn']
    exact hn.trans_lt (by linarith [mul_pos he hn'])
  have h' := hd.add (tendsto_ideal hc)
  rw [zero_add] at h'
  refine h'.congr fun n ↦ ?_
  rw [sub_div, sub_add_cancel, conv_memWeight]

end Erdos66
end
end
end F141
section F142


/-! Finite experiments suffice. Take the failure threshold simultaneously for
all horizons, then pass to one set using agreement on every finite interval. -/

section
noncomputable section
open Finset Filter Real
open scoped Topology Classical
namespace Erdos66

theorem choose_slow {P : ℕ → ℕ → Prop} (h : ∀ k, ∀ᶠ j in atTop, P k j) :
    ∃ a : ℕ → ℕ, Tendsto a atTop atTop ∧ ∀ᶠ j in atTop, P (a j) j := by
  refine ⟨fun j ↦ Nat.findGreatest (fun k ↦ P k j) j, tendsto_atTop.2 ?_, ?_⟩
  · intro k
    filter_upwards [h k, eventually_ge_atTop k] with j hj hkj
    exact Nat.le_findGreatest (P := fun k ↦ P k j) hkj hj
  · filter_upwards [h 0] with j hj
    exact Nat.findGreatest_spec (P := fun k ↦ P k j) (Nat.zero_le j) hj

theorem cut_eq_on_prefix {A B : Set ℕ} {a b m : ℕ} (hb : b ≤ m)
    (h : ∀ x < m, x ∈ A ↔ x ∈ B) :
    cut (memWeight A) a b = cut (memWeight B) a b := by
  funext x
  unfold cut
  split_ifs with hx
  · simp only [memWeight, h x (hx.2.trans_le hb)]
  · exact rfl

theorem stageGood_local {c : ℝ} {X : ℕ → ℕ} (hX : StrictMono X)
    {A B : Set ℕ} {j : ℕ} {ε : ℝ} (h : ∀ x < X (j+2), x ∈ A ↔ x ∈ B) :
    StageGood c X A j ε ↔ StageGood c X B j ε := by
  unfold StageGood
  dsimp only
  rw [cut_eq_on_prefix le_rfl h, cut_eq_on_prefix (hX.monotone (by omega : j+1 ≤ j+2)) h,
    cut_eq_on_prefix (hX.monotone (by omega : j ≤ j+2)) h]

theorem prefix_compactness {X : ℕ → ℕ} (hX : StrictMono X) {c : ℝ} {e : ℕ → ℝ} {J : ℕ}
    (h : ∀ N : ℕ, ∃ A : Set ℕ, (∀ x ∈ A, 0 < x) ∧
      ∀ j ∈ Ico J N, StageGood c X A j (e j)) :
    ∃ A : Set ℕ, (∀ x ∈ A, 0 < x) ∧ ∀ᶠ j in atTop, StageGood c X A j (e j) := by
  choose B hpos hgood using h
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let A := {x | ∀ᶠ N in u, x ∈ B N}
  refine ⟨A, ?_, ?_⟩
  · intro x hx
    obtain ⟨N,hN⟩ := (show ∀ᶠ N in u, x ∈ B N from hx).exists
    exact hpos N x hN
  · filter_upwards [eventually_ge_atTop J] with j hj
    have hmem : ∀ᶠ N in u, ∀ x ∈ range (X (j+2)), x ∈ B N ↔ x ∈ A := by
      apply (eventually_all_finset _).2
      intro x _
      by_cases hx : x ∈ A
      · exact (show ∀ᶠ N in u, x ∈ B N from hx).mono fun _ hn ↦ iff_of_true hn hx
      · have h' : ∀ᶠ N in u, x ∉ B N := Ultrafilter.eventually_not.mpr hx
        exact h'.mono fun _ hn ↦ iff_of_false hn hx
    have ht : ∀ᶠ N in u, j < N := (eventually_gt_atTop j).filter_mono (Ultrafilter.of_le _)
    obtain ⟨N,hN,hN'⟩ := (hmem.and ht).exists
    exact (stageGood_local hX (fun x hx ↦ hN x (mem_range.mpr hx))).mp
      (hgood N j (mem_Ico.mpr ⟨hj,hN'⟩))

theorem exists_avoiding {Ω : Type*} {s : Finset Ω} {w : Ω → ℝ} (hs : ∑ x ∈ s, w x = 1)
    {E : Ω → Prop} (h : eventMass s w E < 1) : ∃ x ∈ s, ¬ E x := by
  by_contra! hh
  rw [eventMass, filter_true_of_mem hh, hs] at h
  exact (lt_irrefl _ h)

theorem exists_finite_horizon {Ω : Type*} {s : Finset Ω} {w : Ω → ℝ}
    (hw : ∀ x ∈ s, 0 ≤ w x) (hs : ∑ x ∈ s, w x = 1)
    {E : ℕ → Ω → Prop} {J N : ℕ}
    (h : ∀ j ∈ Ico J N, eventMass s w (E j) ≤ (1/4 : ℝ) * (1/2)^j) :
    ∃ x ∈ s, ∀ j ∈ Ico J N, ¬ E j x := by
  have h₁ : eventMass s w (fun x ↦ ∃ j ∈ Ico J N, E j x) < 1 := by
    refine (eventMass_union_bound hw (Ico J N) E).trans_lt ((sum_le_sum h).trans_lt ?_)
    rw [← mul_sum]
    have h₂ : (∑ j ∈ Ico J N, (1 / 2 : ℝ)^j) ≤ ∑ j ∈ range N, (1 / 2 : ℝ)^j :=
      sum_le_sum_of_subset_of_nonneg (fun _ hm ↦ mem_range.mpr (mem_Ico.mp hm).2)
        fun _ _ _ ↦ by positivity
    linarith [sum_geometric_two_le N]
  obtain ⟨x,hx,hx'⟩ := exists_avoiding hs h₁
  exact ⟨x,hx,fun j hj h' ↦ hx' ⟨j,hj,h'⟩⟩

theorem ordered_limit_of_finite_experiments {Ω : ℕ → Type*}
    {s : ∀ N, Finset (Ω N)} {w : ∀ N, Ω N → ℝ} {A : ∀ N, Ω N → Set ℕ}
    {c : ℝ} (hc : 0 < c) {X : ℕ → ℕ} (hX : StrictMono X)
    (hgap : ∀ C : ℕ, ∀ᶠ j in atTop, C * X j + 2 ≤ X (j+1))
    (hw : ∀ N, ∀ ω ∈ s N, 0 ≤ w N ω) (hs : ∀ N, ∑ ω ∈ s N, w N ω = 1)
    (ha : ∀ N, ∀ ω ∈ s N, ∀ x ∈ A N ω, 0 < x)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ N > j,
      eventMass (s N) (w N) (fun ω ↦ ¬ StageGood c X (A N ω) j ε) ≤ (1/4 : ℝ) * (1/2)^j) :
    ∃ A : Set ℕ, (∀ x ∈ A, 0 < x) ∧ Tendsto (fun n : ℕ ↦
      (((antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) / log n) atTop (𝓝 c) := by
  obtain ⟨a,ha₁,ha₂⟩ := choose_slow (fun k : ℕ ↦ h (1/((k:ℝ)+1)) (by positivity))
  let e (j : ℕ) := (1 : ℝ) / ((a j : ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp ha₁
  obtain ⟨J,hJ⟩ := eventually_atTop.1 ha₂
  have hfin : ∀ N : ℕ, ∃ B : Set ℕ, (∀ x ∈ B, 0 < x) ∧
      ∀ j ∈ Ico J N, StageGood c X B j (e j) := by
    intro N
    obtain ⟨ω,hω,hω'⟩ := exists_finite_horizon (hw N) (hs N) (J := J) (N := N)
      (E := fun j ω ↦ ¬ StageGood c X (A N ω) j (e j))
      (fun j hj ↦ hJ j (mem_Ico.mp hj).1 N (mem_Ico.mp hj).2)
    exact ⟨A N ω,ha N ω hω, fun j hj ↦ not_not.mp (hω' j hj)⟩
  obtain ⟨B,hB,hB'⟩ := prefix_compactness hX hfin
  refine ⟨B,hB,ordered_limit_of_stage_estimates hc hX hgap ?_⟩
  intro ε hε
  filter_upwards [he.eventually (gt_mem_nhds hε),hB'] with j hj hj'
  exact stageGood_mono hj' (le_of_lt hj) ((Nat.succ_pos j).trans_le (hX.id_le _))

end Erdos66
end
end
end F142
section F143


/-! Each width chooses its own accuracy, independently of the schedule.
    Every fixed accuracy and cost target is attained for all larger widths. -/

section
noncomputable section
open Finset Filter Real
open scoped Classical Topology
namespace Erdos66
open Remote Digit

def precision (d : ℕ) := exp (-((2:ℝ)^(512*d))) / 4

theorem precision_pos (d : ℕ) : 0 < precision d := by unfold precision; positivity
theorem precision_le (d : ℕ) : precision d ≤ exp (-((2:ℝ)^(512*d))) :=
  div_le_self (exp_pos _).le (by norm_num)
theorem precision_lt (d : ℕ) : precision d < 1/2 := by
  have h : exp (-((2:ℝ)^(512*d))) ≤ 1 := exp_le_one_iff.mpr (by simp)
  unfold precision
  linarith

theorem precision_anti : Antitone precision := by
  intro a b hab
  exact div_le_div_of_nonneg_right (exp_le_exp.mpr (neg_le_neg
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hab)))) (by norm_num)

theorem Digit.Tile.Good.relax {q : ℕ} {A : Tile q} {δ δ' C C' : ℝ}
    (h : A.Good δ C) (hδ : δ ≤ δ') (hc : C ≤ C') : A.Good δ' C' where
  lo := h.lo
  hi := h.hi.trans hc
  det := h.det
  edge := h.edge
  flat t ht := (h.flat t ht).trans (mul_le_mul_of_nonneg_right hδ (A.table A).mean_nonneg)
  repeats t ht := (h.repeats t ht).trans (mul_le_mul_of_nonneg_right hδ (A.table A).mean_nonneg)
  records := h.records.trans (mul_le_mul_of_nonneg_right hδ
    (log_nonneg (by exact_mod_cast (show 1 ≤ q from A.pos))))

namespace Word

def fiber (W : Word) (a : ℕ) := W.D.filter (fun x ↦ W.code x = W.code a)

theorem fiber_sub (W : Word) (a : ℕ) : W.fiber a ⊆ W.D := filter_subset _ _

theorem mem_fiber (W : Word) (a x : ℕ) :
    x ∈ W.fiber a ↔ x ∈ W.D ∧ W.code x = W.code a := mem_filter

def cost (W : Word) := log (log W.q)
def coarse (W : Word) := W.cost * (log W.q)^3
def fine (W : Word) := 20 * W.cost^2

structure Tested (W : Word) (P : Finset ℕ) : Prop where
  full : CyclicBound W.q P W.D (W.coarse * (1+(P.card:ℝ)/√(W.q:ℝ)))
  label : ∀ a, CyclicBound W.q P (W.fiber a)
    (W.fine + 20*((P.card:ℝ)/√(W.q:ℝ)/(hashSize W.q:ℝ)))

structure Quality (W : Word) (d : ℕ) (S : Finset (Finset ℕ)) : Prop where
  core : W.tile.Good (precision d) W.cost
  old : ∀ P ∈ S, W.Tested P

theorem Quality.weaken {W : Word} {d d' : ℕ} {S : Finset (Finset ℕ)}
    (h : W.Quality d S) (hd : d' ≤ d) : W.Quality d' S :=
  ⟨h.core.relax (precision_anti hd) le_rfl,h.old⟩

end Word

def Admissible (q : ℕ) (S : Finset (Finset ℕ)) : Prop :=
  (S.card:ℝ) ≤ (log q)^5 ∧ ∀ P ∈ S, P ⊆ range q

theorem quality_eventually (hf : FiniteInput) (d : ℕ) :
    ∀ᶠ w : ℕ in atTop, ∀ S, Admissible (2^w) S →
      ∃ W : Word, W.q = 2^w ∧ W.Quality d S := by
  obtain ⟨C,_,hC⟩ := hf (precision d) (precision_pos d) (precision_lt d)
  have hp : Tendsto (fun w : ℕ ↦ (2:ℕ)^w) atTop atTop :=
    tendsto_atTop_mono (fun w ↦ ((show w < (2:ℕ)^w from Nat.lt_two_pow_self)).le) tendsto_id
  filter_upwards [hp.eventually hC, hp.eventually
    (loglog_nat_atTop.eventually (eventually_ge_atTop C))] with w hw hcost
  intro S hs
  obtain ⟨A,ha,hfull,hlabel⟩ := hw S hs.1 hs.2
  let W : Word := ⟨2^w,A.modulo,A.periodic_modulo⟩
  refine ⟨W,rfl,ha.modulo.relax le_rfl hcost,?_⟩
  intro P hP
  constructor
  · have hl : 0 ≤ log ((2^w : ℕ) : ℝ) :=
      log_nonneg (by exact_mod_cast (show 1 ≤ (2:ℕ)^w by exact A.pos))
    exact (hfull P hP).weaken (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcost (pow_nonneg hl _)) (by positivity))
  · intro a
    have he : W.fiber a = A.D.filter (fun x ↦ A.τ x = A.modulo.τ a) := by
      refine filter_congr fun x hx ↦ ?_
      change (A.modulo.τ x).val = (A.modulo.τ a).val ↔ _
      rw [A.modulo_eq hx, Fin.val_inj]
    rw [he]
    exact hlabel P hP _

structure Supply where
  threshold : ℕ → ℕ
  select : ℕ → Finset (Finset ℕ) → Word
  radix : ∀ w S, (select w S).q = 2^w
  quality : ∀ d w, threshold d ≤ w → ∀ S, Admissible (2^w) S → (select w S).Quality d S

theorem supply_exists (hf : FiniteInput) : Nonempty Supply := by
  obtain ⟨k,hk,hk'⟩ := choose_slow (quality_eventually hf)
  let Works (w : ℕ) (S : Finset (Finset ℕ)) :=
    ∃ W : Word, W.q = 2^w ∧ W.Quality (k w) S
  let select := fun w S ↦ if h : Works w S then h.choose else Word.free w
  have hselect (w S) : (select w S).q = 2^w := by
    unfold select
    split_ifs with h
    · exact h.choose_spec.1
    · rfl
  have he (d : ℕ) := eventually_atTop.mp (hk'.and (hk.eventually (eventually_ge_atTop d)))
  choose T hT using he
  refine ⟨⟨T,select,hselect,?_⟩⟩
  intro d w hw S hS
  obtain ⟨hne,hge⟩ := hT d w hw
  have h : Works w S := hne S hS
  rw [show select w S = h.choose by unfold select; rw [dif_pos h]]
  exact h.choose_spec.2.weaken hge

end Erdos66
end
end
end F143
section F144


/-! The only recursive dependence is on strictly shorter subintervals.
    The range y=0 supplies the zero-free-bit projection. -/

section
noncomputable section
open Finset Filter Real
open scoped Classical
namespace Erdos66

def short (A : Library) (w : ℕ) : Library :=
  fun x r ↦ if r < w then A x r else Word.free r

def tiny (w : ℕ) := 2^(w/2)

def tests (B : ℕ → ℕ) (A : Library) (x w : ℕ) : Finset (Finset ℕ) :=
  insert (range (tiny w)) (((range (w^2)) ×ˢ (range (w^2))).image
    (fun p ↦ ((Grid.schedule B p.1).slice A p.2 x w).D ∩ range (2^w)))

theorem log_two_lower : (1:ℝ)/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [log_inv] at h
  linarith

theorem log_power_two (w : ℕ) : log (↑(2^w : ℕ)) = w * log 2 := by
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow]

theorem tests_budget (B : ℕ → ℕ) (A : Library) (x w : ℕ) (hw : 64 ≤ w) :
    Admissible (2^w) (tests B A x w) := by
  constructor
  · have hcard : #(tests B A x w) ≤ w^2*w^2+1 := by
      unfold tests
      apply (card_insert_le _ _).trans
      apply Nat.add_le_add_right
      exact card_image_le.trans_eq (by rw [card_product, card_range])
    have h := (Nat.cast_le (α := ℝ)).mpr hcard
    push_cast at h
    rw [log_power_two]
    have hw' : 64 ≤ (w:ℝ) := by exact_mod_cast hw
    calc
      _ ≤ _ := h
      _ ≤ 2 * (w:ℝ)^4 := by nlinarith [one_le_pow₀ (by linarith : 1 ≤ (w:ℝ)) (n := 4)]
      _ ≤ (w:ℝ)^4 * (w/32 : ℝ) := by
        rw [mul_comm 2]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ((w:ℝ)*(1/2))^5 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left log_two_lower (Nat.cast_nonneg _)) _
  · intro P hP
    rcases mem_insert.mp hP with rfl | hP
    · exact range_mono (Nat.pow_le_pow_right (by decide) (Nat.div_le_self w 2))
    obtain ⟨p,_,rfl⟩ := mem_image.mp hP
    exact inter_subset_right

def Supply.build (U : Supply) (B : ℕ → ℕ) (x w : ℕ) : Word :=
  U.select w (tests B (fun a r ↦ if _h : r < w then U.build B a r else Word.free r) x w)
termination_by w

theorem Supply.equation (U : Supply) (B : ℕ → ℕ) (x w : ℕ) :
    U.build B x w = U.select w (tests B (short (U.build B) w) x w) := by
  rw [Supply.build]
  unfold short
  simp only [dite_eq_ite]

theorem Supply.radices (U : Supply) (B : ℕ → ℕ) : Radices (U.build B) := by
  intro x w
  rw [U.equation, U.radix]

structure Prepared (B : ℕ → ℕ) (A : Library) : Prop where
  radix : Radices A
  quality : ∀ x w d, B d ≤ w → (A x w).Quality d (tests B (short A w) x w)

theorem Supply.prepared {U : Supply} {B : ℕ → ℕ}
    (h : ∀ d, 64 ≤ B d ∧ U.threshold d ≤ B d) :
    Prepared B (U.build B) := by
  refine ⟨U.radices B,fun x w d hw ↦ ?_⟩
  have he := U.quality d w ((h d).2.trans hw) _ (tests_budget B (short (U.build B) w)
    x w ((h d).1.trans hw))
  exact (U.equation B x w).symm ▸ he

namespace Prepared
variable {B : ℕ → ℕ} {A : Library} {x w i j d y : ℕ}

theorem test_tiny (hA : Prepared B A) (hw : B d ≤ w) :
    (A x w).Tested (range (tiny w)) :=
  (hA.quality x w d hw).old _ (mem_insert_self _ _)

theorem test_earlier (hA : Prepared B A) (hw : B d ≤ w)
    (hi : i < w^2) (hy : y < w^2)
    (hl : (Grid.schedule B i).Edge x) (hr : (Grid.schedule B i).Edge (x+w))
    (hn : ¬ (Grid.schedule B i).Restricted x w) :
    (A x w).Tested ((Grid.schedule B i).slice A y x w).D := by
  let g := Grid.schedule B i
  have he : g.slice (short A w) y x w = g.slice A y x w :=
    Grid.slice_smaller hr hn (fun _ _ h ↦ if_pos h)
  have hq := Grid.slice_radix (Grid.valid B i) hA.radix y hl hr
  refine (hA.quality x w d hw).old _ (mem_insert_of_mem ?_)
  refine mem_image.mpr ⟨(i,y),mk_mem_product (mem_range.mpr hi) (mem_range.mpr hy),?_⟩
  change (g.slice (short A w) y x w).D ∩ range (2^w) = (g.slice A y x w).D
  rw [he,inter_eq_left]
  exact fun z hz ↦ mem_range.mpr (((g.slice A y x w).lt z hz).trans_eq hq)

theorem stage_core (hA : Prepared B A) (hx : (Grid.schedule B j).Slot x w) :
    (A x w).tile.Good (precision (Grid.schedule B j).d) (A x w).cost :=
  (hA.quality x w _ ((Grid.valid_delay B j).2.trans (hx.range (Grid.valid B j)).1)).core

end Prepared
end Erdos66
end
end
end F144
section F145


/-! The fiber of a code and the exact number of old free strings.
    The clipping radius y is allowed to be inside a new digit. -/

section
noncomputable section
open Finset
open scoped Classical
namespace Erdos66
open Digit

namespace Word
variable (W D : Word)

theorem fiber_mem (a : ℕ) (ha : a ∈ W.D) : a ∈ W.fiber a :=
  (W.mem_fiber a a).mpr ⟨ha,rfl⟩

theorem code_pair (x y : ℕ) :
    (W.join D).code x = (W.join D).code y ↔
      W.code (x%W.q) = W.code (y%W.q) ∧ D.code (x/W.q) = D.code (y/W.q) := by
  rw [join_code, join_code, code_mod, code_mod]
  exact ⟨pack_inj (W.code_lt _) (W.code_lt _),
    fun ⟨h₁,h₂⟩ ↦ by rw [h₁,h₂]⟩

theorem fiber_join (a : ℕ) :
    (W.join D).fiber a = packSet W.q (W.fiber (a%W.q)) (D.fiber (a/W.q)) := by
  ext x
  rw [mem_packSet (fun _ hx ↦ W.lt _ (W.fiber_sub _ hx)), mem_fiber, join_mem,
    code_pair, mem_fiber, mem_fiber]
  tauto

theorem free_frozen_D (k n : ℕ) :
    ((free k).join (frozen n)).D = range (2^k) := by
  ext x
  rw [join_mem, free_q, free_D, frozen_D, mem_singleton, mem_range, mem_range,
    and_iff_right (Nat.mod_lt _ (by positivity : 0 < 2^k)), Nat.div_eq_zero_iff]
  simp

theorem free_frozen_code (k n x : ℕ) :
    ((free k).join (frozen n)).code x = x%(2^(k+n)) :=
  congrArg (fun W ↦ W.code x) (free_join k n)

theorem free_frozen_fiber (k n a : ℕ) (ha : a ∈ ((free k).join (frozen n)).D) :
    ((free k).join (frozen n)).fiber a = {a} := by
  ext x
  rw [mem_fiber, mem_singleton]
  constructor
  · rintro ⟨hx,he⟩
    have h₁ := ((free k).join (frozen n)).lt _ hx
    have h₂ := ((free k).join (frozen n)).lt _ ha
    rw [join_q, free_q, frozen_q, ← pow_add] at h₁ h₂
    rwa [free_frozen_code, free_frozen_code, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at he
  · rintro rfl
    exact ⟨ha,rfl⟩

end Word

namespace Grid
variable (g : Grid) (A : Library)

def freeCount (y x w : ℕ) : ℕ :=
  2^(g.freeBits (min y (x+w)) - g.freeBits (min y x))

theorem freeCount_pos (y x w : ℕ) : 0 < g.freeCount y x w := by
  unfold freeCount
  positivity

theorem freeCount_add (y x w n : ℕ) :
    g.freeCount y x (w+n) = g.freeCount y x w * g.freeCount y (x+w) n := by
  have h₁ := g.freeBits_mono (show min y x ≤ min y (x+w) by omega)
  have h₂ := g.freeBits_mono (show min y (x+w) ≤ min y (x+w+n) by omega)
  unfold freeCount
  rw [← add_assoc, ← pow_add]
  congr 1
  omega

theorem lower_extend (v : g.Valid) (n : ℕ) :
    g.full A 0 (g.m+n) = (g.lower A).join (Word.free n) := by
  rw [full_add, zero_add, Released.full A (g := g) (Or.inl le_rfl) v]
  rfl

variable {g} {x w y : ℕ}

theorem Restricted.freeCount_eq (h : g.Restricted x w) (hy : g.m ≤ y) :
    g.freeCount y x w = 1 := by
  have he := h.1.end_le.trans hy
  rw [freeCount, min_eq_right he, min_eq_right (by omega : x ≤ y), h.bits, Nat.sub_self, pow_zero]

theorem Released.freeCount_eq (h : g.Released x w) (hy : g.m ≤ y) :
    g.freeCount y x w = 2^(min w (y-x)) := by
  unfold freeCount
  congr 1
  have hhi := g.high_le
  unfold Released high at h
  unfold high at hhi
  unfold freeBits
  omega

theorem Released.slice_D (hr : g.Released x w) (v : g.Valid) (hy : g.m ≤ y) :
    (g.slice A y x w).D = range (g.freeCount y x w) := by
  rw [hr.clip A v y, Word.free_frozen_D, hr.freeCount_eq hy]

theorem Released.slice_fiber (hr : g.Released x w) (v : g.Valid) {a : ℕ}
    (ha : a ∈ (g.slice A y x w).D) : (g.slice A y x w).fiber a = {a} := by
  rw [hr.clip A v y] at ha ⊢
  exact Word.free_frozen_fiber _ _ _ ha

theorem Released.full_fiber (hr : g.Released x w) (v : g.Valid) {a : ℕ}
    (ha : a ∈ (g.full A x w).D) : (g.full A x w).fiber a = {a} :=
  hr.slice_fiber A v ha

theorem Released.zero_D (hr : g.Released x w) (v : g.Valid) :
    (g.slice A 0 x w).D = {0} := by
  rw [hr.frozen A v (Nat.zero_le _),Word.frozen_D]

end Grid
end Erdos66
end
end
end F145
section F146


/-! The three cases in §7.1: a later free position, an unchanged
restriction, or a fresh restriction tested against previous projections. -/

section

open Finset Real
open scoped Classical

noncomputable section

namespace Erdos66.Remote

open Digit

/-- At one position, fixing a variable restricts the available words. -/
structure Position where
  q : ℕ
  pos : 0 < q
  old : Finset ℕ
  fresh : Finset ℕ
  oldFixed : Finset ℕ
  freshFixed : Finset ℕ
  old_lt : ∀ x ∈ old, x < q
  fresh_lt : ∀ x ∈ fresh, x < q
  old_sub : oldFixed ⊆ old
  fresh_sub : freshFixed ⊆ fresh

namespace Position

def block (A : Position) (left right : Bool) : Block where
  q := A.q
  pos := A.pos
  left := if left then A.oldFixed else A.old
  right := if right then A.freshFixed else A.fresh
  left_lt x hx := by
    split_ifs at hx
    · exact A.old_lt x (A.old_sub hx)
    · exact A.old_lt x hx
  right_lt x hx := by
    split_ifs at hx
    · exact A.fresh_lt x (A.fresh_sub hx)
    · exact A.fresh_lt x hx

/-- k is the product of the square roots of the old lambda factors
at this position. f is 1 for a restricted position and W₀ at the top. -/
structure Bounds (A : Position) (B P k u f T : ℝ) : Prop where
  neither : CyclicBound A.q A.old A.fresh (B*k*√(u*f))
  fixOld : CyclicBound A.q A.oldFixed A.fresh (B*k*√f)
  fixNew : CyclicBound A.q A.old A.freshFixed (P*k*(1 + √u/T))
  both : CyclicBound A.q A.oldFixed A.freshFixed (P*k)

/-- Equations (5) and (6) for one supplied projection and a specified later label.
H absorbs the additive term 20 (log log Q)^2. -/
structure Tested (A : Position) (X : Finset ℕ) (C H Tq : ℝ) : Prop where
  full : CyclicBound A.q X A.fresh (C * (1 + X.card / √(A.q : ℝ)))
  label : CyclicBound A.q X A.freshFixed (H + 20 * (X.card / √(A.q : ℝ) / Tq))

variable {A : Position} {B P k u f T C H Tq : ℝ}

theorem free (hB : 1 ≤ B) (hP : 1 ≤ P) (hk : 1 ≤ k) (hT : 1 ≤ T)
    (ha : (A.old.card : ℝ) ≤ k * √(u*f)) (hb : (A.oldFixed.card : ℝ) ≤ k * √f)
    (hc : (A.freshFixed.card : ℝ) ≤ 1) : Bounds A B P k u f T := by
  have hpk := one_le_mul_of_one_le_of_one_le hP hk
  have hk0 : 0 ≤ k := zero_le_one.trans hk
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  refine ⟨(cyclicBound_left A.old A.fresh_lt).weaken (ha.trans ?_),
    (cyclicBound_left A.oldFixed A.fresh_lt).weaken (hb.trans ?_),
    (cyclicBound_right A.freshFixed A.old_lt).weaken (hc.trans ?_),
    (cyclicBound_right A.freshFixed
      (fun x hx ↦ A.old_lt x (A.old_sub hx))).weaken (hc.trans hpk)⟩
  · rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hB
  · rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hB
  · exact one_le_mul_of_one_le_of_one_le hpk (le_add_of_nonneg_right (by positivity))

theorem unchanged {D : Finset ℕ} {L : ℝ}
    (hD : CyclicBound A.q D D L) (ho : A.old ⊆ D) (hn : A.fresh ⊆ D)
    (h0 : 0 ≤ L) (hB : L ≤ B) (hP : L ≤ P) (hk : 1 ≤ k)
    (hu : 1 ≤ u) (hf : 1 ≤ f) (hT : 1 ≤ T) : Bounds A B P k u f T := by
  have hbk := hB.trans (le_mul_of_one_le_right (h0.trans hB) hk)
  have hpk := hP.trans (le_mul_of_one_le_right (h0.trans hP) hk)
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have h := hD.subsets ho hn
  refine ⟨h.weaken ?_, (h.subsets A.old_sub (Subset.refl _)).weaken ?_,
    (h.subsets (Subset.refl _) A.fresh_sub).weaken ?_,
    (h.subsets A.old_sub A.fresh_sub).weaken hpk⟩
  · exact hbk.trans (le_mul_of_one_le_right (h0.trans hbk)
      (Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hu hf)))
  · exact hbk.trans (le_mul_of_one_le_right (h0.trans hbk) (Real.one_le_sqrt.mpr hf))
  · exact hpk.trans (le_mul_of_one_le_right (h0.trans hpk) (le_add_of_nonneg_right (by positivity)))

theorem scale_full {x a : ℝ} (hC : 0 ≤ C) (hB : 2*C ≤ B)
    (hk : 1 ≤ k) (ha : 1 ≤ a) (hx : x ≤ k*a) : C*(1+x) ≤ B*k*a := by
  calc
    _ ≤ C*(k*a + k*a) := mul_le_mul_of_nonneg_left
      (add_le_add (one_le_mul_of_one_le_of_one_le hk ha) hx) hC
    _ = (2*C)*k*a := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (zero_le_one.trans hk))
      (zero_le_one.trans ha)

theorem scale_label {x a : ℝ} (hH : 0 ≤ H) (hP : H+20 ≤ P)
    (hk : 1 ≤ k) (hT : 1 ≤ T) (hTq : T ≤ Tq)
    (hx0 : 0 ≤ x) (hx : x ≤ k*a) : H+20*(x/Tq) ≤ P*k*(1+a/T) := by
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hP0 : 0 ≤ P := by linarith
  have h₁ : H ≤ P*k := (show H ≤ P by linarith).trans (le_mul_of_one_le_right hP0 hk)
  have h₂ : x/Tq ≤ k*a/T := (div_le_div_of_nonneg_left hx0 hT0 hTq).trans
    (div_le_div_of_nonneg_right hx hT0.le)
  calc
    _ ≤ P*k + P*(k*a/T) := add_le_add h₁
      (mul_le_mul (by linarith : (20 : ℝ) ≤ P) h₂
        (div_nonneg hx0 (hT0.le.trans hTq)) hP0)
    _ = _ := by ring

theorem scale_both {x : ℝ} (hH : 0 ≤ H) (hP : H+20 ≤ P)
    (hk : 1 ≤ k) (hTq : 1 ≤ Tq) (hx0 : 0 ≤ x) (hx : x ≤ k) :
    H + 20*(x/Tq) ≤ P*k := by
  calc
    _ ≤ H*k + 20*k := add_le_add (le_mul_of_one_le_right hH hk)
      (mul_le_mul_of_nonneg_left ((div_le_self hx0 hTq).trans hx) (by norm_num))
    _ = (H+20)*k := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hP (zero_le_one.trans hk)

/-- The old fixed projection need only be a subset of a translate of X₀.
Its old labels may be ignored. Both incoming carries are covered later
by the same cyclic bound. -/
theorem restricted {X₀ : Finset ℕ} {d : ℕ}
    (hold : Tested A A.old C H Tq) (hzero : Tested A X₀ C H Tq)
    (hshift : A.oldFixed ⊆ X₀.image (· + d))
    (hsize : (A.old.card : ℝ) ≤ k * √((A.q : ℝ)*u))
    (hsize₀ : (X₀.card : ℝ) ≤ k * √(A.q : ℝ))
    (hC : 0 ≤ C) (hB : 2*C ≤ B) (hH : 0 ≤ H) (hP : H+20 ≤ P)
    (hk : 1 ≤ k) (hu : 1 ≤ u) (hT : 1 ≤ T) (hTq : T ≤ Tq) :
    Bounds A B P k u 1 T := by
  have hq : 0 < (A.q : ℝ) := by exact_mod_cast A.pos
  have hr := Real.sqrt_pos.mpr hq
  have ha : (A.old.card : ℝ) / √(A.q : ℝ) ≤ k * √u := by
    apply (div_le_iff₀ hr).mpr
    rw [Real.sqrt_mul hq.le] at hsize
    exact hsize.trans_eq (by ring)
  have hz := (div_le_iff₀ hr).mpr hsize₀
  refine ⟨hold.full.weaken ?_, (hzero.full.translate d hshift).weaken ?_,
    hold.label.weaken (scale_label hH hP hk hT hTq (by positivity) ha),
    (hzero.label.translate d hshift).weaken
      (scale_both hH hP hk (hT.trans hTq) (by positivity) hz)⟩
  · rw [mul_one]
    exact scale_full hC hB hk (Real.one_le_sqrt.mpr hu) ha
  · rw [Real.sqrt_one]
    exact scale_full hC hB hk le_rfl (by rw [mul_one]; exact hz)

end Position

/-- The four actual counts are formed from the same radices in the same order.
No factor for choosing an outgoing carry occurs. -/
theorem position_table (A : ℕ → Position) (n v : ℕ)
    {k u f : ℕ → ℝ} {B P T U V W W₀ : ℝ}
    (hk : ∀ i < n, 0 ≤ k i) (hu : ∀ i < n, 1 ≤ u i) (hf : ∀ i < n, 0 ≤ f i)
    (hp : 0 ≤ P) (ht : 1 ≤ T)
    (hU : (∏ i ∈ range n, u i) = U) (hF : (∏ i ∈ range n, f i) = V * W₀ / W)
    (h : ∀ i < n, (A i).Bounds B P (k i) (u i) (f i) T) :
    let pairs := fun a b ↦
      let X := concatenate (fun i ↦ (A i).block a b) n
      ((sumPairs X.left X.right v).card : ℝ)
    pairs false false ≤ B ^ n * (∏ i ∈ range n, k i) * √(U * V * W₀ / W) ∧
    pairs true false ≤ B ^ n * (∏ i ∈ range n, k i) * √(V * W₀ / W) ∧
    pairs false true ≤ (2*P) ^ n * (∏ i ∈ range n, k i) * (1 + √U / T) ∧
    pairs true true ≤ P ^ n * ∏ i ∈ range n, k i := by
  let a := fun i ↦ B*k i*√(u i*f i)
  let b := fun i ↦ B*k i*√(f i)
  let c := fun i ↦ P*k i*(1+√(u i)/T)
  let e := fun i ↦ P*k i
  have hn {i : ℕ} {x : ℝ} {D : Block} (hD : CyclicBound D.q D.left D.right x) :
      0 ≤ x := (Nat.cast_nonneg _).trans (hD _ (Nat.mod_lt i D.pos))
  have ha : ∀ i < n, CyclicBound ((A i).block false false).q
      ((A i).block false false).left ((A i).block false false).right (a i) :=
    fun i hi ↦ (h i hi).neither
  have hb : ∀ i < n, CyclicBound ((A i).block true false).q
      ((A i).block true false).left ((A i).block true false).right (b i) :=
    fun i hi ↦ (h i hi).fixOld
  have hc : ∀ i < n, CyclicBound ((A i).block false true).q
      ((A i).block false true).left ((A i).block false true).right (c i) :=
    fun i hi ↦ (h i hi).fixNew
  have he : ∀ i < n, CyclicBound ((A i).block true true).q
      ((A i).block true true).left ((A i).block true true).right (e i) :=
    fun i hi ↦ (h i hi).both
  have H := product_table (range n) (a := a) (b := b) (c := c) (e := e) (B := B)
    (fun i hi ↦ hk i (mem_range.mp hi)) (fun i hi ↦ hu i (mem_range.mp hi))
    (fun i hi ↦ hf i (mem_range.mp hi)) hp ht hU hF
    (fun i hi ↦ ⟨hn (i := v) (ha i (mem_range.mp hi)), le_rfl⟩)
    (fun i hi ↦ ⟨hn (i := v) (hb i (mem_range.mp hi)), le_rfl⟩)
    (fun i hi ↦ ⟨hn (i := v) (hc i (mem_range.mp hi)), le_rfl⟩)
    (fun i hi ↦ ⟨hn (i := v) (he i (mem_range.mp hi)), le_rfl⟩)
  rw [card_range] at H
  exact ⟨(concatenated_pairs _ n v ha).trans H.1,
    (concatenated_pairs _ n v hb).trans H.2.1, (concatenated_pairs _ n v hc).trans H.2.2.1,
    (concatenated_pairs _ n v he).trans H.2.2.2⟩

end Erdos66.Remote
end
end
end F146
section F147


/-! Earlier words inside one later position. Restricted digits enter
whole. A run of free bits may be clipped from above by zero bits. -/

section

open Finset Real
open scoped Classical

noncomputable section

namespace Erdos66.Remote

open Digit

/-- Earlier q X X₀ H d u k describes respectively the old projection, the
projection with all free bits zero, and the old variable's fiber. The
free-bit value is d, u counts the free strings, and k charges each earlier
restricted digit by sqrt(lambda). -/
inductive Earlier :
    ℕ → Finset ℕ → Finset ℕ → Finset ℕ → ℕ → ℝ → ℝ → Prop where
  | restricted {q : ℕ} {D H : Finset ℕ} (hq : 0 < q)
      (hd : ∀ x ∈ D, x < q) (hh : H ⊆ D) (hl : q ≤ D.card ^ 2) :
      Earlier q D D H 0 1 √((D.card : ℝ)^2 / q)
  | clipped {q r d : ℕ} (hr : r ≤ q) (hd : d < r) :
      Earlier q (range r) {0} {d} d r 1
  | join {q m : ℕ} {X X₀ H Y Y₀ J : Finset ℕ} {d e : ℕ} {u v k l : ℝ}
      (lo : Earlier q X X₀ H d u k) (hi : Earlier m Y Y₀ J e v l) :
      Earlier (q*m) (packSet q X Y) (packSet q X₀ Y₀) (packSet q H J)
        (d+q*e) (u*v) (k*l)

namespace Earlier

variable {q m : ℕ} {X X₀ H Y Y₀ J : Finset ℕ} {d e : ℕ} {u v k l : ℝ}

theorem pack_mono {X' Y' : Finset ℕ} (q : ℕ) (hx : X ⊆ X') (hy : Y ⊆ Y') :
    packSet q X Y ⊆ packSet q X' Y' :=
  image_subset_image (product_subset_product hx hy)

theorem pack_shift (q : ℕ)
    (hx : H ⊆ X₀.image (· + d)) (hy : J ⊆ Y₀.image (· + e)) :
    packSet q H J ⊆ (packSet q X₀ Y₀).image (· + (d+q*e)) := by
  intro z hz
  obtain ⟨⟨x,y⟩, hp, rfl⟩ := mem_image.mp hz
  obtain ⟨a, ha, rfl⟩ := mem_image.mp (hx (mem_product.mp hp).1)
  obtain ⟨b, hb, rfl⟩ := mem_image.mp (hy (mem_product.mp hp).2)
  refine mem_image.mpr ⟨pack q (a,b), mem_image.mpr ⟨(a,b), mk_mem_product ha hb, rfl⟩, ?_⟩
  simp only [pack]
  ring

theorem pack_size (hq : 0 ≤ u) (hk : 0 ≤ k)
    (hx : ∀ x ∈ X, x < q) (ha : (X.card : ℝ) ≤ k * √((q : ℝ)*u))
    (hb : (Y.card : ℝ) ≤ l * √((m : ℝ)*v)) :
    ((packSet q X Y).card : ℝ) ≤ (k*l) * √(((q*m : ℕ) : ℝ)*(u*v)) := by
  rw [card_packSet hx, Nat.cast_mul, Nat.cast_mul]
  refine (mul_le_mul ha hb (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
  rw [show (q : ℝ)*m*(u*v) = (q*u)*(m*v) by ring, Real.sqrt_mul (x := (q : ℝ)*u) (by positivity)]
  ring

structure Facts (q : ℕ) (X X₀ H : Finset ℕ) (d : ℕ) (u k : ℝ) : Prop where
  pos : 0 < q
  free_one : 1 ≤ u
  loss_one : 1 ≤ k
  valid : ∀ x ∈ X, x < q
  zero_sub : X₀ ⊆ X
  fixed_sub : H ⊆ X
  shift : H ⊆ X₀.image (· + d)
  size : (X.card : ℝ) ≤ k * √((q : ℝ)*u)
  zero_size : (X₀.card : ℝ) ≤ k * √(q : ℝ)

theorem facts (h : Earlier q X X₀ H d u k) : Facts q X X₀ H d u k := by
  induction h with
  | @restricted q D H hq hd hh hl =>
    have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
    have hl' : (q : ℝ) ≤ (D.card : ℝ)^2 := by exact_mod_cast hl
    have hsize : (D.card : ℝ) = √((D.card : ℝ)^2/q) * √(q : ℝ) := by
      rw [← Real.sqrt_mul' _ hq'.le, div_mul_cancel₀ _ hq'.ne',
        Real.sqrt_sq (Nat.cast_nonneg _)]
    refine ⟨hq, le_rfl, Real.one_le_sqrt.mpr ((one_le_div hq').mpr hl'), hd,
      Subset.refl _, hh, ?_, ?_, hsize.le⟩
    · simpa using hh
    · rw [mul_one]
      exact hsize.le
  | @clipped q r d hr hd =>
    have hq : 0 < q := (Nat.zero_lt_of_lt hd).trans_le hr
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_of_lt (Nat.zero_lt_of_lt hd)
    refine ⟨hq, hr', le_rfl, fun _ hx ↦ (mem_range.mp hx).trans_le hr, ?_, ?_, ?_, ?_, ?_⟩
    · exact singleton_subset_iff.mpr (mem_range.mpr (Nat.zero_lt_of_lt hd))
    · exact singleton_subset_iff.mpr (mem_range.mpr hd)
    · simp
    · rw [card_range, one_mul]
      simpa only [Real.sqrt_mul_self (Nat.cast_nonneg r)] using
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr hr : (r : ℝ) ≤ q) (Nat.cast_nonneg r))
    · rw [card_singleton, Nat.cast_one, one_mul]
      exact Real.one_le_sqrt.mpr (by exact_mod_cast Nat.one_le_of_lt hq)
  | @join q m X X₀ H Y Y₀ J d e u v k l _ _ a b =>
    have hu := zero_le_one.trans a.free_one
    have hk := zero_le_one.trans a.loss_one
    refine ⟨Nat.mul_pos a.pos b.pos,
      one_le_mul_of_one_le_of_one_le a.free_one b.free_one,
      one_le_mul_of_one_le_of_one_le a.loss_one b.loss_one,
      fun _ hx ↦ lt_packSet a.valid b.valid hx,
      pack_mono q a.zero_sub b.zero_sub, pack_mono q a.fixed_sub b.fixed_sub,
      pack_shift q a.shift b.shift, pack_size hu hk a.valid a.size b.size, ?_⟩
    have hx : ∀ x ∈ X₀, x < q := fun x hx ↦ a.valid x (a.zero_sub hx)
    have hsize := pack_size (q := q) (m := m) (Y := Y₀) (l := l)
      (u := 1) (v := 1) zero_le_one hk hx
      (by simpa using a.zero_size) (by simpa using b.zero_size)
    simpa using hsize

/-- Bounds at a newly imposed restriction. The two supplied tests use
the same old data as in the construction, not the later selected set. -/
theorem new_restriction {A : Position} {B P T C D Tq : ℝ}
    (h : Earlier A.q A.old X₀ A.oldFixed d u k)
    (hold : A.Tested A.old C D Tq) (hzero : A.Tested X₀ C D Tq)
    (hC : 0 ≤ C) (hB : 2*C ≤ B) (hD : 0 ≤ D) (hP : D+20 ≤ P)
    (hT : 1 ≤ T) (hTq : T ≤ Tq) :
    A.Bounds B P k u 1 T :=
  Position.restricted hold hzero h.facts.shift h.facts.size h.facts.zero_size
    hC hB hD hP h.facts.loss_one h.facts.free_one hT hTq

theorem free_position {A : Position} {B P T : ℝ}
    (h : Earlier A.q A.old X₀ A.oldFixed d u k)
    (hB : 1 ≤ B) (hP : 1 ≤ P) (hT : 1 ≤ T)
    (hnew : A.freshFixed.card ≤ 1) : A.Bounds B P k u A.q T := by
  have hs : A.oldFixed.card ≤ X₀.card := (card_le_card h.facts.shift).trans card_image_le
  exact Position.free hB hP h.facts.loss_one hT
    (by rw [mul_comm u]; exact h.facts.size) ((Nat.cast_le.mpr hs).trans h.facts.zero_size)
    (by exact_mod_cast hnew)

end Earlier

/-- At the later top all old bits are free or zero. A later variable
identifies its entire top, so the new upper bound uses W₀ rather than W. -/
theorem top_position {A : Position} {B P T : ℝ} {W₀ : ℕ}
    (hW : 0 < W₀) (ho : A.old ⊆ range W₀) (hold : A.oldFixed.card ≤ 1)
    (hnew : A.freshFixed.card ≤ 1) (hB : 1 ≤ B) (hP : 1 ≤ P) (hT : 1 ≤ T) :
    A.Bounds B P 1 W₀ W₀ T := by
  refine Position.free hB hP le_rfl hT ?_ ?_ (by exact_mod_cast hnew)
  · rw [one_mul, Real.sqrt_mul_self (Nat.cast_nonneg W₀)]
    exact Nat.cast_le.mpr ((card_le_card ho).trans_eq (card_range W₀))
  · rw [one_mul]
    refine (show (A.oldFixed.card : ℝ) ≤ 1 by exact_mod_cast hold).trans ?_
    exact Real.one_le_sqrt.mpr (by exact_mod_cast Nat.one_le_of_lt hW)

end Erdos66.Remote
end
end
end F147
section F148


/-! Size and translations of every earlier projection. The cost counter
only charges old restricted positions. The upper clipping is crucial when
the old resolution is arbitrarily smaller than the new one. -/

section
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos66
open Digit Remote

theorem Word.scale_eq (W : Word) : W.tile.scale = √((W.D.card:ℝ)^2 / W.q) := by
  unfold Tile.scale
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  rfl

namespace Grid
variable {A : Library} {g : Grid} {y x w n : ℕ} {C : ℝ}

def CostLimit (g : Grid) (A : Library) (C : ℝ) : Prop :=
  ∀ x w, g.Restricted x w → (A x w).q ≤ (A x w).D.card ^ 2 ∧ (A x w).tile.scale ≤ C

def Projected (g : Grid) (A : Library) (C : ℝ) (y x w : ℕ) : Prop :=
  let lo := g.slice A y x w
  ∀ a ∈ lo.D, ∃ (d e : ℕ) (k : ℝ),
    e*g.l ≤ min g.m (x+w) - min g.m x ∧ k ≤ C^e ∧
    Earlier lo.q lo.D (g.slice A 0 x w).D (lo.fiber a) d (g.freeCount y x w) k

theorem Restricted.projected (h : g.Restricted x w) (v : g.Valid)
    (hy : g.m ≤ y) (hc : g.CostLimit A C) : g.Projected A C y x w := by
  intro a _
  obtain ⟨hsize,hscale⟩ := hc x w h
  refine ⟨0,1,(A x w).tile.scale,?_,by rwa [pow_one],?_⟩
  · have he := h.1.end_le
    have := (h.1.range v).1
    omega
  rw [h.word A v y,h.word A v 0,h.freeCount_eq hy,Nat.cast_one,Word.scale_eq]
  exact Earlier.restricted (A x w).pos (A x w).lt ((A x w).fiber_sub a) hsize

theorem Released.projected (h : g.Released x w) (v : g.Valid)
    (hy : g.m ≤ y) : g.Projected A C y x w := by
  intro a ha

  have ha' := ha
  rw [h.slice_D A v hy,mem_range] at ha'
  refine ⟨a,0,1,by simp,by simp,?_⟩
  rw [h.slice_fiber A v ha,h.zero_D A v,h.slice_D A v hy,h.radix A v y]
  exact Earlier.clipped (by rw [h.freeCount_eq hy]; exact Nat.pow_le_pow_right (by decide) (min_le_left _ _)) ha'

theorem Projected.add (h : g.Projected A C y x w)
    (h' : g.Projected A C y (x+w) n) (hC : 0 ≤ C)
    (hq : (g.slice A 0 x w).q = (g.slice A y x w).q) :
    g.Projected A C y x (w+n) := by
  intro a ha

  rw [slice_add,Word.join_mem] at ha
  obtain ⟨d,e,k,he,hk,h1⟩ := h _ ha.1
  obtain ⟨d',e',k',he',hk',h2⟩ := h' _ ha.2
  have hk'0 := zero_le_one.trans h2.facts.loss_one
  refine ⟨d + (g.slice A y x w).q*d', e+e', k*k', ?_,?_,?_⟩
  · rw [add_mul]
    omega
  · rw [pow_add]
    exact mul_le_mul hk hk' hk'0 (by positivity)
  rw [slice_add,slice_add,Word.join_q,Word.fiber_join,Word.join_D,Word.join_D,
    freeCount_add,Nat.cast_mul,hq]
  exact h1.join h2

theorem projected (v : g.Valid) (hA : Radices A) (hy : g.m ≤ y) (hC : 1 ≤ C)
    (hc : g.CostLimit A C) (hx : g.Edge x) (hw : g.Edge (x+w)) :
    g.Projected A C y x w := by
  refine segment_induction v (P := g.Projected A C y) ?_ ?_ ?_ ?_ hx hw
  · intro a _ b hb

    rw [slice_zero, Word.free_D, pow_zero, mem_range] at hb
    have he : (Word.free 0).fiber b = {0} := by
      ext z
      simp [Word.mem_fiber,Word.free_D,Word.free_code,Nat.mod_one]
    refine ⟨0,0,1,by simp,by simp,?_⟩
    rw [slice_zero, slice_zero, he, Word.free_D, Word.free_q, pow_zero, range_one]
    simpa [freeCount] using
      (Earlier.clipped (q := 1) (r := 1) (d := 0) le_rfl one_pos)
  · intro a z hz
    rcases hz.cases with h | ⟨rfl,rfl⟩
    · exact h.projected v hy hc
    · exact Released.projected (Or.inr ⟨le_rfl,le_rfl⟩) v hy
  · exact fun _ _ hh ↦ Released.projected (Or.inl hh) v hy
  · intro a z r he₁ he₂ _ ha hb
    exact ha.add hb (zero_le_one.trans hC) ((slice_radix v hA 0 he₁ he₂).trans
      (slice_radix v hA y he₁ he₂).symm)

end Grid

namespace Prepared
variable {B : ℕ → ℕ} {A : Library} {j : ℕ} {C : ℝ}

theorem cost_limit (hA : Prepared B A)
    (hC : ∀ x w, (Grid.schedule B j).Slot x w → (A x w).cost ≤ C) :
    (Grid.schedule B j).CostLimit A C := by
  intro x w h
  have hc := hA.stage_core h.1
  refine ⟨?_,hc.scale_hi.trans (hC _ _ h.1)⟩
  have h' := hc.scale_lo
  rw [Word.scale_eq, Real.one_le_sqrt, one_le_div (Nat.cast_pos.mpr (A x w).pos)] at h'
  exact_mod_cast h'

end Prepared
end Erdos66
end
end
end F148
section F149


/-! A single finite Bernoulli space for both adjacent and distant stages.
A vertex carries its stage and the integer obtained by recoding the low
digits. We include unused labels in the domain, so every full column has
the same index type. -/

section
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos66
open Digit Grid

namespace Word
variable (W : Word)

def encode (n : ℕ) := W.code n + W.q*(n/W.q)

theorem encode_div (n : ℕ) : W.encode n / W.q = n / W.q := by
  rw [encode, Nat.add_mul_div_left _ _ W.pos, Nat.div_eq_of_lt (W.code_lt _), Nat.zero_add]

theorem encode_mod (n : ℕ) : W.encode n % W.q = W.code n := by
  rw [encode, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (W.code_lt _)]

theorem encode_eq (x y : ℕ) : W.encode x = W.encode y ↔
    W.code x = W.code y ∧ x/W.q = y/W.q :=
  ⟨pack_inj (W.code_lt _) (W.code_lt _), fun ⟨hx,hy⟩ ↦ by rw [encode, encode, hx,hy]⟩

end Word

namespace Experiment

abbrev V := ℕ × ℕ

variable (B : ℕ → ℕ) (A : Library)

def word (j : ℕ) := (schedule B j).lower A

def S (N : ℕ) : Finset V :=
  (range (N+2)).biUnion fun j ↦ (Ico (X B j) (X B (j+1))).image fun n ↦ (j,n)

def p (c : ℝ) (B : ℕ → ℕ) (A : Library) (v : V) : ℝ :=
  sample c (word B A v.1).q (word B A v.1).tile.density v.2

def selected (C : Finset V) : Set ℕ :=
  {n | ∃ j : ℕ, X B j ≤ n ∧ n < X B (j+1) ∧ n % (word B A j).q ∈ (word B A j).D ∧
        (j,(word B A j).encode n) ∈ C}

theorem mem_S {N j n : ℕ} :
    (j,n) ∈ S B N ↔ j < N+2 ∧ X B j ≤ n ∧ n < X B (j+1) := by
  simp [S, mem_biUnion, mem_Ico]

theorem selected_iff {j n : ℕ} {C : Finset V}
    (hl : X B j ≤ n) (hr : n < X B (j+1)) :
    n ∈ selected B A C ↔ n % (word B A j).q ∈ (word B A j).D ∧ (j,(word B A j).encode n) ∈ C := by
  refine ⟨fun ⟨k,hk,hk',h⟩ ↦ ?_, fun h ↦ ⟨j,hl,hr,h⟩⟩
  have h₁ := (strict_X B).lt_iff_lt.mp (hk.trans_lt hr)
  have h₂ := (strict_X B).lt_iff_lt.mp (hl.trans_lt hk')
  have : k = j := by omega
  subst k
  exact h

theorem zero_notMem (C : Finset V) : 0 ∉ selected B A C := by
  rintro ⟨j,hj,_⟩
  exact (X_pos B j).not_ge hj

end Experiment
end Erdos66
end
end
end F149
section F150


/-! Adjacent stages use the same radix even when their top digits
start at different positions. The left diagonal estimate is retained
for the case when the two stages coincide. -/

section
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos66.Word
open Digit

def Matched (U V : Word) (q : ℕ) (ε P : ℝ) (z r : ℕ) : Prop :=
  ∃ (F G : Tile q) (hf : F.Periodic) (hg : G.Periodic),
    U = ⟨q,F,hf⟩ ∧ V = ⟨q,G,hg⟩ ∧ F.Controlled G ε P z r ∧ (F.table F).LocalBound Eq P

variable {U V W Y : Word} {q t z r z' r' w : ℕ} {ε P P' C : ℝ}

theorem Matched.add (h : U.Matched V q ε P z r) (h' : W.Matched Y t ε P' z' r')
    (he : 0 ≤ ε) (he' : ε ≤ 1) :
    (U.join W).Matched (V.join Y) (q*t) ε (P*P') (z+z') (r*r') := by
  obtain ⟨F,G,hf,hg,rfl,rfl,hfg,hb⟩ := h
  obtain ⟨F',G',hf',hg',rfl,rfl,hfg',hb'⟩ := h'
  exact ⟨_,_,hf.join hf',hg.join hg',rfl,rfl,hfg.join hfg' he he',Tile.loops_join hb hb'⟩

theorem Matched.mono (h : U.Matched V q ε P z r) (hp : P ≤ P') :
    U.Matched V q ε P' z r := by
  obtain ⟨F,G,hf,hg,rfl,rfl,hfg,hb⟩ := h
  exact ⟨_,_,hf,hg,rfl,rfl,hfg.mono hp le_rfl,hb.mono hp⟩

private theorem rows_pos {α β : Type*} (D : Labeled α β) (hd : 0 < D.q) :
    0 < #D.rows := card_pos.mpr ⟨_,mem_image_of_mem _ (mem_range.mpr hd)⟩

theorem common (h : U.tile.Good ε C) (he : 0 ≤ ε) (he' : ε ≤ 1) (hq : U.q = 2^w) :
    ∃ r : ℕ, 0 < r ∧ log r ≤ (1 + 2*ε*w)*log 2 ∧ U.Matched U (2^w) ε (2*C) 1 r := by
  let b := #(U.tile.table U.tile).rows
  have hb : 0 < b := rows_pos (U.tile.table U.tile) U.pos
  refine ⟨b*(b*2),by positivity,?_,?_⟩
  · have hb' := Nat.cast_pos (α := ℝ) |>.mpr hb
    have hl : log b ≤ ε * log (U.q:ℝ) := h.records
    rw [hq,log_power_two] at hl
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, log_mul hb'.ne' (by positivity),
      log_mul hb'.ne' (by norm_num)]
    linarith
  rw [← hq]
  exact ⟨_,_,U.periodic,U.periodic,rfl,rfl,h.common he le_rfl he',h.localBound he' _⟩

theorem left_free (h : U.tile.Good ε C) (hq : U.q = 2^w) :
    (free w).Matched U (2^w) ε (2*C) 0 (2^w) := by
  have he : free w = ⟨U.q,Tile.free _ U.pos,Tile.periodic_free _⟩ := by
    refine ext hq.symm ?_ ?_
    · intro x
      change x ∈ range (2^w) ↔ x ∈ range U.q
      rw [hq]
    intro x
    change x % (2^w) = x % U.q
    rw [hq]
  rw [he,← hq]
  exact ⟨_,_,Tile.periodic_free _,U.periodic,rfl,rfl,
    Tile.left_free U.tile h.scale_lo (h.scale_hi.trans (by linarith [h.cap])) ε,
    (Tile.loops_free _).mono (by linarith [h.cap])⟩

theorem right_free (h : U.tile.Good ε C) (he : ε ≤ 1) (hq : U.q = 2^w) :
    U.Matched (free w) (2^w) ε (2*C) 0 (2^w) := by
  have heq : free w = ⟨U.q,Tile.free _ U.pos,Tile.periodic_free _⟩ := by
    refine ext hq.symm ?_ ?_
    · intro x
      change x ∈ range (2^w) ↔ x ∈ range U.q
      rw [hq]
    intro x
    change x % (2^w) = x % U.q
    rw [hq]
  rw [heq,← hq]
  exact ⟨_,_,U.periodic,Tile.periodic_free _,rfl,rfl,
    Tile.right_free U.tile h.scale_lo (h.scale_hi.trans (by linarith [h.cap])) ε,h.localBound he _⟩

theorem both_free (hC : 1 ≤ C) (w : ℕ) (ε : ℝ) :
    (free w).Matched (free w) (2^w) ε (2*C) 0 (2^w) :=
  Matched.mono ⟨_,_,(free w).periodic,(free w).periodic,rfl,rfl,Tile.both_free _ ε,
    Tile.loops_free _⟩ (by linarith)

end Erdos66.Word
end
end
end F150
section F151


/-! Counting lists across a common refinement. A shared restricted
position incurs two ordinary lists and one bit. Each free side costs at
most the actual bit length released on that side. -/

section
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos66.Grid

variable {g g' : Grid} {A : Library} {x w t : ℕ} {ε C : ℝ}

def Catalog (g : Grid) (A : Library) (ε C : ℝ) : Prop :=
  ∀ x w, g.Restricted x w → (A x w).tile.Good ε C

def Summary (g g' : Grid) (A : Library) (ε C : ℝ) (x w : ℕ) : Prop :=
  ∃ k z r : ℕ, 0 < r ∧ k*g.l ≤ w ∧ z ≤ k ∧
    log r ≤ ((k:ℝ) + 2*ε*w + (g.freeBits (x+w) - (g.freeBits x:ℝ)) +
      (g'.freeBits (x+w) - (g'.freeBits x:ℝ)))*log 2 ∧
    (g.full A x w).Matched (g'.full A x w) (2^w) ε ((2*C)^k) z r

theorem Summary.add (h : g.Summary g' A ε C x w) (h' : g.Summary g' A ε C (x+w) t)
    (he : 0 ≤ ε) (he' : ε ≤ 1) : g.Summary g' A ε C x (w+t) := by
  obtain ⟨k,z,r,hr,hk,hz,hl,hd⟩ := h
  obtain ⟨k',z',r',hr',hk',hz',hl',hd'⟩ := h'
  refine ⟨k+k',z+z',r*r',by positivity,?_,Nat.add_le_add hz hz',?_,?_⟩
  · rw [add_mul]
    exact Nat.add_le_add hk hk'
  · rw [Nat.cast_mul, log_mul (Nat.cast_pos.mpr hr).ne' (Nat.cast_pos.mpr hr').ne',
      ← Nat.add_assoc x, Nat.cast_add, Nat.cast_add]
    linarith
  rw [full_add, full_add, pow_add, pow_add]
  exact hd.add hd' he he'

theorem summary_unit (hw : g.l ≤ w) (he : 0 ≤ ε) (he' : ε ≤ 1) (hC : 1 ≤ C)
    (v : g.Valid) (v' : g'.Valid) (hA : Radices A)
    (hc : g.Catalog A ε C) (hc' : g'.Catalog A ε C)
    (ha : g.Restricted x w ∨ g.Released x w) (hb : g'.SameOrFree x w) :
    g.Summary g' A ε C x w := by
  have hl : (0:ℝ) < log 2 := log_pos (by norm_num)
  have hew : 0 ≤ 2*ε*(w:ℝ) := by positivity
  have hw' : 1*g.l ≤ w := by rwa [one_mul]
  rcases ha with a | a <;> rcases hb with b | b
  · obtain ⟨r,hr,hlog,hh⟩ := Word.common (hc x w a) he he' (hA x w)
    refine ⟨1,1,r,hr,hw',le_rfl,?_,?_⟩
    · rw [a.bits,b.bits,sub_self,sub_self,add_zero,add_zero,Nat.cast_one]
      exact hlog
    rw [a.full A v, b.full A v', pow_one]
    exact hh
  · have rb : g'.Released x w := Or.inr b
    refine ⟨1,0,2^w,by positivity,hw',by decide,?_,?_⟩
    · rw [log_power_two,a.bits,rb.bits,Nat.cast_add,Nat.cast_one]
      exact mul_le_mul_of_nonneg_right (by linarith) hl.le
    rw [a.full A v, rb.full A v', pow_one]
    exact Word.right_free (hc x w a) he' (hA x w)
  · refine ⟨1,0,2^w,by positivity,hw',by decide,?_,?_⟩
    · rw [log_power_two,a.bits,b.bits,Nat.cast_add,Nat.cast_one]
      exact mul_le_mul_of_nonneg_right (by linarith) hl.le
    rw [a.full A v, b.full A v', pow_one]
    exact Word.left_free (hc' x w b) (hA x w)
  · have rb : g'.Released x w := Or.inr b
    refine ⟨1,0,2^w,by positivity,hw',by decide,?_,?_⟩
    · rw [log_power_two,a.bits,rb.bits,Nat.cast_add,Nat.cast_add,Nat.cast_one]
      exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) w]) hl.le
    rw [a.full A v, rb.full A v', pow_one]
    exact Word.both_free hC _ _

theorem Slot.same_or_free (h : g.Slot x w) : g.SameOrFree x w := by
  rcases h.cases with h | ⟨rfl,rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨le_rfl,le_rfl⟩

theorem summary_lower (he : 0 ≤ ε) (he' : ε ≤ 1) (hC : 1 ≤ C)
    (v : g.Valid) (v' : g'.Valid) (hA : Radices A)
    (hc : g.Catalog A ε C) (hc' : g'.Catalog A ε C)
    (halign : ∀ a z, g.Slot a z → g'.SameOrFree a z) :
    g.Summary g' A ε C 0 g.m := by
  have hp : 0 < g.m := (Nat.mul_pos g.d_pos v.h_pos).trans_le g.m_lo
  refine lower_induction v (P := fun x w ↦ 0 < w → g.Summary g' A ε C x w) ?_ ?_ ?_ hp
  · exact fun _ _ hh ↦ False.elim (lt_irrefl _ hh)
  · intro a z h _
    refine summary_unit (h.range v).1 he he' hC v v' hA hc hc' ?_ (halign a z h)
    exact h.same_or_free.imp_right Or.inr
  intro a z b h h' hz
  by_cases hez : z = 0
  · subst z
    rw [zero_add] at hz ⊢
    exact h' hz
  by_cases heb : b = 0
  · subst b
    exact h hz
  exact (h (by omega)).add (h' (by omega)) he he'

theorem summary (he : 0 ≤ ε) (he' : ε ≤ 1) (hC : 1 ≤ C)
    (v : g.Valid) (v' : g'.Valid) (hA : Radices A)
    (hc : g.Catalog A ε C) (hc' : g'.Catalog A ε C)
    (halign : g = g' ∨ g.Aligned g') :
    g.Summary g' A ε C 0 g'.m := by
  rcases halign with rfl | h
  · exact summary_lower he he' hC v v hA hc hc (fun _ _ ha ↦ ha.same_or_free)
  rw [h.grows]
  apply (summary_lower he he' hC v v' hA hc hc' h.old).add _ he he'
  rw [zero_add]
  exact summary_unit v.l_le he he' hC v v' hA hc hc' (Or.inr (Or.inl le_rfl)) h.extra

end Erdos66.Grid
end
end
end F151
section F152


/-! The one equal column. Ordered label pairs use the same map on both
sides. Discard loops for the random graph and retain both orientations
in the exact table. -/

section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit.Diagonal

variable {α V : Type*} [Fintype α]
variable (l : α → V) (m : α → α → ℕ)

def pair (z : α × α) : Finset V := {l z.1, l z.2}

def active := (univ : Finset (α × α)).filter (fun z ↦ z.1 ≠ z.2 ∧ 0 < m z.1 z.2)

def edges := (active m).image (pair l)

theorem mem_edges {e : Finset V} :
    e ∈ edges l m ↔ ∃ a b, a ≠ b ∧ 0 < m a b ∧ {l a,l b} = e := by
  simp only [edges, active, pair, mem_image, mem_filter, mem_univ, true_and, Prod.exists,
    and_assoc]

theorem twoGraph {S : Finset V} (hl : Function.Injective l) (hs : ∀ u, l u ∈ S) :
    TwoGraph (edges l m) S where
  contained e he := by
    obtain ⟨u,v,_,_,rfl⟩ := (mem_edges l m).mp he
    exact insert_subset (hs u) (singleton_subset_iff.mpr (hs v))
  pair e he := by
    obtain ⟨u,v,h,_,rfl⟩ := (mem_edges l m).mp he
    exact card_pair (hl.ne h)

theorem sum_edges {w : Finset V → ℝ} (hw : ∀ e ∈ edges l m, 0 ≤ w e) :
    (∑ e ∈ edges l m, w e) ≤
      ∑ u, ∑ v, if u ≠ v ∧ 0 < m u v then w {l u, l v} else 0 := by
  have h := sum_image_le_of_nonneg (g := pair l) (s := active m) hw
  rw [active, sum_filter, Fintype.sum_prod_type] at h
  exact h

theorem graphMean_le (hl : Function.Injective l) {p : V → ℝ} (hp : ∀ u, 0 ≤ p (l u)) :
    graphMean (edges l m) p ≤ mass (p ∘ l) (p ∘ l) m := by
  unfold graphMean
  refine le_trans (sum_edges l m ?_) ?_
  · intro e he
    obtain ⟨u,v,h,_,rfl⟩ := (mem_edges l m).mp he
    rw [prod_pair (hl.ne h)]
    exact mul_nonneg (hp _) (hp _)
  · refine sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ ?_
    split_ifs with h
    · rw [prod_pair (hl.ne h.1)]
      exact le_mul_of_one_le_right (mul_nonneg (hp u) (hp v))
        (by exact_mod_cast (show 1 ≤ m u v from h.2))
    · exact mul_nonneg (mul_nonneg (hp u) (hp v)) (Nat.cast_nonneg _)

theorem neighbor_at (hl : Function.Injective l) {p : V → ℝ} (hp : ∀ u, 0 ≤ p (l u)) (a : α) :
    neighborMass (edges l m) p (l a) ≤
      (∑ v, p (l v) * m a v) + (∑ u, p (l u) * m u a) := by
  let w : Finset V → ℝ := fun e ↦ if l a ∈ e then ∏ t ∈ e.erase (l a), p t else 0
  have hw (e) (he : e ∈ edges l m) : 0 ≤ w e := by
    unfold w
    split
    · obtain ⟨u,v,_,_,rfl⟩ := (mem_edges l m).mp he
      refine prod_nonneg fun t ht ↦ ?_
      have ht' := (mem_erase.mp ht).2
      simp only [mem_insert, mem_singleton] at ht'
      rcases ht' with rfl | rfl <;> exact hp _
    · exact le_rfl
  rw [neighborMass, incidentEdges, sum_filter]
  refine le_trans (sum_edges l m hw) ?_
  calc
    _ ≤ ∑ u, ∑ v, ((if u = a then p (l v) * (m u v : ℝ) else 0) +
          (if v = a then p (l u) * (m u v : ℝ) else 0)) := by
      refine sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ ?_
      have ht (b) : 0 ≤ p (l b) * (m u v : ℝ) := mul_nonneg (hp b) (Nat.cast_nonneg _)
      by_cases h : u ≠ v ∧ 0 < m u v
      · rw [if_pos h]
        have hf (b) := le_mul_of_one_le_right (hp b)
          (show (1:ℝ) ≤ m u v by exact_mod_cast (show 1 ≤ m u v from h.2))
        have hn : l u ∉ ({l v} : Finset V) := fun hh ↦ hl.ne h.1 (mem_singleton.mp hh)
        have hn' : l v ∉ ({l u} : Finset V) := fun hh ↦ hl.ne h.1 (mem_singleton.mp hh).symm
        by_cases hu : u = a
        · subst a
          simpa [w, h.1.symm, erase_insert hn] using hf v
        · by_cases hv : v = a
          · subst a
            rw [pair_comm (l u) (l v)]
            simpa [w, hu, erase_insert hn'] using hf u
          · simp [hu, hv, hl.eq_iff, Ne.symm hu, Ne.symm hv]
      · rw [if_neg h]
        exact add_nonneg (ite_nonneg (ht _) le_rfl) (ite_nonneg (ht _) le_rfl)
    _ = _ := by
      simp_rw [sum_add_distrib]
      rw [sum_comm]
      simp

theorem neighbor_le (hl : Function.Injective l) {p : V → ℝ} (hp : ∀ u, 0 ≤ p (l u))
    {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hh : ∀ a, (∑ v, p (l v) * m a v) + (∑ u, p (l u) * m u a) ≤ Δ) (t : V) :
    neighborMass (edges l m) p t ≤ Δ := by
  by_cases ht : ∃ a, l a = t
  · obtain ⟨a,rfl⟩ := ht
    exact (neighbor_at l m hl hp a).trans (hh a)
  · have hz : incidentEdges (edges l m) t = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro e he hte
      obtain ⟨u,v,_,_,rfl⟩ := (mem_edges l m).mp he
      simp only [mem_insert, mem_singleton] at hte
      rcases hte with h | h
      · exact ht ⟨u,h.symm⟩
      · exact ht ⟨v,h.symm⟩
    rw [neighborMass, hz, sum_empty]
    exact hΔ

def hits (C : Finset V) := (active m).filter (fun z ↦ pair l z ⊆ C)

theorem mem_hits {C : Finset V} {u v : α} :
    (u,v) ∈ hits l m C ↔ u ≠ v ∧ 0 < m u v ∧ l u ∈ C ∧ l v ∈ C := by
  simp [hits, active, pair, and_assoc, insert_subset_iff]

theorem hits_card (hl : Function.Injective l) (C : Finset V) :
    #(hits l m C) ≤ 2 * #(presentEdges (edges l m) C) := by
  refine card_le_mul_card_image_of_maps_to (f := pair l) ?_ 2 ?_
  · intro z hz
    obtain ⟨ha,hc⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_image_of_mem _ ha,hc⟩
  · intro e he
    obtain ⟨a,b,_,_,rfl⟩ := (mem_edges l m).mp (mem_filter.mp he).1
    refine le_trans (card_le_card (t := {(a,b),(b,a)}) ?_) card_le_two
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hh⟩ := mem_filter.mp h
    have hn := ((mem_hits l m).mp hx).1
    have hx' : l x ∈ ({l a,l b} : Finset V) := hh ▸ (show l x ∈ pair l (x,y) by simp [pair])
    have hy' : l y ∈ ({l a,l b} : Finset V) := hh ▸ (show l y ∈ pair l (x,y) by simp [pair])
    simp only [mem_insert, mem_singleton, hl.eq_iff] at hx' hy'
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> simp_all

open ColumnMaps

theorem selected_le (hl : Function.Injective l) (C : Finset V)
    {G : ℝ} (hG : 0 ≤ G) (h : ∀ u v, (m u v : ℝ) ≤ G) :
    mass (selected C ∘ l) (selected C ∘ l) m ≤
      ((∑ u, ∑ v, if u = v then m u v else 0 : ℕ) : ℝ) +
        2 * #(presentEdges (edges l m) C) * G := by
  have hc : ((#(hits l m C) : ℝ) * G) ≤ 2 * #(presentEdges (edges l m) C) * G := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hits_card l m hl C) hG
  refine le_trans ?_ (add_le_add_right hc _)
  change _ ≤ _ + ((_ : ℕ) : ℝ) * G
  rw [← nsmul_eq_mul, ← sum_const, hits, sum_filter, active, sum_filter, Fintype.sum_prod_type]
  simp only [Nat.cast_sum, ← sum_add_distrib]
  refine sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ ?_
  by_cases he : u = v
  · subst v
    by_cases ha : l u ∈ C <;> simp [selected, ha]
  · by_cases hp : 0 < m u v
    · by_cases ha : l u ∈ C <;> by_cases hb : l v ∈ C <;>
        simp [selected, he, hp, pair, ha, hb, insert_subset_iff, h u v]
    · simp [he, Nat.eq_zero_of_not_pos hp]

end Erdos66.Digit.Diagonal
end
end
end F152
section F153


/-! The same finite convolution, evaluated at vertex probabilities or at
the indicator of a sample. The self term keeps both orientations. -/

section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit

def lifted {V : Type*} {q : ℕ} (A : Tile q) (f : ℕ → Fin q → V) (p : V → ℝ) (x : ℕ) :=
  p (f (x/q) (A.τ (x%q)))

theorem lifted_pack {V : Type*} {q : ℕ} (A : Tile q) (f : ℕ → Fin q → V)
    (p : V → ℝ) {x : ℕ} (hx : x < q) (a : ℕ) :
    lifted A f p (x+q*a) = p (f a (A.τ x)) := by
  rw [lifted, pack_mod hx, pack_div hx]

theorem masked_ext {q : ℕ} (_hq : 0 < q) {D L : Finset ℕ} {f g : ℕ → ℝ}
    (he : ∀ a ∈ L, ∀ x ∈ D, f (x+q*a) = g (x+q*a)) :
    masked q D L f = masked q D L g := by
  funext x
  unfold masked
  split_ifs with h
  · have H := he _ h.2 _ h.1
    rwa [Nat.mod_add_div] at H
  · rfl

theorem conv_cut_zero {f g : ℕ → ℝ} {a b i j n : ℕ} (hn : b+j ≤ n) :
    conv (cut f a b) (cut g i j) n = 0 := by
  refine sum_eq_zero fun p hp ↦ ?_
  have h := mem_antidiagonal.mp hp
  unfold cut
  split_ifs <;> first | omega | simp

namespace NearData
variable {V : Type*} {q : ℕ} {S : Finset V} {p : V → ℝ}
    {ε η c P W L : ℝ} {z r κ D : ℕ}
variable (N : NearData V q)

def width := q*N.b + q*N.j

def targets := range N.width

def tests (e : Bool) (n : ℕ) :=
  N.map.test (N.A.table N.B) (Ico N.a N.b) (Ico N.i N.j) e n

def ordered (p : V → ℝ) (n : ℕ) :=
  ∑ e, (N.tests e n).productMean p (N.tests e n).weight

def diagMass (p : V → ℝ) (n : ℕ) (j : Bool × ℕ) :=
  mass (p ∘ N.map.left j.2) (p ∘ N.map.left j.2)
    ((N.A.table N.B).entry (n%q) false j.1)

def diagonal (p : V → ℝ) (n : ℕ) :=
  ∑ j ∈ selfIndices (Ico N.a N.b) (n/q), N.diagMass p n j

def estimate (p : V → ℝ) (n : ℕ) :=
  conv (masked q N.A.D (Ico N.a N.b) (lifted N.A N.map.left p))
    (masked q N.B.D (Ico N.i N.j) (lifted N.B N.map.right p)) n

def ideal (c : ℝ) (n : ℕ) :=
  conv (cut (weight c) (q*N.a) (q*N.b)) (cut (weight c) (q*N.i) (q*N.j)) n

theorem error_eq (c : ℝ) (C : Finset V) (n : ℕ) :
    N.error c C n = |N.estimate (ColumnMaps.selected C) n - N.ideal c n| := by
  rw [estimate, masked_Ico N.A.pos, masked_Ico N.B.pos]
  rfl

theorem error_of_not_mem {n : ℕ} (hn : n ∉ N.targets) (c : ℝ) (C : Finset V) :
    N.error c C n = 0 := by
  have h : q*N.b + q*N.j ≤ n := not_lt.mp (mt mem_range.mpr hn)
  rw [error, left, right, conv_cut_zero h, conv_cut_zero h, sub_self, abs_zero]

theorem lifted_encodes (p : V → ℝ) :
    N.map.Encodes (N.A.table N.B) (Ico N.a N.b) (Ico N.i N.j) p
      (lifted N.A N.map.left p) (lifted N.B N.map.right p) :=
  ⟨fun _ _ _ hx ↦ (lifted_pack N.A _ _ (N.A.lt _ hx) _).symm,
    fun _ _ _ hy ↦ (lifted_pack N.B _ _ (N.B.lt _ hy) _).symm⟩

variable {N}

theorem estimate_cross (h : N.b ≤ N.i) (p : V → ℝ) (n : ℕ) :
    N.estimate p n = N.ordered p n := by
  exact (N.lifted_encodes p).cross (fun _ ha _ hb ↦
    ((mem_Ico.mp ha).2.trans_le h).trans_le (mem_Ico.mp hb).1) n

theorem Self.estimate (h : N.Self P) (p : V → ℝ) (n : ℕ) :
    N.estimate p n = 2 * N.ordered p n + N.diagonal p n := by
  obtain ⟨hA,_,ha,hb,hm,_⟩ := h
  have H := N.lifted_encodes p
  rw [← ha, ← hb, ← hm, ← hA] at H
  have he := H.self rfl n
  unfold NearData.estimate ordered tests diagonal diagMass
  rw [← ha, ← hb, ← hm, ← hA]
  refine he.trans ?_
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  have hj' := (mem_selfIndices.mp hj).1
  have hc := H.component hj' hj' (n%q) j.1
  rw [← hm] at hc
  exact hc.symm

theorem Sampling.estimate (h : N.Sampling c S p) (n : ℕ) :
    N.estimate p n =
    conv (masked q N.A.D (Ico N.a N.b) (sample c N.d N.A.density))
      (masked q N.B.D (Ico N.i N.j) (sample c N.e N.B.density)) n := by
  have H := N.lifted_encodes p
  unfold NearData.estimate
  rw [masked_ext N.A.pos (f := lifted N.A N.map.left p)
    (g := sample c N.d N.A.density) (D := N.A.D) (L := Ico N.a N.b)
    (fun _ ha _ hx ↦ (H.1 _ ha _ hx).symm.trans (h.encodes.1 _ ha _ hx))]
  rw [masked_ext N.B.pos (f := lifted N.B N.map.right p)
    (g := sample c N.e N.B.density) (D := N.B.D) (L := Ico N.i N.j)
    (fun _ hb _ hy ↦ (H.2 _ hb _ hy).symm.trans (h.encodes.2 _ hb _ hy))]

theorem estimate_error (hs : N.Sampling c S p) (hd : N.Sized D L P ε W z r κ)
    (hc : 0 < c) (hε : ε ≤ 1) (hk : 2 ≤ κ) (hη : 0 ≤ η) (he : 2 ≤ η*κ) (n : ℕ) :
    |N.estimate p n - N.ideal c n| ≤
      (relError ((1-ε)^z) ((1+ε)^z) η + 2*(1+ε)^z/κ) * (c * log ((n:ℝ)+2)) := by
  have hA := hd.data.profile.flatBlock hd.tol_nonneg hε (Tile.density_pos hd.data.left)
    (Tile.density_pos hd.data.right) (N.A.mean_eq N.B)
  rw [hs.estimate, masked_Ico N.A.pos, masked_Ico N.B.pos]
  exact hA.cut_error (b := N.b) (j := N.j) hc hk hη he hd.left hd.right
    hs.left_dvd hs.right_dvd n

end NearData
end Erdos66.Digit
end
end
end F153
section F154


/-! Explicit numerical tests for all targets of a pair of stages.
The parameter E majorizes c log(n+q+2), including the shifted targets
needed when the two carries are compared. -/

section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit

structure Trial where
  G : ℝ
  M : ℝ
  H : ℝ
  R : ℝ
  D : ℝ
  η : ℝ
  a : ℝ
  u : ℝ
  x : ℝ
  y : ℝ
  t : ℕ

namespace Trial

variable (T : Trial)

def allowance := ColumnTest.allowance T.G T.D T.x T.y (T.t+1) T.t

def omission (P : ℝ) :=
  P + 2 * ((2*(T.t+1)^2 : ℕ) : ℝ) * T.G + exp (-T.R)

def loss (ε P E : ℝ) (z κ : ℕ) :=
  (relError ((1-ε)^z) ((1+ε)^z) T.η + 2*(1+ε)^z/κ) * E +
    4 * T.allowance + T.omission P

def risk (L W : ℝ) :=
  2 * (exp (128*W) * ColumnTest.failure T.G T.M T.R T.D (exp (64*W))
    T.a T.u T.x T.y (T.t+1) T.t) +
    exp (64*L) * (3 * exp (-((T.t+1 : ℕ) : ℝ) * T.R))

structure Valid (ε P E : ℝ) (z κ : ℕ) : Prop where
  tol : ε ≤ 1
  columns : 2 ≤ κ
  variation : 0 ≤ T.η
  round : 2 ≤ T.η*κ
  weight : (((2^16)^z : ℕ) : ℝ) ≤ T.G
  total : (1+ε)^z * ((1+T.η)^2 * (2*E)) ≤ T.M
  heavy : (z * ε * (1+ε)^z) * ((1+T.η)^2 * (2*E)) ≤ T.H
  small : (1+ε)^z * (E/κ) ≤ exp (-T.R)
  degree : 2 * (P * √(E/κ)) ≤ exp (-T.R)
  second : 3 * T.M * exp (-T.R) ≤ exp (-T.D)
  light_param : T.a ∈ Set.Icc (0:ℝ) 1
  heavy_param : 0 ≤ T.u
  light_cost : 0 ≤ T.x
  heavy_cost : 0 ≤ T.y
  tilt : exp T.u * T.H ≤ T.y

variable {T} {ε P E : ℝ} {z κ : ℕ}

theorem Valid.weight_pos (h : T.Valid ε P E z κ) : 0 < T.G :=
  lt_of_lt_of_le (by positivity) h.weight

theorem Valid.allowance_nonneg (h : T.Valid ε P E z κ) : 0 ≤ T.allowance := by
  have hG := h.weight_pos
  have hx := h.light_cost
  have hy := h.heavy_cost
  unfold allowance ColumnTest.allowance
  positivity

theorem Valid.omission_nonneg (h : T.Valid ε P E z κ) (hP : 0 ≤ P) : 0 ≤ T.omission P := by
  have hG := h.weight_pos
  unfold omission
  positivity

theorem Valid.rel_nonneg (h : T.Valid ε P E z κ) (hε : 0 ≤ ε) :
    0 ≤ relError ((1-ε)^z) ((1+ε)^z) T.η + 2*(1+ε)^z/κ := by
  have hu := one_le_pow₀ (show 1 ≤ 1+ε by linarith) (n := z)
  have hv := one_le_pow₀ (show 1 ≤ 1+T.η by linarith [h.variation]) (n := 2)
  have hl := pow_le_one₀ (sub_nonneg.mpr h.tol) (show 1-ε ≤ 1 by linarith) (n := z)
  exact add_nonneg (sub_nonneg.mpr (hl.trans (one_le_mul_of_one_le_of_one_le hu hv)))
    (by positivity)

end Trial

namespace NearData

variable {V : Type*} {q D z r κ : ℕ} {N : NearData V q}
    {S : Finset V} {p : V → ℝ} {L P ε W c : ℝ}

theorem Sized.width (h : N.Sized D L P ε W z r κ) :
    (N.width : ℝ) ≤ exp (64*L) := by
  have H := h.length
  apply le_trans _ ((log_le_iff_le_exp (by positivity)).mp H)
  unfold NearData.width
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) q, Nat.cast_nonneg (α := ℝ) N.b,
    Nat.cast_nonneg (α := ℝ) N.j]

theorem Sized.log_bound (h : N.Sized D L P ε W z r κ) {n : ℕ} (hn : n ≤ N.width+q) :
    log ((n:ℝ)+2) ≤ 64*L := by
  refine le_trans (log_le_log (by positivity) ?_) h.length
  have hn' : (n:ℝ) ≤ N.width+q := by exact_mod_cast hn
  unfold NearData.width at hn'
  push_cast at hn'
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem Sized.log_cost (h : N.Sized D L P ε W z r κ) (hc : 0 < c)
    {n : ℕ} (hn : n ≤ N.width+q) : c * log ((n:ℝ)+2) ≤ c * (64*L) :=
  mul_le_mul_of_nonneg_left (h.log_bound hn) hc.le

theorem Sized.column_count (h : N.Sized D L P ε W z r κ) (n : ℕ) (e : Bool) :
    ((#(N.tests e n).indices : ℕ) : ℝ) ≤ exp (64*W) := by
  refine le_trans ?_ ((log_le_iff_le_exp (by positivity)).mp h.columns)
  refine le_trans (Nat.cast_le.mpr (N.map.test_card _ _ _ _ _)) ?_
  rw [Nat.card_Ico]
  have hl : ((N.b-N.a : ℕ):ℝ) ≤ N.b := Nat.cast_le.mpr (Nat.sub_le _ _)
  linarith [Nat.cast_nonneg (α := ℝ) N.j]

theorem Sized.record_count (h : N.Sized D L P ε W z r κ) (e : Bool) :
    ((#(N.targets.image (N.tests e)) : ℕ) : ℝ) ≤ exp (128*W) := by
  have htop : ∀ n ∈ N.targets, n / (N.A.table N.B).q < N.b+N.j := by
    intro n hn
    apply (Nat.div_lt_iff_lt_mul N.A.pos).mpr
    rw [Nat.mul_comm, Nat.mul_add]
    exact mem_range.mp hn
  have hc := N.map.test_image (N.A.table N.B) (Ico N.a N.b) (Ico N.i N.j) e N.targets htop
  have hr : (r:ℝ) ≤ exp (64*W) := by
    rcases Nat.eq_zero_or_pos r with hr | hr
    · simp [hr, (exp_pos _).le]
    · exact (log_le_iff_le_exp (Nat.cast_pos.mpr hr)).mp h.records
  have hk := (log_le_iff_le_exp (by positivity)).mp h.columns
  refine le_trans (Nat.cast_le.mpr hc) ?_
  rw [Nat.cast_mul, Nat.cast_add, show 128*W = 64*W+64*W by ring, exp_add]
  exact mul_le_mul (by linarith) ((Nat.cast_le.mpr h.data.profile.records).trans hr)
    (Nat.cast_nonneg _) (exp_pos _).le

end NearData
end Erdos66.Digit
end
end
end F154
section F155


/-! Uniform bounds for the unequal-column tests. The square root of
the radix times the sampling density is the scale used in the degree
bound, so the support sizes cancel exactly. -/

section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit

theorem sample_le {q κ d x a n : ℕ} {A : Tile q} {c E : ℝ}
    (hc : 0 < c) (hs : 1 ≤ A.scale) (hk : 0 < κ) (ha : κ ≤ a)
    (hx : x < q) (hd : d ∣ q) (hn : x+q*a ≤ n) (hE : c * log ((n:ℝ)+2) ≤ E) :
    sample c d A.density (x+q*a) ≤ √(E/κ) / A.scale := by
  have hpos := zero_lt_one.trans_le hs
  have hρ := Tile.density_pos hs
  have hlo := ((in_column hx a).round hd).lower ha
  have hup := (Nat.mul_div_le (x+q*a) d).trans hn
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr A.pos
  rw [le_div_iff₀ hpos, ← A.density_scale, sample, ← mul_assoc, div_mul_cancel₀ _ hρ.ne']
  apply le_sqrt_of_sq_le
  rw [mul_pow, sq_sqrt hq.le, sq]
  exact ((le_div_iff₀ hq).mp (weight_pair_small hc A.pos hk hlo hlo hup hup)).trans
    (div_le_div_of_nonneg_right hE (Nat.cast_nonneg _))

theorem scale_cancel {u P R : ℝ} (h : 0 < u) (hP : 0 ≤ P) {x : ℝ}
    (ht : 2*(P * √x) ≤ exp (-R)) : √x / u * (P*u) ≤ exp (-R) := by
  have h₁ : √x / u * (P*u) = P * √x := by field_simp
  rw [h₁]
  linarith [mul_nonneg hP (sqrt_nonneg x)]

namespace NearData

variable {V : Type*} {q D z r κ : ℕ} {N : NearData V q}
    {S : Finset V} {p : V → ℝ} {L P ε W c : ℝ} {T : Trial}

theorem Sized.bounded (h : N.Sized D L P ε W z r κ) (hs : N.Sampling c S p)
    (hc : 0 < c) (hk : 0 < κ) :
    N.map.Bounded (Ico N.a N.b) (Ico N.i N.j) S p
      (√(c*(64*L)/κ) / N.A.scale) (√(c*(64*L)/κ) / N.B.scale) where
  nonneg v hv := (hs.prob v hv).1
  mem_left := hs.mem_left
  mem_right := hs.mem_right
  left_nonneg := div_nonneg (sqrt_nonneg _) N.A.scale_nonneg
  right_nonneg := div_nonneg (sqrt_nonneg _) N.B.scale_nonneg
  left a ha u := by
    obtain ⟨x,hx,hp⟩ := hs.upper_left a ha u
    have hlt := (in_column hx a).2.trans_le (Nat.mul_le_mul_left q (mem_Ico.mp ha).2)
    refine hp.trans (sample_le hc h.data.left hk (h.left.trans (mem_Ico.mp ha).1) hx
      hs.left_dvd hlt.le (h.log_cost hc ?_))
    unfold NearData.width
    omega
  right b hb v := by
    obtain ⟨x,hx,hp⟩ := hs.upper_right b hb v
    have hlt := (in_column hx b).2.trans_le (Nat.mul_le_mul_left q (mem_Ico.mp hb).2)
    refine hp.trans (sample_le hc h.data.right hk (h.right.trans (mem_Ico.mp hb).1) hx
      hs.right_dvd hlt.le (h.log_cost hc ?_))
    unfold NearData.width
    omega

theorem Sized.test_valid (h : N.Sized D L P ε W z r κ) (hs : N.Sampling c S p)
    (hc : 0 < c) (ht : T.Valid ε P (c*(64*L)) z κ)
    (e : Bool) {n : ℕ} (hn : n ∈ N.targets) :
    ∃ U, (N.tests e n).Valid S p U T.G T.M T.H T.R T.D := by
  have hk := ht.columns
  have hb := h.bounded hs hc (by omega)
  have hn' : n < N.width := mem_range.mp hn
  have hE := h.log_cost hc (Nat.add_le_add_right hn'.le q)
  have hE' := h.log_cost hc (hn'.le.trans (Nat.le_add_right N.width q))
  have h₀ := h.tol_nonneg
  have hP := zero_le_one.trans h.data.bound
  have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (show (0:ℝ) ≤ 2 by norm_num))
    (sq_nonneg (1+T.η))
  refine ⟨_, ColumnMaps.test_valid hs.encodes hb h.data.profile h.data.degree h₀ ht.tol
    (Tile.density_pos h.data.left) (Tile.density_pos h.data.right) (N.A.mean_eq N.B) hc hk
    ht.variation ht.round (fun _ ha ↦ h.left.trans (mem_Ico.mp ha).1)
    (fun _ hb ↦ h.right.trans (mem_Ico.mp hb).1) hs.left_dvd hs.right_dvd ht.weight
    ?_ ?_ ?_ (scale_cancel (zero_lt_one.trans_le h.data.right) hP ht.degree)
    (scale_cancel (zero_lt_one.trans_le h.data.left) hP ht.degree) ht.second e⟩
  · exact (mul_le_mul_of_nonneg_left hmul (by positivity)).trans ht.total
  · exact (mul_le_mul_of_nonneg_left hmul (by positivity)).trans ht.heavy
  · exact (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hE' (Nat.cast_nonneg _)) (by positivity)).trans ht.small

theorem Sized.carry_tail (h : N.Sized D L P ε W z r κ) (hs : N.Sampling c S p)
    (hc : 0 < c) (ht : T.Valid ε P (c*(64*L)) z κ) (e : Bool) :
    eventMass S.powerset (bernoulliWeight S p) (fun C ↦ ∃ n ∈ N.targets,
      T.allowance < |(N.tests e n).raw C - (N.tests e n).productMean p (N.tests e n).weight|) ≤
      exp (128*W) * ColumnTest.failure T.G T.M T.R T.D (exp (64*W))
        T.a T.u T.x T.y (T.t+1) T.t :=
  ColumnTest.all_records ht.weight_pos hs.prob (fun _ ↦ h.test_valid hs hc ht e)
    (fun n _ ↦ h.column_count n e) (exp_pos _).le (h.record_count e)
    ht.light_param ht.heavy_param ht.tilt _ _

end NearData
end Erdos66.Digit
end
end
end F155
section F156


/-! Equal-column self pairs. The loop bound uses no probability. The
remaining graph is simple after discarding the order of its edges. -/

section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit

theorem sum_le_one_term {I : Type*} {A : Finset I} {f : I → ℝ} {M : ℝ}
    (hA : #A ≤ 1) (hM : 0 ≤ M) (h : ∀ i ∈ A, f i ≤ M) : (∑ i ∈ A, f i) ≤ M := by
  refine le_trans (sum_le_sum h) ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_of_le_one_left hM (by exact_mod_cast hA)

namespace NearData
variable {V : Type*} {q D z r κ : ℕ} {N : NearData V q}
    {S : Finset V} {p : V → ℝ} {L P ε W c : ℝ} {T : Trial}

def diagEdges (N : NearData V q) (n : ℕ) (j : Bool × ℕ) :=
  Diagonal.edges (N.map.left j.2) ((N.A.table N.B).entry (n%q) false j.1)

def many (N : NearData V q) (t n : ℕ) (C : Finset V) :=
  ∃ j ∈ selfIndices (Ico N.a N.b) (n/q),
    2*(t+1)^2 ≤ #(presentEdges (N.diagEdges n j) C)

theorem Self.mass_bound (h : N.Self P)
    (hd : N.Sized D L P ε W z r κ) (hs : N.Sampling c S p)
    (hc : 0 < c) (hL : 0 ≤ L) (ht : T.Valid ε P (c*(64*L)) z κ)
    (n : ℕ) {j : Bool × ℕ} (hj : j ∈ selfIndices (Ico N.a N.b) (n/q)) :
    N.diagMass p n j ≤ exp (-T.R) := by
  have ha := (mem_selfIndices.mp hj).1
  have hk := ht.columns
  have hb := hd.bounded hs hc (by omega)
  have he : (N.A.table N.B).mean = N.A.scale^2 := by rw [← h.1, N.A.scale_sq]
  have hpos := zero_lt_one.trans_le hd.data.left
  have hm : 0 < (N.A.table N.B).mean := he.symm ▸ (sq_pos_of_pos hpos)
  have h₀ := (hd.data.profile.supported n j.1).2
  let Z := c*(64*L)/κ
  have hZ : 0 ≤ Z := by unfold Z; positivity
  refine le_trans (mass_le hm hZ h₀ ?_) ht.small
  intro x y _
  have hxy := mul_le_mul (hb.left _ ha x) (hb.left _ ha y)
    (hb.nonneg _ (hb.mem_left _ ha y)) (hb.left_nonneg)
  refine (mul_le_mul_of_nonneg_left hxy hm.le).trans_eq ?_
  rw [he]
  change N.A.scale^2 * (√Z/N.A.scale * (√Z/N.A.scale)) = Z
  field_simp
  rw [sq_sqrt hZ]

theorem Self.graph_bounds (h : N.Self P)
    (hd : N.Sized D L P ε W z r κ) (hs : N.Sampling c S p)
    (hc : 0 < c) (hL : 0 ≤ L) (ht : T.Valid ε P (c*(64*L)) z κ)
    (n : ℕ) {j : Bool × ℕ} (hj : j ∈ selfIndices (Ico N.a N.b) (n/q)) :
    TwoGraph (N.diagEdges n j) S ∧ graphMean (N.diagEdges n j) p ≤ exp (-T.R) ∧
      ∀ v ∈ S, neighborMass (N.diagEdges n j) p v ≤ exp (-T.R) := by
  have ha := (mem_selfIndices.mp hj).1
  have hk := ht.columns
  have hb := hd.bounded hs hc (by omega)
  have hi := N.map.left_inj j.2
  have hm := hb.mem_left _ ha
  have h₀ := fun u ↦ hb.nonneg _ (hm u)
  refine ⟨Diagonal.twoGraph _ _ hi hm,
    (Diagonal.graphMean_le _ _ hi h₀).trans (h.mass_bound hd hs hc hL ht n hj), ?_⟩
  intro v _
  refine Diagonal.neighbor_le _ _ hi h₀ (exp_pos _).le ?_ v
  intro a
  have hq : n%q < (N.A.table N.B).q := Nat.mod_lt _ N.A.pos
  have hu := hd.data.degree.left_sum hq false j.1 a
  have hv := hd.data.degree.right_sum hq false j.1 a
  rw [← congrArg Tile.scale h.1] at hu
  have hu' := row_expectation hb.left_nonneg (hb.left _ ha) hu
  have hv' := row_expectation hb.left_nonneg (hb.left _ ha) hv
  have hpos := zero_lt_one.trans_le hd.data.left
  have H : √(c*(64*L)/κ) / N.A.scale * (P*N.A.scale) = P*√(c*(64*L)/κ) := by field_simp
  refine (add_le_add hu' hv').trans ?_
  rw [H, ← two_mul]
  exact ht.degree

theorem Self.many_tail (h : N.Self P)
    (hd : N.Sized D L P ε W z r κ) (hs : N.Sampling c S p)
    (hc : 0 < c) (hL : 0 ≤ L) (ht : T.Valid ε P (c*(64*L)) z κ) (n : ℕ) :
    eventMass S.powerset (bernoulliWeight S p) (N.many T.t n) ≤
      3 * exp (-((T.t+1 : ℕ) : ℝ) * T.R) := by
  have law := bernoulli_law S p hs.prob
  refine (eventMass_union_bound law.nonneg (selfIndices (Ico N.a N.b) (n/q))
    (fun j C ↦ 2*(T.t+1)^2 ≤ #(presentEdges (N.diagEdges n j) C))).trans ?_
  refine sum_le_one_term (selfIndices_card _ _) (by positivity) ?_
  intro j hj
  obtain ⟨hg,hm,hn⟩ := h.graph_bounds hd hs hc hL ht n hj
  exact law.many_edges_exp hg hm hn T.t

theorem Self.loop_bound (h : N.Self P) (n : ℕ) (e : Bool) :
    ((N.A.table N.B).rowTally Eq (n%q) false e : ℝ) ≤ P := by
  have H := h.2.2.2.2.2 _ (Nat.mod_lt n N.A.pos) false
  exact (Nat.cast_le.mpr ((N.A.table N.B).rowTally_tally Eq (n%q) false e)).trans H

theorem Self.diagonal_error (h : N.Self P)
    (hd : N.Sized D L P ε W z r κ) (hs : N.Sampling c S p)
    (hc : 0 < c) (hL : 0 ≤ L) (ht : T.Valid ε P (c*(64*L)) z κ)
    (n : ℕ) (C : Finset V) (hn : ¬ N.many T.t n C) :
    |N.diagonal (ColumnMaps.selected C) n - N.diagonal p n| ≤ T.omission P := by
  have hG := ht.weight_pos
  have hP := zero_le_one.trans hd.data.bound
  have h₁ : N.diagonal p n ≤ exp (-T.R) :=
    sum_le_one_term (selfIndices_card _ _) (exp_pos _).le (fun _ ↦ h.mass_bound hd hs hc hL ht n)
  have h₂ : N.diagonal (ColumnMaps.selected C) n ≤
      P + 2*((2*(T.t+1)^2 : ℕ):ℝ)*T.G := by
    refine sum_le_one_term (selfIndices_card _ _) (by positivity) ?_
    intro j hj
    have hcard : #(presentEdges (N.diagEdges n j) C) < 2*(T.t+1)^2 :=
      lt_of_not_ge fun hh ↦ hn ⟨j,hj,hh⟩
    refine le_trans (Diagonal.selected_le _ _ (N.map.left_inj _) C hG.le ?_)
      (add_le_add (h.loop_bound n j.1) ?_)
    · intro u v
      exact (Nat.cast_le.mpr (hd.data.profile.edge _ (Nat.mod_lt n N.A.pos) _ _ u v)).trans ht.weight
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard.le)
        (by norm_num)) hG.le
  have h₃ : 0 ≤ N.diagonal p n := by
    unfold diagonal diagMass mass
    simp only [Function.comp_apply]
    refine sum_nonneg fun j hj ↦ ?_
    have hp := fun u ↦ (hs.prob _ (hs.mem_left _ (mem_selfIndices.mp hj).1 u)).1
    exact sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦
      mul_nonneg (mul_nonneg (hp u) (hp v)) (Nat.cast_nonneg _)
  have h₄ : 0 ≤ N.diagonal (ColumnMaps.selected C) n := by
    unfold diagonal diagMass mass
    simp only [Function.comp_apply]
    have hsel (v : V) : 0 ≤ ColumnMaps.selected C v := by
      unfold ColumnMaps.selected
      split <;> norm_num
    exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦
      mul_nonneg (mul_nonneg (hsel _) (hsel _)) (Nat.cast_nonneg _)
  rw [abs_le, Trial.omission]
  constructor <;> linarith

end NearData
end Erdos66.Digit
end
end
end F156
section F157


/-! A simultaneous bound for all integer targets at a fixed pair of
stages. Only the equal-column graph spends a union over all integers. -/

section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit.NearData

variable {V : Type*} {q D z r κ : ℕ} {N : NearData V q}
    {S : Finset V} {p : V → ℝ} {L P ε W c : ℝ} {T : Trial}

def carryEvent (N : NearData V q) (p : V → ℝ) (T : Trial) (C : Finset V) :=
  ∃ e ∈ (univ : Finset Bool), ∃ n ∈ N.targets,
    T.allowance < |(N.tests e n).raw C - (N.tests e n).productMean p (N.tests e n).weight|

def selfEvent (N : NearData V q) (P : ℝ) (T : Trial) (C : Finset V) :=
  N.Self P ∧ ∃ n ∈ N.targets, N.many T.t n C

theorem Sized.carryEvent_le (h : N.Sized D L P ε W z r κ) (hs : N.Sampling c S p)
    (hc : 0 < c) (ht : T.Valid ε P (c*(64*L)) z κ) :
    eventMass S.powerset (bernoulliWeight S p) (N.carryEvent p T) ≤
      2 * (exp (128*W) * ColumnTest.failure T.G T.M T.R T.D (exp (64*W))
        T.a T.u T.x T.y (T.t+1) T.t) := by
  unfold carryEvent
  refine le_trans (eventMass_union_bound (bernoulli_law S p hs.prob).nonneg _ _) ?_
  rw [Fintype.sum_bool, two_mul]
  exact add_le_add (h.carry_tail hs hc ht true) (h.carry_tail hs hc ht false)

theorem Sized.selfEvent_le (h : N.Sized D L P ε W z r κ) (hs : N.Sampling c S p)
    (hc : 0 < c) (hL : 0 ≤ L) (ht : T.Valid ε P (c*(64*L)) z κ) :
    eventMass S.powerset (bernoulliWeight S p) (N.selfEvent P T) ≤
      exp (64*L) * (3 * exp (-((T.t+1 : ℕ) : ℝ) * T.R)) := by
  by_cases he : N.Self P
  · have law := bernoulli_law S p hs.prob
    refine le_trans (eventMass_mono law.nonneg (fun _ _ hC ↦ hC.2)) ?_
    refine le_trans (eventMass_union_bound law.nonneg N.targets (N.many T.t)) ?_
    have hw : (#N.targets : ℝ) ≤ exp (64*L) := by rw [targets, card_range]; exact h.width
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (by positivity))
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun n _ ↦ he.many_tail h hs hc hL ht n
  · have hzero : eventMass S.powerset (bernoulliWeight S p) (N.selfEvent P T) = 0 := by
      simp [eventMass, selfEvent, he]
    rw [hzero]
    positivity

theorem ordered_error {C : Finset V} (hC : ¬ N.carryEvent p T C)
    {n : ℕ} (hn : n ∈ N.targets) :
    |N.ordered (ColumnMaps.selected C) n - N.ordered p n| ≤ 2 * T.allowance := by
  have hh (e : Bool) :
      |(N.tests e n).productMean (ColumnMaps.selected C) (N.tests e n).weight -
        (N.tests e n).productMean p (N.tests e n).weight| ≤ T.allowance := by
    have H := le_of_not_gt (fun h ↦ hC ⟨e,mem_univ _,n,hn,h⟩)
    unfold tests at H ⊢
    rw [ColumnMaps.raw_selected] at H
    exact H
  rw [ordered, ordered, ← sum_sub_distrib, Fintype.sum_bool, two_mul]
  exact (abs_add_le _ _).trans (add_le_add (hh true) (hh false))

theorem Sized.estimate_deviation (h : N.Sized D L P ε W z r κ) (hs : N.Sampling c S p)
    (hc : 0 < c) (hL : 0 ≤ L) (ht : T.Valid ε P (c*(64*L)) z κ)
    {C : Finset V} (ho : ¬ N.carryEvent p T C) (he : ¬ N.selfEvent P T C)
    {n : ℕ} (hn : n ∈ N.targets) :
    |N.estimate (ColumnMaps.selected C) n - N.estimate p n| ≤
      4*T.allowance + T.omission P := by
  have ho' := ordered_error ho hn
  rcases h.shape with hself | hcross
  · have hdiag := hself.diagonal_error h hs hc hL ht n C (fun hm ↦ he ⟨hself,n,hn,hm⟩)
    rw [hself.estimate, hself.estimate, abs_le]
    rw [abs_le] at hdiag ho'
    constructor <;> linarith
  · rw [estimate_cross hcross, estimate_cross hcross]
    exact ho'.trans (by linarith [ht.allowance_nonneg,
      ht.omission_nonneg (zero_le_one.trans h.data.bound)])

theorem Sized.no_exception (h : N.Sized D L P ε W z r κ) (hs : N.Sampling c S p)
    (hc : 0 < c) (hL : 0 ≤ L) (ht : T.Valid ε P (c*(64*L)) z κ)
    {C : Finset V} (ho : ¬ N.carryEvent p T C) (he : ¬ N.selfEvent P T C)
    (n : ℕ) : N.error c C n ≤ T.loss ε P (c*(64*L)) z κ := by
  have hrel := ht.rel_nonneg h.tol_nonneg
  unfold Trial.loss
  by_cases hn : n ∈ N.targets
  · rw [N.error_eq]
    have hn' : n ≤ N.width + q := (mem_range.mp hn).le.trans (Nat.le_add_right _ _)
    have H := (estimate_error hs h hc ht.tol ht.columns ht.variation ht.round n).trans
      (mul_le_mul_of_nonneg_left (h.log_cost hc hn') hrel)
    exact (abs_sub_le _ (N.estimate p n) _).trans
      ((add_le_add (h.estimate_deviation hs hc hL ht ho he hn) H).trans_eq (by ring))
  · rw [N.error_of_not_mem hn]
    exact add_nonneg (add_nonneg (mul_nonneg hrel (by positivity))
      (mul_nonneg (by norm_num) ht.allowance_nonneg))
      (ht.omission_nonneg (zero_le_one.trans h.data.bound))

theorem Sized.simultaneous (h : N.Sized D L P ε W z r κ) (hs : N.Sampling c S p)
    (hc : 0 < c) (hL : 0 ≤ L) (ht : T.Valid ε P (c*(64*L)) z κ) :
    eventMass S.powerset (bernoulliWeight S p)
      (fun C ↦ ∃ n : ℕ, T.loss ε P (c*(64*L)) z κ < N.error c C n) ≤ T.risk L W := by
  have law := bernoulli_law S p hs.prob
  refine le_trans (eventMass_mono law.nonneg ?_) ((eventMass_or law.nonneg
    (N.carryEvent p T) (N.selfEvent P T)).trans
      (add_le_add (h.carryEvent_le hs hc ht) (h.selfEvent_le hs hc hL ht)))
  rintro C _ ⟨n,hn⟩
  by_contra! H
  exact hn.not_ge (h.no_exception hs hc hL ht H.1 H.2 n)

end Erdos66.Digit.NearData
end
end
end F157
section F158


/-! A choice of parameters with truncation order proportional to the
number of digits. The threshold does not depend on the requested
accuracy, the digit construction constants, or the target. -/

section
open Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit

namespace Scale

def rate (c : ℝ) := 1 + 1024*c

def G (D : ℕ) := (2:ℝ)^(256*D)

def t (D : ℕ) := 1048576*D

def hits (D : ℕ) := ((2*(t D+1)^2 : ℕ):ℝ)

def R (D : ℕ) (L : ℝ) := L/(512*D)

def param (c β : ℝ) := β/(2*rate c)

def exponent (c β : ℝ) := param c β * β / 8

def trial (c β L ε : ℝ) (D z : ℕ) : Trial where
  G := G D
  M := rate c * L
  H := z * ε * (rate c * L)
  R := R D L
  D := R D L / 2
  η := 1/D
  a := param c β
  u := 2 * G D
  x := β*L
  y := β*L
  t := t D

end Scale

open Scale in
def threshold (c : ℝ) (D : ℕ) :=
  max (8 * Scale.rate c * (2048*D)^2)
    ((D:ℝ) * ((((t D+1 : ℕ) : ℝ)+2) * (hits D * G D) + G D))

/-- All hypotheses used in the scalar estimates. -/
structure Scale (c L P ε W : ℝ) (D z κ : ℕ) : Prop where
  positive : 0 < c
  many : 2 ≤ D
  length : threshold c D ≤ L
  growth : P^2 ≤ L
  bound : 1 ≤ P
  positions : z ≤ 16*D
  tol_nonneg : 0 ≤ ε
  tol : ε ≤ exp (-((2:ℝ)^(512*D)))
  step_low : L ≤ 64 * D * W
  step_high : D * W ≤ 64 * L
  start : W ≤ log κ

namespace Scale
variable {c L P ε W : ℝ} {D z κ : ℕ}

theorem G_pos (D : ℕ) : 0 < G D := by unfold G; positivity

theorem hits_pos (D : ℕ) : 0 < hits D := by unfold hits; positivity

theorem rate_ge_one (hc : 0 < c) : 1 ≤ rate c := by unfold rate; linarith

theorem cast_many (h : Scale c L P ε W D z κ) : (2:ℝ) ≤ D := by exact_mod_cast h.many

theorem D_pos (h : Scale c L P ε W D z κ) : (0:ℝ) < D := by linarith [h.cast_many]

theorem rate_pos (h : Scale c L P ε W D z κ) : 0 < rate c :=
  zero_lt_one.trans_le (rate_ge_one h.positive)

theorem L_bound (h : Scale c L P ε W D z κ) :
    8 * rate c * (2048*D)^2 ≤ L :=
  (le_max_left _ _).trans h.length

theorem L_large (h : Scale c L P ε W D z κ) : (D:ℝ)^2 ≤ L := by
  have H := mul_le_mul_of_nonneg_right (rate_ge_one h.positive) (sq_nonneg (2048*(D:ℝ)))
  nlinarith [h.L_bound, sq_nonneg (D:ℝ)]

theorem L_ge_D (h : Scale c L P ε W D z κ) : (D:ℝ) ≤ L := by
  nlinarith [h.cast_many, h.L_large]

theorem L_pos (h : Scale c L P ε W D z κ) : 0 < L := h.D_pos.trans_le h.L_ge_D

theorem R_pos (h : Scale c L P ε W D z κ) : 0 < R D L :=
  div_pos h.L_pos (mul_pos (by norm_num) h.D_pos)

theorem W_bound (h : Scale c L P ε W D z κ) : 8*R D L ≤ W := by
  rw [R, ← mul_div_assoc, div_le_iff₀ (mul_pos (by norm_num) h.D_pos)]
  linarith [h.step_low]

theorem truncation (h : Scale c L P ε W D z κ) :
    (((t D+1 : ℕ) : ℝ)+2) * (hits D * G D) + G D ≤ L/D := by
  rw [le_div_iff₀ h.D_pos, mul_comm]
  exact (le_max_right _ _).trans h.length

theorem target_size (h : Scale c L P ε W D z κ) : P ≤ L/D := by
  rw [le_div_iff₀ h.D_pos]
  nlinarith [sq_nonneg (P-(D:ℝ)), h.L_large, h.growth]

theorem multiplication (h : Scale c L P ε W D z κ) :
    8 * rate c * L ≤ exp (R D L / 2) := by
  have hd := h.D_pos
  have hr := h.R_pos
  have he : R D L / 4 ≤ exp (R D L / 4) := by linarith [add_one_le_exp (R D L / 4)]
  rw [show R D L / 2 = R D L / 4 + R D L / 4 by ring, exp_add, ← sq]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) he 2)
  rw [R, div_div, show 512*(D:ℝ)*4 = 2048*D by ring, div_pow,
    le_div_iff₀ (by positivity)]
  have H := mul_le_mul_of_nonneg_right h.L_bound h.L_pos.le
  linarith

theorem k_big (h : Scale c L P ε W D z κ) : exp (8*R D L) ≤ κ := by
  have hκ : 0 < κ := by
    by_contra! hκ
    have h' := h.start
    rw [Nat.eq_zero_of_le_zero hκ, Nat.cast_zero, log_zero] at h'
    linarith [h.W_bound, h.R_pos]
  exact (le_log_iff_exp_le (Nat.cast_pos.mpr hκ)).mp (h.W_bound.trans h.start)

theorem k_le (h : Scale c L P ε W D z κ) : 2*(D:ℝ) ≤ κ := by
  have h₁ := mul_le_mul_of_nonneg_right (rate_ge_one h.positive) h.L_pos.le
  have h₂ := exp_le_exp.mpr (show R D L / 2 ≤ 8*R D L by linarith [h.R_pos])
  linarith [h.L_ge_D,h.D_pos,h.multiplication,h.k_big]

theorem k_ge_two (h : Scale c L P ε W D z κ) : 2 ≤ κ := by
  exact_mod_cast (show (2:ℝ) ≤ κ by linarith [h.k_le,h.cast_many])

end Scale
end Erdos66.Digit
end
end
end F158
section F159


/-! The same tolerance pays for the heavy-edge exponential tilt and
for the deterministic nonuniformity of the two lower supports. -/

section
open Real
noncomputable section

namespace Erdos66.Digit.Scale

variable {c L P ε W : ℝ} {D z κ : ℕ}

theorem tol_eq (D : ℕ) : (2:ℝ)^(512*D) = (G D)^2 := by
  rw [G, ← pow_mul, show 256*D*2 = 512*D by omega]

theorem G_lower (D : ℕ) : 1 + 256*(D:ℝ) ≤ G D := by
  have H := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 by norm_num) (256*D)
  norm_num only [Nat.cast_mul, Nat.cast_ofNat, mul_one, show (1:ℝ)+1=2 by norm_num] at H
  exact H

theorem tilt_small (h : Scale c L P ε W D z κ) :
    exp (2*G D) * (z*ε) ≤ 1/D := by
  have hz : (z:ℝ) ≤ 16*D := by exact_mod_cast h.positions
  have hd := h.D_pos
  have hd' := h.cast_many
  have he : 16*(D:ℝ)^2 ≤ exp ((G D)^2 - 2*G D) := by
    refine le_trans ?_ (add_one_le_exp _)
    rw [show G D ^ 2 - 2*G D + 1 = (G D - 1)^2 by ring]
    have H := pow_le_pow_left₀ (show 0 ≤ 4*(D:ℝ) by positivity)
      (show 4*(D:ℝ) ≤ G D-1 by linarith [G_lower D]) 2
    linarith
  have hε := h.tol
  rw [tol_eq] at hε
  calc
    _ ≤ exp (2*G D) * (16*D * exp (-(G D)^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hz hε h.tol_nonneg (by positivity)) (exp_pos _).le
    _ = 16*(D:ℝ) / exp ((G D)^2 - 2*G D) := by
      rw [div_eq_mul_inv, ← exp_neg, neg_sub, sub_eq_add_neg, exp_add]
      ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) hd]
      linarith

theorem z_tol (h : Scale c L P ε W D z κ) : z*ε ≤ 1/(D:ℝ) := by
  have h₀ := h.tol_nonneg
  exact (le_mul_of_one_le_left (by positivity)
    (one_le_exp_iff.mpr (show 0 ≤ 2*G D by linarith [G_pos D]))).trans h.tilt_small

theorem one_over_D (h : Scale c L P ε W D z κ) : 1/(D:ℝ) ≤ 1/2 := by
  exact one_div_le_one_div_of_le (by norm_num) h.cast_many

theorem small_tol (h : Scale c L P ε W D z κ) : ε ≤ 1 :=
  h.tol.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

theorem lower (h : Scale c L P ε W D z κ) : 1 - 1/(D:ℝ) ≤ (1-ε)^z := by
  have H := one_add_mul_le_pow (show -2 ≤ -ε by linarith [h.small_tol]) z
  rw [sub_eq_add_neg]
  exact le_trans (by linarith [h.z_tol]) H

theorem upper (h : Scale c L P ε W D z κ) : (1+ε)^z ≤ 1 + 2*(1/(D:ℝ)) := by
  let x := (z:ℝ)*ε
  have hx : x ≤ 1/2 := h.z_tol.trans h.one_over_D
  have h₀ := h.tol_nonneg
  have hx₀ : 0 ≤ x := by unfold x; positivity
  have H : exp x ≤ 1 + 2*x := by
    rw [← neg_neg x, exp_neg]
    rw [inv_le_iff_one_le_mul₀ (exp_pos _)]
    have he := add_one_le_exp (-x)
    have hm := mul_le_mul_of_nonneg_right he (show 0 ≤ 1 + 2*x by positivity)
    nlinarith
  refine le_trans ?_ (H.trans (by linarith [show x ≤ 1/(D:ℝ) from h.z_tol]))
  unfold x
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp ε]) _

theorem upper_two (h : Scale c L P ε W D z κ) : (1+ε)^z ≤ 2 := by
  linarith [h.upper,h.one_over_D]

theorem relative (h : Scale c L P ε W D z κ) :
    relError ((1-ε)^z) ((1+ε)^z) (1/D) + 2*(1+ε)^z/κ ≤ 16*(1/(D:ℝ)) := by
  let x := 1/(D:ℝ)
  have hx : x ≤ 1/2 := h.one_over_D
  have h₀ : 0 ≤ x := by unfold x; positivity
  have hs : (1+x)^2 ≤ 1+3*x := by nlinarith
  have hε := h.tol_nonneg
  have hm := mul_le_mul h.upper hs (sq_nonneg _) (show 0 ≤ 1+2*x by positivity)
  have hk : (0:ℝ) < κ := by linarith [h.k_le,h.D_pos]
  have hc : 2*(1+ε)^z/κ ≤ 2*x := by
    unfold x
    rw [← mul_div_assoc, div_le_div_iff₀ hk h.D_pos]
    have H := mul_le_mul_of_nonneg_right h.upper_two h.D_pos.le
    linarith [h.k_le]
  change (1+ε)^z * (1+x)^2 - (1-ε)^z + 2*(1+ε)^z/κ ≤ 16*x
  have hl : 1-x ≤ (1-ε)^z := h.lower
  change (1+ε)^z * (1+x)^2 ≤ (1+2*x) * (1+3*x) at hm
  nlinarith

end Erdos66.Digit.Scale
end
end
end F159
section F160


/-! Verifying the scalar hypotheses for the finite deviation estimate. -/

section
open Real
noncomputable section

namespace Erdos66.Digit.Scale

variable {c β L P ε W : ℝ} {D z κ : ℕ}

theorem energy (h : Scale c L P ε W D z κ) : c*(64*L) ≤ rate c * L := by
  have H : 64*c ≤ rate c := by unfold rate; linarith [h.positive]
  linarith [mul_le_mul_of_nonneg_right H h.L_pos.le]

theorem energy_nonneg (h : Scale c L P ε W D z κ) : 0 ≤ c*(64*L) :=
  mul_nonneg h.positive.le (mul_nonneg (by norm_num) h.L_pos.le)

theorem total (h : Scale c L P ε W D z κ) :
    (1+ε)^z * ((1+1/(D:ℝ))^2 * (2*(c*(64*L)))) ≤ rate c * L := by
  have hu := h.one_over_D
  have hp : (1+1/(D:ℝ))^2 ≤ 4 := by
    have h₀ : 0 ≤ 1/(D:ℝ) := by positivity
    nlinarith
  have hE := h.energy_nonneg
  refine (mul_le_mul h.upper_two
    (mul_le_mul_of_nonneg_right hp (show 0 ≤ 2*(c*(64*L)) by positivity))
    (by positivity) (by norm_num)).trans ?_
  unfold rate
  linarith [h.L_pos]

theorem second (h : Scale c L P ε W D z κ) :
    3*(rate c * L)*exp (-R D L) ≤ exp (-(R D L/2)) := by
  have hm : 3*(rate c * L) ≤ exp (R D L/2) := by
    linarith [h.multiplication,mul_nonneg h.rate_pos.le h.L_pos.le]
  refine (mul_le_mul_of_nonneg_right hm (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

theorem k_pos (h : Scale c L P ε W D z κ) : (0:ℝ) < κ :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (by exact_mod_cast h.k_ge_two)

theorem small (h : Scale c L P ε W D z κ) :
    (1+ε)^z * (c*(64*L)/κ) ≤ exp (-R D L) := by
  have hm : 2*(c*(64*L)) ≤ exp (R D L/2) := by
    linarith [h.energy,h.multiplication,h.energy_nonneg]
  rw [← mul_div_assoc, div_le_iff₀ h.k_pos]
  refine le_trans ((mul_le_mul_of_nonneg_right h.upper_two h.energy_nonneg).trans hm) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.k_big (exp_pos _).le)
  rw [← exp_add, exp_le_exp]
  linarith [h.R_pos]

theorem degree (h : Scale c L P ε W D z κ) :
    2*(P*√(c*(64*L)/κ)) ≤ exp (-R D L) := by
  have hm : 4*(P^2*(c*(64*L))) ≤ exp (R D L/2)*exp (R D L/2) := by
    have h₁ := mul_le_mul_of_nonneg_right (rate_ge_one h.positive) h.L_pos.le
    have hp : 4*P^2 ≤ exp (R D L/2) := by
      linarith [h.growth,h.multiplication,h.L_pos]
    have he : c*(64*L) ≤ exp (R D L/2) := by
      linarith [h.energy,h.multiplication,h.energy_nonneg]
    rw [← mul_assoc]
    exact mul_le_mul hp he h.energy_nonneg (exp_pos _).le
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [mul_pow, mul_pow, sq_sqrt (div_nonneg h.energy_nonneg (Nat.cast_nonneg _)),
    show (2:ℝ)^2 = 4 by norm_num, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ h.k_pos]
  refine hm.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.k_big (sq_nonneg _))
  rw [sq, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
  linarith [h.R_pos]

theorem weight (h : Scale c L P ε W D z κ) : (((2^16)^z : ℕ):ℝ) ≤ G D := by
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [← pow_mul, G]
  exact pow_le_pow_right₀ (by norm_num) (by have := h.positions; omega)

theorem param_mem (hc : 0 < c) (hβ : 0 < β) (hβ' : β ≤ 1) :
    param c β ∈ Set.Icc (0:ℝ) 1 := by
  have hr := rate_ge_one hc
  unfold param
  exact ⟨div_nonneg hβ.le (by linarith),
    (div_le_one (by linarith : 0 < 2*rate c)).mpr (by linarith)⟩

theorem valid (h : Scale c L P ε W D z κ)
    (hβ : 0 < β) (hβ' : β ≤ 1) (hD : rate c ≤ β*D) :
    (trial c β L ε D z).Valid ε P (c*(64*L)) z κ := by
  have ht := h.tol_nonneg
  have hp := h.L_pos
  refine ⟨h.small_tol, h.k_ge_two, ?_, ?_, h.weight, h.total, ?_, h.small, h.degree, h.second,
    param_mem h.positive hβ hβ', ?_, ?_, ?_, ?_⟩
  · change (0:ℝ) ≤ 1/D
    positivity
  · change (2:ℝ) ≤ 1/D*κ
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ h.D_pos]
    exact h.k_le
  · change z*ε*(1+ε)^z * _ ≤ z*ε*(rate c*L)
    rw [mul_assoc ((z:ℝ)*ε)]
    exact mul_le_mul_of_nonneg_left h.total (by positivity)
  · exact mul_nonneg (by norm_num) (G_pos D).le
  · exact mul_nonneg hβ.le hp.le
  · exact mul_nonneg hβ.le hp.le
  · change exp (2*G D) * (z*ε*(rate c*L)) ≤ β*L
    rw [← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hp.le
    refine (mul_le_mul_of_nonneg_right h.tilt_small h.rate_pos.le).trans ?_
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ h.D_pos]
    exact hD

end Erdos66.Digit.Scale
end
end
end F160
section F161


/-! The exponential rate and the first admissible D depend on the
requested accuracy. The preassigned lower bound on L at each D
depends only on c and D. -/

section
open Real
noncomputable section

namespace Erdos66.Digit.Scale

variable {c β L P ε W : ℝ} {D z κ : ℕ}

theorem loss_le (h : Scale c L P ε W D z κ) (hD : rate c ≤ β*D) :
    (trial c β L ε D z).loss ε P (c*(64*L)) z κ ≤ 20*β*L := by
  have h₁ : rate c * L / D ≤ β*L := by
    rw [div_le_iff₀ h.D_pos]
    linarith [mul_le_mul_of_nonneg_right hD h.L_pos.le]
  have h₂ : L/D ≤ β*L := by
    refine le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg D)) h₁
    exact le_mul_of_one_le_left h.L_pos.le (rate_ge_one h.positive)
  have h₃ : 16*(1/(D:ℝ)) * (c*(64*L)) ≤ β*L := by
    refine le_trans ?_ h₁
    rw [← mul_div_assoc, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg D)
    unfold rate
    linarith [h.L_pos]
  have hr := (mul_le_mul_of_nonneg_right h.relative h.energy_nonneg).trans h₃
  have h₄ := exp_le_one_iff.mpr (show -R D L ≤ 0 by linarith [h.R_pos])
  have h₅ := exp_le_one_iff.mpr (show -(R D L/2) ≤ 0 by linarith [h.R_pos])
  have h₆ := mul_le_mul_of_nonneg_left h₅ (G_pos D).le
  have h₇ : 0 ≤ hits D * G D := mul_nonneg (hits_pos D).le (G_pos D).le
  change (relError ((1-ε)^z) ((1+ε)^z) (1/D) + 2*(1+ε)^z/κ) * (c*(64*L)) +
    4 * (((((t D+1 : ℕ):ℝ) * (hits D * G D) + β*L) + β*L) +
    G D * exp (-(R D L/2))) + (P + 2 * hits D * G D + exp (-R D L)) ≤ _
  linarith only [h.truncation,h.target_size,h.bound,h₂,hr,h₄,h₆,h₇]

theorem exponent_pos (hc : 0 < c) (hβ : 0 < β) : 0 < exponent c β := by
  have hr := zero_lt_one.trans_le (rate_ge_one hc)
  unfold exponent param
  positivity

theorem exponent_le (hc : 0 < c) (hβ : 0 < β) (hβ' : β ≤ 1) : 8*exponent c β ≤ β := by
  have h := mul_le_mul_of_nonneg_right (param_mem hc hβ hβ').2 hβ.le
  unfold exponent
  linarith

theorem light_exponent (hc : 0 < c) (β L : ℝ) :
    (param c β)^2*(rate c*L) - param c β*(β*L) = -4*exponent c β*L := by
  have hr := zero_lt_one.trans_le (rate_ge_one hc)
  unfold exponent param
  field_simp
  ring

theorem heavy_exponent (h : Scale c L P ε W D z κ) (hβ : 0 < β) :
    (1-2*G D)*(β*L/G D) ≤ -(β*L) := by
  have hG := G_pos D
  have h₀ := mul_pos hβ h.L_pos
  have h₁ : 1-2*G D ≤ -G D := by linarith [G_lower D,h.D_pos]
  exact (mul_le_mul_of_nonneg_right h₁ (div_pos h₀ hG).le).trans_eq (by field_simp)

theorem many_exponent (h : Scale c L P ε W D z κ) :
    2048*L ≤ ((t D+1 : ℕ):ℝ)*R D L := by
  rw [R, ← mul_div_assoc, le_div_iff₀ (mul_pos (by norm_num) h.D_pos), t]
  push_cast
  linarith [h.L_pos]

theorem entropy (h : Scale c L P ε W D z κ) {γ : ℝ} (hD : 8192 ≤ γ*D) :
    128*W ≤ γ*L := by
  apply (mul_le_mul_iff_right₀ h.D_pos).mp
  linarith [mul_le_mul_of_nonneg_right hD h.L_pos.le,h.step_high]

theorem risk_arithmetic {B N K A G J X Y : ℝ}
    (h₁ : K*X ≤ B) (h₂ : K*(N*Y) ≤ B) (h₃ : K*A ≤ B)
    (h₄ : K*G ≤ B) (h₅ : J*Y ≤ B) :
    2 * (K * (X + N*(3*Y) + (2*A + G))) + J * (3*Y) ≤ 17*B := by
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem risk_le (h : Scale c L P ε W D z κ) (hβ : 0 < β) (hβ' : β ≤ 1)
    (hD : 8192 ≤ exponent c β*D) :
    (trial c β L ε D z).risk L W ≤ exp (-exponent c β * L) := by
  let γ := exponent c β
  have hγ : 0 < γ := exponent_pos h.positive hβ
  have hβγ : 8*γ ≤ β := exponent_le h.positive hβ hβ'
  have hγL := mul_le_mul_of_nonneg_right hβγ h.L_pos.le
  have hβL := mul_le_mul_of_nonneg_right hβ' h.L_pos.le
  have hE : 128*W ≤ γ*L := h.entropy hD
  have hW : 0 ≤ W := by linarith [h.W_bound,h.R_pos]
  have hm := h.many_exponent
  have hfac : 17*exp (-2*γ*L) ≤ exp (-γ*L) := by
    have ht : 17 ≤ exp (γ*L) :=
      le_trans (by linarith [hD,mul_le_mul_of_nonneg_left h.L_ge_D hγ.le]) (add_one_le_exp _)
    refine (mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring
  refine le_trans ?_ hfac
  unfold Trial.risk ColumnTest.failure
  simp only [trial]
  apply risk_arithmetic
  · rw [← exp_add, exp_le_exp]
    linarith
  · rw [← exp_add, ← exp_add, exp_le_exp]
    linarith
  · rw [light_exponent h.positive, ← exp_add, exp_le_exp]
    linarith
  · rw [← exp_add, exp_le_exp]
    linarith [h.heavy_exponent hβ]
  · rw [← exp_add, exp_le_exp]
    linarith

end Erdos66.Digit.Scale
end
end
end F161
section F162


/-! Simultaneous near-stage concentration at all integer targets.
The cutoff on D may depend on the requested accuracy. The lower
bound on L is fixed as a function of c and D before that choice. -/

section
open Finset Filter Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit
variable {V : Type*} {q D z r κ : ℕ} {N : NearData V q}
    {S : Finset V} {p : V → ℝ} {L P ε W c β η : ℝ}

theorem NearData.Sized.tail (h : N.Sized D L P ε W z r κ) (hs : N.Sampling c S p)
    (hc : 0 < c) (hD : 2 ≤ D) (hL : threshold c D ≤ L) (hP : P^2 ≤ L)
    (hβ : 0 < β) (hβ' : β ≤ 1) (hη : 20*β ≤ η)
    (hr : Scale.rate c ≤ β*D) (he : 8192 ≤ Scale.exponent c β*D) :
    eventMass S.powerset (bernoulliWeight S p)
      (fun C ↦ ∃ n : ℕ, η*L < N.error c C n) ≤ exp (-Scale.exponent c β * L) := by
  have H : Scale c L P ε W D z κ :=
    ⟨hc,hD,hL,hP,h.data.bound,h.positions,h.tol_nonneg,h.tol,h.step_low,h.step_high,h.start⟩
  have ht := H.valid hβ hβ' hr
  refine le_trans (eventMass_mono (bernoulli_law S p hs.prob).nonneg ?_)
    ((h.simultaneous hs hc H.L_pos.le ht).trans (H.risk_le hβ hβ' he))
  rintro C _ ⟨n,hn⟩
  exact ⟨n,((H.loss_le hr).trans (mul_le_mul_of_nonneg_right hη H.L_pos.le)).trans_lt hn⟩

theorem near_tail (V : Type*) (hc : 0 < c) (hη : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ D : ℕ in atTop,
      ∀ {q : ℕ} {N : NearData V q} {S : Finset V} {p : V → ℝ}
        {L P ε W : ℝ} {z r κ : ℕ},
        N.Sized D L P ε W z r κ → N.Sampling c S p →
        threshold c D ≤ L → P^2 ≤ L →
        eventMass S.powerset (bernoulliWeight S p)
          (fun C ↦ ∃ n : ℕ, η*L < N.error c C n) ≤ exp (-γ * L) := by
  let β := min 1 (η/20)
  have hβ : 0 < β := lt_min zero_lt_one (by positivity)
  have hβ' : β ≤ 1 := min_le_left _ _
  have hβη : 20*β ≤ η := by linarith [show β ≤ η/20 from min_le_right _ _]
  have he := Scale.exponent_pos hc hβ
  obtain ⟨a,ha⟩ := exists_nat_gt (Scale.rate c / β)
  obtain ⟨b,hb⟩ := exists_nat_gt (8192 / Scale.exponent c β)
  refine ⟨_,he,?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop a, eventually_ge_atTop b]
    with D hD ha' hb'
  intro q N S p L P ε W z r κ hd hs hl hp
  refine hd.tail hs hc hD hl hp hβ hβ' hβη ?_ ?_
  · rw [mul_comm]
    exact (div_le_iff₀ hβ).mp (ha.le.trans (Nat.cast_le.mpr ha'))
  · rw [mul_comm]
    exact (div_le_iff₀ he).mp (hb.le.trans (Nat.cast_le.mpr hb'))

end Erdos66.Digit
end
end
end F162
section F163


/-! Choose thresholds before the schedule or its table of digits.
The single width delay is sufficient for every sample size and
every accuracy subsequently requested. -/

section
noncomputable section
open Finset Filter Real
open scoped Classical
namespace Erdos66
open Digit Grid

structure Ready (c : ℝ) (d : ℕ) (L : ℝ) : Prop where
  size : 1 ≤ log L
  slow : (d:ℝ) ≤ log (log L)
  minLength : threshold c d ≤ L
  power : (2*log L)^(32*d) ≤ L

theorem eventually_ready (c : ℝ) (d : ℕ) : ∀ᶠ L : ℝ in atTop, Ready c d L := by
  let m := 32*d
  have h := (isLittleO_log_rpow_rpow_atTop (m:ℝ) (s := 1) zero_lt_one).def
    (show (0:ℝ) < ((2:ℝ)^m)⁻¹ by positivity)
  filter_upwards [h,eventually_ge_atTop (1:ℝ),tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop d,
    eventually_ge_atTop (threshold c d)] with L hp hL hl hs ht
  refine ⟨hl,hs,ht,?_⟩
  rw [Real.rpow_natCast, Real.rpow_one, Real.norm_of_nonneg (pow_nonneg (log_nonneg hL) _),
    Real.norm_of_nonneg (zero_le_one.trans hL), ← div_eq_inv_mul, le_div_iff₀' (by positivity)] at hp
  rw [mul_pow]
  exact hp

def Timing (c : ℝ) (B : ℕ → ℕ) : Prop :=
  ∀ d, ∀ L : ℝ, (B d:ℝ) ≤ L → Ready c d L

theorem schedule_exists (hf : FiniteInput) (c : ℝ) :
    ∃ B A, Timing c B ∧ Prepared B A := by
  obtain ⟨U⟩ := supply_exists hf
  choose T hT using fun d ↦ eventually_atTop.mp (eventually_ready c d)
  let B d := max (max 64 (U.threshold d)) (⌈T d⌉₊)
  refine ⟨B, U.build B, ?_, Supply.prepared (fun d ↦
    ⟨(le_max_left _ _).trans (le_max_left _ _),(le_max_right _ _).trans (le_max_left _ _)⟩)⟩
  intro d L hL
  exact hT d L ((Nat.le_ceil _).trans ((Nat.cast_le.mpr (le_max_right _ _)).trans hL))

namespace Grid
variable {B : ℕ → ℕ} {i j : ℕ} {c : ℝ} {A : Library}

theorem log_X (B : ℕ → ℕ) (j : ℕ) : log (X B j) = (bits B j : ℝ)*log 2 :=
  log_power_two _

theorem log_X_ge (B : ℕ → ℕ) (j : ℕ) : ((schedule B j).l:ℝ) ≤ log (X B j) := by
  have v := valid B j
  have hx : 2*(schedule B j).l ≤ bits B j := (Nat.mul_le_mul
    ((by decide : 2 ≤ 8).trans v.big) v.l_le).trans (bits_bounds B j).1
  have h' : 2*((schedule B j).l:ℝ) ≤ bits B j := by exact_mod_cast hx
  rw [log_X]
  linarith [mul_le_mul_of_nonneg_left log_two_lower (Nat.cast_nonneg (α := ℝ) (bits B j))]

theorem log_X_mono (B : ℕ → ℕ) : Monotone (fun j ↦ log (X B j)) :=
  fun i _ hij ↦ log_le_log (Nat.cast_pos.mpr (X_pos B i))
    (Nat.cast_le.mpr ((strict_X B).monotone hij))

theorem ready (ht : Timing c B) (hij : i ≤ j) :
    Ready c (schedule B i).d (log (X B j)) :=
  ht _ _ ((Nat.cast_le.mpr (valid_delay B i).2).trans
    ((log_X_ge B i).trans (log_X_mono B hij)))

theorem limit_cost (hA : Prepared B A) (hij : i ≤ j) {x w : ℕ}
    (hs : (schedule B i).Slot x w) : (A x w).cost ≤ log (log (X B j)) := by
  have hw := (valid B i).l_pos.trans_le (hs.range (valid B i)).1
  have hb : w ≤ bits B i := (hs.range (valid B i)).2.trans
    ((Nat.le_mul_of_pos_left _ (schedule B i).d_pos).trans (bits_bounds B i).1)
  rw [Word.cost, hA.radix, log_power_two, log_X]
  have hlog := log_pos (show (1:ℝ) < 2 by norm_num)
  exact log_le_log (by positivity) (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (hb.trans ((strict_bits B).monotone hij))) hlog.le)

theorem catalog (hA : Prepared B A) {k : ℕ} (hi : i ≤ k) (hj : k ≤ j) :
    (schedule B k).Catalog A (precision (schedule B i).d) (log (log (X B j))) :=
  fun _ _ h ↦ (hA.stage_core h.1).relax (precision_anti (mono_d B hi)) (limit_cost hA hj h.1)

end Grid
end Erdos66
end
end
end F163
section F164


/-! A single set of inequalities covers both pairs (i,i) and (i,i+1).
Columns always use the later radix. -/

section
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos66.Grid

def Q (B : ℕ → ℕ) (j : ℕ) := 2^(schedule B j).m
def K (B : ℕ → ℕ) (i : ℕ) := 2^(schedule B i).h
def L (B : ℕ → ℕ) (j : ℕ) := log (X B j)
def W (B : ℕ → ℕ) (i : ℕ) := ((schedule B i).h:ℝ)*log 2
def P (B : ℕ → ℕ) (i j : ℕ) := (2*log (L B j))^(16*(schedule B i).d)

theorem Q_pos (B : ℕ → ℕ) (j : ℕ) : 0 < Q B j := by unfold Q; positivity
theorem K_pos (B : ℕ → ℕ) (i : ℕ) : 0 < K B i := by unfold K; positivity
theorem W_eq (B : ℕ → ℕ) (i : ℕ) : W B i = log (K B i) := (log_power_two _).symm
theorem log_two_pos : 0 < log 2 := log_pos (by norm_num)

def Neighbors (i j : ℕ) : Prop := i ≤ j ∧ j ≤ i+1

theorem neighbors_refl (i : ℕ) : Neighbors i i := ⟨le_rfl,Nat.le_succ _⟩
theorem neighbors_succ (i : ℕ) : Neighbors i (i+1) := ⟨Nat.le_succ _,le_rfl⟩

namespace Neighbors
variable {i j k : ℕ} (h : Neighbors i j) (B : ℕ → ℕ)
include h

theorem cases : i = j ∨ j = i+1 := by unfold Neighbors at h; omega

theorem align : schedule B i = schedule B j ∨ (schedule B i).Aligned (schedule B j) := by
  rcases h.cases with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr ((valid B i).align B)

theorem h_le : (schedule B j).h ≤ 2*(schedule B i).h :=
  (mono_h B h.2).trans (Valid.next_h B).2

theorem m_le : (schedule B j).m ≤ (schedule B i).m + (schedule B i).h :=
  ((strict_m B).monotone h.2).trans_eq (step B i)

theorem m_bound : (schedule B j).m ≤ 2*(schedule B i).d*(schedule B i).h :=
  (h.m_le B).trans (schedule B i).m_hi

theorem lo : (schedule B j).m + (schedule B i).h ≤ bits B i := by
  have hm := h.m_le B
  have hb := (m_bounds B i).1
  omega

theorem hi : bits B (j+1) ≤ (schedule B j).m + 14*(schedule B i).h := by
  have hm := h.h_le B
  have hb := (m_bounds B j).2.2
  omega

theorem bit_bound : bits B (j+1) ≤ 4 * bits B j := by
  have hp := h.hi B
  have hm := h.m_bound B
  have hu := (strict_bits B).monotone h.1
  have hl := (bits_bounds B i).1
  have hv := Nat.mul_le_mul_right (schedule B i).h (valid B i).big
  rw [Nat.mul_assoc] at hm
  omega

theorem bits_lo : (schedule B i).d * (schedule B i).h ≤ bits B j :=
  (bits_bounds B i).1.trans ((strict_bits B).monotone h.1)

theorem step_low : L B j ≤ 64 * (schedule B i).d * W B i := by
  have hb := ((strict_bits B).monotone h.2).trans (bits_bounds B i).2
  have hc : bits B j ≤ 64*(schedule B i).d*(schedule B i).h :=
    hb.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  rw [L,log_X,W,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) log_two_pos.le

theorem step_high : (schedule B i).d * W B i ≤ 64 * L B j := by
  have hb := (h.bits_lo B).trans (Nat.le_mul_of_pos_left (bits B j) (show 0 < 64 by decide))
  rw [L,log_X,W,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) log_two_pos.le

theorem start (hk : i ≤ k) : K B i ≤ X B k / Q B j := by
  rw [Nat.le_div_iff_mul_le (Q_pos B _),mul_comm,Q,K,← pow_add]
  exact Nat.pow_le_pow_right (by decide) ((h.lo B).trans ((strict_bits B).monotone hk))

theorem dvd (hk : i ≤ k) : Q B j ∣ X B k :=
  pow_dvd_pow _ ((Nat.le_add_right _ _).trans ((h.lo B).trans ((strict_bits B).monotone hk)))

theorem end_le (hk : k ≤ j+1) : X B k / Q B j ≤ 2^(14*(schedule B i).h) := by
  have hx : X B k ≤ Q B j * 2^(14*(schedule B i).h) := by
    rw [Q,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (((strict_bits B).monotone hk).trans (h.hi B))
  exact (Nat.div_le_div_right hx).trans_eq (Nat.mul_div_cancel_left _ (Q_pos B _))

theorem columns :
    log (((X B (i+1)/Q B j:ℕ):ℝ) + (X B (j+1)/Q B j:ℕ) + 2) ≤ 64 * W B i := by
  have h₁ := h.end_le B (Nat.add_le_add_right h.1 1)
  have h₂ := h.end_le B le_rfl
  have ha : 1 ≤ 2^(14*(schedule B i).h) := Nat.one_le_two_pow
  have hb : X B (i+1)/Q B j + X B (j+1)/Q B j + 2 ≤ 2^(14*(schedule B i).h+2) := by
    rw [pow_add]
    omega
  have hc : 14*(schedule B i).h+2 ≤ 64*(schedule B i).h := by
    have := (valid B i).h_pos
    omega
  refine (log_le_log (by positivity) (y := (↑(2^(14*(schedule B i).h+2):ℕ):ℝ))
    (by exact_mod_cast hb)).trans ?_
  rw [log_power_two,W,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) log_two_pos.le

theorem length :
    log (2*((Q B j:ℝ)*(X B (i+1)/Q B j:ℕ) + (Q B j:ℝ)*(X B (j+1)/Q B j:ℕ) + Q B j + 2)) ≤
      64 * L B j := by
  have h₁ := Nat.mul_div_cancel' (h.dvd B (show i ≤ i+1 by omega))
  have h₂ := Nat.mul_div_cancel' (h.dvd B (h.1.trans (show j ≤ j+1 by omega)))
  have hb : Q B j ≤ X B (j+1) := Nat.le_of_dvd (X_pos B _) (h.dvd B (h.1.trans (show j ≤ j+1 by omega)))
  have hu := (strict_X B).monotone (Nat.add_le_add_right h.1 1)
  have ht := X_pos B (j+1)
  have hc : 2*(Q B j*(X B (i+1)/Q B j) + Q B j*(X B (j+1)/Q B j) + Q B j + 2) ≤
      2^(bits B (j+1)+4) := by
    rw [pow_add,mul_comm (2^bits B (j+1))]
    change _ ≤ 16*X B (j+1)
    rw [h₁,h₂]
    omega
  have he : bits B (j+1)+4 ≤ 64*bits B j := by
    have hp := h.bit_bound B
    have hq := h.bits_lo B
    have := Nat.mul_pos (schedule B i).d_pos (valid B i).h_pos
    omega
  refine (log_le_log (mul_pos (by norm_num : (0 : ℝ) < 2)
    (add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) (Nat.cast_nonneg _))
      (by norm_num))) (y := (↑(2^(bits B (j+1)+4):ℕ):ℝ))
    (by exact_mod_cast hc)).trans ?_
  rw [log_power_two,L,log_X,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) log_two_pos.le

end Neighbors
end Erdos66.Grid
end
end
end F164
section F165


/-! The constants passed to the concentration theorem. The exponent
in the record count charges the two released regions separately. -/

section
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos66.Grid
open Digit

theorem precision_mul (d : ℕ) : precision d * d ≤ 1 := by
  refine (mul_le_mul_of_nonneg_right (precision_le d) (Nat.cast_nonneg _)).trans ?_
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos _),mul_one]
  refine le_trans ?_ (add_one_le_exp _)
  rw [Scale.tol_eq]
  nlinarith [Scale.G_lower d,Nat.cast_nonneg (α := ℝ) d,sq_nonneg (Scale.G d-1)]

namespace Neighbors
variable {i j k : ℕ} (h : Neighbors i j) (B : ℕ → ℕ)
include h

theorem count (hk : k*(schedule B i).l ≤ (schedule B j).m) : k ≤ 4*(schedule B i).d := by
  apply Nat.le_of_mul_le_mul_right _ (valid B i).l_pos
  exact hk.trans ((h.m_bound B).trans
    ((Nat.mul_le_mul_left _ (valid B i).h_le).trans_eq (by ring)))

theorem tol : precision (schedule B i).d * (schedule B j).m ≤ 2*((schedule B i).h:ℝ) := by
  have hm : ((schedule B j).m:ℝ) ≤ 2*(schedule B i).d*(schedule B i).h := by
    exact_mod_cast h.m_bound B
  refine (mul_le_mul_of_nonneg_left hm (precision_pos _).le).trans ?_
  linarith [mul_le_mul_of_nonneg_right (precision_mul (schedule B i).d)
    (Nat.cast_nonneg (α := ℝ) (schedule B i).h)]

theorem released : (schedule B i).freeBits (schedule B j).m ≤ 2*(schedule B i).h := by
  rw [freeBits_top _ ((strict_m B).monotone h.1)]
  have := h.m_le B
  omega

theorem records {r : ℕ} (hk : k*(schedule B i).l ≤ (schedule B j).m)
    (hl : log r ≤ ((k:ℝ) + 2*precision (schedule B i).d*(schedule B j).m +
      ((schedule B i).freeBits (0+(schedule B j).m) - ((schedule B i).freeBits 0:ℝ)) +
      ((schedule B j).freeBits (0+(schedule B j).m) - ((schedule B j).freeBits 0:ℝ)))*log 2) :
    log r ≤ 64*W B i := by
  rw [zero_add,freeBits_m] at hl
  have h₁ : (k:ℝ) ≤ 4*(schedule B i).h :=
    by exact_mod_cast ((h.count B hk).trans (Nat.mul_le_mul_left 4 (valid B i).d_le))
  have h₂ : ((schedule B i).freeBits (schedule B j).m:ℝ) ≤ 2*(schedule B i).h :=
    by exact_mod_cast h.released B
  have h₃ : ((schedule B j).h:ℝ) ≤ 2*(schedule B i).h := by exact_mod_cast h.h_le B
  rw [W,← mul_assoc]
  refine hl.trans (mul_le_mul_of_nonneg_right ?_ log_two_pos.le)
  linarith [h.tol B,
    Nat.cast_nonneg (α := ℝ) ((schedule B i).freeBits 0),
    Nat.cast_nonneg (α := ℝ) ((schedule B j).freeBits 0),
    Nat.cast_nonneg (α := ℝ) (schedule B i).h]

variable {B} {c : ℝ} {A : Library}

theorem P_sq (ht : Timing c B) : (P B i j)^2 ≤ L B j := by
  rw [P,← pow_mul,show 16*(schedule B i).d*2 = 32*(schedule B i).d by omega]
  exact (ready ht h.1).power

theorem match_pair (ht : Timing c B) (hA : Prepared B A) :
    ∃ z r : ℕ, z ≤ 16*(schedule B i).d ∧ log r ≤ 64*W B i ∧
      ((schedule B i).full A 0 (schedule B j).m).Matched ((schedule B j).lower A)
        (Q B j) (precision (schedule B i).d) (P B i j) z r := by
  have hc := (ready ht h.1).size
  obtain ⟨k,z,r,_,hk,hz,hl,hm⟩ := summary (precision_pos _).le
    ((precision_lt _).le.trans (by norm_num)) hc (valid B i) (valid B j) hA.radix
    (catalog hA le_rfl h.1) (catalog hA h.1 le_rfl) (h.align B)
  have hk' : k ≤ 16*(schedule B i).d := (h.count B hk).trans (by omega)
  exact ⟨z,r,hz.trans hk',h.records B hk hl,hm.mono
    (pow_le_pow_right₀ (by linarith) hk')⟩

theorem scales (hc : 0 < c) (ht : Timing c B) :
    Scale c (L B j) (P B i j) (precision (schedule B i).d) (W B i) (schedule B i).d 0 (K B i) :=
  ⟨hc,(by decide : 2 ≤ 8).trans (valid B i).big,(ready ht h.1).minLength,
    h.P_sq ht,one_le_pow₀ (show 1 ≤ 2*log (L B j) by
      unfold L; linarith [(ready ht h.1).size]),
    Nat.zero_le _,(precision_pos _).le,precision_le _,h.step_low B,h.step_high B,(W_eq B i).le⟩

end Neighbors
end Erdos66.Grid
end
end
end F165
section F166


/-! The probabilities are the unmodified analytic rates, including
at the first finite stage and on the unused labels. -/

section
noncomputable section
open Finset Filter Real
open scoped Classical
namespace Erdos66.Experiment
open Grid Digit

variable {B : ℕ → ℕ} {c : ℝ} {A : Library}

theorem radix (hA : Prepared B A) (j : ℕ) : (word B A j).q = Q B j :=
  lower_radix (valid B j) hA.radix

theorem scale_lo (ht : Timing c B) (hA : Prepared B A) (j : ℕ) :
    1 ≤ (word B A j).tile.scale := by
  obtain ⟨_,_,_,_,F,G,hf,hg,_,hG,h,_⟩ := (neighbors_refl j).match_pair ht hA
  rw [word,hG]
  exact h.right

theorem energy (hc : 0 < c) (B : ℕ → ℕ) (j : ℕ) :
    c * log ((X B (j+1):ℝ)+2) ≤ c*(64*L B j) := by
  have h := (neighbors_refl j).length B
  have hu := Nat.mul_div_cancel' ((neighbors_refl j).dvd B (show j ≤ j+1 by omega))
  have hu' : (Q B j:ℝ)*(X B (j+1)/Q B j:ℕ) = (X B (j+1):ℝ) := by exact_mod_cast hu
  rw [hu'] at h
  exact mul_le_mul_of_nonneg_left ((log_le_log (by positivity)
    (by linarith [Nat.cast_nonneg (α := ℝ) (Q B j), Nat.cast_nonneg (α := ℝ) (X B (j+1))])).trans h) hc.le

theorem prob (hc : 0 < c) (ht : Timing c B) (hA : Prepared B A) (N : ℕ) :
    ∀ v ∈ S B N, p c B A v ∈ Set.Icc (0:ℝ) 1 := by
  rintro ⟨j,n⟩ hv
  obtain ⟨_,hn,hn'⟩ := (mem_S B).mp hv
  have hs := scale_lo ht hA j
  have h := (neighbors_refl j).scales hc ht
  have hq : K B j ≤ n / (word B A j).q := by
    rw [radix hA]
    exact ((neighbors_refl j).start B le_rfl).trans (Nat.div_le_div_right hn)
  have he := sample_le hc hs (K_pos B j) hq (Nat.mod_lt n (word B A j).pos) (dvd_refl _)
    ((Nat.mod_add_div _ _).trans_le hn'.le) (energy hc B j)
  rw [Nat.mod_add_div] at he
  refine ⟨sample_nonneg _ _ (Tile.density_pos hs).le _, he.trans ?_⟩
  refine (div_le_one (zero_lt_one.trans_le hs)).mpr (le_trans ?_ hs)
  have he' := h.small
  rw [pow_zero,one_mul] at he'
  exact Real.sqrt_le_one.mpr (he'.trans (exp_le_one_iff.mpr (neg_nonpos.mpr h.R_pos.le)))

end Erdos66.Experiment
end
end
end F166
section F167


/-! Moving a column cut upwards leaves each key and every probability
unchanged. In particular a carry inside this additional free digit
does not replace any original label. -/

section
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos66.Word
open Digit

variable (U : Word)

theorem encode_extend (w n : ℕ) : (U.join (free w)).encode n = U.encode n := by
  rw [encode,join_code,free_code,join_q,free_q,← Nat.div_div_eq_div_mul,
    add_assoc, mul_assoc,← mul_add, Nat.mod_add_div]
  rfl

theorem mem_extend (w n : ℕ) :
    n%(U.join (free w)).q ∈ (U.join (free w)).D ↔ n%U.q ∈ U.D := by
  rw [join_mem,join_q,free_q,free_D,mem_range,Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),
    Nat.mod_mul_right_div_self,and_iff_left (Nat.mod_lt _ (by positivity : 0 < 2^w))]

theorem density_extend (w : ℕ) : (U.join (free w)).tile.density = U.tile.density := by
  change (U.tile.join (free w).tile).density = _
  rw [Tile.density_join]
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (free w).pos
  rw [free_q] at hp
  change U.tile.density * ((#(free w).D:ℝ)/(free w).q) = _
  rw [free_D,card_range,free_q,div_self hp.ne',mul_one]

structure Represents (U V : Word) : Prop where
  dvd : U.q ∣ V.q
  density : V.tile.density = U.tile.density
  support : ∀ n, n%V.q ∈ V.D ↔ n%U.q ∈ U.D
  label : ∀ n, V.encode n = U.encode n

theorem represents (w : ℕ) : U.Represents (U.join (free w)) :=
  ⟨dvd_mul_right _ _,U.density_extend w,U.mem_extend w,U.encode_extend w⟩

namespace Represents
variable {U V : Word} (h : U.Represents V)
include h

theorem sampling (c : ℝ) (a x : ℕ) (hx : x < V.q) :
    sample c U.q U.tile.density (V.code x + V.q*a) =
      sample c U.q V.tile.density (x+V.q*a) := by
  have hkey : V.code x + V.q*a = V.encode (x+V.q*a) := by
    have h₁ := V.code_mod (x+V.q*a)
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx] at h₁
    rw [encode,h₁,Nat.add_mul_div_left _ _ V.pos,Nat.div_eq_of_lt hx,Nat.zero_add]
  rw [hkey,h.label,h.density,sample,sample,rate,rate,rounded,rounded,encode_div]

end Represents

end Erdos66.Word

namespace Erdos66.Experiment
open Grid

theorem represents {B : ℕ → ℕ} (A : Library) {i j : ℕ} (hij : i ≤ j) :
    (word B A i).Represents ((schedule B i).full A 0 (schedule B j).m) := by
  obtain ⟨w,h⟩ := Nat.exists_eq_add_of_le ((strict_m B).monotone hij)
  rw [h, lower_extend _ A (valid B i)]
  exact Word.represents _ w

end Erdos66.Experiment
end
end
end F167
section F168


/-! Identification of the column tests with the original ordered sums. -/

section
noncomputable section
open Finset Filter Real
open scoped Classical
namespace Erdos66.Experiment
open Grid Digit

variable {B : ℕ → ℕ} {A : Library} {c : ℝ} {q i j k N : ℕ} {F G : Tile q}

def key (i a : ℕ) (u : Fin q) : V := (i,u.val+q*a)

theorem key_inj (i a : ℕ) : Function.Injective (key (q := q) i a) := by
  intro u v h
  exact Fin.ext (Nat.add_right_cancel (congrArg Prod.snd h))

theorem key_col (i a : ℕ) (u : Fin q) : (key i a u).2 / q = a := by
  rw [key]
  dsimp only
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt u.isLt),Nat.div_eq_of_lt u.isLt,zero_add]

def maps (q i j : ℕ) : ColumnMaps (Fin q) (Fin q) V where
  left := key i
  right := key j
  col := fun v ↦ v.2/q
  left_inj := key_inj _
  right_inj := key_inj _
  left_col := key_col _
  right_col := key_col _

def pair (B : ℕ → ℕ) (A : Library) (i j : ℕ) (F G : Tile q) : NearData V q where
  A := F
  B := G
  map := maps q i j
  d := (word B A i).q
  e := (word B A j).q
  a := X B i/q
  b := X B (i+1)/q
  i := X B j/q
  j := X B (j+1)/q

def Fits (U : Word) (F : Tile q) : Prop := ∃ h : F.Periodic, U.Represents ⟨q,F,h⟩

theorem mem_column (hk : k < N+2) (hx : q ∣ X B k) (hy : q ∣ X B (k+1))
    (a : ℕ) (ha : a ∈ Ico (X B k/q) (X B (k+1)/q)) (u : Fin q) :
    key k a u ∈ S B N := by
  obtain ⟨ha,ha'⟩ := mem_Ico.mp ha
  have hl := Nat.mul_le_mul_left q ha
  have hr := Nat.mul_le_mul_left q ha'
  rw [Nat.mul_div_cancel' hx] at hl
  rw [Nat.mul_div_cancel' hy] at hr
  exact (mem_S B).mpr ⟨hk,hl.trans (in_column u.isLt _).1,(in_column u.isLt _).2.trans_le hr⟩

theorem Fits.encode (h : Fits (word B A i) F) (c : ℝ) (a x : ℕ) (hx : x ∈ F.D) :
    p c B A (key i a (F.τ x)) = sample c (word B A i).q F.density (x+q*a) := by
  obtain ⟨hf,h⟩ := h
  exact h.sampling c a x (F.lt x hx)

theorem Fits.upper (h : Fits (word B A i) F) (c : ℝ) (a : ℕ) (u : Fin q) :
    ∃ x < q, p c B A (key i a u) ≤ sample c (word B A i).q F.density (x+q*a) := by
  obtain ⟨hf,h⟩ := h
  refine ⟨u.val,u.isLt,?_⟩
  change sample _ _ _ _ ≤ sample _ _ (Word.mk q F hf).tile.density _
  rw [h.density]
  exact le_rfl

theorem sampling (hc : 0 < c) (ht : Timing c B) (hA : Prepared B A)
    (hn : j < N) (h : Neighbors i j)
    {F G : Tile (Q B j)} (hf : Fits (word B A i) F) (hg : Fits (word B A j) G) :
    (pair B A i j F G).Sampling c (S B N) (p c B A) := by
  have hi : i < N+2 := by have := h.1; omega
  exact ⟨prob hc ht hA N,hf.choose_spec.dvd,hg.choose_spec.dvd,
    mem_column hi (h.dvd B le_rfl) (h.dvd B (show i ≤ i+1 by omega)),
    mem_column (by omega : j < N+2) (h.dvd B h.1) (h.dvd B (h.1.trans (show j ≤ j+1 by omega))),
    ⟨fun a _ ↦ hf.encode c a,fun a _ ↦ hg.encode c a⟩,
    fun a _ ↦ hf.upper c a,fun a _ ↦ hg.upper c a⟩

theorem Fits.cut_eq (h : Fits (word B A k) F) (C : Finset V) :
    cut (fun x ↦ if x%q ∈ F.D then ColumnMaps.selected C (key k (x/q) (F.τ (x%q))) else 0)
      (X B k) (X B (k+1)) = cut (memWeight (selected B A C)) (X B k) (X B (k+1)) := by
  obtain ⟨hf,h⟩ := h
  funext x
  unfold cut
  split <;> rename_i hx
  · rw [memWeight, selected_iff B A hx.1 hx.2]
    have hd : x%q ∈ F.D ↔ x % (word B A k).q ∈ (word B A k).D := h.support x
    have he : key k (x/q) (F.τ (x%q)) = (k,(word B A k).encode x) := by
      rw [hf,← h.label]
      rfl
    simp only [he,hd,ColumnMaps.selected]
    split_ifs <;> tauto
  · rfl

def discrepancy (c : ℝ) (B : ℕ → ℕ) (A : Library) (i j : ℕ) (C : Finset V) (n : ℕ) :=
  let f := memWeight (selected B A C)
  let g := weight c
  |conv (cut f (X B i) (X B (i+1))) (cut f (X B j) (X B (j+1))) n -
   conv (cut g (X B i) (X B (i+1))) (cut g (X B j) (X B (j+1))) n|

theorem error_eq (c : ℝ) (h : Neighbors i j)
    {F G : Tile (Q B j)} (hf : Fits (word B A i) F) (hg : Fits (word B A j) G) :
    (pair B A i j F G).error c = discrepancy c B A i j := by
  funext C n
  simp only [NearData.error,NearData.left,NearData.right,pair,maps,
    Nat.mul_div_cancel' (h.dvd B le_rfl), Nat.mul_div_cancel' (h.dvd B (show i ≤ i+1 by omega)),
    Nat.mul_div_cancel' (h.dvd B h.1), Nat.mul_div_cancel' (h.dvd B (h.1.trans (show j ≤ j+1 by omega))),
    discrepancy]
  exact congrArg₂ (fun u v ↦ |conv u v n -
    conv (cut (weight c) (X B i) (X B (i+1))) (cut (weight c) (X B j) (X B (j+1))) n|)
    (hf.cut_eq C) (hg.cut_eq C)

end Erdos66.Experiment
end
end
end F168
section F169


/-! Uniform concentration on the actual set, for both transition types. -/

section
noncomputable section
open Finset Filter Real
open scoped Classical
namespace Erdos66.Experiment
open Grid Digit

variable {B : ℕ → ℕ} {A : Library} {c η : ℝ} {i j N : ℕ}

private theorem tile_inj {q : ℕ} {F G : Tile q} {hf : F.Periodic} {hg : G.Periodic}
    (h : Word.mk q F hf = Word.mk q G hg) : F = G := by cases h; rfl

theorem data (hc : 0 < c) (ht : Timing c B) (hA : Prepared B A)
    (hn : j < N) (h : Neighbors i j) :
    ∃ (T : NearData V (Q B j)) (z r : ℕ),
      T.Sized (schedule B i).d (L B j) (P B i j) (precision (schedule B i).d) (W B i) z r (K B i) ∧
      T.Sampling c (S B N) (p c B A) ∧ T.error c = discrepancy c B A i j := by
  obtain ⟨z,r,hz,hr,F,G,hf,hg,hF,hG,hd,he⟩ := h.match_pair ht hA
  have h₁ : Fits (word B A i) F :=
    ⟨hf,hF ▸ represents (B := B) A h.1⟩
  have h₂ : Fits (word B A j) G :=
    ⟨hg,hG ▸ represents (B := B) A (le_refl j)⟩
  refine ⟨pair B A i j F G,z,r,?_,sampling hc ht hA hn h h₁ h₂,error_eq c h h₁ h₂⟩
  refine ⟨hd,?_,hz,(precision_pos _).le,precision_le _,h.step_low B,h.step_high B,
    (W_eq B _).le,h.start B le_rfl,h.start B h.1,h.columns B,hr,h.length B⟩
  rcases h.cases with rfl | rfl
  · have hh : F = G := tile_inj (hF.symm.trans hG)
    subst G
    exact Or.inl ⟨rfl,rfl,rfl,rfl,rfl,he⟩
  · exact Or.inr le_rfl

def nearEvent (c η : ℝ) (B : ℕ → ℕ) (A : Library) (i j : ℕ) (C : Finset V) :=
  ∃ n : ℕ, η*L B j < discrepancy c B A i j C n

theorem near (hc : 0 < c) (ht : Timing c B) (hA : Prepared B A) (hη : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ i : ℕ in atTop, ∀ j, Neighbors i j → ∀ N > j,
      eventMass (S B N).powerset (bernoulliWeight (S B N) (p c B A)) (nearEvent c η B A i j)
        ≤ exp (-γ * L B j) := by
  obtain ⟨γ,hγ,hγ'⟩ := near_tail V hc hη
  refine ⟨γ,hγ,?_⟩
  filter_upwards [(grow_d B).eventually hγ'] with i hi
  intro j h N hN
  obtain ⟨T,z,r,hs,hp,he⟩ := data hc ht hA hN h
  have hd := hi hs hp (ready ht h.1).minLength (h.P_sq ht)
  rw [he] at hd
  exact hd

end Erdos66.Experiment
end
end
end F169
section F170


/-! The probabilities of failure form a summable tail. The estimates
must hold for every horizon N, on exactly the same sample space. -/

section
noncomputable section
open Finset Filter Real
open scoped Classical Topology
namespace Erdos66.Experiment
open Grid

variable {B : ℕ → ℕ} {A : Library} {c η γ : ℝ} {i j N : ℕ}

def farEvent (η : ℝ) (B : ℕ → ℕ) (A : Library) (j : ℕ) (C : Finset V) : Prop :=
  ¬∀ n : ℕ, conv (cut (memWeight (selected B A C)) 0 (X B j))
    (cut (memWeight (selected B A C)) (X B (j+1)) (X B (j+2))) n ≤ η * log (X B (j+1))

def Far (c : ℝ) (B : ℕ → ℕ) (A : Library) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ j : ℕ in atTop, ∀ N > j,
    eventMass (S B N).powerset (bernoulliWeight (S B N) (p c B A)) (farEvent η B A j) ≤
      1/(X B (j+1):ℝ)^2

theorem bits_eventually (B : ℕ → ℕ) (m : ℕ) :
    ∀ᶠ i : ℕ in atTop, m*(i+4) ≤ bits B (i+1) := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp ((grow_h B).eventually_ge_atTop (2*m))
  have hb (t : ℕ) : 2*m*t ≤ bits B (J+t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc,bits_step]
      exact Nat.add_le_add ih (hJ _ (by omega))
  filter_upwards [eventually_ge_atTop (2*J+4)] with i hi
  calc
    _ ≤ m*(2*(i+1-J)) := Nat.mul_le_mul_left m (by omega)
    _ = 2*m*(i+1-J) := by ring
    _ ≤ _ := by simpa only [Nat.add_sub_of_le (by omega : J ≤ i+1)] using hb (i+1-J)

theorem exponential (B : ℕ → ℕ) (hγ : 0 < γ) :
    ∀ᶠ i : ℕ in atTop, exp (-γ*L B (i+1)) ≤ (1/16:ℝ)*(1/2)^i := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/γ)
  have hm' : 1 ≤ γ*m := ((div_lt_iff₀' hγ).mp hm).le
  filter_upwards [bits_eventually B m] with i hi
  have hx : ((i+4:ℕ):ℝ) ≤ γ * bits B (i+1) := by
    have hb : (m:ℝ)*(↑(i+4:ℕ):ℝ) ≤ bits B (i+1) := by exact_mod_cast hi
    exact (le_mul_of_one_le_left (Nat.cast_nonneg _) hm').trans
      ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hb hγ.le))
  calc
    _ ≤ exp (-(((i+4:ℕ):ℝ)*log 2)) := by
      rw [L,log_X,neg_mul,← mul_assoc,exp_le_exp,neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_right hx log_two_pos.le
    _ = _ := by
      rw [exp_neg,exp_nat_mul,exp_log (by norm_num),pow_add]
      norm_num [mul_inv,inv_pow,mul_comm,div_pow,one_div]

theorem inverse_sq (B : ℕ → ℕ) :
    ∀ᶠ i : ℕ in atTop, 1/(X B (i+1):ℝ)^2 ≤ (1/16:ℝ)*(1/2)^i := by
  filter_upwards [exponential B (show (0:ℝ) < 2 by norm_num)] with i hi
  rw [neg_mul,exp_neg,two_mul,exp_add,← sq,L,exp_log (Nat.cast_pos.mpr (X_pos B _))] at hi
  rwa [one_div]

theorem union (C : Finset V) (h : ¬StageGood c (X B) (selected B A C) j η) :
    (nearEvent c η B A (j+1) (j+1) C ∨ nearEvent c η B A j (j+1) C) ∨ farEvent η B A j C := by
  by_contra! he
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := he
  apply h
  intro n
  exact ⟨le_of_not_gt (fun hn ↦ h₁ ⟨n,hn⟩),le_of_not_gt (fun hn ↦ h₂ ⟨n,hn⟩),
    not_not.mp h₃ n⟩

end Erdos66.Experiment
end
end
end F170
section F171


/-! From the common finite experiments to one set of positive integers.
The union covers every ordered target at once, prior to compactness. -/

section
noncomputable section
open Finset Filter Real
open scoped Classical Topology
namespace Erdos66.Experiment
open Grid

variable {B : ℕ → ℕ} {A : Library} {c η : ℝ}

theorem all_errors (hc : 0 < c) (ht : Timing c B) (hA : Prepared B A) (hf : Far c B A)
    (he : 0 < η) :
    ∀ᶠ j : ℕ in atTop, ∀ N > j,
      eventMass (S B (N+1)).powerset (bernoulliWeight (S B (N+1)) (p c B A))
        (fun C ↦ ¬StageGood c (X B) (selected B A C) j η) ≤ (1/4:ℝ)*(1/2)^j := by
  obtain ⟨γ,hγ,htail⟩ := near hc ht hA he
  obtain ⟨J,hJ⟩ := eventually_atTop.mp htail
  filter_upwards [eventually_ge_atTop J,exponential B hγ,inverse_sq B,hf η he]
    with j hj hγ' hu hfar
  intro N hN
  have h₁ := (hJ (j+1) (by omega) _ (neighbors_refl _) (N+1) (by omega)).trans hγ'
  have h₂ := (hJ j hj _ (neighbors_succ _) (N+1) (by omega)).trans hγ'
  have h₃ := (hfar (N+1) (by omega)).trans hu
  have hw := (bernoulli_law _ _ (prob hc ht hA (N+1))).nonneg
  refine (eventMass_mono hw (fun C _ h ↦ union C h)).trans ((eventMass_or hw _ _).trans ?_)
  refine (add_le_add ((eventMass_or hw _ _).trans (add_le_add h₁ h₂)) h₃).trans ?_
  linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) j]

theorem limit (hc : 0 < c) (ht : Timing c B) (hA : Prepared B A) (hf : Far c B A) :
    ∃ M : Set ℕ, (∀ a ∈ M, 0 < a) ∧
      Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
        (fun u ↦ u.1 ∈ M ∧ u.2 ∈ M)).card : ℝ) / log n) atTop (𝓝 c) := by
  refine ordered_limit_of_finite_experiments (Ω := fun _ ↦ Finset V)
    (s := fun N ↦ (S B (N+1)).powerset) (w := fun N ↦ bernoulliWeight (S B (N+1)) (p c B A))
    (A := fun _ ↦ selected B A) hc (strict_X B) (gap_X B)
    (fun N ↦ (bernoulli_law _ _ (prob hc ht hA (N+1))).nonneg)
    (fun _ ↦ bernoulli_total _ _) ?_ (fun _ ↦ all_errors hc ht hA hf)
  rintro _ C _ x ⟨j,hj,_⟩
  exact (X_pos B j).trans_le hj

end Erdos66.Experiment
end
end
end F171
section F172


/-! The finite digit and a simultaneous assignment to the whole schedule. -/

section
noncomputable section
open Finset Filter Real
open scoped Classical Topology
namespace Erdos66

/-- The digit works for every sufficiently large integer modulus, with
one choice of threshold before the prescribed family of tests. -/
theorem finite_digit : Digit.FiniteInput := Digit.wordInput.finiteInput

/-- The construction has no input involving an accuracy, horizon, or target. -/
theorem grids (c : ℝ) : ∃ B A, Timing c B ∧ Prepared B A :=
  schedule_exists finite_digit c

end Erdos66
end
end
end F172
section F173


/-! Exact comparison with the strictly increasing convention and a
check that every positive limit requires an infinite set. -/

section
open Filter Finset
open scoped Classical Topology
namespace Erdos66

theorem split_ordered (A : Set ℕ) (n : ℕ) :
    ((antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card =
      ((antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2)).card +
      ((antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2)).card := by
  let S := (antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)
  let U := (antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2)
  let T := (antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2)
  let V := (antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.2 < p.1)
  have hv : V.card = T.card := by
    apply card_equiv (Equiv.prodComm ℕ ℕ)
    rintro ⟨a, b⟩
    simp [V,T,add_comm,and_left_comm]
  have hu : U ∪ V = S := by
    ext p
    simp only [U,V,S,mem_union,mem_filter]
    grind
  have hd : Disjoint U V := disjoint_left.mpr fun _ h h' ↦
    (mem_filter.mp h').2.2.2.not_ge (mem_filter.mp h).2.2.2
  change S.card = U.card + T.card
  rw [← hu,card_union_of_disjoint hd,hv]

theorem strict_of_ordered {A : Set ℕ} {c : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
      (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) / Real.log n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
      (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2)).card : ℝ) / Real.log n)
      atTop (𝓝 (c / 2)) := by
  have h' := h.sub (unordered_of_ordered h)
  rw [show c-c/2=c/2 by ring] at h'
  apply h'.congr'
  filter_upwards with n
  rw [split_ordered,Nat.cast_add,add_div]
  ring

theorem infinite_of_ordered {A : Set ℕ} {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
      (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) / Real.log n) atTop (𝓝 c)) :
    A.Infinite := by
  intro hf
  obtain ⟨b,hb⟩ := hf.bddAbove
  obtain ⟨n,hn,hn'⟩ := ((eventually_gt_atTop (b+b)).and (h.eventually (lt_mem_nhds hc))).exists
  have he : ((antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr (fun p hp ↦ ?_)
    obtain ⟨hp,h₁,h₂⟩ := mem_filter.mp hp
    exact hn.not_ge ((mem_antidiagonal.mp hp).symm.trans_le (Nat.add_le_add (hb h₁) (hb h₂)))
  simp [he] at hn'

end Erdos66
end
end F173
section F174


/-! Turn the four counts in a dyadic rectangle into weighted estimates.
The diagonal of a graph is absent because the stages are distinct. -/

section

open Finset Real
open scoped Classical

noncomputable section

namespace Erdos66.Remote

variable {α β V I J : Type*}

/-- A variable belongs to one dyadic interval because its top is recorded in full. -/
structure Bands (all : Finset α) (K : Finset I) (A : I → Finset α) : Prop where
  cover : all = K.biUnion A
  disjoint : Set.PairwiseDisjoint (K : Set I) A

theorem Bands.sub {all : Finset α} {K : Finset I} {A : I → Finset α}
    (h : Bands all K A) {i : I} (hi : i ∈ K) : A i ⊆ all := by
  rw [h.cover]
  exact fun _ ha ↦ mem_biUnion.mpr ⟨i, hi, ha⟩

theorem Bands.locate {all : Finset α} {K : Finset I} {A : I → Finset α}
    (h : Bands all K A) {a : α} (ha : a ∈ all) : ∃ i ∈ K, a ∈ A i := by
  rw [h.cover] at ha
  exact mem_biUnion.mp ha

theorem Bands.sum_eq {all : Finset α} {K : Finset I} {A : I → Finset α}
    (h : Bands all K A) (f : α → ℝ) :
    (∑ a ∈ all, f a) = ∑ i ∈ K, ∑ a ∈ A i, f a := by
  rw [h.cover, sum_biUnion h.disjoint]

/-- Multiplicity table on one pair of dyadic intervals. R = W₀/W. -/
structure Rectangle (A : Finset α) (D : Finset β) (m : α → β → ℕ)
    (U V R T B P : ℝ) : Prop where
  total : (∑ a ∈ A, ∑ b ∈ D, (m a b : ℝ)) ≤ B * √(U*V*R)
  row : ∀ a ∈ A, (∑ b ∈ D, (m a b : ℝ)) ≤ B * √(V*R)
  col : ∀ b ∈ D, (∑ a ∈ A, (m a b : ℝ)) ≤ P * (1 + √U/T)
  entry : ∀ a ∈ A, ∀ b ∈ D, (m a b : ℝ) ≤ P

namespace Rectangle

variable {A : Finset α} {D : Finset β} {m : α → β → ℕ}
    {U Z R T B P s : ℝ} {p : α → ℝ} {q : β → ℝ}

theorem weighted_total (h : Rectangle A D m U Z R T B P)
    (hu : 0 < U) (hz : 0 < Z) (hs : 0 ≤ s)
    (hp : ∀ a ∈ A, p a ∈ Set.Icc 0 (s / √U))
    (hq : ∀ b ∈ D, q b ∈ Set.Icc 0 (s / √Z)) :
    (∑ a ∈ A, ∑ b ∈ D, p a * q b * m a b) ≤ B*s^2*√R := by
  calc
    _ ≤ ∑ a ∈ A, ∑ b ∈ D, s/√U * (s/√Z) * m a b := by
      refine sum_le_sum fun a ha ↦ sum_le_sum fun b hb ↦ ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hp a ha).2 (hq b hb).2
        (hq b hb).1 (by positivity)) (Nat.cast_nonneg _)
    _ = s/√U * (s/√Z) * (∑ a ∈ A, ∑ b ∈ D, (m a b : ℝ)) := by simp only [mul_sum]
    _ ≤ s/√U * (s/√Z) * (B * √(U*Z*R)) := mul_le_mul_of_nonneg_left h.total (by positivity)
    _ = _ := by
      rw [Real.sqrt_mul (mul_nonneg hu.le hz.le), Real.sqrt_mul hu.le]
      have hu' := Real.sqrt_pos.mpr hu
      have hz' := Real.sqrt_pos.mpr hz
      field_simp

theorem weighted_row (h : Rectangle A D m U Z R T B P)
    (hz : 0 < Z) (hs : 0 ≤ s) (hq : ∀ b ∈ D, q b ≤ s / √Z) {a : α} (ha : a ∈ A) :
    (∑ b ∈ D, q b * m a b) ≤ B*s*√R := by
  calc
    _ ≤ ∑ b ∈ D, s/√Z * m a b := sum_le_sum fun b hb ↦
      mul_le_mul_of_nonneg_right (hq b hb) (Nat.cast_nonneg _)
    _ = s/√Z * (∑ b ∈ D, (m a b : ℝ)) := (mul_sum _ _ _).symm
    _ ≤ s/√Z * (B * √(Z*R)) := mul_le_mul_of_nonneg_left (h.row a ha) (by positivity)
    _ = _ := by
      rw [Real.sqrt_mul hz.le]
      have hz' := Real.sqrt_pos.mpr hz
      field_simp

theorem weighted_col (h : Rectangle A D m U Z R T B P)
    (hu : 0 < U) (hs : 0 ≤ s) (hp : ∀ a ∈ A, p a ≤ s / √U) {b : β} (hb : b ∈ D) :
    (∑ a ∈ A, p a * m a b) ≤ P*s*(1/√U + 1/T) := by
  calc
    _ ≤ ∑ a ∈ A, s/√U * m a b := sum_le_sum fun a ha ↦
      mul_le_mul_of_nonneg_right (hp a ha) (Nat.cast_nonneg _)
    _ = s/√U * (∑ a ∈ A, (m a b : ℝ)) := (mul_sum _ _ _).symm
    _ ≤ s/√U * (P * (1 + √U/T)) := mul_le_mul_of_nonneg_left (h.col b hb) (by positivity)
    _ = _ := by
      have hu' := Real.sqrt_pos.mpr hu
      simp only [div_eq_mul_inv]
      calc
        _ = P*s*(1*(√U)⁻¹ + (√U*(√U)⁻¹)*T⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hu'.ne']

end Rectangle

/-- A table can be built directly from the pair counts between label fibers. -/
def multiplicity (X : α → Finset ℕ) (Y : β → Finset ℕ) (n : ℕ) (a : α) (b : β) : ℕ :=
  (sumPairs (X a) (Y b) n).card

theorem sumPairs_card_biUnion_right (X : Finset ℕ) {D : Finset β} {Y : β → Finset ℕ}
    (hd : Set.PairwiseDisjoint (D : Set β) Y) (n : ℕ) :
    (∑ b ∈ D, (sumPairs X (Y b) n).card) = (sumPairs X (D.biUnion Y) n).card := by
  have h : Set.PairwiseDisjoint (D : Set β) (fun b ↦ sumPairs X (Y b) n) := by
    intro b hb c hc hne
    refine disjoint_left.mpr fun z hz hz' ↦ ?_
    exact disjoint_left.mp (hd hb hc hne) (mem_product.mp (mem_filter.mp hz).1).2
      (mem_product.mp (mem_filter.mp hz').1).2
  rw [← card_biUnion h]
  congr 1
  ext a
  simp only [mem_biUnion, sumPairs, mem_filter, mem_product]
  constructor
  · rintro ⟨b, hb, ⟨hx, hy⟩, he⟩
    exact ⟨⟨hx, b, hb, hy⟩, he⟩
  · rintro ⟨⟨hx, b, hb, hy⟩, he⟩
    exact ⟨b, hb, ⟨hx, hy⟩, he⟩

theorem sumPairs_card_biUnion_left (Y : Finset ℕ) {A : Finset α} {X : α → Finset ℕ}
    (hd : Set.PairwiseDisjoint (A : Set α) X) (n : ℕ) :
    (∑ a ∈ A, (sumPairs (X a) Y n).card) = (sumPairs (A.biUnion X) Y n).card := by
  have h : Set.PairwiseDisjoint (A : Set α) (fun a ↦ sumPairs (X a) Y n) := by
    intro a ha b hb hne
    refine disjoint_left.mpr fun z hz hz' ↦ ?_
    exact disjoint_left.mp (hd ha hb hne) (mem_product.mp (mem_filter.mp hz).1).1
      (mem_product.mp (mem_filter.mp hz').1).1
  rw [← card_biUnion h]
  congr 1
  ext a
  simp only [mem_biUnion, sumPairs, mem_filter, mem_product]
  constructor
  · rintro ⟨b, hb, ⟨hx, hy⟩, he⟩
    exact ⟨⟨⟨b, hb, hx⟩, hy⟩, he⟩
  · rintro ⟨⟨⟨b, hb, hx⟩, hy⟩, he⟩
    exact ⟨b, hb, ⟨hx, hy⟩, he⟩

theorem rectangle_of_counts {A : Finset α} {D : Finset β}
    {X : α → Finset ℕ} {Y : β → Finset ℕ} (n : ℕ)
    (hx : Set.PairwiseDisjoint (A : Set α) X)
    (hy : Set.PairwiseDisjoint (D : Set β) Y)
    {U Z R T B P : ℝ}
    (ht : ((sumPairs (A.biUnion X) (D.biUnion Y) n).card : ℝ) ≤ B * √(U*Z*R))
    (hr : ∀ a ∈ A, ((sumPairs (X a) (D.biUnion Y) n).card : ℝ) ≤ B * √(Z*R))
    (hc : ∀ b ∈ D, ((sumPairs (A.biUnion X) (Y b) n).card : ℝ) ≤ P * (1 + √U/T))
    (he : ∀ a ∈ A, ∀ b ∈ D, ((sumPairs (X a) (Y b) n).card : ℝ) ≤ P) :
    Rectangle A D (multiplicity X Y n) U Z R T B P := by
  constructor
  · simp only [multiplicity, ← Nat.cast_sum, sumPairs_card_biUnion_right _ hy,
      sumPairs_card_biUnion_left _ hx]
    exact ht
  · intro a ha
    simp only [multiplicity, ← Nat.cast_sum, sumPairs_card_biUnion_right _ hy]
    exact hr a ha
  · intro b hb
    simp only [multiplicity, ← Nat.cast_sum, sumPairs_card_biUnion_left _ hx]
    exact hc b hb
  · exact he

end Erdos66.Remote
end
end
end F174
section F175


/-! Assemble all older dyadic intervals against the whole later stage.
The upper bounds are uniform but the older free-string count may vary
from one band to another. -/

section

open Finset Real
open scoped Classical

noncomputable section

namespace Erdos66.Remote

variable {α β V I J Ω : Type*}

/-- s bounds the numerator of the sampling probability, typically a
constant depending on c times sqrt(log X). -/
structure DyadicBlocks (A : BipartiteLabels α β V) (p : V → ℝ) (s : ℝ) (I J : Type*) where
  older : Finset I
  later : Finset J
  left : I → Finset α
  right : J → Finset β
  left_bands : Bands A.left older left
  right_bands : Bands A.right later right
  u : I → ℝ
  v : J → ℝ
  gap : I → J → ℝ
  s_nonneg : 0 ≤ s
  u_pos : ∀ i ∈ older, 0 < u i
  v_pos : ∀ j ∈ later, 0 < v j
  p_left : ∀ i ∈ older, ∀ a ∈ left i, p (A.l a) ∈ Set.Icc 0 (s / √(u i))
  p_right : ∀ j ∈ later, ∀ b ∈ right j, p (A.r b) ∈ Set.Icc 0 (s / √(v j))

namespace DyadicBlocks

variable {A : BipartiteLabels α β V} {p : V → ℝ} {s : ℝ}
  (D : DyadicBlocks A p s I J) {m : α → β → ℕ} {B P T : ℝ}

def tables (m : α → β → ℕ) (T B P : ℝ) : Prop :=
  ∀ i ∈ D.older, ∀ j ∈ D.later,
    Rectangle (D.left i) (D.right j) m (D.u i) (D.v j) (D.gap i j) T B P

include D in
theorem p_nonneg (v : V) (hv : v ∈ A.vertices) : 0 ≤ p v := by
  rcases mem_union.mp hv with hl | hr
  · obtain ⟨a, ha, rfl⟩ := mem_image.mp hl
    obtain ⟨i, hi, hai⟩ := D.left_bands.locate ha
    exact (D.p_left i hi a hai).1
  · obtain ⟨b, hb, rfl⟩ := mem_image.mp hr
    obtain ⟨j, hj, hbj⟩ := D.right_bands.locate hb
    exact (D.p_right j hj b hbj).1

theorem mean_le (h : D.tables m T B P) :
    graphMean (A.edges m) p ≤ ∑ i ∈ D.older, ∑ j ∈ D.later, B*s^2*√(D.gap i j) := by
  refine (A.graphMean_le m p D.p_nonneg).trans ?_
  rw [D.left_bands.sum_eq]
  refine sum_le_sum fun i hi ↦ ?_
  simp_rw [D.right_bands.sum_eq]
  rw [sum_comm]
  exact sum_le_sum fun j hj ↦ (h i hi j hj).weighted_total (D.u_pos i hi) (D.v_pos j hj)
    D.s_nonneg (D.p_left i hi) (D.p_right j hj)

theorem neighbor_le (h : D.tables m T B P) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hr : ∀ i ∈ D.older, (∑ j ∈ D.later, B*s*√(D.gap i j)) ≤ Δ)
    (hc : (∑ i ∈ D.older, P*s*(1/√(D.u i) + 1/T)) ≤ Δ)
    (v : V) : neighborMass (A.edges m) p v ≤ Δ := by
  refine A.neighborMass_le m p D.p_nonneg hΔ ?_ ?_ v
  · intro a ha
    obtain ⟨i, hi, hai⟩ := D.left_bands.locate ha
    rw [D.right_bands.sum_eq]
    exact le_trans (sum_le_sum fun j hj ↦
      (h i hi j hj).weighted_row (D.v_pos j hj) D.s_nonneg
        (fun b hb ↦ (D.p_right j hj b hb).2) hai) (hr i hi)
  · intro b hb
    obtain ⟨j, hj, hbj⟩ := D.right_bands.locate hb
    rw [D.left_bands.sum_eq]
    exact le_trans (sum_le_sum fun i hi ↦
      (h i hi j hj).weighted_col (D.u_pos i hi) D.s_nonneg
        (fun a ha ↦ (D.p_left i hi a ha).2) hbj) hc

theorem weight_le (h : D.tables m T B P) (e : Finset V) (he : e ∈ A.edges m) :
    A.weight m e ≤ P := by
  refine (A.weight_bounds m ?_ e he).2
  intro a ha b hb
  obtain ⟨i, hi, hai⟩ := D.left_bands.locate ha
  obtain ⟨j, hj, hbj⟩ := D.right_bands.locate hb
  exact (h i hi j hj).entry a hai b hbj

theorem tail_le {samples : Finset Ω} {w : Ω → ℝ} {chosen : Ω → Finset V} {U : Finset V}
    (law : SelectionLaw samples w chosen U p) (hs : A.vertices ⊆ U)
    (h : D.tables m T B P) (hP : 0 ≤ P) {R : ℝ}
    (hm : (∑ i ∈ D.older, ∑ j ∈ D.later, B*s^2*√(D.gap i j)) ≤ exp (-R))
    (hr : ∀ i ∈ D.older, (∑ j ∈ D.later, B*s*√(D.gap i j)) ≤ exp (-R))
    (hc : (∑ i ∈ D.older, P*s*(1/√(D.u i) + 1/T)) ≤ exp (-R))
    (t : ℕ) :
    eventMass samples w (fun ω ↦ (↑(2 * (t+1)^2 : ℕ) : ℝ) * P <
      graphWeight (A.edges m) (chosen ω) (A.weight m)) ≤
      3 * exp (-(↑(t+1 : ℕ) : ℝ) * R) := by
  have hg := (A.twoGraph m).enlarge hs
  have hΔ := D.neighbor_le h (exp_pos _).le hr hc
  exact (law.large_weight_le hg (fun v _ ↦ hΔ v) hP (D.weight_le h) t).trans
    (graph_tail_le_exp (law.graphMean_nonneg hg) (exp_pos _).le ((D.mean_le h).trans hm)
      le_rfl t)

theorem sum_by_card {K : Type*} {J' : Finset K} {g : K → ℝ} {a N : ℝ} (ha : 0 ≤ a)
    (hJ : (J'.card : ℝ) ≤ N) (hg : ∀ j ∈ J', g j ≤ a) : (∑ j ∈ J', g j) ≤ N*a := by
  refine (sum_le_sum hg).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hJ ha

/-- The three scalar tests after all varying older parameters have been bounded.
N may be a common upper bound on the number of dyadic intervals on each side. -/
theorem scalar_tests {N r h R : ℝ} (hn : 0 ≤ N) (hB : 0 ≤ B) (hP : 0 ≤ P)
    (hr0 : 0 ≤ r) (hh0 : 0 ≤ h)
    (hn₁ : (D.older.card : ℝ) ≤ N) (hn₂ : (D.later.card : ℝ) ≤ N)
    (hr : ∀ i ∈ D.older, ∀ j ∈ D.later, √(D.gap i j) ≤ r)
    (hh : ∀ i ∈ D.older, 1/√(D.u i) + 1/T ≤ h)
    (hm : N * (N * (B*s^2*r)) ≤ exp (-R)) (ho : N * (B*s*r) ≤ exp (-R))
    (hl : N * (P*s*h) ≤ exp (-R)) :
    (∑ i ∈ D.older, ∑ j ∈ D.later, B*s^2*√(D.gap i j)) ≤ exp (-R) ∧
    (∀ i ∈ D.older, (∑ j ∈ D.later, B*s*√(D.gap i j)) ≤ exp (-R)) ∧
    (∑ i ∈ D.older, P*s*(1/√(D.u i) + 1/T)) ≤ exp (-R) := by
  have hs := D.s_nonneg
  refine ⟨le_trans ?_ hm, fun i hi ↦ le_trans ?_ ho, le_trans ?_ hl⟩
  · exact sum_by_card (by positivity) hn₁ fun i hi ↦ sum_by_card (by positivity) hn₂ fun j hj ↦
      mul_le_mul_of_nonneg_left (hr i hi j hj) (by positivity)
  · exact sum_by_card (by positivity) hn₂ fun j hj ↦
      mul_le_mul_of_nonneg_left (hr i hi j hj) (by positivity)
  · exact sum_by_card (by positivity) hn₁ fun i hi ↦
      mul_le_mul_of_nonneg_left (hh i hi) (by positivity)

end DyadicBlocks
end Erdos66.Remote
end
end
end F175
section F176


/-! The very small earlier summands of §7. No selection probability at the
earlier end is used. A fixed later variable identifies a single low value
or one class satisfying the extra interval test. -/

section

open Finset Real
open scoped Classical

noncomputable section

namespace Erdos66.Remote

variable {α β V Ω : Type*}

theorem mem_sumPairs {X Y : Finset ℕ} {n : ℕ} {p : ℕ × ℕ} :
    p ∈ sumPairs X Y n ↔ (p.1 ∈ X ∧ p.2 ∈ Y) ∧ p.1+p.2 = n := by
  rw [sumPairs, mem_filter, mem_product]

theorem sumPairs_card_le (X Y : Finset ℕ) (n : ℕ) : (sumPairs X Y n).card ≤ X.card := by
  refine card_le_card_of_injOn Prod.fst (fun _ h ↦ (mem_sumPairs.mp h).1.1) ?_
  rintro ⟨x,y⟩ h₁ ⟨x',y'⟩ h₂ he
  have h₁' : x + y = n := (mem_sumPairs.mp h₁).2
  have h₂' : x' + y' = n := (mem_sumPairs.mp h₂).2
  change x = x' at he
  exact Prod.ext he (show y = y' by omega)

theorem sumPairs_mono {X Y X' Y' : Finset ℕ} (hx : X ⊆ X') (hy : Y ⊆ Y') (n : ℕ) :
    sumPairs X Y n ⊆ sumPairs X' Y' n :=
  filter_subset_filter _ (product_subset_product hx hy)

/-- Reduction of the later word modulo q does not multiply the number
of actual representations: its full value is n minus the old argument. -/
theorem lowest_digit_bound {q : ℕ} (hq : 0 < q) {X Y D : Finset ℕ}
    (hy : ∀ y ∈ Y, y % q ∈ D) {P : ℝ} (h : CyclicBound q X D P) (n : ℕ) :
    ((sumPairs X Y n).card : ℝ) ≤ P := by
  let low := fun p : ℕ × ℕ ↦ (p.1, p.2 % q)
  refine (Nat.cast_le.mpr (card_le_card_of_injOn low ?_ ?_)).trans (h _ (Nat.mod_lt n hq))
  · intro p hp
    obtain ⟨⟨hx, hy'⟩, he⟩ := mem_sumPairs.mp hp
    refine mem_cyclicPairs.mpr ⟨⟨hx, hy _ hy'⟩, ?_⟩
    change (p.1 + p.2 % q) % q = n % q
    rw [Nat.add_mod_mod, he]
  · rintro ⟨x,y⟩ h₁ ⟨x',y'⟩ h₂ he
    have h₁' : x + y = n := (mem_sumPairs.mp h₁).2
    have h₂' : x' + y' = n := (mem_sumPairs.mp h₂).2
    have hx : x = x' := congrArg Prod.fst he
    exact Prod.ext hx (show y = y' by omega)

theorem lowest_free {q Z : ℕ} (hq : 0 < q) (hz : Z ≤ q)
    {Y : Finset ℕ} {a : ℕ} (hy : ∀ y ∈ Y, y % q = a) (n : ℕ) :
    ((sumPairs (range Z) Y n).card : ℝ) ≤ 1 := by
  refine lowest_digit_bound hq (D := {a}) (fun y h ↦ mem_singleton.mpr (hy y h)) ?_ n
  exact (cyclicBound_right {a} (fun x hx ↦ (mem_range.mp hx).trans_le hz)).weaken (by simp)

theorem lowest_restricted {q Z M : ℕ} (hq : 0 < q) (hz : Z ≤ M)
    {Y D : Finset ℕ} (hy : ∀ y ∈ Y, y % q ∈ D)
    {H T : ℝ} (hT : 1 ≤ T) (hm : (M : ℝ) ≤ √(q : ℝ))
    (h : CyclicBound q (range M) D (H + 20 * ((M : ℝ) / √(q : ℝ) / T))) (n : ℕ) :
    ((sumPairs (range Z) Y n).card : ℝ) ≤ H + 20 := by
  apply lowest_digit_bound hq hy _ n
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have h1 := (div_le_one (Real.sqrt_pos.mpr hq')).mpr hm
  have h2 := (div_le_one (zero_lt_one.trans_le hT)).mpr (h1.trans hT)
  exact (h.subsets (range_mono hz) (Subset.refl _)).weaken
    (add_le_add le_rfl (mul_le_of_le_one_right (by norm_num) h2))

def tinyLabels (D : Finset β) (Y : β → Finset ℕ) (Z n : ℕ) : Finset β :=
  D.filter fun b ↦ (sumPairs (range Z) (Y b) n).Nonempty

def tinyVertices (A : BipartiteLabels α β V) (Y : β → Finset ℕ) (Z n : ℕ) : Finset V :=
  (tinyLabels A.right Y Z n).image A.r

theorem tinyLabels_card {D : Finset β} {Y : β → Finset ℕ}
    (hy : Set.PairwiseDisjoint (D : Set β) Y) (Z n : ℕ) :
    (tinyLabels D Y Z n).card ≤ Z := by
  calc
    _ = ∑ _b ∈ tinyLabels D Y Z n, 1 := card_eq_sum_ones _
    _ ≤ ∑ b ∈ tinyLabels D Y Z n, (sumPairs (range Z) (Y b) n).card :=
      sum_le_sum fun _ hb ↦ card_pos.mpr (mem_filter.mp hb).2
    _ ≤ ∑ b ∈ D, (sumPairs (range Z) (Y b) n).card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ Nat.zero_le _)
    _ ≤ Z := by
      rw [sumPairs_card_biUnion_right _ hy]
      exact (sumPairs_card_le _ _ _).trans_eq (card_range _)

theorem tinyVertices_sub (A : BipartiteLabels α β V) (Y : β → Finset ℕ) (Z n : ℕ) :
    tinyVertices A Y Z n ⊆ A.vertices := by
  intro v hv
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
  exact A.r_mem (mem_filter.mp hb).1

theorem tinyVertices_card (A : BipartiteLabels α β V) {Y : β → Finset ℕ}
    (hy : Set.PairwiseDisjoint (A.right : Set β) Y) (Z n : ℕ) :
    (tinyVertices A Y Z n).card ≤ Z :=
  card_image_le.trans (tinyLabels_card hy Z n)

/-- All selected later arguments in the stage are read from their actual labels. -/
def ReadRight (A : BipartiteLabels α β V) (Y : β → Finset ℕ) (C : Finset V)
    (M : Set ℕ) (u v : ℕ) : Prop :=
  ∀ y ∈ M, u ≤ y → y < v → ∃ b ∈ A.right, y ∈ Y b ∧ A.r b ∈ C

def cutPairs (M : Set ℕ) (t Z u v n : ℕ) :=
  (antidiagonal n).filter (fun a ↦
    a.1 ∈ M ∩ Set.Ico t Z ∧ a.2 ∈ M ∩ Set.Ico u v)

theorem conv_cut_eq_card (M : Set ℕ) (t Z u v n : ℕ) :
    conv (cut (memWeight M) t Z) (cut (memWeight M) u v) n =
      ((cutPairs M t Z u v n).card : ℝ) := by
  rw [cut_memWeight, cut_memWeight, conv_memWeight]
  unfold cutPairs
  congr 2
  ext
  simp only [mem_filter]

theorem tiny_conv_le {A : BipartiteLabels α β V} {Y : β → Finset ℕ}
    {M : Set ℕ} {C : Finset V} {u v Z n : ℕ} (hr : ReadRight A Y C M u v)
    {P : ℝ} (hp : 0 ≤ P) (hc : ∀ b ∈ A.right, ((sumPairs (range Z) (Y b) n).card : ℝ) ≤ P) :
    conv (cut (memWeight M) 0 Z) (cut (memWeight M) u v) n ≤
      ((tinyVertices A Y Z n ∩ C).card : ℝ) * P := by
  let S := (tinyLabels A.right Y Z n).filter (fun b ↦ A.r b ∈ C)
  have hS : S ⊆ A.right := (filter_subset _ _).trans (filter_subset _ _)
  have hs : S.card ≤ (tinyVertices A Y Z n ∩ C).card := by
    refine card_le_card_of_injOn A.r ?_ (A.r_inj.mono (coe_subset.mpr hS))
    intro b hb
    obtain ⟨hb', hc'⟩ := mem_filter.mp hb
    exact mem_inter.mpr ⟨mem_image_of_mem _ hb', hc'⟩
  rw [conv_cut_eq_card]
  let Q := fun b ↦ sumPairs (range Z) (Y b) n
  have hsub : cutPairs M 0 Z u v n ⊆ S.biUnion Q := by
    intro a ha
    obtain ⟨he, ⟨_, _, hx⟩, hy, hu, hv⟩ := mem_filter.mp ha
    obtain ⟨b, hb, hby, hbc⟩ := hr _ hy hu hv
    have hmem : a ∈ Q b := mem_sumPairs.mpr
      ⟨⟨mem_range.mpr hx, hby⟩, mem_antidiagonal.mp he⟩
    exact mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨mem_filter.mpr ⟨hb, a, hmem⟩, hbc⟩, hmem⟩
  calc
    _ ≤ (↑(∑ b ∈ S, (Q b).card) : ℝ) :=
      Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)
    _ ≤ (S.card : ℝ) * P := by
      rw [Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun b hb ↦ hc b (hS hb)
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hp

end Erdos66.Remote
end
end
end F176
section F177


/-! A single upper-tail bound for the actual ordered convolution in §7.
The old side is unrestricted on [0,Z) for the estimate of its tiny part. -/

section

open Finset Real
open scoped Classical

noncomputable section

namespace Erdos66.Remote

variable {α β V I J Ω : Type*}

def ReadLeft (A : BipartiteLabels α β V) (X : α → Finset ℕ) (C : Finset V)
    (M : Set ℕ) (Z t : ℕ) : Prop :=
  ∀ x ∈ M, Z ≤ x → x < t → ∃ a ∈ A.left, x ∈ X a ∧ A.l a ∈ C

theorem large_conv_le {A : BipartiteLabels α β V} {X : α → Finset ℕ} {Y : β → Finset ℕ}
    {M : Set ℕ} {C : Finset V} {Z t u v : ℕ}
    (hl : ReadLeft A X C M Z t) (hr : ReadRight A Y C M u v) (n : ℕ) :
    conv (cut (memWeight M) Z t) (cut (memWeight M) u v) n ≤
      graphWeight (A.edges (multiplicity X Y n)) C (A.weight (multiplicity X Y n)) := by
  rw [conv_cut_eq_card, A.graphWeight_eq]
  let S := fun a b ↦ if A.l a ∈ C ∧ A.r b ∈ C then sumPairs (X a) (Y b) n else ∅
  have hh : cutPairs M Z t u v n ⊆ A.left.biUnion (fun a ↦ A.right.biUnion (S a)) := by
    intro z hz
    obtain ⟨he, ⟨hx, hz, ht⟩, hy, hu, hv⟩ := mem_filter.mp hz
    obtain ⟨a, ha, hax, hac⟩ := hl _ hx hz ht
    obtain ⟨b, hb, hby, hbc⟩ := hr _ hy hu hv
    refine mem_biUnion.mpr ⟨a, ha, mem_biUnion.mpr ⟨b, hb, ?_⟩⟩
    simp only [S, hac, hbc, and_self, ↓reduceIte]
    exact mem_sumPairs.mpr ⟨⟨hax, hby⟩, mem_antidiagonal.mp he⟩
  have hcard : (cutPairs M Z t u v n).card ≤ ∑ a ∈ A.left, ∑ b ∈ A.right, (S a b).card :=
    (card_le_card hh).trans (card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_biUnion_le))
  refine (Nat.cast_le.mpr hcard).trans_eq ?_
  simp only [Nat.cast_sum]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  unfold S multiplicity
  split_ifs <;> simp

theorem far_vanish (M : Set ℕ) {t u v n : ℕ} (ht : t ≤ v) (hn : 2*v ≤ n) :
    conv (cut (memWeight M) 0 t) (cut (memWeight M) u v) n = 0 := by
  refine sum_eq_zero fun z hz ↦ ?_
  have he := mem_antidiagonal.mp hz
  unfold cut
  split_ifs <;> first | omega | simp

namespace DyadicBlocks

variable {A : BipartiteLabels α β V} {p : V → ℝ} {s : ℝ}
  (D : DyadicBlocks A p s I J) {X : α → Finset ℕ} {Y : β → Finset ℕ}
  {M : Ω → Set ℕ} {C : Ω → Finset V} {samples : Finset Ω} {w : Ω → ℝ}
  {U : Finset V} {Z t u v : ℕ} {T B P P₀ R R₀ q : ℝ}

theorem tiny_mass_le (hY : Set.PairwiseDisjoint (A.right : Set β) Y)
    (hq : 0 ≤ q) (hp : ∀ b ∈ A.right, p (A.r b) ≤ q)
    (hz : (Z : ℝ) * q ≤ exp (-R₀)) (n : ℕ) :
    (∑ x ∈ tinyVertices A Y Z n, p x) ≤ exp (-R₀) := by
  refine le_trans (sum_by_card hq (Nat.cast_le.mpr (tinyVertices_card A hY Z n)) ?_) hz
  intro x hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
  exact hp b (mem_filter.mp hb).1

/-- Uniform in the integer target n. The large dyadic rectangles appear
in one graph, with a separate estimate only for the tiny initial interval. -/
theorem stage_tail
    (law : SelectionLaw samples w C U p) (hU : A.vertices ⊆ U)
    (hz : Z ≤ t) (ht : t ≤ v)
    (hl : ∀ ω ∈ samples, ReadLeft A X (C ω) (M ω) Z t)
    (hr : ∀ ω ∈ samples, ReadRight A Y (C ω) (M ω) u v)
    (hY : Set.PairwiseDisjoint (A.right : Set β) Y)
    (hP : 0 ≤ P) (hP₀ : 0 ≤ P₀)
    (hrect : ∀ n < 2*v, D.tables (multiplicity X Y n) T B P)
    (hc : ∀ n < 2*v, ∀ b ∈ A.right, ((sumPairs (range Z) (Y b) n).card : ℝ) ≤ P₀)
    (hm : (∑ i ∈ D.older, ∑ j ∈ D.later, B*s^2*√(D.gap i j)) ≤ exp (-R))
    (hrow : ∀ i ∈ D.older, (∑ j ∈ D.later, B*s*√(D.gap i j)) ≤ exp (-R))
    (hcol : (∑ i ∈ D.older, P*s*(1/√(D.u i) + 1/T)) ≤ exp (-R))
    (hq : 0 ≤ q) (hp : ∀ b ∈ A.right, p (A.r b) ≤ q)
    (hsmall : (Z : ℝ)*q ≤ exp (-R₀)) (k r : ℕ) :
    eventMass samples w (fun ω ↦ ∃ n : ℕ,
      (k : ℝ)*P₀ + (↑(2 * (r+1)^2 : ℕ) : ℝ)*P <
        conv (cut (memWeight (M ω)) 0 t) (cut (memWeight (M ω)) u v) n) ≤
      (↑(2*v : ℕ) : ℝ) * (exp (-(k : ℝ)*R₀) + 3*exp (-(↑(r+1 : ℕ) : ℝ)*R)) := by
  let E := fun n ω ↦ k ≤ (tinyVertices A Y Z n ∩ C ω).card
  let F := fun n ω ↦ (↑(2 * (r+1)^2 : ℕ) : ℝ)*P <
    graphWeight (A.edges (multiplicity X Y n)) (C ω) (A.weight (multiplicity X Y n))
  calc
    _ ≤ eventMass samples w (fun ω ↦ ∃ n ∈ range (2*v), E n ω ∨ F n ω) := by
      apply eventMass_mono law.nonneg
      rintro ω hω ⟨n, hn⟩
      have hnv : n < 2*v := by
        by_contra! hv
        rw [far_vanish _ ht hv] at hn
        exact not_lt_of_ge (by positivity) hn
      refine ⟨n, mem_range.mpr hnv, ?_⟩
      by_contra! he
      have h₁ := tiny_conv_le (hr ω hω) hP₀ (hc n hnv)
      have h₂ := large_conv_le (hl ω hω) (hr ω hω) n
      have h₃ := h₁.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (lt_of_not_ge he.1).le) hP₀)
      have h₄ := h₂.trans (le_of_not_gt he.2)
      rw [cut_split (memWeight (M ω)) (Nat.zero_le Z) hz, conv_add_left] at hn
      exact not_lt_of_ge (add_le_add h₃ h₄) hn
    _ ≤ _ := eventMass_union_bound law.nonneg (range (2*v)) (fun n ω ↦ E n ω ∨ F n ω)
    _ ≤ _ := by
      conv_rhs => rw [← card_range (2*v), ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun n hn ↦ (eventMass_or law.nonneg (E n) (F n)).trans ?_
      refine add_le_add ?_ (D.tail_le law hU (hrect n (mem_range.mp hn)) hP hm hrow hcol r)
      exact law.many_selected_exp ((tinyVertices_sub A Y Z n).trans hU)
        (tiny_mass_le hY hq hp hsmall n) k

end DyadicBlocks
end Erdos66.Remote
end
end
end F177
section F178


/-! Uniform exponents of §7. We write L = h^100 so that all comparisons
of powers use natural exponents. The two thresholds are of orders
L^(1/5) and L^(2/5), respectively. -/

section

open Finset Real Filter
open scoped Classical Topology

noncomputable section

namespace Erdos66.Remote

variable {h : ℝ}

theorem gain (hh : 10 ≤ h) {a b : ℕ} (hab : a < b) : 10*h^a ≤ h^b := by
  have h1 : 1 ≤ h := by linarith
  calc
    _ ≤ h*h^a := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = h^(a+1) := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ h1 hab

theorem inverse_losses (hh : 10 ≤ h) {U T : ℝ}
    (hu : exp (h^78) ≤ U) (ht : exp (h^96) ≤ T) :
    1/√U + 1/T ≤ exp (-(h^76)) := by
  have h1 : 1 ≤ h := by linarith
  have hn : 0 ≤ h := by linarith
  have h₁ : 1/√U ≤ exp (-(h^77)) := by
    refine (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (exp_pos _)) (Real.sqrt_le_sqrt hu)).trans ?_
    rw [← exp_half, one_div, ← exp_neg, exp_le_exp]
    linarith only [gain hh (show 77 < 78 by decide), pow_nonneg hn 77]
  have h₂ : 1/T ≤ exp (-(h^77)) := by
    refine (one_div_le_one_div_of_le (exp_pos _) ht).trans ?_
    rw [one_div, ← exp_neg, exp_le_exp]
    exact neg_le_neg (pow_le_pow_right₀ h1 (by decide))
  have h₃ : 2 ≤ exp (h^76) := by
    linarith only [one_le_pow₀ h1 (n := 76), add_one_le_exp (h^76)]
  calc
    _ ≤ 2 * exp (-(h^77)) := by linarith only [h₁, h₂]
    _ ≤ exp (h^76) * exp (-(h^77)) := mul_le_mul_of_nonneg_right h₃ (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add, exp_le_exp]
      linarith only [gain hh (show 76 < 77 by decide), pow_nonneg hn 76]

theorem scalar_gaps (hh : 10 ≤ h) {N B P s : ℝ}
    (hN : N ∈ Set.Icc 0 (exp (h^10))) (hB : B ∈ Set.Icc 0 (exp (h^10)))
    (hP : P ∈ Set.Icc 0 (h^5)) (hs : s ∈ Set.Icc 0 (exp (h^10))) :
    N * (N * (B*s^2*exp (-(h^90)))) ≤ exp (-(h^75)) ∧
    N * (B*s*exp (-(h^90))) ≤ exp (-(h^75)) ∧
    N * (P*s*exp (-(h^76))) ≤ exp (-(h^75)) := by
  have h1 : 1 ≤ h := by linarith
  have h0 : 0 ≤ h := by linarith
  have hp : P ≤ exp (h^10) := by
    refine hP.2.trans ?_
    exact (pow_le_pow_right₀ h1 (show 5 ≤ 10 by decide)).trans
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  obtain ⟨hn, hnu⟩ := hN
  obtain ⟨hb, hbu⟩ := hB
  obtain ⟨hs0, hsu⟩ := hs
  have h10 : h^10 ≤ h^75 := pow_le_pow_right₀ h1 (by decide)
  have h90 := gain hh (show 75 < 90 by decide)
  have h76 := gain hh (show 75 < 76 by decide)
  have h75 := pow_nonneg h0 75
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ exp (h^10) * (exp (h^10) * (exp (h^10)*exp (h^10)^2*exp (-(h^90)))) := by
        gcongr
      _ ≤ _ := by
        rw [sq, ← exp_add, ← exp_add, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
        linarith only [h10, h90, h75]
  · calc
      _ ≤ exp (h^10) * (exp (h^10)*exp (h^10)*exp (-(h^90))) := by gcongr
      _ ≤ _ := by
        rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]
        linarith only [h10, h90, h75]
  · have hp0 := hP.1
    calc
      _ ≤ exp (h^10) * (exp (h^10)*exp (h^10)*exp (-(h^76))) := by gcongr
      _ ≤ _ := by
        rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]
        linarith only [h10, h76, h75]

theorem small_exponent (hh : 10 ≤ h) {z q : ℝ} (hz : z ≤ exp (h^80))
    (hq : q ∈ Set.Icc 0 (exp (-(h^90)))) : z*q ≤ exp (-(h^85)) := by
  have h1 : 1 ≤ h := by linarith
  refine (mul_le_mul hz hq.2 hq.1 (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  linarith only [gain hh (show 85 < 90 by decide),
    pow_le_pow_right₀ h1 (show 80 ≤ 85 by decide), one_le_pow₀ h1 (n := 85)]

/-- A positive integer threshold, even at a perfect power. -/
def threshold (h : ℝ) (a : ℕ) := ⌊h^a⌋₊ + 1

theorem threshold_lo (h : ℝ) (a : ℕ) : h^a ≤ (threshold h a : ℝ) := by
  rw [threshold, Nat.cast_add, Nat.cast_one]
  exact (Nat.lt_floor_add_one _).le

theorem threshold_hi (hh : 10 ≤ h) (a : ℕ) : (threshold h a : ℝ) ≤ 2*h^a := by
  have h1 : 1 ≤ h := by linarith
  rw [threshold, Nat.cast_add, Nat.cast_one]
  linarith only [Nat.floor_le (by positivity : 0 ≤ h^a), one_le_pow₀ h1 (n := a)]

theorem cost_le (hh : 10 ≤ h) {P₀ P : ℝ} (hp₀ : P₀ ≤ h^5) (hp : P ≤ h^5) :
    (threshold h 20 : ℝ)*P₀ + (↑(2 * (threshold h 40)^2 : ℕ) : ℝ)*P ≤ 10*h^85 := by
  have h1 : 1 ≤ h := by linarith
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  have hm {a b c d : ℝ} (hac : a ≤ c) (hbd : b ≤ d) (ha : 0 ≤ a) (hd : 0 ≤ d) : a*b ≤ c*d :=
    (mul_le_mul_of_nonneg_left hbd ha).trans (mul_le_mul_of_nonneg_right hac hd)
  calc
    _ ≤ (2*h^20)*h^5 + (2*(2*h^40)^2)*h^5 :=
      add_le_add
        (hm (threshold_hi hh 20) hp₀ (Nat.cast_nonneg _) (by positivity))
        (hm (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (threshold_hi hh 40) 2) (by norm_num))
          hp (by positivity) (by positivity))
    _ = 2*h^25 + 8*h^85 := by ring
    _ ≤ _ := by linarith only [pow_le_pow_right₀ h1 (show 25 ≤ 85 by decide)]

theorem probability_le (hh : 10 ≤ h) {v : ℝ} (hv : v ≤ exp (2*h^100)) :
    v * (exp (-(threshold h 20 : ℝ)*h^85) + 3*exp (-(threshold h 40 : ℝ)*h^75)) ≤
      exp (-(2*h^100)) := by
  have h1 : 1 ≤ h := by linarith
  have h0 : 0 ≤ h := by linarith
  have ha : exp (-(threshold h 20 : ℝ)*h^85) ≤ exp (-(h^105)) := by
    rw [exp_le_exp, neg_mul, neg_le_neg_iff]
    exact le_trans (pow_add h 20 85).le (mul_le_mul_of_nonneg_right
      (threshold_lo h 20) (pow_nonneg h0 _))
  have hb : exp (-(threshold h 40 : ℝ)*h^75) ≤ exp (-(h^105)) := by
    rw [exp_le_exp, neg_mul, neg_le_neg_iff]
    exact le_trans (pow_le_pow_right₀ h1 (show 105 ≤ 40+75 by decide))
      ((pow_add h 40 75).le.trans (mul_le_mul_of_nonneg_right
        (threshold_lo h 40) (pow_nonneg h0 _)))
  have h4 : 4 ≤ exp (h^100) := by
    linarith only [hh, pow_le_pow_right₀ h1 (show 1 ≤ 100 by decide), add_one_le_exp (h^100)]
  calc
    _ ≤ exp (2*h^100) * (4 * exp (-(h^105))) :=
      mul_le_mul hv (by linarith only [ha, hb]) (by positivity) (exp_pos _).le
    _ ≤ exp (2*h^100) * (exp (h^100) * exp (-(h^105))) := by gcongr
    _ ≤ _ := by
      rw [← exp_add, ← exp_add, exp_le_exp]
      linarith only [gain hh (show 100 < 105 by decide), pow_nonneg h0 100]

end Erdos66.Remote
end
end
end F178
section F179


/-! A quantitative version of (21). The failure probability is bounded
after taking the union over every target in the stage. -/

section

open Finset Real Filter
open scoped Classical Topology

noncomputable section

namespace Erdos66.Remote

variable {α β V I J Ω : Type*}

namespace DyadicBlocks

variable {A : BipartiteLabels α β V} {p : V → ℝ} {s : ℝ}
    (D : DyadicBlocks A p s I J) {X : α → Finset ℕ} {Y : β → Finset ℕ}
    {M : Ω → Set ℕ} {C : Ω → Finset V} {samples : Finset Ω} {w : Ω → ℝ}
    {U : Finset V} {Z t u v : ℕ} {T B P h : ℝ}

/-- A single estimate with all dyadic bands, both kinds of losses, the tiny
initial interval, and the integer targets accounted for. Here h^100 = log u. -/
theorem stage_exponential
    (law : SelectionLaw samples w C U p) (hU : A.vertices ⊆ U)
    (hz : Z ≤ t) (ht : t ≤ v)
    (hl : ∀ ω ∈ samples, ReadLeft A X (C ω) (M ω) Z t)
    (hr : ∀ ω ∈ samples, ReadRight A Y (C ω) (M ω) u v)
    (hY : Set.PairwiseDisjoint (A.right : Set β) Y)
    (hh : 10 ≤ h)
    (hn₁ : (D.older.card : ℝ) ≤ exp (h^10)) (hn₂ : (D.later.card : ℝ) ≤ exp (h^10))
    (hs : s ≤ exp (h^10)) (hB : B ∈ Set.Icc 0 (exp (h^10))) (hP : P ∈ Set.Icc 0 (h^5))
    (hu : ∀ i ∈ D.older, exp (h^78) ≤ D.u i)
    (hgap : ∀ i ∈ D.older, ∀ j ∈ D.later, √(D.gap i j) ≤ exp (-(h^90)))
    (hT : exp (h^96) ≤ T)
    (hrect : ∀ n < 2*v, D.tables (multiplicity X Y n) T B P)
    (hc : ∀ n < 2*v, ∀ b ∈ A.right, ((sumPairs (range Z) (Y b) n).card : ℝ) ≤ h^5)
    (hp : ∀ b ∈ A.right, p (A.r b) ≤ exp (-(h^90)))
    (hZ : (Z : ℝ) ≤ exp (h^80)) (hv : (↑(2*v : ℕ) : ℝ) ≤ exp (2*h^100)) :
    eventMass samples w (fun ω ↦ ∃ n : ℕ, 10*h^85 <
      conv (cut (memWeight (M ω)) 0 t) (cut (memWeight (M ω)) u v) n) ≤
      exp (-(2*h^100)) := by
  have h0 : 0 ≤ h := by linarith
  obtain ⟨hm, ho, hi⟩ := scalar_gaps hh ⟨(exp_pos (h^10)).le, le_rfl⟩ hB hP
    ⟨D.s_nonneg, hs⟩
  obtain ⟨h₁, h₂, h₃⟩ := D.scalar_tests (exp_pos _).le hB.1 hP.1
    (exp_pos _).le (exp_pos _).le hn₁ hn₂ hgap
    (fun i hi ↦ inverse_losses hh (hu i hi) hT) hm ho hi
  have hsmall := small_exponent hh hZ ⟨(exp_pos (-(h^90))).le, le_rfl⟩
  have hb := D.stage_tail law hU hz ht hl hr hY hP.1 (pow_nonneg h0 5)
    hrect hc h₁ h₂ h₃ (exp_pos _).le hp hsmall (threshold h 20) ⌊h^40⌋₊
  apply le_trans _ (hb.trans (probability_le hh hv))
  apply eventMass_mono law.nonneg
  rintro ω _ ⟨n, hn⟩
  exact ⟨n, lt_of_le_of_lt (cost_le hh le_rfl hP.2) hn⟩

end DyadicBlocks

/-- This is the third inequality of StageGood, simultaneously for every n. -/
theorem far_stage_good {s : Finset Ω} {w : Ω → ℝ} (hw : ∀ ω ∈ s, 0 ≤ w ω)
    {M : Ω → Set ℕ} {t u v : ℕ} {ε h : ℝ}
    (hu : 0 < (u : ℝ)) (hl : h^100 = log (u : ℝ)) (he : 10*h^85 ≤ ε*h^100)
    (hb : eventMass s w (fun ω ↦ ∃ n : ℕ, 10*h^85 <
      conv (cut (memWeight (M ω)) 0 t) (cut (memWeight (M ω)) u v) n) ≤
      exp (-(2*h^100))) :
    eventMass s w (fun ω ↦ ¬∀ n : ℕ,
      conv (cut (memWeight (M ω)) 0 t) (cut (memWeight (M ω)) u v) n ≤ ε * log (u : ℝ))
      ≤ 1 / (u : ℝ)^2 := by
  have hprob : exp (-(2*h^100)) = 1 / (u : ℝ)^2 := by
    rw [hl, exp_neg, ← one_div, two_mul, exp_add, exp_log hu, sq]
  refine le_trans ?_ (hb.trans_eq hprob)
  apply eventMass_mono hw
  intro ω _ h
  obtain ⟨n, hn⟩ := not_forall.mp h
  exact ⟨n, lt_of_le_of_lt (he.trans_eq (by rw [hl])) (lt_of_not_ge hn)⟩

end Erdos66.Remote
end
end
end F179
section F180


/-! Uniform elimination of the losses in §7. The large coefficient C is
fixed first. The subsequent threshold works for every d ≤ log(log L). -/

section

open Finset Real Filter
open scoped Classical Topology

noncomputable section

namespace Erdos66.Remote

/-- Only C and ε determine the common threshold. The stage index and the
ages of all earlier bands are absent. -/
structure LargeScale (L h : ℝ) (C : ℕ) (ε : ℝ) : Prop where
  eq : h^100 = L
  large : 10 ≤ h
  coeff : (C : ℝ) ≤ h
  log_lo : 1 ≤ log L
  log_hi : log L ≤ h
  loglog : (C : ℝ) * (log (log L))^2 ≤ log L / 20
  error : 10*h^85 ≤ ε*L

theorem slow_square (C : ℕ) :
    ∀ᶠ x : ℝ in atTop, (C : ℝ) * (log x)^2 ≤ x / 20 := by
  have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (s := 1) zero_lt_one).def
    (show (0 : ℝ) < 1 / (20*((C : ℝ)+1)) by positivity)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  rw [Real.rpow_two, Real.rpow_one, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg hx0] at hx
  calc
    _ ≤ ((C : ℝ)+1) * (log x)^2 := by gcongr; linarith
    _ ≤ ((C : ℝ)+1) * (1 / (20*((C : ℝ)+1)) * x) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    _ = _ := by field_simp

theorem eventually_large (C : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∃ h : ℝ, LargeScale L h C ε := by
  let a : ℝ := ((100 : ℕ) : ℝ)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hlog := (isLittleO_log_rpow_atTop ha).def (show (0 : ℝ) < 1 by norm_num)
  have ht := tendsto_rpow_atTop ha
  filter_upwards [eventually_ge_atTop (1 : ℝ), ht.eventually_ge_atTop 10,
    ht.eventually_ge_atTop C, ht.eventually_ge_atTop (10/ε),
    tendsto_log_atTop.eventually_ge_atTop 1, hlog,
    tendsto_log_atTop.eventually (slow_square C)] with L hL hl hc he' hl' hlog' hll
  have h0 := zero_le_one.trans hL
  let h := L ^ a
  have hpos : 0 < h := by unfold h; positivity
  have h100 : h^100 = L := Real.rpow_inv_natCast_pow h0 (by decide)
  refine ⟨h, h100, hl, hc, hl', ?_, hll, ?_⟩
  · simpa only [one_mul, Real.norm_of_nonneg (zero_le_one.trans hl'),
      Real.norm_of_nonneg (show 0 ≤ L ^ a from hpos.le)] using hlog'
  · have h1 : 1 ≤ h := (by norm_num : (1 : ℝ) ≤ 10).trans hl
    have ht' : 10 ≤ ε*h := (div_le_iff₀' he).mp he'
    calc
      _ ≤ (ε*h)*h^85 := mul_le_mul_of_nonneg_right ht' (by positivity)
      _ = ε*h^86 := by rw [mul_assoc, ← pow_succ']
      _ ≤ ε*h^100 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by decide)) he.le
      _ = _ := by rw [h100]

namespace LargeScale

variable {L h ε : ℝ} {C d : ℕ} (H : LargeScale L h C ε)

include H

theorem h_one : 1 ≤ h := (by norm_num : (1 : ℝ) ≤ 10).trans H.large

theorem L_pos : 0 < L := H.eq ▸ pow_pos (zero_lt_one.trans_le H.h_one) 100

theorem d_le (hd : (d : ℝ) ≤ log (log L)) : (d : ℝ) ≤ h :=
  hd.trans ((log_le_self (zero_le_one.trans H.log_lo)).trans H.log_hi)

/-- Any L^(C d) loss is smaller than exp(L^0.1). -/
theorem coarse_loss (hd : (d : ℝ) ≤ log (log L)) :
    L^(C*d) ≤ exp (h^10) := by
  have h0 := H.L_pos
  rw [← log_le_iff_le_exp (by positivity), log_pow, Nat.cast_mul]
  have hl : 0 ≤ log L := zero_le_one.trans H.log_lo
  calc
    _ ≤ h*h*h := mul_le_mul
      (mul_le_mul H.coeff (H.d_le hd) (Nat.cast_nonneg _) (zero_le_one.trans H.h_one))
      H.log_hi hl (mul_self_nonneg _)
    _ = h^3 := by ring
    _ ≤ _ := pow_le_pow_right₀ H.h_one (by decide)

/-- Every (log L)^(C d) loss costs at most L^0.05. -/
theorem fine_loss (hd : (d : ℝ) ≤ log (log L)) :
    (log L)^(C*d) ≤ h^5 := by
  have hl : 0 < log L := zero_lt_one.trans_le H.log_lo
  have hh := zero_lt_one.trans_le H.h_one
  have hll : 0 ≤ log (log L) := log_nonneg H.log_lo
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow, Nat.cast_mul]
  calc
    _ ≤ (C : ℝ) * log (log L) * log (log L) := by gcongr
    _ = (C : ℝ) * log (log L)^2 := by ring
    _ ≤ log L / 20 := H.loglog
    _ = _ := by rw [← H.eq, log_pow]; norm_num; ring

theorem quadratic_loss : L^2 ≤ exp (h^10) := by
  rw [← log_le_iff_le_exp (pow_pos H.L_pos _), log_pow, Nat.cast_ofNat]
  have h' := gain H.large (show 1 < 10 by decide)
  rw [pow_one] at h'
  linarith only [h', H.log_hi, H.large]

/-- The gap exponent dominates both the polynomial losses and the tiny range. -/
theorem separation (hd : (d : ℝ) ≤ log (log L)) (hd0 : 0 < d) :
    4*h^90 ≤ L / (4*d) := by
  have hh := zero_lt_one.trans_le H.h_one
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ 4*h^90 * (4*h) := by gcongr; exact H.d_le hd
    _ = 16*h^91 := by ring
    _ ≤ h^100 := by
      linarith only [gain H.large (show 91 < 92 by decide),
        gain H.large (show 92 < 100 by decide), pow_nonneg hh.le 91]
    _ = L := H.eq

theorem gap (hd : (d : ℝ) ≤ log (log L)) (hd0 : 0 < d)
    {R : ℝ} (hR : R ≤ exp (-(L/(4*d)))) : √R ≤ exp (-(h^90)) := by
  refine (Real.sqrt_le_sqrt hR).trans ?_
  rw [← exp_half, exp_le_exp]
  linarith only [H.separation hd hd0, pow_nonneg (zero_le_one.trans H.h_one) 90]

theorem sampling (hd : (d : ℝ) ≤ log (log L)) (hd0 : 0 < d)
    {q : ℝ} (hq : q ≤ exp (h^10) * √(exp (-(L/(4*d))))) :
    q ≤ exp (-(h^90)) := by
  apply hq.trans
  rw [← exp_half, ← exp_add, exp_le_exp]
  linarith only [H.separation hd hd0, pow_le_pow_right₀ H.h_one (show 10 ≤ 90 by decide)]

/-- This is uniform over every older index whose dyadic endpoint reaches
exp(L^0.8), including an index many epochs before the later one. -/
theorem old_free (hd : (d : ℝ) ≤ log (log L)) (hd0 : 0 < d)
    {u : ℝ} (hu : exp (4*h^80/(9*d)) ≤ u) : exp (h^78) ≤ u := by
  refine le_trans (exp_le_exp.mpr ?_) hu
  have hh := zero_lt_one.trans_le H.h_one
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ h^78 * (9*h) := by gcongr; exact H.d_le hd
    _ = 9*h^79 := by ring
    _ ≤ _ := by linarith only [gain H.large (show 79 < 80 by decide), pow_nonneg hh.le 79]

theorem hash_size (hd : (d : ℝ) ≤ log (log L)) (hd0 : 0 < d)
    {Q T : ℝ} (hq : L/(4*d) ≤ log Q) (hq' : log Q ≤ L) (hlog : 0 < log (log Q))
    (ht : exp (log Q / (log (log Q))^2) ≤ T) : exp (h^96) ≤ T := by
  refine le_trans (exp_le_exp.mpr ?_) ht
  have hh := zero_lt_one.trans_le H.h_one
  have hq0 : 0 < log Q := lt_of_lt_of_le (div_pos H.L_pos (by positivity)) hq
  have hlog' := (log_le_log hq0 hq').trans H.log_hi
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ hq
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ h^96 * h^2 * (4*h) := by gcongr; exact H.d_le hd
    _ = 4*h^99 := by ring
    _ ≤ h^100 := by linarith only [gain H.large (show 99 < 100 by decide), pow_nonneg hh.le 99]
    _ = _ := H.eq

end LargeScale
end Erdos66.Remote
end
end
end F180
section F181


/-! Transfer the four counts over enlarged digit boxes to the actual
dyadic intervals. A position is charged only once even if its radix
occurs several times. -/

section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

theorem sumPairs_card_mono {X Y X' Y' : Finset ℕ} (hx : X ⊆ X') (hy : Y ⊆ Y') (n : ℕ) :
    ((sumPairs X Y n).card : ℝ) ≤ (sumPairs X' Y' n).card :=
  Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (product_subset_product hx hy)))

/-- An enlargement down to zero for a given pair of labels. Old and
new refer to the two entire interval supports. Old' and new' denote
the supports of the specified labels. R denotes W₀/W. -/
structure Aligned (old new old' new' : Finset ℕ) (U V R T b p K : ℝ) (d : ℕ) where
  n : ℕ
  pos : ℕ → Position
  u : ℕ → ℝ
  f : ℕ → ℝ
  k : ℕ → ℝ
  length : n ≤ 5*d
  free : ∀ i < n, 1 ≤ u i
  fresh : ∀ i < n, 0 ≤ f i
  weight : ∀ i < n, 0 ≤ k i
  old_total : (∏ i ∈ range n, u i) = U
  new_total : (∏ i ∈ range n, f i) = V * R
  loss : (∏ i ∈ range n, k i) ≤ K
  local_bounds : ∀ i < n, (pos i).Bounds b p (k i) (u i) (f i) T
  box : ∀ a c : Bool,
    let D := concatenate (fun i ↦ (pos i).block a c) n
    (if a then old' else old) ⊆ D.left ∧ (if c then new' else new) ⊆ D.right

variable {α β : Type*} {A : Finset α} {D : Finset β}
    {X : α → Finset ℕ} {Y : β → Finset ℕ} {U V R T b p K B P : ℝ} {d : ℕ}

theorem Aligned.counts {old new old' new' : Finset ℕ}
    (E : Aligned old new old' new' U V R T b p K d) (v : ℕ)
    (hb : 1 ≤ b) (hp : 1 ≤ p) (ht : 1 ≤ T)
    (hB : b^(5*d)*K ≤ B) (hP : (2*p)^(5*d)*K ≤ P) :
    ((sumPairs old new v).card : ℝ) ≤ B * √(U*V*R) ∧
    ((sumPairs old' new v).card : ℝ) ≤ B * √(V*R) ∧
    ((sumPairs old new' v).card : ℝ) ≤ P * (1 + √U/T) ∧
    ((sumPairs old' new' v).card : ℝ) ≤ P := by
  have hk : 0 ≤ ∏ i ∈ range E.n, E.k i :=
    prod_nonneg fun i hi ↦ E.weight i (mem_range.mp hi)
  have hp' : p ≤ 2*p := by linarith
  have hb' := (mul_le_mul (pow_le_pow_right₀ hb E.length) E.loss hk
    (pow_nonneg (zero_le_one.trans hb) _)).trans hB
  have hq := (mul_le_mul (pow_le_pow_right₀ (hp.trans hp') E.length) E.loss hk
    (pow_nonneg (zero_le_one.trans (hp.trans hp')) _)).trans hP
  have h := position_table E.pos E.n v (V := V) (W₀ := R) (W := 1)
    E.weight E.free E.fresh (zero_le_one.trans hp) ht E.old_total
    (by rw [div_one]; exact E.new_total) E.local_bounds
  simp only [div_one] at h
  have H (a c : Bool) := sumPairs_card_mono (E.box a c).1 (E.box a c).2 v
  have ht0 := zero_le_one.trans ht
  exact ⟨((H false false).trans h.1).trans
      (mul_le_mul_of_nonneg_right hb' (Real.sqrt_nonneg _)),
    ((H true false).trans h.2.1).trans (mul_le_mul_of_nonneg_right hb' (Real.sqrt_nonneg _)),
    ((H false true).trans h.2.2.1).trans (mul_le_mul_of_nonneg_right hq (by positivity)),
    ((H true true).trans h.2.2.2).trans
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hp) hp' _) hk).trans hq)⟩

/-- Only nonempty pairs of label families need enlargement witnesses. -/
def Positioned (A : Finset α) (D : Finset β) (X : α → Finset ℕ) (Y : β → Finset ℕ)
    (U V R T b p K : ℝ) (d : ℕ) : Prop :=
  ∀ a ∈ A, ∀ c ∈ D, Nonempty
    (Aligned (A.biUnion X) (D.biUnion Y) (X a) (Y c) U V R T b p K d)

theorem Positioned.rectangle (H : Positioned A D X Y U V R T b p K d) (v : ℕ)
    (hx : Set.PairwiseDisjoint (A : Set α) X) (hy : Set.PairwiseDisjoint (D : Set β) Y)
    (hb : 1 ≤ b) (hp : 1 ≤ p) (ht : 1 ≤ T)
    (hB : b^(5*d)*K ≤ B) (hP : (2*p)^(5*d)*K ≤ P) (hB0 : 0 ≤ B) (hP0 : 0 ≤ P) :
    Rectangle A D (multiplicity X Y v) U V R T B P := by
  have ht0 := zero_le_one.trans ht
  rcases A.eq_empty_or_nonempty with hA | ⟨a,ha⟩
  · subst A
    constructor
    · rw [sum_empty]
      positivity
    · simp
    · intro c _
      rw [sum_empty]
      positivity
    · simp
  rcases D.eq_empty_or_nonempty with hD | ⟨c,hc⟩
  · subst D
    constructor
    · simp only [sum_empty, sum_const_zero]
      positivity
    · intro x _
      rw [sum_empty]
      positivity
    · simp
    · simp
  have h (x : α) (hx' : x ∈ A) (y : β) (hy' : y ∈ D) :=
    (H x hx' y hy').some.counts v hb hp ht hB hP
  exact rectangle_of_counts v hx hy (h a ha c hc).1
    (fun x hx' ↦ (h x hx' c hc).2.1) (fun y hy' ↦ (h a ha y hy').2.2.1)
    (fun x hx' y hy' ↦ (h x hx' y hy').2.2.2)

end Erdos66.Remote
end
end
end F181
section F182


/-! The far part of the full tail. An input layout specifies the
dyadic scale separations, the actual digit positions in each rectangle,
and the test on the lowest digit. Its data do not depend on a target n. -/

section

open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

inductive Lowest (Y : Finset ℕ) (Z : ℕ) (P : ℝ) : Prop where
  | free {q a : ℕ} (hq : 0 < q) (hz : Z ≤ q) (hy : ∀ y ∈ Y, y % q = a) : Lowest Y Z P
  | tested {q M : ℕ} {D : Finset ℕ} {H T : ℝ}
      (hq : 0 < q) (hz : Z ≤ M) (hm : (M : ℝ) ≤ √(q : ℝ))
      (hy : ∀ y ∈ Y, y % q ∈ D) (ht : 1 ≤ T) (hp : H + 20 ≤ P)
      (hh : CyclicBound q (range M) D (H + 20 * ((M : ℝ) / √(q : ℝ) / T))) :
      Lowest Y Z P

theorem Lowest.count {Y : Finset ℕ} {Z : ℕ} {P : ℝ}
    (h : Lowest Y Z P) (hp : 1 ≤ P) (n : ℕ) :
    ((sumPairs (range Z) Y n).card : ℝ) ≤ P := by
  cases h with
  | free hq hz hy => exact (lowest_free hq hz hy n).trans hp
  | tested hq hz hm hy ht hp' hh => exact (lowest_restricted hq hz hy ht hm hh n).trans hp'

theorem charge_power {R b K : ℝ} {a d : ℕ}
    (hr : 0 ≤ R) (hb : 0 ≤ b) (hb' : b ≤ R^a) (hK : K ≤ R^(2*d)) :
    b^(5*d)*K ≤ R^((5*a+2)*d) := by
  calc
    _ ≤ b^(5*d)*R^(2*d) := mul_le_mul_of_nonneg_left hK (by positivity)
    _ ≤ (R^a)^(5*d)*R^(2*d) := by gcongr
    _ = _ := by rw [← pow_mul, ← pow_add, show a*(5*d)+2*d = (5*a+2)*d by ring]

variable {α β V I J Ω : Type*} {A : BipartiteLabels α β V} {p : V → ℝ}
    {s : ℝ} {X : α → Finset ℕ} {Y : β → Finset ℕ} {Z : ℕ} {L h ε : ℝ} {a d : ℕ}

/-- The costs b and r are the coarse and fine bounds for one position.
There are at most 5 d positions, including the entire top. -/
structure Layout (D : DyadicBlocks A p s I J) (X : α → Finset ℕ) (Y : β → Finset ℕ)
    (Z : ℕ) (L h : ℝ) (a d : ℕ) where
  b : ℝ
  r : ℝ
  T : ℝ
  steps : 0 < d
  slow : (d : ℝ) ≤ log (log L)
  many_old : (D.older.card : ℝ) ≤ L^2
  many_new : (D.later.card : ℝ) ≤ L^2
  sampling : s ≤ L^2
  old_free : ∀ i ∈ D.older, exp (4*h^80/(9*d)) ≤ D.u i
  new_free : ∀ j ∈ D.later, exp (L/(4*d)) ≤ D.v j
  gap : ∀ i ∈ D.older, ∀ j ∈ D.later, D.gap i j ≤ exp (-(L/(4*d)))
  coarse : b ∈ Set.Icc 1 (L^a)
  fine : 1 ≤ r
  fine_hi : 2*r ≤ (log L)^a
  hash : exp (h^96) ≤ T
  dx : Set.PairwiseDisjoint (A.left : Set α) X
  dy : Set.PairwiseDisjoint (A.right : Set β) Y
  align : ∀ i ∈ D.older, ∀ j ∈ D.later,
    Positioned (D.left i) (D.right j) X Y (D.u i) (D.v j) (D.gap i j)
      T b r ((log L)^(2*d)) d
  tiny : (Z : ℝ) ≤ exp (h^80)
  low : ∀ c ∈ A.right, Lowest (Y c) Z r

namespace Layout

variable {D : DyadicBlocks A p s I J} (E : Layout D X Y Z L h a d)
    (H : LargeScale L h (5*a+2) ε)

include E H

theorem sample_bound {c : β} (hc : c ∈ A.right) : p (A.r c) ≤ exp (-(h^90)) := by
  obtain ⟨j,hj,hc'⟩ := D.right_bands.locate hc
  refine H.sampling E.slow E.steps ((D.p_right j hj c hc').2.trans ?_)
  rw [div_eq_mul_inv, ← Real.sqrt_inv, exp_neg]
  exact mul_le_mul (E.sampling.trans H.quadratic_loss)
    (Real.sqrt_le_sqrt (inv_anti₀ (exp_pos _) (E.new_free j hj))) (Real.sqrt_nonneg _)
    (exp_pos _).le

theorem tables (n : ℕ) : D.tables (multiplicity X Y n) E.T (exp (h^10)) (h^5) := by
  have hL := H.L_pos
  have h1 := H.log_lo
  have hh := H.h_one
  have ht : 1 ≤ E.T := (Real.one_le_exp (by positivity)).trans E.hash
  intro i hi j hj
  refine (E.align i hi j hj).rectangle n
    (fun _ hx _ hy hne ↦ E.dx (D.left_bands.sub hi hx) (D.left_bands.sub hi hy) hne)
    (fun _ hx _ hy hne ↦ E.dy (D.right_bands.sub hj hx) (D.right_bands.sub hj hy) hne)
    E.coarse.1 E.fine ht
    ?_ ?_ (exp_pos _).le (by positivity)
  · exact (charge_power hL.le (zero_le_one.trans E.coarse.1) E.coarse.2
      (pow_le_pow_left₀ (zero_le_one.trans h1) (log_le_self hL.le) _)).trans
        (H.coarse_loss E.slow)
  · exact (charge_power (zero_le_one.trans h1) (by linarith only [E.fine])
      E.fine_hi le_rfl).trans (H.fine_loss E.slow)

theorem tiny_bound {c : β} (hc : c ∈ A.right) (n : ℕ) :
    ((sumPairs (range Z) (Y c) n).card : ℝ) ≤ h^5 := by
  refine ((E.low c hc).count E.fine n).trans ?_
  have ha : a ≤ (5*a+2)*d := by
    calc
      _ ≤ 5*a+2 := by omega
      _ ≤ _ := Nat.le_mul_of_pos_right _ E.steps
  exact ((show E.r ≤ 2*E.r by linarith only [E.fine]).trans E.fine_hi).trans
    ((pow_le_pow_right₀ H.log_lo ha).trans (H.fine_loss E.slow))

/-- For the whole experiment the upper bound counts all targets including
the two endpoints and all earlier bands, with no threshold chosen per n. -/
theorem far {M : Ω → Set ℕ} {C : Ω → Finset V} {samples : Finset Ω} {w : Ω → ℝ}
    {U : Finset V} {t u v : ℕ} (law : SelectionLaw samples w C U p)
    (hU : A.vertices ⊆ U) (hz : Z ≤ t) (ht : t ≤ v)
    (hu : 0 < (u : ℝ)) (hlg : L = log (u : ℝ)) (hv : (↑(2*v : ℕ) : ℝ) ≤ exp (2*L))
    (hl : ∀ ω ∈ samples, ReadLeft A X (C ω) (M ω) Z t)
    (hr : ∀ ω ∈ samples, ReadRight A Y (C ω) (M ω) u v) :
    eventMass samples w (fun ω ↦ ¬∀ n : ℕ,
      conv (cut (memWeight (M ω)) 0 t) (cut (memWeight (M ω)) u v) n ≤ ε * log (u : ℝ))
      ≤ 1 / (u : ℝ)^2 := by
  have he := H.error
  rw [← H.eq] at hv he
  refine far_stage_good law.nonneg hu (H.eq.trans hlg) he ?_
  have hh := H.h_one
  exact D.stage_exponential law hU hz ht hl hr E.dy H.large
    (E.many_old.trans H.quadratic_loss) (E.many_new.trans H.quadratic_loss)
    (E.sampling.trans H.quadratic_loss) ⟨(exp_pos _).le, le_rfl⟩ ⟨by positivity, le_rfl⟩
    (fun i hi ↦ H.old_free E.slow E.steps (E.old_free i hi))
    (fun i hi j hj ↦ H.gap E.slow E.steps (E.gap i hi j hj)) E.hash
    (fun n _ ↦ E.tables H n) (fun n _ _ hc ↦ E.tiny_bound H hc n) (fun _ hc ↦ E.sample_bound H hc)
    E.tiny hv

end Layout
end Erdos66.Remote
end
end
end F182
section F183


/-! Concatenating positions whose old and new words have the same
radix. The word code at the two ends fixes exactly the two fibers. -/

section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

open Digit

def pairing (O N : Word) (a b : ℕ) (hq : N.q = O.q) : Position where
  q := O.q
  pos := O.pos
  old := O.D
  fresh := N.D
  oldFixed := O.fiber a
  freshFixed := N.fiber b
  old_lt := O.lt
  fresh_lt x hx := (N.lt x hx).trans_eq hq
  old_sub := O.fiber_sub a
  fresh_sub := N.fiber_sub b

structure Part where
  pos : Position
  u : ℝ
  f : ℝ
  k : ℝ

structure Part.Checked (b p T : ℝ) (a : Part) : Prop where
  free : 1 ≤ a.u
  fresh : 0 ≤ a.f
  weight : 0 ≤ a.k
  bounds : a.pos.Bounds b p a.k a.u a.f T

def packed (r : ℕ → Part) (n : ℕ) (c d : Bool) :=
  concatenate (fun i ↦ (r i).pos.block c d) n

structure Run (O N : Word) (a z : ℕ) (b p T : ℝ) where
  n : ℕ
  r : ℕ → Part
  eq : N.q = O.q
  valid : ∀ i < n, (r i).Checked b p T
  q : ∀ c d, (packed r n c d).q = O.q
  left : ∀ c d, (packed r n c d).left = if c then O.fiber a else O.D
  right : ∀ c d, (packed r n c d).right = if d then N.fiber z else N.D

theorem packed_congr {n : ℕ} {r t : ℕ → Part} (hr : ∀ i < n, t i = r i) (c d : Bool) :
    packed t n c d = packed r n c d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he := ih (fun i hi ↦ hr i (Nat.lt_succ_of_lt hi))
    unfold packed at he ⊢
    rw [concatenate,concatenate,he,hr n (Nat.lt_succ_self n)]

theorem packed_append (r : ℕ → Part) (n : ℕ) (x : Part) (c d : Bool) :
    packed (Function.update r n x) (n+1) c d = (packed r n c d).join (x.pos.block c d) := by
  have he := packed_congr (r := r) (t := Function.update r n x) (n := n)
    (fun _ hi ↦ Function.update_of_ne (ne_of_lt hi) _ _) c d
  unfold packed at he ⊢
  rw [concatenate,he,Function.update_self]

namespace Run

variable {O N M R : Word} {a z : ℕ} {b p T u f k : ℝ}

def product (E : Run O N a z b p T) (g : Part → ℝ) := ∏ i ∈ range E.n, g (E.r i)

def empty (a z : ℕ) (b p T : ℝ) : Run (Word.free 0) (Word.free 0) a z b p T where
  n := 0
  r := fun _ ↦ ⟨pairing (Word.free 0) (Word.free 0) 0 0 rfl,1,1,1⟩
  eq := rfl
  valid := by simp
  q := by intro c d; rfl
  left := by
    intro c _
    change ({0} : Finset ℕ) = _
    cases c <;> ext <;> simp [Word.mem_fiber,Word.free_D,Word.free_code,Nat.mod_one]
  right := by
    intro _ d
    change ({0} : Finset ℕ) = _
    cases d <;> ext <;> simp [Word.mem_fiber,Word.free_D,Word.free_code,Nat.mod_one]

theorem product_empty (a z : ℕ) (b p T : ℝ) (g : Part → ℝ) :
    (empty a z b p T).product g = 1 := by simp [product,empty]

def append (E : Run O N (a%O.q) (z%N.q) b p T) (he : R.q = M.q)
    (hc : Part.Checked b p T ⟨pairing M R (a/O.q) (z/N.q) he,u,f,k⟩) :
    Run (O.join M) (N.join R) a z b p T where
  n := E.n+1
  r := Function.update E.r E.n ⟨pairing M R (a/O.q) (z/N.q) he,u,f,k⟩
  eq := by rw [Word.join_q,Word.join_q,E.eq,he]
  valid := by
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · rw [Function.update_of_ne h.ne]
      exact E.valid i h
    · rw [Function.update_self]
      exact hc
  q := by
    intro c d
    rw [packed_append,Block.join,Word.join_q]
    dsimp only
    rw [E.q]
    rfl
  left := by
    intro c d
    rw [packed_append,Block.join]
    dsimp only
    rw [E.q,E.left]
    cases c <;> simp [Position.block,pairing,Word.join_D,Word.fiber_join]
  right := by
    intro c d
    rw [packed_append,Block.join]
    dsimp only
    rw [E.q,E.right,← E.eq]
    cases d <;> simp [Position.block,pairing,Word.join_D,Word.fiber_join]

theorem product_append (E : Run O N (a%O.q) (z%N.q) b p T) (he : R.q = M.q)
    (hc : Part.Checked b p T ⟨pairing M R (a/O.q) (z/N.q) he,u,f,k⟩) (g : Part → ℝ) :
    (E.append he hc).product g =
      E.product g * g ⟨pairing M R (a/O.q) (z/N.q) he,u,f,k⟩ := by
  simp only [product,append,prod_range_succ,Function.update_self]
  congr 1
  refine prod_congr rfl fun i hi ↦ ?_
  rw [Function.update_of_ne (mem_range.mp hi).ne]

def align (E : Run O N a z b p T) {X Y X' Y' : Finset ℕ}
    {K U V H : ℝ} {d : ℕ} (hx : X ⊆ O.D) (hy : Y ⊆ N.D)
    (hx' : X' ⊆ O.fiber a) (hy' : Y' ⊆ N.fiber z)
    (hn : E.n ≤ 5*d) (hk : E.product Part.k ≤ K)
    (hu : E.product Part.u = U) (hf : E.product Part.f = V*H) :
    Aligned X Y X' Y' U V H T b p K d where
  n := E.n
  pos := fun i ↦ (E.r i).pos
  u := fun i ↦ (E.r i).u
  f := fun i ↦ (E.r i).f
  k := fun i ↦ (E.r i).k
  length := hn
  free i hi := (E.valid i hi).free
  fresh i hi := (E.valid i hi).fresh
  weight i hi := (E.valid i hi).weight
  old_total := hu
  new_total := hf
  loss := hk
  local_bounds i hi := (E.valid i hi).bounds
  box := by
    intro c d'
    change _ ⊆ (packed E.r E.n c d').left ∧ _ ⊆ (packed E.r E.n c d').right
    rw [E.left,E.right]
    exact ⟨by cases c; exact hx; exact hx',by cases d'; exact hy; exact hy'⟩

end Run
end Erdos66.Remote
end
end
end F183
section F184


/-! One actual lower digit of the later grid. At a reused restriction
flatness suffices. Every other restriction was supplied both the old
projection and the projection with its free bits set to zero. -/

section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

open Digit Grid

theorem flat_cyclic {W : Word} {d : ℕ} (hg : W.tile.Good (precision d) W.cost) :
    CyclicBound W.q W.D W.D (2*W.cost) := by
  intro v hv
  have h := (le_abs_self _).trans (hg.flat v hv)
  have h' := mul_le_mul_of_nonneg_right
    ((precision_lt d).le.trans (by norm_num : (1 : ℝ)/2 ≤ 1)) (zero_le_one.trans hg.lo)
  have he := cyclicPairs_eq_block (W.tile.table W.tile).toBlock (v := v) hv
  change (cyclicPairs W.q W.D W.D v).card = _ at he
  rw [he]
  linarith only [h,h',hg.hi]

variable {O N : Word} {a z d : ℕ} {P : Finset ℕ} {C b p T u k : ℝ}

theorem tested_pairing (hq : N.q = O.q) (h : N.Tested P) (a z : ℕ) :
    (pairing O N a z hq).Tested P N.coarse N.fine (hashSize N.q) := by
  constructor
  · change CyclicBound O.q P N.D (N.coarse * (1 + P.card / √(O.q : ℝ)))
    rw [← hq]
    exact h.full
  · change CyclicBound O.q P (N.fiber z)
      (N.fine + 20*(P.card / √(O.q : ℝ) / hashSize N.q))
    rw [← hq]
    exact h.label z

structure Limits (W : Word) (b p T : ℝ) : Prop where
  sameB : 2*W.cost ≤ b
  sameP : 2*W.cost ≤ p
  coarse : 2*W.coarse ≤ b
  fine : W.fine + 20 ≤ p
  hash : T ≤ hashSize W.q

theorem checked_fixed (hq : N.q = O.q)
    (ho : Earlier O.q O.D P (O.fiber a) d u k) (z : ℕ)
    {δ : ℕ} (hg : N.tile.Good (precision δ) N.cost) (hl : Limits N b p T)
    (ht : 1 ≤ T)
    (h : O = N ∨ N.Tested O.D ∧ N.Tested P) :
    Part.Checked b p T ⟨pairing O N a z hq,u,1,k⟩ := by
  have hu := ho.facts.free_one
  have hk := ho.facts.loss_one
  have hc := zero_le_one.trans (hg.lo.trans hg.hi)
  refine ⟨hu,zero_le_one,zero_le_one.trans hk,?_⟩
  rcases h with rfl | ⟨h1,h2⟩
  · exact Position.unchanged (flat_cyclic hg) (Subset.refl _) (Subset.refl _)
      (by positivity) hl.sameB hl.sameP hk hu le_rfl ht
  · have hn : 0 ≤ N.coarse :=
      mul_nonneg hc (pow_nonneg
        (log_nonneg (by exact_mod_cast Nat.one_le_of_lt N.pos)) _)
    exact Earlier.new_restriction (A := pairing O N a z hq) ho
      (tested_pairing hq h1 a z) (tested_pairing hq h2 a z) hn hl.coarse
      (by unfold Word.fine; positivity) hl.fine ht hl.hash

theorem checked_free (hq : N.q = O.q)
    (ho : Earlier O.q O.D P (O.fiber a) d u k) (hz : (N.fiber z).card ≤ 1)
    (hb : 1 ≤ b) (hp : 1 ≤ p) (ht : 1 ≤ T) :
    Part.Checked b p T ⟨pairing O N a z hq,u,O.q,k⟩ :=
  ⟨ho.facts.free_one,Nat.cast_nonneg _,zero_le_one.trans ho.facts.loss_one,
    Earlier.free_position (A := pairing O N a z hq) ho hb hp ht hz⟩

structure Frame (B : ℕ → ℕ) (A : Library) (i j y : ℕ) (C b p T : ℝ) : Prop where
  prepared : Prepared B A
  order : i ≤ j
  low : (schedule B i).m ≤ y
  cost : (schedule B i).CostLimit A C
  c_one : 1 ≤ C
  b_one : 1 ≤ b
  p_one : 1 ≤ p
  t_one : 1 ≤ T
  size : ∀ x w, (schedule B j).Slot x w → i < w^2 ∧ y < w^2
  limits : ∀ x w, (schedule B j).Slot x w → Limits (A x w) b p T

namespace Frame

variable {B : ℕ → ℕ} {A : Library} {i j y x w : ℕ} (H : Frame B A i j y C b p T)

include H

theorem slot (h : (schedule B j).Slot x w)
    (ha : a ∈ ((schedule B i).slice A y x w).D)
    (hz : z ∈ ((schedule B j).full A x w).D) :
    let g := schedule B i
    let r := schedule B j
    let O := g.slice A y x w
    let N := r.full A x w
    ∃ (e : ℕ) (k : ℝ) (he : N.q = O.q),
      e*g.l ≤ min g.m (x+w) - min g.m x ∧ k ≤ C^e ∧
      Part.Checked b p T ⟨pairing O N a z he,g.freeCount y x w,r.freeCount r.m x w,k⟩ := by
  obtain ⟨hx,hx'⟩ := earlier_edges H.order h
  have hi := valid B i
  have hj := valid B j
  have hq := slice_radix hi H.prepared.radix y hx hx'
  have hq' := full_radix hj H.prepared.radix h.start_edge h.end_edge
  obtain ⟨d,e,k,he,hk,ho⟩ := projected hi H.prepared.radix H.low H.c_one H.cost hx hx' a ha
  dsimp only
  rcases h.cases with hr | ⟨hx₀,hw⟩
  · rw [hr.freeCount_eq le_rfl,Nat.cast_one,hr.full A hj]
    rw [hr.full A hj] at hq'
    refine ⟨e,k,hq'.trans hq.symm,he,hk,?_⟩
    refine checked_fixed _ ho z (H.prepared.stage_core h) (H.limits x w h) H.t_one ?_
    by_cases hr' : (schedule B i).Restricted x w
    · exact Or.inl (hr'.word A hi y)
    · have hb := (valid_delay B j).2.trans (h.range hj).1
      obtain ⟨hi',hy⟩ := H.size x w h
      exact Or.inr ⟨H.prepared.test_earlier hb hi' hy hx hx' hr',
        H.prepared.test_earlier hb hi' (Nat.zero_lt_of_lt hy) hx hx' hr'⟩
  · have hr : (schedule B j).Released x w :=
      Or.inr ⟨hx₀.ge, by rw [hx₀,hw]; exact le_rfl⟩
    have hm := h.end_le
    have hfree : (schedule B j).freeCount (schedule B j).m x w = 2^w := by
      rw [hr.freeCount_eq le_rfl,min_eq_left (by omega)]
    have hz' := hr.full_fiber A hj hz
    rw [hfree.trans hq.symm]
    refine ⟨e,k,hq'.trans hq.symm,he,hk,?_⟩
    exact checked_free (hq'.trans hq.symm) ho (by rw [hz',card_singleton]) H.b_one H.p_one H.t_one

end Frame
end Erdos66.Remote
end
end
end F184
section F185


/-! From low to high, append the slots of the actual later grid. Two
integer counters bound the number of appended positions and the charges
for earlier restrictions, independently of the age of the old stage. -/

section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

open Grid

def LowerRuns (g r : Grid) (A : Library) (y : ℕ) (C b p T : ℝ) (x : ℕ) : Prop :=
  ∀ a ∈ (g.slice A y 0 x).D, ∀ z ∈ (r.full A 0 x).D,
  ∃ E : Run (g.slice A y 0 x) (r.full A 0 x) a z b p T,
    E.n * r.l ≤ x ∧
    E.product Part.u = g.freeCount y 0 x ∧
    E.product Part.f = r.freeCount r.m 0 x ∧
    ∃ e : ℕ, e*g.l ≤ min g.m x ∧ E.product Part.k ≤ C^e

variable {B : ℕ → ℕ} {A : Library} {i j x w y : ℕ} {C b p T : ℝ}

theorem lower_empty (g r : Grid) (A : Library) (y : ℕ) (C b p T : ℝ) :
    LowerRuns g r A y C b p T 0 := by
  intro a _ z _
  rw [slice_zero,full_zero]
  refine ⟨Run.empty a z b p T,?_,?_,?_,0,?_,?_⟩
  · exact Nat.zero_mul r.l |>.le
  · simp [Run.product_empty,freeCount]
  · simp [Run.product_empty,freeCount]
  · simp
  · simp [Run.product_empty]

namespace Frame

variable (H : Frame B A i j y C b p T)
include H

theorem extend (h : (schedule B j).Slot x w)
    (h0 : LowerRuns (schedule B i) (schedule B j) A y C b p T x) :
    LowerRuns (schedule B i) (schedule B j) A y C b p T (x+w) := by
  unfold LowerRuns
  rw [slice_add,full_add,freeCount_add,freeCount_add,zero_add,Nat.cast_mul,Nat.cast_mul]
  intro a ha z hz
  rw [Word.join_mem] at ha hz
  obtain ⟨D,hn,hu,hf,e,he,hk⟩ := h0 _ ha.1 _ hz.1
  obtain ⟨e',k,hq,he',hk',hc⟩ := H.slot h ha.2 hz.2
  refine ⟨D.append hq hc,?_,?_,?_,e+e',?_,?_⟩
  · change (D.n+1)*(schedule B j).l ≤ x+w
    rw [Nat.succ_mul]
    exact Nat.add_le_add hn (h.range (valid B j)).1
  · rw [Run.product_append,hu]
  · rw [Run.product_append,hf]
  · rw [add_mul]
    omega
  · rw [Run.product_append,pow_add]
    exact mul_le_mul hk hk' hc.weight (pow_nonneg (zero_le_one.trans H.c_one) _)

theorem finish {x : ℕ} (hx : (schedule B j).Edge x) (hx' : x ≤ (schedule B j).m)
    (h0 : LowerRuns (schedule B i) (schedule B j) A y C b p T x) :
    LowerRuns (schedule B i) (schedule B j) A y C b p T (schedule B j).m := by
  rcases hx'.eq_or_lt with h | h
  · exact h ▸ h0
  obtain ⟨w,hw⟩ := hx.begins (valid B j) h
  exact finish hw.end_edge hw.end_le (H.extend hw h0)
termination_by (schedule B j).m - x
decreasing_by
  have := (valid B j).l_pos.trans_le (hw.range (valid B j)).1
  omega

theorem lower : LowerRuns (schedule B i) (schedule B j) A y C b p T (schedule B j).m :=
  H.finish (edge_zero _) (Nat.zero_le _) (lower_empty _ _ _ _ _ _ _ _)

end Frame

theorem cost_count {g : Grid} (v : g.Valid) {e : ℕ} (he : e*g.l ≤ g.m) : e ≤ 4*g.d := by
  have h1 : g.m ≤ 2*g.d*g.h := (Nat.le_add_right _ _).trans g.m_hi
  have h2 := he.trans (h1.trans (Nat.mul_le_mul_left _ v.h_le))
  rw [show 2*g.d*(2*g.l)=4*g.d*g.l by ring] at h2
  exact Nat.le_of_mul_le_mul_right h2 v.l_pos

theorem cost_product {g r : Grid} (v : g.Valid) (hd : g.d ≤ r.d) {e : ℕ}
    (he : e*g.l ≤ g.m) {L : ℝ} (hl : 1 ≤ log L) :
    (√(log L))^e ≤ (log L)^(2*r.d) := by
  calc
    _ ≤ (√(log L))^(4*r.d) := pow_le_pow_right₀ (one_le_sqrt.mpr hl)
      ((cost_count v he).trans (Nat.mul_le_mul_left 4 hd))
    _ = _ := by
      rw [show 4*r.d=2*(2*r.d) by omega,pow_mul,sq_sqrt (zero_le_one.trans hl)]

end Erdos66.Remote
end
end
end F185
section F186


/-! The last position is the entire later top. Its charged radius is
2^(y−m), even when the earlier interval ends below the top. -/

section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

open Grid

def freeStrings (g : Grid) (y : ℕ) := (2:ℝ)^(g.freeBits y)

def topRatio (r : Grid) (y z : ℕ) := (2:ℝ)^(y-r.m) / (2:ℝ)^(z-r.m)

theorem freeStrings_pos (g : Grid) (y : ℕ) : 0 < freeStrings g y := by
  unfold freeStrings
  positivity

variable {g r : Grid} {B : ℕ → ℕ} {A : Library} {i j y z t a u : ℕ}
    {b p T L : ℝ}

theorem top_free (hr : g.m ≤ r.m) (hy : g.m ≤ y) (ht : y ≤ r.m+t) :
    g.freeCount y r.m t = 2^(y-r.m) := by
  rw [Released.freeCount_eq (g := g) (Or.inl hr) hy,min_eq_right (by omega)]

theorem old_free_total (hr : g.m ≤ r.m) (hy : g.m ≤ y) (ht : y ≤ r.m+t) :
    (g.freeCount y 0 r.m : ℝ) * (↑(2^(y-r.m) : ℕ) : ℝ) = freeStrings g y := by
  have h := g.freeCount_add y 0 r.m t
  rw [zero_add] at h
  rw [← top_free hr hy ht,← Nat.cast_mul,← h]
  simp [freeCount,freeStrings,min_eq_left ht,freeBits]

theorem later_free_total (r : Grid) (y t : ℕ) :
    (r.freeCount r.m 0 r.m : ℝ) * (↑(2^(y-r.m) : ℕ) : ℝ) =
      freeStrings r (r.m+t) * topRatio r y (r.m+t) := by
  have h0 : r.freeBits 0 = 0 := by simp [freeBits]
  rw [freeStrings,topRatio,freeCount,zero_add,min_self,_root_.min_zero,h0,Nat.sub_zero,freeBits_m,
    freeBits_top r (Nat.le_add_right _ _),Nat.add_sub_cancel_left,pow_add,
    Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem checked_top (A : Library) (vg : g.Valid) (vr : r.Valid)
    (hr : g.m ≤ r.m) (hy : g.m ≤ y) (ht : y ≤ r.m+t)
    (hb : 1 ≤ b) (hp : 1 ≤ p) (hT : 1 ≤ T)
    (ha : a ∈ (g.slice A y r.m t).D) (hu : u ∈ (r.full A r.m t).D) :
    let O := g.slice A y r.m t
    let N := r.full A r.m t
    ∃ he : N.q = O.q, Part.Checked b p T
      ⟨pairing O N a u he,↑(2^(y-r.m) : ℕ),↑(2^(y-r.m) : ℕ),1⟩ := by
  have hg : g.Released r.m t := Or.inl hr
  have hn : r.Released r.m t := Or.inl le_rfl
  have hq := (hn.radix A vr (r.m+t)).trans (hg.radix A vg y).symm
  have he : (r.full A r.m t).q = (g.slice A y r.m t).q := hq
  have hpos : 0 < 2^(y-r.m) := by positivity
  have ho : (g.slice A y r.m t).D ⊆ range (2^(y-r.m)) := by
    rw [hg.slice_D A vg hy,top_free hr hy ht]
  have h1 : (1:ℝ) ≤ (↑(2^(y-r.m) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_of_lt hpos
  refine ⟨he,h1,Nat.cast_nonneg _,zero_le_one,?_⟩
  exact top_position (A := pairing _ _ a u he) hpos ho
    (by change ((g.slice A y r.m t).fiber a).card ≤ 1; rw [hg.slice_fiber A vg ha,card_singleton])
    (by change ((r.full A r.m t).fiber u).card ≤ 1; rw [hn.full_fiber A vr hu,card_singleton])
    hb hp hT

def CompleteRun (g r : Grid) (A : Library) (y z : ℕ) (L b p T : ℝ) : Prop :=
  ∀ a ∈ (g.slice A y 0 z).D, ∀ u ∈ (r.full A 0 z).D,
  ∃ E : Run (g.slice A y 0 z) (r.full A 0 z) a u b p T,
    E.n ≤ 5*r.d ∧ E.product Part.k ≤ (log L)^(2*r.d) ∧
    E.product Part.u = freeStrings g y ∧
    E.product Part.f = freeStrings r z * topRatio r y z

theorem Frame.complete (H : Frame B A i j y (√(log L)) b p T) (hl : 1 ≤ log L)
    (hy : y ≤ z) (hz : (schedule B j).m ≤ z) :
    CompleteRun (schedule B i) (schedule B j) A y z L b p T := by
  have hr : (schedule B i).m ≤ (schedule B j).m := (strict_m B).monotone H.order
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hz
  unfold CompleteRun
  rw [slice_add,full_add,zero_add]
  intro a ha u hu
  rw [Word.join_mem] at ha hu
  obtain ⟨E,hn,ho,hn',e,he,hk⟩ := H.lower _ ha.1 _ hu.1
  obtain ⟨heq,hc⟩ := checked_top A (valid B i) (valid B j) hr H.low hy H.b_one H.p_one
    H.t_one ha.2 hu.2
  refine ⟨E.append heq hc,?_,?_,?_,?_⟩
  · change E.n+1 ≤ 5*(schedule B j).d
    have hd := (schedule B j).d_pos
    have := cost_count (valid B j) hn
    omega
  · rw [Run.product_append]
    change E.product Part.k * 1 ≤ _
    rw [mul_one]
    exact hk.trans (cost_product (valid B i) (mono_d B H.order)
      (he.trans (min_le_left _ _)) hl)
  · rw [Run.product_append,ho]
    exact old_free_total hr H.low hy
  · rw [Run.product_append,hn']
    exact later_free_total _ _ _

end Erdos66.Remote
end
end
end F186
section F187


/-! The dyadic band has upper endpoint 2^y. Encoding changes only
the lower digits. Consequently the variable and every point in its
fiber belong to one band, even at the first column. -/

section

open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

open Grid Experiment

def dyad (y : ℕ) : Finset ℕ := Ico (2^(y-1)) (2^y)

def Spans (B : ℕ → ℕ) (i y : ℕ) : Prop := bits B i < y ∧ y ≤ bits B (i+1)

def labels (B : ℕ → ℕ) (A : Library) (d : ℕ × ℕ) : Finset V :=
  let W := word B A d.1
  ((dyad d.2).filter fun x ↦ x % W.q ∈ W.D).image fun x ↦ (d.1,W.encode x)

def classSet (B : ℕ → ℕ) (A : Library) (v : V) : Finset ℕ :=
  let W := word B A v.1
  (Ico (X B v.1) (X B (v.1+1))).filter fun x ↦ x % W.q ∈ W.D ∧ W.encode x = v.2

variable {B : ℕ → ℕ} {A : Library} {i j y z n : ℕ} {v : V}

theorem dyad_unique (hy : n ∈ dyad y) (hz : n ∈ dyad z) : y = z := by
  obtain ⟨hy1,hy2⟩ := mem_Ico.mp hy
  obtain ⟨hz1,hz2⟩ := mem_Ico.mp hz
  have h1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hy1.trans_lt hz2)
  have h2 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hz1.trans_lt hy2)
  omega

theorem power_div {W : Word} {m : ℕ} (hq : W.q = 2^m) (hm : m ≤ y) (n : ℕ) :
    n / W.q < 2^(y-m) ↔ n < 2^y := by
  rw [Nat.div_lt_iff_lt_mul W.pos,hq,← pow_add,Nat.sub_add_cancel hm]

theorem encode_lt {W : Word} {m : ℕ} (hq : W.q = 2^m) (hm : m ≤ y) (n : ℕ) :
    W.encode n < 2^y ↔ n < 2^y := by
  rw [← power_div hq hm,Word.encode_div,power_div hq hm]

theorem encode_dyad {W : Word} {m : ℕ} (hq : W.q = 2^m) (hm : m < y) (n : ℕ) :
    W.encode n ∈ dyad y ↔ n ∈ dyad y := by
  have hl := not_congr (encode_lt hq (show m ≤ y-1 by omega) n)
  rw [not_lt,not_lt] at hl
  rw [dyad,mem_Ico,mem_Ico,hl,encode_lt hq hm.le]

theorem Spans.lower (h : Spans B i y) : (schedule B i).m < y :=
  lt_of_le_of_lt ((Nat.le_add_right _ _).trans (m_bounds B i).1) h.1

theorem Spans.stage (h : Spans B i y) (hn : n ∈ dyad y) :
    X B i ≤ n ∧ n < X B (i+1) := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hn
  exact ⟨(Nat.pow_le_pow_right (by decide) (Nat.le_sub_one_of_lt h.1)).trans h₁,
    h₂.trans_le (Nat.pow_le_pow_right (by decide) h.2)⟩

theorem mem_labels :
    v ∈ labels B A (i,y) ↔ v.1 = i ∧
      ∃ n ∈ dyad y, n % (word B A i).q ∈ (word B A i).D ∧ (word B A i).encode n = v.2 := by
  constructor
  · intro hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact ⟨rfl,x,(mem_filter.mp hx).1,(mem_filter.mp hx).2,rfl⟩
  · rintro ⟨he,x,hx,hm,hc⟩
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hm⟩,Prod.ext he.symm hc⟩

theorem mem_class :
    n ∈ classSet B A v ↔ (X B v.1 ≤ n ∧ n < X B (v.1+1)) ∧
      n % (word B A v.1).q ∈ (word B A v.1).D ∧ (word B A v.1).encode n = v.2 := by
  simp only [classSet,mem_filter,mem_Ico]

theorem class_disjoint (B : ℕ → ℕ) (A : Library) (T : Finset V) :
    Set.PairwiseDisjoint (T : Set V) (classSet B A) := by
  intro v _ u _ hne
  refine disjoint_left.mpr fun n hv hu ↦ hne ?_
  obtain ⟨⟨hv,hv'⟩,_,hc⟩ := mem_class.mp hv
  obtain ⟨⟨hu,hu'⟩,_,hc'⟩ := mem_class.mp hu
  have h₁ := (strict_X B).lt_iff_lt.mp (hv.trans_lt hu')
  have h₂ := (strict_X B).lt_iff_lt.mp (hu.trans_lt hv')
  have he : v.1 = u.1 := by omega
  rw [he] at hc
  exact Prod.ext he (hc.symm.trans hc')

theorem label_dyad (hA : Prepared B A) (hs : Spans B i y) (hv : v ∈ labels B A (i,y)) :
    v.1 = i ∧ v.2 ∈ dyad y := by
  obtain ⟨he,n,hn,_,hc⟩ := mem_labels.mp hv
  exact ⟨he,hc ▸ (encode_dyad (radix hA i) hs.lower n).mpr hn⟩

theorem class_in_dyad (hA : Prepared B A) (hs : Spans B i y) (hv : v ∈ labels B A (i,y))
    (hn : n ∈ classSet B A v) : n ∈ dyad y := by
  obtain ⟨he,hd⟩ := label_dyad hA hs hv
  have hc := (mem_class.mp hn).2.2
  rw [he] at hc
  exact (encode_dyad (radix hA i) hs.lower n).mp (hc.symm ▸ hd)

theorem labels_bands (hA : Prepared B A) {T : Finset (ℕ × ℕ)}
    (hs : ∀ d ∈ T, Spans B d.1 d.2) : Bands (T.biUnion (labels B A)) T (labels B A) := by
  refine ⟨?_,?_⟩
  · ext v
    simp only [mem_biUnion]
  intro d hd e he hne
  refine disjoint_left.mpr fun v hv hv' ↦ hne ?_
  obtain ⟨h₁,h₂⟩ := label_dyad hA (hs d hd) hv
  obtain ⟨h₃,h₄⟩ := label_dyad hA (hs e he) hv'
  exact Prod.ext (h₁.symm.trans h₃) (dyad_unique h₂ h₄)

theorem band_member (hs : Spans B i y) (hn : n ∈ dyad y)
    (hm : n % (word B A i).q ∈ (word B A i).D) :
    (i,(word B A i).encode n) ∈ labels B A (i,y) ∧
    n ∈ classSet B A (i,(word B A i).encode n) :=
  ⟨mem_labels.mpr ⟨rfl,n,hn,hm,rfl⟩,mem_class.mpr ⟨hs.stage hn,hm,rfl⟩⟩

end Erdos66.Remote
end
end
end F187
section F188


/-! Enlarge each actual dyadic band to a whole word, padding the old
top with zero bits. Its encoded fiber is preserved by this operation. -/

section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

open Grid Experiment

variable {B : ℕ → ℕ} {A : Library} {i j y z n : ℕ} {g : Grid} {b p T l : ℝ}

theorem slice_formula (A : Library) (h : g.Valid) (hy : g.m ≤ y) (hz : y ≤ z) :
    g.slice A y 0 z =
      (g.lower A).join ((Word.free (y-g.m)).join (Word.frozen (z-y))) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (hy.trans hz)
  have hr : g.Released g.m t := Or.inl le_rfl
  have he : g.slice A y 0 g.m = g.lower A := (full_eq g A (by omega)).symm
  rw [slice_add,zero_add,he,hr.clip A h y,min_eq_right (by omega),
    show t-(y-g.m)=g.m+t-y by omega]

theorem slice_reads (h : g.Valid) (ha : Radices A) (hy : g.m ≤ y) (hz : y ≤ z)
    (hn : n < 2^y) (hm : n % (g.lower A).q ∈ (g.lower A).D) :
    n ∈ (g.slice A y 0 z).D ∧ (g.slice A y 0 z).code n = (g.lower A).encode n := by
  have hq := lower_radix h ha
  have hd := (power_div hq hy n).mpr hn
  have hz' : n / (g.lower A).q < 2^(y-g.m+(z-y)) := hd.trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  rw [slice_formula A h hy hz, Word.join_mem,Word.free_frozen_D,mem_range, Word.join_code,
    Word.free_frozen_code,Nat.mod_eq_of_lt hz']
  exact ⟨⟨hm,hd⟩,rfl⟩

structure Enclosed (B : ℕ → ℕ) (A : Library) (i y : ℕ) (D : Word) : Prop where
  all : (labels B A (i,y)).biUnion (classSet B A) ⊆ D.D
  point : ∀ v ∈ labels B A (i,y), ∃ a ∈ D.D, classSet B A v ⊆ D.fiber a

theorem enclosed (hA : Prepared B A) (hs : Spans B i y) (hz : y ≤ z) :
    Enclosed B A i y ((schedule B i).slice A y 0 z) := by
  let D := (schedule B i).slice A y 0 z
  have hread (v : V) (hv : v ∈ labels B A (i,y)) (x : ℕ) (hx : x ∈ classSet B A v) :
      x ∈ D.D ∧ D.code x = v.2 := by
    have hdy := class_in_dyad hA hs hv hx
    obtain ⟨_,hm,hc⟩ := mem_class.mp hx
    rw [(mem_labels.mp hv).1] at hm hc
    obtain ⟨h1,h2⟩ := slice_reads (valid B i) hA.radix hs.lower.le hz (mem_Ico.mp hdy).2 hm
    exact ⟨h1,h2.trans hc⟩
  constructor
  · intro x hx
    obtain ⟨v,hv,hx⟩ := mem_biUnion.mp hx
    exact (hread v hv x hx).1
  · intro v hv
    obtain ⟨he,x,hx,hm,hc⟩ := mem_labels.mp hv
    have hmem : x ∈ classSet B A v := by
      rw [mem_class,he]
      exact ⟨hs.stage hx,hm,hc⟩
    obtain ⟨h1,h2⟩ := hread v hv x hmem
    refine ⟨x,h1,?_⟩
    intro n hn
    obtain ⟨h3,h4⟩ := hread v hv n hn
    exact (D.mem_fiber x n).mpr ⟨h3,h4.trans h2.symm⟩

theorem Frame.positioned (H : Frame B A i j y (√(log l)) b p T)
    (hl : 1 ≤ log l) (h₁ : Spans B i y) (h₂ : Spans B j z) (hy : y ≤ z) :
    Positioned (labels B A (i,y)) (labels B A (j,z)) (classSet B A) (classSet B A)
      (freeStrings (schedule B i) y) (freeStrings (schedule B j) z)
      (topRatio (schedule B j) y z) T b p ((log l)^(2*(schedule B j).d)) (schedule B j).d := by
  have hx := enclosed H.prepared h₁ hy
  have hz : Enclosed B A j z ((schedule B j).full A 0 z) := by
    rw [full,zero_add]
    exact enclosed H.prepared h₂ le_rfl
  intro a ha u hu
  obtain ⟨m,hm,hm'⟩ := hx.point a ha
  obtain ⟨n,hn,hn'⟩ := hz.point u hu
  obtain ⟨E,hnE,hk,ht,hf⟩ := H.complete hl hy h₂.lower.le m hm n hn
  exact ⟨E.align hx.all hz.all hm' hn' hnE hk ht hf⟩

end Erdos66.Remote
end
end
end F188
section F189


/-! Splitting the actual finite experiment into a bipartite graph.
The left side contains every earlier stage before the omitted neighbor.
Only the segment below the prescribed binary cutoff is handled separately. -/

section

open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

open Grid Experiment

def oldBands (B : ℕ → ℕ) (j k : ℕ) : Finset (ℕ × ℕ) :=
  ((range j) ×ˢ (range (bits B j + 1))).filter
    fun d ↦ d.1 + 2 ≤ j ∧ Spans B d.1 d.2 ∧ k < d.2

def newBands (B : ℕ → ℕ) (j : ℕ) : Finset (ℕ × ℕ) :=
  (Ioc (bits B j) (bits B (j+1))).image fun z ↦ (j,z)

variable {B : ℕ → ℕ} {A : Library} {i j k y n N : ℕ} {v : V}

theorem mem_old :
    (i,y) ∈ oldBands B j k ↔ i + 2 ≤ j ∧ Spans B i y ∧ k < y := by
  refine ⟨fun h ↦ (mem_filter.mp h).2, fun h ↦ mem_filter.mpr ⟨?_,h⟩⟩
  have hi := h.1
  exact mk_mem_product (mem_range.mpr (by omega)) (mem_range.mpr (Nat.lt_succ_of_le
    (h.2.1.2.trans ((strict_bits B).monotone (by omega)))))

theorem mem_new :
    (i,y) ∈ newBands B j ↔ i = j ∧ Spans B i y := by
  constructor
  · intro h
    obtain ⟨z,hz,hz'⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hz'
    exact ⟨rfl,mem_Ioc.mp hz⟩
  · rintro ⟨rfl,h⟩
    exact mem_image.mpr ⟨y,mem_Ioc.mpr h,rfl⟩

def network (B : ℕ → ℕ) (A : Library) (j k : ℕ) : BipartiteLabels V V V where
  left := (oldBands B j k).biUnion (labels B A)
  right := (newBands B j).biUnion (labels B A)
  l := id
  r := id
  l_inj := Set.injOn_id _
  r_inj := Set.injOn_id _
  sep := by
    intro v hv u hu he
    change v = u at he
    subst u
    obtain ⟨⟨i,y⟩,hd,hv⟩ := mem_biUnion.mp hv
    obtain ⟨⟨i',y'⟩,hd',hu⟩ := mem_biUnion.mp hu
    have h₁ := (mem_old.mp hd).1
    have h₂ := (mem_new.mp hd').1
    have h₃ := (mem_labels.mp hv).1.symm.trans (mem_labels.mp hu).1
    omega

theorem vertices_subset {α β γ : Type*} (D : BipartiteLabels α β γ) {S : Finset γ}
    (hl : ∀ x ∈ D.left, D.l x ∈ S) (hr : ∀ y ∈ D.right, D.r y ∈ S) : D.vertices ⊆ S := by
  intro v hv
  rcases mem_union.mp hv with h | h
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    exact hl u hu
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    exact hr u hu

theorem network_vertices (hA : Prepared B A) (hj : j < N+2) (k : ℕ) :
    (network B A j k).vertices ⊆ S B N := by
  have hh : ∀ i y, i ≤ j → Spans B i y → ∀ v ∈ labels B A (i,y), v ∈ S B N := by
    intro i y hi hs v hv
    obtain ⟨he,hd⟩ := label_dyad hA hs hv
    change (v.1,v.2) ∈ S B N
    rw [he]
    exact (mem_S B).mpr ⟨hi.trans_lt hj,hs.stage hd⟩
  apply vertices_subset
  · intro u hu
    obtain ⟨⟨i,y⟩,hd,hu⟩ := mem_biUnion.mp hu
    obtain ⟨hi,hs,_⟩ := mem_old.mp hd
    exact hh i y (by omega) hs u hu
  · intro u hu
    obtain ⟨⟨i,y⟩,hd,hu'⟩ := mem_biUnion.mp hu
    obtain ⟨he,hs⟩ := mem_new.mp hd
    exact hh i y he.le hs u hu'

theorem find_band (hl : X B i ≤ n) (hu : n < X B (i+1)) :
    ∃ y, Spans B i y ∧ n ∈ dyad y := by
  have hh : ∃ y : ℕ, n < 2^y := ⟨n,Nat.lt_two_pow_self⟩
  let y := Nat.find hh
  have hy : n < 2^y := Nat.find_spec hh
  have hx := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (show 2^(bits B i) < 2^y from hl.trans_lt hy)
  refine ⟨y,⟨hx,Nat.find_min' hh hu⟩,mem_Ico.mpr ⟨?_,hy⟩⟩
  exact le_of_not_gt (Nat.find_min hh (show y-1 < y by omega))

theorem network_left (B : ℕ → ℕ) (A : Library) (j k : ℕ) (C : Finset V) :
    ReadLeft (network B A (j+1) k) (classSet B A) C (selected B A C) (2^k) (X B j) := by
  rintro n ⟨i,hl,hu,hm,hc⟩ hn hn'
  obtain ⟨y,hs,hd⟩ := find_band hl hu
  have hi := (strict_X B).lt_iff_lt.mp (hl.trans_lt hn')
  have hk := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (hn.trans_lt (mem_Ico.mp hd).2)
  obtain ⟨hv,hx⟩ := band_member hs hd hm
  exact ⟨_,mem_biUnion.mpr ⟨(i,y),mem_old.mpr ⟨by omega,hs,hk⟩,hv⟩,hx,hc⟩

theorem network_right (B : ℕ → ℕ) (A : Library) (j k : ℕ) (C : Finset V) :
    ReadRight (network B A j k) (classSet B A) C (selected B A C) (X B j) (X B (j+1)) := by
  intro n hn hl hu
  obtain ⟨hm,hc⟩ := (selected_iff B A hl hu).mp hn
  obtain ⟨y,hs,hd⟩ := find_band hl hu
  obtain ⟨hv,hx⟩ := band_member hs hd hm
  exact ⟨_,mem_biUnion.mpr ⟨(j,y),mem_new.mpr ⟨rfl,hs⟩,hv⟩,hx,hc⟩

end Erdos66.Remote
end
end
end F189
section F190


/-! The binary band cutoff and both counts share the same logarithm.
All estimates include the last possible dyadic endpoint. -/

section

open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

open Grid

variable {B : ℕ → ℕ} {i j k y z : ℕ} {h ε : ℝ}

theorem step_ge (B : ℕ → ℕ) (j : ℕ) :
    8 ≤ (schedule B (j+2)).h ∧ 8*(schedule B (j+2)).h ≤ bits B j :=
  ⟨(valid B _).big.trans (valid B _).d_le,
    (Nat.mul_le_mul_right _ (valid B (j+2)).big).trans (schedule B (j+2)).m_lo⟩

theorem step_le (B : ℕ → ℕ) (j : ℕ) : bits B (j+1) + 1 ≤ 2*bits B j := by
  obtain ⟨ha,hb⟩ := step_ge B j
  rw [bits_step]
  omega

theorem steps_le (B : ℕ → ℕ) (j : ℕ) : 8*j ≤ bits B j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    rw [bits_step]
    have := (step_ge B j).1
    omega

theorem double_log (B : ℕ → ℕ) (j : ℕ) : (bits B j : ℝ) ≤ 2*L B j := by
  rw [L,log_X]
  linarith only [mul_le_mul_of_nonneg_left log_two_lower (Nat.cast_nonneg (α := ℝ) (bits B j))]

theorem many_old (B : ℕ → ℕ) (j k : ℕ) : ((oldBands B j k).card : ℝ) ≤ (L B j)^2 := by
  obtain ⟨ha,hb⟩ := step_ge B j
  have hb' : bits B j+1 ≤ 2*bits B j := by omega
  have hn : (oldBands B j k).card ≤ j*(bits B j+1) :=
    (card_filter_le _ _).trans_eq (by rw [card_product,card_range,card_range])
  have hh : (j:ℝ) ≤ L B j/4 := by
    have ht : 8*(j:ℝ) ≤ bits B j := by exact_mod_cast steps_le B j
    linarith only [ht,double_log B j]
  have hy : (bits B j:ℝ)+1 ≤ 4*L B j := by
    have ht : (bits B j:ℝ)+1 ≤ 2*(bits B j:ℝ) := by exact_mod_cast hb'
    linarith only [ht,double_log B j]
  refine (Nat.cast_le.mpr hn).trans ?_
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  exact (mul_le_mul hh hy (by positivity) ((Nat.cast_nonneg _).trans hh)).trans_eq (by ring)

theorem many_new (B : ℕ → ℕ) (j : ℕ) : ((newBands B j).card : ℝ) ≤ (L B j)^2 := by
  obtain ⟨ha,hb⟩ := step_ge B j
  have hn : (newBands B j).card ≤ (schedule B (j+2)).h := by
    refine card_image_le.trans_eq ?_
    rw [Nat.card_Ioc,bits_step,Nat.add_sub_cancel_left]
  have ht : 8*((schedule B (j+2)).h:ℝ) ≤ bits B j := by exact_mod_cast hb
  have hu : 8 ≤ ((schedule B (j+2)).h:ℝ) := by exact_mod_cast ha
  have hL : 1 ≤ L B j := by linarith only [ht,hu,double_log B j]
  exact (Nat.cast_le.mpr hn).trans ((show ((schedule B (j+2)).h:ℝ) ≤ L B j by
    linarith only [ht, hu, double_log B j]).trans (le_self_pow₀ hL (by decide)))

theorem target_count (B : ℕ → ℕ) (j : ℕ) :
    (↑(2*X B (j+1) : ℕ) : ℝ) ≤ exp (2*L B j) := by
  have hp := X_pos B (j+1)
  rw [← log_le_iff_le_exp (by positivity),mul_comm (2:ℕ),X,← pow_succ,
    log_power_two,L,log_X,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast step_le B j) log_two_pos.le

def cutoff (h : ℝ) : ℕ := ⌊h^80/log 2⌋₊

theorem cutoff_lo (h : ℝ) : (↑(2^cutoff h:ℕ):ℝ) ≤ exp (h^80) := by
  rw [← log_le_iff_le_exp (by positivity),log_power_two,← le_div_iff₀ log_two_pos]
  exact Nat.floor_le (div_nonneg (by positivity) log_two_pos.le)

theorem cutoff_hi (hy : cutoff h < y) : h^80 ≤ (y:ℝ) * log 2 := by
  rw [← div_le_iff₀ log_two_pos]
  exact (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast hy)

theorem cutoff_before (H : LargeScale (L B (j+1)) h 27 ε) : 2^cutoff h ≤ X B j := by
  have hr : L B (j+1) ≤ 2*L B j := by
    rw [L,L,log_X,log_X,← mul_assoc]
    have he := (Nat.le_succ _).trans (step_le B j)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) log_two_pos.le
  have hg := gain H.large (by decide : 80 < 100)
  rw [H.eq] at hg
  have hs : h^80 ≤ L B j := by linarith only [hr,hg,pow_nonneg (zero_le_one.trans H.h_one) 80]
  exact (Nat.cast_le (α := ℝ)).mp ((cutoff_lo h).trans
    ((le_log_iff_exp_le (Nat.cast_pos.mpr (X_pos B j))).mp hs))

end Erdos66.Remote
end
end
end F190
section F191


/-! Separation holds uniformly over the initial dyadic endpoint and
the age of the earlier stage. The step count appears only at the final
stage, via monotonicity. -/

section

open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

open Grid

variable {B : ℕ → ℕ} {i j y z : ℕ} {h : ℝ}

theorem old_before (hij : i+2 ≤ j) (hs : Spans B i y) :
    y ≤ (schedule B j).m + (schedule B j).h := by
  rw [← step]
  exact hs.2.trans ((strict_m B).monotone (show i+1+2 ≤ j+1 by omega))

theorem earlier_exponent (hij : i+2 ≤ j) (hs : Spans B i y) (hz : Spans B j z) :
    y ≤ z :=
  hs.2.trans (((strict_bits B).monotone (by omega : i+1 ≤ j)).trans hz.1.le)

theorem free_at_least (hs : Spans B i y) :
    3*(schedule B i).h ≤ (schedule B i).freeBits y := by
  rw [freeBits_top _ hs.lower.le]
  have h₁ := (m_bounds B i).1
  have h₂ := hs.1
  omega

theorem earlier_free (hij : i+2 ≤ j) (hs : Spans B i y) (hy : cutoff h < y) :
    exp (4*h^80/(9*(schedule B j).d)) ≤ freeStrings (schedule B i) y := by
  have hd := (schedule B j).d_pos
  have hm : 4*y ≤ (9*(schedule B j).d)*(schedule B i).freeBits y := by
    calc
      _ ≤ 4*(3*(schedule B i).d*(schedule B i).h) :=
        Nat.mul_le_mul_left _ (hs.2.trans (bits_bounds B i).2)
      _ = (4*(schedule B i).d)*(3*(schedule B i).h) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (by decide) (mono_d B (by omega))) (free_at_least hs)
  rw [← le_log_iff_exp_le (freeStrings_pos _ _),freeStrings,log_pow,div_le_iff₀' (by positivity)]
  refine (mul_le_mul_of_nonneg_left (cutoff_hi hy) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [← mul_assoc,← mul_assoc (9*_ : ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) log_two_pos.le

theorem step_log (B : ℕ → ℕ) (j : ℕ) :
    L B j/(4*(schedule B j).d) ≤ ((schedule B j).h:ℝ)*log 2 := by
  have hd := (schedule B j).d_pos
  have hm : bits B j ≤ 4*(schedule B j).d*(schedule B j).h :=
    ((strict_bits B).monotone (Nat.le_succ j)).trans ((bits_bounds B j).2.trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))))
  rw [L,log_X,div_le_iff₀' (by positivity),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) log_two_pos.le

theorem later_free (hz : Spans B j z) :
    exp (L B j/(4*(schedule B j).d)) ≤ freeStrings (schedule B j) z := by
  rw [← le_log_iff_exp_le (freeStrings_pos _ _),freeStrings,log_pow]
  exact (step_log B j).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans (free_at_least hz))) log_two_pos.le)

theorem top_gap (hij : i+2 ≤ j) (hs : Spans B i y) (hz : Spans B j z) :
    topRatio (schedule B j) y z ≤ exp (-(L B j/(4*(schedule B j).d))) := by
  let g := schedule B j
  have he : y-g.m + g.h ≤ z-g.m := by
    have h₁ := old_before hij hs
    have h₂ := (m_bounds B j).1
    have h₃ := hz.1
    unfold g
    omega
  have hlog : ((g.h:ℝ)*log 2) ≤ (↑(z-g.m):ℝ)*log 2 - (↑(y-g.m):ℝ)*log 2 := by
    rw [le_sub_iff_add_le',← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) log_two_pos.le
  rw [topRatio,← log_le_iff_le_exp (by positivity), log_div (by positivity) (by positivity),
    log_pow,log_pow]
  simpa only [neg_sub] using neg_le_neg ((step_log B j).trans hlog)

end Erdos66.Remote
end
end
end F191
section F192


/-!
Section 7. Convert a common large-scale threshold into simultaneous
bounds for every actual grid slot. The earlier stage and its endpoint
may vary below the selected later stage.
-/

section

namespace Erdos66.Remote

open Grid Real

variable {B : ℕ → ℕ} {A : Library} {c ε h : ℝ} {i j y x w : ℕ}

theorem slot_comparison (hs : (schedule B j).Slot x w) :
    w ≤ bits B j ∧ bits B j ≤ 6 * (schedule B j).d * w := by
  have v := valid B j
  obtain ⟨hw, hw'⟩ := hs.range v
  constructor
  · exact hw'.trans ((Nat.le_mul_of_pos_left _ (schedule B j).d_pos).trans (bits_bounds B j).1)
  · have hg := v.h_le.trans (Nat.mul_le_mul_left 2 hw)
    calc
      _ ≤ bits B (j + 1) := (strict_bits B).monotone (Nat.le_succ j)
      _ ≤ 3 * (schedule B j).d * (schedule B j).h := (bits_bounds B j).2
      _ ≤ 3 * (schedule B j).d * (2 * w) := Nat.mul_le_mul_left _ hg
      _ = _ := by ring

theorem slot_log (ht : Timing c B) (H : LargeScale (L B j) h 27 ε)
    (hs : (schedule B j).Slot x w) :
    h ^ 98 ≤ (w : ℝ) * log 2 ∧ (w : ℝ) * log 2 ≤ L B j := by
  have hd := H.d_le (d := (schedule B j).d) (ready ht le_rfl).slow
  have hh := zero_lt_one.trans_le H.h_one
  obtain ⟨hw, hb⟩ := slot_comparison hs
  have htwo := log_two_pos
  constructor
  · have hc : (bits B j : ℝ) ≤ 6 * ((schedule B j).d : ℝ) * (w : ℝ) := by exact_mod_cast hb
    have hl : h ^ 99 ≤ 6 * ((w : ℝ) * log 2) := by
      apply (mul_le_mul_iff_right₀ hh).mp
      calc
        _ = L B j := (pow_succ' h 99).symm.trans H.eq
        _ = (bits B j : ℝ) * log 2 := log_X B j
        _ ≤ 6 * h * w * log 2 := mul_le_mul_of_nonneg_right
          (hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num))
            (Nat.cast_nonneg _))) htwo.le
        _ = _ := by ring
    linarith only [gain H.large (by decide : 98 < 99), hl, pow_nonneg hh.le 98]
  · rw [L, log_X]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw) htwo.le

theorem slot_size (ht : Timing c B) (H : LargeScale (L B j) h 27 ε)
    (hs : (schedule B j).Slot x w) : bits B j < w ^ 2 := by
  have hd := H.d_le (d := (schedule B j).d) (ready ht le_rfl).slow
  have hu : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hh := (slot_log ht H hs).1.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hu)
  have hg := gain H.large (by decide : 1 < 98)
  rw [pow_one] at hg
  have hdw : 6 * (schedule B j).d < w := by
    exact_mod_cast (show 6 * ((schedule B j).d : ℝ) < w by linarith only [hd, hg, hh, H.large])
  have hw := (valid B j).l_pos.trans_le (hs.range (valid B j)).1
  rw [sq]
  exact (slot_comparison hs).2.trans_lt (Nat.mul_lt_mul_of_pos_right hdw hw)

theorem slot_tiny (ht : Timing c B) (H : LargeScale (L B j) h 27 ε)
    (hs : (schedule B j).Slot x w) : exp (h ^ 80) ≤ (tiny w : ℝ) := by
  have hw : (w : ℝ) ≤ 2 * ((w / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show w ≤ 2 * (w / 2) + 1 by omega)
  have htiny : 0 < (tiny w : ℝ) := by unfold tiny; positivity
  rw [← Real.le_log_iff_exp_le htiny, tiny, log_power_two]
  have hu : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [gain H.large (by decide : 80 < 98), (slot_log ht H hs).1,
    mul_le_mul_of_nonneg_right hw log_two_pos.le, hu, one_le_pow₀ H.h_one (n := 80)]

theorem slot_hash {W : Word} (H : LargeScale (L B j) h 27 ε)
    (h0 : 1 ≤ W.cost) (hc : W.cost ≤ log (L B j)) (hw : h ^ 98 ≤ log W.q) :
    exp (h ^ 96) ≤ (hashSize W.q : ℝ) := by
  have hh := zero_lt_one.trans_le H.h_one
  have hc0 := zero_lt_one.trans_le h0
  refine le_trans (exp_le_exp.mpr ?_) (hashSize_lower W.q)
  change h ^ 96 ≤ log W.q / W.cost ^ 2
  rw [le_div_iff₀ (pow_pos hc0 _)]
  refine le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hc0.le (hc.trans H.log_hi) 2) (pow_nonneg hh.le _)) ?_
  rw [← pow_add]
  exact hw

theorem slot_limits (ht : Timing c B) (hA : Prepared B A)
    (H : LargeScale (L B j) h 27 ε) (hs : (schedule B j).Slot x w) :
    Limits (A x w) ((L B j) ^ 5) (40 * (log (L B j)) ^ 2) (exp (h ^ 96)) := by
  let W := A x w
  have hw : h ^ 98 ≤ log W.q ∧ log W.q ≤ L B j := by
    unfold W
    rw [hA.radix, log_power_two]
    exact slot_log ht H hs
  have hc0 : 1 ≤ W.cost := (hA.stage_core hs).lo.trans (hA.stage_core hs).hi
  have hc : W.cost ≤ log (L B j) := limit_cost hA le_rfl hs
  have hl : 1 ≤ L B j := by rw [← H.eq]; exact one_le_pow₀ H.h_one
  have h2 : 2 * W.cost ≤ L B j := by
    have hg := gain H.large (by decide : 1 < 100)
    rw [pow_one, H.eq] at hg
    linarith only [hc,H.log_hi,H.large,hg]
  have hf : 20 * W.cost ^ 2 + 20 ≤ 40 * (log (L B j)) ^ 2 := by
    have hs' := pow_le_pow_left₀ (zero_le_one.trans hc0) hc 2
    linarith only [hs', one_le_pow₀ H.log_lo (n := 2)]
  refine ⟨h2.trans (le_self_pow₀ hl (by decide)), ?_, ?_, hf, slot_hash H hc0 hc hw.1⟩
  · change 2 * W.cost ≤ _
    nlinarith only [hc0,hf]
  · change 2 * (W.cost * log W.q ^ 3) ≤ _
    rw [← mul_assoc]
    have hlog := (pow_nonneg (zero_le_one.trans H.h_one) 98).trans hw.1
    calc
      _ ≤ L B j * (L B j) ^ 3 :=
        mul_le_mul h2 (pow_le_pow_left₀ hlog hw.2 3) (pow_nonneg hlog _) H.L_pos.le
      _ = (L B j) ^ 4 := (pow_succ' _ 3).symm
      _ ≤ _ := pow_le_pow_right₀ hl (by decide)

theorem frame_scale (ht : Timing c B) (hA : Prepared B A)
    (H : LargeScale (L B j) h 27 ε) (hL : 80 ≤ log (L B j))
    (hij : i + 2 ≤ j) (hy : bits B i < y) (hy' : y ≤ bits B (i + 1)) :
    Frame B A i j y (√(log (L B j))) ((L B j) ^ 5) (40 * (log (L B j)) ^ 2)
      (exp (h ^ 96)) := by
  have hle : i ≤ j := by omega
  have hlow : (schedule B i).m ≤ y :=
    (Nat.le_add_right _ _).trans ((m_bounds B i).1.trans hy.le)
  have hl : 1 ≤ L B j := by rw [← H.eq]; exact one_le_pow₀ H.h_one
  have hp : 1 ≤ 40 * (log (L B j)) ^ 2 := by nlinarith only [hL]
  refine ⟨hA, hle, hlow, ?_, Real.one_le_sqrt.mpr H.log_lo, one_le_pow₀ hl, hp,
    Real.one_le_exp (pow_nonneg (zero_le_one.trans H.h_one) _), ?_,
    fun _ _ hs ↦ slot_limits ht hA H hs⟩
  · intro x w hx
    have hcost : (A x w).cost ≤ log (L B j) := limit_cost hA hle hx.1
    have hq := (hA.cost_limit (fun _ _ hs ↦ limit_cost hA hle hs) _ _ hx).1
    have hsq := ((A x w).tile.scale_sq).le.trans ((hA.stage_core hx.1).hi.trans hcost)
    exact ⟨hq, (Real.sqrt_sq (A x w).tile.scale_nonneg).symm.le.trans (Real.sqrt_le_sqrt hsq)⟩
  · intro x w hs
    have hb := slot_size ht H hs
    exact ⟨((strict_bits B).id_le _).trans_lt
      (((strict_bits B).monotone hle).trans_lt hb),
      hy'.trans_lt (((strict_bits B).monotone (by omega : i + 1 ≤ j)).trans_lt hb)⟩

end Erdos66.Remote
end
end F192
section F193


/-! For an actual selected later label, all points in its class
project to one fiber of the first lower digit. The tiny test therefore
uses no further conditioning on earlier Bernoulli variables. -/

section

open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

open Grid Experiment

variable {B : ℕ → ℕ} {A : Library} {i j w y : ℕ} {v : V} {c h ε : ℝ}

theorem first_fiber {W U : Word} {n a : ℕ} (hm : n%(W.join U).q ∈ (W.join U).D)
    (he : (W.join U).encode n = (W.join U).encode a) :
    n%W.q ∈ W.fiber a := by
  have hm' := ((W.join_mem U _).mp hm).1
  rw [Word.join_q, Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)] at hm'
  have hc := ((W.code_pair U _ _).mp (((W.join U).encode_eq _ _).mp he).1).1
  exact (W.mem_fiber a _).mpr ⟨hm',hc.trans (W.code_mod a)⟩

theorem first_word (A : Library) (hs : (schedule B j).Slot 0 w) :
    ∃ U, word B A j = ((schedule B j).full A 0 w).join U := by
  let g := schedule B j
  have hm : w ≤ g.m := by simpa using hs.end_le
  refine ⟨g.full A (0+w) (g.m-w),?_⟩
  change g.full A 0 g.m = (g.full A 0 w).join (g.full A (0+w) (g.m-w))
  rw [← full_add,Nat.add_sub_of_le hm]

theorem lowest_projection (hs : (schedule B j).Slot 0 w) (hv : v ∈ labels B A (j,y)) :
    let W := (schedule B j).full A 0 w
    ∃ a, ∀ n ∈ classSet B A v, n%W.q ∈ W.fiber a := by
  obtain ⟨he,a,_,_,ha⟩ := mem_labels.mp hv
  obtain ⟨U,hu⟩ := first_word A hs
  refine ⟨a,?_⟩
  intro n hn
  obtain ⟨_,hm,hc⟩ := mem_class.mp hn
  rw [he] at hm hc
  have he' := hc.trans ha.symm
  rw [hu] at hm he'
  exact first_fiber hm he'

theorem tiny_sqrt (w : ℕ) : (tiny w:ℝ) ≤ √(↑(2^w:ℕ):ℝ) := by
  apply le_sqrt_of_sq_le
  have he : (tiny w)^2 ≤ 2^w := by
    rw [tiny,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast he

theorem lowest_label (ht : Timing c B) (hA : Prepared B A) (H : LargeScale (L B j) h 27 ε)
    (hv : v ∈ labels B A (j,y)) :
    Lowest (classSet B A v) (2^cutoff h) (40*(log (L B j))^2) := by
  have hj := valid B j
  have hm : 0 < (schedule B j).m :=
    (Nat.mul_pos (schedule B j).d_pos hj.h_pos).trans_le (schedule B j).m_lo
  obtain ⟨w,hs⟩ := (edge_zero _).begins hj hm
  have hz : 2^cutoff h ≤ tiny w :=
    (Nat.cast_le (α := ℝ)).mp ((cutoff_lo h).trans (slot_tiny ht H hs))
  obtain ⟨a,ha⟩ := lowest_projection hs hv
  rcases hs.cases with hr | ⟨hx,hw⟩
  · rw [hr.full A hj] at ha
    have hb := (valid_delay B j).2.trans (hs.range hj).1
    have hg := (hA.test_tiny (x := 0) hb).label a
    rw [card_range] at hg
    exact Lowest.tested (A 0 w).pos hz (by rw [hA.radix]; exact tiny_sqrt w) ha
      (by exact_mod_cast Nat.one_le_of_lt (hashSize_pos _)) (slot_limits ht hA H hs).fine hg
  · have hr : (schedule B j).Released 0 w := Or.inr ⟨hx.ge,by rw [hx,hw]; exact le_rfl⟩
    rw [hr.full A hj] at ha
    refine Lowest.free (q := 2^w) (a := a%(2^w)) (by positivity)
      (hz.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self w 2))) ?_
    intro n hn
    have he := (((Word.free w).mem_fiber a _).mp (ha n hn)).2
    rw [Word.code_mod] at he
    exact he

theorem lowest_right (ht : Timing c B) (hA : Prepared B A) (H : LargeScale (L B j) h 27 ε)
    (hv : v ∈ (network B A j (cutoff h)).right) :
    Lowest (classSet B A v) (2^cutoff h) (40*(log (L B j))^2) := by
  obtain ⟨⟨i,y⟩,hd,hu⟩ := mem_biUnion.mp hv
  have he := (mem_new.mp hd).1
  subst i
  exact lowest_label ht hA H hu

end Erdos66.Remote
end
end
end F193
section F194


/-!
Section 7. The released positions contribute their full square-root
scale to a word. In a dyadic band the unreduced top of a label
therefore gives a probability bound in terms of the free positions.
-/

section

namespace Erdos66.Remote

open Grid Experiment Real

variable {B : ℕ → ℕ} {A : Library} {i j y : ℕ} {v : V} {c : ℝ}

theorem released_scale (hA : Prepared B A) (i : ℕ) :
    √(K B i : ℝ) ≤ (word B A i).tile.scale := by
  let g := schedule B i
  have hg := valid B i
  have hfree (w : ℕ) : (Word.free w).tile.scale = √(↑(2 ^ w : ℕ) : ℝ) :=
    Digit.Tile.scale_free (q := 2 ^ w) (by positivity)
  have h : √(g.freeCount g.m 0 g.m : ℝ) ≤ (g.full A 0 g.m).tile.scale := by
    refine lower_induction hg (P := fun x w ↦
      √(g.freeCount g.m x w : ℝ) ≤ (g.full A x w).tile.scale) ?_ ?_ ?_
    · intro x _
      rw [full_zero, hfree]
      simp [freeCount]
    · intro x w hs
      rcases hs.cases with hr | ⟨hx, hw⟩
      · rw [hr.freeCount_eq le_rfl, hr.full A hg, Nat.cast_one, sqrt_one]
        exact (hA.stage_core hs).scale_lo
      · have hr : g.Released x w := Or.inr ⟨hx.ge, by rw [hx, hw]; exact le_rfl⟩
        have hle : x + w ≤ g.m := hs.end_le
        rw [hr.freeCount_eq le_rfl, hr.full A hg, min_eq_left (by omega), hfree]
    · intro x w n h₁ h₂
      rw [freeCount_add, full_add, Nat.cast_mul, sqrt_mul (Nat.cast_nonneg _)]
      change _ ≤ ((g.full A x w).tile.join (g.full A (x + w) n).tile).scale
      rw [Digit.Tile.scale_join]
      exact mul_le_mul h₁ h₂ (sqrt_nonneg _) (Digit.Tile.scale_nonneg _)
  have h0 : g.freeBits 0 = 0 := by simp [freeBits]
  rw [freeCount, zero_add, min_self, _root_.min_zero, h0, Nat.sub_zero, freeBits_m] at h
  exact h

theorem band_free (hs : Spans B i y) :
    freeStrings (schedule B i) y =
      2 * (↑(2 ^ (y - 1 - (schedule B i).m) : ℕ) : ℝ) * K B i := by
  have hm := hs.lower
  rw [freeStrings, freeBits_top _ hm.le, K, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    pow_add, show y - (schedule B i).m = y - 1 - (schedule B i).m + 1 by omega, pow_succ]
  ring

theorem label_sample (hc : 0 < c) (ht : Timing c B) (hA : Prepared B A)
    (hij : i ≤ j) (hs : Spans B i y) (hv : v ∈ labels B A (i,y)) :
    p c B A v ∈ Set.Icc 0 (√(128 * c * L B j) / √(freeStrings (schedule B i) y)) := by
  obtain ⟨he, hd⟩ := label_dyad hA hs hv
  let κ : ℕ := 2 ^ (y - 1 - (schedule B i).m)
  have hk : 0 < κ := by unfold κ; positivity
  have hq : κ ≤ v.2 / (word B A i).q := by
    exact le_of_not_gt fun h ↦ (Finset.mem_Ico.mp hd).1.not_gt
      ((power_div (radix hA i) (Nat.le_sub_one_of_lt hs.lower) _).mp h)
  have hL : L B i ≤ L B j := log_le_log (Nat.cast_pos.mpr (X_pos B i))
    (Nat.cast_le.mpr ((strict_X B).monotone hij))
  have hE := (energy hc B i).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hL (by norm_num : (0 : ℝ) ≤ 64)) hc.le)
  have hu := scale_lo ht hA i
  have hs' := Digit.sample_le hc hu hk hq (Nat.mod_lt v.2 (word B A i).pos) (dvd_refl _)
    ((Nat.mod_add_div _ _).trans_le (hs.stage hd).2.le) hE
  rw [Nat.mod_add_div] at hs'
  rw [p, he]
  refine ⟨Digit.sample_nonneg _ _ (Digit.Tile.density_pos hu).le _, hs'.trans ?_⟩
  have hK : (0 : ℝ) < K B i := Nat.cast_pos.mpr (K_pos B i)
  have hκ : (0 : ℝ) < κ := Nat.cast_pos.mpr hk
  refine (div_le_div_of_nonneg_left (sqrt_nonneg _) (sqrt_pos.mpr hK)
    (released_scale hA i)).trans_eq ?_
  rw [← sqrt_div' _ hK.le, ← sqrt_div' _ (freeStrings_pos _ _).le, band_free hs]
  change √(c * (64 * L B j) / (κ : ℝ) / (K B i : ℝ)) =
    √(128 * c * L B j / (2 * (κ : ℝ) * K B i))
  congr 1
  field_simp
  ring

end Erdos66.Remote
end
end F194
section F195


/-! The concrete graph, probability bounds and digit counts in §7.
No bound in the layout depends on the target or the sample horizon. -/

section

open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

open Grid Experiment

variable {B : ℕ → ℕ} {A : Library} {j : ℕ} {c h ε : ℝ}

def blocks (hc : 0 < c) (ht : Timing c B) (hA : Prepared B A) (j k : ℕ) :
    DyadicBlocks (network B A j k) (p c B A) (√(128*c*L B j)) (ℕ × ℕ) (ℕ × ℕ) where
  older := oldBands B j k
  later := newBands B j
  left := labels B A
  right := labels B A
  left_bands := labels_bands hA (fun _ hd ↦ (mem_old.mp hd).2.1)
  right_bands := labels_bands hA (fun _ hd ↦ (mem_new.mp hd).2)
  u d := freeStrings (schedule B d.1) d.2
  v d := freeStrings (schedule B d.1) d.2
  gap d e := topRatio (schedule B j) d.2 e.2
  s_nonneg := Real.sqrt_nonneg _
  u_pos _ _ := freeStrings_pos _ _
  v_pos _ _ := freeStrings_pos _ _
  p_left := by
    rintro ⟨i,y⟩ hd v hv
    obtain ⟨hi,hs,_⟩ := mem_old.mp hd
    exact label_sample hc ht hA (by omega : i ≤ j) hs hv
  p_right := by
    rintro ⟨i,y⟩ hd v hv
    obtain ⟨he,hs⟩ := mem_new.mp hd
    exact label_sample hc ht hA he.le hs hv

theorem fine_cost {x : ℝ} (hx : 80 ≤ x) : 2*(40*x^2) ≤ x^5 := by
  have he := hx.trans (le_self_pow₀ (by linarith : 1 ≤ x) (by decide : 3 ≠ 0))
  calc
    _ = 80*x^2 := by ring
    _ ≤ x^3*x^2 := mul_le_mul_of_nonneg_right he (sq_nonneg _)
    _ = _ := by ring

theorem sample_cost {l : ℝ} (hl : 1 ≤ l) (hc : 128*c ≤ l) : √(128*c*l) ≤ l^2 := by
  have hl' := zero_le_one.trans hl
  exact (sqrt_le_iff.mpr ⟨hl', (mul_le_mul_of_nonneg_right hc hl').trans_eq (sq _).symm⟩).trans
    (le_self_pow₀ hl (by decide))

def stageLayout (hc : 0 < c) (ht : Timing c B) (hA : Prepared B A)
    (H : LargeScale (L B j) h 27 ε) (hL : 80 ≤ log (L B j)) (hc' : 128*c ≤ L B j) :
    Layout (blocks hc ht hA j (cutoff h)) (classSet B A) (classSet B A)
      (2^cutoff h) (L B j) h 5 (schedule B j).d where
  b := (L B j)^5
  r := 40*(log (L B j))^2
  T := exp (h^96)
  steps := (schedule B j).d_pos
  slow := (ready ht (le_refl j)).slow
  many_old := many_old B _ _
  many_new := many_new B _
  sampling := sample_cost (by rw [← H.eq]; exact one_le_pow₀ H.h_one) hc'
  old_free := by
    rintro ⟨i,y⟩ hd
    obtain ⟨hi,hs,hy⟩ := mem_old.mp hd
    exact earlier_free hi hs hy
  new_free := by
    rintro ⟨i,z⟩ hd
    obtain ⟨he,hs⟩ := mem_new.mp hd
    subst i
    exact later_free hs
  gap := by
    rintro ⟨i,y⟩ hd ⟨l,z⟩ he
    obtain ⟨hi,hs,_⟩ := mem_old.mp hd
    obtain ⟨hl,hz⟩ := mem_new.mp he
    subst l
    exact top_gap hi hs hz
  coarse := ⟨one_le_pow₀ (by rw [← H.eq]; exact one_le_pow₀ H.h_one),le_rfl⟩
  fine := by nlinarith only [hL]
  fine_hi := fine_cost hL
  hash := le_rfl
  dx := class_disjoint _ _ _
  dy := class_disjoint _ _ _
  align := by
    rintro ⟨i,y⟩ hd ⟨l,z⟩ he
    obtain ⟨hi,hs,_⟩ := mem_old.mp hd
    obtain ⟨hl,hz⟩ := mem_new.mp he
    subst l
    exact (frame_scale ht hA H hL hi hs.1 hs.2).positioned H.log_lo hs hz
      (earlier_exponent hi hs hz)
  tiny := cutoff_lo _
  low := fun _ hv ↦ lowest_right ht hA H hv

end Erdos66.Remote
end
end
end F195
section F196


/-! The far estimate for the very same sample used by the adjacent
stages. The test holds simultaneously at all integer targets. -/

section

open Finset Filter Real
open scoped Classical
noncomputable section

namespace Erdos66.Experiment

open Grid Remote

variable {B : ℕ → ℕ} {A : Library} {j N : ℕ} {c h ε : ℝ}

theorem far_at (hc : 0 < c) (ht : Timing c B) (hA : Prepared B A)
    (H : LargeScale (L B (j+1)) h 27 ε)
    (hL : 80 ≤ log (L B (j+1))) (hc' : 128*c ≤ L B (j+1)) (hj : j < N) :
    eventMass (S B N).powerset (bernoulliWeight (S B N) (p c B A)) (farEvent ε B A j) ≤
      1/(X B (j+1):ℝ)^2 := by
  have law := bernoulli_law _ _ (prob hc ht hA N)
  exact (stageLayout hc ht hA H hL hc').far (M := selected B A) H law
    (network_vertices hA (by omega : j+1 < N+2) (cutoff h))
    (cutoff_before H) ((strict_X B).monotone (by omega : j ≤ j+2))
    (Nat.cast_pos.mpr (X_pos B (j+1))) rfl (target_count B (j+1))
    (fun C _ ↦ network_left B A j (cutoff h) C)
    (fun C _ ↦ network_right B A (j+1) (cutoff h) C)

theorem far (hc : 0 < c) (ht : Timing c B) (hA : Prepared B A) : Far c B A := by
  intro ε hε
  have hx : Tendsto (fun j ↦ X B (j+1)) atTop atTop :=
    tendsto_atTop_mono (fun j ↦ (Nat.le_succ j).trans ((strict_X B).id_le _)) tendsto_id
  have hl : Tendsto (fun j ↦ L B (j+1)) atTop atTop := log_nat_atTop.comp hx
  filter_upwards [hl.eventually (eventually_large 27 hε),
    (tendsto_log_atTop.comp hl).eventually_ge_atTop 80, hl.eventually_ge_atTop (128*c)]
    with j h hL hc'
  obtain ⟨r,hr⟩ := h
  exact fun _ hj ↦ far_at hc ht hA hr hL hc' hj

end Erdos66.Experiment
end
end
end F196
section F197


/-! # Erdős problem 66

The same set works on the whole tail. All the statements below expose
the count, denominator, source filter and target filter explicitly. -/

section
open Finset Filter
open scoped Classical Topology

namespace Erdos66

/-- Any prescribed positive limit for the ordered representation function. -/
theorem prescribed_ordered (c : ℝ) (hc : 0 < c) :
    ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧
      Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
        (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) / Real.log n) atTop (𝓝 c) := by
  obtain ⟨B,A,ht,hA⟩ := grids c
  exact Experiment.limit hc ht hA (Experiment.far hc ht hA)

/-- The same count as a cardinality in the full product, with infinitude explicit. -/
theorem prescribed_ncard (c : ℝ) (hc : 0 < c) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ a ∈ A, 0 < a) ∧
      Tendsto (fun n : ℕ ↦
        ({p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = n}.ncard : ℝ) / Real.log n)
        atTop (𝓝 c) := by
  obtain ⟨A,hpos,h⟩ := prescribed_ordered c hc
  refine ⟨A,infinite_of_ordered hc h,hpos,?_⟩
  simpa only [ordered_eq_ncard] using h

/-- Unordered pairs, retaining the diagonal. -/
theorem prescribed_unordered (c : ℝ) (hc : 0 < c) :
    ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧
      Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
        (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2)).card : ℝ) / Real.log n) atTop (𝓝 c) :=
  prescribed_unordered_of_prescribed_ordered prescribed_ordered c hc

/-- Unordered pairs of distinct summands. -/
theorem prescribed_strict (c : ℝ) (hc : 0 < c) :
    ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧
      Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
        (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2)).card : ℝ) / Real.log n) atTop (𝓝 c) := by
  obtain ⟨A,ha,h⟩ := prescribed_ordered (2*c) (mul_pos two_pos hc)
  exact ⟨A,ha,by simpa using strict_of_ordered h⟩

/-- Existence in the positive-integer, positive-limit convention. -/
theorem erdos_66_positive :
    ∃ A : Set ℕ, ∃ c : ℝ, 0 < c ∧ (∀ a ∈ A, 0 < a) ∧
      Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
        (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) / Real.log n) atTop (𝓝 c) :=
  positive_limit_of_prescribed prescribed_ordered

/-- The nonzero-limit question with the ordered convolution expanded. -/
theorem erdos_66_expanded :
    ∃ (A : Set ℕ) (c : ℝ), c ≠ 0 ∧
      Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
        (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) / Real.log n) atTop (𝓝 c) :=
  original_of_prescribed prescribed_ordered

end Erdos66
end
end F197

open AdditiveCombinatorics in
theorem OMA.solution : type_of% @Erdos66.erdos_66 := by
  obtain ⟨A, c, hc, ht⟩ := Erdos66.erdos_66_expanded
  refine ⟨A, c, hc, ?_⟩
  simpa only [sumRep_def] using ht
