import OMAReductions.R_mo_478508_R1
import Mathlib

/-! Obstruction half. All cochains used here take values in `(1/3) ℤ`: `φ = F / 3` for an
integer table `F` on `ZMod 3`.

* `cocycle_of`: if the integer coboundary of `F` is divisible by `3` everywhere (a finite check),
  then `F / 3` is a `U(1)`-valued 3-cocycle.
* `not_coh`: the sum `φ(1,0,1) + φ(1,1,1) + φ(1,2,1)` changes only by an integer when a
  coboundary (plus integers) is added, since the coboundary terms telescope around `ZMod 3`.
  So if this sum differs for `F / 3` and `G / 3` by a non-integer, they are not cohomologous.
* The standard cocycle `f(a,b,c) = a · carry(b,c)` (sum `1/3`) against `0` (sum `0`) shows that
  the empty set does not determine the class. For a single triple `s`, `f` is first changed by
  the coboundary of a cochain supported at one point so that it vanishes (mod `3`) at `s`; the
  sum is unchanged, so this cocycle and `0` agree at `s` but are not cohomologous. -/

namespace OMA.P_mo_478508_R1_H2

open OMA.S_mo_478508

/-- The integer coboundary condition, modulo `3`. -/
def cocyI (F : ZMod 3 → ZMod 3 → ZMod 3 → ℤ) : Prop :=
  ∀ a b c d : ZMod 3,
    (F b c d - F (a + b) c d + F a (b + c) d - F a b (c + d) + F a b c) % 3 = 0

instance (F : ZMod 3 → ZMod 3 → ZMod 3 → ℤ) : Decidable (cocyI F) := by
  unfold cocyI
  infer_instance

theorem cocycle_of (F : ZMod 3 → ZMod 3 → ZMod 3 → ℤ) (h : cocyI F) :
    IsCocycle3 (fun a b c => (F a b c : ℝ) / 3) := by
  intro a b c d
  obtain ⟨k, hk⟩ : (3 : ℤ) ∣
      (F b c d - F (a + b) c d + F a (b + c) d - F a b (c + d) + F a b c) :=
    Int.dvd_of_emod_eq_zero (h a b c d)
  refine ⟨k, ?_⟩
  have e : ((F b c d - F (a + b) c d + F a (b + c) d - F a b (c + d) + F a b c : ℤ) : ℝ) =
      3 * (k : ℝ) := by
    exact_mod_cast hk
  push_cast at e
  dsimp only
  linarith

theorem not_coh (F G : ZMod 3 → ZMod 3 → ZMod 3 → ℤ)
    (h : (F 1 0 1 + F 1 1 1 + F 1 2 1 - (G 1 0 1 + G 1 1 1 + G 1 2 1)) % 3 ≠ 0) :
    ¬ Cohomologous (fun a b c => (F a b c : ℝ) / 3) (fun a b c => (G a b c : ℝ) / 3) := by
  rintro ⟨ν, hν⟩
  obtain ⟨z0, h0⟩ := hν 1 0 1
  obtain ⟨z1, h1⟩ := hν 1 1 1
  obtain ⟨z2, h2⟩ := hν 1 2 1
  have e1 : (1 : ZMod 3) + 0 = 1 := by decide
  have e2 : (1 : ZMod 3) + 1 = 2 := by decide
  have e3 : (1 : ZMod 3) + 2 = 0 := by decide
  have e4 : (0 : ZMod 3) + 1 = 1 := by decide
  have e5 : (2 : ZMod 3) + 1 = 0 := by decide
  simp only [cob2, e1, e2, e3, e4, e5] at h0 h1 h2
  have key : ((F 1 0 1 + F 1 1 1 + F 1 2 1 - (G 1 0 1 + G 1 1 1 + G 1 2 1) : ℤ) : ℝ) =
      3 * ((z0 + z1 + z2 : ℤ) : ℝ) := by
    push_cast
    linarith
  have key2 : F 1 0 1 + F 1 1 1 + F 1 2 1 - (G 1 0 1 + G 1 1 1 + G 1 2 1) =
      3 * (z0 + z1 + z2) := by
    exact_mod_cast key
  omega

/-- The carry of `b + c` in `ZMod 3`. -/
def carry (b c : ZMod 3) : ℤ := if 3 ≤ b.val + c.val then 1 else 0

/-- The standard 3-cocycle (times `3`). -/
def f (a b c : ZMod 3) : ℤ := (a.val : ℤ) * carry b c

/-- The integer coboundary of a 2-cochain. -/
def dI (g : ZMod 3 → ZMod 3 → ℤ) (a b c : ZMod 3) : ℤ := g b c - g (a + b) c + g a (b + c) - g a b

/-- A 2-cochain supported at one point, chosen so that `f + dI (g s)` vanishes at `s`. -/
def g (s : ZMod 3 × ZMod 3 × ZMod 3) (x y : ZMod 3) : ℤ :=
  if s.1 = s.2.1 ∧ s.2.1 = s.2.2 then (if (x, y) = (1, 2) then f s.1 s.2.1 s.2.2 else 0)
  else (if (x, y) = (s.2.1, s.2.2) then -f s.1 s.2.1 s.2.2 else 0)

def Fs (s : ZMod 3 × ZMod 3 × ZMod 3) (a b c : ZMod 3) : ℤ := f a b c + dI (g s) a b c

def Z0 (_ _ _ : ZMod 3) : ℤ := 0

theorem f_cocy : cocyI f := by
  decide +kernel

theorem Z0_cocy : cocyI Z0 := by
  decide +kernel

theorem f_sum : (f 1 0 1 + f 1 1 1 + f 1 2 1 - (Z0 1 0 1 + Z0 1 1 1 + Z0 1 2 1)) % 3 ≠ 0 := by
  decide +kernel

theorem Fs_cocy : ∀ s, cocyI (Fs s) := by
  decide +kernel

theorem Fs_sum : ∀ s, (Fs s 1 0 1 + Fs s 1 1 1 + Fs s 1 2 1 -
    (Z0 1 0 1 + Z0 1 1 1 + Z0 1 2 1)) % 3 ≠ 0 := by
  decide +kernel

theorem Fs_val : ∀ s : ZMod 3 × ZMod 3 × ZMod 3, Fs s s.1 s.2.1 s.2.2 % 3 = 0 := by
  decide +kernel

end OMA.P_mo_478508_R1_H2

open OMA.S_mo_478508 OMA.P_mo_478508_R1_H2 in
theorem OMA.solution : OMA.R_mo_478508_R1.H2 := by
  constructor
  · intro hdet
    exact not_coh f Z0 f_sum
      (hdet _ _ (cocycle_of f f_cocy) (cocycle_of Z0 Z0_cocy) (by simp))
  · intro S hS hdet
    obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hS
    refine not_coh (Fs s) Z0 (Fs_sum s)
      (hdet _ _ (cocycle_of _ (Fs_cocy s)) (cocycle_of Z0 Z0_cocy) ?_)
    intro t ht
    rw [Finset.mem_singleton] at ht
    subst ht
    obtain ⟨k, hk⟩ : (3 : ℤ) ∣ Fs t t.1 t.2.1 t.2.2 := Int.dvd_of_emod_eq_zero (Fs_val t)
    refine ⟨k, ?_⟩
    simp only [Z0, hk]
    push_cast
    ring
