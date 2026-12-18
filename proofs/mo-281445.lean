import OMAStatements.S_mo_281445
import Mathlib

namespace OMA.W266

open OMA.S_mo_281445

def T1 (f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 : ℤ) : ℤ :=
  16*f0*f2*g0*g2 + 16*f0*f2*g0*v2 - 4*f0*f2*g1^2 - 4*f0*f2*g1*v1 + 16*f0*g0*g2*u2 - 4*f0*g1^2*u2 + 4*f0*g1*u1*v2 - 4*f0*g1*u2*v1 - 16*f0*g2*u0*v2 + 4*f0*g2*u1*v1 - 4*f1^2*g0*g2 - 4*f1^2*g0*v2 + f1^2*g1^2 + f1^2*g1*v1 - 4*f1*g0*g2*u1 - 4*f1*g0*u1*v2 + 4*f1*g0*u2*v1 + f1*g1^2*u1 + 4*f1*g1*u0*v2 - f1*g1*u1*v1

def T2 (f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 : ℤ) : ℤ :=
  8*f0*f2*g0*v1 - 8*f0*f2*g1*v0 + 8*f0*g0*g2*u1 - 2*f0*g1^2*u1 + 2*f0*g1*u1*v1 - 8*f0*g1*u2*v0 - 8*f0*g2*u0*v1 + 8*f0*g2*u1*v0 - 2*f1^2*g0*v1 + 2*f1^2*g1*v0 - 8*f1*g0*g2*u0 - 2*f1*g0*u1*v1 + 8*f1*g0*u2*v0 + 2*f1*g1^2*u0 + 2*f1*g1*u0*v1 - 2*f1*g1*u1*v0

def T3 (f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 : ℤ) : ℤ :=
  -8*f0*f2*g1*v2 + 8*f0*f2*g2*v1 + 2*f1^2*g1*v2 - 2*f1^2*g2*v1 - 8*f1*g0*g2*u2 + 2*f1*g1^2*u2 - 2*f1*g1*u1*v2 + 2*f1*g1*u2*v1 + 8*f1*g2*u0*v2 - 2*f1*g2*u1*v1 + 8*f2*g0*g2*u1 + 8*f2*g0*u1*v2 - 8*f2*g0*u2*v1 - 2*f2*g1^2*u1 - 8*f2*g1*u0*v2 + 2*f2*g1*u1*v1

def T4 (f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 : ℤ) : ℤ :=
  16*f0*f2*g0*g2 - 4*f0*f2*g1^2 - 4*f0*f2*g1*v1 + 16*f0*f2*g2*v0 - 4*f1^2*g0*g2 + f1^2*g1^2 + f1^2*g1*v1 - 4*f1^2*g2*v0 - 4*f1*g0*g2*u1 + f1*g1^2*u1 - f1*g1*u1*v1 + 4*f1*g1*u2*v0 + 4*f1*g2*u0*v1 - 4*f1*g2*u1*v0 + 16*f2*g0*g2*u0 + 4*f2*g0*u1*v1 - 16*f2*g0*u2*v0 - 4*f2*g1^2*u0 - 4*f2*g1*u0*v1 + 4*f2*g1*u1*v0

def DT (f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 : ℤ) : ℤ :=
  T1 f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 * T4 f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 - T2 f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 * T3 f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0

lemma Ef1 (f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 : ℤ)
    (h1 : f1 ^ 2 - 4 * f2 * f0 = u1 ^ 2 - 4 * u2 * u0)
    (h2 : g1 ^ 2 - 4 * g2 * g0 = v1 ^ 2 - 4 * v2 * v0)
    (h3 : 2 * f2 * g0 - f1 * g1 + 2 * f0 * g2 = 0)
    (h4 : 2 * u2 * v0 - u1 * v1 + 2 * u0 * v2 = 0) :
    f1 * T1 f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 + 2 * f0 * T3 f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 = T1 f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 * u1 - 2 * T2 f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 * u2 := by
  simp only [T1, T2, T3, T4]
  linear_combination (4*f0*g1*v2 - 4*f0*g2*v1 - 4*f1*g0*g2 - 4*f1*g0*v2 + f1*g1^2 + f1*g1*v1) * h1 + (-8*f0*f2*g1 - 8*f0*g1*u2 + 8*f0*g2*u1 + 2*f1^2*g1 + 8*f1*g0*u2 - 2*f1*g1*u1) * h4

lemma Ef2 (f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 : ℤ)
    (h1 : f1 ^ 2 - 4 * f2 * f0 = u1 ^ 2 - 4 * u2 * u0)
    (h2 : g1 ^ 2 - 4 * g2 * g0 = v1 ^ 2 - 4 * v2 * v0)
    (h3 : 2 * f2 * g0 - f1 * g1 + 2 * f0 * g2 = 0)
    (h4 : 2 * u2 * v0 - u1 * v1 + 2 * u0 * v2 = 0) :
    f1 * T2 f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 + 2 * f0 * T4 f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 = 2 * T1 f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 * u0 - T2 f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 * u1 := by
  simp only [T1, T2, T3, T4]
  linear_combination (-8*f0*g0*g2 + 2*f0*g1^2 + 2*f0*g1*v1 - 8*f0*g2*v0 - 2*f1*g0*v1 + 2*f1*g1*v0) * h1 + (-16*f0*f2*g0 - 4*f0*g1*u1 + 16*f0*g2*u0 + 4*f1^2*g0 + 4*f1*g0*u1 - 4*f1*g1*u0) * h4

lemma Ef3 (f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 : ℤ)
    (h1 : f1 ^ 2 - 4 * f2 * f0 = u1 ^ 2 - 4 * u2 * u0)
    (h2 : g1 ^ 2 - 4 * g2 * g0 = v1 ^ 2 - 4 * v2 * v0)
    (h3 : 2 * f2 * g0 - f1 * g1 + 2 * f0 * g2 = 0)
    (h4 : 2 * u2 * v0 - u1 * v1 + 2 * u0 * v2 = 0) :
    -2 * f2 * T1 f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 - f1 * T3 f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 = T3 f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 * u1 - 2 * T4 f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 * u2 := by
  simp only [T1, T2, T3, T4]
  linear_combination (-2*f1*g1*v2 + 2*f1*g2*v1 + 8*f2*g0*g2 + 8*f2*g0*v2 - 2*f2*g1^2 - 2*f2*g1*v1) * h1 + (16*f0*f2*g2 - 4*f1^2*g2 + 4*f1*g1*u2 - 4*f1*g2*u1 - 16*f2*g0*u2 + 4*f2*g1*u1) * h4

lemma Ef4 (f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 : ℤ)
    (h1 : f1 ^ 2 - 4 * f2 * f0 = u1 ^ 2 - 4 * u2 * u0)
    (h2 : g1 ^ 2 - 4 * g2 * g0 = v1 ^ 2 - 4 * v2 * v0)
    (h3 : 2 * f2 * g0 - f1 * g1 + 2 * f0 * g2 = 0)
    (h4 : 2 * u2 * v0 - u1 * v1 + 2 * u0 * v2 = 0) :
    -2 * f2 * T2 f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 - f1 * T4 f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 = 2 * T3 f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 * u0 - T4 f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 * u1 := by
  simp only [T1, T2, T3, T4]
  linear_combination (4*f1*g0*g2 - f1*g1^2 - f1*g1*v1 + 4*f1*g2*v0 + 4*f2*g0*v1 - 4*f2*g1*v0) * h1 + (8*f0*f2*g1 - 2*f1^2*g1 + 2*f1*g1*u1 - 8*f1*g2*u0 - 8*f2*g0*u1 + 8*f2*g1*u0) * h4

lemma Eg1 (f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 : ℤ)
    (h1 : f1 ^ 2 - 4 * f2 * f0 = u1 ^ 2 - 4 * u2 * u0)
    (h2 : g1 ^ 2 - 4 * g2 * g0 = v1 ^ 2 - 4 * v2 * v0)
    (h3 : 2 * f2 * g0 - f1 * g1 + 2 * f0 * g2 = 0)
    (h4 : 2 * u2 * v0 - u1 * v1 + 2 * u0 * v2 = 0) :
    g1 * T1 f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 + 2 * g0 * T3 f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 = T1 f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 * v1 - 2 * T2 f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 * v2 := by
  simp only [T1, T2, T3, T4]
  linear_combination (-4*f0*f2*g1 - 4*f0*g1*u2 + 4*f0*g2*u1 + f1^2*g1 + 4*f1*g0*u2 - f1*g1*u1) * h2 + (8*g0*g2*u1 + 8*g0*u1*v2 - 8*g0*u2*v1 - 2*g1^2*u1 - 8*g1*u0*v2 + 2*g1*u1*v1) * h3

lemma Eg2 (f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 : ℤ)
    (h1 : f1 ^ 2 - 4 * f2 * f0 = u1 ^ 2 - 4 * u2 * u0)
    (h2 : g1 ^ 2 - 4 * g2 * g0 = v1 ^ 2 - 4 * v2 * v0)
    (h3 : 2 * f2 * g0 - f1 * g1 + 2 * f0 * g2 = 0)
    (h4 : 2 * u2 * v0 - u1 * v1 + 2 * u0 * v2 = 0) :
    g1 * T2 f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 + 2 * g0 * T4 f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 = 2 * T1 f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 * v0 - T2 f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 * v1 := by
  simp only [T1, T2, T3, T4]
  linear_combination (-8*f0*f2*g0 - 2*f0*g1*u1 + 8*f0*g2*u0 + 2*f1^2*g0 + 2*f1*g0*u1 - 2*f1*g1*u0) * h2 + (16*g0*g2*u0 + 4*g0*u1*v1 - 16*g0*u2*v0 - 4*g1^2*u0 - 4*g1*u0*v1 + 4*g1*u1*v0) * h3

lemma Eg3 (f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 : ℤ)
    (h1 : f1 ^ 2 - 4 * f2 * f0 = u1 ^ 2 - 4 * u2 * u0)
    (h2 : g1 ^ 2 - 4 * g2 * g0 = v1 ^ 2 - 4 * v2 * v0)
    (h3 : 2 * f2 * g0 - f1 * g1 + 2 * f0 * g2 = 0)
    (h4 : 2 * u2 * v0 - u1 * v1 + 2 * u0 * v2 = 0) :
    -2 * g2 * T1 f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 - g1 * T3 f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 = T3 f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 * v1 - 2 * T4 f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 * v2 := by
  simp only [T1, T2, T3, T4]
  linear_combination (8*f0*f2*g2 - 2*f1^2*g2 + 2*f1*g1*u2 - 2*f1*g2*u1 - 8*f2*g0*u2 + 2*f2*g1*u1) * h2 + (-16*g0*g2*u2 + 4*g1^2*u2 - 4*g1*u1*v2 + 4*g1*u2*v1 + 16*g2*u0*v2 - 4*g2*u1*v1) * h3

lemma Eg4 (f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 : ℤ)
    (h1 : f1 ^ 2 - 4 * f2 * f0 = u1 ^ 2 - 4 * u2 * u0)
    (h2 : g1 ^ 2 - 4 * g2 * g0 = v1 ^ 2 - 4 * v2 * v0)
    (h3 : 2 * f2 * g0 - f1 * g1 + 2 * f0 * g2 = 0)
    (h4 : 2 * u2 * v0 - u1 * v1 + 2 * u0 * v2 = 0) :
    -2 * g2 * T2 f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 - g1 * T4 f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 = 2 * T3 f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 * v0 - T4 f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 * v1 := by
  simp only [T1, T2, T3, T4]
  linear_combination (4*f0*f2*g1 - f1^2*g1 + f1*g1*u1 - 4*f1*g2*u0 - 4*f2*g0*u1 + 4*f2*g1*u0) * h2 + (-8*g0*g2*u1 + 2*g1^2*u1 - 2*g1*u1*v1 + 8*g1*u2*v0 + 8*g2*u0*v1 - 8*g2*u1*v0) * h3

set_option maxHeartbeats 4000000 in
lemma detsum (f2 f1 f0 g2 g1 g0 u2 u1 u0 v2 v1 v0 : ℤ)
    (h1 : f1 ^ 2 - 4 * f2 * f0 = u1 ^ 2 - 4 * u2 * u0)
    (h2 : g1 ^ 2 - 4 * g2 * g0 = v1 ^ 2 - 4 * v2 * v0)
    (h3 : 2 * f2 * g0 - f1 * g1 + 2 * f0 * g2 = 0)
    (h4 : 2 * u2 * v0 - u1 * v1 + 2 * u0 * v2 = 0) :
    DT f2 f1 f0 g2 g1 g0 (1 * u2) (1 * u1) (1 * u0) (1 * v2) (1 * v1) (1 * v0) + DT f2 f1 f0 g2 g1 g0 (1 * u2) (1 * u1) (1 * u0) ((-1) * v2) ((-1) * v1) ((-1) * v0) + DT f2 f1 f0 g2 g1 g0 ((-1) * u2) ((-1) * u1) ((-1) * u0) (1 * v2) (1 * v1) (1 * v0) + DT f2 f1 f0 g2 g1 g0 ((-1) * u2) ((-1) * u1) ((-1) * u0) ((-1) * v2) ((-1) * v1) ((-1) * v0) =
      16 * (f1 ^ 2 - 4 * f2 * f0) ^ 2 * (g1 ^ 2 - 4 * g2 * g0) ^ 2 := by
  simp only [DT, T1, T2, T3, T4]
  linear_combination (256*f0*f2*g0^2*g2^2 - 128*f0*f2*g0*g1^2*g2 + 256*f0*f2*g0*g2*v0*v2 - 64*f0*f2*g0*g2*v1^2 + 16*f0*f2*g1^4 - 64*f0*f2*g1^2*v0*v2 + 16*f0*f2*g1^2*v1^2 - 64*f1^2*g0^2*g2^2 + 32*f1^2*g0*g1^2*g2 - 64*f1^2*g0*g2*v0*v2 + 16*f1^2*g0*g2*v1^2 - 4*f1^2*g1^4 + 16*f1^2*g1^2*v0*v2 - 4*f1^2*g1^2*v1^2) * h1 + (512*f0^2*f2^2*g0*g2 - 128*f0^2*f2^2*g1^2 - 256*f0*f1^2*f2*g0*g2 + 64*f0*f1^2*f2*g1^2 + 32*f1^4*g0*g2 - 8*f1^4*g1^2) * h2

lemma GG (q2 q1 q0 w2 w1 w0 t1 t2 t3 t4 : ℤ)
    (E11 : q1 * t1 + 2 * q0 * t3 = t1 * w1 - 2 * t2 * w2)
    (E12 : q1 * t2 + 2 * q0 * t4 = 2 * t1 * w0 - t2 * w1)
    (E21 : -2 * q2 * t1 - q1 * t3 = t3 * w1 - 2 * t4 * w2)
    (E22 : -2 * q2 * t2 - q1 * t4 = 2 * t3 * w0 - t4 * w1) :
    q2 * t1 ^ 2 + q1 * t1 * t3 + q0 * t3 ^ 2 = (t1 * t4 - t2 * t3) * w2 ∧
    2 * q2 * t1 * t2 + q1 * (t1 * t4 + t2 * t3) + 2 * q0 * t3 * t4 = (t1 * t4 - t2 * t3) * w1 ∧
    q2 * t2 ^ 2 + q1 * t2 * t4 + q0 * t4 ^ 2 = (t1 * t4 - t2 * t3) * w0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h : 2 * (q2 * t1 ^ 2 + q1 * t1 * t3 + q0 * t3 ^ 2) = 2 * ((t1 * t4 - t2 * t3) * w2) := by
      linear_combination t3 * E11 - t1 * E21
    linarith
  · have h : 2 * (2 * q2 * t1 * t2 + q1 * (t1 * t4 + t2 * t3) + 2 * q0 * t3 * t4) =
        2 * ((t1 * t4 - t2 * t3) * w1) := by
      linear_combination t3 * E12 - t1 * E22 + t4 * E11 - t2 * E21
    linarith
  · have h : 2 * (q2 * t2 ^ 2 + q1 * t2 * t4 + q0 * t4 ^ 2) = 2 * ((t1 * t4 - t2 * t3) * w0) := by
      linear_combination t4 * E12 - t2 * E22
    linarith

lemma FF (f u : BQF) (t1 t2 t3 t4 : ℤ) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hD : t1 * t4 - t2 * t3 ≠ 0)
    (c1 : f.c₂ * t1 ^ 2 + f.c₁ * t1 * t3 + f.c₀ * t3 ^ 2 = (t1 * t4 - t2 * t3) * (s * u.c₂))
    (c2 : 2 * f.c₂ * t1 * t2 + f.c₁ * (t1 * t4 + t2 * t3) + 2 * f.c₀ * t3 * t4 =
      (t1 * t4 - t2 * t3) * (s * u.c₁))
    (c3 : f.c₂ * t2 ^ 2 + f.c₁ * t2 * t4 + f.c₀ * t4 ^ 2 = (t1 * t4 - t2 * t3) * (s * u.c₀)) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ x y : ℝ, f.subst t1 t2 t3 t4 x y = ε * u.eval x y := by
  have hDR : ((t1 : ℝ) * t4 - t2 * t3) ≠ 0 := by exact_mod_cast hD
  have habs : 0 < |((t1 : ℝ) * t4 - t2 * t3)| := abs_pos.mpr hDR
  have hr2 : Real.sqrt |((t1 : ℝ) * t4 - t2 * t3)| ^ 2 = |((t1 : ℝ) * t4 - t2 * t3)| :=
    Real.sq_sqrt habs.le
  have hr : Real.sqrt |((t1 : ℝ) * t4 - t2 * t3)| ≠ 0 := (Real.sqrt_pos.mpr habs).ne'
  have c1' : (f.c₂ : ℝ) * t1 ^ 2 + f.c₁ * t1 * t3 + f.c₀ * t3 ^ 2 =
      (t1 * t4 - t2 * t3) * (s * u.c₂) := by exact_mod_cast c1
  have c2' : 2 * (f.c₂ : ℝ) * t1 * t2 + f.c₁ * (t1 * t4 + t2 * t3) + 2 * f.c₀ * t3 * t4 =
      (t1 * t4 - t2 * t3) * (s * u.c₁) := by exact_mod_cast c2
  have c3' : (f.c₂ : ℝ) * t2 ^ 2 + f.c₁ * t2 * t4 + f.c₀ * t4 ^ 2 =
      (t1 * t4 - t2 * t3) * (s * u.c₀) := by exact_mod_cast c3
  refine ⟨s * (((t1 : ℝ) * t4 - t2 * t3) / |((t1 : ℝ) * t4 - t2 * t3)|), ?_, ?_⟩
  · have hq : ((t1 : ℝ) * t4 - t2 * t3) / |((t1 : ℝ) * t4 - t2 * t3)| = 1 ∨
        ((t1 : ℝ) * t4 - t2 * t3) / |((t1 : ℝ) * t4 - t2 * t3)| = -1 := by
      rcases lt_or_gt_of_ne hDR with h | h
      · right; rw [abs_of_neg h]; field_simp
      · left; rw [abs_of_pos h]; field_simp
    rcases hs with rfl | rfl <;> rcases hq with h | h <;> rw [h] <;> norm_num
  · intro x y
    generalize hR : Real.sqrt |((t1 : ℝ) * t4 - t2 * t3)| = r at hr2 hr
    generalize hA : |((t1 : ℝ) * t4 - t2 * t3)| = a at hr2 habs
    have e : f.subst t1 t2 t3 t4 x y = ((f.c₂ : ℝ) * (t1 * x + t2 * y) ^ 2 +
        f.c₁ * (t1 * x + t2 * y) * (t3 * x + t4 * y) + f.c₀ * (t3 * x + t4 * y) ^ 2) / r ^ 2 := by
      unfold BQF.subst BQF.eval
      rw [hR]
      field_simp
    have key : ((f.c₂ : ℝ) * (t1 * x + t2 * y) ^ 2 +
        f.c₁ * (t1 * x + t2 * y) * (t3 * x + t4 * y) + f.c₀ * (t3 * x + t4 * y) ^ 2) =
        ((t1 : ℝ) * t4 - t2 * t3) * (s * u.eval x y) := by
      unfold BQF.eval
      linear_combination x ^ 2 * c1' + x * y * c2' + y ^ 2 * c3'
    rw [e, key, hr2]
    ring

lemma fin (f g u v : BQF) (s1 s2 : ℤ) (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1)
    (h1 : f.c₁ ^ 2 - 4 * f.c₂ * f.c₀ = u.c₁ ^ 2 - 4 * u.c₂ * u.c₀)
    (h2 : g.c₁ ^ 2 - 4 * g.c₂ * g.c₀ = v.c₁ ^ 2 - 4 * v.c₂ * v.c₀)
    (h3 : 2 * f.c₂ * g.c₀ - f.c₁ * g.c₁ + 2 * f.c₀ * g.c₂ = 0)
    (h4 : 2 * u.c₂ * v.c₀ - u.c₁ * v.c₁ + 2 * u.c₀ * v.c₂ = 0)
    (hD : DT f.c₂ f.c₁ f.c₀ g.c₂ g.c₁ g.c₀ (s1 * u.c₂) (s1 * u.c₁) (s1 * u.c₀)
      (s2 * v.c₂) (s2 * v.c₁) (s2 * v.c₀) ≠ 0) :
    ∃ t₁ t₂ t₃ t₄ : ℤ, t₁ * t₄ - t₂ * t₃ ≠ 0 ∧
      ∃ ε₁ ε₂ : ℝ, (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧
        ∀ x y : ℝ, f.subst t₁ t₂ t₃ t₄ x y = ε₁ * u.eval x y ∧
          g.subst t₁ t₂ t₃ t₄ x y = ε₂ * v.eval x y := by
  have h1' : f.c₁ ^ 2 - 4 * f.c₂ * f.c₀ =
      (s1 * u.c₁) ^ 2 - 4 * (s1 * u.c₂) * (s1 * u.c₀) := by
    rcases hs1 with rfl | rfl <;> linear_combination h1
  have h2' : g.c₁ ^ 2 - 4 * g.c₂ * g.c₀ =
      (s2 * v.c₁) ^ 2 - 4 * (s2 * v.c₂) * (s2 * v.c₀) := by
    rcases hs2 with rfl | rfl <;> linear_combination h2
  have h4' : 2 * (s1 * u.c₂) * (s2 * v.c₀) - (s1 * u.c₁) * (s2 * v.c₁) +
      2 * (s1 * u.c₀) * (s2 * v.c₂) = 0 := by
    linear_combination (s1 * s2) * h4
  obtain ⟨a1, a2, a3⟩ := GG _ _ _ _ _ _ _ _ _ _
    (Ef1 _ _ _ _ _ _ _ _ _ _ _ _ h1' h2' h3 h4') (Ef2 _ _ _ _ _ _ _ _ _ _ _ _ h1' h2' h3 h4')
    (Ef3 _ _ _ _ _ _ _ _ _ _ _ _ h1' h2' h3 h4') (Ef4 _ _ _ _ _ _ _ _ _ _ _ _ h1' h2' h3 h4')
  obtain ⟨b1, b2, b3⟩ := GG _ _ _ _ _ _ _ _ _ _
    (Eg1 _ _ _ _ _ _ _ _ _ _ _ _ h1' h2' h3 h4') (Eg2 _ _ _ _ _ _ _ _ _ _ _ _ h1' h2' h3 h4')
    (Eg3 _ _ _ _ _ _ _ _ _ _ _ _ h1' h2' h3 h4') (Eg4 _ _ _ _ _ _ _ _ _ _ _ _ h1' h2' h3 h4')
  unfold DT at hD
  obtain ⟨ε₁, he1, H1⟩ := FF f u _ _ _ _ s1 hs1 hD a1 a2 a3
  obtain ⟨ε₂, he2, H2⟩ := FF g v _ _ _ _ s2 hs2 hD b1 b2 b3
  exact ⟨_, _, _, _, hD, ε₁, ε₂, he1, he2, fun x y => ⟨H1 x y, H2 x y⟩⟩

theorem aux (f g u v : BQF) (hf : f.disc ≠ 0) (hg : g.disc ≠ 0) (h3 : jointDisc f g = 0)
    (h1 : f.disc = u.disc) (h2 : g.disc = v.disc) (h4 : jointDisc u v = 0) :
    ∃ t₁ t₂ t₃ t₄ : ℤ, t₁ * t₄ - t₂ * t₃ ≠ 0 ∧
      ∃ ε₁ ε₂ : ℝ, (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧
        ∀ x y : ℝ, f.subst t₁ t₂ t₃ t₄ x y = ε₁ * u.eval x y ∧
          g.subst t₁ t₂ t₃ t₄ x y = ε₂ * v.eval x y := by
  unfold BQF.disc at hf hg h1 h2
  unfold jointDisc at h3 h4
  have S := detsum f.c₂ f.c₁ f.c₀ g.c₂ g.c₁ g.c₀ u.c₂ u.c₁ u.c₀ v.c₂ v.c₁ v.c₀ h1 h2 h3 h4
  have hne : 16 * (f.c₁ ^ 2 - 4 * f.c₂ * f.c₀) ^ 2 * (g.c₁ ^ 2 - 4 * g.c₂ * g.c₀) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hf)) (pow_ne_zero 2 hg)
  by_cases d1 : DT f.c₂ f.c₁ f.c₀ g.c₂ g.c₁ g.c₀ (1 * u.c₂) (1 * u.c₁) (1 * u.c₀)
      (1 * v.c₂) (1 * v.c₁) (1 * v.c₀) = 0
  · by_cases d2 : DT f.c₂ f.c₁ f.c₀ g.c₂ g.c₁ g.c₀ (1 * u.c₂) (1 * u.c₁) (1 * u.c₀)
        ((-1) * v.c₂) ((-1) * v.c₁) ((-1) * v.c₀) = 0
    · by_cases d3 : DT f.c₂ f.c₁ f.c₀ g.c₂ g.c₁ g.c₀ ((-1) * u.c₂) ((-1) * u.c₁) ((-1) * u.c₀)
          (1 * v.c₂) (1 * v.c₁) (1 * v.c₀) = 0
      · by_cases d4 : DT f.c₂ f.c₁ f.c₀ g.c₂ g.c₁ g.c₀ ((-1) * u.c₂) ((-1) * u.c₁)
            ((-1) * u.c₀) ((-1) * v.c₂) ((-1) * v.c₁) ((-1) * v.c₀) = 0
        · rw [d1, d2, d3, d4] at S
          exact (hne (by rw [← S]; norm_num)).elim
        · exact fin f g u v (-1) (-1) (Or.inr rfl) (Or.inr rfl) h1 h2 h3 h4 d4
      · exact fin f g u v (-1) 1 (Or.inr rfl) (Or.inl rfl) h1 h2 h3 h4 d3
    · exact fin f g u v 1 (-1) (Or.inl rfl) (Or.inr rfl) h1 h2 h3 h4 d2
  · exact fin f g u v 1 1 (Or.inl rfl) (Or.inl rfl) h1 h2 h3 h4 d1

end OMA.W266

theorem OMA.solution : type_of% @OMA.S_mo_281445.main := by
  intro f g u v _ _ _ _ hf hg h3 h1 h2 h4
  exact OMA.W266.aux f g u v hf hg h3 h1 h2 h4
