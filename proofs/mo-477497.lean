import OMAStatements.S_mo_477497

/-!
Twin circles in a complete quadrilateral (MathOverflow 477497, question by LordMike;
see also the answer by brainjam, https://mathoverflow.net/a/481337).

Proof: put the origin at `E` and use the "dual" coordinates `(⟪P - E, A - E⟫, ⟪P - E, D - E⟫)`.
In these coordinates every circumcentre has a simple closed form, and the three circumradii
(through `E, O₁, O₂`, `F, O₃, O₄` and `O₁, O₂, O₃`) and the concyclicity of `O₁ … O₄`
reduce to rational identities in the Gram entries.
-/

namespace OMA.MO477497

def Qf (g11 g12 g22 x y : ℝ) : ℝ := g22 * x ^ 2 - 2 * g12 * x * y + g11 * y ^ 2

def D3 (x0 y0 x1 y1 x2 y2 : ℝ) : ℝ := (x1 - x0) * (y2 - y0) - (y1 - y0) * (x2 - x0)

def cocyc (g11 g12 g22 x0 y0 x1 y1 x2 y2 x3 y3 : ℝ) : ℝ :=
  Qf g11 g12 g22 x0 y0 * D3 x1 y1 x2 y2 x3 y3 - Qf g11 g12 g22 x1 y1 * D3 x0 y0 x2 y2 x3 y3
  + Qf g11 g12 g22 x2 y2 * D3 x0 y0 x1 y1 x3 y3 - Qf g11 g12 g22 x3 y3 * D3 x0 y0 x1 y1 x2 y2

section alg
variable (g11 g12 g22 b c α1 β1 α2 β2 α3 β3 α4 β4 αF βF : ℝ)
  (hbc : b - c ≠ 0)
  (h1 : α1 = g11 / 2) (h1' : β1 = g22 / 2)
  (h2 : α2 = b * g11 / 2) (h2' : β2 = c * g22 / 2)
  (h3 : α3 = (b + 1) * g11 / 2)
  (h3' : β3 = g12 + (b - 1) * g11 / 2 + c * (b - 1) / (b - c) * (g11 - 2 * g12 + g22) / 2)
  (h4 : α4 = (c + 1) * g22 / 2 + g12 - g22 + b * (1 - c) / (b - c) * (g11 - 2 * g12 + g22) / 2)
  (h4' : β4 = (c + 1) * g22 / 2)
  (hF : αF = (b * (1 - c) * g11 + c * (b - 1) * g12) / (b - c))
  (hF' : βF = (b * (1 - c) * g12 + c * (b - 1) * g22) / (b - c))
include hbc h1 h1' h2 h2' h3 h3' h4 h4' hF hF'

lemma alg_DE : D3 0 0 α1 β1 α2 β2 = g11 * g22 * (c - b) / 4 := by
  subst_vars; unfold D3; ring

lemma alg_DF : D3 αF βF α3 β3 α4 β4 = (b - 1) * (1 - c) * (g11 - 2 * g12 + g22) *
    (b ^ 2 * g11 - 2 * b * c * g12 + c ^ 2 * g22) / (4 * (b - c) ^ 2) := by
  subst_vars; unfold D3; field_simp; ring

lemma alg_DZ : D3 α1 β1 α2 β2 α3 β3 = g11 * b *
    ((b - 1) ^ 2 * g11 + 2 * (b - 1) * (1 - c) * g12 + (1 - c) ^ 2 * g22) / (4 * (b - c)) := by
  subst_vars; unfold D3; field_simp; ring

lemma q_E1 : Qf g11 g12 g22 (0 - α1) (0 - β1) = g11 * g22 * (g11 - 2 * g12 + g22) / 4 := by
  subst_vars; unfold Qf; field_simp; ring

lemma q_12 : Qf g11 g12 g22 (α1 - α2) (β1 - β2) = g11 * g22 * ((b - 1) ^ 2 * g11 + 2 * (b - 1) * (1 - c) * g12 + (1 - c) ^ 2 * g22) / 4 := by
  subst_vars; unfold Qf; field_simp; ring

lemma q_2E : Qf g11 g12 g22 (α2 - 0) (β2 - 0) = g11 * g22 * (b ^ 2 * g11 - 2 * b * c * g12 + c ^ 2 * g22) / 4 := by
  subst_vars; unfold Qf; field_simp; ring

lemma q_F3 : Qf g11 g12 g22 (αF - α3) (βF - β3) = (b - 1) ^ 2 * g11 * (g11 - 2 * g12 + g22) * (b ^ 2 * g11 - 2 * b * c * g12 + c ^ 2 * g22) / (4 * (b - c) ^ 2) := by
  subst_vars; unfold Qf; field_simp; ring

lemma q_34 : Qf g11 g12 g22 (α3 - α4) (β3 - β4) = (g11 - 2 * g12 + g22) * (b ^ 2 * g11 - 2 * b * c * g12 + c ^ 2 * g22) * ((b - 1) ^ 2 * g11 + 2 * (b - 1) * (1 - c) * g12 + (1 - c) ^ 2 * g22) / (4 * (b - c) ^ 2) := by
  subst_vars; unfold Qf; field_simp; ring

lemma q_4F : Qf g11 g12 g22 (α4 - αF) (β4 - βF) = (1 - c) ^ 2 * g22 * (g11 - 2 * g12 + g22) * (b ^ 2 * g11 - 2 * b * c * g12 + c ^ 2 * g22) / (4 * (b - c) ^ 2) := by
  subst_vars; unfold Qf; field_simp; ring

lemma q_23 : Qf g11 g12 g22 (α2 - α3) (β2 - β3) = g11 * (b ^ 2 * g11 - 2 * b * c * g12 + c ^ 2 * g22) * ((b - 1) ^ 2 * g11 + 2 * (b - 1) * (1 - c) * g12 + (1 - c) ^ 2 * g22) / (4 * (b - c) ^ 2) := by
  subst_vars; unfold Qf; field_simp; ring

lemma q_31 : Qf g11 g12 g22 (α3 - α1) (β3 - β1) = b ^ 2 * g11 * (g11 - 2 * g12 + g22) * ((b - 1) ^ 2 * g11 + 2 * (b - 1) * (1 - c) * g12 + (1 - c) ^ 2 * g22) / (4 * (b - c) ^ 2) := by
  subst_vars; unfold Qf; field_simp; ring

lemma alg_A1 : Qf g11 g12 g22 (0 - α1) (0 - β1) * Qf g11 g12 g22 (α1 - α2) (β1 - β2) *
    Qf g11 g12 g22 (α2 - 0) (β2 - 0) * (D3 αF βF α3 β3 α4 β4) ^ 2 =
    Qf g11 g12 g22 (αF - α3) (βF - β3) * Qf g11 g12 g22 (α3 - α4) (β3 - β4) *
    Qf g11 g12 g22 (α4 - αF) (β4 - βF) * (D3 0 0 α1 β1 α2 β2) ^ 2 := by
  rw [q_E1 g11 g12 g22 b c α1 β1 α2 β2 α3 β3 α4 β4 αF βF hbc h1 h1' h2 h2' h3 h3' h4 h4' hF hF',
    q_12 g11 g12 g22 b c α1 β1 α2 β2 α3 β3 α4 β4 αF βF hbc h1 h1' h2 h2' h3 h3' h4 h4' hF hF',
    q_2E g11 g12 g22 b c α1 β1 α2 β2 α3 β3 α4 β4 αF βF hbc h1 h1' h2 h2' h3 h3' h4 h4' hF hF',
    q_F3 g11 g12 g22 b c α1 β1 α2 β2 α3 β3 α4 β4 αF βF hbc h1 h1' h2 h2' h3 h3' h4 h4' hF hF',
    q_34 g11 g12 g22 b c α1 β1 α2 β2 α3 β3 α4 β4 αF βF hbc h1 h1' h2 h2' h3 h3' h4 h4' hF hF',
    q_4F g11 g12 g22 b c α1 β1 α2 β2 α3 β3 α4 β4 αF βF hbc h1 h1' h2 h2' h3 h3' h4 h4' hF hF',
    alg_DE g11 g12 g22 b c α1 β1 α2 β2 α3 β3 α4 β4 αF βF hbc h1 h1' h2 h2' h3 h3' h4 h4' hF hF',
    alg_DF g11 g12 g22 b c α1 β1 α2 β2 α3 β3 α4 β4 αF βF hbc h1 h1' h2 h2' h3 h3' h4 h4' hF hF']
  field_simp; ring

lemma alg_A2 : Qf g11 g12 g22 (0 - α1) (0 - β1) * Qf g11 g12 g22 (α1 - α2) (β1 - β2) *
    Qf g11 g12 g22 (α2 - 0) (β2 - 0) * (D3 α1 β1 α2 β2 α3 β3) ^ 2 =
    Qf g11 g12 g22 (α1 - α2) (β1 - β2) * Qf g11 g12 g22 (α2 - α3) (β2 - β3) *
    Qf g11 g12 g22 (α3 - α1) (β3 - β1) * (D3 0 0 α1 β1 α2 β2) ^ 2 := by
  rw [q_E1 g11 g12 g22 b c α1 β1 α2 β2 α3 β3 α4 β4 αF βF hbc h1 h1' h2 h2' h3 h3' h4 h4' hF hF',
    q_12 g11 g12 g22 b c α1 β1 α2 β2 α3 β3 α4 β4 αF βF hbc h1 h1' h2 h2' h3 h3' h4 h4' hF hF',
    q_2E g11 g12 g22 b c α1 β1 α2 β2 α3 β3 α4 β4 αF βF hbc h1 h1' h2 h2' h3 h3' h4 h4' hF hF',
    q_23 g11 g12 g22 b c α1 β1 α2 β2 α3 β3 α4 β4 αF βF hbc h1 h1' h2 h2' h3 h3' h4 h4' hF hF',
    q_31 g11 g12 g22 b c α1 β1 α2 β2 α3 β3 α4 β4 αF βF hbc h1 h1' h2 h2' h3 h3' h4 h4' hF hF',
    alg_DE g11 g12 g22 b c α1 β1 α2 β2 α3 β3 α4 β4 αF βF hbc h1 h1' h2 h2' h3 h3' h4 h4' hF hF',
    alg_DZ g11 g12 g22 b c α1 β1 α2 β2 α3 β3 α4 β4 αF βF hbc h1 h1' h2 h2' h3 h3' h4 h4' hF hF']
  field_simp; ring

omit hF hF' in
lemma alg_A3 : cocyc g11 g12 g22 α1 β1 α2 β2 α3 β3 α4 β4 = 0 := by
  subst_vars; unfold cocyc D3 Qf; field_simp; ring

end alg

def sqd (x0 y0 x1 y1 : ℝ) : ℝ := Qf 1 0 1 (x0 - x1) (y0 - y1)

lemma circ (p0 p1 q0 q1 s0 s1 : ℝ) (h : D3 p0 p1 q0 q1 s0 s1 ≠ 0) :
    ∃ w0 w1 : ℝ, sqd w0 w1 p0 p1 = sqd p0 p1 q0 q1 * sqd q0 q1 s0 s1 * sqd s0 s1 p0 p1 /
        (4 * (D3 p0 p1 q0 q1 s0 s1) ^ 2) ∧
      sqd w0 w1 q0 q1 = sqd p0 p1 q0 q1 * sqd q0 q1 s0 s1 * sqd s0 s1 p0 p1 /
        (4 * (D3 p0 p1 q0 q1 s0 s1) ^ 2) ∧
      sqd w0 w1 s0 s1 = sqd p0 p1 q0 q1 * sqd q0 q1 s0 s1 * sqd s0 s1 p0 p1 /
        (4 * (D3 p0 p1 q0 q1 s0 s1) ^ 2) := by
  unfold D3 at h
  refine ⟨p0 + (((q0 - p0) ^ 2 + (q1 - p1) ^ 2) * (s1 - p1) - ((s0 - p0) ^ 2 + (s1 - p1) ^ 2) * (q1 - p1))
      / (2 * ((q0 - p0) * (s1 - p1) - (q1 - p1) * (s0 - p0))),
    p1 + (((s0 - p0) ^ 2 + (s1 - p1) ^ 2) * (q0 - p0) - ((q0 - p0) ^ 2 + (q1 - p1) ^ 2) * (s0 - p0))
      / (2 * ((q0 - p0) * (s1 - p1) - (q1 - p1) * (s0 - p0))), ?_, ?_, ?_⟩ <;>
  · unfold sqd Qf D3; field_simp; ring

lemma conc (w0 w1 p0 p1 q0 q1 s0 s1 u0 u1 ρ : ℝ) (h : D3 p0 p1 q0 q1 s0 s1 ≠ 0)
    (hp : sqd w0 w1 p0 p1 = ρ) (hq : sqd w0 w1 q0 q1 = ρ) (hs : sqd w0 w1 s0 s1 = ρ)
    (hc : cocyc 1 0 1 p0 p1 q0 q1 s0 s1 u0 u1 = 0) : sqd w0 w1 u0 u1 = ρ := by
  have : (sqd w0 w1 u0 u1 - ρ) * D3 p0 p1 q0 q1 s0 s1 = 0 := by
    unfold sqd at hp hq hs ⊢; unfold cocyc at hc
    linear_combination (norm := skip) D3 q0 q1 s0 s1 u0 u1 * hp - D3 p0 p1 s0 s1 u0 u1 * hq
      + D3 p0 p1 q0 q1 u0 u1 * hs - hc
    unfold Qf D3; ring
  rcases mul_eq_zero.1 this with h1 | h1
  · linarith
  · exact absurd h1 h

section conv
variable (a0 a1 d0 d1 g11 g12 g22 : ℝ) (hg11 : g11 = a0 ^ 2 + a1 ^ 2)
  (hg12 : g12 = a0 * d0 + a1 * d1) (hg22 : g22 = d0 ^ 2 + d1 ^ 2)
include hg11 hg12 hg22

lemma conv_Q (x y u v : ℝ) (hu : u = x * a0 + y * a1) (hv : v = x * d0 + y * d1) :
    (a0 * d1 - a1 * d0) ^ 2 * Qf 1 0 1 x y = Qf g11 g12 g22 u v := by
  subst_vars; unfold Qf; ring

lemma conv_sqd (x0 y0 x1 y1 u0 v0 u1 v1 : ℝ) (hu0 : u0 = x0 * a0 + y0 * a1)
    (hv0 : v0 = x0 * d0 + y0 * d1) (hu1 : u1 = x1 * a0 + y1 * a1) (hv1 : v1 = x1 * d0 + y1 * d1) :
    (a0 * d1 - a1 * d0) ^ 2 * sqd x0 y0 x1 y1 = Qf g11 g12 g22 (u0 - u1) (v0 - v1) := by
  subst_vars; unfold sqd Qf; ring

omit hg11 hg12 hg22 in
lemma conv_D (x0 y0 x1 y1 x2 y2 u0 v0 u1 v1 u2 v2 : ℝ) (hu0 : u0 = x0 * a0 + y0 * a1)
    (hv0 : v0 = x0 * d0 + y0 * d1) (hu1 : u1 = x1 * a0 + y1 * a1) (hv1 : v1 = x1 * d0 + y1 * d1)
    (hu2 : u2 = x2 * a0 + y2 * a1) (hv2 : v2 = x2 * d0 + y2 * d1) :
    (a0 * d1 - a1 * d0) * D3 x0 y0 x1 y1 x2 y2 = D3 u0 v0 u1 v1 u2 v2 := by
  subst_vars; unfold D3; ring

lemma conv_cocyc (x0 y0 x1 y1 x2 y2 x3 y3 u0 v0 u1 v1 u2 v2 u3 v3 : ℝ)
    (hu0 : u0 = x0 * a0 + y0 * a1) (hv0 : v0 = x0 * d0 + y0 * d1)
    (hu1 : u1 = x1 * a0 + y1 * a1) (hv1 : v1 = x1 * d0 + y1 * d1)
    (hu2 : u2 = x2 * a0 + y2 * a1) (hv2 : v2 = x2 * d0 + y2 * d1)
    (hu3 : u3 = x3 * a0 + y3 * a1) (hv3 : v3 = x3 * d0 + y3 * d1) :
    (a0 * d1 - a1 * d0) ^ 3 * cocyc 1 0 1 x0 y0 x1 y1 x2 y2 x3 y3 =
      cocyc g11 g12 g22 u0 v0 u1 v1 u2 v2 u3 v3 := by
  have q0 := conv_Q a0 a1 d0 d1 g11 g12 g22 hg11 hg12 hg22 x0 y0 u0 v0 hu0 hv0
  have q1 := conv_Q a0 a1 d0 d1 g11 g12 g22 hg11 hg12 hg22 x1 y1 u1 v1 hu1 hv1
  have q2 := conv_Q a0 a1 d0 d1 g11 g12 g22 hg11 hg12 hg22 x2 y2 u2 v2 hu2 hv2
  have q3 := conv_Q a0 a1 d0 d1 g11 g12 g22 hg11 hg12 hg22 x3 y3 u3 v3 hu3 hv3
  have e0 := conv_D a0 a1 d0 d1 x1 y1 x2 y2 x3 y3 u1 v1 u2 v2 u3 v3 hu1 hv1 hu2 hv2 hu3 hv3
  have e1 := conv_D a0 a1 d0 d1 x0 y0 x2 y2 x3 y3 u0 v0 u2 v2 u3 v3 hu0 hv0 hu2 hv2 hu3 hv3
  have e2 := conv_D a0 a1 d0 d1 x0 y0 x1 y1 x3 y3 u0 v0 u1 v1 u3 v3 hu0 hv0 hu1 hv1 hu3 hv3
  have e3 := conv_D a0 a1 d0 d1 x0 y0 x1 y1 x2 y2 u0 v0 u1 v1 u2 v2 hu0 hv0 hu1 hv1 hu2 hv2
  unfold cocyc
  linear_combination ((a0 * d1 - a1 * d0) * D3 x1 y1 x2 y2 x3 y3) * q0
    + Qf g11 g12 g22 u0 v0 * e0
    - ((a0 * d1 - a1 * d0) * D3 x0 y0 x2 y2 x3 y3) * q1 - Qf g11 g12 g22 u1 v1 * e1
    + ((a0 * d1 - a1 * d0) * D3 x0 y0 x1 y1 x3 y3) * q2 + Qf g11 g12 g22 u2 v2 * e2
    - ((a0 * d1 - a1 * d0) * D3 x0 y0 x1 y1 x2 y2) * q3 - Qf g11 g12 g22 u3 v3 * e3

end conv

lemma rho_conv (k s1 s2 s3 D : ℝ) (hk : k ≠ 0) :
    s1 * s2 * s3 / (4 * D ^ 2) = (k ^ 2 * s1) * (k ^ 2 * s2) * (k ^ 2 * s3) / (4 * k ^ 4 * (k * D) ^ 2) := by
  rcases eq_or_ne D 0 with hD | hD
  · subst hD; simp
  · field_simp

lemma sq_sum_ne (x y k : ℝ) (hk : k ≠ 0) (h : x = 0 → y = 0 → k = 0) : x ^ 2 + y ^ 2 ≠ 0 := by
  intro h0
  have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  exact hk (h hx hy)

lemma core (a0 a1 d0 d1 b c t p1 q1 p2 q2 p3 q3 p4 q4 : ℝ)
    (hκ : a0 * d1 - a1 * d0 ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hb1 : b ≠ 1) (hc1 : c ≠ 1)
    (hbc : b - c ≠ 0) (ht : t = c * (b - 1) / (b - c))
    (o1a : sqd p1 q1 0 0 = sqd p1 q1 a0 a1) (o1d : sqd p1 q1 0 0 = sqd p1 q1 d0 d1)
    (o2b : sqd p2 q2 0 0 = sqd p2 q2 (b * a0) (b * a1))
    (o2c : sqd p2 q2 0 0 = sqd p2 q2 (c * d0) (c * d1))
    (o3a : sqd p3 q3 ((1 - t) * a0 + t * d0) ((1 - t) * a1 + t * d1) = sqd p3 q3 a0 a1)
    (o3b : sqd p3 q3 ((1 - t) * a0 + t * d0) ((1 - t) * a1 + t * d1) = sqd p3 q3 (b * a0) (b * a1))
    (o4c : sqd p4 q4 ((1 - t) * a0 + t * d0) ((1 - t) * a1 + t * d1) = sqd p4 q4 (c * d0) (c * d1))
    (o4d : sqd p4 q4 ((1 - t) * a0 + t * d0) ((1 - t) * a1 + t * d1) = sqd p4 q4 d0 d1) :
    ∃ x0 x1 y0 y1 z0 z1 ρ : ℝ, sqd x0 x1 0 0 = ρ ∧ sqd x0 x1 p1 q1 = ρ ∧ sqd x0 x1 p2 q2 = ρ ∧
      sqd y0 y1 ((1 - t) * a0 + t * d0) ((1 - t) * a1 + t * d1) = ρ ∧ sqd y0 y1 p3 q3 = ρ ∧
      sqd y0 y1 p4 q4 = ρ ∧ sqd z0 z1 p1 q1 = ρ ∧ sqd z0 z1 p2 q2 = ρ ∧ sqd z0 z1 p3 q3 = ρ ∧
      sqd z0 z1 p4 q4 = ρ := by
  have hbc' : b - c ≠ 0 := hbc
  have htne : t ≠ 0 := by
    rw [ht]; exact div_ne_zero (mul_ne_zero hc0 (sub_ne_zero.2 hb1)) hbc
  have h1t : 1 - t = b * (1 - c) / (b - c) := by rw [ht]; field_simp; ring
  have h1tne : 1 - t ≠ 0 := by
    rw [h1t]; exact div_ne_zero (mul_ne_zero hb0 (sub_ne_zero.2 (Ne.symm hc1))) hbc
  set f0 := (1 - t) * a0 + t * d0 with hf0
  set f1 := (1 - t) * a1 + t * d1 with hf1
  obtain ⟨g11, hg11⟩ : ∃ g, g = a0 ^ 2 + a1 ^ 2 := ⟨_, rfl⟩
  obtain ⟨g12, hg12⟩ : ∃ g, g = a0 * d0 + a1 * d1 := ⟨_, rfl⟩
  obtain ⟨g22, hg22⟩ : ∃ g, g = d0 ^ 2 + d1 ^ 2 := ⟨_, rfl⟩
  obtain ⟨α1, hα1⟩ : ∃ g, g = p1 * a0 + q1 * a1 := ⟨_, rfl⟩
  obtain ⟨β1, hβ1⟩ : ∃ g, g = p1 * d0 + q1 * d1 := ⟨_, rfl⟩
  obtain ⟨α2, hα2⟩ : ∃ g, g = p2 * a0 + q2 * a1 := ⟨_, rfl⟩
  obtain ⟨β2, hβ2⟩ : ∃ g, g = p2 * d0 + q2 * d1 := ⟨_, rfl⟩
  obtain ⟨α3, hα3⟩ : ∃ g, g = p3 * a0 + q3 * a1 := ⟨_, rfl⟩
  obtain ⟨β3, hβ3⟩ : ∃ g, g = p3 * d0 + q3 * d1 := ⟨_, rfl⟩
  obtain ⟨α4, hα4⟩ : ∃ g, g = p4 * a0 + q4 * a1 := ⟨_, rfl⟩
  obtain ⟨β4, hβ4⟩ : ∃ g, g = p4 * d0 + q4 * d1 := ⟨_, rfl⟩
  obtain ⟨αF, hαF⟩ : ∃ g, g = f0 * a0 + f1 * a1 := ⟨_, rfl⟩
  obtain ⟨βF, hβF⟩ : ∃ g, g = f0 * d0 + f1 * d1 := ⟨_, rfl⟩
  have hE0 : (0 : ℝ) = 0 * a0 + 0 * a1 := by ring
  have hE1 : (0 : ℝ) = 0 * d0 + 0 * d1 := by ring
  unfold sqd Qf at o1a o1d o2b o2c o3a o3b o4c o4d
  -- dual coordinates
  have h1 : α1 = g11 / 2 := by rw [hα1, hg11]; linear_combination (1 / 2 : ℝ) * o1a
  have h1' : β1 = g22 / 2 := by rw [hβ1, hg22]; linear_combination (1 / 2 : ℝ) * o1d
  have h2 : α2 = b * g11 / 2 := by
    have : b * (α2 - b * g11 / 2) = 0 := by
      rw [hα2, hg11]; linear_combination (1 / 2 : ℝ) * o2b
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hb0)
  have h2' : β2 = c * g22 / 2 := by
    have : c * (β2 - c * g22 / 2) = 0 := by
      rw [hβ2, hg22]; linear_combination (1 / 2 : ℝ) * o2c
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hc0)
  have h3 : α3 = (b + 1) * g11 / 2 := by
    have : (b - 1) * (α3 - (b + 1) * g11 / 2) = 0 := by
      rw [hα3, hg11]; linear_combination (-1 / 2 : ℝ) * o3a + (1 / 2 : ℝ) * o3b
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hb1))
  have h3' : β3 = g12 + (b - 1) * g11 / 2 + c * (b - 1) / (b - c) * (g11 - 2 * g12 + g22) / 2 := by
    have : t * (2 * α3 - 2 * β3 + (t - 2) * g11 + 2 * (1 - t) * g12 + t * g22) = 0 := by
      rw [hα3, hβ3, hg11, hg12, hg22]; linear_combination o3a
    have := (mul_eq_zero.1 this).resolve_left htne
    rw [← ht]; rw [h3] at this; linear_combination (-1 / 2 : ℝ) * this
  have h4' : β4 = (c + 1) * g22 / 2 := by
    have : (c - 1) * (β4 - (c + 1) * g22 / 2) = 0 := by
      rw [hβ4, hg22]; linear_combination (-1 / 2 : ℝ) * o4d + (1 / 2 : ℝ) * o4c
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hc1))
  have h4 : α4 = (c + 1) * g22 / 2 + g12 - g22 + b * (1 - c) / (b - c) * (g11 - 2 * g12 + g22) / 2 := by
    have : (1 - t) * (2 * β4 - 2 * α4 + (1 - t) * g11 + 2 * t * g12 - (1 + t) * g22) = 0 := by
      rw [hα4, hβ4, hg11, hg12, hg22]; linear_combination o4d
    have := (mul_eq_zero.1 this).resolve_left h1tne
    rw [← h1t]; rw [h4'] at this; linear_combination (-1 / 2 : ℝ) * this
  have hF : αF = (b * (1 - c) * g11 + c * (b - 1) * g12) / (b - c) := by
    have : αF = (1 - t) * g11 + t * g12 := by rw [hαF, hg11, hg12, hf0, hf1]; ring
    rw [this, h1t, ht]; field_simp
  have hF' : βF = (b * (1 - c) * g12 + c * (b - 1) * g22) / (b - c) := by
    have : βF = (1 - t) * g12 + t * g22 := by rw [hβF, hg12, hg22, hf0, hf1]; ring
    rw [this, h1t, ht]; field_simp
  -- nondegeneracy
  have ng11 : g11 ≠ 0 := by
    rw [hg11]; exact sq_sum_ne a0 a1 _ hκ (fun h0 h1 => by rw [h0, h1]; ring)
  have ng22 : g22 ≠ 0 := by
    rw [hg22]; exact sq_sum_ne d0 d1 _ hκ (fun h0 h1 => by rw [h0, h1]; ring)
  have nL1 : g11 - 2 * g12 + g22 ≠ 0 := by
    have e : g11 - 2 * g12 + g22 = (a0 - d0) ^ 2 + (a1 - d1) ^ 2 := by rw [hg11, hg12, hg22]; ring
    rw [e]; exact sq_sum_ne _ _ _ hκ (fun h0 h1 => by linear_combination d1 * h0 - d0 * h1)
  have nL2 : b ^ 2 * g11 - 2 * b * c * g12 + c ^ 2 * g22 ≠ 0 := by
    have e : b ^ 2 * g11 - 2 * b * c * g12 + c ^ 2 * g22 = (b * a0 - c * d0) ^ 2 + (b * a1 - c * d1) ^ 2 := by
      rw [hg11, hg12, hg22]; ring
    rw [e]; exact sq_sum_ne _ _ _ (mul_ne_zero hb0 hκ) (fun h0 h1 => by linear_combination d1 * h0 - d0 * h1)
  have nW : (b - 1) ^ 2 * g11 + 2 * (b - 1) * (1 - c) * g12 + (1 - c) ^ 2 * g22 ≠ 0 := by
    have e : (b - 1) ^ 2 * g11 + 2 * (b - 1) * (1 - c) * g12 + (1 - c) ^ 2 * g22 =
        ((b - 1) * a0 + (1 - c) * d0) ^ 2 + ((b - 1) * a1 + (1 - c) * d1) ^ 2 := by
      rw [hg11, hg12, hg22]; ring
    rw [e]; exact sq_sum_ne _ _ _ (mul_ne_zero (sub_ne_zero.2 hb1) hκ)
      (fun h0 h1 => by linear_combination d1 * h0 - d0 * h1)
  have dE := conv_D a0 a1 d0 d1 0 0 p1 q1 p2 q2 0 0 α1 β1 α2 β2 hE0 hE1 hα1 hβ1 hα2 hβ2
  have dF := conv_D a0 a1 d0 d1 f0 f1 p3 q3 p4 q4 αF βF α3 β3 α4 β4 hαF hβF hα3 hβ3 hα4 hβ4
  have dZ := conv_D a0 a1 d0 d1 p1 q1 p2 q2 p3 q3 α1 β1 α2 β2 α3 β3 hα1 hβ1 hα2 hβ2 hα3 hβ3
  have vE := alg_DE g11 g12 g22 b c α1 β1 α2 β2 α3 β3 α4 β4 αF βF hbc h1 h1' h2 h2' h3 h3' h4 h4' hF hF'
  have vF := alg_DF g11 g12 g22 b c α1 β1 α2 β2 α3 β3 α4 β4 αF βF hbc h1 h1' h2 h2' h3 h3' h4 h4' hF hF'
  have vZ := alg_DZ g11 g12 g22 b c α1 β1 α2 β2 α3 β3 α4 β4 αF βF hbc h1 h1' h2 h2' h3 h3' h4 h4' hF hF'
  have nE : D3 0 0 α1 β1 α2 β2 ≠ 0 := by
    rw [vE]; have : c - b ≠ 0 := fun h => hbc (by linarith)
    positivity
  have nF : D3 αF βF α3 β3 α4 β4 ≠ 0 := by
    rw [vF]; have : b - 1 ≠ 0 := sub_ne_zero.2 hb1
    have : 1 - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc1)
    positivity
  have nZ : D3 α1 β1 α2 β2 α3 β3 ≠ 0 := by
    rw [vZ]; positivity
  have rE : D3 0 0 p1 q1 p2 q2 ≠ 0 := fun h => nE (by rw [← dE, h, mul_zero])
  have rF : D3 f0 f1 p3 q3 p4 q4 ≠ 0 := fun h => nF (by rw [← dF, h, mul_zero])
  have rZ : D3 p1 q1 p2 q2 p3 q3 ≠ 0 := fun h => nZ (by rw [← dZ, h, mul_zero])
  obtain ⟨x0, x1, hx1, hx2, hx3⟩ := circ _ _ _ _ _ _ rE
  obtain ⟨y0, y1, hy1, hy2, hy3⟩ := circ _ _ _ _ _ _ rF
  obtain ⟨z0, z1, hz1, hz2, hz3⟩ := circ _ _ _ _ _ _ rZ
  have sE1 := conv_sqd a0 a1 d0 d1 g11 g12 g22 hg11 hg12 hg22 0 0 p1 q1 0 0 α1 β1 hE0 hE1 hα1 hβ1
  have s12 := conv_sqd a0 a1 d0 d1 g11 g12 g22 hg11 hg12 hg22 p1 q1 p2 q2 α1 β1 α2 β2 hα1 hβ1 hα2 hβ2
  have s2E := conv_sqd a0 a1 d0 d1 g11 g12 g22 hg11 hg12 hg22 p2 q2 0 0 α2 β2 0 0 hα2 hβ2 hE0 hE1
  have sF3 := conv_sqd a0 a1 d0 d1 g11 g12 g22 hg11 hg12 hg22 f0 f1 p3 q3 αF βF α3 β3 hαF hβF hα3 hβ3
  have s34 := conv_sqd a0 a1 d0 d1 g11 g12 g22 hg11 hg12 hg22 p3 q3 p4 q4 α3 β3 α4 β4 hα3 hβ3 hα4 hβ4
  have s4F := conv_sqd a0 a1 d0 d1 g11 g12 g22 hg11 hg12 hg22 p4 q4 f0 f1 α4 β4 αF βF hα4 hβ4 hαF hβF
  have s23 := conv_sqd a0 a1 d0 d1 g11 g12 g22 hg11 hg12 hg22 p2 q2 p3 q3 α2 β2 α3 β3 hα2 hβ2 hα3 hβ3
  have s31 := conv_sqd a0 a1 d0 d1 g11 g12 g22 hg11 hg12 hg22 p3 q3 p1 q1 α3 β3 α1 β1 hα3 hβ3 hα1 hβ1
  have A1 := alg_A1 g11 g12 g22 b c α1 β1 α2 β2 α3 β3 α4 β4 αF βF hbc h1 h1' h2 h2' h3 h3' h4 h4' hF hF'
  have A2 := alg_A2 g11 g12 g22 b c α1 β1 α2 β2 α3 β3 α4 β4 αF βF hbc h1 h1' h2 h2' h3 h3' h4 h4' hF hF'
  have A3 := alg_A3 g11 g12 g22 b c α1 β1 α2 β2 α3 β3 α4 β4 hbc h1 h1' h2 h2' h3 h3' h4 h4'
  rw [rho_conv _ _ _ _ _ hκ, sE1, s12, s2E, dE] at hx1 hx2 hx3
  rw [rho_conv _ _ _ _ _ hκ, sF3, s34, s4F, dF] at hy1 hy2 hy3
  rw [rho_conv _ _ _ _ _ hκ, s12, s23, s31, dZ] at hz1 hz2 hz3
  have k4 : (4 * (a0 * d1 - a1 * d0) ^ 4) ≠ 0 := by positivity
  have eY : Qf g11 g12 g22 (αF - α3) (βF - β3) * Qf g11 g12 g22 (α3 - α4) (β3 - β4) *
      Qf g11 g12 g22 (α4 - αF) (β4 - βF) / (4 * (a0 * d1 - a1 * d0) ^ 4 * D3 αF βF α3 β3 α4 β4 ^ 2) =
      Qf g11 g12 g22 (0 - α1) (0 - β1) * Qf g11 g12 g22 (α1 - α2) (β1 - β2) *
      Qf g11 g12 g22 (α2 - 0) (β2 - 0) / (4 * (a0 * d1 - a1 * d0) ^ 4 * D3 0 0 α1 β1 α2 β2 ^ 2) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-(4 * (a0 * d1 - a1 * d0) ^ 4)) * A1
  have eZ : Qf g11 g12 g22 (α1 - α2) (β1 - β2) * Qf g11 g12 g22 (α2 - α3) (β2 - β3) *
      Qf g11 g12 g22 (α3 - α1) (β3 - β1) / (4 * (a0 * d1 - a1 * d0) ^ 4 * D3 α1 β1 α2 β2 α3 β3 ^ 2) =
      Qf g11 g12 g22 (0 - α1) (0 - β1) * Qf g11 g12 g22 (α1 - α2) (β1 - β2) *
      Qf g11 g12 g22 (α2 - 0) (β2 - 0) / (4 * (a0 * d1 - a1 * d0) ^ 4 * D3 0 0 α1 β1 α2 β2 ^ 2) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-(4 * (a0 * d1 - a1 * d0) ^ 4)) * A2
  rw [eY] at hy1 hy2 hy3
  rw [eZ] at hz1 hz2 hz3
  have cc := conv_cocyc a0 a1 d0 d1 g11 g12 g22 hg11 hg12 hg22 p1 q1 p2 q2 p3 q3 p4 q4 α1 β1 α2 β2 α3 β3 α4 β4
    hα1 hβ1 hα2 hβ2 hα3 hβ3 hα4 hβ4
  rw [A3] at cc
  have cc' : cocyc 1 0 1 p1 q1 p2 q2 p3 q3 p4 q4 = 0 := by
    rcases mul_eq_zero.1 cc with h | h
    · exact absurd (pow_eq_zero_iff (n := 3) (by norm_num) |>.1 h) hκ
    · exact h
  have hz4 := conc z0 z1 p1 q1 p2 q2 p3 q3 p4 q4 _ rZ hz1 hz2 hz3 cc'
  exact ⟨x0, x1, y0, y1, z0, z1, _, hx1, hx2, hx3, hy1, hy2, hy3, hz1, hz2, hz3, hz4⟩

abbrev P2 := EuclideanSpace ℝ (Fin 2)

lemma dist_c (P Q : P2) : dist P Q = Real.sqrt ((P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

lemma deq {P Q R S : P2} (h : dist P Q = dist R S) :
    (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 = (R 0 - S 0) ^ 2 + (R 1 - S 1) ^ 2 := by
  rw [dist_c, dist_c] at h
  exact (Real.sqrt_inj (by positivity) (by positivity)).1 h

lemma mem_line {P A B : P2} (h : P ∈ line[ℝ, A, B]) :
    ∃ r : ℝ, P 0 = A 0 + r * (B 0 - A 0) ∧ P 1 = A 1 + r * (B 1 - A 1) := by
  obtain ⟨r, hr⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).1 h
  refine ⟨r, ?_, ?_⟩ <;> rw [← hr, AffineMap.lineMap_apply] <;> simp <;> ring

lemma ai_D3 {P Q S : P2} (h : AffineIndependent ℝ ![P, Q, S]) :
    D3 (P 0) (P 1) (Q 0) (Q 1) (S 0) (S 1) ≠ 0 := by
  rw [affineIndependent_iff_not_collinear_set] at h
  intro hD; apply h
  unfold D3 at hD
  rw [collinear_iff_of_mem (p₀ := P) (by simp)]
  by_cases hn : (Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2 = 0
  · have h0 : Q 0 = P 0 := by nlinarith [sq_nonneg (Q 0 - P 0), sq_nonneg (Q 1 - P 1)]
    have h1 : Q 1 = P 1 := by nlinarith [sq_nonneg (Q 0 - P 0), sq_nonneg (Q 1 - P 1)]
    have hQ : Q = P := by
      apply PiLp.ext; intro i; fin_cases i
      · exact h0
      · exact h1
    refine ⟨S -ᵥ P, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp [hQ]⟩
    · exact ⟨1, by simp⟩
  · refine ⟨Q -ᵥ P, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · refine ⟨((p 0 - P 0) * (Q 0 - P 0) + (p 1 - P 1) * (Q 1 - P 1)) /
        ((Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2), ?_⟩
      apply PiLp.ext; intro i; fin_cases i
      · simp; field_simp; linear_combination (-(Q 1 - P 1)) * hD
      · simp; field_simp; linear_combination (Q 0 - P 0) * hD

lemma pt_apply (E : P2) (x y : ℝ) :
    (E + WithLp.toLp 2 ![x, y] : P2) 0 = E 0 + x ∧ (E + WithLp.toLp 2 ![x, y] : P2) 1 = E 1 + y := by
  simp

lemma dist_pt (E P : P2) (x y ρ : ℝ) (h : sqd x y (P 0 - E 0) (P 1 - E 1) = ρ) :
    dist (E + WithLp.toLp 2 ![x, y] : P2) P = Real.sqrt ρ := by
  rw [dist_c, (pt_apply E x y).1, (pt_apply E x y).2, ← h]
  unfold sqd Qf; congr 1; ring

lemma dist_ptE (E : P2) (x y ρ : ℝ) (h : sqd x y 0 0 = ρ) :
    dist (E + WithLp.toLp 2 ![x, y] : P2) E = Real.sqrt ρ := by
  apply dist_pt; rw [← h]; simp

end OMA.MO477497

open OMA.MO477497 in
theorem OMA.solution : type_of% @OMA.S_mo_477497.main := by
  intro A B C D E F O₁ O₂ O₃ O₄ hE1 hE2 hF1 hF2 iEAD iEBC iFAB iFCD h1 h2 h3 h4
  have kE := ai_D3 iEAD
  have kB := ai_D3 iEBC
  have kA := ai_D3 iFAB
  have kC := ai_D3 iFCD
  unfold D3 at kE kB kA kC
  obtain ⟨r, er0, er1⟩ := mem_line hE1
  obtain ⟨s, es0, es1⟩ := mem_line hE2
  obtain ⟨m, fm0, fm1⟩ := mem_line hF1
  obtain ⟨n, fn0, fn1⟩ := mem_line hF2
  set a0 := A 0 - E 0 with ha0
  set a1 := A 1 - E 1 with ha1
  set d0 := D 0 - E 0 with hd0
  set d1 := D 1 - E 1 with hd1
  have hκ : a0 * d1 - a1 * d0 ≠ 0 := by
    intro h; apply kE; linear_combination h
  have hr : r ≠ 0 := by
    rintro rfl; apply hκ
    have e0 : a0 = 0 := by rw [ha0]; linarith
    have e1 : a1 = 0 := by rw [ha1]; linarith
    rw [e0, e1]; ring
  have hs : 1 - s ≠ 0 := by
    intro h1s; apply hκ
    have : s = 1 := by linarith
    subst this
    have e0 : d0 = 0 := by rw [hd0]; linarith
    have e1 : d1 = 0 := by rw [hd1]; linarith
    rw [e0, e1]; ring
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (r - 1) / r := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = -s / (1 - s) := ⟨_, rfl⟩
  have hB0 : B 0 = E 0 + b * a0 := by
    rw [hb, ha0]; field_simp; linear_combination (-(1 : ℝ)) * er0
  have hB1 : B 1 = E 1 + b * a1 := by
    rw [hb, ha1]; field_simp; linear_combination (-(1 : ℝ)) * er1
  have hC0 : C 0 = E 0 + c * d0 := by
    rw [hc, hd0]; field_simp; linear_combination (-(1 : ℝ)) * es0
  have hC1 : C 1 = E 1 + c * d1 := by
    rw [hc, hd1]; field_simp; linear_combination (-(1 : ℝ)) * es1
  have hb0 : b ≠ 0 := by
    rintro hb0; apply kB; rw [hB0, hB1, hb0]; ring
  have hc0 : c ≠ 0 := by
    rintro hc0; apply kB; rw [hC0, hC1, hc0]; ring
  have hb1 : b ≠ 1 := by
    rintro hb1; apply kA; rw [hB0, hB1, hb1]; ring
  have hc1 : c ≠ 1 := by
    rintro hc1; apply kC; rw [hC0, hC1, hc1]; ring
  rw [hB0, hC0] at fn0
  rw [hB1, hC1] at fn1
  have hX : (1 - m - b + b * n) * (a0 * d1 - a1 * d0) = 0 := by
    linear_combination -d1 * fm0 + d1 * fn0 + d0 * fm1 - d0 * fn1
  have hY : (m - n * c) * (a0 * d1 - a1 * d0) = 0 := by
    linear_combination -a0 * fm1 + a0 * fn1 + a1 * fm0 - a1 * fn0
  have hX' := (mul_eq_zero.1 hX).resolve_right hκ
  have hY' := (mul_eq_zero.1 hY).resolve_right hκ
  have hbc : b - c ≠ 0 := by
    intro h; apply hb1
    have : c = b := by linarith
    subst this
    have : m = n * c := by linarith
    subst this
    linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = c * (b - 1) / (b - c) := ⟨_, rfl⟩
  have hmt : m = t := by
    rw [ht]; field_simp
    linear_combination c * hX' + b * hY'
  have hF0 : F 0 = E 0 + ((1 - t) * a0 + t * d0) := by
    rw [fm0, ← hmt]; ring
  have hF1 : F 1 = E 1 + ((1 - t) * a1 + t * d1) := by
    rw [fm1, ← hmt]; ring
  have o1a := deq h1.1
  have o1d := deq h1.2
  have o2b := deq h2.1
  have o2c := deq h2.2
  have o3a := deq h3.1
  have o3b := deq h3.2
  have o4c := deq h4.1
  have o4d := deq h4.2
  rw [hB0, hB1] at o2b o3b
  rw [hC0, hC1] at o2c o4c
  rw [hF0, hF1] at o3a o3b o4c o4d
  obtain ⟨x0, x1, y0, y1, z0, z1, ρ, hx1, hx2, hx3, hy1, hy2, hy3, hz1, hz2, hz3, hz4⟩ :=
    core a0 a1 d0 d1 b c t (O₁ 0 - E 0) (O₁ 1 - E 1) (O₂ 0 - E 0) (O₂ 1 - E 1)
      (O₃ 0 - E 0) (O₃ 1 - E 1) (O₄ 0 - E 0) (O₄ 1 - E 1) hκ hb0 hc0 hb1 hc1 hbc ht
      (by unfold sqd Qf; simp only [ha0, ha1]; linear_combination o1a)
      (by unfold sqd Qf; simp only [hd0, hd1]; linear_combination o1d)
      (by unfold sqd Qf; simp only [ha0, ha1]; linear_combination o2b)
      (by unfold sqd Qf; simp only [hd0, hd1]; linear_combination o2c)
      (by unfold sqd Qf; simp only [ha0, ha1, hd0, hd1] at o3a ⊢; linear_combination o3a)
      (by unfold sqd Qf; simp only [ha0, ha1, hd0, hd1] at o3b ⊢; linear_combination o3b)
      (by unfold sqd Qf; simp only [ha0, ha1, hd0, hd1] at o4c ⊢; linear_combination o4c)
      (by unfold sqd Qf; simp only [ha0, ha1, hd0, hd1] at o4d ⊢; linear_combination o4d)
  have eF0 : F 0 - E 0 = (1 - t) * a0 + t * d0 := by rw [hF0]; ring
  have eF1 : F 1 - E 1 = (1 - t) * a1 + t * d1 := by rw [hF1]; ring
  refine ⟨E + WithLp.toLp 2 ![x0, x1], E + WithLp.toLp 2 ![y0, y1], E + WithLp.toLp 2 ![z0, z1],
    Real.sqrt ρ, dist_ptE E x0 x1 ρ hx1, dist_pt E _ x0 x1 ρ hx2, dist_pt E _ x0 x1 ρ hx3,
    dist_pt E _ y0 y1 ρ (by rw [eF0, eF1]; exact hy1), dist_pt E _ y0 y1 ρ hy2,
    dist_pt E _ y0 y1 ρ hy3, dist_pt E _ z0 z1 ρ hz1, dist_pt E _ z0 z1 ρ hz2,
    dist_pt E _ z0 z1 ρ hz3, dist_pt E _ z0 z1 ρ hz4⟩
