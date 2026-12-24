import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-
Three tangent eigenvalues, the middle one is simple. The proof also works for an extreme one.
The first order variation of a constant simple eigenvalue vanishes, and this gives the duality
principle: if v is the unit eigenvector at u, then u is an eigenvector at v. On a line u + t w the
simple eigenprojection, times (1 + t^2)^2, is a rank-one quartic matrix polynomial. Its value at the
eigenvector of u is a quartic in t of one of two types, given by two closed conditions. The line
through u and its eigenvector has the first type by duality, and a path of directions is connected,
so all the lines through u have the first type. Then the eigenvector field is linear.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H4

open scoped BigOperators InnerProductSpace

abbrev E := EuclideanSpace ℝ (Fin 16)

/-- Coefficients of a real polynomial of degree at most eight that vanishes everywhere. -/
lemma co {c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℝ} (h : ∀ t : ℝ, c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 +
    c4 * t ^ 4 + c5 * t ^ 5 + c6 * t ^ 6 + c7 * t ^ 7 + c8 * t ^ 8 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 ∧ c5 = 0 ∧ c6 = 0 ∧ c7 = 0 ∧ c8 = 0 := by
  have e0 := h 0
  have e1 := h 1
  have e2 := h (-1)
  have e3 := h 2
  have e4 := h (-2)
  have e5 := h 3
  have e6 := h (-3)
  have e7 := h 4
  have e8 := h (-4)
  norm_num at e0 e1 e2 e3 e4 e5 e6 e7 e8
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- A cubic whose square is divisible by 1 + t^2 is divisible by 1 + t^2. -/
lemma sq_div {A B C D g0 g1 g2 g3 g4 : ℝ} (h : ∀ t : ℝ, (A + B * t + C * t ^ 2 + D * t ^ 3) ^ 2 =
    (1 + t ^ 2) * (g0 + g1 * t + g2 * t ^ 2 + g3 * t ^ 3 + g4 * t ^ 4)) : C = A ∧ D = B := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, -, -⟩ := co (c0 := A ^ 2 - g0) (c1 := 2 * A * B - g1)
    (c2 := B ^ 2 + 2 * A * C - g2 - g0) (c3 := 2 * A * D + 2 * B * C - g3 - g1)
    (c4 := C ^ 2 + 2 * B * D - g4 - g2) (c5 := 2 * C * D - g3) (c6 := D ^ 2 - g4) (c7 := 0)
    (c8 := 0) (fun t => by linear_combination h t)
  have x1 : (C - A) ^ 2 = (D - B) ^ 2 := by linear_combination c0 - c2 + c4 - c6
  have x2 : (C - A) * (D - B) = 0 := by linear_combination (c1 - c3 + c5) / 2
  rcases mul_eq_zero.1 x2 with h | h
  · rw [h] at x1
    have : D - B = 0 := by nlinarith
    constructor <;> linarith
  · rw [h] at x1
    have : C - A = 0 := by nlinarith
    constructor <;> linarith

/-- A quartic 1 + al t^2 + ga t^3 + be t^4 over the complex numbers whose roots other than i and -i
are multiple roots. -/
lemma quart {al ga be : ℂ} (hb : be ≠ 0)
    (hr : ∀ z : ℂ, 1 + al * z ^ 2 + ga * z ^ 3 + be * z ^ 4 = 0 → z ^ 2 ≠ -1 →
      2 * al * z + 3 * ga * z ^ 2 + 4 * be * z ^ 3 = 0)
    (hi : ∀ z : ℂ, 1 + al * z ^ 2 + ga * z ^ 3 + be * z ^ 4 = 0 → z ^ 2 = -1 →
      ga = 0 ∧ al = 1 + be) : al ^ 2 = 4 * be := by
  by_cases hii : ∃ z : ℂ, 1 + al * z ^ 2 + ga * z ^ 3 + be * z ^ 4 = 0 ∧ z ^ 2 = -1
  · obtain ⟨z, h1, h2⟩ := hii
    obtain ⟨h3, h4⟩ := hi z h1 h2
    subst h3 h4
    by_cases hb1 : be = 1
    · subst hb1; norm_num
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (-1 / be) (n := 2) two_pos
    have hy2 : be * y ^ 2 = -1 := by rw [hy]; field_simp
    have hy0 : y ≠ 0 := by
      rintro rfl
      norm_num at hy2
    have := hr y (by linear_combination (1 + y ^ 2) * hy2) (fun h => hb1 (by
      rw [h] at hy2; linear_combination -hy2))
    have e : (2 * y) * (be - 1) = 0 := by linear_combination this - 4 * y * hy2
    rcases mul_eq_zero.1 e with h | h
    · exact absurd (by simpa using h) hy0
    · exact absurd (sub_eq_zero.1 h) hb1
  · push Not at hii
    have hr' : ∀ z : ℂ, 1 + al * z ^ 2 + ga * z ^ 3 + be * z ^ 4 = 0 →
        2 * al * z + 3 * ga * z ^ 2 + 4 * be * z ^ 3 = 0 := fun z hz => hr z hz (hii z hz)
    obtain ⟨x, hx⟩ : ∃ x : ℂ, 1 + al * x ^ 2 + ga * x ^ 3 + be * x ^ 4 = 0 := by
      obtain ⟨x, hx⟩ := Complex.exists_root (f := Polynomial.C be * Polynomial.X ^ 4 +
        Polynomial.C ga * Polynomial.X ^ 3 + Polynomial.C al * Polynomial.X ^ 2 + Polynomial.C 1) (by
          rw [Polynomial.degree_eq_natDegree (fun h => hb (by
            have := congrArg (fun p => Polynomial.coeff p 4) h
            simpa [Polynomial.coeff_X_pow, Polynomial.coeff_one] using this))]
          have : (Polynomial.C be * Polynomial.X ^ 4 + Polynomial.C ga * Polynomial.X ^ 3 +
            Polynomial.C al * Polynomial.X ^ 2 + Polynomial.C 1 : Polynomial ℂ).natDegree = 4 := by
            compute_degree!
          rw [this]; norm_num)
      refine ⟨x, ?_⟩
      simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X] at hx
      linear_combination hx
    have hx' := hr' x hx
    have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (((ga + 2 * be * x) / be) ^ 2 -
      4 * ((al + 2 * ga * x + 3 * be * x ^ 2) / be)) (n := 2) two_pos
    obtain ⟨y, hy⟩ : ∃ y, y = (-((ga + 2 * be * x) / be) + d) / 2 := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z, z = (-((ga + 2 * be * x) / be) - d) / 2 := ⟨_, rfl⟩
    have s1 : be * (y + z) = -(ga + 2 * be * x) := by rw [hy, hz]; field_simp; ring
    have s2 : be * (y * z) = al + 2 * ga * x + 3 * be * x ^ 2 := by
      have : y * z = (((ga + 2 * be * x) / be) ^ 2 - d ^ 2) / 4 := by rw [hy, hz]; ring
      rw [this, hd]; field_simp; ring
    -- f = be (t - x)^2 (t - y) (t - z)
    have fac : ∀ t : ℂ, 1 + al * t ^ 2 + ga * t ^ 3 + be * t ^ 4 =
        be * (t - x) ^ 2 * ((t - y) * (t - z)) := by
      intro t
      linear_combination (t - x) ^ 2 * t * s1 - (t - x) ^ 2 * s2 + hx + (t - x) * hx'
    have dfac : ∀ t : ℂ, 2 * al * t + 3 * ga * t ^ 2 + 4 * be * t ^ 3 =
        be * (2 * (t - x) * ((t - y) * (t - z)) + (t - x) ^ 2 * ((t - y) + (t - z))) := by
      intro t
      linear_combination (2 * (t - x) * t + (t - x) ^ 2) * s1 - 2 * (t - x) * s2 + hx'
    have hy1 := hr' y (by rw [fac]; ring)
    have hz1 := hr' z (by rw [fac]; ring)
    rw [dfac] at hy1 hz1
    have yz : y = z := by
      by_contra hne
      have hne' : y - z ≠ 0 := sub_ne_zero.2 hne
      have a1 : be * (y - z) * (y - x) ^ 2 = 0 := by linear_combination hy1
      have a2 : be * (y - z) * (z - x) ^ 2 = 0 := by linear_combination -hz1
      have b1 : y - x = 0 := by simpa [hb, hne'] using a1
      have b2 : z - x = 0 := by simpa [hb, hne'] using a2
      exact hne (by linear_combination b1 - b2)
    subst yz
    have c0 := fac 0
    have d0 := dfac 0
    have h1 : be * (x * y) ^ 2 = 1 := by linear_combination -c0
    have hxy : x * y ≠ 0 := by intro h; rw [h] at h1; norm_num at h1
    have h2 : (be * (x * y)) * (x + y) = 0 := by linear_combination (1 / 2) * d0
    have h3 : x + y = 0 := (mul_eq_zero.1 h2).resolve_left (mul_ne_zero hb hxy)
    have h4 : y = -x := by linear_combination h3
    subst h4
    have h5 : al = -2 * be * x ^ 2 := by linear_combination -s2 - 2 * x * s1
    rw [h5]; linear_combination 4 * be * h1
/-- Polarized Jacobi operators of a curvature tensor. -/
structure Cu (K : E → E → E → E) : Prop where
  sy : ∀ x y z, K x y z = K y x z
  a1 : ∀ x x' y z, K (x + x') y z = K x y z + K x' y z
  s1 : ∀ (c : ℝ) x y z, K (c • x) y z = c • K x y z
  a3 : ∀ x y z z', K x y (z + z') = K x y z + K x y z'
  s3 : ∀ (c : ℝ) x y z, K x y (c • z) = c • K x y z
  sa : ∀ x y z t, ⟪K x y z, t⟫_ℝ = ⟪z, K x y t⟫_ℝ
  bi : ∀ x y z, K x y z + K y z x + K z x y = 0

variable {K : E → E → E → E}

lemma Cu.a2 (h : Cu K) (x y y' z : E) : K x (y + y') z = K x y z + K x y' z := by
  rw [h.sy, h.a1, h.sy y, h.sy y']

lemma Cu.s2 (h : Cu K) (c : ℝ) (x y z : E) : K x (c • y) z = c • K x y z := by
  rw [h.sy, h.s1, h.sy y]

/-- The quartic form of the simple eigenprojection. -/
noncomputable def QQ (K : E → E → E → E) (a b : ℝ) (x y : E) : E :=
  (a * b)⁻¹ • (K x x (K x x y) - ((a + b) * ⟪x, x⟫_ℝ) • K x x y) +
    ⟪x, x⟫_ℝ • (⟪x, x⟫_ℝ • y - ⟪x, y⟫_ℝ • x)

noncomputable def HH (K : E → E → E → E) (a b : ℝ) (u v w : E) : E :=
  (a * b)⁻¹ • ((2 : ℝ) • K u u (K u w v) + (2 : ℝ) • K u w (K u u v) -
    (2 * (a + b)) • K u w v) - (⟪u, v⟫_ℝ • w + ⟪w, v⟫_ℝ • u)

lemma ex4 (h : Cu K) (a b : ℝ) {u w : E} (uu : ⟪u, u⟫_ℝ = 1) (ww : ⟪w, w⟫_ℝ = 1)
    (uw : ⟪u, w⟫_ℝ = 0) (y : E) : ∃ q2 q3 : E, ∀ t : ℝ, QQ K a b (u + t • w) y =
      QQ K a b u y + t • HH K a b u y w + t ^ 2 • q2 + t ^ 3 • q3 + t ^ 4 • QQ K a b w y := by
  have wu : ⟪w, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact uw
  refine ⟨(a * b)⁻¹ • (K u u (K w w y) + K w w (K u u y) + (4 : ℝ) • K u w (K u w y) -
      (a + b) • (K u u y + K w w y)) + (2 : ℝ) • y - ⟪u, y⟫_ℝ • u - ⟪w, y⟫_ℝ • w,
    (a * b)⁻¹ • ((2 : ℝ) • K u w (K w w y) + (2 : ℝ) • K w w (K u w y) -
      (2 * (a + b)) • K u w y) - ⟪u, y⟫_ℝ • w - ⟪w, y⟫_ℝ • u, fun t => ?_⟩
  simp only [QQ, HH, h.a1, h.a2, h.s1, h.s2, h.a3, h.s3, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, h.sy w u, uu, ww, uw, wu]
  module

lemma QQ_smul (h : Cu K) (a b r : ℝ) (x y : E) : QQ K a b (r • x) y = r ^ 4 • QQ K a b x y := by
  simp only [QQ, h.s1, h.s2, h.s3, real_inner_smul_left, real_inner_smul_right]
  module

/-- The data of a simple eigenvalue among three. -/
structure Si (K : E → E → E → E) (a b : ℝ) (f : E → E) : Prop where
  n : ∀ x, ⟪x, x⟫_ℝ = 1 → ⟪f x, f x⟫_ℝ = 1
  q : ∀ x, ⟪x, x⟫_ℝ = 1 → ∀ y, QQ K a b x y = ⟪f x, y⟫_ℝ • f x

/-- The rank-one form on a line. -/
lemma Si.line {a b : ℝ} {f : E → E} (h : Cu K) (H : Si K a b f) {u w : E} (uu : ⟪u, u⟫_ℝ = 1)
    (ww : ⟪w, w⟫_ℝ = 1) (uw : ⟪u, w⟫_ℝ = 0) (t : ℝ) : ∃ g : E, ⟪g, g⟫_ℝ = 1 ∧
      ∀ y, QQ K a b (u + t • w) y = ((1 + t ^ 2) ^ 2 * ⟪g, y⟫_ℝ) • g := by
  have wu : ⟪w, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact uw
  have hp : 0 < 1 + t ^ 2 := by positivity
  have hs := Real.sq_sqrt hp.le
  have hs0 : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  set r := Real.sqrt (1 + t ^ 2)
  have hx : ⟪r⁻¹ • (u + t • w), r⁻¹ • (u + t • w)⟫_ℝ = 1 := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, uu, ww,
      uw, wu]
    field_simp
    linear_combination -hs
  refine ⟨f (r⁻¹ • (u + t • w)), H.n _ hx, fun y => ?_⟩
  have e : u + t • w = r • (r⁻¹ • (u + t • w)) := by
    rw [smul_smul, mul_inv_cancel₀ hs0, one_smul]
  conv_lhs => rw [e]
  rw [QQ_smul h, H.q _ hx, smul_smul]
  congr 1
  rw [← hs]; ring

/-- Pair symmetry of the sectional form. -/
lemma Cu.sec (C : Cu K) (x y : E) : ⟪K x x y, y⟫_ℝ = ⟪K y y x, x⟫_ℝ := by
  have b1 := C.bi y x y
  have b2 := C.bi x y x
  have i1 := congrArg (fun z => ⟪z, x⟫_ℝ) b1
  have i2 := congrArg (fun z => ⟪z, y⟫_ℝ) b2
  simp only [inner_add_left, inner_zero_left] at i1 i2
  have c1 := C.sa y x y x
  have c2 := C.sy x y y
  have c3 := C.sy x y x
  have c4 := real_inner_comm y (K y x x)
  rw [c2] at i1
  rw [c3] at i2
  linarith

lemma Cu.sec2 (C : Cu K) (u w f : E) : ⟪K u w f, f⟫_ℝ = ⟪K f f u, w⟫_ℝ := by
  have h1 := C.sec (u + w) f
  have h2 := C.sec u f
  have h3 := C.sec w f
  simp only [C.a1, C.a2, C.a3, inner_add_left, inner_add_right, C.sy w u] at h1
  have h4 := C.sa f f w u
  have h5 := real_inner_comm w (K f f u)
  linarith

/-- The duality principle for a simple constant eigenvalue: first order variation. -/
lemma dual (C : Cu K) {a b : ℝ} {f : E → E} (H : Si K a b f)
    (kz : ∀ x, ⟪x, x⟫_ℝ = 1 → K x x (f x) = 0) {u : E} (uu : ⟪u, u⟫_ℝ = 1) :
    K (f u) (f u) u = 0 := by
  have van : ∀ x y : E, 0 < ⟪x, x⟫_ℝ → K x x (QQ K a b x y) = 0 := by
    intro x y hx
    have hs := Real.mul_self_sqrt hx.le
    have hs0 : Real.sqrt ⟪x, x⟫_ℝ ≠ 0 := (Real.sqrt_pos.2 hx).ne'
    set r := Real.sqrt ⟪x, x⟫_ℝ
    have hx1 : ⟪r⁻¹ • x, r⁻¹ • x⟫_ℝ = 1 := by
      rw [real_inner_smul_left, real_inner_smul_right, ← hs]
      field_simp
    have e : x = r • (r⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hs0, one_smul]
    rw [e, QQ_smul C, H.q _ hx1, C.s1, C.s2, C.s3, C.s3, kz _ hx1]
    simp
  have key : ∀ w : E, ⟪w, w⟫_ℝ = 1 → ⟪u, w⟫_ℝ = 0 → ⟪K u w (f u), f u⟫_ℝ = 0 := by
    intro w ww uw
    have wu : ⟪w, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact uw
    obtain ⟨q2, q3, hq⟩ := ex4 C a b uu ww uw (f u)
    have q0 : QQ K a b u (f u) = f u := by rw [H.q u uu, H.n u uu, one_smul]
    have z0 : ∀ y, ⟪K u u y, f u⟫_ℝ = 0 := fun y => by rw [C.sa, kz u uu, inner_zero_right]
    have P : ∀ t : ℝ, t * (2 * ⟪K u w (f u), f u⟫_ℝ) + t ^ 2 * (⟪K w w (f u), f u⟫_ℝ +
        2 * ⟪K u w (HH K a b u (f u) w), f u⟫_ℝ) + t ^ 3 * (⟪K w w (HH K a b u (f u) w), f u⟫_ℝ +
        2 * ⟪K u w q2, f u⟫_ℝ) + t ^ 4 * (⟪K w w q2, f u⟫_ℝ + 2 * ⟪K u w q3, f u⟫_ℝ) +
        t ^ 5 * (⟪K w w q3, f u⟫_ℝ + 2 * ⟪K u w (QQ K a b w (f u)), f u⟫_ℝ) +
        t ^ 6 * ⟪K w w (QQ K a b w (f u)), f u⟫_ℝ = 0 := by
      intro t
      have hp : 0 < ⟪u + t • w, u + t • w⟫_ℝ := by
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          uu, ww, uw, wu]
        nlinarith [sq_nonneg t]
      have h := congrArg (fun z => ⟪z, f u⟫_ℝ) (van (u + t • w) (f u) hp)
      simp only [hq, q0, C.a1, C.a2, C.a3, C.s1, C.s2, C.s3, C.sy w u, inner_add_left,
        real_inner_smul_left, inner_zero_left, z0] at h
      linear_combination h
    have p1 := P 1
    have p2 := P (-1)
    have p3 := P 2
    have p4 := P (-2)
    have p5 := P 3
    have p6 := P (-3)
    linarith
  have hu : ⟪K (f u) (f u) u, u⟫_ℝ = 0 := by
    rw [C.sec, kz u uu, inner_zero_left]
  by_contra hz
  set z := K (f u) (f u) u with hzd
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have h1 := key (‖z‖⁻¹ • z) (by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp) (by
    rw [real_inner_smul_right, real_inner_comm, hu, mul_zero])
  rw [C.sec2, ← hzd, real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
  have : ‖z‖⁻¹ * ‖z‖ ^ 2 = ‖z‖ := by field_simp
  exact hn (this ▸ h1)

/-- At a simple root of the quartic the cofactor vanishes. -/
lemma cof {A B C D F al ga be g0 g1 g2 g3 g4 : ℝ}
    (h : ∀ t : ℝ, (A + B * t + C * t ^ 2 + D * t ^ 3 + F * t ^ 4) ^ 2 =
      (1 + al * t ^ 2 + ga * t ^ 3 + be * t ^ 4) *
        (g0 + g1 * t + g2 * t ^ 2 + g3 * t ^ 3 + g4 * t ^ 4)) {z : ℂ}
    (h0 : 1 + (al : ℂ) * z ^ 2 + ga * z ^ 3 + be * z ^ 4 = 0)
    (h1 : 2 * (al : ℂ) * z + 3 * ga * z ^ 2 + 4 * be * z ^ 3 ≠ 0) :
    (g0 : ℂ) + g1 * z + g2 * z ^ 2 + g3 * z ^ 3 + g4 * z ^ 4 = 0 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := co (c0 := A ^ 2 - g0) (c1 := 2 * A * B - g1)
    (c2 := B ^ 2 + 2 * A * C - g2 - al * g0) (c3 := 2 * A * D + 2 * B * C - g3 - al * g1 - ga * g0)
    (c4 := C ^ 2 + 2 * B * D + 2 * A * F - g4 - al * g2 - ga * g1 - be * g0)
    (c5 := 2 * C * D + 2 * B * F - al * g3 - ga * g2 - be * g1)
    (c6 := D ^ 2 + 2 * C * F - al * g4 - ga * g3 - be * g2) (c7 := 2 * D * F - ga * g4 - be * g3)
    (c8 := F ^ 2 - be * g4) (fun t => by linear_combination h t)
  have d0 := congrArg (fun x : ℝ => (x : ℂ)) c0
  have d1 := congrArg (fun x : ℝ => (x : ℂ)) c1
  have d2 := congrArg (fun x : ℝ => (x : ℂ)) c2
  have d3 := congrArg (fun x : ℝ => (x : ℂ)) c3
  have d4 := congrArg (fun x : ℝ => (x : ℂ)) c4
  have d5 := congrArg (fun x : ℝ => (x : ℂ)) c5
  have d6 := congrArg (fun x : ℝ => (x : ℂ)) c6
  have d7 := congrArg (fun x : ℝ => (x : ℂ)) c7
  have d8 := congrArg (fun x : ℝ => (x : ℂ)) c8
  push_cast at d0 d1 d2 d3 d4 d5 d6 d7 d8
  have hP : ((A : ℂ) + B * z + C * z ^ 2 + D * z ^ 3 + F * z ^ 4) ^ 2 = 0 := by
    linear_combination d0 + z * d1 + z ^ 2 * d2 + z ^ 3 * d3 + z ^ 4 * d4 + z ^ 5 * d5 +
      z ^ 6 * d6 + z ^ 7 * d7 + z ^ 8 * d8 +
      ((g0 : ℂ) + g1 * z + g2 * z ^ 2 + g3 * z ^ 3 + g4 * z ^ 4) * h0
  have hP' := pow_eq_zero_iff (two_ne_zero) |>.1 hP
  have hd : (2 * (al : ℂ) * z + 3 * ga * z ^ 2 + 4 * be * z ^ 3) *
      ((g0 : ℂ) + g1 * z + g2 * z ^ 2 + g3 * z ^ 3 + g4 * z ^ 4) = 0 := by
    linear_combination -(d1 + 2 * z * d2 + 3 * z ^ 2 * d3 + 4 * z ^ 3 * d4 + 5 * z ^ 4 * d5 +
      6 * z ^ 5 * d6 + 7 * z ^ 6 * d7 + 8 * z ^ 7 * d8) +
      2 * ((B : ℂ) + 2 * C * z + 3 * D * z ^ 2 + 4 * F * z ^ 3) * hP' -
      ((g1 : ℂ) + 2 * g2 * z + 3 * g3 * z ^ 2 + 4 * g4 * z ^ 3) * h0
  exact (mul_eq_zero.1 hd).resolve_left h1

/-- Dichotomy for the quartic. -/
lemma dich {al ga be : ℝ} (A B C D F g0 g1 g2 g3 g4 : Fin 16 → ℝ)
    (h : ∀ i, ∀ t : ℝ, (A i + B i * t + C i * t ^ 2 + D i * t ^ 3 + F i * t ^ 4) ^ 2 =
      (1 + al * t ^ 2 + ga * t ^ 3 + be * t ^ 4) *
        (g0 i + g1 i * t + g2 i * t ^ 2 + g3 i * t ^ 3 + g4 i * t ^ 4))
    (hs : ∀ t : ℝ, ∑ i, (g0 i + g1 i * t + g2 i * t ^ 2 + g3 i * t ^ 3 + g4 i * t ^ 4) =
      (1 + t ^ 2) ^ 2) (h0 : be = 0 → ga = 0) : (al = 1 ∧ be = 0) ∨ al ^ 2 = 4 * be := by
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at hs
  obtain ⟨c0, c1, c2, c3, c4, -⟩ := co (c0 := ∑ i, g0 i - 1) (c1 := ∑ i, g1 i)
    (c2 := ∑ i, g2 i - 2) (c3 := ∑ i, g3 i) (c4 := ∑ i, g4 i - 1) (c5 := 0) (c6 := 0) (c7 := 0)
    (c8 := 0) (fun t => by linear_combination hs t)
  have d0 := congrArg (fun x : ℝ => (x : ℂ)) c0
  have d1 := congrArg (fun x : ℝ => (x : ℂ)) c1
  have d2 := congrArg (fun x : ℝ => (x : ℂ)) c2
  have d3 := congrArg (fun x : ℝ => (x : ℂ)) c3
  have d4 := congrArg (fun x : ℝ => (x : ℂ)) c4
  push_cast at d0 d1 d2 d3 d4
  have key : ∀ z : ℂ, 1 + (al : ℂ) * z ^ 2 + ga * z ^ 3 + be * z ^ 4 = 0 → z ^ 2 ≠ -1 →
      2 * (al : ℂ) * z + 3 * ga * z ^ 2 + 4 * be * z ^ 3 = 0 := by
    intro z hz hz2
    by_contra hne
    have e : ∑ i, ((g0 i : ℂ) + g1 i * z + g2 i * z ^ 2 + g3 i * z ^ 3 + g4 i * z ^ 4) = 0 :=
      Finset.sum_eq_zero fun i _ => cof (h i) hz hne
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at e
    have e2 : (1 + z ^ 2) ^ 2 = 0 := by
      linear_combination e - d0 - z * d1 - z ^ 2 * d2 - z ^ 3 * d3 - z ^ 4 * d4
    have e3 := pow_eq_zero_iff (two_ne_zero) |>.1 e2
    exact hz2 (by linear_combination e3)
  by_cases hb : be = 0
  · have hg := h0 hb
    subst hb hg
    by_cases ha : al = 0
    · right; rw [ha]; ring
    left
    refine ⟨?_, rfl⟩
    have ha' : (al : ℂ) ≠ 0 := by exact_mod_cast ha
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 / (al : ℂ)) (n := 2) two_pos
    have hz2 : (al : ℂ) * z ^ 2 = -1 := by rw [hz]; field_simp
    have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz2
    by_contra hne
    have := key z (by push_cast; linear_combination hz2) (fun e => hne (by
      rw [e] at hz2
      have : (al : ℂ) = 1 := by linear_combination -hz2
      exact_mod_cast this))
    push_cast at this
    have e : (al : ℂ) * z = 0 := by linear_combination (1 / 2) * this
    exact (mul_ne_zero ha' hz0) e
  · right
    have hb' : (be : ℂ) ≠ 0 := by exact_mod_cast hb
    have := quart hb' key (fun z h1 h2 => by
      have e1 : ((1 - al + be : ℝ) : ℂ) = ((ga : ℝ) : ℂ) * z := by
        push_cast; linear_combination h1 - (al + ga * z + be * (z ^ 2 - 1)) * h2
      have e2 : ((1 - al + be : ℝ) : ℂ) ^ 2 = -((ga : ℝ) : ℂ) ^ 2 := by
        rw [e1, mul_pow, h2]; ring
      have e3 : (1 - al + be) ^ 2 = -ga ^ 2 := by exact_mod_cast e2
      have e4 : ga = 0 := by nlinarith [sq_nonneg (1 - al + be), sq_nonneg ga]
      have e5 : 1 - al + be = 0 := by rw [e4] at e3; nlinarith
      refine ⟨by rw [e4]; norm_num, ?_⟩
      have : al = 1 + be := by linarith
      rw [this]; push_cast; ring)
    exact_mod_cast this
lemma Cu.xxx (h : Cu K) (x : E) : K x x x = 0 := by
  have := h.bi x x x
  have e : (3 : ℝ) • K x x x = 0 := by linear_combination (norm := module) this
  exact (smul_eq_zero.1 e).resolve_left (by norm_num)

lemma Cu.xyy (h : Cu K) {x y : E} (e : K y y x = 0) : K x y y = 0 := by
  have := h.bi x y y
  rw [h.sy y x y, e] at this
  have e : (2 : ℝ) • K x y y = 0 := by linear_combination (norm := module) this
  exact (smul_eq_zero.1 e).resolve_left (by norm_num)

lemma HH_add (h : Cu K) (a b : ℝ) (u v w w' : E) :
    HH K a b u v (w + w') = HH K a b u v w + HH K a b u v w' := by
  simp only [HH, h.a2, h.a3, inner_add_left]; module

lemma HH_smul (h : Cu K) (a b : ℝ) (u v w : E) (c : ℝ) :
    HH K a b u v (c • w) = c • HH K a b u v w := by
  simp only [HH, h.s2, h.s3, real_inner_smul_left]; module

lemma parseval (g : E) : ∑ i, ⟪g, EuclideanSpace.basisFun (Fin 16) ℝ i⟫_ℝ ^ 2 = ⟪g, g⟫_ℝ := by
  rw [← (EuclideanSpace.basisFun (Fin 16) ℝ).sum_inner_mul_inner g g]
  exact Finset.sum_congr rfl fun i _ => by
    rw [real_inner_comm g (EuclideanSpace.basisFun (Fin 16) ℝ i)]; ring

section Line

variable {a b : ℝ} {f : E → E} {u w : E}

/-- Coefficient relations on a line. -/
lemma rels (h : Cu K) (H : Si K a b f) (uu : ⟪u, u⟫_ℝ = 1) (ww : ⟪w, w⟫_ℝ = 1)
    (uw : ⟪u, w⟫_ℝ = 0) {p2 p3 : E} (hp : ∀ t : ℝ, QQ K a b (u + t • w) (f u) =
      f u + t • HH K a b u (f u) w + t ^ 2 • p2 + t ^ 3 • p3 + t ^ 4 • QQ K a b w (f u)) :
    ⟪HH K a b u (f u) w, f u⟫_ℝ = 0 ∧
    ⟪p2, f u⟫_ℝ = 2 - ⟪HH K a b u (f u) w, HH K a b u (f u) w⟫_ℝ ∧
    2 * ⟪p3, QQ K a b w (f u)⟫_ℝ = ⟪p3, f u⟫_ℝ ∧
    ⟪QQ K a b w (f u), QQ K a b w (f u)⟫_ℝ = ⟪QQ K a b w (f u), f u⟫_ℝ := by
  have vv := H.n u uu
  set v := f u
  set k := HH K a b u v w
  set p4 := QQ K a b w v
  have N : ∀ t : ℝ, ⟪v + t • k + t ^ 2 • p2 + t ^ 3 • p3 + t ^ 4 • p4,
      v + t • k + t ^ 2 • p2 + t ^ 3 • p3 + t ^ 4 • p4⟫_ℝ =
      (1 + t ^ 2) ^ 2 * ⟪v + t • k + t ^ 2 • p2 + t ^ 3 • p3 + t ^ 4 • p4, v⟫_ℝ := by
    intro t
    obtain ⟨g, gg, hg⟩ := H.line h uu ww uw t
    rw [← hp t, hg v]
    simp only [real_inner_smul_left, real_inner_smul_right, gg]
    ring
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, vv,
    real_inner_comm k v, real_inner_comm p2 v, real_inner_comm p3 v, real_inner_comm p4 v,
    real_inner_comm p2 k, real_inner_comm p3 k, real_inner_comm p4 k, real_inner_comm p3 p2,
    real_inner_comm p4 p2, real_inner_comm p4 p3] at N
  obtain ⟨-, c1, c2, -, -, -, -, c7, c8⟩ := co (c0 := 0) (c1 := ⟪k, v⟫_ℝ)
    (c2 := ⟪k, k⟫_ℝ + ⟪p2, v⟫_ℝ - 2)
    (c3 := 2 * ⟪p3, v⟫_ℝ + 2 * ⟪p2, k⟫_ℝ - ⟪p3, v⟫_ℝ - 2 * ⟪k, v⟫_ℝ)
    (c4 := 2 * ⟪p4, v⟫_ℝ + 2 * ⟪p3, k⟫_ℝ + ⟪p2, p2⟫_ℝ - ⟪p4, v⟫_ℝ - 2 * ⟪p2, v⟫_ℝ - 1)
    (c5 := 2 * ⟪p4, k⟫_ℝ + 2 * ⟪p3, p2⟫_ℝ - 2 * ⟪p3, v⟫_ℝ - ⟪k, v⟫_ℝ)
    (c6 := 2 * ⟪p4, p2⟫_ℝ + ⟪p3, p3⟫_ℝ - 2 * ⟪p4, v⟫_ℝ - ⟪p2, v⟫_ℝ)
    (c7 := 2 * ⟪p4, p3⟫_ℝ - ⟪p3, v⟫_ℝ) (c8 := ⟪p4, p4⟫_ℝ - ⟪p4, v⟫_ℝ)
    (fun t => by linear_combination N t)
  refine ⟨c1, by linarith, ?_, by linarith⟩
  rw [real_inner_comm]; linarith

/-- Every line has one of two types. -/
lemma types (h : Cu K) (H : Si K a b f) (uu : ⟪u, u⟫_ℝ = 1) (ww : ⟪w, w⟫_ℝ = 1)
    (uw : ⟪u, w⟫_ℝ = 0) :
    (⟪HH K a b u (f u) w, HH K a b u (f u) w⟫_ℝ = 1 ∧ ⟪QQ K a b w (f u), f u⟫_ℝ = 0) ∨
    (2 - ⟪HH K a b u (f u) w, HH K a b u (f u) w⟫_ℝ) ^ 2 = 4 * ⟪QQ K a b w (f u), f u⟫_ℝ := by
  have vv := H.n u uu
  have hv : QQ K a b u (f u) = f u := by rw [H.q u uu, vv, one_smul]
  choose q2 q3 hq using ex4 h a b uu ww uw
  have hp := hq (f u)
  simp only [hv] at hp
  obtain ⟨r1, r2, r3, r4⟩ := rels h H uu ww uw hp
  let e := EuclideanSpace.basisFun (Fin 16) ℝ
  have hl : ∀ t : ℝ, ⟪QQ K a b (u + t • w) (f u), f u⟫_ℝ = 1 + ⟪q2 (f u), f u⟫_ℝ * t ^ 2 +
      ⟪q3 (f u), f u⟫_ℝ * t ^ 3 + ⟪QQ K a b w (f u), f u⟫_ℝ * t ^ 4 := by
    intro t
    rw [hp t]
    simp only [inner_add_left, real_inner_smul_left, vv, r1]
    ring
  have := dich (al := ⟪q2 (f u), f u⟫_ℝ) (ga := ⟪q3 (f u), f u⟫_ℝ)
    (be := ⟪QQ K a b w (f u), f u⟫_ℝ) (fun i => ⟪f u, e i⟫_ℝ) (fun i => ⟪HH K a b u (f u) w, e i⟫_ℝ)
    (fun i => ⟪q2 (f u), e i⟫_ℝ) (fun i => ⟪q3 (f u), e i⟫_ℝ) (fun i => ⟪QQ K a b w (f u), e i⟫_ℝ)
    (fun i => ⟪QQ K a b u (e i), e i⟫_ℝ) (fun i => ⟪HH K a b u (e i) w, e i⟫_ℝ)
    (fun i => ⟪q2 (e i), e i⟫_ℝ) (fun i => ⟪q3 (e i), e i⟫_ℝ) (fun i => ⟪QQ K a b w (e i), e i⟫_ℝ)
    (fun i t => by
      obtain ⟨g, gg, hg⟩ := H.line h uu ww uw t
      have x1 : ⟪QQ K a b (u + t • w) (f u), e i⟫_ℝ = ⟪f u, e i⟫_ℝ +
          ⟪HH K a b u (f u) w, e i⟫_ℝ * t + ⟪q2 (f u), e i⟫_ℝ * t ^ 2 + ⟪q3 (f u), e i⟫_ℝ * t ^ 3 +
          ⟪QQ K a b w (f u), e i⟫_ℝ * t ^ 4 := by
        rw [hp t]
        simp only [inner_add_left, real_inner_smul_left]
        ring
      have x2 : ⟪QQ K a b (u + t • w) (e i), e i⟫_ℝ = ⟪QQ K a b u (e i), e i⟫_ℝ +
          ⟪HH K a b u (e i) w, e i⟫_ℝ * t + ⟪q2 (e i), e i⟫_ℝ * t ^ 2 +
          ⟪q3 (e i), e i⟫_ℝ * t ^ 3 + ⟪QQ K a b w (e i), e i⟫_ℝ * t ^ 4 := by
        rw [hq (e i) t]
        simp only [inner_add_left, real_inner_smul_left]
        ring
      rw [← x1, ← x2, ← hl t, hg, hg]
      simp only [real_inner_smul_left]
      ring)
    (fun t => by
      obtain ⟨g, gg, hg⟩ := H.line h uu ww uw t
      have x2 : ∀ i, ⟪QQ K a b u (e i), e i⟫_ℝ +
          ⟪HH K a b u (e i) w, e i⟫_ℝ * t + ⟪q2 (e i), e i⟫_ℝ * t ^ 2 +
          ⟪q3 (e i), e i⟫_ℝ * t ^ 3 + ⟪QQ K a b w (e i), e i⟫_ℝ * t ^ 4 =
          (1 + t ^ 2) ^ 2 * ⟪g, e i⟫_ℝ ^ 2 := by
        intro i
        have : ⟪QQ K a b (u + t • w) (e i), e i⟫_ℝ = (1 + t ^ 2) ^ 2 * ⟪g, e i⟫_ℝ ^ 2 := by
          rw [hg, real_inner_smul_left]; ring
        rw [← this, hq (e i) t]
        simp only [inner_add_left, real_inner_smul_left]
        ring
      rw [Finset.sum_congr rfl fun i _ => x2 i, ← Finset.mul_sum, parseval, gg, mul_one])
    (fun h0 => by
      rw [h0] at r4
      rw [inner_self_eq_zero.1 r4, inner_zero_right] at r3
      linarith)
  rw [r2] at this
  rcases this with ⟨x, y⟩ | x
  · exact Or.inl ⟨by linarith, y⟩
  · exact Or.inr x

/-- The first type gives the quadratic form. -/
lemma type1 (h : Cu K) (H : Si K a b f) (uu : ⟪u, u⟫_ℝ = 1) (ww : ⟪w, w⟫_ℝ = 1)
    (uw : ⟪u, w⟫_ℝ = 0) (h1 : ⟪HH K a b u (f u) w, HH K a b u (f u) w⟫_ℝ = 1)
    (h2 : ⟪QQ K a b w (f u), f u⟫_ℝ = 0) :
    (∀ (t : ℝ) y, QQ K a b (u + t • w) y =
      ((1 + t ^ 2) * ⟪f u + t • HH K a b u (f u) w, y⟫_ℝ) • (f u + t • HH K a b u (f u) w)) ∧
    ∀ y, QQ K a b w y = ⟪HH K a b u (f u) w, y⟫_ℝ • HH K a b u (f u) w := by
  have vv := H.n u uu
  have hv : QQ K a b u (f u) = f u := by rw [H.q u uu, vv, one_smul]
  choose q2 q3 hq using ex4 h a b uu ww uw
  have hp := hq (f u)
  simp only [hv] at hp
  obtain ⟨r1, r2, r3, r4⟩ := rels h H uu ww uw hp
  rw [h2] at r4
  have p4 := inner_self_eq_zero.1 r4
  rw [p4, inner_zero_right] at r3
  have hdiv : ∀ y, ⟪q2 (f u), y⟫_ℝ = ⟪f u, y⟫_ℝ ∧
      ⟪q3 (f u), y⟫_ℝ = ⟪HH K a b u (f u) w, y⟫_ℝ := by
    intro y
    refine sq_div (g0 := ⟪QQ K a b u y, y⟫_ℝ) (g1 := ⟪HH K a b u y w, y⟫_ℝ) (g2 := ⟪q2 y, y⟫_ℝ)
      (g3 := ⟪q3 y, y⟫_ℝ) (g4 := ⟪QQ K a b w y, y⟫_ℝ) fun t => ?_
    obtain ⟨g, gg, hg⟩ := H.line h uu ww uw t
    have x1 : ⟪QQ K a b (u + t • w) (f u), y⟫_ℝ = ⟪f u, y⟫_ℝ +
        ⟪HH K a b u (f u) w, y⟫_ℝ * t + ⟪q2 (f u), y⟫_ℝ * t ^ 2 + ⟪q3 (f u), y⟫_ℝ * t ^ 3 := by
      rw [hp t, p4]
      simp only [inner_add_left, real_inner_smul_left, inner_zero_left]
      ring
    have x2 : ⟪QQ K a b (u + t • w) y, y⟫_ℝ = ⟪QQ K a b u y, y⟫_ℝ +
        ⟪HH K a b u y w, y⟫_ℝ * t + ⟪q2 y, y⟫_ℝ * t ^ 2 +
        ⟪q3 y, y⟫_ℝ * t ^ 3 + ⟪QQ K a b w y, y⟫_ℝ * t ^ 4 := by
      rw [hq y t]
      simp only [inner_add_left, real_inner_smul_left]
      ring
    have x3 : ⟪QQ K a b (u + t • w) (f u), f u⟫_ℝ = 1 + t ^ 2 := by
      rw [hp t, p4]
      simp only [inner_add_left, real_inner_smul_left, inner_zero_left, vv, r1, r2, ← r3, h1]
      ring
    rw [← x1, ← x2, ← x3, hg, hg]
    simp only [real_inner_smul_left]
    ring
  have e2 : q2 (f u) = f u := ext_inner_right ℝ fun y => (hdiv y).1
  have e3 : q3 (f u) = HH K a b u (f u) w := ext_inner_right ℝ fun y => (hdiv y).2
  have T : ∀ (t : ℝ) y, QQ K a b (u + t • w) y =
      ((1 + t ^ 2) * ⟪f u + t • HH K a b u (f u) w, y⟫_ℝ) • (f u + t • HH K a b u (f u) w) := by
    intro t y
    obtain ⟨g, gg, hg⟩ := H.line h uu ww uw t
    have hp1 : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
    have x := hp t
    rw [p4, e2, e3, hg] at x
    have x' : f u + t • HH K a b u (f u) w = ((1 + t ^ 2) * ⟪g, f u⟫_ℝ) • g := by
      apply smul_right_injective E hp1
      change (1 + t ^ 2) • (f u + t • HH K a b u (f u) w) =
        (1 + t ^ 2) • (((1 + t ^ 2) * ⟪g, f u⟫_ℝ) • g)
      linear_combination (norm := module) -x
    have mu : (1 + t ^ 2) * ⟪g, f u⟫_ℝ ^ 2 = 1 := by
      have := congrArg (fun z => ⟪z, f u⟫_ℝ) x'
      simp only [inner_add_left, real_inner_smul_left, vv, r1] at this
      linear_combination -this
    rw [x', hg, real_inner_smul_left, smul_smul]
    congr 1
    linear_combination -((1 + t ^ 2) ^ 2 * ⟪g, y⟫_ℝ) * mu
  refine ⟨T, fun y => ext_inner_right ℝ fun z => ?_⟩
  set k := HH K a b u (f u) w
  obtain ⟨-, -, -, -, c4, -⟩ := co (c0 := ⟪QQ K a b u y, z⟫_ℝ - ⟪f u, y⟫_ℝ * ⟪f u, z⟫_ℝ)
    (c1 := ⟪HH K a b u y w, z⟫_ℝ - ⟪f u, y⟫_ℝ * ⟪k, z⟫_ℝ - ⟪k, y⟫_ℝ * ⟪f u, z⟫_ℝ)
    (c2 := ⟪q2 y, z⟫_ℝ - ⟪f u, y⟫_ℝ * ⟪f u, z⟫_ℝ - ⟪k, y⟫_ℝ * ⟪k, z⟫_ℝ)
    (c3 := ⟪q3 y, z⟫_ℝ - ⟪f u, y⟫_ℝ * ⟪k, z⟫_ℝ - ⟪k, y⟫_ℝ * ⟪f u, z⟫_ℝ)
    (c4 := ⟪QQ K a b w y, z⟫_ℝ - ⟪k, y⟫_ℝ * ⟪k, z⟫_ℝ) (c5 := 0) (c6 := 0) (c7 := 0) (c8 := 0)
    (fun t => by
      have x := congrArg (fun s => ⟪s, z⟫_ℝ) ((hq y t).symm.trans (T t y))
      simp only [inner_add_left, real_inner_smul_left] at x
      linear_combination x)
  rw [real_inner_smul_left]
  linarith

end Line
lemma Cu.z3 (h : Cu K) (x y : E) : K x y 0 = 0 := by
  have := h.s3 0 x y 0
  simpa using this

section Path

variable {a b : ℝ} {f : E → E} {u : E}

lemma HH_v (h : Cu K) (vv : ⟪f u, f u⟫_ℝ = 1) (uv : ⟪u, f u⟫_ℝ = 0) (k1 : K u u (f u) = 0)
    (k2 : K (f u) (f u) u = 0) : HH K a b u (f u) (f u) = -u := by
  simp only [HH, k1, h.xyy k2, h.z3, uv, vv]
  module

lemma QQ_v (h : Cu K) (vv : ⟪f u, f u⟫_ℝ = 1) : QQ K a b (f u) (f u) = 0 := by
  simp only [QQ, h.xxx, h.z3, vv]
  module

/-- All the lines through u are of the first type. -/
lemma path (h : Cu K) (hc : Continuous fun p : E × E × E => K p.1 p.2.1 p.2.2) (H : Si K a b f)
    (uu : ⟪u, u⟫_ℝ = 1) (uv : ⟪u, f u⟫_ℝ = 0) (k1 : K u u (f u) = 0) (k2 : K (f u) (f u) u = 0)
    {w : E} (ww : ⟪w, w⟫_ℝ = 1) (uw : ⟪u, w⟫_ℝ = 0) (vw : ⟪w, f u⟫_ℝ = 0) (s : ℝ) :
    ⟪HH K a b u (f u) (Real.cos s • w + Real.sin s • f u),
      HH K a b u (f u) (Real.cos s • w + Real.sin s • f u)⟫_ℝ = 1 ∧
    ⟪QQ K a b (Real.cos s • w + Real.sin s • f u) (f u), f u⟫_ℝ = 0 := by
  have vv := H.n u uu
  have vw' : ⟪f u, w⟫_ℝ = 0 := by rw [real_inner_comm]; exact vw
  obtain ⟨S, hS⟩ : ∃ S : ℝ → E, ∀ s, S s = Real.cos s • w + Real.sin s • f u := ⟨_, fun _ => rfl⟩
  have Sc : Continuous S := by
    rw [show S = fun s => Real.cos s • w + Real.sin s • f u from funext hS]
    fun_prop
  have hK : ∀ {x y z : ℝ → E}, Continuous x → Continuous y → Continuous z →
      Continuous fun s => K (x s) (y s) (z s) :=
    fun hx hy hz => hc.comp (hx.prodMk (hy.prodMk hz))
  have cu : Continuous fun _ : ℝ => u := continuous_const
  have cv : Continuous fun _ : ℝ => f u := continuous_const
  have c1 : Continuous fun s => ⟪HH K a b u (f u) (S s), HH K a b u (f u) (S s)⟫_ℝ := by
    have : Continuous fun s => HH K a b u (f u) (S s) := by
      unfold HH
      have x1 := hK cu Sc cv
      have x2 := hK cu cu x1
      have x3 := hK cu Sc (hK cu cu cv)
      fun_prop
    exact this.inner this
  have c2 : Continuous fun s => ⟪QQ K a b (S s) (f u), f u⟫_ℝ := by
    have : Continuous fun s => QQ K a b (S s) (f u) := by
      unfold QQ
      have x1 := hK Sc Sc cv
      have x2 := hK Sc Sc x1
      fun_prop
    exact this.inner continuous_const
  have ss : ∀ s, ⟪S s, S s⟫_ℝ = 1 := by
    intro s
    rw [hS]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, ww, vv,
      vw, vw']
    linear_combination Real.sin_sq_add_cos_sq s
  have us : ∀ s, ⟪u, S s⟫_ℝ = 0 := by
    intro s
    rw [hS]
    simp only [inner_add_right, real_inner_smul_right, uw, uv]
    ring
  have ty := fun s => types h H uu (ss s) (us s)
  let T : Set ℝ := {s | ⟪HH K a b u (f u) (S s), HH K a b u (f u) (S s)⟫_ℝ = 1 ∧
    ⟪QQ K a b (S s) (f u), f u⟫_ℝ = 0}
  have hT1 : IsClosed T :=
    (isClosed_eq c1 continuous_const).inter (isClosed_eq c2 continuous_const)
  have hT2 : Tᶜ = {s | (2 - ⟪HH K a b u (f u) (S s), HH K a b u (f u) (S s)⟫_ℝ) ^ 2 =
      4 * ⟪QQ K a b (S s) (f u), f u⟫_ℝ} := by
    ext s
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, T]
    constructor
    · intro hn
      exact (ty s).resolve_left hn
    · rintro e ⟨e1, e2⟩
      rw [e1, e2] at e
      norm_num at e
  have hT3 : IsOpen T := by
    rw [← isClosed_compl_iff, hT2]
    exact isClosed_eq ((continuous_const.sub c1).pow 2) (continuous_const.mul c2)
  have hT4 : (Real.pi / 2) ∈ T := by
    have e : S (Real.pi / 2) = f u := by rw [hS]; simp
    simp only [T, Set.mem_ofPred_eq, e, HH_v h vv uv k1 k2, QQ_v h vv]
    exact ⟨by rw [inner_neg_neg]; exact uu, inner_zero_left _⟩
  have hT5 : T = Set.univ := by
    rcases isClopen_iff.1 ⟨hT1, hT3⟩ with e | e
    · rw [e] at hT4; exact absurd hT4 (Set.notMem_empty _)
    · exact e
  have : s ∈ T := by rw [hT5]; trivial
  simpa only [T, Set.mem_ofPred_eq, hS] using this

lemma allw (h : Cu K) (hc : Continuous fun p : E × E × E => K p.1 p.2.1 p.2.2) (H : Si K a b f)
    (uu : ⟪u, u⟫_ℝ = 1) (uv : ⟪u, f u⟫_ℝ = 0) (k1 : K u u (f u) = 0) (k2 : K (f u) (f u) u = 0)
    {w : E} (ww : ⟪w, w⟫_ℝ = 1) (uw : ⟪u, w⟫_ℝ = 0) :
    ⟪HH K a b u (f u) w, HH K a b u (f u) w⟫_ℝ = 1 ∧ ⟪QQ K a b w (f u), f u⟫_ℝ = 0 := by
  have vv := H.n u uu
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = ⟪w, f u⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : E, r = w - c • f u := ⟨_, rfl⟩
  have hw : w = r + c • f u := by rw [hr]; module
  have rr : ⟪r, r⟫_ℝ = 1 - c ^ 2 := by
    rw [hr]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, ww, vv,
      real_inner_comm w (f u), ← hcd]
    ring
  have rv : ⟪r, f u⟫_ℝ = 0 := by
    rw [hr]; simp only [inner_sub_left, real_inner_smul_left, vv, ← hcd]; ring
  have ur : ⟪u, r⟫_ℝ = 0 := by
    rw [hr]; simp only [inner_sub_right, real_inner_smul_right, uw, uv]; ring
  by_cases h0 : r = 0
  · have c2 : c ^ 2 = 1 := by rw [h0, inner_zero_left] at rr; linarith
    have hw' : w = c • f u := by rw [hw, h0, zero_add]
    rw [hw', HH_smul h, HH_v h vv uv k1 k2, QQ_smul h, QQ_v h vv]
    simp only [real_inner_smul_left, real_inner_smul_right, inner_neg_neg, uu, smul_zero,
      inner_zero_left]
    exact ⟨by linear_combination c2, trivial⟩
  · have rp : 0 < ⟪r, r⟫_ℝ := real_inner_self_pos.2 h0
    obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Real.sqrt (1 - c ^ 2) := ⟨_, rfl⟩
    rw [rr] at rp
    have n2 : n ^ 2 = 1 - c ^ 2 := by rw [hn]; exact Real.sq_sqrt rp.le
    have n0 : n ≠ 0 := by rw [hn]; exact (Real.sqrt_pos.2 rp).ne'
    have := path h hc H uu uv k1 k2 (w := n⁻¹ • r) (by
      simp only [real_inner_smul_left, real_inner_smul_right, rr, ← n2]; field_simp)
      (by rw [real_inner_smul_right, ur, mul_zero]) (by rw [real_inner_smul_left, rv, mul_zero])
      (Real.arcsin c)
    rw [Real.cos_arcsin, ← hn, Real.sin_arcsin (by nlinarith) (by nlinarith), smul_smul,
      mul_inv_cancel₀ n0, one_smul, ← hw] at this
    exact this

/-- The simple eigenvector field is linear. -/
theorem lin (h : Cu K) (hc : Continuous fun p : E × E × E => K p.1 p.2.1 p.2.2) (H : Si K a b f)
    (uu : ⟪u, u⟫_ℝ = 1) (uv : ⟪u, f u⟫_ℝ = 0) (k1 : K u u (f u) = 0) (k2 : K (f u) (f u) u = 0) :
    ∃ A : E →ₗ[ℝ] E, ∀ x, ⟪x, x⟫_ℝ = 1 → ∀ y, QQ K a b x y = ⟪A x, y⟫_ℝ • A x := by
  let L : E →ₗ[ℝ] E := ⟨⟨HH K a b u (f u), HH_add h a b u (f u)⟩, fun c x => HH_smul h a b u (f u) x c⟩
  have hL : ∀ x, L x = HH K a b u (f u) x := fun _ => rfl
  let A : E →ₗ[ℝ] E := ⟨⟨fun x => ⟪u, x⟫_ℝ • f u + L (x - ⟪u, x⟫_ℝ • u), fun x y => by
    simp only [inner_add_right, map_sub, map_add, map_smul]; module⟩, fun c x => by
    simp only [real_inner_smul_right, map_sub, map_smul, RingHom.id_apply]; module⟩
  have hA : ∀ x, A x = ⟪u, x⟫_ℝ • f u + L (x - ⟪u, x⟫_ℝ • u) := fun _ => rfl
  refine ⟨A, fun x xx y => ?_⟩
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = ⟪u, x⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : E, r = x - c • u := ⟨_, rfl⟩
  have hx : x = c • u + r := by rw [hr]; module
  have rr : ⟪r, r⟫_ℝ = 1 - c ^ 2 := by
    rw [hr]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, xx, uu,
      real_inner_comm u x, ← hcd]
    ring
  have ur : ⟪u, r⟫_ℝ = 0 := by
    rw [hr]; simp only [inner_sub_right, real_inner_smul_right, uu, ← hcd]; ring
  have hAx : A x = c • f u + L r := by rw [hA, ← hcd, ← hr]
  by_cases h0 : r = 0
  · have c2 : c ^ 2 = 1 := by rw [h0, inner_zero_left] at rr; linarith
    rw [hAx, h0, map_zero, add_zero]
    rw [show x = c • u by rw [hx, h0, add_zero], QQ_smul h, H.q u uu, smul_smul, real_inner_smul_left,
      smul_smul]
    congr 1
    linear_combination (c ^ 2 * ⟪f u, y⟫_ℝ) * c2
  · have rp : 0 < ⟪r, r⟫_ℝ := real_inner_self_pos.2 h0
    obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Real.sqrt (1 - c ^ 2) := ⟨_, rfl⟩
    rw [rr] at rp
    have n2 : n ^ 2 = 1 - c ^ 2 := by rw [hn]; exact Real.sq_sqrt rp.le
    have n0 : n ≠ 0 := by rw [hn]; exact (Real.sqrt_pos.2 rp).ne'
    obtain ⟨w, hw⟩ : ∃ w : E, w = n⁻¹ • r := ⟨_, rfl⟩
    have rw' : r = n • w := by rw [hw, smul_smul, mul_inv_cancel₀ n0, one_smul]
    have ww : ⟪w, w⟫_ℝ = 1 := by
      rw [hw]; simp only [real_inner_smul_left, real_inner_smul_right, rr, ← n2]; field_simp
    have uw : ⟪u, w⟫_ℝ = 0 := by rw [hw, real_inner_smul_right, ur, mul_zero]
    obtain ⟨t1, t2⟩ := allw h hc H uu uv k1 k2 ww uw
    obtain ⟨T1, T2⟩ := type1 h H uu ww uw t1 t2
    rw [hAx, rw', map_smul, hL]
    set k := HH K a b u (f u) w
    by_cases hc0 : c = 0
    · have n1 : n ^ 2 = 1 := by rw [n2, hc0]; ring
      rw [show x = n • w by rw [hx, hc0, zero_smul, zero_add, rw'], QQ_smul h, T2, hc0, zero_smul,
        zero_add, real_inner_smul_left, smul_smul, smul_smul]
      congr 1
      linear_combination (n ^ 2 * ⟪k, y⟫_ℝ) * n1
    · have ex : x = c • (u + (n / c) • w) := by
        rw [smul_add, smul_smul, mul_div_cancel₀ _ hc0, ← rw', ← hx]
      have ek : c • f u + n • k = c • (f u + (n / c) • k) := by
        rw [smul_add, smul_smul, mul_div_cancel₀ _ hc0]
      rw [ek, ex, QQ_smul h, T1, real_inner_smul_left, smul_smul, smul_smul]
      congr 1
      have e : c ^ 2 * (1 + (n / c) ^ 2) = 1 := by
        field_simp
        linarith
      linear_combination (c ^ 2 * ⟪f u + (n / c) • k, y⟫_ℝ) * e

end Path
section Concrete

variable (S : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ)

noncomputable def Ph (a b c d : E) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, S i j k l * a i * b j * c k * d l

noncomputable def JJ (x y z : E) : E :=
  WithLp.toLp 2 (fun l => ∑ i, ∑ j, ∑ k, (1 / 2 : ℝ) * (x j * y k + y j * x k) * S i j k l * z i)

variable {S}

lemma Ph12 (h : ∀ i j k l, S i j k l = -S j i k l) (a b c d : E) :
    Ph S a b c d = -Ph S b a c d := by
  unfold Ph
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [h j i]; ring

lemma Ph34 (h : ∀ i j k l, S i j k l = -S i j l k) (a b c d : E) :
    Ph S a b c d = -Ph S a b d c := by
  unfold Ph
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [h i j l k]; ring

lemma pairS (h1 : ∀ i j k l, S i j k l = -S j i k l) (h2 : ∀ i j k l, S i j k l = -S i j l k)
    (h3 : ∀ i j k l, S i j k l + S j k i l + S k i j l = 0) (i j k l : Fin 16) :
    S i j k l = S k l i j := by
  linarith [h3 i j k l, h3 j k l i, h3 k l i j, h3 l i j k, h1 i j k l, h1 j k i l, h1 k i j l,
    h1 j k l i, h1 k l j i, h1 l j k i, h1 k l i j, h1 l i k j, h1 i k l j, h1 l i j k, h1 i j l k,
    h1 j l i k, h2 i j k l, h2 j k i l, h2 k i j l, h2 j k l i, h2 k l j i, h2 l j k i, h2 k l i j,
    h2 l i k j, h2 i k l j, h2 l i j k, h2 i j l k, h2 j l i k]

lemma Phpair (h : ∀ i j k l, S i j k l = S k l i j) (a b c d : E) :
    Ph S a b c d = Ph S c d a b := by
  have e : ∀ f : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ,
      ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
    intro f
    calc ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ i, ∑ k, ∑ j, ∑ l, f i j k l :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, ∑ l, f i j k l := Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ l, ∑ j, f i j k l :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
  unfold Ph
  rw [e]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [h k l i j]; ring

lemma inner_JJ (x y z t : E) :
    ⟪JJ S x y z, t⟫_ℝ = (1 / 2 : ℝ) * (Ph S z x y t + Ph S z y x t) := by
  have e : ∀ f : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ,
      ∑ l, ∑ i, ∑ j, ∑ k, f i j k l = ∑ i, ∑ j, ∑ k, ∑ l, f i j k l := by
    intro f
    calc ∑ l, ∑ i, ∑ j, ∑ k, f i j k l = ∑ i, ∑ l, ∑ j, ∑ k, f i j k l := Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ l, ∑ k, f i j k l :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ k, ∑ l, f i j k l :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
  simp only [JJ, Ph, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  rw [e]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma JJ_mulVec (u : E) (w : Fin 16 → ℝ) (l : Fin 16) :
    JJ S u u (WithLp.toLp 2 w) l =
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l).mulVec w l := by
  simp only [JJ, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  ring

lemma inner_eq (u v : E) : ⟪u, v⟫_ℝ = ∑ i, u i * v i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem cu (hS : (∀ i j k l, S i j k l = -S j i k l) ∧
      (∀ i j k l, S i j k l = -S i j l k) ∧
      (∀ i j k l, S i j k l + S j k i l + S k i j l = 0)) : Cu (JJ S) := by
  obtain ⟨h1, h2, h3⟩ := hS
  have hp := pairS h1 h2 h3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    ext l
    simp only [JJ]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    ring
  · intro x x' y z
    ext l
    simp only [JJ, PiLp.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    ring
  · intro c x y z
    ext l
    simp only [JJ, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    ring
  · intro x y z z'
    ext l
    simp only [JJ, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  · intro c x y z
    ext l
    simp only [JJ, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    ring
  · intro x y z t
    rw [real_inner_comm (JJ S x y t) z, inner_JJ, inner_JJ, Phpair hp t x y z,
      Phpair hp t y x z, Ph12 h1 y z t x, Ph34 h2 z y t x, Ph12 h1 x z t y, Ph34 h2 z x t y]
    ring
  · intro x y z
    refine ext_inner_right ℝ fun t => ?_
    rw [inner_zero_left, inner_add_left, inner_add_left, inner_JJ, inner_JJ, inner_JJ,
      Ph12 h1 z x y t, Ph12 h1 z y x t, Ph12 h1 x y z t]
    ring

lemma JJcont : Continuous fun p : E × E × E => JJ S p.1 p.2.1 p.2.2 := by
  unfold JJ
  fun_prop

end Concrete

open Matrix in
/-- A symmetric projection of trace one is the square of a unit vector. -/
lemma rank1 {Q : Matrix (Fin 16) (Fin 16) ℝ} (h1 : Qᵀ = Q) (h2 : Q * Q = Q) (h3 : Q.trace = 1) :
    ∃ p : Fin 16 → ℝ, p ⬝ᵥ p = 1 ∧ Q = vecMulVec p p := by
  have hex : ∃ i, Q *ᵥ Pi.single i 1 ≠ 0 := by
    by_contra hno
    push Not at hno
    have : Q = 0 := by
      ext i j
      have := congrFun (hno j) i
      simpa using this
    rw [this, trace_zero] at h3
    exact zero_ne_one h3
  obtain ⟨i, hx⟩ := hex
  set y := Q *ᵥ Pi.single i 1 with hy
  have hQy : Q *ᵥ y = y := by rw [hy, mulVec_mulVec, h2]
  have hpos : 0 < y ⬝ᵥ y := lt_of_le_of_ne
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (y i))
    (fun h0 => hx (dotProduct_self_eq_zero.1 h0.symm))
  have hr : Real.sqrt (y ⬝ᵥ y) * Real.sqrt (y ⬝ᵥ y) = y ⬝ᵥ y := Real.mul_self_sqrt hpos.le
  have hr0 : Real.sqrt (y ⬝ᵥ y) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  obtain ⟨p, hp⟩ : ∃ p, p = (Real.sqrt (y ⬝ᵥ y))⁻¹ • y := ⟨_, rfl⟩
  have pp : p ⬝ᵥ p = 1 := by
    rw [hp, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv, hr,
      inv_mul_cancel₀ hpos.ne']
  have Qp : Q *ᵥ p = p := by rw [hp, mulVec_smul, hQy]
  have pQ : p ᵥ* Q = p := by rw [← mulVec_transpose, h1, Qp]
  have pt : (vecMulVec p p)ᵀ = vecMulVec p p := by
    ext i j; simp [vecMulVec_apply, mul_comm]
  refine ⟨p, pp, sub_eq_zero.1 ?_⟩
  refine OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1.eq_zero_of_proj_trace_zero ?_ ?_ ?_
  · rw [transpose_sub, h1, pt]
  · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h2, mul_vecMulVec, Qp, vecMulVec_mul, pQ,
      vecMulVec_mul_vecMulVec, pp, one_smul]
    simp
  · rw [trace_sub, h3, trace_vecMulVec, pp, sub_self]

lemma JJ_toLp {S : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ} (x y : E) : JJ S x x y = WithLp.toLp 2
    ((Matrix.of fun l i => ∑ j, ∑ k, x j * x k * S i j k l).mulVec y) := by
  ext l
  exact JJ_mulVec x y l

open Matrix in
/-- A linear unit field gives a curvature tensor. -/
lemma cliff (A : E →ₗ[ℝ] E) (hA : ∀ x : E, ⟪x, x⟫_ℝ = 1 → ⟪A x, x⟫_ℝ = 0) :
    ∃ S : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ((∀ i j k l, S i j k l = -S j i k l) ∧
      (∀ i j k l, S i j k l = -S i j l k) ∧
      (∀ i j k l, S i j k l + S j k i l + S k i j l = 0)) ∧
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) =
          vecMulVec (A (WithLp.toLp 2 u)) (A (WithLp.toLp 2 u)) := by
  have h0 : ∀ x : E, ⟪A x, x⟫_ℝ = 0 := by
    intro x
    by_cases hx : x = 0
    · rw [hx, inner_zero_right]
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    have := hA (‖x‖⁻¹ • x) (by
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp)
    rw [map_smul, real_inner_smul_left, real_inner_smul_right] at this
    simpa [hn] using this
  have h1 : ∀ x y : E, ⟪A x, y⟫_ℝ = -⟪A y, x⟫_ℝ := by
    intro x y
    have := h0 (x + y)
    simp only [map_add, inner_add_left, inner_add_right, h0] at this
    linarith
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin 16) (Fin 16) ℝ, ∀ l i, N l i = A (EuclideanSpace.single i 1) l :=
    ⟨fun l i => A (EuclideanSpace.single i 1) l, fun _ _ => rfl⟩
  have hs : ∀ l i, N l i = -N i l := by
    intro l i
    have := h1 (EuclideanSpace.single i 1) (EuclideanSpace.single l 1)
    simpa [EuclideanSpace.inner_single_right, hN] using this
  have hNt : Nᵀ = -N := by
    ext i j
    rw [transpose_apply, neg_apply, hs j i]
  have hmv : ∀ u : Fin 16 → ℝ, N *ᵥ u = A (WithLp.toLp 2 u) := by
    intro u
    have e : (WithLp.toLp 2 u : E) = ∑ i, u i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    funext l
    rw [e, map_sum]
    simp only [map_smul, mulVec, dotProduct, hN, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  obtain ⟨CT, hCT⟩ : ∃ CT : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ∀ i j k l, CT i j k l =
      (0 : ℝ) * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
        (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
      ∑ _s : Fin 1, (1 / 3 : ℝ) * (N i l * N j k - N j l * N i k - 2 * (N i j * N k l)) :=
    ⟨_, fun _ _ _ _ => rfl⟩
  refine ⟨CT, ⟨?_, ?_, ?_⟩, fun u hu => ?_⟩
  · exact OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1.cliffTensor_skew1 0 (fun _ => 1 / 3)
      (fun _ => N) hCT (fun _ => hNt)
  · intro i j k l
    rw [hCT, hCT]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [hs k l]; ring
  · exact OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1.cliffTensor_bianchi 0 (fun _ => 1 / 3)
      (fun _ => N) hCT (fun _ => hNt)
  · ext l i
    have := OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1.cliffTensor_jacobi 0
      (fun _ => 1 / 3) (fun _ => N) hCT (fun _ => hNt) hu l i
    rw [Matrix.of_apply, this, hmv]
    simp

open Matrix OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1 in
/-- Three eigenvalues, one of them simple. -/
theorem conclude {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ} {t a' b' : ℝ}
    {Q A B : (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ}
    (hR : (∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0))
    (ha : t ≠ a') (hb : t ≠ b')
    (hD : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → (Q u)ᵀ = Q u ∧ Q u * Q u = Q u ∧ (Q u).trace = 1 ∧
      A u * A u = A u ∧ B u * B u = B u ∧ Q u * A u = 0 ∧ Q u * B u = 0 ∧ A u * Q u = 0 ∧
      B u * Q u = 0 ∧ A u * B u = 0 ∧ B u * A u = 0 ∧ Q u + A u + B u = 1 - vecMulVec u u ∧
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) = t • Q u + a' • A u + b' • B u) :
    ∃ S : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ((∀ i j k l, S i j k l = -S j i k l) ∧
      (∀ i j k l, S i j k l = -S i j l k) ∧
      (∀ i j k l, S i j k l + S j k i l + S k i j l = 0)) ∧
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) = Q u := by
  have ha' : t - a' ≠ 0 := sub_ne_zero.2 ha
  have hb' : t - b' ≠ 0 := sub_ne_zero.2 hb
  obtain ⟨KT, hK⟩ := OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1.exists_kt
  obtain ⟨X, hX⟩ : ∃ X : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ∀ i j k l,
      X i j k l = (-1) * (R i j k l - t * KT i j k l) := ⟨_, fun _ _ _ _ => rfl⟩
  have hXc := curv_comb hR (kt_curv hK) (-1) t hX
  have hM : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * X i j k l) =
        (t - a') • A u + (t - b') • B u := by
    intro u hu
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, e1, e2⟩ := hD u hu
    have j1 := jac_comb (Jac := fun S u => Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l)
      (fun _ _ => rfl) R KT (-1) t u
    have j2 := kt_jac (Jac := fun S u => Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l)
      (fun _ _ => rfl) hK hu
    simp only at j1 j2
    simp only [hX]
    rw [j1, j2, ← e1, e2]
    module
  have hq : ∀ u : Fin 16 → ℝ, ∃ p : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      p ⬝ᵥ p = 1 ∧ Q u = vecMulVec p p := by
    intro u
    by_cases hu : ∑ i, u i * u i = 1
    · obtain ⟨p, hp⟩ := rank1 (hD u hu).1 (hD u hu).2.1 (hD u hu).2.2.1
      exact ⟨p, fun _ => hp⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose p hp using hq
  have hun : ∀ x : E, ⟪x, x⟫_ℝ = 1 → ∑ i, x i * x i = 1 := fun x hx => by rw [← inner_eq]; exact hx
  have hvm : ∀ (q : Fin 16 → ℝ) (y : E), (WithLp.toLp 2 ((vecMulVec q q) *ᵥ y) : E) =
      ⟪(WithLp.toLp 2 q : E), y⟫_ℝ • (WithLp.toLp 2 q : E) := by
    intro q y
    ext l
    simp only [mulVec, dotProduct, vecMulVec_apply, PiLp.smul_apply, smul_eq_mul, inner_eq,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hQQ : ∀ x : E, ⟪x, x⟫_ℝ = 1 → ∀ y, QQ (JJ X) (t - a') (t - b') x y =
      WithLp.toLp 2 (Q x *ᵥ y) := by
    intro x hx y
    obtain ⟨-, -, -, aa, bb, -, -, -, -, ab, ba, e1, -⟩ := hD x (hun x hx)
    have eq1 : Q x = ((t - a') * (t - b'))⁻¹ • ((((t - a') • A x + (t - b') • B x) *
        ((t - a') • A x + (t - b') • B x)) - ((t - a') + (t - b')) •
          ((t - a') • A x + (t - b') • B x)) + (1 - vecMulVec x x) := by
      have : ((t - a') • A x + (t - b') • B x) * ((t - a') • A x + (t - b') • B x) -
          ((t - a') + (t - b')) • ((t - a') • A x + (t - b') • B x) =
          ((t - a') * (t - b')) • (-(A x + B x)) := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, aa, bb, ab, ba]
        module
      rw [this, smul_smul, inv_mul_cancel₀ (mul_ne_zero ha' hb'), one_smul, ← e1]
      abel
    have k1 : ∀ z, JJ X x x z = WithLp.toLp 2 (((t - a') • A x + (t - b') • B x) *ᵥ z) := by
      intro z; rw [JJ_toLp, hM x (hun x hx)]
    generalize (t - a') • A x + (t - b') • B x = M at eq1 k1
    rw [eq1, QQ, k1 y, k1, hx, add_mulVec, smul_mulVec, sub_mulVec, ← mulVec_mulVec, smul_mulVec,
      sub_mulVec, one_mulVec, WithLp.toLp_add, WithLp.toLp_smul,
      WithLp.toLp_sub, WithLp.toLp_smul, WithLp.toLp_sub, hvm]
    simp only [mul_one, one_smul]
  have hSi : Si (JJ X) (t - a') (t - b') (fun x => WithLp.toLp 2 (p x)) := by
    refine ⟨fun x hx => ?_, fun x hx y => ?_⟩
    · rw [inner_eq]; exact (hp x (hun x hx)).1
    · rw [hQQ x hx, (hp x (hun x hx)).2, hvm]
  have kz : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      ((t - a') • A u + (t - b') • B u) *ᵥ p u = 0 := by
    intro u hu
    obtain ⟨pp, hQp⟩ := hp u hu
    obtain ⟨-, qq, -, -, -, qa, qb, aq, bq, -, -, e1, -⟩ := hD u hu
    have Qp : Q u *ᵥ p u = p u := by
      funext l
      rw [hQp]
      simp only [mulVec, dotProduct, vecMulVec_apply, mul_assoc, ← Finset.mul_sum]
      have : ∑ i, p u i * p u i = 1 := pp
      rw [this, mul_one]
    have kp : ((t - a') • A u + (t - b') • B u) *ᵥ p u = 0 := by
      rw [← Qp, mulVec_mulVec, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, aq, bq]
      simp
    exact kp
  have kE : ∀ x : E, ⟪x, x⟫_ℝ = 1 → JJ X x x (WithLp.toLp 2 (p x)) = 0 := by
    intro x hx
    rw [JJ_toLp]
    exact congrArg (WithLp.toLp 2) ((congrArg (· *ᵥ p x) (hM x (hun x hx))).trans (kz x (hun x hx)))
  obtain ⟨u, hu⟩ : ∃ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 :=
    ⟨fun i => if i = 0 then 1 else 0, by simp⟩
  have huE : ⟪(WithLp.toLp 2 u : E), (WithLp.toLp 2 u : E)⟫_ℝ = 1 := by rw [inner_eq]; exact hu
  obtain ⟨pp, hQp⟩ := hp u hu
  obtain ⟨-, qq, -, -, -, qa, qb, aq, bq, -, -, e1, -⟩ := hD u hu
  have Qp : Q u *ᵥ p u = p u := by
    funext l
    rw [hQp]
    simp only [mulVec, dotProduct, vecMulVec_apply, mul_assoc, ← Finset.mul_sum]
    have : ∑ i, p u i * p u i = 1 := pp
    rw [this, mul_one]
  have Qu : Q u *ᵥ u = 0 := by
    have : Q u * (1 - vecMulVec u u) = Q u := by
      rw [← e1, Matrix.mul_add, Matrix.mul_add, qq, qa, qb, add_zero, add_zero]
    have h2 : (1 - vecMulVec u u : Matrix (Fin 16) (Fin 16) ℝ) *ᵥ u = 0 := by
      funext l
      rw [sub_mulVec, one_mulVec]
      simp only [Pi.sub_apply, mulVec, dotProduct, vecMulVec_apply, mul_assoc, ← Finset.mul_sum, hu,
        mul_one, sub_self, Pi.zero_apply]
    rw [← this, ← mulVec_mulVec, h2, mulVec_zero]
  have up : u ⬝ᵥ p u = 0 := by
    have : p u ⬝ᵥ (Q u *ᵥ u) = u ⬝ᵥ (Q u *ᵥ p u) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, (hD u hu).1, dotProduct_comm]
    rw [Qu, Qp, dotProduct_zero] at this
    exact this.symm
  obtain ⟨L, hL⟩ := lin (u := (WithLp.toLp 2 u : E)) (cu hXc) JJcont hSi huE
    (by rw [inner_eq]; exact up) (kE _ huE) (dual (cu hXc) hSi kE huE)
  have hQL : ∀ x : E, ⟪x, x⟫_ℝ = 1 → Q x = vecMulVec (L x) (L x) := by
    intro x hx
    ext l i
    have e : (WithLp.toLp 2 (Q x *ᵥ (EuclideanSpace.single i (1 : ℝ) : E)) : E) =
        WithLp.toLp 2 (vecMulVec (L x) (L x) *ᵥ (EuclideanSpace.single i (1 : ℝ) : E)) := by
      rw [← hQQ x hx, hL x hx, hvm]
    have := congrFun (congrArg WithLp.ofLp e) l
    simpa using this
  obtain ⟨S, hS, hSE⟩ := cliff L (fun x hx => by
    obtain ⟨-, qq, tq, -, -, qa, qb, -, -, -, -, e1, -⟩ := hD x (hun x hx)
    have T : Q x * (1 - vecMulVec x x) = Q x := by
      rw [← e1, Matrix.mul_add, Matrix.mul_add, qq, qa, qb, add_zero, add_zero]
    have h2 : (1 - vecMulVec x x : Matrix (Fin 16) (Fin 16) ℝ) *ᵥ x = 0 := by
      funext l
      rw [sub_mulVec, one_mulVec]
      simp only [Pi.sub_apply, mulVec, dotProduct, vecMulVec_apply, mul_assoc, ← Finset.mul_sum,
        hun x hx, mul_one, sub_self, Pi.zero_apply]
    have h3 : Q x *ᵥ x = 0 := by rw [← T, ← mulVec_mulVec, h2, mulVec_zero]
    have h4 := hL x hx x
    rw [hQQ x hx, h3] at h4
    have h5 := congrArg (fun z => ⟪z, x⟫_ℝ) h4
    simp only [real_inner_smul_left] at h5
    have h6 : ⟪(WithLp.toLp 2 (0 : Fin 16 → ℝ) : E), x⟫_ℝ = 0 := by simp
    rw [h6] at h5
    exact mul_self_eq_zero.1 h5.symm)
  refine ⟨S, hS, fun w hw => ?_⟩
  rw [hSE w hw]
  exact (hQL (WithLp.toLp 2 w) (by rw [inner_eq]; exact hw)).symm
end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H4

open scoped InnerProductSpace in
open Matrix OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1
  OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H4 in
theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro R σ m F hR _ hD hc t ht hmt
  have hc2 : (σ.erase t).card = 2 := by rw [Finset.card_erase_of_mem ht, hc]
  obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.1 hc2
  have ha : a ∈ σ.erase t := by rw [hs]; simp
  have hb : b ∈ σ.erase t := by rw [hs]; simp
  have ha1 := Finset.mem_of_mem_erase ha
  have hb1 := Finset.mem_of_mem_erase hb
  have hat := Finset.ne_of_mem_erase ha
  have hbt := Finset.ne_of_mem_erase hb
  have hfull : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → (F t u)ᵀ = F t u ∧ F t u * F t u = F t u ∧
      (F t u).trace = 1 ∧ F a u * F a u = F a u ∧ F b u * F b u = F b u ∧ F t u * F a u = 0 ∧
      F t u * F b u = 0 ∧ F a u * F t u = 0 ∧ F b u * F t u = 0 ∧ F a u * F b u = 0 ∧
      F b u * F a u = 0 ∧ F t u + F a u + F b u = 1 - vecMulVec u u ∧
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) =
        t • F t u + a • F a u + b • F b u := by
    intro u hu
    obtain ⟨x, y, z⟩ := hD u hu
    have z' : F t u + F a u + F b u = 1 - vecMulVec u u := by
      rw [← z, ← Finset.add_sum_erase _ _ ht, hs, Finset.sum_pair hab, add_assoc]
    refine ⟨(x t ht).1, (x t ht).2.1, by rw [(x t ht).2.2.1, hmt]; norm_num, (x a ha1).2.1,
      (x b hb1).2.1, y t ht a ha1 hat.symm, y t ht b hb1 hbt.symm, y a ha1 t ht hat,
      y b hb1 t ht hbt, y a ha1 b hb1 hab, y b hb1 a ha1 hab.symm, z', ?_⟩
    rw [← (x t ht).2.2.2, ← (x a ha1).2.2.2, ← (x b hb1).2.2.2, ← Matrix.mul_add, ← Matrix.mul_add,
      z', mul_tan (jac_self (Jac := fun S u => Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l)
        (fun _ _ => rfl) hR u)]
  exact conclude (A := F a) (B := F b) hR hat.symm hbt.symm hfull
