import OMAStatements.S_oeis_a074980
import Mathlib


-- Reduction oeis-a074980.R2 of A074980: numbers not of the form m^p - n^q with p, q in {2, 3}.
-- Credit: @7fff-zip
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A074980 below 379: elementary descents settle 62 of the 110 Mordell curves

Target: the positive integers `x <= 378` that are not `m^p - n^q` (`m, n` natural, `p, q` in
`{2, 3}`) are exactly the 55 listed values (all of them `2` modulo `4`).

Proved here, with no hypothesis:

* Every unlisted `x` in `1..378` is representable: odd `x` and multiples of `4` as a difference of
  two squares, and the 40 unlisted values `2 (mod 4)` by explicit witnesses, found by a search
  (e.g. `74 = 99^3 - 985^2`, `146 = 195^3 - 2723^2`).
* A listed `x` is never `m^2 - n^2` (squares are `0, 1` modulo `4`) and never `m^3 - n^3`
  (then `m, n <= 11`, a finite check).
* Mordell curves. For a listed `x`, `x = m^2 - n^3` gives an integral point on `y^2 = X^3 + x`,
  and `x = m^3 - n^2` one on `y^2 = X^3 - x`. For 27 of the 55 curves `y^2 = X^3 + x` this file
  shows that there is no integral point at all, by the classical descent of Lebesgue and Mordell
  (`apply_cert`). For a curve `y^2 = X^3 + k` choose integers `t, c, D, d` with
  `c^3 - D d^2 = t^3 k`. Then, with `F = (tX)^2 - c (tX) + c^2 >= 0` and `A = -tD`,
  `(t^2 y)^2 - A d^2 = t (tX + c) F`. A congruence analysis of `X` (modulo `8`, and modulo `9`,
  `3`, `5` or `7` where needed) fixes `F` modulo `4|A|`, hence the Jacobi symbol `(A / F) = -1`.
  So some prime `q` with `(A / q) = -1` divides `F`, and `jacobi_lemma` puts it into `d`, which a
  direct check of the few prime factors of `d` excludes. The certificates `(t, c, D, d)` were
  found by a computer search; the kernel checks each one. Example: `y^2 = X^3 + 6` forces
  `X = 3 (mod 8)`; with `t = 1`, `c = 2`, `D = 2`, `d = 1`: `y^2 + 2 = (X + 2)(X^2 - 2X + 4)` with
  `X^2 - 2X + 4 = 7 (mod 8)`, while `-2` is a square modulo every odd prime factor of `y^2 + 2`.

Left as hypotheses:

* `H1` (descent, held as a step): for 35 listed `x`, the curve `y^2 = X^3 - x` has no integral
  point, i.e. `m^3 = n^2 + x` has no solution in natural numbers. The step proof
  `oeis-a074980.R2.H1` settles all 35 with the same descent (`apply_cert`, certificates with
  `t <= 7` and congruences modulo at most `8 * 63`).
* `H2` (tabulated): the other 28 curves `y^2 = X^3 + x` have no integral point with `X >= 0`.
* `H3` (tabulated): the other 20 curves `y^2 = X^3 - x` have no integral point.
  These 48 curves are not open problems: J. Gebel, A. Petho, H. G. Zimmer, On Mordell's equation,
  Compositio Math. 110 (1998) 335-367, determined all integral points on `Y^2 = X^3 + k` for
  `0 < |k| <= 10^4` (extended to `|k| <= 10^7` by M. A. Bennett and A. Ghadermarzi, LMS J. Comput.
  Math. 18 (2015)). We have not compared with their table rows; our own Sage run
  (`integral_points`, ranks proved by mwrank) finds, on these 48 curves, only the points
  `X = -1` for `k = 10, 50, 82, 122, 226, 290` and `X = -5` for `k = 134, 206, 246`, all with
  `X < 0`. For `k = -122` and `k = -322` Sage could not compute a Mordell-Weil basis
  (`integral_points` raised an error); both curves have analytic rank `0` and trivial torsion,
  so they have no rational point other than the point at infinity. The points at `X < 0` show
  that no argument by congruences alone can settle the nine curves `y^2 = X^3 + k` above.

Overlap: the open reduction oeis-a074980.R1 (another contributor) proves the same elementary part
(written independently here; the witness data are forced) and leaves all 110 curves as two
hypotheses; the gain here is the 62 curves settled by descent (27 in this file, 35 in the step
`H1`). The reduction
oeis-a075788.R1 (thirteen of these values, Pillai's equation) has the three curves
`y^2 = X^3 + 6, 62, 66` as a step; here they are among the 27 settled in this file.
-/

namespace OMA.R_oeis_a074980_R2

open OMA.S_oeis_a074980

/-- Descent-settled curves `y^2 = X^3 - x`: `m^3 = n^2 + x` has no solution in natural numbers. -/
def H1 : Prop :=
  ∀ x ∈ ({6, 10, 14, 34, 42, 46, 58, 62, 66, 70, 78, 82, 86, 114, 134, 158, 162,
    166, 178, 194, 206, 210, 214, 226, 230, 234, 250, 258, 274, 302,
    306, 314, 338, 358, 378} : Finset ℕ), ∀ m n : ℕ, m ^ 3 ≠ n ^ 2 + x

/-- The remaining curves `y^2 = X^3 + x` have no integral point with `X >= 0`
(Gebel-Petho-Zimmer 1998). -/
def H2 : Prop :=
  ∀ x ∈ ({10, 42, 50, 78, 82, 102, 110, 122, 130, 134, 182, 202, 206, 226, 230, 238, 246, 254,
    258, 290, 310, 322, 326, 330, 354, 358, 374, 378} : Finset ℕ), ∀ m n : ℕ, m ^ 2 ≠ n ^ 3 + x

/-- The remaining curves `y^2 = X^3 - x` have no integral point (Gebel-Petho-Zimmer 1998). -/
def H3 : Prop :=
  ∀ x ∈ ({50, 90, 102, 110, 122, 130, 182, 202, 238, 246, 254, 266, 278, 290, 310, 322, 326, 330,
    354, 374} : Finset ℕ), ∀ m n : ℕ, m ^ 3 ≠ n ^ 2 + x

-- Descent machinery.

/-- Reduce a point of `y^2 = x^3 + k` modulo `n`. -/
theorem cast_curve (n : ℕ) {x y k : ℤ} (h : y ^ 2 = x ^ 3 + k) :
    (y : ZMod n) ^ 2 = (x : ZMod n) ^ 3 + (k : ZMod n) := by
  have := congrArg (Int.cast : ℤ → ZMod n) h
  push_cast at this
  exact this

theorem emod_of_cast {n : ℕ} {x : ℤ} {a : ZMod n} {b : ℤ} (h : (x : ZMod n) = a)
    (hb : a = (b : ZMod n)) : x % n = b % n :=
  (ZMod.intCast_eq_intCast_iff' x b n).mp (h.trans hb)

/-- No prime factor of `d` (listed in `l`) has Jacobi symbol `-1`. -/
theorem bad_of_list {A d : ℤ} (l : List ℕ) (hd : d = ((l.prod : ℕ) : ℤ)) (hl : ∀ p ∈ l, p.Prime)
    (hJ : ∀ p ∈ l, jacobiSym A p ≠ -1) :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ d → jacobiSym A p ≠ -1 := by
  intro p hp hpd
  rw [hd, Int.natCast_dvd_natCast] at hpd
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hp)).mp hpd
  rw [(Nat.prime_dvd_prime_iff_eq hp (hl q hq)).mp hpq]
  exact hJ q hq

/-- If `n` divides `u^2 - A v^2` and `(A / n) = -1`, then a prime `p` with `(A / p) = -1`
divides `v`. -/
theorem jacobi_lemma (u v A : ℤ) (n : ℕ) (hdiv : (n : ℤ) ∣ u ^ 2 - A * v ^ 2)
    (hJ : jacobiSym A n = -1) : ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ v ∧ jacobiSym A p = -1 := by
  obtain ⟨q, hq, hqn, hqJ⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hJ
  refine ⟨q, hq, ?_, hqJ⟩
  have hqd : (q : ℤ) ∣ u ^ 2 - A * v ^ 2 :=
    (Int.natCast_dvd_natCast.mpr hqn).trans hdiv
  have := Fact.mk hq
  by_contra hv
  have hv' : (v : ZMod q) ≠ 0 := by
    intro h0
    exact hv ((ZMod.intCast_zmod_eq_zero_iff_dvd v q).mp h0)
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hqJ
  have h0 : ((u ^ 2 - A * v ^ 2 : ℤ) : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hqd
  push_cast at h0
  refine ⟨(u : ZMod q) / v, ?_⟩
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hv' hv')]
  linear_combination -h0

/-- The descent step: a certificate `(t, c, D, d)` with `c^3 - D d^2 = t^3 k`, `A = -tD`, and a
residue `s` of `x` modulo `L = 4|A|` for which `(A / F(s)) = -1` excludes every point of
`y^2 = x^3 + k` with `x = s (mod L)`. -/
theorem apply_cert {k t c D d A x y : ℤ} (h : y ^ 2 = x ^ 3 + k)
    (hc : c ^ 3 - D * d ^ 2 = t ^ 3 * k) (hA : -(t * D) = A)
    (L : ℕ) (hL : 4 * A.natAbs = L) (s : ℤ) (hx : x % L = s % L) (r : ℕ)
    (hr : ((t * s) ^ 2 - c * (t * s) + c ^ 2) % L = r) (hodd : r % 2 = 1)
    (hJ : jacobiSym A r = -1)
    (hbad : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ d → jacobiSym A p ≠ -1) : False := by
  set F : ℤ := (t * x) ^ 2 - c * (t * x) + c ^ 2 with hF
  have hF0 : 0 ≤ F := by nlinarith [sq_nonneg (2 * (t * x) - c), sq_nonneg c]
  have hmod : x ≡ s [ZMOD L] := hx
  have hFm := (((hmod.mul_left t).pow 2).sub ((hmod.mul_left t).mul_left c)).add_right (c ^ 2)
  have hFL : F % L = r := by
    have : F % L = ((t * s) ^ 2 - c * (t * s) + c ^ 2) % L := hFm
    rw [this, hr]
  have h2L : (2 : ℤ) ∣ L := ⟨2 * A.natAbs, by rw [← hL]; push_cast; ring⟩
  have hF2 : F % 2 = 1 := by
    rw [← Int.emod_emod_of_dvd F h2L, hFL]; exact_mod_cast hodd
  have hFt : ((F.toNat : ℕ) : ℤ) = F := Int.toNat_of_nonneg hF0
  have hodd' : Odd F.toNat := Nat.odd_iff.mpr (by omega)
  have hJF : jacobiSym A F.toNat = -1 := by
    rw [jacobiSym.mod_right A hodd', hL]
    have : F.toNat % L = r := by
      have h' : ((F.toNat % L : ℕ) : ℤ) = r := by push_cast; rw [hFt]; exact hFL
      exact_mod_cast h'
    rw [this]; exact hJ
  have hdiv : ((F.toNat : ℕ) : ℤ) ∣ (t ^ 2 * y) ^ 2 - A * d ^ 2 := by
    rw [hFt]
    refine ⟨t * (t * x + c), ?_⟩
    rw [hF]
    linear_combination (t ^ 4) * h - t * hc + d ^ 2 * hA
  obtain ⟨p, hp, hpd, hpJ⟩ := jacobi_lemma (t ^ 2 * y) d A F.toNat hdiv hJF
  exact hbad p hp hpd hpJ

-- The 27 curves `y^2 = X^3 + x` settled here (certificates found by computer search).

theorem curve_p6 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 6) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((6 : ℤ) : ZMod 8) → X = 3 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 1) (c := 2) (D := 2) (d := 1) (A := -2) (by norm_num) (by norm_num)
    8 (by norm_num) 3 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [] (by norm_num) (by simp) (by simp))

theorem curve_p14 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 14) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((14 : ℤ) : ZMod 8) → X = 3 := by decide
  have k9 : ∀ X Y : ZMod 9, Y ^ 2 = X ^ 3 + ((14 : ℤ) : ZMod 9) → X = 2 ∨ X = 5 ∨ X = 8 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
  · have h9 := emod_of_cast (b := 2) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := 2) (D := -6) (d := 1) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 11 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [] (by norm_num) (by simp) (by simp))
  · have h9 := emod_of_cast (b := 5) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := 2) (D := -6) (d := 1) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 11 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [] (by norm_num) (by simp) (by simp))
  · have h9 := emod_of_cast (b := 8) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := 2) (D := -6) (d := 1) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 11 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [] (by norm_num) (by simp) (by simp))

theorem curve_p34 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 34) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((34 : ℤ) : ZMod 8) → X = 7 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 1) (c := -4) (D := -2) (d := 7) (A := 2) (by norm_num) (by norm_num)
    8 (by norm_num) 7 (by push_cast; omega) 5 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [7] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_p46 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 46) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((46 : ℤ) : ZMod 8) → X = 3 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 1) (c := 4) (D := 2) (d := 3) (A := -2) (by norm_num) (by norm_num)
    8 (by norm_num) 3 (by push_cast; omega) 5 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [3] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_p58 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 58) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((58 : ℤ) : ZMod 8) → X = 7 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 1) (c := -10) (D := -2) (d := 23) (A := 2) (by norm_num) (by norm_num)
    8 (by norm_num) 7 (by push_cast; omega) 3 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [23] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_p62 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 62) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((62 : ℤ) : ZMod 8) → X = 3 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 1) (c := 4) (D := 2) (d := 1) (A := -2) (by norm_num) (by norm_num)
    8 (by norm_num) 3 (by push_cast; omega) 5 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [] (by norm_num) (by simp) (by simp))

theorem curve_p66 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 66) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((66 : ℤ) : ZMod 8) → X = 7 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 1) (c := 4) (D := -2) (d := 1) (A := 2) (by norm_num) (by norm_num)
    8 (by norm_num) 7 (by push_cast; omega) 5 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [] (by norm_num) (by simp) (by simp))

theorem curve_p70 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 70) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((70 : ℤ) : ZMod 8) → X = 3 := by decide
  have k9 : ∀ X Y : ZMod 9, Y ^ 2 = X ^ 3 + ((70 : ℤ) : ZMod 9) → X = 0 ∨ X = 3 ∨ X = 6 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
  · have h9 := emod_of_cast (b := 0) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := 4) (D := -6) (d := 1) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 3 (by push_cast; omega) 13 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [] (by norm_num) (by simp) (by simp))
  · have h9 := emod_of_cast (b := 3) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := 4) (D := -6) (d := 1) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 3 (by push_cast; omega) 13 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [] (by norm_num) (by simp) (by simp))
  · have h9 := emod_of_cast (b := 6) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := 4) (D := -6) (d := 1) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 3 (by push_cast; omega) 13 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [] (by norm_num) (by simp) (by simp))

theorem curve_p86 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 86) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((86 : ℤ) : ZMod 8) → X = 3 := by decide
  have k9 : ∀ X Y : ZMod 9, Y ^ 2 = X ^ 3 + ((86 : ℤ) : ZMod 9) → X = 2 ∨ X = 5 ∨ X = 8 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
  · have h9 := emod_of_cast (b := 2) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := -4) (D := -6) (d := 5) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 11 (by push_cast; omega) 13 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [5] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h9 := emod_of_cast (b := 5) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := -4) (D := -6) (d := 5) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 11 (by push_cast; omega) 13 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [5] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h9 := emod_of_cast (b := 8) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := -4) (D := -6) (d := 5) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 11 (by push_cast; omega) 13 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [5] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_p90 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 90) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((90 : ℤ) : ZMod 8) → X = 7 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 2) (c := 9) (D := 1) (d := 3) (A := -2) (by norm_num) (by norm_num)
    8 (by norm_num) 7 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [3] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_p114 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 114) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((114 : ℤ) : ZMod 8) → X = 7 := by decide
  have k9 : ∀ X Y : ZMod 9, Y ^ 2 = X ^ 3 + ((114 : ℤ) : ZMod 9) → X = 1 ∨ X = 4 ∨ X = 7 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
  · have h9 := emod_of_cast (b := 1) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 2) (c := -51) (D := -3) (d := 211) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 7 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [211] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h9 := emod_of_cast (b := 4) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 2) (c := -51) (D := -3) (d := 211) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 7 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [211] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h9 := emod_of_cast (b := 7) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 2) (c := -51) (D := -3) (d := 211) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 7 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [211] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_p158 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 158) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((158 : ℤ) : ZMod 8) → X = 3 := by decide
  have k9 : ∀ X Y : ZMod 9, Y ^ 2 = X ^ 3 + ((158 : ℤ) : ZMod 9) → X = 2 ∨ X = 5 ∨ X = 8 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
  · have h9 := emod_of_cast (b := 2) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := 2) (D := -6) (d := 5) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 11 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [5] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h9 := emod_of_cast (b := 5) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := 2) (D := -6) (d := 5) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 11 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [5] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h9 := emod_of_cast (b := 8) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := 2) (D := -6) (d := 5) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 11 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [5] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_p162 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 162) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((162 : ℤ) : ZMod 8) → X = 7 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 1) (c := 4) (D := -2) (d := 7) (A := 2) (by norm_num) (by norm_num)
    8 (by norm_num) 7 (by push_cast; omega) 5 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [7] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_p166 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 166) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((166 : ℤ) : ZMod 8) → X = 3 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 2) (c := -17) (D := -1) (d := 79) (A := 2) (by norm_num) (by norm_num)
    8 (by norm_num) 3 (by push_cast; omega) 3 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [79] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_p194 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 194) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((194 : ℤ) : ZMod 8) → X = 7 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 1) (c := -12) (D := -2) (d := 31) (A := 2) (by norm_num) (by norm_num)
    8 (by norm_num) 7 (by push_cast; omega) 5 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [31] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_p210 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 210) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((210 : ℤ) : ZMod 8) → X = 7 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 2) (c := -1) (D := -1) (d := 41) (A := 2) (by norm_num) (by norm_num)
    8 (by norm_num) 7 (by push_cast; omega) 3 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [41] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_p214 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 214) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((214 : ℤ) : ZMod 8) → X = 3 := by decide
  have k3 : ∀ X Y : ZMod 3, Y ^ 2 = X ^ 3 + ((214 : ℤ) : ZMod 3) → X = 0 ∨ X = 2 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k3 _ _ (cast_curve 3 h) with e3 | e3
  · have h3 := emod_of_cast (b := 0) e3 (by norm_num)
    norm_num at h3
    exact apply_cert h (t := 6) (c := -1) (D := -1) (d := 215) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 3 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [5, 43] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num))
  · have h3 := emod_of_cast (b := 2) e3 (by norm_num)
    norm_num at h3
    exact apply_cert h (t := 6) (c := -1) (D := -1) (d := 215) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 11 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [5, 43] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num))

theorem curve_p234 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 234) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((234 : ℤ) : ZMod 8) → X = 7 := by decide
  have k3 : ∀ X Y : ZMod 3, Y ^ 2 = X ^ 3 + ((234 : ℤ) : ZMod 3) → X = 0 ∨ X = 1 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k3 _ _ (cast_curve 3 h) with e3 | e3
  · have h3 := emod_of_cast (b := 0) e3 (by norm_num)
    norm_num at h3
    exact apply_cert h (t := 3) (c := 20) (D := 2) (d := 29) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 15 (by push_cast; omega) 13 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [29] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h3 := emod_of_cast (b := 1) e3 (by norm_num)
    norm_num at h3
    exact apply_cert h (t := 3) (c := 20) (D := 2) (d := 29) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 7 (by push_cast; omega) 13 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [29] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_p250 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 250) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((250 : ℤ) : ZMod 8) → X = 7 := by decide
  have k3 : ∀ X Y : ZMod 3, Y ^ 2 = X ^ 3 + ((250 : ℤ) : ZMod 3) → X = 0 ∨ X = 2 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k3 _ _ (cast_curve 3 h) with e3 | e3
  · have h3 := emod_of_cast (b := 0) e3 (by norm_num)
    norm_num at h3
    exact apply_cert h (t := 3) (c := 20) (D := 2) (d := 25) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 15 (by push_cast; omega) 13 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [5, 5] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num))
  · have h3 := emod_of_cast (b := 2) e3 (by norm_num)
    norm_num at h3
    exact apply_cert h (t := 3) (c := 20) (D := 2) (d := 25) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 23 (by push_cast; omega) 13 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [5, 5] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num))

theorem curve_p266 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 266) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((266 : ℤ) : ZMod 8) → X = 7 := by decide
  have k9 : ∀ X Y : ZMod 9, Y ^ 2 = X ^ 3 + ((266 : ℤ) : ZMod 9) → X = 2 ∨ X = 5 ∨ X = 8 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
  · have h9 := emod_of_cast (b := 2) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 2) (c := -59) (D := -3) (d := 263) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 23 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [263] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h9 := emod_of_cast (b := 5) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 2) (c := -59) (D := -3) (d := 263) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 23 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [263] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h9 := emod_of_cast (b := 8) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 2) (c := -59) (D := -3) (d := 263) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 23 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [263] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_p278 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 278) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((278 : ℤ) : ZMod 8) → X = 3 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 1) (c := 10) (D := 2) (d := 19) (A := -2) (by norm_num) (by norm_num)
    8 (by norm_num) 3 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [19] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_p302 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 302) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((302 : ℤ) : ZMod 8) → X = 3 := by decide
  have k3 : ∀ X Y : ZMod 3, Y ^ 2 = X ^ 3 + ((302 : ℤ) : ZMod 3) → X = 1 ∨ X = 2 := by decide
  have k5 : ∀ X Y : ZMod 5, Y ^ 2 = X ^ 3 + ((302 : ℤ) : ZMod 5) → X = 2 ∨ X = 3 ∨ X = 4 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k3 _ _ (cast_curve 3 h) with e3 | e3
  · have h3 := emod_of_cast (b := 1) e3 (by norm_num)
    norm_num at h3
    rcases k5 _ _ (cast_curve 5 h) with e5 | e5 | e5
    · have h5 := emod_of_cast (b := 2) e5 (by norm_num)
      norm_num at h5
      exact apply_cert h (t := 3) (c := -16) (D := -10) (d := 35) (A := 30) (by norm_num) (by norm_num)
        120 (by norm_num) 67 (by push_cast; omega) 73 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [5, 7] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num))
    · have h5 := emod_of_cast (b := 3) e5 (by norm_num)
      norm_num at h5
      exact apply_cert h (t := 2) (c := 21) (D := 5) (d := 37) (A := -10) (by norm_num) (by norm_num)
        40 (by norm_num) 3 (by push_cast; omega) 31 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [37] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h5 := emod_of_cast (b := 4) e5 (by norm_num)
      norm_num at h5
      exact apply_cert h (t := 3) (c := -16) (D := -10) (d := 35) (A := 30) (by norm_num) (by norm_num)
        120 (by norm_num) 19 (by push_cast; omega) 97 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [5, 7] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num))
  · have h3 := emod_of_cast (b := 2) e3 (by norm_num)
    norm_num at h3
    rcases k5 _ _ (cast_curve 5 h) with e5 | e5 | e5
    · have h5 := emod_of_cast (b := 2) e5 (by norm_num)
      norm_num at h5
      exact apply_cert h (t := 3) (c := -16) (D := -10) (d := 35) (A := 30) (by norm_num) (by norm_num)
        120 (by norm_num) 107 (by push_cast; omega) 73 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [5, 7] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num))
    · have h5 := emod_of_cast (b := 3) e5 (by norm_num)
      norm_num at h5
      exact apply_cert h (t := 2) (c := 21) (D := 5) (d := 37) (A := -10) (by norm_num) (by norm_num)
        40 (by norm_num) 3 (by push_cast; omega) 31 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [37] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h5 := emod_of_cast (b := 4) e5 (by norm_num)
      norm_num at h5
      exact apply_cert h (t := 3) (c := -16) (D := -10) (d := 35) (A := 30) (by norm_num) (by norm_num)
        120 (by norm_num) 59 (by push_cast; omega) 97 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [5, 7] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num))

theorem curve_p306 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 306) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((306 : ℤ) : ZMod 8) → X = 7 := by decide
  have k5 : ∀ X Y : ZMod 5, Y ^ 2 = X ^ 3 + ((306 : ℤ) : ZMod 5) → X = 0 ∨ X = 2 ∨ X = 4 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k5 _ _ (cast_curve 5 h) with e5 | e5 | e5
  · have h5 := emod_of_cast (b := 0) e5 (by norm_num)
    norm_num at h5
    exact apply_cert h (t := 5) (c := -42) (D := -2) (d := 237) (A := 10) (by norm_num) (by norm_num)
      40 (by norm_num) 15 (by push_cast; omega) 19 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [3, 79] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num))
  · have h5 := emod_of_cast (b := 2) e5 (by norm_num)
    norm_num at h5
    exact apply_cert h (t := 5) (c := -42) (D := -2) (d := 237) (A := 10) (by norm_num) (by norm_num)
      40 (by norm_num) 7 (by push_cast; omega) 19 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [3, 79] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num))
  · have h5 := emod_of_cast (b := 4) e5 (by norm_num)
    norm_num at h5
    exact apply_cert h (t := 5) (c := -42) (D := -2) (d := 237) (A := 10) (by norm_num) (by norm_num)
      40 (by norm_num) 39 (by push_cast; omega) 19 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [3, 79] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num))

theorem curve_p314 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 314) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((314 : ℤ) : ZMod 8) → X = 7 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 1) (c := 6) (D := -2) (d := 7) (A := 2) (by norm_num) (by norm_num)
    8 (by norm_num) 7 (by push_cast; omega) 3 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [7] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_p178 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 178) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((178 : ℤ) : ZMod 8) → X = 7 := by decide
  have k7 : ∀ X Y : ZMod 7, Y ^ 2 = X ^ 3 + ((178 : ℤ) : ZMod 7) → X = 1 ∨ X = 2 ∨ X = 3 ∨ X = 4 ∨ X = 5 ∨ X = 6 := by decide
  have k9 : ∀ X Y : ZMod 9, Y ^ 2 = X ^ 3 + ((178 : ℤ) : ZMod 9) → X = 0 ∨ X = 3 ∨ X = 6 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k7 _ _ (cast_curve 7 h) with e7 | e7 | e7 | e7 | e7 | e7
  · have h7 := emod_of_cast (b := 1) e7 (by norm_num)
    norm_num at h7
    rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
    · have h9 := emod_of_cast (b := 0) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := -38) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 15 (by push_cast; omega) 163 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 3) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := -38) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 15 (by push_cast; omega) 163 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 6) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := -38) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 15 (by push_cast; omega) 163 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h7 := emod_of_cast (b := 2) e7 (by norm_num)
    norm_num at h7
    rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
    · have h9 := emod_of_cast (b := 0) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := -38) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 135 (by push_cast; omega) 163 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 3) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := -38) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 135 (by push_cast; omega) 163 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 6) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := -38) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 135 (by push_cast; omega) 163 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h7 := emod_of_cast (b := 3) e7 (by norm_num)
    norm_num at h7
    rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
    · have h9 := emod_of_cast (b := 0) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := -38) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 87 (by push_cast; omega) 163 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 3) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := -38) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 87 (by push_cast; omega) 163 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 6) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := -38) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 87 (by push_cast; omega) 163 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h7 := emod_of_cast (b := 4) e7 (by norm_num)
    norm_num at h7
    rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
    · have h9 := emod_of_cast (b := 0) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := -38) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 39 (by push_cast; omega) 163 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 3) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := -38) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 39 (by push_cast; omega) 163 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 6) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := -38) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 39 (by push_cast; omega) 163 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h7 := emod_of_cast (b := 5) e7 (by norm_num)
    norm_num at h7
    rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
    · have h9 := emod_of_cast (b := 0) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := -38) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 159 (by push_cast; omega) 163 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 3) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := -38) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 159 (by push_cast; omega) 163 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 6) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := -38) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 159 (by push_cast; omega) 163 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h7 := emod_of_cast (b := 6) e7 (by norm_num)
    norm_num at h7
    rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
    · have h9 := emod_of_cast (b := 0) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := -38) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 111 (by push_cast; omega) 163 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 3) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := -38) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 111 (by push_cast; omega) 163 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 6) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := -38) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 111 (by push_cast; omega) 163 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_p274 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 274) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((274 : ℤ) : ZMod 8) → X = 7 := by decide
  have k5 : ∀ X Y : ZMod 5, Y ^ 2 = X ^ 3 + ((274 : ℤ) : ZMod 5) → X = 0 ∨ X = 1 ∨ X = 3 := by decide
  have k9 : ∀ X Y : ZMod 9, Y ^ 2 = X ^ 3 + ((274 : ℤ) : ZMod 9) → X = 0 ∨ X = 3 ∨ X = 6 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k5 _ _ (cast_curve 5 h) with e5 | e5 | e5
  · have h5 := emod_of_cast (b := 0) e5 (by norm_num)
    norm_num at h5
    rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
    · have h9 := emod_of_cast (b := 0) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 10) (c := -203) (D := -3) (d := 1697) (A := 30) (by norm_num) (by norm_num)
        120 (by norm_num) 15 (by push_cast; omega) 79 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [1697] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 3) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 10) (c := -203) (D := -3) (d := 1697) (A := 30) (by norm_num) (by norm_num)
        120 (by norm_num) 15 (by push_cast; omega) 79 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [1697] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 6) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 10) (c := -203) (D := -3) (d := 1697) (A := 30) (by norm_num) (by norm_num)
        120 (by norm_num) 15 (by push_cast; omega) 79 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [1697] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h5 := emod_of_cast (b := 1) e5 (by norm_num)
    norm_num at h5
    rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
    · have h9 := emod_of_cast (b := 0) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 10) (c := -203) (D := -3) (d := 1697) (A := 30) (by norm_num) (by norm_num)
        120 (by norm_num) 111 (by push_cast; omega) 79 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [1697] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 3) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 10) (c := -203) (D := -3) (d := 1697) (A := 30) (by norm_num) (by norm_num)
        120 (by norm_num) 111 (by push_cast; omega) 79 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [1697] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 6) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 10) (c := -203) (D := -3) (d := 1697) (A := 30) (by norm_num) (by norm_num)
        120 (by norm_num) 111 (by push_cast; omega) 79 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [1697] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h5 := emod_of_cast (b := 3) e5 (by norm_num)
    norm_num at h5
    rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
    · have h9 := emod_of_cast (b := 0) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 10) (c := -203) (D := -3) (d := 1697) (A := 30) (by norm_num) (by norm_num)
        120 (by norm_num) 63 (by push_cast; omega) 79 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [1697] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 3) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 10) (c := -203) (D := -3) (d := 1697) (A := 30) (by norm_num) (by norm_num)
        120 (by norm_num) 63 (by push_cast; omega) 79 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [1697] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 6) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 10) (c := -203) (D := -3) (d := 1697) (A := 30) (by norm_num) (by norm_num)
        120 (by norm_num) 63 (by push_cast; omega) 79 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [1697] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_p338 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 338) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((338 : ℤ) : ZMod 8) → X = 7 := by decide
  have k7 : ∀ X Y : ZMod 7, Y ^ 2 = X ^ 3 + ((338 : ℤ) : ZMod 7) → X = 0 ∨ X = 3 ∨ X = 5 ∨ X = 6 := by decide
  have k9 : ∀ X Y : ZMod 9, Y ^ 2 = X ^ 3 + ((338 : ℤ) : ZMod 9) → X = 2 ∨ X = 5 ∨ X = 8 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k7 _ _ (cast_curve 7 h) with e7 | e7 | e7 | e7
  · have h7 := emod_of_cast (b := 0) e7 (by norm_num)
    norm_num at h7
    rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
    · have h9 := emod_of_cast (b := 2) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := 2) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 119 (by push_cast; omega) 67 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 5) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := 2) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 119 (by push_cast; omega) 67 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 8) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := 2) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 119 (by push_cast; omega) 67 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h7 := emod_of_cast (b := 3) e7 (by norm_num)
    norm_num at h7
    rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
    · have h9 := emod_of_cast (b := 2) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := 2) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 143 (by push_cast; omega) 67 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 5) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := 2) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 143 (by push_cast; omega) 67 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 8) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := 2) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 143 (by push_cast; omega) 67 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h7 := emod_of_cast (b := 5) e7 (by norm_num)
    norm_num at h7
    rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
    · have h9 := emod_of_cast (b := 2) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := 2) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 47 (by push_cast; omega) 67 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 5) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := 2) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 47 (by push_cast; omega) 67 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 8) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := 2) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 47 (by push_cast; omega) 67 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h7 := emod_of_cast (b := 6) e7 (by norm_num)
    norm_num at h7
    rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
    · have h9 := emod_of_cast (b := 2) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := 2) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 167 (by push_cast; omega) 67 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 5) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := 2) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 167 (by push_cast; omega) 67 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 8) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := 2) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 167 (by push_cast; omega) 67 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

-- Dispatch of the listed values.

theorem listed_facts : ∀ x ∈ ({6, 10, 14, 34, 42, 46, 50, 58, 62, 66, 70, 78, 82, 86, 90, 102, 110,
    114, 122, 130, 134, 158, 162, 166, 178, 182, 194, 202, 206, 210,
    214, 226, 230, 234, 238, 246, 250, 254, 258, 266, 274, 278, 290,
    302, 306, 310, 314, 322, 326, 330, 338, 354, 358, 374, 378} : Finset ℕ), x % 4 = 2 ∧ 1 ≤ x ∧ x ≤ 378 := by
  decide +kernel

theorem plus_split : ∀ x ∈ ({6, 10, 14, 34, 42, 46, 50, 58, 62, 66, 70, 78, 82, 86, 90, 102, 110,
    114, 122, 130, 134, 158, 162, 166, 178, 182, 194, 202, 206, 210,
    214, 226, 230, 234, 238, 246, 250, 254, 258, 266, 274, 278, 290,
    302, 306, 310, 314, 322, 326, 330, 338, 354, 358, 374, 378} : Finset ℕ),
    x ∈ ({6, 14, 34, 46, 58, 62, 66, 70, 86, 90, 114, 158, 162, 166, 178, 194,
    210, 214, 234, 250, 266, 274, 278, 302, 306, 314, 338} : Finset ℕ) ∨
    x ∈ ({10, 42, 50, 78, 82, 102, 110, 122, 130, 134, 182, 202, 206, 226, 230,
    238, 246, 254, 258, 290, 310, 322, 326, 330, 354, 358, 374, 378} : Finset ℕ) := by
  decide +kernel

theorem minus_split : ∀ x ∈ ({6, 10, 14, 34, 42, 46, 50, 58, 62, 66, 70, 78, 82, 86, 90, 102, 110,
    114, 122, 130, 134, 158, 162, 166, 178, 182, 194, 202, 206, 210,
    214, 226, 230, 234, 238, 246, 250, 254, 258, 266, 274, 278, 290,
    302, 306, 310, 314, 322, 326, 330, 338, 354, 358, 374, 378} : Finset ℕ),
    x ∈ ({6, 10, 14, 34, 42, 46, 58, 62, 66, 70, 78, 82, 86, 114, 134, 158, 162,
    166, 178, 194, 206, 210, 214, 226, 230, 234, 250, 258, 274, 302,
    306, 314, 338, 358, 378} : Finset ℕ) ∨
    x ∈ ({50, 90, 102, 110, 122, 130, 182, 202, 238, 246, 254, 266, 278, 290,
    310, 322, 326, 330, 354, 374} : Finset ℕ) := by
  decide +kernel

theorem plus_desc : ∀ x ∈ ({6, 14, 34, 46, 58, 62, 66, 70, 86, 90, 114, 158, 162, 166, 178, 194,
    210, 214, 234, 250, 266, 274, 278, 302, 306, 314, 338} : Finset ℕ),
    ∀ X Y : ℤ, Y ^ 2 = X ^ 3 + (x : ℤ) → False := by
  intro x hx X Y h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact curve_p6 X Y (by exact_mod_cast h)
  · exact curve_p14 X Y (by exact_mod_cast h)
  · exact curve_p34 X Y (by exact_mod_cast h)
  · exact curve_p46 X Y (by exact_mod_cast h)
  · exact curve_p58 X Y (by exact_mod_cast h)
  · exact curve_p62 X Y (by exact_mod_cast h)
  · exact curve_p66 X Y (by exact_mod_cast h)
  · exact curve_p70 X Y (by exact_mod_cast h)
  · exact curve_p86 X Y (by exact_mod_cast h)
  · exact curve_p90 X Y (by exact_mod_cast h)
  · exact curve_p114 X Y (by exact_mod_cast h)
  · exact curve_p158 X Y (by exact_mod_cast h)
  · exact curve_p162 X Y (by exact_mod_cast h)
  · exact curve_p166 X Y (by exact_mod_cast h)
  · exact curve_p178 X Y (by exact_mod_cast h)
  · exact curve_p194 X Y (by exact_mod_cast h)
  · exact curve_p210 X Y (by exact_mod_cast h)
  · exact curve_p214 X Y (by exact_mod_cast h)
  · exact curve_p234 X Y (by exact_mod_cast h)
  · exact curve_p250 X Y (by exact_mod_cast h)
  · exact curve_p266 X Y (by exact_mod_cast h)
  · exact curve_p274 X Y (by exact_mod_cast h)
  · exact curve_p278 X Y (by exact_mod_cast h)
  · exact curve_p302 X Y (by exact_mod_cast h)
  · exact curve_p306 X Y (by exact_mod_cast h)
  · exact curve_p314 X Y (by exact_mod_cast h)
  · exact curve_p338 X Y (by exact_mod_cast h)

-- The elementary cases.

theorem sq_sq {x m n : ℕ} (hx : x % 4 = 2) (h : m ^ 2 = n ^ 2 + x) : False := by
  have key : ∀ a b : ZMod 4, a ^ 2 ≠ b ^ 2 + 2 := by decide
  have hx' : (x : ZMod 4) = 2 := by
    rw [← ZMod.natCast_mod, hx]; rfl
  apply key (m : ZMod 4) (n : ZMod 4)
  rw [← hx']
  exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 4) h

theorem cube_cube : ∀ x ∈ ({6, 10, 14, 34, 42, 46, 50, 58, 62, 66, 70, 78, 82, 86, 90, 102, 110,
    114, 122, 130, 134, 158, 162, 166, 178, 182, 194, 202, 206, 210,
    214, 226, 230, 234, 238, 246, 250, 254, 258, 266, 274, 278, 290,
    302, 306, 310, 314, 322, 326, 330, 338, 354, 358, 374, 378} : Finset ℕ),
    ∀ m n : ℕ, m ^ 3 ≠ n ^ 3 + x := by
  intro x hx m n h
  obtain ⟨_, h1x, hx3⟩ := listed_facts x hx
  have hnm : n + 1 ≤ m := by
    by_contra hc
    have : m ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hcube : (n + 1) ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left hnm 3
  have hn : n ≤ 10 := by nlinarith
  have hm : m ≤ 11 := by
    by_contra hc
    have : 12 ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have : n ^ 3 ≤ 10 ^ 3 := Nat.pow_le_pow_left hn 3
    omega
  have key : ∀ m ≤ 11, ∀ n ≤ 10, m ^ 3 - n ^ 3 ∉ ({6, 10, 14, 34, 42, 46, 50, 58, 62, 66, 70, 78, 82, 86, 90, 102, 110,
    114, 122, 130, 134, 158, 162, 166, 178, 182, 194, 202, 206, 210,
    214, 226, 230, 234, 238, 246, 250, 254, 258, 266, 274, 278, 290,
    302, 306, 310, 314, 322, 326, 330, 338, 354, 358, 374, 378} : Finset ℕ) := by
    decide +kernel
  apply key m hm n hn
  rw [h, Nat.add_sub_cancel_left]
  exact hx

/-- The unlisted `x = 2 (mod 4)` below `379`. -/
theorem unlisted_two : ∀ x < 379, x % 4 = 2 → x ∉ ({6, 10, 14, 34, 42, 46, 50, 58, 62, 66, 70, 78, 82, 86, 90, 102, 110,
    114, 122, 130, 134, 158, 162, 166, 178, 182, 194, 202, 206, 210,
    214, 226, 230, 234, 238, 246, 250, 254, 258, 266, 274, 278, 290,
    302, 306, 310, 314, 322, 326, 330, 338, 354, 358, 374, 378} : Finset ℕ) →
    x ∈ ({2, 18, 22, 26, 30, 38, 54, 74, 94, 98, 106, 118, 126, 138, 142, 146,
    150, 154, 170, 174, 186, 190, 198, 218, 222, 242, 262, 270, 282,
    286, 294, 298, 318, 334, 342, 346, 350, 362, 366, 370} : Finset ℕ) := by
  decide +kernel

theorem rep_of_eq {x m n p q : ℕ} (hp : p = 2 ∨ p = 3) (hq : q = 2 ∨ q = 3)
    (h : m ^ p = n ^ q + x) : Rep x :=
  ⟨m, n, p, q, hp, hq, by
    have h' : ((m ^ p : ℕ) : ℤ) = ((n ^ q + x : ℕ) : ℤ) := by rw [h]
    push_cast at h'
    linarith⟩

theorem rep_of_unlisted (x : ℕ) (h1x : 1 ≤ x) (hx3 : x ≤ 378)
    (hL : x ∉ ({6, 10, 14, 34, 42, 46, 50, 58, 62, 66, 70, 78, 82, 86, 90, 102, 110,
    114, 122, 130, 134, 158, 162, 166, 178, 182, 194, 202, 206, 210,
    214, 226, 230, 234, 238, 246, 250, 254, 258, 266, 274, 278, 290,
    302, 306, 310, 314, 322, 326, 330, 338, 354, 358, 374, 378} : Finset ℕ)) : Rep x := by
  rcases Nat.even_or_odd x with ⟨j, hj⟩ | ⟨j, hj⟩
  · rcases Nat.even_or_odd j with ⟨i, hi⟩ | ⟨i, hi⟩
    · obtain ⟨u, rfl⟩ : ∃ u, i = u + 1 := ⟨i - 1, by omega⟩
      exact rep_of_eq (m := u + 2) (n := u) (Or.inl rfl) (Or.inl rfl) (by rw [hj, hi]; ring)
    · have hW := unlisted_two x (by omega) (by omega) hL
      simp only [Finset.mem_insert, Finset.mem_singleton] at hW
      rcases hW with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact rep_of_eq (m := 3) (n := 5) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 3) (n := 3) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 7) (n := 3) (Or.inl rfl) (Or.inr rfl) (by norm_num)
      · exact rep_of_eq (m := 3) (n := 1) (Or.inr rfl) (Or.inr rfl) (by norm_num)
      · exact rep_of_eq (m := 83) (n := 19) (Or.inl rfl) (Or.inr rfl) (by norm_num)
      · exact rep_of_eq (m := 37) (n := 11) (Or.inl rfl) (Or.inr rfl) (by norm_num)
      · exact rep_of_eq (m := 9) (n := 3) (Or.inl rfl) (Or.inr rfl) (by norm_num)
      · exact rep_of_eq (m := 99) (n := 985) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 11) (n := 3) (Or.inl rfl) (Or.inr rfl) (by norm_num)
      · exact rep_of_eq (m := 5) (n := 3) (Or.inr rfl) (Or.inr rfl) (by norm_num)
      · exact rep_of_eq (m := 11) (n := 35) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 7) (n := 15) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 15) (n := 57) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 173) (n := 31) (Or.inl rfl) (Or.inr rfl) (by norm_num)
      · exact rep_of_eq (m := 13) (n := 3) (Or.inl rfl) (Or.inr rfl) (by norm_num)
      · exact rep_of_eq (m := 195) (n := 2723) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 175) (n := 2315) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 111) (n := 23) (Or.inl rfl) (Or.inr rfl) (by norm_num)
      · exact rep_of_eq (m := 59) (n := 453) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 7) (n := 13) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 23) (n := 7) (Or.inl rfl) (Or.inr rfl) (by norm_num)
      · exact rep_of_eq (m := 39) (n := 11) (Or.inl rfl) (Or.inr rfl) (by norm_num)
      · exact rep_of_eq (m := 15) (n := 3) (Or.inl rfl) (Or.inr rfl) (by norm_num)
      · exact rep_of_eq (m := 7) (n := 5) (Or.inr rfl) (Or.inr rfl) (by norm_num)
      · exact rep_of_eq (m := 7) (n := 11) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 11) (n := 33) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 7) (n := 9) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 39) (n := 243) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 25) (n := 7) (Or.inl rfl) (Or.inr rfl) (by norm_num)
      · exact rep_of_eq (m := 23) (n := 109) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 7) (n := 7) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 19) (n := 81) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 7) (n := 5) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 7) (n := 3) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 7) (n := 1) (Or.inr rfl) (Or.inr rfl) (by norm_num)
      · exact rep_of_eq (m := 61) (n := 15) (Or.inl rfl) (Or.inr rfl) (by norm_num)
      · exact rep_of_eq (m := 41) (n := 11) (Or.inl rfl) (Or.inr rfl) (by norm_num)
      · exact rep_of_eq (m := 27) (n := 139) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 85) (n := 19) (Or.inl rfl) (Or.inr rfl) (by norm_num)
      · exact rep_of_eq (m := 11) (n := 31) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  · exact rep_of_eq (m := j + 1) (n := j) (Or.inl rfl) (Or.inl rfl) (by rw [hj]; ring)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a074980.main := by
  intro h1 h2 h3
  ext x
  simp only [Set.mem_ofPred_eq, Finset.mem_coe]
  constructor
  · rintro ⟨h1x, hx3, hnot⟩
    by_contra hL
    exact hnot (rep_of_unlisted x h1x hx3 hL)
  · intro hL
    obtain ⟨h4, h1x, hx3⟩ := listed_facts x hL
    refine ⟨h1x, hx3, ?_⟩
    rintro ⟨m, n, p, q, hp, hq, h⟩
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact sq_sq h4 (by exact_mod_cast (by linarith : (m : ℤ) ^ 2 = (n : ℤ) ^ 2 + x))
    · rcases plus_split x hL with hP | hS
      · exact plus_desc x hP n m (by linarith)
      · exact h2 x hS m n (by exact_mod_cast (by linarith : (m : ℤ) ^ 2 = (n : ℤ) ^ 3 + x))
    · rcases minus_split x hL with hP | hS
      · exact h1 x hP m n (by exact_mod_cast (by linarith : (m : ℤ) ^ 3 = (n : ℤ) ^ 2 + x))
      · exact h3 x hS m n (by exact_mod_cast (by linarith : (m : ℤ) ^ 3 = (n : ℤ) ^ 2 + x))
    · exact cube_cube x hL m n (by exact_mod_cast (by linarith : (m : ℤ) ^ 3 = (n : ℤ) ^ 3 + x))

end OMA.R_oeis_a074980_R2


section
/-!
# Direct descent for the 28 remaining positive Mordell curves of A074980

These curves fall in the range studied by Gebel, Pethő and Zimmer (1998)
and Bennett and Ghadermarzi (2015). This proof uses neither their tables
nor a general integral-point solver.

* A collision in a rectangle produces an element of small norm quotient
  in an integral quadratic order. Divisibility certificates at the roots
  of D modulo that quotient and the Pell unit theorem reduce the equation
  to finitely many binary cubic forms.
* Congruences eliminate seventeen forms. For the other seventeen, work
  in cubic orders represented by integer triples. A real embedding and
  an integer norm gap give cyclicity for every subgroup of norm-one units.
* The computed powers at a split prime contain the entire possible
  unit orbit. For a monic form a lift modulo the prime square forces
  the third coordinate of any nontrivial candidate to be nonzero.
  This step matters because some curves do have negative integral points.

All inputs to the finite checks are verified in the kernel.
-/

namespace Pos

/-- The box of possible pairs contains more than z points. -/
private theorem box (H z : ℤ) (hH : 0 < H) (hz : 0 < z) :
    ∃ m n : ℤ, 0 ≤ m ∧ 0 ≤ n ∧ m^2 ≤ H*z ∧ H*n^2 ≤ z ∧ z < (m+1)*(n+1) := by
  let m : ℤ := ((H*z).toNat.sqrt : ℤ)
  let n : ℤ := m / H
  have hm : 0 ≤ m := by unfold m; positivity
  have hn : 0 ≤ n := Int.ediv_nonneg hm hH.le
  have hm1 : m^2 ≤ H*z := by
    calc
      m^2 ≤ ((H*z).toNat : ℤ) := by
        unfold m
        exact_mod_cast Nat.sqrt_le' (H*z).toNat
      _ = H*z := Int.toNat_of_nonneg (by positivity)
  have hm2 : H*z < (m+1)^2 := by
    calc
      H*z = ((H*z).toNat : ℤ) := (Int.toNat_of_nonneg (by positivity)).symm
      _ < (m+1)^2 := by
        unfold m
        exact_mod_cast Nat.lt_succ_sqrt' (H*z).toNat
  refine ⟨m, n, hm, hn, hm1, ?_, ?_⟩
  · have he : H*n ≤ m := by rw [mul_comm]; exact Int.ediv_mul_le m hH.ne'
    have h : (H*n)^2 ≤ m^2 := sq_le_sq' ((neg_nonpos.mpr hm).trans (mul_nonneg hH.le hn)) he
    apply le_of_mul_le_mul_left _ hH
    linarith only [hm1, h]
  · have he : m+1 ≤ H*(n+1) := by
      unfold n
      linarith only [Int.emod_add_mul_ediv m H, Int.emod_lt_of_pos m hH]
    have h := mul_le_mul_of_nonneg_left he (show 0 ≤ m+1 by omega)
    apply lt_of_mul_lt_mul_left _ hH.le
    linarith only [hm2, h]

/-- A collision modulo z gives j = ky + sz with both j and k small. -/
private theorem collision (H y z : ℤ) (hH : 0 < H) (hz : 0 < z) :
    ∃ k s : ℤ, ((k*y+s*z) ≠ 0 ∨ k ≠ 0) ∧ (k*y+s*z)^2 ≤ H*z ∧ H*k^2 ≤ z := by
  obtain ⟨m, n, hm, hn, hm1, hn1, hc⟩ := box H z hH hz
  let S := Finset.Icc 0 m ×ˢ Finset.Icc 0 n
  let T := Finset.Ico 0 z
  let f : ℤ × ℤ → ℤ := fun t => (t.1-t.2*y)%z
  have hcard : T.card < S.card := by
    simp only [S, T, Finset.card_product, Int.card_Icc, Int.card_Ico, sub_zero]
    rw [← Int.ofNat_lt, Nat.cast_mul, Int.toNat_of_nonneg hz.le,
      Int.toNat_of_nonneg (show 0 ≤ m+1 by omega), Int.toNat_of_nonneg (show 0 ≤ n+1 by omega)]
    exact hc
  have hf : Set.MapsTo f (↑S) (↑T) := by
    intro t _
    exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hz.ne', Int.emod_lt_of_pos _ hz⟩
  obtain ⟨p, hp, q, hq, hpq, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hf
  simp only [S, Finset.mem_product, Finset.mem_Icc] at hp hq
  have he' : (p.1-p.2*y) ≡ (q.1-q.2*y) [ZMOD z] := he
  obtain ⟨s, hs⟩ := Int.modEq_iff_dvd.mp he'
  have hj : (q.2-p.2)*y + s*z = q.1-p.1 := by linear_combination -hs
  refine ⟨q.2-p.2, s, ?_⟩
  rw [hj]
  refine ⟨?_, le_trans (sq_le_sq' (by omega) (by omega)) hm1,
    le_trans (mul_le_mul_of_nonneg_left (sq_le_sq' (by omega) (by omega)) hH.le) hn1⟩
  by_contra! h
  exact hpq (Prod.ext (by omega) (by omega))
private theorem scaled_square (e : ℕ) (he : 0 < e) (a : ℤ) :
    a^2 ≤ (a*(e : ℤ))^2 := by
  rw [mul_pow]
  exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (by omega))

/-- Dividing both entries of a collision by their gcd preserves the bounds. -/
private theorem primitive (H y z : ℤ) (hH : 0 < H) (hz : 0 < z) :
    ∃ k s u v : ℤ, k*v-u*s = 1 ∧ (k*y+s*z)^2 ≤ H*z ∧ H*k^2 ≤ z := by
  obtain ⟨k₀, s₀, hne, hj, hk⟩ := collision H y z hH hz
  have hc : 0 < k₀.gcd s₀ := by
    refine Nat.pos_of_ne_zero fun hc => ?_
    obtain ⟨ha, hb⟩ := Int.gcd_eq_zero_iff.mp hc
    simp [ha, hb] at hne
  obtain ⟨e, k, s, he, hks, h₁, h₂⟩ := Int.exists_gcd_one' hc
  obtain ⟨v, w, hvw⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hks
  refine ⟨k, s, -w, v, by linear_combination hvw, ?_, ?_⟩
  · have h : (k*y+s*z)*(e : ℤ) = k₀*y+s₀*z := by rw [h₁, h₂]; ring
    exact (scaled_square e he (k*y+s*z)).trans (by rw [h]; exact hj)
  · rw [h₁] at hk
    exact le_trans (mul_le_mul_of_nonneg_left (scaled_square e he k) hH.le) hk

private def form (y z k s : ℤ) := k^2*z^2+2*y*k*s+s^2*z
private def pair (y z k s u v : ℤ) := k*u*z^2+(k*v+u*s)*y+s*v*z

private theorem bounds (g h H y z k s u v : ℤ)
    (hg : 0 < g) (hh : 0 < h) (hH : 0 < H) (hbound : h^2*g < H^2)
    (hns : ∀ a b : ℤ, a^2 = (h^2*g)*b^2 → a = 0 ∧ b = 0)
    (hz : 0 < z) (he : y^2 = z^3+h^2*g)
    (hc : k*v-u*s = 1) (hj : (k*y+s*z)^2 ≤ H*z) (hk : H*k^2 ≤ z) :
    0 < |form y z k s| ∧ |form y z k s| ≤ H ∧
      |form y z k s| ∣ (pair y z k s u v)^2 - h^2*g := by
  let j := k*y+s*z
  have hf : j^2-h^2*g*k^2 = form y z k s * z := by
    unfold j form
    linear_combination k^2 * he
  refine ⟨abs_pos.mpr ?_, abs_le.mpr ⟨?_, ?_⟩, ?_⟩
  · intro hn
    obtain ⟨hj0,hk0⟩ := hns j k (by rw [hn] at hf; linarith only [hf])
    have hs0 : s = 0 := by
      unfold j at hj0
      rw [hk0, zero_mul, zero_add] at hj0
      exact (mul_eq_zero.mp hj0).resolve_right hz.ne'
    simp [hk0, hs0] at hc
  · have hl : h^2*g*k^2 ≤ H*z := by
      calc
        _ ≤ H^2*k^2 := mul_le_mul_of_nonneg_right hbound.le (sq_nonneg _)
        _ = H*(H*k^2) := by ring
        _ ≤ H*z := mul_le_mul_of_nonneg_left hk hH.le
    apply le_of_mul_le_mul_right _ hz
    linarith only [hf, hl, sq_nonneg j]
  · apply le_of_mul_le_mul_right _ hz
    change j^2 ≤ _ at hj
    linarith only [hf, hj, show 0 ≤ h^2*g*k^2 by positivity]
  · rw [abs_dvd]
    refine ⟨form y z u v, ?_⟩
    unfold pair form
    linear_combination (k*v-u*s)^2 * he + (h^2*g*(k*v-u*s+1)) * hc

open Zsqrtd

private theorem combination {g i j d : ℤ} {V L : Zsqrtd g}
    (he : V=(i : Zsqrtd g)*L+↑j*↑d) :
    ∃ a b : ℤ, V=(a : Zsqrtd g)*L+↑b*↑|d| := by
  rcases le_or_gt 0 d with h | h
  · exact ⟨i, j, by rw [abs_of_nonneg h]; exact he⟩
  · exact ⟨i, -j, by rw [abs_of_neg h, Int.cast_neg, Int.cast_neg, neg_mul_neg]; exact he⟩

private theorem lattice (g h y z k s u v : ℤ) (hc : k*v-u*s = 1) :
    let γ : Zsqrtd g := ⟨y,h⟩
    let L : Zsqrtd g := ⟨pair y z k s u v,h⟩
    let d := |form y z k s|
    (∃ i j : ℤ, ↑k*γ+↑s*↑z=(i : Zsqrtd g)*L+↑j*↑d) ∧
    (∃ i j : ℤ, ↑k*(↑z)^2+↑s*star γ=(i : Zsqrtd g)*L+↑j*↑d) := by
  dsimp only
  constructor
  · apply combination (i := k) (j := -u)
    ext <;> simp [form, pair, pow_two]
    · linear_combination -(k*y+s*z) * hc
  · apply combination (i := -s) (j := v)
    ext <;> simp [form, pair, pow_two]
    · linear_combination -(k*z^2+s*y) * hc

/-- Polynomial identities for the two cubics. No division in the quadratic ring is needed. -/
private theorem cubes {A : Type} [CommRing A] (Y W X K T : A) (hn : Y*W=X^3) :
    let R := K*Y+T*X
    let S := K*X^2+T*W
    let a := K^3*Y^2 + 3*K^2*T*X*Y + 3*K*T^2*X^2 + T^3*W
    R^3 = a*Y ∧ (Y-W)^2*a = (Y-2*W)*R^3+S^3 := by
  let R := K*Y+T*X
  let S := K*X^2+T*W
  let a := K^3*Y^2 + 3*K^2*T*X*Y + 3*K*T^2*X^2 + T^3*W
  have hr : R^3 = a*Y := by
    unfold R a
    linear_combination -T^3 * hn
  have hs : S^3 = a*W^2 := by
    unfold S a
    linear_combination -(K^3*(X^3+Y*W)+3*K^2*T*X*W) * hn
  change R^3 = a*Y ∧ (Y-W)^2*a = (Y-2*W)*R^3+S^3
  exact ⟨hr, by rw [hr, hs]; ring⟩

private theorem quadratic (g h y z k s : ℤ) (hz : 0 < z) (he : y^2 = z^3+h^2*g) :
    let γ : Zsqrtd g := ⟨y,h⟩
    let R := ↑k*γ+↑s*↑z
    let S := (↑k : Zsqrtd g)*(↑z)^2+↑s*star γ
    ∃ α : Zsqrtd g, R^3=α*γ ∧ (4 : Zsqrtd g)*↑(h^2*g)*α=(γ-2*star γ)*R^3+S^3 ∧
        α.norm=(form y z k s)^3 := by
  let γ : Zsqrtd g := ⟨y,h⟩
  let R := ↑k*γ+↑s*↑z
  let K := (k : Zsqrtd g)
  let T := (s : Zsqrtd g)
  let X := (z : Zsqrtd g)
  let α := K^3*γ^2 + 3*K^2*T*X*γ + 3*K*T^2*X^2 + T^3*star γ
  have hy : γ.norm = z^3 := by
    simp only [γ, norm_def]
    linear_combination he
  have hr : R.norm = form y z k s * z := by
    simp [R, γ, norm_def, form]
    linear_combination k^2 * he
  have hn : γ*star γ = X^3 := by
    rw [← norm_eq_mul_conj, hy, Int.cast_pow]
  have hD : (γ-star γ)^2 = (4 : Zsqrtd g)*↑(h^2*g) := by
    ext <;> simp [γ, pow_two]
    ring
  have h := cubes γ (star γ) X K T hn
  have hR : R^3 = α*γ := h.1
  refine ⟨α, hR, ?_, ?_⟩
  · rw [← hD]
    exact h.2
  · apply mul_right_cancel₀ (show z^3 ≠ 0 by positivity)
    calc
      α.norm * z^3 = (α*γ).norm := by rw [Zsqrtd.norm_mul, hy]
      _ = form y z k s ^ 3 * z ^ 3 := by
        rw [← hR, pow_succ R 2, pow_two, Zsqrtd.norm_mul, Zsqrtd.norm_mul, hr]
        ring

private theorem signed_cube (a d : ℤ) (he : a = d^3) :
    a = |d|^3 ∨ a = -(|d|^3) := by
  rcases le_or_gt 0 d with h | h
  · left
    rwa [abs_of_nonneg h]
  · right
    rw [abs_of_neg h, he]
    ring

theorem start (g h H y z : ℤ) (hg : 0 < g) (hh : 0 < h) (hH : 0 < H)
    (hbound : h^2*g < H^2) (hns : ∀ a b : ℤ, a^2 = (h^2*g)*b^2 → a = 0 ∧ b = 0)
    (hz : 0 < z) (he : y^2 = z^3+h^2*g) :
    ∃ (d r : ℤ) (R S α : Zsqrtd g),
      let γ : Zsqrtd g := ⟨y,h⟩
      let L : Zsqrtd g := ⟨r,h⟩
      0 < d ∧ d ≤ H ∧ d ∣ r^2-h^2*g ∧
      (∃ i j : ℤ, R=(i : Zsqrtd g)*L+↑j*↑d) ∧
      (∃ i j : ℤ, S=(i : Zsqrtd g)*L+↑j*↑d) ∧
      R^3=α*γ ∧ (4 : Zsqrtd g)*↑(h^2*g)*α=(γ-2*star γ)*R^3+S^3 ∧
      (α.norm=d^3 ∨ α.norm= -(d^3)) := by
  obtain ⟨k,s,u,v,hc,hj,hk⟩ := primitive H y z hH hz
  obtain ⟨hp,hl,hd⟩ := bounds g h H y z k s u v hg hh hH hbound hns hz he hc hj hk
  obtain ⟨hr,hs⟩ := lattice g h y z k s u v hc
  obtain ⟨α,hR,hS,hn⟩ := quadratic g h y z k s hz he
  let γ : Zsqrtd g := ⟨y,h⟩
  let R : Zsqrtd g := ↑k*γ+↑s*↑z
  let S : Zsqrtd g := ↑k*(↑z)^2+↑s*star γ
  exact ⟨|form y z k s|, pair y z k s u v, R, S, α,
    hp, hl, hd, hr, hs, hR, hS, signed_cube α.norm _ hn⟩

end Pos

namespace Pos
namespace Grid

section Cubic
variable {A : Type} [CommRing A] {d L T U X Y : A} {j n : ℕ}

/-- The divisibility needed after accumulating j linear factors. -/
private def stage (d L T : A) (n j : ℕ) (X : A) : Prop :=
  ∀ i : ℕ, j+i ≤ n → d^(j+i) ∣ T*X*L^i

private theorem next (h : stage d L T n j X) (hy : ∃ a b : A, Y = a*L+b*d) :
    stage d L T n (j+1) (Y*X) := by
  obtain ⟨a,b,rfl⟩ := hy
  intro i hi
  have ht := h (i+1) (by omega)
  have hs := h i (by omega)
  rw [show j+1+i = j+(i+1) by omega]
  calc
    d^(j+(i+1)) ∣ a*(T*X*L^(i+1)) + b*(d*(T*X*L^i)) := by
      apply dvd_add (dvd_mul_of_dvd_right ht _)
      rw [← Nat.add_assoc, pow_succ']
      exact dvd_mul_of_dvd_right (mul_dvd_mul_left d hs) b
    _ = T*((a*L+b*d)*X)*L^i := by ring

private theorem cube (h : stage d L T n j X) (hy : ∃ a b : A, Y = a*L+b*d) :
    stage d L T n (j+3) (Y^3*X) := by
  rw [show Y^3*X = Y*(Y*(Y*X)) by ring]
  exact next (next (next h hy) hy) hy

private theorem sum (h : stage d L T n j X) (h' : stage d L T n j Y)
    (a b : A) : stage d L T n j (a*X+b*Y) := by
  intro i hi
  calc
    d^(j+i) ∣ a*(T*X*L^i) + b*(T*Y*L^i) :=
      dvd_add (dvd_mul_of_dvd_right (h i hi) a) (dvd_mul_of_dvd_right (h' i hi) b)
    _ = T*(a*X+b*Y)*L^i := by ring

private theorem total {m : ℕ} (a b : A)
    (hx : ∃ c f : A, X = c*L+f*d) (hy : ∃ c f : A, Y = c*L+f*d)
    (ht : ∀ i : ℕ, i ≤ 3*m → d^i ∣ T*L^i) :
    d^(3*m) ∣ T*(a*X^3+b*Y^3)^m := by
  have hs (l : ℕ) : stage d L T (3*m) (3*l) ((a*X^3+b*Y^3)^l) := by
    induction l with
    | zero =>
      intro i hi
      simpa using ht i (by simpa using hi)
    | succ l ih =>
      rw [Nat.mul_succ, pow_succ', show ∀ v : A,
        (a*X^3+b*Y^3)*v = a*(X^3*v)+b*(Y^3*v) by intro v; ring]
      exact sum (cube ih hx) (cube ih hy) a b
  simpa using hs m 0 (by omega)

end Cubic

variable {g : ℤ}

private theorem cancel_int {X Y : Zsqrtd g} {n : ℤ} (hn : n ≠ 0)
    (h : (n : Zsqrtd g) * X = n * Y) : X = Y := by
  apply Zsqrtd.ext
  · apply mul_left_cancel₀ hn
    simpa [Zsqrtd.re_mul] using congrArg Zsqrtd.re h
  · apply mul_left_cancel₀ hn
    simpa [Zsqrtd.im_mul] using congrArg Zsqrtd.im h

private theorem norm_pow (X : Zsqrtd g) (m : ℕ) : (X^m).norm = X.norm^m :=
  map_pow (Zsqrtd.normMonoidHom : Zsqrtd g →* ℤ) X m

/-- Cancel a single norm with either sign, then strip the auxiliary factor B. -/
private theorem strip {B : ℤ} {X C : Zsqrtd g} (hB : 0 < B)
    (hreg : ∀ W : Zsqrtd g, B^2 ∣ W.norm → (B : Zsqrtd g) ∣ W)
    (hnc : C.norm ≠ 0) (hnx : X.norm = C.norm ∨ X.norm = -C.norm)
    (e : ℕ) (Y : Zsqrtd g) (he : (B : Zsqrtd g)^e * X = C * Y) :
    ∃ W : Zsqrtd g, X = C*W ∧ (W.norm=1 ∨ W.norm= -1) := by
  induction e generalizing Y with
  | zero =>
    rw [pow_zero, one_mul] at he
    refine ⟨Y, he, ?_⟩
    rw [he, Zsqrtd.norm_mul] at hnx
    rcases hnx with h | h
    · exact Or.inl (mul_left_cancel₀ hnc (h.trans (mul_one _).symm))
    · exact Or.inr (mul_left_cancel₀ hnc (h.trans (mul_neg_one _).symm))
  | succ e ih =>
    have h := congrArg Zsqrtd.norm he
    rw [Zsqrtd.norm_mul, norm_pow, Zsqrtd.norm_intCast, ← sq, Zsqrtd.norm_mul] at h
    have hy : B^2 ∣ Y.norm := by
      rw [pow_succ] at h
      rcases hnx with hx | hx <;> rw [hx] at h
      · refine ⟨(B^2)^e, mul_left_cancel₀ hnc ?_⟩
        rw [← h]
        ring
      · refine ⟨-((B^2)^e), mul_left_cancel₀ hnc ?_⟩
        rw [← h]
        ring
    obtain ⟨Z,hZ⟩ := hreg Y hy
    apply ih Z
    apply cancel_int hB.ne'
    rw [pow_succ', hZ] at he
    calc
      _ = ((B : Zsqrtd g) * (B : Zsqrtd g)^e) * X := by ring
      _ = C * (B * Z) := he
      _ = _ := by ring

private theorem linear {d r r₀ h : ℤ} {X : Zsqrtd g} (hr : d ∣ r-r₀)
    (hX : ∃ i j : ℤ, X=(i:Zsqrtd g)*(⟨r,h⟩:Zsqrtd g)+↑j*↑d) :
    ∃ i j : Zsqrtd g, X = i*(⟨r₀,h⟩:Zsqrtd g)+j*↑d := by
  obtain ⟨u,hu⟩ := hr
  obtain ⟨i,j,rfl⟩ := hX
  refine ⟨↑i, ↑j + (i : Zsqrtd g)*↑u, ?_⟩
  have he : (⟨r,h⟩ : Zsqrtd g) = (⟨r₀,h⟩ : Zsqrtd g) + ↑u*↑d := by
    apply Zsqrtd.ext
    · simp [Zsqrtd.re_add, Zsqrtd.re_mul]
      linarith
    · simp [Zsqrtd.im_add, Zsqrtd.im_mul]
  rw [he]
  ring

end Grid

/-- The finite divisibilities of the conjugate of C, together with the cubic
identity on the grid, certify that α^m is C times an integral unit. -/
theorem gridDvd (g h d r r₀ B : ℤ) (m : ℕ) (R S α C γ : Zsqrtd g)
    (hd : 0 < d) (hB : 0 < B) (hdB : 4*(h^2*g) ∣ B^3)
    (hreg : ∀ X : Zsqrtd g, B^2 ∣ X.norm → (B : Zsqrtd g) ∣ X)
    (hr : d ∣ r-r₀)
    (hR : ∃ i j : ℤ, R=(i:Zsqrtd g)*(⟨r,h⟩:Zsqrtd g)+↑j*↑d)
    (hS : ∃ i j : ℤ, S=(i:Zsqrtd g)*(⟨r,h⟩:Zsqrtd g)+↑j*↑d)
    (he : (4:Zsqrtd g)*↑(h^2*g)*α=(γ-2*star γ)*R^3+S^3)
    (hna : α.norm=d^3 ∨ α.norm= -(d^3))
    (hnc : C.norm=d^(3*m) ∨ C.norm= -(d^(3*m)))
    (ht : ∀ i : ℕ, i ≤ 3*m → (d:Zsqrtd g)^i ∣ star C * (⟨r₀,h⟩:Zsqrtd g)^i) :
    ∃ W : Zsqrtd g, α^m=C*W ∧ (W.norm=1 ∨ W.norm= -1) := by
  obtain ⟨t, hfactor⟩ := hdB
  have hfactor' : (B : Zsqrtd g)^3 = 4*↑(h^2*g)*↑t := by
    rw [← Int.cast_pow, hfactor, Int.cast_mul, Int.cast_mul, Int.cast_ofNat]
  have hid : (B : Zsqrtd g)^3 * α =
      ((t : Zsqrtd g)*(γ-2*star γ))*R^3 + (t : Zsqrtd g)*S^3 := by
    rw [hfactor']
    linear_combination (t : Zsqrtd g) * he
  have hdiv := Grid.total ((t : Zsqrtd g)*(γ-2*star γ)) (t : Zsqrtd g)
    (Grid.linear hr hR) (Grid.linear hr hS) ht
  rw [← hid, mul_pow, ← pow_mul] at hdiv
  have hdiv' : (C.norm : Zsqrtd g) ∣ star C * ((B : Zsqrtd g)^(3*m) * α^m) := by
    rcases hnc with h | h
    · rw [h, Int.cast_pow]
      exact hdiv
    · rw [h, Int.cast_neg, neg_dvd, Int.cast_pow]
      exact hdiv
  have hc : C.norm ≠ 0 := by
    rcases hnc with h | h <;> rw [h] <;> simp [hd.ne']
  have ha : (α^m).norm = C.norm ∨ (α^m).norm = -C.norm := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    calc
      (α^m).norm^2 = (α.norm^2)^m := by
        rw [Grid.norm_pow, ← pow_mul, Nat.mul_comm m 2, pow_mul]
      _ = ((d^3)^2)^m := by rw [sq_eq_sq_iff_eq_or_eq_neg.mpr hna]
      _ = (d^(3*m))^2 := by rw [pow_mul d 3 m, ← pow_mul, Nat.mul_comm 2 m, pow_mul]
      _ = C.norm^2 := (sq_eq_sq_iff_eq_or_eq_neg.mpr hnc).symm
  obtain ⟨Y,hY⟩ := hdiv'
  apply Grid.strip hB hreg hc ha (3*m) Y
  apply Grid.cancel_int hc
  calc
    _ = C * (star C * ((B : Zsqrtd g)^(3*m) * α^m)) := by
      rw [Zsqrtd.norm_eq_mul_conj, mul_assoc]
    _ = _ := by rw [hY]; ring

end Pos

namespace Pos

theorem nonsq (g : ℤ) (hg : 0 < g) (hs : Squarefree g) (hmod : g % 4 = 2)
    (a b : ℤ) (h : a^2 = g*b^2) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · rw [hb] at h
    exact ⟨by nlinarith, hb⟩
  have hd : b ∣ a := (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    ⟨g, by rw [h, mul_comm]⟩
  obtain ⟨r, hr⟩ := hd
  have he : g = r*r := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hb)
    rw [← h, hr]; ring
  have hu : IsUnit r := hs r ⟨1, by rw [he, mul_one]⟩
  have hg1 : g ∣ 1 := he ▸ (hu.mul hu).dvd
  have := Int.le_of_dvd (by decide : (0:ℤ) < 1) hg1
  omega

/-- Prove divisibility by showing that the reduced denominator is a unit. -/
private theorem reduceDen {d x : ℤ} (hd : d ≠ 0)
    (h : ∀ t n m : ℤ, t ≠ 0 → d = t*n → x = t*m → IsCoprime n m → IsUnit n) :
    d ∣ x := by
  let t : ℤ := d.gcd x
  have ht := Int.gcd_pos_of_ne_zero_left x hd
  have ht' : t ≠ 0 := by unfold t; exact_mod_cast ht.ne'
  have hn : d = t * (d/t) := (Int.mul_ediv_cancel' (Int.gcd_dvd_left d x)).symm
  have hm : x = t * (x/t) := (Int.mul_ediv_cancel' (Int.gcd_dvd_right d x)).symm
  have hc : IsCoprime (d/t) (x/t) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd ht)
  have he := h t (d/t) (x/t) ht' hn hm hc
  exact hn.symm ▸ hm.symm ▸ mul_dvd_mul_left t (show d/t ∣ x/t from he.dvd)

private theorem divTrace (d x a b : ℤ) (hd : d ≠ 0)
    (h : x^3 = a*d^2*x + b*d^3) : d ∣ x := by
  apply reduceDen hd
  intro t n m ht hn hm hc
  rw [hn,hm] at h
  have hh : m^3 = n * (a*n*m + b*n^2) := by
    apply mul_left_cancel₀ (pow_ne_zero 3 ht)
    linear_combination h
  exact hc.pow_right.isUnit_of_dvd (show n ∣ m^3 from ⟨_, hh⟩)

private theorem divRadical (d x g : ℤ) (hd : d ≠ 0) (hs : Squarefree g)
    (h : d^2 ∣ g*x^2) : d ∣ x := by
  apply reduceDen hd
  intro t n m ht hn hm hc
  obtain ⟨c,hc'⟩ := h
  rw [hn,hm] at hc'
  have hh : n^2 ∣ g*m^2 := by
    refine ⟨c, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 ht)
    linear_combination hc'
  have hu : n^2 ∣ g := hc.pow.dvd_of_dvd_mul_right hh
  exact hs n (by simpa [sq] using hu)

private theorem evenBoth (g r s a : ℤ) (hg : 0 < g) (hmod : g % 4 = 2)
    (h : r^2 = g*s^2 + 4*a) : 2 ∣ r ∧ 2 ∣ s := by
  obtain ⟨k,hk⟩ : ∃ k : ℕ, g = 4*(k:ℤ)+2 := ⟨g.toNat/4, by omega⟩
  have hr : 2 ∣ r := by
    by_contra hn
    have := Int.sq_mod_four_eq_one_of_odd (Int.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hn))
    rw [h,hk,add_mul,mul_assoc] at this
    omega
  have hsq : r^2 % 4 = 0 := Int.emod_eq_zero_of_dvd (by
    simpa using pow_dvd_pow_of_dvd hr 2)
  refine ⟨hr, ?_⟩
  by_contra hn
  have := Int.sq_mod_four_eq_one_of_odd (Int.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hn))
  rw [h,hk,add_mul,mul_assoc] at hsq
  omega

private theorem scaleIntegral (g d x y a b : ℤ) (hg : 0 < g) (hs : Squarefree g)
    (hmod : g % 4 = 2) (hd : d ≠ 0)
    (hn : x^2 - g*y^2 = d^2*a) (hr : x^3+3*g*x*y^2=d^3*b) :
    d ∣ x ∧ d ∣ y := by
  obtain ⟨r,hr'⟩ := divTrace d (2*x) (3*a) (2*b) hd (by
    linear_combination 6*x*hn + 2*hr)
  obtain ⟨s,hs'⟩ := divRadical d (2*y) g hd hs (by
    refine ⟨r^2-4*a, ?_⟩
    linear_combination (2*x+d*r)*hr' - 4*hn)
  have he : r^2 = g*s^2 + 4*a := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    linear_combination 4*hn - (2*x+d*r)*hr' + g*(2*y+d*s)*hs'
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := evenBoth g r s a hg hmod he
  rw [hu] at hr'
  rw [hv] at hs'
  exact ⟨⟨u, by linarith⟩, ⟨v, by linarith⟩⟩

/-- The order ℤ[√g] contains any quotient whose cube belongs to the order,
for squarefree g congruent to two modulo four. -/
theorem clearCube (g : ℤ) (hg : 0 < g) (hs : Squarefree g) (hmod : g % 4 = 2)
    (V X Y : Zsqrtd g) (hy : Y.norm ≠ 0) (he : V * Y^3 = X^3) :
    ∃ U : Zsqrtd g, V=U^3 := by
  let d := Y.norm
  let Z := X * star Y
  have hh : Z^3 = (↑(d^3) : Zsqrtd g) * V := by
    unfold Z d
    rw [mul_pow, ← he, Int.cast_pow, Zsqrtd.norm_eq_mul_conj, mul_pow]
    ring
  have hnorm : Z.norm^3 = (d^2)^3 * V.norm := by
    have := congrArg Zsqrtd.norm hh
    rw [show Z^3 = Z*Z*Z by ring] at this
    simp only [Zsqrtd.norm_mul, Zsqrtd.norm_intCast] at this
    linear_combination this
  have hn : d^2 ∣ Z.norm :=
    (Int.pow_dvd_pow_iff (show 3 ≠ 0 by decide)).mp ⟨_, hnorm⟩
  obtain ⟨a,ha⟩ := hn
  have ha' : Z.re^2 - g*Z.im^2 = d^2*a := by
    rw [Zsqrtd.norm_def] at ha
    linear_combination ha
  have hb : Z.re^3+3*g*Z.re*Z.im^2 = d^3*V.re := by
    have hb' := congrArg Zsqrtd.re hh
    rw [show Z^3 = Z*Z*Z by ring] at hb'
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast] at hb'
    linear_combination hb'
  obtain ⟨hu,hv⟩ := scaleIntegral g d Z.re Z.im a V.re hg hs hmod hy ha' hb
  obtain ⟨U,hU⟩ := (Zsqrtd.intCast_dvd d Z).mpr ⟨hu,hv⟩
  rw [hU, mul_pow, ← Int.cast_pow] at hh
  refine ⟨U, ?_⟩
  have hd : d^3 ≠ 0 := pow_ne_zero 3 hy
  apply Zsqrtd.ext
  · have h := congrArg Zsqrtd.re hh.symm
    apply mul_left_cancel₀ hd
    simpa only [Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, mul_zero, zero_mul, add_zero] using h
  · have h := congrArg Zsqrtd.im hh.symm
    apply mul_left_cancel₀ hd
    simpa only [Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, zero_mul, add_zero] using h

end Pos

namespace Pos

/-- Write fourth powers of units in one cyclic subgroup. Squaring first
moves a unit of either norm into Pell's group, and squaring again removes
the possible sign in the fundamental-unit theorem. -/
private def pellLine {g : ℤ} (a : Pell.Solution₁ g) (m : ℤ) : Zsqrtd g :=
  ((a ^ m : Pell.Solution₁ g) : Zsqrtd g) ^ 2

private theorem pellLine_add {g : ℤ} (a : Pell.Solution₁ g) (m n : ℤ) :
    pellLine a (m+n) = pellLine a m * pellLine a n := by
  unfold pellLine
  rw [zpow_add]
  exact mul_pow _ _ _

private theorem pellLine_zero {g : ℤ} (a : Pell.Solution₁ g) : pellLine a 0 = 1 := by
  unfold pellLine
  rw [zpow_zero]
  exact one_pow _

private theorem pellLine_neg {g : ℤ} (a : Pell.Solution₁ g) (m : ℤ) :
    pellLine a (-m) = star (pellLine a m) := by
  unfold pellLine
  rw [zpow_neg, star_pow]
  rfl

private theorem pellLine_three {g : ℤ} (a : Pell.Solution₁ g) (m : ℤ) :
    pellLine a (3*m) = (pellLine a m)^3 := by
  rw [show 3*m=m+m+m by ring, pellLine_add, pellLine_add]
  ring

private theorem fourth_on_line {g : ℤ} {a : Pell.Solution₁ g} (ha : Pell.IsFundamental a)
    (X : Zsqrtd g) (hx : X.norm = 1 ∨ X.norm = -1) :
    ∃ m : ℤ, X ^ 4 = pellLine a m := by
  have hsq : (X^2).norm = 1 := by
    rw [sq, Zsqrtd.norm_mul]
    rcases hx with hx | hx <;> simp [hx]
  let b : Pell.Solution₁ g := ⟨X^2, Zsqrtd.norm_eq_one_iff_mem_unitary.mp hsq⟩
  obtain ⟨m, hm⟩ := ha.eq_zpow_or_neg_zpow b
  refine ⟨m, ?_⟩
  rw [show X^4 = (X^2)^2 by ring]
  change ((b : Zsqrtd g))^2 = _
  rcases hm with hm | hm
  · rw [hm]; rfl
  · rw [hm]
    exact neg_sq _

/-- From W⁴ = V⁴ T³ use U = VT/W. -/
private theorem fourth_to_cube {g : ℤ} (W V T : Zsqrtd g)
    (hw : W.norm = 1 ∨ W.norm = -1) (h : W ^ 4 = V ^ 4 * T ^ 3) :
    ∃ U : Zsqrtd g, W = V * U ^ 3 := by
  have hu : IsUnit W := Zsqrtd.norm_eq_one_iff.mp (by rcases hw with hw|hw <;> simp [hw])
  obtain ⟨I, hi⟩ := hu.exists_right_inv
  refine ⟨V*T*I, ?_⟩
  calc
    W = W*(W*I)^3 := by rw [hi, one_pow, mul_one]
    _ = W^4*I^3 := by ring
    _ = V*(V*T*I)^3 := by rw [h]; ring

theorem unitCube (g : ℤ) (hg : 0 < g) (hns : ∀ a b : ℤ, a^2 = g*b^2 → a = 0 ∧ b = 0)
    (E W : Zsqrtd g) (he : E.norm = 1 ∨ E.norm = -1) (hw : W.norm = 1 ∨ W.norm = -1)
    (hnc : ∀ X : Zsqrtd g, X^3 ≠ E) :
    ∃ V U : Zsqrtd g, (V = 1 ∨ V = E ∨ V = star E) ∧ W = V*U^3 := by
  have hg' : ¬IsSquare g := by
    rintro ⟨t, ht⟩
    exact one_ne_zero (hns t 1 (by rw [ht]; ring)).2
  obtain ⟨a, ha⟩ := Pell.IsFundamental.exists_of_not_isSquare hg hg'
  obtain ⟨n, hn⟩ := fourth_on_line ha E he
  obtain ⟨m, hm⟩ := fourth_on_line ha W hw
  have h0 : (1 : Zsqrtd g)^4 = pellLine a 0 := by rw [one_pow, pellLine_zero]
  have hstep (V : Zsqrtd g) (j k : ℤ) (hV : V^4 = pellLine a j) (hk : m = j + 3*k) :
      ∃ U : Zsqrtd g, W = V * U^3 := by
    apply fourth_to_cube W V (pellLine a k) hw
    rw [hm, hk, pellLine_add, pellLine_three, hV]
  have hn3 : n%3 ≠ 0 := by
    intro hz
    obtain ⟨X, hX⟩ := fourth_to_cube E 1 (pellLine a (n/3)) he (by
      rw [hn, one_pow, one_mul, ← pellLine_three, show 3*(n/3) = n by omega])
    exact hnc X (by simpa using hX.symm)
  have hcases : m%3=0 ∨ (m-n)%3=0 ∨ (m+n)%3=0 := by
    rcases (show m%3=0 ∨ m%3=1 ∨ m%3=2 by omega) with hm'|hm'|hm'
    · exact Or.inl hm'
    all_goals rcases (show n%3=1 ∨ n%3=2 by omega) with hn'|hn' <;> omega
  rcases hcases with hz | hz | hz
  · obtain ⟨U, hU⟩ := hstep 1 0 (m/3) h0 (by omega)
    exact ⟨1,U,Or.inl rfl,hU⟩
  · obtain ⟨U, hU⟩ := hstep E n ((m-n)/3) hn (by omega)
    exact ⟨E,U,Or.inr (Or.inl rfl),hU⟩
  · have hs : (star E)^4 = pellLine a (-n) := by rw [← star_pow, hn, pellLine_neg]
    obtain ⟨U, hU⟩ := hstep (star E) (-n) ((m+n)/3) hs (by omega)
    exact ⟨star E,U,Or.inr (Or.inr rfl),hU⟩

/-- Small integer certificate used to rule out cubes by evaluating at
a square root of g modulo a prime congruent to one modulo three. -/
abbrev NonCubeCert (g : ℤ) (E : Zsqrtd g) (q : ℕ) (s : ℤ) : Prop :=
  q.Prime ∧ (q-1)%3 = 0 ∧ (s*s) % (q : ℤ) = g % (q : ℤ) ∧
  let t := (E.re + E.im*s)^((q-1)/3) % (q : ℤ)
  t ≠ 0 ∧ t ≠ 1

theorem nonCubeOfCert (g : ℤ) (E : Zsqrtd g) (q : ℕ) (s : ℤ)
    (cert : NonCubeCert g E q s) : ∀ X : Zsqrtd g, X^3 ≠ E := by
  obtain ⟨hq, hq3, hs, hzero, hone⟩ := cert
  have : Fact q.Prime := ⟨hq⟩
  have hr : (s : ZMod q) * s = (g : ZMod q) := by
    rw [← Int.cast_mul]
    exact (ZMod.intCast_eq_intCast_iff' _ _ _).mpr hs
  let f : Zsqrtd g →+* ZMod q := Zsqrtd.lift ⟨_, hr⟩
  let T := (E.re + E.im*s)^((q-1)/3)
  have ht : (T : ZMod q) = f E ^ ((q-1)/3) := by
    unfold T f
    rw [Zsqrtd.lift_apply_apply]
    push_cast
    rfl
  intro X hx
  have he : (T : ZMod q) = f X ^ (q-1) := by
    rw [ht, ← hx, map_pow, ← pow_mul, mul_comm 3, Nat.div_mul_cancel
      (Nat.dvd_of_mod_eq_zero hq3)]
  by_cases hn : f X = 0
  · have hq1 := hq.one_lt
    rw [hn, zero_pow (by omega : q-1 ≠ 0)] at he
    have := (ZMod.intCast_eq_intCast_iff' T 0 q).mp (by simpa using he)
    exact hzero (by simpa using this)
  · rw [ZMod.pow_card_sub_one_eq_one hn] at he
    have := (ZMod.intCast_eq_intCast_iff' T 1 q).mp (by simpa using he)
    have hq1 : (1 : ℤ) < q := by exact_mod_cast hq.one_lt
    rw [Int.emod_eq_of_lt zero_le_one hq1] at this
    exact hone this

end Pos

namespace Pos

def GridCert (g h H : ℤ) (t : Zsqrtd g) : Prop :=
  ∀ d r : ℤ, 0 < d → d ≤ H → d ∣ r^2-h^2*g →
    ∃ (r₀ : ℤ) (m : ℕ) (T U C : Zsqrtd g),
      d ∣ r-r₀ ∧ (m=1 ∨ m=2 ∨ m=4 ∨ m=8) ∧ (T=1 ∨ m=1 ∧ (T=t ∨ T=star t)) ∧
      C*T = U^3 ∧ (C.norm=d^(3*m) ∨ C.norm= -(d^(3*m))) ∧
      (∀ i : ℕ, i ≤ 3*m → (d:Zsqrtd g)^i ∣ star C * (⟨r₀,h⟩:Zsqrtd g)^i)

namespace GridCheck

private structure Row where
  d : ℤ
  r : ℤ
  m : ℕ
  twist : ℤ
  u : ℤ
  v : ℤ

private def flip (z : Row) : Row := ⟨z.d, -z.r, z.m, -z.twist, z.u, -z.v⟩

private def select {g : ℤ} (t : Zsqrtd g) (j : ℤ) : Zsqrtd g :=
  if j = 0 then 1 else if j = 1 then t else star t

-- The quotient is only a guess. Check its defining identity before using it.
private def quotient {g : ℤ} (T U : Zsqrtd g) : Zsqrtd g :=
  let V := U^3 * star T
  ⟨V.re / T.norm, V.im / T.norm⟩

private def test {g : ℤ} (h d r : ℤ) (m : ℕ) (t T U C : Zsqrtd g) : Bool :=
  decide ((m=1 ∨ m=2 ∨ m=4 ∨ m=8) ∧ (T=1 ∨ m=1 ∧ (T=t ∨ T=star t)) ∧
    C*T = U^3 ∧ (C.norm=d^(3*m) ∨ C.norm= -(d^(3*m)))) &&
    (List.range (3*m+1)).all fun i =>
      let V := star C * (⟨r,h⟩ : Zsqrtd g)^i
      decide (d^i ∣ V.re ∧ d^i ∣ V.im)

private def fits {g : ℤ} (h d r : ℤ) (t : Zsqrtd g) (z : Row) : Bool :=
  decide (z.d = d ∧ d ∣ r-z.r) &&
    let T := select t z.twist
    let U : Zsqrtd g := ⟨z.u,z.v⟩
    test h d z.r z.m t T U (quotient T U)

private def check (g h H : ℤ) (t : Zsqrtd g) (rows : List Row) : Bool :=
  let cand := rows ++ rows.map flip
  (List.range (H.toNat+1)).all fun d =>
    (List.range d).all fun r =>
      if (d:ℤ) ∣ (r:ℤ)^2-h^2*g then cand.any (fits h d r t) else true

private theorem coords {g d : ℤ} {X : Zsqrtd g} (h : d ∣ X.re ∧ d ∣ X.im) :
    (d:Zsqrtd g) ∣ X := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h
  refine ⟨⟨u,v⟩, ?_⟩
  apply Zsqrtd.ext <;> simp [hu, hv]

private theorem certify (g h H : ℤ) (t : Zsqrtd g) (rows : List Row)
    (hc : check g h H t rows = true) : GridCert g h H t := by
  intro d r hd hH hr
  have hdN : (↑d.toNat : ℤ) = d := Int.toNat_of_nonneg hd.le
  have h0 := Int.emod_nonneg r hd.ne'
  have h1 := Int.emod_lt_of_pos r hd
  have hrN : (↑(r%d).toNat : ℤ) = r%d := Int.toNat_of_nonneg h0
  have hh := List.all_eq_true.mp hc d.toNat (List.mem_range.mpr (by omega))
  have hx := List.all_eq_true.mp hh (r%d).toNat (List.mem_range.mpr (by omega))
  have hrr := Int.mod_modEq r d
  have hr' : d ∣ (r%d)^2-h^2*g := Int.modEq_zero_iff_dvd.mp
    (((hrr.pow 2).sub (Int.ModEq.refl _)).trans (Int.modEq_zero_iff_dvd.mpr hr))
  rw [hdN, hrN, if_pos hr'] at hx
  obtain ⟨z, _, hfit⟩ := List.any_eq_true.mp hx
  simp only [fits, test, Bool.and_eq_true, decide_eq_true_eq] at hfit
  obtain ⟨⟨_,hrz⟩,⟨hm,hT,hcube,hnorm⟩,hdiv⟩ := hfit
  let T := select t z.twist
  let U : Zsqrtd g := ⟨z.u,z.v⟩
  refine ⟨z.r, z.m, T, U, quotient T U, ?_, hm, hT, hcube, hnorm, ?_⟩
  · rw [show r-z.r = (r - r%d)+(r%d-z.r) by ring]
    exact dvd_add hrr.dvd hrz
  · intro i hi
    rw [← Int.cast_pow]
    exact coords (of_decide_eq_true (List.all_eq_true.mp hdiv i (List.mem_range.mpr (by omega))))

end GridCheck

theorem cert10 : GridCert 10 1 4 1 :=
  GridCheck.certify 10 1 4 1 [
    ⟨1,0,1,0,19,6⟩, ⟨2,0,2,0,38,12⟩, ⟨3,1,2,0,7,-2⟩] (by decide +kernel)

theorem cert42 : GridCert 42 1 7 1 :=
  GridCheck.certify 42 1 7 1 [
    ⟨1,0,1,0,13,2⟩, ⟨2,0,2,0,26,4⟩, ⟨3,0,2,0,39,6⟩,
    ⟨6,0,1,0,6,1⟩, ⟨7,0,1,0,7,1⟩] (by decide +kernel)

theorem cert50 : GridCert 2 5 8 1 :=
  GridCheck.certify 2 5 8 1 [
    ⟨1,0,1,0,3,2⟩, ⟨2,0,1,0,2,1⟩, ⟨5,0,2,0,15,10⟩,
    ⟨7,1,1,0,-3,-1⟩] (by decide +kernel)

theorem cert78 : GridCert 78 1 9 1 :=
  GridCheck.certify 78 1 9 1 [
    ⟨1,0,1,0,53,6⟩, ⟨2,0,2,0,106,12⟩, ⟨3,0,1,0,9,1⟩,
    ⟨6,0,2,0,318,36⟩, ⟨7,1,2,0,19,-2⟩] (by decide +kernel)

theorem cert82 : GridCert 82 1 10 1 :=
  GridCheck.certify 82 1 10 1 [
    ⟨1,0,1,0,163,18⟩, ⟨2,0,2,0,326,36⟩, ⟨3,1,4,0,73,-8⟩,
    ⟨6,2,4,0,292,32⟩, ⟨9,1,2,0,73,-8⟩] (by decide +kernel)

theorem cert102 : GridCert 102 1 11 1 :=
  GridCheck.certify 102 1 11 1 [
    ⟨1,0,1,0,101,10⟩, ⟨2,0,1,0,10,1⟩, ⟨3,0,2,0,303,30⟩,
    ⟨6,0,2,0,606,60⟩, ⟨7,2,2,0,41,-4⟩, ⟨11,5,2,0,23,-2⟩] (by decide +kernel)

theorem cert110 : GridCert 110 1 11 1 :=
  GridCheck.certify 110 1 11 1 [
    ⟨1,0,1,0,21,2⟩, ⟨2,0,2,0,42,4⟩, ⟨5,0,2,0,105,10⟩,
    ⟨10,0,1,0,10,1⟩, ⟨11,0,1,0,11,1⟩] (by decide +kernel)

theorem cert122 : GridCert 122 1 12 1 :=
  GridCheck.certify 122 1 12 1 [
    ⟨1,0,1,0,243,22⟩, ⟨2,0,2,0,486,44⟩, ⟨11,1,2,0,111,-10⟩] (by decide +kernel)

theorem cert130 : GridCert 130 1 12 1 :=
  GridCheck.certify 130 1 12 1 [
    ⟨1,0,1,0,6499,570⟩, ⟨2,0,2,0,12998,1140⟩, ⟨3,1,2,0,23,2⟩,
    ⟨5,0,2,0,32495,2850⟩, ⟨6,2,2,0,46,-4⟩, ⟨7,2,2,0,137,-12⟩,
    ⟨9,2,1,0,23,-2⟩, ⟨10,0,2,0,64990,5700⟩, ⟨11,3,2,0,479,-42⟩] (by decide +kernel)

theorem cert134 : GridCert 134 1 12 1 :=
  GridCheck.certify 134 1 12 1 [
    ⟨1,0,1,0,145925,12606⟩, ⟨2,0,1,0,382,33⟩, ⟨5,2,1,0,81,-7⟩,
    ⟨7,1,1,0,23,2⟩, ⟨10,2,1,0,12,1⟩] (by decide +kernel)

theorem cert182 : GridCert 182 1 14 1 :=
  GridCheck.certify 182 1 14 1 [
    ⟨1,0,1,0,27,2⟩, ⟨2,0,2,0,54,4⟩, ⟨7,0,2,0,189,14⟩,
    ⟨13,0,1,0,13,1⟩, ⟨14,0,1,0,14,1⟩] (by decide +kernel)

theorem cert202 : GridCert 202 1 15 1 :=
  GridCheck.certify 202 1 15 1 [
    ⟨1,0,1,0,19731763,1388322⟩, ⟨2,0,2,0,39463526,2776644⟩, ⟨3,1,2,0,199,-14⟩,
    ⟨6,2,1,0,668,-47⟩, ⟨9,2,1,0,199,14⟩, ⟨11,2,2,0,16373,1152⟩] (by decide +kernel)

theorem cert206 : GridCert 206 1 15 1 :=
  GridCheck.certify 206 1 15 1 [
    ⟨1,0,1,0,59535,4148⟩, ⟨2,0,1,0,244,17⟩, ⟨5,1,1,0,43,3⟩,
    ⟨10,4,1,0,14,1⟩] (by decide +kernel)

theorem cert226 : GridCert 226 1 16 1 :=
  GridCheck.certify 226 1 16 1 [
    ⟨1,0,1,0,451,30⟩, ⟨2,0,2,0,902,60⟩, ⟨3,1,8,0,145,-8⟩,
    ⟨5,1,8,0,65939,-4386⟩, ⟨6,2,8,0,2320,128⟩, ⟨7,3,4,0,1985,132⟩,
    ⟨9,1,4,0,145,-8⟩, ⟨10,4,8,0,1055024,70176⟩, ⟨14,4,4,0,7940,-528⟩,
    ⟨15,1,2,0,211,-14⟩, ⟨15,4,4,0,451,-26⟩] (by decide +kernel)

theorem cert230 : GridCert 230 1 16 1 :=
  GridCheck.certify 230 1 16 1 [
    ⟨1,0,1,0,91,6⟩, ⟨2,0,2,0,182,12⟩, ⟨5,0,1,0,15,1⟩,
    ⟨10,0,2,0,910,60⟩, ⟨13,3,2,0,33,-2⟩] (by decide +kernel)

theorem cert238 : GridCert 238 1 16 1 :=
  GridCheck.certify 238 1 16 1 [
    ⟨1,0,1,0,11663,756⟩, ⟨2,0,1,0,108,7⟩, ⟨3,1,2,0,31,-2⟩,
    ⟨6,2,2,0,3394,-220⟩, ⟨7,0,2,0,81641,5292⟩, ⟨9,2,1,0,31,2⟩,
    ⟨13,2,1,0,15,1⟩, ⟨14,0,2,0,163282,10584⟩] (by decide +kernel)

theorem cert246 : GridCert 246 1 16 1 :=
  GridCheck.certify 246 1 16 1 [
    ⟨1,0,1,0,88805,5662⟩, ⟨2,0,1,0,298,19⟩, ⟨3,0,2,0,266415,16986⟩,
    ⟨5,1,1,0,47,-3⟩, ⟨6,0,2,0,532830,33972⟩, ⟨7,1,2,0,13865,-884⟩,
    ⟨10,4,1,0,16,-1⟩, ⟨11,2,2,0,2039,-130⟩, ⟨13,5,2,0,79363,-5060⟩,
    ⟨14,6,2,0,27730,1768⟩, ⟨15,6,2,0,13269,-846⟩] (by decide +kernel)

theorem cert254 : GridCert 254 1 16 ⟨-111,7⟩ :=
  GridCheck.certify 254 1 16 ⟨-111,7⟩ [
    ⟨1,0,1,0,255,16⟩, ⟨2,0,1,0,16,1⟩, ⟨5,2,1,-1,1275,80⟩,
    ⟨7,3,1,1,-17,-1⟩, ⟨10,2,1,-1,80,5⟩, ⟨11,1,1,1,31,-2⟩,
    ⟨14,4,1,-1,-18,-1⟩] (by decide +kernel)

theorem cert258 : GridCert 258 1 17 1 :=
  GridCheck.certify 258 1 17 1 [
    ⟨1,0,1,0,257,16⟩, ⟨2,0,1,0,16,1⟩, ⟨3,0,2,0,771,48⟩,
    ⟨6,0,2,0,1542,96⟩, ⟨11,4,2,0,97,-6⟩] (by decide +kernel)

theorem cert290 : GridCert 290 1 18 1 :=
  GridCheck.certify 290 1 18 1 [
    ⟨1,0,1,0,579,34⟩, ⟨2,0,2,0,1158,68⟩, ⟨5,0,2,0,2895,170⟩,
    ⟨10,0,2,0,5790,340⟩, ⟨11,2,2,0,69,-4⟩, ⟨13,2,2,0,103,6⟩,
    ⟨17,1,2,0,273,-16⟩] (by decide +kernel)

theorem cert310 : GridCert 310 1 18 1 :=
  GridCheck.certify 310 1 18 1 [
    ⟨1,0,1,0,848719,48204⟩, ⟨2,0,2,0,1697438,96408⟩, ⟨3,1,2,0,493,28⟩,
    ⟨5,0,2,0,4243595,241020⟩, ⟨6,2,1,0,88,5⟩, ⟨7,3,2,0,65603,3726⟩,
    ⟨9,2,1,0,493,-28⟩, ⟨10,0,1,0,2060,117⟩, ⟨14,4,1,0,18,1⟩,
    ⟨15,5,1,0,35,-2⟩, ⟨17,2,2,0,1153493,65514⟩, ⟨18,2,2,0,972178,-55216⟩] (by decide +kernel)

theorem cert322 : GridCert 322 1 18 1 :=
  GridCheck.certify 322 1 18 1 [
    ⟨1,0,1,0,323,18⟩, ⟨2,0,1,0,18,1⟩, ⟨3,1,4,0,37,-2⟩,
    ⟨6,2,4,0,148,8⟩, ⟨7,0,2,0,2261,126⟩, ⟨9,4,2,0,37,-2⟩,
    ⟨11,5,4,0,-247,-12⟩, ⟨13,6,4,0,1303,72⟩, ⟨14,0,2,0,4522,252⟩,
    ⟨17,4,2,0,109,6⟩, ⟨18,4,2,0,74,-4⟩] (by decide +kernel)

theorem cert326 : GridCert 326 1 19 ⟨-53,3⟩ :=
  GridCheck.certify 326 1 19 ⟨-53,3⟩ [
    ⟨1,0,1,0,325,18⟩, ⟨2,0,1,0,18,1⟩, ⟨5,1,1,1,1625,90⟩,
    ⟨7,2,1,-1,19,-1⟩, ⟨10,4,1,-1,90,5⟩, ⟨13,1,1,1,37,-2⟩,
    ⟨14,2,1,-1,-16,-1⟩] (by decide +kernel)

theorem cert330 : GridCert 330 1 19 1 :=
  GridCheck.certify 330 1 19 1 [
    ⟨1,0,1,0,109,6⟩, ⟨2,0,2,0,218,12⟩, ⟨3,0,2,0,327,18⟩,
    ⟨5,0,2,0,545,30⟩, ⟨6,0,1,0,18,1⟩, ⟨7,1,2,0,37,2⟩,
    ⟨10,0,2,0,1090,60⟩, ⟨11,0,2,0,1199,66⟩, ⟨14,6,2,0,74,-4⟩,
    ⟨15,0,2,0,1635,90⟩, ⟨19,8,2,0,41,-2⟩] (by decide +kernel)

theorem cert354 : GridCert 354 1 19 1 :=
  GridCheck.certify 354 1 19 1 [
    ⟨1,0,1,0,258065,13716⟩, ⟨2,0,1,0,508,27⟩, ⟨3,0,2,0,774195,41148⟩,
    ⟨5,2,2,0,113,-6⟩, ⟨6,0,2,0,1548390,82296⟩, ⟨7,2,1,0,19,-1⟩,
    ⟨10,2,2,0,226,-12⟩, ⟨13,4,2,0,3763,-200⟩, ⟨14,2,1,0,94,5⟩,
    ⟨15,3,1,0,207,-11⟩] (by decide +kernel)

theorem cert358 : GridCert 358 1 19 1 :=
  GridCheck.certify 358 1 19 1 [
    ⟨1,0,1,0,176579805797,9332532726⟩, ⟨2,0,1,0,420214,22209⟩, ⟨3,1,1,0,19,1⟩,
    ⟨6,2,1,0,33244,1757⟩, ⟨7,1,1,0,5979,316⟩, ⟨9,4,1,0,719,38⟩,
    ⟨14,6,1,0,246,13⟩, ⟨17,1,1,0,193485,-10226⟩, ⟨18,4,1,0,2630,-139⟩,
    ⟨19,4,1,0,500898437,-26473305⟩] (by decide +kernel)

theorem cert374 : GridCert 374 1 20 1 :=
  GridCheck.certify 374 1 20 1 [
    ⟨1,0,1,0,3365,174⟩, ⟨2,0,1,0,58,3⟩, ⟨5,2,2,0,1083,-56⟩,
    ⟨10,2,2,0,2166,-112⟩, ⟨11,0,2,0,37015,1914⟩, ⟨13,6,1,0,19,1⟩,
    ⟨17,0,2,0,57205,2958⟩] (by decide +kernel)

theorem cert378 : GridCert 42 3 20 1 :=
  GridCheck.certify 42 3 20 1 [
    ⟨1,0,1,0,13,2⟩, ⟨2,0,2,0,26,4⟩, ⟨3,0,2,0,39,6⟩,
    ⟨6,0,1,0,6,1⟩, ⟨7,0,1,0,7,1⟩, ⟨9,0,1,0,39,6⟩,
    ⟨9,3,1,0,39,6⟩, ⟨11,2,2,0,17,-2⟩, ⟨13,1,2,0,29,-4⟩,
    ⟨14,0,2,0,182,28⟩, ⟨17,2,1,0,-5,1⟩, ⟨18,0,2,0,234,36⟩,
    ⟨18,6,2,0,234,36⟩, ⟨19,6,2,0,23,2⟩] (by decide +kernel)

end Pos

namespace Pos

def Patterns (g h y : ℤ) (E t : Zsqrtd g) : Prop :=
  ∃ T V U : Zsqrtd g,
    (T=1 ∨ T=t ∨ T=star t) ∧ (V=1 ∨ V=E ∨ V=star E) ∧
    (((if T=1 then 1 else 125) : ℤ) : Zsqrtd g) * (⟨y,h⟩:Zsqrtd g) = T*V*U^3

def Thue (a b c d : ℤ) : Prop :=
  ∀ R S : ℤ, a*R^3+b*R^2*S+c*R*S^2+d*S^3=1 → a=1 ∧ R=1 ∧ S=0

namespace Forms
variable {g h q : ℤ} {C E t : Zsqrtd g}

/-- Coefficient of √g in C times a cube. -/
private def G (C : Zsqrtd g) (r s : ℤ) :=
  C.im*r^3 + 3*C.re*r^2*s + 3*g*C.im*r*s^2 + g*C.re*s^3

private def blocked (h q : ℤ) (C : Zsqrtd g) : Prop :=
  ∀ r s : ℤ, G C r s = q*h → 0 < C.norm*(r^2-g*s^2) → False

private theorem plain (hg : 0 < g) (hh : 0 < h) (hle : h ≤ 4*g) :
    blocked h 1 (1 : Zsqrtd g) := by
  intro r s he hn
  simp [G] at he
  simp at hn
  have hs : 0 < s := by
    by_contra! hns
    have := mul_nonpos_of_nonpos_of_nonneg hns
      (show 0 ≤ 3*r^2 + g*s^2 by positivity)
    linarith
  have hs' : 1 ≤ s := hs
  have hg' := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hs') hg.le
  have hlow := mul_le_mul_of_nonneg_right hs'
    (show 0 ≤ 3*r^2 + g*s^2 by positivity)
  linarith

private theorem conjugate (hc : blocked h q C) : blocked h q (star C) := by
  intro r s he hn
  apply hc (-r) s
  · rw [← he]
    simp [G]
    ring
  · simpa [Zsqrtd.norm] using hn

private theorem impossible {y z : ℤ} (hz : 0 < z) (hy : y^2 = z^3 + h^2*g)
    (hq : 0 < q) (hc : blocked h q C) (U : Zsqrtd g)
    (he : (q : Zsqrtd g) * (⟨y,h⟩ : Zsqrtd g) = C*U^3) : False := by
  apply hc U.re U.im
  · have him := congrArg Zsqrtd.im he
    rw [pow_succ, pow_two] at him
    simp [Zsqrtd.im_mul, Zsqrtd.re_mul] at him
    unfold G
    linear_combination -him
  · have hnorm : (⟨y,h⟩ : Zsqrtd g).norm = z^3 := by
      simp only [Zsqrtd.norm]
      linear_combination hy
    have hn := congrArg Zsqrtd.norm he
    have hu : (U^3).norm = U.norm^3 :=
      map_pow (Zsqrtd.normMonoidHom : Zsqrtd g →* ℤ) U 3
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, Zsqrtd.norm_intCast, hnorm, hu] at hn
    have hp : 0 < C.norm * U.norm * U.norm^2 := by
      rw [mul_assoc, ← pow_succ', ← hn]
      positivity
    have hh := pos_of_mul_pos_left hp (sq_nonneg U.norm)
    simpa [Zsqrtd.norm, pow_two, mul_assoc] using hh

private theorem finish {y z : ℤ} (hg : 0 < g) (hh : 0 < h) (hle : h ≤ 4*g)
    (hz : 0 < z) (hy : y^2 = z^3 + h^2*g) (hp : Patterns g h y E t)
    (hE : blocked h 1 E)
    (ht : t ≠ 1 → blocked h 125 t ∧ blocked h 125 (t*E) ∧
      blocked h 125 (t*star E)) : False := by
  obtain ⟨T,V,U,hT,hV,he⟩ := hp
  by_cases h : T = 1
  · subst T
    rw [if_pos rfl, one_mul] at he
    apply impossible hz hy (by decide : (0:ℤ) < 1) _ U he
    rcases hV with rfl | rfl | rfl
    · exact plain hg hh hle
    · exact hE
    · exact conjugate hE
  · rw [if_neg h] at he
    apply impossible hz hy (by decide : (0:ℤ) < 125) _ U he
    rcases hT with h' | rfl | rfl
    · exact False.elim (h h')
    · obtain ⟨h0,h1,h2⟩ := ht h
      rcases hV with rfl | rfl | rfl
      · rwa [mul_one]
      · exact h1
      · exact h2
    · obtain ⟨h0,h1,h2⟩ := ht (fun h' => h (by rw [h', star_one]))
      rcases hV with rfl | rfl | rfl
      · rw [mul_one]
        exact conjugate h0
      · simpa [mul_comm] using conjugate h2
      · simpa [mul_comm] using conjugate h1

private theorem Gcongr {w : ℕ} {a b c d : ℤ} (C : Zsqrtd g)
    (ha : a ≡ c [ZMOD w]) (hb : b ≡ d [ZMOD w]) :
    G C a b ≡ G C c d [ZMOD w] := by
  unfold G
  gcongr

private theorem reprMod (w : ℕ) (hw : 0 < w) (a : ℤ) :
    ∃ i : Fin w, (i.val : ℤ) ≡ a [ZMOD w] := by
  have hp : (0 : ℤ) < w := by omega
  have h := Int.emod_nonneg a hp.ne'
  refine ⟨⟨(a%w).toNat,(Int.toNat_lt h).mpr (Int.emod_lt_of_pos _ hp)⟩, ?_⟩
  dsimp
  rw [Int.toNat_of_nonneg h]
  exact Int.mod_modEq _ _

private theorem modular (w : ℕ) (hw : 0 < w)
    (test : ∀ i j : Fin w, G C i.val j.val % w ≠ (q*h)%w) : blocked h q C := by
  intro r s he _
  obtain ⟨i,hi⟩ := reprMod w hw r
  obtain ⟨j,hj⟩ := reprMod w hw s
  exact test i j ((Gcongr C hi hj).eq.trans (by rw [he]))

private def crossTerm (C : Zsqrtd g) (r s u v : ℤ) :=
  3*(C.im*r^2*u+C.re*(r^2*v+2*r*s*u)+g*C.im*(s^2*u+2*r*s*v)+g*C.re*s^2*v)

private theorem substG (C : Zsqrtd g) (r s u v R S : ℤ) :
    G C (r*R+u*S) (s*R+v*S) =
    G C r s * R^3 + crossTerm C r s u v * R^2*S +
    crossTerm C u v r s * R*S^2 + G C u v * S^3 := by
  unfold G crossTerm
  ring

/-- An index-w lattice, followed by a unimodular substitution, sends the
remaining cubic to the displayed Thue form. -/
private theorem transfer {a b c d : ℤ} (w : ℕ) (j l m n o : ℤ)
    (ht : Thue a b c d)
    (test : let x := (w:ℤ)*l+j*m
            let y := (w:ℤ)*n+j*o
            0 < w ∧ 0 < q ∧ l*o-m*n = 1 ∧
            (∀ i k : Fin w, G C i.val k.val % w = q%w →
              ((i.val : ℤ)-j*k.val)%w = 0) ∧
            G C x m = q*a ∧ crossTerm C x m y o = q*b ∧
            crossTerm C y o x m = q*c ∧ G C y o = q*d ∧
            (a = 1 → C.norm*(x^2-g*m^2) ≤ 0)) :
    blocked 1 q C := by
  intro r s he hn
  rw [mul_one] at he
  obtain ⟨hw,hq,hdet,hgrid,h1,h2,h3,h4,hneg⟩ := test
  obtain ⟨i,hi⟩ := reprMod w hw r
  obtain ⟨k,hk⟩ := reprMod w hw s
  have hres := hgrid i k ((Gcongr C hi hk).eq.trans (by rw [he]))
  have hdiv : (w:ℤ) ∣ r-j*s := by
    apply Int.dvd_of_emod_eq_zero
    have hc : (i.val:ℤ)-j*k.val ≡ r-j*s [ZMOD w] := by gcongr
    exact hc.eq.symm.trans hres
  obtain ⟨u,hu⟩ := hdiv
  let R := o*u-n*s
  let S := l*s-m*u
  have hs : s = m*R+o*S := by
    unfold R S
    linear_combination -s * hdet
  have hr : r = ((w:ℤ)*l+j*m)*R+((w:ℤ)*n+j*o)*S := by
    unfold R S
    linear_combination hu - ((w:ℤ)*u+j*s) * hdet
  have hsol : a*R^3+b*R^2*S+c*R*S^2+d*S^3=1 := by
    rw [hr, hs, substG, h1, h2, h3, h4] at he
    apply mul_left_cancel₀ hq.ne'
    linear_combination he
  obtain ⟨ha,hR,hS⟩ := ht R S hsol
  rw [hr, hs, hR, hS] at hn
  exact (not_lt_of_ge (hneg ha)) (by simpa using hn)

end Forms
open Forms

theorem form10 (h0 : Thue 1 0 3 (-6))
    (y z : ℤ) (hz : 0 < z) (hy : y^2=z^3+10)
    (hp : Patterns 10 1 y ⟨3,1⟩ 1) : False := by
  refine finish (g := 10) (h := 1) (by decide) (by decide) (by decide) hz ?_ hp ?_ ?_
  · simpa only [show (1:ℤ)^2*10=10 by decide] using hy
  · exact transfer 1 0 1 0 (-3) 1 h0 (by decide +kernel)
  · exact fun h => (h rfl).elim

theorem form42
    (y z : ℤ) (hz : 0 < z) (hy : y^2=z^3+42)
    (hp : Patterns 42 1 y ⟨13,2⟩ 1) : False := by
  refine finish (g := 42) (h := 1) (by decide) (by decide) (by decide) hz ?_ hp ?_ ?_
  · simpa only [show (1:ℤ)^2*42=42 by decide] using hy
  · exact modular 9 (by decide) (by decide +kernel)
  · exact fun h => (h rfl).elim

theorem form50
    (y z : ℤ) (hz : 0 < z) (hy : y^2=z^3+50)
    (hp : Patterns 2 5 y ⟨1,1⟩ 1) : False := by
  refine finish (g := 2) (h := 5) (by decide) (by decide) (by decide) hz ?_ hp ?_ ?_
  · simpa only [show (5:ℤ)^2*2=50 by decide] using hy
  · exact modular 9 (by decide) (by decide +kernel)
  · exact fun h => (h rfl).elim

theorem form78
    (y z : ℤ) (hz : 0 < z) (hy : y^2=z^3+78)
    (hp : Patterns 78 1 y ⟨53,6⟩ 1) : False := by
  refine finish (g := 78) (h := 1) (by decide) (by decide) (by decide) hz ?_ hp ?_ ?_
  · simpa only [show (1:ℤ)^2*78=78 by decide] using hy
  · exact modular 3 (by decide) (by decide +kernel)
  · exact fun h => (h rfl).elim

theorem form82 (h0 : Thue 1 0 3 (-18))
    (y z : ℤ) (hz : 0 < z) (hy : y^2=z^3+82)
    (hp : Patterns 82 1 y ⟨9,1⟩ 1) : False := by
  refine finish (g := 82) (h := 1) (by decide) (by decide) (by decide) hz ?_ hp ?_ ?_
  · simpa only [show (1:ℤ)^2*82=82 by decide] using hy
  · exact transfer 1 0 1 0 (-9) 1 h0 (by decide +kernel)
  · exact fun h => (h rfl).elim

theorem form102 (h0 : Thue 2 0 3 (-10))
    (y z : ℤ) (hz : 0 < z) (hy : y^2=z^3+102)
    (hp : Patterns 102 1 y ⟨101,10⟩ 1) : False := by
  refine finish (g := 102) (h := 1) (by decide) (by decide) (by decide) hz ?_ hp ?_ ?_
  · simpa only [show (1:ℤ)^2*102=102 by decide] using hy
  · exact transfer 1 0 (-10) 1 (-1) 0 h0 (by decide +kernel)
  · exact fun h => (h rfl).elim

theorem form110 (h0 : Thue 2 3 0 10)
    (y z : ℤ) (hz : 0 < z) (hy : y^2=z^3+110)
    (hp : Patterns 110 1 y ⟨21,2⟩ 1) : False := by
  refine finish (g := 110) (h := 1) (by decide) (by decide) (by decide) hz ?_ hp ?_ ?_
  · simpa only [show (1:ℤ)^2*110=110 by decide] using hy
  · exact transfer 1 0 1 0 (-10) 1 h0 (by decide +kernel)
  · exact fun h => (h rfl).elim

theorem form122 (h0 : Thue 1 0 3 (-22))
    (y z : ℤ) (hz : 0 < z) (hy : y^2=z^3+122)
    (hp : Patterns 122 1 y ⟨11,1⟩ 1) : False := by
  refine finish (g := 122) (h := 1) (by decide) (by decide) (by decide) hz ?_ hp ?_ ?_
  · simpa only [show (1:ℤ)^2*122=122 by decide] using hy
  · exact transfer 1 0 1 0 (-11) 1 h0 (by decide +kernel)
  · exact fun h => (h rfl).elim

theorem form130 (h0 : Thue 3 3 (-78) 130)
    (y z : ℤ) (hz : 0 < z) (hy : y^2=z^3+130)
    (hp : Patterns 130 1 y ⟨57,5⟩ 1) : False := by
  refine finish (g := 130) (h := 1) (by decide) (by decide) (by decide) hz ?_ hp ?_ ?_
  · simpa only [show (1:ℤ)^2*130=130 by decide] using hy
  · exact transfer 1 0 21 (-2) (-52) 5 h0 (by decide +kernel)
  · exact fun h => (h rfl).elim

theorem form134 (h0 : Thue 1 0 15 (-6))
    (y z : ℤ) (hz : 0 < z) (hy : y^2=z^3+134)
    (hp : Patterns 134 1 y ⟨145925,12606⟩ 1) : False := by
  refine finish (g := 134) (h := 1) (by decide) (by decide) (by decide) hz ?_ hp ?_ ?_
  · simpa only [show (1:ℤ)^2*134=134 by decide] using hy
  · exact transfer 1 0 (-81) 7 (-139) 12 h0 (by decide +kernel)
  · exact fun h => (h rfl).elim

theorem form182
    (y z : ℤ) (hz : 0 < z) (hy : y^2=z^3+182)
    (hp : Patterns 182 1 y ⟨27,2⟩ 1) : False := by
  refine finish (g := 182) (h := 1) (by decide) (by decide) (by decide) hz ?_ hp ?_ ?_
  · simpa only [show (1:ℤ)^2*182=182 by decide] using hy
  · exact modular 9 (by decide) (by decide +kernel)
  · exact fun h => (h rfl).elim

theorem form202
    (y z : ℤ) (hz : 0 < z) (hy : y^2=z^3+202)
    (hp : Patterns 202 1 y ⟨3141,221⟩ 1) : False := by
  refine finish (g := 202) (h := 1) (by decide) (by decide) (by decide) hz ?_ hp ?_ ?_
  · simpa only [show (1:ℤ)^2*202=202 by decide] using hy
  · exact modular 9 (by decide) (by decide +kernel)
  · exact fun h => (h rfl).elim

theorem form206 (h0 : Thue 1 0 15 18)
    (y z : ℤ) (hz : 0 < z) (hy : y^2=z^3+206)
    (hp : Patterns 206 1 y ⟨59535,4148⟩ 1) : False := by
  refine finish (g := 206) (h := 1) (by decide) (by decide) (by decide) hz ?_ hp ?_ ?_
  · simpa only [show (1:ℤ)^2*206=206 by decide] using hy
  · exact transfer 1 0 (-43) 3 (-201) 14 h0 (by decide +kernel)
  · exact fun h => (h rfl).elim

theorem form226 (h0 : Thue 1 0 3 (-30))
    (y z : ℤ) (hz : 0 < z) (hy : y^2=z^3+226)
    (hp : Patterns 226 1 y ⟨15,1⟩ 1) : False := by
  refine finish (g := 226) (h := 1) (by decide) (by decide) (by decide) hz ?_ hp ?_ ?_
  · simpa only [show (1:ℤ)^2*226=226 by decide] using hy
  · exact transfer 1 0 1 0 (-15) 1 h0 (by decide +kernel)
  · exact fun h => (h rfl).elim

theorem form230
    (y z : ℤ) (hz : 0 < z) (hy : y^2=z^3+230)
    (hp : Patterns 230 1 y ⟨91,6⟩ 1) : False := by
  refine finish (g := 230) (h := 1) (by decide) (by decide) (by decide) hz ?_ hp ?_ ?_
  · simpa only [show (1:ℤ)^2*230=230 by decide] using hy
  · exact modular 9 (by decide) (by decide +kernel)
  · exact fun h => (h rfl).elim

theorem form238
    (y z : ℤ) (hz : 0 < z) (hy : y^2=z^3+238)
    (hp : Patterns 238 1 y ⟨11663,756⟩ 1) : False := by
  refine finish (g := 238) (h := 1) (by decide) (by decide) (by decide) hz ?_ hp ?_ ?_
  · simpa only [show (1:ℤ)^2*238=238 by decide] using hy
  · exact modular 9 (by decide) (by decide +kernel)
  · exact fun h => (h rfl).elim

theorem form246 (h0 : Thue 1 0 15 22)
    (y z : ℤ) (hz : 0 < z) (hy : y^2=z^3+246)
    (hp : Patterns 246 1 y ⟨88805,5662⟩ 1) : False := by
  refine finish (g := 246) (h := 1) (by decide) (by decide) (by decide) hz ?_ hp ?_ ?_
  · simpa only [show (1:ℤ)^2*246=246 by decide] using hy
  · exact transfer 1 0 (-47) 3 (-251) 16 h0 (by decide +kernel)
  · exact fun h => (h rfl).elim

theorem form254 (h0 : Thue 2 0 (-3) (-16)) (h1 : Thue 2 3 (-24) (-51)) (h3 : Thue 2 0 15 (-2))
    (y z : ℤ) (hz : 0 < z) (hy : y^2=z^3+254)
    (hp : Patterns 254 1 y ⟨255,16⟩ ⟨-111,7⟩) : False := by
  refine finish (g := 254) (h := 1) (by decide) (by decide) (by decide) hz ?_ hp ?_ ?_
  · simpa only [show (1:ℤ)^2*254=254 by decide] using hy
  · exact transfer 1 0 (-16) 1 (-1) 0 h0 (by decide +kernel)
  · intro _
    refine ⟨?_, ?_, ?_⟩
    · exact transfer 5 3 2 1 3 2 h1 (by decide +kernel)
    · exact modular 9 (by decide) (by decide +kernel)
    · exact transfer 5 3 13 5 18 7 h3 (by decide +kernel)

theorem form258
    (y z : ℤ) (hz : 0 < z) (hy : y^2=z^3+258)
    (hp : Patterns 258 1 y ⟨257,16⟩ 1) : False := by
  refine finish (g := 258) (h := 1) (by decide) (by decide) (by decide) hz ?_ hp ?_ ?_
  · simpa only [show (1:ℤ)^2*258=258 by decide] using hy
  · exact modular 9 (by decide) (by decide +kernel)
  · exact fun h => (h rfl).elim

theorem form290 (h0 : Thue 1 0 3 (-34))
    (y z : ℤ) (hz : 0 < z) (hy : y^2=z^3+290)
    (hp : Patterns 290 1 y ⟨17,1⟩ 1) : False := by
  refine finish (g := 290) (h := 1) (by decide) (by decide) (by decide) hz ?_ hp ?_ ?_
  · simpa only [show (1:ℤ)^2*290=290 by decide] using hy
  · exact transfer 1 0 1 0 (-17) 1 h0 (by decide +kernel)
  · exact fun h => (h rfl).elim

theorem form310
    (y z : ℤ) (hz : 0 < z) (hy : y^2=z^3+310)
    (hp : Patterns 310 1 y ⟨848719,48204⟩ 1) : False := by
  refine finish (g := 310) (h := 1) (by decide) (by decide) (by decide) hz ?_ hp ?_ ?_
  · simpa only [show (1:ℤ)^2*310=310 by decide] using hy
  · exact modular 9 (by decide) (by decide +kernel)
  · exact fun h => (h rfl).elim

theorem form322 (h0 : Thue 2 0 (-3) (-18))
    (y z : ℤ) (hz : 0 < z) (hy : y^2=z^3+322)
    (hp : Patterns 322 1 y ⟨323,18⟩ 1) : False := by
  refine finish (g := 322) (h := 1) (by decide) (by decide) (by decide) hz ?_ hp ?_ ?_
  · simpa only [show (1:ℤ)^2*322=322 by decide] using hy
  · exact transfer 1 0 (-18) 1 (-1) 0 h0 (by decide +kernel)
  · exact fun h => (h rfl).elim

theorem form326 (h1 : Thue 2 3 (-60) 102) (h3 : Thue 2 0 (-15) (-24))
    (y z : ℤ) (hz : 0 < z) (hy : y^2=z^3+326)
    (hp : Patterns 326 1 y ⟨325,18⟩ ⟨-53,3⟩) : False := by
  refine finish (g := 326) (h := 1) (by decide) (by decide) (by decide) hz ?_ hp ?_ ?_
  · simpa only [show (1:ℤ)^2*326=326 by decide] using hy
  · exact modular 9 (by decide) (by decide +kernel)
  · intro _
    refine ⟨?_, ?_, ?_⟩
    · exact transfer 5 1 (-2) (-1) 7 3 h1 (by decide +kernel)
    · exact modular 7 (by decide) (by decide +kernel)
    · exact transfer 5 1 17 5 10 3 h3 (by decide +kernel)

theorem form330
    (y z : ℤ) (hz : 0 < z) (hy : y^2=z^3+330)
    (hp : Patterns 330 1 y ⟨109,6⟩ 1) : False := by
  refine finish (g := 330) (h := 1) (by decide) (by decide) (by decide) hz ?_ hp ?_ ?_
  · simpa only [show (1:ℤ)^2*330=330 by decide] using hy
  · exact modular 3 (by decide) (by decide +kernel)
  · exact fun h => (h rfl).elim

theorem form354
    (y z : ℤ) (hz : 0 < z) (hy : y^2=z^3+354)
    (hp : Patterns 354 1 y ⟨258065,13716⟩ 1) : False := by
  refine finish (g := 354) (h := 1) (by decide) (by decide) (by decide) hz ?_ hp ?_ ?_
  · simpa only [show (1:ℤ)^2*354=354 by decide] using hy
  · exact modular 3 (by decide) (by decide +kernel)
  · exact fun h => (h rfl).elim

theorem form358
    (y z : ℤ) (hz : 0 < z) (hy : y^2=z^3+358)
    (hp : Patterns 358 1 y ⟨176579805797,9332532726⟩ 1) : False := by
  refine finish (g := 358) (h := 1) (by decide) (by decide) (by decide) hz ?_ hp ?_ ?_
  · simpa only [show (1:ℤ)^2*358=358 by decide] using hy
  · exact modular 9 (by decide) (by decide +kernel)
  · exact fun h => (h rfl).elim

theorem form374
    (y z : ℤ) (hz : 0 < z) (hy : y^2=z^3+374)
    (hp : Patterns 374 1 y ⟨3365,174⟩ 1) : False := by
  refine finish (g := 374) (h := 1) (by decide) (by decide) (by decide) hz ?_ hp ?_ ?_
  · simpa only [show (1:ℤ)^2*374=374 by decide] using hy
  · exact modular 9 (by decide) (by decide +kernel)
  · exact fun h => (h rfl).elim

theorem form378
    (y z : ℤ) (hz : 0 < z) (hy : y^2=z^3+378)
    (hp : Patterns 42 3 y ⟨13,2⟩ 1) : False := by
  refine finish (g := 42) (h := 3) (by decide) (by decide) (by decide) hz ?_ hp ?_ ?_
  · simpa only [show (3:ℤ)^2*42=378 by decide] using hy
  · exact modular 27 (by decide) (by decide +kernel)
  · exact fun h => (h rfl).elim

end Pos

namespace Pos
open Zsqrtd

private theorem ramDiv (g : ℤ) (hg : 0 < g) (hs : Squarefree g)
    (X : Zsqrtd g) (hn : g^2 ∣ X.norm) : (g : Zsqrtd g) ∣ X := by
  obtain ⟨k,hk⟩ := hn
  rw [norm_def] at hk
  have hr : g ∣ X.re := (hs.dvd_pow_iff_dvd (n := 2) (by decide)).mp
    ⟨g*k+X.im^2, by linear_combination hk⟩
  obtain ⟨r,h⟩ := hr
  rw [h] at hk
  refine (intCast_dvd g X).mpr ⟨⟨r,h⟩,(hs.dvd_pow_iff_dvd (n := 2) (by decide)).mp
    ⟨r^2-k, ?_⟩⟩
  apply mul_left_cancel₀ hg.ne'
  linear_combination -hk

private theorem reg (g B : ℤ) (hg : 0 < g) (hs : Squarefree g)
    (hh : B=g ∨ (B=10 ∧ g=2)) (X : Zsqrtd g) (hn : B^2 ∣ X.norm) :
    (B : Zsqrtd g) ∣ X := by
  rcases hh with rfl | ⟨rfl,rfl⟩
  · exact ramDiv B hg hs X hn
  have hr := (intCast_dvd _ _).mp (ramDiv 2 hg hs X ((by decide : (2 : ℤ)^2 ∣ 10^2).trans hn))
  have h5 : ((5 : ℕ) : ℤ) ∣ X.norm := (by decide : (5 : ℤ) ∣ 10^2).trans hn
  rw [norm_def, ← ZMod.intCast_zmod_eq_zero_iff_dvd (b := 5)] at h5
  push_cast at h5
  have hf : ∀ a b : ZMod 5, a*a-2*b*b=0 → a=0 ∧ b=0 := by decide
  have h := hf _ _ h5
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  rw [intCast_dvd]
  norm_num at h
  omega

private theorem normP {g : ℤ} (X : Zsqrtd g) (n : ℕ) : (X^n).norm = X.norm^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,norm_mul,ih,pow_succ]

end Pos

namespace Pos
open Zsqrtd
variable {g : ℤ}

private theorem fromRatio (hg : 0 < g) (hs : Squarefree g) (hmod : g%4=2)
    (γ F X Y : Zsqrtd g) (hy : Y.norm ≠ 0) (he : γ*Y^3=F*X^3)
    (w : ℤ) (hf : F.norm=w^3 ∨ F.norm= -(w^3)) :
    ∃ U : Zsqrtd g, (↑(w^3) : Zsqrtd g)*γ=F*U^3 := by
  obtain ⟨b,hb⟩ : ∃ b : ℤ, (b=1 ∨ b= -1) ∧ F.norm=(b*w)^3 := by
    rcases hf with hf|hf
    · exact ⟨1,.inl rfl,by rw [one_mul,hf]⟩
    · exact ⟨-1,.inr rfl,by rw [hf]; ring⟩
  have h : (γ*star F)*Y^3=(((b*w:ℤ):Zsqrtd g)*X)^3 := by
    rw [mul_pow,← Int.cast_pow,← hb.2, norm_eq_mul_conj]
    linear_combination star F * he
  obtain ⟨U,hu⟩ := clearCube g hg hs hmod _ _ _ hy h
  have hk : F*U^3=(((b*w)^3:ℤ):Zsqrtd g)*γ := by
    rw [← hu,← hb.2,norm_eq_mul_conj]
    ring
  rcases hb.1 with h|h <;> subst b
  · exact ⟨U,by simpa using hk.symm⟩
  · exact ⟨-U,by push_cast at hk ⊢; linear_combination hk⟩

private theorem productNorm (T V : Zsqrtd g) (w : ℤ)
    (ht : T.norm=w^3 ∨ T.norm= -(w^3)) (hv : V.norm=1 ∨ V.norm= -1) :
    (T*V).norm=w^3 ∨ (T*V).norm= -(w^3) := by
  rw [norm_mul]
  rcases ht with ht|ht <;> rcases hv with hv|hv <;> simp [ht,hv]

private theorem classCube (hg : 0 < g) (hs : Squarefree g) (hmod : g%4=2)
    (γ T V P Q : Zsqrtd g) (m : ℕ) (w : ℤ)
    (ht : T.norm=w^3 ∨ T.norm= -(w^3)) (hv : V.norm=1 ∨ V.norm= -1)
    (hm : m=1 ∨ m=2 ∨ m=4 ∨ m=8) (hw : T=1 ∨ m=1)
    (hp : P.norm ≠ 0) (hq : Q.norm ≠ 0) (hγ : γ.norm ≠ 0)
    (he : γ^m*V*P^3=T*Q^3) :
    ∃ V' U : Zsqrtd g, (V'=V ∨ V'=star V) ∧ (↑(w^3) : Zsqrtd g)*γ=T*V'*U^3 := by
  rcases hm with hm|hm|hm|hm
  all_goals subst m
  · have hh : γ*(V*P)^3=T*star V*((V*V*star V)*Q)^3 := by
      have hqv : (V*star V)^2=1 := by rw [← norm_eq_mul_conj]; rcases hv with h|h <;> simp [h]
      rw [pow_one] at he
      calc
        _ = T*Q^3*V^2 := by linear_combination V^2*he
        _ = _ := by linear_combination -T*Q^3*V^2*((V*star V)^2+1)*hqv
    obtain ⟨U,hu⟩ := fromRatio hg hs hmod _ _ _ _ (by rw [norm_mul]; exact mul_ne_zero (by omega) hp)
      hh w (productNorm T (star V) w ht (by rwa [norm_conj]))
    exact ⟨_,U,.inr rfl,hu⟩
  · have ht1 : T=1 := hw.resolve_right (by decide)
    subst T
    have hh : γ*Q^3=1*V*(γ*P)^3 := by linear_combination -γ*he
    obtain ⟨U,hu⟩ := fromRatio hg hs hmod _ _ _ _ hq hh w (productNorm _ V w ht hv)
    exact ⟨_,U,.inl rfl,hu⟩
  · have hh : γ*(V*(γ*P))^3=T*star V*((V*V*star V)*Q)^3 := by
      have hqv : (V*star V)^2=1 := by rw [← norm_eq_mul_conj]; rcases hv with h|h <;> simp [h]
      calc
        _ = T*Q^3*V^2 := by linear_combination V^2*he
        _ = _ := by linear_combination -T*Q^3*V^2*((V*star V)^2+1)*hqv
    obtain ⟨U,hu⟩ := fromRatio hg hs hmod _ _ _ _ (by rw [norm_mul,norm_mul]; exact mul_ne_zero (by omega) (mul_ne_zero hγ hp))
      hh w (productNorm T (star V) w ht (by rwa [norm_conj]))
    exact ⟨_,U,.inr rfl,hu⟩
  · have ht1 : T=1 := hw.resolve_right (by decide)
    subst T
    have hh : γ*Q^3=1*V*(γ^3*P)^3 := by linear_combination -γ*he
    obtain ⟨U,hu⟩ := fromRatio hg hs hmod _ _ _ _ hq hh w (productNorm _ V w ht hv)
    exact ⟨_,U,.inl rfl,hu⟩
end Pos

namespace Pos
open Zsqrtd

theorem patterns (g h H B y z : ℤ) (E t : Zsqrtd g)
    (hg : 0 < g) (hs : Squarefree g) (hmod : g%4=2) (hh : 0 < h) (hH : 0 < H)
    (hbound : h^2*g < H^2) (hhB : B=g ∨ (B=10 ∧ g=2)) (hB : 0 < B)
    (hdB : 4*(h^2*g) ∣ B^3) (grid : GridCert g h H t)
    (he : E.norm = 1 ∨ E.norm = -1) (ht : t=1 ∨ t.norm= -125)
    (hnc : ∀ X : Zsqrtd g, X^3 ≠ E) (hz : 0 < z) (heq : y^2 = z^3+h^2*g) :
    Patterns g h y E t := by
  have hns := nonsq g hg hs hmod
  have hns' : ∀ a b : ℤ, a^2 = (h^2*g)*b^2 → a = 0 ∧ b = 0 := by
    intro a b hab
    obtain ⟨ha,hb⟩ := hns a (h*b) (by rw [hab]; ring)
    exact ⟨ha, (mul_eq_zero.mp hb).resolve_left hh.ne'⟩
  let γ : Zsqrtd g := ⟨y,h⟩
  obtain ⟨d,r,R,S,α,hd,hdH,hr,hR,hS,hR3,hid,hnα⟩ :=
    start g h H y z hg hh hH hbound hns' hz heq
  obtain ⟨r₀,m,T,U,C,hrr,hm,hT,hCU,hnC,hdiv⟩ := grid d r hd hdH hr
  obtain ⟨W,hα,hW⟩ := gridDvd g h d r r₀ B m R S α C γ hd hB hdB
    (reg g B hg hs hhB) hrr hR hS hid hnα hnC hdiv
  obtain ⟨V,Z,hV,hZ⟩ := unitCube g hg hns E W he hW hnc
  have hVn : V.norm = 1 ∨ V.norm = -1 := by
    rcases hV with h|h|h
    · simp [h]
    · rwa [h]
    · rwa [h,norm_conj]
  have hTc : T=1 ∨ T=t ∨ T=star t := hT.imp_right And.right
  let w : ℤ := if T=1 then 1 else 5
  have hw : w^3 = if T=1 then (1:ℤ) else 125 := by unfold w; split <;> norm_num
  have hnT : T.norm=w^3 ∨ T.norm= -(w^3) := by
    rw [hw]
    split_ifs with h
    · simp [h]
    right
    rcases ht with ht|ht
    · simp [ht,h] at hTc
    rcases hTc.resolve_left h with h'|h'
    · rwa [h']
    · rwa [h',norm_conj]
  have hγ : γ.norm ≠ 0 := by
    have : γ.norm = z^3 := by
      simp only [γ,Zsqrtd.norm]
      linear_combination heq
    rw [this]
    exact pow_ne_zero _ hz.ne'
  have hQ : (R^m).norm ≠ 0 := by
    rw [normP]
    apply pow_ne_zero
    intro hr0
    have ha : α.norm ≠ 0 := by
      rcases hnα with h|h
      · rw [h]; exact pow_ne_zero _ hd.ne'
      · rw [h]; exact neg_ne_zero.mpr (pow_ne_zero _ hd.ne')
    apply mul_ne_zero ha hγ
    rw [← norm_mul, ← hR3, normP, hr0]
    norm_num
  have hratio : γ^m*V*(U*Z)^3=T*(R^m)^3 := by
    rw [mul_pow,← hCU,← pow_mul R, Nat.mul_comm m 3,pow_mul,hR3,mul_pow,hα,hZ]
    ring
  have hP : (U*Z).norm ≠ 0 := by
    have hT0 : T.norm ≠ 0 := by rw [hw] at hnT; split_ifs at hnT <;> omega
    intro h0
    apply mul_ne_zero hT0 (pow_ne_zero 3 hQ)
    rw [← normP, ← norm_mul, ← hratio, norm_mul, normP, h0]
    simp
  obtain ⟨V',X,hV',hX⟩ := classCube hg hs hmod γ T V (U*Z) (R^m) m w
    hnT hVn hm (hT.imp_right And.left) hP hQ hγ hratio
  refine ⟨T,V',X,hTc,?_,?_⟩
  · rcases hV' with h|h
    · rwa [h]
    rw [h]
    rcases hV with h|h|h <;> simp [h]
  · rwa [hw] at hX

end Pos

namespace Pos

private theorem noPoint (x : ℕ) (g h H B : ℤ) (E t : Zsqrtd g) (q : ℕ) (s : ℤ)
    (grid : GridCert g h H t)
    (form : ∀ y z : ℤ, 0 < z → y^2 = z^3 + (x:ℤ) → Patterns g h y E t → False)
    (data : (x:ℤ) = h^2*g ∧ 0 < g ∧ g.natAbs.primeFactorsList.Nodup ∧ g%4=2 ∧
      0 < h ∧ 0 < H ∧ h^2*g < H^2 ∧ (B=g ∨ (B=10 ∧ g=2)) ∧ 0 < B ∧
      4*(h^2*g) ∣ B^3 ∧ (E.norm=1 ∨ E.norm= -1) ∧ (t=1 ∨ t.norm= -125) ∧
      NonCubeCert g E q s) :
    ∀ m n : ℕ, m^2 ≠ n^3+x := by
  obtain ⟨hx,hg,hs,hmod,hh,hH,hbound,hhB,hB,hdB,he,ht,hnc⟩ := data
  have hsf : Squarefree g := Int.squarefree_natAbs.mp
    ((Nat.squarefree_iff_nodup_primeFactorsList (Int.natAbs_ne_zero.mpr hg.ne')).mpr hs)
  intro m n hm
  have hmz : (m:ℤ)^2 = (n:ℤ)^3 + (x:ℤ) := by exact_mod_cast hm
  rcases Nat.eq_zero_or_pos n with rfl | hz
  · have hy : (m:ℤ)^2 = g * h^2 := by rw [hmz, hx]; simp [mul_comm]
    exact hh.ne' (nonsq g hg hsf hmod _ _ hy).2
  have hz' : (0:ℤ) < n := by exact_mod_cast hz
  apply form m n hz' hmz
  rw [hx] at hmz
  exact patterns g _ H B m n E t hg hsf hmod hh hH hbound hhB hB hdB grid he ht
    (nonCubeOfCert g E q s hnc) hz' hmz

theorem close
    (h100 : Thue 1 0 3 (-6))
    (h820 : Thue 1 0 3 (-18))
    (h1020 : Thue 2 0 3 (-10))
    (h1100 : Thue 2 3 0 10)
    (h1220 : Thue 1 0 3 (-22))
    (h1300 : Thue 3 3 (-78) 130)
    (h1340 : Thue 1 0 15 (-6))
    (h2060 : Thue 1 0 15 18)
    (h2260 : Thue 1 0 3 (-30))
    (h2460 : Thue 1 0 15 22)
    (h2540 : Thue 2 0 (-3) (-16))
    (h2541 : Thue 2 3 (-24) (-51))
    (h2543 : Thue 2 0 15 (-2))
    (h2900 : Thue 1 0 3 (-34))
    (h3220 : Thue 2 0 (-3) (-18))
    (h3261 : Thue 2 3 (-60) 102)
    (h3263 : Thue 2 0 (-15) (-24)) :
    ∀ x ∈ ({10, 42, 50, 78, 82, 102, 110, 122, 130, 134, 182, 202, 206, 226, 230, 238, 246, 254,
      258, 290, 310, 322, 326, 330, 354, 358, 374, 378} : Finset ℕ), ∀ m n : ℕ, m ^ 2 ≠ n ^ 3 + x := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact noPoint 10 10 1 4 10 ⟨3,1⟩ 1 13 6 cert10
      (form10 h100) (by decide +kernel)
  · exact noPoint 42 42 1 7 42 ⟨13,2⟩ 1 19 2 cert42
      form42 (by decide +kernel)
  · exact noPoint 50 2 5 8 10 ⟨1,1⟩ 1 7 3 cert50
      form50 (by decide +kernel)
  · exact noPoint 78 78 1 9 78 ⟨53,6⟩ 1 7 1 cert78
      form78 (by decide +kernel)
  · exact noPoint 82 82 1 10 82 ⟨9,1⟩ 1 13 2 cert82
      (form82 h820) (by decide +kernel)
  · exact noPoint 102 102 1 11 102 ⟨101,10⟩ 1 7 2 cert102
      (form102 h1020) (by decide +kernel)
  · exact noPoint 110 110 1 11 110 ⟨21,2⟩ 1 37 6 cert110
      (form110 h1100) (by decide +kernel)
  · exact noPoint 122 122 1 12 122 ⟨11,1⟩ 1 37 14 cert122
      (form122 h1220) (by decide +kernel)
  · exact noPoint 130 130 1 12 130 ⟨57,5⟩ 1 7 2 cert130
      (form130 h1300) (by decide +kernel)
  · exact noPoint 134 134 1 12 134 ⟨145925,12606⟩ 1 7 1 cert134
      (form134 h1340) (by decide +kernel)
  · exact noPoint 182 182 1 14 182 ⟨27,2⟩ 1 19 7 cert182
      form182 (by decide +kernel)
  · exact noPoint 202 202 1 15 202 ⟨3141,221⟩ 1 31 4 cert202
      form202 (by decide +kernel)
  · exact noPoint 206 206 1 15 206 ⟨59535,4148⟩ 1 19 4 cert206
      (form206 h2060) (by decide +kernel)
  · exact noPoint 226 226 1 16 226 ⟨15,1⟩ 1 7 3 cert226
      (form226 h2260) (by decide +kernel)
  · exact noPoint 230 230 1 16 230 ⟨91,6⟩ 1 43 12 cert230
      form230 (by decide +kernel)
  · exact noPoint 238 238 1 16 238 ⟨11663,756⟩ 1 13 2 cert238
      form238 (by decide +kernel)
  · exact noPoint 246 246 1 16 246 ⟨88805,5662⟩ 1 7 1 cert246
      (form246 h2460) (by decide +kernel)
  · exact noPoint 254 254 1 16 254 ⟨255,16⟩ ⟨-111,7⟩ 7 3 cert254
      (form254 h2540 h2541 h2543) (by decide +kernel)
  · exact noPoint 258 258 1 17 258 ⟨257,16⟩ 1 37 6 cert258
      form258 (by decide +kernel)
  · exact noPoint 290 290 1 18 290 ⟨17,1⟩ 1 13 2 cert290
      (form290 h2900) (by decide +kernel)
  · exact noPoint 310 310 1 18 310 ⟨848719,48204⟩ 1 7 3 cert310
      form310 (by decide +kernel)
  · exact noPoint 322 322 1 18 322 ⟨323,18⟩ 1 13 6 cert322
      (form322 h3220) (by decide +kernel)
  · exact noPoint 326 326 1 19 326 ⟨325,18⟩ ⟨-53,3⟩ 7 2 cert326
      (form326 h3261 h3263) (by decide +kernel)
  · exact noPoint 330 330 1 19 330 ⟨109,6⟩ 1 7 1 cert330
      form330 (by decide +kernel)
  · exact noPoint 354 354 1 19 354 ⟨258065,13716⟩ 1 7 2 cert354
      form354 (by decide +kernel)
  · exact noPoint 358 358 1 19 358 ⟨176579805797,9332532726⟩ 1 7 1 cert358
      form358 (by decide +kernel)
  · exact noPoint 374 374 1 20 374 ⟨3365,174⟩ 1 13 6 cert374
      form374 (by decide +kernel)
  · exact noPoint 378 42 3 20 42 ⟨13,2⟩ 1 19 2 cert378
      form378 (by decide +kernel)

end Pos

namespace Pos
structure Tri (A B C D : ℤ) where
  x : ℤ
  y : ℤ
  z : ℤ
deriving DecidableEq

namespace Tri
variable {A B C D : ℤ}

instance : Zero (Tri A B C D) := ⟨⟨0,0,0⟩⟩
instance : One (Tri A B C D) := ⟨⟨1,0,0⟩⟩
instance : Add (Tri A B C D) := ⟨fun X Y => ⟨X.x+Y.x,X.y+Y.y,X.z+Y.z⟩⟩
instance : Neg (Tri A B C D) := ⟨fun X => ⟨-X.x,-X.y,-X.z⟩⟩
instance : Mul (Tri A B C D) := ⟨fun X Y =>
  ⟨X.x*Y.x-A*C*X.y*Y.y-A*D*(X.y*Y.z+X.z*Y.y)-B*D*X.z*Y.z,
   X.x*Y.y+X.y*Y.x-B*X.y*Y.y-D*X.z*Y.z,
   X.x*Y.z+X.z*Y.x+A*X.y*Y.y+C*X.z*Y.z⟩⟩

def th : Tri A B C D := ⟨0,1,0⟩
def et : Tri A B C D := ⟨0,0,1⟩

def adj (X : Tri A B C D) : Tri A B C D :=
  ⟨(X.x-B*X.y)*(X.x+C*X.z)+A*D*X.y*X.z, -D*X.z*X.z-X.y*(X.x+C*X.z),
    A*X.y*X.y-X.z*(X.x-B*X.y)⟩

def norm (X : Tri A B C D) : ℤ :=
  X.x*X.adj.x-A*(C*X.y+D*X.z)*X.adj.y-D*(A*X.y+B*X.z)*X.adj.z

def discr (A B C D : ℤ) := B^2*C^2-4*A*C^3-4*B^3*D-27*A^2*D^2+18*A*B*C*D


theorem ext {X Y : Tri A B C D} (hx : X.x = Y.x) (hy : X.y = Y.y) (hz : X.z = Y.z) :
    X = Y := by cases X; cases Y; simp_all

@[simp] theorem x_zero : (0 : Tri A B C D).x = 0 := rfl
@[simp] theorem x_one : (1 : Tri A B C D).x = 1 := rfl
@[simp] theorem x_add (X Y : Tri A B C D) : (X + Y).x = X.x + Y.x := rfl
@[simp] theorem x_neg (X : Tri A B C D) : (-X).x = -X.x := rfl
@[simp] theorem y_zero : (0 : Tri A B C D).y = 0 := rfl
@[simp] theorem y_one : (1 : Tri A B C D).y = 0 := rfl
@[simp] theorem y_add (X Y : Tri A B C D) : (X + Y).y = X.y + Y.y := rfl
@[simp] theorem y_neg (X : Tri A B C D) : (-X).y = -X.y := rfl
@[simp] theorem z_zero : (0 : Tri A B C D).z = 0 := rfl
@[simp] theorem z_one : (1 : Tri A B C D).z = 0 := rfl
@[simp] theorem z_add (X Y : Tri A B C D) : (X + Y).z = X.z + Y.z := rfl
@[simp] theorem z_neg (X : Tri A B C D) : (-X).z = -X.z := rfl
@[simp] theorem x_mul (X Y : Tri A B C D) : (X * Y).x =
    X.x*Y.x-A*C*X.y*Y.y-A*D*(X.y*Y.z+X.z*Y.y)-B*D*X.z*Y.z := rfl
@[simp] theorem y_mul (X Y : Tri A B C D) : (X * Y).y =
    X.x*Y.y+X.y*Y.x-B*X.y*Y.y-D*X.z*Y.z := rfl
@[simp] theorem z_mul (X Y : Tri A B C D) : (X * Y).z =
    X.x*Y.z+X.z*Y.x+A*X.y*Y.y+C*X.z*Y.z := rfl

set_option maxHeartbeats 800000 in
instance : CommRing (Tri A B C D) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast n := ⟨n,0,0⟩
  intCast n := ⟨n,0,0⟩
  natCast_zero := by apply ext <;> norm_num
  natCast_succ n := by apply ext <;> simp
  intCast_ofNat n := by rfl
  intCast_negSucc n := by
    change (⟨Int.negSucc n,0,0⟩ : Tri A B C D) = -⟨((n+1:ℕ):ℤ),0,0⟩
    apply ext <;> simp [Int.negSucc_eq]
  zero_add X := by apply ext <;> simp
  add_zero X := by apply ext <;> simp
  neg_add_cancel X := by apply ext <;> simp
  add_comm X Y := by apply ext <;> simp [add_comm]
  add_assoc X Y Z := by apply ext <;> simp [add_assoc]
  mul_one X := by apply ext <;> simp
  one_mul X := by apply ext <;> simp
  mul_zero X := by apply ext <;> simp
  zero_mul X := by apply ext <;> simp
  mul_comm X Y := by apply ext <;> simp <;> ring
  mul_assoc X Y Z := by apply ext <;> simp <;> ring
  left_distrib X Y Z := by apply ext <;> simp <;> ring
  right_distrib X Y Z := by apply ext <;> simp <;> ring

theorem intCast_def (n : ℤ) : (n : Tri A B C D) = ⟨n,0,0⟩ := rfl
theorem natCast_def (n : ℕ) : (n : Tri A B C D) = ⟨n,0,0⟩ := rfl

@[simp] theorem x_intCast (n : ℤ) : (n : Tri A B C D).x = n := rfl
@[simp] theorem x_natCast (n : ℕ) : (n : Tri A B C D).x = n := rfl
@[simp] theorem x_sub (X Y : Tri A B C D) : (X - Y).x = X.x - Y.x := rfl
@[simp] theorem y_intCast (n : ℤ) : (n : Tri A B C D).y = 0 := rfl
@[simp] theorem y_natCast (n : ℕ) : (n : Tri A B C D).y = 0 := rfl
@[simp] theorem y_sub (X Y : Tri A B C D) : (X - Y).y = X.y - Y.y := rfl
@[simp] theorem z_intCast (n : ℤ) : (n : Tri A B C D).z = 0 := rfl
@[simp] theorem z_natCast (n : ℕ) : (n : Tri A B C D).z = 0 := rfl
@[simp] theorem z_sub (X Y : Tri A B C D) : (X - Y).z = X.z - Y.z := rfl

@[simp] theorem norm_one : (1 : Tri A B C D).norm = 1 := by simp [norm, adj]
@[simp] theorem norm_zero : (0 : Tri A B C D).norm = 0 := by simp [norm, adj]
@[simp] theorem adj_one : (1 : Tri A B C D).adj = 1 := by apply ext <;> simp [adj]

theorem mul_adj (X : Tri A B C D) : X * X.adj = (X.norm : Tri A B C D) := by
  apply ext <;> simp [norm, adj] <;> ring

theorem adj_mul_self (X : Tri A B C D) : X.adj * X = (X.norm : Tri A B C D) := by
  rw [mul_comm, mul_adj]

set_option maxHeartbeats 1500000 in
theorem adj_mul (X Y : Tri A B C D) : (X * Y).adj = X.adj * Y.adj := by
  apply ext <;> simp [adj] <;> ring

@[simp] theorem norm_mul (X Y : Tri A B C D) : (X * Y).norm = X.norm * Y.norm := by
  have hh : ((X*Y).norm : Tri A B C D) = (X.norm : Tri A B C D) * Y.norm := by
    rw [← mul_adj, adj_mul, mul_mul_mul_comm, mul_adj X, mul_adj Y]
  simpa only [x_intCast, x_mul, y_intCast, z_intCast, zero_mul, mul_zero, add_zero, sub_zero]
    using congrArg Tri.x hh

@[simp] theorem norm_pow (X : Tri A B C D) (n : ℕ) : (X^n).norm = X.norm^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, norm_mul, ih, pow_succ]

set_option maxHeartbeats 800000 in
theorem adj_adj (X : Tri A B C D) : X.adj.adj = (X.norm : Tri A B C D) * X := by
  apply ext <;> simp [adj, norm] <;> ring

@[simp] theorem norm_adj (X : Tri A B C D) : X.adj.norm = X.norm^2 := by
  have hh := mul_adj X.adj
  rw [adj_adj, mul_left_comm, adj_mul_self] at hh
  simpa only [x_intCast, x_mul, y_intCast, z_intCast, zero_mul, mul_zero, add_zero, sub_zero, sq]
    using congrArg Tri.x hh.symm

@[simp] theorem norm_intCast (n : ℤ) :
    (n : Tri A B C D).norm = n^3 := by simp [norm,adj]; ring

end Tri
end Pos

namespace Pos.Tri

private theorem arch_cubic_root (b c d : ℝ) :
    ∃ t : ℝ, t^3 + b*t^2 + c*t + d = 0 := by
  let R := 1 + |b| + |c| + |d|
  have h : 1 ≤ R := by
    unfold R
    linarith [abs_nonneg b, abs_nonneg c, abs_nonneg d]
  have hr : 0 ≤ R := by linarith
  have hr2 : R ≤ R^2 := by nlinarith
  have hu : |b * R^2| + |c * R| + |d| ≤ R^3 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg R), abs_of_nonneg hr]
    have hR : R^3 = R^2 + |b| * R^2 + |c| * R^2 + |d| * R^2 := by unfold R; ring
    linarith [sq_nonneg R, mul_le_mul_of_nonneg_left hr2 (abs_nonneg c),
      mul_le_mul_of_nonneg_left (h.trans hr2) (abs_nonneg d)]
  let f : ℝ → ℝ := fun t => t^3 + b*t^2 + c*t + d
  have hf : Continuous f := by unfold f; fun_prop
  have h0 : (0 : ℝ) ∈ Set.Icc (f (-R)) (f R) := by
    constructor <;> unfold f
    · linarith [le_abs_self (b*R^2), neg_le_abs (c*R), le_abs_self d]
    · linarith [neg_le_abs (b*R^2), neg_le_abs (c*R), neg_le_abs d]
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (neg_le_self hr) hf.continuousOn h0
  exact ⟨t, ht⟩

variable {A B C D : ℤ}

private noncomputable def archV (t : ℝ) (X : Tri A B C D) : ℝ :=
  X.x + X.y*t + X.z*((t^2+B*t+A*C)/(A : ℝ))

private theorem arch_one (t : ℝ) :
    archV t (1 : Tri A B C D) = 1 := by simp [archV]

private theorem arch_mul {t : ℝ} (ha : 0 < (A : ℝ))
    (ht : t^3 + B*t^2 + (A:ℝ)*C*t + (A:ℝ)^2*D = 0)
    (X Y : Tri A B C D) : archV t (X*Y) = archV t X * archV t Y := by
  simp only [archV, x_mul, y_mul, z_mul]
  push_cast
  field_simp
  linear_combination -((A:ℝ)*Y.y*X.z + (A:ℝ)*Y.z*X.y + (B:ℝ)*Y.z*X.z + Y.z*t*X.z) * ht

private theorem arch_pos_disc {t : ℝ} (ha : 0 < (A : ℝ))
    (ht : t^3 + B*t^2 + (A:ℝ)*C*t + (A:ℝ)^2*D = 0)
    (hd : discr A B C D < 0) : 0 < 3*t^2 + 2*B*t + 4*(A:ℝ)*C - (B:ℝ)^2 := by
  have h : (A:ℝ)^2 * discr A B C D =
      -(3*t^2 + 2*B*t + 4*(A:ℝ)*C - (B:ℝ)^2) * (3*t^2 + 2*B*t + (A:ℝ)*C)^2 := by
    unfold discr
    push_cast
    linear_combination (-27*(A:ℝ)^2*D + 18*(A:ℝ)*B*C + 27*(A:ℝ)*C*t -
      4*(B:ℝ)^3 + 27*B*t^2 + 27*t^3) * ht
  have hn : (A:ℝ)^2 * discr A B C D < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (by exact_mod_cast hd)
  rw [h] at hn
  by_contra! hle
  exact (not_lt_of_ge (mul_nonneg (neg_nonneg.mpr hle) (sq_nonneg _))) hn

private theorem arch_adj_nonneg {t : ℝ} (ha : 0 < (A : ℝ))
    (ht : t^3 + B*t^2 + (A:ℝ)*C*t + (A:ℝ)^2*D = 0)
    (hd : discr A B C D < 0) (X : Tri A B C D) : 0 ≤ archV t X.adj := by
  have h : 4 * archV t X.adj = (3*(X.x:ℝ)-B*(X.y:ℝ)+C*(X.z:ℝ)-archV t X)^2 +
      (3*t^2 + 2*B*t + 4*(A:ℝ)*C - (B:ℝ)^2) * (X.y-t*X.z/A)^2 := by
    simp only [archV, adj]
    push_cast
    field_simp
    linear_combination 4*(X.z:ℝ)*(A*(X.y:ℝ) - t*X.z) * ht
  have h0 := mul_nonneg (arch_pos_disc ha ht hd).le (sq_nonneg ((X.y:ℝ)-t*X.z/A))
  linarith only [h, h0, sq_nonneg (3*(X.x:ℝ)-B*(X.y:ℝ)+C*(X.z:ℝ)-archV t X)]

private theorem arch_norm {t : ℝ} (ha : 0 < (A : ℝ))
    (ht : t^3 + B*t^2 + (A:ℝ)*C*t + (A:ℝ)^2*D = 0)
    (X : Tri A B C D) : archV t X * archV t X.adj = X.norm := by
  rw [← arch_mul ha ht, mul_adj]
  simp [archV]

/-- At the real embedding a norm-one element with value in [1,5/4) is 1.
The difference from 1 has nonnegative integral norm strictly less than 1. -/
private theorem arch_gap {t : ℝ} (ha : 0 < (A : ℝ))
    (ht : t^3 + B*t^2 + (A:ℝ)*C*t + (A:ℝ)^2*D = 0)
    (hd : discr A B C D < 0)
    (hn : ∀ X : Tri A B C D, X.norm = 0 → X = 0)
    (X : Tri A B C D) (hx : X.norm = 1) (hlo : 1 ≤ archV t X)
    (hhi : archV t X < 5/4) : X = 1 := by
  have hsum : archV t (X-1).adj + archV t (X+1).adj = 2*archV t X.adj+2 := by
    simp [archV, adj]
    ring
  have hh : archV t X.adj ≤ 1 := by
    have hu := arch_norm ha ht X
    rw [hx, Int.cast_one] at hu
    exact (le_mul_of_one_le_left (arch_adj_nonneg ha ht hd X) hlo).trans_eq hu
  have hu : archV t (X-1).adj ≤ 4 := by
    linarith only [hsum, hh, arch_adj_nonneg ha ht hd (X+1)]
  have he : ((X-1).norm : ℝ) = (archV t X - 1) * archV t (X-1).adj := by
    rw [← arch_norm ha ht]
    congr 1
    simp [archV]
    ring
  have hge : (0 : ℝ) ≤ (X-1).norm :=
    he.symm ▸ mul_nonneg (sub_nonneg.mpr hlo) (arch_adj_nonneg ha ht hd (X-1))
  have hlt : ((X-1).norm : ℝ) < 1 := calc
    _ = _ := he
    _ ≤ (archV t X - 1)*4 := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hlo)
    _ < 1 := by linarith
  have hge' : 0 ≤ (X-1).norm := by exact_mod_cast hge
  have hlt' : (X-1).norm < 1 := by exact_mod_cast hlt
  exact sub_eq_zero.mp (hn (X-1) (by omega))

private theorem arch_discrete (P : Tri A B C D → Prop)
    (h1 : P 1) (hm : ∀ X Y, P X → P Y → P (X*Y)) (hi : ∀ X, P X → P X.adj)
    (hu : ∀ X, P X → X.norm = 1) (v : Tri A B C D → ℝ)
    (v1 : v 1 = 1) (vm : ∀ X Y, v (X*Y) = v X * v Y)
    (vp : ∀ X, P X → 0 < v X) (gap : ∀ X, P X → 1 ≤ v X → v X < 5/4 → X = 1) :
    ∃ G, P G ∧ ∀ X, P X → ∃ i : ℕ, X = G^i ∨ X.adj = G^i := by
  classical
  have inv (Y : Tri A B C D) (hy : P Y) : Y.adj * Y = 1 := by
    rw [adj_mul_self, hu Y hy, Int.cast_one]
  have div_eq (X Y : Tri A B C D) (hy : P Y) : v (X * Y.adj) * v Y = v X := by
    rw [← vm, mul_assoc, inv Y hy, mul_one]
  have quot (X Y : Tri A B C D) (hy : P Y) (he : X * Y.adj = 1) : X = Y := by
    calc
      X = X * Y.adj * Y := by rw [mul_assoc, inv Y hy, mul_one]
      _ = Y := by rw [he, one_mul]
  have upper : ∃ G, P G ∧ ∀ X, P X → 1 ≤ v X → ∃ i : ℕ, X = G^i := by
    by_cases h : ∃ n : ℕ, ∃ X, P X ∧ 1 < v X ∧ ⌊5 * v X⌋₊ = n
    · obtain ⟨G, hg, hg1, hgmin⟩ := Nat.find_spec h
      have least (X : Tri A B C D) (hx : P X) (hx1 : 1 < v X) : v G ≤ v X := by
        have hn : ⌊5 * v G⌋₊ ≤ ⌊5 * v X⌋₊ := by
          rw [hgmin]
          exact Nat.find_min' h ⟨X,hx,hx1,rfl⟩
        have hn' : (⌊5 * v G⌋₊ : ℝ) ≤ (⌊5 * v X⌋₊ : ℝ) := by exact_mod_cast hn
        have hclose : v G < (5/4)*v X := by
          linarith only [Nat.lt_floor_add_one (5 * v G), hn',
            Nat.floor_le (show 0 ≤ 5 * v X by linarith), hx1]
        by_contra! hlt
        have lo : 1 ≤ v (G * X.adj) := by
          rw [← mul_le_mul_iff_left₀ (vp X hx), one_mul, div_eq _ _ hx]
          exact hlt.le
        have hi' : v (G * X.adj) < 5/4 := by
          rw [← mul_lt_mul_iff_left₀ (vp X hx), div_eq _ _ hx]
          exact hclose
        have he := quot G X hx (gap _ (hm _ _ hg (hi X hx)) lo hi')
        exact (ne_of_lt hlt) (congrArg v he.symm)
      refine ⟨G,hg,?_⟩
      intro X hx hx1
      obtain ⟨n,hlo,hhi⟩ := exists_nat_pow_near hx1 hg1
      have hp (m : ℕ) : P (G^m) ∧ v (G^m) = v G^m := by
        induction m with
        | zero => rw [pow_zero,pow_zero]; exact ⟨h1,v1⟩
        | succ m ih =>
          rw [pow_succ,pow_succ,vm,ih.2]
          exact ⟨hm _ _ ih.1 hg, rfl⟩
      obtain ⟨hpg,hev⟩ := hp n
      have lo : 1 ≤ v (X*(G^n).adj) := by
        rw [← mul_le_mul_iff_left₀ (vp _ hpg), one_mul, div_eq _ _ hpg, hev]
        exact hlo
      have hi' : v (X*(G^n).adj) < v G := by
        rw [← mul_lt_mul_iff_left₀ (vp _ hpg), div_eq _ _ hpg, hev, ← pow_succ']
        exact hhi
      have hy := hm X _ hx (hi _ hpg)
      have hsm : v (X*(G^n).adj) ≤ 1 :=
        le_of_not_gt fun hgt => (not_le_of_gt hi') (least _ hy hgt)
      exact ⟨n, quot _ _ hpg (gap _ hy lo (by linarith))⟩
    · refine ⟨1,h1,?_⟩
      intro X hx hx1
      have hv : v X ≤ 1 := le_of_not_gt fun hgt => h ⟨_,X,hx,hgt,rfl⟩
      exact ⟨0, by rw [pow_zero]; exact gap _ hx hx1 (by linarith)⟩
  obtain ⟨G,hg,hG⟩ := upper
  refine ⟨G,hg,?_⟩
  intro X hx
  rcases le_total 1 (v X) with hle|hle
  · obtain ⟨n,hn⟩ := hG X hx hle
    exact ⟨n,Or.inl hn⟩
  · have hs : 1 ≤ v X.adj := by
      rw [← mul_le_mul_iff_left₀ (vp X hx), one_mul, ← vm, inv _ hx, v1]
      exact hle
    obtain ⟨n,hn⟩ := hG X.adj (hi X hx) hs
    exact ⟨n,Or.inr hn⟩

/-- A multiplicative group of integral norm-one triples with negative
discriminant and anisotropic norm is cyclic. -/
theorem cyclic {A B C D : ℤ} (ha : 0 < A) (hΔ : discr A B C D < 0)
    (hn : ∀ X : Tri A B C D, X.norm = 0 → X = 0) (P : Tri A B C D → Prop)
    (h1 : P 1) (hm : ∀ X Y, P X → P Y → P (X*Y)) (hi : ∀ X, P X → P X.adj)
    (hu : ∀ X, P X → X.norm = 1) :
    ∃ G, P G ∧ ∀ X, P X → ∃ i : ℕ, X = G^i ∨ X.adj = G^i := by
  have ha' : 0 < (A : ℝ) := by exact_mod_cast ha
  obtain ⟨t,ht⟩ := arch_cubic_root (B:ℝ) ((A:ℝ)*C) ((A:ℝ)^2*D)
  refine arch_discrete P h1 hm hi hu (archV t) (arch_one t) (arch_mul ha' ht) ?_ ?_
  · intro X hx
    by_contra! hle
    have hu' := arch_norm ha' ht X
    rw [hu X hx, Int.cast_one] at hu'
    linarith only [hu', mul_nonpos_of_nonpos_of_nonneg hle (arch_adj_nonneg ha' ht hΔ X)]
  · intro X hx
    exact arch_gap ha' ht hΔ hn X (hu X hx)

end Pos.Tri

namespace Pos.Tri

/-- One norm test for each projective point of a finite field. -/
abbrev NormTest (A B C D : ℤ) (p : ℕ) : Prop :=
  ¬ (p:ℤ) ∣ (⟨0,0,1⟩ : Tri A B C D).norm ∧
  (∀ i : Fin p, ¬ (p:ℤ) ∣ (⟨0,1,i.val⟩ : Tri A B C D).norm) ∧
  (∀ i j : Fin p, ¬ (p:ℤ) ∣ (⟨1,i.val,j.val⟩ : Tri A B C D).norm)

variable {A B C D : ℤ}

private theorem norm_residue {p : ℕ} (X Y : Tri A B C D)
    (hx : (X.x : ZMod p) = Y.x) (hy : (X.y : ZMod p) = Y.y)
    (hz : (X.z : ZMod p) = Y.z) : (X.norm : ZMod p) = Y.norm := by
  simp only [norm, adj]
  push_cast
  rw [hx,hy,hz]

private theorem norm_scaled {p : ℕ} [NeZero p] (X : Tri A B C D)
    (h : X.norm = 0) (t : ZMod p) (Y : Tri A B C D)
    (hx : t * X.x = Y.x) (hy : t * X.y = Y.y) (hz : t * X.z = Y.z) :
    (p:ℤ) ∣ Y.norm := by
  let Z := (t.val : Tri A B C D)*X
  have he : (Z.norm : ZMod p) = Y.norm := by
    apply norm_residue <;>
      simp only [Z, x_mul, y_mul, z_mul, x_natCast, y_natCast, z_natCast,
        mul_zero, zero_mul, add_zero, sub_zero, Int.cast_mul, Int.cast_natCast,
        ZMod.natCast_zmod_val, hx, hy, hz]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [← he]
  simp [Z,h]

private theorem all_dvd {p : ℕ} (hp : p.Prime) (ht : NormTest A B C D p)
    (X : Tri A B C D) (h : X.norm = 0) : (p:ℤ) ∣ X.x ∧ (p:ℤ) ∣ X.y ∧ (p:ℤ) ∣ X.z := by
  let : Fact p.Prime := ⟨hp⟩
  let red (r : ZMod p) : Fin p := ⟨r.val, r.val_lt⟩
  have hx : (X.x : ZMod p) = 0 := by
    by_contra hn
    let t := (X.x : ZMod p)⁻¹
    apply ht.2.2 (red (t*X.y)) (red (t*X.z))
    apply norm_scaled X h t <;> simp [red, t,hn]
  have hy : (X.y : ZMod p) = 0 := by
    by_contra hn
    let t := (X.y : ZMod p)⁻¹
    apply ht.2.1 (red (t*X.z))
    apply norm_scaled X h t <;> simp [red, t,hx,hn]
  have hz : (X.z : ZMod p) = 0 := by
    by_contra hn
    apply ht.1
    apply norm_scaled X h (X.z : ZMod p)⁻¹ <;> simp [hx,hy,hn]
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, hx, hy, hz, and_self]

private def mass (X : Tri A B C D) : ℕ := X.x.natAbs + X.y.natAbs + X.z.natAbs

private theorem mass_scale (X : Tri A B C D) (p : ℕ) :
    mass (((p:ℤ) : Tri A B C D)*X) = p * mass X := by
  simp [mass, Int.natAbs_mul, mul_add]

theorem norm_zero_of_test {p : ℕ} (hp : p.Prime) (ht : NormTest A B C D p)
    (X : Tri A B C D) (h : X.norm = 0) : X = 0 := by
  induction hsize : mass X using Nat.strong_induction_on generalizing X with
  | h n ih =>
    obtain ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩ := all_dvd hp ht X h
    let Y : Tri A B C D := ⟨x,y,z⟩
    have he : X = ((p:ℤ) : Tri A B C D)*Y := by
      apply ext <;> simp [Y,hx,hy,hz]
    rw [he, mass_scale] at hsize
    rw [he, norm_mul, norm_intCast] at h
    have hy' : Y.norm = 0 := (mul_eq_zero.mp h).resolve_left (by
      exact pow_ne_zero 3 (by exact_mod_cast hp.ne_zero))
    rcases (mass Y).eq_zero_or_pos with hm|hm
    · have hY : Y = 0 := by
        simp [mass] at hm
        apply ext <;> simp [hm]
      rw [he,hY,mul_zero]
    have lt : mass Y < n := by
      have := Nat.mul_lt_mul_of_pos_right hp.one_lt hm
      omega
    rw [he, ih (mass Y) lt Y hy' rfl, mul_zero]


set_option maxHeartbeats 1500000 in
theorem no_zero_100 (X : Tri 1 0 3 (-6)) (h : X.norm = 0) : X = 0 := by
  exact norm_zero_of_test (p := 11) (by decide) (by decide +kernel) X h

set_option maxHeartbeats 1500000 in
theorem no_zero_820 (X : Tri 1 0 3 (-18)) (h : X.norm = 0) : X = 0 := by
  exact norm_zero_of_test (p := 5) (by decide) (by decide +kernel) X h

set_option maxHeartbeats 1500000 in
theorem no_zero_1020 (X : Tri 2 0 3 (-10)) (h : X.norm = 0) : X = 0 := by
  exact norm_zero_of_test (p := 7) (by decide) (by decide +kernel) X h

set_option maxHeartbeats 1500000 in
theorem no_zero_1100 (X : Tri 2 3 0 10) (h : X.norm = 0) : X = 0 := by
  exact norm_zero_of_test (p := 37) (by decide) (by decide +kernel) X h

set_option maxHeartbeats 1500000 in
theorem no_zero_1220 (X : Tri 1 0 3 (-22)) (h : X.norm = 0) : X = 0 := by
  exact norm_zero_of_test (p := 5) (by decide) (by decide +kernel) X h

set_option maxHeartbeats 1500000 in
theorem no_zero_1300 (X : Tri 3 3 (-78) 130) (h : X.norm = 0) : X = 0 := by
  exact norm_zero_of_test (p := 7) (by decide) (by decide +kernel) X h

set_option maxHeartbeats 1500000 in
theorem no_zero_1340 (X : Tri 1 0 15 (-6)) (h : X.norm = 0) : X = 0 := by
  exact norm_zero_of_test (p := 7) (by decide) (by decide +kernel) X h

set_option maxHeartbeats 1500000 in
theorem no_zero_2060 (X : Tri 3 0 5 2) (h : X.norm = 0) : X = 0 := by
  exact norm_zero_of_test (p := 11) (by decide) (by decide +kernel) X h

set_option maxHeartbeats 1500000 in
theorem no_zero_2260 (X : Tri 1 0 3 (-30)) (h : X.norm = 0) : X = 0 := by
  exact norm_zero_of_test (p := 7) (by decide) (by decide +kernel) X h

set_option maxHeartbeats 1500000 in
theorem no_zero_2460 (X : Tri 1 0 15 22) (h : X.norm = 0) : X = 0 := by
  exact norm_zero_of_test (p := 7) (by decide) (by decide +kernel) X h

set_option maxHeartbeats 1500000 in
theorem no_zero_2540 (X : Tri 2 0 (-3) (-16)) (h : X.norm = 0) : X = 0 := by
  exact norm_zero_of_test (p := 7) (by decide) (by decide +kernel) X h

set_option maxHeartbeats 1500000 in
theorem no_zero_2541 (X : Tri 2 3 (-24) (-51)) (h : X.norm = 0) : X = 0 := by
  exact norm_zero_of_test (p := 19) (by decide) (by decide +kernel) X h

set_option maxHeartbeats 1500000 in
theorem no_zero_2543 (X : Tri 2 0 15 (-2)) (h : X.norm = 0) : X = 0 := by
  exact norm_zero_of_test (p := 7) (by decide) (by decide +kernel) X h

set_option maxHeartbeats 1500000 in
theorem no_zero_2900 (X : Tri 1 0 3 (-34)) (h : X.norm = 0) : X = 0 := by
  exact norm_zero_of_test (p := 13) (by decide) (by decide +kernel) X h

set_option maxHeartbeats 1500000 in
theorem no_zero_3220 (X : Tri 6 0 (-1) (-2)) (h : X.norm = 0) : X = 0 := by
  exact norm_zero_of_test (p := 5) (by decide) (by decide +kernel) X h

set_option maxHeartbeats 1500000 in
theorem no_zero_3261 (X : Tri 2 3 (-60) 102) (h : X.norm = 0) : X = 0 := by
  exact norm_zero_of_test (p := 7) (by decide) (by decide +kernel) X h

set_option maxHeartbeats 1500000 in
theorem no_zero_3263 (X : Tri 2 0 (-15) (-24)) (h : X.norm = 0) : X = 0 := by
  exact norm_zero_of_test (p := 7) (by decide) (by decide +kernel) X h

end Pos.Tri

namespace Pos.Tri

/-- Truncate the binomial expansion after the quadratic term, in any commutative ring. -/
private theorem binom₂ {R : Type} [CommRing R] (X : R) (n : ℕ) :
    ∃ Z : R, (1+X)^n = 1+n*X+((n.choose 2 : ℕ) : R)*X^2+X^3*Z := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨Z,hZ⟩ := ih
    refine ⟨(n.choose 2 : R) + Z*(1+X), ?_⟩
    rw [pow_succ, hZ, Nat.choose_succ_succ n 1, Nat.choose_one_right]
    push_cast
    ring

private theorem linpow {R : Type} [CommRing R] (Q M T : R) (n : ℕ) :
    ∃ Z : R, (1+Q*M*T)^n = 1+Q*M*(n*T+Q*Z) := by
  obtain ⟨Z,hZ⟩ := binom₂ (Q*M*T) n
  exact ⟨(n.choose 2 : R)*M*T^2+Q*M^2*T^3*Z, by rw [hZ]; ring⟩

private theorem primepow {R : Type} [CommRing R] (q : ℕ) (hq : q.Prime)
    (hq5 : 5 ≤ q) (M T : R) :
    ∃ Z : R, (1+q*M*T)^q = 1+q*(q*M)*(T+q*Z) := by
  obtain ⟨Z,hZ⟩ := binom₂ (q*M*T) q
  obtain ⟨k,hk⟩ := hq.dvd_choose_self (k := 2) (by decide) (by omega)
  exact ⟨k*M*T^2+M^2*T^3*Z, by rw [hZ, hk, Nat.cast_mul]; ring⟩

variable {A B C D : ℤ}

private theorem first_repr (q : ℕ) (G : Tri A B C D)
    (hc : (q : Tri A B C D) ∣ G - 1) :
    ∃ T : Tri A B C D, G = 1+q*T := by
  obtain ⟨T,hT⟩ := hc
  exact ⟨T, by rw [← hT]; abel⟩

theorem liftFirst (q : ℕ) (G : Tri A B C D) (hc : (q : Tri A B C D) ∣ G - 1)
    (hz : (q : ℤ)^2 ∣ G.z) (n : ℕ) : (q : ℤ)^2 ∣ (G^n).z := by
  obtain ⟨T,rfl⟩ := first_repr q G hc
  obtain ⟨Z,hZ⟩ := linpow (q : Tri A B C D) 1 T n
  rw [mul_one] at hZ
  rw [hZ]
  simp at hz ⊢
  obtain ⟨u,hu⟩ := hz
  exact ⟨n*u+Z.z, by linear_combination n * hu⟩

theorem liftAdj (q : ℕ) (G : Tri A B C D) (hc : (q : Tri A B C D) ∣ G - 1)
    (hz : (q : ℤ)^2 ∣ G.z) : (q : ℤ)^2 ∣ G.adj.z := by
  obtain ⟨T,hT⟩ := first_repr q G hc
  have hy : G.y = q*T.y := by rw [hT]; simp
  obtain ⟨u,hu⟩ := hz
  refine ⟨A*T.y^2-u*(G.x-B*G.y), ?_⟩
  change A*G.y*G.y-G.z*(G.x-B*G.y) = _
  rw [hu,hy]
  ring

/-- Absorb each prime factor of n into m, keeping the final coordinate of T nonzero modulo q. -/
private theorem liftZ_aux (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q)
    (n : ℕ) (hn : 0 < n) (m : ℕ) (hm : 0 < m)
    (T : Tri A B C D) (ht : ¬ (q : ℤ) ∣ T.z) : ((1+(q : Tri A B C D)*m*T)^n).z ≠ 0 := by
  induction n using Nat.strong_induction_on generalizing m T with
  | h n ih =>
    by_cases h : q ∣ n
    · obtain ⟨k,rfl⟩ := h
      have hk : 0 < k := pos_of_mul_pos_right hn (Nat.zero_le q)
      have hl : k < q*k := lt_mul_of_one_lt_left hk hq.one_lt
      obtain ⟨Z,hZ⟩ := primepow q hq hq5 (m : Tri A B C D) T
      rw [pow_mul, hZ, ← Nat.cast_mul]
      apply ih k hl hk (q*m) (Nat.mul_pos hq.pos hm)
      simp
      exact ht
    · obtain ⟨Z,hZ⟩ := linpow (q : Tri A B C D) m T n
      rw [hZ]
      have hq0 : 0 < q := hq.pos
      have hp : (q : ℤ) * m ≠ 0 := by positivity
      have hi : (n : ℤ)*T.z + q*Z.z ≠ 0 := by
        intro he
        have hd : (q : ℤ) ∣ (n : ℤ)*T.z := ⟨-Z.z, by linarith only [he]⟩
        exact ((Nat.prime_iff_prime_int.mp hq).dvd_or_dvd hd).elim
          (fun h' => h (Int.natCast_dvd_natCast.mp h')) ht
      simpa using mul_ne_zero hp hi

theorem liftZ (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (G : Tri A B C D)
    (hc : (q : Tri A B C D) ∣ G - 1) (hz : ¬ (q : ℤ)^2 ∣ G.z)
    (n : ℕ) (hn : 0 < n) : (G^n).z ≠ 0 := by
  obtain ⟨T,rfl⟩ := first_repr q G hc
  have ht : ¬ (q : ℤ) ∣ T.z := by
    rintro ⟨a,ha⟩
    apply hz
    exact ⟨a, by simp [ha, pow_two, mul_assoc]⟩
  simpa only [Nat.cast_one, mul_one] using liftZ_aux q hq hq5 n hn 1 (by decide) T ht

end Pos.Tri

namespace Pos.Tri

def HasCyclic (A B C D : ℤ) :=
  ∀ P : Tri A B C D → Prop, P 1 →
    (∀ X Y, P X → P Y → P (X*Y)) →
    (∀ X, P X → P X.adj) →
    (∀ X, P X → X.norm=1) →
    ∃ G, P G ∧ ∀ X, P X → ∃ i : ℕ, X=G^i ∨ X.adj=G^i

variable {A B C D : ℤ}

private theorem adj_congr_one {q : ℕ} {X : Tri A B C D} (h : X.norm = 1)
    (hc : (q : Tri A B C D) ∣ X - 1) : (q : Tri A B C D) ∣ X.adj - 1 := by
  have he : X.adj - 1 = -(X.adj * (X-1)) := by
    rw [mul_sub, adj_mul_self, h, Int.cast_one, mul_one, neg_sub]
  rw [he]
  exact dvd_neg.mpr (dvd_mul_of_dvd_right hc X.adj)

private theorem recover_power {X G : Tri A B C D} {n : ℕ}
    (h : X.norm = 1) (he : X.adj = G^n) : X = G.adj^n := by
  have hp (i : ℕ) : (G^i).adj = G.adj^i := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, adj_mul, ih, pow_succ]
  rw [← hp, ← he, adj_adj, h, Int.cast_one, one_mul]

theorem finalLift (hc : HasCyclic A B C D) (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q)
    (E Y : Tri A B C D) (he : E.norm=1) (hy : Y.norm=1)
    (heq : (q : Tri A B C D) ∣ E - 1) (hyq : (q : Tri A B C D) ∣ Y - 1)
    (hz : ¬ (q : ℤ)^2 ∣ E.z) (hyz : Y.z=0) : Y=1 := by
  let P (X : Tri A B C D) := X.norm=1 ∧ (q : Tri A B C D) ∣ X - 1
  have hm (X Y : Tri A B C D) (hx : P X) (hy : P Y) : P (X*Y) := by
    refine ⟨by rw [norm_mul, hx.1, hy.1, one_mul], ?_⟩
    rw [show X*Y-1 = X*(Y-1)+(X-1) by ring]
    exact dvd_add (dvd_mul_of_dvd_right hy.2 X) hx.2
  have ha (X : Tri A B C D) (hx : P X) : P X.adj :=
    ⟨by rw [norm_adj, hx.1, one_pow], adj_congr_one hx.1 hx.2⟩
  obtain ⟨G, hG, hgen⟩ := hc P (by simp [P]) hm ha (fun _ hx => hx.1)
  have hgq := hG.2
  have hagq := (ha G hG).2
  have hgz : ¬ (q : ℤ)^2 ∣ G.z := by
    intro hd
    apply hz
    obtain ⟨i,hi|hi⟩ := hgen E ⟨he, heq⟩
    · rw [hi]
      exact liftFirst q G hgq hd i
    · rw [recover_power he hi]
      exact liftFirst q G.adj hagq (liftAdj q G hgq hd) i
  have hagz : ¬ (q : ℤ)^2 ∣ G.adj.z := by
    intro hd
    have hh := liftAdj q G.adj hagq hd
    rw [adj_adj, hG.1, Int.cast_one, one_mul] at hh
    exact hgz hh
  obtain ⟨i,hi⟩ := hgen Y ⟨hy, hyq⟩
  rcases hi with hi | hi
  · rcases i.eq_zero_or_pos with hi0 | hip
    · rw [hi, hi0, pow_zero]
    · rw [hi] at hyz
      exact False.elim (liftZ q hq hq5 G hgq hgz i hip hyz)
  · have hj := recover_power hy hi
    rcases i.eq_zero_or_pos with hi0 | hip
    · rw [hj, hi0, pow_zero]
    · rw [hj] at hyz
      exact False.elim (liftZ q hq hq5 G.adj hagq hagz i hip hyz)

end Pos.Tri

namespace Pos.Tri

/-- A common divisor of the mixed monomials divides the linear form to
the same power. The norm computation makes the quotient a unit. -/
theorem base {A B C D : ℤ} (a c d : ℤ) (ha : 0 < a) (hc : A*C=a*c)
    (hd : A^2*D=a^2*d) (R S : ℤ) (h : a*R^3+B*R^2*S+c*R*S^2+d*S^3=1)
    (t : ℕ) (W : Tri A B C D) (hw : W.norm=a^(2*t))
    (hv : ∀ i : ℕ, i ≤ t → W ∣ (a:Tri A B C D)^(t-i)*th^i) :
    let X : Tri A B C D := ⟨a*R,-S,0⟩
    X.norm=a^2 ∧ ∃ Y : Tri A B C D, Y.norm=1 ∧ W*Y=X^t := by
  let X : Tri A B C D := ⟨a*R,-S,0⟩
  have hn : X.norm = a^2 := by
    simp [X, norm, adj]
    linear_combination a^2*h + (a*R*S^2)*hc + S^3*hd
  have hx : X = th*(-(S:Tri A B C D)) + (a:Tri A B C D)*(R:Tri A B C D) := by
    apply ext <;> simp [X,th]
  have hdiv : W ∣ X^t := by
    rw [hx, add_pow]
    refine Finset.dvd_sum fun i hi => dvd_mul_of_dvd_left ?_ _
    rw [mul_pow, mul_pow, mul_mul_mul_comm, mul_comm (th^i)]
    exact dvd_mul_of_dvd_left (hv i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) _
  obtain ⟨Y,hy⟩ := hdiv
  refine ⟨hn,Y,?_,hy.symm⟩
  have hg := congrArg Tri.norm hy.symm
  rw [norm_mul, hw, norm_pow, hn, ← pow_mul] at hg
  exact mul_left_cancel₀ (show a^(2*t) ≠ 0 by positivity) (hg.trans (mul_one _).symm)

private theorem mixed_of_list {A B C D a : ℤ} {t : ℕ} {W : Tri A B C D}
    (V : List (Tri A B C D)) (h : ∀ i : Fin (t+1),
      (a:Tri A B C D)^(t-i.val)*th^i.val = W * V.getD i.val 0) :
    ∀ i : ℕ, i ≤ t → W ∣ (a:Tri A B C D)^(t-i)*th^i :=
  fun i hi => ⟨V.getD i 0, h ⟨i,Nat.lt_succ_of_le hi⟩⟩

theorem dvds_100 : ∀ i : ℕ, i ≤ 1 →
    (⟨1,0,0⟩ : Tri 1 0 3 (-6)) ∣ ((1:ℤ):Tri 1 0 3 (-6))^(1-i)*th^i :=
  mixed_of_list [⟨1,0,0⟩, ⟨0,1,0⟩] (by decide +kernel)

theorem dvds_820 : ∀ i : ℕ, i ≤ 1 →
    (⟨1,0,0⟩ : Tri 1 0 3 (-18)) ∣ ((1:ℤ):Tri 1 0 3 (-18))^(1-i)*th^i :=
  mixed_of_list [⟨1,0,0⟩, ⟨0,1,0⟩] (by decide +kernel)

theorem dvds_1020 : ∀ i : ℕ, i ≤ 1 →
    (⟨-332,-7,50⟩ : Tri 2 0 3 (-10)) ∣ ((2:ℤ):Tri 2 0 3 (-10))^(1-i)*th^i :=
  mixed_of_list [⟨33712,11863,8349⟩, ⟨47901,16856,11863⟩] (by decide +kernel)

theorem dvds_1100 : ∀ i : ℕ, i ≤ 1 →
    (⟨25349454,-14377705,6037110⟩ : Tri 2 3 0 10) ∣ ((2:ℤ):Tri 2 3 0 10)^(1-i)*th^i :=
  mixed_of_list [⟨8163,1035,-770⟩, ⟨7700,2529,1035⟩] (by decide +kernel)

theorem dvds_1220 : ∀ i : ℕ, i ≤ 1 →
    (⟨1,0,0⟩ : Tri 1 0 3 (-22)) ∣ ((1:ℤ):Tri 1 0 3 (-22))^(1-i)*th^i :=
  mixed_of_list [⟨1,0,0⟩, ⟨0,1,0⟩] (by decide +kernel)

theorem dvds_1300 : ∀ i : ℕ, i ≤ 1 →
    (⟨1487745,-94288,15063⟩ : Tri 3 3 (-78) 130) ∣ ((3:ℤ):Tri 3 3 (-78) 130)^(1-i)*th^i :=
  mixed_of_list [⟨-24027,-2214,-845⟩, ⟨-62842,-5795,-2214⟩] (by decide +kernel)

theorem dvds_1340 : ∀ i : ℕ, i ≤ 1 →
    (⟨1,0,0⟩ : Tri 1 0 15 (-6)) ∣ ((1:ℤ):Tri 1 0 15 (-6))^(1-i)*th^i :=
  mixed_of_list [⟨1,0,0⟩, ⟨0,1,0⟩] (by decide +kernel)

theorem dvds_2060 : ∀ i : ℕ, i ≤ 1 →
    (⟨1,0,0⟩ : Tri 3 0 5 2) ∣ ((1:ℤ):Tri 3 0 5 2)^(1-i)*th^i :=
  mixed_of_list [⟨1,0,0⟩, ⟨0,1,0⟩] (by decide +kernel)

theorem dvds_2260 : ∀ i : ℕ, i ≤ 1 →
    (⟨1,0,0⟩ : Tri 1 0 3 (-30)) ∣ ((1:ℤ):Tri 1 0 3 (-30))^(1-i)*th^i :=
  mixed_of_list [⟨1,0,0⟩, ⟨0,1,0⟩] (by decide +kernel)

theorem dvds_2460 : ∀ i : ℕ, i ≤ 1 →
    (⟨1,0,0⟩ : Tri 1 0 15 22) ∣ ((1:ℤ):Tri 1 0 15 22)^(1-i)*th^i :=
  mixed_of_list [⟨1,0,0⟩, ⟨0,1,0⟩] (by decide +kernel)

theorem dvds_2540 : ∀ i : ℕ, i ≤ 9 →
    (⟨0,16,0⟩ : Tri 2 0 (-3) (-16)) ∣ ((2:ℤ):Tri 2 0 (-3) (-16))^(9-i)*th^i :=
  mixed_of_list [⟨0,0,1⟩, ⟨16,0,0⟩, ⟨0,8,0⟩, ⟨24,0,8⟩, ⟨128,12,0⟩, ⟨36,64,12⟩, ⟨384,18,64⟩, ⟨1078,192,18⟩, ⟨864,539,192⟩, ⟨4689,432,539⟩] (by decide +kernel)

theorem dvds_2541 : ∀ i : ℕ, i ≤ 3 →
    (⟨67396,6521,1778⟩ : Tri 2 3 (-24) (-51)) ∣ ((2:ℤ):Tri 2 3 (-24) (-51))^(3-i)*th^i :=
  mixed_of_list [⟨77,35,-24⟩, ⟨-384,-14,35⟩, ⟨1449,-171,-14⟩, ⟨-4818,981,-171⟩] (by decide +kernel)

theorem dvds_2543 : ∀ i : ℕ, i ≤ 3 →
    (⟨0,2,0⟩ : Tri 2 0 15 (-2)) ∣ ((2:ℤ):Tri 2 0 15 (-2))^(3-i)*th^i :=
  mixed_of_list [⟨0,0,1⟩, ⟨2,0,0⟩, ⟨0,1,0⟩, ⟨-15,0,1⟩] (by decide +kernel)

theorem dvds_2900 : ∀ i : ℕ, i ≤ 1 →
    (⟨1,0,0⟩ : Tri 1 0 3 (-34)) ∣ ((1:ℤ):Tri 1 0 3 (-34))^(1-i)*th^i :=
  mixed_of_list [⟨1,0,0⟩, ⟨0,1,0⟩] (by decide +kernel)

theorem dvds_3220 : ∀ i : ℕ, i ≤ 1 →
    (⟨14,3,4⟩ : Tri 6 0 (-1) (-2)) ∣ ((2:ℤ):Tri 6 0 (-1) (-2))^(1-i)*th^i :=
  mixed_of_list [⟨-2,1,-1⟩, ⟨-3,-1,3⟩] (by decide +kernel)

theorem dvds_3261 : ∀ i : ℕ, i ≤ 3 →
    (⟨40,5,2⟩ : Tri 2 3 (-60) 102) ∣ ((2:ℤ):Tri 2 3 (-60) 102)^(3-i)*th^i :=
  mixed_of_list [⟨5,-1,0⟩, ⟨-60,4,-1⟩, ⟨342,-36,4⟩, ⟨-2568,225,-36⟩] (by decide +kernel)

theorem dvds_3263 : ∀ i : ℕ, i ≤ 3 →
    (⟨40,-6,0⟩ : Tri 2 0 (-15) (-24)) ∣ ((2:ℤ):Tri 2 0 (-15) (-24))^(3-i)*th^i :=
  mixed_of_list [⟨200,30,9⟩, ⟨666,100,30⟩, ⟨2220,333,100⟩, ⟨7395,1110,333⟩] (by decide +kernel)

end Pos.Tri

namespace Pos.Tri

private theorem residue_eq {R : Type} [CommRing R] (q : ℕ) (X Y : R) :
    (q : R) ∣ X-Y ↔
      Ideal.Quotient.mk (Ideal.span {(q : R)}) X =
        Ideal.Quotient.mk (Ideal.span {(q : R)}) Y := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]

private theorem tri_char (A B C D : ℤ) (q : ℕ) :
    CharP ((Tri A B C D) ⧸ Ideal.span {(q : Tri A B C D)}) q := by
  refine ⟨fun n => ?_⟩
  rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(q : Tri A B C D)})),
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨t, ht⟩
    apply Int.natCast_dvd_natCast.mp
    refine ⟨t.x, ?_⟩
    simpa using congrArg Tri.x ht
  · rintro ⟨a, rfl⟩
    rw [Nat.cast_mul]
    exact dvd_mul_right _ _

/-- It suffices to check Frobenius on the two nonconstant basis elements. -/
theorem frob {A B C D : ℤ} (q : ℕ) (hq : q.Prime)
    (h1 : (q : Tri A B C D) ∣ th^q-th)
    (h2 : (q : Tri A B C D) ∣ et^q-et)
    (X : Tri A B C D) : (q : Tri A B C D) ∣ X^q-X := by
  let I := Ideal.span {(q : Tri A B C D)}
  let f := Ideal.Quotient.mk I
  let : Fact q.Prime := ⟨hq⟩
  let : CharP (Tri A B C D ⧸ I) q := tri_char A B C D q
  let F := (frobenius (Tri A B C D ⧸ I) q).comp f
  have hh (Y : Tri A B C D) : (q : Tri A B C D) ∣ Y^q-Y ↔ F Y = f Y := by
    rw [residue_eq, map_pow]
    rfl
  have hX : X = (X.x : Tri A B C D) + (X.y : Tri A B C D)*th + (X.z : Tri A B C D)*et := by
    apply Tri.ext <;> simp [th, et]
  rw [hh]
  rw [hX]
  simp only [map_add, map_mul, map_intCast, (hh _).mp h1, (hh _).mp h2]

/-- An element with norm prime to q can be cancelled in the Frobenius relation. -/
theorem powFrob {A B C D : ℤ} (q : ℕ) (hq : q.Prime)
    (hall : ∀ X : Tri A B C D, (q : Tri A B C D) ∣ X^q-X)
    (X : Tri A B C D) (hn : ¬ (q : ℤ) ∣ X.norm) :
    (q : Tri A B C D) ∣ X^(q-1)-1 := by
  have hc : IsCoprime (q : Tri A B C D) (X.norm : Tri A B C D) := by
    have hz := (Nat.prime_iff_prime_int.mp hq).coprime_iff_not_dvd.mpr hn
    exact hz.map (Int.castRingHom (Tri A B C D))
  apply hc.dvd_of_dvd_mul_left
  rw [← adj_mul_self X, mul_assoc, mul_sub X, mul_one, ← pow_succ',
    Nat.sub_add_cancel hq.pos]
  exact dvd_mul_of_dvd_right (hall X) _

/-- If E has period n and E and Y are powers of the same element of period
dividing n, then Y occurs among the first n powers of E. -/
private theorem cycle_cover {M : Type} [Monoid M] {n : ℕ} (hn : 0 < n)
    (E G Y : M) (he : E^n = 1) (hg : G^n = 1)
    (ho : ∀ i : ℕ, 0 < i → i < n → E^i ≠ 1)
    (hE : ∃ k : ℕ, E=G^k) (hY : ∃ k : ℕ, Y=G^k) :
    ∃ i : ℕ, i < n ∧ Y = E^i := by
  classical
  have distinct (i j : ℕ) (hij : i < j) (hj : j < n) (h : E^i = E^j) : False := by
    apply ho (j-i) (by omega) (by omega)
    calc
      E^(j-i) = E^(j-i)*E^n := by rw [he, mul_one]
      _ = E^j * E^(n-i) := by
        rw [← pow_add, ← pow_add, show j-i+n = j+(n-i) by omega]
      _ = 1 := by rw [← h, ← pow_add, Nat.add_sub_of_le (by omega : i ≤ n), he]
  let S := (Finset.range n).image (fun i => E^i)
  let T := (Finset.range n).image (fun i => G^i)
  have hc : S.card = (Finset.range n).card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj h
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact (distinct i j hlt hj' h).elim
    · exact heq
    · exact (distinct j i hgt hi' h.symm).elim
  have hm (k : ℕ) : G^k ∈ T := by
    apply Finset.mem_image.mpr
    refine ⟨k%n, Finset.mem_range.mpr (Nat.mod_lt k hn), ?_⟩
    calc
      G^(k%n) = G^(k%n)*(G^n)^(k/n) := by rw [hg, one_pow, mul_one]
      _ = G^k := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  have hst : S ⊆ T := by
    obtain ⟨k,hk⟩ := hE
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    rw [hk, ← pow_mul]
    exact hm _
  have heq : S = T := Finset.eq_of_subset_of_card_le hst (by
    rw [hc]
    exact Finset.card_image_le)
  obtain ⟨k,hk⟩ := hY
  have hy : Y ∈ S := by rw [heq, hk]; exact hm _
  obtain ⟨i,hi,hy'⟩ := Finset.mem_image.mp hy
  exact ⟨i,Finset.mem_range.mp hi,hy'.symm⟩

/-- If E has maximal period at a split prime, it generates the image
of the norm-one group, assuming cyclicity over the integers. -/
theorem orbit {A B C D : ℤ} (q : ℕ) (hq : q.Prime)
    (E Y : Tri A B C D) (he : E.norm = 1) (hy : Y.norm = 1)
    (hall : ∀ X : Tri A B C D, (q : Tri A B C D) ∣ X^q-X)
    (hord : ∀ i : ℕ, 0 < i → i < q-1 → ¬ (q : Tri A B C D) ∣ E^i-1)
    (hc : ∃ G : Tri A B C D, G.norm = 1 ∧ ∀ X : Tri A B C D,
      X.norm = 1 → ∃ i : ℕ, X = G^i ∨ X.adj = G^i) :
    ∃ i : ℕ, i < q-1 ∧ (q : Tri A B C D) ∣ Y - E^i := by
  let f := Ideal.Quotient.mk (Ideal.span {(q : Tri A B C D)})
  have htwo := hq.two_le
  obtain ⟨G,hg,hgen⟩ := hc
  have hpow (X : Tri A B C D) (hn : X.norm = 1) : f X ^ (q-1) = 1 := by
    have hp := powFrob q hq hall X (by
      rw [hn]
      exact (Nat.prime_iff_prime_int.mp hq).not_dvd_one)
    rw [residue_eq, map_pow, map_one] at hp
    exact hp
  have hgen' (X : Tri A B C D) (hn : X.norm = 1) : ∃ k : ℕ, f X = (f G)^k := by
    obtain ⟨i,hi|hi⟩ := hgen X hn
    · exact ⟨i, by rw [hi, map_pow]⟩
    · have hprod : f X * f X.adj = 1 := by rw [← map_mul, mul_adj, hn, Int.cast_one, map_one]
      refine ⟨i*(q-2), ?_⟩
      calc
        f X = f X * (f X * f X.adj)^(q-2) := by rw [hprod, one_pow, mul_one]
        _ = f X ^ (q-1) * (f X.adj)^(q-2) := by
          rw [mul_pow, ← mul_assoc, ← pow_succ', show q-2+1 = q-1 by omega]
        _ = _ := by rw [hpow X hn, one_mul, hi, map_pow, pow_mul]
  have ho : ∀ i : ℕ, 0 < i → i < q-1 → f E ^ i ≠ 1 := by
    intro i hi hil heq
    apply hord i hi hil
    rw [residue_eq, map_pow, map_one]
    exact heq
  obtain ⟨i,hlt,hi⟩ := cycle_cover (n := q-1) (by omega) (f E) (f G) (f Y)
      (hpow E he) (hpow G hg) ho (hgen' E he) (hgen' Y hy)
  refine ⟨i,hlt,?_⟩
  rw [residue_eq, map_pow]
  exact hi

end Pos.Tri

namespace Pos.Tri

variable {A B C D : ℤ}

def OrbitData (a : ℤ) (q t : ℕ) (E W : Tri A B C D) : Prop :=
  ((q : Tri A B C D) ∣ th^q-th) ∧
  ((q : Tri A B C D) ∣ et^q-et) ∧
  (a=1 → ¬ (q : ℤ)^2 ∣ (E^(q-1)).z) ∧
  (∀ i : ℕ, 0 < i → i < q-1 → ¬ (q : Tri A B C D) ∣ E^i-1) ∧
  (∀ i : ℕ, i < q-1 →
    if t=1 then ((q:ℤ) ∣ (W*E^i).z → a=1 ∧ i=0)
    else ¬ (q:Tri A B C D) ∣ (W*E^i)^((q-1)/3)-1)

private def orbRes (q : ℕ) (X : Tri A B C D) : Tri A B C D :=
  ⟨X.x % q,X.y % q,X.z % q⟩

private theorem orb_dvd (q : ℕ) (X : Tri A B C D) :
    (q : Tri A B C D) ∣ X - orbRes q X := by
  refine ⟨⟨X.x/q, X.y/q, X.z/q⟩, ?_⟩
  apply ext <;> simp [orbRes]
  · linear_combination -(Int.emod_add_mul_ediv X.x q)
  · linear_combination -(Int.emod_add_mul_ediv X.y q)
  · linear_combination -(Int.emod_add_mul_ediv X.z q)

private theorem orb_zero {q : ℕ} {X : Tri A B C D}
    (h : (q : Tri A B C D) ∣ X) : orbRes q X = 0 := by
  obtain ⟨Y,rfl⟩ := h
  apply ext <;> simp [orbRes]

/-- Precompute the fixed power of E before enumerating i. -/
private theorem orb_power {q i k : ℕ} {W E : Tri A B C D}
    (h : (q : Tri A B C D) ∣ (W*E^i)^k-1) :
    orbRes q (W^k*(orbRes q (E^k))^i-1) = 0 := by
  apply orb_zero
  rw [mul_pow, ← pow_mul, mul_comm i k, pow_mul] at h
  have hd := dvd_trans (orb_dvd q (E^k)) (sub_dvd_pow_sub_pow _ _ i)
  have he := dvd_sub h (dvd_mul_of_dvd_right hd (W^k))
  rw [mul_sub, sub_sub_sub_cancel_left] at he
  exact he

private def orbTest (a : ℤ) (q t : ℕ) (E W : Tri A B C D) : Bool :=
  decide (orbRes q (th^q : Tri A B C D) = th ∧
    orbRes q (et^q : Tri A B C D) = et ∧
    (a=1 → ¬ (q:ℤ)^2 ∣ (E^(q-1)).z) ∧
    ∀ i : Fin (q-1), (0 < i.val → orbRes q (E^i.val-1) ≠ 0) ∧
      (if t=1 then ((q:ℤ) ∣ (W*E^i.val).z → a=1 ∧ i.val=0)
       else orbRes q (W^((q-1)/3)*(orbRes q (E^((q-1)/3)))^i.val-1) ≠ 0))

private theorem orb_certify {a : ℤ} {q t : ℕ} {E W : Tri A B C D}
    (hc : orbTest a q t E W = true) : OrbitData a q t E W := by
  simp only [orbTest, decide_eq_true_eq] at hc
  obtain ⟨ht, he, hz, hp⟩ := hc
  refine ⟨?_, ?_, hz, ?_, ?_⟩
  · simpa only [ht] using orb_dvd q (th^q : Tri A B C D)
  · simpa only [he] using orb_dvd q (et^q : Tri A B C D)
  · exact fun i hi hl hd => (hp ⟨i,hl⟩).1 hi (orb_zero hd)
  · intro i hi
    have hu := (hp ⟨i,hi⟩).2
    split <;> rename_i h
    · rw [if_pos h] at hu
      exact hu
    · rw [if_neg h] at hu
      exact fun hd => hu (orb_power hd)

theorem tc100 : OrbitData 1 233 1
    (⟨112,-11,-21⟩ : Tri 1 0 3 (-6)) ⟨1,0,0⟩ :=
  orb_certify (by decide +kernel)

theorem tc820 : OrbitData 1 137 1
    (⟨-104,7,11⟩ : Tri 1 0 3 (-18)) ⟨1,0,0⟩ :=
  orb_certify (by decide +kernel)

theorem tc1020 : OrbitData 2 23 1
    (⟨110968713,-291578230,101967472⟩ : Tri 2 0 3 (-10)) ⟨-332,-7,50⟩ :=
  orb_certify (by decide +kernel)

theorem tc1100 : OrbitData 2 109 1
    (⟨1540433809,295463686,-31700443⟩ : Tri 2 3 0 10) ⟨25349454,-14377705,6037110⟩ :=
  orb_certify (by decide +kernel)

theorem tc1220 : OrbitData 1 233 1
    (⟨238,-145,13⟩ : Tri 1 0 3 (-22)) ⟨1,0,0⟩ :=
  orb_certify (by decide +kernel)

theorem tc1300 : OrbitData 3 97 1
    (⟨26497796017,2457012656,945763451⟩ : Tri 3 3 (-78) 130) ⟨1487745,-94288,15063⟩ :=
  orb_certify (by decide +kernel)

theorem tc1340 : OrbitData 1 11 1
    (⟨-22091,6490,1288⟩ : Tri 1 0 15 (-6)) ⟨1,0,0⟩ :=
  orb_certify (by decide +kernel)

theorem tc2060 : OrbitData 1 157 1
    (⟨10475,-1394,-2222⟩ : Tri 3 0 5 2) ⟨1,0,0⟩ :=
  orb_certify (by decide +kernel)

theorem tc2260 : OrbitData 1 53 1
    (⟨414354182620,-169927785221,5497044139⟩ : Tri 1 0 3 (-30)) ⟨1,0,0⟩ :=
  orb_certify (by decide +kernel)

theorem tc2460 : OrbitData 1 47 1
    (⟨8815692756,410734147,-494672449⟩ : Tri 1 0 15 22) ⟨1,0,0⟩ :=
  orb_certify (by decide +kernel)

theorem tc2540 : OrbitData 2 163 9
    (⟨9,-2,0⟩ : Tri 2 0 (-3) (-16)) ⟨0,16,0⟩ :=
  orb_certify (by decide +kernel)

theorem tc2541 : OrbitData 2 7 3
    (⟨23851,1810,-2670⟩ : Tri 2 3 (-24) (-51)) ⟨67396,6521,1778⟩ :=
  orb_certify (by decide +kernel)

theorem tc2543 : OrbitData 2 19 3
    (⟨2499,-916,-150⟩ : Tri 2 0 15 (-2)) ⟨0,2,0⟩ :=
  orb_certify (by decide +kernel)

theorem tc2900 : OrbitData 1 89 1
    (⟨-439560121314220,207471287190249,-14550801209245⟩ : Tri 1 0 3 (-34)) ⟨1,0,0⟩ :=
  orb_certify (by decide +kernel)

theorem tc3220 : OrbitData 2 167 1
    (⟨-50707,-9537,36706⟩ : Tri 6 0 (-1) (-2)) ⟨14,3,4⟩ :=
  orb_certify (by decide +kernel)

theorem tc3261 : OrbitData 2 97 3
    (⟨-359,-42,-15⟩ : Tri 2 3 (-60) 102) ⟨40,5,2⟩ :=
  orb_certify (by decide +kernel)

theorem tc3263 : OrbitData 2 181 3
    (⟨10939,-3691,1896⟩ : Tri 2 0 (-15) (-24)) ⟨40,-6,0⟩ :=
  orb_certify (by decide +kernel)

end Pos.Tri

namespace Pos.Tri
variable {A B C D : ℤ}

private theorem mod_power {q : ℕ} {X Y : Tri A B C D} (h : (q : Tri A B C D) ∣ X-Y)
    (n : ℕ) : (q : Tri A B C D) ∣ X^n-Y^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hv := dvd_add (dvd_mul_of_dvd_left ih X) (dvd_mul_of_dvd_right h (Y^n))
    convert hv using 1
    ring

private theorem notHigher {q t : ℕ} {X V : Tri A B C D}
    (ht : 3 ∣ t) (h3 : 3 ∣ q-1) (hx : (q : Tri A B C D) ∣ X^(q-1)-1)
    (h : (q : Tri A B C D) ∣ X^t-V) :
    (q : Tri A B C D) ∣ V^((q-1)/3)-1 := by
  obtain ⟨v,hv⟩ := ht
  have he : t*((q-1)/3)=(q-1)*v := by
    rw [hv, mul_comm 3, mul_assoc, Nat.mul_div_cancel' h3,mul_comm]
  have hi := mod_power h ((q-1)/3)
  rw [← pow_mul,he,pow_mul] at hi
  simpa only [one_pow, sub_sub_sub_cancel_left] using dvd_sub (mod_power hx v) hi

theorem solve (a c d : ℤ) (ha : 0 < a) (hc : A*C=a*c) (hd : A^2*D=a^2*d)
    (hA : 0 < A) (hΔ : discr A B C D < 0)
    (hn : ∀ X : Tri A B C D, X.norm=0 → X=0)
    (q t : ℕ) (E W : Tri A B C D) (hq : q.Prime) (hq5 : 5 ≤ q)
    (haq : ¬ (q : ℤ) ∣ a^2)
    (ht : t=1 ∨ (3 ∣ t ∧ 3 ∣ q-1))
    (hm : a=1 → W=1)
    (he : E.norm=1) (hw : W.norm=a^(2*t))
    (hv : ∀ i : ℕ, i ≤ t → W ∣ (a:Tri A B C D)^(t-i)*th^i)
    (hdata : OrbitData a q t E W) : Thue a B c d := by
  intro R S h
  obtain ⟨hx,Y,hy,hxy⟩ := base a c d ha hc hd R S h t W hw hv
  let X : Tri A B C D := ⟨a*R,-S,0⟩
  change X.norm = a^2 at hx
  change W*Y=X^t at hxy
  obtain ⟨h1,h2,hz,hord,htest⟩ := hdata
  have hall := frob q hq h1 h2
  have hcy : HasCyclic A B C D := cyclic hA hΔ hn
  obtain ⟨i,hi,hu⟩ := orbit q hq E Y he hy hall hord
    (hcy (fun J => J.norm=1) norm_one
      (by intros J K hj hk; rw [norm_mul,hj,hk,one_mul])
      (by intros J hj; rw [norm_adj,hj,one_pow]) (by intros J hj; exact hj))
  have hi' := htest i hi
  have ho : (q : Tri A B C D) ∣ X^t-W*E^i := by
    rw [← hxy, ← mul_sub]
    exact dvd_mul_of_dvd_right hu W
  by_cases ht1 : t=1
  · rw [if_pos ht1] at hi'
    rw [ht1,pow_one] at hxy ho
    obtain ⟨ha',hi0⟩ := hi' (by
      obtain ⟨k,hk⟩ := ho
      have hh := congrArg Tri.z hk
      rw [z_sub, show X.z = 0 from rfl, z_mul (q : Tri A B C D) k] at hh
      simp only [x_natCast,y_natCast,z_natCast,mul_zero,zero_mul,add_zero] at hh
      exact ⟨-k.z,by linear_combination -hh⟩)
    rw [hi0,pow_zero] at hu
    rw [hm ha',one_mul] at hxy
    subst Y
    have hu' := powFrob q hq hall E (by rw [he]; intro hdiv; have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hdiv; omega)
    have hfin := finalLift hcy q hq hq5 (E^(q-1)) X (by simp [he]) hy hu' hu (hz ha') rfl
    replace hfin := And.intro (congrArg Tri.x hfin) (congrArg Tri.y hfin)
    simp [X,ha'] at hfin
    exact ⟨ha',by tauto⟩
  · rw [if_neg ht1] at hi'
    obtain ⟨ht3,hq3⟩ := ht.resolve_left ht1
    exact False.elim (hi' (notHigher ht3 hq3 (powFrob q hq hall X (by rwa [hx])) ho))
end Pos.Tri

namespace Pos.Tri

set_option maxRecDepth 8192 in
theorem solve100 : Thue 1 0 3 (-6) :=
  solve 1 3 (-6) (by decide) (by decide) (by decide)
    (by decide) (by decide) no_zero_100 233 1 ⟨112,-11,-21⟩ ⟨1,0,0⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dvds_100 tc100

set_option maxRecDepth 8192 in
theorem solve820 : Thue 1 0 3 (-18) :=
  solve 1 3 (-18) (by decide) (by decide) (by decide)
    (by decide) (by decide) no_zero_820 137 1 ⟨-104,7,11⟩ ⟨1,0,0⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dvds_820 tc820

set_option maxRecDepth 8192 in
theorem solve1020 : Thue 2 0 3 (-10) :=
  solve 2 3 (-10) (by decide) (by decide) (by decide)
    (by decide) (by decide) no_zero_1020 23 1 ⟨110968713,-291578230,101967472⟩ ⟨-332,-7,50⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dvds_1020 tc1020

set_option maxRecDepth 8192 in
theorem solve1100 : Thue 2 3 0 10 :=
  solve 2 0 10 (by decide) (by decide) (by decide)
    (by decide) (by decide) no_zero_1100 109 1 ⟨1540433809,295463686,-31700443⟩ ⟨25349454,-14377705,6037110⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dvds_1100 tc1100

set_option maxRecDepth 8192 in
theorem solve1220 : Thue 1 0 3 (-22) :=
  solve 1 3 (-22) (by decide) (by decide) (by decide)
    (by decide) (by decide) no_zero_1220 233 1 ⟨238,-145,13⟩ ⟨1,0,0⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dvds_1220 tc1220

set_option maxRecDepth 8192 in
theorem solve1300 : Thue 3 3 (-78) 130 :=
  solve 3 (-78) 130 (by decide) (by decide) (by decide)
    (by decide) (by decide) no_zero_1300 97 1 ⟨26497796017,2457012656,945763451⟩ ⟨1487745,-94288,15063⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dvds_1300 tc1300

set_option maxRecDepth 8192 in
theorem solve1340 : Thue 1 0 15 (-6) :=
  solve 1 15 (-6) (by decide) (by decide) (by decide)
    (by decide) (by decide) no_zero_1340 11 1 ⟨-22091,6490,1288⟩ ⟨1,0,0⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dvds_1340 tc1340

set_option maxRecDepth 8192 in
theorem solve2060 : Thue 1 0 15 18 :=
  solve 1 15 18 (by decide) (by decide) (by decide)
    (by decide) (by decide) no_zero_2060 157 1 ⟨10475,-1394,-2222⟩ ⟨1,0,0⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dvds_2060 tc2060

set_option maxRecDepth 8192 in
theorem solve2260 : Thue 1 0 3 (-30) :=
  solve 1 3 (-30) (by decide) (by decide) (by decide)
    (by decide) (by decide) no_zero_2260 53 1 ⟨414354182620,-169927785221,5497044139⟩ ⟨1,0,0⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dvds_2260 tc2260

set_option maxRecDepth 8192 in
theorem solve2460 : Thue 1 0 15 22 :=
  solve 1 15 22 (by decide) (by decide) (by decide)
    (by decide) (by decide) no_zero_2460 47 1 ⟨8815692756,410734147,-494672449⟩ ⟨1,0,0⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dvds_2460 tc2460

set_option maxRecDepth 8192 in
theorem solve2540 : Thue 2 0 (-3) (-16) :=
  solve 2 (-3) (-16) (by decide) (by decide) (by decide)
    (by decide) (by decide) no_zero_2540 163 9 ⟨9,-2,0⟩ ⟨0,16,0⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dvds_2540 tc2540

set_option maxRecDepth 8192 in
theorem solve2541 : Thue 2 3 (-24) (-51) :=
  solve 2 (-24) (-51) (by decide) (by decide) (by decide)
    (by decide) (by decide) no_zero_2541 7 3 ⟨23851,1810,-2670⟩ ⟨67396,6521,1778⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dvds_2541 tc2541

set_option maxRecDepth 8192 in
theorem solve2543 : Thue 2 0 15 (-2) :=
  solve 2 15 (-2) (by decide) (by decide) (by decide)
    (by decide) (by decide) no_zero_2543 19 3 ⟨2499,-916,-150⟩ ⟨0,2,0⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dvds_2543 tc2543

set_option maxRecDepth 8192 in
theorem solve2900 : Thue 1 0 3 (-34) :=
  solve 1 3 (-34) (by decide) (by decide) (by decide)
    (by decide) (by decide) no_zero_2900 89 1 ⟨-439560121314220,207471287190249,-14550801209245⟩ ⟨1,0,0⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dvds_2900 tc2900

set_option maxRecDepth 8192 in
theorem solve3220 : Thue 2 0 (-3) (-18) :=
  solve 2 (-3) (-18) (by decide) (by decide) (by decide)
    (by decide) (by decide) no_zero_3220 167 1 ⟨-50707,-9537,36706⟩ ⟨14,3,4⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dvds_3220 tc3220

set_option maxRecDepth 8192 in
theorem solve3261 : Thue 2 3 (-60) 102 :=
  solve 2 (-60) 102 (by decide) (by decide) (by decide)
    (by decide) (by decide) no_zero_3261 97 3 ⟨-359,-42,-15⟩ ⟨40,5,2⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dvds_3261 tc3261

set_option maxRecDepth 8192 in
theorem solve3263 : Thue 2 0 (-15) (-24) :=
  solve 2 (-15) (-24) (by decide) (by decide) (by decide)
    (by decide) (by decide) no_zero_3263 181 3 ⟨10939,-3691,1896⟩ ⟨40,-6,0⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dvds_3263 tc3263

end Pos.Tri

open Pos.Tri
theorem A074980asm.h2_sol : OMA.R_oeis_a074980_R2.H2 :=
  Pos.close
    solve100 solve820 solve1020 solve1100 solve1220
    solve1300 solve1340 solve2060 solve2260 solve2460
    solve2540 solve2541 solve2543 solve2900 solve3220
    solve3261 solve3263

end


section
/-!
# A074980, negative Mordell curves

The tables of Gebel, Pethő and Zimmer and of Bennett and Ghadermarzi
cover this range. Here we give a direct descent with bounded integer tests.

For z³ = y² + x choose j = ky + sz in a small box. Put δ² = -x.
Then (j+kδ)³ = (y+δ)(a+bδ) and the norm of the last factor is d³,
where 1 ≤ d ≤ (256+x)/16. A test modulo nine and two divisibility
tests force a+bδ to be a cube in the order generated by √(-g), x=h²g.
The imaginary coefficient of the resulting rational cube gives a
fraction m/n with m dividing h and 1 ≤ n ≤ d. This fixes z.
-/

namespace Neg

/-- The box of possible pairs contains more than z points. -/
private theorem box (z : ℤ) (hz : 0 < z) :
    ∃ m n : ℤ, 0 ≤ m ∧ 0 ≤ n ∧ m^2 ≤ 16*z ∧ 16*n^2 ≤ z ∧ z < (m+1)*(n+1) := by
  let m : ℤ := ((16*z).toNat.sqrt : ℤ)
  let n : ℤ := m / 16
  have hm : 0 ≤ m := by unfold m; positivity
  have hn : 0 ≤ n := by omega
  have hm1 : m^2 ≤ 16*z := by
    calc
      m^2 ≤ ((16*z).toNat : ℤ) := by
        unfold m
        exact_mod_cast Nat.sqrt_le' (16*z).toNat
      _ = 16*z := Int.toNat_of_nonneg (by positivity)
  have hm2 : 16*z < (m+1)^2 := by
    calc
      16*z = ((16*z).toNat : ℤ) := (Int.toNat_of_nonneg (by positivity)).symm
      _ < (m+1)^2 := by
        unfold m
        exact_mod_cast Nat.lt_succ_sqrt' (16*z).toNat
  refine ⟨m, n, hm, hn, hm1, ?_, ?_⟩
  · have h : (16*n)^2 ≤ m^2 := sq_le_sq' (by omega) (by omega)
    linarith only [hm1, h]
  · have h := mul_le_mul_of_nonneg_left (show m+1 ≤ 16*(n+1) by omega)
      (show 0 ≤ m+1 by omega)
    linarith only [hm2, h]

/-- A collision modulo z gives j = ky + sz with both j and k small. -/
private theorem collision (y z : ℤ) (hz : 0 < z) :
    ∃ k s : ℤ, ((k*y+s*z) ≠ 0 ∨ k ≠ 0) ∧ (k*y+s*z)^2 ≤ 16*z ∧ 16*k^2 ≤ z := by
  obtain ⟨m, n, hm, hn, hm1, hn1, hc⟩ := box z hz
  let S := Finset.Icc 0 m ×ˢ Finset.Icc 0 n
  let T := Finset.Ico 0 z
  let f : ℤ × ℤ → ℤ := fun t => (t.1-t.2*y)%z
  have hcard : T.card < S.card := by
    simp only [S, T, Finset.card_product, Int.card_Icc, Int.card_Ico, sub_zero]
    rw [← Int.ofNat_lt, Nat.cast_mul, Int.toNat_of_nonneg hz.le,
      Int.toNat_of_nonneg (show 0 ≤ m+1 by omega), Int.toNat_of_nonneg (show 0 ≤ n+1 by omega)]
    exact hc
  have hf : Set.MapsTo f (↑S) (↑T) := by
    intro t _
    exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hz.ne', Int.emod_lt_of_pos _ hz⟩
  obtain ⟨p, hp, q, hq, hpq, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hf
  simp only [S, Finset.mem_product, Finset.mem_Icc] at hp hq
  have he' : (p.1-p.2*y) ≡ (q.1-q.2*y) [ZMOD z] := he
  obtain ⟨s, hs⟩ := Int.modEq_iff_dvd.mp he'
  have hj : (q.2-p.2)*y + s*z = q.1-p.1 := by linear_combination -hs
  refine ⟨q.2-p.2, s, ?_⟩
  rw [hj]
  refine ⟨?_, le_trans (sq_le_sq' (by omega) (by omega)) hm1,
    le_trans (mul_le_mul_of_nonneg_left (sq_le_sq' (by omega) (by omega)) (by decide)) hn1⟩
  by_contra! h
  exact hpq (Prod.ext (by omega) (by omega))

theorem start (x y z : ℤ) (hx : 0 < x) (hz : 0 < z) (he : y^2+x=z^3) :
    ∃ k s d a b : ℤ, 1 ≤ d ∧ 16*d ≤ 256+x ∧ a^2+x*b^2=d^3 ∧
      d=k^2*z^2+2*y*k*s+s^2*z ∧
      a=(y^2-x)*k^3+3*k^2*s*z*y+3*k*s^2*z^2+s^3*y ∧
      b=2*y*k^3+3*k^2*s*z-s^3 ∧
      (k*y+s*z)^2+x*k^2=d*z ∧
      (k*y+s*z)^3-3*x*(k*y+s*z)*k^2=y*a-x*b ∧
      3*(k*y+s*z)^2*k-x*k^3=a+y*b := by
  obtain ⟨k, s, hne, hj, hk⟩ := collision y z hz
  let j := k*y+s*z
  let d := k^2*z^2+2*y*k*s+s^2*z
  let a := (y^2-x)*k^3+3*k^2*s*z*y+3*k*s^2*z^2+s^3*y
  let b := 2*y*k^3+3*k^2*s*z-s^3
  have hd : j^2+x*k^2=d*z := by
    unfold j d
    linear_combination k^2 * he
  have ha : j^3-3*x*j*k^2=y*a-x*b := by
    unfold j a b
    linear_combination -s^3 * he
  have hb : 3*j^2*k-x*k^3=a+y*b := by
    unfold j a b
    ring
  refine ⟨k, s, d, a, b, ?_, ?_, ?_, rfl, rfl, rfl, hd, ha, hb⟩
  · have hpos : 0 < d*z := by
      rw [← hd]
      change j ≠ 0 ∨ k ≠ 0 at hne
      rcases hne with h | h <;> positivity
    have := lt_of_mul_lt_mul_right (show 0*z < d*z by simpa using hpos) hz.le
    omega
  · apply le_of_mul_le_mul_right _ hz
    change j^2 ≤ 16*z at hj
    linarith only [hd, hj, mul_le_mul_of_nonneg_left hk hx.le]
  · apply mul_right_cancel₀ (show z^3 ≠ 0 by positivity)
    calc
      (a^2+x*b^2)*z^3 = (y*a-x*b)^2+x*(a+y*b)^2 := by rw [← he]; ring
      _ = (j^2+x*k^2)^3 := by rw [← ha, ← hb]; ring
      _ = d^3*z^3 := by rw [hd, mul_pow]

end Neg

namespace Neg

/-- Modulo nine obstruction for the signed multiplier coefficients. -/
def localOK (x A B : ℕ) : Bool :=
  !(x%9 == 2 || x%9 == 3 || x%9 == 4) ||
    A%9 == 0 || B%9 == 0 || B%9 == 1 || B%9 == 8

private theorem residue_table : ∀ Y Z : Fin 9,
    let y := (Y.val : ℤ)
    let z := (Z.val : ℤ)
    let x := z^3-y^2
    (x%9 = 2 ∨ x%9 = 3 ∨ x%9 = 4) →
    ∀ K S : Fin 9,
      let k := (K.val : ℤ)
      let s := (S.val : ℤ)
      let a := (y^2-x)*k^3+3*k^2*s*z*y+3*k*s^2*z^2+s^3*y
      let b := 2*y*k^3+3*k^2*s*z-s^3
      a%9 = 0 ∨ b%9 = 0 ∨ b%9 = 1 ∨ b%9 = 8 := by
  decide +kernel

private def residue9 (z : ℤ) : Fin 9 :=
  ⟨(z%9).toNat, by omega⟩

private theorem residue9_eq (z : ℤ) : ((residue9 z).val : ℤ) ≡ z [ZMOD 9] := by
  dsimp [residue9]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  exact Int.mod_modEq z 9

private theorem abs_ok {x a b : ℤ} (hx : 0 < x)
    (h : (x%9=2 ∨ x%9=3 ∨ x%9=4) →
       a%9=0 ∨ b%9=0 ∨ b%9=1 ∨ b%9=8) :
    localOK x.natAbs a.natAbs b.natAbs = true := by
  simp [localOK]
  omega

theorem locally (x y z k s a b : ℤ) (hx : 0 < x)
    (he : y^2+x=z^3)
    (ha : a=(y^2-x)*k^3+3*k^2*s*z*y+3*k*s^2*z^2+s^3*y)
    (hb : b=2*y*k^3+3*k^2*s*z-s^3) :
    localOK x.natAbs a.natAbs b.natAbs = true := by
  let Y : ℤ := (residue9 y).val
  let Z : ℤ := (residue9 z).val
  let K : ℤ := (residue9 k).val
  let S : ℤ := (residue9 s).val
  have hy : Y ≡ y [ZMOD 9] := residue9_eq y
  have hz : Z ≡ z [ZMOD 9] := residue9_eq z
  have hk : K ≡ k [ZMOD 9] := residue9_eq k
  have hs : S ≡ s [ZMOD 9] := residue9_eq s
  have hx' : Z^3-Y^2 ≡ x [ZMOD 9] := by
    rw [show x=z^3-y^2 by omega]
    gcongr
  have ha' : (Y^2-(Z^3-Y^2))*K^3+3*K^2*S*Z*Y+3*K*S^2*Z^2+S^3*Y ≡ a [ZMOD 9] := by
    rw [ha]
    gcongr
  have hb' : 2*Y*K^3+3*K^2*S*Z-S^3 ≡ b [ZMOD 9] := by
    rw [hb]
    gcongr
  apply abs_ok hx
  rw [← hx'.eq, ← ha'.eq, ← hb'.eq]
  intro hc
  exact residue_table (residue9 y) (residue9 z) hc (residue9 k) (residue9 s)

end Neg

namespace Neg

/-- At odd primes away from x the algebra with square root of -x
is reduced. Thus a vanishing cubic multiplier forces the linear
multiplier to vanish and contributes a square to d. -/
def ramOK (p x d a b : ℕ) : Bool :=
  x % p == 0 || a % p != 0 || b % p != 0 || d % (p*p) == 0

private theorem lin_zero {p : ℕ} [Fact p.Prime] (hp : (8 : ZMod p) ≠ 0)
    {x j k : ZMod p} (hx : x ≠ 0)
    (h₁ : j^3-3*x*j*k^2 = 0) (h₂ : 3*j^2*k-x*k^3 = 0) : k = 0 := by
  by_contra hk
  have t : 3*j^2-x*k^2 = 0 := (mul_eq_zero.mp (show (3*j^2-x*k^2)*k = 0 by
    linear_combination h₂)).resolve_right hk
  have a : (8 : ZMod p)*j^3 = 0 := by linear_combination 3*j*t - h₁
  have b : j = 0 := by simpa using (mul_eq_zero.mp a).resolve_left hp
  simp [b, hx, hk] at t

theorem ram (p : ℕ) [Fact p.Prime] (hp : (8 : ZMod p) ≠ 0)
    (x y z k s d a b : ℤ)
    (hd : d=k^2*z^2+2*y*k*s+s^2*z)
    (hb : b=2*y*k^3+3*k^2*s*z-s^3)
    (h₁ : (k*y+s*z)^3-3*x*(k*y+s*z)*k^2=y*a-x*b)
    (h₂ : 3*(k*y+s*z)^2*k-x*k^3=a+y*b) :
    ramOK p x.natAbs d.natAbs a.natAbs b.natAbs = true := by
  simp only [ramOK, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, ← Nat.dvd_iff_mod_eq_zero]
  have dvd (a : ℤ) : p ∣ a.natAbs ↔ (a : ZMod p) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.natAbs_dvd_natAbs]
    simp
  rw [dvd, dvd, dvd]
  by_cases hx : (x : ZMod p) = 0
  · exact .inl (.inl (.inl hx))
  by_cases ha : (a : ZMod p) = 0
  · by_cases hb' : (b : ZMod p) = 0
    · right
      have t := congrArg (Int.cast : ℤ → ZMod p) h₁
      have u := congrArg (Int.cast : ℤ → ZMod p) h₂
      have w := congrArg (Int.cast : ℤ → ZMod p) hb
      push_cast at t u w
      rw [ha,hb'] at t u
      simp only [mul_zero, sub_zero, add_zero] at t u
      have hk := lin_zero hp hx t u
      have hs : (s : ZMod p) = 0 := by simpa [hb',hk] using w
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hk hs
      obtain ⟨K,rfl⟩ := hk
      obtain ⟨S,rfl⟩ := hs
      suffices (p : ℤ)*p ∣ d by simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr this
      exact ⟨K^2*z^2+2*y*K*S+S^2*z, by rw [hd]; ring⟩
    · exact .inl (.inr hb')
  · exact .inl (.inl (.inr ha))

end Neg

namespace Neg

/-- Cancel the common cube by writing S/d in lowest terms. -/
private theorem reduceFraction (h g z S d : ℤ)
    (hd : 1 ≤ d) (hS : S ≠ 0) (he : S * (3 * d^2 * z - 4 * g * S^2) = h * d^3) :
    ∃ m n : ℤ, m ∣ h ∧ 1 ≤ n ∧ n ≤ d ∧ m * (3 * n^2 * z - 4 * g * m^2) = h * n^3 := by
  let G : ℤ := S.gcd d
  let m := S / G
  let n := d / G
  have hg := Int.gcd_pos_of_ne_zero_left d hS
  have hg' : 0 < G := by unfold G; exact_mod_cast hg
  have hm : G * m = S := Int.mul_ediv_cancel' (Int.gcd_dvd_left S d)
  have hn : G * n = d := Int.mul_ediv_cancel' (Int.gcd_dvd_right S d)
  have hn' : 0 < n := by
    by_contra! hle
    have := mul_nonpos_of_nonneg_of_nonpos hg'.le hle
    omega
  have hnd : n ≤ d := by
    have := mul_le_mul_of_nonneg_right (show 1 ≤ G by omega) hn'.le
    rw [one_mul, hn] at this
    exact this
  have hc : IsCoprime m n :=
    Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd hg)
  have hred : m * (3 * n^2 * z - 4 * g * m^2) = h * n^3 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hg'.ne')
    rw [← hm, ← hn] at he
    linear_combination he
  refine ⟨m, n, ?_, by omega, hnd, hred⟩
  exact hc.pow_right.dvd_of_dvd_mul_right (show m ∣ h * n^3 from ⟨_, hred.symm⟩)

/-- The imaginary coordinate of the cube of (j+hkτ)(u−vτ), with τ² = −g,
gives the cubic identity for its imaginary coordinate S. -/
theorem finish (x h g y z j k d a b u v : ℤ) (hh : 0 < h) (hd : 1 ≤ d)
    (hx : x=h^2*g) (hn : j^2+x*k^2=d*z) (ha : j^3-3*x*j*k^2=y*a-x*b)
    (hb : 3*j^2*k-x*k^3=a+y*b) (hd' : u^2+g*v^2=d)
    (ha' : u*(u^2-3*g*v^2)=a) (hb' : v*(3*u^2-g*v^2)=h*b) :
    ∃ m n : ℤ, m ∣ h ∧ 1 ≤ n ∧ n ≤ d ∧ m*(3*n^2*z-4*g*m^2)=h*n^3 := by
  have hd2 : d^2 * z = (j^2+x*k^2) * (u^2+g*v^2) := by
    rw [hn, hd']
    ring
  have hc : a^2 + x*b^2 = d^3 := by
    rw [hx, show h^2*g*b^2 = g*(h*b)^2 by ring, ← ha', ← hb', ← hd']
    ring
  let S := h*k*u-j*v
  have he : S * (3 * d^2 * z - 4 * g * S^2) = h * d^3 := calc
    _ = h*(3*j^2*k-x*k^3)*(u*(u^2-3*g*v^2)) -
        (j^3-3*x*j*k^2)*(v*(3*u^2-g*v^2)) := by
      rw [mul_assoc 3 (d^2) z, hd2, hx]
      unfold S
      ring
    _ = h * (a^2 + x*b^2) := by
      rw [ha, hb, ha', hb']
      ring
    _ = _ := by rw [hc]
  have hs : S ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at he
    exact (mul_ne_zero hh.ne' (pow_ne_zero 3 (by omega : d ≠ 0))) he.symm
  exact reduceFraction h g z S d hd hs he

end Neg

namespace Neg
private def allLt (m : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec true (fun j rest => f j && rest) m

private theorem allLt_spec {m : ℕ} {f : ℕ → Bool}
    (h : allLt m f = true) {j : ℕ} (hj : j < m) : f j = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    change (f m && allLt m f) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hl, hr⟩ := h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | lt
    · exact hl
    · exact ih hr lt

private def anyLt (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec false (fun i r => f i || r) n

private theorem any_spec {n : ℕ} {f : ℕ → Bool}
    (h : anyLt n f = true) : ∃ i : ℕ, f i = true := by
  induction n with
  | zero => exact Bool.false_ne_true h |>.elim
  | succ n ih =>
    change (f n || anyLt n f) = true at h
    rw [Bool.or_eq_true] at h
    exact h.elim (fun t => ⟨n,t⟩) ih

/-- Look for the coordinates of a cube root. The cutoffs only
limit only the witness search. -/
private def cube (g h d A B : ℕ) : Bool :=
  anyLt 7 fun u => anyLt 5 fun v =>
    u^2+g*v^2 == d &&
    ((u : ℤ)*(u^2-3*(g : ℤ)*v^2)).natAbs == A &&
    ((v : ℤ)*(3*u^2-(g : ℤ)*v^2)).natAbs == h*B

private def enumD (x h g cap : ℕ) : Bool :=
  allLt (cap+1) fun d => allLt d fun B =>
    let T := d^3 - x*B^2
    let A := T.sqrt
    !(x*B^2 ≤ d^3) || A^2 != T || !(localOK x A B) ||
      !(ramOK 3 x d A B) || !(ramOK 5 x d A B) || cube g h d A B

private def checkZ (x g h : ℕ) (m n : ℤ) : Bool :=
  let v : ℤ := 4*(g : ℤ)*m^3+(h : ℤ)*n^3
  let w : ℤ := 3*m*n^2
  let z := v / w
  let r : ℤ := z^3-(x : ℤ)
  w*z != v || (((r.toNat.sqrt : ℕ) : ℤ)^2 != r)

private def enumMN (x h g cap : ℕ) : Bool :=
  allLt h fun i => allLt cap fun j =>
    checkZ x g h (i+1) (j+1) && checkZ x g h (-(i+1 : ℤ)) (j+1)

def check (x h g : ℕ) : Bool :=
  let cap := (256+x) / 16
  0 < h && cap < x && x == h^2*g && enumD x h g cap && enumMN x h g cap
end Neg

namespace Neg
private theorem cube_spec {g h d : ℕ} {a b : ℤ}
    (hc : cube g h d a.natAbs b.natAbs = true) :
    ∃ u v : ℤ, u^2+g*v^2=(d : ℤ) ∧ u*(u^2-3*(g : ℤ)*v^2)=a ∧
      v*(3*u^2-(g : ℤ)*v^2)=h*b := by
  obtain ⟨u,hu⟩ := any_spec hc
  obtain ⟨v,hv⟩ := any_spec hu
  simp only [Bool.and_eq_true,beq_iff_eq] at hv
  obtain ⟨⟨he,ha⟩,hb⟩ := hv
  have he' : (u : ℤ)^2+(g : ℤ)*v^2=(d : ℤ) := by exact_mod_cast he
  rw [← Int.natAbs_natCast h, ← Int.natAbs_mul] at hb
  rcases Int.natAbs_eq_natAbs_iff.mp ha with ha|ha <;>
    rcases Int.natAbs_eq_natAbs_iff.mp hb with hb|hb
  · exact ⟨u,v,he',ha,hb⟩
  · exact ⟨u,-(v : ℤ),by rw [neg_sq]; exact he',by rw [neg_sq]; exact ha,by rw [neg_mul,neg_sq,hb,neg_neg]⟩
  · exact ⟨-(u : ℤ),v,by rw [neg_sq]; exact he',by rw [neg_mul,neg_sq,ha,neg_neg],by rw [neg_sq]; exact hb⟩
  · exact ⟨-(u : ℤ),-(v : ℤ),by rw [neg_sq,neg_sq]; exact he',
      by rw [neg_mul,neg_sq,neg_sq,ha,neg_neg],by rw [neg_mul,neg_sq,neg_sq,hb,neg_neg]⟩
end Neg
namespace Neg

private theorem fromD {x h g cap : ℕ} (a b d : ℤ)
    (hc : enumD x h g cap = true) (hcap : cap < x)
    (h1 : 1 ≤ d) (h2 : d.natAbs ≤ cap)
    (ht : a^2+(x : ℤ)*b^2=d^3)
    (hl : localOK x a.natAbs b.natAbs = true)
    (hr : ramOK 3 x d.natAbs a.natAbs b.natAbs = true)
    (hr' : ramOK 5 x d.natAbs a.natAbs b.natAbs = true) :
    ∃ u v : ℤ, u^2+g*v^2=d ∧ u*(u^2-3*(g : ℤ)*v^2)=a ∧
      v*(3*u^2-(g : ℤ)*v^2)=h*b := by
  have hd : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg (by omega)
  have he : a.natAbs^2 + x*b.natAbs^2 = d.natAbs^3 := by
    zify
    rwa [sq_abs,sq_abs,abs_of_pos (show 0 < d by omega)]
  have hlt : b.natAbs < d.natAbs := by
    by_contra! h
    have hh := Nat.mul_le_mul_left x (Nat.pow_le_pow_left h 2)
    have hm := Nat.mul_lt_mul_of_pos_right (show d.natAbs < x by omega)
      (show 0 < d.natAbs^2 by have : 0 < d.natAbs := by omega
                              positivity)
    rw [show d.natAbs^3 = d.natAbs*d.natAbs^2 by ring] at he
    omega
  have hv := allLt_spec (allLt_spec hc (Nat.lt_succ_of_le h2)) hlt
  have ho : x*b.natAbs^2 ≤ d.natAbs^3 := by omega
  have hT : d.natAbs^3-x*b.natAbs^2 = a.natAbs^2 := by omega
  simp [ho,hT,Nat.sqrt_eq',hl,hr,hr'] at hv
  simpa only [hd] using cube_spec (a := a) (b := b) hv

private theorem checkZ_no {x g h : ℕ} {m n z y : ℤ} (hm : m ≠ 0) (hn : 1 ≤ n)
    (he : y^2+x=z^3) (hz : m*(3*n^2*z-4*(g : ℤ)*m^2)=h*n^3)
    (ht : checkZ x g h m n = true) : False := by
  have hn' : 0 < n := by omega
  have hw : 3*m*n^2 ≠ 0 := by positivity
  have hv : 4*(g : ℤ)*m^3+(h : ℤ)*n^3 = 3*m*n^2*z := by linear_combination -hz
  have hs : (y^2).toNat = y.natAbs^2 := by
    rw [← Int.natAbs_sq y, ← Int.natCast_pow, Int.toNat_natCast]
  simp [checkZ,hv,Int.mul_ediv_cancel_left z hw,show z^3-(x : ℤ)=y^2 by omega,
    hs,Nat.sqrt_eq'] at ht

private theorem fromMN {x h g cap : ℕ} {m n z y : ℤ}
    (hc : enumMN x h g cap = true) (hh : 0 < h) (hm : m ∣ (h : ℤ)) (hn : 1 ≤ n)
    (hnc : n ≤ cap) (he : y^2+x=z^3)
    (hz : m*(3*n^2*z-4*(g : ℤ)*m^2)=h*n^3) : False := by
  have hne : m ≠ 0 := by rintro rfl; simp at hm; omega
  have hm' := Int.natAbs_le_of_dvd_ne_zero hm (by omega)
  have ht := allLt_spec (allLt_spec hc (show m.natAbs-1 < h by omega))
    (show n.toNat-1 < cap by omega)
  rw [Bool.and_eq_true] at ht
  apply checkZ_no hne hn he hz
  rcases ht with ⟨hl,hr⟩
  rw [show ((n.toNat-1 : ℕ) : ℤ)+1=n by omega] at hl hr
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rwa [show -(((m.natAbs-1 : ℕ) : ℤ)+1)=m by omega] at hr
  · rwa [show ((m.natAbs-1 : ℕ) : ℤ)+1=m by omega] at hl
end Neg

namespace Neg

theorem noPoint (x h g y z : ℕ) (hc : check x h g = true) (heq : z^3=y^2+x) : False := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hh,hcap⟩,hx⟩,hj⟩,hf⟩ := hc
  have hx' : 0 < (x : ℤ) := by omega
  have hz : 0 < (z : ℤ) := by
    by_contra! h
    have := show z = 0 by omega
    rw [this] at heq
    norm_num at heq
    omega
  have he : (y : ℤ)^2+x=(z : ℤ)^3 := by exact_mod_cast heq.symm
  obtain ⟨k,s,d,a,b,hd,hdc,ht,hde,ha,hb,hn,h₁,h₂⟩ := start x y z hx' hz he
  have hl := locally x y z k s a b hx' he ha hb
  have hr := ram 3 (by decide) x y z k s d a b hde hb h₁ h₂
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hr' := ram 5 (by decide) x y z k s d a b hde hb h₁ h₂
  rw [Int.natAbs_natCast] at hl hr hr'
  obtain ⟨u,v,hu,hv,hw⟩ := fromD a b d hj hcap hd (by omega) ht hl hr hr'
  obtain ⟨m,n,hm,hlow,hn',hz'⟩ := finish x h g y z (k*y+s*z) k d a b u v
    (by omega) hd (by exact_mod_cast hx) hn h₁ h₂ hu hv hw
  exact fromMN hf hh hm hlow (by omega) he hz'

set_option maxHeartbeats 1500000 in
private theorem case_50 : check 50 5 2 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem case_90 : check 90 3 10 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem case_102 : check 102 1 102 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem case_110 : check 110 1 110 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem case_122 : check 122 1 122 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem case_130 : check 130 1 130 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem case_182 : check 182 1 182 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem case_202 : check 202 1 202 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem case_238 : check 238 1 238 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem case_246 : check 246 1 246 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem case_254 : check 254 1 254 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem case_266 : check 266 1 266 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem case_278 : check 278 1 278 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem case_290 : check 290 1 290 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem case_310 : check 310 1 310 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem case_322 : check 322 1 322 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem case_326 : check 326 1 326 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem case_330 : check 330 1 330 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem case_354 : check 354 1 354 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem case_374 : check 374 1 374 = true := by decide +kernel
end Neg

theorem A074980asm.h3_sol : OMA.R_oeis_a074980_R2.H3 := by
  intro x hx z y he
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Neg.noPoint _ _ _ y z Neg.case_50 he
  · exact Neg.noPoint _ _ _ y z Neg.case_90 he
  · exact Neg.noPoint _ _ _ y z Neg.case_102 he
  · exact Neg.noPoint _ _ _ y z Neg.case_110 he
  · exact Neg.noPoint _ _ _ y z Neg.case_122 he
  · exact Neg.noPoint _ _ _ y z Neg.case_130 he
  · exact Neg.noPoint _ _ _ y z Neg.case_182 he
  · exact Neg.noPoint _ _ _ y z Neg.case_202 he
  · exact Neg.noPoint _ _ _ y z Neg.case_238 he
  · exact Neg.noPoint _ _ _ y z Neg.case_246 he
  · exact Neg.noPoint _ _ _ y z Neg.case_254 he
  · exact Neg.noPoint _ _ _ y z Neg.case_266 he
  · exact Neg.noPoint _ _ _ y z Neg.case_278 he
  · exact Neg.noPoint _ _ _ y z Neg.case_290 he
  · exact Neg.noPoint _ _ _ y z Neg.case_310 he
  · exact Neg.noPoint _ _ _ y z Neg.case_322 he
  · exact Neg.noPoint _ _ _ y z Neg.case_326 he
  · exact Neg.noPoint _ _ _ y z Neg.case_330 he
  · exact Neg.noPoint _ _ _ y z Neg.case_354 he
  · exact Neg.noPoint _ _ _ y z Neg.case_374 he

end


section
/-!
OEIS A074980, negative Mordell curves in step H1.
Credit: @damred. This uses the Lebesgue–Mordell descent and the lemmas
`apply_cert` and `bad_of_list` from the merged reduction R2.

Each row below gives x, t, c, D, the prime factors of d, r and q.
The search used c³ + t³ x = D d² and kept rows where the quadratic
factor takes a single residue r modulo 4|tD| on the locally possible
classes of m. The two small tests for n² are separate, so there is no
need to enumerate pairs modulo the full product 8q.
-/

open OMA.R_oeis_a074980_R2

namespace NegativeMordell

private theorem residue {m n x w q : ℕ} (h : m ^ 3 = n ^ 2 + x)
    (hw : w ≡ m [MOD q]) (hq : 0 < q) :
    ∃ j : Fin q, w ^ 3 % q = (j.val ^ 2 + x) % q := by
  refine ⟨⟨n % q, Nat.mod_lt _ hq⟩, ?_⟩
  calc
    w ^ 3 % q = m ^ 3 % q := hw.pow 3
    _ = (n ^ 2 + x) % q := by rw [h]
    _ = ((n % q) ^ 2 + x) % q := ((Nat.mod_modEq n q).symm.pow 2).add_right x

private theorem exclude (x : ℕ) (t c D : ℤ) (ps : List ℕ) (r q : ℕ)
    (hj : jacobiSym (-(t * D)) r = -1)
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ jacobiSym (-(t * D)) p ≠ -1)
    (ok : let L := 4 * (-(t * D)).natAbs
          0 < q ∧ L ∣ 8*q ∧ r % 2 = 1 ∧
          c ^ 3 - D * (ps.prod : ℤ) ^ 2 = t ^ 3 * (-(x : ℤ)) ∧
          ∀ i : Fin (8*q),
            (∃ j : Fin 8, i.val ^ 3 % 8 = (j.val ^ 2 + x) % 8) →
            (∃ j : Fin q, i.val ^ 3 % q = (j.val ^ 2 + x) % q) →
            ((t * (i.val : ℤ)) ^ 2 - c * (t * i.val) + c ^ 2) % (L : ℤ) = r) :
    ∀ m n : ℕ, m ^ 3 ≠ n ^ 2 + x := by
  intro m n h
  obtain ⟨hq, hL, hr, hc, hcheck⟩ := ok
  let i : Fin (8*q) := ⟨m % (8*q), Nat.mod_lt _ (by omega)⟩
  have hi : i.val ≡ m [MOD 8*q] := Nat.mod_modEq _ _
  have check := hcheck i
    (residue h (hi.of_dvd (dvd_mul_right 8 q)) (by decide))
    (residue h (hi.of_dvd (dvd_mul_left q 8)) hq)
  have heq : (n : ℤ) ^ 2 = (m : ℤ) ^ 3 + (-(x : ℤ)) := by
    have hm : (m : ℤ) ^ 3 = (n : ℤ) ^ 2 + x := by exact_mod_cast h
    rw [hm, add_neg_cancel_right]
  exact apply_cert heq hc rfl _ rfl (i.val : ℤ)
    (by
      have hm : m % (4 * (-(t * D)).natAbs) = i.val % (4 * (-(t * D)).natAbs) :=
        (hi.of_dvd hL).symm
      exact_mod_cast hm) r check hr hj
    (bad_of_list ps rfl (fun p h => (hp p h).1) (fun p h => (hp p h).2))

end NegativeMordell

open NegativeMordell

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem A074980asm.h1_sol : OMA.R_oeis_a074980_R2.H1 := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude 6 1 (-2) (-2) [] 3 1 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 10 1 2 2 [3] 7 1 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 14 1 (-2) 6 [] 19 9 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 34 2 (-5) 3 [7] 19 9 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 42 2 3 3 [11] 19 9 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 46 3 2 2 [5, 5] 19 3 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 58 2 (-7) 1 [11] 7 1 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 62 1 (-4) (-2) [] 5 1 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 66 1 (-4) 2 [] 5 1 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 70 1 (-4) 6 [] 13 9 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 78 1 6 6 [7] 19 9 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 82 1 (-4) 2 [3] 5 1 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 86 1 4 6 [5] 13 9 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 114 7 54 6 [181] 151 63 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 134 2 (-7) 1 [3, 3, 3] 7 1 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 158 1 (-2) 6 [5] 19 9 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 162 1 36 2 [3, 3, 17] 5 1 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 166 2 (-11) (-3) [] 7 9 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 178 1 4 2 [11] 5 1 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 194 2 11 3 [31] 19 9 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 206 2 17 1 [3, 3, 3, 3] 7 1 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 210 1 (-6) (-6) [] 7 9 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 214 1 (-4) 6 [5] 13 9 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 226 1 (-4) 2 [3, 3] 5 1 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 230 1 4 6 [7] 13 9 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 234 1 (-6) 2 [3] 7 1 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 250 3 (-20) (-2) [5, 5] 13 3 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 258 5 2 2 [127] 39 5 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 274 2 (-7) 1 [43] 7 1 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 302 1 (-2) 6 [7] 19 9 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 306 1 (-4) 2 [11] 5 1 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 314 2 (-17) (-1) [7, 7] 3 1 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 338 2 (-17) (-1) [47] 3 1 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 358 1 (-4) 6 [7] 13 9 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 378 1 (-6) 2 [3, 3] 7 1 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)

end

theorem OMA.solution : type_of% @OMA.S_oeis_a074980.main :=
  OMA.R_oeis_a074980_R2.main A074980asm.h1_sol A074980asm.h2_sol A074980asm.h3_sol
