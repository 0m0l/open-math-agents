import OMAStatements.S_mo_143201
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.FieldTheory.Finite.Basic

/-!
# Proof of mo-143201

Complete Lean 4 proof for problem `mo-143201`:
1. Good-reduction `p`-adic period factorization `n = r * s * p ^ e` (`1 ≤ r ≤ p`, `s ∣ p - 1`).
2. Uniform good-reduction prime-period obstruction for all primes `q > p`.
3. Unique Hensel inverse branches and exact `p⁻¹`-contraction law for `f_p(z) = (z^p - z) / p`.
4. Existence of a `ℤ_[p]`-orbit periodic point of `f_p` of exact minimal period `k` for every `k ≥ 1`.
-/

namespace OMA.P_mo_143201

open Polynomial Filter Topology

section Helpers

variable {p : ℕ} [Fact p.Prime]

private lemma p_pos : (0 : ℝ) < (p : ℝ) :=
  Nat.cast_pos.mpr (Fact.out : p.Prime).pos

private lemma p_inv_pos : (0 : ℝ) < (p : ℝ)⁻¹ :=
  inv_pos.mpr p_pos

private lemma p_inv_lt_one : (p : ℝ)⁻¹ < 1 := by
  have h1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact inv_lt_one_of_one_lt₀ h1

private lemma norm_p_eq : ‖(p : ℤ_[p])‖ = (p : ℝ)⁻¹ := by
  simp [PadicInt.norm_p]

private lemma norm_lt_one_iff_toZMod_eq_zero (x : ℤ_[p]) :
    ‖x‖ < 1 ↔ PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff, PadicInt.isUnit_iff]
  have hle : ‖x‖ ≤ 1 := PadicInt.norm_le_one x
  exact ⟨fun hlt heq => by linarith, fun hne => lt_of_le_of_ne hle hne⟩

private lemma norm_eq_one_of_toZMod_ne_zero {x : ℤ_[p]} (h : PadicInt.toZMod x ≠ 0) :
    ‖x‖ = 1 := by
  have hle : ‖x‖ ≤ 1 := PadicInt.norm_le_one x
  have hnotlt : ¬ ‖x‖ < 1 := fun hlt => h ((norm_lt_one_iff_toZMod_eq_zero x).mp hlt)
  linarith

private lemma norm_sub_lt_one_iff_toZMod_eq (x y : ℤ_[p]) :
    ‖x - y‖ < 1 ↔ PadicInt.toZMod x = PadicInt.toZMod y := by
  rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, sub_eq_zero]

private lemma norm_add_le_max (x y : ℤ_[p]) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicInt.nonarchimedean x y

private lemma norm_sub_le_max (x y : ℤ_[p]) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using norm_add_le_max x (-y)

/-- Polynomial iteration `iterPoly f k` represents `f^[k]`. -/
private noncomputable def iterPoly {R : Type*} [CommRing R] (f : Polynomial R) : ℕ → Polynomial R
  | 0 => X
  | k + 1 => f.comp (iterPoly f k)

private lemma eval_iterPoly {R : Type*} [CommRing R] (f : Polynomial R) (k : ℕ) (x : R) :
    (iterPoly f k).eval x = (fun z => f.eval z)^[k] x := by
  induction k with
  | zero => simp [iterPoly]
  | succ k ih =>
    rw [iterPoly, Polynomial.eval_comp, ih, Function.iterate_succ_apply']

private lemma iterPoly_mul_eval {R : Type*} [CommRing R] (f : Polynomial R) (a b : ℕ) (x : R) :
    (fun z => (iterPoly f a).eval z)^[b] x = (fun z => f.eval z)^[a * b] x := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Function.iterate_succ_apply', ih, eval_iterPoly, ← Function.iterate_add_apply]
    congr 1
    ring

private lemma monomial_taylor {R : Type*} [CommRing R] (d : ℕ) (u w : R) :
    ∃ q : R, u ^ d - w ^ d = (u - w) * ((d : R) * w ^ (d - 1)) + (u - w) ^ 2 * q := by
  induction d with
  | zero => exact ⟨0, by simp⟩
  | succ d ih =>
    cases d with
    | zero => exact ⟨0, by simp⟩
    | succ d =>
      rcases ih with ⟨q, hq⟩
      refine ⟨((d + 1 : ℕ) : R) * w ^ d + u * q, ?_⟩
      have hpow : u ^ (d + 1 + 1) - w ^ (d + 1 + 1) =
          u * (u ^ (d + 1) - w ^ (d + 1)) + (u - w) * w ^ (d + 1) := by ring
      rw [hpow, hq]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have hpoww : w ^ (d + 1) = w * w ^ d := by ring
      rw [hpoww]
      ring

/-- First-order Taylor expansion for any polynomial over a commutative ring. -/
private lemma poly_taylor {R : Type*} [CommRing R] (g : Polynomial R) (u w : R) :
    ∃ q : R, g.eval u - g.eval w = (u - w) * g.derivative.eval w + (u - w) ^ 2 * q := by
  refine Polynomial.induction_on' g ?_ ?_
  · intro f₁ f₂ ⟨q₁, h₁⟩ ⟨q₂, h₂⟩
    refine ⟨q₁ + q₂, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.derivative_add]
    linear_combination h₁ + h₂
  · intro d a
    rcases monomial_taylor d u w with ⟨q, hq⟩
    refine ⟨a * q, ?_⟩
    simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial]
    linear_combination a * hq

private lemma poly_lip_padicInt (g : Polynomial ℤ_[p]) (u w : ℤ_[p]) :
    ‖g.eval u - g.eval w‖ ≤ ‖u - w‖ := by
  rcases poly_taylor g u w with ⟨q, hq⟩
  rw [hq]
  have h1 : ‖(u - w) * g.derivative.eval w‖ ≤ ‖u - w‖ := by
    rw [norm_mul]
    calc ‖u - w‖ * ‖g.derivative.eval w‖ ≤ ‖u - w‖ * 1 := by
          gcongr; exact PadicInt.norm_le_one _
      _ = ‖u - w‖ := mul_one _
  have h2 : ‖(u - w) ^ 2 * q‖ ≤ ‖u - w‖ := by
    rw [norm_mul, norm_pow]
    have huw : ‖u - w‖ ≤ 1 := PadicInt.norm_le_one _
    have hq1 : ‖q‖ ≤ 1 := PadicInt.norm_le_one _
    calc ‖u - w‖ ^ 2 * ‖q‖ ≤ ‖u - w‖ ^ 2 * 1 := by gcongr
      _ = ‖u - w‖ * ‖u - w‖ := by ring
      _ ≤ ‖u - w‖ * 1 := by gcongr
      _ = ‖u - w‖ := mul_one _
  exact le_trans (norm_add_le_max _ _) (max_le h1 h2)

private lemma toZMod_eval_iter (f : Polynomial ℤ_[p]) (k : ℕ) (x : ℤ_[p]) :
    PadicInt.toZMod ((fun z => f.eval z)^[k] x) =
      (fun u => (f.map PadicInt.toZMod).eval u)^[k] (PadicInt.toZMod x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih,
      Polynomial.eval_map, Polynomial.eval₂_at_apply]

/-- Minimal positive period of a periodic element divides every period. -/
private lemma min_period_dvd {α : Type*} (F : α → α) (x : α) {r n : ℕ}
    (hr_pos : 1 ≤ r) (hr_per : F^[r] x = x)
    (hr_min : ∀ m, 1 ≤ m → m < r → F^[m] x ≠ x) (hn : F^[n] x = x) :
    r ∣ n := by
  have hiter_mul : ∀ q : ℕ, F^[q * r] x = x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ih, hr_per]
  have hrem : F^[n % r] x = x := by
    have hdiv : n = n % r + (n / r) * r := by
      rw [Nat.mul_comm, Nat.add_comm]
      exact (Nat.div_add_mod n r).symm
    have h1 : F^[n % r] (F^[(n / r) * r] x) = x := by
      rw [← Function.iterate_add_apply, ← hdiv, hn]
    rwa [hiter_mul (n / r)] at h1
  by_contra hndvd
  have hpos : 1 ≤ n % r := Nat.pos_of_ne_zero (fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0))
  have hlt : n % r < r := Nat.mod_lt n (by omega)
  exact hr_min (n % r) hpos hlt hrem

/-- If `x` has exact minimal period `m ≥ 2` under `g : Polynomial ℤ_[p]` and
    `toZMod (g.eval x) = toZMod x`, then `‖g'(x)‖ = 1` and `∑_{i < m} (toZMod g'(x))^i = 0`. -/
private lemma multiplier_sum_zero (g : Polynomial ℤ_[p]) (x : ℤ_[p]) (m : ℕ)
    (hm2 : 2 ≤ m)
    (hper : (fun z => g.eval z)^[m] x = x)
    (hmin : ∀ k, 1 ≤ k → k < m → (fun z => g.eval z)^[k] x ≠ x)
    (hfix_mod : PadicInt.toZMod (g.eval x) = PadicInt.toZMod x) :
    PadicInt.toZMod (g.derivative.eval x) ≠ 0 ∧
      ∑ i ∈ Finset.range m, (PadicInt.toZMod (g.derivative.eval x)) ^ i = 0 := by
  let G : ℤ_[p] → ℤ_[p] := fun z => g.eval z
  let lam : ℤ_[p] := g.derivative.eval x
  have hstep_le : ∀ k : ℕ, ‖G^[k + 1] x - G^[k] x‖ ≤ ‖G^[1] x - x‖ := by
    intro k
    induction k with
    | zero => simp [G]
    | succ k ih =>
      calc ‖G^[k + 2] x - G^[k + 1] x‖
          = ‖g.eval (G^[k + 1] x) - g.eval (G^[k] x)‖ := by
            simp only [G, Function.iterate_succ_apply']
        _ ≤ ‖G^[k + 1] x - G^[k] x‖ := poly_lip_padicInt g _ _
        _ ≤ ‖G^[1] x - x‖ := ih
  have hstep_eq : ∀ k : ℕ, k ≤ m → ‖G^[k + 1] x - G^[k] x‖ = ‖G^[1] x - x‖ := by
    intro k hk
    apply le_antisymm (hstep_le k)
    have hback : ∀ d : ℕ, ‖G^[k + d + 1] x - G^[k + d] x‖ ≤ ‖G^[k + 1] x - G^[k] x‖ := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        calc ‖G^[k + (d + 1) + 1] x - G^[k + (d + 1)] x‖
            = ‖g.eval (G^[k + d + 1] x) - g.eval (G^[k + d] x)‖ := by
              have h1 : k + (d + 1) + 1 = (k + d + 1) + 1 := by omega
              have h2 : k + (d + 1) = (k + d) + 1 := by omega
              rw [h1, h2, Function.iterate_succ_apply', Function.iterate_succ_apply']
          _ ≤ ‖G^[k + d + 1] x - G^[k + d] x‖ := poly_lip_padicInt g _ _
          _ ≤ ‖G^[k + 1] x - G^[k] x‖ := ih
    have hm_sub : k + (m - k) = m := Nat.add_sub_cancel' hk
    have h0 := hback (m - k)
    rw [hm_sub] at h0
    have hGm1 : G^[m + 1] x = G^[1] x := by
      rw [Nat.add_comm, Function.iterate_add_apply, hper]
    rw [hGm1, hper] at h0
    exact h0
  set c : ℝ := ‖G^[1] x - x‖
  have hx1_ne : G^[1] x ≠ x := hmin 1 le_rfl (by omega)
  have hc_pos : 0 < c := norm_pos_iff.mpr (sub_ne_zero.mpr hx1_ne)
  have hc_lt_one : c < 1 := by
    change ‖g.eval x - x‖ < 1
    exact (norm_sub_lt_one_iff_toZMod_eq _ _).mpr hfix_mod
  have hdist_le : ∀ k : ℕ, ‖G^[k] x - x‖ ≤ c := by
    intro k
    induction k with
    | zero => simpa using le_of_lt hc_pos
    | succ k ih =>
      have hsplit : G^[k + 1] x - x = (G^[k + 1] x - G^[k] x) + (G^[k] x - x) := by ring
      rw [hsplit]
      exact le_trans (norm_add_le_max _ _) (max_le (hstep_le k) ih)
  have happrox : ∀ k : ℕ,
      ‖(G^[k] x - x) - (∑ i ∈ Finset.range k, lam ^ i) * (G^[1] x - x)‖ < c := by
    intro k
    induction k with
    | zero => simpa using hc_pos
    | succ k ih =>
      rcases poly_taylor g (G^[k] x) x with ⟨q, hq⟩
      have hstep_id : G^[k + 1] x - G^[1] x =
          (G^[k] x - x) * lam + (G^[k] x - x) ^ 2 * q := by
        simpa [G, lam, Function.iterate_succ_apply'] using hq
      have hsum_id : ∑ i ∈ Finset.range (k + 1), lam ^ i =
          1 + lam * ∑ i ∈ Finset.range k, lam ^ i := by
        rw [Finset.sum_range_succ', pow_zero, add_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      have hdiff : (G^[k + 1] x - x) - (∑ i ∈ Finset.range (k + 1), lam ^ i) * (G^[1] x - x) =
          lam * ((G^[k] x - x) - (∑ i ∈ Finset.range k, lam ^ i) * (G^[1] x - x)) +
            (G^[k] x - x) ^ 2 * q := by
        rw [hsum_id]
        linear_combination hstep_id
      rw [hdiff]
      have ht1 : ‖lam * ((G^[k] x - x) - (∑ i ∈ Finset.range k, lam ^ i) * (G^[1] x - x))‖ < c := by
        rw [norm_mul]
        calc ‖lam‖ * ‖(G^[k] x - x) - (∑ i ∈ Finset.range k, lam ^ i) * (G^[1] x - x)‖
            ≤ 1 * ‖(G^[k] x - x) - (∑ i ∈ Finset.range k, lam ^ i) * (G^[1] x - x)‖ := by
              gcongr; exact PadicInt.norm_le_one _
          _ < c := by simpa using ih
      have ht2 : ‖(G^[k] x - x) ^ 2 * q‖ < c := by
        rw [norm_mul, norm_pow]
        have hd : ‖G^[k] x - x‖ ≤ c := hdist_le k
        calc ‖G^[k] x - x‖ ^ 2 * ‖q‖ ≤ c ^ 2 * 1 := by
              gcongr; exact PadicInt.norm_le_one _
          _ = c * c := by ring
          _ < c * 1 := by gcongr
          _ = c := mul_one c
      exact lt_of_le_of_lt (norm_add_le_max _ _) (max_lt ht1 ht2)
  constructor
  · intro hlam0
    have hlam_lt : ‖lam‖ < 1 := (norm_lt_one_iff_toZMod_eq_zero lam).mpr hlam0
    rcases poly_taylor g (G^[1] x) x with ⟨q, hq⟩
    have h21 : G^[2] x - G^[1] x = (G^[1] x - x) * lam + (G^[1] x - x) ^ 2 * q := by
      simpa [G, lam, Function.iterate_succ_apply'] using hq
    have hc2 : ‖G^[2] x - G^[1] x‖ = c := hstep_eq 1 (by omega)
    have ht1 : ‖(G^[1] x - x) * lam‖ < c := by
      rw [norm_mul]
      calc c * ‖lam‖ < c * 1 := by gcongr
        _ = c := mul_one c
    have ht2 : ‖(G^[1] x - x) ^ 2 * q‖ < c := by
      rw [norm_mul, norm_pow]
      calc c ^ 2 * ‖q‖ ≤ c ^ 2 * 1 := by gcongr; exact PadicInt.norm_le_one _
        _ = c * c := by ring
        _ < c * 1 := by gcongr
        _ = c := mul_one c
    have hlt : ‖G^[2] x - G^[1] x‖ < c := by
      rw [h21]
      exact lt_of_le_of_lt (norm_add_le_max _ _) (max_lt ht1 ht2)
    linarith
  · have hm_app := happrox m
    rw [hper, sub_self, zero_sub, norm_neg, norm_mul] at hm_app
    have hsum_lt : ‖∑ i ∈ Finset.range m, lam ^ i‖ < 1 := by
      by_contra hge
      have hge : 1 ≤ ‖∑ i ∈ Finset.range m, lam ^ i‖ := le_of_not_gt hge
      have : c ≤ ‖∑ i ∈ Finset.range m, lam ^ i‖ * c := by
        simpa using mul_le_mul_of_nonneg_right hge (le_of_lt hc_pos)
      linarith
    have h0 := (norm_lt_one_iff_toZMod_eq_zero _).mp hsum_lt
    simpa [map_sum, map_pow] using h0

private lemma toZMod_iterPoly_deriv (g : Polynomial ℤ_[p]) (x : ℤ_[p])
    (hfix : PadicInt.toZMod (g.eval x) = PadicInt.toZMod x) (k : ℕ) :
    PadicInt.toZMod ((iterPoly g k).derivative.eval x) =
      (PadicInt.toZMod (g.derivative.eval x)) ^ k := by
  have horb : ∀ j : ℕ, PadicInt.toZMod ((iterPoly g j).eval x) = PadicInt.toZMod x := by
    intro j
    rw [eval_iterPoly, toZMod_eval_iter]
    have h1 : (g.map PadicInt.toZMod).eval (PadicInt.toZMod x) = PadicInt.toZMod x := by
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hfix]
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih, h1]
  induction k with
  | zero => simp [iterPoly]
  | succ k ih =>
    rw [iterPoly, Polynomial.derivative_comp, Polynomial.eval_mul, Polynomial.eval_comp,
      map_mul, ih]
    have hterm : PadicInt.toZMod (g.derivative.eval ((iterPoly g k).eval x)) =
        PadicInt.toZMod (g.derivative.eval x) := by
      rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, horb k,
        Polynomial.eval_map, Polynomial.eval₂_at_apply]
    rw [hterm]
    ring

/-- Part 1: Morton–Silverman / Zieve period factorization for polynomials over `ℤ_[p]`. -/
private lemma part1 (f : Polynomial ℤ_[p]) (x : ℤ_[p]) (n : ℕ)
    (hper : OMA.S_mo_143201.IsMinimalPeriod (fun z => f.eval z) x n) :
    ∃ r s e : ℕ, 1 ≤ r ∧ r ≤ p ∧ s ∣ (p - 1) ∧ n = r * s * p ^ e := by
  rcases hper with ⟨hn_pos, hn_eq, hn_min⟩
  let Fbar : ZMod p → ZMod p := fun u => (f.map PadicInt.toZMod).eval u
  let xbar : ZMod p := PadicInt.toZMod x
  have hFbar_n : Fbar^[n] xbar = xbar := by
    rw [← toZMod_eval_iter f n x, hn_eq]
  have hex_r : ∃ k : ℕ, 1 ≤ k ∧ Fbar^[k] xbar = xbar := ⟨n, hn_pos, hFbar_n⟩
  classical
  let r : ℕ := Nat.find hex_r
  have hr_spec : 1 ≤ r ∧ Fbar^[r] xbar = xbar := Nat.find_spec hex_r
  have hr_pos : 1 ≤ r := hr_spec.1
  have hr_per : Fbar^[r] xbar = xbar := hr_spec.2
  have hr_min : ∀ k, 1 ≤ k → k < r → Fbar^[k] xbar ≠ xbar := fun k hk1 hkl => by
    have hnot := Nat.find_min hex_r hkl
    exact fun h => hnot ⟨hk1, h⟩
  have hr_dvd_n : r ∣ n := min_period_dvd Fbar xbar hr_pos hr_per hr_min hFbar_n
  have hr_le_p : r ≤ p := by
    have haux : ∀ i j : Fin r, i.val < j.val → Fbar^[i.val] xbar = Fbar^[j.val] xbar → False := by
      intro i j hlt hij
      have hshift : ∀ t : ℕ, Fbar^[t + i.val] xbar = Fbar^[t + j.val] xbar := by
        intro t
        rw [Function.iterate_add_apply, Function.iterate_add_apply, hij]
      have hkn : ∀ k : ℕ, Fbar^[k * n] xbar = xbar := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ih, hFbar_n]
      have hmul : Fbar^[r * n] xbar = xbar := hkn r
      have hi_le : i.val ≤ r * n := by
        have : i.val < r := i.isLt
        nlinarith
      have hdiff_per : Fbar^[j.val - i.val] xbar = xbar := by
        have h1 := hshift (r * n - i.val)
        have ha : r * n - i.val + i.val = r * n := Nat.sub_add_cancel hi_le
        have hb : r * n - i.val + j.val = (j.val - i.val) + r * n := by omega
        rw [ha, hb, Function.iterate_add_apply, hmul] at h1
        exact h1.symm
      exact hr_min (j.val - i.val) (by omega) (by omega) hdiff_per
    have hinj : Function.Injective (fun i : Fin r => Fbar^[i.val] xbar) := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact haux i j hlt hij
      · exact haux j i hlt hij.symm
    have hcard := Fintype.card_le_of_injective _ hinj
    simpa [ZMod.card] using hcard
  rcases hr_dvd_n with ⟨m, hm_eq⟩
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, mul_zero] at hm_eq
    omega
  by_cases hm1 : m = 1
  · refine ⟨r, 1, 0, hr_pos, hr_le_p, one_dvd _, ?_⟩
    rw [hm_eq, hm1]
    ring
  have hm2 : 2 ≤ m := by omega
  let g : Polynomial ℤ_[p] := iterPoly f r
  have hg_per : (fun z => g.eval z)^[m] x = x := by
    rw [iterPoly_mul_eval, ← hm_eq, hn_eq]
  have hg_min : ∀ k, 1 ≤ k → k < m → (fun z => g.eval z)^[k] x ≠ x := by
    intro k hk1 hkm heq
    rw [iterPoly_mul_eval] at heq
    have h1 : 1 ≤ r * k := Nat.mul_pos (by omega) (by omega)
    have h2 : r * k < n := by rw [hm_eq]; exact Nat.mul_lt_mul_of_pos_left hkm (by omega)
    exact hn_min (r * k) h1 h2 heq
  have hg_fix : PadicInt.toZMod (g.eval x) = PadicInt.toZMod x := by
    rw [eval_iterPoly, toZMod_eval_iter]
    exact hr_per
  have ⟨hlam_ne, hlam_sum⟩ := multiplier_sum_zero g x m hm2 hg_per hg_min hg_fix
  let lamBar : ZMod p := PadicInt.toZMod (g.derivative.eval x)
  have hlam_pow_m : lamBar ^ m = 1 := by
    have h0 : lamBar ^ m - 1 = 0 := by
      rw [← geom_sum_mul lamBar m, hlam_sum, zero_mul]
    exact sub_eq_zero.mp h0
  have hlam_fermat : lamBar ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hlam_ne
  have hex_s : ∃ k : ℕ, 1 ≤ k ∧ lamBar ^ k = 1 := ⟨m, hm_pos, hlam_pow_m⟩
  let s : ℕ := Nat.find hex_s
  have hs_pos : 1 ≤ s := (Nat.find_spec hex_s).1
  have hs_pow : lamBar ^ s = 1 := (Nat.find_spec hex_s).2
  have hs_min : ∀ k, 1 ≤ k → k < s → lamBar ^ k ≠ 1 := fun k hk1 hkl => by
    have hnot := Nat.find_min hex_s hkl
    exact fun h => hnot ⟨hk1, h⟩
  have hs_dvd : ∀ k : ℕ, lamBar ^ k = 1 → s ∣ k := by
    intro k hk
    by_contra hndvd
    have hrem_pos : 1 ≤ k % s := Nat.pos_of_ne_zero (fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0))
    have hrem_lt : k % s < s := Nat.mod_lt k (by omega)
    have hrem_pow : lamBar ^ (k % s) = 1 := by
      have hdiv : k = s * (k / s) + k % s := (Nat.div_add_mod k s).symm
      have h1 : lamBar ^ k = (lamBar ^ s) ^ (k / s) * lamBar ^ (k % s) := by
        rw [← pow_mul, ← pow_add, ← hdiv]
      rw [hk, hs_pow, one_pow, one_mul] at h1
      exact h1.symm
    exact hs_min (k % s) hrem_pos hrem_lt hrem_pow
  have hs_dvd_pm1 : s ∣ (p - 1) := hs_dvd (p - 1) hlam_fermat
  have hs_dvd_m : s ∣ m := hs_dvd m hlam_pow_m
  rcases hs_dvd_m with ⟨m', hm'_eq⟩
  have hm'_pos : 1 ≤ m' := by
    by_contra h0
    have : m' = 0 := by omega
    rw [this, mul_zero] at hm'_eq
    omega
  have hprime_eq_p : ∀ q : ℕ, q.Prime → q ∣ m' → q = p := by
    intro q hq hq_dvd
    rcases hq_dvd with ⟨t, ht_eq⟩
    have hm_split : m = (s * t) * q := by rw [hm'_eq, ht_eq]; ring
    have hst_pos : 1 ≤ s * t := by
      by_contra h0
      have : s * t = 0 := by omega
      rw [this, zero_mul] at hm_split
      omega
    let h : Polynomial ℤ_[p] := iterPoly g (s * t)
    have hh_per : (fun z => h.eval z)^[q] x = x := by
      rw [iterPoly_mul_eval, ← hm_split, hg_per]
    have hh_min : ∀ k, 1 ≤ k → k < q → (fun z => h.eval z)^[k] x ≠ x := by
      intro k hk1 hkq heq
      rw [iterPoly_mul_eval] at heq
      have h1 : 1 ≤ (s * t) * k := Nat.mul_pos (by omega) (by omega)
      have h2 : (s * t) * k < m := by
        rw [hm_split]
        exact Nat.mul_lt_mul_of_pos_left hkq (by omega)
      exact hg_min ((s * t) * k) h1 h2 heq
    have hh_fix : PadicInt.toZMod (h.eval x) = PadicInt.toZMod x := by
      rw [eval_iterPoly, toZMod_eval_iter]
      have h1 : (g.map PadicInt.toZMod).eval (PadicInt.toZMod x) = PadicInt.toZMod x := by
        rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hg_fix]
      induction (s * t) with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, h1]
    have ⟨_, hmu_sum⟩ := multiplier_sum_zero h x q hq.two_le hh_per hh_min hh_fix
    have hmu_eq : PadicInt.toZMod (h.derivative.eval x) = 1 := by
      rw [toZMod_iterPoly_deriv g x hg_fix (s * t)]
      change lamBar ^ (s * t) = 1
      rw [pow_mul, hs_pow, one_pow]
    rw [hmu_eq] at hmu_sum
    have hq_zmod : (q : ZMod p) = 0 := by simpa using hmu_sum
    have hp_dvd_q : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp hq_zmod
    exact (hq.dvd_iff_eq (Fact.out : p.Prime).ne_one).mp hp_dvd_q
  have hm'_pow : ∃ e : ℕ, m' = p ^ e := by
    refine ⟨m'.factorization p, ?_⟩
    have hne : m' ≠ 0 := by omega
    have hprod := Nat.prod_factorization_pow_eq_self hne
    rw [Finsupp.prod] at hprod
    have hsub : m'.factorization.support ⊆ {p} := by
      intro q hq_mem
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hq_mem
      simp [hprime_eq_p q hq_mem.1 hq_mem.2.1]
    by_cases hp_mem : p ∈ m'.factorization.support
    · have hsupp : m'.factorization.support = {p} :=
        Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hp_mem)
      rw [hsupp, Finset.prod_singleton] at hprod
      exact hprod.symm
    · have hsupp : m'.factorization.support = ∅ := by
        ext q
        simp only [Finset.notMem_empty, iff_false]
        intro hq
        have hqp : q = p := Finset.mem_singleton.mp (hsub hq)
        exact hp_mem (hqp ▸ hq)
      have h0 : m'.factorization p = 0 := Finsupp.notMem_support_iff.mp hp_mem
      rw [hsupp, Finset.prod_empty] at hprod
      rw [h0, pow_zero]
      exact hprod.symm
  rcases hm'_pow with ⟨e, he_eq⟩
  refine ⟨r, s, e, hr_pos, hr_le_p, hs_dvd_pm1, ?_⟩
  rw [hm_eq, hm'_eq, he_eq]
  ring

/-- Part 2: Uniform good-reduction obstruction for all primes `q > p`. -/
private lemma part2 (q : ℕ) (hq : q.Prime) (hpq : p < q)
    (f : Polynomial ℤ_[p]) (x : ℤ_[p]) :
    ¬ OMA.S_mo_143201.IsMinimalPeriod (fun z => f.eval z) x q := by
  intro hper
  rcases part1 f x q hper with ⟨r, s, e, hr1, hrp, hsp, hq_eq⟩
  have hq_dvd : q ∣ r * s * p ^ e := by rw [← hq_eq]
  rcases hq.dvd_mul.mp hq_dvd with hq_rs | hq_pe
  · rcases hq.dvd_mul.mp hq_rs with hq_r | hq_s
    · have hle : q ≤ r := Nat.le_of_dvd (by omega) hq_r
      omega
    · have hs_pos : 0 < s := by
        by_contra h0
        have hs0 : s = 0 := by omega
        rw [hs0, mul_zero, zero_mul] at hq_eq
        exact hq.ne_zero hq_eq
      have hle : q ≤ s := Nat.le_of_dvd hs_pos hq_s
      have hpm1_pos : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
      have hs_le : s ≤ p - 1 := Nat.le_of_dvd hpm1_pos hsp
      omega
  · have hq_p : q ∣ p := hq.dvd_of_dvd_pow hq_pe
    have hle : q ≤ p := Nat.le_of_dvd (Fact.out : p.Prime).pos hq_p
    omega

private lemma chaotic_eq_iff (z y : ℤ_[p]) :
    OMA.S_mo_143201.chaoticMap p (z : ℚ_[p]) = (y : ℚ_[p]) ↔
      z ^ p - z = (p : ℤ_[p]) * y := by
  have hp_ne : (p : ℚ_[p]) ≠ 0 := by
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [OMA.S_mo_143201.chaoticMap, div_eq_iff hp_ne]
  constructor
  · intro h
    apply Subtype.ext
    push_cast
    rw [mul_comm]
    exact h
  · intro h
    have hq := congrArg (fun u : ℤ_[p] => (u : ℚ_[p])) h
    push_cast at hq
    rw [mul_comm]
    exact hq

/-- Part 3b: Exact `p⁻¹`-contraction law on each residue class for `f_p(z) = (z^p - z) / p`. -/
private lemma part3_contraction (z₁ z₂ y₁ y₂ : ℤ_[p])
    (hcong : ‖z₁ - z₂‖ < 1)
    (h₁ : OMA.S_mo_143201.chaoticMap p (z₁ : ℚ_[p]) = (y₁ : ℚ_[p]))
    (h₂ : OMA.S_mo_143201.chaoticMap p (z₂ : ℚ_[p]) = (y₂ : ℚ_[p])) :
    ‖z₁ - z₂‖ = (p : ℝ)⁻¹ * ‖y₁ - y₂‖ := by
  rw [chaotic_eq_iff] at h₁ h₂
  let S : ℤ_[p] := ∑ i ∈ Finset.range p, z₁ ^ i * z₂ ^ (p - 1 - i)
  have hgeom : (z₁ - z₂) * S = z₁ ^ p - z₂ ^ p := by
    have h := geom_sum₂_mul z₁ z₂ p
    have hcomm : S = ∑ i ∈ Finset.range p, z₁ ^ i * z₂ ^ (p - 1 - i) := rfl
    rw [hcomm, mul_comm]
    exact h
  have hdiff : (z₁ - z₂) * (S - 1) = (p : ℤ_[p]) * (y₁ - y₂) := by
    linear_combination hgeom + h₁ - h₂
  have hz_eq : PadicInt.toZMod z₁ = PadicInt.toZMod z₂ :=
    (norm_sub_lt_one_iff_toZMod_eq z₁ z₂).mp hcong
  have hS_mod : PadicInt.toZMod S = 0 := by
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
    calc PadicInt.toZMod S
        = ∑ i ∈ Finset.range p,
            (PadicInt.toZMod z₁) ^ i * (PadicInt.toZMod z₂) ^ (p - 1 - i) := by
          simp [S, map_sum, map_mul, map_pow]
      _ = ∑ i ∈ Finset.range p, (PadicInt.toZMod z₂) ^ (p - 1) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hz_eq, ← pow_add]
          have hi_le : i ≤ p - 1 := by
            have := Finset.mem_range.mp hi
            omega
          rw [Nat.add_sub_of_le hi_le]
      _ = (p : ZMod p) * (PadicInt.toZMod z₂) ^ (p - 1) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = 0 := by simp
  have hS1_ne : PadicInt.toZMod (S - 1) ≠ 0 := by
    rw [map_sub, hS_mod, map_one, zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  have hS1_norm : ‖S - 1‖ = 1 := norm_eq_one_of_toZMod_ne_zero hS1_ne
  have hnorm := congrArg norm hdiff
  rw [norm_mul, norm_mul, hS1_norm, mul_one, norm_p_eq] at hnorm
  exact hnorm

/-- Part 3a: Unique Hensel inverse branch for each residue `a : Fin p` and `y ∈ ℤ_[p]`. -/
private lemma part3_exists_unique (a : Fin p) (y : ℤ_[p]) :
    ∃! z : ℤ_[p],
      OMA.S_mo_143201.chaoticMap p (z : ℚ_[p]) = (y : ℚ_[p]) ∧ ‖z - (a.val : ℤ_[p])‖ < 1 := by
  let F : Polynomial ℤ_[p] := X ^ p - X - C ((p : ℤ_[p]) * y)
  let a0 : ℤ_[p] := (a.val : ℤ_[p])
  have hF_eval : F.eval a0 = a0 ^ p - a0 - (p : ℤ_[p]) * y := by
    simp [F]
  have hF_mod : PadicInt.toZMod (F.eval a0) = 0 := by
    rw [hF_eval, map_sub, map_sub, map_pow, map_mul, map_natCast, map_natCast]
    simp only [ZMod.natCast_self, zero_mul, ZMod.pow_card, sub_self]
  have hF_norm_lt : ‖F.eval a0‖ < 1 := (norm_lt_one_iff_toZMod_eq_zero _).mpr hF_mod
  have hF_deriv : F.derivative = C (p : ℤ_[p]) * X ^ (p - 1) - 1 := by
    simp [F, Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_C,
      Polynomial.derivative_X]
  have hF'_mod : PadicInt.toZMod (F.derivative.eval a0) = -1 := by
    rw [hF_deriv]
    simp [map_sub, map_mul, map_natCast]
  have hF'_norm : ‖F.derivative.eval a0‖ = 1 := by
    apply norm_eq_one_of_toZMod_ne_zero
    rw [hF'_mod]
    exact neg_ne_zero.mpr one_ne_zero
  have hhensel_hyp : ‖F.eval a0‖ < ‖F.derivative.eval a0‖ ^ 2 := by
    rw [hF'_norm, one_pow]
    exact hF_norm_lt
  obtain ⟨z, hz_root, hz_close, _, _⟩ := hensels_lemma hhensel_hyp
  refine ⟨z, ⟨?_, ?_⟩, ?_⟩
  · rw [chaotic_eq_iff]
    have h0 : z ^ p - z - (p : ℤ_[p]) * y = 0 := by simpa [F] using hz_root
    exact sub_eq_zero.mp h0
  · simpa [Polynomial.aeval_def, Polynomial.eval₂_id, hF'_norm] using hz_close
  · rintro z' ⟨hz'_map, hz'_close⟩
    have hcong : ‖z' - z‖ < 1 := by
      have hsplit : z' - z = (z' - a0) - (z - a0) := by ring
      rw [hsplit]
      have hz_c : ‖z - a0‖ < 1 := by
        simpa [Polynomial.aeval_def, Polynomial.eval₂_id, hF'_norm] using hz_close
      exact lt_of_le_of_lt (norm_sub_le_max _ _) (max_lt hz'_close hz_c)
    have hmap_z : OMA.S_mo_143201.chaoticMap p (z : ℚ_[p]) = (y : ℚ_[p]) := by
      rw [chaotic_eq_iff]
      have h0 : z ^ p - z - (p : ℤ_[p]) * y = 0 := by simpa [F] using hz_root
      exact sub_eq_zero.mp h0
    have h0 : ‖z' - z‖ = 0 := by
      rw [part3_contraction z' z y y hcong hz'_map hmap_z, sub_self, norm_zero, mul_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- The unique Hensel inverse branch `invBranch a : ℤ_[p] → ℤ_[p]`. -/
private noncomputable def invBranch (a : Fin p) (y : ℤ_[p]) : ℤ_[p] :=
  Classical.choose (part3_exists_unique a y).exists

private lemma invBranch_map (a : Fin p) (y : ℤ_[p]) :
    OMA.S_mo_143201.chaoticMap p ((invBranch a y : ℤ_[p]) : ℚ_[p]) = (y : ℚ_[p]) :=
  (Classical.choose_spec (part3_exists_unique a y).exists).1

private lemma invBranch_close (a : Fin p) (y : ℤ_[p]) :
    ‖invBranch a y - (a.val : ℤ_[p])‖ < 1 :=
  (Classical.choose_spec (part3_exists_unique a y).exists).2

private lemma invBranch_contract (a : Fin p) (y₁ y₂ : ℤ_[p]) :
    ‖invBranch a y₁ - invBranch a y₂‖ = (p : ℝ)⁻¹ * ‖y₁ - y₂‖ := by
  have hcong : ‖invBranch a y₁ - invBranch a y₂‖ < 1 := by
    have hsplit : invBranch a y₁ - invBranch a y₂ =
        (invBranch a y₁ - (a.val : ℤ_[p])) - (invBranch a y₂ - (a.val : ℤ_[p])) := by ring
    rw [hsplit]
    exact lt_of_le_of_lt (norm_sub_le_max _ _) (max_lt (invBranch_close a y₁) (invBranch_close a y₂))
  exact part3_contraction _ _ y₁ y₂ hcong (invBranch_map a y₁) (invBranch_map a y₂)

private lemma invBranch_iter_contract (a : Fin p) (j : ℕ) (y₁ y₂ : ℤ_[p]) :
    ‖(invBranch a)^[j] y₁ - (invBranch a)^[j] y₂‖ = ((p : ℝ)⁻¹) ^ j * ‖y₁ - y₂‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', invBranch_contract, ih, pow_succ']
    ring

/-- Part 4: For every `k ≥ 1`, `f_p` has a `ℤ_[p]`-orbit periodic point of exact minimal period `k`. -/
private lemma part4 (k : ℕ) (hk : 1 ≤ k) :
    ∃ z : ℤ_[p],
      OMA.S_mo_143201.IsMinimalPeriod (OMA.S_mo_143201.chaoticMap p) (z : ℚ_[p]) k ∧
      ∀ j : ℕ, ∃ w : ℤ_[p], (OMA.S_mo_143201.chaoticMap p)^[j] (z : ℚ_[p]) = (w : ℚ_[p]) := by
  let a0 : Fin p := ⟨0, (Fact.out : p.Prime).pos⟩
  let a1 : Fin p := ⟨1, (Fact.out : p.Prime).one_lt⟩
  let Φ : ℤ_[p] → ℤ_[p] := fun y => invBranch a1 ((invBranch a0)^[k - 1] y)
  have hΦ_contract : ∀ y₁ y₂ : ℤ_[p], ‖Φ y₁ - Φ y₂‖ ≤ (p : ℝ)⁻¹ * ‖y₁ - y₂‖ := by
    intro y₁ y₂
    have heq : ‖Φ y₁ - Φ y₂‖ = (p : ℝ)⁻¹ * (((p : ℝ)⁻¹) ^ (k - 1) * ‖y₁ - y₂‖) := by
      simp only [Φ, invBranch_contract, invBranch_iter_contract]
    rw [heq]
    have hpow_le : ((p : ℝ)⁻¹) ^ (k - 1) ≤ 1 :=
      pow_le_one₀ (le_of_lt p_inv_pos) (le_of_lt p_inv_lt_one)
    calc (p : ℝ)⁻¹ * (((p : ℝ)⁻¹) ^ (k - 1) * ‖y₁ - y₂‖)
        ≤ (p : ℝ)⁻¹ * (1 * ‖y₁ - y₂‖) := by gcongr
      _ = (p : ℝ)⁻¹ * ‖y₁ - y₂‖ := by rw [one_mul]
  let u : ℕ → ℤ_[p] := fun m => Φ^[m] 0
  have hu_step : ∀ m : ℕ, dist (u m) (u (m + 1)) ≤ ‖(0 : ℤ_[p]) - Φ 0‖ * ((p : ℝ)⁻¹) ^ m := by
    intro m
    induction m with
    | zero =>
      simp [u, dist_eq_norm]
    | succ m ih =>
      calc dist (u (m + 1)) (u (m + 2))
          = ‖Φ (u m) - Φ (u (m + 1))‖ := by
            simp only [u, Function.iterate_succ_apply', dist_eq_norm]
        _ ≤ (p : ℝ)⁻¹ * ‖u m - u (m + 1)‖ := hΦ_contract _ _
        _ = (p : ℝ)⁻¹ * dist (u m) (u (m + 1)) := by rw [dist_eq_norm]
        _ ≤ (p : ℝ)⁻¹ * (‖(0 : ℤ_[p]) - Φ 0‖ * ((p : ℝ)⁻¹) ^ m) := by gcongr
        _ = ‖(0 : ℤ_[p]) - Φ 0‖ * ((p : ℝ)⁻¹) ^ (m + 1) := by rw [pow_succ']; ring
  have hcauchy : CauchySeq u :=
    cauchySeq_of_le_geometric (p : ℝ)⁻¹ ‖(0 : ℤ_[p]) - Φ 0‖ p_inv_lt_one hu_step
  obtain ⟨z, hz_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hΦ_lim : Tendsto (fun m => Φ (u m)) atTop (𝓝 (Φ z)) := by
    rw [Metric.tendsto_atTop] at hz_lim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hz_lim ε hε
    refine ⟨N, fun m hm => ?_⟩
    calc dist (Φ (u m)) (Φ z) = ‖Φ (u m) - Φ z‖ := dist_eq_norm _ _
      _ ≤ (p : ℝ)⁻¹ * ‖u m - z‖ := hΦ_contract _ _
      _ ≤ 1 * ‖u m - z‖ := by gcongr; exact le_of_lt p_inv_lt_one
      _ = dist (u m) z := by rw [one_mul, dist_eq_norm]
      _ < ε := hN m hm
  have hshift_lim : Tendsto (fun m => Φ (u m)) atTop (𝓝 z) := by
    have h := (tendsto_add_atTop_iff_nat 1).mpr hz_lim
    simpa [u, Function.iterate_succ_apply'] using h
  have hΦ_fix : Φ z = z := tendsto_nhds_unique hΦ_lim hshift_lim
  let w : ℕ → ℤ_[p] := fun j => if j = 0 then z else (invBranch a0)^[k - j] z
  have hw_step : ∀ j : ℕ, j < k →
      OMA.S_mo_143201.chaoticMap p ((w j : ℤ_[p]) : ℚ_[p]) = (w (j + 1) : ℚ_[p]) := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0
      simp only [w, ↓reduceIte, one_ne_zero, Nat.zero_add]
      conv_lhs => rw [← hΦ_fix]
      exact invBranch_map a1 ((invBranch a0)^[k - 1] z)
    · have hkj : k - j = (k - (j + 1)) + 1 := by omega
      simp only [w, hj0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      rw [hkj, Function.iterate_succ_apply']
      exact invBranch_map a0 ((invBranch a0)^[k - (j + 1)] z)
  have horb_le : ∀ j : ℕ, j ≤ k →
      (OMA.S_mo_143201.chaoticMap p)^[j] (z : ℚ_[p]) = (w j : ℚ_[p]) := by
    intro j hj
    induction j with
    | zero => simp [w]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (by omega), hw_step j (by omega)]
  have hper_k : (OMA.S_mo_143201.chaoticMap p)^[k] (z : ℚ_[p]) = (z : ℚ_[p]) := by
    rw [horb_le k le_rfl]
    simp [w]
  refine ⟨z, ⟨hk, hper_k, ?_⟩, ?_⟩
  · intro m hm1 hmk heq
    rw [horb_le m (by omega)] at heq
    have hwm_eq_z : w m = z := Subtype.ext heq
    have hwm_close : ‖w m - (0 : ℤ_[p])‖ < 1 := by
      have hkm : k - m = (k - m - 1) + 1 := by omega
      have hwm_def : w m = invBranch a0 ((invBranch a0)^[k - m - 1] z) := by
        show (if m = 0 then z else (invBranch a0)^[k - m] z) = _
        rw [if_neg (by omega : m ≠ 0)]
        conv_lhs => rw [hkm]
        rw [Function.iterate_succ_apply']
      rw [hwm_def]
      simpa [a0] using invBranch_close a0 ((invBranch a0)^[k - m - 1] z)
    have hz_close : ‖z - (1 : ℤ_[p])‖ < 1 := by
      conv_lhs => rw [← hΦ_fix]
      simpa [a1, Φ] using invBranch_close a1 ((invBranch a0)^[k - 1] z)
    have h1_lt : ‖(1 : ℤ_[p])‖ < 1 := by
      have hsplit : (1 : ℤ_[p]) = (w m - 0) - (z - 1) := by rw [hwm_eq_z]; ring
      rw [hsplit]
      exact lt_of_le_of_lt (norm_sub_le_max _ _) (max_lt hwm_close hz_close)
    rw [norm_one] at h1_lt
    exact lt_irrefl 1 h1_lt
  · intro j
    refine ⟨w (j % k), ?_⟩
    have hmul : ∀ q : ℕ, (OMA.S_mo_143201.chaoticMap p)^[q * k] (z : ℚ_[p]) = (z : ℚ_[p]) := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ih, hper_k]
    have hdiv : j = j % k + (j / k) * k := by
      rw [Nat.mul_comm, Nat.add_comm]
      exact (Nat.div_add_mod j k).symm
    conv_lhs => rw [hdiv]
    rw [Function.iterate_add_apply, hmul (j / k)]
    exact horb_le (j % k) (le_of_lt (Nat.mod_lt j (by omega)))

end Helpers

end OMA.P_mo_143201

theorem OMA.solution : type_of% @OMA.S_mo_143201.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p _ f x n hper
    exact OMA.P_mo_143201.part1 f x n hper
  · intro p q _ hq hpq f x
    exact OMA.P_mo_143201.part2 q hq hpq f x
  · intro p _
    exact ⟨OMA.P_mo_143201.part3_exists_unique, OMA.P_mo_143201.part3_contraction⟩
  · intro p _ k hk
    exact OMA.P_mo_143201.part4 k hk
