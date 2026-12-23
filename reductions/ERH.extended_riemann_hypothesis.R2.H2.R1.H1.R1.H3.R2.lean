import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1

/-
Copyright 2026 Anthropic, PBC

Licensed under the Apache License, Version 2.0 (the License);
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an AS IS BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Based on Levent Alpöge and Claude's proof, as shortened by Luke Sernau and colleagues:
lsernau/grh-lean, grh-compact, commit 72fead102f663d5c7a407964a13dc0cf9d977207.

The arithmetic and centering lemmas below adapt the merged R1 and proofs of
R1.H1, R1.H2 and R1.H4. See their repository history for contributor credit.
-/

/-!
The prime-window input comes from Lib/Analytic/Primes/AuxiliaryPrimes.lean.
It supplies auxiliary and level primes for the covolume input from New/Data/DataExist.lean
and New/Endgame/LongForms.lean. The latter uses Theorems A and B for the short,
almost spanning family and Theorem C for the lower bound on the same family.

We normalize by the long order before the comparison. The lower bound for the
main height alone controls the rank loss, so no estimate of the absolute prime
remainder is needed in the comparison.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1_H3_R2

open ArithmeticFunction.vonMangoldt DirichletCharacter Filter Finset Real
open scoped Classical Topology

/-- A prime in a logarithmic window for powers of a fixed multiple of four.
The exponent bound is polynomial in the window length, not in the prime. -/
def H1 : Prop :=
  ∀ (D K : ℕ) [NeZero D], 4 ∣ D → ∀ᶠ W : ℝ in atTop,
    ∀ k : ℕ, 1 < k → (D : ℝ) ^ k ≤ W ^ K →
      ∀ U ∈ Set.Icc W (W ^ K), ∃ p : ℕ,
        p.Prime ∧ p ≡ 1 [MOD D ^ k] ∧ log p ∈ Set.Icc U (U + W)

/-- The geometric comparison with all orders and heights divided by the long order.
The prime oracle uses the square of the residue-character order to choose the primes.
The bound on the normalized height follows from the crude main-height bound
and the long order dominating `x ^ 99`; the remainder needs no crude bound here. -/
def H2 : Prop :=
  ∀ (M d : ℕ) [NeZero M] [Fact d.Prime], 18480 ∣ M → (M ∣ 2 * (d + 1) ∧ ¬ M ∣ d + 1) →
    ∀ ε : ℝ, 0 < ε / 6 → ε < 1 / 100 → ∀ᶠ x : ℝ in atTop, ∀ e : ℕ,
      let s := (e + 1) * 22
      let m : ℕ := 2 ^ (e + 1)
      let A := 3 ^ (Nat.log 3 s + 5)
      let q : ℕ := A * 2 ^ s
      let Q := M * A * 2 ^ s
      let B := x ^ ε
      let b := exp B
      (m : ℝ) ∈ Set.Icc (√x) (2 * √x) → (s : ℝ) ≤ 32 * log x →
      (∀ U ∈ Set.Icc 0 ((2 ^ s : ℕ) : ℝ), ∃ l : ℕ, l.Prime ∧
        l ≡ 1 [MOD (M * d) ^ (2 * (s + 6))] ∧ log l ∈ Set.Icc U (U + √B)) →
      ∀ (p : 2 ^ (s + 1) ∣ Q) (T : Finset (ZMod Q)ˣ),
      (∀ σ ∈ T, ZMod.unitsMap (dvd_mul_right (M * A) (2 ^ s)) σ = -1) →
      (∀ i j : ℕ, 0 < i → i < j → j ≤ 324 * s → ∀ σ ∈ T, ∀ τ ∈ T, ∀ ρ ∈ T,
        ZMod.unitsMap p (τ / σ) ^ j = ZMod.unitsMap p (ρ / σ) ^ i → ZMod.unitsMap p (τ / σ) = 1) →
      ∀ u : ℝ, 100 * log B ≤ log x → 1e6 * log x ≤ u → 1e6 * u ≤ B → 6 * log u ≤ log B →
      let χ := quadraticChar (ZMod d)
      let κ := (logDeriv (LFunction (χ.ringHomComp (Int.castRingHom ℂ))) 1).re -
        eulerMascheroniConstant - 1
      let F (N : ℕ) (z : ℝ) := (∑ n ∈ Icc 1 ⌊z⌋₊, residueClass (1 : ZMod N) n *
        (1 - (χ n : ℝ)) * ((n : ℝ)⁻¹ - z⁻¹)) - log z / N.totient
      let R := (#T : ℝ) * (F M x - F M (exp u)) + q * (F 1 (exp u) - κ)
      let J := (M.totient : ℝ) * q * B ^ 3
      ∃ h V r δ : ℝ, r ∈ Set.Icc (1 - 4 / b ^ 2) 1 ∧ -(b ^ 2) ≤ h ∧
        δ ≤ 5 * log (1 + b ^ 2) * J ∧ V ≤ r * (h - m * R + B * J) ∧
        h - 3 * (B * J) ≤ V + 2 * δ

open Behrend in
private theorem thick_set :
  ∀ {G H : Type} [CommGroup G] [CommGroup H] (φ : G →* H) (c g : G) (n K L : ℕ),
    0 < L → (L * K) ^ n ≤ orderOf (φ g) →
    ∃ T : Finset G, (∀ σ ∈ T, ∃ e : ℕ, σ = c * g ^ e) ∧
      (K : ℝ) ^ n / (n * (K : ℝ) ^ 2) ≤ #T ∧
      ∀ i j : ℕ, 0 < i → i < j → j ≤ L → ∀ σ ∈ T, ∀ τ ∈ T, ∀ ρ ∈ T,
        φ (τ / σ) ^ j = φ (ρ / σ) ^ i → φ (τ / σ) = 1 := by
  classical
  intro G H _ _ φ c g n M L hL h
  obtain ⟨k, hk⟩ := exists_large_sphere n M
  have := pow_injOn_Iio_orderOf.comp map_injOn fun _ k ↦ h.trans' (finFunctionFinEquiv (⟨_, k ·⟩)).2
  use image (c * g ^ map (L * M) ·) (sphere n M k)
  rw [card_image_iff.2 fun _ a _ b _ ↦ this.mono (fun v k ↦ show ∀ i, _ from fun i ↦ ?_)
    a b ?_] <;> simp_all
    [← map_pow, sphere, Behrend.box, -map_apply, ↓forall_mem_image] <;> try nlinarith [k.1 i]
  intro i j _ o _ u hu x v hv y w hw z H
  obtain ⟨a, ha, rfl⟩ := lt_iff_exists_add.1 o
  have e := @this ((i + a) • v) (by simp; nlinarith [hv ·]) (i • w + a • u)
    (by simp; nlinarith [hu ·, hw ‹_›]) (by simpa [pow_add, pow_mul', ↓div_pow,
    div_eq_iff_eq_mul, ← mul_assoc, -map_apply, -nsmul_eq_mul] using H)
  -- Equal radii force `v = u`: summing the identity below over the digits gives
  -- `(i + a) * a * ∑ l, (u l - v l) ^ 2 = 0`, and every summand is nonnegative.
  zify at x y z
  have s : ∑ l, (i + a) * a * (u l - v l : ℤ) ^ 2 = 0 := by
    rw [sum_congr rfl fun l _ ↦
      show _ = i * (i * (w l : ℤ) ^ 2 + a * u l ^ 2 - (i + a) * v l ^ 2) by
        linear_combination ((i + a) * v l - a * u l + i * w l : ℤ) *
          (mod_cast congrFun e l : ((i + a) * v l : ℤ) = i * w l + a * u l)]
    simp [← mul_sum, sum_add_distrib, sum_sub_distrib, x, y, z, ← add_mul]
  simp [funext fun l ↦ show v l = u l by
    have := (sum_eq_zero_iff_of_nonneg fun l _ ↦ by positivity).1 s l (mem_univ l)
    simp [ha.ne', sub_eq_zero] at this; lia]

namespace Dyadic

open Filter Real

lemma sq_form (c' j : ℕ) :
    ∃ u : ℕ, Odd u ∧ (1 + 4 * c') ^ (2 ^ j) = 1 + 2 ^ j * (4 * c') * u := by
  induction j with
  | zero => exact ⟨1, odd_one, by simp⟩
  | succ j ih =>
    obtain ⟨u, hu, h⟩ := ih
    refine ⟨u + 2 * (2 ^ j * c' * u ^ 2), hu.add_even (even_two_mul _), ?_⟩
    rw [pow_succ, pow_mul, h]
    ring

lemma unit_exists (c s : ℕ) (hc4 : 4 ∣ c) (hc0 : 0 < c) (p : 2 ^ (s + 1) ∣ c * 2 ^ s) :
    ∃ g : (ZMod (c * 2 ^ s))ˣ, ZMod.unitsMap (dvd_mul_right c (2 ^ s)) g = 1 ∧
      2 ^ (s + 1) ≤ orderOf (ZMod.unitsMap p g) * c := by
  obtain ⟨c', rfl⟩ := hc4
  have hodd : Nat.Coprime (1 + 4 * c') 2 :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega))
  have hcop : Nat.Coprime (1 + 4 * c') (4 * c' * 2 ^ s) :=
    Nat.Coprime.mul_right (Nat.coprime_add_self_left.2 (Nat.coprime_one_left _))
      (hodd.pow_right s)
  refine ⟨ZMod.unitOfCoprime (1 + 4 * c') hcop, ?_, ?_⟩
  · ext
    have hc := map_natCast (ZMod.castHom (dvd_mul_right (4 * c') (2 ^ s)) (ZMod (4 * c')))
      (1 + 4 * c')
    have h1 : ((1 + 4 * c' : ℕ) : ZMod (4 * c')) = 1 := by
      rw [Nat.cast_add, ZMod.natCast_self, add_zero, Nat.cast_one]
    rw [h1] at hc
    simpa [ZMod.unitsMap_def] using hc
  · set h := ZMod.unitsMap p (ZMod.unitOfCoprime (1 + 4 * c') hcop) with hh
    have hval : (h : ZMod (2 ^ (s + 1))) = ((1 + 4 * c' : ℕ) : ZMod (2 ^ (s + 1))) := by
      have hc := map_natCast (ZMod.castHom p (ZMod (2 ^ (s + 1)))) (1 + 4 * c')
      simpa [hh, ZMod.unitsMap_def] using hc
    have hdvd : orderOf h ∣ 2 ^ s := by
      have h0 := orderOf_dvd_card (x := h)
      rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ Nat.prime_two] at h0
      simpa using h0
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
    obtain ⟨u, hu, hpow⟩ := sq_form c' j
    have h1 : h ^ (2 ^ j) = 1 := hj ▸ pow_orderOf_eq_one h
    have h2 : (((1 + 4 * c') ^ (2 ^ j) : ℕ) : ZMod (2 ^ (s + 1))) = ((1 : ℕ) : ZMod (2 ^ (s + 1))) := by
      rw [Nat.cast_pow, ← hval, ← Units.val_pow_eq_pow_val, h1]
      simp
    rw [ZMod.natCast_eq_natCast_iff, hpow] at h2
    have h3 : 2 ^ (s + 1) ∣ 2 ^ j * (4 * c') * u := by
      have := (Nat.modEq_iff_dvd' (by omega)).1 h2.symm
      simpa using this
    have hcu : Nat.Coprime (2 ^ (s + 1)) u :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hu.not_two_dvd_nat)
    have h4 : 2 ^ (s + 1) ∣ 2 ^ j * (4 * c') := hcu.dvd_of_dvd_mul_right h3
    have := Nat.le_of_dvd (Nat.mul_pos (pow_pos two_pos j) hc0) h4
    rw [hj]
    exact this

lemma poly_le_two_pow (c m : ℕ) : ∃ T : ℕ, ∀ t ≥ T, c * (t + 1) ^ m ≤ 2 ^ t := by
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt (m + 1) (r := (2 : ℝ)) one_lt_two
  obtain ⟨T0, hT0⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨max T0 (c * 2 ^ m + 1), fun t ht => ?_⟩
  have ht0 : T0 ≤ t := le_trans (le_max_left _ _) ht
  have ht1 : c * 2 ^ m + 1 ≤ t := le_trans (le_max_right _ _) ht
  have h := hT0 t ht0
  have h2pos : (0 : ℝ) < 2 ^ t := by positivity
  rw [div_lt_one h2pos] at h
  have hnat : t ^ (m + 1) < 2 ^ t := by exact_mod_cast h
  have hle : (t + 1) ^ m ≤ (2 * t) ^ m := Nat.pow_le_pow_left (by omega) m
  calc c * (t + 1) ^ m ≤ c * (2 * t) ^ m := Nat.mul_le_mul_left c hle
    _ = c * 2 ^ m * t ^ m := by rw [mul_pow]; ring
    _ ≤ t * t ^ m := Nat.mul_le_mul_right _ (by omega)
    _ = t ^ (m + 1) := by ring
    _ ≤ 2 ^ t := hnat.le

lemma cube_le_exp (z : ℝ) (hz : 0 ≤ z) : z ^ 3 / 27 ≤ exp z := by
  have h := Real.add_one_le_exp (z / 3)
  have h3 : exp z = exp (z / 3) ^ 3 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [h3]
  calc z ^ 3 / 27 = (z / 3) ^ 3 := by ring
    _ ≤ exp (z / 3) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3

end Dyadic

private theorem dyadic_parameters :
  ∀ (M : ℕ) [NeZero M], 18480 ∣ M → ∀ ε : ℝ, 0 < ε / 6 → ε < 1 / 100 →
    ∀ᶠ x : ℝ in atTop,
      let B := x ^ ε
      let v := x ^ (ε / 6)
      (1e6 * log x) ^ 2 ≤ v ∧ 100 * log B ≤ log x ∧ 1e6 * v ≤ B ∧ 6 * log v ≤ log B ∧
      ∃ e : ℕ, let s := (e + 1) * 22
        let A := 3 ^ (Nat.log 3 s + 5)
        let Q := M * A * 2 ^ s
        ((2 ^ (e + 1) : ℕ) : ℝ) ∈ Set.Icc (√x) (2 * √x) ∧ (s : ℝ) ≤ 32 * log x ∧
        ∃ (p : 2 ^ (s + 1) ∣ Q) (g : (ZMod Q)ˣ) (n K : ℕ),
          ZMod.unitsMap (dvd_mul_right (M * A) (2 ^ s)) g = 1 ∧
          (324 * s * K) ^ n ≤ orderOf (ZMod.unitsMap p g) ∧
          ((A * 2 ^ s : ℕ) : ℝ) / B ≤ (K : ℝ) ^ n / (n * (K : ℝ) ^ 2) := by
  intro M _ hM ε hε6 hε1
  have hε : 0 < ε := by linarith
  have hM0 : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  obtain ⟨q, hq⟩ := exists_nat_gt (1 / ε)
  have hq0 : (0 : ℝ) < q := lt_trans (by positivity) hq
  have hqε : 1 < ε * q := by
    rw [div_lt_iff₀ hε] at hq
    linarith
  have hqn : 0 < q := by exact_mod_cast hq0
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = 8 * q := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = 22 * r := ⟨_, rfl⟩
  have hr0 : 0 < r := by omega
  have hd0 : 0 < d := by omega
  obtain ⟨T, hT⟩ := Dyadic.poly_le_two_pow
    ((324 * (22 * r)) ^ (d + 2) * M * (243 * (22 * r)) * (d + 2)) (d + 2 + 1)
  have h6 : (1e6 : ℝ) = 1000000 := by norm_num
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop
    (1000000000000 * (18 / ε) ^ 3 + 2000000 / ε + 2 * ((r : ℝ) * (T + d) + 2) + 2),
    eventually_gt_atTop (1 : ℝ)] with x hy hx1
  have hx0 : 0 < x := by linarith
  obtain ⟨y, hydef⟩ : ∃ y : ℝ, y = log x := ⟨_, rfl⟩
  rw [← hydef] at hy
  have hl2a := Real.log_two_gt_d9
  have hl2b := Real.log_two_lt_d9
  have hpos1 : (0 : ℝ) ≤ 1000000000000 * (18 / ε) ^ 3 := by positivity
  have hpos2 : (0 : ℝ) ≤ 2000000 / ε := by positivity
  have hpos3 : (0 : ℝ) ≤ 2 * ((r : ℝ) * (T + d) + 2) := by positivity
  have hy1 : 1000000000000 * (18 / ε) ^ 3 ≤ y := by linarith
  have hy2 : 2000000 / ε ≤ y := by linarith
  have hy3 : 2 * ((r : ℝ) * (T + d) + 2) ≤ y := by linarith
  have hy4 : 2 ≤ y := by linarith
  have hB : x ^ ε = exp (y * ε) := by rw [Real.rpow_def_of_pos hx0, hydef]
  have hv : x ^ (ε / 6) = exp (y * (ε / 6)) := by rw [Real.rpow_def_of_pos hx0, hydef]
  have hsq : √x = exp (y / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx0, hydef]
    congr 1
    ring
  -- the first four conjuncts
  have c1 : (1e6 * log x) ^ 2 ≤ x ^ (ε / 6) := by
    rw [hv, h6, ← hydef]
    have hc := Dyadic.cube_le_exp (y * (ε / 6)) (by positivity)
    have hk : 1000000000000 ≤ y * (ε / 18) ^ 3 := by
      have h := mul_le_mul_of_nonneg_right hy1 (by positivity : (0 : ℝ) ≤ (ε / 18) ^ 3)
      have e : (1000000000000 : ℝ) * (18 / ε) ^ 3 * (ε / 18) ^ 3 = 1000000000000 := by
        field_simp
      linarith
    have h2 := mul_le_mul_of_nonneg_right hk (sq_nonneg y)
    have e2 : (y * (ε / 6)) ^ 3 / 27 = y * (ε / 18) ^ 3 * y ^ 2 := by ring
    have e3 : (1000000 * y) ^ 2 = 1000000000000 * y ^ 2 := by ring
    linarith
  have c2 : 100 * log (x ^ ε) ≤ log x := by
    rw [Real.log_rpow hx0, ← hydef]
    have := mul_le_mul_of_nonneg_right hε1.le (by linarith : (0 : ℝ) ≤ y)
    linarith
  have c3 : 1e6 * x ^ (ε / 6) ≤ x ^ ε := by
    have hsplit : x ^ ε = x ^ (ε / 6) * x ^ (5 * ε / 6) := by
      rw [← Real.rpow_add hx0]
      congr 1
      ring
    have hbig : (1e6 : ℝ) ≤ x ^ (5 * ε / 6) := by
      rw [Real.rpow_def_of_pos hx0, ← hydef, h6]
      have h1 := Real.add_one_le_exp (y * (5 * ε / 6))
      have h2 := mul_le_mul_of_nonneg_right hy2 (by positivity : (0 : ℝ) ≤ 5 * ε / 6)
      have e : (2000000 : ℝ) / ε * (5 * ε / 6) = 5000000 / 3 := by field_simp; ring
      linarith
    rw [hsplit, mul_comm]
    exact mul_le_mul_of_nonneg_left hbig (Real.rpow_nonneg hx0.le _)
  have c4 : 6 * log (x ^ (ε / 6)) ≤ log (x ^ ε) := by
    rw [Real.log_rpow hx0, Real.log_rpow hx0]
    linarith
  -- the exponent E
  obtain ⟨E, hEdef⟩ : ∃ E : ℕ, E = ⌈y / (2 * log 2)⌉₊ := ⟨_, rfl⟩
  have hlogpos : 0 < log 2 := by linarith
  have hEge : y / (2 * log 2) ≤ E := by rw [hEdef]; exact Nat.le_ceil _
  have hElt : (E : ℝ) < y / (2 * log 2) + 1 := by
    rw [hEdef]; exact Nat.ceil_lt_add_one (by positivity)
  have hE1 : y / 2 ≤ E * log 2 := by
    rw [div_le_iff₀ (by positivity)] at hEge
    linarith
  have hE2 : E * log 2 < y / 2 + log 2 := by
    have h := mul_lt_mul_of_pos_right hElt hlogpos
    have e1 : (y / (2 * log 2) + 1) * log 2 = y / 2 + log 2 := by field_simp
    linarith
  have h2E : ((2 ^ E : ℕ) : ℝ) = exp (E * log 2) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log two_pos, Real.rpow_natCast]
    push_cast
    rfl
  have hmem : ((2 ^ E : ℕ) : ℝ) ∈ Set.Icc (√x) (2 * √x) := by
    rw [h2E, hsq]
    constructor
    · exact Real.exp_le_exp.mpr hE1
    · have e : 2 * exp (y / 2) = exp (y / 2 + log 2) := by
        rw [Real.exp_add, Real.exp_log two_pos]; ring
      rw [e]
      exact Real.exp_le_exp.mpr hE2.le
  have hEnn : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have hEbig : (r : ℝ) * (T + d) + 2 ≤ E := by
    have h := mul_le_mul_of_nonneg_left hl2b.le hEnn
    have : y / 2 ≤ E := by linarith
    linarith
  have hEbigN : r * (T + d) + 2 ≤ E := by exact_mod_cast hEbig
  have hs32 : ((E * 22 : ℕ) : ℝ) ≤ 32 * log x := by
    rw [← hydef]
    push_cast
    have h073 : y / (2 * log 2) ≤ 73 / 100 * y := by
      rw [div_le_iff₀ (by positivity)]
      have h := mul_le_mul_of_nonneg_left hl2a.le (by linarith : (0 : ℝ) ≤ y)
      linarith
    linarith
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = E / r := ⟨_, rfl⟩
  have htl : r * t ≤ E := by rw [ht]; exact Nat.mul_div_le E r
  have htu : E < r * t + r := by
    have h := Nat.lt_mul_div_succ E hr0
    rw [mul_add, mul_one, ← ht] at h
    exact h
  have htT : T + d ≤ t := by
    rw [ht, Nat.le_div_iff_mul_le hr0, mul_comm]
    linarith
  have ht_le_E : t ≤ E := le_trans (Nat.le_mul_of_pos_left t hr0) htl
  -- lower bound for B
  have hBlow : ((2 ^ (8 * t) : ℕ) : ℝ) ≤ x ^ ε := by
    rw [hB]
    have e : ((2 ^ (8 * t) : ℕ) : ℝ) = exp (((8 * t : ℕ) : ℝ) * log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log two_pos]
      push_cast
      rfl
    rw [e]
    apply Real.exp_le_exp.mpr
    have hrt : (8 : ℝ) * t * q ≤ E := by
      have h : 8 * t * q ≤ E := by
        rw [hr] at htl
        calc 8 * t * q = 8 * q * t := by ring
          _ ≤ E := htl
      exact_mod_cast h
    have hE2' : (2 : ℝ) ≤ E := by
      have : (0 : ℝ) ≤ (r : ℝ) * (T + d) := by positivity
      linarith
    have h1 : E * log 2 ≤ y := by linarith
    have ht0 : (0 : ℝ) ≤ 8 * t * log 2 := by positivity
    have h2 := mul_le_mul_of_nonneg_left hqε.le ht0
    have h3 := mul_le_mul_of_nonneg_right hrt (by positivity : (0 : ℝ) ≤ ε * log 2)
    have h4 := mul_le_mul_of_nonneg_right h1 hε.le
    push_cast
    linarith
  -- the sizes
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = E * 22 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 3 ^ (Nat.log 3 s + 5) := ⟨_, rfl⟩
  have hs0 : s ≠ 0 := by omega
  have hA1 : A ≤ 243 * s := by
    rw [hA, pow_add]
    have := Nat.pow_log_le_self 3 hs0
    omega
  have hA0 : 0 < A := by rw [hA]; positivity
  have h4 : 4 ∣ M * A := Dvd.dvd.mul_right (dvd_trans (by norm_num) hM) A
  have hc0 : 0 < M * A := Nat.mul_pos hM0 hA0
  have p : 2 ^ (s + 1) ∣ M * A * 2 ^ s := by
    rw [pow_succ, mul_comm (2 ^ s) 2]
    exact mul_dvd_mul (dvd_trans (by norm_num) h4) dvd_rfl
  obtain ⟨g, hg1, hgo⟩ := Dyadic.unit_exists (M * A) s h4 hc0 p
  -- the parameters
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = 22 * E - 7 * t := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = a / d := ⟨_, rfl⟩
  have ha_eq : a + 7 * t = 22 * E := by omega
  have hwd : w * d ≤ a := by rw [hw]; exact Nat.div_mul_le_self a d
  have hwd2 : a < d * (w + 1) := by rw [hw]; exact Nat.lt_mul_div_succ a hd0
  have hwt : w ≤ t := by
    have h1 : d * w < d * (t + 1) := by
      have e : d * (t + 1) = 22 * (r * t + r) := by rw [hd]; ring
      rw [e, mul_comm]
      omega
    have := Nat.lt_of_mul_lt_mul_left h1
    omega
  have hI : t + s ≤ 8 * t + (w + 1) * d := by
    rw [hs, mul_comm (w + 1) d]
    omega
  have hII : t + (w + 1) * (d + 2) ≤ s + 1 := by
    have e : (w + 1) * (d + 2) = w * d + 2 * w + d + 2 := by ring
    rw [hs, e]
    omega
  have hJ := hT t (by omega)
  have hjunk : (324 * s) ^ (d + 2) * M * (243 * s) * (d + 2) ≤ 2 ^ t := by
    refine le_trans ?_ hJ
    have e : r * (t + 1) = r * t + r := by ring
    have h1 : 324 * s ≤ 324 * (22 * r) * (t + 1) := by
      rw [hs, mul_assoc, mul_assoc, e]
      omega
    have h2 : 243 * s ≤ 243 * (22 * r) * (t + 1) := by
      rw [hs, mul_assoc, mul_assoc, e]
      omega
    calc (324 * s) ^ (d + 2) * M * (243 * s) * (d + 2)
        ≤ (324 * (22 * r) * (t + 1)) ^ (d + 2) * M * (243 * (22 * r) * (t + 1)) * (d + 2) := by
          gcongr
      _ = (324 * (22 * r)) ^ (d + 2) * M * (243 * (22 * r)) * (d + 2) * (t + 1) ^ (d + 2 + 1) := by
          rw [mul_pow, pow_succ (t + 1)]
          ring
  have hR1 : (324 * s * 2 ^ (w + 1)) ^ (d + 2) ≤ orderOf (ZMod.unitsMap p g) := by
    have hjunk1 : (324 * s) ^ (d + 2) * (M * A) ≤ 2 ^ t := by
      refine le_trans ?_ hjunk
      calc (324 * s) ^ (d + 2) * (M * A) = (324 * s) ^ (d + 2) * M * A * 1 := by ring
        _ ≤ (324 * s) ^ (d + 2) * M * (243 * s) * (d + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hA1) (by omega)
    have h : (324 * s * 2 ^ (w + 1)) ^ (d + 2) * (M * A) ≤
        orderOf (ZMod.unitsMap p g) * (M * A) := by
      calc (324 * s * 2 ^ (w + 1)) ^ (d + 2) * (M * A)
          = (324 * s) ^ (d + 2) * (M * A) * 2 ^ ((w + 1) * (d + 2)) := by
            rw [mul_pow, ← pow_mul]; ring
        _ ≤ 2 ^ t * 2 ^ ((w + 1) * (d + 2)) := Nat.mul_le_mul_right _ hjunk1
        _ = 2 ^ (t + (w + 1) * (d + 2)) := (pow_add 2 t _).symm
        _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right two_pos hII
        _ ≤ _ := hgo
    exact Nat.le_of_mul_le_mul_right h hc0
  have hR2 : (d + 2) * A * 2 ^ s ≤ 2 ^ (8 * t) * (2 ^ (w + 1)) ^ d := by
    have hjunk2 : (d + 2) * A ≤ 2 ^ t := by
      refine le_trans ?_ hjunk
      have h1 : 1 ≤ (324 * s) ^ (d + 2) * M :=
        Nat.mul_pos (pow_pos (by omega) _) hM0
      calc (d + 2) * A = 1 * A * (d + 2) := by ring
        _ ≤ (324 * s) ^ (d + 2) * M * (243 * s) * (d + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 hA1)
    calc (d + 2) * A * 2 ^ s ≤ 2 ^ t * 2 ^ s := Nat.mul_le_mul_right _ hjunk2
      _ = 2 ^ (t + s) := (pow_add 2 t s).symm
      _ ≤ 2 ^ (8 * t + (w + 1) * d) := Nat.pow_le_pow_right two_pos hI
      _ = 2 ^ (8 * t) * (2 ^ (w + 1)) ^ d := by rw [pow_add, pow_mul 2 (w + 1) d]
  set K : ℝ := ((2 ^ (w + 1) : ℕ) : ℝ) with hKdef
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hR2r : (((d + 2) * A * 2 ^ s : ℕ) : ℝ) ≤ ((2 ^ (8 * t) : ℕ) : ℝ) * K ^ d := by
    rw [hKdef, ← Nat.cast_pow, ← Nat.cast_mul]
    exact_mod_cast hR2
  have e1 : (((d + 2) * A * 2 ^ s : ℕ) : ℝ) = ((d + 2 : ℕ) : ℝ) * ((A * 2 ^ s : ℕ) : ℝ) := by
    push_cast; ring
  rw [e1] at hR2r
  have c7 : ((A * 2 ^ s : ℕ) : ℝ) / x ^ ε ≤ K ^ (d + 2) / (((d + 2 : ℕ) : ℝ) * K ^ 2) := by
    have hBpos : 0 < x ^ ε := Real.rpow_pos_of_pos hx0 ε
    have hKpos : 0 < K := by rw [hKdef]; positivity
    rw [div_le_div_iff₀ hBpos (by positivity), pow_add]
    have h1 := mul_le_mul_of_nonneg_right hR2r (pow_nonneg hK 2)
    have h2 := mul_le_mul_of_nonneg_right hBlow (mul_nonneg (pow_nonneg hK d) (pow_nonneg hK 2))
    linarith
  obtain ⟨e, rfl⟩ : ∃ e, E = e + 1 := ⟨E - 1, by omega⟩
  subst hs
  subst hA
  exact ⟨c1, c2, c3, c4, e, hmem, hs32, p, g, d + 2, 2 ^ (w + 1), hg1, hR1, c7⟩

private theorem logDeriv_triv : logDeriv (LFunctionTrivChar₁ 1) 1 = (eulerMascheroniConstant : ℂ) := by
  have hf1 : LFunctionTrivChar₁ 1 1 = 1 := by simp
  have hd : HasDerivAt (LFunctionTrivChar₁ 1) (deriv (LFunctionTrivChar₁ 1) 1) 1 :=
    ((differentiable_LFunctionTrivChar₁ 1) 1).hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope] at hd
  have h2 : Tendsto (slope (LFunctionTrivChar₁ 1) 1) (𝓝[≠] 1) (𝓝 (eulerMascheroniConstant : ℂ)) := by
    refine tendsto_riemannZeta_sub_one_div.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    rw [slope_def_field, hf1]
    simp only [LFunctionTrivChar₁, Function.update_of_ne hs, LFunctionTrivChar, LFunction_modOne_eq]
    field_simp
  rw [logDeriv_apply, hf1, div_one]
  exact tendsto_nhds_unique hd h2

private theorem chi_ne_one (d : ℕ) [Fact d.Prime] (hd : d ≠ 2) :
    ((quadraticChar (ZMod d)).ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ d) ≠ 1 := by
  intro h
  have hc : ringChar (ZMod d) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hd
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one hc
  have ha0 : a ≠ 0 := by
    intro h0; rw [h0, quadraticChar_zero] at ha; norm_num at ha
  have h2 := congrArg (fun χ : DirichletCharacter ℂ d => χ a) h
  simp only [MulChar.ringHomComp_apply, ha, MulChar.one_apply (Ne.isUnit ha0)] at h2
  norm_num at h2

private theorem L_changeLevel (d : ℕ) [Fact d.Prime] (ψ : DirichletCharacter ℂ d) (hψ : ψ ≠ 1) :
    LFunction (changeLevel (dvd_mul_left d 1) ψ) = LFunction ψ := by
  funext s
  rw [LFunction_changeLevel _ ψ (Or.inl hψ)]
  rw [prod_eq_one, mul_one]
  intro p hp
  have hpd : p = d := by
    have hp' := Nat.dvd_of_mem_primeFactors hp
    rw [one_mul] at hp'
    exact (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) (Fact.out)).mp hp'
  subst hpd
  simp [MulChar.map_zero]


/-- The prime-window modulus has log size at most a fixed multiple of `log x`. -/
private theorem modulus_bound {D K s : ℕ} {x η : ℝ} (hD : 0 < (D : ℝ))
    (hx : 0 < x) (hl : 1 ≤ log x) (hs : (s : ℝ) ≤ 32 * log x)
    (hK : 76 * log (D : ℝ) ≤ (K : ℝ) * η) :
    (D : ℝ) ^ (2 * (s + 6) : ℕ) ≤ (x ^ η) ^ K := by
  have hs' : ((2 * (s + 6) : ℕ) : ℝ) ≤ 76 * log x := by
    push_cast
    linarith
  apply (Real.log_le_log_iff (pow_pos hD _) (pow_pos (Real.rpow_pos_of_pos hx η) _)).mp
  rw [Real.log_pow, Real.log_pow, Real.log_rpow hx]
  calc
    _ ≤ (76 * log x) * log D := mul_le_mul_of_nonneg_right hs' (Real.log_natCast_nonneg D)
    _ = (76 * log D) * log x := by ring
    _ ≤ ((K : ℝ) * η) * log x := mul_le_mul_of_nonneg_right hK (by linarith)
    _ = _ := by ring

/-- Pad a window on the left to the minimum start `W`; its original upper endpoint
is still respected when the allowance is at least `2 * W`. -/
private theorem pad_window {D k K : ℕ} {W H U : ℝ}
    (prime : ∀ L ∈ Set.Icc W (W ^ K), ∃ p : ℕ,
      p.Prime ∧ p ≡ 1 [MOD D ^ k] ∧ log p ∈ Set.Icc L (L + W))
    (hW : 0 ≤ W) (hWmax : W ≤ W ^ K) (hH : 2 * W ≤ H)
    (hU : U ∈ Set.Icc 0 (W ^ K)) :
    ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD D ^ k] ∧ log p ∈ Set.Icc U (U + H) := by
  obtain ⟨p, hp, hmod, hlog⟩ :=
    prime (max W U) ⟨le_max_left _ _, max_le hWmax hU.2⟩
  have hs : max W U ≤ U + W := max_le (by linarith [hU.1]) (by linarith)
  exact ⟨p, hp, hmod, (le_max_right _ _).trans hlog.1, by linarith only [hH, hs, hlog.2]⟩

/-- Normalize the numerical output of the short and long form bounds for an order
`a ≥ exp B`. A crude lower bound for the main height suffices; no crude remainder
estimate is used. This is the bridge from the unnormalized geometry to H2. -/
theorem normalize_covolume_witness {x B a J m raw h V r δ : ℝ}
    (hx : 0 < x) (ha : exp B ≤ a) (hxB : 99 * log x ≤ B)
    (hh : -((exp B) ^ 2) * x ^ 99 ≤ h)
    (hδ : δ ≤ 5 * log (1 + (exp B) ^ 2) * (a * J))
    (hV : V ≤ r * (h - m * raw + B * (a * J)))
    (hL : h - 3 * (B * (a * J)) ≤ V + 2 * δ) :
    -((exp B) ^ 2) ≤ h / a ∧ δ / a ≤ 5 * log (1 + (exp B) ^ 2) * J ∧
      V / a ≤ r * (h / a - m * (raw / a) + B * J) ∧
      h / a - 3 * (B * J) ≤ V / a + 2 * (δ / a) := by
  have ha0 : 0 < a := (exp_pos B).trans_le ha
  have hxa : x ^ 99 ≤ a := calc
    x ^ 99 = exp (99 * log x) := by
      simpa only [Nat.cast_ofNat, Real.exp_log hx] using (Real.exp_nat_mul (log x) 99).symm
    _ ≤ exp B := Real.exp_le_exp.mpr hxB
    _ ≤ a := ha
  refine ⟨(le_div_iff₀ ha0).2 ?_, (div_le_iff₀ ha0).2 ?_, (div_le_iff₀ ha0).2 ?_, ?_⟩
  · exact (mul_le_mul_of_nonpos_left hxa (neg_nonpos.mpr (sq_nonneg _))).trans hh
  · exact hδ.trans_eq (by ring)
  · exact hV.trans_eq (by field_simp [ha0.ne'] <;> ring)
  · apply (mul_le_mul_iff_right₀ ha0).mp
    calc
      _ = h - 3 * (B * (a * J)) := by field_simp [ha0.ne'] <;> ring
      _ ≤ V + 2 * δ := hL
      _ = _ := by field_simp [ha0.ne'] <;> ring

/-- The comparison does not need an absolute bound on the prime remainder.
Keep the rank on the remainder term until after cancelling the common height. -/
private theorem compare_normalized {B J m R h V r δ : ℝ} (hB : 100 ≤ B) (hJ : 1 ≤ J)
    (hr : r ∈ Set.Icc (1 - 4 / (exp B) ^ 2) 1) (hh : -((exp B) ^ 2) ≤ h)
    (hδ : δ ≤ 5 * log (1 + (exp B) ^ 2) * J)
    (hV : V ≤ r * (h - m * R + B * J)) (hL : h - 3 * (B * J) ≤ V + 2 * δ) :
    m * R ≤ B ^ 2 * J := by
  let b := exp B
  have hb0 : 0 < b := Real.exp_pos B
  have hrlo : 1 - 4 / b ^ 2 ≤ r := hr.1
  change -(b ^ 2) ≤ h at hh
  change δ ≤ 5 * log (1 + b ^ 2) * J at hδ
  have hb3 : 3 ≤ b := by dsimp [b]; linarith [Real.add_one_le_exp B]
  have hb8 : 8 ≤ b ^ 2 := by nlinarith only [hb3, sq_nonneg (b - 3)]
  have hhalf : 1 / 2 ≤ r := by
    have hf : 4 / b ^ 2 ≤ 1 / 2 := (div_le_iff₀ (by positivity)).2 (by linarith)
    linarith only [hrlo, hf]
  have hcost : (1 - r) * (-h) ≤ 4 := calc
    _ ≤ (1 - r) * b ^ 2 := mul_le_mul_of_nonneg_left (by linarith only [hh])
      (sub_nonneg.mpr hr.2)
    _ ≤ (4 / b ^ 2) * b ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hrlo]) (sq_nonneg b)
    _ = 4 := div_mul_cancel₀ _ (by positivity)
  have hlog : log (1 + b ^ 2) ≤ 3 * B := calc
    _ ≤ log (b * b ^ 2) := by
      apply Real.log_le_log (by positivity)
      calc
        1 + b ^ 2 ≤ 2 * b ^ 2 := by linarith only [hb8]
        _ ≤ b * b ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [hb3]) (sq_nonneg b)
    _ = 3 * B := by dsimp [b]; rw [Real.log_mul (exp_pos B).ne' (by positivity),
      Real.log_pow, Real.log_exp]; ring
  have hδ' : δ ≤ 5 * (3 * B) * J :=
    hδ.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by norm_num))
      (by linarith))
  have hrJ : r * (B * J) ≤ B * J := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hr.2 (mul_nonneg (by linarith) (by linarith))
  have hsum := hL.trans (add_le_add hV (le_refl (2 * δ)))
  rw [show r * (h - m * R + B * J) =
    h + (1 - r) * (-h) - r * (m * R) + r * (B * J) by ring] at hsum
  have hraw : r * (m * R) ≤ 34 * B * J + 4 := by linarith only [hsum, hcost, hδ', hrJ]
  have hc : 34 * B + 4 ≤ (1 / 2) * B ^ 2 := by nlinarith only [hB, sq_nonneg (B - 100)]
  have hJn : 0 ≤ J := by linarith
  apply le_of_mul_le_mul_left _ (by linarith only [hhalf] : 0 < r)
  calc
    _ ≤ 34 * B * J + 4 := hraw
    _ ≤ (34 * B + 4) * J := by linarith only [hJ]
    _ ≤ ((1 / 2) * B ^ 2) * J := mul_le_mul_of_nonneg_right hc hJn
    _ = (1 / 2) * (B ^ 2 * J) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hhalf (mul_nonneg (sq_nonneg B) hJn)

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1.H3 := by
  intro primes geometry M d _ _ hM hd χ L₀ C w S R ε hε hsmall
  let κ := (logDeriv (LFunction (χ.ringHomComp (Int.castRingHom ℂ))) 1).re -
    eulerMascheroniConstant - 1
  let F (N : ℕ) (z : ℝ) := (∑ n ∈ Icc 1 ⌊z⌋₊, residueClass (1 : ZMod N) n *
    (1 - (χ n : ℝ)) * ((n : ℝ)⁻¹ - z⁻¹)) - log z / N.totient
  have hF (N : ℕ) [NeZero N] (z : ℝ) : R N z = F N z - C N := by
    have hsm := OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1.smoothing_identity (w N) z
    change S N 0 z - S N 1 z = _ at hsm
    change (S N 0 z - S N 1 z) - log z / N.totient - C N = _
    rw [hsm]
  have hd2 : d ≠ 2 := by
    rintro rfl
    have hh : 18480 ≤ M := Nat.le_of_dvd (NeZero.pos M) hM
    have := Nat.le_of_dvd (by norm_num) hd.1
    omega
  have hC1 : C 1 = κ := by
    have hχ := chi_ne_one d hd2
    simp only [C, κ, L₀]
    rw [sum_eq_single (1 : DirichletCharacter ℂ 1) (fun b _ hb => absurd (level_one b) hb)
      (fun h => absurd (mem_univ _) h)]
    have htw : (changeLevel (dvd_mul_right 1 d) (1 : DirichletCharacter ℂ 1)) *
        changeLevel (dvd_mul_left d 1) ((quadraticChar (ZMod d)).ringHomComp (Int.castRingHom ℂ)) =
        changeLevel (dvd_mul_left d 1) ((quadraticChar (ZMod d)).ringHomComp (Int.castRingHom ℂ)) := by
      rw [map_one]; exact one_mul _
    rw [htw, if_pos rfl, if_neg (fun h => hχ ((changeLevel_eq_one_iff _).mp h)),
      L_changeLevel d _ hχ, logDeriv_triv]
    simp
    rfl
  let D : ℕ := M * d
  have hdp := (Fact.out : d.Prime).pos
  have hDpos : 0 < D := Nat.mul_pos (NeZero.pos M) hdp
  have hD2 : 2 ≤ D := calc
    2 ≤ d := (Fact.out : d.Prime).two_le
    _ = 1 * d := by simp
    _ ≤ D := Nat.mul_le_mul_right _ (NeZero.pos M)
  have hdiv4 : 4 ∣ D := dvd_mul_of_dvd_left (dvd_trans (by norm_num : 4 ∣ 18480) hM) d
  obtain ⟨K, hK⟩ := exists_nat_gt (max (1 : ℝ) (76 * log (D : ℝ) / (ε / 6)))
  have hK1 : 1 ≤ K := by
    exact_mod_cast (le_max_left (1 : ℝ) (76 * log (D : ℝ) / (ε / 6))).trans hK.le
  have hKlog : 76 * log (D : ℝ) ≤ (K : ℝ) * (ε / 6) :=
    (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hK) |>.le
  have hvTop := tendsto_rpow_atTop hε
  have hprimeEv := hvTop.eventually (@primes D K ⟨hDpos.ne'⟩ hdiv4)
  filter_upwards [dyadic_parameters M hM ε hε hsmall, geometry M d hM hd ε hε hsmall,
    hprimeEv, hvTop.eventually_ge_atTop (2 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (1 : ℝ)] with x data geom prime hv2 hxlog hx
  obtain ⟨hwindow, hfirst, hupper, hsix, e, hm, hs, p, g, n, K₁, hg, horder, hdensity⟩ := data
  let s := (e + 1) * 22
  let A := 3 ^ (Nat.log 3 s + 5)
  let q : ℕ := A * 2 ^ s
  let m : ℕ := 2 ^ (e + 1)
  let B := x ^ ε
  let v := x ^ (ε / 6)
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hv0 : 0 ≤ v := by linarith only [show (2 : ℝ) ≤ v from hv2]
  have hvK : v ≤ v ^ K := le_self_pow₀ (by linarith only [show (2 : ℝ) ≤ v from hv2]) (by omega)
  have hmod : (D : ℝ) ^ (2 * (s + 6) : ℕ) ≤ v ^ K :=
    modulus_bound (by exact_mod_cast hDpos) hx0 hxlog hs hKlog
  have h2s : ((2 ^ s : ℕ) : ℝ) ≤ v ^ K := calc
    _ ≤ (D : ℝ) ^ s := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hD2) _
    _ ≤ (D : ℝ) ^ (2 * (s + 6) : ℕ) :=
      pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ D by omega)) (by omega)
    _ ≤ _ := hmod
  have hvpow : v ^ (6 : ℕ) = B := by
    dsimp [v, B]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    congr 1
    push_cast
    ring
  have hwide : 2 * v ≤ √B := by
    have hsq : 2 ≤ v ^ 2 := by nlinarith only [show (2 : ℝ) ≤ v from hv2, sq_nonneg (v - 2)]
    rw [← hvpow, show v ^ 6 = (v ^ 3) ^ 2 by ring, Real.sqrt_sq (pow_nonneg hv0 _)]
    calc
      2 * v = v * 2 := by ring
      _ ≤ v * v ^ 2 := mul_le_mul_of_nonneg_left hsq hv0
      _ = v ^ 3 := by ring
  have hpwin (U : ℝ) (hu : U ∈ Set.Icc 0 ((2 ^ s : ℕ) : ℝ)) :
      ∃ l : ℕ, l.Prime ∧ l ≡ 1 [MOD D ^ (2 * (s + 6))] ∧
        log l ∈ Set.Icc U (U + √B) :=
    pad_window (prime (2 * (s + 6)) (by omega) hmod) hv0 hvK hwide ⟨hu.1, hu.2.trans h2s⟩
  have hs0 : 0 < 324 * s := by dsimp [s]; positivity
  obtain ⟨T, hcoset, hcard, hsparse⟩ :=
    thick_set (ZMod.unitsMap p) (-1) g n K₁ (324 * s) hs0 horder
  have hclass : ∀ σ ∈ T, ZMod.unitsMap (dvd_mul_right (M * A) (2 ^ s)) σ = -1 := by
    intro σ hσ
    obtain ⟨j, rfl⟩ := hcoset σ hσ
    rw [map_mul, map_pow, hg, one_pow, mul_one]
    apply Units.ext
    simp [ZMod.unitsMap]
  have hB0 : 0 < B := Real.rpow_pos_of_pos hx0 _
  have hq : 0 < (q : ℝ) := by dsimp [q, A]; positivity
  have hdens : (q : ℝ) / B ≤ T.card := hdensity.trans hcard
  have hk : 0 < (T.card : ℝ) := (div_pos hq hB0).trans_le hdens
  refine ⟨m, (q : ℝ) / T.card, hm.1, ⟨(div_pos hq hk).le, (div_le_iff₀ hk).2 ?_⟩, ?_⟩
  · change (q : ℝ) ≤ B * T.card
    rw [mul_comm B]
    exact (div_le_iff₀ hB0).1 hdens
  intro u hu
  have hu0 : 0 < u := lt_of_lt_of_le (by linarith only [hxlog] : 0 < 1e6 * log x) hu.1
  have huv := hu.2.trans hwindow
  have huB : 1e6 * u ≤ B := (mul_le_mul_of_nonneg_left huv (by norm_num)).trans hupper
  have hlog : 6 * log u ≤ log B :=
    (mul_le_mul_of_nonneg_left (Real.log_le_log hu0 huv) (by norm_num)).trans hsix
  obtain ⟨h, V, r, δ, hr, hh, hδ, hV, hL⟩ :=
    geom e hm hs hpwin p T hclass hsparse u hfirst hu.1 huB hlog
  have hu1 : 1 ≤ u := by linarith only [hxlog, hu.1]
  have hB : 100 ≤ B := by linarith only [hu1, huB]
  have hφ : 1 ≤ (M.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos M)
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast (show 0 < q by exact_mod_cast hq)
  let J := (M.totient : ℝ) * q * B ^ 3
  have hJ : 1 ≤ J := calc
    (1 : ℝ) = 1 * 1 * 1 := by ring
    _ ≤ J := by
      dsimp [J]
      gcongr
      exact one_le_pow₀ (by linarith only [hB] : 1 ≤ B)
  let R' := (T.card : ℝ) * (F M x - F M (exp u)) + (q : ℝ) * (F 1 (exp u) - κ)
  change V ≤ r * (h - (m : ℝ) * R' + B * J) at hV
  have hR' : R' = (T.card : ℝ) * (R M x - R M (exp u)) + (q : ℝ) * R 1 (exp u) := by
    dsimp only [R']
    rw [hF M x, hF M (exp u), hF 1 (exp u), hC1]
    ring
  have hbound := compare_normalized hB hJ hr hh hδ hV hL
  rw [hR'] at hbound
  apply (mul_le_mul_iff_right₀ hk).mp
  calc
    _ = (m : ℝ) * ((T.card : ℝ) * (R M x - R M (exp u)) + (q : ℝ) * R 1 (exp u)) := by
      field_simp [hk.ne']
    _ ≤ B ^ 2 * J := hbound
    _ = _ := by dsimp [J]; field_simp [hk.ne']; ring

end OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1_H3_R2
