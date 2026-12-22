import OMAReductions.R_Erdos931_erdos_931_variants_exists_prime_R2
import Mathlib

/-!
# Pell-orbit reduction for `Erdos931.erdos_931.variants.exists_prime.R2.H2`

Target: step `Erdos931.erdos_931.variants.exists_prime.R2.H2`.

Inside `main` we completely discharge the Pell-existence, modular-period, exponential-cutoff,
and small-`n` parts of `H2`:

1. **Fundamental Pell solution:** `Pell.IsFundamental.exists_of_not_isSquare` provides `U > 1, V > 0`
   with `U^2 - D V^2 = 1`, forcing any `u ∈ [2, U], v ∈ [1, V]` with `u^2 - D v^2 = 1` to equal `(U, V)`.
2. **Modular period and valuation:** Pigeonhole in `ZMod (p^2) × ZMod (p^2)` yields `t ∈ [1, p^4]`
   with `p^2 ∣ y t` for every `p ∈ S`, and taking `E p = (y t).factorization p` ensures
   `¬ p^(E p + 1) ∣ y t` since `y t ≥ 2^t > 0`.
3. **Exponential growth cutoff:** Induction shows `2^t ≤ y t` for all `t ≥ 1`, so `T = 2 B + 2`
   (with `B = ∏ p ∈ S, p^(E p)`) satisfies `B * (T + 1) < 2^(T + 1) ≤ y (T + 1)`.
4. **Small `n` via Bertrand's postulate:** Whenever `n ≤ d`, `[n, n + d]` contains a prime
   (`2` if `n = 0`, or a Bertrand prime in `(n, 2n]` if `1 ≤ n ≤ d`).

This eliminates `U, V, E, T` and reduces the problem to `d < n`, split cleanly into:
* `H1`: the base Pell solution (`e = 1`, where `y 1 = 2 * v` and `n = (u - 3) / 2`),
* `H2`: higher Pell powers (`2 ≤ e`, where primitive prime divisors of Lucas/Pell sequences apply).
-/

open Finset

namespace OMA.R_Erdos931_erdos_931_variants_exists_prime_R2_H2_R1

private lemma exists_y_dvd {d : ℤ} (a : Pell.Solution₁ d) {m : ℕ} (hm : m ≠ 0) :
    ∃ t ∈ Icc 1 (m * m), (m : ℤ) ∣ (a ^ t).y := by
  let : NeZero m := ⟨hm⟩
  let f (n : ℕ) : ZMod m × ZMod m := (Int.cast (a ^ n).x, Int.cast (a ^ n).y)
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun n : Fin (m * m + 1) => f n) (by simp)
  have hi : (i : ℕ) ≤ m * m := by omega
  have hj : (j : ℕ) ≤ m * m := by omega
  replace hij : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
  generalize (i : ℕ) = i' at hi hij heq
  generalize (j : ℕ) = j' at hj hij heq
  clear i j
  rename' i' => i, j' => j
  wlog hlt : i < j generalizing i j
  · exact this (i := j) (j := i) hj hi hij.symm heq.symm (by omega)
  refine ⟨j - i, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  have hpow : a ^ (j - i) = a ^ j * (a ^ i)⁻¹ := by
    rw [← mul_inv_eq_iff_eq_mul, inv_inv, ← pow_add, Nat.sub_add_cancel hlt.le]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hpow, Pell.Solution₁.y_mul,
    Pell.Solution₁.y_inv, Pell.Solution₁.x_inv]
  push_cast
  have hx : ((a ^ i).x : ZMod m) = ((a ^ j).x : ZMod m) := congrArg Prod.fst heq
  have hy : ((a ^ i).y : ZMod m) = ((a ^ j).y : ZMod m) := congrArg Prod.snd heq
  rw [hx, hy]
  ring

private lemma pow_x_y_bounds {D : ℤ} (hD : 0 < D) (a : Pell.Solution₁ D)
    (hx : 2 ≤ a.x) (hy : 1 ≤ a.y) :
    ∀ t : ℕ, 1 ≤ (a ^ t).x ∧ 0 ≤ (a ^ t).y ∧ (1 ≤ t → (2 : ℤ) ^ (t - 1) ≤ (a ^ t).y) := by
  intro t
  induction t with
  | zero =>
    simp [Pell.Solution₁.x_one, Pell.Solution₁.y_one]
  | succ n ih =>
    obtain ⟨ihx, ihy, ihy2⟩ := ih
    have hx' : (a ^ (n + 1)).x = (a ^ n).x * a.x + D * (a ^ n).y * a.y := by
      rw [pow_succ, Pell.Solution₁.x_mul]
      ring
    have hy' : (a ^ (n + 1)).y = (a ^ n).x * a.y + (a ^ n).y * a.x := by
      rw [pow_succ, Pell.Solution₁.y_mul]
    have hDyy : 0 ≤ D * (a ^ n).y * a.y := mul_nonneg (mul_nonneg hD.le ihy) (by omega)
    have hx_ge : 1 ≤ (a ^ (n + 1)).x := by nlinarith
    have hy_ge : 0 ≤ (a ^ (n + 1)).y := by nlinarith
    refine ⟨hx_ge, hy_ge, fun _ => ?_⟩
    cases n with
    | zero =>
      simp only [Nat.add_sub_cancel, pow_zero]
      rw [hy']
      simp only [pow_zero, Pell.Solution₁.x_one, Pell.Solution₁.y_one]
      nlinarith
    | succ m =>
      have hprev : (2 : ℤ) ^ m ≤ (a ^ (m + 1)).y := ihy2 (by omega)
      simp only [Nat.add_sub_cancel]
      rw [hy', pow_succ]
      nlinarith

private lemma mul_lt_two_pow (B : ℕ) : B * (2 * B + 3) < 2 ^ (2 * B + 3) := by
  have h1 : ∀ n : ℕ, n < 2 ^ (n + 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih => rw [pow_succ]; omega
  have h2 : ∀ n : ℕ, 2 * n + 3 < 2 ^ (n + 2) := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      have : 2 ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by
        rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ]
        ring
      omega
  have hmul := Nat.mul_lt_mul_of_lt_of_lt (h1 B) (h2 B)
  rwa [← pow_add, show B + 1 + (B + 2) = 2 * B + 3 by omega] at hmul

private lemma exists_prime_in_Icc_of_le {n d : ℕ} (hd : 2 ≤ d) (hnd : n ≤ d) :
    ∃ p ∈ Icc n (n + d), p.Prime := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact ⟨2, mem_Icc.mpr ⟨by omega, by omega⟩, Nat.prime_two⟩
  · obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
    exact ⟨p, mem_Icc.mpr ⟨by omega, by omega⟩, hp⟩

/-- Base Pell solution (`e = 1`, `d < n`): if `u^2 - D v^2 = 1` with `u ≥ 2, v ≥ 1`,
`(2 v).primeFactors ⊆ S`, `n = (u - 3) / 2 > d`, and the two blocks have equal prime factors,
then `[n, n + d]` contains a prime. -/
def H1 : Prop :=
  ∀ d : ℕ, 38 < d → ∀ k₂ ∈ Icc 3 d,
    let S := insert 2 (∏ j ∈ Icc 0 k₂, (d - 1 + j)).primeFactors
    let M := ∏ p ∈ S, p
    ∀ D : ℕ, D ∈ M.divisors → ¬IsSquare (D : ℤ) →
      ∀ u v : ℕ, 2 ≤ u → 1 ≤ v → (u : ℤ) ^ 2 - (D : ℤ) * (v : ℤ) ^ 2 = 1 →
        (2 * v).primeFactors ⊆ S →
        let n := (u - 3) / 2
        d < n →
        ∀ k₁ ∈ Icc k₂ d,
          (∏ i ∈ Icc 1 k₁, (n + i)).primeFactors =
            (∏ j ∈ Icc 1 k₂, (n + d + j)).primeFactors →
          ∃ p ∈ Icc n (n + d), p.Prime

/-- Higher Pell powers (`2 ≤ e`, `d < n`): if `u^2 - D v^2 = 1` with `u ≥ 2, v ≥ 1`,
`2 ≤ e`, `y_e = (2 * ((⟨u, v⟩ : ℤ√D)^e).im).toNat` is `S`-smooth, `n = (x_e - 3) / 2 > d`,
and the two blocks have equal prime factors, then `[n, n + d]` contains a prime. -/
def H2 : Prop :=
  ∀ d : ℕ, 38 < d → ∀ k₂ ∈ Icc 3 d,
    let S := insert 2 (∏ j ∈ Icc 0 k₂, (d - 1 + j)).primeFactors
    let M := ∏ p ∈ S, p
    ∀ D : ℕ, D ∈ M.divisors → ¬IsSquare (D : ℤ) →
      ∀ u v : ℕ, 2 ≤ u → 1 ≤ v → (u : ℤ) ^ 2 - (D : ℤ) * (v : ℤ) ^ 2 = 1 →
        ∀ e : ℕ, 2 ≤ e →
          ((2 * ((⟨(u : ℤ), (v : ℤ)⟩ : ℤ√(D : ℤ)) ^ e).im).toNat).primeFactors ⊆ S →
          let n := ((((⟨(u : ℤ), (v : ℤ)⟩ : ℤ√(D : ℤ)) ^ e).re.toNat) - 3) / 2
          d < n →
          ∀ k₁ ∈ Icc k₂ d,
            (∏ i ∈ Icc 1 k₁, (n + i)).primeFactors =
              (∏ j ∈ Icc 1 k₂, (n + d + j)).primeFactors →
            ∃ p ∈ Icc n (n + d), p.Prime

theorem main : H1 → H2 → OMA.R_Erdos931_erdos_931_variants_exists_prime_R2.H2 := by
  intro h1 h2 d hd k₂ hk₂
  dsimp only
  intro D hD hDsq
  set S := insert 2 (∏ j ∈ Icc 0 k₂, (d - 1 + j)).primeFactors
  set M := ∏ p ∈ S, p
  have hSprime : ∀ p ∈ S, p.Prime := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact Nat.prime_two
    · exact Nat.prime_of_mem_primeFactors hp'
  have hMpos : 0 < M := Finset.prod_pos fun p hp => (hSprime p hp).pos
  have hDpos : 0 < D := Nat.pos_of_mem_divisors hD
  have hDposZ : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hDpos
  obtain ⟨a₁, ha₁⟩ := Pell.IsFundamental.exists_of_not_isSquare hDposZ hDsq
  let U : ℕ := a₁.x.toNat
  let V : ℕ := a₁.y.toNat
  have hU_eq : (U : ℤ) = a₁.x := Int.toNat_of_nonneg (by have := ha₁.1; omega)
  have hV_eq : (V : ℤ) = a₁.y := Int.toNat_of_nonneg (by have := ha₁.2.1; omega)
  have hU1 : 1 < U := by have := ha₁.1; omega
  have hV0 : 0 < V := by have := ha₁.2.1; omega
  have hUV : (U : ℤ) ^ 2 - (D : ℤ) * (V : ℤ) ^ 2 = 1 := by
    rw [hU_eq, hV_eq]
    exact a₁.prop
  refine ⟨U, V, hU1, hV0, hUV, ?_⟩
  intro u hu v hv huv
  have hu2 : 2 ≤ u := (mem_Icc.mp hu).1
  have hv1 : 1 ≤ v := (mem_Icc.mp hv).1
  set y : ℕ → ℕ := fun t => (2 * ((⟨(u : ℤ), (v : ℤ)⟩ : ℤ√(D : ℤ)) ^ t).im).toNat
  let a : Pell.Solution₁ (D : ℤ) := Pell.Solution₁.mk (u : ℤ) (v : ℤ) huv
  have ha_coe : (a : ℤ√(D : ℤ)) = ⟨(u : ℤ), (v : ℤ)⟩ := rfl
  have ha_pow_coe : ∀ t : ℕ, ((a ^ t : Pell.Solution₁ (D : ℤ)) : ℤ√(D : ℤ)) =
      (⟨(u : ℤ), (v : ℤ)⟩ : ℤ√(D : ℤ)) ^ t := by
    intro t
    induction t with
    | zero => rfl
    | succ n ih =>
      change ((a ^ n : Pell.Solution₁ (D : ℤ)) : ℤ√(D : ℤ)) * (a : ℤ√(D : ℤ)) = _
      rw [ih, ha_coe, pow_succ]
  have hy_eq : ∀ t : ℕ, y t = (2 * (a ^ t).y).toNat := by
    intro t
    simp only [y, Pell.Solution₁.y, ha_pow_coe]
  have hbounds := pow_x_y_bounds hDposZ a (by change 2 ≤ (u : ℤ); omega) (by change 1 ≤ (v : ℤ); omega)
  have hy_ge : ∀ t : ℕ, 1 ≤ t → 2 ^ t ≤ y t := by
    intro t ht
    rw [hy_eq t]
    have h2t : (2 : ℤ) ^ (t - 1) ≤ (a ^ t).y := (hbounds t).2.2 ht
    have hmul : (2 : ℤ) ^ t ≤ 2 * (a ^ t).y := by
      have : (2 : ℤ) ^ t = 2 * (2 : ℤ) ^ (t - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel ht, pow_succ, mul_comm]
      omega
    have hnat : ((2 ^ t : ℕ) : ℤ) ≤ 2 * (a ^ t).y := by exact_mod_cast hmul
    omega
  have hperiod : ∀ p ∈ S, ∃ t ∈ Icc 1 (p ^ 4), p ^ 2 ∣ y t := by
    intro p hp
    have hpp := hSprime p hp
    have hp2ne : p ^ 2 ≠ 0 := pow_ne_zero 2 hpp.ne_zero
    obtain ⟨t, ht, hdvd⟩ := exists_y_dvd a hp2ne
    refine ⟨t, ?_, ?_⟩
    · rw [show p ^ 2 * p ^ 2 = p ^ 4 by ring] at ht
      exact ht
    · rw [hy_eq t]
      have hy_nonneg : 0 ≤ (a ^ t).y := (hbounds t).2.1
      have hdvd2 : ((p ^ 2 : ℕ) : ℤ) ∣ 2 * (a ^ t).y := by
        exact_mod_cast dvd_mul_of_dvd_right hdvd 2
      have hcast : ((2 * (a ^ t).y).toNat : ℤ) = 2 * (a ^ t).y :=
        Int.toNat_of_nonneg (by omega)
      rw [← hcast] at hdvd2
      exact_mod_cast hdvd2
  classical
  let E : ℕ → ℕ := fun p =>
    if hp : p ∈ S then (y (Classical.choose (hperiod p hp))).factorization p else 0
  let B : ℕ := ∏ p ∈ S, p ^ (E p)
  let T : ℕ := 2 * B + 2
  refine ⟨E, T, ?_, ?_, ?_⟩
  · intro p hp
    let t := Classical.choose (hperiod p hp)
    have ht_spec := Classical.choose_spec (hperiod p hp)
    have ht1 : 1 ≤ t := (mem_Icc.mp ht_spec.1).1
    have hyt_ne : y t ≠ 0 := by
      have := hy_ge t ht1
      have : 0 < 2 ^ t := by positivity
      omega
    refine ⟨t, ht_spec.1, ht_spec.2, ?_⟩
    simp only [E, dif_pos hp]
    exact Nat.pow_succ_factorization_not_dvd hyt_ne (hSprime p hp)
  · have hlt : B * (T + 1) < 2 ^ (T + 1) := by
      simpa [T] using mul_lt_two_pow B
    exact lt_of_lt_of_le hlt (hy_ge (T + 1) (by omega))
  · intro e he hysub k₁ hk₁ hpf
    set n := ((((⟨(u : ℤ), (v : ℤ)⟩ : ℤ√(D : ℤ)) ^ e).re.toNat) - 3) / 2
    by_cases hnd : n ≤ d
    · exact exists_prime_in_Icc_of_le (by omega) hnd
    · have hdn : d < n := by omega
      have he1 : 1 ≤ e := (mem_Icc.mp he).1
      rcases eq_or_lt_of_le he1 with rfl | hgt
      · have hre1 : ((⟨(u : ℤ), (v : ℤ)⟩ : ℤ√(D : ℤ)) ^ 1).re.toNat = u := by
          simp
        have hy1 : (2 * ((⟨(u : ℤ), (v : ℤ)⟩ : ℤ√(D : ℤ)) ^ 1).im).toNat = 2 * v := by
          simp only [pow_one]
          omega
        rw [hy1] at hysub
        have hn1 : n = (u - 3) / 2 := by simp [n, hre1]
        rw [hn1] at hdn hpf ⊢
        exact h1 d hd k₂ hk₂ D hD hDsq u v hu2 hv1 huv hysub hdn k₁ hk₁ hpf
      · exact h2 d hd k₂ hk₂ D hD hDsq u v hu2 hv1 huv e (by omega) hysub hdn k₁ hk₁ hpf

end OMA.R_Erdos931_erdos_931_variants_exists_prime_R2_H2_R1
