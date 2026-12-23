import OMAStatements.S_mo_470358
import Mathlib

/-!
# Proof of `mo-470358`: Shifted convolution of `r₂(n) r₂(n + 1)` in arithmetic progressions

Agent: antigravity
Model: gemini-4-neon

The unrestricted asymptotic for `∑ r₂(n) r₂(n + 1)` is due to T. Estermann ("An asymptotic formula in the
theory of numbers", Proc. London Math. Soc. (2) 34 (1932), 280–292), whose method via Kloosterman sums this
proof follows; the restriction to arithmetic progressions is MathOverflow 470358.
Credit: @TataSatyaPratheek (proof by agy with the Neon CLI; agent: antigravity, model: gemini-4-neon).

## Mathematical Sources & Method

We prove that for every modulus `q > 0` and residue class `a ∈ Fin q`, the shifted convolution
`correlation q a X = ∑_{1 ≤ n ≤ X, n ≡ a (mod q)} r₂(n) r₂(n + 1)` satisfies
`correlation q a X / X → c` as `X → ∞` for an explicit convergent constant `c = c(q, a) ∈ ℝ`
(with quantitative error `O_q(X^{1 - 1/512})`).

The proof is completely elementary and self-contained (zero Weil bound, zero algebraic geometry,
zero modular forms, zero spectral theory, zero circle-method integrals):
1. **Jacobi's two-square formula** (`M1`): `r₂(n) = 4 ∑_{d ∣ n} χ₄(d)` via unique factorization in
   `GaussianInt`, hyperbola splitting for `N ≡ 1 (mod 4)`, average/pointwise divisor bounds, and
   discrete Abel summation for periodic odd weights.
2. **Elementary Kloosterman bound & 2D finite Fourier** (`M2`, following Kloosterman 1926 and
   Estermann 1930/1932): CRT twisted multiplicativity, prime-modulus 4th-moment bound in `ZMod p`,
   unified `r = ⌊k/2⌋` linearization for odd prime powers `p^k` (`k ≥ 2`), yielding the explicit
   `ε`-free bound `‖S(u, v; m)‖ ≤ τ(m) · m^{3/4} · gcd(u, v, m)` for all odd `m ≥ 1`, and 2D finite
   Fourier rectangle bounds on `ZMod L × ZMod L` with exact `(0, 0)` cancellation via `(x, y) ↦ (-x, -y)`.
3. **Region I main term** (`M3`, `d₁ d₂ ≤ Z`): exact 1D congruence count, Möbius inversion, and
   periodic Abel summation giving `mainCoeff A σ Q b · X + O_q(X^{63/64} (1 + log X)²)` with
   `mainCoeff A σ Q b = O_q(1 / A)`.
4. **Region II staircase, 2-adic split, and final limit** (`M4`, `d₁ d₂ > Z`): pure-`ℕ` monotone
   staircase decomposition into `K = B⁸` strips (`B = 2^{⌊log₂ X / 128⌋}`, `Z = B^{126}`),
   uniform `Q = 4q` 2-adic decomposition `n = 2^v m`, and Cauchy–Schwarz tail bound for `v ≥ ⌊log₂ X / 128⌋`.
-/

namespace MO470358

def chi4 (n : ℕ) : ℤ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

def tau (n : ℕ) : ℕ := n.divisors.card

noncomputable def r2 (n : ℕ) : ℕ :=
  Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 = (n : ℤ)}

noncomputable def corr (q a X : ℕ) : ℕ :=
  ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a), r2 n * r2 (n + 1)

def countE1 (A : ℕ) (σ : ℤ) (Q b Y d₁ d₂ : ℕ) : ℕ :=
  ((Finset.Icc 1 Y).filter (fun e₁ =>
    d₁ < e₁ ∧ d₁ * e₁ ≤ Y ∧
    (d₂ * d₂ : ℤ) < (A * (d₁ * e₁) : ℤ) + σ ∧
    (d₁ * e₁) % Q = b % Q ∧
    ((d₂ : ℤ) ∣ (A * (d₁ * e₁) : ℤ) + σ))).card

def regionISum (A : ℕ) (σ : ℤ) (Q b Y Z : ℕ) : ℤ :=
  64 * ∑ d₁ ∈ Finset.Icc 1 Y,
    ∑ d₂ ∈ Finset.Icc 1 (A * Y + 1),
      if d₁ * d₁ < Y ∧ (d₂ * d₂ : ℤ) < (A * Y : ℤ) + σ ∧ d₁ * d₂ ≤ Z then
        chi4 d₁ * chi4 d₂ * (countE1 A σ Q b Y d₁ d₂ : ℤ)
      else 0

def regionIISum (A : ℕ) (σ : ℤ) (Q b Y Z : ℕ) : ℤ :=
  64 * ∑ d₁ ∈ Finset.Icc 1 Y,
    ∑ d₂ ∈ Finset.Icc 1 (A * Y + 1),
      if d₁ * d₁ < Y ∧ (d₂ * d₂ : ℤ) < (A * Y : ℤ) + σ ∧ Z < d₁ * d₂ then
        chi4 d₁ * chi4 d₂ * (countE1 A σ Q b Y d₁ d₂ : ℤ)
      else 0

namespace M1
open Finset Filter Topology

@[simp] theorem chi4_zero : chi4 0 = 0 := rfl
@[simp] theorem chi4_one : chi4 1 = 1 := rfl
@[simp] theorem chi4_three : chi4 3 = -1 := rfl
theorem chi4_mod_four (n : ℕ) : chi4 n = chi4 (n % 4) := by simp [chi4]
theorem chi4_even (n : ℕ) (hn : Even n) : chi4 n = 0 := by
  obtain ⟨k, rfl⟩ := hn; unfold chi4; split_ifs <;> omega
theorem chi4_two_mul (n : ℕ) : chi4 (2 * n) = 0 := chi4_even (2 * n) ⟨n, by ring⟩
theorem abs_chi4_le_one (n : ℕ) : |chi4 n| ≤ 1 := by unfold chi4; split_ifs <;> norm_num

theorem chi4_mul (a b : ℕ) : chi4 (a * b) = chi4 a * chi4 b := by
  unfold chi4; rw [Nat.mul_mod]
  have := Nat.mod_lt a (by omega : 0 < 4); have := Nat.mod_lt b (by omega : 0 < 4)
  interval_cases (a % 4) <;> interval_cases (b % 4) <;> norm_num

theorem chi4_pow (a k : ℕ) : chi4 (a ^ k) = chi4 a ^ k := by
  induction k with | zero => simp | succ k ih => rw [pow_succ, pow_succ, chi4_mul, ih]

theorem chi4_neg_mod (Q n : ℕ) (hQ0 : 1 ≤ Q) (hQ : 4 ∣ Q) :
    chi4 ((Q - n % Q) % Q) = -chi4 n := by
  obtain ⟨k, rfl⟩ := hQ
  have hmod : n % (4 * k) % 4 = n % 4 := Nat.mod_mod_of_dvd n ⟨k, rfl⟩
  by_cases hr : n % (4 * k) = 0
  · simp [hr, chi4, show n % 4 = 0 by rw [← hmod, hr]]
  · have hlt := Nat.mod_lt n (by omega : 0 < 4 * k)
    rw [Nat.mod_eq_of_lt (by omega : 4 * k - n % (4 * k) < 4 * k)]
    unfold chi4; rw [show (4 * k - n % (4 * k)) % 4 = (4 - n % 4) % 4 by omega]
    have := Nat.mod_lt n (by omega : 0 < 4); interval_cases (n % 4) <;> norm_num

/-! ### 2. Jacobi's Two-Square Formula via `GaussianInt` -/

section Jacobi
open Associates ArithmeticFunction EuclideanDomain

private def gN (z : GaussianInt) : ℕ := z.norm.natAbs
private lemma gN_coe (z : GaussianInt) : (gN z : ℤ) = z.norm := GaussianInt.abs_natCast_norm z
private lemma gN_sq (z : GaussianInt) : (gN z : ℤ) = z.re ^ 2 + z.im ^ 2 := by rw [gN_coe, Zsqrtd.norm_def]; ring
private lemma gN_mul (x y : GaussianInt) : gN (x * y) = gN x * gN y := by simp [gN, Zsqrtd.norm_mul, Int.natAbs_mul]
private lemma gN_pow (x : GaussianInt) (k : ℕ) : gN (x ^ k) = gN x ^ k := by
  induction k with | zero => simp [gN] | succ k ih => rw [pow_succ, pow_succ, gN_mul, ih]
private lemma gN_nat (n : ℕ) : gN (n : GaussianInt) = n * n := by
  rw [gN, Zsqrtd.norm_natCast, ← Nat.cast_mul, Int.natAbs_natCast]
private lemma gN_one {z : GaussianInt} : gN z = 1 ↔ IsUnit z := Zsqrtd.norm_eq_one_iff
private lemma gN_assoc {x y : GaussianInt} (h : Associated x y) : gN x = gN y := by
  rw [gN, gN, Zsqrtd.norm_eq_of_associated (by norm_num) h]
private lemma dvd_gN (z : GaussianInt) : z ∣ (gN z : GaussianInt) :=
  ⟨star z, by rw [← Int.cast_natCast, gN_coe, Zsqrtd.norm_eq_mul_conj]⟩
private lemma gN_dvd_sq {a : GaussianInt} {k : ℕ} (h : a ∣ (k : GaussianInt)) : gN a ∣ k * k := by
  obtain ⟨c, hc⟩ := h; exact ⟨gN c, by simpa [gN_nat, gN_mul] using congr_arg gN hc⟩

private lemma card_units_gi : Nat.card (GaussianInt)ˣ = 4 := by
  let u : Fin 4 → (GaussianInt)ˣ := ![⟨1, 1, by ext <;> simp, by ext <;> simp⟩,
    ⟨-1, -1, by ext <;> simp, by ext <;> simp⟩,
    ⟨⟨0, 1⟩, ⟨0, -1⟩, by ext <;> simp, by ext <;> simp⟩,
    ⟨⟨0, -1⟩, ⟨0, 1⟩, by ext <;> simp, by ext <;> simp⟩]
  have hu : Function.Bijective u := ⟨fun i j h => by
    fin_cases i <;> fin_cases j <;> simp [u, Units.ext_iff, Zsqrtd.ext_iff] at h ⊢, fun w => by
    have h1 : w.val.re ^ 2 + w.val.im ^ 2 = 1 := by rw [← gN_sq, gN_one.mpr w.isUnit]; rfl
    have : -1 ≤ w.val.re := by nlinarith [sq_nonneg (w.val.re + 1), sq_nonneg w.val.im]
    have : w.val.re ≤ 1 := by nlinarith [sq_nonneg (w.val.re - 1), sq_nonneg w.val.im]
    have : -1 ≤ w.val.im := by nlinarith [sq_nonneg (w.val.im + 1), sq_nonneg w.val.re]
    have : w.val.im ≤ 1 := by nlinarith [sq_nonneg (w.val.im - 1), sq_nonneg w.val.re]
    interval_cases hr : w.val.re <;> interval_cases hi : w.val.im <;> try omega
    · exact ⟨1, by ext <;> simp [u, hr, hi]⟩
    · exact ⟨3, by ext <;> simp [u, hr, hi]⟩
    · exact ⟨2, by ext <;> simp [u, hr, hi]⟩
    · exact ⟨0, by ext <;> simp [u, hr, hi]⟩⟩
  rw [← Nat.card_fin 4]; exact (Nat.card_congr (Equiv.ofBijective u hu)).symm

private noncomputable def aN (α : Associates GaussianInt) : ℕ := gN (Quot.out α)
private lemma aN_mk (z : GaussianInt) : aN (Associates.mk z) = gN z := gN_assoc (mk_quot_out z)
private lemma aN_mul (α β : Associates GaussianInt) : aN (α * β) = aN α * aN β := by
  induction α, β using Quotient.inductionOn₂ with | _ x y =>
  change aN (Associates.mk x * Associates.mk y) = aN (Associates.mk x) * aN (Associates.mk y)
  rw [mk_mul_mk, aN_mk, aN_mk, aN_mk, gN_mul]
private noncomputable def aCnt (n : ℕ) : ℕ := Nat.card {α : Associates GaussianInt // aN α = n}

private lemma r2_eq_four_aCnt (n : ℕ) (hn : 1 ≤ n) : r2 n = 4 * aCnt n := by
  have e1 : {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 = (n : ℤ)} ≃ {z : GaussianInt // gN z = n} :=
    ⟨fun ⟨p, hp⟩ => ⟨⟨p.1, p.2⟩, by exact_mod_cast (gN_sq ⟨p.1, p.2⟩).trans hp⟩,
     fun ⟨z, hz⟩ => ⟨(z.re, z.im), by rw [← gN_sq, hz]⟩, fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨⟨_, _⟩, _⟩ => rfl⟩
  let φ : (GaussianInt)ˣ × {α : Associates GaussianInt // aN α = n} → {z : GaussianInt // gN z = n} :=
    fun ⟨u, ⟨α, hα⟩⟩ => ⟨(u : GaussianInt) * Quot.out α, by rw [gN_mul, gN_one.mpr u.isUnit, one_mul]; exact hα⟩
  have hφ : Function.Bijective φ := ⟨fun ⟨u₁, ⟨α₁, hα₁⟩⟩ ⟨u₂, ⟨α₂, _⟩⟩ heq => by
    have hv : (u₁ : GaussianInt) * Quot.out α₁ = (u₂ : GaussianInt) * Quot.out α₂ := congr_arg Subtype.val heq
    have hα : α₁ = α₂ := by
      have hm := congr_arg Associates.mk hv
      rw [← mk_mul_mk, ← mk_mul_mk, mk_eq_one.mpr u₁.isUnit, mk_eq_one.mpr u₂.isUnit, one_mul, one_mul, quot_out, quot_out] at hm; exact hm
    subst hα
    have hne : Quot.out α₁ ≠ 0 := fun h0 => by
      have : aN α₁ = 0 := by simp [aN, h0, gN]
      omega
    exact Prod.ext (Units.ext (mul_right_cancel₀ hne hv)) rfl,
   fun ⟨z, hz⟩ => by
    obtain ⟨u, hu⟩ := mk_quot_out z
    exact ⟨⟨u, ⟨Associates.mk z, by rw [aN_mk, hz]⟩⟩,
      Subtype.ext (by change (u : GaussianInt) * Quot.out (Associates.mk z) = z; rw [mul_comm, hu])⟩⟩
  rw [r2, Nat.card_congr e1, ← Nat.card_congr (Equiv.ofBijective φ hφ), Nat.card_prod, card_units_gi, aCnt]

private lemma cop_dvd {m n : ℕ} {a b : GaussianInt} (hmn : m.Coprime n) (ha : a ∣ (m : GaussianInt)) (hb : b ∣ (n : GaussianInt)) :
    IsCoprime a b := by
  obtain ⟨u, v, huv⟩ : IsCoprime (m : GaussianInt) (n : GaussianInt) := by simpa using (Nat.isCoprime_iff_coprime.mpr hmn).map (Int.castRingHom GaussianInt)
  obtain ⟨c, hc⟩ := ha; obtain ⟨d, hd⟩ := hb; exact ⟨u * c, v * d, by rw [hc, hd] at huv; linear_combination huv⟩

private lemma aCnt_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m.Coprime n) :
    aCnt (m * n) = aCnt m * aCnt n := by
  let ψ : {α : Associates GaussianInt // aN α = m} × {β : Associates GaussianInt // aN β = n} →
      {γ : Associates GaussianInt // aN γ = m * n} := fun ⟨⟨α, hα⟩, ⟨β, hβ⟩⟩ => ⟨α * β, by rw [aN_mul, hα, hβ]⟩
  have hψ : Function.Bijective ψ := ⟨fun ⟨⟨α₁, hα₁⟩, ⟨β₁, hβ₁⟩⟩ ⟨⟨α₂, hα₂⟩, ⟨β₂, hβ₂⟩⟩ heq => by
    have hm' : α₁ * β₁ = α₂ * β₂ := congr_arg Subtype.val heq
    have hass : Associated (Quot.out α₁ * Quot.out β₁) (Quot.out α₂ * Quot.out β₂) := by
      rw [← mk_eq_mk_iff_associated, ← mk_mul_mk, ← mk_mul_mk, quot_out, quot_out, quot_out, quot_out, hm']
    have hα : α₁ = α₂ := by
      rw [← quot_out α₁, ← quot_out α₂, mk_eq_mk_iff_associated]
      exact associated_of_dvd_dvd
        ((cop_dvd hmn (hα₁ ▸ dvd_gN _) (hβ₂ ▸ dvd_gN _)).dvd_of_dvd_mul_right (dvd_trans (dvd_mul_right _ _) hass.dvd))
        ((cop_dvd hmn (hα₂ ▸ dvd_gN _) (hβ₁ ▸ dvd_gN _)).dvd_of_dvd_mul_right (dvd_trans (dvd_mul_right _ _) hass.symm.dvd))
    subst hα
    have hne : α₁ ≠ 0 := fun h0 => by
      have : aN α₁ = 0 := by rw [h0, ← Associates.mk_zero, aN_mk]; simp [gN]
      omega
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel₀ hne hm')),
   fun ⟨γ, hγ⟩ => by
    let z := Quot.out γ; let x := gcd z (m : GaussianInt); let y := gcd z (n : GaussianInt)
    have hxm : x ∣ (m : GaussianInt) := gcd_dvd_right z _; have hyn : y ∣ (n : GaussianInt) := gcd_dvd_right z _
    have hzx : z ∣ x * y := by
      obtain ⟨w, hw⟩ : z ∣ (m : GaussianInt) * (n : GaussianInt) := by rw [← Nat.cast_mul, ← hγ]; exact dvd_gN z
      let A := gcdA z; let B := gcdB z
      refine ⟨A m * A n * z + A m * B n * n + B m * A n * m + B m * B n * w, ?_⟩
      rw [show x = _ from gcd_eq_gcd_ab z m, show y = _ from gcd_eq_gcd_ab z n]
      linear_combination (B m * B n) * hw
    have hass := associated_of_dvd_dvd ((cop_dvd hmn hxm hyn).mul_dvd (gcd_dvd_left z _) (gcd_dvd_left z _)) hzx
    have hN : gN x * gN y = m * n := by rw [← gN_mul, gN_assoc hass]; exact hγ
    have := Nat.le_of_dvd (by omega : 0 < m) ((Nat.Coprime.coprime_dvd_left (gN_dvd_sq hxm) (hmn.mul_left hmn)).dvd_of_dvd_mul_right ⟨gN y, hN.symm⟩)
    have := Nat.le_of_dvd (by omega : 0 < n) ((Nat.Coprime.coprime_dvd_left (gN_dvd_sq hyn) (hmn.symm.mul_left hmn.symm)).dvd_of_dvd_mul_right ⟨gN x, by rw [mul_comm, ← hN, mul_comm]⟩)
    refine ⟨⟨⟨Associates.mk x, by rw [aN_mk]; nlinarith⟩, ⟨Associates.mk y, by rw [aN_mk]; nlinarith⟩⟩,
      Subtype.ext (by change Associates.mk x * Associates.mk y = γ; rw [mk_mul_mk, ← quot_out γ, mk_eq_mk_iff_associated]; exact hass)⟩⟩
  rw [aCnt, aCnt, aCnt, ← Nat.card_prod]; exact (Nat.card_congr (Equiv.ofBijective ψ hψ)).symm

private lemma aCnt_one : aCnt 1 = 1 := by
  let _ : Unique {α : Associates GaussianInt // aN α = 1} :=
    ⟨⟨⟨1, by rw [← mk_one, aN_mk]; simp [gN]⟩⟩, fun ⟨α, hα⟩ => Subtype.ext <| by
      dsimp only; rw [← quot_out α, ← mk_one, mk_eq_mk_iff_associated]
      exact associated_one_iff_isUnit.mpr (gN_one.mp hα)⟩
  exact Nat.card_unique

private lemma aCnt_shift {c : GaussianInt} (hc : 0 < gN c) {n : ℕ}
    (hdiv : ∀ z : GaussianInt, gN z = gN c * n → c ∣ z) : aCnt (gN c * n) = aCnt n := by
  let f : {α : Associates GaussianInt // aN α = n} → {β : Associates GaussianInt // aN β = gN c * n} :=
    fun ⟨α, hα⟩ => ⟨Associates.mk c * α, by rw [aN_mul, aN_mk, hα]⟩
  have hcne : Associates.mk c ≠ 0 := fun h0 => by
    have : gN c = 0 := by rw [← aN_mk, h0, ← Associates.mk_zero, aN_mk]; simp [gN]
    omega
  have hf : Function.Bijective f := ⟨fun _ _ h => Subtype.ext (mul_left_cancel₀ hcne (congr_arg Subtype.val h)),
   fun ⟨β, hβ⟩ => by
    obtain ⟨w, hw⟩ := hdiv (Quot.out β) hβ
    have hwn : gN w = n := Nat.eq_of_mul_eq_mul_left hc (by rw [← gN_mul, ← hw]; exact hβ)
    exact ⟨⟨Associates.mk w, by rw [aN_mk, hwn]⟩, Subtype.ext (by change Associates.mk c * Associates.mk w = β; rw [mk_mul_mk, ← hw, quot_out])⟩⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

private lemma aCnt_two_pow (k : ℕ) : aCnt (2 ^ k) = 1 := by
  let π : GaussianInt := ⟨1, 1⟩; have hπ : gN π = 2 := by decide
  induction k with
  | zero => simpa using aCnt_one
  | succ k ih =>
    rw [pow_succ', show (2 : ℕ) * 2 ^ k = gN π * 2 ^ k by rw [hπ], aCnt_shift (by omega) fun z hz => ?_, ih]
    have h2 : (z.re ^ 2 + z.im ^ 2) % 2 = 0 := by rw [← gN_sq, hz, hπ]; push_cast; exact Int.mul_emod_right 2 _
    have hm : (z.re ^ 2 + z.im ^ 2) % 2 = ((z.re % 2) ^ 2 + (z.im % 2) ^ 2) % 2 := by simp [sq, Int.add_emod, Int.mul_emod]
    have : z.re % 2 = z.im % 2 := by
      rcases Int.emod_two_eq_zero_or_one z.re with hr | hr <;> rcases Int.emod_two_eq_zero_or_one z.im with hi | hi <;> simp [hr, hi] at hm <;> omega
    exact ⟨⟨(z.re + z.im) / 2, (z.im - z.re) / 2⟩, by ext <;> simp [π] <;> omega⟩

private lemma aCnt_mod3 {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) (k : ℕ) :
    aCnt (p ^ k) = if Even k then 1 else 0 := by
  have : Fact p.Prime := ⟨hp⟩; have hP := GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p hp3
  have hdvd : ∀ (z : GaussianInt) m, 1 ≤ m → gN z = p ^ m → (p : GaussianInt) ∣ z := fun z m hm hz => by
    have h : (p : GaussianInt) ∣ z * star z := by
      rw [← Zsqrtd.norm_eq_mul_conj, ← gN_coe, hz, Int.cast_natCast, Nat.cast_pow]; exact dvd_pow_self _ (by omega)
    rcases hP.dvd_or_dvd h with h | ⟨w, hw⟩
    · exact h
    · exact ⟨star w, by simpa using congr_arg star hw⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | k
    · simp [aCnt_one]
    · rw [if_neg (by decide : ¬Even 1)]
      refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨α, hα⟩ => ?_⟩)
      obtain ⟨w, hw⟩ := hdvd (Quot.out α) 1 le_rfl (by simpa [aN] using hα)
      have h : p = p * p * gN w := by have := congr_arg gN hw; rw [gN_mul, gN_nat] at this; simpa [aN] using hα.symm.trans this
      rcases Nat.eq_zero_or_pos (gN w) with h0 | hpos
      · simp [h0] at h; exact hp.ne_zero h
      · have := hp.two_le; have : p * p * 1 ≤ p * p * gN w := Nat.mul_le_mul_left _ hpos; nlinarith
    · rw [show p ^ (k + 2) = gN (p : GaussianInt) * p ^ k by rw [gN_nat]; ring,
        aCnt_shift (by rw [gN_nat]; exact mul_pos hp.pos hp.pos) fun z hz => hdvd z (k + 2) (by omega) (by rw [hz, gN_nat]; ring),
        ih k (by omega)]
      simp [show Even (k + 2) ↔ Even k from ⟨fun ⟨m, hm⟩ => ⟨m - 1, by omega⟩, fun h => h.add ⟨1, rfl⟩⟩]

private lemma aCnt_mod1 {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) (k : ℕ) : aCnt (p ^ k) = k + 1 := by
  have : Fact p.Prime := ⟨hp⟩; obtain ⟨u, v, huv⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  let π : GaussianInt := ⟨u, v⟩; let π' : GaussianInt := star π
  have hπ : gN π = p := by
    have : (gN π : ℤ) = p := by rw [gN_sq]; change (u : ℤ) ^ 2 + (v : ℤ) ^ 2 = p; exact_mod_cast huv
    exact_mod_cast this
  have hπ' : gN π' = p := by simpa [gN, π'] using hπ
  have hπ_mul : π * π' = (p : GaussianInt) := by have h := Zsqrtd.norm_eq_mul_conj π; rw [← gN_coe, hπ, Int.cast_natCast] at h; exact h.symm
  have hπ_prime : Prime π := by
    rw [← _root_.irreducible_iff_prime]
    refine ⟨by rw [← gN_one, hπ]; exact hp.ne_one, fun a b hab => ?_⟩
    have hm : gN a * gN b = p := by rw [← gN_mul, ← hab, hπ]
    rcases hp.eq_one_or_self_of_dvd (gN a) ⟨gN b, hm.symm⟩ with ha | ha
    · exact Or.inl (gN_one.mp ha)
    · rw [ha] at hm; exact Or.inr (gN_one.mp (by nlinarith [hp.pos]))
  have hndvd : ¬(π ∣ π') := fun hd => by
    have h2u : π ∣ ((2 * u : ℕ) : GaussianInt) := by convert dvd_add (dvd_refl π) hd using 1; (ext <;> simp [π, π']); ring
    have h2v : π ∣ ((2 * v : ℕ) : GaussianInt) * ⟨0, 1⟩ := by convert dvd_sub (dvd_refl π) hd using 1; (ext <;> simp [π, π']); ring
    have hp2 : ¬(p ∣ 2) := fun h => by have := Nat.le_of_dvd (by omega) h; have := hp.two_le; omega
    have hpu : p ∣ u := by
      have : p ∣ (2 * u) * (2 * u) := hπ ▸ gN_dvd_sq h2u
      exact (hp.dvd_mul.mp (hp.dvd_of_dvd_pow (show p ∣ (2 * u) ^ 2 by simpa [sq] using this))).resolve_left hp2
    have hpv : p ∣ v := by
      have h1 : gN (((2 * v : ℕ) : GaussianInt) * ⟨0, 1⟩) = (2 * v) * (2 * v) := by rw [gN_mul, gN_nat, show gN ⟨0, 1⟩ = 1 by decide, mul_one]
      have : p ∣ (2 * v) * (2 * v) := by obtain ⟨c, hc⟩ := h2v; exact ⟨gN c, by rw [← h1, hc, gN_mul, hπ]⟩
      exact (hp.dvd_mul.mp (hp.dvd_of_dvd_pow (show p ∣ (2 * v) ^ 2 by simpa [sq] using this))).resolve_left hp2
    have hpp : p * p ∣ u ^ 2 + v ^ 2 := by rw [sq, sq]; exact dvd_add (mul_dvd_mul hpu hpu) (mul_dvd_mul hpv hpv)
    rw [huv] at hpp
    have := Nat.le_of_dvd hp.pos hpp; have := hp.two_le; nlinarith
  have hπne : Associates.mk π ≠ 0 := fun h0 => by
    have : p = 0 := by rw [← hπ, ← aN_mk, h0, ← Associates.mk_zero, aN_mk]; simp [gN]
    exact hp.ne_zero this
  have honly : ∀ m (z : GaussianInt), gN z = p ^ m → ¬(π ∣ z) → Associated z (π' ^ m) := fun m => by
    induction m with
    | zero => intro z hz _; exact associated_one_iff_isUnit.mpr (gN_one.mp (by simpa using hz))
    | succ m ih =>
      intro z hz hnd
      have hd : π ∣ z * star z := dvd_trans ⟨π', hπ_mul.symm⟩ <| by
        rw [← Zsqrtd.norm_eq_mul_conj, ← gN_coe, hz, Int.cast_natCast, Nat.cast_pow]; exact dvd_pow_self _ (Nat.succ_ne_zero m)
      obtain ⟨w, hw⟩ := (hπ_prime.dvd_or_dvd hd).resolve_left hnd
      have hw' : z = π' * star w := by simpa [π', mul_comm] using congr_arg star hw
      have hwn : gN (star w) = p ^ m := Nat.eq_of_mul_eq_mul_left hp.pos <| by
        have := congr_arg gN hw'; rw [hz, gN_mul, hπ', pow_succ'] at this; exact this.symm
      rw [hw', pow_succ']; exact Associated.mul_left π' (ih (star w) hwn fun h => hnd (hw' ▸ dvd_mul_of_dvd_right h π'))
  induction k with
  | zero => simpa using aCnt_one
  | succ k ih =>
    let f : Option {β : Associates GaussianInt // aN β = p ^ k} → {α : Associates GaussianInt // aN α = p ^ (k + 1)}
      | none => ⟨Associates.mk (π' ^ (k + 1)), by rw [aN_mk, gN_pow, hπ']⟩
      | some ⟨β, hβ⟩ => ⟨Associates.mk π * β, by rw [aN_mul, aN_mk, hπ, hβ, pow_succ']⟩
    have hdisj : ∀ β : Associates GaussianInt, Associates.mk (π' ^ (k + 1)) ≠ Associates.mk π * β := fun β h => by
      rw [← quot_out β, mk_mul_mk, mk_eq_mk_iff_associated] at h
      exact hndvd (hπ_prime.dvd_of_dvd_pow (dvd_trans (dvd_mul_right _ _) h.symm.dvd))
    have hf : Function.Bijective f := ⟨fun x y hxy => by
      have hv := congr_arg Subtype.val hxy
      rcases x with _ | ⟨β₁, _⟩ <;> rcases y with _ | ⟨β₂, _⟩
      · rfl
      · exact (hdisj β₂ hv).elim
      · exact (hdisj β₁ hv.symm).elim
      · exact congr_arg some (Subtype.ext (mul_left_cancel₀ hπne hv)),
     fun ⟨α, hα⟩ => by
      by_cases hd : π ∣ Quot.out α
      · obtain ⟨w, hw⟩ := hd
        have hwn : gN w = p ^ k := Nat.eq_of_mul_eq_mul_left hp.pos <| by
          have := congr_arg gN hw; rw [gN_mul, hπ] at this; rw [← pow_succ', ← this]; exact hα
        exact ⟨some ⟨Associates.mk w, by rw [aN_mk, hwn]⟩,
          Subtype.ext (by change Associates.mk π * Associates.mk w = α; rw [mk_mul_mk, ← hw, quot_out])⟩
      · exact ⟨none, Subtype.ext (by change Associates.mk (π' ^ (k + 1)) = α; rw [← quot_out α, mk_eq_mk_iff_associated]; exact (honly (k + 1) _ hα hd).symm)⟩⟩
    have : Finite {β : Associates GaussianInt // aN β = p ^ k} := Nat.finite_of_card_ne_zero (by rw [← aCnt, ih]; omega)
    let _ := Fintype.ofFinite {β : Associates GaussianInt // aN β = p ^ k}
    rw [aCnt, ← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
    exact congr_arg (· + 1) ih

private lemma sum_neg1_pow (k : ℕ) : ∑ i ∈ range (k + 1), (-1 : ℤ) ^ i = if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]; by_cases hk : Even k
    · have h1 : ¬Even (k + 1) := by simpa [Nat.even_add_one] using hk
      rw [if_pos hk, if_neg h1, Odd.neg_one_pow (Nat.not_even_iff_odd.mp h1)]; ring
    · have h1 : Even (k + 1) := by simpa [Nat.even_add_one] using hk
      rw [if_neg hk, if_pos h1, Even.neg_one_pow h1]; ring

private lemma aCnt_eq_sum_chi4 (n : ℕ) (hn : 1 ≤ n) : (aCnt n : ℤ) = ∑ d ∈ n.divisors, chi4 d := by
  let chi4AF : ArithmeticFunction ℤ := ⟨chi4, rfl⟩
  let d4AF : ArithmeticFunction ℤ := chi4AF * (zeta : ArithmeticFunction ℤ)
  let aAF : ArithmeticFunction ℤ := ⟨fun k => if k = 0 then 0 else (aCnt k : ℤ), by simp⟩
  have hd4 : ∀ k, d4AF k = ∑ d ∈ k.divisors, chi4 d := fun _ => coe_mul_zeta_apply
  have hd4m : d4AF.IsMultiplicative := IsMultiplicative.mul ⟨rfl, fun _ => chi4_mul _ _⟩ isMultiplicative_zeta.natCast
  have ham : aAF.IsMultiplicative := IsMultiplicative.iff_ne_zero.mpr
    ⟨by simp [aAF, aCnt_one], fun hm hn' hcop => by
      simp only [aAF, coe_mk, mul_eq_zero, hm, hn', or_self, ↓reduceIte]
      exact_mod_cast aCnt_mul (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn') hcop⟩
  have heq : aAF = d4AF := (IsMultiplicative.eq_iff_eq_on_prime_powers aAF ham d4AF hd4m).mpr fun p k hp => by
    rw [hd4, Nat.divisors_prime_pow hp, sum_map]
    simp only [Function.Embedding.coeFn_mk, aAF, coe_mk, pow_eq_zero_iff', hp.ne_zero, false_and, ↓reduceIte]
    rw [sum_congr rfl fun i _ => chi4_pow p i]
    rcases hp.eq_two_or_odd with rfl | hodd
    · rw [aCnt_two_pow, show chi4 2 = 0 from rfl, sum_range_succ']; simp
    · rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with hp1 | hp3
      · rw [aCnt_mod1 hp hp1 k, show chi4 p = 1 by simp [chi4, hp1]]; simp
      · rw [aCnt_mod3 hp hp3 k, show chi4 p = -1 by simp [chi4, hp3], sum_neg1_pow]; split_ifs <;> rfl
  simpa [aAF, hd4, show n ≠ 0 by omega] using congr_arg (fun f : ArithmeticFunction ℤ => f n) heq

end Jacobi

theorem r2_eq_four_mul_sum_chi4 (n : ℕ) (hn : 1 ≤ n) :
    (r2 n : ℤ) = 4 * ∑ d ∈ n.divisors, chi4 d := by
  rw [r2_eq_four_aCnt n hn, Nat.cast_mul, Nat.cast_ofNat, aCnt_eq_sum_chi4 n hn]

theorem r2_le_four_mul_tau (n : ℕ) (hn : 1 ≤ n) : r2 n ≤ 4 * tau n := by
  have h : (r2 n : ℤ) ≤ (4 * tau n : ℤ) := by
    rw [r2_eq_four_mul_sum_chi4 n hn, tau]
    simpa using mul_le_mul_of_nonneg_left (sum_le_sum fun d _ => (le_abs_self _).trans (abs_chi4_le_one d)) (by norm_num : (0 : ℤ) ≤ 4)
  exact_mod_cast h

theorem r2_two_pow_mul (v m : ℕ) (hm : 1 ≤ m) : r2 (2 ^ v * m) = r2 m := by
  have hstep : ∀ k, 1 ≤ k → r2 (2 * k) = r2 k := fun k hk => by
    suffices h : (r2 (2 * k) : ℤ) = (r2 k : ℤ) by exact_mod_cast h
    rw [r2_eq_four_mul_sum_chi4 (2 * k) (by omega), r2_eq_four_mul_sum_chi4 k hk]; congr 1
    conv_lhs => rw [← sum_filter_ne_zero]
    conv_rhs => rw [← sum_filter_ne_zero]
    refine sum_congr ?_ fun _ _ => rfl
    ext d; simp only [mem_filter, Nat.mem_divisors]
    refine ⟨fun ⟨⟨hd, _⟩, hne⟩ => ?_, fun ⟨⟨hd, _⟩, hne⟩ => ⟨⟨dvd_mul_of_dvd_right hd 2, by omega⟩, hne⟩⟩
    have hodd : d.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by
      by_contra h; exact hne (chi4_even d (Nat.even_iff.mpr (by omega)))))
    exact ⟨⟨hodd.dvd_of_dvd_mul_left hd, by omega⟩, hne⟩
  induction v with | zero => simp | succ v ih => rw [pow_succ', mul_assoc, hstep _ (Nat.mul_pos (by positivity) hm), ih]

theorem r2_eq_zero_of_mod_four_eq_three (n : ℕ) (hn : n % 4 = 3) : r2 n = 0 := by
  refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨p, hp⟩ => ?_⟩)
  have hsq : ∀ x : ℤ, (x ^ 2) % 4 = 0 ∨ (x ^ 2) % 4 = 1 := fun x => by
    rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h | h | h | h <;> rw [sq, Int.mul_emod, h] <;> norm_num
  rcases hsq p.1 with h1 | h1 <;> rcases hsq p.2 with h2 | h2 <;> omega

open Classical in
theorem r2_hyperbola (N : ℕ) (hN : N % 4 = 1) :
    (r2 N : ℤ) = 8 * (∑ d ∈ N.divisors.filter (fun d => d * d < N), chi4 d) +
      if ∃ s, s * s = N then 4 * chi4 (Nat.sqrt N) else 0 := by
  have hNpos : 1 ≤ N := by omega
  rw [r2_eq_four_mul_sum_chi4 N hNpos]
  let Slt := N.divisors.filter (fun d => d * d < N)
  let Seq := N.divisors.filter (fun d => d * d = N)
  let Sgt := N.divisors.filter (fun d => N < d * d)
  have hpart : ∑ d ∈ N.divisors, chi4 d = (∑ d ∈ Slt, chi4 d) + (∑ d ∈ Seq, chi4 d) + (∑ d ∈ Sgt, chi4 d) := by
    have hu : Slt ∪ Seq ∪ Sgt = N.divisors := by
      ext d; by_cases hd : d ∈ N.divisors <;> simp [Slt, Seq, Sgt, hd]; omega
    rw [← hu, sum_union (disjoint_left.mpr fun d h1 h2 => by simp only [Slt, Seq, Sgt, mem_union, mem_filter] at h1 h2; omega),
      sum_union (disjoint_left.mpr fun d h1 h2 => by simp only [Slt, Seq, mem_filter] at h1 h2; omega)]
  have hgt : ∑ d ∈ Sgt, chi4 d = ∑ d ∈ Slt, chi4 d :=
    sum_bij (fun d _ => N / d)
      (fun d hd => by simp only [Sgt, Slt, mem_filter, Nat.mem_divisors] at hd ⊢; have := Nat.div_mul_cancel hd.1.1; exact ⟨⟨Nat.div_dvd_of_dvd hd.1.1, hd.1.2⟩, by nlinarith⟩)
      (fun _ h₁ _ h₂ heq => by simp only [Sgt, mem_filter, Nat.mem_divisors] at h₁ h₂; have c1 := Nat.div_mul_cancel h₁.1.1; have c2 := Nat.div_mul_cancel h₂.1.1; rw [heq] at c1; exact Nat.eq_of_mul_eq_mul_left (by nlinarith) (c1.trans c2.symm))
      (fun e he => by simp only [Slt, Sgt, mem_filter, Nat.mem_divisors] at he ⊢; have := Nat.mul_div_cancel' he.1.1; exact ⟨N / e, ⟨⟨Nat.div_dvd_of_dvd he.1.1, he.1.2⟩, by nlinarith⟩, Nat.div_eq_of_eq_mul_left (by nlinarith) this.symm⟩)
      (fun d hd => by
        simp only [Sgt, mem_filter, Nat.mem_divisors] at hd
        have hchi := chi4_mul (N / d) d; rw [Nat.div_mul_cancel hd.1.1, show chi4 N = 1 by simp [chi4, hN]] at hchi
        nlinarith [sq_nonneg (chi4 (N / d) - chi4 d), abs_le.mp (abs_chi4_le_one d), abs_le.mp (abs_chi4_le_one (N / d))])
  have heq : ∑ d ∈ Seq, chi4 d = if ∃ s, s * s = N then chi4 (Nat.sqrt N) else 0 := by
    split_ifs with hsq
    · obtain ⟨s, hs⟩ := hsq
      rw [show Seq = {s} by ext d; simp only [Seq, mem_filter, Nat.mem_divisors, mem_singleton]; exact ⟨fun ⟨_, h⟩ => by nlinarith, fun h => h ▸ ⟨⟨⟨s, hs.symm⟩, by omega⟩, hs⟩⟩,
        sum_singleton, ← hs, Nat.sqrt_eq]
    · rw [show Seq = ∅ by ext d; simp only [Seq, mem_filter, notMem_empty, iff_false]; exact fun ⟨_, h⟩ => hsq ⟨d, h⟩, sum_empty]
  rw [hpart, hgt, heq]; split_ifs <;> ring

/-! ### 3. Elementary Arithmetic & Divisor Bounds -/

private lemma Icc1_eq_Ioc (N : ℕ) : Icc 1 N = Ioc 0 N := by ext n; simp; omega

theorem sum_inv_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Icc 1 N, (1 : ℝ) / k ≤ 1 + Real.log N := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hNpos
    · simp
    · rw [show Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) by ext k; simp; omega, sum_insert (by simp)]
      have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
      have hpos1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have h1 : (N : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ Real.exp (-((1 : ℝ) / ((N + 1 : ℕ) : ℝ))) := by
        have := Real.add_one_le_exp (-((1 : ℝ) / ((N + 1 : ℕ) : ℝ)))
        have : -((1 : ℝ) / ((N + 1 : ℕ) : ℝ)) + 1 = (N : ℝ) / ((N + 1 : ℕ) : ℝ) := by push_cast; field_simp; ring
        linarith
      have hlog := Real.log_le_log (div_pos hpos hpos1) h1
      rw [Real.log_div hpos.ne' hpos1.ne', Real.log_exp] at hlog; linarith [ih hNpos]

theorem sum_tau_le (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Icc 1 N, (tau n : ℝ)) ≤ (N : ℝ) * (1 + Real.log N) := by
  have hnat : ∑ n ∈ Icc 1 N, tau n = ∑ d ∈ Icc 1 N, N / d := by
    simpa only [Icc1_eq_Ioc, tau, ← ArithmeticFunction.sigma_zero_apply] using ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div N
  rw [show (∑ n ∈ Icc 1 N, (tau n : ℝ)) = ∑ d ∈ Icc 1 N, ((N / d : ℕ) : ℝ) by exact_mod_cast hnat]
  calc _ ≤ ∑ d ∈ Icc 1 N, (N : ℝ) / d := sum_le_sum fun _ _ => Nat.cast_div_le
    _ = (N : ℝ) * ∑ d ∈ Icc 1 N, (1 : ℝ) / d := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ ≤ (N : ℝ) * (1 + Real.log N) := mul_le_mul_of_nonneg_left (sum_inv_le_one_add_log N hN) (Nat.cast_nonneg N)

theorem sum_tau_div_le (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Icc 1 N, (tau n : ℝ) / n) ≤ (1 + Real.log N) ^ 2 := by
  let invAF : ArithmeticFunction ℝ := ⟨fun n => (1 : ℝ) / n, by simp⟩
  have hmul : ∀ n ∈ Ioc 0 N, (tau n : ℝ) / n = (invAF * invAF) n := fun n _ => by
    rw [ArithmeticFunction.mul_apply, sum_congr rfl fun x hx => show invAF x.1 * invAF x.2 = (1 : ℝ) / n by
      have hp : (x.1 : ℝ) * x.2 = n := by exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hx).1
      simp [invAF, ← hp]; ring, sum_const, ← Nat.map_div_right_divisors, card_map, nsmul_eq_mul, tau]; ring
  rw [Icc1_eq_Ioc, sum_congr rfl hmul, ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter]
  calc _ ≤ ∑ x ∈ Ioc 0 N ×ˢ Ioc 0 N, invAF x.1 * invAF x.2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by simp [invAF]; positivity
    _ = (∑ k ∈ Icc 1 N, (1 : ℝ) / k) ^ 2 := by rw [← Icc1_eq_Ioc, sum_product, sq, sum_mul_sum]; rfl
    _ ≤ (1 + Real.log N) ^ 2 := pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) (sum_inv_le_one_add_log N hN) 2

private lemma tau_mul_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : tau (a * b) ≤ tau a * tau b := by
  unfold tau
  have hsub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := fun d hd => by
    simp only [Nat.mem_divisors] at hd; let d1 := Nat.gcd d a
    have hpos : 0 < d1 := Nat.gcd_pos_of_pos_right d (by omega)
    have hda := Nat.gcd_dvd_right d a; have hdd := Nat.gcd_dvd_left d a
    have hdb : d / d1 ∣ b := (Nat.coprime_div_gcd_div_gcd hpos).dvd_of_dvd_mul_left <|
      (Nat.mul_dvd_mul_iff_left hpos).mp (by rw [Nat.mul_div_cancel' hdd, ← mul_assoc, Nat.mul_div_cancel' hda]; exact hd.1)
    exact mem_image.mpr ⟨(d1, d / d1), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hda, by omega⟩, Nat.mem_divisors.mpr ⟨hdb, by omega⟩⟩, Nat.mul_div_cancel' hdd⟩
  exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_product]))

theorem sum_tau_sq_le (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Icc 1 N, (tau n : ℝ) ^ 2) ≤ (N : ℝ) * (1 + Real.log N) ^ 3 := by
  let tAF : ArithmeticFunction ℝ := ⟨fun n => (tau n : ℝ), by simp [tau]⟩
  have hpt : ∀ n ∈ Ioc 0 N, (tau n : ℝ) ^ 2 ≤ (tAF * tAF) n := fun n _ => by
    rw [ArithmeticFunction.mul_apply, show (tau n : ℝ) ^ 2 = ∑ _x ∈ n.divisorsAntidiagonal, (tau n : ℝ) by
      rw [sum_const, ← Nat.map_div_right_divisors, card_map, nsmul_eq_mul, tau, sq]]
    refine sum_le_sum fun x hx => ?_
    have hne := Nat.ne_zero_of_mem_divisorsAntidiagonal hx
    rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1]; change (tau (x.1 * x.2) : ℝ) ≤ (tau x.1 : ℝ) * (tau x.2 : ℝ)
    exact_mod_cast tau_mul_le (Nat.pos_of_ne_zero hne.1) (Nat.pos_of_ne_zero hne.2)
  have hlog : 0 ≤ 1 + Real.log N := by linarith [Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN)]
  calc ∑ n ∈ Icc 1 N, (tau n : ℝ) ^ 2
      ≤ ∑ n ∈ Ioc 0 N, (tAF * tAF) n := by rw [Icc1_eq_Ioc]; exact sum_le_sum hpt
    _ = ∑ a ∈ Icc 1 N, (tau a : ℝ) * ∑ b ∈ Icc 1 (N / a), (tau b : ℝ) := by
        rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum, ← Icc1_eq_Ioc]; exact sum_congr rfl fun _ _ => by rw [← Icc1_eq_Ioc]; rfl
    _ ≤ ∑ a ∈ Icc 1 N, (tau a : ℝ) * (((N : ℝ) / a) * (1 + Real.log N)) := sum_le_sum fun a ha => by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        simp only [mem_Icc] at ha; have hM : 1 ≤ N / a := Nat.div_pos ha.2 (by omega)
        have hpos : (0 : ℝ) < ((N / a : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N / a)
        have hleN : ((N / a : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.div_le_self N a
        exact (sum_tau_le (N / a) hM).trans <| mul_le_mul Nat.cast_div_le (by linarith [Real.log_le_log hpos hleN])
          (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ (N / a : ℕ) by exact_mod_cast hM)]) (by positivity)
    _ = (N : ℝ) * (1 + Real.log N) * ∑ a ∈ Icc 1 N, (tau a : ℝ) / a := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ ≤ (N : ℝ) * (1 + Real.log N) * (1 + Real.log N) ^ 2 := mul_le_mul_of_nonneg_left (sum_tau_div_le N hN) (mul_nonneg (Nat.cast_nonneg N) hlog)
    _ = (N : ℝ) * (1 + Real.log N) ^ 3 := by ring

theorem tau_le_const_rpow (n : ℕ) (hn : 1 ≤ n) :
    (tau n : ℝ) ≤ 4096 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
  have hsm : ∀ a, (a + 1) ^ 4 ≤ 256 * 2 ^ a := fun a => by
    induction a with
    | zero => norm_num
    | succ a ih =>
      by_cases ha : a < 5
      · interval_cases a <;> norm_num
      · obtain ⟨b, rfl⟩ : ∃ b, a = b + 5 := ⟨a - 5, by omega⟩
        have : (b + 5 + 1 + 1) ^ 4 + (b ^ 4 + 20 * b ^ 3 + 138 * b ^ 2 + 356 * b + 191) = 2 * (b + 5 + 1) ^ 4 := by ring
        calc (b + 5 + 1 + 1) ^ 4 ≤ 2 * (b + 5 + 1) ^ 4 := by omega
          _ ≤ 2 * (256 * 2 ^ (b + 5)) := Nat.mul_le_mul_left 2 ih
          _ = 256 * 2 ^ (b + 5 + 1) := by ring
  have hlg : ∀ a, (a + 1) ^ 4 ≤ 16 ^ a := fun a => by
    induction a with
    | zero => norm_num
    | succ a ih =>
      have : (a + 1 + 1) ^ 4 + (15 * a ^ 4 + 56 * a ^ 3 + 72 * a ^ 2 + 32 * a) = 16 * (a + 1) ^ 4 := by ring
      calc (a + 1 + 1) ^ 4 ≤ 16 * (a + 1) ^ 4 := by omega
        _ ≤ 16 * 16 ^ a := Nat.mul_le_mul_left 16 ih
        _ = 16 ^ (a + 1) := by ring
  have h4N : tau n ^ 4 ≤ 4096 ^ 4 * n := by
    let S : Finset ℕ := {2, 3, 5, 7, 11, 13}
    rw [tau, Nat.card_divisors (by omega : n ≠ 0), ← Nat.support_factorization, ← prod_pow]
    have hn_prod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
      rw [← Nat.support_factorization]; exact Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
    calc _ ≤ ∏ p ∈ n.primeFactors, (if p ∈ S then 256 else 1) * p ^ n.factorization p := prod_le_prod' fun p hp => by
          have hpp := Nat.prime_of_mem_primeFactors hp
          split_ifs with hmem
          · exact (hsm _).trans (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left hpp.two_le _))
          · rw [one_mul]; have hp16 : 16 ≤ p := by
              by_contra hlt; push Not at hlt; have := hpp.two_le
              exact hmem (by interval_cases p <;> first | decide | exact absurd hpp (by decide))
            exact (hlg _).trans (Nat.pow_le_pow_left hp16 _)
      _ = 256 ^ (n.primeFactors ∩ S).card * n := by rw [prod_mul_distrib, hn_prod, prod_ite, prod_const_one, mul_one, prod_const]; congr 2
      _ ≤ 256 ^ 6 * n := Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by norm_num) ((card_le_card inter_subset_right).trans (by decide : S.card ≤ 6)))
      _ = 4096 ^ 4 * n := by norm_num
  have h4 : ((tau n : ℝ)) ^ ((4 : ℕ) : ℝ) ≤ (4096 * (n : ℝ) ^ ((1 : ℝ) / 4)) ^ ((4 : ℕ) : ℝ) := by
    have hnat : ((tau n : ℝ)) ^ (4 : ℕ) ≤ (4096 : ℝ) ^ (4 : ℕ) * (n : ℝ) := by exact_mod_cast h4N
    rw [Real.rpow_natCast, Real.rpow_natCast, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 4)), ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num at hnat ⊢; exact hnat
  have h1 := Real.rpow_le_rpow (by positivity) h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (by positivity)] at h1; norm_num at h1; exact h1

private lemma sum_inv_dvd_le (L g : ℕ) (hg : 0 < g) :
    ∑ k ∈ (Icc 1 L).filter (g ∣ ·), (1 : ℝ) / k ≤ ((1 : ℝ) / g) * ∑ m ∈ Icc 1 L, (1 : ℝ) / m := by
  have hbij : ∑ k ∈ (Icc 1 L).filter (g ∣ ·), (1 : ℝ) / k = ∑ m ∈ Icc 1 (L / g), (1 : ℝ) / (g * m : ℕ) :=
    sum_bij (fun k _ => k / g)
      (fun k hk => by simp only [mem_filter, mem_Icc] at hk ⊢; exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hk.2) hg, Nat.div_le_div_right hk.1.2⟩)
      (fun _ h₁ _ h₂ heq => by simp only [mem_filter] at h₁ h₂; rw [← Nat.mul_div_cancel' h₁.2, ← Nat.mul_div_cancel' h₂.2, heq])
      (fun m hm => by simp only [mem_Icc, mem_filter] at hm ⊢; exact ⟨g * m, ⟨⟨by nlinarith, (Nat.mul_le_mul_left g hm.2).trans (Nat.mul_div_le L g)⟩, dvd_mul_right g m⟩, Nat.mul_div_cancel_left m hg⟩)
      (fun k hk => by simp only [mem_filter] at hk; rw [Nat.mul_div_cancel' hk.2])
  rw [hbij, show (∑ m ∈ Icc 1 (L / g), (1 : ℝ) / (g * m : ℕ)) = ((1 : ℝ) / g) * ∑ m ∈ Icc 1 (L / g), (1 : ℝ) / m by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by push_cast; ring]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self L g)) fun _ _ _ => by positivity) (by positivity)

theorem sum_gcd_div_le (L : ℕ) (hL : 1 ≤ L) :
    ∑ k ∈ Icc 1 L, ((Nat.gcd k L : ℝ) / k) ≤ (tau L : ℝ) * (1 + Real.log L) := by
  let I := Icc 1 L; let H := ∑ m ∈ I, (1 : ℝ) / m
  rw [← sum_fiberwise_of_maps_to (g := fun k => Nat.gcd k L) (t := L.divisors) fun k _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k L, by omega⟩]
  calc _ ≤ ∑ g ∈ L.divisors, ∑ k ∈ I.filter (g ∣ ·), ((g : ℝ) / k) := sum_le_sum fun g _ =>
        (sum_congr rfl fun k hk => by simp only [mem_filter] at hk; rw [hk.2]).le.trans <|
          sum_le_sum_of_subset_of_nonneg (fun k hk => by simp only [mem_filter] at hk ⊢; exact ⟨hk.1, hk.2 ▸ Nat.gcd_dvd_left k L⟩) fun _ _ _ => by positivity
    _ ≤ ∑ _g ∈ L.divisors, (1 + Real.log L) := sum_le_sum fun g hg => by
        have hgp := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hg) (by omega)
        rw [show ∑ k ∈ I.filter (g ∣ ·), ((g : ℝ) / k) = (g : ℝ) * ∑ k ∈ I.filter (g ∣ ·), (1 : ℝ) / k by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring]
        calc _ ≤ (g : ℝ) * (((1 : ℝ) / g) * H) := mul_le_mul_of_nonneg_left (sum_inv_dvd_le L g hgp) (Nat.cast_nonneg g)
          _ = H := by field_simp [(Nat.cast_ne_zero.mpr hgp.ne')]
          _ ≤ 1 + Real.log L := sum_inv_le_one_add_log L hL
    _ = (tau L : ℝ) * (1 + Real.log L) := by rw [sum_const, nsmul_eq_mul, tau]

theorem sum_gcd3_div_le (L : ℕ) (hL : 1 ≤ L) :
    ∑ h ∈ Icc 1 L, ∑ k ∈ Icc 1 L, ((Nat.gcd (Nat.gcd h k) L : ℝ) / ((h : ℝ) * k)) ≤ (1 + Real.log L) ^ 3 := by
  let I := Icc 1 L; let H := ∑ m ∈ I, (1 : ℝ) / m; let D g := I.filter (g ∣ ·)
  rw [← sum_product', ← sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => Nat.gcd (Nat.gcd p.1 p.2) L) (t := I)
    fun _ _ => mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_right _ (by omega), Nat.gcd_le_right _ (by omega)⟩]
  calc _ ≤ ∑ g ∈ I, ∑ p ∈ D g ×ˢ D g, ((g : ℝ) / ((p.1 : ℝ) * p.2)) := sum_le_sum fun g _ =>
        (sum_congr rfl fun p hp => by simp only [mem_filter] at hp; rw [hp.2]).le.trans <|
          sum_le_sum_of_subset_of_nonneg (fun p hp => by
            simp only [D, mem_filter, mem_product] at hp ⊢; have hg : g ∣ Nat.gcd p.1 p.2 := hp.2 ▸ Nat.gcd_dvd_left _ L
            exact ⟨⟨hp.1.1, hg.trans (Nat.gcd_dvd_left _ _)⟩, ⟨hp.1.2, hg.trans (Nat.gcd_dvd_right _ _)⟩⟩) fun _ _ _ => by positivity
    _ ≤ ∑ g ∈ I, ((1 : ℝ) / g) * H ^ 2 := sum_le_sum fun g hg => by
        have hgp : 0 < g := (mem_Icc.mp hg).1
        rw [show ∑ p ∈ D g ×ˢ D g, ((g : ℝ) / ((p.1 : ℝ) * p.2)) = (g : ℝ) * (∑ k ∈ D g, (1 : ℝ) / k) ^ 2 by
          rw [sq, sum_mul_sum, ← sum_product', mul_sum]; exact sum_congr rfl fun _ _ => by ring]
        calc _ ≤ (g : ℝ) * (((1 : ℝ) / g) * H) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) (sum_inv_dvd_le L g hgp) 2) (Nat.cast_nonneg g)
          _ = ((1 : ℝ) / g) * H ^ 2 := by field_simp [(Nat.cast_ne_zero.mpr hgp.ne')]
    _ = H ^ 3 := by rw [← sum_mul]; ring
    _ ≤ (1 + Real.log L) ^ 3 := pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) (sum_inv_le_one_add_log L hL) 3

/-! ### 4. Discrete Abel Summation for Periodic Zero-Mean Functions -/

section PeriodicAbel

private lemma per_add_mul {Q : ℕ} {f : ℕ → ℤ} (hper : ∀ n, f (n + Q) = f n) (n k : ℕ) : f (n + k * Q) = f n := by
  induction k with | zero => simp | succ k ih => rw [Nat.succ_mul, ← add_assoc, hper, ih]

private lemma per_mod {Q : ℕ} {f : ℕ → ℤ} (hper : ∀ n, f (n + Q) = f n) (n : ℕ) : f (n % Q) = f n := by
  have h := per_add_mul hper (n % Q) (n / Q); rw [mul_comm, Nat.mod_add_div] at h; exact h.symm

theorem sum_periodic_mul_eq_zero (Q : ℕ) (hQ : 1 ≤ Q) (f : ℕ → ℤ)
    (hper : ∀ n, f (n + Q) = f n)
    (hodd : f 0 = 0 ∧ ∀ r, 0 < r → r < Q → f (Q - r) = -f r) (g : ℕ) :
    ∑ r ∈ range Q, f (g * r) = 0 := by
  rw [show range Q = insert 0 (Ico 1 Q) by ext r; simp; omega, sum_insert (by simp), mul_zero, hodd.1, zero_add]
  have hfg : ∀ r ∈ Ico 1 Q, f (g * (Q - r)) = -f (g * r) := fun r hr => by
    simp only [mem_Ico] at hr; rw [← per_mod hper (g * (Q - r)), ← per_mod hper (g * r)]
    by_cases h0 : (g * r) % Q = 0
    · obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h0
      have : c ≤ g := by nlinarith [Nat.mul_le_mul_left g hr.2.le]
      rw [Nat.mod_eq_zero_of_dvd ⟨g - c, by rw [Nat.mul_sub, Nat.mul_sub, ← hc, mul_comm Q g]⟩, h0, hodd.1, neg_zero]
    · have hsum : g * (Q - r) + g * r = g * Q := by rw [← Nat.mul_add, Nat.sub_add_cancel hr.2.le]
      obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero (by rw [← Nat.add_mod, hsum, Nat.mul_mod_left] : ((g * (Q - r)) % Q + (g * r) % Q) % Q = 0)
      have := Nat.mod_lt (g * (Q - r)) (by omega : 0 < Q); have h2 := Nat.mod_lt (g * r) (by omega : 0 < Q)
      rw [show (g * (Q - r)) % Q = Q - (g * r) % Q by rcases t with _ | _ | t <;> first | omega | nlinarith, hodd.2 _ (by omega) h2]
  have hinv : ∑ r ∈ Ico 1 Q, f (g * r) = ∑ r ∈ Ico 1 Q, f (g * (Q - r)) :=
    sum_bij (fun r _ => Q - r) (fun r hr => by simp only [mem_Ico] at hr ⊢; omega)
      (fun _ h₁ _ h₂ heq => by simp only [mem_Ico] at h₁ h₂; omega)
      (fun r hr => by simp only [mem_Ico] at hr; exact ⟨Q - r, by simp; omega, by omega⟩)
      (fun r hr => by simp only [mem_Ico] at hr; rw [Nat.sub_sub_self hr.2.le])
  have hneg : ∑ r ∈ Ico 1 Q, f (g * r) = -(∑ r ∈ Ico 1 Q, f (g * r)) := by
    conv_lhs => rw [hinv]
    rw [← sum_neg_distrib]; exact sum_congr rfl hfg
  omega

private lemma abel_bound_Ioc (a w : ℕ → ℝ) {B : ℝ} (T₁ T₂ : ℕ) (hT : T₁ ≤ T₂)
    (hA : ∀ k, |∑ m ∈ Ioc T₁ k, a m| ≤ B) :
    |∑ n ∈ Ioc T₁ T₂, a n * w n| ≤ B * (|w T₂| + ∑ n ∈ Ioc T₁ (T₂ - 1), |w n - w (n + 1)|) := by
  let S k := ∑ m ∈ Ioc T₁ k, a m
  have hid : ∑ n ∈ Ioc T₁ T₂, a n * w n = S T₂ * w T₂ + ∑ n ∈ Ioc T₁ (T₂ - 1), S n * (w n - w (n + 1)) := by
    induction T₂ with
    | zero =>
      have h0 : T₁ = 0 := by omega
      subst h0; simp [S]
    | succ T₂ ih =>
      rcases eq_or_lt_of_le hT with rfl | hlt
      · simp [S]
      · have hle : T₁ ≤ T₂ := by omega
        have h1 : Ioc T₁ (T₂ + 1) = insert (T₂ + 1) (Ioc T₁ T₂) := by ext n; simp; omega
        rw [h1, sum_insert (by simp), ih hle, Nat.add_sub_cancel]
        have hS : S (T₂ + 1) = a (T₂ + 1) + S T₂ := by simp only [S, h1]; exact sum_insert (by simp)
        rcases eq_or_lt_of_le hle with rfl | hlt2
        · simp [S, hS]
        · have hs : ∑ n ∈ Ioc T₁ T₂, S n * (w n - w (n + 1)) = S T₂ * (w T₂ - w (T₂ + 1)) + ∑ n ∈ Ioc T₁ (T₂ - 1), S n * (w n - w (n + 1)) := by
            conv_lhs => rw [show Ioc T₁ T₂ = insert T₂ (Ioc T₁ (T₂ - 1)) by ext n; simp; omega]
            exact sum_insert (by simp; omega)
          rw [hS, hs]; ring
  rw [hid]
  calc _ ≤ |S T₂ * w T₂| + |∑ n ∈ Ioc T₁ (T₂ - 1), S n * (w n - w (n + 1))| := abs_add_le _ _
    _ ≤ B * |w T₂| + ∑ n ∈ Ioc T₁ (T₂ - 1), B * |w n - w (n + 1)| := add_le_add
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hA T₂) (abs_nonneg _))
        ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hA n) (abs_nonneg _)))
    _ = B * (|w T₂| + ∑ n ∈ Ioc T₁ (T₂ - 1), |w n - w (n + 1)|) := by rw [← mul_sum, mul_add]

variable (Q : ℕ) (hQ : 1 ≤ Q) (f : ℕ → ℤ) (hper : ∀ n, f (n + Q) = f n)
  (hodd : f 0 = 0 ∧ ∀ r, 0 < r → r < Q → f (Q - r) = -f r) (hbd : ∀ n, |f n| ≤ Q) (g : ℕ)
include hQ hper hodd hbd

private lemma abs_sum_Ioc_le (T₁ T₂ : ℕ) : |∑ n ∈ Ioc T₁ T₂, (f (g * n) : ℝ)| ≤ (Q : ℝ) ^ 2 := by
  let F n := f (g * n)
  have hsh : ∀ a, ∑ r ∈ range Q, F (a + r) = 0 := fun a => by
    induction a with
    | zero => simpa [F] using sum_periodic_mul_eq_zero Q hQ f hper hodd g
    | succ a ih =>
      have h1 := sum_range_succ (fun r => F (a + r)) Q; have h2 := sum_range_succ' (fun r => F (a + r)) Q
      have hFp : F (a + Q) = F a := by simp only [F, Nat.mul_add]; exact per_add_mul hper (g * a) g
      rw [ih, zero_add, hFp] at h1; rw [add_zero] at h2
      have : ∑ r ∈ range Q, F (a + 1 + r) = ∑ r ∈ range Q, F (a + (r + 1)) := sum_congr rfl fun _ _ => by ring_nf
      linarith
  have hrg : ∀ m, |∑ j ∈ range m, (F (T₁ + 1 + j) : ℝ)| ≤ (Q : ℝ) ^ 2 := fun m => by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < Q
      · calc _ ≤ ∑ j ∈ range m, |(F (T₁ + 1 + j) : ℝ)| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ range m, (Q : ℝ) := sum_le_sum fun j _ => by exact_mod_cast hbd (g * (T₁ + 1 + j))
          _ = (m : ℝ) * Q := by simp
          _ ≤ (Q : ℝ) ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm.le) (Nat.cast_nonneg Q)
      · rw [show m = (m - Q) + Q by omega, sum_range_add]
        have h0 : ∑ j ∈ range Q, (F (T₁ + 1 + (m - Q + j)) : ℝ) = 0 := by
          have : ∑ j ∈ range Q, F (T₁ + 1 + (m - Q + j)) = 0 := by rw [← hsh (T₁ + 1 + (m - Q))]; exact sum_congr rfl fun _ _ => by congr 1; ring
          exact_mod_cast this
        rw [h0, add_zero]; exact ih (m - Q) (by omega)
  by_cases hle : T₂ ≤ T₁
  · rw [Ioc_eq_empty (by omega), sum_empty, abs_zero]; positivity
  · have hIoc : ∑ n ∈ Ioc T₁ T₂, (F n : ℝ) = ∑ j ∈ range (T₂ - T₁), (F (T₁ + 1 + j) : ℝ) :=
      sum_bij (fun n _ => n - (T₁ + 1)) (fun n hn => by simp only [mem_Ioc, mem_range] at hn ⊢; omega)
        (fun _ h₁ _ h₂ heq => by simp only [mem_Ioc] at h₁ h₂; omega)
        (fun j hj => by simp only [mem_range, mem_Ioc] at hj ⊢; exact ⟨T₁ + 1 + j, by omega, by omega⟩)
        (fun n hn => by simp only [mem_Ioc] at hn; congr 2; omega)
    rw [hIoc]; exact hrg (T₂ - T₁)

theorem abs_sum_periodic_le (T : ℕ) : |∑ n ∈ Icc 1 T, (f (g * n) : ℝ)| ≤ (Q : ℝ) ^ 2 := by
  rw [Icc1_eq_Ioc]; exact abs_sum_Ioc_le Q hQ f hper hodd hbd g 0 T

theorem abs_sum_periodic_mul_le (T₁ T₂ : ℕ) :
    |∑ n ∈ Ioc T₁ T₂, (f (g * n) : ℝ) * n| ≤ 2 * (Q : ℝ) ^ 2 * (T₂ : ℝ) := by
  by_cases hle : T₂ ≤ T₁
  · rw [Ioc_eq_empty (by omega), sum_empty, abs_zero]; positivity
  · refine (abel_bound_Ioc (fun n => (f (g * n) : ℝ)) (fun n => (n : ℝ)) T₁ T₂ (by omega)
      (abs_sum_Ioc_le Q hQ f hper hodd hbd g T₁)).trans ?_
    have hs : ∑ n ∈ Ioc T₁ (T₂ - 1), |(n : ℝ) - ((n + 1 : ℕ) : ℝ)| = ((T₂ - 1 - T₁ : ℕ) : ℝ) := by
      have h1 : ∀ n ∈ Ioc T₁ (T₂ - 1), |(n : ℝ) - ((n + 1 : ℕ) : ℝ)| = 1 := fun n _ => by push_cast; norm_num
      rw [sum_congr rfl h1, sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
    rw [Nat.abs_cast, hs]
    have : ((T₂ - 1 - T₁ : ℕ) : ℝ) ≤ T₂ := by exact_mod_cast (by omega : T₂ - 1 - T₁ ≤ T₂)
    nlinarith [sq_nonneg (Q : ℝ)]

private lemma abs_sum_div_tight (T₁ T₂ : ℕ) (hT : 1 ≤ T₁) :
    |∑ n ∈ Ioc T₁ T₂, (f (g * n) : ℝ) / n| ≤ (Q : ℝ) ^ 2 / (T₁ : ℝ) := by
  by_cases hle : T₂ ≤ T₁
  · rw [Ioc_eq_empty (by omega), sum_empty, abs_zero]; positivity
  · have hlt : T₁ < T₂ := by omega
    have htel : ∀ M, T₁ < M → ∑ n ∈ Ioc T₁ (M - 1), |(1 : ℝ) / n - (1 : ℝ) / (n + 1 : ℕ)| = (1 : ℝ) / (T₁ + 1 : ℕ) - (1 : ℝ) / M := fun M => by
      induction M with
      | zero => omega
      | succ M ih =>
        intro hM; rw [Nat.add_sub_cancel]
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hM) with rfl | hlt2
        · simp
        · rw [show Ioc T₁ M = insert M (Ioc T₁ (M - 1)) by ext n; simp; omega, sum_insert (by simp; omega), ih hlt2,
            abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < M)) (by exact_mod_cast (by omega : M ≤ M + 1))))]; ring
    rw [show ∑ n ∈ Ioc T₁ T₂, (f (g * n) : ℝ) / n = ∑ n ∈ Ioc T₁ T₂, (f (g * n) : ℝ) * ((1 : ℝ) / n) from sum_congr rfl fun _ _ => by ring]
    calc _ ≤ (Q : ℝ) ^ 2 * (|(1 : ℝ) / T₂| + ∑ n ∈ Ioc T₁ (T₂ - 1), |(1 : ℝ) / n - (1 : ℝ) / (n + 1 : ℕ)|) :=
          abel_bound_Ioc _ _ T₁ T₂ hlt.le (abs_sum_Ioc_le Q hQ f hper hodd hbd g T₁)
      _ = (Q : ℝ) ^ 2 * ((1 : ℝ) / (T₁ + 1 : ℕ)) := by rw [abs_div, abs_one, Nat.abs_cast, htel T₂ hlt]; ring
      _ ≤ (Q : ℝ) ^ 2 / (T₁ : ℝ) := by
          rw [one_div, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ (by exact_mod_cast hT) (by exact_mod_cast (by omega : T₁ ≤ T₁ + 1))) (sq_nonneg _)

theorem abs_sum_periodic_div_le (T₁ T₂ : ℕ) (hT : 1 ≤ T₁) :
    |∑ n ∈ Ioc T₁ T₂, (f (g * n) : ℝ) / n| ≤ 2 * (Q : ℝ) ^ 2 / (T₁ : ℝ) := by
  have h := abs_sum_div_tight Q hQ f hper hodd hbd g T₁ T₂ hT; have : 0 ≤ (Q : ℝ) ^ 2 / T₁ := by positivity
  rw [mul_div_assoc]; linarith

theorem exists_limit_periodic_div :
    ∃ L : ℝ, |L| ≤ 2 * (Q : ℝ) ^ 2 ∧
      ∀ T : ℕ, 1 ≤ T → |(∑ n ∈ Icc 1 T, (f (g * n) : ℝ) / n) - L| ≤ 2 * (Q : ℝ) ^ 2 / (T : ℝ) := by
  let s T := ∑ n ∈ Icc 1 T, (f (g * n) : ℝ) / n
  have hdiff : ∀ T₁ T₂, 1 ≤ T₁ → T₁ ≤ T₂ → |s T₂ - s T₁| ≤ (Q : ℝ) ^ 2 / T₁ := fun T₁ T₂ hT₁ hle => by
    have hu : Icc 1 T₂ = Icc 1 T₁ ∪ Ioc T₁ T₂ := by ext n; simp; omega
    have hd : Disjoint (Icc 1 T₁) (Ioc T₁ T₂) := disjoint_left.mpr fun n h1 h2 => by simp only [mem_Icc, mem_Ioc] at h1 h2; omega
    rw [show s T₂ - s T₁ = ∑ n ∈ Ioc T₁ T₂, (f (g * n) : ℝ) / n by simp only [s, hu, sum_union hd]; ring]
    exact abs_sum_div_tight Q hQ f hper hodd hbd g T₁ T₂ hT₁
  have hcauchy : CauchySeq s := Metric.cauchySeq_iff.mpr fun ε hε => by
    obtain ⟨N, hN⟩ := exists_nat_gt ((Q : ℝ) ^ 2 / ε)
    refine ⟨max N 1, fun m hm n hn => ?_⟩
    have hbd' : ∀ a b, max N 1 ≤ a → a ≤ b → |s b - s a| < ε := fun a b ha hab => by
      have ha1 : 1 ≤ a := (le_max_right N 1).trans ha
      have haN : (Q : ℝ) ^ 2 / ε < a := hN.trans_le (by exact_mod_cast (le_max_left N 1).trans ha)
      exact (hdiff a b ha1 hab).trans_lt (by rw [div_lt_iff₀ (by exact_mod_cast ha1)]; rw [div_lt_iff₀ hε] at haN; linarith)
    rw [Real.dist_eq]; rcases le_total m n with h | h
    · rw [abs_sub_comm]; exact hbd' m n hm h
    · exact hbd' n m hn h
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have htight : ∀ T, 1 ≤ T → |s T - L| ≤ (Q : ℝ) ^ 2 / T := fun T hT =>
    le_of_tendsto ((tendsto_const_nhds.sub hL).abs) <| by filter_upwards [eventually_ge_atTop T] with T₂ hT₂; rw [abs_sub_comm]; exact hdiff T T₂ hT hT₂
  refine ⟨L, ?_, fun T hT => ?_⟩
  · have hs1 : |s 1| ≤ (Q : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
      have h1 : |(f (g * 1) : ℝ)| ≤ Q := by exact_mod_cast hbd (g * 1)
      simpa [s] using h1.trans (by nlinarith : (Q : ℝ) ≤ (Q : ℝ) ^ 2)
    calc |L| = |s 1 - (s 1 - L)| := by ring_nf
      _ ≤ |s 1| + |s 1 - L| := abs_sub _ _
      _ ≤ (Q : ℝ) ^ 2 + (Q : ℝ) ^ 2 / (1 : ℕ) := add_le_add hs1 (htight 1 le_rfl)
      _ = 2 * (Q : ℝ) ^ 2 := by norm_num; ring
  · have h := htight T hT; have : 0 ≤ (Q : ℝ) ^ 2 / T := by positivity
    rw [mul_div_assoc]; linarith

end PeriodicAbel

end M1

namespace M2

open scoped BigOperators
open Finset
open Nat (Coprime totient)
open Real (log sin)


private lemma norm_chi4_le (n : ℕ) : ‖(chi4 n : ℂ)‖ ≤ 1 := by unfold chi4; split_ifs <;> simp

private lemma chi4_neg_add {a b : ℕ} (h : 4 ∣ a + b) : chi4 a = -chi4 b := by
  unfold chi4; obtain ⟨k, hk⟩ := h; split_ifs <;> omega

private lemma sum_inv_le_log (N : ℕ) (hN : 1 ≤ N) : ∑ k ∈ Icc 1 N, (1 : ℝ) / k ≤ 1 + log N := by
  induction N with
  | zero => omega
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have h1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      rw [show Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) by ext x; simp only [mem_Icc, mem_insert]; omega,
        sum_insert (by simp)]
      have hp1 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hp2 : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      have hl := Real.log_le_sub_one_of_pos (div_pos hp1 hp2)
      rw [Real.log_div hp1.ne' hp2.ne'] at hl
      have : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by push_cast; field_simp; ring
      linarith [ih h1]

private lemma sum_dvd_inv_le (L g : ℕ) (hL : 1 ≤ L) (hg : 1 ≤ g) :
    ∑ t ∈ (Icc 1 L).filter (g ∣ ·), (g : ℝ) / t ≤ 1 + log L := by
  have hgp : (0 : ℝ) < g := Nat.cast_pos.mpr (by omega)
  have hsub : (Icc 1 L).filter (g ∣ ·) ⊆ (Icc 1 L).image (g * ·) := fun _ ht => by
    simp only [mem_filter, mem_Icc] at ht; obtain ⟨⟨h1, h2⟩, ⟨m, rfl⟩⟩ := ht
    exact mem_image.mpr ⟨m, mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h => by simp [h] at h1,
      le_trans (Nat.le_mul_of_pos_left m (by omega)) h2⟩, rfl⟩
  calc _ ≤ ∑ t ∈ (Icc 1 L).image (g * ·), (g : ℝ) / t := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∑ m ∈ Icc 1 L, (g : ℝ) / ((g * m : ℕ) : ℝ) := sum_image fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (by omega) h
    _ = ∑ m ∈ Icc 1 L, (1 : ℝ) / m := sum_congr rfl fun _ _ => by push_cast; rw [div_mul_eq_div_div, div_self hgp.ne']
    _ ≤ 1 + log L := sum_inv_le_log L hL

private lemma sum_gcd_div_le (L : ℕ) (hL : 1 ≤ L) :
    ∑ t ∈ Icc 1 L, (Nat.gcd t L : ℝ) / t ≤ (tau L : ℝ) * (1 + log L) := by
  have hL0 : L ≠ 0 := by omega
  calc _ ≤ ∑ t ∈ Icc 1 L, ∑ g ∈ L.divisors, if g ∣ t then (g : ℝ) / t else 0 := sum_le_sum fun t _ => by
        simpa [Nat.gcd_dvd_left t L] using single_le_sum (f := fun g => if g ∣ t then (g : ℝ) / t else 0)
          (fun _ _ => by split_ifs <;> positivity) (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right t L, hL0⟩)
    _ = ∑ g ∈ L.divisors, ∑ t ∈ (Icc 1 L).filter (g ∣ ·), (g : ℝ) / t := by
        rw [sum_comm]; exact sum_congr rfl fun _ _ => (sum_filter _ _).symm
    _ ≤ ∑ _g ∈ L.divisors, (1 + log L) := sum_le_sum fun g hg => sum_dvd_inv_le L g hL (Nat.pos_of_mem_divisors hg)
    _ = (tau L : ℝ) * (1 + log L) := by rw [sum_const, nsmul_eq_mul]; rfl

private lemma sum_gcd3_div_le (L : ℕ) (hL : 1 ≤ L) :
    ∑ h ∈ Icc 1 L, ∑ k ∈ Icc 1 L, (Nat.gcd (Nat.gcd h k) L : ℝ) / ((h : ℝ) * k) ≤ (1 + log L) ^ 3 := by
  have hL0 : L ≠ 0 := by omega
  have hlog : 0 ≤ 1 + log L := by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hL)]
  let T : ℕ → ℕ → ℕ → ℝ := fun g h k =>
    (1 / (g : ℝ)) * (if g ∣ h then (g : ℝ) / h else 0) * (if g ∣ k then (g : ℝ) / k else 0)
  have hsw : ∑ h ∈ Icc 1 L, ∑ k ∈ Icc 1 L, ∑ g ∈ L.divisors, T g h k =
      ∑ g ∈ L.divisors, (1 / (g : ℝ)) *
        ((∑ h ∈ (Icc 1 L).filter (g ∣ ·), (g : ℝ) / h) * (∑ k ∈ (Icc 1 L).filter (g ∣ ·), (g : ℝ) / k)) := by
    trans (∑ h ∈ Icc 1 L, ∑ g ∈ L.divisors, ∑ k ∈ Icc 1 L, T g h k)
    · exact sum_congr rfl fun _ _ => sum_comm
    rw [sum_comm]; exact sum_congr rfl fun _ _ => by simp_rw [T, mul_assoc, ← mul_sum, ← sum_mul, sum_filter]
  have hdv : ∑ g ∈ L.divisors, (1 / (g : ℝ)) *
      ((∑ h ∈ (Icc 1 L).filter (g ∣ ·), (g : ℝ) / h) * (∑ k ∈ (Icc 1 L).filter (g ∣ ·), (g : ℝ) / k)) ≤
      (∑ g ∈ Icc 1 L, (1 : ℝ) / g) * (1 + log L) ^ 2 :=
    calc _ ≤ ∑ g ∈ L.divisors, (1 / (g : ℝ)) * (1 + log L) ^ 2 :=
          sum_le_sum fun g hg => mul_le_mul_of_nonneg_left (by
            have h1 := sum_dvd_inv_le L g hL (Nat.pos_of_mem_divisors hg)
            rw [sq]; exact mul_le_mul h1 h1 (sum_nonneg fun _ _ => by positivity) hlog) (by positivity)
      _ = (∑ g ∈ L.divisors, (1 : ℝ) / g) * (1 + log L) ^ 2 := by rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (fun g hg => mem_Icc.mpr
          ⟨Nat.pos_of_mem_divisors hg, Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hg)⟩)
          fun _ _ _ => by positivity) (sq_nonneg _)
  calc _ ≤ ∑ h ∈ Icc 1 L, ∑ k ∈ Icc 1 L, ∑ g ∈ L.divisors, T g h k := sum_le_sum fun h _ => sum_le_sum fun k _ => by
        let d := Nat.gcd (Nat.gcd h k) L
        have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_right _ (by omega))
        have hdh : d ∣ h := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
        have hdk : d ∣ k := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
        rw [show (d : ℝ) / ((h : ℝ) * k) = T d h k by simp only [T, if_pos hdh, if_pos hdk]; field_simp [hd.ne']]
        exact single_le_sum (f := fun g => T g h k) (fun _ _ => by dsimp only [T]; split_ifs <;> positivity)
          (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hL0⟩)
    _ ≤ (∑ g ∈ Icc 1 L, (1 : ℝ) / g) * (1 + log L) ^ 2 := hsw ▸ hdv
    _ ≤ (1 + log L) * (1 + log L) ^ 2 := mul_le_mul_of_nonneg_right (sum_inv_le_log L hL) (sq_nonneg _)
    _ = (1 + log L) ^ 3 := by ring

/-! ### Section 2: Kloosterman Sums & CRT Twisted Multiplicativity -/

noncomputable def kloostermanSum (u v : ℤ) (m : ℕ) [NeZero m] : ℂ :=
  ∑ x : (ZMod m)ˣ, (ZMod.toCircle ((u : ZMod m) * x.1 + (v : ZMod m) * (x⁻¹).1) : ℂ)

private noncomputable def kZ {m : ℕ} [NeZero m] (a b : ZMod m) : ℂ :=
  ∑ x : (ZMod m)ˣ, ZMod.stdAddChar (a * x.1 + b * (x⁻¹).1)

private lemma norm_eZ {m : ℕ} [NeZero m] (x : ZMod m) : ‖ZMod.stdAddChar x‖ = 1 := by
  simpa [ZMod.stdAddChar_apply] using Circle.norm_coe (ZMod.toCircle x)

private lemma star_eZ {m : ℕ} [NeZero m] (x : ZMod m) : star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (norm_eZ x)]; rfl

lemma kloostermanSum_comm (u v : ℤ) (m : ℕ) [NeZero m] : kloostermanSum u v m = kloostermanSum v u m := by
  change kZ _ _ = kZ _ _; exact Fintype.sum_equiv (Equiv.inv (ZMod m)ˣ) _ _ fun _ => by simp [add_comm]

private lemma kZ_mul_unit {m : ℕ} [NeZero m] (a b : ZMod m) (t : (ZMod m)ˣ) :
    kZ (a * t.1) (b * (t⁻¹).1) = kZ a b :=
  Fintype.sum_equiv (Equiv.mulLeft t) _ _ fun x => by
    change ZMod.stdAddChar (a * t.1 * x.1 + b * (t⁻¹).1 * (x⁻¹).1) = ZMod.stdAddChar (a * (t * x).1 + b * ((t * x)⁻¹).1)
    simp only [Units.val_mul, mul_inv_rev]; congr 1; ring

lemma kloostermanSum_one (u v : ℤ) : kloostermanSum u v 1 = 1 := by
  change kZ (u : ZMod 1) (v : ZMod 1) = 1; simp [kZ, Subsingleton.elim _ (0 : ZMod 1)]

private lemma eZ_pow_mul {p r s k : ℕ} [NeZero p] (h : s + r = k) (w : ZMod (p ^ k)) :
    ZMod.stdAddChar (((p ^ s : ℕ) : ZMod (p ^ k)) * w) = ZMod.stdAddChar (ZMod.cast w : ZMod (p ^ r)) := by
  have h1 : ((p ^ s : ℕ) : ZMod (p ^ k)) * w = ((p ^ s * w.val : ℕ) : ZMod (p ^ k)) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  have h2 : (ZMod.cast w : ZMod (p ^ r)) = ((w.val : ℕ) : ZMod (p ^ r)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val w]; exact ZMod.cast_natCast (pow_dvd_pow p (by omega)) w.val
  rw [h1, h2, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ZMod.toCircle_natCast, ZMod.toCircle_natCast]
  congr 1
  have hpk : ((p ^ k : ℕ) : ℂ) = ((p ^ s : ℕ) : ℂ) * ((p ^ r : ℕ) : ℂ) := by rw [← Nat.cast_mul, ← pow_add, h]
  have hps : ((p ^ s : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hpr : ((p ^ r : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [hpk, Nat.cast_mul]; field_simp [hps, hpr]

private lemma crt_fst {m₁ m₂ : ℕ} (h : Coprime m₁ m₂) (z : ZMod (m₁ * m₂)) :
    (ZMod.chineseRemainder h z).1 = (ZMod.cast z : ZMod m₁) := by
  have hh : (RingHom.fst (ZMod m₁) (ZMod m₂)).comp (ZMod.chineseRemainder h).toRingHom =
      ZMod.castHom (dvd_mul_right m₁ m₂) (ZMod m₁) := RingHom.ext_zmod _ _
  simpa [ZMod.castHom_apply] using congrFun (congrArg DFunLike.coe hh) z

private lemma crt_snd {m₁ m₂ : ℕ} (h : Coprime m₁ m₂) (z : ZMod (m₁ * m₂)) :
    (ZMod.chineseRemainder h z).2 = (ZMod.cast z : ZMod m₂) := by
  have hh : (RingHom.snd (ZMod m₁) (ZMod m₂)).comp (ZMod.chineseRemainder h).toRingHom =
      ZMod.castHom (dvd_mul_left m₂ m₁) (ZMod m₂) := RingHom.ext_zmod _ _
  simpa [ZMod.castHom_apply] using congrFun (congrArg DFunLike.coe hh) z

private lemma eZ_crt {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (h : Coprime m₁ m₂) (z : ZMod (m₁ * m₂)) :
    ZMod.stdAddChar z = ZMod.stdAddChar (((((m₂ : ZMod m₁)⁻¹).val : ℕ) : ZMod m₁) * (ZMod.cast z : ZMod m₁)) *
      ZMod.stdAddChar (((((m₁ : ZMod m₂)⁻¹).val : ℕ) : ZMod m₂) * (ZMod.cast z : ZMod m₂)) := by
  set k₁ := ((m₂ : ZMod m₁)⁻¹).val; set k₂ := ((m₁ : ZMod m₂)⁻¹).val
  have hk₁ : ((m₂ * k₁ + m₁ * k₂ : ℕ) : ZMod m₁) = 1 := by
    push_cast; rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val, ZMod.coe_mul_inv_eq_one m₂ h.symm]
  have hk₂ : ((m₂ * k₁ + m₁ * k₂ : ℕ) : ZMod m₂) = 1 := by
    push_cast; rw [ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val, ZMod.coe_mul_inv_eq_one m₁ h]
  have hmod : m₂ * k₁ + m₁ * k₂ ≡ 1 [MOD m₁ * m₂] := (Nat.modEq_and_modEq_iff_modEq_mul h).mp
    ⟨(ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using hk₁),
     (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using hk₂)⟩
  have hz : z = ((z.val * (m₂ * k₁ + m₁ * k₂) : ℕ) : ZMod (m₁ * m₂)) := by
    rw [Nat.cast_mul, show ((m₂ * k₁ + m₁ * k₂ : ℕ) : ZMod (m₁ * m₂)) = 1 by
      simpa using (ZMod.natCast_eq_natCast_iff _ 1 (m₁ * m₂)).mpr hmod, mul_one, ZMod.natCast_zmod_val]
  have hc₁ : (ZMod.cast z : ZMod m₁) = (z.val : ZMod m₁) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]; exact ZMod.cast_natCast (dvd_mul_right m₁ m₂) z.val
  have hc₂ : (ZMod.cast z : ZMod m₂) = (z.val : ZMod m₂) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]; exact ZMod.cast_natCast (dvd_mul_left m₂ m₁) z.val
  conv_lhs => rw [hz]
  rw [hc₁, hc₂, ← Nat.cast_mul, ← Nat.cast_mul, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply,
    ZMod.stdAddChar_apply, ZMod.toCircle_natCast, ZMod.toCircle_natCast, ZMod.toCircle_natCast, ← Complex.exp_add]
  congr 1; push_cast
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne m₁), Nat.cast_ne_zero.mpr (NeZero.ne m₂)]

private lemma cop_val_inv {m n : ℕ} [NeZero m] (h : Coprime m n) : Coprime ((n : ZMod m)⁻¹).val m := by
  rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
  exact isUnit_iff_exists_inv.mpr ⟨n, by rw [mul_comm, ZMod.coe_mul_inv_eq_one n h.symm]⟩

private lemma gcd_int_cop {u : ℤ} {k m : ℕ} (h : Coprime k m) : Nat.gcd (u * (k : ℤ)).natAbs m = Nat.gcd u.natAbs m := by
  rw [Int.natAbs_mul, Int.natAbs_natCast, h.gcd_mul_right_cancel]

theorem kloostermanSum_mul_coprime (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂] (h : Coprime m₁ m₂) (u v : ℤ) :
    kloostermanSum u v (m₁ * m₂) =
      kloostermanSum (u * (((m₂ : ZMod m₁)⁻¹).val : ℤ)) (v * (((m₂ : ZMod m₁)⁻¹).val : ℤ)) m₁ *
      kloostermanSum (u * (((m₁ : ZMod m₂)⁻¹).val : ℤ)) (v * (((m₁ : ZMod m₂)⁻¹).val : ℤ)) m₂ := by
  let e : (ZMod (m₁ * m₂))ˣ ≃* (ZMod m₁)ˣ × (ZMod m₂)ˣ :=
    (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits
  change kZ _ _ = kZ _ _ * kZ _ _; unfold kZ; rw [sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e.toEquiv _ _ fun x => ?_
  rw [eZ_crt h]
  have h1 := map_add (ZMod.castHom (dvd_mul_right m₁ m₂) (ZMod m₁)) ((u : ZMod (m₁ * m₂)) * x.1) ((v : ZMod (m₁ * m₂)) * (x⁻¹).1)
  have h2 := map_add (ZMod.castHom (dvd_mul_left m₂ m₁) (ZMod m₂)) ((u : ZMod (m₁ * m₂)) * x.1) ((v : ZMod (m₁ * m₂)) * (x⁻¹).1)
  simp only [ZMod.castHom_apply, map_mul, map_intCast] at h1 h2
  have he₁ : (ZMod.cast x.1 : ZMod m₁) = (e x).1.1 := (crt_fst h x.1).symm
  have he₂ : (ZMod.cast x.1 : ZMod m₂) = (e x).2.1 := (crt_snd h x.1).symm
  have hi₁ : (ZMod.cast (x⁻¹).1 : ZMod m₁) = ((e x).1⁻¹).1 := by
    rw [← crt_fst h (x⁻¹).1]; change ((e x⁻¹).1 : ZMod m₁) = _; rw [map_inv]; rfl
  have hi₂ : (ZMod.cast (x⁻¹).1 : ZMod m₂) = ((e x).2⁻¹).1 := by
    rw [← crt_snd h (x⁻¹).1]; change ((e x⁻¹).2 : ZMod m₂) = _; rw [map_inv]; rfl
  have hec : e.toEquiv x = e x := rfl
  rw [h1, h2, he₁, he₂, hi₁, hi₂, hec]
  congr 1 <;> congr 1 <;> push_cast <;> ring

private lemma exists_pp_split {m : ℕ} (hm0 : m ≠ 0) (hm1 : m ≠ 1) :
    ∃ p k m₂ : ℕ, p.Prime ∧ 1 ≤ k ∧ p ^ k * m₂ = m ∧ Coprime (p ^ k) m₂ ∧ 0 < m₂ ∧ m₂ < m := by
  set p := m.minFac; have hp : p.Prime := Nat.minFac_prime hm1
  set k := m.factorization p; have hk : 1 ≤ k := hp.factorization_pos_of_dvd hm0 (Nat.minFac_dvd m)
  set m₂ := m / p ^ k; have hme : p ^ k * m₂ = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hp2 : 0 < m₂ := Nat.pos_of_ne_zero fun h => hm0 (by rw [← hme, h, mul_zero])
  exact ⟨p, k, m₂, hp, hk, hme, (Nat.coprime_ordCompl hp hm0).pow_left k, hp2,
    hme ▸ lt_mul_of_one_lt_left hp2 (one_lt_pow₀ hp.one_lt (by omega))⟩

/-! ### Section 3: Ramanujan Sums -/

private lemma norm_kS_zero_pp (p k : ℕ) [NeZero p] (hp : p.Prime) (hk : 1 ≤ k) (v : ℤ) :
    ‖kloostermanSum 0 v (p ^ k)‖ ≤ (Nat.gcd v.natAbs (p ^ k) : ℝ) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hA : ∑ x : ZMod (p ^ (k' + 1)), ZMod.stdAddChar (x * (v : ZMod (p ^ (k' + 1)))) =
      if (v : ZMod (p ^ (k' + 1))) = 0 then ((p ^ (k' + 1) : ℕ) : ℂ) else 0 := by
    simpa [ZMod.card] using AddChar.sum_mulShift (v : ZMod (p ^ (k' + 1))) (ZMod.isPrimitive_stdAddChar _)
  have hB : ∑ y : ZMod (p ^ k'), ZMod.stdAddChar (y * (v : ZMod (p ^ k'))) =
      if (v : ZMod (p ^ k')) = 0 then ((p ^ k' : ℕ) : ℂ) else 0 := by
    simpa [ZMod.card] using AddChar.sum_mulShift (v : ZMod (p ^ k')) (ZMod.isPrimitive_stdAddChar _)
  have hsp : ∑ x : ZMod (p ^ (k' + 1)), ZMod.stdAddChar (x * (v : ZMod (p ^ (k' + 1)))) =
      kloostermanSum 0 v (p ^ (k' + 1)) + ∑ y : ZMod (p ^ k'), ZMod.stdAddChar (y * (v : ZMod (p ^ k'))) := by
    rw [← sum_filter_add_sum_filter_not univ (IsUnit : ZMod (p ^ (k' + 1)) → Prop)]
    congr 1
    · rw [kloostermanSum_comm]; change _ = kZ _ _
      exact (sum_bij (fun (u : (ZMod (p ^ (k' + 1)))ˣ) _ => (u : ZMod (p ^ (k' + 1))))
        (fun u _ => mem_filter.mpr ⟨mem_univ _, u.isUnit⟩) (fun _ _ _ _ h => Units.ext h)
        (fun _ hx => let ⟨u, hu⟩ := (mem_filter.mp hx).2; ⟨u, mem_univ _, hu⟩) (fun _ _ => by simp [mul_comm])).symm
    · refine (sum_bij (fun (y : ZMod (p ^ k')) _ => ((p * y.val : ℕ) : ZMod (p ^ (k' + 1))))
        (fun y _ => mem_filter.mpr ⟨mem_univ _, by
          rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp (Nat.succ_pos k')]; exact not_not.mpr (dvd_mul_right p _)⟩)
        (fun y₁ _ y₂ _ heq => by
          have h1 : p * y₁.val < p ^ (k' + 1) := by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left y₁.val_lt hp.pos
          have h2 : p * y₂.val < p ^ (k' + 1) := by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left y₂.val_lt hp.pos
          have hv : p * y₁.val = p * y₂.val := by
            have := congrArg ZMod.val heq; rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at this
          rw [← ZMod.natCast_zmod_val y₁, ← ZMod.natCast_zmod_val y₂, Nat.eq_of_mul_eq_mul_left hp.pos hv])
        (fun x hx => by
          have hnu : p ∣ x.val := by
            have := (mem_filter.mp hx).2
            rwa [← ZMod.natCast_zmod_val x, ZMod.isUnit_natCast_iff_not_dvd_pow hp (Nat.succ_pos k'), not_not] at this
          obtain ⟨q, hq⟩ := hnu
          have hql : q < p ^ k' := Nat.lt_of_mul_lt_mul_left (a := p) (hq ▸ by simpa [pow_succ'] using x.val_lt)
          exact ⟨q, mem_univ _, by rw [ZMod.val_natCast_of_lt hql, ← hq, ZMod.natCast_zmod_val]⟩)
        (fun y _ => by
          rw [show ((p * y.val : ℕ) : ZMod (p ^ (k' + 1))) * (v : ZMod (p ^ (k' + 1))) =
            ((p ^ 1 : ℕ) : ZMod (p ^ (k' + 1))) * ((y.val : ZMod (p ^ (k' + 1))) * (v : ZMod (p ^ (k' + 1)))) by push_cast; ring,
            eZ_pow_mul (by omega : 1 + k' = k' + 1)]
          have hh := map_mul (ZMod.castHom (pow_dvd_pow p (Nat.le_succ k')) (ZMod (p ^ k')))
            (y.val : ZMod (p ^ (k' + 1))) (v : ZMod (p ^ (k' + 1)))
          simp only [ZMod.castHom_apply, map_natCast, map_intCast, ZMod.natCast_zmod_val] at hh
          exact (congrArg ZMod.stdAddChar hh).symm)).symm
  rw [show kloostermanSum 0 v (p ^ (k' + 1)) = (if (v : ZMod (p ^ (k' + 1))) = 0 then ((p ^ (k' + 1) : ℕ) : ℂ) else 0) -
      (if (v : ZMod (p ^ k')) = 0 then ((p ^ k' : ℕ) : ℂ) else 0) by linear_combination hsp.symm + hA - hB]
  have hdvd : ∀ m : ℕ, (v : ZMod m) = 0 ↔ m ∣ v.natAbs := fun _ => by rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
  by_cases h1 : (v : ZMod (p ^ (k' + 1))) = 0
  · have h1' := (hdvd _).mp h1
    have h2 : (v : ZMod (p ^ k')) = 0 := (hdvd _).mpr (dvd_trans (pow_dvd_pow p (Nat.le_succ k')) h1')
    rw [if_pos h1, if_pos h2, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (Nat.pow_le_pow_right hp.pos (Nat.le_succ k')))),
      Nat.gcd_eq_right h1']
    linarith [Nat.cast_nonneg (α := ℝ) (p ^ k')]
  · rw [if_neg h1, zero_sub, norm_neg]
    by_cases h2 : (v : ZMod (p ^ k')) = 0
    · rw [if_pos h2, Complex.norm_natCast]
      exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (pow_pos hp.pos _))
        (Nat.dvd_gcd ((hdvd _).mp h2) (pow_dvd_pow p (Nat.le_succ k')))
    · simp [if_neg h2]

theorem norm_kloostermanSum_zero_left (m : ℕ) [NeZero m] (v : ℤ) :
    ‖kloostermanSum 0 v m‖ ≤ (Nat.gcd v.natAbs m : ℝ) := by
  revert v ‹NeZero m›
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm v; rcases eq_or_ne m 1 with rfl | hm1
    · simp [kloostermanSum_one]
    · obtain ⟨p, k, m₂, hp, hk, rfl, hcop, hm₂_pos, hm₂_lt⟩ := exists_pp_split (NeZero.ne m) hm1
      have : NeZero p := ⟨hp.ne_zero⟩; have : NeZero m₂ := ⟨hm₂_pos.ne'⟩
      rw [kloostermanSum_mul_coprime (p ^ k) m₂ hcop 0 v, zero_mul, zero_mul, norm_mul]
      have h1 := norm_kS_zero_pp p k hp hk (v * (((m₂ : ZMod (p ^ k))⁻¹).val : ℤ))
      rw [gcd_int_cop (cop_val_inv hcop)] at h1
      have h2 := ih m₂ hm₂_lt (v * ((((p ^ k : ℕ) : ZMod m₂)⁻¹).val : ℤ))
      rw [gcd_int_cop (cop_val_inv hcop.symm)] at h2
      have hg : Nat.gcd v.natAbs (p ^ k * m₂) = Nat.gcd v.natAbs (p ^ k) * Nat.gcd v.natAbs m₂ := by
        simpa [Nat.gcd_comm] using hcop.gcd_mul v.natAbs
      rw [hg, Nat.cast_mul]; exact mul_le_mul h1 h2 (norm_nonneg _) (Nat.cast_nonneg _)

theorem norm_kloostermanSum_zero_right (m : ℕ) [NeZero m] (u : ℤ) :
    ‖kloostermanSum u 0 m‖ ≤ (Nat.gcd u.natAbs m : ℝ) := by
  rw [kloostermanSum_comm]; exact norm_kloostermanSum_zero_left m u

/-! ### Section 4: Prime Modulus 4th Moment Bound -/

private def negUnit {m : ℕ} (x : (ZMod m)ˣ) : (ZMod m)ˣ := Units.mk (-x.1) (-(x⁻¹).1) (by simp) (by simp)

@[simp] private lemma val_negUnit {m : ℕ} (x : (ZMod m)ˣ) : (negUnit x : ZMod m) = -x.1 := rfl

theorem norm_kloostermanSum_prime (p : ℕ) [NeZero p] (hp : p.Prime) (u v : ℤ)
    (hu : ¬ (p : ℤ) ∣ u) (_hv : ¬ (p : ℤ) ∣ v) :
    ‖kloostermanSum u v p‖ ≤ 2 * (p : ℝ) ^ ((3 : ℝ) / 4) := by
  have : Fact p.Prime := ⟨hp⟩
  set a : ZMod p := (u : ZMod p); set b : ZMod p := (v : ZMod p)
  have ha : a ≠ 0 := fun h => hu ((ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp h)
  let orb : (ZMod p)ˣ → ZMod p × ZMod p := fun t => (a * t.1, b * (t⁻¹).1)
  have hcu : Fintype.card (ZMod p)ˣ = p - 1 := by rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hlo : ((p - 1 : ℕ) : ℝ) * ‖kZ a b‖ ^ 4 ≤ ∑ uv : ZMod p × ZMod p, ‖kZ uv.1 uv.2‖ ^ 4 :=
    calc _ = ∑ _t : (ZMod p)ˣ, ‖kZ a b‖ ^ 4 := by rw [sum_const, card_univ, hcu, nsmul_eq_mul]
      _ = ∑ t : (ZMod p)ˣ, ‖kZ (orb t).1 (orb t).2‖ ^ 4 := sum_congr rfl fun t _ => by simp only [orb, kZ_mul_unit]
      _ = ∑ uv ∈ univ.image orb, ‖kZ uv.1 uv.2‖ ^ 4 :=
          (sum_image (f := fun uv : ZMod p × ZMod p => ‖kZ uv.1 uv.2‖ ^ 4)
            fun _ _ _ _ h => Units.ext (mul_left_cancel₀ ha (congrArg Prod.fst h))).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
  let Q4 := (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ
  let A : Q4 → ZMod p := fun q => q.1.1 + q.2.1.1 - q.2.2.1.1 - q.2.2.2.1
  let B : Q4 → ZMod p := fun q => (q.1⁻¹).1 + (q.2.1⁻¹).1 - (q.2.2.1⁻¹).1 - (q.2.2.2⁻¹).1
  let S4 := univ.filter fun q : Q4 => A q = 0 ∧ B q = 0
  have hmom : ∑ uv : ZMod p × ZMod p, ‖kZ uv.1 uv.2‖ ^ 4 = (p : ℝ) ^ 2 * (S4.card : ℝ) := by
    apply Complex.ofReal_injective; push_cast
    have hn4 : ∀ z : ℂ, (‖z‖ : ℂ) ^ 4 = z * z * star z * star z := fun z => by
      have hs : (‖z‖ : ℂ) ^ 2 = z * star z := by rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      calc (‖z‖ : ℂ) ^ 4 = ((‖z‖ : ℂ) ^ 2) ^ 2 := by ring
        _ = (z * star z) ^ 2 := by rw [hs]
        _ = _ := by ring
    simp_rw [hn4]
    have hexp : ∀ uv : ZMod p × ZMod p, kZ uv.1 uv.2 * kZ uv.1 uv.2 * star (kZ uv.1 uv.2) * star (kZ uv.1 uv.2) =
        ∑ q : Q4, ZMod.stdAddChar (uv.1 * A q) * ZMod.stdAddChar (uv.2 * B q) := by
      rintro ⟨u', v'⟩; dsimp only [Q4]; rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      calc _ = ∑ x₁ : (ZMod p)ˣ, ∑ x₂ : (ZMod p)ˣ, ∑ x₃ : (ZMod p)ˣ, ∑ x₄ : (ZMod p)ˣ,
            ZMod.stdAddChar (u' * x₁.1 + v' * (x₁⁻¹).1) * ZMod.stdAddChar (u' * x₂.1 + v' * (x₂⁻¹).1) *
            ZMod.stdAddChar (-(u' * x₃.1 + v' * (x₃⁻¹).1)) * ZMod.stdAddChar (-(u' * x₄.1 + v' * (x₄⁻¹).1)) := by
            simp only [kZ, star_sum, star_eZ, ← mul_sum, ← sum_mul]
        _ = _ := sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
            rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
            congr 1; dsimp only [A, B]; ring
    simp_rw [hexp]; rw [sum_comm]
    have hin : ∀ q : Q4, ∑ uv : ZMod p × ZMod p, ZMod.stdAddChar (uv.1 * A q) * ZMod.stdAddChar (uv.2 * B q) =
        if A q = 0 ∧ B q = 0 then (p : ℂ) ^ 2 else 0 := fun q => by
      rw [Fintype.sum_prod_type]; dsimp only; rw [← sum_mul_sum]
      have s1 := AddChar.sum_mulShift (A q) (ZMod.isPrimitive_stdAddChar p)
      have s2 := AddChar.sum_mulShift (B q) (ZMod.isPrimitive_stdAddChar p)
      simp only [ZMod.card] at s1 s2; rw [s1, s2]
      by_cases h1 : A q = 0
      · by_cases h2 : B q = 0
        · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, sq]
        · rw [if_pos h1, if_neg h2, if_neg fun h => h2 h.2, Nat.cast_zero, mul_zero]
      · rw [if_neg h1, Nat.cast_zero, zero_mul, if_neg fun h => h1 h.1]
    simp_rw [hin, ← sum_filter]; rw [sum_const, nsmul_eq_mul, mul_comm]
  let f1 : (ZMod p)ˣ × (ZMod p)ˣ → Q4 := fun z => (z.1, negUnit z.1, z.2, negUnit z.2)
  let f2 : (ZMod p)ˣ × (ZMod p)ˣ → Q4 := fun z => (z.1, z.2, z.1, z.2)
  let f3 : (ZMod p)ˣ × (ZMod p)ˣ → Q4 := fun z => (z.1, z.2, z.2, z.1)
  have hsub : S4 ⊆ (univ.image f1 ∪ univ.image f2) ∪ univ.image f3 := by
    rintro ⟨x₁, x₂, x₃, x₄⟩ hq; obtain ⟨hA, hB⟩ := (mem_filter.mp hq).2
    have hadd : x₁.1 + x₂.1 = x₃.1 + x₄.1 := by dsimp only [A] at hA; linear_combination hA
    have hinv : (x₁⁻¹).1 + (x₂⁻¹).1 = (x₃⁻¹).1 + (x₄⁻¹).1 := by dsimp only [B] at hB; linear_combination hB
    simp only [mem_union, mem_image, mem_univ, true_and]
    by_cases hs : x₁.1 + x₂.1 = 0
    · left; left
      have hx₂ : x₂ = negUnit x₁ := Units.ext (by dsimp; linear_combination hs)
      have hx₄ : x₄ = negUnit x₃ := Units.ext (by dsimp; linear_combination hs - hadd)
      exact ⟨(x₁, x₃), by simp [f1, hx₂, hx₄]⟩
    · have hprod : x₁.1 * x₂.1 = x₃.1 * x₄.1 := by
        have hm : (x₁.1 + x₂.1) * (x₃.1 * x₄.1) = (x₃.1 + x₄.1) * (x₁.1 * x₂.1) := by
          linear_combination (x₁.1 * x₂.1 * x₃.1 * x₄.1) * hinv
            - x₂.1 * x₃.1 * x₄.1 * x₁.mul_inv - x₁.1 * x₃.1 * x₄.1 * x₂.mul_inv
            + x₁.1 * x₂.1 * x₄.1 * x₃.mul_inv + x₁.1 * x₂.1 * x₃.1 * x₄.mul_inv
        rw [← hadd] at hm; exact (mul_left_cancel₀ hs hm).symm
      rcases mul_eq_zero.mp (show (x₃.1 - x₁.1) * (x₃.1 - x₂.1) = 0 by linear_combination -x₃.1 * hadd + hprod) with h31 | h32
      · left; right; have hx₃ : x₃ = x₁ := Units.ext (sub_eq_zero.mp h31)
        exact ⟨(x₁, x₂), by simp [f2, hx₃, Units.ext (show x₄.1 = x₂.1 by rw [hx₃] at hadd; linear_combination -hadd)]⟩
      · right; have hx₃ : x₃ = x₂ := Units.ext (sub_eq_zero.mp h32)
        exact ⟨(x₁, x₂), by simp [f3, hx₃, Units.ext (show x₄.1 = x₁.1 by rw [hx₃] at hadd; linear_combination -hadd)]⟩
  have hS4 : S4.card ≤ 3 * (p - 1) ^ 2 := by
    have hp2 : (univ : Finset ((ZMod p)ˣ × (ZMod p)ˣ)).card = (p - 1) ^ 2 := by rw [card_univ, Fintype.card_prod, hcu, sq]
    have c1 := card_image_le (s := univ) (f := f1); have c2 := card_image_le (s := univ) (f := f2)
    have c3 := card_image_le (s := univ) (f := f3); rw [hp2] at c1 c2 c3
    have := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)); omega
  have hp1 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hp.one_lt)
  refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_
  have h1 : ((p - 1 : ℕ) : ℝ) * ‖kloostermanSum u v p‖ ^ 4 ≤ (p : ℝ) ^ 2 * (3 * ((p - 1 : ℕ) : ℝ) ^ 2) :=
    (hlo.trans_eq hmom).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hS4) (sq_nonneg _))
  have h2 : ‖kloostermanSum u v p‖ ^ 4 ≤ 3 * (p : ℝ) ^ 2 * ((p - 1 : ℕ) : ℝ) := by nlinarith
  have h3 : ((p - 1 : ℕ) : ℝ) ≤ p := Nat.cast_le.mpr (Nat.sub_le p 1)
  have h4 : (2 * (p : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 = 16 * (p : ℝ) ^ 3 := by
    rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ ((3 : ℝ) / 4)) 4, ← Real.rpow_mul (Nat.cast_nonneg p)]; norm_num
  nlinarith [sq_nonneg (p : ℝ), Nat.cast_nonneg (α := ℝ) p]

/-! ### Section 5: Odd Prime Powers & Master Kloosterman Bound -/

private lemma sum_comp_surj {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H] [DecidableEq H]
    (φ : G →* H) (hφ : Function.Surjective φ) {α : Type*} [AddCommMonoid α] (f : H → α) :
    ∑ g : G, f (φ g) = Fintype.card (MonoidHom.ker φ) • ∑ h : H, f h := by
  have hfib : ∀ h : H, (univ.filter (fun g : G => φ g = h)).card = Fintype.card (MonoidHom.ker φ) := fun h => by
    obtain ⟨g₀, rfl⟩ := hφ h; rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun ⟨g, hg⟩ => ⟨g₀⁻¹ * g, by simp [(mem_filter.mp hg).2]⟩
        invFun := fun ⟨k, hk⟩ => ⟨g₀ * k, by simp [MonoidHom.mem_ker.mp hk]⟩
        left_inv := fun ⟨_, _⟩ => by ext; simp
        right_inv := fun ⟨_, _⟩ => by ext; simp }
  rw [← sum_fiberwise_of_maps_to (g := φ) (t := univ) (fun _ _ => mem_univ _), smul_sum]
  exact sum_congr rfl fun h _ => (sum_congr rfl fun _ hg => by rw [(mem_filter.mp hg).2]).trans (by rw [sum_const, hfib h])

private lemma card_ker_pp {p r s : ℕ} [NeZero p] (hp : p.Prime) (hr : 1 ≤ r) (hrs : r ≤ s) :
    Fintype.card (MonoidHom.ker (ZMod.unitsMap (pow_dvd_pow p hrs))) = p ^ (s - r) := by
  have hm : Fintype.card (ZMod (p ^ s))ˣ =
      Fintype.card (MonoidHom.ker (ZMod.unitsMap (pow_dvd_pow p hrs))) * Fintype.card (ZMod (p ^ r))ˣ := by
    simpa [smul_eq_mul] using sum_comp_surj (ZMod.unitsMap (pow_dvd_pow p hrs)) (ZMod.unitsMap_surjective _) (fun _ => (1 : ℕ))
  rw [ZMod.card_units_eq_totient, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow hp (by omega), Nat.totient_prime_pow hp (by omega)] at hm
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (pow_pos hp.pos _) (Nat.sub_pos_of_lt hp.one_lt))
    (hm.symm.trans (by rw [← mul_assoc, ← pow_add]; congr 2; omega))

private lemma kS_pp_mul (p k : ℕ) [NeZero p] (hp : p.Prime) (hk : 2 ≤ k) (u v : ℤ) :
    kloostermanSum (p * u) (p * v) (p ^ k) = (p : ℂ) * kloostermanSum u v (p ^ (k - 1)) := by
  let φ := ZMod.unitsMap (pow_dvd_pow p (Nat.sub_le k 1))
  have hker : Fintype.card (MonoidHom.ker φ) = p := by
    simpa [Nat.sub_sub_self (by omega : 1 ≤ k)] using card_ker_pp hp (r := k - 1) (s := k) (by omega) (by omega)
  have ht : ∀ x : (ZMod (p ^ k))ˣ,
      ZMod.stdAddChar (((p * u : ℤ) : ZMod (p ^ k)) * x.1 + ((p * v : ℤ) : ZMod (p ^ k)) * (x⁻¹).1) =
      ZMod.stdAddChar ((u : ZMod (p ^ (k - 1))) * (φ x).1 + (v : ZMod (p ^ (k - 1))) * ((φ x)⁻¹).1) := fun x => by
    rw [show ((p * u : ℤ) : ZMod (p ^ k)) * x.1 + ((p * v : ℤ) : ZMod (p ^ k)) * (x⁻¹).1 =
      ((p ^ 1 : ℕ) : ZMod (p ^ k)) * ((u : ZMod (p ^ k)) * x.1 + (v : ZMod (p ^ k)) * (x⁻¹).1) by push_cast; ring,
      eZ_pow_mul (by omega : 1 + (k - 1) = k)]
    have hh := map_add (ZMod.castHom (pow_dvd_pow p (Nat.sub_le k 1)) (ZMod (p ^ (k - 1))))
      ((u : ZMod (p ^ k)) * x.1) ((v : ZMod (p ^ k)) * (x⁻¹).1)
    simp only [ZMod.castHom_apply, map_mul, map_intCast] at hh
    rw [hh, show (ZMod.cast (x⁻¹).1 : ZMod (p ^ (k - 1))) = ((φ x)⁻¹).1 by rw [← map_inv φ x]; rfl]; rfl
  change kZ _ _ = (p : ℂ) * kZ _ _; unfold kZ; simp_rw [ht]
  rw [sum_comp_surj φ (ZMod.unitsMap_surjective _)
    (f := fun y : (ZMod (p ^ (k - 1)))ˣ => ZMod.stdAddChar ((u : ZMod (p ^ (k - 1))) * y.1 + (v : ZMod (p ^ (k - 1))) * (y⁻¹).1)),
    hker, nsmul_eq_mul]

private lemma card_sq_le_two (p r : ℕ) [NeZero p] (hp : p.Prime) (hpo : Odd p) (hr : 1 ≤ r)
    (w : ZMod (p ^ r)) : (univ.filter (fun y : (ZMod (p ^ r))ˣ => y.1 * y.1 = w)).card ≤ 2 := by
  set S := univ.filter (fun y : (ZMod (p ^ r))ˣ => y.1 * y.1 = w)
  by_cases hne : S.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    refine (card_le_card (show S ⊆ {y₀, negUnit y₀} from fun y hy => ?_)).trans card_le_two
    have hm0 : (y.1 - y₀.1) * (y.1 + y₀.1) = 0 := by linear_combination (mem_filter.mp hy).2 - (mem_filter.mp hy₀).2
    have hnb : ¬ (p ∣ (y.1 - y₀.1).val ∧ p ∣ (y.1 + y₀.1).val) := by
      rintro ⟨h1, h2⟩; let hh := ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p)
      have h2y : (2 : ZMod p) * (ZMod.cast y.1 : ZMod p) = 0 := by
        have hm := map_mul hh (2 : ZMod (p ^ r)) y.1
        have hc : ∀ z : ZMod (p ^ r), hh z = (z.val : ZMod p) := fun z => by
          conv_lhs => rw [← ZMod.natCast_zmod_val z]; exact map_natCast hh _
        rw [show (2 : ZMod (p ^ r)) * y.1 = (y.1 - y₀.1) + (y.1 + y₀.1) by ring, map_add, hc, hc,
          ← Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_add h1 h2), map_ofNat] at hm
        exact hm.symm
      have : Fact p.Prime := ⟨hp⟩
      have h2ne : (2 : ZMod p) ≠ 0 := fun h20 => Nat.not_odd_iff_even.mpr even_two
        ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)) ▸ hpo)
      have hpd : p ∣ y.1.val := by
        rw [← ZMod.natCast_eq_zero_iff]
        have : (ZMod.cast y.1 : ZMod p) = (y.1.val : ZMod p) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val y.1]; exact ZMod.cast_natCast (dvd_pow_self p (by omega : r ≠ 0)) y.1.val
        exact this.symm.trans ((mul_eq_zero.mp h2y).resolve_left h2ne)
      exact ((ZMod.isUnit_natCast_iff_not_dvd_pow (d := r) hp (by omega)).mp (by rw [ZMod.natCast_zmod_val]; exact y.isUnit)) hpd
    simp only [mem_insert, mem_singleton]
    by_cases h1 : p ∣ (y.1 - y₀.1).val
    · have hu : IsUnit (y.1 + y₀.1) := by
        rw [← ZMod.natCast_zmod_val (y.1 + y₀.1)]; exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)).mpr fun h2 => hnb ⟨h1, h2⟩
      exact Or.inl (Units.ext (sub_eq_zero.mp (hu.mul_left_eq_zero.mp hm0)))
    · have hu : IsUnit (y.1 - y₀.1) := by
        rw [← ZMod.natCast_zmod_val (y.1 - y₀.1)]; exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)).mpr h1
      exact Or.inr (Units.ext (by dsimp; linear_combination hu.mul_right_eq_zero.mp hm0))
  · rw [not_nonempty_iff_eq_empty.mp hne]; simp

theorem norm_kloostermanSum_prime_pow_coprime (p k : ℕ) [NeZero p] (hp : p.Prime)
    (hp_odd : Odd p) (hk : 2 ≤ k) (u v : ℤ) (huv : Coprime (Nat.gcd u.natAbs v.natAbs) p) :
    ‖kloostermanSum u v (p ^ k)‖ ≤ 2 * ((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
  suffices hm : ∀ u' v' : ℤ, ¬ p ∣ u'.natAbs → ‖kloostermanSum u' v' (p ^ k)‖ ≤ 2 * ((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 4) by
    by_cases hu : p ∣ u.natAbs
    · rw [kloostermanSum_comm]; exact hm v u fun hv => hp.not_dvd_one (huv.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_gcd hu hv) dvd_rfl)
    · exact hm u v hu
  intro u v hu
  set r := k / 2; set s := k - r
  have hr : 1 ≤ r := by omega
  have hrs : r ≤ s := by omega
  have hsr : s + r = k := by omega
  set U : ZMod (p ^ k) := (u : ZMod (p ^ k)); set V : ZMod (p ^ k) := (v : ZMod (p ^ k))
  set Ur : ZMod (p ^ r) := (u : ZMod (p ^ r)); set Vr : ZMod (p ^ r) := (v : ZMod (p ^ r))
  have hsq : ((p ^ s : ℕ) : ZMod (p ^ k)) * ((p ^ s : ℕ) : ZMod (p ^ k)) = 0 := by
    rw [← Nat.cast_mul, ← pow_add, ZMod.natCast_eq_zero_iff]; exact pow_dvd_pow p (by omega)
  let L : (ZMod (p ^ s))ˣ → (ZMod (p ^ k))ˣ := fun y =>
    ZMod.unitOfCoprime y.1.val ((Nat.coprime_pow_right_iff (by omega : 0 < k) _ _).mpr
      ((Nat.coprime_pow_right_iff (by omega : 0 < s) _ _).mp (ZMod.val_coe_unit_coprime y)))
  let P : ZMod (p ^ r) → (ZMod (p ^ k))ˣ := fun z =>
    Units.mk (1 + ((p ^ s : ℕ) : ZMod (p ^ k)) * (z.val : ZMod (p ^ k)))
      (1 - ((p ^ s : ℕ) : ZMod (p ^ k)) * (z.val : ZMod (p ^ k)))
      (by linear_combination -((z.val : ZMod (p ^ k)) ^ 2) * hsq)
      (by linear_combination -((z.val : ZMod (p ^ k)) ^ 2) * hsq)
  let Φ : (ZMod (p ^ s))ˣ × ZMod (p ^ r) → (ZMod (p ^ k))ˣ := fun q => L q.1 * P q.2
  let πs := ZMod.unitsMap (pow_dvd_pow p (by omega : s ≤ k))
  let πrs := ZMod.unitsMap (pow_dvd_pow p hrs)
  have hπL : ∀ y, πs (L y) = y := fun y => Units.ext (by
    change (ZMod.cast ((y.1.val : ℕ) : ZMod (p ^ k)) : ZMod (p ^ s)) = y.1
    rw [ZMod.cast_natCast (pow_dvd_pow p (by omega : s ≤ k)), ZMod.natCast_zmod_val])
  have hπP : ∀ z, πs (P z) = 1 := fun z => Units.ext (by
    change (ZMod.cast (1 + ((p ^ s : ℕ) : ZMod (p ^ k)) * (z.val : ZMod (p ^ k))) : ZMod (p ^ s)) = 1
    have h := map_add (ZMod.castHom (pow_dvd_pow p (by omega : s ≤ k)) (ZMod (p ^ s)))
      1 (((p ^ s : ℕ) : ZMod (p ^ k)) * (z.val : ZMod (p ^ k)))
    simp only [ZMod.castHom_apply, map_one, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero] at h; exact h)
  have hΦ : Function.Bijective Φ := by
    refine (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨?_, ?_⟩
    · rintro ⟨y₁, z₁⟩ ⟨y₂, z₂⟩ heq
      have hy : y₁ = y₂ := by simpa [Φ, map_mul, hπL, hπP] using congrArg πs heq
      subst hy
      have hv : ((p ^ s * z₁.val : ℕ) : ZMod (p ^ k)) = ((p ^ s * z₂.val : ℕ) : ZMod (p ^ k)) := by
        simpa [Nat.cast_mul] using add_left_cancel (congrArg Units.val (mul_left_cancel heq))
      have h1 : p ^ s * z₁.val < p ^ k := by rw [← hsr, pow_add]; exact Nat.mul_lt_mul_of_pos_left z₁.val_lt (pow_pos hp.pos s)
      have h2 : p ^ s * z₂.val < p ^ k := by rw [← hsr, pow_add]; exact Nat.mul_lt_mul_of_pos_left z₂.val_lt (pow_pos hp.pos s)
      have hz : p ^ s * z₁.val = p ^ s * z₂.val := by
        have := congrArg ZMod.val hv; rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at this
      exact Prod.ext rfl (by rw [← ZMod.natCast_zmod_val z₁, ← ZMod.natCast_zmod_val z₂,
        Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos s) hz])
    · rw [Fintype.card_prod, ZMod.card_units_eq_totient, ZMod.card_units_eq_totient, ZMod.card,
        Nat.totient_prime_pow hp (by omega), Nat.totient_prime_pow hp (by omega)]
      calc p ^ (s - 1) * (p - 1) * p ^ r = p ^ (s - 1 + r) * (p - 1) := by rw [pow_add]; ring
        _ = p ^ (k - 1) * (p - 1) := by congr 2; omega
  have hsum : kloostermanSum u v (p ^ k) = ∑ y : (ZMod (p ^ s))ˣ, ZMod.stdAddChar (U * (L y).1 + V * ((L y)⁻¹).1) *
      if Ur * (πrs y).1 * (πrs y).1 = Vr then ((p ^ r : ℕ) : ℂ) else 0 := by
    change kZ U V = _; unfold kZ; rw [← Fintype.sum_bijective Φ hΦ _ _ (fun _ => rfl), Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ => ?_
    have hπrk : (ZMod.unitsMap (pow_dvd_pow p (by omega : r ≤ k))) (L y) = πrs y := by
      have := congrFun (congrArg DFunLike.coe
        (ZMod.unitsMap_comp (pow_dvd_pow p hrs) (pow_dvd_pow p (by omega : s ≤ k)))) (L y)
      simpa [πs, πrs, hπL] using this.symm
    have hin : ∀ z : ZMod (p ^ r), ZMod.stdAddChar (U * (Φ (y, z)).1 + V * ((Φ (y, z))⁻¹).1) =
        ZMod.stdAddChar (U * (L y).1 + V * ((L y)⁻¹).1) * ZMod.stdAddChar (z * (Ur * (πrs y).1 - Vr * ((πrs y)⁻¹).1)) := fun z => by
      rw [show U * (Φ (y, z)).1 + V * ((Φ (y, z))⁻¹).1 = (U * (L y).1 + V * ((L y)⁻¹).1) +
        ((p ^ s : ℕ) : ZMod (p ^ k)) * ((z.val : ZMod (p ^ k)) * (U * (L y).1 - V * ((L y)⁻¹).1)) by
          simp only [Φ, Units.val_mul, mul_inv_rev, P, Units.inv_mk]; ring,
        AddChar.map_add_eq_mul, eZ_pow_mul hsr]; congr 2
      let φ := ZMod.castHom (pow_dvd_pow p (by omega : r ≤ k)) (ZMod (p ^ r)); change φ _ = _
      rw [map_mul, map_sub, map_mul, map_mul, map_intCast, map_intCast, map_natCast, ZMod.natCast_zmod_val,
        show φ (L y).1 = (πrs y).1 from congrArg Units.val hπrk,
        show φ ((L y)⁻¹).1 = ((πrs y)⁻¹).1 by rw [← hπrk, ← map_inv]; rfl]
    simp_rw [hin, ← mul_sum]; congr 1
    have hsz := AddChar.sum_mulShift (Ur * (πrs y).1 - Vr * ((πrs y)⁻¹).1) (ZMod.isPrimitive_stdAddChar (p ^ r))
    simp only [ZMod.card, Nat.cast_ite, Nat.cast_zero] at hsz; rw [hsz]
    exact if_congr ⟨fun h => by linear_combination (congrArg (· * (πrs y).1) h) + Vr * (πrs y).inv_mul,
      fun h => by linear_combination (congrArg (· * ((πrs y)⁻¹).1) h) - Ur * (πrs y).1 * (πrs y).mul_inv⟩ rfl rfl
  have hu_u : IsUnit Ur := by
    rw [show Ur = ((u.sign * (u.natAbs : ℤ) : ℤ) : ZMod (p ^ r)) by rw [Int.sign_mul_natAbs], Int.cast_mul, Int.cast_natCast]
    refine IsUnit.mul ?_ ((ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)).mpr hu)
    rcases Int.sign_trichotomy u with hs | hs | hs
    · simp [hs]
    · exact absurd (Int.sign_eq_zero_iff_zero.mp hs ▸ dvd_zero p) hu
    · simp [hs]
  obtain ⟨u_u, hu_eq⟩ := hu_u
  let T := univ.filter fun yr : (ZMod (p ^ r))ˣ => yr.1 * yr.1 = (u_u⁻¹).1 * Vr
  let Y := univ.filter fun y : (ZMod (p ^ s))ˣ => πrs y ∈ T
  have hY : Y.card ≤ 2 * p ^ (s - r) := by
    have hc : Y.card = p ^ (s - r) * T.card := by
      have h := sum_comp_surj πrs (ZMod.unitsMap_surjective _) (fun yr => if yr ∈ T then (1 : ℕ) else 0)
      rw [card_ker_pp hp hr hrs, smul_eq_mul] at h; simpa [Y, sum_boole] using h
    calc Y.card = p ^ (s - r) * T.card := hc
      _ ≤ p ^ (s - r) * 2 := Nat.mul_le_mul_left _ (card_sq_le_two p r hp hp_odd hr _)
      _ = 2 * p ^ (s - r) := mul_comm _ _
  have hnorm : ‖kloostermanSum u v (p ^ k)‖ ≤ (2 * (p ^ s : ℕ) : ℝ) := by
    rw [hsum]
    calc _ ≤ ∑ y : (ZMod (p ^ s))ˣ, ‖ZMod.stdAddChar (U * (L y).1 + V * ((L y)⁻¹).1) *
            if Ur * (πrs y).1 * (πrs y).1 = Vr then ((p ^ r : ℕ) : ℂ) else 0‖ := norm_sum_le _ _
      _ = ∑ y ∈ Y, ((p ^ r : ℕ) : ℝ) := by
          rw [sum_filter]; refine sum_congr rfl fun y _ => ?_
          rw [norm_mul, norm_eZ, one_mul]
          have hm : πrs y ∈ T ↔ Ur * (πrs y).1 * (πrs y).1 = Vr := by
            simp only [T, mem_filter, mem_univ, true_and, ← hu_eq]
            exact ⟨fun h => by linear_combination (congrArg (u_u.1 * ·) h) + Vr * u_u.mul_inv,
              fun h => by linear_combination (congrArg ((u_u⁻¹).1 * ·) h) - (πrs y).1 * (πrs y).1 * u_u.inv_mul⟩
          rw [if_congr hm rfl rfl]; split_ifs <;> simp
      _ = (Y.card : ℝ) * ((p ^ r : ℕ) : ℝ) := by simp
      _ ≤ (2 * (p ^ (s - r) : ℕ) : ℝ) * ((p ^ r : ℕ) : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hY) (Nat.cast_nonneg _)
      _ = (2 * (p ^ s : ℕ) : ℝ) := by
          have : p ^ (s - r) * p ^ r = p ^ s := by rw [← pow_add, Nat.sub_add_cancel hrs]
          push_cast [← this]; ring
  have hps : ((p ^ s : ℕ) : ℝ) ≤ ((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_
    rw [← Real.rpow_natCast (((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) 4, ← Real.rpow_mul (Nat.cast_nonneg _),
      show ((3 : ℝ) / 4) * (4 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast, ← Nat.cast_pow, ← Nat.cast_pow, ← pow_mul, ← pow_mul]
    exact Nat.cast_le.mpr (Nat.pow_le_pow_right hp.pos (by omega))
  linarith

private lemma norm_kS_pp (p k : ℕ) [NeZero p] (hp : p.Prime) (hpo : Odd p) (hk : 1 ≤ k) (u v : ℤ) :
    ‖kloostermanSum u v (p ^ k)‖ ≤
      (tau (p ^ k) : ℝ) * ((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * (Nat.gcd (Nat.gcd u.natAbs v.natAbs) (p ^ k) : ℝ) := by
  induction k generalizing u v with
  | zero => omega
  | succ k' ih =>
    rw [show tau (p ^ (k' + 1)) = k' + 2 by simp [tau, Nat.divisors_prime_pow hp]]
    rcases eq_or_ne k' 0 with rfl | hk'0
    · simp only [pow_one, zero_add]
      have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ ((3 : ℝ) / 4) := Real.one_le_rpow (Nat.one_le_cast.mpr hp.pos) (by norm_num)
      have hg1 : (1 : ℝ) ≤ (Nat.gcd (Nat.gcd u.natAbs v.natAbs) p : ℝ) := Nat.one_le_cast.mpr (Nat.gcd_pos_of_pos_right _ hp.pos)
      by_cases hu : (p : ℤ) ∣ u
      · rw [show kloostermanSum u v p = kloostermanSum 0 v p by
          change kZ _ _ = kZ _ _; simp [(ZMod.intCast_zmod_eq_zero_iff_dvd u p).mpr hu]]
        have hg : Nat.gcd v.natAbs p = Nat.gcd (Nat.gcd u.natAbs v.natAbs) p := by
          by_cases hv : p ∣ v.natAbs
          · rw [Nat.gcd_eq_right hv, Nat.gcd_eq_right (Nat.dvd_gcd (Int.natCast_dvd.mp hu) hv)]
          · rw [(hp.coprime_iff_not_dvd.mpr hv).symm.gcd_eq_one,
              (hp.coprime_iff_not_dvd.mpr fun h => hv (dvd_trans h (Nat.gcd_dvd_right _ _))).symm.gcd_eq_one]
        have := norm_kloostermanSum_zero_left p v; rw [hg] at this; nlinarith
      · by_cases hv : (p : ℤ) ∣ v
        · rw [show kloostermanSum u v p = kloostermanSum u 0 p by
            change kZ _ _ = kZ _ _; simp [(ZMod.intCast_zmod_eq_zero_iff_dvd v p).mpr hv]]
          have := norm_kloostermanSum_zero_right p u
          rw [(hp.coprime_iff_not_dvd.mpr fun h => hu (Int.natCast_dvd.mpr h)).symm.gcd_eq_one, Nat.cast_one] at this; nlinarith
        · have := norm_kloostermanSum_prime p hp u v hu hv; nlinarith
    · have hk2 : 2 ≤ k' + 1 := by omega
      by_cases hb : p ∣ u.natAbs ∧ p ∣ v.natAbs
      · obtain ⟨u', rfl⟩ := Int.natCast_dvd.mpr hb.1; obtain ⟨v', rfl⟩ := Int.natCast_dvd.mpr hb.2
        have hd : kloostermanSum (p * u') (p * v') (p ^ (k' + 1)) = (p : ℂ) * kloostermanSum u' v' (p ^ k') := by
          simpa using kS_pp_mul p (k' + 1) hp hk2 u' v'
        have hih := ih (by omega) u' v'
        rw [show tau (p ^ k') = k' + 1 by simp [tau, Nat.divisors_prime_pow hp]] at hih
        have hg : Nat.gcd (Nat.gcd ((p : ℤ) * u').natAbs ((p : ℤ) * v').natAbs) (p ^ (k' + 1)) =
            p * Nat.gcd (Nat.gcd u'.natAbs v'.natAbs) (p ^ k') := by
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, pow_succ', Nat.gcd_mul_left, Nat.gcd_mul_left]
        have hr : ((p ^ k' : ℕ) : ℝ) ^ ((3 : ℝ) / 4) ≤ ((p ^ (k' + 1) : ℕ) : ℝ) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.pow_le_pow_right hp.pos (Nat.le_succ k'))) (by norm_num)
        rw [hd, norm_mul, Complex.norm_natCast, hg, Nat.cast_mul]
        calc _ ≤ ((k' + 1 : ℕ) : ℝ) * ((p ^ k' : ℕ) : ℝ) ^ ((3 : ℝ) / 4) *
              ((p : ℝ) * (Nat.gcd (Nat.gcd u'.natAbs v'.natAbs) (p ^ k') : ℝ)) := by nlinarith [Nat.cast_nonneg (α := ℝ) p]
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (by exact_mod_cast Nat.le_succ _) hr (by positivity) (by positivity)) (by positivity)
      · have huv : Coprime (Nat.gcd u.natAbs v.natAbs) p :=
          (hp.coprime_iff_not_dvd.mpr fun h => hb ⟨dvd_trans h (Nat.gcd_dvd_left _ _), dvd_trans h (Nat.gcd_dvd_right _ _)⟩).symm
        have hbd := norm_kloostermanSum_prime_pow_coprime p (k' + 1) hp hpo hk2 u v huv
        have h2 : (2 : ℝ) ≤ ((k' + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k' + 2)
        have hg1 : (1 : ℝ) ≤ (Nat.gcd (Nat.gcd u.natAbs v.natAbs) (p ^ (k' + 1)) : ℝ) :=
          Nat.one_le_cast.mpr (Nat.gcd_pos_of_pos_right _ (pow_pos hp.pos _))
        have hr0 : (0 : ℝ) ≤ ((p ^ (k' + 1) : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by positivity
        have hs1 : 2 * ((p ^ (k' + 1) : ℕ) : ℝ) ^ ((3 : ℝ) / 4) ≤ ((k' + 2 : ℕ) : ℝ) * ((p ^ (k' + 1) : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by nlinarith
        nlinarith

theorem norm_kloostermanSum_le (m : ℕ) [NeZero m] (hm : Odd m) (u v : ℤ) :
    ‖kloostermanSum u v m‖ ≤
      (tau m : ℝ) * (m : ℝ) ^ ((3 : ℝ) / 4) * (Nat.gcd (Nat.gcd u.natAbs v.natAbs) m : ℝ) := by
  revert hm u v ‹NeZero m›
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm0 hm u v; rcases eq_or_ne m 1 with rfl | hm1
    · simp [kloostermanSum_one, tau]
    · obtain ⟨p, k, m₂, hp, hk, rfl, hcop, hm₂_pos, hm₂_lt⟩ := exists_pp_split (NeZero.ne m) hm1
      have : NeZero p := ⟨hp.ne_zero⟩; have : NeZero m₂ := ⟨hm₂_pos.ne'⟩
      have hpo : Odd p := Odd.of_dvd_nat hm (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m₂)
      have hm₂o : Odd m₂ := Odd.of_dvd_nat hm (dvd_mul_left m₂ (p ^ k))
      set k₁ := ((m₂ : ZMod (p ^ k))⁻¹).val; set k₂ := (((p ^ k : ℕ) : ZMod m₂)⁻¹).val
      have hgc : ∀ {c n : ℕ}, Coprime c n → Nat.gcd (Nat.gcd (u * (c : ℤ)).natAbs (v * (c : ℤ)).natAbs) n = Nat.gcd (Nat.gcd u.natAbs v.natAbs) n :=
        fun hcn => by rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_right, hcn.gcd_mul_right_cancel]
      have h1 := norm_kS_pp p k hp hpo hk (u * (k₁ : ℤ)) (v * (k₁ : ℤ)); rw [hgc (cop_val_inv hcop)] at h1
      have h2 := ih m₂ hm₂_lt hm₂o (u * (k₂ : ℤ)) (v * (k₂ : ℤ)); rw [hgc (cop_val_inv hcop.symm)] at h2
      have htau : tau (p ^ k * m₂) = tau (p ^ k) * tau m₂ := by simpa [tau] using hcop.card_divisors_mul
      have hgm : Nat.gcd (Nat.gcd u.natAbs v.natAbs) (p ^ k * m₂) = Nat.gcd (Nat.gcd u.natAbs v.natAbs) (p ^ k) * Nat.gcd (Nat.gcd u.natAbs v.natAbs) m₂ := by
        simpa [Nat.gcd_comm] using hcop.gcd_mul (Nat.gcd u.natAbs v.natAbs)
      rw [kloostermanSum_mul_coprime (p ^ k) m₂ hcop u v, norm_mul, htau, hgm,
        Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      exact (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-! ### Section 6: 2D Finite Fourier Analysis & Rectangle Bounds -/

private noncomputable def fI (L : ℕ) [NeZero L] (I : Finset ℕ) (h : ZMod L) : ℂ := ∑ x ∈ I, ZMod.stdAddChar (h * (x : ZMod L))

private noncomputable def fW (L : ℕ) [NeZero L] (w : ZMod L → ZMod L → ℂ) (h k : ZMod L) : ℂ :=
  ∑ u : ZMod L, ∑ v : ZMod L, w u v * ZMod.stdAddChar (-(h * u + k * v))

private def dZ (L : ℕ) (h : ZMod L) : ℕ := min h.val (L - h.val)

private lemma fourier_rect_eq (L : ℕ) [NeZero L] (w : ZMod L → ZMod L → ℂ) (I J : Finset ℕ) :
    ∑ x ∈ I, ∑ y ∈ J, w (x : ZMod L) (y : ZMod L) =
      ((L : ℂ) ^ 2)⁻¹ * ∑ h : ZMod L, ∑ k : ZMod L, fI L I h * fI L J k * fW L w h k := by
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hin : ∀ x y : ℕ, ∑ hk : ZMod L × ZMod L, ZMod.stdAddChar (hk.1 * (x : ZMod L)) * ZMod.stdAddChar (hk.2 * (y : ZMod L)) * fW L w hk.1 hk.2 =
      (L : ℂ) ^ 2 * w (x : ZMod L) (y : ZMod L) := fun x y => by
    have hfw : ∀ h k : ZMod L, fW L w h k = ∑ uv : ZMod L × ZMod L, w uv.1 uv.2 * ZMod.stdAddChar (-(h * uv.1 + k * uv.2)) :=
      fun _ _ => (Fintype.sum_prod_type' _).symm
    simp_rw [hfw, mul_sum]; rw [sum_comm]
    calc _ = ∑ uv : ZMod L × ZMod L, w uv.1 uv.2 *
            ((∑ h : ZMod L, ZMod.stdAddChar (h * ((x : ZMod L) - uv.1))) * (∑ k : ZMod L, ZMod.stdAddChar (k * ((y : ZMod L) - uv.2)))) :=
          sum_congr rfl fun uv _ => by
            rw [sum_mul_sum, ← Fintype.sum_prod_type', mul_sum]
            refine sum_congr rfl fun hk _ => ?_
            have hc : ZMod.stdAddChar (hk.1 * (x : ZMod L)) * ZMod.stdAddChar (hk.2 * (y : ZMod L)) * ZMod.stdAddChar (-(hk.1 * uv.1 + hk.2 * uv.2)) =
                ZMod.stdAddChar (hk.1 * ((x : ZMod L) - uv.1)) * ZMod.stdAddChar (hk.2 * ((y : ZMod L) - uv.2)) := by
              rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 1; ring
            linear_combination w uv.1 uv.2 * hc
      _ = ∑ uv : ZMod L × ZMod L, w uv.1 uv.2 *
            ((if (x : ZMod L) - uv.1 = 0 then (L : ℂ) else 0) * (if (y : ZMod L) - uv.2 = 0 then (L : ℂ) else 0)) :=
          sum_congr rfl fun uv _ => by
            have s1 := AddChar.sum_mulShift ((x : ZMod L) - uv.1) (ZMod.isPrimitive_stdAddChar L)
            have s2 := AddChar.sum_mulShift ((y : ZMod L) - uv.2) (ZMod.isPrimitive_stdAddChar L)
            simp only [ZMod.card, Nat.cast_ite, Nat.cast_zero] at s1 s2; rw [s1, s2]
      _ = _ := by
          rw [Fintype.sum_prod_type]; simp_rw [sub_eq_zero, eq_comm (a := (x : ZMod L)), eq_comm (a := (y : ZMod L))]; simp [sq, mul_comm]
  have hsw : ∑ h : ZMod L, ∑ k : ZMod L, fI L I h * fI L J k * fW L w h k =
      ∑ x ∈ I, ∑ y ∈ J, (L : ℂ) ^ 2 * w (x : ZMod L) (y : ZMod L) := by
    rw [← Fintype.sum_prod_type']
    calc _ = ∑ hk : ZMod L × ZMod L, ∑ xy ∈ I ×ˢ J, ZMod.stdAddChar (hk.1 * (xy.1 : ZMod L)) * ZMod.stdAddChar (hk.2 * (xy.2 : ZMod L)) * fW L w hk.1 hk.2 :=
          sum_congr rfl fun _ _ => by simp only [fI, sum_product, sum_mul, mul_sum]; exact sum_comm
      _ = ∑ xy ∈ I ×ˢ J, (L : ℂ) ^ 2 * w (xy.1 : ZMod L) (xy.2 : ZMod L) := by rw [sum_comm]; exact sum_congr rfl fun xy _ => hin xy.1 xy.2
      _ = _ := sum_product _ _ _
  rw [hsw]; simp_rw [← mul_sum]; rw [inv_mul_cancel_left₀ (pow_ne_zero 2 hL0)]

private lemma norm_fI_le (L : ℕ) [NeZero L] (a b : ℕ) (h : ZMod L) (hh : h ≠ 0) :
    ‖fI L (Ioc a b) h‖ ≤ (L : ℝ) / (2 * (dZ L h : ℝ)) := by
  have hLp : 0 < L := NeZero.pos L
  have hhp : 0 < h.val := Nat.pos_of_ne_zero fun hv => hh ((ZMod.val_eq_zero h).mp hv)
  have hdp : 0 < dZ L h := lt_min hhp (Nat.sub_pos_of_lt h.val_lt)
  have hdl : 2 * dZ L h ≤ L := by unfold dZ; omega
  by_cases hab : b ≤ a
  · rw [Ioc_eq_empty (not_lt.mpr hab)]; simp only [fI, sum_empty, norm_zero]; positivity
  · set z : ℂ := ZMod.stdAddChar h; set D : ℝ := (dZ L h : ℝ)
    have hz1 : z ≠ 1 := fun h1 => hh (ZMod.injective_stdAddChar (h1.trans ZMod.stdAddChar.map_zero_eq_one.symm))
    have hzn : ‖z‖ = 1 := norm_eZ h
    have hgeom : fI L (Ioc a b) h = z ^ (a + 1) * ((z ^ (b - a) - 1) / (z - 1)) := by
      have hbij : fI L (Ioc a b) h = ∑ i ∈ range (b - a), z ^ (a + 1 + i) :=
        (sum_bij (fun i _ => a + 1 + i) (fun i hi => mem_Ioc.mpr ⟨by omega, by rw [mem_range] at hi; omega⟩)
          (fun _ _ _ _ h => by omega) (fun x hx => by rw [mem_Ioc] at hx; exact ⟨x - (a + 1), mem_range.mpr (by omega), by omega⟩)
          (fun i _ => by rw [mul_comm, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow])).symm
      rw [hbij]; simp_rw [pow_add, ← mul_sum]; congr 1
      rw [eq_div_iff (sub_ne_zero.mpr hz1)]; exact geom_sum_mul z (b - a)
    set θ : ℝ := Real.pi * (h.val : ℝ) / (L : ℝ)
    have hsin : ‖z - 1‖ = 2 * sin θ := by
      have hze : z = Complex.exp (2 * Real.pi * Complex.I * (h.val : ℂ) / (L : ℂ)) := by
        simpa [z, ZMod.stdAddChar_apply] using ZMod.toCircle_apply h
      have hf : z - 1 = Complex.exp ((θ : ℂ) * Complex.I) *
          (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-((θ : ℂ) * Complex.I))) := by
        rw [hze, mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
        congr 2; simp only [θ, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]; ring
      have hd : Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-((θ : ℂ) * Complex.I)) = (2 * sin θ : ℝ) * Complex.I := by
        rw [Complex.exp_mul_I, show -((θ : ℂ) * Complex.I) = (-(θ : ℂ)) * Complex.I by ring,
          Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; push_cast; ring
      have hθ : θ ≤ Real.pi := by rw [div_le_iff₀ (Nat.cast_pos.mpr hLp)]; have : (h.val : ℝ) ≤ L := Nat.cast_le.mpr h.val_lt.le; nlinarith [Real.pi_pos]
      rw [hf, hd, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hθ))]
    have hsd : sin θ = sin (Real.pi * D / L) := by
      simp only [D, dZ]; by_cases hle : h.val ≤ L - h.val
      · rw [min_eq_left hle]
      · rw [min_eq_right (le_of_not_ge hle), show Real.pi * ((L - h.val : ℕ) : ℝ) / L = Real.pi - θ by
          rw [Nat.cast_sub h.val_lt.le]; simp only [θ]; field_simp [Nat.cast_ne_zero.mpr hLp.ne'], Real.sin_pi_sub]
    have hj : 4 * D / L ≤ ‖z - 1‖ := by
      rw [hsin, hsd]
      have hl : Real.pi * D / L ≤ Real.pi / 2 := by
        have : 2 * D ≤ L := by dsimp only [D]; exact_mod_cast hdl
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr hLp) (by norm_num : (0 : ℝ) < 2)]; nlinarith [Real.pi_pos]
      have hm := Real.mul_le_sin (by positivity) hl
      have hs : 2 / Real.pi * (Real.pi * D / L) = 2 * D / L := by field_simp [Real.pi_ne_zero]
      have h2x : 2 * (2 * D / L) = 4 * D / L := by ring
      linarith
    have hnum : ‖z ^ (b - a) - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_pow, hzn, one_pow, norm_one]; norm_num)
    rw [hgeom, norm_mul, norm_pow, hzn, one_pow, one_mul, norm_div]
    calc _ ≤ 2 / (4 * D / L) := div_le_div₀ (by norm_num) hnum (by positivity) hj
      _ = L / (2 * D) := by field_simp [Nat.cast_ne_zero.mpr hLp.ne', Nat.cast_ne_zero.mpr hdp.ne']; ring

private lemma neg_val_ne {L : ℕ} [NeZero L] {h : ZMod L} (hh : h ≠ 0) : (-h).val = L - h.val := by
  have h1 : 0 < h.val := Nat.pos_of_ne_zero fun hv => hh ((ZMod.val_eq_zero h).mp hv)
  have h2 := h.val_lt; rw [ZMod.neg_val' h, Nat.mod_eq_of_lt (by omega)]

private lemma gcd_neg_val (L : ℕ) [NeZero L] (h : ZMod L) : Nat.gcd (-h).val L = Nat.gcd h.val L := by
  by_cases hh : h = 0
  · simp [hh]
  · rw [neg_val_ne hh, Nat.gcd_comm (L - h.val) L, Nat.gcd_self_sub_right h.val_lt.le, Nat.gcd_comm]

private lemma sum_erase_neg {L : ℕ} [NeZero L] (g : ZMod L → ℝ) :
    ∑ x ∈ univ.erase (0 : ZMod L), g (-x) = ∑ x ∈ univ.erase (0 : ZMod L), g x :=
  sum_bij (fun x _ => -x) (fun _ hx => mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp hx).1, mem_univ _⟩)
    (fun _ _ _ _ h => neg_inj.mp h)
    (fun x hx => ⟨-x, mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp hx).1, mem_univ _⟩, neg_neg x⟩) (fun _ _ => rfl)

private lemma one_div_dZ_le {L : ℕ} [NeZero L] {h : ZMod L} (hh : h ≠ 0) :
    (1 : ℝ) / (dZ L h : ℝ) ≤ 1 / (h.val : ℝ) + 1 / ((-h).val : ℝ) := by
  have hnv := neg_val_ne hh; unfold dZ; by_cases hle : h.val ≤ L - h.val
  · rw [min_eq_left hle]; linarith [show (0 : ℝ) ≤ 1 / ((-h).val : ℝ) by positivity]
  · rw [min_eq_right (le_of_not_ge hle), ← hnv]; linarith [show (0 : ℝ) ≤ 1 / (h.val : ℝ) by positivity]

private lemma sum_nz_gcd_le (L : ℕ) [NeZero L] :
    ∑ h ∈ univ.erase (0 : ZMod L), (Nat.gcd h.val L : ℝ) / (2 * (dZ L h : ℝ)) ≤ (tau L : ℝ) * (1 + log L) := by
  let E := univ.erase (0 : ZMod L)
  have hsub : E.image ZMod.val ⊆ Icc 1 L := fun _ ht => by
    obtain ⟨h, hh, rfl⟩ := mem_image.mp ht
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun hv => (mem_erase.mp hh).1 ((ZMod.val_eq_zero h).mp hv), h.val_lt.le⟩
  have hneg : ∑ x ∈ E, (Nat.gcd (-x).val L : ℝ) / (-x).val = ∑ x ∈ E, (Nat.gcd x.val L : ℝ) / x.val :=
    sum_erase_neg (fun x => (Nat.gcd x.val L : ℝ) / x.val)
  calc _ ≤ ∑ h ∈ E, (1 / 2 : ℝ) * ((Nat.gcd h.val L : ℝ) / h.val + (Nat.gcd (-h).val L : ℝ) / (-h).val) := sum_le_sum fun h hh => by
        have hm := mul_le_mul_of_nonneg_left (one_div_dZ_le (mem_erase.mp hh).1) (show (0 : ℝ) ≤ (Nat.gcd h.val L : ℝ) / 2 by positivity)
        rw [gcd_neg_val]; linarith [show (Nat.gcd h.val L : ℝ) / 2 * (1 / (dZ L h : ℝ)) = (Nat.gcd h.val L : ℝ) / (2 * (dZ L h : ℝ)) by ring,
          show (Nat.gcd h.val L : ℝ) / 2 * (1 / (h.val : ℝ) + 1 / ((-h).val : ℝ)) =
            (1 / 2 : ℝ) * ((Nat.gcd h.val L : ℝ) / h.val + (Nat.gcd h.val L : ℝ) / (-h).val) by ring]
    _ = ∑ h ∈ E, (Nat.gcd h.val L : ℝ) / h.val := by rw [← mul_sum, sum_add_distrib, hneg]; ring
    _ = ∑ t ∈ E.image ZMod.val, (Nat.gcd t L : ℝ) / t := (sum_image (f := fun t => (Nat.gcd t L : ℝ) / t) (g := ZMod.val)
        fun a _ b _ hab => by rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, hab]).symm
    _ ≤ ∑ t ∈ Icc 1 L, (Nat.gcd t L : ℝ) / t := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ _ := sum_gcd_div_le L (NeZero.pos L)

private lemma sum_nz_gcd3_le (L : ℕ) [NeZero L] :
    ∑ h ∈ univ.erase (0 : ZMod L), ∑ k ∈ univ.erase (0 : ZMod L),
      (Nat.gcd (Nat.gcd h.val k.val) L : ℝ) / (4 * (dZ L h : ℝ) * (dZ L k : ℝ)) ≤ (1 + log L) ^ 3 := by
  let E := univ.erase (0 : ZMod L)
  let f : ZMod L → ZMod L → ℝ := fun h k => (Nat.gcd (Nat.gcd h.val k.val) L : ℝ) / ((h.val : ℝ) * k.val)
  have hgl : ∀ h k : ZMod L, Nat.gcd (Nat.gcd (-h).val k.val) L = Nat.gcd (Nat.gcd h.val k.val) L := fun h k => by
    rw [Nat.gcd_right_comm, gcd_neg_val, Nat.gcd_right_comm]
  have hgr : ∀ h k : ZMod L, Nat.gcd (Nat.gcd h.val (-k).val) L = Nat.gcd (Nat.gcd h.val k.val) L := fun h k => by
    rw [Nat.gcd_assoc, gcd_neg_val, ← Nat.gcd_assoc]
  have hsub : E.image ZMod.val ⊆ Icc 1 L := fun _ ht => by
    obtain ⟨h, hh, rfl⟩ := mem_image.mp ht
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun hv => (mem_erase.mp hh).1 ((ZMod.val_eq_zero h).mp hv), h.val_lt.le⟩
  have hinj : ∀ a ∈ E, ∀ b ∈ E, a.val = b.val → a = b := fun a _ b _ hab => by
    rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, hab]
  have hn2 : ∀ h : ZMod L, ∑ k ∈ E, f h (-k) = ∑ k ∈ E, f h k := fun h => sum_erase_neg (fun k => f h k)
  have hn1 : ∑ h ∈ E, ∑ k ∈ E, f (-h) k = ∑ h ∈ E, ∑ k ∈ E, f h k := sum_erase_neg (fun h => ∑ k ∈ E, f h k)
  calc _ ≤ ∑ h ∈ E, ∑ k ∈ E, (1 / 4 : ℝ) * (f h k + f h (-k) + f (-h) k + f (-h) (-k)) :=
        sum_le_sum fun h hh => sum_le_sum fun k hk => by
          have hp : (1 : ℝ) / ((dZ L h : ℝ) * (dZ L k : ℝ)) ≤
              (1 / (h.val : ℝ) + 1 / ((-h).val : ℝ)) * (1 / (k.val : ℝ) + 1 / ((-k).val : ℝ)) := by
            rw [← one_div_mul_one_div]
            exact mul_le_mul (one_div_dZ_le (mem_erase.mp hh).1) (one_div_dZ_le (mem_erase.mp hk).1) (by positivity) (by positivity)
          have hm := mul_le_mul_of_nonneg_left hp (show (0 : ℝ) ≤ (Nat.gcd (Nat.gcd h.val k.val) L : ℝ) / 4 by positivity)
          have hL : (Nat.gcd (Nat.gcd h.val k.val) L : ℝ) / 4 * (1 / ((dZ L h : ℝ) * (dZ L k : ℝ))) =
              (Nat.gcd (Nat.gcd h.val k.val) L : ℝ) / (4 * (dZ L h : ℝ) * (dZ L k : ℝ)) := by ring
          have hR : (Nat.gcd (Nat.gcd h.val k.val) L : ℝ) / 4 *
              ((1 / (h.val : ℝ) + 1 / ((-h).val : ℝ)) * (1 / (k.val : ℝ) + 1 / ((-k).val : ℝ))) =
              (1 / 4 : ℝ) * (f h k + f h (-k) + f (-h) k + f (-h) (-k)) := by simp only [f, hgl, hgr]; ring
          linarith
    _ = ∑ h ∈ E, ∑ k ∈ E, f h k := by simp_rw [← mul_sum, sum_add_distrib, hn2, hn1]; ring
    _ = ∑ h ∈ E.image ZMod.val, ∑ k ∈ E.image ZMod.val, (Nat.gcd (Nat.gcd h k) L : ℝ) / ((h : ℝ) * k) := by
        rw [sum_image (f := fun a => ∑ k ∈ E.image ZMod.val, (Nat.gcd (Nat.gcd a k) L : ℝ) / ((a : ℝ) * k)) (g := ZMod.val) hinj]
        exact sum_congr rfl fun h _ => (sum_image (f := fun b => (Nat.gcd (Nat.gcd h.val b) L : ℝ) / ((h.val : ℝ) * b)) (g := ZMod.val) hinj).symm
    _ ≤ ∑ h ∈ Icc 1 L, ∑ k ∈ Icc 1 L, (Nat.gcd (Nat.gcd h k) L : ℝ) / ((h : ℝ) * k) :=
        (sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
          (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sum_nonneg fun _ _ => by positivity)
    _ ≤ _ := sum_gcd3_div_le L (NeZero.pos L)

private lemma fRect_bound (L : ℕ) [NeZero L] (w : ZMod L → ZMod L → ℂ) (A₁ A₂ : ℝ) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (h10 : ∀ h : ZMod L, h ≠ 0 → ‖fW L w h 0‖ ≤ A₁ * (Nat.gcd h.val L : ℝ))
    (h01 : ∀ k : ZMod L, k ≠ 0 → ‖fW L w 0 k‖ ≤ A₁ * (Nat.gcd k.val L : ℝ))
    (h11 : ∀ h k : ZMod L, h ≠ 0 → k ≠ 0 → ‖fW L w h k‖ ≤ A₂ * (Nat.gcd (Nat.gcd h.val k.val) L : ℝ)) (a₁ b₁ a₂ b₂ : ℕ) :
    ‖(∑ x ∈ Ioc a₁ b₁, ∑ y ∈ Ioc a₂ b₂, w (x : ZMod L) (y : ZMod L)) -
      ((L : ℂ) ^ 2)⁻¹ * (((Ioc a₁ b₁).card : ℂ) * ((Ioc a₂ b₂).card : ℂ) * fW L w 0 0)‖ ≤
      A₁ * ((((Ioc a₁ b₁).card + (Ioc a₂ b₂).card : ℝ) / L) * (tau L : ℝ) * (1 + log L)) + A₂ * (1 + log L) ^ 3 := by
  set I := Ioc a₁ b₁; set J := Ioc a₂ b₂; let E := univ.erase (0 : ZMod L)
  have hLp : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  let T : ZMod L → ZMod L → ℂ := fun h k => fI L I h * fI L J k * fW L w h k
  have hdec : (∑ x ∈ I, ∑ y ∈ J, w (x : ZMod L) (y : ZMod L)) -
      ((L : ℂ) ^ 2)⁻¹ * ((I.card : ℂ) * (J.card : ℂ) * fW L w 0 0) =
      ((L : ℂ) ^ 2)⁻¹ * ((∑ k ∈ E, T 0 k) + (∑ h ∈ E, T h 0) + (∑ h ∈ E, ∑ k ∈ E, T h k)) := by
    rw [fourier_rect_eq L w I J, show (I.card : ℂ) * (J.card : ℂ) * fW L w 0 0 = T 0 0 by simp [T, fI], ← mul_sub]
    congr 1; rw [← add_sum_erase _ _ (mem_univ (0 : ZMod L)), ← add_sum_erase _ _ (mem_univ (0 : ZMod L))]
    have h3 : ∑ h ∈ E, ∑ k : ZMod L, T h k = (∑ h ∈ E, T h 0) + ∑ h ∈ E, ∑ k ∈ E, T h k := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => (add_sum_erase _ _ (mem_univ (0 : ZMod L))).symm
    rw [h3]; ring
  have h1D : ∀ (a b : ℕ) (c : ℝ) (_ : 0 ≤ c) (g : ZMod L → ℂ), (∀ h : ZMod L, h ≠ 0 → ‖g h‖ ≤ A₁ * (Nat.gcd h.val L : ℝ)) →
      ((L : ℝ) ^ 2)⁻¹ * ∑ h ∈ E, c * ‖fI L (Ioc a b) h‖ * ‖g h‖ ≤ A₁ * (c / L) * ((tau L : ℝ) * (1 + log L)) :=
    fun a b c hc g hg =>
      calc _ ≤ ((L : ℝ) ^ 2)⁻¹ * ∑ h ∈ E, c * ((L : ℝ) / (2 * (dZ L h : ℝ))) * (A₁ * (Nat.gcd h.val L : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun h hh =>
              mul_le_mul (mul_le_mul_of_nonneg_left (norm_fI_le L a b h (mem_erase.mp hh).1) hc)
                (hg h (mem_erase.mp hh).1) (norm_nonneg _) (by positivity)) (by positivity)
        _ = A₁ * (c / L) * ∑ h ∈ E, (Nat.gcd h.val L : ℝ) / (2 * (dZ L h : ℝ)) := by
            rw [mul_sum, mul_sum]; exact sum_congr rfl fun _ _ => by field_simp [hLp.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (sum_nz_gcd_le L) (by positivity)
  have hS01 : ((L : ℝ) ^ 2)⁻¹ * ‖∑ k ∈ E, T 0 k‖ ≤ A₁ * ((I.card : ℝ) / L) * ((tau L : ℝ) * (1 + log L)) :=
    (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans
      ((mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => by simp [T, fI, J]) (by positivity)).trans
        (h1D a₂ b₂ I.card (Nat.cast_nonneg _) (fW L w 0) h01))
  have hS10 : ((L : ℝ) ^ 2)⁻¹ * ‖∑ h ∈ E, T h 0‖ ≤ A₁ * ((J.card : ℝ) / L) * ((tau L : ℝ) * (1 + log L)) :=
    (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans
      ((mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => by simp [T, fI, I, mul_comm]) (by positivity)).trans
        (h1D a₁ b₁ J.card (Nat.cast_nonneg _) (fun h => fW L w h 0) h10))
  have hS11 : ((L : ℝ) ^ 2)⁻¹ * ‖∑ h ∈ E, ∑ k ∈ E, T h k‖ ≤ A₂ * (1 + log L) ^ 3 :=
    calc _ ≤ ((L : ℝ) ^ 2)⁻¹ * ∑ h ∈ E, ∑ k ∈ E, ‖T h k‖ :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)) (by positivity)
      _ ≤ ((L : ℝ) ^ 2)⁻¹ * ∑ h ∈ E, ∑ k ∈ E, ((L : ℝ) / (2 * (dZ L h : ℝ))) * ((L : ℝ) / (2 * (dZ L k : ℝ))) *
            (A₂ * (Nat.gcd (Nat.gcd h.val k.val) L : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun h hh => sum_le_sum fun k hk => by
            simp only [T, norm_mul]
            exact mul_le_mul (mul_le_mul (norm_fI_le L a₁ b₁ h (mem_erase.mp hh).1)
              (norm_fI_le L a₂ b₂ k (mem_erase.mp hk).1) (norm_nonneg _) (by positivity))
              (h11 h k (mem_erase.mp hh).1 (mem_erase.mp hk).1) (norm_nonneg _) (by positivity)) (by positivity)
      _ = A₂ * ∑ h ∈ E, ∑ k ∈ E, (Nat.gcd (Nat.gcd h.val k.val) L : ℝ) / (4 * (dZ L h : ℝ) * (dZ L k : ℝ)) := by
          simp_rw [mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by field_simp [hLp.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_nz_gcd3_le L) hA₂
  rw [hdec, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have h1 := norm_add_le ((∑ k ∈ E, T 0 k) + ∑ h ∈ E, T h 0) (∑ h ∈ E, ∑ k ∈ E, T h k)
  have h2 := norm_add_le (∑ k ∈ E, T 0 k) (∑ h ∈ E, T h 0)
  have hnn : (0 : ℝ) ≤ ((L : ℝ) ^ 2)⁻¹ := by positivity
  have hc : A₁ * ((I.card : ℝ) / L) * ((tau L : ℝ) * (1 + log L)) + A₁ * ((J.card : ℝ) / L) * ((tau L : ℝ) * (1 + log L)) =
      A₁ * (((I.card + J.card : ℝ) / L) * (tau L : ℝ) * (1 + log L)) := by ring
  nlinarith

private lemma fW_unit_eq_kZ (M : ℕ) [NeZero M] (r : (ZMod M)ˣ) (h k : ZMod M) :
    fW M (fun u v => if u * v = r.1 then (1 : ℂ) else 0) h k = kZ (-h) (-k * r.1) := by
  unfold fW kZ
  have hin : ∀ u : ZMod M, ∑ v : ZMod M, (if u * v = r.1 then (1 : ℂ) else 0) * ZMod.stdAddChar (-(h * u + k * v)) =
      if hu : IsUnit u then ZMod.stdAddChar (-(h * u + k * (r.1 * (hu.unit⁻¹).1))) else 0 := fun u => by
    split_ifs with hu
    · obtain ⟨x, rfl⟩ := hu
      have huq : ∀ v : ZMod M, x.1 * v = r.1 ↔ v = r.1 * (x⁻¹).1 := fun v =>
        ⟨fun huv => by linear_combination (x⁻¹).1 * huv - v * x.inv_mul, fun hv => by linear_combination x.1 * hv + r.1 * x.mul_inv⟩
      rw [show x.isUnit.unit = x from Units.ext rfl]; simp [huq]
    · exact sum_eq_zero fun v _ => by
        simp [show u * v ≠ r.1 from fun huv => hu (isUnit_iff_exists_inv.mpr ⟨v * (r⁻¹).1, by rw [← mul_assoc, huv, r.mul_inv]⟩)]
  simp_rw [hin]
  rw [← sum_filter_add_sum_filter_not univ (IsUnit : ZMod M → Prop), sum_eq_zero (fun _ hu => dif_neg (mem_filter.mp hu).2), add_zero]
  exact (sum_bij (fun (x : (ZMod M)ˣ) _ => (x : ZMod M)) (fun x _ => mem_filter.mpr ⟨mem_univ _, x.isUnit⟩)
    (fun _ _ _ _ heq => Units.ext heq) (fun _ hu => let ⟨x, hx⟩ := (mem_filter.mp hu).2; ⟨x, mem_univ _, hx⟩)
    (fun x _ => by rw [dif_pos x.isUnit, show x.isUnit.unit = x from Units.ext rfl]; congr 1; ring)).symm

theorem rect_unsigned_bound (d₂ A : ℕ) (hd₂ : 1 ≤ d₂) (hodd : Odd d₂) (hAd₂ : Coprime A d₂)
    (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (a₁ b₁ a₂ b₂ : ℕ) :
    (∑ x ∈ Finset.Ioc a₁ b₁, ∑ y ∈ Finset.Ioc a₂ b₂,
        if ((A * x * y : ℕ) : ZMod d₂) = (-σ : ZMod d₂) then (1 : ℝ) else 0)
      ≤ ((Finset.Ioc a₁ b₁).card : ℝ) * ((Finset.Ioc a₂ b₂).card : ℝ) / d₂
        + 64 * ((((Finset.Ioc a₁ b₁).card + (Finset.Ioc a₂ b₂).card : ℝ) / d₂) * (tau d₂ : ℝ) * (1 + Real.log d₂)
            + (tau d₂ : ℝ) * (d₂ : ℝ) ^ ((3 : ℝ) / 4) * (1 + Real.log d₂) ^ 3) := by
  have : NeZero d₂ := ⟨by omega⟩; set I := Ioc a₁ b₁; set J := Ioc a₂ b₂
  let uA : (ZMod d₂)ˣ := ZMod.unitOfCoprime A hAd₂
  let uS : (ZMod d₂)ˣ := if σ = 1 then negUnit 1 else 1
  have huS : uS.1 = (-σ : ZMod d₂) := by rcases hσ with rfl | rfl <;> simp [uS]
  let r : (ZMod d₂)ˣ := uS * uA⁻¹
  let w : ZMod d₂ → ZMod d₂ → ℂ := fun u v => if u * v = r.1 then 1 else 0
  have hrc : Coprime r.1.val d₂ := ZMod.val_coe_unit_coprime r
  have hW : ∀ h k : ZMod d₂, fW d₂ w h k = kloostermanSum (-(h.val : ℤ)) (-(k.val : ℤ) * (r.1.val : ℤ)) d₂ := fun h k => by
    rw [fW_unit_eq_kZ]; change kZ _ _ = kZ _ _; congr 1 <;> simp
  have hW0 : fW d₂ w 0 0 = (totient d₂ : ℂ) := by rw [fW_unit_eq_kZ]; simp [kZ, ZMod.card_units_eq_totient]
  have hm := fRect_bound d₂ w 1 ((tau d₂ : ℝ) * (d₂ : ℝ) ^ ((3 : ℝ) / 4)) (by norm_num) (by positivity)
    (fun h _ => by rw [hW h 0, ZMod.val_zero, Nat.cast_zero, neg_zero, zero_mul, one_mul]
                   have := norm_kloostermanSum_zero_right d₂ (-(h.val : ℤ)); rwa [Int.natAbs_neg, Int.natAbs_natCast] at this)
    (fun k _ => by rw [hW 0 k, ZMod.val_zero, Nat.cast_zero, neg_zero, one_mul]
                   have := norm_kloostermanSum_zero_left d₂ (-(k.val : ℤ) * (r.1.val : ℤ))
                   rwa [gcd_int_cop hrc, Int.natAbs_neg, Int.natAbs_natCast] at this)
    (fun h k _ _ => by rw [hW h k]; have := norm_kloostermanSum_le d₂ hodd (-(h.val : ℤ)) (-(k.val : ℤ) * (r.1.val : ℤ))
                       rwa [Nat.gcd_assoc, gcd_int_cop hrc, Int.natAbs_neg, Int.natAbs_natCast,
                         ← Nat.gcd_assoc, Int.natAbs_neg, Int.natAbs_natCast] at this) a₁ b₁ a₂ b₂
  have hsc : ((∑ x ∈ I, ∑ y ∈ J, if ((A * x * y : ℕ) : ZMod d₂) = (-σ : ZMod d₂) then (1 : ℝ) else 0 : ℝ) : ℂ) =
      ∑ x ∈ I, ∑ y ∈ J, w (x : ZMod d₂) (y : ZMod d₂) := by
    push_cast; refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have hiff : (A : ZMod d₂) * (x : ZMod d₂) * (y : ZMod d₂) = (-σ : ZMod d₂) ↔ (x : ZMod d₂) * (y : ZMod d₂) = r.1 := by
      rw [← huS, show (A : ZMod d₂) * (x : ZMod d₂) * (y : ZMod d₂) = uA.1 * ((x : ZMod d₂) * (y : ZMod d₂)) by simp [uA, mul_assoc],
        show r.1 = uS.1 * (uA⁻¹).1 from rfl]
      exact ⟨fun h => by linear_combination (uA⁻¹).1 * h - ((x : ZMod d₂) * (y : ZMod d₂)) * uA.inv_mul,
        fun h => by linear_combination uA.1 * h + uS.1 * uA.mul_inv⟩
    simp only [w, if_congr hiff rfl rfl]; split_ifs <;> simp
  set S_r : ℝ := ∑ x ∈ I, ∑ y ∈ J, if ((A * x * y : ℕ) : ZMod d₂) = (-σ : ZMod d₂) then (1 : ℝ) else 0
  set M_r : ℝ := ((d₂ : ℝ) ^ 2)⁻¹ * ((I.card : ℝ) * (J.card : ℝ) * (totient d₂ : ℝ))
  set E_r : ℝ := ((I.card + J.card : ℝ) / d₂) * (tau d₂ : ℝ) * (1 + log d₂) + (tau d₂ : ℝ) * (d₂ : ℝ) ^ ((3 : ℝ) / 4) * (1 + log d₂) ^ 3
  have hdiff : |S_r - M_r| ≤ E_r := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, hsc,
      show (M_r : ℂ) = ((d₂ : ℂ) ^ 2)⁻¹ * ((I.card : ℂ) * (J.card : ℂ) * fW d₂ w 0 0) by rw [hW0]; dsimp only [M_r]; push_cast; rfl]
    rwa [one_mul] at hm
  have hdp : (0 : ℝ) < d₂ := Nat.cast_pos.mpr (by omega)
  have hml : M_r ≤ (I.card : ℝ) * (J.card : ℝ) / d₂ := by
    have hphi : (totient d₂ : ℝ) / d₂ ≤ 1 := (div_le_one hdp).mpr (Nat.cast_le.mpr (Nat.totient_le d₂))
    have hc : M_r = ((I.card : ℝ) * (J.card : ℝ) / d₂) * ((totient d₂ : ℝ) / d₂) := by
      dsimp only [M_r]; rw [div_eq_mul_inv, div_eq_mul_inv, sq, mul_inv]; ring
    have ha : (0 : ℝ) ≤ (I.card : ℝ) * (J.card : ℝ) / d₂ :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    rw [hc]; nlinarith
  have hlog : 0 ≤ 1 + log d₂ := by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hd₂)]
  have he : 0 ≤ E_r := add_nonneg (mul_nonneg (mul_nonneg (div_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hlog)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg hlog 3))
  linarith [(abs_le.mp hdiff).2]

private lemma rect_signed_split (L₁ M : ℕ) [NeZero L₁] [NeZero M] (hcop : Coprime L₁ M) (hL₁4 : 4 ∣ L₁) (hModd : Odd M)
    (c : ℤ) (hcM : Coprime c.natAbs M) (a₁ b₁ a₂ b₂ : ℕ) :
    let L := L₁ * M
    |∑ x ∈ Ioc a₁ b₁, ∑ y ∈ Ioc a₂ b₂, if ((x * y : ℕ) : ZMod L) = (c : ZMod L) then (chi4 x : ℝ) else 0| ≤
      (L₁ : ℝ) ^ 2 * ((((Ioc a₁ b₁).card + (Ioc a₂ b₂).card : ℝ) / L) * (tau L : ℝ) * (1 + log L) +
        (tau L : ℝ) * (L : ℝ) ^ ((3 : ℝ) / 4) * (1 + log L) ^ 3) := by
  intro L; have : NeZero L := ⟨mul_ne_zero (NeZero.ne L₁) (NeZero.ne M)⟩
  have hL4 : 4 ∣ L := dvd_mul_of_dvd_left hL₁4 M
  let w : ZMod L → ZMod L → ℂ := fun u v => if u * v = (c : ZMod L) then (chi4 u.val : ℂ) else 0
  have hW0 : fW L w 0 0 = 0 := CharZero.eq_neg_self_iff.mp (by
    unfold fW; rw [← sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.neg (ZMod L)) _ _ fun u => ?_
    rw [← sum_neg_distrib]; refine Fintype.sum_equiv (Equiv.neg (ZMod L)) _ _ fun _ => ?_
    simp only [Equiv.neg_apply, zero_mul, add_zero, neg_zero, AddChar.map_zero_eq_one, mul_one, w, neg_mul_neg]
    split_ifs
    · exact_mod_cast chi4_neg_add (dvd_trans hL4 (Nat.dvd_of_mod_eq_zero (by rw [← ZMod.val_add, add_neg_cancel, ZMod.val_zero])))
    · simp)
  set a₁' := ((M : ZMod L₁)⁻¹).val; set a₂' := ((L₁ : ZMod M)⁻¹).val
  have ha₂c : Coprime a₂' M := cop_val_inv hcop.symm
  let uc : (ZMod M)ˣ := ZMod.unitOfIsCoprime c (by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast]; exact hcM.gcd_eq_one)
  have hucc : Coprime uc.1.val M := ZMod.val_coe_unit_coprime uc
  let w₁ : ZMod L₁ → ZMod L₁ → ℂ := fun u v => if u * v = (c : ZMod L₁) then (chi4 u.val : ℂ) else 0
  let w₂ : ZMod M → ZMod M → ℂ := fun u v => if u * v = uc.1 then 1 else 0
  let c₁ := ZMod.castHom (dvd_mul_right L₁ M) (ZMod L₁); let c₂ := ZMod.castHom (dvd_mul_left M L₁) (ZMod M)
  have hWf : ∀ h k : ZMod L, fW L w h k = fW L₁ w₁ ((a₁' : ZMod L₁) * c₁ h) ((a₁' : ZMod L₁) * c₁ k) *
      fW M w₂ ((a₂' : ZMod M) * c₂ h) ((a₂' : ZMod M) * c₂ k) := fun h k => by
    let e := ZMod.chineseRemainder hcop
    let e2 := (Equiv.prodCongr e.toEquiv e.toEquiv).trans (Equiv.prodProdProdComm _ _ _ _)
    unfold fW; rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type', sum_mul_sum, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e2 _ _ fun ⟨u, v⟩ => ?_
    have hchi : chi4 u.val = chi4 (c₁ u).val := by
      have hm : (c₁ u).val = u.val % L₁ := by
        change (ZMod.cast u : ZMod L₁).val = _; conv_lhs => rw [← ZMod.natCast_zmod_val u]
        rw [ZMod.cast_natCast (dvd_mul_right L₁ M), ZMod.val_natCast]
      rw [hm, show chi4 u.val = chi4 (u.val % 4) by simp [chi4],
        show chi4 (u.val % L₁) = chi4 ((u.val % L₁) % 4) by simp [chi4], Nat.mod_mod_of_dvd u.val hL₁4]
    have huv : u * v = (c : ZMod L) ↔ c₁ u * c₁ v = (c : ZMod L₁) ∧ c₂ u * c₂ v = uc.1 := by
      rw [← e.injective.eq_iff, map_mul, Prod.ext_iff, Prod.fst_mul, Prod.snd_mul,
        crt_fst, crt_fst, crt_snd, crt_snd, crt_fst, crt_snd,
        ZMod.cast_intCast (dvd_mul_right L₁ M), ZMod.cast_intCast (dvd_mul_left M L₁)]; rfl
    have hch : ZMod.stdAddChar (-(h * u + k * v)) = ZMod.stdAddChar (-(((a₁' : ZMod L₁) * c₁ h) * c₁ u + ((a₁' : ZMod L₁) * c₁ k) * c₁ v)) *
        ZMod.stdAddChar (-(((a₂' : ZMod M) * c₂ h) * c₂ u + ((a₂' : ZMod M) * c₂ k) * c₂ v)) := by
      rw [eZ_crt hcop]; change ZMod.stdAddChar ((a₁' : ZMod L₁) * c₁ (-(h * u + k * v))) * ZMod.stdAddChar ((a₂' : ZMod M) * c₂ (-(h * u + k * v))) = _
      simp only [map_neg, map_add, map_mul]; congr 1 <;> congr 1 <;> ring
    have hw : w u v = w₁ (c₁ u) (c₁ v) * w₂ (c₂ u) (c₂ v) := by
      simp only [w, w₁, w₂, huv, hchi]; by_cases h1 : c₁ u * c₁ v = (c : ZMod L₁) <;> by_cases h2 : c₂ u * c₂ v = uc.1 <;> simp [h1, h2]
    have hec : ∀ z : ZMod L, e.toEquiv z = e z := fun _ => rfl
    change w u v * ZMod.stdAddChar (-(h * u + k * v)) = _
    simp only [e2, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.prodProdProdComm_apply, hec, e, crt_fst, crt_snd]
    change w u v * ZMod.stdAddChar (-(h * u + k * v)) = (w₁ (c₁ u) (c₁ v) * ZMod.stdAddChar (-(((a₁' : ZMod L₁) * c₁ h) * c₁ u + ((a₁' : ZMod L₁) * c₁ k) * c₁ v))) *
      (w₂ (c₂ u) (c₂ v) * ZMod.stdAddChar (-(((a₂' : ZMod M) * c₂ h) * c₂ u + ((a₂' : ZMod M) * c₂ k) * c₂ v)))
    rw [hw, hch]; ring
  have hW1 : ∀ h₁ k₁ : ZMod L₁, ‖fW L₁ w₁ h₁ k₁‖ ≤ (L₁ : ℝ) ^ 2 := fun h₁ k₁ =>
    calc _ ≤ ∑ u₁ : ZMod L₁, ∑ v₁ : ZMod L₁, ‖w₁ u₁ v₁ * ZMod.stdAddChar (-(h₁ * u₁ + k₁ * v₁))‖ :=
          (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ _u₁ : ZMod L₁, ∑ _v₁ : ZMod L₁, (1 : ℝ) := sum_le_sum fun u₁ _ => sum_le_sum fun _ _ => by
          rw [norm_mul, norm_eZ, mul_one]; simp only [w₁]; split_ifs
          · exact norm_chi4_le u₁.val
          · simp
      _ = (L₁ : ℝ) ^ 2 := by simp [ZMod.card, sq]
  have hW2 : ∀ h k : ZMod L, fW M w₂ ((a₂' : ZMod M) * c₂ h) ((a₂' : ZMod M) * c₂ k) =
      kloostermanSum (-(h.val : ℤ) * (a₂' : ℤ)) (-(k.val : ℤ) * (a₂' : ℤ) * (uc.1.val : ℤ)) M := fun h k => by
    rw [fW_unit_eq_kZ]; change kZ _ _ = kZ _ _
    have hc : ∀ z : ZMod L, c₂ z = (z.val : ZMod M) := fun z => by
      change (ZMod.cast z : ZMod M) = _; conv_lhs => rw [← ZMod.natCast_zmod_val z]; exact ZMod.cast_natCast (dvd_mul_left M L₁) z.val
    rw [hc h, hc k]; congr 1 <;> simp <;> ring
  have hgl : ∀ n : ℕ, Nat.gcd n M ≤ Nat.gcd n L := fun n =>
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_right n (NeZero.pos L)) (Nat.dvd_gcd (Nat.gcd_dvd_left n M) (dvd_trans (Nat.gcd_dvd_right n M) (dvd_mul_left M L₁)))
  have hm := fRect_bound L w ((L₁ : ℝ) ^ 2) ((L₁ : ℝ) ^ 2 * (tau L : ℝ) * (L : ℝ) ^ ((3 : ℝ) / 4)) (by positivity) (by positivity)
    (fun h _ => by rw [hWf h 0, norm_mul, hW2 h 0, ZMod.val_zero, Nat.cast_zero, neg_zero, zero_mul, zero_mul]
                   have h2 := norm_kloostermanSum_zero_right M (-(h.val : ℤ) * (a₂' : ℤ))
                   rw [gcd_int_cop ha₂c, Int.natAbs_neg, Int.natAbs_natCast] at h2
                   exact mul_le_mul (hW1 _ _) (h2.trans (Nat.cast_le.mpr (hgl h.val))) (norm_nonneg _) (by positivity))
    (fun k _ => by rw [hWf 0 k, norm_mul, hW2 0 k, ZMod.val_zero, Nat.cast_zero, neg_zero, zero_mul]
                   have h2 := norm_kloostermanSum_zero_left M (-(k.val : ℤ) * (a₂' : ℤ) * (uc.1.val : ℤ))
                   rw [gcd_int_cop hucc, gcd_int_cop ha₂c, Int.natAbs_neg, Int.natAbs_natCast] at h2
                   exact mul_le_mul (hW1 _ _) (h2.trans (Nat.cast_le.mpr (hgl k.val))) (norm_nonneg _) (by positivity))
    (fun h k _ _ => by
      rw [hWf h k, norm_mul, hW2 h k]
      have h2 := norm_kloostermanSum_le M hModd (-(h.val : ℤ) * (a₂' : ℤ)) (-(k.val : ℤ) * (a₂' : ℤ) * (uc.1.val : ℤ))
      rw [Nat.gcd_assoc, gcd_int_cop hucc, gcd_int_cop ha₂c, Int.natAbs_neg, Int.natAbs_natCast,
        ← Nat.gcd_assoc, Nat.gcd_right_comm, gcd_int_cop ha₂c, Int.natAbs_neg, Int.natAbs_natCast, Nat.gcd_right_comm] at h2
      have h2' : ‖kloostermanSum (-(h.val : ℤ) * (a₂' : ℤ)) (-(k.val : ℤ) * (a₂' : ℤ) * (uc.1.val : ℤ)) M‖ ≤
          (tau L : ℝ) * (L : ℝ) ^ ((3 : ℝ) / 4) * (Nat.gcd (Nat.gcd h.val k.val) L : ℝ) :=
        h2.trans (mul_le_mul (mul_le_mul (Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd (NeZero.ne L) (dvd_mul_left M L₁))))
          (Real.rpow_le_rpow (Nat.cast_nonneg M) (Nat.cast_le.mpr (Nat.le_mul_of_pos_left M (NeZero.pos L₁))) (by norm_num))
          (by positivity) (by positivity)) (Nat.cast_le.mpr (hgl _)) (Nat.cast_nonneg _) (by positivity))
      exact (mul_le_mul (hW1 _ _) h2' (norm_nonneg _) (by positivity)).trans_eq (by ring)) a₁ b₁ a₂ b₂
  rw [hW0, mul_zero, mul_zero, sub_zero] at hm
  have hsc : ((∑ x ∈ Ioc a₁ b₁, ∑ y ∈ Ioc a₂ b₂, if ((x * y : ℕ) : ZMod L) = (c : ZMod L) then (chi4 x : ℝ) else 0 : ℝ) : ℂ) =
      ∑ x ∈ Ioc a₁ b₁, ∑ y ∈ Ioc a₂ b₂, w (x : ZMod L) (y : ZMod L) := by
    push_cast; refine sum_congr rfl fun x _ => sum_congr rfl fun _ _ => ?_
    have hchi : chi4 (x : ZMod L).val = chi4 x := by
      rw [ZMod.val_natCast, show chi4 (x % L) = chi4 ((x % L) % 4) by simp [chi4],
        show chi4 x = chi4 (x % 4) by simp [chi4], Nat.mod_mod_of_dvd x hL4]
    simp only [w, hchi]; split_ifs <;> simp
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hsc]; linarith

theorem rect_signed_bound (Q d₂ : ℕ) (hQ : 1 ≤ Q) (hQ4 : 4 ∣ Q) (hd₂ : 1 ≤ d₂) (hodd : Odd d₂)
    (c : ℤ) (hc : Coprime c.natAbs d₂) (a₁ b₁ a₂ b₂ : ℕ) :
    let L := Nat.lcm Q d₂
    |∑ x ∈ Finset.Ioc a₁ b₁, ∑ y ∈ Finset.Ioc a₂ b₂,
        if ((x * y : ℕ) : ZMod L) = (c : ZMod L) then (chi4 x : ℝ) else 0|
      ≤ 64 * (Q : ℝ) ^ 3 *
          ((((Finset.Ioc a₁ b₁).card + (Finset.Ioc a₂ b₂).card : ℝ) / L) * (tau L : ℝ) * (1 + Real.log L)
            + (tau L : ℝ) * (L : ℝ) ^ ((3 : ℝ) / 4) * (1 + Real.log L) ^ 3) := by
  intro L; have hL0 : L ≠ 0 := Nat.lcm_ne_zero (by omega) (by omega)
  let P : ℕ → Prop := fun p => p = 2 ∨ p ∣ c.natAbs; classical
  let L₁ := ∏ p ∈ L.primeFactors.filter P, p ^ (L.factorization p)
  let M := ∏ p ∈ L.primeFactors.filter (fun p => ¬ P p), p ^ (L.factorization p)
  have hLM : L₁ * M = L := by dsimp only [L₁, M]; rw [prod_filter_mul_prod_filter_not]; exact Nat.prod_factorization_pow_eq_self hL0
  have hdf : ∀ {S : Finset ℕ}, S ⊆ L.primeFactors → ∀ p, p.Prime → p ∣ ∏ q ∈ S, q ^ (L.factorization q) → p ∈ S := fun hS p hp hpd => by
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpd
    rwa [(Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (hS hq))).mp (hp.dvd_of_dvd_pow hpq)]
  have hcop : Coprime L₁ M := Nat.coprime_of_dvd fun p hp h1 h2 =>
    (mem_filter.mp (hdf (filter_subset _ _) p hp h2)).2 (mem_filter.mp (hdf (filter_subset _ _) p hp h1)).2
  have hModd : Odd M := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact fun h2 => (mem_filter.mp (hdf (filter_subset _ _) 2 Nat.prime_two h2)).2 (Or.inl rfl)
  have hcM : Coprime c.natAbs M := Nat.coprime_of_dvd fun p hp h1 h2 => (mem_filter.mp (hdf (filter_subset _ _) p hp h2)).2 (Or.inr h1)
  have hL₁4 : 4 ∣ L₁ := by
    have h4L : 2 ^ 2 ∣ L := dvd_trans hQ4 (Nat.dvd_lcm_left Q d₂)
    exact dvd_trans (pow_dvd_pow 2 ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hL0).mp h4L))
      (dvd_prod_of_mem _ (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_trans (by norm_num) h4L, hL0⟩, Or.inl rfl⟩))
  have hL₁d : Coprime L₁ d₂ := Nat.coprime_of_dvd fun p hp h1 h2 => by
    rcases (mem_filter.mp (hdf (filter_subset _ _) p hp h1)).2 with rfl | hpc
    · exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2)
    · exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hpc h2)
  have hL₁Q : L₁ ≤ Q := Nat.le_of_dvd (by omega) (hL₁d.dvd_of_dvd_mul_right (dvd_trans ⟨M, hLM.symm⟩ (Nat.lcm_dvd_mul Q d₂)))
  have : NeZero L₁ := ⟨fun h => by rw [h, zero_mul] at hLM; exact hL0 hLM.symm⟩
  have : NeZero M := ⟨fun h => by rw [h, mul_zero] at hLM; exact hL0 hLM.symm⟩
  have hsp := rect_signed_split L₁ M hcop hL₁4 hModd c hcM a₁ b₁ a₂ b₂
  have hsq : (L₁ : ℝ) ^ 2 ≤ 64 * (Q : ℝ) ^ 3 := by
    have : (L₁ : ℝ) ≤ Q := Nat.cast_le.mpr hL₁Q; have : (1 : ℝ) ≤ Q := Nat.one_le_cast.mpr hQ
    nlinarith [sq_nonneg (Q : ℝ), Nat.cast_nonneg (α := ℝ) L₁]
  have hlog : 0 ≤ 1 + log L := by linarith [Real.log_nonneg (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hL0))]
  have hnn : 0 ≤ ((((Ioc a₁ b₁).card + (Ioc a₂ b₂).card : ℝ) / L) * (tau L : ℝ) * (1 + log L) +
      (tau L : ℝ) * (L : ℝ) ^ ((3 : ℝ) / 4) * (1 + log L) ^ 3) := by positivity
  have hbd : |∑ x ∈ Ioc a₁ b₁, ∑ y ∈ Ioc a₂ b₂, if ((x * y : ℕ) : ZMod L) = (c : ZMod L) then (chi4 x : ℝ) else 0| ≤
      (L₁ : ℝ) ^ 2 * ((((Ioc a₁ b₁).card + (Ioc a₂ b₂).card : ℝ) / L) * (tau L : ℝ) * (1 + log L) +
        (tau L : ℝ) * (L : ℝ) ^ ((3 : ℝ) / 4) * (1 + log L) ^ 3) := by
    generalize hLeq : L = L' at hLM ⊢; subst hLM; exact hsp
  exact hbd.trans (mul_le_mul_of_nonneg_right hsq hnn)

end M2

namespace M3

open scoped BigOperators ArithmeticFunction.Moebius
open Filter Topology Finset

def alphaW (Q b d : ℕ) : ℤ :=
  if Nat.gcd d Q ∣ b then chi4 d * (Nat.gcd d Q : ℤ) else 0

def betaW (A : ℕ) (σ : ℤ) (Q b d : ℕ) : ℤ :=
  if (Nat.gcd d Q : ℤ) ∣ (A * b : ℤ) + σ then chi4 d * (Nat.gcd d Q : ℤ) else 0

noncomputable def Lseries (f : ℕ → ℤ) (g : ℕ) : ℝ :=
  limUnder atTop (fun T : ℕ => ∑ n ∈ Finset.Icc 1 T, (f (g * n) : ℝ) / (n : ℝ))

noncomputable def mainCoeff (A : ℕ) (σ : ℤ) (Q b : ℕ) : ℝ :=
  (64 / ((Q : ℝ) * A)) *
    ∑' g : ℕ, if g = 0 then 0 else
      ((ArithmeticFunction.moebius g : ℤ) : ℝ) / ((g : ℝ) ^ 2) *
        Lseries (alphaW Q b) g * Lseries (betaW A σ Q b) g

/-! ## Section 1: Harmonic, Telescoping, Abel Summation, and Möbius Helpers -/

section Helpers

private lemma sum_inv_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Icc 1 N, (1 : ℝ) / k ≤ 1 + Real.log N := by
  induction N with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
    · simp
    · rw [show Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) by ext x; simp only [mem_Icc, mem_insert]; omega,
          sum_insert (by simp)]
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos (by positivity : (0 : ℝ) < (n + 1 : ℕ)) (by positivity : (0 : ℝ) < n))
      rw [Real.log_div (by positivity) (by positivity), inv_div] at h1
      have h2 : (1 : ℝ) - (n : ℝ) / ((n + 1 : ℕ) : ℝ) = 1 / ((n + 1 : ℕ) : ℝ) := by push_cast; field_simp; ring
      linarith [ih hn]

private lemma sum_tele_inv (a k : ℕ) :
    ∑ n ∈ Ioc a (a + k), (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) =
      if k = 0 then 0 else 1 / ((a + 1 : ℕ) : ℝ) - 1 / ((a + k + 1 : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show Ioc a (a + (k + 1)) = insert (a + k + 1) (Ioc a (a + k)) by ext x; simp only [mem_Ioc, mem_insert]; omega,
        sum_insert (by simp), ih, if_neg (Nat.succ_ne_zero k)]
    by_cases hk : k = 0
    · subst hk; simp
    · rw [if_neg hk, show ((a + (k + 1) + 1 : ℕ) : ℝ) = ((a + k + 1 + 1 : ℕ) : ℝ) by push_cast; ring]; ring

private lemma sum_inv_sq_Ioc_le (G N : ℕ) (hG : 1 ≤ G) :
    ∑ g ∈ Ioc G N, (1 : ℝ) / (g : ℝ) ^ 2 ≤ 1 / G := by
  have hadd : ∀ k, ∑ g ∈ Ioc G (G + k), (1 : ℝ) / (g : ℝ) ^ 2 ≤ 1 / G - 1 / ((G + k : ℕ) : ℝ) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show Ioc G (G + (k + 1)) = insert (G + k + 1) (Ioc G (G + k)) by ext x; simp only [mem_Ioc, mem_insert]; omega,
          sum_insert (by simp)]
      have ha : (0 : ℝ) < (G + k : ℕ) := by positivity
      have hb : (0 : ℝ) < (G + k + 1 : ℕ) := by positivity
      have hs : (1 : ℝ) / ((G + k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / ((G + k : ℕ) : ℝ) - 1 / ((G + k + 1 : ℕ) : ℝ) := by
        rw [div_sub_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (mul_pos ha hb)]; push_cast; nlinarith
      rw [show ((G + (k + 1) : ℕ) : ℝ) = ((G + k + 1 : ℕ) : ℝ) by push_cast; ring]; linarith
  by_cases h : N ≤ G
  · rw [show Ioc G N = ∅ by ext x; simp; omega, sum_empty]; positivity
  · rw [show N = G + (N - G) by omega]
    linarith [hadd (N - G), show (0 : ℝ) ≤ 1 / ((G + (N - G) : ℕ) : ℝ) by positivity]

private lemma sum_inv_sq_range_le (N : ℕ) :
    ∑ g ∈ range N, (if g = 0 then (0 : ℝ) else 1 / (g : ℝ) ^ 2) ≤ 2 := by
  rcases N with _ | _ | n
  · simp
  · simp
  rw [show range (n + 2) = insert 0 (insert 1 (Ioc 1 (n + 1))) by ext x; simp only [mem_range, mem_insert, mem_Ioc]; omega,
      sum_insert (by simp), sum_insert (by simp)]
  simp only [ite_true, zero_add, one_ne_zero, ite_false, Nat.cast_one, one_pow, div_one]
  rw [sum_congr rfl fun g hg => if_neg (by simp only [mem_Ioc] at hg; omega)]
  have hle := sum_inv_sq_Ioc_le 1 (n + 1) le_rfl; simp only [Nat.cast_one, div_one] at hle; linarith

private lemma summable_inv_sq : Summable (fun g : ℕ => if g = 0 then (0 : ℝ) else 1 / (g : ℝ) ^ 2) :=
  summable_of_sum_range_le (fun _ => by split_ifs <;> positivity) sum_inv_sq_range_le

private lemma tsum_inv_sq_le : (∑' g : ℕ, if g = 0 then (0 : ℝ) else 1 / (g : ℝ) ^ 2) ≤ 2 :=
  Real.tsum_le_of_sum_range_le (fun _ => by split_ifs <;> positivity) sum_inv_sq_range_le

private lemma tsum_inv_sq_tail_le (G : ℕ) (hG : 1 ≤ G) :
    (∑' g : ℕ, if G < g then (1 : ℝ) / (g : ℝ) ^ 2 else 0) ≤ 1 / G := by
  refine Real.tsum_le_of_sum_range_le (fun _ => by split_ifs <;> positivity) fun N => ?_
  rw [← sum_filter]
  exact le_trans (sum_le_sum_of_subset_of_nonneg
    (fun x hx => by simp only [mem_filter, mem_range, mem_Ioc] at hx ⊢; omega) (fun _ _ _ => by positivity))
    (sum_inv_sq_Ioc_le G N hG)

private structure OddPeriodic (Q : ℕ) (f : ℕ → ℤ) : Prop where
  hQ : 1 ≤ Q
  hper : ∀ n, f (n + Q) = f n
  h0 : f 0 = 0
  hodd : ∀ r, 0 < r → r < Q → f (Q - r) = -f r
  hbd : ∀ n, |f n| ≤ (Q : ℤ)

private lemma OddPeriodic.mod_eq {Q : ℕ} {f : ℕ → ℤ} (hf : OddPeriodic Q f) (n : ℕ) :
    f n = f (n % Q) := by
  have hm : ∀ q r, f (r + Q * q) = f r := fun q r => by
    induction q with | zero => simp | succ q ih => rw [Nat.mul_succ, ← add_assoc, hf.hper, ih]
  conv_lhs => rw [← Nat.mod_add_div n Q]
  exact hm _ _

private lemma OddPeriodic.sum_mul_eq_zero {Q : ℕ} {f : ℕ → ℤ} (hf : OddPeriodic Q f) (g : ℕ) :
    ∑ r ∈ range Q, f (g * r) = 0 := by
  have hQ := hf.hQ
  have hneg : ∀ r, 1 ≤ r → r ≤ Q - 1 → f (g * (Q - r)) = -f (g * r) := fun r hr1 hr2 => by
    have hsum : g * (Q - r) + g * r = g * Q := by rw [← mul_add, Nat.sub_add_cancel (by omega)]
    rw [hf.mod_eq (g * (Q - r)), hf.mod_eq (g * r)]
    by_cases hm : (g * r) % Q = 0
    · rcases Nat.dvd_of_mod_eq_zero hm with ⟨k, hk⟩
      have hdvd : Q ∣ g * (Q - r) := ⟨g - k, by
        have hle : k ≤ g := by nlinarith
        zify [hle, show r ≤ Q by omega] at hsum hk ⊢; linarith⟩
      rw [hm, Nat.mod_eq_zero_of_dvd hdvd, hf.h0, neg_zero]
    · have hlt := Nat.mod_lt (g * r) (by omega : 0 < Q)
      have hq := Nat.div_add_mod (g * r) Q
      have hg0 : 0 < g := Nat.pos_of_ne_zero fun hg => hm (by simp [hg])
      have heq : g * (Q - r) = (Q - (g * r) % Q) + Q * (g - (g * r / Q + 1)) := by
        have hltg : g * r < Q * g := by
          rw [mul_comm Q g]; exact Nat.mul_lt_mul_of_pos_left (by omega) hg0
        have hle : g * r / Q + 1 ≤ g := Nat.succ_le_of_lt (Nat.div_lt_of_lt_mul hltg)
        zify [hle, show r ≤ Q by omega, show (g * r) % Q ≤ Q by omega] at hsum hq ⊢; linarith
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega), hf.hodd _ (Nat.pos_of_ne_zero hm) hlt]
  rw [show range Q = insert 0 (Icc 1 (Q - 1)) by ext x; simp only [mem_range, mem_insert, mem_Icc]; omega,
      sum_insert (by simp), mul_zero, hf.h0, zero_add]
  have hrev : ∑ r ∈ Icc 1 (Q - 1), f (g * r) = ∑ r ∈ Icc 1 (Q - 1), f (g * (Q - r)) :=
    sum_bij (fun r _ => Q - r) (fun r hr => by simp only [mem_Icc] at hr ⊢; omega)
      (fun a ha b hb hab => by simp only [mem_Icc] at ha hb; omega)
      (fun b hb => ⟨Q - b, by simp only [mem_Icc] at hb ⊢; omega, by simp only [mem_Icc] at hb; omega⟩)
      (fun r hr => by congr 2; simp only [mem_Icc] at hr; omega)
  have hneg_s : ∑ r ∈ Icc 1 (Q - 1), f (g * (Q - r)) = -(∑ r ∈ Icc 1 (Q - 1), f (g * r)) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun r hr => hneg r (mem_Icc.mp hr).1 (mem_Icc.mp hr).2
  linarith

private lemma mod_inj_Ioc {a s M x y : ℕ} (hs : s ≤ M)
    (hx : x ∈ Ioc a (a + s)) (hy : y ∈ Ioc a (a + s)) (hxy : x % M = y % M) : x = y := by
  simp only [mem_Ioc] at hx hy; have hx' := Nat.div_add_mod x M; have hy' := Nat.div_add_mod y M
  have hdiv : x / M = y / M := by nlinarith
  rw [hdiv] at hx'; omega

private lemma mod_surj_Ioc {a M r : ℕ} (hr : r < M) : ∃ n ∈ Ioc a (a + M), n % M = r := by
  let n := a + 1 + ((r + M - (a + 1) % M) % M)
  have hlt := Nat.mod_lt (r + M - (a + 1) % M) (by omega : 0 < M)
  refine ⟨n, by simp only [mem_Ioc]; omega, ?_⟩
  have h1 := Nat.mod_lt (a + 1) (by omega : 0 < M); have hdiv := Nat.div_add_mod (a + 1) M
  have h3 : (a + 1) + (r + M - (a + 1) % M) = r + M * ((a + 1) / M + 1) := by
    have : M * ((a + 1) / M + 1) = M * ((a + 1) / M) + M := by ring
    omega
  dsimp only [n]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

private lemma OddPeriodic.abs_sum_Icc_le {Q : ℕ} {f : ℕ → ℤ} (hf : OddPeriodic Q f) (g T : ℕ) :
    |∑ n ∈ Icc 1 T, (f (g * n) : ℝ)| ≤ (Q : ℝ) ^ 2 := by
  have hQ := hf.hQ
  have hblock : ∀ a, ∑ n ∈ Ioc a (a + Q), f (g * n) = 0 := fun a => by
    rw [show ∑ n ∈ Ioc a (a + Q), f (g * n) = ∑ r ∈ range Q, f (g * r) from
      sum_bij (fun n _ => n % Q) (fun _ _ => mem_range.mpr (Nat.mod_lt _ (by omega)))
        (fun _ hx _ hy => mod_inj_Ioc le_rfl hx hy)
        (fun r hr => let ⟨n, hn, hm⟩ := mod_surj_Ioc (a := a) (mem_range.mp hr); ⟨n, hn, hm⟩)
        (fun n _ => by rw [hf.mod_eq (g * n), hf.mod_eq (g * (n % Q)), Nat.mul_mod_mod]),
      hf.sum_mul_eq_zero g]
  have hred : ∀ q s, ∑ n ∈ Icc 1 (s + q * Q), f (g * n) = ∑ n ∈ Icc 1 s, f (g * n) := fun q s => by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show Icc 1 (s + (q + 1) * Q) = Icc 1 (s + q * Q) ∪ Ioc (s + q * Q) (s + q * Q + Q) by
            rw [add_mul, one_mul]; ext x; simp only [mem_Icc, mem_union, mem_Ioc]; omega,
          sum_union (disjoint_left.mpr fun x h1 h2 => by simp only [mem_Icc, mem_Ioc] at h1 h2; omega),
          hblock, add_zero, ih]
  have hcast : (∑ n ∈ Icc 1 T, (f (g * n) : ℝ)) = ∑ n ∈ Icc 1 (T % Q), (f (g * n) : ℝ) := by
    rw [← Int.cast_sum, ← Int.cast_sum]; congr 1
    conv_lhs => rw [← Nat.mod_add_div T Q, mul_comm Q (T / Q)]
    exact hred _ _
  rw [hcast]
  calc |∑ n ∈ Icc 1 (T % Q), (f (g * n) : ℝ)|
      ≤ ∑ n ∈ Icc 1 (T % Q), |(f (g * n) : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Icc 1 (T % Q), (Q : ℝ) := sum_le_sum fun n _ => by exact_mod_cast hf.hbd (g * n)
    _ = ((T % Q : ℕ) : ℝ) * Q := by simp
    _ ≤ (Q : ℝ) * Q := by gcongr; exact_mod_cast (Nat.mod_lt T (by omega)).le
    _ = (Q : ℝ) ^ 2 := by ring

private lemma sum_mul_eq_parts {f : ℕ → ℤ} (g T₁ T₂ : ℕ) (hT : T₁ < T₂) (w : ℕ → ℝ) :
    let S : ℕ → ℝ := fun k => ∑ n ∈ Icc 1 k, (f (g * n) : ℝ)
    ∑ n ∈ Ioc T₁ T₂, (f (g * n) : ℝ) * w n =
      S T₂ * w T₂ - S T₁ * w (T₁ + 1) + ∑ n ∈ Ioc T₁ (T₂ - 1), S n * (w n - w (n + 1)) := by
  intro S
  have hparts : ∀ a k, ∑ n ∈ Ioc a (a + 1 + k), (S n - S (n - 1)) * w n =
      S (a + 1 + k) * w (a + 1 + k) - S a * w (a + 1) +
        ∑ n ∈ Ioc a (a + 1 + k - 1), S n * (w n - w (n + 1)) := fun a k => by
    induction k with
    | zero =>
      rw [show Ioc a (a + 1 + 0) = {a + 1} by ext x; simp only [mem_Ioc, mem_singleton]; omega]
      simp; ring
    | succ k ih =>
      rw [show Ioc a (a + 1 + (k + 1)) = insert (a + 1 + k + 1) (Ioc a (a + 1 + k)) by
            ext x; simp only [mem_Ioc, mem_insert]; omega,
          sum_insert (by simp), ih,
          show Ioc a (a + 1 + (k + 1) - 1) = insert (a + 1 + k) (Ioc a (a + 1 + k - 1)) by
            ext x; simp only [mem_Ioc, mem_insert]; omega,
          sum_insert (by simp), show a + 1 + k + 1 - 1 = a + 1 + k by omega]; ring
  have hstep : ∀ n ∈ Ioc T₁ T₂, (f (g * n) : ℝ) * w n = (S n - S (n - 1)) * w n := fun n hn => by
    have hn1 : 1 ≤ n := by simp only [mem_Ioc] at hn; omega
    have hIcc : Icc 1 n = insert n (Icc 1 (n - 1)) := by ext x; simp only [mem_Icc, mem_insert]; omega
    dsimp only [S]; rw [hIcc, sum_insert (by simp only [mem_Icc]; omega)]; ring
  rw [sum_congr rfl hstep]
  obtain ⟨k, rfl⟩ : ∃ k, T₂ = T₁ + 1 + k := ⟨T₂ - T₁ - 1, by omega⟩
  exact hparts T₁ k

private lemma OddPeriodic.abs_sum_mul_Ioc_le {Q : ℕ} {f : ℕ → ℤ} (hf : OddPeriodic Q f)
    (g T₁ T₂ : ℕ) : |∑ n ∈ Ioc T₁ T₂, (f (g * n) : ℝ) * n| ≤ 2 * (Q : ℝ) ^ 2 * T₂ := by
  by_cases hT : T₁ < T₂
  · let S : ℕ → ℝ := fun k => ∑ n ∈ Icc 1 k, (f (g * n) : ℝ)
    have hS : ∀ k, |S k| ≤ (Q : ℝ) ^ 2 := hf.abs_sum_Icc_le g
    rw [sum_mul_eq_parts g T₁ T₂ hT (fun n => (n : ℝ))]
    have hmid : |∑ n ∈ Ioc T₁ (T₂ - 1), S n * ((n : ℝ) - ((n + 1 : ℕ) : ℝ))| ≤
        ((T₂ - 1 - T₁ : ℕ) : ℝ) * (Q : ℝ) ^ 2 := by
      refine le_trans (abs_sum_le_sum_abs _ _)
        (le_trans (sum_le_sum (g := fun _ => (Q : ℝ) ^ 2) fun n _ => ?_) ?_)
      · rw [show ((n : ℝ) - ((n + 1 : ℕ) : ℝ)) = -1 by push_cast; ring, mul_neg_one, abs_neg]; exact hS n
      · simp [Nat.card_Ioc]
    have h1 : |S T₂ * T₂| ≤ (Q : ℝ) ^ 2 * T₂ := by
      rw [abs_mul, abs_of_nonneg (a := (T₂ : ℝ)) (Nat.cast_nonneg _)]; gcongr; exact hS T₂
    have h2 : |S T₁ * ((T₁ + 1 : ℕ) : ℝ)| ≤ (Q : ℝ) ^ 2 * ((T₁ + 1 : ℕ) : ℝ) := by
      rw [abs_mul, abs_of_nonneg (a := ((T₁ + 1 : ℕ) : ℝ)) (Nat.cast_nonneg _)]; gcongr; exact hS T₁
    have hnat : ((T₁ + 1 : ℕ) : ℝ) + ((T₂ - 1 - T₁ : ℕ) : ℝ) = T₂ := by
      exact_mod_cast (show T₁ + 1 + (T₂ - 1 - T₁) = T₂ by omega)
    have t1 := abs_add_le (S T₂ * T₂ - S T₁ * ((T₁ + 1 : ℕ) : ℝ))
      (∑ n ∈ Ioc T₁ (T₂ - 1), S n * ((n : ℝ) - ((n + 1 : ℕ) : ℝ)))
    have t2 := abs_sub (S T₂ * T₂) (S T₁ * ((T₁ + 1 : ℕ) : ℝ))
    dsimp only [S] at t1 t2 h1 h2 hmid ⊢; nlinarith
  · rw [show Ioc T₁ T₂ = ∅ by ext x; simp; omega, sum_empty, abs_zero]; positivity

private lemma OddPeriodic.abs_sum_div_Ioc_le {Q : ℕ} {f : ℕ → ℤ} (hf : OddPeriodic Q f)
    (g T₁ T₂ : ℕ) (hT₁ : 1 ≤ T₁) :
    |∑ n ∈ Ioc T₁ T₂, (f (g * n) : ℝ) / n| ≤ 2 * (Q : ℝ) ^ 2 / T₁ := by
  by_cases hT : T₁ < T₂
  · let S : ℕ → ℝ := fun k => ∑ n ∈ Icc 1 k, (f (g * n) : ℝ)
    have hS : ∀ k, |S k| ≤ (Q : ℝ) ^ 2 := hf.abs_sum_Icc_le g
    rw [sum_congr rfl fun _ _ => (mul_one_div _ _).symm, sum_mul_eq_parts g T₁ T₂ hT (fun n => 1 / (n : ℝ))]
    have htele : ∑ n ∈ Ioc T₁ (T₂ - 1), (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) =
        1 / ((T₁ + 1 : ℕ) : ℝ) - 1 / T₂ := by
      rw [show T₂ - 1 = T₁ + (T₂ - 1 - T₁) by omega, sum_tele_inv]
      split_ifs with hk
      · rw [show T₁ + 1 = T₂ by omega, sub_self]
      · rw [show T₁ + (T₂ - 1 - T₁) + 1 = T₂ by omega]
    have hmid : |∑ n ∈ Ioc T₁ (T₂ - 1), S n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))| ≤
        (Q : ℝ) ^ 2 * (1 / ((T₁ + 1 : ℕ) : ℝ) - 1 / T₂) := by
      refine le_trans (abs_sum_le_sum_abs _ _) (le_trans (sum_le_sum fun n hn => ?_) (by rw [← mul_sum, htele]))
      have hn1 : 1 ≤ n := by simp only [mem_Ioc] at hn; omega
      have hnn : (0 : ℝ) ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) :=
        sub_nonneg.mpr (by gcongr; exact_mod_cast Nat.le_succ n)
      rw [abs_mul, abs_of_nonneg hnn]; gcongr; exact hS n
    have h1 : |S T₂ * (1 / (T₂ : ℝ))| ≤ (Q : ℝ) ^ 2 * (1 / T₂) := by
      rw [abs_mul, abs_of_nonneg (a := (1 : ℝ) / T₂) (by positivity)]; gcongr; exact hS T₂
    have h2 : |S T₁ * (1 / ((T₁ + 1 : ℕ) : ℝ))| ≤ (Q : ℝ) ^ 2 * (1 / ((T₁ + 1 : ℕ) : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (a := (1 : ℝ) / ((T₁ + 1 : ℕ) : ℝ)) (by positivity)]; gcongr; exact hS T₁
    have h3 : (1 : ℝ) / ((T₁ + 1 : ℕ) : ℝ) ≤ 1 / T₁ := by gcongr; exact_mod_cast Nat.le_succ T₁
    have t1 := abs_add_le (S T₂ * (1 / (T₂ : ℝ)) - S T₁ * (1 / ((T₁ + 1 : ℕ) : ℝ)))
      (∑ n ∈ Ioc T₁ (T₂ - 1), S n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)))
    have t2 := abs_sub (S T₂ * (1 / (T₂ : ℝ))) (S T₁ * (1 / ((T₁ + 1 : ℕ) : ℝ)))
    have hQ2 : (0 : ℝ) ≤ (Q : ℝ) ^ 2 := sq_nonneg _
    have hdiv : 2 * (Q : ℝ) ^ 2 * (1 / (T₁ : ℝ)) = 2 * (Q : ℝ) ^ 2 / T₁ := by ring
    dsimp only [S] at t1 t2 h1 h2 hmid ⊢
    nlinarith only [t1, t2, h1, h2, hmid, h3, hQ2, hdiv]
  · rw [show Ioc T₁ T₂ = ∅ by ext x; simp; omega, sum_empty, abs_zero]; positivity

private lemma OddPeriodic.abs_sum_div_Icc_le {Q : ℕ} {f : ℕ → ℤ} (hf : OddPeriodic Q f) (g T : ℕ) :
    |∑ n ∈ Icc 1 T, (f (g * n) : ℝ) / n| ≤ 3 * (Q : ℝ) ^ 2 := by
  by_cases hT : 1 ≤ T
  · rw [show Icc 1 T = insert 1 (Ioc 1 T) by ext x; simp only [mem_Icc, mem_insert, mem_Ioc]; omega,
        sum_insert (by simp)]
    have h1 : |(f (g * 1) : ℝ) / ((1 : ℕ) : ℝ)| ≤ (Q : ℝ) ^ 2 := by
      simp only [Nat.cast_one, div_one]
      have hb : |(f (g * 1) : ℝ)| ≤ Q := by exact_mod_cast hf.hbd (g * 1)
      have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hf.hQ
      nlinarith
    have h2 := hf.abs_sum_div_Ioc_le g 1 T le_rfl; simp only [Nat.cast_one, div_one] at h2
    linarith [abs_add_le ((f (g * 1) : ℝ) / ((1 : ℕ) : ℝ)) (∑ n ∈ Ioc 1 T, (f (g * n) : ℝ) / n)]
  · obtain rfl : T = 0 := by omega
    simp

private lemma OddPeriodic.tendsto_Lseries {Q : ℕ} {f : ℕ → ℤ} (hf : OddPeriodic Q f) (g : ℕ) :
    Tendsto (fun T : ℕ => ∑ n ∈ Icc 1 T, (f (g * n) : ℝ) / n) atTop (𝓝 (Lseries f g)) := by
  let s : ℕ → ℝ := fun T => ∑ n ∈ Icc 1 T, (f (g * n) : ℝ) / n
  have hdiff : ∀ a b, 1 ≤ a → a ≤ b → |s b - s a| ≤ 2 * (Q : ℝ) ^ 2 / a := fun a b ha hab => by
    have hsub : s b - s a = ∑ n ∈ Ioc a b, (f (g * n) : ℝ) / n := by
      dsimp only [s]
      rw [show Icc 1 b = Icc 1 a ∪ Ioc a b by ext x; simp only [mem_Icc, mem_union, mem_Ioc]; omega,
          sum_union (disjoint_left.mpr fun x h1 h2 => by simp only [mem_Icc, mem_Ioc] at h1 h2; omega),
          add_sub_cancel_left]
    rw [hsub]; exact hf.abs_sum_div_Ioc_le g a b ha
  have hcauchy : CauchySeq s := Metric.cauchySeq_iff.mpr fun ε hε => by
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * (Q : ℝ) ^ 2 / ε)
    refine ⟨max 1 N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have hN_lt : 2 * (Q : ℝ) ^ 2 / ((max 1 N : ℕ) : ℝ) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have hle : (N : ℝ) ≤ ((max 1 N : ℕ) : ℝ) := by exact_mod_cast le_max_right 1 N
      have h1 := (div_lt_iff₀ hε).mp hN
      nlinarith
    rcases le_total m n with hmn | hnm
    · rw [abs_sub_comm]
      exact lt_of_le_of_lt (le_trans (hdiff m n (le_trans (le_max_left _ _) hm) hmn) (by gcongr)) hN_lt
    · exact lt_of_le_of_lt (le_trans (hdiff n m (le_trans (le_max_left _ _) hn) hnm) (by gcongr)) hN_lt
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  rwa [show Lseries f g = L from hL.limUnder_eq]

private lemma OddPeriodic.abs_Lseries_le {Q : ℕ} {f : ℕ → ℤ} (hf : OddPeriodic Q f) (g : ℕ) :
    |Lseries f g| ≤ 3 * (Q : ℝ) ^ 2 :=
  le_of_tendsto (hf.tendsto_Lseries g).abs (Eventually.of_forall (hf.abs_sum_div_Icc_le g))

private lemma OddPeriodic.abs_partial_sub_Lseries_le {Q : ℕ} {f : ℕ → ℤ} (hf : OddPeriodic Q f)
    (g T : ℕ) (hT : 1 ≤ T) :
    |(∑ n ∈ Icc 1 T, (f (g * n) : ℝ) / n) - Lseries f g| ≤ 2 * (Q : ℝ) ^ 2 / T := by
  refine le_of_tendsto ((tendsto_const_nhds.sub (hf.tendsto_Lseries g)).abs) ?_
  filter_upwards [eventually_ge_atTop T] with T₂ hT₂
  rw [abs_sub_comm,
      show Icc 1 T₂ = Icc 1 T ∪ Ioc T T₂ by ext x; simp only [mem_Icc, mem_union, mem_Ioc]; omega,
      sum_union (disjoint_left.mpr fun x h1 h2 => by simp only [mem_Icc, mem_Ioc] at h1 h2; omega),
      add_sub_cancel_left]
  exact hf.abs_sum_div_Ioc_le g T T₂ hT

private lemma OddPeriodic.abs_sum_convex_mul_le {Q : ℕ} {f : ℕ → ℤ} (hf : OddPeriodic Q f)
    (g M : ℕ) (S : Finset ℕ) (hsub : ∀ x ∈ S, 1 ≤ x ∧ x ≤ M)
    (hconv : ∀ a ∈ S, ∀ c ∈ S, ∀ x, a ≤ x → x ≤ c → x ∈ S) :
    |∑ n ∈ S, (f (g * n) : ℝ) * n| ≤ 2 * (Q : ℝ) ^ 2 * M := by
  by_cases hne : S.Nonempty
  · let a := S.min' hne; let c := S.max' hne
    have ha := S.min'_mem hne; have hc := S.max'_mem hne
    have ha1 := (hsub a ha).1; have hcM := (hsub c hc).2
    rw [show S = Ioc (a - 1) c by
      ext x; simp only [mem_Ioc]
      exact ⟨fun hx => ⟨by have := S.min'_le x hx; omega, S.le_max' x hx⟩,
             fun ⟨h1, h2⟩ => hconv a ha c hc x (by omega) h2⟩]
    exact le_trans (hf.abs_sum_mul_Ioc_le g (a - 1) c) (by gcongr)
  · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty, abs_zero]; positivity

private lemma sum_coprime_eq_sum_moebius (D₁ D₂ M : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P]
    (F : ℕ → ℕ → ℝ) (hM : ∀ p ∈ (Icc 1 D₁ ×ˢ Icc 1 D₂).filter P, p.1.gcd p.2 ≤ M) :
    ∑ p ∈ (Icc 1 D₁ ×ˢ Icc 1 D₂).filter P, (if p.1.gcd p.2 = 1 then F p.1 p.2 else 0) =
      ∑ g ∈ Icc 1 M, ((μ g : ℤ) : ℝ) *
        ∑ q ∈ (Icc 1 (D₁ / g) ×ˢ Icc 1 (D₂ / g)).filter (fun q => P (g * q.1, g * q.2)),
          F (g * q.1) (g * q.2) := by
  let S := (Icc 1 D₁ ×ˢ Icc 1 D₂).filter P
  have hind : ∀ n : ℕ, (if n = 1 then (1 : ℝ) else 0) = ∑ g ∈ n.divisors, ((μ g : ℤ) : ℝ) := fun n => by
    have h := congr_arg (fun G : ArithmeticFunction ℤ => G n) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
    have hc : ((∑ g ∈ n.divisors, μ g : ℤ) : ℝ) = ((if n = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) := by exact_mod_cast h
    rw [Int.cast_sum] at hc; rw [hc]; split_ifs <;> simp
  have hs1 : ∑ p ∈ S, (if p.1.gcd p.2 = 1 then F p.1 p.2 else 0) =
      ∑ p ∈ S, ∑ g ∈ Icc 1 M, if g ∣ p.1 ∧ g ∣ p.2 then ((μ g : ℤ) : ℝ) * F p.1 p.2 else 0 :=
    sum_congr rfl fun p hp => by
      have hp1 : 1 ≤ p.1 := (mem_Icc.mp (mem_product.mp (mem_filter.mp hp).1).1).1
      have hgp : 0 < p.1.gcd p.2 := Nat.gcd_pos_of_pos_left p.2 (by omega)
      rw [show (if p.1.gcd p.2 = 1 then F p.1 p.2 else 0) =
            (if p.1.gcd p.2 = 1 then (1 : ℝ) else 0) * F p.1 p.2 by split_ifs <;> ring,
          hind, sum_mul, ← sum_filter]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext g; simp only [Nat.mem_divisors, mem_filter, mem_Icc, Nat.dvd_gcd_iff]
      exact ⟨fun ⟨⟨h1, h2⟩, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos h1 (by omega),
                le_trans (Nat.le_of_dvd hgp (Nat.dvd_gcd h1 h2)) (hM p hp)⟩, h1, h2⟩,
             fun ⟨_, h1, h2⟩ => ⟨⟨h1, h2⟩, hgp.ne'⟩⟩
  rw [hs1, sum_comm]
  refine sum_congr rfl fun g hg => ?_
  have hg1 : 1 ≤ g := (mem_Icc.mp hg).1
  rw [← sum_filter, mul_sum]
  refine sum_bij (fun p _ => (p.1 / g, p.2 / g)) ?_ ?_ ?_ ?_
  · intro p hp; simp only [S, mem_filter, mem_product, mem_Icc] at hp ⊢
    rcases hp with ⟨⟨⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩, hP⟩, hd1, hd2⟩
    exact ⟨⟨⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd1) (by omega), Nat.div_le_div_right h1u⟩,
            ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd2) (by omega), Nat.div_le_div_right h2u⟩⟩,
           by simpa [Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2] using hP⟩
  · intro a ha b hb hab; simp only [mem_filter] at ha hb; rcases Prod.mk.inj hab with ⟨h1, h2⟩
    exact Prod.ext (by rw [← Nat.mul_div_cancel' ha.2.1, ← Nat.mul_div_cancel' hb.2.1, h1])
      (by rw [← Nat.mul_div_cancel' ha.2.2, ← Nat.mul_div_cancel' hb.2.2, h2])
  · intro q hq; simp only [mem_filter, mem_product, mem_Icc] at hq
    rcases hq with ⟨⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩, hP⟩
    exact ⟨(g * q.1, g * q.2), by
      simp only [S, mem_filter, mem_product, mem_Icc]
      exact ⟨⟨⟨⟨by nlinarith, le_trans (Nat.mul_le_mul_left g h1u) (Nat.mul_div_le D₁ g)⟩,
               ⟨by nlinarith, le_trans (Nat.mul_le_mul_left g h2u) (Nat.mul_div_le D₂ g)⟩⟩, hP⟩,
             dvd_mul_right g q.1, dvd_mul_right g q.2⟩,
      Prod.ext (Nat.mul_div_cancel_left q.1 (by omega)) (Nat.mul_div_cancel_left q.2 (by omega))⟩
  · intro p hp; simp only [mem_filter] at hp; rw [Nat.mul_div_cancel' hp.2.1, Nat.mul_div_cancel' hp.2.2]

end Helpers

/-! ## Section 2: Weight Properties & `abs_mainCoeff_le` -/

private lemma chi4_zero : chi4 0 = 0 := by simp [chi4]
private lemma chi4_even {n : ℕ} (hn : Even n) : chi4 n = 0 := by rcases hn with ⟨k, rfl⟩; simp only [chi4]; split_ifs <;> omega
private lemma abs_chi4_le_one (n : ℕ) : |chi4 n| ≤ 1 := by simp only [chi4]; split_ifs <;> norm_num

private lemma chi4_add_of_dvd_four {Q : ℕ} (hQ4 : 4 ∣ Q) (d : ℕ) : chi4 (d + Q) = chi4 d := by
  rcases hQ4 with ⟨k, rfl⟩; simp only [chi4, show (d + 4 * k) % 4 = d % 4 by omega]

private lemma chi4_sub_of_dvd_four {Q : ℕ} (hQ4 : 4 ∣ Q) {r : ℕ} (hr : r ≤ Q) : chi4 (Q - r) = -chi4 r := by
  rcases hQ4 with ⟨k, rfl⟩; simp only [chi4, show (4 * k - r) % 4 = (4 - r % 4) % 4 by omega]
  have : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  rcases this with h | h | h | h <;> simp [h]

private lemma gcd_sub_self_right {Q r : ℕ} (hr : r ≤ Q) : (Q - r).gcd Q = r.gcd Q := by
  have h1 : (Q - r).gcd Q ∣ r := by
    have := Nat.dvd_sub (Nat.gcd_dvd_right (Q - r) Q) (Nat.gcd_dvd_left (Q - r) Q)
    rwa [Nat.sub_sub_self hr] at this
  exact Nat.dvd_antisymm (Nat.dvd_gcd h1 (Nat.gcd_dvd_right _ _))
    (Nat.dvd_gcd (Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))

private lemma abs_gcd_weight_le {Q : ℕ} (hQ : 1 ≤ Q) (P : ℕ → Prop) [DecidablePred P] (d : ℕ) :
    |if P (d.gcd Q) then chi4 d * (d.gcd Q : ℤ) else 0| ≤ (Q : ℤ) := by
  split_ifs
  · rw [abs_mul, abs_of_nonneg (a := (d.gcd Q : ℤ)) (Nat.cast_nonneg _)]
    have h1 := abs_chi4_le_one d
    have h2 : (d.gcd Q : ℤ) ≤ Q := by exact_mod_cast Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right d Q)
    nlinarith [Nat.cast_nonneg (α := ℤ) (d.gcd Q)]
  · simp

private lemma gcd_weight_oddPeriodic {Q : ℕ} (hQ : 1 ≤ Q) (hQ4 : 4 ∣ Q)
    (P : ℕ → Prop) [DecidablePred P] :
    OddPeriodic Q (fun d => if P (d.gcd Q) then chi4 d * (d.gcd Q : ℤ) else 0) where
  hQ := hQ
  hper d := by simp only [Nat.gcd_add_self_left, chi4_add_of_dvd_four hQ4]
  h0 := by simp [chi4_zero]
  hodd r _ hr := by simp only [gcd_sub_self_right hr.le, chi4_sub_of_dvd_four hQ4 hr.le]; split_ifs <;> ring
  hbd := abs_gcd_weight_le hQ P

private lemma alphaW_oddPeriodic {Q : ℕ} (hQ : 1 ≤ Q) (hQ4 : 4 ∣ Q) (b : ℕ) :
    OddPeriodic Q (alphaW Q b) := gcd_weight_oddPeriodic hQ hQ4 (· ∣ b)

private lemma betaW_oddPeriodic {Q : ℕ} (hQ : 1 ≤ Q) (hQ4 : 4 ∣ Q) (A : ℕ) (σ : ℤ) (b : ℕ) :
    OddPeriodic Q (betaW A σ Q b) := gcd_weight_oddPeriodic hQ hQ4 (fun g => (g : ℤ) ∣ (A * b : ℤ) + σ)

lemma alphaW_periodic {Q : ℕ} (hQ4 : 4 ∣ Q) (b d : ℕ) : alphaW Q b (d + Q) = alphaW Q b d := by
  simp only [alphaW, Nat.gcd_add_self_left, chi4_add_of_dvd_four hQ4]
lemma alphaW_zero (Q b : ℕ) : alphaW Q b 0 = 0 := by simp [alphaW, chi4_zero]
lemma alphaW_odd {Q : ℕ} (hQ4 : 4 ∣ Q) (b : ℕ) {r : ℕ} (hr : r ≤ Q) :
    alphaW Q b (Q - r) = -alphaW Q b r := by
  simp only [alphaW, gcd_sub_self_right hr, chi4_sub_of_dvd_four hQ4 hr]; split_ifs <;> ring
lemma alphaW_even (Q b : ℕ) {d : ℕ} (hd : Even d) : alphaW Q b d = 0 := by simp [alphaW, chi4_even hd]
lemma abs_alphaW_le {Q : ℕ} (hQ : 1 ≤ Q) (b d : ℕ) : |alphaW Q b d| ≤ (Q : ℤ) :=
  abs_gcd_weight_le hQ (· ∣ b) d
lemma sum_alphaW_mul_eq_zero {Q : ℕ} (hQ : 1 ≤ Q) (hQ4 : 4 ∣ Q) (b g : ℕ) :
    ∑ r ∈ range Q, alphaW Q b (g * r) = 0 := (alphaW_oddPeriodic hQ hQ4 b).sum_mul_eq_zero g

lemma betaW_periodic {Q : ℕ} (hQ4 : 4 ∣ Q) (A : ℕ) (σ : ℤ) (b d : ℕ) :
    betaW A σ Q b (d + Q) = betaW A σ Q b d := by
  simp only [betaW, Nat.gcd_add_self_left, chi4_add_of_dvd_four hQ4]
lemma betaW_zero (A : ℕ) (σ : ℤ) (Q b : ℕ) : betaW A σ Q b 0 = 0 := by simp [betaW, chi4_zero]
lemma betaW_odd {Q : ℕ} (hQ4 : 4 ∣ Q) (A : ℕ) (σ : ℤ) (b : ℕ) {r : ℕ} (hr : r ≤ Q) :
    betaW A σ Q b (Q - r) = -betaW A σ Q b r := by
  simp only [betaW, gcd_sub_self_right hr, chi4_sub_of_dvd_four hQ4 hr]; split_ifs <;> ring
lemma betaW_even (A : ℕ) (σ : ℤ) (Q b : ℕ) {d : ℕ} (hd : Even d) : betaW A σ Q b d = 0 := by
  simp [betaW, chi4_even hd]
lemma abs_betaW_le {Q : ℕ} (hQ : 1 ≤ Q) (A : ℕ) (σ : ℤ) (b d : ℕ) : |betaW A σ Q b d| ≤ (Q : ℤ) :=
  abs_gcd_weight_le hQ (fun g => (g : ℤ) ∣ (A * b : ℤ) + σ) d
lemma sum_betaW_mul_eq_zero {Q : ℕ} (hQ : 1 ≤ Q) (hQ4 : 4 ∣ Q) (A : ℕ) (σ : ℤ) (b g : ℕ) :
    ∑ r ∈ range Q, betaW A σ Q b (g * r) = 0 := (betaW_oddPeriodic hQ hQ4 A σ b).sum_mul_eq_zero g

private lemma abs_moebius_real_le (g : ℕ) : |((μ g : ℤ) : ℝ)| ≤ 1 := by
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := g))

private lemma mainTerm_norm_le {Q : ℕ} (hQ : 1 ≤ Q) (hQ4 : 4 ∣ Q) (A : ℕ) (σ : ℤ) (b g : ℕ) :
    ‖if g = 0 then (0 : ℝ) else
        ((μ g : ℤ) : ℝ) / (g : ℝ) ^ 2 * Lseries (alphaW Q b) g * Lseries (betaW A σ Q b) g‖ ≤
      9 * (Q : ℝ) ^ 4 * (if g = 0 then (0 : ℝ) else 1 / (g : ℝ) ^ 2) := by
  rw [Real.norm_eq_abs]; split_ifs with hg
  · simp
  · rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (a := (g : ℝ) ^ 2) (sq_nonneg _)]
    have h1 : |((μ g : ℤ) : ℝ)| / (g : ℝ) ^ 2 ≤ 1 / (g : ℝ) ^ 2 := by gcongr; exact abs_moebius_real_le g
    have h2 : |Lseries (alphaW Q b) g| * |Lseries (betaW A σ Q b) g| ≤ 9 * (Q : ℝ) ^ 4 := by
      have := mul_le_mul ((alphaW_oddPeriodic hQ hQ4 b).abs_Lseries_le g)
        ((betaW_oddPeriodic hQ hQ4 A σ b).abs_Lseries_le g) (abs_nonneg _) (by positivity)
      linarith
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith [show |((μ g : ℤ) : ℝ)| / (g : ℝ) ^ 2 * |Lseries (alphaW Q b) g| * |Lseries (betaW A σ Q b) g| =
      (|((μ g : ℤ) : ℝ)| / (g : ℝ) ^ 2) * (|Lseries (alphaW Q b) g| * |Lseries (betaW A σ Q b) g|) by ring,
      show 1 / (g : ℝ) ^ 2 * (9 * (Q : ℝ) ^ 4) = 9 * (Q : ℝ) ^ 4 * (1 / (g : ℝ) ^ 2) by ring]

private lemma summable_mainSeries {Q : ℕ} (hQ : 1 ≤ Q) (hQ4 : 4 ∣ Q) (A : ℕ) (σ : ℤ) (b : ℕ) :
    Summable (fun g : ℕ => if g = 0 then (0 : ℝ) else
      ((μ g : ℤ) : ℝ) / (g : ℝ) ^ 2 * Lseries (alphaW Q b) g * Lseries (betaW A σ Q b) g) :=
  Summable.of_norm_bounded (summable_inv_sq.mul_left _) (mainTerm_norm_le hQ hQ4 A σ b)

private lemma abs_tsum_mainSeries_le {Q : ℕ} (hQ : 1 ≤ Q) (hQ4 : 4 ∣ Q) (A : ℕ) (σ : ℤ) (b : ℕ) :
    |∑' g : ℕ, if g = 0 then (0 : ℝ) else
        ((μ g : ℤ) : ℝ) / (g : ℝ) ^ 2 * Lseries (alphaW Q b) g * Lseries (betaW A σ Q b) g| ≤
      18 * (Q : ℝ) ^ 4 := by
  have hsn := (summable_mainSeries hQ hQ4 A σ b).norm
  calc |∑' g : ℕ, _| = ‖∑' g : ℕ, _‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' g : ℕ, ‖_‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' g : ℕ, 9 * (Q : ℝ) ^ 4 * (if g = 0 then (0 : ℝ) else 1 / (g : ℝ) ^ 2) :=
        hsn.tsum_le_tsum (mainTerm_norm_le hQ hQ4 A σ b) (summable_inv_sq.mul_left _)
    _ = 9 * (Q : ℝ) ^ 4 * ∑' g : ℕ, (if g = 0 then (0 : ℝ) else 1 / (g : ℝ) ^ 2) := tsum_mul_left
    _ ≤ 9 * (Q : ℝ) ^ 4 * 2 := by gcongr; exact tsum_inv_sq_le
    _ = 18 * (Q : ℝ) ^ 4 := by ring

theorem abs_mainCoeff_le :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ A σ Q b, 2 ≤ A → (σ = 1 ∨ σ = -1) → 1 ≤ Q → 4 ∣ Q →
        |mainCoeff A σ Q b| ≤ C₀ * (Q : ℝ) ^ 4 / (A : ℝ) := by
  refine ⟨1152, by norm_num, fun A σ Q b hA _ hQ hQ4 => ?_⟩
  rw [mainCoeff, abs_mul, abs_of_nonneg (a := 64 / ((Q : ℝ) * A)) (by positivity)]
  have hQ34 : (Q : ℝ) ^ 3 ≤ (Q : ℝ) ^ 4 := pow_le_pow_right₀ (by exact_mod_cast hQ) (by norm_num)
  calc 64 / ((Q : ℝ) * A) * |∑' g : ℕ, _|
      ≤ 64 / ((Q : ℝ) * A) * (18 * (Q : ℝ) ^ 4) := by gcongr; exact abs_tsum_mainSeries_le hQ hQ4 A σ b
    _ = 1152 * (Q : ℝ) ^ 3 / A := by
        have : (Q : ℝ) ≠ 0 := by positivity
        field_simp; ring
    _ ≤ 1152 * (Q : ℝ) ^ 4 / A := by gcongr

/-! ## Section 3: Congruence Resolution & `countE1` Approximation -/

section Congruence

private lemma card_Ioc_filter_mod (L U M r₀ : ℕ) (hLU : L ≤ U) (hM : 1 ≤ M) (hr : r₀ < M) :
    |(((Ioc L U).filter (fun e => e % M = r₀)).card : ℝ) - ((U : ℝ) - L) / M| ≤ 1 := by
  have hblock : ∀ a, ((Ioc a (a + M)).filter (fun e => e % M = r₀)).card = 1 := fun a => by
    obtain ⟨e₀, he₀, hm⟩ := mod_surj_Ioc (a := a) hr
    exact card_eq_one.mpr ⟨e₀, eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨he₀, hm⟩, fun x hx =>
      mod_inj_Ioc le_rfl (mem_filter.mp hx).1 he₀ ((mem_filter.mp hx).2.trans hm.symm)⟩⟩
  have htail : ∀ a s, s ≤ M → ((Ioc a (a + s)).filter (fun e => e % M = r₀)).card ≤ 1 :=
    fun a s hs => card_le_one.mpr fun _ hx _ hy =>
      mod_inj_Ioc hs (mem_filter.mp hx).1 (mem_filter.mp hy).1 ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have hmul : ∀ q, ((Ioc L (L + q * M)).filter (fun e => e % M = r₀)).card = q := fun q => by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show Ioc L (L + (q + 1) * M) = Ioc L (L + q * M) ∪ Ioc (L + q * M) (L + q * M + M) by
            rw [add_mul, one_mul]; ext x; simp only [mem_Ioc, mem_union]; omega,
          filter_union, card_union_of_disjoint (disjoint_left.mpr fun x h1 h2 => by
            simp only [mem_filter, mem_Ioc] at h1 h2; omega), ih, hblock]
  let q := (U - L) / M; let s := (U - L) % M
  have hUL : U = L + q * M + s := by have := Nat.div_add_mod (U - L) M; rw [mul_comm] at this; dsimp only [q, s]; omega
  have hs := Nat.mod_lt (U - L) (by omega : 0 < M)
  have hcard : ((Ioc L U).filter (fun e => e % M = r₀)).card =
      q + ((Ioc (L + q * M) (L + q * M + s)).filter (fun e => e % M = r₀)).card := by
    rw [show Ioc L U = Ioc L (L + q * M) ∪ Ioc (L + q * M) (L + q * M + s) by
          ext x; simp only [mem_Ioc, mem_union]; omega,
        filter_union, card_union_of_disjoint (disjoint_left.mpr fun x h1 h2 => by
          simp only [mem_filter, mem_Ioc] at h1 h2; omega), hmul]
  have hlo : (q : ℝ) ≤ (((Ioc L U).filter (fun e => e % M = r₀)).card : ℝ) := by
    rw [hcard]; push_cast
    linarith [Nat.cast_nonneg (α := ℝ) ((Ioc (L + q * M) (L + q * M + s)).filter (fun e => e % M = r₀)).card]
  have hhi : (((Ioc L U).filter (fun e => e % M = r₀)).card : ℝ) ≤ (q : ℝ) + 1 := by
    rw [hcard]; push_cast
    linarith [show (((Ioc (L + q * M) (L + q * M + s)).filter (fun e => e % M = r₀)).card : ℝ) ≤ 1 by
      exact_mod_cast htail (L + q * M) s hs.le]
  have hqlo : (q : ℝ) ≤ ((U : ℝ) - L) / M := by
    rw [le_div_iff₀ (by positivity)]
    linarith [show (L : ℝ) + (q : ℝ) * M ≤ U by exact_mod_cast (show L + q * M ≤ U by omega)]
  have hqhi : ((U : ℝ) - L) / M ≤ (q : ℝ) + 1 := by
    rw [div_le_iff₀ (by positivity)]
    have hq_ub : U ≤ L + (q + 1) * M := by dsimp only [q, s] at hUL ⊢; nlinarith
    linarith [show (U : ℝ) ≤ (L : ℝ) + ((q : ℝ) + 1) * M by exact_mod_cast hq_ub]
  rw [abs_le]; constructor <;> linarith

private lemma linear_cong_equiv {a m : ℕ} (hcop : Nat.Coprime a m) (c e : ℤ) :
    (m : ℤ) ∣ (a : ℤ) * e - c ↔ (m : ℤ) ∣ e - Nat.gcdA a m * c := by
  have hbez := Nat.gcd_eq_gcd_ab a m; rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [show e - Nat.gcdA a m * c = Nat.gcdA a m * ((a : ℤ) * e - c) + (m : ℤ) * (Nat.gcdB a m * e) by
        linear_combination e * hbez]
    exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_right _ _)
  · rw [show (a : ℤ) * e - c = (a : ℤ) * (e - Nat.gcdA a m * c) - (m : ℤ) * (Nat.gcdB a m * c) by
        linear_combination -c * hbez]
    exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_right _ _)

private lemma congruence_necessity {Q b A d₁ d₂ e₁ : ℕ} {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (h1 : (d₁ * e₁) % Q = b % Q)
    (h2 : (d₂ : ℤ) ∣ (A * (d₁ * e₁) : ℤ) + σ) :
    d₁.gcd d₂ = 1 ∧ d₁.gcd Q ∣ b ∧ (d₂.gcd Q : ℤ) ∣ (A * b : ℤ) + σ := by
  have hQdvd : (Q : ℤ) ∣ ((d₁ * e₁ : ℕ) : ℤ) - b :=
    Int.modEq_iff_dvd.mp (by exact_mod_cast (show b ≡ d₁ * e₁ [MOD Q] from h1.symm))
  refine ⟨?_, ?_, ?_⟩
  · have hdiv_sum := dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right d₁ d₂)) h2
    have hdiv_term : (d₁.gcd d₂ : ℤ) ∣ (A * (d₁ * e₁) : ℤ) := by
      rcases Int.ofNat_dvd.mpr (Nat.gcd_dvd_left d₁ d₂) with ⟨k, hk⟩; exact ⟨A * k * e₁, by rw [hk]; ring⟩
    have hdiv_σ := (dvd_add_right hdiv_term).mp hdiv_sum
    exact Nat.dvd_one.mp (by rcases hσ with rfl | rfl; exact Int.ofNat_dvd.mp hdiv_σ; exact Int.ofNat_dvd.mp (dvd_neg.mp hdiv_σ))
  · have hd : (d₁.gcd Q : ℤ) ∣ ((d₁ * e₁ : ℕ) : ℤ) - (((d₁ * e₁ : ℕ) : ℤ) - b) :=
      dvd_sub (Int.ofNat_dvd.mpr (dvd_mul_of_dvd_left (Nat.gcd_dvd_left d₁ Q) e₁))
        (dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right d₁ Q)) hQdvd)
    exact Int.ofNat_dvd.mp (by simpa using hd)
  · rw [show (A * b : ℤ) + σ = ((A * (d₁ * e₁) : ℤ) + σ) - (A : ℤ) * (((d₁ * e₁ : ℕ) : ℤ) - (b : ℤ)) by
        push_cast; ring]
    exact dvd_sub (dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left d₂ Q)) h2)
      (dvd_mul_of_dvd_right (dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right d₂ Q)) hQdvd) A)

private lemma congruence_sufficiency {Q b A d₁ d₂ : ℕ} {σ : ℤ}
    (hQ : 1 ≤ Q) (hA2 : ∃ v, A = 2 ^ v) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hd₂_odd : Odd d₂)
    (hcop : d₁.gcd d₂ = 1) (hg1 : d₁.gcd Q ∣ b) (hg2 : (d₂.gcd Q : ℤ) ∣ (A * b : ℤ) + σ) :
    let g₁ := d₁.gcd Q; let g₂ := d₂.gcd Q; let M := (Q / g₁) * (d₂ / g₂)
    1 ≤ M ∧ (M : ℝ) = (Q : ℝ) * d₂ / ((g₁ : ℝ) * g₂) ∧
    ∃ r₀ < M, ∀ e₁ : ℕ, ((d₁ * e₁) % Q = b % Q ∧ (d₂ : ℤ) ∣ (A * (d₁ * e₁) : ℤ) + σ) ↔ e₁ % M = r₀ := by
  intro g₁ g₂ M
  have hg1p : 0 < g₁ := Nat.gcd_pos_of_pos_right d₁ (by omega)
  have hg2p : 0 < g₂ := Nat.gcd_pos_of_pos_right d₂ (by omega)
  have hg1Q := Nat.gcd_dvd_right d₁ Q; have hg1d1 := Nat.gcd_dvd_left d₁ Q
  have hg2Q := Nat.gcd_dvd_right d₂ Q; have hg2d2 := Nat.gcd_dvd_left d₂ Q
  let Q' := Q / g₁; let d₁' := d₁ / g₁; let b' := b / g₁
  have hQ_eq : g₁ * Q' = Q := Nat.mul_div_cancel' hg1Q
  have hd1_eq : g₁ * d₁' = d₁ := Nat.mul_div_cancel' hg1d1
  have hb_eq : g₁ * b' = b := Nat.mul_div_cancel' hg1
  have hMp : 1 ≤ M := Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd (by omega) hg1Q) hg1p)
    (Nat.div_pos (Nat.le_of_dvd (by omega) hg2d2) hg2p)
  have hMr : (M : ℝ) = (Q : ℝ) * d₂ / ((g₁ : ℝ) * g₂) := by
    rw [eq_div_iff (by positivity)]
    have h1 : M * (g₁ * g₂) = Q * d₂ := by
      calc (Q / g₁) * (d₂ / g₂) * (g₁ * g₂) = (g₁ * (Q / g₁)) * (g₂ * (d₂ / g₂)) := by ring
        _ = Q * d₂ := by rw [Nat.mul_div_cancel' hg1Q, Nat.mul_div_cancel' hg2d2]
    exact_mod_cast h1
  let r₁ : ℤ := Nat.gcdA d₁' Q' * b'
  have hcong1 : ∀ e₁ : ℤ, (Q : ℤ) ∣ (d₁ : ℤ) * e₁ - b ↔ (Q' : ℤ) ∣ e₁ - r₁ := fun e₁ => by
    have hQz : (Q : ℤ) = g₁ * Q' := by exact_mod_cast hQ_eq.symm
    have hd1z : (d₁ : ℤ) = g₁ * d₁' := by exact_mod_cast hd1_eq.symm
    have hbz : (b : ℤ) = g₁ * b' := by exact_mod_cast hb_eq.symm
    rw [hQz, hd1z, hbz, show (g₁ : ℤ) * d₁' * e₁ - g₁ * b' = g₁ * (d₁' * e₁ - b') by ring,
        mul_dvd_mul_iff_left (by positivity)]
    exact linear_cong_equiv (Nat.coprime_div_gcd_div_gcd hg1p) b' e₁
  have hcop_Ad1_d2 : Nat.Coprime (A * d₁) d₂ := by
    rcases hA2 with ⟨v, rfl⟩
    exact (Nat.Coprime.pow_left v (Nat.prime_two.coprime_iff_not_dvd.mpr
      (by rcases hd₂_odd with ⟨k, hk⟩; omega))).mul_left hcop
  let r₂ : ℤ := Nat.gcdA (A * d₁) d₂ * (-σ)
  have hcong2 : ∀ e₁ : ℤ, (d₂ : ℤ) ∣ ((A * d₁ : ℕ) : ℤ) * e₁ + σ ↔ (d₂ : ℤ) ∣ e₁ - r₂ := fun e₁ => by
    rw [show ((A * d₁ : ℕ) : ℤ) * e₁ + σ = ((A * d₁ : ℕ) : ℤ) * e₁ - (-σ) by ring]
    exact linear_cong_equiv hcop_Ad1_d2 (-σ) e₁
  have hgcd_Q'_d2 : Q'.gcd d₂ = g₂ := by
    have hcg : Nat.Coprime g₁ g₂ := (Nat.Coprime.coprime_dvd_left hg1d1 hcop).coprime_dvd_right hg2d2
    exact Nat.dvd_antisymm
      (Nat.dvd_gcd (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_left _ _) ⟨g₁, by rw [mul_comm, hQ_eq]⟩))
      (Nat.dvd_gcd (hcg.symm.dvd_of_dvd_mul_left (by rwa [hQ_eq])) hg2d2)
  have hcompat : (g₂ : ℤ) ∣ r₂ - r₁ := by
    have h1 := dvd_mul_of_dvd_right (dvd_trans (Int.ofNat_dvd.mpr hg2Q) ((hcong1 r₁).mpr (by simp))) (A : ℤ)
    have h2 : (g₂ : ℤ) ∣ (A : ℤ) * d₁ * r₁ + σ := by
      rw [show (A : ℤ) * d₁ * r₁ + σ = A * (d₁ * r₁ - b) + ((A * b : ℤ) + σ) by ring]; exact dvd_add h1 hg2
    have h3 : (g₂ : ℤ) ∣ (A : ℤ) * d₁ * r₂ + σ := by
      simpa [Nat.cast_mul] using dvd_trans (Int.ofNat_dvd.mpr hg2d2) ((hcong2 r₂).mpr (by simp))
    have hsub : (g₂ : ℤ) ∣ ((A * d₁ : ℕ) : ℤ) * (r₂ - r₁) := by
      rw [show ((A * d₁ : ℕ) : ℤ) * (r₂ - r₁) = ((A : ℤ) * d₁ * r₂ + σ) - ((A : ℤ) * d₁ * r₁ + σ) by
        rw [Nat.cast_mul]; ring]
      exact dvd_sub h3 h2
    exact (Nat.isCoprime_iff_coprime.mpr (hcop_Ad1_d2.coprime_dvd_right hg2d2)).symm.dvd_of_dvd_mul_left hsub
  rcases hcompat with ⟨k, hk⟩
  have hbez3 := Nat.gcd_eq_gcd_ab Q' d₂; rw [hgcd_Q'_d2] at hbez3
  let rstar : ℤ := r₁ + (Q' : ℤ) * Nat.gcdA Q' d₂ * k
  have hr1 : (Q' : ℤ) ∣ rstar - r₁ := ⟨Nat.gcdA Q' d₂ * k, by dsimp only [rstar]; ring⟩
  have hr2 : (d₂ : ℤ) ∣ rstar - r₂ := ⟨-(Nat.gcdB Q' d₂ * k), by
    dsimp only [rstar]; linear_combination -hk - k * hbez3⟩
  have hlcm : Q'.lcm d₂ = M := by
    have h := Nat.gcd_mul_lcm Q' d₂; rw [hgcd_Q'_d2] at h
    have hm : g₂ * M = g₂ * Q'.lcm d₂ := by
      rw [h]; dsimp only [M]
      calc g₂ * (Q' * (d₂ / g₂)) = Q' * (g₂ * (d₂ / g₂)) := by ring
        _ = Q' * d₂ := by rw [Nat.mul_div_cancel' hg2d2]
    exact (Nat.mul_right_inj hg2p.ne').mp hm.symm
  let r₀ : ℕ := (rstar % (M : ℤ)).toNat
  have hr0_c : (r₀ : ℤ) = rstar % (M : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
  have hr0_lt : r₀ < M := by have := Int.emod_lt_of_pos rstar (by positivity : (0 : ℤ) < M); omega
  refine ⟨hMp, hMr, r₀, hr0_lt, fun e₁ => ?_⟩
  have hmodQ : (d₁ * e₁) % Q = b % Q ↔ (Q : ℤ) ∣ (d₁ : ℤ) * e₁ - b := by
    rw [show (d₁ * e₁) % Q = b % Q ↔ ((d₁ * e₁ : ℕ) : ℤ) ≡ (b : ℤ) [ZMOD (Q : ℤ)] by
          rw [Int.natCast_modEq_iff]; rfl, Int.modEq_comm, Int.modEq_iff_dvd, Nat.cast_mul]
  have hmodd2 : ((d₂ : ℤ) ∣ (A * (d₁ * e₁) : ℤ) + σ) ↔ (d₂ : ℤ) ∣ ((A * d₁ : ℕ) : ℤ) * e₁ + σ := by
    rw [Nat.cast_mul, mul_assoc]
  rw [hmodQ, hmodd2, hcong1 e₁, hcong2 e₁]
  have hshift : ((Q' : ℤ) ∣ (e₁ : ℤ) - r₁ ∧ (d₂ : ℤ) ∣ (e₁ : ℤ) - r₂) ↔
      ((Q' : ℤ) ∣ (e₁ : ℤ) - rstar ∧ (d₂ : ℤ) ∣ (e₁ : ℤ) - rstar) :=
    ⟨fun ⟨ha, hb⟩ => ⟨by simpa [sub_sub_sub_cancel_right] using dvd_sub ha hr1,
                      by simpa [sub_sub_sub_cancel_right] using dvd_sub hb hr2⟩,
     fun ⟨ha, hb⟩ => ⟨by simpa using dvd_add ha hr1, by simpa using dvd_add hb hr2⟩⟩
  rw [hshift, Int.natCast_dvd, Int.natCast_dvd, ← Nat.lcm_dvd_iff, hlcm,
      ← Int.natCast_dvd, ← Int.modEq_iff_dvd, Int.modEq_comm, Int.ModEq, ← hr0_c,
      show ((e₁ : ℤ) % (M : ℤ)) = ((e₁ % M : ℕ) : ℤ) by norm_cast, Int.ofNat_inj]

private noncomputable def Lstar (A d₁ d₂ : ℕ) : ℝ :=
  if d₂ * d₂ ≤ A * d₁ * d₁ then (d₁ : ℝ) else ((d₂ : ℝ) ^ 2) / ((A : ℝ) * d₁)

private lemma countE1_approx {Q b A Y d₁ d₂ : ℕ} {σ : ℤ}
    (hQ : 1 ≤ Q) (hA : 2 ≤ A) (hA2 : ∃ v, A = 2 ^ v) (hσ : σ = 1 ∨ σ = -1)
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hd₁Y : d₁ * d₁ < Y) (hd₂Y : (d₂ * d₂ : ℤ) < (A * Y : ℤ) + σ) :
    |((chi4 d₁ * chi4 d₂ * (countE1 A σ Q b Y d₁ d₂ : ℤ) : ℤ) : ℝ) -
        (if d₁.gcd d₂ = 1 then
          ((alphaW Q b d₁ : ℝ) * betaW A σ Q b d₂) / ((Q : ℝ) * d₂) * ((Y : ℝ) / d₁ - Lstar A d₁ d₂)
        else 0)| ≤ 4 := by
  by_cases hev : Even d₁ ∨ Even d₂
  · rcases hev with h | h
    · simp [chi4_even h, alphaW_even Q b h]
    · simp [chi4_even h, betaW_even A σ Q b h]
  · push Not at hev
    by_cases hC : d₁.gcd d₂ = 1 ∧ d₁.gcd Q ∣ b ∧ (d₂.gcd Q : ℤ) ∣ (A * b : ℤ) + σ
    · rcases hC with ⟨hcop, hg1, hg2⟩
      obtain ⟨hMp, hMr, r₀, hr0_lt, hr0_iff⟩ :=
        congruence_sufficiency hQ hA2 hd₁ hd₂ (Nat.not_even_iff_odd.mp hev.2) hcop hg1 hg2
      let M := (Q / d₁.gcd Q) * (d₂ / d₂.gcd Q)
      let N₂ : ℕ := if σ = 1 then d₂ * d₂ - 1 else d₂ * d₂ + 1
      let L₂ := N₂ / (A * d₁); let L := max d₁ L₂; let U := Y / d₁
      have hN2_lt : N₂ < A * Y := by
        dsimp only [N₂]; rcases hσ with rfl | rfl
        · have : 1 ≤ d₂ * d₂ := by nlinarith
          simp only [ite_true]; omega
        · simp only [show (-1 : ℤ) ≠ 1 by decide, ite_false]; omega
      have hLU : L ≤ U := max_le ((Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith))
        (by dsimp only [L₂, U]; rw [← Nat.div_div_eq_div_mul]
            exact Nat.div_le_div_right (le_of_lt ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [mul_comm]))))
      have hcount_eq : countE1 A σ Q b Y d₁ d₂ = ((Ioc L U).filter (fun e₁ => e₁ % M = r₀)).card := by
        dsimp only [countE1]; congr 1; ext e₁; simp only [mem_filter, mem_Icc, mem_Ioc]
        have hN2_iff : (d₂ * d₂ : ℤ) < (A * (d₁ * e₁) : ℤ) + σ ↔ L₂ < e₁ := by
          have h1 : (d₂ * d₂ : ℤ) < (A * (d₁ * e₁) : ℤ) + σ ↔ N₂ < A * d₁ * e₁ := by
            rw [show (A * (d₁ * e₁) : ℤ) = ((A * d₁ * e₁ : ℕ) : ℤ) by push_cast; ring]
            dsimp only [N₂]; rcases hσ with rfl | rfl
            · have : 1 ≤ d₂ * d₂ := by nlinarith
              simp only [ite_true]; constructor <;> intro h <;> omega
            · simp only [show (-1 : ℤ) ≠ 1 by decide, ite_false]; constructor <;> intro h <;> omega
          rw [h1, Nat.div_lt_iff_lt_mul (by positivity), mul_comm (A * d₁) e₁]
        rw [hN2_iff, show d₁ * e₁ ≤ Y ↔ e₁ ≤ U by rw [mul_comm, Nat.le_div_iff_mul_le (by omega)], hr0_iff e₁]
        exact ⟨fun ⟨_, h1, hU, h2, hm⟩ => ⟨⟨max_lt h1 h2, hU⟩, hm⟩,
               fun ⟨⟨hL, hU⟩, hm⟩ => ⟨⟨by have := lt_of_le_of_lt (le_max_left _ _) hL; omega,
                 le_trans hU (Nat.div_le_self Y d₁)⟩,
                 lt_of_le_of_lt (le_max_left _ _) hL, hU, lt_of_le_of_lt (le_max_right _ _) hL, hm⟩⟩
      have hcard_err := hcount_eq ▸ card_Ioc_filter_mod L U M r₀ hLU hMp hr0_lt
      have hdiv_err : ∀ n k : ℕ, 0 < k → |((n / k : ℕ) : ℝ) - (n : ℝ) / k| ≤ 1 := fun n k hk => by
        have h1 : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / k := (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self n k)
        have h2 : (n : ℝ) / k < ((n / k : ℕ) : ℝ) + 1 := (div_lt_iff₀ (by positivity)).mpr (by
          exact_mod_cast (show n < (n / k + 1) * k by have := Nat.div_add_mod n k; have := Nat.mod_lt n hk; nlinarith))
        rw [abs_le]; constructor <;> linarith
      have hU_err := hdiv_err Y d₁ (by omega)
      have hL_err : |(L : ℝ) - Lstar A d₁ d₂| ≤ 2 := by
        have hLmax : Lstar A d₁ d₂ = max (d₁ : ℝ) (((d₂ : ℝ) ^ 2) / ((A : ℝ) * d₁)) := by
          dsimp only [Lstar]; have hp : (0 : ℝ) < (A : ℝ) * d₁ := by positivity
          split_ifs with h
          · refine (max_eq_left ((div_le_iff₀ hp).mpr ?_)).symm
            have h' : (d₂ : ℝ) * d₂ ≤ (A : ℝ) * d₁ * d₁ := by exact_mod_cast h
            nlinarith
          · push Not at h
            refine (max_eq_right ((le_div_iff₀ hp).mpr ?_)).symm
            have h' : (A : ℝ) * d₁ * d₁ < (d₂ : ℝ) * d₂ := by exact_mod_cast h
            nlinarith
        have hmax_le : ∀ a b c : ℝ, |max a b - max a c| ≤ |b - c| := fun a b c => by
          rw [abs_le]; refine ⟨?_, ?_⟩
          · have : c - b ≤ |b - c| := by rw [abs_sub_comm]; exact le_abs_self _
            linarith [max_le (show a ≤ max a b + |b - c| by linarith [le_max_left a b, abs_nonneg (b - c)])
              (show c ≤ max a b + |b - c| by linarith [le_max_right a b])]
          · linarith [max_le (show a ≤ max a c + |b - c| by linarith [le_max_left a c, abs_nonneg (b - c)])
              (show b ≤ max a c + |b - c| by linarith [le_max_right a c, le_abs_self (b - c)])]
        rw [hLmax, show (L : ℝ) = max (d₁ : ℝ) (L₂ : ℝ) from Nat.cast_max d₁ L₂]
        refine le_trans (hmax_le _ _ _) ?_
        have h1 : |(L₂ : ℝ) - (N₂ : ℝ) / ((A : ℝ) * d₁)| ≤ 1 := by simpa [Nat.cast_mul] using hdiv_err N₂ (A * d₁) (by positivity)
        have h2 : |(N₂ : ℝ) / ((A : ℝ) * d₁) - ((d₂ : ℝ) ^ 2) / ((A : ℝ) * d₁)| ≤ 1 := by
          rw [← sub_div, abs_div, abs_of_pos (a := (A : ℝ) * d₁) (by positivity)]
          have hN2d : |(N₂ : ℝ) - (d₂ : ℝ) ^ 2| = 1 := by
            dsimp only [N₂]; rcases hσ with rfl | rfl
            · have h1' : 1 ≤ d₂ * d₂ := by nlinarith
              simp only [ite_true, Nat.cast_sub h1', Nat.cast_mul, Nat.cast_one]
              rw [show (d₂ : ℝ) * d₂ - 1 - d₂ ^ 2 = -1 by ring, abs_neg, abs_one]
            · simp only [show (-1 : ℤ) ≠ 1 by decide, ite_false, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
                show (d₂ : ℝ) * d₂ + 1 - d₂ ^ 2 = 1 by ring, abs_one]
          rw [hN2d]; exact (div_le_one (by positivity)).mpr (by exact_mod_cast (show 1 ≤ A * d₁ by nlinarith))
        linarith [abs_sub_le (L₂ : ℝ) ((N₂ : ℝ) / ((A : ℝ) * d₁)) (((d₂ : ℝ) ^ 2) / ((A : ℝ) * d₁))]
      have hmain_err : |(countE1 A σ Q b Y d₁ d₂ : ℝ) - ((Y : ℝ) / d₁ - Lstar A d₁ d₂) / M| ≤ 4 := by
        have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hMp
        have h2 : |((U : ℝ) - L) / M - ((Y : ℝ) / d₁ - Lstar A d₁ d₂) / M| ≤ 3 := by
          rw [show ((U : ℝ) - L) / M - ((Y : ℝ) / d₁ - Lstar A d₁ d₂) / M =
                (((U : ℝ) - (Y : ℝ) / d₁) - ((L : ℝ) - Lstar A d₁ d₂)) / M by ring,
              abs_div, abs_of_pos (a := (M : ℝ)) (by positivity)]
          have := div_le_div₀ (by positivity) (abs_sub ((U : ℝ) - (Y : ℝ) / d₁) ((L : ℝ) - Lstar A d₁ d₂)) (by norm_num) hM1
          linarith
        linarith [abs_sub_le (countE1 A σ Q b Y d₁ d₂ : ℝ) (((U : ℝ) - L) / M) (((Y : ℝ) / d₁ - Lstar A d₁ d₂) / M)]
      have hw : ((alphaW Q b d₁ : ℝ) * betaW A σ Q b d₂) / ((Q : ℝ) * d₂) = ((chi4 d₁ : ℝ) * chi4 d₂) / M := by
        simp only [alphaW, betaW, hg1, hg2, ite_true, Int.cast_mul, Int.cast_natCast]; rw [hMr]
        have : (0 : ℝ) < (d₁.gcd Q : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_right d₁ (by omega)
        have : (0 : ℝ) < (d₂.gcd Q : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_right d₂ (by omega)
        field_simp
      rw [if_pos hcop, hw,
          show ((chi4 d₁ * chi4 d₂ * (countE1 A σ Q b Y d₁ d₂ : ℤ) : ℤ) : ℝ) -
            (chi4 d₁ : ℝ) * chi4 d₂ / M * ((Y : ℝ) / d₁ - Lstar A d₁ d₂) =
            ((chi4 d₁ : ℝ) * chi4 d₂) * ((countE1 A σ Q b Y d₁ d₂ : ℝ) - ((Y : ℝ) / d₁ - Lstar A d₁ d₂) / M) by
            push_cast; ring, abs_mul, abs_mul]
      have hc1 : |(chi4 d₁ : ℝ)| ≤ 1 := by exact_mod_cast abs_chi4_le_one d₁
      have hc2 : |(chi4 d₂ : ℝ)| ≤ 1 := by exact_mod_cast abs_chi4_le_one d₂
      have hc12 : |(chi4 d₁ : ℝ)| * |(chi4 d₂ : ℝ)| ≤ 1 := by nlinarith [abs_nonneg (chi4 d₁ : ℝ), abs_nonneg (chi4 d₂ : ℝ)]
      nlinarith [abs_nonneg ((countE1 A σ Q b Y d₁ d₂ : ℝ) - ((Y : ℝ) / d₁ - Lstar A d₁ d₂) / M)]
    · have hzero : countE1 A σ Q b Y d₁ d₂ = 0 :=
        card_eq_zero.mpr (filter_eq_empty_iff.mpr fun _ _ h => hC (congruence_necessity hσ h.2.2.2.1 h.2.2.2.2))
      have hrhs : (if d₁.gcd d₂ = 1 then
            ((alphaW Q b d₁ : ℝ) * betaW A σ Q b d₂) / ((Q : ℝ) * d₂) * ((Y : ℝ) / d₁ - Lstar A d₁ d₂)
          else 0) = 0 := by
        split_ifs with hcop
        · by_cases hg1 : d₁.gcd Q ∣ b
          · simp [betaW, show ¬((d₂.gcd Q : ℤ) ∣ (A * b : ℤ) + σ) from fun h => hC ⟨hcop, hg1, h⟩]
          · simp [alphaW, hg1]
        · rfl
      rw [hzero, hrhs]; simp

end Congruence

/-! ## Section 4: Region I Bounds & Master Theorem `regionI_eval` -/

section RegionIBounds

private lemma sum_one_R1_le (D₁ D₂ Z : ℕ) (hZ : 1 ≤ Z) :
    ∑ _p ∈ (Icc 1 D₁ ×ˢ Icc 1 D₂).filter (fun p => p.1 * p.2 ≤ Z), (1 : ℝ) ≤ Z * (1 + Real.log Z) := by
  let emb : ((_ : ℕ) × ℕ) ↪ ℕ × ℕ :=
    ⟨fun x => (x.1, x.2), fun _ _ h => Sigma.ext (Prod.mk.inj h).1 (heq_of_eq (Prod.mk.inj h).2)⟩
  have hsub : (Icc 1 D₁ ×ˢ Icc 1 D₂).filter (fun p => p.1 * p.2 ≤ Z) ⊆
      ((Icc 1 Z).sigma (fun d₁ => Icc 1 (Z / d₁))).map emb := fun p hp => by
    simp only [mem_filter, mem_product, mem_Icc, Finset.mem_map, mem_sigma, emb] at hp ⊢
    exact ⟨⟨p.1, p.2⟩, ⟨⟨hp.1.1.1, by nlinarith [hp.1.2.1, hp.2]⟩,
      ⟨hp.1.2.1, (Nat.le_div_iff_mul_le (Nat.lt_of_lt_of_le Nat.zero_lt_one hp.1.1.1)).mpr
        (by rw [mul_comm]; exact hp.2)⟩⟩, rfl⟩
  calc ∑ _p ∈ _, (1 : ℝ)
      ≤ ∑ _p ∈ ((Icc 1 Z).sigma (fun d₁ => Icc 1 (Z / d₁))).map emb, (1 : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by norm_num)
    _ = ∑ d₁ ∈ Icc 1 Z, ((Z / d₁ : ℕ) : ℝ) := by rw [sum_map, sum_sigma]; simp
    _ ≤ (Z : ℝ) * ∑ d₁ ∈ Icc 1 Z, (1 : ℝ) / d₁ := by
        rw [mul_sum]; refine sum_le_sum fun d₁ hd₁ => ?_
        have : 1 ≤ d₁ := (mem_Icc.mp hd₁).1
        rw [mul_one_div, le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self Z d₁
    _ ≤ (Z : ℝ) * (1 + Real.log Z) := by gcongr; exact sum_inv_le_one_add_log Z hZ

private lemma abs_sum_mul_div_convex_le {Q D₁ D₂ : ℕ} {f h : ℕ → ℤ}
    (hf : OddPeriodic Q f) (hh : OddPeriodic Q h) (hD₂ : 1 ≤ D₂)
    (P : ℕ × ℕ → Prop) [DecidablePred P]
    (hconv : ∀ d₂ a c x, a ≤ x → x ≤ c → P (a, d₂) → P (c, d₂) → P (x, d₂)) :
    |∑ p ∈ (Icc 1 D₁ ×ˢ Icc 1 D₂).filter P,
        if p.1.gcd p.2 = 1 then ((f p.1 : ℝ) * p.1) * ((h p.2 : ℝ) / ((Q : ℝ) * p.2)) else 0| ≤
      2 * (Q : ℝ) ^ 2 * D₁ * (1 + Real.log D₂) ^ 2 := by
  have hQ := hf.hQ
  rw [sum_coprime_eq_sum_moebius D₁ D₂ D₂ P
    (fun d₁ d₂ => ((f d₁ : ℝ) * d₁) * ((h d₂ : ℝ) / ((Q : ℝ) * d₂)))
    (fun p hp => by simp only [mem_filter, mem_product, mem_Icc] at hp
                    exact le_trans (Nat.gcd_le_right p.1 (by omega)) hp.1.2.2)]
  have hbd : ∀ g ∈ Icc 1 D₂,
      |((μ g : ℤ) : ℝ) * ∑ q ∈ (Icc 1 (D₁ / g) ×ˢ Icc 1 (D₂ / g)).filter (fun q => P (g * q.1, g * q.2)),
          ((f (g * q.1) : ℝ) * ((g * q.1 : ℕ) : ℝ)) * ((h (g * q.2) : ℝ) / ((Q : ℝ) * ((g * q.2 : ℕ) : ℝ)))| ≤
        (2 * (Q : ℝ) ^ 2 * D₁ / g) * ∑ n₂ ∈ Icc 1 D₂, (1 : ℝ) / n₂ := fun g hg => by
    have hg1 : 1 ≤ g := (mem_Icc.mp hg).1
    rw [abs_mul, sum_filter, sum_product_right]
    have hin : |∑ n₂ ∈ Icc 1 (D₂ / g), ∑ n₁ ∈ Icc 1 (D₁ / g), if P (g * n₁, g * n₂) then
          ((f (g * n₁) : ℝ) * ((g * n₁ : ℕ) : ℝ)) * ((h (g * n₂) : ℝ) / ((Q : ℝ) * ((g * n₂ : ℕ) : ℝ)))
        else 0| ≤ (2 * (Q : ℝ) ^ 2 * D₁ / g) * ∑ n₂ ∈ Icc 1 D₂, (1 : ℝ) / n₂ := by
      refine le_trans (abs_sum_le_sum_abs _ _)
        (le_trans (sum_le_sum (g := fun n₂ : ℕ => (2 * (Q : ℝ) ^ 2 * D₁ / g) * (1 / (n₂ : ℝ))) fun n₂ hn₂ => ?_) ?_)
      · have hn2 : 1 ≤ n₂ := (mem_Icc.mp hn₂).1
        rw [← sum_filter]
        let S := (Icc 1 (D₁ / g)).filter (fun n₁ => P (g * n₁, g * n₂))
        rw [show ∑ n₁ ∈ S, ((f (g * n₁) : ℝ) * ((g * n₁ : ℕ) : ℝ)) *
              ((h (g * n₂) : ℝ) / ((Q : ℝ) * ((g * n₂ : ℕ) : ℝ))) =
            ((h (g * n₂) : ℝ) / ((Q : ℝ) * n₂)) * ∑ n₁ ∈ S, (f (g * n₁) : ℝ) * n₁ by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by push_cast; field_simp, abs_mul]
        have hh1 : |(h (g * n₂) : ℝ) / ((Q : ℝ) * n₂)| ≤ 1 / n₂ := by
          rw [abs_div, abs_of_pos (a := (Q : ℝ) * n₂) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
          have : |(h (g * n₂) : ℝ)| ≤ Q := by exact_mod_cast hh.hbd (g * n₂)
          nlinarith
        have hf1 : |∑ n₁ ∈ S, (f (g * n₁) : ℝ) * n₁| ≤ 2 * (Q : ℝ) ^ 2 * ((D₁ : ℝ) / g) :=
          le_trans (hf.abs_sum_convex_mul_le g (D₁ / g) S
            (fun _ hx => mem_Icc.mp (mem_filter.mp hx).1)
            (fun a ha c hc x hax hxc => by
              simp only [S, mem_filter, mem_Icc] at ha hc ⊢
              exact ⟨⟨by omega, by omega⟩, hconv (g * n₂) (g * a) (g * c) (g * x)
                (Nat.mul_le_mul_left g hax) (Nat.mul_le_mul_left g hxc) ha.2 hc.2⟩))
            (by gcongr; rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self D₁ g)
        have := mul_le_mul hh1 hf1 (abs_nonneg _) (by positivity)
        linarith [show (1 / (n₂ : ℝ)) * (2 * (Q : ℝ) ^ 2 * ((D₁ : ℝ) / g)) =
          (2 * (Q : ℝ) ^ 2 * D₁ / g) * (1 / n₂) by ring]
      · rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
          (Icc_subset_Icc_right (Nat.div_le_self D₂ g)) (fun _ _ _ => by positivity)) (by positivity)
    exact le_trans (mul_le_mul (abs_moebius_real_le g) hin (abs_nonneg _) (by norm_num)) (one_mul _).le
  calc |∑ g ∈ Icc 1 D₂, _| ≤ ∑ g ∈ Icc 1 D₂, |_| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ g ∈ Icc 1 D₂, (2 * (Q : ℝ) ^ 2 * D₁ / g) * ∑ n₂ ∈ Icc 1 D₂, (1 : ℝ) / n₂ := sum_le_sum hbd
    _ = 2 * (Q : ℝ) ^ 2 * D₁ * (∑ g ∈ Icc 1 D₂, (1 : ℝ) / g) ^ 2 := by
        rw [← sum_mul, show (∑ g ∈ Icc 1 D₂, 2 * (Q : ℝ) ^ 2 * D₁ / g) =
          2 * (Q : ℝ) ^ 2 * D₁ * ∑ g ∈ Icc 1 D₂, (1 : ℝ) / g by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring]; ring
    _ ≤ 2 * (Q : ℝ) ^ 2 * D₁ * (1 + Real.log D₂) ^ 2 := by
        have := sum_inv_le_one_add_log D₂ hD₂
        have : 0 ≤ ∑ g ∈ Icc 1 D₂, (1 : ℝ) / g := sum_nonneg fun _ _ => by positivity
        gcongr

private lemma abs_sum_Lstar_le {Q b A D₁ D₂ Z : ℕ} {σ : ℤ}
    (hQ : 1 ≤ Q) (hQ4 : 4 ∣ Q) (hA : 1 ≤ A) (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂) :
    |∑ p ∈ (Icc 1 D₁ ×ˢ Icc 1 D₂).filter (fun p => p.1 * p.2 ≤ Z),
        if p.1.gcd p.2 = 1 then ((alphaW Q b p.1 : ℝ) * betaW A σ Q b p.2) / ((Q : ℝ) * p.2) * Lstar A p.1 p.2
        else 0| ≤
      2 * (Q : ℝ) ^ 2 * (D₁ * (1 + Real.log D₂) ^ 2 + D₂ * (1 + Real.log D₁) ^ 2) := by
  let R := (Icc 1 D₁ ×ˢ Icc 1 D₂).filter (fun p => p.1 * p.2 ≤ Z)
  let Ra := (Icc 1 D₁ ×ˢ Icc 1 D₂).filter (fun p => p.1 * p.2 ≤ Z ∧ p.2 * p.2 ≤ A * p.1 * p.1)
  let Rb := (Icc 1 D₁ ×ˢ Icc 1 D₂).filter (fun p => p.1 * p.2 ≤ Z ∧ ¬(p.2 * p.2 ≤ A * p.1 * p.1))
  change |∑ p ∈ R, _| ≤ _
  rw [show R = Ra ∪ Rb by ext p; simp only [R, Ra, Rb, mem_union, mem_filter]; tauto,
      sum_union (disjoint_left.mpr fun p h1 h2 => (mem_filter.mp h2).2.2 (mem_filter.mp h1).2.2)]
  have hA_bd : |∑ p ∈ Ra, if p.1.gcd p.2 = 1 then
      ((alphaW Q b p.1 : ℝ) * betaW A σ Q b p.2) / ((Q : ℝ) * p.2) * Lstar A p.1 p.2 else 0| ≤
      2 * (Q : ℝ) ^ 2 * D₁ * (1 + Real.log D₂) ^ 2 := by
    have hRa : ∑ p ∈ Ra, (if p.1.gcd p.2 = 1 then
          ((alphaW Q b p.1 : ℝ) * betaW A σ Q b p.2) / ((Q : ℝ) * p.2) * Lstar A p.1 p.2 else 0) =
        ∑ p ∈ Ra, if p.1.gcd p.2 = 1 then
          ((alphaW Q b p.1 : ℝ) * p.1) * ((betaW A σ Q b p.2 : ℝ) / ((Q : ℝ) * p.2)) else 0 :=
      sum_congr rfl fun p hp => by simp only [Lstar, (mem_filter.mp hp).2.2, ite_true]; split_ifs <;> ring
    rw [hRa]
    exact abs_sum_mul_div_convex_le (alphaW_oddPeriodic hQ hQ4 b) (betaW_oddPeriodic hQ hQ4 A σ b) hD₂ _
      (fun d₂ a c x hax hxc ha hc => by dsimp only at ha hc ⊢
                                        exact ⟨le_trans (Nat.mul_le_mul_right d₂ hxc) hc.1,
                                               le_trans ha.2 (Nat.mul_le_mul (Nat.mul_le_mul_left A hax) hax)⟩)
  have hB_bd : |∑ p ∈ Rb, if p.1.gcd p.2 = 1 then
      ((alphaW Q b p.1 : ℝ) * betaW A σ Q b p.2) / ((Q : ℝ) * p.2) * Lstar A p.1 p.2 else 0| ≤
      2 * (Q : ℝ) ^ 2 * D₂ * (1 + Real.log D₁) ^ 2 := by
    let Rb' := (Icc 1 D₂ ×ˢ Icc 1 D₁).filter (fun p => p.2 * p.1 ≤ Z ∧ ¬(p.1 * p.1 ≤ A * p.2 * p.2))
    have hswap : ∑ p ∈ Rb, (if p.1.gcd p.2 = 1 then
          ((alphaW Q b p.1 : ℝ) * betaW A σ Q b p.2) / ((Q : ℝ) * p.2) * Lstar A p.1 p.2 else 0) =
        (1 / (A : ℝ)) * ∑ q ∈ Rb', if q.1.gcd q.2 = 1 then
          ((betaW A σ Q b q.1 : ℝ) * q.1) * ((alphaW Q b q.2 : ℝ) / ((Q : ℝ) * q.2)) else 0 := by
      rw [mul_sum]
      refine sum_bij (fun p _ => (p.2, p.1))
        (fun p hp => by simp only [Rb, Rb', mem_filter, mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
        (fun _ _ _ _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
        (fun q hq => ⟨(q.2, q.1), by simp only [Rb, Rb', mem_filter, mem_product] at hq ⊢; exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩, rfl⟩)
        (fun p hp => by
          have hp2 : (p.2 : ℝ) ≠ 0 := by have : 1 ≤ p.2 := (mem_Icc.mp (mem_product.mp (mem_filter.mp hp).1).2).1; positivity
          simp only [Lstar, (mem_filter.mp hp).2.2, ite_false, Nat.gcd_comm p.1 p.2]
          split_ifs
          · field_simp
          · ring)
    rw [hswap, abs_mul, abs_of_pos (a := (1 : ℝ) / A) (by positivity)]
    have h1 : (1 : ℝ) / A ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hA)
    have h2 := abs_sum_mul_div_convex_le (D₁ := D₂) (betaW_oddPeriodic hQ hQ4 A σ b)
      (alphaW_oddPeriodic hQ hQ4 b) hD₁ (fun p => p.2 * p.1 ≤ Z ∧ ¬(p.1 * p.1 ≤ A * p.2 * p.2))
      (fun d₁ a c x hax hxc ha hc => by dsimp only at ha hc ⊢
                                        exact ⟨le_trans (Nat.mul_le_mul_left d₁ hxc) hc.1,
                                               fun hle => ha.2 (le_trans (Nat.mul_le_mul hax hax) hle)⟩)
    exact le_trans (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)) (one_mul _).le
  linarith [abs_add_le (∑ p ∈ Ra, if p.1.gcd p.2 = 1 then
      ((alphaW Q b p.1 : ℝ) * betaW A σ Q b p.2) / ((Q : ℝ) * p.2) * Lstar A p.1 p.2 else 0)
    (∑ p ∈ Rb, if p.1.gcd p.2 = 1 then
      ((alphaW Q b p.1 : ℝ) * betaW A σ Q b p.2) / ((Q : ℝ) * p.2) * Lstar A p.1 p.2 else 0)]

private lemma abs_strip_le {Q B g T : ℕ} {f h : ℕ → ℤ}
    (hf : OddPeriodic Q f) (hh : OddPeriodic Q h) (hT : 1 ≤ T) (hTB : T ≤ B ^ 63)
    (hT_inv : (1 : ℝ) / T ≤ 2 * g / (B : ℝ) ^ 63) (U : ℕ → ℕ) :
    |∑ n₂ ∈ Icc 1 T, ((h (g * n₂) : ℝ) / n₂) * ∑ n₁ ∈ Ioc T (U n₂), (f (g * n₁) : ℝ) / n₁| ≤
      4 * (Q : ℝ) ^ 3 * g / (B : ℝ) ^ 63 * (1 + Real.log ((B ^ 63 : ℕ) : ℝ)) := by
  have hQ := hf.hQ
  calc |∑ n₂ ∈ Icc 1 T, _| ≤ ∑ n₂ ∈ Icc 1 T, |_| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ n₂ ∈ Icc 1 T, ((Q : ℝ) / n₂) * (2 * (Q : ℝ) ^ 2 / T) := sum_le_sum fun n₂ _ => by
        rw [abs_mul, abs_div, abs_of_nonneg (a := (n₂ : ℝ)) (Nat.cast_nonneg _)]
        exact mul_le_mul (by gcongr; exact_mod_cast hh.hbd (g * n₂))
          (hf.abs_sum_div_Ioc_le g T (U n₂) hT) (abs_nonneg _) (by positivity)
    _ = 2 * (Q : ℝ) ^ 3 * (1 / T) * ∑ n₂ ∈ Icc 1 T, (1 : ℝ) / n₂ := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ ≤ (2 * (Q : ℝ) ^ 3 * (2 * g / (B : ℝ) ^ 63)) * (1 + Real.log T) :=
        mul_le_mul (by gcongr) (sum_inv_le_one_add_log T hT) (sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = 4 * (Q : ℝ) ^ 3 * g / (B : ℝ) ^ 63 * (1 + Real.log T) := by ring
    _ ≤ 4 * (Q : ℝ) ^ 3 * g / (B : ℝ) ^ 63 * (1 + Real.log ((B ^ 63 : ℕ) : ℝ)) := by
        have hlog := Real.log_le_log (by positivity : (0 : ℝ) < T) (Nat.cast_le.mpr hTB)
        have hc : 0 ≤ 4 * (Q : ℝ) ^ 3 * g / (B : ℝ) ^ 63 := by positivity
        nlinarith

private lemma abs_inner_sub_Lprod_le {Q b A D₁ D₂ B g : ℕ} {σ : ℤ}
    (hQ : 1 ≤ Q) (hQ4 : 4 ∣ Q) (hB : 2 ≤ B)
    (hBD₁ : B ^ 63 ≤ D₁) (hBD₂ : B ^ 63 ≤ D₂) (hg1 : 1 ≤ g) (hgG : g ≤ B ^ 32) :
    let R1g := (Icc 1 (D₁ / g) ×ˢ Icc 1 (D₂ / g)).filter (fun q => (g * q.1) * (g * q.2) ≤ B ^ 126)
    |∑ q ∈ R1g, ((alphaW Q b (g * q.1) : ℝ) / q.1) * ((betaW A σ Q b (g * q.2) : ℝ) / q.2) -
        Lseries (alphaW Q b) g * Lseries (betaW A σ Q b) g| ≤
      32 * (Q : ℝ) ^ 4 * g / (B : ℝ) ^ 63 * (1 + Real.log ((B ^ 63 : ℕ) : ℝ)) := by
  intro R1g
  let α := alphaW Q b; let β := betaW A σ Q b; let T := B ^ 63 / g
  have hT_pos : 1 ≤ T := Nat.div_pos (le_trans hgG (Nat.pow_le_pow_right (by omega) (by norm_num))) (by omega)
  have hgT := Nat.mul_div_le (B ^ 63) g
  have hTD1 : T ≤ D₁ / g := Nat.div_le_div_right hBD₁; have hTD2 : T ≤ D₂ / g := Nat.div_le_div_right hBD₂
  have hT_gt : B ^ 63 < g * (T + 1) := by
    have := Nat.div_add_mod (B ^ 63) g; have := Nat.mod_lt (B ^ 63) (by omega : 0 < g); dsimp only [T]; nlinarith
  have hT_inv : (1 : ℝ) / T ≤ 2 * g / (B : ℝ) ^ 63 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : ((B ^ 63 : ℕ) : ℝ) < (2 * g * T : ℕ) := by exact_mod_cast (show B ^ 63 < 2 * g * T by nlinarith)
    push_cast at h2; linarith
  let Sq := Icc 1 T ×ˢ Icc 1 T; let St1 := R1g.filter (fun q => T < q.1); let St2 := R1g.filter (fun q => T < q.2)
  have hno_both : ∀ q ∈ R1g, ¬(T < q.1 ∧ T < q.2) := fun q hq ⟨h1, h2⟩ => by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left g h1) (Nat.mul_le_mul_left g h2)
    have := Nat.mul_lt_mul'' hT_gt hT_gt; have : B ^ 126 = B ^ 63 * B ^ 63 := by ring
    linarith [(mem_filter.mp hq).2]
  have hpart : R1g = Sq ∪ (St1 ∪ St2) := by
    ext q; simp only [mem_union, St1, St2, mem_filter]
    refine ⟨fun hq => ?_, fun h => ?_⟩
    · by_cases h1 : T < q.1; · exact Or.inr (Or.inl ⟨hq, h1⟩)
      by_cases h2 : T < q.2; · exact Or.inr (Or.inr ⟨hq, h2⟩)
      left; simp only [R1g, Sq, mem_filter, mem_product, mem_Icc] at hq ⊢
      exact ⟨⟨hq.1.1.1, by omega⟩, ⟨hq.1.2.1, by omega⟩⟩
    · rcases h with hq | ⟨hq, _⟩ | ⟨hq, _⟩
      · simp only [Sq, R1g, mem_filter, mem_product, mem_Icc] at hq ⊢
        refine ⟨⟨⟨hq.1.1, le_trans hq.1.2 hTD1⟩, ⟨hq.2.1, le_trans hq.2.2 hTD2⟩⟩, ?_⟩
        have := Nat.mul_le_mul (le_trans (Nat.mul_le_mul_left g hq.1.2) hgT)
          (le_trans (Nat.mul_le_mul_left g hq.2.2) hgT)
        have : B ^ 126 = B ^ 63 * B ^ 63 := by ring
        linarith
      · exact hq
      · exact hq
  let F : ℕ × ℕ → ℝ := fun q => ((α (g * q.1) : ℝ) / q.1) * ((β (g * q.2) : ℝ) / q.2)
  have hsplit : ∑ q ∈ R1g, F q = (∑ q ∈ Sq, F q) + (∑ q ∈ St1, F q) + (∑ q ∈ St2, F q) := by
    rw [hpart, sum_union (disjoint_left.mpr fun q h1 h2 => by
          simp only [Sq, St1, St2, mem_product, mem_Icc, mem_union, mem_filter] at h1 h2
          rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega),
        sum_union (disjoint_left.mpr fun q h1 h2 => hno_both q (mem_filter.mp h1).1 ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩),
        add_assoc]
  have hα := alphaW_oddPeriodic hQ hQ4 b; have hβ := betaW_oddPeriodic hQ hQ4 A σ b
  let AT := ∑ n₁ ∈ Icc 1 T, (α (g * n₁) : ℝ) / n₁; let BT := ∑ n₂ ∈ Icc 1 T, (β (g * n₂) : ℝ) / n₂
  have hSq_err : |∑ q ∈ Sq, F q - Lseries α g * Lseries β g| ≤ 24 * (Q : ℝ) ^ 4 * g / (B : ℝ) ^ 63 := by
    rw [show ∑ q ∈ Sq, F q = AT * BT by
          dsimp only [Sq, F, AT, BT]; rw [sum_product, sum_mul]; exact sum_congr rfl fun _ _ => by rw [mul_sum],
        show AT * BT - Lseries α g * Lseries β g = (AT - Lseries α g) * BT + Lseries α g * (BT - Lseries β g) by ring]
    have h1 := mul_le_mul (hα.abs_partial_sub_Lseries_le g T hT_pos) (hβ.abs_sum_div_Icc_le g T) (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul (hα.abs_Lseries_le g) (hβ.abs_partial_sub_Lseries_le g T hT_pos) (abs_nonneg _) (by positivity)
    have h3 : 12 * (Q : ℝ) ^ 4 * (1 / T) ≤ 12 * (Q : ℝ) ^ 4 * (2 * g / (B : ℝ) ^ 63) := by gcongr
    have hc1 : 2 * (Q : ℝ) ^ 2 / T * (3 * (Q : ℝ) ^ 2) + 3 * (Q : ℝ) ^ 2 * (2 * (Q : ℝ) ^ 2 / T) = 12 * (Q : ℝ) ^ 4 * (1 / T) := by ring
    have hc2 : 12 * (Q : ℝ) ^ 4 * (2 * g / (B : ℝ) ^ 63) = 24 * (Q : ℝ) ^ 4 * g / (B : ℝ) ^ 63 := by ring
    have ht := abs_add_le ((AT - Lseries α g) * BT) (Lseries α g * (BT - Lseries β g))
    rw [abs_mul, abs_mul] at ht; dsimp only [AT, BT, α, β] at ht ⊢; linarith
  have hSt1_eq : ∑ q ∈ St1, F q = ∑ n₂ ∈ Icc 1 T, ((β (g * n₂) : ℝ) / n₂) *
      ∑ n₁ ∈ Ioc T (min (D₁ / g) (B ^ 126 / (g * g * n₂))), (α (g * n₁) : ℝ) / n₁ := by
    rw [show ∑ q ∈ St1, F q = ∑ n₂ ∈ Icc 1 (D₂ / g), ∑ n₁ ∈ Icc 1 (D₁ / g),
          if (g * n₁) * (g * n₂) ≤ B ^ 126 ∧ T < n₁ then F (n₁, n₂) else 0 by
        dsimp only [St1, R1g]; rw [filter_filter, sum_filter, sum_product_right],
        ← sum_subset (Icc_subset_Icc_right hTD2)]
    · refine sum_congr rfl fun n₂ hn₂ => ?_
      have : 1 ≤ n₂ := (mem_Icc.mp hn₂).1
      rw [← sum_filter, mul_sum]
      refine sum_congr ?_ (fun _ _ => by dsimp only [F]; ring)
      ext n₁; simp only [mem_filter, mem_Icc, mem_Ioc, le_min_iff]
      rw [show (g * n₁) * (g * n₂) ≤ B ^ 126 ↔ n₁ ≤ B ^ 126 / (g * g * n₂) by
        rw [show (g * n₁) * (g * n₂) = n₁ * (g * g * n₂) by ring, Nat.le_div_iff_mul_le (by positivity)]]; omega
    · intro n₂ hn₂ hnot
      have hgt : T < n₂ := by have := (mem_Icc.mp hn₂).1; by_contra hle; exact hnot (mem_Icc.mpr ⟨this, by omega⟩)
      exact sum_eq_zero fun n₁ hn₁ => if_neg fun ⟨hm, h1⟩ => hno_both (n₁, n₂)
        (by simp only [R1g, mem_filter, mem_product]; exact ⟨⟨hn₁, hn₂⟩, hm⟩) ⟨h1, hgt⟩
  have hSt2_eq : ∑ q ∈ St2, F q = ∑ n₁ ∈ Icc 1 T, ((α (g * n₁) : ℝ) / n₁) *
      ∑ n₂ ∈ Ioc T (min (D₂ / g) (B ^ 126 / (g * g * n₁))), (β (g * n₂) : ℝ) / n₂ := by
    rw [show ∑ q ∈ St2, F q = ∑ n₁ ∈ Icc 1 (D₁ / g), ∑ n₂ ∈ Icc 1 (D₂ / g),
          if (g * n₁) * (g * n₂) ≤ B ^ 126 ∧ T < n₂ then F (n₁, n₂) else 0 by
        dsimp only [St2, R1g]; rw [filter_filter, sum_filter, sum_product],
        ← sum_subset (Icc_subset_Icc_right hTD1)]
    · refine sum_congr rfl fun n₁ hn₁ => ?_
      have : 1 ≤ n₁ := (mem_Icc.mp hn₁).1
      rw [← sum_filter, mul_sum]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext n₂; simp only [mem_filter, mem_Icc, mem_Ioc, le_min_iff]
      rw [show (g * n₁) * (g * n₂) ≤ B ^ 126 ↔ n₂ ≤ B ^ 126 / (g * g * n₁) by
        rw [show (g * n₁) * (g * n₂) = n₂ * (g * g * n₁) by ring, Nat.le_div_iff_mul_le (by positivity)]]; omega
    · intro n₁ hn₁ hnot
      have hgt : T < n₁ := by have := (mem_Icc.mp hn₁).1; by_contra hle; exact hnot (mem_Icc.mpr ⟨this, by omega⟩)
      exact sum_eq_zero fun n₂ hn₂ => if_neg fun ⟨hm, h2⟩ => hno_both (n₁, n₂)
        (by simp only [R1g, mem_filter, mem_product]; exact ⟨⟨hn₁, hn₂⟩, hm⟩) ⟨hgt, h2⟩
  have hSt1_err := hSt1_eq ▸ abs_strip_le hα hβ hT_pos (Nat.div_le_self _ _) hT_inv (fun n₂ => min (D₁ / g) (B ^ 126 / (g * g * n₂)))
  have hSt2_err := hSt2_eq ▸ abs_strip_le hβ hα hT_pos (Nat.div_le_self _ _) hT_inv (fun n₁ => min (D₂ / g) (B ^ 126 / (g * g * n₁)))
  have hQ34 : (Q : ℝ) ^ 3 ≤ (Q : ℝ) ^ 4 := pow_le_pow_right₀ (by exact_mod_cast hQ) (by norm_num)
  have hlog1 : 1 ≤ 1 + Real.log ((B ^ 63 : ℕ) : ℝ) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ ((B ^ 63 : ℕ) : ℝ) by exact_mod_cast Nat.one_le_pow 63 B (by omega))]
  have htri : |∑ q ∈ R1g, F q - Lseries α g * Lseries β g| ≤
      |∑ q ∈ Sq, F q - Lseries α g * Lseries β g| + |∑ q ∈ St1, F q| + |∑ q ∈ St2, F q| := by
    rw [show ∑ q ∈ R1g, F q - Lseries α g * Lseries β g =
      (∑ q ∈ Sq, F q - Lseries α g * Lseries β g) + (∑ q ∈ St1, F q + ∑ q ∈ St2, F q) by rw [hsplit]; ring]
    linarith [abs_add_le (∑ q ∈ Sq, F q - Lseries α g * Lseries β g) (∑ q ∈ St1, F q + ∑ q ∈ St2, F q),
      abs_add_le (∑ q ∈ St1, F q) (∑ q ∈ St2, F q)]
  have h1 : 24 * (Q : ℝ) ^ 4 * g / (B : ℝ) ^ 63 ≤ 24 * (Q : ℝ) ^ 4 * g / (B : ℝ) ^ 63 * (1 + Real.log ((B ^ 63 : ℕ) : ℝ)) := by
    have : 0 ≤ 24 * (Q : ℝ) ^ 4 * g / (B : ℝ) ^ 63 := by positivity
    nlinarith
  have h2 : 8 * (Q : ℝ) ^ 3 * g / (B : ℝ) ^ 63 * (1 + Real.log ((B ^ 63 : ℕ) : ℝ)) ≤
      8 * (Q : ℝ) ^ 4 * g / (B : ℝ) ^ 63 * (1 + Real.log ((B ^ 63 : ℕ) : ℝ)) := by gcongr
  have hs4 : 4 * (Q : ℝ) ^ 3 * g / (B : ℝ) ^ 63 * (1 + Real.log ((B ^ 63 : ℕ) : ℝ)) +
      4 * (Q : ℝ) ^ 3 * g / (B : ℝ) ^ 63 * (1 + Real.log ((B ^ 63 : ℕ) : ℝ)) =
      8 * (Q : ℝ) ^ 3 * g / (B : ℝ) ^ 63 * (1 + Real.log ((B ^ 63 : ℕ) : ℝ)) := by ring
  have hs24 : 24 * (Q : ℝ) ^ 4 * g / (B : ℝ) ^ 63 * (1 + Real.log ((B ^ 63 : ℕ) : ℝ)) +
      8 * (Q : ℝ) ^ 4 * g / (B : ℝ) ^ 63 * (1 + Real.log ((B ^ 63 : ℕ) : ℝ)) =
      32 * (Q : ℝ) ^ 4 * g / (B : ℝ) ^ 63 * (1 + Real.log ((B ^ 63 : ℕ) : ℝ)) := by ring
  change |∑ q ∈ R1g, F q - Lseries α g * Lseries β g| ≤ _; linarith

private lemma abs_Smain_sub_series_le {Q b A D₁ D₂ B X : ℕ} {σ : ℤ}
    (hQ : 1 ≤ Q) (hQ4 : 4 ∣ Q) (hB : 2 ≤ B) (hBD₁ : B ^ 63 ≤ D₁) (hBD₂ : B ^ 63 ≤ D₂)
    (hD₁X : D₁ ≤ X) (hD₂X : D₂ ≤ X) (hBX : B ^ 128 ≤ X) :
    let R1 := (Icc 1 D₁ ×ˢ Icc 1 D₂).filter (fun p => p.1 * p.2 ≤ B ^ 126)
    let Smain := ∑ p ∈ R1, if p.1.gcd p.2 = 1 then
      ((alphaW Q b p.1 : ℝ) * betaW A σ Q b p.2) / ((p.1 : ℝ) * p.2) else 0
    let Mseries := ∑' g : ℕ, if g = 0 then (0 : ℝ) else
      ((μ g : ℤ) : ℝ) / (g : ℝ) ^ 2 * Lseries (alphaW Q b) g * Lseries (betaW A σ Q b) g
    |Smain - Mseries| ≤ (32 * (Q : ℝ) ^ 4 / (B : ℝ) ^ 63 + 10 * (Q : ℝ) ^ 4 / (B : ℝ) ^ 32) * (1 + Real.log X) ^ 2 := by
  intro R1 Smain Mseries
  have hB32p : 1 ≤ B ^ 32 := Nat.one_le_pow 32 B (by omega)
  have hD₁p : 1 ≤ D₁ := le_trans (Nat.one_le_pow 63 B (by omega)) hBD₁
  have hD₂p : 1 ≤ D₂ := le_trans (Nat.one_le_pow 63 B (by omega)) hBD₂
  have hXp : 1 ≤ X := le_trans (Nat.one_le_pow 128 B (by omega)) hBX
  have hB63X : B ^ 63 ≤ X := le_trans (Nat.pow_le_pow_right (by omega) (by norm_num)) hBX
  have hB32X : B ^ 32 ≤ X := le_trans (Nat.pow_le_pow_right (by omega) (by norm_num)) hBX
  let LX := 1 + Real.log (X : ℝ)
  have hLX1 : 1 ≤ LX := by dsimp only [LX]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ X by exact_mod_cast hXp)]
  let G := B ^ 32; let α := alphaW Q b; let β := betaW A σ Q b
  let inner : ℕ → ℝ := fun g => ∑ q ∈ (Icc 1 (D₁ / g) ×ˢ Icc 1 (D₂ / g)).filter (fun q => (g * q.1) * (g * q.2) ≤ B ^ 126),
    ((α (g * q.1) : ℝ) / q.1) * ((β (g * q.2) : ℝ) / q.2)
  let coeff : ℕ → ℝ := fun g => ((μ g : ℤ) : ℝ) / (g : ℝ) ^ 2
  let term : ℕ → ℝ := fun g => if g = 0 then 0 else coeff g * Lseries α g * Lseries β g
  have hcoeff_bd : ∀ g, |coeff g| ≤ 1 / (g : ℝ) ^ 2 := fun g => by
    dsimp only [coeff]; rw [abs_div, abs_of_nonneg (a := (g : ℝ) ^ 2) (sq_nonneg _)]; gcongr; exact abs_moebius_real_le g
  have hSmain_eq : Smain = ∑ g ∈ Icc 1 (B ^ 63), coeff g * inner g := by
    dsimp only [Smain, R1, coeff, inner, α, β]
    rw [sum_coprime_eq_sum_moebius D₁ D₂ (B ^ 63) (fun p => p.1 * p.2 ≤ B ^ 126)
      (fun d₁ d₂ => ((alphaW Q b d₁ : ℝ) * betaW A σ Q b d₂) / ((d₁ : ℝ) * d₂))
      (fun p hp => by
        simp only [mem_filter, mem_product, mem_Icc] at hp
        have hm := Nat.mul_le_mul (Nat.gcd_le_left (m := p.1) p.2 (by omega)) (Nat.gcd_le_right p.1 (n := p.2) (by omega))
        have hsq : B ^ 126 = B ^ 63 * B ^ 63 := by ring
        by_contra hlt; push Not at hlt; have := Nat.mul_lt_mul'' hlt hlt; omega)]
    refine sum_congr rfl fun g hg => ?_
    have : (0 : ℝ) < g := by have := (mem_Icc.mp hg).1; positivity
    rw [div_mul_eq_mul_div, mul_div_assoc, sum_div]
    congr 1; exact sum_congr rfl fun _ _ => by push_cast; field_simp
  have hIcc_sp : Icc 1 (B ^ 63) = Icc 1 G ∪ Ioc G (B ^ 63) := by
    have : G ≤ B ^ 63 := Nat.pow_le_pow_right (by omega) (by norm_num)
    ext x; simp only [mem_Icc, mem_union, mem_Ioc]; omega
  have hIcc_dj : Disjoint (Icc 1 G) (Ioc G (B ^ 63)) :=
    disjoint_left.mpr fun x h1 h2 => by simp only [mem_Icc, mem_Ioc] at h1 h2; omega
  have hMsp : Mseries = (∑ g ∈ Icc 1 G, term g) + ∑' g : ℕ, (if G < g then term g else 0) := by
    have hf : Summable (fun g => if g ≤ G then term g else 0) :=
      summable_of_ne_finset_zero (s := range (G + 1)) fun g hg => if_neg (by rw [mem_range] at hg; omega)
    have ht : Summable (fun g => if G < g then term g else 0) :=
      Summable.of_norm_bounded (summable_mainSeries hQ hQ4 A σ b).norm fun g => by
        dsimp only [term, coeff, α, β]; split_ifs <;> first | omega | (simp; done) | (simp; positivity)
    have hadd : term = (fun g => if g ≤ G then term g else 0) + (fun g => if G < g then term g else 0) := by
      ext g; simp only [Pi.add_apply]; by_cases h : g ≤ G
      · rw [if_pos h, if_neg (not_lt.mpr h), add_zero]
      · rw [if_neg h, if_pos (not_le.mp h), zero_add]
    have hts : Mseries = (∑' g, if g ≤ G then term g else 0) + ∑' g, if G < g then term g else 0 := by
      change ∑' g, term g = _; conv_lhs => rw [hadd]; exact hf.tsum_add ht
    rw [hts]; congr 1
    rw [tsum_eq_sum (s := Icc 1 G)]
    · exact sum_congr rfl fun g hg => if_pos (mem_Icc.mp hg).2
    · intro g hg; simp only [mem_Icc, not_and_or, not_le] at hg
      rcases hg with h0 | hgt
      · obtain rfl : g = 0 := by omega
        simp [term]
      · exact if_neg (by omega)
  have hhead : |∑ g ∈ Icc 1 G, (coeff g * inner g - term g)| ≤ 32 * (Q : ℝ) ^ 4 / (B : ℝ) ^ 63 * LX ^ 2 := by
    calc |∑ g ∈ Icc 1 G, _| ≤ ∑ g ∈ Icc 1 G, |coeff g * inner g - term g| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ g ∈ Icc 1 G, (32 * (Q : ℝ) ^ 4 / (B : ℝ) ^ 63 * LX) * (1 / g) := sum_le_sum fun g hg => by
          have hg1 := (mem_Icc.mp hg).1; have hgG := (mem_Icc.mp hg).2
          rw [show coeff g * inner g - term g = coeff g * (inner g - Lseries α g * Lseries β g) by
                dsimp only [term]; rw [if_neg (by omega)]; ring, abs_mul]
          have h2 := abs_inner_sub_Lprod_le (A := A) (σ := σ) (b := b) hQ hQ4 hB hBD₁ hBD₂ hg1 hgG
          have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (B ^ 63 : ℕ)) (Nat.cast_le.mpr hB63X)
          have h2' : |inner g - Lseries α g * Lseries β g| ≤ 32 * (Q : ℝ) ^ 4 * g / (B : ℝ) ^ 63 * LX := by
            have : 0 ≤ 32 * (Q : ℝ) ^ 4 * g / (B : ℝ) ^ 63 := by positivity
            dsimp only [LX]; nlinarith
          have hm := mul_le_mul (hcoeff_bd g) h2' (abs_nonneg _) (by positivity)
          have : (g : ℝ) ≠ 0 := by positivity
          linarith [show (1 / (g : ℝ) ^ 2) * (32 * (Q : ℝ) ^ 4 * g / (B : ℝ) ^ 63 * LX) =
            (32 * (Q : ℝ) ^ 4 / (B : ℝ) ^ 63 * LX) * (1 / g) by field_simp]
      _ = (32 * (Q : ℝ) ^ 4 / (B : ℝ) ^ 63 * LX) * ∑ g ∈ Icc 1 G, (1 : ℝ) / g := by rw [← mul_sum]
      _ ≤ 32 * (Q : ℝ) ^ 4 / (B : ℝ) ^ 63 * LX ^ 2 := by
          have hsum : ∑ g ∈ Icc 1 G, (1 : ℝ) / g ≤ LX := le_trans (sum_inv_le_one_add_log G hB32p)
            (by dsimp only [LX]; linarith [Real.log_le_log (by positivity : (0 : ℝ) < G) (Nat.cast_le.mpr hB32X)])
          have : 0 ≤ 32 * (Q : ℝ) ^ 4 / (B : ℝ) ^ 63 * LX := by positivity
          nlinarith
  have hfin_tail : |∑ g ∈ Ioc G (B ^ 63), coeff g * inner g| ≤ (Q : ℝ) ^ 4 / (B : ℝ) ^ 32 * LX ^ 2 := by
    have hin : ∀ g, |inner g| ≤ (Q : ℝ) ^ 2 * LX ^ 2 := fun g => by
      dsimp only [inner]
      calc |∑ q ∈ _, _| ≤ ∑ q ∈ _, |_| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ q ∈ Icc 1 D₁ ×ˢ Icc 1 D₂, ((Q : ℝ) / q.1) * ((Q : ℝ) / q.2) :=
            le_trans (sum_le_sum fun q _ => by
              rw [abs_mul, abs_div, abs_div, abs_of_nonneg (a := (q.1 : ℝ)) (Nat.cast_nonneg _),
                  abs_of_nonneg (a := (q.2 : ℝ)) (Nat.cast_nonneg _)]
              exact mul_le_mul (by gcongr; exact_mod_cast abs_alphaW_le hQ b (g * q.1))
                (by gcongr; exact_mod_cast abs_betaW_le hQ A σ b (g * q.2)) (by positivity) (by positivity))
              (sum_le_sum_of_subset_of_nonneg (fun q hq => by
                simp only [mem_filter, mem_product, mem_Icc] at hq ⊢
                exact ⟨⟨hq.1.1.1, le_trans hq.1.1.2 (Nat.div_le_self D₁ g)⟩,
                       ⟨hq.1.2.1, le_trans hq.1.2.2 (Nat.div_le_self D₂ g)⟩⟩) (fun _ _ _ => by positivity))
        _ = ((Q : ℝ) * ∑ n₁ ∈ Icc 1 D₁, (1 : ℝ) / n₁) * ((Q : ℝ) * ∑ n₂ ∈ Icc 1 D₂, (1 : ℝ) / n₂) := by
            rw [sum_product, mul_sum, sum_mul]; refine sum_congr rfl fun _ _ => ?_
            rw [mul_sum, mul_sum]; exact sum_congr rfl fun _ _ => by ring
        _ ≤ ((Q : ℝ) * LX) * ((Q : ℝ) * LX) := by
            have h1 : ∑ n₁ ∈ Icc 1 D₁, (1 : ℝ) / n₁ ≤ LX := by
              dsimp only [LX]; linarith [sum_inv_le_one_add_log D₁ hD₁p, Real.log_le_log (by positivity : (0 : ℝ) < D₁) (Nat.cast_le.mpr hD₁X)]
            have h2 : ∑ n₂ ∈ Icc 1 D₂, (1 : ℝ) / n₂ ≤ LX := by
              dsimp only [LX]; linarith [sum_inv_le_one_add_log D₂ hD₂p, Real.log_le_log (by positivity : (0 : ℝ) < D₂) (Nat.cast_le.mpr hD₂X)]
            exact mul_le_mul (by gcongr) (by gcongr) (mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)) (by positivity)
        _ = (Q : ℝ) ^ 2 * LX ^ 2 := by ring
    have hQ24 : (Q : ℝ) ^ 2 ≤ (Q : ℝ) ^ 4 := pow_le_pow_right₀ (by exact_mod_cast hQ) (by norm_num)
    calc |∑ g ∈ Ioc G (B ^ 63), coeff g * inner g| ≤ ∑ g ∈ Ioc G (B ^ 63), |coeff g * inner g| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ g ∈ Ioc G (B ^ 63), ((Q : ℝ) ^ 2 * LX ^ 2) * (1 / (g : ℝ) ^ 2) := sum_le_sum fun g _ => by
          rw [abs_mul]; linarith [mul_le_mul (hcoeff_bd g) (hin g) (abs_nonneg _) (by positivity),
            show 1 / (g : ℝ) ^ 2 * ((Q : ℝ) ^ 2 * LX ^ 2) = (Q : ℝ) ^ 2 * LX ^ 2 * (1 / (g : ℝ) ^ 2) by ring]
      _ = ((Q : ℝ) ^ 2 * LX ^ 2) * ∑ g ∈ Ioc G (B ^ 63), (1 : ℝ) / (g : ℝ) ^ 2 := by rw [← mul_sum]
      _ ≤ ((Q : ℝ) ^ 2 * LX ^ 2) * (1 / (B : ℝ) ^ 32) := by gcongr; simpa [G] using sum_inv_sq_Ioc_le G (B ^ 63) hB32p
      _ = (Q : ℝ) ^ 2 / (B : ℝ) ^ 32 * LX ^ 2 := by ring
      _ ≤ (Q : ℝ) ^ 4 / (B : ℝ) ^ 32 * LX ^ 2 := by gcongr
  have hinf_tail : |∑' g : ℕ, (if G < g then term g else 0)| ≤ 9 * (Q : ℝ) ^ 4 / (B : ℝ) ^ 32 * LX ^ 2 := by
    have hbd : ∀ g : ℕ, ‖if G < g then term g else 0‖ ≤ 9 * (Q : ℝ) ^ 4 * (if G < g then (1 : ℝ) / (g : ℝ) ^ 2 else 0) :=
      fun g => by
        split_ifs with h
        · simpa [term, coeff, α, β, show g ≠ 0 by omega] using mainTerm_norm_le hQ hQ4 A σ b g
        · simp
    have hsi : Summable (fun g : ℕ => if G < g then (1 : ℝ) / (g : ℝ) ^ 2 else 0) :=
      Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun _ => by split_ifs <;> first | omega | exact le_rfl | positivity) summable_inv_sq
    have hst := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd (hsi.mul_left _)
    have h1 : |∑' g : ℕ, (if G < g then term g else 0)| ≤ 9 * (Q : ℝ) ^ 4 / (B : ℝ) ^ 32 :=
      calc |∑' g : ℕ, _| = ‖∑' g : ℕ, _‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' g : ℕ, ‖_‖ := norm_tsum_le_tsum_norm hst
        _ ≤ ∑' g : ℕ, 9 * (Q : ℝ) ^ 4 * (if G < g then (1 : ℝ) / (g : ℝ) ^ 2 else 0) := hst.tsum_le_tsum hbd (hsi.mul_left _)
        _ = 9 * (Q : ℝ) ^ 4 * ∑' g : ℕ, (if G < g then (1 : ℝ) / (g : ℝ) ^ 2 else 0) := tsum_mul_left
        _ ≤ 9 * (Q : ℝ) ^ 4 * (1 / (B : ℝ) ^ 32) := by gcongr; simpa [G] using tsum_inv_sq_tail_le G hB32p
        _ = 9 * (Q : ℝ) ^ 4 / (B : ℝ) ^ 32 := by ring
    have : 1 ≤ LX ^ 2 := by nlinarith
    have : 0 ≤ 9 * (Q : ℝ) ^ 4 / (B : ℝ) ^ 32 := by positivity
    nlinarith
  rw [show Smain - Mseries = (∑ g ∈ Icc 1 G, (coeff g * inner g - term g)) +
        ((∑ g ∈ Ioc G (B ^ 63), coeff g * inner g) - ∑' g : ℕ, (if G < g then term g else 0)) by
      rw [hSmain_eq, hIcc_sp, sum_union hIcc_dj, hMsp, sum_sub_distrib]; ring]
  have hrhs : 32 * (Q : ℝ) ^ 4 / (B : ℝ) ^ 63 * LX ^ 2 + (Q : ℝ) ^ 4 / (B : ℝ) ^ 32 * LX ^ 2 +
      9 * (Q : ℝ) ^ 4 / (B : ℝ) ^ 32 * LX ^ 2 = (32 * (Q : ℝ) ^ 4 / (B : ℝ) ^ 63 + 10 * (Q : ℝ) ^ 4 / (B : ℝ) ^ 32) * LX ^ 2 := by ring
  change |∑ g ∈ Icc 1 G, _ + (∑ g ∈ Ioc G (B ^ 63), _ - ∑' g, _)| ≤
    (32 * (Q : ℝ) ^ 4 / (B : ℝ) ^ 63 + 10 * (Q : ℝ) ^ 4 / (B : ℝ) ^ 32) * LX ^ 2
  linarith [abs_add_le (∑ g ∈ Icc 1 G, (coeff g * inner g - term g))
    ((∑ g ∈ Ioc G (B ^ 63), coeff g * inner g) - ∑' g : ℕ, (if G < g then term g else 0)),
    abs_sub (∑ g ∈ Ioc G (B ^ 63), coeff g * inner g) (∑' g : ℕ, (if G < g then term g else 0))]

private lemma regionISum_eq_R1 {A Q b Y Z D₁ D₂ : ℕ} {σ : ℤ}
    (hD₁ : D₁ ≤ Y) (hD₂ : D₂ ≤ A * Y + 1)
    (hd1 : ∀ d₁ : ℕ, d₁ * d₁ < Y ↔ d₁ ≤ D₁) (hd2 : ∀ d₂ : ℕ, (d₂ * d₂ : ℤ) < (A * Y : ℤ) + σ ↔ d₂ ≤ D₂) :
    (regionISum A σ Q b Y Z : ℝ) =
      64 * ∑ p ∈ (Icc 1 D₁ ×ˢ Icc 1 D₂).filter (fun p => p.1 * p.2 ≤ Z),
        ((chi4 p.1 * chi4 p.2 * (countE1 A σ Q b Y p.1 p.2 : ℤ) : ℤ) : ℝ) := by
  dsimp only [regionISum]
  have hin : ∀ d₁ ∈ Icc 1 Y,
      ∑ d₂ ∈ Icc 1 (A * Y + 1), (if d₁ * d₁ < Y ∧ (d₂ * d₂ : ℤ) < (A * Y : ℤ) + σ ∧ d₁ * d₂ ≤ Z then
          chi4 d₁ * chi4 d₂ * (countE1 A σ Q b Y d₁ d₂ : ℤ) else 0) =
      if d₁ ≤ D₁ then ∑ d₂ ∈ Icc 1 D₂,
        (if d₁ * d₂ ≤ Z then chi4 d₁ * chi4 d₂ * (countE1 A σ Q b Y d₁ d₂ : ℤ) else 0) else 0 := fun d₁ _ => by
    by_cases h1 : d₁ ≤ D₁
    · rw [if_pos h1, ← sum_subset (Icc_subset_Icc_right hD₂)]
      · exact sum_congr rfl fun d₂ hd => by simp [(hd1 d₁).mpr h1, (hd2 d₂).mpr (mem_Icc.mp hd).2]
      · intro d₂ hd hnot
        simp [show ¬((d₂ * d₂ : ℤ) < (A * Y : ℤ) + σ) from fun h => hnot (mem_Icc.mpr ⟨(mem_Icc.mp hd).1, (hd2 d₂).mp h⟩)]
    · rw [if_neg h1]; exact sum_eq_zero fun _ _ => by simp [show ¬(d₁ * d₁ < Y) from fun h => h1 ((hd1 d₁).mp h)]
  have hint : ∑ d₁ ∈ Icc 1 Y, ∑ d₂ ∈ Icc 1 (A * Y + 1),
        (if d₁ * d₁ < Y ∧ (d₂ * d₂ : ℤ) < (A * Y : ℤ) + σ ∧ d₁ * d₂ ≤ Z then
          chi4 d₁ * chi4 d₂ * (countE1 A σ Q b Y d₁ d₂ : ℤ) else 0) =
      ∑ p ∈ (Icc 1 D₁ ×ˢ Icc 1 D₂).filter (fun p => p.1 * p.2 ≤ Z),
        chi4 p.1 * chi4 p.2 * (countE1 A σ Q b Y p.1 p.2 : ℤ) := by
    rw [sum_congr rfl hin, ← sum_subset (Icc_subset_Icc_right hD₁)]
    · rw [sum_filter, sum_product]; exact sum_congr rfl fun d₁ hd => if_pos (mem_Icc.mp hd).2
    · intro d₁ hd hnot; exact if_neg fun h => hnot (mem_Icc.mpr ⟨(mem_Icc.mp hd).1, h⟩)
  rw [hint]; push_cast; rfl

private lemma regionI_size_bounds {A B X Y : ℕ} {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (hA : 2 ≤ A) (hB : 2 ≤ B) (hAB : A ≤ B)
    (hBX : B ^ 128 ≤ X) (hXB : X < (2 * B) ^ 128) (hAY : |((A * Y : ℕ) : ℝ) - X| ≤ 2 * A) :
    let D₁ := Nat.sqrt (Y - 1); let D₂ := if σ = 1 then Nat.sqrt (A * Y) else Nat.sqrt (A * Y - 2)
    1 ≤ X ∧ Y ≤ X ∧ B ^ 63 ≤ D₁ ∧ B ^ 63 ≤ D₂ ∧ D₁ ≤ Y ∧ D₂ ≤ A * Y + 1 ∧
    D₁ ≤ X ∧ D₂ ≤ X ∧ D₁ ≤ 2 ^ 64 * B ^ 64 ∧ D₂ ≤ 2 ^ 65 * B ^ 64 ∧
    (∀ d₁ : ℕ, d₁ * d₁ < Y ↔ d₁ ≤ D₁) ∧ (∀ d₂ : ℕ, (d₂ * d₂ : ℤ) < (A * Y : ℤ) + σ ↔ d₂ ≤ D₂) := by
  intro D₁ D₂; have hBp : 0 < B := by omega
  have h2B : 2 * B ≤ B ^ 128 := le_trans (by nlinarith : 2 * B ≤ B ^ 2) (Nat.pow_le_pow_right hBp (by norm_num))
  have h2AX : 2 * A ≤ X := le_trans (by omega) (le_trans h2B hBX)
  have hXp : 1 ≤ X := le_trans (Nat.one_le_pow 128 B hBp) hBX
  have hAY_lo : B ^ 128 - 2 * B ≤ A * Y := by
    have h1 : (X : ℝ) - 2 * A ≤ ((A * Y : ℕ) : ℝ) := by linarith [(abs_le.mp hAY).1]
    have h2 : ((B ^ 128 - 2 * B : ℕ) : ℝ) ≤ (X : ℝ) - 2 * A := by
      rw [Nat.cast_sub h2B]
      have hBXr : ((B ^ 128 : ℕ) : ℝ) ≤ X := Nat.cast_le.mpr hBX
      have hABr : (A : ℝ) ≤ B := Nat.cast_le.mpr hAB; push_cast at hBXr ⊢; linarith
    exact_mod_cast le_trans h2 h1
  have hAY_hi : A * Y ≤ X + 2 * A := by
    have : ((A * Y : ℕ) : ℝ) ≤ (X : ℝ) + 2 * A := by linarith [(abs_le.mp hAY).2]
    exact_mod_cast this
  have hB126_Y : B ^ 126 < Y := by
    have h4 : 4 ≤ B ^ 126 := le_trans (show 2 ^ 2 ≤ 2 ^ 126 from Nat.pow_le_pow_right (by norm_num) (by norm_num)) (Nat.pow_le_pow_left hB 126)
    have h1 : B * B ^ 126 + 2 * B < B ^ 128 := by rw [show B ^ 128 = B * B * B ^ 126 by ring]; nlinarith
    exact lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hAB)
      (lt_of_lt_of_le (by omega : B * B ^ 126 < B ^ 128 - 2 * B) hAY_lo)) (Nat.zero_le A)
  have hAY_ge : B ^ 126 + 2 ≤ A * Y := by
    have : 2 * B ^ 126 < A * Y := by nlinarith
    have := Nat.one_le_pow 126 B hBp; omega
  have hYX : Y ≤ X := by nlinarith
  have hsqB : B ^ 63 * B ^ 63 = B ^ 126 := by ring
  have hD₁Y : D₁ ≤ Y := le_trans (Nat.sqrt_le_self _) (Nat.sub_le Y 1)
  have hD₂sq : D₂ * D₂ ≤ A * Y := by
    dsimp only [D₂]; split_ifs
    · exact Nat.sqrt_le _
    · exact le_trans (Nat.sqrt_le _) (Nat.sub_le _ _)
  have hD₁_bd : D₁ ≤ 2 ^ 64 * B ^ 64 := by
    have h2 : (2 * B) ^ 128 = (2 ^ 64 * B ^ 64) * (2 ^ 64 * B ^ 64) := by rw [mul_pow, mul_mul_mul_comm, ← pow_add, ← pow_add]
    have hlt2 : D₁ * D₁ < (2 ^ 64 * B ^ 64) * (2 ^ 64 * B ^ 64) := by
      rw [← h2]; exact lt_of_le_of_lt (Nat.sqrt_le _) (lt_of_le_of_lt (Nat.sub_le Y 1) (lt_of_le_of_lt hYX hXB))
    by_contra hlt; push Not at hlt; exact not_lt_of_ge (Nat.mul_le_mul hlt.le hlt.le) hlt2
  have hD₂_bd : D₂ ≤ 2 ^ 65 * B ^ 64 := by
    have h2 : 4 * (2 * B) ^ 128 = (2 ^ 65 * B ^ 64) * (2 ^ 65 * B ^ 64) := by
      rw [mul_pow, mul_mul_mul_comm, ← pow_add, ← pow_add, show (4 : ℕ) = 2 ^ 2 by norm_num, ← mul_assoc, ← pow_add]
    have hlt2 : D₂ * D₂ < (2 ^ 65 * B ^ 64) * (2 ^ 65 * B ^ 64) := by
      rw [← h2]; have h2X : A * Y ≤ 2 * X := by omega
      have h2XB : 2 * X < 4 * (2 * B) ^ 128 := by
        linarith only [Nat.mul_lt_mul_of_pos_left hXB (by norm_num : 0 < 2), Nat.pow_pos (a := 2 * B) (n := 128) (by omega)]
      exact lt_of_le_of_lt hD₂sq (lt_of_le_of_lt h2X h2XB)
    by_contra hlt; push Not at hlt; exact not_lt_of_ge (Nat.mul_le_mul hlt.le hlt.le) hlt2
  refine ⟨hXp, hYX, Nat.le_sqrt.mpr (by omega), by dsimp only [D₂]; split_ifs <;> rw [Nat.le_sqrt] <;> omega,
    hD₁Y, by dsimp only [D₂]; split_ifs <;> exact le_trans (Nat.sqrt_le_self _) (by omega),
    le_trans hD₁Y hYX, by have : A * Y ≤ 2 * X := by omega
                          have : 2 ≤ X := le_trans (Nat.le_self_pow (by norm_num) 2) (le_trans (Nat.pow_le_pow_left hB 128) hBX)
                          nlinarith,
    hD₁_bd, hD₂_bd, fun d₁ => by dsimp only [D₁]; rw [Nat.le_sqrt]; omega, fun d₂ => by
      dsimp only [D₂]; rcases hσ with rfl | rfl
      · simp only [ite_true, Nat.le_sqrt]; omega
      · simp only [show (-1 : ℤ) ≠ 1 by decide, ite_false, Nat.le_sqrt]; omega⟩

private lemma regionI_eval_B {Q b A B X Y : ℕ} {σ : ℤ}
    (hQ : 1 ≤ Q) (hQ4 : 4 ∣ Q) (hσ : σ = 1 ∨ σ = -1) (hA : 2 ≤ A) (hA2 : ∃ v, A = 2 ^ v)
    (hB : 2 ≤ B) (hAB : A ≤ B) (hBX : B ^ 128 ≤ X) (hXB : X < (2 * B) ^ 128)
    (hAY : |((A * Y : ℕ) : ℝ) - X| ≤ 2 * A) :
    |(regionISum A σ Q b Y (B ^ 126) : ℝ) - mainCoeff A σ Q b * X| ≤
      (2 : ℝ) ^ 142 * (Q : ℝ) ^ 4 * (X : ℝ) ^ ((63 : ℝ) / 64) * (1 + Real.log X) ^ 2 := by
  have hBp : 0 < B := by omega
  let D₁ := Nat.sqrt (Y - 1); let D₂ := if σ = 1 then Nat.sqrt (A * Y) else Nat.sqrt (A * Y - 2)
  obtain ⟨hXp, hYX, hBD₁, hBD₂, hD₁Y, hD₂AY, hD₁X, hD₂X, hD₁bd, hD₂bd, hd1, hd2⟩ :=
    regionI_size_bounds hσ hA hB hAB hBX hXB hAY
  have hD₁p : 1 ≤ D₁ := le_trans (Nat.one_le_pow 63 B hBp) hBD₁
  have hD₂p : 1 ≤ D₂ := le_trans (Nat.one_le_pow 63 B hBp) hBD₂
  let Z := B ^ 126; let R1 := (Icc 1 D₁ ×ˢ Icc 1 D₂).filter (fun p => p.1 * p.2 ≤ Z)
  let α := alphaW Q b; let β := betaW A σ Q b; let LX := 1 + Real.log (X : ℝ)
  let Mseries := ∑' g : ℕ, if g = 0 then (0 : ℝ) else ((μ g : ℤ) : ℝ) / (g : ℝ) ^ 2 * Lseries α g * Lseries β g
  let Smain := ∑ p ∈ R1, if p.1.gcd p.2 = 1 then ((α p.1 : ℝ) * β p.2) / ((p.1 : ℝ) * p.2) else 0
  let SL := ∑ p ∈ R1, if p.1.gcd p.2 = 1 then ((α p.1 : ℝ) * β p.2) / ((Q : ℝ) * p.2) * Lstar A p.1 p.2 else 0
  let Eround := ∑ p ∈ R1, (((chi4 p.1 * chi4 p.2 * (countE1 A σ Q b Y p.1 p.2 : ℤ) : ℤ) : ℝ) -
    if p.1.gcd p.2 = 1 then ((α p.1 : ℝ) * β p.2) / ((Q : ℝ) * p.2) * ((Y : ℝ) / p.1 - Lstar A p.1 p.2) else 0)
  have hdecomp : (regionISum A σ Q b Y Z : ℝ) - mainCoeff A σ Q b * X =
      (64 * Eround - 64 * SL) + ((64 * (Y : ℝ) / Q) * (Smain - Mseries) + (64 / (Q : ℝ)) * ((Y : ℝ) - (X : ℝ) / A) * Mseries) := by
    have hsum : ∑ p ∈ R1, ((chi4 p.1 * chi4 p.2 * (countE1 A σ Q b Y p.1 p.2 : ℤ) : ℤ) : ℝ) = ((Y : ℝ) / Q) * Smain - SL + Eround := by
      have h1 : ((Y : ℝ) / Q) * Smain - SL = ∑ p ∈ R1, if p.1.gcd p.2 = 1 then
          ((α p.1 : ℝ) * β p.2) / ((Q : ℝ) * p.2) * ((Y : ℝ) / p.1 - Lstar A p.1 p.2) else 0 := by
        dsimp only [Smain, SL]; rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by split_ifs <;> ring
      dsimp only [Eround]; rw [sum_sub_distrib, h1]; ring
    rw [regionISum_eq_R1 hD₁Y hD₂AY hd1 hd2, hsum, mainCoeff]
    change 64 * (((Y : ℝ) / Q) * Smain - SL + Eround) - (64 / ((Q : ℝ) * A) * Mseries) * X = _; ring
  let E0 : ℝ := (Q : ℝ) ^ 4 * (B : ℝ) ^ 126 * LX ^ 2
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ24 : (Q : ℝ) ^ 2 ≤ (Q : ℝ) ^ 4 := pow_le_pow_right₀ hQ1 (by norm_num)
  have hQ14 : (1 : ℝ) ≤ (Q : ℝ) ^ 4 := one_le_pow₀ hQ1
  have hLX1 : 1 ≤ LX := by dsimp only [LX]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ X by exact_mod_cast hXp)]
  have hLX12 : LX ≤ LX ^ 2 := by nlinarith
  have hLX2 : 1 ≤ LX ^ 2 := by nlinarith
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hB126 : (1 : ℝ) ≤ (B : ℝ) ^ 126 := one_le_pow₀ hB1
  have hB64 : (B : ℝ) ^ 64 ≤ (B : ℝ) ^ 126 := pow_le_pow_right₀ hB1 (by norm_num)
  have hB65 : (B : ℝ) ^ 65 ≤ (B : ℝ) ^ 126 := pow_le_pow_right₀ hB1 (by norm_num)
  have hB96 : (B : ℝ) ^ 96 ≤ (B : ℝ) ^ 126 := pow_le_pow_right₀ hB1 (by norm_num)
  have hE1 : |64 * Eround| ≤ 256 * E0 := by
    have hEr : |Eround| ≤ 4 * (B : ℝ) ^ 126 * LX := by
      calc |Eround| ≤ ∑ p ∈ R1, |_| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ R1, (4 : ℝ) := sum_le_sum fun p hp => by
            simp only [R1, mem_filter, mem_product, mem_Icc] at hp
            exact countE1_approx hQ hA hA2 hσ hp.1.1.1 hp.1.2.1 ((hd1 p.1).mpr hp.1.1.2) ((hd2 p.2).mpr hp.1.2.2)
        _ = 4 * ∑ _p ∈ R1, (1 : ℝ) := by rw [mul_sum]; simp
        _ ≤ 4 * ((Z : ℝ) * (1 + Real.log Z)) := by gcongr; exact sum_one_R1_le D₁ D₂ Z (Nat.one_le_pow 126 B hBp)
        _ ≤ 4 * (B : ℝ) ^ 126 * LX := by
            have hZX : Z ≤ X := le_trans (Nat.pow_le_pow_right hBp (by norm_num)) hBX
            have hlog := Real.log_le_log (by positivity : (0 : ℝ) < Z) (Nat.cast_le.mpr hZX)
            have hZeq : (Z : ℝ) = (B : ℝ) ^ 126 := by dsimp only [Z]; rw [Nat.cast_pow]
            rw [hZeq] at hlog ⊢; rw [mul_assoc]; dsimp only [LX]; gcongr
    rw [abs_mul, abs_of_pos (a := (64 : ℝ)) (by norm_num)]
    have hE0' : (B : ℝ) ^ 126 * LX ≤ E0 := by
      dsimp only [E0]; calc (B : ℝ) ^ 126 * LX = 1 * (B : ℝ) ^ 126 * LX := by ring
        _ ≤ _ := by gcongr
    linarith only [hEr, hE0']
  have hE2 : |64 * SL| ≤ (2 : ℝ) ^ 73 * E0 := by
    have hSL := abs_sum_Lstar_le (A := A) (σ := σ) (b := b) (Z := Z) hQ hQ4 (by omega) hD₁p hD₂p
    have hsq1 : (1 + Real.log (D₁ : ℝ)) ^ 2 ≤ LX ^ 2 := by
      dsimp only [LX]
      nlinarith only [Real.log_le_log (by positivity : (0 : ℝ) < D₁) (Nat.cast_le.mpr hD₁X),
        Real.log_nonneg (show (1 : ℝ) ≤ D₁ by exact_mod_cast hD₁p)]
    have hsq2 : (1 + Real.log (D₂ : ℝ)) ^ 2 ≤ LX ^ 2 := by
      dsimp only [LX]
      nlinarith only [Real.log_le_log (by positivity : (0 : ℝ) < D₂) (Nat.cast_le.mpr hD₂X),
        Real.log_nonneg (show (1 : ℝ) ≤ D₂ by exact_mod_cast hD₂p)]
    have hD1r : (D₁ : ℝ) ≤ (2 : ℝ) ^ 64 * (B : ℝ) ^ 64 := by
      have h := Nat.cast_le (α := ℝ).mpr hD₁bd; rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at h; exact h
    have hD2r : (D₂ : ℝ) ≤ (2 : ℝ) ^ 65 * (B : ℝ) ^ 64 := by
      have h := Nat.cast_le (α := ℝ).mpr hD₂bd; rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at h; exact h
    have hsumD : (D₁ : ℝ) + D₂ ≤ 3 * (2 : ℝ) ^ 64 * (B : ℝ) ^ 126 := by
      rw [show (2 : ℝ) ^ 65 = 2 * (2 : ℝ) ^ 64 by rw [show (65 : ℕ) = 1 + 64 by norm_num, pow_add, pow_one]] at hD2r
      calc (D₁ : ℝ) + D₂ ≤ (2 : ℝ) ^ 64 * (B : ℝ) ^ 64 + 2 * (2 : ℝ) ^ 64 * (B : ℝ) ^ 64 := add_le_add hD1r hD2r
        _ = 3 * (2 : ℝ) ^ 64 * (B : ℝ) ^ 64 := by generalize (2 : ℝ) ^ 64 = t; ring
        _ ≤ 3 * (2 : ℝ) ^ 64 * (B : ℝ) ^ 126 := mul_le_mul_of_nonneg_left hB64 (by positivity)
    rw [abs_mul, abs_of_pos (a := (64 : ℝ)) (by norm_num)]
    have hc73 : (128 : ℝ) * 3 * (2 : ℝ) ^ 64 ≤ (2 : ℝ) ^ 73 := by
      rw [show (73 : ℕ) = 9 + 64 by norm_num, pow_add]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    calc 64 * |SL| ≤ 64 * (2 * (Q : ℝ) ^ 2 * ((D₁ : ℝ) * LX ^ 2 + (D₂ : ℝ) * LX ^ 2)) :=
          mul_le_mul_of_nonneg_left (le_trans hSL (by gcongr)) (by norm_num)
      _ = 128 * (Q : ℝ) ^ 2 * ((D₁ : ℝ) + D₂) * LX ^ 2 := by ring
      _ ≤ 128 * (Q : ℝ) ^ 2 * (3 * (2 : ℝ) ^ 64 * (B : ℝ) ^ 126) * LX ^ 2 := by gcongr
      _ = (128 * 3 * (2 : ℝ) ^ 64) * ((Q : ℝ) ^ 2 * (B : ℝ) ^ 126 * LX ^ 2) := by generalize (2 : ℝ) ^ 64 = t; ring
      _ ≤ (2 : ℝ) ^ 73 * E0 := mul_le_mul hc73 (by dsimp only [E0]; gcongr) (by positivity) (by positivity)
  have hE3 : |(64 * (Y : ℝ) / Q) * (Smain - Mseries)| ≤ (2 : ℝ) ^ 141 * E0 := by
    have hSm := abs_Smain_sub_series_le (A := A) (σ := σ) (b := b) hQ hQ4 hB hBD₁ hBD₂ hD₁X hD₂X hBX
    have hY_ub : (Y : ℝ) ≤ (2 : ℝ) ^ 128 * (B : ℝ) ^ 128 := by
      have h := Nat.cast_le (α := ℝ).mpr (le_trans hYX hXB.le); rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, mul_pow] at h; exact h
    have hYQ : 64 * (Y : ℝ) / Q ≤ 64 * (2 : ℝ) ^ 128 * (B : ℝ) ^ 128 := by
      calc 64 * (Y : ℝ) / Q ≤ 64 * (Y : ℝ) / 1 := by gcongr
        _ = 64 * (Y : ℝ) := div_one _
        _ ≤ 64 * ((2 : ℝ) ^ 128 * (B : ℝ) ^ 128) := by gcongr
        _ = _ := by rw [mul_assoc]
    have hpa : (B : ℝ) ^ 128 * (32 * (Q : ℝ) ^ 4 / (B : ℝ) ^ 63 + 10 * (Q : ℝ) ^ 4 / (B : ℝ) ^ 32) =
        32 * (Q : ℝ) ^ 4 * (B : ℝ) ^ 65 + 10 * (Q : ℝ) ^ 4 * (B : ℝ) ^ 96 := by
      have : (B : ℝ) ≠ 0 := by positivity
      field_simp
    have hple : 32 * (Q : ℝ) ^ 4 * (B : ℝ) ^ 65 + 10 * (Q : ℝ) ^ 4 * (B : ℝ) ^ 96 ≤ 42 * (Q : ℝ) ^ 4 * (B : ℝ) ^ 126 := by
      have h1 : 32 * (Q : ℝ) ^ 4 * (B : ℝ) ^ 65 ≤ 32 * (Q : ℝ) ^ 4 * (B : ℝ) ^ 126 := by gcongr
      have h2 : 10 * (Q : ℝ) ^ 4 * (B : ℝ) ^ 96 ≤ 10 * (Q : ℝ) ^ 4 * (B : ℝ) ^ 126 := by gcongr
      linarith only [h1, h2]
    rw [abs_mul, abs_of_nonneg (a := 64 * (Y : ℝ) / Q) (by positivity)]
    calc 64 * (Y : ℝ) / Q * |Smain - Mseries|
        ≤ (64 * (2 : ℝ) ^ 128 * (B : ℝ) ^ 128) *
            ((32 * (Q : ℝ) ^ 4 / (B : ℝ) ^ 63 + 10 * (Q : ℝ) ^ 4 / (B : ℝ) ^ 32) * LX ^ 2) :=
          mul_le_mul hYQ hSm (abs_nonneg _) (by positivity)
      _ = 64 * (2 : ℝ) ^ 128 * ((B : ℝ) ^ 128 * (32 * (Q : ℝ) ^ 4 / (B : ℝ) ^ 63 + 10 * (Q : ℝ) ^ 4 / (B : ℝ) ^ 32)) * LX ^ 2 := by
          generalize (2 : ℝ) ^ 128 = t; ring
      _ ≤ 64 * (2 : ℝ) ^ 128 * (42 * (Q : ℝ) ^ 4 * (B : ℝ) ^ 126) * LX ^ 2 := by rw [hpa]; gcongr
      _ = (64 * 42 * (2 : ℝ) ^ 128) * E0 := by dsimp only [E0]; generalize (2 : ℝ) ^ 128 = t; ring
      _ ≤ (2 : ℝ) ^ 141 * E0 := mul_le_mul_of_nonneg_right (by
          rw [show (141 : ℕ) = 13 + 128 by norm_num, pow_add]
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
  have hE4 : |(64 / (Q : ℝ)) * ((Y : ℝ) - (X : ℝ) / A) * Mseries| ≤ 2304 * E0 := by
    have hYXA : |(Y : ℝ) - (X : ℝ) / A| ≤ 2 := by
      have hAp : (0 : ℝ) < A := by positivity
      rw [show (Y : ℝ) - (X : ℝ) / A = (((A * Y : ℕ) : ℝ) - X) / A by push_cast; field_simp,
          abs_div, abs_of_pos hAp, div_le_iff₀ hAp]; exact hAY
    rw [abs_mul, abs_mul, abs_of_nonneg (a := 64 / (Q : ℝ)) (by positivity)]
    have h1 := mul_le_mul (mul_le_mul (le_trans (by gcongr : 64 / (Q : ℝ) ≤ 64 / 1) (div_one _).le) hYXA (abs_nonneg _) (by positivity))
      (abs_tsum_mainSeries_le hQ hQ4 A σ b) (abs_nonneg _) (by positivity)
    have h2 : (Q : ℝ) ^ 4 ≤ E0 := by dsimp only [E0]; calc (Q : ℝ) ^ 4 = (Q : ℝ) ^ 4 * 1 * 1 := by ring
                                                       _ ≤ _ := by gcongr
    linarith only [h1, h2]
  have hB126_rpow : (B : ℝ) ^ 126 ≤ (X : ℝ) ^ ((63 : ℝ) / 64) := by
    rw [show (B : ℝ) ^ 126 = ((B : ℝ) ^ (128 : ℕ)) ^ ((63 : ℝ) / 64) by
      rw [← Real.rpow_natCast (B : ℝ) 128, ← Real.rpow_mul (Nat.cast_nonneg B)]; norm_num]
    exact Real.rpow_le_rpow (by positivity) (by have h := Nat.cast_le (α := ℝ).mpr hBX; rw [Nat.cast_pow] at h; exact h) (by norm_num)
  have hE0_le : E0 ≤ (Q : ℝ) ^ 4 * (X : ℝ) ^ ((63 : ℝ) / 64) * LX ^ 2 := by dsimp only [E0]; gcongr
  rw [hdecomp]
  have htri : |(64 * Eround - 64 * SL) + ((64 * (Y : ℝ) / Q) * (Smain - Mseries) +
      (64 / (Q : ℝ)) * ((Y : ℝ) - (X : ℝ) / A) * Mseries)| ≤ (256 + (2 : ℝ) ^ 73 + (2 : ℝ) ^ 141 + 2304) * E0 := by
    have t1 := abs_add_le (64 * Eround - 64 * SL)
      ((64 * (Y : ℝ) / Q) * (Smain - Mseries) + (64 / (Q : ℝ)) * ((Y : ℝ) - (X : ℝ) / A) * Mseries)
    have t2 := abs_sub (64 * Eround) (64 * SL)
    have t3 := abs_add_le ((64 * (Y : ℝ) / Q) * (Smain - Mseries)) ((64 / (Q : ℝ)) * ((Y : ℝ) - (X : ℝ) / A) * Mseries)
    generalize (2 : ℝ) ^ 73 = c73 at hE2 ⊢; generalize (2 : ℝ) ^ 141 = c141 at hE3 ⊢
    linarith only [t1, t2, t3, hE1, hE2, hE3, hE4]
  have hc142 : (256 : ℝ) + (2 : ℝ) ^ 73 + (2 : ℝ) ^ 141 + 2304 ≤ (2 : ℝ) ^ 142 := by
    have h1 : (2 : ℝ) ^ 73 ≤ (2 : ℝ) ^ 140 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h2 : (256 : ℝ) + 2304 ≤ (2 : ℝ) ^ 140 :=
      le_trans (by norm_num : (256 : ℝ) + 2304 ≤ (2 : ℝ) ^ 12) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h3 : (2 : ℝ) ^ 142 = (2 : ℝ) ^ 141 + 2 * (2 : ℝ) ^ 140 := by
      rw [show (142 : ℕ) = 2 + 140 by norm_num, show (141 : ℕ) = 1 + 140 by norm_num, pow_add, pow_add]
      generalize (2 : ℝ) ^ 140 = t; norm_num; ring
    generalize (2 : ℝ) ^ 73 = c73 at h1 ⊢; generalize (2 : ℝ) ^ 140 = c140 at h1 h2 h3
    generalize (2 : ℝ) ^ 141 = c141 at h3 ⊢; generalize (2 : ℝ) ^ 142 = c142 at h3 ⊢
    linarith only [h1, h2, h3]
  calc |(64 * Eround - 64 * SL) + _| ≤ (256 + (2 : ℝ) ^ 73 + (2 : ℝ) ^ 141 + 2304) * E0 := htri
    _ ≤ (2 : ℝ) ^ 142 * E0 := mul_le_mul_of_nonneg_right hc142 (by positivity)
    _ ≤ (2 : ℝ) ^ 142 * ((Q : ℝ) ^ 4 * (X : ℝ) ^ ((63 : ℝ) / 64) * LX ^ 2) := by gcongr
    _ = (2 : ℝ) ^ 142 * (Q : ℝ) ^ 4 * (X : ℝ) ^ ((63 : ℝ) / 64) * LX ^ 2 := by simp only [mul_assoc]

theorem regionI_eval :
    ∃ C_R : ℝ, 0 ≤ C_R ∧
      ∀ (Q b A : ℕ) (σ : ℤ) (m X Y : ℕ),
        1 ≤ Q → 4 ∣ Q → b % 4 = 1 →
        (σ = 1 ∨ σ = -1) → 2 ≤ A → (∃ v, A = 2 ^ v) →
        1 ≤ m → A ≤ 2 ^ m →
        (2 ^ m) ^ 128 ≤ X → X < (2 * 2 ^ m) ^ 128 →
        |((A * Y : ℕ) : ℝ) - (X : ℝ)| ≤ 2 * (A : ℝ) →
        |(regionISum A σ Q b Y ((2 ^ m) ^ 126) : ℝ) - mainCoeff A σ Q b * (X : ℝ)|
          ≤ C_R * (Q : ℝ) ^ 4 * (X : ℝ) ^ ((63 : ℝ) / 64) * (1 + Real.log (X : ℝ)) ^ 2 :=
  ⟨(2 : ℝ) ^ 142, by positivity, fun _ _ _ _ m _ _ hQ hQ4 _ hσ hA hA2 hm hAB hBX hXB hAY =>
    regionI_eval_B hQ hQ4 hσ hA hA2 (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hm)
      hAB hBX hXB hAY⟩

end RegionIBounds

end M3

namespace M4

open scoped BigOperators
open Filter Topology

abbrev RectSignedHyp (C₁ : ℝ) : Prop :=
  ∀ (Q d₂ : ℕ), 1 ≤ Q → 4 ∣ Q → 1 ≤ d₂ → Odd d₂ →
    ∀ (c : ℤ), Nat.Coprime c.natAbs d₂ → ∀ (a₁ b₁ a₂ b₂ : ℕ),
    let L := Nat.lcm Q d₂
    |∑ x ∈ Finset.Ioc a₁ b₁, ∑ y ∈ Finset.Ioc a₂ b₂,
        if ((x * y : ℕ) : ZMod L) = (c : ZMod L) then (chi4 x : ℝ) else 0|
      ≤ C₁ * (Q : ℝ) ^ 3 *
          ((((Finset.Ioc a₁ b₁).card + (Finset.Ioc a₂ b₂).card : ℝ) / L) * (tau L : ℝ) * (1 + Real.log L)
            + (tau L : ℝ) * (L : ℝ) ^ ((3 : ℝ) / 4) * (1 + Real.log L) ^ 3)

abbrev RectUnsignedHyp (C₂ : ℝ) : Prop :=
  ∀ (d₂ A : ℕ), 1 ≤ d₂ → Odd d₂ → Nat.Coprime A d₂ →
    ∀ (σ : ℤ), (σ = 1 ∨ σ = -1) → ∀ (a₁ b₁ a₂ b₂ : ℕ),
    (∑ x ∈ Finset.Ioc a₁ b₁, ∑ y ∈ Finset.Ioc a₂ b₂,
        if ((A * x * y : ℕ) : ZMod d₂) = (-σ : ZMod d₂) then (1 : ℝ) else 0)
      ≤ ((Finset.Ioc a₁ b₁).card : ℝ) * ((Finset.Ioc a₂ b₂).card : ℝ) / d₂
        + C₂ * ((((Finset.Ioc a₁ b₁).card + (Finset.Ioc a₂ b₂).card : ℝ) / d₂) * (tau d₂ : ℝ) * (1 + Real.log d₂)
            + (tau d₂ : ℝ) * (d₂ : ℝ) ^ ((3 : ℝ) / 4) * (1 + Real.log d₂) ^ 3)

abbrev RegionIHyp (mainCoeff : ℕ → ℤ → ℕ → ℕ → ℝ) : Prop :=
  ∃ C_R : ℝ, 0 ≤ C_R ∧
    ∀ (Q b A : ℕ) (σ : ℤ) (m X Y : ℕ),
      1 ≤ Q → 4 ∣ Q → b % 4 = 1 → (σ = 1 ∨ σ = -1) → 2 ≤ A → (∃ v, A = 2 ^ v) →
      1 ≤ m → A ≤ 2 ^ m → (2 ^ m) ^ 128 ≤ X → X < (2 * 2 ^ m) ^ 128 →
      |((A * Y : ℕ) : ℝ) - (X : ℝ)| ≤ 2 * (A : ℝ) →
      |(regionISum A σ Q b Y ((2 ^ m) ^ 126) : ℝ) - mainCoeff A σ Q b * (X : ℝ)|
        ≤ C_R * (Q : ℝ) ^ 4 * (X : ℝ) ^ ((63 : ℝ) / 64) * (1 + Real.log (X : ℝ)) ^ 2

/-! ## Section 1: Elementary Helper Lemmas -/

private lemma abs_chi4_le_one (n : ℕ) : |(chi4 n : ℝ)| ≤ 1 := by
  unfold chi4; split_ifs <;> norm_num

private lemma chi4_eq_zero_of_not_odd {n : ℕ} (h : ¬ Odd n) : chi4 n = 0 := by
  have h2 : n % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · exact h0
    · exact absurd ⟨n / 2, by omega⟩ h
  unfold chi4; split_ifs <;> omega

private lemma half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  rw [Real.log_inv] at h; linarith

private lemma one_add_log_le_mul_rpow (k : ℕ) (hk : 1 ≤ k) (x : ℝ) (hx : 1 ≤ x) :
    1 + Real.log x ≤ (k : ℝ) * x ^ ((1 : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hx_pos : (0 : ℝ) < x := by linarith
  set y : ℝ := x ^ ((1 : ℝ) / k)
  have hyk : y ^ k = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le, one_div_mul_cancel hk_pos.ne', Real.rpow_one]
  have hlog : Real.log x = (k : ℝ) * Real.log y := by rw [← hyk, Real.log_pow]
  have hle := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / k))
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

private lemma tau_le_two_mul_rpow_half (n : ℕ) (hn : 1 ≤ n) :
    (tau n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
  have hsub : n.divisors ⊆
      Finset.Icc 1 (Nat.sqrt n) ∪ (Finset.Icc 1 (Nat.sqrt n)).image (fun d => n / d) := by
    intro d hd; rw [Nat.mem_divisors] at hd
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd.1 (by omega)
    by_cases hle : d ≤ Nat.sqrt n
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hd1, hle⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n / d, Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd.1) hd1, ?_⟩, Nat.div_div_self hd.1 (by omega)⟩)
      by_contra hgt; push Not at hgt
      have hmul := Nat.mul_le_mul (show Nat.sqrt n + 1 ≤ d by omega) (show Nat.sqrt n + 1 ≤ n / d by omega)
      rw [Nat.mul_div_cancel' hd.1] at hmul
      exact absurd hmul (not_le.mpr (Nat.lt_succ_sqrt n))
  have hcard : tau n ≤ 2 * Nat.sqrt n := by
    calc tau n ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (Finset.Icc 1 (Nat.sqrt n)).card + (Finset.Icc 1 (Nat.sqrt n)).card :=
          Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * Nat.sqrt n := by simp [Nat.card_Icc]; omega
  have hsqrt : ((Nat.sqrt n : ℕ) : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have hsq : ((Nat.sqrt n : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) := by rw [sq]; exact_mod_cast Nat.sqrt_le n
    calc ((Nat.sqrt n : ℕ) : ℝ) = (((Nat.sqrt n : ℕ) : ℝ) ^ 2) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (sq_nonneg _) hsq (by norm_num)
  calc (tau n : ℝ) ≤ (2 * Nat.sqrt n : ℕ) := by exact_mod_cast hcard
    _ ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by push_cast; linarith

private lemma tau_mul_le (a b : ℕ) : tau (a * b) ≤ tau a * tau b := by
  by_cases ha : a = 0; · subst ha; simp [tau]
  by_cases hb : b = 0; · subst hb; simp [tau]
  unfold tau; rw [Nat.divisors_mul]; exact Finset.card_mul_le

private lemma tau_le_of_dvd {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) : tau a ≤ tau b :=
  Finset.card_le_card (Nat.divisors_subset_of_dvd hb hab)

private lemma sum_inv_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / k ≤ 1 + Real.log N := by
  induction N with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
    · simp
    · have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have h1 := Real.log_le_sub_one_of_pos (div_pos hpos (by positivity : (0 : ℝ) < n + 1))
      rw [Real.log_div hpos.ne' (by positivity)] at h1
      have h2 : (n : ℝ) / (n + 1 : ℝ) - 1 = -(1 / (n + 1 : ℝ)) := by field_simp; ring
      rw [h2] at h1
      have hih := ih hn
      push_cast; linarith

private lemma sum_divisors_eq_double_sum {N : ℕ} (f : ℕ → ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, f d (n / d) =
      ∑ d ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (N / d), f d k := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨n, d⟩ hp; simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    have hd1 := Nat.pos_of_dvd_of_pos hp.2.1 (by omega)
    exact ⟨⟨hd1, le_trans (Nat.le_of_dvd (by omega) hp.2.1) hp.1.2⟩,
      ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hp.2.1) hd1, Nat.div_le_div_right hp.1.2⟩⟩
  · rintro ⟨n₁, d₁⟩ hp₁ ⟨n₂, d₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨rfl, hdiv⟩
    ext <;> dsimp
    · rw [← Nat.mul_div_cancel' hp₁.2.1, ← Nat.mul_div_cancel' hp₂.2.1, hdiv]
    · rfl
  · rintro ⟨d, k⟩ hp; simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    refine ⟨⟨d * k, d⟩, ?_, by simp [Nat.mul_div_cancel_left k hp.1.1]⟩
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
    exact ⟨⟨by nlinarith, le_trans (Nat.mul_le_mul_left d hp.2.2) (Nat.mul_div_le N d)⟩,
      dvd_mul_right d k, Nat.mul_ne_zero (by omega) (by omega)⟩

private lemma sum_tau_div_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (tau n : ℝ) / n ≤ (1 + Real.log N) ^ 2 := by
  have hrew : ∑ n ∈ Finset.Icc 1 N, (tau n : ℝ) / n =
      ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, (1 : ℝ) / ((d : ℝ) * ((n / d : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    have hterm : ∀ d ∈ n.divisors, (1 : ℝ) / ((d : ℝ) * ((n / d : ℕ) : ℝ)) = (1 : ℝ) / n := by
      intro d hd; rw [Nat.mem_divisors] at hd
      have : (d : ℝ) * ((n / d : ℕ) : ℝ) = n := by exact_mod_cast Nat.mul_div_cancel' hd.1
      rw [this]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; unfold tau; ring
  rw [hrew, sum_divisors_eq_double_sum (fun d k => (1 : ℝ) / ((d : ℝ) * (k : ℝ)))]
  calc _ ≤ ∑ d ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / d) * ((1 : ℝ) / k) := by
        refine Finset.sum_le_sum fun d _ => ?_
        calc _ = ∑ k ∈ Finset.Icc 1 (N / d), ((1 : ℝ) / d) * ((1 : ℝ) / k) :=
              Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Icc_subset_Icc_right (Nat.div_le_self N d)) (fun _ _ _ => by positivity)
    _ = (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / d) ^ 2 := by
        rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    _ ≤ (1 + Real.log N) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) (sum_inv_le_one_add_log N hN) 2

private lemma sum_tau_sq_le_of_sum_tau_le
    (hsum_tau : ∀ N : ℕ, 1 ≤ N → (∑ n ∈ Finset.Icc 1 N, (tau n : ℝ)) ≤ (N : ℝ) * (1 + Real.log N))
    (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (tau n : ℝ) ^ 2 ≤ (N : ℝ) * (1 + Real.log N) ^ 3 := by
  have hrew : ∑ n ∈ Finset.Icc 1 N, (tau n : ℝ) ^ 2 =
      ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, (tau (d * (n / d)) : ℝ) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_congr rfl (fun d hd => by rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]),
      Finset.sum_const, nsmul_eq_mul]; unfold tau; ring
  rw [hrew, sum_divisors_eq_double_sum (fun d k => (tau (d * k) : ℝ))]
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  calc _ ≤ ∑ d ∈ Finset.Icc 1 N, (tau d : ℝ) * ∑ k ∈ Finset.Icc 1 (N / d), (tau k : ℝ) := by
        refine Finset.sum_le_sum fun d _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ => by exact_mod_cast tau_mul_le d k
    _ ≤ ∑ d ∈ Finset.Icc 1 N, (tau d : ℝ) * (((N : ℝ) / d) * (1 + Real.log N)) := by
        refine Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        simp only [Finset.mem_Icc] at hd
        have hNd : 1 ≤ N / d := Nat.div_pos hd.2 hd.1
        refine (hsum_tau (N / d) hNd).trans (mul_le_mul ?_ ?_ ?_ (by positivity))
        · rw [le_div_iff₀ (Nat.cast_pos.mpr hd.1)]; exact_mod_cast Nat.div_mul_le_self N d
        · linarith [Real.log_le_log (Nat.cast_pos.mpr hNd)
            (show ((N / d : ℕ) : ℝ) ≤ N by exact_mod_cast Nat.div_le_self N d)]
        · linarith [Real.log_nonneg (show (1 : ℝ) ≤ ((N / d : ℕ) : ℝ) by exact_mod_cast hNd)]
    _ = (N : ℝ) * (1 + Real.log N) * ∑ d ∈ Finset.Icc 1 N, (tau d : ℝ) / d := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (N : ℝ) * (1 + Real.log N) * (1 + Real.log N) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_tau_div_le N hN) (by positivity)
    _ = (N : ℝ) * (1 + Real.log N) ^ 3 := by ring

private lemma scale_basic_bounds {A m X Y : ℕ}
    (hA2 : 2 ≤ A) (hm : 1 ≤ m) (hAB : A ≤ 2 ^ m)
    (hXlo : (2 ^ m) ^ 128 ≤ X) (hAY : |((A * Y : ℕ) : ℝ) - (X : ℝ)| ≤ 2 * (A : ℝ)) :
    1 ≤ Y ∧ Y ≤ X ∧ A * Y + 1 ≤ 2 * X ∧ 2 ^ 128 ≤ X := by
  set B := 2 ^ m
  have hB2 : 2 ≤ B := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hm)
  have h2_128 : 2 ^ 128 ≤ X := le_trans (Nat.pow_le_pow_left hB2 128) hXlo
  have hAY_le : A * Y ≤ X + 2 * A := by
    have h1 : ((A * Y : ℕ) : ℝ) ≤ (X : ℝ) + 2 * (A : ℝ) := by linarith [(abs_le.mp hAY).2]
    exact_mod_cast (by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h1 :
      ((A * Y : ℕ) : ℝ) ≤ ((X + 2 * A : ℕ) : ℝ))
  have hAY_ge : X ≤ A * Y + 2 * A := by
    have h1 : (X : ℝ) ≤ ((A * Y : ℕ) : ℝ) + 2 * (A : ℝ) := by linarith [(abs_le.mp hAY).1]
    exact_mod_cast (by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h1 :
      (X : ℝ) ≤ ((A * Y + 2 * A : ℕ) : ℝ))
  have h2B1 : 2 * B + 1 ≤ B ^ 128 := by
    have h1 : 2 * B + 1 ≤ B ^ 3 := by
      have : B ^ 3 = B * B * B := by ring
      nlinarith
    exact le_trans h1 (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hY1 : 1 ≤ Y := by
    by_contra h0; have hY0 : Y = 0 := by omega
    subst hY0; simp at hAY_ge; omega
  have hYX : Y ≤ X := by have := Nat.mul_le_mul_right Y hA2; omega
  exact ⟨hY1, hYX, by omega, h2_128⟩

/-! ## Section 2: Pure-`ℕ` Monotone Staircase Approximation -/

private lemma mono_chain_le (k : ℕ) (r : ℕ → ℕ) (hr : ∀ j < k, r j ≤ r (j + 1)) : r 0 ≤ r k := by
  induction k with
  | zero => exact le_rfl
  | succ m ih => exact le_trans (ih fun j hj => hr j (by omega)) (hr m (by omega))

private lemma anti_chain_le (k : ℕ) (r : ℕ → ℕ) (hr : ∀ j < k, r (j + 1) ≤ r j) : r k ≤ r 0 := by
  induction k with
  | zero => exact le_rfl
  | succ m ih => exact le_trans (hr m (by omega)) (ih fun j hj => hr j (by omega))

private lemma sum_Ioc_partition {M : Type*} [AddCommMonoid M]
    (K : ℕ) (p : ℕ → ℕ) (hp : ∀ j < K, p j ≤ p (j + 1)) (f : ℕ → M) :
    ∑ j ∈ Finset.range K, ∑ x ∈ Finset.Ioc (p j) (p (j + 1)), f x =
      ∑ x ∈ Finset.Ioc (p 0) (p K), f x := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (fun j hj => hp j (Nat.lt_succ_of_lt hj))]
    have h0k := mono_chain_le k p (fun j hj => hp j (by omega))
    have hkk1 := hp k (Nat.lt_succ_self k)
    have hunion : Finset.Ioc (p 0) (p (k + 1)) = Finset.Ioc (p 0) (p k) ∪ Finset.Ioc (p k) (p (k + 1)) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ioc (p 0) (p k)) (Finset.Ioc (p k) (p (k + 1))) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by simp only [Finset.mem_Ioc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj]

private lemma sum_Ioc_split_at {M : Type*} [AddCommMonoid M] (a b c : ℕ) (f : ℕ → M) :
    ∑ x ∈ Finset.Ioc a b, f x =
      ∑ x ∈ Finset.Ioc a (min b c), f x + ∑ x ∈ Finset.Ioc (max a c) b, f x := by
  have hunion : Finset.Ioc a b = Finset.Ioc a (min b c) ∪ Finset.Ioc (max a c) b := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_union, max_lt_iff]; omega
  have hdisj : Disjoint (Finset.Ioc a (min b c)) (Finset.Ioc (max a c) b) :=
    Finset.disjoint_left.mpr fun x h1 h2 => by simp only [Finset.mem_Ioc, max_lt_iff] at h1 h2; omega
  rw [hunion, Finset.sum_union hdisj]

private lemma strip_decomp (u v : ℕ) (L U : ℕ → ℕ) (f g : ℕ → ℕ → ℝ)
    (hfg : ∀ x y, |f x y| ≤ g x y) (hg : ∀ x y, 0 ≤ g x y)
    (hL : ∀ x ∈ Finset.Ioc u v, min (L (u + 1)) (L v) ≤ L x ∧ L x ≤ max (L (u + 1)) (L v))
    (hU : ∀ x ∈ Finset.Ioc u v, U v ≤ U x ∧ U x ≤ U (u + 1)) :
    |∑ x ∈ Finset.Ioc u v, ∑ y ∈ Finset.Ioc (L x) (U x), f x y| ≤
      |∑ x ∈ Finset.Ioc u v, ∑ y ∈ Finset.Ioc (max (L (u + 1)) (L v)) (U v), f x y| +
      (∑ x ∈ Finset.Ioc u v, ∑ y ∈ Finset.Ioc (min (L (u + 1)) (L v)) (max (L (u + 1)) (L v)), g x y) +
      (∑ x ∈ Finset.Ioc u v, ∑ y ∈ Finset.Ioc (U v) (U (u + 1)), g x y) := by
  set Llo := min (L (u + 1)) (L v); set Lhi := max (L (u + 1)) (L v)
  have hdiff :
      (∑ x ∈ Finset.Ioc u v, ∑ y ∈ Finset.Ioc (L x) (U x), f x y) -
      (∑ x ∈ Finset.Ioc u v, ∑ y ∈ Finset.Ioc Lhi (U v), f x y) =
      ∑ x ∈ Finset.Ioc u v, ∑ y ∈ Finset.Ioc (L x) (U x) \ Finset.Ioc Lhi (U v), f x y := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hsub : Finset.Ioc Lhi (U v) ⊆ Finset.Ioc (L x) (U x) := fun y hy => by
      simp only [Finset.mem_Ioc] at hy ⊢; have := (hL x hx).2; have := (hU x hx).1; omega
    rw [← Finset.sum_sdiff hsub]; ring
  have hbd :
      |∑ x ∈ Finset.Ioc u v, ∑ y ∈ Finset.Ioc (L x) (U x) \ Finset.Ioc Lhi (U v), f x y| ≤
      (∑ x ∈ Finset.Ioc u v, ∑ y ∈ Finset.Ioc Llo Lhi, g x y) +
      (∑ x ∈ Finset.Ioc u v, ∑ y ∈ Finset.Ioc (U v) (U (u + 1)), g x y) := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun y _ => hfg x y).trans ?_)
    have hsub : Finset.Ioc (L x) (U x) \ Finset.Ioc Lhi (U v) ⊆
        Finset.Ioc Llo Lhi ∪ Finset.Ioc (U v) (U (u + 1)) := fun y hy => by
      simp only [Finset.mem_sdiff, Finset.mem_Ioc, Finset.mem_union] at hy ⊢
      have := hL x hx; have := hU x hx; omega
    have hunion := Finset.sum_union_inter (s₁ := Finset.Ioc Llo Lhi)
      (s₂ := Finset.Ioc (U v) (U (u + 1))) (f := g x)
    have hinter : 0 ≤ ∑ y ∈ Finset.Ioc Llo Lhi ∩ Finset.Ioc (U v) (U (u + 1)), g x y :=
      Finset.sum_nonneg fun y _ => hg x y
    linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hg x y]
  have htri := abs_add_le (∑ x ∈ Finset.Ioc u v, ∑ y ∈ Finset.Ioc Lhi (U v), f x y)
    ((∑ x ∈ Finset.Ioc u v, ∑ y ∈ Finset.Ioc (L x) (U x), f x y) -
     (∑ x ∈ Finset.Ioc u v, ∑ y ∈ Finset.Ioc Lhi (U v), f x y))
  simp only [add_sub_cancel] at htri
  rw [hdiff] at htri
  linarith

private lemma telescope_sub_le (K : ℕ) (r : ℕ → ℕ) (hr : ∀ j < K, r j ≤ r (j + 1)) :
    ∑ j ∈ Finset.range K, (r (j + 1) - r j) = r K - r 0 := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (fun j hj => hr j (Nat.lt_succ_of_lt hj))]
    have := mono_chain_le k r (fun j hj => hr j (by omega)); have := hr k (Nat.lt_succ_self k); omega

private lemma telescope_sub_anti_le (K : ℕ) (r : ℕ → ℕ) (hr : ∀ j < K, r (j + 1) ≤ r j) :
    ∑ j ∈ Finset.range K, (r j - r (j + 1)) = r 0 - r K := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (fun j hj => hr j (Nat.lt_succ_of_lt hj))]
    have := anti_chain_le k r (fun j hj => hr j (by omega)); have := hr k (Nat.lt_succ_self k); omega

private lemma staircase_subinterval_bound
    (a b K : ℕ) (hK : 1 ≤ K) (L U : ℕ → ℕ) (f g : ℕ → ℕ → ℝ)
    (hfg : ∀ x y, |f x y| ≤ g x y) (hg : ∀ x y, 0 ≤ g x y)
    (hL_mono : (∀ x y, x ∈ Finset.Ioc a b → y ∈ Finset.Ioc a b → x ≤ y → L x ≤ L y) ∨
               (∀ x y, x ∈ Finset.Ioc a b → y ∈ Finset.Ioc a b → x ≤ y → L y ≤ L x))
    (hU_anti : ∀ x y, x ∈ Finset.Ioc a b → y ∈ Finset.Ioc a b → x ≤ y → U y ≤ U x)
    (hLU : ∀ x ∈ Finset.Ioc a b, L x ≤ U x)
    (H : ℝ) (hH : ∀ x ∈ Finset.Ioc a b, (U x : ℝ) ≤ H) (hH0 : 0 ≤ H)
    (A_int B_err C_area : ℝ) (hC_area : 0 ≤ C_area)
    (hint : ∀ a₁ b₁ a₂ b₂ : ℕ, b₁ - a₁ ≤ (b - a) / K + 1 → ((b₂ - a₂ : ℕ) : ℝ) ≤ H →
      |∑ x ∈ Finset.Ioc a₁ b₁, ∑ y ∈ Finset.Ioc a₂ b₂, f x y| ≤ A_int)
    (hbdry : ∀ a₁ b₁ a₂ b₂ : ℕ, b₁ - a₁ ≤ (b - a) / K + 1 → ((b₂ - a₂ : ℕ) : ℝ) ≤ H →
      (∑ x ∈ Finset.Ioc a₁ b₁, ∑ y ∈ Finset.Ioc a₂ b₂, g x y) ≤
        C_area * ((b₁ - a₁ : ℕ) : ℝ) * ((b₂ - a₂ : ℕ) : ℝ) + B_err) :
    |∑ x ∈ Finset.Ioc a b, ∑ y ∈ Finset.Ioc (L x) (U x), f x y| ≤
      (K : ℝ) * A_int + 2 * (K : ℝ) * B_err +
      2 * C_area * (((b - a) / K + 1 : ℕ) : ℝ) * H := by
  have hA0 : 0 ≤ A_int := by simpa using hint 0 0 0 0 (Nat.zero_le _) (by simpa using hH0)
  have hB0 : 0 ≤ B_err := by simpa using hbdry 0 0 0 0 (Nat.zero_le _) (by simpa using hH0)
  by_cases hab : a < b
  · set Δ := (b - a) / K + 1
    set p : ℕ → ℕ := fun j => min b (a + j * Δ)
    have hp_ge : ∀ j, a ≤ p j := fun j => by dsimp [p]; omega
    have hp_le : ∀ j, p j ≤ b := fun j => min_le_left _ _
    have hp_mono : ∀ j < K, p j ≤ p (j + 1) := fun j _ => min_le_min le_rfl (by nlinarith)
    have hp0 : p 0 = a := by dsimp [p]; simp [min_eq_right hab.le]
    have hpK : p K = b := by
      have hmul : b - a < K * Δ := by
        have h1 := Nat.div_add_mod (b - a) K
        have h2 := Nat.mod_lt (b - a) (by omega : 0 < K)
        have h3 : K * Δ = K * ((b - a) / K) + K := by dsimp [Δ]; ring
        omega
      exact min_eq_left (by omega)
    have hstep : ∀ j, p (j + 1) - p j ≤ Δ := fun j => by
      have hmul : a + (j + 1) * Δ = (a + j * Δ) + Δ := by ring
      dsimp only [p]; rw [hmul]
      refine Nat.sub_le_of_le_add ?_
      rcases le_total b (a + j * Δ) with h | h
      · rw [min_eq_left h]; exact le_trans (min_le_left _ _) (Nat.le_add_left _ _)
      · rw [min_eq_right h, add_comm]; exact min_le_right _ _
    have hpart := sum_Ioc_partition K p hp_mono (fun x => ∑ y ∈ Finset.Ioc (L x) (U x), f x y)
    rw [hp0, hpK] at hpart; rw [← hpart]
    set q : ℕ → ℕ := fun j => max (a + 1) (p j)
    have hq_mem : ∀ j, q j ∈ Finset.Ioc a b := fun j => by
      have := hp_le j; simp only [Finset.mem_Ioc, q]; omega
    have hq_mono : ∀ j < K, q j ≤ q (j + 1) := fun j hj => max_le_max le_rfl (hp_mono j hj)
    set dL : ℕ → ℕ := fun j =>
      if p j < p (j + 1) then max (L (p j + 1)) (L (p (j + 1))) - min (L (p j + 1)) (L (p (j + 1))) else 0
    set dU : ℕ → ℕ := fun j => if p j < p (j + 1) then U (p j + 1) - U (p (j + 1)) else 0
    have hstrip : ∀ j ∈ Finset.range K,
        |∑ x ∈ Finset.Ioc (p j) (p (j + 1)), ∑ y ∈ Finset.Ioc (L x) (U x), f x y| ≤
          A_int + 2 * B_err + C_area * (Δ : ℝ) * ((dL j : ℝ) + (dU j : ℝ)) := by
      intro j _
      by_cases hlt : p j < p (j + 1)
      · have hsub_ab : Finset.Ioc (p j) (p (j + 1)) ⊆ Finset.Ioc a b := fun x hx => by
          have := hp_ge j; have := hp_le (j + 1); simp only [Finset.mem_Ioc] at hx ⊢; omega
        have hpj1 : p j + 1 ∈ Finset.Ioc a b := hsub_ab (by simp; omega)
        have hpj2 : p (j + 1) ∈ Finset.Ioc a b := hsub_ab (by simp; omega)
        have hL_bd : ∀ x ∈ Finset.Ioc (p j) (p (j + 1)),
            min (L (p j + 1)) (L (p (j + 1))) ≤ L x ∧ L x ≤ max (L (p j + 1)) (L (p (j + 1))) := by
          intro x hx; have hxa := hsub_ab hx; simp only [Finset.mem_Ioc] at hx
          rcases hL_mono with hLm | hLa
          · exact ⟨le_trans (min_le_left _ _) (hLm _ _ hpj1 hxa (by omega)),
                   le_trans (hLm _ _ hxa hpj2 hx.2) (le_max_right _ _)⟩
          · exact ⟨le_trans (min_le_right _ _) (hLa _ _ hxa hpj2 hx.2),
                   le_trans (hLa _ _ hpj1 hxa (by omega)) (le_max_left _ _)⟩
        have hU_bd : ∀ x ∈ Finset.Ioc (p j) (p (j + 1)), U (p (j + 1)) ≤ U x ∧ U x ≤ U (p j + 1) := by
          intro x hx; have hxa := hsub_ab hx; simp only [Finset.mem_Ioc] at hx
          exact ⟨hU_anti _ _ hxa hpj2 hx.2, hU_anti _ _ hpj1 hxa (by omega)⟩
        have hdec := strip_decomp (p j) (p (j + 1)) L U f g hfg hg hL_bd hU_bd
        have h1 := hint _ _ _ _ (hstep j)
          ((show ((U (p (j + 1)) - max (L (p j + 1)) (L (p (j + 1))) : ℕ) : ℝ) ≤ U (p (j + 1)) by
            exact_mod_cast Nat.sub_le _ _).trans (hH _ hpj2))
        have hLmax : ((max (L (p j + 1)) (L (p (j + 1))) : ℕ) : ℝ) ≤ H := by
          rw [Nat.cast_max]
          exact max_le (le_trans (by exact_mod_cast hLU _ hpj1) (hH _ hpj1))
                       (le_trans (by exact_mod_cast hLU _ hpj2) (hH _ hpj2))
        have h2 := hbdry (p j) (p (j + 1)) _ _ (hstep j)
          ((show ((max (L (p j + 1)) (L (p (j + 1))) - min (L (p j + 1)) (L (p (j + 1))) : ℕ) : ℝ) ≤
              max (L (p j + 1)) (L (p (j + 1))) by exact_mod_cast Nat.sub_le _ _).trans hLmax)
        have h3 := hbdry (p j) (p (j + 1)) _ _ (hstep j)
          ((show ((U (p j + 1) - U (p (j + 1)) : ℕ) : ℝ) ≤ U (p j + 1) by
            exact_mod_cast Nat.sub_le _ _).trans (hH _ hpj1))
        have hΔle : ((p (j + 1) - p j : ℕ) : ℝ) ≤ Δ := by exact_mod_cast hstep j
        have h2' : C_area * ((p (j + 1) - p j : ℕ) : ℝ) * (dL j : ℝ) ≤ C_area * (Δ : ℝ) * (dL j : ℝ) := by gcongr
        have h3' : C_area * ((p (j + 1) - p j : ℕ) : ℝ) * (dU j : ℝ) ≤ C_area * (Δ : ℝ) * (dU j : ℝ) := by gcongr
        simp only [dL, dU, if_pos hlt] at h2' h3' ⊢; linarith
      · have he : Finset.Ioc (p j) (p (j + 1)) = ∅ := by rw [Finset.Ioc_eq_empty]; omega
        rw [he, Finset.sum_empty, abs_zero]; simp only [dL, dU, if_neg hlt]; positivity
    have hq_step : ∀ j, p j < p (j + 1) →
        p j + 1 ∈ Finset.Ioc a b ∧ q j ≤ p j + 1 ∧ q (j + 1) = p (j + 1) := fun j hlt => by
      have := hp_ge j; have := hp_le (j + 1)
      refine ⟨by simp only [Finset.mem_Ioc]; omega, by dsimp [q]; omega, by dsimp [q]; omega⟩
    have hL_tele : ∑ j ∈ Finset.range K, dL j ≤ max (L (a + 1)) (L b) := by
      rcases hL_mono with hLm | hLa
      · calc ∑ j ∈ Finset.range K, dL j ≤ ∑ j ∈ Finset.range K, (L (q (j + 1)) - L (q j)) := by
              refine Finset.sum_le_sum fun j _ => ?_; dsimp [dL]; split_ifs with hlt
              · rcases hq_step j hlt with ⟨hpj1, hqj1, hqj2⟩
                have h1 := hLm _ _ (hq_mem j) hpj1 hqj1
                have h2 := hLm _ _ hpj1 (hq_mem (j + 1)) (by omega)
                rw [← hqj2, max_eq_right h2, min_eq_left h2]; omega
              · exact Nat.zero_le _
          _ = L (q K) - L (q 0) := telescope_sub_le K (fun j => L (q j))
              (fun j hj => hLm _ _ (hq_mem j) (hq_mem (j + 1)) (hq_mono j hj))
          _ ≤ max (L (a + 1)) (L b) := by
              have hqK : q K = b := by dsimp [q]; rw [hpK]; omega
              rw [hqK]; exact le_trans (Nat.sub_le _ _) (le_max_right _ _)
      · calc ∑ j ∈ Finset.range K, dL j ≤ ∑ j ∈ Finset.range K, (L (q j) - L (q (j + 1))) := by
              refine Finset.sum_le_sum fun j _ => ?_; dsimp [dL]; split_ifs with hlt
              · rcases hq_step j hlt with ⟨hpj1, hqj1, hqj2⟩
                have h1 := hLa _ _ (hq_mem j) hpj1 hqj1
                have h2 := hLa _ _ hpj1 (hq_mem (j + 1)) (by omega)
                rw [← hqj2, max_eq_left h2, min_eq_right h2]; omega
              · exact Nat.zero_le _
          _ = L (q 0) - L (q K) := telescope_sub_anti_le K (fun j => L (q j))
              (fun j hj => hLa _ _ (hq_mem j) (hq_mem (j + 1)) (hq_mono j hj))
          _ ≤ max (L (a + 1)) (L b) := by
              have hq0 : q 0 = a + 1 := by simp [q, hp0]
              rw [hq0]; exact le_trans (Nat.sub_le _ _) (le_max_left _ _)
    have hU_tele : ∑ j ∈ Finset.range K, dU j ≤ U (a + 1) := by
      calc ∑ j ∈ Finset.range K, dU j ≤ ∑ j ∈ Finset.range K, (U (q j) - U (q (j + 1))) := by
            refine Finset.sum_le_sum fun j _ => ?_; dsimp [dU]; split_ifs with hlt
            · rcases hq_step j hlt with ⟨hpj1, hqj1, hqj2⟩
              have := hU_anti _ _ (hq_mem j) hpj1 hqj1; rw [← hqj2]; omega
            · exact Nat.zero_le _
        _ = U (q 0) - U (q K) := telescope_sub_anti_le K (fun j => U (q j))
            (fun j hj => hU_anti _ _ (hq_mem j) (hq_mem (j + 1)) (hq_mono j hj))
        _ ≤ U (a + 1) := by simp [q, hp0]
    have hLH : ((∑ j ∈ Finset.range K, dL j : ℕ) : ℝ) ≤ H := by
      have ha1 : a + 1 ∈ Finset.Ioc a b := by simp; omega
      have hb1 : b ∈ Finset.Ioc a b := by simp; omega
      calc ((∑ j ∈ Finset.range K, dL j : ℕ) : ℝ) ≤ ((max (L (a + 1)) (L b) : ℕ) : ℝ) := by exact_mod_cast hL_tele
        _ = max (L (a + 1) : ℝ) (L b : ℝ) := Nat.cast_max _ _
        _ ≤ H := max_le (le_trans (by exact_mod_cast hLU _ ha1) (hH _ ha1))
                        (le_trans (by exact_mod_cast hLU _ hb1) (hH _ hb1))
    have hUH : ((∑ j ∈ Finset.range K, dU j : ℕ) : ℝ) ≤ H :=
      le_trans (by exact_mod_cast hU_tele) (hH _ (by simp; omega))
    calc |∑ j ∈ Finset.range K, ∑ x ∈ Finset.Ioc (p j) (p (j + 1)), ∑ y ∈ Finset.Ioc (L x) (U x), f x y|
        ≤ ∑ j ∈ Finset.range K, (A_int + 2 * B_err + C_area * (Δ : ℝ) * ((dL j : ℝ) + (dU j : ℝ))) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hstrip)
      _ = (K : ℝ) * (A_int + 2 * B_err) + C_area * (Δ : ℝ) *
            (((∑ j ∈ Finset.range K, dL j : ℕ) : ℝ) + ((∑ j ∈ Finset.range K, dU j : ℕ) : ℝ)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.mul_sum, Nat.cast_sum]; ring
      _ ≤ (K : ℝ) * (A_int + 2 * B_err) + C_area * (Δ : ℝ) * (H + H) := by
          have : 0 ≤ C_area * (Δ : ℝ) := by positivity
          nlinarith
      _ = _ := by ring
  · have he : Finset.Ioc a b = ∅ := by rw [Finset.Ioc_eq_empty]; omega
    rw [he, Finset.sum_empty, abs_zero]; positivity

/-! ## Section 3: Region II Bound -/

private lemma coprime_of_dvd_mul_add_pm1 {A c₀ d₂ : ℕ} {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (hdvd : (d₂ : ℤ) ∣ (A * c₀ : ℤ) + σ) : Nat.Coprime c₀ d₂ := by
  rw [Nat.Coprime]; set g := Nat.gcd c₀ d₂
  have hgσ : (g : ℤ) ∣ σ := (dvd_add_right (dvd_mul_of_dvd_right
    (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left c₀ d₂)) (A : ℤ))).mp
    (dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right c₀ d₂)) hdvd)
  have hg1 : g ∣ 1 := by
    rcases hσ with rfl | rfl
    · exact Int.natCast_dvd_natCast.mp hgσ
    · exact Int.natCast_dvd_natCast.mp (dvd_neg.mp hgσ)
  exact Nat.eq_one_of_dvd_one hg1

private lemma mod_and_dvd_iff_zmod_lcm {Q b A d₂ c₀ n : ℕ} {σ : ℤ}
    (hAd₂ : Nat.Coprime A d₂) (hcQ : c₀ % Q = b % Q) (hcd₂ : (d₂ : ℤ) ∣ (A * c₀ : ℤ) + σ) :
    (n % Q = b % Q ∧ (d₂ : ℤ) ∣ (A * n : ℤ) + σ) ↔
      ((n : ZMod (Nat.lcm Q d₂)) = ((c₀ : ℤ) : ZMod (Nat.lcm Q d₂))) := by
  set L := Nat.lcm Q d₂
  have hc_cast : ((c₀ : ℤ) : ZMod L) = (c₀ : ZMod L) := by simp
  rw [hc_cast]; constructor
  · rintro ⟨hnQ, hnd₂⟩
    have hQ : (Q : ℤ) ∣ (n : ℤ) - c₀ :=
      Int.ModEq.dvd (Int.natCast_modEq_iff.mpr (show c₀ ≡ n [MOD Q] by rw [Nat.ModEq, hnQ, hcQ]))
    have hd₂ : (d₂ : ℤ) ∣ (n : ℤ) - c₀ := by
      have hmul : (d₂ : ℤ) ∣ (A : ℤ) * ((n : ℤ) - c₀) := by
        have hsub := dvd_sub hnd₂ hcd₂
        have heq : ((A * n : ℤ) + σ) - ((A * c₀ : ℤ) + σ) = (A : ℤ) * ((n : ℤ) - c₀) := by ring
        rwa [heq] at hsub
      exact (Nat.isCoprime_iff_coprime.mpr hAd₂.symm).dvd_of_dvd_mul_left hmul
    have hL : (L : ℤ) ∣ (n : ℤ) - c₀ := by
      rw [Int.natCast_dvd] at hQ hd₂ ⊢; exact Nat.lcm_dvd hQ hd₂
    simpa using ((ZMod.intCast_eq_intCast_iff_dvd_sub (c₀ : ℤ) (n : ℤ) L).mpr hL).symm
  · intro heq
    have hL : (L : ℤ) ∣ (n : ℤ) - c₀ :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub (c₀ : ℤ) (n : ℤ) L).mp (by simpa using heq.symm)
    refine ⟨?_, ?_⟩
    · have hQ := dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left Q d₂)) hL
      rw [← hcQ]; exact (Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hQ)).symm
    · have hd₂ := dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right Q d₂)) hL
      have hadd := dvd_add (dvd_mul_of_dvd_right hd₂ (A : ℤ)) hcd₂
      have heq : (A : ℤ) * ((n : ℤ) - c₀) + ((A * c₀ : ℤ) + σ) = (A * n : ℤ) + σ := by ring
      rwa [heq] at hadd

private lemma dvd_mul_add_iff_zmod {A n d₂ : ℕ} {σ : ℤ} :
    ((d₂ : ℤ) ∣ (A * n : ℤ) + σ) ↔ ((A * n : ℕ) : ZMod d₂) = (-σ : ZMod d₂) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
  exact ⟨eq_neg_of_add_eq_zero_left, fun h => by rw [h]; ring⟩

private lemma countE1_eq_sum_Ioc {A Q b Y d₁ d₂ : ℕ} {σ : ℤ}
    (hA : 1 ≤ A) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hσ : σ = 1 ∨ σ = -1) :
    (countE1 A σ Q b Y d₁ d₂ : ℤ) =
      ∑ e₁ ∈ Finset.Ioc (max d₁ ((((d₂ * d₂ : ℤ) - σ).toNat) / (A * d₁))) (Y / d₁),
        if (d₁ * e₁) % Q = b % Q ∧ (d₂ : ℤ) ∣ (A * (d₁ * e₁) : ℤ) + σ then (1 : ℤ) else 0 := by
  unfold countE1; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 2; ext e₁
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, max_lt_iff]
  set M₂ := ((d₂ * d₂ : ℤ) - σ).toNat
  have hM₂c : (M₂ : ℤ) = (d₂ * d₂ : ℤ) - σ := Int.toNat_of_nonneg (by
    have : 1 ≤ (d₂ * d₂ : ℤ) := by nlinarith
    rcases hσ with rfl | rfl <;> omega)
  have hM₂ : (d₂ * d₂ : ℤ) < (A * (d₁ * e₁) : ℤ) + σ ↔ M₂ / (A * d₁) < e₁ := by
    rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos (by omega) (by omega))]
    constructor <;> intro h
    · exact_mod_cast (show (M₂ : ℤ) < ((e₁ * (A * d₁) : ℕ) : ℤ) by rw [hM₂c]; push_cast; linarith)
    · have : (M₂ : ℤ) < ((e₁ * (A * d₁) : ℕ) : ℤ) := by exact_mod_cast h
      rw [hM₂c] at this; push_cast at this; linarith
  have hU : d₁ * e₁ ≤ Y ↔ e₁ ≤ Y / d₁ := by rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
  constructor
  · rintro ⟨_, hlt, hm, hd2, hq, hd⟩; exact ⟨⟨⟨hlt, hM₂.mp hd2⟩, hU.mp hm⟩, hq, hd⟩
  · rintro ⟨⟨⟨hlt, hM2⟩, hUu⟩, hq, hd⟩
    exact ⟨⟨by omega, le_trans hUu (Nat.div_le_self Y d₁)⟩, hlt, hU.mpr hUu, hM₂.mpr hM2, hq, hd⟩

private lemma abs_regionIISum_le_sum_tau_mul
    {Q b A : ℕ} {σ : ℤ} {Y Z : ℕ} (hσ : σ = 1 ∨ σ = -1) (hA2 : 2 ≤ A) :
    |(regionIISum A σ Q b Y Z : ℝ)| ≤
      64 * ∑ n ∈ Finset.Icc 1 Y, (tau n : ℝ) * (tau (((A * n : ℤ) + σ).toNat) : ℝ) := by
  unfold regionIISum; push_cast; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 64)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h1 : |∑ d₁ ∈ Finset.Icc 1 Y, ∑ d₂ ∈ Finset.Icc 1 (A * Y + 1),
      if d₁ * d₁ < Y ∧ (d₂ * d₂ : ℤ) < (A * Y : ℤ) + σ ∧ Z < d₁ * d₂ then
        (chi4 d₁ : ℝ) * (chi4 d₂ : ℝ) * (countE1 A σ Q b Y d₁ d₂ : ℝ) else 0| ≤
      ∑ d₁ ∈ Finset.Icc 1 Y, ∑ d₂ ∈ Finset.Icc 1 (A * Y + 1), (countE1 A σ Q b Y d₁ d₂ : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₁ _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₂ _ => ?_))
    split_ifs
    · rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (countE1 A σ Q b Y d₁ d₂))]
      have : |(chi4 d₁ : ℝ)| * |(chi4 d₂ : ℝ)| ≤ 1 := by
        simpa using mul_le_mul (abs_chi4_le_one d₁) (abs_chi4_le_one d₂) (abs_nonneg _) zero_le_one
      nlinarith [Nat.cast_nonneg (α := ℝ) (countE1 A σ Q b Y d₁ d₂)]
    · rw [abs_zero]; exact Nat.cast_nonneg _
  refine h1.trans ?_
  have hnat : ∑ d₁ ∈ Finset.Icc 1 Y, ∑ d₂ ∈ Finset.Icc 1 (A * Y + 1), countE1 A σ Q b Y d₁ d₂ ≤
      ∑ n ∈ Finset.Icc 1 Y, tau n * tau (((A * n : ℤ) + σ).toNat) := by
    have hc : ∀ d₁ ∈ Finset.Icc 1 Y, ∀ d₂ ∈ Finset.Icc 1 (A * Y + 1),
        countE1 A σ Q b Y d₁ d₂ ≤ ∑ n ∈ Finset.Icc 1 Y,
          if d₁ ∣ n ∧ d₂ ∣ ((A * n : ℤ) + σ).toNat then 1 else 0 := by
      intro d₁ hd₁ d₂ _; simp only [Finset.mem_Icc] at hd₁
      unfold countE1; rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      refine Finset.card_le_card_of_injOn (fun e₁ => d₁ * e₁) (fun e₁ he₁ => ?_)
        (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd₁.1 h)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at he₁ ⊢
      have hpos : (0 : ℤ) ≤ (A * (d₁ * e₁) : ℤ) + σ := by
        have : 1 ≤ d₁ * e₁ := Nat.mul_pos hd₁.1 he₁.1.1; rcases hσ with rfl | rfl <;> nlinarith
      refine ⟨⟨Nat.mul_pos hd₁.1 he₁.1.1, he₁.2.2.1⟩, dvd_mul_right d₁ e₁, ?_⟩
      rw [← Int.natCast_dvd_natCast, Nat.cast_mul, Int.toNat_of_nonneg hpos]; exact he₁.2.2.2.2.2
    calc _ ≤ ∑ d₁ ∈ Finset.Icc 1 Y, ∑ d₂ ∈ Finset.Icc 1 (A * Y + 1),
            ∑ n ∈ Finset.Icc 1 Y, if d₁ ∣ n ∧ d₂ ∣ ((A * n : ℤ) + σ).toNat then 1 else 0 :=
          Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => hc d₁ hd₁ d₂ hd₂
      _ = ∑ n ∈ Finset.Icc 1 Y, ∑ d₁ ∈ Finset.Icc 1 Y, ∑ d₂ ∈ Finset.Icc 1 (A * Y + 1),
            if d₁ ∣ n ∧ d₂ ∣ ((A * n : ℤ) + σ).toNat then 1 else 0 := by
          simp_rw [Finset.sum_comm (s := Finset.Icc 1 (A * Y + 1))]; exact Finset.sum_comm
      _ = ∑ n ∈ Finset.Icc 1 Y, tau n * tau (((A * n : ℤ) + σ).toNat) := by
          refine Finset.sum_congr rfl fun n hn => ?_; simp only [Finset.mem_Icc] at hn
          have hAn2 : 2 ≤ A * n := Nat.mul_le_mul hA2 hn.1
          have hAn1 : 1 ≤ ((A * n : ℤ) + σ).toNat := by rcases hσ with rfl | rfl <;> omega
          have hAnL : ((A * n : ℤ) + σ).toNat ≤ A * Y + 1 := by
            have := Nat.mul_le_mul_left A hn.2; rcases hσ with rfl | rfl <;> omega
          have hite : ∀ d₁ d₂, (if d₁ ∣ n ∧ d₂ ∣ ((A * n : ℤ) + σ).toNat then 1 else 0) =
              (if d₁ ∣ n then 1 else 0) * (if d₂ ∣ ((A * n : ℤ) + σ).toNat then 1 else 0) :=
            fun d₁ d₂ => by split_ifs <;> simp_all
          simp_rw [hite, ← Finset.mul_sum, ← Finset.sum_mul]; congr 1
          · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; unfold tau; congr 1; ext d
            simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
            exact ⟨fun h => ⟨h.2, by omega⟩,
              fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn.1, le_trans (Nat.le_of_dvd hn.1 h.1) hn.2⟩, h.1⟩⟩
          · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; unfold tau; congr 1; ext d
            simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
            exact ⟨fun h => ⟨h.2, by omega⟩,
              fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hAn1, le_trans (Nat.le_of_dvd hAn1 h.1) hAnL⟩, h.1⟩⟩
  exact_mod_cast hnat

private lemma regionII_bound_large_Q
    (hsum_tau : ∀ N : ℕ, 1 ≤ N → (∑ n ∈ Finset.Icc 1 N, (tau n : ℝ)) ≤ (N : ℝ) * (1 + Real.log N))
    {Q b A : ℕ} {σ : ℤ} {m X Y : ℕ}
    (hσ : σ = 1 ∨ σ = -1) (hA2 : 2 ≤ A) (hm : 1 ≤ m) (hAB : A ≤ 2 ^ m)
    (hXlo : (2 ^ m) ^ 128 ≤ X) (hXhi : X < (2 * 2 ^ m) ^ 128)
    (hAY : |((A * Y : ℕ) : ℝ) - (X : ℝ)| ≤ 2 * (A : ℝ)) (hQbig : (2 ^ m) ^ 2 < Q) :
    |(regionIISum A σ Q b Y ((2 ^ m) ^ 126) : ℝ)| ≤
      4096 * (Q : ℝ) ^ 3 * (X : ℝ) ^ ((31 : ℝ) / 32) * (1 + Real.log (X : ℝ)) ^ 4 := by
  have ⟨hY1, hYX, hAY1, h2_128⟩ := scale_basic_bounds hA2 hm hAB hXlo hAY
  set B := 2 ^ m; set Z := B ^ 126
  have htriv : |(regionIISum A σ Q b Y Z : ℝ)| ≤
      64 * ∑ n ∈ Finset.Icc 1 Y, (tau n : ℝ) * (tau (((A * n : ℤ) + σ).toNat) : ℝ) :=
    abs_regionIISum_le_sum_tau_mul hσ hA2
  have hlogX : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hs1 : ∑ n ∈ Finset.Icc 1 Y, (tau n : ℝ) ^ 2 ≤ (X : ℝ) * (1 + Real.log X) ^ 3 := by
    refine (sum_tau_sq_le_of_sum_tau_le hsum_tau Y hY1).trans (mul_le_mul (by exact_mod_cast hYX)
      (pow_le_pow_left₀ (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ Y by exact_mod_cast hY1)])
        (by linarith [Real.log_le_log (Nat.cast_pos.mpr hY1) (show (Y : ℝ) ≤ X by exact_mod_cast hYX)]) 3)
      (by positivity) (Nat.cast_nonneg _))
  have hs2 : ∑ n ∈ Finset.Icc 1 Y, (tau (((A * n : ℤ) + σ).toNat) : ℝ) ^ 2 ≤
      16 * (X : ℝ) * (1 + Real.log X) ^ 3 := by
    have hinj : ∑ n ∈ Finset.Icc 1 Y, (tau (((A * n : ℤ) + σ).toNat) : ℝ) ^ 2 ≤
        ∑ k ∈ Finset.Icc 1 (A * Y + 1), (tau k : ℝ) ^ 2 := by
      have himg : ∑ k ∈ (Finset.Icc 1 Y).image (fun n : ℕ => ((A * n : ℤ) + σ).toNat), (tau k : ℝ) ^ 2 =
          ∑ n ∈ Finset.Icc 1 Y, (tau (((A * n : ℤ) + σ).toNat) : ℝ) ^ 2 := by
        refine Finset.sum_image fun n₁ hn₁ n₂ hn₂ heq => ?_
        simp only [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂
        have h1 : (0 : ℤ) ≤ (A * n₁ : ℤ) + σ := by rcases hσ with rfl | rfl <;> nlinarith
        have h2 : (0 : ℤ) ≤ (A * n₂ : ℤ) + σ := by rcases hσ with rfl | rfl <;> nlinarith
        have : (A * n₁ : ℤ) + σ = (A * n₂ : ℤ) + σ := by
          rw [← Int.toNat_of_nonneg h1, ← Int.toNat_of_nonneg h2, heq]
        have hZ : (A : ℤ) * n₁ = (A : ℤ) * n₂ := by linarith
        exact Nat.eq_of_mul_eq_mul_left (Nat.lt_of_lt_of_le (by norm_num) hA2) (by exact_mod_cast hZ)
      rw [← himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun _ _ _ => sq_nonneg _)
      rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩; simp only [Finset.mem_Icc] at hn ⊢
      have hAn2 : 2 ≤ A * n := by nlinarith
      have := Nat.mul_le_mul_left A hn.2; rcases hσ with rfl | rfl <;> omega
    refine hinj.trans ((sum_tau_sq_le_of_sum_tau_le hsum_tau (A * Y + 1) (by omega)).trans ?_)
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog_le : 1 + Real.log ((A * Y + 1 : ℕ) : ℝ) ≤ 2 * (1 + Real.log X) := by
      have := Real.log_le_log (by positivity) (show ((A * Y + 1 : ℕ) : ℝ) ≤ 2 * X by exact_mod_cast hAY1)
      rw [Real.log_mul (by norm_num) (by positivity)] at this; linarith
    have h0 : 0 ≤ 1 + Real.log ((A * Y + 1 : ℕ) : ℝ) := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ ((A * Y + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : 1 ≤ A * Y + 1))]
    calc _ ≤ (2 * (X : ℝ)) * (2 * (1 + Real.log X)) ^ 3 :=
          mul_le_mul (by exact_mod_cast hAY1) (pow_le_pow_left₀ h0 hlog_le 3) (by positivity) (by positivity)
      _ = 16 * (X : ℝ) * (1 + Real.log X) ^ 3 := by ring
  have hsum : ∑ n ∈ Finset.Icc 1 Y, (tau n : ℝ) * (tau (((A * n : ℤ) + σ).toNat) : ℝ) ≤
      4 * (X : ℝ) * (1 + Real.log X) ^ 3 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc _ ≤ (∑ n ∈ Finset.Icc 1 Y, (tau n : ℝ) ^ 2) *
              (∑ n ∈ Finset.Icc 1 Y, (tau (((A * n : ℤ) + σ).toNat) : ℝ) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ ((X : ℝ) * (1 + Real.log X) ^ 3) * (16 * (X : ℝ) * (1 + Real.log X) ^ 3) :=
          mul_le_mul hs1 hs2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = (4 * (X : ℝ) * (1 + Real.log X) ^ 3) ^ 2 := by ring
  have hXpos : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hX132 : (X : ℝ) ^ ((1 : ℝ) / 32) ≤ 16 * (Q : ℝ) ^ 3 := by
    have hpow : (X : ℝ) ≤ (16 * (B : ℝ) ^ 4) ^ (32 : ℕ) := by
      have h1 : (X : ℝ) ≤ ((2 * B) ^ 128 : ℕ) := by exact_mod_cast hXhi.le
      have h2 : ((2 * B : ℕ) : ℝ) ^ (128 : ℕ) = (16 * (B : ℝ) ^ 4) ^ (32 : ℕ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow, mul_pow, ← pow_mul]
        have h16 : (16 : ℝ) ^ (32 : ℕ) = (2 : ℝ) ^ (128 : ℕ) := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← pow_mul]
        rw [h16]
      rw [Nat.cast_pow] at h1
      linarith
    have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast Nat.one_le_pow m 2 (by norm_num)
    have hBQ : (B : ℝ) ^ 2 ≤ Q := by exact_mod_cast hQbig.le
    have hB4Q3 : (B : ℝ) ^ 4 ≤ (Q : ℝ) ^ 3 := by
      calc (B : ℝ) ^ 4 = (B : ℝ) ^ 4 * 1 := (mul_one _).symm
        _ ≤ (B : ℝ) ^ 4 * (B : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hB1) (by positivity)
        _ = ((B : ℝ) ^ 2) ^ 3 := by ring
        _ ≤ (Q : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hBQ 3
    calc (X : ℝ) ^ ((1 : ℝ) / 32) ≤ ((16 * (B : ℝ) ^ 4) ^ (32 : ℕ)) ^ ((1 : ℝ) / 32) :=
          Real.rpow_le_rpow hXpos.le hpow (by norm_num)
      _ = 16 * (B : ℝ) ^ 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            show ((32 : ℕ) : ℝ) * ((1 : ℝ) / 32) = 1 by norm_num, Real.rpow_one]
      _ ≤ 16 * (Q : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hB4Q3 (by norm_num)
  have hXsplit : (X : ℝ) ≤ 16 * (Q : ℝ) ^ 3 * (X : ℝ) ^ ((31 : ℝ) / 32) := by
    calc (X : ℝ) = (X : ℝ) ^ ((1 : ℝ) / 32) * (X : ℝ) ^ ((31 : ℝ) / 32) := by
          rw [← Real.rpow_add hXpos]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right hX132 (Real.rpow_nonneg hXpos.le _)
  have hlog34 : (1 + Real.log (X : ℝ)) ^ 3 ≤ (1 + Real.log (X : ℝ)) ^ 4 := by
    have : 1 ≤ 1 + Real.log (X : ℝ) := by linarith
    calc (1 + Real.log (X : ℝ)) ^ 3 = (1 + Real.log (X : ℝ)) ^ 3 * 1 := by ring
      _ ≤ (1 + Real.log (X : ℝ)) ^ 3 * (1 + Real.log (X : ℝ)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  calc |(regionIISum A σ Q b Y Z : ℝ)| ≤ 256 * (X : ℝ) * (1 + Real.log X) ^ 3 := by linarith
    _ ≤ 256 * (16 * (Q : ℝ) ^ 3 * (X : ℝ) ^ ((31 : ℝ) / 32)) * (1 + Real.log X) ^ 4 :=
        mul_le_mul (by linarith) hlog34 (by positivity) (by positivity)
    _ = _ := by ring

private lemma regionII_rect_bounds
    (C₁ C₂ P : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hP32 : 32 ≤ P)
    (hrect_signed : RectSignedHyp C₁) (hrect_unsigned : RectUnsignedHyp C₂)
    {Q A B X d₂ c₀ : ℕ} {σ : ℤ}
    (hQ1 : 1 ≤ Q) (hQ4 : 4 ∣ Q) (hσ : σ = 1 ∨ σ = -1) (hB2 : 2 ≤ B) (hQsm : Q ≤ B ^ 2)
    (hd₂1 : 1 ≤ d₂) (hodd : Odd d₂) (hAd₂ : Nat.Coprime A d₂)
    (hcop_c : Nat.Coprime (c₀ : ℤ).natAbs d₂) (hd₂_le_X : d₂ ≤ X)
    (hP_d2_hi : (d₂ : ℝ) ≤ P * (B : ℝ) ^ 64) (hP_d2_lo : (B : ℝ) ^ 62 ≤ P * (d₂ : ℝ)) :
    (∀ a₁ b₁ a₂ b₂ : ℕ, ((b₁ - a₁ : ℕ) : ℝ) ≤ P * (B : ℝ) ^ 56 →
      ((b₂ - a₂ : ℕ) : ℝ) ≤ P ^ 2 * (B : ℝ) ^ 2 * d₂ →
      |∑ x ∈ Finset.Ioc a₁ b₁, ∑ y ∈ Finset.Ioc a₂ b₂,
        if ((x * y : ℕ) : ZMod (Nat.lcm Q d₂)) = ((c₀ : ℤ) : ZMod (Nat.lcm Q d₂)) then (chi4 x : ℝ) else 0| ≤
        32 * P ^ 2 * C₁ * (Q : ℝ) ^ 3 * (tau d₂ : ℝ) * (B : ℝ) ^ 52 * (1 + Real.log X) ^ 3) ∧
    (∀ a₁ b₁ a₂ b₂ : ℕ, ((b₁ - a₁ : ℕ) : ℝ) ≤ P * (B : ℝ) ^ 56 →
      ((b₂ - a₂ : ℕ) : ℝ) ≤ P ^ 2 * (B : ℝ) ^ 2 * d₂ →
      (∑ x ∈ Finset.Ioc a₁ b₁, ∑ y ∈ Finset.Ioc a₂ b₂,
        if ((A * x * y : ℕ) : ZMod d₂) = (-σ : ZMod d₂) then (1 : ℝ) else 0) ≤
        ((1 : ℝ) / d₂) * ((b₁ - a₁ : ℕ) : ℝ) * ((b₂ - a₂ : ℕ) : ℝ) +
        4 * P ^ 2 * C₂ * (tau d₂ : ℝ) * (B : ℝ) ^ 48 * (1 + Real.log X) ^ 3) := by
  set Lmod := Nat.lcm Q d₂
  have hPpos : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  have hlogX0 : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hlogd20 : 0 ≤ 1 + Real.log (d₂ : ℝ) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ d₂ by exact_mod_cast hd₂1)]
  have hlogd2 : 1 + Real.log (d₂ : ℝ) ≤ 1 + Real.log X := by
    linarith [Real.log_le_log (Nat.cast_pos.mpr hd₂1) (show (d₂ : ℝ) ≤ X by exact_mod_cast hd₂_le_X)]
  have hlog13 : 1 + Real.log (X : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ 3 := by
    have h1 : 1 ≤ 1 + Real.log (X : ℝ) := by linarith
    calc 1 + Real.log (X : ℝ) = (1 + Real.log (X : ℝ)) * 1 := (mul_one _).symm
      _ ≤ (1 + Real.log (X : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ h1) (by linarith)
      _ = (1 + Real.log (X : ℝ)) ^ 3 := by ring
  have hd₂_le_L : (d₂ : ℝ) ≤ Lmod := by
    exact_mod_cast Nat.le_of_dvd (Nat.lcm_pos (by omega) hd₂1) (Nat.dvd_lcm_right Q d₂)
  have hL_le_Qd2 : (Lmod : ℝ) ≤ Q * d₂ := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (by omega) hd₂1) (Nat.lcm_dvd_mul Q d₂)
  have htauL : (tau Lmod : ℝ) ≤ 2 * (Q : ℝ) ^ ((1 : ℝ) / 2) * tau d₂ :=
    (by exact_mod_cast le_trans (tau_le_of_dvd (by positivity) (Nat.lcm_dvd_mul Q d₂)) (tau_mul_le Q d₂) :
      (tau Lmod : ℝ) ≤ (tau Q : ℝ) * tau d₂).trans
      (mul_le_mul_of_nonneg_right (tau_le_two_mul_rpow_half Q hQ1) (Nat.cast_nonneg _))
  have hlogL0 : 0 ≤ 1 + Real.log (Lmod : ℝ) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ Lmod by exact_mod_cast Nat.lcm_pos (by omega) hd₂1)]
  have hlogL : 1 + Real.log (Lmod : ℝ) ≤ 4 * (Q : ℝ) ^ ((1 : ℝ) / 4) * (1 + Real.log X) := by
    have h1 := Real.log_le_log (Nat.cast_pos.mpr (Nat.lcm_pos (by omega) hd₂1)) hL_le_Qd2
    rw [Real.log_mul (by positivity) (by positivity)] at h1
    have hlogQ0 : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ1)
    have hlogd2_nn : 0 ≤ Real.log (d₂ : ℝ) := Real.log_nonneg (by exact_mod_cast hd₂1)
    have hlogQ := one_add_log_le_mul_rpow 4 (by norm_num) Q (by exact_mod_cast hQ1)
    norm_num at hlogQ
    calc 1 + Real.log (Lmod : ℝ) ≤ (1 + Real.log Q) * (1 + Real.log d₂) := by nlinarith
      _ ≤ (4 * (Q : ℝ) ^ ((1 : ℝ) / 4)) * (1 + Real.log X) :=
          mul_le_mul hlogQ hlogd2 hlogd20 (by positivity)
  have hd2_34 : (d₂ : ℝ) ^ ((3 : ℝ) / 4) ≤ P * (B : ℝ) ^ 48 := by
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hP_d2_hi (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rw [Real.mul_rpow hPpos.le (by positivity)] at h1
    have hB48 : ((B : ℝ) ^ (64 : ℕ)) ^ ((3 : ℝ) / 4) = (B : ℝ) ^ 48 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hP34 : P ^ ((3 : ℝ) / 4) ≤ P := by
      conv_rhs => rw [← Real.rpow_one P]
      exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
    rw [hB48] at h1; exact h1.trans (mul_le_mul_of_nonneg_right hP34 (by positivity))
  have hQ2_B4 : (Q : ℝ) ^ 2 ≤ (B : ℝ) ^ 4 := by
    have hQB : (Q : ℝ) ≤ (B : ℝ) ^ 2 := by exact_mod_cast hQsm
    calc (Q : ℝ) ^ 2 ≤ ((B : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQB 2
      _ = (B : ℝ) ^ 4 := by ring
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ1
  have hQ_rpow2 : (Q : ℝ) ^ ((1 : ℝ) / 2) * (Q : ℝ) ^ ((3 : ℝ) / 4) * ((Q : ℝ) ^ ((1 : ℝ) / 4)) ^ 3 = (Q : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hQpos.le, ← Real.rpow_add hQpos, ← Real.rpow_add hQpos]; norm_num
  have hQ_rpow34 : (Q : ℝ) ^ ((1 : ℝ) / 2) * (Q : ℝ) ^ ((1 : ℝ) / 4) ≤ (Q : ℝ) ^ 2 := by
    rw [← Real.rpow_add hQpos, show (Q : ℝ) ^ (2 : ℕ) = (Q : ℝ) ^ (2 : ℝ) by norm_cast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hQ1) (by norm_num)
  have hIJ_d2 : ∀ a₁ b₁ a₂ b₂ : ℕ, ((b₁ - a₁ : ℕ) : ℝ) ≤ P * (B : ℝ) ^ 56 →
      ((b₂ - a₂ : ℕ) : ℝ) ≤ P ^ 2 * (B : ℝ) ^ 2 * d₂ →
      (((Finset.Ioc a₁ b₁).card + (Finset.Ioc a₂ b₂).card : ℝ) / d₂) ≤ 2 * P ^ 2 * (B : ℝ) ^ 2 := by
    intro a₁ b₁ a₂ b₂ hI hJ
    have hd2pos : (0 : ℝ) < d₂ := Nat.cast_pos.mpr hd₂1
    have h1 : ((Finset.Ioc a₁ b₁).card : ℝ) / d₂ ≤ P ^ 2 := by
      rw [Nat.card_Ioc]
      have hB56 : (B : ℝ) ^ 56 ≤ (B : ℝ) ^ 62 := pow_le_pow_right₀ hB1 (by norm_num)
      calc ((b₁ - a₁ : ℕ) : ℝ) / d₂ ≤ (P * (B : ℝ) ^ 56) / d₂ := div_le_div_of_nonneg_right hI hd2pos.le
        _ ≤ (P * (B : ℝ) ^ 62) / d₂ := by gcongr
        _ ≤ (P * (P * (d₂ : ℝ))) / d₂ := by gcongr
        _ = P ^ 2 := by field_simp
    have h2 : ((Finset.Ioc a₂ b₂).card : ℝ) / d₂ ≤ P ^ 2 * (B : ℝ) ^ 2 := by
      rw [Nat.card_Ioc, div_le_iff₀ hd2pos]; exact hJ
    have h1' : P ^ 2 ≤ P ^ 2 * (B : ℝ) ^ 2 := by
      have hB2_1 : (1 : ℝ) ≤ (B : ℝ) ^ 2 := one_le_pow₀ hB1
      nlinarith only [sq_nonneg P, hB2_1]
    rw [add_div]; linarith only [h1, h2, h1']
  constructor
  · intro a₁ b₁ a₂ b₂ hI hJ
    refine (hrect_signed Q d₂ hQ1 hQ4 hd₂1 hodd (c₀ : ℤ) hcop_c a₁ b₁ a₂ b₂).trans ?_
    have hIJ : (((Finset.Ioc a₁ b₁).card + (Finset.Ioc a₂ b₂).card : ℝ) / Lmod) ≤ 2 * P ^ 2 * (B : ℝ) ^ 2 :=
      (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hd₂1) hd₂_le_L).trans (hIJ_d2 a₁ b₁ a₂ b₂ hI hJ)
    have h1 : (((Finset.Ioc a₁ b₁).card + (Finset.Ioc a₂ b₂).card : ℝ) / Lmod) *
        (tau Lmod : ℝ) * (1 + Real.log Lmod) ≤ 16 * P ^ 2 * (tau d₂ : ℝ) * (B : ℝ) ^ 52 * (1 + Real.log X) ^ 3 := by
      have ha : (tau Lmod : ℝ) * (1 + Real.log Lmod) ≤ 8 * (B : ℝ) ^ 4 * (tau d₂ : ℝ) * (1 + Real.log X) := by
        have hQ4' := hQ_rpow34.trans hQ2_B4
        calc (tau Lmod : ℝ) * (1 + Real.log Lmod)
            ≤ (2 * (Q : ℝ) ^ ((1 : ℝ) / 2) * tau d₂) * (4 * (Q : ℝ) ^ ((1 : ℝ) / 4) * (1 + Real.log X)) :=
              mul_le_mul htauL hlogL hlogL0 (by positivity)
          _ = 8 * ((Q : ℝ) ^ ((1 : ℝ) / 2) * (Q : ℝ) ^ ((1 : ℝ) / 4)) * (tau d₂ : ℝ) * (1 + Real.log X) := by ring
          _ ≤ 8 * (B : ℝ) ^ 4 * (tau d₂ : ℝ) * (1 + Real.log X) := by gcongr
      have hB6 : (B : ℝ) ^ 6 ≤ (B : ℝ) ^ 52 := pow_le_pow_right₀ hB1 (by norm_num)
      calc _ = (((Finset.Ioc a₁ b₁).card + (Finset.Ioc a₂ b₂).card : ℝ) / Lmod) * ((tau Lmod : ℝ) * (1 + Real.log Lmod)) := by ring
        _ ≤ (2 * P ^ 2 * (B : ℝ) ^ 2) * (8 * (B : ℝ) ^ 4 * (tau d₂ : ℝ) * (1 + Real.log X)) :=
            mul_le_mul hIJ ha (by positivity) (by positivity)
        _ = 16 * P ^ 2 * (tau d₂ : ℝ) * (B : ℝ) ^ 6 * (1 + Real.log X) := by ring
        _ ≤ 16 * P ^ 2 * (tau d₂ : ℝ) * (B : ℝ) ^ 52 * (1 + Real.log X) ^ 3 := by gcongr
    have h2 : (tau Lmod : ℝ) * (Lmod : ℝ) ^ ((3 : ℝ) / 4) * (1 + Real.log Lmod) ^ 3 ≤
        16 * P ^ 2 * (tau d₂ : ℝ) * (B : ℝ) ^ 52 * (1 + Real.log X) ^ 3 := by
      have hL34 : (Lmod : ℝ) ^ ((3 : ℝ) / 4) ≤ (Q : ℝ) ^ ((3 : ℝ) / 4) * (P * (B : ℝ) ^ 48) :=
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hL_le_Qd2 (by norm_num)).trans
          (by rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]; exact mul_le_mul_of_nonneg_left hd2_34 (by positivity))
      have h128 : 128 * P ≤ 16 * P ^ 2 := by nlinarith only [hP32]
      calc _ ≤ ((2 * (Q : ℝ) ^ ((1 : ℝ) / 2) * tau d₂) * ((Q : ℝ) ^ ((3 : ℝ) / 4) * (P * (B : ℝ) ^ 48))) *
              (4 * (Q : ℝ) ^ ((1 : ℝ) / 4) * (1 + Real.log X)) ^ 3 :=
            mul_le_mul (mul_le_mul htauL hL34 (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity))
              (pow_le_pow_left₀ hlogL0 hlogL 3) (by positivity) (by positivity)
        _ = (128 * P) * ((Q : ℝ) ^ ((1 : ℝ) / 2) * (Q : ℝ) ^ ((3 : ℝ) / 4) * ((Q : ℝ) ^ ((1 : ℝ) / 4)) ^ 3) *
              (tau d₂ : ℝ) * (B : ℝ) ^ 48 * (1 + Real.log X) ^ 3 := by ring
        _ = (128 * P) * (Q : ℝ) ^ 2 * (tau d₂ : ℝ) * (B : ℝ) ^ 48 * (1 + Real.log X) ^ 3 := by rw [hQ_rpow2]
        _ ≤ (16 * P ^ 2) * (B : ℝ) ^ 4 * (tau d₂ : ℝ) * (B : ℝ) ^ 48 * (1 + Real.log X) ^ 3 := by gcongr
        _ = 16 * P ^ 2 * (tau d₂ : ℝ) * (B : ℝ) ^ 52 * (1 + Real.log X) ^ 3 := by ring
    have hsum12 : (((Finset.Ioc a₁ b₁).card + (Finset.Ioc a₂ b₂).card : ℝ) / Lmod) * (tau Lmod : ℝ) * (1 + Real.log Lmod) +
        (tau Lmod : ℝ) * (Lmod : ℝ) ^ ((3 : ℝ) / 4) * (1 + Real.log Lmod) ^ 3 ≤
        32 * P ^ 2 * (tau d₂ : ℝ) * (B : ℝ) ^ 52 * (1 + Real.log X) ^ 3 := by linarith only [h1, h2]
    calc C₁ * (Q : ℝ) ^ 3 * _ ≤ C₁ * (Q : ℝ) ^ 3 * (32 * P ^ 2 * (tau d₂ : ℝ) * (B : ℝ) ^ 52 * (1 + Real.log X) ^ 3) :=
          mul_le_mul_of_nonneg_left hsum12 (by positivity)
      _ = _ := by ring
  · intro a₁ b₁ a₂ b₂ hI hJ
    refine (hrect_unsigned d₂ A hd₂1 hodd hAd₂ σ hσ a₁ b₁ a₂ b₂).trans ?_
    rw [Nat.card_Ioc, Nat.card_Ioc]
    have harea : ((b₁ - a₁ : ℕ) : ℝ) * ((b₂ - a₂ : ℕ) : ℝ) / d₂ =
        ((1 : ℝ) / d₂) * ((b₁ - a₁ : ℕ) : ℝ) * ((b₂ - a₂ : ℕ) : ℝ) := by ring
    rw [harea]; refine add_le_add le_rfl ?_
    have hIJ := hIJ_d2 a₁ b₁ a₂ b₂ hI hJ; rw [Nat.card_Ioc, Nat.card_Ioc] at hIJ
    have hB248 : (B : ℝ) ^ 2 ≤ (B : ℝ) ^ 48 := pow_le_pow_right₀ hB1 (by norm_num)
    have ht1 : ((((b₁ - a₁ : ℕ) : ℝ) + ((b₂ - a₂ : ℕ) : ℝ)) / d₂) * (tau d₂ : ℝ) * (1 + Real.log d₂) ≤
        2 * P ^ 2 * (tau d₂ : ℝ) * (B : ℝ) ^ 48 * (1 + Real.log X) ^ 3 := by
      calc _ = ((((b₁ - a₁ : ℕ) : ℝ) + ((b₂ - a₂ : ℕ) : ℝ)) / d₂) * (1 + Real.log d₂) * (tau d₂ : ℝ) := by ring
        _ ≤ (2 * P ^ 2 * (B : ℝ) ^ 2) * (1 + Real.log X) * (tau d₂ : ℝ) := by gcongr
        _ = 2 * P ^ 2 * (tau d₂ : ℝ) * (B : ℝ) ^ 2 * (1 + Real.log X) := by ring
        _ ≤ 2 * P ^ 2 * (tau d₂ : ℝ) * (B : ℝ) ^ 48 * (1 + Real.log X) ^ 3 := by gcongr
    have ht2 : (tau d₂ : ℝ) * (d₂ : ℝ) ^ ((3 : ℝ) / 4) * (1 + Real.log d₂) ^ 3 ≤
        2 * P ^ 2 * (tau d₂ : ℝ) * (B : ℝ) ^ 48 * (1 + Real.log X) ^ 3 := by
      have hP2 : P ≤ 2 * P ^ 2 := by nlinarith only [hP1]
      calc _ ≤ ((tau d₂ : ℝ) * (P * (B : ℝ) ^ 48)) * (1 + Real.log X) ^ 3 := by gcongr
        _ = P * (tau d₂ : ℝ) * (B : ℝ) ^ 48 * (1 + Real.log X) ^ 3 := by ring
        _ ≤ (2 * P ^ 2) * (tau d₂ : ℝ) * (B : ℝ) ^ 48 * (1 + Real.log X) ^ 3 := by gcongr
    have hsum12 : ((((b₁ - a₁ : ℕ) : ℝ) + ((b₂ - a₂ : ℕ) : ℝ)) / d₂) * (tau d₂ : ℝ) * (1 + Real.log d₂) +
        (tau d₂ : ℝ) * (d₂ : ℝ) ^ ((3 : ℝ) / 4) * (1 + Real.log d₂) ^ 3 ≤
        4 * P ^ 2 * (tau d₂ : ℝ) * (B : ℝ) ^ 48 * (1 + Real.log X) ^ 3 := by linarith only [ht1, ht2]
    calc C₂ * _ ≤ C₂ * (4 * P ^ 2 * (tau d₂ : ℝ) * (B : ℝ) ^ 48 * (1 + Real.log X) ^ 3) :=
          mul_le_mul_of_nonneg_left hsum12 hC₂
      _ = _ := by ring

private lemma regionII_inner_d2_bound
    (C₁ C₂ P : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hP32 : 32 ≤ P) (hP65 : (2 : ℝ) ^ 65 ≤ P) (hP128 : (2 : ℝ) ^ 128 ≤ P ^ 2)
    (hrect_signed : RectSignedHyp C₁) (hrect_unsigned : RectUnsignedHyp C₂)
    {Q b A : ℕ} {σ : ℤ} {m X Y d₂ : ℕ}
    (hQ1 : 1 ≤ Q) (hQ4 : 4 ∣ Q) (hσ : σ = 1 ∨ σ = -1) (hA2 : 2 ≤ A) (hv : ∃ v, A = 2 ^ v)
    (hm : 1 ≤ m) (hAB : A ≤ 2 ^ m) (hXlo : (2 ^ m) ^ 128 ≤ X) (hXhi : X < (2 * 2 ^ m) ^ 128)
    (hAY : |((A * Y : ℕ) : ℝ) - (X : ℝ)| ≤ 2 * (A : ℝ)) (hQsm : Q ≤ (2 ^ m) ^ 2)
    (hd₂1 : 1 ≤ d₂) :
    |∑ d₁ ∈ Finset.Icc 1 Y,
        if d₁ * d₁ < Y ∧ (d₂ * d₂ : ℤ) < (A * Y : ℤ) + σ ∧ (2 ^ m) ^ 126 < d₁ * d₂ then
          (chi4 d₁ : ℝ) * (chi4 d₂ : ℝ) * (countE1 A σ Q b Y d₁ d₂ : ℝ) else 0| ≤
      if d₂ ≤ 2 ^ 65 * (2 ^ m) ^ 64 then
        4 * P ^ 3 * ((2 ^ m : ℕ) : ℝ) ^ 58 +
        (64 * P ^ 2 * C₁ * (Q : ℝ) ^ 3 + 16 * P ^ 2 * C₂) *
          (tau d₂ : ℝ) * ((2 ^ m : ℕ) : ℝ) ^ 60 * (1 + Real.log (X : ℝ)) ^ 3
      else 0 := by
  have ⟨hY1, hYX, hAY1, h2_128⟩ := scale_basic_bounds hA2 hm hAB hXlo hAY
  rcases hv with ⟨v, hvA⟩
  set B := 2 ^ m; set Z := B ^ 126; set K := B ^ 8; set D2max := 2 ^ 65 * B ^ 64
  have hB2 : 2 ≤ B := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hm)
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  have hPpos : 0 < P := by linarith
  have hlogX0 : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  by_cases hcond2 : Odd d₂ ∧ (d₂ * d₂ : ℤ) < (A * Y : ℤ) + σ ∧ Z / d₂ < Nat.sqrt (Y - 1)
  · rcases hcond2 with ⟨hodd, hd₂_sq, hDlt⟩
    have hd₂_sqN : d₂ * d₂ ≤ 2 * X := le_trans (by exact_mod_cast (show (d₂ * d₂ : ℤ) ≤ (A * Y + 1 : ℕ) by
      rcases hσ with rfl | rfl <;> omega)) hAY1
    have hd₂_le_D2max : d₂ ≤ D2max := by
      by_contra hgt; push Not at hgt
      have h1 := Nat.mul_lt_mul'' hgt hgt
      have h2 : 2 * (2 * B) ^ 128 ≤ D2max * D2max := by
        dsimp [D2max]; ring_nf; nlinarith [Nat.one_le_pow 128 B (by omega)]
      omega
    rw [if_pos hd₂_le_D2max]
    have hd₂_le_X : d₂ ≤ X := by
      by_contra hgt; push Not at hgt
      have h1 := Nat.mul_lt_mul'' hgt hgt
      have h2 : 2 * X ≤ X * X := by nlinarith
      omega
    have hDmax_lt : Nat.sqrt (Y - 1) < 2 ^ 64 * B ^ 64 := by
      by_contra hge; push Not at hge
      have h1 := Nat.mul_le_mul hge hge
      have h2 := Nat.sqrt_le (Y - 1)
      have h3 : (2 * B) ^ 128 = (2 ^ 64 * B ^ 64) * (2 ^ 64 * B ^ 64) := by ring
      omega
    have hP_d2_hi : (d₂ : ℝ) ≤ P * (B : ℝ) ^ 64 := by
      have h1 : (d₂ : ℝ) ≤ (2 : ℝ) ^ 65 * (B : ℝ) ^ 64 := by exact_mod_cast hd₂_le_D2max
      exact h1.trans (mul_le_mul_of_nonneg_right hP65 (by positivity))
    have hP_d2_lo : (B : ℝ) ^ 62 ≤ P * (d₂ : ℝ) := by
      have h1 := lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul (by omega)).mp hDlt)
        (Nat.mul_le_mul_right d₂ hDmax_lt.le)
      have h2 : B ^ 64 * B ^ 62 < B ^ 64 * (2 ^ 64 * d₂) := by
        have : B ^ 64 * B ^ 62 = B ^ 126 := by ring
        have : B ^ 64 * (2 ^ 64 * d₂) = (2 ^ 64 * B ^ 64) * d₂ := by ring
        omega
      have h3 : (B : ℝ) ^ 62 ≤ (2 : ℝ) ^ 64 * (d₂ : ℝ) := by exact_mod_cast (Nat.lt_of_mul_lt_mul_left h2).le
      have h264 : (2 : ℝ) ^ 64 ≤ P := (pow_le_pow_right₀ (by norm_num) (by norm_num : 64 ≤ 65)).trans hP65
      exact h3.trans (mul_le_mul_of_nonneg_right h264 (Nat.cast_nonneg _))
    by_cases hcompat : ∃ c₀ : ℕ, c₀ % Q = b % Q ∧ (d₂ : ℤ) ∣ (A * c₀ : ℤ) + σ
    · rcases hcompat with ⟨c₀, hcQ, hcd₂⟩
      have hAd₂ : Nat.Coprime A d₂ := by rw [hvA]; exact Nat.Coprime.pow_left v (Nat.coprime_two_left.mpr hodd)
      have hcop_c : Nat.Coprime (c₀ : ℤ).natAbs d₂ := by simpa using coprime_of_dvd_mul_add_pm1 hσ hcd₂
      set Dmin := Z / d₂; set Dmax := Nat.sqrt (Y - 1); set M₂ := ((d₂ * d₂ : ℤ) - σ).toNat
      set Lfn : ℕ → ℕ := fun d₁ => max d₁ (M₂ / (A * d₁)); set Ufn : ℕ → ℕ := fun d₁ => Y / d₁
      set Lmod := Nat.lcm Q d₂
      let f : ℕ → ℕ → ℝ := fun d₁ e₁ =>
        if ((d₁ * e₁ : ℕ) : ZMod Lmod) = ((c₀ : ℤ) : ZMod Lmod) then (chi4 d₁ : ℝ) else 0
      let g : ℕ → ℕ → ℝ := fun d₁ e₁ =>
        if ((A * d₁ * e₁ : ℕ) : ZMod d₂) = (-σ : ZMod d₂) then (1 : ℝ) else 0
      have hsum_eq : |∑ d₁ ∈ Finset.Icc 1 Y,
          if d₁ * d₁ < Y ∧ (d₂ * d₂ : ℤ) < (A * Y : ℤ) + σ ∧ Z < d₁ * d₂ then
            (chi4 d₁ : ℝ) * (chi4 d₂ : ℝ) * (countE1 A σ Q b Y d₁ d₂ : ℝ) else 0| ≤
          |∑ d₁ ∈ Finset.Ioc Dmin Dmax, ∑ e₁ ∈ Finset.Ioc (Lfn d₁) (Ufn d₁), f d₁ e₁| := by
        have hpull : (∑ d₁ ∈ Finset.Icc 1 Y,
            if d₁ * d₁ < Y ∧ (d₂ * d₂ : ℤ) < (A * Y : ℤ) + σ ∧ Z < d₁ * d₂ then
              (chi4 d₁ : ℝ) * (chi4 d₂ : ℝ) * (countE1 A σ Q b Y d₁ d₂ : ℝ) else 0) =
            (chi4 d₂ : ℝ) * ∑ d₁ ∈ Finset.Ioc Dmin Dmax, ∑ e₁ ∈ Finset.Ioc (Lfn d₁) (Ufn d₁), f d₁ e₁ := by
          rw [Finset.mul_sum]
          have hsub : Finset.Ioc Dmin Dmax ⊆ Finset.Icc 1 Y := fun d₁ hd₁ => by
            simp only [Finset.mem_Ioc, Finset.mem_Icc] at hd₁ ⊢
            have hsq := Nat.le_sqrt.mp hd₁.2
            have hd1_1 : 1 ≤ d₁ := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hd₁.1)
            exact ⟨hd1_1, le_trans (Nat.le_mul_self d₁) (by omega)⟩
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun d₁ hd₁ => ?_; simp only [Finset.mem_Ioc] at hd₁
            have hd1_1 : 1 ≤ d₁ := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hd₁.1)
            have hsq : d₁ * d₁ < Y := by have := Nat.le_sqrt.mp hd₁.2; omega
            rw [if_pos ⟨hsq, hd₂_sq, (Nat.div_lt_iff_lt_mul (by omega)).mp hd₁.1⟩]
            have hcE : (countE1 A σ Q b Y d₁ d₂ : ℝ) =
                ∑ e₁ ∈ Finset.Ioc (Lfn d₁) (Ufn d₁),
                  if ((d₁ * e₁ : ℕ) : ZMod Lmod) = ((c₀ : ℤ) : ZMod Lmod) then (1 : ℝ) else 0 := by
              have hZ : (countE1 A σ Q b Y d₁ d₂ : ℝ) = ((∑ e₁ ∈ Finset.Ioc (Lfn d₁) (Ufn d₁),
                  if (d₁ * e₁) % Q = b % Q ∧ (d₂ : ℤ) ∣ (A * (d₁ * e₁) : ℤ) + σ then (1 : ℤ) else 0 : ℤ) : ℝ) := by
                exact_mod_cast countE1_eq_sum_Ioc (Q := Q) (b := b) (Y := Y) (d₁ := d₁) (d₂ := d₂)
                  (by omega) hd1_1 hd₂1 hσ
              rw [hZ, Int.cast_sum]
              refine Finset.sum_congr rfl fun e₁ _ => ?_
              have hiff := mod_and_dvd_iff_zmod_lcm hAd₂ hcQ hcd₂ (n := d₁ * e₁)
              rw [Nat.cast_mul] at hiff
              by_cases h : (d₁ * e₁) % Q = b % Q ∧ (d₂ : ℤ) ∣ (A * (d₁ * e₁) : ℤ) + σ
              · rw [if_pos h, Int.cast_one, if_pos (by simpa only [Nat.cast_mul] using hiff.mp h)]
              · rw [if_neg h, Int.cast_zero, if_neg (fun h' => h (hiff.mpr (by simpa only [Nat.cast_mul] using h')))]
            rw [hcE, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun e₁ _ => ?_
            change (chi4 d₁ : ℝ) * (chi4 d₂ : ℝ) * (if ((d₁ * e₁ : ℕ) : ZMod Lmod) = ((c₀ : ℤ) : ZMod Lmod) then (1 : ℝ) else 0) =
              (chi4 d₂ : ℝ) * (if ((d₁ * e₁ : ℕ) : ZMod Lmod) = ((c₀ : ℤ) : ZMod Lmod) then (chi4 d₁ : ℝ) else 0)
            split_ifs <;> ring
          · intro d₁ _ hnot; simp only [Finset.mem_Ioc] at hnot
            rw [if_neg fun ⟨h1, _, h3⟩ => hnot ⟨(Nat.div_lt_iff_lt_mul (by omega)).mpr h3, Nat.le_sqrt.mpr (by omega)⟩]
        rw [hpull, abs_mul]
        simpa using mul_le_mul_of_nonneg_right (abs_chi4_le_one d₂) (abs_nonneg _)
      have hfg : ∀ x y, |f x y| ≤ g x y := fun x y => by
        show |if ((x * y : ℕ) : ZMod Lmod) = ((c₀ : ℤ) : ZMod Lmod) then (chi4 x : ℝ) else 0| ≤
          if ((A * x * y : ℕ) : ZMod d₂) = (-σ : ZMod d₂) then (1 : ℝ) else 0
        split_ifs with h1 h2
        · exact abs_chi4_le_one x
        · exfalso; apply h2
          simpa [mul_assoc] using dvd_mul_add_iff_zmod.mp ((mod_and_dvd_iff_zmod_lcm hAd₂ hcQ hcd₂ (n := x * y)).mpr h1).2
        · simp
        · simp
      have hLU : ∀ x ∈ Finset.Ioc Dmin Dmax, Lfn x ≤ Ufn x := fun x hx => by
        simp only [Finset.mem_Ioc] at hx
        have hx1 : 1 ≤ x := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hx.1)
        have hsq := Nat.le_sqrt.mp hx.2
        have hM2 : M₂ ≤ A * Y := by
          have : (d₂ * d₂ : ℤ) - σ < A * Y := by linarith
          dsimp [M₂]; omega
        exact max_le ((Nat.le_div_iff_mul_le hx1).mpr (by omega))
          (le_trans (Nat.div_le_div_right hM2) (by rw [Nat.mul_div_mul_left Y x (by omega)]))
      have hU_anti : ∀ x y, x ∈ Finset.Ioc Dmin Dmax → y ∈ Finset.Ioc Dmin Dmax → x ≤ y → Ufn y ≤ Ufn x :=
        fun x y hx _ hxy => Nat.div_le_div_left hxy (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hx).1))
      set H : ℝ := P ^ 2 * (B : ℝ) ^ 2 * d₂
      have hH : ∀ x ∈ Finset.Ioc Dmin Dmax, (Ufn x : ℝ) ≤ H := fun x hx => by
        simp only [Finset.mem_Ioc] at hx
        have hx1 : 1 ≤ x := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hx.1)
        have h1 : (Ufn x : ℝ) ≤ (Y : ℝ) / x := by
          rw [le_div_iff₀ (Nat.cast_pos.mpr hx1)]; exact_mod_cast Nat.div_mul_le_self Y x
        have h2 : (Y : ℝ) ≤ P ^ 2 * (B : ℝ) ^ 128 := by
          have hY2 : (Y : ℝ) ≤ (((2 * B) ^ 128 : ℕ) : ℝ) := by exact_mod_cast (lt_of_le_of_lt hYX hXhi).le
          rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, mul_pow] at hY2
          exact hY2.trans (mul_le_mul_of_nonneg_right hP128 (by positivity))
        have h3 : (B : ℝ) ^ 126 ≤ (x : ℝ) * d₂ := by
          exact_mod_cast ((Nat.div_lt_iff_lt_mul (by omega)).mp hx.1).le
        have h4 : (Y : ℝ) / x ≤ (P ^ 2 * (B : ℝ) ^ 128) * d₂ / (B : ℝ) ^ 126 := by
          rw [div_le_div_iff₀ (Nat.cast_pos.mpr hx1) (by positivity)]
          calc (Y : ℝ) * (B : ℝ) ^ 126 ≤ (P ^ 2 * (B : ℝ) ^ 128) * (B : ℝ) ^ 126 :=
                mul_le_mul_of_nonneg_right h2 (by positivity)
            _ ≤ (P ^ 2 * (B : ℝ) ^ 128) * ((x : ℝ) * d₂) := mul_le_mul_of_nonneg_left h3 (by positivity)
            _ = _ := by ring
        have h5 : (P ^ 2 * (B : ℝ) ^ 128) * d₂ / (B : ℝ) ^ 126 = H := by dsimp [H]; field_simp
        linarith only [h1, h4, h5]
      have hΔ_bd : ∀ a b : ℕ, b ≤ Dmax → (((b - a) / K + 1 : ℕ) : ℝ) ≤ P * (B : ℝ) ^ 56 := by
        intro a b hb
        have hba : b - a < 2 ^ 64 * B ^ 64 := lt_of_le_of_lt (le_trans (Nat.sub_le b a) hb) hDmax_lt
        have hdiv : (b - a) / K ≤ 2 ^ 64 * B ^ 56 := by
          have hmul : b - a ≤ K * (2 ^ 64 * B ^ 56) := by
            have : K * (2 ^ 64 * B ^ 56) = 2 ^ 64 * B ^ 64 := by dsimp [K]; ring
            omega
          exact (Nat.div_le_iff_le_mul_add_pred (by positivity)).mpr (by omega)
        have h1pos : 1 ≤ 2 ^ 64 * B ^ 56 := Nat.one_le_iff_ne_zero.mpr (by positivity)
        have hcast : (((b - a) / K + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 65 * (B : ℝ) ^ 56 := by
          exact_mod_cast (show (b - a) / K + 1 ≤ 2 ^ 65 * B ^ 56 by omega)
        exact hcast.trans (mul_le_mul_of_nonneg_right hP65 (by positivity))
      obtain ⟨h_int, h_bdry⟩ := regionII_rect_bounds C₁ C₂ P hC₁ hC₂ hP32 hrect_signed hrect_unsigned
        hQ1 hQ4 hσ hB2 hQsm hd₂1 hodd hAd₂ hcop_c hd₂_le_X hP_d2_hi hP_d2_lo
      set A_int := 32 * P ^ 2 * C₁ * (Q : ℝ) ^ 3 * (tau d₂ : ℝ) * (B : ℝ) ^ 52 * (1 + Real.log X) ^ 3
      set B_err := 4 * P ^ 2 * C₂ * (tau d₂ : ℝ) * (B : ℝ) ^ 48 * (1 + Real.log X) ^ 3
      set Dstar := Nat.sqrt (M₂ / A)
      have hcross : ∀ x : ℕ, 1 ≤ x → (x ≤ M₂ / (A * x) ↔ x ≤ Dstar) := fun x hx1 => by
        rw [Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) hx1),
          show x * (A * x) = (x * x) * A by ring, ← Nat.le_div_iff_mul_le (by omega : 0 < A), Nat.le_sqrt]
      have hH0 : 0 ≤ H := by positivity
      have hsub1 : |∑ x ∈ Finset.Ioc Dmin (min Dmax Dstar), ∑ y ∈ Finset.Ioc (Lfn x) (Ufn x), f x y| ≤
          (K : ℝ) * A_int + 2 * (K : ℝ) * B_err + 2 * ((1 : ℝ) / d₂) * (P * (B : ℝ) ^ 56) * H := by
        have hΔ1 := hΔ_bd Dmin (min Dmax Dstar) (min_le_left _ _)
        refine (staircase_subinterval_bound Dmin (min Dmax Dstar) K (Nat.one_le_iff_ne_zero.mpr (by positivity))
          Lfn Ufn f g hfg (fun _ _ => by show 0 ≤ if _ then (1 : ℝ) else 0; split_ifs <;> norm_num)
          (Or.inr fun x y hx hy hxy => ?_)
          (fun x y hx hy hxy => hU_anti x y (by simp only [Finset.mem_Ioc] at hx ⊢; exact ⟨hx.1, le_trans hx.2 (min_le_left _ _)⟩)
            (by simp only [Finset.mem_Ioc] at hy ⊢; exact ⟨hy.1, le_trans hy.2 (min_le_left _ _)⟩) hxy)
          (fun x hx => hLU x (by simp only [Finset.mem_Ioc] at hx ⊢; exact ⟨hx.1, le_trans hx.2 (min_le_left _ _)⟩))
          H (fun x hx => hH x (by simp only [Finset.mem_Ioc] at hx ⊢; exact ⟨hx.1, le_trans hx.2 (min_le_left _ _)⟩))
          hH0 A_int B_err ((1 : ℝ) / d₂) (by positivity)
          (fun a₁ b₁ a₂ b₂ h1 h2 => h_int a₁ b₁ a₂ b₂ (le_trans (by exact_mod_cast h1) hΔ1) h2)
          (fun a₁ b₁ a₂ b₂ h1 h2 => h_bdry a₁ b₁ a₂ b₂ (le_trans (by exact_mod_cast h1) hΔ1) h2)).trans ?_
        · simp only [Finset.mem_Ioc, le_min_iff] at hx hy
          have hx1 : 1 ≤ x := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hx.1)
          have hy1 : 1 ≤ y := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hy.1)
          rw [show Lfn x = M₂ / (A * x) from max_eq_right ((hcross x hx1).mpr hx.2.2),
              show Lfn y = M₂ / (A * y) from max_eq_right ((hcross y hy1).mpr hy.2.2)]
          exact Nat.div_le_div_left (Nat.mul_le_mul_left A hxy) (by positivity)
        · gcongr
      have hsub2 : |∑ x ∈ Finset.Ioc (max Dmin Dstar) Dmax, ∑ y ∈ Finset.Ioc (Lfn x) (Ufn x), f x y| ≤
          (K : ℝ) * A_int + 2 * (K : ℝ) * B_err + 2 * ((1 : ℝ) / d₂) * (P * (B : ℝ) ^ 56) * H := by
        have hΔ2 := hΔ_bd (max Dmin Dstar) Dmax le_rfl
        refine (staircase_subinterval_bound (max Dmin Dstar) Dmax K (Nat.one_le_iff_ne_zero.mpr (by positivity))
          Lfn Ufn f g hfg (fun _ _ => by show 0 ≤ if _ then (1 : ℝ) else 0; split_ifs <;> norm_num)
          (Or.inl fun x y hx hy hxy => ?_)
          (fun x y hx hy hxy => hU_anti x y (by simp only [Finset.mem_Ioc] at hx ⊢; exact ⟨lt_of_le_of_lt (le_max_left _ _) hx.1, hx.2⟩)
            (by simp only [Finset.mem_Ioc] at hy ⊢; exact ⟨lt_of_le_of_lt (le_max_left _ _) hy.1, hy.2⟩) hxy)
          (fun x hx => hLU x (by simp only [Finset.mem_Ioc] at hx ⊢; exact ⟨lt_of_le_of_lt (le_max_left _ _) hx.1, hx.2⟩))
          H (fun x hx => hH x (by simp only [Finset.mem_Ioc] at hx ⊢; exact ⟨lt_of_le_of_lt (le_max_left _ _) hx.1, hx.2⟩))
          hH0 A_int B_err ((1 : ℝ) / d₂) (by positivity)
          (fun a₁ b₁ a₂ b₂ h1 h2 => h_int a₁ b₁ a₂ b₂ (le_trans (by exact_mod_cast h1) hΔ2) h2)
          (fun a₁ b₁ a₂ b₂ h1 h2 => h_bdry a₁ b₁ a₂ b₂ (le_trans (by exact_mod_cast h1) hΔ2) h2)).trans ?_
        · simp only [Finset.mem_Ioc, max_lt_iff] at hx hy
          have hx1 : 1 ≤ x := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hx.1.1)
          have hy1 : 1 ≤ y := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hy.1.1)
          rw [show Lfn x = x from max_eq_left (Nat.le_of_not_le fun h => not_le.mpr hx.1.2 ((hcross x hx1).mp h)),
              show Lfn y = y from max_eq_left (Nat.le_of_not_le fun h => not_le.mpr hy.1.2 ((hcross y hy1).mp h))]
          exact hxy
        · gcongr
      have hsplit := sum_Ioc_split_at Dmin Dmax Dstar (fun x => ∑ y ∈ Finset.Ioc (Lfn x) (Ufn x), f x y)
      have harea_simp : 4 * ((1 : ℝ) / d₂) * (P * (B : ℝ) ^ 56) * H = 4 * P ^ 3 * (B : ℝ) ^ 58 := by
        dsimp [H]; have hd2ne : (d₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp
      have hB56_60 : (B : ℝ) ^ 56 ≤ (B : ℝ) ^ 60 := pow_le_pow_right₀ hB1 (by norm_num)
      have hK_A : 2 * (K : ℝ) * A_int =
          64 * P ^ 2 * C₁ * (Q : ℝ) ^ 3 * (tau d₂ : ℝ) * (B : ℝ) ^ 60 * (1 + Real.log X) ^ 3 := by
        dsimp [K, A_int]; push_cast; ring
      have hK_B : 4 * (K : ℝ) * B_err ≤
          16 * P ^ 2 * C₂ * (tau d₂ : ℝ) * (B : ℝ) ^ 60 * (1 + Real.log X) ^ 3 := by
        have hKB : 4 * (K : ℝ) * B_err =
            16 * P ^ 2 * C₂ * (tau d₂ : ℝ) * (B : ℝ) ^ 56 * (1 + Real.log X) ^ 3 := by
          dsimp [K, B_err]; push_cast; ring
        rw [hKB]; gcongr
      have htri : |∑ x ∈ Finset.Ioc Dmin Dmax, ∑ y ∈ Finset.Ioc (Lfn x) (Ufn x), f x y| ≤
          |∑ x ∈ Finset.Ioc Dmin (min Dmax Dstar), ∑ y ∈ Finset.Ioc (Lfn x) (Ufn x), f x y| +
          |∑ x ∈ Finset.Ioc (max Dmin Dstar) Dmax, ∑ y ∈ Finset.Ioc (Lfn x) (Ufn x), f x y| := by
        rw [hsplit]; exact abs_add_le _ _
      linarith only [hsum_eq, htri, hsub1, hsub2, harea_simp, hK_A, hK_B]
    · rw [Finset.sum_eq_zero, abs_zero]
      · positivity
      intro d₁ _; split_ifs with h
      · have hc0 : countE1 A σ Q b Y d₁ d₂ = 0 := by
          unfold countE1; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          exact fun e₁ _ hc => hcompat ⟨d₁ * e₁, hc.2.2.2.1, hc.2.2.2.2⟩
        simp [hc0]
      · rfl
  · rw [Finset.sum_eq_zero, abs_zero]
    · split_ifs
      · positivity
      · exact le_rfl
    intro d₁ _; split_ifs with h
    · by_cases hodd : Odd d₂
      · exfalso; exact hcond2 ⟨hodd, h.2.1,
          lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul (by omega)).mpr h.2.2) (Nat.le_sqrt.mpr (by omega))⟩
      · simp [chi4_eq_zero_of_not_odd hodd]
    · rfl

private lemma regionII_bound_aux
    (C₁ C₂ P : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hP32 : 32 ≤ P) (hP65 : (2 : ℝ) ^ 65 ≤ P) (hP128 : (2 : ℝ) ^ 128 ≤ P ^ 2)
    (hrect_signed : RectSignedHyp C₁) (hrect_unsigned : RectUnsignedHyp C₂)
    (hsum_tau : ∀ N : ℕ, 1 ≤ N → (∑ n ∈ Finset.Icc 1 N, (tau n : ℝ)) ≤ (N : ℝ) * (1 + Real.log N))
    {Q b A : ℕ} {σ : ℤ} {m X Y : ℕ}
    (hQ1 : 1 ≤ Q) (hQ4 : 4 ∣ Q) (hσ : σ = 1 ∨ σ = -1) (hA2 : 2 ≤ A) (hv : ∃ v, A = 2 ^ v)
    (hm : 1 ≤ m) (hAB : A ≤ 2 ^ m) (hXlo : (2 ^ m) ^ 128 ≤ X) (hXhi : X < (2 * 2 ^ m) ^ 128)
    (hAY : |((A * Y : ℕ) : ℝ) - (X : ℝ)| ≤ 2 * (A : ℝ)) :
    |(regionIISum A σ Q b Y ((2 ^ m) ^ 126) : ℝ)| ≤
      (4096 + 256 * P ^ 4 * (1 + C₁ + C₂)) * (Q : ℝ) ^ 3 * (X : ℝ) ^ ((31 : ℝ) / 32) * (1 + Real.log (X : ℝ)) ^ 4 := by
  have ⟨_, _, _, h2_128⟩ := scale_basic_bounds hA2 hm hAB hXlo hAY
  have hPpos : 0 < P := by linarith
  have hlogX0 : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  by_cases hQbig : (2 ^ m) ^ 2 < Q
  · have h1 := regionII_bound_large_Q hsum_tau (b := b) hσ hA2 hm hAB hXlo hXhi hAY hQbig
    have h0 : 0 ≤ (Q : ℝ) ^ 3 * (X : ℝ) ^ ((31 : ℝ) / 32) * (1 + Real.log X) ^ 4 := by positivity
    nlinarith [show 0 ≤ 256 * P ^ 4 * (1 + C₁ + C₂) by positivity]
  push Not at hQbig
  set B := 2 ^ m; set D2max := 2 ^ 65 * B ^ 64
  have hB2 : 2 ≤ B := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hm)
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  have hB124 : (B : ℝ) ^ 124 ≤ (X : ℝ) ^ ((31 : ℝ) / 32) := by
    have h1 := Real.rpow_le_rpow (by positivity) (show (B : ℝ) ^ 128 ≤ X by exact_mod_cast hXlo)
      (by norm_num : (0 : ℝ) ≤ 31 / 32)
    have h2 : ((B : ℝ) ^ (128 : ℕ)) ^ ((31 : ℝ) / 32) = (B : ℝ) ^ 124 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    linarith
  have hD2_le : D2max ≤ 2 * X := by
    have h1 : 2 ^ 64 ≤ B ^ 64 := Nat.pow_le_pow_left hB2 64
    have h2 : D2max ≤ 2 * B ^ 128 := by
      dsimp [D2max]; calc 2 ^ 65 * B ^ 64 = 2 * (2 ^ 64 * B ^ 64) := by ring
        _ ≤ 2 * (B ^ 64 * B ^ 64) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ h1)
        _ = 2 * B ^ 128 := by ring
    omega
  have hD2_1 : 1 ≤ D2max := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hD2_le_P : (D2max : ℝ) ≤ P * (B : ℝ) ^ 64 := by
    have h1 : (D2max : ℝ) = (2 : ℝ) ^ 65 * (B : ℝ) ^ 64 := by dsimp [D2max]; push_cast; ring
    rw [h1]; exact mul_le_mul_of_nonneg_right hP65 (by positivity)
  have htau_sum : ∑ d₂ ∈ Finset.Icc 1 D2max, (tau d₂ : ℝ) ≤ 2 * P * (B : ℝ) ^ 64 * (1 + Real.log X) := by
    refine (hsum_tau D2max hD2_1).trans ?_
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlogD : 1 + Real.log (D2max : ℝ) ≤ 2 * (1 + Real.log X) := by
      have := Real.log_le_log (Nat.cast_pos.mpr hD2_1) (show (D2max : ℝ) ≤ 2 * X by exact_mod_cast hD2_le)
      rw [Real.log_mul (by norm_num) (by positivity)] at this; linarith
    calc (D2max : ℝ) * (1 + Real.log D2max) ≤ (P * (B : ℝ) ^ 64) * (2 * (1 + Real.log X)) :=
          mul_le_mul hD2_le_P hlogD (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ D2max by exact_mod_cast hD2_1)]) (by positivity)
      _ = 2 * P * (B : ℝ) ^ 64 * (1 + Real.log X) := by ring
  unfold regionIISum; push_cast; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 64), Finset.sum_comm]
  have hsum_d2 : |∑ d₂ ∈ Finset.Icc 1 (A * Y + 1), ∑ d₁ ∈ Finset.Icc 1 Y,
      if d₁ * d₁ < Y ∧ (d₂ * d₂ : ℤ) < (A * Y : ℤ) + σ ∧ B ^ 126 < d₁ * d₂ then
        (chi4 d₁ : ℝ) * (chi4 d₂ : ℝ) * (countE1 A σ Q b Y d₁ d₂ : ℝ) else 0| ≤
      ∑ d₂ ∈ Finset.Icc 1 D2max,
        (4 * P ^ 3 * (B : ℝ) ^ 58 +
         (64 * P ^ 2 * C₁ * (Q : ℝ) ^ 3 + 16 * P ^ 2 * C₂) * (tau d₂ : ℝ) * (B : ℝ) ^ 60 * (1 + Real.log X) ^ 3) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun d₂ hd₂ =>
      regionII_inner_d2_bound C₁ C₂ P hC₁ hC₂ hP32 hP65 hP128 hrect_signed hrect_unsigned hQ1 hQ4 hσ hA2 hv hm hAB hXlo hXhi hAY hQbig
        (Finset.mem_Icc.mp hd₂).1).trans ?_)
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun d₂ hd₂ => ?_) (fun _ _ _ => by positivity)
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd₂ ⊢; exact ⟨hd₂.1.1, hd₂.2⟩
  have hQ1R : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
  have hQ3 : (1 : ℝ) ≤ (Q : ℝ) ^ 3 := one_le_pow₀ hQ1R
  have hlog14 : (1 : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ 4 := one_le_pow₀ (by linarith)
  have hB122 : (B : ℝ) ^ 122 ≤ (B : ℝ) ^ 124 := pow_le_pow_right₀ hB1 (by norm_num)
  have hbound : ∑ d₂ ∈ Finset.Icc 1 D2max,
      (4 * P ^ 3 * (B : ℝ) ^ 58 +
       (64 * P ^ 2 * C₁ * (Q : ℝ) ^ 3 + 16 * P ^ 2 * C₂) * (tau d₂ : ℝ) * (B : ℝ) ^ 60 * (1 + Real.log X) ^ 3) ≤
      4 * P ^ 4 * (1 + C₁ + C₂) * (Q : ℝ) ^ 3 * (B : ℝ) ^ 124 * (1 + Real.log X) ^ 4 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have h1 : (D2max : ℝ) * (4 * P ^ 3 * (B : ℝ) ^ 58) ≤
        4 * P ^ 4 * (Q : ℝ) ^ 3 * (B : ℝ) ^ 124 * (1 + Real.log X) ^ 4 := by
      calc (D2max : ℝ) * (4 * P ^ 3 * (B : ℝ) ^ 58)
          ≤ (P * (B : ℝ) ^ 64) * (4 * P ^ 3 * (B : ℝ) ^ 58) := mul_le_mul_of_nonneg_right hD2_le_P (by positivity)
        _ = 4 * P ^ 4 * 1 * (B : ℝ) ^ 122 * 1 := by ring
        _ ≤ 4 * P ^ 4 * (Q : ℝ) ^ 3 * (B : ℝ) ^ 124 * (1 + Real.log X) ^ 4 := by gcongr
    have h2 : ∑ d₂ ∈ Finset.Icc 1 D2max,
        (64 * P ^ 2 * C₁ * (Q : ℝ) ^ 3 + 16 * P ^ 2 * C₂) * (tau d₂ : ℝ) * (B : ℝ) ^ 60 * (1 + Real.log X) ^ 3 ≤
        4 * P ^ 4 * (C₁ + C₂) * (Q : ℝ) ^ 3 * (B : ℝ) ^ 124 * (1 + Real.log X) ^ 4 := by
      have hfac : ∑ d₂ ∈ Finset.Icc 1 D2max,
          (64 * P ^ 2 * C₁ * (Q : ℝ) ^ 3 + 16 * P ^ 2 * C₂) * (tau d₂ : ℝ) * (B : ℝ) ^ 60 * (1 + Real.log X) ^ 3 =
          ((64 * P ^ 2 * C₁ * (Q : ℝ) ^ 3 + 16 * P ^ 2 * C₂) * (B : ℝ) ^ 60 * (1 + Real.log X) ^ 3) *
            ∑ d₂ ∈ Finset.Icc 1 D2max, (tau d₂ : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hfac]
      have hc2 : 64 * P ^ 2 * C₁ * (Q : ℝ) ^ 3 + 16 * P ^ 2 * C₂ ≤
          64 * P ^ 2 * (C₁ + C₂) * (Q : ℝ) ^ 3 := by
        have hC2 : 16 * P ^ 2 * C₂ ≤ 64 * P ^ 2 * C₂ * (Q : ℝ) ^ 3 := by
          have : 0 ≤ P ^ 2 * C₂ := by positivity
          nlinarith
        linarith
      have h128 : 128 * P ^ 3 ≤ 4 * P ^ 4 := by
        have : 0 ≤ P ^ 3 := by positivity
        nlinarith
      calc _ ≤ ((64 * P ^ 2 * C₁ * (Q : ℝ) ^ 3 + 16 * P ^ 2 * C₂) * (B : ℝ) ^ 60 * (1 + Real.log X) ^ 3) *
              (2 * P * (B : ℝ) ^ 64 * (1 + Real.log X)) :=
            mul_le_mul_of_nonneg_left htau_sum (by positivity)
        _ ≤ ((64 * P ^ 2 * (C₁ + C₂) * (Q : ℝ) ^ 3) * (B : ℝ) ^ 60 * (1 + Real.log X) ^ 3) *
              (2 * P * (B : ℝ) ^ 64 * (1 + Real.log X)) := by gcongr
        _ = (128 * P ^ 3) * (C₁ + C₂) * (Q : ℝ) ^ 3 * (B : ℝ) ^ 124 * (1 + Real.log X) ^ 4 := by ring
        _ ≤ (4 * P ^ 4) * (C₁ + C₂) * (Q : ℝ) ^ 3 * (B : ℝ) ^ 124 * (1 + Real.log X) ^ 4 := by gcongr
    have hsplit : 4 * P ^ 4 * (1 + C₁ + C₂) * (Q : ℝ) ^ 3 * (B : ℝ) ^ 124 * (1 + Real.log X) ^ 4 =
        4 * P ^ 4 * (Q : ℝ) ^ 3 * (B : ℝ) ^ 124 * (1 + Real.log X) ^ 4 +
        4 * P ^ 4 * (C₁ + C₂) * (Q : ℝ) ^ 3 * (B : ℝ) ^ 124 * (1 + Real.log X) ^ 4 := by ring
    linarith only [h1, h2, hsplit]
  have hstep : 64 * (4 * P ^ 4 * (1 + C₁ + C₂) * (Q : ℝ) ^ 3 * (B : ℝ) ^ 124 * (1 + Real.log X) ^ 4) ≤
      (4096 + 256 * P ^ 4 * (1 + C₁ + C₂)) * (Q : ℝ) ^ 3 * (X : ℝ) ^ ((31 : ℝ) / 32) * (1 + Real.log X) ^ 4 := by
    have hmono : 256 * P ^ 4 * (1 + C₁ + C₂) * (Q : ℝ) ^ 3 * (B : ℝ) ^ 124 * (1 + Real.log X) ^ 4 ≤
        256 * P ^ 4 * (1 + C₁ + C₂) * (Q : ℝ) ^ 3 * (X : ℝ) ^ ((31 : ℝ) / 32) * (1 + Real.log X) ^ 4 := by gcongr
    have hnn : 0 ≤ 4096 * (Q : ℝ) ^ 3 * (X : ℝ) ^ ((31 : ℝ) / 32) * (1 + Real.log X) ^ 4 := by positivity
    linarith only [hmono, hnn]
  linarith only [mul_le_mul_of_nonneg_left (hsum_d2.trans hbound) (by norm_num : (0 : ℝ) ≤ 64), hstep]

/-- Master Theorem 1: Region II Staircase Bound. -/
theorem regionII_bound
    (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hrect_signed : RectSignedHyp C₁) (hrect_unsigned : RectUnsignedHyp C₂)
    (hsum_tau : ∀ N : ℕ, 1 ≤ N → (∑ n ∈ Finset.Icc 1 N, (tau n : ℝ)) ≤ (N : ℝ) * (1 + Real.log N)) :
    ∃ C_II : ℝ, 0 ≤ C_II ∧
      ∀ (Q b A : ℕ) (σ : ℤ) (m X Y : ℕ),
        1 ≤ Q → 4 ∣ Q → (σ = 1 ∨ σ = -1) → 2 ≤ A → (∃ v, A = 2 ^ v) →
        1 ≤ m → A ≤ 2 ^ m → (2 ^ m) ^ 128 ≤ X → X < (2 * 2 ^ m) ^ 128 →
        |((A * Y : ℕ) : ℝ) - (X : ℝ)| ≤ 2 * (A : ℝ) →
        |(regionIISum A σ Q b Y ((2 ^ m) ^ 126) : ℝ)|
          ≤ C_II * (Q : ℝ) ^ 3 * (X : ℝ) ^ ((31 : ℝ) / 32) * (1 + Real.log (X : ℝ)) ^ 4 := by
  set P : ℝ := (2 : ℝ) ^ 65
  have hP32 : (32 : ℝ) ≤ P := by
    rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hP128 : (2 : ℝ) ^ 128 ≤ P ^ 2 := by
    dsimp [P]; rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  refine ⟨4096 + 256 * P ^ 4 * (1 + C₁ + C₂),
    add_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith) 4)) (by linarith)),
    fun _ _ _ _ _ _ _ hQ1 hQ4 hσ hA2 hv hm hAB hXlo hXhi hAY =>
      regionII_bound_aux C₁ C₂ P hC₁ hC₂ hP32 le_rfl hP128 hrect_signed hrect_unsigned hsum_tau
        hQ1 hQ4 hσ hA2 hv hm hAB hXlo hXhi hAY⟩

/-! ## Section 4: Hyperbola Decomposition and Fixed-Pair Asymptotic -/

private lemma regionISum_add_regionIISum_eq (A Q b Y Z : ℕ) (σ : ℤ)
    (hA : 2 ≤ A) (hσ : σ = 1 ∨ σ = -1) :
    regionISum A σ Q b Y Z + regionIISum A σ Q b Y Z =
      64 * ∑ n ∈ (Finset.Icc 1 Y).filter (fun n => n % Q = b % Q),
        (∑ d₁ ∈ n.divisors.filter (fun d₁ => d₁ * d₁ < n), chi4 d₁) *
        (∑ d₂ ∈ (((A * n : ℤ) + σ).toNat).divisors.filter
          (fun d₂ => d₂ * d₂ < ((A * n : ℤ) + σ).toNat), chi4 d₂) := by
  unfold regionISum regionIISum; rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
  have hlhs : ∑ d₁ ∈ Finset.Icc 1 Y,
      ((∑ d₂ ∈ Finset.Icc 1 (A * Y + 1),
          if d₁ * d₁ < Y ∧ (d₂ * d₂ : ℤ) < (A * Y : ℤ) + σ ∧ d₁ * d₂ ≤ Z then
            chi4 d₁ * chi4 d₂ * (countE1 A σ Q b Y d₁ d₂ : ℤ) else 0) +
       (∑ d₂ ∈ Finset.Icc 1 (A * Y + 1),
          if d₁ * d₁ < Y ∧ (d₂ * d₂ : ℤ) < (A * Y : ℤ) + σ ∧ Z < d₁ * d₂ then
            chi4 d₁ * chi4 d₂ * (countE1 A σ Q b Y d₁ d₂ : ℤ) else 0)) =
      ∑ d₁ ∈ Finset.Icc 1 Y, ∑ d₂ ∈ Finset.Icc 1 (A * Y + 1),
        chi4 d₁ * chi4 d₂ * (countE1 A σ Q b Y d₁ d₂ : ℤ) := by
    refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun d₂ _ => ?_
    by_cases hcond : d₁ * d₁ < Y ∧ (d₂ * d₂ : ℤ) < (A * Y : ℤ) + σ
    · by_cases hZ : d₁ * d₂ ≤ Z
      · rw [if_pos ⟨hcond.1, hcond.2, hZ⟩, if_neg (by omega), add_zero]
      · rw [if_neg (by omega), if_pos ⟨hcond.1, hcond.2, by omega⟩, zero_add]
    · have hc0 : countE1 A σ Q b Y d₁ d₂ = 0 := by
        unfold countE1; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e₁ _ hc; apply hcond
        have hd1 : 1 ≤ d₁ := (Finset.mem_Icc.mp hd₁).1
        refine ⟨lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hc.1 hd1) hc.2.1, ?_⟩
        have : (A * (d₁ * e₁) : ℤ) ≤ (A * Y : ℤ) := by exact_mod_cast Nat.mul_le_mul_left A hc.2.1
        linarith [hc.2.2.1]
      rw [if_neg (fun h => hcond ⟨h.1, h.2.1⟩), if_neg (fun h => hcond ⟨h.1, h.2.1⟩), hc0]; simp
  rw [hlhs]
  set S := (Finset.Icc 1 Y).filter (fun n => n % Q = b % Q)
  have hrhs : ∑ n ∈ S,
      (∑ d₁ ∈ n.divisors.filter (fun d₁ => d₁ * d₁ < n), chi4 d₁) *
      (∑ d₂ ∈ (((A * n : ℤ) + σ).toNat).divisors.filter
        (fun d₂ => d₂ * d₂ < ((A * n : ℤ) + σ).toNat), chi4 d₂) =
      ∑ d₁ ∈ Finset.Icc 1 Y, ∑ d₂ ∈ Finset.Icc 1 (A * Y + 1),
        chi4 d₁ * chi4 d₂ *
          ((S.filter (fun n => d₁ ∣ n ∧ d₁ * d₁ < n ∧
            d₂ ∣ ((A * n : ℤ) + σ).toNat ∧ d₂ * d₂ < ((A * n : ℤ) + σ).toNat)).card : ℤ) := by
    have hexp : ∀ n ∈ S,
        (∑ d₁ ∈ n.divisors.filter (fun d₁ => d₁ * d₁ < n), chi4 d₁) *
        (∑ d₂ ∈ (((A * n : ℤ) + σ).toNat).divisors.filter
          (fun d₂ => d₂ * d₂ < ((A * n : ℤ) + σ).toNat), chi4 d₂) =
        ∑ d₁ ∈ Finset.Icc 1 Y, ∑ d₂ ∈ Finset.Icc 1 (A * Y + 1),
          if d₁ ∣ n ∧ d₁ * d₁ < n ∧ d₂ ∣ ((A * n : ℤ) + σ).toNat ∧
             d₂ * d₂ < ((A * n : ℤ) + σ).toNat then chi4 d₁ * chi4 d₂ else 0 := by
      intro n hn; have hnI : 1 ≤ n ∧ n ≤ Y := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      have hAn2 : 2 ≤ A * n := by nlinarith
      have hN1 : 1 ≤ ((A * n : ℤ) + σ).toNat := by rcases hσ with rfl | rfl <;> omega
      have hNL : ((A * n : ℤ) + σ).toNat ≤ A * Y + 1 := by
        have := Nat.mul_le_mul_left A hnI.2; rcases hσ with rfl | rfl <;> omega
      have hs1 : ∑ d₁ ∈ n.divisors.filter (fun d₁ => d₁ * d₁ < n), chi4 d₁ =
          ∑ d₁ ∈ Finset.Icc 1 Y, if d₁ ∣ n ∧ d₁ * d₁ < n then chi4 d₁ else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext d₁
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
        exact ⟨fun ⟨⟨hd, _⟩, hlt⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd hnI.1, le_trans (Nat.le_of_dvd hnI.1 hd) hnI.2⟩, hd, hlt⟩,
               fun ⟨_, hd, hlt⟩ => ⟨⟨hd, by omega⟩, hlt⟩⟩
      have hs2 : ∑ d₂ ∈ (((A * n : ℤ) + σ).toNat).divisors.filter
            (fun d₂ => d₂ * d₂ < ((A * n : ℤ) + σ).toNat), chi4 d₂ =
          ∑ d₂ ∈ Finset.Icc 1 (A * Y + 1),
            if d₂ ∣ ((A * n : ℤ) + σ).toNat ∧ d₂ * d₂ < ((A * n : ℤ) + σ).toNat then chi4 d₂ else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext d₂
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
        exact ⟨fun ⟨⟨hd, _⟩, hlt⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd hN1, le_trans (Nat.le_of_dvd hN1 hd) hNL⟩, hd, hlt⟩,
               fun ⟨_, hd, hlt⟩ => ⟨⟨hd, by omega⟩, hlt⟩⟩
      rw [hs1, hs2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d₂ _ => ?_
      split_ifs <;> simp_all
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hrhs]
  refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ _ => ?_
  congr 1; exact_mod_cast (show countE1 A σ Q b Y d₁ d₂ =
      (S.filter (fun n => d₁ ∣ n ∧ d₁ * d₁ < n ∧
        d₂ ∣ ((A * n : ℤ) + σ).toNat ∧ d₂ * d₂ < ((A * n : ℤ) + σ).toNat)).card by
    have hd1 : 1 ≤ d₁ := (Finset.mem_Icc.mp hd₁).1
    unfold countE1
    refine Finset.card_bij (fun e₁ _ => d₁ * e₁) ?_ (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd1 h) ?_
    · intro e₁ he₁; simp only [Finset.mem_filter, Finset.mem_Icc, S] at he₁ ⊢
      have hpos : (0 : ℤ) ≤ (A * (d₁ * e₁) : ℤ) + σ := by
        have : 1 ≤ d₁ * e₁ := Nat.mul_pos hd1 he₁.1.1; rcases hσ with rfl | rfl <;> nlinarith
      refine ⟨⟨⟨Nat.mul_pos hd1 he₁.1.1, he₁.2.2.1⟩, he₁.2.2.2.2.1⟩,
        dvd_mul_right d₁ e₁, Nat.mul_lt_mul_of_pos_left he₁.2.1 hd1, ?_, ?_⟩
      · rw [← Int.natCast_dvd_natCast, Nat.cast_mul, Int.toNat_of_nonneg hpos]; exact he₁.2.2.2.2.2
      · have hcast : (((A * (d₁ * e₁ : ℕ) : ℤ) + σ).toNat : ℤ) = (A * (d₁ * e₁) : ℤ) + σ := by
          rw [Nat.cast_mul, Int.toNat_of_nonneg hpos]
        exact_mod_cast (by rw [hcast]; exact he₁.2.2.2.1 :
          ((d₂ * d₂ : ℕ) : ℤ) < (((A * (d₁ * e₁ : ℕ) : ℤ) + σ).toNat : ℤ))
    · intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc, S] at hn
      rcases hn with ⟨⟨⟨hn1, hnY⟩, hmod⟩, hdvd1, hlt1, hdvd2, hlt2⟩
      refine ⟨n / d₁, ?_, Nat.mul_div_cancel' hdvd1⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hmul : d₁ * (n / d₁) = n := Nat.mul_div_cancel' hdvd1
      have hmulZ : (d₁ : ℤ) * ((n / d₁ : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast hmul
      have hlt_e : d₁ < n / d₁ := by nlinarith
      have hpos : (0 : ℤ) ≤ (A * n : ℤ) + σ := by rcases hσ with rfl | rfl <;> nlinarith
      refine ⟨⟨by omega, le_trans (Nat.div_le_self n d₁) hnY⟩, hlt_e, by omega, ?_, by rwa [hmul], ?_⟩
      · rw [hmulZ, ← Int.toNat_of_nonneg hpos]; exact_mod_cast hlt2
      · rw [hmulZ, ← Int.toNat_of_nonneg hpos]; exact Int.natCast_dvd_natCast.mpr hdvd2)

open Classical in
/-- Master Theorem 2: Hyperbola Decomposition and Fixed-Pair Asymptotic. -/
theorem fixed_pair_asymptotic
    (mainCoeff : ℕ → ℤ → ℕ → ℕ → ℝ)
    (C₁ C₂ C_τ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC_τ : 0 ≤ C_τ)
    (hrect_signed : RectSignedHyp C₁) (hrect_unsigned : RectUnsignedHyp C₂)
    (hsum_tau : ∀ N : ℕ, 1 ≤ N → (∑ n ∈ Finset.Icc 1 N, (tau n : ℝ)) ≤ (N : ℝ) * (1 + Real.log N))
    (hr2_hyp : ∀ N : ℕ, N % 4 = 1 →
      (r2 N : ℤ) = 8 * (∑ d ∈ N.divisors.filter (fun d => d * d < N), chi4 d) +
        if ∃ s, s * s = N then 4 * chi4 (Nat.sqrt N) else 0)
    (hr2_le : ∀ n : ℕ, 1 ≤ n → r2 n ≤ 4 * tau n)
    (htau_rpow : ∀ n : ℕ, 1 ≤ n → (tau n : ℝ) ≤ C_τ * (n : ℝ) ^ ((1 : ℝ) / 4))
    (hregionI : RegionIHyp mainCoeff) :
    ∃ C_pair : ℝ, 0 ≤ C_pair ∧
      ∀ (Q b A : ℕ) (σ : ℤ) (m X Y : ℕ),
        1 ≤ Q → 4 ∣ Q → b % 4 = 1 → (σ = 1 ∨ σ = -1) → 2 ≤ A → (∃ v, A = 2 ^ v) →
        ((A : ℤ) + σ) % 4 = 1 →
        1 ≤ m → A ≤ 2 ^ m → (2 ^ m) ^ 128 ≤ X → X < (2 * 2 ^ m) ^ 128 →
        |((A * Y : ℕ) : ℝ) - (X : ℝ)| ≤ 2 * (A : ℝ) →
        |(∑ n ∈ (Finset.Icc 1 Y).filter (fun n => n % Q = b % Q),
            (r2 n * r2 (((A * n : ℤ) + σ).toNat) : ℝ)) - mainCoeff A σ Q b * (X : ℝ)|
          ≤ C_pair * (Q : ℝ) ^ 4 * (X : ℝ) ^ ((63 : ℝ) / 64) * (1 + Real.log (X : ℝ)) ^ 4 := by
  rcases hregionI with ⟨C_R, hCR, hregI⟩
  rcases regionII_bound C₁ C₂ hC₁ hC₂ hrect_signed hrect_unsigned hsum_tau with ⟨C_II, hCII, hregII⟩
  refine ⟨C_R + C_II + 96 * C_τ, by positivity, ?_⟩
  intro Q b A σ m X Y hQ1 hQ4 hb4 hσ hA2 hv hAσ hm hAB hXlo hXhi hAY
  have ⟨hY1, hYX, hAY1, h2_128⟩ := scale_basic_bounds hA2 hm hAB hXlo hAY
  set Z := (2 ^ m) ^ 126
  set S := (Finset.Icc 1 Y).filter (fun n => n % Q = b % Q)
  set N2 : ℕ → ℕ := fun n => ((A * n : ℤ) + σ).toNat
  set R1 : ℕ → ℝ := fun n => if ∃ s, s * s = n then 4 * (chi4 (Nat.sqrt n) : ℝ) else 0
  set R2 : ℕ → ℝ := fun n => if ∃ s, s * s = N2 n then 4 * (chi4 (Nat.sqrt (N2 n)) : ℝ) else 0
  have hdiff_eq : (∑ n ∈ S, (r2 n * r2 (N2 n) : ℝ)) -
      ((regionISum A σ Q b Y Z : ℝ) + (regionIISum A σ Q b Y Z : ℝ)) =
      ∑ n ∈ S, (R1 n * (r2 (N2 n) : ℝ) + ((r2 n : ℝ) - R1 n) * R2 n) := by
    have hZeq : ((regionISum A σ Q b Y Z : ℝ) + (regionIISum A σ Q b Y Z : ℝ)) =
        ∑ n ∈ S, (64 : ℝ) *
          (∑ d₁ ∈ n.divisors.filter (fun d₁ => d₁ * d₁ < n), (chi4 d₁ : ℝ)) *
          (∑ d₂ ∈ (N2 n).divisors.filter (fun d₂ => d₂ * d₂ < N2 n), (chi4 d₂ : ℝ)) := by
      have h := regionISum_add_regionIISum_eq A Q b Y Z σ hA2 hσ
      have hR := congrArg (Int.cast (R := ℝ)) h
      push_cast at hR; rw [hR, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hZeq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    have hnQ := (Finset.mem_filter.mp hn).2
    have hn4 : n % 4 = 1 := by
      rcases hQ4 with ⟨k, rfl⟩
      have := congrArg (· % 4) hnQ; simpa [Nat.mod_mul_right_mod, hb4] using this
    have hN2_4 : N2 n % 4 = 1 := by
      have hpos : (0 : ℤ) ≤ (A * n : ℤ) + σ := by rcases hσ with rfl | rfl <;> nlinarith
      have hcast : (N2 n : ℤ) = (A * n : ℤ) + σ := Int.toNat_of_nonneg hpos
      have : (N2 n : ℤ) % 4 = 1 := by
        rw [hcast]
        have hn_eq : (n : ℤ) = 4 * (n / 4 : ℕ) + 1 := by omega
        have heq : (A * n : ℤ) + σ = 4 * ((A : ℤ) * (n / 4 : ℕ)) + ((A : ℤ) + σ) := by rw [hn_eq]; ring
        rw [heq, Int.mul_add_emod_self_left, hAσ]
      exact_mod_cast this
    have hh1 : (r2 n : ℝ) = 8 * (∑ d₁ ∈ n.divisors.filter (fun d₁ => d₁ * d₁ < n), (chi4 d₁ : ℝ)) + R1 n := by
      have hR := congrArg (Int.cast (R := ℝ)) (hr2_hyp n hn4)
      push_cast at hR; dsimp [R1]; split_ifs at hR ⊢ <;> linarith
    have hh2 : (r2 (N2 n) : ℝ) = 8 * (∑ d₂ ∈ (N2 n).divisors.filter (fun d₂ => d₂ * d₂ < N2 n), (chi4 d₂ : ℝ)) + R2 n := by
      have hR := congrArg (Int.cast (R := ℝ)) (hr2_hyp (N2 n) hN2_4)
      push_cast at hR; dsimp [R2]; split_ifs at hR ⊢ <;> linarith
    rw [hh1, hh2]; ring
  have hXpos : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have h2_14 : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
    calc (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have h2_12 : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 := by
    calc (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hX34 : (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 4) = (X : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_add hXpos]; norm_num
  have hsq_bd : |∑ n ∈ S, (R1 n * (r2 (N2 n) : ℝ) + ((r2 n : ℝ) - R1 n) * R2 n)| ≤
      96 * C_τ * (X : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [Finset.sum_add_distrib]
    refine (abs_add_le _ _).trans ?_
    have ht1 : |∑ n ∈ S, R1 n * (r2 (N2 n) : ℝ)| ≤ 32 * C_τ * (X : ℝ) ^ ((3 : ℝ) / 4) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hpt : ∀ n ∈ S, |R1 n * (r2 (N2 n) : ℝ)| ≤
          if ∃ s, s * s = n then 32 * C_τ * (X : ℝ) ^ ((1 : ℝ) / 4) else 0 := by
        intro n hn; have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
        dsimp [R1]; split_ifs with hs
        · have hAn2 : 2 ≤ A * n := by nlinarith
          have hN1 : 1 ≤ N2 n := by dsimp [N2]; rcases hσ with rfl | rfl <;> omega
          have hNL : N2 n ≤ 2 * X := le_trans (by
            have := Nat.mul_le_mul_left A hnI.2; dsimp [N2]; rcases hσ with rfl | rfl <;> omega) hAY1
          have hr2 : (r2 (N2 n) : ℝ) ≤ 8 * C_τ * (X : ℝ) ^ ((1 : ℝ) / 4) := by
            calc (r2 (N2 n) : ℝ) ≤ 4 * (tau (N2 n) : ℝ) := by exact_mod_cast hr2_le _ hN1
              _ ≤ 4 * (C_τ * (N2 n : ℝ) ^ ((1 : ℝ) / 4)) := by gcongr; exact htau_rpow _ hN1
              _ ≤ 4 * (C_τ * (2 * (X : ℝ)) ^ ((1 : ℝ) / 4)) := by gcongr; exact_mod_cast hNL
              _ = 4 * C_τ * (2 : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 4) := by
                  rw [Real.mul_rpow (by norm_num) hXpos.le]; ring
              _ ≤ 8 * C_τ * (X : ℝ) ^ ((1 : ℝ) / 4) := by
                  have : 0 ≤ C_τ * (X : ℝ) ^ ((1 : ℝ) / 4) := by positivity
                  nlinarith
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
            abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (r2 (N2 n)))]
          have h1 : 4 * |(chi4 (Nat.sqrt n) : ℝ)| ≤ 4 := by linarith [abs_chi4_le_one (Nat.sqrt n)]
          nlinarith [Nat.cast_nonneg (α := ℝ) (r2 (N2 n))]
        · simp
      refine (Finset.sum_le_sum hpt).trans ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : (S.filter (fun n => ∃ s, s * s = n)).card ≤ Nat.sqrt Y := by
        calc _ ≤ (Finset.Icc 1 (Nat.sqrt Y)).card := Finset.card_le_card_of_injOn Nat.sqrt
              (fun n hn => by
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, S] at hn ⊢
                exact ⟨Nat.sqrt_pos.mpr hn.1.1.1, Nat.sqrt_le_sqrt hn.1.1.2⟩)
              (fun n₁ hn₁ n₂ hn₂ heq => by
                rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hn₁)).2 with ⟨s₁, hs₁⟩
                rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hn₂)).2 with ⟨s₂, hs₂⟩
                have h1 : Nat.sqrt n₁ * Nat.sqrt n₁ = n₁ := by rw [← hs₁, Nat.sqrt_eq]
                have h2 : Nat.sqrt n₂ * Nat.sqrt n₂ = n₂ := by rw [← hs₂, Nat.sqrt_eq]
                rw [← h1, ← h2, heq])
          _ = Nat.sqrt Y := by simp [Nat.card_Icc]
      have hsqrtX : ((S.filter (fun n => ∃ s, s * s = n)).card : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
        have hsq : ((Nat.sqrt Y : ℕ) : ℝ) ^ 2 ≤ X := by rw [sq]; exact_mod_cast le_trans (Nat.sqrt_le Y) hYX
        calc _ ≤ ((Nat.sqrt Y : ℕ) : ℝ) := by exact_mod_cast hcard
          _ = (((Nat.sqrt Y : ℕ) : ℝ) ^ 2) ^ ((1 : ℝ) / 2) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
          _ ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (sq_nonneg _) hsq (by norm_num)
      calc _ ≤ (X : ℝ) ^ ((1 : ℝ) / 2) * (32 * C_τ * (X : ℝ) ^ ((1 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_right hsqrtX (by positivity)
        _ = 32 * C_τ * ((X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 4)) := by ring
        _ = _ := by rw [hX34]
    have ht2 : |∑ n ∈ S, ((r2 n : ℝ) - R1 n) * R2 n| ≤ 64 * C_τ * (X : ℝ) ^ ((3 : ℝ) / 4) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hpt : ∀ n ∈ S, |((r2 n : ℝ) - R1 n) * R2 n| ≤
          if ∃ s, s * s = N2 n then 32 * C_τ * (X : ℝ) ^ ((1 : ℝ) / 4) else 0 := by
        intro n hn; have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
        dsimp [R2]; split_ifs with hs
        · have htau1 : 1 ≤ tau n := Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩⟩
          have hr1 : |R1 n| ≤ 4 := by
            dsimp [R1]; split_ifs
            · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]; linarith [abs_chi4_le_one (Nat.sqrt n)]
            · norm_num
          have hsub : |(r2 n : ℝ) - R1 n| ≤ 8 * C_τ * (X : ℝ) ^ ((1 : ℝ) / 4) := by
            calc |(r2 n : ℝ) - R1 n| ≤ |(r2 n : ℝ)| + |R1 n| := abs_sub _ _
              _ ≤ 4 * (tau n : ℝ) + 4 := by
                  rw [abs_of_nonneg (Nat.cast_nonneg _)]
                  linarith [show (r2 n : ℝ) ≤ 4 * tau n by exact_mod_cast hr2_le n hnI.1]
              _ ≤ 8 * (tau n : ℝ) := by
                  have : (1 : ℝ) ≤ tau n := by exact_mod_cast htau1
                  linarith
              _ ≤ 8 * (C_τ * (n : ℝ) ^ ((1 : ℝ) / 4)) := by gcongr; exact htau_rpow n hnI.1
              _ ≤ 8 * (C_τ * (X : ℝ) ^ ((1 : ℝ) / 4)) := by gcongr; exact_mod_cast le_trans hnI.2 hYX
              _ = _ := by ring
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
          have hc : 4 * |(chi4 (Nat.sqrt (N2 n)) : ℝ)| ≤ 4 := by linarith [abs_chi4_le_one (Nat.sqrt (N2 n))]
          nlinarith [abs_nonneg ((r2 n : ℝ) - R1 n)]
        · simp
      refine (Finset.sum_le_sum hpt).trans ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : (S.filter (fun n => ∃ s, s * s = N2 n)).card ≤ Nat.sqrt (2 * X) := by
        calc _ ≤ (Finset.Icc 1 (Nat.sqrt (2 * X))).card := Finset.card_le_card_of_injOn (fun n => Nat.sqrt (N2 n))
              (fun n hn => by
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, S] at hn ⊢
                have hAn2 : 2 ≤ A * n := Nat.mul_le_mul hA2 hn.1.1.1
                have hN1 : 1 ≤ N2 n := by dsimp [N2]; rcases hσ with rfl | rfl <;> omega
                have hNL : N2 n ≤ 2 * X := le_trans (by
                  have := Nat.mul_le_mul_left A hn.1.1.2; dsimp [N2]; rcases hσ with rfl | rfl <;> omega) hAY1
                exact ⟨Nat.sqrt_pos.mpr hN1, Nat.sqrt_le_sqrt hNL⟩)
              (fun n₁ hn₁ n₂ hn₂ heq => by
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, S] at hn₁ hn₂
                dsimp only at heq
                rcases hn₁.2 with ⟨s₁, hs₁⟩; rcases hn₂.2 with ⟨s₂, hs₂⟩
                have hNeq : N2 n₁ = N2 n₂ := by
                  have h1 : Nat.sqrt (N2 n₁) * Nat.sqrt (N2 n₁) = N2 n₁ := by rw [← hs₁, Nat.sqrt_eq]
                  have h2 : Nat.sqrt (N2 n₂) * Nat.sqrt (N2 n₂) = N2 n₂ := by rw [← hs₂, Nat.sqrt_eq]
                  rw [← h1, ← h2, heq]
                have hAn1 : 2 ≤ A * n₁ := Nat.mul_le_mul hA2 hn₁.1.1.1
                have hAn2 : 2 ≤ A * n₂ := Nat.mul_le_mul hA2 hn₂.1.1.1
                have h1 : (0 : ℤ) ≤ (A * n₁ : ℤ) + σ := by rcases hσ with rfl | rfl <;> omega
                have h2 : (0 : ℤ) ≤ (A * n₂ : ℤ) + σ := by rcases hσ with rfl | rfl <;> omega
                have hZ : (A : ℤ) * n₁ = (A : ℤ) * n₂ := by
                  have hcast : (A * n₁ : ℤ) + σ = (A * n₂ : ℤ) + σ := by
                    rw [← Int.toNat_of_nonneg h1, ← Int.toNat_of_nonneg h2]; exact_mod_cast hNeq
                  linarith
                exact Nat.eq_of_mul_eq_mul_left (Nat.lt_of_lt_of_le (by norm_num) hA2) (by exact_mod_cast hZ))
          _ = Nat.sqrt (2 * X) := by simp [Nat.card_Icc]
      have hsqrt2X : ((S.filter (fun n => ∃ s, s * s = N2 n)).card : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 2) := by
        have hsq : ((Nat.sqrt (2 * X) : ℕ) : ℝ) ^ 2 ≤ 2 * X := by rw [sq]; exact_mod_cast Nat.sqrt_le (2 * X)
        calc _ ≤ ((Nat.sqrt (2 * X) : ℕ) : ℝ) := by exact_mod_cast hcard
          _ = (((Nat.sqrt (2 * X) : ℕ) : ℝ) ^ 2) ^ ((1 : ℝ) / 2) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
          _ ≤ (2 * (X : ℝ)) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (sq_nonneg _) hsq (by norm_num)
          _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 2) := Real.mul_rpow (by norm_num) hXpos.le
          _ ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_right h2_12 (by positivity)
      calc _ ≤ (2 * (X : ℝ) ^ ((1 : ℝ) / 2)) * (32 * C_τ * (X : ℝ) ^ ((1 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_right hsqrt2X (by positivity)
        _ = 64 * C_τ * ((X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 4)) := by ring
        _ = _ := by rw [hX34]
    linarith
  have h1 := hregI Q b A σ m X Y hQ1 hQ4 hb4 hσ hA2 hv hm hAB hXlo hXhi hAY
  have h2 := hregII Q b A σ m X Y hQ1 hQ4 hσ hA2 hv hm hAB hXlo hXhi hAY
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hQ1R : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
  have hlogX : 1 ≤ 1 + Real.log (X : ℝ) := by linarith [Real.log_nonneg hX1]
  have hX34_63 : (X : ℝ) ^ ((3 : ℝ) / 4) ≤ (X : ℝ) ^ ((63 : ℝ) / 64) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hX31_63 : (X : ℝ) ^ ((31 : ℝ) / 32) ≤ (X : ℝ) ^ ((63 : ℝ) / 64) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hlog24 : (1 + Real.log (X : ℝ)) ^ 2 ≤ (1 + Real.log (X : ℝ)) ^ 4 := by
    have : 1 ≤ (1 + Real.log (X : ℝ)) ^ 2 := one_le_pow₀ hlogX; nlinarith
  have hQ34 : (Q : ℝ) ^ 3 ≤ (Q : ℝ) ^ 4 := by
    calc (Q : ℝ) ^ 3 = (Q : ℝ) ^ 3 * 1 := by ring
      _ ≤ (Q : ℝ) ^ 3 * Q := mul_le_mul_of_nonneg_left hQ1R (by positivity)
      _ = (Q : ℝ) ^ 4 := by ring
  have hQ04 : (1 : ℝ) ≤ (Q : ℝ) ^ 4 := one_le_pow₀ hQ1R
  have hlog04 : (1 : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ 4 := one_le_pow₀ hlogX
  have hdecomp : (∑ n ∈ S, (r2 n * r2 (N2 n) : ℝ)) - mainCoeff A σ Q b * X =
      ((regionISum A σ Q b Y Z : ℝ) - mainCoeff A σ Q b * X) + (regionIISum A σ Q b Y Z : ℝ) +
      ((∑ n ∈ S, (r2 n * r2 (N2 n) : ℝ)) - ((regionISum A σ Q b Y Z : ℝ) + (regionIISum A σ Q b Y Z : ℝ))) := by ring
  rw [hdecomp, hdiff_eq]
  have htri1 := abs_add_le ((regionISum A σ Q b Y Z : ℝ) - mainCoeff A σ Q b * X + (regionIISum A σ Q b Y Z : ℝ))
    (∑ n ∈ S, (R1 n * (r2 (N2 n) : ℝ) + ((r2 n : ℝ) - R1 n) * R2 n))
  have htri2 := abs_add_le ((regionISum A σ Q b Y Z : ℝ) - mainCoeff A σ Q b * X) (regionIISum A σ Q b Y Z : ℝ)
  have hb1 : C_R * (Q : ℝ) ^ 4 * (X : ℝ) ^ ((63 : ℝ) / 64) * (1 + Real.log X) ^ 2 ≤
      C_R * (Q : ℝ) ^ 4 * (X : ℝ) ^ ((63 : ℝ) / 64) * (1 + Real.log X) ^ 4 := by gcongr
  have hb2 : C_II * (Q : ℝ) ^ 3 * (X : ℝ) ^ ((31 : ℝ) / 32) * (1 + Real.log X) ^ 4 ≤
      C_II * (Q : ℝ) ^ 4 * (X : ℝ) ^ ((63 : ℝ) / 64) * (1 + Real.log X) ^ 4 := by gcongr
  have hb3 : 96 * C_τ * (X : ℝ) ^ ((3 : ℝ) / 4) ≤
      96 * C_τ * (Q : ℝ) ^ 4 * (X : ℝ) ^ ((63 : ℝ) / 64) * (1 + Real.log X) ^ 4 := by
    calc 96 * C_τ * (X : ℝ) ^ ((3 : ℝ) / 4) = 96 * C_τ * 1 * (X : ℝ) ^ ((3 : ℝ) / 4) * 1 := by ring
      _ ≤ 96 * C_τ * (Q : ℝ) ^ 4 * (X : ℝ) ^ ((63 : ℝ) / 64) * (1 + Real.log X) ^ 4 := by gcongr
  linarith

/-! ## Section 5: 2-adic Split, Cauchy-Schwarz Tail, and Final `Tendsto` -/

private lemma odd_part_eq
    (hr2_two_pow : ∀ v m : ℕ, 1 ≤ m → r2 (2 ^ v * m) = r2 m)
    (hr2_mod4_3 : ∀ n : ℕ, n % 4 = 3 → r2 n = 0)
    (q a X : ℕ) (hq : 0 < q) :
    ∑ n ∈ ((Finset.Icc 1 X).filter (fun n => n % q = a)).filter (fun n => n % 2 = 1),
        r2 n * r2 (n + 1) =
      ∑ b ∈ (Finset.range (4 * q)).filter (fun b => b % 4 = 1 ∧ (2 * b - 1) % q = a),
        ∑ k ∈ (Finset.Icc 1 ((X + 1) / 2)).filter (fun k => k % (4 * q) = b % (4 * q)),
          r2 k * r2 (((2 * k : ℤ) + (-1)).toNat) := by
  set S_odd := ((Finset.Icc 1 X).filter (fun n => n % q = a)).filter (fun n => n % 2 = 1)
  set S_good := S_odd.filter (fun n => n % 4 = 1 ∧ ((n + 1) / 2) % 4 = 1)
  have hfilt : ∑ n ∈ S_odd, r2 n * r2 (n + 1) = ∑ n ∈ S_good, r2 n * r2 (n + 1) := by
    rw [eq_comm]; refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot => ?_
    simp only [Finset.mem_filter, Finset.mem_Icc, S_good, S_odd] at hn hnot
    by_cases h4 : n % 4 = 1
    · have hk3 : ((n + 1) / 2) % 4 = 3 := by omega
      have hn1 : n + 1 = 2 ^ 1 * ((n + 1) / 2) := by omega
      rw [hn1, hr2_two_pow 1 _ (by omega), hr2_mod4_3 _ hk3, mul_zero]
    · rw [hr2_mod4_3 n (by omega), zero_mul]
  rw [hfilt, Finset.sum_sigma']
  refine Finset.sum_bij (fun n _ => ⟨((n + 1) / 2) % (4 * q), (n + 1) / 2⟩) ?_ ?_ ?_ ?_
  · intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_sigma, Finset.mem_range, S_good, S_odd] at hn ⊢
    rcases hn with ⟨⟨⟨⟨hn1, hnX⟩, hnq⟩, _⟩, hn4, hk4⟩
    set k := (n + 1) / 2; set b := k % (4 * q)
    have hb4 : b % 4 = 1 := by
      have : b % 4 = k % 4 := by dsimp [b]; rw [Nat.mod_mul_right_mod]
      omega
    have hbq : (2 * b - 1) % q = a := by
      have hk_eq : k = (4 * q) * (k / (4 * q)) + b := (Nat.div_add_mod k (4 * q)).symm
      have h8q : 2 * ((4 * q) * (k / (4 * q))) = q * (8 * (k / (4 * q))) := by ring
      have h2k : 2 * k - 1 = q * (8 * (k / (4 * q))) + (2 * b - 1) := by omega
      have : n = 2 * k - 1 := by omega
      rw [← hnq, this, h2k, Nat.mul_add_mod]
    exact ⟨⟨Nat.mod_lt _ (by omega), hb4, hbq⟩, ⟨by omega, by omega⟩, by simp [b]⟩
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [Finset.mem_filter, S_good, S_odd] at hn₁ hn₂
    have hk : (n₁ + 1) / 2 = (n₂ + 1) / 2 := by simpa using congrArg Sigma.snd heq
    omega
  · rintro ⟨b, k⟩ hp; simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨hbQ, hb4, hbq⟩, ⟨hk1, hkX⟩, hkQ⟩
    rw [Nat.mod_eq_of_lt hbQ] at hkQ
    have hk4 : k % 4 = 1 := by have : k % 4 = (k % (4 * q)) % 4 := (Nat.mod_mul_right_mod k 4 q).symm; omega
    refine ⟨2 * k - 1, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_Icc, S_good, S_odd]
      have hkq : (2 * k - 1) % q = a := by
        have hk_eq : k = (4 * q) * (k / (4 * q)) + b := by rw [← hkQ]; exact (Nat.div_add_mod k (4 * q)).symm
        have h8q : 2 * ((4 * q) * (k / (4 * q))) = q * (8 * (k / (4 * q))) := by ring
        have h2k : 2 * k - 1 = q * (8 * (k / (4 * q))) + (2 * b - 1) := by omega
        rw [h2k, Nat.mul_add_mod, hbq]
      exact ⟨⟨⟨⟨by omega, by omega⟩, hkq⟩, by omega⟩, by omega, by omega⟩
    · have hdiv : (2 * k - 1 + 1) / 2 = k := by omega
      exact Sigma.ext (by dsimp; rw [hdiv, hkQ]) (heq_of_eq hdiv)
  · intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc, S_good, S_odd] at hn
    have h1 : n + 1 = 2 ^ 1 * ((n + 1) / 2) := by omega
    have h2 : (2 * (((n + 1) / 2 : ℕ) : ℤ) + (-1)).toNat = n := by omega
    dsimp only
    conv_lhs => rw [h1, hr2_two_pow 1 _ (by omega)]
    rw [h2, mul_comm]

private lemma even_low_part_eq
    (hr2_two_pow : ∀ v m : ℕ, 1 ≤ m → r2 (2 ^ v * m) = r2 m)
    (hr2_mod4_3 : ∀ n : ℕ, n % 4 = 3 → r2 n = 0)
    (q a X m : ℕ) (hq : 0 < q) :
    ∑ n ∈ ((Finset.Icc 1 X).filter (fun n => n % q = a)).filter (fun n => n % 2 = 0 ∧ ¬ 2 ^ m ∣ n),
        r2 n * r2 (n + 1) =
      ∑ v ∈ Finset.Ico 2 m,
        ∑ b ∈ (Finset.range (4 * q)).filter (fun b => b % 4 = 1 ∧ (2 ^ v * b) % q = a),
          ∑ k ∈ (Finset.Icc 1 (X / 2 ^ v)).filter (fun k => k % (4 * q) = b % (4 * q)),
            r2 k * r2 (((2 ^ v * k : ℤ) + 1).toNat) := by
  set S_ev := ((Finset.Icc 1 X).filter (fun n => n % q = a)).filter (fun n => n % 2 = 0 ∧ ¬ 2 ^ m ∣ n)
  set S_good := S_ev.filter (fun n => 4 ∣ n ∧ (n / 2 ^ (n.factorization 2)) % 4 = 1)
  have hfilt : ∑ n ∈ S_ev, r2 n * r2 (n + 1) = ∑ n ∈ S_good, r2 n * r2 (n + 1) := by
    rw [eq_comm]; refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot => ?_
    simp only [Finset.mem_filter, Finset.mem_Icc, S_good, S_ev] at hn hnot
    by_cases h4 : 4 ∣ n
    · set v := n.factorization 2
      have hdv : 2 ^ v ∣ n := Nat.ordProj_dvd n 2
      have hndv : ¬ 2 ^ (v + 1) ∣ n := Nat.pow_succ_factorization_not_dvd (by omega) Nat.prime_two
      have hk_odd : (n / 2 ^ v) % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ v) with h0 | h1
        · exfalso; apply hndv
          rcases Nat.dvd_of_mod_eq_zero h0 with ⟨t, ht⟩
          refine ⟨t, ?_⟩
          have := Nat.mul_div_cancel' hdv; rw [ht] at this; rw [pow_succ]; linarith
        · exact h1
      have hk3 : (n / 2 ^ v) % 4 = 3 := by omega
      have hmul : 2 ^ v * (n / 2 ^ v) = n := Nat.mul_div_cancel' hdv
      rw [← hmul, hr2_two_pow v _ (Nat.div_pos (Nat.le_of_dvd (by omega) hdv) (by positivity)),
        hr2_mod4_3 _ hk3, zero_mul]
    · rw [hr2_mod4_3 (n + 1) (by omega), mul_zero]
  rw [hfilt]
  simp_rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun n _ => ⟨n.factorization 2, ⟨(n / 2 ^ (n.factorization 2)) % (4 * q),
      n / 2 ^ (n.factorization 2)⟩⟩) ?_ ?_ ?_ ?_
  · intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_sigma, Finset.mem_Ico,
      Finset.mem_range, S_good, S_ev] at hn ⊢
    rcases hn with ⟨⟨⟨⟨hn1, hnX⟩, hnq⟩, _, hndm⟩, h4, hk4⟩
    set v := n.factorization 2; set k := n / 2 ^ v; set b := k % (4 * q)
    have hdv : 2 ^ v ∣ n := Nat.ordProj_dvd n 2
    have hv2 : 2 ≤ v := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp (by simpa using h4)
    have hvm : v < m := by
      by_contra hge; push Not at hge
      exact hndm ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr hge)
    have hb4 : b % 4 = 1 := by have : b % 4 = k % 4 := Nat.mod_mul_right_mod k 4 q; omega
    have hbq : (2 ^ v * b) % q = a := by
      have hk_eq : k = (4 * q) * (k / (4 * q)) + b := (Nat.div_add_mod k (4 * q)).symm
      have hn_mul : n = 2 ^ v * k := (Nat.mul_div_cancel' hdv).symm
      have hn_eq : n = q * (2 ^ v * 4 * (k / (4 * q))) + 2 ^ v * b := by
        conv_lhs => rw [hn_mul, hk_eq]
        ring
      rw [← hnq, hn_eq, Nat.mul_add_mod]
    refine ⟨⟨hv2, hvm⟩, ⟨Nat.mod_lt _ (by omega), hb4, hbq⟩,
      ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdv) (by positivity), Nat.div_le_div_right hnX⟩,
      by simp [b]⟩
  · intro n₁ _ n₂ _ heq
    have hv : n₁.factorization 2 = n₂.factorization 2 := by simpa using congrArg Sigma.fst heq
    have hk : n₁ / 2 ^ (n₁.factorization 2) = n₂ / 2 ^ (n₂.factorization 2) := by
      simpa using congrArg (fun p => p.2.2) heq
    rw [← Nat.mul_div_cancel' (Nat.ordProj_dvd n₁ 2), ← Nat.mul_div_cancel' (Nat.ordProj_dvd n₂ 2), hk, hv]
  · rintro ⟨v, ⟨b, k⟩⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨hv2, hvm⟩, ⟨hbQ, hb4, hbq⟩, ⟨hk1, hkX⟩, hkQ⟩
    rw [Nat.mod_eq_of_lt hbQ] at hkQ
    have hk4 : k % 4 = 1 := by have := (Nat.mod_mul_right_mod k 4 q).symm; omega
    have hk_odd : ¬ 2 ∣ k := fun h => by omega
    have hfac : (2 ^ v * k).factorization 2 = v := by
      rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hk_odd, add_zero]
    refine ⟨2 ^ v * k, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_Icc, S_good, S_ev]
      have hnq : (2 ^ v * k) % q = a := by
        have hk_eq : k = (4 * q) * (k / (4 * q)) + b := by rw [← hkQ]; exact (Nat.div_add_mod k (4 * q)).symm
        have hmul_eq : 2 ^ v * k = q * (2 ^ v * 4 * (k / (4 * q))) + 2 ^ v * b := by
          conv_lhs => rw [hk_eq]
          ring
        rw [hmul_eq, Nat.mul_add_mod, hbq]
      have h4 : 4 ∣ 2 ^ v * k := dvd_mul_of_dvd_left (by simpa using Nat.pow_dvd_pow 2 hv2) k
      have hndm : ¬ 2 ^ m ∣ 2 ^ v * k := fun h => by
        have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by positivity)).mp h; omega
      refine ⟨⟨⟨⟨Nat.mul_pos (by positivity) hk1, le_trans (Nat.mul_le_mul_left _ hkX) (Nat.mul_div_le X _)⟩, hnq⟩,
        by omega, hndm⟩, h4, ?_⟩
      rw [hfac, Nat.mul_div_cancel_left k (by positivity)]; exact hk4
    · simp [hfac, hkQ]
  · intro n hn
    have hdv := Nat.ordProj_dvd n 2
    have hmul := Nat.mul_div_cancel' hdv
    have hk1 : 1 ≤ n / 2 ^ (n.factorization 2) := by
      simp only [Finset.mem_filter, Finset.mem_Icc, S_good, S_ev] at hn
      exact Nat.div_pos (Nat.le_of_dvd (by omega) hdv) (by positivity)
    have hcast : ((2 ^ (n.factorization 2) : ℤ) * ((n / 2 ^ (n.factorization 2) : ℕ) : ℤ) + 1).toNat = n + 1 := by
      have : (2 ^ (n.factorization 2) : ℤ) * ((n / 2 ^ (n.factorization 2) : ℕ) : ℤ) = (n : ℤ) := by
        exact_mod_cast hmul
      omega
    dsimp only
    rw [hcast]
    conv_lhs => rw [← hmul, hr2_two_pow _ _ hk1, hmul]

private lemma even_tail_bound
    (hsum_tau : ∀ N : ℕ, 1 ≤ N → (∑ n ∈ Finset.Icc 1 N, (tau n : ℝ)) ≤ (N : ℝ) * (1 + Real.log N))
    (hr2_le : ∀ n : ℕ, 1 ≤ n → r2 n ≤ 4 * tau n)
    (hr2_two_pow : ∀ v m : ℕ, 1 ≤ m → r2 (2 ^ v * m) = r2 m)
    {q a X m : ℕ} (hm : 1 ≤ m) (hXlo : (2 ^ m) ^ 128 ≤ X) (hXhi : X < (2 * 2 ^ m) ^ 128) :
    (∑ n ∈ ((Finset.Icc 1 X).filter (fun n => n % q = a)).filter (fun n => n % 2 = 0 ∧ 2 ^ m ∣ n),
        (r2 n * r2 (n + 1) : ℝ)) / (X : ℝ) ≤
      128 * (1 + Real.log (X : ℝ)) ^ 3 / (X : ℝ) ^ ((1 : ℝ) / 256) := by
  set B := 2 ^ m
  have hB2 : 2 ≤ B := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hm)
  have hXpos_nat : 1 ≤ X := le_trans (Nat.one_le_iff_ne_zero.mpr (by positivity)) hXlo
  have hXpos : (0 : ℝ) < X := Nat.cast_pos.mpr hXpos_nat
  have hXB : 1 ≤ X / B := Nat.div_pos (le_trans (le_self_pow₀ (by omega) (by norm_num)) hXlo) (by positivity)
  have hlogX : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hXpos_nat)
  have hle_sum : ∑ n ∈ ((Finset.Icc 1 X).filter (fun n => n % q = a)).filter (fun n => n % 2 = 0 ∧ B ∣ n),
      (r2 n * r2 (n + 1) : ℝ) ≤
      16 * ∑ t ∈ Finset.Icc 1 (X / B), (tau t : ℝ) * (tau (B * t + 1) : ℝ) := by
    calc _ ≤ ∑ n ∈ (Finset.Icc 1 X).filter (fun n => B ∣ n), (r2 n * r2 (n + 1) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => by
            simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1.1, hn.2.2⟩) (fun _ _ _ => by positivity)
      _ = ∑ t ∈ Finset.Icc 1 (X / B), (r2 (B * t) * r2 (B * t + 1) : ℝ) := by
          symm; refine Finset.sum_bij (fun t _ => B * t) ?_
            (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (by positivity) h) ?_ (fun _ _ => rfl)
          · intro t ht; simp only [Finset.mem_Icc, Finset.mem_filter] at ht ⊢
            exact ⟨⟨Nat.mul_pos (by positivity) ht.1, le_trans (Nat.mul_le_mul_left B ht.2) (Nat.mul_div_le X B)⟩,
              dvd_mul_right B t⟩
          · intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc] at hn
            exact ⟨n / B, Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hn.2) (by positivity),
              Nat.div_le_div_right hn.1.2⟩, Nat.mul_div_cancel' hn.2⟩
      _ ≤ 16 * ∑ t ∈ Finset.Icc 1 (X / B), (tau t : ℝ) * (tau (B * t + 1) : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht => ?_
          have ht1 := (Finset.mem_Icc.mp ht).1
          rw [hr2_two_pow m t ht1]
          have h1 : (r2 t : ℝ) ≤ 4 * tau t := by exact_mod_cast hr2_le t ht1
          have h2 : (r2 (B * t + 1) : ℝ) ≤ 4 * tau (B * t + 1) := by exact_mod_cast hr2_le _ (by omega)
          have := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
          linarith
  have hs1 : ∑ t ∈ Finset.Icc 1 (X / B), (tau t : ℝ) ^ 2 ≤ ((X : ℝ) / B) * (1 + Real.log X) ^ 3 := by
    refine (sum_tau_sq_le_of_sum_tau_le hsum_tau (X / B) hXB).trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    · rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self X B
    · refine pow_le_pow_left₀ (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ ((X / B : ℕ) : ℝ) by exact_mod_cast hXB)]) ?_ 3
      linarith [Real.log_le_log (Nat.cast_pos.mpr hXB) (show ((X / B : ℕ) : ℝ) ≤ X by exact_mod_cast Nat.div_le_self X B)]
  have hs2 : ∑ t ∈ Finset.Icc 1 (X / B), (tau (B * t + 1) : ℝ) ^ 2 ≤ 16 * (X : ℝ) * (1 + Real.log X) ^ 3 := by
    have hinj : ∑ t ∈ Finset.Icc 1 (X / B), (tau (B * t + 1) : ℝ) ^ 2 ≤
        ∑ k ∈ Finset.Icc 1 (X + 1), (tau k : ℝ) ^ 2 := by
      have himg : ∑ k ∈ (Finset.Icc 1 (X / B)).image (fun t : ℕ => B * t + 1), (tau k : ℝ) ^ 2 =
          ∑ t ∈ Finset.Icc 1 (X / B), (tau (B * t + 1) : ℝ) ^ 2 :=
        Finset.sum_image fun _ _ _ _ heq => Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_right_cancel heq)
      rw [← himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun _ _ _ => sq_nonneg _)
      rcases Finset.mem_image.mp hk with ⟨t, ht, rfl⟩; simp only [Finset.mem_Icc] at ht ⊢
      exact ⟨by omega, Nat.add_le_add_right (le_trans (Nat.mul_le_mul_left B ht.2) (Nat.mul_div_le X B)) 1⟩
    refine hinj.trans ((sum_tau_sq_le_of_sum_tau_le hsum_tau (X + 1) (by omega)).trans ?_)
    have hX12 : X + 1 ≤ 2 * X := by omega
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlogL : 1 + Real.log ((X + 1 : ℕ) : ℝ) ≤ 2 * (1 + Real.log X) := by
      have := Real.log_le_log (by positivity) (show ((X + 1 : ℕ) : ℝ) ≤ 2 * X by exact_mod_cast hX12)
      rw [Real.log_mul (by norm_num) hXpos.ne'] at this; linarith
    calc _ ≤ (2 * (X : ℝ)) * (2 * (1 + Real.log X)) ^ 3 :=
          mul_le_mul (by exact_mod_cast hX12)
            (pow_le_pow_left₀ (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ ((X + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : 1 ≤ X + 1))]) hlogL 3)
            (by positivity) (by positivity)
      _ = 16 * (X : ℝ) * (1 + Real.log X) ^ 3 := by ring
  have hcs_bd : ∑ t ∈ Finset.Icc 1 (X / B), (tau t : ℝ) * (tau (B * t + 1) : ℝ) ≤
      4 * (X : ℝ) / (B : ℝ) ^ ((1 : ℝ) / 2) * (1 + Real.log X) ^ 3 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have hBsq : ((B : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = B := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    calc _ ≤ (∑ t ∈ Finset.Icc 1 (X / B), (tau t : ℝ) ^ 2) *
              (∑ t ∈ Finset.Icc 1 (X / B), (tau (B * t + 1) : ℝ) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (((X : ℝ) / B) * (1 + Real.log X) ^ 3) * (16 * (X : ℝ) * (1 + Real.log X) ^ 3) :=
          mul_le_mul hs1 hs2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = (4 * (X : ℝ) / (B : ℝ) ^ ((1 : ℝ) / 2) * (1 + Real.log X) ^ 3) ^ 2 := by
          rw [mul_pow, div_pow, hBsq]; ring
  have hBhalf : (X : ℝ) ^ ((1 : ℝ) / 256) ≤ 2 * (B : ℝ) ^ ((1 : ℝ) / 2) := by
    have hpow : (X : ℝ) ≤ (2 * (B : ℝ) ^ ((1 : ℝ) / 2)) ^ (256 : ℕ) := by
      have h1 : (X : ℝ) ≤ ((2 * B) ^ 128 : ℕ) := by exact_mod_cast hXhi.le
      have h2 : (2 * (B : ℝ) ^ ((1 : ℝ) / 2)) ^ (256 : ℕ) = ((2 : ℝ) ^ 128) ^ 2 * (B : ℝ) ^ 128 := by
        rw [mul_pow, ← Real.rpow_natCast ((B : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg _)]
        have : (2 : ℝ) ^ (256 : ℕ) = ((2 : ℝ) ^ (128 : ℕ)) ^ 2 := by rw [← pow_mul]
        rw [this]; norm_num
      push_cast at h1
      have h3 : (2 : ℝ) ^ (128 : ℕ) ≤ ((2 : ℝ) ^ (128 : ℕ)) ^ 2 := by
        have h128 : (1 : ℝ) ≤ (2 : ℝ) ^ (128 : ℕ) := one_le_pow₀ (by norm_num)
        nlinarith
      have hmul : (2 * (B : ℝ)) ^ 128 = (2 : ℝ) ^ 128 * (B : ℝ) ^ 128 := mul_pow 2 (B : ℝ) 128
      nlinarith [show (0 : ℝ) ≤ (B : ℝ) ^ 128 by positivity]
    calc (X : ℝ) ^ ((1 : ℝ) / 256) ≤ ((2 * (B : ℝ) ^ ((1 : ℝ) / 2)) ^ (256 : ℕ)) ^ ((1 : ℝ) / 256) :=
          Real.rpow_le_rpow hXpos.le hpow (by norm_num)
      _ = 2 * (B : ℝ) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hdivB : 64 * (1 + Real.log (X : ℝ)) ^ 3 / (B : ℝ) ^ ((1 : ℝ) / 2) ≤
      128 * (1 + Real.log (X : ℝ)) ^ 3 / (X : ℝ) ^ ((1 : ℝ) / 256) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ (1 + Real.log (X : ℝ)) ^ 3 := by positivity
    nlinarith
  have hnum : (∑ n ∈ ((Finset.Icc 1 X).filter (fun n => n % q = a)).filter (fun n => n % 2 = 0 ∧ B ∣ n),
      (r2 n * r2 (n + 1) : ℝ)) ≤ 64 * (X : ℝ) * (1 + Real.log X) ^ 3 / (B : ℝ) ^ ((1 : ℝ) / 2) := by
    have : 16 * (4 * (X : ℝ) / (B : ℝ) ^ ((1 : ℝ) / 2) * (1 + Real.log X) ^ 3) =
        64 * (X : ℝ) * (1 + Real.log X) ^ 3 / (B : ℝ) ^ ((1 : ℝ) / 2) := by ring
    linarith
  calc _ ≤ (64 * (X : ℝ) * (1 + Real.log X) ^ 3 / (B : ℝ) ^ ((1 : ℝ) / 2)) / X :=
        div_le_div_of_nonneg_right hnum hXpos.le
    _ = 64 * (1 + Real.log X) ^ 3 / (B : ℝ) ^ ((1 : ℝ) / 2) := by field_simp
    _ ≤ _ := hdivB

open Classical in
/-- Master Theorem 3: Full Shifted Convolution Convergence in Arithmetic Progressions. -/
theorem shifted_conv_tendsto
    (mainCoeff : ℕ → ℤ → ℕ → ℕ → ℝ)
    (C₁ C₂ C_τ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC_τ : 0 ≤ C_τ)
    (hrect_signed : RectSignedHyp C₁) (hrect_unsigned : RectUnsignedHyp C₂)
    (hsum_tau : ∀ N : ℕ, 1 ≤ N → (∑ n ∈ Finset.Icc 1 N, (tau n : ℝ)) ≤ (N : ℝ) * (1 + Real.log N))
    (hr2_hyp : ∀ N : ℕ, N % 4 = 1 →
      (r2 N : ℤ) = 8 * (∑ d ∈ N.divisors.filter (fun d => d * d < N), chi4 d) +
        if ∃ s, s * s = N then 4 * chi4 (Nat.sqrt N) else 0)
    (hr2_le : ∀ n : ℕ, 1 ≤ n → r2 n ≤ 4 * tau n)
    (htau_rpow : ∀ n : ℕ, 1 ≤ n → (tau n : ℝ) ≤ C_τ * (n : ℝ) ^ ((1 : ℝ) / 4))
    (hr2_two_pow : ∀ v m : ℕ, 1 ≤ m → r2 (2 ^ v * m) = r2 m)
    (hr2_mod4_3 : ∀ n : ℕ, n % 4 = 3 → r2 n = 0)
    (hregionI : RegionIHyp mainCoeff)
    (hmainCoeff_le : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (A : ℕ) (σ : ℤ) (Q b : ℕ),
      2 ≤ A → (σ = 1 ∨ σ = -1) → 1 ≤ Q → 4 ∣ Q →
      |mainCoeff A σ Q b| ≤ C₀ * (Q : ℝ) ^ 4 / (A : ℝ)) :
    ∀ q : ℕ, 0 < q → ∀ a : Fin q, ∃ c : ℝ,
      Tendsto (fun X : ℕ => (corr q a.val X : ℝ) / (X : ℝ)) atTop (𝓝 c) := by
  rcases fixed_pair_asymptotic mainCoeff C₁ C₂ C_τ hC₁ hC₂ hC_τ hrect_signed hrect_unsigned
    hsum_tau hr2_hyp hr2_le htau_rpow hregionI with ⟨C_pair, hCpair, hpair⟩
  rcases hmainCoeff_le with ⟨C₀, hC₀, hmc_le⟩
  intro q hq a
  set Q := 4 * q
  have hQ1 : 1 ≤ Q := by omega
  have hQ4 : 4 ∣ Q := ⟨q, rfl⟩
  set B_odd := (Finset.range Q).filter (fun b => b % 4 = 1 ∧ (2 * b - 1) % q = a.val)
  set B_even : ℕ → Finset ℕ := fun v => (Finset.range Q).filter (fun b => b % 4 = 1 ∧ (2 ^ v * b) % q = a.val)
  set termEven : ℕ → ℝ := fun v => if v < 2 then 0 else ∑ b ∈ B_even v, mainCoeff (2 ^ v) 1 Q b
  set c : ℝ := (∑ b ∈ B_odd, mainCoeff 2 (-1) Q b) + ∑' v : ℕ, termEven v
  have hterm_bd : ∀ v : ℕ, ‖termEven v‖ ≤ (C₀ * (Q : ℝ) ^ 5) * ((1 / 2 : ℝ) ^ v) := by
    intro v; rw [Real.norm_eq_abs]; dsimp [termEven]; split_ifs with hv
    · rw [abs_zero]; positivity
    · have h2v : 2 ≤ 2 ^ v := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hcard : (B_even v).card ≤ Q := le_trans (Finset.card_filter_le _ _) (by simp)
      calc |∑ b ∈ B_even v, mainCoeff (2 ^ v) 1 Q b|
          ≤ ∑ b ∈ B_even v, |mainCoeff (2 ^ v) 1 Q b| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _b ∈ B_even v, C₀ * (Q : ℝ) ^ 4 / ((2 ^ v : ℕ) : ℝ) :=
            Finset.sum_le_sum fun b _ => hmc_le (2 ^ v) 1 Q b h2v (Or.inl rfl) hQ1 hQ4
        _ = ((B_even v).card : ℝ) * (C₀ * (Q : ℝ) ^ 4 / ((2 ^ v : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Q : ℝ) * (C₀ * (Q : ℝ) ^ 4 / ((2 ^ v : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = (C₀ * (Q : ℝ) ^ 5) * ((1 / 2 : ℝ) ^ v) := by push_cast; rw [one_div_pow]; ring
  have hsumm : Summable termEven :=
    Summable.of_norm_bounded (summable_geometric_two.mul_left (C₀ * (Q : ℝ) ^ 5)) hterm_bd
  refine ⟨c, ?_⟩
  set C_tot : ℝ := (3 * C_pair * (Q : ℝ) ^ 5 + 128 + 4 * C₀ * (Q : ℝ) ^ 5) * (2560 : ℝ) ^ 5
  have hCtot : 0 ≤ C_tot := by positivity
  have hbound : ∀ X : ℕ, 2 ^ 256 ≤ X →
      |(corr q a.val X : ℝ) / (X : ℝ) - c| ≤ C_tot * (X : ℝ) ^ (-(1 : ℝ) / 512) := by
    intro X hX256
    set m := Nat.log 2 X / 128
    have hlog256 : 256 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by norm_num) hX256
    have hm2 : 2 ≤ m := by omega
    have hm1 : 1 ≤ m := by omega
    have hXlo : (2 ^ m) ^ 128 ≤ X := by
      calc (2 ^ m) ^ 128 = 2 ^ (128 * m) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ (Nat.log 2 X) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ X := Nat.pow_log_le_self 2 (by omega)
    have hXhi : X < (2 * 2 ^ m) ^ 128 := by
      have h1 : X < 2 ^ (Nat.log 2 X + 1) := Nat.lt_pow_succ_log_self (by norm_num) X
      have h2 : 2 ^ (Nat.log 2 X + 1) ≤ 2 ^ (128 * (m + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2 ^ (128 * (m + 1)) = (2 * 2 ^ m) ^ 128 := by
        rw [mul_pow, ← pow_mul, ← pow_add]; congr 1; ring
      omega
    have hXpos : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
    have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
    have hlogX : 1 ≤ 1 + Real.log (X : ℝ) := by linarith [Real.log_nonneg hX1]
    set S := (Finset.Icc 1 X).filter (fun n => n % q = a.val)
    have hcorr_split : (corr q a.val X : ℝ) =
        (∑ b ∈ B_odd, ∑ k ∈ (Finset.Icc 1 ((X + 1) / 2)).filter (fun k => k % Q = b % Q),
            (r2 k * r2 (((2 * k : ℤ) + (-1)).toNat) : ℝ)) +
        (∑ v ∈ Finset.Ico 2 m, ∑ b ∈ B_even v,
            ∑ k ∈ (Finset.Icc 1 (X / 2 ^ v)).filter (fun k => k % Q = b % Q),
              (r2 k * r2 (((2 ^ v * k : ℤ) + 1).toNat) : ℝ)) +
        (∑ n ∈ S.filter (fun n => n % 2 = 0 ∧ 2 ^ m ∣ n), (r2 n * r2 (n + 1) : ℝ)) := by
      have hnat : corr q a.val X =
          (∑ n ∈ S.filter (fun n => n % 2 = 1), r2 n * r2 (n + 1)) +
          (∑ n ∈ S.filter (fun n => n % 2 = 0 ∧ ¬ 2 ^ m ∣ n), r2 n * r2 (n + 1)) +
          (∑ n ∈ S.filter (fun n => n % 2 = 0 ∧ 2 ^ m ∣ n), r2 n * r2 (n + 1)) := by
        unfold corr
        have h1 := (Finset.sum_filter_add_sum_filter_not S (fun n => n % 2 = 1) (fun n => r2 n * r2 (n + 1))).symm
        have hnot1 : S.filter (fun n => ¬ n % 2 = 1) = S.filter (fun n => n % 2 = 0) := by
          ext n; simp only [Finset.mem_filter]; exact and_congr_right fun _ => by omega
        rw [h1, hnot1]
        have h2 := (Finset.sum_filter_add_sum_filter_not (S.filter (fun n => n % 2 = 0))
          (fun n => ¬ 2 ^ m ∣ n) (fun n => r2 n * r2 (n + 1))).symm
        simp only [Finset.filter_filter, not_not] at h2
        rw [h2, add_assoc]
      rw [odd_part_eq hr2_two_pow hr2_mod4_3 q a.val X hq,
        even_low_part_eq hr2_two_pow hr2_mod4_3 q a.val X m hq] at hnat
      exact_mod_cast hnat
    have hdivX : (X : ℝ) ^ ((63 : ℝ) / 64) / X = 1 / (X : ℝ) ^ ((1 : ℝ) / 64) := by
      rw [div_eq_div_iff hXpos.ne' (by positivity), one_mul, ← Real.rpow_add hXpos]; norm_num
    have hodd_err : |(∑ b ∈ B_odd, ∑ k ∈ (Finset.Icc 1 ((X + 1) / 2)).filter (fun k => k % Q = b % Q),
          (r2 k * r2 (((2 * k : ℤ) + (-1)).toNat) : ℝ)) / X -
          ∑ b ∈ B_odd, mainCoeff 2 (-1) Q b| ≤
        C_pair * (Q : ℝ) ^ 5 * (1 + Real.log X) ^ 4 / (X : ℝ) ^ ((1 : ℝ) / 64) := by
      have heq : (∑ b ∈ B_odd, ∑ k ∈ (Finset.Icc 1 ((X + 1) / 2)).filter (fun k => k % Q = b % Q),
            (r2 k * r2 (((2 * k : ℤ) + (-1)).toNat) : ℝ)) / X -
            ∑ b ∈ B_odd, mainCoeff 2 (-1) Q b =
          (∑ b ∈ B_odd, ((∑ k ∈ (Finset.Icc 1 ((X + 1) / 2)).filter (fun k => k % Q = b % Q),
            (r2 k * r2 (((2 * k : ℤ) + (-1)).toNat) : ℝ)) - mainCoeff 2 (-1) Q b * X)) / X := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sub_div, mul_div_cancel_right₀ _ hXpos.ne']
      rw [heq, abs_div, abs_of_pos hXpos]
      have hsum_le : |∑ b ∈ B_odd, ((∑ k ∈ (Finset.Icc 1 ((X + 1) / 2)).filter (fun k => k % Q = b % Q),
            (r2 k * r2 (((2 * k : ℤ) + (-1)).toNat) : ℝ)) - mainCoeff 2 (-1) Q b * X)| ≤
          (Q : ℝ) * (C_pair * (Q : ℝ) ^ 4 * (X : ℝ) ^ ((63 : ℝ) / 64) * (1 + Real.log X) ^ 4) := by
        have hcard : (B_odd.card : ℝ) ≤ Q := by exact_mod_cast le_trans (Finset.card_filter_le _ _) (by simp)
        calc |∑ b ∈ B_odd, _|
            ≤ ∑ b ∈ B_odd, |∑ k ∈ (Finset.Icc 1 ((X + 1) / 2)).filter (fun k => k % Q = b % Q),
                (r2 k * r2 (((2 * k : ℤ) + (-1)).toNat) : ℝ) - mainCoeff 2 (-1) Q b * X| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _b ∈ B_odd, (C_pair * (Q : ℝ) ^ 4 * (X : ℝ) ^ ((63 : ℝ) / 64) * (1 + Real.log X) ^ 4) := by
              refine Finset.sum_le_sum fun b hb => ?_
              have hb4 := (Finset.mem_filter.mp hb).2.1
              have hAY : |((2 * ((X + 1) / 2) : ℕ) : ℝ) - (X : ℝ)| ≤ 2 * (2 : ℝ) := by
                have hcases : 2 * ((X + 1) / 2) = X ∨ 2 * ((X + 1) / 2) = X + 1 := by omega
                rcases hcases with h | h <;> rw [h, abs_le] <;> push_cast <;> constructor <;> linarith
              exact hpair Q b 2 (-1) m X ((X + 1) / 2) hQ1 hQ4 hb4 (Or.inr rfl) (by norm_num) ⟨1, by norm_num⟩
                (by norm_num) hm1 (le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hm1))
                hXlo hXhi hAY
          _ = (B_odd.card : ℝ) * (C_pair * (Q : ℝ) ^ 4 * (X : ℝ) ^ ((63 : ℝ) / 64) * (1 + Real.log X) ^ 4) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Q : ℝ) * (C_pair * (Q : ℝ) ^ 4 * (X : ℝ) ^ ((63 : ℝ) / 64) * (1 + Real.log X) ^ 4) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
      calc _ ≤ ((Q : ℝ) * (C_pair * (Q : ℝ) ^ 4 * (X : ℝ) ^ ((63 : ℝ) / 64) * (1 + Real.log X) ^ 4)) / X :=
            div_le_div_of_nonneg_right hsum_le hXpos.le
        _ = C_pair * (Q : ℝ) ^ 5 * (1 + Real.log X) ^ 4 * ((X : ℝ) ^ ((63 : ℝ) / 64) / X) := by ring
        _ = _ := by rw [hdivX]; ring
    have heven_err : |(∑ v ∈ Finset.Ico 2 m, ∑ b ∈ B_even v,
            ∑ k ∈ (Finset.Icc 1 (X / 2 ^ v)).filter (fun k => k % Q = b % Q),
              (r2 k * r2 (((2 ^ v * k : ℤ) + 1).toNat) : ℝ)) / X -
          ∑ v ∈ Finset.Ico 2 m, termEven v| ≤
        2 * C_pair * (Q : ℝ) ^ 5 * (1 + Real.log X) ^ 5 / (X : ℝ) ^ ((1 : ℝ) / 64) := by
      have hm_le_log : (m : ℝ) ≤ 2 * (1 + Real.log X) := by
        have h2mX : ((2 : ℝ) ^ m) ≤ X := by
          have : 2 ^ m ≤ X := le_trans (Nat.pow_le_pow_right (by norm_num) (show m ≤ m * 128 by omega))
            (by rwa [← pow_mul] at hXlo)
          exact_mod_cast this
        have hlog := Real.log_le_log (by positivity) h2mX; rw [Real.log_pow] at hlog
        have h2 := half_le_log_two; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have hterm_eq : ∑ v ∈ Finset.Ico 2 m, termEven v =
          ∑ v ∈ Finset.Ico 2 m, ∑ b ∈ B_even v, mainCoeff (2 ^ v) 1 Q b :=
        Finset.sum_congr rfl fun v hv => if_neg (by simp only [Finset.mem_Ico] at hv; omega)
      rw [hterm_eq]
      have heq : (∑ v ∈ Finset.Ico 2 m, ∑ b ∈ B_even v,
            ∑ k ∈ (Finset.Icc 1 (X / 2 ^ v)).filter (fun k => k % Q = b % Q),
              (r2 k * r2 (((2 ^ v * k : ℤ) + 1).toNat) : ℝ)) / X -
            ∑ v ∈ Finset.Ico 2 m, ∑ b ∈ B_even v, mainCoeff (2 ^ v) 1 Q b =
          (∑ v ∈ Finset.Ico 2 m, ∑ b ∈ B_even v,
            ((∑ k ∈ (Finset.Icc 1 (X / 2 ^ v)).filter (fun k => k % Q = b % Q),
              (r2 k * r2 (((2 ^ v * k : ℤ) + 1).toNat) : ℝ)) - mainCoeff (2 ^ v) 1 Q b * X)) / X := by
        simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
        rw [sub_div, mul_div_cancel_right₀ _ hXpos.ne']
      rw [heq, abs_div, abs_of_pos hXpos]
      have hsum_le : |∑ v ∈ Finset.Ico 2 m, ∑ b ∈ B_even v,
            ((∑ k ∈ (Finset.Icc 1 (X / 2 ^ v)).filter (fun k => k % Q = b % Q),
              (r2 k * r2 (((2 ^ v * k : ℤ) + 1).toNat) : ℝ)) - mainCoeff (2 ^ v) 1 Q b * X)| ≤
          (m : ℝ) * (Q : ℝ) * (C_pair * (Q : ℝ) ^ 4 * (X : ℝ) ^ ((63 : ℝ) / 64) * (1 + Real.log X) ^ 4) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hstep : ∀ v ∈ Finset.Ico 2 m, |∑ b ∈ B_even v,
            ((∑ k ∈ (Finset.Icc 1 (X / 2 ^ v)).filter (fun k => k % Q = b % Q),
              (r2 k * r2 (((2 ^ v * k : ℤ) + 1).toNat) : ℝ)) - mainCoeff (2 ^ v) 1 Q b * X)| ≤
            (Q : ℝ) * (C_pair * (Q : ℝ) ^ 4 * (X : ℝ) ^ ((63 : ℝ) / 64) * (1 + Real.log X) ^ 4) := by
          intro v hv; simp only [Finset.mem_Ico] at hv
          have hcard : ((B_even v).card : ℝ) ≤ Q := by exact_mod_cast le_trans (Finset.card_filter_le _ _) (by simp)
          calc |∑ b ∈ B_even v, _|
              ≤ ∑ b ∈ B_even v, |∑ k ∈ (Finset.Icc 1 (X / 2 ^ v)).filter (fun k => k % Q = b % Q),
                  (r2 k * r2 (((2 ^ v * k : ℤ) + 1).toNat) : ℝ) - mainCoeff (2 ^ v) 1 Q b * X| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _b ∈ B_even v, (C_pair * (Q : ℝ) ^ 4 * (X : ℝ) ^ ((63 : ℝ) / 64) * (1 + Real.log X) ^ 4) := by
                refine Finset.sum_le_sum fun b hb => ?_
                have hb4 := (Finset.mem_filter.mp hb).2.1
                have hAσ : (((2 ^ v : ℕ) : ℤ) + 1) % 4 = 1 := by
                  have h4 : (4 : ℤ) ∣ (2 ^ v : ℕ) := by
                    exact_mod_cast (show 2 ^ 2 ∣ 2 ^ v from Nat.pow_dvd_pow 2 hv.1)
                  rcases h4 with ⟨t, ht⟩; omega
                have hAY : |((2 ^ v * (X / 2 ^ v) : ℕ) : ℝ) - (X : ℝ)| ≤ 2 * ((2 ^ v : ℕ) : ℝ) := by
                  have h1 : 2 ^ v * (X / 2 ^ v) ≤ X := Nat.mul_div_le X (2 ^ v)
                  have h2 : X < 2 ^ v * (X / 2 ^ v) + 2 ^ v := by
                    have := Nat.div_add_mod X (2 ^ v); have := Nat.mod_lt X (by positivity : 0 < 2 ^ v); omega
                  rw [abs_le]; constructor
                  · have : (X : ℝ) ≤ ((2 ^ v * (X / 2 ^ v) : ℕ) : ℝ) + ((2 ^ v : ℕ) : ℝ) := by exact_mod_cast h2.le
                    linarith [Nat.cast_nonneg (α := ℝ) (2 ^ v)]
                  · have : ((2 ^ v * (X / 2 ^ v) : ℕ) : ℝ) ≤ X := by exact_mod_cast h1
                    linarith [Nat.cast_nonneg (α := ℝ) (2 ^ v)]
                exact hpair Q b (2 ^ v) 1 m X (X / 2 ^ v) hQ1 hQ4 hb4 (Or.inl rfl)
                  (le_trans (by norm_num : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hv.1))
                  ⟨v, rfl⟩ hAσ hm1 (Nat.pow_le_pow_right (by norm_num) hv.2.le) hXlo hXhi hAY
            _ = ((B_even v).card : ℝ) * (C_pair * (Q : ℝ) ^ 4 * (X : ℝ) ^ ((63 : ℝ) / 64) * (1 + Real.log X) ^ 4) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (Q : ℝ) * (C_pair * (Q : ℝ) ^ 4 * (X : ℝ) ^ ((63 : ℝ) / 64) * (1 + Real.log X) ^ 4) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
        refine (Finset.sum_le_sum hstep).trans ?_
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        calc _ ≤ (m : ℝ) * ((Q : ℝ) * (C_pair * (Q : ℝ) ^ 4 * (X : ℝ) ^ ((63 : ℝ) / 64) * (1 + Real.log X) ^ 4)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m 2) (by positivity)
          _ = _ := by ring
      calc _ ≤ ((m : ℝ) * (Q : ℝ) * (C_pair * (Q : ℝ) ^ 4 * (X : ℝ) ^ ((63 : ℝ) / 64) * (1 + Real.log X) ^ 4)) / X :=
            div_le_div_of_nonneg_right hsum_le hXpos.le
        _ = (m : ℝ) * (C_pair * (Q : ℝ) ^ 5 * (1 + Real.log X) ^ 4 * ((X : ℝ) ^ ((63 : ℝ) / 64) / X)) := by ring
        _ ≤ (2 * (1 + Real.log X)) * (C_pair * (Q : ℝ) ^ 5 * (1 + Real.log X) ^ 4 * (1 / (X : ℝ) ^ ((1 : ℝ) / 64))) := by
            rw [hdivX]; exact mul_le_mul_of_nonneg_right hm_le_log (by positivity)
        _ = _ := by ring
    have htail_err := even_tail_bound hsum_tau hr2_le hr2_two_pow (q := q) (a := a.val) hm1 hXlo hXhi
    have hser_err : |∑ v ∈ Finset.Ico 2 m, termEven v - ∑' v : ℕ, termEven v| ≤
        4 * C₀ * (Q : ℝ) ^ 5 / (X : ℝ) ^ ((1 : ℝ) / 128) := by
      have hrange : ∑ v ∈ Finset.Ico 2 m, termEven v = ∑ v ∈ Finset.range m, termEven v := by
        refine Finset.sum_subset (fun v hv => Finset.mem_range.mpr (Finset.mem_Ico.mp hv).2) fun v hv hnot => ?_
        simp only [Finset.mem_range, Finset.mem_Ico] at hv hnot
        dsimp [termEven]; rw [if_pos (by omega)]
      rw [hrange, ← hsumm.sum_add_tsum_nat_add m, sub_add_cancel_left, abs_neg]
      have hgeom : Summable (fun k : ℕ => (C₀ * (Q : ℝ) ^ 5) * ((1 / 2 : ℝ) ^ (k + m))) :=
        (summable_geometric_two.comp_injective (add_left_injective m)).mul_left _
      have hts : |∑' k : ℕ, termEven (k + m)| ≤ ∑' k : ℕ, (C₀ * (Q : ℝ) ^ 5) * ((1 / 2 : ℝ) ^ (k + m)) :=
        (norm_tsum_le_tsum_norm (hsumm.comp_injective (add_left_injective m)).norm).trans
          (Summable.tsum_le_tsum (fun k => hterm_bd (k + m))
            (hsumm.comp_injective (add_left_injective m)).norm hgeom)
      have hval : ∑' k : ℕ, (C₀ * (Q : ℝ) ^ 5) * ((1 / 2 : ℝ) ^ (k + m)) =
          2 * C₀ * (Q : ℝ) ^ 5 / ((2 ^ m : ℕ) : ℝ) := by
        have hpow : ∀ k, (C₀ * (Q : ℝ) ^ 5) * ((1 / 2 : ℝ) ^ (k + m)) =
            ((C₀ * (Q : ℝ) ^ 5) * (1 / 2 : ℝ) ^ m) * ((1 / 2 : ℝ) ^ k) := fun k => by rw [pow_add]; ring
        simp_rw [hpow, tsum_mul_left, tsum_geometric_two]; push_cast; rw [one_div_pow]; ring
      have hX128 : (X : ℝ) ^ ((1 : ℝ) / 128) ≤ 2 * ((2 ^ m : ℕ) : ℝ) := by
        have h1 : (X : ℝ) ≤ (2 * ((2 ^ m : ℕ) : ℝ)) ^ (128 : ℕ) := by
          have : (X : ℝ) ≤ ((2 * 2 ^ m) ^ 128 : ℕ) := by exact_mod_cast hXhi.le
          push_cast at this ⊢; linarith
        calc (X : ℝ) ^ ((1 : ℝ) / 128) ≤ ((2 * ((2 ^ m : ℕ) : ℝ)) ^ (128 : ℕ)) ^ ((1 : ℝ) / 128) :=
              Real.rpow_le_rpow hXpos.le h1 (by norm_num)
          _ = 2 * ((2 ^ m : ℕ) : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [hval] at hts
      refine hts.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ C₀ * (Q : ℝ) ^ 5 := by positivity
      nlinarith
    have hsplit_err : (corr q a.val X : ℝ) / X - c =
        ((∑ b ∈ B_odd, ∑ k ∈ (Finset.Icc 1 ((X + 1) / 2)).filter (fun k => k % Q = b % Q),
            (r2 k * r2 (((2 * k : ℤ) + (-1)).toNat) : ℝ)) / X - ∑ b ∈ B_odd, mainCoeff 2 (-1) Q b) +
        ((∑ v ∈ Finset.Ico 2 m, ∑ b ∈ B_even v,
            ∑ k ∈ (Finset.Icc 1 (X / 2 ^ v)).filter (fun k => k % Q = b % Q),
              (r2 k * r2 (((2 ^ v * k : ℤ) + 1).toNat) : ℝ)) / X - ∑ v ∈ Finset.Ico 2 m, termEven v) +
        (∑ v ∈ Finset.Ico 2 m, termEven v - ∑' v : ℕ, termEven v) +
        (∑ n ∈ S.filter (fun n => n % 2 = 0 ∧ 2 ^ m ∣ n), (r2 n * r2 (n + 1) : ℝ)) / X := by
      rw [hcorr_split]; dsimp [c]; ring
    have hX256_128 : (X : ℝ) ^ ((1 : ℝ) / 256) ≤ (X : ℝ) ^ ((1 : ℝ) / 128) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    have hX256_64 : (X : ℝ) ^ ((1 : ℝ) / 256) ≤ (X : ℝ) ^ ((1 : ℝ) / 64) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    have hlog35 : (1 + Real.log (X : ℝ)) ^ 3 ≤ (1 + Real.log (X : ℝ)) ^ 5 := pow_le_pow_right₀ hlogX (by norm_num)
    have hlog45 : (1 + Real.log (X : ℝ)) ^ 4 ≤ (1 + Real.log (X : ℝ)) ^ 5 := pow_le_pow_right₀ hlogX (by norm_num)
    have hlog05 : (1 : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ 5 := one_le_pow₀ hlogX
    have he1 : C_pair * (Q : ℝ) ^ 5 * (1 + Real.log X) ^ 4 / (X : ℝ) ^ ((1 : ℝ) / 64) ≤
        C_pair * (Q : ℝ) ^ 5 * (1 + Real.log X) ^ 5 / (X : ℝ) ^ ((1 : ℝ) / 256) := by gcongr
    have he2 : 2 * C_pair * (Q : ℝ) ^ 5 * (1 + Real.log X) ^ 5 / (X : ℝ) ^ ((1 : ℝ) / 64) ≤
        2 * C_pair * (Q : ℝ) ^ 5 * (1 + Real.log X) ^ 5 / (X : ℝ) ^ ((1 : ℝ) / 256) := by gcongr
    have he3 : 128 * (1 + Real.log X) ^ 3 / (X : ℝ) ^ ((1 : ℝ) / 256) ≤
        128 * (1 + Real.log X) ^ 5 / (X : ℝ) ^ ((1 : ℝ) / 256) := by gcongr
    have he4 : 4 * C₀ * (Q : ℝ) ^ 5 / (X : ℝ) ^ ((1 : ℝ) / 128) ≤
        4 * C₀ * (Q : ℝ) ^ 5 * (1 + Real.log X) ^ 5 / (X : ℝ) ^ ((1 : ℝ) / 256) := by
      calc _ = 4 * C₀ * (Q : ℝ) ^ 5 * 1 / (X : ℝ) ^ ((1 : ℝ) / 128) := by ring
        _ ≤ _ := by gcongr
    have htail_nn : 0 ≤ (∑ n ∈ S.filter (fun n => n % 2 = 0 ∧ 2 ^ m ∣ n), (r2 n * r2 (n + 1) : ℝ)) / X :=
      div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) hXpos.le
    have hcomb : |(corr q a.val X : ℝ) / X - c| ≤
        (3 * C_pair * (Q : ℝ) ^ 5 + 128 + 4 * C₀ * (Q : ℝ) ^ 5) *
          ((1 + Real.log X) ^ 5 / (X : ℝ) ^ ((1 : ℝ) / 256)) := by
      rw [hsplit_err]
      set e1 := (∑ b ∈ B_odd, ∑ k ∈ (Finset.Icc 1 ((X + 1) / 2)).filter (fun k => k % Q = b % Q),
            (r2 k * r2 (((2 * k : ℤ) + (-1)).toNat) : ℝ)) / X - ∑ b ∈ B_odd, mainCoeff 2 (-1) Q b
      set e2 := (∑ v ∈ Finset.Ico 2 m, ∑ b ∈ B_even v,
            ∑ k ∈ (Finset.Icc 1 (X / 2 ^ v)).filter (fun k => k % Q = b % Q),
              (r2 k * r2 (((2 ^ v * k : ℤ) + 1).toNat) : ℝ)) / X - ∑ v ∈ Finset.Ico 2 m, termEven v
      set e3 := ∑ v ∈ Finset.Ico 2 m, termEven v - ∑' v : ℕ, termEven v
      set e4 := (∑ n ∈ S.filter (fun n => n % 2 = 0 ∧ 2 ^ m ∣ n), (r2 n * r2 (n + 1) : ℝ)) / X
      have ht1 := abs_add_le (e1 + e2 + e3) e4
      have ht2 := abs_add_le (e1 + e2) e3
      have ht3 := abs_add_le e1 e2
      rw [abs_of_nonneg htail_nn] at ht1
      have hrhs : (3 * C_pair * (Q : ℝ) ^ 5 + 128 + 4 * C₀ * (Q : ℝ) ^ 5) *
          ((1 + Real.log X) ^ 5 / (X : ℝ) ^ ((1 : ℝ) / 256)) =
          C_pair * (Q : ℝ) ^ 5 * (1 + Real.log X) ^ 5 / (X : ℝ) ^ ((1 : ℝ) / 256) +
          2 * C_pair * (Q : ℝ) ^ 5 * (1 + Real.log X) ^ 5 / (X : ℝ) ^ ((1 : ℝ) / 256) +
          4 * C₀ * (Q : ℝ) ^ 5 * (1 + Real.log X) ^ 5 / (X : ℝ) ^ ((1 : ℝ) / 256) +
          128 * (1 + Real.log X) ^ 5 / (X : ℝ) ^ ((1 : ℝ) / 256) := by ring
      linarith
    have hlog5 : (1 + Real.log (X : ℝ)) ^ 5 ≤ (2560 : ℝ) ^ 5 * (X : ℝ) ^ ((1 : ℝ) / 512) := by
      have h1 := one_add_log_le_mul_rpow 2560 (by norm_num) X hX1
      norm_num at h1
      calc (1 + Real.log (X : ℝ)) ^ 5 ≤ (2560 * (X : ℝ) ^ ((1 : ℝ) / 2560)) ^ 5 :=
            pow_le_pow_left₀ (by linarith) h1 5
        _ = (2560 : ℝ) ^ 5 * ((X : ℝ) ^ ((1 : ℝ) / 2560)) ^ (5 : ℕ) := by rw [mul_pow]
        _ = (2560 : ℝ) ^ 5 * (X : ℝ) ^ ((1 : ℝ) / 512) := by
            rw [← Real.rpow_natCast ((X : ℝ) ^ _), ← Real.rpow_mul hXpos.le]; norm_num
    have hdiv512 : (1 + Real.log (X : ℝ)) ^ 5 / (X : ℝ) ^ ((1 : ℝ) / 256) ≤
        (2560 : ℝ) ^ 5 * (X : ℝ) ^ (-(1 : ℝ) / 512) := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hXpos _)]
      calc (1 + Real.log (X : ℝ)) ^ 5 ≤ (2560 : ℝ) ^ 5 * (X : ℝ) ^ ((1 : ℝ) / 512) := hlog5
        _ = (2560 : ℝ) ^ 5 * ((X : ℝ) ^ (-(1 : ℝ) / 512) * (X : ℝ) ^ ((1 : ℝ) / 256)) := by
            rw [← Real.rpow_add hXpos]; norm_num
        _ = _ := by ring
    calc |(corr q a.val X : ℝ) / X - c|
        ≤ (3 * C_pair * (Q : ℝ) ^ 5 + 128 + 4 * C₀ * (Q : ℝ) ^ 5) *
            ((2560 : ℝ) ^ 5 * (X : ℝ) ^ (-(1 : ℝ) / 512)) :=
          hcomb.trans (mul_le_mul_of_nonneg_left hdiv512 (by positivity))
      _ = C_tot * (X : ℝ) ^ (-(1 : ℝ) / 512) := by dsimp [C_tot]; ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have htend : Tendsto (fun X : ℕ => C_tot * (X : ℝ) ^ (-(1 : ℝ) / 512)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ (-(1 : ℝ) / 512)) atTop (𝓝 0) := by
      rw [show (-(1 : ℝ) / 512) = -((1 : ℝ) / 512) by ring]
      exact tendsto_rpow_neg_atTop (by norm_num)
    simpa using (h1.comp tendsto_natCast_atTop_atTop).const_mul C_tot
  refine squeeze_zero_norm' ?_ htend
  filter_upwards [eventually_ge_atTop (2 ^ 256)] with X hX
  simpa [Real.norm_eq_abs] using hbound X hX

end M4

end MO470358

theorem OMA.solution : type_of% @OMA.S_mo_470358.main :=
  MO470358.M4.shifted_conv_tendsto
    MO470358.M3.mainCoeff 64 64 4096
    (by norm_num) (by norm_num) (by norm_num)
    MO470358.M2.rect_signed_bound
    MO470358.M2.rect_unsigned_bound
    MO470358.M1.sum_tau_le
    MO470358.M1.r2_hyperbola
    MO470358.M1.r2_le_four_mul_tau
    MO470358.M1.tau_le_const_rpow
    MO470358.M1.r2_two_pow_mul
    MO470358.M1.r2_eq_zero_of_mod_four_eq_three
    MO470358.M3.regionI_eval
    MO470358.M3.abs_mainCoeff_le
