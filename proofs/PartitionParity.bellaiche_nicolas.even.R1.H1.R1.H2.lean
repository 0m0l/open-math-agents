import OMAReductions.R_PartitionParity_bellaiche_nicolas_even_R1_H1_R1

-- Step PartitionParity.bellaiche_nicolas.even.R1.H1.R1.H2: hypothesis H2 of reduction PartitionParity.bellaiche_nicolas.even.R1.H1.R1
-- Credit: @deepqntm

/-!
# Even partition numbers: the large range of Bellaiche and Nicolas

For `x` with `log log x ≥ 16.2` we prove the stronger bound

  `0.408 * 0.335 * sqrt x * log log x ≤ A(x)`, with `A(x)` the number of `n ≤ x` with `p(n)` even,

without the correction factor `1 - 39.5 / ((1 - 0.335) * (log (8 x)) ^ (...))`, which is at most one.

## Strategy (Bellaiche and Nicolas, Parite des coefficients de formes modulaires, Section 6)

Let `D = sum of q^(n^2)` over odd `n` be the discriminant modulo 2, `t ≥ 1`, `k = (4^t - 1)/3`.

1. Modulo 2 one has `D^k = q^k * (P * E(q^(4^t)))(q^8)`, with `P` the partition series and `E` the
   Euler pentagonal series. Hence the coefficient of `D^k` at `8 n + k` is the parity of the number
   of generalized pentagonal `w` with `4^t w ≤ n` and `p(n - 4^t w)` odd.
2. Double counting over the `n ≤ x` with an odd number of such `w` (two thirds of all `n`) gives
   `2^t (2x/3 - (7/3) 2^t s - W) ≤ A(x) (2 s + 2^(t+1))` with `s = sqrt (2x/3)`, `A(x)` the number of
   even partition values up to `x` and `W` the number of nonzero coefficients of `D^k` up to
   `8 x + k`. This is the sharp form, constant `1 / sqrt 6`, of inequality (6.9).
3. Nicolas and Serre: a nonzero coefficient of `D^k` at `n` forces `n` odd with at most
   `(3 * 2^(t-1) - 3) / 2` primes dividing `n` exactly once.
4. Rankin's method with an explicit mean value bound: the number of odd `n ≤ N` with at most `h`
   primes dividing exactly once is at most
   `y^(-h) (N / log N) ((y log 4 + 1/e) exp (y (log log N + 2.87) + 1/2) + 12)` for `0 < y ≤ 1`.
   The proof uses the logarithm trick, Chebyshev's bound `theta x ≤ x log 4`, an elementary
   upper bound of Mertens type `sum of 1/p ≤ log log N + 3.37` and an Euler product.
5. The parameters: `t = 3` for `log log x ≤ 23.5`, `t = 4` up to `47`, and `2^t` between
   `(16/47) log log x` and `(32/47) log log x` beyond, with `y = 1/4, 9/25, 1/2`.

## Sources of the reused parts

* `section BNpart` (namespace `BN`): the Hecke operators on level one forms, the level 3 and 5
  modular equations modulo 2, the Nicolas-Serre weight and the nilpotency of the `T_p` are taken
  from the proof of `PartitionParity.bellaiche_nicolas.even.R2.H2` by the GitHub user yyymess
  (pull request 144802 of lefttosolve2/open-math-agents, open at the time of writing; that proof
  adapts the `q`-expansion of the discriminant from the merged proof of
  `RamanujanTau.ramanujan_petersson.R1.H1`). Changes made here: the lemmas `mod9`, `s5_s5`,
  `s9_s9`, `dn_up`, `up_dn`, `dn_mem` are reproved through explicit case descriptions so that no
  heartbeat option is needed, and the counting part of that proof (Turan's inequality) is not used.
* The enumeration `pentNat` of the generalized pentagonal numbers, the coefficient extraction
  `coeff_conv` and the block structure of the double counting follow the merged proof of
  `PartitionParity.bellaiche_nicolas.even.R2.H1` (GitHub user ignacio-rocco), with the constant
  made sharp.
* `PS_mul_E1` is the inverse series lemma of the merged proof of `PartitionParity.kolberg`
  (GitHub user LordMike).
-/

section BNpart

open Finset Filter
open scoped Topology

namespace BN
section hecke
open UpperHalfPlane ModularForm
open scoped MatrixGroups Manifold

/-- `e(w)`. -/
noncomputable def ee (w : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * w)

lemma hasSum_congr' {f g : ℕ → ℂ} {a : ℂ} (h : HasSum f a) (e : ∀ n, f n = g n) : HasSum g a :=
  (funext e : f = g) ▸ h

lemma ee_add (a b : ℂ) : ee (a + b) = ee a * ee b := by
  unfold ee; rw [← Complex.exp_add]; ring_nf

lemma ee_nat_mul (n : ℕ) (a : ℂ) : ee (n * a) = ee a ^ n := by
  unfold ee; rw [← Complex.exp_nat_mul]; ring_nf

lemma ee_qParam (z : ℂ) : Function.Periodic.qParam 1 z = ee z := by
  unfold ee Function.Periodic.qParam; simp

lemma F_eq {k : ℤ} (f : ModularForm 𝒮ℒ k) (w : ℂ) (hw : 0 < w.im) :
    (f ∘ ofComplex) w = f ⟨w, hw⟩ := by
  simp [ofComplex_apply_of_im_pos hw]

lemma F_smul {K : ℕ} (f : ModularForm 𝒮ℒ (K : ℤ)) (a b c d : ℤ) (hdet : a * d - b * c = 1)
    (w : ℂ) (hw : 0 < w.im) (w' : ℂ) (hw' : w' = (a * w + b) / (c * w + d)) :
    (f ∘ ofComplex) w' = (c * w + d) ^ K * (f ∘ ofComplex) w := by
  let γ : SL(2, ℤ) := ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact hdet⟩
  have hγ : (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨γ, rfl⟩
  have h := SlashInvariantForm.slash_action_eqn' f hγ ⟨w, hw⟩
  have hc : ((((γ : GL (Fin 2) ℝ) • (⟨w, hw⟩ : ℍ)) : ℍ) : ℂ) = w' := by
    rw [hw']
    refine (UpperHalfPlane.coe_specialLinearGroup_apply γ ⟨w, hw⟩).trans ?_
    simp [γ]
  have him : 0 < w'.im := by
    rw [← hc]; exact UpperHalfPlane.im_pos _
  have e : (⟨w', him⟩ : ℍ) = (γ : GL (Fin 2) ℝ) • (⟨w, hw⟩ : ℍ) := by
    ext1; exact hc.symm
  rw [F_eq f w hw, F_eq f w' him, e, h, zpow_natCast]
  have e10 : (((γ : GL (Fin 2) ℝ) 1 0 : ℝ) : ℂ) = c := by
    have : ((γ : GL (Fin 2) ℝ) 1 0 : ℝ) = ((c : ℤ) : ℝ) := rfl
    rw [this]; simp
  have e11 : (((γ : GL (Fin 2) ℝ) 1 1 : ℝ) : ℂ) = d := by
    have : ((γ : GL (Fin 2) ℝ) 1 1 : ℝ) = ((d : ℤ) : ℝ) := rfl
    rw [this]; simp
  rw [e10, e11]

lemma F_hasSum {k : ℤ} (f : ModularForm 𝒮ℒ k) (w : ℂ) (hw : 0 < w.im) :
    HasSum (fun m : ℕ => (qExpansion 1 f).coeff m * ee w ^ m) ((f ∘ ofComplex) w) := by
  have := ModularForm.hasSum_qExpansion (f := f) (h := 1) one_pos one_mem_strictPeriods_SL ⟨w, hw⟩
  rw [F_eq f w hw]
  simpa [ee_qParam] using this

lemma F_diff {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    DifferentiableOn ℂ (f ∘ ofComplex) {z : ℂ | 0 < z.im} :=
  UpperHalfPlane.mdifferentiable_iff.1 f.holo'

/-- The Hecke operator on functions. -/
noncomputable def heckeFun {k : ℤ} (f : ModularForm 𝒮ℒ k) (K p : ℕ) (z : ℂ) : ℂ :=
  (p : ℂ) ^ (K - 1) * (f ∘ ofComplex) (p * z) +
    (p : ℂ)⁻¹ * ∑ b ∈ range p, (f ∘ ofComplex) ((z + b) / p)

lemma im_mul {p : ℕ} (hp : 0 < p) {z : ℂ} (hz : 0 < z.im) : 0 < ((p : ℂ) * z).im := by
  have : (0 : ℝ) < p := by exact_mod_cast hp
  simpa using mul_pos this hz

lemma im_div {p : ℕ} (hp : 0 < p) {z : ℂ} (hz : 0 < z.im) (b : ℕ) :
    0 < ((z + b) / (p : ℂ)).im := by
  have : (0 : ℝ) < p := by exact_mod_cast hp
  rw [Complex.div_natCast_im]
  simpa using div_pos hz this

/-- `∑_b e(n b / p)` is `p` or `0`. -/
lemma sum_roots {p : ℕ} (hp : 0 < p) (n : ℕ) :
    ∑ b ∈ range p, ee ((b : ℂ) / p) ^ n = if p ∣ n then (p : ℂ) else 0 := by
  have hζ : IsPrimitiveRoot (ee (1 / p)) p := by
    have := Complex.isPrimitiveRoot_exp p hp.ne'
    unfold ee
    rwa [mul_one_div]
  have e : ∀ b ∈ range p, ee ((b : ℂ) / p) ^ n = (ee (1 / p) ^ n) ^ b := by
    intro b _
    have : ee ((b : ℂ) / p) = ee (1 / p) ^ b := by
      rw [← ee_nat_mul]; congr 1; ring
    rw [this, ← pow_mul, ← pow_mul, mul_comm]
  rw [sum_congr rfl e]
  split_ifs with h
  · rw [(hζ.pow_eq_one_iff_dvd n).2 h]; simp
  · have h1 : ee (1 / p) ^ n ≠ 1 := fun h' => h ((hζ.pow_eq_one_iff_dvd n).1 h')
    rw [geom_sum_eq h1, ← pow_mul, mul_comm n p, pow_mul, hζ.pow_eq_one]
    simp

lemma hecke_hasSum {k : ℤ} (f : ModularForm 𝒮ℒ k) (K p : ℕ) (hp : 0 < p) (z : ℂ) (hz : 0 < z.im) :
    HasSum (fun n : ℕ => ((qExpansion 1 f).coeff (p * n) +
      (p : ℂ) ^ (K - 1) * (if p ∣ n then (qExpansion 1 f).coeff (n / p) else 0)) * ee z ^ n)
      (heckeFun f K p z) := by
  set a : ℕ → ℂ := fun n => (qExpansion 1 f).coeff n with ha
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hinj : Function.Injective fun n : ℕ => p * n := fun x y h => Nat.eq_of_mul_eq_mul_left hp h
  -- V part
  have hV : HasSum (fun n : ℕ => (if p ∣ n then a (n / p) else 0) * ee z ^ n)
      ((f ∘ ofComplex) (p * z)) := by
    have h := F_hasSum f (p * z) (im_mul hp hz)
    rw [← hinj.hasSum_iff]
    · convert h using 1
      funext n
      simp only [Function.comp]
      rw [if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp, ee_nat_mul, ← pow_mul]
    · intro n hn
      rw [if_neg, zero_mul]
      rintro ⟨m, rfl⟩
      exact hn ⟨m, rfl⟩
  -- U part
  have hU : HasSum (fun n : ℕ => a (p * n) * ee z ^ n)
      ((p : ℂ)⁻¹ * ∑ b ∈ range p, (f ∘ ofComplex) ((z + b) / p)) := by
    have h : HasSum (fun n : ℕ => ∑ b ∈ range p, a n * ee ((z + b) / p) ^ n)
        (∑ b ∈ range p, (f ∘ ofComplex) ((z + b) / p)) :=
      hasSum_sum fun b _ => F_hasSum f _ (im_div hp hz b)
    have h2 := h.mul_left (p : ℂ)⁻¹
    have e : (fun n : ℕ => (p : ℂ)⁻¹ * ∑ b ∈ range p, a n * ee ((z + b) / p) ^ n) =
        fun n : ℕ => if p ∣ n then a n * ee (z / p) ^ n else 0 := by
      funext n
      have e1 : ∀ b ∈ range p, a n * ee ((z + b) / p) ^ n =
          a n * ee (z / p) ^ n * ee ((b : ℂ) / p) ^ n := by
        intro b _
        rw [add_div, ee_add, mul_pow]; ring
      rw [sum_congr rfl e1, ← mul_sum, sum_roots hp]
      split_ifs
      · field_simp
      · simp
    rw [e, ← hinj.hasSum_iff] at h2
    · refine hasSum_congr' h2 fun n => ?_
      simp only [Function.comp]
      rw [if_pos (dvd_mul_right _ _), pow_mul, ← ee_nat_mul, mul_div_cancel₀ _ hp0]
    · intro n hn
      rw [if_neg]
      rintro ⟨m, rfl⟩
      exact hn ⟨m, rfl⟩
  have h := (hV.mul_left ((p : ℂ) ^ (K - 1))).add hU
  refine hasSum_congr' h fun n => ?_
  simp only [ha]
  ring

lemma hecke_T {K : ℕ} (f : ModularForm 𝒮ℒ (K : ℤ)) (p : ℕ) (hp : 0 < p) (z : ℂ) (hz : 0 < z.im) :
    heckeFun f K p (z + 1) = heckeFun f K p z := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have per : ∀ (w : ℂ) (_ : 0 < w.im) (m : ℤ), (f ∘ ofComplex) (w + m) = (f ∘ ofComplex) w := by
    intro w hw m
    rw [F_smul f 1 m 0 1 (by ring) w hw (w + m) (by simp)]
    simp
  unfold heckeFun
  congr 2
  · have := per (p * z) (im_mul hp hz) p
    rw [← this]; congr 1; push_cast; ring
  · have key : ∀ b : ℕ, (f ∘ ofComplex) ((z + 1 + b) / p) =
        (f ∘ ofComplex) ((z + ((b + 1 : ℕ) : ℂ)) / p) := by
      intro b; congr 1; push_cast; ring
    rw [sum_congr rfl fun b _ => key b]
    have h1 := sum_range_succ (fun b : ℕ => (f ∘ ofComplex) ((z + (b : ℂ)) / p)) p
    have h2 := sum_range_succ' (fun b : ℕ => (f ∘ ofComplex) ((z + (b : ℂ)) / p)) p
    have h3 : (f ∘ ofComplex) ((z + (p : ℂ)) / p) = (f ∘ ofComplex) ((z + ((0 : ℕ) : ℂ)) / p) := by
      have := per ((z + ((0 : ℕ) : ℂ)) / p) (im_div hp hz 0) 1
      rw [← this]; congr 1; push_cast; field_simp; ring
    rw [h1, h3] at h2
    exact (add_right_cancel h2).symm

lemma hecke_S {K : ℕ} (hK : 1 ≤ K) (f : ModularForm 𝒮ℒ (K : ℤ)) (p : ℕ) (hp : p.Prime) (z : ℂ)
    (hz : 0 < z.im) :
    heckeFun f K p (-z)⁻¹ = z ^ K * heckeFun f K p z := by
  have hpos := hp.pos
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hfact : Fact p.Prime := ⟨hp⟩
  have hinvz : (-z)⁻¹ = -1 / z := by rw [inv_neg, neg_div, one_div]
  -- the two exceptional terms
  have hA : (f ∘ ofComplex) (p * (-z)⁻¹) =
      ((z + ((0 : ℕ) : ℂ)) / p) ^ K * (f ∘ ofComplex) ((z + ((0 : ℕ) : ℂ)) / p) := by
    have := F_smul f 0 (-1) 1 0 (by ring) _ (im_div hpos hz 0) (p * (-z)⁻¹) (by
      rw [hinvz]; push_cast; simp only [zero_mul, zero_add, one_mul, add_zero]; field_simp)
    rw [this]; push_cast; ring_nf
  have hB : (f ∘ ofComplex) (((-z)⁻¹ + ((0 : ℕ) : ℂ)) / p) =
      (p * z) ^ K * (f ∘ ofComplex) (p * z) := by
    have := F_smul f 0 (-1) 1 0 (by ring) _ (im_mul hpos hz) (((-z)⁻¹ + ((0 : ℕ) : ℂ)) / p) (by
      rw [hinvz]; push_cast; simp only [zero_mul, zero_add, one_mul, add_zero]; field_simp)
    rw [this]; push_cast; ring_nf
  -- the remaining terms are permuted by b ↦ -1/b
  have hC : ∑ b ∈ range p \ {0}, (f ∘ ofComplex) (((-z)⁻¹ + (b : ℂ)) / p) =
      z ^ K * ∑ b ∈ range p \ {0}, (f ∘ ofComplex) ((z + (b : ℂ)) / p) := by
    rw [mul_sum]
    let σ : ℕ → ℕ := fun b => ((-(b : ZMod p)⁻¹).val)
    have hne : ∀ b ∈ range p \ {0}, (b : ZMod p) ≠ 0 := by
      intro b hb
      simp only [Finset.mem_sdiff, mem_range, mem_singleton] at hb
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => hb.2 (Nat.eq_zero_of_dvd_of_lt h hb.1)
    have hσmem : ∀ b ∈ range p \ {0}, σ b ∈ range p \ {0} := by
      intro b hb
      simp only [Finset.mem_sdiff, mem_range, mem_singleton]
      refine ⟨ZMod.val_lt _, ?_⟩
      rw [ZMod.val_eq_zero]
      simpa using hne b hb
    have hσσ : ∀ b ∈ range p \ {0}, σ (σ b) = b := by
      intro b hb
      simp only [σ]
      rw [ZMod.natCast_zmod_val]
      have : (-(-(b : ZMod p)⁻¹)⁻¹) = (b : ZMod p) := by rw [inv_neg, neg_neg, inv_inv]
      rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt]
      simp only [Finset.mem_sdiff, mem_range] at hb; exact hb.1
    refine sum_bij' (fun b _ => σ b) (fun b _ => σ b) hσmem hσmem hσσ hσσ ?_
    intro b hb
    have hd : (p : ℤ) ∣ (b : ℤ) * (σ b : ℤ) + 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simp only [σ]
      rw [ZMod.natCast_zmod_val, mul_neg, mul_inv_cancel₀ (hne b hb)]
      ring
    obtain ⟨c, hc⟩ := hd
    have hcC : (b : ℂ) * (σ b : ℂ) + 1 = p * c := by exact_mod_cast hc
    have := F_smul f (b : ℤ) (-c) (p : ℤ) (-(σ b : ℤ)) (by linear_combination -hc) _
      (im_div hpos hz (σ b)) (((-z)⁻¹ + (b : ℂ)) / p) (by
        push_cast
        have e1 : (p : ℂ) * ((z + (σ b : ℂ)) / p) + -(σ b : ℂ) = z := by field_simp; ring
        rw [e1, hinvz]
        field_simp
        linear_combination (-1 : ℂ) * hcC)
    rw [this]
    congr 2
    push_cast
    field_simp
    ring
  have hsplit : ∀ w : ℂ, ∑ b ∈ range p, (f ∘ ofComplex) ((w + (b : ℂ)) / p) =
      ∑ b ∈ range p \ {0}, (f ∘ ofComplex) ((w + (b : ℂ)) / p) +
        (f ∘ ofComplex) ((w + ((0 : ℕ) : ℂ)) / p) := by
    intro w
    rw [← sum_sdiff (singleton_subset_iff.2 (mem_range.2 hpos)), sum_singleton]
  unfold heckeFun
  rw [hsplit, hsplit, hA, hB, hC]
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  generalize (f ∘ ofComplex) ((z + ((0 : ℕ) : ℂ)) / p) = A
  generalize (f ∘ ofComplex) (p * z) = B
  generalize ∑ b ∈ range p \ {0}, (f ∘ ofComplex) ((z + (b : ℂ)) / p) = C
  simp only [Nat.cast_zero, add_zero, div_pow, mul_pow, pow_succ]
  field_simp
  ring

lemma entry (γ : SL(2, ℤ)) (i j : Fin 2) : ((γ : GL (Fin 2) ℝ) i j : ℝ) = ((γ i j : ℤ) : ℝ) := rfl

lemma denom_T (z : ℍ) : denom (ModularGroup.T : GL (Fin 2) ℝ) z = 1 := by
  rw [denom, entry, entry]; simp [ModularGroup.T]

lemma denom_S' (z : ℍ) : denom (ModularGroup.S : GL (Fin 2) ℝ) z = z := by
  rw [denom, entry, entry]; simp [ModularGroup.S]

/-- `T_p` on level one forms. -/
lemma exists_hecke {K : ℕ} (hK : 1 ≤ K) (f : ModularForm 𝒮ℒ (K : ℤ)) (p : ℕ) (hp : p.Prime) :
    ∃ g : ModularForm 𝒮ℒ (K : ℤ), ∀ n, (qExpansion 1 g).coeff n =
      (qExpansion 1 f).coeff (p * n) +
      (p : ℂ) ^ (K - 1) * (if p ∣ n then (qExpansion 1 f).coeff (n / p) else 0) := by
  have hpos := hp.pos
  let g0 : ℍ → ℂ := fun z => heckeFun f K p z
  have hsum : ∀ τ : ℍ, HasSum (fun m : ℕ => ((qExpansion 1 f).coeff (p * m) +
      (p : ℂ) ^ (K - 1) * (if p ∣ m then (qExpansion 1 f).coeff (m / p) else 0)) •
        Function.Periodic.qParam 1 τ ^ m) (g0 τ) := by
    intro τ
    simp only [smul_eq_mul, ee_qParam]
    exact hecke_hasSum f K p hpos τ τ.im_pos
  have hT : g0 ∣[(K : ℤ)] ModularGroup.T = g0 := by
    ext z
    rw [SL_slash_apply, denom_T, modular_T_smul]
    have := hecke_T f p hpos z z.im_pos
    simp only [g0]
    rw [← this]
    simp [add_comm]
  have hS : g0 ∣[(K : ℤ)] ModularGroup.S = g0 := by
    ext z
    rw [SL_slash_apply, UpperHalfPlane.modular_S_smul]
    have := hecke_S hK f p hp z z.im_pos
    have hz0 : (z : ℂ) ≠ 0 := z.ne_zero
    simp only [g0]
    rw [this]
    rw [denom_S', zpow_neg, zpow_natCast]
    field_simp
  have hinv := SlashInvariantForm.slash_action_generators_SL2Z hS hT
  have h1 : ∀ A ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)), g0 ∣[(K : ℤ)] A = g0 := by
    rintro A ⟨A, rfl⟩
    exact hinv A
  have h2 : MDiff g0 := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    have hd : DifferentiableOn ℂ (fun z => heckeFun f K p z) {z : ℂ | 0 < z.im} := by
      unfold heckeFun
      refine DifferentiableOn.add ?_ ?_
      · refine DifferentiableOn.const_mul ?_ _
        exact (F_diff f).comp (by fun_prop) fun z hz => im_mul hpos hz
      · refine DifferentiableOn.const_mul ?_ _
        refine DifferentiableOn.fun_sum fun b _ => ?_
        exact (F_diff f).comp (by fun_prop) fun z hz => im_div hpos hz b
    refine hd.congr fun z hz => ?_
    simp [g0, ofComplex_apply_of_im_pos hz]
  have h3 : ∀ {c : OnePoint ℝ}, IsCusp c (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)) →
      c.IsBoundedAt g0 (K : ℤ) := by
    intro c hc
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    have := hinv γ
    change IsBoundedAtImInfty (g0 ∣[(K : ℤ)] γ)
    rw [this]
    exact isBoundedAtImInfty_of_hasSum_qExpansion one_pos hsum
  let g : ModularForm 𝒮ℒ (K : ℤ) :=
    { toFun := g0, slash_action_eq' := h1, holo' := h2, bdd_at_cusps' := h3 }
  exact ⟨g, fun n => (ModularFormClass.qExpansion_coeff_unique (f := g) one_pos
    one_mem_strictPeriods_SL hsum n).symm⟩

end hecke
end BN

namespace BN
section integral
open UpperHalfPlane ModularForm
open scoped MatrixGroups

/-- `φ` has the integral `q`-expansion `a`. -/
def IntQ (φ : ℍ → ℂ) (a : PowerSeries ℤ) : Prop :=
  qExpansion 1 φ = a.map (Int.castRingHom ℂ)

/-- Reduction mod 2. -/
noncomputable def red : PowerSeries ℤ →+* PowerSeries (ZMod 2) :=
  PowerSeries.map (Int.castRingHom (ZMod 2))

lemma red_coeff (a : PowerSeries ℤ) (n : ℕ) : (red a).coeff n = (a.coeff n : ZMod 2) := by
  simp [red]

/-- Integral `E₄`. -/
noncomputable def e4 : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 n : ℤ)

lemma E4_int : IntQ E₄ e4 := by
  unfold IntQ
  ext n
  rw [EisensteinSeries.E_qExpansion_coeff (by norm_num : 3 ≤ 4) (by decide) n]
  simp only [e4, PowerSeries.coeff_map, PowerSeries.coeff_mk]
  have hb : (bernoulli 4 : ℚ) = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num)]
    exact bernoulli'_four
  split_ifs with h
  · simp
  · rw [hb]
    push_cast
    norm_num

lemma e4_red : red e4 = 1 := by
  ext n
  rw [red_coeff, e4, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  split_ifs with h
  · simp
  · push_cast
    have : (240 : ZMod 2) = 0 := by decide
    rw [this, zero_mul]

lemma IntQ.mul {k l : ℤ} {f : ModularForm 𝒮ℒ k} {g : ModularForm 𝒮ℒ l} {a b : PowerSeries ℤ}
    (hf : IntQ f a) (hg : IntQ g b) : IntQ (f.mul g) (a * b) := by
  unfold IntQ at *
  rw [ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL, hf, hg, map_mul]

lemma IntQ.one : IntQ (1 : ModularForm 𝒮ℒ 0) 1 := by
  unfold IntQ
  rw [map_one]
  exact ModularForm.qExpansion_one

/-- Powers, in weight `12 k`. -/
lemma exists_pow (f : ModularForm 𝒮ℒ 12) (a : PowerSeries ℤ) (hf : IntQ f a) (k : ℕ) :
    ∃ g : ModularForm 𝒮ℒ ((12 * k : ℕ) : ℤ), IntQ g (a ^ k) := by
  induction k with
  | zero =>
    refine ⟨(1 : ModularForm 𝒮ℒ 0).mcast (by simp), ?_⟩
    rw [pow_zero]
    exact IntQ.one
  | succ k ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨(g.mul f).mcast (by push_cast; ring), ?_⟩
    rw [pow_succ]
    exact hg.mul hf

lemma exists_E4cube : ∃ f : ModularForm 𝒮ℒ 12, IntQ f (e4 ^ 3) := by
  refine ⟨((E₄.mul E₄).mul E₄).mcast (by norm_num), ?_⟩
  have := (E4_int.mul E4_int).mul E4_int
  rw [show e4 ^ 3 = e4 * e4 * e4 by ring]
  exact this

end integral
end BN

namespace BN
section theta
open PowerSeries
open scoped Classical

/-- `∑_{P u} q^(w u²)` mod 2. -/
noncomputable def th (P : ℕ → Prop) (w : ℕ) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => if ∃ u, P u ∧ w * u ^ 2 = n then 1 else 0

/-- The pairs counted by a product of two thetas. -/
noncomputable def prs (P Q : ℕ → Prop) (w w' n : ℕ) : Finset (ℕ × ℕ) :=
  ((range (n + 1)) ×ˢ range (n + 1)).filter fun z => P z.1 ∧ Q z.2 ∧ w * z.1 ^ 2 + w' * z.2 ^ 2 = n

lemma mem_prs {P Q : ℕ → Prop} {w w' n : ℕ} (hw : 0 < w) (hw' : 0 < w') {z : ℕ × ℕ} :
    z ∈ prs P Q w w' n ↔ P z.1 ∧ Q z.2 ∧ w * z.1 ^ 2 + w' * z.2 ^ 2 = n := by
  simp only [prs, mem_filter, mem_product, mem_range, and_iff_right_iff_imp]
  rintro ⟨_, _, h⟩
  have h1 : z.1 ≤ w * z.1 ^ 2 := by
    calc z.1 ≤ z.1 ^ 2 := Nat.le_self_pow (by norm_num) _
      _ ≤ w * z.1 ^ 2 := Nat.le_mul_of_pos_left _ hw
  have h2 : z.2 ≤ w' * z.2 ^ 2 := by
    calc z.2 ≤ z.2 ^ 2 := Nat.le_self_pow (by norm_num) _
      _ ≤ w' * z.2 ^ 2 := Nat.le_mul_of_pos_left _ hw'
  omega

lemma sq_inj' {w a b : ℕ} (hw : 0 < w) (h : w * a ^ 2 = w * b ^ 2) : a = b :=
  Nat.pow_left_injective (by norm_num : 2 ≠ 0) (Nat.eq_of_mul_eq_mul_left hw h)

lemma th_mul {P Q : ℕ → Prop} {w w' : ℕ} (hw : 0 < w) (hw' : 0 < w') (n : ℕ) :
    coeff n (th P w * th Q w') = ((prs P Q w w' n).card : ZMod 2) := by
  rw [coeff_mul]
  have h1 : ∀ x ∈ antidiagonal n, coeff x.1 (th P w) * coeff x.2 (th Q w') =
      if (∃ u, P u ∧ w * u ^ 2 = x.1) ∧ (∃ v, Q v ∧ w' * v ^ 2 = x.2) then 1 else 0 := by
    intro x _
    simp only [th, coeff_mk]
    by_cases a : ∃ u, P u ∧ w * u ^ 2 = x.1 <;> by_cases b : ∃ v, Q v ∧ w' * v ^ 2 = x.2 <;>
      simp [a, b]
  rw [sum_congr rfl h1, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 1
  symm
  refine card_bij (fun z _ => (w * z.1 ^ 2, w' * z.2 ^ 2)) ?_ ?_ ?_
  · intro z hz
    obtain ⟨h1, h2, h3⟩ := (mem_prs hw hw').1 hz
    rw [mem_filter, HasAntidiagonal.mem_antidiagonal]
    exact ⟨h3, ⟨_, h1, rfl⟩, ⟨_, h2, rfl⟩⟩
  · intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (sq_inj' hw h.1) (sq_inj' hw' h.2)
  · rintro ⟨i, j⟩ hx
    rw [mem_filter, HasAntidiagonal.mem_antidiagonal] at hx
    obtain ⟨h, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩ := hx
    exact ⟨(u, v), (mem_prs hw hw').2 ⟨hu, hv, h⟩, rfl⟩

/-- Parity of a finite set with an involution. -/
lemma card_invol {s : Finset (ℕ × ℕ)} (σ : ℕ × ℕ → ℕ × ℕ) (hσ : ∀ z ∈ s, σ z ∈ s)
    (hσσ : ∀ z ∈ s, σ (σ z) = z) :
    (s.card : ZMod 2) = ((s.filter fun z => σ z = z).card : ZMod 2) := by
  have h := sum_filter_add_sum_filter_not s (fun z => σ z = z) (fun _ => (1 : ZMod 2))
  have h0 : ((s.filter fun z => ¬ σ z = z).card : ZMod 2) = 0 := by
    have : ∑ z ∈ s.filter (fun z => ¬ σ z = z), (1 : ZMod 2) = 0 := by
      refine sum_involution (fun z _ => σ z) ?_ ?_ ?_ ?_
      · intros; decide
      · intro z hz _; exact (mem_filter.1 hz).2
      · intro z hz
        obtain ⟨h1, h2⟩ := mem_filter.1 hz
        rw [mem_filter]
        refine ⟨hσ z h1, fun h => h2 ?_⟩
        rw [hσσ z h1] at h; exact h.symm
      · intro z hz; exact hσσ z (mem_filter.1 hz).1
    simpa using this
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  rw [← h, h0, add_zero]

/-- The level three involution. -/
def s3 (z : ℕ × ℕ) : ℕ × ℕ :=
  if (z.1 + z.2) % 4 = 0 then ((z.1 + 3 * z.2) / 2, ((z.1 : ℤ) - z.2).natAbs / 2)
  else (((z.1 : ℤ) - 3 * z.2).natAbs / 2, (z.1 + z.2) / 2)

lemma s3_norm {u v : ℕ} (hu : u % 2 = 1) (hv : v % 2 = 1) :
    1 * (s3 (u, v)).1 ^ 2 + 3 * (s3 (u, v)).2 ^ 2 = 1 * u ^ 2 + 3 * v ^ 2 := by
  unfold s3
  zify
  split_ifs with h <;> simp only at h ⊢
  · obtain ⟨a, ha⟩ : ∃ a : ℤ, ((((u + 3 * v) / 2 : ℕ)) : ℤ) = a ∧ 2 * a = u + 3 * v :=
      ⟨_, rfl, by push_cast; omega⟩
    obtain ⟨b, hb⟩ : ∃ b : ℤ, ((((((u : ℤ) - v).natAbs / 2 : ℕ)) : ℤ) = b) ∧
      (2 * b = u - v ∨ 2 * b = v - u) := ⟨_, rfl, by omega⟩
    push_cast at ha hb ⊢
    rw [ha.1, hb.1]
    have h4 : 4 * (1 * a ^ 2 + 3 * b ^ 2) = 4 * (1 * (u : ℤ) ^ 2 + 3 * v ^ 2) := by
      have e1 : 4 * a ^ 2 = (u + 3 * v) ^ 2 := by rw [← ha.2]; ring
      have e2 : 4 * b ^ 2 = ((u : ℤ) - v) ^ 2 := by
        rcases hb.2 with h | h
        · rw [← h]; ring
        · rw [show ((u : ℤ) - v) = -(2 * b) by linarith]; ring
      linear_combination e1 + 3 * e2
    linarith
  · obtain ⟨a, ha⟩ : ∃ a : ℤ, ((((((u : ℤ) - 3 * v).natAbs / 2 : ℕ)) : ℤ) = a) ∧
      (2 * a = u - 3 * v ∨ 2 * a = 3 * v - u) := ⟨_, rfl, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b : ℤ, ((((u + v) / 2 : ℕ)) : ℤ) = b ∧ 2 * b = u + v :=
      ⟨_, rfl, by push_cast; omega⟩
    push_cast at ha hb ⊢
    rw [ha.1, hb.1]
    have h4 : 4 * (1 * a ^ 2 + 3 * b ^ 2) = 4 * (1 * (u : ℤ) ^ 2 + 3 * v ^ 2) := by
      have e2 : 4 * b ^ 2 = ((u : ℤ) + v) ^ 2 := by rw [← hb.2]; ring
      have e1 : 4 * a ^ 2 = ((u : ℤ) - 3 * v) ^ 2 := by
        rcases ha.2 with h | h
        · rw [← h]; ring
        · rw [show ((u : ℤ) - 3 * v) = -(2 * a) by linarith]; ring
      linear_combination e1 + 3 * e2
    linarith

lemma s3_odd {u v : ℕ} (hu : u % 2 = 1) (hv : v % 2 = 1) :
    (s3 (u, v)).1 % 2 = 1 ∧ (s3 (u, v)).2 % 2 = 1 := by
  unfold s3; split_ifs with h <;> simp only at h ⊢ <;> omega

lemma s3_s3 {u v : ℕ} (hu : u % 2 = 1) (hv : v % 2 = 1) : s3 (s3 (u, v)) = (u, v) := by
  unfold s3
  by_cases h : (u + v) % 4 = 0
  · simp only [if_pos h]
    split_ifs with h' <;> simp only [Prod.mk.injEq] <;> omega
  · simp only [if_neg h]
    split_ifs with h' <;> simp only [Prod.mk.injEq] <;> omega

lemma s3_fix {u v : ℕ} (hu : u % 2 = 1) (hv : v % 2 = 1) : s3 (u, v) = (u, v) ↔ u = v ∨ u = 3 * v := by
  unfold s3
  split_ifs with h <;> simp only [Prod.mk.injEq] at h ⊢ <;> omega

lemma lvl3 (P : ℕ → Prop) (hP : ∀ u v u' v', u % 2 = 1 → v % 2 = 1 →
      1 * u ^ 2 + 3 * v ^ 2 = 1 * u' ^ 2 + 3 * v' ^ 2 → P u → P u')
    (n : ℕ) :
    ((prs (fun u => u % 2 = 1 ∧ P u) (fun v => v % 2 = 1) 1 3 n).card : ZMod 2) =
      (if ∃ u, (u % 2 = 1 ∧ P u) ∧ 4 * u ^ 2 = n then 1 else 0) +
      (if ∃ v, (v % 2 = 1 ∧ P (3 * v)) ∧ 12 * v ^ 2 = n then 1 else 0) := by
  rw [card_invol s3]
  · have hset : (prs (fun u => u % 2 = 1 ∧ P u) (fun v => v % 2 = 1) 1 3 n).filter
        (fun z => s3 z = z) =
        ((range (n + 1)).filter (fun u => (u % 2 = 1 ∧ P u) ∧ 4 * u ^ 2 = n)).image (fun u => (u, u)) ∪
        ((range (n + 1)).filter (fun v => (v % 2 = 1 ∧ P (3 * v)) ∧ 12 * v ^ 2 = n)).image
          (fun v => (3 * v, v)) := by
      ext ⟨u, v⟩
      simp only [mem_filter, mem_prs one_pos three_pos, mem_union, mem_image, mem_range,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨hu, hp⟩, hv, hn⟩, hs⟩
        rcases (s3_fix hu hv).1 hs with rfl | rfl
        · exact Or.inl ⟨u, ⟨by nlinarith, ⟨hu, hp⟩, by linarith⟩, rfl, rfl⟩
        · exact Or.inr ⟨v, ⟨by nlinarith, ⟨hv, hp⟩, by linarith⟩, rfl, rfl⟩
      · rintro (⟨w, ⟨_, ⟨hw, hp⟩, hn⟩, rfl, rfl⟩ | ⟨w, ⟨_, ⟨hw, hp⟩, hn⟩, rfl, rfl⟩)
        · exact ⟨⟨⟨hw, hp⟩, hw, by linarith⟩, (s3_fix hw hw).2 (Or.inl rfl)⟩
        · have h3 : 3 * w % 2 = 1 := by omega
          exact ⟨⟨⟨h3, hp⟩, hw, by rw [← hn]; ring⟩, (s3_fix h3 hw).2 (Or.inr rfl)⟩
    rw [hset, card_union_of_disjoint]
    · rw [card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
        card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
      have one : ∀ (R : ℕ → Prop) (c : ℕ), 0 < c → (((range (n + 1)).filter
          (fun u => R u ∧ c * u ^ 2 = n)).card : ZMod 2) =
          if ∃ u, R u ∧ c * u ^ 2 = n then 1 else 0 := by
        intro R c hc
        split_ifs with h
        · obtain ⟨u, hu, hn⟩ := h
          have : (range (n + 1)).filter (fun u => R u ∧ c * u ^ 2 = n) = {u} := by
            ext x
            simp only [mem_filter, mem_range, mem_singleton]
            constructor
            · rintro ⟨_, _, hx⟩; exact sq_inj' hc (hx.trans hn.symm)
            · rintro rfl
              refine ⟨?_, hu, hn⟩
              have : x ≤ c * x ^ 2 := (Nat.le_self_pow (by norm_num) _).trans
                (Nat.le_mul_of_pos_left _ hc)
              omega
          rw [this]; simp
        · rw [filter_eq_empty_iff.2]
          · simp
          · intro u _ hu; exact h ⟨u, hu⟩
      push_cast
      refine congrArg₂ (· + ·) ?_ ?_
      · convert one (fun u => u % 2 = 1 ∧ P u) 4 (by norm_num)
      · convert one (fun v => v % 2 = 1 ∧ P (3 * v)) 12 (by norm_num)
    · rw [disjoint_left]
      rintro ⟨u, v⟩ h1 h2
      simp only [mem_image, mem_filter, Prod.mk.injEq] at h1 h2
      obtain ⟨a, ⟨_, ⟨ha, _⟩, _⟩, rfl, rfl⟩ := h1
      obtain ⟨b, _, h3, h4⟩ := h2
      omega
  · rintro ⟨u, v⟩ hz
    obtain ⟨⟨hu, hp⟩, hv, hn⟩ := (mem_prs one_pos three_pos).1 hz
    have ho := s3_odd hu hv
    have hno := s3_norm hu hv
    exact (mem_prs one_pos three_pos).2 ⟨⟨ho.1, hP _ _ _ _ hu hv hno.symm hp⟩, ho.2, by
      rw [hno]; exact hn⟩
  · rintro ⟨u, v⟩ hz
    obtain ⟨⟨hu, hp⟩, hv, hn⟩ := (mem_prs one_pos three_pos).1 hz
    exact s3_s3 hu hv

end theta
end BN

namespace BN
section theta5
open PowerSeries
open scoped Classical

/-- Odd and prime to three. -/
def Q3 (u : ℕ) : Prop := u % 2 = 1 ∧ u % 3 ≠ 0

lemma div3 {x y N : ℕ} (h : x ^ 2 + 5 * y ^ 2 = 6 * N) (hN : N % 3 ≠ 0) : x % 3 ≠ 0 ∧ y % 3 ≠ 0 := by
  obtain ⟨a, r, rfl, hr⟩ : ∃ a r, x = 3 * a + r ∧ r < 3 := ⟨x / 3, x % 3, by omega, by omega⟩
  obtain ⟨b, s, rfl, hs⟩ : ∃ b s, y = 3 * b + s ∧ s < 3 := ⟨y / 3, y % 3, by omega, by omega⟩
  have e : (3 * a + r) ^ 2 + 5 * (3 * b + s) ^ 2 =
      9 * (a * a) + 6 * (a * r) + r * r + 45 * (b * b) + 30 * (b * s) + 5 * (s * s) := by ring
  rw [e] at h
  generalize a * a = aa at h
  generalize b * b = bb at h
  interval_cases r <;> interval_cases s <;> omega

/-- If `3 ∣ x² + 5y²` then both or none are divisible by three. -/
lemma mod3 {x y N : ℕ} (h : x ^ 2 + 5 * y ^ 2 = 3 * N) :
    (x % 3 = 0 ∧ y % 3 = 0) ∨ (x % 3 ≠ 0 ∧ y % 3 ≠ 0) := by
  obtain ⟨a, r, rfl, hr⟩ : ∃ a r, x = 3 * a + r ∧ r < 3 := ⟨x / 3, x % 3, by omega, by omega⟩
  obtain ⟨b, s, rfl, hs⟩ : ∃ b s, y = 3 * b + s ∧ s < 3 := ⟨y / 3, y % 3, by omega, by omega⟩
  have e : (3 * a + r) ^ 2 + 5 * (3 * b + s) ^ 2 =
      9 * (a * a) + 6 * (a * r) + r * r + 45 * (b * b) + 30 * (b * s) + 5 * (s * s) := by ring
  rw [e] at h
  generalize a * a = aa at h
  generalize b * b = bb at h
  interval_cases r <;> interval_cases s <;> omega

lemma mod9z : ∀ a b : ZMod 9, a ^ 2 + 5 * b ^ 2 = 0 → a ≠ 0 → a ≠ 3 → a ≠ 6 →
    a + 7 * b = 0 ∨ a + 2 * b = 0 := by decide

lemma mod9 {x y M : ℕ} (h : x ^ 2 + 5 * y ^ 2 = 18 * M) (hx : x % 3 ≠ 0) :
    (x + 7 * y) % 9 = 0 ∨ (x + 2 * y) % 9 = 0 := by
  have h1 : ((x : ZMod 9)) ^ 2 + 5 * (y : ZMod 9) ^ 2 = 0 := by
    have h2 : ((x ^ 2 + 5 * y ^ 2 : ℕ) : ZMod 9) = ((18 * M : ℕ) : ZMod 9) := by rw [h]
    push_cast at h2
    rw [h2]
    have h18 : (18 : ZMod 9) = 0 := by decide
    rw [h18, zero_mul]
  have hne : ∀ c : ℕ, c % 3 = 0 → c < 9 → (x : ZMod 9) ≠ (c : ZMod 9) := by
    intro c hc hc9 heq
    rw [ZMod.natCast_eq_natCast_iff'] at heq
    omega
  have h0 := hne 0 (by norm_num) (by norm_num)
  have h3 := hne 3 (by norm_num) (by norm_num)
  have h6 := hne 6 (by norm_num) (by norm_num)
  rcases mod9z (x : ZMod 9) (y : ZMod 9) h1 (by simpa using h0) (by simpa using h3)
    (by simpa using h6) with h | h
  · left
    have h4 : ((x + 7 * y : ℕ) : ZMod 9) = 0 := by push_cast; exact h
    rw [ZMod.natCast_eq_zero_iff] at h4
    exact Nat.mod_eq_zero_of_dvd h4
  · right
    have h4 : ((x + 2 * y : ℕ) : ZMod 9) = 0 := by push_cast; exact h
    rw [ZMod.natCast_eq_zero_iff] at h4
    exact Nat.mod_eq_zero_of_dvd h4

lemma sq_of_sign {σ x y : ℤ} (hσ : σ = 1 ∨ σ = -1) (h : x = σ * y) : x ^ 2 = y ^ 2 := by
  rcases hσ with rfl | rfl <;> rw [h] <;> ring

/- ### Case `3 ∤ N` -/

def s5 (z : ℕ × ℕ) : ℕ × ℕ :=
  if z.1 % 3 = z.2 % 3 then ((2 * (z.1 : ℤ) - 5 * z.2).natAbs / 3, (z.1 + 2 * z.2) / 3)
  else ((2 * z.1 + 5 * z.2) / 3, ((z.1 : ℤ) - 2 * z.2).natAbs / 3)

/-- A signed description of `s5`. -/
lemma s5_spec {A B : ℕ} (hA : A % 3 ≠ 0) (hB : B % 3 ≠ 0) : ∃ e σ τ : ℤ, (e = B ∨ e = -B) ∧
    (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧
    3 * ((s5 (A, B)).1 : ℤ) = σ * (2 * A - 5 * e) ∧ 3 * ((s5 (A, B)).2 : ℤ) = τ * (A + 2 * e) := by
  unfold s5
  split_ifs with h <;> simp only at h ⊢
  · refine ⟨B, if 5 * B ≤ 2 * A then 1 else -1, 1, Or.inl rfl, ?_, Or.inl rfl, ?_, ?_⟩
    · split_ifs <;> simp
    · split_ifs <;> omega
    · omega
  · have h' : (A + B) % 3 = 0 := by omega
    have h2 : (2 * A + 5 * B) % 3 = 0 := by omega
    refine ⟨-B, 1, if 2 * B ≤ A then 1 else -1, Or.inr rfl, Or.inl rfl, ?_, ?_, ?_⟩
    · split_ifs <;> simp
    · omega
    · split_ifs <;> omega

lemma s5_norm {A B N : ℕ} (hA : A % 3 ≠ 0) (hB : B % 3 ≠ 0) (h : 1 * A ^ 2 + 5 * B ^ 2 = N) :
    1 * (s5 (A, B)).1 ^ 2 + 5 * (s5 (A, B)).2 ^ 2 = N := by
  obtain ⟨e, σ, τ, he, hσ, hτ, h1, h2⟩ := s5_spec hA hB
  have e1 := sq_of_sign hσ h1
  have e2 := sq_of_sign hτ h2
  have e3 : e ^ 2 = (B : ℤ) ^ 2 := by rcases he with rfl | rfl <;> ring
  zify at h ⊢
  have : 9 * (1 * ((s5 (A, B)).1 : ℤ) ^ 2 + 5 * ((s5 (A, B)).2 : ℤ) ^ 2) = 9 * N := by
    linear_combination e1 + 5 * e2 + 45 * e3 + 9 * h
  linarith

lemma s5_odd {A B : ℕ} (hA : A % 3 ≠ 0) (hB : B % 3 ≠ 0) (hA2 : A % 2 = 1) (hB2 : B % 2 = 1) :
    (s5 (A, B)).1 % 2 = 1 ∧ (s5 (A, B)).2 % 2 = 1 := by
  obtain ⟨e, σ, τ, he, hσ, hτ, h1, h2⟩ := s5_spec hA hB
  rcases he with rfl | rfl <;> rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> omega

lemma add_mod3 {a b : ℕ} (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0) (h : ¬ a % 3 = b % 3) :
    ∃ q : ℕ, a + b = 3 * q := ⟨(a + b) / 3, by omega⟩

lemma sub_mod3 {a b : ℕ} (h : a % 3 = b % 3) : ∃ q : ℤ, (a : ℤ) = b + 3 * q :=
  ⟨((a : ℤ) - b) / 3, by omega⟩

/-- The values of `s5` when `A ≡ B mod 3`. -/
lemma s5_val_eq {A B : ℕ} (h : A % 3 = B % 3) :
    (5 * B ≤ 2 * A ∧ 3 * (s5 (A, B)).1 + 5 * B = 2 * A ∧ 3 * (s5 (A, B)).2 = A + 2 * B) ∨
    (2 * A < 5 * B ∧ 3 * (s5 (A, B)).1 + 2 * A = 5 * B ∧ 3 * (s5 (A, B)).2 = A + 2 * B) := by
  have e : s5 (A, B) = ((2 * (A : ℤ) - 5 * B).natAbs / 3, (A + 2 * B) / 3) := if_pos h
  obtain ⟨q, hq⟩ := sub_mod3 h
  rw [e]
  dsimp only
  by_cases h5 : 5 * B ≤ 2 * A
  · exact Or.inl ⟨h5, by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega, by omega⟩

/-- The values of `s5` when `A ≢ B mod 3`. -/
lemma s5_val_ne {A B : ℕ} (hA : A % 3 ≠ 0) (hB : B % 3 ≠ 0) (h : ¬ A % 3 = B % 3) :
    (2 * B ≤ A ∧ 3 * (s5 (A, B)).1 = 2 * A + 5 * B ∧ 3 * (s5 (A, B)).2 + 2 * B = A) ∨
    (A < 2 * B ∧ 3 * (s5 (A, B)).1 = 2 * A + 5 * B ∧ 3 * (s5 (A, B)).2 + A = 2 * B) := by
  have e : s5 (A, B) = ((2 * A + 5 * B) / 3, ((A : ℤ) - 2 * B).natAbs / 3) := if_neg h
  obtain ⟨q, hq⟩ := add_mod3 hA hB h
  rw [e]
  dsimp only
  by_cases h5 : 2 * B ≤ A
  · exact Or.inl ⟨h5, by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega, by omega⟩

lemma s5_s5_eq {A B : ℕ} (h : A % 3 = B % 3)
    (hA2 : (s5 (A, B)).1 % 3 ≠ 0) (hB2 : (s5 (A, B)).2 % 3 ≠ 0) : s5 (s5 (A, B)) = (A, B) := by
  have h1 := s5_val_eq h
  generalize s5 (A, B) = z at *
  obtain ⟨a, b⟩ := z
  dsimp only at *
  by_cases h2 : a % 3 = b % 3
  · have h3 := s5_val_eq h2
    generalize s5 (a, b) = w at *
    obtain ⟨c, d⟩ := w
    simp only [Prod.mk.injEq] at *
    rcases h1 with h1 | h1 <;> rcases h3 with h3 | h3 <;> omega
  · have h3 := s5_val_ne hA2 hB2 h2
    generalize s5 (a, b) = w at *
    obtain ⟨c, d⟩ := w
    simp only [Prod.mk.injEq] at *
    rcases h1 with h1 | h1 <;> rcases h3 with h3 | h3 <;> omega

lemma s5_s5_ne {A B : ℕ} (hA : A % 3 ≠ 0) (hB : B % 3 ≠ 0) (h : ¬ A % 3 = B % 3)
    (hA2 : (s5 (A, B)).1 % 3 ≠ 0) (hB2 : (s5 (A, B)).2 % 3 ≠ 0) : s5 (s5 (A, B)) = (A, B) := by
  have h1 := s5_val_ne hA hB h
  generalize s5 (A, B) = z at *
  obtain ⟨a, b⟩ := z
  dsimp only at *
  by_cases h2 : a % 3 = b % 3
  · have h3 := s5_val_eq h2
    generalize s5 (a, b) = w at *
    obtain ⟨c, d⟩ := w
    simp only [Prod.mk.injEq] at *
    rcases h1 with h1 | h1 <;> rcases h3 with h3 | h3 <;> omega
  · have h3 := s5_val_ne hA2 hB2 h2
    generalize s5 (a, b) = w at *
    obtain ⟨c, d⟩ := w
    simp only [Prod.mk.injEq] at *
    rcases h1 with h1 | h1 <;> rcases h3 with h3 | h3 <;> omega

lemma s5_s5 {A B : ℕ} (hA : A % 3 ≠ 0) (hB : B % 3 ≠ 0)
    (hA2 : (s5 (A, B)).1 % 3 ≠ 0) (hB2 : (s5 (A, B)).2 % 3 ≠ 0) : s5 (s5 (A, B)) = (A, B) := by
  by_cases h : A % 3 = B % 3
  · exact s5_s5_eq h hA2 hB2
  · exact s5_s5_ne hA hB h hA2 hB2

lemma s5_fix {A B : ℕ} (hA : A % 3 ≠ 0) (hB : B % 3 ≠ 0) :
    s5 (A, B) = (A, B) ↔ A = B ∨ A = 5 * B := by
  unfold s5
  split_ifs with h <;> simp only [Prod.mk.injEq] at h ⊢
  · omega
  · have h' : (A + B) % 3 = 0 := by omega
    have h2 : (2 * A + 5 * B) % 3 = 0 := by omega
    omega

/- ### Case `3 ∣ N` -/

def s9 (z : ℕ × ℕ) : ℕ × ℕ :=
  if (z.1 + 7 * z.2) % 9 = 0 then ((20 * (z.2 : ℤ) - z.1).natAbs / 9, (4 * z.1 + z.2) / 9)
  else ((20 * z.2 + z.1) / 9, (4 * (z.1 : ℤ) - z.2).natAbs / 9)

/-- A signed description of `s9`: `A = 2e + 9t`. -/
lemma s9_spec {A B : ℕ} (hA : (A + 7 * B) % 9 = 0 ∨ (A + 2 * B) % 9 = 0) :
    ∃ e t σ τ : ℤ, (e = B ∨ e = -B) ∧ (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧
    (A : ℤ) = 2 * e + 9 * t ∧
    ((s9 (A, B)).1 : ℤ) = σ * (2 * e - t) ∧ ((s9 (A, B)).2 : ℤ) = τ * (e + 4 * t) := by
  unfold s9
  split_ifs with h <;> simp only at h ⊢
  · refine ⟨B, ((A : ℤ) - 2 * B) / 9, if A ≤ 20 * B then 1 else -1, 1, Or.inl rfl, ?_, Or.inl rfl,
      ?_, ?_, ?_⟩
    · split_ifs <;> simp
    · omega
    · split_ifs <;> omega
    · omega
  · have h' : (A + 2 * B) % 9 = 0 := by omega
    refine ⟨-B, ((A : ℤ) + 2 * B) / 9, -1, if B ≤ 4 * A then 1 else -1, Or.inr rfl, Or.inr rfl,
      ?_, ?_, ?_, ?_⟩
    · split_ifs <;> simp
    · omega
    · omega
    · split_ifs <;> omega

lemma s9_norm {A B N : ℕ} (hA : (A + 7 * B) % 9 = 0 ∨ (A + 2 * B) % 9 = 0)
    (h : 1 * A ^ 2 + 5 * B ^ 2 = N) : 1 * (s9 (A, B)).1 ^ 2 + 5 * (s9 (A, B)).2 ^ 2 = N := by
  obtain ⟨e, t, σ, τ, he, hσ, hτ, hAt, h1, h2⟩ := s9_spec hA
  have e1 := sq_of_sign hσ h1
  have e2 := sq_of_sign hτ h2
  have e3 : e ^ 2 = (B : ℤ) ^ 2 := by rcases he with rfl | rfl <;> ring
  zify at h ⊢
  rw [hAt] at h
  linear_combination e1 + 5 * e2 + 5 * e3 + h

lemma s9_odd {A B : ℕ} (hA : (A + 7 * B) % 9 = 0 ∨ (A + 2 * B) % 9 = 0) (hA2 : A % 2 = 1)
    (hB2 : B % 2 = 1) : (s9 (A, B)).1 % 2 = 1 ∧ (s9 (A, B)).2 % 2 = 1 := by
  obtain ⟨e, t, σ, τ, he, hσ, hτ, hAt, h1, h2⟩ := s9_spec hA
  rcases he with rfl | rfl <;> rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> omega

/-- The image is prime to three. -/
lemma s9_three {A B M : ℕ} (hA : (A + 7 * B) % 9 = 0 ∨ (A + 2 * B) % 9 = 0)
    (h : 1 * A ^ 2 + 5 * B ^ 2 = 18 * M) (hM : M % 3 ≠ 0) :
    (s9 (A, B)).1 % 3 ≠ 0 ∧ (s9 (A, B)).2 % 3 ≠ 0 := by
  obtain ⟨e, t, σ, τ, he, hσ, hτ, hAt, h1, h2⟩ := s9_spec hA
  have e3 : e ^ 2 = (B : ℤ) ^ 2 := by rcases he with rfl | rfl <;> ring
  zify at h
  rw [hAt] at h
  have key : e * (e + t) + 3 * (e * t + 3 * t ^ 2) = 2 * M := by
    have : 9 * (e * (e + t) + 3 * (e * t + 3 * t ^ 2)) = 9 * (2 * M) := by
      linear_combination h + 5 * e3
    linarith
  have hne : (e + t) % 3 ≠ 0 := by
    intro h0
    obtain ⟨s, hs⟩ : ∃ s, e + t = 3 * s := ⟨(e + t) / 3, by omega⟩
    rw [hs] at key
    have : e * (3 * s) + 3 * (e * t + 3 * t ^ 2) = 3 * (e * s + e * t + 3 * t ^ 2) := by ring
    rw [this] at key
    generalize e * s + e * t + 3 * t ^ 2 = w at key
    omega
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> omega

/-- The values of `s9` when `9 ∣ A + 7 B`. -/
lemma s9_val_a {A B : ℕ} (h : (A + 7 * B) % 9 = 0) :
    (A ≤ 20 * B ∧ 9 * (s9 (A, B)).1 + A = 20 * B ∧ 9 * (s9 (A, B)).2 = 4 * A + B) ∨
    (20 * B < A ∧ 9 * (s9 (A, B)).1 + 20 * B = A ∧ 9 * (s9 (A, B)).2 = 4 * A + B) := by
  have e : s9 (A, B) = ((20 * (B : ℤ) - A).natAbs / 9, (4 * A + B) / 9) := if_pos h
  obtain ⟨q, hq⟩ : ∃ q : ℕ, A + 7 * B = 9 * q := ⟨(A + 7 * B) / 9, by omega⟩
  rw [e]
  dsimp only
  by_cases h5 : A ≤ 20 * B
  · exact Or.inl ⟨h5, by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega, by omega⟩

/-- The values of `s9` when `9 ∣ A + 2 B` and `9 ∤ A + 7 B`. -/
lemma s9_val_b {A B : ℕ} (h : ¬ (A + 7 * B) % 9 = 0) (h2 : (A + 2 * B) % 9 = 0) :
    (B ≤ 4 * A ∧ 9 * (s9 (A, B)).1 = 20 * B + A ∧ 9 * (s9 (A, B)).2 + B = 4 * A) ∨
    (4 * A < B ∧ 9 * (s9 (A, B)).1 = 20 * B + A ∧ 9 * (s9 (A, B)).2 + 4 * A = B) := by
  have e : s9 (A, B) = ((20 * B + A) / 9, (4 * (A : ℤ) - B).natAbs / 9) := if_neg h
  obtain ⟨q, hq⟩ : ∃ q : ℕ, A + 2 * B = 9 * q := ⟨(A + 2 * B) / 9, by omega⟩
  rw [e]
  dsimp only
  by_cases h5 : B ≤ 4 * A
  · exact Or.inl ⟨h5, by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega, by omega⟩

lemma s9_s9_a {A B : ℕ} (h : (A + 7 * B) % 9 = 0)
    (h3 : (s9 (A, B)).2 % 3 ≠ 0) : s9 (s9 (A, B)) = (A, B) := by
  have h1 := s9_val_a h
  generalize s9 (A, B) = z at *
  obtain ⟨a, b⟩ := z
  dsimp only at *
  by_cases h2 : (a + 7 * b) % 9 = 0
  · have h4 := s9_val_a h2
    generalize s9 (a, b) = w at *
    obtain ⟨c, d⟩ := w
    simp only [Prod.mk.injEq] at *
    rcases h1 with h1 | h1 <;> rcases h4 with h4 | h4 <;> omega
  · have h5 : (a + 2 * b) % 9 = 0 := by
      rcases h1 with h1 | h1 <;> omega
    have h4 := s9_val_b h2 h5
    generalize s9 (a, b) = w at *
    obtain ⟨c, d⟩ := w
    simp only [Prod.mk.injEq] at *
    rcases h1 with h1 | h1 <;> rcases h4 with h4 | h4 <;> omega

lemma s9_s9_b {A B : ℕ} (h : ¬ (A + 7 * B) % 9 = 0) (h0 : (A + 2 * B) % 9 = 0)
    (h3 : (s9 (A, B)).2 % 3 ≠ 0) : s9 (s9 (A, B)) = (A, B) := by
  have h1 := s9_val_b h h0
  generalize s9 (A, B) = z at *
  obtain ⟨a, b⟩ := z
  dsimp only at *
  by_cases h2 : (a + 7 * b) % 9 = 0
  · have h4 := s9_val_a h2
    generalize s9 (a, b) = w at *
    obtain ⟨c, d⟩ := w
    simp only [Prod.mk.injEq] at *
    rcases h1 with h1 | h1 <;> rcases h4 with h4 | h4 <;> omega
  · have h5 : (a + 2 * b) % 9 = 0 := by
      rcases h1 with h1 | h1 <;> omega
    have h4 := s9_val_b h2 h5
    generalize s9 (a, b) = w at *
    obtain ⟨c, d⟩ := w
    simp only [Prod.mk.injEq] at *
    rcases h1 with h1 | h1 <;> rcases h4 with h4 | h4 <;> omega

lemma s9_s9 {A B : ℕ} (hA : (A + 7 * B) % 9 = 0 ∨ (A + 2 * B) % 9 = 0)
    (h3 : (s9 (A, B)).2 % 3 ≠ 0) : s9 (s9 (A, B)) = (A, B) := by
  by_cases h : (A + 7 * B) % 9 = 0
  · exact s9_s9_a h h3
  · exact s9_s9_b h (by omega) h3

lemma s9_fix {A B : ℕ} (hA : (A + 7 * B) % 9 = 0 ∨ (A + 2 * B) % 9 = 0) (hA2 : A % 2 = 1)
    (hB2 : B % 2 = 1) : s9 (A, B) ≠ (A, B) := by
  obtain ⟨e, t, σ, τ, he, hσ, hτ, hAt, h1, h2⟩ := s9_spec hA
  intro h0
  rw [h0] at h1 h2
  simp only at h1 h2
  rcases he with rfl | rfl <;> rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> omega

/- ### Descent from `9M` to `M` -/

def dn (z : ℕ × ℕ) : ℕ × ℕ :=
  if (z.1 + 7 * z.2) % 9 = 0 then ((2 * z.1 + 5 * z.2) / 9, ((z.1 : ℤ) - 2 * z.2).natAbs / 9)
  else ((2 * (z.1 : ℤ) - 5 * z.2).natAbs / 9, (z.1 + 2 * z.2) / 9)

def up (z : ℕ × ℕ) : ℕ × ℕ :=
  if z.1 % 3 = z.2 % 3 then (2 * z.1 + 5 * z.2, ((z.1 : ℤ) - 2 * z.2).natAbs)
  else ((2 * (z.1 : ℤ) - 5 * z.2).natAbs, z.1 + 2 * z.2)

lemma dn_spec {A B : ℕ} (hA : (A + 7 * B) % 9 = 0 ∨ (A + 2 * B) % 9 = 0) :
    ∃ e σ τ : ℤ, (e = B ∨ e = -B) ∧ (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧
    9 * ((dn (A, B)).1 : ℤ) = σ * (2 * A + 5 * e) ∧ 9 * ((dn (A, B)).2 : ℤ) = τ * (A - 2 * e) := by
  unfold dn
  split_ifs with h <;> simp only at h ⊢
  · refine ⟨B, 1, if 2 * B ≤ A then 1 else -1, Or.inl rfl, Or.inl rfl, ?_, ?_, ?_⟩
    · split_ifs <;> simp
    · omega
    · split_ifs <;> omega
  · have h' : (A + 2 * B) % 9 = 0 := by omega
    refine ⟨-B, if 5 * B ≤ 2 * A then 1 else -1, 1, Or.inr rfl, ?_, Or.inl rfl, ?_, ?_⟩
    · split_ifs <;> simp
    · split_ifs <;> omega
    · omega

lemma up_spec {a b : ℕ} (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0) :
    ∃ t σ τ : ℤ, (t = b ∨ t = -b) ∧ (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧ (a - t) % 3 = 0 ∧
    ((up (a, b)).1 : ℤ) = σ * (2 * a + 5 * t) ∧ ((up (a, b)).2 : ℤ) = τ * (a - 2 * t) := by
  unfold up
  split_ifs with h <;> simp only at h ⊢
  · refine ⟨b, 1, if 2 * b ≤ a then 1 else -1, Or.inl rfl, Or.inl rfl, ?_, ?_, ?_, ?_⟩
    · split_ifs <;> simp
    · omega
    · push_cast; ring
    · split_ifs <;> omega
  · refine ⟨-b, if 5 * b ≤ 2 * a then 1 else -1, 1, Or.inr rfl, ?_, Or.inl rfl, ?_, ?_, ?_⟩
    · split_ifs <;> simp
    · omega
    · split_ifs <;> omega
    · push_cast; ring

/-- The values of `dn` when `9 ∣ A + 7 B`. -/
lemma dn_val_a {A B : ℕ} (h : (A + 7 * B) % 9 = 0) :
    (2 * B ≤ A ∧ 9 * (dn (A, B)).1 = 2 * A + 5 * B ∧ 9 * (dn (A, B)).2 + 2 * B = A) ∨
    (A < 2 * B ∧ 9 * (dn (A, B)).1 = 2 * A + 5 * B ∧ 9 * (dn (A, B)).2 + A = 2 * B) := by
  have e : dn (A, B) = ((2 * A + 5 * B) / 9, ((A : ℤ) - 2 * B).natAbs / 9) := if_pos h
  obtain ⟨q, hq⟩ : ∃ q : ℕ, A + 7 * B = 9 * q := ⟨(A + 7 * B) / 9, by omega⟩
  rw [e]
  dsimp only
  by_cases h5 : 2 * B ≤ A
  · exact Or.inl ⟨h5, by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega, by omega⟩

/-- The values of `dn` when `9 ∣ A + 2 B` and `9 ∤ A + 7 B`. -/
lemma dn_val_b {A B : ℕ} (h : ¬ (A + 7 * B) % 9 = 0) (h2 : (A + 2 * B) % 9 = 0) :
    (5 * B ≤ 2 * A ∧ 9 * (dn (A, B)).1 + 5 * B = 2 * A ∧ 9 * (dn (A, B)).2 = A + 2 * B) ∨
    (2 * A < 5 * B ∧ 9 * (dn (A, B)).1 + 2 * A = 5 * B ∧ 9 * (dn (A, B)).2 = A + 2 * B) := by
  have e : dn (A, B) = ((2 * (A : ℤ) - 5 * B).natAbs / 9, (A + 2 * B) / 9) := if_neg h
  obtain ⟨q, hq⟩ : ∃ q : ℕ, A + 2 * B = 9 * q := ⟨(A + 2 * B) / 9, by omega⟩
  rw [e]
  dsimp only
  by_cases h5 : 5 * B ≤ 2 * A
  · exact Or.inl ⟨h5, by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega, by omega⟩

/-- The values of `up` when `a ≡ b mod 3`. -/
lemma up_val_eq {a b : ℕ} (h : a % 3 = b % 3) :
    (2 * b ≤ a ∧ (up (a, b)).1 = 2 * a + 5 * b ∧ (up (a, b)).2 + 2 * b = a) ∨
    (a < 2 * b ∧ (up (a, b)).1 = 2 * a + 5 * b ∧ (up (a, b)).2 + a = 2 * b) := by
  have e : up (a, b) = (2 * a + 5 * b, ((a : ℤ) - 2 * b).natAbs) := if_pos h
  rw [e]
  dsimp only
  by_cases h5 : 2 * b ≤ a
  · exact Or.inl ⟨h5, rfl, by omega⟩
  · exact Or.inr ⟨by omega, rfl, by omega⟩

/-- The values of `up` when `a ≢ b mod 3`. -/
lemma up_val_ne {a b : ℕ} (h : ¬ a % 3 = b % 3) :
    (5 * b ≤ 2 * a ∧ (up (a, b)).1 + 5 * b = 2 * a ∧ (up (a, b)).2 = a + 2 * b) ∨
    (2 * a < 5 * b ∧ (up (a, b)).1 + 2 * a = 5 * b ∧ (up (a, b)).2 = a + 2 * b) := by
  have e : up (a, b) = ((2 * (a : ℤ) - 5 * b).natAbs, a + 2 * b) := if_neg h
  rw [e]
  dsimp only
  by_cases h5 : 5 * b ≤ 2 * a
  · exact Or.inl ⟨h5, by omega, rfl⟩
  · exact Or.inr ⟨by omega, by omega, rfl⟩

lemma dn_up_eq {a b : ℕ} (hb : b % 3 ≠ 0) (h : a % 3 = b % 3) :
    dn (up (a, b)) = (a, b) := by
  have h1 := up_val_eq h
  obtain ⟨q, hq⟩ := sub_mod3 h
  generalize up (a, b) = z at *
  obtain ⟨A, B⟩ := z
  dsimp only at *
  rcases h1 with h1 | h1
  · have h2 : (A + 7 * B) % 9 = 0 := by omega
    have h4 := dn_val_a h2
    generalize dn (A, B) = w at *
    obtain ⟨c, d⟩ := w
    simp only [Prod.mk.injEq] at *
    rcases h4 with h4 | h4 <;> omega
  · have h2 : ¬ (A + 7 * B) % 9 = 0 := by omega
    have h5 : (A + 2 * B) % 9 = 0 := by omega
    have h4 := dn_val_b h2 h5
    generalize dn (A, B) = w at *
    obtain ⟨c, d⟩ := w
    simp only [Prod.mk.injEq] at *
    rcases h4 with h4 | h4 <;> omega

lemma dn_up_ne {a b : ℕ} (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0) (h : ¬ a % 3 = b % 3) :
    dn (up (a, b)) = (a, b) := by
  have h1 := up_val_ne h
  obtain ⟨q, hq⟩ := add_mod3 ha hb h
  generalize up (a, b) = z at *
  obtain ⟨A, B⟩ := z
  dsimp only at *
  rcases h1 with h1 | h1
  · have h2 : (A + 7 * B) % 9 = 0 := by omega
    have h4 := dn_val_a h2
    generalize dn (A, B) = w at *
    obtain ⟨c, d⟩ := w
    simp only [Prod.mk.injEq] at *
    rcases h4 with h4 | h4 <;> omega
  · have h2 : ¬ (A + 7 * B) % 9 = 0 := by omega
    have h5 : (A + 2 * B) % 9 = 0 := by omega
    have h4 := dn_val_b h2 h5
    generalize dn (A, B) = w at *
    obtain ⟨c, d⟩ := w
    simp only [Prod.mk.injEq] at *
    rcases h4 with h4 | h4 <;> omega

lemma dn_up {a b : ℕ} (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0) : dn (up (a, b)) = (a, b) := by
  by_cases h : a % 3 = b % 3
  · exact dn_up_eq hb h
  · exact dn_up_ne ha hb h

/-- Pure arithmetic behind `up (dn (A, B)) = (A, B)` when `9 ∣ A + 7 B`. -/
lemma ud_a (A B a b c d k : ℕ) (hk : A + 7 * B = 9 * k) (hA : A % 3 ≠ 0)
    (h1 : (2 * B ≤ A ∧ 9 * a = 2 * A + 5 * B ∧ 9 * b + 2 * B = A) ∨
      (A < 2 * B ∧ 9 * a = 2 * A + 5 * B ∧ 9 * b + A = 2 * B))
    (h4 : (∃ q : ℤ, (a : ℤ) = b + 3 * q) ∧
        ((2 * b ≤ a ∧ c = 2 * a + 5 * b ∧ d + 2 * b = a) ∨
          (a < 2 * b ∧ c = 2 * a + 5 * b ∧ d + a = 2 * b)) ∨
      (∃ q : ℕ, a + b = 3 * q) ∧
        ((5 * b ≤ 2 * a ∧ c + 5 * b = 2 * a ∧ d = a + 2 * b) ∨
          (2 * a < 5 * b ∧ c + 2 * a = 5 * b ∧ d = a + 2 * b))) : c = A ∧ d = B := by
  rcases h4 with ⟨⟨q, hq⟩, h4⟩ | ⟨⟨q, hq⟩, h4⟩ <;> rcases h1 with h1 | h1 <;>
    rcases h4 with h4 | h4 <;> omega

/-- Pure arithmetic behind `up (dn (A, B)) = (A, B)` when `9 ∣ A + 2 B`. -/
lemma ud_b (A B a b c d k : ℕ) (hk : A + 2 * B = 9 * k) (hA : A % 3 ≠ 0)
    (h1 : (5 * B ≤ 2 * A ∧ 9 * a + 5 * B = 2 * A ∧ 9 * b = A + 2 * B) ∨
      (2 * A < 5 * B ∧ 9 * a + 2 * A = 5 * B ∧ 9 * b = A + 2 * B))
    (h4 : (∃ q : ℤ, (a : ℤ) = b + 3 * q) ∧
        ((2 * b ≤ a ∧ c = 2 * a + 5 * b ∧ d + 2 * b = a) ∨
          (a < 2 * b ∧ c = 2 * a + 5 * b ∧ d + a = 2 * b)) ∨
      (∃ q : ℕ, a + b = 3 * q) ∧
        ((5 * b ≤ 2 * a ∧ c + 5 * b = 2 * a ∧ d = a + 2 * b) ∨
          (2 * a < 5 * b ∧ c + 2 * a = 5 * b ∧ d = a + 2 * b))) : c = A ∧ d = B := by
  rcases h4 with ⟨⟨q, hq⟩, h4⟩ | ⟨⟨q, hq⟩, h4⟩ <;> rcases h1 with h1 | h1 <;>
    rcases h4 with h4 | h4 <;> omega

lemma up_alt {a b : ℕ} (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0) :
    (∃ q : ℤ, (a : ℤ) = b + 3 * q) ∧
        ((2 * b ≤ a ∧ (up (a, b)).1 = 2 * a + 5 * b ∧ (up (a, b)).2 + 2 * b = a) ∨
          (a < 2 * b ∧ (up (a, b)).1 = 2 * a + 5 * b ∧ (up (a, b)).2 + a = 2 * b)) ∨
      (∃ q : ℕ, a + b = 3 * q) ∧
        ((5 * b ≤ 2 * a ∧ (up (a, b)).1 + 5 * b = 2 * a ∧ (up (a, b)).2 = a + 2 * b) ∨
          (2 * a < 5 * b ∧ (up (a, b)).1 + 2 * a = 5 * b ∧ (up (a, b)).2 = a + 2 * b)) := by
  by_cases h : a % 3 = b % 3
  · exact Or.inl ⟨sub_mod3 h, up_val_eq h⟩
  · exact Or.inr ⟨add_mod3 ha hb h, up_val_ne h⟩

lemma up_dn {A B : ℕ} (h9 : (A + 7 * B) % 9 = 0 ∨ (A + 2 * B) % 9 = 0) (hA : A % 3 ≠ 0)
    (ha : (dn (A, B)).1 % 3 ≠ 0) (hb : (dn (A, B)).2 % 3 ≠ 0) : up (dn (A, B)) = (A, B) := by
  have h4 := up_alt ha hb
  by_cases h : (A + 7 * B) % 9 = 0
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, A + 7 * B = 9 * k := ⟨(A + 7 * B) / 9, by omega⟩
    have h1 := dn_val_a h
    exact Prod.ext_iff.2 (ud_a A B _ _ _ _ k hk hA h1 h4)
  · have h0 : (A + 2 * B) % 9 = 0 := by omega
    obtain ⟨k, hk⟩ : ∃ k : ℕ, A + 2 * B = 9 * k := ⟨(A + 2 * B) / 9, by omega⟩
    have h1 := dn_val_b h h0
    exact Prod.ext_iff.2 (ud_b A B _ _ _ _ k hk hA h1 h4)

/-- Parities and the residues modulo three of `dn (A, B)`. -/
lemma dn_parity {A B : ℕ} (h9 : (A + 7 * B) % 9 = 0 ∨ (A + 2 * B) % 9 = 0)
    (hA2 : A % 2 = 1) (hB2 : B % 2 = 1) (hB3 : B % 3 ≠ 0) :
    (dn (A, B)).1 % 2 = 1 ∧ (dn (A, B)).2 % 2 = 1 ∧
      ¬ ((dn (A, B)).1 % 3 = 0 ∧ (dn (A, B)).2 % 3 = 0) := by
  by_cases h : (A + 7 * B) % 9 = 0
  · have h1 := dn_val_a h
    generalize dn (A, B) = w at *
    obtain ⟨a, b⟩ := w
    dsimp only at *
    rcases h1 with h1 | h1 <;> omega
  · have h1 := dn_val_b h (by omega)
    generalize dn (A, B) = w at *
    obtain ⟨a, b⟩ := w
    dsimp only at *
    rcases h1 with h1 | h1 <;> omega

/-- The pairs. -/
noncomputable def T5 (N : ℕ) : Finset (ℕ × ℕ) := prs Q3 Q3 1 5 (6 * N)

lemma mem_T5 {N A B : ℕ} : (A, B) ∈ T5 N ↔ Q3 A ∧ Q3 B ∧ 1 * A ^ 2 + 5 * B ^ 2 = 6 * N :=
  mem_prs one_pos (by norm_num)

lemma dn_mem {M A B : ℕ} (hz : (A, B) ∈ T5 (9 * M)) : dn (A, B) ∈ T5 M := by
  obtain ⟨⟨hA2, hA3⟩, ⟨hB2, hB3⟩, h⟩ := mem_T5.1 hz
  have h9 := mod9 (x := A) (y := B) (M := 3 * M) (by linarith) hA3
  obtain ⟨e, σ, τ, he, hσ, hτ, h1, h2⟩ := dn_spec h9
  have e1 := sq_of_sign hσ h1
  have e2 := sq_of_sign hτ h2
  have e3 : e ^ 2 = (B : ℤ) ^ 2 := by rcases he with rfl | rfl <;> ring
  have hn : 1 * (dn (A, B)).1 ^ 2 + 5 * (dn (A, B)).2 ^ 2 = 6 * M := by
    zify at h ⊢
    have : 81 * (1 * ((dn (A, B)).1 : ℤ) ^ 2 + 5 * ((dn (A, B)).2 : ℤ) ^ 2) = 81 * (6 * M) := by
      linear_combination e1 + 5 * e2 + 45 * e3 + 9 * h
    linarith
  have h3 := mod3 (x := (dn (A, B)).1) (y := (dn (A, B)).2) (N := 2 * M) (by linarith)
  obtain ⟨p1, p2, p3⟩ := dn_parity h9 hA2 hB2 hB3
  show ((dn (A, B)).1, (dn (A, B)).2) ∈ T5 M
  rw [mem_T5]
  refine ⟨⟨p1, ?_⟩, ⟨p2, ?_⟩, hn⟩
  · rcases h3 with h3 | h3
    · exact absurd h3 p3
    · exact h3.1
  · rcases h3 with h3 | h3
    · exact absurd h3 p3
    · exact h3.2

lemma up_mem {M a b : ℕ} (hz : (a, b) ∈ T5 M) : up (a, b) ∈ T5 (9 * M) := by
  obtain ⟨⟨ha2, ha3⟩, ⟨hb2, hb3⟩, h⟩ := mem_T5.1 hz
  obtain ⟨t, σ, τ, ht, hσ, hτ, h0, h1, h2⟩ := up_spec ha3 hb3
  have e1 := sq_of_sign hσ h1
  have e2 := sq_of_sign hτ h2
  have e3 : t ^ 2 = (b : ℤ) ^ 2 := by rcases ht with rfl | rfl <;> ring
  have hn : 1 * (up (a, b)).1 ^ 2 + 5 * (up (a, b)).2 ^ 2 = 6 * (9 * M) := by
    zify at h ⊢
    linear_combination e1 + 5 * e2 + 45 * e3 + 9 * h
  clear e1 e2 e3 h
  generalize up (a, b) = w at *
  obtain ⟨c, d⟩ := w
  rw [mem_T5]
  simp only at *
  clear hz
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, hn⟩ <;>
    rcases ht with rfl | rfl <;> rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> omega

lemma T5_nine (M : ℕ) : (T5 (9 * M)).card = (T5 M).card := by
  refine card_bij' (fun z _ => dn z) (fun z _ => up z) ?_ ?_ ?_ ?_
  · rintro ⟨A, B⟩ hz; exact dn_mem hz
  · rintro ⟨a, b⟩ hz; exact up_mem hz
  · rintro ⟨A, B⟩ hz
    obtain ⟨⟨hA2, hA3⟩, ⟨hB2, hB3⟩, h⟩ := mem_T5.1 hz
    have h9 := mod9 (x := A) (y := B) (M := 3 * M) (by linarith) hA3
    have hm := dn_mem hz
    obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, _⟩ := mem_T5.1 (show ((dn (A, B)).1, (dn (A, B)).2) ∈ T5 M from hm)
    exact up_dn h9 hA3 h1 h2
  · rintro ⟨a, b⟩ hz
    obtain ⟨⟨ha2, ha3⟩, ⟨hb2, hb3⟩, h⟩ := mem_T5.1 hz
    exact dn_up ha3 hb3

/-- The level five count. -/
lemma T5_card (N : ℕ) : ((T5 N).card : ZMod 2) =
    (if ∃ w, w % 2 = 1 ∧ w ^ 2 = N then 1 else 0) +
      (if ∃ w, w % 2 = 1 ∧ 5 * w ^ 2 = N then 1 else 0) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  by_cases h3 : N % 3 = 0
  · obtain ⟨M, rfl⟩ : ∃ M, N = 3 * M := ⟨N / 3, by omega⟩
    by_cases h9 : M % 3 = 0
    · obtain ⟨M', rfl⟩ : ∃ M', M = 3 * M' := ⟨M / 3, by omega⟩
      rw [show 3 * (3 * M') = 9 * M' by ring, T5_nine]
      rcases Nat.eq_zero_or_pos M' with rfl | hpos
      · have : T5 0 = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          rintro ⟨A, B⟩ hz
          obtain ⟨⟨hA2, _⟩, _, h⟩ := mem_T5.1 hz
          have : A = 0 := by
            have : A ^ 2 = 0 := by omega
            exact pow_eq_zero_iff (by norm_num) |>.1 this
          omega
        rw [this, if_neg, if_neg]
        · simp
        · rintro ⟨w, hw, h⟩
          have : w = 0 := by
            have : w ^ 2 = 0 := by omega
            exact pow_eq_zero_iff (by norm_num) |>.1 this
          omega
        · rintro ⟨w, hw, h⟩
          have : w = 0 := by
            have : w ^ 2 = 0 := by omega
            exact pow_eq_zero_iff (by norm_num) |>.1 this
          omega
      · rw [ih M' (by omega)]
        have key : ∀ c, c = 1 ∨ c = 5 → ((∃ w, w % 2 = 1 ∧ c * w ^ 2 = M') ↔
            ∃ w, w % 2 = 1 ∧ c * w ^ 2 = 9 * M') := by
          intro c hc
          constructor
          · rintro ⟨w, hw, rfl⟩; exact ⟨3 * w, by omega, by ring⟩
          · rintro ⟨w, hw, h⟩
            have h3w : 3 ∣ w := by
              have : 3 ∣ c * w ^ 2 := by rw [h]; exact ⟨3 * M', by ring⟩
              rcases (Nat.Prime.dvd_mul Nat.prime_three).1 this with h | h
              · rcases hc with rfl | rfl <;> omega
              · exact Nat.prime_three.dvd_of_dvd_pow h
            obtain ⟨w', rfl⟩ := h3w
            refine ⟨w', by omega, ?_⟩
            have : 9 * (c * w' ^ 2) = 9 * M' := by rw [← h]; ring
            omega
        have k1 := key 1 (Or.inl rfl)
        have k5 := key 5 (Or.inr rfl)
        simp only [one_mul] at k1
        simp only [k1, k5]
    · have hgood : ∀ z ∈ T5 (3 * M), (z.1 + 7 * z.2) % 9 = 0 ∨ (z.1 + 2 * z.2) % 9 = 0 := by
        rintro ⟨A, B⟩ hz
        obtain ⟨⟨hA2, hA3⟩, _, h⟩ := mem_T5.1 hz
        exact mod9 (x := A) (y := B) (M := M) (by linarith) hA3
      rw [card_invol s9]
      · rw [filter_eq_empty_iff.2, if_neg, if_neg]
        · simp
        · rintro ⟨w, hw, h⟩
          have h3w : 3 ∣ w := by
            have : 3 ∣ 5 * w ^ 2 := by rw [h]; exact dvd_mul_right _ _
            rcases (Nat.Prime.dvd_mul Nat.prime_three).1 this with h | h
            · omega
            · exact Nat.prime_three.dvd_of_dvd_pow h
          obtain ⟨w', rfl⟩ := h3w
          have : 3 * (15 * w' ^ 2) = 3 * M := by rw [← h]; ring
          omega
        · rintro ⟨w, hw, h⟩
          have h3w : 3 ∣ w := Nat.prime_three.dvd_of_dvd_pow (by rw [h]; exact dvd_mul_right _ _)
          obtain ⟨w', rfl⟩ := h3w
          have : 3 * (3 * w' ^ 2) = 3 * M := by rw [← h]; ring
          omega
        · rintro ⟨A, B⟩ hz
          obtain ⟨⟨hA2, _⟩, ⟨hB2, _⟩, _⟩ := mem_T5.1 hz
          exact s9_fix (hgood _ hz) hA2 hB2
      · rintro ⟨A, B⟩ hz
        obtain ⟨⟨hA2, hA3⟩, ⟨hB2, hB3⟩, h⟩ := mem_T5.1 hz
        have g := hgood _ hz
        have h18 : 1 * A ^ 2 + 5 * B ^ 2 = 18 * M := by rw [h]; ring
        have ho := s9_odd g hA2 hB2
        have ht := s9_three g h18 h9
        have hn := s9_norm g h
        exact mem_T5.2 ⟨⟨ho.1, ht.1⟩, ⟨ho.2, ht.2⟩, hn⟩
      · rintro ⟨A, B⟩ hz
        obtain ⟨⟨hA2, hA3⟩, ⟨hB2, hB3⟩, h⟩ := mem_T5.1 hz
        have g := hgood _ hz
        have h18 : 1 * A ^ 2 + 5 * B ^ 2 = 18 * M := by rw [h]; ring
        exact s9_s9 g (s9_three g h18 h9).2
  · rw [card_invol s5]
    · have hset : (T5 N).filter (fun z => s5 z = z) =
          ((range (N + 1)).filter (fun w => w % 2 = 1 ∧ w ^ 2 = N)).image (fun w => (w, w)) ∪
          ((range (N + 1)).filter (fun w => w % 2 = 1 ∧ 5 * w ^ 2 = N)).image
            (fun w => (5 * w, w)) := by
        ext ⟨A, B⟩
        simp only [mem_filter, mem_T5, mem_union, mem_image, mem_range, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨hA2, hA3⟩, ⟨hB2, hB3⟩, h⟩, hs⟩
          rcases (s5_fix hA3 hB3).1 hs with rfl | rfl
          · have hN : A ^ 2 = N := by linarith
            exact Or.inl ⟨A, ⟨by nlinarith, hA2, hN⟩, rfl, rfl⟩
          · have hN : 5 * B ^ 2 = N := by nlinarith
            exact Or.inr ⟨B, ⟨by nlinarith, hB2, hN⟩, rfl, rfl⟩
        · rintro (⟨w, ⟨_, hw, hn⟩, rfl, rfl⟩ | ⟨w, ⟨_, hw, hn⟩, rfl, rfl⟩)
          · have h3w : w % 3 ≠ 0 := by
              intro h
              obtain ⟨w', rfl⟩ : 3 ∣ w := Nat.dvd_of_mod_eq_zero h
              apply h3; rw [← hn]
              have : (3 * w') ^ 2 = 3 * (3 * w' ^ 2) := by ring
              omega
            exact ⟨⟨⟨hw, h3w⟩, ⟨hw, h3w⟩, by rw [← hn]; ring⟩, (s5_fix h3w h3w).2 (Or.inl rfl)⟩
          · have h3w : w % 3 ≠ 0 := by
              intro h
              obtain ⟨w', rfl⟩ : 3 ∣ w := Nat.dvd_of_mod_eq_zero h
              apply h3; rw [← hn]
              have : 5 * (3 * w') ^ 2 = 3 * (15 * w' ^ 2) := by ring
              omega
            have h5w : 5 * w % 3 ≠ 0 := by omega
            exact ⟨⟨⟨by omega, h5w⟩, ⟨hw, h3w⟩, by rw [← hn]; ring⟩,
              (s5_fix h5w h3w).2 (Or.inr rfl)⟩
      rw [hset, card_union_of_disjoint]
      · rw [card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
          card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
        have one : ∀ c : ℕ, 0 < c → (((range (N + 1)).filter
            (fun u => u % 2 = 1 ∧ c * u ^ 2 = N)).card : ZMod 2) =
            if ∃ u, u % 2 = 1 ∧ c * u ^ 2 = N then 1 else 0 := by
          intro c hc
          split_ifs with h
          · obtain ⟨u, hu, hn⟩ := h
            have : (range (N + 1)).filter (fun u => u % 2 = 1 ∧ c * u ^ 2 = N) = {u} := by
              ext x
              simp only [mem_filter, mem_range, mem_singleton]
              constructor
              · rintro ⟨_, _, hx⟩; exact sq_inj' hc (hx.trans hn.symm)
              · rintro rfl
                refine ⟨?_, hu, hn⟩
                have : x ≤ c * x ^ 2 := (Nat.le_self_pow (by norm_num) _).trans
                  (Nat.le_mul_of_pos_left _ hc)
                omega
            rw [this]; simp
          · rw [filter_eq_empty_iff.2]
            · simp
            · intro u _ hu; exact h ⟨u, hu⟩
        push_cast
        have o1 := one 1 one_pos
        have o5 := one 5 (by norm_num)
        simp only [one_mul] at o1
        rw [o1, o5]
      · rw [disjoint_left]
        rintro ⟨u, v⟩ h1 h2
        simp only [mem_image, mem_filter, Prod.mk.injEq] at h1 h2
        obtain ⟨a, ⟨_, ha, _⟩, rfl, rfl⟩ := h1
        obtain ⟨b, _, h3, h4⟩ := h2
        omega
    · rintro ⟨A, B⟩ hz
      obtain ⟨⟨hA2, hA3⟩, ⟨hB2, hB3⟩, h⟩ := mem_T5.1 hz
      have hn := s5_norm hA3 hB3 h
      have ho := s5_odd hA3 hB3 hA2 hB2
      have hd := div3 (x := (s5 (A, B)).1) (y := (s5 (A, B)).2) (N := N) (by linarith) h3
      exact mem_T5.2 ⟨⟨ho.1, hd.1⟩, ⟨ho.2, hd.2⟩, hn⟩
    · rintro ⟨A, B⟩ hz
      obtain ⟨⟨hA2, hA3⟩, ⟨hB2, hB3⟩, h⟩ := mem_T5.1 hz
      have hn := s5_norm hA3 hB3 h
      have hd := div3 (x := (s5 (A, B)).1) (y := (s5 (A, B)).2) (N := N) (by linarith) h3
      exact s5_s5 hA3 hB3 hd.1 hd.2

end theta5
end BN

namespace BN
section rel
open PowerSeries
open scoped Classical

/-- `Δ` mod 2. -/
noncomputable def dl : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => if n % 2 = 1 ∧ n.sqrt ^ 2 = n then 1 else 0

def Odd' (u : ℕ) : Prop := u % 2 = 1

lemma dl_eq : dl = th Odd' 1 := by
  ext n
  simp only [dl, th, coeff_mk, Odd', one_mul]
  congr 1
  rw [eq_iff_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨n.sqrt, ?_, h2⟩
    by_contra h
    have h0 : n.sqrt % 2 = 0 := by omega
    obtain ⟨m, hm⟩ : 2 ∣ n.sqrt := Nat.dvd_of_mod_eq_zero h0
    rw [hm] at h2
    have : n = 2 * (2 * m ^ 2) := by rw [← h2]; ring
    omega
  · rintro ⟨u, hu, rfl⟩
    refine ⟨?_, by rw [Nat.sqrt_eq']⟩
    rw [Nat.pow_mod, hu]

/-- `f(q) ↦ f(q^m)`. -/
noncomputable def ex (m : ℕ) : PowerSeries (ZMod 2) →ₐ[ZMod 2] PowerSeries (ZMod 2) :=
  if h : m ≠ 0 then PowerSeries.expand m h else AlgHom.id _ _

lemma ex_coeff {m : ℕ} (hm : 0 < m) (f : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff n (ex m f) = if m ∣ n then coeff (n / m) f else 0 := by
  unfold ex
  rw [dif_pos hm.ne', PowerSeries.coeff_expand]

lemma ex_X {m : ℕ} (hm : 0 < m) : ex m (X : PowerSeries (ZMod 2)) = X ^ m := by
  unfold ex
  rw [dif_pos hm.ne', PowerSeries.expand_X]

lemma ex_ex {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (f : PowerSeries (ZMod 2)) :
    ex a (ex b f) = ex (a * b) f := by
  ext n
  rw [ex_coeff ha, ex_coeff (Nat.mul_pos ha hb)]
  by_cases h : a ∣ n
  · obtain ⟨m, rfl⟩ := h
    rw [if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ ha, ex_coeff hb,
      Nat.mul_div_mul_left _ _ ha]
    simp only [Nat.mul_dvd_mul_iff_left ha]
  · rw [if_neg h, if_neg fun h' => h (dvd_trans (dvd_mul_right _ _) h')]

lemma ex_inj {m : ℕ} (hm : 0 < m) : Function.Injective (ex m) := by
  intro f g h
  ext n
  have := congrArg (coeff (m * n)) h
  rwa [ex_coeff hm, ex_coeff hm, if_pos (dvd_mul_right _ _), if_pos (dvd_mul_right _ _),
    Nat.mul_div_cancel_left _ hm] at this

lemma ex_th {m : ℕ} (hm : 0 < m) (P : ℕ → Prop) (w : ℕ) : ex m (th P w) = th P (m * w) := by
  ext n
  rw [ex_coeff hm]
  simp only [th, coeff_mk]
  by_cases h : m ∣ n
  · obtain ⟨k, rfl⟩ := h
    rw [if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hm]
    congr 1
    rw [eq_iff_iff]
    constructor
    · rintro ⟨u, hu, h⟩; exact ⟨u, hu, by rw [← h]; ring⟩
    · rintro ⟨u, hu, h⟩
      refine ⟨u, hu, Nat.eq_of_mul_eq_mul_left hm ?_⟩
      rw [← h]; ring
  · rw [if_neg h, if_neg]
    rintro ⟨u, _, rfl⟩
    exact h ⟨w * u ^ 2, by ring⟩

/-- Frobenius. -/
lemma frob (f : PowerSeries (ZMod 2)) : f ^ 2 = ex 2 f := by
  ext n
  rw [sq, coeff_mul, ex_coeff two_pos]
  have hsplit := sum_filter_add_sum_filter_not (antidiagonal n) (fun x => x.1 = x.2)
    (fun x => coeff x.1 f * coeff x.2 f)
  have h0 : ∑ x ∈ (antidiagonal n).filter (fun x => ¬ x.1 = x.2), coeff x.1 f * coeff x.2 f = 0 := by
    refine sum_involution (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
    · intro x _
      rw [mul_comm (coeff x.2 f)]
      exact CharTwo.add_self_eq_zero _
    · intro x hx _ h
      exact (mem_filter.1 hx).2 (congrArg Prod.snd h)
    · intro x hx
      obtain ⟨h1, h2⟩ := mem_filter.1 hx
      rw [mem_filter]
      rw [HasAntidiagonal.mem_antidiagonal] at h1 ⊢
      exact ⟨by rw [add_comm]; exact h1, fun h => h2 h.symm⟩
    · intro x _; rfl
  rw [← hsplit, h0, add_zero]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    have : (antidiagonal (2 * m)).filter (fun x => x.1 = x.2) = {(m, m)} := by
      ext ⟨a, b⟩
      simp only [mem_filter, HasAntidiagonal.mem_antidiagonal, mem_singleton, Prod.mk.injEq]
      omega
    rw [this, sum_singleton, Nat.mul_div_cancel_left _ two_pos]
    have : ∀ c : ZMod 2, c * c = c := by decide
    exact this _
  · rw [filter_eq_empty_iff.2, sum_empty]
    rintro ⟨a, b⟩ hx h'
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    simp only at hx h'
    exact h ⟨a, by omega⟩

lemma frob4 (f : PowerSeries (ZMod 2)) : f ^ 4 = ex 4 f := by
  rw [show f ^ 4 = (f ^ 2) ^ 2 by ring, frob, frob, ex_ex two_pos two_pos]
  norm_num

/-- The pentagonal series mod 2. -/
noncomputable def E1 : PowerSeries (ZMod 2) := pentagonalSeries (ZMod 2)

lemma E1_coeff (m : ℕ) : coeff m E1 = if m ∈ Set.range pentagonal then 1 else 0 := by
  unfold E1
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rw [coeff_pentagonalSeries_pentagonal]
    rcases Int.even_or_odd k with h | h
    · rw [Int.negOnePow_even _ h]; simp
    · rw [Int.negOnePow_odd _ h]; decide
  · exact coeff_pentagonalSeries_eq_zero _ h

lemma thQ3 : th Q3 1 = X * ex 24 E1 := by
  ext n
  cases n with
  | zero =>
    simp only [th, coeff_mk, coeff_zero_X_mul]
    rw [if_neg]
    rintro ⟨u, ⟨hu, _⟩, h⟩
    have : u = 0 := by
      have : u ^ 2 = 0 := by omega
      exact pow_eq_zero_iff (by norm_num) |>.1 this
    omega
  | succ n =>
    rw [coeff_succ_X_mul, ex_coeff (by norm_num)]
    simp only [th, coeff_mk, E1_coeff]
    have key : (∃ u, Q3 u ∧ 1 * u ^ 2 = n + 1) ↔ 24 ∣ n ∧ n / 24 ∈ Set.range pentagonal := by
      constructor
      · rintro ⟨u, ⟨h2, h3⟩, hu⟩
        obtain ⟨k, hk⟩ : ∃ k : ℤ, (u : ℤ) = 6 * k - 1 ∨ (u : ℤ) = -(6 * k - 1) := by
          have : u % 6 = 1 ∨ u % 6 = 5 := by omega
          rcases this with h | h
          · exact ⟨-(u / 6 : ℕ), Or.inr (by omega)⟩
          · exact ⟨(u / 6 : ℕ) + 1, Or.inl (by omega)⟩
        have hp := two_mul_natCast_pentagonal k
        have hn : (n : ℤ) = 24 * pentagonal k := by
          have hu' : ((u : ℤ)) ^ 2 = n + 1 := by exact_mod_cast (by linarith : u ^ 2 = n + 1)
          have e : ((u : ℤ)) ^ 2 = (6 * k - 1) ^ 2 := by rcases hk with h | h <;> rw [h] <;> ring
          have : (6 * k - 1) ^ 2 = 12 * (k * (3 * k - 1)) + 1 := by ring
          rw [e, this, ← hp] at hu'
          linarith
        have hn' : n = 24 * pentagonal k := by exact_mod_cast hn
        rw [hn']
        exact ⟨dvd_mul_right _ _, k, by rw [Nat.mul_div_cancel_left _ (by norm_num)]⟩
      · rintro ⟨⟨m, rfl⟩, k, hk⟩
        rw [Nat.mul_div_cancel_left _ (by norm_num)] at hk
        have hp := two_mul_natCast_pentagonal k
        refine ⟨(6 * k - 1).natAbs, ⟨by omega, by omega⟩, ?_⟩
        zify
        rw [sq_abs, ← hk]
        linear_combination (-12 : ℤ) * hp
    by_cases h : 24 ∣ n
    · simp only [key, h, true_and, if_true]
    · rw [if_neg h, if_neg fun h' => h (key.1 h').1]

lemma L3a : th Q3 1 * th Odd' 3 = th Q3 4 := by
  ext n
  rw [th_mul one_pos three_pos]
  have := lvl3 (fun u => u % 3 ≠ 0) (by
    intro u v u' v' hu hv h h3 h3'
    apply h3
    obtain ⟨w, rfl⟩ : 3 ∣ u' := Nat.dvd_of_mod_eq_zero h3'
    have : 3 ∣ u ^ 2 := ⟨3 * w ^ 2 + v' ^ 2 - v ^ 2, by
      have : u ^ 2 + 3 * v ^ 2 = 3 * (3 * w ^ 2 + v' ^ 2) := by
        rw [one_mul] at h; rw [h]; ring
      omega⟩
    exact Nat.mod_eq_zero_of_dvd (Nat.prime_three.dvd_of_dvd_pow this)) n
  have e : prs Q3 Odd' 1 3 n = prs (fun u => u % 2 = 1 ∧ u % 3 ≠ 0) (fun v => v % 2 = 1) 1 3 n := rfl
  rw [e, this]
  simp only [th, coeff_mk]
  have h0 : ¬ ∃ v, (v % 2 = 1 ∧ 3 * v % 3 ≠ 0) ∧ 12 * v ^ 2 = n := by
    rintro ⟨v, ⟨_, h⟩, _⟩
    exact h (Nat.mul_mod_right 3 v)
  rw [if_neg h0, add_zero]
  rfl

lemma L3b : th Odd' 1 * th Odd' 3 = th Odd' 4 + th Odd' 12 := by
  ext n
  rw [th_mul one_pos three_pos, map_add]
  have := lvl3 (fun _ => True) (fun _ _ _ _ _ _ _ _ => trivial) n
  have e : prs Odd' Odd' 1 3 n = prs (fun u => u % 2 = 1 ∧ True) (fun v => v % 2 = 1) 1 3 n := by
    unfold prs Odd'
    simp
  rw [e, this]
  simp only [th, coeff_mk, Odd', and_true]
  rfl

lemma L5 : th Q3 1 * th Q3 5 = th Odd' 6 + th Odd' 30 := by
  ext n
  rw [th_mul one_pos (by norm_num), map_add]
  simp only [th, coeff_mk]
  by_cases h : 6 ∣ n
  · obtain ⟨N, rfl⟩ := h
    have := T5_card N
    unfold T5 at this
    rw [this]
    have k1 : (∃ w, w % 2 = 1 ∧ w ^ 2 = N) ↔ ∃ u, Odd' u ∧ 6 * u ^ 2 = 6 * N := by
      constructor
      · rintro ⟨w, hw, h⟩; exact ⟨w, hw, by rw [h]⟩
      · rintro ⟨w, hw, h⟩; exact ⟨w, hw, by omega⟩
    have k5 : (∃ w, w % 2 = 1 ∧ 5 * w ^ 2 = N) ↔ ∃ u, Odd' u ∧ 30 * u ^ 2 = 6 * N := by
      constructor
      · rintro ⟨w, hw, h⟩; exact ⟨w, hw, by rw [← h]; ring⟩
      · rintro ⟨w, hw, h⟩; exact ⟨w, hw, by omega⟩
    simp only [k1, k5]
  · have e : prs Q3 Q3 1 5 n = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro ⟨A, B⟩ hz
      obtain ⟨⟨hA2, hA3⟩, ⟨hB2, hB3⟩, hn⟩ := (mem_prs one_pos (by norm_num)).1 hz
      apply h
      simp only at hA2 hA3 hB2 hB3 hn
      obtain ⟨a, r, rfl, hr⟩ : ∃ a r, A = 6 * a + r ∧ r < 6 := ⟨A / 6, A % 6, by omega, by omega⟩
      obtain ⟨b, s, rfl, hs⟩ : ∃ b s, B = 6 * b + s ∧ s < 6 := ⟨B / 6, B % 6, by omega, by omega⟩
      have e : 1 * (6 * a + r) ^ 2 + 5 * (6 * b + s) ^ 2 =
          6 * (6 * (a * a) + 2 * (a * r) + 30 * (b * b) + 10 * (b * s)) + (r * r + 5 * (s * s)) := by
        ring
      rw [e] at hn
      generalize 6 * (a * a) + 2 * (a * r) + 30 * (b * b) + 10 * (b * s) = c at hn
      interval_cases r <;> interval_cases s <;> omega
    rw [e, if_neg, if_neg]
    · simp
    · rintro ⟨u, _, rfl⟩; exact h ⟨5 * u ^ 2, by ring⟩
    · rintro ⟨u, _, rfl⟩; exact h ⟨u ^ 2, by ring⟩

lemma X_ne : (X : PowerSeries (ZMod 2)) ≠ 0 := X_ne_zero

lemma E1_ne : E1 ≠ 0 := by
  intro h
  have := E1_coeff 0
  rw [h, if_pos ⟨0, by decide⟩] at this
  simp at this

/-- Jacobi's identity mod 2. -/
lemma dl_E1 : dl = X * ex 8 (E1 ^ 3) := by
  apply ex_inj three_pos
  have h := L3a
  have e4 : th Q3 4 = ex 4 (th Q3 1) := by rw [ex_th (by norm_num)]
  have e3 : th Odd' 3 = ex 3 dl := by rw [dl_eq, ex_th (by norm_num)]
  rw [e4, e3, thQ3, map_mul, ex_X (by norm_num), ex_ex (by norm_num) (by norm_num)] at h
  have hne : (X * ex 24 E1 : PowerSeries (ZMod 2)) ≠ 0 :=
    mul_ne_zero X_ne (by rw [Ne, map_eq_zero_iff _ (ex_inj (by norm_num))]; exact E1_ne)
  apply mul_left_cancel₀ hne
  rw [h, map_mul, ex_X (by norm_num), ex_ex (by norm_num) (by norm_num)]
  have : ex (4 * 24) E1 = ex 24 E1 ^ 4 := by
    rw [frob4, ex_ex (by norm_num) (by norm_num)]
  rw [this, map_pow]
  ring

/-- The level three modular equation. -/
lemma mod_eq3 : (dl + ex 3 dl) ^ 4 = dl * ex 3 dl := by
  rw [show (dl + ex 3 dl) ^ 4 = ((dl + ex 3 dl) ^ 2) ^ 2 by ring, frob, frob,
    ex_ex two_pos two_pos, map_add, ex_ex (by norm_num) (by norm_num), dl_eq,
    ex_th (by norm_num), ex_th (by norm_num), ex_th (by norm_num)]
  exact L3b.symm

lemma Z_eq : dl ^ 2 + ex 5 dl ^ 2 = X ^ 2 * ex 8 (E1 * ex 5 E1) := by
  apply ex_inj three_pos
  have h := L5
  have e5 : th Q3 5 = ex 5 (th Q3 1) := by rw [ex_th (by norm_num)]
  rw [e5, thQ3, map_mul, ex_X (by norm_num), ex_ex (by norm_num) (by norm_num)] at h
  rw [frob, frob, map_add, ex_ex (by norm_num) (by norm_num), ex_ex (by norm_num) (by norm_num),
    ex_ex (by norm_num) (by norm_num), dl_eq, ex_th (by norm_num), ex_th (by norm_num)]
  have e30 : th Odd' (3 * 2 * 5 * 1) = th Odd' 30 := by norm_num
  have e6 : th Odd' (3 * 2 * 1) = th Odd' 6 := by norm_num
  rw [e6, e30, ← h, map_mul, map_pow, ex_X (by norm_num), ex_ex (by norm_num) (by norm_num),
    map_mul, ex_ex (by norm_num) (by norm_num)]
  ring

/-- The level five modular equation. -/
lemma mod_eq5 : (dl ^ 2 + ex 5 dl ^ 2) ^ 3 = dl * ex 5 dl := by
  rw [Z_eq]
  have hY : ex 5 dl = X ^ 5 * ex (5 * 8) (E1 ^ 3) := by
    rw [dl_E1, map_mul, ex_X (by norm_num), ex_ex (by norm_num) (by norm_num)]
  have : ex (5 * 8) (E1 ^ 3) = ex 8 (ex 5 E1) ^ 3 := by
    rw [ex_ex (by norm_num) (by norm_num), map_pow]
  rw [hY, this, dl_E1, map_mul, map_pow]
  ring

end rel
end BN

namespace BN
section disc
open PowerSeries
/- The integral `q`-expansion of the discriminant. The analytic part is adapted from the merged
proof `proofs/RamanujanTau.ramanujan_petersson.R1.H1.lean` of this repository. -/

/-- `X ∏_{i<N} (1 - X^(i+1))^24`. -/
noncomputable def pZ (N : ℕ) : Polynomial ℤ :=
  Polynomial.X * (∏ i ∈ Finset.range N, (1 - Polynomial.X ^ (i + 1))) ^ 24

lemma pZ_stable (k N : ℕ) (h : k ≤ N) (j : ℕ) : (pZ (N + j)).coeff k = (pZ N).coeff k := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← ih]
    have e : pZ (N + (j + 1)) = pZ (N + j) * (1 - Polynomial.X ^ (N + j + 1)) ^ 24 := by
      unfold pZ
      rw [← add_assoc, prod_range_succ, mul_pow]; ring
    have hd : (Polynomial.X ^ (N + j + 1) : Polynomial ℤ) ∣
        (1 - Polynomial.X ^ (N + j + 1)) ^ 24 - 1 ^ 24 := by
      refine dvd_trans ?_ (sub_dvd_pow_sub_pow _ _ 24)
      exact ⟨-1, by ring⟩
    obtain ⟨r, hr⟩ := hd
    have e2 : (1 - Polynomial.X ^ (N + j + 1) : Polynomial ℤ) ^ 24 =
        1 + r * Polynomial.X ^ (N + j + 1) := by linear_combination hr
    rw [e, e2, mul_add, mul_one, ← mul_assoc, Polynomial.coeff_add, Polynomial.coeff_mul_X_pow',
      if_neg (by omega), add_zero]

/-- The integral discriminant series. -/
noncomputable def dI : PowerSeries ℤ := PowerSeries.mk fun k => (pZ k).coeff k

lemma dI_coeff (k N : ℕ) (h : k ≤ N) : coeff k dI = (pZ N).coeff k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [dI, coeff_mk, pZ_stable k k le_rfl]

noncomputable def pN (N : ℕ) : Polynomial ℂ := (pZ N).map (Int.castRingHom ℂ)

lemma pN_coeff (k N : ℕ) (h : k ≤ N) : (pN N).coeff k = ((coeff k dI : ℤ) : ℂ) := by
  rw [pN, Polynomial.coeff_map, dI_coeff k N h]; simp

lemma iter_eval (p : Polynomial ℂ) (k : ℕ) :
    iteratedDeriv k (fun x => p.eval x) = fun x => (Polynomial.derivative^[k] p).eval x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    ext x
    rw [Polynomial.deriv, Function.iterate_succ_apply']

lemma iter_eval_zero (p : Polynomial ℂ) (k : ℕ) :
    iteratedDeriv k (fun x => p.eval x) 0 = (k.factorial : ℂ) * p.coeff k := by
  rw [iter_eval]
  show Polynomial.eval 0 _ = _
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
  simp [Nat.descFactorial_self, nsmul_eq_mul]

lemma const_tluo {f : ℂ → ℂ} {s : Set ℂ} :
    TendstoLocallyUniformlyOn (fun (_ : ℕ) => f) f Filter.atTop s := by
  intro u hu x _
  exact ⟨Set.univ, Filter.univ_mem, Filter.Eventually.of_forall fun _ y _ => refl_mem_uniformity hu⟩

noncomputable def GG (q : ℂ) : ℂ := ∏' i, (1 - q ^ (i + 1))

noncomputable def FF (q : ℂ) : ℂ := q * GG q ^ 24

lemma pN_eval (N : ℕ) (q : ℂ) :
    (pN N).eval q = q * (∏ i ∈ Finset.range N, (1 - q ^ (i + 1))) ^ 24 := by
  simp [pN, pZ, Polynomial.eval_prod, Polynomial.map_prod]

lemma tluo_F : TendstoLocallyUniformlyOn (fun N q => (pN N).eval q) FF Filter.atTop
    (Metric.ball (0 : ℂ) 1) := by
  have hG : ContinuousOn GG (Metric.ball (0 : ℂ) 1) :=
    ModularForm.differentiableOn_tprod_one_sub_pow.continuousOn
  have hP : TendstoLocallyUniformlyOn (fun N q => ∏ i ∈ Finset.range N, (1 - q ^ (i + 1))) GG
      Filter.atTop (Metric.ball (0 : ℂ) 1) :=
    ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn.tendstoLocallyUniformlyOn_finsetRange
  have hpow : ∀ m : ℕ, TendstoLocallyUniformlyOn
      (fun N q => (∏ i ∈ Finset.range N, (1 - q ^ (i + 1))) ^ m) (fun q => GG q ^ m)
      Filter.atTop (Metric.ball (0 : ℂ) 1) := by
    intro m
    induction m with
    | zero => simpa using (const_tluo (f := fun _ => (1 : ℂ)))
    | succ m ih =>
      have := ih.mul₀ hP (hG.pow m) hG
      convert this using 1
      · ext N q
        simp [pow_succ]
      · ext q
        simp [pow_succ]
  have := (const_tluo (f := fun q : ℂ => q)).mul₀ (hpow 24) continuousOn_id (hG.pow 24)
  convert this using 1
  · ext N q
    simp [pN_eval]
  · ext q
    simp [FF]

lemma tluo_iter (k : ℕ) : TendstoLocallyUniformlyOn
    (fun N => iteratedDeriv k (fun q => (pN N).eval q)) (iteratedDeriv k FF) Filter.atTop
    (Metric.ball (0 : ℂ) 1) := by
  induction k with
  | zero => simpa using tluo_F
  | succ k ih =>
    simp only [iteratedDeriv_succ]
    exact ih.deriv (Filter.Eventually.of_forall fun N => by
      rw [iter_eval]; exact (Polynomial.differentiable _).differentiableOn) Metric.isOpen_ball

lemma iter_FF_zero (k : ℕ) :
    iteratedDeriv k FF 0 = (k.factorial : ℂ) * ((coeff k dI : ℤ) : ℂ) := by
  have h := (tluo_iter k).tendsto_at (Metric.mem_ball_self (one_pos : (0 : ℝ) < 1))
  have h2 : ∀ᶠ N in Filter.atTop, iteratedDeriv k (fun q => (pN N).eval q) 0 =
      (k.factorial : ℂ) * ((coeff k dI : ℤ) : ℂ) := by
    filter_upwards [Filter.eventually_ge_atTop k] with N hN
    rw [iter_eval_zero, pN_coeff k N hN]
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr' (h2.mono fun N h => h.symm))

lemma cusp_eq : UpperHalfPlane.cuspFunction 1 ModularForm.discriminant =ᶠ[nhds 0] FF := by
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (one_pos : (0 : ℝ) < 1))]
    with q hq
  rw [ModularForm.discriminant_cuspFunction_eqOn hq]
  simp only [FF, GG]
  rw [(ModularForm.multipliable_one_sub_pow (by simpa using hq)).tprod_pow]

lemma iter_eventually {f g : ℂ → ℂ} (h : f =ᶠ[nhds 0] g) (k : ℕ) :
    iteratedDeriv k f =ᶠ[nhds 0] iteratedDeriv k g := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    simp only [iteratedDeriv_succ]
    exact ih.deriv

lemma disc_int : IntQ ModularForm.discriminant dI := by
  unfold IntQ
  ext n
  rw [UpperHalfPlane.qExpansion_coeff, (iter_eventually cusp_eq n).eq_of_nhds,
    iter_FF_zero, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
    one_mul]
  simp

/-- Truncated Euler product mod 2. -/
noncomputable def pT (N : ℕ) : Polynomial (ZMod 2) := ∏ i ∈ Finset.range N, (1 - Polynomial.X ^ (i + 1))

lemma pT_coe (N : ℕ) : ((pT N : Polynomial (ZMod 2)) : PowerSeries (ZMod 2)) =
    ∏ n ∈ range N, (1 - X ^ (n + 1) : PowerSeries (ZMod 2)) := by
  induction N with
  | zero => simp [pT]
  | succ N ih =>
    rw [prod_range_succ, ← ih]
    have : pT (N + 1) = pT N * (1 - Polynomial.X ^ (N + 1)) := by
      unfold pT; rw [prod_range_succ]
    rw [this, Polynomial.coe_mul]
    congr 1
    push_cast
    rfl

/-- The truncations agree with `E1` up to `X^N`. -/
lemma E1_trunc (N : ℕ) : (X ^ (N + 1) : PowerSeries (ZMod 2)) ∣ E1 - (pT N : PowerSeries (ZMod 2)) := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, sub_eq_zero]
  obtain ⟨s, hs⟩ := eventually_atTop.1 (coeff_prod_one_sub_X_pow_eventually_eq (ZMod 2) m)
  have hM : s ⊆ range (N + (s.sup id + 1)) := by
    intro x hx
    have : x ≤ s.sup id := le_sup (f := id) hx
    rw [mem_range]; omega
  have h1 := hs _ hM
  rw [← pT_coe, Polynomial.coeff_coe] at h1
  rw [E1, ← h1, Polynomial.coeff_coe]
  generalize s.sup id + 1 = j
  induction j with
  | zero => rfl
  | succ j ih =>
    have : pT (N + (j + 1)) = pT (N + j) * (1 - Polynomial.X ^ (N + j + 1)) := by
      unfold pT; rw [← add_assoc, prod_range_succ]
    rw [this, mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow',
      if_neg (by omega), sub_zero, ih]

lemma ex8 (f : PowerSeries (ZMod 2)) : f ^ 8 = ex 8 f := by
  rw [show f ^ 8 = (f ^ 4) ^ 2 by ring, frob4, frob, ex_ex (by norm_num) (by norm_num)]

lemma dI_red : red dI = dl := by
  rw [dl_E1, map_pow, ← ex8]
  ext k
  rw [red_coeff, dI_coeff k k le_rfl]
  have h1 : (((pZ k).coeff k : ℤ) : ZMod 2) =
      coeff k ((X : PowerSeries (ZMod 2)) * (pT k : PowerSeries (ZMod 2)) ^ 24) := by
    have e : (pZ k).map (Int.castRingHom (ZMod 2)) = Polynomial.X * pT k ^ 24 := by
      simp [pZ, pT, Polynomial.map_prod]
    have e2 : ((X : PowerSeries (ZMod 2)) * (pT k : PowerSeries (ZMod 2)) ^ 24) =
        ((Polynomial.X * pT k ^ 24 : Polynomial (ZMod 2)) : PowerSeries (ZMod 2)) := by
      rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
    rw [e2, Polynomial.coeff_coe, ← e, Polynomial.coeff_map]
    simp
  rw [h1]
  have h2 : (X ^ (k + 1) : PowerSeries (ZMod 2)) ∣
      X * E1 ^ 24 - X * (pT k : PowerSeries (ZMod 2)) ^ 24 := by
    rw [← mul_sub]
    exact Dvd.dvd.mul_left ((E1_trunc k).trans (sub_dvd_pow_sub_pow _ _ 24)) _
  have h3 := (X_pow_dvd_iff.1 h2) k (by omega)
  rw [map_sub, sub_eq_zero] at h3
  rw [← h3, show (E1 ^ 8) ^ 3 = E1 ^ 24 by ring]

lemma dI_X : ∃ u : PowerSeries ℤ, dI = X * u ∧ constantCoeff u = 1 := by
  have h0 : coeff 0 dI = 0 := by
    rw [dI_coeff 0 0 le_rfl]; simp [pZ]
  have h1 : coeff 1 dI = 1 := by
    rw [dI_coeff 1 1 le_rfl]
    unfold pZ
    rw [Polynomial.coeff_X_mul]
    simp [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  obtain ⟨u, hu⟩ := X_dvd_iff.2 (by simpa using h0 : constantCoeff dI = 0)
  refine ⟨u, hu, ?_⟩
  rw [hu, show (1 : ℕ) = 0 + 1 by rfl, coeff_succ_X_mul] at h1
  simpa using h1

end disc

section stab
open UpperHalfPlane ModularForm PowerSeries
open scoped MatrixGroups

/-- Integral forms of weight `12k` reduce to polynomials of degree `≤ k` in `Δ` mod 2. -/
lemma int_poly (k : ℕ) : ∀ (f : ModularForm 𝒮ℒ ((12 * k : ℕ) : ℤ)) (a : PowerSeries ℤ), IntQ f a →
    ∃ r : Polynomial (ZMod 2), r.natDegree ≤ k ∧ red a = Polynomial.aeval dl r := by
  induction k with
  | zero =>
    intro f a hf
    obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const (F := ModularForm 𝒮ℒ 0) (f.mcast (by simp))
    have hc' : (f : ℍ → ℂ) = Function.const ℍ c := hc
    refine ⟨Polynomial.C ((coeff 0 a : ℤ) : ZMod 2), by simp, ?_⟩
    have hq : qExpansion 1 (f : ℍ → ℂ) = PowerSeries.C c := by
      have h1 : (f : ℍ → ℂ) = c • (1 : ℍ → ℂ) := by
        rw [hc']; ext z; simp
      rw [h1, qExpansion_smul, qExpansion_one]
      · ext n; simp [PowerSeries.coeff_C, PowerSeries.coeff_one]
      · exact ModularFormClass.analyticAt_cuspFunction_zero (1 : ModularForm 𝒮ℒ 0) one_pos
          one_mem_strictPeriods_SL
    have ha : ∀ n, n ≠ 0 → coeff n a = 0 := by
      intro n hn
      have := congrArg (coeff n) (hf.symm.trans hq)
      rw [PowerSeries.coeff_C, if_neg hn, coeff_map] at this
      simpa using this
    ext n
    rw [red_coeff, Polynomial.aeval_C]
    change _ = coeff n (PowerSeries.C ((coeff 0 a : ℤ) : ZMod 2))
    rw [PowerSeries.coeff_C]
    by_cases hn : n = 0
    · rw [if_pos hn, hn]
    · rw [if_neg hn, ha n hn, Int.cast_zero]
  | succ k ih =>
    intro f a hf
    obtain ⟨E, hE⟩ := exists_E4cube
    obtain ⟨g, hg⟩ := exists_pow E _ hE (k + 1)
    set c : ℤ := coeff 0 a with hc
    set b : PowerSeries ℤ := a - PowerSeries.C c * (e4 ^ 3) ^ (k + 1) with hb
    let f' : ModularForm 𝒮ℒ ((12 * (k + 1) : ℕ) : ℤ) := f - (c : ℂ) • g
    have hf' : IntQ f' b := by
      unfold IntQ at *
      have e1 : qExpansion 1 (f' : ℍ → ℂ) = qExpansion 1 f - qExpansion 1 ((c : ℂ) • g : ModularForm 𝒮ℒ _) :=
        ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL f ((c : ℂ) • g)
      have e2 : qExpansion 1 (((c : ℂ) • g : ModularForm 𝒮ℒ ((12 * (k + 1) : ℕ) : ℤ)) : ℍ → ℂ) =
          (c : ℂ) • qExpansion 1 g :=
        ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL (c : ℂ) g
      rw [e1, e2, hf, hg, hb, map_sub, map_mul]
      congr 1
      rw [PowerSeries.map_C, PowerSeries.smul_eq_C_mul]
      rfl
    have hb0 : coeff 0 b = 0 := by
      rw [hb, map_sub, PowerSeries.coeff_C_mul]
      have : coeff 0 ((e4 ^ 3) ^ (k + 1)) = 1 := by
        rw [← pow_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
        simp [e4]
      rw [this, mul_one, sub_self]
    have hcusp : (qExpansion 1 f').coeff 0 = 0 := by
      rw [hf', coeff_map, hb0, map_zero]
    have hdiv := qExpansion_eq_qExpansion_discriminant_mul f' hcusp
    obtain ⟨u, hu, hu1⟩ := dI_X
    obtain ⟨b', hb'⟩ := X_dvd_iff.2 (by simpa using hb0 : constantCoeff b = 0)
    set d : PowerSeries ℤ := b' * invOfUnit u 1 with hd
    have hdb : dI * d = b := by
      rw [hu, hd, hb']
      have : u * invOfUnit u 1 = 1 := mul_invOfUnit u 1 (by simpa using hu1)
      calc X * u * (b' * invOfUnit u 1) = X * b' * (u * invOfUnit u 1) := by ring
        _ = X * b' := by rw [this, mul_one]
    let G : ModularForm 𝒮ℒ ((12 * k : ℕ) : ℤ) :=
      (CuspForm.discriminantEquiv (toCuspForm f' hcusp)).mcast (by push_cast; ring)
    have hG : IntQ G d := by
      unfold IntQ
      have e : qExpansion 1 (G : ℍ → ℂ) =
          qExpansion 1 (CuspForm.discriminantEquiv (toCuspForm f' hcusp)) := rfl
      rw [e]
      have hne : dI.map (Int.castRingHom ℂ) ≠ 0 := by
        intro h
        have := congrArg (coeff 1) h
        rw [coeff_map, hu, show (1 : ℕ) = 0 + 1 by rfl, coeff_succ_X_mul] at this
        simp [hu1] at this
      apply mul_left_cancel₀ hne
      rw [← map_mul, hdb]
      have h1 := disc_int
      unfold IntQ at h1
      rw [← h1, ← hdiv]
      exact hf'
    obtain ⟨r, hr, hrd⟩ := ih G d hG
    refine ⟨Polynomial.C (c : ZMod 2) + Polynomial.X * r, ?_, ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans ?_
      rw [Polynomial.natDegree_C]
      have := Polynomial.natDegree_mul_le (p := (Polynomial.X : Polynomial (ZMod 2))) (q := r)
      have hX := Polynomial.natDegree_X_le (R := ZMod 2)
      omega
    · have ha : a = PowerSeries.C c * (e4 ^ 3) ^ (k + 1) + dI * d := by rw [hdb, hb]; ring
      rw [ha, map_add, map_mul, map_mul, map_pow, map_pow, e4_red, dI_red, hrd, map_add, map_mul,
        Polynomial.aeval_X, Polynomial.aeval_C, one_pow, one_pow, mul_one]
      congr 1
      change PowerSeries.map (Int.castRingHom (ZMod 2)) (PowerSeries.C c) = _
      rw [PowerSeries.map_C]
      rfl

/-- `T_p` mod 2. -/
noncomputable def T (p : ℕ) (f : PowerSeries (ZMod 2)) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => coeff (p * n) f + if p ∣ n then coeff (n / p) f else 0

lemma T_coeff (p : ℕ) (f : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff n (T p f) = coeff (p * n) f + if p ∣ n then coeff (n / p) f else 0 := by
  simp [T]

/-- `T_p` maps powers of `Δ` to polynomials in `Δ`. -/
lemma stab {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    ∃ r : Polynomial (ZMod 2), r.natDegree ≤ k ∧ T p (dl ^ k) = Polynomial.aeval dl r := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨0, by simp, ?_⟩
    ext n
    rw [T_coeff, pow_zero, map_zero, map_zero, PowerSeries.coeff_one, PowerSeries.coeff_one]
    by_cases hn : n = 0
    · subst hn; simp; decide
    · have h1 : p * n ≠ 0 := mul_ne_zero hp.ne_zero hn
      rw [if_neg h1]
      split_ifs with h2 h3
      · exact absurd h3 (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h2) hp.pos).ne'
      · simp
      · simp
  · let Δ : ModularForm 𝒮ℒ 12 := (CuspForm.discriminant : CuspForm 𝒮ℒ 12)
    have hΔ : IntQ Δ dI := disc_int
    obtain ⟨f, hf⟩ := exists_pow Δ dI hΔ k
    obtain ⟨g, hg⟩ := exists_hecke (K := 12 * k) (by omega) f p hp
    let b : PowerSeries ℤ := PowerSeries.mk fun n => coeff (p * n) (dI ^ k) +
      (p : ℤ) ^ (12 * k - 1) * if p ∣ n then coeff (n / p) (dI ^ k) else 0
    have hb : IntQ g b := by
      unfold IntQ
      ext n
      unfold IntQ at hf
      rw [hg n, hf, coeff_map, coeff_map, coeff_map]
      simp only [b, coeff_mk]
      split_ifs <;> simp
    obtain ⟨r, hr, hrb⟩ := int_poly k g b hb
    refine ⟨r, hr, ?_⟩
    rw [← hrb]
    ext n
    have hred : red (dI ^ k) = dl ^ k := by rw [map_pow, dI_red]
    rw [T_coeff, red_coeff, ← hred, red_coeff, red_coeff]
    simp only [b, coeff_mk]
    push_cast
    have hpc : ((p : ZMod 2)) = 1 := by
      have : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two hp2)
      have h := (ZMod.natCast_eq_natCast_iff' p 1 2).2 (by omega)
      simpa using h
    rw [hpc, one_pow, one_mul]

end stab
end BN

namespace BN
section code
/- ### The Nicolas–Serre weight -/

/-- Digit costs. -/
def γd (d : ℕ) : ℕ := if d = 0 then 0 else if d = 1 then 2 else if d = 2 then 3 else 5

/-- The weight `2 n₃ + 3 n₅` of `2x` or `2x+1`. -/
def GW : ℕ → ℕ
  | 0 => 0
  | x + 1 => γd ((x + 1) % 4) + 2 * GW ((x + 1) / 4)
decreasing_by omega

lemma GW_rec (x : ℕ) : GW x = γd (x % 4) + 2 * GW (x / 4) := by
  cases x with
  | zero => simp [GW, γd]
  | succ x => rw [GW]

/-- The weight of `k`. -/
def CW (k : ℕ) : ℕ := GW (k / 2)

/-- Spreading the bits. -/
def Jb : ℕ → ℕ
  | 0 => 0
  | a + 1 => (a + 1) % 2 + 4 * Jb ((a + 1) / 2)
decreasing_by omega

lemma Jb_rec (a : ℕ) : Jb a = a % 2 + 4 * Jb (a / 2) := by
  cases a with
  | zero => simp [Jb]
  | succ a => rw [Jb]

lemma Jb_zero : Jb 0 = 0 := by simp [Jb]

lemma Jb_one : Jb 1 = 1 := by rw [Jb_rec]; simp [Jb]

lemma Jb_two_mul (a : ℕ) : Jb (2 * a) = 4 * Jb a := by
  rw [Jb_rec, Nat.mul_mod_right, Nat.mul_div_cancel_left _ two_pos, zero_add]

lemma Jb_two_mul_add_one (a : ℕ) : Jb (2 * a + 1) = 1 + 4 * Jb a := by
  rw [Jb_rec, show (2 * a + 1) % 2 = 1 by omega, show (2 * a + 1) / 2 = a by omega]

lemma Jb_pow (s : ℕ) : ∀ a, a < 2 ^ s → Jb (2 ^ s + a) = 4 ^ s + Jb a := by
  induction s with
  | zero => intro a ha; have : a = 0 := by omega
            subst this; simp [Jb_zero, Jb_one]
  | succ s ih =>
    intro a ha
    rw [pow_succ] at ha
    rw [Jb_rec, Jb_rec a]
    have e1 : (2 ^ (s + 1) + a) % 2 = a % 2 := by rw [pow_succ]; omega
    have e2 : (2 ^ (s + 1) + a) / 2 = 2 ^ s + a / 2 := by rw [pow_succ]; omega
    rw [e1, e2, ih _ (by omega), pow_succ]; ring

lemma Jb_lt (s : ℕ) : ∀ a, a < 2 ^ s → 3 * Jb a < 4 ^ s := by
  induction s with
  | zero => intro a ha; have : a = 0 := by omega
            subst this; simp [Jb_zero]
  | succ s ih =>
    intro a ha
    rw [pow_succ] at ha
    have := ih (a / 2) (by omega)
    rw [Jb_rec, pow_succ]; omega

/-- The weight of a code. -/
lemma GW_code (a : ℕ) : ∀ b, GW (Jb a + 2 * Jb b) = 2 * a + 3 * b := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro b
  by_cases h : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h; simp [Jb_zero, GW]
  · rw [GW_rec, Jb_rec a, Jb_rec b]
    have e1 : (a % 2 + 4 * Jb (a / 2) + 2 * (b % 2 + 4 * Jb (b / 2))) % 4 = a % 2 + 2 * (b % 2) := by
      omega
    have e2 : (a % 2 + 4 * Jb (a / 2) + 2 * (b % 2 + 4 * Jb (b / 2))) / 4 =
        Jb (a / 2) + 2 * Jb (b / 2) := by omega
    rw [e1, e2]
    by_cases ha : a = 0
    · subst ha
      -- descend on b
      clear e1 e2
      have key : ∀ b, GW (Jb 0 + 2 * Jb b) = 2 * 0 + 3 * b := by
        intro b
        induction b using Nat.strong_induction_on with
        | _ b ihb =>
        by_cases hb : b = 0
        · subst hb; simp [Jb_zero, GW]
        · rw [GW_rec, Jb_zero, Jb_rec b]
          have e1 : (0 + 2 * (b % 2 + 4 * Jb (b / 2))) % 4 = 2 * (b % 2) := by omega
          have e2 : (0 + 2 * (b % 2 + 4 * Jb (b / 2))) / 4 = 0 + 2 * Jb (b / 2) := by omega
          have := ihb (b / 2) (by omega)
          rw [Jb_zero] at this
          rw [e1, e2, this]
          have : b % 2 = 0 ∨ b % 2 = 1 := by omega
          rcases this with h | h <;> rw [h] <;> simp [γd] <;> omega
      have := key (b / 2)
      simp only [Nat.zero_mod, Nat.zero_div, zero_add]
      rw [show Jb 0 = 0 from Jb_zero] at *
      rw [this]
      have : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases this with h | h <;> rw [h] <;> simp [γd] <;> omega
    · rw [ih (a / 2) (by omega) (b / 2)]
      have h1 : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have h2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> simp [γd] <;> omega

/-- Every number is a code. -/
lemma code_surj (x : ℕ) : ∃ a b, x = Jb a + 2 * Jb b := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
  by_cases h : x = 0
  · exact ⟨0, 0, by simp [h, Jb_zero]⟩
  · obtain ⟨a, b, hab⟩ := ih (x / 4) (by omega)
    refine ⟨2 * a + x % 2, 2 * b + x / 2 % 2, ?_⟩
    have e : ∀ c d, d < 2 → Jb (2 * c + d) = d + 4 * Jb c := by
      intro c d hd
      rw [Jb_rec, show (2 * c + d) % 2 = d by omega, show (2 * c + d) / 2 = c by omega]
    rw [e _ _ (by omega), e _ _ (by omega)]
    omega

lemma Jb_inj : Function.Injective Jb := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro b h
  by_cases ha : a = 0
  · subst ha
    by_contra hb
    have key : ∀ b, b ≠ 0 → Jb b ≠ 0 := by
      intro b
      induction b using Nat.strong_induction_on with
      | _ b ihb =>
      intro hb h0
      rw [Jb_rec] at h0
      exact ihb (b / 2) (by omega) (by omega) (by omega)
    exact key b (fun h => hb h.symm) (by rw [← h, Jb_zero])
  · rw [Jb_rec a, Jb_rec b] at h
    have := ih (a / 2) (by omega) (by omega : Jb (a / 2) = Jb (b / 2))
    omega

/-- Odd exponents as codes. -/
def Kc (a b : ℕ) : ℕ := 1 + 2 * Jb a + 4 * Jb b

lemma CW_Kc (a b : ℕ) : CW (Kc a b) = 2 * a + 3 * b := by
  unfold CW Kc
  rw [show (1 + 2 * Jb a + 4 * Jb b) / 2 = Jb a + 2 * Jb b by omega, GW_code]

lemma Kc_odd (a b : ℕ) : Kc a b % 2 = 1 := by unfold Kc; omega

lemma Kc_surj {k : ℕ} (hk : k % 2 = 1) : ∃ a b, k = Kc a b := by
  obtain ⟨a, b, h⟩ := code_surj (k / 2)
  exact ⟨a, b, by unfold Kc; omega⟩

lemma code_inj {a b a' b' : ℕ} (h : Jb a + 2 * Jb b = Jb a' + 2 * Jb b') : a = a' ∧ b = b' := by
  have key : ∀ x y x' y' : ℕ, Jb x + 2 * Jb y = Jb x' + 2 * Jb y' → Jb x = Jb x' := by
    intro x
    induction x using Nat.strong_induction_on with
    | _ x ih =>
    intro y x' y' h
    by_cases hx : x = 0
    · subst hx
      have key0 : ∀ x' y y' : ℕ, 2 * Jb y = Jb x' + 2 * Jb y' → Jb x' = 0 := by
        intro x'
        induction x' using Nat.strong_induction_on with
        | _ x' ih' =>
        intro y y' h
        by_cases hx' : x' = 0
        · rw [hx', Jb_zero]
        · rw [Jb_rec x', Jb_rec y, Jb_rec y'] at h
          have := ih' (x' / 2) (by omega) (y / 2) (y' / 2) (by omega)
          rw [Jb_rec x', this]; omega
      rw [Jb_zero] at h ⊢
      exact (key0 x' y y' (by omega)).symm
    · rw [Jb_rec x, Jb_rec y, Jb_rec x', Jb_rec y'] at h
      have := ih (x / 2) (by omega) (y / 2) (x' / 2) (y' / 2) (by omega)
      rw [Jb_rec x, Jb_rec x', this]; omega
  have h1 := key a b a' b' h
  exact ⟨Jb_inj h1, Jb_inj (by omega)⟩

lemma Kc_inj {a b a' b' : ℕ} (h : Kc a b = Kc a' b') : a = a' ∧ b = b' := by
  unfold Kc at h
  exact code_inj (by omega)

/-- Subadditivity. -/
lemma GW_add : ∀ n x y : ℕ, x + y ≤ n → GW (x + y) ≤ GW x + GW y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x y h
  by_cases h0 : x + y = 0
  · have : x = 0 := by omega
    have : y = 0 := by omega
    subst_vars; simp [GW]
  · rw [GW_rec x, GW_rec y, GW_rec (x + y)]
    have hx : x % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hy : y % 4 < 4 := Nat.mod_lt _ (by norm_num)
    by_cases hc : x % 4 + y % 4 < 4
    · have e1 : (x + y) % 4 = x % 4 + y % 4 := by omega
      have e2 : (x + y) / 4 = x / 4 + y / 4 := by omega
      rw [e1, e2]
      have := ih (x / 4 + y / 4) (by omega) (x / 4) (y / 4) le_rfl
      generalize x % 4 = d at *
      generalize y % 4 = e at *
      have : γd (d + e) ≤ γd d + γd e := by
        interval_cases d <;> interval_cases e <;> simp [γd] <;> omega
      omega
    · have e1 : (x + y) % 4 = x % 4 + y % 4 - 4 := by omega
      have e2 : (x + y) / 4 = (x / 4 + y / 4) + 1 := by omega
      rw [e1, e2]
      have h1 := ih (x / 4 + y / 4) (by omega) (x / 4) (y / 4) le_rfl
      have h2 := ih (x / 4 + y / 4 + 1) (by omega) (x / 4 + y / 4) 1 le_rfl
      have hG1 : GW 1 = 2 := by rw [GW_rec]; simp [GW, γd]
      rw [hG1] at h2
      generalize x % 4 = d at *
      generalize y % 4 = e at *
      have : γd (d + e - 4) + 4 ≤ γd d + γd e := by
        interval_cases d <;> interval_cases e <;> simp [γd] <;> omega
      omega

/-- The bit weight of `2^(i+1)`. -/
def om (i : ℕ) : ℕ := GW (2 ^ i)

lemma om_even (s : ℕ) : om (2 * s) = 2 * 2 ^ s := by
  unfold om
  have := GW_code (2 ^ s) 0
  have h := Jb_pow s 0 (by positivity)
  simp only [add_zero, Jb_zero, mul_zero] at this h
  rw [h] at this
  rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num, this]

lemma om_odd (s : ℕ) : om (2 * s + 1) = 3 * 2 ^ s := by
  unfold om
  have := GW_code 0 (2 ^ s)
  have h := Jb_pow s 0 (by positivity)
  simp only [add_zero, Jb_zero, mul_zero, zero_add] at this h
  rw [h] at this
  rw [pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num, mul_comm, this]

/-- Adding a bit above. -/
lemma GW_top (i : ℕ) : ∀ r, r < 2 ^ i → GW (2 ^ i + r) = om i + GW r := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro r hr
  match i, ih, hr with
  | 0, _, hr =>
    have : r = 0 := by simpa using hr
    subst this
    simp [om, GW]
  | 1, _, hr =>
    have : r = 0 ∨ r = 1 := by omega
    rcases this with rfl | rfl
    · simp [om, GW]
    · have h3 : GW 3 = 5 := by rw [GW_rec]; simp [GW, γd]
      have h2 : GW 2 = 3 := by rw [GW_rec]; simp [GW, γd]
      have h1 : GW 1 = 2 := by rw [GW_rec]; simp [GW, γd]
      simp [om, h1, h2, h3]
  | i + 2, ih, hr =>
    have hp : 2 ^ (i + 2) = 4 * 2 ^ i := by rw [pow_add]; ring
    rw [hp] at hr
    unfold om
    rw [GW_rec (2 ^ (i + 2) + r), GW_rec (2 ^ (i + 2)), GW_rec r, hp]
    have e1 : (4 * 2 ^ i + r) % 4 = r % 4 := by omega
    have e2 : (4 * 2 ^ i + r) / 4 = 2 ^ i + r / 4 := by omega
    have e3 : (4 * 2 ^ i) % 4 = 0 := by omega
    have e4 : (4 * 2 ^ i) / 4 = 2 ^ i := by omega
    rw [e1, e2, e3, e4, ih i (by omega) (r / 4) (by omega)]
    unfold om
    simp [γd]; ring

/-- Adding a bit that is already present costs less. -/
lemma GW_strict (i : ℕ) : ∀ x, x / 2 ^ i % 2 = 1 → GW (x + 2 ^ i) + 1 ≤ GW x + om i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro x hx
  match i, ih, hx with
  | 0, _, hx =>
    simp only [pow_zero, Nat.div_one] at hx ⊢
    have ho : om 0 = 2 := om_even 0
    rw [ho, GW_rec x, GW_rec (x + 1)]
    have : x % 4 = 1 ∨ x % 4 = 3 := by omega
    rcases this with h | h
    · rw [h, show (x + 1) % 4 = 2 by omega, show (x + 1) / 4 = x / 4 by omega]
      simp [γd]; omega
    · rw [h, show (x + 1) % 4 = 0 by omega, show (x + 1) / 4 = x / 4 + 1 by omega]
      have h2 := GW_add _ (x / 4) 1 le_rfl
      have hG1 : GW 1 = 2 := by rw [GW_rec]; simp [GW, γd]
      simp [γd]; omega
  | 1, _, hx =>
    simp only [pow_one] at hx ⊢
    have ho : om 1 = 3 := om_odd 0
    rw [ho, GW_rec x, GW_rec (x + 2)]
    have : x % 4 = 2 ∨ x % 4 = 3 := by omega
    have h2 := GW_add _ (x / 4) 1 le_rfl
    have hG1 : GW 1 = 2 := by rw [GW_rec]; simp [GW, γd]
    rcases this with h | h
    · rw [h, show (x + 2) % 4 = 0 by omega, show (x + 2) / 4 = x / 4 + 1 by omega]
      simp [γd]; omega
    · rw [h, show (x + 2) % 4 = 1 by omega, show (x + 2) / 4 = x / 4 + 1 by omega]
      simp [γd]; omega
  | i + 2, ih, hx =>
    have hp : 2 ^ (i + 2) = 4 * 2 ^ i := by rw [pow_add]; ring
    have hx' : x / 4 / 2 ^ i % 2 = 1 := by
      rw [Nat.div_div_eq_div_mul, ← hp]; exact hx
    have h1 := ih i (by omega) (x / 4) hx'
    have ho : om (i + 2) = 2 * om i := by
      unfold om
      rw [GW_rec (2 ^ (i + 2)), hp, show (4 * 2 ^ i) % 4 = 0 by omega,
        show (4 * 2 ^ i) / 4 = 2 ^ i by omega]
      simp [γd]
    rw [ho, hp, GW_rec x, GW_rec (x + 4 * 2 ^ i), show (x + 4 * 2 ^ i) % 4 = x % 4 by omega,
      show (x + 4 * 2 ^ i) / 4 = x / 4 + 2 ^ i by omega]
    omega

end code
end BN

namespace BN
section ops
open PowerSeries

/- ### `T_p` on power series -/

noncomputable def U (p : ℕ) (f : PowerSeries (ZMod 2)) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => coeff (p * n) f

lemma U_coeff (p : ℕ) (f : PowerSeries (ZMod 2)) (n : ℕ) : coeff n (U p f) = coeff (p * n) f := by
  simp [U]

lemma T_eq {p : ℕ} (hp : 0 < p) (f : PowerSeries (ZMod 2)) : T p f = U p f + ex p f := by
  ext n; rw [T_coeff, map_add, U_coeff, ex_coeff hp]

lemma U_add (p : ℕ) (f g : PowerSeries (ZMod 2)) : U p (f + g) = U p f + U p g := by
  ext n; simp [U_coeff]

lemma T_add {p : ℕ} (hp : 0 < p) (f g : PowerSeries (ZMod 2)) : T p (f + g) = T p f + T p g := by
  rw [T_eq hp, T_eq hp, T_eq hp, U_add, map_add]; ring

lemma T_zero {p : ℕ} (hp : 0 < p) : T p 0 = 0 := by
  ext n; rw [T_coeff]; simp

/-- The projection formula. -/
lemma U_proj {p : ℕ} (hp : 0 < p) (g h : PowerSeries (ZMod 2)) : U p (ex p g * h) = g * U p h := by
  ext n
  rw [U_coeff, coeff_mul, coeff_mul]
  have h1 : ∑ x ∈ antidiagonal (p * n), coeff x.1 (ex p g) * coeff x.2 h =
      ∑ x ∈ (antidiagonal (p * n)).filter (fun x => p ∣ x.1), coeff (x.1 / p) g * coeff x.2 h := by
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    rw [ex_coeff hp]
    split_ifs <;> simp
  rw [h1]
  symm
  refine sum_bij (fun x _ => (p * x.1, p * x.2)) ?_ ?_ ?_ ?_
  · intro x hx
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    rw [mem_filter, HasAntidiagonal.mem_antidiagonal]
    exact ⟨by rw [← hx]; ring, dvd_mul_right _ _⟩
  · intro x _ y _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hp h.1) (Nat.eq_of_mul_eq_mul_left hp h.2)
  · rintro ⟨i, j⟩ hx
    rw [mem_filter, HasAntidiagonal.mem_antidiagonal] at hx
    obtain ⟨h1, ⟨i', rfl⟩⟩ := hx
    simp only at h1
    have hle : i' ≤ n := Nat.le_of_mul_le_mul_left (by omega) hp
    refine ⟨(i', n - i'), ?_, ?_⟩
    · rw [HasAntidiagonal.mem_antidiagonal]; omega
    · simp only [Prod.mk.injEq, true_and]
      rw [Nat.mul_sub]; omega
  · intro x _
    rw [U_coeff, Nat.mul_div_cancel_left _ hp]

lemma T_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (f : PowerSeries (ZMod 2)) : T p (f ^ 2) = T p f ^ 2 := by
  rw [frob, frob]
  have hco : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2)
  ext n
  rw [T_coeff, ex_coeff two_pos, ex_coeff two_pos, ex_coeff two_pos]
  by_cases h : 2 ∣ n
  · obtain ⟨m, rfl⟩ := h
    have e1 : 2 ∣ p * (2 * m) := ⟨p * m, by ring⟩
    rw [if_pos e1, if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ two_pos, T_coeff,
      show p * (2 * m) / 2 = p * m by rw [show p * (2 * m) = 2 * (p * m) by ring]; omega]
    by_cases hpm : p ∣ m
    · obtain ⟨l, rfl⟩ := hpm
      have e2 : p ∣ 2 * (p * l) := ⟨2 * l, by ring⟩
      have e3 : 2 * (p * l) / p = 2 * l := by
        rw [show 2 * (p * l) = p * (2 * l) by ring, Nat.mul_div_cancel_left _ hp.pos]
      rw [if_pos e2, e3, if_pos (dvd_mul_right _ _), if_pos (dvd_mul_right _ _),
        Nat.mul_div_cancel_left _ two_pos, Nat.mul_div_cancel_left _ hp.pos]
    · have e2 : ¬ p ∣ 2 * m := fun h => hpm ((Nat.Coprime.dvd_mul_left hco.symm).1 h)
      rw [if_neg e2, if_neg hpm]
  · have e1 : ¬ 2 ∣ p * n := fun h' => h ((Nat.Coprime.dvd_mul_left hco).1 h')
    rw [if_neg e1, if_neg h, zero_add]
    split_ifs with h2 h3
    · exact absurd (h3.trans (Nat.div_dvd_of_dvd h2)) h
    · rfl
    · rfl

/-- `T_p T_q = T_q T_p`. -/
lemma T_comm {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (f : PowerSeries (ZMod 2)) :
    T p (T q f) = T q (T p f) := by
  by_cases hpq : p = q
  · subst hpq; rfl
  have hco : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  ext n
  simp only [T_coeff]
  have a1 : (q ∣ p * n) ↔ q ∣ n := Nat.Coprime.dvd_mul_left hco.symm
  have a2 : (p ∣ q * n) ↔ p ∣ n := Nat.Coprime.dvd_mul_left hco
  by_cases h1 : p ∣ n <;> by_cases h2 : q ∣ n
  · obtain ⟨m, rfl⟩ := hco.mul_dvd_of_dvd_of_dvd h1 h2
    have e1 : p * (p * q * m) / q = p * (p * m) := by
      rw [show p * (p * q * m) = q * (p * (p * m)) by ring, Nat.mul_div_cancel_left _ hq.pos]
    have e2 : q * (p * q * m) / p = q * (q * m) := by
      rw [show q * (p * q * m) = p * (q * (q * m)) by ring, Nat.mul_div_cancel_left _ hp.pos]
    have e3 : p * q * m / p = q * m := by
      rw [mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    have e4 : p * q * m / q = p * m := by
      rw [show p * q * m = q * (p * m) by ring, Nat.mul_div_cancel_left _ hq.pos]
    rw [if_pos (a1.2 h2), if_pos h1, if_pos (a2.2 h1), if_pos h2, e1, e2, e3, e4,
      if_pos (dvd_mul_right q m), if_pos (dvd_mul_right p m), Nat.mul_div_cancel_left _ hq.pos,
      Nat.mul_div_cancel_left _ hp.pos, show q * (p * (p * q * m)) = p * (q * (p * q * m)) by ring]
    have e5 : q * (q * m) = q * (q * m) := rfl
    rw [show q * (q * m) = q * (q * m) from rfl]
    ring
  · obtain ⟨m, rfl⟩ := h1
    have h3 : ¬ q ∣ m := fun h => h2 (h.mul_left p)
    have e2 : q * (p * m) / p = q * m := by
      rw [show q * (p * m) = p * (q * m) by ring, Nat.mul_div_cancel_left _ hp.pos]
    rw [if_neg (fun h => h2 (a1.1 h)), if_pos (dvd_mul_right _ _), if_neg h2,
      if_pos (a2.2 (dvd_mul_right _ _)), Nat.mul_div_cancel_left _ hp.pos, if_neg h3, e2,
      show q * (p * (p * m)) = p * (q * (p * m)) by ring]
    ring
  · obtain ⟨m, rfl⟩ := h2
    have h3 : ¬ p ∣ m := fun h => h1 (h.mul_left q)
    have e2 : p * (q * m) / q = p * m := by
      rw [show p * (q * m) = q * (p * m) by ring, Nat.mul_div_cancel_left _ hq.pos]
    rw [if_neg (fun h => h1 (a2.1 h)), if_pos (dvd_mul_right _ _), if_neg h1,
      if_pos (a1.2 (dvd_mul_right _ _)), Nat.mul_div_cancel_left _ hq.pos, if_neg h3, e2,
      show q * (p * (q * m)) = p * (q * (q * m)) by ring]
    ring
  · rw [if_neg (fun h => h2 (a1.1 h)), if_neg h1, if_neg (fun h => h1 (a2.1 h)), if_neg h2,
      show q * (p * n) = p * (q * n) by ring]

lemma T_one {p : ℕ} (hp : 0 < p) : T p 1 = 0 := by
  ext n
  rw [T_coeff, map_zero, PowerSeries.coeff_one, PowerSeries.coeff_one]
  by_cases hn : n = 0
  · subst hn; simp; decide
  · rw [if_neg (mul_ne_zero hp.ne' hn)]
    split_ifs with h2 h3
    · exact absurd h3 (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h2) hp).ne'
    · simp
    · simp

open scoped Classical in
lemma dl_coeff (n : ℕ) : coeff n dl = if ∃ u, u % 2 = 1 ∧ u ^ 2 = n then 1 else 0 := by
  rw [dl_eq]; simp only [th, coeff_mk, Odd', one_mul]

lemma T_dl {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : T p dl = 0 := by
  have hpo : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two hp2)
  ext n
  rw [T_coeff, dl_coeff, dl_coeff, map_zero]
  have key : (∃ u, u % 2 = 1 ∧ u ^ 2 = p * n) ↔ p ∣ n ∧ ∃ u, u % 2 = 1 ∧ u ^ 2 = n / p := by
    constructor
    · rintro ⟨u, hu, h⟩
      obtain ⟨v, rfl⟩ : p ∣ u := hp.dvd_of_dvd_pow (by rw [h]; exact dvd_mul_right _ _)
      have hn : n = p * v ^ 2 := by
        apply Nat.eq_of_mul_eq_mul_left hp.pos; rw [← h]; ring
      refine ⟨⟨_, hn⟩, v, ?_, ?_⟩
      · by_contra hv
        have : v % 2 = 0 := by omega
        rw [Nat.mul_mod, this] at hu
        simp at hu
      · rw [hn, Nat.mul_div_cancel_left _ hp.pos]
    · rintro ⟨⟨m, rfl⟩, u, hu, h⟩
      rw [Nat.mul_div_cancel_left _ hp.pos] at h
      refine ⟨p * u, by rw [Nat.mul_mod, hpo, hu], by rw [← h]; ring⟩
  by_cases h : p ∣ n
  · rw [if_pos h]
    have e : (∃ u, u % 2 = 1 ∧ u ^ 2 = p * n) ↔ ∃ u, u % 2 = 1 ∧ u ^ 2 = n / p :=
      key.trans ⟨And.right, fun x => ⟨h, x⟩⟩
    by_cases h2 : ∃ u, u % 2 = 1 ∧ u ^ 2 = n / p
    · rw [if_pos (e.2 h2), if_pos h2]; decide
    · rw [if_neg (fun h3 => h2 (e.1 h3)), if_neg h2, add_zero]
  · rw [if_neg h, if_neg (fun h' => h (key.1 h').1), add_zero]

/-- `dl^k` is supported on `n ≡ k mod 8`, `n ≥ k`, with coefficient one at `k`. -/
lemma dl_pow (k : ℕ) : (∀ n, coeff n (dl ^ k) ≠ 0 → n % 8 = k % 8 ∧ k ≤ n) ∧ coeff k (dl ^ k) = 1 := by
  induction k with
  | zero =>
    constructor
    · intro n hn
      rw [pow_zero, PowerSeries.coeff_one] at hn
      have : n = 0 := by by_contra h; rw [if_neg h] at hn; exact hn rfl
      subst this; simp
    · simp
  | succ k ih =>
    have hd : ∀ n, coeff n dl ≠ 0 → n % 8 = 1 ∧ 1 ≤ n := by
      intro n hn
      rw [dl_coeff] at hn
      have : ∃ u, u % 2 = 1 ∧ u ^ 2 = n := by by_contra h; rw [if_neg h] at hn; exact hn rfl
      obtain ⟨u, hu, rfl⟩ := this
      obtain ⟨v, rfl⟩ : ∃ v, u = 2 * v + 1 := ⟨u / 2, by omega⟩
      obtain ⟨c, hc⟩ := Nat.even_mul_succ_self v
      have : (2 * v + 1) ^ 2 = 8 * c + 1 := by
        have : (2 * v + 1) ^ 2 = 4 * (v * (v + 1)) + 1 := by ring
        rw [this, hc]; ring
      omega
    constructor
    · intro n hn
      rw [pow_succ, coeff_mul] at hn
      obtain ⟨x, hx, hne⟩ := exists_ne_zero_of_sum_ne_zero hn
      rw [HasAntidiagonal.mem_antidiagonal] at hx
      have h1 := ih.1 x.1 (left_ne_zero_of_mul hne)
      have h2 := hd x.2 (right_ne_zero_of_mul hne)
      omega
    · rw [pow_succ, coeff_mul, sum_eq_single (k, 1)]
      · rw [ih.2, dl_coeff, if_pos ⟨1, by norm_num, by norm_num⟩, one_mul]
      · rintro ⟨i, j⟩ hx hne
        rw [HasAntidiagonal.mem_antidiagonal] at hx
        simp only at hx ⊢
        by_contra h
        have h1 := ih.1 i (left_ne_zero_of_mul h)
        have h2 := hd j (right_ne_zero_of_mul h)
        apply hne
        rw [Prod.mk.injEq]; omega
      · intro h
        exact absurd (HasAntidiagonal.mem_antidiagonal.2 (by rfl : (k, 1).1 + (k, 1).2 = k + 1)) h

lemma aeval_dl (r : Polynomial (ZMod 2)) : Polynomial.aeval dl r = r.sum fun k c => PowerSeries.C c * dl ^ k := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.sum_over_range]
  · refine sum_congr rfl fun k _ => ?_
    rw [PowerSeries.smul_eq_C_mul]
  · simp

/-- Leading coefficients. -/
lemma aeval_coeff_low (r : Polynomial (ZMod 2)) (n : ℕ) (h : ∀ j < n, r.coeff j ≠ 0 → n % 8 ≠ j % 8) :
    coeff n (Polynomial.aeval dl r) = r.coeff n := by
  rw [Polynomial.aeval_eq_sum_range, map_sum]
  by_cases hn : n ≤ r.natDegree
  · rw [sum_eq_single n]
    · rw [map_smul, (dl_pow n).2, smul_eq_mul, mul_one]
    · intro j _ hj
      rw [map_smul, smul_eq_mul]
      by_contra hne
      have h1 := (dl_pow j).1 n (right_ne_zero_of_mul hne)
      exact h j (lt_of_le_of_ne h1.2 hj) (left_ne_zero_of_mul hne) h1.1
    · intro h'; exact absurd (mem_range.2 (by omega)) h'
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sum_eq_zero]
    intro j hj
    rw [mem_range] at hj
    rw [map_smul, smul_eq_mul]
    by_contra hne
    have h1 := (dl_pow j).1 n (right_ne_zero_of_mul hne)
    exact h j (by omega) (left_ne_zero_of_mul hne) h1.1

lemma aeval_inj {r s : Polynomial (ZMod 2)} (h : Polynomial.aeval dl r = Polynomial.aeval dl s) : r = s := by
  by_contra hne
  have hd : r - s ≠ 0 := sub_ne_zero.2 hne
  have h0 : Polynomial.aeval dl (r - s) = 0 := by rw [map_sub, h, sub_self]
  have hN := Polynomial.mem_support_iff.1 (Polynomial.natTrailingDegree_mem_support_of_nonzero hd)
  have := aeval_coeff_low (r - s) (r - s).natTrailingDegree (by
    intro j hj hj'
    exact absurd (Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hj) hj')
  rw [h0, map_zero] at this
  exact hN this.symm

/-- Small powers. -/
lemma T_small {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) (hk : k ≤ 7) :
    T p (dl ^ k) = ∑ n ∈ range (k + 1), PowerSeries.C (coeff n (T p (dl ^ k))) * dl ^ n := by
  obtain ⟨r, hr, h⟩ := stab hp hp2 k
  have hc : ∀ n ≤ 7, coeff n (T p (dl ^ k)) = r.coeff n := by
    intro n hn
    rw [h]
    refine aeval_coeff_low r n fun j hj _ => by omega
  conv_lhs => rw [h, Polynomial.aeval_eq_sum_range' (n := k + 1) (by omega)]
  refine sum_congr rfl fun n hn => ?_
  rw [mem_range] at hn
  rw [hc n (by omega), PowerSeries.smul_eq_C_mul]

/-- `T_3`. -/
noncomputable def t3 : ℕ → Polynomial (ZMod 2)
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => Polynomial.X
  | k + 4 => Polynomial.X * t3 (k + 1) + Polynomial.X ^ 4 * t3 k

/-- `T_5`. -/
noncomputable def t5 : ℕ → Polynomial (ZMod 2)
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => Polynomial.X
  | k + 6 => Polynomial.X ^ 2 * t5 (k + 4) + Polynomial.X ^ 4 * t5 (k + 2) +
      Polynomial.X ^ 6 * t5 k + Polynomial.X * t5 (k + 1)

lemma twoA (a : PowerSeries (ZMod 2)) : a + a = 0 := by
  ext n; rw [map_add, map_zero]; exact CharTwo.add_self_eq_zero _

lemma T3_rec (k : ℕ) : T 3 (dl ^ (k + 4)) = dl * T 3 (dl ^ (k + 1)) + dl ^ 4 * T 3 (dl ^ k) := by
  have h := mod_eq3
  set Y := ex 3 dl with hY
  have hq : (dl + Y) ^ 4 = dl ^ 4 + Y ^ 4 := by
    rw [frob4, frob4, frob4, map_add]
  rw [hq] at h
  have hXX : ∀ a : PowerSeries (ZMod 2), a + a = 0 := twoA
  have hY4 : Y ^ 4 = dl * Y + dl ^ 4 := by linear_combination h - hXX (dl ^ 4)
  have hX4 : dl ^ 4 = Y * dl + Y ^ 4 := by linear_combination h - hXX (Y ^ 4)
  rw [T_eq three_pos, T_eq three_pos, T_eq three_pos, map_pow, map_pow, map_pow, ← hY]
  have hU : U 3 (dl ^ (k + 4)) = dl * U 3 (dl ^ (k + 1)) + dl ^ 4 * U 3 (dl ^ k) := by
    have e : dl ^ (k + 4) = ex 3 dl * dl ^ (k + 1) + ex 3 (dl ^ 4) * dl ^ k := by
      rw [map_pow, ← hY, pow_add, hX4]; ring
    rw [e, U_add, U_proj three_pos, U_proj three_pos]
  rw [hU, pow_add Y k 4, hY4]
  ring

lemma T5_rec (k : ℕ) : T 5 (dl ^ (k + 6)) = dl ^ 2 * T 5 (dl ^ (k + 4)) + dl ^ 4 * T 5 (dl ^ (k + 2)) +
    dl ^ 6 * T 5 (dl ^ k) + dl * T 5 (dl ^ (k + 1)) := by
  have h := mod_eq5
  have h5 : 0 < 5 := by norm_num
  set Y := ex 5 dl with hY
  have hXX : ∀ a : PowerSeries (ZMod 2), a + a = 0 := twoA
  have hY6 : Y ^ 6 = dl ^ 2 * Y ^ 4 + dl ^ 4 * Y ^ 2 + dl ^ 6 + dl * Y := by
    linear_combination h - hXX (dl ^ 6) - 2 * hXX (dl ^ 4 * Y ^ 2) - 2 * hXX (dl ^ 2 * Y ^ 4)
  have hX6 : dl ^ 6 = Y ^ 2 * dl ^ 4 + Y ^ 4 * dl ^ 2 + Y ^ 6 + Y * dl := by
    linear_combination h - hXX (Y ^ 6) - 2 * hXX (dl ^ 4 * Y ^ 2) - 2 * hXX (dl ^ 2 * Y ^ 4)
  rw [T_eq h5, T_eq h5, T_eq h5, T_eq h5, T_eq h5, map_pow, map_pow, map_pow, map_pow, map_pow, ← hY]
  have hU : U 5 (dl ^ (k + 6)) = dl ^ 2 * U 5 (dl ^ (k + 4)) + dl ^ 4 * U 5 (dl ^ (k + 2)) +
      dl ^ 6 * U 5 (dl ^ k) + dl * U 5 (dl ^ (k + 1)) := by
    have e : dl ^ (k + 6) = ex 5 (dl ^ 2) * dl ^ (k + 4) + ex 5 (dl ^ 4) * dl ^ (k + 2) +
        ex 5 (dl ^ 6) * dl ^ k + ex 5 dl * dl ^ (k + 1) := by
      rw [map_pow, map_pow, map_pow, ← hY, pow_add dl k 6, hX6]; ring
    rw [e, U_add, U_add, U_add, U_proj h5, U_proj h5, U_proj h5, U_proj h5]
  rw [hU, pow_add Y k 6, hY6]
  ring

lemma T3_eq (k : ℕ) : T 3 (dl ^ k) = Polynomial.aeval dl (t3 k) := by
  have hp : Nat.Prime 3 := Nat.prime_three
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  match k, ih with
  | 0, _ => simp [t3, T_one]
  | 1, _ => simp [t3, T_dl hp]
  | 2, _ => rw [T_sq hp (by norm_num), T_dl hp (by norm_num)]; simp [t3]
  | 3, _ =>
    rw [T_small hp (by norm_num) 3 (by norm_num)]
    have c : ∀ n, coeff n (T 3 (dl ^ 3)) = if n = 1 then 1 else coeff n (T 3 (dl ^ 3)) := by
      intro n; split_ifs with h
      · subst h; rw [T_coeff, if_neg (by norm_num), add_zero]; exact (dl_pow 3).2
      · rfl
    have z : ∀ n, n ≤ 3 → n ≠ 1 → coeff n (T 3 (dl ^ 3)) = 0 := by
      intro n hn h1
      rw [T_coeff]
      by_contra hne
      have : coeff (3 * n) (dl ^ 3) ≠ 0 ∨ (3 ∣ n ∧ coeff (n / 3) (dl ^ 3) ≠ 0) := by
        by_contra hc
        push Not at hc
        apply hne
        rw [hc.1]
        split_ifs with h3
        · rw [hc.2 h3, add_zero]
        · rw [add_zero]
      rcases this with h | ⟨h3, h⟩
      · have := (dl_pow 3).1 _ h; omega
      · have := (dl_pow 3).1 _ h; omega
    have c1 : coeff 1 (T 3 (dl ^ 3)) = 1 := by rw [c 1, if_pos rfl]
    simp only [sum_range_succ, range_zero, sum_empty, z 0 (by norm_num) (by norm_num),
      z 2 (by norm_num) (by norm_num), z 3 (by norm_num) (by norm_num), c1, map_zero, map_one,
      zero_mul, add_zero, zero_add, one_mul, pow_one, t3, Polynomial.aeval_X]
  | k + 4, ih =>
    rw [T3_rec, ih (k + 1) (by omega), ih k (by omega)]
    simp [t3]

lemma T5_eq (k : ℕ) : T 5 (dl ^ k) = Polynomial.aeval dl (t5 k) := by
  have hp : Nat.Prime 5 := Nat.prime_five
  have zz : ∀ j n, (coeff (5 * n) (dl ^ j) = 0) → (5 ∣ n → coeff (n / 5) (dl ^ j) = 0) →
      coeff n (T 5 (dl ^ j)) = 0 := by
    intro j n h1 h2
    rw [T_coeff, h1]
    split_ifs with h
    · rw [h2 h, add_zero]
    · rw [add_zero]
  have nz : ∀ j n, (n % 8 ≠ j % 8 ∨ n < j) → coeff n (dl ^ j) = 0 := by
    intro j n h
    by_contra hne
    have := (dl_pow j).1 n hne
    omega
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  match k, ih with
  | 0, _ => simp [t5, T_one]
  | 1, _ => simp [t5, T_dl hp]
  | 2, _ => rw [T_sq hp (by norm_num), T_dl hp (by norm_num)]; simp [t5]
  | 3, _ =>
    rw [T_small hp (by norm_num) 3 (by norm_num)]
    have z : ∀ n, n ≤ 3 → coeff n (T 5 (dl ^ 3)) = 0 := by
      intro n hn
      exact zz _ _ (nz _ _ (by omega)) (fun _ => nz _ _ (by omega))
    simp only [sum_range_succ, range_zero, sum_empty, z 0 (by norm_num), z 1 (by norm_num),
      z 2 (by norm_num), z 3 (by norm_num), map_zero, zero_mul, add_zero, t5]
  | 4, _ =>
    rw [show dl ^ 4 = (dl ^ 2) ^ 2 by ring, T_sq hp (by norm_num), T_sq hp (by norm_num),
      T_dl hp (by norm_num)]
    simp [t5]
  | 5, _ =>
    rw [T_small hp (by norm_num) 5 (by norm_num)]
    have z : ∀ n, n ≤ 5 → n ≠ 1 → coeff n (T 5 (dl ^ 5)) = 0 := by
      intro n hn h1
      exact zz _ _ (nz _ _ (by omega)) (fun _ => nz _ _ (by omega))
    have c1 : coeff 1 (T 5 (dl ^ 5)) = 1 := by
      rw [T_coeff, if_neg (by norm_num), add_zero]; exact (dl_pow 5).2
    simp only [sum_range_succ, range_zero, sum_empty, z 0 (by norm_num) (by norm_num),
      z 2 (by norm_num) (by norm_num), z 3 (by norm_num) (by norm_num),
      z 4 (by norm_num) (by norm_num), z 5 (by norm_num) (by norm_num), c1, map_zero, map_one,
      zero_mul, add_zero, zero_add, one_mul, pow_one, t5, Polynomial.aeval_X]
  | k + 6, ih =>
    rw [T5_rec, ih (k + 4) (by omega), ih (k + 2) (by omega), ih k (by omega), ih (k + 1) (by omega)]
    simp [t5]

end ops
end BN

namespace BN
section filt
open Polynomial

/- ### The filtration -/

/-- Polynomials all of whose exponents have weight `≤ c`. -/
def L (c : ℤ) : Submodule (ZMod 2) (Polynomial (ZMod 2)) where
  carrier := {r | ∀ j, r.coeff j ≠ 0 → (CW j : ℤ) ≤ c}
  zero_mem' := by intro j h; simp at h
  add_mem' := by
    intro a b ha hb j h
    rw [coeff_add] at h
    by_cases h1 : a.coeff j = 0
    · exact hb j (by intro h2; rw [h1, h2, add_zero] at h; exact h rfl)
    · exact ha j h1
  smul_mem' := by
    intro c a ha j h
    rw [coeff_smul] at h
    exact ha j (right_ne_zero_of_smul h)

lemma mem_L {c : ℤ} {r : Polynomial (ZMod 2)} : r ∈ L c ↔ ∀ j, r.coeff j ≠ 0 → (CW j : ℤ) ≤ c :=
  Iff.rfl

lemma L_mono {c d : ℤ} (h : c ≤ d) {r : Polynomial (ZMod 2)} (hr : r ∈ L c) : r ∈ L d :=
  fun j hj => (hr j hj).trans h

lemma X_mem {c : ℤ} {j : ℕ} (h : (CW j : ℤ) ≤ c) : (X ^ j : Polynomial (ZMod 2)) ∈ L c := by
  intro i hi
  rw [coeff_X_pow] at hi
  have : i = j := by by_contra h'; rw [if_neg h'] at hi; exact hi rfl
  rw [this]; exact h

lemma mulX {c d : ℤ} {m : ℕ} {r : Polynomial (ZMod 2)} (hr : r ∈ L c)
    (h : ∀ j, r.coeff j ≠ 0 → (CW (j + m) : ℤ) ≤ CW j + d) : X ^ m * r ∈ L (c + d) := by
  intro j hj
  rw [coeff_X_pow_mul'] at hj
  by_cases hm : m ≤ j
  · rw [if_pos hm] at hj
    have h1 := hr _ hj
    have h2 := h _ hj
    rw [Nat.sub_add_cancel hm] at h2
    linarith
  · rw [if_neg hm] at hj; exact absurd rfl hj

lemma CW_add_even (j β : ℕ) : CW (j + 2 * β) ≤ CW j + GW β := by
  unfold CW
  rw [show (j + 2 * β) / 2 = j / 2 + β by omega]
  exact GW_add _ _ _ le_rfl

lemma CW_succ_even {j : ℕ} (h : j % 2 = 0) : CW (j + 1) = CW j := by
  unfold CW; congr 1; omega

lemma GW_one : GW 1 = 2 := by rw [GW_rec]; simp [GW, γd]
lemma GW_two : GW 2 = 3 := by rw [GW_rec]; simp [GW, γd]

lemma CW_succ (j : ℕ) : CW (j + 1) ≤ CW j + 2 := by
  unfold CW
  by_cases h : j % 2 = 0
  · rw [show (j + 1) / 2 = j / 2 by omega]; omega
  · rw [show (j + 1) / 2 = j / 2 + 1 by omega]
    have := GW_add _ (j / 2) 1 le_rfl
    rw [GW_one] at this; exact this

lemma CW_top {i r : ℕ} (hr : r < 2 * 2 ^ i) : CW (2 * 2 ^ i + r) = om i + CW r := by
  unfold CW
  rw [show (2 * 2 ^ i + r) / 2 = 2 ^ i + r / 2 by omega, GW_top i (r / 2) (by omega)]

lemma CW_strict {i j : ℕ} (h : j / 2 / 2 ^ i % 2 = 1) : CW (j + 2 * 2 ^ i) + 1 ≤ CW j + om i := by
  unfold CW
  rw [show (j + 2 * 2 ^ i) / 2 = j / 2 + 2 ^ i by omega]
  exact GW_strict i _ h

lemma mul_even {c : ℤ} (β : ℕ) {r : Polynomial (ZMod 2)} (hr : r ∈ L c) :
    X ^ (2 * β) * r ∈ L (c + GW β) :=
  mulX hr fun j _ => by exact_mod_cast CW_add_even j β

lemma mul_pow2 {c : ℤ} (i : ℕ) {r : Polynomial (ZMod 2)} (hr : r ∈ L c) :
    X ^ (2 * 2 ^ i) * r ∈ L (c + om i) := mul_even (2 ^ i) hr

/- ### Linear functionals attached to recursive sequences -/

/-- `Y^k ↦ τ k`, linear over `F₂[x]`. -/
noncomputable def φ (τ : ℕ → Polynomial (ZMod 2)) :
    Polynomial (Polynomial (ZMod 2)) →ₗ[Polynomial (ZMod 2)] Polynomial (ZMod 2) :=
  Polynomial.lsum fun k => LinearMap.toSpanSingleton _ _ (τ k)

lemma φ_mono (τ : ℕ → Polynomial (ZMod 2)) (c : Polynomial (ZMod 2)) (k : ℕ) :
    φ τ (C c * X ^ k) = c * τ k := by
  unfold φ
  rw [Polynomial.lsum_apply, C_mul_X_pow_eq_monomial, Polynomial.sum_monomial_index]
  · simp
  · simp

lemma φ_C (τ : ℕ → Polynomial (ZMod 2)) (c : Polynomial (ZMod 2)) (P : Polynomial (Polynomial (ZMod 2))) :
    φ τ (C c * P) = c * φ τ P := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

lemma φ_X (τ : ℕ → Polynomial (ZMod 2)) (k : ℕ) : φ τ (X ^ k) = τ k := by
  have := φ_mono τ 1 k
  simpa using this

lemma φ_kill {τ : ℕ → Polynomial (ZMod 2)} {rel : Polynomial (Polynomial (ZMod 2))}
    (h : ∀ k, φ τ (X ^ k * rel) = 0) (P : Polynomial (Polynomial (ZMod 2))) : φ τ (P * rel) = 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_assoc, φ_C, h, mul_zero]

/-- Level three relation. -/
noncomputable def rel3 : Polynomial (Polynomial (ZMod 2)) := X ^ 4 + C X * X + C (X ^ 4)

lemma φ_rel3 (k : ℕ) : φ t3 (X ^ k * rel3) = 0 := by
  have e : (X ^ k * rel3 : Polynomial (Polynomial (ZMod 2))) =
      X ^ (k + 4) + C X * X ^ (k + 1) + C (X ^ 4) * X ^ k := by
    unfold rel3; ring
  rw [e, map_add, map_add, φ_X, φ_mono, φ_mono, t3]
  have h2 : ∀ a : Polynomial (ZMod 2), a + a = 0 := fun a => CharTwo.add_self_eq_zero a
  linear_combination h2 (X * t3 (k + 1)) + h2 (X ^ 4 * t3 k)

/-- The recursion at scale `2^i`. -/
lemma t3_scale (i r : ℕ) :
    t3 (4 * 2 ^ i + r) = X ^ (2 ^ i) * t3 (2 ^ i + r) + X ^ (4 * 2 ^ i) * t3 r := by
  have h := φ_kill φ_rel3 (X ^ r * rel3 ^ (2 ^ i - 1))
  have hpow : rel3 ^ (2 ^ i - 1) * rel3 = rel3 ^ (2 ^ i) := by
    rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow]
  have hrel : rel3 ^ (2 ^ i) = X ^ (4 * 2 ^ i) + C (X ^ (2 ^ i)) * X ^ (2 ^ i) + C (X ^ (4 * 2 ^ i)) := by
    unfold rel3
    rw [add_pow_char_pow, add_pow_char_pow, mul_pow, ← pow_mul, ← C_pow, ← C_pow, ← pow_mul]
  rw [mul_assoc, hpow, hrel] at h
  have e : (X ^ r * (X ^ (4 * 2 ^ i) + C (X ^ (2 ^ i)) * X ^ (2 ^ i) + C (X ^ (4 * 2 ^ i))) :
      Polynomial (Polynomial (ZMod 2))) =
      X ^ (4 * 2 ^ i + r) + C (X ^ (2 ^ i)) * X ^ (2 ^ i + r) + C (X ^ (4 * 2 ^ i)) * X ^ r := by
    rw [pow_add, pow_add]; ring
  rw [e, map_add, map_add, φ_X, φ_mono, φ_mono] at h
  have h2 : ∀ a : Polynomial (ZMod 2), a + a = 0 := fun a => CharTwo.add_self_eq_zero a
  linear_combination h - h2 (X ^ (2 ^ i) * t3 (2 ^ i + r)) - h2 (X ^ (4 * 2 ^ i) * t3 r)

lemma t3_one : t3 1 = 0 := by simp [t3]
lemma t3_three : t3 3 = X := by simp [t3]
lemma t3_five : t3 5 = 0 := by rw [show (5 : ℕ) = 1 + 4 by rfl, t3]; simp [t3]
lemma t3_seven : t3 7 = X ^ 5 := by
  rw [show (7 : ℕ) = 3 + 4 by rfl, t3, show (3 + 1 : ℕ) = 0 + 4 by rfl, t3]
  simp [t3]; ring

lemma CW_three : CW 3 = 2 := by unfold CW; exact GW_one
lemma CW_five : CW 5 = 3 := by unfold CW; exact GW_two
lemma CW_one : CW 1 = 0 := by simp [CW, GW]
lemma CW_seven : CW 7 = 5 := by
  unfold CW
  rw [show 7 / 2 = 3 by norm_num, GW_rec]; simp [GW, γd]

/-- Decomposition by the top bit. -/
lemma top_bit {k : ℕ} (hk : 8 ≤ k) : ∃ i r, 1 ≤ i ∧ r < 4 * 2 ^ i ∧ k = 4 * 2 ^ i + r := by
  refine ⟨Nat.log 2 k - 2, k - 2 ^ Nat.log 2 k, ?_, ?_, ?_⟩
  · have : 3 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by norm_num) (by omega)
    omega
  all_goals
    have h3 : 3 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have e : 4 * 2 ^ (Nat.log 2 k - 2) = 2 ^ Nat.log 2 k := by
      rw [show 4 = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    have h1 := Nat.pow_log_le_self 2 (by omega : k ≠ 0)
    have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) k
    rw [pow_succ] at h2
    omega

lemma om_two (i : ℕ) : om (i + 2) = 2 * om i := by
  unfold om
  rw [GW_rec (2 ^ (i + 2)), show 2 ^ (i + 2) = 4 * 2 ^ i by rw [pow_add]; ring,
    show (4 * 2 ^ i) % 4 = 0 by omega, show (4 * 2 ^ i) / 4 = 2 ^ i by omega]
  simp [γd]

/-- `T_3` lowers the weight by two on odd powers. -/
lemma F3 (k : ℕ) (hk : k % 2 = 1) : t3 k ∈ L ((CW k : ℤ) - 2) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  by_cases h8 : k < 8
  · have : k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · rw [t3_one]; exact (L _).zero_mem
    · rw [t3_three, CW_three, ← pow_one X]; exact X_mem (by rw [CW_one]; norm_num)
    · rw [t3_five]; exact (L _).zero_mem
    · rw [t3_seven, CW_seven]; exact X_mem (by rw [CW_five]; norm_num)
  · obtain ⟨i, r, hi, hr, rfl⟩ := top_bit (by omega : 8 ≤ k)
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have e1 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
    have e4 : 4 * 2 ^ (j + 1) = 2 * 2 ^ (j + 2) := by rw [pow_succ, pow_succ, pow_succ]; ring
    have hro : r % 2 = 1 := by omega
    have hCW : CW (4 * 2 ^ (j + 1) + r) = 2 * om j + CW r := by
      rw [e4, CW_top (by rw [← e4]; exact hr), om_two]
    rw [t3_scale, hCW]
    have hpos : 0 < 2 ^ j := by positivity
    refine (L _).add_mem ?_ ?_
    · have h1 := ih (2 ^ (j + 1) + r) (by omega) (by omega)
      have h2 : CW (2 ^ (j + 1) + r) ≤ CW r + om j := by
        rw [e1, add_comm]; exact CW_add_even r (2 ^ j)
      have := mul_pow2 j h1
      rw [← e1] at this
      refine L_mono ?_ this
      push_cast; have : (CW (2 ^ (j + 1) + r) : ℤ) ≤ CW r + om j := by exact_mod_cast h2
      linarith
    · have h1 := ih r (by omega) hro
      have := mul_pow2 (j + 2) h1
      rw [← e4] at this
      refine L_mono ?_ this
      rw [om_two]; push_cast; linarith

lemma Jb_div (b s : ℕ) : Jb b / 4 ^ s % 2 = b / 2 ^ s % 2 := by
  induction s generalizing b with
  | zero => simp only [pow_zero, Nat.div_one]; rw [Jb_rec]; omega
  | succ s ih =>
    rw [pow_succ', pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Jb_rec b,
      show (b % 2 + 4 * Jb (b / 2)) / 4 = Jb (b / 2) by omega, ih]

/-- The bit of `n₃` at `s` in `Kc a b`. -/
lemma bit3 (a b s : ℕ) : Kc a b / 2 / 2 ^ (2 * s) % 2 = a / 2 ^ s % 2 := by
  have e : Kc a b / 2 = Jb a + 2 * Jb b := by unfold Kc; omega
  rw [e, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
  have key : ∀ s a b : ℕ, (Jb a + 2 * Jb b) / 4 ^ s % 2 = a / 2 ^ s % 2 := by
    intro s
    induction s with
    | zero => intro a b; simp only [pow_zero, Nat.div_one]; rw [Jb_rec a]; omega
    | succ s ih =>
      intro a b
      rw [pow_succ', pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Jb_rec a,
        Jb_rec b, show (a % 2 + 4 * Jb (a / 2) + 2 * (b % 2 + 4 * Jb (b / 2))) / 4 =
          Jb (a / 2) + 2 * Jb (b / 2) by omega, ih]
  exact key s a b

/-- The bit of `n₅` at `s` in `Kc a b`. -/
lemma bit5 (a b s : ℕ) : Kc a b / 2 / 2 ^ (2 * s + 1) % 2 = b / 2 ^ s % 2 := by
  have e : Kc a b / 2 = Jb a + 2 * Jb b := by unfold Kc; omega
  rw [e, pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num, ← Nat.div_div_eq_div_mul]
  have key : ∀ s a b : ℕ, (Jb a + 2 * Jb b) / 4 ^ s / 2 % 2 = b / 2 ^ s % 2 := by
    intro s
    induction s with
    | zero => intro a b; simp only [pow_zero, Nat.div_one]; rw [Jb_rec a, Jb_rec b]; omega
    | succ s ih =>
      intro a b
      rw [pow_succ', pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Jb_rec a,
        Jb_rec b, show (a % 2 + 4 * Jb (a / 2) + 2 * (b % 2 + 4 * Jb (b / 2))) / 4 =
          Jb (a / 2) + 2 * Jb (b / 2) by omega, ih]
  exact key s a b

lemma Kc_add3 {a s : ℕ} (b : ℕ) (h : a < 2 ^ s) : Kc (2 ^ s + a) b = 2 * 2 ^ (2 * s) + Kc a b := by
  unfold Kc
  rw [Jb_pow s a h, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]; ring

lemma Kc_add5 (a : ℕ) {b s : ℕ} (h : b < 2 ^ s) : Kc a (2 ^ s + b) = 2 * 2 ^ (2 * s + 1) + Kc a b := by
  unfold Kc
  rw [Jb_pow s b h, pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]; ring

/-- Top bit of a code, when it belongs to `n₃` or `n₅`. -/
lemma code_top {a b : ℕ} (h : ¬ (a = 0 ∧ b = 0)) :
    (∃ s a', a = 2 ^ s + a' ∧ a' < 2 ^ s ∧ b < 2 ^ s) ∨
    (∃ s b', b = 2 ^ s + b' ∧ b' < 2 ^ s ∧ a < 2 ^ (s + 1)) := by
  have dec : ∀ n : ℕ, n ≠ 0 → ∃ s n', n = 2 ^ s + n' ∧ n' < 2 ^ s := by
    intro n hn
    refine ⟨Nat.log 2 n, n - 2 ^ Nat.log 2 n, ?_, ?_⟩
    · have := Nat.pow_log_le_self 2 hn; omega
    · have h1 := Nat.pow_log_le_self 2 hn
      have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
      rw [pow_succ] at h2; omega
  by_cases ha : a = 0
  · subst ha
    obtain ⟨s, b', rfl, hb'⟩ := dec b (by tauto)
    exact Or.inr ⟨s, b', rfl, hb', by positivity⟩
  · obtain ⟨s, a', rfl, ha'⟩ := dec a ha
    by_cases hb : b < 2 ^ s
    · exact Or.inl ⟨s, a', rfl, ha', hb⟩
    · have hsp : 0 < 2 ^ s := by positivity
      obtain ⟨s', b', rfl, hb'⟩ := dec b (by omega)
      refine Or.inr ⟨s', b', rfl, hb', ?_⟩
      have hss : s ≤ s' := by
        by_contra hlt
        have : 2 ^ (s' + 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this; omega
      have : 2 ^ (s + 1) ≤ 2 ^ (s' + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ] at this; omega

lemma sub_mem_iff {c : ℤ} {r s : Polynomial (ZMod 2)} (h : s + r ∈ L c) (hr : r ∈ L c) : s ∈ L c := by
  have := (L c).sub_mem h hr; simpa using this

lemma chan (a b : Polynomial (ZMod 2)) : a = b + (a + b) := by
  have := CharTwo.add_self_eq_zero b
  linear_combination -this

lemma Kc_zero : Kc 0 0 = 1 := by simp [Kc, Jb_zero]

/-- `Kc a b` for small codes. -/
lemma Kc_lt {a b s : ℕ} (ha : a < 2 ^ s) (hb : b < 2 ^ s) : Kc a b < 2 * 2 ^ (2 * s) := by
  have h1 := Jb_lt s a ha
  have h2 := Jb_lt s b hb
  unfold Kc
  rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
  omega

lemma Kc_lt' {a b s : ℕ} (ha : a < 2 ^ (s + 1)) (hb : b < 2 ^ s) : Kc a b < 2 * 2 ^ (2 * s + 1) := by
  have h1 := Jb_lt (s + 1) a ha
  have h2 := Jb_lt s b hb
  unfold Kc
  rw [pow_succ] at h1
  rw [pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
  omega

/-- Leading terms of `T_3`. -/
lemma F3lead (n : ℕ) : ∀ a b, Kc a b = n →
    (a = 0 → t3 (Kc a b) ∈ L ((3 * b : ℤ) - 3)) ∧
    (1 ≤ a → t3 (Kc a b) + X ^ Kc (a - 1) b ∈ L ((2 * a + 3 * b : ℤ) - 3)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b hn
  by_cases h0 : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h0
    refine ⟨fun _ => ?_, fun h => absurd h (by norm_num)⟩
    rw [Kc_zero, t3_one]; exact (L _).zero_mem
  rcases code_top h0 with ⟨s, a', rfl, ha', hb⟩ | ⟨s, b', rfl, hb', ha⟩
  · -- top bit in n₃
    have hsp : 0 < 2 ^ s := by positivity
    refine ⟨fun h => absurd h (by omega), fun _ => ?_⟩
    rcases s with _ | s
    · -- k = 3
      have : a' = 0 := by simpa using ha'
      have : b = 0 := by simpa using hb
      subst_vars
      have e1 : Kc (2 ^ 0 + 0) 0 = 3 := by simp [Kc, Jb_zero, Jb_one]
      have e2 : Kc (2 ^ 0 + 0 - 1) 0 = 1 := by simp [Kc, Jb_zero]
      rw [e1, e2, t3_three, pow_one]
      have := CharTwo.add_self_eq_zero (X : Polynomial (ZMod 2))
      rw [this]; exact (L _).zero_mem
    · have hk := Kc_add3 b ha'
      set r := Kc a' b with hr
      have hrlt : r < 2 * 2 ^ (2 * (s + 1)) := Kc_lt ha' hb
      set i := 2 * s + 1 with hi
      have e4 : 2 * 2 ^ (2 * (s + 1)) = 4 * 2 ^ i := by
        rw [hi, show 2 * (s + 1) = 2 * s + 1 + 1 by ring, pow_succ 2 (2 * s + 1)]; ring
      have e1 : 2 ^ i = 2 * 2 ^ (2 * s) := by rw [hi, pow_succ]; ring
      have hCr : (CW r : ℤ) = 2 * a' + 3 * b := by rw [hr, CW_Kc]; push_cast; ring
      have hom : (om (2 * s) : ℤ) = 2 * 2 ^ s := by rw [om_even]; push_cast; ring
      have hom2 : (om (2 * (s + 1)) : ℤ) = 4 * 2 ^ s := by rw [om_even, pow_succ]; push_cast; ring
      have hp : (2 : ℕ) ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
      rw [hk, e4, t3_scale]
      have hpos : 0 < 2 ^ i := by positivity
      rw [hk, e4] at hn
      -- second term
      have second : a' = 0 → X ^ (4 * 2 ^ i) * t3 r ∈
          L ((2 * ((2 ^ (s + 1) + a' : ℕ) : ℤ) + 3 * b) - 3) := by
        intro h
        have h1 := (ih r (by omega) a' b rfl).1 h
        have h2 := mul_pow2 (2 * (s + 1)) h1
        rw [e4, hom2] at h2
        refine L_mono ?_ h2
        rw [h, hp]; push_cast; linarith
      have second' : 1 ≤ a' → X ^ (4 * 2 ^ i) * t3 r + X ^ Kc (2 ^ (s + 1) + a' - 1) b ∈
          L ((2 * ((2 ^ (s + 1) + a' : ℕ) : ℤ) + 3 * b) - 3) := by
        intro h
        have h1 := (ih r (by omega) a' b rfl).2 h
        have h2 := mul_pow2 (2 * (s + 1)) h1
        have e : Kc (2 ^ (s + 1) + a' - 1) b = 2 * 2 ^ (2 * (s + 1)) + Kc (a' - 1) b := by
          rw [← Kc_add3 b (by omega : a' - 1 < 2 ^ (s + 1))]; congr 1; omega
        rw [e, pow_add (X : Polynomial (ZMod 2)), ← e4, ← mul_add]
        rw [hom2] at h2
        refine L_mono ?_ h2
        rw [hp]; push_cast; linarith
      -- first term
      by_cases hbit : a' / 2 ^ s % 2 = 1
      · -- bit present: strictly smaller
        have ha1 : 1 ≤ a' := by
          rcases Nat.eq_zero_or_pos a' with h | h
          · rw [h] at hbit; simp at hbit
          · exact h
        have hst : CW (2 ^ i + r) + 1 ≤ CW r + om (2 * s) := by
          rw [e1, add_comm (2 * 2 ^ (2 * s)) r]
          exact CW_strict (by rw [hr, bit3]; exact hbit)
        have h1 := F3 (2 ^ i + r) (by rw [e1]; have := Kc_odd a' b; omega)
        have h2 := mul_pow2 (2 * s) h1
        rw [← e1, hom] at h2
        rw [add_assoc]
        refine (L _).add_mem (L_mono ?_ h2) (second' ha1)
        have hst' : (CW (2 ^ i + r) : ℤ) + 1 ≤ CW r + om (2 * s) := by exact_mod_cast hst
        rw [hom, hCr] at hst'
        rw [hp]; push_cast; linarith
      · have hlt : a' < 2 ^ s := by
          by_contra h
          apply hbit
          have : a' / 2 ^ s = 1 := by
            rw [Nat.div_eq_iff (by positivity)]; omega
          rw [this]
        have hk2 : 2 ^ i + r = Kc (2 ^ s + a') b := by rw [Kc_add3 b hlt, e1]
        have h1 := (ih (2 ^ i + r) (by omega) (2 ^ s + a') b hk2.symm).2
          (by omega)
        rw [← hk2] at h1
        have h2 := mul_pow2 (2 * s) h1
        rw [← e1, hom] at h2
        have h2' : X ^ 2 ^ i * (t3 (2 ^ i + r) + X ^ Kc (2 ^ s + a' - 1) b) ∈
            L ((2 * ((2 ^ (s + 1) + a' : ℕ) : ℤ) + 3 * b) - 3) := by
          refine L_mono ?_ h2
          rw [hp]; push_cast; linarith
        rw [mul_add, ← pow_add (X : Polynomial (ZMod 2))] at h2'
        rcases Nat.eq_zero_or_pos a' with ha0 | ha1
        · -- the leading term comes from here
          have e : 2 ^ i + Kc (2 ^ s + a' - 1) b = Kc (2 ^ (s + 1) + a' - 1) b := by
            have h3 : 2 ^ (s + 1) + a' - 1 = 2 ^ s + (2 ^ s + a' - 1) := by omega
            rw [h3, Kc_add3 b (by omega : 2 ^ s + a' - 1 < 2 ^ s), e1]
          rw [e] at h2'
          have := (L _).add_mem h2' (second ha0)
          convert this using 1
          ring
        · -- carry: strictly smaller
          have hc : CW (2 ^ i + Kc (2 ^ s + a' - 1) b) + 1 ≤
              CW (Kc (2 ^ s + a' - 1) b) + om (2 * s) := by
            rw [e1, add_comm (2 * 2 ^ (2 * s))]
            refine CW_strict ?_
            rw [bit3]
            have : (2 ^ s + a' - 1) / 2 ^ s = 1 := by
              rw [Nat.div_eq_iff (by positivity)]; omega
            rw [this]
          have hx : (X ^ (2 ^ i + Kc (2 ^ s + a' - 1) b) : Polynomial (ZMod 2)) ∈
              L ((2 * ((2 ^ (s + 1) + a' : ℕ) : ℤ) + 3 * b) - 3) := by
            refine X_mem ?_
            rw [CW_Kc] at hc
            have hom' : om (2 * s) = 2 * 2 ^ s := om_even s
            zify at hc hom'
            rw [hom'] at hc
            have hcast : ((2 ^ s + a' - 1 : ℕ) : ℤ) = 2 ^ s + a' - 1 := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            rw [hcast] at hc
            rw [hp]; push_cast; linarith
          have h3 := sub_mem_iff h2' hx
          rw [add_assoc]
          exact (L _).add_mem h3 (second' ha1)
  · -- top bit in n₅
    have hk := Kc_add5 a hb'
    set r := Kc a b' with hr
    have hrlt : r < 2 * 2 ^ (2 * s + 1) := Kc_lt' ha hb'
    rcases s with _ | s
    · -- k = 5, 7
      have : b' = 0 := by simpa using hb'
      subst this
      have : a = 0 ∨ a = 1 := by simp at ha; omega
      rcases this with rfl | rfl
      · refine ⟨fun _ => ?_, fun h => absurd h (by norm_num)⟩
        have e1 : Kc 0 (2 ^ 0 + 0) = 5 := by simp [Kc, Jb_zero, Jb_one]
        rw [e1, t3_five]; exact (L _).zero_mem
      · refine ⟨fun h => absurd h (by norm_num), fun _ => ?_⟩
        have e1 : Kc 1 (2 ^ 0 + 0) = 7 := by simp [Kc, Jb_one]
        have e2 : Kc (1 - 1) (2 ^ 0 + 0) = 5 := by simp [Kc, Jb_zero, Jb_one]
        rw [e1, e2, t3_seven]
        have := CharTwo.add_self_eq_zero (X ^ 5 : Polynomial (ZMod 2))
        rw [this]; exact (L _).zero_mem
    · set i := 2 * s + 2 with hi
      have e4 : 2 * 2 ^ (2 * (s + 1) + 1) = 4 * 2 ^ i := by
        rw [hi, show 2 * (s + 1) + 1 = 2 * s + 2 + 1 by ring, pow_succ 2 (2 * s + 2)]; ring
      have e1 : 2 ^ i = 2 * 2 ^ (2 * s + 1) := by
        rw [hi, show 2 * s + 2 = 2 * s + 1 + 1 by ring, pow_succ 2 (2 * s + 1)]; ring
      have hCr : (CW r : ℤ) = 2 * a + 3 * b' := by rw [hr, CW_Kc]; push_cast; ring
      have hom : (om (2 * s + 1) : ℤ) = 3 * 2 ^ s := by rw [om_odd]; push_cast; ring
      have hom2 : (om (2 * (s + 1) + 1) : ℤ) = 6 * 2 ^ s := by rw [om_odd, pow_succ]; push_cast; ring
      have hp : (2 : ℕ) ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
      have hpos : 0 < 2 ^ i := by positivity
      rw [hk, e4] at hn
      rw [hk, e4, t3_scale]
      have hro : r % 2 = 1 := Kc_odd a b'
      -- first term is always strictly smaller
      have first : X ^ 2 ^ i * t3 (2 ^ i + r) ∈
          L ((2 * (a : ℤ) + 3 * ((2 ^ (s + 1) + b' : ℕ) : ℤ)) - 3) := by
        by_cases hbit : b' / 2 ^ s % 2 = 1
        · have hst : CW (2 ^ i + r) + 1 ≤ CW r + om (2 * s + 1) := by
            rw [e1, add_comm (2 * 2 ^ (2 * s + 1)) r]
            exact CW_strict (by rw [hr, bit5]; exact hbit)
          have h1 := F3 (2 ^ i + r) (by rw [e1]; omega)
          have h2 := mul_pow2 (2 * s + 1) h1
          rw [← e1, hom] at h2
          refine L_mono ?_ h2
          have hst' : (CW (2 ^ i + r) : ℤ) + 1 ≤ CW r + om (2 * s + 1) := by exact_mod_cast hst
          rw [hom, hCr] at hst'
          rw [hp]; push_cast; linarith
        · have hlt : b' < 2 ^ s := by
            by_contra h
            apply hbit
            have : b' / 2 ^ s = 1 := by
              rw [Nat.div_eq_iff (by positivity)]; omega
            rw [this]
          have hk2 : 2 ^ i + r = Kc a (2 ^ s + b') := by rw [Kc_add5 a hlt, e1]
          have IH := ih (2 ^ i + r) (by omega) a (2 ^ s + b') hk2.symm
          rw [← hk2] at IH
          rcases Nat.eq_zero_or_pos a with ha0 | ha1
          · have h1 := IH.1 ha0
            have h2 := mul_pow2 (2 * s + 1) h1
            rw [← e1, hom] at h2
            refine L_mono ?_ h2
            rw [ha0, hp]; push_cast; linarith
          · have h1 := IH.2 ha1
            have h2 := mul_pow2 (2 * s + 1) h1
            rw [← e1, hom] at h2
            have h2' : X ^ 2 ^ i * (t3 (2 ^ i + r) + X ^ Kc (a - 1) (2 ^ s + b')) ∈
                L ((2 * (a : ℤ) + 3 * ((2 ^ (s + 1) + b' : ℕ) : ℤ)) - 3) := by
              refine L_mono ?_ h2
              rw [hp]; push_cast; linarith
            rw [mul_add, ← pow_add (X : Polynomial (ZMod 2))] at h2'
            refine sub_mem_iff h2' (X_mem ?_)
            have hc : CW (2 ^ i + Kc (a - 1) (2 ^ s + b')) + 1 ≤
                CW (Kc (a - 1) (2 ^ s + b')) + om (2 * s + 1) := by
              rw [e1, add_comm (2 * 2 ^ (2 * s + 1))]
              refine CW_strict ?_
              rw [bit5]
              have : (2 ^ s + b') / 2 ^ s = 1 := by
                rw [Nat.div_eq_iff (by positivity)]; omega
              rw [this]
            rw [CW_Kc] at hc
            have hom' : om (2 * s + 1) = 3 * 2 ^ s := om_odd s
            zify at hc hom'
            rw [hom'] at hc
            have hcast : ((a - 1 : ℕ) : ℤ) = a - 1 := by
              rw [Nat.cast_sub ha1]; push_cast; ring
            rw [hcast] at hc
            rw [hp]; push_cast; linarith
      have IHr := ih r (by omega) a b' rfl
      constructor
      · intro ha0
        have h1 := IHr.1 ha0
        have h2 := mul_pow2 (2 * (s + 1) + 1) h1
        rw [e4, hom2] at h2
        rw [ha0] at first
        refine (L _).add_mem (L_mono ?_ first) (L_mono ?_ h2)
        · push_cast; linarith
        · rw [hp]; push_cast; linarith
      · intro ha1
        have h1 := IHr.2 ha1
        have h2 := mul_pow2 (2 * (s + 1) + 1) h1
        have e : Kc (a - 1) (2 ^ (s + 1) + b') = 2 * 2 ^ (2 * (s + 1) + 1) + Kc (a - 1) b' :=
          Kc_add5 (a - 1) hb'
        rw [e, pow_add (X : Polynomial (ZMod 2)), ← e4, add_assoc, ← mul_add]
        rw [hom2] at h2
        refine (L _).add_mem first (L_mono ?_ h2)
        rw [hp]; push_cast; linarith

end filt
end BN

namespace BN
section five
open Polynomial

/-- Base four digit costs `p, q, p + q`. -/
def Qc (p q : ℕ) : ℕ → ℕ
  | 0 => 0
  | x + 1 => p * ((x + 1) % 2) + q * ((x + 1) / 2 % 2) + 2 * Qc p q ((x + 1) / 4)
decreasing_by omega

lemma Qc_rec (p q x : ℕ) : Qc p q x = p * (x % 2) + q * (x / 2 % 2) + 2 * Qc p q (x / 4) := by
  cases x with
  | zero => simp [Qc]
  | succ x => rw [Qc]

lemma Qc_zero (p q : ℕ) : Qc p q 0 = 0 := by simp [Qc]
lemma Qc_one (p q : ℕ) : Qc p q 1 = p := by rw [Qc_rec]; simp [Qc]
lemma Qc_four (p q : ℕ) : Qc p q 4 = 2 * p := by rw [Qc_rec]; simp [Qc_one]
lemma Qc_two (p q : ℕ) : Qc p q 2 = q := by rw [Qc_rec]; simp [Qc]
lemma Qc_eight (p q : ℕ) : Qc p q 8 = 2 * q := by rw [Qc_rec]; simp [Qc_two]

lemma GW_eq (x : ℕ) : GW x = Qc 2 3 x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
  by_cases h : x = 0
  · subst h; simp [GW, Qc]
  · rw [GW_rec, Qc_rec, ih (x / 4) (by omega)]
    have h4 : x % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have e1 : x % 2 = x % 4 % 2 := by omega
    have e2 : x / 2 % 2 = x % 4 / 2 := by omega
    rw [e1, e2]
    generalize x % 4 = d at *
    interval_cases d <;> simp [γd]

lemma Qc_double (p q : ℕ) (β : ℕ) : Qc p q (2 * β) = Qc q (2 * p) β := by
  induction β using Nat.strong_induction_on with
  | _ β ih =>
  by_cases h : β = 0
  · subst h; simp [Qc]
  · rw [Qc_rec, Qc_rec q (2 * p) β, ← ih (β / 4) (by omega)]
    have e1 : 2 * β % 2 = 0 := by omega
    have e2 : 2 * β / 2 % 2 = β % 2 := by omega
    have e3 : 2 * β / 4 = β / 2 := by omega
    rw [e1, e2, e3, Qc_rec p q (β / 2), Qc_rec p q (2 * (β / 4))]
    have e4 : 2 * (β / 4) % 2 = 0 := by omega
    have e5 : 2 * (β / 4) / 2 % 2 = β / 2 / 2 % 2 := by omega
    have e6 : 2 * (β / 4) / 4 = β / 2 / 4 := by omega
    rw [e4, e5, e6]; ring

lemma Qc_smul (c p q x : ℕ) : Qc (c * p) (c * q) x = c * Qc p q x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
  by_cases h : x = 0
  · subst h; simp [Qc]
  · rw [Qc_rec, Qc_rec p q, ih (x / 4) (by omega)]; ring

lemma Qc_mono {p q p' q' : ℕ} (hp : p ≤ p') (hq : q ≤ q') (x : ℕ) : Qc p q x ≤ Qc p' q' x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
  by_cases h : x = 0
  · subst h; simp [Qc]
  · rw [Qc_rec, Qc_rec p' q']
    have h1 := ih (x / 4) (by omega)
    have h2 := Nat.mul_le_mul_right (x % 2) hp
    have h3 := Nat.mul_le_mul_right (x / 2 % 2) hq
    omega

lemma Qc_add {p q : ℕ} (h1 : p ≤ q) (h2 : q ≤ 2 * p) : ∀ n x y : ℕ, x + y ≤ n →
    Qc p q (x + y) ≤ Qc p q x + Qc p q y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x y h
  by_cases h0 : x + y = 0
  · have : x = 0 := by omega
    have : y = 0 := by omega
    subst_vars; simp [Qc]
  · rw [Qc_rec p q x, Qc_rec p q y, Qc_rec p q (x + y)]
    have e : ∀ z : ℕ, z % 2 = z % 4 % 2 ∧ z / 2 % 2 = z % 4 / 2 := fun z => by omega
    rw [(e x).1, (e x).2, (e y).1, (e y).2, (e (x + y)).1, (e (x + y)).2]
    have hx : x % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hy : y % 4 < 4 := Nat.mod_lt _ (by norm_num)
    by_cases hc : x % 4 + y % 4 < 4
    · have e1 : (x + y) % 4 = x % 4 + y % 4 := by omega
      have e2 : (x + y) / 4 = x / 4 + y / 4 := by omega
      rw [e1, e2]
      have := ih (x / 4 + y / 4) (by omega) (x / 4) (y / 4) le_rfl
      generalize x % 4 = d at *
      generalize y % 4 = e at *
      interval_cases d <;> interval_cases e <;> simp at hc ⊢ <;> omega
    · have e1 : (x + y) % 4 = x % 4 + y % 4 - 4 := by omega
      have e2 : (x + y) / 4 = (x / 4 + y / 4) + 1 := by omega
      rw [e1, e2]
      have h3 := ih (x / 4 + y / 4) (by omega) (x / 4) (y / 4) le_rfl
      have h4 := ih (x / 4 + y / 4 + 1) (by omega) (x / 4 + y / 4) 1 le_rfl
      rw [Qc_one] at h4
      generalize x % 4 = d at *
      generalize y % 4 = e at *
      interval_cases d <;> interval_cases e <;> simp at hc ⊢ <;> omega

/-- The costs. -/
abbrev No := Qc 1 2
abbrev Ne := Qc 1 1
abbrev Go := Qc 3 4

lemma Ne_double (β : ℕ) : Ne (2 * β) = No β := Qc_double 1 1 β
lemma No_double (β : ℕ) : No (2 * β) = 2 * Ne β := by
  have := Qc_double 1 2 β
  exact this.trans (Qc_smul 2 1 1 β)
lemma GW_double (β : ℕ) : GW (2 * β) = Go β := by rw [GW_eq]; exact Qc_double 2 3 β
lemma Go_double (β : ℕ) : Go (2 * β) = 2 * GW β := by
  rw [GW_eq]
  have := Qc_double 3 4 β
  exact this.trans (Qc_smul 2 2 3 β)
lemma GW_le_No (β : ℕ) : GW β ≤ 2 * No β := by
  rw [GW_eq]
  exact (Qc_mono le_rfl (by norm_num) β).trans (Qc_smul 2 1 2 β).le
lemma No_add (x y : ℕ) : No (x + y) ≤ No x + No y := Qc_add (by norm_num) (by norm_num) _ x y le_rfl
lemma Ne_add (x y : ℕ) : Ne (x + y) ≤ Ne x + Ne y := Qc_add (by norm_num) (by norm_num) _ x y le_rfl
lemma Go_add (x y : ℕ) : Go (x + y) ≤ Go x + Go y := Qc_add (by norm_num) (by norm_num) _ x y le_rfl
lemma GW_add' (x y : ℕ) : GW (x + y) ≤ GW x + GW y := GW_add _ x y le_rfl

abbrev S2 := Polynomial (Polynomial (ZMod 2))

/-- `x` as a constant. -/
noncomputable def cx (n : ℕ) : S2 := C (X ^ n)

lemma cx_mul (a b : ℕ) : cx a * cx b = cx (a + b) := by unfold cx; rw [← C_mul, ← pow_add]
lemma cx_pow (a n : ℕ) : cx a ^ n = cx (a * n) := by unfold cx; rw [← C_pow, ← pow_mul]
lemma cx_zero : cx 0 = 1 := by unfold cx; simp

noncomputable def PP : S2 := cx 1 * X
noncomputable def QQ : S2 := PP * (cx 2 + X ^ 2)

/-- Level five relation. -/
noncomputable def rel5 : S2 := (X ^ 2 + cx 2) ^ 3 + PP

noncomputable def I5 : Ideal S2 := Ideal.span {rel5}

lemma two0 (a : S2) : a + a = 0 := CharTwo.add_self_eq_zero a

lemma φ_rel5 (k : ℕ) : φ t5 (X ^ k * rel5) = 0 := by
  have e : X ^ k * rel5 = X ^ (k + 6) + (cx 2 * X ^ (k + 4) + (cx 4 * X ^ (k + 2) +
      (cx 6 * X ^ k + cx 1 * X ^ (k + 1)))) := by
    have e2 : cx 2 ^ 2 = cx 4 := cx_pow 2 2
    have e3 : cx 2 ^ 3 = cx 6 := cx_pow 2 3
    unfold rel5 PP
    linear_combination (3 * X ^ k * X ^ 2) * e2 + X ^ k * e3 + two0 (X ^ k * X ^ 4 * cx 2) +
      two0 (X ^ k * X ^ 2 * cx 4)
  have h2 : ∀ a : Polynomial (ZMod 2), a + a = 0 := fun a => CharTwo.add_self_eq_zero a
  rw [e]
  simp only [map_add, φ_X]
  unfold cx
  simp only [φ_mono]
  rw [t5]
  rw [pow_one]
  linear_combination h2 (X ^ 2 * t5 (k + 4)) + h2 (X ^ 4 * t5 (k + 2)) + h2 (X ^ 6 * t5 k) +
    h2 (X * t5 (k + 1))

lemma φ_I5 {v : S2} (h : v ∈ I5) (r : ℕ) : φ t5 (v * X ^ r) = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 h
  rw [show a * rel5 * X ^ r = (a * X ^ r) * rel5 by ring]
  exact φ_kill φ_rel5 _

lemma rel5_mem : rel5 ∈ I5 := Ideal.mem_span_singleton_self _

/-- `X^8 ≡ x^8 + Q`. -/
lemma A8 : X ^ 8 + cx 8 + QQ ∈ I5 := by
  have e2 : cx 2 ^ 4 = cx 8 := cx_pow 2 4
  have : X ^ 8 + cx 8 + QQ = (X ^ 2 + cx 2) * rel5 := by
    unfold rel5 QQ
    linear_combination (-1 : S2) * e2 - 2 * two0 (X ^ 6 * cx 2) - 3 * two0 (X ^ 4 * cx 2 ^ 2) -
      2 * two0 (X ^ 2 * cx 2 ^ 3)
  rw [this]
  exact I5.mul_mem_left _ rel5_mem

/-- `Q² ≡ x^8 + P^4 + x² P`. -/
lemma Qsq : QQ ^ 2 + cx 8 + PP ^ 4 + cx 2 * PP ∈ I5 := by
  have e2 : cx 2 ^ 2 = cx 4 := cx_pow 2 2
  have : QQ ^ 2 + cx 8 + PP ^ 4 + cx 2 * PP = cx 2 * rel5 := by
    unfold rel5 QQ PP
    have h1 : cx 1 ^ 2 = cx 2 := cx_pow 1 2
    have h4 : cx 1 ^ 4 = cx 2 ^ 2 := by rw [cx_pow, cx_pow]
    have h8 : cx 8 = cx 2 ^ 4 := by rw [cx_pow]
    rw [h8]
    linear_combination (X ^ 2 * (cx 2 + X ^ 2) ^ 2) * h1 + X ^ 4 * h4 -
      two0 (cx 2 ^ 3 * X ^ 2)
  rw [this]
  exact I5.mul_mem_left _ rel5_mem

/-- `P^8 ≡ x^16 + x^8 Q`. -/
lemma P8 : PP ^ 8 + cx 16 + cx 8 * QQ ∈ I5 := by
  have h : PP ^ 8 + cx 16 + cx 8 * QQ = cx 8 * (X ^ 8 + cx 8 + QQ) := by
    unfold PP
    have h8 : cx 1 ^ 8 = cx 8 := cx_pow 1 8
    have h16 : cx 8 * cx 8 = cx 16 := cx_mul 8 8
    linear_combination X ^ 8 * h8 - h16
  rw [h]
  exact I5.mul_mem_left _ A8

/- ### Error terms -/

def genO (w : ℕ) : Set S2 := {v | ∃ β, (v = cx (2 * β) ∧ No β ≤ w ∧ Go β + 1 ≤ 3 * w) ∨
  (v = cx (2 * β) * PP ^ 2 ∧ No β + 2 ≤ w ∧ Go β + 7 ≤ 3 * w) ∨
  (v = cx (2 * β) * QQ ∧ No β + 2 ≤ w ∧ Go β + 7 ≤ 3 * w)}

def genE (w : ℕ) : Set S2 := {v | ∃ β, (v = cx (2 * β) ∧ Ne β ≤ w ∧ GW β + 1 ≤ 3 * w) ∨
  (v = cx (2 * β) * PP ∧ Ne β + 1 ≤ w ∧ GW β + 4 ≤ 3 * w) ∨
  (v = cx (2 * β) * PP ^ 4 ∧ Ne β + 2 ≤ w ∧ GW β + 7 ≤ 3 * w)}

noncomputable def Vo (w : ℕ) : AddSubmonoid S2 := AddSubmonoid.closure (genO w)
noncomputable def Ve (w : ℕ) : AddSubmonoid S2 := AddSubmonoid.closure (genE w)

lemma add_sq2 (a b : S2) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := CharTwo.add_sq a b

lemma sq_o {w : ℕ} {v : S2} (hv : v ∈ Vo w) : ∃ v' ∈ Ve w, v ^ 2 + v' ∈ I5 := by
  induction hv using AddSubmonoid.closure_induction with
  | zero => exact ⟨0, (Ve w).zero_mem, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨a', ha', h1⟩ := ha
    obtain ⟨b', hb', h2⟩ := hb
    refine ⟨a' + b', (Ve w).add_mem ha' hb', ?_⟩
    rw [add_sq2]
    have := I5.add_mem h1 h2
    convert this using 1; ring
  | mem v hv =>
    obtain ⟨β, ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩⟩ := hv
    · refine ⟨cx (2 * (2 * β)), AddSubmonoid.subset_closure ⟨2 * β, Or.inl ⟨rfl, ?_, ?_⟩⟩, ?_⟩
      · rw [Ne_double]; exact h1
      · rw [GW_double]; exact h2
      · rw [cx_pow, show 2 * β * 2 = 2 * (2 * β) by ring, two0]; exact I5.zero_mem
    · refine ⟨cx (2 * (2 * β)) * PP ^ 4, AddSubmonoid.subset_closure
        ⟨2 * β, Or.inr (Or.inr ⟨rfl, ?_, ?_⟩)⟩, ?_⟩
      · rw [Ne_double]; exact h1
      · rw [GW_double]; exact h2
      · rw [mul_pow, cx_pow, show 2 * β * 2 = 2 * (2 * β) by ring, ← pow_mul, two0]
        exact I5.zero_mem
    · refine ⟨cx (2 * (2 * β + 4)) + cx (2 * (2 * β)) * PP ^ 4 + cx (2 * (2 * β + 1)) * PP,
        (Ve w).add_mem ((Ve w).add_mem (AddSubmonoid.subset_closure ⟨2 * β + 4, Or.inl ⟨rfl, ?_, ?_⟩⟩)
          (AddSubmonoid.subset_closure ⟨2 * β, Or.inr (Or.inr ⟨rfl, ?_, ?_⟩)⟩))
          (AddSubmonoid.subset_closure ⟨2 * β + 1, Or.inr (Or.inl ⟨rfl, ?_, ?_⟩)⟩), ?_⟩
      · have := Ne_add (2 * β) 4
        rw [Ne_double, show Ne 4 = 2 from Qc_four 1 1] at this; omega
      · have := GW_add' (2 * β) 4
        rw [GW_double, show GW 4 = 4 by rw [GW_eq]; exact Qc_four 2 3] at this; omega
      · rw [Ne_double]; exact h1
      · rw [GW_double]; exact h2
      · have := Ne_add (2 * β) 1
        rw [Ne_double, show Ne 1 = 1 from Qc_one 1 1] at this; omega
      · have := GW_add' (2 * β) 1
        rw [GW_double, GW_one] at this; omega
      · have e1 : cx (2 * β) ^ 2 = cx (2 * (2 * β)) := by rw [cx_pow]; congr 1; ring
        have e2 : cx (2 * (2 * β + 4)) = cx (2 * (2 * β)) * cx 8 := by rw [cx_mul]; congr 1
        have e3 : cx (2 * (2 * β + 1)) = cx (2 * (2 * β)) * cx 2 := by rw [cx_mul]; congr 1
        rw [mul_pow, e1, e2, e3]
        have := I5.mul_mem_left (cx (2 * (2 * β))) Qsq
        convert this using 1; ring

lemma sq_e {w : ℕ} {v : S2} (hv : v ∈ Ve w) : ∃ v' ∈ Vo (2 * w), v ^ 2 + v' ∈ I5 := by
  induction hv using AddSubmonoid.closure_induction with
  | zero => exact ⟨0, (Vo (2 * w)).zero_mem, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨a', ha', h1⟩ := ha
    obtain ⟨b', hb', h2⟩ := hb
    refine ⟨a' + b', (Vo (2 * w)).add_mem ha' hb', ?_⟩
    rw [add_sq2]
    have := I5.add_mem h1 h2
    convert this using 1; ring
  | mem v hv =>
    obtain ⟨β, ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩⟩ := hv
    · refine ⟨cx (2 * (2 * β)), AddSubmonoid.subset_closure ⟨2 * β, Or.inl ⟨rfl, ?_, ?_⟩⟩, ?_⟩
      · rw [No_double]; omega
      · rw [Go_double]; omega
      · rw [cx_pow, show 2 * β * 2 = 2 * (2 * β) by ring, two0]; exact I5.zero_mem
    · refine ⟨cx (2 * (2 * β)) * PP ^ 2, AddSubmonoid.subset_closure
        ⟨2 * β, Or.inr (Or.inl ⟨rfl, ?_, ?_⟩)⟩, ?_⟩
      · rw [No_double]; omega
      · rw [Go_double]; omega
      · rw [mul_pow, cx_pow, show 2 * β * 2 = 2 * (2 * β) by ring, two0]
        exact I5.zero_mem
    · refine ⟨cx (2 * (2 * β + 8)) + cx (2 * (2 * β + 4)) * QQ,
        (Vo (2 * w)).add_mem (AddSubmonoid.subset_closure ⟨2 * β + 8, Or.inl ⟨rfl, ?_, ?_⟩⟩)
          (AddSubmonoid.subset_closure ⟨2 * β + 4, Or.inr (Or.inr ⟨rfl, ?_, ?_⟩)⟩), ?_⟩
      · have := No_add (2 * β) 8
        rw [No_double, show No 8 = 4 from Qc_eight 1 2] at this; omega
      · have := Go_add (2 * β) 8
        rw [Go_double, show Go 8 = 8 from Qc_eight 3 4] at this; omega
      · have := No_add (2 * β) 4
        rw [No_double, show No 4 = 2 from Qc_four 1 2] at this; omega
      · have := Go_add (2 * β) 4
        rw [Go_double, show Go 4 = 6 from Qc_four 3 4] at this; omega
      · have e1 : cx (2 * β) ^ 2 = cx (2 * (2 * β)) := by rw [cx_pow]; congr 1; ring
        have e2 : cx (2 * (2 * β + 8)) = cx (2 * (2 * β)) * cx 16 := by rw [cx_mul]; congr 1
        have e3 : cx (2 * (2 * β + 4)) = cx (2 * (2 * β)) * cx 8 := by rw [cx_mul]; congr 1
        rw [mul_pow, e1, e2, e3, ← pow_mul]
        have := I5.mul_mem_left (cx (2 * (2 * β))) P8
        convert this using 1; ring

/-- Critical exponents. -/
def bo : ℕ → ℕ
  | 0 => 0
  | s + 1 => 4 * bo s + 4

/-- `bo s = Jb (2^(s+1) - 2)`. -/
lemma bo_eq (s : ℕ) : bo s = Jb (2 ^ (s + 1) - 2) := by
  induction s with
  | zero => simp [bo, Jb_zero]
  | succ s ih =>
    have h2 : 2 ^ (s + 1 + 1) - 2 = 2 * ((2 ^ (s + 1) - 2) + 1) := by
      have : 2 ≤ 2 ^ (s + 1) := by rw [pow_succ]; have : 0 < 2 ^ s := by positivity
                                   omega
      rw [pow_succ 2 (s + 1)]; omega
    have h3 : 2 ^ (s + 1) - 2 = 2 * (2 ^ s - 1) := by rw [pow_succ]; omega
    rw [h2, Jb_two_mul, bo, ih]
    conv_rhs => rw [h3, Jb_two_mul_add_one]
    rw [h3, Jb_two_mul]; ring

lemma bo_No (s : ℕ) : No (bo s) + 2 ≤ 2 ^ (s + 1) := by
  induction s with
  | zero => simp [bo, Qc]
  | succ s ih =>
    have : bo (s + 1) = 2 * (2 * (bo s + 1)) := by rw [bo]; ring
    rw [this, No_double, Ne_double]
    have := No_add (bo s) 1
    rw [show No 1 = 1 from Qc_one 1 2] at this
    rw [pow_succ]; omega

lemma bo_Go (s : ℕ) : Go (bo s) + 6 ≤ 3 * 2 ^ (s + 1) := by
  induction s with
  | zero => simp [bo, Qc]
  | succ s ih =>
    have : bo (s + 1) = 2 * (2 * (bo s + 1)) := by rw [bo]; ring
    rw [this, Go_double, GW_double]
    have := Go_add (bo s) 1
    rw [show Go 1 = 3 from Qc_one 3 4] at this
    rw [pow_succ]; omega

/-- The structure of `Y^(2^m)`. -/
lemma struct (s : ℕ) :
    (∃ v ∈ Vo (2 ^ (s + 1)), X ^ 2 ^ (2 * s + 3) + cx (2 ^ (2 * s + 3)) + cx (2 * bo s) * QQ + v ∈ I5) ∧
    (∃ v ∈ Ve (2 ^ (s + 1)), X ^ 2 ^ (2 * s + 4) + cx (2 ^ (2 * s + 4)) +
      cx (4 * bo s) * PP ^ 4 + v ∈ I5) := by
  have odd_to_even : (∃ v ∈ Vo (2 ^ (s + 1)), X ^ 2 ^ (2 * s + 3) + cx (2 ^ (2 * s + 3)) +
      cx (2 * bo s) * QQ + v ∈ I5) → (∃ v ∈ Ve (2 ^ (s + 1)), X ^ 2 ^ (2 * s + 4) +
      cx (2 ^ (2 * s + 4)) + cx (4 * bo s) * PP ^ 4 + v ∈ I5) := by
    rintro ⟨v, hv, h⟩
    obtain ⟨v', hv', h'⟩ := sq_o hv
    have hsq : (X ^ 2 ^ (2 * s + 3) + cx (2 ^ (2 * s + 3)) + cx (2 * bo s) * QQ + v) ^ 2 ∈ I5 := by
      rw [sq]; exact I5.mul_mem_left _ h
    rw [add_sq2, add_sq2, add_sq2, mul_pow, cx_pow, cx_pow, ← pow_mul] at hsq
    have e1 : 2 ^ (2 * s + 3) * 2 = 2 ^ (2 * s + 4) := by rw [← pow_succ]
    rw [e1] at hsq
    have e2 : 2 * bo s * 2 = 4 * bo s := by ring
    rw [e2] at hsq
    have hN := bo_No s
    have hG := bo_Go s
    have e4 : 4 * bo s = 2 * (2 * bo s) := by ring
    refine ⟨cx (2 * (2 * bo s + 4)) + cx (2 * (2 * bo s + 1)) * PP + v',
      (Ve _).add_mem ((Ve _).add_mem
        (AddSubmonoid.subset_closure ⟨2 * bo s + 4, Or.inl ⟨rfl, ?_, ?_⟩⟩)
        (AddSubmonoid.subset_closure ⟨2 * bo s + 1, Or.inr (Or.inl ⟨rfl, ?_, ?_⟩)⟩)) hv', ?_⟩
    · have := Ne_add (2 * bo s) 4
      rw [Ne_double, show Ne 4 = 2 from Qc_four 1 1] at this; omega
    · have := GW_add' (2 * bo s) 4
      rw [GW_double, show GW 4 = 4 by rw [GW_eq]; exact Qc_four 2 3] at this; omega
    · have := Ne_add (2 * bo s) 1
      rw [Ne_double, show Ne 1 = 1 from Qc_one 1 1] at this; omega
    · have := GW_add' (2 * bo s) 1
      rw [GW_double, GW_one] at this; omega
    · have h3 := I5.mul_mem_left (cx (4 * bo s)) Qsq
      have e5 : cx (2 * (2 * bo s + 4)) = cx (4 * bo s) * cx 8 := by
        rw [cx_mul]; congr 1; ring
      have e6 : cx (2 * (2 * bo s + 1)) = cx (4 * bo s) * cx 2 := by
        rw [cx_mul]; congr 1; ring
      rw [e5, e6]
      have := I5.add_mem (I5.add_mem hsq h3) h'
      convert this using 1
      linear_combination (-1 : S2) * two0 (cx (4 * bo s) * QQ ^ 2) - two0 (v ^ 2)
  induction s with
  | zero =>
    have h0 : ∃ v ∈ Vo (2 ^ (0 + 1)), X ^ 2 ^ (2 * 0 + 3) + cx (2 ^ (2 * 0 + 3)) +
        cx (2 * bo 0) * QQ + v ∈ I5 := by
      refine ⟨0, (Vo _).zero_mem, ?_⟩
      have := A8
      norm_num [bo, cx_zero]
      exact this
    exact ⟨h0, odd_to_even h0⟩
  | succ s ih =>
    have hodd : ∃ v ∈ Vo (2 ^ (s + 1 + 1)), X ^ 2 ^ (2 * (s + 1) + 3) + cx (2 ^ (2 * (s + 1) + 3)) +
        cx (2 * bo (s + 1)) * QQ + v ∈ I5 := by
      have odd_to_even' : (∃ v ∈ Vo (2 ^ (s + 1)), X ^ 2 ^ (2 * s + 3) + cx (2 ^ (2 * s + 3)) +
          cx (2 * bo s) * QQ + v ∈ I5) ∧ (∃ v ∈ Ve (2 ^ (s + 1)), X ^ 2 ^ (2 * s + 4) +
          cx (2 ^ (2 * s + 4)) + cx (4 * bo s) * PP ^ 4 + v ∈ I5) := by
        apply ih
        rintro ⟨v, hv, h⟩
        obtain ⟨v', hv', h'⟩ := sq_o hv
        have hsq : (X ^ 2 ^ (2 * s + 3) + cx (2 ^ (2 * s + 3)) + cx (2 * bo s) * QQ + v) ^ 2 ∈ I5 := by
          rw [sq]; exact I5.mul_mem_left _ h
        rw [add_sq2, add_sq2, add_sq2, mul_pow, cx_pow, cx_pow, ← pow_mul] at hsq
        have e1 : 2 ^ (2 * s + 3) * 2 = 2 ^ (2 * s + 4) := by rw [← pow_succ]
        rw [e1] at hsq
        have e2 : 2 * bo s * 2 = 4 * bo s := by ring
        rw [e2] at hsq
        have hN := bo_No s
        have hG := bo_Go s
        refine ⟨cx (2 * (2 * bo s + 4)) + cx (2 * (2 * bo s + 1)) * PP + v',
          (Ve _).add_mem ((Ve _).add_mem
            (AddSubmonoid.subset_closure ⟨2 * bo s + 4, Or.inl ⟨rfl, ?_, ?_⟩⟩)
            (AddSubmonoid.subset_closure ⟨2 * bo s + 1, Or.inr (Or.inl ⟨rfl, ?_, ?_⟩)⟩)) hv', ?_⟩
        · have := Ne_add (2 * bo s) 4
          rw [Ne_double, show Ne 4 = 2 from Qc_four 1 1] at this; omega
        · have := GW_add' (2 * bo s) 4
          rw [GW_double, show GW 4 = 4 by rw [GW_eq]; exact Qc_four 2 3] at this; omega
        · have := Ne_add (2 * bo s) 1
          rw [Ne_double, show Ne 1 = 1 from Qc_one 1 1] at this; omega
        · have := GW_add' (2 * bo s) 1
          rw [GW_double, GW_one] at this; omega
        · have h3 := I5.mul_mem_left (cx (4 * bo s)) Qsq
          have e5 : cx (2 * (2 * bo s + 4)) = cx (4 * bo s) * cx 8 := by
            rw [cx_mul]; congr 1; ring
          have e6 : cx (2 * (2 * bo s + 1)) = cx (4 * bo s) * cx 2 := by
            rw [cx_mul]; congr 1; ring
          rw [e5, e6]
          have := I5.add_mem (I5.add_mem hsq h3) h'
          convert this using 1
          linear_combination (-1 : S2) * two0 (cx (4 * bo s) * QQ ^ 2) - two0 (v ^ 2)
      obtain ⟨_, v, hv, h⟩ := odd_to_even'
      obtain ⟨v', hv', h'⟩ := sq_e hv
      have hsq : (X ^ 2 ^ (2 * s + 4) + cx (2 ^ (2 * s + 4)) + cx (4 * bo s) * PP ^ 4 + v) ^ 2 ∈ I5 := by
        rw [sq]; exact I5.mul_mem_left _ h
      rw [add_sq2, add_sq2, add_sq2, mul_pow, cx_pow, cx_pow, ← pow_mul, ← pow_mul] at hsq
      have e1 : 2 ^ (2 * s + 4) * 2 = 2 ^ (2 * (s + 1) + 3) := by rw [← pow_succ]; congr 1
      rw [e1] at hsq
      have hN := bo_No s
      have hG := bo_Go s
      rw [show 2 ^ (s + 1 + 1) = 2 * 2 ^ (s + 1) by rw [pow_succ]; ring]
      refine ⟨cx (2 * (2 * (2 * bo s) + 8)) + v', (Vo _).add_mem
        (AddSubmonoid.subset_closure ⟨2 * (2 * bo s) + 8, Or.inl ⟨rfl, ?_, ?_⟩⟩) hv', ?_⟩
      · have := No_add (2 * (2 * bo s)) 8
        rw [No_double, Ne_double, show No 8 = 4 from Qc_eight 1 2] at this; omega
      · have := Go_add (2 * (2 * bo s)) 8
        rw [Go_double, GW_double, show Go 8 = 8 from Qc_eight 3 4] at this; omega
      · have h3 := I5.mul_mem_left (cx (4 * bo s * 2)) P8
        have e5 : cx (2 * (2 * (2 * bo s) + 8)) = cx (4 * bo s * 2) * cx 16 := by
          rw [cx_mul]; congr 1; ring
        have e6 : cx (2 * bo (s + 1)) = cx (4 * bo s * 2) * cx 8 := by
          rw [cx_mul, bo]; congr 1; ring
        rw [e5, e6]
        have := I5.add_mem (I5.add_mem hsq h3) h'
        convert this using 1
        linear_combination (-1 : S2) * two0 (cx (4 * bo s * 2) * PP ^ 8) - two0 (v ^ 2)
    refine ⟨hodd, ?_⟩
    exact odd_to_even hodd

end five
end BN

namespace BN
section nil
open Polynomial

/-- `t5 k` has exponents congruent to `k` mod 2. -/
lemma t5_par (k : ℕ) : ∀ j, (t5 k).coeff j ≠ 0 → j % 2 = k % 2 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  match k, ih with
  | 0, _ => intro j h; simp [t5] at h
  | 1, _ => intro j h; simp [t5] at h
  | 2, _ => intro j h; simp [t5] at h
  | 3, _ => intro j h; simp [t5] at h
  | 4, _ => intro j h; simp [t5] at h
  | 5, _ =>
    intro j h
    simp only [t5, coeff_X] at h
    have : 1 = j := by by_contra h'; rw [if_neg h'] at h; exact h rfl
    omega
  | k + 6, ih =>
    intro j h
    rw [t5, ← pow_one X] at h
    have key : ∀ (m l : ℕ), l < k + 6 → (X ^ m * t5 l : Polynomial (ZMod 2)).coeff j ≠ 0 →
        j % 2 = (m + l) % 2 := by
      intro m l hl hne
      rw [coeff_X_pow_mul'] at hne
      by_cases hm : m ≤ j
      · rw [if_pos hm] at hne
        have := ih l hl _ hne
        omega
      · rw [if_neg hm] at hne; exact absurd rfl hne
    rw [pow_one] at h
    have hX : (X * t5 (k + 1) : Polynomial (ZMod 2)) = X ^ 1 * t5 (k + 1) := by rw [pow_one]
    rw [hX, coeff_add, coeff_add, coeff_add] at h
    by_contra hcon
    apply h
    have z : ∀ (m l : ℕ), l < k + 6 → (m + l) % 2 = (k + 6) % 2 →
        (X ^ m * t5 l : Polynomial (ZMod 2)).coeff j = 0 := by
      intro m l hl hp
      by_contra hne
      have := key m l hl hne
      omega
    rw [z 2 (k + 4) (by omega) (by omega), z 4 (k + 2) (by omega) (by omega),
      z 6 k (by omega) (by omega), z 1 (k + 1) (by omega) (by omega)]
    simp

/-- The bound. -/
def B5 (k : ℕ) : Prop := t5 k ∈ L ((CW k : ℤ) - 3)

lemma costP {r : ℕ} (h : B5 (r + 1)) : X ^ 1 * t5 (r + 1) ∈ L ((CW r : ℤ) - 1) := by
  by_cases hr : r % 2 = 0
  · have e := CW_succ_even hr
    unfold B5 at h
    rw [e] at h
    have := mulX (m := 1) (d := 2) h (fun j _ => by exact_mod_cast CW_succ j)
    exact L_mono (by linarith) this
  · have e := CW_succ r
    have := mulX (m := 1) (d := 0) h (fun j hj => by
      have hp := t5_par _ j hj
      rw [CW_succ_even (by omega)]; simp)
    refine L_mono ?_ this
    have : (CW (r + 1) : ℤ) ≤ CW r + 2 := by exact_mod_cast e
    linarith

lemma costE {r l β : ℕ} {c : ℤ} (h : B5 (r + l)) (hl : (CW (r + l) : ℤ) ≤ CW r + c) :
    X ^ (2 * β) * t5 (r + l) ∈ L ((CW r : ℤ) - 3 + c + GW β) := by
  have := mul_even β h
  exact L_mono (by linarith) this

lemma CW_two (r : ℕ) : (CW (r + 2) : ℤ) ≤ CW r + 2 := by
  have := CW_add_even r 1
  rw [GW_one] at this; exact_mod_cast this

lemma CW_four (r : ℕ) : (CW (r + 4) : ℤ) ≤ CW r + 3 := by
  have := CW_add_even r 2
  rw [GW_two] at this; exact_mod_cast this

lemma φ_cx (n : ℕ) (P : S2) (r : ℕ) : φ t5 (cx n * P * X ^ r) = X ^ n * φ t5 (P * X ^ r) := by
  unfold cx; rw [mul_assoc, φ_C]

lemma φ_P (r : ℕ) : φ t5 (PP * X ^ r) = X ^ 1 * t5 (r + 1) := by
  unfold PP cx
  rw [mul_assoc, ← pow_succ', φ_mono]

lemma φ_P2 (r : ℕ) : φ t5 (PP ^ 2 * X ^ r) = X ^ 2 * t5 (r + 2) := by
  unfold PP
  rw [mul_pow, cx_pow, mul_assoc, ← pow_add, add_comm 2 r]
  unfold cx
  rw [φ_mono]

lemma φ_P4 (r : ℕ) : φ t5 (PP ^ 4 * X ^ r) = X ^ 4 * t5 (r + 4) := by
  unfold PP
  rw [mul_pow, cx_pow, mul_assoc, ← pow_add, add_comm 4 r]
  unfold cx
  rw [φ_mono]

lemma φ_Q (r : ℕ) : φ t5 (QQ * X ^ r) = X ^ 2 * (X ^ 1 * t5 (r + 1)) + X ^ 1 * t5 (r + 2 + 1) := by
  have e : QQ * X ^ r = cx 2 * PP * X ^ r + PP * X ^ (r + 2) := by
    unfold QQ; rw [pow_add]; ring
  rw [e, map_add, φ_cx, φ_P, φ_P]

/-- Bounds for error terms, odd case. -/
lemma bndO {N w r : ℕ} (H : ∀ k < N, B5 k) (hr : r + 3 < N) {v : S2} (hv : v ∈ Vo w) :
    φ t5 (v * X ^ r) ∈ L ((CW r : ℤ) - 3 + 2 * w) := by
  induction hv using AddSubmonoid.closure_induction with
  | zero => rw [zero_mul, map_zero]; exact (L _).zero_mem
  | add a b _ _ ha hb => rw [add_mul, map_add]; exact (L _).add_mem ha hb
  | mem v hv =>
    obtain ⟨β, ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩⟩ := hv
    · have hG := GW_le_No β
      have e : cx (2 * β) * X ^ r = cx (2 * β) * 1 * X ^ r := by ring
      rw [e, φ_cx, one_mul, φ_X]
      have := costE (r := r) (l := 0) (β := β) (c := 0) (H _ (by omega)) (by simp)
      refine L_mono ?_ this
      push_cast; have : (GW β : ℤ) ≤ 2 * w := by exact_mod_cast hG.trans (by omega)
      linarith
    · have hG := GW_le_No β
      rw [φ_cx, φ_P2]
      have h3 := costE (r := r) (l := 2) (β := 1) (c := 2) (H _ (by omega)) (CW_two r)
      have h4 := mul_even β h3
      rw [GW_one] at h4
      refine L_mono ?_ h4
      have : (GW β : ℤ) + 4 ≤ 2 * w := by exact_mod_cast (by omega : GW β + 4 ≤ 2 * w)
      push_cast; linarith
    · have hG := GW_le_No β
      rw [φ_cx, φ_Q]
      have a1 := mul_even 1 (costP (r := r) (H _ (by omega)))
      have a2 := costP (r := r + 2) (H _ (by omega))
      rw [GW_one] at a1
      have a3 : X ^ 2 * (X ^ 1 * t5 (r + 1)) + X ^ 1 * t5 (r + 2 + 1) ∈ L ((CW r : ℤ) + 1) := by
        refine (L _).add_mem (L_mono (by push_cast; linarith) a1) (L_mono ?_ a2)
        have := CW_two r; linarith
      have h4 := mul_even β a3
      refine L_mono ?_ h4
      have : (GW β : ℤ) + 4 ≤ 2 * w := by exact_mod_cast (by omega : GW β + 4 ≤ 2 * w)
      linarith

/-- Bounds for error terms, even case. -/
lemma bndE {N w r : ℕ} (H : ∀ k < N, B5 k) (hr : r + 4 < N) {v : S2} (hv : v ∈ Ve w) :
    φ t5 (v * X ^ r) ∈ L ((CW r : ℤ) - 3 + (3 * w - 1)) := by
  induction hv using AddSubmonoid.closure_induction with
  | zero => rw [zero_mul, map_zero]; exact (L _).zero_mem
  | add a b _ _ ha hb => rw [add_mul, map_add]; exact (L _).add_mem ha hb
  | mem v hv =>
    obtain ⟨β, ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩⟩ := hv
    · have e : cx (2 * β) * X ^ r = cx (2 * β) * 1 * X ^ r := by ring
      rw [e, φ_cx, one_mul, φ_X]
      have := costE (r := r) (l := 0) (β := β) (c := 0) (H _ (by omega)) (by simp)
      refine L_mono ?_ this
      have : (GW β : ℤ) + 1 ≤ 3 * w := by exact_mod_cast h2
      linarith
    · rw [φ_cx, φ_P]
      have h4 := mul_even β (costP (r := r) (H _ (by omega)))
      refine L_mono ?_ h4
      have : (GW β : ℤ) + 4 ≤ 3 * w := by exact_mod_cast h2
      linarith
    · rw [φ_cx, φ_P4]
      have h3 := costE (r := r) (l := 4) (β := 2) (c := 3) (H _ (by omega)) (CW_four r)
      have h4 := mul_even β h3
      rw [GW_two] at h4
      refine L_mono ?_ h4
      have : (GW β : ℤ) + 7 ≤ 3 * w := by exact_mod_cast h2
      push_cast; linarith

/-- Unfolding `t5` at the top bit. -/
lemma t5_top {m r : ℕ} {E v : S2} (h : X ^ 2 ^ m + cx (2 ^ m) + E + v ∈ I5) :
    t5 (2 ^ m + r) = X ^ 2 ^ m * t5 r + φ t5 (E * X ^ r) + φ t5 (v * X ^ r) := by
  have h1 := φ_I5 h r
  have e : (X ^ 2 ^ m + cx (2 ^ m) + E + v) * X ^ r = X ^ (2 ^ m + r) + cx (2 ^ m) * 1 * X ^ r +
      E * X ^ r + v * X ^ r := by rw [pow_add]; ring
  rw [e, map_add, map_add, map_add, φ_cx, one_mul, φ_X, φ_X] at h1
  have h2 : ∀ a : Polynomial (ZMod 2), a + a = 0 := fun a => CharTwo.add_self_eq_zero a
  linear_combination h1 - h2 (X ^ 2 ^ m * t5 r) - h2 (φ t5 (E * X ^ r)) - h2 (φ t5 (v * X ^ r))

lemma t5_small : t5 0 = 0 ∧ t5 1 = 0 ∧ t5 2 = 0 ∧ t5 3 = 0 ∧ t5 4 = 0 ∧ t5 5 = X ∧ t5 6 = 0 ∧
    t5 7 = X ^ 3 := by
  refine ⟨by simp [t5], by simp [t5], by simp [t5], by simp [t5], by simp [t5], by simp [t5], ?_, ?_⟩
  · rw [show (6 : ℕ) = 0 + 6 by rfl, t5]; simp [t5]
  · rw [show (7 : ℕ) = 1 + 6 by rfl, t5]; simp [t5]; ring

/-- `T_5` lowers the weight by three. -/
lemma F5 (k : ℕ) : B5 k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  by_cases h8 : k < 8
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := t5_small
    unfold B5
    interval_cases k
    · rw [h0]; exact (L _).zero_mem
    · rw [h1]; exact (L _).zero_mem
    · rw [h2]; exact (L _).zero_mem
    · rw [h3]; exact (L _).zero_mem
    · rw [h4]; exact (L _).zero_mem
    · rw [h5, CW_five, ← pow_one X]; exact X_mem (by rw [CW_one]; norm_num)
    · rw [h6]; exact (L _).zero_mem
    · rw [h7, CW_seven]; exact X_mem (by rw [CW_three]; norm_num)
  · have hlog : 3 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have l1 := Nat.pow_log_le_self 2 (by omega : k ≠ 0)
    have l2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) k
    set m := Nat.log 2 k with hm
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le l1
    rw [pow_succ] at l2
    have hrlt : r < 2 ^ m := by omega
    have h8m : 8 ≤ 2 ^ m := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hlog
    rw [hr] at ih ⊢
    obtain ⟨s, hs⟩ : ∃ s, m = 2 * s + 3 ∨ m = 2 * s + 4 := ⟨(m - 3) / 2, by omega⟩
    unfold B5
    rcases hs with hs | hs
    · obtain ⟨v, hv, hI⟩ := (struct s).1
      rw [← hs] at hI
      rw [t5_top hI]
      have hCW : (CW (2 ^ m + r) : ℤ) = 2 * 2 ^ (s + 1) + CW r := by
        have e : 2 ^ m = 2 * 2 ^ (2 * (s + 1)) := by rw [hs, ← pow_succ']; congr 1
        rw [e, CW_top (by rw [← e]; exact hrlt), om_even]; push_cast; ring
      rw [hCW]
      refine (L _).add_mem ((L _).add_mem ?_ ?_) ?_
      · have e : 2 ^ m = 2 * 2 ^ (2 * (s + 1)) := by rw [hs, ← pow_succ']; congr 1
        have := mul_pow2 (2 * (s + 1)) (ih r (by omega))
        rw [← e, om_even] at this
        refine L_mono ?_ this
        push_cast; linarith
      · -- critical term
        have hN := bo_No s
        have hG := GW_le_No (bo s)
        rw [φ_cx, φ_Q]
        have a1 := mul_even 1 (costP (r := r) (ih _ (by omega)))
        have a2 := costP (r := r + 2) (ih _ (by omega))
        rw [GW_one] at a1
        have a3 : X ^ 2 * (X ^ 1 * t5 (r + 1)) + X ^ 1 * t5 (r + 2 + 1) ∈ L ((CW r : ℤ) + 1) := by
          refine (L _).add_mem (L_mono (by push_cast; linarith) a1) (L_mono ?_ a2)
          have := CW_two r; linarith
        have h4 := mul_even (bo s) a3
        refine L_mono ?_ h4
        have : (GW (bo s) : ℤ) + 4 ≤ 2 * 2 ^ (s + 1) := by
          exact_mod_cast (by omega : GW (bo s) + 4 ≤ 2 * 2 ^ (s + 1))
        linarith
      · have := bndO (N := 2 ^ m + r) (r := r) (fun k hk => ih k hk) (by omega) hv
        refine L_mono ?_ this
        push_cast; linarith
    · obtain ⟨v, hv, hI⟩ := (struct s).2
      rw [← hs] at hI
      rw [t5_top hI]
      have e : 2 ^ m = 2 * 2 ^ (2 * (s + 1) + 1) := by rw [hs, ← pow_succ']; congr 1
      have hCW : (CW (2 ^ m + r) : ℤ) = 3 * 2 ^ (s + 1) + CW r := by
        rw [e, CW_top (by rw [← e]; exact hrlt), om_odd]; push_cast; ring
      rw [hCW]
      refine (L _).add_mem ((L _).add_mem ?_ ?_) ?_
      · have := mul_pow2 (2 * (s + 1) + 1) (ih r (by omega))
        rw [← e, om_odd] at this
        refine L_mono ?_ this
        push_cast; linarith
      · have hG := bo_Go s
        rw [φ_cx, φ_P4]
        have h3 := costE (r := r) (l := 4) (β := 2) (c := 3) (ih _ (by omega)) (CW_four r)
        have h4 := mul_even (2 * bo s) h3
        rw [GW_two, GW_double, show 2 * (2 * bo s) = 4 * bo s by ring] at h4
        refine L_mono ?_ h4
        have : (Go (bo s) : ℤ) + 6 ≤ 3 * 2 ^ (s + 1) := by exact_mod_cast hG
        push_cast; linarith
      · have := bndE (N := 2 ^ m + r) (r := r) (fun k hk => ih k hk) (by omega) hv
        refine L_mono ?_ this
        push_cast; linarith

lemma Jb_disj (i : ℕ) : ∀ n, n / 2 ^ i % 2 = 0 → Jb (2 ^ i + n) = 4 ^ i + Jb n := by
  induction i with
  | zero =>
    intro n hn
    simp only [pow_zero, Nat.div_one] at hn ⊢
    rw [Jb_rec, Jb_rec n, show (1 + n) % 2 = 1 by omega, show (1 + n) / 2 = n / 2 by omega]
    omega
  | succ i ih =>
    intro n hn
    rw [pow_succ', ← Nat.div_div_eq_div_mul] at hn
    rw [Jb_rec, Jb_rec n, show (2 ^ (i + 1) + n) % 2 = n % 2 by rw [pow_succ]; omega,
      show (2 ^ (i + 1) + n) / 2 = 2 ^ i + n / 2 by rw [pow_succ]; omega, ih _ hn, pow_succ]
    ring

/-- Leading terms of `T_5` on `Kc 0 b`. -/
lemma F5lead (b : ℕ) (hb : 1 ≤ b) : t5 (Kc 0 b) + X ^ Kc 0 (b - 1) ∈ L ((3 * b : ℤ) - 4) := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  by_cases h1 : b = 1
  · subst h1
    have e1 : Kc 0 1 = 5 := by simp [Kc, Jb_zero, Jb_one]
    have e2 : Kc 0 (1 - 1) = 1 := by simp [Kc, Jb_zero]
    rw [e1, e2, t5_small.2.2.2.2.2.1, pow_one]
    rw [CharTwo.add_self_eq_zero (X : Polynomial (ZMod 2))]
    exact (L _).zero_mem
  · have l1 := Nat.pow_log_le_self 2 (by omega : b ≠ 0)
    have l2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) b
    have hlog : 1 ≤ Nat.log 2 b := Nat.le_log_of_pow_le (by norm_num) (by omega)
    obtain ⟨s, hs⟩ : ∃ s, Nat.log 2 b = s + 1 := ⟨Nat.log 2 b - 1, by omega⟩
    rw [hs] at l1 l2
    obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le l1
    rw [pow_succ 2 (s + 1)] at l2
    have hb' : b' < 2 ^ (s + 1) := by omega
    have hp : (2 : ℕ) ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
    have hpos : 0 < 2 ^ s := by positivity
    have hk := Kc_add5 0 hb'
    set r := Kc 0 b' with hr
    have hrlt : r < 2 * 2 ^ (2 * (s + 1) + 1) := Kc_lt' (by positivity) hb'
    set m := 2 * s + 4 with hm
    have e : 2 ^ m = 2 * 2 ^ (2 * (s + 1) + 1) := by rw [hm, ← pow_succ']; congr 1
    have hCr : (CW r : ℤ) = 3 * b' := by rw [hr, CW_Kc]; push_cast; ring
    obtain ⟨v, hv, hI⟩ := (struct s).2
    rw [← hm] at hI
    rw [hk, ← e, t5_top hI, φ_cx, φ_P4]
    have herr := bndE (N := 2 ^ m + r) (r := r) (fun k _ => F5 k) (by
      have : 16 ≤ 2 ^ m := by
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega) hv
    have herr' : φ t5 (v * X ^ r) ∈ L (3 * ((2 ^ (s + 1) + b' : ℕ) : ℤ) - 4) := by
      refine L_mono ?_ herr
      push_cast; linarith
    have hG := bo_Go s
    have hGz : (Go (bo s) : ℤ) + 6 ≤ 3 * 2 ^ (s + 1) := by exact_mod_cast hG
    -- reduce to the two main terms
    suffices hmain : X ^ 2 ^ m * t5 r + X ^ (4 * bo s) * (X ^ 4 * t5 (r + 4)) +
        X ^ Kc 0 (2 ^ (s + 1) + b' - 1) ∈ L (3 * ((2 ^ (s + 1) + b' : ℕ) : ℤ) - 4) by
      have := (L _).add_mem hmain herr'
      convert this using 1; ring
    have hbo : bo s = Jb (2 ^ (s + 1) - 2) := bo_eq s
    have hJ : Jb (2 ^ (s + 1) - 1) = 1 + bo s := by
      rw [hbo]
      have e1 : 2 ^ (s + 1) - 1 = 2 * (2 ^ s - 1) + 1 := by omega
      have e2 : 2 ^ (s + 1) - 2 = 2 * (2 ^ s - 1) := by omega
      rw [e1, e2, Jb_two_mul_add_one, Jb_two_mul]
    rcases Nat.eq_zero_or_pos b' with hb0 | hb1
    · -- b = 2^(s+1)
      subst hb0
      have hr1 : r = 1 := by rw [hr]; exact Kc_zero
      rw [hr1, t5_small.2.1, mul_zero, zero_add, show (1 + 4 : ℕ) = 5 by rfl,
        t5_small.2.2.2.2.2.1]
      have e3 : Kc 0 (2 ^ (s + 1) + 0 - 1) = 4 * bo s + 5 := by
        unfold Kc
        rw [add_zero, hJ, Jb_zero]; ring
      rw [e3]
      have : X ^ (4 * bo s) * (X ^ 4 * X) + X ^ (4 * bo s + 5) = (0 : Polynomial (ZMod 2)) := by
        have h2 := CharTwo.add_self_eq_zero (X ^ (4 * bo s + 5) : Polynomial (ZMod 2))
        rw [← h2]; ring
      rw [this]; exact (L _).zero_mem
    · -- first term gives the leading term
      have hA : X ^ 2 ^ m * t5 r + X ^ Kc 0 (2 ^ (s + 1) + b' - 1) ∈
          L (3 * ((2 ^ (s + 1) + b' : ℕ) : ℤ) - 4) := by
        have h2 := ih b' (by omega) hb1
        rw [← hr] at h2
        have h3 := mul_pow2 (2 * (s + 1) + 1) h2
        have e3 : Kc 0 (2 ^ (s + 1) + b' - 1) = 2 ^ m + Kc 0 (b' - 1) := by
          rw [e, ← Kc_add5 0 (by omega : b' - 1 < 2 ^ (s + 1))]; congr 1; omega
        rw [e3, pow_add (X : Polynomial (ZMod 2)), ← mul_add, e]
        rw [om_odd] at h3
        refine L_mono ?_ h3
        push_cast; linarith
      have hB : X ^ (4 * bo s) * (X ^ 4 * t5 (r + 4)) ∈
          L (3 * ((2 ^ (s + 1) + b' : ℕ) : ℤ) - 4) := by
        by_cases hodd : b' % 2 = 1
        · -- carry at bit 2
          have hst : CW (r + 4) + 1 ≤ CW r + 3 := by
            have := CW_strict (i := 1) (j := r) (by
              have := bit5 0 b' 0
              simp only [mul_zero, zero_add, pow_zero, Nat.div_one] at this
              rw [← hr] at this
              rw [this]; exact hodd)
            rw [show om 1 = 3 from om_odd 0] at this
            exact this
          have h3 := mul_even 2 (F5 (r + 4))
          have h4 := mul_even (2 * bo s) h3
          rw [GW_two, GW_double, show 2 * (2 * bo s) = 4 * bo s by ring] at h4
          refine L_mono ?_ h4
          have hst' : (CW (r + 4) : ℤ) + 1 ≤ CW r + 3 := by exact_mod_cast hst
          push_cast; linarith
        · have hr4 : r + 4 = Kc 0 (b' + 1) := by
            rw [hr]; unfold Kc
            obtain ⟨c, hc⟩ : ∃ c, b' = 2 * c := ⟨b' / 2, by omega⟩
            rw [hc, Jb_two_mul_add_one, Jb_two_mul]; ring
          have h2 := ih (b' + 1) (by omega) (by omega)
          rw [← hr4, show b' + 1 - 1 = b' by omega, ← hr] at h2
          have h3 := mul_even (2 * bo s) (mul_even 2 h2)
          rw [GW_two, GW_double, show 2 * (2 * bo s) = 4 * bo s by ring, mul_add, mul_add] at h3
          have h3' : X ^ (4 * bo s) * (X ^ (2 * 2) * t5 (r + 4)) + X ^ (4 * bo s) * (X ^ (2 * 2) * X ^ r) ∈
              L (3 * ((2 ^ (s + 1) + b' : ℕ) : ℤ) - 4) := by
            refine L_mono ?_ h3
            push_cast; linarith
          refine sub_mem_iff h3' ?_
          rw [← pow_add, ← pow_add]
          refine X_mem ?_
          -- exponent: carry at the top bit of b'
          obtain ⟨i, b'', hbi, hbi'⟩ : ∃ i b'', b' = 2 ^ i + b'' ∧ b'' < 2 ^ i := by
            refine ⟨Nat.log 2 b', b' - 2 ^ Nat.log 2 b', ?_, ?_⟩
            · have := Nat.pow_log_le_self 2 (by omega : b' ≠ 0); omega
            · have h1 := Nat.pow_log_le_self 2 (by omega : b' ≠ 0)
              have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) b'
              rw [pow_succ] at h2; omega
          have his : i ≤ s := by
            by_contra hlt
            have : 2 ^ (s + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          set rest := 2 ^ (s + 1) - 1 - 2 ^ i with hrest
          have hle : 2 ^ i + 1 ≤ 2 ^ (s + 1) := by
            have : 2 ^ i ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) his
            omega
          have hJ2 : Jb (2 ^ (s + 1) - 1) = 4 ^ i + Jb rest := by
            rw [← Jb_disj i rest]
            · congr 1; omega
            · obtain ⟨d, hd⟩ : ∃ d, s + 1 = i + 1 + d := ⟨s - i, by omega⟩
              have e5 : rest = 2 ^ i * (2 * (2 ^ d - 1)) + (2 ^ i - 1) := by
                have hd1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
                obtain ⟨D, hD⟩ : ∃ D, 2 ^ d = D + 1 := ⟨2 ^ d - 1, by omega⟩
                have hi1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
                obtain ⟨I, hI'⟩ : ∃ I, 2 ^ i = I + 1 := ⟨2 ^ i - 1, by omega⟩
                rw [hrest, hd, pow_add, pow_succ, hD, hI']
                have : (I + 1) * 2 * (D + 1) = (I + 1) * (2 * D) + 2 * (I + 1) := by ring
                rw [this]
                simp only [Nat.add_sub_cancel]
                omega
              rw [e5, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (by
                have : 0 < 2 ^ i := by positivity
                omega), add_zero]
              omega
          have e6 : 4 * bo s + (2 * 2 + r) = r + 2 * 2 ^ (2 * i + 1) + 2 * (2 * Jb rest) := by
            have : 2 ^ (2 * i + 1) = 2 * 4 ^ i := by
              rw [pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]; ring
            rw [this]
            rw [hJ] at hJ2
            omega
          rw [e6]
          have c1 := CW_add_even (r + 2 * 2 ^ (2 * i + 1)) (2 * Jb rest)
          have c2 : CW (r + 2 * 2 ^ (2 * i + 1)) + 1 ≤ CW r + om (2 * i + 1) := by
            refine CW_strict ?_
            rw [hr, bit5, hbi]
            have : (2 ^ i + b'') / 2 ^ i = 1 := by
              rw [Nat.div_eq_iff (by positivity)]; omega
            rw [this]
          have c3 : GW (2 * Jb rest) = 3 * rest := by
            have := GW_code 0 rest
            rw [Jb_zero, zero_add] at this; simpa using this
          rw [c3] at c1
          rw [om_odd] at c2
          have hCr' : CW r = 3 * b' := by exact_mod_cast hCr
          have : CW (r + 2 * 2 ^ (2 * i + 1) + 2 * (2 * Jb rest)) + 4 ≤ 3 * (2 ^ (s + 1) + b') := by
            omega
          have : (CW (r + 2 * 2 ^ (2 * i + 1) + 2 * (2 * Jb rest)) : ℤ) + 4 ≤
              3 * ((2 ^ (s + 1) + b' : ℕ) : ℤ) := by exact_mod_cast this
          linarith
      have := (L _).add_mem hA hB
      convert this using 1; ring

end nil
end BN

namespace BN
section socle
open Polynomial

/-- Odd polynomials. -/
def OddP (r : Polynomial (ZMod 2)) : Prop := ∀ j, r.coeff j ≠ 0 → j % 2 = 1

noncomputable def lt (τ : ℕ → Polynomial (ZMod 2)) : Polynomial (ZMod 2) →ₗ[ZMod 2] Polynomial (ZMod 2) :=
  Polynomial.lsum fun k => LinearMap.toSpanSingleton _ _ (τ k)

lemma lt_eq (τ : ℕ → Polynomial (ZMod 2)) (r : Polynomial (ZMod 2)) :
    lt τ r = r.sum fun k c => c • τ k := by
  unfold lt; rw [Polynomial.lsum_apply]; rfl

lemma lt_sum (τ : ℕ → Polynomial (ZMod 2)) (r : Polynomial (ZMod 2)) :
    lt τ r = ∑ k ∈ r.support, r.coeff k • τ k := by
  rw [lt_eq]; rfl

lemma T_smul {p : ℕ} (c : ZMod 2) (f : PowerSeries (ZMod 2)) : T p (c • f) = c • T p f := by
  ext n
  rw [PowerSeries.coeff_smul, T_coeff, T_coeff, PowerSeries.coeff_smul]
  split_ifs
  · rw [PowerSeries.coeff_smul, smul_add]
  · rw [add_zero, add_zero]

lemma T_sum {p : ℕ} (hp : 0 < p) (s : Finset ℕ) (f : ℕ → PowerSeries (ZMod 2)) :
    T p (∑ k ∈ s, f k) = ∑ k ∈ s, T p (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [T_zero hp]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, T_add hp, ih]

lemma aeval_sum (r : Polynomial (ZMod 2)) :
    Polynomial.aeval dl r = ∑ k ∈ r.support, r.coeff k • dl ^ k := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.support]
  symm
  refine sum_subset ?_ ?_
  · intro k hk
    rw [mem_range]
    have := Polynomial.le_natDegree_of_mem_supp k hk
    omega
  · intro k _ hk
    have : r.coeff k = 0 := by
      by_contra h; exact hk (Polynomial.mem_support_iff.2 h)
    rw [this, zero_smul]

lemma T_aeval {p : ℕ} (hp : 0 < p) {τ : ℕ → Polynomial (ZMod 2)}
    (h : ∀ k, T p (dl ^ k) = Polynomial.aeval dl (τ k)) (r : Polynomial (ZMod 2)) :
    T p (Polynomial.aeval dl r) = Polynomial.aeval dl (lt τ r) := by
  rw [aeval_sum, T_sum hp, lt_sum, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [T_smul, h, map_smul]

/-- Odd polynomials give odd series. -/
lemma odd_series {r : Polynomial (ZMod 2)} (h : OddP r) (n : ℕ)
    (hn : PowerSeries.coeff n (Polynomial.aeval dl r) ≠ 0) : n % 2 = 1 := by
  rw [aeval_sum, map_sum] at hn
  obtain ⟨k, hk, hne⟩ := exists_ne_zero_of_sum_ne_zero hn
  rw [PowerSeries.coeff_smul, smul_eq_mul] at hne
  have h1 := (dl_pow k).1 n (right_ne_zero_of_mul hne)
  have h2 := h k (Polynomial.mem_support_iff.1 hk)
  omega

lemma T_odd {p : ℕ} (hp : p % 2 = 1) {f : PowerSeries (ZMod 2)}
    (h : ∀ n, PowerSeries.coeff n f ≠ 0 → n % 2 = 1) (n : ℕ)
    (hn : PowerSeries.coeff n (T p f) ≠ 0) : n % 2 = 1 := by
  rw [T_coeff] at hn
  by_contra hev
  apply hn
  have h0 : n % 2 = 0 := by omega
  have z1 : PowerSeries.coeff (p * n) f = 0 := by
    by_contra hne
    have := h _ hne
    rw [Nat.mul_mod, h0] at this; simp at this
  rw [z1, zero_add]
  split_ifs with hd
  · by_contra hne
    have := h _ hne
    obtain ⟨m, rfl⟩ := hd
    have hp0 : 0 < p := by omega
    rw [Nat.mul_div_cancel_left _ hp0] at this
    rw [Nat.mul_mod, hp, this] at h0
    simp at h0
  · rfl

lemma oddP_of_series {r : Polynomial (ZMod 2)}
    (h : ∀ n, PowerSeries.coeff n (Polynomial.aeval dl r) ≠ 0 → n % 2 = 1) : OddP r := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj
  by_contra hodd
  have e := aeval_coeff_low r j (by
    intro i hi hne
    have := ih i hi hne
    omega)
  exact hodd (h j (by rw [e]; exact hj))

/-- `T_p` on odd polynomials in `Δ`. -/
lemma stabR {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (r : Polynomial (ZMod 2)) (hr : OddP r) :
    ∃ r', OddP r' ∧ T p (Polynomial.aeval dl r) = Polynomial.aeval dl r' := by
  choose τ hτ using fun k => stab hp hp2 k
  refine ⟨lt τ r, ?_, T_aeval hp.pos (fun k => (hτ k).2) r⟩
  apply oddP_of_series
  intro n hn
  rw [← T_aeval hp.pos (fun k => (hτ k).2) r] at hn
  exact T_odd (Nat.odd_iff.1 (hp.odd_of_ne_two hp2)) (odd_series hr) n hn

lemma lt3_mem {c : ℤ} {r : Polynomial (ZMod 2)} (hr : OddP r) (h : r ∈ L c) : lt t3 r ∈ L (c - 2) := by
  rw [lt_sum]
  refine (L _).sum_mem fun k hk => (L _).smul_mem _ ?_
  have hne := Polynomial.mem_support_iff.1 hk
  have := h k hne
  exact L_mono (by linarith) (F3 k (hr k hne))

lemma lt5_mem {c : ℤ} {r : Polynomial (ZMod 2)} (h : r ∈ L c) : lt t5 r ∈ L (c - 3) := by
  rw [lt_sum]
  refine (L _).sum_mem fun k hk => (L _).smul_mem _ ?_
  have hne := Polynomial.mem_support_iff.1 hk
  have := h k hne
  exact L_mono (by linarith) (F5 k)

lemma lt_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {τ : ℕ → Polynomial (ZMod 2)}
    (h : ∀ k, T p (dl ^ k) = Polynomial.aeval dl (τ k)) {r : Polynomial (ZMod 2)} (hr : OddP r) :
    OddP (lt τ r) := by
  apply oddP_of_series
  intro n hn
  rw [← T_aeval hp.pos h r] at hn
  exact T_odd (Nat.odd_iff.1 (hp.odd_of_ne_two hp2)) (odd_series hr) n hn

lemma coeff_zero_of_L {c : ℤ} {r : Polynomial (ZMod 2)} (h : r ∈ L c) {j : ℕ} (hj : c < CW j) :
    r.coeff j = 0 := by
  by_contra hne
  have := h j hne
  linarith

/-- Common kernel of `T_3` and `T_5` on graded pieces. -/
lemma socle {g : Polynomial (ZMod 2)} (hg : OddP g) {c : ℤ} (hc : 0 ≤ c)
    (h3 : lt t3 g ∈ L (c - 2)) (h5 : lt t5 g ∈ L (c - 3)) : g ∈ L c := by
  by_contra hcon
  -- a leading exponent
  have hex : ∃ k ∈ g.support, c < CW k := by
    by_contra h
    push Not at h
    exact hcon fun j hj => h j (Polynomial.mem_support_iff.2 hj)
  obtain ⟨k0, hk0, hk0c⟩ := hex
  obtain ⟨k, hk, hmax⟩ := exists_max_image g.support CW ⟨k0, hk0⟩
  have hkc : c < CW k := lt_of_lt_of_le hk0c (by exact_mod_cast hmax k0 hk0)
  have hlead : ∀ j ∈ g.support, (CW j : ℤ) ≤ CW k := fun j hj => by exact_mod_cast hmax j hj
  by_cases hA : ∃ a b, Kc a b ∈ g.support ∧ CW (Kc a b) = CW k ∧ 1 ≤ a
  · obtain ⟨a, b, hab, hCW, ha⟩ := hA
    have hco : (lt t3 g).coeff (Kc (a - 1) b) ≠ 0 := by
      rw [lt_sum, finsetSum_coeff, sum_eq_single (Kc a b)]
      · rw [coeff_smul, smul_eq_mul]
        have h1 := (F3lead _ a b rfl).2 ha
        have h2 := coeff_zero_of_L h1 (j := Kc (a - 1) b) (by
          rw [CW_Kc, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub ha]; push_cast; linarith)
        rw [coeff_add, coeff_X_pow, if_pos rfl] at h2
        have h3 : (t3 (Kc a b)).coeff (Kc (a - 1) b) = 1 := by
          have : ∀ x : ZMod 2, x + 1 = 0 → x = 1 := by decide
          exact this _ h2
        rw [h3, mul_one]
        exact Polynomial.mem_support_iff.1 hab
      · intro j hj hne
        rw [coeff_smul, smul_eq_mul]
        have hjo := hg j (Polynomial.mem_support_iff.1 hj)
        obtain ⟨a', b', rfl⟩ := Kc_surj hjo
        have hle := hlead _ hj
        rw [← hCW, CW_Kc, CW_Kc] at hle
        push_cast at hle
        have hz : (t3 (Kc a' b')).coeff (Kc (a - 1) b) = 0 := by
          have hcw : (CW (Kc (a - 1) b) : ℤ) = 2 * a + 3 * b - 2 := by
            rw [CW_Kc, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub ha]; push_cast; ring
          rcases lt_or_eq_of_le hle with hlt | heq
          · refine coeff_zero_of_L (F3 _ hjo) ?_
            rw [hcw, CW_Kc]; push_cast; linarith
          · rcases Nat.eq_zero_or_pos a' with h0 | h0
            · refine coeff_zero_of_L ((F3lead _ a' b' rfl).1 h0) ?_
              rw [hcw]; rw [h0] at heq; push_cast at heq; linarith
            · have h1 := (F3lead _ a' b' rfl).2 h0
              have h2 := coeff_zero_of_L h1 (j := Kc (a - 1) b) (by rw [hcw]; linarith)
              rw [coeff_add, coeff_X_pow, if_neg, add_zero] at h2
              · exact h2
              · intro h
                obtain ⟨h4, h5⟩ := Kc_inj h
                apply hne
                rw [h5, show a' = a by omega]
        rw [hz, mul_zero]
      · intro h; exact absurd hab h
    have := h3 _ hco
    rw [CW_Kc, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub ha] at this
    rw [← hCW, CW_Kc] at hkc
    push_cast at this hkc
    linarith
  · push Not at hA
    obtain ⟨a, b, rfl⟩ := Kc_surj (hg k (Polynomial.mem_support_iff.1 hk))
    have ha : a = 0 := by
      have := hA a b hk rfl; omega
    subst ha
    have hb : 1 ≤ b := by
      rw [CW_Kc] at hkc; push_cast at hkc
      by_contra h
      have : b = 0 := by omega
      subst this; norm_num at hkc; linarith
    have hco : (lt t5 g).coeff (Kc 0 (b - 1)) ≠ 0 := by
      have hcw : (CW (Kc 0 (b - 1)) : ℤ) = 3 * b - 3 := by
        rw [CW_Kc, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hb]; push_cast; ring
      rw [lt_sum, finsetSum_coeff, sum_eq_single (Kc 0 b)]
      · rw [coeff_smul, smul_eq_mul]
        have h1 := F5lead b hb
        have h2 := coeff_zero_of_L h1 (j := Kc 0 (b - 1)) (by rw [hcw]; linarith)
        rw [coeff_add, coeff_X_pow, if_pos rfl] at h2
        have h3 : (t5 (Kc 0 b)).coeff (Kc 0 (b - 1)) = 1 := by
          have : ∀ x : ZMod 2, x + 1 = 0 → x = 1 := by decide
          exact this _ h2
        rw [h3, mul_one]
        exact Polynomial.mem_support_iff.1 hk
      · intro j hj hne
        rw [coeff_smul, smul_eq_mul]
        have hjo := hg j (Polynomial.mem_support_iff.1 hj)
        obtain ⟨a', b', rfl⟩ := Kc_surj hjo
        have hle := hlead _ hj
        rw [CW_Kc, CW_Kc] at hle
        push_cast at hle
        have hlt : (2 * a' + 3 * b' : ℤ) < 3 * b := by
          rcases lt_or_eq_of_le hle with hlt | heq
          · linarith
          · exfalso
            have h1 := hA a' b' hj (by rw [CW_Kc, CW_Kc]; zify; linarith)
            have ha0 : a' = 0 := by omega
            subst ha0
            apply hne
            have : b' = b := by push_cast at heq; omega
            rw [this]
        have hz : (t5 (Kc a' b')).coeff (Kc 0 (b - 1)) = 0 := by
          refine coeff_zero_of_L (F5 _) ?_
          rw [hcw, CW_Kc]; push_cast; linarith
        rw [hz, mul_zero]
      · intro h; exact absurd hk h
    have := h5 _ hco
    rw [CW_Kc, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hb] at this
    rw [CW_Kc] at hkc
    push_cast at this hkc
    linarith

lemma L_neg {c : ℤ} (hc : c < 0) {r : Polynomial (ZMod 2)} (h : r ∈ L c) : r = 0 := by
  ext j
  rw [coeff_zero]
  exact coeff_zero_of_L h (by have : (0 : ℤ) ≤ CW j := by positivity
                              linarith)

/-- Every `T_p` lowers the weight by two. -/
lemma lower {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (n : ℕ) : ∀ (c : ℤ), c ≤ n → ∀ r r' : Polynomial (ZMod 2),
    OddP r → OddP r' → r ∈ L c → T p (Polynomial.aeval dl r) = Polynomial.aeval dl r' →
    r' ∈ L (c - 2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c hcn r r' hr hr' hL hT
  by_cases hc0 : c < 0
  · rw [L_neg hc0 hL, map_zero, T_zero hp.pos] at hT
    have : r' = 0 := aeval_inj (by rw [map_zero]; exact hT.symm)
    rw [this]; exact (L _).zero_mem
  push Not at hc0
  by_cases hc2 : c < 2
  · -- only Δ itself
    have hr1 : r = C (r.coeff 1) * X := by
      ext j
      rw [coeff_C_mul, coeff_X]
      by_cases hj : 1 = j
      · rw [if_pos hj, mul_one, hj]
      · rw [if_neg hj, mul_zero]
        by_contra hne
        have h1 := hL j hne
        obtain ⟨a, b, rfl⟩ := Kc_surj (hr j hne)
        rw [CW_Kc] at h1
        push_cast at h1
        have : a = 0 ∧ b = 0 := by omega
        obtain ⟨rfl, rfl⟩ := this
        exact hj Kc_zero.symm
    rw [hr1, ← smul_eq_C_mul, map_smul, aeval_X, T_smul, T_dl hp hp2, smul_zero] at hT
    have : r' = 0 := aeval_inj (by rw [map_zero]; exact hT.symm)
    rw [this]; exact (L _).zero_mem
  push Not at hc2
  have hn2 : 2 ≤ n := by
    have : (2 : ℤ) ≤ n := hc2.trans hcn
    exact_mod_cast this
  have p3 : Nat.Prime 3 := Nat.prime_three
  have p5 : Nat.Prime 5 := Nat.prime_five
  refine socle hr' (by linarith) ?_ ?_
  · have e : T p (Polynomial.aeval dl (lt t3 r)) = Polynomial.aeval dl (lt t3 r') := by
      rw [← T_aeval three_pos T3_eq, ← T_aeval three_pos T3_eq, ← hT, T_comm hp p3]
    exact ih (n - 2) (by omega) (c - 2) (by rw [Nat.cast_sub hn2]; push_cast; linarith) _ _
      (lt_odd p3 (by norm_num) T3_eq hr) (lt_odd p3 (by norm_num) T3_eq hr') (lt3_mem hr hL) e
  · have e : T p (Polynomial.aeval dl (lt t5 r)) = Polynomial.aeval dl (lt t5 r') := by
      rw [← T_aeval (by norm_num) T5_eq, ← T_aeval (by norm_num) T5_eq, ← hT, T_comm hp p5]
    have := ih (n - 2) (by omega) (c - 3) (by rw [Nat.cast_sub hn2]; push_cast; linarith) _ _
      (lt_odd p5 (by norm_num) T5_eq hr) (lt_odd p5 (by norm_num) T5_eq hr') (lt5_mem hL) e
    exact L_mono (by linarith) this

/-- Nilpotency. -/
lemma nilp (l : List ℕ) (hl : ∀ p ∈ l, p.Prime ∧ p ≠ 2) : ∀ (c : ℤ) (r : Polynomial (ZMod 2)), OddP r →
    r ∈ L c → c < 2 * l.length → l.foldl (fun g p => T p g) (Polynomial.aeval dl r) = 0 := by
  induction l with
  | nil =>
    intro c r _ hL hc
    simp only [List.length_nil, Nat.cast_zero, mul_zero] at hc
    rw [List.foldl_nil, L_neg hc hL, map_zero]
  | cons p l ih =>
    intro c r hr hL hc
    obtain ⟨hp, hp2⟩ := hl p (List.mem_cons_self)
    obtain ⟨r', hr', hT⟩ := stabR hp hp2 r hr
    rw [List.foldl_cons, hT]
    refine ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) (c - 2) r' hr' ?_ ?_
    · exact lower hp hp2 c.toNat c (Int.self_le_toNat c) r r' hr hr' hL hT
    · rw [List.length_cons] at hc; push_cast at hc; linarith

/-- Coefficients at `n` divisible exactly once by given primes. -/
lemma chain (l : List ℕ) (hl : l.Nodup) : ∀ (f : PowerSeries (ZMod 2)) (n : ℕ),
    (∀ p ∈ l, p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n) →
    ∃ m, PowerSeries.coeff n f = PowerSeries.coeff m (l.foldl (fun g p => T p g) f) := by
  induction l with
  | nil => intro f n _; exact ⟨n, rfl⟩
  | cons p l ih =>
    intro f n h
    obtain ⟨hp, ⟨m, rfl⟩, hp2⟩ := h p (List.mem_cons_self)
    rw [List.nodup_cons] at hl
    have hpm : ¬ p ∣ m := by
      rintro ⟨d, rfl⟩
      exact hp2 ⟨d, by ring⟩
    have e : PowerSeries.coeff (p * m) f = PowerSeries.coeff m (T p f) := by
      rw [T_coeff, if_neg hpm, add_zero]
    obtain ⟨m', hm'⟩ := ih hl.2 (T p f) m (by
      intro q hq
      obtain ⟨hq1, hq2, hq3⟩ := h q (List.mem_cons_of_mem _ hq)
      have hne : q ≠ p := by rintro rfl; exact hl.1 hq
      refine ⟨hq1, ?_, fun h4 => hq3 (h4.mul_left p)⟩
      rcases hq1.dvd_mul.1 hq2 with h5 | h5
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hq1 hp).1 h5) hne
      · exact h5)
    exact ⟨m', by rw [List.foldl_cons, e, hm']⟩

lemma Jb_full (s : ℕ) : 3 * Jb (2 ^ s - 1) + 1 = 4 ^ s := by
  induction s with
  | zero => simp [Jb_zero]
  | succ s ih =>
    have : 2 ^ (s + 1) - 1 = 2 * (2 ^ s - 1) + 1 := by
      have : 0 < 2 ^ s := by positivity
      rw [pow_succ]; omega
    rw [this, Jb_two_mul_add_one, pow_succ]; omega

/-- The exponent `(4^t - 1)/3`. -/
lemma kt (t : ℕ) (ht : 0 < t) : (4 ^ t - 1) / 3 = Kc 0 (2 ^ (t - 1) - 1) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have := Jb_full s
  unfold Kc
  rw [Jb_zero, Nat.add_sub_cancel, pow_succ]
  omega

/-- Primes dividing exactly once are few on the support of `Δ^((4^t-1)/3)`. -/
lemma support_few (t : ℕ) (ht : 0 < t) (n : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n)
    (hn : PowerSeries.coeff n (dl ^ ((4 ^ t - 1) / 3)) ≠ 0) : 2 * S.card ≤ 3 * 2 ^ (t - 1) := by
  by_contra hcon
  push Not at hcon
  apply hn
  set k := (4 ^ t - 1) / 3 with hk
  have hkK : k = Kc 0 (2 ^ (t - 1) - 1) := kt t ht
  obtain ⟨m, hm⟩ := chain S.toList S.nodup_toList (dl ^ k) n (by
    intro p hp
    obtain ⟨h1, _, h3, h4⟩ := hS p (mem_toList.1 hp)
    exact ⟨h1, h3, h4⟩)
  have e : dl ^ k = Polynomial.aeval dl (X ^ k : Polynomial (ZMod 2)) := by simp
  have hcw : (CW k : ℤ) ≤ 3 * 2 ^ (t - 1) := by
    rw [hkK, CW_Kc]
    have : 3 * (2 ^ (t - 1) - 1) ≤ 3 * 2 ^ (t - 1) := by omega
    push_cast; exact_mod_cast (by omega : 2 * 0 + 3 * (2 ^ (t - 1) - 1) ≤ 3 * 2 ^ (t - 1))
  have h0 := nilp S.toList (by
    intro p hp
    obtain ⟨h1, h2, _⟩ := hS p (mem_toList.1 hp)
    exact ⟨h1, h2⟩) (3 * 2 ^ (t - 1)) (X ^ k) (by
    intro j hj
    rw [coeff_X_pow] at hj
    have : j = k := by by_contra h; rw [if_neg h] at hj; exact hj rfl
    rw [this, hkK]; exact Kc_odd _ _) (X_mem hcw) (by
    rw [length_toList]
    exact_mod_cast hcon)
  rw [hm, e, h0, map_zero]

end socle
end BN

end BNpart

namespace PPH2
open Finset PowerSeries

/- ### Mertens-type upper bound -/

lemma sum_log_eq (n : ℕ) :
    ∑ k ∈ Ioc 0 n, Real.log k =
      ∑ d ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt d * ((n / d : ℕ) : ℝ) := by
  have h := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum ArithmeticFunction.vonMangoldt n
  rw [ArithmeticFunction.vonMangoldt_mul_zeta] at h
  simpa using h

lemma sum_prime_floor_log_le (n : ℕ) :
    ∑ p ∈ Ioc 0 n with p.Prime, ((n / p : ℕ) : ℝ) * Real.log p ≤ n * Real.log n := by
  have h1 : ∑ p ∈ Ioc 0 n with p.Prime, ((n / p : ℕ) : ℝ) * Real.log p ≤
      ∑ d ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt d * ((n / d : ℕ) : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun d _ => ?_
    split_ifs with hd
    · rw [ArithmeticFunction.vonMangoldt_apply_prime hd, mul_comm]
    · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
  have h2 : ∑ k ∈ Ioc 0 n, Real.log k ≤ n * Real.log n := by
    calc ∑ k ∈ Ioc 0 n, Real.log k ≤ ∑ _k ∈ Ioc 0 n, Real.log n := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_Ioc] at hk
          exact Real.log_le_log (by exact_mod_cast hk.1) (by exact_mod_cast hk.2)
      _ = n * Real.log n := by simp
  rw [← sum_log_eq] at h1
  exact h1.trans h2

lemma sum_log_div_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ Ioc 0 n with p.Prime, Real.log p / p ≤ Real.log n + Real.log 4 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hθ : ∑ p ∈ Ioc 0 n with p.Prime, Real.log p ≤ Real.log 4 * n := by
    have := Chebyshev.theta_le_log4_mul_x (x := (n : ℝ)) hn0.le
    simpa [Chebyshev.theta] using this
  have key : (n : ℝ) * ∑ p ∈ Ioc 0 n with p.Prime, Real.log p / p ≤
      n * Real.log n + Real.log 4 * n := by
    rw [Finset.mul_sum]
    calc ∑ p ∈ Ioc 0 n with p.Prime, (n : ℝ) * (Real.log p / p)
        ≤ ∑ p ∈ Ioc 0 n with p.Prime, (((n / p : ℕ) : ℝ) * Real.log p + Real.log p) := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [Finset.mem_filter, Finset.mem_Ioc] at hp
          have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.1.1
          have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.1.1)
          have hdiv : (n : ℝ) / p ≤ ((n / p : ℕ) : ℝ) + 1 := by
            rw [div_le_iff₀ hp0]
            have h1 := Nat.lt_mul_div_succ n hp.1.1
            have h2 : (n : ℝ) < p * (((n / p : ℕ) : ℝ) + 1) := by exact_mod_cast h1
            linarith
          calc (n : ℝ) * (Real.log p / p) = (n / p) * Real.log p := by ring
            _ ≤ (((n / p : ℕ) : ℝ) + 1) * Real.log p := mul_le_mul_of_nonneg_right hdiv hlog
            _ = _ := by ring
      _ = ∑ p ∈ Ioc 0 n with p.Prime, ((n / p : ℕ) : ℝ) * Real.log p +
            ∑ p ∈ Ioc 0 n with p.Prime, Real.log p := Finset.sum_add_distrib
      _ ≤ n * Real.log n + Real.log 4 * n := add_le_add (sum_prime_floor_log_le n) hθ
  have h3 : (n : ℝ) * ∑ p ∈ Ioc 0 n with p.Prime, Real.log p / p ≤
      n * (Real.log n + Real.log 4) := by
    linarith
  exact le_of_mul_le_mul_left h3 hn0

lemma mertens_step (a b A c : ℝ) (ha : 0 < a) (hab : a ≤ b) (hA : A ≤ a + c) :
    (A - c) * (1 / a - 1 / b) ≤ Real.log b - Real.log a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hd : 0 ≤ 1 / a - 1 / b := by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le ha hab
  have h1 : (A - c) * (1 / a - 1 / b) ≤ a * (1 / a - 1 / b) :=
    mul_le_mul_of_nonneg_right (by linarith) hd
  have h2 : a * (1 / a - 1 / b) = 1 - (b / a)⁻¹ := by
    field_simp
  have h3 : 1 - (b / a)⁻¹ ≤ Real.log (b / a) := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at h3
  linarith

lemma prime_sum_succ (g : ℕ → ℝ) (N : ℕ) :
    ∑ p ∈ Ioc 0 (N + 1) with p.Prime, g p =
      ∑ p ∈ Ioc 0 N with p.Prime, g p + if (N + 1).Prime then g (N + 1) else 0 := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_Ioc_succ_top (Nat.zero_le N)]

lemma mertens_pot (N : ℕ) (hN : 2 ≤ N) :
    (∑ p ∈ Ioc 0 N with p.Prime, (1 : ℝ) / p) -
        (∑ p ∈ Ioc 0 N with p.Prime, Real.log p / p) / Real.log N +
        Real.log 4 / Real.log N - Real.log (Real.log N) ≤ 2 - Real.log (Real.log 2) := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h1 : ∑ p ∈ Ioc (0 : ℕ) 2 with p.Prime, (1 : ℝ) / p = 1 / 2 := by
      rw [prime_sum_succ, prime_sum_succ]
      simp [Nat.prime_two, Nat.not_prime_one]
    have h2 : ∑ p ∈ Ioc (0 : ℕ) 2 with p.Prime, Real.log p / p = Real.log 2 / 2 := by
      rw [prime_sum_succ, prime_sum_succ]
      simp [Nat.prime_two]
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [h1, h2, h4]
    have e1 : Real.log 2 / 2 / Real.log ((2 : ℕ) : ℝ) = 1 / 2 := by
      rw [Nat.cast_ofNat]
      field_simp
    have e2 : 2 * Real.log 2 / Real.log ((2 : ℕ) : ℝ) = 2 := by
      rw [Nat.cast_ofNat]
      field_simp
    rw [e1, e2]
    norm_num
  | succ N hN ih =>
    have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have ha : 0 < Real.log N := Real.log_pos (by linarith)
    have hab : Real.log N ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) (by push_cast; linarith)
    have hb : 0 < Real.log ((N + 1 : ℕ) : ℝ) := lt_of_lt_of_le ha hab
    have hA := sum_log_div_le N (by omega)
    have hstep := mertens_step (Real.log N) (Real.log ((N + 1 : ℕ) : ℝ))
      (∑ p ∈ Ioc 0 N with p.Prime, Real.log p / p) (Real.log 4) ha hab hA
    rw [prime_sum_succ, prime_sum_succ]
    by_cases hp : (N + 1).Prime
    · rw [if_pos hp, if_pos hp]
      have e : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) =
          (Real.log ((N + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) / Real.log ((N + 1 : ℕ) : ℝ) := by
        field_simp
      have e2 : (∑ p ∈ Ioc 0 N with p.Prime, Real.log p / p +
            Real.log ((N + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) / Real.log ((N + 1 : ℕ) : ℝ) =
          (∑ p ∈ Ioc 0 N with p.Prime, Real.log p / p) / Real.log ((N + 1 : ℕ) : ℝ) +
            (Real.log ((N + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) / Real.log ((N + 1 : ℕ) : ℝ) :=
        add_div _ _ _
      rw [e2, ← e]
      have e3 : (∑ p ∈ Ioc 0 N with p.Prime, Real.log p / p - Real.log 4) *
          (1 / Real.log N - 1 / Real.log ((N + 1 : ℕ) : ℝ)) =
          (∑ p ∈ Ioc 0 N with p.Prime, Real.log p / p) / Real.log N -
            (∑ p ∈ Ioc 0 N with p.Prime, Real.log p / p) / Real.log ((N + 1 : ℕ) : ℝ) -
            Real.log 4 / Real.log N + Real.log 4 / Real.log ((N + 1 : ℕ) : ℝ) := by
        ring
      rw [e3] at hstep
      linarith
    · rw [if_neg hp, if_neg hp, add_zero, add_zero]
      have e3 : (∑ p ∈ Ioc 0 N with p.Prime, Real.log p / p - Real.log 4) *
          (1 / Real.log N - 1 / Real.log ((N + 1 : ℕ) : ℝ)) =
          (∑ p ∈ Ioc 0 N with p.Prime, Real.log p / p) / Real.log N -
            (∑ p ∈ Ioc 0 N with p.Prime, Real.log p / p) / Real.log ((N + 1 : ℕ) : ℝ) -
            Real.log 4 / Real.log N + Real.log 4 / Real.log ((N + 1 : ℕ) : ℝ) := by
        ring
      rw [e3] at hstep
      linarith

lemma neg_log_log_two : -Real.log (Real.log 2) ≤ 0.37 := by
  have h1 : (1.4468 : ℝ) ≤ Real.exp 0.37 := by
    calc (1.4468 : ℝ) ≤ ∑ i ∈ Finset.range 4, (0.37 : ℝ) ^ i / (i.factorial : ℝ) := by
          norm_num [Finset.sum_range_succ, Nat.factorial_succ]
      _ ≤ _ := Real.sum_le_exp_of_nonneg (by norm_num) _
  have h2 : Real.exp (-0.37) ≤ Real.log 2 := by
    rw [Real.exp_neg]
    have h3 : (Real.exp 0.37)⁻¹ ≤ (1.4468 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
    have h4 : (1.4468 : ℝ)⁻¹ ≤ 0.6931 := by norm_num
    linarith [Real.log_two_gt_d9]
  have h5 : (-0.37 : ℝ) ≤ Real.log (Real.log 2) :=
    (Real.le_log_iff_exp_le (Real.log_pos (by norm_num))).2 h2
  linarith

theorem mertens_upper (N : ℕ) (hN : 2 ≤ N) :
    ∑ p ∈ Ioc 0 N with p.Prime, (1 : ℝ) / p ≤ Real.log (Real.log N) + 3.37 := by
  have h1 := mertens_pot N hN
  have h2 := sum_log_div_le N (by omega)
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have h3 : (∑ p ∈ Ioc 0 N with p.Prime, Real.log p / p) / Real.log N ≤
      1 + Real.log 4 / Real.log N := by
    rw [div_le_iff₀ hlogN, add_mul, one_mul, div_mul_cancel₀ _ hlogN.ne']
    exact h2
  have h4 := neg_log_log_two
  linarith

/- ### The weight -/

/-- `y ^ #{p : p ∥ n}` on odd `n`, zero on even `n`. -/
noncomputable def fy (y : ℝ) (n : ℕ) : ℝ :=
  if n % 2 = 1 then ∏ p ∈ n.primeFactors, (if n.factorization p = 1 then y else 1) else 0

lemma fy_nonneg {y : ℝ} (hy : 0 ≤ y) (n : ℕ) : 0 ≤ fy y n := by
  unfold fy
  split_ifs
  · refine Finset.prod_nonneg fun p _ => ?_
    split_ifs
    · exact hy
    · exact zero_le_one
  · exact le_rfl

lemma fy_le_one {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (n : ℕ) : fy y n ≤ 1 := by
  unfold fy
  split_ifs
  · refine Finset.prod_le_one (fun p _ => ?_) (fun p _ => ?_)
    · split_ifs
      · exact hy0
      · exact zero_le_one
    · split_ifs
      · exact hy1
      · exact le_rfl
  · exact zero_le_one

lemma fy_one (y : ℝ) : fy y 1 = 1 := by simp [fy]

lemma fy_even (y : ℝ) {n : ℕ} (h : n % 2 = 0) : fy y n = 0 := by
  unfold fy
  rw [if_neg (by omega)]

lemma fy_mul (y : ℝ) {m n : ℕ} (h : Nat.Coprime m n) : fy y (m * n) = fy y m * fy y n := by
  by_cases hm : m % 2 = 1
  · by_cases hn : n % 2 = 1
    · have hmn : (m * n) % 2 = 1 := by rw [Nat.mul_mod, hm, hn]
      have hm0 : m ≠ 0 := by rintro rfl; simp at hm
      have hn0 : n ≠ 0 := by rintro rfl; simp at hn
      have hdis := h.disjoint_primeFactors
      unfold fy
      rw [if_pos hmn, if_pos hm, if_pos hn, Nat.primeFactors_mul hm0 hn0,
        Finset.prod_union hdis]
      congr 1
      · refine Finset.prod_congr rfl fun p hp => ?_
        have hpn : n.factorization p = 0 := by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
          exact Finset.disjoint_left.1 hdis hp
        rw [Nat.factorization_mul hm0 hn0, Finsupp.add_apply, hpn, add_zero]
      · refine Finset.prod_congr rfl fun p hp => ?_
        have hpm : m.factorization p = 0 := by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
          exact Finset.disjoint_right.1 hdis hp
        rw [Nat.factorization_mul hm0 hn0, Finsupp.add_apply, hpm, zero_add]
    · have hn2 : n % 2 = 0 := by omega
      have hmn : (m * n) % 2 = 0 := by rw [Nat.mul_mod, hn2]; simp
      rw [fy_even y hmn, fy_even y hn2, mul_zero]
  · have hm2 : m % 2 = 0 := by omega
    have hmn : (m * n) % 2 = 0 := by rw [Nat.mul_mod, hm2]; simp
    rw [fy_even y hmn, fy_even y hm2, zero_mul]

lemma fy_prime (y : ℝ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : fy y p = y := by
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  unfold fy
  rw [if_pos hodd, hp.primeFactors, Finset.prod_singleton, hp.factorization, Finsupp.single_eq_same,
    if_pos rfl]

lemma fy_prime_pow (y : ℝ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (j : ℕ) :
    fy y (p ^ (j + 2)) = 1 := by
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hpow : (p ^ (j + 2)) % 2 = 1 := by rw [Nat.pow_mod, hodd]; simp
  unfold fy
  rw [if_pos hpow, Nat.primeFactors_prime_pow (by omega) hp, Finset.prod_singleton,
    hp.factorization_pow, Finsupp.single_eq_same, if_neg (by omega)]

lemma fy_mul_prime_le {y : ℝ} (hy0 : 0 ≤ y) {p m : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) :
    fy y (m * p) ≤ y * fy y m := by
  by_cases hp2 : p = 2
  · have h0 : (m * p) % 2 = 0 := by rw [hp2]; omega
    rw [fy_even y h0]
    exact mul_nonneg hy0 (fy_nonneg hy0 m)
  · have hc : Nat.Coprime m p := ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm).symm
    rw [fy_mul y hc, fy_prime y hp hp2, mul_comm]

lemma fy_ge_pow {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) {n h : ℕ} (hn : n % 2 = 1)
    (hw : (n.primeFactors.filter fun p => n.factorization p = 1).card ≤ h) : y ^ h ≤ fy y n := by
  unfold fy
  rw [if_pos hn, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  exact pow_le_pow_of_le_one hy0 hy1 hw

/-- The weight divided by `n`. -/
noncomputable def Fy (y : ℝ) (n : ℕ) : ℝ := fy y n / n

lemma Fy_nonneg {y : ℝ} (hy : 0 ≤ y) (n : ℕ) : 0 ≤ Fy y n :=
  div_nonneg (fy_nonneg hy n) (Nat.cast_nonneg n)

lemma Fy_one (y : ℝ) : Fy y 1 = 1 := by simp [Fy, fy_one]

lemma Fy_mul (y : ℝ) {m n : ℕ} (h : Nat.Coprime m n) : Fy y (m * n) = Fy y m * Fy y n := by
  unfold Fy
  rw [fy_mul y h, Nat.cast_mul, mul_div_mul_comm]

lemma Fy_pow_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (p ν : ℕ) :
    Fy y (p ^ ν) ≤ ((p : ℝ)⁻¹) ^ ν := by
  unfold Fy
  rw [Nat.cast_pow, inv_pow, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg p) ν))
    (fy_le_one hy0 hy1 _)

lemma Fy_summable {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) {p : ℕ} (hp : p.Prime) :
    Summable fun ν : ℕ => ‖Fy y (p ^ ν)‖ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hr : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  refine Summable.of_nonneg_of_le (fun ν => norm_nonneg _) (fun ν => ?_)
    (summable_geometric_of_lt_one (inv_nonneg.2 (by positivity)) hr)
  rw [Real.norm_of_nonneg (Fy_nonneg hy0 _)]
  exact Fy_pow_le hy0 hy1 p ν

lemma Fy_tsum_two (y : ℝ) : ∑' ν : ℕ, Fy y (2 ^ ν) = 1 := by
  rw [tsum_eq_single 0]
  · simp [Fy_one]
  · intro ν hν
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hν
    have h0 : (2 ^ (j + 1)) % 2 = 0 := by rw [pow_succ]; omega
    unfold Fy
    rw [fy_even y h0, zero_div]

lemma geom_tail_eq {p : ℝ} (hp1 : 1 < p) : p⁻¹ ^ 2 * (1 - p⁻¹)⁻¹ = 1 / (p * (p - 1)) := by
  have hp0 : p ≠ 0 := by linarith
  have hp1ne : p - 1 ≠ 0 := by linarith
  have h1 : 1 - p⁻¹ = (p - 1) / p := by
    rw [sub_div, div_self hp0, one_div]
  rw [h1, inv_div, inv_pow, one_div, mul_inv, div_eq_mul_inv, sq, mul_inv]
  calc p⁻¹ * p⁻¹ * (p * (p - 1)⁻¹) = (p⁻¹ * p) * (p⁻¹ * (p - 1)⁻¹) := by ring
    _ = p⁻¹ * (p - 1)⁻¹ := by rw [inv_mul_cancel₀ hp0, one_mul]

lemma Fy_pow_succ_succ (y : ℝ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (j : ℕ) :
    Fy y (p ^ (j + 1 + 1)) = ((p : ℝ)⁻¹) ^ 2 * ((p : ℝ)⁻¹) ^ j := by
  unfold Fy
  rw [show j + 1 + 1 = j + 2 by omega, fy_prime_pow y hp hp2 j, Nat.cast_pow, ← pow_add,
    inv_pow, one_div, add_comm]

lemma tsum_split_two (g : ℕ → ℝ) (hs : Summable g) (a b c : ℝ) (h0 : g 0 = a)
    (h1 : g (0 + 1) = b) (h3 : ∑' j : ℕ, g (j + 1 + 1) = c) : ∑' ν, g ν = a + (b + c) := by
  have hs1 : Summable fun ν : ℕ => g (ν + 1) := (summable_nat_add_iff 1).2 hs
  rw [hs.tsum_eq_zero_add, hs1.tsum_eq_zero_add, h0, h1, h3]

lemma Fy_tsum_odd {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∑' ν : ℕ, Fy y (p ^ ν) = 1 + (y / p + 1 / ((p : ℝ) * (p - 1))) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hr : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hs : Summable fun ν : ℕ => Fy y (p ^ ν) := (Fy_summable hy0 hy1 hp).of_norm
  have h0 : Fy y (p ^ 0) = 1 := by rw [pow_zero, Fy_one]
  have h1 : Fy y (p ^ (0 + 1)) = y / p := by
    unfold Fy
    rw [zero_add, pow_one, fy_prime y hp hp2]
  have h3 : ∑' j : ℕ, Fy y (p ^ (j + 1 + 1)) = 1 / ((p : ℝ) * (p - 1)) := by
    rw [tsum_congr (Fy_pow_succ_succ y hp hp2), tsum_mul_left,
      tsum_geometric_of_lt_one (inv_nonneg.2 hp0.le) hr, geom_tail_eq hp1]
  exact tsum_split_two (fun ν : ℕ => Fy y (p ^ ν)) hs _ _ _ h0 h1 h3

lemma sum_Fy_le_prod {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, Fy y n ≤ ∏ p ∈ (N + 1).primesBelow, ∑' ν : ℕ, Fy y (p ^ ν) := by
  have H := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum (f := Fy y)
      (Fy_one y) (fun {m n} h => Fy_mul y h) (fun {p} hp => Fy_summable hy0 hy1 hp) (N + 1)).2
  have H2 : HasSum ((Nat.smoothNumbers (N + 1)).indicator (Fy y))
      (∏ p ∈ (N + 1).primesBelow, ∑' ν : ℕ, Fy y (p ^ ν)) := hasSum_subtype_iff_indicator.1 H
  have H3 := sum_le_hasSum (Ioc 0 N)
    (fun i _ => Set.indicator_nonneg (fun n _ => Fy_nonneg hy0 n) i) H2
  refine le_trans (le_of_eq ?_) H3
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_Ioc] at hn
  rw [Set.indicator_of_mem]
  exact Nat.mem_smoothNumbers_of_lt hn.1 (by omega)

lemma primesBelow_eq (N : ℕ) : (N + 1).primesBelow = (Ioc 0 N).filter Nat.Prime := by
  ext p
  simp only [Nat.mem_primesBelow, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h2.pos, by omega⟩, h2⟩
  · rintro ⟨⟨_, h1⟩, h2⟩
    exact ⟨by omega, h2⟩

lemma sum_c_le (N : ℕ) (hN : 2 ≤ N) :
    ∑ p ∈ Ioc 0 N with p.Prime, (if p = 2 then (0 : ℝ) else 1 / ((p : ℝ) * (p - 1))) ≤
      1 / 2 - 1 / N := by
  induction N, hN using Nat.le_induction with
  | base =>
    rw [prime_sum_succ, prime_sum_succ]
    simp [Nat.not_prime_one]
  | succ N hN ih =>
    rw [prime_sum_succ]
    have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (0 : ℝ) < N := by linarith
    have hcast : ((N + 1 : ℕ) : ℝ) = N + 1 := by push_cast; ring
    have hpos : (0 : ℝ) ≤ 1 / N - 1 / ((N + 1 : ℕ) : ℝ) := by
      rw [sub_nonneg, hcast]
      exact one_div_le_one_div_of_le hN0 (by linarith)
    have hterm : (if (N + 1).Prime then
        (if N + 1 = 2 then (0 : ℝ) else
          1 / (((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) - 1))) else 0) ≤
        1 / (N : ℝ) - 1 / ((N + 1 : ℕ) : ℝ) := by
      split_ifs with h1 h2
      · exact hpos
      · rw [hcast]
        have hN0ne : (N : ℝ) ≠ 0 := hN0.ne.symm
        have hN1ne : (N : ℝ) + 1 ≠ 0 := by linarith
        have e : (1 : ℝ) / (((N : ℝ) + 1) * ((N : ℝ) + 1 - 1)) = 1 / N - 1 / (N + 1) := by
          rw [show (N : ℝ) + 1 - 1 = N by ring, div_sub_div _ _ hN0ne hN1ne]
          congr 1
          · ring
          · ring
        rw [e]
      · exact hpos
    linarith

lemma sum_b_eq (N : ℕ) (hN : 2 ≤ N) :
    ∑ p ∈ Ioc 0 N with p.Prime, (if p = 2 then (0 : ℝ) else 1 / (p : ℝ)) =
      (∑ p ∈ Ioc 0 N with p.Prime, (1 : ℝ) / p) - 1 / 2 := by
  have h2 : (2 : ℕ) ∈ (Ioc 0 N).filter Nat.Prime := by
    rw [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨by norm_num, hN⟩, Nat.prime_two⟩
  have e : ∀ p ∈ (Ioc 0 N).filter Nat.Prime, (if p = 2 then (0 : ℝ) else 1 / (p : ℝ)) =
      1 / (p : ℝ) - (if p = 2 then 1 / (2 : ℝ) else 0) := by
    intro p _
    split_ifs with h
    · rw [h]; norm_num
    · ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib,
    Finset.sum_ite_eq' ((Ioc 0 N).filter Nat.Prime) 2 (fun _ => (1 : ℝ) / 2), if_pos h2]

lemma prod_local_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (N : ℕ) (hN : 2 ≤ N) :
    ∏ p ∈ (N + 1).primesBelow, ∑' ν : ℕ, Fy y (p ^ ν) ≤
      Real.exp (y * ((∑ p ∈ Ioc 0 N with p.Prime, (1 : ℝ) / p) - 1 / 2) + 1 / 2) := by
  rw [primesBelow_eq]
  have hloc : ∀ p ∈ (Ioc 0 N).filter Nat.Prime, ∑' ν : ℕ, Fy y (p ^ ν) ≤
      Real.exp (y * (if p = 2 then (0 : ℝ) else 1 / (p : ℝ)) +
        (if p = 2 then (0 : ℝ) else 1 / ((p : ℝ) * (p - 1)))) := by
    intro p hp
    have hpp : p.Prime := (Finset.mem_filter.1 hp).2
    by_cases h2 : p = 2
    · rw [if_pos h2, if_pos h2, h2, Fy_tsum_two]
      simp
    · rw [if_neg h2, if_neg h2, Fy_tsum_odd hy0 hy1 hpp h2]
      have h3 := Real.add_one_le_exp (y * (1 / (p : ℝ)) + 1 / ((p : ℝ) * (p - 1)))
      have e : y * (1 / (p : ℝ)) = y / p := by ring
      rw [e] at h3 ⊢
      linarith
  have hnn : ∀ p ∈ (Ioc 0 N).filter Nat.Prime, 0 ≤ ∑' ν : ℕ, Fy y (p ^ ν) :=
    fun p _ => tsum_nonneg fun ν => Fy_nonneg hy0 _
  refine (Finset.prod_le_prod hnn hloc).trans ?_
  rw [← Real.exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum, sum_b_eq N hN]
  refine Real.exp_le_exp.2 ?_
  have hc := sum_c_le N hN
  have hN0 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  linarith

theorem T_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (N : ℕ) (hN : 2 ≤ N) :
    ∑ n ∈ Ioc 0 N, Fy y n ≤ Real.exp (y * (Real.log (Real.log N) + 2.87) + 1 / 2) := by
  refine (sum_Fy_le_prod hy0 hy1 N).trans ((prod_local_le hy0 hy1 N hN).trans ?_)
  refine Real.exp_le_exp.2 ?_
  have hm := mertens_upper N hN
  have h1 : y * ((∑ p ∈ Ioc 0 N with p.Prime, (1 : ℝ) / p) - 1 / 2) ≤
      y * (Real.log (Real.log N) + 2.87) := mul_le_mul_of_nonneg_left (by linarith) hy0
  linarith

/- ### The logarithm trick -/

/-- `log p` on primes, zero elsewhere. -/
noncomputable def th1 (d : ℕ) : ℝ := if d.Prime then Real.log d else 0

lemma th1_nonneg (d : ℕ) : 0 ≤ th1 d := by
  unfold th1
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.one_le)
  · exact le_rfl

lemma sum_pairs (F : ℕ → ℕ → ℝ) (N : ℕ) :
    ∑ x ∈ Ioc 0 N ×ˢ Ioc 0 N with x.1 * x.2 ≤ N, F x.1 x.2 =
      ∑ n ∈ Ioc 0 N, ∑ d ∈ Ioc 0 (N / n), F n d := by
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_Ioc] at hn
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext d
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩
    exact ⟨h1, (Nat.le_div_iff_mul_le hn.1).2 (by rw [mul_comm]; exact h3)⟩
  · rintro ⟨h1, h2⟩
    have h3 : d * n ≤ N := (Nat.le_div_iff_mul_le hn.1).1 h2
    refine ⟨⟨h1, ?_⟩, by rw [mul_comm]; exact h3⟩
    calc d ≤ d * n := Nat.le_mul_of_pos_right d hn.1
      _ ≤ N := h3

lemma sum_pairs_swap (F : ℕ → ℕ → ℝ) (N : ℕ) :
    ∑ x ∈ Ioc 0 N ×ˢ Ioc 0 N with x.1 * x.2 ≤ N, F x.1 x.2 =
      ∑ d ∈ Ioc 0 N, ∑ m ∈ Ioc 0 (N / d), F m d := by
  rw [Finset.sum_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mem_Ioc] at hd
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext m
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩
    exact ⟨h1, (Nat.le_div_iff_mul_le hd.1).2 h3⟩
  · rintro ⟨h1, h2⟩
    have h3 : m * d ≤ N := (Nat.le_div_iff_mul_le hd.1).1 h2
    refine ⟨⟨h1, ?_⟩, h3⟩
    calc m ≤ m * d := Nat.le_mul_of_pos_right m hd.1
      _ ≤ N := h3

lemma log_le_mul_exp_neg_one {t : ℝ} (ht : 0 < t) : Real.log t ≤ Real.exp (-1) * t := by
  have h := Real.log_le_sub_one_of_pos (mul_pos ht (Real.exp_pos (-1)))
  rw [Real.log_mul ht.ne.symm (Real.exp_pos _).ne.symm, Real.log_exp] at h
  linarith

lemma sum_fy_log (y : ℝ) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, fy y n * Real.log n =
      ∑ x ∈ Ioc 0 N ×ˢ Ioc 0 N with x.1 * x.2 ≤ N,
        ArithmeticFunction.vonMangoldt x.2 * fy y (x.1 * x.2) := by
  trans ∑ n ∈ Ioc 0 N, ∑ x ∈ Ioc 0 N ×ˢ Ioc 0 N with x.1 * x.2 = n,
      ArithmeticFunction.vonMangoldt x.2 * fy y (x.1 * x.2)
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Ioc] at hn
    rw [← Nat.divisorsAntidiagonal_eq_prod_filter_of_le hn.1.ne.symm hn.2,
      ← ArithmeticFunction.vonMangoldt_sum,
      ← Nat.sum_divisorsAntidiagonal' (fun _ b => ArithmeticFunction.vonMangoldt b),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Nat.mem_divisorsAntidiagonal.1 hx).1, mul_comm]
  · simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_product, Finset.mem_Ioc, Finset.mem_Ioc] at hx
    have hpos : 0 < x.1 * x.2 := Nat.mul_pos hx.1.1 hx.2.1
    by_cases hle : x.1 * x.2 ≤ N
    · rw [if_pos hle, Finset.sum_ite_eq, if_pos (Finset.mem_Ioc.2 ⟨hpos, hle⟩)]
    · rw [if_neg hle]
      refine Finset.sum_eq_zero fun n hn => ?_
      rw [Finset.mem_Ioc] at hn
      rw [if_neg (by omega)]

lemma term_bound {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (m d : ℕ) :
    ArithmeticFunction.vonMangoldt d * fy y (m * d) ≤
      y * (fy y m * th1 d) + (ArithmeticFunction.vonMangoldt d - th1 d) +
        th1 d * (if d ∣ m then 1 else 0) := by
  unfold th1
  by_cases hd : d.Prime
  · rw [if_pos hd, ArithmeticFunction.vonMangoldt_apply_prime hd, sub_self, add_zero]
    have hlog : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd.one_le)
    by_cases hdm : d ∣ m
    · rw [if_pos hdm, mul_one]
      have h1 : Real.log d * fy y (m * d) ≤ Real.log d * 1 :=
        mul_le_mul_of_nonneg_left (fy_le_one hy0 hy1 _) hlog
      have h2 : 0 ≤ y * (fy y m * Real.log d) :=
        mul_nonneg hy0 (mul_nonneg (fy_nonneg hy0 m) hlog)
      linarith
    · rw [if_neg hdm, mul_zero, add_zero]
      have h1 := mul_le_mul_of_nonneg_left (fy_mul_prime_le hy0 hd hdm) hlog
      calc Real.log d * fy y (m * d) ≤ Real.log d * (y * fy y m) := h1
        _ = y * (fy y m * Real.log d) := by ring
  · rw [if_neg hd, mul_zero, mul_zero, sub_zero, zero_mul, add_zero, zero_add]
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (fy_le_one hy0 hy1 _)

lemma sum_th1_le (M : ℕ) : ∑ d ∈ Ioc 0 M, th1 d ≤ Real.log 4 * M := by
  have h := Chebyshev.theta_le_log4_mul_x (x := (M : ℝ)) (Nat.cast_nonneg M)
  unfold Chebyshev.theta at h
  rw [Nat.floor_natCast, Finset.sum_filter] at h
  exact h

lemma sum_npp_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ d ∈ Ioc 0 M, (ArithmeticFunction.vonMangoldt d - th1 d) ≤
      2 * Real.sqrt M * Real.log M := by
  have h := Chebyshev.psi_sub_theta_le (x := (M : ℝ)) (by exact_mod_cast hM)
  unfold Chebyshev.psi Chebyshev.theta at h
  rw [Nat.floor_natCast, Finset.sum_filter, ← Finset.sum_sub_distrib] at h
  exact h

lemma sum_inv_sqrt_le (N : ℕ) : ∑ m ∈ Ioc 0 N, 1 / Real.sqrt m ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le N)]
    have hb2 : Real.sqrt ((N + 1 : ℕ) : ℝ) ^ 2 = (N : ℝ) + 1 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
    have ha2 : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have hb0 : 0 < Real.sqrt ((N + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
    have ha0 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
    have h : 1 / Real.sqrt ((N + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt N) := by
      rw [div_le_iff₀ hb0]
      nlinarith [sq_nonneg (Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt N)]
    linarith

lemma sum_inv_sqrt_log_le (N : ℕ) :
    ∑ m ∈ Ioc 0 (N + 1), 1 / Real.sqrt m * Real.log (((N + 1 : ℕ) : ℝ) / m) ≤
      2 * ∑ m ∈ Ioc 0 N, 1 / Real.sqrt m := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le (N + 1))]
    have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hN2 : (0 : ℝ) < ((N + 1 + 1 : ℕ) : ℝ) := by positivity
    have hlast : 1 / Real.sqrt ((N + 1 + 1 : ℕ) : ℝ) *
        Real.log (((N + 1 + 1 : ℕ) : ℝ) / ((N + 1 + 1 : ℕ) : ℝ)) = 0 := by
      rw [div_self hN2.ne.symm, Real.log_one, mul_zero]
    have hstep : Real.log (((N + 1 + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hN2 hN1)
      have h2 : ((N + 1 + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) - 1 = 1 / ((N + 1 : ℕ) : ℝ) := by
        rw [div_sub_one hN1.ne.symm]
        push_cast
        ring_nf
      linarith
    have hterm : ∀ m ∈ Ioc 0 (N + 1), 1 / Real.sqrt m * Real.log (((N + 1 + 1 : ℕ) : ℝ) / m) ≤
        1 / Real.sqrt m * Real.log (((N + 1 : ℕ) : ℝ) / m) +
          1 / ((N + 1 : ℕ) : ℝ) * (1 / Real.sqrt m) := by
      intro m hm
      rw [Finset.mem_Ioc] at hm
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm.1
      have hs : 0 ≤ 1 / Real.sqrt m := by positivity
      have e : Real.log (((N + 1 + 1 : ℕ) : ℝ) / m) =
          Real.log (((N + 1 : ℕ) : ℝ) / m) +
            Real.log (((N + 1 + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) := by
        rw [Real.log_div hN2.ne.symm hm0.ne.symm, Real.log_div hN1.ne.symm hm0.ne.symm,
          Real.log_div hN2.ne.symm hN1.ne.symm]
        ring
      rw [e, mul_add]
      have h3 := mul_le_mul_of_nonneg_left hstep hs
      linarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hH := sum_inv_sqrt_le (N + 1)
    have hsq : Real.sqrt ((N + 1 : ℕ) : ℝ) ^ 2 = ((N + 1 : ℕ) : ℝ) := Real.sq_sqrt hN1.le
    have hs0 : 0 < Real.sqrt ((N + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 hN1
    have hfin : 1 / ((N + 1 : ℕ) : ℝ) * (2 * Real.sqrt ((N + 1 : ℕ) : ℝ)) =
        2 * (1 / Real.sqrt ((N + 1 : ℕ) : ℝ)) := by
      field_simp
      nlinarith
    have hmul : 1 / ((N + 1 : ℕ) : ℝ) * ∑ m ∈ Ioc 0 (N + 1), 1 / Real.sqrt m ≤
        1 / ((N + 1 : ℕ) : ℝ) * (2 * Real.sqrt ((N + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hH (by positivity)
    have hR : ∑ m ∈ Ioc 0 (N + 1), 1 / Real.sqrt m =
        ∑ m ∈ Ioc 0 N, 1 / Real.sqrt m + 1 / Real.sqrt ((N + 1 : ℕ) : ℝ) :=
      Finset.sum_Ioc_succ_top (Nat.zero_le N) _
    rw [hlast]
    linarith

lemma sum_sqrt_log_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Ioc 0 N, 2 * Real.sqrt ((N : ℝ) / n) * Real.log ((N : ℝ) / n) ≤ 8 * N := by
  obtain ⟨K, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
  have hN0 : (0 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 := sum_inv_sqrt_log_le K
  have h2 := sum_inv_sqrt_le K
  have hK : Real.sqrt (K : ℝ) ≤ Real.sqrt ((K + 1 : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by push_cast; linarith)
  have hs0 : 0 ≤ Real.sqrt ((K + 1 : ℕ) : ℝ) := Real.sqrt_nonneg _
  have hsq : Real.sqrt ((K + 1 : ℕ) : ℝ) * Real.sqrt ((K + 1 : ℕ) : ℝ) = ((K + 1 : ℕ) : ℝ) :=
    Real.mul_self_sqrt hN0
  have e : ∀ n ∈ Ioc 0 (K + 1),
      2 * Real.sqrt (((K + 1 : ℕ) : ℝ) / n) * Real.log (((K + 1 : ℕ) : ℝ) / n) =
      2 * Real.sqrt ((K + 1 : ℕ) : ℝ) *
        (1 / Real.sqrt n * Real.log (((K + 1 : ℕ) : ℝ) / n)) := by
    intro n _
    rw [Real.sqrt_div hN0]
    ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
  have h3 : 2 * Real.sqrt ((K + 1 : ℕ) : ℝ) *
      ∑ m ∈ Ioc 0 (K + 1), 1 / Real.sqrt m * Real.log (((K + 1 : ℕ) : ℝ) / m) ≤
      2 * Real.sqrt ((K + 1 : ℕ) : ℝ) * (2 * (2 * Real.sqrt ((K + 1 : ℕ) : ℝ))) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith

lemma log_le_two_sqrt {t : ℝ} (ht : 0 < t) : Real.log t ≤ 2 * Real.sqrt t := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 ht)
  rw [Real.log_sqrt ht.le] at h
  linarith

lemma sum_th1_sq_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ d ∈ Ioc 0 N, th1 d / ((d : ℝ) * d) ≤ 4 - 4 / Real.sqrt N := by
  induction N, hN using Nat.le_induction with
  | base =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le 0)]
    simp [th1, Nat.not_prime_one]
  | succ N hN ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le N)]
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hb2 : Real.sqrt ((N + 1 : ℕ) : ℝ) ^ 2 = (N : ℝ) + 1 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
    have ha2 : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have hb0 : 0 < Real.sqrt ((N + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
    have ha0 : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by linarith)
    have hc : ((N + 1 : ℕ) : ℝ) = Real.sqrt ((N + 1 : ℕ) : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have h1 : th1 (N + 1) ≤ 2 * Real.sqrt ((N + 1 : ℕ) : ℝ) := by
      unfold th1
      split_ifs
      · exact log_le_two_sqrt hN1
      · positivity
    have h2 : th1 (N + 1) / (((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ)) ≤
        2 * Real.sqrt ((N + 1 : ℕ) : ℝ) / (((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    have h3 : 2 * Real.sqrt ((N + 1 : ℕ) : ℝ) / (((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ)) ≤
        4 / Real.sqrt N - 4 / Real.sqrt ((N + 1 : ℕ) : ℝ) := by
      set a := Real.sqrt (N : ℝ) with ha
      set b := Real.sqrt ((N + 1 : ℕ) : ℝ) with hb
      rw [hc, div_sub_div _ _ ha0.ne.symm hb0.ne.symm, div_le_div_iff₀ (by positivity)
        (by positivity)]
      have hab : (b - a) * (b + a) = 1 := by nlinarith
      have hba : 0 < b - a := by
        by_contra hneg
        push Not at hneg
        nlinarith
      have h5 : 1 ≤ (b - a) * (2 * b) := by nlinarith
      have h6 : a ≤ b := by linarith
      nlinarith [mul_pos ha0 hb0, mul_pos hb0 hb0]
    linarith

lemma S1_le {y : ℝ} (hy0 : 0 ≤ y) (N : ℕ) :
    ∑ x ∈ Ioc 0 N ×ˢ Ioc 0 N with x.1 * x.2 ≤ N, y * (fy y x.1 * th1 x.2) ≤
      y * Real.log 4 * N * ∑ n ∈ Ioc 0 N, Fy y n := by
  rw [← Finset.mul_sum, sum_pairs (fun n d => fy y n * th1 d) N]
  have h : ∑ n ∈ Ioc 0 N, ∑ d ∈ Ioc 0 (N / n), fy y n * th1 d ≤
      ∑ n ∈ Ioc 0 N, Real.log 4 * N * Fy y n := by
    refine Finset.sum_le_sum fun n hn => ?_
    rw [Finset.mem_Ioc] at hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
    rw [← Finset.mul_sum]
    have h1 := sum_th1_le (N / n)
    have h2 : ((N / n : ℕ) : ℝ) ≤ (N : ℝ) / n := Nat.cast_div_le
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have h3 : ∑ d ∈ Ioc 0 (N / n), th1 d ≤ Real.log 4 * ((N : ℝ) / n) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 hlog4)
    calc fy y n * ∑ d ∈ Ioc 0 (N / n), th1 d ≤ fy y n * (Real.log 4 * ((N : ℝ) / n)) :=
          mul_le_mul_of_nonneg_left h3 (fy_nonneg hy0 n)
      _ = Real.log 4 * N * Fy y n := by unfold Fy; ring
  calc y * ∑ n ∈ Ioc 0 N, ∑ d ∈ Ioc 0 (N / n), fy y n * th1 d
      ≤ y * ∑ n ∈ Ioc 0 N, Real.log 4 * N * Fy y n := mul_le_mul_of_nonneg_left h hy0
    _ = y * Real.log 4 * N * ∑ n ∈ Ioc 0 N, Fy y n := by rw [← Finset.mul_sum]; ring

lemma S2_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ x ∈ Ioc 0 N ×ˢ Ioc 0 N with x.1 * x.2 ≤ N,
      (ArithmeticFunction.vonMangoldt x.2 - th1 x.2) ≤ 8 * N := by
  rw [sum_pairs (fun _ d => ArithmeticFunction.vonMangoldt d - th1 d) N]
  refine le_trans (Finset.sum_le_sum fun n hn => ?_) (sum_sqrt_log_le N hN)
  rw [Finset.mem_Ioc] at hn
  have hM : 1 ≤ N / n := Nat.div_pos hn.2 hn.1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
  have h1 := sum_npp_le (N / n) hM
  have h2 : ((N / n : ℕ) : ℝ) ≤ (N : ℝ) / n := Nat.cast_div_le
  have hM1 : (1 : ℝ) ≤ ((N / n : ℕ) : ℝ) := by exact_mod_cast hM
  have h3 : Real.sqrt ((N / n : ℕ) : ℝ) ≤ Real.sqrt ((N : ℝ) / n) := Real.sqrt_le_sqrt h2
  have h4 : Real.log ((N / n : ℕ) : ℝ) ≤ Real.log ((N : ℝ) / n) :=
    Real.log_le_log (by linarith) h2
  have h5 : 0 ≤ Real.log ((N / n : ℕ) : ℝ) := Real.log_nonneg hM1
  refine h1.trans ?_
  have h6 : 2 * Real.sqrt ((N / n : ℕ) : ℝ) * Real.log ((N / n : ℕ) : ℝ) ≤
      2 * Real.sqrt ((N : ℝ) / n) * Real.log ((N / n : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) h5
  have h7 : 2 * Real.sqrt ((N : ℝ) / n) * Real.log ((N / n : ℕ) : ℝ) ≤
      2 * Real.sqrt ((N : ℝ) / n) * Real.log ((N : ℝ) / n) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  linarith

lemma S3_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ x ∈ Ioc 0 N ×ˢ Ioc 0 N with x.1 * x.2 ≤ N,
      th1 x.2 * (if x.2 ∣ x.1 then (1 : ℝ) else 0) ≤ 4 * N := by
  rw [sum_pairs_swap (fun m d => th1 d * (if d ∣ m then (1 : ℝ) else 0)) N]
  have h : ∑ d ∈ Ioc 0 N, ∑ m ∈ Ioc 0 (N / d), th1 d * (if d ∣ m then (1 : ℝ) else 0) ≤
      ∑ d ∈ Ioc 0 N, (N : ℝ) * (th1 d / ((d : ℝ) * d)) := by
    refine Finset.sum_le_sum fun d hd => ?_
    rw [Finset.mem_Ioc] at hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.1
    rw [← Finset.mul_sum, Finset.sum_boole, Nat.Ioc_filter_dvd_card_eq_div]
    have h1 : (((N / d) / d : ℕ) : ℝ) ≤ ((N / d : ℕ) : ℝ) / d := Nat.cast_div_le
    have h2 : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le
    have h3 : (((N / d) / d : ℕ) : ℝ) ≤ (N : ℝ) / ((d : ℝ) * d) := by
      calc (((N / d) / d : ℕ) : ℝ) ≤ ((N / d : ℕ) : ℝ) / d := h1
        _ ≤ ((N : ℝ) / d) / d := div_le_div_of_nonneg_right h2 hd0.le
        _ = (N : ℝ) / ((d : ℝ) * d) := by rw [div_div]
    calc th1 d * (((N / d) / d : ℕ) : ℝ) ≤ th1 d * ((N : ℝ) / ((d : ℝ) * d)) :=
          mul_le_mul_of_nonneg_left h3 (th1_nonneg d)
      _ = (N : ℝ) * (th1 d / ((d : ℝ) * d)) := by ring
  rw [← Finset.mul_sum] at h
  have h4 := sum_th1_sq_le N hN
  have h5 : (0 : ℝ) ≤ 4 / Real.sqrt N := by positivity
  have h6 : (N : ℝ) * ∑ d ∈ Ioc 0 N, th1 d / ((d : ℝ) * d) ≤ N * 4 :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg N)
  linarith

theorem log_trick {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Ioc 0 N, fy y n) * Real.log N ≤
      N * ((y * Real.log 4 + Real.exp (-1)) * ∑ n ∈ Ioc 0 N, Fy y n + 12) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hsplit : (∑ n ∈ Ioc 0 N, fy y n) * Real.log N =
      ∑ n ∈ Ioc 0 N, fy y n * (Real.log N - Real.log n) +
        ∑ n ∈ Ioc 0 N, fy y n * Real.log n := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  have hA : ∑ n ∈ Ioc 0 N, fy y n * (Real.log N - Real.log n) ≤
      Real.exp (-1) * N * ∑ n ∈ Ioc 0 N, Fy y n := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [Finset.mem_Ioc] at hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
    have h1 := log_le_mul_exp_neg_one (div_pos hN0 hn0)
    rw [Real.log_div hN0.ne.symm hn0.ne.symm] at h1
    calc fy y n * (Real.log N - Real.log n) ≤ fy y n * (Real.exp (-1) * ((N : ℝ) / n)) :=
          mul_le_mul_of_nonneg_left h1 (fy_nonneg hy0 n)
      _ = Real.exp (-1) * N * Fy y n := by unfold Fy; ring
  have hB : ∑ n ∈ Ioc 0 N, fy y n * Real.log n ≤
      y * Real.log 4 * N * ∑ n ∈ Ioc 0 N, Fy y n + 8 * N + 4 * N := by
    rw [sum_fy_log]
    refine le_trans (Finset.sum_le_sum fun x _ => term_bound hy0 hy1 x.1 x.2) ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    exact add_le_add (add_le_add (S1_le hy0 N) (S2_le N hN)) (S3_le N hN)
  have hfin : (N : ℝ) * ((y * Real.log 4 + Real.exp (-1)) * ∑ n ∈ Ioc 0 N, Fy y n + 12) =
      Real.exp (-1) * N * ∑ n ∈ Ioc 0 N, Fy y n +
        (y * Real.log 4 * N * ∑ n ∈ Ioc 0 N, Fy y n + 8 * N + 4 * N) := by
    ring
  rw [hsplit, hfin]
  exact add_le_add hA hB

/-- Explicit Rankin bound: odd `n ≤ N` with at most `h` primes dividing them exactly once. -/
theorem few_primes_count {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) (N h : ℕ) (hN : 2 ≤ N) :
    (((Ioc 0 N).filter fun n => n % 2 = 1 ∧
        (n.primeFactors.filter fun p => n.factorization p = 1).card ≤ h).card : ℝ) * y ^ h *
        Real.log N ≤
      N * ((y * Real.log 4 + Real.exp (-1)) *
        Real.exp (y * (Real.log (Real.log N) + 2.87) + 1 / 2) + 12) := by
  have hS : (((Ioc 0 N).filter fun n => n % 2 = 1 ∧
      (n.primeFactors.filter fun p => n.factorization p = 1).card ≤ h).card : ℝ) * y ^ h ≤
      ∑ n ∈ Ioc 0 N, fy y n := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine le_trans (Finset.sum_le_sum fun n hn => fy_ge_pow hy0.le hy1
      (Finset.mem_filter.1 hn).2.1 (Finset.mem_filter.1 hn).2.2) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun n _ _ => fy_nonneg hy0.le n
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have h1 := log_trick hy0.le hy1 N (by omega)
  have h2 := T_le hy0.le hy1 N hN
  have hc : 0 ≤ y * Real.log 4 + Real.exp (-1) :=
    add_nonneg (mul_nonneg hy0.le (Real.log_nonneg (by norm_num))) (Real.exp_pos _).le
  have h3 := mul_le_mul_of_nonneg_left h2 hc
  have h4 : (N : ℝ) * ((y * Real.log 4 + Real.exp (-1)) * ∑ n ∈ Ioc 0 N, Fy y n + 12) ≤
      N * ((y * Real.log 4 + Real.exp (-1)) *
        Real.exp (y * (Real.log (Real.log N) + 2.87) + 1 / 2) + 12) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg N)
  exact (mul_le_mul_of_nonneg_right hS hlog).trans (h1.trans h4)

/- ### Generalized pentagonal numbers in increasing order -/

/-- Generalized pentagonal numbers `0, 1, 2, 5, 7, 12, ...` in increasing order. -/
def pentNat (i : ℕ) : ℕ :=
  if i % 2 = 0 then (i / 2) * (3 * (i / 2) + 1) / 2
  else ((i + 1) / 2) * (3 * ((i + 1) / 2) - 1) / 2

lemma two_mul_pentNat_even (j : ℕ) : 2 * pentNat (2 * j) = j * (3 * j + 1) := by
  have hev : 2 ∣ j * (3 * j + 1) := by
    rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (3 * (m + m) + 1), by ring⟩
    · exact ⟨(2 * m + 1) * (3 * m + 2), by ring⟩
  unfold pentNat
  rw [if_pos (by omega), show 2 * j / 2 = j by omega]
  exact Nat.mul_div_cancel' hev

lemma two_mul_pentNat_odd (j : ℕ) : 2 * pentNat (2 * j + 1) = (j + 1) * (3 * j + 2) := by
  have hev : 2 ∣ (j + 1) * (3 * j + 2) := by
    rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨(m + m + 1) * (3 * m + 1), by ring⟩
    · exact ⟨(m + 1) * (3 * (2 * m + 1) + 2), by ring⟩
  unfold pentNat
  rw [if_neg (by omega), show (2 * j + 1 + 1) / 2 = j + 1 by omega,
    show 3 * (j + 1) - 1 = 3 * j + 2 by omega]
  exact Nat.mul_div_cancel' hev

lemma pentNat_step_even (j : ℕ) : pentNat (2 * j + 1) = pentNat (2 * j) + (2 * j + 1) := by
  have h1 := two_mul_pentNat_even j
  have h2 := two_mul_pentNat_odd j
  nlinarith

lemma pentNat_step_odd (j : ℕ) : pentNat (2 * j + 2) = pentNat (2 * j + 1) + (j + 1) := by
  have h1 := two_mul_pentNat_odd j
  have h2 := two_mul_pentNat_even (j + 1)
  rw [show 2 * (j + 1) = 2 * j + 2 by omega] at h2
  nlinarith

lemma pentNat_strictMono : StrictMono pentNat := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [show j + j = 2 * j by omega, pentNat_step_even]; omega
  · rw [show 2 * j + 1 + 1 = 2 * j + 2 by omega, pentNat_step_odd]; omega

lemma le_pentNat (i : ℕ) : i ≤ pentNat i :=
  pentNat_strictMono.id_le i

lemma pentNat_zero : pentNat 0 = 0 := by
  have h := two_mul_pentNat_even 0
  simpa using h

lemma pentNat_iff_int (d : ℕ) :
    (∃ i : ℕ, pentNat i = d) ↔ ∃ k : ℤ, k * (3 * k + 1) = 2 * (d : ℤ) := by
  constructor
  · rintro ⟨i, rfl⟩
    rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · refine ⟨(j : ℤ), ?_⟩
      have h := two_mul_pentNat_even j
      rw [show j + j = 2 * j by omega]
      exact_mod_cast h.symm
    · refine ⟨-((j + 1 : ℕ) : ℤ), ?_⟩
      have h := two_mul_pentNat_odd j
      have hz : ((j + 1) * (3 * j + 2) : ℤ) = 2 * (pentNat (2 * j + 1) : ℤ) := by
        exact_mod_cast h.symm
      push_cast at hz ⊢
      linarith
  · rintro ⟨k, hk⟩
    by_cases h0 : 0 ≤ k
    · lift k to ℕ using h0
      refine ⟨2 * k, ?_⟩
      have h := two_mul_pentNat_even k
      have hk2 : k * (3 * k + 1) = 2 * d := by exact_mod_cast hk
      omega
    · set j : ℕ := (-k).toNat - 1
      have hkj : k = -((j + 1 : ℕ) : ℤ) := by omega
      rw [hkj] at hk
      refine ⟨2 * j + 1, ?_⟩
      have h := two_mul_pentNat_odd j
      have hz : (2 * pentNat (2 * j + 1) : ℤ) = ((j + 1) * (3 * j + 2) : ℤ) := by
        exact_mod_cast h
      push_cast at hk hz
      have h3 : (2 * pentNat (2 * j + 1) : ℤ) = 2 * (d : ℤ) := by linarith
      omega

lemma range_pentagonal_iff (d : ℕ) : d ∈ Set.range pentagonal ↔ ∃ i : ℕ, pentNat i = d := by
  rw [pentNat_iff_int]
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨-k, ?_⟩
    have h := two_mul_natCast_pentagonal k
    rw [h]
    ring
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    have h := two_mul_natCast_pentagonal_neg k
    have h2 : ((pentagonal (-k) : ℕ) : ℤ) = (d : ℤ) := by linarith
    exact_mod_cast h2

/- ### The convolution identity modulo 2 -/

/-- Partition numbers modulo 2. -/
noncomputable def PS : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => (Nat.partitionNumber n : ZMod 2)

section pe
open PowerSeries.WithPiTopology

theorem PS_mul_E1 : PS * BN.E1 = 1 := by
  unfold PS BN.E1
  let _ : TopologicalSpace (ZMod 2) := ⊥
  have _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have h1 : (PowerSeries.mk fun n => (Nat.partitionNumber n : ZMod 2)) =
      ∏' i, ∑' j : ℕ, (X ^ ((i + 1) * j) : (ZMod 2)⟦X⟧) := by
    simpa [Nat.Partition.restricted, Nat.partitionNumber] using
      Nat.Partition.powerSeriesMk_card_restricted_eq_tprod (ZMod 2) (fun _ => True)
  have hm : Multipliable (fun i : ℕ => ∑' j : ℕ, (X ^ ((i + 1) * j) : (ZMod 2)⟦X⟧)) := by
    simpa using Nat.Partition.multipliable_powerSeriesMk_card_restricted (ZMod 2) (fun _ => True)
  rw [← tprod_one_sub_X_pow, h1, ← hm.tprod_mul (multipliable_one_sub_X_pow _)]
  have h2 : ∀ i : ℕ, (∑' j : ℕ, (X ^ ((i + 1) * j) : (ZMod 2)⟦X⟧)) * (1 - X ^ (i + 1)) = 1 :=
    fun i => by
      simpa [pow_mul] using tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (R := ZMod 2)
        (f := (X ^ (i + 1) : (ZMod 2)⟦X⟧)) (by simp)
  simp_rw [h2]
  exact tprod_one

end pe

lemma frob_pow (f : PowerSeries (ZMod 2)) (r : ℕ) : f ^ (2 ^ r) = BN.ex (2 ^ r) f := by
  induction r with
  | zero =>
    ext n
    rw [pow_zero, pow_one, BN.ex_coeff one_pos, if_pos (one_dvd n), Nat.div_one]
  | succ r ih =>
    rw [pow_succ, pow_mul, ih, BN.frob, BN.ex_ex two_pos (by positivity), mul_comm]

lemma three_mul_k (t : ℕ) : 3 * ((4 ^ t - 1) / 3) + 1 = 4 ^ t := by
  have h3dvd : 3 ∣ 4 ^ t - 1 := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hpos : 1 ≤ 4 ^ t := Nat.one_le_pow t 4 (by omega)
      have heq : 4 ^ (t + 1) - 1 = 4 * (4 ^ t - 1) + 3 := by
        rw [pow_succ]; omega
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_right ih 4) (dvd_refl 3)
  have hpos : 1 ≤ 4 ^ t := Nat.one_le_pow t 4 (by omega)
  have h := Nat.mul_div_cancel' h3dvd
  omega

lemma dl_pow_eq (t : ℕ) :
    BN.dl ^ ((4 ^ t - 1) / 3) =
      X ^ ((4 ^ t - 1) / 3) * BN.ex 8 (PS * BN.ex (4 ^ t) BN.E1) := by
  have h3k := three_mul_k t
  have hpow4 : (4 : ℕ) ^ t = 2 ^ (2 * t) := by
    rw [pow_mul]; norm_num
  have hE : BN.E1 ^ (3 * ((4 ^ t - 1) / 3)) = PS * BN.ex (4 ^ t) BN.E1 := by
    calc BN.E1 ^ (3 * ((4 ^ t - 1) / 3))
        = (PS * BN.E1) * BN.E1 ^ (3 * ((4 ^ t - 1) / 3)) := by rw [PS_mul_E1, one_mul]
      _ = PS * BN.E1 ^ (3 * ((4 ^ t - 1) / 3) + 1) := by ring
      _ = PS * BN.ex (4 ^ t) BN.E1 := by rw [h3k, hpow4, frob_pow]
  rw [BN.dl_E1, mul_pow, ← map_pow, ← pow_mul, hE]

lemma E1_coeff_one {m : ℕ} (h : ∃ i : ℕ, pentNat i = m) : coeff m BN.E1 = 1 := by
  rw [BN.E1_coeff, if_pos ((range_pentagonal_iff m).2 h)]

lemma E1_coeff_zero {m : ℕ} (h : ¬ ∃ i : ℕ, pentNat i = m) : coeff m BN.E1 = 0 := by
  rw [BN.E1_coeff, if_neg fun h2 => h ((range_pentagonal_iff m).1 h2)]

/-- Indices `i` with `M * pentNat i ≤ n`. -/
def pentIdx (M n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun i => M * pentNat i ≤ n)

lemma mem_pentIdx {M n i : ℕ} (hM : 1 ≤ M) : i ∈ pentIdx M n ↔ M * pentNat i ≤ n := by
  simp only [pentIdx, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro hle
  have hi : i ≤ pentNat i := le_pentNat i
  have h1 : pentNat i ≤ M * pentNat i := Nat.le_mul_of_pos_left _ hM
  omega

lemma coeff_conv (t n : ℕ) :
    coeff (8 * n + (4 ^ t - 1) / 3) (BN.dl ^ ((4 ^ t - 1) / 3)) =
      ∑ i ∈ pentIdx (4 ^ t) n, (Nat.partitionNumber (n - 4 ^ t * pentNat i) : ZMod 2) := by
  have hM : 0 < 4 ^ t := by positivity
  rw [dl_pow_eq t, show 8 * n + (4 ^ t - 1) / 3 = (4 ^ t - 1) / 3 + 8 * n by omega,
    PowerSeries.coeff_X_pow_mul', if_pos (by omega),
    show (4 ^ t - 1) / 3 + 8 * n - (4 ^ t - 1) / 3 = 8 * n by omega,
    BN.ex_coeff (by norm_num), if_pos (dvd_mul_right 8 n), Nat.mul_div_cancel_left n (by norm_num),
    PowerSeries.coeff_mul]
  let emb : ℕ → ℕ × ℕ := fun i => (n - 4 ^ t * pentNat i, 4 ^ t * pentNat i)
  have hemb_inj : Set.InjOn emb (pentIdx (4 ^ t) n : Set ℕ) := by
    intro i₁ _ i₂ _ h
    have h2 : 4 ^ t * pentNat i₁ = 4 ^ t * pentNat i₂ := congrArg Prod.snd h
    exact pentNat_strictMono.injective (Nat.eq_of_mul_eq_mul_left hM h2)
  have hsub : (pentIdx (4 ^ t) n).image emb ⊆ Finset.HasAntidiagonal.antidiagonal n := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    have hle : 4 ^ t * pentNat i ≤ n := (mem_pentIdx hM).mp hi
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    dsimp only [emb]
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image hemb_inj]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [emb]
    rw [BN.ex_coeff hM, if_pos (dvd_mul_right (4 ^ t) (pentNat i)),
      Nat.mul_div_cancel_left _ hM, E1_coeff_one ⟨i, rfl⟩, mul_one]
    simp only [PS, PowerSeries.coeff_mk]
  · intro p hp hnot
    rw [BN.ex_coeff hM]
    by_cases hd : 4 ^ t ∣ p.2
    · rw [if_pos hd]
      by_cases hex : ∃ i : ℕ, pentNat i = p.2 / 4 ^ t
      · exfalso
        obtain ⟨i, hi⟩ := hex
        have hp2 : 4 ^ t * pentNat i = p.2 := by
          rw [hi]; exact Nat.mul_div_cancel' hd
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        have hle : 4 ^ t * pentNat i ≤ n := by omega
        apply hnot
        refine Finset.mem_image.mpr ⟨i, (mem_pentIdx hM).mpr hle, ?_⟩
        exact Prod.ext (by dsimp only [emb]; omega) hp2
      · rw [E1_coeff_zero hex, mul_zero]
    · rw [if_neg hd, mul_zero]

lemma exists_even_of_coeff_zero {t n : ℕ}
    (hzero : coeff (8 * n + (4 ^ t - 1) / 3) (BN.dl ^ ((4 ^ t - 1) / 3)) = 0)
    (hodd : Odd (pentIdx (4 ^ t) n).card) :
    ∃ i ∈ pentIdx (4 ^ t) n, Even (Nat.partitionNumber (n - 4 ^ t * pentNat i)) := by
  by_contra hno
  push Not at hno
  have hconv := coeff_conv t n
  rw [hzero] at hconv
  have hall1 : ∀ i ∈ pentIdx (4 ^ t) n,
      (Nat.partitionNumber (n - 4 ^ t * pentNat i) : ZMod 2) = 1 := by
    intro i hi
    have hodd_p : Odd (Nat.partitionNumber (n - 4 ^ t * pentNat i)) :=
      Nat.not_even_iff_odd.mp (hno i hi)
    obtain ⟨m, hm⟩ := hodd_p
    rw [hm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  rw [Finset.sum_congr rfl hall1, Finset.sum_const, nsmul_eq_mul, mul_one] at hconv
  obtain ⟨m, hm⟩ := hodd
  rw [hm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hconv
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul, zero_add] at hconv
  exact zero_ne_one hconv

/- ### Double counting over the blocks with an odd number of pentagonal shifts -/

/-- The blocks where the number of pentagonal shifts is odd. -/
def oddBlocks (M J : ℕ) : Finset ℕ :=
  (Finset.range J).biUnion fun j => Finset.Ico (M * pentNat (2 * j)) (M * pentNat (2 * j + 1))

lemma sum_odd_range (J : ℕ) : (∑ j ∈ Finset.range J, (2 * j + 1)) = J ^ 2 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ih]
    ring

lemma oddBlocks_card (M J : ℕ) (hM : 0 < M) : (oddBlocks M J).card = M * J ^ 2 := by
  unfold oddBlocks
  have hdisj : Set.PairwiseDisjoint (Finset.range J : Set ℕ)
      (fun j => Finset.Ico (M * pentNat (2 * j)) (M * pentNat (2 * j + 1))) := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_Ico] at hn1 hn2
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hmono : pentNat (2 * j₁ + 1) < pentNat (2 * j₂) := pentNat_strictMono (by omega)
      have h3 : M * pentNat (2 * j₁ + 1) < M * pentNat (2 * j₂) :=
        Nat.mul_lt_mul_of_pos_left hmono hM
      omega
    · have hmono : pentNat (2 * j₂ + 1) < pentNat (2 * j₁) := pentNat_strictMono (by omega)
      have h3 : M * pentNat (2 * j₂ + 1) < M * pentNat (2 * j₁) :=
        Nat.mul_lt_mul_of_pos_left hmono hM
      omega
  rw [Finset.card_biUnion hdisj]
  have hcard : ∀ j ∈ Finset.range J,
      (Finset.Ico (M * pentNat (2 * j)) (M * pentNat (2 * j + 1))).card = M * (2 * j + 1) := by
    intro j _
    rw [Nat.card_Ico, pentNat_step_even, mul_add]
    omega
  rw [Finset.sum_congr rfl hcard, ← Finset.mul_sum, sum_odd_range]

lemma oddBlocks_prop {M J n : ℕ} (hM : 0 < M) (hn : n ∈ oddBlocks M J) :
    n < M * pentNat (2 * J) ∧ Odd (pentIdx M n).card := by
  unfold oddBlocks at hn
  obtain ⟨j, hj, hnB⟩ := Finset.mem_biUnion.mp hn
  have hjJ : j < J := Finset.mem_range.mp hj
  rw [Finset.mem_Ico] at hnB
  have hpent_le : pentNat (2 * j + 1) ≤ pentNat (2 * J) :=
    pentNat_strictMono.monotone (by omega)
  have h1 : M * pentNat (2 * j + 1) ≤ M * pentNat (2 * J) := Nat.mul_le_mul_left M hpent_le
  have hidx_eq : pentIdx M n = Finset.range (2 * j + 1) := by
    ext i
    rw [mem_pentIdx hM, Finset.mem_range]
    constructor
    · intro hle
      by_contra hge
      push Not at hge
      have hmono : pentNat (2 * j + 1) ≤ pentNat i := pentNat_strictMono.monotone hge
      have h2 : M * pentNat (2 * j + 1) ≤ M * pentNat i := Nat.mul_le_mul_left M hmono
      omega
    · intro hlt
      have hmono : pentNat i ≤ pentNat (2 * j) := pentNat_strictMono.monotone (by omega)
      have h2 : M * pentNat i ≤ M * pentNat (2 * j) := Nat.mul_le_mul_left M hmono
      omega
  exact ⟨by omega, by rw [hidx_eq, Finset.card_range]; exact ⟨j, rfl⟩⟩

lemma pentIdx_card_le {M Nx J : ℕ} (hM : 0 < M) (hJ : Nx < M * pentNat (2 * (J + 1))) :
    (pentIdx M Nx).card ≤ 2 * J + 2 := by
  have hsub : pentIdx M Nx ⊆ Finset.range (2 * J + 2) := by
    intro i hi
    rw [Finset.mem_range]
    have hile : M * pentNat i ≤ Nx := (mem_pentIdx hM).mp hi
    have hlt : M * pentNat i < M * pentNat (2 * (J + 1)) := lt_of_le_of_lt hile hJ
    have hlt2 : pentNat i < pentNat (2 * (J + 1)) := Nat.lt_of_mul_lt_mul_left hlt
    have hlt3 : i < 2 * (J + 1) := pentNat_strictMono.lt_iff_lt.mp hlt2
    omega
  exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])

lemma exists_J (M Nx : ℕ) (hM : 0 < M) :
    ∃ J, M * pentNat (2 * J) ≤ Nx ∧ Nx < M * pentNat (2 * (J + 1)) := by
  refine ⟨Nat.findGreatest (fun j => M * pentNat (2 * j) ≤ Nx) Nx, ?_, ?_⟩
  · exact Nat.findGreatest_spec (P := fun j => M * pentNat (2 * j) ≤ Nx) (Nat.zero_le Nx)
      (by simp [pentNat_zero])
  · by_cases hle : Nat.findGreatest (fun j => M * pentNat (2 * j) ≤ Nx) Nx + 1 ≤ Nx
    · have h := Nat.findGreatest_is_greatest (P := fun j => M * pentNat (2 * j) ≤ Nx)
        (Nat.lt_succ_self _) hle
      exact not_le.mp h
    · push Not at hle
      have h1 := le_pentNat (2 * (Nat.findGreatest (fun j => M * pentNat (2 * j) ≤ Nx) Nx + 1))
      have h2 : pentNat (2 * (Nat.findGreatest (fun j => M * pentNat (2 * j) ≤ Nx) Nx + 1)) ≤
          M * pentNat (2 * (Nat.findGreatest (fun j => M * pentNat (2 * j) ≤ Nx) Nx + 1)) :=
        Nat.le_mul_of_pos_left _ hM
      omega

lemma good_le (t Nx : ℕ) (S : Finset ℕ)
    (hS : ∀ n ∈ S, n ≤ Nx ∧ Odd (pentIdx (4 ^ t) n).card ∧
      coeff (8 * n + (4 ^ t - 1) / 3) (BN.dl ^ ((4 ^ t - 1) / 3)) = 0) :
    S.card ≤ ((Finset.range (Nx + 1)).filter fun r => Even (Nat.partitionNumber r)).card *
      (pentIdx (4 ^ t) Nx).card := by
  have hM : 0 < 4 ^ t := by positivity
  have hsub : S ⊆ (((Finset.range (Nx + 1)).filter fun r => Even (Nat.partitionNumber r)) ×ˢ
      pentIdx (4 ^ t) Nx).image (fun p => p.1 + 4 ^ t * pentNat p.2) := by
    intro n hn
    obtain ⟨hnNx, hodd, hzero⟩ := hS n hn
    obtain ⟨i, hi, hev⟩ := exists_even_of_coeff_zero hzero hodd
    have hile : 4 ^ t * pentNat i ≤ n := (mem_pentIdx hM).mp hi
    have hiNx : i ∈ pentIdx (4 ^ t) Nx := (mem_pentIdx hM).mpr (le_trans hile hnNx)
    have hrEv : n - 4 ^ t * pentNat i ∈
        (Finset.range (Nx + 1)).filter fun r => Even (Nat.partitionNumber r) := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hev⟩
    exact Finset.mem_image.mpr ⟨(n - 4 ^ t * pentNat i, i),
      Finset.mem_product.mpr ⟨hrEv, hiNx⟩, by dsimp only; omega⟩
  calc S.card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ = _ := Finset.card_product _ _

lemma bad_le (t Nx : ℕ) (ht : 1 ≤ t) (S : Finset ℕ)
    (hS : ∀ n ∈ S, n ≤ Nx ∧
      coeff (8 * n + (4 ^ t - 1) / 3) (BN.dl ^ ((4 ^ t - 1) / 3)) ≠ 0) :
    S.card ≤ ((Finset.Ioc 0 (8 * Nx + (4 ^ t - 1) / 3)).filter
      fun m => coeff m (BN.dl ^ ((4 ^ t - 1) / 3)) ≠ 0).card := by
  have h3k := three_mul_k t
  have h4 : 4 ≤ 4 ^ t := by
    calc 4 = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ t := Nat.pow_le_pow_right (by norm_num) ht
  have hk1 : 1 ≤ (4 ^ t - 1) / 3 := by omega
  have hinj : Function.Injective (fun n : ℕ => 8 * n + (4 ^ t - 1) / 3) := fun a b h => by
    dsimp only at h; omega
  rw [← Finset.card_image_of_injective S hinj]
  refine Finset.card_le_card fun m hm => ?_
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨hnNx, hne⟩ := hS n hn
  rw [Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨⟨by omega, by omega⟩, hne⟩

lemma ev_card_eq (x : ℝ) (hx : 0 ≤ x) :
    ((Finset.range (⌊x⌋₊ + 1)).filter fun r => Even (Nat.partitionNumber r)).card =
      {n : ℕ | (n : ℝ) ≤ x ∧ Even (Nat.partitionNumber n)}.ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext n
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hn, hev⟩
    exact ⟨(Nat.le_floor_iff hx).1 (by omega), hev⟩
  · rintro ⟨hn, hev⟩
    have h1 : n ≤ ⌊x⌋₊ := Nat.le_floor hn
    exact ⟨by omega, hev⟩

lemma conv_real (D J s W E : ℝ) (hD : 0 < D) (hJ : 0 ≤ J) (hs : 0 ≤ s) (hE : 0 ≤ E)
    (h1 : D * J ≤ s) (h2 : s ≤ D * (J + 7 / 6)) (h3 : D ^ 2 * J ^ 2 - W ≤ E * (2 * J + 2)) :
    D * (s ^ 2 - 7 / 3 * D * s - W) ≤ E * (2 * s + 2 * D) := by
  have hDJ : 0 ≤ D * J := mul_nonneg hD.le hJ
  have hA : s ^ 2 - 7 / 3 * D * s ≤ D ^ 2 * J ^ 2 := by
    by_cases hc : s ≤ 7 / 6 * D
    · have h4 : s ^ 2 - 7 / 3 * D * s ≤ 0 := by
        nlinarith [mul_nonneg hs (by linarith : (0 : ℝ) ≤ 7 / 3 * D - s)]
      nlinarith [sq_nonneg (D * J)]
    · push Not at hc
      have h4 : 0 ≤ s - 7 / 6 * D := by linarith
      have h5 : 0 ≤ D * J - (s - 7 / 6 * D) := by linarith
      nlinarith [mul_nonneg h5 (add_nonneg hDJ h4), sq_nonneg D]
  have hB : D * (D ^ 2 * J ^ 2 - W) ≤ D * (E * (2 * J + 2)) :=
    mul_le_mul_of_nonneg_left h3 hD.le
  have hC : D * (E * (2 * J + 2)) ≤ E * (2 * s + 2 * D) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hE]
  have hD2 : D * (s ^ 2 - 7 / 3 * D * s - W) ≤ D * (D ^ 2 * J ^ 2 - W) :=
    mul_le_mul_of_nonneg_left (by linarith) hD.le
  linarith

/-- Lower bound for `D J`: the blocks reach up to `x`. -/
lemma J_upper {M Nx J : ℕ} {x : ℝ} (hNx : (Nx : ℝ) ≤ x) (hJ : M * pentNat (2 * J) ≤ Nx) :
    (M : ℝ) * (J : ℝ) ^ 2 ≤ 2 * x / 3 := by
  have h1 := two_mul_pentNat_even J
  have h2 : 3 * (M * J ^ 2) ≤ 2 * Nx := by
    calc 3 * (M * J ^ 2) ≤ M * (2 * pentNat (2 * J)) := by rw [h1]; nlinarith
      _ = 2 * (M * pentNat (2 * J)) := by ring
      _ ≤ 2 * Nx := Nat.mul_le_mul_left 2 hJ
  have h3 : (3 : ℝ) * ((M : ℝ) * (J : ℝ) ^ 2) ≤ 2 * (Nx : ℝ) := by exact_mod_cast h2
  linarith

lemma J_lower {M Nx J : ℕ} {x : ℝ} (hNx : x < (Nx : ℝ) + 1)
    (hJ : Nx < M * pentNat (2 * (J + 1))) :
    2 * x / 3 ≤ (M : ℝ) * ((J : ℝ) + 7 / 6) ^ 2 := by
  have h1 := two_mul_pentNat_even (J + 1)
  have h2 : 2 * (Nx + 1) ≤ M * ((J + 1) * (3 * (J + 1) + 1)) := by
    calc 2 * (Nx + 1) ≤ 2 * (M * pentNat (2 * (J + 1))) := Nat.mul_le_mul_left 2 hJ
      _ = M * (2 * pentNat (2 * (J + 1))) := by ring
      _ = M * ((J + 1) * (3 * (J + 1) + 1)) := by rw [h1]
  have h3 : (2 : ℝ) * ((Nx : ℝ) + 1) ≤ (M : ℝ) * (((J : ℝ) + 1) * (3 * ((J : ℝ) + 1) + 1)) := by
    exact_mod_cast h2
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have h4 : ((J : ℝ) + 1) * (3 * ((J : ℝ) + 1) + 1) ≤ 3 * ((J : ℝ) + 7 / 6) ^ 2 := by
    nlinarith
  have h5 := mul_le_mul_of_nonneg_left h4 hM0
  linarith

theorem conv_bound (x : ℝ) (hx : 1 ≤ x) (t : ℕ) (ht : 1 ≤ t) :
    (2 : ℝ) ^ t * (Real.sqrt (2 * x / 3) ^ 2 - 7 / 3 * 2 ^ t * Real.sqrt (2 * x / 3) -
        (((Finset.Ioc 0 (8 * ⌊x⌋₊ + (4 ^ t - 1) / 3)).filter
          fun m => coeff m (BN.dl ^ ((4 ^ t - 1) / 3)) ≠ 0).card : ℝ)) ≤
      ({n : ℕ | (n : ℝ) ≤ x ∧ Even (Nat.partitionNumber n)}.ncard : ℝ) *
        (2 * Real.sqrt (2 * x / 3) + 2 * 2 ^ t) := by
  have hx0 : 0 ≤ x := by linarith
  have hM : 0 < 4 ^ t := by positivity
  have hNx_le : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le hx0
  have hNx_lt : x < ((⌊x⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one x
  obtain ⟨J, hJ_le, hJ_gt⟩ := exists_J (4 ^ t) ⌊x⌋₊ hM
  have hOprop : ∀ n ∈ oddBlocks (4 ^ t) J, n ≤ ⌊x⌋₊ ∧ Odd (pentIdx (4 ^ t) n).card := by
    intro n hn
    obtain ⟨h1, h2⟩ := oddBlocks_prop hM hn
    exact ⟨by omega, h2⟩
  have hGood := good_le t ⌊x⌋₊ ((oddBlocks (4 ^ t) J).filter
      fun n => coeff (8 * n + (4 ^ t - 1) / 3) (BN.dl ^ ((4 ^ t - 1) / 3)) = 0)
    (fun n hn => ⟨(hOprop n (Finset.mem_filter.1 hn).1).1, (hOprop n (Finset.mem_filter.1 hn).1).2,
      (Finset.mem_filter.1 hn).2⟩)
  have hBad := bad_le t ⌊x⌋₊ ht ((oddBlocks (4 ^ t) J).filter
      fun n => ¬ coeff (8 * n + (4 ^ t - 1) / 3) (BN.dl ^ ((4 ^ t - 1) / 3)) = 0)
    (fun n hn => ⟨(hOprop n (Finset.mem_filter.1 hn).1).1, (Finset.mem_filter.1 hn).2⟩)
  have hsplit := Finset.card_filter_add_card_filter_not (s := oddBlocks (4 ^ t) J)
    (fun n => coeff (8 * n + (4 ^ t - 1) / 3) (BN.dl ^ ((4 ^ t - 1) / 3)) = 0)
  rw [oddBlocks_card (4 ^ t) J hM] at hsplit
  have hIdx := pentIdx_card_le hM hJ_gt
  rw [ev_card_eq x hx0] at hGood
  have hnat : 4 ^ t * J ^ 2 ≤
      {n : ℕ | (n : ℝ) ≤ x ∧ Even (Nat.partitionNumber n)}.ncard * (2 * J + 2) +
        ((Finset.Ioc 0 (8 * ⌊x⌋₊ + (4 ^ t - 1) / 3)).filter
          fun m => coeff m (BN.dl ^ ((4 ^ t - 1) / 3)) ≠ 0).card := by
    have h1 := Nat.mul_le_mul_left
      ({n : ℕ | (n : ℝ) ≤ x ∧ Even (Nat.partitionNumber n)}.ncard) hIdx
    omega
  have hreal : ((2 : ℝ) ^ t) ^ 2 * (J : ℝ) ^ 2 -
      (((Finset.Ioc 0 (8 * ⌊x⌋₊ + (4 ^ t - 1) / 3)).filter
        fun m => coeff m (BN.dl ^ ((4 ^ t - 1) / 3)) ≠ 0).card : ℝ) ≤
      ({n : ℕ | (n : ℝ) ≤ x ∧ Even (Nat.partitionNumber n)}.ncard : ℝ) * (2 * (J : ℝ) + 2) := by
    have h1 : ((4 ^ t * J ^ 2 : ℕ) : ℝ) ≤
        (({n : ℕ | (n : ℝ) ≤ x ∧ Even (Nat.partitionNumber n)}.ncard * (2 * J + 2) +
        ((Finset.Ioc 0 (8 * ⌊x⌋₊ + (4 ^ t - 1) / 3)).filter
          fun m => coeff m (BN.dl ^ ((4 ^ t - 1) / 3)) ≠ 0).card : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have h2 : ((2 : ℝ) ^ t) ^ 2 = ((4 ^ t : ℕ) : ℝ) := by
      push_cast
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [h2]
    push_cast at h1 ⊢
    linarith
  have h4t : ((4 ^ t : ℕ) : ℝ) = ((2 : ℝ) ^ t) ^ 2 := by
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hD : (0 : ℝ) < 2 ^ t := by positivity
  have hup := J_upper hNx_le hJ_le
  have hlow := J_lower hNx_lt hJ_gt
  rw [h4t] at hup hlow
  have hs1 : (2 : ℝ) ^ t * (J : ℝ) ≤ Real.sqrt (2 * x / 3) :=
    Real.le_sqrt_of_sq_le (by rw [mul_pow]; exact hup)
  have hs2 : Real.sqrt (2 * x / 3) ≤ (2 : ℝ) ^ t * ((J : ℝ) + 7 / 6) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow]; exact hlow⟩
  exact conv_real ((2 : ℝ) ^ t) J (Real.sqrt (2 * x / 3)) _ _ hD (Nat.cast_nonneg J)
    (Real.sqrt_nonneg _) (Nat.cast_nonneg _) hs1 hs2 hreal

/- ### Few exactly dividing primes on the support of `Δ ^ ((4 ^ t - 1) / 3)` -/

/-- The weight of `(4 ^ t - 1) / 3` is `3 (2 ^ (t - 1) - 1)`, and each Hecke operator lowers it by two. -/
lemma support_sharp (t : ℕ) (ht : 0 < t) (n : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n)
    (hn : coeff n (BN.dl ^ ((4 ^ t - 1) / 3)) ≠ 0) : 2 * S.card + 3 ≤ 3 * 2 ^ (t - 1) := by
  by_contra hcon
  push Not at hcon
  apply hn
  have hkK : (4 ^ t - 1) / 3 = BN.Kc 0 (2 ^ (t - 1) - 1) := BN.kt t ht
  obtain ⟨m, hm⟩ := BN.chain S.toList S.nodup_toList (BN.dl ^ ((4 ^ t - 1) / 3)) n (by
    intro p hp
    obtain ⟨h1, _, h3, h4⟩ := hS p (Finset.mem_toList.1 hp)
    exact ⟨h1, h3, h4⟩)
  have e : BN.dl ^ ((4 ^ t - 1) / 3) =
      Polynomial.aeval BN.dl (Polynomial.X ^ ((4 ^ t - 1) / 3) : Polynomial (ZMod 2)) := by simp
  have hpos : 1 ≤ 2 ^ (t - 1) := Nat.one_le_two_pow
  have hcwN : BN.CW ((4 ^ t - 1) / 3) + 3 = 3 * 2 ^ (t - 1) := by
    rw [hkK, BN.CW_Kc]
    omega
  have hcw : (BN.CW ((4 ^ t - 1) / 3) : ℤ) ≤ 3 * 2 ^ (t - 1) - 3 := by
    have h1 : ((BN.CW ((4 ^ t - 1) / 3) + 3 : ℕ) : ℤ) = ((3 * 2 ^ (t - 1) : ℕ) : ℤ) := by
      rw [hcwN]
    push_cast at h1
    linarith
  have hodd : BN.OddP (Polynomial.X ^ ((4 ^ t - 1) / 3) : Polynomial (ZMod 2)) := by
    intro j hj
    rw [Polynomial.coeff_X_pow] at hj
    have hjk : j = (4 ^ t - 1) / 3 := by
      by_contra h
      rw [if_neg h] at hj
      exact hj rfl
    rw [hjk, hkK]
    exact BN.Kc_odd _ _
  have hlen : (3 * 2 ^ (t - 1) - 3 : ℤ) < 2 * (S.toList.length : ℤ) := by
    rw [Finset.length_toList]
    have h1 : ((3 * 2 ^ (t - 1) : ℕ) : ℤ) < ((2 * S.card + 3 : ℕ) : ℤ) := by exact_mod_cast hcon
    push_cast at h1
    linarith
  have h0 := BN.nilp S.toList (by
    intro p hp
    obtain ⟨h1, h2, _⟩ := hS p (Finset.mem_toList.1 hp)
    exact ⟨h1, h2⟩) (3 * 2 ^ (t - 1) - 3) (Polynomial.X ^ ((4 ^ t - 1) / 3)) hodd
    (BN.X_mem hcw) hlen
  rw [hm, e, h0, map_zero]

lemma coeff_ne_zero_imp (t : ℕ) (ht : 0 < t) (n : ℕ)
    (hn : coeff n (BN.dl ^ ((4 ^ t - 1) / 3)) ≠ 0) :
    n % 2 = 1 ∧
      2 * (n.primeFactors.filter fun p => n.factorization p = 1).card + 3 ≤ 3 * 2 ^ (t - 1) := by
  have hkK : (4 ^ t - 1) / 3 = BN.Kc 0 (2 ^ (t - 1) - 1) := BN.kt t ht
  have h8 := (BN.dl_pow ((4 ^ t - 1) / 3)).1 n hn
  have hkodd : ((4 ^ t - 1) / 3) % 2 = 1 := by
    rw [hkK]
    exact BN.Kc_odd _ _
  have hnodd : n % 2 = 1 := by omega
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hnodd
  refine ⟨hnodd, support_sharp t ht n _ (fun p hp => ?_) hn⟩
  rw [Finset.mem_filter] at hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp.1
  have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp.1
  refine ⟨hpp, ?_, hpn, ?_⟩
  · rintro rfl
    have h2 : n % 2 = 0 := Nat.mod_eq_zero_of_dvd hpn
    omega
  · intro h2
    have h3 := (hpp.pow_dvd_iff_le_factorization hn0).1 h2
    omega

lemma W_le (t : ℕ) (ht : 0 < t) (N h : ℕ) (hh : 3 * 2 ^ (t - 1) ≤ 2 * h + 4) :
    ((Finset.Ioc 0 N).filter fun m => coeff m (BN.dl ^ ((4 ^ t - 1) / 3)) ≠ 0).card ≤
      ((Finset.Ioc 0 N).filter fun n => n % 2 = 1 ∧
        (n.primeFactors.filter fun p => n.factorization p = 1).card ≤ h).card := by
  refine Finset.card_le_card fun m hm => ?_
  rw [Finset.mem_filter] at hm ⊢
  obtain ⟨h1, h2⟩ := coeff_ne_zero_imp t ht m hm.2
  exact ⟨hm.1, h1, by omega⟩

/- ### Numerical tools -/

lemma exp_lower (m : ℕ) (r c : ℝ) (hr : 0 ≤ r)
    (hc : c ≤ (2.7182818283 : ℝ) ^ m * (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24)) :
    c ≤ Real.exp (m + r) := by
  have h1 : (2.7182818283 : ℝ) ^ m ≤ Real.exp 1 ^ m :=
    pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le m
  have h2 : 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 ≤ Real.exp r := by
    have h3 := Real.sum_le_exp_of_nonneg hr 5
    have h4 : ∑ i ∈ Finset.range 5, r ^ i / (i.factorial : ℝ) =
        1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    linarith
  have h5 : 0 ≤ 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 := by positivity
  rw [Real.exp_add, ← Real.exp_one_pow m]
  exact hc.trans (mul_le_mul h1 h2 h5 (by positivity))

lemma exp_neg_upper (m : ℕ) (r κ : ℝ) (hr : 0 ≤ r) (hκ : 0 < κ)
    (hc : 1 / κ ≤ (2.7182818283 : ℝ) ^ m * (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24)) :
    Real.exp (-((m : ℝ) + r)) ≤ κ := by
  have h1 := exp_lower m r (1 / κ) hr hc
  rw [Real.exp_neg]
  have h2 : 0 < 1 / κ := by positivity
  have h3 : (Real.exp ((m : ℝ) + r))⁻¹ ≤ (1 / κ)⁻¹ := inv_anti₀ h2 h1
  rw [one_div, inv_inv] at h3
  exact h3

lemma exp_upper (n : ℕ) (r c : ℝ) (hr : r ≤ n) (hpos : 0 < 1 - r / n)
    (hc : (2.7182818286 : ℝ) ≤ c * (1 - r / n) ^ n) : Real.exp (1 + r) ≤ c := by
  have h1 := Real.one_sub_div_pow_le_exp_neg hr
  have h2 : 0 < (1 - r / n) ^ n := pow_pos hpos n
  have h3 : Real.exp r ≤ ((1 - r / n) ^ n)⁻¹ := by
    rw [Real.exp_neg] at h1
    exact (le_inv_comm₀ h2 (Real.exp_pos r)).1 h1
  have h4 : 0 < c := by
    by_contra hneg
    push Not at hneg
    have h5 : c * (1 - r / n) ^ n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg h2.le
    linarith
  rw [Real.exp_add]
  have h6 : Real.exp 1 * Real.exp r ≤ 2.7182818286 * ((1 - r / n) ^ n)⁻¹ :=
    mul_le_mul Real.exp_one_lt_d9.le h3 (Real.exp_pos r).le (by norm_num)
  have h7 : (2.7182818286 : ℝ) * ((1 - r / n) ^ n)⁻¹ ≤ c := by
    rw [← div_eq_mul_inv, div_le_iff₀ h2]
    exact hc
  exact h6.trans h7

lemma log_four_le : Real.log 4 ≤ 1.3862943616 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [h]
  linarith [Real.log_two_lt_d9]

lemma exp_neg_one_le : Real.exp (-1) ≤ 0.36787945 := by
  rw [Real.exp_neg]
  have h1 : (Real.exp 1)⁻¹ ≤ (2.7182818283 : ℝ)⁻¹ := inv_anti₀ (by norm_num) Real.exp_one_gt_d9.le
  have h2 : (2.7182818283 : ℝ)⁻¹ ≤ 0.36787945 := by norm_num
  linarith

/-- The constant `c_y` for `y = 1/4`. -/
lemma cy_quarter :
    ((1 / 4 : ℝ) * Real.log 4 + Real.exp (-1)) * Real.exp (2.87 * (1 / 4) + 1 / 2) ≤ 2.4222 := by
  have h1 : Real.exp (2.87 * (1 / 4) + 1 / 2 : ℝ) ≤ 3.39 := by
    have h := exp_upper 8 0.2175 3.39 (by norm_num) (by norm_num) (by norm_num)
    have e : (2.87 * (1 / 4) + 1 / 2 : ℝ) = 1 + 0.2175 := by norm_num
    rw [e]
    exact h
  have h2 : (1 / 4 : ℝ) * Real.log 4 + Real.exp (-1) ≤ 0.7144531 := by
    linarith [log_four_le, exp_neg_one_le]
  have h3 : 0 ≤ (1 / 4 : ℝ) * Real.log 4 + Real.exp (-1) :=
    add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))) (Real.exp_pos _).le
  calc _ ≤ (0.7144531 : ℝ) * 3.39 := mul_le_mul h2 h1 (Real.exp_pos _).le (by norm_num)
    _ ≤ 2.4222 := by norm_num

/-- The constant `c_y` for `y = 9/25`. -/
lemma cy_nine :
    ((9 / 25 : ℝ) * Real.log 4 + Real.exp (-1)) * Real.exp (2.87 * (9 / 25) + 1 / 2) ≤ 4.06 := by
  have h1 : Real.exp (2.87 * (9 / 25) + 1 / 2 : ℝ) ≤ 4.68 := by
    have h := exp_upper 16 0.5332 4.68 (by norm_num) (by norm_num) (by norm_num)
    have e : (2.87 * (9 / 25) + 1 / 2 : ℝ) = 1 + 0.5332 := by norm_num
    rw [e]
    exact h
  have h2 : (9 / 25 : ℝ) * Real.log 4 + Real.exp (-1) ≤ 0.8669455 := by
    linarith [log_four_le, exp_neg_one_le]
  have h3 : 0 ≤ (9 / 25 : ℝ) * Real.log 4 + Real.exp (-1) :=
    add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))) (Real.exp_pos _).le
  calc _ ≤ (0.8669455 : ℝ) * 4.68 := mul_le_mul h2 h1 (Real.exp_pos _).le (by norm_num)
    _ ≤ 4.06 := by norm_num

/-- The constant `c_y` for `y = 1/2`. -/
lemma cy_half :
    ((1 / 2 : ℝ) * Real.log 4 + Real.exp (-1)) * Real.exp (2.87 * (1 / 2) + 1 / 2) ≤ 7.56 := by
  have h1 : Real.exp (2.87 * (1 / 2) + 1 / 2 : ℝ) ≤ 7.125 := by
    have h := exp_upper 16 0.935 7.125 (by norm_num) (by norm_num) (by norm_num)
    have e : (2.87 * (1 / 2) + 1 / 2 : ℝ) = 1 + 0.935 := by norm_num
    rw [e]
    exact h
  have h2 : (1 / 2 : ℝ) * Real.log 4 + Real.exp (-1) ≤ 1.0610267 := by
    linarith [log_four_le, exp_neg_one_le]
  have h3 : 0 ≤ (1 / 2 : ℝ) * Real.log 4 + Real.exp (-1) :=
    add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))) (Real.exp_pos _).le
  calc _ ≤ (1.0610267 : ℝ) * 7.125 := mul_le_mul h2 h1 (Real.exp_pos _).le (by norm_num)
    _ ≤ 7.56 := by norm_num

/-- Monotonicity step: bounds on an interval `a ≤ L ≤ b` give the numerical hypothesis. -/
lemma hnum_of_bounds {y L : ℝ} {t h : ℕ} (a b κ κ2 c : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1)
    (haL : a ≤ L) (hLb : L ≤ b)
    (hc : (y * Real.log 4 + Real.exp (-1)) * Real.exp (2.87 * y + 1 / 2) ≤ c)
    (hκ : Real.exp (-(1 - y) * a) ≤ κ) (hκ2 : Real.exp (-a) ≤ κ2)
    (hfin : 0.33481 * b ≤ 2 ^ t * (1 - 12.001 * ((c * κ + 12 * κ2) / y ^ h) - 0.0001)) :
    0.33481 * L ≤ (2 : ℝ) ^ t * (1 - 12.001 *
      (((y * Real.log 4 + Real.exp (-1)) * Real.exp (2.87 * y + 1 / 2) *
        Real.exp (-(1 - y) * L) + 12 * Real.exp (-L)) / y ^ h) - 0.0001) := by
  have hyh : 0 < y ^ h := pow_pos hy0 h
  have hc0 : 0 ≤ (y * Real.log 4 + Real.exp (-1)) * Real.exp (2.87 * y + 1 / 2) :=
    mul_nonneg (add_nonneg (mul_nonneg hy0.le (Real.log_nonneg (by norm_num)))
      (Real.exp_pos _).le) (Real.exp_pos _).le
  have h1 : Real.exp (-(1 - y) * L) ≤ κ := by
    refine le_trans (Real.exp_le_exp.2 ?_) hκ
    nlinarith
  have h2 : Real.exp (-L) ≤ κ2 := le_trans (Real.exp_le_exp.2 (by linarith)) hκ2
  have h3 : (y * Real.log 4 + Real.exp (-1)) * Real.exp (2.87 * y + 1 / 2) *
      Real.exp (-(1 - y) * L) + 12 * Real.exp (-L) ≤ c * κ + 12 * κ2 := by
    have h4 := mul_le_mul hc h1 (Real.exp_pos _).le (hc0.trans hc)
    linarith
  have h5 : ((y * Real.log 4 + Real.exp (-1)) * Real.exp (2.87 * y + 1 / 2) *
      Real.exp (-(1 - y) * L) + 12 * Real.exp (-L)) / y ^ h ≤ (c * κ + 12 * κ2) / y ^ h :=
    div_le_div_of_nonneg_right h3 hyh.le
  have h6 : (2 : ℝ) ^ t * (1 - 12.001 * ((c * κ + 12 * κ2) / y ^ h) - 0.0001) ≤
      (2 : ℝ) ^ t * (1 - 12.001 *
      (((y * Real.log 4 + Real.exp (-1)) * Real.exp (2.87 * y + 1 / 2) *
        Real.exp (-(1 - y) * L) + 12 * Real.exp (-L)) / y ^ h) - 0.0001) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- The range `16.2 ≤ L ≤ 20`, with `t = 3`. -/
lemma hnum_3a {L : ℝ} (h1 : 16.2 ≤ L) (h2 : L ≤ 20) :
    0.33481 * L ≤ (2 : ℝ) ^ 3 * (1 - 12.001 *
      ((((1 / 4 : ℝ) * Real.log 4 + Real.exp (-1)) * Real.exp (2.87 * (1 / 4) + 1 / 2) *
        Real.exp (-(1 - 1 / 4) * L) + 12 * Real.exp (-L)) / (1 / 4 : ℝ) ^ 4) - 0.0001) := by
  have hκ : Real.exp (-(1 - 1 / 4 : ℝ) * 16.2) ≤ 0.0000053 := by
    have h := exp_neg_upper 12 0.15 0.0000053 (by norm_num) (by norm_num) (by norm_num)
    have e : (-(1 - 1 / 4 : ℝ) * 16.2) = -(((12 : ℕ) : ℝ) + 0.15) := by norm_num
    rw [e]
    exact h
  have hκ2 : Real.exp (-(16.2 : ℝ)) ≤ 0.000000093 := by
    have h := exp_neg_upper 16 0.2 0.000000093 (by norm_num) (by norm_num) (by norm_num)
    have e : (-(16.2 : ℝ)) = -(((16 : ℕ) : ℝ) + 0.2) := by norm_num
    rw [e]
    exact h
  exact hnum_of_bounds 16.2 20 0.0000053 0.000000093 2.4222 (by norm_num) (by norm_num) h1 h2
    cy_quarter hκ hκ2 (by norm_num)

/-- The range `20 ≤ L ≤ 23.5`, with `t = 3`. -/
lemma hnum_3b {L : ℝ} (h1 : 20 ≤ L) (h2 : L ≤ 23.5) :
    0.33481 * L ≤ (2 : ℝ) ^ 3 * (1 - 12.001 *
      ((((1 / 4 : ℝ) * Real.log 4 + Real.exp (-1)) * Real.exp (2.87 * (1 / 4) + 1 / 2) *
        Real.exp (-(1 - 1 / 4) * L) + 12 * Real.exp (-L)) / (1 / 4 : ℝ) ^ 4) - 0.0001) := by
  have hκ : Real.exp (-(1 - 1 / 4 : ℝ) * 20) ≤ 0.000000306 := by
    have h := exp_neg_upper 15 0 0.000000306 (by norm_num) (by norm_num) (by norm_num)
    have e : (-(1 - 1 / 4 : ℝ) * 20) = -(((15 : ℕ) : ℝ) + 0) := by norm_num
    rw [e]
    exact h
  have hκ2 : Real.exp (-(20 : ℝ)) ≤ 0.00000000207 := by
    have h := exp_neg_upper 20 0 0.00000000207 (by norm_num) (by norm_num) (by norm_num)
    have e : (-(20 : ℝ)) = -(((20 : ℕ) : ℝ) + 0) := by norm_num
    rw [e]
    exact h
  exact hnum_of_bounds 20 23.5 0.000000306 0.00000000207 2.4222 (by norm_num) (by norm_num) h1 h2
    cy_quarter hκ hκ2 (by norm_num)

/-- The range `23.5 ≤ L ≤ 26`, with `t = 4`. -/
lemma hnum_4a {L : ℝ} (h1 : 23.5 ≤ L) (h2 : L ≤ 26) :
    0.33481 * L ≤ (2 : ℝ) ^ 4 * (1 - 12.001 *
      ((((9 / 25 : ℝ) * Real.log 4 + Real.exp (-1)) * Real.exp (2.87 * (9 / 25) + 1 / 2) *
        Real.exp (-(1 - 9 / 25) * L) + 12 * Real.exp (-L)) / (9 / 25 : ℝ) ^ 10) - 0.0001) := by
  have hκ : Real.exp (-(1 - 9 / 25 : ℝ) * 23.5) ≤ 0.000000294 := by
    have h := exp_neg_upper 15 0.04 0.000000294 (by norm_num) (by norm_num) (by norm_num)
    have e : (-(1 - 9 / 25 : ℝ) * 23.5) = -(((15 : ℕ) : ℝ) + 0.04) := by norm_num
    rw [e]
    exact h
  have hκ2 : Real.exp (-(23.5 : ℝ)) ≤ 0.000000000064 := by
    have h := exp_neg_upper 23 0.5 0.000000000064 (by norm_num) (by norm_num) (by norm_num)
    have e : (-(23.5 : ℝ)) = -(((23 : ℕ) : ℝ) + 0.5) := by norm_num
    rw [e]
    exact h
  exact hnum_of_bounds 23.5 26 0.000000294 0.000000000064 4.06 (by norm_num) (by norm_num) h1 h2
    cy_nine hκ hκ2 (by norm_num)

/-- The range `26 ≤ L ≤ 34`, with `t = 4`. -/
lemma hnum_4b {L : ℝ} (h1 : 26 ≤ L) (h2 : L ≤ 34) :
    0.33481 * L ≤ (2 : ℝ) ^ 4 * (1 - 12.001 *
      ((((9 / 25 : ℝ) * Real.log 4 + Real.exp (-1)) * Real.exp (2.87 * (9 / 25) + 1 / 2) *
        Real.exp (-(1 - 9 / 25) * L) + 12 * Real.exp (-L)) / (9 / 25 : ℝ) ^ 10) - 0.0001) := by
  have hκ : Real.exp (-(1 - 9 / 25 : ℝ) * 26) ≤ 0.0000000611 := by
    have h := exp_neg_upper 16 0.64 0.0000000611 (by norm_num) (by norm_num) (by norm_num)
    have e : (-(1 - 9 / 25 : ℝ) * 26) = -(((16 : ℕ) : ℝ) + 0.64) := by norm_num
    rw [e]
    exact h
  have hκ2 : Real.exp (-(26 : ℝ)) ≤ 0.00000000001 := by
    have h := exp_neg_upper 26 0 0.00000000001 (by norm_num) (by norm_num) (by norm_num)
    have e : (-(26 : ℝ)) = -(((26 : ℕ) : ℝ) + 0) := by norm_num
    rw [e]
    exact h
  exact hnum_of_bounds 26 34 0.0000000611 0.00000000001 4.06 (by norm_num) (by norm_num) h1 h2
    cy_nine hκ hκ2 (by norm_num)

/-- The range `34 ≤ L ≤ 47`, with `t = 4`. -/
lemma hnum_4c {L : ℝ} (h1 : 34 ≤ L) (h2 : L ≤ 47) :
    0.33481 * L ≤ (2 : ℝ) ^ 4 * (1 - 12.001 *
      ((((9 / 25 : ℝ) * Real.log 4 + Real.exp (-1)) * Real.exp (2.87 * (9 / 25) + 1 / 2) *
        Real.exp (-(1 - 9 / 25) * L) + 12 * Real.exp (-L)) / (9 / 25 : ℝ) ^ 10) - 0.0001) := by
  have hκ : Real.exp (-(1 - 9 / 25 : ℝ) * 34) ≤ 0.000000000371 := by
    have h := exp_neg_upper 21 0.76 0.000000000371 (by norm_num) (by norm_num) (by norm_num)
    have e : (-(1 - 9 / 25 : ℝ) * 34) = -(((21 : ℕ) : ℝ) + 0.76) := by norm_num
    rw [e]
    exact h
  have hκ2 : Real.exp (-(34 : ℝ)) ≤ 0.00000000000001 := by
    have h := exp_neg_upper 34 0 0.00000000000001 (by norm_num) (by norm_num) (by norm_num)
    have e : (-(34 : ℝ)) = -(((34 : ℕ) : ℝ) + 0) := by norm_num
    rw [e]
    exact h
  exact hnum_of_bounds 34 47 0.000000000371 0.00000000000001 4.06 (by norm_num) (by norm_num)
    h1 h2 cy_nine hκ hκ2 (by norm_num)

lemma large_aux (Z : ℕ) (hZ : 1 ≤ Z) {L : ℝ} :
    (2 ^ 24 : ℝ) ^ Z * Real.exp (-(1 - 1 / 2) * L) ≤
      0.00105 * Real.exp (-(1 - 1 / 2) * (L - 47 * Z)) := by
  have hκ : Real.exp (-(23.5 : ℝ)) ≤ 0.0000000000623 := by
    have h := exp_neg_upper 23 0.5 0.0000000000623 (by norm_num) (by norm_num) (by norm_num)
    have e : (-(23.5 : ℝ)) = -(((23 : ℕ) : ℝ) + 0.5) := by norm_num
    rw [e]
    exact h
  have h1 : Real.exp (-(1 - 1 / 2) * L) =
      Real.exp (-(1 - 1 / 2) * (L - 47 * Z)) * Real.exp (-(23.5 : ℝ)) ^ Z := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have h2 : (2 ^ 24 : ℝ) ^ Z * Real.exp (-(23.5 : ℝ)) ^ Z ≤ 0.00105 := by
    rw [← mul_pow]
    have h3 : (2 ^ 24 : ℝ) * Real.exp (-(23.5 : ℝ)) ≤ 0.00105 := by
      have h4 : (2 ^ 24 : ℝ) * Real.exp (-(23.5 : ℝ)) ≤ 2 ^ 24 * 0.0000000000623 :=
        mul_le_mul_of_nonneg_left hκ (by norm_num)
      have h5 : (2 ^ 24 : ℝ) * 0.0000000000623 ≤ 0.00105 := by norm_num
      linarith
    have h6 : 0 ≤ (2 ^ 24 : ℝ) * Real.exp (-(23.5 : ℝ)) :=
      mul_nonneg (by norm_num) (Real.exp_pos _).le
    calc ((2 ^ 24 : ℝ) * Real.exp (-(23.5 : ℝ))) ^ Z
        ≤ (2 ^ 24 : ℝ) * Real.exp (-(23.5 : ℝ)) :=
          pow_le_of_le_one h6 (by linarith) (by omega)
      _ ≤ 0.00105 := h3
  rw [h1]
  calc (2 ^ 24 : ℝ) ^ Z * (Real.exp (-(1 - 1 / 2) * (L - 47 * Z)) * Real.exp (-(23.5 : ℝ)) ^ Z)
      = ((2 ^ 24 : ℝ) ^ Z * Real.exp (-(23.5 : ℝ)) ^ Z) *
          Real.exp (-(1 - 1 / 2) * (L - 47 * Z)) := by ring
    _ ≤ 0.00105 * Real.exp (-(1 - 1 / 2) * (L - 47 * Z)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

/-- The numerator in the general range is controlled by `exp (-L / 2)`. -/
lemma large_T {L : ℝ} (hL : 47 ≤ L) :
    ((1 / 2 : ℝ) * Real.log 4 + Real.exp (-1)) * Real.exp (2.87 * (1 / 2) + 1 / 2) *
        Real.exp (-(1 - 1 / 2) * L) + 12 * Real.exp (-L) ≤
      7.5601 * Real.exp (-(1 - 1 / 2) * L) := by
  have hκ : Real.exp (-(23.5 : ℝ)) ≤ 0.0000000000623 := by
    have h := exp_neg_upper 23 0.5 0.0000000000623 (by norm_num) (by norm_num) (by norm_num)
    have e : (-(23.5 : ℝ)) = -(((23 : ℕ) : ℝ) + 0.5) := by norm_num
    rw [e]
    exact h
  have he : Real.exp (-L) = Real.exp (-(1 - 1 / 2) * L) * Real.exp (-(1 - 1 / 2) * L) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h1 : Real.exp (-(1 - 1 / 2) * L) ≤ 0.0000000000623 :=
    le_trans (Real.exp_le_exp.2 (by linarith)) hκ
  have hpos : 0 < Real.exp (-(1 - 1 / 2) * L) := Real.exp_pos _
  have h2 := mul_le_mul_of_nonneg_right cy_half hpos.le
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left h1 hpos.le]

/-- The general range: `47 * 2 ^ j ≤ L ≤ 47 * 2 ^ (j + 1)`, with `t = j + 5`. -/
lemma hnum_large (j : ℕ) {L : ℝ} (h1 : 47 * (2 : ℝ) ^ j ≤ L) (h2 : L ≤ 47 * 2 ^ (j + 1)) :
    0.33481 * L ≤ (2 : ℝ) ^ (j + 5) * (1 - 12.001 *
      ((((1 / 2 : ℝ) * Real.log 4 + Real.exp (-1)) * Real.exp (2.87 * (1 / 2) + 1 / 2) *
        Real.exp (-(1 - 1 / 2) * L) + 12 * Real.exp (-L)) /
          (1 / 2 : ℝ) ^ (3 * 2 ^ (j + 3) - 2)) - 0.0001) := by
  have hZ1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hZr : (1 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast hZ1
  have hcast : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by push_cast; ring
  have hL47 : (47 : ℝ) ≤ L := by nlinarith
  have hexpo : 3 * 2 ^ (j + 3) - 2 + 2 = 24 * 2 ^ j := by
    have h8 : 2 ^ (j + 3) = 8 * 2 ^ j := by rw [pow_add]; ring
    omega
  have hA : (2 ^ 24 : ℝ) ^ (2 ^ j) = (2 : ℝ) ^ (3 * 2 ^ (j + 3) - 2) * 4 := by
    rw [← pow_mul, ← hexpo, pow_add]
    norm_num
  have hdiv : ∀ T : ℝ, T / (1 / 2 : ℝ) ^ (3 * 2 ^ (j + 3) - 2) =
      T * (2 ^ 24 : ℝ) ^ (2 ^ j) / 4 := by
    intro T
    rw [hA, one_div, inv_pow, div_inv_eq_mul]
    ring
  have hT := large_T hL47
  have haux := large_aux (2 ^ j) hZ1 (L := L)
  rw [hcast] at haux
  have hApos : 0 < (2 ^ 24 : ℝ) ^ (2 ^ j) := by positivity
  have hD : (2 : ℝ) ^ (j + 5) = 32 * 2 ^ j := by rw [pow_add]; ring
  have hZpos : (0 : ℝ) < 2 ^ j := by positivity
  rw [hdiv, hD]
  have hTA : (((1 / 2 : ℝ) * Real.log 4 + Real.exp (-1)) * Real.exp (2.87 * (1 / 2) + 1 / 2) *
        Real.exp (-(1 - 1 / 2) * L) + 12 * Real.exp (-L)) * (2 ^ 24 : ℝ) ^ (2 ^ j) ≤
      7.5601 * (0.00105 * Real.exp (-(1 - 1 / 2) * (L - 47 * 2 ^ j))) := by
    calc _ ≤ 7.5601 * Real.exp (-(1 - 1 / 2) * L) * (2 ^ 24 : ℝ) ^ (2 ^ j) :=
          mul_le_mul_of_nonneg_right hT hApos.le
      _ = 7.5601 * ((2 ^ 24 : ℝ) ^ (2 ^ j) * Real.exp (-(1 - 1 / 2) * L)) := by ring
      _ ≤ 7.5601 * (0.00105 * Real.exp (-(1 - 1 / 2) * (L - 47 * 2 ^ j))) :=
          mul_le_mul_of_nonneg_left haux (by norm_num)
  by_cases hcase : L ≤ 91 * (2 : ℝ) ^ j
  · have hF : Real.exp (-(1 - 1 / 2) * (L - 47 * 2 ^ j)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith)
    nlinarith
  · push Not at hcase
    have hκ : Real.exp (-(22 : ℝ)) ≤ 0.0000000003 := by
      have h := exp_neg_upper 22 0 0.0000000003 (by norm_num) (by norm_num) (by norm_num)
      have e : (-(22 : ℝ)) = -(((22 : ℕ) : ℝ) + 0) := by norm_num
      rw [e]
      exact h
    have hF : Real.exp (-(1 - 1 / 2) * (L - 47 * 2 ^ j)) ≤ 0.0000000003 := by
      refine le_trans (Real.exp_le_exp.2 ?_) hκ
      have hcast2 : (1 : ℝ) ≤ 2 ^ j := by rw [← hcast]; exact hZr
      nlinarith
    have hL94 : L ≤ 94 * (2 : ℝ) ^ j := by
      rw [pow_succ] at h2
      linarith
    nlinarith

/- ### Assembly -/

lemma final_real (E s D L β sx W : ℝ) (hs : 0 < s) (hD : 0 < D) (hL : 0 ≤ L)
    (ha : D * (s ^ 2 - 7 / 3 * D * s - W) ≤ E * (2 * s + 2 * D))
    (hb : W ≤ 12.001 * s ^ 2 * β)
    (hc : D ≤ 0.00001 * s)
    (hd : 0.33481 * L ≤ D * (1 - 12.001 * β - 0.0001))
    (he : sx ≤ 1.224745 * s) (hsx : 0 ≤ sx) :
    0.408 * 0.335 * sx * L ≤ E := by
  have hs2 : 0 < s ^ 2 := by positivity
  have h1 : D * (s ^ 2 * (1 - 12.001 * β - 0.0001)) ≤ D * (s ^ 2 - 7 / 3 * D * s - W) := by
    refine mul_le_mul_of_nonneg_left ?_ hD.le
    have h2 : 7 / 3 * D * s ≤ 0.0001 * s ^ 2 := by nlinarith
    nlinarith
  have h3 : 0.33481 * L * s ^ 2 ≤ D * (s ^ 2 * (1 - 12.001 * β - 0.0001)) := by
    have h4 := mul_le_mul_of_nonneg_right hd hs2.le
    nlinarith
  have h5 : 2 * s + 2 * D ≤ 2.00002 * s := by linarith
  have h7 : 0 ≤ 0.408 * 0.335 * sx * L := by positivity
  have h6 : 0.408 * 0.335 * sx * L ≤ 0.408 * 0.335 * (1.224745 * s) * L := by
    have h8 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 0.408 * 0.335)) hL
    linarith
  have h4 : 0.408 * 0.335 * sx * L * (2 * s + 2 * D) ≤ 0.33481 * L * s ^ 2 := by
    calc 0.408 * 0.335 * sx * L * (2 * s + 2 * D)
        ≤ 0.408 * 0.335 * sx * L * (2.00002 * s) := mul_le_mul_of_nonneg_left h5 h7
      _ ≤ 0.408 * 0.335 * (1.224745 * s) * L * (2.00002 * s) :=
          mul_le_mul_of_nonneg_right h6 (by positivity)
      _ ≤ 0.33481 * L * s ^ 2 := by nlinarith [mul_nonneg hL hs2.le]
  have hpos : 0 < 2 * s + 2 * D := by positivity
  have h8 : 0.408 * 0.335 * sx * L * (2 * s + 2 * D) ≤ E * (2 * s + 2 * D) := by linarith
  exact le_of_mul_le_mul_right h8 hpos

lemma W_real_bound {y : ℝ} (hy0 : 0 < y) (h : ℕ) (Nr L LN s2 Wc lg : ℝ)
    (hNr : 0 ≤ Nr) (hLN : L ≤ LN) (hy1 : y ≤ 1) (hNs : Nr ≤ 12.001 * s2)
    (hexp : Real.exp LN = lg)
    (hW : Wc * y ^ h * lg ≤ Nr * ((y * Real.log 4 + Real.exp (-1)) *
        Real.exp (y * (LN + 2.87) + 1 / 2) + 12)) :
    Wc ≤ 12.001 * s2 * (((y * Real.log 4 + Real.exp (-1)) * Real.exp (2.87 * y + 1 / 2) *
        Real.exp (-(1 - y) * L) + 12 * Real.exp (-L)) / y ^ h) := by
  have hyh : 0 < y ^ h := pow_pos hy0 h
  have hc0 : 0 ≤ y * Real.log 4 + Real.exp (-1) :=
    add_nonneg (mul_nonneg hy0.le (Real.log_nonneg (by norm_num))) (Real.exp_pos _).le
  have hca : 0 ≤ (y * Real.log 4 + Real.exp (-1)) * Real.exp (2.87 * y + 1 / 2) :=
    mul_nonneg hc0 (Real.exp_pos _).le
  have hB1 : Real.exp (y * (LN + 2.87) + 1 / 2) =
      Real.exp (2.87 * y + 1 / 2) * Real.exp (-(1 - y) * LN) * Real.exp LN := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hB2 : Real.exp (-(1 - y) * LN) ≤ Real.exp (-(1 - y) * L) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hB3 : Real.exp (-LN) ≤ Real.exp (-L) := Real.exp_le_exp.2 (by linarith)
  have hinv : Real.exp (-LN) * Real.exp LN = 1 := by
    rw [← Real.exp_add]
    simp
  have hpos : 0 < Real.exp LN := Real.exp_pos _
  have e : Nr * ((y * Real.log 4 + Real.exp (-1)) *
      (Real.exp (2.87 * y + 1 / 2) * Real.exp (-(1 - y) * LN) * Real.exp LN) + 12) =
      (Nr * ((y * Real.log 4 + Real.exp (-1)) * Real.exp (2.87 * y + 1 / 2) *
        Real.exp (-(1 - y) * LN) + 12 * Real.exp (-LN))) * Real.exp LN := by
    have h12 : (12 : ℝ) = 12 * (Real.exp (-LN) * Real.exp LN) := by rw [hinv, mul_one]
    calc Nr * ((y * Real.log 4 + Real.exp (-1)) *
          (Real.exp (2.87 * y + 1 / 2) * Real.exp (-(1 - y) * LN) * Real.exp LN) + 12)
        = Nr * ((y * Real.log 4 + Real.exp (-1)) *
          (Real.exp (2.87 * y + 1 / 2) * Real.exp (-(1 - y) * LN) * Real.exp LN) +
            12 * (Real.exp (-LN) * Real.exp LN)) := by rw [← h12]
      _ = _ := by ring
  rw [← hexp, hB1, e] at hW
  have h1 : Wc * y ^ h ≤ Nr * ((y * Real.log 4 + Real.exp (-1)) * Real.exp (2.87 * y + 1 / 2) *
        Real.exp (-(1 - y) * LN) + 12 * Real.exp (-LN)) := le_of_mul_le_mul_right hW hpos
  have h2 : (y * Real.log 4 + Real.exp (-1)) * Real.exp (2.87 * y + 1 / 2) *
        Real.exp (-(1 - y) * LN) + 12 * Real.exp (-LN) ≤
      (y * Real.log 4 + Real.exp (-1)) * Real.exp (2.87 * y + 1 / 2) *
        Real.exp (-(1 - y) * L) + 12 * Real.exp (-L) := by
    have h3 := mul_le_mul_of_nonneg_left hB2 hca
    linarith
  have hBnn : 0 ≤ (y * Real.log 4 + Real.exp (-1)) * Real.exp (2.87 * y + 1 / 2) *
        Real.exp (-(1 - y) * L) + 12 * Real.exp (-L) :=
    add_nonneg (mul_nonneg hca (Real.exp_pos _).le) (mul_nonneg (by norm_num) (Real.exp_pos _).le)
  have h4 : Wc * y ^ h ≤ 12.001 * s2 * ((y * Real.log 4 + Real.exp (-1)) *
        Real.exp (2.87 * y + 1 / 2) * Real.exp (-(1 - y) * L) + 12 * Real.exp (-L)) :=
    h1.trans ((mul_le_mul_of_nonneg_left h2 hNr).trans (mul_le_mul_of_nonneg_right hNs hBnn))
  rw [← mul_div_assoc, le_div_iff₀ hyh]
  exact h4

lemma exp_16_2_ge : (1000000 : ℝ) ≤ Real.exp 16.2 := by
  have h := exp_lower 16 0.2 1000000 (by norm_num) (by norm_num)
  have e : (16.2 : ℝ) = ((16 : ℕ) : ℝ) + 0.2 := by norm_num
  rw [e]
  exact h

lemma pow_four_le_exp {u : ℝ} (hu : 0 ≤ u) : u ^ 4 / 24 ≤ Real.exp u := by
  have h3 := Real.sum_le_exp_of_nonneg hu 5
  have h4 : ∑ i ∈ Finset.range 5, u ^ i / (i.factorial : ℝ) =
      1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  have h5 : 0 ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 6 := by positivity
  linarith

/-- For `log log x ≥ 16.2` the number `x` dwarfs every power of `log x`. -/
lemma x_large (x : ℝ) (hx3 : 3 ≤ x) (hL : 16.2 ≤ Real.log (Real.log x)) :
    1000000 ≤ Real.log x ∧ Real.log (Real.log x) ≤ Real.log x ∧
      Real.log x ^ 2 * 40000000000 ≤ x := by
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < Real.log x := Real.log_pos (by linarith)
  have h1 : Real.exp (Real.log (Real.log x)) = Real.log x := Real.exp_log hl0
  have h2 : (1000000 : ℝ) ≤ Real.log x := by
    rw [← h1]
    exact exp_16_2_ge.trans (Real.exp_le_exp.2 hL)
  have h3 : Real.log x ^ 4 / 24 ≤ x := by
    have h4 := pow_four_le_exp hl0.le
    rwa [Real.exp_log hx0] at h4
  refine ⟨h2, Real.log_le_self hl0.le, ?_⟩
  have h5 : (1000000 : ℝ) ^ 2 ≤ Real.log x ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
  have h6 : Real.log x ^ 4 = Real.log x ^ 2 * Real.log x ^ 2 := by ring
  have h7 : 0 ≤ Real.log x ^ 2 := by positivity
  nlinarith

lemma setup_bounds (x : ℝ) (hx3 : 3 ≤ x) (hL : 16.2 ≤ Real.log (Real.log x)) (t : ℕ)
    (hD : (2 : ℝ) ^ t ≤ Real.log (Real.log x)) :
    0 < Real.log ((8 * ⌊x⌋₊ + (4 ^ t - 1) / 3 : ℕ) : ℝ) ∧
    Real.log (Real.log x) ≤ Real.log (Real.log ((8 * ⌊x⌋₊ + (4 ^ t - 1) / 3 : ℕ) : ℝ)) ∧
    (((8 * ⌊x⌋₊ + (4 ^ t - 1) / 3 : ℕ) : ℝ)) ≤ 12.001 * (2 * x / 3) ∧
    (2 : ℝ) ^ t ≤ 0.00001 * Real.sqrt (2 * x / 3) ∧ 2 ≤ 8 * ⌊x⌋₊ + (4 ^ t - 1) / 3 := by
  obtain ⟨hl6, hLl, hbig⟩ := x_large x hx3 hL
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < Real.log x := by linarith
  have hfl1 : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le hx0.le
  have hfl2 : x < ((⌊x⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one x
  have hfl3 : 3 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx3)
  have hk : (((4 ^ t - 1) / 3 : ℕ) : ℝ) ≤ Real.log x ^ 2 := by
    have h1 : (4 ^ t - 1) / 3 ≤ 4 ^ t := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    have h2 : (((4 ^ t - 1) / 3 : ℕ) : ℝ) ≤ ((4 ^ t : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 : ((4 ^ t : ℕ) : ℝ) = ((2 : ℝ) ^ t) ^ 2 := by
      push_cast
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have h4 : ((2 : ℝ) ^ t) ^ 2 ≤ Real.log x ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hD.trans hLl) 2
    linarith
  have hcastN : (((8 * ⌊x⌋₊ + (4 ^ t - 1) / 3 : ℕ)) : ℝ) =
      8 * ((⌊x⌋₊ : ℕ) : ℝ) + (((4 ^ t - 1) / 3 : ℕ) : ℝ) := by push_cast; ring
  have hk0 : (0 : ℝ) ≤ (((4 ^ t - 1) / 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hxN : x ≤ (((8 * ⌊x⌋₊ + (4 ^ t - 1) / 3 : ℕ)) : ℝ) := by
    rw [hcastN]
    linarith
  have hlogN : Real.log x ≤ Real.log (((8 * ⌊x⌋₊ + (4 ^ t - 1) / 3 : ℕ)) : ℝ) :=
    Real.log_le_log hx0 hxN
  refine ⟨by linarith, Real.log_le_log hl0 hlogN, ?_, ?_, by omega⟩
  · rw [hcastN]
    nlinarith
  · have h1 : (100000 * Real.log x) ^ 2 ≤ 2 * x / 3 := by nlinarith
    have h2 : 100000 * Real.log x ≤ Real.sqrt (2 * x / 3) := Real.le_sqrt_of_sq_le h1
    have h3 : (2 : ℝ) ^ t ≤ Real.log x := hD.trans hLl
    linarith

theorem main_param (x : ℝ) (hx3 : 3 ≤ x) (hL : 16.2 ≤ Real.log (Real.log x)) (t h : ℕ) (y : ℝ)
    (ht : 1 ≤ t) (hy0 : 0 < y) (hy1 : y ≤ 1) (hh : 3 * 2 ^ (t - 1) ≤ 2 * h + 4)
    (hD : (2 : ℝ) ^ t ≤ Real.log (Real.log x))
    (hnum : 0.33481 * Real.log (Real.log x) ≤ (2 : ℝ) ^ t * (1 - 12.001 *
      (((y * Real.log 4 + Real.exp (-1)) * Real.exp (2.87 * y + 1 / 2) *
        Real.exp (-(1 - y) * Real.log (Real.log x)) + 12 * Real.exp (-Real.log (Real.log x))) /
          y ^ h) - 0.0001)) :
    0.408 * 0.335 * Real.sqrt x * Real.log (Real.log x) ≤
      ({n : ℕ | (n : ℝ) ≤ x ∧ Even (Nat.partitionNumber n)}.ncard : ℝ) := by
  obtain ⟨hlogN, hLN, hNs, hDs, hN2⟩ := setup_bounds x hx3 hL t hD
  have hconv := conv_bound x (by linarith) t ht
  have hWle := W_le t (by omega) (8 * ⌊x⌋₊ + (4 ^ t - 1) / 3) h hh
  have hcount := few_primes_count hy0 hy1 (8 * ⌊x⌋₊ + (4 ^ t - 1) / 3) h hN2
  have hWr : (((Finset.Ioc 0 (8 * ⌊x⌋₊ + (4 ^ t - 1) / 3)).filter
      fun m => coeff m (BN.dl ^ ((4 ^ t - 1) / 3)) ≠ 0).card : ℝ) ≤
      (((Finset.Ioc 0 (8 * ⌊x⌋₊ + (4 ^ t - 1) / 3)).filter fun n => n % 2 = 1 ∧
        (n.primeFactors.filter fun p => n.factorization p = 1).card ≤ h).card : ℝ) := by
    exact_mod_cast hWle
  have hW1 := le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hWr (pow_nonneg hy0.le h)) hlogN.le) hcount
  have hW2 := W_real_bound hy0 h _ (Real.log (Real.log x)) _ (2 * x / 3) _ _
    (Nat.cast_nonneg _) hLN hy1 hNs (Real.exp_log hlogN) hW1
  have hx0 : 0 < x := by linarith
  have hs2 : Real.sqrt (2 * x / 3) ^ 2 = 2 * x / 3 := Real.sq_sqrt (by positivity)
  have hspos : 0 < Real.sqrt (2 * x / 3) := Real.sqrt_pos.2 (by positivity)
  have hsx : Real.sqrt x ≤ 1.224745 * Real.sqrt (2 * x / 3) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, hs2]
    nlinarith
  rw [← hs2] at hW2
  exact final_real _ (Real.sqrt (2 * x / 3)) ((2 : ℝ) ^ t) (Real.log (Real.log x)) _
    (Real.sqrt x) _ hspos (by positivity) (by linarith) hconv hW2 hDs hnum hsx
    (Real.sqrt_nonneg x)

/-- The explicit lower bound without the correction factor. -/
theorem main_bound (x : ℝ) (hx3 : 3 ≤ x) (hL : 16.2 ≤ Real.log (Real.log x)) :
    0.408 * 0.335 * Real.sqrt x * Real.log (Real.log x) ≤
      ({n : ℕ | (n : ℝ) ≤ x ∧ Even (Nat.partitionNumber n)}.ncard : ℝ) := by
  by_cases h20 : Real.log (Real.log x) ≤ 20
  · exact main_param x hx3 hL 3 4 (1 / 4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num; linarith) (hnum_3a hL h20)
  push Not at h20
  by_cases h235 : Real.log (Real.log x) ≤ 23.5
  · exact main_param x hx3 hL 3 4 (1 / 4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num; linarith) (hnum_3b h20.le h235)
  push Not at h235
  by_cases h26 : Real.log (Real.log x) ≤ 26
  · exact main_param x hx3 hL 4 10 (9 / 25) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num; linarith) (hnum_4a h235.le h26)
  push Not at h26
  by_cases h34 : Real.log (Real.log x) ≤ 34
  · exact main_param x hx3 hL 4 10 (9 / 25) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num; linarith) (hnum_4b h26.le h34)
  push Not at h34
  by_cases h47 : Real.log (Real.log x) ≤ 47
  · exact main_param x hx3 hL 4 10 (9 / 25) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num; linarith) (hnum_4c h34.le h47)
  push Not at h47
  obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near (x := Real.log (Real.log x) / 47)
    (by rw [le_div_iff₀ (by norm_num)]; linarith) (by norm_num : (1 : ℝ) < 2)
  have hl1 : 47 * (2 : ℝ) ^ j ≤ Real.log (Real.log x) := by
    rw [le_div_iff₀ (by norm_num)] at hj1
    linarith
  have hl2 : Real.log (Real.log x) ≤ 47 * (2 : ℝ) ^ (j + 1) := by
    rw [div_lt_iff₀ (by norm_num)] at hj2
    linarith
  have hh : 3 * 2 ^ (j + 5 - 1) ≤ 2 * (3 * 2 ^ (j + 3) - 2) + 4 := by
    have h8 : 2 ^ (j + 5 - 1) = 2 * 2 ^ (j + 3) := by
      rw [show j + 5 - 1 = (j + 3) + 1 by omega, pow_succ]
      ring
    have h9 : 8 ≤ 2 ^ (j + 3) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (j + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hDL : (2 : ℝ) ^ (j + 5) ≤ Real.log (Real.log x) := by
    have h32 : (2 : ℝ) ^ (j + 5) = 32 * 2 ^ j := by rw [pow_add]; ring
    have hpos : (0 : ℝ) < 2 ^ j := by positivity
    linarith
  exact main_param x hx3 hL (j + 5) (3 * 2 ^ (j + 3) - 2) (1 / 2) (by omega) (by norm_num)
    (by norm_num) hh hDL (hnum_large j hl1 hl2)

end PPH2

theorem OMA.solution : OMA.R_PartitionParity_bellaiche_nicolas_even_R1_H1_R1.H2 := by
  intro x hx3 hL
  have hmain := PPH2.main_bound x hx3 hL
  have hLpos : 0 ≤ Real.log (Real.log x) := by linarith
  have hpos : 0 ≤ 0.408 * 0.335 * Real.sqrt x * Real.log (Real.log x) := by positivity
  have hlog8 : 0 ≤ Real.log (8 * x) := Real.log_nonneg (by linarith)
  have hG : 1 - 39.5 / ((1 - 0.335) *
      (Real.log (8 * x)) ^ ((1 : ℝ) - 0.335 + 0.335 * Real.log 0.335)) ≤ 1 := by
    have h1 : 0 ≤ 39.5 / ((1 - 0.335) *
        (Real.log (8 * x)) ^ ((1 : ℝ) - 0.335 + 0.335 * Real.log 0.335)) :=
      div_nonneg (by norm_num) (mul_nonneg (by norm_num) (Real.rpow_nonneg hlog8 _))
    linarith
  exact (mul_le_of_le_one_right hpos hG).trans hmain
