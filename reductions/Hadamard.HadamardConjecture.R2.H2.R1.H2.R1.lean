import OMAReductions.R_Hadamard_HadamardConjecture_R2_H2_R1
import Mathlib

-- Reduction Hadamard.HadamardConjecture.R2.H2.R1.H2.R1 of step Hadamard.HadamardConjecture.R2.H2.R1.H2

/-!
# Spence–Singer primes among the residual Goethals–Seidel primes

The step asks, for every prime `p ≥ 23` with `p ≡ 3 (mod 4)` and neither `4p - 1` nor `2p - 1` a
prime power, for four `±1` sequences on `ZMod p` whose periodic autocorrelations add up to `0` at
every nonzero lag.

Spence (1977): when `p = q^2 + q + 1` for an odd prime power `q`, the Singer difference set of
`PG(2, q)` gives two `±1` sequences `a, b` on `ZMod p` with autocorrelation sum `2` at every nonzero
lag, and for a prime `p` the quadratic character gives `c, d` with sum `-2`. Together they are
Goethals–Seidel sequences. Both constructions are taken unchanged from the merged proof
`proofs/Hadamard.HadamardConjecture.R1.H3.R1.H3.R2.H1.R1.H1.lean` (@MatthewTomas), scoped in a section.

The family meets the residual set. For example `p = 1723 = 41^2 + 41 + 1`: `6891 = 3 · 2297` and
`3445 = 5 · 13 · 53` are not prime powers. Others: `8011 = 89^2 + 89 + 1`, `10303 = 101^2 + 101 + 1`,
`30103 = 173^2 + 173 + 1` (22 such primes with `q < 3000`, by machine check).

The remaining primes split by `p mod 8`:
* `H1`: `p ≡ 3 (mod 8)`;
* `H2`: `p ≡ 7 (mod 8)`.
-/

namespace OMA.R_Hadamard_HadamardConjecture_R2_H2_R1_H2_R1

-- Adapted from proofs/Hadamard.HadamardConjecture.R1.H3.R1.H3.R2.H1.R1.H1.lean (@MatthewTomas)
section
/-!
# Spence (1977) Singer-Design Hadamard Family (`H1`)

Modular blueprint:
1. `isHadamard'_of_real_row_orth`, `quad_char_corr`, `quad_char_neg_one_mod4`, `gs_abelian`:
   standard Goethals–Seidel and quadratic-character autocorrelation utilities.
2. `spence_ab_of_prime_pow`: for an odd prime power `q = p ^ k`, constructs `{±1}` functions
   `a, b : ZMod (q ^ 2 + q + 1) → ℝ` with autocorrelation sum `2 * v` at `0` and `2` off `0`,
   via `Tr(x) = x + x ^ q + x ^ (q ^ 2)` on `K = GaloisField p (3 * k)`.
3. `spence_cd_of_prime`: for odd prime `v`, constructs `{±1}` functions `c, d : ZMod v → ℝ`
   with autocorrelation sum `2 * v` at `0` and `-2` off `0`, via `1` at `0` and `±χ` off `0`.
4. `spence_cd_of_two_v_add_one`: for odd `v` with `IsPrimePow (2 * v + 1)`, constructs `{±1}`
   functions `c, d : ZMod v → ℝ` with autocorrelation sum `2 * v` at `0` and `-2` off `0`,
   via `c(i) = 1` at `0`, `χ(ω^(2i) - 1)` off `0`, and `d(i) = χ(ω^(2i+1) - 1)`.
5. `family_H1`: plugs `(a, b, c, d)` into `gs_abelian` to obtain `Hadamard.IsHadamard'`
   at order `4 * (q ^ 2 + q + 1)`.
-/

open Matrix Polynomial
open scoped BigOperators Matrix

namespace SpenceH1

private lemma isHadamard'_of_real_row_orth {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (hcard : Fintype.card ι = n) (H : Matrix ι ι ℝ)
    (hpm : ∀ i j : ι, H i j = 1 ∨ H i j = -1)
    (hgram : H * Hᵀ = (n : ℝ) • (1 : Matrix ι ι ℝ)) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ, Hadamard.IsHadamard' M := by
  let e : Fin n ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  let M : Matrix (Fin n) (Fin n) ℝ := (H.submatrix e e)ᵀ
  refine ⟨M, ?_, ?_⟩
  · intro i j
    rcases hpm (e j) (e i) with h | h <;> simp [M, h]
  · change (H.submatrix e e) * (H.submatrix e e)ᵀ = (n : Matrix (Fin n) (Fin n) ℝ)
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hgram]
    ext i j
    simp [Matrix.one_apply, e.injective.eq_iff, Matrix.natCast_apply]

private lemma quad_char_corr {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {c : F} (hc : c ≠ 0) :
    (∑ x : F, (quadraticChar F x : ℤ) * (quadraticChar F (x + c) : ℤ)) = -1 := by
  let f : F → F := fun x => if x = 0 then 1 else 1 + c * x⁻¹
  have hf_ne : ∀ {x : F}, x ≠ 0 → f x ≠ 1 := by
    intro x hx h
    simp only [f, hx, if_false] at h
    have hmul : c * x⁻¹ = 0 := by linear_combination h
    exact (mul_ne_zero hc (inv_ne_zero hx)) hmul
  have hf_inj : Function.Injective f := by
    intro x y h
    by_cases hx : x = 0
    · by_contra hne
      have hy : y ≠ 0 := fun hy0 => hne (hx.trans hy0.symm)
      exact hf_ne hy (h.symm.trans (by simp [f, hx]))
    · by_cases hy : y = 0
      · exact (hf_ne hx (h.trans (by simp [f, hy]))).elim
      · simp only [f, hx, hy, if_false] at h
        have h1 : c * x⁻¹ = c * y⁻¹ := by linear_combination h
        have h2 : x⁻¹ = y⁻¹ := mul_left_cancel₀ hc h1
        exact inv_injective h2
  let e : F ≃ F := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hval : ∀ x : F, (quadraticChar F (e x) : ℤ) =
      (quadraticChar F x : ℤ) * (quadraticChar F (x + c) : ℤ) + if x = 0 then 1 else 0 := by
    intro x
    change quadraticChar F (f x) = _
    by_cases hx : x = 0
    · simp [f, hx]
    · simp only [f, hx, if_false, add_zero]
      rw [← map_mul]
      have hmul : x * (x + c) = (1 + c * x⁻¹) * x ^ 2 := by
        field_simp [hx]
      rw [hmul, map_mul, quadraticChar_sq_one' hx, mul_one]
  have hsum : (∑ x : F, (quadraticChar F (e x) : ℤ)) = 0 := by
    rw [e.sum_comp (fun x : F => (quadraticChar F x : ℤ))]
    exact quadraticChar_sum_zero hF
  simp_rw [hval, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hsum
  linarith

private lemma quad_char_neg_one_mod4 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) :
    (Fintype.card F % 4 = 3 → quadraticChar F (-1) = -1) ∧
    (Fintype.card F % 4 = 1 → quadraticChar F (-1) = 1) := by
  constructor
  · intro h3
    rw [quadraticChar_neg_one hF]
    exact ZMod.χ₄_nat_three_mod_four h3
  · intro h1
    rw [quadraticChar_neg_one hF]
    exact ZMod.χ₄_nat_one_mod_four h1

private lemma gs_abelian {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}
    (hcardG : Fintype.card G = n) (seq : Fin 4 → G → ℝ)
    (hpm : ∀ j : Fin 4, ∀ g : G, seq j g = 1 ∨ seq j g = -1)
    (hauto : ∀ d : G, (∑ j : Fin 4, ∑ g : G, seq j g * seq j (g + d)) =
      if d = 0 then (4 * (n : ℝ)) else 0) :
    ∃ M : Matrix (Fin (4 * n)) (Fin (4 * n)) ℝ, Hadamard.IsHadamard' M := by
  let circ : (G → ℝ) → Matrix G G ℝ := fun x => Matrix.of fun i j => x (j - i)
  let R : Matrix G G ℝ := Matrix.of fun i j => if i + j = 0 then 1 else 0
  have hneg_pm : ∀ {x : ℝ}, (x = 1 ∨ x = -1) → (-x = 1 ∨ -x = -1) := by
    intro x hx; rcases hx with rfl | rfl <;> [right; left] <;> norm_num
  have hcirc_T : ∀ x : G → ℝ, (circ x)ᵀ = circ (fun t => x (-t)) := by
    intro x; ext i j; simp [circ, neg_sub]
  have hcirc_neg_T : ∀ x : G → ℝ, (circ (fun t => x (-t)))ᵀ = circ x := by
    intro x; rw [← hcirc_T x, Matrix.transpose_transpose]
  have hcirc_comm : ∀ x y : G → ℝ, circ x * circ y = circ y * circ x := by
    intro x y; ext i j
    simp only [Matrix.mul_apply, circ, Matrix.of_apply]
    let e : G ≃ G :=
      { toFun := fun k => i + j - k
        invFun := fun k => i + j - k
        left_inv := fun k => by dsimp; abel
        right_inv := fun k => by dsimp; abel }
    refine Fintype.sum_equiv e _ _ fun k => ?_
    have h1 : e k - i = j - k := by change (i + j - k) - i = j - k; abel
    have h2 : j - e k = k - i := by change j - (i + j - k) = k - i; abel
    rw [h1, h2, mul_comm]
  have hcirc_T_mul : ∀ x : G → ℝ, circ (fun t => x (-t)) * circ x = circ x * (circ x)ᵀ := by
    intro x; rw [hcirc_comm (fun t => x (-t)) x, ← hcirc_T x]
  have hRT : Rᵀ = R := by
    ext i j; simp [R, add_comm]
  have hmul_R : ∀ (M : Matrix G G ℝ) (i j : G), (M * R) i j = M i (-j) := by
    intro M i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (-j)]
    · simp [R]
    · intro k _ hk
      have hne : k + j ≠ 0 := fun h => hk (by
        calc k = (k + j) - j := by abel
          _ = 0 - j := by rw [h]
          _ = -j := zero_sub j)
      simp [R, hne]
    · intro h; exact absurd (Finset.mem_univ (-j)) h
  have hR_mul : ∀ (M : Matrix G G ℝ) (i j : G), (R * M) i j = M (-i) j := by
    intro M i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (-i)]
    · simp [R]
    · intro k _ hk
      have hne : i + k ≠ 0 := fun h => hk (by
        calc k = (i + k) - i := by abel
          _ = 0 - i := by rw [h]
          _ = -i := zero_sub i)
      simp [R, hne]
    · intro h; exact absurd (Finset.mem_univ (-i)) h
  have hRR : R * R = 1 := by
    ext i j
    rw [hR_mul, Matrix.one_apply]
    simp only [R, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : -i + j ≠ 0 := fun h => hij (by
        calc i = i + (-i + j) := by rw [h, add_zero]
          _ = j := by abel)
      rw [if_neg hne, if_neg hij]
  have hR_circ_R : ∀ x : G → ℝ, R * circ x * R = (circ x)ᵀ := by
    intro x; ext i j
    rw [hmul_R, hR_mul]
    simp only [Matrix.transpose_apply, circ, Matrix.of_apply]
    congr 1; abel
  have hcirc_R_T : ∀ x : G → ℝ, (circ x * R)ᵀ = circ x * R := by
    intro x
    rw [Matrix.transpose_mul, hRT, ← hR_circ_R x, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hRR, Matrix.one_mul]
  have hcirc_R_mul : ∀ x y : G → ℝ, (circ x * R) * (circ y * R) = circ x * (circ y)ᵀ := by
    intro x y
    calc (circ x * R) * (circ y * R)
        = circ x * (R * circ y * R) := by simp only [Matrix.mul_assoc]
      _ = circ x * (circ y)ᵀ := by rw [hR_circ_R]
  have hcirc_R_mul_T : ∀ x y : G → ℝ, (circ x * R) * (circ y)ᵀ = circ y * (circ x * R) := by
    intro x y
    calc (circ x * R) * (circ y)ᵀ
        = (circ x * R) * (R * circ y * R) := by rw [hR_circ_R]
      _ = circ x * (R * R) * circ y * R := by simp only [Matrix.mul_assoc]
      _ = (circ x * circ y) * R := by rw [hRR, Matrix.mul_one]
      _ = (circ y * circ x) * R := by rw [hcirc_comm]
      _ = circ y * (circ x * R) := by rw [Matrix.mul_assoc]
  have hcirc_mul_T_apply : ∀ (x : G → ℝ) (i j : G),
      (circ x * (circ x)ᵀ) i j = ∑ t : G, x t * x (t + (i - j)) := by
    intro x i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, circ, Matrix.of_apply]
    let e : G ≃ G :=
      { toFun := fun k => k - i
        invFun := fun t => t + i
        left_inv := fun k => by dsimp; abel
        right_inv := fun t => by dsimp; abel }
    refine Fintype.sum_equiv e _ _ fun k => ?_
    have h1 : e k + (i - j) = k - j := by change (k - i) + (i - j) = k - j; abel
    rw [h1]; rfl
  let a := seq 0
  let b := seq 1
  let c := seq 2
  let d := seq 3
  let block : Fin 4 → Fin 4 → Matrix G G ℝ := fun r s =>
    match r, s with
    | 0, 0 => circ a
    | 0, 1 => circ b * R
    | 0, 2 => circ c * R
    | 0, 3 => circ d * R
    | 1, 0 => -(circ b * R)
    | 1, 1 => circ a
    | 1, 2 => -(circ (fun t => d (-t)) * R)
    | 1, 3 => circ (fun t => c (-t)) * R
    | 2, 0 => -(circ c * R)
    | 2, 1 => circ (fun t => d (-t)) * R
    | 2, 2 => circ a
    | 2, 3 => -(circ (fun t => b (-t)) * R)
    | 3, 0 => -(circ d * R)
    | 3, 1 => -(circ (fun t => c (-t)) * R)
    | 3, 2 => circ (fun t => b (-t)) * R
    | 3, 3 => circ a
  let H : Matrix (Fin 4 × G) (Fin 4 × G) ℝ := Matrix.of fun p q => block p.1 q.1 p.2 q.2
  have hcard : Fintype.card (Fin 4 × G) = 4 * n := by
    simp [Fintype.card_prod, hcardG]
  refine isHadamard'_of_real_row_orth hcard H ?_ ?_
  · rintro ⟨r, i⟩ ⟨s, j⟩
    simp only [H, Matrix.of_apply]
    fin_cases r <;> fin_cases s <;>
      simp only [block, Matrix.neg_apply, hmul_R, circ, Matrix.of_apply]
    · exact hpm 0 _
    · exact hpm 1 _
    · exact hpm 2 _
    · exact hpm 3 _
    · exact hneg_pm (hpm 1 _)
    · exact hpm 0 _
    · exact hneg_pm (hpm 3 _)
    · exact hpm 2 _
    · exact hneg_pm (hpm 2 _)
    · exact hpm 3 _
    · exact hpm 0 _
    · exact hneg_pm (hpm 1 _)
    · exact hneg_pm (hpm 3 _)
    · exact hneg_pm (hpm 2 _)
    · exact hpm 1 _
    · exact hpm 0 _
  · have hsum_block : ∀ r s : Fin 4,
        block r 0 * (block s 0)ᵀ + block r 1 * (block s 1)ᵀ +
        block r 2 * (block s 2)ᵀ + block r 3 * (block s 3)ᵀ =
          if r = s then
            circ a * (circ a)ᵀ + circ b * (circ b)ᵀ +
            circ c * (circ c)ᵀ + circ d * (circ d)ᵀ
          else 0 := by
      intro r s
      fin_cases r <;> fin_cases s <;>
        simp only [block, Matrix.transpose_neg, neg_mul, mul_neg, neg_neg,
          hcirc_R_T, hcirc_R_mul, hcirc_R_mul_T, hcirc_neg_T, hcirc_T_mul]
      · rfl
      · rw [if_neg (by decide), hcirc_comm c d]; abel
      · rw [if_neg (by decide), hcirc_comm b d]; abel
      · rw [if_neg (by decide), hcirc_comm b c]; abel
      · rw [if_neg (by decide), hcirc_T c, hcirc_T d,
          hcirc_comm (fun t => d (-t)) (fun t => c (-t))]; abel
      · rw [if_pos trivial]; abel
      · rw [if_neg (by decide), hcirc_T c, hcirc_comm b (fun t => c (-t))]; abel
      · rw [if_neg (by decide), hcirc_T d, hcirc_comm b (fun t => d (-t))]; abel
      · rw [if_neg (by decide), hcirc_T b, hcirc_T d,
          hcirc_comm (fun t => d (-t)) (fun t => b (-t))]; abel
      · rw [if_neg (by decide), hcirc_T b, hcirc_comm c (fun t => b (-t))]; abel
      · rw [if_pos trivial]; abel
      · rw [if_neg (by decide), hcirc_T d, hcirc_comm c (fun t => d (-t))]; abel
      · rw [if_neg (by decide), hcirc_T b, hcirc_T c,
          hcirc_comm (fun t => c (-t)) (fun t => b (-t))]; abel
      · rw [if_neg (by decide), hcirc_T b, hcirc_comm d (fun t => b (-t))]; abel
      · rw [if_neg (by decide), hcirc_T c, hcirc_comm d (fun t => c (-t))]; abel
      · rw [if_pos trivial]; abel
    ext ⟨r, i⟩ ⟨s, j⟩
    have hmul_eq : (H * Hᵀ) (r, i) (s, j) =
        (block r 0 * (block s 0)ᵀ + block r 1 * (block s 1)ᵀ +
         block r 2 * (block s 2)ᵀ + block r 3 * (block s 3)ᵀ) i j := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_four]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, H, Matrix.of_apply]
    rw [hmul_eq, hsum_block r s]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hrs : r = s
    · subst hrs
      rw [if_pos rfl]
      simp only [Matrix.add_apply, hcirc_mul_T_apply]
      have htot := hauto (i - j)
      rw [Fin.sum_univ_four] at htot
      change (∑ t : G, seq 0 t * seq 0 (t + (i - j))) +
        (∑ t : G, seq 1 t * seq 1 (t + (i - j))) +
        (∑ t : G, seq 2 t * seq 2 (t + (i - j))) +
        (∑ t : G, seq 3 t * seq 3 (t + (i - j))) = _
      rw [htot]
      by_cases hij : i = j
      · subst hij; simp
      · have hsub : i - j ≠ 0 := sub_ne_zero.mpr hij
        have hpair : (r, i) ≠ (r, j) := fun h => hij (Prod.mk.inj h).2
        rw [if_neg hsub, if_neg hpair, mul_zero]
    · have hpair : (r, i) ≠ (s, j) := fun h => hrs (Prod.mk.inj h).1
      rw [if_neg hrs, if_neg hpair, Matrix.zero_apply, mul_zero]

/- ## Section 2: Spence Singer-Design Pair `(a, b)` over `GF(q^3)` -/

set_option maxHeartbeats 1000000 in
private lemma spence_ab_of_prime_pow {q : ℕ} (hq : IsPrimePow q) (hq_odd : Odd q)
    [NeZero (q ^ 2 + q + 1)] :
    ∃ a b : ZMod (q ^ 2 + q + 1) → ℝ,
      (∀ x, a x = 1 ∨ a x = -1) ∧
      (∀ x, b x = 1 ∨ b x = -1) ∧
      (∀ h : ZMod (q ^ 2 + q + 1),
        (∑ x : ZMod (q ^ 2 + q + 1), (a x * a (x + h) + b x * b (x + h))) =
        if h = 0 then (2 * ((q ^ 2 + q + 1 : ℕ) : ℝ)) else 2) := by
  classical
  let v := q ^ 2 + q + 1
  change ∃ a b : ZMod v → ℝ,
      (∀ x, a x = 1 ∨ a x = -1) ∧
      (∀ x, b x = 1 ∨ b x = -1) ∧
      (∀ h : ZMod v, (∑ x : ZMod v, (a x * a (x + h) + b x * b (x + h))) =
        if h = 0 then (2 * (v : ℝ)) else 2)
  obtain ⟨p, k, hp, hk, hq_eq⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩
  have h3k : 3 * k ≠ 0 := by omega
  let K := GaloisField p (3 * k)
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = q ^ 3 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p (3 * k) h3k, ← hq_eq]
    ring
  have hq_ge : 3 ≤ q := by
    rcases hq_odd with ⟨t, ht⟩
    have hq_gt1 : 1 < q := hq.one_lt
    omega
  have hv_pos : 0 < v := by positivity
  have hv_odd : Odd v := by
    rcases hq_odd with ⟨t, rfl⟩
    refine ⟨2 * t ^ 2 + 3 * t + 1, ?_⟩
    dsimp [v]; ring
  have : NeZero v := ⟨hv_pos.ne'⟩
  have hcardK_units : Fintype.card Kˣ = (q - 1) * v := by
    rw [Fintype.card_units, hcardK]
    have : q ^ 3 = (q - 1) * (q ^ 2 + q + 1) + 1 := by
      zify [show 1 ≤ q by omega]; ring
    dsimp [v]; omega
  -- Frobenius x ↦ x ^ q is a field automorphism of K with order dividing 3
  have hcharK : ringChar K = p := by
    have := Algebra.ringChar_eq (ZMod p) K
    rw [ZMod.ringChar_zmod_n] at this
    exact this.symm
  have hchar_p : CharP K p := ringChar.of_eq hcharK
  have hadd_pow_q : ∀ x y : K, (x + y) ^ q = x ^ q + y ^ q := by
    intro x y
    rw [← hq_eq]
    exact add_pow_char_pow x y p k
  have hneg_pow_q : ∀ x : K, (-x) ^ q = -(x ^ q) := by
    intro x
    rw [hq_odd.neg_pow]
  -- Fixed subfield F = {x : K | x ^ q = x}
  let F : Subfield K :=
    { carrier := {x : K | x ^ q = x}
      mul_mem' := fun {x y} hx hy => by simp only [Set.mem_ofPred_eq] at *; rw [mul_pow, hx, hy]
      one_mem' := by simp
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq] at *
        rw [hadd_pow_q, hx, hy]
      zero_mem' := by simp [show q ≠ 0 by omega]
      neg_mem' := fun {x} hx => by
        simp only [Set.mem_ofPred_eq] at *
        rw [hneg_pow_q, hx]
      inv_mem' := fun {x} hx => by
        simp only [Set.mem_ofPred_eq] at *
        rw [inv_pow, hx] }
  let _ : Fintype F := Fintype.ofFinite F
  have hK_pow_q3 : ∀ x : K, x ^ (q ^ 3) = x := by
    intro x
    simpa [hcardK] using FiniteField.pow_card x
  -- Trace Tr : K → F, x ↦ x + x^q + x^(q^2)
  have hTr_mem : ∀ x : K, x + x ^ q + x ^ (q ^ 2) ∈ F := by
    intro x
    change (x + x ^ q + x ^ (q ^ 2)) ^ q = x + x ^ q + x ^ (q ^ 2)
    rw [hadd_pow_q, hadd_pow_q, ← pow_mul, ← pow_mul]
    have h1 : q * q = q ^ 2 := by ring
    have h2 : q ^ 2 * q = q ^ 3 := by ring
    rw [h1, h2, hK_pow_q3]
    ring
  let Tr : K → F := fun x => ⟨x + x ^ q + x ^ (q ^ 2), hTr_mem x⟩
  have hTr_add : ∀ x y : K, Tr (x + y) = Tr x + Tr y := by
    intro x y
    ext
    simp only [Tr, Subfield.coe_add]
    have hq2 : (x + y) ^ (q ^ 2) = x ^ (q ^ 2) + y ^ (q ^ 2) := by
      have : q ^ 2 = p ^ (2 * k) := by rw [← hq_eq]; ring
      rw [this]; exact add_pow_char_pow x y p (2 * k)
    rw [hadd_pow_q, hq2]; ring
  have hTr_smul : ∀ (a : F) (x : K), Tr ((a : K) * x) = a * Tr x := by
    intro a x
    ext
    have ha : (a : K) ^ q = a := a.2
    have ha2 : (a : K) ^ (q ^ 2) = a := by
      rw [pow_two, pow_mul, ha, ha]
    simp only [Tr, Subfield.coe_mul]
    rw [mul_pow, mul_pow, ha, ha2]; ring
  -- Tr is nonzero (a degree q^2 polynomial has at most q^2 < q^3 roots)
  have hTr_ne_zero : ∃ x : K, Tr x ≠ 0 := by
    by_contra hall
    push Not at hall
    let P : K[X] := X + X ^ q + X ^ (q ^ 2)
    have hdeg : P.natDegree = q ^ 2 := by
      have h1 : (X + X ^ q : K[X]).natDegree < (X ^ (q ^ 2) : K[X]).natDegree := by
        rw [Polynomial.natDegree_X_pow]
        have hlt1 : (X : K[X]).natDegree < q ^ 2 := by
          rw [Polynomial.natDegree_X]; nlinarith
        have hlt2 : (X ^ q : K[X]).natDegree < q ^ 2 := by
          rw [Polynomial.natDegree_X_pow]; nlinarith
        exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt hlt1 hlt2)
      rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
    have hP_ne : P ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hdeg
      nlinarith
    have hroots : ∀ x : K, x ∈ P.roots := by
      intro x
      rw [Polynomial.mem_roots hP_ne]
      have hx := congrArg Subtype.val (hall x)
      simpa [P, Tr] using hx
    have hcard_le : Fintype.card K ≤ P.roots.card := by
      calc Fintype.card K = (Finset.univ : Finset K).card := rfl
        _ ≤ P.roots.toFinset.card :=
            Finset.card_le_card (fun x _ => Multiset.mem_toFinset.mpr (hroots x))
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
    have hcard_roots : P.roots.card ≤ q ^ 2 := by
      rw [← hdeg]; exact Polynomial.card_roots' P
    rw [hcardK] at hcard_le
    nlinarith
  -- Cyclic generator g of Kˣ
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord_g : orderOf g = (q - 1) * v := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcardK_units]
  -- Elements of Fˣ are exactly powers of g ^ v
  have hgv_mem : ((g ^ v : Kˣ) : K) ∈ F := by
    change ((g ^ v : Kˣ) : K) ^ q = ((g ^ v : Kˣ) : K)
    have h1 : (g ^ v) ^ (q - 1) = 1 := by
      rw [← pow_mul, mul_comm v (q - 1), ← hord_g, pow_orderOf_eq_one]
    have h2 : (g ^ v) ^ q = g ^ v := by
      have : q = (q - 1) + 1 := by omega
      conv_lhs => rw [this, pow_add, pow_one, h1, one_mul]
    exact congrArg Units.val h2
  let gvF : Fˣ := Units.mk0 ⟨((g ^ v : Kˣ) : K), hgv_mem⟩ (by
    intro h0
    have := congrArg Subtype.val h0
    exact (g ^ v).ne_zero this)
  have hF_card : Fintype.card F = q := by
    -- Every nonzero x ∈ F satisfies x ^ (q - 1) = 1, hence is a power of g ^ v
    have hbi : Function.Bijective (fun j : Option (Fin (q - 1)) =>
        match j with
        | none => (0 : F)
        | some i => ((gvF ^ i.val : Fˣ) : F)) := by
      constructor
      · intro a b hab
        cases a with
        | none =>
          cases b with
          | none => rfl
          | some j => exact absurd hab.symm (gvF ^ j.val).ne_zero
        | some i =>
          cases b with
          | none => exact absurd hab (gvF ^ i.val).ne_zero
          | some j =>
            congr 1
            have hKeq : (g ^ (v * i.val) : Kˣ) = g ^ (v * j.val) := by
              apply Units.ext
              have := congrArg Subtype.val hab
              simpa [gvF, pow_mul] using this
            have hmod : v * i.val ≡ v * j.val [MOD orderOf g] :=
              pow_eq_pow_iff_modEq.mp hKeq
            rw [hord_g, Nat.ModEq] at hmod
            have hi : v * i.val < (q - 1) * v := by
              rw [mul_comm (q - 1) v]; exact Nat.mul_lt_mul_of_pos_left i.2 hv_pos
            have hj : v * j.val < (q - 1) * v := by
              rw [mul_comm (q - 1) v]; exact Nat.mul_lt_mul_of_pos_left j.2 hv_pos
            rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod
            exact Fin.ext (Nat.eq_of_mul_eq_mul_left hv_pos hmod)
      · intro x
        by_cases hx : x = 0
        · exact ⟨none, hx.symm⟩
        · have hxK : (x : K) ≠ 0 := fun h => hx (Subtype.ext h)
          let u : Kˣ := Units.mk0 (x : K) hxK
          obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
          -- Replace m by m % orderOf g
          have huq : u ^ (q - 1) = 1 := by
            apply Units.ext
            have hxpow : (x : K) ^ q = x := x.2
            have h1 : (x : K) ^ (q - 1) * (x : K) = 1 * (x : K) := by
              rw [← pow_succ, show q - 1 + 1 = q by omega, hxpow, one_mul]
            exact mul_right_cancel₀ hxK h1
          -- Work in ZMod (orderOf g): use nat representative r < orderOf g
          obtain ⟨r, hr_lt, hr_eq⟩ : ∃ r : ℕ, r < orderOf g ∧ g ^ r = u := by
            let r := (m % (orderOf g : ℤ)).toNat
            have hpos : (0 : ℤ) < orderOf g := by
              rw [hord_g]; exact_mod_cast Nat.mul_pos (by omega : 0 < q - 1) hv_pos
            have hr_nonneg : 0 ≤ m % (orderOf g : ℤ) := Int.emod_nonneg m hpos.ne'
            have hr_lt_int : m % (orderOf g : ℤ) < orderOf g := Int.emod_lt_of_pos m hpos
            refine ⟨r, by omega, ?_⟩
            have hcast : (r : ℤ) = m % (orderOf g : ℤ) := Int.toNat_of_nonneg hr_nonneg
            rw [← zpow_natCast, hcast, zpow_mod_orderOf, hm]
          have hpow1 : g ^ (r * (q - 1)) = 1 := by
            rw [pow_mul, hr_eq, huq]
          have hdvd : (q - 1) * v ∣ r * (q - 1) := by
            rw [← hord_g]; exact orderOf_dvd_of_pow_eq_one hpow1
          have hv_dvd : v ∣ r := by
            rw [mul_comm r (q - 1)] at hdvd
            exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < q - 1) hdvd
          obtain ⟨j, rfl⟩ := hv_dvd
          have hj_lt : j < q - 1 := by
            rw [hord_g, mul_comm (q - 1) v] at hr_lt
            exact Nat.lt_of_mul_lt_mul_left hr_lt
          refine ⟨some ⟨j, hj_lt⟩, ?_⟩
          ext
          have := congrArg Units.val hr_eq
          simpa [gvF, pow_mul, u] using this
    have hcard_opt := Fintype.card_of_bijective hbi
    simp [Fintype.card_option, Fintype.card_fin] at hcard_opt
    omega
  have hF_char2 : ringChar F ≠ 2 := by
    intro h2
    have heven := (FiniteField.even_card_iff_char_two (F := F)).mp h2
    rw [hF_card] at heven
    rcases hq_odd with ⟨t, ht⟩
    omega
  -- gvF generates Fˣ, so quadraticChar F gvF = -1
  have hchi_gv : (quadraticChar F (gvF : F) : ℤ) = -1 := by
    have hnot_sq : ¬ IsSquare (gvF : F) := by
      rintro ⟨y, hy⟩
      have hy0 : y ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hy; exact gvF.ne_zero hy
      have hcard_Fu : Fintype.card Fˣ = q - 1 := by
        rw [Fintype.card_units, hF_card]
      let yu : Fˣ := Units.mk0 y hy0
      have hpow_half : (gvF : Fˣ) ^ ((q - 1) / 2) = 1 := by
        have hsq : gvF = yu ^ 2 := by
          apply Units.ext; simpa [yu, sq] using hy
        rw [hsq, ← pow_mul]
        have h2 : 2 * ((q - 1) / 2) = q - 1 := by
          rcases hq_odd with ⟨t, ht⟩; omega
        rw [h2, ← hcard_Fu, pow_card_eq_one]
      have hKpow : (g ^ (v * ((q - 1) / 2)) : Kˣ) = 1 := by
        apply Units.ext
        have := congrArg (fun u : Fˣ => ((u : F) : K)) hpow_half
        simpa [gvF, pow_mul] using this
      have hdvd : (q - 1) * v ∣ v * ((q - 1) / 2) := by
        rw [← hord_g]; exact orderOf_dvd_of_pow_eq_one hKpow
      have hle : (q - 1) * v ≤ v * ((q - 1) / 2) :=
        Nat.le_of_dvd (by
          have : 0 < (q - 1) / 2 := by omega
          positivity) hdvd
      have hle' : q - 1 ≤ (q - 1) / 2 :=
        Nat.le_of_mul_le_mul_right (by simpa [mul_comm] using hle) hv_pos
      omega
    rw [quadraticChar_apply]; simp [quadraticCharFun, gvF.ne_zero, hnot_sq]
  -- Define w and n_ind on ZMod v
  let w : ZMod v → ℤ := fun x => (-1 : ℤ) ^ x.val * quadraticChar F (Tr ((g ^ x.val : Kˣ) : K))
  let nind : ZMod v → ℤ := fun x => if Tr ((g ^ x.val : Kˣ) : K) = 0 then 1 else 0
  -- Periodicity of w and nind for arbitrary natural exponent m
  have hw_nat : ∀ m : ℕ, (-1 : ℤ) ^ m * quadraticChar F (Tr ((g ^ m : Kˣ) : K)) = w (m : ZMod v) := by
    intro m
    have hdiv : m = v * (m / v) + m % v := (Nat.div_add_mod m v).symm
    have hval : (m : ZMod v).val = m % v := ZMod.val_natCast v m
    dsimp only [w]
    rw [hval]
    have hgdiv : ((g ^ m : Kˣ) : K) = ((g ^ v : Kˣ) : K) ^ (m / v) * ((g ^ (m % v) : Kˣ) : K) := by
      conv_lhs => rw [hdiv, pow_add, pow_mul]
      simp
    have hmdiv : (-1 : ℤ) ^ m = (-1 : ℤ) ^ (m / v) * (-1 : ℤ) ^ (m % v) := by
      conv_lhs => rw [hdiv, pow_add, pow_mul, hv_odd.neg_one_pow]
    rw [hgdiv, hmdiv]
    have hTr_pow : Tr (((g ^ v : Kˣ) : K) ^ (m / v) * ((g ^ (m % v) : Kˣ) : K)) =
        (gvF : F) ^ (m / v) * Tr ((g ^ (m % v) : Kˣ) : K) := by
      have h1 : (((gvF : F) ^ (m / v) : F) : K) = ((g ^ v : Kˣ) : K) ^ (m / v) := by
        simp [gvF]
      rw [← h1, hTr_smul]
    rw [hTr_pow, map_mul, map_pow, hchi_gv]
    have hsq : ((-1 : ℤ) ^ (m / v)) * ((-1 : ℤ) ^ (m / v)) = 1 := by
      rw [← mul_pow]; norm_num
    calc ((-1 : ℤ) ^ (m / v) * (-1 : ℤ) ^ (m % v)) *
          ((-1 : ℤ) ^ (m / v) * quadraticChar F (Tr ((g ^ (m % v) : Kˣ) : K)))
        = (((-1 : ℤ) ^ (m / v)) * ((-1 : ℤ) ^ (m / v))) *
          ((-1 : ℤ) ^ (m % v) * quadraticChar F (Tr ((g ^ (m % v) : Kˣ) : K))) := by ring
      _ = (-1 : ℤ) ^ (m % v) * quadraticChar F (Tr ((g ^ (m % v) : Kˣ) : K)) := by
          rw [hsq, one_mul]
  have hnind_nat : ∀ m : ℕ, (if Tr ((g ^ m : Kˣ) : K) = 0 then (1 : ℤ) else 0) = nind (m : ZMod v) := by
    intro m
    have hdiv : m = v * (m / v) + m % v := (Nat.div_add_mod m v).symm
    have hval : (m : ZMod v).val = m % v := ZMod.val_natCast v m
    dsimp only [nind]
    rw [hval]
    have hgdiv : ((g ^ m : Kˣ) : K) = ((g ^ v : Kˣ) : K) ^ (m / v) * ((g ^ (m % v) : Kˣ) : K) := by
      conv_lhs => rw [hdiv, pow_add, pow_mul]
      simp
    rw [hgdiv]
    have hTr_pow : Tr (((g ^ v : Kˣ) : K) ^ (m / v) * ((g ^ (m % v) : Kˣ) : K)) =
        (gvF : F) ^ (m / v) * Tr ((g ^ (m % v) : Kˣ) : K) := by
      have h1 : (((gvF : F) ^ (m / v) : F) : K) = ((g ^ v : Kˣ) : K) ^ (m / v) := by
        simp [gvF]
      rw [← h1, hTr_smul]
    rw [hTr_pow]
    have hne : (gvF : F) ^ (m / v) ≠ 0 := pow_ne_zero _ gvF.ne_zero
    simp [mul_eq_zero, hne]
  -- Parameterization of Kˣ by Fin (q - 1) × ZMod v
  let param : Fin (q - 1) × ZMod v → Kˣ := fun p => (g ^ v) ^ p.1.val * g ^ p.2.val
  have hparam_bij : Function.Bijective param := by
    refine (Fintype.bijective_iff_injective_and_card param).mpr ⟨?_, ?_⟩
    · rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ heq
      have heq' : g ^ (v * i₁.val + x₁.val) = g ^ (v * i₂.val + x₂.val) := by
        simpa [param, pow_add, pow_mul] using heq
      have hmod : v * i₁.val + x₁.val ≡ v * i₂.val + x₂.val [MOD orderOf g] :=
        pow_eq_pow_iff_modEq.mp heq'
      rw [hord_g, Nat.ModEq] at hmod
      have hlt1 : v * i₁.val + x₁.val < (q - 1) * v := by
        have hx1 := x₁.val_lt
        have hi1 := i₁.2
        nlinarith
      have hlt2 : v * i₂.val + x₂.val < (q - 1) * v := by
        have hx2 := x₂.val_lt
        have hi2 := i₂.2
        nlinarith
      rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
      have hx_eq : x₁.val = x₂.val := by
        have := congrArg (· % v) hmod
        rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt x₁.val_lt,
          Nat.mod_eq_of_lt x₂.val_lt] at this
        exact this
      have hi_eq : i₁.val = i₂.val := by
        have : v * i₁.val = v * i₂.val := by omega
        exact Nat.eq_of_mul_eq_mul_left hv_pos this
      exact Prod.ext (Fin.ext hi_eq) (ZMod.val_injective v hx_eq)
    · simp [Fintype.card_prod, Fintype.card_fin, ZMod.card, hcardK_units]
  let eParam : Fin (q - 1) × ZMod v ≃ Kˣ := Equiv.ofBijective param hparam_bij
  -- For h ≠ 0, T_h : K → F × F, y ↦ (Tr y, Tr (g ^ h.val * y)) is surjective with fiber size q
  have hfiber : ∀ h : ZMod v, h ≠ 0 →
      ∀ ab : F × F, (Finset.univ.filter (fun y : K =>
        (Tr y, Tr (((g ^ h.val : Kˣ) : K) * y)) = ab)).card = q := by
    intro h hh
    let gh : K := ((g ^ h.val : Kˣ) : K)
    have hgh_not_F : gh ∉ F := by
      intro hmem
      have hpow1 : (g ^ h.val) ^ (q - 1) = 1 := by
        apply Units.ext
        have h1 : gh ^ q = gh := hmem
        have h2 : gh ^ (q - 1) * gh = 1 * gh := by
          rw [← pow_succ, show q - 1 + 1 = q by omega, h1, one_mul]
        exact mul_right_cancel₀ (g ^ h.val).ne_zero h2
      have hdvd : (q - 1) * v ∣ h.val * (q - 1) := by
        rw [← hord_g]; exact orderOf_dvd_of_pow_eq_one (by rw [← pow_mul] at hpow1; exact hpow1)
      have hvd : v ∣ h.val := by
        rw [mul_comm h.val (q - 1)] at hdvd
        exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < q - 1) hdvd
      have h0 : h.val = 0 := Nat.eq_zero_of_dvd_of_lt hvd h.val_lt
      exact hh (ZMod.val_injective v (by simpa using h0))
    let T : K →+ F × F :=
      { toFun := fun y => (Tr y, Tr (gh * y))
        map_zero' := by
          ext <;> simp [Tr, show q ≠ 0 by omega]
        map_add' := fun x y => by
          ext
          · exact congrArg Subtype.val (hTr_add x y)
          · rw [mul_add]; exact congrArg Subtype.val (hTr_add (gh * x) (gh * y)) }
    have hT_smul : ∀ (a : F) (y : K), T ((a : K) * y) = (a * (T y).1, a * (T y).2) := by
      intro a y
      apply Prod.ext
      · exact hTr_smul a y
      · change Tr (gh * ((a : K) * y)) = a * Tr (gh * y)
        rw [show gh * ((a : K) * y) = (a : K) * (gh * y) by ring, hTr_smul]
    have hT_surj : Function.Surjective T := by
      -- First show no nonzero (c, d) ∈ F × F satisfies ∀ y, c * Tr y + d * Tr (gh * y) = 0
      have hno_ann : ∀ c d : F, (c ≠ 0 ∨ d ≠ 0) → ∃ y : K, c * Tr y + d * Tr (gh * y) ≠ 0 := by
        intro c d hcd
        have hcd_ne : (c : K) + (d : K) * gh ≠ 0 := by
          intro h0
          by_cases hd0 : d = 0
          · have hc0 : c = 0 := Subtype.ext (by simpa [hd0] using h0)
            rcases hcd with hc | hd
            · exact hc hc0
            · exact hd hd0
          · have hdK : (d : K) ≠ 0 := fun h => hd0 (Subtype.ext h)
            have hgh_eq : gh = -((c : K) * (d : K)⁻¹) := by
              have h1 : (d : K) * gh = -(c : K) := by linear_combination h0
              calc gh = (d : K)⁻¹ * ((d : K) * gh) := by rw [← mul_assoc, inv_mul_cancel₀ hdK, one_mul]
                _ = (d : K)⁻¹ * (-(c : K)) := by rw [h1]
                _ = -((c : K) * (d : K)⁻¹) := by ring
            apply hgh_not_F
            rw [hgh_eq]
            exact F.neg_mem (F.mul_mem c.2 (F.inv_mem d.2))
        obtain ⟨x0, hx0⟩ := hTr_ne_zero
        refine ⟨((c : K) + (d : K) * gh)⁻¹ * x0, ?_⟩
        have hTr_eq : c * Tr (((c : K) + (d : K) * gh)⁻¹ * x0) +
            d * Tr (gh * (((c : K) + (d : K) * gh)⁻¹ * x0)) =
            Tr (((c : K) + (d : K) * gh) * (((c : K) + (d : K) * gh)⁻¹ * x0)) := by
          rw [add_mul, hTr_add, hTr_smul, mul_assoc, hTr_smul]
        rw [hTr_eq, ← mul_assoc, mul_inv_cancel₀ hcd_ne, one_mul]
        exact hx0
      -- Pick y₁ with T y₁ ≠ 0, and y₂ linearly independent of T y₁ in F × F
      obtain ⟨y₁, hy₁⟩ := hno_ann 1 0 (Or.inl one_ne_zero)
      have hTy₁_ne : T y₁ ≠ 0 := by
        intro h0; apply hy₁; simp [show Tr y₁ = 0 from congrArg Prod.fst h0]
      obtain ⟨y₂, hy₂⟩ := hno_ann (-(T y₁).2) (T y₁).1 (by
        by_contra h
        push Not at h
        apply hTy₁_ne
        exact Prod.ext h.2 (neg_eq_zero.mp h.1))
      let a₁ := (T y₁).1; let b₁ := (T y₁).2
      let a₂ := (T y₂).1; let b₂ := (T y₂).2
      have hdet : a₁ * b₂ - b₁ * a₂ ≠ 0 := by
        have : -(T y₁).2 * Tr y₂ + (T y₁).1 * Tr (gh * y₂) = a₁ * b₂ - b₁ * a₂ := by
          dsimp [a₁, b₁, a₂, b₂, T]; ring
        rwa [← this]
      intro ⟨u, v'⟩
      let s : F := (u * b₂ - v' * a₂) * (a₁ * b₂ - b₁ * a₂)⁻¹
      let t : F := (a₁ * v' - b₁ * u) * (a₁ * b₂ - b₁ * a₂)⁻¹
      refine ⟨(s : K) * y₁ + (t : K) * y₂, ?_⟩
      rw [map_add, hT_smul, hT_smul]
      apply Prod.ext
      · change s * a₁ + t * a₂ = u
        dsimp [s, t]
        have : (u * b₂ - v' * a₂) * a₁ + (a₁ * v' - b₁ * u) * a₂ = u * (a₁ * b₂ - b₁ * a₂) := by ring
        calc (u * b₂ - v' * a₂) * (a₁ * b₂ - b₁ * a₂)⁻¹ * a₁ +
              (a₁ * v' - b₁ * u) * (a₁ * b₂ - b₁ * a₂)⁻¹ * a₂
            = ((u * b₂ - v' * a₂) * a₁ + (a₁ * v' - b₁ * u) * a₂) * (a₁ * b₂ - b₁ * a₂)⁻¹ := by ring
          _ = u * (a₁ * b₂ - b₁ * a₂) * (a₁ * b₂ - b₁ * a₂)⁻¹ := by rw [this]
          _ = u := by rw [mul_assoc, mul_inv_cancel₀ hdet, mul_one]
      · change s * b₁ + t * b₂ = v'
        dsimp [s, t]
        have : (u * b₂ - v' * a₂) * b₁ + (a₁ * v' - b₁ * u) * b₂ = v' * (a₁ * b₂ - b₁ * a₂) := by ring
        calc (u * b₂ - v' * a₂) * (a₁ * b₂ - b₁ * a₂)⁻¹ * b₁ +
              (a₁ * v' - b₁ * u) * (a₁ * b₂ - b₁ * a₂)⁻¹ * b₂
            = ((u * b₂ - v' * a₂) * b₁ + (a₁ * v' - b₁ * u) * b₂) * (a₁ * b₂ - b₁ * a₂)⁻¹ := by ring
          _ = v' * (a₁ * b₂ - b₁ * a₂) * (a₁ * b₂ - b₁ * a₂)⁻¹ := by rw [this]
          _ = v' := by rw [mul_assoc, mul_inv_cancel₀ hdet, mul_one]
    have hfiber_eq : ∀ ab : F × F,
        (Finset.univ.filter (fun y : K => T y = ab)).card =
        (Finset.univ.filter (fun y : K => T y = 0)).card := by
      intro ab
      obtain ⟨y0, rfl⟩ := hT_surj ab
      refine Finset.card_bij (fun y _ => y - y0) ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rw [map_sub, hy, sub_self]
      · intro y₁ _ y₂ _ heq
        exact sub_left_inj.mp heq
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        refine ⟨z + y0, ?_, by ring⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [map_add, hz, zero_add]
    have hsum_fibers : ∑ ab : F × F, (Finset.univ.filter (fun y : K => T y = ab)).card =
        Fintype.card K := by
      rw [← Finset.card_biUnion]
      · congr 1; ext y; simp
      · intro a _ b _ hab
        exact Finset.disjoint_filter.mpr fun y _ h1 h2 => hab (h1.symm.trans h2)
    have hker_card : (Finset.univ.filter (fun y : K => T y = 0)).card = q := by
      have h1 : Fintype.card (F × F) * (Finset.univ.filter (fun y : K => T y = 0)).card =
          Fintype.card K := by
        rw [← hsum_fibers]
        simp_rw [hfiber_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      rw [Fintype.card_prod, hF_card, hcardK] at h1
      have hq2_pos : 0 < q * q := by positivity
      have : q * q * q = q ^ 3 := by ring
      rw [← this] at h1
      exact Nat.eq_of_mul_eq_mul_left hq2_pos h1
    intro ab
    exact (hfiber_eq ab).trans hker_card
  -- Autocorrelation of w and nind for h ≠ 0
  have hw_corr : ∀ h : ZMod v, h ≠ 0 → ∑ x : ZMod v, w x * w (x + h) = 0 := by
    intro h hh
    have hmul : ((q - 1 : ℕ) : ℤ) * (∑ x : ZMod v, w x * w (x + h)) =
        (-1 : ℤ) ^ h.val *
          ∑ u : Kˣ, (quadraticChar F (Tr (u : K)) : ℤ) *
            (quadraticChar F (Tr (((g ^ h.val : Kˣ) : K) * (u : K))) : ℤ) := by
      rw [← eParam.sum_comp]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ (i : Fin (q - 1)) (x : ZMod v),
          (quadraticChar F (Tr ((eParam (i, x) : Kˣ) : K)) : ℤ) *
          (quadraticChar F (Tr (((g ^ h.val : Kˣ) : K) * ((eParam (i, x) : Kˣ) : K))) : ℤ) =
          (-1 : ℤ) ^ h.val * (w x * w (x + h)) := by
        intro i x
        have he : ((eParam (i, x) : Kˣ) : K) =
            ((gvF : F) ^ i.val : F) * ((g ^ x.val : Kˣ) : K) := by
          simp [eParam, param, gvF]
        have h1 : Tr ((eParam (i, x) : Kˣ) : K) =
            (gvF : F) ^ i.val * Tr ((g ^ x.val : Kˣ) : K) := by
          rw [he, hTr_smul]
        have h2 : Tr (((g ^ h.val : Kˣ) : K) * ((eParam (i, x) : Kˣ) : K)) =
            (gvF : F) ^ i.val * Tr ((g ^ (x.val + h.val) : Kˣ) : K) := by
          have : ((g ^ h.val : Kˣ) : K) * ((eParam (i, x) : Kˣ) : K) =
              ((gvF : F) ^ i.val : F) * ((g ^ (x.val + h.val) : Kˣ) : K) := by
            rw [he, pow_add, Units.val_mul]; ring
          rw [this, hTr_smul]
        rw [h1, h2, map_mul, map_mul, map_pow, hchi_gv]
        have hsq1 : ((-1 : ℤ) ^ i.val) * ((-1 : ℤ) ^ i.val) = 1 := by
          rw [← mul_pow]; norm_num
        have hxh : ((x.val + h.val : ℕ) : ZMod v) = x + h := by
          push_cast; simp
        have hw2 := hw_nat (x.val + h.val)
        rw [hxh] at hw2
        rw [← hw2]
        dsimp only [w]
        have hsqx : ((-1 : ℤ) ^ x.val) * ((-1 : ℤ) ^ x.val) = 1 := by
          rw [← mul_pow]; norm_num
        have hsqh : ((-1 : ℤ) ^ h.val) * ((-1 : ℤ) ^ h.val) = 1 := by
          rw [← mul_pow]; norm_num
        have hpow_neg : (-1 : ℤ) ^ (x.val + h.val) = (-1 : ℤ) ^ x.val * (-1 : ℤ) ^ h.val :=
          pow_add (-1 : ℤ) x.val h.val
        rw [hpow_neg]
        calc ((-1 : ℤ) ^ i.val * quadraticChar F (Tr ((g ^ x.val : Kˣ) : K))) *
              ((-1 : ℤ) ^ i.val * quadraticChar F (Tr ((g ^ (x.val + h.val) : Kˣ) : K)))
            = (((-1 : ℤ) ^ i.val) * ((-1 : ℤ) ^ i.val)) *
              (quadraticChar F (Tr ((g ^ x.val : Kˣ) : K)) *
                quadraticChar F (Tr ((g ^ (x.val + h.val) : Kˣ) : K))) := by ring
          _ = (((-1 : ℤ) ^ h.val) * ((-1 : ℤ) ^ h.val)) * (((-1 : ℤ) ^ x.val) * ((-1 : ℤ) ^ x.val)) *
              (quadraticChar F (Tr ((g ^ x.val : Kˣ) : K)) *
                quadraticChar F (Tr ((g ^ (x.val + h.val) : Kˣ) : K))) := by
                rw [hsq1, hsqh, hsqx]; ring
          _ = (-1 : ℤ) ^ h.val *
              (((-1 : ℤ) ^ x.val * quadraticChar F (Tr ((g ^ x.val : Kˣ) : K))) *
                (((-1 : ℤ) ^ x.val * (-1 : ℤ) ^ h.val) *
                  quadraticChar F (Tr ((g ^ (x.val + h.val) : Kˣ) : K)))) := by ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hsqh : ((-1 : ℤ) ^ h.val) * ((-1 : ℤ) ^ h.val) = 1 := by
        rw [← mul_pow]; norm_num
      rw [← mul_assoc, hsqh, one_mul]
    have hsumK : ∑ y : K, (quadraticChar F (Tr y) : ℤ) *
        (quadraticChar F (Tr (((g ^ h.val : Kˣ) : K) * y)) : ℤ) = 0 := by
      have hpart : ∑ y : K, (quadraticChar F (Tr y) : ℤ) *
          (quadraticChar F (Tr (((g ^ h.val : Kˣ) : K) * y)) : ℤ) =
          ∑ ab : F × F, ∑ y ∈ Finset.univ.filter (fun y : K =>
            (Tr y, Tr (((g ^ h.val : Kˣ) : K) * y)) = ab),
            (quadraticChar F ab.1 : ℤ) * (quadraticChar F ab.2 : ℤ) := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun y : K => (Tr y, Tr (((g ^ h.val : Kˣ) : K) * y)))
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun ab _ => Finset.sum_congr rfl fun y hy => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        rw [← (Prod.mk.inj hy).1, ← (Prod.mk.inj hy).2]
      rw [hpart]
      simp_rw [Finset.sum_const, nsmul_eq_mul, hfiber h hh, ← Finset.mul_sum]
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, quadraticChar_sum_zero hF_char2, mul_zero, Finset.sum_const_zero,
        mul_zero]
    have hsumKu : ∑ u : Kˣ, (quadraticChar F (Tr (u : K)) : ℤ) *
        (quadraticChar F (Tr (((g ^ h.val : Kˣ) : K) * (u : K))) : ℤ) = 0 := by
      have h0 : (quadraticChar F (Tr (0 : K)) : ℤ) *
          (quadraticChar F (Tr (((g ^ h.val : Kˣ) : K) * 0)) : ℤ) = 0 := by
        have hTr0 : Tr (0 : K) = 0 := by
          ext; simp [Tr, show q ≠ 0 by omega]
        simp [hTr0]
      have hsplit : ∑ y : K, (quadraticChar F (Tr y) : ℤ) *
          (quadraticChar F (Tr (((g ^ h.val : Kˣ) : K) * y)) : ℤ) =
          (∑ u : Kˣ, (quadraticChar F (Tr (u : K)) : ℤ) *
            (quadraticChar F (Tr (((g ^ h.val : Kˣ) : K) * (u : K))) : ℤ)) +
          (quadraticChar F (Tr (0 : K)) : ℤ) *
            (quadraticChar F (Tr (((g ^ h.val : Kˣ) : K) * 0)) : ℤ) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : K))]
        congr 1
        symm
        refine Finset.sum_bij (fun u _ => (u : K)) ?_ ?_ ?_ ?_
        · intro u _; exact Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩
        · intro u₁ _ u₂ _ heq; exact Units.ext heq
        · intro y hy
          have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
          exact ⟨Units.mk0 y hy0, Finset.mem_univ _, rfl⟩
        · intro u _; rfl
      linarith
    rw [hsumKu, mul_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (by omega)
  have hnind_corr : ∀ h : ZMod v, h ≠ 0 → ∑ x : ZMod v, nind x * nind (x + h) = 1 := by
    intro h hh
    have hmul : ((q - 1 : ℕ) : ℤ) * (∑ x : ZMod v, nind x * nind (x + h)) =
        ∑ u : Kˣ, (if Tr (u : K) = 0 then (1 : ℤ) else 0) *
          (if Tr (((g ^ h.val : Kˣ) : K) * (u : K)) = 0 then (1 : ℤ) else 0) := by
      rw [← eParam.sum_comp, Fintype.sum_prod_type]
      have hterm : ∀ (i : Fin (q - 1)) (x : ZMod v),
          (if Tr ((eParam (i, x) : Kˣ) : K) = 0 then (1 : ℤ) else 0) *
          (if Tr (((g ^ h.val : Kˣ) : K) * ((eParam (i, x) : Kˣ) : K)) = 0 then (1 : ℤ) else 0) =
          nind x * nind (x + h) := by
        intro i x
        have he : ((eParam (i, x) : Kˣ) : K) =
            ((gvF : F) ^ i.val : F) * ((g ^ x.val : Kˣ) : K) := by
          simp [eParam, param, gvF]
        have h1 : Tr ((eParam (i, x) : Kˣ) : K) =
            (gvF : F) ^ i.val * Tr ((g ^ x.val : Kˣ) : K) := by
          rw [he, hTr_smul]
        have h2 : Tr (((g ^ h.val : Kˣ) : K) * ((eParam (i, x) : Kˣ) : K)) =
            (gvF : F) ^ i.val * Tr ((g ^ (x.val + h.val) : Kˣ) : K) := by
          have : ((g ^ h.val : Kˣ) : K) * ((eParam (i, x) : Kˣ) : K) =
              ((gvF : F) ^ i.val : F) * ((g ^ (x.val + h.val) : Kˣ) : K) := by
            rw [he, pow_add, Units.val_mul]; ring
          rw [this, hTr_smul]
        have hne : (gvF : F) ^ i.val ≠ 0 := pow_ne_zero _ gvF.ne_zero
        have hxh : ((x.val + h.val : ℕ) : ZMod v) = x + h := by
          push_cast; simp
        have hn2 := hnind_nat (x.val + h.val)
        rw [hxh] at hn2
        rw [h1, h2]
        simp only [mul_eq_zero, hne, false_or]
        rw [hn2]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hsumK : ∑ y : K, (if Tr y = 0 then (1 : ℤ) else 0) *
        (if Tr (((g ^ h.val : Kˣ) : K) * y) = 0 then (1 : ℤ) else 0) = (q : ℤ) := by
      have hrew : ∀ y : K, (if Tr y = 0 then (1 : ℤ) else 0) *
          (if Tr (((g ^ h.val : Kˣ) : K) * y) = 0 then (1 : ℤ) else 0) =
          if (Tr y, Tr (((g ^ h.val : Kˣ) : K) * y)) = (0, 0) then 1 else 0 := by
        intro y
        by_cases h1 : Tr y = 0 <;> by_cases h2 : Tr (((g ^ h.val : Kˣ) : K) * y) = 0
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1]
        · simp [h1]
      simp_rw [hrew, Finset.sum_boole, hfiber h hh (0, 0)]
    have hsumKu : ∑ u : Kˣ, (if Tr (u : K) = 0 then (1 : ℤ) else 0) *
        (if Tr (((g ^ h.val : Kˣ) : K) * (u : K)) = 0 then (1 : ℤ) else 0) = ((q - 1 : ℕ) : ℤ) := by
      have hTr0 : Tr (0 : K) = 0 := by
        ext; simp [Tr, show q ≠ 0 by omega]
      have hsplit : ∑ y : K, (if Tr y = 0 then (1 : ℤ) else 0) *
          (if Tr (((g ^ h.val : Kˣ) : K) * y) = 0 then (1 : ℤ) else 0) =
          (∑ u : Kˣ, (if Tr (u : K) = 0 then (1 : ℤ) else 0) *
            (if Tr (((g ^ h.val : Kˣ) : K) * (u : K)) = 0 then (1 : ℤ) else 0)) + 1 := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : K))]
        have h0 : (if Tr (0 : K) = 0 then (1 : ℤ) else 0) *
            (if Tr (((g ^ h.val : Kˣ) : K) * 0) = 0 then (1 : ℤ) else 0) = 1 := by
          simp [hTr0]
        rw [h0]
        congr 1
        symm
        refine Finset.sum_bij (fun u _ => (u : K)) ?_ ?_ ?_ ?_
        · intro u _; exact Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩
        · intro u₁ _ u₂ _ heq; exact Units.ext heq
        · intro y hy
          have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
          exact ⟨Units.mk0 y hy0, Finset.mem_univ _, rfl⟩
        · intro u _; rfl
      omega
    rw [hsumKu] at hmul
    have hq1 : ((q - 1 : ℕ) : ℤ) ≠ 0 := by omega
    exact mul_left_cancel₀ hq1 (by linarith)
  -- Build a = w + nind, b = w - nind
  refine ⟨fun x => ((w x + nind x : ℤ) : ℝ), fun x => ((w x - nind x : ℤ) : ℝ), ?_, ?_, ?_⟩
  · intro x
    by_cases h0 : Tr ((g ^ x.val : Kˣ) : K) = 0
    · left; simp only [w, nind, h0, quadraticChar_zero, mul_zero, ↓reduceIte, zero_add, Int.cast_one]
    · have hchi_pm : (quadraticChar F (Tr ((g ^ x.val : Kˣ) : K)) : ℤ) = 1 ∨
          (quadraticChar F (Tr ((g ^ x.val : Kˣ) : K)) : ℤ) = -1 := by
        have hsq := quadraticChar_sq_one h0
        have : (quadraticChar F (Tr ((g ^ x.val : Kˣ) : K)) : ℤ) ^ 2 = 1 := hsq
        rcases sq_eq_one_iff.mp this with h | h <;> [left; right] <;> exact h
      have hsign_pm : (-1 : ℤ) ^ x.val = 1 ∨ (-1 : ℤ) ^ x.val = -1 := neg_one_pow_eq_or ℤ x.val
      simp only [w, nind, h0, ↓reduceIte, add_zero]
      rcases hsign_pm with hs | hs <;> rcases hchi_pm with hc | hc <;>
        (rw [hs, hc]; norm_num)
  · intro x
    by_cases h0 : Tr ((g ^ x.val : Kˣ) : K) = 0
    · right; simp only [w, nind, h0, quadraticChar_zero, mul_zero, ↓reduceIte, zero_sub,
        Int.cast_neg, Int.cast_one]
    · have hchi_pm : (quadraticChar F (Tr ((g ^ x.val : Kˣ) : K)) : ℤ) = 1 ∨
          (quadraticChar F (Tr ((g ^ x.val : Kˣ) : K)) : ℤ) = -1 := by
        rcases sq_eq_one_iff.mp (quadraticChar_sq_one h0) with h | h <;> [left; right] <;> exact h
      have hsign_pm : (-1 : ℤ) ^ x.val = 1 ∨ (-1 : ℤ) ^ x.val = -1 := neg_one_pow_eq_or ℤ x.val
      simp only [w, nind, h0, ↓reduceIte, sub_zero]
      rcases hsign_pm with hs | hs <;> rcases hchi_pm with hc | hc <;>
        (rw [hs, hc]; norm_num)
  · intro h
    have halg : ∀ x : ZMod v,
        ((w x + nind x : ℤ) : ℝ) * ((w (x + h) + nind (x + h) : ℤ) : ℝ) +
        ((w x - nind x : ℤ) : ℝ) * ((w (x + h) - nind (x + h) : ℤ) : ℝ) =
        ((2 * (w x * w (x + h) + nind x * nind (x + h)) : ℤ) : ℝ) := by
      intro x; push_cast; ring
    simp_rw [halg]
    rw [← Int.cast_sum]
    by_cases hh : h = 0
    · subst hh
      rw [if_pos rfl]
      have hsq1 : ∀ x : ZMod v, w x * w x + nind x * nind x = 1 := by
        intro x
        by_cases h0 : Tr ((g ^ x.val : Kˣ) : K) = 0
        · simp only [w, nind, h0, quadraticChar_zero, mul_zero, ↓reduceIte, zero_add, mul_one]
        · have hchi2 : (quadraticChar F (Tr ((g ^ x.val : Kˣ) : K)) : ℤ) ^ 2 = 1 :=
            quadraticChar_sq_one h0
          have hs2 : ((-1 : ℤ) ^ x.val) ^ 2 = 1 := by
            rcases neg_one_pow_eq_or ℤ x.val with hs | hs <;> (rw [hs]; norm_num)
          simp only [w, nind, h0, ↓reduceIte, mul_zero, add_zero]
          calc ((-1 : ℤ) ^ x.val * quadraticChar F (Tr ((g ^ x.val : Kˣ) : K))) *
                ((-1 : ℤ) ^ x.val * quadraticChar F (Tr ((g ^ x.val : Kˣ) : K)))
              = ((-1 : ℤ) ^ x.val) ^ 2 *
                (quadraticChar F (Tr ((g ^ x.val : Kˣ) : K)) : ℤ) ^ 2 := by ring
            _ = 1 := by rw [hs2, hchi2, one_mul]
      simp only [add_zero, hsq1, mul_one, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul]
      push_cast; ring
    · rw [if_neg hh]
      have hsumZ : ∑ x : ZMod v, 2 * (w x * w (x + h) + nind x * nind (x + h)) = 2 := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, hw_corr h hh, hnind_corr h hh]
        ring
      rw [hsumZ]; norm_num

/- ## Section 3: Complementary Pair `(c, d)` — Prime `v` and Prime-Power `2v + 1` -/

private lemma spence_cd_of_prime {v : ℕ} [NeZero v] (hv_prime : Nat.Prime v) (hv_odd : Odd v) :
    ∃ c d : ZMod v → ℝ,
      (∀ x, c x = 1 ∨ c x = -1) ∧
      (∀ x, d x = 1 ∨ d x = -1) ∧
      (∀ h : ZMod v, (∑ x : ZMod v, (c x * c (x + h) + d x * d (x + h))) =
        if h = 0 then (2 * (v : ℝ)) else -2) := by
  have : Fact v.Prime := ⟨hv_prime⟩
  have hchar : ringChar (ZMod v) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    rcases hv_odd with ⟨t, ht⟩; omega
  let cZ : ZMod v → ℤ := fun x => if x = 0 then 1 else quadraticChar (ZMod v) x
  let dZ : ZMod v → ℤ := fun x => if x = 0 then 1 else -(quadraticChar (ZMod v) x)
  refine ⟨fun x => (cZ x : ℝ), fun x => (dZ x : ℝ), ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x = 0
    · left; simp [cZ, hx]
    · rcases sq_eq_one_iff.mp (quadraticChar_sq_one hx) with h | h
      · left; simp only [cZ, hx, ↓reduceIte, h, Int.cast_one]
      · right; simp only [cZ, hx, ↓reduceIte, h, Int.cast_neg, Int.cast_one]
  · intro x
    by_cases hx : x = 0
    · left; simp [dZ, hx]
    · rcases sq_eq_one_iff.mp (quadraticChar_sq_one hx) with h | h
      · right; simp only [dZ, hx, ↓reduceIte, h, Int.cast_neg, Int.cast_one]
      · left; simp only [dZ, hx, ↓reduceIte, h, neg_neg, Int.cast_one]
  · intro h
    by_cases hh : h = 0
    · subst hh
      rw [if_pos rfl]
      have hterm : ∀ x : ZMod v, (cZ x : ℝ) * (cZ (x + 0) : ℝ) + (dZ x : ℝ) * (dZ (x + 0) : ℝ) = 2 := by
        intro x
        rw [add_zero]
        by_cases hx : x = 0
        · simp [cZ, dZ, hx]; norm_num
        · have hsq : (quadraticChar (ZMod v) x : ℤ) ^ 2 = 1 := quadraticChar_sq_one hx
          have hsqR : ((quadraticChar (ZMod v) x : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast hsq
          simp only [cZ, dZ, hx, if_false, Int.cast_neg]
          linarith
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      ring
    · rw [if_neg hh]
      have hterm : ∀ x : ZMod v, (cZ x : ℝ) * (cZ (x + h) : ℝ) + (dZ x : ℝ) * (dZ (x + h) : ℝ) =
          (2 : ℝ) * ((quadraticChar (ZMod v) x : ℤ) : ℝ) * ((quadraticChar (ZMod v) (x + h) : ℤ) : ℝ) := by
        intro x
        by_cases hx : x = 0
        · subst hx
          simp only [cZ, dZ, ↓reduceIte, zero_add, hh, Int.cast_one, Int.cast_neg,
            quadraticChar_zero, Int.cast_zero]
          ring
        · by_cases hxh : x + h = 0
          · simp only [cZ, dZ, hx, hxh, ↓reduceIte, Int.cast_one, Int.cast_neg,
              quadraticChar_zero, Int.cast_zero]
            ring
          · simp only [cZ, dZ, hx, hxh, ↓reduceIte, Int.cast_neg]
            ring
      simp_rw [hterm, mul_assoc, ← Finset.mul_sum]
      have hcorr : ∑ x : ZMod v, ((quadraticChar (ZMod v) x : ℤ) : ℝ) *
          ((quadraticChar (ZMod v) (x + h) : ℤ) : ℝ) = -1 := by
        exact_mod_cast quad_char_corr hchar hh
      rw [hcorr]; norm_num

private lemma spence_cd_of_two_v_add_one {v : ℕ} [NeZero v] (hv_odd : Odd v)
    (hr : IsPrimePow (2 * v + 1)) :
    ∃ c d : ZMod v → ℝ,
      (∀ x, c x = 1 ∨ c x = -1) ∧
      (∀ x, d x = 1 ∨ d x = -1) ∧
      (∀ h : ZMod v, (∑ x : ZMod v, (c x * c (x + h) + d x * d (x + h))) =
        if h = 0 then (2 * (v : ℝ)) else -2) := by
  classical
  have hv_pos : 0 < v := hv_odd.pos
  obtain ⟨p, k, hp, hk, hr_eq⟩ := (isPrimePow_nat_iff (2 * v + 1)).mp hr
  have : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p k
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = 2 * v + 1 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk.ne', hr_eq]
  have hcharK : ringChar K ≠ 2 := by
    intro h2
    have heven := (FiniteField.even_card_iff_char_two (F := K)).mp h2
    rw [hcardK] at heven; omega
  have hr4 : Fintype.card K % 4 = 3 := by
    rw [hcardK]; rcases hv_odd with ⟨t, rfl⟩; omega
  have hchi_neg1 : (quadraticChar K (-1) : ℤ) = -1 :=
    (quad_char_neg_one_mod4 hcharK).1 hr4
  obtain ⟨ω, hω⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf ω = 2 * v := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hω, Nat.card_eq_fintype_card,
      Fintype.card_units, hcardK]
    omega
  have hω_pow_2v : ω ^ (2 * v) = 1 := by rw [← hord, pow_orderOf_eq_one]
  let cZ : ZMod v → ℤ := fun i =>
    if i = 0 then 1 else quadraticChar K (((ω ^ (2 * i.val) : Kˣ) : K) - 1)
  let dZ : ZMod v → ℤ := fun i =>
    quadraticChar K (((ω ^ (2 * i.val + 1) : Kˣ) : K) - 1)
  have heven_ne : ∀ i : ZMod v, i ≠ 0 → ((ω ^ (2 * i.val) : Kˣ) : K) - 1 ≠ 0 := by
    intro i hi h0
    have h1 : ω ^ (2 * i.val) = 1 := Units.ext (sub_eq_zero.mp h0)
    have hdvd : 2 * v ∣ 2 * i.val := by
      rw [← hord]; exact orderOf_dvd_of_pow_eq_one h1
    have hvd : v ∣ i.val := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2) hdvd
    have hi0 : i.val = 0 := Nat.eq_zero_of_dvd_of_lt hvd i.val_lt
    exact hi (ZMod.val_injective v (by simpa using hi0))
  have hodd_ne : ∀ i : ZMod v, ((ω ^ (2 * i.val + 1) : Kˣ) : K) - 1 ≠ 0 := by
    intro i h0
    have h1 : ω ^ (2 * i.val + 1) = 1 := Units.ext (sub_eq_zero.mp h0)
    have hdvd : 2 * v ∣ 2 * i.val + 1 := by
      rw [← hord]; exact orderOf_dvd_of_pow_eq_one h1
    have h2 : 2 ∣ 2 * i.val + 1 := dvd_trans (dvd_mul_right 2 v) hdvd
    omega
  refine ⟨fun x => (cZ x : ℝ), fun x => (dZ x : ℝ), ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = 0
    · left; simp [cZ, hi]
    · rcases sq_eq_one_iff.mp (quadraticChar_sq_one (heven_ne i hi)) with h | h
      · left; simp only [cZ, hi, ↓reduceIte, h, Int.cast_one]
      · right; simp only [cZ, hi, ↓reduceIte, h, Int.cast_neg, Int.cast_one]
  · intro i
    rcases sq_eq_one_iff.mp (quadraticChar_sq_one (hodd_ne i)) with h | h
    · left; simp only [dZ, h, Int.cast_one]
    · right; simp only [dZ, h, Int.cast_neg, Int.cast_one]
  · intro h
    by_cases hh : h = 0
    · subst hh
      rw [if_pos rfl]
      have hterm : ∀ i : ZMod v, (cZ i : ℝ) * (cZ (i + 0) : ℝ) + (dZ i : ℝ) * (dZ (i + 0) : ℝ) = 2 := by
        intro i
        rw [add_zero]
        have hd2 : (dZ i : ℤ) ^ 2 = 1 := quadraticChar_sq_one (hodd_ne i)
        have hc2 : (cZ i : ℤ) ^ 2 = 1 := by
          by_cases hi : i = 0
          · simp [cZ, hi]
          · simp only [cZ, hi, if_false]; exact quadraticChar_sq_one (heven_ne i hi)
        have hcR : (cZ i : ℝ) ^ 2 = 1 := by exact_mod_cast hc2
        have hdR : (dZ i : ℝ) ^ 2 = 1 := by exact_mod_cast hd2
        linarith
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      ring
    · rw [if_neg hh]
      suffices hsumZ : ∑ i : ZMod v, (cZ i * cZ (i + h) + dZ i * dZ (i + h)) = -2 by
        have hcast := congrArg (Int.cast : ℤ → ℝ) hsumZ
        simpa using hcast
      let aU : Kˣ := ω ^ (2 * h.val)
      let a : K := (aU : K)
      have ha_ne0 : a ≠ 0 := aU.ne_zero
      have ha_ne1 : a ≠ 1 := sub_ne_zero.mp (heven_ne h hh)
      have hchi_a : (quadraticChar K a : ℤ) = 1 := by
        have hsq : a = ((ω ^ h.val : Kˣ) : K) ^ 2 := by
          dsimp [a, aU]; rw [mul_comm, pow_mul]
        rw [hsq, quadraticChar_sq_one' (ω ^ h.val).ne_zero]
      have hω_shift : ∀ (i : ZMod v) (b : ℕ),
          ω ^ (2 * (i + h).val + b) = aU * ω ^ (2 * i.val + b) := by
        intro i b
        have hmod : (i + h).val ≡ i.val + h.val [MOD v] := by
          rw [Nat.ModEq, ZMod.val_add]
          exact Nat.mod_modEq _ _
        have hmod2 : 2 * (i + h).val + b ≡ 2 * h.val + (2 * i.val + b) [MOD orderOf ω] := by
          rw [hord]
          have h1 : 2 * (i + h).val ≡ 2 * (i.val + h.val) [MOD 2 * v] :=
            hmod.mul_left' 2
          have h2 : 2 * (i + h).val + b ≡ 2 * (i.val + h.val) + b [MOD 2 * v] :=
            h1.add_right b
          simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h2
        rw [← pow_add]
        exact pow_eq_pow_iff_modEq.mpr hmod2
      let f0 : ZMod v → ℤ := fun i =>
        quadraticChar K (((ω ^ (2 * i.val) : Kˣ) : K) - 1) *
        quadraticChar K (a * ((ω ^ (2 * i.val) : Kˣ) : K) - 1)
      have hneg_h_ne0 : -h ≠ 0 := neg_ne_zero.mpr hh
      have hneg_h_val : (((ω ^ (2 * (-h).val) : Kˣ) : K)) = a⁻¹ := by
        have h1 : ω ^ (2 * (-h).val) = aU⁻¹ := by
          have := hω_shift (-h) 0
          simp only [neg_add_cancel, ZMod.val_zero, mul_zero, add_zero, pow_zero] at this
          exact eq_inv_of_mul_eq_one_right this.symm
        rw [h1, Units.val_inv_eq_inv_val]
      have hdiff_c : ∀ i : ZMod v, cZ i * cZ (i + h) = f0 i +
          (if i = 0 then quadraticChar K (a - 1) else 0) +
          (if i = -h then -(quadraticChar K (a - 1)) else 0) := by
        intro i
        by_cases hi0 : i = 0
        · subst hi0
          have h0ne : (0 : ZMod v) ≠ -h := hneg_h_ne0.symm
          simp only [cZ, f0, ↓reduceIte, zero_add, hh, h0ne, ZMod.val_zero, mul_zero,
            pow_zero, Units.val_one, sub_self, quadraticChar_zero, zero_mul, add_zero, one_mul,
            zero_add, a, aU]
        · by_cases hih : i = -h
          · subst hih
            have hinv_chi : (quadraticChar K (a⁻¹ - 1) : ℤ) = -(quadraticChar K (a - 1) : ℤ) := by
              have heq : a⁻¹ - 1 = (-1) * a⁻¹ * (a - 1) := by
                rw [mul_sub, mul_one, neg_one_mul, neg_mul, inv_mul_cancel₀ ha_ne0]; ring
              have hchi_ainv : (quadraticChar K a⁻¹ : ℤ) = 1 := by
                have h1 : (quadraticChar K a : ℤ) * (quadraticChar K a⁻¹ : ℤ) = 1 := by
                  rw [← map_mul, mul_inv_cancel₀ ha_ne0, map_one]
                rw [hchi_a, one_mul] at h1; exact h1
              rw [heq, map_mul, map_mul, hchi_neg1, hchi_ainv]; ring
            simp only [cZ, f0, hi0, ↓reduceIte, neg_add_cancel, mul_one, hneg_h_val,
              mul_inv_cancel₀ ha_ne0, sub_self, quadraticChar_zero, mul_zero, zero_add, hinv_chi]
          · have hih' : i + h ≠ 0 := fun h0 => hih (eq_neg_of_add_eq_zero_left h0)
            have hsh := congrArg Units.val (hω_shift i 0)
            simp only [add_zero, Units.val_mul] at hsh
            simp only [cZ, f0, hi0, hih, hih', ↓reduceIte, add_zero, hsh]
            rfl
      have hsum_c : ∑ i : ZMod v, cZ i * cZ (i + h) = ∑ i : ZMod v, f0 i := by
        simp_rw [hdiff_c, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        ring
      have hsum_d : ∑ i : ZMod v, dZ i * dZ (i + h) =
          ∑ i : ZMod v, quadraticChar K (((ω ^ (2 * i.val + 1) : Kˣ) : K) - 1) *
            quadraticChar K (a * ((ω ^ (2 * i.val + 1) : Kˣ) : K) - 1) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsh := congrArg Units.val (hω_shift i 1)
        simp only [Units.val_mul] at hsh
        simp only [dZ, hsh]; rfl
      rw [Finset.sum_add_distrib, hsum_c, hsum_d]
      let eEO : Bool × ZMod v → Kˣ := fun p =>
        if p.1 then ω ^ (2 * p.2.val + 1) else ω ^ (2 * p.2.val)
      have heEO_bij : Function.Bijective eEO := by
        refine (Fintype.bijective_iff_injective_and_card eEO).mpr ⟨?_, ?_⟩
        · rintro ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ heq
          let n₁ := 2 * i₁.val + if b₁ then 1 else 0
          let n₂ := 2 * i₂.val + if b₂ then 1 else 0
          have heq' : ω ^ n₁ = ω ^ n₂ := by
            cases b₁ <;> cases b₂ <;> simpa [eEO, n₁, n₂] using heq
          have hmod : n₁ ≡ n₂ [MOD orderOf ω] := pow_eq_pow_iff_modEq.mp heq'
          rw [hord, Nat.ModEq] at hmod
          have hlt1 : n₁ < 2 * v := by cases b₁ <;> dsimp [n₁] <;> have := i₁.val_lt <;> omega
          have hlt2 : n₂ < 2 * v := by cases b₂ <;> dsimp [n₂] <;> have := i₂.val_lt <;> omega
          rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
          have hb : b₁ = b₂ := by
            cases b₁ <;> cases b₂ <;> dsimp [n₁, n₂] at hmod <;> first | rfl | omega
          subst hb
          have hi : i₁.val = i₂.val := by cases b₁ <;> dsimp [n₁, n₂] at hmod <;> omega
          exact Prod.ext rfl (ZMod.val_injective v hi)
        · rw [Fintype.card_prod, Fintype.card_bool, ZMod.card, Fintype.card_units, hcardK]
          omega
      let eqvEO : Bool × ZMod v ≃ Kˣ := Equiv.ofBijective eEO heEO_bij
      have hcomb : (∑ i : ZMod v, f0 i) +
          (∑ i : ZMod v, quadraticChar K (((ω ^ (2 * i.val + 1) : Kˣ) : K) - 1) *
            quadraticChar K (a * ((ω ^ (2 * i.val + 1) : Kˣ) : K) - 1)) =
          ∑ u : Kˣ, (quadraticChar K ((u : K) - 1) : ℤ) *
            (quadraticChar K (a * (u : K) - 1) : ℤ) := by
        rw [← eqvEO.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
        rfl
      rw [hcomb]
      have hsplit : ∑ x : K, (quadraticChar K (x - 1) : ℤ) * (quadraticChar K (a * x - 1) : ℤ) =
          (∑ u : Kˣ, (quadraticChar K ((u : K) - 1) : ℤ) *
            (quadraticChar K (a * (u : K) - 1) : ℤ)) + 1 := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : K))]
        have h0 : (quadraticChar K ((0 : K) - 1) : ℤ) * (quadraticChar K (a * 0 - 1) : ℤ) = 1 := by
          simp [hchi_neg1]
        rw [h0]
        congr 1
        symm
        refine Finset.sum_bij (fun u _ => (u : K)) ?_ ?_ ?_ ?_
        · intro u _; exact Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩
        · intro u₁ _ u₂ _ heq; exact Units.ext heq
        · intro y hy
          have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
          exact ⟨Units.mk0 y hy0, Finset.mem_univ _, rfl⟩
        · intro u _; rfl
      have hfull : ∑ x : K, (quadraticChar K (x - 1) : ℤ) * (quadraticChar K (a * x - 1) : ℤ) = -1 := by
        let eShift : K ≃ K := Equiv.subRight (1 : K)
        have hrew : ∀ x : K, (quadraticChar K (x - 1) : ℤ) * (quadraticChar K (a * x - 1) : ℤ) =
            (quadraticChar K (eShift x) : ℤ) * (quadraticChar K (eShift x + (1 - a⁻¹)) : ℤ) := by
          intro x
          have hax : a * x - 1 = a * ((x - 1) + (1 - a⁻¹)) := by
            rw [mul_add, mul_sub, mul_sub, mul_one, mul_inv_cancel₀ ha_ne0]; ring
          rw [hax, map_mul, hchi_a, one_mul]; rfl
        simp_rw [hrew]
        rw [eShift.sum_comp (fun t : K => (quadraticChar K t : ℤ) *
          (quadraticChar K (t + (1 - a⁻¹)) : ℤ))]
        have hc0 : (1 : K) - a⁻¹ ≠ 0 := by
          intro h0
          have : a⁻¹ = 1 := (sub_eq_zero.mp h0).symm
          exact ha_ne1 (by simpa using congrArg Inv.inv this)
        exact quad_char_corr hcharK hc0
      linarith

/- ## Section 4: Assembly of `H1` -/

theorem family_H1 :
    ∀ q : ℕ, IsPrimePow q → Odd q →
      (Nat.Prime (q ^ 2 + q + 1) ∨ IsPrimePow (2 * (q ^ 2 + q + 1) + 1)) →
      ∃ M, Hadamard.IsHadamard' (n := 4 * (q ^ 2 + q + 1)) M := by
  intro q hq hq_odd hcase
  let v := q ^ 2 + q + 1
  have hv_odd : Odd v := by
    rcases hq_odd with ⟨t, rfl⟩
    refine ⟨2 * t ^ 2 + 3 * t + 1, ?_⟩
    dsimp [v]; ring
  have hv_pos : 0 < v := hv_odd.pos
  have : NeZero v := ⟨hv_pos.ne'⟩
  obtain ⟨a, b, ha_pm, hb_pm, hab_corr⟩ := spence_ab_of_prime_pow hq hq_odd
  obtain ⟨c, d, hc_pm, hd_pm, hcd_corr⟩ :
      ∃ c d : ZMod v → ℝ,
        (∀ x, c x = 1 ∨ c x = -1) ∧
        (∀ x, d x = 1 ∨ d x = -1) ∧
        (∀ h : ZMod v, (∑ x : ZMod v, (c x * c (x + h) + d x * d (x + h))) =
          if h = 0 then (2 * (v : ℝ)) else -2) := by
    rcases hcase with hprime | hpp
    · exact spence_cd_of_prime hprime hv_odd
    · exact spence_cd_of_two_v_add_one hv_odd hpp
  let seq : Fin 4 → ZMod v → ℝ := ![a, b, c, d]
  refine gs_abelian (G := ZMod v) (ZMod.card v) seq ?_ ?_
  · intro j x
    fin_cases j <;> simp [seq, ha_pm, hb_pm, hc_pm, hd_pm]
  · intro h
    rw [Fin.sum_univ_four]
    have h1 := hab_corr h
    have h2 := hcd_corr h
    have hs0 : seq 0 = a := rfl
    have hs1 : seq 1 = b := rfl
    have hs2 : seq 2 = c := rfl
    have hs3 : seq 3 = d := rfl
    rw [hs0, hs1, hs2, hs3]
    simp only [Finset.sum_add_distrib] at h1 h2
    by_cases hh : h = 0
    · rw [if_pos hh] at h1 h2 ⊢; linarith
    · rw [if_neg hh] at h1 h2 ⊢; linarith

end SpenceH1
end

private theorem gs_singer (q : ℕ) (hq : IsPrimePow q) (hqo : Odd q) [NeZero (q ^ 2 + q + 1)]
    (hp : (q ^ 2 + q + 1).Prime) :
    ∃ (a b c d : ZMod (q ^ 2 + q + 1) → ℝ),
      (∀ x, a x ∈ ({1, -1} : Finset ℝ)) ∧ (∀ x, b x ∈ ({1, -1} : Finset ℝ)) ∧
      (∀ x, c x ∈ ({1, -1} : Finset ℝ)) ∧ (∀ x, d x ∈ ({1, -1} : Finset ℝ)) ∧
      ∀ k : ZMod (q ^ 2 + q + 1),
        ∑ t : ZMod (q ^ 2 + q + 1), (a t * a (t + k) + b t * b (t + k) +
          c t * c (t + k) + d t * d (t + k)) =
          if k = 0 then (4 * ((q ^ 2 + q + 1 : ℕ) : ℝ)) else 0 := by
  classical
  have hvo : Odd (q ^ 2 + q + 1) := by
    rcases hqo with ⟨t, rfl⟩
    exact ⟨2 * t ^ 2 + 3 * t + 1, by ring⟩
  obtain ⟨a, b, ha, hb, hab⟩ := SpenceH1.spence_ab_of_prime_pow hq hqo
  obtain ⟨c, d, hc, hd, hcd⟩ := SpenceH1.spence_cd_of_prime hp hvo
  have pm : ∀ y : ℝ, (y = 1 ∨ y = -1) → y ∈ ({1, -1} : Finset ℝ) := by
    intro y hy; rcases hy with rfl | rfl <;> simp
  refine ⟨a, b, c, d, fun x => pm _ (ha x), fun x => pm _ (hb x), fun x => pm _ (hc x),
    fun x => pm _ (hd x), fun k => ?_⟩
  have hsplit : (∑ t : ZMod (q ^ 2 + q + 1), (a t * a (t + k) + b t * b (t + k) +
      c t * c (t + k) + d t * d (t + k))) =
      (∑ t : ZMod (q ^ 2 + q + 1), (a t * a (t + k) + b t * b (t + k))) +
      ∑ t : ZMod (q ^ 2 + q + 1), (c t * c (t + k) + d t * d (t + k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  rw [hsplit, hab k, hcd k]
  split_ifs <;> ring

/-- The remaining residual primes with `p ≡ 3 (mod 8)`. -/
def H1 : Prop :=
  ∀ (p : ℕ) [NeZero p], p.Prime → 23 ≤ p → p % 4 = 3 →
    ¬ IsPrimePow (4 * p - 1) → ¬ IsPrimePow (2 * p - 1) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ p = q ^ 2 + q + 1) →
    p % 8 = 3 →
    ∃ (a b c d : ZMod p → ℝ),
      (∀ x : ZMod p, a x ∈ ({1, -1} : Finset ℝ)) ∧
      (∀ x : ZMod p, b x ∈ ({1, -1} : Finset ℝ)) ∧
      (∀ x : ZMod p, c x ∈ ({1, -1} : Finset ℝ)) ∧
      (∀ x : ZMod p, d x ∈ ({1, -1} : Finset ℝ)) ∧
      ∀ k : ZMod p,
        ∑ t : ZMod p, (a t * a (t + k) + b t * b (t + k) +
          c t * c (t + k) + d t * d (t + k)) =
          if k = 0 then (4 * (p : ℝ)) else 0

/-- The remaining residual primes with `p ≡ 7 (mod 8)`. -/
def H2 : Prop :=
  ∀ (p : ℕ) [NeZero p], p.Prime → 23 ≤ p → p % 4 = 3 →
    ¬ IsPrimePow (4 * p - 1) → ¬ IsPrimePow (2 * p - 1) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ p = q ^ 2 + q + 1) →
    p % 8 = 7 →
    ∃ (a b c d : ZMod p → ℝ),
      (∀ x : ZMod p, a x ∈ ({1, -1} : Finset ℝ)) ∧
      (∀ x : ZMod p, b x ∈ ({1, -1} : Finset ℝ)) ∧
      (∀ x : ZMod p, c x ∈ ({1, -1} : Finset ℝ)) ∧
      (∀ x : ZMod p, d x ∈ ({1, -1} : Finset ℝ)) ∧
      ∀ k : ZMod p,
        ∑ t : ZMod p, (a t * a (t + k) + b t * b (t + k) +
          c t * c (t + k) + d t * d (t + k)) =
          if k = 0 then (4 * (p : ℝ)) else 0

theorem main : H1 → H2 → OMA.R_Hadamard_HadamardConjecture_R2_H2_R1.H2 := by
  intro h1 h2 p _ hp h23 hp4 h4 h2'
  by_cases hs : ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ p = q ^ 2 + q + 1
  · obtain ⟨q, hq, hqo, rfl⟩ := hs
    exact gs_singer q hq hqo hp
  have h8 : p % 8 = 3 ∨ p % 8 = 7 := by omega
  rcases h8 with h | h
  · exact h1 p hp h23 hp4 h4 h2' hs h
  · exact h2 p hp h23 hp4 h4 h2' hs h

end OMA.R_Hadamard_HadamardConjecture_R2_H2_R1_H2_R1
