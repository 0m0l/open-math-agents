import OMAStatements.S_mo_361972
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Disproof of MathOverflow 361972 (Question 2)

We disprove Question 2 of Pol van Hoften (https://mathoverflow.net/questions/361972) using the
connected reductive norm-one biquadratic torus `G = R¹_{K/ℚ} 𝔾_m ≤ GL_{4,ℚ}` for
`K = ℚ(√17, √257)`, the prime `p = 3`, and degree `d = 2` (for which infinitely many admissible
extensions exist, such as `ℚ(√5), ℚ(√17), ℚ(√29), ℚ(√41), ...`):

1. Elementary pigeonhole proof of Legendre's theorem on `A x² - B y² - C z² = 0`.
2. Hasse norm failure for `9 = 3²` in `K / ℚ` (via an explicit `17`-adic Legendre character),
   local norm representation at every place of `ℚ` (via Newton and Hensel lifting, as `17`,
   `257`, or `4369` is a square in every `ℚ_v`), and global norm representation of `9` in
   `K · F / F` for every `F = ℚ(√M)` with `M > 1` squarefree, odd, and `M ≡ 2 (mod 3)` (via
   Dirichlet's theorem on primes in arithmetic progressions, quadratic reciprocity, and
   Legendre's theorem).
3. Classification of every totally real cyclic quadratic everywhere-tamely-ramified extension
   `F / ℚ` with `3` inert as containing `t` with `t² = M` for such an `M` (including a direct
   local module-length computation `e(P / 2) = 2` when `2 ∣ M`).
4. Proof that `G` is connected reductive (`ℚ̄[G]` embeds in `ℚ̄[X₀, X₁, X₂][(X₀ X₁ X₂)⁻¹]` and
   every unipotent element of `G(ℚ̄)` is trivial).
5. Construction of the nontrivial locally trivial continuous Galois 1-cocycle for `9` in
   `Ker¹(ℚ, G)` and triviality of its restriction to `H¹(F, G)` for every admissible `(3, 2)`
   extension `F / ℚ`.
-/

namespace Mo361972Proof

private lemma prime_17 : Nat.Prime 17 := by
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega, fun m h2 hle hd => ?_⟩
  have h2' : m * m ≤ 17 := Nat.le_sqrt.mp hle
  have h4 : m ≤ 4 := by nlinarith
  interval_cases m <;> omega

private lemma prime_257 : Nat.Prime 257 := by
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega, fun m h2 hle hd => ?_⟩
  have h2' : m * m ≤ 257 := Nat.le_sqrt.mp hle
  have h16 : m ≤ 16 := by nlinarith
  interval_cases m <;> omega

/-! ### Section 1. Legendre's theorem on `a x² - b y² - c z² = 0` -/

private lemma solve_congr_sqfree :
    ∀ (m : ℕ), Squarefree m → ∀ (u v : ℤ), IsCoprime u (m : ℤ) →
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ (m : ℤ) → IsSquare ((u * v : ZMod p))) →
      ∃ s : ℤ, (m : ℤ) ∣ u * s ^ 2 - v := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hsq u v hcop hloc
    by_cases hm1 : m = 1
    · subst hm1; exact ⟨0, one_dvd _⟩
    have hm0 : m ≠ 0 := by rintro rfl; exact not_squarefree_zero hsq
    have hp_fac : m.minFac.Prime := Nat.minFac_prime hm1
    obtain ⟨k, hk_eq⟩ := Nat.minFac_dvd m
    set p := m.minFac
    have hp : p.Prime := hp_fac
    rw [hk_eq] at hsq hcop hloc hm0 ⊢
    have hpk_ndvd : ¬ p ∣ k := by
      intro h
      have hunit : IsUnit p := hsq p (mul_dvd_mul_left p h)
      exact hp.not_isUnit hunit
    have hcop_pk : Nat.Coprime p k := hp.coprime_iff_not_dvd.mpr hpk_ndvd
    have hsq_k : Squarefree k := hsq.squarefree_of_dvd (dvd_mul_left k p)
    have hlt_k : k < p * k := by
      have hkpos : 0 < k := Nat.pos_of_ne_zero (fun h => hm0 (by simp [h]))
      exact lt_mul_of_one_lt_left hkpos hp.one_lt
    have hcop_uk : IsCoprime u (k : ℤ) :=
      hcop.of_isCoprime_of_dvd_right (by push_cast; exact dvd_mul_left (k : ℤ) (p : ℤ))
    have hloc_k : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ (k : ℤ) → IsSquare ((u * v : ZMod q)) :=
      fun q hq hqd => hloc q hq (by push_cast; exact dvd_mul_of_dvd_right hqd _)
    obtain ⟨sk, hsk⟩ := ih k (hk_eq.symm ▸ hlt_k) hsq_k u v hcop_uk hloc_k
    have : Fact p.Prime := ⟨hp⟩
    have hsq_p : IsSquare ((u * v : ZMod p)) :=
      hloc p hp (by push_cast; exact dvd_mul_right _ _)
    obtain ⟨r, hr⟩ := hsq_p
    have hu_ne : (u : ZMod p) ≠ 0 := by
      intro h0
      have hpd_u : (p : ℤ) ∣ u := (ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp h0
      have hpd_pk : (p : ℤ) ∣ ((p * k : ℕ) : ℤ) := by push_cast; exact dvd_mul_right _ _
      exact Int.prime_iff_natAbs_prime.mpr (by simpa using hp) |>.not_isUnit
        (hcop.isUnit_of_dvd' hpd_u hpd_pk)
    set sp_z : ZMod p := r * (u : ZMod p)⁻¹
    have hsp_eq : (u : ZMod p) * sp_z ^ 2 - (v : ZMod p) = 0 := by
      simp only [sp_z, mul_pow]
      have h1 : (u : ZMod p) * (r ^ 2 * ((u : ZMod p)⁻¹) ^ 2) =
          r ^ 2 * (u : ZMod p)⁻¹ := by
        field_simp [hu_ne]
      rw [h1, sq, ← hr]
      field_simp [hu_ne]
      simp
    set sp : ℤ := (sp_z.val : ℤ)
    have hsp_cast : (sp : ZMod p) = sp_z := by simp [sp]
    have hsp_dvd : (p : ℤ) ∣ u * sp ^ 2 - v := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; rwa [hsp_cast]
    have hcop_zk : IsCoprime (k : ℤ) (p : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr hcop_pk.symm
    obtain ⟨α, β, hαβ⟩ := hcop_zk
    refine ⟨sk + α * (k : ℤ) * (sp - sk), ?_⟩
    have hmod_k : (k : ℤ) ∣ u * (sk + α * (k : ℤ) * (sp - sk)) ^ 2 - v := by
      have hdiff : (k : ℤ) ∣
          (u * (sk + α * (k : ℤ) * (sp - sk)) ^ 2 - v) - (u * sk ^ 2 - v) :=
        ⟨u * α * (sp - sk) * (2 * sk + α * (k : ℤ) * (sp - sk)), by ring⟩
      have hsum := dvd_add hsk hdiff; rwa [add_sub_cancel] at hsum
    have hmod_p : (p : ℤ) ∣ u * (sk + α * (k : ℤ) * (sp - sk)) ^ 2 - v := by
      have hs_p : sk + α * (k : ℤ) * (sp - sk) = sp - β * (p : ℤ) * (sp - sk) := by
        linear_combination (sp - sk) * hαβ
      rw [hs_p]
      have hdiff : (p : ℤ) ∣
          (u * (sp - β * (p : ℤ) * (sp - sk)) ^ 2 - v) - (u * sp ^ 2 - v) :=
        ⟨-u * β * (sp - sk) * (2 * sp - β * (p : ℤ) * (sp - sk)), by ring⟩
      have hsum := dvd_add hsp_dvd hdiff; rwa [add_sub_cancel] at hsum
    push_cast
    exact (Nat.isCoprime_iff_coprime.mpr hcop_pk).mul_dvd hmod_p hmod_k

private lemma nat_not_isSquare_mul {m n : ℕ} (hm : Squarefree m) (hn : Squarefree n)
    (hcop : Nat.Coprime m n) (hgt : 1 < m * n) : ¬ IsSquare (m * n) := by
  rintro ⟨r, hr⟩
  set p := (m * n).minFac
  have hp : p.Prime := Nat.minFac_prime (ne_of_gt hgt)
  have hpd : p ∣ r * r := hr ▸ Nat.minFac_dvd (m * n)
  have hpr : p ∣ r := (hp.dvd_mul.mp hpd).elim id id
  have hp2 : p * p ∣ m * n := hr.symm ▸ mul_dvd_mul hpr hpr
  rcases hp.dvd_mul.mp (hr ▸ dvd_mul_of_dvd_left hpr r) with hpm | hpn
  · have hcop_p : Nat.Coprime (p * p) n :=
      (Nat.Coprime.coprime_dvd_left hpm hcop).mul_left (Nat.Coprime.coprime_dvd_left hpm hcop)
    exact hp.not_isUnit (hm p (hcop_p.dvd_of_dvd_mul_right hp2))
  · have hcop_p : Nat.Coprime (p * p) m :=
      (Nat.Coprime.coprime_dvd_left hpn hcop.symm).mul_left
        (Nat.Coprime.coprime_dvd_left hpn hcop.symm)
    exact hp.not_isUnit (hn p (hcop_p.dvd_of_dvd_mul_left hp2))

private lemma sqrt_sq_strict {N : ℕ} (hns : ¬ IsSquare N) :
    (Nat.sqrt N) ^ 2 < N := by
  have hle : (Nat.sqrt N) ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
  exact lt_of_le_of_ne hle (fun heq => hns ⟨Nat.sqrt N, by simpa [sq] using heq.symm⟩)

private lemma two_squares_of_neg_one_sq {A : ℕ} (hA1 : 1 < A) (hsq : Squarefree A)
    (hloc : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (A : ℤ) → IsSquare ((-1 : ZMod p))) :
    ∃ y z : ℤ, (A : ℤ) = y ^ 2 + z ^ 2 := by
  obtain ⟨s, hs⟩ := solve_congr_sqfree A hsq 1 (-1) isCoprime_one_left
    (fun p hp hpd => by simpa using hloc p hp hpd)
  have hs' : (A : ℤ) ∣ s ^ 2 + 1 := by simpa [sub_neg_eq_add] using hs
  have hns : ¬ IsSquare A := by
    simpa using nat_not_isSquare_mul hsq squarefree_one (Nat.coprime_one_right A) (by simpa)
  set M := Nat.sqrt A
  have hM_lt : M ^ 2 < A := sqrt_sq_strict hns
  have hA_lt : A < (M + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt A
  have : NeZero A := ⟨by omega⟩
  let φ : Fin (M + 1) × Fin (M + 1) → ZMod A :=
    fun p => (p.1.1 : ZMod A) - (s : ZMod A) * (p.2.1 : ZMod A)
  have hcard : Fintype.card (ZMod A) < Fintype.card (Fin (M + 1) × Fin (M + 1)) := by
    simpa [ZMod.card, sq] using hA_lt
  obtain ⟨p₁, p₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard
  set y : ℤ := (p₁.1.1 : ℤ) - p₂.1.1
  set z : ℤ := (p₁.2.1 : ℤ) - p₂.2.1
  have hyz_pos : 0 < y ^ 2 + z ^ 2 := by
    by_contra h
    have hy0 : y = 0 := by nlinarith [sq_nonneg y, sq_nonneg z]
    have hz0 : z = 0 := by nlinarith [sq_nonneg y, sq_nonneg z]
    apply hne
    ext
    · dsimp [y] at hy0; omega
    · dsimp [z] at hz0; omega
  have hy_bd : y ^ 2 ≤ (M : ℤ) ^ 2 := by
    have h1 : (p₁.1.1 : ℤ) ≤ M := by omega
    have h2 : (p₂.1.1 : ℤ) ≤ M := by omega
    nlinarith [p₁.1.1.zero_le, p₂.1.1.zero_le]
  have hz_bd : z ^ 2 ≤ (M : ℤ) ^ 2 := by
    have h1 : (p₁.2.1 : ℤ) ≤ M := by omega
    have h2 : (p₂.2.1 : ℤ) ≤ M := by omega
    nlinarith [p₁.2.1.zero_le, p₂.2.1.zero_le]
  have hlt2 : y ^ 2 + z ^ 2 < 2 * (A : ℤ) := by
    have hM_z : (M : ℤ) ^ 2 < (A : ℤ) := by exact_mod_cast hM_lt
    linarith
  have hdvd_lin : (A : ℤ) ∣ y - s * z := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have : ((y - s * z : ℤ) : ZMod A) = φ p₁ - φ p₂ := by
      simp only [φ, y, z]; push_cast; ring
    rw [this, heq, sub_self]
  obtain ⟨t, ht⟩ := hdvd_lin
  have hy_eq : y = s * z + (A : ℤ) * t := by linarith
  have hdvd_sum : (A : ℤ) ∣ y ^ 2 + z ^ 2 := by
    rw [hy_eq]
    obtain ⟨u, hu⟩ := hs'
    refine ⟨u * z ^ 2 + 2 * s * z * t + (A : ℤ) * t ^ 2, ?_⟩
    linear_combination z ^ 2 * hu
  obtain ⟨k, hk⟩ := hdvd_sum
  have hk1 : k = 1 := by
    have hApos : (0 : ℤ) < A := by omega
    nlinarith
  exact ⟨y, z, by rw [hk, hk1, mul_one]⟩

private theorem legendre_ternary {A B C : ℕ}
    (hA0 : 0 < A) (hB0 : 0 < B) (hC0 : 0 < C)
    (hAsq : Squarefree A) (hBsq : Squarefree B) (hCsq : Squarefree C)
    (hAB : Nat.Coprime A B) (hAC : Nat.Coprime A C) (hBC : Nat.Coprime B C)
    (hlocA : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (A : ℤ) → IsSquare ((-((B * C : ℤ)) : ZMod p)))
    (hlocB : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (B : ℤ) → IsSquare (((A * C : ℤ) : ZMod p)))
    (hlocC : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (C : ℤ) → IsSquare (((A * B : ℤ) : ZMod p))) :
    ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      (A : ℤ) * x ^ 2 - (B : ℤ) * y ^ 2 - (C : ℤ) * z ^ 2 = 0 := by
  by_cases hAB1 : A * B = 1
  · have hA1 : A = 1 := (mul_eq_one.mp hAB1).1
    have hB1 : B = 1 := (mul_eq_one.mp hAB1).2
    exact ⟨1, 1, 0, Or.inl one_ne_zero, by subst hA1 hB1; ring⟩
  by_cases hAC1 : A * C = 1
  · have hA1 : A = 1 := (mul_eq_one.mp hAC1).1
    have hC1 : C = 1 := (mul_eq_one.mp hAC1).2
    exact ⟨1, 0, 1, Or.inl one_ne_zero, by subst hA1 hC1; ring⟩
  by_cases hBC1 : B * C = 1
  · have hB1 : B = 1 := (mul_eq_one.mp hBC1).1
    have hC1 : C = 1 := (mul_eq_one.mp hBC1).2
    subst hB1 hC1
    have hAgt : 1 < A := by omega
    obtain ⟨y, z, hyz⟩ := two_squares_of_neg_one_sq hAgt hAsq
      (fun p hp hpd => by simpa using hlocA p hp hpd)
    exact ⟨1, y, z, Or.inl one_ne_zero, by push_cast; linarith⟩
  have hnsBC : ¬ IsSquare (B * C) :=
    nat_not_isSquare_mul hBsq hCsq hBC (by have := Nat.mul_pos hB0 hC0; omega)
  have hnsAC : ¬ IsSquare (A * C) :=
    nat_not_isSquare_mul hAsq hCsq hAC (by have := Nat.mul_pos hA0 hC0; omega)
  have hnsAB : ¬ IsSquare (A * B) :=
    nat_not_isSquare_mul hAsq hBsq hAB (by have := Nat.mul_pos hA0 hB0; omega)
  obtain ⟨sa, hsa⟩ := solve_congr_sqfree A hAsq (B : ℤ) (-(C : ℤ))
    (Nat.isCoprime_iff_coprime.mpr hAB.symm)
    (fun p hp hpd => by simpa using hlocA p hp hpd)
  obtain ⟨sb, hsb⟩ := solve_congr_sqfree B hBsq (A : ℤ) (C : ℤ)
    (Nat.isCoprime_iff_coprime.mpr hAB)
    (fun p hp hpd => by simpa using hlocB p hp hpd)
  obtain ⟨sc, hsc⟩ := solve_congr_sqfree C hCsq (A : ℤ) (B : ℤ)
    (Nat.isCoprime_iff_coprime.mpr hAC)
    (fun p hp hpd => by simpa using hlocC p hp hpd)
  set X := Nat.sqrt (B * C)
  set Y := Nat.sqrt (A * C)
  set Z := Nat.sqrt (A * B)
  have hX1 : B * C < (X + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt (B * C)
  have hY1 : A * C < (Y + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt (A * C)
  have hZ1 : A * B < (Z + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt (A * B)
  have hcard_ineq : A * B * C < (X + 1) * (Y + 1) * (Z + 1) := by
    have hsq_lt : (A * B * C) ^ 2 < ((X + 1) * (Y + 1) * (Z + 1)) ^ 2 := by
      calc (A * B * C) ^ 2 = (B * C) * ((A * C) * (A * B)) := by ring
        _ < (X + 1) ^ 2 * ((Y + 1) ^ 2 * (Z + 1) ^ 2) :=
            Nat.mul_lt_mul_of_lt_of_lt hX1 (Nat.mul_lt_mul_of_lt_of_lt hY1 hZ1)
        _ = ((X + 1) * (Y + 1) * (Z + 1)) ^ 2 := by ring
    exact (Nat.pow_lt_pow_iff_left (by norm_num : 2 ≠ 0)).mp hsq_lt
  have : NeZero A := ⟨hA0.ne'⟩
  have : NeZero B := ⟨hB0.ne'⟩
  have : NeZero C := ⟨hC0.ne'⟩
  let φ : Fin (X + 1) × Fin (Y + 1) × Fin (Z + 1) → ZMod A × ZMod B × ZMod C :=
    fun t =>
      ((t.2.1.1 : ZMod A) - (sa : ZMod A) * (t.2.2.1 : ZMod A),
       (t.1.1 : ZMod B) - (sb : ZMod B) * (t.2.2.1 : ZMod B),
       (t.1.1 : ZMod C) - (sc : ZMod C) * (t.2.1.1 : ZMod C))
  have hcard : Fintype.card (ZMod A × ZMod B × ZMod C) <
      Fintype.card (Fin (X + 1) × Fin (Y + 1) × Fin (Z + 1)) := by
    simpa [ZMod.card, Nat.mul_assoc] using hcard_ineq
  obtain ⟨t₁, t₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard
  set x : ℤ := (t₁.1.1 : ℤ) - t₂.1.1
  set y : ℤ := (t₁.2.1.1 : ℤ) - t₂.2.1.1
  set z : ℤ := (t₁.2.2.1 : ℤ) - t₂.2.2.1
  have hnz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 := by
    by_contra h
    have hx : x = 0 := Classical.not_not.mp fun h1 => h (Or.inl h1)
    have hy : y = 0 := Classical.not_not.mp fun h1 => h (Or.inr (Or.inl h1))
    have hz : z = 0 := Classical.not_not.mp fun h1 => h (Or.inr (Or.inr h1))
    apply hne
    rcases t₁ with ⟨a₁, b₁, c₁⟩; rcases t₂ with ⟨a₂, b₂, c₂⟩
    simp only [Prod.mk.injEq, Fin.ext_iff]
    dsimp [x, y, z] at hx hy hz
    omega
  have hx_lt : x ^ 2 < (B : ℤ) * C := by
    have hle : x ^ 2 ≤ (X : ℤ) ^ 2 := by
      have : (t₁.1.1 : ℤ) ≤ X := by omega
      have : (t₂.1.1 : ℤ) ≤ X := by omega
      nlinarith
    exact lt_of_le_of_lt hle (by exact_mod_cast sqrt_sq_strict hnsBC)
  have hy_lt : y ^ 2 < (A : ℤ) * C := by
    have hle : y ^ 2 ≤ (Y : ℤ) ^ 2 := by
      have : (t₁.2.1.1 : ℤ) ≤ Y := by omega
      have : (t₂.2.1.1 : ℤ) ≤ Y := by omega
      nlinarith
    exact lt_of_le_of_lt hle (by exact_mod_cast sqrt_sq_strict hnsAC)
  have hz_lt : z ^ 2 < (A : ℤ) * B := by
    have hle : z ^ 2 ≤ (Z : ℤ) ^ 2 := by
      have : (t₁.2.2.1 : ℤ) ≤ Z := by omega
      have : (t₂.2.2.1 : ℤ) ≤ Z := by omega
      nlinarith
    exact lt_of_le_of_lt hle (by exact_mod_cast sqrt_sq_strict hnsAB)
  set Q : ℤ := (A : ℤ) * x ^ 2 - (B : ℤ) * y ^ 2 - (C : ℤ) * z ^ 2
  have heq1 := congrArg Prod.fst heq
  have heq2 := congrArg (fun p => p.2.1) heq
  have heq3 := congrArg (fun p => p.2.2) heq
  have hdA : (A : ℤ) ∣ Q := by
    have hlin : (A : ℤ) ∣ y - sa * z := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have : ((y - sa * z : ℤ) : ZMod A) = (φ t₁).1 - (φ t₂).1 := by
        simp only [φ, y, z]; push_cast; ring
      rw [this, heq1, sub_self]
    obtain ⟨u, hu⟩ := hlin
    obtain ⟨v, hv⟩ := hsa
    refine ⟨x ^ 2 - (B : ℤ) * u * (2 * sa * z + (A : ℤ) * u) - v * z ^ 2, ?_⟩
    have hy_eq : y = sa * z + (A : ℤ) * u := by linarith
    dsimp only [Q]; rw [hy_eq]; linear_combination -(z ^ 2) * hv
  have hdB : (B : ℤ) ∣ Q := by
    have hlin : (B : ℤ) ∣ x - sb * z := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have : ((x - sb * z : ℤ) : ZMod B) = (φ t₁).2.1 - (φ t₂).2.1 := by
        simp only [φ, x, z]; push_cast; ring
      rw [this, heq2, sub_self]
    obtain ⟨u, hu⟩ := hlin
    obtain ⟨v, hv⟩ := hsb
    refine ⟨-y ^ 2 + (A : ℤ) * u * (2 * sb * z + (B : ℤ) * u) + v * z ^ 2, ?_⟩
    have hx_eq : x = sb * z + (B : ℤ) * u := by linarith
    dsimp only [Q]; rw [hx_eq]; linear_combination z ^ 2 * hv
  have hdC : (C : ℤ) ∣ Q := by
    have hlin : (C : ℤ) ∣ x - sc * y := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have : ((x - sc * y : ℤ) : ZMod C) = (φ t₁).2.2 - (φ t₂).2.2 := by
        simp only [φ, x, y]; push_cast; ring
      rw [this, heq3, sub_self]
    obtain ⟨u, hu⟩ := hlin
    obtain ⟨v, hv⟩ := hsc
    refine ⟨-z ^ 2 + (A : ℤ) * u * (2 * sc * y + (C : ℤ) * u) + v * y ^ 2, ?_⟩
    have hx_eq : x = sc * y + (C : ℤ) * u := by linarith
    dsimp only [Q]; rw [hx_eq]; linear_combination y ^ 2 * hv
  have hcopAB_z : IsCoprime (A : ℤ) (B : ℤ) := Nat.isCoprime_iff_coprime.mpr hAB
  have hcopABC_z : IsCoprime ((A : ℤ) * B) (C : ℤ) :=
    (Nat.isCoprime_iff_coprime.mpr hAC).mul_left (Nat.isCoprime_iff_coprime.mpr hBC)
  obtain ⟨k, hk⟩ := hcopABC_z.mul_dvd (hcopAB_z.mul_dvd hdA hdB) hdC
  have hAp : (0 : ℤ) < A := by exact_mod_cast hA0
  have hBp : (0 : ℤ) < B := by exact_mod_cast hB0
  have hCp : (0 : ℤ) < C := by exact_mod_cast hC0
  have hABCp : (0 : ℤ) < (A : ℤ) * B * C := mul_pos (mul_pos hAp hBp) hCp
  have hQ_hi : Q < (A : ℤ) * B * C := by
    have h1 : (A : ℤ) * x ^ 2 < (A : ℤ) * B * C := by
      simpa only [mul_assoc] using mul_lt_mul_of_pos_left hx_lt hAp
    have h2 : 0 ≤ (B : ℤ) * y ^ 2 := mul_nonneg hBp.le (sq_nonneg y)
    have h3 : 0 ≤ (C : ℤ) * z ^ 2 := mul_nonneg hCp.le (sq_nonneg z)
    change (A : ℤ) * x ^ 2 - (B : ℤ) * y ^ 2 - (C : ℤ) * z ^ 2 < (A : ℤ) * B * C
    linarith
  have hQ_lo : -2 * ((A : ℤ) * B * C) < Q := by
    have h1 : (B : ℤ) * y ^ 2 < (A : ℤ) * B * C := by
      have := mul_lt_mul_of_pos_left hy_lt hBp; linarith
    have h2 : (C : ℤ) * z ^ 2 < (A : ℤ) * B * C := by
      have := mul_lt_mul_of_pos_left hz_lt hCp; linarith
    have h3 : 0 ≤ (A : ℤ) * x ^ 2 := mul_nonneg hAp.le (sq_nonneg x)
    change -2 * ((A : ℤ) * B * C) < (A : ℤ) * x ^ 2 - (B : ℤ) * y ^ 2 - (C : ℤ) * z ^ 2
    linarith
  have hk_cases : k = 0 ∨ k = -1 := by
    have hk_lt : k < 1 := by
      by_contra hge
      have : (A : ℤ) * B * C * 1 ≤ (A : ℤ) * B * C * k :=
        mul_le_mul_of_nonneg_left (by omega) hABCp.le
      linarith
    have hk_gt : -2 < k := by
      by_contra hle
      have : (A : ℤ) * B * C * k ≤ (A : ℤ) * B * C * (-2) :=
        mul_le_mul_of_nonneg_left (by omega) hABCp.le
      linarith
    omega
  rcases hk_cases with rfl | rfl
  · exact ⟨x, y, z, hnz, by simpa using hk⟩
  · refine ⟨x * z + (B : ℤ) * y, y * z + (A : ℤ) * x, z ^ 2 - (A : ℤ) * B,
      Or.inr (Or.inr (by linarith)), ?_⟩
    have hQeq : (A : ℤ) * x ^ 2 - (B : ℤ) * y ^ 2 - (C : ℤ) * z ^ 2 + (A : ℤ) * B * C = 0 := by
      dsimp only [Q] at hk; linarith
    linear_combination (z ^ 2 - (A : ℤ) * B) * hQeq

/-! ### Section 2. Biquadratic algebra `R[√17, √257]` and Hasse norm arithmetic of `9` -/

private def biquadMat {R : Type} [CommRing R] (a b c d : R) : Matrix (Fin 4) (Fin 4) R :=
  !![a, 17 * b, 257 * c, 4369 * d;
     b, a, 257 * d, 257 * c;
     c, 17 * d, a, 17 * b;
     d, c, b, a]

private lemma biquadMat_one (R : Type) [CommRing R] :
    biquadMat (1 : R) 0 0 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [biquadMat]

private lemma biquadMat_mul {R : Type} [CommRing R] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    biquadMat a₁ b₁ c₁ d₁ * biquadMat a₂ b₂ c₂ d₂ =
      biquadMat
        (a₁ * a₂ + 17 * b₁ * b₂ + 257 * c₁ * c₂ + 4369 * d₁ * d₂)
        (a₁ * b₂ + b₁ * a₂ + 257 * c₁ * d₂ + 257 * d₁ * c₂)
        (a₁ * c₂ + 17 * b₁ * d₂ + c₁ * a₂ + 17 * d₁ * b₂)
        (a₁ * d₂ + b₁ * c₂ + c₁ * b₂ + d₁ * a₂) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [biquadMat, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma biquadMat_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (a b c d : R) :
    (biquadMat a b c d).map f = biquadMat (f a) (f b) (f c) (f d) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [biquadMat, map_mul, map_ofNat]

private def biquadNorm {R : Type} [CommRing R] (a b c d : R) : R :=
  (a ^ 2 + 17 * b ^ 2 - 257 * c ^ 2 - 4369 * d ^ 2) ^ 2 -
    17 * (2 * a * b - 514 * c * d) ^ 2

private lemma det_biquadMat {R : Type} [CommRing R] (a b c d : R) :
    (biquadMat a b c d).det = biquadNorm a b c d := by
  let M := biquadMat a b c d
  have hsub : ∀ j : Fin 4, (M.submatrix Fin.succ j.succAbove).det =
      M 1 (j.succAbove 0) * M 2 (j.succAbove 1) * M 3 (j.succAbove 2) +
      M 1 (j.succAbove 1) * M 2 (j.succAbove 2) * M 3 (j.succAbove 0) +
      M 1 (j.succAbove 2) * M 2 (j.succAbove 0) * M 3 (j.succAbove 1) -
      M 1 (j.succAbove 2) * M 2 (j.succAbove 1) * M 3 (j.succAbove 0) -
      M 1 (j.succAbove 1) * M 2 (j.succAbove 0) * M 3 (j.succAbove 2) -
      M 1 (j.succAbove 0) * M 2 (j.succAbove 2) * M 3 (j.succAbove 1) := fun j => by
    rw [Matrix.det_fin_three]; simp only [Matrix.submatrix_apply]
    have hf0 : Fin.succ (0 : Fin 3) = 1 := rfl
    have hf1 : Fin.succ (1 : Fin 3) = 2 := rfl
    have hf2 : Fin.succ (2 : Fin 3) = 3 := rfl
    rw [hf0, hf1, hf2]; ring
  have hsa :
      (0 : Fin 4).succAbove 0 = 1 ∧ (0 : Fin 4).succAbove 1 = 2 ∧ (0 : Fin 4).succAbove 2 = 3 ∧
      (1 : Fin 4).succAbove 0 = 0 ∧ (1 : Fin 4).succAbove 1 = 2 ∧ (1 : Fin 4).succAbove 2 = 3 ∧
      (2 : Fin 4).succAbove 0 = 0 ∧ (2 : Fin 4).succAbove 1 = 1 ∧ (2 : Fin 4).succAbove 2 = 3 ∧
      (3 : Fin 4).succAbove 0 = 0 ∧ (3 : Fin 4).succAbove 1 = 1 ∧ (3 : Fin 4).succAbove 2 = 2 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hm :
      M 0 0 = a ∧ M 0 1 = 17 * b ∧ M 0 2 = 257 * c ∧ M 0 3 = 4369 * d ∧
      M 1 0 = b ∧ M 1 1 = a ∧ M 1 2 = 257 * d ∧ M 1 3 = 257 * c ∧
      M 2 0 = c ∧ M 2 1 = 17 * d ∧ M 2 2 = a ∧ M 2 3 = 17 * b ∧
      M 3 0 = d ∧ M 3 1 = c ∧ M 3 2 = b ∧ M 3 3 = a :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change M.det = biquadNorm a b c d
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four, hsub 0, hsub 1, hsub 2, hsub 3]
  rcases hsa with ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12⟩
  rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12]
  rcases hm with ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16⟩
  rw [m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]
  norm_num; unfold biquadNorm; ring

private lemma biquadNorm_factor {R : Type} [CommRing R] (a b c d s₁₇ s₂₅₇ : R)
    (h17 : s₁₇ ^ 2 = 17) (h257 : s₂₅₇ ^ 2 = 257) :
    biquadNorm a b c d =
      (a + b * s₁₇ + c * s₂₅₇ + d * s₁₇ * s₂₅₇) *
      (a - b * s₁₇ + c * s₂₅₇ - d * s₁₇ * s₂₅₇) *
      (a + b * s₁₇ - c * s₂₅₇ - d * s₁₇ * s₂₅₇) *
      (a - b * s₁₇ - c * s₂₅₇ + d * s₁₇ * s₂₅₇) := by
  have hrhs :
      (a + b * s₁₇ + c * s₂₅₇ + d * s₁₇ * s₂₅₇) *
      (a - b * s₁₇ + c * s₂₅₇ - d * s₁₇ * s₂₅₇) *
      (a + b * s₁₇ - c * s₂₅₇ - d * s₁₇ * s₂₅₇) *
      (a - b * s₁₇ - c * s₂₅₇ + d * s₁₇ * s₂₅₇) =
      ((a + c * s₂₅₇) ^ 2 - s₁₇ ^ 2 * (b + d * s₂₅₇) ^ 2) *
      ((a - c * s₂₅₇) ^ 2 - s₁₇ ^ 2 * (b - d * s₂₅₇) ^ 2) := by ring
  rw [hrhs, h17]
  have hrhs2 :
      ((a + c * s₂₅₇) ^ 2 - 17 * (b + d * s₂₅₇) ^ 2) *
      ((a - c * s₂₅₇) ^ 2 - 17 * (b - d * s₂₅₇) ^ 2) =
      (a ^ 2 - 17 * b ^ 2 + s₂₅₇ ^ 2 * (c ^ 2 - 17 * d ^ 2)) ^ 2 -
        s₂₅₇ ^ 2 * (2 * a * c - 34 * b * d) ^ 2 := by ring
  rw [hrhs2, h257]; unfold biquadNorm; ring

private lemma biquadMat_adj {R : Type} [CommRing R] (a b c d : R) :
    ∃ a' b' c' d' : R,
      biquadMat a b c d * biquadMat a' b' c' d' =
        biquadMat (biquadNorm a b c d) 0 0 0 := by
  set u := a ^ 2 + 17 * b ^ 2 - 257 * c ^ 2 - 4369 * d ^ 2
  set v := -(2 * a * b - 514 * c * d)
  refine ⟨a * u + 17 * b * v, a * v + b * u, -(c * u + 17 * d * v), -(c * v + d * u), ?_⟩
  rw [biquadMat_mul]
  congr 1 <;> (simp only [u, v, biquadNorm]; ring)

private lemma biquadNorm_mul {R : Type} [CommRing R] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    biquadNorm
      (a₁ * a₂ + 17 * b₁ * b₂ + 257 * c₁ * c₂ + 4369 * d₁ * d₂)
      (a₁ * b₂ + b₁ * a₂ + 257 * c₁ * d₂ + 257 * d₁ * c₂)
      (a₁ * c₂ + 17 * b₁ * d₂ + c₁ * a₂ + 17 * d₁ * b₂)
      (a₁ * d₂ + b₁ * c₂ + c₁ * b₂ + d₁ * a₂) =
    biquadNorm a₁ b₁ c₁ d₁ * biquadNorm a₂ b₂ c₂ d₂ := by
  rw [← det_biquadMat, ← biquadMat_mul, Matrix.det_mul, det_biquadMat, det_biquadMat]

private lemma nine_is_biquadNorm_of_sq {L : Type} [Field L] [CharZero L]
    (h : IsSquare (17 : L) ∨ IsSquare (257 : L) ∨ IsSquare (4369 : L)) :
    ∃ a b c d : L, biquadNorm a b c d = 9 := by
  rcases h with ⟨s, hs⟩ | ⟨s, hs⟩ | ⟨s, hs⟩
  · rw [← sq] at hs
    have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    refine ⟨2, s⁻¹, 0, 0, ?_⟩
    have hs4 : s ^ 4 = (s ^ 2) ^ 2 := by ring
    unfold biquadNorm; field_simp [hs0]; rw [hs4, ← hs]; ring
  · rw [← sq] at hs
    have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    refine ⟨2, 0, s⁻¹, 0, ?_⟩
    have hs4 : s ^ 4 = (s ^ 2) ^ 2 := by ring
    unfold biquadNorm; field_simp [hs0]; rw [hs4, ← hs]; ring
  · rw [← sq] at hs
    have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    refine ⟨2, 0, 0, s⁻¹, ?_⟩
    have hs4 : s ^ 4 = (s ^ 2) ^ 2 := by ring
    unfold biquadNorm; field_simp [hs0]; rw [hs4, ← hs]; ring

/- Proof that `9` is NOT in the image of `biquadNorm` over `ℚ` -/

private lemma three_eq_prod_three_norms_of_nine {a b c d : ℚ}
    (h : biquadNorm a b c d = 9) :
    ∃ n₁ n₂ n₃ : ℚ, 3 = n₁ * n₂ * n₃ ∧
      (∃ x y : ℚ, n₁ = x ^ 2 - 17 * y ^ 2) ∧
      (∃ x y : ℚ, n₂ = x ^ 2 - 257 * y ^ 2) ∧
      (∃ x y : ℚ, n₃ = x ^ 2 - 4369 * y ^ 2) := by
  set U := a ^ 2 + 17 * b ^ 2 - 257 * (c ^ 2 + 17 * d ^ 2)
  set V := 2 * (a * b - 257 * c * d)
  have hUV : U ^ 2 - 17 * V ^ 2 = 9 := by
    have : U ^ 2 - 17 * V ^ 2 = biquadNorm a b c d := by
      simp only [U, V, biquadNorm]; ring
    rw [this, h]
  have hstep1 : ∃ n₁ x₀ x₁ y₀ y₁ : ℚ, n₁ ≠ 0 ∧ (∃ p q : ℚ, n₁ = p ^ 2 - 17 * q ^ 2) ∧
      x₀ ^ 2 + 17 * x₁ ^ 2 - 257 * (y₀ ^ 2 + 17 * y₁ ^ 2) = 3 / n₁ ∧
      x₀ * x₁ = 257 * y₀ * y₁ := by
    by_cases hU3 : U = -3
    · have hV0 : V = 0 := by nlinarith
      refine ⟨-1, a, b, c, d, by norm_num, ⟨4, 1, by norm_num⟩, ?_, ?_⟩
      · change U = 3 / (-1); rw [hU3]; norm_num
      · have : V = 2 * (a * b - 257 * c * d) := rfl; linarith
    · set α := U + 3
      set β := V
      set D := α ^ 2 - 17 * β ^ 2
      have hD_eq : D = 6 * (U + 3) := by
        change (U + 3) ^ 2 - 17 * V ^ 2 = 6 * (U + 3); linarith
      have hD_ne : D ≠ 0 := by rw [hD_eq]; intro h0; exact hU3 (by linarith)
      set x₀ := (a * α - 17 * b * β) / D
      set x₁ := (b * α - a * β) / D
      set y₀ := (c * α - 17 * d * β) / D
      set y₁ := (d * α - c * β) / D
      have h1 : (x₀ ^ 2 + 17 * x₁ ^ 2 - 257 * (y₀ ^ 2 + 17 * y₁ ^ 2)) * D ^ 2 =
          U * (α ^ 2 + 17 * β ^ 2) - 34 * V * (α * β) := by
        simp only [x₀, x₁, y₀, y₁]; field_simp [hD_ne]; simp only [U, V]; ring
      have h2 : (x₀ * x₁ - 257 * y₀ * y₁) * D ^ 2 =
          (a * b - 257 * c * d) * (α ^ 2 + 17 * β ^ 2) - U * (α * β) := by
        simp only [x₀, x₁, y₀, y₁]; field_simp [hD_ne]; simp only [U]; ring
      have h1' : (x₀ ^ 2 + 17 * x₁ ^ 2 - 257 * (y₀ ^ 2 + 17 * y₁ ^ 2)) * D ^ 2 =
          3 * D := by
        rw [h1, hD_eq]; simp only [α, β]; linear_combination (U + 6) * hUV
      have h2' : (x₀ * x₁ - 257 * y₀ * y₁) * D ^ 2 = 0 := by
        rw [h2]
        have hab : a * b - 257 * c * d = V / 2 := by simp only [V]; ring
        rw [hab]; simp only [α, β]; linear_combination -(V / 2) * hUV
      refine ⟨D, x₀, x₁, y₀, y₁, hD_ne, ⟨α, β, rfl⟩, ?_, ?_⟩
      · rw [eq_div_iff hD_ne]
        apply mul_right_cancel₀ hD_ne
        calc (x₀ ^ 2 + 17 * x₁ ^ 2 - 257 * (y₀ ^ 2 + 17 * y₁ ^ 2)) * D * D
            = (x₀ ^ 2 + 17 * x₁ ^ 2 - 257 * (y₀ ^ 2 + 17 * y₁ ^ 2)) * D ^ 2 := by ring
          _ = 3 * D := h1'
      · have h0 := (mul_eq_zero.mp h2').resolve_right (pow_ne_zero 2 hD_ne)
        linarith
  obtain ⟨n₁, x₀, x₁, y₀, y₁, hn₁, hrep1, hnorm, horth⟩ := hstep1
  have h17_norm : ∀ m : ℚ, (∃ p q : ℚ, m = p ^ 2 - 17 * q ^ 2) →
      ∃ p q : ℚ, 17 * m = p ^ 2 - 17 * q ^ 2 := by
    rintro m ⟨p, q, rfl⟩
    exact ⟨17 * p + 68 * q, 4 * p + 17 * q, by ring⟩
  have h17_div : ∀ m : ℚ, (∃ p q : ℚ, m = p ^ 2 - 17 * q ^ 2) →
      ∃ p q : ℚ, m / 17 = p ^ 2 - 17 * q ^ 2 := by
    rintro m ⟨p, q, rfl⟩
    obtain ⟨p', q', h'⟩ := h17_norm (p ^ 2 - 17 * q ^ 2) ⟨p, q, rfl⟩
    exact ⟨p' / 17, q' / 17, by field_simp; linarith⟩
  by_cases hx1 : x₁ = 0
  · rw [hx1, mul_zero] at horth
    have horth' : (257 : ℚ) * (y₀ * y₁) = 0 := by linarith
    rcases mul_eq_zero.mp ((mul_eq_zero.mp horth').resolve_left (by norm_num)) with hy0 | hy1
    · refine ⟨n₁, 1, x₀ ^ 2 - 4369 * y₁ ^ 2, ?_, hrep1, ⟨1, 0, by norm_num⟩, ⟨x₀, y₁, rfl⟩⟩
      rw [hx1, hy0] at hnorm; field_simp [hn₁] at hnorm; linarith
    · refine ⟨n₁, x₀ ^ 2 - 257 * y₀ ^ 2, 1, ?_, hrep1, ⟨x₀, y₀, rfl⟩, ⟨1, 0, by norm_num⟩⟩
      rw [hx1, hy1] at hnorm; field_simp [hn₁] at hnorm; linarith
  · set s := y₀ / x₁
    have hy0_eq : y₀ = s * x₁ := by dsimp [s]; field_simp [hx1]
    have hx0_eq : x₀ = 257 * s * y₁ := by
      have : x₀ * x₁ = (257 * s * y₁) * x₁ := by linarith [horth, congrArg (257 * y₁ * ·) hy0_eq]
      exact mul_right_cancel₀ hx1 this
    have hfac : 3 / n₁ = (x₁ ^ 2 - 257 * y₁ ^ 2) * ((17 ^ 2 - 4369 * s ^ 2) / 17) := by
      rw [← hnorm, hx0_eq, hy0_eq]; ring
    refine ⟨n₁ / 17, x₁ ^ 2 - 257 * y₁ ^ 2, 17 ^ 2 - 4369 * s ^ 2, ?_,
      h17_div n₁ hrep1, ⟨x₁, y₁, rfl⟩, ⟨17, s, rfl⟩⟩
    have := congrArg (n₁ * ·) hfac
    field_simp [hn₁] at this ⊢; linarith

private lemma sq_mod_prime_of_odd_val {d : ℤ} {p : ℕ} (hp : p.Prime)
    {x y : ℚ} (hxy : x ^ 2 - (d : ℚ) * y ^ 2 ≠ 0)
    (hodd : Odd (padicValRat p (x ^ 2 - (d : ℚ) * y ^ 2))) :
    IsSquare ((d : ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, v, w, hw0, hx, hy⟩ : ∃ u v : ℤ, ∃ w : ℕ, w ≠ 0 ∧
      x = (u : ℚ) / w ∧ y = (v : ℚ) / w := by
    refine ⟨x.num * y.den, y.num * x.den, x.den * y.den,
      mul_ne_zero x.pos.ne' y.pos.ne', ?_, ?_⟩
    · have hx0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.pos.ne'
      have hy0 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.pos.ne'
      conv_lhs => rw [← Rat.num_div_den x]
      push_cast; field_simp [hx0, hy0]
    · have hx0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.pos.ne'
      have hy0 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.pos.ne'
      conv_lhs => rw [← Rat.num_div_den y]
      push_cast; field_simp [hx0, hy0]
  have hnum_ne : u ^ 2 - d * v ^ 2 ≠ 0 := by
    intro h0; apply hxy; rw [hx, hy]
    have hwq : (w : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hw0
    field_simp [hwq]; exact_mod_cast h0
  have hval_eq : padicValRat p (x ^ 2 - (d : ℚ) * y ^ 2) =
      (padicValInt p (u ^ 2 - d * v ^ 2) : ℤ) - 2 * (padicValNat p w : ℤ) := by
    have hwq : (w : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hw0
    have hrw : x ^ 2 - (d : ℚ) * y ^ 2 = ((u ^ 2 - d * v ^ 2 : ℤ) : ℚ) / ((w : ℚ) ^ 2) := by
      rw [hx, hy]; push_cast; field_simp [hwq]
    rw [hrw, padicValRat.div (by exact_mod_cast hnum_ne) (pow_ne_zero 2 hwq),
      padicValRat.of_int, sq (w : ℚ), padicValRat.mul hwq hwq, padicValRat.of_nat]
    ring
  have hodd_int : Odd (padicValInt p (u ^ 2 - d * v ^ 2)) := by
    rw [hval_eq] at hodd
    obtain ⟨k, hk⟩ := hodd
    have hnat : (padicValInt p (u ^ 2 - d * v ^ 2) : ℤ) = 2 * (k + padicValNat p w) + 1 := by
      linarith
    exact ⟨(k + padicValNat p w).toNat, by omega⟩
  set g := Int.gcd u v
  have hg_pos : 0 < g := Nat.pos_of_ne_zero (fun hg0 => by
    have ⟨hu0, hv0⟩ := Int.gcd_eq_zero_iff.mp hg0
    exact hnum_ne (by simp [hu0, hv0]))
  obtain ⟨u', hu'⟩ : (g : ℤ) ∣ u := Int.gcd_dvd_left u v
  obtain ⟨v', hv'⟩ : (g : ℤ) ∣ v := Int.gcd_dvd_right u v
  have hcop : ¬ ((p : ℤ) ∣ u' ∧ (p : ℤ) ∣ v') := by
    rintro ⟨hpu, hpv⟩
    have hpg : (g : ℤ) * p ∣ (g : ℤ) :=
      dvd_gcd (by rw [hu']; exact mul_dvd_mul_left (g : ℤ) hpu)
        (by rw [hv']; exact mul_dvd_mul_left (g : ℤ) hpv)
    have hle := Int.le_of_dvd (by exact_mod_cast hg_pos) hpg
    have hp1 : (1 : ℤ) < p := by exact_mod_cast hp.one_lt
    nlinarith
  have hnum' : u' ^ 2 - d * v' ^ 2 ≠ 0 := by
    intro h0; apply hnum_ne; rw [hu', hv']
    calc ((g : ℤ) * u') ^ 2 - d * ((g : ℤ) * v') ^ 2
        = (g : ℤ) ^ 2 * (u' ^ 2 - d * v' ^ 2) := by ring
      _ = 0 := by rw [h0, mul_zero]
  have hodd' : 0 < padicValInt p (u' ^ 2 - d * v' ^ 2) := by
    have hfac : u ^ 2 - d * v ^ 2 = (g : ℤ) ^ 2 * (u' ^ 2 - d * v' ^ 2) := by
      rw [hu', hv']; ring
    have hg_ne : (g : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    rw [hfac, padicValInt.mul (pow_ne_zero 2 hg_ne) hnum', sq (g : ℤ),
      padicValInt.mul hg_ne hg_ne] at hodd_int
    obtain ⟨k, hk⟩ := hodd_int; omega
  have hpdvd : (p : ℤ) ∣ u' ^ 2 - d * v' ^ 2 := by
    by_contra hnd
    exact hodd'.ne' (padicValInt.eq_zero_of_not_dvd hnd)
  have hmod0 : ((u' : ZMod p)) ^ 2 - (d : ZMod p) * (v' : ZMod p) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpdvd
    push_cast at this; exact this
  by_cases hv0 : (v' : ZMod p) = 0
  · have hpv : (p : ℤ) ∣ v' := (ZMod.intCast_zmod_eq_zero_iff_dvd v' p).mp hv0
    simp [hv0] at hmod0
    have hu0 : (u' : ZMod p) = 0 := hmod0
    have hpu : (p : ℤ) ∣ u' := (ZMod.intCast_zmod_eq_zero_iff_dvd u' p).mp hu0
    exact absurd ⟨hpu, hpv⟩ hcop
  · refine ⟨(u' : ZMod p) * (v' : ZMod p)⁻¹, ?_⟩
    have heq : (d : ZMod p) * (v' : ZMod p) ^ 2 = (u' : ZMod p) ^ 2 :=
      (sub_eq_zero.mp hmod0).symm
    calc (d : ZMod p) = (d : ZMod p) * (v' : ZMod p) ^ 2 * ((v' : ZMod p)⁻¹) ^ 2 := by
          field_simp [hv0]
      _ = ((u' : ZMod p) * (v' : ZMod p)⁻¹) * ((u' : ZMod p) * (v' : ZMod p)⁻¹) := by
          rw [heq]; ring

private lemma zmod17_eq_of_dvd (a b : ℤ) (h : (17 : ℤ) ∣ a - b) :
    (a : ZMod 17) = (b : ZMod 17) := by
  rw [← sub_eq_zero]
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) 17).mpr h

private lemma not_isSquare_zmod17_three : ¬ IsSquare (3 : ZMod 17) := by
  rintro ⟨r, hr⟩
  have h0 : (((r.val : ℤ) * r.val - 3 : ℤ) : ZMod 17) = 0 := by
    push_cast; simp [← hr]
  have hd : (17 : ℤ) ∣ (r.val : ℤ) * r.val - 3 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).mp h0
  have hlt : r.val < 17 := ZMod.val_lt r
  interval_cases h : r.val <;> omega

private lemma isSquare_zmod17_neg1 : IsSquare (-1 : ZMod 17) :=
  ⟨4, by have h := zmod17_eq_of_dvd (-1) (4 * 4) (by norm_num); push_cast at h; exact h⟩

private lemma isSquare_zmod17_2 : IsSquare (2 : ZMod 17) :=
  ⟨6, by have h := zmod17_eq_of_dvd 2 (6 * 6) (by norm_num); push_cast at h; exact h⟩

private lemma isSquare_zmod17_257 : IsSquare (257 : ZMod 17) :=
  ⟨6, by have h := zmod17_eq_of_dvd 257 (6 * 6) (by norm_num); push_cast at h; exact h⟩

private lemma isSquare_zmod17_neg257 : IsSquare (-257 : ZMod 17) :=
  ⟨7, by have h := zmod17_eq_of_dvd (-257) (7 * 7) (by norm_num); push_cast at h; exact h⟩

private def chi17Nat (n : ℕ) : ℤ :=
  if n = 0 then 0
  else
    letI : Fact (Nat.Prime 17) := ⟨prime_17⟩
    legendreSym 17 ((n / 17 ^ padicValNat 17 n : ℕ) : ℤ)

private lemma chi17Nat_of_not_dvd {n : ℕ} (hn : ¬ 17 ∣ n) :
    chi17Nat n = (letI : Fact (Nat.Prime 17) := ⟨prime_17⟩; legendreSym 17 (n : ℤ)) := by
  have : Fact (Nat.Prime 17) := ⟨prime_17⟩
  have hn0 : n ≠ 0 := fun h => hn (h ▸ dvd_zero 17)
  have hv0 : padicValNat 17 n = 0 := padicValNat.eq_zero_of_not_dvd hn
  simp [chi17Nat, hn0, hv0]

private lemma chi17Nat_17 : chi17Nat 17 = 1 := by
  have : Fact (Nat.Prime 17) := ⟨prime_17⟩
  simp [chi17Nat]

private lemma chi17Nat_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    chi17Nat (a * b) = chi17Nat a * chi17Nat b := by
  have : Fact (Nat.Prime 17) := ⟨prime_17⟩
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have hda : 17 ^ padicValNat 17 a ∣ a := pow_padicValNat_dvd
  have hdb : 17 ^ padicValNat 17 b ∣ b := pow_padicValNat_dvd
  set a' := a / 17 ^ padicValNat 17 a
  set b' := b / 17 ^ padicValNat 17 b
  have ha_eq : a = 17 ^ padicValNat 17 a * a' := (Nat.mul_div_cancel' hda).symm
  have hb_eq : b = 17 ^ padicValNat 17 b * b' := (Nat.mul_div_cancel' hdb).symm
  have hvab : padicValNat 17 (a * b) = padicValNat 17 a + padicValNat 17 b :=
    padicValNat.mul ha hb
  have hdiv : a * b / 17 ^ padicValNat 17 (a * b) = a' * b' := by
    rw [hvab]
    have : a * b = 17 ^ (padicValNat 17 a + padicValNat 17 b) * (a' * b') := by
      conv_lhs => rw [ha_eq, hb_eq]
      ring
    rw [this, Nat.mul_div_cancel_left _ (by positivity)]
  simp only [chi17Nat, hab, ha, hb, ↓reduceIte, hdiv, a', b']
  push_cast
  exact legendreSym.mul 17 _ _

private lemma chi17Nat_unit {n : ℕ} (hn : n ≠ 0) :
    chi17Nat n = 1 ∨ chi17Nat n = -1 := by
  have : Fact (Nat.Prime 17) := ⟨prime_17⟩
  set m := n / 17 ^ padicValNat 17 n
  have hndvd : ¬ 17 ∣ m := by
    intro hd
    have hmul : 17 ^ (padicValNat 17 n + 1) ∣ n := by
      have hn_eq : n = 17 ^ padicValNat 17 n * m :=
        (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
      obtain ⟨k, hk⟩ := hd
      refine ⟨k, ?_⟩
      rw [pow_succ, mul_assoc, ← hk, ← hn_eq]
    have := (padicValNat_dvd_iff_le hn).mp hmul
    omega
  have hne0 : ((m : ℤ) : ZMod 17) ≠ 0 := by
    intro h0
    apply hndvd
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (m : ℤ) 17).mp h0
    exact_mod_cast this
  simp only [chi17Nat, hn, ↓reduceIte]
  exact legendreSym.eq_one_or_neg_one 17 hne0

private def chi17Rat (q : ℚ) : ℤ :=
  chi17Nat q.num.natAbs * chi17Nat q.den

private lemma chi17Rat_mul {q₁ q₂ : ℚ} (h1 : q₁ ≠ 0) (h2 : q₂ ≠ 0) :
    chi17Rat (q₁ * q₂) = chi17Rat q₁ * chi17Rat q₂ := by
  have h12 : q₁ * q₂ ≠ 0 := mul_ne_zero h1 h2
  have hcross : (q₁ * q₂).num.natAbs * (q₁.den * q₂.den) =
      (q₁.num.natAbs * q₂.num.natAbs) * (q₁ * q₂).den := by
    have hq : ((q₁ * q₂).num : ℤ) * ((q₁.den * q₂.den : ℕ) : ℤ) =
        (q₁.num * q₂.num) * ((q₁ * q₂).den : ℤ) := by
      have hr : ((q₁ * q₂).num : ℚ) / (q₁ * q₂).den =
          (q₁.num : ℚ) / q₁.den * ((q₂.num : ℚ) / q₂.den) := by
        simp [Rat.num_div_den]
      have hd1 : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.pos.ne'
      have hd2 : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.pos.ne'
      have hd12 : ((q₁ * q₂).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q₁ * q₂).pos.ne'
      rw [div_mul_div_comm, div_eq_div_iff hd12 (mul_ne_zero hd1 hd2)] at hr
      exact_mod_cast hr
    have := congrArg Int.natAbs hq
    simpa [Int.natAbs_mul, Nat.mul_assoc] using this
  have hna1 : q₁.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr h1)
  have hna2 : q₂.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr h2)
  have hna12 : (q₁ * q₂).num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr h12)
  have hc := congrArg chi17Nat hcross
  rw [chi17Nat_mul hna12 (mul_ne_zero q₁.pos.ne' q₂.pos.ne'),
    chi17Nat_mul q₁.pos.ne' q₂.pos.ne',
    chi17Nat_mul (mul_ne_zero hna1 hna2) (q₁ * q₂).pos.ne',
    chi17Nat_mul hna1 hna2] at hc
  have hu : (chi17Nat (q₁ * q₂).den) ^ 2 = 1 := by
    rcases chi17Nat_unit (q₁ * q₂).pos.ne' with h | h <;> simp [h]
  have hu1 : (chi17Nat q₁.den) ^ 2 = 1 := by
    rcases chi17Nat_unit q₁.pos.ne' with h | h <;> simp [h]
  have hu2 : (chi17Nat q₂.den) ^ 2 = 1 := by
    rcases chi17Nat_unit q₂.pos.ne' with h | h <;> simp [h]
  unfold chi17Rat
  calc chi17Nat (q₁ * q₂).num.natAbs * chi17Nat (q₁ * q₂).den
      = chi17Nat (q₁ * q₂).num.natAbs * (chi17Nat q₁.den * chi17Nat q₂.den) *
          (chi17Nat q₁.den * chi17Nat q₂.den * chi17Nat (q₁ * q₂).den) := by
        linear_combination
          -chi17Nat (q₁ * q₂).num.natAbs * chi17Nat (q₁ * q₂).den *
            (chi17Nat q₂.den ^ 2 * hu1 + hu2)
    _ = (chi17Nat q₁.num.natAbs * chi17Nat q₁.den) *
          (chi17Nat q₂.num.natAbs * chi17Nat q₂.den) := by
        rw [hc]
        linear_combination
          chi17Nat q₁.num.natAbs * chi17Nat q₂.num.natAbs *
            chi17Nat q₁.den * chi17Nat q₂.den * hu

private lemma chi17Int_norm17 {c : ℤ} (hc : IsSquare ((-c : ZMod 17)))
    (hc_nz : (-c : ZMod 17) ≠ 0)
    {x y : ℚ} (hxy : x ^ 2 - 17 * (c : ℚ) * y ^ 2 ≠ 0) :
    chi17Rat (x ^ 2 - 17 * (c : ℚ) * y ^ 2) = 1 := by
  have : Fact (Nat.Prime 17) := ⟨prime_17⟩
  have hsq_nat : ∀ k : ℕ, k ≠ 0 → chi17Nat (k ^ 2) = 1 := by
    intro k hk
    rw [sq, chi17Nat_mul hk hk]
    rcases chi17Nat_unit hk with h | h <;> simp [h]
  have hint : ∀ (u v : ℤ), u ^ 2 - 17 * c * v ^ 2 ≠ 0 →
      chi17Nat (u ^ 2 - 17 * c * v ^ 2).natAbs = 1 := by
    intro u v
    induction hN : (u ^ 2 - 17 * c * v ^ 2).natAbs using Nat.strong_induction_on
      generalizing u v with
    | h N ih =>
      intro hne
      by_cases h17u : (17 : ℤ) ∣ u
      · obtain ⟨u₁, rfl⟩ := h17u
        have hfac : (17 * u₁) ^ 2 - 17 * c * v ^ 2 = 17 * (v ^ 2 - 17 * u₁ ^ 2) * (-1) +
            17 * ((1 - c) * v ^ 2) := by ring
        have hfac' : (17 * u₁) ^ 2 - 17 * c * v ^ 2 = 17 * (17 * u₁ ^ 2 - c * v ^ 2) := by ring
        by_cases h17v : (17 : ℤ) ∣ v
        · obtain ⟨v₁, rfl⟩ := h17v
          have h2 : (17 * u₁) ^ 2 - 17 * c * (17 * v₁) ^ 2 =
              17 ^ 2 * (u₁ ^ 2 - 17 * c * v₁ ^ 2) := by ring
          have hne1 : u₁ ^ 2 - 17 * c * v₁ ^ 2 ≠ 0 := fun h0 => hne (by rw [h2, h0, mul_zero])
          have hna : N = 17 ^ 2 * (u₁ ^ 2 - 17 * c * v₁ ^ 2).natAbs := by
            rw [← hN, h2, Int.natAbs_mul]; rfl
          have hpos : 0 < (u₁ ^ 2 - 17 * c * v₁ ^ 2).natAbs := Int.natAbs_pos.mpr hne1
          rw [hna, chi17Nat_mul (by norm_num) hpos.ne', hsq_nat 17 (by norm_num), one_mul]
          exact ih (u₁ ^ 2 - 17 * c * v₁ ^ 2).natAbs (by rw [hna]; omega) u₁ v₁ rfl hne1
        · set M := 17 * u₁ ^ 2 - c * v ^ 2
          have hM_ne : M ≠ 0 := fun h0 => hne (by rw [hfac', h0, mul_zero])
          have hM_sq : IsSquare ((M : ZMod 17)) := by
            have : (M : ZMod 17) = (-c : ZMod 17) * (v : ZMod 17) ^ 2 := by
              dsimp [M]; push_cast
              have h17z : (17 : ZMod 17) = 0 := by exact_mod_cast ZMod.natCast_self 17
              rw [h17z]; ring
            rw [this]
            exact hc.mul ⟨(v : ZMod 17), by ring⟩
          have hM_nz : (M : ZMod 17) ≠ 0 := by
            intro h0

            have : (-c : ZMod 17) * (v : ZMod 17) ^ 2 = 0 := by
              have h17z : (17 : ZMod 17) = 0 := by exact_mod_cast ZMod.natCast_self 17
              dsimp [M] at h0; push_cast at h0; rw [h17z] at h0; linear_combination h0
            have hv0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp this).resolve_left hc_nz)
            exact h17v ((ZMod.intCast_zmod_eq_zero_iff_dvd v 17).mp hv0)
          have hndvdM : ¬ 17 ∣ M.natAbs := by
            intro hd
            apply hM_nz
            rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
            exact Int.natCast_dvd.mpr hd
          have hna : N = 17 * M.natAbs := by rw [← hN, hfac', Int.natAbs_mul]; rfl
          rw [hna, chi17Nat_mul (by norm_num) (Int.natAbs_ne_zero.mpr hM_ne),
            chi17Nat_17, one_mul, chi17Nat_of_not_dvd hndvdM]
          rcases le_or_gt 0 M with hpos | hneg
          · have hMeq : ((M.natAbs : ℕ) : ℤ) = M := Int.natAbs_of_nonneg hpos
            rw [hMeq]
            exact (legendreSym.eq_one_iff 17 hM_nz).mpr hM_sq
          · have hMeq : ((M.natAbs : ℕ) : ℤ) = -M := Int.ofNat_natAbs_of_nonpos hneg.le
            rw [hMeq]
            refine (legendreSym.eq_one_iff 17 (by simpa using hM_nz)).mpr ?_
            simpa using isSquare_zmod17_neg1.mul hM_sq
      · set M := u ^ 2 - 17 * c * v ^ 2
        have hM_sq : IsSquare ((M : ZMod 17)) := by
          have h17z : (17 : ZMod 17) = 0 := by exact_mod_cast ZMod.natCast_self 17
          have : (M : ZMod 17) = (u : ZMod 17) ^ 2 := by
            dsimp [M]; push_cast; rw [h17z]; ring
          rw [this]; exact ⟨(u : ZMod 17), by ring⟩
        have hM_nz : (M : ZMod 17) ≠ 0 := by
          intro h0
          have h17z : (17 : ZMod 17) = 0 := by exact_mod_cast ZMod.natCast_self 17
          have : (u : ZMod 17) ^ 2 = 0 := by
            dsimp [M] at h0; push_cast at h0; rw [h17z] at h0; linear_combination h0
          exact h17u ((ZMod.intCast_zmod_eq_zero_iff_dvd u 17).mp (eq_zero_of_pow_eq_zero this))
        have hndvdM : ¬ 17 ∣ M.natAbs := fun hd =>
          hM_nz ((ZMod.intCast_zmod_eq_zero_iff_dvd M 17).mpr (Int.natCast_dvd.mpr hd))
        rw [← hN, chi17Nat_of_not_dvd hndvdM]
        rcases le_or_gt 0 M with hpos | hneg
        · rw [Int.natAbs_of_nonneg hpos]
          exact (legendreSym.eq_one_iff 17 hM_nz).mpr hM_sq
        · rw [Int.ofNat_natAbs_of_nonpos hneg.le]
          refine (legendreSym.eq_one_iff 17 (by simpa using hM_nz)).mpr ?_
          simpa using isSquare_zmod17_neg1.mul hM_sq
  set u : ℤ := x.num * y.den
  set v : ℤ := y.num * x.den
  set w : ℕ := x.den * y.den
  have hw0 : w ≠ 0 := mul_ne_zero x.pos.ne' y.pos.ne'
  have hrw : (x ^ 2 - 17 * (c : ℚ) * y ^ 2) * ((w ^ 2 : ℕ) : ℚ) =
      ((u ^ 2 - 17 * c * v ^ 2 : ℤ) : ℚ) := by
    have hx : x = (u : ℚ) / w := by
      rw [← Rat.num_div_den x]; simp only [u, w]; push_cast
      field_simp [x.pos.ne', y.pos.ne']
    have hy : y = (v : ℚ) / w := by
      rw [← Rat.num_div_den y]; simp only [v, w]; push_cast
      field_simp [x.pos.ne', y.pos.ne']
    have hwq : (w : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hw0
    rw [hx, hy]; push_cast; field_simp [hwq]
  have hw2q : ((w ^ 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero 2 hw0)
  have h1 := congrArg chi17Rat hrw
  rw [chi17Rat_mul hxy hw2q] at h1
  have hcw : chi17Rat ((w ^ 2 : ℕ) : ℚ) = 1 := by
    unfold chi17Rat
    simp [hsq_nat w hw0, chi17Nat_of_not_dvd (show ¬ 17 ∣ 1 by norm_num)]
  have hcrhs : chi17Rat ((u ^ 2 - 17 * c * v ^ 2 : ℤ) : ℚ) = 1 := by
    have hne_int : u ^ 2 - 17 * c * v ^ 2 ≠ 0 := by
      intro h0; exact mul_ne_zero hxy hw2q (by rw [hrw, h0]; simp)
    set K : ℤ := u ^ 2 - 17 * c * v ^ 2
    change chi17Rat (K : ℚ) = 1
    unfold chi17Rat
    rw [Rat.num_intCast, Rat.den_intCast, hint u v hne_int,
      chi17Nat_of_not_dvd (show ¬ 17 ∣ 1 by norm_num)]
    simp
  rw [hcw, mul_one, hcrhs] at h1
  exact h1

private theorem nine_not_biquadNorm_rat : ¬ ∃ a b c d : ℚ, biquadNorm a b c d = 9 := by
  have : Fact (Nat.Prime 17) := ⟨prime_17⟩
  rintro ⟨a, b, c, d, h⟩
  obtain ⟨n₁, n₂, n₃, h3, ⟨x₁, y₁, rfl⟩, ⟨x₂, y₂, rfl⟩, ⟨x₃, y₃, rfl⟩⟩ :=
    three_eq_prod_three_norms_of_nine h
  set m₁ := x₁ ^ 2 - 17 * y₁ ^ 2
  set m₂ := x₂ ^ 2 - 257 * y₂ ^ 2
  set m₃ := x₃ ^ 2 - 4369 * y₃ ^ 2
  have hm1 : m₁ ≠ 0 := fun h0 => by simp [m₁, h0] at h3
  have hm2 : m₂ ≠ 0 := fun h0 => by simp [m₂, h0] at h3
  have hm3 : m₃ ≠ 0 := fun h0 => by simp [m₃, h0] at h3
  have hc1 : chi17Rat m₁ = 1 := by
    have h1nz : (-(1 : ℤ) : ZMod 17) ≠ 0 := fun h0 => by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (-1) 17).mp (by push_cast; exact h0); omega
    simpa [m₁] using chi17Int_norm17 (c := 1) (by simpa using isSquare_zmod17_neg1) h1nz
      (by simpa [m₁] using hm1)
  have hc3 : chi17Rat m₃ = 1 := by
    have h257nz : (-(257 : ℤ) : ZMod 17) ≠ 0 := fun h0 => by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (-257) 17).mp (by simpa using h0); omega
    have h3eq : m₃ = x₃ ^ 2 - 17 * ((257 : ℤ) : ℚ) * y₃ ^ 2 := by simp only [m₃]; norm_num
    rw [h3eq]
    exact chi17Int_norm17 (c := 257) (by simpa using isSquare_zmod17_neg257) h257nz
      (h3eq ▸ hm3)
  have hprime_chi : ∀ p : ℕ, p.Prime → Odd (padicValRat p m₂) → chi17Nat p = 1 := by
    intro p hp hodd
    by_cases hp2 : p = 2
    · subst hp2
      rw [chi17Nat_of_not_dvd (by norm_num)]
      have h2nz : ((2 : ℤ) : ZMod 17) ≠ 0 := fun h0 => by
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 17).mp h0; omega
      exact (legendreSym.eq_one_iff 17 h2nz).mpr isSquare_zmod17_2
    by_cases hp17 : p = 17
    · subst hp17; exact chi17Nat_17
    by_cases hp257 : p = 257
    · subst hp257
      rw [chi17Nat_of_not_dvd (by norm_num)]
      have h2nz : ((2 : ℤ) : ZMod 17) ≠ 0 := fun h0 => by
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 17).mp h0; omega
      exact (legendreSym.eq_one_iff 17 h2nz).mpr isSquare_zmod17_257
    have : Fact p.Prime := ⟨hp⟩
    have hsq257 : IsSquare ((257 : ZMod p)) :=
      by simpa using sq_mod_prime_of_odd_val (d :=
        257) hp (by simpa [m₂] using hm2) (by simpa [m₂] using hodd)
    have hp3 : p ≠ 3 := by
      rintro rfl
      obtain ⟨r, hr⟩ := hsq257
      have h0 : (((r.val : ℤ) * r.val - 257 : ℤ) : ZMod 3) = 0 := by
        push_cast; simp [← hr]
      have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h0
      have hlt : r.val < 3 := ZMod.val_lt r
      interval_cases h : r.val <;> omega
    have hsum : padicValRat p m₁ + padicValRat p m₂ + padicValRat p m₃ = 0 := by
      have hv3 : padicValRat p 3 = 0 := by
        rw [show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
          padicValNat.eq_zero_of_not_dvd
            (fun hd => hp3 ((Nat.prime_three.dvd_iff_eq hp.ne_one).mp hd).symm)]
        rfl
      rw [← hv3, h3, padicValRat.mul (mul_ne_zero hm1 hm2) hm3, padicValRat.mul hm1 hm2]
    have hodd13 : Odd (padicValRat p m₁) ∨ Odd (padicValRat p m₃) := by
      by_contra hno
      have he1 : Even (padicValRat p m₁) := Int.not_odd_iff_even.mp (fun h => hno (Or.inl h))
      have he3 : Even (padicValRat p m₃) := Int.not_odd_iff_even.mp (fun h => hno (Or.inr h))
      obtain ⟨k₁, hk₁⟩ := he1; obtain ⟨k₂, hk₂⟩ := hodd; obtain ⟨k₃, hk₃⟩ := he3
      omega
    have hsq17 : IsSquare ((17 : ZMod p)) := by
      rcases hodd13 with ho1 | ho3
      · simpa using sq_mod_prime_of_odd_val (d :=
        17) hp (by simpa [m₁] using hm1) (by simpa [m₁] using ho1)
      · have hsq4369 : IsSquare ((4369 : ZMod p)) :=
          by simpa using sq_mod_prime_of_odd_val (d :=
            4369) hp (by simpa [m₃] using hm3) (by simpa [m₃] using ho3)
        obtain ⟨u, hu⟩ := hsq257
        obtain ⟨v, hv⟩ := hsq4369
        have hu0 : u ≠ 0 := by
          rintro rfl; simp at hu
          have hd : p ∣ 257 := by
            exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd 257 p).mp (by push_cast; exact hu)
          exact hp257 (((prime_257).dvd_iff_eq hp.ne_one).mp hd).symm
        refine ⟨v * u⁻¹, ?_⟩
        have hmul : (17 : ZMod p) * u ^ 2 = v ^ 2 := by
          rw [sq, ← hu, sq, ← hv]; norm_num
        calc (17 : ZMod p) = (17 : ZMod p) * u ^ 2 * (u⁻¹) ^ 2 := by field_simp [hu0]
          _ = (v * u⁻¹) * (v * u⁻¹) := by rw [hmul]; ring
    have hp_ndvd : ¬ 17 ∣ p := fun hd => hp17 ((hp.dvd_iff_eq (by norm_num)).mp hd)
    rw [chi17Nat_of_not_dvd hp_ndvd]
    have hleg1 : legendreSym p 17 = 1 := by
      refine (legendreSym.eq_one_iff p ?_).mpr (by simpa using hsq17)
      intro h0
      have hd : p ∣ 17 := by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd 17 p).mp h0
      exact hp17 (((prime_17).dvd_iff_eq hp.ne_one).mp hd).symm
    have hqr := legendreSym.quadratic_reciprocity' hp2 (by norm_num : (17 : ℕ) ≠ 2)
    have h17_half : (17 : ℕ) / 2 = 8 := by norm_num
    have hpow1 : (-1 : ℤ) ^ ((p / 2) * (17 / 2)) = 1 := by
      rw [h17_half, show p / 2 * 8 = 2 * (4 * (p / 2)) by ring, pow_mul]; norm_num
    rw [hpow1, one_mul] at hqr
    rwa [hqr]
  have hnat_prod : ∀ N : ℕ, N ≠ 0 →
      (∀ p : ℕ, p.Prime → Odd (padicValNat p N) → chi17Nat p = 1) →
      chi17Nat N = 1 := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro hN0 hall
      by_cases hN1 : N = 1
      · subst hN1
        rw [chi17Nat_of_not_dvd (by norm_num)]; simp
      set p := N.minFac
      have hp : p.Prime := Nat.minFac_prime hN1
      have : Fact p.Prime := ⟨hp⟩
      set e := padicValNat p N
      have he_pos : 0 < e := one_le_padicValNat_of_dvd hN0 (Nat.minFac_dvd N)
      set M := N / p ^ e
      have hN_eq : N = p ^ e * M := (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
      have hM0 : M ≠ 0 := fun h0 => hN0 (by rw [hN_eq, h0, mul_zero])
      have hM_lt : M < N := by
        have hp_gt : 1 < p ^ e := one_lt_pow₀ hp.one_lt he_pos.ne'
        conv_rhs => rw [hN_eq]
        exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hM0) hp_gt
      have hpe_chi : chi17Nat (p ^ e) = 1 := by
        have hpow : ∀ k : ℕ, chi17Nat (p ^ k) = (chi17Nat p) ^ k := by
          intro k; induction k with
          | zero => rw [pow_zero, pow_zero, chi17Nat_of_not_dvd (by norm_num)]; simp
          | succ k ihk =>
              rw [pow_succ, chi17Nat_mul (pow_ne_zero k hp.ne_zero) hp.ne_zero, ihk, pow_succ]
        rw [hpow e]
        rcases Nat.even_or_odd e with ⟨k, hk⟩ | hodd
        · rw [hk, ← two_mul, pow_mul]
          rcases chi17Nat_unit hp.ne_zero with hu | hu <;> simp [hu]
        · rw [hall p hp hodd, one_pow]
      have hM_all : ∀ q : ℕ, q.Prime → Odd (padicValNat q M) → chi17Nat q = 1 := by
        intro q hq hoq
        have : Fact q.Prime := ⟨hq⟩
        have hqne : q ≠ p := by
          rintro rfl
          have hndvd : ¬ p ∣ M := by
            intro hd
            obtain ⟨t, ht⟩ := hd
            have : p ^ (e + 1) ∣ N := ⟨t, by rw [hN_eq, ht]; ring⟩
            have := (padicValNat_dvd_iff_le hN0).mp this
            omega
          rw [padicValNat.eq_zero_of_not_dvd hndvd] at hoq
          exact Nat.not_odd_zero hoq
        apply hall q hq
        rw [hN_eq, padicValNat.mul (pow_ne_zero e hp.ne_zero) hM0,
          padicValNat.eq_zero_of_not_dvd
            (fun hd => hqne ((hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hd)).symm),
          zero_add]
        exact hoq
      rw [hN_eq, chi17Nat_mul (pow_ne_zero e hp.ne_zero) hM0, hpe_chi, one_mul]
      exact ih M hM_lt hM0 hM_all
  have hc2 : chi17Rat m₂ = 1 := by
    have hcop_nd : Nat.Coprime m₂.num.natAbs m₂.den := m₂.reduced
    have hna0 : m₂.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hm2)
    have hval_split : ∀ p : ℕ, p.Prime →
        padicValRat p m₂ = (padicValNat p m₂.num.natAbs : ℤ) - (padicValNat p m₂.den : ℤ) := by
      intro p hp
      have : Fact p.Prime := ⟨hp⟩
      conv_lhs => rw [← Rat.num_div_den m₂]
      rw [padicValRat.div (by exact_mod_cast Rat.num_ne_zero.mpr hm2)
          (Nat.cast_ne_zero.mpr m₂.pos.ne'),
        padicValRat.of_int, padicValInt, padicValRat.of_nat]
    have hnum_chi : chi17Nat m₂.num.natAbs = 1 := by
      refine hnat_prod _ hna0 (fun p hp ho => hprime_chi p hp ?_)
      have hnd : ¬ p ∣ m₂.den := fun hd =>
        hp.not_isUnit (Nat.dvd_one.mp (hcop_nd.gcd_eq_one ▸
          Nat.dvd_gcd (dvd_of_one_le_padicValNat (by obtain ⟨k, hk⟩ := ho; omega)) hd)
          |> isUnit_iff_eq_one.mpr)
      rw [hval_split p hp, padicValNat.eq_zero_of_not_dvd hnd]
      simpa using ho
    have hden_chi : chi17Nat m₂.den = 1 := by
      refine hnat_prod _ m₂.pos.ne' (fun p hp ho => hprime_chi p hp ?_)
      have hnn : ¬ p ∣ m₂.num.natAbs := fun hd =>
        hp.not_isUnit (isUnit_iff_eq_one.mpr (Nat.dvd_one.mp (hcop_nd.gcd_eq_one ▸
          Nat.dvd_gcd hd (dvd_of_one_le_padicValNat (by obtain ⟨k, hk⟩ := ho; omega)))))
      rw [hval_split p hp, padicValNat.eq_zero_of_not_dvd hnn, Nat.cast_zero, zero_sub, odd_neg]
      exact_mod_cast ho
    unfold chi17Rat; rw [hnum_chi, hden_chi, mul_one]
  have hc3_val : chi17Rat 3 = 1 := by
    rw [h3, chi17Rat_mul (mul_ne_zero hm1 hm2) hm3, chi17Rat_mul hm1 hm2, hc1, hc2, hc3]
    norm_num
  have hc3_neg : chi17Rat 3 = -1 := by
    unfold chi17Rat
    have h1 : chi17Nat 3 = -1 := by
      rw [chi17Nat_of_not_dvd (by norm_num)]
      exact (legendreSym.eq_neg_one_iff 17).mpr (by simpa using not_isSquare_zmod17_three)
    have h2 : chi17Nat 1 = 1 := by rw [chi17Nat_of_not_dvd (by norm_num)]; simp
    change chi17Nat 3 * chi17Nat 1 = -1
    rw [h1, h2]; norm_num
  linarith

/- Proof that `9` IS in the image of `biquadNorm` over EVERY `F` containing `√M`
   with `M > 1` squarefree, `M % 4 = 1`, `M % 3 = 2` -/

private lemma exists_unit_with_legendre (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1) :
    ∃ r : ℕ, Nat.Coprime r p ∧
      (letI : Fact p.Prime := ⟨hp⟩; legendreSym p (r : ℤ) = ε) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hε with rfl | rfl
  · exact ⟨1, Nat.coprime_one_left p, by simp⟩
  · obtain ⟨z, hz⟩ := FiniteField.exists_nonsquare (F := ZMod p)
      (by simpa [ZMod.ringChar_zmod_n] using hp2)
    have hz0 : z ≠ 0 := by rintro rfl; exact hz ⟨0, by simp⟩
    refine ⟨z.val, ?_, ?_⟩
    · refine (hp.coprime_iff_not_dvd.mpr fun hd => hz0 ?_).symm
      have : ((z.val : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff z.val p).mpr hd
      simpa using this
    · refine (legendreSym.eq_neg_one_iff p).mpr ?_
      simpa using hz

private lemma coprime_of_modeq {x y n : ℕ} (h : x ≡ y [MOD n]) (hc : Nat.Coprime y n) :
    Nat.Coprime x n := by
  rw [Nat.Coprime, Nat.ModEq.gcd_eq h]; exact hc

private lemma crt_coprime_list :
    ∀ (m : ℕ), Squarefree m → Odd m →
      ∀ (target : ∀ p : ℕ, p.Prime → p ∣ m → ℤ),
        (∀ p hp hd, target p hp hd = 1 ∨ target p hp hd = -1) →
        ∃ r : ℕ, Nat.Coprime r m ∧
          ∀ p (hp : p.Prime) (hd : p ∣ m),
            (letI : Fact p.Prime := ⟨hp⟩; legendreSym p (r : ℤ) = target p hp hd) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hsq hodd target ht
    by_cases hm1 : m = 1
    · subst hm1
      exact ⟨1, Nat.coprime_one_right 1, fun p hp hd => absurd (Nat.dvd_one.mp hd) hp.ne_one⟩
    have hm0 : m ≠ 0 := by rintro rfl; exact not_squarefree_zero hsq
    have hp_fac : m.minFac.Prime := Nat.minFac_prime hm1
    obtain ⟨k, hk_eq⟩ := Nat.minFac_dvd m
    set p := m.minFac
    have hp : p.Prime := hp_fac
    have hsq_pk : Squarefree (p * k) := hk_eq ▸ hsq
    have hodd_pk : Odd (p * k) := hk_eq ▸ hodd
    have hp2 : p ≠ 2 := fun h =>
      Nat.not_even_iff_odd.mpr hodd_pk ⟨k, by rw [h]; ring⟩
    have hpk : ¬ p ∣ k := fun h => hp.not_isUnit (hsq_pk p (mul_dvd_mul_left p h))
    have hcop_pk : Nat.Coprime p k := hp.coprime_iff_not_dvd.mpr hpk
    have hk_pos : 0 < k := Nat.pos_of_ne_zero (fun h => hm0 (by rw [hk_eq, h, mul_zero]))
    have hodd_k : Odd k := (Nat.odd_mul.mp hodd_pk).2
    obtain ⟨rk, hcop_rk, hrk⟩ := ih k (hk_eq.symm ▸ lt_mul_of_one_lt_left hk_pos hp.one_lt)
      (hsq_pk.squarefree_of_dvd (dvd_mul_left k p)) hodd_k
      (fun q hq hd => target q hq (hk_eq.symm ▸ dvd_mul_of_dvd_right hd p))
      (fun q hq hd => ht q hq (hk_eq.symm ▸ dvd_mul_of_dvd_right hd p))
    obtain ⟨rp, hcop_rp, hrp⟩ := exists_unit_with_legendre p hp hp2
      (target p hp (hk_eq.symm ▸ dvd_mul_right p k))
      (ht p hp (hk_eq.symm ▸ dvd_mul_right p k))
    let cr := Nat.chineseRemainder hcop_pk rp rk
    refine ⟨cr.1, ?_, ?_⟩
    · rw [hk_eq]; refine Nat.Coprime.mul_right ?_ ?_
      · exact coprime_of_modeq cr.2.1 hcop_rp
      · exact coprime_of_modeq cr.2.2 hcop_rk
    · intro q hq hqd
      have : Fact q.Prime := ⟨hq⟩
      rcases hq.dvd_mul.mp (hk_eq ▸ hqd) with hqp | hqk
      · have hqeq : q = p := ((hp.dvd_iff_eq hq.ne_one).mp hqp).symm
        subst hqeq
        have hmod : (cr.1 : ℤ) ≡ (rp : ℤ) [ZMOD p] := Int.natCast_modEq_iff.mpr cr.2.1
        exact (legendreSym.mod p (cr.1 : ℤ)).trans
          ((congrArg (legendreSym p) hmod).trans
            ((legendreSym.mod p (rp : ℤ)).symm.trans hrp))
      · have hmod : (cr.1 : ℤ) ≡ (rk : ℤ) [ZMOD q] :=
          Int.natCast_modEq_iff.mpr (cr.2.2.of_dvd hqk)
        exact (legendreSym.mod q (cr.1 : ℤ)).trans
          ((congrArg (legendreSym q) hmod).trans
            ((legendreSym.mod q (rk : ℤ)).symm.trans (hrk q hq hqk)))

private lemma qr_neg3 {l : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) :
    letI : Fact l.Prime := ⟨hl⟩
    letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    legendreSym l (-3) = legendreSym 3 (l : ℤ) := by
  have : Fact l.Prime := ⟨hl⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hodd : l % 2 = 1 := Nat.odd_iff.mp (hl.odd_of_ne_two hl2)
  have hneg1 : legendreSym l (-1) = (-1 : ℤ) ^ (l / 2) := by
    rw [legendreSym.at_neg_one hl2]
    rcases (show l % 4 = 1 ∨ l % 4 = 3 by omega) with h4 | h4
    · rw [ZMod.χ₄_nat_one_mod_four h4]
      obtain ⟨k, hk⟩ : Even (l / 2) := ⟨l / 4, by omega⟩
      rw [hk, show k + k = 2 * k by ring, pow_mul]; norm_num
    · rw [ZMod.χ₄_nat_three_mod_four h4]
      have hk : l / 2 = 2 * (l / 4) + 1 := by omega
      rw [hk, pow_add, pow_mul]; norm_num
  have hqr := legendreSym.quadratic_reciprocity' (by norm_num : (3 : ℕ) ≠ 2) hl2
  rw [show (3 : ℕ) / 2 = 1 by norm_num, one_mul] at hqr
  rw [show (-3 : ℤ) = (-1) * ((3 : ℕ) : ℤ) by norm_num, legendreSym.mul, hneg1, hqr, ← mul_assoc,
    ← pow_add, show l / 2 + l / 2 = 2 * (l / 2) by ring, pow_mul]
  norm_num

private lemma qr_17 {l : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) :
    letI : Fact l.Prime := ⟨hl⟩
    letI : Fact (Nat.Prime 17) := ⟨prime_17⟩
    legendreSym l 17 = legendreSym 17 (l : ℤ) := by
  have : Fact l.Prime := ⟨hl⟩
  have : Fact (Nat.Prime 17) := ⟨prime_17⟩
  have hqr := legendreSym.quadratic_reciprocity' hl2 (by norm_num : (17 : ℕ) ≠ 2)
  have hpow : (-1 : ℤ) ^ (l / 2 * (17 / 2)) = 1 := by
    rw [show (17 : ℕ) / 2 = 8 by norm_num,
      show l / 2 * 8 = 2 * (4 * (l / 2)) by ring, pow_mul]; norm_num
  rw [hpow, one_mul] at hqr
  exact hqr.symm

private lemma legendre_mul_primes {m : ℕ} (hm : Squarefree m) (hodd : Odd m)
    {f : ℕ → ℤ} (hf1 : f 1 = 1) (hfmul : ∀ a b : ℕ, f (a * b) = f a * f b)
    {g : ℕ → ℤ} (hg1 : g 1 = 1) (hgmul : ∀ a b : ℕ, g (a * b) = g a * g b)
    (heq : ∀ l : ℕ, l.Prime → l ∣ m → f l = g l) :
    f m = g m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1; rw [hf1, hg1]
    have hm0 : m ≠ 0 := by rintro rfl; exact not_squarefree_zero hm
    have hl_fac : m.minFac.Prime := Nat.minFac_prime hm1
    obtain ⟨k, hk_eq⟩ := Nat.minFac_dvd m
    set l := m.minFac
    have hl : l.Prime := hl_fac
    rw [hk_eq] at hm hodd hm0 ⊢
    have hk_pos : 0 < k := Nat.pos_of_ne_zero (fun h => hm0 (by rw [h, mul_zero]))
    rw [hfmul, hgmul, heq l hl (hk_eq.symm ▸ dvd_mul_right l k),
      ih k (hk_eq.symm ▸ lt_mul_of_one_lt_left hk_pos hl.one_lt)
        (hm.squarefree_of_dvd (dvd_mul_left k l)) (Nat.odd_mul.mp hodd).2
        (fun p hp hd => heq p hp (hk_eq.symm ▸ dvd_mul_of_dvd_right hd l))]

private lemma solve_pell_prime {d q : ℕ} (hd : d.Prime) (hq : q.Prime)
    (hd_even : Even (d / 2)) (hd2 : d ≠ 2) (hq2 : q ≠ 2) (hqd : q ≠ d)
    (hmod : q ≡ 1 [MOD d]) :
    ∃ u v w : ℤ, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) ∧ u ^ 2 - (d : ℤ) * v ^ 2 = (q : ℤ) * w ^ 2 := by
  have : Fact d.Prime := ⟨hd⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨u, v, w, huvw, hB⟩ := legendre_ternary (A := 1) (B := d) (C := q)
    Nat.one_pos hd.pos hq.pos squarefree_one hd.squarefree hq.squarefree
    (Nat.coprime_one_left _) (Nat.coprime_one_left _)
    (hd.coprime_iff_not_dvd.mpr (fun h => hqd ((hq.dvd_iff_eq hd.ne_one).mp h)))
    (fun p hp hpd => absurd (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hpd)) hp.ne_one)
    (fun p hp hpd => by
      have hp_eq : p = d := ((hd.dvd_iff_eq hp.ne_one).mp (Int.natCast_dvd_natCast.mp hpd)).symm
      subst hp_eq
      have hqz : (q : ZMod p) = 1 := by simpa using (ZMod.natCast_eq_natCast_iff q 1 p).mpr hmod
      exact ⟨1, by push_cast; simp [hqz]⟩)
    (fun p hp hpd => by
      have hp_eq : p = q := ((hq.dvd_iff_eq hp.ne_one).mp (Int.natCast_dvd_natCast.mp hpd)).symm
      subst hp_eq
      have hqr := legendreSym.quadratic_reciprocity' hq2 hd2
      obtain ⟨t, ht⟩ := hd_even
      rw [ht, show p / 2 * (t + t) = 2 * (t * (p / 2)) by ring, pow_mul] at hqr
      norm_num at hqr
      have h1 : legendreSym d (p : ℤ) = 1 := by
        have hz : ((p : ℤ) : ZMod d) = 1 := by
          simpa using (ZMod.natCast_eq_natCast_iff p 1 d).mpr hmod
        exact (legendreSym.eq_one_iff d (by rw [hz]; exact one_ne_zero)).mpr
          (by rw [hz]; exact ⟨1, by ring⟩)
      have hdnz : ((d : ℤ) : ZMod p) ≠ 0 := fun h0 => by
        have hdv : p ∣ d := Int.natCast_dvd_natCast.mp
          ((ZMod.intCast_zmod_eq_zero_iff_dvd (d : ℤ) p).mp h0)
        exact hqd ((hd.dvd_iff_eq hq.ne_one).mp hdv).symm
      have hvd : legendreSym p (d : ℤ) = 1 := hqr ▸ h1
      simpa using (legendreSym.eq_one_iff p hdnz).mp hvd)
  exact ⟨u, v, w, huvw, by push_cast at hB; linarith⟩

private lemma subcaseA_ternary {m₀ : ℕ} (hm_sq : Squarefree m₀) (hm_odd : Odd m₀)
    (hm3 : m₀ % 3 = 2) (hm17 : ¬ 17 ∣ m₀) (hm257 : ¬ 257 ∣ m₀) :
    ∃ (q : ℕ) (x y z u v w : ℤ), q.Prime ∧
      (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) ∧
      (m₀ : ℤ) * x ^ 2 - 17 * y ^ 2 = 3 * (q : ℤ) * z ^ 2 ∧
      u ^ 2 - 257 * v ^ 2 = (q : ℤ) * w ^ 2 := by
  have hF3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hF17 : Fact (Nat.Prime 17) := ⟨prime_17⟩
  have hF257 : Fact (Nat.Prime 257) := ⟨prime_257⟩
  have hm0_pos : 0 < m₀ := Nat.pos_of_ne_zero (fun h => by simp [h] at hm3)
  have hm3_ndvd : ¬ 3 ∣ m₀ := fun ⟨k, hk⟩ => by simp [hk] at hm3
  have hleg_m17 : legendreSym 17 (m₀ : ℤ) = 1 ∨ legendreSym 17 (m₀ : ℤ) = -1 := by
    refine legendreSym.eq_one_or_neg_one 17 (fun h0 => hm17 ?_)
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (m₀ : ℤ) 17).mp h0
  obtain ⟨r17, hcop17, hr17⟩ := exists_unit_with_legendre 17 prime_17 (by norm_num)
    (-legendreSym 17 (m₀ : ℤ))
    (by rcases hleg_m17 with h | h <;> simp [h])
  have ht_unit : ∀ l (hl : l.Prime) (_ : l ∣ m₀),
      (letI : Fact l.Prime := ⟨hl⟩; legendreSym l (-51)) = 1 ∨
      (letI : Fact l.Prime := ⟨hl⟩; legendreSym l (-51)) = -1 := by
    intro l hl hld
    have : Fact l.Prime := ⟨hl⟩
    refine legendreSym.eq_one_or_neg_one l (fun h0 => ?_)
    have hd : (l : ℤ) ∣ -51 := (ZMod.intCast_zmod_eq_zero_iff_dvd (-51) l).mp h0
    have hd' : l ∣ 3 * 17 := by
      have : (l : ℤ) ∣ 51 := dvd_neg.mp hd
      exact_mod_cast this
    rcases hl.dvd_mul.mp hd' with h3 | h17
    · exact hm3_ndvd (dvd_trans ((Nat.prime_three.dvd_iff_eq hl.ne_one).mp h3 ▸ dvd_rfl) hld)
    · exact hm17 (dvd_trans (((prime_17).dvd_iff_eq hl.ne_one).mp h17 ▸
        dvd_rfl) hld)
  obtain ⟨rm, hcop_rm, hrm⟩ := crt_coprime_list m₀ hm_sq hm_odd
    (fun l hl _ => letI : Fact l.Prime := ⟨hl⟩; legendreSym l (-51)) ht_unit
  set B0 : ℕ := 12 * 257
  have hcop_B0_17 : Nat.Coprime B0 17 :=
    (prime_17.coprime_iff_not_dvd.mpr (by dsimp [B0]; norm_num)).symm
  obtain ⟨c1, hc1_1, hc1_2⟩ := Nat.chineseRemainder hcop_B0_17 1 r17
  have hcop_12_m : Nat.Coprime 12 m₀ := by
    have h4 : Nat.Coprime 4 m₀ := (Nat.coprime_two_left.mpr hm_odd).pow_left 2
    exact h4.mul_left ((Nat.prime_three.coprime_iff_not_dvd).mpr hm3_ndvd)
  have hcop_B1_m : Nat.Coprime (B0 * 17) m₀ :=
    (hcop_12_m.mul_left (prime_257.coprime_iff_not_dvd.mpr hm257)).mul_left
      (prime_17.coprime_iff_not_dvd.mpr hm17)
  obtain ⟨c2, hc2_1, hc2_2⟩ := Nat.chineseRemainder hcop_B1_m c1 rm
  set N := B0 * 17 * m₀
  have hN0 : N ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by norm_num) prime_257.ne_zero) prime_17.ne_zero) hm0_pos.ne'
  have hcop_c2 : Nat.Coprime c2 N := by
    refine Nat.Coprime.mul_right ?_ (coprime_of_modeq hc2_2 hcop_rm)
    refine coprime_of_modeq hc2_1 (Nat.Coprime.mul_right ?_ ?_)
    · exact coprime_of_modeq hc1_1 (Nat.coprime_one_left B0)
    · exact coprime_of_modeq hc1_2 hcop17
  obtain ⟨q, hq_gt, hq_prime, hq_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (N + 300) hN0 hcop_c2
  have hFq : Fact q.Prime := ⟨hq_prime⟩
  have hq_B0 : q ≡ 1 [MOD B0] :=
    (hq_mod.of_dvd (dvd_mul_right _ m₀) |>.trans hc2_1).of_dvd (dvd_mul_right B0 17) |>.trans
      hc1_1
  have hq4 : q % 4 = 1 :=
    hq_B0.of_dvd (show 4 ∣ B0 from ⟨3 * 257, by change 12 * 257 = 4 * (3 * 257); ring⟩)
  have hq3 : q % 3 = 1 :=
    hq_B0.of_dvd (show 3 ∣ B0 from ⟨4 * 257, by change 12 * 257 = 3 * (4 * 257); ring⟩)
  have hq257 : q ≡ 1 [MOD 257] :=
    hq_B0.of_dvd (show 257 ∣ B0 from ⟨12, by change 12 * 257 = 257 * 12; ring⟩)
  have hq17_mod : q ≡ r17 [MOD 17] :=
    (hq_mod.of_dvd (dvd_mul_right _ m₀) |>.trans hc2_1).of_dvd (dvd_mul_left 17 B0) |>.trans
      hc1_2
  have hqm_mod : q ≡ rm [MOD m₀] := hq_mod.of_dvd (dvd_mul_left m₀ _) |>.trans hc2_2
  have hq_gt300 : 300 < q := lt_of_le_of_lt (Nat.le_add_left 300 N) hq_gt
  have hq_gt_m : m₀ < q := by
    have h1 : 1 * m₀ ≤ B0 * 17 * m₀ :=
      Nat.mul_le_mul_right m₀ (Nat.mul_pos (by dsimp [B0]; positivity) (by norm_num))
    exact lt_of_le_of_lt (le_trans (by simpa [N] using h1) (Nat.le_add_right N 300)) hq_gt
  have hq_ne2 : q ≠ 2 := ne_of_gt (lt_trans (by norm_num) hq_gt300)
  have hq_ne3 : q ≠ 3 := ne_of_gt (lt_trans (by norm_num) hq_gt300)
  have hq_ne17 : q ≠ 17 := ne_of_gt (lt_trans (by norm_num) hq_gt300)
  have hq_ne257 : q ≠ 257 := ne_of_gt (lt_trans (by norm_num) hq_gt300)
  have hq_ndvd_m : ¬ q ∣ m₀ := Nat.not_dvd_of_pos_of_lt hm0_pos hq_gt_m
  have hleg_q17 : legendreSym 17 (q : ℤ) = -legendreSym 17 (m₀ : ℤ) := by
    have hcast : ((q : ℤ) : ZMod 17) = ((r17 : ℤ) : ZMod 17) := by
      exact_mod_cast (ZMod.natCast_eq_natCast_iff q r17 17).mpr hq17_mod
    rw [legendreSym, legendreSym] at hr17 ⊢
    rwa [hcast]
  have hleg_ql : ∀ l (hl : l.Prime), l ∣ m₀ →
      (letI : Fact l.Prime := ⟨hl⟩; legendreSym l (q : ℤ) = legendreSym l (-51)) := by
    intro l hl hld
    have : Fact l.Prime := ⟨hl⟩
    have hcast : ((q : ℤ) : ZMod l) = ((rm : ℤ) : ZMod l) := by
      exact_mod_cast (ZMod.natCast_eq_natCast_iff q rm l).mpr (hqm_mod.of_dvd hld)
    have hprev := hrm l hl hld
    rw [legendreSym, legendreSym] at hprev ⊢
    rwa [hcast]
  obtain ⟨u, v, w, huvw, hB⟩ := solve_pell_prime prime_257 hq_prime
    ⟨64, by norm_num⟩ (by norm_num) hq_ne2 hq_ne257 hq257
  -- Solve (A): m₀ * x^2 - 17 * y^2 - (3 * q) * z^2 = 0
  have hcop_3q : Nat.Coprime 3 q :=
    (Nat.prime_three.coprime_iff_not_dvd).mpr
      (fun hd => hq_ne3 ((hq_prime.dvd_iff_eq (by norm_num)).mp hd))
  have hsq_3q : Squarefree (3 * q) :=
    (Nat.squarefree_mul hcop_3q).mpr ⟨Nat.prime_three.squarefree, hq_prime.squarefree⟩
  obtain ⟨x, y, z, hxyz, hA⟩ := legendre_ternary (A := m₀) (B := 17) (C := 3 * q)
    hm0_pos (by norm_num) (mul_pos (by norm_num) hq_prime.pos)
    hm_sq (prime_17).squarefree hsq_3q
    (((prime_17).coprime_iff_not_dvd).mpr hm17).symm
    (Nat.Coprime.mul_right
      ((Nat.prime_three.coprime_iff_not_dvd).mpr hm3_ndvd).symm
      (hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_m).symm)
    (Nat.Coprime.mul_right (by norm_num)
      (((prime_17).coprime_iff_not_dvd).mpr
        (fun hd => hq_ne17 ((hq_prime.dvd_iff_eq (by norm_num)).mp hd))))
    (fun l hl hld => by
      have : Fact l.Prime := ⟨hl⟩
      have hld_n : l ∣ m₀ := Int.natCast_dvd_natCast.mp hld
      have h1 := hleg_ql l hl hld_n
      have hval : legendreSym l (-51 * (q : ℤ)) = 1 := by
        rw [legendreSym.mul, h1]
        rcases ht_unit l hl hld_n with hu | hu
        · change legendreSym l (-51) = 1 at hu; simp [hu]
        · change legendreSym l (-51) = -1 at hu; simp [hu]
      have hnz : ((-51 * (q : ℤ) : ℤ) : ZMod l) ≠ 0 :=
        fun h0 => by rw [(legendreSym.eq_zero_iff l _).mpr h0] at hval; norm_num at hval
      have hsq := (legendreSym.eq_one_iff l hnz).mp hval
      convert hsq using 1; push_cast; ring)
    (fun p hp hpd => by
      have hp_eq : p = 17 :=
        ((prime_17.dvd_iff_eq hp.ne_one).mp (Int.natCast_dvd_natCast.mp hpd)).symm
      subst hp_eq
      have hleg3 : legendreSym 17 3 = -1 :=
        (legendreSym.eq_neg_one_iff 17).mpr (by simpa using not_isSquare_zmod17_three)
      have hval : legendreSym 17 ((m₀ : ℤ) * (3 * (q : ℤ))) = 1 := by
        rw [legendreSym.mul, legendreSym.mul, hleg3, hleg_q17]
        rcases hleg_m17 with hu | hu <;> simp [hu]
      have hnz : (((m₀ : ℤ) * (3 * (q : ℤ)) : ℤ) : ZMod 17) ≠ 0 :=
        fun h0 => by rw [(legendreSym.eq_zero_iff 17 _).mpr h0] at hval; norm_num at hval
      have hsq := (legendreSym.eq_one_iff 17 hnz).mp hval
      convert hsq using 1; push_cast; ring)
    (fun p hp hpd => by
      rcases hp.dvd_mul.mp (Int.natCast_dvd_natCast.mp hpd) with hp3 | hpq
      · have hp_eq : p = 3 := ((Nat.prime_three.dvd_iff_eq hp.ne_one).mp hp3).symm
        subst hp_eq
        have hm_z : ((m₀ : ℤ) : ZMod 3) = 2 := by
          have : m₀ ≡ 2 [MOD 3] := hm3
          simpa using (ZMod.natCast_eq_natCast_iff m₀ 2 3).mpr this
        refine ⟨1, ?_⟩
        have hm_z' : (m₀ : ZMod 3) = 2 := by exact_mod_cast hm_z
        push_cast; rw [hm_z']
        have : (((2 * 17 - 1 : ℤ)) : ZMod 3) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (by norm_num)
        push_cast at this; linear_combination this
      · have hp_eq : p = q := ((hq_prime.dvd_iff_eq hp.ne_one).mp hpq).symm
        subst hp_eq
        have hmq : legendreSym p (m₀ : ℤ) =
            legendreSym 3 (m₀ : ℤ) * legendreSym 17 (m₀ : ℤ) := by
          refine legendre_mul_primes hm_sq hm_odd
            (f := fun k => legendreSym p (k : ℤ))
            (by simp) (fun a b => by push_cast; exact legendreSym.mul p _ _)
            (g := fun k => legendreSym 3 (k : ℤ) * legendreSym 17 (k : ℤ))
            (by simp) (fun a b => by
              push_cast; rw [legendreSym.mul, legendreSym.mul]; ring) ?_
          intro l hl hld
          have : Fact l.Prime := ⟨hl⟩
          have hl2 : l ≠ 2 := fun h => by
            subst h; exact Nat.not_even_iff_odd.mpr hm_odd (even_iff_two_dvd.mpr hld)
          have hqr_lp :=
            legendreSym.quadratic_reciprocity' hl2 (show p ≠ 2 from fun h =>
              by have h4 : p % 4 = 1 := hq4; rw [h] at h4; norm_num at h4)
          obtain ⟨t, ht⟩ : Even (p / 2) :=
            (fun (k : ℕ) (hk : k % 4 = 1) => (⟨k / 4, by omega⟩ : Even (k / 2))) p hq4
          rw [ht, show l / 2 * (t + t) = 2 * (t * (l / 2)) by ring, pow_mul] at hqr_lp
          norm_num at hqr_lp
          rw [hqr_lp, hleg_ql l hl hld, show (-51 : ℤ) = (-3) * 17 by norm_num,
            legendreSym.mul, qr_neg3 hl hl2, qr_17 hl hl2]
        have hm3_leg : legendreSym 3 (m₀ : ℤ) = -1 := by
          refine (legendreSym.eq_neg_one_iff 3).mpr ?_
          have hm_z : ((m₀ : ℤ) : ZMod 3) = 2 := by
            simpa using (ZMod.natCast_eq_natCast_iff m₀ 2 3).mpr hm3
          rw [hm_z]; rintro ⟨r, hr⟩
          have h0 : (((r.val : ℤ) * r.val - 2 : ℤ) : ZMod 3) = 0 := by push_cast; simp [← hr]
          have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h0
          have := ZMod.val_lt r
          rcases (show r.val = 0 ∨ r.val = 1 ∨ r.val = 2 from (fun n (hn : n < 3) =>
              by omega) r.val this) with h | h | h <;> (rw [h] at hd; norm_num at hd)
        have h17p : legendreSym p 17 = legendreSym 17 (p : ℤ) := qr_17 hq_prime hq_ne2
        have hval : legendreSym p ((m₀ : ℤ) * 17) = 1 := by
          rw [legendreSym.mul, hmq, hm3_leg, h17p, hleg_q17]
          rcases hleg_m17 with hu | hu <;> simp [hu]
        have hnz : (((m₀ : ℤ) * 17 : ℤ) : ZMod p) ≠ 0 :=
          fun h0 => by rw [(legendreSym.eq_zero_iff p _).mpr h0] at hval; norm_num at hval
        simpa using (legendreSym.eq_one_iff p hnz).mp hval)
  exact ⟨q, x, y, z, u, v, w, hq_prime, hxyz, huvw, by push_cast at hA; linarith, hB⟩

private lemma subcaseB_ternary {m₀ d₂ : ℕ} (hm_sq : Squarefree m₀) (hm_odd : Odd m₀)
    (hm3 : m₀ % 3 = 1) (hd2_cases : d₂ = 17 ∨ d₂ = 257) (hmd2 : ¬ d₂ ∣ m₀) :
    ∃ (q : ℕ) (x y z u v w : ℤ), q.Prime ∧
      (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) ∧
      (m₀ : ℤ) * x ^ 2 - y ^ 2 = 3 * (q : ℤ) * z ^ 2 ∧
      u ^ 2 - (d₂ : ℤ) * v ^ 2 = (q : ℤ) * w ^ 2 := by
  have hd2_prime : d₂.Prime := by rcases hd2_cases with rfl | rfl; exact prime_17; exact prime_257
  have hF3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hFd2 : Fact d₂.Prime := ⟨hd2_prime⟩
  have hm0_pos : 0 < m₀ := by omega
  have hm3_ndvd : ¬ 3 ∣ m₀ := by omega
  have ht_unit : ∀ l (hl : l.Prime) (_ : l ∣ m₀),
      (letI : Fact l.Prime := ⟨hl⟩; legendreSym l (-3)) = 1 ∨
      (letI : Fact l.Prime := ⟨hl⟩; legendreSym l (-3)) = -1 := by
    intro l hl hld
    have : Fact l.Prime := ⟨hl⟩
    refine legendreSym.eq_one_or_neg_one l (fun h0 => hm3_ndvd ?_)
    have hd : l ∣ 3 := by
      exact_mod_cast dvd_neg.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (-3) l).mp h0)
    exact ((Nat.prime_three.dvd_iff_eq hl.ne_one).mp hd) ▸ hld
  obtain ⟨rm, hcop_rm, hrm⟩ := crt_coprime_list m₀ hm_sq hm_odd
    (fun l hl _ => letI : Fact l.Prime := ⟨hl⟩; legendreSym l (-3)) ht_unit
  set B0 : ℕ := 12 * d₂
  have hcop_12_m : Nat.Coprime 12 m₀ := by
    have h4 : Nat.Coprime 4 m₀ := (Nat.coprime_two_left.mpr hm_odd).pow_left 2
    exact h4.mul_left ((Nat.prime_three.coprime_iff_not_dvd).mpr hm3_ndvd)
  have hcop_B0_m : Nat.Coprime B0 m₀ :=
    hcop_12_m.mul_left (hd2_prime.coprime_iff_not_dvd.mpr hmd2)
  let cr := Nat.chineseRemainder hcop_B0_m 1 rm
  set N := B0 * m₀
  have hN0 : N ≠ 0 := by
    have : 0 < d₂ := hd2_prime.pos
    exact mul_ne_zero (mul_ne_zero (by norm_num) hd2_prime.ne_zero) hm0_pos.ne'
  have hcop_cr : Nat.Coprime cr.1 N :=
    Nat.Coprime.mul_right (coprime_of_modeq cr.2.1 (Nat.coprime_one_left B0))
      (coprime_of_modeq cr.2.2 hcop_rm)
  obtain ⟨q, hq_gt, hq_prime, hq_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (N + 300) hN0 hcop_cr
  have hFq : Fact q.Prime := ⟨hq_prime⟩
  have hq_B0 : q ≡ 1 [MOD B0] := (hq_mod.of_dvd (dvd_mul_right B0 m₀)).trans cr.2.1
  have hq4 : q % 4 = 1 := hq_B0.of_dvd ⟨3 * d₂, by change 12 * d₂ = 4 * (3 * d₂); ring⟩
  have hqd2 : q ≡ 1 [MOD d₂] := hq_B0.of_dvd ⟨12, by change 12 * d₂ = d₂ * 12; ring⟩
  have hqm : q ≡ rm [MOD m₀] := (hq_mod.of_dvd (dvd_mul_left m₀ B0)).trans cr.2.2
  have hq_gt_m : m₀ < q := by
    have : m₀ ≤ N := Nat.le_mul_of_pos_left m₀ (mul_pos (by norm_num) hd2_prime.pos)
    omega
  have hq_ne3 : q ≠ 3 := by have := hd2_prime.pos; omega
  have hq_ned2 : q ≠ d₂ := by
    have : d₂ ≤ N := by
      calc d₂ ≤ 12 * d₂ := by omega
        _ ≤ 12 * d₂ * m₀ := Nat.le_mul_of_pos_right _ hm0_pos
    omega
  have hq_ndvd_m : ¬ q ∣ m₀ := Nat.not_dvd_of_pos_of_lt hm0_pos hq_gt_m
  have hleg_ql : ∀ l (hl : l.Prime), l ∣ m₀ →
      (letI : Fact l.Prime := ⟨hl⟩; legendreSym l (q : ℤ) = legendreSym l (-3)) := by
    intro l hl hld
    have : Fact l.Prime := ⟨hl⟩
    have hcast : ((q : ℤ) : ZMod l) = ((rm : ℤ) : ZMod l) := by
      exact_mod_cast (ZMod.natCast_eq_natCast_iff q rm l).mpr (hqm.of_dvd hld)
    have hprev := hrm l hl hld
    rw [legendreSym, legendreSym] at hprev ⊢
    rwa [hcast]
  have hd2_even : Even (d₂ / 2) := by
    rcases hd2_cases with rfl | rfl
    · exact ⟨4, by norm_num⟩
    · exact ⟨64, by norm_num⟩
  obtain ⟨u, v, w, huvw, hB⟩ := solve_pell_prime hd2_prime hq_prime
    hd2_even (by rcases hd2_cases with rfl | rfl <;> norm_num)
    (fun h => by have h4 : q % 4 = 1 := hq4; rw [h] at h4; norm_num at h4) hq_ned2 hqd2
  have hcop_3q : Nat.Coprime 3 q :=
    (Nat.prime_three.coprime_iff_not_dvd).mpr
      (fun hd => hq_ne3 ((hq_prime.dvd_iff_eq (by norm_num)).mp hd))
  obtain ⟨x, y, z, hxyz, hA⟩ := legendre_ternary (A := m₀) (B := 1) (C := 3 * q)
    hm0_pos (by norm_num) (mul_pos (by norm_num) hq_prime.pos)
    hm_sq squarefree_one
    ((Nat.squarefree_mul hcop_3q).mpr ⟨Nat.prime_three.squarefree, hq_prime.squarefree⟩)
    (Nat.coprime_one_right _)
    (Nat.Coprime.mul_right
      ((Nat.prime_three.coprime_iff_not_dvd).mpr hm3_ndvd).symm
      (hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_m).symm)
    (Nat.coprime_one_left _)
    (fun l hl hld => by
      have : Fact l.Prime := ⟨hl⟩
      have hld_n : l ∣ m₀ := Int.natCast_dvd_natCast.mp hld
      have hval : legendreSym l (-3 * (q : ℤ)) = 1 := by
        rw [legendreSym.mul, hleg_ql l hl hld_n]
        rcases ht_unit l hl hld_n with hu | hu
        · change legendreSym l (-3) = 1 at hu; simp [hu]
        · change legendreSym l (-3) = -1 at hu; simp [hu]
      have hnz : ((-3 * (q : ℤ) : ℤ) : ZMod l) ≠ 0 :=
        fun h0 => by rw [(legendreSym.eq_zero_iff l _).mpr h0] at hval; norm_num at hval
      convert (legendreSym.eq_one_iff l hnz).mp hval using 1; push_cast; ring)
    (fun p hp hpd => absurd (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hpd)) hp.ne_one)
    (fun p hp hpd => by
      rcases hp.dvd_mul.mp (Int.natCast_dvd_natCast.mp hpd) with hp3 | hpq
      · have hp_eq : p = 3 := ((Nat.prime_three.dvd_iff_eq hp.ne_one).mp hp3).symm
        subst hp_eq
        have hm_z : ((m₀ : ℤ) : ZMod 3) = 1 := by
          simpa using (ZMod.natCast_eq_natCast_iff m₀ 1 3).mpr hm3
        have hm_z' : (m₀ : ZMod 3) = 1 := by exact_mod_cast hm_z
        exact ⟨1, by push_cast; simp [hm_z']⟩
      · have hp_eq : p = q := ((hq_prime.dvd_iff_eq hp.ne_one).mp hpq).symm
        subst hp_eq
        have hmq : legendreSym p (m₀ : ℤ) = legendreSym 3 (m₀ : ℤ) := by
          refine legendre_mul_primes hm_sq hm_odd
            (f := fun k => legendreSym p (k : ℤ))
            (by simp) (fun a b => by push_cast; exact legendreSym.mul p _ _)
            (g := fun k => legendreSym 3 (k : ℤ))
            (by simp) (fun a b => by push_cast; exact legendreSym.mul 3 _ _) ?_
          intro l hl hld
          have : Fact l.Prime := ⟨hl⟩
          have hl2 : l ≠ 2 := fun h => by
            subst h; exact Nat.not_even_iff_odd.mpr hm_odd (even_iff_two_dvd.mpr hld)
          have hqr_lp :=
            legendreSym.quadratic_reciprocity' hl2 (show p ≠ 2 from fun h =>
              by have h4 : p % 4 = 1 := hq4; rw [h] at h4; norm_num at h4)
          obtain ⟨t, ht⟩ : Even (p / 2) :=
            (fun (k : ℕ) (hk : k % 4 = 1) => (⟨k / 4, by omega⟩ : Even (k / 2))) p hq4
          rw [ht, show l / 2 * (t + t) = 2 * (t * (l / 2)) by ring, pow_mul] at hqr_lp
          norm_num at hqr_lp
          rw [hqr_lp, hleg_ql l hl hld, qr_neg3 hl hl2]
        have hm3_leg : legendreSym 3 (m₀ : ℤ) = 1 := by
          have hz : ((m₀ : ℤ) : ZMod 3) = 1 := by
            simpa using (ZMod.natCast_eq_natCast_iff m₀ 1 3).mpr hm3
          exact (legendreSym.eq_one_iff 3 (by rw [hz]; exact one_ne_zero)).mpr
            (by rw [hz]; exact ⟨1, by ring⟩)
        have hval := hmq.trans hm3_leg
        have hnz : ((m₀ : ℤ) : ZMod p) ≠ 0 :=
          fun h0 => by rw [(legendreSym.eq_zero_iff p _).mpr h0] at hval; norm_num at hval
        simpa using (legendreSym.eq_one_iff p hnz).mp hval)
  exact ⟨q, x, y, z, u, v, w, hq_prime, hxyz, huvw, by push_cast at hA; linarith, hB⟩

private lemma z_ne_zero_of_ternary {a b c : ℕ} {x y z : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hsq : Squarefree (a * b)) (hgt : 1 < a * b)
    (hnz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) (heq : (a : ℤ) * x ^ 2 - (b : ℤ) * y ^ 2 = (c : ℤ) * z ^ 2) :
    z ≠ 0 := by
  rintro rfl
  simp only [sq, mul_zero, sub_eq_zero] at heq
  have hy0 : y ≠ 0 := by
    rintro rfl; simp at heq
    rcases heq with ha0 | hx0
    · omega
    · simp [hx0] at hnz
  have hmul : (a * b : ℕ) * y.natAbs ^ 2 = (a * x.natAbs) ^ 2 := by
    have hz : ((a : ℤ) * b) * y ^ 2 = ((a : ℤ) * x) ^ 2 := by
      calc (a : ℤ) * b * y ^ 2 = (a : ℤ) * ((b : ℤ) * (y * y)) := by ring
        _ = (a : ℤ) * ((a : ℤ) * (x * x)) := by rw [← heq]
        _ = ((a : ℤ) * x) ^ 2 := by ring
    have := congrArg Int.natAbs hz
    simpa [Int.natAbs_mul, sq, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this
  set p := (a * b).minFac
  have hp : p.Prime := Nat.minFac_prime (ne_of_gt hgt)
  have : Fact p.Prime := ⟨hp⟩
  have hval := congrArg (padicValNat p) hmul
  have hy_na : y.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hy0
  have hax_na : a * x.natAbs ≠ 0 := by
    intro h0; rw [h0] at hmul; simp at hmul
    rcases hmul with (h1 | h2) | h3
    · omega
    · omega
    · exact hy0 h3
  rw [padicValNat.mul (Nat.mul_pos ha hb).ne' (pow_ne_zero 2 hy_na),
    sq y.natAbs, padicValNat.mul hy_na hy_na,
    sq (a * x.natAbs), padicValNat.mul hax_na hax_na] at hval
  have hv1 : padicValNat p (a * b) = 1 := by
    have hge : 1 ≤ padicValNat p (a * b) :=
      one_le_padicValNat_of_dvd (by omega) (Nat.minFac_dvd _)
    by_contra hne1
    have hge2 : 2 ≤ padicValNat p (a * b) := by omega
    have hd2 : p ^ 2 ∣ a * b := (padicValNat_dvd_iff_le (by omega)).mpr hge2
    exact hp.not_isUnit (hsq p (by simpa [sq] using hd2))
  omega

private lemma nine_is_biquadNorm_quad_257 {F : Type} [Field F] [CharZero F]
    {m₀ : ℕ} {t : F} (hm0_sq : Squarefree m₀) (hm0_odd : Odd m₀)
    (hm0_3 : m₀ % 3 = 1) (hm0_17 : ¬ 17 ∣ m₀) (hm01 : m₀ ≠ 1)
    (ht_F : t ^ 2 = 257 * (m₀ : F)) :
    ∃ a b c d : F, biquadNorm a b c d = 9 := by
  obtain ⟨q, x, y, z, u, v, w, hqp, hxyz, huvw, hA, hB⟩ :=
    subcaseB_ternary hm0_sq hm0_odd hm0_3 (Or.inl rfl) hm0_17
  have hm0_pos : 0 < m₀ := Nat.pos_of_ne_zero (fun h0 => not_squarefree_zero (h0 ▸ hm0_sq))
  have hz0 : z ≠ 0 := @z_ne_zero_of_ternary m₀ 1 (3 * q) x y z hm0_pos Nat.one_pos
    (by rwa [mul_one]) (by rw [mul_one]; omega) hxyz
    (by rw [Nat.cast_one, one_mul, Nat.cast_mul]; exact hA)
  have hw0 : w ≠ 0 := @z_ne_zero_of_ternary 1 17 q u v w Nat.one_pos prime_17.pos
    (by rw [one_mul]; exact prime_17.squarefree) (by norm_num) huvw
    (by rw [Nat.cast_one, one_mul]; exact hB)
  have hA_F : (m₀ : F) * (x : F) ^ 2 - (y : F) ^ 2 = 3 * (q : F) * (z : F) ^ 2 := by
    exact_mod_cast hA
  have hB_F : (u : F) ^ 2 - 17 * (v : F) ^ 2 = (q : F) * (w : F) ^ 2 := by
    exact_mod_cast hB
  set s : F := (q : F) * (z : F) * (w : F)
  have hs0 : s ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hqp.ne_zero) (Int.cast_ne_zero.mpr hz0))
      (Int.cast_ne_zero.mpr hw0)
  set a₁ : F := (y : F)
  set c₁ : F := (x : F) * t / 257
  set a₂ : F := (u : F)
  set b₂ : F := (v : F)
  have hn1 : biquadNorm a₁ 0 c₁ 0 = (3 * (q : F) * (z : F) ^ 2) ^ 2 := by
    have h1 : biquadNorm a₁ 0 c₁ 0 = (a₁ ^ 2 - 257 * c₁ ^ 2) ^ 2 := by unfold biquadNorm; ring
    have h2 : a₁ ^ 2 - 257 * c₁ ^ 2 = -((m₀ : F) * (x : F) ^ 2 - (y : F) ^ 2) := by
      dsimp only [a₁, c₁]; rw [div_pow, mul_pow, ht_F]; ring
    rw [h1, h2, hA_F]; ring
  have hn2 : biquadNorm a₂ b₂ 0 0 = ((q : F) * (w : F) ^ 2) ^ 2 := by
    have h1 : biquadNorm a₂ b₂ 0 0 = (a₂ ^ 2 - 17 * b₂ ^ 2) ^ 2 := by unfold biquadNorm; ring
    rw [h1, ← hB_F]
  refine ⟨(a₁ * a₂) * s⁻¹, (a₁ * b₂) * s⁻¹, (c₁ * a₂) * s⁻¹, (c₁ * b₂) * s⁻¹, ?_⟩
  have hsc := biquadNorm_mul (a₁ * a₂) (a₁ * b₂) (c₁ * a₂) (c₁ * b₂) s⁻¹ 0 0 0
  simp only [mul_zero, add_zero, zero_add] at hsc
  have hpr := biquadNorm_mul a₁ 0 c₁ 0 a₂ b₂ 0 0
  simp only [mul_zero, zero_mul, add_zero, zero_add] at hpr
  have hss : biquadNorm s⁻¹ 0 0 0 = (s⁻¹) ^ 4 := by unfold biquadNorm; ring
  rw [hsc, hpr, hn1, hn2, hss]
  have hmul : (3 * (q : F) * (z : F) ^ 2) ^ 2 * ((q : F) * (w : F) ^ 2) ^ 2 = 9 * s ^ 4 := by
    dsimp only [s]; ring
  rw [hmul]; field_simp [hs0]

private theorem nine_is_biquadNorm_quad {F : Type} [Field F] [CharZero F]
    {M : ℕ} (hM_sq : Squarefree M) (hM_odd : Odd M) (hM3 : M % 3 = 2)
    {t : F} (ht : t ^ 2 = (M : F)) :
    ∃ a b c d : F, biquadNorm a b c d = 9 := by
  have hM_pos : 0 < M := by omega
  have hnorm17 : ∀ a b : F, biquadNorm a b 0 0 = (a ^ 2 - 17 * b ^ 2) ^ 2 := by
    intro a b; unfold biquadNorm; ring
  have hnorm257 : ∀ a c : F, biquadNorm a 0 c 0 = (a ^ 2 - 257 * c ^ 2) ^ 2 := by
    intro a c; unfold biquadNorm; ring
  have hscalar : ∀ s : F, biquadNorm s 0 0 0 = s ^ 4 := by
    intro s; unfold biquadNorm; ring
  have hcomb : ∀ (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ s : F), s ≠ 0 →
      biquadNorm a₁ b₁ c₁ d₁ * biquadNorm a₂ b₂ c₂ d₂ = 9 * s ^ 4 →
      ∃ a b c d : F, biquadNorm a b c d = 9 := by
    intro a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ s hs hmul
    set A := a₁ * a₂ + 17 * b₁ * b₂ + 257 * c₁ * c₂ + 4369 * d₁ * d₂
    set B := a₁ * b₂ + b₁ * a₂ + 257 * c₁ * d₂ + 257 * d₁ * c₂
    set C := a₁ * c₂ + 17 * b₁ * d₂ + c₁ * a₂ + 17 * d₁ * b₂
    set D := a₁ * d₂ + b₁ * c₂ + c₁ * b₂ + d₁ * a₂
    refine ⟨A * s⁻¹, B * s⁻¹, C * s⁻¹, D * s⁻¹, ?_⟩
    have hsc := biquadNorm_mul A B C D s⁻¹ 0 0 0
    simp only [mul_zero, add_zero, zero_add] at hsc
    have hAB : biquadNorm A B C D = biquadNorm a₁ b₁ c₁ d₁ * biquadNorm a₂ b₂ c₂ d₂ :=
      biquadNorm_mul a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂
    rw [hsc, hAB, hmul, hscalar]; field_simp [hs]
  by_cases h17 : 17 ∣ M
  · obtain ⟨m₀, rfl⟩ := h17
    have hm0_sq : Squarefree m₀ := hM_sq.squarefree_of_dvd (dvd_mul_left m₀ 17)
    have hm0_odd : Odd m₀ := (Nat.odd_mul.mp hM_odd).2
    have hm17 : ¬ 17 ∣ m₀ := fun hd =>
      (prime_17).not_isUnit (hM_sq 17 (mul_dvd_mul_left 17 hd))
    by_cases h257 : 257 ∣ m₀
    · -- Subcase 4: M = 17 * 257 * m₁
      obtain ⟨m₁, rfl⟩ := h257
      have hm1_sq : Squarefree m₁ := hm0_sq.squarefree_of_dvd (dvd_mul_left m₁ 257)
      have hm1_odd : Odd m₁ := (Nat.odd_mul.mp hm0_odd).2
      have hm1_3 : m₁ % 3 = 2 := by rw [Nat.mul_mod, Nat.mul_mod] at hM3; norm_num at hM3; omega
      have hm1_17 : ¬ 17 ∣ m₁ := fun hd => hm17 (dvd_mul_of_dvd_right hd 257)
      have hm1_257 : ¬ 257 ∣ m₁ := fun hd =>
        (prime_257).not_isUnit (hm0_sq 257 (mul_dvd_mul_left 257 hd))
      obtain ⟨q, x, y, z, u, v, w, hqp, hxyz, huvw, hA, hB⟩ :=
        subcaseA_ternary hm1_sq hm1_odd hm1_3 hm1_17 hm1_257
      have hm1_pos : 0 < m₁ := by omega
      have hz0 : z ≠ 0 := z_ne_zero_of_ternary (a := m₁) (b := 17) (c := 3 * q)
        hm1_pos prime_17.pos
        ((Nat.squarefree_mul (prime_17.coprime_iff_not_dvd.mpr hm1_17).symm).mpr
          ⟨hm1_sq, prime_17.squarefree⟩)
        (by nlinarith) hxyz (by push_cast; exact hA)
      have hB' : ((1 : ℕ) : ℤ) * u ^ 2 - ((257 : ℕ) : ℤ) * v ^ 2 = (q : ℤ) * w ^ 2 := by
        change (1 : ℤ) * u ^ 2 - 257 * v ^ 2 = (q : ℤ) * w ^ 2; rw [one_mul]; exact hB
      have hw0 : w ≠ 0 := @z_ne_zero_of_ternary 1 257 q u v w Nat.one_pos prime_257.pos
        (by rw [one_mul]; exact prime_257.squarefree) (by norm_num) huvw hB'
      have hA_F : (m₁ : F) * (x : F) ^ 2 - 17 * (y : F) ^ 2 = 3 * (q : F) * (z : F) ^ 2 := by
        exact_mod_cast hA
      have hB_F : (u : F) ^ 2 - 257 * (v : F) ^ 2 = (q : F) * (w : F) ^ 2 := by
        exact_mod_cast hB
      have ht_F : t ^ 2 = 4369 * (m₁ : F) := by
        push_cast at ht; linear_combination ht
      -- alpha₁ = 17 * y + (x / 257) * t * √257 has norm (17^2 y^2 - 17 m₁ x^2)^2 = 17^2 (3 q
      -- z^2)^2
      -- divide by √17 (norm 17^2): use product with (0, 1/17, 0, 0) whose norm is 17^{-2}!
      have hn1 : biquadNorm (17 * (y : F)) 0 ((x : F) * t / 257) 0 =
          17 ^ 2 * (3 * (q : F) * (z : F) ^ 2) ^ 2 := by
        rw [hnorm257]
        have : (17 * (y : F)) ^ 2 - 257 * ((x : F) * t / 257) ^ 2 =
            -17 * ((m₁ : F) * (x : F) ^ 2 - 17 * (y : F) ^ 2) := by
          rw [div_pow, mul_pow (x : F) t, ht_F]; ring
        rw [this, hA_F]; ring
      have hn2 : biquadNorm (u : F) 0 (v : F) 0 = ((q : F) * (w : F) ^ 2) ^ 2 := by
        rw [hnorm257, hB_F]
      have hmul12 := biquadNorm_mul (17 * (y : F)) 0 ((x : F) * t / 257) 0 (u : F) 0 (v : F) 0
      set p0 := 17 * (y : F) * (u : F) + 257 * ((x : F) * t / 257) * (v : F)
      set p2 := 17 * (y : F) * (v : F) + ((x : F) * t / 257) * (u : F)
      have hp_norm : biquadNorm p0 0 p2 0 =
          17 ^ 2 * (3 * (q : F) * (z : F) ^ 2) ^ 2 * ((q : F) * (w : F) ^ 2) ^ 2 := by
        rw [← hn1, ← hn2, ← hmul12]; congr 1
        · simp only [p0]; ring
        · ring
        · simp only [p2]; ring
        · ring
      have hs0 : (q : F) * (z : F) * (w : F) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hqp.ne_zero) (Int.cast_ne_zero.mpr hz0))
          (Int.cast_ne_zero.mpr hw0)
      refine hcomb p0 0 p2 0 0 (1 / 17 : F) 0 0 ((q : F) * z * w) hs0 ?_
      rw [hp_norm, hnorm17]; ring
    · -- Subcase 2: M = 17 * m₀, 257 ∤ m₀, m₀ % 3 = 1
      by_cases hm01 : m₀ = 1
      · subst hm01
        exact nine_is_biquadNorm_of_sq (Or.inl ⟨t, by rw [← sq, ht, mul_one]; norm_cast⟩)
      have hm0_3 : m₀ % 3 = 1 := by rw [Nat.mul_mod] at hM3; norm_num at hM3; omega
      obtain ⟨q, x, y, z, u, v, w, hqp, hxyz, huvw, hA, hB⟩ :=
        subcaseB_ternary hm0_sq hm0_odd hm0_3 (Or.inr rfl) h257
      have hm0_pos : 0 < m₀ := Nat.pos_of_ne_zero (fun h0 => not_squarefree_zero (h0 ▸ hm0_sq))
      have hm0_gt1 : 1 < m₀ * 1 := by rw [mul_one]; omega
      have hm0_sq1 : Squarefree (m₀ * 1) := by rwa [mul_one]
      have hA' : (m₀ : ℤ) * x ^ 2 - ((1 : ℕ) : ℤ) * y ^ 2 = ((3 * q : ℕ) : ℤ) * z ^ 2 := by
        rw [Nat.cast_one, one_mul, Nat.cast_mul]; exact hA
      have hz0 : z ≠ 0 :=
        @z_ne_zero_of_ternary m₀ 1 (3 * q) x y z hm0_pos Nat.one_pos hm0_sq1 hm0_gt1 hxyz hA'
      have hB' : ((1 : ℕ) : ℤ) * u ^ 2 - ((257 : ℕ) : ℤ) * v ^ 2 = (q : ℤ) * w ^ 2 := by
        change (1 : ℤ) * u ^ 2 - 257 * v ^ 2 = (q : ℤ) * w ^ 2; rw [one_mul]; exact hB
      have hw0 : w ≠ 0 := @z_ne_zero_of_ternary 1 257 q u v w Nat.one_pos prime_257.pos
        (by rw [one_mul]; exact prime_257.squarefree) (by norm_num) huvw hB'
      have hA_F : (m₀ : F) * (x : F) ^ 2 - (y : F) ^ 2 = 3 * (q : F) * (z : F) ^ 2 := by
        exact_mod_cast hA
      have hB_F : (u : F) ^ 2 - 257 * (v : F) ^ 2 = (q : F) * (w : F) ^ 2 := by
        exact_mod_cast hB
      have ht_F : t ^ 2 = 17 * (m₀ : F) := by push_cast at ht; exact ht
      have hs0 : (q : F) * (z : F) * (w : F) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hqp.ne_zero) (Int.cast_ne_zero.mpr hz0))
          (Int.cast_ne_zero.mpr hw0)
      refine hcomb (y : F) ((x : F) * t / 17) 0 0 (u : F) 0 (v : F) 0
        ((q : F) * z * w) hs0 ?_
      rw [hnorm17, hnorm257, hB_F]
      have : (y : F) ^ 2 - 17 * ((x : F) * t / 17) ^ 2 =
          -((m₀ : F) * (x : F) ^ 2 - (y : F) ^ 2) := by
        rw [div_pow, mul_pow, ht_F]; ring
      rw [this, hA_F]; ring
  · by_cases h257 : 257 ∣ M
    · -- Subcase 3: M = 257 * m₀, 17 ∤ M, m₀ % 3 = 1
      obtain ⟨m₀, rfl⟩ := h257
      by_cases hm01 : m₀ = 1
      · subst hm01
        exact nine_is_biquadNorm_of_sq (Or.inr (Or.inl ⟨t, by rw [← sq, ht, mul_one]; norm_cast⟩))
      have hm0_sq : Squarefree m₀ := hM_sq.squarefree_of_dvd (dvd_mul_left m₀ 257)
      have hm0_odd : Odd m₀ := (Nat.odd_mul.mp hM_odd).2
      have hm0_3 : m₀ % 3 = 1 := by rw [Nat.mul_mod] at hM3; norm_num at hM3; omega
      have hm0_17 : ¬ 17 ∣ m₀ := fun hd => h17 (dvd_mul_of_dvd_right hd 257)
      exact nine_is_biquadNorm_quad_257 hm0_sq hm0_odd hm0_3 hm0_17 hm01
        (by push_cast at ht; exact ht)
    · -- Subcase 1: 17 ∤ M and 257 ∤ M
      obtain ⟨q, x, y, z, u, v, w, hqp, hxyz, huvw, hA, hB⟩ :=
        subcaseA_ternary hM_sq hM_odd hM3 h17 h257
      have hz0 : z ≠ 0 := @z_ne_zero_of_ternary M 17 (3 * q) x y z hM_pos prime_17.pos
        ((Nat.squarefree_mul (prime_17.coprime_iff_not_dvd.mpr h17).symm).mpr
          ⟨hM_sq, prime_17.squarefree⟩)
        (by nlinarith) hxyz (by push_cast; exact hA)
      have hB' : ((1 : ℕ) : ℤ) * u ^ 2 - ((257 : ℕ) : ℤ) * v ^ 2 = (q : ℤ) * w ^ 2 := by
        change (1 : ℤ) * u ^ 2 - 257 * v ^ 2 = (q : ℤ) * w ^ 2; rw [one_mul]; exact hB
      have hw0 : w ≠ 0 := @z_ne_zero_of_ternary 1 257 q u v w Nat.one_pos prime_257.pos
        (by rw [one_mul]; exact prime_257.squarefree) (by norm_num) huvw hB'
      have hA_F : (M : F) * (x : F) ^ 2 - 17 * (y : F) ^ 2 = 3 * (q : F) * (z : F) ^ 2 := by
        exact_mod_cast hA
      have hB_F : (u : F) ^ 2 - 257 * (v : F) ^ 2 = (q : F) * (w : F) ^ 2 := by
        exact_mod_cast hB
      have hs0 : (q : F) * (z : F) * (w : F) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hqp.ne_zero) (Int.cast_ne_zero.mpr hz0))
          (Int.cast_ne_zero.mpr hw0)
      refine hcomb ((x : F) * t) (y : F) 0 0 (u : F) 0 (v : F) 0
        ((q : F) * z * w) hs0 ?_
      rw [hnorm17, hnorm257, hB_F, mul_pow, ht, mul_comm ((x : F) ^ 2) (M : F), hA_F]; ring

/-! ### Section 3. Local squares at all places of `ℚ` and admissible `(3, 2)` extensions -/

open OMA.S_mo_361972

private lemma isSquare_17_infinitePlace (w : NumberField.InfinitePlace ℚ) :
    IsSquare (17 : w.Completion) := by
  let r : ℕ → ℚ := fun n => Nat.rec (4 : ℚ) (fun _ x => (x + 17 / x) / 2) n
  have hr_pos : ∀ n, (0 : ℚ) < r n := by
    intro n; induction n with
    | zero => change (0 : ℚ) < 4; norm_num
    | succ k ih =>
        change 0 < (r k + 17 / r k) / 2
        exact div_pos (add_pos ih (div_pos (by norm_num) ih)) (by norm_num)
  have hr_ge : ∀ n, (4 : ℚ) ≤ r n := by
    intro n; cases n with
    | zero => change (4 : ℚ) ≤ 4; norm_num
    | succ k =>
        have hk := hr_pos k
        have h17 : (17 : ℚ) ≤ r (k + 1) ^ 2 := by
          have : ((r k + 17 / r k) / 2) ^ 2 - 17 = ((r k - 17 / r k) / 2) ^ 2 := by
            field_simp [hk.ne']; ring
          change (17 : ℚ) ≤ ((r k + 17 / r k) / 2) ^ 2
          linarith [sq_nonneg ((r k - 17 / r k) / 2)]
        have hk1 := hr_pos (k + 1)
        nlinarith
  have hr_err : ∀ n, |r n ^ 2 - 17| ≤ (1 / 2 : ℚ) ^ n := by
    intro n; induction n with
    | zero => show |(4 : ℚ) ^ 2 - 17| ≤ (1 / 2 : ℚ) ^ 0; norm_num
    | succ k ih =>
        have hk := hr_pos k
        have hk4 := hr_ge k
        have hid : r (k + 1) ^ 2 - 17 = (r k ^ 2 - 17) ^ 2 / (4 * r k ^ 2) := by
          change ((r k + 17 / r k) / 2) ^ 2 - 17 = _
          field_simp [hk.ne']; ring
        have h4pos : (0 : ℚ) < 4 * r k ^ 2 := by nlinarith
        rw [hid, abs_div, abs_sq, abs_of_pos h4pos, div_le_iff₀ h4pos]
        have h1 : |r k ^ 2 - 17| ≤ 1 :=
          le_trans ih (pow_le_one₀ (by norm_num) (by norm_num))
        have h2 : (r k ^ 2 - 17) ^ 2 ≤ |r k ^ 2 - 17| := by
          rw [← sq_abs]
          have ha : 0 ≤ |r k ^ 2 - 17| := abs_nonneg _
          nlinarith
        have h3 : (64 : ℚ) ≤ 4 * r k ^ 2 := by nlinarith
        have hpow : (1 / 2 : ℚ) ^ (k + 1) = (1 / 2) * (1 / 2 : ℚ) ^ k := by
          rw [pow_succ]; ring
        have hp0 : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ k := pow_nonneg (by norm_num) k
        rw [hpow]; nlinarith
  have hr_step : ∀ n, |r (n + 1) - r n| ≤ (1 / 2 : ℚ) ^ n := by
    intro n
    have hk := hr_pos n
    have hk4 := hr_ge n
    have hid : r (n + 1) - r n = -(r n ^ 2 - 17) / (2 * r n) := by
      change (r n + 17 / r n) / 2 - r n = _
      field_simp [hk.ne']; ring
    have h2pos : (0 : ℚ) < 2 * r n := by linarith
    rw [hid, abs_div, abs_neg, abs_of_pos h2pos, div_le_iff₀ h2pos]
    have hp0 : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ n := pow_nonneg (by norm_num) n
    nlinarith [hr_err n]
  have hw_rat : ∀ q : ℚ, w q = |(q : ℝ)| := by
    intro q
    obtain ⟨φ, hφ⟩ := w.2
    change w.1 q = |(q : ℝ)|
    rw [← hφ]
    show ‖φ q‖ = |(q : ℝ)|
    rw [eq_ratCast, Complex.norm_ratCast]
  have hnorm_alg : ∀ q : ℚ, ‖algebraMap ℚ w.Completion q‖ = |(q : ℝ)| := by
    intro q
    have h1 : ‖(WithAbs.toAbs w.1 q : w.Completion)‖ = ‖WithAbs.toAbs w.1 q‖ :=
      UniformSpace.Completion.norm_coe _
    have h2 : algebraMap ℚ w.Completion q = (WithAbs.toAbs w.1 q : w.Completion) := rfl
    rw [h2, h1]
    exact hw_rat q
  let f : ℕ → w.Completion := fun n => algebraMap ℚ w.Completion (r n)
  have hdist : ∀ m n, dist (f m) (f n) = |((r m - r n : ℚ) : ℝ)| := by
    intro m n
    rw [dist_eq_norm, show f m - f n = algebraMap ℚ w.Completion (r m - r n) from
      (map_sub _ _ _).symm, hnorm_alg]
  have hcauchy : CauchySeq f := by
    refine cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) (fun n => ?_)
    rw [hdist n (n + 1), one_mul, ← abs_neg,
      show -((r n - r (n + 1) : ℚ) : ℝ) = ((r (n + 1) - r n : ℚ) : ℝ) by push_cast; ring,
      ← Rat.cast_abs]
    have hpow_c : (1 / 2 : ℝ) ^ n = (((1 / 2 : ℚ) ^ n : ℚ) : ℝ) := by push_cast; rfl
    rw [hpow_c]; exact Rat.cast_le.mpr (hr_step n)
  obtain ⟨s, hs⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨s, ?_⟩
  have hsq_tend : Filter.Tendsto (fun n => f n * f n - 17) Filter.atTop (nhds (s * s - 17)) :=
    (hs.mul hs).sub tendsto_const_nhds
  have hzero_tend : Filter.Tendsto (fun n => f n * f n - 17) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow) ε hε
    refine ⟨N, fun n hn => ?_⟩
    have heq : f n * f n - 17 = algebraMap ℚ w.Completion (r n ^ 2 - 17) := by
      simp only [f, sq, map_sub, map_mul, map_ofNat]
    rw [dist_zero_right, heq, hnorm_alg]
    have hle : |((r n ^ 2 - 17 : ℚ) : ℝ)| ≤ (1 / 2 : ℝ) ^ n := by
      rw [← Rat.cast_abs, show (1 / 2 : ℝ) ^ n = (((1 / 2 : ℚ) ^ n : ℚ) : ℝ) by push_cast; rfl]
      exact Rat.cast_le.mpr (hr_err n)
    have hlt : (1 / 2 : ℝ) ^ n < ε := by
      have := hN n hn
      rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at this
      exact this
    exact lt_of_le_of_lt hle hlt
  exact (eq_of_sub_eq_zero (tendsto_nhds_unique hsq_tend hzero_tend)).symm

private lemma hensel_seq_two :
    ∃ a : ℕ → ℤ, ∀ n : ℕ,
      (2 : ℤ) ^ (n + 3) ∣ a n ^ 2 - 17 ∧ (2 : ℤ) ^ (n + 2) ∣ a (n + 1) - a n := by
  have hstep : ∀ (n : ℕ) (x : ℤ), Odd x → (2 : ℤ) ^ (n + 3) ∣ x ^ 2 - 17 →
      ∃ y : ℤ, Odd y ∧ (2 : ℤ) ^ (n + 4) ∣ y ^ 2 - 17 ∧ (2 : ℤ) ^ (n + 2) ∣ y - x := by
    intro n x hodd ⟨t, ht⟩
    set y := x + (2 : ℤ) ^ (n + 2) * t
    have hy_odd : Odd y := by
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k + 2 ^ (n + 1) * t, by dsimp [y]; rw [hk]; ring⟩
    have hy_sub : (2 : ℤ) ^ (n + 2) ∣ y - x := ⟨t, by dsimp [y]; ring⟩
    have hy_sq : (2 : ℤ) ^ (n + 4) ∣ y ^ 2 - 17 := by
      obtain ⟨k, hk⟩ := hodd
      refine ⟨t * (k + 1) + (2 : ℤ) ^ n * t ^ 2, ?_⟩
      have hid : y ^ 2 - 17 = (x ^ 2 - 17) + (2 : ℤ) ^ (n + 3) * x * t +
          (2 : ℤ) ^ (2 * n + 4) * t ^ 2 := by dsimp [y]; ring
      rw [hid, ht, hk, show 2 * n + 4 = (n + 4) + n by omega, pow_add]; ring
    exact ⟨y, hy_odd, hy_sq, hy_sub⟩
  classical
  let seq : ∀ n : ℕ, {x : ℤ // Odd x ∧ (2 : ℤ) ^ (n + 3) ∣ x ^ 2 - 17} :=
    Nat.rec ⟨1, odd_one, ⟨-2, by norm_num⟩⟩
      (fun n cur =>
        let h := hstep n cur.1 cur.2.1 cur.2.2
        ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.1⟩)
  refine ⟨fun n => (seq n).1, fun n => ⟨(seq n).2.2, ?_⟩⟩
  exact (Classical.choose_spec (hstep n (seq n).1 (seq n).2.1 (seq n).2.2)).2.2

private lemma hensel_seq_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {d x₀ : ℤ}
    (hx0 : ¬ (p : ℤ) ∣ x₀) (hd0 : (p : ℤ) ∣ x₀ ^ 2 - d) :
    ∃ a : ℕ → ℤ, ∀ n : ℕ,
      (p : ℤ) ^ (n + 1) ∣ a n ^ 2 - d ∧ (p : ℤ) ^ (n + 1) ∣ a (n + 1) - a n := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h2_ndvd : ¬ (p : ℤ) ∣ 2 := fun hd =>
    hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp (by exact_mod_cast hd)).symm
  have hcop : IsCoprime (2 * x₀) (p : ℤ) :=
    (hpz.coprime_iff_not_dvd.mpr (fun hd => (hpz.dvd_mul.mp hd).elim h2_ndvd hx0)).symm
  obtain ⟨inv, β, hinv⟩ := hcop
  have hstep : ∀ (n : ℕ) (x : ℤ), (p : ℤ) ∣ x - x₀ → (p : ℤ) ^ (n + 1) ∣ x ^ 2 - d →
      ∃ y : ℤ, (p : ℤ) ∣ y - x₀ ∧ (p : ℤ) ^ (n + 2) ∣ y ^ 2 - d ∧
        (p : ℤ) ^ (n + 1) ∣ y - x := by
    intro n x hxx ⟨t, ht⟩
    set y := x - (p : ℤ) ^ (n + 1) * (t * inv)
    obtain ⟨s, hs⟩ := hxx
    refine ⟨y, ?_, ?_, ⟨-(t * inv), by dsimp [y]; ring⟩⟩
    · refine ⟨s - (p : ℤ) ^ n * (t * inv), ?_⟩
      have : y - x₀ = (x - x₀) - (p : ℤ) ^ (n + 1) * (t * inv) := by dsimp [y]; ring
      rw [this, hs]; ring
    · refine ⟨t * (β - 2 * s * inv) + (p : ℤ) ^ n * (t * inv) ^ 2, ?_⟩
      have h1 : 1 - 2 * x * inv = (p : ℤ) * (β - 2 * s * inv) := by
        linear_combination -hinv - 2 * inv * hs
      calc y ^ 2 - d = (x ^ 2 - d) - 2 * x * inv * ((p : ℤ) ^ (n + 1) * t) +
              (p : ℤ) ^ (2 * n + 2) * (t * inv) ^ 2 := by dsimp [y]; ring
        _ = (p : ℤ) ^ (n + 1) * t * (1 - 2 * x * inv) +
              (p : ℤ) ^ (n + 2) * ((p : ℤ) ^ n * (t * inv) ^ 2) := by
            rw [ht, show 2 * n + 2 = (n + 2) + n by omega, pow_add]; ring
        _ = (p : ℤ) ^ (n + 2) * (t * (β - 2 * s * inv) + (p : ℤ) ^ n * (t * inv) ^ 2) := by
            rw [h1]; ring
  classical
  let seq : ∀ n : ℕ, {x : ℤ // (p : ℤ) ∣ x - x₀ ∧ (p : ℤ) ^ (n + 1) ∣ x ^ 2 - d} :=
    Nat.rec ⟨x₀, by simp, by simpa using hd0⟩
      (fun n cur =>
        let h := hstep n cur.1 cur.2.1 cur.2.2
        ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.1⟩)
  refine ⟨fun n => (seq n).1, fun n => ⟨(seq n).2.2, ?_⟩⟩
  exact (Classical.choose_spec (hstep n (seq n).1 (seq n).2.1 (seq n).2.2)).2.2

private lemma isSquare_of_hensel_seq (v : IsDedekindDomain.HeightOneSpectrum
    (NumberField.RingOfIntegers ℚ)) {p : ℕ} (hp_mem :
      (p : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal)
    {d : ℤ} {a : ℕ → ℤ}
    (herr : ∀ n : ℕ, (p : ℤ) ^ (n + 1) ∣ a n ^ 2 - d)
    (hstep : ∀ n : ℕ, (p : ℤ) ^ (n + 1) ∣ a (n + 1) - a n) :
    IsSquare ((d : v.adicCompletion ℚ)) := by
  let K := v.adicCompletion ℚ
  have hval_int : ∀ z : ℤ, Valued.v (z : K) ≤ 1 := by
    intro z
    have hvr : Valued.v (algebraMap ℚ K (z : ℚ)) = v.valuation ℚ (z : ℚ) :=
      IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (z : ℚ)
    have hq : (z : ℚ) = algebraMap (NumberField.RingOfIntegers ℚ) ℚ z := by simp
    have hzc : (z : K) = algebraMap ℚ K (z : ℚ) := by simp
    rw [hzc, hvr, hq]
    exact v.valuation_le_one (z : NumberField.RingOfIntegers ℚ)
  have hval_p : Valued.v (p : K) ≤ (↑(Multiplicative.ofAdd (-1 : ℤ)) :
      WithZero (Multiplicative ℤ)) := by
    have hvr : Valued.v (algebraMap ℚ K (p : ℚ)) = v.valuation ℚ (p : ℚ) :=
      IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (p : ℚ)
    have hq : (p : ℚ) = algebraMap (NumberField.RingOfIntegers ℚ) ℚ p := by simp
    have hpc : (p : K) = algebraMap ℚ K (p : ℚ) := by simp
    rw [hpc, hvr, hq, v.valuation_of_algebraMap]
    exact (v.intValuation_le_pow_iff_mem _ 1).mpr (by simpa using hp_mem)
  have hval_dvd : ∀ (z : ℤ) (m : ℕ), (p : ℤ) ^ m ∣ z →
      Valued.v (z : K) ≤ (↑(Multiplicative.ofAdd (-(m : ℤ))) :
        WithZero (Multiplicative ℤ)) := by
    intro z m ⟨t, ht⟩
    have hz : (z : K) = (p : K) ^ m * (t : K) := by
      rw [ht, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    rw [hz, map_mul, map_pow]
    calc Valued.v (p : K) ^ m * Valued.v (t : K)
        ≤ Valued.v (p : K) ^ m * 1 := mul_le_mul_right (hval_int t) _
      _ = Valued.v (p : K) ^ m := mul_one _
      _ ≤ (↑(Multiplicative.ofAdd (-1 : ℤ)) : WithZero (Multiplicative ℤ)) ^ m :=
          pow_le_pow_left' hval_p m
      _ = ↑(Multiplicative.ofAdd (-(m : ℤ))) := by
          rw [← WithZero.coe_pow, ← ofAdd_nsmul]; simp
  let f : ℕ → K := fun n => (a n : K)
  have hdist_adj : ∀ n : ℕ, Valued.v (f (n + 1) - f n) ≤
      (↑(Multiplicative.ofAdd (-((n + 1 : ℕ) : ℤ))) : WithZero (Multiplicative ℤ)) := by
    intro n
    have : f (n + 1) - f n = ((a (n + 1) - a n : ℤ) : K) := by simp [f]
    rw [this]; exact hval_dvd _ _ (hstep n)
  have hdist_ge : ∀ m k : ℕ, Valued.v (f (m + k) - f m) ≤
      (↑(Multiplicative.ofAdd (-((m + 1 : ℕ) : ℤ))) : WithZero (Multiplicative ℤ)) := by
    intro m k; induction k with
    | zero => simp
    | succ k ih =>
        have hsplit : f (m + (k + 1)) - f m =
            (f (m + k + 1) - f (m + k)) + (f (m + k) - f m) := by ring
        rw [hsplit]
        refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ih)
        refine le_trans (hdist_adj (m + k)) ?_
        rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]; omega
  have hex_N : ∀ γ : (MonoidWithZeroHom.ofClass
        (Valued.v : Valuation K (WithZero (Multiplicative ℤ)))).ValueGroup₀ˣ,
      ∃ N : ℕ, ∀ (y : K) (m : ℕ), N ≤ m →
        Valued.v y ≤ (↑(Multiplicative.ofAdd (-((m + 1 : ℕ) : ℤ))) :
          WithZero (Multiplicative ℤ)) →
        Valued.v.restrict y < γ.1 := by
    intro γ
    let emb := MonoidWithZeroHom.ValueGroup₀.embedding (f := MonoidWithZeroHom.ofClass
      (Valued.v : Valuation K (WithZero (Multiplicative ℤ))))
    have hne : emb γ.1 ≠ 0 := fun h0 =>
      Units.ne_zero γ ((map_eq_zero_iff emb
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective).mp h0)
    obtain ⟨u, hu⟩ := WithZero.ne_zero_iff_exists.mp hne
    refine ⟨(-(Multiplicative.toAdd u)).toNat, fun y m hm hy => ?_⟩
    rw [Valuation.restrict_lt_iff_lt_embedding]
    refine lt_of_le_of_lt hy ?_
    change (↑(Multiplicative.ofAdd (-((m + 1 : ℕ) : ℤ))) : WithZero (Multiplicative ℤ)) < emb γ.1
    rw [← hu, WithZero.coe_lt_coe]
    change -((m + 1 : ℕ) : ℤ) < Multiplicative.toAdd u
    omega
  have hcauchy : CauchySeq f := by
    refine (Valued.hasBasis_uniformity K (WithZero (Multiplicative ℤ))).cauchySeq_iff.mpr ?_
    intro γ _
    obtain ⟨N, hN⟩ := hex_N γ
    refine ⟨N, fun m hm n hn => ?_⟩
    rcases le_total m n with hmn | hnm
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      exact hN (f (m + k) - f m) m hm (hdist_ge m k)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
      refine hN (f n - f (n + k)) n hn ?_
      rw [show f n - f (n + k) = -(f (n + k) - f n) by ring, Valuation.map_neg]
      exact hdist_ge n k
  obtain ⟨s, hs⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨s, ?_⟩
  have h1 : Filter.Tendsto (fun n => f n * f n - (d : K)) Filter.atTop (nhds (s * s - d)) :=
    (hs.mul hs).sub tendsto_const_nhds
  have h2 : Filter.Tendsto (fun n => f n * f n - (d : K)) Filter.atTop (nhds 0) := by
    rw [(Valued.hasBasis_nhds_zero K (WithZero (Multiplicative ℤ))).tendsto_right_iff]
    intro γ _
    obtain ⟨N, hN⟩ := hex_N γ
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    refine hN (f n * f n - (d : K)) n hn ?_
    have hrw : f n * f n - (d : K) = ((a n ^ 2 - d : ℤ) : K) := by dsimp [f]; push_cast; ring
    rw [hrw]
    exact hval_dvd _ _ (herr n)
  exact (eq_of_sub_eq_zero (tendsto_nhds_unique h1 h2)).symm

private lemma local_sq_finitePlace
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    let K := v.adicCompletion ℚ
    IsSquare (17 : K) ∨ IsSquare (257 : K) ∨ IsSquare (4369 : K) := by
  dsimp only
  set I : Ideal ℤ := Ideal.comap (algebraMap ℤ (NumberField.RingOfIntegers ℚ)) v.asIdeal
  have hIp : I.IsPrime := v.isPrime.comap _
  have hIne : I ≠ ⊥ := by
    intro h0
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    obtain ⟨z, hz⟩ :=
      IsIntegrallyClosed.isIntegral_iff.mp (NumberField.RingOfIntegers.isIntegral_coe x)
    have hzx : x = algebraMap ℤ (NumberField.RingOfIntegers ℚ) z := by
      apply NumberField.RingOfIntegers.ext
      change (x : ℚ) = (z : ℚ); exact hz.symm
    have hzI : z ∈ I := by change algebraMap ℤ _ z ∈ v.asIdeal; rwa [← hzx]
    rw [h0, Ideal.mem_bot] at hzI
    exact hx0 (by rw [hzx, hzI, map_zero])
  obtain ⟨z, hzI, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hIne
  have hna_pos : 0 < z.natAbs := Int.natAbs_pos.mpr hz0
  have hna_mem : (z.natAbs : ℤ) ∈ I := by
    rcases Int.natAbs_eq z with h | h
    · rwa [h] at hzI
    · have : -(z.natAbs : ℤ) ∈ I := h ▸ hzI
      exact (Ideal.neg_mem_iff I).mp this
  obtain ⟨p, hp, hpmem⟩ : ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∈ I := by
    have : ∀ n : ℕ, n ≠ 0 → (n : ℤ) ∈ I → ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∈ I := by
      intro n; induction n using Nat.strong_induction_on with
      | h n ih =>
        intro hn0 hnm
        have hn1 : n ≠ 1 :=
          fun h => hIp.ne_top (Ideal.eq_top_of_isUnit_mem I (by simpa [h] using hnm) isUnit_one)
        have hpf : n.minFac.Prime := Nat.minFac_prime hn1
        obtain ⟨k, hnk⟩ := Nat.minFac_dvd n
        set p := n.minFac
        have hp : p.Prime := hpf
        rw [hnk] at hnm hn0
        rw [Nat.cast_mul] at hnm
        rcases hIp.mem_or_mem hnm with h1 | h2
        · exact ⟨p, hp, h1⟩
        · have hk0 : k ≠ 0 := fun h => hn0 (by simp [h])
          exact ih k (hnk.symm ▸ lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hk0) hp.one_lt) hk0 h2
    exact this z.natAbs hna_pos.ne' hna_mem
  have hp_v : (p : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal := by simpa [I] using hpmem
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨a, ha⟩ := hensel_seq_two
    left
    refine isSquare_of_hensel_seq v hp_v
      (fun n => dvd_trans (pow_dvd_pow 2 (by omega)) (ha n).1)
      (fun n => dvd_trans (pow_dvd_pow 2 (by omega)) (ha n).2)
  by_cases hp17 : p = 17
  · subst hp17
    obtain ⟨a, ha⟩ := hensel_seq_odd (p := 17) prime_17 (by norm_num)
      (d := 257) (x₀ := 6) (by norm_num) (by norm_num)
    exact Or.inr (Or.inl (by
      simpa using isSquare_of_hensel_seq v hp_v (fun n => (ha n).1) (fun n => (ha n).2)))
  by_cases hp257 : p = 257
  · subst hp257
    obtain ⟨a, ha⟩ := hensel_seq_odd (p := 257) prime_257 (by norm_num)
      (d := 17) (x₀ := 70) (by norm_num) (by norm_num)
    exact Or.inl (by
      simpa using isSquare_of_hensel_seq v hp_v (fun n => (ha n).1) (fun n => (ha n).2))
  have : Fact p.Prime := ⟨hp⟩
  have h17_nz : ((17 : ℤ) : ZMod p) ≠ 0 := fun h0 =>
    hp17 (((prime_17).dvd_iff_eq hp.ne_one).mp
      (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd 17 p).mp h0)).symm
  have h257_nz : ((257 : ℤ) : ZMod p) ≠ 0 := fun h0 =>
    hp257 (((prime_257).dvd_iff_eq hp.ne_one).mp
      (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd 257 p).mp h0)).symm
  have h4369_nz : ((4369 : ℤ) : ZMod p) ≠ 0 := by
    have : ((4369 : ℤ) : ZMod p) = ((17 : ℤ) : ZMod p) * ((257 : ℤ) : ZMod p) := by
      rw [← Int.cast_mul]; norm_num
    rw [this]; exact mul_ne_zero h17_nz h257_nz
  have hlift : ∀ d : ℤ, ((d : ZMod p) ≠ 0) → legendreSym p d = 1 →
      IsSquare ((d : v.adicCompletion ℚ)) := by
    intro d hdnz hleg
    obtain ⟨r, hr⟩ := (legendreSym.eq_one_iff p hdnz).mp hleg
    have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact hdnz hr
    set x₀ : ℤ := (r.val : ℤ)
    have hcast : (x₀ : ZMod p) = r := by simp [x₀]
    have hx0 : ¬ (p : ℤ) ∣ x₀ := fun hd =>
      hr0 (by rw [← hcast]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd x₀ p).mpr hd)
    have hd0 : (p : ℤ) ∣ x₀ ^ 2 - d := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hcast, sq, ← hr, sub_self]
    obtain ⟨a, ha⟩ := hensel_seq_odd hp hp2 hx0 hd0
    exact isSquare_of_hensel_seq v hp_v (fun n => (ha n).1) (fun n => (ha n).2)
  rcases legendreSym.eq_one_or_neg_one p h17_nz with h1 | h1
  · exact Or.inl (by simpa using hlift 17 h17_nz h1)
  · rcases legendreSym.eq_one_or_neg_one p h257_nz with h2 | h2
    · exact Or.inr (Or.inl (by simpa using hlift 257 h257_nz h2))
    · have hleg4369 : legendreSym p 4369 = 1 := by
        rw [show (4369 : ℤ) = 17 * 257 by norm_num, legendreSym.mul, h1, h2]; norm_num
      exact Or.inr (Or.inr (by simpa using hlift 4369 h4369_nz hleg4369))

/- Classification of admissible `(p = 3, d = 2)` extensions -/

private lemma rat_sqfree_part {q : ℚ} (hq : 0 < q) :
    ∃ (M : ℕ) (s : ℚ), Squarefree M ∧ s ≠ 0 ∧ q = (M : ℚ) * s ^ 2 := by
  have hnat : ∀ n : ℕ, 0 < n → ∃ m k : ℕ, Squarefree m ∧ 0 < k ∧ n = m * k ^ 2 := by
    intro n hpos
    obtain ⟨m, k, h, hsq⟩ := Nat.sq_mul_squarefree n
    have hk0 : 0 < k := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at h; omega)
    exact ⟨m, k, hsq, hk0, by rw [← h]; ring⟩
  have hnum_pos : 0 < q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hq.ne')
  obtain ⟨M, k, hMsq, hk, hprod⟩ := hnat (q.num.natAbs * q.den) (mul_pos hnum_pos q.pos)
  refine ⟨M, (k : ℚ) / q.den, hMsq,
    div_ne_zero (Nat.cast_ne_zero.mpr hk.ne') (Nat.cast_ne_zero.mpr q.pos.ne'), ?_⟩
  have hnum_eq : (q.num : ℚ) = (q.num.natAbs : ℚ) := by
    have hz := congrArg (Int.cast (R := ℚ)) (Int.ofNat_natAbs_of_nonneg (Rat.num_pos.mpr hq).le)
    rw [Int.cast_natCast] at hz; exact hz.symm
  have hprod_q : (q.num.natAbs : ℚ) * q.den = (M : ℚ) * (k : ℚ) ^ 2 := by exact_mod_cast hprod
  have hd0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  conv_lhs => rw [← Rat.num_div_den q, hnum_eq]
  field_simp [hd0]; linarith

private lemma classify_admissible_3_2 (F : Type) [Field F] [NumberField F]
    (hadm : IsAdmissibleExtension 3 2 F) :
    ∃ (M : ℕ) (t : F), Squarefree M ∧ Odd M ∧ M % 3 = 2 ∧ t ^ 2 = (M : F) := by
  obtain ⟨htot, _, _, hdeg, htame, hinert⟩ := hadm
  have : NumberField.IsTotallyReal F := htot
  -- Pick `α ∈ F` not in `ℚ`
  have hex_not_rat : ∃ α : F, ∀ q : ℚ, α ≠ algebraMap ℚ F q := by
    by_contra hall
    have hsurj : Function.Surjective (algebraMap ℚ F) := fun α => by
      by_contra hno
      exact hall ⟨α, fun q hq => hno ⟨q, hq.symm⟩⟩
    have hle : Module.finrank ℚ F ≤ Module.finrank ℚ ℚ :=
      LinearMap.finrank_le_finrank_of_surjective (f := Algebra.linearMap ℚ F) hsurj
    rw [Module.finrank_self, hdeg] at hle; omega
  obtain ⟨α, hα⟩ := hex_not_rat
  have hint_α : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  set P := minpoly ℚ α
  have hdegP : P.natDegree = 2 := by
    have hdvd : P.natDegree ∣ 2 := by
      rw [← hdeg, ← IntermediateField.adjoin.finrank hint_α]
      have := Module.finrank_mul_finrank ℚ ↥(IntermediateField.adjoin ℚ {α}) F
      exact ⟨_, this.symm⟩
    have hgt1 : 1 < P.natDegree := by
      have hpos : 0 < P.natDegree := minpoly.natDegree_pos hint_α
      by_contra hle
      have h1 : P.natDegree = 1 := by omega
      have hmon := minpoly.monic hint_α
      have hPeq : P = Polynomial.X + Polynomial.C (P.coeff 0) := by
        rw [Polynomial.eq_X_add_C_of_natDegree_le_one h1.le]
        have : P.coeff 1 = 1 := by rw [← h1]; exact hmon
        simp [this]
      have haev := minpoly.aeval ℚ α
      change Polynomial.aeval α P = 0 at haev
      rw [hPeq, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at haev
      exact hα (-P.coeff 0) (by rw [map_neg]; exact eq_neg_of_add_eq_zero_left haev)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h | h <;> omega
  have hmonP : P.Monic := minpoly.monic hint_α
  set b := P.coeff 1
  set c := P.coeff 0
  have hPeq : P = Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c := by
    ext k
    rcases k with _ | _ | _ | k
    · simp [c]
    · simp [b]
    · have : P.coeff 2 = 1 := by rw [← hdegP]; exact hmonP
      simp [this]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [Polynomial.coeff_X_pow]
  have hroot : α ^ 2 + algebraMap ℚ F b * α + algebraMap ℚ F c = 0 := by
    have h := minpoly.aeval ℚ α
    change Polynomial.aeval α P = 0 at h
    rw [hPeq] at h; simpa using h
  set β : F := α + algebraMap ℚ F (b / 2)
  set q : ℚ := b ^ 2 / 4 - c
  have hβ_sq : β ^ 2 = algebraMap ℚ F q := by
    simp only [β, q, map_sub, map_div₀, map_pow, map_ofNat]
    linear_combination hroot
  have hβ_nrat : ∀ r : ℚ, β ≠ algebraMap ℚ F r := fun r hr =>
    hα (r - b / 2) (by dsimp [β] at hr; rw [map_sub]; exact eq_sub_of_add_eq hr)
  have hq_ne0 : q ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hβ_sq
    exact hβ_nrat 0 (by simpa using eq_zero_of_pow_eq_zero hβ_sq)
  -- Use `NumberField.IsTotallyReal F` to get `0 < q`
  have hq_pos : 0 < q := by
    classical
    obtain ⟨w⟩ : Nonempty (NumberField.InfinitePlace F) := inferInstance
    have hreal : w.IsReal := NumberField.IsTotallyReal.isReal w
    let φ : F →+* ℂ := w.embedding
    have hφ_real : ∀ x : F, (φ x).im = 0 := fun x => by
      have hr : starRingEnd ℂ (φ x) = φ x :=
        congrFun (congrArg DFunLike.coe (NumberField.InfinitePlace.isReal_iff.mp hreal)) x
      have him := congrArg Complex.im hr
      simp at him; linarith
    have him := hφ_real β
    have hre : (φ (algebraMap ℚ F q)).re = (q : ℝ) := by simp
    have hsq_re : (φ (algebraMap ℚ F q)).re = (φ β).re ^ 2 := by
      rw [← hβ_sq, sq, map_mul, Complex.mul_re, him]; ring
    have hnn : (0 : ℝ) ≤ q := by rw [← hre, hsq_re]; exact sq_nonneg _
    exact lt_of_le_of_ne (by exact_mod_cast hnn) hq_ne0.symm
  obtain ⟨M, s, hM_sq, hs0, hq_eq⟩ := rat_sqfree_part hq_pos
  set t : F := β * (algebraMap ℚ F s)⁻¹
  have ht_sq : t ^ 2 = (M : F) := by
    have hsf : algebraMap ℚ F s ≠ 0 := by simpa using hs0
    dsimp [t]; rw [mul_pow, hβ_sq, hq_eq]; push_cast; field_simp [hsf]
  have ht_nrat : ∀ r : ℚ, t ≠ algebraMap ℚ F r := fun r hr =>
    hβ_nrat (r * s) (by
      have hsf : algebraMap ℚ F s ≠ 0 := by simpa using hs0
      dsimp [t] at hr; rw [map_mul, ← hr]; field_simp [hsf])
  have hM_gt1 : 1 < M := by
    by_cases hM0 : M = 0
    · subst hM0; exact (not_squarefree_zero hM_sq).elim
    by_cases hM1 : M = 1
    · subst hM1
      have ht1 : t ^ 2 = 1 := by simpa using ht_sq
      rcases sq_eq_one_iff.mp ht1 with h1 | h1
      · exact (ht_nrat 1 (h1.trans (map_one (algebraMap ℚ F)).symm)).elim
      · exact (ht_nrat (-1) (h1.trans (by simp))).elim
    omega
  -- Construct `tO : RingOfIntegers F` with `(tO : F) = t` and `tO ^ 2 = M`
  have ht_int : IsIntegral ℤ t :=
    ⟨Polynomial.X ^ 2 - Polynomial.C (M : ℤ), Polynomial.monic_X_pow_sub_C _ (by norm_num),
      by simp [ht_sq]⟩
  let tO : NumberField.RingOfIntegers F := ⟨t, ht_int⟩
  have htO_sq : tO ^ 2 = (M : NumberField.RingOfIntegers F) := by
    apply NumberField.RingOfIntegers.ext; change t ^ 2 = (M : F); exact ht_sq
  -- Helper: any element `u + v * t` basis of `F` over `ℚ`, and trace of `t` is `0`, norm is `-M`
  have hbasis : ∀ x : F, ∃ u v : ℚ, x = (u : F) + (v : F) * t := by
    intro x
    have hlin : LinearIndependent ℚ ![ (1 : F), t ] := by
      rw [LinearIndependent.pair_iff]
      intro a b hab
      by_cases hb0 : b = 0
      · subst hb0; simp at hab; exact ⟨hab, rfl⟩
      · exfalso; apply ht_nrat (-a / b)
        have hbf : (b : F) ≠ 0 := by exact_mod_cast hb0
        have hab' : (a : F) + (b : F) * t = 0 := by simpa [Algebra.smul_def] using hab
        rw [eq_ratCast]; push_cast; field_simp [hbf]; linear_combination hab'
    let B : Module.Basis (Fin 2) ℚ F :=
      basisOfLinearIndependentOfCardEqFinrank hlin (by simp [hdeg])
    refine ⟨B.repr x 0, B.repr x 1, ?_⟩
    have hx := (B.sum_repr x).symm
    rw [Fin.sum_univ_two] at hx
    simpa [B, Algebra.smul_def] using hx
  have hconj_int : ∀ x : NumberField.RingOfIntegers F,
      ∃ (two_u n : ℤ), ∀ u v : ℚ, (x : F) = (u : F) + (v : F) * t →
        2 * u = (two_u : ℚ) ∧ u ^ 2 - (M : ℚ) * v ^ 2 = (n : ℚ) := by
    intro x
    obtain ⟨u, v, huv⟩ := hbasis (x : F)
    have huniq : ∀ u' v' : ℚ, (x : F) = (u' : F) + (v' : F) * t → u' = u ∧ v' = v := by
      intro u' v' h'
      have hdiff : ((u' - u : ℚ) : F) + ((v' - v : ℚ) : F) * t = 0 := by
        push_cast; linear_combination h'.symm + huv
      by_cases hv : v' - v = 0
      · have hv_eq : v' = v := sub_eq_zero.mp hv
        rw [hv, Rat.cast_zero, zero_mul, add_zero] at hdiff
        exact ⟨sub_eq_zero.mp (by exact_mod_cast hdiff), hv_eq⟩
      · exfalso; apply ht_nrat (-(u' - u) / (v' - v))
        have hvf : (v' : F) - (v : F) ≠ 0 := by
          have : ((v' - v : ℚ) : F) ≠ 0 := by exact_mod_cast hv
          simpa using this
        rw [eq_ratCast]; push_cast; rw [eq_div_iff hvf]
        push_cast at hdiff; linear_combination hdiff
    by_cases hv0 : v = 0
    · have hxu : (x : F) = algebraMap ℚ F u := by simpa [hv0] using huv
      have hu_int : IsIntegral ℤ u := by
        have hxQ : IsIntegral ℤ (x : F) := x.2
        rw [hxu] at hxQ
        obtain ⟨P, hPm, hPr⟩ := hxQ
        refine ⟨P, hPm, (algebraMap ℚ F).injective ?_⟩
        rw [map_zero, ← hPr]
        simp [Polynomial.eval₂_eq_sum_range]
      obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hu_int
      refine ⟨2 * z, z ^ 2, fun u' v' h' => ?_⟩
      obtain ⟨rfl, rfl⟩ := huniq u' v' h'
      simp [hv0]
    · set Q : Polynomial ℚ :=
        Polynomial.X ^ 2 - Polynomial.C (2 * u) * Polynomial.X +
          Polynomial.C (u ^ 2 - (M : ℚ) * v ^ 2)
      have hdegQ : Q.natDegree = 2 := by
        dsimp only [Q]; compute_degree!
      have hQm : Q.Monic := by
        dsimp only [Q]; monicity!
      have hQr : Polynomial.aeval (x : F) Q = 0 := by
        simp only [Q, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        rw [huv]
        simp only [eq_ratCast]; push_cast; linear_combination (v : F) ^ 2 * ht_sq
      have hmin : minpoly ℚ (x : F) = Q := by
        have hdvd := minpoly.dvd ℚ (x : F) hQr
        have hdegm : (minpoly ℚ (x : F)).natDegree = 2 := by
          have hle := Polynomial.natDegree_le_of_dvd hdvd hQm.ne_zero
          have hpos := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := ℚ) (x : F))
          by_contra hne2
          have h1 : (minpoly ℚ (x : F)).natDegree = 1 := by omega
          have hm1 := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ) (x : F))
          have heq1 : minpoly ℚ (x : F) =
            Polynomial.X + Polynomial.C ((minpoly ℚ (x : F)).coeff 0) := by
            rw [Polynomial.eq_X_add_C_of_natDegree_le_one h1.le]
            have : (minpoly ℚ (x : F)).coeff 1 = 1 := by rw [← h1]; exact hm1
            simp [this]
          have hr1 := minpoly.aeval ℚ (x : F)
          rw [heq1] at hr1; simp at hr1
          have ⟨_, hv'⟩ := huniq (-(minpoly ℚ (x : F)).coeff 0) 0 (by
            simpa using eq_neg_of_add_eq_zero_left hr1)
          exact hv0 hv'.symm
        exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic
          (Algebra.IsIntegral.isIntegral (R := ℚ) (x : F))) hQm hdvd (by omega) |>.symm
      have hx_int : IsIntegral ℤ (x : F) := NumberField.RingOfIntegers.isIntegral_coe x
      have hPZeq := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx_int
      set PZ := minpoly ℤ (x : F)
      have hQeq : Q = Polynomial.map (algebraMap ℤ ℚ) PZ := hmin.symm.trans hPZeq
      refine ⟨-PZ.coeff 1, PZ.coeff 0, fun u' v' h' => ?_⟩
      obtain ⟨rfl, rfl⟩ := huniq u' v' h'
      have hc1 := congrArg (fun R => R.coeff 1) hQeq
      have hc0 := congrArg (fun R => R.coeff 0) hQeq
      simp only [Q, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C,
        Polynomial.coeff_map, eq_intCast] at hc1 hc0
      norm_num at hc1 hc0
      exact ⟨by push_cast; linarith, by linarith⟩
  -- Prove `Odd M` from `IsEverywhereTamelyRamified F` at `q = 2`
  have hM_odd : Odd M := by
    by_contra hnot_odd
    obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hnot_odd
    have hM2k : M = 2 * k := by omega
    have hk_odd : Odd k := by
      by_contra hne
      obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp hne
      exact Nat.prime_two.not_isUnit (hM_sq 2 ⟨j, by omega⟩)
    set J : Ideal (NumberField.RingOfIntegers F) :=
      Ideal.span {(2 : NumberField.RingOfIntegers F), tO}
    have hJ_ne_top : J ≠ ⊤ := by
      intro htop
      rw [Ideal.eq_top_iff_one, Ideal.mem_span_pair] at htop
      obtain ⟨a, b, hab⟩ := htop
      have heq_t : tO * b = 1 - 2 * a := by linear_combination hab
      obtain ⟨u_a, v_a, haF⟩ := hbasis (a : F)
      obtain ⟨ta, na, hia⟩ := hconj_int a
      obtain ⟨hta, hna⟩ := hia u_a v_a haF
      obtain ⟨u_b, v_b, hbF⟩ := hbasis (b : F)
      obtain ⟨_, nb, hib⟩ := hconj_int b
      obtain ⟨_, hnb⟩ := hib u_b v_b hbF
      have hnorm_lhs : (1 - 2 * u_a) ^ 2 - (M : ℚ) * (-2 * v_a) ^ 2 =
          -(M : ℚ) * (u_b ^ 2 - (M : ℚ) * v_b ^ 2) := by
        have hF : (tO * b : F) = (1 - 2 * a : F) := congrArg Subtype.val heq_t
        change t * (b : F) = 1 - 2 * (a : F) at hF
        rw [haF, hbF] at hF
        have htb : t * ((u_b : F) + (v_b : F) * t) = ((M * v_b : ℚ) : F) + (u_b : F) * t := by
          push_cast; linear_combination (v_b : F) * ht_sq
        have hrhs : 1 - 2 * ((u_a : F) + (v_a : F) * t) =
            ((1 - 2 * u_a : ℚ) : F) + ((-2 * v_a : ℚ) : F) * t := by push_cast; ring
        rw [htb, hrhs] at hF
        have hvu : u_b = -2 * v_a ∧ (M : ℚ) * v_b = 1 - 2 * u_a := by
          by_cases hd : u_b - (-2 * v_a) = 0
          · have h1 : u_b = -2 * v_a := sub_eq_zero.mp hd
            have : (((M : ℚ) * v_b - (1 - 2 * u_a) : ℚ) : F) = 0 := by
              push_cast; rw [h1] at hF; push_cast at hF; linear_combination hF
            exact ⟨h1, sub_eq_zero.mp (by exact_mod_cast this)⟩
          · exfalso; apply ht_nrat ((1 - 2 * u_a - (M : ℚ) * v_b) / (u_b - (-2 * v_a)))
            have hdf : (u_b : F) + 2 * (v_a : F) ≠ 0 := by
              have : ((u_b - (-2 * v_a) : ℚ) : F) ≠ 0 := by exact_mod_cast hd
              push_cast at this; simpa [sub_neg_eq_add] using this
            rw [eq_ratCast, Rat.cast_div]
            have hdeq : ((u_b - -2 * v_a : ℚ) : F) = (u_b : F) + 2 * (v_a : F) := by
              push_cast; ring
            rw [hdeq, eq_div_iff hdf]
            push_cast; push_cast at hF; linear_combination hF
        rw [hvu.1]
        have : (1 - 2 * u_a) ^ 2 = (M : ℚ) ^ 2 * v_b ^ 2 := by rw [← hvu.2]; ring
        rw [this]; ring
      have hint_eq : 1 - 2 * ta + 4 * na = -(M : ℤ) * nb := by
        have hq_id : ((1 - 2 * ta + 4 * na : ℤ) : ℚ) = ((-(M : ℤ) * nb : ℤ) : ℚ) := by
          push_cast; rw [← hta, ← hna, ← hnb]; linarith
        exact_mod_cast hq_id
      have h2k_z : (M : ℤ) = 2 * (k : ℤ) := by exact_mod_cast hM2k
      have hodd1 : (1 - 2 * ta + 4 * na) % 2 = 1 := by omega
      have heven1 : (-(2 * (k : ℤ)) * nb) % 2 = 0 := by
        rw [show -(2 * (k : ℤ)) * nb = 2 * (-(k : ℤ) * nb) by ring]; omega
      rw [h2k_z] at hint_eq; omega
    obtain ⟨P, hPmax, hJP⟩ := J.exists_le_maximal hJ_ne_top
    have hPp : P.IsPrime := hPmax.isPrime
    have h2P : (2 : NumberField.RingOfIntegers F) ∈ P :=
      hJP (Ideal.subset_span (by simp))
    have htP : tO ∈ P := hJP (Ideal.subset_span (by simp))
    have hPne : P ≠ ⊥ := fun h0 => by
      rw [h0, Ideal.mem_bot] at h2P
      exact (by norm_num : (2 : ℚ) ≠ 0) (by
        have := congrArg (fun x : NumberField.RingOfIntegers F => (x : F)) h2P
        exact_mod_cast this)
    have h2_P2 : (2 : NumberField.RingOfIntegers F) ∈ P ^ 2 := by
      have h4 : (4 : NumberField.RingOfIntegers F) ∈ P ^ 2 := by
        rw [sq, show (4 : NumberField.RingOfIntegers F) = 2 * 2 by norm_num]
        exact Ideal.mul_mem_mul h2P h2P
      have h2k : (2 * (k : NumberField.RingOfIntegers F)) ∈ P ^ 2 := by
        have : (2 * (k : NumberField.RingOfIntegers F)) = tO * tO := by
          rw [← sq, htO_sq, hM2k]; push_cast; rfl
        rw [this, sq]; exact Ideal.mul_mem_mul htP htP
      obtain ⟨m, rfl⟩ := hk_odd
      have : (2 : NumberField.RingOfIntegers F) =
          2 * ((2 * m + 1 : ℕ) : NumberField.RingOfIntegers F) -
          (m : NumberField.RingOfIntegers F) * 4 := by push_cast; ring
      rw [this]
      exact sub_mem h2k ((P ^ 2).mul_mem_left _ h4)
    have hunder : P.under ℤ = Ideal.span {(2 : ℤ)} := by
      have h2max : (Ideal.span {(2 : ℤ)}).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible
      have hle : Ideal.span {(2 : ℤ)} ≤ P.under ℤ := by
        rw [Ideal.span_singleton_le_iff_mem]; simpa using h2P
      have hup : (P.under ℤ).IsPrime := hPp.comap (algebraMap ℤ _)
      exact (h2max.eq_of_le hup.ne_top hle).symm
    have hint_basis : ∀ x : NumberField.RingOfIntegers F,
        ∃ a b : ℤ, x = (a : NumberField.RingOfIntegers F) +
          (b : NumberField.RingOfIntegers F) * tO := by
      intro x
      obtain ⟨u, v, huv⟩ := hbasis (x : F)
      obtain ⟨tu, nx, hix⟩ := hconj_int x
      obtain ⟨htu, hnx⟩ := hix u v huv
      have hV_sq : (M : ℚ) * (2 * v) ^ 2 = ((tu ^ 2 - 4 * nx : ℤ) : ℚ) := by
        push_cast; rw [← htu, ← hnx]; ring
      have hV_int : ∃ V : ℤ, 2 * v = (V : ℚ) := by
        set r := 2 * v
        have hden1 : r.den = 1 := by
          by_contra hne1
          set q := r.den.minFac
          have hqp : q.Prime := Nat.minFac_prime hne1
          have hqd : q ∣ r.den := Nat.minFac_dvd r.den
          have hqnum : ¬ (q : ℤ) ∣ r.num := fun hd =>
            hqp.not_isUnit (isUnit_iff_eq_one.mpr (Nat.dvd_one.mp
              (r.reduced.gcd_eq_one ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hd) hqd)))
          have heq_z : (M : ℤ) * r.num ^ 2 = (tu ^ 2 - 4 * nx) * (r.den : ℤ) ^ 2 := by
            have hd0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
            have h1 : (M : ℚ) * ((r.num : ℚ) / r.den) ^ 2 = ((tu ^ 2 - 4 * nx : ℤ) : ℚ) := by
              rwa [Rat.num_div_den]
            field_simp [hd0] at h1
            have h1' : (M : ℚ) * (r.num : ℚ) ^ 2 =
              ((tu ^ 2 - 4 * nx : ℤ) : ℚ) * (r.den : ℚ) ^ 2 := by linarith
            exact_mod_cast h1'
          have hq2_dvd : (q : ℤ) ^ 2 ∣ (M : ℤ) * r.num ^ 2 := by
            rw [heq_z]
            exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hqd) 2) _
          have hcop_q : IsCoprime ((q : ℤ) ^ 2) (r.num ^ 2) :=
            ((Nat.prime_iff_prime_int.mp hqp).coprime_iff_not_dvd.mpr hqnum).pow
          have hq2M : q * q ∣ M := by
            have := hcop_q.dvd_of_dvd_mul_right hq2_dvd
            rw [sq] at this; exact_mod_cast this
          exact hqp.not_isUnit (hM_sq q hq2M)
        exact ⟨r.num, by conv_lhs => rw [← Rat.num_div_den r, hden1]; simp⟩
      obtain ⟨V, hV⟩ := hV_int
      have hVz : tu ^ 2 - 4 * nx = (M : ℤ) * V ^ 2 := by
        apply Int.cast_injective (α := ℚ); rw [← hV_sq, hV]; push_cast; rfl
      have hM2z : (M : ℤ) = 2 * (k : ℤ) := by exact_mod_cast hM2k
      obtain ⟨km, hkm⟩ := hk_odd
      have hkz : (k : ℤ) = 2 * (km : ℤ) + 1 := by exact_mod_cast hkm
      have hV_even : 2 ∣ V := by
        by_contra hno
        obtain ⟨vh, hvh⟩ : ∃ vh : ℤ, V = 2 * vh + 1 := ⟨V / 2, by omega⟩
        rcases (show tu % 2 = 0 ∨ tu % 2 = 1 by omega) with h0 | h1
        · obtain ⟨th, hth⟩ : ∃ th : ℤ, tu = 2 * th := ⟨tu / 2, by omega⟩
          rw [hM2z, hkz, hvh, hth] at hVz
          have hrem4 : 2 * (2 * (km : ℤ) + 1) * (2 * vh + 1) ^ 2 =
              4 * ((km : ℤ) * (2 * vh + 1) ^ 2 + 2 * vh ^ 2 + 2 * vh) + 2 := by ring
          have h4d : 4 * (th ^ 2 - nx) = 2 * (2 * (km : ℤ) + 1) * (2 * vh + 1) ^ 2 := by linarith
          omega
        · obtain ⟨th, hth⟩ : ∃ th : ℤ, tu = 2 * th + 1 := ⟨tu / 2, by omega⟩
          have hodd_l : (tu ^ 2 - 4 * nx) % 2 = 1 := by
            rw [hth, show (2 * th + 1) ^ 2 - 4 * nx =
              2 * (2 * th ^ 2 + 2 * th - 2 * nx) + 1 by ring]
            omega
          have hev_r : ((M : ℤ) * V ^ 2) % 2 = 0 := by
            rw [hM2z, show 2 * (k : ℤ) * V ^ 2 = 2 * ((k : ℤ) * V ^ 2) by ring]; omega
          omega
      obtain ⟨b, rfl⟩ := hV_even
      have htu_even : 2 ∣ tu := by
        have h4 : tu ^ 2 = 4 * (nx + (M : ℤ) * b ^ 2) := by linarith
        by_contra hno
        obtain ⟨th, hth⟩ : ∃ th : ℤ, tu = 2 * th + 1 := ⟨tu / 2, by omega⟩
        have : 2 * (2 * th ^ 2 + 2 * th) + 1 = 4 * (nx + (M : ℤ) * b ^ 2) := by
          rw [← h4, hth]; ring
        omega
      obtain ⟨a, rfl⟩ := htu_even
      refine ⟨a, b, NumberField.RingOfIntegers.ext ?_⟩
      have hu_eq : u = (a : ℚ) := by push_cast at htu; linarith
      have hv_eq : v = (b : ℚ) := by push_cast at hV; linarith
      change (x : F) = (a : F) + (b : F) * t
      rw [huv, hu_eq, hv_eq]; simp
    have hP_eq_J : P = J := by
      refine le_antisymm (fun x hx => ?_) hJP
      obtain ⟨a, b, rfl⟩ := hint_basis x
      have haP : (a : NumberField.RingOfIntegers F) ∈ P := by
        simpa using sub_mem hx (P.mul_mem_left (b : NumberField.RingOfIntegers F) htP)
      have ha_under : a ∈ P.under ℤ := by simpa using haP
      rw [hunder, Ideal.mem_span_singleton] at ha_under
      obtain ⟨c, rfl⟩ := ha_under
      have h2J : (2 : NumberField.RingOfIntegers F) ∈ J := Ideal.subset_span (by simp)
      have htJ : tO ∈ J := Ideal.subset_span (by simp)
      have h1J : ((2 * c : ℤ) : NumberField.RingOfIntegers F) ∈ J := by
        rw [Int.cast_mul, Int.cast_ofNat, mul_comm]; exact J.mul_mem_left (c : _) h2J
      exact add_mem h1J (J.mul_mem_left (b : _) htJ)
    let RP := Localization.AtPrime P
    let fRP : NumberField.RingOfIntegers F →+* RP := algebraMap _ RP
    let mRP : Ideal RP := Ideal.map fRP P
    let IRP : Ideal RP := Ideal.map (algebraMap ℤ RP) (P.under ℤ)
    have hIRP_eq : IRP = Ideal.span {fRP 2} := by
      dsimp [IRP]
      rw [hunder, Ideal.map_span, Set.image_singleton,
        IsScalarTower.algebraMap_apply ℤ (NumberField.RingOfIntegers F) RP, map_ofNat]
    have hk_notP : (k : NumberField.RingOfIntegers F) ∉ P := by
      intro hkP
      have hk_u : (k : ℤ) ∈ P.under ℤ := by simpa using hkP
      rw [hunder, Ideal.mem_span_singleton] at hk_u
      obtain ⟨km, hkm⟩ := hk_odd
      obtain ⟨w, hw⟩ := hk_u
      have hkz : (k : ℤ) = 2 * (km : ℤ) + 1 := by exact_mod_cast hkm
      omega
    have hk_unit : IsUnit (fRP (k : NumberField.RingOfIntegers F)) :=
      IsLocalization.map_units RP (⟨(k : _), hk_notP⟩ : P.primeCompl)
    have h2_eq_t2 : IRP = Ideal.span {fRP tO ^ 2} := by
      rw [hIRP_eq]
      have hrel : fRP tO ^ 2 = fRP 2 * fRP (k : _) := by
        rw [← map_pow, ← map_mul, htO_sq, hM2k]; push_cast; rfl
      apply le_antisymm <;> rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      · obtain ⟨u, hu⟩ := hk_unit
        exact ⟨↑u⁻¹, by rw [hrel, ← hu, mul_assoc, Units.mul_inv, mul_one]⟩
      · exact ⟨fRP (k : _), hrel⟩
    have hm_eq_t : mRP = Ideal.span {fRP tO} := by
      have hmJ : mRP = Ideal.map fRP J := congrArg (Ideal.map fRP) hP_eq_J
      rw [hmJ]; dsimp [J]; rw [Ideal.map_span]
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro _ ⟨y, hy, rfl⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl
        · have h2m : fRP 2 ∈ Ideal.span {fRP tO ^ 2} := by
            rw [← h2_eq_t2, hIRP_eq]; exact Ideal.mem_span_singleton_self _
          obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp h2m
          exact Ideal.mem_span_singleton.mpr ⟨fRP tO * w, by rw [hw]; ring⟩
        · exact Ideal.mem_span_singleton_self _
      · rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.subset_span ⟨tO, by simp, rfl⟩
    have hm_eq_loc : mRP = IsLocalRing.maximalIdeal RP :=
      Localization.AtPrime.map_eq_maximalIdeal
    have hm_max : mRP.IsMaximal := by
      rw [hm_eq_loc]; exact IsLocalRing.maximalIdeal.isMaximal RP
    have ht_ne0 : fRP tO ≠ 0 := by
      intro h0
      obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl RP tO).mp h0
      have hs0 : (s : NumberField.RingOfIntegers F) ≠ 0 := fun h => s.2 (h ▸ P.zero_mem)
      have ht0 : tO ≠ 0 := fun h => by
        have h1 := congrArg (fun z : NumberField.RingOfIntegers F => (z ^ 2 : _)) h
        simp only [htO_sq, zero_pow (by norm_num : 2 ≠ 0)] at h1
        have h2 := congrArg (fun z : NumberField.RingOfIntegers F => (z : F)) h1
        have h3 : M = 0 := by exact_mod_cast h2
        omega
      exact (mul_ne_zero hs0 ht0) (by simpa [mul_comm] using hs)
    have hI_le_m : IRP ≤ mRP := by
      rw [h2_eq_t2, hm_eq_t, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨fRP tO, sq _⟩
    -- Direct length computation: submodules of `Q := RP ⧸ IRP` are strictly `{⊥, Nsub, ⊤}`!
    let Q := RP ⧸ IRP
    let Nsub : Submodule RP Q := Submodule.map (Submodule.mkQ IRP) mRP
    have hsub_class : ∀ S : Submodule RP Q, S = ⊥ ∨ S = Nsub ∨ S = ⊤ := by
      intro S
      let I : Ideal RP := S.comap (Submodule.mkQ IRP)
      have hI_ge : IRP ≤ I := fun x hx => by
        change Submodule.mkQ IRP x ∈ S
        have hz : Submodule.mkQ IRP x = 0 := (Submodule.Quotient.mk_eq_zero IRP).mpr hx
        rw [hz]; exact S.zero_mem
      have hS_eq : S = Submodule.map (Submodule.mkQ IRP) I := by
        ext z; obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective IRP z
        refine ⟨fun hr => ⟨r, hr, rfl⟩, fun ⟨r', hr', heq⟩ => ?_⟩
        have hrr : Submodule.mkQ IRP r = Submodule.mkQ IRP r' := heq.symm
        change Submodule.mkQ IRP r ∈ S; rw [hrr]; exact hr'
      by_cases hIm : I ≤ mRP
      · by_cases hII : I ≤ IRP
        · left; rw [hS_eq, le_antisymm hII hI_ge]
          ext z; simp only [Submodule.mem_map, Submodule.mem_bot]
          refine ⟨fun ⟨x, hx, hxz⟩ => hxz ▸ (Submodule.Quotient.mk_eq_zero IRP).mpr hx,
            fun hz => ⟨0, IRP.zero_mem, hz.symm⟩⟩
        · right; left; rw [hS_eq]
          have hI_eq : I = mRP := by
            refine le_antisymm hIm ?_
            obtain ⟨x, hxI, hxnot⟩ := Set.not_subset.mp hII
            have hxm : x ∈ mRP := hIm hxI
            rw [hm_eq_t, Ideal.mem_span_singleton] at hxm
            obtain ⟨u, rfl⟩ := hxm
            have hu_not : u ∉ mRP := fun hum => by
              rw [hm_eq_t, Ideal.mem_span_singleton] at hum
              obtain ⟨w, rfl⟩ := hum
              exact hxnot (by
                change fRP tO * (fRP tO * w) ∈ IRP
                rw [h2_eq_t2, Ideal.mem_span_singleton]
                exact ⟨w, by ring⟩)
            have hu_unit : IsUnit u := by
              by_contra hnu
              obtain ⟨M', hM'max, huM'⟩ := Ideal.exists_le_maximal (Ideal.span {u})
                (Ideal.span_singleton_ne_top hnu)
              have hM'eq : M' = mRP := by
                have hloc : M' = IsLocalRing.maximalIdeal RP :=
                  IsLocalRing.eq_maximalIdeal hM'max
                exact hloc.trans hm_eq_loc.symm
              exact hu_not (hM'eq ▸ huM' (Ideal.mem_span_singleton_self u))
            obtain ⟨v, hv⟩ := hu_unit
            rw [hm_eq_t, Ideal.span_singleton_le_iff_mem]
            have : fRP tO = ↑v⁻¹ * (fRP tO * u) := by
              rw [← hv, mul_comm (fRP tO), ← mul_assoc, Units.inv_mul, one_mul]
            rw [this]; exact I.mul_mem_left _ hxI
          rw [hI_eq]
      · right; right; rw [hS_eq]
        have hItop : I = ⊤ := (by
          by_contra hnt
          obtain ⟨M', hM'max, hIM'⟩ := Ideal.exists_le_maximal I hnt
          have hM'eq : M' = mRP :=
            (IsLocalRing.eq_maximalIdeal hM'max).trans hm_eq_loc.symm
          exact hIm (hM'eq ▸ hIM'))
        rw [hItop]; ext z; obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective IRP z
        exact ⟨fun _ => trivial, fun _ => ⟨r, trivial, rfl⟩⟩
    have hbot_lt_N : (⊥ : Submodule RP Q) < Nsub := by
      refine lt_of_le_of_ne bot_le (fun h => ?_)
      have hmem : Submodule.mkQ IRP (fRP tO) ∈ Nsub :=
        ⟨fRP tO, by rw [hm_eq_t]; exact Ideal.mem_span_singleton_self _, rfl⟩
      rw [← h, Submodule.mem_bot] at hmem
      have hmem' : fRP tO ∈ IRP := (Submodule.Quotient.mk_eq_zero IRP).mp hmem
      rw [h2_eq_t2, Ideal.mem_span_singleton] at hmem'
      have hmem := hmem'
      obtain ⟨u, hu⟩ := hmem
      have hu1 : fRP tO * u = 1 :=
        mul_left_cancel₀ ht_ne0 (by linear_combination hu.symm)
      exact hm_max.ne_top (Ideal.eq_top_of_isUnit_mem mRP
        (by rw [hm_eq_t]; exact Ideal.mem_span_singleton_self _)
        (isUnit_iff_exists_inv.mpr ⟨u, hu1⟩))
    have hN_lt_top : Nsub < (⊤ : Submodule RP Q) := by
      refine lt_of_le_of_ne le_top (fun h => ?_)
      have hmem : Submodule.mkQ IRP 1 ∈ Nsub := by rw [h]; trivial
      obtain ⟨x, hxm, hx1⟩ := hmem
      have hsub : x - 1 ∈ IRP := (Submodule.Quotient.eq IRP).mp hx1
      have h1m : (1 : RP) ∈ mRP := by
        have := sub_mem hxm (hI_le_m hsub); rwa [sub_sub_cancel] at this
      exact hm_max.ne_top (Ideal.eq_top_of_isUnit_mem mRP h1m isUnit_one)
    have hlen_Q : Module.length RP Q = 2 := by
      classical
      rw [Module.length_eq_add_of_exact Nsub.subtype Nsub.mkQ Nsub.injective_subtype
        Nsub.mkQ_surjective (LinearMap.exact_subtype_mkQ Nsub)]
      have hsimp_N : IsSimpleModule RP Nsub := by
        have : Nontrivial Nsub := ⟨⟨0, ⟨Submodule.mkQ IRP (fRP tO),
          ⟨fRP tO, by rw [hm_eq_t]; exact Ideal.mem_span_singleton_self _, rfl⟩⟩, fun h0 => by
            have hz : fRP tO ∈ IRP :=
              (Submodule.Quotient.mk_eq_zero IRP).mp (congrArg Subtype.val h0).symm
            rw [h2_eq_t2, Ideal.mem_span_singleton] at hz
            obtain ⟨u, hu⟩ := hz
            have hu1 : fRP tO * u = 1 := mul_left_cancel₀ ht_ne0 (by linear_combination hu.symm)
            exact hm_max.ne_top (Ideal.eq_top_of_isUnit_mem mRP
              (by rw [hm_eq_t]; exact Ideal.mem_span_singleton_self _)
              (isUnit_iff_exists_inv.mpr ⟨u, hu1⟩))⟩⟩
        rw [isSimpleModule_iff]
        refine { eq_bot_or_eq_top := fun S => ?_ }
        let S' : Submodule RP Q := S.map Nsub.subtype
        have hS'_le : S' ≤ Nsub := by rintro _ ⟨y, _, rfl⟩; exact y.2
        rcases hsub_class S' with hb | hN | ht
        · left; ext y; constructor
          · intro hy; have : (y : Q) ∈ (⊥ : Submodule RP Q) := hb ▸ ⟨y, hy, rfl⟩
            exact Subtype.ext this
          · intro hy; rw [(Submodule.mem_bot RP).mp hy]; exact S.zero_mem
        · right; ext y; refine ⟨fun _ => trivial, fun _ => ?_⟩
          have : (y : Q) ∈ S' := hN.symm ▸ y.2
          obtain ⟨y', hy', heq⟩ := this
          exact (Subtype.ext heq : y' = y) ▸ hy'
        · exfalso; exact hN_lt_top.not_ge (ht ▸ hS'_le)
      have hsimp_Q : IsSimpleModule RP (Q ⧸ Nsub) := by
        have : Nontrivial (Q ⧸ Nsub) :=
          ⟨⟨0, Submodule.mkQ Nsub (Submodule.mkQ IRP 1), fun h0 => by
          have h1N : Submodule.mkQ IRP 1 ∈ Nsub :=
            (Submodule.Quotient.mk_eq_zero Nsub).mp h0.symm
          exact hN_lt_top.ne (top_unique fun z _ => by
            obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective IRP z
            have hsm : Submodule.mkQ IRP r = r • Submodule.mkQ IRP 1 := by
              rw [← map_smul, smul_eq_mul, mul_one]
            change Submodule.mkQ IRP r ∈ Nsub; rw [hsm]; exact Nsub.smul_mem r h1N)⟩⟩
        rw [isSimpleModule_iff]
        refine { eq_bot_or_eq_top := fun S => ?_ }
        let S' : Submodule RP Q := S.comap Nsub.mkQ
        have hN_le : Nsub ≤ S' := fun x hx => by
          change Submodule.mkQ Nsub x ∈ S
          have hz : Nsub.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero Nsub).mpr hx
          rw [hz]; exact S.zero_mem
        rcases hsub_class S' with hb | hN | ht
        · exfalso; exact hbot_lt_N.not_ge (hb ▸ hN_le)
        · left; ext z; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective Nsub z
          change x ∈ S' ↔ Submodule.mkQ Nsub x = 0
          rw [hN]; exact (Submodule.Quotient.mk_eq_zero Nsub).symm
        · right; ext z; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective Nsub z
          change x ∈ S' ↔ True; simp [ht]
      rw [Module.length_eq_one_iff.mpr hsimp_N, Module.length_eq_one_iff.mpr hsimp_Q]
      norm_num
    have heq2 : P.ramificationIdx ℤ = 2 := by
      rw [Ideal.ramificationIdx, dif_pos hPp]
      change (Module.length RP Q).toNat = 2
      rw [hlen_Q]; rfl
    exact htame 2 Nat.prime_two P hPp hPne h2P (by rw [heq2])
  -- Prove `M % 3 = 2` from `IsPrimeInert F 3`
  have hM3 : M % 3 = 2 := by
    set I3 := Ideal.map (algebraMap ℤ (NumberField.RingOfIntegers F)) (Ideal.span {(3 : ℤ)})
    have hI3p : I3.IsPrime := hinert
    have hmem_I3 : ∀ x : NumberField.RingOfIntegers F, x ∈ I3 ↔
        ∃ y : NumberField.RingOfIntegers F, x = 3 * y := by
      intro x
      simp only [I3, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton,
        dvd_iff_exists_eq_mul_left, map_ofNat, mul_comm]
    have hrem : M % 3 = 0 ∨ M % 3 = 1 ∨ M % 3 = 2 := by omega
    rcases hrem with h0 | h1 | h2
    · exfalso
      obtain ⟨k, hk⟩ : 3 ∣ M := Nat.dvd_of_mod_eq_zero h0
      have ht2_mem : tO * tO ∈ I3 :=
        (hmem_I3 _).mpr ⟨(k : NumberField.RingOfIntegers F), by
          rw [← sq, htO_sq, hk]; push_cast; rfl⟩
      obtain ⟨y, hy⟩ := (hmem_I3 tO).mp (hI3p.mem_or_mem ht2_mem |>.elim id id)
      have hy_F : (y : F) = (0 : ℚ) + (1 / 3 : ℚ) * t := by
        have := congrArg (fun z : NumberField.RingOfIntegers F => (z : F)) hy
        change t = 3 * (y : F) at this; push_cast; linear_combination -(1 / 3 : F) * this
      obtain ⟨_, ny, hiy⟩ := hconj_int y
      have ⟨_, hny⟩ := hiy 0 (1 / 3) hy_F
      have h9 : (M : ℤ) = 9 * (-ny) := by
        have : (M : ℚ) = ((9 * (-ny) : ℤ) : ℚ) := by push_cast; linarith
        exact_mod_cast this
      exact Nat.prime_three.not_isUnit (hM_sq 3 ⟨(-ny).toNat, by omega⟩)
    · exfalso
      obtain ⟨k, hk⟩ : 3 ∣ M - 1 := by omega
      have hprod_mem : (tO - 1) * (tO + 1) ∈ I3 :=
        (hmem_I3 _).mpr ⟨(k : NumberField.RingOfIntegers F), by
          have hM1 : (M : NumberField.RingOfIntegers F) - 1 =
            3 * (k : NumberField.RingOfIntegers F) := by
            have : M = 3 * k + 1 := by omega
            conv_lhs => rw [this]
            push_cast; ring
          calc (tO - 1) * (tO + 1) = tO ^ 2 - 1 := by ring
            _ = (M : NumberField.RingOfIntegers F) - 1 := by rw [htO_sq]
            _ = 3 * (k : NumberField.RingOfIntegers F) := hM1⟩
      rcases hI3p.mem_or_mem hprod_mem with hm | hm
      · obtain ⟨y, hy⟩ := (hmem_I3 _).mp hm
        have hy_F : (y : F) = (-1 / 3 : ℚ) + (1 / 3 : ℚ) * t := by
          have := congrArg (fun z : NumberField.RingOfIntegers F => (z : F)) hy
          change t - 1 = 3 * (y : F) at this; push_cast; linear_combination -(1 / 3 : F) * this
        obtain ⟨ty, _, hiy⟩ := hconj_int y
        have ⟨hty, _⟩ := hiy (-1 / 3) (1 / 3) hy_F
        have : 3 * ty = -2 := by
          have : ((3 * ty : ℤ) : ℚ) = (-2 : ℚ) := by push_cast; linarith
          exact_mod_cast this
        omega
      · obtain ⟨y, hy⟩ := (hmem_I3 _).mp hm
        have hy_F : (y : F) = (1 / 3 : ℚ) + (1 / 3 : ℚ) * t := by
          have := congrArg (fun z : NumberField.RingOfIntegers F => (z : F)) hy
          change t + 1 = 3 * (y : F) at this; push_cast; linear_combination -(1 / 3 : F) * this
        obtain ⟨ty, _, hiy⟩ := hconj_int y
        have ⟨hty, _⟩ := hiy (1 / 3) (1 / 3) hy_F
        have : 3 * ty = 2 := by
          have : ((3 * ty : ℤ) : ℚ) = (2 : ℚ) := by push_cast; linarith
          exact_mod_cast this
        omega
    · exact h2
  exact ⟨M, t, hM_sq, hM_odd, hM3, ht_sq⟩

/-! ### Section 4. The norm-one biquadratic torus `T = R¹_{K/ℚ} 𝔾_m` is connected reductive -/

private lemma rat_ringHom_apply_eq {A : Type} [CommRing A] (f g : ℚ →+* A) (r : ℚ) :
    f r = g r := by
  have hd : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
  have h1 : f r * f (r.den : ℚ) = f (r.num : ℚ) := by
    rw [← map_mul, Rat.mul_den_eq_num]
  have h2 : g r * g (r.den : ℚ) = g (r.num : ℚ) := by
    rw [← map_mul, Rat.mul_den_eq_num]
  have hd_eq : f (r.den : ℚ) = g (r.den : ℚ) := by rw [map_natCast, map_natCast]
  have hn_eq : f (r.num : ℚ) = g (r.num : ℚ) := by rw [map_intCast, map_intCast]
  have hinv : g (r.den : ℚ) * g (r.den : ℚ)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hd, map_one]
  calc f r = f r * (g (r.den : ℚ) * g (r.den : ℚ)⁻¹) := by rw [hinv, mul_one]
    _ = (f r * f (r.den : ℚ)) * g (r.den : ℚ)⁻¹ := by rw [hd_eq, mul_assoc]
    _ = (g r * g (r.den : ℚ)) * g (r.den : ℚ)⁻¹ := by rw [h1, hn_eq, h2]
    _ = g r := by rw [mul_assoc, hinv, mul_one]

private noncomputable def linEqs : Set (MvPolynomial (Fin 4 × Fin 4) ℚ) :=
  let v := fun (i j : Fin 4) => MvPolynomial.X (R := ℚ) (i, j)
  { v 1 1 - v 0 0, v 2 2 - v 0 0, v 3 3 - v 0 0,
    v 0 1 - 17 * v 1 0, v 2 3 - 17 * v 1 0, v 3 2 - v 1 0,
    v 0 2 - 257 * v 2 0, v 1 3 - 257 * v 2 0, v 3 1 - v 2 0,
    v 0 3 - 4369 * v 3 0, v 1 2 - 257 * v 3 0, v 2 1 - 17 * v 3 0 }

private noncomputable def detEq : MvPolynomial (Fin 4 × Fin 4) ℚ :=
  Matrix.det (fun i j : Fin 4 => MvPolynomial.X (R := ℚ) (i, j)) - 1

private noncomputable def torusEqs : Set (MvPolynomial (Fin 4 × Fin 4) ℚ) :=
  insert detEq linEqs

private lemma torusEqs_iff {R : Type} [CommRing R] [Algebra ℚ R]
    (M : Matrix (Fin 4) (Fin 4) R) :
    (∀ f ∈ torusEqs, evalMat f M = 0) ↔
      M = biquadMat (M 0 0) (M 1 0) (M 2 0) (M 3 0) ∧
      biquadNorm (M 0 0) (M 1 0) (M 2 0) (M 3 0) = 1 := by
  have heval_det : evalMat detEq M = M.det - 1 := by
    unfold evalMat detEq
    let φ : MvPolynomial (Fin 4 × Fin 4) ℚ →+* R :=
      (MvPolynomial.aeval (fun ij : Fin 4 × Fin 4 => M ij.1 ij.2)).toRingHom
    change φ ((Matrix.of fun i j : Fin 4 => MvPolynomial.X (i, j)).det - 1) = M.det - 1
    rw [map_sub, map_one, RingHom.map_det]
    have hmat : φ.mapMatrix (Matrix.of fun i j : Fin 4 => MvPolynomial.X (i, j)) = M := by
      ext i j; simp [φ]
    rw [hmat]
  constructor
  · intro hall
    have hdet : M.det = 1 := sub_eq_zero.mp (heval_det ▸ hall detEq (Set.mem_insert _ _))
    have hlin : ∀ f ∈ linEqs, evalMat f M = 0 :=
      fun f hf => hall f (Set.mem_insert_of_mem _ hf)
    have hM : M = biquadMat (M 0 0) (M 1 0) (M 2 0) (M 3 0) := by
      have hm : ∀ a b : MvPolynomial (Fin 4 × Fin 4) ℚ, a - b ∈ linEqs →
          MvPolynomial.aeval (fun ij : Fin 4 × Fin 4 => M ij.1 ij.2) a =
          MvPolynomial.aeval (fun ij : Fin 4 × Fin 4 => M ij.1 ij.2) b := fun a b h => by
        have h0 : MvPolynomial.aeval (fun ij : Fin 4 × Fin 4 => M ij.1 ij.2) (a - b) = 0 :=
          hlin (a - b) h
        rw [map_sub] at h0; exact sub_eq_zero.mp h0
      let Xv : Fin 4 → Fin 4 → MvPolynomial (Fin 4 × Fin 4) ℚ := fun i j => MvPolynomial.X (i, j)
      have e1 : M 1 1 = M 0 0 := by simpa [Xv] using hm (Xv 1 1) (Xv 0 0) (Or.inl rfl)
      have e2 : M 2 2 = M 0 0 := by simpa [Xv] using hm (Xv 2 2) (Xv 0 0) (Or.inr (Or.inl rfl))
      have e3 : M 3 3 = M 0 0 := by
        simpa [Xv] using hm (Xv 3 3) (Xv 0 0) (Or.inr (Or.inr (Or.inl rfl)))
      have e4 : M 0 1 = 17 * M 1 0 := by
        simpa [Xv] using hm (Xv 0 1) (17 * Xv 1 0) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      have e6 : M 2 3 = 17 * M 1 0 := by
        simpa [Xv] using hm (Xv 2 3) (17 * Xv 1 0) (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl rfl)))))
      have e5 : M 3 2 = M 1 0 := by
        simpa [Xv] using hm (Xv 3 2) (Xv 1 0)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      have e7 : M 0 2 = 257 * M 2 0 := by
        simpa [Xv] using hm (Xv 0 2) (257 * Xv 2 0)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      have e9 : M 1 3 = 257 * M 2 0 := by
        simpa [Xv] using hm (Xv 1 3) (257 * Xv 2 0)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      have e8 : M 3 1 = M 2 0 := by
        simpa [Xv] using hm (Xv 3 1) (Xv 2 0)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      have e10 : M 0 3 = 4369 * M 3 0 := by
        simpa [Xv] using hm (Xv 0 3) (4369 * Xv 3 0) (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      have e11 : M 1 2 = 257 * M 3 0 := by
        simpa [Xv] using hm (Xv 1 2) (257 * Xv 3 0) (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      have e12 : M 2 1 = 17 * M 3 0 := by
        simpa [Xv] using hm (Xv 2 1) (17 * Xv 3 0) (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))))
      ext i j; fin_cases i <;> fin_cases j <;> simp [biquadMat, *]
    refine ⟨hM, ?_⟩
    rw [← det_biquadMat, ← hM, hdet]
  · rintro ⟨hM, hnorm⟩ f (rfl | hf)
    · rw [heval_det, hM, det_biquadMat, hnorm, sub_self]
    · have hev : evalMat f M = evalMat f (biquadMat (M 0 0) (M 1 0) (M 2 0) (M 3 0)) := by
        rw [← hM]
      rw [hev]
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [evalMat, biquadMat]

private noncomputable def biquadGL {R : Type} [CommRing R] (a b c d : R)
    (hu : IsUnit (biquadNorm a b c d)) : Matrix.GeneralLinearGroup (Fin 4) R :=
  Matrix.GeneralLinearGroup.mk'' (biquadMat a b c d) (by rwa [det_biquadMat])

private noncomputable def normOneTorus : LinearAlgGroupQ 4 where
  equations := torusEqs
  one_mem R _ _ := by
    rw [torusEqs_iff]
    refine ⟨by simpa using (biquadMat_one R).symm, ?_⟩
    simp [biquadNorm]
  mul_mem R _ _ g h hg hh := by
    obtain ⟨hgM, hgn⟩ := (torusEqs_iff g.1).mp hg
    obtain ⟨hhM, hhn⟩ := (torusEqs_iff h.1).mp hh
    rw [torusEqs_iff]
    set A := g.1 0 0 * h.1 0 0 + 17 * g.1 1 0 * h.1 1 0 +
      257 * g.1 2 0 * h.1 2 0 + 4369 * g.1 3 0 * h.1 3 0
    set B := g.1 0 0 * h.1 1 0 + g.1 1 0 * h.1 0 0 +
      257 * g.1 2 0 * h.1 3 0 + 257 * g.1 3 0 * h.1 2 0
    set C := g.1 0 0 * h.1 2 0 + 17 * g.1 1 0 * h.1 3 0 +
      g.1 2 0 * h.1 0 0 + 17 * g.1 3 0 * h.1 1 0
    set D := g.1 0 0 * h.1 3 0 + g.1 1 0 * h.1 2 0 +
      g.1 2 0 * h.1 1 0 + g.1 3 0 * h.1 0 0
    have hmul : (g * h).1 = biquadMat A B C D := by
      change g.1 * h.1 = _; rw [hgM, hhM, biquadMat_mul]
    have h0 : (g * h).1 0 0 = A := by rw [hmul]; rfl
    have h1 : (g * h).1 1 0 = B := by rw [hmul]; rfl
    have h2 : (g * h).1 2 0 = C := by rw [hmul]; rfl
    have h3 : (g * h).1 3 0 = D := by rw [hmul]; rfl
    rw [h0, h1, h2, h3]
    exact ⟨hmul, by rw [biquadNorm_mul, hgn, hhn, mul_one]⟩
  inv_mem R _ _ g hg := by
    obtain ⟨hgM, hgn⟩ := (torusEqs_iff g.1).mp hg
    obtain ⟨a', b', c', d', hadj⟩ := biquadMat_adj (g.1 0 0) (g.1 1 0) (g.1 2 0) (g.1 3 0)
    rw [hgn, biquadMat_one] at hadj
    have hinv : g⁻¹.1 = biquadMat a' b' c' d' := by
      calc g⁻¹.1 = g⁻¹.1 * (g.1 * biquadMat a' b' c' d') := by rw [hgM, hadj, mul_one]
        _ = (g⁻¹.1 * g.1) * biquadMat a' b' c' d' := by rw [Matrix.mul_assoc]
        _ = biquadMat a' b' c' d' := by
            have : g⁻¹.1 * g.1 = 1 := by exact congrArg Units.val (inv_mul_cancel g)
            rw [this, one_mul]
    rw [torusEqs_iff]
    have h0 : g⁻¹.1 0 0 = a' := by rw [hinv]; rfl
    have h1 : g⁻¹.1 1 0 = b' := by rw [hinv]; rfl
    have h2 : g⁻¹.1 2 0 = c' := by rw [hinv]; rfl
    have h3 : g⁻¹.1 3 0 = d' := by rw [hinv]; rfl
    rw [h0, h1, h2, h3]
    refine ⟨hinv, ?_⟩
    have := congrArg Matrix.det hadj
    rw [Matrix.det_mul, det_biquadMat, det_biquadMat, hgn, one_mul, Matrix.det_one] at this
    exact this

private noncomputable def sqrt17QBar : QBar :=
  Classical.choose (IsAlgClosed.exists_eq_mul_self (17 : QBar))

private lemma sqrt17QBar_sq : sqrt17QBar ^ 2 = 17 := by
  rw [sq]; exact (Classical.choose_spec (IsAlgClosed.exists_eq_mul_self (17 : QBar))).symm

private lemma sqrt17QBar_ne : sqrt17QBar ≠ 0 := by
  intro h; have := sqrt17QBar_sq; rw [h] at this; norm_num at this

private noncomputable def sqrt257QBar : QBar :=
  Classical.choose (IsAlgClosed.exists_eq_mul_self (257 : QBar))

private lemma sqrt257QBar_sq : sqrt257QBar ^ 2 = 257 := by
  rw [sq]; exact (Classical.choose_spec (IsAlgClosed.exists_eq_mul_self (257 : QBar))).symm

private lemma sqrt257QBar_ne : sqrt257QBar ≠ 0 := by
  intro h; have := sqrt257QBar_sq; rw [h] at this; norm_num at this

private noncomputable def biquadFromEig {R : Type} [CommRing R] [Algebra QBar R]
    (l0 l1 l2 l3 : R) : Fin 4 → R :=
  let i4 := algebraMap QBar R (1 / 4 : QBar)
  let i17 := algebraMap QBar R ((4 * sqrt17QBar)⁻¹)
  let i257 := algebraMap QBar R ((4 * sqrt257QBar)⁻¹)
  let i4369 := algebraMap QBar R ((4 * sqrt17QBar * sqrt257QBar)⁻¹)
  ![ i4 * (l0 + l1 + l2 + l3),
     i17 * (l0 - l1 + l2 - l3),
     i257 * (l0 + l1 - l2 - l3),
     i4369 * (l0 - l1 - l2 + l3) ]

private lemma normOneTorus_isConnectedReductive : IsConnectedReductive normOneTorus := by
  set s1 := sqrt17QBar
  set s2 := sqrt257QBar
  have hs1 : s1 ^ 2 = 17 := sqrt17QBar_sq
  have hs2 : s2 ^ 2 = 257 := sqrt257QBar_sq
  have hs10 : s1 ≠ 0 := sqrt17QBar_ne
  have hs20 : s2 ≠ 0 := sqrt257QBar_ne
  constructor
  · -- Prove `IsDomain (CoordRingQBar normOneTorus)` via isomorphism with `QBar[x₀±¹, x₁±¹, x₂±¹]`
    let P3 := MvPolynomial (Fin 3) QBar
    let mono : P3 := MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2
    have hmono_ne : mono ≠ 0 :=
      mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1))
        (MvPolynomial.X_ne_zero 2)
    let L := Localization.Away mono
    let l0 : L := algebraMap P3 L (MvPolynomial.X 0)
    let l1 : L := algebraMap P3 L (MvPolynomial.X 1)
    let l2 : L := algebraMap P3 L (MvPolynomial.X 2)
    let l3 : L := IsLocalization.Away.invSelf (S := L) mono
    have hl_prod : l0 * l1 * l2 * l3 = 1 := by
      have : l0 * l1 * l2 = algebraMap P3 L mono := by simp [l0, l1, l2, mono]
      rw [this]; exact IsLocalization.Away.mul_invSelf (S := L) mono
    let c := biquadFromEig l0 l1 l2 l3
    let M_L : Matrix (Fin 4) (Fin 4) L := biquadMat (c 0) (c 1) (c 2) (c 3)
    have hnorm_ML : biquadNorm (c 0) (c 1) (c 2) (c 3) = 1 := by
      have hfac := biquadNorm_factor (c 0) (c 1) (c 2) (c 3)
        (algebraMap QBar L s1) (algebraMap QBar L s2)
        (by rw [← map_pow, hs1, map_ofNat]) (by rw [← map_pow, hs2, map_ofNat])
      have he0 : c 0 + c 1 * algebraMap QBar L s1 + c 2 * algebraMap QBar L s2 +
          c 3 * algebraMap QBar L s1 * algebraMap QBar L s2 = l0 := by
        simp only [c, biquadFromEig, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        have h1 : algebraMap QBar L (4 * s1)⁻¹ * algebraMap QBar L s1 =
            algebraMap QBar L (1 / 4) := by
          rw [← map_mul]; congr 1; field_simp [hs10]
        have h2 : algebraMap QBar L (4 * s2)⁻¹ * algebraMap QBar L s2 =
            algebraMap QBar L (1 / 4) := by
          rw [← map_mul]; congr 1; field_simp [hs20]
        have h3 : algebraMap QBar L (4 * s1 * s2)⁻¹ * algebraMap QBar L s1 *
            algebraMap QBar L s2 = algebraMap QBar L (1 / 4) := by
          rw [← map_mul, ← map_mul]; congr 1; field_simp [hs10, hs20]
        have h4 : (4 : L) * algebraMap QBar L (1 / 4) = 1 := by
          rw [show (4 : L) = algebraMap QBar L 4 from (map_ofNat _ 4).symm, ← map_mul]; norm_num
        linear_combination
          (l0 - l1 + l2 - l3) * h1 + (l0 + l1 - l2 - l3) * h2 +
          (l0 - l1 - l2 + l3) * h3 + l0 * h4
      have he1 : c 0 - c 1 * algebraMap QBar L s1 + c 2 * algebraMap QBar L s2 -
          c 3 * algebraMap QBar L s1 * algebraMap QBar L s2 = l1 := by
        simp only [c, biquadFromEig, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have h1 : algebraMap QBar L (4 * s1)⁻¹ * algebraMap QBar L s1 =
            algebraMap QBar L (1 / 4) := by rw [← map_mul]; congr 1; field_simp [hs10]
        have h2 : algebraMap QBar L (4 * s2)⁻¹ * algebraMap QBar L s2 =
            algebraMap QBar L (1 / 4) := by rw [← map_mul]; congr 1; field_simp [hs20]
        have h3 : algebraMap QBar L (4 * s1 * s2)⁻¹ * algebraMap QBar L s1 *
            algebraMap QBar L s2 = algebraMap QBar L (1 / 4) := by
          rw [← map_mul, ← map_mul]; congr 1; field_simp [hs10, hs20]
        have h4 : (4 : L) * algebraMap QBar L (1 / 4) = 1 := by
          rw [show (4 : L) = algebraMap QBar L 4 from (map_ofNat _ 4).symm, ← map_mul]; norm_num
        linear_combination
          -(l0 - l1 + l2 - l3) * h1 + (l0 + l1 - l2 - l3) * h2 -
          (l0 - l1 - l2 + l3) * h3 + l1 * h4
      have he2 : c 0 + c 1 * algebraMap QBar L s1 - c 2 * algebraMap QBar L s2 -
          c 3 * algebraMap QBar L s1 * algebraMap QBar L s2 = l2 := by
        simp only [c, biquadFromEig, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have h1 : algebraMap QBar L (4 * s1)⁻¹ * algebraMap QBar L s1 =
            algebraMap QBar L (1 / 4) := by rw [← map_mul]; congr 1; field_simp [hs10]
        have h2 : algebraMap QBar L (4 * s2)⁻¹ * algebraMap QBar L s2 =
            algebraMap QBar L (1 / 4) := by rw [← map_mul]; congr 1; field_simp [hs20]
        have h3 : algebraMap QBar L (4 * s1 * s2)⁻¹ * algebraMap QBar L s1 *
            algebraMap QBar L s2 = algebraMap QBar L (1 / 4) := by
          rw [← map_mul, ← map_mul]; congr 1; field_simp [hs10, hs20]
        have h4 : (4 : L) * algebraMap QBar L (1 / 4) = 1 := by
          rw [show (4 : L) = algebraMap QBar L 4 from (map_ofNat _ 4).symm, ← map_mul]; norm_num
        linear_combination
          (l0 - l1 + l2 - l3) * h1 - (l0 + l1 - l2 - l3) * h2 -
          (l0 - l1 - l2 + l3) * h3 + l2 * h4
      have he3 : c 0 - c 1 * algebraMap QBar L s1 - c 2 * algebraMap QBar L s2 +
          c 3 * algebraMap QBar L s1 * algebraMap QBar L s2 = l3 := by
        simp only [c, biquadFromEig, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have h1 : algebraMap QBar L (4 * s1)⁻¹ * algebraMap QBar L s1 =
            algebraMap QBar L (1 / 4) := by rw [← map_mul]; congr 1; field_simp [hs10]
        have h2 : algebraMap QBar L (4 * s2)⁻¹ * algebraMap QBar L s2 =
            algebraMap QBar L (1 / 4) := by rw [← map_mul]; congr 1; field_simp [hs20]
        have h3 : algebraMap QBar L (4 * s1 * s2)⁻¹ * algebraMap QBar L s1 *
            algebraMap QBar L s2 = algebraMap QBar L (1 / 4) := by
          rw [← map_mul, ← map_mul]; congr 1; field_simp [hs10, hs20]
        have h4 : (4 : L) * algebraMap QBar L (1 / 4) = 1 := by
          rw [show (4 : L) = algebraMap QBar L 4 from (map_ofNat _ 4).symm, ← map_mul]; norm_num
        linear_combination
          -(l0 - l1 + l2 - l3) * h1 - (l0 + l1 - l2 - l3) * h2 +
          (l0 - l1 - l2 + l3) * h3 + l3 * h4
      rw [hfac, he0, he1, he2, he3, hl_prod]
    let toL_raw : MvPolynomial ((Fin 4 × Fin 4) ⊕ Unit) QBar →ₐ[QBar] L :=
      MvPolynomial.aeval (Sum.elim (fun ij : Fin 4 × Fin 4 => M_L ij.1 ij.2) (fun _ => 1))
    have hker : definingIdealQBar normOneTorus ≤ RingHom.ker toL_raw.toRingHom := by
      rw [definingIdealQBar, Ideal.span_le]
      rintro g (⟨f, hf, rfl⟩ | rfl)
      · change toL_raw (MvPolynomial.rename Sum.inl (MvPolynomial.map (algebraMap ℚ QBar) f)) = 0
        have heq : toL_raw (MvPolynomial.rename Sum.inl
            (MvPolynomial.map (algebraMap ℚ QBar) f)) = evalMat f M_L := by
          simp only [toL_raw, MvPolynomial.aeval_rename, MvPolynomial.aeval_map_algebraMap,
            evalMat]; rfl
        rw [heq]
        exact ((torusEqs_iff M_L).mpr ⟨rfl, hnorm_ML⟩) f hf
      · change toL_raw _ = 0
        let ψ := toL_raw.toRingHom
        change ψ ((Matrix.of fun i j : Fin 4 => MvPolynomial.X (Sum.inl (i, j))).det *
          MvPolynomial.X (Sum.inr ()) - 1) = 0
        rw [map_sub, map_one, map_mul, RingHom.map_det]
        have h1 : ψ (MvPolynomial.X (Sum.inr ())) = 1 := MvPolynomial.aeval_X _ _
        have h2 : ψ.mapMatrix (Matrix.of fun i j : Fin 4 =>
          MvPolynomial.X (Sum.inl (i, j))) = M_L := by
          ext i j; exact MvPolynomial.aeval_X _ (Sum.inl (i, j))
        rw [h1, h2, mul_one]
        rw [det_biquadMat, hnorm_ML, sub_self]
    let toL : CoordRingQBar normOneTorus →+* L :=
      Ideal.Quotient.lift (definingIdealQBar normOneTorus) toL_raw.toRingHom hker
    -- Construct left-inverse `fromL : L →+* CoordRingQBar normOneTorus`
    let Q := CoordRingQBar normOneTorus
    let mkQ : MvPolynomial ((Fin 4 × Fin 4) ⊕ Unit) QBar →+* Q :=
      Ideal.Quotient.mk (definingIdealQBar normOneTorus)
    let xQ : Fin 4 → Fin 4 → Q := fun i j => mkQ (MvPolynomial.X (Sum.inl (i, j)))
    have hQ_eqs : ∀ f ∈ torusEqs, evalMat f xQ = 0 := by
      intro f hf
      have hmem : MvPolynomial.rename Sum.inl (MvPolynomial.map (algebraMap ℚ QBar) f) ∈
          definingIdealQBar normOneTorus :=
        Ideal.subset_span (Or.inl ⟨f, hf, rfl⟩)
      have h0 : mkQ (MvPolynomial.rename Sum.inl (MvPolynomial.map (algebraMap ℚ QBar) f)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      rw [← h0]; unfold evalMat
      have hhom : (MvPolynomial.aeval (fun ij : Fin 4 × Fin 4 => xQ ij.1 ij.2)).toRingHom =
          (mkQ.comp (MvPolynomial.rename (R := QBar) Sum.inl).toRingHom).comp
            (MvPolynomial.map (algebraMap ℚ QBar)) := by
        apply MvPolynomial.ringHom_ext
        · intro r
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.coe_comp,
            Function.comp_apply, MvPolynomial.aeval_C, MvPolynomial.map_C,
            MvPolynomial.rename_C]
          exact rat_ringHom_apply_eq (algebraMap ℚ Q)
            ((mkQ.comp MvPolynomial.C).comp (algebraMap ℚ QBar)) r
        · intro ij; simp [xQ]
      exact RingHom.congr_fun hhom f
    obtain ⟨hxQ_mat, hxQ_norm⟩ := (torusEqs_iff xQ).mp hQ_eqs
    have htQ : mkQ (MvPolynomial.X (Sum.inr ())) = 1 := by
      have hmem : Matrix.det (fun i j : Fin 4 =>
          MvPolynomial.X (R := QBar) (Sum.inl (i, j))) * MvPolynomial.X (Sum.inr ()) - 1 ∈
          definingIdealQBar normOneTorus :=
        Ideal.subset_span (Or.inr rfl)
      have h0 : mkQ ((Matrix.of fun i j : Fin 4 =>
          MvPolynomial.X (R :=
            QBar) (Sum.inl (i, j))).det * MvPolynomial.X (Sum.inr ()) - 1) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      rw [map_sub, map_one, map_mul, RingHom.map_det] at h0
      have hmx : mkQ.mapMatrix (Matrix.of fun i j : Fin 4 =>
          MvPolynomial.X (R := QBar) (Sum.inl (i, j))) = Matrix.of xQ := by ext i j; rfl
      have hdet1 : (Matrix.of xQ).det = 1 := by
        have : Matrix.of xQ = biquadMat (xQ 0 0) (xQ 1 0) (xQ 2 0) (xQ 3 0) := hxQ_mat
        rw [this, det_biquadMat, hxQ_norm]
      rw [hmx] at h0
      rw [hdet1, one_mul] at h0
      exact sub_eq_zero.mp h0
    let a0 := xQ 0 0; let a1 := xQ 1 0; let a2 := xQ 2 0; let a3 := xQ 3 0
    let cs1 : Q := algebraMap QBar Q s1
    let cs2 : Q := algebraMap QBar Q s2
    let e0 : Q := a0 + a1 * cs1 + a2 * cs2 + a3 * cs1 * cs2
    let e1 : Q := a0 - a1 * cs1 + a2 * cs2 - a3 * cs1 * cs2
    let e2 : Q := a0 + a1 * cs1 - a2 * cs2 - a3 * cs1 * cs2
    let e3 : Q := a0 - a1 * cs1 - a2 * cs2 + a3 * cs1 * cs2
    have he_prod : (e0 * e1 * e2) * e3 = 1 := by
      rw [← biquadNorm_factor a0 a1 a2 a3 cs1 cs2
        (by rw [← map_pow, hs1, map_ofNat]) (by rw [← map_pow, hs2, map_ofNat]), hxQ_norm]
    let fromP3 : P3 →+* Q := (MvPolynomial.aeval ![e0, e1, e2]).toRingHom
    have hunit_mono : IsUnit (fromP3 mono) := by
      have : fromP3 mono = e0 * e1 * e2 := by
        change MvPolynomial.aeval ![e0, e1, e2] mono = e0 * e1 * e2; simp [mono]
      rw [this]; exact isUnit_iff_exists_inv.mpr ⟨e3, he_prod⟩
    let fromL : L →+* Q := IsLocalization.Away.lift mono hunit_mono
    have hfrom_to_id : fromL.comp toL = RingHom.id Q := by
      have hl0 : fromL l0 = e0 := by
        dsimp [fromL, l0]; rw [IsLocalization.Away.lift_eq]; exact MvPolynomial.aeval_X _ 0
      have hl1 : fromL l1 = e1 := by
        dsimp [fromL, l1]; rw [IsLocalization.Away.lift_eq]; exact MvPolynomial.aeval_X _ 1
      have hl2 : fromL l2 = e2 := by
        dsimp [fromL, l2]; rw [IsLocalization.Away.lift_eq]; exact MvPolynomial.aeval_X _ 2
      have hl3 : fromL l3 = e3 := by
        have := congrArg fromL hl_prod
        rw [map_mul, map_mul, map_mul, map_one, hl0, hl1, hl2] at this
        calc fromL l3 = 1 * fromL l3 := (one_mul _).symm
          _ = e3 * (e0 * e1 * e2) * fromL l3 := by rw [mul_comm e3, he_prod]
          _ = e3 * (e0 * e1 * e2 * fromL l3) := by ring
          _ = e3 := by rw [this, mul_one]
      have hfrom_alg : ∀ r : QBar, fromL (algebraMap QBar L r) = algebraMap QBar Q r := by
        intro r
        have : algebraMap QBar L r = algebraMap P3 L (MvPolynomial.C r) := rfl
        rw [this]; dsimp [fromL]; rw [IsLocalization.Away.lift_eq]; exact MvPolynomial.aeval_C _ r
      have hc0 : fromL (c 0) = a0 := by
        simp only [c, biquadFromEig, Matrix.cons_val_zero, map_mul, map_add,
          hl0, hl1, hl2, hl3, hfrom_alg]
        have : algebraMap QBar Q (1 / 4) * 4 = 1 := by
          rw [show (4 : Q) = algebraMap QBar Q 4 from (map_ofNat _ 4).symm, ← map_mul]; norm_num
        dsimp only [e0, e1, e2, e3]; linear_combination a0 * this
      have hc1 : fromL (c 1) = a1 := by
        simp only [c, biquadFromEig, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, map_add,
          map_sub, hl0, hl1, hl2, hl3, hfrom_alg]
        have : algebraMap QBar Q (4 * s1)⁻¹ * (4 * cs1) = 1 := by
          dsimp [cs1]
          rw [show (4 : Q) =
              algebraMap QBar Q 4 from (map_ofNat _ 4).symm, ← map_mul, ← map_mul]
          rw [show (1 : Q) = algebraMap QBar Q 1 from (map_one _).symm]
          congr 1; field_simp [hs10]
        dsimp only [e0, e1, e2, e3]; linear_combination a1 * this
      have hc2 : fromL (c 2) = a2 := by
        simp only [c, biquadFromEig, Matrix.cons_val, map_mul, map_add, map_sub,
          hl0, hl1, hl2, hl3, hfrom_alg]
        have : algebraMap QBar Q (4 * s2)⁻¹ * (4 * cs2) = 1 := by
          dsimp [cs2]
          rw [show (4 : Q) =
              algebraMap QBar Q 4 from (map_ofNat _ 4).symm, ← map_mul, ← map_mul]
          rw [show (1 : Q) = algebraMap QBar Q 1 from (map_one _).symm]
          congr 1; field_simp [hs20]
        dsimp only [e0, e1, e2, e3]; linear_combination a2 * this
      have hc3 : fromL (c 3) = a3 := by
        simp only [c, biquadFromEig, Matrix.cons_val, map_mul, map_add, map_sub,
          hl0, hl1, hl2, hl3, hfrom_alg]
        have : algebraMap QBar Q (4 * s1 * s2)⁻¹ * (4 * cs1 * cs2) = 1 := by
          dsimp [cs1, cs2]
          rw [show (4 : Q) =
            algebraMap QBar Q 4 from (map_ofNat _ 4).symm, ← map_mul, ← map_mul, ← map_mul]
          rw [show (1 : Q) = algebraMap QBar Q 1 from (map_one _).symm]
          congr 1; field_simp [hs10, hs20]
        dsimp only [e0, e1, e2, e3]; linear_combination a3 * this
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext
      · intro r
        change fromL (toL_raw (MvPolynomial.C r)) = mkQ (MvPolynomial.C r)
        simp only [toL_raw, MvPolynomial.aeval_C, hfrom_alg]
        rfl
      · rintro (⟨i, j⟩ | ⟨⟩)
        · show fromL (toL_raw (MvPolynomial.X (Sum.inl (i, j)))) = xQ i j
          rw [show toL_raw (MvPolynomial.X (Sum.inl (i, j))) =
            M_L i j from MvPolynomial.aeval_X _ _]
          have hMij : fromL (M_L i j) = (biquadMat a0 a1 a2 a3) i j := by
            rw [← hc0, ← hc1, ← hc2, ← hc3, ← biquadMat_map]; rfl
          rw [hMij]
          exact (congrFun (congrFun hxQ_mat i) j).symm
        · show fromL (toL_raw (MvPolynomial.X (Sum.inr ()))) = mkQ (MvPolynomial.X (Sum.inr (())))
          rw [show toL_raw (MvPolynomial.X (Sum.inr ())) = 1 from MvPolynomial.aeval_X _ _]
          rw [map_one, htQ]
    have hinj : Function.Injective toL :=
      Function.LeftInverse.injective (g := fromL) (fun x => RingHom.congr_fun hfrom_to_id x)
    have : IsDomain L := IsLocalization.isDomain_localization
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hmono_ne))
    exact Function.Injective.isDomain toL hinj
  · -- Unipotent radical is trivial: every unipotent element of `T(QBar)` is `1`
    intro U _ _ _ huni
    rw [Subgroup.eq_bot_iff_forall]
    intro u hu
    have hnil : (u.1.1 - 1) ^ 4 = 0 := huni u hu
    obtain ⟨huM, _⟩ := (torusEqs_iff u.1.1).mp u.2
    set a := u.1.1 0 0; set b := u.1.1 1 0; set c := u.1.1 2 0; set d := u.1.1 3 0
    have heig : ∀ (ε₁ ε₂ : QBar), ε₁ ^ 2 = 1 → ε₂ ^ 2 = 1 →
        a + b * (ε₁ * s1) + c * (ε₂ * s2) + d * (ε₁ * s1) * (ε₂ * s2) = 1 := by
      intro ε₁ ε₂ hε1 hε2
      set v : Fin 4 → QBar := ![ε₁ * s1 * (ε₂ * s2), ε₂ * s2, ε₁ * s1, 1]
      set μ : QBar := a + b * (ε₁ * s1) + c * (ε₂ * s2) + d * (ε₁ * s1) * (ε₂ * s2)
      have hmv : (u.1.1 - 1).mulVec v = (μ - 1) • v := by
        rw [huM]
        have h1s : (ε₁ * s1) ^ 2 = 17 := by rw [mul_pow, hε1, hs1, one_mul]
        have h2s : (ε₂ * s2) ^ 2 = 257 := by rw [mul_pow, hε2, hs2, one_mul]
        have h12 : (ε₁ * s1) ^ 2 * (ε₂ * s2) ^ 2 = 4369 := by rw [h1s, h2s]; norm_num
        have hmv0 : (biquadMat a b c d - 1).mulVec v 0 =
            (a - 1) * (ε₁ * s1 * (ε₂ * s2)) + 17 * b * (ε₂ * s2) +
              257 * c * (ε₁ * s1) + 4369 * d := by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, biquadMat, v]
        have hmv1 : (biquadMat a b c d - 1).mulVec v 1 =
            b * (ε₁ * s1 * (ε₂ * s2)) + (a - 1) * (ε₂ * s2) +
              257 * d * (ε₁ * s1) + 257 * c := by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, biquadMat, v]
        have hmv2 : (biquadMat a b c d - 1).mulVec v 2 =
            c * (ε₁ * s1 * (ε₂ * s2)) + 17 * d * (ε₂ * s2) +
              (a - 1) * (ε₁ * s1) + 17 * b := by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, biquadMat, v]
        have hmv3 : (biquadMat a b c d - 1).mulVec v 3 =
            d * (ε₁ * s1 * (ε₂ * s2)) + c * (ε₂ * s2) + b * (ε₁ * s1) + (a - 1) * 1 := by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, biquadMat, v]
        ext i; fin_cases i
        · change (biquadMat a b c d - 1).mulVec v 0 = (μ - 1) * (ε₁ * s1 * (ε₂ * s2))
          rw [hmv0]; dsimp only [μ]
          linear_combination -b * (ε₂ * s2) * h1s - c * (ε₁ * s1) * h2s - d * h12
        · change (biquadMat a b c d - 1).mulVec v 1 = (μ - 1) * (ε₂ * s2)
          rw [hmv1]; dsimp only [μ]; linear_combination -(c + d * (ε₁ * s1)) * h2s
        · change (biquadMat a b c d - 1).mulVec v 2 = (μ - 1) * (ε₁ * s1)
          rw [hmv2]; dsimp only [μ]; linear_combination -(b + d * (ε₂ * s2)) * h1s
        · change (biquadMat a b c d - 1).mulVec v 3 = (μ - 1) * 1
          rw [hmv3]; dsimp only [μ]; ring
      have hpow : ∀ k : ℕ, ((u.1.1 - 1) ^ k).mulVec v = (μ - 1) ^ k • v := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
            rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hmv, smul_smul,
              ← pow_succ]
      have h4 := hpow 4
      rw [hnil, Matrix.zero_mulVec] at h4
      have h4_3 : (μ - 1) ^ 4 = 0 := by simpa [v] using (congrFun h4 3).symm
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h4_3)
    have hpp := heig 1 1 (by norm_num) (by norm_num)
    have hmp := heig (-1) 1 (by norm_num) (by norm_num)
    have hpm := heig 1 (-1) (by norm_num) (by norm_num)
    have hmm := heig (-1) (-1) (by norm_num) (by norm_num)
    have ha1 : a = 1 := by
      linear_combination (1 / 4 : QBar) * (hpp + hmp + hpm + hmm)
    have hb0 : b = 0 := mul_right_cancel₀ hs10 (by
      rw [zero_mul]; linear_combination (1 / 4 : QBar) * (hpp - hmp + hpm - hmm))
    have hc0 : c = 0 := mul_right_cancel₀ hs20 (by
      rw [zero_mul]; linear_combination (1 / 4 : QBar) * (hpp + hmp - hpm - hmm))
    have hd0 : d = 0 := mul_right_cancel₀ (mul_ne_zero hs10 hs20) (by
      rw [zero_mul]; linear_combination (1 / 4 : QBar) * (hpp - hmp - hpm + hmm))
    ext i j
    change u.1.1 i j = (1 : Matrix (Fin 4) (Fin 4) QBar) i j
    rw [huM, ha1, hb0, hc0, hd0, biquadMat_one]

/-! ### Section 5. Explicit Galois 1-cocycle for `9`, local triviality, and disproof -/

private lemma exists_compatibleLift {K L : Type} [Field K] [Field L] (f : K →+* L) :
    ∃ (ι : AlgebraicClosure K →+* AlgebraicClosure L) (ρ : GalGroup L → GalGroup K),
      CompatibleLift f ι ρ ∧
      @Continuous (GalGroup L) (GalGroup K)
        (krullTopology L (AlgebraicClosure L)) (krullTopology K (AlgebraicClosure K)) ρ := by
  let algKLbar : Algebra K (AlgebraicClosure L) :=
    RingHom.toAlgebra ((algebraMap L (AlgebraicClosure L)).comp f)
  let ιA : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let ι : AlgebraicClosure K →+* AlgebraicClosure L := ιA.toRingHom
  have hcomp : ∀ a : K, ι (algebraMap K (AlgebraicClosure K) a) =
      algebraMap L (AlgebraicClosure L) (f a) := ιA.commutes
  have hrange : ∀ (τ : GalGroup L) (z : AlgebraicClosure K), τ (ι z) ∈ Set.range ι := by
    intro τ z
    set P : Polynomial K := minpoly K z
    have hPne : P ≠ 0 := minpoly.ne_zero (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
    have hsplits : (P.map (algebraMap K (AlgebraicClosure K))).Splits :=
      IsAlgClosed.splits _
    have hroot : Polynomial.eval (τ (ι z))
        ((P.map (algebraMap K (AlgebraicClosure K))).map ι) = 0 := by
      have hmap : (P.map (algebraMap K (AlgebraicClosure K))).map ι =
          P.map ((algebraMap L (AlgebraicClosure L)).comp f) := by
        rw [Polynomial.map_map]; congr 1; ext a; exact hcomp a
      rw [hmap]
      have hz0 : Polynomial.eval (ι z) (P.map ((algebraMap L (AlgebraicClosure L)).comp f)) = 0 :=
        by
        have h1 : Polynomial.eval₂ (algebraMap K (AlgebraicClosure K)) z P = 0 :=
          minpoly.aeval K z
        have h2 := congrArg ι h1
        rw [map_zero, Polynomial.hom_eval₂] at h2
        have hcomp_eq : ι.comp (algebraMap K (AlgebraicClosure K)) =
            (algebraMap L (AlgebraicClosure L)).comp f := by ext a; exact hcomp a
        rw [Polynomial.eval_map, ← hcomp_eq]; exact h2
      have hτ_fix : (P.map ((algebraMap L (AlgebraicClosure L)).comp f)).map τ.toRingHom =
          P.map ((algebraMap L (AlgebraicClosure L)).comp f) := by
        rw [Polynomial.map_map]; congr 1; ext a; exact τ.commutes (f a)
      have h3 := congrArg τ.toRingHom hz0
      rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂] at h3
      have hτc : τ.toRingHom.comp ((algebraMap L (AlgebraicClosure L)).comp f) =
          (algebraMap L (AlgebraicClosure L)).comp f := by ext a; exact τ.commutes (f a)
      rw [Polynomial.eval_map, ← hτc]; exact h3
    rw [hsplits.eq_prod_roots, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod] at hroot
    rcases mul_eq_zero.mp hroot with hlc | hprod
    · exfalso
      have : (P.map (algebraMap K (AlgebraicClosure K))).leadingCoeff ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.map_ne_zero hPne)
      exact this ((map_eq_zero ι).mp hlc)
    · rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod
      obtain ⟨g, hg, hq0⟩ := hprod
      rw [Multiset.mem_map] at hg
      obtain ⟨q, hq, rfl⟩ := hg
      rw [Multiset.mem_map] at hq
      obtain ⟨r, _, rfl⟩ := hq
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hq0
      exact ⟨r, (sub_eq_zero.mp hq0).symm⟩
  classical
  have hinj : Function.Injective ι := ι.injective
  let ρFun : GalGroup L → AlgebraicClosure K → AlgebraicClosure K :=
    fun τ z => Classical.choose (hrange τ z)
  have hρ_spec : ∀ τ z, ι (ρFun τ z) = τ (ι z) :=
    fun τ z => Classical.choose_spec (hrange τ z)
  let ρ : GalGroup L → GalGroup K := fun τ =>
    { toFun := ρFun τ
      invFun := ρFun τ.symm
      left_inv := fun z => hinj (by rw [hρ_spec, hρ_spec, AlgEquiv.symm_apply_apply])
      right_inv := fun z => hinj (by rw [hρ_spec, hρ_spec, AlgEquiv.apply_symm_apply])
      map_mul' := fun x y => hinj (by simp [hρ_spec])
      map_add' := fun x y => hinj (by simp [hρ_spec])
      commutes' := fun a => hinj (by rw [hρ_spec, hcomp, τ.commutes]) }
  have hρ_hom : ∀ τ₁ τ₂, ρ (τ₁ * τ₂) = ρ τ₁ * ρ τ₂ := by
    intro τ₁ τ₂; ext z; apply hinj
    change ι (ρFun (τ₁ * τ₂) z) = ι (ρFun τ₁ (ρFun τ₂ z))
    rw [hρ_spec, hρ_spec, hρ_spec]; rfl
  have hcont : @Continuous (GalGroup L) (GalGroup K)
      (krullTopology L (AlgebraicClosure L)) (krullTopology K (AlgebraicClosure K)) ρ := by
    let : TopologicalSpace (GalGroup L) := krullTopology L (AlgebraicClosure L)
    let : TopologicalSpace (GalGroup K) := krullTopology K (AlgebraicClosure K)
    let ρM : GalGroup L →* GalGroup K :=
      { toFun := ρ
        map_one' := by ext z; apply hinj; change ι (ρFun 1 z) = ι z; rw [hρ_spec]; rfl
        map_mul' := hρ_hom }
    refine continuous_of_continuousAt_one ρM ?_
    rw [ContinuousAt, map_one,
      ((galGroupBasis K (AlgebraicClosure K)).nhds_one_hasBasis).tendsto_right_iff]
    rintro U ⟨H, ⟨E, hEfin, rfl⟩, rfl⟩
    have : FiniteDimensional K E := hEfin
    let B := Module.finBasis K E
    let S : Set (AlgebraicClosure L) := Set.range (fun i => ι (B i : AlgebraicClosure K))
    let EL : IntermediateField L (AlgebraicClosure L) := IntermediateField.adjoin L S
    have hEL_fin : FiniteDimensional L EL := by
      refine IntermediateField.finiteDimensional_adjoin (fun y hy => ?_)
      obtain ⟨i, rfl⟩ := hy
      set z : AlgebraicClosure K := (B i : AlgebraicClosure K)
      set P := minpoly K z
      refine IsAlgebraic.isIntegral ⟨P.map f,
        Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsAlgebraic.isAlgebraic z).isIntegral),
          ?_⟩
      change Polynomial.eval₂ (algebraMap L (AlgebraicClosure L)) (ι z) (P.map f) = 0
      rw [Polynomial.eval₂_map]
      have : (algebraMap L (AlgebraicClosure L)).comp f =
          ι.comp (algebraMap K (AlgebraicClosure K)) := by ext a; exact (hcomp a).symm
      rw [this, ← Polynomial.hom_eval₂,
        show Polynomial.eval₂ (algebraMap K (AlgebraicClosure K)) z P =
          Polynomial.aeval z P from rfl, minpoly.aeval, map_zero]
    have hopen : IsOpen (EL.fixingSubgroup : Set (GalGroup L)) :=
      EL.fixingSubgroup_isOpen
    refine Filter.mem_of_superset (hopen.mem_nhds EL.fixingSubgroup.one_mem) ?_
    intro τ hτ x
    have hfixB : ∀ i, ρ τ (B i : AlgebraicClosure K) = (B i : AlgebraicClosure K) := by
      intro i; apply hinj
      change ι (ρFun τ (B i)) = ι (B i)
      rw [hρ_spec]
      exact hτ ⟨ι (B i), IntermediateField.subset_adjoin L S ⟨i, rfl⟩⟩
    have hx_eq := (B.sum_repr x).symm
    have hval : (x : AlgebraicClosure K) =
        ∑ i, algebraMap K (AlgebraicClosure K) (B.repr x i) * (B i : AlgebraicClosure K) := by
      conv_lhs => rw [hx_eq]
      simp [Algebra.smul_def]
    change ρ τ (x : AlgebraicClosure K) = (x : AlgebraicClosure K)
    rw [hval, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_mul, AlgEquiv.commutes, hfixB]
  exact ⟨ι, ρ, ⟨hcomp, fun τ z => (hρ_spec τ z).symm⟩, hcont⟩

private lemma trivCocycle (K : Type) [Field K] [Algebra ℚ K] :
    IsContinuousCocycle normOneTorus K (fun _ => 1) :=
  ⟨@continuous_const _ _ (krullTopology K (AlgebraicClosure K)) ⊥ 1,
    fun _ _ => by simp⟩

private noncomputable def trivClass (K : Type) [Field K] [Algebra ℚ K] : H1 normOneTorus K :=
  Quot.mk _ ⟨fun _ => 1, trivCocycle K⟩

private lemma trivClass_isTrivial (K : Type) [Field K] [Algebra ℚ K] :
    IsTrivialH1 normOneTorus K (trivClass K) :=
  ⟨⟨fun _ => 1, trivCocycle K⟩, 1, rfl, fun _ => by simp⟩

private lemma trivClass_isRestriction {K L : Type} [Field K] [Algebra ℚ K]
    [Field L] [Algebra ℚ L] (f : K →+* L) :
    IsRestrictionH1 normOneTorus f (trivClass K) (trivClass L) := by
  obtain ⟨ι, ρ, hcomp, _⟩ := exists_compatibleLift f
  exact ⟨ι, ρ, ⟨fun _ => 1, trivCocycle K⟩, ⟨fun _ => 1, trivCocycle L⟩,
    hcomp, rfl, rfl, fun _ => by simp⟩

private lemma trivClass_mem_Ker1 : trivClass ℚ ∈ Ker1 normOneTorus ℚ :=
  ⟨fun _ => ⟨trivClass _, trivClass_isRestriction _, trivClass_isTrivial _⟩,
   fun _ => ⟨trivClass _, trivClass_isRestriction _, trivClass_isTrivial _⟩⟩

private lemma cohomologous_equiv (K : Type) [Field K] [Algebra ℚ K] :
    Equivalence (Cohomologous normOneTorus K) where
  refl c := ⟨1, fun σ => by simp⟩
  symm := by
    rintro c₁ c₂ ⟨g, hg⟩
    refine ⟨g⁻¹, fun σ => ?_⟩
    change (c₁.1 σ).1 =
      g.1 * (c₂.1 σ).1 * (Matrix.GeneralLinearGroup.map σ.toRingEquiv.toRingHom g.1)⁻¹
    rw [hg σ]; group
  trans := by
    rintro c₁ c₂ c₃ ⟨g₁, h1⟩ ⟨g₂, h2⟩
    refine ⟨g₁ * g₂, fun σ => ?_⟩
    have hm : Matrix.GeneralLinearGroup.map σ.toRingEquiv.toRingHom (g₁.1 * g₂.1) =
        Matrix.GeneralLinearGroup.map σ.toRingEquiv.toRingHom g₁.1 *
        Matrix.GeneralLinearGroup.map σ.toRingEquiv.toRingHom g₂.1 := map_mul _ _ _
    change (c₃.1 σ).1 = (g₁.1 * g₂.1)⁻¹ * (c₁.1 σ).1 *
      Matrix.GeneralLinearGroup.map σ.toRingEquiv.toRingHom (g₁.1 * g₂.1)
    rw [h2 σ, h1 σ, hm]; group

private noncomputable def u9Coeff : Fin 4 → QBar :=
  ![3, 2 * sqrt17QBar⁻¹, 2 * sqrt257QBar⁻¹, 2 * (sqrt17QBar * sqrt257QBar)⁻¹]

private lemma u9_norm : biquadNorm (u9Coeff 0) (u9Coeff 1) (u9Coeff 2) (u9Coeff 3) = 9 := by
  rw [biquadNorm_factor _ _ _ _ sqrt17QBar sqrt257QBar sqrt17QBar_sq sqrt257QBar_sq]
  simp only [u9Coeff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [sqrt17QBar_ne, sqrt257QBar_ne]
  norm_num

private noncomputable def u9GL : Matrix.GeneralLinearGroup (Fin 4) QBar :=
  biquadGL (u9Coeff 0) (u9Coeff 1) (u9Coeff 2) (u9Coeff 3) (by rw [u9_norm]; norm_num)

private lemma u9GL_inv_eq :
    ∃ a b c d : QBar, u9GL⁻¹.1 = biquadMat a b c d ∧ biquadNorm a b c d = 9⁻¹ := by
  obtain ⟨a', b', c', d', hadj⟩ :=
    biquadMat_adj (u9Coeff 0) (u9Coeff 1) (u9Coeff 2) (u9Coeff 3)
  rw [u9_norm] at hadj
  refine ⟨9⁻¹ * a', 9⁻¹ * b', 9⁻¹ * c', 9⁻¹ * d', ?_, ?_⟩
  · have hmul : u9GL.1 * biquadMat (9⁻¹ * a') (9⁻¹ * b') (9⁻¹ * c') (9⁻¹ * d') = 1 := by
      have hsc : biquadMat (9⁻¹ * a') (9⁻¹ * b') (9⁻¹ * c') (9⁻¹ * d') =
          biquadMat a' b' c' d' * biquadMat (9⁻¹ : QBar) 0 0 0 := by
        rw [biquadMat_mul]; congr 1 <;> ring
      change biquadMat _ _ _ _ * _ = 1
      rw [hsc, ← Matrix.mul_assoc, hadj, biquadMat_mul]
      norm_num; exact biquadMat_one QBar
    calc u9GL⁻¹.1 = u9GL⁻¹.1 * (u9GL.1 * biquadMat (9⁻¹ * a') (9⁻¹ * b') (9⁻¹ * c') (9⁻¹ * d')) :=
          by rw [hmul, mul_one]
      _ = (u9GL⁻¹.1 * u9GL.1) * _ := by rw [Matrix.mul_assoc]
      _ = _ := by
          rw [show u9GL⁻¹.1 * u9GL.1 = 1 from congrArg Units.val (inv_mul_cancel u9GL), one_mul]
  · have := congrArg Matrix.det (show u9GL.1 * biquadMat (9⁻¹ * a') (9⁻¹ * b') (9⁻¹ * c')
    (9⁻¹ * d') = 1 by
      have hsc : biquadMat (9⁻¹ * a') (9⁻¹ * b') (9⁻¹ * c') (9⁻¹ * d') =
          biquadMat a' b' c' d' * biquadMat (9⁻¹ : QBar) 0 0 0 := by
        rw [biquadMat_mul]; congr 1 <;> ring
      change biquadMat _ _ _ _ * _ = 1
      rw [hsc, ← Matrix.mul_assoc, hadj, biquadMat_mul]
      norm_num; exact biquadMat_one QBar)
    rw [Matrix.det_mul, Matrix.det_one] at this
    have hd1 : u9GL.1.det = 9 := by
      change (biquadMat _ _ _ _).det = 9; rw [det_biquadMat, u9_norm]
    rw [hd1, det_biquadMat] at this
    exact mul_left_cancel₀ (by norm_num : (9 : QBar) ≠ 0) (by rw [this]; norm_num)

private lemma biquad_prod_mem_torus {R : Type} [Field R] [Algebra ℚ R]
    (g : Matrix.GeneralLinearGroup (Fin 4) R) {a b c d : R}
    (hg : g.1 = biquadMat a b c d) (hn : biquadNorm a b c d = 1) :
    g ∈ normOneTorus.points R := by
  change ∀ f ∈ torusEqs, evalMat f g.1 = 0
  rw [torusEqs_iff]
  have h0 : g.1 0 0 = a := by rw [hg]; rfl
  have h1 : g.1 1 0 = b := by rw [hg]; rfl
  have h2 : g.1 2 0 = c := by rw [hg]; rfl
  have h3 : g.1 3 0 = d := by rw [hg]; rfl
  rw [h0, h1, h2, h3]; exact ⟨hg, hn⟩

private lemma c9_mem (σ : GalGroup ℚ) :
    u9GL⁻¹ * Matrix.GeneralLinearGroup.map σ.toRingHom u9GL ∈ normOneTorus.points QBar := by
  obtain ⟨ai, bi, ci, di, hinv, hn_inv⟩ := u9GL_inv_eq
  have hmap : (Matrix.GeneralLinearGroup.map σ.toRingHom u9GL).1 =
      biquadMat (σ (u9Coeff 0)) (σ (u9Coeff 1)) (σ (u9Coeff 2)) (σ (u9Coeff 3)) := by
    change u9GL.1.map σ.toRingHom = _
    exact biquadMat_map σ.toRingHom _ _ _ _
  have hn_map : biquadNorm (σ (u9Coeff 0)) (σ (u9Coeff 1)) (σ (u9Coeff 2)) (σ (u9Coeff 3)) = 9 :=
    by
    have h := congrArg σ.toRingHom u9_norm
    unfold biquadNorm at h ⊢
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat] at h
    exact h
  have hprod := (by
    change u9GL⁻¹.1 * (Matrix.GeneralLinearGroup.map σ.toRingHom u9GL).1 = _
    rw [hinv, hmap, biquadMat_mul] :
    (u9GL⁻¹ * Matrix.GeneralLinearGroup.map σ.toRingHom u9GL).1 =
      biquadMat
        (ai * σ (u9Coeff 0) + 17 * bi * σ (u9Coeff 1) +
          257 * ci * σ (u9Coeff 2) + 4369 * di * σ (u9Coeff 3))
        (ai * σ (u9Coeff 1) + bi * σ (u9Coeff 0) +
          257 * ci * σ (u9Coeff 3) + 257 * di * σ (u9Coeff 2))
        (ai * σ (u9Coeff 2) + 17 * bi * σ (u9Coeff 3) +
          ci * σ (u9Coeff 0) + 17 * di * σ (u9Coeff 1))
        (ai * σ (u9Coeff 3) + bi * σ (u9Coeff 2) +
          ci * σ (u9Coeff 1) + di * σ (u9Coeff 0)))
  exact biquad_prod_mem_torus _ hprod (by rw [biquadNorm_mul, hn_inv, hn_map]; norm_num)

private lemma qbar_isAlgebraic : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := by
  let alg : Algebra ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instAlgebra ℚ
  have ht : @Module.IsTorsionFree ℚ (AlgebraicClosure ℚ) _ _ alg.toModule := by
    convert (inferInstance : Module.IsTorsionFree ℚ (AlgebraicClosure ℚ))
  have ha : @Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) _ _ alg :=
    @IsAlgClosure.isAlgebraic ℚ (AlgebraicClosure ℚ) _ _ alg ht
      (AlgebraicClosure.instIsAlgClosure ℚ)
  convert ha
  exact Subsingleton.elim _ _

private noncomputable def cocycle9 : Cocycle normOneTorus ℚ :=
  ⟨fun σ => ⟨u9GL⁻¹ * Matrix.GeneralLinearGroup.map σ.toRingHom u9GL, c9_mem σ⟩, by
    refine ⟨?_, ?_⟩
    · let : TopologicalSpace (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :=
        krullTopology ℚ (AlgebraicClosure ℚ)
      let : TopologicalSpace (normOneTorus.points (AlgebraicClosure ℚ)) := ⊥
      have : DiscreteTopology (normOneTorus.points (AlgebraicClosure ℚ)) := ⟨rfl⟩
      change Continuous (fun σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ =>
        (⟨u9GL⁻¹ * Matrix.GeneralLinearGroup.map σ.toRingHom u9GL, c9_mem σ⟩ :
          normOneTorus.points (AlgebraicClosure ℚ)))
      rw [continuous_discrete_rng]
      intro y
      rw [isOpen_iff_mem_nhds]
      intro σ hσ
      let S : Set (AlgebraicClosure ℚ) := {sqrt17QBar, sqrt257QBar}
      let E : IntermediateField ℚ (AlgebraicClosure ℚ) := IntermediateField.adjoin ℚ S
      have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := qbar_isAlgebraic
      have : FiniteDimensional ℚ E :=
        IntermediateField.finiteDimensional_adjoin (fun x _ =>
          (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
      have hopen : IsOpen (E.fixingSubgroup : Set
        (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) :=
        E.fixingSubgroup_isOpen
      have hcoset : (fun τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ => σ⁻¹ * τ) ⁻¹'
          (E.fixingSubgroup : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) ∈ nhds σ := by
        have hc : Continuous (fun τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ => σ⁻¹ * τ) :=
          continuous_const_mul σ⁻¹
        exact (hopen.preimage hc).mem_nhds (by simp [E.fixingSubgroup.one_mem])
      refine Filter.mem_of_superset hcoset (fun τ hτ => ?_)
      have hσ' : (⟨u9GL⁻¹ * Matrix.GeneralLinearGroup.map σ.toRingHom u9GL, c9_mem σ⟩ :
          normOneTorus.points (AlgebraicClosure ℚ)) = y := hσ
      show (⟨u9GL⁻¹ * Matrix.GeneralLinearGroup.map τ.toRingHom u9GL, c9_mem τ⟩ :
          normOneTorus.points (AlgebraicClosure ℚ)) = y
      rw [← hσ']
      apply Subtype.ext; apply Units.ext
      have hs1 : τ sqrt17QBar = σ sqrt17QBar := by
        have hfix : (σ⁻¹ * τ) sqrt17QBar = sqrt17QBar :=
          hτ ⟨sqrt17QBar, IntermediateField.subset_adjoin ℚ S (by simp [S])⟩
        simpa using congrArg σ hfix
      have hs2 : τ sqrt257QBar = σ sqrt257QBar := by
        have hfix : (σ⁻¹ * τ) sqrt257QBar = sqrt257QBar :=
          hτ ⟨sqrt257QBar, IntermediateField.subset_adjoin ℚ S (by simp [S])⟩
        simpa using congrArg σ hfix
      have hc0 : τ.toRingHom (u9Coeff 0) = σ.toRingHom (u9Coeff 0) := by
        change τ 3 = σ 3; rw [map_ofNat, map_ofNat]
      have hc1 : τ.toRingHom (u9Coeff 1) = σ.toRingHom (u9Coeff 1) := by
        change τ (2 * sqrt17QBar⁻¹) = σ (2 * sqrt17QBar⁻¹)
        rw [map_mul, map_mul, map_ofNat, map_ofNat, map_inv₀, map_inv₀, hs1]
      have hc2 : τ.toRingHom (u9Coeff 2) = σ.toRingHom (u9Coeff 2) := by
        change τ (2 * sqrt257QBar⁻¹) = σ (2 * sqrt257QBar⁻¹)
        rw [map_mul, map_mul, map_ofNat, map_ofNat, map_inv₀, map_inv₀, hs2]
      have hc3 : τ.toRingHom (u9Coeff 3) = σ.toRingHom (u9Coeff 3) := by
        change τ (2 * (sqrt17QBar * sqrt257QBar)⁻¹) = σ (2 * (sqrt17QBar * sqrt257QBar)⁻¹)
        rw [map_mul, map_mul, map_ofNat, map_ofNat, map_inv₀, map_inv₀, map_mul, map_mul, hs1,
          hs2]
      have hmat : u9GL.1.map τ.toRingHom = u9GL.1.map σ.toRingHom := by
        change (biquadMat _ _ _ _).map τ.toRingHom = (biquadMat _ _ _ _).map σ.toRingHom
        rw [biquadMat_map, biquadMat_map, hc0, hc1, hc2, hc3]
      change u9GL⁻¹.1 * u9GL.1.map τ.toRingHom = u9GL⁻¹.1 * u9GL.1.map σ.toRingHom
      rw [hmat]
    · intro σ τ
      dsimp only
      have hmap_inv : Matrix.GeneralLinearGroup.map σ.toRingHom u9GL⁻¹ =
          (Matrix.GeneralLinearGroup.map σ.toRingHom u9GL)⁻¹ := map_inv _ _
      have hmap_comp : Matrix.GeneralLinearGroup.map (σ * τ).toRingHom u9GL =
          Matrix.GeneralLinearGroup.map σ.toRingHom
            (Matrix.GeneralLinearGroup.map τ.toRingHom u9GL) := by
        ext i j; rfl
      rw [map_mul, hmap_inv, hmap_comp]; group⟩

private noncomputable def class9 : H1 normOneTorus ℚ :=
  Quot.mk _ cocycle9

private lemma charZero_of_algQ (K : Type) [Field K] [Algebra ℚ K] : CharZero K :=
  ⟨fun m n h => by
    have hq : (m : ℚ) = (n : ℚ) := (algebraMap ℚ K).injective (by simpa using h)
    exact Nat.cast_injective hq⟩

private lemma evalMat_comp_lift {R S : Type} [CommRing R] [CommRing S]
    [algR : Algebra ℚ R] [algS : Algebra ℚ S] (ι : R →+* S)
    (f : MvPolynomial (Fin 4 × Fin 4) ℚ) (M : Matrix (Fin 4) (Fin 4) R) :
    @evalMat 4 S _ algS f (M.map ι) = ι (@evalMat 4 R _ algR f M) := by
  have hhom : (@MvPolynomial.aeval ℚ S (Fin 4 × Fin 4) _ _ algS
      (fun ij => M.map ι ij.1 ij.2)).toRingHom =
      ι.comp (@MvPolynomial.aeval ℚ R (Fin 4 × Fin 4) _ _ algR
        (fun ij => M ij.1 ij.2)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.coe_comp,
        Function.comp_apply, MvPolynomial.aeval_C]
      exact rat_ringHom_apply_eq (@algebraMap ℚ S _ _ algS)
        (ι.comp (@algebraMap ℚ R _ _ algR)) r
    · intro ij
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.coe_comp,
        Function.comp_apply, MvPolynomial.aeval_X, Matrix.map_apply]
  exact RingHom.congr_fun hhom f

private lemma biquadGL_inv_norm9 {R : Type} [Field R] [CharZero R]
    (a b c d : R) (hn : biquadNorm a b c d = 9) :
    let w := biquadGL a b c d (by rw [hn]; norm_num)
    ∃ a' b' c' d' : R, w⁻¹.1 = biquadMat a' b' c' d' ∧ biquadNorm a' b' c' d' = 9⁻¹ := by
  intro w
  obtain ⟨x, y, z, t, hadj⟩ := biquadMat_adj a b c d
  rw [hn] at hadj
  have hmul : w.1 * biquadMat (9⁻¹ * x) (9⁻¹ * y) (9⁻¹ * z) (9⁻¹ * t) = 1 := by
    have hsc : biquadMat (9⁻¹ * x) (9⁻¹ * y) (9⁻¹ * z) (9⁻¹ * t) =
        biquadMat x y z t * biquadMat (9⁻¹ : R) 0 0 0 := by
      rw [biquadMat_mul]; congr 1 <;> ring
    change biquadMat a b c d * _ = 1
    rw [hsc, ← Matrix.mul_assoc, hadj, biquadMat_mul]
    norm_num; exact biquadMat_one R
  refine ⟨9⁻¹ * x, 9⁻¹ * y, 9⁻¹ * z, 9⁻¹ * t, ?_, ?_⟩
  · calc w⁻¹.1 = w⁻¹.1 * (w.1 * biquadMat (9⁻¹ * x) (9⁻¹ * y) (9⁻¹ * z) (9⁻¹ * t)) :=
          by rw [hmul, mul_one]
      _ = (w⁻¹.1 * w.1) * _ := by rw [Matrix.mul_assoc]
      _ = _ := by rw [show w⁻¹.1 * w.1 = 1 from congrArg Units.val (inv_mul_cancel w), one_mul]
  · have hd := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one, show w.1.det = 9 by
      change (biquadMat a b c d).det = 9; rw [det_biquadMat, hn], det_biquadMat] at hd
    exact mul_left_cancel₀ (by norm_num : (9 : R) ≠ 0) (by rw [hd]; norm_num)

private noncomputable def restrictCocycle9 {L : Type} [Field L] [Algebra ℚ L]
    (ι : QBar →+* AlgebraicClosure L) (ρ : GalGroup L → GalGroup ℚ)
    (hcomp : CompatibleLift (algebraMap ℚ L) ι ρ)
    (hcont : @Continuous (GalGroup L) (GalGroup ℚ)
      (krullTopology L (AlgebraicClosure L)) (krullTopology ℚ QBar) ρ) :
    Cocycle normOneTorus L :=
  ⟨fun τ => ⟨Matrix.GeneralLinearGroup.map ι (cocycle9.1 (ρ τ)).1, fun f hf => by
      have h0 : evalMat f (cocycle9.1 (ρ τ)).1.1 = 0 := (cocycle9.1 (ρ τ)).2 f hf
      have heq : evalMat f (Matrix.GeneralLinearGroup.map ι (cocycle9.1 (ρ τ)).1).1 =
          ι (evalMat f (cocycle9.1 (ρ τ)).1.1) :=
        evalMat_comp_lift ι f (cocycle9.1 (ρ τ)).1.1
      rw [heq, h0, map_zero]⟩, by
    refine ⟨?_, fun τ₁ τ₂ => ?_⟩
    · let : TopologicalSpace (GalGroup L) := krullTopology L (AlgebraicClosure L)
      let : TopologicalSpace (GalGroup ℚ) := krullTopology ℚ QBar
      let : TopologicalSpace (normOneTorus.points QBar) := ⊥
      let : TopologicalSpace (normOneTorus.points (AlgebraicClosure L)) := ⊥
      have : DiscreteTopology (normOneTorus.points QBar) := ⟨rfl⟩
      let liftPt : normOneTorus.points QBar → normOneTorus.points (AlgebraicClosure L) :=
        fun x => ⟨Matrix.GeneralLinearGroup.map ι x.1, fun f hf => by
          have heq : evalMat f (Matrix.GeneralLinearGroup.map ι x.1).1 =
              ι (evalMat f x.1.1) := evalMat_comp_lift ι f x.1.1
          rw [heq, x.2 f hf, map_zero]⟩
      have hc1 : Continuous liftPt := continuous_of_discreteTopology
      exact (hc1.comp cocycle9.2.1).comp hcont
    · have hcoc := cocycle9.2.2 (ρ τ₁) (ρ τ₂)
      have hcomm : Matrix.GeneralLinearGroup.map τ₁.toRingHom
          (Matrix.GeneralLinearGroup.map ι (cocycle9.1 (ρ τ₂)).1) =
          Matrix.GeneralLinearGroup.map ι
            (Matrix.GeneralLinearGroup.map (ρ τ₁).toRingHom (cocycle9.1 (ρ τ₂)).1) := by
        ext i j; exact hcomp.2 τ₁ _
      change Matrix.GeneralLinearGroup.map ι (cocycle9.1 (ρ (τ₁ * τ₂))).1 =
        Matrix.GeneralLinearGroup.map ι (cocycle9.1 (ρ τ₁)).1 *
          Matrix.GeneralLinearGroup.map τ₁.toRingHom
            (Matrix.GeneralLinearGroup.map ι (cocycle9.1 (ρ τ₂)).1)
      have hρm : ρ (τ₁ * τ₂) = ρ τ₁ * ρ τ₂ := by
        ext z; apply ι.injective
        rw [← hcomp.2 (τ₁ * τ₂) z]; change τ₁ (τ₂ (ι z)) = ι (ρ τ₁ (ρ τ₂ z))
        rw [hcomp.2 τ₂ z, hcomp.2 τ₁ (ρ τ₂ z)]
      rw [hρm, hcoc, map_mul, hcomm]⟩

private lemma class9_restricts_triv {L : Type} [Field L] [Algebra ℚ L]
    (hnorm : ∃ a b c d : L, biquadNorm a b c d = 9) :
    ∃ y : H1 normOneTorus L,
      IsRestrictionH1 normOneTorus (algebraMap ℚ L) class9 y ∧
      IsTrivialH1 normOneTorus L y ∧
      y = trivClass L := by
  have : CharZero L := charZero_of_algQ L
  obtain ⟨wa, wb, wc, wd, hw⟩ := hnorm
  obtain ⟨ι, ρ, hcomp, hcont⟩ := exists_compatibleLift (algebraMap ℚ L)
  let cL : Cocycle normOneTorus L := restrictCocycle9 ι ρ hcomp hcont
  let jL := algebraMap L (AlgebraicClosure L)
  have hwL : biquadNorm (jL wa) (jL wb) (jL wc) (jL wd) = 9 := by
    have h := congrArg jL hw; unfold biquadNorm at h ⊢
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat] at h; exact h
  let wGL : Matrix.GeneralLinearGroup (Fin 4) (AlgebraicClosure L) :=
    biquadGL (jL wa) (jL wb) (jL wc) (jL wd) (by rw [hwL]; norm_num)
  obtain ⟨xi, yi, zi, ti, hwGL_inv, hwinv_norm⟩ :=
    biquadGL_inv_norm9 (jL wa) (jL wb) (jL wc) (jL wd) hwL
  have hu9_map : (Matrix.GeneralLinearGroup.map ι u9GL).1 =
      biquadMat (ι (u9Coeff 0)) (ι (u9Coeff 1)) (ι (u9Coeff 2)) (ι (u9Coeff 3)) :=
    biquadMat_map ι _ _ _ _
  have hu9_map_norm :
      biquadNorm (ι (u9Coeff 0)) (ι (u9Coeff 1)) (ι (u9Coeff 2)) (ι (u9Coeff 3)) = 9 := by
    have h := congrArg ι u9_norm; unfold biquadNorm at h ⊢
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat] at h; exact h
  have hg_mem : wGL⁻¹ * Matrix.GeneralLinearGroup.map ι u9GL ∈
      @LinearAlgGroupQ.points 4 normOneTorus (AlgebraicClosure L) _
        (AlgebraicClosure.instAlgebra L) := by
    refine @biquad_prod_mem_torus (AlgebraicClosure L) _ (AlgebraicClosure.instAlgebra L) _ (a :=
      xi * ι (u9Coeff 0) + 17 * yi * ι (u9Coeff 1) +
        257 * zi * ι (u9Coeff 2) + 4369 * ti * ι (u9Coeff 3))
      (b := xi * ι (u9Coeff 1) + yi * ι (u9Coeff 0) +
        257 * zi * ι (u9Coeff 3) + 257 * ti * ι (u9Coeff 2))
      (c := xi * ι (u9Coeff 2) + 17 * yi * ι (u9Coeff 3) +
        zi * ι (u9Coeff 0) + 17 * ti * ι (u9Coeff 1))
      (d := xi * ι (u9Coeff 3) + yi * ι (u9Coeff 2) +
        zi * ι (u9Coeff 1) + ti * ι (u9Coeff 0)) ?_ ?_
    · change wGL⁻¹.1 * (Matrix.GeneralLinearGroup.map ι u9GL).1 = _
      rw [hwGL_inv, hu9_map, biquadMat_mul]
    · rw [biquadNorm_mul, hwinv_norm, hu9_map_norm]; norm_num
  let g : @LinearAlgGroupQ.points 4 normOneTorus (AlgebraicClosure L) _
      (AlgebraicClosure.instAlgebra L) :=
    ⟨wGL⁻¹ * Matrix.GeneralLinearGroup.map ι u9GL, hg_mem⟩
  have hw_fix : ∀ τ : GalGroup L, Matrix.GeneralLinearGroup.map τ.toRingHom wGL = wGL := by
    intro τ; apply Units.ext
    change (biquadMat (jL wa) (jL wb) (jL wc) (jL wd)).map τ.toRingHom =
      biquadMat (jL wa) (jL wb) (jL wc) (jL wd)
    rw [biquadMat_map, show τ.toRingHom (jL wa) = jL wa from τ.commutes wa,
      show τ.toRingHom (jL wb) = jL wb from τ.commutes wb,
      show τ.toRingHom (jL wc) = jL wc from τ.commutes wc,
      show τ.toRingHom (jL wd) = jL wd from τ.commutes wd]
  have hcob : ∀ τ : GalGroup L,
      (cL.1 τ).1 = g.1⁻¹ * (1 : Matrix.GeneralLinearGroup (Fin 4) (AlgebraicClosure L)) *
        Matrix.GeneralLinearGroup.map τ.toRingHom g.1 := by
    intro τ
    have hmap_g : Matrix.GeneralLinearGroup.map τ.toRingHom g.1 =
        wGL⁻¹ * Matrix.GeneralLinearGroup.map ι
          (Matrix.GeneralLinearGroup.map (ρ τ).toRingHom u9GL) := by
      change Matrix.GeneralLinearGroup.map τ.toRingHom
        (wGL⁻¹ * Matrix.GeneralLinearGroup.map ι u9GL) = _
      rw [map_mul, map_inv, hw_fix τ]
      congr 1; apply Units.ext; ext i j; exact hcomp.2 τ (u9GL.1 i j)
    have hginv : g.1⁻¹ = (Matrix.GeneralLinearGroup.map ι u9GL)⁻¹ * wGL := by
      change (wGL⁻¹ * Matrix.GeneralLinearGroup.map ι u9GL)⁻¹ = _; group
    have hcL_eq : (cL.1 τ).1 = (Matrix.GeneralLinearGroup.map ι u9GL)⁻¹ *
        Matrix.GeneralLinearGroup.map ι (Matrix.GeneralLinearGroup.map (ρ τ).toRingHom u9GL) := by
      change Matrix.GeneralLinearGroup.map ι
        (u9GL⁻¹ * Matrix.GeneralLinearGroup.map (ρ τ).toRingHom u9GL) = _
      rw [map_mul, map_inv]
    rw [hmap_g, hginv, hcL_eq]; group
  have heq_triv : Quot.mk (Cohomologous normOneTorus L) cL = trivClass L :=
    Quot.sound ((cohomologous_equiv L).symm ⟨g, hcob⟩)
  exact ⟨trivClass L, ⟨ι, ρ, cocycle9, cL, hcomp, rfl, heq_triv.symm, fun _ => rfl⟩,
    trivClass_isTrivial L, rfl⟩

private lemma class9_mem_Ker1 : class9 ∈ Ker1 normOneTorus ℚ := by
  refine ⟨fun v => ?_, fun w => ?_⟩
  · have : CharZero (v.adicCompletion ℚ) := charZero_of_algQ (v.adicCompletion ℚ)
    obtain ⟨y, hres, htriv, _⟩ :=
      @class9_restricts_triv (v.adicCompletion ℚ) _
        (IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion _ ℚ v)
        (nine_is_biquadNorm_of_sq (local_sq_finitePlace v))
    exact ⟨y, hres, htriv⟩
  · have : CharZero w.Completion := charZero_of_algQ w.Completion
    obtain ⟨y, hres, htriv, _⟩ :=
      @class9_restricts_triv w.Completion _
        (NumberField.InfinitePlace.Completion.instAlgebra w ℚ)
        (nine_is_biquadNorm_of_sq (Or.inl (isSquare_17_infinitePlace w)))
    exact ⟨y, hres, htriv⟩

private lemma qbar_fixed_eq_rat (z : AlgebraicClosure ℚ)
    (hfix : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, σ z = z) :
    ∃ q : ℚ, z = algebraMap ℚ (AlgebraicClosure ℚ) q := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := qbar_isAlgebraic
  have : Normal ℚ (AlgebraicClosure ℚ) := Normal.mk (fun _ => IsAlgClosed.splits _)
  have : Algebra.IsSeparable ℚ (AlgebraicClosure ℚ) :=
    ⟨fun x => (minpoly.irreducible (Algebra.IsAlgebraic.isAlgebraic x).isIntegral).separable⟩
  have : IsGalois ℚ (AlgebraicClosure ℚ) := {}
  have hbot : IntermediateField.fixedField
      (⊤ : Subgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) = ⊥ := by
    have hf := InfiniteGalois.fixedField_fixingSubgroup
      (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))
    have htop : (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)).fixingSubgroup = ⊤ := by
      ext σ; simp
    rwa [htop] at hf
  have hmem : z ∈ IntermediateField.fixedField
      (⊤ : Subgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) :=
    fun σ => hfix σ.1
  rw [hbot, IntermediateField.mem_bot] at hmem
  obtain ⟨q, hq⟩ := hmem
  exact ⟨q, hq.symm⟩

private lemma class9_ne_triv : class9 ≠ trivClass ℚ := by
  intro heq
  have hrel : Relation.EqvGen (Cohomologous normOneTorus ℚ) cocycle9 ⟨fun _ =>
    1, trivCocycle ℚ⟩ :=
    Quot.eq.mp heq
  have heqv : ∀ a b, Relation.EqvGen (Cohomologous normOneTorus ℚ) a b →
      Cohomologous normOneTorus ℚ a b := by
    intro a b h; induction h with
    | rel _ _ h => exact h
    | refl x => exact (cohomologous_equiv ℚ).refl x
    | symm _ _ _ ih => exact (cohomologous_equiv ℚ).symm ih
    | trans _ _ _ _ _ ih1 ih2 => exact (cohomologous_equiv ℚ).trans ih1 ih2
  have hcoh := heqv _ _ hrel
  obtain ⟨g, hg⟩ := hcoh
  set w : Matrix.GeneralLinearGroup (Fin 4) QBar := u9GL * g.1
  have hw_fix : ∀ σ : GalGroup ℚ, Matrix.GeneralLinearGroup.map σ.toRingHom w = w := by
    intro σ
    have hσ := hg σ
    dsimp only [cocycle9] at hσ
    -- 1 = g⁻¹ * (u9GL⁻¹ * σ(u9GL)) * σ(g)  ==>  σ(u9GL) * σ(g) = u9GL * g
    have : Matrix.GeneralLinearGroup.map σ.toRingHom u9GL *
        Matrix.GeneralLinearGroup.map σ.toRingHom g.1 = u9GL * g.1 := by
      calc Matrix.GeneralLinearGroup.map σ.toRingHom u9GL *
              Matrix.GeneralLinearGroup.map σ.toRingHom g.1
          = u9GL * g.1 * (g.1⁻¹ * (u9GL⁻¹ * Matrix.GeneralLinearGroup.map σ.toRingHom u9GL) *
              Matrix.GeneralLinearGroup.map σ.toRingHom g.1) := by group
        _ = u9GL * g.1 := by rw [← hσ]; exact mul_one _
    simpa [w, map_mul] using this
  obtain ⟨hgM, hgn⟩ := (torusEqs_iff g.1.1).mp g.2
  have hwM : w.1 = biquadMat
      (u9Coeff 0 * g.1.1 0 0 + 17 * u9Coeff 1 * g.1.1 1 0 +
        257 * u9Coeff 2 * g.1.1 2 0 + 4369 * u9Coeff 3 * g.1.1 3 0)
      (u9Coeff 0 * g.1.1 1 0 + u9Coeff 1 * g.1.1 0 0 +
        257 * u9Coeff 2 * g.1.1 3 0 + 257 * u9Coeff 3 * g.1.1 2 0)
      (u9Coeff 0 * g.1.1 2 0 + 17 * u9Coeff 1 * g.1.1 3 0 +
        u9Coeff 2 * g.1.1 0 0 + 17 * u9Coeff 3 * g.1.1 1 0)
      (u9Coeff 0 * g.1.1 3 0 + u9Coeff 1 * g.1.1 2 0 +
        u9Coeff 2 * g.1.1 1 0 + u9Coeff 3 * g.1.1 0 0) := by
    have h1 : w.1 = u9GL.1 * g.1.1 := rfl
    have h2 : u9GL.1 = biquadMat (u9Coeff 0) (u9Coeff 1) (u9Coeff 2) (u9Coeff 3) := rfl
    rw [h1, h2]
    conv_lhs => rw [hgM]
    exact biquadMat_mul _ _ _ _ _ _ _ _
  have hw_norm : biquadNorm (w.1 0 0) (w.1 1 0) (w.1 2 0) (w.1 3 0) = 9 := by
    have hd : w.1.det = 9 := by
      change (u9GL.1 * g.1.1).det = 9
      rw [Matrix.det_mul]
      have hd1 : u9GL.1.det = 9 := by
        change (biquadMat _ _ _ _).det = 9; rw [det_biquadMat, u9_norm]
      have hd2 : g.1.1.det = 1 := by rw [hgM, det_biquadMat, hgn]
      rw [hd1, hd2, mul_one]
    have hd' : w.1.det = biquadNorm (w.1 0 0) (w.1 1 0) (w.1 2 0) (w.1 3 0) := by
      have hwM' : w.1 = biquadMat (w.1 0 0) (w.1 1 0) (w.1 2 0) (w.1 3 0) := by
        conv_lhs => rw [hwM]
        congr 1 <;> [exact (congrFun (congrFun hwM 0) 0).symm;
          exact (congrFun (congrFun hwM 1) 0).symm;
          exact (congrFun (congrFun hwM 2) 0).symm;
          exact (congrFun (congrFun hwM 3) 0).symm]
      conv_lhs => rw [hwM']
      exact det_biquadMat _ _ _ _
    exact hd'.symm.trans hd
  have hfix_entry : ∀ i : Fin 4, ∃ q : ℚ, w.1 i 0 = algebraMap ℚ QBar q := fun i =>
    qbar_fixed_eq_rat (w.1 i 0) (fun σ => by
      have hm : (Matrix.GeneralLinearGroup.map σ.toRingHom w).1 = w.1 :=
        congrArg (fun x : Matrix.GeneralLinearGroup (Fin 4) QBar => x.1) (hw_fix σ)
      exact congrFun (congrFun hm i) 0)
  obtain ⟨qa, hqa⟩ := hfix_entry 0
  obtain ⟨qb, hqb⟩ := hfix_entry 1
  obtain ⟨qc, hqc⟩ := hfix_entry 2
  obtain ⟨qd, hqd⟩ := hfix_entry 3
  apply nine_not_biquadNorm_rat
  refine ⟨qa, qb, qc, qd, ?_⟩
  apply (algebraMap ℚ QBar).injective
  have : algebraMap ℚ QBar (biquadNorm qa qb qc qd) =
      biquadNorm (w.1 0 0) (w.1 1 0) (w.1 2 0) (w.1 3 0) := by
    rw [hqa, hqb, hqc, hqd]; unfold biquadNorm; simp
  rw [this, hw_norm]; simp

private theorem main_disproof :
    ¬ (∀ (n : ℕ) (G : LinearAlgGroupQ n), IsConnectedReductive G →
      ∀ (p d : ℕ), Nat.Prime p → 1 ≤ d →
        ∃ (F : Type) (hF : Field F) (hNF : @NumberField F hF),
          @IsAdmissibleExtension p d F hF hNF ∧
          @Ker1RestrictionInjective n G F hF hNF) := by
  intro hmain
  obtain ⟨F, hF, hNF, hadm, hinj⟩ :=
    hmain 4 normOneTorus normOneTorus_isConnectedReductive 3 2 Nat.prime_three (by norm_num)
  let : Field F := hF
  have : NumberField F := hNF
  obtain ⟨M, t, hM_sq, hM_odd, hM3, ht_sq⟩ := classify_admissible_3_2 F hadm
  obtain ⟨_, hres9, _, rfl⟩ :=
    class9_restricts_triv (nine_is_biquadNorm_quad hM_sq hM_odd hM3 ht_sq)
  have hres1 : IsRestrictionH1 normOneTorus (algebraMap ℚ F) (trivClass ℚ) (trivClass F) :=
    trivClass_isRestriction (algebraMap ℚ F)
  exact class9_ne_triv (hinj class9 class9_mem_Ker1 (trivClass ℚ) trivClass_mem_Ker1
    (trivClass F) hres9 hres1)

end Mo361972Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361972.main) :=
  Mo361972Proof.main_disproof
