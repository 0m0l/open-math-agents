import OMAStatements.S_arxiv_2112_01385

-- Credit: @dynamicwebpaige
-- Complete lower bound for Theorem 1.1 (0 for 3 ∣ length, and 4 / 27 for
-- ¬ 3 ∣ length via a cubic-character Red-Blue 3-graph construction), plus
-- lossless reduction of the upper bound into H1 (3 ∣ length) and H2 (¬ 3 ∣ length).

namespace OMA.R_arxiv_2112_01385_R1

open OMA.S_arxiv_2112_01385

/-!
### Section 1: Elementary binomial and prime-congruence lemmas
-/

lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases n with _ | n
    · decide
    · rw [Nat.choose_succ_succ, Nat.choose_one_right]
      simp only [Nat.add_sub_cancel] at ih ⊢
      linarith

lemma six_mul_choose_three (n : ℕ) : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases n with _ | _ | n
    · decide
    · decide
    · have h2 := two_mul_choose_two (n + 2)
      rw [Nat.choose_succ_succ]
      have hs1 : n + 2 - 1 = n + 1 := by omega
      have hs2 : n + 2 - 2 = n := by omega
      have hs3 : n + 3 - 1 = n + 2 := by omega
      have hs4 : n + 3 - 2 = n + 1 := by omega
      change 6 * ((n + 2).choose 2 + (n + 2).choose 3) = (n + 3) * (n + 3 - 1) * (n + 3 - 2)
      rw [hs3, hs4]
      rw [hs1] at h2 ih
      rw [hs2] at ih
      nlinarith

lemma choose_three_le_cube_div_six (n : ℕ) : (n.choose 3 : ℝ) ≤ (n : ℝ) ^ 3 / 6 := by
  have h1 : 6 * n.choose 3 ≤ n ^ 3 := by
    rw [six_mul_choose_three]
    have hle1 : n - 1 ≤ n := Nat.sub_le n 1
    have hle2 : n - 2 ≤ n := Nat.sub_le n 2
    calc
      n * (n - 1) * (n - 2) ≤ n * n * n :=
        Nat.mul_le_mul (Nat.mul_le_mul_left n hle1) hle2
      _ = n ^ 3 := by ring
  have h2 : (6 : ℝ) * (n.choose 3 : ℝ) ≤ (n : ℝ) ^ 3 := by exact_mod_cast h1
  linarith

lemma cube_sub_two_div_six_le_choose_three {K : ℕ} (hK : 3 ≤ K) :
    ((K : ℝ) - 2) ^ 3 / 6 ≤ (K.choose 3 : ℝ) := by
  have h1 : (K - 2) ^ 3 ≤ 6 * K.choose 3 := by
    rw [six_mul_choose_three]
    have hle1 : K - 2 ≤ K := by omega
    have hle2 : K - 2 ≤ K - 1 := by omega
    calc
      (K - 2) ^ 3 = (K - 2) * (K - 2) * (K - 2) := by ring
      _ ≤ K * (K - 1) * (K - 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul hle1 hle2) le_rfl
  have h2 : ((K - 2 : ℕ) : ℝ) ^ 3 ≤ 6 * (K.choose 3 : ℝ) := by exact_mod_cast h1
  have hcast : ((K - 2 : ℕ) : ℝ) = (K : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ K)]
    norm_num
  rw [hcast] at h2
  linarith

lemma exists_prime_mod_three_eq_one (M : ℕ) :
    ∃ q : ℕ, M ≤ q ∧ q.Prime ∧ q % 3 = 1 := by
  let m : ℕ := max M 1
  let x : ℕ := 3 * m.factorial
  let N : ℕ := x ^ 2 + x + 1
  have hm1 : 1 ≤ m := le_max_right M 1
  have hfac : 1 ≤ m.factorial := Nat.factorial_pos m
  have hx3 : 3 ≤ x := by dsimp only [x]; omega
  have hN2 : 2 ≤ N := by dsimp only [N]; nlinarith
  let q : ℕ := N.minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ N := Nat.minFac_dvd N
  have hm_lt_q : m < q := by
    by_contra hle
    push Not at hle
    have hq_fac : q ∣ m.factorial := Nat.dvd_factorial hq_prime.pos hle
    have hq_x : q ∣ x := dvd_mul_of_dvd_right hq_fac 3
    have hq_x2 : q ∣ x ^ 2 + x := dvd_add (dvd_pow hq_x (by decide : 2 ≠ 0)) hq_x
    have hq_one : q ∣ 1 := (Nat.dvd_add_right hq_x2).mp hq_dvd
    exact hq_prime.not_dvd_one hq_one
  have hq_ne3 : q ≠ 3 := by
    intro h3
    have h3N : 3 ∣ N := h3 ▸ hq_dvd
    have h3x : 3 ∣ x := dvd_mul_right 3 m.factorial
    have h3x2 : 3 ∣ x ^ 2 + x := dvd_add (dvd_pow h3x (by decide : 2 ≠ 0)) h3x
    have h3one : 3 ∣ 1 := (Nat.dvd_add_right h3x2).mp h3N
    omega
  have : Fact q.Prime := ⟨hq_prime⟩
  let a : ZMod q := (x : ZMod q)
  have hpoly : a ^ 2 + a + 1 = 0 := by
    have h0 : ((N : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff N q).mpr hq_dvd
    dsimp only [a, N] at h0 ⊢
    push_cast at h0
    exact h0
  have ha3 : a ^ 3 = 1 := by
    have hfac3 : a ^ 3 - 1 = (a - 1) * (a ^ 2 + a + 1) := by ring
    rw [hpoly, mul_zero] at hfac3
    exact sub_eq_zero.mp hfac3
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0] at ha3
    norm_num at ha3
  have ha1 : a ≠ 1 := by
    intro h1
    rw [h1] at hpoly
    have h3z : ((3 : ℕ) : ZMod q) = 0 := by
      have h3eq : ((3 : ℕ) : ZMod q) = (1 : ZMod q) ^ 2 + 1 + 1 := by norm_num
      rw [h3eq]
      exact hpoly
    have hq3 : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp h3z
    have hEq3 : q = 3 := (Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_three).mp hq3
    exact hq_ne3 hEq3
  let u : (ZMod q)ˣ := Units.mk0 a ha0
  have hu3 : u ^ 3 = 1 := by
    ext
    simpa [u] using ha3
  have hu1 : u ≠ 1 := by
    intro h1
    apply ha1
    have := congrArg (fun v : (ZMod q)ˣ => (v : ZMod q)) h1
    simpa [u] using this
  have hord_dvd3 : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
  have hord_eq3 : orderOf u = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp hord_dvd3 with h1 | h3
    · exact False.elim (hu1 (orderOf_eq_one_iff.mp h1))
    · exact h3
  have h3_dvd_card : 3 ∣ Fintype.card (ZMod q)ˣ := by
    rw [← hord_eq3]
    exact orderOf_dvd_card
  rw [ZMod.card_units] at h3_dvd_card
  have hq2 : 2 ≤ q := hq_prime.two_le
  have hq_mod : q % 3 = 1 := by omega
  exact ⟨q, le_trans (le_max_left M 1) (le_of_lt hm_lt_q), hq_prime, hq_mod⟩

/-!
### Section 2: Cubic character over `ZMod q` (`q ≡ 1 (mod 3)`) and orthogonality
-/

lemma exists_cubic_char {q : ℕ} [Fact q.Prime] (hq3 : q % 3 = 1) :
    ∃ χ : ZMod q → ℂ,
      χ 0 = 0 ∧
      χ 1 = 1 ∧
      (∀ x y : ZMod q, χ (x * y) = χ x * χ y) ∧
      (∀ x : ZMod q, x ≠ 0 →
        χ x = 1 ∨ χ x = ⟨-1 / 2, Real.sqrt 3 / 2⟩ ∨ χ x = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩) ∧
      (∀ x : ZMod q, x ≠ 0 → starRingEnd ℂ (χ x) = χ x⁻¹) ∧
      (∀ x : ZMod q, χ (-x) = χ x) ∧
      (∑ x : ZMod q, χ x = 0) := by
  let ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩
  have hsqrt3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hω2 : ω ^ 2 = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by
    rw [sq]
    apply Complex.ext <;> simp only [ω, Complex.mul_re, Complex.mul_im] <;> nlinarith
  have hω3 : ω ^ 3 = 1 := by
    have hpow : ω ^ 3 = ω ^ 2 * ω := by ring
    rw [hpow, hω2]
    apply Complex.ext <;> simp only [ω, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im] <;>
      nlinarith
  have hω_ne1 : ω ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    dsimp only [ω, Complex.one_re] at hre
    linarith
  have hω_ne0 : ω ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    dsimp only [ω, Complex.zero_re] at hre
    linarith
  have hω_conj : starRingEnd ℂ ω = ω ^ 2 := by
    rw [hω2]
    apply Complex.ext <;> simp [ω]
  have hω_pow_mod : ∀ k : ℕ, ω ^ k = ω ^ (k % 3) := by
    intro k
    have hdiv : k = 3 * (k / 3) + k % 3 := (Nat.div_add_mod k 3).symm
    conv_lhs => rw [hdiv, pow_add, pow_mul, hω3, one_pow, one_mul]
  have hω_pow_cases : ∀ k : ℕ, ω ^ k = 1 ∨ ω ^ k = ω ∨ ω ^ k = ω ^ 2 := by
    intro k
    rw [hω_pow_mod k]
    have hlt : k % 3 < 3 := Nat.mod_lt k (by decide)
    interval_cases (k % 3)
    · exact Or.inl (pow_zero ω)
    · exact Or.inr (Or.inl (pow_one ω))
    · exact Or.inr (Or.inr rfl)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hord : orderOf g = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  have hord_pos : 0 < orderOf g := by omega
  have h3_dvd_ord : 3 ∣ orderOf g := by omega
  have hg_nat : ∀ u : (ZMod q)ˣ, ∃ k : ℕ, g ^ k = u := by
    intro u
    rcases hg u with ⟨z, hz⟩
    let d : ℕ := orderOf g
    have hd_pos : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hord_pos
    have hmod_nonneg : 0 ≤ z % (d : ℤ) := Int.emod_nonneg z (ne_of_gt hd_pos)
    let k : ℕ := (z % (d : ℤ)).toNat
    have hk_cast : (k : ℤ) = z % (d : ℤ) := Int.toNat_of_nonneg hmod_nonneg
    refine ⟨k, ?_⟩
    have hz_eq : z = (d : ℤ) * (z / (d : ℤ)) + (k : ℤ) := by
      rw [hk_cast, Int.emod_def]
      ring
    have hgd : g ^ (d : ℤ) = 1 := by
      rw [zpow_natCast]
      exact pow_orderOf_eq_one g
    calc
      g ^ k = g ^ (k : ℤ) := (zpow_natCast g k).symm
      _ = (g ^ (d : ℤ)) ^ (z / (d : ℤ)) * g ^ (k : ℤ) := by rw [hgd, one_zpow, one_mul]
      _ = g ^ ((d : ℤ) * (z / (d : ℤ)) + (k : ℤ)) := by rw [zpow_add, zpow_mul]
      _ = g ^ z := by rw [← hz_eq]
      _ = u := hz
  have hω_congr : ∀ {k₁ k₂ : ℕ}, g ^ k₁ = g ^ k₂ → ω ^ k₁ = ω ^ k₂ := by
    intro k₁ k₂ hpow
    have hmod : k₁ ≡ k₂ [MOD orderOf g] := pow_eq_pow_iff_modEq.mp hpow
    have hmod3 : k₁ ≡ k₂ [MOD 3] := hmod.of_dvd h3_dvd_ord
    rw [hω_pow_mod k₁, hω_pow_mod k₂, hmod3]
  let expOf : (ZMod q)ˣ → ℕ := fun u => Classical.choose (hg_nat u)
  have hexpOf : ∀ u : (ZMod q)ˣ, g ^ (expOf u) = u := fun u => Classical.choose_spec (hg_nat u)
  let χ : ZMod q → ℂ := fun x => if hx : x = 0 then 0 else ω ^ (expOf (Units.mk0 x hx))
  have hχ0 : χ 0 = 0 := by simp [χ]
  have hχ1 : χ 1 = 1 := by
    have h10 : (1 : ZMod q) ≠ 0 := one_ne_zero
    simp only [χ, dif_neg h10]
    have hpow : g ^ (expOf (Units.mk0 (1 : ZMod q) h10)) = g ^ 0 := by
      rw [hexpOf, pow_zero]
      ext
      simp
    rw [hω_congr hpow, pow_zero]
  have hχmul : ∀ x y : ZMod q, χ (x * y) = χ x * χ y := by
    intro x y
    by_cases hx : x = 0
    · subst hx; simp [hχ0]
    · by_cases hy : y = 0
      · subst hy; simp [hχ0]
      · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
        simp only [χ, dif_neg hx, dif_neg hy, dif_neg hxy]
        have hpow : g ^ (expOf (Units.mk0 (x * y) hxy)) =
            g ^ (expOf (Units.mk0 x hx) + expOf (Units.mk0 y hy)) := by
          rw [pow_add, hexpOf, hexpOf, hexpOf]
          ext
          simp
        rw [hω_congr hpow, pow_add]
  have hχcases : ∀ x : ZMod q, x ≠ 0 →
      χ x = 1 ∨ χ x = ⟨-1 / 2, Real.sqrt 3 / 2⟩ ∨ χ x = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by
    intro x hx
    simp only [χ, dif_neg hx]
    rcases hω_pow_cases (expOf (Units.mk0 x hx)) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (h.trans hω2))
  have hχconj : ∀ x : ZMod q, x ≠ 0 → starRingEnd ℂ (χ x) = χ x⁻¹ := by
    intro x hx
    have hxinv : x⁻¹ ≠ 0 := inv_ne_zero hx
    simp only [χ, dif_neg hx, dif_neg hxinv]
    let k := expOf (Units.mk0 x hx)
    have hprod1 : ω ^ k * ω ^ (expOf (Units.mk0 x⁻¹ hxinv)) = 1 := by
      have h1 : χ x * χ x⁻¹ = 1 := by
        rw [← hχmul, mul_inv_cancel₀ hx, hχ1]
      simpa only [χ, dif_neg hx, dif_neg hxinv] using h1
    have hprod2 : ω ^ k * starRingEnd ℂ (ω ^ k) = 1 := by
      rw [map_pow, hω_conj, ← pow_mul, ← pow_add, show k + 2 * k = 3 * k by ring, pow_mul, hω3, one_pow]
    have hne : ω ^ k ≠ 0 := pow_ne_zero k hω_ne0
    exact mul_left_cancel₀ hne (hprod2.trans hprod1.symm)
  have hχneg : ∀ x : ZMod q, χ (-x) = χ x := by
    have hneg1_ne0 : (-1 : ZMod q) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have hχneg1_cube : (χ (-1 : ZMod q)) ^ 3 = 1 := by
      rcases hχcases (-1 : ZMod q) hneg1_ne0 with h | h | h
      · rw [h]; norm_num
      · rw [h]; exact hω3
      · rw [h, ← hω2, show (ω ^ 2) ^ 3 = (ω ^ 3) ^ 2 by ring, hω3, one_pow]
    have hχneg1 : χ (-1 : ZMod q) = 1 := by
      have h1 : χ (-1 : ZMod q) = χ ((-1 : ZMod q) * ((-1 : ZMod q) * (-1 : ZMod q))) := by
        congr 1; ring
      rw [hχmul, hχmul] at h1
      have h2 : χ (-1 : ZMod q) * (χ (-1 : ZMod q) * χ (-1 : ZMod q)) = (χ (-1 : ZMod q)) ^ 3 := by ring
      rw [h2, hχneg1_cube] at h1
      exact h1
    intro x
    rw [show -x = (-1 : ZMod q) * x by ring, hχmul, hχneg1, one_mul]
  have hχsum0 : ∑ x : ZMod q, χ x = 0 := by
    have hg0 : (g : ZMod q) ≠ 0 := g.ne_zero
    have hχg : χ (g : ZMod q) = ω := by
      simp only [χ, dif_neg hg0]
      have hpow : g ^ (expOf (Units.mk0 (g : ZMod q) hg0)) = g ^ 1 := by
        rw [hexpOf, pow_one]
        ext
        simp
      rw [hω_congr hpow, pow_one]
    have hshift : ω * ∑ x : ZMod q, χ x = ∑ x : ZMod q, χ x := by
      rw [← hχg, Finset.mul_sum]
      simp_rw [← hχmul]
      apply Finset.sum_bij (fun x _ => (g : ZMod q) * x)
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ hab
        exact mul_left_cancel₀ hg0 hab
      · intro y _
        refine ⟨(g⁻¹ : (ZMod q)ˣ) * y, Finset.mem_univ _, ?_⟩
        rw [← mul_assoc]
        have : (g : ZMod q) * (g⁻¹ : (ZMod q)ˣ) = 1 := by
          exact_mod_cast Units.mul_inv g
        rw [this, one_mul]
      · intro _ _; rfl
    have hfac0 : (ω - 1) * ∑ x : ZMod q, χ x = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hfac0).resolve_left (sub_ne_zero.mpr hω_ne1)
  exact ⟨χ, hχ0, hχ1, hχmul, hχcases, hχconj, hχneg, hχsum0⟩

lemma cubicChar_sum_translate {q : ℕ} [Fact q.Prime] {χ : ZMod q → ℂ}
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (hmul : ∀ x y : ZMod q, χ (x * y) = χ x * χ y)
    (hconj : ∀ x : ZMod q, x ≠ 0 → starRingEnd ℂ (χ x) = χ x⁻¹)
    (hsum0 : ∑ x : ZMod q, χ x = 0) (a b : ZMod q) :
    ∑ x : ZMod q, χ (x - a) * starRingEnd ℂ (χ (x - b)) =
      if a = b then (q : ℂ) - 1 else -1 := by
  split_ifs with hab
  · subst hab
    have hterm : ∀ x : ZMod q,
        χ (x - a) * starRingEnd ℂ (χ (x - a)) = if x = a then 0 else 1 := by
      intro x
      by_cases hxa : x = a
      · subst hxa; simp [h0]
      · have hne : x - a ≠ 0 := sub_ne_zero.mpr hxa
        rw [if_neg hxa, hconj (x - a) hne, ← hmul, mul_inv_cancel₀ hne, h1]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter (fun x : ZMod q => x ≠ a)).card = q - 1 := by
      rw [show Finset.univ.filter (fun x : ZMod q => x ≠ a) = Finset.univ.erase a by
        ext x; simp [and_comm]]
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, ZMod.card]
    rw [hcard, Nat.cast_sub (Fact.out : q.Prime).one_le, Nat.cast_one]
  · have hne_ba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    have hsplit :
        ∑ x : ZMod q, χ (x - a) * starRingEnd ℂ (χ (x - b)) =
        ∑ x ∈ Finset.univ.erase b, χ (1 + (b - a) * (x - b)⁻¹) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
      simp only [sub_self, h0, map_zero, mul_zero, zero_add]
      apply Finset.sum_congr rfl
      intro x hx
      have hxb : x - b ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hx)
      rw [hconj (x - b) hxb, ← hmul]
      congr 1
      field_simp [hxb]
      ring
    rw [hsplit]
    let f : ZMod q → ZMod q := fun x => 1 + (b - a) * (x - b)⁻¹
    have hbij : Finset.sum (Finset.univ.erase b) (fun x => χ (f x)) =
        Finset.sum (Finset.univ.erase (1 : ZMod q)) (fun u => χ u) := by
      apply Finset.sum_bij (fun x _ => f x)
      · intro x hx
        have hxb : x - b ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hx)
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, f]
        intro hf1
        have hzero : (b - a) * (x - b)⁻¹ = 0 := by
          have := sub_eq_zero.mpr hf1
          simpa using this
        exact mul_ne_zero hne_ba (inv_ne_zero hxb) hzero
      · intro x₁ hx₁ x₂ hx₂ heq
        have hsub : (b - a) * (x₁ - b)⁻¹ = (b - a) * (x₂ - b)⁻¹ := by
          have := congrArg (fun z => z - 1) heq
          simpa [f] using this
        have hinv : (x₁ - b)⁻¹ = (x₂ - b)⁻¹ := mul_left_cancel₀ hne_ba hsub
        have h2 : x₁ - b = x₂ - b := inv_injective hinv
        exact sub_left_inj.mp h2
      · intro u hu
        have hu1 : u - 1 ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hu)
        refine ⟨b + (b - a) * (u - 1)⁻¹, ?_, ?_⟩
        · simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          intro heq
          have hzero : (b - a) * (u - 1)⁻¹ = 0 := by
            have := sub_eq_zero.mpr heq
            simpa using this
          exact mul_ne_zero hne_ba (inv_ne_zero hu1) hzero
        · simp only [f, add_sub_cancel_left]
          field_simp [hne_ba, hu1]
          ring
      · intro _ _; rfl
    rw [hbij]
    have hsplit1 := Finset.add_sum_erase Finset.univ (fun u : ZMod q => χ u)
      (Finset.mem_univ (1 : ZMod q))
    rw [h1, hsum0] at hsplit1
    linear_combination hsplit1

lemma cubicChar_sum_norm_sq_le {q : ℕ} [Fact q.Prime] {χ : ZMod q → ℂ}
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (hmul : ∀ x y : ZMod q, χ (x * y) = χ x * χ y)
    (hconj : ∀ x : ZMod q, x ≠ 0 → starRingEnd ℂ (χ x) = χ x⁻¹)
    (hneg : ∀ x : ZMod q, χ (-x) = χ x)
    (hsum0 : ∑ x : ZMod q, χ x = 0)
    (S : Finset (Fin q)) :
    ∑ x : Fin q, ‖∑ y ∈ S, χ ((y.val : ZMod q) - (x.val : ZMod q))‖ ^ 2 ≤
      (q : ℝ) * (S.card : ℝ) := by
  have hcast_inj : ∀ a b : Fin q, (a.val : ZMod q) = (b.val : ZMod q) ↔ a = b := by
    intro a b
    constructor
    · intro h
      have hmod := congrArg ZMod.val h
      simp only [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hmod
      exact Fin.ext hmod
    · rintro rfl; rfl
  have hfin_zmod : ∀ g : ZMod q → ℂ, ∑ x : Fin q, g (x.val : ZMod q) = ∑ x : ZMod q, g x := by
    intro g
    have hq0 : 0 < q := (Fact.out : q.Prime).pos
    have : NeZero q := ⟨hq0.ne'⟩
    apply Finset.sum_bij (fun (x : Fin q) _ => (x.val : ZMod q))
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h; exact (hcast_inj a b).mp h
    · intro x _
      refine ⟨⟨x.val, ZMod.val_lt x⟩, Finset.mem_univ _, ?_⟩
      simp
    · intro _ _; rfl
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = (z * starRingEnd ℂ z).re := by
    intro z
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hcomplex :
      ∑ x : Fin q,
        (∑ y ∈ S, χ ((y.val : ZMod q) - (x.val : ZMod q))) *
        starRingEnd ℂ (∑ y ∈ S, χ ((y.val : ZMod q) - (x.val : ZMod q))) =
      (q : ℂ) * (S.card : ℂ) - ((S.card : ℂ) ^ 2) := by
    calc
      ∑ x : Fin q,
          (∑ y ∈ S, χ ((y.val : ZMod q) - (x.val : ZMod q))) *
          starRingEnd ℂ (∑ y ∈ S, χ ((y.val : ZMod q) - (x.val : ZMod q)))
        = ∑ x : Fin q, ∑ y₁ ∈ S, ∑ y₂ ∈ S,
            χ ((y₁.val : ZMod q) - (x.val : ZMod q)) *
            starRingEnd ℂ (χ ((y₂.val : ZMod q) - (x.val : ZMod q))) := by
              apply Finset.sum_congr rfl
              intro x _
              rw [map_sum, Finset.sum_mul_sum]
      _ = ∑ y₁ ∈ S, ∑ y₂ ∈ S, ∑ x : Fin q,
            χ ((x.val : ZMod q) - (y₁.val : ZMod q)) *
            starRingEnd ℂ (χ ((x.val : ZMod q) - (y₂.val : ZMod q))) := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro y₁ _
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro y₂ _
              apply Finset.sum_congr rfl
              intro x _
              have hsub1 : (y₁.val : ZMod q) - (x.val : ZMod q) =
                  -((x.val : ZMod q) - (y₁.val : ZMod q)) := by ring
              have hsub2 : (y₂.val : ZMod q) - (x.val : ZMod q) =
                  -((x.val : ZMod q) - (y₂.val : ZMod q)) := by ring
              rw [hsub1, hsub2, hneg, hneg]
      _ = ∑ y₁ ∈ S, ∑ y₂ ∈ S,
            if (y₁.val : ZMod q) = (y₂.val : ZMod q) then (q : ℂ) - 1 else -1 := by
              apply Finset.sum_congr rfl
              intro y₁ _
              apply Finset.sum_congr rfl
              intro y₂ _
              rw [hfin_zmod (fun x =>
                χ (x - (y₁.val : ZMod q)) * starRingEnd ℂ (χ (x - (y₂.val : ZMod q))))]
              exact cubicChar_sum_translate h0 h1 hmul hconj hsum0 (y₁.val : ZMod q) (y₂.val : ZMod q)
      _ = ∑ y₁ ∈ S, ∑ y₂ ∈ S, ((if y₁ = y₂ then (q : ℂ) else 0) - 1) := by
              apply Finset.sum_congr rfl
              intro y₁ _
              apply Finset.sum_congr rfl
              intro y₂ _
              simp only [hcast_inj]
              split_ifs <;> ring
      _ = (q : ℂ) * (S.card : ℂ) - ((S.card : ℂ) ^ 2) := by
              simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq]
              have hdiag : ∑ y₁ ∈ S, (if y₁ ∈ S then (q : ℂ) else 0) = (S.card : ℂ) * (q : ℂ) := by
                rw [Finset.sum_congr rfl (fun y hy => if_pos hy), Finset.sum_const, nsmul_eq_mul]
              have hones : ∑ _y₁ ∈ S, ∑ _y₂ ∈ S, (1 : ℂ) = (S.card : ℂ) ^ 2 := by
                simp [sq]
              rw [hdiag, hones]
              ring
  have hre : ∑ x : Fin q, ‖∑ y ∈ S, χ ((y.val : ZMod q) - (x.val : ZMod q))‖ ^ 2 =
      (q : ℝ) * (S.card : ℝ) - (S.card : ℝ) ^ 2 := by
    simp_rw [hnorm_sq]
    rw [← Complex.re_sum, hcomplex]
    have hcast : (q : ℂ) * (S.card : ℂ) - ((S.card : ℂ) ^ 2) =
        (((q : ℝ) * (S.card : ℝ) - (S.card : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.ofReal_re]
  rw [hre]
  nlinarith [sq_nonneg (S.card : ℝ)]

lemma cubicChar_bipartite_bound {q : ℕ} [Fact q.Prime] {χ : ZMod q → ℂ}
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (hmul : ∀ x y : ZMod q, χ (x * y) = χ x * χ y)
    (hconj : ∀ x : ZMod q, x ≠ 0 → starRingEnd ℂ (χ x) = χ x⁻¹)
    (hneg : ∀ x : ZMod q, χ (-x) = χ x)
    (hsum0 : ∑ x : ZMod q, χ x = 0)
    (A B : Finset (Fin q)) :
    ‖∑ x ∈ A, ∑ y ∈ B, χ ((y.val : ZMod q) - (x.val : ZMod q))‖ ≤
      Real.sqrt (q : ℝ) * Real.sqrt (A.card : ℝ) * Real.sqrt (B.card : ℝ) := by
  have htri : ‖∑ x ∈ A, ∑ y ∈ B, χ ((y.val : ZMod q) - (x.val : ZMod q))‖ ≤
      ∑ x ∈ A, (1 : ℝ) * ‖∑ y ∈ B, χ ((y.val : ZMod q) - (x.val : ZMod q))‖ := by
    calc
      ‖∑ x ∈ A, ∑ y ∈ B, χ ((y.val : ZMod q) - (x.val : ZMod q))‖
        ≤ ∑ x ∈ A, ‖∑ y ∈ B, χ ((y.val : ZMod q) - (x.val : ZMod q))‖ := norm_sum_le _ _
      _ = ∑ x ∈ A, (1 : ℝ) * ‖∑ y ∈ B, χ ((y.val : ZMod q) - (x.val : ZMod q))‖ := by
            simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ))
    (fun x => ‖∑ y ∈ B, χ ((y.val : ZMod q) - (x.val : ZMod q))‖)
  have hones : ∑ _x ∈ A, (1 : ℝ) ^ 2 = (A.card : ℝ) := by simp
  have hsub : ∑ x ∈ A, ‖∑ y ∈ B, χ ((y.val : ZMod q) - (x.val : ZMod q))‖ ^ 2 ≤
      ∑ x : Fin q, ‖∑ y ∈ B, χ ((y.val : ZMod q) - (x.val : ZMod q))‖ ^ 2 := by
    apply Finset.sum_le_univ_sum_of_nonneg
    intro x
    exact sq_nonneg _
  have hl2 := cubicChar_sum_norm_sq_le h0 h1 hmul hconj hneg hsum0 B
  have hsq : (∑ x ∈ A, (1 : ℝ) * ‖∑ y ∈ B, χ ((y.val : ZMod q) - (x.val : ZMod q))‖) ^ 2 ≤
      (Real.sqrt (q : ℝ) * Real.sqrt (A.card : ℝ) * Real.sqrt (B.card : ℝ)) ^ 2 := by
    have hrhs : (Real.sqrt (q : ℝ) * Real.sqrt (A.card : ℝ) * Real.sqrt (B.card : ℝ)) ^ 2 =
        (A.card : ℝ) * ((q : ℝ) * (B.card : ℝ)) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg q),
        Real.sq_sqrt (Nat.cast_nonneg A.card), Real.sq_sqrt (Nat.cast_nonneg B.card)]
      ring
    rw [hrhs]
    calc
      (∑ x ∈ A, (1 : ℝ) * ‖∑ y ∈ B, χ ((y.val : ZMod q) - (x.val : ZMod q))‖) ^ 2
        ≤ (∑ _x ∈ A, (1 : ℝ) ^ 2) *
            ∑ x ∈ A, ‖∑ y ∈ B, χ ((y.val : ZMod q) - (x.val : ZMod q))‖ ^ 2 := hcs
      _ = (A.card : ℝ) * ∑ x ∈ A, ‖∑ y ∈ B, χ ((y.val : ZMod q) - (x.val : ZMod q))‖ ^ 2 := by
            rw [hones]
      _ ≤ (A.card : ℝ) * ((q : ℝ) * (B.card : ℝ)) :=
            mul_le_mul_of_nonneg_left (hsub.trans hl2) (Nat.cast_nonneg _)
  have hle_sum : ∑ x ∈ A, (1 : ℝ) * ‖∑ y ∈ B, χ ((y.val : ZMod q) - (x.val : ZMod q))‖ ≤
      Real.sqrt (q : ℝ) * Real.sqrt (A.card : ℝ) * Real.sqrt (B.card : ℝ) := by
    have hnonneg : 0 ≤ Real.sqrt (q : ℝ) * Real.sqrt (A.card : ℝ) * Real.sqrt (B.card : ℝ) :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg ((∑ x ∈ A, (1 : ℝ) * ‖∑ y ∈ B, χ ((y.val : ZMod q) - (x.val : ZMod q))‖) -
      Real.sqrt (q : ℝ) * Real.sqrt (A.card : ℝ) * Real.sqrt (B.card : ℝ))]
  exact htri.trans hle_sum

/-!
### Section 3: Ordered triple helpers and tight-cycle-freeness of the Red-Blue 3-graph
-/

lemma triple_eq_iff {n : ℕ} {i₁ j₁ k₁ i₂ j₂ k₂ : Fin n}
    (h1 : i₁ < j₁) (h2 : j₁ < k₁) (h3 : i₂ < j₂) (h4 : j₂ < k₂) :
    ({i₁, j₁, k₁} : Finset (Fin n)) = {i₂, j₂, k₂} ↔ i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ := by
  constructor
  · intro heq
    have hi1 : i₁ ∈ ({i₂, j₂, k₂} : Finset (Fin n)) := heq ▸ by simp
    have hj1 : j₁ ∈ ({i₂, j₂, k₂} : Finset (Fin n)) := heq ▸ by simp
    have hk1 : k₁ ∈ ({i₂, j₂, k₂} : Finset (Fin n)) := heq ▸ by simp
    have hi2 : i₂ ∈ ({i₁, j₁, k₁} : Finset (Fin n)) := heq.symm ▸ by simp
    have hk2 : k₂ ∈ ({i₁, j₁, k₁} : Finset (Fin n)) := heq.symm ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi1 hj1 hk1 hi2 hk2
    have hlt1 : i₁ < k₁ := lt_trans h1 h2
    have hlt2 : i₂ < k₂ := lt_trans h3 h4
    have hle1 : i₂ ≤ i₁ := by
      rcases hi1 with rfl | rfl | rfl
      · exact le_rfl
      · exact le_of_lt h3
      · exact le_of_lt hlt2
    have hle2 : i₁ ≤ i₂ := by
      rcases hi2 with rfl | rfl | rfl
      · exact le_rfl
      · exact le_of_lt h1
      · exact le_of_lt hlt1
    have hi : i₁ = i₂ := le_antisymm hle2 hle1
    have hge1 : k₁ ≤ k₂ := by
      rcases hk1 with rfl | rfl | rfl
      · exact le_of_lt hlt2
      · exact le_of_lt h4
      · exact le_rfl
    have hge2 : k₂ ≤ k₁ := by
      rcases hk2 with rfl | rfl | rfl
      · exact le_of_lt hlt1
      · exact le_of_lt h2
      · exact le_rfl
    have hk : k₁ = k₂ := le_antisymm hge1 hge2
    have hj : j₁ = j₂ := by
      rcases hj1 with rfl | rfl | rfl
      · exact False.elim (lt_irrefl _ (hi ▸ h1))
      · rfl
      · exact False.elim (lt_irrefl _ (hk ▸ h2))
    exact ⟨hi, hj, hk⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

lemma card_triple_of_lt {n : ℕ} {i j k : Fin n} (h1 : i < j) (h2 : j < k) :
    ({i, j, k} : Finset (Fin n)).card = 3 := by
  have hij : i ≠ j := ne_of_lt h1
  have hik : i ≠ k := ne_of_lt (lt_trans h1 h2)
  have hjk : j ≠ k := ne_of_lt h2
  rw [Finset.card_insert_of_notMem (by simp [hij, hik]),
      Finset.card_insert_of_notMem (by simp [hjk]),
      Finset.card_singleton]

lemma card_ordered_triples_univ_eq_choose (K : ℕ) :
    (((Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ)).filter
      (fun t : Fin K × Fin K × Fin K => t.1 < t.2.1 ∧ t.2.1 < t.2.2)).card : ℕ) =
      K.choose 3 := by
  have hpow : (Finset.powersetCard 3 (Finset.univ : Finset (Fin K))).card = K.choose 3 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hpow]
  apply Finset.card_bij (fun t _ => ({t.1, t.2.1, t.2.2} : Finset (Fin K)))
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, Finset.subset_univ] at ht ⊢
    exact card_triple_of_lt ht.1 ht.2
  · intro t₁ ht₁ t₂ ht₂ heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at ht₁ ht₂
    have h := (triple_eq_iff ht₁.1 ht₁.2 ht₂.1 ht₂.2).mp heq
    rcases t₁ with ⟨i₁, j₁, k₁⟩
    rcases t₂ with ⟨i₂, j₂, k₂⟩
    dsimp only at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl
  · intro s hs
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
    let o : Fin 3 ≃o s := s.orderIsoOfFin hs
    let i : Fin K := (o 0).val
    let j : Fin K := (o 1).val
    let k : Fin K := (o 2).val
    have hij : i < j := o.strictMono (by decide : (0 : Fin 3) < 1)
    have hjk : j < k := o.strictMono (by decide : (1 : Fin 3) < 2)
    refine ⟨(i, j, k), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨hij, hjk⟩
    · apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact (o 0).2
        · exact (o 1).2
        · exact (o 2).2
      · rw [hs, card_triple_of_lt hij hjk]

lemma cyclicShift_add {length : ℕ} (i : Fin length) (a b : ℕ) :
    cyclicShift (cyclicShift i a) b = cyclicShift i (a + b) := by
  apply Fin.ext
  simp only [cyclicShift, Nat.mod_add_mod, Nat.add_assoc]

lemma redBlue_edge_cases {n : ℕ} (B : Fin n → Fin n → Bool)
    (hBsym : ∀ x y : Fin n, B x y = B y x) {a b c : Fin n}
    (hmem : ({a, b, c} : Finset (Fin n)) ∈
      (((Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ)).filter
        (fun t : Fin n × Fin n × Fin n =>
          t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
          B t.1 t.2.1 = false ∧ B t.1 t.2.2 = false ∧ B t.2.1 t.2.2 = true)).image
        (fun t => ({t.1, t.2.1, t.2.2} : Finset (Fin n))))) :
    (B b c = true ∧ B a b = false ∧ B a c = false ∧ a < b ∧ a < c) ∨
    (B a c = true ∧ B a b = false ∧ B b c = false ∧ b < a ∧ b < c) ∨
    (B a b = true ∧ B a c = false ∧ B b c = false ∧ c < a ∧ c < b) := by
  rcases Finset.mem_image.mp hmem with ⟨⟨x, y, z⟩, hxyz, heq⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hxyz
  rcases hxyz with ⟨hxy, hyz, hBxy, hBxz, hByz⟩
  have hxz : x < z := lt_trans hxy hyz
  have hcard : ({a, b, c} : Finset (Fin n)).card = 3 := by
    rw [← heq]
    exact card_triple_of_lt hxy hyz
  have hab : a ≠ b := by
    intro h; subst h
    have hle : ({a, a, c} : Finset (Fin n)).card ≤ 2 := by
      have : ({a, a, c} : Finset (Fin n)) = {a, c} := by ext u; simp
      rw [this]
      exact Finset.card_le_two
    omega
  have hac : a ≠ c := by
    intro h; subst h
    have hle : ({a, b, a} : Finset (Fin n)).card ≤ 2 := by
      have : ({a, b, a} : Finset (Fin n)) = {a, b} := by ext u; simp [or_comm]
      rw [this]
      exact Finset.card_le_two
    omega
  have hbc : b ≠ c := by
    intro h; subst h
    have hle : ({a, b, b} : Finset (Fin n)).card ≤ 2 := by
      have : ({a, b, b} : Finset (Fin n)) = {a, b} := by ext u; simp
      rw [this]
      exact Finset.card_le_two
    omega
  have hByx : B y x = false := (hBsym y x).trans hBxy
  have hBzx : B z x = false := (hBsym z x).trans hBxz
  have hBzy : B z y = true := (hBsym z y).trans hByz
  have ha : a ∈ ({x, y, z} : Finset (Fin n)) := heq.symm ▸ by simp
  have hb : b ∈ ({x, y, z} : Finset (Fin n)) := heq.symm ▸ by simp
  have hc : c ∈ ({x, y, z} : Finset (Fin n)) := heq.symm ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl
  all_goals first
    | exact False.elim (hab rfl)
    | exact False.elim (hac rfl)
    | exact False.elim (hbc rfl)
    | exact Or.inl ⟨hByz, hBxy, hBxz, hxy, hxz⟩
    | exact Or.inl ⟨hBzy, hBxz, hBxy, hxz, hxy⟩
    | exact Or.inr (Or.inl ⟨hByz, hByx, hBxz, hxy, hxz⟩)
    | exact Or.inr (Or.inl ⟨hBzy, hBzx, hBxy, hxz, hxy⟩)
    | exact Or.inr (Or.inr ⟨hByz, hByx, hBzx, hxy, hxz⟩)
    | exact Or.inr (Or.inr ⟨hBzy, hBzx, hByx, hxz, hxy⟩)

lemma redBlue_not_containsTightCycle {n length : ℕ} (hlen : 5 ≤ length) (hndiv : ¬ 3 ∣ length)
    (B : Fin n → Fin n → Bool) (hBsym : ∀ x y : Fin n, B x y = B y x) :
    let E : Edges n :=
      (((Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ)).filter
        (fun t : Fin n × Fin n × Fin n =>
          t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
          B t.1 t.2.1 = false ∧ B t.1 t.2.2 = false ∧ B t.2.1 t.2.2 = true)).image
        (fun t => ({t.1, t.2.1, t.2.2} : Finset (Fin n))))
    (∀ e ∈ E, e.card = 3) ∧ ¬ ContainsTightCycle E length := by
  intro E
  constructor
  · intro e he
    rcases Finset.mem_image.mp he with ⟨⟨x, y, z⟩, hxyz, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hxyz
    exact card_triple_of_lt hxyz.1 hxyz.2.1
  · rintro ⟨v, hv⟩
    let s : Fin length → Fin length := fun i => cyclicShift i 1
    have hv' : ∀ i : Fin length, ({v i, v (s i), v (s (s i))} : Finset (Fin n)) ∈ E := by
      intro i
      have h2 : s (s i) = cyclicShift i 2 := cyclicShift_add i 1 1
      rw [h2]
      exact hv i
    let isB : Fin length → Prop := fun i => B (v i) (v (s i)) = true
    have hexB : ∃ i₀ : Fin length, isB i₀ := by
      by_contra hnone
      push Not at hnone
      have hmid : ∀ i : Fin length, v (s i) < v i ∧ v (s i) < v (s (s i)) := by
        intro i
        rcases redBlue_edge_cases B hBsym (hv' i) with h1 | h2 | h3
        · exact False.elim (hnone (s i) h1.1)
        · exact ⟨h2.2.2.2.1, h2.2.2.2.2⟩
        · exact False.elim (hnone i h3.1)
      let i0 : Fin length := ⟨0, by omega⟩
      have hlt1 : v (s i0) < v (s (s i0)) := (hmid i0).2
      have hlt2 : v (s (s i0)) < v (s i0) := (hmid (s i0)).1
      exact lt_asymm hlt1 hlt2
    have hstep : ∀ i : Fin length, isB i → ¬ isB (s i) ∧ isB (s (s (s i))) := by
      intro i hi
      have hc0 : B (v (s i)) (v (s (s i))) = false ∧ v (s (s i)) < v (s i) := by
        rcases redBlue_edge_cases B hBsym (hv' i) with h1 | h2 | h3
        · simp [isB, h1.2.1] at hi
        · simp [isB, h2.2.1] at hi
        · exact ⟨h3.2.2.1, h3.2.2.2.2⟩
      have hc1 : B (v (s (s i))) (v (s (s (s i)))) = false ∧ v (s (s i)) < v (s (s (s i))) := by
        rcases redBlue_edge_cases B hBsym (hv' (s i)) with h1 | h2 | h3
        · exact False.elim (lt_asymm hc0.2 h1.2.2.2.1)
        · exact ⟨h2.2.2.1, h2.2.2.2.2⟩
        · simp [hc0.1] at h3
      have hc2 : isB (s (s (s i))) := by
        rcases redBlue_edge_cases B hBsym (hv' (s (s i))) with h1 | h2 | h3
        · exact h1.1
        · exact False.elim (lt_asymm hc1.2 h2.2.2.2.1)
        · simp [hc1.1] at h3
      exact ⟨by simp [isB, hc0.1], hc2⟩
    rcases hexB with ⟨i₀, hi₀⟩
    have hind : ∀ k : ℕ, isB (cyclicShift i₀ (3 * k)) := by
      intro k
      induction k with
      | zero =>
        have h0 : cyclicShift i₀ 0 = i₀ := by
          apply Fin.ext
          simp [cyclicShift, Nat.mod_eq_of_lt i₀.isLt]
        simpa [h0] using hi₀
      | succ k ih =>
        have h3 : cyclicShift i₀ (3 * (k + 1)) = s (s (s (cyclicShift i₀ (3 * k)))) := by
          dsimp only [s]
          rw [cyclicShift_add, cyclicShift_add, cyclicShift_add]
          rw [show 3 * (k + 1) = 3 * k + (1 + (1 + 1)) by omega]
        rw [h3]
        exact (hstep _ ih).2
    have hexk : ∃ k : ℕ, (3 * k) % length = 1 := by
      have hmod : length % 3 = 1 ∨ length % 3 = 2 := by omega
      rcases hmod with h1 | h2
      · refine ⟨(2 * length + 1) / 3, ?_⟩
        have h3k : 3 * ((2 * length + 1) / 3) = 1 + length * 2 := by omega
        rw [h3k, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      · refine ⟨(length + 1) / 3, ?_⟩
        have h3k : 3 * ((length + 1) / 3) = 1 + length * 1 := by omega
        rw [h3k, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rcases hexk with ⟨k, hk⟩
    have hshift_eq : cyclicShift i₀ (3 * k) = s i₀ := by
      apply Fin.ext
      simp only [cyclicShift, s]
      rw [Nat.add_mod, hk, Nat.mod_eq_of_lt i₀.isLt]
    have hisB_s : isB (s i₀) := hshift_eq ▸ hind k
    exact (hstep i₀ hi₀).1 hisB_s

/-!
### Section 4: Block triple counting and uniform density lower bound `4 / 27`
-/

lemma cubicChar_block_triple_count {q s : ℕ} [Fact q.Prime] {χ : ZMod q → ℂ}
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (hmul : ∀ x y : ZMod q, χ (x * y) = χ x * χ y)
    (hcases : ∀ x : ZMod q, x ≠ 0 →
      χ x = 1 ∨ χ x = ⟨-1 / 2, Real.sqrt 3 / 2⟩ ∨ χ x = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩)
    (hconj : ∀ x : ZMod q, x ≠ 0 → starRingEnd ℂ (χ x) = χ x⁻¹)
    (hneg : ∀ x : ZMod q, χ (-x) = χ x)
    (hsum0 : ∑ x : ZMod q, χ x = 0)
    (U₁ U₂ U₃ : Finset (Fin q))
    (hc1 : U₁.card = s) (hc2 : U₂.card = s) (hc3 : U₃.card = s)
    (hd12 : Disjoint U₁ U₂) (hd13 : Disjoint U₁ U₃) (hd23 : Disjoint U₂ U₃) :
    let B : Fin q → Fin q → Bool :=
      fun x y => decide (x ≠ y ∧ χ ((y.val : ZMod q) - (x.val : ZMod q)) = 1)
    (4 / 27 : ℝ) * (s : ℝ) ^ 3 - Real.sqrt (q : ℝ) * (s : ℝ) ^ 2 - (q : ℝ) * (s : ℝ) ≤
      ∑ x ∈ U₁, ∑ y ∈ U₂, ∑ z ∈ U₃,
        if B x y = false ∧ B x z = false ∧ B y z = true then (1 : ℝ) else 0 := by
  intro B
  have hne_zmod : ∀ {a b : Fin q}, a ≠ b → (b.val : ZMod q) - (a.val : ZMod q) ≠ 0 := by
    intro a b hab hzero
    have heq : (b.val : ZMod q) = (a.val : ZMod q) := sub_eq_zero.mp hzero
    have hmod := congrArg ZMod.val heq
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hmod
    exact hab (Fin.ext hmod.symm)
  have hind_B : ∀ {a b : Fin q}, a ≠ b →
      (if B a b = true then (1 : ℝ) else 0) =
        (1 / 3 : ℝ) + (2 / 3 : ℝ) * (χ ((b.val : ZMod q) - (a.val : ZMod q))).re := by
    intro a b hab
    rcases hcases _ (hne_zmod hab) with hc | hc | hc
    · have hBt : B a b = true := by simp [B, hab, hc]
      rw [if_pos hBt, hc]
      norm_num
    · have hne1 : χ ((b.val : ZMod q) - (a.val : ZMod q)) ≠ 1 := by
        intro hEq
        have hre := congrArg Complex.re (hc.symm.trans hEq)
        norm_num at hre
      have hBf : B a b = false := by simp [B, hab, hne1]
      rw [if_neg (by simp [hBf]), hc]
      norm_num
    · have hne1 : χ ((b.val : ZMod q) - (a.val : ZMod q)) ≠ 1 := by
        intro hEq
        have hre := congrArg Complex.re (hc.symm.trans hEq)
        norm_num at hre
      have hBf : B a b = false := by simp [B, hab, hne1]
      rw [if_neg (by simp [hBf]), hc]
      norm_num
  have hind_R : ∀ {a b : Fin q}, a ≠ b →
      (if B a b = false then (1 : ℝ) else 0) =
        (2 / 3 : ℝ) - (2 / 3 : ℝ) * (χ ((b.val : ZMod q) - (a.val : ZMod q))).re := by
    intro a b hab
    have hB := hind_B hab
    cases h : B a b <;> simp [h] at hB ⊢ <;> linarith
  have hblue_approx : ∀ (S T : Finset (Fin q)), Disjoint S T →
      (1 / 3 : ℝ) * (S.card : ℝ) * (T.card : ℝ) -
        (2 / 3 : ℝ) * Real.sqrt (q : ℝ) * Real.sqrt (S.card : ℝ) * Real.sqrt (T.card : ℝ) ≤
      ∑ x ∈ S, ∑ y ∈ T, if B x y = true then (1 : ℝ) else 0 := by
    intro S T hdisj
    have hsum_eq : ∑ x ∈ S, ∑ y ∈ T, (if B x y = true then (1 : ℝ) else 0) =
        (1 / 3 : ℝ) * (S.card : ℝ) * (T.card : ℝ) +
        (2 / 3 : ℝ) * (∑ x ∈ S, ∑ y ∈ T, χ ((y.val : ZMod q) - (x.val : ZMod q))).re := by
      have hrew : ∑ x ∈ S, ∑ y ∈ T, (if B x y = true then (1 : ℝ) else 0) =
          ∑ x ∈ S, ∑ y ∈ T, ((1 / 3 : ℝ) + (2 / 3 : ℝ) *
            (χ ((y.val : ZMod q) - (x.val : ZMod q))).re) := by
        apply Finset.sum_congr rfl
        intro x hx
        apply Finset.sum_congr rfl
        intro y hy
        exact hind_B (fun hxy => Finset.disjoint_left.mp hdisj hx (hxy ▸ hy))
      rw [hrew]
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
        Complex.re_sum]
      ring
    have hbound : |(∑ x ∈ S, ∑ y ∈ T, χ ((y.val : ZMod q) - (x.val : ZMod q))).re| ≤
        Real.sqrt (q : ℝ) * Real.sqrt (S.card : ℝ) * Real.sqrt (T.card : ℝ) :=
      (Complex.abs_re_le_norm _).trans (cubicChar_bipartite_bound h0 h1 hmul hconj hneg hsum0 S T)
    rw [hsum_eq]
    have hlow := (abs_le.mp hbound).1
    linarith
  let N₂ : Fin q → Finset (Fin q) := fun x => U₂.filter (fun y => B x y = false)
  let N₃ : Fin q → Finset (Fin q) := fun x => U₃.filter (fun z => B x z = false)
  have hinner : ∀ x ∈ U₁,
      (1 / 3 : ℝ) * ((N₂ x).card : ℝ) * ((N₃ x).card : ℝ) -
        (2 / 3 : ℝ) * Real.sqrt (q : ℝ) * (s : ℝ) ≤
      ∑ y ∈ U₂, ∑ z ∈ U₃,
        if B x y = false ∧ B x z = false ∧ B y z = true then (1 : ℝ) else 0 := by
    intro x _
    have hrew : ∑ y ∈ U₂, ∑ z ∈ U₃,
        (if B x y = false ∧ B x z = false ∧ B y z = true then (1 : ℝ) else 0) =
        ∑ y ∈ N₂ x, ∑ z ∈ N₃ x, if B y z = true then (1 : ℝ) else 0 := by
      simp only [N₂, N₃, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro y _
      by_cases h1 : B x y = false
      · simp only [h1, true_and, if_true]
        apply Finset.sum_congr rfl
        intro z _
        by_cases h2 : B x z = false <;> simp [h2]
      · simp [h1]
    rw [hrew]
    have hdisjN : Disjoint (N₂ x) (N₃ x) :=
      hd23.mono (Finset.filter_subset _ U₂) (Finset.filter_subset _ U₃)
    have happrox := hblue_approx (N₂ x) (N₃ x) hdisjN
    have hcN2 : ((N₂ x).card : ℝ) ≤ (s : ℝ) := by
      rw [← hc2]
      exact Nat.cast_le.mpr (Finset.card_filter_le _ _)
    have hcN3 : ((N₃ x).card : ℝ) ≤ (s : ℝ) := by
      rw [← hc3]
      exact Nat.cast_le.mpr (Finset.card_filter_le _ _)
    have hsqrt_le : Real.sqrt ((N₂ x).card : ℝ) * Real.sqrt ((N₃ x).card : ℝ) ≤ (s : ℝ) := by
      calc
        Real.sqrt ((N₂ x).card : ℝ) * Real.sqrt ((N₃ x).card : ℝ)
          ≤ Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ) :=
            mul_le_mul (Real.sqrt_le_sqrt hcN2) (Real.sqrt_le_sqrt hcN3)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = (s : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg s)
    have hq_nn : 0 ≤ Real.sqrt (q : ℝ) := Real.sqrt_nonneg _
    nlinarith
  have hsum_step :
      (1 / 3 : ℝ) * (∑ x ∈ U₁, ((N₂ x).card : ℝ) * ((N₃ x).card : ℝ)) -
        (2 / 3 : ℝ) * Real.sqrt (q : ℝ) * (s : ℝ) ^ 2 ≤
      ∑ x ∈ U₁, ∑ y ∈ U₂, ∑ z ∈ U₃,
        if B x y = false ∧ B x z = false ∧ B y z = true then (1 : ℝ) else 0 := by
    have hle := Finset.sum_le_sum hinner
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hc1] at hle
    have hmul3 : ∑ x ∈ U₁, (1 / 3 : ℝ) * ((N₂ x).card : ℝ) * ((N₃ x).card : ℝ) =
        (1 / 3 : ℝ) * ∑ x ∈ U₁, ((N₂ x).card : ℝ) * ((N₃ x).card : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _; ring
    rw [hmul3] at hle
    linarith
  let Δ₂ : Fin q → ℝ := fun x =>
    (2 / 3 : ℝ) * (∑ y ∈ U₂, χ ((y.val : ZMod q) - (x.val : ZMod q))).re
  let Δ₃ : Fin q → ℝ := fun x =>
    (2 / 3 : ℝ) * (∑ z ∈ U₃, χ ((z.val : ZMod q) - (x.val : ZMod q))).re
  have hN2_eq : ∀ x ∈ U₁, ((N₂ x).card : ℝ) = (2 / 3 : ℝ) * (s : ℝ) - Δ₂ x := by
    intro x hx
    rw [Finset.card_filter, Nat.cast_sum]
    have hrew : ∑ y ∈ U₂, ((if B x y = false then (1 : ℕ) else 0 : ℕ) : ℝ) =
        ∑ y ∈ U₂, ((2 / 3 : ℝ) - (2 / 3 : ℝ) *
          (χ ((y.val : ZMod q) - (x.val : ZMod q))).re) := by
      apply Finset.sum_congr rfl
      intro y hy
      have hne : x ≠ y := fun hxy => Finset.disjoint_left.mp hd12 hx (hxy ▸ hy)
      have hR := hind_R hne
      split_ifs at hR ⊢ <;> simpa using hR
    rw [hrew, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hc2,
      ← Finset.mul_sum, ← Complex.re_sum]
    dsimp only [Δ₂]
    ring
  have hN3_eq : ∀ x ∈ U₁, ((N₃ x).card : ℝ) = (2 / 3 : ℝ) * (s : ℝ) - Δ₃ x := by
    intro x hx
    rw [Finset.card_filter, Nat.cast_sum]
    have hrew : ∑ z ∈ U₃, ((if B x z = false then (1 : ℕ) else 0 : ℕ) : ℝ) =
        ∑ z ∈ U₃, ((2 / 3 : ℝ) - (2 / 3 : ℝ) *
          (χ ((z.val : ZMod q) - (x.val : ZMod q))).re) := by
      apply Finset.sum_congr rfl
      intro z hz
      have hne : x ≠ z := fun hxz => Finset.disjoint_left.mp hd13 hx (hxz ▸ hz)
      have hR := hind_R hne
      split_ifs at hR ⊢ <;> simpa using hR
    rw [hrew, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hc3,
      ← Finset.mul_sum, ← Complex.re_sum]
    dsimp only [Δ₃]
    ring
  have hprod_expand :
      ∑ x ∈ U₁, ((N₂ x).card : ℝ) * ((N₃ x).card : ℝ) =
      (4 / 9 : ℝ) * (s : ℝ) ^ 3 -
      (2 / 3 : ℝ) * (s : ℝ) * (∑ x ∈ U₁, Δ₂ x) -
      (2 / 3 : ℝ) * (s : ℝ) * (∑ x ∈ U₁, Δ₃ x) +
      ∑ x ∈ U₁, Δ₂ x * Δ₃ x := by
    have hpt : ∑ x ∈ U₁, ((N₂ x).card : ℝ) * ((N₃ x).card : ℝ) =
        ∑ x ∈ U₁, (((4 / 9 : ℝ) * (s : ℝ) ^ 2 - (2 / 3 : ℝ) * (s : ℝ) * Δ₂ x -
          (2 / 3 : ℝ) * (s : ℝ) * Δ₃ x) + Δ₂ x * Δ₃ x) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [hN2_eq x hx, hN3_eq x hx]
      ring
    rw [hpt]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, hc1, ← Finset.mul_sum]
    ring
  have hsum_Δ2 : |∑ x ∈ U₁, Δ₂ x| ≤ (2 / 3 : ℝ) * Real.sqrt (q : ℝ) * (s : ℝ) := by
    have heq : ∑ x ∈ U₁, Δ₂ x =
        (2 / 3 : ℝ) * (∑ x ∈ U₁, ∑ y ∈ U₂, χ ((y.val : ZMod q) - (x.val : ZMod q))).re := by
      dsimp only [Δ₂]
      rw [← Finset.mul_sum, ← Complex.re_sum]
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    have hb := (Complex.abs_re_le_norm _).trans
      (cubicChar_bipartite_bound h0 h1 hmul hconj hneg hsum0 U₁ U₂)
    rw [hc1, hc2, mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg s)] at hb
    nlinarith
  have hsum_Δ3 : |∑ x ∈ U₁, Δ₃ x| ≤ (2 / 3 : ℝ) * Real.sqrt (q : ℝ) * (s : ℝ) := by
    have heq : ∑ x ∈ U₁, Δ₃ x =
        (2 / 3 : ℝ) * (∑ x ∈ U₁, ∑ z ∈ U₃, χ ((z.val : ZMod q) - (x.val : ZMod q))).re := by
      dsimp only [Δ₃]
      rw [← Finset.mul_sum, ← Complex.re_sum]
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    have hb := (Complex.abs_re_le_norm _).trans
      (cubicChar_bipartite_bound h0 h1 hmul hconj hneg hsum0 U₁ U₃)
    rw [hc1, hc3, mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg s)] at hb
    nlinarith
  have hsq_Δ2 : ∑ x ∈ U₁, (Δ₂ x) ^ 2 ≤ (4 / 9 : ℝ) * (q : ℝ) * (s : ℝ) := by
    calc
      ∑ x ∈ U₁, (Δ₂ x) ^ 2
        ≤ ∑ x ∈ U₁, (4 / 9 : ℝ) * ‖∑ y ∈ U₂, χ ((y.val : ZMod q) - (x.val : ZMod q))‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro x _
          dsimp only [Δ₂]
          rw [mul_pow]
          have hre_sq : ((∑ y ∈ U₂, χ ((y.val : ZMod q) - (x.val : ZMod q))).re) ^ 2 ≤
              ‖∑ y ∈ U₂, χ ((y.val : ZMod q) - (x.val : ZMod q))‖ ^ 2 := by
            have h := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm
              (∑ y ∈ U₂, χ ((y.val : ZMod q) - (x.val : ZMod q)))) 2
            simpa [sq_abs] using h
          nlinarith
      _ = (4 / 9 : ℝ) * ∑ x ∈ U₁, ‖∑ y ∈ U₂, χ ((y.val : ZMod q) - (x.val : ZMod q))‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ (4 / 9 : ℝ) * ∑ x : Fin q, ‖∑ y ∈ U₂, χ ((y.val : ZMod q) - (x.val : ZMod q))‖ ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
      _ ≤ (4 / 9 : ℝ) * ((q : ℝ) * (U₂.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (cubicChar_sum_norm_sq_le h0 h1 hmul hconj hneg hsum0 U₂)
            (by norm_num)
      _ = (4 / 9 : ℝ) * (q : ℝ) * (s : ℝ) := by rw [hc2]; ring
  have hsq_Δ3 : ∑ x ∈ U₁, (Δ₃ x) ^ 2 ≤ (4 / 9 : ℝ) * (q : ℝ) * (s : ℝ) := by
    calc
      ∑ x ∈ U₁, (Δ₃ x) ^ 2
        ≤ ∑ x ∈ U₁, (4 / 9 : ℝ) * ‖∑ z ∈ U₃, χ ((z.val : ZMod q) - (x.val : ZMod q))‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro x _
          dsimp only [Δ₃]
          rw [mul_pow]
          have hre_sq : ((∑ z ∈ U₃, χ ((z.val : ZMod q) - (x.val : ZMod q))).re) ^ 2 ≤
              ‖∑ z ∈ U₃, χ ((z.val : ZMod q) - (x.val : ZMod q))‖ ^ 2 := by
            have h := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm
              (∑ z ∈ U₃, χ ((z.val : ZMod q) - (x.val : ZMod q)))) 2
            simpa [sq_abs] using h
          nlinarith
      _ = (4 / 9 : ℝ) * ∑ x ∈ U₁, ‖∑ z ∈ U₃, χ ((z.val : ZMod q) - (x.val : ZMod q))‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ (4 / 9 : ℝ) * ∑ x : Fin q, ‖∑ z ∈ U₃, χ ((z.val : ZMod q) - (x.val : ZMod q))‖ ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
      _ ≤ (4 / 9 : ℝ) * ((q : ℝ) * (U₃.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (cubicChar_sum_norm_sq_le h0 h1 hmul hconj hneg hsum0 U₃)
            (by norm_num)
      _ = (4 / 9 : ℝ) * (q : ℝ) * (s : ℝ) := by rw [hc3]; ring
  have hcross : -(4 / 9 : ℝ) * (q : ℝ) * (s : ℝ) ≤ ∑ x ∈ U₁, Δ₂ x * Δ₃ x := by
    have hpt : ∑ x ∈ U₁, (-(1 / 2 : ℝ) * (Δ₂ x) ^ 2 - (1 / 2 : ℝ) * (Δ₃ x) ^ 2) ≤
        ∑ x ∈ U₁, Δ₂ x * Δ₃ x := by
      apply Finset.sum_le_sum
      intro x _
      nlinarith [sq_nonneg (Δ₂ x + Δ₃ x)]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hpt
    linarith
  have hΔ2_up := (abs_le.mp hsum_Δ2).2
  have hΔ3_up := (abs_le.mp hsum_Δ3).2
  have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hsqrtq_nn : (0 : ℝ) ≤ Real.sqrt (q : ℝ) := Real.sqrt_nonneg _
  nlinarith [hprod_expand, hsum_step, hcross, hΔ2_up, hΔ3_up,
    mul_nonneg hs_nn hq_nn, mul_nonneg (sq_nonneg (s : ℝ)) hsqrtq_nn]

lemma cubicChar_inducedEdgeCount_ge {q K : ℕ} [Fact q.Prime] {χ : ZMod q → ℂ}
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (hmul : ∀ x y : ZMod q, χ (x * y) = χ x * χ y)
    (hcases : ∀ x : ZMod q, x ≠ 0 →
      χ x = 1 ∨ χ x = ⟨-1 / 2, Real.sqrt 3 / 2⟩ ∨ χ x = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩)
    (hconj : ∀ x : ZMod q, x ≠ 0 → starRingEnd ℂ (χ x) = χ x⁻¹)
    (hneg : ∀ x : ZMod q, χ (-x) = χ x)
    (hsum0 : ∑ x : ZMod q, χ x = 0)
    (U : Finset (Fin q)) :
    let B : Fin q → Fin q → Bool :=
      fun x y => decide (x ≠ y ∧ χ ((y.val : ZMod q) - (x.val : ZMod q)) = 1)
    let E : Edges q :=
      (((Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ)).filter
        (fun t : Fin q × Fin q × Fin q =>
          t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
          B t.1 t.2.1 = false ∧ B t.1 t.2.2 = false ∧ B t.2.1 t.2.2 = true)).image
        (fun t => ({t.1, t.2.1, t.2.2} : Finset (Fin q))))
    let s : ℕ := U.card / K
    (K.choose 3 : ℝ) *
      ((4 / 27 : ℝ) * (s : ℝ) ^ 3 - Real.sqrt (q : ℝ) * (s : ℝ) ^ 2 - (q : ℝ) * (s : ℝ)) ≤
      (inducedEdgeCount E U : ℝ) := by
  intro B E s
  let o : Fin U.card ≃o U := U.orderIsoOfFin rfl
  have hidx_lt : ∀ (b : Fin K) (r : Fin s), b.val * s + r.val < U.card := by
    intro b r
    have h1 : b.val + 1 ≤ K := b.isLt
    have h2 : (b.val + 1) * s ≤ K * s := Nat.mul_le_mul_right s h1
    have h3 : K * s ≤ U.card := Nat.mul_div_le U.card K
    have h4 : b.val * s + r.val < (b.val + 1) * s := by
      have : (b.val + 1) * s = b.val * s + s := by ring
      omega
    omega
  let blk : Fin K → Finset (Fin q) := fun b =>
    Finset.univ.image (fun r : Fin s => (o ⟨b.val * s + r.val, hidx_lt b r⟩).val)
  have hblk_sub : ∀ b : Fin K, blk b ⊆ U := by
    intro b x hx
    rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
    exact (o _).2
  have hblk_card : ∀ b : Fin K, (blk b).card = s := by
    intro b
    rw [Finset.card_image_of_injective]
    · simp
    · intro r₁ r₂ heq
      have h1 := o.injective (Subtype.ext heq)
      have h2 := congrArg Fin.val h1
      dsimp only at h2
      exact Fin.ext (Nat.add_left_cancel h2)
  have hblk_lt : ∀ {b₁ b₂ : Fin K}, b₁ < b₂ → ∀ x ∈ blk b₁, ∀ y ∈ blk b₂, x < y := by
    intro b₁ b₂ hlt x hx y hy
    rcases Finset.mem_image.mp hx with ⟨r₁, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨r₂, _, rfl⟩
    have hfin_lt : (⟨b₁.val * s + r₁.val, hidx_lt b₁ r₁⟩ : Fin U.card) <
        ⟨b₂.val * s + r₂.val, hidx_lt b₂ r₂⟩ := by
      change b₁.val * s + r₁.val < b₂.val * s + r₂.val
      have hle : (b₁.val + 1) * s ≤ b₂.val * s := Nat.mul_le_mul_right s hlt
      have h1 : b₁.val * s + r₁.val < (b₁.val + 1) * s := by
        have : (b₁.val + 1) * s = b₁.val * s + s := by ring
        omega
      omega
    exact o.strictMono hfin_lt
  have hblk_disj : ∀ {b₁ b₂ : Fin K}, b₁ ≠ b₂ → Disjoint (blk b₁) (blk b₂) := by
    intro b₁ b₂ hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact lt_irrefl x (hblk_lt hlt x hx1 x hx2)
    · exact lt_irrefl x (hblk_lt hgt x hx2 x hx1)
  let T_K : Finset (Fin K × Fin K × Fin K) :=
    (Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ)).filter (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2)
  let blockTriples : Fin K × Fin K × Fin K → Finset (Fin q × Fin q × Fin q) := fun t =>
    (blk t.1 ×ˢ (blk t.2.1 ×ˢ blk t.2.2)).filter
      (fun p => B p.1 p.2.1 = false ∧ B p.1 p.2.2 = false ∧ B p.2.1 p.2.2 = true)
  let goodTriples : Finset (Fin q × Fin q × Fin q) := T_K.biUnion blockTriples
  have hpw_disj : Set.PairwiseDisjoint (T_K : Set (Fin K × Fin K × Fin K)) blockTriples := by
    intro t₁ _ t₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    simp only [blockTriples, Finset.mem_filter, Finset.mem_product] at hp1 hp2
    have h1 : t₁.1 = t₂.1 := by
      by_contra h
      exact Finset.disjoint_left.mp (hblk_disj h) hp1.1.1 hp2.1.1
    have h2 : t₁.2.1 = t₂.2.1 := by
      by_contra h
      exact Finset.disjoint_left.mp (hblk_disj h) hp1.1.2.1 hp2.1.2.1
    have h3 : t₁.2.2 = t₂.2.2 := by
      by_contra h
      exact Finset.disjoint_left.mp (hblk_disj h) hp1.1.2.2 hp2.1.2.2
    apply hne
    rcases t₁ with ⟨a₁, b₁, c₁⟩
    rcases t₂ with ⟨a₂, b₂, c₂⟩
    dsimp only at h1 h2 h3
    subst h1; subst h2; subst h3; rfl
  have hgood_card : goodTriples.card = ∑ t ∈ T_K, (blockTriples t).card :=
    Finset.card_biUnion hpw_disj
  have hgood_le_ind : goodTriples.card ≤ inducedEdgeCount E U := by
    unfold inducedEdgeCount
    apply Finset.card_le_card_of_injOn (fun p => ({p.1, p.2.1, p.2.2} : Finset (Fin q)))
    · intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨t, ht, hpt⟩
      simp only [T_K, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at ht
      simp only [blockTriples, Finset.mem_filter, Finset.mem_product] at hpt
      have hlt1 : p.1 < p.2.1 := hblk_lt ht.1 p.1 hpt.1.1 p.2.1 hpt.1.2.1
      have hlt2 : p.2.1 < p.2.2 := hblk_lt ht.2 p.2.1 hpt.1.2.1 p.2.2 hpt.1.2.2
      simp only [Finset.mem_coe, Finset.mem_filter, E, Finset.mem_image, Finset.mem_product,
        Finset.mem_univ, true_and]
      refine ⟨⟨p, ⟨hlt1, hlt2, hpt.2⟩, rfl⟩, ?_⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hblk_sub t.1 hpt.1.1
      · exact hblk_sub t.2.1 hpt.1.2.1
      · exact hblk_sub t.2.2 hpt.1.2.2
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_biUnion.mp hp₁ with ⟨t₁, ht₁, hpt₁⟩
      rcases Finset.mem_biUnion.mp hp₂ with ⟨t₂, ht₂, hpt₂⟩
      simp only [T_K, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at ht₁ ht₂
      simp only [blockTriples, Finset.mem_filter, Finset.mem_product] at hpt₁ hpt₂
      have hlt1a : p₁.1 < p₁.2.1 := hblk_lt ht₁.1 p₁.1 hpt₁.1.1 p₁.2.1 hpt₁.1.2.1
      have hlt1b : p₁.2.1 < p₁.2.2 := hblk_lt ht₁.2 p₁.2.1 hpt₁.1.2.1 p₁.2.2 hpt₁.1.2.2
      have hlt2a : p₂.1 < p₂.2.1 := hblk_lt ht₂.1 p₂.1 hpt₂.1.1 p₂.2.1 hpt₂.1.2.1
      have hlt2b : p₂.2.1 < p₂.2.2 := hblk_lt ht₂.2 p₂.2.1 hpt₂.1.2.1 p₂.2.2 hpt₂.1.2.2
      have h := (triple_eq_iff hlt1a hlt1b hlt2a hlt2b).mp heq
      rcases p₁ with ⟨x₁, y₁, z₁⟩
      rcases p₂ with ⟨x₂, y₂, z₂⟩
      dsimp only at h
      rcases h with ⟨rfl, rfl, rfl⟩
      rfl
  have hTK_card : T_K.card = K.choose 3 := card_ordered_triples_univ_eq_choose K
  have hper_block : ∀ t ∈ T_K,
      (4 / 27 : ℝ) * (s : ℝ) ^ 3 - Real.sqrt (q : ℝ) * (s : ℝ) ^ 2 - (q : ℝ) * (s : ℝ) ≤
        ((blockTriples t).card : ℝ) := by
    intro t ht
    simp only [T_K, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at ht
    have hcard_sum : ((blockTriples t).card : ℝ) =
        ∑ x ∈ blk t.1, ∑ y ∈ blk t.2.1, ∑ z ∈ blk t.2.2,
          if B x y = false ∧ B x z = false ∧ B y z = true then (1 : ℝ) else 0 := by
      simp only [blockTriples, Finset.card_filter, Nat.cast_sum, Finset.sum_product]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      apply Finset.sum_congr rfl; intro z _
      split_ifs <;> simp
    rw [hcard_sum]
    exact cubicChar_block_triple_count h0 h1 hmul hcases hconj hneg hsum0
      (blk t.1) (blk t.2.1) (blk t.2.2) (hblk_card t.1) (hblk_card t.2.1) (hblk_card t.2.2)
      (hblk_disj (ne_of_lt ht.1))
      (hblk_disj (ne_of_lt (lt_trans ht.1 ht.2)))
      (hblk_disj (ne_of_lt ht.2))
  have hsum_le :
      (K.choose 3 : ℝ) *
        ((4 / 27 : ℝ) * (s : ℝ) ^ 3 - Real.sqrt (q : ℝ) * (s : ℝ) ^ 2 - (q : ℝ) * (s : ℝ)) ≤
      (goodTriples.card : ℝ) := by
    rw [hgood_card, Nat.cast_sum]
    have hle := Finset.sum_le_sum hper_block
    rw [Finset.sum_const, nsmul_eq_mul, hTK_card] at hle
    exact hle
  exact hsum_le.trans (Nat.cast_le.mpr hgood_le_ind)

lemma attainableDensity_zero (length : ℕ) (hlen : 5 ≤ length) :
    AttainableDensity length 0 := by
  refine ⟨le_rfl, by norm_num, ?_⟩
  intro ε _ N
  refine ⟨N, ∅, le_rfl, by simp, ?_, ?_⟩
  · rintro ⟨v, hv⟩
    have hmem := hv ⟨0, by omega⟩
    simp at hmem
  · intro U _
    simp

lemma density_algebra_bound {p ε : ℝ} {K q u : ℕ}
    (hp0 : 0 ≤ p) (hplt : p < (4 / 27 : ℝ)) (hε : 0 < ε)
    (hK3 : 3 ≤ K) (hq_pos_nat : 0 < q)
    (hK_ge : 8 / ((4 / 27 : ℝ) - p) ≤ (K : ℝ))
    (hq_ge1 : 4 * (K : ℝ) / (ε * ((4 / 27 : ℝ) - p)) ≤ (q : ℝ))
    (hq_ge2 : (16 * (K : ℝ) / (ε * ((4 / 27 : ℝ) - p))) ^ 2 ≤ (q : ℝ))
    (hu : ε * (q : ℝ) ≤ (u : ℝ)) :
    let s : ℕ := u / K
    p * (u.choose 3 : ℝ) ≤
      (K.choose 3 : ℝ) *
        ((4 / 27 : ℝ) * (s : ℝ) ^ 3 - Real.sqrt (q : ℝ) * (s : ℝ) ^ 2 - (q : ℝ) * (s : ℝ)) := by
  intro s
  set δ : ℝ := (4 / 27 : ℝ) - p
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hδ_le : δ ≤ 4 / 27 := by dsimp only [δ]; linarith
  have hK_pos : 0 < K := by omega
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos_nat
  have hu_pos : (0 : ℝ) < (u : ℝ) := lt_of_lt_of_le (mul_pos hε hq_pos) hu
  have hR_pos : 0 < 16 * (K : ℝ) / (ε * δ) := div_pos (by positivity) (mul_pos hε hδ_pos)
  have hsqrtq_ge : 16 * (K : ℝ) / (ε * δ) ≤ Real.sqrt (q : ℝ) := by
    rw [← Real.sqrt_sq hR_pos.le]
    exact Real.sqrt_le_sqrt hq_ge2
  have hchoose_u : (u.choose 3 : ℝ) ≤ (u : ℝ) ^ 3 / 6 := choose_three_le_cube_div_six u
  have hchoose_K : ((K : ℝ) - 2) ^ 3 / 6 ≤ (K.choose 3 : ℝ) :=
    cube_sub_two_div_six_le_choose_three hK3
  have hK_ratio : 1 - δ / 4 ≤ ((K : ℝ) - 2) / (K : ℝ) := by
    have h8 : 8 ≤ (K : ℝ) * δ := (div_le_iff₀ hδ_pos).mp hK_ge
    rw [le_div_iff₀ hK_real_pos]
    nlinarith only [h8, hK_real_pos, hδ_pos]
  have hKs_ge : (u : ℝ) - (K : ℝ) ≤ (K : ℝ) * (s : ℝ) := by
    have hmod := Nat.div_add_mod u K
    have hlt := Nat.mod_lt u hK_pos
    have hnat : u ≤ K * s + K := by dsimp only [s]; omega
    have hcast : (u : ℝ) ≤ (K : ℝ) * (s : ℝ) + (K : ℝ) := by exact_mod_cast hnat
    linarith only [hcast]
  have hK_le_u : (K : ℝ) ≤ (δ / 4) * (u : ℝ) := by
    have h4 : 4 * (K : ℝ) ≤ (q : ℝ) * (ε * δ) := (div_le_iff₀ (mul_pos hε hδ_pos)).mp hq_ge1
    nlinarith only [h4, hu, hδ_pos]
  have hs_ratio : 1 - δ / 4 ≤ (K : ℝ) * (s : ℝ) / (u : ℝ) := by
    rw [le_div_iff₀ hu_pos]
    nlinarith only [hKs_ge, hK_le_u]
  have hs_ge_half : (ε * (q : ℝ)) / (2 * (K : ℝ)) ≤ (s : ℝ) := by
    have hhalf : (1 / 2 : ℝ) * (u : ℝ) ≤ (K : ℝ) * (s : ℝ) := by
      nlinarith only [hKs_ge, hK_le_u, hδ_le, hu_pos]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (K : ℝ))]
    nlinarith only [hhalf, hu]
  have hs_ge_sqrt : 8 * Real.sqrt (q : ℝ) / δ ≤ (s : ℝ) := by
    have h1 : 16 * (K : ℝ) ≤ Real.sqrt (q : ℝ) * (ε * δ) :=
      (div_le_iff₀ (mul_pos hε hδ_pos)).mp hsqrtq_ge
    have hsq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) :=
      Real.mul_self_sqrt hq_pos.le
    have h2 : 8 * Real.sqrt (q : ℝ) / δ ≤ (ε * (q : ℝ)) / (2 * (K : ℝ)) := by
      rw [div_le_div_iff₀ hδ_pos (by positivity : (0 : ℝ) < 2 * (K : ℝ))]
      have hm := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (q : ℝ))
      have hml : 8 * Real.sqrt (q : ℝ) * (2 * (K : ℝ)) = Real.sqrt (q : ℝ) * (16 * (K : ℝ)) := by ring
      have hmr : Real.sqrt (q : ℝ) * (Real.sqrt (q : ℝ) * (ε * δ)) = ε * (q : ℝ) * δ := by
        rw [← mul_assoc, hsq]
        ring
      linarith only [hm, hml, hmr]
    exact h2.trans hs_ge_half
  have hs_pos : (0 : ℝ) < (s : ℝ) :=
    lt_of_lt_of_le (div_pos (mul_pos hε hq_pos) (by positivity)) hs_ge_half
  have hsqrtq_s : Real.sqrt (q : ℝ) ≤ (δ / 8) * (s : ℝ) := by
    have h8 := (div_le_iff₀ hδ_pos).mp hs_ge_sqrt
    linarith only [h8]
  have hq_s2 : (q : ℝ) ≤ (δ / 4) * (s : ℝ) ^ 2 := by
    have hsq : Real.sqrt (q : ℝ) ^ 2 ≤ ((δ / 8) * (s : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrtq_s 2
    rw [Real.sq_sqrt hq_pos.le, mul_pow] at hsq
    have hδsq : (δ / 8) ^ 2 ≤ δ / 4 := by nlinarith only [hδ_pos, hδ_le]
    exact hsq.trans (mul_le_mul_of_nonneg_right hδsq (sq_nonneg (s : ℝ)))
  have herr_bound :
      (4 / 27 - δ / 2 : ℝ) * (s : ℝ) ^ 3 ≤
      (4 / 27 : ℝ) * (s : ℝ) ^ 3 - Real.sqrt (q : ℝ) * (s : ℝ) ^ 2 - (q : ℝ) * (s : ℝ) := by
    have h1 : Real.sqrt (q : ℝ) * (s : ℝ) ^ 2 ≤ (δ / 4) * (s : ℝ) ^ 3 := by
      have hm := mul_le_mul_of_nonneg_right hsqrtq_s (sq_nonneg (s : ℝ))
      have hs3 : (δ / 8) * (s : ℝ) * (s : ℝ) ^ 2 = (δ / 8) * (s : ℝ) ^ 3 := by ring
      nlinarith only [hm, hs3, hδ_pos, pow_nonneg hs_pos.le 3]
    have h2 : (q : ℝ) * (s : ℝ) ≤ (δ / 4) * (s : ℝ) ^ 3 := by
      have hm := mul_le_mul_of_nonneg_right hq_s2 hs_pos.le
      have hs3 : (δ / 4) * (s : ℝ) ^ 2 * (s : ℝ) = (δ / 4) * (s : ℝ) ^ 3 := by ring
      linarith only [hm, hs3]
    linarith only [h1, h2]
  have hcube_ineq : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 1 - 3 * t ≤ (1 - t) ^ 3 := by
    intro t _ ht1
    have hident : (1 - t) ^ 3 - (1 - 3 * t) = t ^ 2 * (3 - t) := by ring
    have hpos : 0 ≤ t ^ 2 * (3 - t) := mul_nonneg (sq_nonneg t) (by linarith only [ht1])
    linarith only [hident, hpos]
  have hcube1 : 1 - 3 * (δ / 4) ≤ (((K : ℝ) - 2) / (K : ℝ)) ^ 3 := by
    calc
      1 - 3 * (δ / 4) ≤ (1 - δ / 4) ^ 3 :=
        hcube_ineq (δ / 4) (by linarith only [hδ_pos]) (by linarith only [hδ_le])
      _ ≤ (((K : ℝ) - 2) / (K : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by linarith only [hδ_le]) hK_ratio 3
  have hcube2 : 1 - 3 * (δ / 4) ≤ ((K : ℝ) * (s : ℝ) / (u : ℝ)) ^ 3 := by
    calc
      1 - 3 * (δ / 4) ≤ (1 - δ / 4) ^ 3 :=
        hcube_ineq (δ / 4) (by linarith only [hδ_pos]) (by linarith only [hδ_le])
      _ ≤ ((K : ℝ) * (s : ℝ) / (u : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by linarith only [hδ_le]) hs_ratio 3
  have hratio_prod :
      1 - 3 * δ / 2 ≤ (((K : ℝ) - 2) * (s : ℝ) / (u : ℝ)) ^ 3 := by
    have hprod_eq : (((K : ℝ) - 2) / (K : ℝ)) ^ 3 * ((K : ℝ) * (s : ℝ) / (u : ℝ)) ^ 3 =
        (((K : ℝ) - 2) * (s : ℝ) / (u : ℝ)) ^ 3 := by
      field_simp [hK_real_pos.ne', hu_pos.ne']
    rw [← hprod_eq]
    have hK2_nn : 0 ≤ ((K : ℝ) - 2) / (K : ℝ) := by
      have hK3r : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK3
      exact div_nonneg (by linarith only [hK3r]) hK_real_pos.le
    have hmul_le : (1 - 3 * (δ / 4)) * (1 - 3 * (δ / 4)) ≤
        (((K : ℝ) - 2) / (K : ℝ)) ^ 3 * ((K : ℝ) * (s : ℝ) / (u : ℝ)) ^ 3 :=
      mul_le_mul hcube1 hcube2 (by linarith only [hδ_le]) (pow_nonneg hK2_nn 3)
    nlinarith only [hmul_le, sq_nonneg δ]
  have hKs_cube : (1 - 3 * δ / 2) * (u : ℝ) ^ 3 ≤ ((K : ℝ) - 2) ^ 3 * (s : ℝ) ^ 3 := by
    have hdiv : (((K : ℝ) - 2) * (s : ℝ) / (u : ℝ)) ^ 3 =
        ((K : ℝ) - 2) ^ 3 * (s : ℝ) ^ 3 / (u : ℝ) ^ 3 := by
      rw [div_pow, mul_pow]
    rw [hdiv, le_div_iff₀ (pow_pos hu_pos 3)] at hratio_prod
    exact hratio_prod
  have hmain_num : p ≤ (1 - 3 * δ / 2) * (4 / 27 - δ / 2) := by
    have hp_eq : p = (4 / 27 : ℝ) - δ := by dsimp only [δ]; ring
    rw [hp_eq]
    nlinarith only [hδ_pos, sq_nonneg δ]
  have hfinal : p * ((u : ℝ) ^ 3 / 6) ≤
      (K.choose 3 : ℝ) *
        ((4 / 27 : ℝ) * (s : ℝ) ^ 3 - Real.sqrt (q : ℝ) * (s : ℝ) ^ 2 - (q : ℝ) * (s : ℝ)) := by
    have hcoeff_nn : 0 ≤ (4 / 27 - δ / 2 : ℝ) := by linarith only [hδ_le]
    calc
      p * ((u : ℝ) ^ 3 / 6)
        ≤ (1 - 3 * δ / 2) * (4 / 27 - δ / 2) * ((u : ℝ) ^ 3 / 6) :=
          mul_le_mul_of_nonneg_right hmain_num (div_nonneg (pow_nonneg hu_pos.le 3) (by norm_num))
      _ = ((1 - 3 * δ / 2) * (u : ℝ) ^ 3) / 6 * (4 / 27 - δ / 2) := by ring
      _ ≤ (((K : ℝ) - 2) ^ 3 * (s : ℝ) ^ 3) / 6 * (4 / 27 - δ / 2) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hKs_cube (by norm_num)) hcoeff_nn
      _ = (((K : ℝ) - 2) ^ 3 / 6) * ((4 / 27 - δ / 2) * (s : ℝ) ^ 3) := by ring
      _ ≤ (K.choose 3 : ℝ) * ((4 / 27 - δ / 2) * (s : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_right hchoose_K (mul_nonneg hcoeff_nn (pow_nonneg hs_pos.le 3))
      _ ≤ (K.choose 3 : ℝ) *
            ((4 / 27 : ℝ) * (s : ℝ) ^ 3 - Real.sqrt (q : ℝ) * (s : ℝ) ^ 2 - (q : ℝ) * (s : ℝ)) :=
          mul_le_mul_of_nonneg_left herr_bound (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_left hchoose_u hp0).trans hfinal

lemma attainableDensity_of_lt_four_twenty_sevenths (length : ℕ) (hlen : 5 ≤ length)
    (hndiv : ¬ 3 ∣ length) (p : ℝ) (hp0 : 0 ≤ p) (hplt : p < (4 / 27 : ℝ)) :
    AttainableDensity length p := by
  refine ⟨hp0, by linarith, ?_⟩
  intro ε hε N
  let δ : ℝ := (4 / 27 : ℝ) - p
  let K : ℕ := max 3 (Nat.ceil (8 / δ) + 1)
  have hK3 : 3 ≤ K := le_max_left _ _
  have hK_ge : 8 / δ ≤ (K : ℝ) := by
    have h1 : 8 / δ ≤ (Nat.ceil (8 / δ) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (8 / δ) ≤ K := le_trans (Nat.le_succ _) (le_max_right _ _)
    exact h1.trans (Nat.cast_le.mpr h2)
  let R : ℝ := 16 * (K : ℝ) / (ε * δ)
  let M : ℕ := max N (max (Nat.ceil (4 * (K : ℝ) / (ε * δ)) + 1) (Nat.ceil (R ^ 2) + 1))
  obtain ⟨q, hqM, hq_prime, hq3⟩ := exists_prime_mod_three_eq_one M
  have : Fact q.Prime := ⟨hq_prime⟩
  obtain ⟨χ, h0, h1, hmul, hcases, hconj, hneg, hsum0⟩ := exists_cubic_char (q := q) hq3
  let B : Fin q → Fin q → Bool :=
    fun x y => decide (x ≠ y ∧ χ ((y.val : ZMod q) - (x.val : ZMod q)) = 1)
  have hBsym : ∀ x y : Fin q, B x y = B y x := by
    intro x y
    dsimp only [B]
    have hne_iff : x ≠ y ↔ y ≠ x := ne_comm
    have hchi_eq : χ ((y.val : ZMod q) - (x.val : ZMod q)) =
        χ ((x.val : ZMod q) - (y.val : ZMod q)) := by
      have : (y.val : ZMod q) - (x.val : ZMod q) = -((x.val : ZMod q) - (y.val : ZMod q)) := by ring
      rw [this, hneg]
    simp only [hne_iff, hchi_eq]
  let E : Edges q :=
    (((Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ)).filter
      (fun t : Fin q × Fin q × Fin q =>
        t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
        B t.1 t.2.1 = false ∧ B t.1 t.2.2 = false ∧ B t.2.1 t.2.2 = true)).image
      (fun t => ({t.1, t.2.1, t.2.2} : Finset (Fin q))))
  have hRB := redBlue_not_containsTightCycle hlen hndiv B hBsym
  have hq_ge1 : 4 * (K : ℝ) / (ε * δ) ≤ (q : ℝ) := by
    have h1 : 4 * (K : ℝ) / (ε * δ) ≤ (Nat.ceil (4 * (K : ℝ) / (ε * δ)) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (4 * (K : ℝ) / (ε * δ)) ≤ q :=
      le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hqM))
    exact h1.trans (Nat.cast_le.mpr h2)
  have hq_ge2 : R ^ 2 ≤ (q : ℝ) := by
    have h1 : R ^ 2 ≤ (Nat.ceil (R ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (R ^ 2) ≤ q :=
      le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hqM))
    exact h1.trans (Nat.cast_le.mpr h2)
  refine ⟨q, E, le_trans (le_max_left _ _) hqM, hRB.1, hRB.2, ?_⟩
  intro U hU
  have halg := density_algebra_bound (p := p) (ε := ε) (K := K) (q := q) (u := U.card)
    hp0 hplt hε hK3 hq_prime.pos hK_ge hq_ge1 hq_ge2 hU
  have hind_ge := cubicChar_inducedEdgeCount_ge (q := q) (K := K)
    h0 h1 hmul hcases hconj hneg hsum0 U
  exact halg.trans hind_ge

/-!
### Section 5: Upper-bound hypotheses and main reduction
-/

/-- Upper bound for tight cycles of length divisible by 3: every attainable uniform density is at most 0. -/
def H1 : Prop :=
  ∀ length : ℕ, 5 ≤ length → 3 ∣ length → ∀ p : ℝ, AttainableDensity length p → p ≤ 0

/-- Upper bound for tight cycles of length not divisible by 3: every attainable uniform density is at most 4 / 27. -/
def H2 : Prop :=
  ∀ length : ℕ, 5 ≤ length → ¬ 3 ∣ length → ∀ p : ℝ, AttainableDensity length p → p ≤ (4 / 27 : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2112_01385.main := by
  intro h1 h2 length hlen
  by_cases hdiv : 3 ∣ length
  · rw [if_pos hdiv]
    constructor
    · intro p hp
      exact h1 length hlen hdiv p hp
    · intro b hb
      exact hb (attainableDensity_zero length hlen)
  · rw [if_neg hdiv]
    constructor
    · intro p hp
      exact h2 length hlen hdiv p hp
    · intro b hb
      by_contra hlt
      push Not at hlt
      let p : ℝ := max (0 : ℝ) ((b + (4 / 27 : ℝ)) / 2)
      have hp0 : 0 ≤ p := le_max_left _ _
      have hplt : p < (4 / 27 : ℝ) := max_lt (by norm_num) (by linarith)
      have hbp : b < p := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hle : p ≤ b := hb (attainableDensity_of_lt_four_twenty_sevenths length hlen hdiv p hp0 hplt)
      linarith

end OMA.R_arxiv_2112_01385_R1
