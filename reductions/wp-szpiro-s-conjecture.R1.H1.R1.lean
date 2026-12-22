import OMAReductions.R_wp_szpiro_s_conjecture_R1

-- Reduction wp-szpiro-s-conjecture.R1.H1.R1 of semistable Szpiro to the classical abc conjecture
-- Credit: @joshuadc11

/-!
# Reduction of the Semistable Szpiro Conjecture (`wp-szpiro-s-conjecture.R1.H1`) to `abc`

This reduction establishes the classical implication `(abc conjecture) → (semistable Szpiro)`:

* `H1` (Local multiplicative reduction implies global `c₄`/`Δ` coprimality, unconditionally provable):
  For any integral Weierstrass curve `W : WeierstrassCurve ℤ` with `W.Δ ≠ 0` that has multiplicative
  reduction over `ℤ_[p]` at every prime `p ∣ |W.Δ|`, we have `Nat.Coprime W.c₄.natAbs W.Δ.natAbs`
  (Silverman, *The Arithmetic of Elliptic Curves*, Ch. VII, Prop. 5.1(b)).
* `H2` (Classical `abc` conjecture):
  For every `ε > 0`, only finitely many pairwise coprime positive triples `(a, b, c)` with
  `a + b = c` satisfy `rad(a * b * c)^(1 + ε) < c`.

Proof of `main`:
1. Convert the finiteness formulation `H2` into the constant-multiple `abc` bound over `ℕ`, and
   by sign-symmetry into the signed integer `abc` bound for `a + b + c = 0` with `IsCoprime a b`.
2. For any `ε > 0`, set `δ = ε / (36 + 5 * ε) > 0` and apply the signed `abc` bound to the
   reduced Weierstrass syzygy `W.c_relation : W.c₄ ^ 3 - W.c₆ ^ 2 - 1728 * W.Δ = 0`, dividing by
   `g = Nat.gcd (W.c₄ ^ 3).natAbs (1728 * W.Δ).natAbs ≤ 1728` (using `H1`).
3. With `M = max (|W.c₄| ^ 3) (1728 * |W.Δ|)`, the inequalities `|W.c₄| ≤ M ^ (1 / 3)` and
   `|W.c₆| ≤ 2 ^ (1 / 2) * M ^ (1 / 2)` yield `M ^ ((1 - 5 * δ) / 6) ≤ K₀ * rad(|W.Δ|) ^ (1 + δ)`,
   hence `|W.Δ| ≤ M ≤ K * rad(|W.Δ|) ^ (6 + ε)` since `(1 + δ) * 6 / (1 - 5 * δ) = 6 + ε`.
-/

namespace OMA.R_wp_szpiro_s_conjecture_R1_H1_R1

/-- Multiplicative reduction at every bad prime implies `Nat.Coprime W.c₄.natAbs W.Δ.natAbs`. -/
def H1 : Prop :=
  ∀ W : WeierstrassCurve ℤ,
    W.Δ ≠ 0 →
    (∀ (p : ℕ) [Fact p.Prime], p ∈ W.Δ.natAbs.primeFactors →
      (W.map (algebraMap ℤ ℚ_[p])).HasMultiplicativeReduction ℤ_[p]) →
    Nat.Coprime W.c₄.natAbs W.Δ.natAbs

/-- Classical `abc` conjecture in finiteness form over pairwise coprime positive triples. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    {(a, b, c) : ℕ × ℕ × ℕ |
      0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε) < (c : ℝ)}.Finite

lemma coprime_pairwise_of_coprime {a b c : ℕ} (hab : a + b = c) (hcop : Nat.Coprime a b) :
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
  intro x hx y hy hne
  have hac : a.Coprime c := by
    rw [← hab]
    exact Nat.coprime_self_add_right.mpr hcop
  have hbc : b.Coprime c := by
    have hba : b + a = c := by omega
    rw [← hba]
    exact Nat.coprime_self_add_right.mpr hcop.symm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  all_goals
    (first
      | exact (hne rfl).elim
      | exact hcop
      | exact hcop.symm
      | exact hac
      | exact hac.symm
      | exact hbc
      | exact hbc.symm)

private lemma one_le_rad (n : ℕ) : 1 ≤ ∏ p ∈ n.primeFactors, p :=
  Finset.one_le_prod' fun _ hp => (Nat.prime_of_mem_primeFactors hp).one_le

private lemma rad_mul_le (m n : ℕ) :
    (∏ p ∈ (m * n).primeFactors, p) ≤
      (∏ p ∈ m.primeFactors, p) * (∏ p ∈ n.primeFactors, p) := by
  by_cases hm : m = 0
  · subst hm
    simpa using one_le_rad n
  · by_cases hn : n = 0
    · subst hn
      simpa using one_le_rad m
    · rw [Nat.primeFactors_mul hm hn]
      have hle :
          (∏ p ∈ m.primeFactors ∪ n.primeFactors, p) *
            (∏ p ∈ m.primeFactors ∩ n.primeFactors, p) =
            (∏ p ∈ m.primeFactors, p) * (∏ p ∈ n.primeFactors, p) :=
        Finset.prod_union_inter
      have hpos : 1 ≤ ∏ p ∈ m.primeFactors ∩ n.primeFactors, p :=
        Finset.one_le_prod' fun _ hp =>
          (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).one_le
      calc
        ∏ p ∈ m.primeFactors ∪ n.primeFactors, p
            = (∏ p ∈ m.primeFactors ∪ n.primeFactors, p) * 1 := (mul_one _).symm
        _ ≤ (∏ p ∈ m.primeFactors ∪ n.primeFactors, p) *
              (∏ p ∈ m.primeFactors ∩ n.primeFactors, p) := Nat.mul_le_mul_left _ hpos
        _ = (∏ p ∈ m.primeFactors, p) * (∏ p ∈ n.primeFactors, p) := hle

private lemma rad_le_of_dvd {m n : ℕ} (hn : n ≠ 0) (hdvd : m ∣ n) :
    (∏ p ∈ m.primeFactors, p) ≤ ∏ p ∈ n.primeFactors, p := by
  by_cases hm : m = 0
  · subst hm
    exact absurd (zero_dvd_iff.mp hdvd) hn
  · exact Finset.prod_le_prod_of_subset_of_one_le' (Nat.primeFactors_mono hdvd hn)
      (fun _ hp _ => (Nat.prime_of_mem_primeFactors hp).one_le)

private lemma nat_abc_bound_of_H2 (h2 : H2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
      (c : ℝ) ≤ C * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + δ) := by
  set S := {(a, b, c) : ℕ × ℕ × ℕ |
    0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + δ) < (c : ℝ)}
  have hfin : S.Finite := h2 δ hδ
  let M : ℕ := hfin.toFinset.sup (fun t => t.2.2)
  refine ⟨(M : ℝ) + 1, fun a b c ha hb hcop hab => ?_⟩
  have hc : 0 < c := by omega
  have hpair : ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := coprime_pairwise_of_coprime hab hcop
  have hR1 : (1 : ℝ) ≤ ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) := by
    exact_mod_cast one_le_rad (a * b * c)
  have hpow1 : (1 : ℝ) ≤ ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + δ) :=
    Real.one_le_rpow hR1 (by linarith)
  by_cases hmem : (a, b, c) ∈ S
  · have hle : c ≤ M :=
      Finset.le_sup (f := fun t : ℕ × ℕ × ℕ => t.2.2) (hfin.mem_toFinset.mpr hmem)
    have hcM : (c : ℝ) ≤ (M : ℝ) := by exact_mod_cast hle
    calc
      (c : ℝ) ≤ (M : ℝ) := hcM
      _ ≤ (M : ℝ) + 1 := by linarith
      _ = ((M : ℝ) + 1) * 1 := (mul_one _).symm
      _ ≤ ((M : ℝ) + 1) * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + δ) :=
        mul_le_mul_of_nonneg_left hpow1 (by positivity)
  · have hle : (c : ℝ) ≤ ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + δ) := by
      by_contra hlt
      push Not at hlt
      exact hmem ⟨ha, hb, hc, hpair, hab, hlt⟩
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hpow_nn : (0 : ℝ) ≤ ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + δ) := by
      linarith
    calc
      (c : ℝ) ≤ ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + δ) := hle
      _ = 1 * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + δ) := (one_mul _).symm
      _ ≤ ((M : ℝ) + 1) * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + δ) :=
        mul_le_mul_of_nonneg_right (by linarith) hpow_nn

private lemma int_abc_of_pos {δ C : ℝ}
    (hC : ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
      (c : ℝ) ≤ C * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + δ))
    {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hab : IsCoprime a b) (habc : a + b + c = 0) :
    ((max |a| (max |b| |c|) : ℤ) : ℝ) ≤
      C * ((∏ p ∈ (a * b * c).natAbs.primeFactors, p : ℕ) : ℝ) ^ (1 + δ) := by
  lift a to ℕ using ha.le
  lift b to ℕ using hb.le
  have hc : c = -((a + b : ℕ) : ℤ) := by push_cast; omega
  subst hc
  have hcop : Nat.Coprime a b := by
    simpa [Int.gcd_natCast_natCast] using Int.isCoprime_iff_gcd_eq_one.mp hab
  have key := hC a b (a + b) (by exact_mod_cast ha) (by exact_mod_cast hb) hcop rfl
  have hmax : max |(a : ℤ)| (max |(b : ℤ)| |-((a + b : ℕ) : ℤ)|) = ((a + b : ℕ) : ℤ) := by
    rw [abs_neg]
    simp only [Nat.abs_cast]
    omega
  have hnat : ((a : ℤ) * b * -((a + b : ℕ) : ℤ)).natAbs = a * b * (a + b) := by
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_neg,
      Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast]
  rw [hmax, hnat]
  exact_mod_cast key

private lemma int_abc_bound_of_H2 (h2 : H2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 → IsCoprime a b → a + b + c = 0 →
      ((max |a| (max |b| |c|) : ℤ) : ℝ) ≤
        C * ((∏ p ∈ (a * b * c).natAbs.primeFactors, p : ℕ) : ℝ) ^ (1 + δ) := by
  obtain ⟨C, hC⟩ := nat_abc_bound_of_H2 h2 hδ
  refine ⟨C, fun a b c ha hb hc hab habc => ?_⟩
  have hsym : ∀ x y z : ℤ,
      (x * y * z).natAbs = (a * b * c).natAbs →
      ((max |x| (max |y| |z|) : ℤ) : ℝ) = ((max |a| (max |b| |c|) : ℤ) : ℝ) →
      0 < x → 0 < y → IsCoprime x y → x + y + z = 0 →
      ((max |a| (max |b| |c|) : ℤ) : ℝ) ≤
        C * ((∏ p ∈ (a * b * c).natAbs.primeFactors, p : ℕ) : ℝ) ^ (1 + δ) := by
    intro x y z hnat hmax hx hy hxy hxyz
    rw [← hmax, ← hnat]
    exact int_abc_of_pos hC hx hy hxy hxyz
  have hac : IsCoprime a c := by
    have hc_eq : c = -(a + b) := by omega
    rw [hc_eq]
    exact (IsCoprime.add_mul_left_right hab 1).neg_right |> fun h' => by simpa [add_comm] using h'
  have hbc : IsCoprime b c := by
    have hc_eq : c = -(a + b) := by omega
    rw [hc_eq]
    exact (IsCoprime.add_mul_left_right hab.symm 1).neg_right |>
      fun h' => by simpa [add_comm] using h'
  rcases lt_or_gt_of_ne ha with ha_lt | ha_gt
  · rcases lt_or_gt_of_ne hb with hb_lt | hb_gt
    · exact hsym (-a) (-b) (-c)
        (by simp [Int.natAbs_mul, Int.natAbs_neg])
        (by simp) (by omega) (by omega) hab.neg_left.neg_right (by omega)
    · rcases lt_or_gt_of_ne hc with hc_lt | hc_gt
      · exact hsym (-a) (-c) (-b)
          (by simp [Int.natAbs_mul, Int.natAbs_neg]; ring)
          (by simp [max_comm]) (by omega) (by omega) hac.neg_left.neg_right (by omega)
      · exact hsym b c a
          (by simp [Int.natAbs_mul]; ring)
          (by simp [max_left_comm, max_comm]) hb_gt hc_gt hbc (by omega)
  · rcases lt_or_gt_of_ne hb with hb_lt | hb_gt
    · rcases lt_or_gt_of_ne hc with hc_lt | hc_gt
      · exact hsym (-b) (-c) (-a)
          (by simp [Int.natAbs_mul, Int.natAbs_neg]; ring)
          (by simp [max_left_comm, max_comm]) (by omega) (by omega) hbc.neg_left.neg_right (by omega)
      · exact hsym a c b
          (by simp [Int.natAbs_mul]; ring)
          (by simp [max_comm]) ha_gt hc_gt hac (by omega)
    · exact int_abc_of_pos hC ha_gt hb_gt hab habc

private lemma natAbs_cast_real (x : ℤ) : (x.natAbs : ℝ) = |(x : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

theorem main : H1 → H2 → OMA.R_wp_szpiro_s_conjecture_R1.H1 := by
  intro h1 h2 ε hε
  let δ : ℝ := ε / (36 + 5 * ε)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have h15δ : 0 < 1 - 5 * δ := by
    dsimp [δ]
    have hden : 0 < 36 + 5 * ε := by linarith
    have heq : 1 - 5 * (ε / (36 + 5 * ε)) = 36 / (36 + 5 * ε) := by
      field_simp [hden.ne']
      ring
    rw [heq]
    positivity
  obtain ⟨C₀, hC₀⟩ := int_abc_bound_of_H2 h2 hδ
  let C₁ : ℝ := max C₀ 1
  have hC₁ : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
  let K₀ : ℝ := 1728 * C₁ * (6 * (2 : ℝ) ^ (1 / 2 : ℝ)) ^ (1 + δ)
  have hK₀ : 0 < K₀ := by dsimp [K₀]; positivity
  let K : ℝ := max 1 (K₀ ^ (6 / (1 - 5 * δ)))
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨K, hK_pos, fun W hΔ h128 _ _ hsemi => ?_⟩
  have hcop : Nat.Coprime W.c₄.natAbs W.Δ.natAbs := h1 W hΔ hsemi
  have hRΔ_pos : (0 : ℝ) < ((∏ p ∈ W.Δ.natAbs.primeFactors, p : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_rad W.Δ.natAbs)
  by_cases hc4 : W.c₄ = 0
  · rw [hc4, Int.natAbs_zero, Nat.coprime_zero_left] at hcop
    omega
  · by_cases hc6 : W.c₆ = 0
    · have hrel := W.c_relation
      rw [hc6] at hrel
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hrel
      have habs : 1728 * W.Δ.natAbs = W.c₄.natAbs ^ 3 := by
        have := congrArg Int.natAbs hrel
        simpa [Int.natAbs_mul, Int.natAbs_pow] using this
      have hdvd : W.Δ.natAbs ∣ W.c₄.natAbs ^ 3 := ⟨1728, by linarith⟩
      have hcop3 : Nat.Coprime (W.c₄.natAbs ^ 3) W.Δ.natAbs := hcop.pow_left 3
      have hΔ1 : W.Δ.natAbs = 1 := by
        have hd1 : W.Δ.natAbs ∣ Nat.gcd (W.c₄.natAbs ^ 3) W.Δ.natAbs :=
          Nat.dvd_gcd hdvd (dvd_refl _)
        rw [hcop3.gcd_eq_one] at hd1
        exact Nat.dvd_one.mp hd1
      omega
    · let A : ℤ := W.c₄ ^ 3
      let B : ℤ := -(W.c₆ ^ 2)
      let C : ℤ := -(1728 * W.Δ)
      have hABC : A + B + C = 0 := by
        dsimp [A, B, C]
        linarith [W.c_relation]
      have hA0 : A ≠ 0 := pow_ne_zero 3 hc4
      have hB0 : B ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hc6)
      have hC0 : C ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by norm_num) hΔ)
      let g : ℕ := Nat.gcd A.natAbs C.natAbs
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hA0)
      have hgA : (g : ℤ) ∣ A := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
      have hgC : (g : ℤ) ∣ C := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
      have hgB : (g : ℤ) ∣ B := by
        have hBeq : B = -(A + C) := by omega
        rw [hBeq]
        exact dvd_neg.mpr (dvd_add hgA hgC)
      have hCabs : C.natAbs = 1728 * W.Δ.natAbs := by
        dsimp [C]
        rw [Int.natAbs_neg, Int.natAbs_mul]
        rfl
      have hg_le : g ≤ 1728 := by
        have hcopA : Nat.Coprime A.natAbs W.Δ.natAbs := by
          dsimp [A]
          rw [Int.natAbs_pow]
          exact hcop.pow_left 3
        have hg_eq : g = Nat.gcd A.natAbs 1728 := by
          dsimp [g]
          rw [Nat.gcd_comm, hCabs, Nat.Coprime.gcd_mul_right_cancel 1728 hcopA.symm, Nat.gcd_comm]
        rw [hg_eq]
        exact Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)
      obtain ⟨a', ha'⟩ := hgA
      obtain ⟨b', hb'⟩ := hgB
      obtain ⟨c', hc'⟩ := hgC
      have hgZ0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
      have habc' : a' + b' + c' = 0 := by
        have hzero : (g : ℤ) * (a' + b' + c') = 0 := by
          calc
            (g : ℤ) * (a' + b' + c') = A + B + C := by rw [ha', hb', hc']; ring
            _ = 0 := hABC
        exact (mul_eq_zero.mp hzero).resolve_left hgZ0
      have ha'0 : a' ≠ 0 := fun h => hA0 (by rw [ha', h, mul_zero])
      have hb'0 : b' ≠ 0 := fun h => hB0 (by rw [hb', h, mul_zero])
      have hc'0 : c' ≠ 0 := fun h => hC0 (by rw [hc', h, mul_zero])
      have hcop_ac' : IsCoprime a' c' := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        have h1 : A.natAbs = g * a'.natAbs := by rw [ha', Int.natAbs_mul, Int.natAbs_natCast]
        have h2 : C.natAbs = g * c'.natAbs := by rw [hc', Int.natAbs_mul, Int.natAbs_natCast]
        have hgcd : g = g * Nat.gcd a'.natAbs c'.natAbs := by
          calc
            g = Nat.gcd A.natAbs C.natAbs := rfl
            _ = Nat.gcd (g * a'.natAbs) (g * c'.natAbs) := by rw [h1, h2]
            _ = g * Nat.gcd a'.natAbs c'.natAbs := Nat.gcd_mul_left g _ _
        have hnat : Nat.gcd a'.natAbs c'.natAbs = 1 := by
          have hg1 : g * 1 = g * Nat.gcd a'.natAbs c'.natAbs := by simpa using hgcd
          exact (Nat.mul_left_cancel hg_pos hg1).symm
        simpa [Int.gcd] using hnat
      have hcop_ab' : IsCoprime a' b' := by
        have hb'eq : b' = -(a' + c') := by omega
        rw [hb'eq]
        exact (IsCoprime.add_mul_left_right hcop_ac' 1).neg_right |>
          fun h' => by simpa [add_comm] using h'
      have hbound' := hC₀ a' b' c' ha'0 hb'0 hc'0 hcop_ab' habc'
      have hrad_le_nat :
          (∏ p ∈ (a' * b' * c').natAbs.primeFactors, p) ≤
            6 * W.c₄.natAbs * W.c₆.natAbs * (∏ p ∈ W.Δ.natAbs.primeFactors, p) := by
        have hprod_abs : (a' * b' * c').natAbs = a'.natAbs * b'.natAbs * c'.natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_mul]
        rw [hprod_abs]
        have hdvd_prod : a'.natAbs * b'.natAbs * c'.natAbs ∣ A.natAbs * B.natAbs * C.natAbs := by
          have h1 : a'.natAbs ∣ A.natAbs :=
            ⟨g, by rw [ha', Int.natAbs_mul, Int.natAbs_natCast]; ring⟩
          have h2 : b'.natAbs ∣ B.natAbs :=
            ⟨g, by rw [hb', Int.natAbs_mul, Int.natAbs_natCast]; ring⟩
          have h3 : c'.natAbs ∣ C.natAbs :=
            ⟨g, by rw [hc', Int.natAbs_mul, Int.natAbs_natCast]; ring⟩
          exact mul_dvd_mul (mul_dvd_mul h1 h2) h3
        have hABC_ne : A.natAbs * B.natAbs * C.natAbs ≠ 0 :=
          mul_ne_zero (mul_ne_zero (Int.natAbs_ne_zero.mpr hA0) (Int.natAbs_ne_zero.mpr hB0))
            (Int.natAbs_ne_zero.mpr hC0)
        have hstep1 := rad_le_of_dvd hABC_ne hdvd_prod
        have hAabs : A.natAbs = W.c₄.natAbs ^ 3 := by dsimp [A]; rw [Int.natAbs_pow]
        have hBabs : B.natAbs = W.c₆.natAbs ^ 2 := by
          dsimp [B]
          rw [Int.natAbs_neg, Int.natAbs_pow]
        have hrad_c4 : (∏ p ∈ A.natAbs.primeFactors, p) ≤ W.c₄.natAbs := by
          rw [hAabs, Nat.primeFactors_pow _ (by decide)]
          exact Nat.le_of_dvd (Int.natAbs_pos.mpr hc4) (Nat.prod_primeFactors_dvd W.c₄.natAbs)
        have hrad_c6 : (∏ p ∈ B.natAbs.primeFactors, p) ≤ W.c₆.natAbs := by
          rw [hBabs, Nat.primeFactors_pow _ (by decide)]
          exact Nat.le_of_dvd (Int.natAbs_pos.mpr hc6) (Nat.prod_primeFactors_dvd W.c₆.natAbs)
        have hrad_1728 : (∏ p ∈ (1728 : ℕ).primeFactors, p) = 6 := by
          rw [show (1728 : ℕ) = 2 ^ 6 * 3 ^ 3 by decide,
            Nat.primeFactors_mul (by decide) (by decide),
            Nat.primeFactors_pow _ (by decide), Nat.primeFactors_pow _ (by decide),
            Nat.Prime.primeFactors (by decide), Nat.Prime.primeFactors (by decide)]
          decide
        have hrad_C :
            (∏ p ∈ C.natAbs.primeFactors, p) ≤ 6 * (∏ p ∈ W.Δ.natAbs.primeFactors, p) := by
          rw [hCabs, ← hrad_1728]
          exact rad_mul_le 1728 W.Δ.natAbs
        calc
          (∏ p ∈ (a'.natAbs * b'.natAbs * c'.natAbs).primeFactors, p)
              ≤ ∏ p ∈ (A.natAbs * B.natAbs * C.natAbs).primeFactors, p := hstep1
          _ ≤ (∏ p ∈ (A.natAbs * B.natAbs).primeFactors, p) * (∏ p ∈ C.natAbs.primeFactors, p) :=
            rad_mul_le _ _
          _ ≤ ((∏ p ∈ A.natAbs.primeFactors, p) * (∏ p ∈ B.natAbs.primeFactors, p)) *
                (∏ p ∈ C.natAbs.primeFactors, p) :=
            Nat.mul_le_mul_right _ (rad_mul_le _ _)
          _ ≤ (W.c₄.natAbs * W.c₆.natAbs) * (6 * (∏ p ∈ W.Δ.natAbs.primeFactors, p)) :=
            Nat.mul_le_mul (Nat.mul_le_mul hrad_c4 hrad_c6) hrad_C
          _ = 6 * W.c₄.natAbs * W.c₆.natAbs * (∏ p ∈ W.Δ.natAbs.primeFactors, p) := by ring
      have hrad_real :
          ((∏ p ∈ (a' * b' * c').natAbs.primeFactors, p : ℕ) : ℝ) ≤
            6 * (W.c₄.natAbs : ℝ) * (W.c₆.natAbs : ℝ) *
              ((∏ p ∈ W.Δ.natAbs.primeFactors, p : ℕ) : ℝ) := by
        exact_mod_cast hrad_le_nat
      let M : ℝ := max ((W.c₄.natAbs : ℝ) ^ 3) (1728 * (W.Δ.natAbs : ℝ))
      have hM_pos : 0 < M := by
        have hc4_pos : (0 : ℝ) < (W.c₄.natAbs : ℝ) ^ 3 :=
          pow_pos (by exact_mod_cast Int.natAbs_pos.mpr hc4) 3
        exact lt_of_lt_of_le hc4_pos (le_max_left _ _)
      have hc4_M : (W.c₄.natAbs : ℝ) ≤ M ^ (1 / 3 : ℝ) := by
        have h1 : (W.c₄.natAbs : ℝ) ^ (3 : ℝ) ≤ M := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact le_max_left _ _
        have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) h1
          (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_mul (Nat.cast_nonneg _)] at h2
        simpa using h2
      have hc6_M : (W.c₆.natAbs : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) := by
        have hrel_real :
            (W.c₆.natAbs : ℝ) ^ 2 ≤ (W.c₄.natAbs : ℝ) ^ 3 + 1728 * (W.Δ.natAbs : ℝ) := by
          have hrel := W.c_relation
          have hc6_sq : (W.c₆ : ℝ) ^ 2 = (W.c₄ : ℝ) ^ 3 - 1728 * (W.Δ : ℝ) := by
            have hcast : ((W.c₆ ^ 2 : ℤ) : ℝ) = ((W.c₄ ^ 3 - 1728 * W.Δ : ℤ) : ℝ) := by
              congr 1
              linarith
            push_cast at hcast
            exact hcast
          have h1 : (W.c₆.natAbs : ℝ) ^ 2 = |(W.c₆ : ℝ) ^ 2| := by
            rw [natAbs_cast_real, abs_pow]
          have h2 : |(W.c₄ : ℝ) ^ 3| = (W.c₄.natAbs : ℝ) ^ 3 := by
            rw [abs_pow, natAbs_cast_real]
          have h3 : |1728 * (W.Δ : ℝ)| = 1728 * (W.Δ.natAbs : ℝ) := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1728), natAbs_cast_real]
          calc
            (W.c₆.natAbs : ℝ) ^ 2 = |(W.c₄ : ℝ) ^ 3 - 1728 * (W.Δ : ℝ)| := by rw [h1, hc6_sq]
            _ ≤ |(W.c₄ : ℝ) ^ 3| + |1728 * (W.Δ : ℝ)| := abs_sub _ _
            _ = (W.c₄.natAbs : ℝ) ^ 3 + 1728 * (W.Δ.natAbs : ℝ) := by rw [h2, h3]
        have hle2M : (W.c₆.natAbs : ℝ) ^ (2 : ℝ) ≤ 2 * M := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          calc
            (W.c₆.natAbs : ℝ) ^ 2 ≤ (W.c₄.natAbs : ℝ) ^ 3 + 1728 * (W.Δ.natAbs : ℝ) := hrel_real
            _ ≤ M + M := add_le_add (le_max_left _ _) (le_max_right _ _)
            _ = 2 * M := by ring
        have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hle2M
          (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_mul (Nat.cast_nonneg _), Real.mul_rpow (by norm_num) hM_pos.le] at h2
        simpa using h2
      have hM_le_max : M ≤ 1728 * ((max |a'| (max |b'| |c'|) : ℤ) : ℝ) := by
        have hA_eq : (W.c₄.natAbs : ℝ) ^ 3 = (g : ℝ) * |(a' : ℝ)| := by
          have hA_nat : (A.natAbs : ℝ) = (g : ℝ) * (a'.natAbs : ℝ) := by
            exact_mod_cast
              (show A.natAbs = g * a'.natAbs by rw [ha', Int.natAbs_mul, Int.natAbs_natCast])
          rw [show (W.c₄.natAbs : ℝ) ^ 3 = (A.natAbs : ℝ) by
            dsimp [A]; rw [Int.natAbs_pow]; push_cast; rfl, hA_nat, natAbs_cast_real]
        have hC_eq : 1728 * (W.Δ.natAbs : ℝ) = (g : ℝ) * |(c' : ℝ)| := by
          have hC_nat : (C.natAbs : ℝ) = (g : ℝ) * (c'.natAbs : ℝ) := by
            exact_mod_cast
              (show C.natAbs = g * c'.natAbs by rw [hc', Int.natAbs_mul, Int.natAbs_natCast])
          have hCabsR : (C.natAbs : ℝ) = 1728 * (W.Δ.natAbs : ℝ) := by
            rw [hCabs]
            push_cast
            rfl
          rw [← hCabsR, hC_nat, natAbs_cast_real]
        have hgR : (g : ℝ) ≤ 1728 := by exact_mod_cast hg_le
        have hma : |(a' : ℝ)| ≤ ((max |a'| (max |b'| |c'|) : ℤ) : ℝ) := by
          rw [← Int.cast_abs]
          exact_mod_cast le_max_left |a'| (max |b'| |c'|)
        have hmc : |(c' : ℝ)| ≤ ((max |a'| (max |b'| |c'|) : ℤ) : ℝ) := by
          rw [← Int.cast_abs]
          exact_mod_cast (le_max_right |b'| |c'|).trans (le_max_right |a'| _)
        apply max_le
        · rw [hA_eq]
          exact mul_le_mul hgR hma (abs_nonneg _) (by norm_num)
        · rw [hC_eq]
          exact mul_le_mul hgR hmc (abs_nonneg _) (by norm_num)
      have hrad_M :
          ((∏ p ∈ (a' * b' * c').natAbs.primeFactors, p : ℕ) : ℝ) ≤
            (6 * (2 : ℝ) ^ (1 / 2 : ℝ)) * M ^ (5 / 6 : ℝ) *
              ((∏ p ∈ W.Δ.natAbs.primeFactors, p : ℕ) : ℝ) := by
        have hprod := mul_le_mul hc4_M hc6_M (Nat.cast_nonneg _) (by positivity)
        have hM56 :
            M ^ (1 / 3 : ℝ) * ((2 : ℝ) ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ)) =
              (2 : ℝ) ^ (1 / 2 : ℝ) * M ^ (5 / 6 : ℝ) := by
          have hadd : M ^ (1 / 3 : ℝ) * M ^ (1 / 2 : ℝ) = M ^ (5 / 6 : ℝ) := by
            rw [← Real.rpow_add hM_pos]
            norm_num
          rw [mul_left_comm, hadd]
        rw [hM56] at hprod
        calc
          ((∏ p ∈ (a' * b' * c').natAbs.primeFactors, p : ℕ) : ℝ)
              ≤ 6 * ((W.c₄.natAbs : ℝ) * (W.c₆.natAbs : ℝ)) *
                  ((∏ p ∈ W.Δ.natAbs.primeFactors, p : ℕ) : ℝ) := by
                linarith [hrad_real]
          _ ≤ 6 * ((2 : ℝ) ^ (1 / 2 : ℝ) * M ^ (5 / 6 : ℝ)) *
                ((∏ p ∈ W.Δ.natAbs.primeFactors, p : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (by norm_num)) hRΔ_pos.le
          _ = (6 * (2 : ℝ) ^ (1 / 2 : ℝ)) * M ^ (5 / 6 : ℝ) *
                ((∏ p ∈ W.Δ.natAbs.primeFactors, p : ℕ) : ℝ) := by ring
      have hM_ineq :
          M ≤ K₀ * M ^ ((5 / 6 : ℝ) * (1 + δ)) *
            ((∏ p ∈ W.Δ.natAbs.primeFactors, p : ℕ) : ℝ) ^ (1 + δ) := by
        have hr_pow :
            ((∏ p ∈ (a' * b' * c').natAbs.primeFactors, p : ℕ) : ℝ) ^ (1 + δ) ≤
              (6 * (2 : ℝ) ^ (1 / 2 : ℝ)) ^ (1 + δ) * M ^ ((5 / 6 : ℝ) * (1 + δ)) *
                ((∏ p ∈ W.Δ.natAbs.primeFactors, p : ℕ) : ℝ) ^ (1 + δ) := by
          have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_M (by linarith : 0 ≤ 1 + δ)
          rw [Real.mul_rpow (by positivity) hRΔ_pos.le,
            Real.mul_rpow (by positivity) (Real.rpow_nonneg hM_pos.le _),
            ← Real.rpow_mul hM_pos.le] at h1
          exact h1
        have hC₀_le : C₀ ≤ C₁ := le_max_left C₀ 1
        calc
          M ≤ 1728 * ((max |a'| (max |b'| |c'|) : ℤ) : ℝ) := hM_le_max
          _ ≤ 1728 * (C₀ * ((∏ p ∈ (a' * b' * c').natAbs.primeFactors, p : ℕ) : ℝ) ^ (1 + δ)) :=
            mul_le_mul_of_nonneg_left hbound' (by norm_num)
          _ ≤ 1728 * (C₁ * ((∏ p ∈ (a' * b' * c').natAbs.primeFactors, p : ℕ) : ℝ) ^ (1 + δ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hC₀_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
              (by norm_num)
          _ ≤ 1728 * (C₁ * ((6 * (2 : ℝ) ^ (1 / 2 : ℝ)) ^ (1 + δ) * M ^ ((5 / 6 : ℝ) * (1 + δ)) *
                ((∏ p ∈ W.Δ.natAbs.primeFactors, p : ℕ) : ℝ) ^ (1 + δ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr_pow hC₁.le) (by norm_num)
          _ = K₀ * M ^ ((5 / 6 : ℝ) * (1 + δ)) *
                ((∏ p ∈ W.Δ.natAbs.primeFactors, p : ℕ) : ℝ) ^ (1 + δ) := by
            dsimp [K₀]
            ring
      have hM_div :
          M ^ ((1 - 5 * δ) / 6) ≤ K₀ * ((∏ p ∈ W.Δ.natAbs.primeFactors, p : ℕ) : ℝ) ^ (1 + δ) := by
        have hsplit : M = M ^ ((1 - 5 * δ) / 6) * M ^ ((5 / 6 : ℝ) * (1 + δ)) := by
          rw [← Real.rpow_add hM_pos]
          have hexp : (1 - 5 * δ) / 6 + 5 / 6 * (1 + δ) = 1 := by ring
          rw [hexp, Real.rpow_one]
        have hpos_pow : 0 < M ^ ((5 / 6 : ℝ) * (1 + δ)) := Real.rpow_pos_of_pos hM_pos _
        have hmul :
            M ^ ((1 - 5 * δ) / 6) * M ^ ((5 / 6 : ℝ) * (1 + δ)) ≤
              (K₀ * ((∏ p ∈ W.Δ.natAbs.primeFactors, p : ℕ) : ℝ) ^ (1 + δ)) *
                M ^ ((5 / 6 : ℝ) * (1 + δ)) := by
          rw [← hsplit]
          linarith [hM_ineq]
        exact le_of_mul_le_mul_right hmul hpos_pow
      have hM_final :
          M ≤ K₀ ^ (6 / (1 - 5 * δ)) *
            ((∏ p ∈ W.Δ.natAbs.primeFactors, p : ℕ) : ℝ) ^ (6 + ε) := by
        have hexp_pos : 0 ≤ 6 / (1 - 5 * δ) := by positivity
        have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hM_pos.le _) hM_div hexp_pos
        rw [← Real.rpow_mul hM_pos.le, Real.mul_rpow hK₀.le (Real.rpow_nonneg hRΔ_pos.le _),
          ← Real.rpow_mul hRΔ_pos.le] at h1
        have hleft : (1 - 5 * δ) / 6 * (6 / (1 - 5 * δ)) = 1 := by
          field_simp [h15δ.ne']
        have hright : (1 + δ) * (6 / (1 - 5 * δ)) = 6 + ε := by
          dsimp [δ]
          have hden : 36 + 5 * ε ≠ 0 := by linarith
          field_simp [hden]
          ring
        rw [hleft, Real.rpow_one, hright] at h1
        exact h1
      have hΔ_le_M : (W.Δ.natAbs : ℝ) ≤ M := by
        have h1 : (W.Δ.natAbs : ℝ) ≤ 1728 * (W.Δ.natAbs : ℝ) := by
          linarith [Nat.cast_nonneg (α := ℝ) W.Δ.natAbs]
        exact h1.trans (le_max_right _ _)
      calc
        (W.Δ.natAbs : ℝ) ≤ M := hΔ_le_M
        _ ≤ K₀ ^ (6 / (1 - 5 * δ)) *
              ((∏ p ∈ W.Δ.natAbs.primeFactors, p : ℕ) : ℝ) ^ (6 + ε) := hM_final
        _ ≤ K * ((∏ p ∈ W.Δ.natAbs.primeFactors, p : ℕ) : ℝ) ^ (6 + ε) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hRΔ_pos.le _)

end OMA.R_wp_szpiro_s_conjecture_R1_H1_R1
