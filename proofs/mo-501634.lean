import OMAStatements.S_mo_501634

open OMA.S_mo_501634
open scoped PowerSeries.WithPiTopology commutatorElement

namespace OMA.P_mo_501634

abbrev SL2 (p : ℕ) := Matrix.SpecialLinearGroup (Fin 2) (PowerSeries (ZMod p))

noncomputable def evenSubring (p : ℕ) : Subring (PowerSeries (ZMod p)) where
  carrier := {f | ∀ k : ℕ, PowerSeries.coeff (2 * k + 1) f = 0}
  mul_mem' {f g} hf hg k := by
    rw [PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rcases Nat.even_or_odd x.1 with ⟨a, ha⟩ | ⟨a, ha⟩
    · have hodd : x.2 = 2 * (k - a) + 1 := by omega
      rw [hodd, hg, mul_zero]
    · rw [ha, hf, zero_mul]
  one_mem' k := by
    rw [PowerSeries.coeff_one]
    simp
  add_mem' {f g} hf hg k := by
    rw [map_add, hf, hg, add_zero]
  zero_mem' k := by
    rw [map_zero]
  neg_mem' {f} hf k := by
    rw [map_neg, hf, neg_zero]

noncomputable def evenSL2 (p : ℕ) : Subgroup (SL2 p) :=
  (Matrix.SpecialLinearGroup.map (evenSubring p).subtype).range

noncomputable def targetG (p : ℕ) [Fact p.Prime] : Subgroup (SL2 p) :=
  Gamma1 p ⊓ evenSL2 p

lemma mem_Gamma1_iff (p : ℕ) [Fact p.Prime] (A : SL2 p) :
    A ∈ Gamma1 p ↔
      ∀ i j : Fin 2, PowerSeries.coeff 0 (A.1 i j) = (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) i j := by
  change Matrix.SpecialLinearGroup.map (PowerSeries.constantCoeff (R := ZMod p)) A = 1 ↔ _
  rw [Matrix.SpecialLinearGroup.ext_iff]
  constructor
  · intro h i j
    have hij := h i j
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hij
  · intro h i j
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h i j

lemma mem_evenSL2_iff (p : ℕ) (A : SL2 p) :
    A ∈ evenSL2 p ↔ ∀ i j : Fin 2, ∀ k : ℕ, PowerSeries.coeff (2 * k + 1) (A.1 i j) = 0 := by
  constructor
  · rintro ⟨B, rfl⟩ i j k
    exact (B.1 i j).2 k
  · intro h
    let M : Matrix (Fin 2) (Fin 2) (evenSubring p) := fun i j => ⟨A.1 i j, h i j⟩
    have hdet : M.det = 1 := by
      apply Subtype.ext
      have hA := A.2
      rw [Matrix.det_fin_two] at hA ⊢
      exact hA
    refine ⟨⟨M, hdet⟩, ?_⟩
    apply Subtype.ext
    ext i j
    rfl

lemma isClosed_targetG (p : ℕ) [Fact p.Prime] :
    IsClosed (targetG p : Set (SL2 p)) := by
  have hcont : ∀ (i j : Fin 2) (d : ℕ),
      Continuous (fun A : SL2 p => PowerSeries.coeff d (A.1 i j)) := fun i j d =>
    (PowerSeries.WithPiTopology.continuous_coeff (ZMod p) d).comp
      ((continuous_apply (A := fun _ : Fin 2 => PowerSeries (ZMod p)) j).comp
        ((continuous_apply (A := fun _ : Fin 2 => Fin 2 → PowerSeries (ZMod p)) i).comp
          continuous_subtype_val))
  have hGamma : IsClosed (Gamma1 p : Set (SL2 p)) := by
    have hset : (Gamma1 p : Set (SL2 p)) =
        ⋂ i : Fin 2, ⋂ j : Fin 2,
          (fun A : SL2 p => PowerSeries.coeff 0 (A.1 i j)) ⁻¹'
            {(1 : Matrix (Fin 2) (Fin 2) (ZMod p)) i j} := by
      ext A
      simp only [SetLike.mem_coe, mem_Gamma1_iff, Set.mem_iInter, Set.mem_preimage,
        Set.mem_singleton_iff]
    rw [hset]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_singleton.preimage (hcont i j 0)
  have hEven : IsClosed (evenSL2 p : Set (SL2 p)) := by
    have hset : (evenSL2 p : Set (SL2 p)) =
        ⋂ i : Fin 2, ⋂ j : Fin 2, ⋂ k : ℕ,
          (fun A : SL2 p => PowerSeries.coeff (2 * k + 1) (A.1 i j)) ⁻¹' {0} := by
      ext A
      simp [mem_evenSL2_iff]
    rw [hset]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k =>
      isClosed_singleton.preimage (hcont i j (2 * k + 1))
  exact hGamma.inter hEven

lemma coeff_pow_eq_zero_of_lt (p : ℕ) (A : Matrix (Fin 2) (Fin 2) (PowerSeries (ZMod p)))
    (hA : ∀ i j : Fin 2, PowerSeries.coeff 0 (A i j) = 0) :
    ∀ m : ℕ, ∀ i j : Fin 2, ∀ d < m, PowerSeries.coeff d ((A ^ m) i j) = 0 := by
  intro m
  induction m with
  | zero =>
    intro i j d hd
    omega
  | succ m ih =>
    intro i j d hd
    rw [pow_succ, Matrix.mul_apply, map_sum]
    apply Finset.sum_eq_zero
    intro l _
    rw [PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases hx2 : x.2 = 0
    · rw [hx2, hA l j, mul_zero]
    · have hx1 : x.1 < m := by omega
      rw [ih i l x.1 hx1, zero_mul]

lemma charP_matrix_powerSeries (p : ℕ) :
    CharP (Matrix (Fin 2) (Fin 2) (PowerSeries (ZMod p))) p := by
  constructor
  intro n
  constructor
  · intro h
    have h00 : PowerSeries.coeff 0 (((n : Matrix (Fin 2) (Fin 2) (PowerSeries (ZMod p)))) 0 0) = 0 := by
      rw [h]
      simp
    have hcast : PowerSeries.coeff 0 (((n : Matrix (Fin 2) (Fin 2) (PowerSeries (ZMod p)))) 0 0) = (n : ZMod p) := by
      simp [Matrix.natCast_apply]
    rw [hcast] at h00
    exact (ZMod.natCast_eq_zero_iff n p).mp h00
  · intro h
    have h0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr h
    apply Matrix.ext
    intro i j
    rw [Matrix.natCast_apply]
    split_ifs
    · rw [← map_natCast PowerSeries.C, h0, map_zero, Matrix.zero_apply]
    · simp [Matrix.zero_apply]

lemma isPGroup_quotient (p : ℕ) [Fact p.Prime]
    (N : Subgroup (targetG p)) [N.Normal] (hN : IsOpen (N : Set (targetG p))) :
    IsPGroup p (targetG p ⧸ N) := by
  haveI : CharP (Matrix (Fin 2) (Fin 2) (PowerSeries (ZMod p))) p := charP_matrix_powerSeries p
  intro q
  refine QuotientGroup.induction_on q fun g => ?_
  let A : Matrix (Fin 2) (Fin 2) (PowerSeries (ZMod p)) := g.1.1 - 1
  have hA0 : ∀ i j : Fin 2, PowerSeries.coeff 0 (A i j) = 0 := by
    intro i j
    have hg : g.1 ∈ Gamma1 p := g.2.1
    rw [mem_Gamma1_iff] at hg
    simp only [A, Matrix.sub_apply, map_sub]
    rw [hg i j]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  have hpow : ∀ k : ℕ, (g ^ p ^ k).1.1 = 1 + A ^ p ^ k := by
    intro k
    have h1 : (g ^ p ^ k).1.1 = g.1.1 ^ p ^ k := by
      rw [Subgroup.coe_pow, Matrix.SpecialLinearGroup.coe_pow]
    rw [h1]
    have hgA : g.1.1 = 1 + A := by simp [A]
    rw [hgA, add_pow_char_pow_of_commute _ _ (Commute.one_left A), one_pow]
  have htend : Filter.Tendsto (fun k : ℕ => g ^ p ^ k) Filter.atTop (nhds (1 : targetG p)) := by
    refine tendsto_subtype_rng.mpr ?_
    refine tendsto_subtype_rng.mpr ?_
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
    intro d
    refine tendsto_atTop_of_eventually_const (i₀ := d) fun k hk => ?_
    have hlt : d < p ^ k := lt_of_le_of_lt hk (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
    change PowerSeries.coeff d ((g ^ p ^ k).1.1 i j) =
      PowerSeries.coeff d ((1 : Matrix (Fin 2) (Fin 2) (PowerSeries (ZMod p))) i j)
    rw [hpow k, Matrix.add_apply, map_add, coeff_pow_eq_zero_of_lt p A hA0 (p ^ k) i j d hlt,
      add_zero]
  have hev : ∀ᶠ k in Filter.atTop, g ^ p ^ k ∈ (N : Set (targetG p)) :=
    htend.eventually (hN.mem_nhds N.one_mem)
  rcases hev.exists with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  exact hk

def HasLeadingTerm {p : ℕ} (k : ℕ) (A : SL2 p) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  (∀ i j : Fin 2, ∀ d < k,
    PowerSeries.coeff d (A.1 i j) =
      PowerSeries.coeff d ((1 : Matrix (Fin 2) (Fin 2) (PowerSeries (ZMod p))) i j)) ∧
  (∀ i j : Fin 2, PowerSeries.coeff k (A.1 i j) = X i j)

lemma coeff_one_matrix {p : ℕ} (i j : Fin 2) (d : ℕ) :
    PowerSeries.coeff d ((1 : Matrix (Fin 2) (Fin 2) (PowerSeries (ZMod p))) i j) =
      if d = 0 then (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) i j else 0 := by
  by_cases hij : i = j
  · subst hij
    simp [Matrix.one_apply, PowerSeries.coeff_one]
  · simp [Matrix.one_apply, hij]

lemma hasLeadingTerm_commutator {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : 0 < k)
    {A B : SL2 p} {X Y : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hA : HasLeadingTerm k A X) (hB : HasLeadingTerm k B Y) :
    HasLeadingTerm (2 * k) ⁅A, B⁆ (X * Y - Y * X) := by
  have hA0 : ∀ i j : Fin 2, PowerSeries.coeff 0 (A.1 i j) = (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) i j := by
    intro i j
    rw [hA.1 i j 0 hk, coeff_one_matrix]
    simp
  have hB0 : ∀ i j : Fin 2, PowerSeries.coeff 0 (B.1 i j) = (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) i j := by
    intro i j
    rw [hB.1 i j 0 hk, coeff_one_matrix]
    simp
  have hAG : A ∈ Gamma1 p := (mem_Gamma1_iff p A).mpr hA0
  have hBG : B ∈ Gamma1 p := (mem_Gamma1_iff p B).mpr hB0
  have hCG : A⁻¹ * B⁻¹ ∈ Gamma1 p := (Gamma1 p).mul_mem ((Gamma1 p).inv_mem hAG) ((Gamma1 p).inv_mem hBG)
  have hC0 : ∀ i j : Fin 2, PowerSeries.coeff 0 ((A⁻¹ * B⁻¹).1 i j) =
      (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) i j := (mem_Gamma1_iff p (A⁻¹ * B⁻¹)).mp hCG
  let D : Matrix (Fin 2) (Fin 2) (PowerSeries (ZMod p)) := A.1 * B.1 - B.1 * A.1
  let C : Matrix (Fin 2) (Fin 2) (PowerSeries (ZMod p)) := (A⁻¹ * B⁻¹).1
  have hcomm_eq : (⁅A, B⁆ : SL2 p).1 = 1 + D * C := by
    have hAB : (⁅A, B⁆ : SL2 p).1 = A.1 * B.1 * C := by
      change (A * B * A⁻¹ * B⁻¹).1 = A.1 * B.1 * (A⁻¹ * B⁻¹).1
      simp only [Matrix.SpecialLinearGroup.coe_mul, mul_assoc]
    have hBA : B.1 * A.1 * C = 1 := by
      have h1 : B.1 * A.1 * (A⁻¹ * B⁻¹).1 = (B * A * (A⁻¹ * B⁻¹)).1 := by
        simp only [Matrix.SpecialLinearGroup.coe_mul, mul_assoc]
      rw [h1]
      have h2 : B * A * (A⁻¹ * B⁻¹) = 1 := by group
      rw [h2, Matrix.SpecialLinearGroup.coe_one]
    rw [hAB]
    simp only [D, sub_mul, hBA, add_sub_cancel]
  have hmul_lt : ∀ (P Q : SL2 p),
      (∀ i j, PowerSeries.coeff 0 (P.1 i j) = (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) i j) →
      (∀ i j, PowerSeries.coeff 0 (Q.1 i j) = (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) i j) →
      (∀ i j d, 0 < d → d < k → PowerSeries.coeff d (P.1 i j) = 0) →
      (∀ i j d, 0 < d → d < k → PowerSeries.coeff d (Q.1 i j) = 0) →
      ∀ i j d, 0 < d → d < 2 * k →
        PowerSeries.coeff d ((P.1 * Q.1) i j) =
          PowerSeries.coeff d (Q.1 i j) + PowerSeries.coeff d (P.1 i j) := by
    intro P Q hP0 hQ0 hPmid hQmid i j d hd0 hdk
    rw [Matrix.mul_apply, map_sum]
    have hterm : ∀ l : Fin 2,
        PowerSeries.coeff d (P.1 i l * Q.1 l j) =
          PowerSeries.coeff 0 (P.1 i l) * PowerSeries.coeff d (Q.1 l j) +
          PowerSeries.coeff d (P.1 i l) * PowerSeries.coeff 0 (Q.1 l j) := by
      intro l
      rw [PowerSeries.coeff_mul]
      have hne : (0, d) ≠ (d, 0) := by
        intro h
        have := congrArg Prod.fst h
        omega
      have hsub : ({(0, d), (d, 0)} : Finset (ℕ × ℕ)) ⊆ Finset.HasAntidiagonal.antidiagonal d := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [Finset.HasAntidiagonal.mem_antidiagonal]
      rw [← Finset.sum_subset hsub]
      · simp [hne]
      · intro x hx hnot
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hx1 : 0 < x.1 := by
          by_contra h
          have hx10 : x.1 = 0 := by omega
          have hx2d : x.2 = d := by omega
          exact hnot.1 (Prod.ext hx10 hx2d)
        have hx2 : 0 < x.2 := by
          by_contra h
          have hx20 : x.2 = 0 := by omega
          have hx1d : x.1 = d := by omega
          exact hnot.2 (Prod.ext hx1d hx20)
        by_cases h1 : x.1 < k
        · rw [hPmid i l x.1 hx1 h1, zero_mul]
        · have h2 : x.2 < k := by omega
          rw [hQmid l j x.2 hx2 h2, mul_zero]
    simp_rw [hterm, Finset.sum_add_distrib, hP0, hQ0]
    simp [Matrix.one_apply]
  have hAmid : ∀ i j d, 0 < d → d < k → PowerSeries.coeff d (A.1 i j) = 0 := by
    intro i j d hd0 hdk
    rw [hA.1 i j d hdk, coeff_one_matrix]
    simp [Nat.ne_of_gt hd0]
  have hBmid : ∀ i j d, 0 < d → d < k → PowerSeries.coeff d (B.1 i j) = 0 := by
    intro i j d hd0 hdk
    rw [hB.1 i j d hdk, coeff_one_matrix]
    simp [Nat.ne_of_gt hd0]
  have hD_lt : ∀ i j : Fin 2, ∀ d < 2 * k, PowerSeries.coeff d (D i j) = 0 := by
    intro i j d hd
    simp only [D, Matrix.sub_apply, map_sub]
    by_cases hd0 : d = 0
    · subst hd0
      rw [Matrix.mul_apply, Matrix.mul_apply, map_sum, map_sum]
      simp [PowerSeries.coeff_mul, hA0, hB0, Matrix.one_apply]
    · have hpos : 0 < d := Nat.pos_of_ne_zero hd0
      rw [hmul_lt A B hA0 hB0 hAmid hBmid i j d hpos hd,
        hmul_lt B A hB0 hA0 hBmid hAmid i j d hpos hd, add_comm, sub_self]
  have hmul_2k : ∀ (P Q : SL2 p) (U V : Matrix (Fin 2) (Fin 2) (ZMod p)),
      (∀ i j, PowerSeries.coeff 0 (P.1 i j) = (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) i j) →
      (∀ i j, PowerSeries.coeff 0 (Q.1 i j) = (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) i j) →
      (∀ i j d, 0 < d → d < k → PowerSeries.coeff d (P.1 i j) = 0) →
      (∀ i j d, 0 < d → d < k → PowerSeries.coeff d (Q.1 i j) = 0) →
      (∀ i j, PowerSeries.coeff k (P.1 i j) = U i j) →
      (∀ i j, PowerSeries.coeff k (Q.1 i j) = V i j) →
      ∀ i j, PowerSeries.coeff (2 * k) ((P.1 * Q.1) i j) =
        PowerSeries.coeff (2 * k) (Q.1 i j) + PowerSeries.coeff (2 * k) (P.1 i j) + (U * V) i j := by
    intro P Q U V hP0 hQ0 hPmid hQmid hPU hQV i j
    rw [Matrix.mul_apply, map_sum]
    have hterm : ∀ l : Fin 2,
        PowerSeries.coeff (2 * k) (P.1 i l * Q.1 l j) =
          PowerSeries.coeff 0 (P.1 i l) * PowerSeries.coeff (2 * k) (Q.1 l j) +
          PowerSeries.coeff (2 * k) (P.1 i l) * PowerSeries.coeff 0 (Q.1 l j) +
          U i l * V l j := by
      intro l
      rw [PowerSeries.coeff_mul]
      have hne1 : (0, 2 * k) ≠ (2 * k, 0) := by
        intro h; have := congrArg Prod.fst h; omega
      have hne2 : (0, 2 * k) ≠ (k, k) := by
        intro h; have := congrArg Prod.fst h; omega
      have hne3 : (2 * k, 0) ≠ (k, k) := by
        intro h; have := congrArg Prod.fst h; omega
      have hsub : ({(0, 2 * k), (2 * k, 0), (k, k)} : Finset (ℕ × ℕ)) ⊆
          Finset.HasAntidiagonal.antidiagonal (2 * k) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · simp [Finset.HasAntidiagonal.mem_antidiagonal]
        · simp [Finset.HasAntidiagonal.mem_antidiagonal]
        · rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
      rw [← Finset.sum_subset hsub]
      · simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hne1, hne2, hne3,
          or_self, not_false_eq_true, Finset.sum_singleton, hPU, hQV]
        ring
      · intro x hx hnot
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hx1 : 0 < x.1 := by
          by_contra h
          have hx10 : x.1 = 0 := by omega
          have hx2d : x.2 = 2 * k := by omega
          exact hnot.1 (Prod.ext hx10 hx2d)
        have hx2 : 0 < x.2 := by
          by_contra h
          have hx20 : x.2 = 0 := by omega
          have hx1d : x.1 = 2 * k := by omega
          exact hnot.2.1 (Prod.ext hx1d hx20)
        by_cases h1 : x.1 < k
        · rw [hPmid i l x.1 hx1 h1, zero_mul]
        · by_cases h1eq : x.1 = k
          · have h2eq : x.2 = k := by omega
            exact absurd (Prod.ext h1eq h2eq) hnot.2.2
          · have h2 : x.2 < k := by omega
            rw [hQmid l j x.2 hx2 h2, mul_zero]
    simp_rw [hterm, Finset.sum_add_distrib, hP0, hQ0]
    simp [Matrix.one_apply, Matrix.mul_apply]
  have hD_2k : ∀ i j : Fin 2, PowerSeries.coeff (2 * k) (D i j) = (X * Y - Y * X) i j := by
    intro i j
    simp only [D, Matrix.sub_apply, map_sub]
    rw [hmul_2k A B X Y hA0 hB0 hAmid hBmid hA.2 hB.2 i j,
      hmul_2k B A Y X hB0 hA0 hBmid hAmid hB.2 hA.2 i j]
    ring
  have hDC_lt : ∀ i j : Fin 2, ∀ d < 2 * k, PowerSeries.coeff d ((D * C) i j) = 0 := by
    intro i j d hd
    rw [Matrix.mul_apply, map_sum]
    apply Finset.sum_eq_zero
    intro l _
    rw [PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hx1 : x.1 < 2 * k := by omega
    rw [hD_lt i l x.1 hx1, zero_mul]
  have hDC_2k : ∀ i j : Fin 2, PowerSeries.coeff (2 * k) ((D * C) i j) = (X * Y - Y * X) i j := by
    intro i j
    rw [Matrix.mul_apply, map_sum]
    have hterm : ∀ l : Fin 2,
        PowerSeries.coeff (2 * k) (D i l * C l j) =
          PowerSeries.coeff (2 * k) (D i l) * PowerSeries.coeff 0 (C l j) := by
      intro l
      rw [PowerSeries.coeff_mul]
      rw [Finset.sum_eq_single (2 * k, 0)]
      · intro x hx hnot
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        have hx1 : x.1 < 2 * k := by
          by_contra h
          have hx1eq : x.1 = 2 * k := by omega
          have hx2eq : x.2 = 0 := by omega
          exact hnot (Prod.ext hx1eq hx2eq)
        rw [hD_lt i l x.1 hx1, zero_mul]
      · intro hnot
        exfalso
        exact hnot (by simp [Finset.HasAntidiagonal.mem_antidiagonal])
    have hC0' : ∀ i j : Fin 2, PowerSeries.coeff 0 (C i j) =
        (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) i j := hC0
    rw [Finset.sum_eq_single j]
    · rw [hterm j, hC0' j j, Matrix.one_apply_eq, mul_one]
      exact hD_2k i j
    · intro l _ hlj
      rw [hterm l, hC0' l j, Matrix.one_apply_ne hlj, mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  constructor
  · intro i j d hd
    rw [hcomm_eq, Matrix.add_apply, map_add, hDC_lt i j d hd, add_zero]
  · intro i j
    rw [hcomm_eq, Matrix.add_apply, map_add, coeff_one_matrix, hDC_2k i j]
    have h2k0 : 2 * k ≠ 0 := by omega
    simp [h2k0]

noncomputable def E12 (p : ℕ) (f : PowerSeries (ZMod p)) : SL2 p :=
  ⟨!![1, f; 0, 1], by simp [Matrix.det_fin_two]⟩

noncomputable def E21 (p : ℕ) (f : PowerSeries (ZMod p)) : SL2 p :=
  ⟨!![1, 0; f, 1], by simp [Matrix.det_fin_two]⟩

def Emat (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, 1; 0, 0]
def Fmat (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, 0; 1, 0]
def Hmat (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1, 0; 0, -1]

lemma bracket_EF (p : ℕ) : Emat p * Fmat p - Fmat p * Emat p = Hmat p := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Emat, Fmat, Hmat, Matrix.mul_fin_two]

lemma bracket_HE (p : ℕ) : Hmat p * Emat p - Emat p * Hmat p = (2 : ZMod p) • Emat p := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Emat, Hmat, Matrix.mul_fin_two]
  ring

lemma bracket_HF (p : ℕ) : Hmat p * Fmat p - Fmat p * Hmat p = (-2 : ZMod p) • Fmat p := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Fmat, Hmat, Matrix.mul_fin_two]
  ring

lemma E12_X_pow_mem_targetG (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 0 < m) :
    E12 p (PowerSeries.X ^ (2 * m)) ∈ targetG p := by
  refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
  · rw [mem_Gamma1_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [E12, Matrix.one_apply, PowerSeries.coeff_X_pow]
    omega
  · rw [mem_evenSL2_iff]
    intro i j k
    fin_cases i <;> fin_cases j <;> simp [E12, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
    omega

lemma E21_X_pow_mem_targetG (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 0 < m) :
    E21 p (PowerSeries.X ^ (2 * m)) ∈ targetG p := by
  refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
  · rw [mem_Gamma1_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [E21, Matrix.one_apply, PowerSeries.coeff_X_pow]
    omega
  · rw [mem_evenSL2_iff]
    intro i j k
    fin_cases i <;> fin_cases j <;> simp [E21, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
    omega

lemma hasLeadingTerm_E12_X_pow (p : ℕ) {m : ℕ} (hm : 0 < m) :
    HasLeadingTerm m (E12 p (PowerSeries.X ^ m)) (Emat p) := by
  constructor
  · intro i j d hd
    fin_cases i <;> fin_cases j <;> simp [E12, coeff_one_matrix, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
    omega
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [E12, Emat, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
    all_goals omega

lemma hasLeadingTerm_E21_X_pow (p : ℕ) {m : ℕ} (hm : 0 < m) :
    HasLeadingTerm m (E21 p (PowerSeries.X ^ m)) (Fmat p) := by
  constructor
  · intro i j d hd
    fin_cases i <;> fin_cases j <;> simp [E21, coeff_one_matrix, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
    omega
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [E21, Fmat, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
    all_goals omega

lemma two_ne_zero_zmod (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have heq : p = 2 := ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp hdvd)
  exact hp2 heq

lemma derivedSeries_has_sl2_triple (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∀ n : ℕ, ∃ (k : ℕ) (gE gF gH : targetG p) (cE cF cH : ZMod p),
      0 < k ∧ cE ≠ 0 ∧ cF ≠ 0 ∧ cH ≠ 0 ∧
      gE ∈ derivedSeries (targetG p) n ∧
      gF ∈ derivedSeries (targetG p) n ∧
      gH ∈ derivedSeries (targetG p) n ∧
      HasLeadingTerm k gE.1 (cE • Emat p) ∧
      HasLeadingTerm k gF.1 (cF • Fmat p) ∧
      HasLeadingTerm k gH.1 (cH • Hmat p) := by
  intro n
  induction n with
  | zero =>
    let gE : targetG p := ⟨E12 p (PowerSeries.X ^ (2 * 2)), E12_X_pow_mem_targetG p (by norm_num)⟩
    let gF : targetG p := ⟨E21 p (PowerSeries.X ^ (2 * 2)), E21_X_pow_mem_targetG p (by norm_num)⟩
    let aE : targetG p := ⟨E12 p (PowerSeries.X ^ (2 * 1)), E12_X_pow_mem_targetG p (by norm_num)⟩
    let aF : targetG p := ⟨E21 p (PowerSeries.X ^ (2 * 1)), E21_X_pow_mem_targetG p (by norm_num)⟩
    let gH : targetG p := ⁅aE, aF⁆
    refine ⟨4, gE, gF, gH, 1, 1, 1, by norm_num, one_ne_zero, one_ne_zero, one_ne_zero,
      by simp [derivedSeries_zero], by simp [derivedSeries_zero], by simp [derivedSeries_zero],
      ?_, ?_, ?_⟩
    · simpa [gE] using hasLeadingTerm_E12_X_pow p (m := 4) (by norm_num)
    · simpa [gF] using hasLeadingTerm_E21_X_pow p (m := 4) (by norm_num)
    · have h1 := hasLeadingTerm_E12_X_pow p (m := 2) (by norm_num)
      have h2 := hasLeadingTerm_E21_X_pow p (m := 2) (by norm_num)
      have hcomm := hasLeadingTerm_commutator (by norm_num : 0 < 2) h1 h2
      rw [bracket_EF] at hcomm
      have hcoe : gH.1 = ⁅aE.1, aF.1⁆ := by
        simp [gH, commutatorElement_def]
      rw [hcoe]
      simpa [aE, aF] using hcomm
  | succ n ih =>
    rcases ih with ⟨k, gE, gF, gH, cE, cF, cH, hk, hcE, hcF, hcH, hgE, hgF, hgH, hlE, hlF, hlH⟩
    have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp2
    have h2m : (-2 : ZMod p) ≠ 0 := neg_ne_zero.mpr h2
    refine ⟨2 * k, ⁅gH, gE⁆, ⁅gH, gF⁆, ⁅gE, gF⁆,
      2 * (cH * cE), (-2) * (cH * cF), cE * cF,
      by omega,
      mul_ne_zero h2 (mul_ne_zero hcH hcE),
      mul_ne_zero h2m (mul_ne_zero hcH hcF),
      mul_ne_zero hcE hcF,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [derivedSeries_succ]
      exact Subgroup.commutator_mem_commutator hgH hgE
    · rw [derivedSeries_succ]
      exact Subgroup.commutator_mem_commutator hgH hgF
    · rw [derivedSeries_succ]
      exact Subgroup.commutator_mem_commutator hgE hgF
    · have hc := hasLeadingTerm_commutator hk hlH hlE
      have hmat : (cH • Hmat p) * (cE • Emat p) - (cE • Emat p) * (cH • Hmat p) =
          (2 * (cH * cE)) • Emat p := by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, smul_smul, mul_comm cE cH, ← smul_sub, bracket_HE, smul_smul, mul_comm]
      rw [hmat] at hc
      have hcoe : (⁅gH, gE⁆ : targetG p).1 = ⁅gH.1, gE.1⁆ := by
        simp [commutatorElement_def]
      rw [hcoe]
      exact hc
    · have hc := hasLeadingTerm_commutator hk hlH hlF
      have hmat : (cH • Hmat p) * (cF • Fmat p) - (cF • Fmat p) * (cH • Hmat p) =
          ((-2) * (cH * cF)) • Fmat p := by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, smul_smul, mul_comm cF cH, ← smul_sub, bracket_HF, smul_smul, mul_comm]
      rw [hmat] at hc
      have hcoe : (⁅gH, gF⁆ : targetG p).1 = ⁅gH.1, gF.1⁆ := by
        simp [commutatorElement_def]
      rw [hcoe]
      exact hc
    · have hc := hasLeadingTerm_commutator hk hlE hlF
      have hmat : (cE • Emat p) * (cF • Fmat p) - (cF • Fmat p) * (cE • Emat p) =
          (cE * cF) • Hmat p := by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, smul_smul, mul_comm cF cE, ← smul_sub, bracket_EF]
      rw [hmat] at hc
      have hcoe : (⁅gE, gF⁆ : targetG p).1 = ⁅gE.1, gF.1⁆ := by
        simp [commutatorElement_def]
      rw [hcoe]
      exact hc

lemma not_isSolvable_targetG (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ¬ Group.IsSolvable (targetG p) := by
  intro hsolv
  rcases hsolv.solvable with ⟨n, hn⟩
  rcases derivedSeries_has_sl2_triple p hp2 n with
    ⟨k, gE, _, _, cE, _, _, hk, hcE, _, _, hgE, _, _, hlE, _, _⟩
  rw [hn, Subgroup.mem_bot] at hgE
  have h1 : PowerSeries.coeff k (gE.1.1 0 1) = cE := by
    simpa [Emat] using hlE.2 0 1
  have h2 : PowerSeries.coeff k (gE.1.1 0 1) = 0 := by
    rw [hgE]
    simp [Matrix.one_apply]
  exact hcE (h1.symm.trans h2)

lemma E12_inv_mul_E12 (p : ℕ) (f g : PowerSeries (ZMod p)) :
    (E12 p f)⁻¹ * E12 p g = E12 p (g - f) := by
  apply inv_mul_eq_of_eq_mul
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [E12, Matrix.mul_fin_two]

lemma relIndex_targetG_eq_zero (p : ℕ) [Fact p.Prime] :
    (targetG p).relIndex (Gamma1 p) = 0 := by
  rw [Subgroup.relIndex, Subgroup.index_eq_zero_iff_infinite]
  have hmem : ∀ k : ℕ, E12 p (PowerSeries.X ^ (2 * k + 1)) ∈ Gamma1 p := by
    intro k
    rw [mem_Gamma1_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [E12, Matrix.one_apply, PowerSeries.coeff_X_pow]
  let φ : ℕ → Gamma1 p ⧸ (targetG p).subgroupOf (Gamma1 p) :=
    fun k => QuotientGroup.mk ⟨E12 p (PowerSeries.X ^ (2 * k + 1)), hmem k⟩
  have hinj : Function.Injective φ := by
    intro a b hab
    have hq := QuotientGroup.eq.mp hab
    have hG : (E12 p (PowerSeries.X ^ (2 * a + 1)))⁻¹ *
        E12 p (PowerSeries.X ^ (2 * b + 1)) ∈ targetG p := hq
    rw [E12_inv_mul_E12] at hG
    have hcoeff : PowerSeries.coeff (2 * a + 1)
        (PowerSeries.X ^ (2 * b + 1) - PowerSeries.X ^ (2 * a + 1) : PowerSeries (ZMod p)) = 0 :=
      (mem_evenSL2_iff p _).mp hG.2 0 1 a
    by_contra hne
    have hne' : 2 * a + 1 ≠ 2 * b + 1 := by omega
    rw [map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow] at hcoeff
    simp only [hne', ite_false, ite_true, zero_sub, neg_eq_zero] at hcoeff
    exact one_ne_zero hcoeff
  exact Infinite.of_injective φ hinj

end OMA.P_mo_501634

theorem OMA.solution : type_of% @OMA.S_mo_501634.main := by
  intro p hp hp2
  refine ⟨OMA.P_mo_501634.targetG p, inf_le_left,
    OMA.P_mo_501634.isClosed_targetG p,
    fun N _ hN => OMA.P_mo_501634.isPGroup_quotient p N hN,
    OMA.P_mo_501634.not_isSolvable_targetG p hp2,
    OMA.P_mo_501634.relIndex_targetG_eq_zero p⟩
