import OMAStatements.S_mse_1855226

-- Problem: Is there a finite list of identities in the language of (N, 0, 1, +, *, gcd, lcm) that generates all the others?
-- Upstream: statements/mse-1855226.lean (declaration OMA.S_mse_1855226.main)
-- Credit: @kent234535
-- Disproof via valuation transfer to WithTop N and explicit graded-truncated countermodels M_n.

namespace MSE1855226

open OMA.S_mse_1855226 Finset
open Polynomial (C X)

/-! ### Section 1: Valuation Transfer from `natAlg` to `WithTop ℕ` -/

def valAlg : Alg (WithTop ℕ) where
  zero := ⊤
  one := (0 : ℕ)
  add := min
  mul := (· + ·)
  gcd := min
  lcm := max

lemma valAlg_add : valAlg.add = min := rfl
lemma valAlg_mul : valAlg.mul = (· + ·) := rfl
lemma valAlg_gcd : valAlg.gcd = min := rfl
lemma valAlg_lcm : valAlg.lcm = max := rfl
lemma natAlg_add : natAlg.add = (· + ·) := rfl
lemma natAlg_mul : natAlg.mul = (· * ·) := rfl
lemma natAlg_gcd : natAlg.gcd = Nat.gcd := rfl
lemma natAlg_lcm : natAlg.lcm = Nat.lcm := rfl

def primeEnv (env : ℕ → WithTop ℕ) (p : ℕ) (i : ℕ) : ℕ :=
  match env i with
  | ⊤ => 0
  | (a : ℕ) => p ^ a

def PosOnPos (F : Polynomial ℚ) : Prop :=
  ∀ x : ℝ, 0 < x → 0 < Polynomial.aeval x F

lemma posOnPos_C {q : ℚ} (hq : 0 < q) : PosOnPos (C q) := by
  intro x _
  simpa using (Rat.cast_pos (K := ℝ)).mpr hq

lemma posOnPos_X_pow (a : ℕ) : PosOnPos (X ^ a) := by
  intro x hx
  simpa using pow_pos hx a

lemma posOnPos_add {F G : Polynomial ℚ} (hF : PosOnPos F) (hG : PosOnPos G) :
    PosOnPos (F + G) := by
  intro x hx
  rw [map_add]
  exact add_pos (hF x hx) (hG x hx)

lemma posOnPos_mul {F G : Polynomial ℚ} (hF : PosOnPos F) (hG : PosOnPos G) :
    PosOnPos (F * G) := by
  intro x hx
  rw [map_mul]
  exact mul_pos (hF x hx) (hG x hx)

lemma posOnPos_ne_zero {F : Polynomial ℚ} (hF : PosOnPos F) : F ≠ 0 := by
  intro h
  have h1 := hF 1 zero_lt_one
  rw [h, map_zero] at h1
  exact lt_irrefl 0 h1

lemma posOnPos_eval_rat_pos {F : Polynomial ℚ} (hF : PosOnPos F) {q : ℚ} (hq : 0 < q) :
    0 < F.eval q := by
  have h1 := hF (q : ℝ) ((Rat.cast_pos (K := ℝ)).mpr hq)
  have heq : Polynomial.aeval (q : ℝ) F = ((F.eval q : ℚ) : ℝ) := by
    rw [Polynomial.aeval_def]
    have h := Polynomial.hom_eval₂ F (RingHom.id ℚ) (algebraMap ℚ ℝ) q
    rw [RingHom.comp_id] at h
    exact h.symm
  rw [heq] at h1
  exact (Rat.cast_pos (K := ℝ)).mp h1

lemma posOnPos_of_dvd {F H : Polynomial ℚ} (hF : PosOnPos F) (hdvd : H ∣ F)
    (hlead : 0 < H.leadingCoeff) : PosOnPos H := by
  obtain ⟨U, rfl⟩ := hdvd
  have hne : ∀ x : ℝ, 0 < x → Polynomial.aeval x H ≠ 0 := by
    intro x hx h0
    have hpos := hF x hx
    rw [map_mul, h0, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  have hmap_lead : 0 < (H.map (algebraMap ℚ ℝ)).leadingCoeff := by
    rw [Polynomial.leadingCoeff_map_of_injective (algebraMap ℚ ℝ).injective]
    exact (Rat.cast_pos (K := ℝ)).mpr hlead
  by_cases hdeg : H.natDegree = 0
  · intro x _
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at hlead ⊢
    rw [Polynomial.leadingCoeff_C] at hlead
    simpa using (Rat.cast_pos (K := ℝ)).mpr hlead
  · have hH_ne : H.map (algebraMap ℚ ℝ) ≠ 0 := by
      intro h0
      rw [h0, Polynomial.leadingCoeff_zero] at hmap_lead
      exact lt_irrefl 0 hmap_lead
    have hdegR : (0 : WithBot ℕ) < (H.map (algebraMap ℚ ℝ)).degree := by
      rw [Polynomial.degree_eq_natDegree hH_ne,
          Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective]
      exact_mod_cast Nat.pos_of_ne_zero hdeg
    have htend' : Filter.Tendsto (fun x : ℝ => Polynomial.eval x (H.map (algebraMap ℚ ℝ)))
        Filter.atTop Filter.atTop :=
      Polynomial.tendsto_atTop_of_leadingCoeff_nonneg _ hdegR hmap_lead.le
    intro x hx
    rcases lt_trichotomy (Polynomial.aeval x H) 0 with hlt | heq | hgt
    · exfalso
      have hev := (Filter.tendsto_atTop.mp htend' 1)
      rw [Filter.eventually_atTop] at hev
      obtain ⟨M, hM⟩ := hev
      set y := max (x + 1) M
      have hxy : x ≤ y := le_trans (by linarith) (le_max_left _ _)
      have hy1 : 1 ≤ Polynomial.aeval y H := by
        simpa [Polynomial.aeval_def, Polynomial.eval_map] using hM y (le_max_right _ _)
      have hcont : ContinuousOn (fun t : ℝ => Polynomial.aeval t H) (Set.Icc x y) :=
        (Polynomial.continuous_aeval H).continuousOn
      have hzero_mem : (0 : ℝ) ∈ Set.Icc (Polynomial.aeval x H) (Polynomial.aeval y H) :=
        ⟨hlt.le, by linarith⟩
      obtain ⟨z, hzIcc, hz0⟩ := intermediate_value_Icc hxy hcont hzero_mem
      exact hne z (lt_of_lt_of_le hx hzIcc.1) hz0
    · exact False.elim (hne x hx heq)
    · exact hgt

lemma posOnPos_trailingCoeff_pos {F : Polynomial ℚ} (hF : PosOnPos F) :
    0 < F.trailingCoeff := by
  have hne : F ≠ 0 := posOnPos_ne_zero hF
  set m := F.natTrailingDegree
  let G : ℝ → ℝ := fun x => ∑ k ∈ F.support, ((F.coeff k : ℚ) : ℝ) * x ^ (k - m)
  have hG_cont : Continuous G := by
    apply continuous_finsetSum
    intro k _
    exact continuous_const.mul (continuous_pow (k - m))
  have hG_eq : ∀ x : ℝ, 0 < x → x ^ m * G x = Polynomial.aeval x F := by
    intro x _
    rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
    have hsub : F.support ⊆ Finset.range (F.natDegree + 1) := by
      intro k hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp k hk))
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro k hk
      have hmk : m ≤ k := Polynomial.natTrailingDegree_le_of_ne_zero (Polynomial.mem_support_iff.mp hk)
      have hpow : x ^ m * x ^ (k - m) = x ^ k := by rw [← pow_add, Nat.add_sub_of_le hmk]
      have hsmul : (F.coeff k) • x ^ k = ((F.coeff k : ℚ) : ℝ) * x ^ k := by
        simp [Algebra.smul_def]
      rw [hsmul, ← hpow]
      ring
    · intro k _ hkn
      have h0 : F.coeff k = 0 := by simpa [Polynomial.mem_support_iff] using hkn
      simp [h0]
  have hG_pos : ∀ x : ℝ, 0 < x → 0 < G x := by
    intro x hx
    have hmul : 0 < x ^ m * G x := by rw [hG_eq x hx]; exact hF x hx
    exact (mul_pos_iff_of_pos_left (pow_pos hx m)).mp hmul
  have hG_zero : G 0 = ((F.trailingCoeff : ℚ) : ℝ) := by
    dsimp [G]
    rw [Polynomial.trailingCoeff]
    have hm_mem : m ∈ F.support :=
      Polynomial.mem_support_iff.mpr (Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hne)
    rw [Finset.sum_eq_single m]
    · simp [m]
    · intro k hk hkm
      have hmk : m ≤ k := Polynomial.natTrailingDegree_le_of_ne_zero (Polynomial.mem_support_iff.mp hk)
      have hsub_pos : k - m ≠ 0 := by omega
      simp [zero_pow hsub_pos]
    · intro hm_not; exact False.elim (hm_not hm_mem)
  have hG0_nonneg : 0 ≤ G 0 := by
    have htend : Filter.Tendsto (fun n : ℕ => G (1 / ((n : ℝ) + 1))) Filter.atTop (nhds (G 0)) := by
      apply hG_cont.continuousAt.tendsto.comp
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    exact ge_of_tendsto' htend (fun n => (hG_pos _ (by positivity)).le)
  rw [hG_zero] at hG0_nonneg
  have htc_nonneg : (0 : ℚ) ≤ F.trailingCoeff := (Rat.cast_nonneg (K := ℝ)).mp hG0_nonneg
  have htc_ne : F.trailingCoeff ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hne
  exact lt_of_le_of_ne htc_nonneg htc_ne.symm

lemma posOnPos_natTrailingDegree_add {F G : Polynomial ℚ}
    (hF : PosOnPos F) (hG : PosOnPos G) :
    (F + G).natTrailingDegree = min F.natTrailingDegree G.natTrailingDegree := by
  have hFG : PosOnPos (F + G) := posOnPos_add hF hG
  have hFG_ne : F + G ≠ 0 := posOnPos_ne_zero hFG
  set m := min F.natTrailingDegree G.natTrailingDegree
  have hle : m ≤ (F + G).natTrailingDegree := by
    apply Polynomial.le_natTrailingDegree hFG_ne
    intro k hk
    rw [Polynomial.coeff_add]
    have hkF : k < F.natTrailingDegree := lt_of_lt_of_le hk (min_le_left _ _)
    have hkG : k < G.natTrailingDegree := lt_of_lt_of_le hk (min_le_right _ _)
    rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hkF,
        Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hkG, add_zero]
  have hge : (F + G).natTrailingDegree ≤ m := by
    apply Polynomial.natTrailingDegree_le_of_ne_zero
    rw [Polynomial.coeff_add]
    rcases lt_trichotomy F.natTrailingDegree G.natTrailingDegree with hlt | heq | hgt
    · have hm : m = F.natTrailingDegree := min_eq_left hlt.le
      rw [hm, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hlt, add_zero]
      exact (posOnPos_trailingCoeff_pos hF).ne'
    · have hm : m = F.natTrailingDegree := min_eq_left heq.le
      rw [hm]
      have h1 : 0 < F.coeff F.natTrailingDegree := posOnPos_trailingCoeff_pos hF
      have h2 : 0 < G.coeff F.natTrailingDegree := by rw [heq]; exact posOnPos_trailingCoeff_pos hG
      linarith
    · have hm : m = G.natTrailingDegree := min_eq_right hgt.le
      rw [hm, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hgt, zero_add]
      exact (posOnPos_trailingCoeff_pos hG).ne'
  exact le_antisymm hge hle

lemma exists_clear_denom (F : Polynomial ℚ) :
    ∃ (D : ℕ) (FZ : Polynomial ℤ), 0 < D ∧
      C (D : ℚ) * F = FZ.map (Int.castRingHom ℚ) := by
  classical
  let D : ℕ := ∏ k ∈ F.support, (F.coeff k).den
  have hD_pos : 0 < D := Finset.prod_pos fun k _ => (F.coeff k).pos
  let FZ : Polynomial ℤ :=
    ∑ k ∈ F.support, Polynomial.monomial k ((F.coeff k).num * (D / (F.coeff k).den : ℕ))
  refine ⟨D, FZ, hD_pos, ?_⟩
  ext k
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
  simp only [FZ, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hk : k ∈ F.support
  · rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]
      have hdvd : (F.coeff k).den ∣ D := Finset.dvd_prod_of_mem _ hk
      have hmul : ((F.coeff k).den : ℚ) * ((D / (F.coeff k).den : ℕ) : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      have hq : F.coeff k * ((F.coeff k).den : ℚ) = ((F.coeff k).num : ℚ) :=
        Rat.mul_den_eq_num (F.coeff k)
      calc (D : ℚ) * F.coeff k
          = (((F.coeff k).den : ℚ) * ((D / (F.coeff k).den : ℕ) : ℚ)) * F.coeff k := by rw [hmul]
        _ = (F.coeff k * ((F.coeff k).den : ℚ)) * ((D / (F.coeff k).den : ℕ) : ℚ) := by ring
        _ = ((F.coeff k).num : ℚ) * ((D / (F.coeff k).den : ℕ) : ℚ) := by rw [hq]
    · intro j _ hjk; simp [hjk]
    · intro h; exact False.elim (h hk)
  · have h0 : F.coeff k = 0 := by simpa [Polynomial.mem_support_iff] using hk
    rw [h0, mul_zero]
    rw [Finset.sum_eq_zero]
    · simp
    · intro j hj
      have hjk : j ≠ k := fun heq => hk (heq ▸ hj)
      simp [hjk]

lemma natTrailingDegree_map_intCast (FZ : Polynomial ℤ) :
    (FZ.map (Int.castRingHom ℚ)).natTrailingDegree = FZ.natTrailingDegree := by
  by_cases h0 : FZ = 0
  · simp [h0]
  · have hm_ne : FZ.map (Int.castRingHom ℚ) ≠ 0 := by
      intro h
      apply h0
      exact Polynomial.map_injective (Int.castRingHom ℚ) (Int.castRingHom ℚ).injective_int (by simpa using h)
    apply le_antisymm
    · apply Polynomial.natTrailingDegree_le_of_ne_zero
      rw [Polynomial.coeff_map, Int.coe_castRingHom]
      exact Int.cast_ne_zero.mpr (Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr h0)
    · apply Polynomial.le_natTrailingDegree hm_ne
      intro k hk
      simp [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hk]

lemma eval_map_intCast (P : Polynomial ℤ) (z : ℤ) :
    (P.map (Int.castRingHom ℚ)).eval (z : ℚ) = ((P.eval z : ℤ) : ℚ) := by
  rw [Polynomial.eval_map]
  have h := Polynomial.hom_eval₂ P (RingHom.id ℤ) (Int.castRingHom ℚ) z
  rw [RingHom.comp_id] at h
  exact h.symm

lemma posOnPos_padicValNat {F : Polynomial ℚ} (hF : PosOnPos F) :
    ∃ P₀ : ℕ, ∀ p a : ℕ, p.Prime → P₀ ≤ p → (a : ℚ) = F.eval (p : ℚ) →
      a ≠ 0 ∧ padicValNat p a = F.natTrailingDegree := by
  obtain ⟨D, FZ, hD_pos, hDF⟩ := exists_clear_denom F
  have hF_ne : F ≠ 0 := posOnPos_ne_zero hF
  have hDF_ne : C (D : ℚ) * F ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr (by exact_mod_cast hD_pos.ne')) hF_ne
  set m := F.natTrailingDegree
  have hm_eq : FZ.natTrailingDegree = m := by
    have h1 : (C (D : ℚ) * F).natTrailingDegree = m := by
      rw [Polynomial.natTrailingDegree_mul (Polynomial.C_ne_zero.mpr (by exact_mod_cast hD_pos.ne')) hF_ne,
          Polynomial.natTrailingDegree_C, zero_add]
    rw [hDF, natTrailingDegree_map_intCast] at h1
    exact h1
  have htc_pos : 0 < FZ.coeff m := by
    have hcoeff := congrArg (fun P => P.coeff m) hDF
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, Int.coe_castRingHom] at hcoeff
    have hq : (0 : ℚ) < (D : ℚ) * F.coeff m :=
      mul_pos (by exact_mod_cast hD_pos) (posOnPos_trailingCoeff_pos hF)
    rw [hcoeff] at hq
    exact Int.cast_pos.mp hq
  refine ⟨max D (FZ.coeff m).natAbs + 1, ?_⟩
  intro p a hp hP₀ ha
  have hp_gt_D : D < p := lt_of_le_of_lt (le_max_left _ _) (Nat.lt_of_succ_le hP₀)
  have hp_gt_c : (FZ.coeff m).natAbs < p := lt_of_le_of_lt (le_max_right _ _) (Nat.lt_of_succ_le hP₀)
  have ha_pos : 0 < a := by
    have hpos_q : (0 : ℚ) < (a : ℚ) := by
      rw [ha]
      exact posOnPos_eval_rat_pos hF (by exact_mod_cast hp.pos)
    exact_mod_cast hpos_q
  have ha_ne : a ≠ 0 := ha_pos.ne'
  refine ⟨ha_ne, ?_⟩
  have hDa_eq : ((D * a : ℕ) : ℤ) = FZ.eval (p : ℤ) := by
    have hq : ((D * a : ℕ) : ℚ) = ((FZ.eval (p : ℤ) : ℤ) : ℚ) := by
      push_cast
      rw [ha]
      have hev := congrArg (fun P => P.eval (p : ℚ)) hDF
      simp only [Polynomial.eval_mul, Polynomial.eval_C] at hev
      rw [hev]
      exact eval_map_intCast FZ (p : ℤ)
    exact_mod_cast hq
  have hfactor : ∃ q : ℤ, FZ.eval (p : ℤ) = (p : ℤ) ^ m * (FZ.coeff m + (p : ℤ) * q) := by
    let Q : ℤ := ∑ k ∈ FZ.support.erase m, FZ.coeff k * (p : ℤ) ^ (k - m - 1)
    refine ⟨Q, ?_⟩
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    have hm_mem : m ∈ FZ.support := by
      rw [Polynomial.mem_support_iff]
      omega
    rw [← Finset.add_sum_erase _ _ hm_mem]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro k hk
      have hkm : k ≠ m := (Finset.mem_erase.mp hk).1
      have hsupp : k ∈ FZ.support := (Finset.mem_erase.mp hk).2
      have hmk : m ≤ k := by
        rw [← hm_eq]
        exact Polynomial.natTrailingDegree_le_of_ne_zero (Polynomial.mem_support_iff.mp hsupp)
      have hgt : m + 1 ≤ k := by omega
      have hpow : (p : ℤ) ^ m * ((p : ℤ) * (p : ℤ) ^ (k - m - 1)) = (p : ℤ) ^ k := by
        rw [← mul_assoc, ← pow_succ, ← pow_add]
        congr 1; omega
      calc FZ.coeff k * (p : ℤ) ^ k
          = FZ.coeff k * ((p : ℤ) ^ m * ((p : ℤ) * (p : ℤ) ^ (k - m - 1))) := by rw [hpow]
        _ = (p : ℤ) ^ m * ((p : ℤ) * (FZ.coeff k * (p : ℤ) ^ (k - m - 1))) := by ring
  obtain ⟨q, hq⟩ := hfactor
  have hDa_pos : (0 : ℤ) < ((D * a : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hD_pos ha_pos
  have hu_pos : 0 < FZ.coeff m + (p : ℤ) * q := by
    rw [← hDa_eq] at hq
    have hpm_pos : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast hp.pos) m
    nlinarith
  set u : ℕ := (FZ.coeff m + (p : ℤ) * q).toNat
  have hu_cast : (u : ℤ) = FZ.coeff m + (p : ℤ) * q := Int.toNat_of_nonneg hu_pos.le
  have hDa_nat : D * a = p ^ m * u := by
    have hZ : ((D * a : ℕ) : ℤ) = ((p ^ m * u : ℕ) : ℤ) := by
      rw [hDa_eq, hq, ← hu_cast]
      push_cast
      rfl
    exact_mod_cast hZ
  have hu_ne : u ≠ 0 := by omega
  have hp_ndvd_u : ¬ p ∣ u := by
    intro hdvd
    have hZ_dvd : (p : ℤ) ∣ FZ.coeff m + (p : ℤ) * q := by
      rw [← hu_cast]; exact_mod_cast hdvd
    have hZ_c : (p : ℤ) ∣ FZ.coeff m := by
      have := dvd_sub hZ_dvd (dvd_mul_right (p : ℤ) q)
      simpa using this
    have hN_c : p ∣ (FZ.coeff m).natAbs := Int.natCast_dvd.mp hZ_c
    have hc_pos : 0 < (FZ.coeff m).natAbs := by omega
    exact not_le_of_gt hp_gt_c (Nat.le_of_dvd hc_pos hN_c)
  have hp_ndvd_D : ¬ p ∣ D := by
    intro hdvd
    exact not_le_of_gt hp_gt_D (Nat.le_of_dvd hD_pos hdvd)
  have hpFact : Fact p.Prime := ⟨hp⟩
  have hval := congrArg (padicValNat p) hDa_nat
  rw [padicValNat.mul hD_pos.ne' ha_ne, padicValNat.mul (pow_ne_zero m hp.ne_zero) hu_ne,
      padicValNat.eq_zero_of_not_dvd hp_ndvd_D, zero_add,
      padicValNat.eq_zero_of_not_dvd hp_ndvd_u, add_zero,
      padicValNat.prime_pow] at hval
  exact hval

lemma posOnPos_gcd_lcm_repertoire {F G : Polynomial ℚ} (hF : PosOnPos F) (hG : PosOnPos G) :
    ∃ (Sg Sl : Finset (Polynomial ℚ)),
      (∀ K ∈ Sg, PosOnPos K ∧ K.natTrailingDegree = min F.natTrailingDegree G.natTrailingDegree) ∧
      (∀ K ∈ Sl, PosOnPos K ∧ K.natTrailingDegree = max F.natTrailingDegree G.natTrailingDegree) ∧
      ∀ p a b : ℕ, 0 < p → (a : ℚ) = F.eval (p : ℚ) → (b : ℚ) = G.eval (p : ℚ) →
        (∃ K ∈ Sg, (Nat.gcd a b : ℚ) = K.eval (p : ℚ)) ∧
        (∃ K ∈ Sl, (Nat.lcm a b : ℚ) = K.eval (p : ℚ)) := by
  classical
  have hF_ne : F ≠ 0 := posOnPos_ne_zero hF
  have hG_ne : G ≠ 0 := posOnPos_ne_zero hG
  let H_raw := EuclideanDomain.gcd F G
  have hH_raw_dvd_F : H_raw ∣ F := EuclideanDomain.gcd_dvd_left F G
  have hH_raw_dvd_G : H_raw ∣ G := EuclideanDomain.gcd_dvd_right F G
  have hH_raw_ne : H_raw ≠ 0 := fun h0 => hF_ne (by rwa [h0, zero_dvd_iff] at hH_raw_dvd_F)
  have hlc_ne : H_raw.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hH_raw_ne
  let H₀ := C (H_raw.leadingCoeff⁻¹) * H_raw
  have hH₀_lead : H₀.leadingCoeff = 1 := by
    dsimp [H₀]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hlc_ne]
  have hH₀_dvd_F : H₀ ∣ F := by
    obtain ⟨U, hU⟩ := hH_raw_dvd_F
    refine ⟨C H_raw.leadingCoeff * U, ?_⟩
    dsimp [H₀]
    calc F = H_raw * U := hU
      _ = (C (H_raw.leadingCoeff⁻¹) * C H_raw.leadingCoeff) * (H_raw * U) := by
            rw [← map_mul, inv_mul_cancel₀ hlc_ne, map_one, one_mul]
      _ = C (H_raw.leadingCoeff⁻¹) * H_raw * (C H_raw.leadingCoeff * U) := by ring
  have hH₀_dvd_G : H₀ ∣ G := by
    obtain ⟨V, hV⟩ := hH_raw_dvd_G
    refine ⟨C H_raw.leadingCoeff * V, ?_⟩
    dsimp [H₀]
    calc G = H_raw * V := hV
      _ = (C (H_raw.leadingCoeff⁻¹) * C H_raw.leadingCoeff) * (H_raw * V) := by
            rw [← map_mul, inv_mul_cancel₀ hlc_ne, map_one, one_mul]
      _ = C (H_raw.leadingCoeff⁻¹) * H_raw * (C H_raw.leadingCoeff * V) := by ring
  have hH₀ : PosOnPos H₀ := posOnPos_of_dvd hF hH₀_dvd_F (by rw [hH₀_lead]; exact zero_lt_one)
  have hH₀_ne : H₀ ≠ 0 := posOnPos_ne_zero hH₀
  obtain ⟨U₀, hF_eq⟩ := hH₀_dvd_F
  obtain ⟨V₀, hG_eq⟩ := hH₀_dvd_G
  have hU₀ : PosOnPos U₀ := by
    intro x hx
    have hmul : 0 < Polynomial.aeval x H₀ * Polynomial.aeval x U₀ := by
      rw [← map_mul, ← hF_eq]; exact hF x hx
    exact (mul_pos_iff_of_pos_left (hH₀ x hx)).mp hmul
  have hV₀ : PosOnPos V₀ := by
    intro x hx
    have hmul : 0 < Polynomial.aeval x H₀ * Polynomial.aeval x V₀ := by
      rw [← map_mul, ← hG_eq]; exact hG x hx
    exact (mul_pos_iff_of_pos_left (hH₀ x hx)).mp hmul
  have hU₀_ne : U₀ ≠ 0 := posOnPos_ne_zero hU₀
  have hV₀_ne : V₀ ≠ 0 := posOnPos_ne_zero hV₀
  let A₀ := C (H_raw.leadingCoeff⁻¹) * EuclideanDomain.gcdA F G
  let B₀ := C (H_raw.leadingCoeff⁻¹) * EuclideanDomain.gcdB F G
  have hbez : U₀ * A₀ + V₀ * B₀ = 1 := by
    have hraw := EuclideanDomain.gcd_eq_gcd_ab F G
    have hscaled : H₀ = H₀ * (U₀ * A₀ + V₀ * B₀) := by
      dsimp [H₀, A₀, B₀]
      calc C H_raw.leadingCoeff⁻¹ * H_raw
          = C H_raw.leadingCoeff⁻¹ * (F * EuclideanDomain.gcdA F G + G * EuclideanDomain.gcdB F G) := by
              dsimp [H_raw]; rw [hraw]
        _ = C H_raw.leadingCoeff⁻¹ * ((H₀ * U₀) * EuclideanDomain.gcdA F G +
              (H₀ * V₀) * EuclideanDomain.gcdB F G) := by rw [← hF_eq, ← hG_eq]
        _ = H₀ * (U₀ * (C H_raw.leadingCoeff⁻¹ * EuclideanDomain.gcdA F G) +
              V₀ * (C H_raw.leadingCoeff⁻¹ * EuclideanDomain.gcdB F G)) := by ring
    exact (mul_left_cancel₀ hH₀_ne (hscaled.symm.trans (mul_one H₀).symm))
  have hmin_UV : min U₀.natTrailingDegree V₀.natTrailingDegree = 0 := by
    by_contra hne
    have hu_pos : 0 < U₀.natTrailingDegree := Nat.pos_of_ne_zero fun h => hne (by simp [h])
    have hv_pos : 0 < V₀.natTrailingDegree := Nat.pos_of_ne_zero fun h => hne (by simp [h])
    have hu0 : U₀.eval 0 = 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero]
      exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hu_pos
    have hv0 : V₀.eval 0 = 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero]
      exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hv_pos
    have h1 := congrArg (fun P => P.eval 0) hbez
    simp [hu0, hv0] at h1
  have htd_min : H₀.natTrailingDegree = min F.natTrailingDegree G.natTrailingDegree := by
    rw [hF_eq, hG_eq, Polynomial.natTrailingDegree_mul hH₀_ne hU₀_ne,
        Polynomial.natTrailingDegree_mul hH₀_ne hV₀_ne, ← add_min, hmin_UV, add_zero]
  have htd_max : (H₀ * U₀ * V₀).natTrailingDegree = max F.natTrailingDegree G.natTrailingDegree := by
    rw [Polynomial.natTrailingDegree_mul (mul_ne_zero hH₀_ne hU₀_ne) hV₀_ne,
        Polynomial.natTrailingDegree_mul hH₀_ne hU₀_ne, hF_eq, hG_eq,
        Polynomial.natTrailingDegree_mul hH₀_ne hU₀_ne,
        Polynomial.natTrailingDegree_mul hH₀_ne hV₀_ne, ← add_max]
    omega
  obtain ⟨D₁, HZ, hD₁, hHZ⟩ := exists_clear_denom H₀
  obtain ⟨D₂, UZ, hD₂, hUZ⟩ := exists_clear_denom U₀
  obtain ⟨D₃, VZ, hD₃, hVZ⟩ := exists_clear_denom V₀
  obtain ⟨D₄, AZ, hD₄, hAZ⟩ := exists_clear_denom A₀
  obtain ⟨D₅, BZ, hD₅, hBZ⟩ := exists_clear_denom B₀
  let R : ℕ := D₂ * D₃ * D₄ * D₅
  have hR_pos : 0 < R := by positivity
  let M : ℕ := D₂ * D₃ * R
  have hM_pos : 0 < M := by positivity
  let D : ℕ := D₁ * D₂ * D₃
  have hD_pos : 0 < D := by positivity
  have hbezZ : C ((D₃ * D₅ : ℕ) : ℤ) * AZ * UZ + C ((D₂ * D₄ : ℕ) : ℤ) * BZ * VZ = C (R : ℤ) := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) (Int.castRingHom ℚ).injective_int
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom,
      Int.cast_natCast, ← hUZ, ← hVZ, ← hAZ, ← hBZ]
    have h1 := congrArg (fun P => C (R : ℚ) * P) hbez
    rw [mul_one] at h1
    rw [← h1]
    dsimp [R]
    push_cast
    simp only [map_mul]
    ring
  let Sg : Finset (Polynomial ℚ) :=
    M.divisors.image (fun d => C (((d * D₁ : ℕ) : ℚ) / (D : ℚ)) * H₀)
  let Sl : Finset (Polynomial ℚ) :=
    M.divisors.image (fun d => C ((D : ℚ) / ((d * D₁ : ℕ) : ℚ)) * (H₀ * U₀ * V₀))
  refine ⟨Sg, Sl, ?_, ?_, ?_⟩
  · intro K hK
    rcases Finset.mem_image.mp hK with ⟨d, hd, rfl⟩
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hcoeff_pos : (0 : ℚ) < ((d * D₁ : ℕ) : ℚ) / (D : ℚ) := by positivity
    refine ⟨posOnPos_mul (posOnPos_C hcoeff_pos) hH₀, ?_⟩
    rw [Polynomial.natTrailingDegree_mul (Polynomial.C_ne_zero.mpr hcoeff_pos.ne') hH₀_ne,
        Polynomial.natTrailingDegree_C, zero_add, htd_min]
  · intro K hK
    rcases Finset.mem_image.mp hK with ⟨d, hd, rfl⟩
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hcoeff_pos : (0 : ℚ) < (D : ℚ) / ((d * D₁ : ℕ) : ℚ) := by positivity
    have hHUV : PosOnPos (H₀ * U₀ * V₀) := posOnPos_mul (posOnPos_mul hH₀ hU₀) hV₀
    refine ⟨posOnPos_mul (posOnPos_C hcoeff_pos) hHUV, ?_⟩
    rw [Polynomial.natTrailingDegree_mul (Polynomial.C_ne_zero.mpr hcoeff_pos.ne')
          (posOnPos_ne_zero hHUV),
        Polynomial.natTrailingDegree_C, zero_add, htd_max]
  · intro p a b hp ha hb
    have hpQ : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp
    have hHZ_p : ((HZ.eval (p : ℤ) : ℤ) : ℚ) = (D₁ : ℚ) * H₀.eval (p : ℚ) := by
      have h1 : (HZ.map (Int.castRingHom ℚ)).eval (p : ℚ) = ((HZ.eval (p : ℤ) : ℤ) : ℚ) :=
        eval_map_intCast HZ (p : ℤ)
      rw [← h1, ← hHZ, Polynomial.eval_mul, Polynomial.eval_C]
    have hUZ_p : ((UZ.eval (p : ℤ) : ℤ) : ℚ) = (D₂ : ℚ) * U₀.eval (p : ℚ) := by
      have h1 : (UZ.map (Int.castRingHom ℚ)).eval (p : ℚ) = ((UZ.eval (p : ℤ) : ℤ) : ℚ) :=
        eval_map_intCast UZ (p : ℤ)
      rw [← h1, ← hUZ, Polynomial.eval_mul, Polynomial.eval_C]
    have hVZ_p : ((VZ.eval (p : ℤ) : ℤ) : ℚ) = (D₃ : ℚ) * V₀.eval (p : ℚ) := by
      have h1 : (VZ.map (Int.castRingHom ℚ)).eval (p : ℚ) = ((VZ.eval (p : ℤ) : ℤ) : ℚ) :=
        eval_map_intCast VZ (p : ℤ)
      rw [← h1, ← hVZ, Polynomial.eval_mul, Polynomial.eval_C]
    have hHZ_pos : 0 < HZ.eval (p : ℤ) := by
      have : (0 : ℚ) < ((HZ.eval (p : ℤ) : ℤ) : ℚ) := by
        rw [hHZ_p]; exact mul_pos (by exact_mod_cast hD₁) (posOnPos_eval_rat_pos hH₀ hpQ)
      exact Int.cast_pos.mp this
    have hUZ_pos : 0 < UZ.eval (p : ℤ) := by
      have : (0 : ℚ) < ((UZ.eval (p : ℤ) : ℤ) : ℚ) := by
        rw [hUZ_p]; exact mul_pos (by exact_mod_cast hD₂) (posOnPos_eval_rat_pos hU₀ hpQ)
      exact Int.cast_pos.mp this
    have hVZ_pos : 0 < VZ.eval (p : ℤ) := by
      have : (0 : ℚ) < ((VZ.eval (p : ℤ) : ℤ) : ℚ) := by
        rw [hVZ_p]; exact mul_pos (by exact_mod_cast hD₃) (posOnPos_eval_rat_pos hV₀ hpQ)
      exact Int.cast_pos.mp this
    set hN : ℕ := (HZ.eval (p : ℤ)).toNat
    set uN : ℕ := (UZ.eval (p : ℤ)).toNat
    set vN : ℕ := (VZ.eval (p : ℤ)).toNat
    have hhN : (hN : ℤ) = HZ.eval (p : ℤ) := Int.toNat_of_nonneg hHZ_pos.le
    have huN : (uN : ℤ) = UZ.eval (p : ℤ) := Int.toNat_of_nonneg hUZ_pos.le
    have hvN : (vN : ℤ) = VZ.eval (p : ℤ) := Int.toNat_of_nonneg hVZ_pos.le
    have hDa : D * a = hN * (D₃ * uN) := by
      have hq : ((D * a : ℕ) : ℚ) = ((hN * (D₃ * uN) : ℕ) : ℚ) := by
        push_cast
        have hhQ : (hN : ℚ) = (D₁ : ℚ) * H₀.eval (p : ℚ) := by rw [← hHZ_p, ← hhN]; norm_cast
        have huQ : (uN : ℚ) = (D₂ : ℚ) * U₀.eval (p : ℚ) := by rw [← hUZ_p, ← huN]; norm_cast
        rw [hhQ, huQ, ha, hF_eq, Polynomial.eval_mul]
        dsimp [D]; push_cast; ring
      exact_mod_cast hq
    have hDb : D * b = hN * (D₂ * vN) := by
      have hq : ((D * b : ℕ) : ℚ) = ((hN * (D₂ * vN) : ℕ) : ℚ) := by
        push_cast
        have hhQ : (hN : ℚ) = (D₁ : ℚ) * H₀.eval (p : ℚ) := by rw [← hHZ_p, ← hhN]; norm_cast
        have hvQ : (vN : ℚ) = (D₃ : ℚ) * V₀.eval (p : ℚ) := by rw [← hVZ_p, ← hvN]; norm_cast
        rw [hhQ, hvQ, hb, hG_eq, Polynomial.eval_mul]
        dsimp [D]; push_cast; ring
      exact_mod_cast hq
    set d : ℕ := Nat.gcd (D₃ * uN) (D₂ * vN)
    have hd_pos : 0 < d := by
      apply Nat.gcd_pos_of_pos_left
      exact Nat.mul_pos hD₃ (by omega)
    have hd_dvd_M : d ∣ M := by
      have hd1 : (d : ℤ) ∣ (D₃ : ℤ) * (UZ.eval (p : ℤ)) := by
        rw [← huN]; exact_mod_cast Nat.gcd_dvd_left (D₃ * uN) (D₂ * vN)
      have hd2 : (d : ℤ) ∣ (D₂ : ℤ) * (VZ.eval (p : ℤ)) := by
        rw [← hvN]; exact_mod_cast Nat.gcd_dvd_right (D₃ * uN) (D₂ * vN)
      have hev := congrArg (fun P => P.eval (p : ℤ)) hbezZ
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hev
      have hcomb : (d : ℤ) ∣ (M : ℤ) := by
        have hM_eq : (M : ℤ) =
            ((D₂ : ℤ) * ((D₃ * D₅ : ℕ) : ℤ) * AZ.eval (p : ℤ)) * ((D₃ : ℤ) * UZ.eval (p : ℤ)) +
            ((D₃ : ℤ) * ((D₂ * D₄ : ℕ) : ℤ) * BZ.eval (p : ℤ)) * ((D₂ : ℤ) * VZ.eval (p : ℤ)) := by
          have h2 : (M : ℤ) = (D₂ : ℤ) * (D₃ : ℤ) * (R : ℤ) := by simp [M]
          rw [h2, ← hev]; ring
        rw [hM_eq]
        exact dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)
      exact Int.natCast_dvd_natCast.mp hcomb
    have hd_mem : d ∈ M.divisors := Nat.mem_divisors.mpr ⟨hd_dvd_M, hM_pos.ne'⟩
    have hDgcd : D * Nat.gcd a b = hN * d := by
      rw [← Nat.gcd_mul_left, hDa, hDb, Nat.gcd_mul_left]
    have hgcd_eval : (Nat.gcd a b : ℚ) = (C (((d * D₁ : ℕ) : ℚ) / (D : ℚ)) * H₀).eval (p : ℚ) := by
      have hD_ne : (D : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
      have hhQ : (hN : ℚ) = (D₁ : ℚ) * H₀.eval (p : ℚ) := by rw [← hHZ_p, ← hhN]; norm_cast
      have hq : (D : ℚ) * (Nat.gcd a b : ℚ) = (hN : ℚ) * (d : ℚ) := by exact_mod_cast hDgcd
      rw [Polynomial.eval_mul, Polynomial.eval_C]
      apply mul_left_cancel₀ hD_ne
      rw [hq, hhQ]
      push_cast
      field_simp [hD_ne]
    refine ⟨⟨_, Finset.mem_image.mpr ⟨d, hd_mem, rfl⟩, hgcd_eval⟩, ?_⟩
    refine ⟨_, Finset.mem_image.mpr ⟨d, hd_mem, rfl⟩, ?_⟩
    have hgcd_ne : (Nat.gcd a b : ℚ) ≠ 0 := by
      have ha_pos : 0 < a := by
        have : (0 : ℚ) < (a : ℚ) := by rw [ha]; exact posOnPos_eval_rat_pos hF hpQ
        exact_mod_cast this
      exact_mod_cast (Nat.gcd_pos_of_pos_left b ha_pos).ne'
    have hD_ne : (D : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
    have hdD1_ne : ((d * D₁ : ℕ) : ℚ) ≠ 0 := by positivity
    have hH0_ne : H₀.eval (p : ℚ) ≠ 0 := (posOnPos_eval_rat_pos hH₀ hpQ).ne'
    have hgl : (Nat.gcd a b : ℚ) * (Nat.lcm a b : ℚ) = (a : ℚ) * (b : ℚ) := by
      exact_mod_cast Nat.gcd_mul_lcm a b
    apply mul_left_cancel₀ hgcd_ne
    rw [hgl, hgcd_eval, ha, hb, hF_eq, hG_eq]
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    field_simp [hD_ne, hdD1_ne, hH0_ne]

def HasRepertoire (env : ℕ → WithTop ℕ) (t : Term) : Prop :=
  match eval valAlg env t with
  | ⊤ => ∀ p : ℕ, 0 < p → eval natAlg (primeEnv env p) t = 0
  | (m : ℕ) => ∃ S : Finset (Polynomial ℚ),
      (∀ F ∈ S, PosOnPos F ∧ F.natTrailingDegree = m) ∧
      ∀ p : ℕ, 0 < p → ∃ F ∈ S, ((eval natAlg (primeEnv env p) t : ℕ) : ℚ) = F.eval (p : ℚ)

lemma term_hasRepertoire (env : ℕ → WithTop ℕ) (t : Term) : HasRepertoire env t := by
  classical
  induction t with
  | var i =>
    unfold HasRepertoire
    simp only [eval]
    cases h : env i with
    | top =>
      intro p _
      simp [primeEnv, h]
    | coe a =>
      refine ⟨{X ^ a}, ?_, ?_⟩
      · intro F hF
        rw [Finset.mem_singleton.mp hF]
        exact ⟨posOnPos_X_pow a, Polynomial.natTrailingDegree_X_pow a⟩
      · intro p _
        refine ⟨X ^ a, Finset.mem_singleton_self _, ?_⟩
        simp [primeEnv, h]
  | zero =>
    unfold HasRepertoire
    simp [eval, valAlg, natAlg]
  | one =>
    unfold HasRepertoire
    simp only [eval, valAlg, natAlg]
    refine ⟨{1}, ?_, ?_⟩
    · intro F hF
      rw [Finset.mem_singleton.mp hF]
      exact ⟨by simpa using posOnPos_C (zero_lt_one (α := ℚ)), Polynomial.natTrailingDegree_one⟩
    · intro p _
      exact ⟨1, Finset.mem_singleton_self _, by simp⟩
  | add s t ihs iht =>
    unfold HasRepertoire at ihs iht ⊢
    simp only [eval, valAlg_add, natAlg_add]
    cases hs : eval valAlg env s <;> cases ht : eval valAlg env t <;> rw [hs] at ihs <;> rw [ht] at iht
    · simp only [min_top_left]
      intro p hp
      rw [ihs p hp, iht p hp]
    · simp only [min_top_left]
      obtain ⟨St, hSt, hSt_ev⟩ := iht
      refine ⟨St, hSt, fun p hp => ?_⟩
      rw [ihs p hp, zero_add]
      exact hSt_ev p hp
    · simp only [min_top_right]
      obtain ⟨Ss, hSs, hSs_ev⟩ := ihs
      refine ⟨Ss, hSs, fun p hp => ?_⟩
      rw [iht p hp, add_zero]
      exact hSs_ev p hp
    · rename_i m₁ m₂
      change ∃ S : Finset (Polynomial ℚ),
        (∀ F ∈ S, PosOnPos F ∧ F.natTrailingDegree = min m₁ m₂) ∧
        ∀ p : ℕ, 0 < p → ∃ F ∈ S, ((eval natAlg (primeEnv env p) s + eval natAlg (primeEnv env p) t : ℕ) : ℚ) = F.eval (p : ℚ)
      obtain ⟨Ss, hSs, hSs_ev⟩ := ihs
      obtain ⟨St, hSt, hSt_ev⟩ := iht
      refine ⟨(Ss ×ˢ St).image (fun fg => fg.1 + fg.2), ?_, ?_⟩
      · intro K hK
        rcases Finset.mem_image.mp hK with ⟨⟨F, G⟩, hFG, rfl⟩
        rcases Finset.mem_product.mp hFG with ⟨hF, hG⟩
        refine ⟨posOnPos_add (hSs F hF).1 (hSt G hG).1, ?_⟩
        rw [posOnPos_natTrailingDegree_add (hSs F hF).1 (hSt G hG).1,
            (hSs F hF).2, (hSt G hG).2]
      · intro p hp
        obtain ⟨F, hF, hFe⟩ := hSs_ev p hp
        obtain ⟨G, hG, hGe⟩ := hSt_ev p hp
        refine ⟨F + G, Finset.mem_image.mpr ⟨(F, G), Finset.mem_product.mpr ⟨hF, hG⟩, rfl⟩, ?_⟩
        rw [Nat.cast_add, hFe, hGe, Polynomial.eval_add]
  | mul s t ihs iht =>
    unfold HasRepertoire at ihs iht ⊢
    simp only [eval, valAlg_mul, natAlg_mul]
    cases hs : eval valAlg env s <;> cases ht : eval valAlg env t <;> rw [hs] at ihs <;> rw [ht] at iht
    · simp only [WithTop.top_add]
      intro p hp; rw [ihs p hp, zero_mul]
    · simp only [WithTop.top_add]
      intro p hp; rw [ihs p hp, zero_mul]
    · simp only [WithTop.add_top]
      intro p hp; rw [iht p hp, mul_zero]
    · rename_i m₁ m₂
      change ∃ S : Finset (Polynomial ℚ),
        (∀ F ∈ S, PosOnPos F ∧ F.natTrailingDegree = m₁ + m₂) ∧
        ∀ p : ℕ, 0 < p → ∃ F ∈ S, ((eval natAlg (primeEnv env p) s * eval natAlg (primeEnv env p) t : ℕ) : ℚ) = F.eval (p : ℚ)
      obtain ⟨Ss, hSs, hSs_ev⟩ := ihs
      obtain ⟨St, hSt, hSt_ev⟩ := iht
      refine ⟨(Ss ×ˢ St).image (fun fg => fg.1 * fg.2), ?_, ?_⟩
      · intro K hK
        rcases Finset.mem_image.mp hK with ⟨⟨F, G⟩, hFG, rfl⟩
        rcases Finset.mem_product.mp hFG with ⟨hF, hG⟩
        refine ⟨posOnPos_mul (hSs F hF).1 (hSt G hG).1, ?_⟩
        rw [Polynomial.natTrailingDegree_mul (posOnPos_ne_zero (hSs F hF).1)
              (posOnPos_ne_zero (hSt G hG).1), (hSs F hF).2, (hSt G hG).2]
      · intro p hp
        obtain ⟨F, hF, hFe⟩ := hSs_ev p hp
        obtain ⟨G, hG, hGe⟩ := hSt_ev p hp
        refine ⟨F * G, Finset.mem_image.mpr ⟨(F, G), Finset.mem_product.mpr ⟨hF, hG⟩, rfl⟩, ?_⟩
        rw [Nat.cast_mul, hFe, hGe, Polynomial.eval_mul]
  | gcd s t ihs iht =>
    unfold HasRepertoire at ihs iht ⊢
    simp only [eval, valAlg_gcd, natAlg_gcd]
    cases hs : eval valAlg env s <;> cases ht : eval valAlg env t <;> rw [hs] at ihs <;> rw [ht] at iht
    · simp only [min_top_left]
      intro p hp; rw [ihs p hp, iht p hp]; simp
    · simp only [min_top_left]
      obtain ⟨St, hSt, hSt_ev⟩ := iht
      refine ⟨St, hSt, fun p hp => ?_⟩
      rw [ihs p hp, Nat.gcd_zero_left]
      exact hSt_ev p hp
    · simp only [min_top_right]
      obtain ⟨Ss, hSs, hSs_ev⟩ := ihs
      refine ⟨Ss, hSs, fun p hp => ?_⟩
      rw [iht p hp, Nat.gcd_zero_right]
      exact hSs_ev p hp
    · rename_i m₁ m₂
      change ∃ S : Finset (Polynomial ℚ),
        (∀ F ∈ S, PosOnPos F ∧ F.natTrailingDegree = min m₁ m₂) ∧
        ∀ p : ℕ, 0 < p → ∃ F ∈ S, ((Nat.gcd (eval natAlg (primeEnv env p) s) (eval natAlg (primeEnv env p) t) : ℕ) : ℚ) = F.eval (p : ℚ)
      obtain ⟨Ss, hSs, hSs_ev⟩ := ihs
      obtain ⟨St, hSt, hSt_ev⟩ := iht
      let getSg : Polynomial ℚ × Polynomial ℚ → Finset (Polynomial ℚ) := fun fg =>
        if h : PosOnPos fg.1 ∧ PosOnPos fg.2 then
          (posOnPos_gcd_lcm_repertoire h.1 h.2).choose
        else ∅
      refine ⟨(Ss ×ˢ St).biUnion getSg, ?_, ?_⟩
      · intro K hK
        rcases Finset.mem_biUnion.mp hK with ⟨⟨F, G⟩, hFG, hK'⟩
        rcases Finset.mem_product.mp hFG with ⟨hF, hG⟩
        have hpos : PosOnPos F ∧ PosOnPos G := ⟨(hSs F hF).1, (hSt G hG).1⟩
        simp only [getSg, dif_pos hpos] at hK'
        have hspec := (posOnPos_gcd_lcm_repertoire hpos.1 hpos.2).choose_spec.choose_spec.1 K hK'
        rw [(hSs F hF).2, (hSt G hG).2] at hspec
        exact hspec
      · intro p hp
        obtain ⟨F, hF, hFe⟩ := hSs_ev p hp
        obtain ⟨G, hG, hGe⟩ := hSt_ev p hp
        have hpos : PosOnPos F ∧ PosOnPos G := ⟨(hSs F hF).1, (hSt G hG).1⟩
        have hspec := (posOnPos_gcd_lcm_repertoire hpos.1 hpos.2).choose_spec.choose_spec.2.2
          p _ _ hp hFe hGe
        obtain ⟨K, hK, hKe⟩ := hspec.1
        refine ⟨K, Finset.mem_biUnion.mpr ⟨(F, G), Finset.mem_product.mpr ⟨hF, hG⟩, ?_⟩, hKe⟩
        simp only [getSg, dif_pos hpos]
        exact hK
  | lcm s t ihs iht =>
    unfold HasRepertoire at ihs iht ⊢
    simp only [eval, valAlg_lcm, natAlg_lcm]
    cases hs : eval valAlg env s <;> cases ht : eval valAlg env t <;> rw [hs] at ihs <;> rw [ht] at iht
    · simp only [max_top_left]
      intro p hp; rw [ihs p hp]; simp
    · simp only [max_top_left]
      intro p hp; rw [ihs p hp]; simp
    · simp only [max_top_right]
      intro p hp; rw [iht p hp]; simp
    · rename_i m₁ m₂
      change ∃ S : Finset (Polynomial ℚ),
        (∀ F ∈ S, PosOnPos F ∧ F.natTrailingDegree = max m₁ m₂) ∧
        ∀ p : ℕ, 0 < p → ∃ F ∈ S, ((Nat.lcm (eval natAlg (primeEnv env p) s) (eval natAlg (primeEnv env p) t) : ℕ) : ℚ) = F.eval (p : ℚ)
      obtain ⟨Ss, hSs, hSs_ev⟩ := ihs
      obtain ⟨St, hSt, hSt_ev⟩ := iht
      let getSl : Polynomial ℚ × Polynomial ℚ → Finset (Polynomial ℚ) := fun fg =>
        if h : PosOnPos fg.1 ∧ PosOnPos fg.2 then
          (posOnPos_gcd_lcm_repertoire h.1 h.2).choose_spec.choose
        else ∅
      refine ⟨(Ss ×ˢ St).biUnion getSl, ?_, ?_⟩
      · intro K hK
        rcases Finset.mem_biUnion.mp hK with ⟨⟨F, G⟩, hFG, hK'⟩
        rcases Finset.mem_product.mp hFG with ⟨hF, hG⟩
        have hpos : PosOnPos F ∧ PosOnPos G := ⟨(hSs F hF).1, (hSt G hG).1⟩
        simp only [getSl, dif_pos hpos] at hK'
        have hspec := (posOnPos_gcd_lcm_repertoire hpos.1 hpos.2).choose_spec.choose_spec.2.1 K hK'
        rw [(hSs F hF).2, (hSt G hG).2] at hspec
        exact hspec
      · intro p hp
        obtain ⟨F, hF, hFe⟩ := hSs_ev p hp
        obtain ⟨G, hG, hGe⟩ := hSt_ev p hp
        have hpos : PosOnPos F ∧ PosOnPos G := ⟨(hSs F hF).1, (hSt G hG).1⟩
        have hspec := (posOnPos_gcd_lcm_repertoire hpos.1 hpos.2).choose_spec.choose_spec.2.2
          p _ _ hp hFe hGe
        obtain ⟨K, hK, hKe⟩ := hspec.2
        refine ⟨K, Finset.mem_biUnion.mpr ⟨(F, G), Finset.mem_product.mpr ⟨hF, hG⟩, ?_⟩, hKe⟩
        simp only [getSl, dif_pos hpos]
        exact hK

theorem valAlg_satisfies_of_natAlg (e : Term × Term) (h : Satisfies natAlg e) :
    Satisfies valAlg e := by
  classical
  intro env
  have hr1 := term_hasRepertoire env e.1
  have hr2 := term_hasRepertoire env e.2
  unfold HasRepertoire at hr1 hr2
  cases h1 : eval valAlg env e.1 with
  | top =>
    rw [h1] at hr1
    cases h2 : eval valAlg env e.2 with
    | top => rfl
    | coe m₂ =>
      rw [h2] at hr2
      exfalso
      obtain ⟨S2, hS2, hS2_ev⟩ := hr2
      obtain ⟨F, hF, hFe⟩ := hS2_ev 2 (by norm_num)
      have heq := h (primeEnv env 2)
      rw [hr1 2 (by norm_num)] at heq
      rw [← heq] at hFe
      simp only [Nat.cast_zero, Nat.cast_ofNat] at hFe
      have hpos := posOnPos_eval_rat_pos (hS2 F hF).1 (by norm_num : (0 : ℚ) < 2)
      linarith
  | coe m₁ =>
    rw [h1] at hr1
    cases h2 : eval valAlg env e.2 with
    | top =>
      rw [h2] at hr2
      exfalso
      obtain ⟨S1, hS1, hS1_ev⟩ := hr1
      obtain ⟨F, hF, hFe⟩ := hS1_ev 2 (by norm_num)
      have heq := h (primeEnv env 2)
      rw [hr2 2 (by norm_num)] at heq
      rw [heq] at hFe
      simp only [Nat.cast_zero, Nat.cast_ofNat] at hFe
      have hpos := posOnPos_eval_rat_pos (hS1 F hF).1 (by norm_num : (0 : ℚ) < 2)
      linarith
    | coe m₂ =>
      rw [h2] at hr2
      congr 1
      obtain ⟨S1, hS1, hS1_ev⟩ := hr1
      obtain ⟨S2, hS2, hS2_ev⟩ := hr2
      let getP : Polynomial ℚ → ℕ := fun F =>
        if hpos : PosOnPos F then (posOnPos_padicValNat hpos).choose else 0
      let P₀ := (S1 ∪ S2).sup getP
      obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max P₀ 2)
      have hp_pos : 0 < p := hp_prime.pos
      obtain ⟨F1, hF1, hF1e⟩ := hS1_ev p hp_pos
      obtain ⟨F2, hF2, hF2e⟩ := hS2_ev p hp_pos
      have hp1 : getP F1 ≤ p :=
        le_trans (Finset.le_sup (Finset.mem_union_left S2 hF1)) (le_trans (le_max_left _ _) hp_ge)
      have hp2 : getP F2 ≤ p :=
        le_trans (Finset.le_sup (Finset.mem_union_right S1 hF2)) (le_trans (le_max_left _ _) hp_ge)
      simp only [getP, dif_pos (hS1 F1 hF1).1] at hp1
      simp only [getP, dif_pos (hS2 F2 hF2).1] at hp2
      have hv1 := ((posOnPos_padicValNat (hS1 F1 hF1).1).choose_spec p _ hp_prime hp1 hF1e).2
      have hv2 := ((posOnPos_padicValNat (hS2 F2 hF2).1).choose_spec p _ hp_prime hp2 hF2e).2
      rw [(hS1 F1 hF1).2] at hv1
      rw [(hS2 F2 hF2).2] at hv2
      rw [← hv1, ← hv2, h (primeEnv env p)]

/-! ### Section 2: Fourier-Motzkin Rational Farkas Lemma -/

def dotQ {n : ℕ} (u w : Fin n → ℚ) : ℚ := ∑ i : Fin n, u i * w i

def IsNonnegComb {n : ℕ} (L : List (Fin n → ℚ)) (v : Fin n → ℚ) : Prop :=
  ∃ c : Fin L.length → ℚ, (∀ i, 0 ≤ c i) ∧ ∀ j, v j = ∑ i, c i * (L.get i) j

def IsStrictComb {n : ℕ} (L : List (Fin n → ℚ)) (v : Fin n → ℚ) : Prop :=
  ∃ c : Fin L.length → ℚ, (∀ i, 0 ≤ c i) ∧ (∃ i, 0 < c i) ∧ ∀ j, v j = ∑ i, c i * (L.get i) j

lemma isNonnegComb_zero {n : ℕ} (L : List (Fin n → ℚ)) : IsNonnegComb L 0 :=
  ⟨fun _ => 0, fun _ => le_rfl, fun _ => by simp⟩

lemma isNonnegComb_mem {n : ℕ} {L : List (Fin n → ℚ)} {u : Fin n → ℚ} (h : u ∈ L) :
    IsNonnegComb L u := by
  classical
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp h
  refine ⟨fun k => if k = i then 1 else 0, fun k => by dsimp only; split_ifs <;> norm_num, fun j => ?_⟩
  simp

lemma isStrictComb_mem {n : ℕ} {L : List (Fin n → ℚ)} {u : Fin n → ℚ} (h : u ∈ L) :
    IsStrictComb L u := by
  classical
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp h
  refine ⟨fun k => if k = i then 1 else 0, fun k => by dsimp only; split_ifs <;> norm_num,
    ⟨i, by simp⟩, fun j => ?_⟩
  simp

lemma isNonnegComb_smul {n : ℕ} {L : List (Fin n → ℚ)} {v : Fin n → ℚ} {q : ℚ}
    (hq : 0 ≤ q) (h : IsNonnegComb L v) : IsNonnegComb L (q • v) := by
  obtain ⟨c, hc, hv⟩ := h
  refine ⟨fun i => q * c i, fun i => mul_nonneg hq (hc i), fun j => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, hv j, Finset.mul_sum, mul_assoc]

lemma isStrictComb_smul {n : ℕ} {L : List (Fin n → ℚ)} {v : Fin n → ℚ} {q : ℚ}
    (hq : 0 < q) (h : IsStrictComb L v) : IsStrictComb L (q • v) := by
  obtain ⟨c, hc, ⟨i₀, hi₀⟩, hv⟩ := h
  refine ⟨fun i => q * c i, fun i => mul_nonneg hq.le (hc i), ⟨i₀, mul_pos hq hi₀⟩, fun j => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, hv j, Finset.mul_sum, mul_assoc]

lemma isNonnegComb_add {n : ℕ} {L : List (Fin n → ℚ)} {v₁ v₂ : Fin n → ℚ}
    (h₁ : IsNonnegComb L v₁) (h₂ : IsNonnegComb L v₂) : IsNonnegComb L (v₁ + v₂) := by
  obtain ⟨c₁, hc₁, hv₁⟩ := h₁
  obtain ⟨c₂, hc₂, hv₂⟩ := h₂
  refine ⟨fun i => c₁ i + c₂ i, fun i => add_nonneg (hc₁ i) (hc₂ i), fun j => ?_⟩
  simp only [Pi.add_apply, hv₁ j, hv₂ j, add_mul, Finset.sum_add_distrib]

lemma isStrictComb_add_nonneg {n : ℕ} {L : List (Fin n → ℚ)} {v₁ v₂ : Fin n → ℚ}
    (h₁ : IsStrictComb L v₁) (h₂ : IsNonnegComb L v₂) : IsStrictComb L (v₁ + v₂) := by
  obtain ⟨c₁, hc₁, ⟨i₀, hi₀⟩, hv₁⟩ := h₁
  obtain ⟨c₂, hc₂, hv₂⟩ := h₂
  refine ⟨fun i => c₁ i + c₂ i, fun i => add_nonneg (hc₁ i) (hc₂ i),
    ⟨i₀, add_pos_of_pos_of_nonneg hi₀ (hc₂ i₀)⟩, fun j => ?_⟩
  simp only [Pi.add_apply, hv₁ j, hv₂ j, add_mul, Finset.sum_add_distrib]

lemma isStrictComb_nonneg_add {n : ℕ} {L : List (Fin n → ℚ)} {v₁ v₂ : Fin n → ℚ}
    (h₁ : IsNonnegComb L v₁) (h₂ : IsStrictComb L v₂) : IsStrictComb L (v₁ + v₂) := by
  rw [add_comm]
  exact isStrictComb_add_nonneg h₂ h₁

lemma isNonnegComb_of_finset {n : ℕ} {L : List (Fin n → ℚ)} {ι : Type*} (s : Finset ι)
    (f : ι → Fin n → ℚ) (hf : ∀ i ∈ s, IsNonnegComb L (f i)) :
    IsNonnegComb L (fun j => ∑ i ∈ s, f i j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa [Pi.zero_def] using isNonnegComb_zero L
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun j => ∑ i ∈ insert a s, f i j) = f a + (fun j => ∑ i ∈ s, f i j) := by
      ext j; simp [Finset.sum_insert ha]
    rw [heq]
    exact isNonnegComb_add h1 h2

lemma isNonnegComb_of_strict {n : ℕ} {L : List (Fin n → ℚ)} {v : Fin n → ℚ}
    (h : IsStrictComb L v) : IsNonnegComb L v :=
  let ⟨c, hc, _, hv⟩ := h
  ⟨c, hc, hv⟩

lemma exists_between_rat (Lns Lst Uns Ust : List ℚ)
    (hnn : ∀ l ∈ Lns, ∀ r ∈ Uns, l ≤ r)
    (hns : ∀ l ∈ Lns, ∀ r ∈ Ust, l < r)
    (hsn : ∀ l ∈ Lst, ∀ r ∈ Uns, l < r)
    (hss : ∀ l ∈ Lst, ∀ r ∈ Ust, l < r) :
    ∃ x : ℚ, (∀ l ∈ Lns, l ≤ x) ∧ (∀ l ∈ Lst, l < x) ∧
      (∀ r ∈ Uns, x ≤ r) ∧ (∀ r ∈ Ust, x < r) := by
  classical
  -- Reduce to finite max on lower bounds and finite min on upper bounds
  have list_max : ∀ (L : List ℚ), L ≠ [] → ∃ m ∈ L, ∀ l ∈ L, l ≤ m := by
    intro L hne
    induction L with
    | nil => exact False.elim (hne rfl)
    | cons a t ih =>
      cases t with
      | nil => exact ⟨a, by simp, fun l hl => by simp only [List.mem_singleton] at hl; rw [hl]⟩
      | cons b t' =>
        obtain ⟨m, hm, hle⟩ := ih (by simp)
        by_cases ham : a ≤ m
        · exact ⟨m, List.mem_cons_of_mem a hm, fun l hl => by
            rcases List.mem_cons.mp hl with rfl | hlt; exact ham; exact hle l hlt⟩
        · exact ⟨a, List.mem_cons_self, fun l hl => by
            rcases List.mem_cons.mp hl with rfl | hlt; exact le_rfl; exact le_trans (hle l hlt) (le_of_not_ge ham)⟩
  have list_min : ∀ (U : List ℚ), U ≠ [] → ∃ m ∈ U, ∀ r ∈ U, m ≤ r := by
    intro U hne
    induction U with
    | nil => exact False.elim (hne rfl)
    | cons a t ih =>
      cases t with
      | nil => exact ⟨a, by simp, fun r hr => by simp only [List.mem_singleton] at hr; rw [hr]⟩
      | cons b t' =>
        obtain ⟨m, hm, hge⟩ := ih (by simp)
        by_cases ham : a ≤ m
        · exact ⟨a, List.mem_cons_self, fun r hr => by
            rcases List.mem_cons.mp hr with rfl | hrt; exact le_rfl; exact le_trans ham (hge r hrt)⟩
        · exact ⟨m, List.mem_cons_of_mem a hm, fun r hr => by
            rcases List.mem_cons.mp hr with rfl | hrt; exact le_of_not_ge ham; exact hge r hrt⟩
  let Lall := Lns ++ Lst
  let Uall := Uns ++ Ust
  by_cases hL : Lall = []
  · have hLns : Lns = [] := by
      cases Lns with | nil => rfl | cons a t => simp [Lall] at hL
    have hLst : Lst = [] := by
      cases Lst with | nil => rfl | cons a t => simp [Lall] at hL
    by_cases hU : Uall = []
    · have hUns : Uns = [] := by
        cases Uns with | nil => rfl | cons a t => simp [Uall] at hU
      have hUst : Ust = [] := by
        cases Ust with | nil => rfl | cons a t => simp [Uall] at hU
      exact ⟨0, by simp [hLns], by simp [hLst], by simp [hUns], by simp [hUst]⟩
    · obtain ⟨u, _, hu⟩ := list_min Uall hU
      refine ⟨u - 1, by simp [hLns], by simp [hLst], ?_, ?_⟩
      · intro r hr; have := hu r (List.mem_append_left _ hr); linarith
      · intro r hr; have := hu r (List.mem_append_right _ hr); linarith
  · obtain ⟨l, hl_mem, hl⟩ := list_max Lall hL
    by_cases hU : Uall = []
    · have hUns : Uns = [] := by
        cases Uns with | nil => rfl | cons a t => simp [Uall] at hU
      have hUst : Ust = [] := by
        cases Ust with | nil => rfl | cons a t => simp [Uall] at hU
      refine ⟨l + 1, ?_, ?_, by simp [hUns], by simp [hUst]⟩
      · intro a ha; have := hl a (List.mem_append_left _ ha); linarith
      · intro a ha; have := hl a (List.mem_append_right _ ha); linarith
    · obtain ⟨u, hu_mem, hu⟩ := list_min Uall hU
      by_cases heq : l = u
      · -- Then l cannot be in Lst and u cannot be in Ust!
        refine ⟨l, ?_, ?_, ?_, ?_⟩
        · intro a ha; exact hl a (List.mem_append_left _ ha)
        · intro a ha
          have hal : a ≤ l := hl a (List.mem_append_right _ ha)
          rcases List.mem_append.mp hu_mem with hu_ns | hu_st
          · have : a < u := hsn a ha u hu_ns
            linarith
          · have : a < u := hss a ha u hu_st
            linarith
        · intro r hr; have := hu r (List.mem_append_left _ hr); linarith
        · intro r hr
          rcases List.mem_append.mp hl_mem with hl_ns | hl_st
          · exact hns l hl_ns r hr
          · exact hss l hl_st r hr
      · have hlu : l < u := by
          have hle : l ≤ u := by
            rcases List.mem_append.mp hl_mem with hl_ns | hl_st <;>
            rcases List.mem_append.mp hu_mem with hu_ns | hu_st
            · exact hnn l hl_ns u hu_ns
            · exact (hns l hl_ns u hu_st).le
            · exact (hsn l hl_st u hu_ns).le
            · exact (hss l hl_st u hu_st).le
          exact lt_of_le_of_ne hle heq
        refine ⟨(l + u) / 2, ?_, ?_, ?_, ?_⟩
        · intro a ha; have := hl a (List.mem_append_left _ ha); linarith
        · intro a ha; have := hl a (List.mem_append_right _ ha); linarith
        · intro r hr; have := hu r (List.mem_append_left _ hr); linarith
        · intro r hr; have := hu r (List.mem_append_right _ hr); linarith

def tailVec {n : ℕ} (u : Fin (n + 1) → ℚ) : Fin n → ℚ := fun i => u i.succ

lemma dotQ_cons {n : ℕ} (u : Fin (n + 1) → ℚ) (x : ℚ) (w : Fin n → ℚ) :
    dotQ u (Fin.cons x w) = u 0 * x + dotQ (tailVec u) w := by
  simp [dotQ, Fin.sum_univ_succ, tailVec]

def combVec {n : ℕ} (u v : Fin (n + 1) → ℚ) : Fin (n + 1) → ℚ :=
  (-v 0) • u + (u 0) • v

lemma combVec_zero {n : ℕ} (u v : Fin (n + 1) → ℚ) : combVec u v 0 = 0 := by
  simp [combVec]; ring

theorem motzkin : ∀ {n : ℕ} (A B : List (Fin n → ℚ)),
    (¬ ∃ w : Fin n → ℚ, (∀ u ∈ A, 0 ≤ dotQ u w) ∧ (∀ v ∈ B, 0 < dotQ v w)) →
    ∃ vA vB : Fin n → ℚ, IsNonnegComb A vA ∧ IsStrictComb B vB ∧ vA + vB = 0 := by
  intro n
  induction n with
  | zero =>
    intro A B hno
    cases B with
    | nil =>
      exfalso
      apply hno
      refine ⟨Fin.elim0, fun u _ => ?_, fun v hv => by simp at hv⟩
      simp [dotQ]
    | cons v t =>
      refine ⟨0, v, isNonnegComb_zero A, isStrictComb_mem List.mem_cons_self, ?_⟩
      ext i; exact Fin.elim0 i
  | succ n ih =>
    intro A B hno
    let Az := A.filter (fun u => decide (u 0 = 0))
    let Ap := A.filter (fun u => decide (0 < u 0))
    let An := A.filter (fun u => decide (u 0 < 0))
    let Bz := B.filter (fun u => decide (u 0 = 0))
    let Bp := B.filter (fun u => decide (0 < u 0))
    let Bn := B.filter (fun u => decide (u 0 < 0))
    let A' : List (Fin n → ℚ) :=
      Az.map tailVec ++ Ap.flatMap (fun u => An.map (fun v => tailVec (combVec u v)))
    let B' : List (Fin n → ℚ) :=
      Bz.map tailVec ++
      Ap.flatMap (fun u => Bn.map (fun v => tailVec (combVec u v))) ++
      Bp.flatMap (fun u => An.map (fun v => tailVec (combVec u v))) ++
      Bp.flatMap (fun u => Bn.map (fun v => tailVec (combVec u v)))
    have hno' : ¬ ∃ w' : Fin n → ℚ, (∀ u ∈ A', 0 ≤ dotQ u w') ∧ (∀ v ∈ B', 0 < dotQ v w') := by
      rintro ⟨w', hA', hB'⟩
      let Lns := Ap.map (fun u => -(dotQ (tailVec u) w') / u 0)
      let Lst := Bp.map (fun u => -(dotQ (tailVec u) w') / u 0)
      let Uns := An.map (fun v => -(dotQ (tailVec v) w') / v 0)
      let Ust := Bn.map (fun v => -(dotQ (tailVec v) w') / v 0)
      have hdot_comb : ∀ u v : Fin (n + 1) → ℚ,
          dotQ (tailVec (combVec u v)) w' =
            (-v 0) * dotQ (tailVec u) w' + (u 0) * dotQ (tailVec v) w' := by
        intro u v
        simp only [dotQ, tailVec, combVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h_ineq_le : ∀ u v : Fin (n + 1) → ℚ, 0 < u 0 → v 0 < 0 →
          0 ≤ dotQ (tailVec (combVec u v)) w' →
          -(dotQ (tailVec u) w') / u 0 ≤ -(dotQ (tailVec v) w') / v 0 := by
        intro u v hu hv hc
        rw [hdot_comb] at hc
        have hnv : 0 < -v 0 := by linarith
        rw [div_le_iff₀ hu]
        have hmul : (-(dotQ (tailVec v) w') / v 0) * u 0 =
            ((dotQ (tailVec v) w') * u 0) / (-v 0) := by
          have hvne : v 0 ≠ 0 := hv.ne
          field_simp [hvne]
        rw [hmul, le_div_iff₀ hnv]
        linarith
      have h_ineq_lt : ∀ u v : Fin (n + 1) → ℚ, 0 < u 0 → v 0 < 0 →
          0 < dotQ (tailVec (combVec u v)) w' →
          -(dotQ (tailVec u) w') / u 0 < -(dotQ (tailVec v) w') / v 0 := by
        intro u v hu hv hc
        rw [hdot_comb] at hc
        have hnv : 0 < -v 0 := by linarith
        rw [div_lt_iff₀ hu]
        have hmul : (-(dotQ (tailVec v) w') / v 0) * u 0 =
            ((dotQ (tailVec v) w') * u 0) / (-v 0) := by
          have hvne : v 0 ≠ 0 := hv.ne
          field_simp [hvne]
        rw [hmul, lt_div_iff₀ hnv]
        linarith
      obtain ⟨x, hxLns, hxLst, hxUns, hxUst⟩ := exists_between_rat Lns Lst Uns Ust
        (by
          intro l hl r hr
          rcases List.mem_map.mp hl with ⟨u, hu, rfl⟩
          rcases List.mem_map.mp hr with ⟨v, hv, rfl⟩
          have hu_pos : 0 < u 0 := of_decide_eq_true (List.mem_filter.mp hu).2
          have hv_neg : v 0 < 0 := of_decide_eq_true (List.mem_filter.mp hv).2
          have hmem : tailVec (combVec u v) ∈ A' :=
            List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨v, hv, rfl⟩⟩)
          exact h_ineq_le u v hu_pos hv_neg (hA' _ hmem))
        (by
          intro l hl r hr
          rcases List.mem_map.mp hl with ⟨u, hu, rfl⟩
          rcases List.mem_map.mp hr with ⟨v, hv, rfl⟩
          have hu_pos : 0 < u 0 := of_decide_eq_true (List.mem_filter.mp hu).2
          have hv_neg : v 0 < 0 := of_decide_eq_true (List.mem_filter.mp hv).2
          have hmem : tailVec (combVec u v) ∈ B' := by
            simp only [B', List.mem_append, List.mem_flatMap, List.mem_map]
            left; left; right; exact ⟨u, hu, v, hv, rfl⟩
          exact h_ineq_lt u v hu_pos hv_neg (hB' _ hmem))
        (by
          intro l hl r hr
          rcases List.mem_map.mp hl with ⟨u, hu, rfl⟩
          rcases List.mem_map.mp hr with ⟨v, hv, rfl⟩
          have hu_pos : 0 < u 0 := of_decide_eq_true (List.mem_filter.mp hu).2
          have hv_neg : v 0 < 0 := of_decide_eq_true (List.mem_filter.mp hv).2
          have hmem : tailVec (combVec u v) ∈ B' := by
            simp only [B', List.mem_append, List.mem_flatMap, List.mem_map]
            left; right; exact ⟨u, hu, v, hv, rfl⟩
          exact h_ineq_lt u v hu_pos hv_neg (hB' _ hmem))
        (by
          intro l hl r hr
          rcases List.mem_map.mp hl with ⟨u, hu, rfl⟩
          rcases List.mem_map.mp hr with ⟨v, hv, rfl⟩
          have hu_pos : 0 < u 0 := of_decide_eq_true (List.mem_filter.mp hu).2
          have hv_neg : v 0 < 0 := of_decide_eq_true (List.mem_filter.mp hv).2
          have hmem : tailVec (combVec u v) ∈ B' := by
            simp only [B', List.mem_append, List.mem_flatMap, List.mem_map]
            right; exact ⟨u, hu, v, hv, rfl⟩
          exact h_ineq_lt u v hu_pos hv_neg (hB' _ hmem))
      apply hno
      refine ⟨Fin.cons x w', ?_, ?_⟩
      · intro u hu
        rw [dotQ_cons]
        rcases lt_trichotomy (u 0) 0 with hlt | heq | hgt
        · have hu_mem : u ∈ An := List.mem_filter.mpr ⟨hu, decide_eq_true hlt⟩
          have hle := hxUns _ (List.mem_map.mpr ⟨u, hu_mem, rfl⟩)
          have hneg : 0 < -u 0 := by linarith
          have h1 : x * (-u 0) ≤ dotQ (tailVec u) w' := by
            have heq' : -(dotQ (tailVec u) w') / u 0 = dotQ (tailVec u) w' / (-u 0) := by
              field_simp [hlt.ne]
            rw [heq', le_div_iff₀ hneg] at hle
            exact hle
          linarith
        · rw [heq, zero_mul, zero_add]
          have hu_mem : u ∈ Az := List.mem_filter.mpr ⟨hu, decide_eq_true heq⟩
          exact hA' _ (List.mem_append_left _ (List.mem_map.mpr ⟨u, hu_mem, rfl⟩))
        · have hu_mem : u ∈ Ap := List.mem_filter.mpr ⟨hu, decide_eq_true hgt⟩
          have hle := hxLns _ (List.mem_map.mpr ⟨u, hu_mem, rfl⟩)
          rw [div_le_iff₀ hgt] at hle
          linarith
      · intro v hv
        rw [dotQ_cons]
        rcases lt_trichotomy (v 0) 0 with hlt | heq | hgt
        · have hv_mem : v ∈ Bn := List.mem_filter.mpr ⟨hv, decide_eq_true hlt⟩
          have hlt' := hxUst _ (List.mem_map.mpr ⟨v, hv_mem, rfl⟩)
          have hneg : 0 < -v 0 := by linarith
          have h1 : x * (-v 0) < dotQ (tailVec v) w' := by
            have heq' : -(dotQ (tailVec v) w') / v 0 = dotQ (tailVec v) w' / (-v 0) := by
              field_simp [hlt.ne]
            rw [heq', lt_div_iff₀ hneg] at hlt'
            exact hlt'
          linarith
        · rw [heq, zero_mul, zero_add]
          have hv_mem : v ∈ Bz := List.mem_filter.mpr ⟨hv, decide_eq_true heq⟩
          have hmem : tailVec v ∈ B' := by
            simp only [B', List.mem_append, List.mem_map]
            left; left; left; exact ⟨v, hv_mem, rfl⟩
          exact hB' _ hmem
        · have hv_mem : v ∈ Bp := List.mem_filter.mpr ⟨hv, decide_eq_true hgt⟩
          have hlt' := hxLst _ (List.mem_map.mpr ⟨v, hv_mem, rfl⟩)
          rw [div_lt_iff₀ hgt] at hlt'
          linarith
    obtain ⟨vA', vB', hvA', hvB', hsum'⟩ := ih A' B' hno'
    -- Lift every vector in A' to a nonnegative comb of A with 0th coord 0
    have liftA' : ∀ u' ∈ A', ∃ U : Fin (n + 1) → ℚ,
        U 0 = 0 ∧ tailVec U = u' ∧ IsNonnegComb A U := by
      intro u' hu'
      rcases List.mem_append.mp hu' with hz | hpn
      · rcases List.mem_map.mp hz with ⟨u, hu, rfl⟩
        exact ⟨u, of_decide_eq_true (List.mem_filter.mp hu).2, rfl,
          isNonnegComb_mem (List.mem_filter.mp hu).1⟩
      · rcases List.mem_flatMap.mp hpn with ⟨u, hu, hvn⟩
        rcases List.mem_map.mp hvn with ⟨v, hv, rfl⟩
        have hu_pos : 0 < u 0 := of_decide_eq_true (List.mem_filter.mp hu).2
        have hv_neg : v 0 < 0 := of_decide_eq_true (List.mem_filter.mp hv).2
        refine ⟨combVec u v, combVec_zero u v, rfl, ?_⟩
        exact isNonnegComb_add
          (isNonnegComb_smul (by linarith) (isNonnegComb_mem (List.mem_filter.mp hu).1))
          (isNonnegComb_smul hu_pos.le (isNonnegComb_mem (List.mem_filter.mp hv).1))
    -- Lift every vector in B' to (UA + UB) with 0th coord 0, UA nonneg comb of A, UB strict comb of B
    have liftB' : ∀ v' ∈ B', ∃ UA UB : Fin (n + 1) → ℚ,
        (UA + UB) 0 = 0 ∧ tailVec (UA + UB) = v' ∧ IsNonnegComb A UA ∧ IsStrictComb B UB := by
      intro v' hv'
      simp only [B', List.mem_append, List.mem_map, List.mem_flatMap] at hv'
      rcases hv' with ((⟨v, hv, rfl⟩ | ⟨u, hu, v, hv, rfl⟩) | ⟨u, hu, v, hv, rfl⟩) | ⟨u, hu, v, hv, rfl⟩
      · refine ⟨0, v, by simp [of_decide_eq_true (List.mem_filter.mp hv).2], by ext j; simp [tailVec],
          isNonnegComb_zero A, isStrictComb_mem (List.mem_filter.mp hv).1⟩
      · have hu_pos : 0 < u 0 := of_decide_eq_true (List.mem_filter.mp hu).2
        have hv_neg : v 0 < 0 := of_decide_eq_true (List.mem_filter.mp hv).2
        refine ⟨(-v 0) • u, (u 0) • v, combVec_zero u v, rfl,
          isNonnegComb_smul (by linarith) (isNonnegComb_mem (List.mem_filter.mp hu).1),
          isStrictComb_smul hu_pos (isStrictComb_mem (List.mem_filter.mp hv).1)⟩
      · have hu_pos : 0 < u 0 := of_decide_eq_true (List.mem_filter.mp hu).2
        have hv_neg : v 0 < 0 := of_decide_eq_true (List.mem_filter.mp hv).2
        refine ⟨(u 0) • v, (-v 0) • u, by simp; ring, by ext j; simp [tailVec, combVec]; ring,
          isNonnegComb_smul hu_pos.le (isNonnegComb_mem (List.mem_filter.mp hv).1),
          isStrictComb_smul (by linarith) (isStrictComb_mem (List.mem_filter.mp hu).1)⟩
      · have hu_pos : 0 < u 0 := of_decide_eq_true (List.mem_filter.mp hu).2
        have hv_neg : v 0 < 0 := of_decide_eq_true (List.mem_filter.mp hv).2
        refine ⟨0, combVec u v, by simp [combVec_zero], by ext j; simp [tailVec],
          isNonnegComb_zero A,
          isStrictComb_add_nonneg
            (isStrictComb_smul (by linarith) (isStrictComb_mem (List.mem_filter.mp hu).1))
            (isNonnegComb_smul hu_pos.le (isNonnegComb_mem (List.mem_filter.mp hv).1))⟩
    -- Assemble lifted combinations for vA' and vB'
    obtain ⟨cA, hcA, hvA'_eq⟩ := hvA'
    obtain ⟨cB, hcB, ⟨i₀, hi₀⟩, hvB'_eq⟩ := hvB'
    classical
    choose liftA_f hA0 hAtail hAcomb using fun i : Fin A'.length => liftA' (A'.get i) (List.get_mem _ i)
    choose liftBA_f liftBB_f hB0 hBtail hBAcomb hBBcomb using fun i : Fin B'.length => liftB' (B'.get i) (List.get_mem _ i)
    let vA₁ : Fin (n + 1) → ℚ := fun j => ∑ i : Fin A'.length, cA i * liftA_f i j
    let vA₂ : Fin (n + 1) → ℚ := fun j => ∑ i : Fin B'.length, cB i * liftBA_f i j
    let vB : Fin (n + 1) → ℚ := fun j => ∑ i : Fin B'.length, cB i * liftBB_f i j
    have hvA₁ : IsNonnegComb A vA₁ :=
      isNonnegComb_of_finset Finset.univ (fun i => cA i • liftA_f i)
        (fun i _ => isNonnegComb_smul (hcA i) (hAcomb i))
    have hvA₂ : IsNonnegComb A vA₂ :=
      isNonnegComb_of_finset Finset.univ (fun i => cB i • liftBA_f i)
        (fun i _ => isNonnegComb_smul (hcB i) (hBAcomb i))
    have hvB : IsStrictComb B vB := by
      have heq : vB = (cB i₀ • liftBB_f i₀) +
          (fun j => ∑ i ∈ Finset.univ.erase i₀, cB i * liftBB_f i j) := by
        ext j
        simp only [vB, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact (Finset.add_sum_erase Finset.univ (fun i => cB i * liftBB_f i j) (Finset.mem_univ i₀)).symm
      rw [heq]
      refine isStrictComb_add_nonneg (isStrictComb_smul hi₀ (hBBcomb i₀)) ?_
      exact isNonnegComb_of_finset (Finset.univ.erase i₀) (fun i => cB i • liftBB_f i)
        (fun i _ => isNonnegComb_smul (hcB i) (isNonnegComb_of_strict (hBBcomb i)))
    refine ⟨vA₁ + vA₂, vB, isNonnegComb_add hvA₁ hvA₂, hvB, ?_⟩
    ext j
    refine Fin.cases ?_ ?_ j
    · simp only [Pi.add_apply, Pi.zero_apply, vA₁, vA₂, vB]
      rw [add_assoc, ← Finset.sum_add_distrib]
      have h1 : ∑ i : Fin A'.length, cA i * liftA_f i 0 = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hA0 i, mul_zero]
      have h2 : ∑ i : Fin B'.length, (cB i * liftBA_f i 0 + cB i * liftBB_f i 0) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          have hb0 := hB0 i
          simp only [Pi.add_apply] at hb0
          rw [← mul_add, hb0, mul_zero]
      rw [h1, h2, zero_add]
    · intro k
      simp only [Pi.add_apply, Pi.zero_apply, vA₁, vA₂, vB]
      rw [add_assoc, ← Finset.sum_add_distrib]
      have h1 : ∑ i : Fin A'.length, cA i * liftA_f i k.succ = vA' k := by
        rw [hvA'_eq k]
        apply Finset.sum_congr rfl
        intro i _
        have := congrFun (hAtail i) k
        simpa [tailVec] using congrArg (cA i * ·) this
      have h2 : ∑ i : Fin B'.length, (cB i * liftBA_f i k.succ + cB i * liftBB_f i k.succ) = vB' k := by
        rw [hvB'_eq k]
        apply Finset.sum_congr rfl
        intro i _
        have := congrFun (hBtail i) k
        simp only [tailVec, Pi.add_apply] at this
        rw [← mul_add, this]
      rw [h1, h2]
      exact congrFun hsum' k

theorem farkas_nat {k : ℕ} (S T : List (Fin k → ℕ))
    (hvalid : ∀ x : Fin k → ℕ, ∃ s ∈ S, ∃ t ∈ T,
      (∑ m : Fin k, s m * x m) ≤ (∑ m : Fin k, t m * x m)) :
    ∃ (a : Fin S.length → ℕ) (b : Fin T.length → ℕ),
      (∑ i, a i = ∑ j, b j) ∧ (0 < ∑ i, a i) ∧
      ∀ m : Fin k, (∑ i, a i * (S.get i) m) ≤ (∑ j, b j * (T.get j) m) := by
  classical
  -- Construct vectors in Fin (k + 1) -> Q, where last coord is z (via Fin.snoc)
  let eA : Fin k → (Fin (k + 1) → ℚ) := fun m =>
    Fin.cons (0 : ℚ) (fun j : Fin k => if j = m then 1 else 0)
  let A : List (Fin (k + 1) → ℚ) := (List.finRange k).map eA
  let vecS : (Fin k → ℕ) → (Fin (k + 1) → ℚ) := fun s =>
    Fin.cons (-1 : ℚ) (fun m : Fin k => (s m : ℚ))
  let vecT : (Fin k → ℕ) → (Fin (k + 1) → ℚ) := fun t =>
    Fin.cons (1 : ℚ) (fun m : Fin k => -(t m : ℚ))
  let B : List (Fin (k + 1) → ℚ) := S.map vecS ++ T.map vecT
  have hno : ¬ ∃ w : Fin (k + 1) → ℚ, (∀ u ∈ A, 0 ≤ dotQ u w) ∧ (∀ v ∈ B, 0 < dotQ v w) := by
    rintro ⟨w, hA, hB⟩
    let z := w 0
    let xQ : Fin k → ℚ := fun m => w m.succ
    have hx_nonneg : ∀ m : Fin k, 0 ≤ xQ m := by
      intro m
      have hmem : eA m ∈ A := List.mem_map.mpr ⟨m, List.mem_finRange m, rfl⟩
      have hdot := hA _ hmem
      have heq : dotQ (eA m) w = xQ m := by
        simp [dotQ, Fin.sum_univ_succ, eA, xQ]
      rwa [heq] at hdot
    let D : ℕ := ∏ m : Fin k, (xQ m).den
    have hD_pos : 0 < D := Finset.prod_pos fun m _ => (xQ m).pos
    let xN : Fin k → ℕ := fun m => ((xQ m).num * (D / (xQ m).den : ℕ)).toNat
    have hxN_cast : ∀ m : Fin k, (xN m : ℚ) = (D : ℚ) * xQ m := by
      intro m
      have hnum_nonneg : 0 ≤ (xQ m).num := Rat.num_nonneg.mpr (hx_nonneg m)
      have hprod_nonneg : 0 ≤ (xQ m).num * ((D / (xQ m).den : ℕ) : ℤ) :=
        mul_nonneg hnum_nonneg (Int.natCast_nonneg _)
      have hto : (xN m : ℤ) = (xQ m).num * ((D / (xQ m).den : ℕ) : ℤ) :=
        Int.toNat_of_nonneg hprod_nonneg
      have htoQ : (xN m : ℚ) = ((xQ m).num : ℚ) * ((D / (xQ m).den : ℕ) : ℚ) := by
        rw [← Int.cast_natCast (R := ℚ) (xN m), hto, Int.cast_mul, Int.cast_natCast]
      rw [htoQ]
      have hdvd : (xQ m).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ m)
      have hmul : ((xQ m).den : ℚ) * ((D / (xQ m).den : ℕ) : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      have hq : xQ m * ((xQ m).den : ℚ) = ((xQ m).num : ℚ) := Rat.mul_den_eq_num (xQ m)
      calc ((xQ m).num : ℚ) * ((D / (xQ m).den : ℕ) : ℚ)
          = (xQ m * ((xQ m).den : ℚ)) * ((D / (xQ m).den : ℕ) : ℚ) := by rw [hq]
        _ = xQ m * (((xQ m).den : ℚ) * ((D / (xQ m).den : ℕ) : ℚ)) := by ring
        _ = (D : ℚ) * xQ m := by rw [hmul]; ring
    obtain ⟨s, hs, t, ht, hle⟩ := hvalid xN
    have hBs : 0 < dotQ (vecS s) w := hB _ (List.mem_append_left _ (List.mem_map.mpr ⟨s, hs, rfl⟩))
    have hBt : 0 < dotQ (vecT t) w := hB _ (List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩))
    have hds : dotQ (vecS s) w = -z + ∑ m : Fin k, (s m : ℚ) * xQ m := by
      simp [dotQ, Fin.sum_univ_succ, vecS, z, xQ]
    have hdt : dotQ (vecT t) w = z - ∑ m : Fin k, (t m : ℚ) * xQ m := by
      simp [dotQ, Fin.sum_univ_succ, vecT, z, xQ, sub_eq_add_neg, Finset.sum_neg_distrib]
    rw [hds] at hBs
    rw [hdt] at hBt
    have hltQ : ∑ m : Fin k, (t m : ℚ) * xQ m < ∑ m : Fin k, (s m : ℚ) * xQ m := by linarith
    have hleQ : ∑ m : Fin k, (s m : ℚ) * (xN m : ℚ) ≤ ∑ m : Fin k, (t m : ℚ) * (xN m : ℚ) := by
      exact_mod_cast hle
    have hscale_s : ∑ m : Fin k, (s m : ℚ) * (xN m : ℚ) = (D : ℚ) * ∑ m : Fin k, (s m : ℚ) * xQ m := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _; rw [hxN_cast m]; ring
    have hscale_t : ∑ m : Fin k, (t m : ℚ) * (xN m : ℚ) = (D : ℚ) * ∑ m : Fin k, (t m : ℚ) * xQ m := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _; rw [hxN_cast m]; ring
    rw [hscale_s, hscale_t] at hleQ
    have hD_posQ : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD_pos
    nlinarith
  obtain ⟨vA, vB, ⟨cA, hcA, hvA⟩, ⟨cB, hcB, ⟨i₀, hi₀⟩, hvB⟩, hsum⟩ := motzkin A B hno
  -- Split cB along B = S.map vecS ++ T.map vecT
  have hBlen : B.length = S.length + T.length := by simp [B]
  let α : Fin S.length → ℚ := fun i => cB ⟨i.val, by omega⟩
  let β : Fin T.length → ℚ := fun j => cB ⟨S.length + j.val, by omega⟩
  have hα_nn : ∀ i, 0 ≤ α i := fun i => hcB _
  have hβ_nn : ∀ j, 0 ≤ β j := fun j => hcB _
  have hsumB : ∀ idx : Fin (k + 1),
      vB idx = (∑ i : Fin S.length, α i * vecS (S.get i) idx) +
               (∑ j : Fin T.length, β j * vecT (T.get j) idx) := by
    intro idx
    rw [hvB idx]
    have hreidx : ∑ r : Fin B.length, cB r * (B.get r) idx =
        ∑ r : Fin (S.length + T.length),
          cB (finCongr hBlen.symm r) * (B.get (finCongr hBlen.symm r)) idx :=
      (Equiv.sum_comp (finCongr hBlen.symm)
        (fun r : Fin B.length => cB r * (B.get r) idx)).symm
    rw [hreidx, Fin.sum_univ_add]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      have hget : B.get (finCongr hBlen.symm (Fin.castAdd T.length i)) = vecS (S.get i) := by
        simp [B, List.get_eq_getElem, List.getElem_append_left, i.isLt]
      have hc : cB (finCongr hBlen.symm (Fin.castAdd T.length i)) = α i := by
        dsimp only [α]
        congr 1
      rw [hget, hc]
    · apply Finset.sum_congr rfl
      intro j _
      have hle : (S.map vecS).length ≤ S.length + j.val := by simp
      have hget : B.get (finCongr hBlen.symm (Fin.natAdd S.length j)) = vecT (T.get j) := by
        simp [B, List.get_eq_getElem, List.getElem_append_right hle]
      have hc : cB (finCongr hBlen.symm (Fin.natAdd S.length j)) = β j := by
        dsimp only [β]
        congr 1
      rw [hget, hc]
  have hvA_zero : vA 0 = 0 := by
    rw [hvA 0]
    apply Finset.sum_eq_zero
    intro r _
    have hmem : A.get r ∈ A := List.get_mem A r
    rcases List.mem_map.mp hmem with ⟨m, _, hm⟩
    rw [← hm]
    simp [eA]
  have hvA_succ_nn : ∀ m : Fin k, 0 ≤ vA m.succ := by
    intro m
    rw [hvA m.succ]
    apply Finset.sum_nonneg
    intro r _
    have hmem : A.get r ∈ A := List.get_mem A r
    rcases List.mem_map.mp hmem with ⟨m', _, hm'⟩
    rw [← hm']
    have hge : (0 : ℚ) ≤ eA m' m.succ := by
      simp only [eA, Fin.cons_succ]
      split_ifs <;> norm_num
    exact mul_nonneg (hcA r) hge
  have hsum_eqQ : (∑ i : Fin S.length, α i) = ∑ j : Fin T.length, β j := by
    have h0 := congrFun hsum 0
    simp only [Pi.add_apply, Pi.zero_apply, hvA_zero, zero_add] at h0
    rw [hsumB 0] at h0
    have h0' : (∑ i : Fin S.length, α i * (-1 : ℚ)) + (∑ j : Fin T.length, β j * (1 : ℚ)) = 0 := by
      simpa [vecS, vecT] using h0
    simp only [mul_neg_one, mul_one, Finset.sum_neg_distrib] at h0'
    linarith
  have hsum_posQ : 0 < ∑ i : Fin S.length, α i := by
    by_cases hlt : i₀.val < S.length
    · refine Finset.sum_pos' (fun i _ => hα_nn i) ⟨⟨i₀.val, hlt⟩, Finset.mem_univ _, ?_⟩
      simpa [α] using hi₀
    · rw [hsum_eqQ]
      have hge : S.length ≤ i₀.val := Nat.le_of_not_lt hlt
      have hltT : i₀.val - S.length < T.length := by omega
      refine Finset.sum_pos' (fun j _ => hβ_nn j) ⟨⟨i₀.val - S.length, hltT⟩, Finset.mem_univ _, ?_⟩
      have heq : (⟨S.length + (i₀.val - S.length), by omega⟩ : Fin B.length) = i₀ := by
        ext; dsimp; omega
      simpa [β, heq] using hi₀
  have hineqQ : ∀ m : Fin k,
      (∑ i : Fin S.length, α i * ((S.get i) m : ℚ)) ≤
      (∑ j : Fin T.length, β j * ((T.get j) m : ℚ)) := by
    intro m
    have hm := congrFun hsum m.succ
    simp only [Pi.add_apply, Pi.zero_apply] at hm
    have hvB_le : vB m.succ ≤ 0 := by linarith [hvA_succ_nn m]
    rw [hsumB m.succ] at hvB_le
    have hvB_eq :
        (∑ i : Fin S.length, α i * vecS (S.get i) m.succ) +
        (∑ j : Fin T.length, β j * vecT (T.get j) m.succ) =
        (∑ i : Fin S.length, α i * ((S.get i) m : ℚ)) -
        (∑ j : Fin T.length, β j * ((T.get j) m : ℚ)) := by
      simp [vecS, vecT, sub_eq_add_neg, Finset.sum_neg_distrib]
    rw [hvB_eq] at hvB_le
    linarith
  let D : ℕ := (∏ i : Fin S.length, (α i).den) * (∏ j : Fin T.length, (β j).den)
  have hD_pos : 0 < D :=
    mul_pos (Finset.prod_pos fun i _ => (α i).pos) (Finset.prod_pos fun j _ => (β j).pos)
  have hD_posQ : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD_pos
  have scale_nat : ∀ (q : ℚ), 0 ≤ q → q.den ∣ D →
      ((((q.num * (D / q.den : ℕ)).toNat) : ℕ) : ℚ) = (D : ℚ) * q := by
    intro q hq hdvd
    have hnum_nn : 0 ≤ q.num := Rat.num_nonneg.mpr hq
    have hto : (((q.num * (D / q.den : ℕ)).toNat : ℕ) : ℤ) = q.num * ((D / q.den : ℕ) : ℤ) :=
      Int.toNat_of_nonneg (mul_nonneg hnum_nn (Int.natCast_nonneg _))
    have htoQ : (((q.num * (D / q.den : ℕ)).toNat : ℕ) : ℚ) = (q.num : ℚ) * ((D / q.den : ℕ) : ℚ) := by
      rw [← Int.cast_natCast (R := ℚ) ((q.num * (D / q.den : ℕ)).toNat), hto, Int.cast_mul, Int.cast_natCast]
    rw [htoQ]
    have hmul : (q.den : ℚ) * ((D / q.den : ℕ) : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    calc (q.num : ℚ) * ((D / q.den : ℕ) : ℚ)
        = (q * (q.den : ℚ)) * ((D / q.den : ℕ) : ℚ) := by rw [Rat.mul_den_eq_num]
      _ = q * ((q.den : ℚ) * ((D / q.den : ℕ) : ℚ)) := by ring
      _ = (D : ℚ) * q := by rw [hmul]; ring
  let a : Fin S.length → ℕ := fun i => ((α i).num * (D / (α i).den : ℕ)).toNat
  let b : Fin T.length → ℕ := fun j => ((β j).num * (D / (β j).den : ℕ)).toNat
  have ha_cast : ∀ i, (a i : ℚ) = (D : ℚ) * α i := fun i =>
    scale_nat (α i) (hα_nn i) (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _)
  have hb_cast : ∀ j, (b j : ℚ) = (D : ℚ) * β j := fun j =>
    scale_nat (β j) (hβ_nn j) (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _)
  refine ⟨a, b, ?_, ?_, ?_⟩
  · have hQ : ((∑ i : Fin S.length, a i : ℕ) : ℚ) = ((∑ j : Fin T.length, b j : ℕ) : ℚ) := by
      push_cast
      simp only [ha_cast, hb_cast, ← Finset.mul_sum, hsum_eqQ]
    exact_mod_cast hQ
  · have hQ : (0 : ℚ) < ((∑ i : Fin S.length, a i : ℕ) : ℚ) := by
      push_cast
      simp only [ha_cast, ← Finset.mul_sum]
      exact mul_pos hD_posQ hsum_posQ
    exact_mod_cast hQ
  · intro m
    have hQ : ((∑ i : Fin S.length, a i * (S.get i) m : ℕ) : ℚ) ≤
              ((∑ j : Fin T.length, b j * (T.get j) m : ℕ) : ℚ) := by
      push_cast
      have hs : ∑ i : Fin S.length, (a i : ℚ) * ((S.get i) m : ℚ) =
          (D : ℚ) * ∑ i : Fin S.length, α i * ((S.get i) m : ℚ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _; rw [ha_cast i]; ring
      have ht : ∑ j : Fin T.length, (b j : ℚ) * ((T.get j) m : ℚ) =
          (D : ℚ) * ∑ j : Fin T.length, β j * ((T.get j) m : ℚ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _; rw [hb_cast j]; ring
      rw [hs, ht]
      exact mul_le_mul_of_nonneg_left (hineqQ m) hD_posQ.le
    exact_mod_cast hQ


/-! ### Section 3: Explicit Graded-Truncated Countermodel `M m` -/

abbrev Q (n : ℕ) := Fin (n + 2) → ℤ

def mkQ {n : ℕ} (s a0 : ℤ) (v : Fin n → ℤ) : Q n :=
  Fin.cons s (Fin.cons a0 v)

lemma mkQ_add {n : ℕ} (s1 a1 s2 a2 : ℤ) (v1 v2 : Fin n → ℤ) :
    mkQ s1 a1 v1 + mkQ s2 a2 v2 = mkQ (s1 + s2) (a1 + a2) (v1 + v2) := by
  ext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · simp [mkQ]
  · simp [mkQ]
  · simp [mkQ]

lemma mkQ_eq_iff {n : ℕ} (s1 a1 s2 a2 : ℤ) (v1 v2 : Fin n → ℤ) :
    mkQ s1 a1 v1 = mkQ s2 a2 v2 ↔ s1 = s2 ∧ a1 = a2 ∧ v1 = v2 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa [mkQ] using congrFun h 0
    · simpa [mkQ] using congrFun h 1
    · ext k
      simpa [mkQ] using congrFun h k.succ.succ
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

def vecLt {k : ℕ} (u v : Fin k → ℤ) : Prop :=
  ∃ i : Fin k, (∀ j : Fin k, j < i → u j = v j) ∧ u i < v i

def vecLe {k : ℕ} (u v : Fin k → ℤ) : Prop :=
  u = v ∨ vecLt u v

lemma vecLt_irrefl {k : ℕ} (u : Fin k → ℤ) : ¬ vecLt u u := by
  rintro ⟨i, _, hi⟩
  exact lt_irrefl _ hi

lemma vecLt_trans {k : ℕ} {u v w : Fin k → ℤ} (h1 : vecLt u v) (h2 : vecLt v w) :
    vecLt u w := by
  rcases h1 with ⟨i1, heq1, hlt1⟩
  rcases h2 with ⟨i2, heq2, hlt2⟩
  rcases lt_trichotomy i1 i2 with hlt | rfl | hgt
  · refine ⟨i1, fun j hj => (heq1 j hj).trans (heq2 j (lt_trans hj hlt)), ?_⟩
    rw [← heq2 i1 hlt]
    exact hlt1
  · refine ⟨i1, fun j hj => (heq1 j hj).trans (heq2 j hj), lt_trans hlt1 hlt2⟩
  · refine ⟨i2, fun j hj => (heq1 j (lt_trans hj hgt)).trans (heq2 j hj), ?_⟩
    rw [heq1 i2 hgt]
    exact hlt2

lemma vecLt_trichotomy {k : ℕ} (u v : Fin k → ℤ) :
    vecLt u v ∨ u = v ∨ vecLt v u := by
  classical
  by_cases huv : u = v
  · exact Or.inr (Or.inl huv)
  · have hne : (Finset.univ.filter fun i : Fin k => u i ≠ v i).Nonempty := by
      by_contra hempty
      apply huv
      ext i
      by_contra hneq
      exact hempty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hneq⟩⟩
    let s := Finset.univ.filter fun i : Fin k => u i ≠ v i
    let i := s.min' hne
    have hi_mem : i ∈ s := Finset.min'_mem s hne
    have hi_ne : u i ≠ v i := (Finset.mem_filter.mp hi_mem).2
    have hprev : ∀ j : Fin k, j < i → u j = v j := by
      intro j hj
      by_contra hneq
      have hj_mem : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hneq⟩
      exact not_le_of_gt hj (Finset.min'_le s j hj_mem)
    rcases lt_trichotomy (u i) (v i) with hlt | heq | hgt
    · exact Or.inl ⟨i, hprev, hlt⟩
    · exact False.elim (hi_ne heq)
    · exact Or.inr (Or.inr ⟨i, fun j hj => (hprev j hj).symm, hgt⟩)

lemma vecLt_add_right {k : ℕ} {u v : Fin k → ℤ} (h : vecLt u v) (w : Fin k → ℤ) :
    vecLt (u + w) (v + w) := by
  rcases h with ⟨i, heq, hlt⟩
  exact ⟨i, fun j hj => by simp [heq j hj], by simp [hlt]⟩

lemma vecLt_add_left {k : ℕ} (w : Fin k → ℤ) {u v : Fin k → ℤ} (h : vecLt u v) :
    vecLt (w + u) (w + v) := by
  rw [add_comm w u, add_comm w v]
  exact vecLt_add_right h w

lemma vecLe_refl {k : ℕ} (u : Fin k → ℤ) : vecLe u u := Or.inl rfl

lemma vecLe_trans {k : ℕ} {u v w : Fin k → ℤ} (h1 : vecLe u v) (h2 : vecLe v w) :
    vecLe u w := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (vecLt_trans h1 h2)

lemma vecLt_of_vecLe_of_vecLt {k : ℕ} {u v w : Fin k → ℤ} (h1 : vecLe u v) (h2 : vecLt v w) :
    vecLt u w := by
  rcases h1 with rfl | h1
  · exact h2
  · exact vecLt_trans h1 h2

lemma vecLt_of_vecLt_of_vecLe {k : ℕ} {u v w : Fin k → ℤ} (h1 : vecLt u v) (h2 : vecLe v w) :
    vecLt u w := by
  rcases h2 with rfl | h2
  · exact h1
  · exact vecLt_trans h1 h2

lemma vecLe_add {k : ℕ} {u1 v1 u2 v2 : Fin k → ℤ} (h1 : vecLe u1 v1) (h2 : vecLe u2 v2) :
    vecLe (u1 + u2) (v1 + v2) := by
  have ha : vecLe (u1 + u2) (v1 + u2) := by
    rcases h1 with rfl | h1
    · exact vecLe_refl _
    · exact Or.inr (vecLt_add_right h1 u2)
  have hb : vecLe (v1 + u2) (v1 + v2) := by
    rcases h2 with rfl | h2
    · exact vecLe_refl _
    · exact Or.inr (vecLt_add_left v1 h2)
  exact vecLe_trans ha hb

lemma vecLt_add_of_vecLt_of_vecLe {k : ℕ} {u1 v1 u2 v2 : Fin k → ℤ}
    (h1 : vecLt u1 v1) (h2 : vecLe u2 v2) : vecLt (u1 + u2) (v1 + v2) := by
  have ha : vecLt (u1 + u2) (v1 + u2) := vecLt_add_right h1 u2
  have hb : vecLe (v1 + u2) (v1 + v2) := by
    rcases h2 with rfl | h2
    · exact vecLe_refl _
    · exact Or.inr (vecLt_add_left v1 h2)
  exact vecLt_of_vecLt_of_vecLe ha hb

lemma vecLt_nsmul {k : ℕ} {u v : Fin k → ℤ} {c : ℕ} (hc : 0 < c) (h : vecLt u v) :
    vecLt (c • u) (c • v) := by
  rcases h with ⟨i, heq, hlt⟩
  refine ⟨i, fun j hj => ?_, ?_⟩
  · simp [heq j hj]
  · simp only [Pi.smul_apply, nsmul_eq_mul]
    exact mul_lt_mul_of_pos_left hlt (by exact_mod_cast hc)

lemma vecLe_nsmul {k : ℕ} {u v : Fin k → ℤ} (c : ℕ) (h : vecLe u v) :
    vecLe (c • u) (c • v) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [vecLe_refl]
  · rcases h with rfl | h
    · exact vecLe_refl _
    · exact Or.inr (vecLt_nsmul (Nat.pos_of_ne_zero hc) h)

lemma vecLe_sum {k : ℕ} {ι : Type*} (s : Finset ι) (f g : ι → Fin k → ℤ)
    (h : ∀ x ∈ s, vecLe (f x) (g x)) :
    vecLe (∑ x ∈ s, f x) (∑ x ∈ s, g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vecLe_refl]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact vecLe_add (h a (Finset.mem_insert_self a s))
      (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

lemma vecLt_sum_of_exists {k : ℕ} {ι : Type*} (s : Finset ι) (f g : ι → Fin k → ℤ)
    (hle : ∀ x ∈ s, vecLe (f x) (g x))
    (hlt : ∃ x ∈ s, vecLt (f x) (g x)) :
    vecLt (∑ x ∈ s, f x) (∑ x ∈ s, g x) := by
  classical
  obtain ⟨x0, hx0, hlt0⟩ := hlt
  rw [← Finset.add_sum_erase s f hx0, ← Finset.add_sum_erase s g hx0]
  exact vecLt_add_of_vecLt_of_vecLe hlt0
    (vecLe_sum (s.erase x0) f g (fun x hx => hle x (Finset.mem_of_mem_erase hx)))

lemma vecLe_weighted_eq {k p q : ℕ} (a : Fin p → ℕ) (b : Fin q → ℕ)
    (u : Fin p → Fin k → ℤ) (v : Fin q → Fin k → ℤ)
    (hW : ∑ i, a i = ∑ j, b j)
    (hsum : ∑ i, a i • u i = ∑ j, b j • v j)
    (hle : ∀ i j, 0 < a i → 0 < b j → vecLe (v j) (u i)) :
    ∀ i j, 0 < a i → 0 < b j → u i = v j := by
  intro i0 j0 hi0 hj0
  by_contra hne
  have hlt0 : vecLt (v j0) (u i0) := by
    rcases hle i0 j0 hi0 hj0 with heq | hlt
    · exact False.elim (hne heq.symm)
    · exact hlt
  have hprod_le : ∀ x ∈ (Finset.univ : Finset (Fin p × Fin q)),
      vecLe ((a x.1 * b x.2) • v x.2) ((a x.1 * b x.2) • u x.1) := by
    rintro ⟨i, j⟩ _
    by_cases h0 : a i * b j = 0
    · simp [h0, vecLe_refl]
    · have hai : 0 < a i := Nat.pos_of_ne_zero fun h => h0 (by simp [h])
      have hbj : 0 < b j := Nat.pos_of_ne_zero fun h => h0 (by simp [h])
      exact vecLe_nsmul (a i * b j) (hle i j hai hbj)
  have hlt_sum : vecLt
      (∑ x : Fin p × Fin q, (a x.1 * b x.2) • v x.2)
      (∑ x : Fin p × Fin q, (a x.1 * b x.2) • u x.1) :=
    vecLt_sum_of_exists Finset.univ _ _ hprod_le
      ⟨(i0, j0), Finset.mem_univ _, vecLt_nsmul (Nat.mul_pos hi0 hj0) hlt0⟩
  have hL : ∑ x : Fin p × Fin q, (a x.1 * b x.2) • v x.2 =
      (∑ i : Fin p, a i) • (∑ j : Fin q, b j • v j) := by
    rw [Fintype.sum_prod_type]
    ext r
    simp only [Finset.sum_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_sum]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hR : ∑ x : Fin p × Fin q, (a x.1 * b x.2) • u x.1 =
      (∑ j : Fin q, b j) • (∑ i : Fin p, a i • u i) := by
    rw [Fintype.sum_prod_type_right]
    ext r
    simp only [Finset.sum_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_sum]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hL, hR, hW, hsum] at hlt_sum
  exact vecLt_irrefl _ hlt_sum

/-! #### 3.2. Modular coordinate vectors `e`, `alpha`, and `phi` -/

def toFinZ {m : ℕ} (r : ZMod (2 * m + 3)) : Fin (2 * m + 3) :=
  ⟨r.val, ZMod.val_lt r⟩

def eVec {m : ℕ} (i : ZMod (2 * m + 3)) : Fin (2 * m + 3) → ℤ :=
  fun j => if (j.val : ZMod (2 * m + 3)) = i then 1 else 0

lemma eVec_toFinZ {m : ℕ} (i r : ZMod (2 * m + 3)) :
    eVec i (toFinZ r) = if r = i then 1 else 0 := by
  simp [eVec, toFinZ]

lemma eVec_inj {m : ℕ} {i j : ZMod (2 * m + 3)} (h : eVec i = eVec j) : i = j := by
  have h1 := congrFun h (toFinZ i)
  rw [eVec_toFinZ, eVec_toFinZ] at h1
  simp only [↓reduceIte] at h1
  by_contra hne
  simp [hne] at h1

def halfMod (m : ℕ) : ZMod (2 * m + 3) := ((m + 2 : ℕ) : ZMod (2 * m + 3))

lemma two_mul_halfMod (m : ℕ) : (2 : ZMod (2 * m + 3)) * halfMod m = 1 := by
  dsimp [halfMod]
  have h : (2 * (m + 2) : ℕ) = (2 * m + 3) + 1 := by omega
  have hcast : ((2 * (m + 2) : ℕ) : ZMod (2 * m + 3)) = 1 := by
    rw [h, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  simpa [Nat.cast_mul] using hcast

lemma halfMod_mul_two (m : ℕ) : halfMod m * (2 : ZMod (2 * m + 3)) = 1 := by
  rw [mul_comm (halfMod m) 2, two_mul_halfMod]

def idx {m : ℕ} (i : ZMod (2 * m + 3)) : ℕ := (halfMod m * i).val

lemma idx_lt {m : ℕ} (i : ZMod (2 * m + 3)) : idx i < 2 * m + 3 :=
  ZMod.val_lt _

lemma two_mul_idx {m : ℕ} (i : ZMod (2 * m + 3)) :
    (2 : ZMod (2 * m + 3)) * (idx i : ZMod (2 * m + 3)) = i := by
  dsimp [idx]
  rw [ZMod.natCast_zmod_val, ← mul_assoc, two_mul_halfMod, one_mul]

lemma zmod_nat_eq_of_lt {m a b : ℕ} (ha : a < 2 * m + 3) (hb : b < 2 * m + 3)
    (h : (a : ZMod (2 * m + 3)) = (b : ZMod (2 * m + 3))) : a = b := by
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this

lemma sum_eVec_two_mul {m : ℕ} (c : ZMod (2 * m + 3)) (j : Fin (2 * m + 3)) :
    ∑ t ∈ Finset.range (2 * m + 3), eVec (2 * (t : ZMod (2 * m + 3)) + c) j = 1 := by
  let r : ZMod (2 * m + 3) := (j.val : ZMod (2 * m + 3))
  let t0 : ℕ := idx (r - c)
  have ht0_mem : t0 ∈ Finset.range (2 * m + 3) := Finset.mem_range.mpr (idx_lt _)
  rw [Finset.sum_eq_single t0]
  · have heq : 2 * (t0 : ZMod (2 * m + 3)) + c = r := by
      dsimp [t0]
      rw [two_mul_idx, sub_add_cancel]
    simp [eVec, r, heq]
  · intro t ht hne
    have ht_lt : t < 2 * m + 3 := Finset.mem_range.mp ht
    have hneq : r ≠ 2 * (t : ZMod (2 * m + 3)) + c := by
      intro heq
      apply hne
      have h1 : 2 * (t : ZMod (2 * m + 3)) = r - c := by
        linear_combination -heq
      have h2 : (t : ZMod (2 * m + 3)) = halfMod m * (r - c) := by
        calc (t : ZMod (2 * m + 3))
            = (halfMod m * 2) * (t : ZMod (2 * m + 3)) := by rw [halfMod_mul_two, one_mul]
          _ = halfMod m * (2 * (t : ZMod (2 * m + 3))) := by ring
          _ = halfMod m * (r - c) := by rw [h1]
      have h3 : (t : ZMod (2 * m + 3)) = (t0 : ZMod (2 * m + 3)) := by
        dsimp [t0, idx]
        rw [ZMod.natCast_zmod_val, h2]
      exact zmod_nat_eq_of_lt ht_lt (idx_lt _) h3
    simp [eVec, r, hneq]
  · intro hnot; exact False.elim (hnot ht0_mem)

lemma full_sum_eVec_diff {m : ℕ} (c : ZMod (2 * m + 3)) (j : Fin (2 * m + 3)) :
    ∑ t ∈ Finset.range (2 * m + 3),
      (eVec (2 * (t : ZMod (2 * m + 3)) + c + 1) j -
       eVec (2 * (t : ZMod (2 * m + 3)) + c + 2) j) = 0 := by
  rw [Finset.sum_sub_distrib]
  have h1 : ∑ t ∈ Finset.range (2 * m + 3), eVec (2 * (t : ZMod (2 * m + 3)) + c + 1) j = 1 := by
    simpa [add_assoc] using sum_eVec_two_mul (c + 1) j
  have h2 : ∑ t ∈ Finset.range (2 * m + 3), eVec (2 * (t : ZMod (2 * m + 3)) + c + 2) j = 1 := by
    simpa [add_assoc] using sum_eVec_two_mul (c + 2) j
  rw [h1, h2, sub_self]

def alpha {m : ℕ} (i : ZMod (2 * m + 3)) : Fin (2 * m + 3) → ℤ :=
  fun j => ∑ t ∈ Finset.range (idx i),
    (eVec (2 * (t : ZMod (2 * m + 3)) + 1) j - eVec (2 * (t : ZMod (2 * m + 3)) + 2) j)

lemma alpha_add_two {m : ℕ} (r : ZMod (2 * m + 3)) :
    alpha (r + 2) - alpha r = eVec (r + 1) - eVec (r + 2) := by
  have hhalf : halfMod m * (r + 2) = halfMod m * r + 1 := by
    rw [mul_add, halfMod_mul_two]
  have hr_lt : idx r < 2 * m + 3 := idx_lt r
  ext j
  simp only [Pi.sub_apply, alpha]
  by_cases hlt : idx r + 1 < 2 * m + 3
  · have hidx : idx (r + 2) = idx r + 1 := by
      dsimp [idx]
      rw [hhalf]
      have hcast : halfMod m * r + 1 = ((idx r + 1 : ℕ) : ZMod (2 * m + 3)) := by
        dsimp [idx]
        rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
      rw [hcast, ZMod.val_natCast_of_lt hlt]
      rfl
    rw [hidx, Finset.sum_range_succ, add_sub_cancel_left, two_mul_idx]
  · have heq : idx r + 1 = 2 * m + 3 := by omega
    have hidx : idx (r + 2) = 0 := by
      dsimp [idx]
      rw [hhalf]
      have hcast : halfMod m * r + 1 = ((idx r + 1 : ℕ) : ZMod (2 * m + 3)) := by
        dsimp [idx]
        rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
      rw [hcast, heq, ZMod.natCast_self, ZMod.val_zero]
    rw [hidx, Finset.range_zero, Finset.sum_empty, zero_sub]
    have hfull' : ∑ t ∈ Finset.range (idx r + 1),
        (eVec (2 * (t : ZMod (2 * m + 3)) + 1) j - eVec (2 * (t : ZMod (2 * m + 3)) + 2) j) = 0 := by
      rw [heq]
      simpa [add_zero] using full_sum_eVec_diff (m := m) 0 j
    rw [Finset.sum_range_succ, two_mul_idx] at hfull'
    linarith

lemma alpha_add_two_mul {m : ℕ} (k : ZMod (2 * m + 3)) (d : ℕ) :
    alpha (k + 2 * (d : ZMod (2 * m + 3))) - alpha k =
      fun j => ∑ t ∈ Finset.range d,
        (eVec (k + 2 * (t : ZMod (2 * m + 3)) + 1) j -
         eVec (k + 2 * (t : ZMod (2 * m + 3)) + 2) j) := by
  induction d with
  | zero =>
    ext j; simp
  | succ d ih =>
    have hstep := alpha_add_two (k + 2 * (d : ZMod (2 * m + 3)))
    have harg : k + 2 * ((d + 1 : ℕ) : ZMod (2 * m + 3)) = k + 2 * (d : ZMod (2 * m + 3)) + 2 := by
      push_cast; ring
    ext j
    rw [harg]
    have h1 := congrFun hstep j
    have h2 := congrFun ih j
    simp only [Pi.sub_apply] at h1 h2 ⊢
    rw [Finset.sum_range_succ]
    linarith

lemma alpha_sub_eq_eVec_sub_iff {m : ℕ} (i j k : ZMod (2 * m + 3)) :
    alpha i - alpha k = eVec k - eVec j ↔ (i = k ∧ j = k) ∨ (k = i + 2 ∧ j = i + 1) := by
  constructor
  · intro heq
    let d : ℕ := idx (i - k)
    have hd_lt : d < 2 * m + 3 := idx_lt _
    have hi_eq : k + 2 * (d : ZMod (2 * m + 3)) = i := by
      dsimp [d]; rw [two_mul_idx, add_sub_cancel]
    have hdiff : ∀ x : Fin (2 * m + 3),
        eVec k x - eVec j x = ∑ t ∈ Finset.range d,
          (eVec (k + 2 * (t : ZMod (2 * m + 3)) + 1) x -
           eVec (k + 2 * (t : ZMod (2 * m + 3)) + 2) x) := by
      intro x
      have h1 := congrFun (alpha_add_two_mul k d) x
      rw [hi_eq, heq] at h1
      exact h1
    by_cases hd0 : d = 0
    · left
      have hik : i = k := by rw [← hi_eq, hd0]; simp
      have hjk : eVec k = eVec j := by
        ext x
        have hx := hdiff x
        rw [hd0] at hx
        simp at hx
        linarith
      exact ⟨hik, (eVec_inj hjk).symm⟩
    · by_cases hdm : d ≤ m + 1
      · exfalso
        have hx := hdiff (toFinZ (k + 1))
        rw [eVec_toFinZ, eVec_toFinZ] at hx
        have hk1_ne : k + 1 ≠ k := by
          intro h
          have h10 : (1 : ZMod (2 * m + 3)) = 0 := by linear_combination h
          have := zmod_nat_eq_of_lt (m := m) (a := 1) (b := 0) (by omega) (by omega) (by simpa using h10)
          omega
        simp only [hk1_ne, ↓reduceIte] at hx
        have hsum_one : ∑ t ∈ Finset.range d,
            (eVec (k + 2 * (t : ZMod (2 * m + 3)) + 1) (toFinZ (k + 1)) -
             eVec (k + 2 * (t : ZMod (2 * m + 3)) + 2) (toFinZ (k + 1))) = 1 := by
          rw [Finset.sum_eq_single 0]
          · rw [eVec_toFinZ, eVec_toFinZ]
            have h12 : (1 : ZMod (2 * m + 3)) ≠ 2 := by
              intro h
              have := zmod_nat_eq_of_lt (m := m) (a := 1) (b := 2) (by omega) (by omega) (by simpa using h)
              omega
            simp [h12]
          · intro t ht ht0
            have ht_lt : t < d := Finset.mem_range.mp ht
            rw [eVec_toFinZ, eVec_toFinZ]
            have hne1 : k + 1 ≠ k + 2 * (t : ZMod (2 * m + 3)) + 1 := by
              intro h
              have h0 : ((2 * t : ℕ) : ZMod (2 * m + 3)) = ((0 : ℕ) : ZMod (2 * m + 3)) := by
                push_cast; linear_combination -h
              have := zmod_nat_eq_of_lt (m := m) (by omega) (by omega) h0
              omega
            have hne2 : k + 1 ≠ k + 2 * (t : ZMod (2 * m + 3)) + 2 := by
              intro h
              have h0 : ((2 * t + 1 : ℕ) : ZMod (2 * m + 3)) = ((0 : ℕ) : ZMod (2 * m + 3)) := by
                push_cast; linear_combination -h
              have := zmod_nat_eq_of_lt (m := m) (by omega) (by omega) h0
              omega
            simp [hne1, hne2]
          · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (Nat.pos_of_ne_zero hd0)))
        rw [hsum_one] at hx
        split_ifs at hx <;> omega
      · -- d >= m + 2, let r = (2*m + 3) - d so 1 <= r <= m + 1
        let r : ℕ := (2 * m + 3) - d
        have hr_ge : 1 ≤ r := by omega
        have hr_le : r ≤ m + 1 := by omega
        have hdr : d + r = 2 * m + 3 := by omega
        have hrev : ∀ x : Fin (2 * m + 3),
            eVec k x - eVec j x = ∑ t ∈ Finset.range r,
              (eVec (i + 2 * (t : ZMod (2 * m + 3)) + 2) x -
               eVec (i + 2 * (t : ZMod (2 * m + 3)) + 1) x) := by
          intro x
          have hfull' : ∑ t ∈ Finset.range (d + r),
              (eVec (2 * (t : ZMod (2 * m + 3)) + k + 1) x -
               eVec (2 * (t : ZMod (2 * m + 3)) + k + 2) x) = 0 := by
            rw [hdr]
            exact full_sum_eVec_diff (m := m) k x
          rw [Finset.sum_range_add] at hfull'
          have hpart1 : ∑ t ∈ Finset.range d,
              (eVec (2 * (t : ZMod (2 * m + 3)) + k + 1) x -
               eVec (2 * (t : ZMod (2 * m + 3)) + k + 2) x) = eVec k x - eVec j x := by
            rw [hdiff x]
            apply Finset.sum_congr rfl
            intro t _; ring_nf
          have hpart2 : ∑ t ∈ Finset.range r,
              (eVec (2 * ((d + t : ℕ) : ZMod (2 * m + 3)) + k + 1) x -
               eVec (2 * ((d + t : ℕ) : ZMod (2 * m + 3)) + k + 2) x) =
              -(∑ t ∈ Finset.range r,
                (eVec (i + 2 * (t : ZMod (2 * m + 3)) + 2) x -
                 eVec (i + 2 * (t : ZMod (2 * m + 3)) + 1) x)) := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro t _
            have h1 : 2 * ((d + t : ℕ) : ZMod (2 * m + 3)) + k + 1 = i + 2 * (t : ZMod (2 * m + 3)) + 1 := by
              rw [← hi_eq]; push_cast; ring
            have h2 : 2 * ((d + t : ℕ) : ZMod (2 * m + 3)) + k + 2 = i + 2 * (t : ZMod (2 * m + 3)) + 2 := by
              rw [← hi_eq]; push_cast; ring
            rw [h1, h2]; ring
          rw [hpart1, hpart2] at hfull'
          linarith
        by_cases hr1 : r = 1
        · right
          have hki : k = i + 2 := by
            have h0 : ((d + 1 : ℕ) : ZMod (2 * m + 3)) = 0 := by
              have : d + 1 = 2 * m + 3 := by omega
              rw [this, ZMod.natCast_self]
            have h1 : 2 * (d : ZMod (2 * m + 3)) + 2 = 0 := by
              have := congrArg (2 * ·) h0
              push_cast at this
              linear_combination this
            linear_combination hi_eq - h1
          have hj_eq : j = i + 1 := by
            have hev : eVec j = eVec (i + 1) := by
              ext x
              have hx := hrev x
              rw [hr1] at hx
              simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero,
                add_zero] at hx
              rw [hki] at hx
              linarith
            exact eVec_inj hev
          exact ⟨hki, hj_eq⟩
        · exfalso
          have hx := hrev (toFinZ (i + 2))
          rw [eVec_toFinZ, eVec_toFinZ] at hx
          have hi2_ne_k : i + 2 ≠ k := by
            intro h
            have h2r : 2 * (r : ZMod (2 * m + 3)) = (2 : ZMod (2 * m + 3)) := by
              have h0 : 2 * (d : ZMod (2 * m + 3)) + 2 * (r : ZMod (2 * m + 3)) = 0 := by
                have hcast : ((d + r : ℕ) : ZMod (2 * m + 3)) = 0 := by rw [hdr, ZMod.natCast_self]
                have := congrArg (2 * ·) hcast
                push_cast at this
                linear_combination this
              linear_combination h0 - hi_eq - h
            have hr_z : (r : ZMod (2 * m + 3)) = ((1 : ℕ) : ZMod (2 * m + 3)) := by
              calc (r : ZMod (2 * m + 3))
                  = (halfMod m * 2) * (r : ZMod (2 * m + 3)) := by rw [halfMod_mul_two, one_mul]
                _ = halfMod m * (2 * (r : ZMod (2 * m + 3))) := by ring
                _ = halfMod m * 2 := by rw [h2r]
                _ = 1 := halfMod_mul_two m
            have := zmod_nat_eq_of_lt (m := m) (by omega) (by omega) hr_z
            omega
          simp only [hi2_ne_k, ↓reduceIte] at hx
          have hsum_one : ∑ t ∈ Finset.range r,
              (eVec (i + 2 * (t : ZMod (2 * m + 3)) + 2) (toFinZ (i + 2)) -
               eVec (i + 2 * (t : ZMod (2 * m + 3)) + 1) (toFinZ (i + 2))) = 1 := by
            rw [Finset.sum_eq_single 0]
            · rw [eVec_toFinZ, eVec_toFinZ]
              have h21 : (2 : ZMod (2 * m + 3)) ≠ 1 := by
                intro h
                have := zmod_nat_eq_of_lt (m := m) (a := 2) (b := 1) (by omega) (by omega) (by simpa using h)
                omega
              simp [h21]
            · intro t ht ht0
              have ht_lt : t < r := Finset.mem_range.mp ht
              rw [eVec_toFinZ, eVec_toFinZ]
              have hne1 : i + 2 ≠ i + 2 * (t : ZMod (2 * m + 3)) + 2 := by
                intro h
                have h0 : ((2 * t : ℕ) : ZMod (2 * m + 3)) = ((0 : ℕ) : ZMod (2 * m + 3)) := by
                  push_cast; linear_combination -h
                have := zmod_nat_eq_of_lt (m := m) (by omega) (by omega) h0
                omega
              have hne2 : i + 2 ≠ i + 2 * (t : ZMod (2 * m + 3)) + 1 := by
                intro h
                have h0 : ((2 * t : ℕ) : ZMod (2 * m + 3)) = ((1 : ℕ) : ZMod (2 * m + 3)) := by
                  push_cast; linear_combination -h
                have := zmod_nat_eq_of_lt (m := m) (by omega) (by omega) h0
                omega
              simp [hne1, hne2]
            · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (by omega)))
          rw [hsum_one] at hx
          split_ifs at hx <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp
    · have h := alpha_add_two i
      ext x
      have hx := congrFun h x
      simp only [Pi.sub_apply] at hx ⊢
      linarith

lemma alpha_inj {m : ℕ} {i k : ZMod (2 * m + 3)} (h : alpha i = alpha k) : i = k := by
  have h1 : alpha i - alpha k = eVec k - eVec k := by simp [h]
  rcases (alpha_sub_eq_eVec_sub_iff i k k).mp h1 with ⟨hik, _⟩ | ⟨h2, h3⟩
  · exact hik
  · exfalso
    have h12 : ((1 : ℕ) : ZMod (2 * m + 3)) = ((2 : ℕ) : ZMod (2 * m + 3)) := by
      push_cast; linear_combination -h3 + h2
    have := zmod_nat_eq_of_lt (m := m) (by omega) (by omega) h12
    omega

lemma alpha_add_eVec_inj {m : ℕ} {i k : ZMod (2 * m + 3)}
    (h : alpha i + eVec i = alpha k + eVec k) : i = k := by
  have h1 : alpha i - alpha k = eVec k - eVec i := by
    ext x
    have hx := congrFun h x
    simp only [Pi.add_apply, Pi.sub_apply] at hx ⊢
    linarith
  rcases (alpha_sub_eq_eVec_sub_iff i i k).mp h1 with ⟨hik, _⟩ | ⟨_, h3⟩
  · exact hik
  · exfalso
    have h01 : ((0 : ℕ) : ZMod (2 * m + 3)) = ((1 : ℕ) : ZMod (2 * m + 3)) := by
      push_cast; linear_combination h3
    have := zmod_nat_eq_of_lt (m := m) (by omega) (by omega) h01
    omega

abbrev Gen (m : ℕ) := Fin 3 × ZMod (2 * m + 3)

def phi {m : ℕ} : Gen m → Q (2 * m + 3)
  | (0, i) => mkQ 0 1 (alpha i)
  | (1, i) => mkQ 0 0 (eVec i)
  | (2, i) => mkQ 1 (-1) (-(alpha i + eVec i))

def targetS (m : ℕ) : Q (2 * m + 3) := mkQ 1 0 0

lemma phi_injective {m : ℕ} : Function.Injective (phi (m := m)) := by
  rintro ⟨c1, i1⟩ ⟨c2, i2⟩ h
  fin_cases c1 <;> fin_cases c2 <;> simp only [phi, mkQ_eq_iff] at h
  · exact Prod.ext rfl (alpha_inj h.2.2)
  · omega
  · omega
  · omega
  · exact Prod.ext rfl (eVec_inj h.2.2)
  · omega
  · omega
  · omega
  · have hneg : alpha i1 + eVec i1 = alpha i2 + eVec i2 := neg_injective h.2.2
    exact Prod.ext rfl (alpha_add_eVec_inj hneg)

def m3 {α : Type*} (a b c : α) : Multiset α := a ::ₘ b ::ₘ c ::ₘ 0

lemma m3_swap12 {α : Type*} (a b c : α) : m3 a b c = m3 b a c :=
  Multiset.cons_swap a b (c ::ₘ 0)

lemma m3_swap23 {α : Type*} (a b c : α) : m3 a b c = m3 a c b := by
  dsimp only [m3]; rw [Multiset.cons_swap b c 0]

lemma m3_rot {α : Type*} (a b c : α) : m3 a b c = m3 b c a := by
  rw [m3_swap12, m3_swap23]

def Ltriple {m : ℕ} (i : ZMod (2 * m + 3)) : Multiset (Gen m) :=
  m3 (0, i) (1, i) (2, i)

def Rtriple {m : ℕ} (i : ZMod (2 * m + 3)) : Multiset (Gen m) :=
  m3 (0, i) (1, i + 1) (2, i + 2)

def isL {m : ℕ} (x y z : Gen m) : Prop :=
  ∃ i : ZMod (2 * m + 3), m3 x y z = Ltriple i

def isR {m : ℕ} (x y z : Gen m) : Prop :=
  ∃ i : ZMod (2 * m + 3), m3 x y z = Rtriple i

lemma multiset_triple_sum_phi {m : ℕ} (x y z : Gen m) :
    ((m3 x y z).map phi).sum = phi x + phi y + phi z := by
  simp only [m3, Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero,
    add_zero, add_assoc]

lemma phi_sum_ordered {m : ℕ} (i j k : ZMod (2 * m + 3))
    (h : phi (0, i) + phi (1, j) + phi (2, k) = targetS m) :
    (i = k ∧ j = k) ∨ (k = i + 2 ∧ j = i + 1) := by
  simp only [phi, targetS, mkQ_add, mkQ_eq_iff] at h
  have hv : alpha i - alpha k = eVec k - eVec j := by
    ext r
    have hr := congrFun h.2.2 r
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, Pi.sub_apply] at hr ⊢
    linarith
  exact (alpha_sub_eq_eVec_sub_iff i j k).mp hv

lemma phi_sum_eq_targetS_iff {m : ℕ} (x y z : Gen m) :
    phi x + phi y + phi z = targetS m ↔ isL x y z ∨ isR x y z := by
  constructor
  · intro h
    rcases x with ⟨cx, ix⟩
    rcases y with ⟨cy, iy⟩
    rcases z with ⟨cz, iz⟩
    have check_perm : ∀ (i j k : ZMod (2 * m + 3)),
        phi (0, i) + phi (1, j) + phi (2, k) = targetS m →
        m3 (0, i) (1, j) (2, k) = Ltriple i ∨
        m3 (0, i) (1, j) (2, k) = Rtriple i := by
      intro i j k hord
      rcases phi_sum_ordered i j k hord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    fin_cases cx <;> fin_cases cy <;> fin_cases cz
    all_goals
      try (
        simp only [phi, targetS, mkQ_add, mkQ_eq_iff] at h
        omega)
    · -- (0, 1, 2)
      rcases check_perm ix iy iz h with hL | hR
      · exact Or.inl ⟨ix, hL⟩
      · exact Or.inr ⟨ix, hR⟩
    · -- (0, 2, 1)
      have h' : phi (0, ix) + phi (1, iz) + phi (2, iy) = targetS m := by
        change phi (0, ix) + phi (2, iy) + phi (1, iz) = targetS m at h
        rw [← h]; abel
      have hms : m3 ((0 : Fin 3), ix) (2, iy) (1, iz) = m3 ((0 : Fin 3), ix) (1, iz) (2, iy) := m3_swap23 _ _ _
      rcases check_perm ix iz iy h' with hL | hR
      · exact Or.inl ⟨ix, hms.trans hL⟩
      · exact Or.inr ⟨ix, hms.trans hR⟩
    · -- (1, 0, 2)
      have h' : phi (0, iy) + phi (1, ix) + phi (2, iz) = targetS m := by
        change phi (1, ix) + phi (0, iy) + phi (2, iz) = targetS m at h
        rw [← h]; abel
      have hms : m3 ((1 : Fin 3), ix) (0, iy) (2, iz) = m3 ((0 : Fin 3), iy) (1, ix) (2, iz) := m3_swap12 _ _ _
      rcases check_perm iy ix iz h' with hL | hR
      · exact Or.inl ⟨iy, hms.trans hL⟩
      · exact Or.inr ⟨iy, hms.trans hR⟩
    · -- (1, 2, 0)
      have h' : phi (0, iz) + phi (1, ix) + phi (2, iy) = targetS m := by
        change phi (1, ix) + phi (2, iy) + phi (0, iz) = targetS m at h
        rw [← h]; abel
      have hms : m3 ((1 : Fin 3), ix) (2, iy) (0, iz) = m3 ((0 : Fin 3), iz) (1, ix) (2, iy) := (m3_rot _ _ _).symm
      rcases check_perm iz ix iy h' with hL | hR
      · exact Or.inl ⟨iz, hms.trans hL⟩
      · exact Or.inr ⟨iz, hms.trans hR⟩
    · -- (2, 0, 1)
      have h' : phi (0, iy) + phi (1, iz) + phi (2, ix) = targetS m := by
        change phi (2, ix) + phi (0, iy) + phi (1, iz) = targetS m at h
        rw [← h]; abel
      have hms : m3 ((2 : Fin 3), ix) (0, iy) (1, iz) = m3 ((0 : Fin 3), iy) (1, iz) (2, ix) := m3_rot _ _ _
      rcases check_perm iy iz ix h' with hL | hR
      · exact Or.inl ⟨iy, hms.trans hL⟩
      · exact Or.inr ⟨iy, hms.trans hR⟩
    · -- (2, 1, 0)
      have h' : phi (0, iz) + phi (1, iy) + phi (2, ix) = targetS m := by
        change phi (2, ix) + phi (1, iy) + phi (0, iz) = targetS m at h
        rw [← h]; abel
      have hms : m3 ((2 : Fin 3), ix) (1, iy) (0, iz) = m3 ((0 : Fin 3), iz) (1, iy) (2, ix) := by
        rw [m3_rot, m3_swap12]
      rcases check_perm iz iy ix h' with hL | hR
      · exact Or.inl ⟨iz, hms.trans hL⟩
      · exact Or.inr ⟨iz, hms.trans hR⟩
  · rintro (⟨i, hL⟩ | ⟨i, hR⟩)
    · rw [← multiset_triple_sum_phi, hL]
      simp only [Ltriple, m3, Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons,
        Multiset.sum_zero, add_zero, phi, targetS, mkQ_add, mkQ_eq_iff]
      refine ⟨by ring, by ring, ?_⟩
      ext r; simp
    · rw [← multiset_triple_sum_phi, hR]
      simp only [Rtriple, m3, Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons,
        Multiset.sum_zero, add_zero, phi, targetS, mkQ_add, mkQ_eq_iff]
      refine ⟨by ring, by ring, ?_⟩
      ext r
      have ha := congrFun (alpha_add_two i) r
      simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, Pi.sub_apply] at ha ⊢
      linarith

lemma gen_fst_ne_of_triple_L {m : ℕ} {x y z : Gen m} {i : ZMod (2 * m + 3)}
    (h : m3 x y z = Ltriple i) : x.1 ≠ y.1 := by
  intro heq
  have hmap := congrArg (Multiset.map Prod.fst) h
  simp only [m3, Ltriple, Multiset.map_cons, Multiset.map_zero, heq] at hmap
  have hcnt := congrArg (Multiset.count y.1) hmap
  simp only [Multiset.count_cons, Multiset.count_zero] at hcnt
  rcases y with ⟨cy, iy⟩
  fin_cases cy <;> simp at hcnt

lemma not_isL_and_isR_pair {m : ℕ} (x y : Gen m) :
    ¬ ((∃ z, isL x y z) ∧ (∃ z, isR x y z)) := by
  rintro ⟨⟨z1, i, hL⟩, ⟨z2, j, hR⟩⟩
  have hne : x.1 ≠ y.1 := gen_fst_ne_of_triple_L hL
  have hrel : ∀ g : Gen m, g ∈ Ltriple i → g ∈ Rtriple j →
      (g.1 = 0 ∧ i = j) ∨ (g.1 = 1 ∧ i = j + 1) ∨ (g.1 = 2 ∧ i = j + 2) := by
    intro g hgL hgR
    simp only [Ltriple, m3, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hgL
    simp only [Rtriple, m3, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hgR
    rcases hgL with rfl | rfl | rfl <;> rcases hgR with h1 | h2 | h3
    · exact Or.inl ⟨rfl, (Prod.mk.inj h1).2⟩
    · exact absurd (Prod.mk.inj h2).1 (by decide)
    · exact absurd (Prod.mk.inj h3).1 (by decide)
    · exact absurd (Prod.mk.inj h1).1 (by decide)
    · exact Or.inr (Or.inl ⟨rfl, (Prod.mk.inj h2).2⟩)
    · exact absurd (Prod.mk.inj h3).1 (by decide)
    · exact absurd (Prod.mk.inj h1).1 (by decide)
    · exact absurd (Prod.mk.inj h2).1 (by decide)
    · exact Or.inr (Or.inr ⟨rfl, (Prod.mk.inj h3).2⟩)
  have hxL : x ∈ Ltriple i := by rw [← hL]; simp [m3]
  have hyL : y ∈ Ltriple i := by rw [← hL]; simp [m3]
  have hxR : x ∈ Rtriple j := by rw [← hR]; simp [m3]
  have hyR : y ∈ Rtriple j := by rw [← hR]; simp [m3]
  have h01 : (0 : ZMod (2 * m + 3)) ≠ 1 := by
    intro h
    have := zmod_nat_eq_of_lt (m := m) (a := 0) (b := 1) (by omega) (by omega) (by simpa using h)
    omega
  have h02 : (0 : ZMod (2 * m + 3)) ≠ 2 := by
    intro h
    have := zmod_nat_eq_of_lt (m := m) (a := 0) (b := 2) (by omega) (by omega) (by simpa using h)
    omega
  have h12 : (1 : ZMod (2 * m + 3)) ≠ 2 := by
    intro h
    have := zmod_nat_eq_of_lt (m := m) (a := 1) (b := 2) (by omega) (by omega) (by simpa using h)
    omega
  rcases hrel x hxL hxR with ⟨hx0, hxi⟩ | ⟨hx1, hxi⟩ | ⟨hx2, hxi⟩ <;>
  rcases hrel y hyL hyR with ⟨hy0, hyi⟩ | ⟨hy1, hyi⟩ | ⟨hy2, hyi⟩
  · exact hne (hx0.trans hy0.symm)
  · exact h01 (by linear_combination -hxi + hyi)
  · exact h02 (by linear_combination -hxi + hyi)
  · exact h01 (by linear_combination -hyi + hxi)
  · exact hne (hx1.trans hy1.symm)
  · exact h12 (by linear_combination -hxi + hyi)
  · exact h02 (by linear_combination -hyi + hxi)
  · exact h12 (by linear_combination -hyi + hxi)
  · exact hne (hx2.trans hy2.symm)

/-! #### 3.3. The Countermodel Monoid `M m` -/

inductive M (m : ℕ) : Type
  | zero : M m
  | g1 : Gen m → M m
  | g2 : Q (2 * m + 3) → Fin 3 → M m
  | g3 : Q (2 * m + 3) → Fin 3 → M m
  | top : M m

def mDeg {m : ℕ} : M m → ℕ
  | .zero => 0
  | .g1 _ => 1
  | .g2 _ _ => 2
  | .g3 _ _ => 3
  | .top => 4

def mQval {m : ℕ} : M m → Q (2 * m + 3)
  | .zero => 0
  | .g1 x => phi x
  | .g2 v _ => v
  | .g3 v _ => v
  | .top => 0

def mTag {m : ℕ} : M m → Fin 3
  | .zero => 1
  | .g1 _ => 1
  | .g2 _ t => t
  | .g3 _ t => t
  | .top => 1

lemma m_ext_key {m : ℕ} {a b : M m}
    (hd : mDeg a = mDeg b) (hq : mQval a = mQval b) (ht : mTag a = mTag b) : a = b := by
  cases a <;> cases b <;> simp only [mDeg, mQval, mTag] at hd hq ht
  all_goals try omega
  · rfl
  · exact congrArg M.g1 (phi_injective hq)
  · rw [hq, ht]
  · rw [hq, ht]
  · rfl

def mLt {m : ℕ} (a b : M m) : Prop :=
  mDeg a < mDeg b ∨
  (mDeg a = mDeg b ∧ vecLt (mQval a) (mQval b)) ∨
  (mDeg a = mDeg b ∧ mQval a = mQval b ∧ mTag a < mTag b)

def mLe {m : ℕ} (a b : M m) : Prop := a = b ∨ mLt a b

lemma mLt_irrefl {m : ℕ} (a : M m) : ¬ mLt a a := by
  rintro (h | ⟨_, h⟩ | ⟨_, _, h⟩)
  · exact lt_irrefl _ h
  · exact vecLt_irrefl _ h
  · exact lt_irrefl _ h

lemma mLt_trans {m : ℕ} {a b c : M m} (h1 : mLt a b) (h2 : mLt b c) : mLt a c := by
  rcases h1 with hd1 | ⟨hd1, hq1⟩ | ⟨hd1, hq1, ht1⟩ <;>
  rcases h2 with hd2 | ⟨hd2, hq2⟩ | ⟨hd2, hq2, ht2⟩
  · exact Or.inl (lt_trans hd1 hd2)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl ⟨hd1.trans hd2, vecLt_trans hq1 hq2⟩)
  · exact Or.inr (Or.inl ⟨hd1.trans hd2, by rwa [← hq2]⟩)
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl ⟨hd1.trans hd2, by rwa [hq1]⟩)
  · exact Or.inr (Or.inr ⟨hd1.trans hd2, hq1.trans hq2, lt_trans ht1 ht2⟩)

lemma mLt_trichotomy {m : ℕ} (a b : M m) : mLt a b ∨ a = b ∨ mLt b a := by
  rcases lt_trichotomy (mDeg a) (mDeg b) with hd | hd | hd
  · exact Or.inl (Or.inl hd)
  · rcases vecLt_trichotomy (mQval a) (mQval b) with hq | hq | hq
    · exact Or.inl (Or.inr (Or.inl ⟨hd, hq⟩))
    · rcases lt_trichotomy (mTag a) (mTag b) with ht | ht | ht
      · exact Or.inl (Or.inr (Or.inr ⟨hd, hq, ht⟩))
      · exact Or.inr (Or.inl (m_ext_key hd hq ht))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hd.symm, hq.symm, ht⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hd.symm, hq⟩)))
  · exact Or.inr (Or.inr (Or.inl hd))

noncomputable instance instLinearOrderM (m : ℕ) : LinearOrder (M m) where
  le := mLe
  lt := mLt
  le_refl _ := Or.inl rfl
  le_trans a b c h1 h2 := by
    rcases h1 with rfl | h1
    · exact h2
    · rcases h2 with rfl | h2
      · exact Or.inr h1
      · exact Or.inr (mLt_trans h1 h2)
  le_antisymm a b h1 h2 := by
    rcases h1 with rfl | h1
    · rfl
    · rcases h2 with rfl | h2
      · rfl
      · exact False.elim (mLt_irrefl a (mLt_trans h1 h2))
  le_total a b := by
    rcases mLt_trichotomy a b with h | rfl | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inr h)
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl | hba)
      · exact mLt_irrefl _ h
      · exact mLt_irrefl _ (mLt_trans h hba)
    · rintro ⟨rfl | h, hnot⟩
      · exact False.elim (hnot (Or.inl rfl))
      · exact h
  toDecidableLE := Classical.decRel mLe

open Classical in
noncomputable def pairTag {m : ℕ} (x y : Gen m) : Fin 3 :=
  if ∃ z, isL x y z then 2
  else if ∃ z, isR x y z then 0
  else 1

lemma pairTag_comm {m : ℕ} (x y : Gen m) : pairTag x y = pairTag y x := by
  have hswap : ∀ z : Gen m, m3 x y z = m3 y x z := fun z => m3_swap12 x y z
  have hL : (∃ z, isL x y z) ↔ (∃ z, isL y x z) := by
    simp only [isL, hswap]
  have hR : (∃ z, isR x y z) ↔ (∃ z, isR y x z) := by
    simp only [isR, hswap]
  unfold pairTag
  by_cases h1 : ∃ z, isL x y z
  · rw [if_pos h1, if_pos (hL.mp h1)]
  · rw [if_neg h1, if_neg (mt hL.mpr h1)]
    by_cases h2 : ∃ z, isR x y z
    · rw [if_pos h2, if_pos (hR.mp h2)]
    · rw [if_neg h2, if_neg (mt hR.mpr h2)]

noncomputable def mAdd {m : ℕ} : M m → M m → M m
  | .zero, b => b
  | a, .zero => a
  | .g1 x, .g1 y => .g2 (phi x + phi y) (pairTag x y)
  | .g2 v t, .g1 x => .g3 (v + phi x) (if v + phi x = targetS m then t else 1)
  | .g1 x, .g2 v t => .g3 (phi x + v) (if phi x + v = targetS m then t else 1)
  | _, _ => .top

lemma mAdd_zero {m : ℕ} (a : M m) : mAdd a .zero = a := by
  cases a <;> rfl

lemma zero_mAdd {m : ℕ} (a : M m) : mAdd .zero a = a := rfl

lemma mAdd_comm {m : ℕ} (a b : M m) : mAdd a b = mAdd b a := by
  cases a <;> cases b <;> simp [mAdd, add_comm, pairTag_comm]

lemma mAdd_assoc {m : ℕ} (a b c : M m) : mAdd (mAdd a b) c = mAdd a (mAdd b c) := by
  cases a <;> cases b <;> cases c
  all_goals try rfl
  -- Only nontrivial case: g1 x, g1 y, g1 z
  rename_i x y z
  simp only [mAdd, add_assoc]
  by_cases hS : phi x + (phi y + phi z) = targetS m
  · have hS' : phi x + phi y + phi z = targetS m := by rwa [add_assoc]
    simp only [hS, ↓reduceIte]
    congr 1
    rcases (phi_sum_eq_targetS_iff x y z).mp hS' with hL | hR
    · have h1 : ∃ w, isL x y w := ⟨z, hL⟩
      have h2 : ∃ w, isL y z w := by
        rcases hL with ⟨i, hi⟩
        exact ⟨x, i, (m3_rot x y z).symm.trans hi⟩
      simp [pairTag, h1, h2]
    · have hR1 : ∃ w, isR x y w := ⟨z, hR⟩
      have hR2 : ∃ w, isR y z w := by
        rcases hR with ⟨i, hi⟩
        exact ⟨x, i, (m3_rot x y z).symm.trans hi⟩
      have hnL1 : ¬ ∃ w, isL x y w := fun h => not_isL_and_isR_pair x y ⟨h, hR1⟩
      have hnL2 : ¬ ∃ w, isL y z w := fun h => not_isL_and_isR_pair y z ⟨h, hR2⟩
      simp [pairTag, hnL1, hnL2, hR1, hR2]
  · simp [hS]

noncomputable def mNsmul {m : ℕ} : ℕ → M m → M m
  | 0, _ => M.zero
  | n + 1, a => mAdd (mNsmul n a) a

noncomputable instance instAddCommMonoidM (m : ℕ) : AddCommMonoid (M m) where
  add := mAdd
  zero := M.zero
  zero_add := zero_mAdd
  add_zero := mAdd_zero
  add_comm := mAdd_comm
  add_assoc := mAdd_assoc
  nsmul := mNsmul
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl

lemma mAdd_le_mAdd_right {m : ℕ} {a b : M m} (h : a ≤ b) (c : M m) : a + c ≤ b + c := by
  change mLe (mAdd a c) (mAdd b c)
  rcases h with rfl | hlt
  · exact Or.inl rfl
  · have hdeg : mDeg a ≤ mDeg b := by
      rcases hlt with hd | ⟨hd, _⟩ | ⟨hd, _, _⟩ <;> omega
    cases c with
    | zero =>
      rw [mAdd_zero, mAdd_zero]
      exact Or.inr hlt
    | top =>
      cases a <;> cases b <;> simp [mAdd] <;> exact Or.inl rfl
    | g3 v t =>
      cases a <;> cases b
      all_goals try (simp [mAdd]; exact Or.inl rfl)
      all_goals try (simp [mDeg] at hdeg; done)
      all_goals (right; left; simp [mAdd, mDeg])
    | g2 v t =>
      cases a <;> cases b
      all_goals try (simp [mAdd]; exact Or.inl rfl)
      all_goals try (simp [mDeg] at hdeg; done)
      all_goals try (right; left; simp [mAdd, mDeg]; done)
      rename_i x y
      have hq : vecLt (phi x) (phi y) := by
        rcases hlt with h1 | ⟨_, h2⟩ | ⟨_, _, h3⟩
        · simp [mDeg] at h1
        · exact h2
        · simp [mTag] at h3
      exact Or.inr (Or.inr (Or.inl ⟨rfl, vecLt_add_right hq v⟩))
    | g1 z =>
      cases a <;> cases b
      all_goals try (simp [mAdd]; exact Or.inl rfl)
      all_goals try (simp [mDeg] at hdeg; done)
      all_goals try (right; left; simp [mAdd, mDeg]; done)
      · rename_i x y
        have hq : vecLt (phi x) (phi y) := by
          rcases hlt with h1 | ⟨_, h2⟩ | ⟨_, _, h3⟩
          · simp [mDeg] at h1
          · exact h2
          · simp [mTag] at h3
        exact Or.inr (Or.inr (Or.inl ⟨rfl, vecLt_add_right hq (phi z)⟩))
      · rename_i u t1 v t2
        rcases hlt with h1 | ⟨_, h2⟩ | ⟨_, h2, h3⟩
        · simp [mDeg] at h1
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, vecLt_add_right h2 (phi z)⟩))
        · simp only [mQval, mTag] at h2 h3
          subst h2
          by_cases hS : u + phi z = targetS m
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by simp [mAdd, mTag, hS, h3]⟩))
          · exact Or.inl (by simp [mAdd, hS])

lemma mAdd_le_mAdd {m : ℕ} {a b c d : M m} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have h1' : a + c ≤ b + c := mAdd_le_mAdd_right h1 c
  have h2' : b + c ≤ b + d := by
    rw [add_comm b c, add_comm b d]
    exact mAdd_le_mAdd_right h2 b
  exact le_trans h1' h2'

/-! #### 3.4. Degree, Valuation, and the `< 3n`-Variable Theorem on `M m` -/

lemma mDeg_le_four {m : ℕ} (a : M m) : mDeg a ≤ 4 := by
  cases a <;> simp [mDeg]

lemma mDeg_eq_zero_iff {m : ℕ} (a : M m) : mDeg a = 0 ↔ a = M.zero := by
  cases a <;> simp [mDeg]

lemma mDeg_eq_four_iff {m : ℕ} (a : M m) : mDeg a = 4 ↔ a = M.top := by
  cases a <;> simp [mDeg]

lemma mAdd_ne_top_iff {m : ℕ} (a b : M m) : a + b ≠ M.top ↔ mDeg a + mDeg b ≤ 3 := by
  change mAdd a b ≠ M.top ↔ mDeg a + mDeg b ≤ 3
  cases a <;> cases b <;> simp [mAdd, mDeg]

lemma mDeg_mAdd_of_le {m : ℕ} (a b : M m) (h : mDeg a + mDeg b ≤ 3) :
    mDeg (a + b) = mDeg a + mDeg b := by
  change mDeg (mAdd a b) = mDeg a + mDeg b
  cases a <;> cases b <;> simp [mAdd, mDeg] at h ⊢

lemma mQval_mAdd_of_le {m : ℕ} (a b : M m) (h : mDeg a + mDeg b ≤ 3) :
    mQval (a + b) = mQval a + mQval b := by
  change mQval (mAdd a b) = mQval a + mQval b
  cases a <;> cases b <;> simp [mAdd, mDeg, mQval] at h ⊢

lemma m_not_top_lt {m : ℕ} (a : M m) : ¬ (M.top < a) := by
  rintro (h | ⟨h, _⟩ | ⟨h, _, _⟩)
  · have hle := mDeg_le_four a
    change 4 < mDeg a at h
    omega
  · have ha : a = M.top := (mDeg_eq_four_iff a).mp h.symm
    subst ha; exact vecLt_irrefl _ ‹_›
  · have ha : a = M.top := (mDeg_eq_four_iff a).mp h.symm
    subst ha; exact lt_irrefl _ ‹_›

lemma mDeg_le_of_lt {m : ℕ} {a b : M m} (h : a < b) : mDeg a ≤ mDeg b := by
  rcases h with hd | ⟨hd, _⟩ | ⟨hd, _, _⟩ <;> omega

lemma nsmul_M_props {m : ℕ} (c : ℕ) (a : M m) :
    (c • a ≠ M.top ↔ c * mDeg a ≤ 3) ∧
    (c * mDeg a ≤ 3 → mDeg (c • a) = c * mDeg a ∧ mQval (c • a) = c • mQval a) := by
  induction c with
  | zero =>
    simp [mDeg, mQval, show (0 : M m) = M.zero from rfl]
  | succ c ih =>
    have hsucc : (c + 1) • a = c • a + a := by rw [add_nsmul, one_nsmul]
    rw [hsucc]
    constructor
    · rw [mAdd_ne_top_iff]
      constructor
      · intro hle
        have hc_ne : c • a ≠ M.top := by
          intro htop
          rw [htop] at hle
          change 4 + mDeg a ≤ 3 at hle
          omega
        have hcle : c * mDeg a ≤ 3 := ih.1.mp hc_ne
        rw [(ih.2 hcle).1] at hle
        linarith
      · intro hle
        have hcle : c * mDeg a ≤ 3 := by nlinarith
        rw [(ih.2 hcle).1]
        linarith
    · intro hle
      have hcle : c * mDeg a ≤ 3 := by nlinarith
      have ⟨hd, hq⟩ := ih.2 hcle
      have hsum_le : mDeg (c • a) + mDeg a ≤ 3 := by rw [hd]; linarith
      refine ⟨?_, ?_⟩
      · rw [mDeg_mAdd_of_le _ _ hsum_le, hd]; ring
      · rw [mQval_mAdd_of_le _ _ hsum_le, hq, add_nsmul, one_nsmul]

lemma sum_M_props {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → M m) :
    ((∑ r ∈ s, f r) ≠ M.top ↔ ∑ r ∈ s, mDeg (f r) ≤ 3) ∧
    (∑ r ∈ s, mDeg (f r) ≤ 3 →
      mDeg (∑ r ∈ s, f r) = ∑ r ∈ s, mDeg (f r) ∧
      mQval (∑ r ∈ s, f r) = ∑ r ∈ s, mQval (f r)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [mDeg, mQval, show (0 : M m) = M.zero from rfl]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    constructor
    · rw [mAdd_ne_top_iff]
      constructor
      · intro hle
        have hs_ne : ∑ r ∈ s, f r ≠ M.top := by
          intro htop
          rw [htop] at hle
          change mDeg (f a) + 4 ≤ 3 at hle
          omega
        have hs_le : ∑ r ∈ s, mDeg (f r) ≤ 3 := ih.1.mp hs_ne
        rw [(ih.2 hs_le).1] at hle
        exact hle
      · intro hle
        have hs_le : ∑ r ∈ s, mDeg (f r) ≤ 3 := by omega
        rw [(ih.2 hs_le).1]
        exact hle
    · intro hle
      have hs_le : ∑ r ∈ s, mDeg (f r) ≤ 3 := by omega
      have ⟨hd, hq⟩ := ih.2 hs_le
      have hsum_le : mDeg (f a) + mDeg (∑ r ∈ s, f r) ≤ 3 := by rw [hd]; exact hle
      refine ⟨?_, ?_⟩
      · rw [mDeg_mAdd_of_le _ _ hsum_le, hd]
      · rw [mQval_mAdd_of_le _ _ hsum_le, hq, Finset.sum_insert ha]

noncomputable def evalLinM {m k : ℕ} (env : Fin k → M m) (s : Fin k → ℕ) : M m :=
  ∑ r : Fin k, s r • env r

lemma evalLinM_props {m k : ℕ} (env : Fin k → M m) (s : Fin k → ℕ) :
    (evalLinM env s ≠ M.top ↔ ∑ r : Fin k, s r * mDeg (env r) ≤ 3) ∧
    (∑ r : Fin k, s r * mDeg (env r) ≤ 3 →
      mDeg (evalLinM env s) = ∑ r : Fin k, s r * mDeg (env r) ∧
      mQval (evalLinM env s) = ∑ r : Fin k, s r • mQval (env r)) := by
  have hsum := sum_M_props Finset.univ (fun r : Fin k => s r • env r)
  have h1 : evalLinM env s ≠ M.top ↔ ∑ r : Fin k, s r * mDeg (env r) ≤ 3 := by
    change (∑ r : Fin k, s r • env r) ≠ M.top ↔ _
    rw [hsum.1]
    constructor
    · intro hle
      have heq : ∀ r : Fin k, mDeg (s r • env r) = s r * mDeg (env r) := by
        intro r
        have hr_le : mDeg (s r • env r) ≤ 3 :=
          le_trans (Finset.single_le_sum (f := fun r : Fin k => mDeg (s r • env r))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)) hle
        have hr_ne : s r • env r ≠ M.top := by
          intro htop; rw [htop] at hr_le; change 4 ≤ 3 at hr_le; omega
        exact ((nsmul_M_props (s r) (env r)).2 ((nsmul_M_props (s r) (env r)).1.mp hr_ne)).1
      simpa [heq] using hle
    · intro hle
      have heq : ∀ r : Fin k, mDeg (s r • env r) = s r * mDeg (env r) := by
        intro r
        have hr_le : s r * mDeg (env r) ≤ 3 :=
          le_trans (Finset.single_le_sum (f := fun r : Fin k => s r * mDeg (env r))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)) hle
        exact ((nsmul_M_props (s r) (env r)).2 hr_le).1
      simpa [heq] using hle
  refine ⟨h1, ?_⟩
  intro hle
  have hdeg_r : ∀ r : Fin k, mDeg (s r • env r) = s r * mDeg (env r) := by
    intro r
    have hr_le : s r * mDeg (env r) ≤ 3 :=
      le_trans (Finset.single_le_sum (f := fun r : Fin k => s r * mDeg (env r))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)) hle
    exact ((nsmul_M_props (s r) (env r)).2 hr_le).1
  have hqval_r : ∀ r : Fin k, mQval (s r • env r) = s r • mQval (env r) := by
    intro r
    have hr_le : s r * mDeg (env r) ≤ 3 :=
      le_trans (Finset.single_le_sum (f := fun r : Fin k => s r * mDeg (env r))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)) hle
    exact ((nsmul_M_props (s r) (env r)).2 hr_le).2
  have hle' : ∑ r : Fin k, mDeg (s r • env r) ≤ 3 := by simpa [hdeg_r] using hle
  have ⟨hd, hq⟩ := hsum.2 hle'
  refine ⟨?_, ?_⟩
  · change mDeg (∑ r : Fin k, s r • env r) = _
    rw [hd]
    exact Finset.sum_congr rfl fun r _ => hdeg_r r
  · change mQval (∑ r : Fin k, s r • env r) = _
    rw [hq]
    exact Finset.sum_congr rfl fun r _ => hqval_r r

lemma mDeg_evalLinM_le_lin {m k : ℕ} (env : Fin k → M m) (s : Fin k → ℕ) :
    mDeg (evalLinM env s) ≤ ∑ r : Fin k, s r * mDeg (env r) := by
  by_cases hle : ∑ r : Fin k, s r * mDeg (env r) ≤ 3
  · rw [((evalLinM_props env s).2 hle).1]
  · have htop : evalLinM env s = M.top := by
      by_contra hne
      exact hle ((evalLinM_props env s).1.mp hne)
    rw [htop]
    change 4 ≤ ∑ r : Fin k, s r * mDeg (env r)
    omega

def activeG1 {m k : ℕ} (env : Fin k → M m) (s : Fin k → ℕ) : Multiset (Gen m) :=
  ∑ r : Fin k, match env r with
    | M.g1 g => Multiset.replicate (s r) g
    | _ => 0

lemma multiset_card_finset_sum {α ι : Type*} (s : Finset ι) (f : ι → Multiset α) :
    (∑ r ∈ s, f r).card = ∑ r ∈ s, (f r).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma multiset_map_finset_sum {α β ι : Type*} (s : Finset ι) (f : ι → Multiset α) (g : α → β) :
    (∑ r ∈ s, f r).map g = ∑ r ∈ s, (f r).map g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma multiset_sum_finset_sum {α ι : Type*} [AddCommMonoid α] (s : Finset ι) (f : ι → Multiset α) :
    (∑ r ∈ s, f r).sum = ∑ r ∈ s, (f r).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma multiset_count_finset_sum {α ι : Type*} [DecidableEq α] (a : α) (s : Finset ι) (f : ι → Multiset α) :
    Multiset.count a (∑ r ∈ s, f r) = ∑ r ∈ s, Multiset.count a (f r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx, ih]

lemma activeG1_card {m k : ℕ} (env : Fin k → M m) (s : Fin k → ℕ)
    (h1 : ∀ r : Fin k, 0 < s r → mDeg (env r) ≤ 1) :
    (activeG1 env s).card = ∑ r : Fin k, s r * mDeg (env r) := by
  unfold activeG1
  rw [multiset_card_finset_sum]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hs : s r = 0
  · cases env r <;> simp [hs]
  · have hdeg := h1 r (Nat.pos_of_ne_zero hs)
    cases h : env r <;> rw [h] at hdeg <;> simp [mDeg] at hdeg ⊢

lemma activeG1_eval {m k : ℕ} (env : Fin k → M m) (s : Fin k → ℕ)
    (h1 : ∀ r : Fin k, 0 < s r → mDeg (env r) ≤ 1) :
    ((activeG1 env s).map M.g1).sum = evalLinM env s := by
  unfold activeG1 evalLinM
  rw [multiset_map_finset_sum, multiset_sum_finset_sum]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hs : s r = 0
  · cases env r <;> simp [hs]
  · have hdeg := h1 r (Nat.pos_of_ne_zero hs)
    cases h : env r <;> rw [h] at hdeg <;> simp [mDeg] at hdeg ⊢
    exact (nsmul_zero (s r)).symm

lemma activeG1_count {m k : ℕ} [DecidableEq (Gen m)] (env : Fin k → M m) (s : Fin k → ℕ) (g : Gen m) :
    Multiset.count g (activeG1 env s) =
      ∑ r : Fin k, if env r = M.g1 g then s r else 0 := by
  classical
  unfold activeG1
  rw [multiset_count_finset_sum]
  apply Finset.sum_congr rfl
  intro r _
  cases h : env r with
  | g1 g' =>
    simp [Multiset.count_replicate]
  | _ => simp

lemma exists_env_of_mem_activeG1 {m k : ℕ} (env : Fin k → M m) (s : Fin k → ℕ) {g : Gen m}
    (hg : g ∈ activeG1 env s) : ∃ r : Fin k, env r = M.g1 g := by
  classical
  have hpos : 0 < Multiset.count g (activeG1 env s) := Multiset.count_pos.mpr hg
  rw [activeG1_count] at hpos
  obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  by_cases h : env r = M.g1 g
  · exact ⟨r, h⟩
  · simp [h] at hr

lemma multiset_card_two {α : Type*} {s : Multiset α} (h : s.card = 2) :
    ∃ x y, s = x ::ₘ y ::ₘ 0 := by
  have hpos : 0 < s.card := by omega
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
  have ht : t.card = 1 := by simp at h; omega
  obtain ⟨y, rfl⟩ := Multiset.card_eq_one.mp ht
  exact ⟨x, y, rfl⟩

lemma multiset_card_three {α : Type*} {s : Multiset α} (h : s.card = 3) :
    ∃ x y z, s = m3 x y z := by
  have hpos : 0 < s.card := by omega
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
  have ht : t.card = 2 := by simp at h; omega
  obtain ⟨y, z, rfl⟩ := multiset_card_two ht
  exact ⟨x, y, z, rfl⟩

lemma evalLinM_eq_single_of_deg_eq {m k : ℕ} (env : Fin k → M m) (s : Fin k → ℕ)
    {r0 : Fin k} {D : ℕ} (hD : 0 < D) (hsum : ∑ r : Fin k, s r * mDeg (env r) = D)
    (hs0 : 0 < s r0) (hr0 : mDeg (env r0) = D) :
    evalLinM env s = env r0 := by
  have hrest : ∑ r ∈ Finset.univ.erase r0, s r * mDeg (env r) = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun r : Fin k => s r * mDeg (env r)) (Finset.mem_univ r0)
    rw [hsum, hr0] at hsplit
    have h1 : D ≤ s r0 * D := Nat.le_mul_of_pos_left D hs0
    omega
  have hs0_eq : s r0 = 1 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun r : Fin k => s r * mDeg (env r)) (Finset.mem_univ r0)
    rw [hsum, hr0, hrest, add_zero] at hsplit
    nlinarith
  unfold evalLinM
  rw [← Finset.add_sum_erase Finset.univ (fun r : Fin k => s r • env r) (Finset.mem_univ r0)]
  have hzero : ∑ r ∈ Finset.univ.erase r0, s r • env r = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    have hprod0 : s r * mDeg (env r) = 0 :=
      (Finset.sum_eq_zero_iff.mp hrest) r hr
    rcases mul_eq_zero.mp hprod0 with hsr | hdeg0
    · simp [hsr]
    · rw [(mDeg_eq_zero_iff (env r)).mp hdeg0]
      exact nsmul_zero (s r)
  rw [hs0_eq, one_nsmul, hzero, add_zero]

lemma evalLinM_eq_g2_add_g1 {m k : ℕ} (env : Fin k → M m) (s : Fin k → ℕ)
    {r0 : Fin k} {u : Q (2 * m + 3)} {t : Fin 3}
    (hsum : ∑ r : Fin k, s r * mDeg (env r) = 3)
    (hs0 : 0 < s r0) (hr0 : env r0 = M.g2 u t) :
    ∃ g : Gen m, evalLinM env s = M.g2 u t + M.g1 g := by
  have hd0 : mDeg (env r0) = 2 := by rw [hr0]; rfl
  have hsplit := Finset.add_sum_erase Finset.univ (fun r : Fin k => s r * mDeg (env r)) (Finset.mem_univ r0)
  rw [hsum, hd0] at hsplit
  have hs0_eq : s r0 = 1 := by omega
  have hrest : ∑ r ∈ Finset.univ.erase r0, s r * mDeg (env r) = 1 := by omega
  have hex : ∃ r1 ∈ Finset.univ.erase r0, s r1 * mDeg (env r1) ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by omega)
  obtain ⟨r1, hr1_mem, hr1_ne⟩ := hex
  have hr1_le : s r1 * mDeg (env r1) ≤ 1 := by
    rw [← hrest]
    exact Finset.single_le_sum (f := fun r : Fin k => s r * mDeg (env r)) (fun _ _ => Nat.zero_le _) hr1_mem
  have hr1_eq1 : s r1 * mDeg (env r1) = 1 := by omega
  have hs1_eq : s r1 = 1 := (mul_eq_one.mp hr1_eq1).1
  have hd1_eq : mDeg (env r1) = 1 := (mul_eq_one.mp hr1_eq1).2
  have hg1 : ∃ g : Gen m, env r1 = M.g1 g := by
    cases h : env r1 <;> rw [h] at hd1_eq <;> simp [mDeg] at hd1_eq
    exact ⟨_, rfl⟩
  obtain ⟨g, hg⟩ := hg1
  refine ⟨g, ?_⟩
  unfold evalLinM
  rw [← Finset.add_sum_erase Finset.univ (fun r : Fin k => s r • env r) (Finset.mem_univ r0)]
  rw [← Finset.add_sum_erase (Finset.univ.erase r0) (fun r : Fin k => s r • env r) hr1_mem]
  have hrest2 : ∑ r ∈ (Finset.univ.erase r0).erase r1, s r * mDeg (env r) = 0 := by
    have hsp := Finset.add_sum_erase (Finset.univ.erase r0) (fun r : Fin k => s r * mDeg (env r)) hr1_mem
    rw [hrest, hr1_eq1] at hsp
    omega
  have hzero : ∑ r ∈ (Finset.univ.erase r0).erase r1, s r • env r = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    have hprod0 : s r * mDeg (env r) = 0 := (Finset.sum_eq_zero_iff.mp hrest2) r hr
    rcases mul_eq_zero.mp hprod0 with hsr | hdeg0
    · simp [hsr]
    · rw [(mDeg_eq_zero_iff (env r)).mp hdeg0]
      exact nsmul_zero (s r)
  rw [hs0_eq, hs1_eq, one_nsmul, one_nsmul, hr0, hg, hzero, add_zero]

lemma g1_triple_eval {m : ℕ} (x y z : Gen m) :
    M.g1 x + M.g1 y + M.g1 z =
      M.g3 (phi x + phi y + phi z)
        (if phi x + phi y + phi z = targetS m then pairTag x y else 1) := rfl

lemma g1_triple_tag_of_isL {m : ℕ} {x y z : Gen m} (h : isL x y z) :
    M.g1 x + M.g1 y + M.g1 z = M.g3 (targetS m) 2 := by
  have hS : phi x + phi y + phi z = targetS m := (phi_sum_eq_targetS_iff x y z).mpr (Or.inl h)
  rw [g1_triple_eval, if_pos hS, hS]
  have h1 : ∃ w, isL x y w := ⟨z, h⟩
  simp [pairTag, h1]

lemma g1_triple_tag_of_isR {m : ℕ} {x y z : Gen m} (h : isR x y z) :
    M.g1 x + M.g1 y + M.g1 z = M.g3 (targetS m) 0 := by
  have hS : phi x + phi y + phi z = targetS m := (phi_sum_eq_targetS_iff x y z).mpr (Or.inr h)
  rw [g1_triple_eval, if_pos hS, hS]
  have hR : ∃ w, isR x y w := ⟨z, h⟩
  have hnL : ¬ ∃ w, isL x y w := fun hL => not_isL_and_isR_pair x y ⟨hL, hR⟩
  simp [pairTag, hnL, hR]

lemma count_Ltriple_0 {m : ℕ} [DecidableEq (Gen m)] (p t : ZMod (2 * m + 3)) :
    Multiset.count ((0 : Fin 3), t) (Ltriple p) = if p = t then 1 else 0 := by
  simp only [Ltriple, m3, Multiset.count_cons, Multiset.count_zero, Prod.mk.injEq]
  have h01 : ((0 : Fin 3) = 1) ↔ False := by decide
  have h02 : ((0 : Fin 3) = 2) ↔ False := by decide
  simp only [h01, h02, false_and, ↓reduceIte, true_and, add_zero]
  by_cases h : p = t <;> simp [h, eq_comm]

lemma count_Ltriple_1 {m : ℕ} [DecidableEq (Gen m)] (p t : ZMod (2 * m + 3)) :
    Multiset.count ((1 : Fin 3), t) (Ltriple p) = if p = t then 1 else 0 := by
  simp only [Ltriple, m3, Multiset.count_cons, Multiset.count_zero, Prod.mk.injEq]
  have h10 : ((1 : Fin 3) = 0) ↔ False := by decide
  have h12 : ((1 : Fin 3) = 2) ↔ False := by decide
  simp only [h10, h12, false_and, ↓reduceIte, true_and, zero_add, add_zero]
  by_cases h : p = t <;> simp [h, eq_comm]

lemma count_Rtriple_0 {m : ℕ} [DecidableEq (Gen m)] (q t : ZMod (2 * m + 3)) :
    Multiset.count ((0 : Fin 3), t) (Rtriple q) = if q = t then 1 else 0 := by
  simp only [Rtriple, m3, Multiset.count_cons, Multiset.count_zero, Prod.mk.injEq]
  have h01 : ((0 : Fin 3) = 1) ↔ False := by decide
  have h02 : ((0 : Fin 3) = 2) ↔ False := by decide
  simp only [h01, h02, false_and, ↓reduceIte, true_and, add_zero]
  by_cases h : q = t <;> simp [h, eq_comm]

lemma count_Rtriple_1 {m : ℕ} [DecidableEq (Gen m)] (q t : ZMod (2 * m + 3)) :
    Multiset.count ((1 : Fin 3), t + 1) (Rtriple q) = if q = t then 1 else 0 := by
  simp only [Rtriple, m3, Multiset.count_cons, Multiset.count_zero, Prod.mk.injEq]
  have h10 : ((1 : Fin 3) = 0) ↔ False := by decide
  have h12 : ((1 : Fin 3) = 2) ↔ False := by decide
  simp only [h10, h12, false_and, ↓reduceIte, true_and, zero_add, add_zero]
  have heq : (t + 1 = q + 1) ↔ q = t := by
    constructor <;> intro h <;> linear_combination -h
  by_cases h : q = t <;> simp [h, heq]

theorem farkas_holds_in_M {m k : ℕ} (hk : k < 3 * (2 * m + 3))
    (S T : List (Fin k → ℕ))
    (a : Fin S.length → ℕ) (b : Fin T.length → ℕ)
    (hW : ∑ i, a i = ∑ j, b j) (hW_pos : 0 < ∑ i, a i)
    (hineq : ∀ r : Fin k, (∑ i, a i * (S.get i) r) ≤ (∑ j, b j * (T.get j) r))
    (env : Fin k → M m) :
    ∃ (i : Fin S.length) (j : Fin T.length),
      evalLinM env (S.get i) ≤ evalLinM env (T.get j) := by
  classical
  by_contra hno
  push Not at hno
  -- Every T[j] < S[i] for all i, j
  obtain ⟨i0, _, hi0_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hW_pos.ne'
  have hi0 : 0 < a i0 := Nat.pos_of_ne_zero hi0_ne
  obtain ⟨j0, _, hj0_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hW ▸ hW_pos).ne'
  have hj0 : 0 < b j0 := Nat.pos_of_ne_zero hj0_ne
  -- Step 1: Every T[j] is != top, hence linDeg T[j] <= 3 and mDeg(eval T[j]) = linDeg T[j]
  let linDeg : (Fin k → ℕ) → ℕ := fun s => ∑ r : Fin k, s r * mDeg (env r)
  have hT_ne_top : ∀ j : Fin T.length, evalLinM env (T.get j) ≠ M.top := by
    intro j htop
    have hlt := hno i0 j
    rw [htop] at hlt
    exact m_not_top_lt _ hlt
  have hT_deg : ∀ j : Fin T.length,
      linDeg (T.get j) ≤ 3 ∧ mDeg (evalLinM env (T.get j)) = linDeg (T.get j) := by
    intro j
    have hle := (evalLinM_props env (T.get j)).1.mp (hT_ne_top j)
    exact ⟨hle, ((evalLinM_props env (T.get j)).2 hle).1⟩
  -- Step 2: Weighted degree balance forces equality of all active linDeg and of all positive-deg coords
  let W : ℕ := ∑ i, a i
  have hW_T : ∑ j, b j = W := hW.symm
  have hdeg_le_pair : ∀ (i : Fin S.length) (j : Fin T.length),
      linDeg (T.get j) ≤ linDeg (S.get i) := by
    intro i j
    calc linDeg (T.get j)
        = mDeg (evalLinM env (T.get j)) := (hT_deg j).2.symm
      _ ≤ mDeg (evalLinM env (S.get i)) := mDeg_le_of_lt (hno i j)
      _ ≤ linDeg (S.get i) := mDeg_evalLinM_le_lin env (S.get i)
  have hsum_deg_S : ∑ i, a i * linDeg (S.get i) =
      ∑ r : Fin k, (∑ i, a i * (S.get i) r) * mDeg (env r) := by
    simp only [linDeg, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro i _; ring
  have hsum_deg_T : ∑ j, b j * linDeg (T.get j) =
      ∑ r : Fin k, (∑ j, b j * (T.get j) r) * mDeg (env r) := by
    simp only [linDeg, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro j _; ring
  have hST_le : ∑ i, a i * linDeg (S.get i) ≤ ∑ j, b j * linDeg (T.get j) := by
    rw [hsum_deg_S, hsum_deg_T]
    exact Finset.sum_le_sum fun r _ => Nat.mul_le_mul_right _ (hineq r)
  have hTS_le : ∑ j, b j * linDeg (T.get j) ≤ ∑ i, a i * linDeg (S.get i) := by
    have hmul : W * ∑ j, b j * linDeg (T.get j) ≤ W * ∑ i, a i * linDeg (S.get i) := by
      have h1 : W * ∑ j, b j * linDeg (T.get j) =
          ∑ x : Fin S.length × Fin T.length, (a x.1 * b x.2) * linDeg (T.get x.2) := by
        rw [Fintype.sum_prod_type]
        dsimp [W]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _; ring
      have h2 : W * ∑ i, a i * linDeg (S.get i) =
          ∑ x : Fin S.length × Fin T.length, (a x.1 * b x.2) * linDeg (S.get x.1) := by
        rw [Fintype.sum_prod_type_right]
        rw [← hW_T, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _; ring
      rw [h1, h2]
      exact Finset.sum_le_sum fun x _ => Nat.mul_le_mul_left _ (hdeg_le_pair x.1 x.2)
    exact Nat.le_of_mul_le_mul_left hmul hW_pos
  have hsum_deg_eq : ∑ i, a i * linDeg (S.get i) = ∑ j, b j * linDeg (T.get j) :=
    le_antisymm hST_le hTS_le
  -- Coordinate-wise equality for all r with mDeg (env r) > 0
  have hcoord_eq : ∀ r : Fin k, 0 < mDeg (env r) →
      (∑ i, a i * (S.get i) r) = (∑ j, b j * (T.get j) r) := by
    intro r hr
    by_contra hne
    have hlt_r : (∑ i, a i * (S.get i) r) * mDeg (env r) <
        (∑ j, b j * (T.get j) r) * mDeg (env r) :=
      Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne (hineq r) hne) hr
    have hlt_tot : ∑ r' : Fin k, (∑ i, a i * (S.get i) r') * mDeg (env r') <
        ∑ r' : Fin k, (∑ j, b j * (T.get j) r') * mDeg (env r') := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
      exact Nat.add_lt_add_of_lt_of_le hlt_r
        (Finset.sum_le_sum fun r' _ => Nat.mul_le_mul_right _ (hineq r'))
    rw [← hsum_deg_S, ← hsum_deg_T, hsum_deg_eq] at hlt_tot
    exact lt_irrefl _ hlt_tot
  -- All active i (a i > 0) and active j (b j > 0) have the exact same linDeg = D <= 3
  have hdeg_all_eq : ∀ (i : Fin S.length) (j : Fin T.length),
      0 < a i → 0 < b j → linDeg (S.get i) = linDeg (T.get j) := by
    intro i j hai hbj
    by_contra hne
    have hlt_ij : linDeg (T.get j) < linDeg (S.get i) :=
      lt_of_le_of_ne (hdeg_le_pair i j) (Ne.symm hne)
    have hlt_prod :
        ∑ x : Fin S.length × Fin T.length, (a x.1 * b x.2) * linDeg (T.get x.2) <
        ∑ x : Fin S.length × Fin T.length, (a x.1 * b x.2) * linDeg (S.get x.1) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (i, j)),
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (i, j))]
      exact Nat.add_lt_add_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_left hlt_ij (Nat.mul_pos hai hbj))
        (Finset.sum_le_sum fun x _ => Nat.mul_le_mul_left _ (hdeg_le_pair x.1 x.2))
    have hL : ∑ x : Fin S.length × Fin T.length, (a x.1 * b x.2) * linDeg (T.get x.2) =
        W * ∑ j', b j' * linDeg (T.get j') := by
      rw [Fintype.sum_prod_type]
      dsimp [W]; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i' _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j' _; ring
    have hR : ∑ x : Fin S.length × Fin T.length, (a x.1 * b x.2) * linDeg (S.get x.1) =
        W * ∑ i', a i' * linDeg (S.get i') := by
      rw [Fintype.sum_prod_type_right, ← hW_T, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j' _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i' _; ring
    rw [hL, hR, hsum_deg_eq] at hlt_prod
    exact lt_irrefl _ hlt_prod
  let D : ℕ := linDeg (T.get j0)
  have hD_le : D ≤ 3 := (hT_deg j0).1
  have hS_linDeg : ∀ i : Fin S.length, 0 < a i → linDeg (S.get i) = D :=
    fun i hai => hdeg_all_eq i j0 hai hj0
  have hT_linDeg : ∀ j : Fin T.length, 0 < b j → linDeg (T.get j) = D :=
    fun j hbj => (hdeg_all_eq i0 j hi0 hbj).symm.trans (hS_linDeg i0 hi0)
  have hS_props : ∀ i : Fin S.length, 0 < a i →
      mDeg (evalLinM env (S.get i)) = D ∧
      mQval (evalLinM env (S.get i)) = ∑ r : Fin k, (S.get i) r • mQval (env r) := by
    intro i hai
    have hle : linDeg (S.get i) ≤ 3 := by rw [hS_linDeg i hai]; exact hD_le
    have hp := (evalLinM_props env (S.get i)).2 hle
    exact ⟨hp.1.trans (hS_linDeg i hai), hp.2⟩
  have hT_props : ∀ j : Fin T.length, 0 < b j →
      mDeg (evalLinM env (T.get j)) = D ∧
      mQval (evalLinM env (T.get j)) = ∑ r : Fin k, (T.get j) r • mQval (env r) := by
    intro j hbj
    have hle : linDeg (T.get j) ≤ 3 := by rw [hT_linDeg j hbj]; exact hD_le
    have hp := (evalLinM_props env (T.get j)).2 hle
    exact ⟨hp.1.trans (hT_linDeg j hbj), hp.2⟩
  -- Step 3: Weighted Q-value balance forces all active S[i] and T[j] to have the SAME mQval = vStar
  have hqval_sum_eq :
      (∑ i : Fin S.length, a i • mQval (evalLinM env (S.get i))) =
      (∑ j : Fin T.length, b j • mQval (evalLinM env (T.get j))) := by
    have hL : ∑ i : Fin S.length, a i • mQval (evalLinM env (S.get i)) =
        ∑ r : Fin k, (∑ i : Fin S.length, a i * (S.get i) r) • mQval (env r) := by
      have h1 : ∀ i : Fin S.length,
          a i • mQval (evalLinM env (S.get i)) =
          ∑ r : Fin k, (a i * (S.get i) r) • mQval (env r) := by
        intro i
        by_cases hai : a i = 0
        · simp [hai]
        · rw [(hS_props i (Nat.pos_of_ne_zero hai)).2, Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro r _; rw [mul_smul]
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_smul]
    have hR : ∑ j : Fin T.length, b j • mQval (evalLinM env (T.get j)) =
        ∑ r : Fin k, (∑ j : Fin T.length, b j * (T.get j) r) • mQval (env r) := by
      have h1 : ∀ j : Fin T.length,
          b j • mQval (evalLinM env (T.get j)) =
          ∑ r : Fin k, (b j * (T.get j) r) • mQval (env r) := by
        intro j
        by_cases hbj : b j = 0
        · simp [hbj]
        · rw [(hT_props j (Nat.pos_of_ne_zero hbj)).2, Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro r _; rw [mul_smul]
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_smul]
    rw [hL, hR]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hdeg0 : mDeg (env r) = 0
    · rw [(mDeg_eq_zero_iff (env r)).mp hdeg0]; simp [mQval]
    · rw [hcoord_eq r (Nat.pos_of_ne_zero hdeg0)]
  have hqval_le_pair : ∀ (i : Fin S.length) (j : Fin T.length),
      0 < a i → 0 < b j → vecLe (mQval (evalLinM env (T.get j))) (mQval (evalLinM env (S.get i))) := by
    intro i j hai hbj
    have hlt := hno i j
    have hd_eq : mDeg (evalLinM env (T.get j)) = mDeg (evalLinM env (S.get i)) :=
      (hT_props j hbj).1.trans (hS_props i hai).1.symm
    rcases hlt with hd | ⟨_, hq⟩ | ⟨_, hq, _⟩
    · omega
    · exact Or.inr hq
    · exact Or.inl hq
  have hqval_all_eq := vecLe_weighted_eq a b
    (fun i => mQval (evalLinM env (S.get i)))
    (fun j => mQval (evalLinM env (T.get j)))
    hW hqval_sum_eq hqval_le_pair
  let vStar : Q (2 * m + 3) := mQval (evalLinM env (T.get j0))
  have hS_qval : ∀ i : Fin S.length, 0 < a i → mQval (evalLinM env (S.get i)) = vStar :=
    fun i hai => hqval_all_eq i j0 hai hj0
  have hT_qval : ∀ j : Fin T.length, 0 < b j → mQval (evalLinM env (T.get j)) = vStar :=
    fun j hbj => (hqval_all_eq i0 j hi0 hbj).symm.trans (hS_qval i0 hi0)
  have htag_lt : ∀ (i : Fin S.length) (j : Fin T.length),
      0 < a i → 0 < b j → mTag (evalLinM env (T.get j)) < mTag (evalLinM env (S.get i)) := by
    intro i j hai hbj
    have hlt := hno i j
    have hd_eq : mDeg (evalLinM env (T.get j)) = mDeg (evalLinM env (S.get i)) :=
      (hT_props j hbj).1.trans (hS_props i hai).1.symm
    have hq_eq : mQval (evalLinM env (T.get j)) = mQval (evalLinM env (S.get i)) :=
      (hT_qval j hbj).trans (hS_qval i hai).symm
    rcases hlt with hd | ⟨_, hq⟩ | ⟨_, _, ht⟩
    · omega
    · rw [hq_eq] at hq; exact False.elim (vecLt_irrefl _ hq)
    · exact ht
  -- Step 4: Case split on D in {0, 1, 2, 3}
  have hD_cases : D = 0 ∨ D = 1 ∨ D = 2 ∨ D = 3 := by omega
  rcases hD_cases with hD0 | hD1 | hD2 | hD3
  · -- D = 0: both are M.zero
    have h1 : mTag (evalLinM env (S.get i0)) = 1 := by
      have hd : mDeg (evalLinM env (S.get i0)) = 0 := (hS_props i0 hi0).1.trans hD0
      rw [(mDeg_eq_zero_iff _).mp hd]; rfl
    have h2 : mTag (evalLinM env (T.get j0)) = 1 := by
      have hd : mDeg (evalLinM env (T.get j0)) = 0 := (hT_props j0 hj0).1.trans hD0
      rw [(mDeg_eq_zero_iff _).mp hd]; rfl
    have hlt := htag_lt i0 j0 hi0 hj0
    rw [h1, h2] at hlt; exact lt_irrefl _ hlt
  · -- D = 1: both are M.g1, so tags are both 1
    have htag1 : ∀ x : M m, mDeg x = 1 → mTag x = 1 := by
      intro x hx; cases x <;> simp [mDeg, mTag] at hx ⊢
    have h1 := htag1 _ ((hS_props i0 hi0).1.trans hD1)
    have h2 := htag1 _ ((hT_props j0 hj0).1.trans hD1)
    have hlt := htag_lt i0 j0 hi0 hj0
    rw [h1, h2] at hlt; exact lt_irrefl _ hlt
  · -- D = 2
    by_cases hdeg2 : ∃ r : Fin k, mDeg (env r) = 2 ∧ 0 < ∑ i, a i * (S.get i) r
    · rcases hdeg2 with ⟨r0, hr0_deg, hr0_pos⟩
      obtain ⟨i1, _, hi1_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr0_pos.ne'
      have hai1 : 0 < a i1 := Nat.pos_of_ne_zero fun h => hi1_ne (by simp [h])
      have hsr1 : 0 < (S.get i1) r0 := Nat.pos_of_ne_zero fun h => hi1_ne (by simp [h])
      have hr0_posT : 0 < ∑ j, b j * (T.get j) r0 := by
        rw [← hcoord_eq r0 (by omega)]; exact hr0_pos
      obtain ⟨j1, _, hj1_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr0_posT.ne'
      have hbj1 : 0 < b j1 := Nat.pos_of_ne_zero fun h => hj1_ne (by simp [h])
      have htr1 : 0 < (T.get j1) r0 := Nat.pos_of_ne_zero fun h => hj1_ne (by simp [h])
      have hSe := evalLinM_eq_single_of_deg_eq env (S.get i1) (by omega : 0 < 2)
        ((hS_linDeg i1 hai1).trans hD2) hsr1 hr0_deg
      have hTe := evalLinM_eq_single_of_deg_eq env (T.get j1) (by omega : 0 < 2)
        ((hT_linDeg j1 hbj1).trans hD2) htr1 hr0_deg
      have hlt := hno i1 j1
      rw [hSe, hTe] at hlt
      exact lt_irrefl _ hlt
    · -- No deg-2 active var: every active var in S[i] (a i > 0) and T[j] (b j > 0) has deg <= 1
      have hS_le1 : ∀ i : Fin S.length, 0 < a i → ∀ r : Fin k, 0 < (S.get i) r → mDeg (env r) ≤ 1 := by
        intro i hai r hsr
        have hle2 : mDeg (env r) ≤ 2 := by
          have h1 : (S.get i) r * mDeg (env r) ≤ linDeg (S.get i) :=
            Finset.single_le_sum (f := fun r : Fin k => (S.get i) r * mDeg (env r))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
          rw [hS_linDeg i hai, hD2] at h1
          nlinarith
        by_contra hgt
        have hdeg_eq2 : mDeg (env r) = 2 := by omega
        apply hdeg2
        refine ⟨r, hdeg_eq2, ?_⟩
        have hterm : 0 < a i * (S.get i) r := Nat.mul_pos hai hsr
        exact lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun i : Fin S.length => a i * (S.get i) r)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      have hT_le1 : ∀ j : Fin T.length, 0 < b j → ∀ r : Fin k, 0 < (T.get j) r → mDeg (env r) ≤ 1 := by
        intro j hbj r htr
        have hle2 : mDeg (env r) ≤ 2 := by
          have h1 : (T.get j) r * mDeg (env r) ≤ linDeg (T.get j) :=
            Finset.single_le_sum (f := fun r : Fin k => (T.get j) r * mDeg (env r))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
          rw [hT_linDeg j hbj, hD2] at h1
          nlinarith
        by_contra hgt
        have hdeg_eq2 : mDeg (env r) = 2 := by omega
        apply hdeg2
        refine ⟨r, hdeg_eq2, ?_⟩
        rw [hcoord_eq r (by omega)]
        have hterm : 0 < b j * (T.get j) r := Nat.mul_pos hbj htr
        exact lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun j : Fin T.length => b j * (T.get j) r)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
      -- Count conservation on activeG1
      have hg_count_eq : ∀ g : Gen m,
          (∑ i : Fin S.length, a i * Multiset.count g (activeG1 env (S.get i))) =
          (∑ j : Fin T.length, b j * Multiset.count g (activeG1 env (T.get j))) := by
        intro g
        simp_rw [activeG1_count, Finset.mul_sum]
        conv_lhs => rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro r _
        by_cases hr : env r = M.g1 g
        · simp only [hr, ↓reduceIte]
          exact hcoord_eq r (by rw [hr]; simp [mDeg])
        · simp [hr]
      have hcard_i0 : (activeG1 env (S.get i0)).card = 2 :=
        (activeG1_card env (S.get i0) (hS_le1 i0 hi0)).trans ((hS_linDeg i0 hi0).trans hD2)
      obtain ⟨g, g1, hmsS⟩ := multiset_card_two hcard_i0
      have hg_posS : 0 < ∑ i, a i * Multiset.count g (activeG1 env (S.get i)) := by
        have hg_cnt : 0 < Multiset.count g (activeG1 env (S.get i0)) := by
          rw [hmsS]; simp
        exact lt_of_lt_of_le (Nat.mul_pos hi0 hg_cnt)
          (Finset.single_le_sum (f := fun i : Fin S.length => a i * Multiset.count g (activeG1 env (S.get i)))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0))
      have hg_posT : 0 < ∑ j, b j * Multiset.count g (activeG1 env (T.get j)) := by
        rw [← hg_count_eq g]; exact hg_posS
      obtain ⟨j1, _, hj1_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg_posT.ne'
      have hbj1 : 0 < b j1 := Nat.pos_of_ne_zero fun h => hj1_ne (by simp [h])
      have hg_memT : g ∈ activeG1 env (T.get j1) := by
        apply Multiset.count_pos.mp
        exact Nat.pos_of_ne_zero fun h => hj1_ne (by rw [h, mul_zero])
      obtain ⟨t', ht'⟩ := Multiset.exists_cons_of_mem hg_memT
      have hcard_j1 : (activeG1 env (T.get j1)).card = 2 :=
        (activeG1_card env (T.get j1) (hT_le1 j1 hbj1)).trans ((hT_linDeg j1 hbj1).trans hD2)
      have ht'_card : t'.card = 1 := by rw [ht'] at hcard_j1; simp at hcard_j1; omega
      obtain ⟨g2, rfl⟩ := Multiset.card_eq_one.mp ht'_card
      have hSe : evalLinM env (S.get i0) = M.g1 g + M.g1 g1 := by
        rw [← activeG1_eval env (S.get i0) (hS_le1 i0 hi0), hmsS]; simp
      have hTe : evalLinM env (T.get j1) = M.g1 g + M.g1 g2 := by
        rw [← activeG1_eval env (T.get j1) (hT_le1 j1 hbj1), ht']; simp
      have hqeq : phi g + phi g1 = phi g + phi g2 := by
        have h1 := hS_qval i0 hi0
        have h2 := hT_qval j1 hbj1
        rw [hSe] at h1; rw [hTe] at h2
        exact h1.trans h2.symm
      have hg12 : g1 = g2 := phi_injective (add_left_cancel hqeq)
      have hlt := hno i0 j1
      rw [hSe, hTe, hg12] at hlt
      exact lt_irrefl _ hlt
  · -- D = 3
    -- Subcase 4a: no deg-3 active var
    have hno_deg3 : ∀ r : Fin k, mDeg (env r) = 3 → ∑ i, a i * (S.get i) r = 0 := by
      intro r hr_deg
      by_contra hne
      have hr_pos : 0 < ∑ i, a i * (S.get i) r := Nat.pos_of_ne_zero hne
      obtain ⟨i1, _, hi1_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr_pos.ne'
      have hai1 : 0 < a i1 := Nat.pos_of_ne_zero fun h => hi1_ne (by simp [h])
      have hsr1 : 0 < (S.get i1) r := Nat.pos_of_ne_zero fun h => hi1_ne (by simp [h])
      have hr_posT : 0 < ∑ j, b j * (T.get j) r := by rw [← hcoord_eq r (by omega)]; exact hr_pos
      obtain ⟨j1, _, hj1_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr_posT.ne'
      have hbj1 : 0 < b j1 := Nat.pos_of_ne_zero fun h => hj1_ne (by simp [h])
      have htr1 : 0 < (T.get j1) r := Nat.pos_of_ne_zero fun h => hj1_ne (by simp [h])
      have hSe := evalLinM_eq_single_of_deg_eq env (S.get i1) (by omega : 0 < 3)
        ((hS_linDeg i1 hai1).trans hD3) hsr1 hr_deg
      have hTe := evalLinM_eq_single_of_deg_eq env (T.get j1) (by omega : 0 < 3)
        ((hT_linDeg j1 hbj1).trans hD3) htr1 hr_deg
      have hlt := hno i1 j1
      rw [hSe, hTe] at hlt
      exact lt_irrefl _ hlt
    -- Helper: if linDeg s = 3 and no deg-3 var active, then either g2+g1 or g1+g1+g1
    have hdecomp3 : ∀ (s : Fin k → ℕ), linDeg s = 3 → (∀ r, 0 < s r → mDeg (env r) ≤ 2) →
        (∃ r0 u t g, 0 < s r0 ∧ env r0 = M.g2 u t ∧ evalLinM env s = M.g2 u t + M.g1 g) ∨
        ((∀ r, 0 < s r → mDeg (env r) ≤ 1) ∧
          ∃ x y z, activeG1 env s = m3 x y z ∧ evalLinM env s = M.g1 x + M.g1 y + M.g1 z) := by
      intro s hlin hle2
      by_cases hex2 : ∃ r0 : Fin k, 0 < s r0 ∧ mDeg (env r0) = 2
      · rcases hex2 with ⟨r0, hs0, hd0⟩
        have hg2 : ∃ u t, env r0 = M.g2 u t := by
          cases h : env r0 <;> rw [h] at hd0 <;> simp [mDeg] at hd0
          exact ⟨_, _, rfl⟩
        obtain ⟨u, t, hr0⟩ := hg2
        obtain ⟨g, hev⟩ := evalLinM_eq_g2_add_g1 env s hlin hs0 hr0
        exact Or.inl ⟨r0, u, t, g, hs0, hr0, hev⟩
      · right
        have hle1 : ∀ r, 0 < s r → mDeg (env r) ≤ 1 := by
          intro r hsr
          have h2 := hle2 r hsr
          by_contra hgt
          exact hex2 ⟨r, hsr, by omega⟩
        have hcard : (activeG1 env s).card = 3 := (activeG1_card env s hle1).trans hlin
        obtain ⟨x, y, z, hms⟩ := multiset_card_three hcard
        refine ⟨hle1, x, y, z, hms, ?_⟩
        rw [← activeG1_eval env s hle1, hms]
        simp [m3, add_assoc]
    have hS_le2 : ∀ i : Fin S.length, 0 < a i → ∀ r, 0 < (S.get i) r → mDeg (env r) ≤ 2 := by
      intro i hai r hsr
      have hle3 : mDeg (env r) ≤ 3 := by
        have h1 : (S.get i) r * mDeg (env r) ≤ linDeg (S.get i) :=
          Finset.single_le_sum (f := fun r : Fin k => (S.get i) r * mDeg (env r))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
        rw [hS_linDeg i hai, hD3] at h1
        nlinarith
      by_contra hgt
      have hdeg3 : mDeg (env r) = 3 := by omega
      have h0 := hno_deg3 r hdeg3
      have hpos : 0 < ∑ i', a i' * (S.get i') r :=
        lt_of_lt_of_le (Nat.mul_pos hai hsr)
          (Finset.single_le_sum (f := fun i' : Fin S.length => a i' * (S.get i') r)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      omega
    have hT_le2 : ∀ j : Fin T.length, 0 < b j → ∀ r, 0 < (T.get j) r → mDeg (env r) ≤ 2 := by
      intro j hbj r htr
      have hle3 : mDeg (env r) ≤ 3 := by
        have h1 : (T.get j) r * mDeg (env r) ≤ linDeg (T.get j) :=
          Finset.single_le_sum (f := fun r : Fin k => (T.get j) r * mDeg (env r))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
        rw [hT_linDeg j hbj, hD3] at h1
        nlinarith
      by_contra hgt
      have hdeg3 : mDeg (env r) = 3 := by omega
      have h0 := hno_deg3 r hdeg3
      rw [hcoord_eq r (by omega)] at h0
      have hpos : 0 < ∑ j', b j' * (T.get j') r :=
        lt_of_lt_of_le (Nat.mul_pos hbj htr)
          (Finset.single_le_sum (f := fun j' : Fin T.length => b j' * (T.get j') r)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
      omega
    -- Subcase 4b: vStar = targetS m
    have hvStar_eq : vStar = targetS m := by
      by_contra hvne
      have htag_one : ∀ s : Fin k → ℕ, linDeg s = 3 → (∀ r, 0 < s r → mDeg (env r) ≤ 2) →
          mQval (evalLinM env s) = vStar → mTag (evalLinM env s) = 1 := by
        intro s hlin hle2 hq
        rcases hdecomp3 s hlin hle2 with ⟨_, u, t, g, _, _, hev⟩ | ⟨_, x, y, z, _, hev⟩
        · rw [hev] at hq ⊢
          change mQval (M.g3 (u + phi g) _) = vStar at hq
          simp only [mQval] at hq
          rw [← hq] at hvne
          change mTag (M.g3 (u + phi g) (if u + phi g = targetS m then t else 1)) = 1
          simp [mTag, hvne]
        · rw [hev] at hq ⊢
          rw [g1_triple_eval] at hq ⊢
          simp only [mQval] at hq
          rw [← hq] at hvne
          simp [mTag, hvne]
      have h1 := htag_one (S.get i0) ((hS_linDeg i0 hi0).trans hD3) (hS_le2 i0 hi0) (hS_qval i0 hi0)
      have h2 := htag_one (T.get j0) ((hT_linDeg j0 hj0).trans hD3) (hT_le2 j0 hj0) (hT_qval j0 hj0)
      have hlt := htag_lt i0 j0 hi0 hj0
      rw [h1, h2] at hlt; exact lt_irrefl _ hlt
    -- Subcase 4c: no deg-2 active var either!
    have hno_deg2 : ∀ r : Fin k, mDeg (env r) = 2 → ∑ i, a i * (S.get i) r = 0 := by
      intro r hr_deg
      by_contra hne
      have hr_pos : 0 < ∑ i, a i * (S.get i) r := Nat.pos_of_ne_zero hne
      obtain ⟨i1, _, hi1_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr_pos.ne'
      have hai1 : 0 < a i1 := Nat.pos_of_ne_zero fun h => hi1_ne (by simp [h])
      have hsr1 : 0 < (S.get i1) r := Nat.pos_of_ne_zero fun h => hi1_ne (by simp [h])
      have hr_posT : 0 < ∑ j, b j * (T.get j) r := by rw [← hcoord_eq r (by omega)]; exact hr_pos
      obtain ⟨j1, _, hj1_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr_posT.ne'
      have hbj1 : 0 < b j1 := Nat.pos_of_ne_zero fun h => hj1_ne (by simp [h])
      have htr1 : 0 < (T.get j1) r := Nat.pos_of_ne_zero fun h => hj1_ne (by simp [h])
      have hg2 : ∃ u t, env r = M.g2 u t := by
        cases h : env r <;> rw [h] at hr_deg <;> simp [mDeg] at hr_deg
        exact ⟨_, _, rfl⟩
      obtain ⟨u, t, hr_eq⟩ := hg2
      obtain ⟨gS, hSe⟩ := evalLinM_eq_g2_add_g1 env (S.get i1) ((hS_linDeg i1 hai1).trans hD3) hsr1 hr_eq
      obtain ⟨gT, hTe⟩ := evalLinM_eq_g2_add_g1 env (T.get j1) ((hT_linDeg j1 hbj1).trans hD3) htr1 hr_eq
      have hqS : u + phi gS = targetS m := by
        have h1 := (hS_qval i1 hai1).trans hvStar_eq
        rw [hSe] at h1; exact h1
      have hqT : u + phi gT = targetS m := by
        have h1 := (hT_qval j1 hbj1).trans hvStar_eq
        rw [hTe] at h1; exact h1
      have hS_val : evalLinM env (S.get i1) = M.g3 (targetS m) t := by
        rw [hSe]; change M.g3 (u + phi gS) (if u + phi gS = targetS m then t else 1) = _
        simp [hqS]
      have hT_val : evalLinM env (T.get j1) = M.g3 (targetS m) t := by
        rw [hTe]; change M.g3 (u + phi gT) (if u + phi gT = targetS m then t else 1) = _
        simp [hqT]
      have hlt := hno i1 j1
      rw [hS_val, hT_val] at hlt
      exact lt_irrefl _ hlt
    -- Subcase 4d: every active variable has deg <= 1, every active S[i] is Ltriple and every active T[j] is Rtriple!
    have hS_le1 : ∀ i : Fin S.length, 0 < a i → ∀ r, 0 < (S.get i) r → mDeg (env r) ≤ 1 := by
      intro i hai r hsr
      have h2 := hS_le2 i hai r hsr
      by_contra hgt
      have hdeg2 : mDeg (env r) = 2 := by omega
      have h0 := hno_deg2 r hdeg2
      have hpos : 0 < ∑ i', a i' * (S.get i') r :=
        lt_of_lt_of_le (Nat.mul_pos hai hsr)
          (Finset.single_le_sum (f := fun i' : Fin S.length => a i' * (S.get i') r)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      omega
    have hT_le1 : ∀ j : Fin T.length, 0 < b j → ∀ r, 0 < (T.get j) r → mDeg (env r) ≤ 1 := by
      intro j hbj r htr
      have h2 := hT_le2 j hbj r htr
      by_contra hgt
      have hdeg2 : mDeg (env r) = 2 := by omega
      have h0 := hno_deg2 r hdeg2
      rw [hcoord_eq r (by omega)] at h0
      have hpos : 0 < ∑ j', b j' * (T.get j') r :=
        lt_of_lt_of_le (Nat.mul_pos hbj htr)
          (Finset.single_le_sum (f := fun j' : Fin T.length => b j' * (T.get j') r)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
      omega
    have hclassify : ∀ (s : Fin k → ℕ), linDeg s = 3 → (∀ r, 0 < s r → mDeg (env r) ≤ 1) →
        mQval (evalLinM env s) = targetS m →
        (mTag (evalLinM env s) = 2 ∧ ∃ p : ZMod (2 * m + 3), activeG1 env s = Ltriple p) ∨
        (mTag (evalLinM env s) = 0 ∧ ∃ q : ZMod (2 * m + 3), activeG1 env s = Rtriple q) := by
      intro s hlin hle1 hq
      have hcard : (activeG1 env s).card = 3 := (activeG1_card env s hle1).trans hlin
      obtain ⟨x, y, z, hms⟩ := multiset_card_three hcard
      have hev : evalLinM env s = M.g1 x + M.g1 y + M.g1 z := by
        rw [← activeG1_eval env s hle1, hms]; simp [m3, add_assoc]
      have hphi : phi x + phi y + phi z = targetS m := by
        rw [hev, g1_triple_eval] at hq; exact hq
      rcases (phi_sum_eq_targetS_iff x y z).mp hphi with hL | hR
      · left
        have hev2 : evalLinM env s = M.g3 (targetS m) 2 := hev.trans (g1_triple_tag_of_isL hL)
        rcases hL with ⟨p, hp⟩
        exact ⟨by rw [hev2]; rfl, p, hms.trans hp⟩
      · right
        have hev0 : evalLinM env s = M.g3 (targetS m) 0 := hev.trans (g1_triple_tag_of_isR hR)
        rcases hR with ⟨q, hq'⟩
        exact ⟨by rw [hev0]; rfl, q, hms.trans hq'⟩
    have hS_isL : ∀ i : Fin S.length, 0 < a i →
        ∃ p : ZMod (2 * m + 3), activeG1 env (S.get i) = Ltriple p := by
      intro i hai
      rcases hclassify (S.get i) ((hS_linDeg i hai).trans hD3) (hS_le1 i hai)
          ((hS_qval i hai).trans hvStar_eq) with ⟨_, hp⟩ | ⟨ht0, _⟩
      · exact hp
      · exfalso
        have hlt := htag_lt i j0 hai hj0
        rw [ht0] at hlt
        exact Nat.not_lt_zero _ hlt
    have hT_isR : ∀ j : Fin T.length, 0 < b j →
        ∃ q : ZMod (2 * m + 3), activeG1 env (T.get j) = Rtriple q := by
      intro j hbj
      rcases hclassify (T.get j) ((hT_linDeg j hbj).trans hD3) (hT_le1 j hbj)
          ((hT_qval j hbj).trans hvStar_eq) with ⟨ht2, _⟩ | ⟨_, hq⟩
      · exfalso
        have hlt := htag_lt i0 j hi0 hbj
        rw [ht2] at hlt
        have hlt_val : (2 : ℕ) < (mTag (evalLinM env (S.get i0))).val := hlt
        have hlt3 := (mTag (evalLinM env (S.get i0))).isLt
        omega
      · exact hq
    -- Pick p_i and q_j for active indices
    let pOf : Fin S.length → ZMod (2 * m + 3) := fun i =>
      if h : 0 < a i then (hS_isL i h).choose else 0
    let qOf : Fin T.length → ZMod (2 * m + 3) := fun j =>
      if h : 0 < b j then (hT_isR j h).choose else 0
    have hpOf : ∀ i : Fin S.length, 0 < a i → activeG1 env (S.get i) = Ltriple (pOf i) := by
      intro i hai; simp only [pOf, dif_pos hai]; exact (hS_isL i hai).choose_spec
    have hqOf : ∀ j : Fin T.length, 0 < b j → activeG1 env (T.get j) = Rtriple (qOf j) := by
      intro j hbj; simp only [qOf, dif_pos hbj]; exact (hT_isR j hbj).choose_spec
    -- Count conservation on Gen m
    have hg_count_eq : ∀ g : Gen m,
        (∑ i : Fin S.length, a i * Multiset.count g (activeG1 env (S.get i))) =
        (∑ j : Fin T.length, b j * Multiset.count g (activeG1 env (T.get j))) := by
      intro g
      simp_rw [activeG1_count, Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : env r = M.g1 g
      · simp only [hr, ↓reduceIte]
        exact hcoord_eq r (by rw [hr]; simp [mDeg])
      · simp [hr]
    let αW : ZMod (2 * m + 3) → ℕ := fun t => ∑ i : Fin S.length, if pOf i = t then a i else 0
    let βW : ZMod (2 * m + 3) → ℕ := fun t => ∑ j : Fin T.length, if qOf j = t then b j else 0
    have hα_eq_β : ∀ t : ZMod (2 * m + 3), αW t = βW t := by
      intro t
      have hg := hg_count_eq (0, t)
      have hL : (∑ i : Fin S.length, a i * Multiset.count ((0 : Fin 3), t) (activeG1 env (S.get i))) = αW t := by
        dsimp only [αW]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hai : a i = 0
        · simp [hai]
        · rw [hpOf i (Nat.pos_of_ne_zero hai), count_Ltriple_0]
          split_ifs <;> simp
      have hR : (∑ j : Fin T.length, b j * Multiset.count ((0 : Fin 3), t) (activeG1 env (T.get j))) = βW t := by
        dsimp only [βW]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hbj : b j = 0
        · simp [hbj]
        · rw [hqOf j (Nat.pos_of_ne_zero hbj), count_Rtriple_0]
          split_ifs <;> simp
      rw [← hL, ← hR, hg]
    have hα_succ_eq_β : ∀ t : ZMod (2 * m + 3), αW (t + 1) = βW t := by
      intro t
      have hg := hg_count_eq (1, t + 1)
      have hL : (∑ i : Fin S.length, a i * Multiset.count ((1 : Fin 3), t + 1) (activeG1 env (S.get i))) = αW (t + 1) := by
        dsimp only [αW]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hai : a i = 0
        · simp [hai]
        · rw [hpOf i (Nat.pos_of_ne_zero hai), count_Ltriple_1]
          split_ifs <;> simp
      have hR : (∑ j : Fin T.length, b j * Multiset.count ((1 : Fin 3), t + 1) (activeG1 env (T.get j))) = βW t := by
        dsimp only [βW]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hbj : b j = 0
        · simp [hbj]
        · rw [hqOf j (Nat.pos_of_ne_zero hbj), count_Rtriple_1]
          split_ifs <;> simp
      rw [← hL, ← hR, hg]
    have hα_const : ∀ t : ZMod (2 * m + 3), αW t = αW 0 := by
      have hnat : ∀ r : ℕ, αW (r : ZMod (2 * m + 3)) = αW 0 := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          rw [Nat.cast_add, Nat.cast_one, hα_succ_eq_β, ← hα_eq_β, ih]
      intro t
      rw [← ZMod.natCast_zmod_val t]
      exact hnat t.val
    have hα_sum : ∑ t : ZMod (2 * m + 3), αW t = W := by
      dsimp [αW, W]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp
    have hα0_pos : 0 < αW 0 := by
      by_contra h0
      have h0' : αW 0 = 0 := by omega
      have hW0 : W = 0 := by
        rw [← hα_sum]
        exact Finset.sum_eq_zero fun t _ => (hα_const t).trans h0'
      omega
    -- Every g in Gen m lies in the image of env!
    have hsurj : ∀ g : Gen m, ∃ r : Fin k, env r = M.g1 g := by
      rintro ⟨c, t⟩
      have hαt_pos : 0 < αW t := by rw [hα_const t]; exact hα0_pos
      obtain ⟨i1, _, hi1_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hαt_pos.ne'
      have hp1 : pOf i1 = t := by
        by_contra hne; simp [hne] at hi1_ne
      have hai1 : 0 < a i1 := by
        simp only [hp1, ↓reduceIte] at hi1_ne
        exact Nat.pos_of_ne_zero hi1_ne
      have hmem : (c, t) ∈ activeG1 env (S.get i1) := by
        rw [hpOf i1 hai1, hp1]
        fin_cases c <;> simp [Ltriple, m3]
      exact exists_env_of_mem_activeG1 env (S.get i1) hmem
    -- Cardinality contradiction: 3 * (2 * m + 3) <= k
    have hsub : Finset.univ.image (M.g1 (m := m)) ⊆ Finset.univ.image env := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨g, _, rfl⟩
      obtain ⟨r, hr⟩ := hsurj g
      exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩
    have hcard_g1 : (Finset.univ.image (M.g1 (m := m))).card = 3 * (2 * m + 3) := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => M.g1.inj h), Finset.card_univ]
      simp [Gen, ZMod.card]
    have hcard_env : (Finset.univ.image env).card ≤ k :=
      le_trans Finset.card_image_le (by simp)
    have hle : 3 * (2 * m + 3) ≤ k := by
      rw [← hcard_g1]
      exact le_trans (Finset.card_le_card hsub) hcard_env
    omega

/-! ### Section 4: Term Normalization, `A m`, Separating Identity, and `OMA.disproof` -/

def withTopAlg (α : Type) [AddCommMonoid α] [LinearOrder α] : Alg (WithTop α) where
  zero := ⊤
  one := ((0 : α) : WithTop α)
  add := min
  mul := (· + ·)
  gcd := min
  lcm := max

lemma withTopAlg_add (α : Type) [AddCommMonoid α] [LinearOrder α] : (withTopAlg α).add = min := rfl
lemma withTopAlg_mul (α : Type) [AddCommMonoid α] [LinearOrder α] : (withTopAlg α).mul = (· + ·) := rfl
lemma withTopAlg_gcd (α : Type) [AddCommMonoid α] [LinearOrder α] : (withTopAlg α).gcd = min := rfl
lemma withTopAlg_lcm (α : Type) [AddCommMonoid α] [LinearOrder α] : (withTopAlg α).lcm = max := rfl

noncomputable def A (m : ℕ) : Alg (WithTop (M m)) := withTopAlg (M m)

lemma valAlg_eq_withTopAlg : valAlg = withTopAlg ℕ := rfl

inductive PureTerm : Type
  | var : ℕ → PureTerm
  | one : PureTerm
  | meet : PureTerm → PureTerm → PureTerm
  | join : PureTerm → PureTerm → PureTerm
  | mul : PureTerm → PureTerm → PureTerm

def termVars : Term → Finset ℕ
  | .var i => {i}
  | .zero => ∅
  | .one => ∅
  | .add s t => termVars s ∪ termVars t
  | .mul s t => termVars s ∪ termVars t
  | .gcd s t => termVars s ∪ termVars t
  | .lcm s t => termVars s ∪ termVars t

def pureVars : PureTerm → Finset ℕ
  | .var i => {i}
  | .one => ∅
  | .meet s t => pureVars s ∪ pureVars t
  | .join s t => pureVars s ∪ pureVars t
  | .mul s t => pureVars s ∪ pureVars t

def evalPure {α : Type*} [AddCommMonoid α] [LinearOrder α] (env : ℕ → α) : PureTerm → α
  | .var i => env i
  | .one => 0
  | .meet s t => min (evalPure env s) (evalPure env t)
  | .join s t => max (evalPure env s) (evalPure env t)
  | .mul s t => evalPure env s + evalPure env t

lemma evalPure_congr {α : Type*} [AddCommMonoid α] [LinearOrder α]
    {env1 env2 : ℕ → α} (pt : PureTerm) (h : ∀ i ∈ pureVars pt, env1 i = env2 i) :
    evalPure env1 pt = evalPure env2 pt := by
  induction pt with
  | var i => exact h i (Finset.mem_singleton_self i)
  | one => rfl
  | meet s t ihs iht =>
    simp only [evalPure]
    rw [ihs (fun i hi => h i (Finset.mem_union_left _ hi)),
        iht (fun i hi => h i (Finset.mem_union_right _ hi))]
  | join s t ihs iht =>
    simp only [evalPure]
    rw [ihs (fun i hi => h i (Finset.mem_union_left _ hi)),
        iht (fun i hi => h i (Finset.mem_union_right _ hi))]
  | mul s t ihs iht =>
    simp only [evalPure]
    rw [ihs (fun i hi => h i (Finset.mem_union_left _ hi)),
        iht (fun i hi => h i (Finset.mem_union_right _ hi))]

open Classical in
noncomputable def elimTop (Z : ℕ → Prop) : Term → Option PureTerm
  | .var i => if Z i then none else some (.var i)
  | .zero => none
  | .one => some .one
  | .add s t =>
      match elimTop Z s, elimTop Z t with
      | none, b => b
      | a, none => a
      | some a, some b => some (.meet a b)
  | .gcd s t =>
      match elimTop Z s, elimTop Z t with
      | none, b => b
      | a, none => a
      | some a, some b => some (.meet a b)
  | .mul s t =>
      match elimTop Z s, elimTop Z t with
      | some a, some b => some (.mul a b)
      | _, _ => none
  | .lcm s t =>
      match elimTop Z s, elimTop Z t with
      | some a, some b => some (.join a b)
      | _, _ => none

lemma pureVars_elimTop {Z : ℕ → Prop} (t : Term) (pt : PureTerm) (h : elimTop Z t = some pt) :
    pureVars pt ⊆ termVars t ∧ ∀ i ∈ pureVars pt, ¬ Z i := by
  induction t generalizing pt with
  | var i =>
    simp only [elimTop] at h
    by_cases hZ : Z i
    · simp [hZ] at h
    · simp only [hZ, ↓reduceIte, Option.some.injEq] at h
      subst h
      refine ⟨Finset.Subset.refl _, fun j hj => ?_⟩
      rw [Finset.mem_singleton.mp hj]
      exact hZ
  | zero => simp [elimTop] at h
  | one =>
    simp only [elimTop, Option.some.injEq] at h
    subst h
    simp [pureVars]
  | add s t ihs iht =>
    simp only [elimTop] at h
    cases hs : elimTop Z s <;> cases ht : elimTop Z t <;> rw [hs, ht] at h <;> simp only at h
    · cases h
    · cases h
      have ⟨h1, h2⟩ := iht _ ht
      exact ⟨Finset.Subset.trans h1 Finset.subset_union_right, h2⟩
    · cases h
      have ⟨h1, h2⟩ := ihs _ hs
      exact ⟨Finset.Subset.trans h1 Finset.subset_union_left, h2⟩
    · cases h
      have ⟨h1s, h2s⟩ := ihs _ hs
      have ⟨h1t, h2t⟩ := iht _ ht
      refine ⟨Finset.union_subset_union h1s h1t, fun i hi => ?_⟩
      rcases Finset.mem_union.mp hi with hi | hi
      · exact h2s i hi
      · exact h2t i hi
  | gcd s t ihs iht =>
    simp only [elimTop] at h
    cases hs : elimTop Z s <;> cases ht : elimTop Z t <;> rw [hs, ht] at h <;> simp only at h
    · cases h
    · cases h
      have ⟨h1, h2⟩ := iht _ ht
      exact ⟨Finset.Subset.trans h1 Finset.subset_union_right, h2⟩
    · cases h
      have ⟨h1, h2⟩ := ihs _ hs
      exact ⟨Finset.Subset.trans h1 Finset.subset_union_left, h2⟩
    · cases h
      have ⟨h1s, h2s⟩ := ihs _ hs
      have ⟨h1t, h2t⟩ := iht _ ht
      refine ⟨Finset.union_subset_union h1s h1t, fun i hi => ?_⟩
      rcases Finset.mem_union.mp hi with hi | hi
      · exact h2s i hi
      · exact h2t i hi
  | mul s t ihs iht =>
    simp only [elimTop] at h
    cases hs : elimTop Z s <;> cases ht : elimTop Z t <;> rw [hs, ht] at h <;> simp only at h
    · cases h
    · cases h
    · cases h
    · cases h
      have ⟨h1s, h2s⟩ := ihs _ hs
      have ⟨h1t, h2t⟩ := iht _ ht
      refine ⟨Finset.union_subset_union h1s h1t, fun i hi => ?_⟩
      rcases Finset.mem_union.mp hi with hi | hi
      · exact h2s i hi
      · exact h2t i hi
  | lcm s t ihs iht =>
    simp only [elimTop] at h
    cases hs : elimTop Z s <;> cases ht : elimTop Z t <;> rw [hs, ht] at h <;> simp only at h
    · cases h
    · cases h
    · cases h
    · cases h
      have ⟨h1s, h2s⟩ := ihs _ hs
      have ⟨h1t, h2t⟩ := iht _ ht
      refine ⟨Finset.union_subset_union h1s h1t, fun i hi => ?_⟩
      rcases Finset.mem_union.mp hi with hi | hi
      · exact h2s i hi
      · exact h2t i hi

def finPart {α : Type*} [AddCommMonoid α] (env : ℕ → WithTop α) (i : ℕ) : α :=
  match env i with
  | ⊤ => 0
  | (a : α) => a

lemma eval_withTopAlg_eq_elimTop {α : Type} [AddCommMonoid α] [LinearOrder α]
    (env : ℕ → WithTop α) (t : Term) :
    eval (withTopAlg α) env t =
      match elimTop (fun i => env i = ⊤) t with
      | none => ⊤
      | some pt => ((evalPure (finPart env) pt : α) : WithTop α) := by
  induction t with
  | var i =>
    simp only [eval, elimTop]
    by_cases hZ : env i = ⊤
    · simp [hZ]
    · simp only [hZ, ↓reduceIte]
      cases h : env i with
      | top => exact False.elim (hZ h)
      | coe a => simp [evalPure, finPart, h]
  | zero => rfl
  | one => rfl
  | add s t ihs iht =>
    simp only [eval, withTopAlg_add, elimTop]
    rw [ihs, iht]
    cases elimTop (fun i => env i = ⊤) s <;> cases elimTop (fun i => env i = ⊤) t
    · exact min_top_left ⊤
    · exact min_top_left _
    · exact min_top_right _
    · simp [evalPure]
  | gcd s t ihs iht =>
    simp only [eval, withTopAlg_gcd, elimTop]
    rw [ihs, iht]
    cases elimTop (fun i => env i = ⊤) s <;> cases elimTop (fun i => env i = ⊤) t
    · exact min_top_left ⊤
    · exact min_top_left _
    · exact min_top_right _
    · simp [evalPure]
  | mul s t ihs iht =>
    simp only [eval, withTopAlg_mul, elimTop]
    rw [ihs, iht]
    cases elimTop (fun i => env i = ⊤) s <;> cases elimTop (fun i => env i = ⊤) t
    · exact WithTop.top_add ⊤
    · exact WithTop.top_add _
    · exact WithTop.add_top _
    · simp [evalPure, WithTop.coe_add]
  | lcm s t ihs iht =>
    simp only [eval, withTopAlg_lcm, elimTop]
    rw [ihs, iht]
    cases elimTop (fun i => env i = ⊤) s <;> cases elimTop (fun i => env i = ⊤) t
    · exact max_top_left ⊤
    · exact max_top_left _
    · exact max_top_right _
    · simp [evalPure]

/-! #### 4.2. Nonempty Lists, DNF, and CNF -/

structure NEList (α : Type*) where
  head : α
  tail : List α

def NEList.toList {α : Type*} (L : NEList α) : List α := L.head :: L.tail

def NEList.single {α : Type*} (a : α) : NEList α := ⟨a, []⟩

def NEList.map {α β : Type*} (f : α → β) (L : NEList α) : NEList β :=
  ⟨f L.head, L.tail.map f⟩

def NEList.append {α : Type*} (L1 L2 : NEList α) : NEList α :=
  ⟨L1.head, L1.tail ++ L2.toList⟩

def NEList.product {α β γ : Type*} (f : α → β → γ) (L1 : NEList α) (L2 : NEList β) : NEList γ :=
  ⟨f L1.head L2.head,
   (L2.tail.map (f L1.head)) ++ (L1.tail.flatMap fun a => L2.toList.map (f a))⟩

lemma NEList.toList_map {α β : Type*} (f : α → β) (L : NEList α) :
    (L.map f).toList = L.toList.map f := rfl

lemma NEList.mem_map {α β : Type*} {f : α → β} {L : NEList α} {b : β} :
    b ∈ (L.map f).toList ↔ ∃ a ∈ L.toList, f a = b := by
  rw [NEList.toList_map]
  exact List.mem_map

lemma NEList.mem_append {α : Type*} {L1 L2 : NEList α} {x : α} :
    x ∈ (L1.append L2).toList ↔ x ∈ L1.toList ∨ x ∈ L2.toList := by
  simp only [NEList.append, NEList.toList, List.mem_cons, List.mem_append]
  tauto

lemma NEList.mem_product {α β γ : Type*} {f : α → β → γ} {L1 : NEList α} {L2 : NEList β} {c : γ} :
    c ∈ (NEList.product f L1 L2).toList ↔ ∃ a ∈ L1.toList, ∃ b ∈ L2.toList, f a b = c := by
  simp only [NEList.product, NEList.toList, List.mem_cons, List.mem_append, List.mem_map,
    List.mem_flatMap]
  constructor
  · rintro (rfl | ⟨b, hb, rfl⟩ | ⟨a, ha, b, hb, rfl⟩)
    · exact ⟨L1.head, Or.inl rfl, L2.head, Or.inl rfl, rfl⟩
    · exact ⟨L1.head, Or.inl rfl, b, Or.inr hb, rfl⟩
    · exact ⟨a, Or.inr ha, b, hb, rfl⟩
  · rintro ⟨a, (rfl | ha), b, (rfl | hb), rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨b, hb, rfl⟩)
    · exact Or.inr (Or.inr ⟨a, ha, L2.head, Or.inl rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨a, ha, b, Or.inr hb, rfl⟩)

def foldMin {α : Type*} [LinearOrder α] (L : NEList α) : α :=
  L.tail.foldl min L.head

def foldMax {α : Type*} [LinearOrder α] (L : NEList α) : α :=
  L.tail.foldl max L.head

lemma foldl_min_props {α : Type*} [LinearOrder α] (l : List α) (acc : α) :
    (l.foldl min acc ≤ acc ∧ ∀ x ∈ l, l.foldl min acc ≤ x) ∧
    (l.foldl min acc = acc ∨ l.foldl min acc ∈ l) := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    have ⟨⟨h1, h2⟩, hmem⟩ := ih (min acc a)
    refine ⟨⟨le_trans h1 (min_le_left _ _), fun x hx => ?_⟩, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hxt
      · exact le_trans h1 (min_le_right _ _)
      · exact h2 x hxt
    · rcases hmem with heq | hmt
      · rcases le_total acc a with hle | hle
        · left; rw [heq, min_eq_left hle]
        · right; rw [heq, min_eq_right hle]; exact List.mem_cons_self
      · right; exact List.mem_cons_of_mem a hmt

lemma foldl_max_props {α : Type*} [LinearOrder α] (l : List α) (acc : α) :
    (acc ≤ l.foldl max acc ∧ ∀ x ∈ l, x ≤ l.foldl max acc) ∧
    (l.foldl max acc = acc ∨ l.foldl max acc ∈ l) := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    have ⟨⟨h1, h2⟩, hmem⟩ := ih (max acc a)
    refine ⟨⟨le_trans (le_max_left _ _) h1, fun x hx => ?_⟩, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hxt
      · exact le_trans (le_max_right _ _) h1
      · exact h2 x hxt
    · rcases hmem with heq | hmt
      · rcases le_total acc a with hle | hle
        · right; rw [heq, max_eq_right hle]; exact List.mem_cons_self
        · left; rw [heq, max_eq_left hle]
      · right; exact List.mem_cons_of_mem a hmt

lemma foldMin_le {α : Type*} [LinearOrder α] (L : NEList α) {x : α} (hx : x ∈ L.toList) :
    foldMin L ≤ x := by
  have ⟨⟨h1, h2⟩, _⟩ := foldl_min_props L.tail L.head
  rcases List.mem_cons.mp hx with rfl | hxt
  · exact h1
  · exact h2 x hxt

lemma foldMin_mem {α : Type*} [LinearOrder α] (L : NEList α) : foldMin L ∈ L.toList := by
  have ⟨_, hmem⟩ := foldl_min_props L.tail L.head
  rcases hmem with h1 | h2
  · exact List.mem_cons.mpr (Or.inl h1)
  · exact List.mem_cons_of_mem _ h2

lemma le_foldMax {α : Type*} [LinearOrder α] (L : NEList α) {x : α} (hx : x ∈ L.toList) :
    x ≤ foldMax L := by
  have ⟨⟨h1, h2⟩, _⟩ := foldl_max_props L.tail L.head
  rcases List.mem_cons.mp hx with rfl | hxt
  · exact h1
  · exact h2 x hxt

lemma foldMax_mem {α : Type*} [LinearOrder α] (L : NEList α) : foldMax L ∈ L.toList := by
  have ⟨_, hmem⟩ := foldl_max_props L.tail L.head
  rcases hmem with h1 | h2
  · exact List.mem_cons.mpr (Or.inl h1)
  · exact List.mem_cons_of_mem _ h2

lemma le_foldMin_iff {α : Type*} [LinearOrder α] (L : NEList α) (x : α) :
    x ≤ foldMin L ↔ ∀ a ∈ L.toList, x ≤ a :=
  ⟨fun h _ ha => le_trans h (foldMin_le L ha), fun h => h _ (foldMin_mem L)⟩

lemma foldMin_le_iff {α : Type*} [LinearOrder α] (L : NEList α) (x : α) :
    foldMin L ≤ x ↔ ∃ a ∈ L.toList, a ≤ x :=
  ⟨fun h => ⟨foldMin L, foldMin_mem L, h⟩, fun ⟨_, ha, hax⟩ => le_trans (foldMin_le L ha) hax⟩

lemma foldMax_le_iff {α : Type*} [LinearOrder α] (L : NEList α) (x : α) :
    foldMax L ≤ x ↔ ∀ a ∈ L.toList, a ≤ x :=
  ⟨fun h _ ha => le_trans (le_foldMax L ha) h, fun h => h _ (foldMax_mem L)⟩

lemma le_foldMax_iff {α : Type*} [LinearOrder α] (L : NEList α) (x : α) :
    x ≤ foldMax L ↔ ∃ a ∈ L.toList, x ≤ a :=
  ⟨fun h => ⟨foldMax L, foldMax_mem L, h⟩, fun ⟨_, ha, hxa⟩ => le_trans hxa (le_foldMax L ha)⟩

lemma foldMin_append {α : Type*} [LinearOrder α] (L1 L2 : NEList α) :
    foldMin (L1.append L2) = min (foldMin L1) (foldMin L2) := by
  apply le_antisymm
  · exact le_min
      ((foldMin_le_iff _ _).mpr ⟨foldMin L1, NEList.mem_append.mpr (Or.inl (foldMin_mem L1)), le_rfl⟩)
      ((foldMin_le_iff _ _).mpr ⟨foldMin L2, NEList.mem_append.mpr (Or.inr (foldMin_mem L2)), le_rfl⟩)
  · rw [le_foldMin_iff]
    intro a ha
    rcases NEList.mem_append.mp ha with h1 | h2
    · exact le_trans (min_le_left _ _) (foldMin_le L1 h1)
    · exact le_trans (min_le_right _ _) (foldMin_le L2 h2)

lemma foldMax_append {α : Type*} [LinearOrder α] (L1 L2 : NEList α) :
    foldMax (L1.append L2) = max (foldMax L1) (foldMax L2) := by
  apply le_antisymm
  · rw [foldMax_le_iff]
    intro a ha
    rcases NEList.mem_append.mp ha with h1 | h2
    · exact le_trans (le_foldMax L1 h1) (le_max_left _ _)
    · exact le_trans (le_foldMax L2 h2) (le_max_right _ _)
  · exact max_le
      ((le_foldMax_iff _ _).mpr ⟨foldMax L1, NEList.mem_append.mpr (Or.inl (foldMax_mem L1)), le_rfl⟩)
      ((le_foldMax_iff _ _).mpr ⟨foldMax L2, NEList.mem_append.mpr (Or.inr (foldMax_mem L2)), le_rfl⟩)

lemma min_foldMax {α : Type*} [LinearOrder α] (L1 L2 : NEList α) :
    min (foldMax L1) (foldMax L2) = foldMax (NEList.product min L1 L2) := by
  apply le_antisymm
  · exact (le_foldMax_iff _ _).mpr
      ⟨min (foldMax L1) (foldMax L2),
       NEList.mem_product.mpr ⟨foldMax L1, foldMax_mem L1, foldMax L2, foldMax_mem L2, rfl⟩,
       le_rfl⟩
  · rw [foldMax_le_iff]
    intro c hc
    rcases NEList.mem_product.mp hc with ⟨a, ha, b, hb, rfl⟩
    exact min_le_min (le_foldMax L1 ha) (le_foldMax L2 hb)

lemma max_foldMin {α : Type*} [LinearOrder α] (L1 L2 : NEList α) :
    max (foldMin L1) (foldMin L2) = foldMin (NEList.product max L1 L2) := by
  apply le_antisymm
  · rw [le_foldMin_iff]
    intro c hc
    rcases NEList.mem_product.mp hc with ⟨a, ha, b, hb, rfl⟩
    exact max_le_max (foldMin_le L1 ha) (foldMin_le L2 hb)
  · exact (foldMin_le_iff _ _).mpr
      ⟨max (foldMin L1) (foldMin L2),
       NEList.mem_product.mpr ⟨foldMin L1, foldMin_mem L1, foldMin L2, foldMin_mem L2, rfl⟩,
       le_rfl⟩

lemma foldMin_add {α : Type*} [AddCommMonoid α] [LinearOrder α]
    (hmono : ∀ {a b c d : α}, a ≤ b → c ≤ d → a + c ≤ b + d) (L1 L2 : NEList α) :
    foldMin L1 + foldMin L2 = foldMin (NEList.product (· + ·) L1 L2) := by
  apply le_antisymm
  · rw [le_foldMin_iff]
    intro c hc
    rcases NEList.mem_product.mp hc with ⟨a, ha, b, hb, rfl⟩
    exact hmono (foldMin_le L1 ha) (foldMin_le L2 hb)
  · exact (foldMin_le_iff _ _).mpr
      ⟨foldMin L1 + foldMin L2,
       NEList.mem_product.mpr ⟨foldMin L1, foldMin_mem L1, foldMin L2, foldMin_mem L2, rfl⟩,
       le_rfl⟩

lemma foldMax_add {α : Type*} [AddCommMonoid α] [LinearOrder α]
    (hmono : ∀ {a b c d : α}, a ≤ b → c ≤ d → a + c ≤ b + d) (L1 L2 : NEList α) :
    foldMax L1 + foldMax L2 = foldMax (NEList.product (· + ·) L1 L2) := by
  apply le_antisymm
  · exact (le_foldMax_iff _ _).mpr
      ⟨foldMax L1 + foldMax L2,
       NEList.mem_product.mpr ⟨foldMax L1, foldMax_mem L1, foldMax L2, foldMax_mem L2, rfl⟩,
       le_rfl⟩
  · rw [foldMax_le_iff]
    intro c hc
    rcases NEList.mem_product.mp hc with ⟨a, ha, b, hb, rfl⟩
    exact hmono (le_foldMax L1 ha) (le_foldMax L2 hb)

lemma foldMin_map_congr {α β : Type*} [LinearOrder β] (L : NEList α) (f g : α → β)
    (h : ∀ x ∈ L.toList, f x = g x) : foldMin (L.map f) = foldMin (L.map g) := by
  apply le_antisymm
  · rw [le_foldMin_iff]
    intro b hb
    rcases NEList.mem_map.mp hb with ⟨a, ha, rfl⟩
    rw [← h a ha]
    exact foldMin_le (L.map f) (NEList.mem_map.mpr ⟨a, ha, rfl⟩)
  · rw [le_foldMin_iff]
    intro b hb
    rcases NEList.mem_map.mp hb with ⟨a, ha, rfl⟩
    rw [h a ha]
    exact foldMin_le (L.map g) (NEList.mem_map.mpr ⟨a, ha, rfl⟩)

lemma foldMax_map_congr {α β : Type*} [LinearOrder β] (L : NEList α) (f g : α → β)
    (h : ∀ x ∈ L.toList, f x = g x) : foldMax (L.map f) = foldMax (L.map g) := by
  apply le_antisymm
  · rw [foldMax_le_iff]
    intro b hb
    rcases NEList.mem_map.mp hb with ⟨a, ha, rfl⟩
    rw [h a ha]
    exact le_foldMax (L.map g) (NEList.mem_map.mpr ⟨a, ha, rfl⟩)
  · rw [foldMax_le_iff]
    intro b hb
    rcases NEList.mem_map.mp hb with ⟨a, ha, rfl⟩
    rw [← h a ha]
    exact le_foldMax (L.map f) (NEList.mem_map.mpr ⟨a, ha, rfl⟩)

lemma foldMin_product_map {α β γ δ : Type*} [LinearOrder δ]
    (f : α → β → γ) (g : γ → δ) (h : α → δ) (k : β → δ) (op : δ → δ → δ)
    (heq : ∀ a b, g (f a b) = op (h a) (k b)) (L1 : NEList α) (L2 : NEList β) :
    foldMin ((NEList.product f L1 L2).map g) = foldMin (NEList.product op (L1.map h) (L2.map k)) := by
  apply le_antisymm
  · rw [le_foldMin_iff]
    intro d hd
    rcases NEList.mem_product.mp hd with ⟨x, hx, y, hy, rfl⟩
    rcases NEList.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases NEList.mem_map.mp hy with ⟨b, hb, rfl⟩
    rw [← heq a b]
    exact foldMin_le _ (NEList.mem_map.mpr ⟨f a b, NEList.mem_product.mpr ⟨a, ha, b, hb, rfl⟩, rfl⟩)
  · rw [le_foldMin_iff]
    intro d hd
    rcases NEList.mem_map.mp hd with ⟨c, hc, rfl⟩
    rcases NEList.mem_product.mp hc with ⟨a, ha, b, hb, rfl⟩
    rw [heq a b]
    exact foldMin_le _ (NEList.mem_product.mpr
      ⟨h a, NEList.mem_map.mpr ⟨a, ha, rfl⟩, k b, NEList.mem_map.mpr ⟨b, hb, rfl⟩, rfl⟩)

lemma foldMax_product_map {α β γ δ : Type*} [LinearOrder δ]
    (f : α → β → γ) (g : γ → δ) (h : α → δ) (k : β → δ) (op : δ → δ → δ)
    (heq : ∀ a b, g (f a b) = op (h a) (k b)) (L1 : NEList α) (L2 : NEList β) :
    foldMax ((NEList.product f L1 L2).map g) = foldMax (NEList.product op (L1.map h) (L2.map k)) := by
  apply le_antisymm
  · rw [foldMax_le_iff]
    intro d hd
    rcases NEList.mem_map.mp hd with ⟨c, hc, rfl⟩
    rcases NEList.mem_product.mp hc with ⟨a, ha, b, hb, rfl⟩
    rw [heq a b]
    exact le_foldMax _ (NEList.mem_product.mpr
      ⟨h a, NEList.mem_map.mpr ⟨a, ha, rfl⟩, k b, NEList.mem_map.mpr ⟨b, hb, rfl⟩, rfl⟩)
  · rw [foldMax_le_iff]
    intro d hd
    rcases NEList.mem_product.mp hd with ⟨x, hx, y, hy, rfl⟩
    rcases NEList.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases NEList.mem_map.mp hy with ⟨b, hb, rfl⟩
    rw [← heq a b]
    exact le_foldMax _ (NEList.mem_map.mpr ⟨f a b, NEList.mem_product.mpr ⟨a, ha, b, hb, rfl⟩, rfl⟩)

def evalLin {α : Type*} [AddCommMonoid α] (env : ℕ → α) (l : List ℕ) : α :=
  (l.map env).sum

lemma evalLin_append {α : Type*} [AddCommMonoid α] (env : ℕ → α) (l1 l2 : List ℕ) :
    evalLin env (l1 ++ l2) = evalLin env l1 + evalLin env l2 := by
  simp [evalLin]

def evalDNF {α : Type*} [AddCommMonoid α] [LinearOrder α]
    (env : ℕ → α) (D : NEList (NEList (List ℕ))) : α :=
  foldMax (D.map fun C => foldMin (C.map (evalLin env)))

def evalCNF {α : Type*} [AddCommMonoid α] [LinearOrder α]
    (env : ℕ → α) (C : NEList (NEList (List ℕ))) : α :=
  foldMin (C.map fun D => foldMax (D.map (evalLin env)))

def toDNF : PureTerm → NEList (NEList (List ℕ))
  | .var i => NEList.single (NEList.single [i])
  | .one => NEList.single (NEList.single [])
  | .join s t => (toDNF s).append (toDNF t)
  | .meet s t => NEList.product NEList.append (toDNF s) (toDNF t)
  | .mul s t => NEList.product (NEList.product (· ++ ·)) (toDNF s) (toDNF t)

def toCNF : PureTerm → NEList (NEList (List ℕ))
  | .var i => NEList.single (NEList.single [i])
  | .one => NEList.single (NEList.single [])
  | .meet s t => (toCNF s).append (toCNF t)
  | .join s t => NEList.product NEList.append (toCNF s) (toCNF t)
  | .mul s t => NEList.product (NEList.product (· ++ ·)) (toCNF s) (toCNF t)

lemma evalDNF_toDNF {α : Type*} [AddCommMonoid α] [LinearOrder α]
    (hmono : ∀ {a b c d : α}, a ≤ b → c ≤ d → a + c ≤ b + d)
    (env : ℕ → α) (pt : PureTerm) :
    evalDNF env (toDNF pt) = evalPure env pt := by
  induction pt with
  | var i => simp [evalDNF, toDNF, NEList.single, NEList.map, foldMax, foldMin, evalLin, evalPure]
  | one => simp [evalDNF, toDNF, NEList.single, NEList.map, foldMax, foldMin, evalLin, evalPure]
  | join s t ihs iht =>
    simp only [toDNF, evalPure]
    rw [← ihs, ← iht]
    unfold evalDNF
    have hmap : ((toDNF s).append (toDNF t)).map (fun C => foldMin (C.map (evalLin env))) =
        ((toDNF s).map (fun C => foldMin (C.map (evalLin env)))).append
        ((toDNF t).map (fun C => foldMin (C.map (evalLin env)))) := by
      simp [NEList.map, NEList.append, NEList.toList]
    rw [hmap, foldMax_append]
  | meet s t ihs iht =>
    simp only [toDNF, evalPure]
    rw [← ihs, ← iht]
    unfold evalDNF
    rw [min_foldMax]
    exact foldMax_product_map NEList.append (fun C => foldMin (C.map (evalLin env)))
      (fun C => foldMin (C.map (evalLin env))) (fun C => foldMin (C.map (evalLin env))) min
      (fun C1 C2 => by
        have hmap : (C1.append C2).map (evalLin env) = (C1.map (evalLin env)).append (C2.map (evalLin env)) := by
          simp [NEList.map, NEList.append, NEList.toList]
        rw [hmap, foldMin_append])
      (toDNF s) (toDNF t)
  | mul s t ihs iht =>
    simp only [toDNF, evalPure]
    rw [← ihs, ← iht]
    unfold evalDNF
    rw [foldMax_add hmono]
    exact foldMax_product_map (NEList.product (· ++ ·)) (fun C => foldMin (C.map (evalLin env)))
      (fun C => foldMin (C.map (evalLin env))) (fun C => foldMin (C.map (evalLin env))) (· + ·)
      (fun C1 C2 => by
        rw [foldMin_add hmono]
        exact foldMin_product_map (· ++ ·) (evalLin env) (evalLin env) (evalLin env) (· + ·)
          (evalLin_append env) C1 C2)
      (toDNF s) (toDNF t)

lemma evalCNF_toCNF {α : Type*} [AddCommMonoid α] [LinearOrder α]
    (hmono : ∀ {a b c d : α}, a ≤ b → c ≤ d → a + c ≤ b + d)
    (env : ℕ → α) (pt : PureTerm) :
    evalCNF env (toCNF pt) = evalPure env pt := by
  induction pt with
  | var i => simp [evalCNF, toCNF, NEList.single, NEList.map, foldMax, foldMin, evalLin, evalPure]
  | one => simp [evalCNF, toCNF, NEList.single, NEList.map, foldMax, foldMin, evalLin, evalPure]
  | meet s t ihs iht =>
    simp only [toCNF, evalPure]
    rw [← ihs, ← iht]
    unfold evalCNF
    have hmap : ((toCNF s).append (toCNF t)).map (fun D => foldMax (D.map (evalLin env))) =
        ((toCNF s).map (fun D => foldMax (D.map (evalLin env)))).append
        ((toCNF t).map (fun D => foldMax (D.map (evalLin env)))) := by
      simp [NEList.map, NEList.append, NEList.toList]
    rw [hmap, foldMin_append]
  | join s t ihs iht =>
    simp only [toCNF, evalPure]
    rw [← ihs, ← iht]
    unfold evalCNF
    rw [max_foldMin]
    exact foldMin_product_map NEList.append (fun D => foldMax (D.map (evalLin env)))
      (fun D => foldMax (D.map (evalLin env))) (fun D => foldMax (D.map (evalLin env))) max
      (fun D1 D2 => by
        have hmap : (D1.append D2).map (evalLin env) = (D1.map (evalLin env)).append (D2.map (evalLin env)) := by
          simp [NEList.map, NEList.append, NEList.toList]
        rw [hmap, foldMax_append])
      (toCNF s) (toCNF t)
  | mul s t ihs iht =>
    simp only [toCNF, evalPure]
    rw [← ihs, ← iht]
    unfold evalCNF
    rw [foldMin_add hmono]
    exact foldMin_product_map (NEList.product (· ++ ·)) (fun D => foldMax (D.map (evalLin env)))
      (fun D => foldMax (D.map (evalLin env))) (fun D => foldMax (D.map (evalLin env))) (· + ·)
      (fun D1 D2 => by
        rw [foldMax_add hmono]
        exact foldMax_product_map (· ++ ·) (evalLin env) (evalLin env) (evalLin env) (· + ·)
          (evalLin_append env) D1 D2)
      (toCNF s) (toCNF t)

lemma toDNF_vars_subset (pt : PureTerm) :
    ∀ C ∈ (toDNF pt).toList, ∀ l ∈ C.toList, ∀ i ∈ l, i ∈ pureVars pt := by
  induction pt with
  | var j =>
    intro C hC l hl i hi
    simp only [toDNF, NEList.single, NEList.toList, List.mem_singleton] at hC
    subst hC
    simp only [NEList.toList, List.mem_singleton] at hl
    subst hl
    simp only [List.mem_singleton] at hi
    subst hi
    exact Finset.mem_singleton_self i
  | one =>
    intro C hC l hl i hi
    simp only [toDNF, NEList.single, NEList.toList, List.mem_singleton] at hC
    subst hC
    simp only [NEList.toList, List.mem_singleton] at hl
    subst hl
    simp at hi
  | join s t ihs iht =>
    intro C hC l hl i hi
    rcases NEList.mem_append.mp hC with h1 | h2
    · exact Finset.mem_union_left _ (ihs C h1 l hl i hi)
    · exact Finset.mem_union_right _ (iht C h2 l hl i hi)
  | meet s t ihs iht =>
    intro C hC l hl i hi
    rcases NEList.mem_product.mp hC with ⟨C1, hC1, C2, hC2, rfl⟩
    rcases NEList.mem_append.mp hl with h1 | h2
    · exact Finset.mem_union_left _ (ihs C1 hC1 l h1 i hi)
    · exact Finset.mem_union_right _ (iht C2 hC2 l h2 i hi)
  | mul s t ihs iht =>
    intro C hC l hl i hi
    rcases NEList.mem_product.mp hC with ⟨C1, hC1, C2, hC2, rfl⟩
    rcases NEList.mem_product.mp hl with ⟨l1, hl1, l2, hl2, rfl⟩
    rcases List.mem_append.mp hi with h1 | h2
    · exact Finset.mem_union_left _ (ihs C1 hC1 l1 hl1 i h1)
    · exact Finset.mem_union_right _ (iht C2 hC2 l2 hl2 i h2)

lemma toCNF_vars_subset (pt : PureTerm) :
    ∀ D ∈ (toCNF pt).toList, ∀ l ∈ D.toList, ∀ i ∈ l, i ∈ pureVars pt := by
  induction pt with
  | var j =>
    intro D hD l hl i hi
    simp only [toCNF, NEList.single, NEList.toList, List.mem_singleton] at hD
    subst hD
    simp only [NEList.toList, List.mem_singleton] at hl
    subst hl
    simp only [List.mem_singleton] at hi
    subst hi
    exact Finset.mem_singleton_self i
  | one =>
    intro D hD l hl i hi
    simp only [toCNF, NEList.single, NEList.toList, List.mem_singleton] at hD
    subst hD
    simp only [NEList.toList, List.mem_singleton] at hl
    subst hl
    simp at hi
  | meet s t ihs iht =>
    intro D hD l hl i hi
    rcases NEList.mem_append.mp hD with h1 | h2
    · exact Finset.mem_union_left _ (ihs D h1 l hl i hi)
    · exact Finset.mem_union_right _ (iht D h2 l hl i hi)
  | join s t ihs iht =>
    intro D hD l hl i hi
    rcases NEList.mem_product.mp hD with ⟨D1, hD1, D2, hD2, rfl⟩
    rcases NEList.mem_append.mp hl with h1 | h2
    · exact Finset.mem_union_left _ (ihs D1 hD1 l h1 i hi)
    · exact Finset.mem_union_right _ (iht D2 hD2 l h2 i hi)
  | mul s t ihs iht =>
    intro D hD l hl i hi
    rcases NEList.mem_product.mp hD with ⟨D1, hD1, D2, hD2, rfl⟩
    rcases NEList.mem_product.mp hl with ⟨l1, hl1, l2, hl2, rfl⟩
    rcases List.mem_append.mp hi with h1 | h2
    · exact Finset.mem_union_left _ (ihs D1 hD1 l1 hl1 i h1)
    · exact Finset.mem_union_right _ (iht D2 hD2 l2 hl2 i h2)

lemma evalLin_eq_sum_vec {α : Type*} [AddCommMonoid α] {V : Finset ℕ}
    (eV : Fin V.card ≃ V) (env : ℕ → α) (l : List ℕ) (hl : ∀ i ∈ l, i ∈ V) :
    evalLin env l = ∑ r : Fin V.card, (l.count (eV r).val) • env (eV r).val := by
  induction l with
  | nil => simp [evalLin]
  | cons a t ih =>
    have ha : a ∈ V := hl a List.mem_cons_self
    have ht : ∀ i ∈ t, i ∈ V := fun i hi => hl i (List.mem_cons_of_mem a hi)
    simp only [evalLin, List.map_cons, List.sum_cons]
    change env a + evalLin env t = _
    rw [ih ht]
    let r0 : Fin V.card := eV.symm ⟨a, ha⟩
    have hr0_val : (eV r0).val = a := by simp [r0]
    have hsplit : ∀ r : Fin V.card,
        ((a :: t).count (eV r).val) • env (eV r).val =
        (if r = r0 then env (eV r).val else 0) + (t.count (eV r).val) • env (eV r).val := by
      intro r
      by_cases hr : r = r0
      · subst hr
        rw [hr0_val, List.count_cons_self, add_nsmul, one_nsmul, add_comm]
        simp
      · have hne : a ≠ (eV r).val := by
          intro heq
          apply hr
          apply eV.injective
          ext
          exact heq.symm.trans hr0_val.symm
        rw [List.count_cons_of_ne hne]
        simp [hr]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    congr 1
    simp [hr0_val]

theorem pureTerm_le_in_M_of_nat (m : ℕ) (V : Finset ℕ) (hV : V.card < 3 * (2 * m + 3))
    (pt1 pt2 : PureTerm) (h1 : pureVars pt1 ⊆ V) (h2 : pureVars pt2 ⊆ V)
    (hnat : ∀ x : ℕ → ℕ, evalPure x pt1 ≤ evalPure x pt2) :
    ∀ y : ℕ → M m, evalPure y pt1 ≤ evalPure y pt2 := by
  classical
  intro y
  have hmonoM : ∀ {a b c d : M m}, a ≤ b → c ≤ d → a + c ≤ b + d := fun h1 h2 => mAdd_le_mAdd h1 h2
  have hmonoN : ∀ {a b c d : ℕ}, a ≤ b → c ≤ d → a + c ≤ b + d := fun h1 h2 => Nat.add_le_add h1 h2
  rw [← evalDNF_toDNF hmonoM y pt1, ← evalCNF_toCNF hmonoM y pt2]
  unfold evalDNF evalCNF
  rw [foldMax_le_iff]
  intro c1 hc1
  rcases NEList.mem_map.mp hc1 with ⟨S, hS, rfl⟩
  rw [le_foldMin_iff]
  intro c2 hc2
  rcases NEList.mem_map.mp hc2 with ⟨T, hT, rfl⟩
  -- Build Fin V.card equivalence and convert S, T to List (Fin V.card -> ℕ)
  let eV : Fin V.card ≃ V := (Fintype.equivFinOfCardEq (Fintype.card_coe V)).symm
  let toVec : List ℕ → (Fin V.card → ℕ) := fun l r => l.count (eV r).val
  let Svec : List (Fin V.card → ℕ) := S.toList.map toVec
  let Tvec : List (Fin V.card → ℕ) := T.toList.map toVec
  have hvalid : ∀ x : Fin V.card → ℕ, ∃ s ∈ Svec, ∃ t ∈ Tvec,
      (∑ r : Fin V.card, s r * x r) ≤ (∑ r : Fin V.card, t r * x r) := by
    intro x
    let x' : ℕ → ℕ := fun i => if hi : i ∈ V then x (eV.symm ⟨i, hi⟩) else 0
    have hleN : evalDNF x' (toDNF pt1) ≤ evalCNF x' (toCNF pt2) := by
      rw [evalDNF_toDNF hmonoN, evalCNF_toCNF hmonoN]
      exact hnat x'
    have hST : foldMin (S.map (evalLin x')) ≤ foldMax (T.map (evalLin x')) := by
      have h1' : foldMin (S.map (evalLin x')) ≤ evalDNF x' (toDNF pt1) :=
        le_foldMax _ (NEList.mem_map.mpr ⟨S, hS, rfl⟩)
      have h2' : evalCNF x' (toCNF pt2) ≤ foldMax (T.map (evalLin x')) :=
        foldMin_le _ (NEList.mem_map.mpr ⟨T, hT, rfl⟩)
      exact le_trans h1' (le_trans hleN h2')
    rcases (foldMin_le_iff _ _).mp hST with ⟨a, ha, hle_a⟩
    rcases NEList.mem_map.mp ha with ⟨l1, hl1, rfl⟩
    rcases (le_foldMax_iff _ _).mp hle_a with ⟨b, hb, hle_ab⟩
    rcases NEList.mem_map.mp hb with ⟨l2, hl2, rfl⟩
    refine ⟨toVec l1, List.mem_map.mpr ⟨l1, hl1, rfl⟩, toVec l2, List.mem_map.mpr ⟨l2, hl2, rfl⟩, ?_⟩
    have hl1_sub : ∀ i ∈ l1, i ∈ V := fun i hi => h1 (toDNF_vars_subset pt1 S hS l1 hl1 i hi)
    have hl2_sub : ∀ i ∈ l2, i ∈ V := fun i hi => h2 (toCNF_vars_subset pt2 T hT l2 hl2 i hi)
    have hx'_ev : ∀ r : Fin V.card, x' (eV r).val = x r := by
      intro r; simp [x', (eV r).property]
    have he1 : evalLin x' l1 = ∑ r : Fin V.card, toVec l1 r * x r := by
      rw [evalLin_eq_sum_vec eV x' l1 hl1_sub]
      apply Finset.sum_congr rfl
      intro r _; simp [toVec, hx'_ev r]
    have he2 : evalLin x' l2 = ∑ r : Fin V.card, toVec l2 r * x r := by
      rw [evalLin_eq_sum_vec eV x' l2 hl2_sub]
      apply Finset.sum_congr rfl
      intro r _; simp [toVec, hx'_ev r]
    rwa [he1, he2] at hle_ab
  obtain ⟨a, b, hW, hW_pos, hineq⟩ := farkas_nat Svec Tvec hvalid
  let envFin : Fin V.card → M m := fun r => y (eV r).val
  obtain ⟨i, j, hleM⟩ := farkas_holds_in_M hV Svec Tvec a b hW hW_pos hineq envFin
  have hi_lt : i.val < S.toList.length := by simpa [Svec] using i.isLt
  have hj_lt : j.val < T.toList.length := by simpa [Tvec] using j.isLt
  let l1 := S.toList.get ⟨i.val, hi_lt⟩
  let l2 := T.toList.get ⟨j.val, hj_lt⟩
  have hl1_mem : l1 ∈ S.toList := List.get_mem _ _
  have hl2_mem : l2 ∈ T.toList := List.get_mem _ _
  have hSget : Svec.get i = toVec l1 := by
    simp [Svec, l1, List.get_eq_getElem]
  have hTget : Tvec.get j = toVec l2 := by
    simp [Tvec, l2, List.get_eq_getElem]
  rw [hSget, hTget] at hleM
  have hl1_sub : ∀ k ∈ l1, k ∈ V := fun k hk => h1 (toDNF_vars_subset pt1 S hS l1 hl1_mem k hk)
  have hl2_sub : ∀ k ∈ l2, k ∈ V := fun k hk => h2 (toCNF_vars_subset pt2 T hT l2 hl2_mem k hk)
  have he1 : evalLinM envFin (toVec l1) = evalLin y l1 :=
    (evalLin_eq_sum_vec eV y l1 hl1_sub).symm
  have he2 : evalLinM envFin (toVec l2) = evalLin y l2 :=
    (evalLin_eq_sum_vec eV y l2 hl2_sub).symm
  rw [he1, he2] at hleM
  have h1' : foldMin (S.map (evalLin y)) ≤ evalLin y l1 :=
    foldMin_le _ (NEList.mem_map.mpr ⟨l1, hl1_mem, rfl⟩)
  have h2' : evalLin y l2 ≤ foldMax (T.map (evalLin y)) :=
    le_foldMax _ (NEList.mem_map.mpr ⟨l2, hl2_mem, rfl⟩)
  exact le_trans h1' (le_trans hleM h2')

theorem satisfies_A_of_valAlg (m : ℕ) (V : Finset ℕ) (hV : V.card < 3 * (2 * m + 3))
    (e : Term × Term) (h1 : termVars e.1 ⊆ V) (h2 : termVars e.2 ⊆ V)
    (hval : Satisfies valAlg e) :
    Satisfies (A m) e := by
  classical
  intro envM
  unfold A
  rw [eval_withTopAlg_eq_elimTop envM e.1, eval_withTopAlg_eq_elimTop envM e.2]
  let Z : ℕ → Prop := fun i => envM i = ⊤
  let envN0 : ℕ → WithTop ℕ := fun i => if Z i then ⊤ else ((0 : ℕ) : WithTop ℕ)
  have hZ_eq : (fun i => envN0 i = ⊤) = Z := by
    ext i
    simp only [envN0]
    split_ifs with hZ
    · simp [hZ]
    · simp [hZ]
  have hval0 := hval envN0
  rw [valAlg_eq_withTopAlg, eval_withTopAlg_eq_elimTop, eval_withTopAlg_eq_elimTop, hZ_eq] at hval0
  cases he1 : elimTop Z e.1 with
  | none =>
    rw [he1] at hval0
    cases he2 : elimTop Z e.2 with
    | none => rfl
    | some pt2 =>
      rw [he2] at hval0
      exact False.elim (WithTop.top_ne_coe hval0)
  | some pt1 =>
    rw [he1] at hval0
    cases he2 : elimTop Z e.2 with
    | none =>
      rw [he2] at hval0
      exact False.elim (WithTop.coe_ne_top hval0)
    | some pt2 =>
      have ⟨hsub1, hnZ1⟩ := pureVars_elimTop e.1 pt1 he1
      have ⟨hsub2, hnZ2⟩ := pureVars_elimTop e.2 pt2 he2
      have hnat_eq : ∀ x : ℕ → ℕ, evalPure x pt1 = evalPure x pt2 := by
        intro x
        let envN : ℕ → WithTop ℕ := fun i => if Z i then ⊤ else ((x i : ℕ) : WithTop ℕ)
        have hZ_eq' : (fun i => envN i = ⊤) = Z := by
          ext i
          simp only [envN]
          split_ifs with hZ <;> simp [hZ]
        have hvalx := hval envN
        rw [valAlg_eq_withTopAlg, eval_withTopAlg_eq_elimTop, eval_withTopAlg_eq_elimTop,
            hZ_eq', he1, he2] at hvalx
        have hcoe : evalPure (finPart envN) pt1 = evalPure (finPart envN) pt2 :=
          WithTop.coe_injective hvalx
        have hc1 : evalPure (finPart envN) pt1 = evalPure x pt1 := by
          apply evalPure_congr
          intro i hi
          simp [finPart, envN, hnZ1 i hi]
        have hc2 : evalPure (finPart envN) pt2 = evalPure x pt2 := by
          apply evalPure_congr
          intro i hi
          simp [finPart, envN, hnZ2 i hi]
        rw [hc1, hc2] at hcoe
        exact hcoe
      dsimp only
      congr 1
      apply le_antisymm
      · exact pureTerm_le_in_M_of_nat m V hV pt1 pt2
          (Finset.Subset.trans hsub1 h1) (Finset.Subset.trans hsub2 h2)
          (fun x => (hnat_eq x).le) (finPart envM)
      · exact pureTerm_le_in_M_of_nat m V hV pt2 pt1
          (Finset.Subset.trans hsub2 h2) (Finset.Subset.trans hsub1 h1)
          (fun x => (hnat_eq x).symm.le) (finPart envM)

/-! #### 4.3. Separating Identity `sepId m`: Valid in `natAlg`, Fails in `A m` -/

def varIdx {m : ℕ} (c : Fin 3) (i : ZMod (2 * m + 3)) : ℕ :=
  c.val * (2 * m + 3) + i.val

def termL (m : ℕ) (i : ZMod (2 * m + 3)) : Term :=
  Term.mul (Term.mul (Term.var (varIdx 0 i)) (Term.var (varIdx 1 i))) (Term.var (varIdx 2 i))

def termR (m : ℕ) (i : ZMod (2 * m + 3)) : Term :=
  Term.mul (Term.mul (Term.var (varIdx 0 i)) (Term.var (varIdx 1 (i + 1)))) (Term.var (varIdx 2 (i + 2)))

def foldGcd : List Term → Term
  | [] => Term.zero
  | [t] => t
  | t :: ts => Term.gcd t (foldGcd ts)

def foldLcm : List Term → Term
  | [] => Term.one
  | [t] => t
  | t :: ts => Term.lcm t (foldLcm ts)

def lhsGcd (m : ℕ) : Term :=
  foldGcd ((List.finRange (2 * m + 3)).map fun j => termL m (j.val : ZMod (2 * m + 3)))

def rhsLcm (m : ℕ) : Term :=
  foldLcm ((List.finRange (2 * m + 3)).map fun j => termR m (j.val : ZMod (2 * m + 3)))

def sepId (m : ℕ) : Term × Term :=
  (Term.lcm (lhsGcd m) (rhsLcm m), rhsLcm m)

lemma foldGcd_dvd_mem (env : ℕ → ℕ) (ts : List Term) :
    ∀ t ∈ ts, eval natAlg env (foldGcd ts) ∣ eval natAlg env t := by
  induction ts with
  | nil => intro t ht; simp at ht
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro t ht
      simp only [List.mem_singleton] at ht
      subst ht
      exact dvd_rfl
    | cons b rest' =>
      intro t ht
      simp only [foldGcd, eval, natAlg]
      rcases List.mem_cons.mp ht with rfl | hmem
      · exact Nat.gcd_dvd_left _ _
      · exact dvd_trans (Nat.gcd_dvd_right _ _) (ih t hmem)

lemma mem_dvd_foldLcm (env : ℕ → ℕ) (ts : List Term) :
    ∀ t ∈ ts, eval natAlg env t ∣ eval natAlg env (foldLcm ts) := by
  induction ts with
  | nil => intro t ht; simp at ht
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro t ht
      simp only [List.mem_singleton] at ht
      subst ht
      exact dvd_rfl
    | cons b rest' =>
      intro t ht
      simp only [foldLcm, eval, natAlg]
      rcases List.mem_cons.mp ht with rfl | hmem
      · exact Nat.dvd_lcm_left _ _
      · exact dvd_trans (ih t hmem) (Nat.dvd_lcm_right _ _)

theorem sepId_satisfies_natAlg (m : ℕ) : Satisfies natAlg (sepId m) := by
  intro env
  simp only [sepId, eval, natAlg]
  let G : ℕ := eval natAlg env (lhsGcd m)
  let L : ℕ := eval natAlg env (rhsLcm m)
  have hG_dvd : ∀ i : ZMod (2 * m + 3), G ∣ eval natAlg env (termL m i) := by
    intro i
    have hmem : termL m i ∈ (List.finRange (2 * m + 3)).map (fun j => termL m (j.val : ZMod (2 * m + 3))) := by
      refine List.mem_map.mpr ⟨⟨i.val, ZMod.val_lt i⟩, List.mem_finRange _, ?_⟩
      simp
    exact foldGcd_dvd_mem env _ _ hmem
  have hL_dvd : ∀ i : ZMod (2 * m + 3), eval natAlg env (termR m i) ∣ L := by
    intro i
    have hmem : termR m i ∈ (List.finRange (2 * m + 3)).map (fun j => termR m (j.val : ZMod (2 * m + 3))) := by
      refine List.mem_map.mpr ⟨⟨i.val, ZMod.val_lt i⟩, List.mem_finRange _, ?_⟩
      simp
    exact mem_dvd_foldLcm env _ _ hmem
  have hpowG : G ^ (2 * m + 3) ∣ ∏ i : ZMod (2 * m + 3), eval natAlg env (termL m i) := by
    have hcard : (Finset.univ : Finset (ZMod (2 * m + 3))).card = 2 * m + 3 := by
      simp [ZMod.card]
    have h1 : ∏ _i : ZMod (2 * m + 3), G = G ^ (2 * m + 3) := by
      rw [Finset.prod_const, hcard]
    rw [← h1]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => hG_dvd i
  have hpowL : (∏ i : ZMod (2 * m + 3), eval natAlg env (termR m i)) ∣ L ^ (2 * m + 3) := by
    have hcard : (Finset.univ : Finset (ZMod (2 * m + 3))).card = 2 * m + 3 := by
      simp [ZMod.card]
    have h1 : ∏ _i : ZMod (2 * m + 3), L = L ^ (2 * m + 3) := by
      rw [Finset.prod_const, hcard]
    rw [← h1]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => hL_dvd i
  have hprod_eq :
      (∏ i : ZMod (2 * m + 3), eval natAlg env (termL m i)) =
      (∏ i : ZMod (2 * m + 3), eval natAlg env (termR m i)) := by
    simp only [termL, termR, eval, natAlg, Finset.prod_mul_distrib]
    have hshift1 : (∏ i : ZMod (2 * m + 3), env (varIdx 1 (i + 1))) =
        ∏ i : ZMod (2 * m + 3), env (varIdx 1 i) :=
      Equiv.prod_comp (Equiv.addRight (1 : ZMod (2 * m + 3))) (fun i => env (varIdx 1 i))
    have hshift2 : (∏ i : ZMod (2 * m + 3), env (varIdx 2 (i + 2))) =
        ∏ i : ZMod (2 * m + 3), env (varIdx 2 i) :=
      Equiv.prod_comp (Equiv.addRight (2 : ZMod (2 * m + 3))) (fun i => env (varIdx 2 i))
    rw [hshift1, hshift2]
  have hpow_dvd : G ^ (2 * m + 3) ∣ L ^ (2 * m + 3) :=
    dvd_trans hpowG (hprod_eq ▸ hpowL)
  have hGL : G ∣ L := (Nat.pow_dvd_pow_iff (by omega : 2 * m + 3 ≠ 0)).mp hpow_dvd
  exact Nat.dvd_antisymm (Nat.lcm_dvd hGL dvd_rfl) (Nat.dvd_lcm_right G L)

noncomputable def badEnv (m : ℕ) (k : ℕ) : WithTop (M m) :=
  if h : k < 3 * (2 * m + 3) then
    ((M.g1 (⟨k / (2 * m + 3), Nat.div_lt_of_lt_mul (by linarith)⟩,
      ((k % (2 * m + 3) : ℕ) : ZMod (2 * m + 3))) : M m) : WithTop (M m))
  else ⊤

lemma badEnv_varIdx (m : ℕ) (c : Fin 3) (i : ZMod (2 * m + 3)) :
    badEnv m (varIdx c i) = ((M.g1 (c, i) : M m) : WithTop (M m)) := by
  have hi : i.val < 2 * m + 3 := ZMod.val_lt i
  have hc : c.val < 3 := c.isLt
  have hlt : varIdx c i < 3 * (2 * m + 3) := by dsimp [varIdx]; nlinarith
  simp only [badEnv, dif_pos hlt]
  congr 1
  congr 1
  apply Prod.ext
  · ext
    dsimp [varIdx]
    have hdiv : (c.val * (2 * m + 3) + i.val) / (2 * m + 3) = c.val := by
      rw [mul_comm c.val (2 * m + 3), Nat.mul_add_div (by omega : 0 < 2 * m + 3), Nat.div_eq_of_lt hi, add_zero]
    exact hdiv
  · dsimp [varIdx]
    have hmod : (c.val * (2 * m + 3) + i.val) % (2 * m + 3) = i.val := by
      rw [mul_comm c.val (2 * m + 3), Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
    rw [hmod, ZMod.natCast_zmod_val]

lemma foldGcd_eval_const {α : Type} [AddCommMonoid α] [LinearOrder α]
    (env : ℕ → WithTop α) (ts : List Term) (v : WithTop α)
    (hne : ts ≠ []) (hall : ∀ t ∈ ts, eval (withTopAlg α) env t = v) :
    eval (withTopAlg α) env (foldGcd ts) = v := by
  induction ts with
  | nil => exact False.elim (hne rfl)
  | cons a rest ih =>
    cases rest with
    | nil => exact hall a List.mem_cons_self
    | cons b rest' =>
      simp only [foldGcd, eval, withTopAlg_gcd]
      rw [hall a List.mem_cons_self, ih (by simp) (fun t ht => hall t (List.mem_cons_of_mem a ht)),
          min_self]

lemma foldLcm_eval_const {α : Type} [AddCommMonoid α] [LinearOrder α]
    (env : ℕ → WithTop α) (ts : List Term) (v : WithTop α)
    (hne : ts ≠ []) (hall : ∀ t ∈ ts, eval (withTopAlg α) env t = v) :
    eval (withTopAlg α) env (foldLcm ts) = v := by
  induction ts with
  | nil => exact False.elim (hne rfl)
  | cons a rest ih =>
    cases rest with
    | nil => exact hall a List.mem_cons_self
    | cons b rest' =>
      simp only [foldLcm, eval, withTopAlg_lcm]
      rw [hall a List.mem_cons_self, ih (by simp) (fun t ht => hall t (List.mem_cons_of_mem a ht)),
          max_self]

theorem sepId_not_satisfies_A (m : ℕ) : ¬ Satisfies (A m) (sepId m) := by
  intro hsat
  have h := hsat (badEnv m)
  simp only [sepId, A, eval, withTopAlg_lcm] at h
  have hlhs : eval (withTopAlg (M m)) (badEnv m) (lhsGcd m) =
      ((M.g3 (targetS m) 2 : M m) : WithTop (M m)) := by
    apply foldGcd_eval_const
    · intro h0; have := congrArg List.length h0; simp at this
    · intro t ht
      rcases List.mem_map.mp ht with ⟨j, _, rfl⟩
      simp only [termL, eval, withTopAlg_mul, badEnv_varIdx]
      rw [← WithTop.coe_add, ← WithTop.coe_add]
      congr 1
      exact g1_triple_tag_of_isL ⟨(j.val : ZMod (2 * m + 3)), rfl⟩
  have hrhs : eval (withTopAlg (M m)) (badEnv m) (rhsLcm m) =
      ((M.g3 (targetS m) 0 : M m) : WithTop (M m)) := by
    apply foldLcm_eval_const
    · intro h0; have := congrArg List.length h0; simp at this
    · intro t ht
      rcases List.mem_map.mp ht with ⟨j, _, rfl⟩
      simp only [termR, eval, withTopAlg_mul, badEnv_varIdx]
      rw [← WithTop.coe_add, ← WithTop.coe_add]
      congr 1
      exact g1_triple_tag_of_isR ⟨(j.val : ZMod (2 * m + 3)), rfl⟩
  rw [hlhs, hrhs] at h
  have hlt : ((M.g3 (targetS m) 0 : M m) : WithTop (M m)) < ((M.g3 (targetS m) 2 : M m) : WithTop (M m)) :=
    WithTop.coe_lt_coe.mpr (Or.inr (Or.inr ⟨rfl, rfl, (by decide : (0 : Fin 3) < 2)⟩))
  rw [max_eq_left hlt.le] at h
  exact hlt.ne' h

end MSE1855226

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_1855226.main) := by
  rintro ⟨E, hE_nat, hE_imp⟩
  let V : Finset ℕ := E.biUnion fun e => MSE1855226.termVars e.1 ∪ MSE1855226.termVars e.2
  let m : ℕ := V.card
  have hcard : V.card < 3 * (2 * m + 3) := by dsimp [m]; omega
  have hE_A : ∀ e ∈ E, OMA.S_mse_1855226.Satisfies (MSE1855226.A m) e := by
    intro e he
    have hval := MSE1855226.valAlg_satisfies_of_natAlg e (hE_nat e he)
    have hsubE : MSE1855226.termVars e.1 ∪ MSE1855226.termVars e.2 ⊆ V :=
      Finset.subset_biUnion_of_mem (fun e' : OMA.S_mse_1855226.Term × OMA.S_mse_1855226.Term =>
        MSE1855226.termVars e'.1 ∪ MSE1855226.termVars e'.2) he
    have hsub1 : MSE1855226.termVars e.1 ⊆ V :=
      Finset.Subset.trans Finset.subset_union_left hsubE
    have hsub2 : MSE1855226.termVars e.2 ⊆ V :=
      Finset.Subset.trans Finset.subset_union_right hsubE
    exact MSE1855226.satisfies_A_of_valAlg m V hcard e hsub1 hsub2 hval
  have hsep := hE_imp (WithTop (MSE1855226.M m)) (MSE1855226.A m) hE_A
    (MSE1855226.sepId m) (MSE1855226.sepId_satisfies_natAlg m)
  exact MSE1855226.sepId_not_satisfies_A m hsep
