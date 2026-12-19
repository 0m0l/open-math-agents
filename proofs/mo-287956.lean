import OMAStatements.S_mo_287956
import Mathlib

namespace OMA.H287956
open OMA.S_mo_287956 Matrix Filter Topology

variable {n : ℕ}

lemma outer_mulVec (v w : Vec n) : outer v *ᵥ w = (v ⬝ᵥ w) • v := by
  unfold outer; rw [vecMulVec_mulVec]; simp

lemma outer_isSymm (v : Vec n) : (outer v).IsSymm := by
  unfold outer IsSymm; rw [transpose_vecMulVec]

lemma sandwich {C : Mat n} (hC : C.IsSymm) (s : Vec n) : C * outer s * C = outer (C *ᵥ s) := by
  unfold outer
  rw [mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, hC.eq]

lemma outer_smul (c : ℝ) (v : Vec n) : outer (c • v) = c ^ 2 • outer v := by
  unfold outer; ext i j; simp [vecMulVec_apply]; ring

lemma outer_zero : outer (0 : Vec n) = 0 := by
  unfold outer; ext i j; simp [vecMulVec_apply]

lemma outer_sandwich (a s : Vec n) : outer a * outer s * outer a = (a ⬝ᵥ s) ^ 2 • outer a := by
  rw [sandwich (outer_isSymm a), outer_mulVec, outer_smul]

lemma quad_outer (v x : Vec n) : x ⬝ᵥ (outer v *ᵥ x) = (v ⬝ᵥ x) ^ 2 := by
  rw [outer_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm]; ring

lemma solv_fwd {a s : Vec n} {C : Mat n} (h : Solvent a s C) :
    C = -outer a - outer (C *ᵥ s) ∧
      (1 + (C *ᵥ s) ⬝ᵥ s) • (C *ᵥ s) = -(a ⬝ᵥ s) • a := by
  obtain ⟨hsym, heq⟩ := h
  rw [sandwich hsym] at heq
  have hC : C = -outer a - outer (C *ᵥ s) := by
    rw [← sub_eq_zero]; rw [← heq]; abel
  refine ⟨hC, ?_⟩
  have hu : C *ᵥ s = -(a ⬝ᵥ s) • a - ((C *ᵥ s) ⬝ᵥ s) • (C *ᵥ s) := by
    conv_lhs => rw [hC]
    rw [sub_mulVec, neg_mulVec, outer_mulVec, outer_mulVec, neg_smul]
  rw [add_smul, one_smul]
  exact eq_sub_iff_add_eq.1 hu

lemma part1 (a s : Vec n) (C : Mat n) : (Solvent a s C ∧ C.PosSemidef) ↔ a = 0 ∧ C = 0 := by
  constructor
  · rintro ⟨hS, hpsd⟩
    obtain ⟨hC, -⟩ := solv_fwd hS
    have hq : ∀ v : Vec n, v ⬝ᵥ (C *ᵥ v) = -((a ⬝ᵥ v) ^ 2) - ((C *ᵥ s) ⬝ᵥ v) ^ 2 := by
      intro v
      conv_lhs => rw [hC]
      rw [sub_mulVec, neg_mulVec, dotProduct_sub, dotProduct_neg, quad_outer, quad_outer]
    have hnn : ∀ v : Vec n, 0 ≤ v ⬝ᵥ (C *ᵥ v) := fun v => by
      simpa using hpsd.dotProduct_mulVec_nonneg v
    have ha : a = 0 := by
      have h1 := hnn a
      rw [hq a] at h1
      have h2 : a ⬝ᵥ a = 0 := by nlinarith [sq_nonneg (a ⬝ᵥ a), sq_nonneg ((C *ᵥ s) ⬝ᵥ a)]
      exact dotProduct_self_eq_zero.1 h2
    have hu : C *ᵥ s = 0 := by
      have h1 := hnn (C *ᵥ s)
      rw [hq] at h1
      have h2 : (C *ᵥ s) ⬝ᵥ (C *ᵥ s) = 0 := by
        nlinarith [sq_nonneg (a ⬝ᵥ (C *ᵥ s)), sq_nonneg ((C *ᵥ s) ⬝ᵥ (C *ᵥ s))]
      exact dotProduct_self_eq_zero.1 h2
    refine ⟨ha, ?_⟩
    rw [hC, hu, ha, outer_zero]; simp
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨isSymm_zero, by simp [outer_zero]⟩, PosSemidef.zero⟩

lemma sqrt_sq' {q : ℝ} (hq : 4 * q ≤ 1) : Real.sqrt (1 - 4 * q) ^ 2 = 1 - 4 * q :=
  Real.sq_sqrt (by linarith)

lemma root_iff {q : ℝ} (hq : 4 * q ≤ 1) (z : ℝ) : z ^ 2 - z + q = 0 ↔ z = low q ∨ z = high q := by
  have e : z ^ 2 - z + q = (z - low q) * (z - high q) := by
    unfold low high; have h := sqrt_sq' hq; linear_combination (1 / 4 : ℝ) * h
  rw [e, mul_eq_zero, sub_eq_zero, sub_eq_zero]

lemma part2 (a s : Vec n) (C : Mat n) (hb : a ⬝ᵥ s ≠ 0) :
    Solvent a s C ↔ 4 * (a ⬝ᵥ s) ^ 2 ≤ 1 ∧
      (C = (-(low ((a ⬝ᵥ s) ^ 2) / (a ⬝ᵥ s) ^ 2)) • outer a ∨
        C = (-(high ((a ⬝ᵥ s) ^ 2) / (a ⬝ᵥ s) ^ 2)) • outer a) := by
  set b := a ⬝ᵥ s with hbdef
  have hq0 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  constructor
  · intro h
    obtain ⟨hC, hu⟩ := solv_fwd h
    set u := C *ᵥ s with hudef
    have h1 : 1 + u ⬝ᵥ s ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hu
      have ha : a = 0 := by
        have := hu.symm
        rw [neg_smul, neg_eq_zero, smul_eq_zero] at this
        exact this.resolve_left hb
      apply hb; rw [hbdef, ha, zero_dotProduct]
    obtain ⟨l, hl⟩ : ∃ l : ℝ, l = -b / (1 + u ⬝ᵥ s) := ⟨_, rfl⟩
    have hul : u = l • a := by
      have := congrArg (fun w => (1 + u ⬝ᵥ s)⁻¹ • w) hu
      simp only [smul_smul, inv_mul_cancel₀ h1, one_smul] at this
      rw [this, hl, hbdef]
      congr 1
      ring
    have hus : u ⬝ᵥ s = l * b := by rw [hul, smul_dotProduct, smul_eq_mul]
    have hll : l * (1 + l * b) = -b := by
      rw [← hus, hl]; field_simp
    have hz : (-b * l) ^ 2 - (-b * l) + b ^ 2 = 0 := by linear_combination b * hll
    have hq : 4 * b ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * (-b * l) - 1)]
    refine ⟨hq, ?_⟩
    have hCe : C = (-((-b * l) / b ^ 2)) • outer a := by
      rw [hC, hul, outer_smul]
      have : -((-b * l) / b ^ 2) = -(1 + l ^ 2) := by
        rw [neg_inj, div_eq_iff hq0]
        linear_combination -b * hll
      rw [this]
      module
    rcases (root_iff hq _).1 hz with e | e
    · left; rw [hCe, e]
    · right; rw [hCe, e]
  · rintro ⟨hq, hC⟩
    obtain ⟨z, hz, hCz⟩ : ∃ z, z ^ 2 - z + b ^ 2 = 0 ∧ C = (-(z / b ^ 2)) • outer a := by
      rcases hC with e | e
      · exact ⟨low (b ^ 2), (root_iff hq _).2 (Or.inl rfl), e⟩
      · exact ⟨high (b ^ 2), (root_iff hq _).2 (Or.inr rfl), e⟩
    refine ⟨by rw [hCz]; exact (outer_isSymm a).smul _, ?_⟩
    have e : C * outer s * C + C + outer a =
        ((-(z / b ^ 2)) * ((-(z / b ^ 2)) * b ^ 2) + (-(z / b ^ 2)) + 1) • outer a := by
      rw [hCz, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, outer_sandwich, ← hbdef]
      module
    have hc : (-(z / b ^ 2)) * ((-(z / b ^ 2)) * b ^ 2) + (-(z / b ^ 2)) + 1 = 0 := by
      field_simp
      linear_combination hz
    rw [e, hc, zero_smul]

lemma part3 (a s : Vec n) (C : Mat n) (hb : a ⬝ᵥ s = 0) :
    Solvent a s C ↔ C = -outer a ∨ ∃ v : Vec n, v ⬝ᵥ s = -1 ∧ C = -outer a - outer v := by
  constructor
  · intro h
    obtain ⟨hC, hu⟩ := solv_fwd h
    rw [hb, neg_zero, zero_smul, smul_eq_zero] at hu
    rcases hu with h0 | h0
    · right; exact ⟨C *ᵥ s, by linarith, hC⟩
    · left; rw [hC, h0, outer_zero, sub_zero]
  · rintro (hC | ⟨v, hv, hC⟩)
    · refine ⟨by rw [hC]; exact (outer_isSymm a).neg, ?_⟩
      rw [sandwich (by rw [hC]; exact (outer_isSymm a).neg)]
      have : C *ᵥ s = 0 := by rw [hC, neg_mulVec, outer_mulVec, hb, zero_smul, neg_zero]
      rw [this, outer_zero, hC]; abel
    · have hsym : C.IsSymm := by rw [hC]; exact (outer_isSymm a).neg.sub (outer_isSymm v)
      refine ⟨hsym, ?_⟩
      rw [sandwich hsym]
      have : C *ᵥ s = v := by
        rw [hC, sub_mulVec, neg_mulVec, outer_mulVec, outer_mulVec, hb, hv, zero_smul, neg_zero]
        module
      rw [this, hC]; abel

lemma traj_succ (q x : ℝ) (k : ℕ) : trajectory q x (k + 1) = q + (trajectory q x k) ^ 2 := rfl

lemma low_nonneg {q : ℝ} (h0 : 0 ≤ q) (hq : 4 * q ≤ 1) : 0 ≤ low q := by
  unfold low
  have : Real.sqrt (1 - 4 * q) ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith
  linarith

lemma low_le_high (q : ℝ) : low q ≤ high q := by
  unfold low high; linarith [Real.sqrt_nonneg (1 - 4 * q)]

lemma high_fix {q : ℝ} (hq : 4 * q ≤ 1) : q + high q ^ 2 = high q := by
  have := (root_iff hq (high q)).2 (Or.inr rfl); linarith

lemma low_fix {q : ℝ} (hq : 4 * q ≤ 1) : q + low q ^ 2 = low q := by
  have := (root_iff hq (low q)).2 (Or.inl rfl); linarith

lemma fix_low_high {q L : ℝ} (hq : 4 * q ≤ 1) (h : L = q + L ^ 2) : L = low q ∨ L = high q :=
  (root_iff hq L).1 (by linarith)

lemma fact_eq {q : ℝ} (hq : 4 * q ≤ 1) (y : ℝ) : q + y ^ 2 - y = (y - low q) * (y - high q) := by
  unfold low high; have h2 := sqrt_sq' hq; linear_combination (1 / 4 : ℝ) * h2

lemma traj_to_low {q x : ℝ} (h0 : 0 ≤ q) (hq : 4 * q ≤ 1) (hx : |x| < high q) :
    Tendsto (trajectory q x) atTop (𝓝 (low q)) := by
  have hl0 := low_nonneg h0 hq
  have hlh := low_le_high q
  have hhf := high_fix hq
  have hlf := low_fix hq
  set y1 := trajectory q x 1 with hy1
  have hy1e : y1 = q + x ^ 2 := rfl
  have hx2 : x ^ 2 < high q ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ hx (abs_nonneg x) two_ne_zero
  have hy1h : y1 < high q := by linarith
  have hy10 : 0 ≤ y1 := by rw [hy1e]; positivity
  rw [← tendsto_add_atTop_iff_nat 1]
  set w : ℕ → ℝ := fun k => trajectory q x (k + 1) with hw
  have hw_succ : ∀ k, w (k + 1) = q + (w k) ^ 2 := fun k => rfl
  have hfixL : ∀ L, Tendsto w atTop (𝓝 L) → L = q + L ^ 2 := by
    intro L hL
    have h1 : Tendsto (fun k => w (k + 1)) atTop (𝓝 L) := (tendsto_add_atTop_iff_nat 1).2 hL
    have h2 : Tendsto (fun k => w (k + 1)) atTop (𝓝 (q + L ^ 2)) := by
      simp only [hw_succ]; exact tendsto_const_nhds.add (hL.pow 2)
    exact tendsto_nhds_unique h1 h2
  rcases le_total y1 (low q) with hA | hB
  · have hinv : ∀ k, 0 ≤ w k ∧ w k ≤ low q := by
      intro k; induction k with
      | zero => exact ⟨hy10, hA⟩
      | succ k ih =>
        rw [hw_succ]
        constructor
        · positivity
        · nlinarith [ih.1, ih.2]
    have hmono : Monotone w := by
      apply monotone_nat_of_le_succ
      intro k
      rw [hw_succ]
      obtain ⟨h1, h2⟩ := hinv k
      have := fact_eq hq (w k)
      have : 0 ≤ (w k - low q) * (w k - high q) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      linarith
    have hbdd : BddAbove (Set.range w) := ⟨low q, by rintro _ ⟨k, rfl⟩; exact (hinv k).2⟩
    have hT := tendsto_atTop_ciSup hmono hbdd
    have hL := hfixL _ hT
    have hLle : (⨆ i, w i) ≤ low q := ciSup_le fun k => (hinv k).2
    rcases fix_low_high hq hL with e | e
    · rwa [e] at hT
    · have : (⨆ i, w i) = low q := le_antisymm hLle (by rw [e]; exact hlh)
      rwa [this] at hT
  · have hinv : ∀ k, low q ≤ w k ∧ w k ≤ y1 := by
      intro k; induction k with
      | zero => exact ⟨hB, le_rfl⟩
      | succ k ih =>
        rw [hw_succ]
        obtain ⟨h1, h2⟩ := ih
        have hf := fact_eq hq (w k)
        have : (w k - low q) * (w k - high q) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        constructor
        · nlinarith
        · linarith
    have hanti : Antitone w := by
      apply antitone_nat_of_succ_le
      intro k
      rw [hw_succ]
      obtain ⟨h1, h2⟩ := hinv k
      have hf := fact_eq hq (w k)
      have : (w k - low q) * (w k - high q) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      linarith
    have hbdd : BddBelow (Set.range w) := ⟨low q, by rintro _ ⟨k, rfl⟩; exact (hinv k).1⟩
    have hT := tendsto_atTop_ciInf hanti hbdd
    have hL := hfixL _ hT
    have hLle : (⨅ i, w i) ≤ y1 := ciInf_le hbdd 0 |>.trans (hinv 0).2
    rcases fix_low_high hq hL with e | e
    · rwa [e] at hT
    · exfalso; rw [e] at hLle; linarith

lemma traj_unbdd {q x : ℝ} (h : 1 < 4 * q ∨ (4 * q ≤ 1 ∧ high q < |x|)) :
    ¬ BddAbove (Set.range (trajectory q x)) := by
  rintro ⟨M, hM⟩
  have hM' : ∀ k, trajectory q x k ≤ M := fun k => hM ⟨k, rfl⟩
  obtain ⟨y0, δ, hδ, hgrow⟩ : ∃ y0 δ : ℝ, 0 < δ ∧ ∀ k, y0 + k * δ ≤ trajectory q x (k + 1) := by
    rcases h with h | ⟨hq, hx⟩
    · refine ⟨q + x ^ 2, q - 1 / 4, by linarith, fun k => ?_⟩
      induction k with
      | zero => simp [traj_succ, trajectory]
      | succ k ih =>
        rw [traj_succ (k := k + 1)]
        push_cast
        nlinarith [sq_nonneg (trajectory q x (k + 1) - 1 / 2)]
    · have hlh := low_le_high q
      have hhf := high_fix hq
      have hlf := low_fix hq
      have hh0 : 0 ≤ high q := by unfold high; linarith [Real.sqrt_nonneg (1 - 4 * q)]
      set y1 := q + x ^ 2 with hy1
      have hy1h : high q < y1 := by
        have : high q ^ 2 < x ^ 2 := by
          rw [← sq_abs x]; exact pow_lt_pow_left₀ hx hh0 two_ne_zero
        linarith
      refine ⟨y1, (y1 - low q) * (y1 - high q), by nlinarith, fun k => ?_⟩
      have key : ∀ k, y1 + k * ((y1 - low q) * (y1 - high q)) ≤ trajectory q x (k + 1) := by
        intro k
        induction k with
        | zero => simp [traj_succ, hy1, trajectory]
        | succ k ih =>
          rw [traj_succ (k := k + 1)]
          push_cast
          have hge : y1 ≤ trajectory q x (k + 1) := by
            have : 0 ≤ (k : ℝ) * ((y1 - low q) * (y1 - high q)) := by
              apply mul_nonneg (Nat.cast_nonneg k); nlinarith
            linarith
          have e := fact_eq hq (trajectory q x (k + 1))
          have hm : (y1 - low q) * (y1 - high q) ≤
              (trajectory q x (k + 1) - low q) * (trajectory q x (k + 1) - high q) := by
            apply mul_le_mul <;> linarith
          linarith
      exact key k
  obtain ⟨k, hk⟩ := exists_nat_gt ((M - y0) / δ)
  have h1 := hgrow k
  have h2 := hM' (k + 1)
  rw [div_lt_iff₀ hδ] at hk
  linarith

lemma lin_rec {c : ℕ → ℝ} {z d : ℝ} (hz : |z| < 1) (hc : Tendsto c atTop (𝓝 z))
    (u : ℕ → ℝ) (hu : ∀ k, u (k + 1) = c k * u k + d) :
    Tendsto u atTop (𝓝 (d / (1 - z))) := by
  set L := d / (1 - z) with hL
  have h1z : 1 - z ≠ 0 := by intro h; rw [abs_lt] at hz; linarith
  set ρ := (1 + |z|) / 2 with hρ
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have he : ∀ k, u (k + 1) - L = c k * (u k - L) + (c k - z) * L := by
    intro k
    rw [hu k]
    have : d = L * (1 - z) := by rw [hL]; field_simp
    rw [this]; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev1 : ∀ᶠ k in atTop, |c k| ≤ ρ := by
    have : Set.Iio ρ ∈ 𝓝 |z| := Iio_mem_nhds (by rw [hρ]; linarith)
    filter_upwards [hc.abs this] with k hk
    exact le_of_lt hk
  have hev2 : ∀ᶠ k in atTop, |c k - z| * |L| ≤ ε * (1 - ρ) / 2 := by
    have hc' : Tendsto (fun k => |c k - z| * |L|) atTop (𝓝 0) := by
      have : Tendsto (fun k => |c k - z|) atTop (𝓝 0) := by
        have := (hc.sub_const z).abs; simpa using this
      simpa using this.mul_const |L|
    have h1ρ : 0 < 1 - ρ := by linarith
    exact hc'.eventually (ge_mem_nhds (by positivity))
  obtain ⟨K, hK⟩ := (hev1.and hev2).exists_forall_of_atTop
  have hbound : ∀ m, |u (K + m) - L| ≤ ρ ^ m * |u K - L| + ε / 2 := by
    intro m
    induction m with
    | zero => simp; linarith
    | succ m ih =>
      obtain ⟨h1, h2⟩ := hK (K + m) (by omega)
      rw [show K + (m + 1) = K + m + 1 by ring, he]
      calc |c (K + m) * (u (K + m) - L) + (c (K + m) - z) * L|
          ≤ |c (K + m)| * |u (K + m) - L| + |c (K + m) - z| * |L| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ ρ * (ρ ^ m * |u K - L| + ε / 2) + ε * (1 - ρ) / 2 := by
            gcongr
        _ = ρ ^ (m + 1) * |u K - L| + ε / 2 := by ring
  have hpow : Tendsto (fun m => ρ ^ m * |u K - L|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const |u K - L|
  obtain ⟨M, hM⟩ := (hpow.eventually (gt_mem_nhds (half_pos hε))).exists_forall_of_atTop
  refine ⟨K + M, fun k hk => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = K + m := ⟨k - K, by omega⟩
  rw [Real.dist_eq]
  have := hbound m
  have := hM m (by omega)
  linarith

lemma scalar_succ (q : ℝ) (k : ℕ) : scalar q (k + 1) = 1 + q * (scalar q k) ^ 2 := rfl

lemma small_fix {q : ℝ} (h0 : 0 ≤ q) (hq : 4 * q ≤ 1) : 1 + q * smallRoot q ^ 2 = smallRoot q := by
  unfold smallRoot
  have hS := sqrt_sq' hq
  have hS0 := Real.sqrt_nonneg (1 - 4 * q)
  have hpos : 0 < 1 + Real.sqrt (1 - 4 * q) := by linarith
  generalize Real.sqrt (1 - 4 * q) = S at *
  field_simp
  linarith

lemma two_q_small {q : ℝ} (h0 : 0 ≤ q) (hq : 4 * q ≤ 1) : 2 * q * smallRoot q ≤ 1 := by
  unfold smallRoot
  have hS0 := Real.sqrt_nonneg (1 - 4 * q)
  have hpos : 0 < 1 + Real.sqrt (1 - 4 * q) := by linarith
  rw [mul_div_assoc', div_le_one hpos]
  nlinarith

lemma small_nonneg {q : ℝ} (hq : 4 * q ≤ 1) : 0 ≤ smallRoot q := by
  unfold smallRoot
  have hS0 := Real.sqrt_nonneg (1 - 4 * q)
  positivity

lemma scalar_to_small {q : ℝ} (h0 : 0 ≤ q) (hq : 4 * q ≤ 1) :
    Tendsto (scalar q) atTop (𝓝 (smallRoot q)) := by
  set r := smallRoot q with hr
  have hfix := small_fix h0 hq
  have h2qr := two_q_small h0 hq
  have hr0 := small_nonneg hq
  have hinv : ∀ k, 0 ≤ scalar q k ∧ scalar q k ≤ r := by
    intro k; induction k with
    | zero => exact ⟨le_rfl, hr0⟩
    | succ k ih =>
      rw [scalar_succ]
      obtain ⟨h1, h2⟩ := ih
      constructor
      · positivity
      · have : scalar q k ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ h1 h2 2
        nlinarith
  have hmono : Monotone (scalar q) := by
    apply monotone_nat_of_le_succ
    intro k
    rw [scalar_succ]
    obtain ⟨h1, h2⟩ := hinv k
    have e : 1 + q * scalar q k ^ 2 - scalar q k = (scalar q k - r) * (q * (scalar q k + r) - 1) := by
      linear_combination hfix
    have : 0 ≤ (scalar q k - r) * (q * (scalar q k + r) - 1) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by nlinarith)
    linarith
  have hbdd : BddAbove (Set.range (scalar q)) := ⟨r, by rintro _ ⟨k, rfl⟩; exact (hinv k).2⟩
  have hT := tendsto_atTop_ciSup hmono hbdd
  set L := ⨆ i, scalar q i with hLdef
  have hLr : L ≤ r := ciSup_le fun k => (hinv k).2
  have hL0 : 0 ≤ L := le_trans (hinv 0).1 (le_ciSup hbdd 0)
  have hLfix : L = 1 + q * L ^ 2 := by
    have h1 : Tendsto (fun k => scalar q (k + 1)) atTop (𝓝 L) := (tendsto_add_atTop_iff_nat 1).2 hT
    have h2 : Tendsto (fun k => scalar q (k + 1)) atTop (𝓝 (1 + q * L ^ 2)) := by
      simp only [scalar_succ]; exact tendsto_const_nhds.add ((hT.pow 2).const_mul q)
    exact tendsto_nhds_unique h1 h2
  have hLe : L = r := by
    have e : (L - r) * (q * (L + r) - 1) = 0 := by linear_combination (-1 : ℝ) * hLfix - hfix
    rcases mul_eq_zero.1 e with e | e
    · linarith
    · have : q * L = q * r := by nlinarith
      rcases eq_or_lt_of_le h0 with hq0 | hq0
      · rw [← hq0] at e; linarith
      · exact mul_left_cancel₀ hq0.ne' this
  rw [← hLe]; exact hT

lemma scalar_atTop {q : ℝ} (hq : 1 < 4 * q) : Tendsto (scalar q) atTop atTop := by
  have hq0 : 0 < q := by linarith
  set δ := 1 - 1 / (4 * q) with hδ
  have hδ0 : 0 < δ := by
    rw [hδ, sub_pos, div_lt_one (by linarith)]; exact hq
  have hstep : ∀ y : ℝ, δ ≤ 1 + q * y ^ 2 - y := by
    intro y
    have : 0 ≤ q * (y - 1 / (2 * q)) ^ 2 := by positivity
    have e : q * (y - 1 / (2 * q)) ^ 2 = 1 + q * y ^ 2 - y - δ := by
      rw [hδ]; field_simp; ring
    linarith
  have hgrow : ∀ k : ℕ, (k : ℝ) * δ ≤ scalar q k := by
    intro k; induction k with
    | zero => simp [S_mo_287956.scalar]
    | succ k ih =>
      rw [scalar_succ]; push_cast
      have := hstep (scalar q k)
      linarith
  exact tendsto_atTop_mono hgrow (tendsto_natCast_atTop_atTop.atTop_mul_const hδ0)

lemma orbit_zero (a s : Vec n) (k : ℕ) :
    orbit a s 0 k = (-S_mo_287956.scalar ((a ⬝ᵥ s) ^ 2) k) • outer a := by
  induction k with
  | zero => simp [orbit, S_mo_287956.scalar]
  | succ k ih =>
    show step a s (orbit a s 0 k) = _
    unfold step
    rw [ih, scalar_succ, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, outer_sandwich]
    module

section dyn
variable {a s : Vec n} {C : Mat n}

lemma orbit_succ' (k : ℕ) (hk : (orbit a s C k).IsSymm) :
    orbit a s C (k + 1) = -outer a - outer (orbit a s C k *ᵥ s) := by
  show step a s (orbit a s C k) = _
  unfold step
  rw [sandwich hk]

lemma orbit_symm (hC : C.IsSymm) : ∀ k, (orbit a s C k).IsSymm := by
  intro k; induction k with
  | zero => exact hC
  | succ k ih =>
    rw [orbit_succ' k ih]
    exact (outer_isSymm a).neg.sub (outer_isSymm _)

lemma u_succ (hC : C.IsSymm) (k : ℕ) :
    orbit a s C (k + 1) *ᵥ s = (-(a ⬝ᵥ s)) • a + state s (orbit a s C k) • (orbit a s C k *ᵥ s) := by
  rw [orbit_succ' k (orbit_symm hC k), sub_mulVec, neg_mulVec, outer_mulVec, outer_mulVec]
  unfold state
  module

lemma x_succ (hC : C.IsSymm) (k : ℕ) :
    state s (orbit a s C (k + 1)) = (a ⬝ᵥ s) ^ 2 + (state s (orbit a s C k)) ^ 2 := by
  have h := u_succ (a := a) (s := s) hC k
  unfold state at h ⊢
  rw [h, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

lemma x_traj (hC : C.IsSymm) (k : ℕ) :
    state s (orbit a s C k) = trajectory ((a ⬝ᵥ s) ^ 2) (state s C) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [x_succ hC, ih]; rfl

lemma u_tendsto (hC : C.IsSymm) {z : ℝ} (hz : |z| < 1)
    (hx : Tendsto (fun k => state s (orbit a s C k)) atTop (𝓝 z)) :
    Tendsto (fun k => orbit a s C k *ᵥ s) atTop (𝓝 ((-(a ⬝ᵥ s) / (1 - z)) • a)) := by
  rw [tendsto_pi_nhds]
  intro i
  have := lin_rec (d := -(a ⬝ᵥ s) * a i) hz hx (fun k => (orbit a s C k *ᵥ s) i) (fun k => by
    rw [u_succ hC k]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
  simp only [Pi.smul_apply, smul_eq_mul]
  convert this using 2
  ring

lemma orbit_lim (hC : C.IsSymm) {U : Vec n}
    (hu : Tendsto (fun k => orbit a s C k *ᵥ s) atTop (𝓝 U)) :
    Tendsto (orbit a s C) atTop (𝓝 (-outer a - outer U)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hcont : Continuous fun v : Vec n => -outer a - outer v := by
    unfold outer
    exact continuous_const.sub (continuous_id.matrix_vecMulVec continuous_id)
  have := (hcont.tendsto U).comp hu
  refine this.congr (fun k => ?_)
  simp only [Function.comp]
  rw [orbit_succ' k (orbit_symm hC k)]

lemma high_zero : high 0 = 1 := by unfold high; simp
lemma low_zero : low 0 = 0 := by unfold low; simp

lemma part5 (hC : C.IsSymm) (hb : a ⬝ᵥ s ≠ 0) (hq : 4 * (a ⬝ᵥ s) ^ 2 ≤ 1)
    (hx : |state s C| ≤ high ((a ⬝ᵥ s) ^ 2)) :
    Tendsto (orbit a s C) atTop (𝓝 ((-(if |state s C| = high ((a ⬝ᵥ s) ^ 2) then
      high ((a ⬝ᵥ s) ^ 2) else low ((a ⬝ᵥ s) ^ 2)) / (a ⬝ᵥ s) ^ 2) • outer a)) := by
  set q := (a ⬝ᵥ s) ^ 2 with hqdef
  set x := state s C with hxdef
  have hq0 : 0 < q := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hb))
  have hhigh1 : high q < 1 := by
    unfold high
    have : Real.sqrt (1 - 4 * q) < 1 := by
      rw [Real.sqrt_lt' one_pos]; linarith
    linarith
  have hl0 := low_nonneg hq0.le hq
  have hlh := low_le_high q
  set z := if |x| = high q then high q else low q with hzdef
  have hzroot : z ^ 2 - z + q = 0 := by
    rw [root_iff hq]; rw [hzdef]; split_ifs <;> simp
  have hzabs : |z| < 1 := by
    rw [hzdef]; split_ifs
    · rw [abs_of_nonneg (by linarith)]; exact hhigh1
    · rw [abs_of_nonneg hl0]; linarith
  have hxt : Tendsto (fun k => state s (orbit a s C k)) atTop (𝓝 z) := by
    simp_rw [x_traj hC]
    rw [hzdef]
    split_ifs with h
    · rw [← tendsto_add_atTop_iff_nat 1]
      have hc : ∀ k, trajectory q x (k + 1) = high q := by
        intro k; induction k with
        | zero =>
          show q + x ^ 2 = high q
          rw [← sq_abs, h]; exact high_fix hq
        | succ k ih => rw [traj_succ, ih]; exact high_fix hq
      exact tendsto_const_nhds.congr (fun k => (hc k).symm)
    · exact traj_to_low hq0.le hq (lt_of_le_of_ne hx h)
  have hlim := orbit_lim hC (u_tendsto hC hzabs hxt)
  have hz0 : z ≠ 0 := by
    intro e; rw [e] at hzroot; linarith
  have h1z : 1 - z ≠ 0 := by
    intro e; rw [abs_lt] at hzabs; linarith
  have hcoef : -1 - (-(a ⬝ᵥ s) / (1 - z)) ^ 2 = -z / q := by
    have hqz : q = z * (1 - z) := by linear_combination hzroot
    rw [div_pow, neg_sq, ← hqdef, hqz]
    field_simp
    ring
  have e : -outer a - outer ((-(a ⬝ᵥ s) / (1 - z)) • a) = (-z / q) • outer a := by
    rw [outer_smul, ← hcoef]; module
  rwa [e] at hlim

lemma part6 (hC : C.IsSymm) (hb : a ⬝ᵥ s = 0) (hx : |state s C| < 1) :
    Tendsto (orbit a s C) atTop (𝓝 (-outer a)) := by
  have hxt : Tendsto (fun k => state s (orbit a s C k)) atTop (𝓝 0) := by
    simp_rw [x_traj hC]
    have e0 : (a ⬝ᵥ s) ^ 2 = 0 := by rw [hb]; norm_num
    rw [e0]
    have := traj_to_low (q := 0) (x := state s C) le_rfl (by norm_num)
      (by rw [high_zero]; exact hx)
    rw [low_zero] at this
    exact this
  have hlim := orbit_lim hC (u_tendsto hC (by simp) hxt)
  rw [hb] at hlim
  simpa [outer_zero] using hlim

lemma part7 (hC : C.IsSymm) (hb : a ⬝ᵥ s = 0) (hx : |state s C| = 1) (k : ℕ) :
    orbit a s C (k + 1) = -outer a - outer (C *ᵥ s) := by
  have claim : ∀ k, outer (orbit a s C k *ᵥ s) = outer (C *ᵥ s) ∧ state s (orbit a s C k) ^ 2 = 1 := by
    intro k; induction k with
    | zero => exact ⟨rfl, by show state s C ^ 2 = 1; rw [← sq_abs, hx, one_pow]⟩
    | succ k ih =>
      constructor
      · rw [u_succ hC, hb, neg_zero, zero_smul, zero_add, outer_smul, ih.2, one_smul, ih.1]
      · rw [x_succ hC, hb, ih.2]; norm_num
  rw [orbit_succ' k (orbit_symm hC k), (claim k).1]

lemma part4 (hC : C.IsSymm) :
    (∃ B : Mat n, Tendsto (orbit a s C) atTop (𝓝 B)) ↔
      4 * (a ⬝ᵥ s) ^ 2 ≤ 1 ∧ |state s C| ≤ high ((a ⬝ᵥ s) ^ 2) := by
  constructor
  · rintro ⟨B, hB⟩
    have hcont : Continuous (state s : Mat n → ℝ) := by
      unfold state; fun_prop
    have hx := (hcont.tendsto B).comp hB
    have hbdd : BddAbove (Set.range (trajectory ((a ⬝ᵥ s) ^ 2) (state s C))) := by
      have := hx.bddAbove_range
      have e : (state s ∘ orbit a s C) = trajectory ((a ⬝ᵥ s) ^ 2) (state s C) := by
        funext k; exact x_traj hC k
      rwa [e] at this
    by_contra hneg
    apply traj_unbdd _ hbdd
    by_cases h4 : 4 * (a ⬝ᵥ s) ^ 2 ≤ 1
    · right; exact ⟨h4, lt_of_not_ge fun h => hneg ⟨h4, h⟩⟩
    · left; linarith
  · rintro ⟨hq, hx⟩
    by_cases hb : a ⬝ᵥ s = 0
    · have hx1 : |state s C| ≤ 1 := by
        rw [hb, show ((0 : ℝ) ^ 2) = 0 by norm_num, high_zero] at hx; exact hx
      rcases lt_or_eq_of_le hx1 with h | h
      · exact ⟨_, part6 hC hb h⟩
      · refine ⟨-outer a - outer (C *ᵥ s), ?_⟩
        rw [← tendsto_add_atTop_iff_nat 1]
        exact tendsto_const_nhds.congr (fun k => (part7 hC hb h k).symm)
    · exact ⟨_, part5 hC hb hq hx⟩

end dyn

lemma part8 (a s : Vec n) (hq : 4 * (a ⬝ᵥ s) ^ 2 ≤ 1) :
    Tendsto (orbit a s 0) atTop (𝓝 ((-smallRoot ((a ⬝ᵥ s) ^ 2)) • outer a)) := by
  have e : orbit a s 0 = fun k => (-S_mo_287956.scalar ((a ⬝ᵥ s) ^ 2) k) • outer a :=
    funext (orbit_zero a s)
  rw [e]
  exact ((scalar_to_small (sq_nonneg _) hq).neg).smul_const (outer a)

lemma part9 (a s : Vec n) (hq : 1 < 4 * (a ⬝ᵥ s) ^ 2) :
    ∃ i, Tendsto (fun k => orbit a s 0 k i i) atTop atBot := by
  have hb : a ⬝ᵥ s ≠ 0 := by intro h; rw [h] at hq; norm_num at hq
  have ha : a ≠ 0 := by intro h; apply hb; rw [h, zero_dotProduct]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  refine ⟨i, ?_⟩
  have hpos : 0 < a i * a i := mul_self_pos.2 hi
  have e : (fun k => orbit a s 0 k i i) =
      fun k => -(S_mo_287956.scalar ((a ⬝ᵥ s) ^ 2) k * (a i * a i)) := by
    funext k
    rw [orbit_zero]
    simp [outer, vecMulVec_apply]
  rw [e]
  exact tendsto_neg_atTop_atBot.comp ((scalar_atTop hq).atTop_mul_const hpos)

end OMA.H287956

open OMA.H287956 OMA.S_mo_287956 in
theorem OMA.solution : type_of% @OMA.S_mo_287956.main := by
  intro n a s C b q x
  exact ⟨part1 a s C, fun hb => part2 a s C hb, fun hb => part3 a s C hb, fun hC => part4 hC,
    fun hC hb hq hx => part5 hC hb hq hx, fun hC hb hx => part6 hC hb hx,
    fun hC hb hx k => part7 hC hb hx k, fun hq => part8 a s hq, fun hq => part9 a s hq⟩
