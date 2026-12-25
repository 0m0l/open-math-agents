import OMAStatements.S_mo_471244
import Mathlib

open OMA.S_mo_471244

private lemma hjQuad_sos {r : ℕ} (b : Fin r → ℕ) (v : Fin r → ℝ) :
    -hjQuad b v =
      ∑ i : Fin r, ((b i : ℝ) - 2) * v i ^ 2 +
      (if h : 0 < r then v ⟨0, h⟩ ^ 2 + v ⟨r - 1, by omega⟩ ^ 2 else 0) +
      ∑ k : Fin (r - 1), (v ⟨k.1, by omega⟩ - v ⟨k.1 + 1, by omega⟩) ^ 2 := by
  have hdiag : ∑ i : Fin r, ∑ j : Fin r, (if i = j then -(b i : ℝ) else 0) * v i * v j =
      -∑ i : Fin r, (b i : ℝ) * v i ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro j _ hji; simp [hji.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hsplit : hjQuad b v =
      -∑ i : Fin r, (b i : ℝ) * v i ^ 2 +
      ∑ i : Fin r, ∑ j : Fin r, (if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then (1 : ℝ) else 0) * v i * v j := by
    unfold hjQuad hjMatrix
    rw [← hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp; left; ring
    · simp [hij]
  have hoff : ∑ i : Fin r, ∑ j : Fin r,
      (if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then (1 : ℝ) else 0) * v i * v j =
      2 * ∑ k : Fin (r - 1), v ⟨k.1, by omega⟩ * v ⟨k.1 + 1, by omega⟩ := by
    have h1 : ∀ i : Fin r, ∑ j : Fin r, (if i.1 + 1 = j.1 then v i * v j else 0) =
        if h : i.1 + 1 < r then v i * v ⟨i.1 + 1, h⟩ else 0 := by
      intro i
      split_ifs with h
      · rw [Finset.sum_eq_single ⟨i.1 + 1, h⟩]
        · simp
        · intro j _ hne; simp [show i.1 + 1 ≠ j.1 from fun heq => hne (Fin.ext heq.symm)]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · refine Finset.sum_eq_zero fun j _ => ?_
        simp [show i.1 + 1 ≠ j.1 by omega]
    have h2 : ∑ i : Fin r, ∑ j : Fin r, (if i.1 + 1 = j.1 then v i * v j else 0) =
        ∑ k : Fin (r - 1), v ⟨k.1, by omega⟩ * v ⟨k.1 + 1, by omega⟩ := by
      simp_rw [h1]
      cases r with
      | zero => simp
      | succ m =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_last, show ¬ (m + 1 < m + 1) by omega, ↓reduceDIte, add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [show k.1 + 1 < m + 1 by omega]; left; rfl
    have hsym : ∑ i : Fin r, ∑ j : Fin r, (if j.1 + 1 = i.1 then v i * v j else 0) =
        ∑ i : Fin r, ∑ j : Fin r, (if i.1 + 1 = j.1 then v i * v j else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    have hdisj : ∑ i : Fin r, ∑ j : Fin r,
        (if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then (1 : ℝ) else 0) * v i * v j =
        (∑ i : Fin r, ∑ j : Fin r, (if i.1 + 1 = j.1 then v i * v j else 0)) +
        (∑ i : Fin r, ∑ j : Fin r, (if j.1 + 1 = i.1 then v i * v j else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases ha : i.1 + 1 = j.1
      · have hb : j.1 + 1 ≠ i.1 := by omega
        simp [ha, hb]
      · by_cases hb : j.1 + 1 = i.1 <;> simp [ha, hb]
    rw [hdisj, hsym, h2]; ring
  have h2sum : 2 * ∑ i : Fin r, v i ^ 2 =
      (if h : 0 < r then v ⟨0, h⟩ ^ 2 + v ⟨r - 1, by omega⟩ ^ 2 else 0) +
      ∑ k : Fin (r - 1), (v ⟨k.1, by omega⟩ ^ 2 + v ⟨k.1 + 1, by omega⟩ ^ 2) := by
    cases r with
    | zero => simp
    | succ m =>
      simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel, Finset.sum_add_distrib]
      have ha : ∑ k : Fin m, v ⟨k.1, by omega⟩ ^ 2 + v ⟨m, by omega⟩ ^ 2 =
          ∑ i : Fin (m + 1), v i ^ 2 := by
        rw [Fin.sum_univ_castSucc]; rfl
      have hb : v ⟨0, by omega⟩ ^ 2 + ∑ k : Fin m, v ⟨k.1 + 1, by omega⟩ ^ 2 =
          ∑ i : Fin (m + 1), v i ^ 2 := by
        rw [Fin.sum_univ_succ]; rfl
      calc 2 * ∑ i : Fin (m + 1), v i ^ 2
          = (∑ k : Fin m, v ⟨k.1, by omega⟩ ^ 2 + v ⟨m, by omega⟩ ^ 2) +
            (v ⟨0, by omega⟩ ^ 2 + ∑ k : Fin m, v ⟨k.1 + 1, by omega⟩ ^ 2) := by rw [ha, hb]; ring
        _ = v ⟨0, by omega⟩ ^ 2 + v ⟨m, by omega⟩ ^ 2 +
            (∑ k : Fin m, v ⟨k.1, by omega⟩ ^ 2 + ∑ k : Fin m, v ⟨k.1 + 1, by omega⟩ ^ 2) := by ring
  rw [hsplit, hoff]
  have hsub : ∑ k : Fin (r - 1), (v ⟨k.1, by omega⟩ - v ⟨k.1 + 1, by omega⟩) ^ 2 =
      ∑ k : Fin (r - 1), (v ⟨k.1, by omega⟩ ^ 2 + v ⟨k.1 + 1, by omega⟩ ^ 2) -
      2 * ∑ k : Fin (r - 1), v ⟨k.1, by omega⟩ * v ⟨k.1 + 1, by omega⟩ := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hb_split : ∑ i : Fin r, ((b i : ℝ) - 2) * v i ^ 2 =
      ∑ i : Fin r, (b i : ℝ) * v i ^ 2 - 2 * ∑ i : Fin r, v i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsub, hb_split]
  linarith

private lemma hj_neg_def (r : ℕ) (b : Fin r → ℕ) (hr : 1 ≤ r) (hb : ∀ i : Fin r, 2 ≤ b i) :
    (∀ v : Fin r → ℝ, hjQuad b v ≤ 0) ∧
    (∀ v : Fin r → ℝ, hjQuad b v = 0 ↔ v = 0) ∧
    (hjMatrix b).det ≠ 0 ∧
    (∀ i : Fin r, hjMatrix b i i < 0) := by
  have hnonneg : ∀ v : Fin r → ℝ, 0 ≤ -hjQuad b v := by
    intro v
    rw [hjQuad_sos]
    have h1 : 0 ≤ ∑ i : Fin r, ((b i : ℝ) - 2) * v i ^ 2 :=
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hb i)) (sq_nonneg _)
    have h2 : 0 ≤ (if h : 0 < r then v ⟨0, h⟩ ^ 2 + v ⟨r - 1, by omega⟩ ^ 2 else 0) := by
      simp only [show 0 < r by omega, ↓reduceDIte]; exact add_nonneg (sq_nonneg _) (sq_nonneg _)
    have h3 : 0 ≤ ∑ k : Fin (r - 1), (v ⟨k.1, by omega⟩ - v ⟨k.1 + 1, by omega⟩) ^ 2 :=
      Finset.sum_nonneg fun k _ => sq_nonneg _
    linarith
  have hzero : ∀ v : Fin r → ℝ, hjQuad b v = 0 ↔ v = 0 := by
    intro v
    constructor
    · intro hv0
      have hsos : -hjQuad b v = 0 := by linarith
      rw [hjQuad_sos] at hsos
      have h1 : 0 ≤ ∑ i : Fin r, ((b i : ℝ) - 2) * v i ^ 2 :=
        Finset.sum_nonneg fun i _ =>
          mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hb i)) (sq_nonneg _)
      have h2 : 0 ≤ (if h : 0 < r then v ⟨0, h⟩ ^ 2 + v ⟨r - 1, by omega⟩ ^ 2 else 0) := by
        simp only [show 0 < r by omega, ↓reduceDIte]; exact add_nonneg (sq_nonneg _) (sq_nonneg _)
      have h3 : 0 ≤ ∑ k : Fin (r - 1), (v ⟨k.1, by omega⟩ - v ⟨k.1 + 1, by omega⟩) ^ 2 :=
        Finset.sum_nonneg fun k _ => sq_nonneg _
      have h2z : v ⟨0, by omega⟩ ^ 2 + v ⟨r - 1, by omega⟩ ^ 2 = 0 := by
        have : (if h : 0 < r then v ⟨0, h⟩ ^ 2 + v ⟨r - 1, by omega⟩ ^ 2 else 0) = 0 := by linarith
        simpa [show 0 < r by omega] using this
      have h3z : ∑ k : Fin (r - 1), (v ⟨k.1, by omega⟩ - v ⟨k.1 + 1, by omega⟩) ^ 2 = 0 := by linarith
      have hv0_eq : v ⟨0, by omega⟩ = 0 := by nlinarith
      have hstep : ∀ k : ℕ, (hk : k + 1 < r) → v ⟨k, by omega⟩ = v ⟨k + 1, hk⟩ := by
        intro k hk
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun (j : Fin (r - 1)) _ =>
          sq_nonneg (v ⟨j.1, by omega⟩ - v ⟨j.1 + 1, by omega⟩)).mp h3z ⟨k, by omega⟩ (Finset.mem_univ _)
        have : v ⟨k, by omega⟩ - v ⟨k + 1, hk⟩ = 0 := sq_eq_zero_iff.mp hterm
        linarith
      funext ⟨j, hj⟩
      induction j with
      | zero => exact hv0_eq
      | succ m ih => exact (hstep m hj).symm.trans (ih (by omega))
    · rintro rfl; simp [hjQuad]
  refine ⟨fun v => by linarith [hnonneg v], hzero, ?_, ?_⟩
  · intro hdet
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hq0 : hjQuad b v = 0 := by
      have : hjQuad b v = dotProduct v ((hjMatrix b).mulVec v) := by
        simp only [hjQuad, dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [this, hv_ker, dotProduct_zero]
    exact hv_ne ((hzero v).mp hq0)
  · intro i
    have : hjMatrix b i i = -(b i : ℝ) := by simp [hjMatrix]
    rw [this]
    have : (2 : ℝ) ≤ b i := by exact_mod_cast hb i
    linarith

private lemma fermat_quot_action (K : Type) [Field K] [IsAlgClosed K] (d : ℕ) (hd : 4 ≤ d)
    (ζ : K) (hζ : IsPrimitiveRoot ζ d) :
    (∀ g : ZMod d × ZMod d,
      (∀ p : fermatPt K d, ∃ c : Kˣ, ∀ i : Fin 3,
        (fermatAct (by omega) ζ hζ.pow_eq_one g p).1 i = (c : K) * p.1 i) → g = 0) ∧
    (∀ (g : ZMod d × ZMod d) (p : fermatPt K d),
      fermatQuot (fermatAct (by omega) ζ hζ.pow_eq_one g p) = fermatQuot p) ∧
    (∀ p : fermatPt K d, fermatQuot p 0 + fermatQuot p 1 + fermatQuot p 2 = 0) ∧
    (∀ p q : fermatPt K d, p.1 2 ≠ 0 → q.1 2 ≠ 0 →
      (∃ c : Kˣ, ∀ i : Fin 3, fermatQuot p i = (c : K) * fermatQuot q i) →
      ∃ (g : ZMod d × ZMod d) (u : Kˣ),
        ∀ i : Fin 3, (fermatAct (by omega) ζ hζ.pow_eq_one g q).1 i = (u : K) * p.1 i) := by
  haveI : NeZero d := ⟨by omega⟩
  have hpow_root : ∀ x : K, x ^ d = 1 → ∃ a : ZMod d, ζ ^ a.val = x := by
    intro x hx
    obtain ⟨k, hk_lt, rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
    refine ⟨(k : ZMod d), ?_⟩
    rw [ZMod.val_natCast_of_lt hk_lt]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g hfix
    obtain ⟨x, hx⟩ := (Set.infinite_univ.sdiff (Set.toFinite {(0 : K), -1})).nonempty
    have hx0 : x ≠ 0 := fun h => hx.2 (by simp [h])
    have hxm1 : x ≠ -1 := fun h => hx.2 (by simp [h])
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq x (by omega : 0 < d)
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (-(1 + x)) (by omega : 0 < d)
    have ha_ne : a ≠ 0 := fun h => hx0 (by rw [← ha, h, zero_pow (by omega)])
    have hw_ne : w ≠ 0 := fun h => by
      have : -(1 + x) = 0 := by rw [← hw, h, zero_pow (by omega)]
      exact hxm1 (by linear_combination -this)
    let p : fermatPt K d :=
      ⟨![1, a, w], ⟨by simp [ha, hw], Or.inl one_ne_zero⟩⟩
    obtain ⟨c, hc⟩ := hfix p
    have h0 : ζ ^ g.1.val = (c : K) := by simpa [fermatAct, p] using hc 0
    have h1 : ζ ^ g.2.val * a = (c : K) * a := by simpa [fermatAct, p] using hc 1
    have h2 : w = (c : K) * w := by simpa [fermatAct, p] using hc 2
    have hc1 : (c : K) = 1 := mul_right_cancel₀ hw_ne (by simpa using h2.symm)
    rw [hc1] at h0 h1
    have hg1 : g.1 = 0 := by
      have hdvd : d ∣ g.1.val := hζ.dvd_of_pow_eq_one g.1.val h0
      rw [← ZMod.natCast_zmod_val g.1, Nat.eq_zero_of_dvd_of_lt hdvd g.1.val_lt, Nat.cast_zero]
    have hg2 : g.2 = 0 := by
      have hz2 : ζ ^ g.2.val = 1 := mul_right_cancel₀ ha_ne (by simpa using h1)
      have hdvd : d ∣ g.2.val := hζ.dvd_of_pow_eq_one g.2.val hz2
      rw [← ZMod.natCast_zmod_val g.2, Nat.eq_zero_of_dvd_of_lt hdvd g.2.val_lt, Nat.cast_zero]
    exact Prod.ext hg1 hg2
  · intro g p; funext i; fin_cases i
    · change (ζ ^ g.1.val * p.1 0) ^ d = p.1 0 ^ d
      rw [mul_pow, ← pow_mul, mul_comm g.1.val d, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
    · change (ζ ^ g.2.val * p.1 1) ^ d = p.1 1 ^ d
      rw [mul_pow, ← pow_mul, mul_comm g.2.val d, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
    · rfl
  · intro p; simpa [fermatQuot] using p.2.1
  · intro p q hp2 hq2 ⟨c, hc⟩
    let u : Kˣ := Units.mk0 (q.1 2 / p.1 2) (div_ne_zero hq2 hp2)
    have h2 : p.1 2 ^ d = (c : K) * q.1 2 ^ d := by simpa [fermatQuot] using hc 2
    have hu_d : (u : K) ^ d = (c : K)⁻¹ := by
      change (q.1 2 / p.1 2) ^ d = (c : K)⁻¹
      rw [div_pow, h2]
      have hqd : q.1 2 ^ d ≠ 0 := pow_ne_zero d hq2
      field_simp [hqd, c.ne_zero]
    have hcoord : ∀ i : Fin 2, ∃ a : ZMod d, ζ ^ a.val * q.1 i.castSucc = (u : K) * p.1 i.castSucc := by
      intro i
      by_cases hqi : q.1 i.castSucc = 0
      · have hpi : p.1 i.castSucc = 0 := by
          have hi : p.1 i.castSucc ^ d = (c : K) * q.1 i.castSucc ^ d := by
            fin_cases i
            · simpa [fermatQuot] using hc 0
            · simpa [fermatQuot] using hc 1
          rw [hqi, zero_pow (by omega), mul_zero] at hi
          exact eq_zero_of_pow_eq_zero hi
        exact ⟨0, by simp [hqi, hpi]⟩
      · have hrat : ((u : K) * p.1 i.castSucc / q.1 i.castSucc) ^ d = 1 := by
          rw [div_pow, mul_pow, hu_d]
          have hi : p.1 i.castSucc ^ d = (c : K) * q.1 i.castSucc ^ d := by
            fin_cases i
            · simpa [fermatQuot] using hc 0
            · simpa [fermatQuot] using hc 1
          rw [hi, ← mul_assoc, inv_mul_cancel₀ c.ne_zero, one_mul, div_self (pow_ne_zero d hqi)]
        obtain ⟨a, ha⟩ := hpow_root _ hrat
        exact ⟨a, by rw [ha, div_mul_cancel₀ _ hqi]⟩
    obtain ⟨a0, ha0⟩ := hcoord 0
    obtain ⟨a1, ha1⟩ := hcoord 1
    refine ⟨(a0, a1), u, fun i => ?_⟩
    fin_cases i
    · simpa [fermatAct] using ha0
    · simpa [fermatAct] using ha1
    · change q.1 2 = (q.1 2 / p.1 2) * p.1 2
      exact (div_mul_cancel₀ (q.1 2) hp2).symm

theorem OMA.solution : type_of% @OMA.S_mo_471244.main := by
  refine ⟨?_, fermat_quot_action, hj_neg_def, ?_, ?_⟩
  · intro d hd
    have h2g : 2 * fermatGenus d = (d - 1) * (d - 2) := by
      unfold fermatGenus
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (d - 1) |>.two_dvd)
    constructor
    · have : 6 ≤ (d - 1) * (d - 2) := Nat.mul_le_mul (show 3 ≤ d - 1 by omega) (show 2 ≤ d - 2 by omega)
      omega
    · zify [show 1 ≤ d by omega, show 2 ≤ d by omega] at h2g
      linarith
  · constructor <;> norm_num
  · intro a b
    constructor
    · constructor
      · intro h
        exact ⟨by simpa [fiberForm] using h 0 1 le_rfl (by norm_num),
               by simpa [fiberForm] using h 1 0 (by norm_num) le_rfl⟩
      · rintro ⟨ha, hb⟩ x y hx hy
        unfold fiberForm; nlinarith
    · intro g hg; omega
