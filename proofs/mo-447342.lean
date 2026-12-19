import OMAStatements.S_mo_447342

open scoped Laplacian Topology RealInnerProductSpace
open Set Filter Function MeasureTheory

namespace OMA.Mo447342

def radialLink (d : ℕ) (f w g : ℝ → ℝ) : Prop :=
  (∀ r > 0, HasDerivAt f (w r / r ^ d) r) ∧
  (∀ r > 0, HasDerivAt w (r ^ d * g r) r)

theorem radialLink_neg {d : ℕ} {f w g : ℝ → ℝ}
    (h : radialLink d f w g) : radialLink d (-f) (-w) (-g) := by
  constructor
  · intro r hr
    simpa only [Pi.neg_apply, neg_div] using (h.1 r hr).neg
  · intro r hr
    simpa only [Pi.neg_apply, mul_neg] using (h.2 r hr).neg

theorem radial_slope {d : ℕ} {f w g : ℝ → ℝ}
    (h : radialLink d f w g) {a c : ℝ} (ha : 1 ≤ a) (hc : 0 < c)
    (hg : ∀ r ≥ a, c ≤ g r) :
    ∃ b ≥ a, ∀ r ≥ b, 1 ≤ w r / r ^ d := by
  let k : ℝ := c / (d + 1)
  have hk : 0 < k := by dsimp [k]; positivity
  have hw : ∀ r ≥ a, w a - k * a ^ (d + 1) + k * r ^ (d + 1) ≤ w r := by
    intro r hr
    have hmono : MonotoneOn (fun s => w s - k * s ^ (d + 1)) (Ici a) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici a)
      · intro s hs
        exact ((h.2 s (by linarith [mem_Ici.mp hs])).sub
          ((hasDerivAt_id s).pow (d + 1) |>.const_mul k)).continuousAt.continuousWithinAt
      · intro s hs
        have hsa : a ≤ s := interior_subset hs
        exact ((h.2 s (by linarith)).sub
          ((hasDerivAt_id s).pow (d + 1) |>.const_mul k)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hsa : a ≤ s := interior_subset hs
        have hd := ((h.2 s (by linarith)).sub
          ((hasDerivAt_id s).pow (d + 1) |>.const_mul k)).deriv
        change 0 ≤ deriv (w - fun y => k * (id ^ (d + 1)) y) s
        rw [hd]
        simp only [id_eq]
        have he : k * ((↑(d + 1) : ℝ) * s ^ (d + 1 - 1) * 1) = c * s ^ d := by
          simp only [k, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_one]
          have hn : (↑d : ℝ) + 1 ≠ 0 := by positivity
          field_simp
        rw [he, sub_nonneg]
        nlinarith [mul_le_mul_of_nonneg_left (hg s hsa) (pow_nonneg (show 0 ≤ s by linarith) d)]
    have hh := hmono (show a ∈ Ici a from Set.mem_Ici.mpr le_rfl) (show r ∈ Ici a from hr) hr
    dsimp at hh
    linarith
  let C := |w a - k * a ^ (d + 1)|
  refine ⟨max a ((C + 1) / k), le_max_left _ _, ?_⟩
  intro r hr
  have hra : a ≤ r := (le_max_left _ _).trans hr
  have hr1 : 1 ≤ r := ha.trans hra
  have hp : 1 ≤ r ^ d := one_le_pow₀ hr1
  have hkr : C + 1 ≤ k * r := by
    have hh : (C + 1) / k ≤ r := (le_max_right _ _).trans hr
    simpa only [mul_comm r k] using (div_le_iff₀ hk).mp hh
  have hbound := mul_le_mul_of_nonneg_right hkr (by linarith : 0 ≤ r ^ d)
  have hC : 0 ≤ C := abs_nonneg _
  have hC' := mul_le_mul_of_nonneg_left hp hC
  have hCa : -C ≤ w a - k * a ^ (d + 1) := neg_abs_le _
  have hv := hw r hra
  rw [show r ^ (d + 1) = r ^ d * r from pow_succ r d] at hv
  apply (le_div_iff₀ (pow_pos (by linarith) _)).2
  rw [one_mul]
  nlinarith

theorem radial_grows {d : ℕ} {f w g : ℝ → ℝ}
    (h : radialLink d f w g) {a c : ℝ} (ha : 1 ≤ a) (hc : 0 < c)
    (hg : ∀ r ≥ a, c ≤ g r) (C : ℝ) :
    ∃ b ≥ a, ∀ r ≥ b, C ≤ f r := by
  obtain ⟨b, hba, hb⟩ := radial_slope h ha hc hg
  have hb1 : 1 ≤ b := ha.trans hba
  have hmono : MonotoneOn (fun r => f r - r) (Ici b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici b)
    · intro r hr
      have hbr : b ≤ r := hr
      exact ((h.1 r (by linarith)).sub (hasDerivAt_id r)).continuousAt.continuousWithinAt
    · intro r hr
      have hbr : b ≤ r := interior_subset hr
      exact ((h.1 r (by linarith)).sub (hasDerivAt_id r)).differentiableAt.differentiableWithinAt
    · intro r hr
      have hbr : b ≤ r := interior_subset hr
      change 0 ≤ deriv (f - id) r
      rw [((h.1 r (by linarith)).sub (hasDerivAt_id r)).deriv]
      exact sub_nonneg.mpr (hb r hbr)
  refine ⟨max b (C - f b + b), hba.trans (le_max_left _ _), ?_⟩
  intro r hr
  have hbr : b ≤ r := (le_max_left _ _).trans hr
  have hCr : C - f b + b ≤ r := (le_max_right _ _).trans hr
  have hh := hmono (show b ∈ Ici b from Set.mem_Ici.mpr le_rfl) (show r ∈ Ici b from hbr) hbr
  dsimp at hh
  linarith

theorem radial_monotone {d : ℕ} {f w g : ℝ → ℝ}
    (h : radialLink d f w g) {a b : ℝ} (ha : 0 < a)
    (hw : ∀ r ∈ Icc a b, 0 ≤ w r) :
    MonotoneOn f (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
  · intro r hr
    exact (h.1 r (ha.trans_le hr.1)).continuousAt.continuousWithinAt
  · intro r hr
    have hh : r ∈ Icc a b := interior_subset hr
    exact (h.1 r (ha.trans_le hh.1)).differentiableAt.differentiableWithinAt
  · intro r hr
    have hh : r ∈ Icc a b := interior_subset hr
    rw [(h.1 r (ha.trans_le hh.1)).deriv]
    exact div_nonneg (hw r hh) (pow_nonneg (ha.trans_le hh.1).le _)

theorem radial_lower {d : ℕ} {f w g : ℝ → ℝ}
    (h : radialLink d f w g) {a b X : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ a + 1) (hf : 0 ≤ f a) (hw : 0 ≤ w a) (hX : 0 ≤ X)
    (hg : ∀ r ∈ Icc a b, X ≤ g r) :
    (1 / (2 * 2 ^ d)) * (b - a) ^ 2 * X ≤ f b := by
  have ha0 : 0 < a := by linarith
  let L : ℝ := a ^ d * X
  have hlin : ∀ r ∈ Icc a b, L * (r - a) ≤ w r := by
    have hm : MonotoneOn (fun r => w r - L * (r - a)) (Icc a b) := by
      have hd (r : ℝ) (hr : r ∈ Icc a b) :
          HasDerivAt (fun r => w r - L * (r - a)) (r ^ d * g r - L) r := by
        change HasDerivAt (w - fun u => L * (u - a)) _ _
        simpa using (h.2 r (ha0.trans_le hr.1)).sub
          (((hasDerivAt_id r).sub_const a).const_mul L)
      apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
      · exact fun r hr => (hd r hr).continuousAt.continuousWithinAt
      · exact fun r hr => (hd r (interior_subset hr)).differentiableAt.differentiableWithinAt
      · intro r hr
        have hrr : r ∈ Icc a b := interior_subset hr
        rw [(hd r hrr).deriv, sub_nonneg]
        dsimp [L]
        exact mul_le_mul (pow_le_pow_left₀ ha0.le hrr.1 _) (hg r hrr) hX
          (pow_nonneg (ha0.trans_le hrr.1).le _)
    intro r hr
    have hh := hm (left_mem_Icc.mpr hab) hr hr.1
    dsimp at hh
    linarith
  let K : ℝ := X / (2 * 2 ^ d)
  have hquad : MonotoneOn (fun r => f r - K * (r - a) ^ 2) (Icc a b) := by
    have hd (r : ℝ) (hr : r ∈ Icc a b) :
        HasDerivAt (fun r => f r - K * (r - a) ^ 2)
          (w r / r ^ d - (X / 2 ^ d) * (r - a)) r := by
      have hsub : HasDerivAt (fun u : ℝ => u - a) 1 r := (hasDerivAt_id r).sub_const a
      have hsq : HasDerivAt (fun u : ℝ => (u - a) ^ 2) (2 * (r - a)) r := by
        simpa only [Function.comp_def, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using
          (hasDerivAt_pow 2 (r - a)).comp r hsub
      have he : K * (2 * (r - a)) = (X / 2 ^ d) * (r - a) := by
        dsimp [K]
        ring
      rw [← he]
      change HasDerivAt (f - fun u => K * (u - a) ^ 2) _ _
      exact (h.1 r (ha0.trans_le hr.1)).sub (hsq.const_mul K)
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun r hr => (hd r hr).continuousAt.continuousWithinAt
    · exact fun r hr => (hd r (interior_subset hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      have hh : r ∈ Icc a b := interior_subset hr
      have hr0 := ha0.trans_le hh.1
      have hr2 : r ≤ 2 * a := by linarith [hh.2]
      have hp : r ^ d ≤ 2 ^ d * a ^ d := by
        rw [← mul_pow]
        gcongr
      have hc : (X / 2 ^ d) * 2 ^ d = X := div_mul_cancel₀ _ (by positivity)
      rw [(hd r hh).deriv, sub_nonneg, le_div_iff₀ (pow_pos hr0 _)]
      refine le_trans ?_ (hlin r hh)
      calc
        X / 2 ^ d * (r - a) * r ^ d ≤ X / 2 ^ d * (r - a) * (2 ^ d * a ^ d) :=
          mul_le_mul_of_nonneg_left hp (mul_nonneg (by positivity) (sub_nonneg.mpr hh.1))
        _ = L * (r - a) := by dsimp [L]; linear_combination (r - a) * a ^ d * hc
  have hh := hquad (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  dsimp at hh
  have hK : K = (1 / (2 * 2 ^ d)) * X := by dsimp [K]; ring
  rw [hK] at hh
  nlinarith

theorem chain_lower (d m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (v w : ℕ → ℝ → ℝ) (a b X : ℝ), 1 ≤ a → a ≤ b → b ≤ a + 1 → 0 ≤ X →
        (∀ j < m, radialLink d (v j) (w j) (v (j + 1))) →
        (∀ j < m, ∀ r ∈ Icc a b, 0 ≤ v j r ∧ 0 ≤ w j r) →
        (∀ r ∈ Icc a b, X ≤ v m r) →
        C * (b - a) ^ (2 * m) * X ≤ v 0 b := by
  induction m with
  | zero =>
    refine ⟨1, zero_lt_one, ?_⟩
    intro v w a b X ha hab hb hX hl hn hg
    simpa using hg b (right_mem_Icc.mpr hab)
  | succ m ih =>
    obtain ⟨C, hC, hbound⟩ := ih
    let K : ℝ := 1 / (2 * 2 ^ d)
    let D : ℝ := K * (1 / 2 : ℝ) ^ 2 * C * (1 / 2 : ℝ) ^ (2 * m)
    refine ⟨D, by dsimp [D, K]; positivity, ?_⟩
    intro v w a b X ha hab hb hX hl hn hg
    let t := (a + b) / 2
    have hat : a ≤ t := by dsimp [t]; linarith
    have htb : t ≤ b := by dsimp [t]; linarith
    have ht1 := ha.trans hat
    let Y := C * (t - a) ^ (2 * m) * X
    have hY : 0 ≤ Y := by dsimp [Y]; positivity
    have hlow (r : ℝ) (hr : r ∈ Icc t b) : Y ≤ v 1 r := by
      have har := hat.trans hr.1
      have hr1 : r ≤ a + 1 := hr.2.trans hb
      have h := hbound (fun j => v (j + 1)) (fun j => w (j + 1)) a r X ha har hr1 hX
        (fun j hj => hl (j + 1) (by omega)) (fun j hj s hs => hn (j + 1) (by omega) s ⟨hs.1, hs.2.trans hr.2⟩)
        (fun s hs => hg s ⟨hs.1, hs.2.trans hr.2⟩)
      exact le_trans (by dsimp [Y]; gcongr; exact hr.1) h
    obtain ⟨hf, hw⟩ := hn 0 (Nat.zero_lt_succ m) t ⟨hat, htb⟩
    have hbot := radial_lower (hl 0 (Nat.zero_lt_succ m)) ht1 htb
      (by linarith) hf hw hY hlow
    have htA : t - a = (1 / 2 : ℝ) * (b - a) := by dsimp [t]; ring
    have htB : b - t = (1 / 2 : ℝ) * (b - a) := by dsimp [t]; ring
    convert hbot using 1
    dsimp [D, Y, K]
    rw [htA, htB, mul_pow, mul_pow, show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
    ring

theorem no_radial_growth {d m : ℕ} (hm : 0 < m) {p S : ℝ} (hp : 1 < p) (hS : 0 < S)
    (v w : ℕ → ℝ → ℝ) (a₀ : ℝ) (ha₀ : 1 ≤ a₀)
    (hl : ∀ j < m, radialLink d (v j) (w j) (v (j + 1)))
    (hn : ∀ j < m, ∀ r ≥ a₀, 0 ≤ v j r ∧ 0 ≤ w j r)
    (htop : ∀ r ≥ a₀, S * v 0 r ^ p ≤ v m r)
    (hbig : ∀ A : ℝ, ∃ a ≥ a₀, A ≤ v 0 a) : False := by
  obtain ⟨C, hC, hbound⟩ := chain_lower d m
  let β : ℝ := (2 * (m : ℝ)) / (p - 1)
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβp : β + (2 * m : ℕ) = β * p := by
    have h := (div_mul_cancel₀ (2 * (m : ℝ)) (by linarith : p - 1 ≠ 0))
    change β * (p - 1) = _ at h
    push_cast
    linarith
  let K : ℝ := C * S * (1 / 2 : ℝ) ^ (β * p)
  have hK : 0 < K := by dsimp [K]; positivity
  let A : ℝ := (2 / K) ^ (1 / (p - 1))
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨a, ha, habig⟩ := hbig A
  let b := a + 1
  let F : ℝ → ℝ := fun r => (b - r) ^ β * v 0 r
  have hac : a ≤ b := by dsimp [b]; linarith
  have hF : ContinuousOn F (Icc a b) := by
    apply ContinuousOn.mul
    · exact (((continuous_const.sub continuous_id).rpow_const
        fun _ => Or.inr hβ.le)).continuousOn
    · intro r hr
      exact ((hl 0 hm).1 r (by linarith [hr.1, ha₀.trans ha])).continuousAt.continuousWithinAt
  obtain ⟨r, hr, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hac) hF
  have hM : A ≤ F r := by
    have hh : F a ≤ F r := hmax (left_mem_Icc.mpr hac)
    have hFa : F a = v 0 a := by
      have hs : b - a = 1 := by dsimp [b]; ring
      simp [F, hs]
    rw [hFa] at hh
    exact habig.trans hh
  have hMpos : 0 < F r := hA.trans_le hM
  have hrb : r < b := by
    refine lt_of_le_of_ne hr.2 ?_
    intro he
    subst r
    simp [F, Real.zero_rpow hβ.ne'] at hMpos
  let t := (r + b) / 2
  have hrt : r ≤ t := by dsimp [t]; linarith
  have htb : t ≤ b := by dsimp [t]; linarith
  have hr1 : 1 ≤ r := ha₀.trans (ha.trans hr.1)
  have hX : 0 ≤ S * v 0 r ^ p := mul_nonneg hS.le (Real.rpow_nonneg (hn 0 hm r (ha.trans hr.1)).1 _)
  have hlow (s : ℝ) (hs : s ∈ Icc r t) : S * v 0 r ^ p ≤ v m s := by
    have hmono := radial_monotone (hl 0 hm) (a := r) (b := t) (by linarith)
      (fun z hz => (hn 0 hm z (ha.trans (hr.1.trans hz.1))).2)
    have hle := hmono (left_mem_Icc.mpr hrt) hs hs.1
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (hn 0 hm r (ha.trans hr.1)).1 hle (by linarith)) hS.le).trans
      (htop s (ha.trans (hr.1.trans hs.1)))
  have htbound := hbound v w r t (S * v 0 r ^ p) hr1 hrt (by dsimp [b] at htb; linarith [hr.1])
    hX hl (fun j hj s hs => hn j hj s (ha.trans (hr.1.trans hs.1))) hlow
  have hstep : K * (F r) ^ p ≤ F t := by
    have hδ : t - r = (1 / 2 : ℝ) * (b - r) := by dsimp [t]; ring
    have hδ' : b - t = t - r := by dsimp [t]; ring
    have ht0 : 0 ≤ t - r := sub_nonneg.mpr hrt
    have hb0 : 0 ≤ b - r := sub_nonneg.mpr hr.2
    have hv0 := (hn 0 hm r (ha.trans hr.1)).1
    calc
      K * (F r) ^ p = C * ((t - r) ^ β * (t - r) ^ (2 * m)) * (S * v 0 r ^ p) := by
        dsimp [K, F]
        rw [Real.mul_rpow (Real.rpow_nonneg hb0 _) hv0, ← Real.rpow_mul hb0,
          ← Real.rpow_natCast, ← Real.rpow_add (by linarith : 0 < t - r), hβp,
          hδ, Real.mul_rpow (by norm_num : 0 ≤ (1 / 2 : ℝ)) hb0]
        ring
      _ ≤ F t := by
        dsimp [F]
        rw [hδ']
        calc
          C * ((t - r) ^ β * (t - r) ^ (2 * m)) * (S * v 0 r ^ p)
              = (t - r) ^ β * (C * (t - r) ^ (2 * m) * (S * v 0 r ^ p)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left htbound (Real.rpow_nonneg ht0 _)
  have hcontr := hstep.trans (hmax (show t ∈ Icc a b from ⟨hr.1.trans hrt, htb⟩))
  have hAp : A ^ (p - 1) = 2 / K := by
    dsimp [A]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : p - 1 ≠ 0), Real.rpow_one]
  have hcompare := Real.rpow_le_rpow hA.le hM (by linarith : 0 ≤ p - 1)
  have hpow : (F r) ^ p = (F r) ^ (p - 1) * F r := by
    calc
      (F r) ^ p = (F r) ^ (p - 1 + 1) := by ring_nf
      _ = (F r) ^ (p - 1) * (F r) ^ (1 : ℝ) := Real.rpow_add hMpos _ _
      _ = _ := by rw [Real.rpow_one]
  rw [hpow, ← mul_assoc, mul_le_iff_le_one_left hMpos] at hcontr
  rw [hAp, div_le_iff₀ hK] at hcompare
  nlinarith

theorem radial_scale {d : ℕ} {f w g : ℝ → ℝ} (h : radialLink d f w g) (c : ℝ) :
    radialLink d (fun r => c * f r) (fun r => c * w r) (fun r => c * g r) := by
  constructor
  · intro r hr
    simpa only [mul_div_assoc] using (h.1 r hr).const_mul c
  · intro r hr
    simpa only [mul_left_comm] using (h.2 r hr).const_mul c

def radialLarge (f : ℝ → ℝ) : Prop := ∀ C : ℝ, ∀ᶠ r in atTop, C ≤ f r

theorem chain_eventual {d m : ℕ} {v w : ℕ → ℝ → ℝ}
    (hl : ∀ j < m, radialLink d (v j) (w j) (v (j + 1)))
    {c : ℝ} (hc : 0 < c) (hgt : ∀ᶠ r in atTop, c ≤ v m r) :
    ∀ j < m, radialLarge (v j) ∧ ∀ᶠ r in atTop, 0 ≤ w j r := by
  intro j hj
  induction hdist : m - j generalizing j with
  | zero => omega
  | succ k ih =>
    have hnext : ∃ c' > 0, ∀ᶠ r in atTop, c' ≤ v (j + 1) r := by
      by_cases hh : j + 1 = m
      · exact ⟨c, hc, hh ▸ hgt⟩
      · have hk : j + 1 < m := by omega
        exact ⟨1, zero_lt_one, (ih (j + 1) hk (by omega)).1 1⟩
    obtain ⟨c', hc', hgt'⟩ := hnext
    obtain ⟨a, ha⟩ := eventually_atTop.1 hgt'
    have h1 : (1 : ℝ) ≤ max 1 a := le_max_left _ _
    have hg : ∀ r ≥ max 1 a, c' ≤ v (j + 1) r :=
      fun r hr => ha r ((le_max_right _ _).trans hr)
    obtain ⟨b, hb, hw⟩ := radial_slope (hl j hj) h1 hc' hg
    refine ⟨?_, eventually_atTop.2 ⟨b, ?_⟩⟩
    · intro C
      obtain ⟨t, ht, hC⟩ := radial_grows (hl j hj) h1 hc' hg C
      exact eventually_atTop.2 ⟨t, hC⟩
    · intro r hr
      have hr0 : 0 < r := by have := h1.trans (hb.trans hr); linarith
      have hh := (le_div_iff₀ (pow_pos hr0 d)).mp (hw r hr)
      linarith [pow_pos hr0 d]

theorem alternating_sign (j : ℕ) : (-1 : ℝ) ^ j = 1 ∨ (-1 : ℝ) ^ j = -1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rcases ih with h | h <;> rw [pow_succ, h] <;> norm_num

theorem radial_antitone_zero {d : ℕ} {f w g : ℝ → ℝ}
    (h : radialLink d f w (-g)) (hf : ContinuousOn f (Ici 0))
    (hw : ∀ r > 0, w r = -(∫ s in 0..r, s ^ d * g s))
    (hg : ∀ r ≥ 0, 0 ≤ g r) : AntitoneOn f (Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hf
  · intro r hr
    rw [interior_Ici] at hr
    exact (h.1 r hr).differentiableAt.differentiableWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    rw [(h.1 r hr).deriv, hw r hr]
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (intervalIntegral.integral_nonneg hr.le
        (fun s hs => mul_nonneg (pow_nonneg hs.1 _) (hg s hs.1)))) (pow_nonneg hr.le _)

theorem radial_nonincreasing {d m : ℕ} (hm : 0 < m) {p S : ℝ} (hp : 1 < p) (hS : 0 < S)
    (f w : ℕ → ℝ → ℝ)
    (hcont : ∀ j < m, ContinuousOn (f j) (Ici 0))
    (hl : ∀ j < m, radialLink d (f j) (w j) (-f (j + 1)))
    (hw : ∀ j < m, ∀ r > 0, w j r = -(∫ s in 0..r, s ^ d * f (j + 1) s))
    (h0 : ∀ r ≥ 0, 0 ≤ f 0 r) (hT : ∀ r ≥ 0, S * f 0 r ^ p ≤ f m r) :
    AntitoneOn (f 0) (Ici 0) := by
  let v (j : ℕ) (r : ℝ) := (-1 : ℝ) ^ j * f j r
  let q (j : ℕ) (r : ℝ) := (-1 : ℝ) ^ j * w j r
  have hv0 : v 0 = f 0 := by ext r; simp [v]
  have hv (j : ℕ) (hj : j < m) : radialLink d (v j) (q j) (v (j + 1)) := by
    simpa only [v, q, Pi.neg_apply, pow_succ, mul_neg, mul_one, neg_mul] using
      radial_scale (hl j hj) ((-1 : ℝ) ^ j)
  have hvn (j : ℕ) (hj : j < m) : radialLink d (-v j) (-q j) (-v (j + 1)) :=
    radialLink_neg (hv j hj)
  have hnotneg : ¬ radialLarge (-v 0) := by
    intro h
    obtain ⟨a, ha⟩ := eventually_atTop.1 (h 1)
    have h' := ha (max 0 a) (le_max_right _ _)
    rw [hv0, Pi.neg_apply] at h'
    linarith [h0 (max 0 a) (le_max_left _ _)]
  have hnotpos : ¬ radialLarge (v 0) := by
    intro h
    have htop : ∀ᶠ r in atTop, S ≤ f m r := by
      filter_upwards [h 1, eventually_ge_atTop (0 : ℝ)] with r hr hr0
      rw [hv0] at hr
      have hh := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hr (by linarith : 0 ≤ p)
      rw [Real.one_rpow] at hh
      exact (le_mul_of_one_le_right hS.le hh).trans (hT r hr0)
    rcases alternating_sign m with he | he
    · have htop' : ∀ᶠ r in atTop, S ≤ v m r := by simpa [v, he] using htop
      have hh := chain_eventual hv hS htop'
      have hfinite (k : ℕ) (hk : k ≤ m) :
          ∃ a ≥ (1 : ℝ), ∀ j < k, ∀ r ≥ a, 0 ≤ v j r ∧ 0 ≤ q j r := by
        induction k with
        | zero => exact ⟨1, le_rfl, by simp⟩
        | succ k ih =>
          obtain ⟨a, ha, hA⟩ := ih (by omega)
          have hK := hh k (by omega)
          obtain ⟨b, hb⟩ := eventually_atTop.1 ((hK.1 0).and hK.2)
          refine ⟨max a b, ha.trans (le_max_left _ _), ?_⟩
          intro j hj r hr
          by_cases h : j < k
          · exact hA j h r ((le_max_left _ _).trans hr)
          · have heq : j = k := by omega
            subst j
            exact hb r ((le_max_right _ _).trans hr)
      obtain ⟨a, ha, hA⟩ := hfinite m le_rfl
      apply no_radial_growth hm hp hS v q a ha hv hA
      · intro r hr
        simpa [v, he] using hT r (by linarith)
      · intro C
        obtain ⟨b, hb⟩ := eventually_atTop.1 (h C)
        exact ⟨max a b, le_max_left _ _, hb _ (le_max_right _ _)⟩
    · have htop' : ∀ᶠ r in atTop, S ≤ (-v m) r := by simpa [v, he] using htop
      exact hnotneg (chain_eventual hvn hS htop' 0 hm).1
  have hnonneg : ∀ j ≤ m, ∀ r ≥ 0, 0 ≤ f j r := by
    intro j hj
    induction hdist : m - j generalizing j with
    | zero =>
      have he : j = m := by omega
      subst j
      exact fun r hr => (mul_nonneg hS.le (Real.rpow_nonneg (h0 r hr) _)).trans (hT r hr)
    | succ k ih =>
      have hjm : j < m := by omega
      have hnext := ih (j + 1) (by omega) (by omega)
      have hanti := radial_antitone_zero (hl j hjm) (hcont j hjm) (hw j hjm) hnext
      intro r hr
      by_contra! hneg
      by_cases hj0 : j = 0
      · subst j; exact (not_lt_of_ge (h0 r hr)) hneg
      have hTj : ∀ᶠ s in atTop, f j s ≤ f j r :=
        (eventually_ge_atTop r).mono fun s hs => hanti hr (hr.trans hs) hs
      rcases alternating_sign j with he | he
      · have h' : ∀ᶠ s in atTop, -(f j r) ≤ (-v j) s := by
          filter_upwards [hTj] with s hs
          simpa [v, he] using neg_le_neg hs
        exact hnotneg (chain_eventual (fun i hi => hvn i (by omega))
          (neg_pos.mpr hneg) h' 0 (by omega)).1
      · have h' : ∀ᶠ s in atTop, -(f j r) ≤ v j s := by
          filter_upwards [hTj] with s hs
          simpa [v, he] using neg_le_neg hs
        exact hnotpos (chain_eventual (fun i hi => hv i (by omega))
          (neg_pos.mpr hneg) h' 0 (by omega)).1
  exact radial_antitone_zero (hl 0 hm) (hcont 0 hm) (hw 0 hm) (hnonneg 1 (by omega))

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem directional_deriv {f : E → ℝ} (hf : ContDiff ℝ 2 f) (v x : E) :
    HasFDerivAt (fun y => fderiv ℝ f y v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) x)) x := by
  have hh : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x (hh x).hasFDerivAt

theorem laplacian_fderiv (f : E → ℝ) (x : E) :
    Δ f x = ∑ i, fderiv ℝ (fderiv ℝ f) x (stdOrthonormalBasis ℝ E i)
        (stdOrthonormalBasis ℝ E i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  apply Finset.sum_congr rfl
  intro i hi
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_one_apply]
  rfl

theorem contDiff_lap {f : E → ℝ} {k : ℕ} (hf : ContDiff ℝ (↑(k + 2) : WithTop ℕ∞) f) :
    ContDiff ℝ (↑k : WithTop ℕ∞) (Δ f) := by
  have h₁ : ContDiff ℝ (↑(k + 1) : WithTop ℕ∞) (fderiv ℝ f) := by
    apply hf.fderiv_right
    norm_cast
  have h₂ : ContDiff ℝ (↑k : WithTop ℕ∞) (fderiv ℝ (fderiv ℝ f)) := by
    apply h₁.fderiv_right
    norm_cast
  simp only [show Δ f = fun x => _ from funext (laplacian_fderiv f)]
  let B := stdOrthonormalBasis ℝ E
  have hh (s : Finset _) :
      ContDiff ℝ (↑k : WithTop ℕ∞) (fun x => ∑ i ∈ s, fderiv ℝ (fderiv ℝ f) x (B i) (B i)) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (contDiff_const (c := (0 : ℝ)))
    | insert i s hi ih =>
      simpa only [Finset.sum_insert hi] using
        (((h₂.clm_apply (contDiff_const (c := B i))).clm_apply (contDiff_const (c := B i))).add ih)
  exact hh Finset.univ

end Euclidean

section EuclideanIntegration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

theorem fderiv_translate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : Differentiable ℝ f) (x y : E) :
    fderiv ℝ (fun z => f (x + z)) y = fderiv ℝ f (x + y) := by
  have hh := (hf (x + y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_add x)
  change fderiv ℝ (f ∘ HAdd.hAdd x) y = _
  simpa using hh.fderiv

theorem lap_translate {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x y : E) :
    Δ (fun z => f (x + z)) y = Δ f (x + y) := by
  rw [laplacian_fderiv, laplacian_fderiv]
  rw [show fderiv ℝ (fun z => f (x + z)) = fun z => fderiv ℝ f (x + z) from
    funext (fderiv_translate (hf.differentiable (by norm_num)) x)]
  rw [fderiv_translate ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num))]

theorem laplacian_ibp {f g : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g) :
    (∫ x, Δ f x * g x) =
      -(∫ x, ∑ i, fderiv ℝ f x (stdOrthonormalBasis ℝ E i) *
        fderiv ℝ g x (stdOrthonormalBasis ℝ E i)) := by
  let B := stdOrthonormalBasis ℝ E
  let D := fderiv ℝ (fderiv ℝ f)
  let f₁ (i : _) (x : E) := fderiv ℝ f x (B i)
  let f₂ (i : _) (x : E) := D x (B i) (B i)
  let g₁ (i : _) (x : E) := fderiv ℝ g x (B i)
  have hc₁ i : Continuous (f₁ i) := (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hc₂ i : Continuous (f₂ i) :=
    (((hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).clm_apply
      continuous_const).clm_apply continuous_const
  have hcg i : Continuous (g₁ i) := (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hsg i : HasCompactSupport (g₁ i) :=
    (hs.fderiv ℝ).comp_left (g := fun h : E →L[ℝ] ℝ => h (B i)) (by simp)
  have hi₁ i : Integrable (fun x => f₂ i x * g x) :=
    ((hc₂ i).mul hg.continuous).integrable_of_hasCompactSupport hs.mul_left
  have hi₂ i : Integrable (fun x => f₁ i x * g₁ i x) :=
    ((hc₁ i).mul (hcg i)).integrable_of_hasCompactSupport (hsg i).mul_left
  have hi₃ i : Integrable (fun x => f₁ i x * g x) :=
    ((hc₁ i).mul hg.continuous).integrable_of_hasCompactSupport hs.mul_left
  have hI i : (∫ x, f₁ i x * g₁ i x) = -(∫ x, f₂ i x * g x) := by
    exact integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.mul ℝ ℝ) (hi₁ i) (hi₂ i) (hi₃ i)
      (fun x _ => (directional_deriv hf (B i) x).hasLineDerivAt (B i))
      (fun x _ => ((hg.differentiable (by norm_num)) x).hasFDerivAt.hasLineDerivAt (B i))
  simp only [laplacian_fderiv, Finset.sum_mul]
  change (∫ x, ∑ i, f₂ i x * g x) = -(∫ x, ∑ i, f₁ i x * g₁ i x)
  rw [integral_finsetSum _ (fun i _ => hi₁ i), integral_finsetSum _ (fun i _ => hi₂ i)]
  simp only [hI, Finset.sum_neg_distrib, neg_neg]

end EuclideanIntegration

section SphericalMean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

abbrev UnitSphere (E : Type*) [NormedAddCommGroup E] :=
  ↥(Metric.sphere (0 : E) 1)

local instance : CompactSpace (UnitSphere E) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)

noncomputable def sphereMean (f : E → ℝ) (x : E) (r : ℝ) : ℝ :=
  ∫ z : UnitSphere E, f (x + r • (z : E)) ∂(volume : Measure E).toSphere

noncomputable def sphereSlope (f : E → ℝ) (x : E) (r : ℝ) : ℝ :=
  ∫ z : UnitSphere E, fderiv ℝ f (x + r • (z : E)) (z : E) ∂(volume : Measure E).toSphere

theorem sphere_integrable (f : UnitSphere E → ℝ) (hf : Continuous f) :
    Integrable f (volume : Measure E).toSphere :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem sphereMean_deriv {f : E → ℝ} (hf : ContDiff ℝ 1 f) (x : E) (r : ℝ) :
    HasDerivAt (sphereMean f x) (sphereSlope f x r) r := by
  let F : ℝ → UnitSphere E → ℝ := fun t z => f (x + t • (z : E))
  let G : ℝ → UnitSphere E → ℝ := fun t z => fderiv ℝ f (x + t • (z : E)) (z : E)
  have hc : Continuous (Function.uncurry G) :=
    ((hf.continuous_fderiv (by norm_num)).comp
      (continuous_const.add (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)))).clm_apply
      (continuous_subtype_val.comp continuous_snd)
  let s : Set ℝ := Icc (r - 1) (r + 1)
  have hs : s ∈ 𝓝 r := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ :
      IsCompact (s ×ˢ (univ : Set (UnitSphere E)))).exists_bound_of_continuousOn hc.continuousOn
  have hF (t : ℝ) : Continuous (F t) :=
    hf.continuous.comp (continuous_const.add (continuous_const.smul continuous_subtype_val))
  have hG : Continuous (G r) := hc.comp (continuous_const.prodMk continuous_id)
  show HasDerivAt (fun t => ∫ z, F t z ∂(volume : Measure E).toSphere)
    (∫ z, G r z ∂(volume : Measure E).toSphere) r
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
    (sphere_integrable (F r) (hF r)) hG.aestronglyMeasurable
    (Eventually.of_forall fun z t ht => hC (t, z) ⟨ht, mem_univ z⟩)
    (integrable_const C) ?_).2
  filter_upwards with z
  intro t ht
  have hline : HasDerivAt (fun s : ℝ => x + s • (z : E)) (z : E) t := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const (z : E)).const_add x
  exact ((hf.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt t hline

theorem sphereMean_continuous {f : E → ℝ} (hf : Continuous f) (x : E) :
    Continuous (sphereMean f x) := by
  have hc : Continuous (Function.uncurry (fun (t : ℝ) (z : UnitSphere E) => f (x + t • (z : E)))) :=
    hf.comp (continuous_const.add (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)))
  change Continuous (fun t : ℝ => ∫ z : UnitSphere E, f (x + t • (z : E)) ∂(volume : Measure E).toSphere)
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := (volume : Measure E).toSphere) hc
      (isCompact_univ : IsCompact (univ : Set (UnitSphere E))))

theorem sphereSlope_continuous {f : E → ℝ} (hf : ContDiff ℝ 1 f) (x : E) :
    Continuous (sphereSlope f x) := by
  have hc : Continuous (Function.uncurry (fun (t : ℝ) (z : UnitSphere E) =>
      fderiv ℝ f (x + t • (z : E)) (z : E))) :=
    ((hf.continuous_fderiv (by norm_num)).comp
      (continuous_const.add (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)))).clm_apply
      (continuous_subtype_val.comp continuous_snd)
  change Continuous (fun t : ℝ => ∫ z : UnitSphere E,
    fderiv ℝ f (x + t • (z : E)) (z : E) ∂(volume : Measure E).toSphere)
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := (volume : Measure E).toSphere) hc
      (isCompact_univ : IsCompact (univ : Set (UnitSphere E))))

theorem integral_radial [Nontrivial E] {H : E → ℝ} (hc : Continuous H) (hi : Integrable H) :
    (∫ y, H y) = ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) * sphereMean H 0 r := by
  let e := homeomorphUnitSphereProd E
  let μ := (volume : Measure E)
  let d := Module.finrank ℝ E - 1
  let F : UnitSphere E × Ioi (0 : ℝ) → ℝ := fun z => H ((z.2 : ℝ) • (z.1 : E))
  have hF : Continuous F :=
    hc.comp ((continuous_subtype_val.comp continuous_snd).smul (continuous_subtype_val.comp continuous_fst))
  have he := μ.measurePreserving_homeomorphUnitSphereProd
  have hFE : F ∘ e = fun y : ↥({0}ᶜ : Set E) => H (y : E) := by
    funext y
    change H (((e y).2 : ℝ) • ((e y).1 : E)) = H y
    rw [← homeomorphSphereProd_symm_apply_coe E 1 zero_lt_one]
    congr 1
    exact congrArg Subtype.val (e.symm_apply_apply y)
  have hcSet : MeasurableSet ({0}ᶜ : Set E) := (measurableSet_singleton 0).compl
  have hE := MeasurableEmbedding.subtype_coe hcSet
  have hmap : Measure.map (Subtype.val : ↥({0}ᶜ : Set E) → E)
      (Measure.comap Subtype.val μ) = μ.restrict ({0}ᶜ : Set E) := by
    ext s hs
    rw [Measure.map_apply measurable_subtype_coe hs,
      Measure.comap_apply Subtype.val hE.injective (fun t ht => hE.measurableSet_image' ht) μ
        (measurable_subtype_coe hs), Measure.restrict_apply hs]
    congr 1
    ext y
    simp [and_comm]
  have hsub : Integrable (fun y : ↥({0}ᶜ : Set E) => H (y : E)) (Measure.comap Subtype.val μ) := by
    exact hE.integrable_map_iff.mp (by rw [hmap]; exact hi.integrableOn)
  have hint : Integrable F (μ.toSphere.prod (Measure.volumeIoiPow d)) := by
    apply (he.integrable_comp hF.aestronglyMeasurable).1
    rwa [hFE]
  have hfull : μ.restrict ({0}ᶜ : Set E) = μ := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    simpa [μ] using (measure_singleton (μ := volume) (0 : E))
  calc
    (∫ y, H y) = ∫ y : ↥({0}ᶜ : Set E), H (y : E) ∂Measure.comap Subtype.val μ := by
      rw [integral_subtype_comap hcSet, hfull]
    _ = ∫ z, F z ∂μ.toSphere.prod (Measure.volumeIoiPow d) := by
      rw [← hFE]
      exact he.integral_comp e.measurableEmbedding F
    _ = ∫ r : Ioi (0 : ℝ), sphereMean H 0 r ∂Measure.volumeIoiPow d := by
      simp only [integral_prod_symm F hint, F, sphereMean, zero_add, μ]
    _ = _ := by
      unfold Measure.volumeIoiPow
      have hnn : Measurable (fun r : Ioi (0 : ℝ) => Real.toNNReal ((r : ℝ) ^ d)) := by
        fun_prop
      change (∫ r : Ioi (0 : ℝ), sphereMean H 0 r ∂(Measure.comap Subtype.val volume).withDensity
        (fun r : Ioi (0 : ℝ) => ↑(Real.toNNReal ((r : ℝ) ^ d)))) = _
      rw [integral_withDensity_eq_integral_smul hnn]
      have hEq : (fun r : Ioi (0 : ℝ) => Real.toNNReal ((r : ℝ) ^ d) • sphereMean H 0 r) =
          fun r : Ioi (0 : ℝ) => (r : ℝ) ^ d * sphereMean H 0 r := by
        funext r
        simp [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg r.property.le _)]
      rw [hEq]
      exact integral_subtype_comap (μ := (volume : Measure ℝ)) measurableSet_Ioi
        (fun r : ℝ => r ^ d * sphereMean H 0 r)

theorem sphere_flux [Nontrivial E] {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    ∀ r > 0, r ^ (Module.finrank ℝ E - 1) * sphereSlope f x r =
      ∫ s in 0..r, s ^ (Module.finrank ℝ E - 1) * sphereMean (Δ f) x s := by
  classical
  let d := Module.finrank ℝ E - 1
  let U := sphereMean (Δ f) x
  let W : ℝ → ℝ := fun r => r ^ d * sphereSlope f x r
  let P : ℝ → ℝ := fun r => ∫ s in 0..r, s ^ d * U s
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hlap : Continuous (Δ f) := (contDiff_lap (k := 0) hf).continuous
  have hU : Continuous U := sphereMean_continuous hlap x
  have hW : Continuous W := (continuous_id.pow d).mul (sphereSlope_continuous hf1 x)
  have hPc : Continuous fun s : ℝ => s ^ d * U s := (continuous_id.pow d).mul hU
  have hPd (r : ℝ) : HasDerivAt P (r ^ d * U r) r :=
    intervalIntegral.integral_hasDerivAt_right (hPc.intervalIntegrable _ _)
      hPc.stronglyMeasurable.stronglyMeasurableAtFilter hPc.continuousAt
  have hP : Continuous P := continuous_iff_continuousAt.mpr fun r => (hPd r).continuousAt
  have htest (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψs : HasCompactSupport ψ)
      (hψU : tsupport ψ ⊆ Ioi 0) : ∫ s, ψ s * (W s - P s) = 0 := by
    obtain ⟨b₀, hb₀⟩ := hψs.isCompact.isBounded.exists_norm_le
    let b := max 1 (b₀ + 1)
    have hb : 0 < b := zero_lt_one.trans_le (le_max_left _ _)
    have hψbig : ∀ s ≥ b, ψ s = 0 := by
      intro s hs
      by_contra hn
      have hh := hb₀ s (subset_tsupport _ hn)
      rw [Real.norm_eq_abs, abs_of_nonneg (hb.le.trans hs)] at hh
      have hb₁ : b₀ + 1 ≤ s := (le_max_right _ _).trans hs
      linarith
    have hψneg : ∀ s ≤ 0, ψ s = 0 := by
      intro s hs
      by_contra hn
      exact (not_lt_of_ge hs) (hψU (subset_tsupport _ hn))
    have hz : (tsupport ψ)ᶜ ∈ 𝓝 (0 : ℝ) :=
      (isClosed_closure : IsClosed (tsupport ψ)).isOpen_compl.mem_nhds fun h => (lt_irrefl (0 : ℝ)) (hψU h)
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.mp hz
    let χ : ℝ → ℝ := fun r => ∫ s in r..b, ψ s
    have hχd (r : ℝ) : HasDerivAt χ (-ψ r) r :=
      intervalIntegral.integral_hasDerivAt_left (hψ.continuous.intervalIntegrable _ _)
        hψ.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hψ.continuous.continuousAt
    have hχ : ContDiff ℝ 1 χ := by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun r => (hχd r).differentiableAt, ?_⟩
      simp only [show deriv χ = (-ψ) from funext fun r => (hχd r).deriv]
      exact hψ.continuous.neg
    have hχbig : ∀ s ≥ b, χ s = 0 := by
      intro s hs
      dsimp [χ]
      calc
        (∫ t in s..b, ψ t) = ∫ t in s..b, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_comm, uIcc_of_le hs] at ht
          exact hψbig t ht.1
        _ = _ := intervalIntegral.integral_zero
    let G : E → ℝ := fun y => χ ‖y‖
    have hGlocal : G =ᶠ[𝓝 (0 : E)] fun _ => χ 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : E) hε] with y hy
      have hy' : ‖y‖ < ε := by simpa [Metric.mem_ball, dist_zero_right] using hy
      have hzero : (∫ s in 0..‖y‖, ψ s) = 0 := by
        calc
          (∫ s in 0..‖y‖, ψ s) = ∫ s in 0..‖y‖, (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro s hs
            rw [uIcc_of_le (norm_nonneg y)] at hs
            by_contra hn
            apply hεs _ (subset_tsupport _ hn)
            simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg hs.1] using hs.2.trans_lt hy'
          _ = _ := intervalIntegral.integral_zero
      dsimp [G, χ]
      linarith only [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hψ.continuous.intervalIntegrable 0 ‖y‖) (hψ.continuous.intervalIntegrable ‖y‖ b), hzero]
    have hGc : ContDiff ℝ 1 G := by
      rw [contDiff_iff_contDiffAt]
      intro y
      by_cases hy : y = 0
      · subst y
        exact contDiffAt_const.congr_of_eventuallyEq hGlocal
      · exact hχ.contDiffAt.comp y (contDiffAt_norm ℝ hy)
    have hGs : HasCompactSupport G := by
      apply HasCompactSupport.intro (isCompact_closedBall (0 : E) b)
      intro y hy
      apply hχbig
      exact le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)
    let F : E → ℝ := fun y => f (x + y)
    have hF : ContDiff ℝ 2 F := hf.comp (contDiff_const.add contDiff_id)
    have hF' (y : E) : fderiv ℝ F y = fderiv ℝ f (x + y) :=
      fderiv_translate (hf.differentiable (by norm_num)) x y
    let B := stdOrthonormalBasis ℝ E
    let L : E → ℝ := fun y => Δ F y * G y
    let R : E → ℝ := fun y => ∑ i, fderiv ℝ F y (B i) * fderiv ℝ G y (B i)
    have hL : Continuous L := ((contDiff_lap (k := 0) hF).continuous).mul hGc.continuous
    have hR : Continuous R :=
      continuous_finsetSum _ (fun i _ =>
        ((hF.continuous_fderiv (by norm_num)).clm_apply continuous_const).mul
          ((hGc.continuous_fderiv (by norm_num)).clm_apply continuous_const))
    have hRs : HasCompactSupport R := by
      apply HasCompactSupport.intro (hGs.fderiv ℝ).isCompact
      intro y hy
      have hdy : fderiv ℝ G y = 0 := by
        by_contra hn
        exact hy (subset_tsupport _ hn)
      simp [R, hdy]
    have hleft := integral_radial hL (hL.integrable_of_hasCompactSupport hGs.mul_left)
    have hright := integral_radial hR (hR.integrable_of_hasCompactSupport hRs)
    have hsL (r : ℝ) (hr : 0 < r) : sphereMean L 0 r = χ r * U r := by
      dsimp only [U, sphereMean]
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      have hz1 : ‖(z : E)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using z.property
      simp [L, F, G, lap_translate hf, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hz1, mul_comm]
    have hsR (r : ℝ) (hr : 0 < r) : sphereMean R 0 r = -ψ r * sphereSlope f x r := by
      unfold sphereMean sphereSlope
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      have hz1 : ‖(z : E)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using z.property
      have hnorm : ‖r • (z : E)‖ = r := by simp [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hz1]
      have hnormD : HasFDerivAt (fun y : E => ‖y‖)
          (innerSL ℝ (z : E)) (r • (z : E)) := by
        have hsq := (hasFDerivAt_id (r • (z : E))).norm_sq
        have hsqpos : 0 < ‖r • (z : E)‖ ^ 2 := by rw [hnorm]; positivity
        have hsqrt := (Real.hasDerivAt_sqrt hsqpos.ne').comp_hasFDerivAt (r • (z : E)) hsq
        have hfun : ((fun t : ℝ => √t) ∘ fun y : E => ‖id y‖ ^ 2) = (fun y : E => ‖y‖) := by
          funext y
          exact Real.sqrt_sq (norm_nonneg y)
        have hder : (1 / (2 * √(‖r • (z : E)‖ ^ 2)) : ℝ) •
            (2 • (innerSL ℝ) (id (r • (z : E))) ∘SL ContinuousLinearMap.id ℝ E) =
            innerSL ℝ (z : E) := by
          ext y
          simp [hnorm, Real.sqrt_sq hr.le, inner_smul_left, hr.ne'] <;> field_simp <;> ring
        rw [hfun, hder] at hsqrt
        exact hsqrt
      have hGD := (hχd ‖r • (z : E)‖).comp_hasFDerivAt (r • (z : E)) hnormD
      have hdG : fderiv ℝ G (r • (z : E)) = (-ψ r) • innerSL ℝ (z : E) := by
        change fderiv ℝ (χ ∘ norm) (r • (z : E)) = _
        simpa only [hnorm] using hGD.fderiv
      simp only [zero_add, R, hF', hdG, ContinuousLinearMap.smul_apply, smul_eq_mul]
      calc
        _ = ∑ i, (-ψ r) * fderiv ℝ f (x + r • (z : E))
            ((B.repr (z : E)).ofLp i • B i) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [map_smul, B.repr_apply_apply]
          simp [real_inner_comm, mul_assoc, mul_comm, mul_left_comm]
        _ = _ := by rw [← Finset.mul_sum, ← map_sum, B.sum_repr]
    have hIBP := laplacian_ibp hF hGc hGs
    change (∫ y, L y) = -(∫ y, R y) at hIBP
    rw [hleft, hright] at hIBP
    have hident : (∫ r in Ioi (0 : ℝ), r ^ d * (χ r * U r)) =
        ∫ r in Ioi (0 : ℝ), ψ r * W r := by
      have hL' : (∫ r in Ioi (0 : ℝ), r ^ d * sphereMean L 0 r) =
          ∫ r in Ioi (0 : ℝ), r ^ d * (χ r * U r) :=
        setIntegral_congr_fun measurableSet_Ioi fun r hr => by rw [hsL r hr]
      have hR' : -(∫ r in Ioi (0 : ℝ), r ^ d * sphereMean R 0 r) =
          ∫ r in Ioi (0 : ℝ), ψ r * W r := by
        rw [← integral_neg]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        change -(r ^ d * sphereMean R 0 r) = ψ r * W r
        rw [hsR r hr]
        dsimp [W]
        ring
      exact hL'.symm.trans (hIBP.trans hR')
    have I (q : ℝ → ℝ) (hq : ∀ r > b, q r = 0) :
        (∫ r in Ioi (0 : ℝ), q r) = ∫ r in 0..b, q r := by
      rw [intervalIntegral.integral_of_le hb.le]
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
      congr 1
      funext r
      by_cases hr : 0 < r
      · by_cases hrb : r ≤ b
        · rw [indicator_of_mem (show r ∈ Ioi 0 from hr), indicator_of_mem (show r ∈ Ioc 0 b from ⟨hr, hrb⟩)]
        · rw [indicator_of_mem (show r ∈ Ioi 0 from hr), indicator_of_notMem (show r ∉ Ioc 0 b from fun h => hrb h.2)]
          exact hq r (lt_of_not_ge hrb)
      · rw [indicator_of_notMem (show r ∉ Ioi 0 from hr), indicator_of_notMem (show r ∉ Ioc 0 b from fun h => hr h.1)]
    rw [I _ (fun r hr => by rw [hχbig r hr.le]; ring),
      I _ (fun r hr => by rw [hψbig r hr.le]; ring)] at hident
    have hprim := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := 0) (b := b)
      hP.continuousOn hχ.continuous.continuousOn
      (fun r _ => hPd r) (fun r _ => hχd r)
      (hPc.intervalIntegrable _ _) (hψ.continuous.neg.intervalIntegrable _ _)
    have hP0 : P 0 = 0 := by simp [P]
    simp only [hP0, hχbig b le_rfl, mul_zero, zero_mul, sub_zero, zero_sub] at hprim
    have hψP : (∫ r in 0..b, ψ r * P r) = ∫ r in 0..b, r ^ d * (χ r * U r) := by
      have h₁ : (∫ r in 0..b, P r * (-ψ r)) = -(∫ r in 0..b, ψ r * P r) := by
        rw [← intervalIntegral.integral_neg]
        apply intervalIntegral.integral_congr
        intro r hr
        ring
      have h₂ : (∫ r in 0..b, (r ^ d * U r) * χ r) = ∫ r in 0..b, r ^ d * (χ r * U r) := by
        apply intervalIntegral.integral_congr
        intro r hr
        ring
      rw [h₁, h₂] at hprim
      exact neg_injective hprim
    have hWi : IntervalIntegrable (fun r => ψ r * W r) volume 0 b :=
      (hψ.continuous.mul hW).intervalIntegrable 0 b
    have hPi : IntervalIntegrable (fun r => ψ r * P r) volume 0 b :=
      (hψ.continuous.mul hP).intervalIntegrable 0 b
    have hzero : (∫ r in 0..b, ψ r * (W r - P r)) = 0 := by
      calc
        _ = ∫ r in 0..b, ψ r * W r - ψ r * P r := by simp_rw [mul_sub]
        _ = (∫ r in 0..b, ψ r * W r) - (∫ r in 0..b, ψ r * P r) :=
          intervalIntegral.integral_sub hWi hPi
        _ = 0 := by rw [hψP, hident, sub_self]
    rw [← hzero, intervalIntegral.integral_of_le hb.le]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro r hr
    by_cases hr0 : r ≤ 0
    · simp [hψneg r hr0]
    · have hbr : b < r := lt_of_not_ge fun h => hr ⟨lt_of_not_ge hr0, h⟩
      simp [hψbig r hbr.le]
  have hae := isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((hW.sub hP).locallyIntegrable.locallyIntegrableOn (s := Ioi (0 : ℝ)))
    (fun g hg hs hU => htest g hg hs hU)
  have ha : (fun r : ℝ => max r 0 * (W r - P r)) =ᵐ[volume] (0 : ℝ → ℝ) := by
    filter_upwards [hae] with r hr
    by_cases h : 0 < r
    · have hzero : W r - P r = 0 := hr h
      simp [hzero]
    · simp [max_eq_right (le_of_not_gt h)]
  have heq := (Continuous.ae_eq_iff_eq volume
    ((continuous_id.max continuous_const).mul (hW.sub hP)) continuous_const).mp ha
  intro r hr
  have h := congrFun heq r
  have hr' : max r 0 = r := max_eq_left hr.le
  change max r 0 * (W r - P r) = 0 at h
  rw [hr', mul_eq_zero] at h
  exact sub_eq_zero.mp (h.resolve_left hr.ne')

theorem sphere_radialLink [Nontrivial E] {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    radialLink (Module.finrank ℝ E - 1) (sphereMean f x)
      (fun r => r ^ (Module.finrank ℝ E - 1) * sphereSlope f x r)
      (sphereMean (Δ f) x) := by
  constructor
  · intro r hr
    have h := sphereMean_deriv (hf.of_le (by norm_num)) x r
    rwa [mul_div_cancel_left₀ _ (pow_ne_zero _ hr.ne')]
  · intro r hr
    have hc : Continuous fun s : ℝ => s ^ (Module.finrank ℝ E - 1) * sphereMean (Δ f) x s :=
      (continuous_id.pow _).mul (sphereMean_continuous (contDiff_lap (k := 0) hf).continuous x)
    refine (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 r)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact sphere_flux hf x s hs

theorem sphereMean_neg (f : E → ℝ) (x : E) (r : ℝ) :
    sphereMean (-f) x r = -sphereMean f x r := by
  simp [sphereMean, integral_neg]

theorem sphereMean_power [Nontrivial E] {p : ℝ} (hp : 1 < p)
    {f : E → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) (x : E) :
    ∃ C : ℝ, 0 < C ∧ ∀ r, C * (sphereMean f x r) ^ p ≤
      sphereMean (fun y => (f y) ^ p) x r := by
  let μ := (volume : Measure E).toSphere
  let M := μ univ
  have hM : M ≠ 0 := by
    intro h
    apply Measure.toSphere_ne_zero (volume : Measure E)
    ext s hs
    have hh : μ s ≤ M := measure_mono (subset_univ s)
    simp only [h, nonpos_iff_eq_zero] at hh
    simpa [μ] using hh
  have hMt : M ≠ ⊤ := measure_ne_top μ univ
  let ν : Measure (UnitSphere E) := M⁻¹ • μ
  haveI : IsProbabilityMeasure ν := ⟨by
    simp only [ν, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hM hMt⟩
  let S : ℝ := M.toReal
  have hS : 0 < S := ENNReal.toReal_pos hM hMt
  refine ⟨S * (S⁻¹) ^ p, by positivity, ?_⟩
  intro r
  let g : UnitSphere E → ℝ := fun z => f (x + r • (z : E))
  have hg : Continuous g := hf.comp (continuous_const.add (continuous_const.smul continuous_subtype_val))
  have hgp : Continuous fun z => (g z) ^ p := hg.rpow_const (fun _ => Or.inr (by linarith))
  have hI : ∀ {g : UnitSphere E → ℝ}, Continuous g → Integrable g ν := by
    intro g hg
    exact hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hJ := (convexOn_rpow hp.le).map_integral_le
    (μ := ν) (f := g) (Real.continuous_rpow_const (by linarith)).continuousOn isClosed_Ici
      (Eventually.of_forall fun z => hn _) (hI hg) (hI hgp)
  simp only [ν, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul] at hJ
  change (S⁻¹ * sphereMean f x r) ^ p ≤ S⁻¹ * sphereMean (fun y => (f y) ^ p) x r at hJ
  have hgn : 0 ≤ sphereMean f x r := integral_nonneg (fun z => hn _)
  rw [Real.mul_rpow (inv_nonneg.mpr hS.le) hgn] at hJ
  calc
    _ = S * ((S⁻¹) ^ p * (sphereMean f x r) ^ p) := by ring
    _ ≤ S * (S⁻¹ * sphereMean (fun y => (f y) ^ p) x r) := mul_le_mul_of_nonneg_left hJ hS.le
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hS.ne', one_mul]

theorem sphereMean_pos [Nontrivial E] {f : E → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (x : E) {y : E} (hy : 0 < f y) (hxy : y ≠ x) :
    0 < sphereMean f x ‖y - x‖ := by
  let r := ‖y - x‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  let z : UnitSphere E := ⟨r⁻¹ • (y - x), by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    change r⁻¹ * r = 1
    exact inv_mul_cancel₀ hr.ne'⟩
  let g : UnitSphere E → ℝ := fun z => f (x + r • (z : E))
  have hg : Continuous g := hf.comp (continuous_const.add (continuous_const.smul continuous_subtype_val))
  have hgz : 0 < g z := by
    dsimp [g, z]
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    simpa [add_comm] using hy
  apply (integral_pos_iff_support_of_nonneg (fun z => hn _) (sphere_integrable g hg)).2
  have ho : IsOpen (support g) := by
    change IsOpen (g ⁻¹' {t : ℝ | t ≠ 0})
    exact isOpen_ne.preimage hg
  exact ho.measure_pos _ ⟨z, ne_of_gt hgz⟩

end SphericalMean

end OMA.Mo447342

open OMA.Mo447342

theorem OMA.solution : type_of% @OMA.S_mo_447342.main := by
  intro n m hnm u hu x
  rcases hnm with ⟨hn, hm⟩
  rcases hu with ⟨hu₀, hune, huc, hueq⟩
  by_contra hx
  have hxzero : u x = 0 := le_antisymm (le_of_not_gt hx) (hu₀ x)
  obtain ⟨y, hy⟩ : ∃ y, 0 < u y := by
    by_contra h
    apply hune
    funext y
    exact le_antisymm (le_of_not_gt (fun hy => h ⟨y, hy⟩)) (hu₀ y)
  let E := EuclideanSpace ℝ (Fin n)
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let V (j : ℕ) : E → ℝ := ((fun v : E → ℝ => -(Δ v))^[j]) u
  have hV0 : V 0 = u := rfl
  have hVs (j : ℕ) : V (j + 1) = -(Δ (V j)) := by
    simp [V, Function.iterate_succ_apply']
  have hV (j : ℕ) (hj : j ≤ m) : ContDiff ℝ (↑(2 * (m - j)) : WithTop ℕ∞) (V j) := by
    induction j with
    | zero => simpa [hV0] using huc
    | succ j ih =>
      have he : 2 * (m - j) = 2 * (m - (j + 1)) + 2 := by omega
      have hh := ih (by omega : j ≤ m)
      rw [he] at hh
      rw [hVs]
      exact (contDiff_lap hh).neg
  have hV₂ (j : ℕ) (hj : j < m) : ContDiff ℝ 2 (V j) := by
    apply (hV j hj.le).of_le
    exact_mod_cast (show 2 ≤ 2 * (m - j) by omega)
  let p : ℝ := 1 + 4 * (m : ℝ) / ((n : ℝ) - 2 * (m : ℝ))
  have hden : 0 < (n : ℝ) - 2 * (m : ℝ) := by
    have hh : (2 : ℝ) * (m : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  have hp : 1 < p := by
    dsimp [p]
    have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    linarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hm') hden]
  have hpow : V m = fun y => (u y) ^ p := by
    funext y
    have hh := hueq y
    change V m y = _ at hh
    rw [abs_of_nonneg (hu₀ y)] at hh
    rcases (hu₀ y).eq_or_lt with he | he
    · simp [← he, hh, Real.zero_rpow (show p ≠ 0 by linarith)]
    · rw [hh]
      dsimp [p]
      rw [Real.rpow_add he, Real.rpow_one, mul_comm]
  let d := Module.finrank ℝ E - 1
  let A (j : ℕ) := sphereMean (V j) x
  let W (j : ℕ) (r : ℝ) := r ^ d * sphereSlope (V j) x r
  have hchange (j : ℕ) : sphereMean (Δ (V j)) x = - A (j + 1) := by
    ext r
    simp [A, hVs, sphereMean_neg]
  have hlink (j : ℕ) (hj : j < m) : radialLink d (A j) (W j) (-A (j + 1)) := by
    rw [← hchange]
    exact sphere_radialLink (hV₂ j hj) x
  have hflux (j : ℕ) (hj : j < m) (r : ℝ) (hr : 0 < r) :
      W j r = -(∫ s in 0..r, s ^ d * A (j + 1) s) := by
    have hh := sphere_flux (hV₂ j hj) x r hr
    rw [hchange j] at hh
    simp only [Pi.neg_apply, mul_neg, intervalIntegral.integral_neg] at hh
    exact hh
  obtain ⟨C, hC, hTop⟩ := sphereMean_power hp huc.continuous hu₀ x
  have hA₀ : A 0 = sphereMean u x := by
    change sphereMean (V 0) x = _
    rw [hV0]
  have hA₀0 : A 0 0 = 0 := by simp [hA₀, sphereMean, hxzero]
  have hanti := radial_nonincreasing (show 0 < m by omega) hp hC A W
    (fun j hj => (sphereMean_continuous (hV j hj.le).continuous x).continuousOn)
    hlink hflux (fun r _ => by rw [hA₀]; exact integral_nonneg (fun z => hu₀ _))
    (fun r _ => by
      change C * A 0 r ^ p ≤ sphereMean (V m) x r
      rw [hA₀, hpow]
      exact hTop r)
  have hyx : y ≠ x := by
    intro he
    subst y
    linarith
  have hpositive := sphereMean_pos huc.continuous hu₀ x hy hyx
  have hle : A 0 ‖y - x‖ ≤ A 0 0 :=
    hanti (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (norm_nonneg _) (norm_nonneg _)
  rw [hA₀0, hA₀] at hle
  exact (not_lt_of_ge hle) hpositive
