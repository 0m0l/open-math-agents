import OMAStatements.S_mo_435127
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_435127

theorem OMA.x244w3_V_one {K : Type} [Field K] (V : K → ℤ)
    (hV : ∀ x y : K, x ≠ 0 → y ≠ 0 → V (x * y) = V x + V y) : V 1 = 0 := by
  have := hV 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at this
  omega

theorem OMA.x244w3_V_inv {K : Type} [Field K] (V : K → ℤ)
    (hV : ∀ x y : K, x ≠ 0 → y ≠ 0 → V (x * y) = V x + V y) (x : K) (hx : x ≠ 0) :
    V x⁻¹ = - V x := by
  have := hV x x⁻¹ hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, OMA.x244w3_V_one V hV] at this
  omega

theorem OMA.x244w3_V_neg {K : Type} [Field K] (V : K → ℤ)
    (hV : ∀ x y : K, x ≠ 0 → y ≠ 0 → V (x * y) = V x + V y) (x : K) (hx : x ≠ 0) :
    V (-x) = V x := by
  have h1 := hV (-1) (-1) (by norm_num) (by norm_num)
  rw [neg_one_mul, neg_neg, OMA.x244w3_V_one V hV] at h1
  have h2 := hV (-1) x (by norm_num) hx
  rw [neg_one_mul] at h2
  omega

theorem OMA.x244w3_V_zpow {K : Type} [Field K] (V : K → ℤ)
    (hV : ∀ x y : K, x ≠ 0 → y ≠ 0 → V (x * y) = V x + V y) (π : K) (hπ : π ≠ 0)
    (h1 : V π = 1) : ∀ k : ℤ, V (π ^ k) = k := by
  intro k
  induction k using Int.induction_on with
  | zero => rw [zpow_zero, OMA.x244w3_V_one V hV]
  | succ i ih =>
    rw [zpow_add_one₀ hπ, hV _ _ (zpow_ne_zero _ hπ) hπ, ih, h1]
  | pred i ih =>
    rw [zpow_sub_one₀ hπ, hV _ _ (zpow_ne_zero _ hπ) (inv_ne_zero hπ), ih,
      OMA.x244w3_V_inv V hV π hπ, h1]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_435127.main := by
  intro K L _ _ _ v w π R hπ hvπ hRπ hRu hRmul a ha
  have hRa : R a = v.val a := by
    obtain ⟨k, hk⟩ : ∃ k, v.val a = k := ⟨_, rfl⟩
    have hpk : π ^ k ≠ 0 := zpow_ne_zero _ hπ
    have hpk' : π ^ (-k) ≠ 0 := zpow_ne_zero _ hπ
    have hu0 : a * π ^ (-k) ≠ 0 := mul_ne_zero ha hpk'
    have hau : a = (a * π ^ (-k)) * π ^ k := by
      rw [mul_assoc, ← zpow_add₀ hπ]; simp
    have hvu : v.val (a * π ^ (-k)) = 0 := by
      rw [v.mul _ _ ha hpk', OMA.x244w3_V_zpow v.val v.mul π hπ hvπ, hk]; ring
    rw [hk, hau, hRmul _ _ hu0 hpk, hRu _ hu0 hvu, OMA.x244w3_V_zpow R hRmul π hπ hRπ]
    ring
  refine ⟨hRa, ?_⟩
  intro r e hr hspan h2 hw2 he hwe
  rw [hRa]
  have hι0 : ∀ x : K, x ≠ 0 → algebraMap K L x ≠ 0 := fun x hx => (map_ne_zero _).mpr hx
  have hr0 : r ≠ 0 := by
    intro h
    rw [h] at hr
    exact hι0 a ha (by rw [← hr]; ring)
  have hwr : 2 * w.val r = e * v.val a := by
    have := w.mul r r hr0 hr0
    rw [← sq, hr, hwe a ha] at this
    linarith
  have hw1 : w.val 1 = 0 := OMA.x244w3_V_one w.val w.mul
  constructor
  · rintro ⟨m, hm⟩
    by_contra hne
    have he2 : 2 ≤ e := by omega
    have hnd : ∀ t : ℤ, e * t ≠ 1 := by
      intro t ht
      have hd : e ∣ 1 := ⟨t, ht.symm⟩
      have := Int.le_of_dvd one_pos hd
      omega
    have hwr' : w.val r = e * m := by
      have : 2 * w.val r = 2 * (e * m) := by rw [hwr, hm]; ring
      linarith
    obtain ⟨b, hb0, hwb⟩ := w.uniformizer
    obtain ⟨x, y, hxy⟩ := hspan b
    by_cases hx : x = 0
    · have hy : y ≠ 0 := by
        rintro rfl
        apply hb0
        rw [hxy, hx]; simp
      rw [hxy, hx, map_zero, zero_add, w.mul _ _ (hι0 y hy) hr0, hwe y hy, hwr'] at hwb
      exact hnd (v.val y + m) (by rw [← hwb]; ring)
    by_cases hy : y = 0
    · rw [hxy, hy, map_zero, zero_mul, add_zero, hwe x hx] at hwb
      exact hnd _ hwb
    set X := algebraMap K L x with hXdef
    set Y := algebraMap K L y * r with hYdef
    have hX0 : X ≠ 0 := hι0 x hx
    have hY0 : Y ≠ 0 := mul_ne_zero (hι0 y hy) hr0
    have hwX : w.val X = e * v.val x := hwe x hx
    have hwY : w.val Y = e * (v.val y + m) := by
      rw [hYdef, w.mul _ _ (hι0 y hy) hr0, hwe y hy, hwr']; ring
    have hXY : w.val X = w.val Y := by
      by_contra hne'
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · have h := w.sub X (-Y) hX0 (neg_ne_zero.mpr hY0)
          (by rw [OMA.x244w3_V_neg w.val w.mul Y hY0]; exact hlt)
        rw [sub_neg_eq_add, ← hxy, hwb, hwX] at h
        exact hnd _ h.2.symm
      · have h := w.sub Y (-X) hY0 (neg_ne_zero.mpr hX0)
          (by rw [OMA.x244w3_V_neg w.val w.mul X hX0]; exact hlt)
        rw [sub_neg_eq_add, add_comm, ← hxy, hwb, hwY] at h
        exact hnd _ h.2.symm
    set z := Y * X⁻¹ with hz
    have hz0 : z ≠ 0 := mul_ne_zero hY0 (inv_ne_zero hX0)
    have hbz : b = X * (1 + z) := by
      rw [hxy, hz]; field_simp
    have h1z0 : 1 + z ≠ 0 := by
      intro h; apply hb0; rw [hbz, h, mul_zero]
    have hw1z : w.val (1 + z) = 1 - e * v.val x := by
      have := w.mul _ _ hX0 h1z0
      rw [← hbz, hwb, hwX] at this
      linarith
    have hwz : w.val z = 0 := by
      rw [hz, w.mul _ _ hY0 (inv_ne_zero hX0), OMA.x244w3_V_inv w.val w.mul X hX0, ← hXY]
      ring
    have hpos : 0 < w.val (1 + z) := by
      by_contra hle
      have hne0 : w.val (1 + z) ≠ 0 := by
        rw [hw1z]; intro h0; exact hnd (v.val x) (by linarith)
      have hlt : w.val (1 + z) < w.val z := by omega
      have h := w.sub (1 + z) z h1z0 hz0 hlt
      rw [add_sub_cancel_right, hw1] at h
      omega
    have h2' := w.sub 2 (1 + z) h2 h1z0 (by rw [hw2]; exact hpos)
    have e1 : (2 : L) - (1 + z) = 1 - z := by ring
    rw [e1, hw2] at h2'
    have hprod : (1 - z) * (1 + z) = algebraMap K L (1 - y ^ 2 * a / x ^ 2) := by
      rw [map_sub, map_one, map_div₀, map_mul, map_pow, map_pow, ← hr, hz, hYdef, hXdef]
      have hx' : algebraMap K L x ≠ 0 := hι0 x hx
      field_simp
      ring
    have hc0 : (1 - y ^ 2 * a / x ^ 2) ≠ 0 := by
      intro h0
      have := mul_ne_zero h2'.1 h1z0
      rw [hprod, h0, map_zero] at this
      exact this rfl
    have hfin := w.mul _ _ h2'.1 h1z0
    rw [hprod, hwe _ hc0, h2'.2, hw1z] at hfin
    exact hnd (v.val (1 - y ^ 2 * a / x ^ 2) + v.val x) (by rw [mul_add]; linarith)
  · rintro rfl
    exact ⟨w.val r, by linarith⟩
