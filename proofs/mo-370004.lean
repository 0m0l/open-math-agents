import OMAStatements.S_mo_370004

namespace OMA.P_mo_370004

open OMA.S_mo_370004

variable {n : ℕ} (a b c : Fin n → ℝ)

/-- The affine function whose zero set is line `i`. -/
def F (i : Fin n) (p : ℝ × ℝ) : ℝ := a i * p.1 + b i * p.2 - c i

/-- The intersection of the closed sides selected by the signs `s`. -/
def Reg (s : Fin n → ℝ) : Set (ℝ × ℝ) := {p | ∀ i, s i * F a b c i p ≤ 0}

/-- Coordinate along line `i`. -/
def Tc (i : Fin n) (p : ℝ × ℝ) : ℝ := a i * p.2 - b i * p.1

lemma F_add (i : Fin n) (p d : ℝ × ℝ) (t : ℝ) :
    F a b c i (p + t • d) = F a b c i p + t * (a i * d.1 + b i * d.2) := by
  simp only [F, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma F_lerp (i : Fin n) (p q : ℝ × ℝ) (t : ℝ) :
    F a b c i (p + t • (q - p)) = (1 - t) * F a b c i p + t * F a b c i q := by
  simp only [F, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul]; ring

lemma sgn_ne {s : ℝ} (h : s = 1 ∨ s = -1) : s ≠ 0 := by
  rcases h with h | h <;> rw [h] <;> norm_num

lemma sgn_sq {s : ℝ} (h : s = 1 ∨ s = -1) : s * s = 1 := by
  rcases h with h | h <;> rw [h] <;> norm_num

lemma eq_zero_of_sgn {s x : ℝ} (h : s = 1 ∨ s = -1) (hx : s * x = 0) : x = 0 :=
  (mul_eq_zero.mp hx).resolve_left (sgn_ne h)

lemma inter_unique {i j : Fin n} (hD : a i * b j - a j * b i ≠ 0) {z w : ℝ × ℝ}
    (hzi : F a b c i z = 0) (hzj : F a b c j z = 0) (hwi : F a b c i w = 0)
    (hwj : F a b c j w = 0) : z = w := by
  simp only [F] at hzi hzj hwi hwj
  have h1 : (a i * b j - a j * b i) * (z.1 - w.1) = 0 := by
    linear_combination b j * hzi - b j * hwi - b i * hzj + b i * hwj
  have h2 : (a i * b j - a j * b i) * (z.2 - w.2) = 0 := by
    linear_combination a i * hzj - a i * hwj - a j * hzi + a j * hwi
  have e1 := (mul_eq_zero.mp h1).resolve_left hD
  have e2 := (mul_eq_zero.mp h2).resolve_left hD
  exact Prod.ext (by linarith) (by linarith)

lemma exists_inter {i j : Fin n} (hD : a i * b j - a j * b i ≠ 0) :
    ∃ p, F a b c i p = 0 ∧ F a b c j p = 0 := by
  refine ⟨((c i * b j - c j * b i) / (a i * b j - a j * b i),
    (a i * c j - a j * c i) / (a i * b j - a j * b i)), ?_, ?_⟩ <;>
  · simp only [F]
    rw [mul_div_assoc', mul_div_assoc', ← add_div, sub_eq_zero, div_eq_iff hD]
    ring

/-- Moving from a point of a bounded region along a direction, some constraint whose value grows
along the direction becomes tight. -/
lemma ray (s : Fin n → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) (hB : Bornology.IsBounded (Reg a b c s))
    {z0 : ℝ × ℝ} (hz0 : z0 ∈ Reg a b c s) (d : ℝ × ℝ) (hd : d ≠ 0) :
    ∃ k, 0 < s k * (a k * d.1 + b k * d.2) ∧ ∃ t : ℝ,
      z0 + t • d ∈ Reg a b c s ∧ F a b c k (z0 + t • d) = 0 := by
  have e : ∀ l t, s l * F a b c l (z0 + t • d) =
      s l * F a b c l z0 + t * (s l * (a l * d.1 + b l * d.2)) := by
    intro l t; rw [F_add]; ring
  by_cases hU : ∃ k, 0 < s k * (a k * d.1 + b k * d.2)
  · obtain ⟨k0, hk0⟩ := hU
    have hne : (Finset.univ.filter (fun k => 0 < s k * (a k * d.1 + b k * d.2))).Nonempty :=
      ⟨k0, by simp [hk0]⟩
    obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image _
      (fun k => -(s k * F a b c k z0) / (s k * (a k * d.1 + b k * d.2))) hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hmin
    have ht0 : 0 ≤ -(s k * F a b c k z0) / (s k * (a k * d.1 + b k * d.2)) :=
      div_nonneg (by linarith [hz0 k]) hk.le
    refine ⟨k, hk, -(s k * F a b c k z0) / (s k * (a k * d.1 + b k * d.2)), ?_, ?_⟩
    · intro l
      rw [e]
      by_cases hl : 0 < s l * (a l * d.1 + b l * d.2)
      · have h1 := hmin l hl
        rw [le_div_iff₀ hl] at h1
        linarith
      · push Not at hl
        have := mul_nonpos_of_nonneg_of_nonpos ht0 hl
        linarith [hz0 l]
    · apply eq_zero_of_sgn (hs k)
      rw [e, div_mul_cancel₀ _ hk.ne']
      ring
  · push Not at hU
    exfalso
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hB
    have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd
    have hCz := hC z0 hz0
    have ht0 : 0 ≤ (C + ‖z0‖ + 1) / ‖d‖ :=
      div_nonneg (by linarith [norm_nonneg z0]) hdpos.le
    have hmem : z0 + ((C + ‖z0‖ + 1) / ‖d‖) • d ∈ Reg a b c s := by
      intro l
      rw [e]
      have := mul_nonpos_of_nonneg_of_nonpos ht0 (hU l)
      linarith [hz0 l]
    have h1 := hC _ hmem
    have h2 : ‖((C + ‖z0‖ + 1) / ‖d‖) • d‖ = C + ‖z0‖ + 1 := by
      rw [norm_smul, Real.norm_of_nonneg ht0]; field_simp
    have h3 : ‖((C + ‖z0‖ + 1) / ‖d‖) • d‖ ≤
        ‖z0 + ((C + ‖z0‖ + 1) / ‖d‖) • d‖ + ‖z0‖ := by
      calc ‖((C + ‖z0‖ + 1) / ‖d‖) • d‖
          = ‖(z0 + ((C + ‖z0‖ + 1) / ‖d‖) • d) - z0‖ := by congr 1; abel
        _ ≤ ‖z0 + ((C + ‖z0‖ + 1) / ‖d‖) • d‖ + ‖z0‖ := norm_sub_le _ _
    linarith

/-- A bounded region meeting line `m` contains two crossing points of line `m` with two
different other lines. -/
lemma two_cross (s : Fin n → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hB : Bornology.IsBounded (Reg a b c s)) {m : Fin n} (hm : a m ≠ 0 ∨ b m ≠ 0)
    {z0 : ℝ × ℝ} (hz0 : z0 ∈ Reg a b c s) (hzm : F a b c m z0 = 0) :
    ∃ k1 k2, k1 ≠ k2 ∧ k1 ≠ m ∧ k2 ≠ m ∧
      (∃ z ∈ Reg a b c s, F a b c m z = 0 ∧ F a b c k1 z = 0) ∧
      (∃ z ∈ Reg a b c s, F a b c m z = 0 ∧ F a b c k2 z = 0) := by
  have hd : ((-b m, a m) : ℝ × ℝ) ≠ 0 := by
    intro h
    have h1 : -b m = 0 := congrArg Prod.fst h
    have h2 : a m = 0 := congrArg Prod.snd h
    rcases hm with hm | hm
    · exact hm h2
    · exact hm (by linarith)
  have hd' : ((b m, -a m) : ℝ × ℝ) ≠ 0 := by
    intro h
    have h1 : b m = 0 := congrArg Prod.fst h
    have h2 : -a m = 0 := congrArg Prod.snd h
    rcases hm with hm | hm
    · exact hm (by linarith)
    · exact hm h1
  obtain ⟨k1, hk1, t1, hz1, hf1⟩ := ray a b c s hs hB hz0 _ hd
  obtain ⟨k2, hk2, t2, hz2, hf2⟩ := ray a b c s hs hB hz0 _ hd'
  have hFm : ∀ (t : ℝ) (d : ℝ × ℝ), a m * d.1 + b m * d.2 = 0 → F a b c m (z0 + t • d) = 0 := by
    intro t d hd0; rw [F_add, hzm, hd0]; ring
  refine ⟨k1, k2, ?_, ?_, ?_, ⟨_, hz1, hFm _ _ (by simp only; ring), hf1⟩,
    ⟨_, hz2, hFm _ _ (by simp only; ring), hf2⟩⟩
  · rintro rfl
    simp only at hk1 hk2
    nlinarith
  · rintro rfl
    simp only at hk1
    have : a k1 * -b k1 + b k1 * a k1 = 0 := by ring
    rw [this, mul_zero] at hk1
    exact lt_irrefl _ hk1
  · rintro rfl
    simp only at hk2
    have : a k2 * b k2 + b k2 * -a k2 = 0 := by ring
    rw [this, mul_zero] at hk2
    exact lt_irrefl _ hk2

lemma side (s : Fin n → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) {i k : Fin n}
    (hN : 0 < a i ^ 2 + b i ^ 2) {z w : ℝ × ℝ} (ez : F a b c i z = 0) (fz : F a b c k z = 0)
    (ew : F a b c i w = 0) (mw : w ∈ Reg a b c s) (nw : F a b c k w ≠ 0) :
    s k * (a i * b k - b i * a k) * (Tc a b i w - Tc a b i z) < 0 := by
  have id : (a i ^ 2 + b i ^ 2) * (F a b c k w - F a b c k z) =
      (a i * b k - b i * a k) * (Tc a b i w - Tc a b i z) := by
    simp only [F, Tc] at ez ew ⊢
    linear_combination (a i * a k + b i * b k) * (ew - ez)
  have hlt : s k * F a b c k w < 0 := lt_of_le_of_ne (mw k) (mul_ne_zero (sgn_ne (hs k)) nw)
  rw [fz, sub_zero] at id
  have : s k * (a i * b k - b i * a k) * (Tc a b i w - Tc a b i z) =
      (a i ^ 2 + b i ^ 2) * (s k * F a b c k w) := by
    rw [mul_assoc, ← id]; ring
  rw [this]
  exact mul_neg_of_pos_of_neg hN hlt

lemma prod_pos_of {α x y : ℝ} (hx : α * x < 0) (hy : α * y < 0) : 0 < x * y := by
  have h := mul_pos_of_neg_of_neg hx hy
  have e : α * x * (α * y) = α ^ 2 * (x * y) := by ring
  rw [e] at h
  exact pos_of_mul_pos_right h (sq_nonneg α)

/-- No region of the arrangement contains three crossing points lying on one line. -/
lemma no_three
    (hgp : ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k → ∀ p,
      F a b c i p = 0 → F a b c j p = 0 → F a b c k p ≠ 0)
    {i : Fin n} (hnz : a i ≠ 0 ∨ b i ≠ 0) (s : Fin n → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    {k1 k2 k3 : Fin n} (h1 : k1 ≠ i) (h2 : k2 ≠ i) (h3 : k3 ≠ i) (h12 : k1 ≠ k2)
    (h13 : k1 ≠ k3) (h23 : k2 ≠ k3) {z1 z2 z3 : ℝ × ℝ}
    (m1 : z1 ∈ Reg a b c s) (m2 : z2 ∈ Reg a b c s) (m3 : z3 ∈ Reg a b c s)
    (e1 : F a b c i z1 = 0) (f1 : F a b c k1 z1 = 0)
    (e2 : F a b c i z2 = 0) (f2 : F a b c k2 z2 = 0)
    (e3 : F a b c i z3 = 0) (f3 : F a b c k3 z3 = 0) : False := by
  have hN : 0 < a i ^ 2 + b i ^ 2 := by
    rcases hnz with h | h
    · have := pow_pos (abs_pos.mpr h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg (b i)]
    · have := pow_pos (abs_pos.mpr h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg (a i)]
  have n12 : F a b c k1 z2 ≠ 0 := hgp i k2 k1 h2.symm h12.symm h1.symm z2 e2 f2
  have n13 : F a b c k1 z3 ≠ 0 := hgp i k3 k1 h3.symm h13.symm h1.symm z3 e3 f3
  have n21 : F a b c k2 z1 ≠ 0 := hgp i k1 k2 h1.symm h12 h2.symm z1 e1 f1
  have n23 : F a b c k2 z3 ≠ 0 := hgp i k3 k2 h3.symm h23.symm h2.symm z3 e3 f3
  have n31 : F a b c k3 z1 ≠ 0 := hgp i k1 k3 h1.symm h13 h3.symm z1 e1 f1
  have n32 : F a b c k3 z2 ≠ 0 := hgp i k2 k3 h2.symm h23 h3.symm z2 e2 f2
  have X1 := prod_pos_of (side a b c s hs hN e1 f1 e2 m2 n12) (side a b c s hs hN e1 f1 e3 m3 n13)
  have X2 := prod_pos_of (side a b c s hs hN e2 f2 e1 m1 n21) (side a b c s hs hN e2 f2 e3 m3 n23)
  have X3 := prod_pos_of (side a b c s hs hN e3 f3 e1 m1 n31) (side a b c s hs hN e3 f3 e2 m2 n32)
  set t1 := Tc a b i z1
  set t2 := Tc a b i z2
  set t3 := Tc a b i z3
  have hprod := mul_pos (mul_pos X1 X2) X3
  have e : (t2 - t1) * (t3 - t1) * ((t1 - t2) * (t3 - t2)) * ((t1 - t3) * (t2 - t3)) =
      -((t1 - t2) * (t1 - t3) * (t2 - t3)) ^ 2 := by ring
  rw [e] at hprod
  nlinarith [sq_nonneg ((t1 - t2) * (t1 - t3) * (t2 - t3))]

/-- Between a point of one region and a point of another on line `j`, line `i` (on which the two
sign vectors differ) is crossed at a point satisfying every constraint common to both. -/
lemma crossing (σ τ : Fin n → ℝ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1) {i j : Fin n}
    (hi : τ i = -σ i) {p q : ℝ × ℝ} (hp : p ∈ Reg a b c σ) (hq : q ∈ Reg a b c τ)
    (hpj : F a b c j p = 0) (hqj : F a b c j q = 0) :
    ∃ z, F a b c i z = 0 ∧ F a b c j z = 0 ∧ ∀ l, σ l = τ l → σ l * F a b c l z ≤ 0 := by
  have hu : σ i * F a b c i p ≤ 0 := hp i
  have hv : 0 ≤ σ i * F a b c i q := by
    have := hq i; rw [hi, neg_mul] at this; linarith
  by_cases huv : σ i * F a b c i p = σ i * F a b c i q
  · have hu0 : σ i * F a b c i p = 0 := le_antisymm hu (huv ▸ hv)
    exact ⟨p, eq_zero_of_sgn (hσ i) hu0, hpj, fun l _ => hp l⟩
  · have hlt : σ i * F a b c i p - σ i * F a b c i q < 0 := by
      have : σ i * F a b c i p < σ i * F a b c i q := lt_of_le_of_ne (by linarith) huv
      linarith
    set u := σ i * F a b c i p with hu_def
    set v := σ i * F a b c i q with hv_def
    have hθ0 : 0 ≤ u / (u - v) := div_nonneg_of_nonpos hu hlt.le
    have hθ1 : u / (u - v) ≤ 1 := by rw [div_le_one_of_neg hlt]; linarith
    refine ⟨p + (u / (u - v)) • (q - p), ?_, ?_, ?_⟩
    · rw [F_lerp]
      apply eq_zero_of_sgn (hσ i)
      have e : σ i * ((1 - u / (u - v)) * F a b c i p + u / (u - v) * F a b c i q) =
          (1 - u / (u - v)) * u + u / (u - v) * v := by rw [hu_def, hv_def]; ring
      rw [e]
      field_simp
      ring
    · rw [F_lerp, hpj, hqj]; ring
    · intro l hl
      rw [F_lerp]
      have h1 := hp l
      have h2 := hq l
      rw [← hl] at h2
      have e : σ l * ((1 - u / (u - v)) * F a b c l p + u / (u - v) * F a b c l q) =
          (1 - u / (u - v)) * (σ l * F a b c l p) + u / (u - v) * (σ l * F a b c l q) := by ring
      rw [e]
      have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hθ1) h1
      have := mul_nonpos_of_nonneg_of_nonpos hθ0 h2
      linarith

lemma opp_sign {κ A B X Y X' Y' : ℝ} (hκ : κ ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0)
    (h1 : A * X + B * Y = κ) (h2 : A * X' + B * Y' = κ) (hX : X ≤ 0) (hY : Y ≤ 0)
    (hX' : 0 ≤ X') (hY' : 0 ≤ Y') : A * B < 0 := by
  by_contra hcon
  push Not at hcon
  have hAB : 0 < A * B := lt_of_le_of_ne hcon (mul_ne_zero hA hB).symm
  rcases lt_or_gt_of_ne hA with hA' | hA'
  · have hB' : B < 0 := by
      by_contra hb; push Not at hb
      have := mul_nonpos_of_nonpos_of_nonneg hA'.le hb
      linarith
    have := mul_nonneg_of_nonpos_of_nonpos hA'.le hX
    have := mul_nonneg_of_nonpos_of_nonpos hB'.le hY
    have := mul_nonpos_of_nonpos_of_nonneg hA'.le hX'
    have := mul_nonpos_of_nonpos_of_nonneg hB'.le hY'
    exact hκ (by linarith)
  · have hB' : 0 < B := by
      by_contra hb; push Not at hb
      have := mul_nonpos_of_nonneg_of_nonpos hA'.le hb
      linarith
    have := mul_nonpos_of_nonneg_of_nonpos hA'.le hX
    have := mul_nonpos_of_nonneg_of_nonpos hB'.le hY
    have := mul_nonneg hA'.le hX'
    have := mul_nonneg hB'.le hY'
    exact hκ (by linarith)

/-- Two regions cannot have opposite signs on three lines while both meet all three lines. -/
lemma triple
    (hpar : ∀ i j : Fin n, i ≠ j → a i * b j - a j * b i ≠ 0)
    (hgp : ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k → ∀ p,
      F a b c i p = 0 → F a b c j p = 0 → F a b c k p ≠ 0)
    (σ τ : Fin n → ℝ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    {i k m : Fin n} (hik : i ≠ k) (hkm : k ≠ m) (him : i ≠ m)
    (bi : τ i = -σ i) (bk : τ k = -σ k) (bm : τ m = -σ m)
    (meetP : ∀ l, ∃ p ∈ Reg a b c σ, F a b c l p = 0)
    (meetQ : ∀ l, ∃ p ∈ Reg a b c τ, F a b c l p = 0) : False := by
  have hli : a k * b m - a m * b k ≠ 0 := hpar k m hkm
  have hlk : a m * b i - a i * b m ≠ 0 := hpar m i him.symm
  have hlm : a i * b k - a k * b i ≠ 0 := hpar i k hik
  set li := a k * b m - a m * b k
  set lk := a m * b i - a i * b m
  set lm := a i * b k - a k * b i
  set κ := -(li * c i + lk * c k + lm * c m)
  have iden : ∀ p, li * F a b c i p + lk * F a b c k p + lm * F a b c m p = κ := by
    intro p; simp only [F, li, lk, lm, κ]; ring
  have hκ : κ ≠ 0 := by
    intro h0
    obtain ⟨x, hxi, hxk⟩ := exists_inter a b c (hpar i k hik)
    have h := iden x
    rw [hxi, hxk, h0] at h
    have hxm : F a b c m x = 0 := by
      have : lm * F a b c m x = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hlm
    exact hgp i k m hik hkm him x hxi hxk hxm
  have si := sgn_sq (hσ i)
  have sk := sgn_sq (hσ k)
  have sm := sgn_sq (hσ m)
  have flipP : ∀ l (x : ℝ × ℝ), x ∈ Reg a b c τ → τ l = -σ l → 0 ≤ σ l * F a b c l x := by
    intro l x hx hl; have := hx l; rw [hl, neg_mul] at this; linarith
  obtain ⟨p1, hp1, hp1i⟩ := meetP i
  obtain ⟨q1, hq1, hq1i⟩ := meetQ i
  have L1 : lk * σ k * (lm * σ m) < 0 :=
    opp_sign (X := σ k * F a b c k p1) (Y := σ m * F a b c m p1)
      (X' := σ k * F a b c k q1) (Y' := σ m * F a b c m q1) hκ
      (mul_ne_zero hlk (sgn_ne (hσ k))) (mul_ne_zero hlm (sgn_ne (hσ m)))
      (by linear_combination iden p1 - li * hp1i + lk * F a b c k p1 * sk +
            lm * F a b c m p1 * sm)
      (by linear_combination iden q1 - li * hq1i + lk * F a b c k q1 * sk +
            lm * F a b c m q1 * sm)
      (hp1 k) (hp1 m) (flipP k q1 hq1 bk) (flipP m q1 hq1 bm)
  obtain ⟨p2, hp2, hp2k⟩ := meetP k
  obtain ⟨q2, hq2, hq2k⟩ := meetQ k
  have L2 : li * σ i * (lm * σ m) < 0 :=
    opp_sign (X := σ i * F a b c i p2) (Y := σ m * F a b c m p2)
      (X' := σ i * F a b c i q2) (Y' := σ m * F a b c m q2) hκ
      (mul_ne_zero hli (sgn_ne (hσ i))) (mul_ne_zero hlm (sgn_ne (hσ m)))
      (by linear_combination iden p2 - lk * hp2k + li * F a b c i p2 * si +
            lm * F a b c m p2 * sm)
      (by linear_combination iden q2 - lk * hq2k + li * F a b c i q2 * si +
            lm * F a b c m q2 * sm)
      (hp2 i) (hp2 m) (flipP i q2 hq2 bi) (flipP m q2 hq2 bm)
  obtain ⟨p3, hp3, hp3m⟩ := meetP m
  obtain ⟨q3, hq3, hq3m⟩ := meetQ m
  have L3 : li * σ i * (lk * σ k) < 0 :=
    opp_sign (X := σ i * F a b c i p3) (Y := σ k * F a b c k p3)
      (X' := σ i * F a b c i q3) (Y' := σ k * F a b c k q3) hκ
      (mul_ne_zero hli (sgn_ne (hσ i))) (mul_ne_zero hlk (sgn_ne (hσ k)))
      (by linear_combination iden p3 - lm * hp3m + li * F a b c i p3 * si +
            lk * F a b c k p3 * sk)
      (by linear_combination iden q3 - lm * hq3m + li * F a b c i q3 * si +
            lk * F a b c k q3 * sk)
      (hp3 i) (hp3 k) (flipP i q3 hq3 bi) (flipP k q3 hq3 bk)
  have h12 := mul_pos_of_neg_of_neg L1 L2
  have h3 := mul_nonpos_of_nonpos_of_nonneg L3.le (sq_nonneg (lm * σ m))
  nlinarith

theorem core (hnz : ∀ i, a i ≠ 0 ∨ b i ≠ 0)
    (hpar : ∀ i j : Fin n, i ≠ j → a i * b j - a j * b i ≠ 0)
    (hgp : ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k → ∀ p,
      F a b c i p = 0 → F a b c j p = 0 → F a b c k p ≠ 0)
    (σ τ : Fin n → ℝ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hτ : ∀ i, τ i = 1 ∨ τ i = -1)
    (hBP : Bornology.IsBounded (Reg a b c σ)) (hBQ : Bornology.IsBounded (Reg a b c τ))
    (meetP : ∀ l, ∃ p ∈ Reg a b c σ, F a b c l p = 0)
    (meetQ : ∀ l, ∃ p ∈ Reg a b c τ, F a b c l p = 0) : σ = τ := by
  by_contra hne
  obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hne
  have flip : ∀ i, σ i ≠ τ i → τ i = -σ i := by
    intro i h
    rcases hσ i with h1 | h1 <;> rcases hτ i with h2 | h2 <;> rw [h1, h2] at h ⊢ <;>
      first | exact absurd rfl h | norm_num
  have inter_on : ∀ i, σ i ≠ τ i → ∀ z ∈ Reg a b c σ, z ∈ Reg a b c τ → F a b c i z = 0 := by
    intro i hi z hzσ hzτ
    have h1 := hzσ i
    have h2 := hzτ i
    rw [flip i hi, neg_mul] at h2
    exact eq_zero_of_sgn (hσ i) (by linarith)
  by_cases hcase : ∃ k0, k0 ≠ i0 ∧ σ k0 ≠ τ k0
  · obtain ⟨k0, hk0i, hk0⟩ := hcase
    have good : ∀ l, l ≠ i0 → l ≠ k0 → σ l = τ l := by
      intro l h1 h2
      by_contra h3
      exact triple a b c hpar hgp σ τ hσ h1 hk0i.symm h2 (flip l h3) (flip i0 hi0)
        (flip k0 hk0) meetP meetQ
    have memP : ∀ z, (∀ l, σ l = τ l → σ l * F a b c l z ≤ 0) → F a b c i0 z = 0 →
        σ k0 * F a b c k0 z ≤ 0 → z ∈ Reg a b c σ := by
      intro z hg h0 hk l
      by_cases hl : l = i0
      · subst hl; rw [h0, mul_zero]
      by_cases hl' : l = k0
      · subst hl'; exact hk
      exact hg l (good l hl hl')
    have memQ : ∀ z, (∀ l, σ l = τ l → σ l * F a b c l z ≤ 0) → F a b c i0 z = 0 →
        0 ≤ σ k0 * F a b c k0 z → z ∈ Reg a b c τ := by
      intro z hg h0 hk l
      by_cases hl : l = i0
      · subst hl; rw [h0, mul_zero]
      by_cases hl' : l = k0
      · subst hl'; rw [flip _ hk0, neg_mul]; linarith
      rw [← good l hl hl']; exact hg l (good l hl hl')
    obtain ⟨p0, hp0, hp0i⟩ := meetP i0
    obtain ⟨q0, hq0, hq0i⟩ := meetQ i0
    obtain ⟨zc, hzck, hzci, hzcg⟩ := crossing a b c σ τ hσ (flip k0 hk0) hp0 hq0 hp0i hq0i
    have zcP : zc ∈ Reg a b c σ := memP zc hzcg hzci (by rw [hzck, mul_zero])
    have zcQ : zc ∈ Reg a b c τ := memQ zc hzcg hzci (by rw [hzck, mul_zero])
    have outside : ∀ w, w ≠ i0 → w ≠ k0 → ∃ z, F a b c i0 z = 0 ∧ F a b c w z = 0 ∧
        (z ∈ Reg a b c σ ∨ z ∈ Reg a b c τ) := by
      intro w _ _
      obtain ⟨p, hp, hpw⟩ := meetP w
      obtain ⟨q, hq, hqw⟩ := meetQ w
      obtain ⟨z, hz0, hzw, hzg⟩ := crossing a b c σ τ hσ (flip i0 hi0) hp hq hpw hqw
      refine ⟨z, hz0, hzw, ?_⟩
      by_cases hk : σ k0 * F a b c k0 z ≤ 0
      · exact Or.inl (memP z hzg hz0 hk)
      · exact Or.inr (memQ z hzg hz0 (le_of_lt (not_le.mp hk)))
    have NT : ∀ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) → zc ∈ Reg a b c s →
        ∀ x y : Fin n, ∀ zx zy : ℝ × ℝ, x ≠ i0 → y ≠ i0 → x ≠ k0 → y ≠ k0 → x ≠ y →
        zx ∈ Reg a b c s → zy ∈ Reg a b c s → F a b c i0 zx = 0 → F a b c x zx = 0 →
        F a b c i0 zy = 0 → F a b c y zy = 0 → False := by
      intro s hs hzc x y zx zy hx hy hx' hy' hxy mx my ex fx ey fy
      exact no_three a b c hgp (hnz i0) s hs hk0i hx hy (Ne.symm hx') (Ne.symm hy') hxy
        hzc mx my hzci hzck ex fx ey fy
    have no3 : ∀ w1 w2 w3 : Fin n, w1 ≠ i0 → w1 ≠ k0 → w2 ≠ i0 → w2 ≠ k0 → w3 ≠ i0 →
        w3 ≠ k0 → w1 ≠ w2 → w1 ≠ w3 → w2 ≠ w3 → False := by
      intro w1 w2 w3 h1 h1' h2 h2' h3 h3' h12 h13 h23
      obtain ⟨z1, e1, f1, m1⟩ := outside w1 h1 h1'
      obtain ⟨z2, e2, f2, m2⟩ := outside w2 h2 h2'
      obtain ⟨z3, e3, f3, m3⟩ := outside w3 h3 h3'
      rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2 <;> rcases m3 with m3 | m3
      · exact NT σ hσ zcP w1 w2 z1 z2 h1 h2 h1' h2' h12 m1 m2 e1 f1 e2 f2
      · exact NT σ hσ zcP w1 w2 z1 z2 h1 h2 h1' h2' h12 m1 m2 e1 f1 e2 f2
      · exact NT σ hσ zcP w1 w3 z1 z3 h1 h3 h1' h3' h13 m1 m3 e1 f1 e3 f3
      · exact NT τ hτ zcQ w2 w3 z2 z3 h2 h3 h2' h3' h23 m2 m3 e2 f2 e3 f3
      · exact NT σ hσ zcP w2 w3 z2 z3 h2 h3 h2' h3' h23 m2 m3 e2 f2 e3 f3
      · exact NT τ hτ zcQ w1 w3 z1 z3 h1 h3 h1' h3' h13 m1 m3 e1 f1 e3 f3
      · exact NT τ hτ zcQ w1 w2 z1 z2 h1 h2 h1' h2' h12 m1 m2 e1 f1 e2 f2
      · exact NT τ hτ zcQ w1 w2 z1 z2 h1 h2 h1' h2' h12 m1 m2 e1 f1 e2 f2
    -- a line `j` outside the two lines `i0`, `k0`
    obtain ⟨k1, k2, hk12, hk1, hk2, -, -⟩ := two_cross a b c σ hσ hBP (hnz i0) hp0 hp0i
    obtain ⟨j, hji0, hjk0⟩ : ∃ j, j ≠ i0 ∧ j ≠ k0 := by
      by_cases h : k1 = k0
      · exact ⟨k2, hk2, fun h' => hk12 (h.trans h'.symm)⟩
      · exact ⟨k1, hk1, h⟩
    obtain ⟨pj, hpj, hpjj⟩ := meetP j
    obtain ⟨qj, hqj, hqjj⟩ := meetQ j
    obtain ⟨c1, c2, hc12, hc1, hc2, ⟨y1, my1, ey1, fy1⟩, ⟨y2, my2, ey2, fy2⟩⟩ :=
      two_cross a b c σ hσ hBP (hnz j) hpj hpjj
    obtain ⟨e1, e2, he12, he1, he2, ⟨y3, my3, ey3, fy3⟩, ⟨y4, my4, ey4, fy4⟩⟩ :=
      two_cross a b c τ hτ hBQ (hnz j) hqj hqjj
    have sep : ∀ x : Fin n, x ≠ j → ∀ y y' : ℝ × ℝ, y ∈ Reg a b c σ → y' ∈ Reg a b c τ →
        F a b c j y = 0 → F a b c x y = 0 → F a b c j y' = 0 → F a b c x y' = 0 → False := by
      intro x hx y y' hy hy' h1 h2 h3 h4
      have hyy : y = y' := inter_unique a b c (hpar j x (Ne.symm hx)) h1 h2 h3 h4
      subst hyy
      exact hgp i0 k0 j hk0i.symm (Ne.symm hjk0) (Ne.symm hji0) y
        (inter_on i0 hi0 y hy hy') (inter_on k0 hk0 y hy hy') h1
    have d11 : c1 ≠ e1 := by rintro rfl; exact sep c1 hc1 y1 y3 my1 my3 ey1 fy1 ey3 fy3
    have d12 : c1 ≠ e2 := by rintro rfl; exact sep c1 hc1 y1 y4 my1 my4 ey1 fy1 ey4 fy4
    have d21 : c2 ≠ e1 := by rintro rfl; exact sep c2 hc2 y2 y3 my2 my3 ey2 fy2 ey3 fy3
    have d22 : c2 ≠ e2 := by rintro rfl; exact sep c2 hc2 y2 y4 my2 my4 ey2 fy2 ey4 fy4
    have h5 : ({j, c1, c2, e1, e2} : Finset (Fin n)).card = 5 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_pair he12]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨d21, d22⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hc12, d11, d12⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨Ne.symm hc1, Ne.symm hc2, Ne.symm he1, Ne.symm he2⟩
    have hcard : 2 < ((({j, c1, c2, e1, e2} : Finset (Fin n)).erase i0).erase k0).card := by
      have := Finset.pred_card_le_card_erase (s := ({j, c1, c2, e1, e2} : Finset (Fin n)))
        (a := i0)
      have := Finset.pred_card_le_card_erase
        (s := (({j, c1, c2, e1, e2} : Finset (Fin n)).erase i0)) (a := k0)
      omega
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp hcard
    simp only [Finset.mem_erase] at hx hy hz
    exact no3 x y z hx.2.1 hx.1 hy.2.1 hy.1 hz.2.1 hz.1 hxy hxz hyz
  · push Not at hcase
    have both : ∀ w, w ≠ i0 → ∃ z, F a b c i0 z = 0 ∧ F a b c w z = 0 ∧
        z ∈ Reg a b c σ ∧ z ∈ Reg a b c τ := by
      intro w _
      obtain ⟨p, hp, hpw⟩ := meetP w
      obtain ⟨q, hq, hqw⟩ := meetQ w
      obtain ⟨z, hz0, hzw, hzg⟩ := crossing a b c σ τ hσ (flip i0 hi0) hp hq hpw hqw
      refine ⟨z, hz0, hzw, ?_, ?_⟩
      · intro l
        by_cases hl : l = i0
        · subst hl; rw [hz0, mul_zero]
        · exact hzg l (hcase l hl)
      · intro l
        by_cases hl : l = i0
        · subst hl; rw [hz0, mul_zero]
        · rw [← hcase l hl]; exact hzg l (hcase l hl)
    obtain ⟨p0, hp0, hp0i⟩ := meetP i0
    obtain ⟨k1, k2, hk12, hk1, hk2, -, -⟩ := two_cross a b c σ hσ hBP (hnz i0) hp0 hp0i
    have allin : ∀ w, w ≠ i0 → w ≠ k1 → w ≠ k2 → False := by
      intro w hw hw1 hw2
      obtain ⟨z1, e1, f1, m1, -⟩ := both k1 hk1
      obtain ⟨z2, e2, f2, m2, -⟩ := both k2 hk2
      obtain ⟨z3, e3, f3, m3, -⟩ := both w hw
      exact no_three a b c hgp (hnz i0) σ hσ hk1 hk2 hw hk12 (Ne.symm hw1) (Ne.symm hw2)
        m1 m2 m3 e1 f1 e2 f2 e3 f3
    have get : ∀ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) → Bornology.IsBounded (Reg a b c s) →
        (∀ l, ∃ p ∈ Reg a b c s, F a b c l p = 0) →
        ∃ y ∈ Reg a b c s, F a b c k1 y = 0 ∧ F a b c k2 y = 0 := by
      intro s hs hB meet
      obtain ⟨p1, hp1, hp1k⟩ := meet k1
      obtain ⟨c1, c2, hc12, hc1, hc2, ⟨y1, my1, ey1, fy1⟩, ⟨y2, my2, ey2, fy2⟩⟩ :=
        two_cross a b c s hs hB (hnz k1) hp1 hp1k
      by_cases hc1i : c1 = i0
      · have hc2i : c2 ≠ i0 := fun h => hc12 (hc1i.trans h.symm)
        have : c2 = k2 := by
          by_contra h; exact allin c2 hc2i hc2 h
        subst this
        exact ⟨y2, my2, ey2, fy2⟩
      · have : c1 = k2 := by
          by_contra h; exact allin c1 hc1i hc1 h
        subst this
        exact ⟨y1, my1, ey1, fy1⟩
    obtain ⟨y, hy, ey, fy⟩ := get σ hσ hBP meetP
    obtain ⟨y', hy', ey', fy'⟩ := get τ hτ hBQ meetQ
    have hyy : y = y' := inter_unique a b c (hpar k1 k2 hk12) ey fy ey' fy'
    subst hyy
    exact hgp k1 k2 i0 hk12 hk2 hk1 y ey fy (inter_on i0 hi0 y hy hy')

end OMA.P_mo_370004

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370004.main) := by
  rintro ⟨n, a, b, c, ⟨hnz, hpar, hgp⟩, P, Q, ⟨⟨σ, hσ, rfl⟩, hBP, hmP⟩,
    ⟨⟨τ, hτ, rfl⟩, hBQ, hmQ⟩, hne⟩
  apply hne
  have hgp' : ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k → ∀ p,
      OMA.P_mo_370004.F a b c i p = 0 → OMA.P_mo_370004.F a b c j p = 0 →
      OMA.P_mo_370004.F a b c k p ≠ 0 := by
    intro i j k hij hjk hik p hi hj hk
    exact hgp i j k hij hjk hik p (sub_eq_zero.mp hi) (sub_eq_zero.mp hj) (sub_eq_zero.mp hk)
  have meet : ∀ s : Fin n → ℝ, (∀ i, ∃ p ∈ {p : ℝ × ℝ | ∀ i, s i * (a i * p.1 + b i * p.2 - c i) ≤ 0},
      ∃ q ∈ {p : ℝ × ℝ | ∀ i, s i * (a i * p.1 + b i * p.2 - c i) ≤ 0},
      p ≠ q ∧ OMA.S_mo_370004.OnLine a b c i p ∧ OMA.S_mo_370004.OnLine a b c i q) →
      ∀ l, ∃ p ∈ OMA.P_mo_370004.Reg a b c s, OMA.P_mo_370004.F a b c l p = 0 := by
    intro s h l
    obtain ⟨p, hp, -, -, -, hl, -⟩ := h l
    exact ⟨p, hp, sub_eq_zero.mpr hl⟩
  have := OMA.P_mo_370004.core a b c hnz hpar hgp' σ τ hσ hτ hBP hBQ (meet σ hmP) (meet τ hmQ)
  rw [this]
