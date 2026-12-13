import OMAStatements.S_mo_86476
import Mathlib

open Complex Finset

namespace OMA.Aux86476

noncomputable def ee (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

lemma ee_add (x y : ℝ) : ee (x + y) = ee x * ee y := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma norm_ee (x : ℝ) : ‖ee x‖ = 1 := by
  unfold ee
  rw [show (2 * (Real.pi:ℂ) * I * (x:ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma ee_int (k : ℤ) : ee (k : ℝ) = 1 := by
  unfold ee
  rw [show (2 * (Real.pi:ℂ) * I * ((k:ℝ):ℂ)) = (k : ℂ) * (2 * Real.pi * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma ee_eq_sq (t : ℝ) : ee t =
    ((Real.cos (Real.pi * t) : ℂ) + (Real.sin (Real.pi * t) : ℂ) * I) ^ 2 := by
  have h : Complex.exp (((Real.pi * t : ℝ) : ℂ) * I) =
      (Real.cos (Real.pi * t) : ℂ) + (Real.sin (Real.pi * t) : ℂ) * I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [← h, ← Complex.exp_nat_mul]
  unfold ee; congr 1; push_cast; ring

lemma key_identity (t : ℝ) (hs : Real.sin (Real.pi * t) ≠ 0) :
    (-(1/2 : ℂ) - I * ((Real.cos (Real.pi * t) / (2 * Real.sin (Real.pi * t)) : ℝ) : ℂ))
      * (ee t - 1) = 1 := by
  rw [ee_eq_sq]
  have h1 : (Real.cos (Real.pi * t))^2 + (Real.sin (Real.pi * t))^2 = 1 := Real.cos_sq_add_sin_sq _
  set co := Real.cos (Real.pi * t)
  set s := Real.sin (Real.pi * t)
  set Y := co / (2 * s) with hYdef
  have hY : 2 * s * Y = co := by rw [hYdef]; field_simp
  have hR : 4 * s^2 * Y^2 + s^2 = 1 := by rw [← h1, ← hY]; ring
  have hR' : 4 * (s:ℂ)^2 * (Y:ℂ)^2 + (s:ℂ)^2 = 1 := by exact_mod_cast hR
  have hY' : (co : ℂ) = 2 * (s:ℂ) * (Y:ℂ) := by exact_mod_cast hY.symm
  rw [hY']
  linear_combination (1/2 - I * (Y:ℂ)) * hR' +
    (-(1/2) * (s:ℂ)^2 - 4 * (s:ℂ)^2 * (Y:ℂ)^2 - (s:ℂ)^2 * (Y:ℂ) * I) * Complex.I_sq

lemma sin_lower (x δ : ℝ) (hδ : 0 < δ) (hx1 : δ ≤ x) (hx2 : x ≤ 1 - δ) :
    2 * δ ≤ Real.sin (Real.pi * x) := by
  have hpi := Real.pi_pos
  rcases le_total x (1/2) with h | h
  · have := Real.mul_le_sin (x := Real.pi * x) (by nlinarith) (by nlinarith)
    have e : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp
    linarith
  · have h' : Real.sin (Real.pi * x) = Real.sin (Real.pi * (1 - x)) := by
      rw [show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring, Real.sin_pi_sub]
    rw [h']
    have := Real.mul_le_sin (x := Real.pi * (1 - x)) (by nlinarith) (by nlinarith)
    have e : 2 / Real.pi * (Real.pi * (1 - x)) = 2 * (1 - x) := by field_simp
    linarith

lemma KL (φ : ℕ → ℝ) (k : ℤ) (δ : ℝ) (hδ : 0 < δ) (hδ2 : δ ≤ 1/2) (u v : ℕ) (huv : u ≤ v)
    (hgood : ∀ n, u ≤ n → n < v → (k:ℝ) + δ ≤ φ (n+1) - φ n ∧ φ (n+1) - φ n ≤ k + 1 - δ)
    (hmono : ∀ n, u ≤ n → n + 1 < v → φ (n+1) - φ n ≤ φ (n+1+1) - φ (n+1)) :
    ‖∑ n ∈ Finset.Icc u v, ee (φ n)‖ ≤ 1 + 3 / δ := by
  set t : ℕ → ℝ := fun n => φ (n+1) - φ n - k with ht
  set S : ℕ → ℝ := fun n => Real.sin (Real.pi * t n) with hS
  set C : ℕ → ℝ := fun n => Real.cos (Real.pi * t n) with hC
  set Y : ℕ → ℝ := fun n => C n / (2 * S n) with hYd
  set c : ℕ → ℂ := fun n => -(1/2 : ℂ) - I * (Y n : ℂ) with hc
  set E : ℕ → ℂ := fun n => ee (φ n) with hE
  have hEn1 : ∀ n, ‖E n‖ = 1 := fun n => norm_ee _
  have ht_range : ∀ n, u ≤ n → n < v → δ ≤ t n ∧ t n ≤ 1 - δ := by
    intro n h1 h2; obtain ⟨a, b⟩ := hgood n h1 h2; constructor <;> simp only [ht] <;> linarith
  have hS_low : ∀ n, u ≤ n → n < v → 2 * δ ≤ S n := fun n h1 h2 =>
    sin_lower (t n) δ hδ (ht_range n h1 h2).1 (ht_range n h1 h2).2
  have hS_pos : ∀ n, u ≤ n → n < v → 0 < S n := fun n h1 h2 => by linarith [hS_low n h1 h2]
  have hF1 : ∀ n, u ≤ n → n < v → E n = c n * (E (n+1) - E n) := by
    intro n h1 h2
    have hkey : c n * (ee (t n) - 1) = 1 := key_identity (t n) (hS_pos n h1 h2).ne'
    have hEn : E (n+1) = E n * ee (t n) := by
      have : φ (n+1) = (φ n + t n) + ((k:ℤ):ℝ) := by simp only [ht]; ring
      simp only [hE]
      rw [this, ee_add, ee_int, mul_one, ee_add]
    rw [hEn]
    linear_combination (-(E n)) * hkey
  have hY_bound : ∀ n, u ≤ n → n < v → |Y n| ≤ 1 / (4 * δ) := by
    intro n h1 h2
    have h2S : 0 < 2 * S n := by linarith [hS_pos n h1 h2]
    have hcos := Real.abs_cos_le_one (Real.pi * t n)
    have hlow := hS_low n h1 h2
    simp only [hYd]
    rw [abs_div, abs_of_pos h2S, div_le_div_iff₀ h2S (by positivity)]
    have hC1 : |C n| ≤ 1 := hcos
    nlinarith [abs_nonneg (C n)]
  have hc_norm : ∀ n, u ≤ n → n < v → ‖c n‖ ≤ 1/2 + 1 / (4 * δ) := by
    intro n h1 h2
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have hre : (c n).re = -(1/2) := by simp [hc]
    have him : (c n).im = -(Y n) := by simp [hc]
    rw [hre, him, abs_neg]
    have := hY_bound n h1 h2
    norm_num at this ⊢
    linarith
  have hY_mono : ∀ n, u ≤ n → n + 1 < v → Y (n+1) ≤ Y n := by
    intro n h1 h2
    have hn := ht_range n h1 (by omega)
    have hn1 := ht_range (n+1) (by omega) h2
    have hm := hmono n h1 h2
    have htt : t n ≤ t (n+1) := by simp only [ht]; linarith
    have hpi := Real.pi_pos
    have hsin : 0 ≤ Real.sin (Real.pi * t (n+1) - Real.pi * t n) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi <;> nlinarith
    rw [Real.sin_sub] at hsin
    have hSn := hS_pos n h1 (by omega)
    have hSn1 := hS_pos (n+1) (by omega) h2
    simp only [hYd, hS, hC]
    rw [div_le_div_iff₀ (by simp only [hS] at hSn1; linarith) (by simp only [hS] at hSn; linarith)]
    nlinarith
  have hc_diff : ∀ n, u ≤ n → n + 1 < v → ‖c n - c (n+1)‖ = Y n - Y (n+1) := by
    intro n h1 h2
    have : c n - c (n+1) = -I * (((Y n - Y (n+1) : ℝ)) : ℂ) := by
      simp only [hc]; push_cast; ring
    rw [this, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hY_mono n h1 h2])]
  have hind : ∀ m, u ≤ m → m < v →
      ‖(∑ n ∈ Finset.Icc u m, E n) - c m * E (m+1)‖ ≤ ‖c u‖ + (Y u - Y m) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro hv
      rw [Finset.Icc_self, Finset.sum_singleton]
      have h1 := hF1 u le_rfl hv
      rw [show E u - c u * E (u+1) = -(c u * E u) by linear_combination h1]
      rw [norm_neg, norm_mul, hEn1]; simp
    | succ m hm ih =>
      intro hv
      have ih' := ih (by omega)
      rw [Finset.sum_Icc_succ_top (by omega)]
      have h1 := hF1 (m+1) (by omega) hv
      have hre : (∑ n ∈ Finset.Icc u m, E n) + E (m+1) - c (m+1) * E (m+1+1) =
          ((∑ n ∈ Finset.Icc u m, E n) - c m * E (m+1)) + (c m - c (m+1)) * E (m+1) := by
        linear_combination h1
      rw [hre]
      calc _ ≤ ‖(∑ n ∈ Finset.Icc u m, E n) - c m * E (m+1)‖ + ‖(c m - c (m+1)) * E (m+1)‖ :=
            norm_add_le _ _
        _ ≤ (‖c u‖ + (Y u - Y m)) + (Y m - Y (m+1)) := by
            gcongr
            rw [norm_mul, hEn1, mul_one, hc_diff m hm (by omega)]
        _ = ‖c u‖ + (Y u - Y (m+1)) := by ring
  have hq : 2 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  have e4 : 1 / (4 * δ) = (1 / δ) / 4 := by field_simp
  have e3 : 3 / δ = 3 * (1 / δ) := by field_simp
  rcases Nat.eq_or_lt_of_le huv with h | h
  · subst h
    rw [Finset.Icc_self, Finset.sum_singleton, hEn1]
    linarith
  · obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h1 := hind w (by omega) (by omega)
    have hcu := hc_norm u le_rfl (by omega)
    have hcw := hc_norm w (by omega) (by omega)
    have hYu := hY_bound u le_rfl (by omega)
    have hYw := hY_bound w (by omega) (by omega)
    have hsplit : (∑ n ∈ Finset.Icc u w, E n) + E (w+1) =
        ((∑ n ∈ Finset.Icc u w, E n) - c w * E (w+1)) + (c w * E (w+1) + E (w+1)) := by ring
    rw [hsplit]
    have hn2 : ‖c w * E (w+1) + E (w+1)‖ ≤ ‖c w‖ + 1 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, hEn1, mul_one]
    have := norm_add_le ((∑ n ∈ Finset.Icc u w, E n) - c w * E (w+1)) (c w * E (w+1) + E (w+1))
    have hYu' := le_abs_self (Y u)
    have hYw' := neg_abs_le (Y w)
    rw [e4] at hcu hcw hYu hYw
    rw [e3]
    linarith

lemma card_bad (s : Finset ℕ) (f : ℕ → ℝ) (lam w : ℝ) (hlam : 0 < lam) (hw : 0 ≤ w)
    (hgrow : ∀ p ∈ s, ∀ q ∈ s, p ≤ q → f p + lam * ((q:ℝ) - p) ≤ f q)
    (hwidth : ∀ p ∈ s, ∀ q ∈ s, f q - f p < w) :
    (s.card : ℝ) ≤ w / lam + 1 := by
  rcases s.eq_empty_or_nonempty with h | h
  · subst h; simp; positivity
  · set p := s.min' h
    set q := s.max' h
    have hsub : s ⊆ Finset.Icc p q := fun x hx =>
      Finset.mem_Icc.2 ⟨s.min'_le x hx, s.le_max' x hx⟩
    have hpq : p ≤ q := s.min'_le q (s.max'_mem h)
    have hc : s.card ≤ q + 1 - p := (Finset.card_le_card hsub).trans (by simp)
    have h1 := hgrow p (s.min'_mem h) q (s.max'_mem h) hpq
    have h2 := hwidth p (s.min'_mem h) q (s.max'_mem h)
    have hqp : ((q:ℝ) - p) < w / lam := by rw [lt_div_iff₀ hlam]; nlinarith
    have h3 : (s.card : ℝ) ≤ (q:ℝ) + 1 - p := by
      have h4 : ((q + 1 - p : ℕ) : ℝ) = (q:ℝ) + 1 - p := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      calc (s.card:ℝ) ≤ ((q + 1 - p : ℕ):ℝ) := by exact_mod_cast hc
        _ = _ := h4
    linarith

lemma block (φ : ℕ → ℝ) (lam δ D : ℝ) (hlam : 0 < lam) (hδ : 0 < δ) (hδ2 : δ ≤ 1/2)
    (hD : 0 ≤ D) (a b : ℕ)
    (hinc : ∀ n, a ≤ n → n + 1 < b → φ (n+1) - φ n + lam ≤ φ (n+1+1) - φ (n+1))
    (htot : ∀ n, a ≤ n → n < b → (φ (n+1) - φ n) - (φ (a+1) - φ a) ≤ D) :
    ‖∑ n ∈ Finset.Ico a b, ee (φ n)‖ ≤ (D + 2) * (2 * δ / lam + 2 + 3 / δ) := by
  have hgrow : ∀ n n', a ≤ n → n ≤ n' → n' < b →
      (φ (n+1) - φ n) + lam * ((n':ℝ) - n) ≤ φ (n'+1) - φ n' := by
    intro n n' hn hnn'
    induction n', hnn' using Nat.le_induction with
    | base => intro _; simp
    | succ n' hle ih =>
      intro hb
      have h1 := ih (by omega)
      have h2 := hinc n' (by omega) hb
      push_cast
      linarith
  have hmono : ∀ n n', a ≤ n → n ≤ n' → n' < b → φ (n+1) - φ n ≤ φ (n'+1) - φ n' := by
    intro n n' h1 h2 h3
    have h4 := hgrow n n' h1 h2 h3
    have h5 : (n:ℝ) ≤ n' := by exact_mod_cast h2
    have : (0:ℝ) ≤ lam * ((n':ℝ) - n) := mul_nonneg hlam.le (by linarith)
    linarith
  set K : ℕ := ⌊D⌋₊ with hK
  have hKD : (K:ℝ) ≤ D := Nat.floor_le hD
  have hKD' : D < K + 1 := Nat.lt_floor_add_one D
  set J : Finset ℤ := Finset.Icc (⌊(φ (a+1) - φ a) + δ⌋) (⌊(φ (a+1) - φ a) + δ⌋ + K + 1) with hJ
  have hmaps : ∀ n ∈ Finset.Ico a b, ⌊(φ (n+1) - φ n) + δ⌋ ∈ J := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    rw [hJ, Finset.mem_Icc]
    have h1 := hmono a n le_rfl hn.1 hn.2
    have h2 := htot n hn.1 hn.2
    constructor
    · exact Int.floor_le_floor (by linarith)
    · have h3 : ⌊(φ (n+1) - φ n) + δ⌋ ≤ ⌊((φ (a+1) - φ a) + δ) + (((K + 1 : ℕ) : ℤ) : ℝ)⌋ :=
        Int.floor_le_floor (by push_cast; linarith)
      rw [Int.floor_add_intCast] at h3
      push_cast at h3
      linarith
  have hcardJ : (J.card : ℝ) ≤ D + 2 := by
    have : J.card = K + 2 := by rw [hJ, Int.card_Icc]; omega
    rw [this]; push_cast; linarith
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ j ∈ J, ‖∑ n ∈ (Finset.Ico a b).filter (fun n => ⌊(φ (n+1) - φ n) + δ⌋ = j),
      ee (φ n)‖ ≤ 2 * δ / lam + 2 + 3 / δ := by
    intro j _
    set F := (Finset.Ico a b).filter (fun n => ⌊(φ (n+1) - φ n) + δ⌋ = j) with hF
    rw [← Finset.sum_filter_add_sum_filter_not F (fun n => φ (n+1) - φ n < j + δ)]
    refine (norm_add_le _ _).trans ?_
    have hbad : ‖∑ n ∈ F.filter (fun n => φ (n+1) - φ n < j + δ), ee (φ n)‖ ≤ 2 * δ / lam + 1 := by
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_ee, Finset.sum_const, nsmul_eq_mul, mul_one]
      apply card_bad _ (fun n => φ (n+1) - φ n) lam (2 * δ) hlam (by linarith)
      · intro p hp q hq hpq
        simp only [hF, Finset.mem_filter, Finset.mem_Ico] at hp hq
        exact hgrow p q hp.1.1.1 hpq hq.1.1.2
      · intro p hp q hq
        simp only [hF, Finset.mem_filter, Finset.mem_Ico] at hp hq
        have hp2 := (Int.floor_eq_iff.1 hp.1.2).1
        linarith [hq.2]
    have hgood : ‖∑ n ∈ F.filter (fun n => ¬ (φ (n+1) - φ n < j + δ)), ee (φ n)‖ ≤ 1 + 3 / δ := by
      set G := F.filter (fun n => ¬ (φ (n+1) - φ n < j + δ)) with hG
      rcases G.eq_empty_or_nonempty with hne | hne
      · rw [hne, Finset.sum_empty, norm_zero]; positivity
      · set p := G.min' hne with hp
        set q := G.max' hne with hq
        have hpG : p ∈ G := G.min'_mem hne
        have hqG : q ∈ G := G.max'_mem hne
        have hpq : p ≤ q := G.min'_le q hqG
        have hmem : ∀ x, x ∈ G ↔ ((a ≤ x ∧ x < b) ∧ ⌊(φ (x+1) - φ x) + δ⌋ = j) ∧
            ¬ (φ (x+1) - φ x < j + δ) := by
          intro x; simp only [hG, hF, Finset.mem_filter, Finset.mem_Ico]
        obtain ⟨⟨⟨hap, hpb⟩, hmp⟩, hdp⟩ := (hmem p).1 hpG
        obtain ⟨⟨⟨haq, hqb⟩, hmq⟩, hdq⟩ := (hmem q).1 hqG
        have hmp' := Int.floor_eq_iff.1 hmp
        have hmq' := Int.floor_eq_iff.1 hmq
        have hdp' := not_lt.1 hdp
        have hGeq : G = Finset.Icc p q := by
          ext n
          constructor
          · intro hn; exact Finset.mem_Icc.2 ⟨G.min'_le n hn, G.le_max' n hn⟩
          · intro hn
            obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hn
            have hd1 := hmono p n hap h1 (by omega)
            have hd2 := hmono n q (by omega) h2 hqb
            rw [hmem]
            refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
            · rw [Int.floor_eq_iff]; constructor <;> linarith
            · exact not_lt.2 (by linarith)
        rw [hGeq]
        apply KL φ j δ hδ hδ2 p q hpq
        · intro n h1 h2
          have hn : n ∈ G := by rw [hGeq]; exact Finset.mem_Icc.2 ⟨h1, by omega⟩
          rw [hmem] at hn
          have h3 := Int.floor_eq_iff.1 hn.1.2
          have h4 := not_lt.1 hn.2
          constructor <;> linarith
        · intro n h1 h2
          have := hinc n (by omega) (by omega)
          linarith
    linarith
  calc _ ≤ ∑ j ∈ J, ‖∑ n ∈ (Finset.Ico a b).filter (fun n => ⌊(φ (n+1) - φ n) + δ⌋ = j),
        ee (φ n)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ J, (2 * δ / lam + 2 + 3 / δ) := Finset.sum_le_sum hfiber
    _ = J.card * (2 * δ / lam + 2 + 3 / δ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (D + 2) * (2 * δ / lam + 2 + 3 / δ) := by gcongr

noncomputable def H (x : ℝ) : ℝ := (x + 1) * Real.log (x + 1) - x * Real.log x

lemma H_bounds (x y : ℝ) (hx : 1 ≤ x) (hxy : x < y) :
    (y - x) / (y + 1) ≤ H y - H x ∧ H y - H x ≤ (y - x) / x := by
  have hderiv : ∀ c ∈ Set.Ioo x y, HasDerivAt H (Real.log (c + 1) - Real.log c) c := by
    intro c hc
    have hc0 : 0 < c := by linarith [hc.1]
    have h1 : HasDerivAt (fun x => (x + 1) * Real.log (x + 1)) (Real.log (c + 1) + 1) c :=
      HasDerivAt.comp_add_const c 1 (Real.hasDerivAt_mul_log (x := c + 1) (by linarith))
    have h2 : HasDerivAt (fun x => x * Real.log x) (Real.log c + 1) c :=
      Real.hasDerivAt_mul_log hc0.ne'
    exact (h1.sub h2).congr_deriv (by ring)
  have hcont : ContinuousOn H (Set.Icc x y) := by
    intro c hc
    have hc0 : 0 < c := by linarith [hc.1]
    apply ContinuousAt.continuousWithinAt
    unfold H
    apply ContinuousAt.sub
    · apply ContinuousAt.mul (by fun_prop)
      exact (Real.continuousAt_log (by linarith)).comp (by fun_prop)
    · exact continuousAt_id.mul (Real.continuousAt_log hc0.ne')
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope H
    (fun c => Real.log (c + 1) - Real.log c) hxy hcont hderiv
  have hc0 : 0 < c := by linarith [hc.1]
  have hlog_eq : Real.log (c + 1) - Real.log c = Real.log ((c + 1) / c) := by
    rw [Real.log_div (by linarith) hc0.ne']
  have hup : Real.log ((c+1)/c) ≤ 1 / c := by
    have := Real.log_le_sub_one_of_pos (show 0 < (c+1)/c by positivity)
    have e : (c + 1) / c - 1 = 1 / c := by field_simp; ring
    linarith
  have hlow : 1 / (c + 1) ≤ Real.log ((c+1)/c) := by
    have := Real.one_sub_inv_le_log_of_pos (show 0 < (c+1)/c by positivity)
    have e : 1 - ((c + 1) / c)⁻¹ = 1 / (c + 1) := by field_simp; ring
    linarith
  have hyx : 0 < y - x := by linarith
  have hslope : H y - H x = (Real.log (c + 1) - Real.log c) * (y - x) := by
    rw [hceq]; field_simp
  rw [hslope, hlog_eq]
  constructor
  · have : 1 / (y + 1) ≤ 1 / (c + 1) :=
      one_div_le_one_div_of_le (by linarith) (by linarith [hc.2])
    calc (y - x) / (y + 1) = (y - x) * (1 / (y + 1)) := by ring
      _ ≤ (y - x) * Real.log ((c+1)/c) := mul_le_mul_of_nonneg_left (by linarith) hyx.le
      _ = Real.log ((c+1)/c) * (y - x) := by ring
  · have : 1 / c ≤ 1 / x := one_div_le_one_div_of_le (by linarith) hc.1.le
    calc Real.log ((c+1)/c) * (y - x) = (y - x) * Real.log ((c+1)/c) := by ring
      _ ≤ (y - x) * (1 / x) := mul_le_mul_of_nonneg_left (by linarith) hyx.le
      _ = (y - x) / x := by ring

lemma abel (E : ℕ → ℂ) (w : ℕ → ℝ) (a b : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (hw : ∀ n, a ≤ n → n + 1 < b → w (n+1) ≤ w n) (hw0 : ∀ n, a ≤ n → n < b → 0 ≤ w n)
    (hA : ∀ m, a < m → m ≤ b → ‖∑ n ∈ Finset.Ico a m, E n‖ ≤ K) (ha0 : 0 ≤ w a) :
    ‖∑ n ∈ Finset.Ico a b, (w n : ℂ) * E n‖ ≤ w a * K := by
  have hind : ∀ m, a ≤ m → m + 1 ≤ b →
      ‖(∑ n ∈ Finset.Ico a (m+1), (w n : ℂ) * E n) - (w m : ℂ) * ∑ n ∈ Finset.Ico a (m+1), E n‖
        ≤ (w a - w m) * K := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => intro _; simp
    | succ m hm ih =>
      intro hb
      have ih' := ih (by omega)
      rw [Finset.sum_Ico_succ_top (show a ≤ m + 1 by omega),
        Finset.sum_Ico_succ_top (show a ≤ m + 1 by omega)]
      have hre : (∑ n ∈ Finset.Ico a (m+1), (w n : ℂ) * E n) + (w (m+1) : ℂ) * E (m+1)
          - (w (m+1) : ℂ) * ((∑ n ∈ Finset.Ico a (m+1), E n) + E (m+1)) =
          ((∑ n ∈ Finset.Ico a (m+1), (w n : ℂ) * E n) - (w m : ℂ) * ∑ n ∈ Finset.Ico a (m+1), E n)
          + (((w m - w (m+1) : ℝ)) : ℂ) * ∑ n ∈ Finset.Ico a (m+1), E n := by
        push_cast; ring
      rw [hre]
      have hwm := hw m hm (by omega)
      have hA' := hA (m+1) (by omega) (by omega)
      calc _ ≤ _ + _ := norm_add_le _ _
        _ ≤ (w a - w m) * K + (w m - w (m+1)) * K := by
            gcongr
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
            exact mul_le_mul_of_nonneg_left hA' (by linarith)
        _ = (w a - w (m+1)) * K := by ring
  rcases Nat.lt_or_ge a b with h | h
  · obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
    have h1 := hind m (by omega) le_rfl
    have hwm := hw0 m (by omega) (by omega)
    have hA' := hA (m+1) (by omega) le_rfl
    have hsplit : (∑ n ∈ Finset.Ico a (m+1), (w n : ℂ) * E n) =
        ((∑ n ∈ Finset.Ico a (m+1), (w n : ℂ) * E n) - (w m : ℂ) * ∑ n ∈ Finset.Ico a (m+1), E n)
        + (w m : ℂ) * ∑ n ∈ Finset.Ico a (m+1), E n := by ring
    rw [hsplit]
    calc _ ≤ _ + _ := norm_add_le _ _
      _ ≤ (w a - w m) * K + w m * K := by
          gcongr
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwm]
          exact mul_le_mul_of_nonneg_left hA' hwm
      _ = w a * K := by ring
  · rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty, norm_zero]
    positivity

lemma H_step (x : ℝ) (hx : 1 ≤ x) : 1 / (x + 2) ≤ H (x + 1) - H x := by
  have h := (H_bounds x (x+1) hx (by linarith)).1
  have e : (x + 1 - x) / (x + 1 + 1) = 1 / (x + 2) := by ring
  rw [e] at h
  exact h

lemma H_upper (x y : ℝ) (hx : 1 ≤ x) (hxy : x ≤ y) : H y - H x ≤ (y - x) / x := by
  rcases eq_or_lt_of_le hxy with h | h
  · subst h; simp
  · exact (H_bounds x y hx h).2

lemma block_weighted (α β : ℝ) (hβ : 0 < β) (M N : ℕ) (hM1 : 1 ≤ M) (hM : 2 * β ≤ M)
    (hN : N ≤ 2 * M + 1) :
    ‖∑ n ∈ Finset.Ico M N, ((1 / Real.sqrt n : ℝ) : ℂ) * ee (α * n + β * n * Real.log n)‖ ≤
      (β + 2) * (5 / Real.sqrt (β / 3) + 2) := by
  set φ : ℕ → ℝ := fun n => α * n + β * n * Real.log n with hφ
  have hd : ∀ n : ℕ, φ (n+1) - φ n = α + β * H n := by
    intro n; simp only [hφ, H]; push_cast; ring
  have hM1r : (1:ℝ) ≤ M := by exact_mod_cast hM1
  set r := Real.sqrt M with hr
  set γ := Real.sqrt (β / 3) with hγ
  have hr0 : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hγ0 : 0 < γ := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = M := Real.sq_sqrt (by linarith)
  have hγ2 : γ ^ 2 = β / 3 := Real.sq_sqrt (by positivity)
  have hr1 : 1 ≤ r := Real.one_le_sqrt.2 hM1r
  set lam := γ^2 / r^2 with hlam
  set δ := γ / r with hδ
  have hlam0 : 0 < lam := by positivity
  have hδ0 : 0 < δ := by positivity
  have hδ2 : δ ≤ 1/2 := by
    rw [hδ, div_le_iff₀ hr0]
    nlinarith [hγ2, hr2]
  have hK : ∀ m, M < m → m ≤ N →
      ‖∑ n ∈ Finset.Ico M m, ee (φ n)‖ ≤ (β + 2) * (5 * r / γ + 2) := by
    intro m hm1 hm2
    have hb := block φ lam δ β hlam0 hδ0 hδ2 hβ.le M m ?_ ?_
    · have e1 : 2 * δ / lam = 2 * r / γ := by rw [hδ, hlam]; field_simp
      have e2 : 3 / δ = 3 * r / γ := by rw [hδ]; field_simp
      have e3 : 2 * δ / lam + 2 + 3 / δ = 5 * r / γ + 2 := by rw [e1, e2]; ring
      rw [e3] at hb
      exact hb
    · intro n hn1 hn2
      rw [hd, hd]
      have hn : (1:ℝ) ≤ n := by exact_mod_cast (le_trans hM1 hn1)
      have hstep := H_step n hn
      have hn3 : (n:ℝ) + 2 ≤ 3 * M := by
        have : n + 2 ≤ 3 * M := by omega
        exact_mod_cast this
      have hlamle : lam ≤ β * (1 / ((n:ℝ) + 2)) := by
        rw [hlam, hγ2, hr2, show β * (1 / ((n:ℝ) + 2)) = β / ((n:ℝ) + 2) by ring, div_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h4 := mul_le_mul_of_nonneg_left hstep hβ.le
      have h5 : β * (H ((n:ℝ)+1) - H n) = β * H ((n:ℝ)+1) - β * H n := mul_sub _ _ _
      push_cast
      linarith
    · intro n hn1 hn2
      rw [hd, hd]
      have hle1 : (M:ℝ) ≤ n := by exact_mod_cast hn1
      have hH := H_upper M n hM1r hle1
      have hle : ((n:ℝ) - M) / M ≤ 1 := by
        rw [div_le_one (by linarith)]
        have : n ≤ 2 * M := by omega
        have : (n:ℝ) ≤ 2 * M := by exact_mod_cast this
        linarith
      have h4 := mul_le_mul_of_nonneg_left (hH.trans hle) hβ.le
      have h5 : β * (H n - H M) = β * H n - β * H M := mul_sub _ _ _
      linarith
  have hw : ∀ n, M ≤ n → n + 1 < N →
      (fun n : ℕ => 1 / Real.sqrt (n : ℝ)) (n+1) ≤ (fun n : ℕ => 1 / Real.sqrt (n : ℝ)) n := by
    intro n hn1 _
    have hn : (1:ℝ) ≤ n := by exact_mod_cast le_trans hM1 hn1
    apply one_div_le_one_div_of_le
    · exact Real.sqrt_pos.2 (by linarith)
    · apply Real.sqrt_le_sqrt; push_cast; linarith
  have hab := abel (fun n => ee (φ n)) (fun n : ℕ => 1 / Real.sqrt (n : ℝ)) M N
    ((β + 2) * (5 * r / γ + 2)) (by positivity) hw (fun n _ _ => by positivity) hK (by positivity)
  calc _ = ‖∑ n ∈ Finset.Ico M N, (((fun n : ℕ => 1 / Real.sqrt (n:ℝ)) n : ℝ) : ℂ) *
        (fun n => ee (φ n)) n‖ := rfl
    _ ≤ 1 / Real.sqrt M * ((β + 2) * (5 * r / γ + 2)) := hab
    _ = (β + 2) * (5 / γ + 2 / r) := by rw [← hr]; field_simp
    _ ≤ (β + 2) * (5 / γ + 2) := by
        gcongr
        rw [div_le_iff₀ hr0]; linarith

lemma ee_neg (t : ℝ) : ee (-t) = (starRingEnd ℂ) (ee t) := by
  unfold ee
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

lemma pos_case (α β : ℝ) (hβ : 0 < β) :
    Asymptotics.IsBigO Filter.atTop (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N,
      ((1 / Real.sqrt n : ℝ) : ℂ) * ee (α * n + β * n * Real.log n))
      (fun N : ℕ => Real.log N) := by
  set F : ℕ → ℂ := fun n => ((1 / Real.sqrt n : ℝ) : ℂ) * ee (α * n + β * n * Real.log n) with hF
  set C := (β + 2) * (5 / Real.sqrt (β / 3) + 2) with hC
  have hC0 : 0 ≤ C := by positivity
  set M0 : ℕ := ⌈2 * β⌉₊ + 1 with hM0
  have hM01 : 1 ≤ M0 := by omega
  have hM0β : 2 * β ≤ M0 := by
    have := Nat.le_ceil (2 * β)
    rw [hM0]; push_cast; linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdy : ∀ N, M0 ≤ N → ‖∑ n ∈ Finset.Ico M0 N, F n‖ ≤ C * (Real.log N / Real.log 2 + 1) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro hN
      have hlogN : 0 ≤ Real.log N / Real.log 2 := div_nonneg (Real.log_natCast_nonneg N) hlog2.le
      by_cases hsmall : N ≤ 2 * M0 + 1
      · have := block_weighted α β hβ M0 N hM01 hM0β hsmall
        calc _ ≤ C := this
          _ ≤ C * (Real.log N / Real.log 2 + 1) := by nlinarith
      · have hh1 : M0 ≤ N / 2 := by omega
        have hh2 : N / 2 < N := by omega
        have hh3 : N ≤ 2 * (N / 2) + 1 := by omega
        rw [← Finset.sum_Ico_consecutive _ hh1 hh2.le]
        have ih1 := ih (N / 2) hh2 hh1
        have hM0r : (M0:ℝ) ≤ ((N/2 : ℕ):ℝ) := by exact_mod_cast hh1
        have hb := block_weighted α β hβ (N / 2) N (by omega) (by linarith) hh3
        have hhpos : (0:ℝ) < ((N/2 : ℕ) : ℝ) := by
          have : 1 ≤ N / 2 := by omega
          exact_mod_cast this
        have hNpos : (0:ℝ) < N := by
          have : 0 < N := by omega
          exact_mod_cast this
        have hlogh : Real.log ((N/2 : ℕ) : ℝ) ≤ Real.log N - Real.log 2 := by
          rw [← Real.log_div hNpos.ne' (by norm_num)]
          apply Real.log_le_log hhpos
          have : 2 * (N / 2) ≤ N := by omega
          have : (2:ℝ) * ((N/2 : ℕ) : ℝ) ≤ N := by exact_mod_cast this
          rw [le_div_iff₀ (by norm_num)]
          linarith
        have hdiv : Real.log ((N/2 : ℕ) : ℝ) / Real.log 2 ≤ Real.log N / Real.log 2 - 1 := by
          rw [div_le_iff₀ hlog2, sub_mul, div_mul_cancel₀ _ hlog2.ne']; linarith
        calc _ ≤ ‖∑ n ∈ Finset.Ico M0 (N/2), F n‖ + ‖∑ n ∈ Finset.Ico (N/2) N, F n‖ :=
              norm_add_le _ _
          _ ≤ C * (Real.log ((N/2 : ℕ) : ℝ) / Real.log 2 + 1) + C := add_le_add ih1 hb
          _ ≤ C * (Real.log N / Real.log 2 + 1) := by nlinarith
  set A0 := ‖∑ n ∈ Finset.Ico 1 M0, F n‖ with hA0
  have hA00 : 0 ≤ A0 := norm_nonneg _
  apply Asymptotics.IsBigO.of_bound (A0 + C * (2 / Real.log 2 + 1))
  rw [Filter.eventually_atTop]
  refine ⟨max M0 3, fun N hN => ?_⟩
  have hN1 : M0 ≤ N := le_of_max_le_left hN
  have hN3 : 3 ≤ N := le_of_max_le_right hN
  have hNr : (3:ℝ) ≤ N := by exact_mod_cast hN3
  have hlogN1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hsum : (∑ n ∈ Finset.Icc 1 N, F n) =
      (∑ n ∈ Finset.Ico 1 M0, F n) + ∑ n ∈ Finset.Ico M0 (N+1), F n := by
    rw [Finset.sum_Ico_consecutive _ hM01 (by omega), Finset.Ico_add_one_right_eq_Icc]
  have hd := hdy (N+1) (by omega)
  have hlogN1' : Real.log ((N+1 : ℕ) : ℝ) ≤ 2 * Real.log N := by
    have e : Real.log ((N:ℝ)^2) = 2 * Real.log N := by rw [Real.log_pow]; norm_num
    rw [← e]
    apply Real.log_le_log (by positivity)
    push_cast
    nlinarith
  have hnormg : ‖Real.log (N : ℝ)‖ = Real.log N := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  rw [hnormg]
  change ‖∑ n ∈ Finset.Icc 1 N, F n‖ ≤ _
  rw [hsum]
  have h2 : Real.log ((N+1 : ℕ) : ℝ) / Real.log 2 ≤ 2 / Real.log 2 * Real.log N := by
    rw [div_le_iff₀ hlog2]
    have : 2 / Real.log 2 * Real.log N * Real.log 2 = 2 * Real.log N := by field_simp
    linarith
  calc _ ≤ A0 + ‖∑ n ∈ Finset.Ico M0 (N+1), F n‖ := norm_add_le _ _
    _ ≤ A0 + C * (Real.log ((N+1 : ℕ) : ℝ) / Real.log 2 + 1) := by linarith
    _ ≤ A0 + C * (2 / Real.log 2 * Real.log N + Real.log N) := by gcongr
    _ ≤ (A0 + C * (2 / Real.log 2 + 1)) * Real.log N := by nlinarith

end OMA.Aux86476

open OMA.Aux86476

theorem OMA.solution : type_of% @OMA.S_mo_86476.main := by
  intro α β _ hβ
  rcases lt_or_gt_of_ne hβ with hneg | hpos
  · have h := pos_case (-α) (-β) (by linarith)
    rw [← Asymptotics.isBigO_norm_left] at h ⊢
    have heq : (fun N : ℕ => ‖OMA.S_mo_86476.S α β N‖) = (fun N : ℕ => ‖∑ n ∈ Finset.Icc 1 N,
        ((1 / Real.sqrt n : ℝ) : ℂ) * ee ((-α) * n + (-β) * n * Real.log n)‖) := by
      funext N
      have hc : (∑ n ∈ Finset.Icc 1 N, ((1 / Real.sqrt n : ℝ) : ℂ) *
          ee ((-α) * n + (-β) * n * Real.log n)) = (starRingEnd ℂ) (OMA.S_mo_86476.S α β N) := by
        unfold OMA.S_mo_86476.S
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro n _
        rw [map_mul, Complex.conj_ofReal]
        congr 1
        rw [show (-α) * (n:ℝ) + (-β) * n * Real.log n = -(α * n + β * n * Real.log n) by ring,
          ee_neg]
        rfl
      rw [hc, Complex.norm_conj]
    rw [heq]; exact h
  · exact pos_case α β hpos
