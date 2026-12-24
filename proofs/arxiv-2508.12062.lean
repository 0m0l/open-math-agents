import OMAStatements.S_arxiv_2508_12062
import Mathlib

open OMA.S_arxiv_2508_12062

private lemma two_mul_e2 {A : Type*} [CommRing A] {r : ℕ} (x : Fin r → A) :
    2 * e2 x = e1 x ^ 2 - ∑ i : Fin r, x i ^ 2 := by
  unfold e1 e2
  have hsq : (∑ i : Fin r, x i) ^ 2 = ∑ i : Fin r, ∑ j : Fin r, x i * x j := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  have hsplit : ∀ i j : Fin r,
      x i * x j = (if i < j then x i * x j else 0) +
        (if j < i then x i * x j else 0) +
        (if i = j then x i ^ 2 else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, not_lt.mpr h.le, h.ne]
    · subst h; simp [sq]
    · simp [h, not_lt.mpr h.le, h.ne']
  rw [hsq]
  have hsum : (∑ i : Fin r, ∑ j : Fin r, x i * x j) =
      (∑ i : Fin r, ∑ j : Fin r, if i < j then x i * x j else 0) +
      (∑ i : Fin r, ∑ j : Fin r, if j < i then x i * x j else 0) +
      (∑ i : Fin r, ∑ j : Fin r, if i = j then x i ^ 2 else 0) := by
    calc (∑ i : Fin r, ∑ j : Fin r, x i * x j)
        = ∑ i : Fin r, ∑ j : Fin r,
            ((if i < j then x i * x j else 0) +
              (if j < i then x i * x j else 0) +
              (if i = j then x i ^ 2 else 0)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
      _ = _ := by simp only [Finset.sum_add_distrib]
  have hswap : (∑ i : Fin r, ∑ j : Fin r, if j < i then x i * x j else 0) =
      ∑ i : Fin r, ∑ j : Fin r, if i < j then x i * x j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i < j <;> simp [h, mul_comm]
  have hdiag : (∑ i : Fin r, ∑ j : Fin r, if i = j then x i ^ 2 else 0) =
      ∑ i : Fin r, x i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => by simp
  rw [hsum, hswap, hdiag]
  ring

private lemma e1_twist {A : Type*} [CommRing A] {r : ℕ} (x : Fin r → A) (t : A) :
    e1 (twist x t) = e1 x + (r : A) * t := by
  unfold e1 twist
  simp [Finset.sum_add_distrib]

private lemma sum_sq_twist {A : Type*} [CommRing A] {r : ℕ} (x : Fin r → A) (t : A) :
    (∑ i : Fin r, (twist x t i) ^ 2) =
      (∑ i : Fin r, x i ^ 2) + 2 * t * e1 x + (r : A) * t ^ 2 := by
  unfold twist e1
  have h : ∀ i : Fin r, (x i + t) ^ 2 = x i ^ 2 + 2 * t * x i + t ^ 2 := fun i => by ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

private lemma two_mul_e2_twist {A : Type*} [CommRing A] {r : ℕ} (x : Fin r → A) (t : A) :
    2 * e2 (twist x t) =
      2 * e2 x + 2 * ((r : A) - 1) * t * e1 x + (r : A) * ((r : A) - 1) * t ^ 2 := by
  have h1 := two_mul_e2 (twist x t)
  have h0 := two_mul_e2 x
  rw [h1, e1_twist, sum_sq_twist]
  linear_combination -h0

private lemma bogomolov_twist {A : Type*} [CommRing A] {r : ℕ} (x : Fin r → A) (t : A) :
    bogomolov r (e1 (twist x t)) (e2 (twist x t)) = bogomolov r (e1 x) (e2 x) := by
  unfold bogomolov
  have h2 := two_mul_e2_twist x t
  rw [e1_twist]
  linear_combination (r : A) * h2

theorem OMA.solution : type_of% @OMA.S_arxiv_2508_12062.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R L₁ L₂ _ _ _ _ _ c
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext p <;> simp [higgsOp]
    · intro y; simp [higgsOp]
    · intro ψ hψ
      ext x
      have hx := hψ (x, 0)
      simpa [higgsOp] using hx
    · intro hc
      ext ⟨x, y⟩
      simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.inr_apply, Prod.mk.injEq,
        higgsOp, LinearMap.coe_mk, AddHom.coe_mk, true_and]
      constructor
      · intro hcx
        exact ⟨y, (hc (by simpa using hcx)).symm, rfl⟩
      · rintro ⟨y', hx, hy⟩
        subst hx
        simp
  · intro A _ r x t
    exact ⟨e1_twist x t, two_mul_e2_twist x t, bogomolov_twist x t⟩
  · intro n c1 c2
    have hpos : (2 * ((n : ℚ) + 1)) ≠ 0 := by positivity
    unfold bogomolov
    constructor
    · push_cast; field_simp [hpos]; ring
    · constructor
      · intro h
        have h' : (2 * ((n : ℚ) + 1)) * (c2 - (n : ℚ) / (2 * ((n : ℚ) + 1)) * c1 ^ 2) = 0 := by
          rw [h, mul_zero]
        have heq : (2 * ((n : ℚ) + 1)) * (c2 - (n : ℚ) / (2 * ((n : ℚ) + 1)) * c1 ^ 2) =
            2 * ((n : ℚ) + 1) * c2 - ((n : ℚ) + 1 - 1) * c1 ^ 2 := by
          field_simp [hpos]; ring
        push_cast; linarith
      · intro h
        push_cast at h
        have heq : c2 - (n : ℚ) / (2 * ((n : ℚ) + 1)) * c1 ^ 2 =
            (2 * ((n : ℚ) + 1) * c2 - ((n : ℚ) + 1 - 1) * c1 ^ 2) / (2 * ((n : ℚ) + 1)) := by
          field_simp [hpos]; ring
        rw [heq, h, zero_div]
  · intro n s degK degQ hn hK
    have hn_pos : (0 : ℚ) < (n : ℚ) := by positivity
    have hn1_pos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
    refine ⟨⟨by positivity, ?_⟩, ?_, ?_⟩
    · exact div_lt_div_of_pos_left hK hn_pos (by linarith)
    · intro hs hsn hQ hcond
      have hs_pos : (0 : ℚ) < (s : ℚ) := by positivity
      have h1 : (s : ℚ) * (-degK) + (n : ℚ) * degQ ≥ 0 := by
        have hmul : 0 ≤ ((n : ℚ) * (s : ℚ)) * ((-degK) / (n : ℚ) + degQ / (s : ℚ)) :=
          mul_nonneg (by positivity) hcond
        have heq : ((n : ℚ) * (s : ℚ)) * ((-degK) / (n : ℚ) + degQ / (s : ℚ)) =
            (s : ℚ) * (-degK) + (n : ℚ) * degQ := by
          field_simp [hn_pos.ne', hs_pos.ne']
        linarith
      have h2 : (s : ℚ) * (-degK) + ((n : ℚ) + 1) * degQ > 0 := by linarith
      have h3 : degK / ((n : ℚ) + 1) < degQ / (s : ℚ) := by
        rw [div_lt_div_iff₀ hn1_pos hs_pos]
        linarith
      exact ⟨h1, h2, h3⟩
    · intro hs hle
      have hlt : degK / ((n : ℚ) + 1) < degK / (n : ℚ) :=
        div_lt_div_of_pos_left hK hn_pos (by linarith)
      exact hlt.trans_le hle
  · intro n β degK hn hK
    have hn1_pos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
    dsimp only
    have hdet : (1 - ((n : ℚ) + 1) * β) * degK = ((n : ℚ) + 1) * ((1 / ((n : ℚ) + 1) - β) * degK) := by
      field_simp [hn1_pos.ne']
    have hμ_nonneg : 0 ≤ (1 / ((n : ℚ) + 1) - β) * degK ↔ β ≤ 1 / ((n : ℚ) + 1) := by
      constructor
      · intro h
        have : 0 ≤ 1 / ((n : ℚ) + 1) - β := nonneg_of_mul_nonneg_left h hK
        linarith
      · intro h
        exact mul_nonneg (by linarith) hK.le
    have hμ_pos : 0 < (1 / ((n : ℚ) + 1) - β) * degK ↔ β < 1 / ((n : ℚ) + 1) := by
      constructor
      · intro h
        have : 0 < 1 / ((n : ℚ) + 1) - β := pos_of_mul_pos_left h hK.le
        linarith
      · intro h
        exact mul_pos (by linarith) hK
    refine ⟨hdet, hμ_nonneg, hμ_pos, ?_, ?_, ?_⟩
    · rw [hdet, mul_nonneg_iff_of_pos_left hn1_pos, hμ_nonneg]
    · rw [hdet, mul_pos_iff_of_pos_left hn1_pos, hμ_pos]
    · intro hβpos hβle
      exact ⟨hμ_nonneg.mpr hβle, by nlinarith⟩
  · intro n pa paNorm degD degKC hn hpa hD hKC hbound
    have hpa_q : (paNorm : ℚ) ≤ (pa : ℚ) := by exact_mod_cast hpa
    have hD_q : (0 : ℚ) ≤ (degD : ℚ) := by exact_mod_cast hD
    have hfrac_pos : 0 < (1 / ((n : ℚ) + 1)) * degKC := by positivity
    have hge : 2 * (pa : ℚ) - 2 ≥ (1 / ((n : ℚ) + 1)) * degKC + (degD : ℚ) := by linarith
    have hpos_q : (0 : ℚ) < (2 * pa - 2 : ℤ) := by push_cast; linarith
    have hpos : 0 < 2 * pa - 2 := by exact_mod_cast hpos_q
    refine ⟨hge, hpos, by omega, by omega, by omega⟩
  · intro g degOC hOC
    refine ⟨by ring, ?_⟩
    intro hbound
    have hOC_q : (1 : ℚ) ≤ (degOC : ℚ) := by exact_mod_cast hOC
    have hg_q : (1 : ℚ) < (g : ℚ) := by linarith
    exact_mod_cast hg_q
  · intro c1sq c2 hc1 hmy
    have h1 : 1 / 3 ≤ c2 / c1sq := by
      rw [le_div_iff₀ hc1]
      linarith
    refine ⟨h1, by linarith, ?_⟩
    constructor
    · intro heq
      have hdiv : c2 / c1sq = 1 / 3 := by linarith
      have : c2 = (1 / 3) * c1sq := (div_eq_iff hc1.ne').mp hdiv
      linarith
    · intro hzero
      have hdiv : c2 / c1sq = 1 / 3 := by
        rw [div_eq_iff hc1.ne']
        linarith
      linarith
  · intro paNorm degD degKC α hD hKC hα hbound
    have hD_q : (0 : ℚ) ≤ (degD : ℚ) := by exact_mod_cast hD
    have hpos_q : (0 : ℚ) < (2 * paNorm - 2 : ℤ) := by
      push_cast
      have hmul : 0 < (1 - 2 * α) * degKC := mul_pos (by linarith) hKC
      linarith
    have hpos : 0 < 2 * paNorm - 2 := by exact_mod_cast hpos_q
    omega
