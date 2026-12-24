import OMAStatements.S_mo_469182
import Mathlib

open OMA.S_mo_469182 Matrix
open scoped Pointwise

private def mkSL (a b c d : ZMod 5) (h : a * d - b * c = 1) : SL25 :=
  ⟨!![a, b; c, d], by rw [det_fin_two_of]; exact h⟩

private lemma coe_mkSL (a b c d : ZMod 5) (h : a * d - b * c = 1) :
    (mkSL a b c d h : Matrix (Fin 2) (Fin 2) (ZMod 5)) = !![a, b; c, d] := rfl

private lemma coe_mul_sl (g h : SL25) :
    ((g * h : SL25) : Matrix (Fin 2) (Fin 2) (ZMod 5)) =
      (g : Matrix (Fin 2) (Fin 2) (ZMod 5)) * (h : Matrix (Fin 2) (Fin 2) (ZMod 5)) := rfl

private lemma coe_neg_sl (g : SL25) :
    ((-g : SL25) : Matrix (Fin 2) (Fin 2) (ZMod 5)) = -(g : Matrix (Fin 2) (Fin 2) (ZMod 5)) := rfl

private lemma coe_one_sl :
    ((1 : SL25) : Matrix (Fin 2) (Fin 2) (ZMod 5)) = 1 := rfl

private lemma sl_ext_entries {g h : SL25}
    (h00 : (g : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 0 = (h : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 0)
    (h01 : (g : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 1 = (h : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 1)
    (h10 : (g : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 0 = (h : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 0)
    (h11 : (g : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 1 = (h : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 1) :
    g = h := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

private lemma sl_det (g : SL25) :
    (g : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 0 * (g : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 1 -
    (g : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 1 * (g : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 0 = 1 := by
  have h := g.2
  rw [det_fin_two] at h
  exact h

private lemma sl_inv_coe (g : SL25) :
    ((g⁻¹ : SL25) : Matrix (Fin 2) (Fin 2) (ZMod 5)) =
      !![(g : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 1, -(g : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 1;
         -(g : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 0, (g : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 0] := by
  set M : Matrix (Fin 2) (Fin 2) (ZMod 5) := g.1
  have hmul : M * !![M 1 1, -M 0 1; -M 1 0, M 0 0] = 1 := by
    have hd := sl_det g
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
    · linear_combination hd
    · ring
    · ring
    · linear_combination hd
  have hdet : Matrix.det !![M 1 1, -M 0 1; -M 1 0, M 0 0] = 1 := by
    rw [det_fin_two_of]; linear_combination sl_det g
  have hgi : g * ⟨_, hdet⟩ = 1 := Subtype.ext hmul
  have : g⁻¹ = ⟨_, hdet⟩ := (eq_inv_of_mul_eq_one_right hgi).symm
  exact congrArg Subtype.val this

private lemma zmod5_mul_inv (a : ZMod 5) (ha : a ≠ 0) : a * a⁻¹ = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact mul_inv_cancel₀ ha

private def mT : SL25 := mkSL 1 1 0 1 (by decide)
private def mL : SL25 := mkSL 1 0 1 1 (by decide)
private def mI : SL25 := mkSL 2 0 0 3 (by decide)
private def mJ : SL25 := mkSL 0 1 4 0 (by decide)
private def mK : SL25 := mkSL 0 2 2 0 (by decide)
private def mX : SL25 := mkSL 1 1 2 3 (by decide)
private def mS : SL25 := mkSL 0 4 1 0 (by decide)

private lemma mT_inv : mT⁻¹ = mkSL 1 4 0 1 (by decide) :=
  (eq_inv_of_mul_eq_one_right (by
    apply sl_ext_entries <;> simp [mT, coe_mkSL, mul_apply, Fin.sum_univ_two]
    decide)).symm

private lemma mL_inv : mL⁻¹ = mkSL 1 0 4 1 (by decide) :=
  (eq_inv_of_mul_eq_one_right (by
    apply sl_ext_entries <;> simp [mL, coe_mkSL, mul_apply, Fin.sum_univ_two]
    decide)).symm

private lemma mI_inv : mI⁻¹ = mkSL 3 0 0 2 (by decide) :=
  (eq_inv_of_mul_eq_one_right (by
    apply sl_ext_entries <;> simp [mI, coe_mkSL, mul_apply, Fin.sum_univ_two]
    · decide
    · decide)).symm

private lemma mX_inv : mX⁻¹ = mkSL 3 4 3 1 (by decide) :=
  (eq_inv_of_mul_eq_one_right (by
    apply sl_ext_entries <;> (simp [mX, coe_mkSL, mul_apply, Fin.sum_univ_two]; decide))).symm

private lemma mS_inv : mS⁻¹ = mkSL 0 1 4 0 (by decide) :=
  (eq_inv_of_mul_eq_one_right (by
    apply sl_ext_entries <;> simp [mS, coe_mkSL, mul_apply, Fin.sum_univ_two]
    decide)).symm

private lemma mT_pow (n : ℕ) : mT ^ n = mkSL 1 (n : ZMod 5) 0 1 (by simp) := by
  induction n with
  | zero => apply sl_ext_entries <;> simp [coe_mkSL]
  | succ n ih =>
    rw [pow_succ, ih]
    apply sl_ext_entries <;> simp [mT, coe_mkSL, mul_apply, Fin.sum_univ_two]
    exact add_comm _ _

private lemma mL_pow (n : ℕ) : mL ^ n = mkSL 1 0 (n : ZMod 5) 1 (by simp) := by
  induction n with
  | zero => apply sl_ext_entries <;> simp [coe_mkSL]
  | succ n ih =>
    rw [pow_succ, ih]
    apply sl_ext_entries <;> simp [mL, coe_mkSL, mul_apply, Fin.sum_univ_two]

private lemma card_SL25 : Nat.card SL25 = 120 := by
  have hcardS : Fintype.card {v : ZMod 5 × ZMod 5 // v ≠ (0, 0)} = 24 := by decide
  let f : {v : ZMod 5 × ZMod 5 // v ≠ (0, 0)} × ZMod 5 → SL25 := fun ⟨⟨⟨a, c⟩, hne⟩, t⟩ =>
    if ha : a ≠ 0 then
      mkSL a t c ((1 + t * c) * a⁻¹) (by
        linear_combination (1 + t * c) * zmod5_mul_inv a ha)
    else
      have hc : c ≠ 0 := fun hc0 => hne (Prod.ext (not_not.mp ha) hc0)
      mkSL 0 (-c⁻¹) c t (by
        have h := zmod5_mul_inv c hc; linear_combination h)
  let g : SL25 → {v : ZMod 5 × ZMod 5 // v ≠ (0, 0)} × ZMod 5 := fun M =>
    (⟨((M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 0, (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 0), by
      intro h0
      have h1 : (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 0 = 0 := congrArg Prod.fst h0
      have h2 : (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 0 = 0 := congrArg Prod.snd h0
      have hd := sl_det M
      simp [h1, h2] at hd
      exact (by decide : (0 : ZMod 5) ≠ 1) hd⟩,
    if (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 0 ≠ 0 then
      (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 1
    else
      (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 1)
  have hfg : Function.LeftInverse g f := by
    rintro ⟨⟨⟨a, c⟩, hne⟩, t⟩
    by_cases ha : a ≠ 0
    · apply Prod.ext
      · apply Subtype.ext; apply Prod.ext <;> simp [f, g, ha, coe_mkSL]
      · simp [f, g, ha, coe_mkSL]
    · have ha0 : a = 0 := not_not.mp ha
      subst ha0
      apply Prod.ext
      · apply Subtype.ext; apply Prod.ext <;> simp [f, g, coe_mkSL]
      · simp [f, g, coe_mkSL]
  have hgf : Function.RightInverse g f := by
    intro M
    have hd : (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 0 * (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 1 -
        (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 1 * (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 0 = 1 := sl_det M
    by_cases ha : (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 0 = 0
    · have hc : (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 0 ≠ 0 := by
        intro hc0; simp [ha, hc0] at hd; exact (by decide : (0 : ZMod 5) ≠ 1) hd
      have hinv := zmod5_mul_inv ((M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 0) hc
      apply sl_ext_entries
      · simp [f, g, ha, coe_mkSL]
      · simp only [f, g, ha, ne_eq, not_true_eq_false, ↓reduceIte, ↓reduceDIte, coe_mkSL,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hbc : -(M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 1 * (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 0 = 1 := by
          rw [ha] at hd; linear_combination hd
        calc -((M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 0)⁻¹
            = -((M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 0)⁻¹ *
              (-(M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 1 * (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 0) := by
                rw [hbc, mul_one]
          _ = (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 1 *
              ((M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 0 * ((M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 0)⁻¹) := by ring
          _ = (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 1 := by rw [hinv, mul_one]
      · simp [f, g, ha, coe_mkSL]
      · simp [f, g, ha, coe_mkSL]
    · have hinv := zmod5_mul_inv ((M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 0) ha
      apply sl_ext_entries
      · simp [f, g, ha, coe_mkSL]
      · simp [f, g, ha, coe_mkSL]
      · simp [f, g, ha, coe_mkSL]
      · simp only [f, g, ha, ne_eq, not_false_eq_true, ↓reduceIte, ↓reduceDIte, coe_mkSL,
          Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
        calc (1 + (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 1 * (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 0) *
              ((M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 0)⁻¹
            = ((M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 0 * (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 1) *
              ((M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 0)⁻¹ := by congr 1; linear_combination -hd
          _ = (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 1 *
              ((M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 0 * ((M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 0)⁻¹) := by ring
          _ = (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 1 := by rw [hinv, mul_one]
  have heq : SL25 ≃ {v : ZMod 5 × ZMod 5 // v ≠ (0, 0)} × ZMod 5 := ⟨g, f, hgf, hfg⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_congr heq, Fintype.card_prod, hcardS, ZMod.card]

private lemma sl25_perfect : commutator SL25 = ⊤ := by
  have hT_mem : mT ∈ commutator SL25 := by
    have hcomm : mI * mT * mI⁻¹ * mT⁻¹ = mT ^ 3 := by
      rw [mI_inv, mT_inv, mT_pow]
      apply sl_ext_entries <;>
        simp [mI, mT, coe_mkSL, mul_apply, Fin.sum_univ_two] <;> decide
    have hmem : mI * mT * mI⁻¹ * mT⁻¹ ∈ commutator SL25 := by
      have h := Subgroup.commutator_mem_commutator (Subgroup.mem_top mI) (Subgroup.mem_top mT)
      rw [commutatorElement_def] at h
      exact h
    rw [hcomm] at hmem
    have h6 : (mT ^ 3) ^ 2 = mT := by
      rw [← pow_mul, mT_pow]
      apply sl_ext_entries <;> simp [mT, coe_mkSL] <;> decide
    rw [← h6]
    exact pow_mem hmem 2
  have hL_mem : mL ∈ commutator SL25 := by
    have hcomm : mI⁻¹ * mL * mI * mL⁻¹ = mL ^ 3 := by
      rw [mI_inv, mL_inv, mL_pow]
      apply sl_ext_entries <;>
        simp [mI, mL, coe_mkSL, mul_apply, Fin.sum_univ_two] <;> decide
    have hmem : mI⁻¹ * mL * mI * mL⁻¹ ∈ commutator SL25 := by
      have h := Subgroup.commutator_mem_commutator (Subgroup.mem_top mI⁻¹) (Subgroup.mem_top mL)
      rw [commutatorElement_def, inv_inv] at h
      exact h
    rw [hcomm] at hmem
    have h6 : (mL ^ 3) ^ 2 = mL := by
      rw [← pow_mul, mL_pow]
      apply sl_ext_entries <;> simp [mL, coe_mkSL] <;> decide
    rw [← h6]
    exact pow_mem hmem 2
  have hU : ∀ b : ZMod 5, mkSL 1 b 0 1 (by simp) ∈ commutator SL25 := fun b => by
    have : mkSL 1 b 0 1 (by simp) = mT ^ b.val := by rw [mT_pow]; simp
    rw [this]; exact pow_mem hT_mem b.val
  have hV : ∀ c : ZMod 5, mkSL 1 0 c 1 (by simp) ∈ commutator SL25 := fun c => by
    have : mkSL 1 0 c 1 (by simp) = mL ^ c.val := by rw [mL_pow]; simp
    rw [this]; exact pow_mem hL_mem c.val
  have hS_mem : mS ∈ commutator SL25 := by
    have hS_eq : mS = mkSL 1 4 0 1 (by simp) * mL * mkSL 1 4 0 1 (by simp) := by
      apply sl_ext_entries <;> simp [mS, mL, coe_mkSL, mul_apply, Fin.sum_univ_two] <;> decide
    rw [hS_eq]
    exact mul_mem (mul_mem (hU 4) hL_mem) (hU 4)
  have hdiag : ∀ a : ZMod 5, (ha : a ≠ 0) → mkSL a 0 0 a⁻¹ (by
      linear_combination zmod5_mul_inv a ha) ∈ commutator SL25 := by
    intro a ha
    have hinv := zmod5_mul_inv a ha
    have h4 : (4 : ZMod 5) = -1 := by decide
    have heq : mkSL a 0 0 a⁻¹ (by linear_combination hinv) =
        mkSL 1 (-a) 0 1 (by simp) * mkSL 1 0 a⁻¹ 1 (by simp) *
        mkSL 1 (-a) 0 1 (by simp) * mS⁻¹ := by
      rw [mS_inv]
      apply sl_ext_entries <;>
        simp [coe_mkSL, mul_apply, Fin.sum_univ_two, h4]
      · linear_combination -a * hinv
      · linear_combination hinv
      · linear_combination -hinv
    rw [heq]
    exact mul_mem (mul_mem (mul_mem (hU (-a)) (hV a⁻¹)) (hU (-a))) (inv_mem hS_mem)
  have hupper_nz : ∀ g : SL25,
      (g : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 0 ≠ 0 → g ∈ commutator SL25 := by
    intro g ha
    set a := (g : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 0
    set b := (g : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 1
    set c := (g : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 0
    set d := (g : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 1
    have hd : a * d - b * c = 1 := sl_det g
    have hinv := zmod5_mul_inv a ha
    have hfac : g = mkSL 1 0 (c * a⁻¹) 1 (by simp) *
        mkSL a 0 0 a⁻¹ (by linear_combination hinv) *
        mkSL 1 (b * a⁻¹) 0 1 (by simp) := by
      apply sl_ext_entries <;> simp [coe_mkSL, mul_apply, Fin.sum_univ_two]
      · rfl
      · change b = a * (b * a⁻¹); linear_combination -b * hinv
      · change c = c * a⁻¹ * a; linear_combination -c * hinv
      · change d = c * a⁻¹ * a * (b * a⁻¹) + a⁻¹
        calc d = d * (a * a⁻¹) := by rw [hinv, mul_one]
          _ = (1 + b * c) * a⁻¹ := by linear_combination a⁻¹ * hd
          _ = c * a⁻¹ * a * (b * a⁻¹) + a⁻¹ := by
                linear_combination -c * b * a⁻¹ * hinv
    rw [hfac]
    exact mul_mem (mul_mem (hV (c * a⁻¹)) (hdiag a ha)) (hU (b * a⁻¹))
  rw [eq_top_iff]
  intro g _
  by_cases ha : (g : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 0 ≠ 0
  · exact hupper_nz g ha
  · have ha0 : (g : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 0 = 0 := not_not.mp ha
    have hc : (g : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 0 ≠ 0 := by
      intro hc0; have hd := sl_det g; simp [ha0, hc0] at hd; exact (by decide : (0 : ZMod 5) ≠ 1) hd
    have hsg0 : ((mS * g : SL25) : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 0 ≠ 0 := by
      simp [mS, coe_mkSL, mul_apply, Fin.sum_univ_two]
      show (4 : ZMod 5) * (g : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 0 ≠ 0
      rw [show (4 : ZMod 5) = -1 by decide, neg_one_mul, neg_ne_zero]
      exact hc
    have hsg := hupper_nz (mS * g) hsg0
    have : g = mS⁻¹ * (mS * g) := by group
    rw [this]
    exact mul_mem (inv_mem hS_mem) hsg

private lemma sl25_center_iff (g : SL25) : g ∈ Subgroup.center SL25 ↔ g = 1 ∨ g = -1 := by
  constructor
  · intro hg
    set N : Matrix (Fin 2) (Fin 2) (ZMod 5) := g.1
    have hT : g * mT = mT * g := (Subgroup.mem_center_iff.mp hg mT).symm
    have hL : g * mL = mL * g := (Subgroup.mem_center_iff.mp hg mL).symm
    have h00T := congrArg (fun x : SL25 => (x : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 0) hT
    have h01T := congrArg (fun x : SL25 => (x : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 1) hT
    have h00L := congrArg (fun x : SL25 => (x : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 0) hL
    simp only [coe_mul_sl, mT, mL, coe_mkSL, mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul, mul_one, zero_mul, mul_zero, add_zero] at h00T h01T h00L
    have hc : N 1 0 = 0 := by linear_combination -h00T
    have hb : N 0 1 = 0 := by linear_combination h00L
    have had : N 0 0 = N 1 1 := by linear_combination h01T
    have hd : N 0 0 * N 0 0 = 1 := by
      have h : N 0 0 * N 1 1 - N 0 1 * N 1 0 = 1 := sl_det g
      rw [hb, hc, ← had] at h; simpa using h
    have ha_cases : N 0 0 = 1 ∨ N 0 0 = -1 := by
      generalize N 0 0 = a at hd
      fin_cases a
      · exfalso; exact (by decide : (0 : ZMod 5) * 0 ≠ 1) hd
      · exact Or.inl rfl
      · exfalso; exact (by decide : (2 : ZMod 5) * 2 ≠ 1) hd
      · exfalso; exact (by decide : (3 : ZMod 5) * 3 ≠ 1) hd
      · exact Or.inr rfl
    rcases ha_cases with h1 | hm1
    · left; apply sl_ext_entries
      · exact h1
      · exact hb
      · exact hc
      · exact had.symm.trans h1
    · right; apply sl_ext_entries
      · exact hm1
      · show N 0 1 = -0; simp [hb]
      · show N 1 0 = -0; simp [hc]
      · exact had.symm.trans hm1
  · rintro (rfl | rfl)
    · exact one_mem _
    · rw [Subgroup.mem_center_iff]; intro h
      apply sl_ext_entries <;> simp

private lemma card_center_sl25 : Nat.card (Subgroup.center SL25) = 2 := by
  have hne : (1 : SL25) ≠ -1 := by
    intro h
    have := congrArg (fun x : SL25 => (x : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 0) h
    simp at this
    exact (by decide : (1 : ZMod 5) ≠ -1) this
  let e : Bool ≃ Subgroup.center SL25 :=
    { toFun := fun b => if b then ⟨1, (sl25_center_iff 1).mpr (Or.inl rfl)⟩
                        else ⟨-1, (sl25_center_iff (-1)).mpr (Or.inr rfl)⟩
      invFun := fun g => decide (g.1 = 1)
      left_inv := fun b => by cases b <;> simp [hne.symm]
      right_inv := fun ⟨g, hg⟩ => by
        rcases (sl25_center_iff g).mp hg with rfl | rfl <;> simp [hne.symm] }
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_bool]

private def qMat : Fin 8 → Matrix (Fin 2) (Fin 2) (ZMod 5)
  | 0 => !![1, 0; 0, 1]
  | 1 => !![4, 0; 0, 4]
  | 2 => !![2, 0; 0, 3]
  | 3 => !![3, 0; 0, 2]
  | 4 => !![0, 1; 4, 0]
  | 5 => !![0, 4; 1, 0]
  | 6 => !![0, 2; 2, 0]
  | 7 => !![0, 3; 3, 0]

private def qList : Fin 8 → SL25
  | 0 => 1
  | 1 => -1
  | 2 => mI
  | 3 => -mI
  | 4 => mJ
  | 5 => -mJ
  | 6 => mK
  | 7 => -mK

private lemma qList_coe (a : Fin 8) :
    (qList a : Matrix (Fin 2) (Fin 2) (ZMod 5)) = qMat a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [qList, qMat, mI, mJ, mK, coe_mkSL] <;> decide

private def qMulIdx : Fin 8 → Fin 8 → Fin 8
  | 0, b => b
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2 | 1, 4 => 5 | 1, 5 => 4 | 1, 6 => 7 | 1, 7 => 6
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 1 | 2, 3 => 0 | 2, 4 => 6 | 2, 5 => 7 | 2, 6 => 5 | 2, 7 => 4
  | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 0 | 3, 3 => 1 | 3, 4 => 7 | 3, 5 => 6 | 3, 6 => 4 | 3, 7 => 5
  | 4, 0 => 4 | 4, 1 => 5 | 4, 2 => 7 | 4, 3 => 6 | 4, 4 => 1 | 4, 5 => 0 | 4, 6 => 2 | 4, 7 => 3
  | 5, 0 => 5 | 5, 1 => 4 | 5, 2 => 6 | 5, 3 => 7 | 5, 4 => 0 | 5, 5 => 1 | 5, 6 => 3 | 5, 7 => 2
  | 6, 0 => 6 | 6, 1 => 7 | 6, 2 => 4 | 6, 3 => 5 | 6, 4 => 3 | 6, 5 => 2 | 6, 6 => 1 | 6, 7 => 0
  | 7, 0 => 7 | 7, 1 => 6 | 7, 2 => 5 | 7, 3 => 4 | 7, 4 => 2 | 7, 5 => 3 | 7, 6 => 0 | 7, 7 => 1

private def qInvIdx : Fin 8 → Fin 8
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4 | 6 => 7 | 7 => 6

private def qConjXIdx : Fin 8 → Fin 8
  | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 5 | 4 => 6 | 5 => 7 | 6 => 2 | 7 => 3

private lemma qList_mul (a b : Fin 8) : qList a * qList b = qList (qMulIdx a b) := by
  apply sl_ext_entries <;>
    simp only [coe_mul_sl, qList_coe, mul_apply, Fin.sum_univ_two] <;>
    fin_cases a <;> fin_cases b <;> decide

private lemma qList_inv_mul (a : Fin 8) : qList a * qList (qInvIdx a) = 1 := by
  apply sl_ext_entries <;>
    simp only [coe_mul_sl, coe_one_sl, qList_coe, mul_apply, Fin.sum_univ_two] <;>
    fin_cases a <;> decide

private def Q8 : Subgroup SL25 where
  carrier := Set.range qList
  one_mem' := ⟨0, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨qMulIdx a b, (qList_mul a b).symm⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨qInvIdx a, eq_inv_of_mul_eq_one_right (qList_inv_mul a)⟩

private lemma qList_inj : Function.Injective qList := by
  intro a b h
  have hm : qMat a = qMat b := by rw [← qList_coe, ← qList_coe, h]
  have hpair : (qMat a 0 0, qMat a 0 1) = (qMat b 0 0, qMat b 0 1) :=
    Prod.ext (congrFun (congrFun hm 0) 0) (congrFun (congrFun hm 0) 1)
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert hpair; decide)

private lemma card_Q8 : Nat.card Q8 = 8 := by
  let e : Fin 8 ≃ Q8 := Equiv.ofBijective (fun a => ⟨qList a, ⟨a, rfl⟩⟩)
    ⟨fun a b h => qList_inj (congrArg Subtype.val h), fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma mX_conj_qList (a : Fin 8) : mX * qList a * mX⁻¹ = qList (qConjXIdx a) := by
  rw [mX_inv]
  apply sl_ext_entries <;>
    simp only [coe_mul_sl, qList_coe, mX, coe_mkSL, mul_apply, Fin.sum_univ_two] <;>
    fin_cases a <;> decide

private lemma mX_conj_Q8 (g : SL25) (hg : g ∈ Q8) : mX * g * mX⁻¹ ∈ Q8 := by
  rcases hg with ⟨a, rfl⟩
  exact ⟨qConjXIdx a, (mX_conj_qList a).symm⟩

private lemma mX_order : orderOf mX = 3 := by
  have h3 : mX ^ 3 = 1 := by
    apply sl_ext_entries <;> simp [pow_succ, mX, coe_mkSL, mul_apply, Fin.sum_univ_two] <;> decide
  have h1 : mX ≠ 1 := by
    intro h
    have := congrArg (fun x : SL25 => (x : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 1) h
    simp [mX, coe_mkSL] at this
    exact (by decide : (1 : ZMod 5) ≠ 0) this
  exact orderOf_eq_prime h3 h1

private lemma mT_order : orderOf mT = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5 : mT ^ 5 = 1 := by
    rw [mT_pow]; apply sl_ext_entries <;> simp [coe_mkSL]
    exact ZMod.natCast_self 5
  have h1 : mT ≠ 1 := by
    intro h
    have := congrArg (fun x : SL25 => (x : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 1) h
    simp [mT, coe_mkSL] at this
  exact orderOf_eq_prime h5 h1

private lemma not_qList_pair (w : SL25) (p00 p01 : ZMod 5)
    (hw00 : (w : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 0 = p00)
    (hw01 : (w : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 1 = p01)
    (hno : ∀ a : Fin 8, ¬ (qMat a 0 0 = p00 ∧ qMat a 0 1 = p01)) : w ∉ Q8 := by
  rintro ⟨a, ha⟩
  have h00 := congrArg (fun x : SL25 => (x : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 0) ha
  have h01 := congrArg (fun x : SL25 => (x : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 1) ha
  rw [qList_coe] at h00 h01
  exact hno a ⟨h00.trans hw00, h01.trans hw01⟩

private lemma sylow_smul_mem {g u : SL25} {P : Sylow 2 SL25} (hu : u ∈ P.toSubgroup) :
    g * u * g⁻¹ ∈ (g • P).toSubgroup := by
  change g * u * g⁻¹ ∈ (MulAut.conj g • P.toSubgroup)
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  simpa [MulAut.conj_apply, mul_assoc] using hu

private lemma sylow_mem_smul_imp {g w : SL25} {P : Sylow 2 SL25}
    (hw : w ∈ (g • P).toSubgroup) : g⁻¹ * w * g ∈ P.toSubgroup := by
  change w ∈ (MulAut.conj g • P.toSubgroup) at hw
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hw
  simpa [MulAut.conj_apply, mul_assoc] using hw

private lemma sl25_quotient_iso_A5 :
    Nonempty ((SL25 ⧸ Subgroup.center SL25) ≃* alternatingGroup (Fin 5)) := by
  let P0 : Sylow 2 SL25 := Sylow.ofCard Q8 (by
    rw [card_Q8, card_SL25]
    have hfac : (120 : ℕ).factorization 2 = 3 := by
      rw [show (120 : ℕ) = 2 ^ 3 * 15 by norm_num,
        Nat.factorization_mul (by norm_num) (by norm_num),
        Finsupp.add_apply, Nat.Prime.factorization_pow (by decide),
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 15)]
      simp
    rw [hfac]; norm_num)
  have hP0_sub : P0.toSubgroup = Q8 := rfl
  have hmX_norm : mX ∈ Subgroup.normalizer (Q8 : Set SL25) := by
    rw [Subgroup.mem_normalizer_iff]
    intro g
    constructor
    · exact mX_conj_Q8 g
    · intro hg
      have h3 : mX ^ 3 = 1 := by
        apply sl_ext_entries <;> simp [pow_succ, mX, coe_mkSL, mul_apply, Fin.sum_univ_two] <;> decide
      have heq : mX * (mX * (mX * g * mX⁻¹) * mX⁻¹) * mX⁻¹ = g := by
        calc mX * (mX * (mX * g * mX⁻¹) * mX⁻¹) * mX⁻¹
            = mX ^ 3 * g * (mX ^ 3)⁻¹ := by rw [pow_succ, pow_succ, pow_one]; group
          _ = g := by rw [h3]; group
      rw [← heq]
      exact mX_conj_Q8 _ (mX_conj_Q8 _ hg)
  have h8_dvd_N : 8 ∣ Nat.card (Subgroup.normalizer (Q8 : Set SL25)) := by
    rw [← card_Q8]
    exact Subgroup.card_dvd_of_le Subgroup.le_normalizer
  have h3_dvd_N : 3 ∣ Nat.card (Subgroup.normalizer (Q8 : Set SL25)) := by
    let xN : Subgroup.normalizer (Q8 : Set SL25) := ⟨mX, hmX_norm⟩
    have hxN_ord : orderOf xN = 3 := by rw [Subgroup.orderOf_mk, mX_order]
    rw [← hxN_ord]
    exact orderOf_dvd_natCard xN
  have h24_dvd_N : 24 ∣ Nat.card (Subgroup.normalizer (Q8 : Set SL25)) :=
    (by decide : Nat.Coprime 8 3).mul_dvd_of_dvd_of_dvd h8_dvd_N h3_dvd_N
  have hmTmI : mT * mI * mT⁻¹ = mkSL 2 1 0 3 (by decide) := by
    rw [mT_inv]
    apply sl_ext_entries <;>
      simp [mT, mI, coe_mkSL, mul_apply, Fin.sum_univ_two]
    decide
  have hTmI_not_Q8 : mT * mI * mT⁻¹ ∉ Q8 := by
    rw [hmTmI]
    exact not_qList_pair _ 2 1 rfl rfl (by decide)
  have hcard_sylow : Nat.card (Sylow 2 SL25) = 5 := by
    have hidx : Nat.card (Sylow 2 SL25) = (Subgroup.normalizer (Q8 : Set SL25)).index :=
      Sylow.card_eq_index_normalizer P0
    have hmul : Nat.card (Subgroup.normalizer (Q8 : Set SL25)) *
        (Subgroup.normalizer (Q8 : Set SL25)).index = 120 := by
      rw [Subgroup.card_mul_index, card_SL25]
    have hdvd5 : Nat.card (Sylow 2 SL25) ∣ 5 := by
      rw [hidx]
      obtain ⟨k, hk⟩ := h24_dvd_N
      have hprod : k * (Subgroup.normalizer (Q8 : Set SL25)).index = 5 := by
        rw [hk] at hmul; linarith
      exact ⟨k, by linarith⟩
    have hgt1 : 1 < Nat.card (Sylow 2 SL25) := by
      have hne : mT • P0 ≠ P0 := by
        intro heq
        have hmem : mT * mI * mT⁻¹ ∈ Q8 := by
          have h2 : mT * mI * mT⁻¹ ∈ (mT • P0).toSubgroup :=
            sylow_smul_mem (⟨2, rfl⟩ : mI ∈ P0.toSubgroup)
          rwa [heq, hP0_sub] at h2
        exact hTmI_not_Q8 hmem
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card_iff.mpr ⟨mT • P0, P0, hne⟩
    have hp5 : Nat.Prime 5 := by decide
    rcases hp5.eq_one_or_self_of_dvd _ hdvd5 with h1 | h5
    · omega
    · exact h5
  let e : Sylow 2 SL25 ≃ Fin 5 :=
    Fintype.equivFinOfCardEq (by rwa [← Nat.card_eq_fintype_card])
  let act : SL25 →* Equiv.Perm (Sylow 2 SL25) := MulAction.toPermHom SL25 (Sylow 2 SL25)
  let phi : SL25 →* Equiv.Perm (Fin 5) :=
    { toFun := fun g => e.symm.trans ((act g).trans e)
      map_one' := by ext i; simp [act]
      map_mul' := fun a b => by ext i; simp [act, mul_smul] }
  have hsign_one : ∀ g : SL25, Equiv.Perm.sign (phi g) = 1 := by
    have htriv : Equiv.Perm.sign.comp phi = 1 := by
      have hcomm_le : commutator SL25 ≤ (Equiv.Perm.sign.comp phi).ker :=
        Abelianization.commutator_subset_ker _
      rw [sl25_perfect] at hcomm_le
      ext g
      exact congrArg Units.val (show (Equiv.Perm.sign.comp phi) g = 1 from hcomm_le (Subgroup.mem_top g))
    intro g
    exact congrFun (congrArg DFunLike.coe htriv) g
  let psi : SL25 →* alternatingGroup (Fin 5) :=
    { toFun := fun g => ⟨phi g, Equiv.Perm.mem_alternatingGroup.mpr (hsign_one g)⟩
      map_one' := Subtype.ext (map_one phi)
      map_mul' := fun a b => Subtype.ext (map_mul phi a b) }
  have hT_ne : psi mT ≠ 1 := by
    intro h
    have hact : mT • P0 = P0 := by
      have hphi : phi mT = 1 := congrArg Subtype.val h
      have := congrArg (fun σ : Equiv.Perm (Fin 5) => σ (e P0)) hphi
      simp [phi, act] at this
      exact this
    have hmem : mT * mI * mT⁻¹ ∈ Q8 := by
      have h2 : mT * mI * mT⁻¹ ∈ (mT • P0).toSubgroup :=
        sylow_smul_mem (⟨2, rfl⟩ : mI ∈ P0.toSubgroup)
      rwa [hact, hP0_sub] at h2
    exact hTmI_not_Q8 hmem
  have hordT : orderOf (psi mT) = 5 := by
    have hdvd : orderOf (psi mT) ∣ 5 := by
      have h := orderOf_map_dvd psi mT
      rwa [mT_order] at h
    have hne1 : orderOf (psi mT) ≠ 1 := fun h => hT_ne (orderOf_eq_one_iff.mp h)
    rcases (by decide : Nat.Prime 5).eq_one_or_self_of_dvd _ hdvd with h1 | h5
    · exact absurd h1 hne1
    · exact h5
  have hconj_ne_TQ : ∀ g : SL25, mT⁻¹ * (g * (mT * mI * mT⁻¹) * g⁻¹) * mT ∉ Q8 →
      psi g ≠ 1 := by
    intro g hnot h
    have hphi : phi g = 1 := congrArg Subtype.val h
    have hact : g • (mT • P0) = mT • P0 := by
      have := congrArg (fun σ : Equiv.Perm (Fin 5) => σ (e (mT • P0))) hphi
      simp [phi, act] at this
      exact this
    have h1 : mT * mI * mT⁻¹ ∈ (mT • P0).toSubgroup :=
      sylow_smul_mem (⟨2, rfl⟩ : mI ∈ P0.toSubgroup)
    have h2 : g * (mT * mI * mT⁻¹) * g⁻¹ ∈ (mT • P0).toSubgroup := by
      have := sylow_smul_mem (g := g) h1
      rwa [hact] at this
    exact hnot (sylow_mem_smul_imp h2)
  have hX_ne : psi mX ≠ 1 := hconj_ne_TQ mX (by
    rw [hmTmI, mT_inv, mX_inv]
    exact not_qList_pair _ 3 3
      (by simp [mT, mX, coe_mkSL, mul_apply, Fin.sum_univ_two]; decide)
      (by simp [mT, mX, coe_mkSL, mul_apply, Fin.sum_univ_two]; decide)
      (by decide))
  have hI_ne : psi mI ≠ 1 := hconj_ne_TQ mI (by
    rw [hmTmI, mT_inv, mI_inv]
    exact not_qList_pair _ 2 3
      (by simp [mT, mI, coe_mkSL, mul_apply, Fin.sum_univ_two]; decide)
      (by simp [mT, mI, coe_mkSL, mul_apply, Fin.sum_univ_two]; decide)
      (by decide))
  have hordX : orderOf (psi mX) = 3 := by
    have hdvd : orderOf (psi mX) ∣ 3 := by
      rw [show (3 : ℕ) = orderOf mX from mX_order.symm]
      exact orderOf_map_dvd psi mX
    have hne1 : orderOf (psi mX) ≠ 1 := fun h => hX_ne (orderOf_eq_one_iff.mp h)
    rcases (by decide : Nat.Prime 3).eq_one_or_self_of_dvd _ hdvd with h1 | h3
    · exact absurd h1 hne1
    · exact h3
  have hmI_sq : mI ^ 2 = -1 := by
    apply sl_ext_entries <;>
      simp [pow_succ, mI, coe_mkSL, mul_apply, Fin.sum_univ_two] <;> decide
  have hcenter_le_ker : Subgroup.center SL25 ≤ psi.ker := by
    intro g hg
    change psi g = 1
    apply Subtype.ext
    ext i
    have hact : g • (e.symm i) = e.symm i := by
      apply Sylow.ext; ext u
      constructor
      · intro hu
        have hv : g⁻¹ * u * g ∈ (e.symm i).toSubgroup := sylow_mem_smul_imp hu
        have hcomm : g⁻¹ * u * g = u := by
          have := (Subgroup.mem_center_iff.mp hg u).symm
          calc g⁻¹ * u * g = g⁻¹ * (u * g) := mul_assoc _ _ _
            _ = g⁻¹ * (g * u) := by rw [← this]
            _ = u := by group
        rwa [hcomm] at hv
      · intro hu
        have hcomm : g * u * g⁻¹ = u := by
          have := (Subgroup.mem_center_iff.mp hg u).symm
          calc g * u * g⁻¹ = u * g * g⁻¹ := by rw [this]
            _ = u := by group
        have := sylow_smul_mem (g := g) hu
        rwa [hcomm] at this
    change (e (g • e.symm i)).1 = i.1
    rw [hact, Equiv.apply_symm_apply]
  have hordI : orderOf (psi mI) = 2 := by
    have h2 : (psi mI) ^ 2 = 1 := by
      rw [← map_pow, hmI_sq]
      exact hcenter_le_ker ((sl25_center_iff (-1)).mpr (Or.inr rfl))
    exact orderOf_eq_prime h2 hI_ne
  have h5_dvd : 5 ∣ Nat.card psi.range := by
    have h : orderOf (⟨psi mT, ⟨mT, rfl⟩⟩ : psi.range) ∣ Nat.card psi.range :=
      orderOf_dvd_natCard _
    have ho : orderOf (⟨psi mT, ⟨mT, rfl⟩⟩ : psi.range) = orderOf (psi mT) :=
      Subgroup.orderOf_mk _ _
    rwa [ho, hordT] at h
  have h3_dvd : 3 ∣ Nat.card psi.range := by
    have h : orderOf (⟨psi mX, ⟨mX, rfl⟩⟩ : psi.range) ∣ Nat.card psi.range :=
      orderOf_dvd_natCard _
    have ho : orderOf (⟨psi mX, ⟨mX, rfl⟩⟩ : psi.range) = orderOf (psi mX) :=
      Subgroup.orderOf_mk _ _
    rwa [ho, hordX] at h
  have h2_dvd : 2 ∣ Nat.card psi.range := by
    have h : orderOf (⟨psi mI, ⟨mI, rfl⟩⟩ : psi.range) ∣ Nat.card psi.range :=
      orderOf_dvd_natCard _
    have ho : orderOf (⟨psi mI, ⟨mI, rfl⟩⟩ : psi.range) = orderOf (psi mI) :=
      Subgroup.orderOf_mk _ _
    rwa [ho, hordI] at h
  have h30_dvd : 30 ∣ Nat.card psi.range := by
    have h6 : 6 ∣ Nat.card psi.range :=
      (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2_dvd h3_dvd
    exact (by decide : Nat.Coprime 6 5).mul_dvd_of_dvd_of_dvd h6 h5_dvd
  have hcardA5 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hrange_top : psi.range = ⊤ := by
    have hmul : Nat.card psi.range * psi.range.index = 60 := by
      rw [Subgroup.card_mul_index, hcardA5]
    have ⟨k, hk⟩ := h30_dvd
    have hprod : k * psi.range.index = 2 := by rw [hk] at hmul; linarith
    have hidx_dvd : psi.range.index ∣ 2 := ⟨k, by linarith⟩
    have hidx_cases : psi.range.index = 1 ∨ psi.range.index = 2 :=
      (by decide : Nat.Prime 2).eq_one_or_self_of_dvd _ hidx_dvd
    rcases hidx_cases with h1 | h2
    · exact Subgroup.index_eq_one.mp h1
    · exfalso
      have hnorm : psi.range.Normal := Subgroup.normal_of_index_eq_two h2
      have hsimple : IsSimpleGroup (alternatingGroup (Fin 5)) :=
        alternatingGroup.isSimpleGroup (by simp)
      rcases hsimple.eq_bot_or_eq_top_of_normal psi.range hnorm with hbot | htop
      · rw [hbot, Subgroup.card_bot] at h30_dvd
        norm_num at h30_dvd
      · rw [htop, Subgroup.index_top] at h2; omega
  have hsurj : Function.Surjective psi := MonoidHom.range_eq_top.mp hrange_top
  have hker_eq : psi.ker = Subgroup.center SL25 := by
    classical
    have hmul : Nat.card psi.ker * Nat.card (alternatingGroup (Fin 5)) = Nat.card SL25 := by
      have heq := QuotientGroup.quotientKerEquivOfSurjective psi hsurj
      have h1 : Nat.card (SL25 ⧸ psi.ker) = Nat.card (alternatingGroup (Fin 5)) :=
        Nat.card_congr heq.toEquiv
      rw [← h1, ← Subgroup.index_eq_card, Subgroup.card_mul_index]
    rw [hcardA5, card_SL25] at hmul
    have hcard_ker : Nat.card psi.ker = 2 := by omega
    have hfin : (Subgroup.center SL25 : Set SL25).toFinset = (psi.ker : Set SL25).toFinset := by
      apply Finset.eq_of_subset_of_card_le
      · intro g hg; exact Set.mem_toFinset.mpr (hcenter_le_ker (Set.mem_toFinset.mp hg))
      · rw [Set.toFinset_card, Set.toFinset_card, ← Nat.card_eq_fintype_card,
          ← Nat.card_eq_fintype_card]
        change Nat.card psi.ker ≤ Nat.card (Subgroup.center SL25)
        rw [hcard_ker, card_center_sl25]
    ext g
    have := Finset.ext_iff.mp hfin g
    simpa [Set.mem_toFinset] using this.symm
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker_eq.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective psi hsurj)⟩

theorem OMA.solution : type_of% @OMA.S_mo_469182.main := by
  have hnot_simple : ¬ IsSimpleGroup SL25 := by
    intro hs
    rcases hs.eq_bot_or_eq_top_of_normal (Subgroup.center SL25) inferInstance with hbot | htop
    · have := card_center_sl25; rw [hbot, Subgroup.card_bot] at this; omega
    · have := card_center_sl25; rw [htop, Subgroup.card_top, card_SL25] at this; omega
  obtain ⟨heqv⟩ := sl25_quotient_iso_A5
  have hsimpleA5 : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by simp)
  have hsimpleQ : IsSimpleGroup (SL25 ⧸ Subgroup.center SL25) :=
    heqv.isSimpleGroup
  exact ⟨card_SL25, sl25_perfect, hnot_simple, sl25_center_iff, card_center_sl25, ⟨heqv⟩, hsimpleQ⟩
