import OMAStatements.S_mo_504783
import Mathlib

namespace OMA.P_mo_504783

open OMA.S_mo_504783

private lemma hj_props (a : List ℕ) (ha : ∀ x ∈ a, 2 ≤ x) (hne : a ≠ []) :
    0 < (hjPair a).2 ∧ (hjPair a).2 < (hjPair a).1 ∧ Int.gcd (hjPair a).1 (hjPair a).2 = 1 ∧
    ((hjPair a).1 : ℚ) / ((hjPair a).2 : ℚ) = hjFrac a ∧
    (hjMat a).det = 1 ∧ hjMat a 0 0 = (hjPair a).1 ∧ hjMat a 1 0 = (hjPair a).2 := by
  induction a with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    have hx : 2 ≤ x := ha x (by simp)
    have hxs : ∀ y ∈ xs, 2 ≤ y := fun y hy => ha y (by simp [hy])
    cases xs with
    | nil =>
      refine ⟨by simp [hjPair], by simp [hjPair]; omega, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hjPair]
      · simp [hjPair, hjFrac]
      · simp only [hjMat, Matrix.mul_one]
        exact (Matrix.det_fin_two _).trans (by simp)
      · simp [hjMat, hjPair]
      · simp [hjMat, hjPair]
    | cons y ys =>
      obtain ⟨hqpos, hqp, hgcd, hfrac, hdet, h00, h10⟩ := ih hxs (by simp)
      set p := (hjPair (y :: ys)).1
      set q := (hjPair (y :: ys)).2
      have hpair : hjPair (x :: y :: ys) = ((x : ℤ) * p - q, p) := rfl
      rw [hpair]
      have hqp_pos : 0 < p := lt_trans hqpos hqp
      have hlt : p < (x : ℤ) * p - q := by
        have hx2 : (2 : ℤ) ≤ x := by exact_mod_cast hx
        nlinarith
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hqp_pos)
      have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hqpos)
      refine ⟨hqp_pos, hlt, ?_, ?_, ?_, ?_, ?_⟩
      · have h1 : Int.gcd ((x : ℤ) * p - q) p = Int.gcd (-q) p := by
          have : (x : ℤ) * p - q = -q + p * (x : ℤ) := by ring
          rw [this, Int.gcd_add_mul_left_left]
        rw [h1, Int.gcd_comm, Int.gcd_neg, hgcd]
      · change (((x : ℤ) * p - q : ℤ) : ℚ) / (p : ℚ) = (x : ℚ) - (hjFrac (y :: ys))⁻¹
        rw [← hfrac, inv_div]
        push_cast
        field_simp [hp0, hq0]
      · rw [hjMat, Matrix.det_mul, hdet, mul_one]
        exact (Matrix.det_fin_two _).trans (by simp)
      · rw [hjMat, Matrix.mul_apply, Fin.sum_univ_two, h00, h10]
        simp [hjPair]; ring
      · rw [hjMat, Matrix.mul_apply, Fin.sum_univ_two, h00, h10]
        simp [hjPair]

private lemma hj_exists (p q : ℕ) (hq : 0 < q) (hqp : q < p) (hcop : Nat.Coprime p q) :
    ∃ a : List ℕ, a ≠ [] ∧ (∀ x ∈ a, 2 ≤ x) ∧ hjPair a = ((p : ℤ), (q : ℤ)) := by
  induction q using Nat.strong_induction_on generalizing p with
  | _ q ih =>
    by_cases hq1 : q = 1
    · subst hq1
      exact ⟨[p], by simp, by simp; omega, by simp [hjPair]⟩
    · have hq2 : 2 ≤ q := by omega
      let x := (p + q - 1) / q
      have hx2 : 2 ≤ x := by
        dsimp only [x]
        exact (Nat.le_div_iff_mul_le hq).mpr (by omega)
      have hdiv_ge : p ≤ x * q := by
        have hdm := Nat.div_add_mod (p + q - 1) q
        have hmod := Nat.mod_lt (p + q - 1) hq
        have hmul : x * q = q * ((p + q - 1) / q) := mul_comm _ _
        omega
      have hdiv_lt : x * q < p + q := by
        have hdm := Nat.div_add_mod (p + q - 1) q
        have hmul : x * q = q * ((p + q - 1) / q) := mul_comm _ _
        omega
      let r := x * q - p
      have hr_lt : r < q := by omega
      have hcop_qr : Nat.Coprime q r := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have hd : Nat.gcd q r ∣ p := by
          have h1 : Nat.gcd q r ∣ x * q := dvd_mul_of_dvd_right (Nat.gcd_dvd_left q r) x
          have h2 : Nat.gcd q r ∣ r := Nat.gcd_dvd_right q r
          have hp_eq : p = x * q - r := by omega
          rw [hp_eq]
          exact Nat.dvd_sub h1 h2
        have hd2 : Nat.gcd q r ∣ Nat.gcd p q := Nat.dvd_gcd hd (Nat.gcd_dvd_left q r)
        rw [hcop.gcd_eq_one] at hd2
        exact Nat.eq_one_of_dvd_one hd2
      have hr_pos : 0 < r := by
        by_contra h0
        have hr0 : r = 0 := by omega
        rw [hr0, Nat.coprime_zero_right] at hcop_qr
        omega
      obtain ⟨xs, _, hxs, hpair⟩ := ih r hr_lt q hr_pos hr_lt hcop_qr
      refine ⟨x :: xs, by simp, fun y hy => ?_, ?_⟩
      · simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hx2
        · exact hxs y hy
      · change ((x : ℤ) * (hjPair xs).1 - (hjPair xs).2, (hjPair xs).1) = ((p : ℤ), (q : ℤ))
        rw [hpair]
        exact Prod.ext (by dsimp; omega) rfl

private lemma hj_unique (a b : List ℕ) (ha_ne : a ≠ []) (hb_ne : b ≠ [])
    (ha : ∀ x ∈ a, 2 ≤ x) (hb : ∀ x ∈ b, 2 ≤ x) (heq : hjPair a = hjPair b) : a = b := by
  induction a generalizing b with
  | nil => exact absurd rfl ha_ne
  | cons x xs ih =>
    cases b with
    | nil => exact absurd rfl hb_ne
    | cons y ys =>
      have hx : 2 ≤ x := ha x (by simp)
      have hy : 2 ≤ y := hb y (by simp)
      have hxs : ∀ z ∈ xs, 2 ≤ z := fun z hz => ha z (by simp [hz])
      have hys : ∀ z ∈ ys, 2 ≤ z := fun z hz => hb z (by simp [hz])
      have hp1 : (x : ℤ) * (hjPair xs).1 - (hjPair xs).2 =
          (y : ℤ) * (hjPair ys).1 - (hjPair ys).2 := congrArg Prod.fst heq
      have hp2 : (hjPair xs).1 = (hjPair ys).1 := congrArg Prod.snd heq
      cases xs with
      | nil =>
        cases ys with
        | nil =>
          simp only [hjPair, mul_one, sub_zero] at hp1
          have : x = y := by exact_mod_cast hp1
          subst this; rfl
        | cons z zs =>
          have ⟨hqpos, hqp, _, _, _, _, _⟩ := hj_props (z :: zs) hys (by simp)
          simp only [hjPair] at hp2
          have : (hjPair (z :: zs)).1 = 1 := hp2.symm
          linarith
      | cons w ws =>
        cases ys with
        | nil =>
          have ⟨hqpos, hqp, _, _, _, _, _⟩ := hj_props (w :: ws) hxs (by simp)
          simp only [hjPair] at hp2
          have : (hjPair (w :: ws)).1 = 1 := hp2
          linarith
        | cons z zs =>
          have ⟨hw_pos, hw_lt, _, _, _, _, _⟩ := hj_props (w :: ws) hxs (by simp)
          have ⟨hz_pos, hz_lt, _, _, _, _, _⟩ := hj_props (z :: zs) hys (by simp)
          set q := (hjPair (w :: ws)).1
          rw [← hp2] at hp1 hz_lt
          have hxy : x = y := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : (x : ℤ) + 1 ≤ y := by exact_mod_cast hlt
              nlinarith
            · have : (y : ℤ) + 1 ≤ x := by exact_mod_cast hgt
              nlinarith
          subst hxy
          have hr : (hjPair (w :: ws)).2 = (hjPair (z :: zs)).2 := by linarith
          have hsub : hjPair (w :: ws) = hjPair (z :: zs) := Prod.ext hp2 hr
          exact congrArg (List.cons x) (ih (z :: zs) (by simp) (by simp) hxs hys hsub)

private lemma det_prepend_tridiag {n : ℕ} (M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ)
    (d : ℤ) (h00 : M 0 0 = d) (h01 : M 0 1 = 1) (h0r : ∀ j : Fin (n + 2), 2 ≤ j.1 → M 0 j = 0)
    (h10 : M 1 0 = 1) (hr0 : ∀ i : Fin (n + 2), 2 ≤ i.1 → M i 0 = 0) :
    M.det = d * (M.submatrix Fin.succ Fin.succ).det -
      (M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have htail : ∑ x : Fin n, (-1 : ℤ) ^ x.succ.succ.val * M 0 x.succ.succ *
      (M.submatrix Fin.succ x.succ.succ.succAbove).det = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [h0r x.succ.succ (by simp)]; ring
  rw [htail, add_zero]
  have h0 : (-1 : ℤ) ^ (0 : Fin (n + 2)).val * M 0 0 *
      (M.submatrix Fin.succ (0 : Fin (n + 2)).succAbove).det =
      d * (M.submatrix Fin.succ Fin.succ).det := by
    simp [h00, Fin.succAbove_zero]
  have h1 : (-1 : ℤ) ^ (1 : Fin (n + 2)).val * M 0 1 *
      (M.submatrix Fin.succ (1 : Fin (n + 2)).succAbove).det =
      -(M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).det := by
    have hval1 : (1 : Fin (n + 2)).val = 1 := Fin.val_one' (n + 2)
    rw [hval1, pow_one, h01, mul_one, neg_one_mul]
    congr 1
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hz : (1 : Fin (n + 2)).succAbove 0 = 0 :=
      Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, Fin.val_one'])
    have htail2 : ∑ i : Fin n, (-1 : ℤ) ^ i.succ.val *
        (M.submatrix Fin.succ (1 : Fin (n + 2)).succAbove) i.succ 0 *
        ((M.submatrix Fin.succ (1 : Fin (n + 2)).succAbove).submatrix i.succ.succAbove Fin.succ).det = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [Matrix.submatrix_apply, hz, hr0 i.succ.succ (by simp)]; ring
    rw [htail2, add_zero]
    have hsucc_sa : ∀ j : Fin n, (1 : Fin (n + 2)).succAbove j.succ = j.succ.succ := fun j =>
      Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, Fin.val_one'])
    simp only [Fin.val_zero, pow_zero, one_mul, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
      hz, h10, Fin.succAbove_zero]
    exact congrArg Matrix.det (by ext i j; simp only [Matrix.submatrix_apply, Function.comp_apply, hsucc_sa])
  rw [Fin.succ_zero_eq_one, h0, h1]; ring

private lemma plumbMat_det_aux (n : ℕ) :
    ∀ (a : List ℕ), a.length = n → (plumbMat a).det = (-1 : ℤ) ^ a.length * (hjPair a).1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a hlen
    match a with
    | [] => simp [Matrix.det_fin_zero, hjPair]
    | [x] =>
      change (plumbMat [x]).det = (-1 : ℤ) ^ 1 * (hjPair [x]).1
      rw [Matrix.det_fin_one]
      simp [plumbMat, hjPair]
    | x :: y :: ys =>
      have hdet := det_prepend_tridiag (plumbMat (x :: y :: ys)) (-(x : ℤ))
        (by dsimp only [plumbMat]; simp)
        (by dsimp only [plumbMat]; rw [if_neg (by intro e; have := congrArg Fin.val e; dsimp at this; rw [Nat.mod_eq_of_lt (by omega : 1 < ys.length + 2)] at this; omega), if_pos (Or.inl (by dsimp; rw [Nat.mod_eq_of_lt (by omega : 1 < ys.length + 2)]))])
        (by intro j hj; dsimp only [plumbMat]; rw [if_neg (by intro e; subst e; simp at hj), if_neg (by dsimp; omega)])
        (by dsimp only [plumbMat]; rw [if_neg (by intro e; have := congrArg Fin.val e; dsimp at this; rw [Nat.mod_eq_of_lt (by omega : 1 < ys.length + 2)] at this; omega), if_pos (Or.inr (by dsimp; rw [Nat.mod_eq_of_lt (by omega : 1 < ys.length + 2)]))])
        (by intro i hi; dsimp only [plumbMat]; rw [if_neg (by intro e; subst e; simp at hi), if_neg (by dsimp; omega)])
      have hs1 : (plumbMat (x :: y :: ys)).submatrix Fin.succ Fin.succ = plumbMat (y :: ys) := by
        ext i j; simp only [Matrix.submatrix_apply, plumbMat, Fin.succ_inj, Fin.val_succ, List.get_eq_getElem]
        by_cases h : i = j
        · subst h; simp
        · rw [if_neg h, if_neg h]; split_ifs <;> omega
      have hs2 : (plumbMat (x :: y :: ys)).submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ) = plumbMat ys := by
        ext i j; simp only [Matrix.submatrix_apply, Function.comp_apply, plumbMat, Fin.succ_inj, Fin.val_succ, List.get_eq_getElem]
        by_cases h : i = j
        · subst h; simp
        · rw [if_neg h, if_neg h]; split_ifs <;> omega
      rw [hdet, hs1, hs2, ih (y :: ys).length (by simp [List.length_cons] at hlen ⊢; omega) (y :: ys) rfl,
        ih ys.length (by simp [List.length_cons] at hlen ⊢; omega) ys rfl]
      simp only [List.length_cons, hjPair, pow_succ]
      ring

private lemma plumbMat_det (a : List ℕ) :
    (plumbMat a).det = (-1 : ℤ) ^ a.length * (hjPair a).1 :=
  plumbMat_det_aux a.length a rfl

private lemma plumb_qf_neg {n : ℕ} (a : List ℕ) (hlen : a.length = n) (ha : ∀ x ∈ a, 2 ≤ x)
    (v : Fin n → ℝ) (hv : v ≠ 0) :
    ∑ i : Fin a.length, ∑ j : Fin a.length,
      v (i.cast hlen) * ((plumbMat a i j : ℤ) : ℝ) * v (j.cast hlen) < 0 := by
  subst hlen
  induction a with
  | nil => exact absurd (funext fun i => Fin.elim0 i) hv
  | cons x xs ih =>
    have hx : (2 : ℝ) ≤ x := by exact_mod_cast ha x (by simp)
    have hxs : ∀ y ∈ xs, 2 ≤ y := fun y hy => ha y (by simp [hy])
    -- Simple telescoping upper bound: ≤ -(x-2)v0^2 - v0^2 - ∑_{i<n-1}(v_i-v_{i+1})^2 - v_{n-1}^2
    have hbound : ∀ (b : List ℕ), (∀ y ∈ b, 2 ≤ y) → (hbne : b ≠ []) →
        ∀ (w : Fin b.length → ℝ),
        ∑ i : Fin b.length, ∑ j : Fin b.length, w i * ((plumbMat b i j : ℤ) : ℝ) * w j ≤
          -(w ⟨0, List.length_pos_of_ne_nil hbne⟩ ^ 2) -
          (∑ k : Fin (b.length - 1),
            (w ⟨k.1, by omega⟩ - w ⟨k.1 + 1, by omega⟩) ^ 2) -
          w ⟨b.length - 1, by have := List.length_pos_of_ne_nil hbne; omega⟩ ^ 2 := by
      intro b hb hbne w
      induction b with
      | nil => exact absurd rfl hbne
      | cons y ys ihy =>
        have hy : (2 : ℝ) ≤ y := by exact_mod_cast hb y (by simp)
        have hys : ∀ z ∈ ys, 2 ≤ z := fun z hz => hb z (by simp [hz])
        cases ys with
        | nil =>
          change ∑ i : Fin 1, ∑ j : Fin 1, w i * ((plumbMat [y] i j : ℤ) : ℝ) * w j ≤
            -(w 0 ^ 2) - (∑ k : Fin 0, (w ⟨k.1, by omega⟩ - w ⟨k.1 + 1, by omega⟩) ^ 2) - w 0 ^ 2
          simp only [Fin.sum_univ_one, Fin.sum_univ_zero, plumbMat, ↓reduceIte,
            List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, sub_zero]
          push_cast
          nlinarith [sq_nonneg (w 0)]
        | cons z zs =>
          let w' : Fin (z :: zs).length → ℝ := fun i => w i.succ
          have hsub := ihy hys (by simp) w'
          have hsplit : ∑ i : Fin (y :: z :: zs).length, ∑ j : Fin (y :: z :: zs).length,
              w i * ((plumbMat (y :: z :: zs) i j : ℤ) : ℝ) * w j =
              -(y : ℝ) * w 0 ^ 2 + 2 * w 0 * w 1 +
              ∑ i : Fin (z :: zs).length, ∑ j : Fin (z :: zs).length,
                w' i * ((plumbMat (z :: zs) i j : ℤ) : ℝ) * w' j := by
            let F : Fin ((z :: zs).length + 1) → ℝ := fun i =>
              ∑ j : Fin (y :: z :: zs).length, w i * ((plumbMat (y :: z :: zs) i j : ℤ) : ℝ) * w j
            change ∑ i : Fin ((z :: zs).length + 1), F i = _
            rw [Fin.sum_univ_succ]
            dsimp only [F]
            have hr0 : ∑ j : Fin (y :: z :: zs).length,
                w 0 * ((plumbMat (y :: z :: zs) 0 j : ℤ) : ℝ) * w j =
                -(y : ℝ) * w 0 ^ 2 + w 0 * w 1 := by
              let G : Fin ((z :: zs).length + 1) → ℝ := fun j =>
                w 0 * ((plumbMat (y :: z :: zs) 0 j : ℤ) : ℝ) * w j
              change ∑ j : Fin ((z :: zs).length + 1), G j = _
              rw [Fin.sum_univ_succ]
              let G2 : Fin (zs.length + 1) → ℝ := fun j => G j.succ
              rw [show (∑ j : Fin (z :: zs).length, G j.succ) = ∑ j : Fin (zs.length + 1), G2 j from rfl,
                Fin.sum_univ_succ]
              dsimp only [G2, G]
              have htail : ∑ k : Fin zs.length,
                  w 0 * ((plumbMat (y :: z :: zs) 0 k.succ.succ : ℤ) : ℝ) * w k.succ.succ = 0 :=
                Finset.sum_eq_zero fun k _ => by
                  dsimp only [plumbMat]
                  rw [if_neg (by intro e; have := congrArg Fin.val e; simp at this),
                      if_neg (by simp)]
                  simp
              rw [htail, add_zero]
              have hm00 : plumbMat (y :: z :: zs) 0 0 = -(y : ℤ) := by simp [plumbMat]
              have hm01 : plumbMat (y :: z :: zs) 0 1 = 1 := by
                dsimp only [plumbMat]
                have hlt : 1 < zs.length + 2 := by omega
                rw [if_neg (by intro e; have := congrArg Fin.val e; dsimp at this; rw [Nat.mod_eq_of_lt hlt] at this; omega),
                    if_pos (Or.inl (by dsimp; rw [Nat.mod_eq_of_lt hlt]))]
              rw [Fin.succ_zero_eq_one, hm00, hm01]
              push_cast; ring
            have hrest : ∑ i : Fin (z :: zs).length, ∑ j : Fin (y :: z :: zs).length,
                w i.succ * ((plumbMat (y :: z :: zs) i.succ j : ℤ) : ℝ) * w j =
                w 0 * w 1 + ∑ i : Fin (z :: zs).length, ∑ j : Fin (z :: zs).length,
                  w' i * ((plumbMat (z :: zs) i j : ℤ) : ℝ) * w' j := by
              have hrow : ∀ i : Fin (z :: zs).length, ∑ j : Fin (y :: z :: zs).length,
                  w i.succ * ((plumbMat (y :: z :: zs) i.succ j : ℤ) : ℝ) * w j =
                  w i.succ * ((plumbMat (y :: z :: zs) i.succ 0 : ℤ) : ℝ) * w 0 +
                  ∑ j : Fin (z :: zs).length,
                    w' i * ((plumbMat (z :: zs) i j : ℤ) : ℝ) * w' j := by
                intro i
                let Gi : Fin ((z :: zs).length + 1) → ℝ := fun j =>
                  w i.succ * ((plumbMat (y :: z :: zs) i.succ j : ℤ) : ℝ) * w j
                change ∑ j : Fin ((z :: zs).length + 1), Gi j = _
                rw [Fin.sum_univ_succ]; dsimp only [Gi]
                congr 1; apply Finset.sum_congr rfl; intro j _
                have heq : plumbMat (y :: z :: zs) i.succ j.succ = plumbMat (z :: zs) i j := by
                  simp only [plumbMat, Fin.succ_inj, Fin.val_succ, List.get_eq_getElem]
                  by_cases h : i = j
                  · subst h; simp
                  · rw [if_neg h, if_neg h]; split_ifs <;> omega
                rw [heq]
              simp_rw [hrow, Finset.sum_add_distrib]
              congr 1
              let H : Fin (zs.length + 1) → ℝ := fun k =>
                w k.succ * ((plumbMat (y :: z :: zs) k.succ 0 : ℤ) : ℝ) * w 0
              change ∑ k : Fin (zs.length + 1), H k = _
              rw [Fin.sum_univ_succ]; dsimp only [H]
              have htail : ∑ k : Fin zs.length,
                  w k.succ.succ * ((plumbMat (y :: z :: zs) k.succ.succ 0 : ℤ) : ℝ) * w 0 = 0 :=
                Finset.sum_eq_zero fun k _ => by
                  dsimp only [plumbMat]
                  rw [if_neg (by intro e; have := congrArg Fin.val e; simp at this),
                      if_neg (by simp)]
                  simp
              rw [htail, add_zero, Fin.succ_zero_eq_one]
              have hm10 : plumbMat (y :: z :: zs) 1 0 = 1 := by
                dsimp only [plumbMat]
                have hlt : 1 < zs.length + 2 := by omega
                rw [if_neg (by intro e; have := congrArg Fin.val e; dsimp at this; rw [Nat.mod_eq_of_lt hlt] at this; omega),
                    if_pos (Or.inr (by dsimp; rw [Nat.mod_eq_of_lt hlt]))]
              rw [hm10]; push_cast; ring
            rw [hr0, hrest]; ring
          rw [hsplit]
          have hsum_split : ∑ k : Fin ((y :: z :: zs).length - 1),
              (w ⟨k.1, by omega⟩ - w ⟨k.1 + 1, by omega⟩) ^ 2 =
              (w 0 - w 1) ^ 2 + ∑ k : Fin ((z :: zs).length - 1),
                (w' ⟨k.1, by omega⟩ - w' ⟨k.1 + 1, by omega⟩) ^ 2 := by
            have h := Fin.sum_univ_succ (n := zs.length) (f := fun k : Fin (zs.length + 1) =>
              (w ⟨k.1, by have := k.isLt; change k.1 < zs.length + 2; omega⟩ -
               w ⟨k.1 + 1, by have := k.isLt; change k.1 + 1 < zs.length + 2; omega⟩) ^ 2)
            change (∑ k : Fin (zs.length + 1), (w ⟨k.1, _⟩ - w ⟨k.1 + 1, _⟩) ^ 2) =
              (w 0 - w 1) ^ 2 + ∑ k : Fin zs.length, (w' ⟨k.1, _⟩ - w' ⟨k.1 + 1, _⟩) ^ 2
            rw [h]; rfl
          have hw0 : w' ⟨0, by simp⟩ = w 1 := rfl
          have hwlast : w' ⟨(z :: zs).length - 1, by simp⟩ =
              w ⟨(y :: z :: zs).length - 1, by simp⟩ := rfl
          rw [hw0, hwlast] at hsub
          rw [hsum_split]
          have h0_eq : w ⟨0, by simp⟩ = w 0 := rfl
          rw [h0_eq]
          nlinarith [sq_nonneg (w 0)]
    have hb := hbound (x :: xs) ha (by simp) v
    by_contra hge
    push Not at hge
    simp only [Fin.cast_refl, id_eq] at hge
    have hsum_nn : 0 ≤ ∑ k : Fin ((x :: xs).length - 1),
        (v ⟨k.1, by omega⟩ - v ⟨k.1 + 1, by omega⟩) ^ 2 :=
      Finset.sum_nonneg fun k _ => sq_nonneg _
    have h0sq := sq_nonneg (v ⟨0, by simp⟩)
    have hlsq := sq_nonneg (v ⟨(x :: xs).length - 1, by simp⟩)
    have hv0 : v ⟨0, by simp⟩ = 0 := sq_eq_zero_iff.mp (by linarith only [hb, hge, hsum_nn, h0sq, hlsq])
    have hs0 : ∑ k : Fin ((x :: xs).length - 1),
        (v ⟨k.1, by omega⟩ - v ⟨k.1 + 1, by omega⟩) ^ 2 = 0 := by linarith only [hb, hge, hsum_nn, h0sq, hlsq]
    have hstep : ∀ k : Fin ((x :: xs).length - 1),
        v ⟨k.1, by omega⟩ = v ⟨k.1 + 1, by omega⟩ := fun k =>
      sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hs0 k (Finset.mem_univ k)))
    apply hv; funext i
    rcases i with ⟨m, hm⟩
    induction m with
    | zero => exact hv0
    | succ m ihm =>
      exact (hstep ⟨m, by omega⟩).symm.trans (ihm (by omega))

end OMA.P_mo_504783

open OMA.P_mo_504783 OMA.S_mo_504783 in
theorem OMA.solution : type_of% @OMA.S_mo_504783.main := by
  refine ⟨hj_props, ?_, fun a _ => plumbMat_det a, ?_, ?_⟩
  · intro p q hq hqp hcop
    obtain ⟨a, hane, ha, hpair⟩ := hj_exists p q hq hqp hcop
    refine ⟨a, ⟨hane, ha, hpair⟩, fun b ⟨hbne, hb, hbpair⟩ => ?_⟩
    exact hj_unique b a hbne hane hb ha (hbpair.trans hpair.symm)
  · intro a ha v hv
    exact plumb_qf_neg a rfl ha v hv
  · intro e₁ e₂
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨ζ, μ⟩
      have hne : (ζ : ℂ) ≠ 0 := Circle.coe_ne_zero ζ
      ext
      · rfl
      · simp only [clutch, ← mul_assoc, ← zpow_add₀ hne]
    · have hcomp : ∀ e₁ e₂ (p : Circle × ℂ), clutch e₁ (clutch e₂ p) = clutch (e₁ + e₂) p := by
        intro a b ⟨ζ, μ⟩
        ext
        · rfl
        · simp only [clutch, ← mul_assoc, ← zpow_add₀ (Circle.coe_ne_zero ζ)]
      refine ⟨fun p q h => ?_, fun p => ⟨clutch (-e₁) p, ?_⟩⟩
      · have h1 := congrArg (clutch (-e₁)) h
        rw [hcomp, hcomp, neg_add_cancel] at h1
        simpa [clutch] using h1
      · rw [hcomp, add_neg_cancel]
        simp [clutch]
    · intro ⟨ζ, μ⟩
      simp only [clutch, norm_mul, norm_zpow, Circle.norm_coe, one_zpow, one_mul]
