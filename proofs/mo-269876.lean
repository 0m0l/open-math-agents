import OMAStatements.S_mo_269876

open OMA.S_mo_269876

namespace OMA.P_mo_269876

open Finset

lemma like_nonneg {S : Type} [Fintype S] {Q : Predictor S} (hQ : Valid Q) :
    ∀ h, 0 ≤ like Q h
  | [] => by simp [like]
  | i :: h => mul_nonneg (like_nonneg hQ h) ((hQ h).1 i)

lemma row_mix {S G : Type} [Fintype S] [Fintype G]
    (K : G → Kernel S) (w : S → G → ℝ)
    (hK : ∀ g, MatrixLaw (K g)) (hw : ∀ i, Row (w i)) :
    MatrixLaw (mix K w) := by
  intro i
  constructor
  · intro j
    exact sum_nonneg fun g _ => mul_nonneg ((hw i).1 g) ((hK g i).1 j)
  · calc
      ∑ j, mix K w i j = ∑ j, ∑ g, w i g * K g i j := rfl
      _ = ∑ g, ∑ j, w i g * K g i j := sum_comm
      _ = ∑ g, w i g * ∑ j, K g i j := by simp_rw [mul_sum]
      _ = ∑ g, w i g * 1 := by simp_rw [(hK _ i).2]
      _ = 1 := by simpa using (hw i).2

lemma part1 (S G : Type) [Fintype S] [Fintype G] (π : S → ℝ) (K : G → Kernel S)
    (W : List S → S → G → ℝ) (hπ : Row π) (hK : ∀ g, MatrixLaw (K g))
    (hW : ∀ h i, Row (W h i)) :
    Valid (observed π K W) ∧
    (∀ P, Follows (observed π K W) P ↔
      ∀ h i, 0 < like (observed π K W) (i::h) → mix K (W h) i = P i) ∧
    (∀ w, (∀ h, W h = w) → MatrixLaw (mix K w) ∧
      Follows (observed π K W) (mix K w)) := by
  have hvalid : Valid (observed π K W) := by
    intro h
    cases h with
    | nil => exact hπ
    | cons i h' => exact row_mix K (W h') hK (hW h') i
  refine ⟨hvalid, ?_, ?_⟩
  · intro P
    constructor
    · intro hF h i hpos
      funext j
      have h1 := hF h i j
      simp only [like, observed] at h1
      exact mul_left_cancel₀ (ne_of_gt hpos) h1
    · intro hC h i j
      simp only [like, observed]
      by_cases hpos : 0 < like (observed π K W) (i :: h)
      · rw [hC h i hpos]
      · have hzero : like (observed π K W) (i :: h) = 0 :=
          le_antisymm (not_lt.mp hpos) (like_nonneg hvalid (i :: h))
        change like (observed π K W) (i :: h) * mix K (W h) i j =
          like (observed π K W) (i :: h) * P i j
        rw [hzero]
        simp
  · intro w hw
    have hw0 : ∀ i, Row (w i) := fun i => by rw [← hw []]; exact hW [] i
    refine ⟨row_mix K w hK hw0, ?_⟩
    intro h i j
    simp [like, observed, hw h]

lemma mem_span_state {S : Type} {d : ℕ}
    (v : Fin d → ℝ) (T : S → Module.End ℝ (Fin d → ℝ)) :
    let V : ℕ → Submodule ℝ (Fin d → ℝ) := fun k =>
      Submodule.span ℝ {x | ∃ h : List S, h.length ≤ k ∧ state v T h = x}
    ∀ h : List S, state v T h ∈ V (d - 1) := by
  intro V
  have hmono : Monotone V := fun a b hab =>
    Submodule.span_mono fun x ⟨h, hl, hx⟩ => ⟨h, hl.trans hab, hx⟩
  have hstep : ∀ k, V k = V (k + 1) → ∀ h : List S, state v T h ∈ V k := by
    intro k hk
    have hinv : ∀ a x, x ∈ V k → T a x ∈ V k := by
      intro a x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro y ⟨h, hl, rfl⟩
        rw [hk]
        exact Submodule.subset_span ⟨a :: h, by simp; omega, rfl⟩
      · simp
      · intro y z _ _ hy hz; rw [map_add]; exact add_mem hy hz
      · intro c y _ hy; rw [map_smul]; exact Submodule.smul_mem _ c hy
    intro h
    induction h with
    | nil => exact Submodule.subset_span ⟨[], by simp, rfl⟩
    | cons a h ih => exact hinv a _ ih
  by_cases hd : d = 0
  · subst hd
    intro h
    have : state v T h = 0 := Subsingleton.elim _ _
    rw [this]
    exact Submodule.zero_mem _
  · by_cases hv : v = 0
    · have hzero : ∀ h : List S, state v T h = 0 := by
        intro h
        induction h with
        | nil => simp [state, hv]
        | cons a h ih => simp [state, ih]
      intro h
      rw [hzero h]
      exact Submodule.zero_mem _
    · by_contra hall
      push_neg at hall
      obtain ⟨h0, hh0⟩ := hall
      have hne : ∀ k ≤ d - 1, V k ≠ V (k + 1) := by
        intro k hk heq
        exact hh0 (hmono hk (hstep k heq h0))
      have hstrict : ∀ k ≤ d - 1, Module.finrank ℝ (V k) < Module.finrank ℝ (V (k + 1)) := by
        intro k hk
        apply Submodule.finrank_lt_finrank_of_lt
        exact lt_of_le_of_ne (hmono (Nat.le_succ k)) (hne k hk)
      have hv_mem : v ∈ V 0 := Submodule.subset_span ⟨[], by simp, rfl⟩
      have h0pos : 1 ≤ Module.finrank ℝ (V 0) := by
        have hbot : V 0 ≠ ⊥ := fun h => hv (by rw [h] at hv_mem; exact hv_mem)
        exact Nat.pos_of_ne_zero fun h => hbot ((Submodule.finrank_eq_zero).mp h)
      have hgrow : ∀ k ≤ d, k + 1 ≤ Module.finrank ℝ (V k) := by
        intro k hk
        induction k with
        | zero => exact h0pos
        | succ k ih =>
          have := hstrict k (by omega)
          have := ih (by omega)
          omega
      have hbound : Module.finrank ℝ (V d) ≤ d := by
        calc Module.finrank ℝ (V d)
            ≤ Module.finrank ℝ (Fin d → ℝ) := Submodule.finrank_le (V d)
          _ = d := by simp
      have := hgrow d le_rfl
      omega

lemma part2 (S : Type) (Q : Predictor S) (P : Kernel S) (d : ℕ) (hL : LinearLaw d Q) :
    Follows Q P ↔ ∀ h : List S, h.length < d → ∀ i j,
      like Q (j::i::h) = like Q (i::h) * P i j := by
  constructor
  · intro hF h _ i j; exact hF h i j
  · intro hsmall h i j
    rcases hL with ⟨v, T, l, hl⟩
    by_cases hd : d = 0
    · subst hd
      have h1 : state v T (j :: i :: h) = 0 := Subsingleton.elim _ _
      have h2 : state v T (i :: h) = 0 := Subsingleton.elim _ _
      rw [hl (j :: i :: h), hl (i :: h), h1, h2, map_zero]
      simp
    · let f : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
        (l.comp ((T j).comp (T i))) - P i j • (l.comp (T i))
      have hf_eval : ∀ t : List S, f (state v T t) = like Q (j :: i :: t) - like Q (i :: t) * P i j := by
        intro t
        simp [f, state, hl, mul_comm]
      have hvanish : ∀ x ∈ Submodule.span ℝ {x | ∃ t : List S, t.length ≤ d - 1 ∧ state v T t = x}, f x = 0 := by
        intro x hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · rintro y ⟨t, ht, rfl⟩
          rw [hf_eval, hsmall t (by omega) i j, sub_self]
        · simp
        · intro y z _ _ hy hz; simp [map_add, hy, hz]
        · intro c y _ hy; simp [map_smul, hy]
      have hmem := mem_span_state v T h
      have hres := hvanish _ hmem
      rw [hf_eval] at hres
      exact sub_eq_zero.mp hres

lemma sum_visits_nonneg {S : Type} [DecidableEq S] [Fintype S] (h : List S) (i : S) :
    0 ≤ ∑ b, (visits h i b : ℝ) :=
  sum_nonneg fun b _ => Nat.cast_nonneg _

lemma matrixLaw_empirical {S : Type} [DecidableEq S] [Fintype S] (h : List S) :
    MatrixLaw (empirical h) := by
  intro i
  set t := ∑ b, (visits h i b : ℝ) with ht
  by_cases hz : t = 0
  · constructor
    · intro j; simp only [empirical, ← ht, hz, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [empirical, ← ht, hz, ↓reduceIte]; simp
  · have ht_pos : 0 < t := lt_of_le_of_ne (sum_visits_nonneg h i) (Ne.symm hz)
    constructor
    · intro j; simp only [empirical, ← ht, hz, ↓reduceIte]; exact div_nonneg (Nat.cast_nonneg _) ht_pos.le
    · simp only [empirical, ← ht, hz, ↓reduceIte]; rw [← sum_div, ← ht, div_self hz]

lemma prod_pow_le_empirical {S : Type} [DecidableEq S] [Fintype S]
    (P : Kernel S) (hP : MatrixLaw P) (h : List S) (i : S) :
    ∏ j, P i j ^ visits h i j ≤ ∏ j, empirical h i j ^ visits h i j := by
  set t := ∑ b, (visits h i b : ℝ) with ht
  by_cases hz : t = 0
  · have hall : ∀ j, visits h i j = 0 := by
      intro j
      have : (visits h i j : ℝ) = 0 := by
        exact (sum_eq_zero_iff_of_nonneg fun b _ => Nat.cast_nonneg _).mp hz j (mem_univ j)
      exact_mod_cast this
    simp [hall]
  · have ht_pos : 0 < t := lt_of_le_of_ne (sum_visits_nonneg h i) (Ne.symm hz)
    by_cases hzero : ∃ j, 0 < visits h i j ∧ P i j = 0
    · rcases hzero with ⟨j0, hj0, hP0⟩
      have hlhs : ∏ j, P i j ^ visits h i j = 0 := by
        refine prod_eq_zero (mem_univ j0) ?_
        rw [hP0, zero_pow (Nat.ne_of_gt hj0)]
      rw [hlhs]
      exact prod_nonneg fun j _ => pow_nonneg ((matrixLaw_empirical h i).1 j) _
    · push_neg at hzero
      have hpos : ∀ j, 0 < visits h i j → 0 < P i j := fun j hj =>
        lt_of_le_of_ne ((hP i).1 j) (Ne.symm (hzero j hj))
      let s : Finset S := univ.filter fun j => 0 < visits h i j
      have hprod_eq : ∀ f : S → ℝ, ∏ j, f j ^ visits h i j = ∏ j ∈ s, f j ^ visits h i j := by
        intro f
        symm
        apply prod_subset (subset_univ s)
        intro j _ hj
        simp only [s, mem_filter, mem_univ, true_and, not_lt, Nat.le_zero] at hj
        simp [hj]
      rw [hprod_eq (P i), hprod_eq (empirical h i)]
      have hemp_pos : ∀ j ∈ s, 0 < empirical h i j := by
        intro j hj
        simp only [s, mem_filter, mem_univ, true_and] at hj
        simp only [empirical, ← ht, hz, ↓reduceIte]
        exact div_pos (Nat.cast_pos.mpr hj) ht_pos
      have hratio_pos : ∀ j ∈ s, 0 < P i j / empirical h i j := by
        intro j hj
        simp only [s, mem_filter, mem_univ, true_and] at hj
        exact div_pos (hpos j hj) (hemp_pos j (by simpa [s] using hj))
      have hw_sum : ∑ j ∈ s, (visits h i j : ℝ) / t = 1 := by
        rw [← sum_div]
        have : ∑ j ∈ s, (visits h i j : ℝ) = t := by
          rw [ht]
          apply sum_subset (subset_univ s)
          intro j _ hj
          simp only [s, mem_filter, mem_univ, true_and, not_lt, Nat.le_zero] at hj
          simp [hj]
        rw [this, div_self hz]
      have ham := Real.geom_mean_le_arith_mean_weighted s
        (fun j => (visits h i j : ℝ) / t)
        (fun j => P i j / empirical h i j)
        (fun j _ => div_nonneg (Nat.cast_nonneg _) ht_pos.le)
        hw_sum
        (fun j hj => (hratio_pos j hj).le)
      have hsum_le : ∑ j ∈ s, (visits h i j : ℝ) / t * (P i j / empirical h i j) ≤ 1 := by
        have heq : ∀ j ∈ s, (visits h i j : ℝ) / t * (P i j / empirical h i j) = P i j := by
          intro j hj
          simp only [empirical, ← ht, hz, ↓reduceIte]
          have hvne : (visits h i j : ℝ) ≠ 0 := by
            simp only [s, mem_filter, mem_univ, true_and] at hj
            exact_mod_cast Nat.ne_of_gt hj
          field_simp [hz, hvne]
        rw [sum_congr rfl heq]
        calc ∑ j ∈ s, P i j ≤ ∑ j, P i j := sum_le_univ_sum_of_nonneg (hP i).1
          _ = 1 := (hP i).2
      have hgm_le : ∏ j ∈ s, (P i j / empirical h i j) ^ ((visits h i j : ℝ) / t) ≤ 1 :=
        ham.trans hsum_le
      have hpow_le : (∏ j ∈ s, (P i j / empirical h i j) ^ ((visits h i j : ℝ) / t)) ^ t ≤ 1 ^ t :=
        Real.rpow_le_rpow (prod_nonneg fun j hj => Real.rpow_nonneg (hratio_pos j hj).le _) hgm_le ht_pos.le
      rw [Real.one_rpow, ← Real.finset_prod_rpow _ _ (fun j hj => Real.rpow_nonneg (hratio_pos j hj).le _)] at hpow_le
      have hsimp : ∀ j ∈ s, ((P i j / empirical h i j) ^ ((visits h i j : ℝ) / t)) ^ t =
          (P i j ^ visits h i j) / (empirical h i j ^ visits h i j) := by
        intro j hj
        rw [← Real.rpow_mul (hratio_pos j hj).le, div_mul_cancel₀ _ hz, Real.rpow_natCast, div_pow]
      rw [prod_congr rfl hsimp, prod_div_distrib] at hpow_le
      have hden_pos : 0 < ∏ j ∈ s, empirical h i j ^ visits h i j :=
        prod_pos fun j hj => pow_pos (hemp_pos j hj) _
      exact (div_le_one hden_pos).mp hpow_le

lemma like_markov_eq_prod {S : Type} [DecidableEq S] [Fintype S]
    (π : S → ℝ) (P : Kernel S) :
    ∀ h : List S, like (markov π P) h =
      (match h.getLast? with | none => 1 | some a => π a) *
      ∏ i, ∏ j, P i j ^ visits h i j
  | [] => by simp [like, visits]
  | [a] => by simp [like, markov, visits]
  | j :: i :: h => by
    have ih := like_markov_eq_prod π P (i :: h)
    have hlast : (j :: i :: h).getLast? = (i :: h).getLast? := by
      simp [List.getLast?_cons_cons]
    have hvis : ∏ a, ∏ b, P a b ^ visits (j :: i :: h) a b =
        (∏ a, ∏ b, P a b ^ visits (i :: h) a b) * P i j := by
      simp only [visits]
      have hterm : ∀ a b, P a b ^ (visits (i :: h) a b + if a = i ∧ b = j then 1 else 0) =
          P a b ^ visits (i :: h) a b * (if a = i ∧ b = j then P i j else 1) := by
        intro a b
        split_ifs with hab
        · rcases hab with ⟨rfl, rfl⟩; simp [pow_succ]
        · simp
      simp_rw [hterm, prod_mul_distrib]
      congr 1
      have : ∀ a, ∏ b, (if a = i ∧ b = j then P i j else 1) = if a = i then P i j else 1 := by
        intro a
        by_cases ha : a = i
        · subst ha; simp
        · simp [ha]
      simp_rw [this]
      simp
    calc like (markov π P) (j :: i :: h)
        = like (markov π P) (i :: h) * P i j := rfl
      _ = ((match (i :: h).getLast? with | none => 1 | some a => π a) *
          ∏ a, ∏ b, P a b ^ visits (i :: h) a b) * P i j := by rw [ih]
      _ = (match (j :: i :: h).getLast? with | none => 1 | some a => π a) *
          ((∏ a, ∏ b, P a b ^ visits (i :: h) a b) * P i j) := by rw [hlast, mul_assoc]
      _ = _ := by rw [← hvis]

lemma alarm_markov_le {S : Type} [DecidableEq S] [Fintype S]
    (π : S → ℝ) (P : Kernel S) (hπ : Row π) (hP : MatrixLaw P)
    (Q : Predictor S) (hQ : Valid Q) (α : ℝ) (hα : 0 ≤ α) :
    ∀ n h, alarm (markov π P) Q α n h ≤ α * like Q h
  | 0, h => by
    dsimp only [alarm]
    split_ifs with hcond
    · have h1 := (like_markov_eq_prod π P h).le
      have hfit : like (markov π P) h ≤ fit h := by
        rw [like_markov_eq_prod]
        have hlast_le : (match h.getLast? with | none => (1 : ℝ) | some a => π a) ≤ 1 := by
          cases h.getLast? with
          | none => rfl
          | some a =>
            calc π a ≤ ∑ x, π x := single_le_sum (fun x _ => hπ.1 x) (mem_univ a)
              _ = 1 := hπ.2
        have hprod_le : ∏ i, ∏ j, P i j ^ visits h i j ≤ fit h :=
          prod_le_prod (fun i _ => prod_nonneg fun j _ => pow_nonneg ((hP i).1 j) _)
            (fun i _ => prod_pow_le_empirical P hP h i)
        calc (match h.getLast? with | none => (1 : ℝ) | some a => π a) *
              ∏ i, ∏ j, P i j ^ visits h i j
            ≤ 1 * ∏ i, ∏ j, P i j ^ visits h i j :=
              mul_le_mul_of_nonneg_right hlast_le (prod_nonneg fun i _ => prod_nonneg fun j _ => pow_nonneg ((hP i).1 j) _)
          _ = ∏ i, ∏ j, P i j ^ visits h i j := one_mul _
          _ ≤ fit h := hprod_le
      exact hfit.trans hcond
    · exact mul_nonneg hα (like_nonneg hQ h)
  | n + 1, h => by
    dsimp only [alarm]
    split_ifs with hcond
    · have hfit : like (markov π P) h ≤ fit h := by
        rw [like_markov_eq_prod]
        have hlast_le : (match h.getLast? with | none => (1 : ℝ) | some a => π a) ≤ 1 := by
          cases h.getLast? with
          | none => rfl
          | some a =>
            calc π a ≤ ∑ x, π x := single_le_sum (fun x _ => hπ.1 x) (mem_univ a)
              _ = 1 := hπ.2
        have hprod_le : ∏ i, ∏ j, P i j ^ visits h i j ≤ fit h :=
          prod_le_prod (fun i _ => prod_nonneg fun j _ => pow_nonneg ((hP i).1 j) _)
            (fun i _ => prod_pow_le_empirical P hP h i)
        calc (match h.getLast? with | none => (1 : ℝ) | some a => π a) *
              ∏ i, ∏ j, P i j ^ visits h i j
            ≤ 1 * ∏ i, ∏ j, P i j ^ visits h i j :=
              mul_le_mul_of_nonneg_right hlast_le (prod_nonneg fun i _ => prod_nonneg fun j _ => pow_nonneg ((hP i).1 j) _)
          _ = ∏ i, ∏ j, P i j ^ visits h i j := one_mul _
          _ ≤ fit h := hprod_le
      exact hfit.trans hcond
    · calc ∑ i, alarm (markov π P) Q α n (i :: h)
          ≤ ∑ i, α * like Q (i :: h) := sum_le_sum fun i _ => alarm_markov_le π P hπ hP Q hQ α hα n (i :: h)
        _ = α * ∑ i, like Q h * Q h i := by simp_rw [like, mul_sum]
        _ = α * (like Q h * ∑ i, Q h i) := by rw [← mul_sum]
        _ = α * like Q h := by rw [(hQ h).2, mul_one]

lemma alarm_tv_diff {S : Type} [DecidableEq S] [Fintype S]
    (M R Q : Predictor S) (hM : Valid M) (hR : Valid R) (α ε : ℝ) (hε : 0 ≤ ε)
    (htv : ∀ h, (∑ i, max (R h i - M h i) 0) ≤ ε) :
    ∀ n h, alarm R Q α n h - alarm M Q α n h ≤ max (like R h - like M h) 0 + n * ε * like R h
  | 0, h => by
    dsimp only [alarm]
    have hnn : 0 ≤ (0 : ℕ) * ε * like R h := by simp
    split_ifs
    · linarith [le_max_left (like R h - like M h) 0]
    · linarith [le_max_right (like R h - like M h) 0]
  | n + 1, h => by
    dsimp only [alarm]
    have hnn : 0 ≤ ((n + 1 : ℕ) : ℝ) * ε * like R h :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hε) (like_nonneg hR h)
    split_ifs
    · linarith [le_max_left (like R h - like M h) 0]
    · rw [← sum_sub_distrib]
      have h1 : ∑ i, (alarm R Q α n (i :: h) - alarm M Q α n (i :: h)) ≤
          ∑ i, (max (like R (i :: h) - like M (i :: h)) 0 + n * ε * like R (i :: h)) :=
        sum_le_sum fun i _ => alarm_tv_diff M R Q hM hR α ε hε htv n (i :: h)
      have h2 : ∑ i, max (like R (i :: h) - like M (i :: h)) 0 ≤
          max (like R h - like M h) 0 + ε * like R h := by
        have hstep : ∀ i, max (like R (i :: h) - like M (i :: h)) 0 ≤
            max (like R h - like M h) 0 * M h i + like R h * max (R h i - M h i) 0 := by
          intro i
          simp only [like]
          have heq : like R h * R h i - like M h * M h i =
              (like R h - like M h) * M h i + like R h * (R h i - M h i) := by ring
          rw [heq]
          apply max_le
          · exact add_le_add
              (mul_le_mul_of_nonneg_right (le_max_left _ _) ((hM h).1 i))
              (mul_le_mul_of_nonneg_left (le_max_left _ _) (like_nonneg hR h))
          · exact add_nonneg (mul_nonneg (le_max_right _ _) ((hM h).1 i))
              (mul_nonneg (like_nonneg hR h) (le_max_right _ _))
        calc ∑ i, max (like R (i :: h) - like M (i :: h)) 0
            ≤ ∑ i, (max (like R h - like M h) 0 * M h i + like R h * max (R h i - M h i) 0) :=
              sum_le_sum fun i _ => hstep i
          _ = max (like R h - like M h) 0 * ∑ i, M h i + like R h * ∑ i, max (R h i - M h i) 0 := by
              rw [sum_add_distrib, ← mul_sum, ← mul_sum]
          _ = max (like R h - like M h) 0 + like R h * ∑ i, max (R h i - M h i) 0 := by
              rw [(hM h).2, mul_one]
          _ ≤ max (like R h - like M h) 0 + like R h * ε :=
              add_le_add_right (mul_le_mul_of_nonneg_left (htv h) (like_nonneg hR h)) _
          _ = max (like R h - like M h) 0 + ε * like R h := by ring
      have h3 : ∑ i, (n : ℝ) * ε * like R (i :: h) = (n : ℝ) * ε * like R h := by
        simp only [like]
        rw [← mul_sum, ← mul_sum, (hR h).2, mul_one]
      calc ∑ i, (alarm R Q α n (i :: h) - alarm M Q α n (i :: h))
          ≤ ∑ i, max (like R (i :: h) - like M (i :: h)) 0 + ∑ i, (n : ℝ) * ε * like R (i :: h) := by
            rwa [sum_add_distrib] at h1
        _ ≤ (max (like R h - like M h) 0 + ε * like R h) + (n : ℝ) * ε * like R h := by
            rw [h3]; exact add_le_add_left h2 _
        _ = max (like R h - like M h) 0 + ((n + 1 : ℕ) : ℝ) * ε * like R h := by
            push_cast; ring

lemma like_le_pow_mul {S : Type} [Fintype S]
    (M R : Predictor S) (hM : Valid M) (hR : Valid R) (c : ℝ) (hc : 1 ≤ c)
    (hmul : ∀ h i, R h i ≤ c * M h i) :
    ∀ h, like R h ≤ c ^ h.length * like M h
  | [] => by simp [like]
  | i :: h => by
    simp only [like, List.length_cons, pow_succ]
    have h1 := like_le_pow_mul M R hM hR c hc hmul h
    have h2 := hmul h i
    have hnn_M : 0 ≤ like M h := like_nonneg hM h
    have hc0 : 0 ≤ c := by linarith
    calc like R h * R h i
        ≤ (c ^ h.length * like M h) * (c * M h i) :=
          mul_le_mul h1 h2 ((hR h).1 i) (mul_nonneg (pow_nonneg hc0 _) hnn_M)
      _ = (c ^ h.length * c) * (like M h * M h i) := by ring

lemma alarm_mul_le {S : Type} [DecidableEq S] [Fintype S]
    (M R Q : Predictor S) (hM : Valid M) (hR : Valid R) (α c : ℝ) (hc : 1 ≤ c)
    (hmul : ∀ h i, R h i ≤ c * M h i) :
    ∀ n h, alarm R Q α n h ≤ c ^ (h.length + n) * alarm M Q α n h
  | 0, h => by
    dsimp only [alarm]
    simp only [add_zero]
    split_ifs
    · exact like_le_pow_mul M R hM hR c hc hmul h
    · simp
  | n + 1, h => by
    dsimp only [alarm]
    split_ifs
    · calc like R h
          ≤ c ^ h.length * like M h := like_le_pow_mul M R hM hR c hc hmul h
        _ ≤ c ^ (h.length + (n + 1)) * like M h := by
            apply mul_le_mul_of_nonneg_right _ (like_nonneg hM h)
            exact pow_le_pow_right₀ hc (Nat.le_add_right _ _)
    · rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      have := alarm_mul_le M R Q hM hR α c hc hmul n (i :: h)
      simpa [List.length_cons, add_assoc, add_comm, add_left_comm] using this

lemma part3 (S : Type) [Fintype S] [DecidableEq S] (π : S → ℝ) (P : Kernel S)
    (hπ : Row π) (hP : MatrixLaw P) :
    (∀ h, MatrixLaw (empirical h) ∧
      like (markov π P) h ≤ like (markov π (empirical h)) h ∧
      like (markov π (empirical h)) h ≤ fit h) ∧
    (∀ (Q : Predictor S) (α : ℝ) (N : ℕ), Valid Q → 0 ≤ α →
      alarm (markov π P) Q α N [] ≤ α ∧
      (∀ (R : Predictor S) (ε : ℝ), Valid R → 0 ≤ ε →
        (∀ h, (∑ i, max (R h i - markov π P h i) 0) ≤ ε) →
        alarm R Q α N [] ≤ α + N*ε) ∧
      ∀ (R : Predictor S) (c : ℝ), Valid R → 1 ≤ c →
        (∀ h i, R h i ≤ c * markov π P h i) →
        alarm R Q α N [] ≤ c^N * α) := by
  have hM : Valid (markov π P) := by
    intro h; cases h with | nil => exact hπ | cons i _ => exact hP i
  refine ⟨?_, ?_⟩
  · intro h
    refine ⟨matrixLaw_empirical h, ?_, ?_⟩
    · rw [like_markov_eq_prod π P h, like_markov_eq_prod π (empirical h) h]
      apply mul_le_mul_of_nonneg_left
      · exact prod_le_prod (fun i _ => prod_nonneg fun j _ => pow_nonneg ((hP i).1 j) _)
          (fun i _ => prod_pow_le_empirical P hP h i)
      · cases h.getLast? with | none => norm_num | some a => exact hπ.1 a
    · rw [like_markov_eq_prod π (empirical h) h]
      have hlast_le : (match h.getLast? with | none => (1 : ℝ) | some a => π a) ≤ 1 := by
        cases h.getLast? with
        | none => rfl
        | some a =>
          calc π a ≤ ∑ x, π x := single_le_sum (fun x _ => hπ.1 x) (mem_univ a)
            _ = 1 := hπ.2
      calc (match h.getLast? with | none => (1 : ℝ) | some a => π a) *
            ∏ i, ∏ j, empirical h i j ^ visits h i j
          ≤ 1 * ∏ i, ∏ j, empirical h i j ^ visits h i j :=
            mul_le_mul_of_nonneg_right hlast_le
              (prod_nonneg fun i _ => prod_nonneg fun j _ => pow_nonneg ((matrixLaw_empirical h i).1 j) _)
        _ = fit h := one_mul _
  · intro Q α N hQ hα
    have halm : alarm (markov π P) Q α N [] ≤ α := by
      simpa [like] using alarm_markov_le π P hπ hP Q hQ α hα N []
    refine ⟨halm, ?_, ?_⟩
    · intro R ε hR hε htv
      have hd := alarm_tv_diff (markov π P) R Q hM hR α ε hε htv N []
      simp only [like, sub_self, max_self, zero_add, mul_one] at hd
      linarith
    · intro R c hR hc hmul
      have hm := alarm_mul_le (markov π P) R Q hM hR α c hc hmul N []
      simp only [List.length_nil, zero_add] at hm
      exact hm.trans (mul_le_mul_of_nonneg_left halm (pow_nonneg (by linarith) _))

lemma row_phase (h : List Bool) (i : Bool) : Row (phase h i) := by
  cases h with
  | nil =>
    constructor
    · intro g; simp [phase]
    · simp [phase]
  | cons a h' =>
    constructor
    · intro g; simp [phase]; split_ifs <;> norm_num
    · simp [phase]

lemma matrixLaw_signal (g : Bool) : MatrixLaw (signal g) := by
  intro i
  constructor
  · intro j; simp [signal]; split_ifs <;> norm_num
  · simp [signal]

lemma alternating_pair (i j : Bool) : like alternating [j, i] = 1 / 4 := by
  simp [like, alternating, observed, mix, signal, phase, fair]
  cases i <;> cases j <;> norm_num

lemma alternating_step (a b c : Bool) (h : List Bool) :
    alternating (b :: a :: h) c = if c = (if a = b then !b else b) then 1 else 0 := by
  simp [alternating, observed, mix, signal, phase]
  cases a <;> cases b <;> cases c <;> simp

lemma pos_like_cons_cons_cons (c b a : Bool) (t : List Bool)
    (hpos : 0 < like alternating (c :: b :: a :: t)) :
    c = (if a = b then !b else b) ∧
    like alternating (c :: b :: a :: t) = like alternating (b :: a :: t) ∧
    0 < like alternating (b :: a :: t) := by
  have hstep : like alternating (c :: b :: a :: t) =
      like alternating (b :: a :: t) * (if c = (if a = b then !b else b) then 1 else 0) := by
    simp only [like, alternating_step]
  rw [hstep] at hpos
  have hc : c = (if a = b then !b else b) := by
    by_contra hne; simp [hne] at hpos
  rw [hc] at hstep hpos ⊢
  simp only [↓reduceIte, mul_one] at hstep hpos
  exact ⟨rfl, hstep, hpos⟩

lemma visits_add_four (a b : Bool) (h : List Bool) :
    let c := if a = b then !b else b
    let d := if b = c then !c else c
    let e := if c = d then !d else d
    let f := if d = e then !e else e
    ∀ i j, visits (f :: e :: d :: c :: b :: a :: h) i j =
      visits (b :: a :: h) i j + 1 := by
  dsimp only
  cases a <;> cases b <;> intro i j <;> cases i <;> cases j <;>
    simp [visits] <;> ring

lemma alt_visits_and_like : ∀ (k : ℕ), 0 < k → ∀ h : List Bool,
    h.length = 4 * k + 1 → 0 < like alternating h →
    (∀ i j, visits h i j = k) ∧ like alternating h = 1 / 4
  | 0, hk => by omega
  | 1, _ => by
    intro h hlen hpos
    match h, hlen with
    | [e, d, c, b, a], _ =>
      obtain ⟨he, hle, hpos1⟩ := pos_like_cons_cons_cons e d c [b, a] hpos
      obtain ⟨hd, hld, hpos2⟩ := pos_like_cons_cons_cons d c b [a] hpos1
      obtain ⟨hc, hlc, _⟩ := pos_like_cons_cons_cons c b a [] hpos2
      subst hc hd he
      constructor
      · intro i j; cases a <;> cases b <;> cases i <;> cases j <;> simp [visits]
      · rw [hle, hld, hlc, alternating_pair]
    | [], hlen | [_], hlen | [_, _], hlen | [_, _, _], hlen | [_, _, _, _], hlen
    | _ :: _ :: _ :: _ :: _ :: _ :: _, hlen => simp at hlen
  | k + 2, _ => by
    intro h hlen hpos
    match h, hlen with
    | u :: v :: w :: x :: y :: z :: rest, hlen =>
      have hlen' : (y :: z :: rest).length = 4 * (k + 1) + 1 := by simp at hlen ⊢; omega
      obtain ⟨hu, hlu, hpos1⟩ := pos_like_cons_cons_cons u v w (x :: y :: z :: rest) hpos
      obtain ⟨hv, hlv, hpos2⟩ := pos_like_cons_cons_cons v w x (y :: z :: rest) hpos1
      obtain ⟨hw, hlw, hpos3⟩ := pos_like_cons_cons_cons w x y (z :: rest) hpos2
      obtain ⟨hx, hlx, hpos4⟩ := pos_like_cons_cons_cons x y z rest hpos3
      subst hx hw hv hu
      obtain ⟨hvis, hlike⟩ := alt_visits_and_like (k + 1) (by omega) (y :: z :: rest) hlen' hpos4
      constructor
      · intro i j
        have hstep := visits_add_four z y rest i j
        change visits _ i j = visits (y :: z :: rest) i j + 1 at hstep
        rw [hstep, hvis i j]
      · rw [hlu, hlv, hlw, hlx, hlike]
    | [], hlen | [_], hlen | [_, _], hlen | [_, _, _], hlen
    | [_, _, _, _], hlen | [_, _, _, _, _], hlen =>
      simp at hlen; try omega

lemma alarm_eq_like_of_pos_stop {S : Type} [DecidableEq S] [Fintype S]
    (R Q : Predictor S) (hR : Valid R) (α : ℝ) :
    ∀ n h, (∀ t : List S, t.length = h.length + n → (∃ p, t = p ++ h) → 0 < like R t →
      fit t ≤ α * like Q t) →
    alarm R Q α n h = like R h
  | 0, h, hstop => by
    dsimp only [alarm]
    split_ifs with hc
    · rfl
    · by_contra hne
      have hpos : 0 < like R h := lt_of_le_of_ne (like_nonneg hR h) hne
      exact hc (hstop h (by simp) ⟨[], rfl⟩ hpos)
  | n + 1, h, hstop => by
    dsimp only [alarm]
    split_ifs with hc
    · rfl
    · have ih : ∀ i, alarm R Q α n (i :: h) = like R (i :: h) := fun i =>
        alarm_eq_like_of_pos_stop R Q hR α n (i :: h) fun t hlen ⟨p, hp⟩ hpos =>
          hstop t (by simp [hlen]; omega) ⟨p ++ [i], by simpa [List.append_assoc] using hp⟩ hpos
      simp_rw [ih, like]
      rw [← mul_sum, (hR h).2, mul_one]

lemma part4 :
    Valid alternating ∧
    (∀ h i, Row (phase h i)) ∧
    Follows (observed fair signal (fun _ _ => fair)) (fun _ => fair) ∧
    (∀ i j, like alternating [j,i] = 1/4) ∧
    (¬ ∃ P, Follows alternating P) ∧
    (∀ (k : ℕ), 0 < k → ∀ α : ℝ, 4 * (1/2:ℝ)^(4*k) ≤ α →
      alarm alternating alternating α (4*k+1) [] = 1) ∧
    ∀ (k : ℕ), 0 < k → ∀ h : List Bool, h.length = 4*k+1 → 0 < like alternating h →
      (∀ i j, visits h i j = k) ∧ empirical h = (fun _ => fair) ∧
      ∀ α : ℝ, 4 * (1/2:ℝ)^(4*k) ≤ α → fit h ≤ α * like alternating h := by
  have hfair : Row fair := by constructor <;> simp [fair] <;> norm_num
  have hvalid : Valid alternating :=
    (part1 Bool Bool fair signal phase hfair matrixLaw_signal row_phase).1
  have hfol_indep : Follows (observed fair signal (fun _ _ => fair)) (fun _ => fair) := by
    have hp := (part1 Bool Bool fair signal (fun _ _ => fair) hfair matrixLaw_signal (fun _ _ => hfair)).2.2
      (fun _ => fair) (fun _ => rfl)
    have hmix : mix signal (fun _ => fair) = fun _ => fair := by
      funext i j; simp [mix, signal, fair]; cases i <;> cases j <;> norm_num
    rw [hmix] at hp
    exact hp.2
  have hno_markov : ¬ ∃ P, Follows alternating P := by
    rintro ⟨P, hP⟩
    have h1 := hP [false] false true
    have h2 := hP [true] false true
    rw [alternating_pair false false] at h1
    rw [alternating_pair true false] at h2
    have hv1 : like alternating [true, false, false] = 1 / 4 := by
      rw [like, alternating_step, alternating_pair]; norm_num
    have hv2 : like alternating [true, false, true] = 0 := by
      rw [like, alternating_step, alternating_pair]; norm_num
    rw [hv1] at h1
    rw [hv2] at h2
    linarith
  have hmain_k : ∀ (k : ℕ), 0 < k → ∀ h : List Bool, h.length = 4*k+1 → 0 < like alternating h →
      (∀ i j, visits h i j = k) ∧ empirical h = (fun _ => fair) ∧
      ∀ α : ℝ, 4 * (1/2:ℝ)^(4*k) ≤ α → fit h ≤ α * like alternating h := by
    intro k hk h hlen hpos
    obtain ⟨hvis, hlike⟩ := alt_visits_and_like k hk h hlen hpos
    have hemp : empirical h = (fun _ => fair) := by
      funext i j
      simp only [empirical, fair, hvis]
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
      have hsum : (∑ _b : Bool, (k : ℝ)) = 2 * k := by simp
      rw [hsum]
      have h2k : (2 : ℝ) * k ≠ 0 := mul_ne_zero (by norm_num) hk0
      rw [if_neg h2k]
      field_simp [hk0]
    refine ⟨hvis, hemp, ?_⟩
    intro α hα
    have hfit : fit h = (1 / 2 : ℝ) ^ (4 * k) := by
      simp only [fit, hemp, hvis, fair, Fintype.prod_bool]
      rw [← pow_add, ← pow_add]
      congr 1; omega
    rw [hfit, hlike]
    linarith
  refine ⟨hvalid, row_phase, hfol_indep, alternating_pair, hno_markov, ?_, hmain_k⟩
  intro k hk α hα
  simpa [like] using alarm_eq_like_of_pos_stop alternating alternating hvalid α (4*k+1) [] fun t hlen _ hpos =>
    (hmain_k k hk t (by simpa using hlen) hpos).2.2 α hα

end OMA.P_mo_269876

theorem OMA.solution : type_of% @OMA.S_mo_269876.main := by
  exact ⟨OMA.P_mo_269876.part1, OMA.P_mo_269876.part2, OMA.P_mo_269876.part3, OMA.P_mo_269876.part4⟩
