import OMAStatements.S_mo_157736

/-!
# Proof of bounds, exact formula for k = 2, and superadditivity of expected maximum Rademacher walks

This file proves `OMA.S_mo_157736.main` via:
1. Exact evaluation of `M 2 t = t * centralBinom t / 4^t` by pairing walks and telescoping binomial sums.
2. Superadditivity `M k s + M l t ≤ M (k * l) (s + t)` by permuting row blocks to align maximizing walks.
3. Upper bound `M k t ≤ min t (sqrt (2 * t * log k))` via exponential moment generating function and Jensen's inequality.
4. Lower bounds for all `k, t ≥ 1` deduced from superadditivity applied to `M 2 q` and `M 3 1`.
-/

namespace OMA.P_mo_157736

open OMA.S_mo_157736 OMA.S_mo_157736.RademacherRounds Finset Real
open scoped BigOperators

/-! ### Basic properties of `avg`, `best`, `score`, `M` -/

private lemma my_le_of_sq_le_sq {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  have hba : b < a := hlt
  nlinarith

private lemma avg_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (c : ℝ) :
    avg (fun _ : Ω => c) = c := by
  simp only [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpos : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hpos]

private lemma avg_add {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    avg (fun w => f w + g w) = avg f + avg g := by
  simp only [avg, Finset.sum_add_distrib, add_div]

private lemma avg_neg {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) :
    avg (fun w => -f w) = -avg f := by
  simp only [avg, Finset.sum_neg_distrib, neg_div]

private lemma avg_mul_const {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (c : ℝ) :
    avg (fun w => f w * c) = avg f * c := by
  simp only [avg, ← Finset.sum_mul]
  ring

private lemma avg_div_const {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (c : ℝ) :
    avg (fun w => f w / c) = avg f / c := by
  simp only [div_eq_mul_inv, avg_mul_const]

private lemma avg_le_avg {Ω : Type*} [Fintype Ω] {f g : Ω → ℝ} (h : ∀ w, f w ≤ g w) :
    avg f ≤ avg g := by
  simp only [avg]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => h w) (Nat.cast_nonneg _)

private lemma avg_equiv {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (e : Ω₁ ≃ Ω₂) (f : Ω₂ → ℝ) :
    avg (fun x => f (e x)) = avg f := by
  simp only [avg, Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ f fun _ => rfl

private lemma avg_prod {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] (f : Ω₁ × Ω₂ → ℝ) :
    avg f = avg (fun x => avg (fun y => f (x, y))) := by
  simp only [avg, Fintype.card_prod, Nat.cast_mul]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.sum_div, div_div, mul_comm (Fintype.card Ω₂ : ℝ) (Fintype.card Ω₁ : ℝ)]

private lemma avg_comm {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] (f : Ω₁ → Ω₂ → ℝ) :
    avg (fun x => avg (fun y => f x y)) = avg (fun y => avg (fun x => f x y)) := by
  have h1 := avg_prod (fun p : Ω₁ × Ω₂ => f p.1 p.2)
  have h2 := avg_prod (fun p : Ω₂ × Ω₁ => f p.2 p.1)
  have h3 := avg_equiv (Equiv.prodComm Ω₂ Ω₁) (fun p : Ω₁ × Ω₂ => f p.1 p.2)
  rw [← h1, ← h2]
  exact h3.symm

private lemma avg_fst {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₂]
    (f : Ω₁ → ℝ) :
    avg (fun p : Ω₁ × Ω₂ => f p.1) = avg f := by
  rw [avg_prod (fun p : Ω₁ × Ω₂ => f p.1)]
  congr 1 with x
  exact avg_const (f x)

private lemma best_le_iff {I : Type*} [Fintype I] [Nonempty I] {f : I → ℝ} {c : ℝ} :
    best f ≤ c ↔ ∀ i, f i ≤ c := by
  simp only [best, Finset.univ_nonempty, ↓reduceDIte, Finset.sup'_le_iff, Finset.mem_univ,
    true_implies]

private lemma le_best {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ) (i : I) :
    f i ≤ best f := by
  simp only [best, Finset.univ_nonempty, ↓reduceDIte]
  exact Finset.le_sup' f (Finset.mem_univ i)

private lemma exists_best_eq {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ) :
    ∃ i : I, f i = best f := by
  simp only [best, Finset.univ_nonempty, ↓reduceDIte]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  exact ⟨i, hi.symm⟩

private lemma score_neg {t : ℕ} (w : Fin t → Bool) :
    score (fun i => !w i) = -score w := by
  simp only [score, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : w i = true <;> simp [h]

private lemma score_le {t : ℕ} (w : Fin t → Bool) :
    score w ≤ t := by
  calc
    score w = ∑ _i : Fin t, if w _i then (1 : ℝ) else -1 := rfl
    _ ≤ ∑ _i : Fin t, (1 : ℝ) := Finset.sum_le_sum fun i _ => by cases w i <;> norm_num
    _ = t := by simp

private lemma avg_score_eq_zero (t : ℕ) :
    avg (score (t := t)) = 0 := by
  let e : (Fin t → Bool) ≃ (Fin t → Bool) :=
    Equiv.piCongrRight fun _ => Equiv.boolNot
  have h1 : avg (fun w : Fin t → Bool => score (e w)) = avg (score (t := t)) :=
    avg_equiv e (score (t := t))
  have h2 : avg (fun w : Fin t → Bool => score (e w)) = -avg (score (t := t)) := by
    have heq : (fun w : Fin t → Bool => score (e w)) = (fun w => -score w) := by
      ext w
      exact score_neg w
    rw [heq, avg_neg]
  linarith

private lemma M_one (t : ℕ) : M 1 t = 0 := by
  have : Nonempty (Fin 1) := ⟨0⟩
  let e : (Fin t → Bool) ≃ (Fin 1 → Fin t → Bool) :=
    { toFun := fun w _ => w
      invFun := fun a => a 0
      left_inv := fun _ => rfl
      right_inv := fun a => funext fun i => by fin_cases i; rfl }
  calc
    M 1 t = avg (fun a : Fin 1 → Fin t → Bool => best (fun i => score (a i))) := rfl
    _ = avg (fun w : Fin t → Bool => best (fun _ : Fin 1 => score w)) := (avg_equiv e _).symm
    _ = avg (score (t := t)) := by
      have hb : ∀ w : Fin t → Bool, best (fun _ : Fin 1 => score w) = score w := fun w =>
        le_antisymm (best_le_iff.mpr fun _ => le_rfl) (le_best (fun _ : Fin 1 => score w) 0)
      simp_rw [hb]
    _ = 0 := avg_score_eq_zero t

private lemma M_mono {k k' : ℕ} (t : ℕ) (hk : 0 < k) (hkk' : k ≤ k') :
    M k t ≤ M k' t := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hk' : 0 < k' := lt_of_lt_of_le hk hkk'
  have : Nonempty (Fin k') := ⟨⟨0, hk'⟩⟩
  let emb : Fin k → Fin k' := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hkk'⟩
  let e : (Fin k → Fin t → Bool) × (Fin (k' - k) → Fin t → Bool) ≃ (Fin k' → Fin t → Bool) :=
    { toFun := fun p j => if h : j.val < k then p.1 ⟨j.val, h⟩ else p.2 ⟨j.val - k, by omega⟩
      invFun := fun a => (fun i => a ⟨i.val, by omega⟩, fun i => a ⟨k + i.val, by omega⟩)
      left_inv := fun p => by
        ext1
        · ext i u; simp [i.isLt]
        · ext i u; simp [show ¬(k + i.val < k) by omega]
      right_inv := fun a => funext fun j => funext fun u => by
        by_cases hj : j.val < k
        · simp [hj]
        · simp [hj, Nat.add_sub_cancel' (le_of_not_gt hj)] }
  calc
    M k t = avg (fun p : (Fin k → Fin t → Bool) × (Fin (k' - k) → Fin t → Bool) =>
        best (fun i : Fin k => score (p.1 i))) := (avg_fst _).symm
    _ ≤ avg (fun p : (Fin k → Fin t → Bool) × (Fin (k' - k) → Fin t → Bool) =>
        best (fun j : Fin k' => score (e p j))) := by
      refine avg_le_avg fun p => ?_
      rw [best_le_iff]
      intro i
      have heq : e p (emb i) = p.1 i := by
        simp [e, emb, i.isLt]
      rw [← heq]
      exact le_best (fun j => score (e p j)) (emb i)
    _ = M k' t := avg_equiv e (fun a => best (fun j => score (a j)))

private lemma M_three_one : M 3 1 = 3 / 4 := by
  have : Nonempty (Fin 3) := ⟨0⟩
  have hbest : ∀ a : Fin 3 → Fin 1 → Bool,
      best (fun i => score (a i)) = 1 - if (∀ i : Fin 3, a i 0 = false) then 2 else 0 := by
    intro a
    by_cases h : ∀ i : Fin 3, a i 0 = false
    · rw [if_pos h]
      have hsc : ∀ i : Fin 3, score (a i) = -1 := fun i => by
        simp [score, h i]
      apply le_antisymm
      · rw [best_le_iff]; intro i; rw [hsc i]; norm_num
      · have h0 := le_best (fun i => score (a i)) 0
        rw [hsc 0] at h0
        linarith
    · rw [if_neg h, sub_zero]
      push Not at h
      obtain ⟨i₀, hi₀⟩ := h
      have hbt : a i₀ 0 = true := Bool.eq_true_of_not_eq_false hi₀
      apply le_antisymm
      · rw [best_le_iff]; intro i
        simpa using score_le (a i)
      · have hi := le_best (fun i => score (a i)) i₀
        have hsc : score (a i₀) = 1 := by simp [score, hbt]
        linarith
  simp only [M, avg, hbest, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  have hcard : Fintype.card (Fin 3 → Fin 1 → Bool) = 8 := by decide
  have hsum : (∑ a : Fin 3 → Fin 1 → Bool, if ∀ i : Fin 3, a i 0 = false then (2 : ℝ) else 0) = 2 := by
    let a0 : Fin 3 → Fin 1 → Bool := fun _ _ => false
    rw [Finset.sum_eq_single a0]
    · simp [a0]
    · intro a _ ha
      have hnot : ¬ (∀ i : Fin 3, a i 0 = false) := by
        intro hall
        apply ha
        ext i j
        fin_cases j
        exact hall i
      simp [hnot]
    · intro hmem; exfalso; exact hmem (Finset.mem_univ a0)
  rw [hcard, hsum]
  norm_num

/-! ### Exact closed form for `M 2 t` -/

private lemma score_add_concat {s t : ℕ} (u : Fin s → Bool) (v : Fin t → Bool) :
    score (fun k : Fin (s + t) =>
      Sum.elim u v (finSumFinEquiv.symm k)) = score u + score v := by
  simp only [score]
  rw [← Equiv.sum_comp finSumFinEquiv]
  rw [Fintype.sum_sum_type]
  simp

private lemma binom_abs_identity (t : ℕ) :
    ∑ r ∈ Finset.range (2 * t + 1), ((2 * t).choose r : ℝ) * |(r : ℝ) - t| =
      (t : ℝ) * (Nat.centralBinom t : ℝ) := by
  rw [show 2 * t + 1 = t + (t + 1) by omega,
    Finset.sum_range_add (fun r => ((2 * t).choose r : ℝ) * |(r : ℝ) - t|) t (t + 1)]
  have h1 : ∑ r ∈ Finset.range t, ((2 * t).choose r : ℝ) * |(r : ℝ) - t| =
      ∑ r ∈ Finset.range t, ((2 * t).choose r : ℝ) * ((t : ℝ) - r) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    have hlt : (r : ℝ) - t ≤ 0 := by
      have : (r : ℝ) ≤ t := Nat.cast_le.mpr (le_of_lt hr)
      linarith
    rw [abs_of_nonpos hlt]
    ring
  have h2 : ∑ x ∈ Finset.range (t + 1), ((2 * t).choose (t + x) : ℝ) * |((t + x : ℕ) : ℝ) - t| =
      ∑ r ∈ Finset.range t, ((2 * t).choose r : ℝ) * ((t : ℝ) - r) := by
    rw [Finset.sum_range_succ']
    simp only [add_zero, sub_self, abs_zero, mul_zero]
    have hrev : ∑ k ∈ Finset.range t,
        ((2 * t).choose (t + (k + 1)) : ℝ) * |((t + (k + 1) : ℕ) : ℝ) - t| =
        ∑ r ∈ Finset.range t,
        ((2 * t).choose (t + (t - 1 - r + 1)) : ℝ) * |((t + (t - 1 - r + 1) : ℕ) : ℝ) - t| := by
      rw [← Finset.sum_range_reflect (fun k =>
        ((2 * t).choose (t + (k + 1)) : ℝ) * |((t + (k + 1) : ℕ) : ℝ) - t|) t]
    rw [hrev]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    have heq1 : t + (t - 1 - r + 1) = 2 * t - r := by omega
    rw [heq1, Nat.choose_symm (by omega : r ≤ 2 * t)]
    have hnn : 0 ≤ ((2 * t - r : ℕ) : ℝ) - t := by
      have : (t : ℝ) ≤ ((2 * t - r : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      linarith
    rw [abs_of_nonneg hnn]
    have hcast : ((2 * t - r : ℕ) : ℝ) = 2 * (t : ℝ) - r := by
      have : r ≤ 2 * t := by omega
      rw [Nat.cast_sub this]
      push_cast
      ring
    rw [hcast]
    ring
  rw [h1, h2, ← two_mul]
  have htel : 2 * ∑ r ∈ Finset.range t, ((2 * t).choose r : ℝ) * ((t : ℝ) - r) =
      ∑ r ∈ Finset.range t,
        (((r + 1 : ℕ) : ℝ) * ((2 * t).choose (r + 1) : ℝ) -
          (r : ℝ) * ((2 * t).choose r : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    have hch := Nat.choose_succ_right_eq (2 * t) r
    have hchR : ((2 * t).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) =
        ((2 * t).choose r : ℝ) * ((2 * t - r : ℕ) : ℝ) := by
      exact_mod_cast hch
    have hsub : ((2 * t - r : ℕ) : ℝ) = 2 * (t : ℝ) - r := by
      have : r ≤ 2 * t := by omega
      rw [Nat.cast_sub this]
      push_cast
      ring
    rw [mul_comm (((r + 1 : ℕ) : ℝ)) _, hchR, hsub]
    ring
  rw [htel, Finset.sum_range_sub (fun r => (r : ℝ) * ((2 * t).choose r : ℝ)) t]
  simp [Nat.centralBinom_eq_two_mul_choose]

private lemma M_two_eq (t : ℕ) :
    M 2 t = (t : ℝ) * (Nat.centralBinom t : ℝ) / 4 ^ t := by
  have : Nonempty (Fin 2) := ⟨0⟩
  have hbest : ∀ a : Fin 2 → Fin t → Bool,
      best (fun i => score (a i)) =
        (score (a 0) + score (a 1) + |score (a 0) - score (a 1)|) / 2 := by
    intro a
    have hle : best (fun i => score (a i)) = max (score (a 0)) (score (a 1)) := by
      apply le_antisymm
      · rw [best_le_iff]; intro i; fin_cases i
        · exact le_max_left _ _
        · exact le_max_right _ _
      · exact max_le (le_best (fun i => score (a i)) 0) (le_best (fun i => score (a i)) 1)
    rw [hle, max_def]
    split_ifs with h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]; ring
  simp only [M]
  simp_rw [hbest]
  rw [avg_div_const, avg_add, avg_add]
  have h0 : avg (fun a : Fin 2 → Fin t → Bool => score (a 0)) = 0 := by
    let e : (Fin t → Bool) × (Fin t → Bool) ≃ (Fin 2 → Fin t → Bool) :=
      { toFun := fun p i => if i = 0 then p.1 else p.2
        invFun := fun a => (a 0, a 1)
        left_inv := fun _ => rfl
        right_inv := fun a => funext fun i => by fin_cases i <;> rfl }
    rw [← avg_equiv e]
    change avg (fun p : (Fin t → Bool) × (Fin t → Bool) => score p.1) = 0
    rw [avg_fst, avg_score_eq_zero]
  have h1 : avg (fun a : Fin 2 → Fin t → Bool => score (a 1)) = 0 := by
    let e : (Fin t → Bool) × (Fin t → Bool) ≃ (Fin 2 → Fin t → Bool) :=
      { toFun := fun p i => if i = 0 then p.2 else p.1
        invFun := fun a => (a 1, a 0)
        left_inv := fun _ => rfl
        right_inv := fun a => funext fun i => by fin_cases i <;> rfl }
    rw [← avg_equiv e]
    change avg (fun p : (Fin t → Bool) × (Fin t → Bool) => score p.1) = 0
    rw [avg_fst, avg_score_eq_zero]
  rw [h0, h1, zero_add, zero_add]
  let e : (Fin 2 → Fin t → Bool) ≃ (Fin (2 * t) → Bool) :=
    { toFun := fun a k =>
        if h : k.val < t then a 0 ⟨k.val, h⟩ else !(a 1 ⟨k.val - t, by omega⟩)
      invFun := fun c i j =>
        if i = 0 then c ⟨j.val, by omega⟩ else !(c ⟨t + j.val, by omega⟩)
      left_inv := fun a => funext fun i => funext fun j => by
        fin_cases i
        · simp [j.isLt]
        · have h1 : ¬ (t + j.val < t) := by omega
          simp [h1]
      right_inv := fun c => funext fun k => by
        by_cases hk : k.val < t
        · simp [hk]
        · simp [hk, Nat.add_sub_cancel' (le_of_not_gt hk)] }
  have heq : ∀ a : Fin 2 → Fin t → Bool,
      score (a 0) - score (a 1) = score (e a) := by
    intro a
    rw [sub_eq_add_neg, ← score_neg (a 1)]
    have hsum : score (e a) =
        ∑ s : Fin t ⊕ Fin t,
          (if e a (finCongr (two_mul t).symm (finSumFinEquiv s)) then (1 : ℝ) else -1) := by
      symm
      exact Fintype.sum_equiv ((finSumFinEquiv (m := t) (n := t)).trans (finCongr (two_mul t).symm))
        _ (fun k : Fin (2 * t) => if e a k then (1 : ℝ) else -1) (fun _ => rfl)
    rw [hsum, Fintype.sum_sum_type]
    congr 1
    · simp only [score]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [e, j.isLt]
    · simp only [score]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [e]
  simp_rw [heq]
  rw [avg_equiv e (fun c => |score c|), avg]
  have hscore_cnt : ∀ c : Fin (2 * t) → Bool,
      score c = 2 * ((Finset.univ.filter (fun i => c i = true)).card : ℝ) - 2 * t := by
    intro c
    simp only [score]
    have hsplit : ∑ i : Fin (2 * t), (if c i then (1 : ℝ) else -1) =
        ∑ i : Fin (2 * t), ((if c i = true then (2 : ℝ) else 0) - 1) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      cases c i <;> norm_num
    rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    push_cast
    ring
  let cnt : (Fin (2 * t) → Bool) → ℕ := fun c => (Finset.univ.filter (fun i => c i = true)).card
  have hmaps : ∀ c ∈ (Finset.univ : Finset (Fin (2 * t) → Bool)),
      cnt c ∈ Finset.range (2 * t + 1) := by
    intro c _
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hsum_fiber := Finset.sum_fiberwise_of_maps_to hmaps
    (fun c => |(score c)|)
  have hfiber_val : ∀ r ∈ Finset.range (2 * t + 1),
      (∑ c ∈ Finset.univ.filter (fun c => cnt c = r), |score c|) =
        2 * (((2 * t).choose r : ℝ) * |(r : ℝ) - t|) := by
    intro r hr
    have hcon : ∀ c ∈ Finset.univ.filter (fun c => cnt c = r),
        |score c| = 2 * |(r : ℝ) - t| := by
      intro c hc
      rw [Finset.mem_filter] at hc
      have hcr : (Finset.univ.filter (fun i => c i = true)).card = r := hc.2
      rw [hscore_cnt c, hcr]
      have : (2 : ℝ) * (r : ℝ) - 2 * t = 2 * ((r : ℝ) - t) := by ring
      rw [this, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul]
    have hcard_fiber : (Finset.univ.filter (fun c : Fin (2 * t) → Bool => cnt c = r)).card =
        (2 * t).choose r := by
      have hbij : (Finset.univ.filter (fun c : Fin (2 * t) → Bool => cnt c = r)).card =
          (Finset.powersetCard r (Finset.univ : Finset (Fin (2 * t)))).card := by
        refine Finset.card_bij (fun c _ => Finset.univ.filter (fun i => c i = true)) ?_ ?_ ?_
        · intro c hc
          rw [Finset.mem_filter] at hc
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc.2⟩
        · intro c₁ _ c₂ _ h
          ext i
          have := Finset.ext_iff.mp h i
          simpa using this
        · intro s hs
          rw [Finset.mem_powersetCard] at hs
          refine ⟨fun i => decide (i ∈ s), ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            simp [cnt, hs.2]
          · ext i; simp
      rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hcard_fiber]
    ring
  rw [← hsum_fiber, Finset.sum_congr rfl hfiber_val, ← Finset.mul_sum, binom_abs_identity]
  have hcard_dom : (Fintype.card (Fin (2 * t) → Bool) : ℝ) = (4 : ℝ) ^ t := by
    simp [Fintype.card_pi, pow_mul]
  rw [hcard_dom]
  ring

/-! ### Superadditivity -/

private lemma M_superadditive (k l s t : ℕ) (hk : 0 < k) (hl : 0 < l) :
    M k s + M l t ≤ M (k * l) (s + t) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  have hkl : 0 < k * l := Nat.mul_pos hk hl
  have : Nonempty (Fin (k * l)) := ⟨⟨0, hkl⟩⟩
  let l0 : Fin l := ⟨0, hl⟩
  let prodEquiv : Fin k × Fin l ≃ Fin (k * l) :=
    { toFun := fun p => ⟨p.1.val * l + p.2.val, by
        have hp1 : p.1.val + 1 ≤ k := p.1.isLt
        have hp2 : p.2.val < l := p.2.isLt
        nlinarith⟩
      invFun := fun ij => (⟨ij.val / l, Nat.div_lt_of_lt_mul (by rw [mul_comm l k]; exact ij.isLt)⟩, ⟨ij.val % l, Nat.mod_lt _ hl⟩)
      left_inv := fun p => by
        ext
        · change (p.1.val * l + p.2.val) / l = p.1.val
          rw [mul_comm, Nat.mul_add_div hl, Nat.div_eq_of_lt p.2.isLt, add_zero]
        · change (p.1.val * l + p.2.val) % l = p.2.val
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
      right_inv := fun ij => by
        ext
        change (ij.val / l) * l + ij.val % l = ij.val
        rw [mul_comm, Nat.div_add_mod] }
  let e : ((Fin k → Fin l → Fin s → Bool) × (Fin k → Fin l → Fin t → Bool)) ≃
      (Fin (k * l) → Fin (s + t) → Bool) :=
    { toFun := fun p ij u =>
        let kl := prodEquiv.symm ij
        Sum.elim (p.1 kl.1 kl.2) (p.2 kl.1 kl.2) (finSumFinEquiv.symm u)
      invFun := fun a =>
        (fun i j u => a (prodEquiv (i, j)) (finSumFinEquiv (Sum.inl u)),
         fun i j v => a (prodEquiv (i, j)) (finSumFinEquiv (Sum.inr v)))
      left_inv := fun p => by
        ext1 <;> ext i j u <;> simp
      right_inv := fun a => funext fun ij => funext fun u => by
        obtain ⟨kl, rfl⟩ := prodEquiv.surjective ij
        obtain ⟨uv, rfl⟩ := finSumFinEquiv.surjective u
        cases uv <;> simp }
  have hscore : ∀ (X : Fin k → Fin l → Fin s → Bool)
      (Y : Fin k → Fin l → Fin t → Bool) (i : Fin k) (j : Fin l),
      score (e (X, Y) (prodEquiv (i, j))) = score (X i j) + score (Y i j) := by
    intro X Y i j
    have : e (X, Y) (prodEquiv (i, j)) =
        fun u => Sum.elim (X i j) (Y i j) (finSumFinEquiv.symm u) := by
      ext u; simp [e]
    rw [this, score_add_concat]
  have hstep1 : ∀ Y : Fin k → Fin l → Fin t → Bool,
      avg (fun X : Fin k → Fin l → Fin s → Bool =>
        best (fun i : Fin k => score (X i l0) + best (fun j : Fin l => score (Y i j)))) ≤
      avg (fun X : Fin k → Fin l → Fin s → Bool =>
        best (fun ij : Fin (k * l) => score (e (X, Y) ij))) := by
    intro Y
    let jStar : Fin k → Fin l := fun i =>
      (exists_best_eq (fun j : Fin l => score (Y i j))).choose
    have hjStar : ∀ i, score (Y i (jStar i)) = best (fun j : Fin l => score (Y i j)) := fun i =>
      (exists_best_eq (fun j : Fin l => score (Y i j))).choose_spec
    let σ : (Fin k → Fin l → Fin s → Bool) ≃ (Fin k → Fin l → Fin s → Bool) :=
      { toFun := fun X i j => X i (Equiv.swap l0 (jStar i) j)
        invFun := fun X i j => X i (Equiv.swap l0 (jStar i) j)
        left_inv := fun X => funext fun i => funext fun j => by simp
        right_inv := fun X => funext fun i => funext fun j => by simp }
    rw [← avg_equiv σ (fun X => best (fun ij : Fin (k * l) => score (e (X, Y) ij)))]
    refine avg_le_avg fun X => ?_
    rw [best_le_iff]
    intro i
    have hidx : σ X i (jStar i) = X i l0 := by
      simp [σ, Equiv.swap_apply_right]
    have hle := le_best (fun ij : Fin (k * l) => score (e (σ X, Y) ij))
      (prodEquiv (i, jStar i))
    rw [hscore (σ X) Y i (jStar i), hidx, hjStar i] at hle
    exact hle
  have hstep2 :
      avg (fun X : Fin k → Fin l → Fin s → Bool =>
        score (X (exists_best_eq (fun i => score (X i l0))).choose l0) +
        avg (fun Y : Fin k → Fin l → Fin t → Bool =>
          best (fun j : Fin l =>
            score (Y (exists_best_eq (fun i => score (X i l0))).choose j)))) ≤
      avg (fun Y : Fin k → Fin l → Fin t → Bool =>
        avg (fun X : Fin k → Fin l → Fin s → Bool =>
          best (fun i : Fin k => score (X i l0) + best (fun j : Fin l => score (Y i j))))) := by
    rw [avg_comm]
    refine avg_le_avg fun X => ?_
    rw [← avg_const (Ω := Fin k → Fin l → Fin t → Bool)
        (score (X (exists_best_eq (fun i => score (X i l0))).choose l0)), ← avg_add]
    refine avg_le_avg fun Y => ?_
    exact le_best (fun i => score (X i l0) + best (fun j => score (Y i j)))
      (exists_best_eq (fun i => score (X i l0))).choose
  have hY_marg : ∀ i₀ : Fin k,
      avg (fun Y : Fin k → Fin l → Fin t → Bool => best (fun j : Fin l => score (Y i₀ j))) =
        M l t := by
    intro i₀
    let eY : (Fin l → Fin t → Bool) × ({i : Fin k // i ≠ i₀} → Fin l → Fin t → Bool) ≃
        (Fin k → Fin l → Fin t → Bool) :=
      { toFun := fun p i => if h : i = i₀ then p.1 else p.2 ⟨i, h⟩
        invFun := fun Y => (Y i₀, fun i => Y i.1)
        left_inv := fun p => by
          ext1
          · simp
          · ext i j u; simp [i.2]
        right_inv := fun Y => funext fun i => by
          by_cases h : i = i₀ <;> simp [h] }
    rw [← avg_equiv eY]
    have hfun : (fun p : (Fin l → Fin t → Bool) × ({i : Fin k // i ≠ i₀} → Fin l → Fin t → Bool) =>
        best (fun j : Fin l => score (eY p i₀ j))) =
        (fun p => best (fun j : Fin l => score (p.1 j))) := by
      ext p; simp [eY]
    rw [hfun]
    exact avg_fst (fun a : Fin l → Fin t → Bool => best (fun j => score (a j)))
  have hX_marg :
      avg (fun X : Fin k → Fin l → Fin s → Bool =>
        score (X (exists_best_eq (fun i => score (X i l0))).choose l0)) = M k s := by
    have hbest_X : ∀ X : Fin k → Fin l → Fin s → Bool,
        score (X (exists_best_eq (fun i => score (X i l0))).choose l0) =
          best (fun i => score (X i l0)) := fun X =>
      (exists_best_eq (fun i => score (X i l0))).choose_spec
    simp_rw [hbest_X]
    let eX : (Fin k → Fin s → Bool) × (Fin k → {j : Fin l // j ≠ l0} → Fin s → Bool) ≃
        (Fin k → Fin l → Fin s → Bool) :=
      { toFun := fun p i j => if h : j = l0 then p.1 i else p.2 i ⟨j, h⟩
        invFun := fun X => (fun i => X i l0, fun i j => X i j.1)
        left_inv := fun p => by
          ext1
          · ext i u; simp
          · ext i j u; simp [j.2]
        right_inv := fun X => funext fun i => funext fun j => by
          by_cases h : j = l0 <;> simp [h] }
    rw [← avg_equiv eX]
    have hfun : (fun p : (Fin k → Fin s → Bool) × (Fin k → {j : Fin l // j ≠ l0} → Fin s → Bool) =>
        best (fun i : Fin k => score (eX p i l0))) =
        (fun p => best (fun i : Fin k => score (p.1 i))) := by
      ext p; simp [eX]
    rw [hfun]
    exact avg_fst (fun a : Fin k → Fin s → Bool => best (fun i => score (a i)))
  have hcomb :
      avg (fun Y : Fin k → Fin l → Fin t → Bool =>
        avg (fun X : Fin k → Fin l → Fin s → Bool =>
          best (fun ij : Fin (k * l) => score (e (X, Y) ij)))) =
      M (k * l) (s + t) := by
    have hp := avg_prod (fun p : (Fin k → Fin l → Fin t → Bool) × (Fin k → Fin l → Fin s → Bool) =>
        best (fun ij => score (e (p.2, p.1) ij)))
    have hsw := avg_equiv (Equiv.prodComm (Fin k → Fin l → Fin t → Bool)
        (Fin k → Fin l → Fin s → Bool))
        (fun p : (Fin k → Fin l → Fin s → Bool) × (Fin k → Fin l → Fin t → Bool) =>
          best (fun ij => score (e p ij)))
    rw [← hp]
    calc
      avg (fun p : (Fin k → Fin l → Fin t → Bool) × (Fin k → Fin l → Fin s → Bool) =>
          best (fun ij => score (e (p.2, p.1) ij)))
          = avg (fun p : (Fin k → Fin l → Fin s → Bool) × (Fin k → Fin l → Fin t → Bool) =>
              best (fun ij => score (e p ij))) := hsw
      _ = M (k * l) (s + t) := avg_equiv e (fun a => best (fun ij => score (a ij)))
  calc
    M k s + M l t =
        avg (fun X : Fin k → Fin l → Fin s → Bool =>
          score (X (exists_best_eq (fun i => score (X i l0))).choose l0) +
          avg (fun Y : Fin k → Fin l → Fin t → Bool =>
            best (fun j : Fin l =>
              score (Y (exists_best_eq (fun i => score (X i l0))).choose j)))) := by
      simp_rw [hY_marg, avg_add, avg_const, hX_marg]
    _ ≤ avg (fun Y : Fin k → Fin l → Fin t → Bool =>
          avg (fun X : Fin k → Fin l → Fin s → Bool =>
            best (fun i : Fin k => score (X i l0) + best (fun j : Fin l => score (Y i j))))) :=
      hstep2
    _ ≤ avg (fun Y : Fin k → Fin l → Fin t → Bool =>
          avg (fun X : Fin k → Fin l → Fin s → Bool =>
            best (fun ij : Fin (k * l) => score (e (X, Y) ij)))) :=
      avg_le_avg hstep1
    _ = M (k * l) (s + t) := hcomb

private lemma M_pow_mul_le {k : ℕ} (hk : 0 < k) (r m : ℕ) :
    (m : ℝ) * M k r ≤ M (k ^ m) (m * r) := by
  induction m with
  | zero =>
    simp [M_one]
  | succ m ih =>
    have hpow : 0 < k ^ m := pow_pos hk m
    have hsup := M_superadditive (k ^ m) k (m * r) r hpow hk
    have h1 : k ^ (m + 1) = k ^ m * k := pow_succ k m
    have h2 : (m + 1) * r = m * r + r := by ring
    rw [h1, h2]
    push_cast
    linarith

private lemma M_two_pow_linear (r q m : ℕ) (hm : r ≤ m) :
    (r : ℝ) * M 2 (q + 1) + ((m - r : ℕ) : ℝ) * M 2 q ≤
      M (2 ^ m) (r * (q + 1) + (m - r) * q) := by
  have h1 := M_pow_mul_le (by norm_num : 0 < 2) (q + 1) r
  have h2 := M_pow_mul_le (by norm_num : 0 < 2) q (m - r)
  have hsup := M_superadditive (2 ^ r) (2 ^ (m - r)) (r * (q + 1)) ((m - r) * q)
    (pow_pos (by norm_num) r) (pow_pos (by norm_num) (m - r))
  have hexp : 2 ^ r * 2 ^ (m - r) = 2 ^ m := by
    rw [← pow_add, Nat.add_sub_cancel' hm]
  rw [hexp] at hsup
  linarith

/-! ### Upper bound -/

private lemma cosh_le_exp_half_sq (x : ℝ) :
    (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
  suffices h : ∀ y : ℝ, 0 ≤ y → (Real.exp y + Real.exp (-y)) / 2 ≤ Real.exp (y ^ 2 / 2) by
    rcases le_total 0 x with hx | hx
    · exact h x hx
    · have := h (-x) (neg_nonneg.mpr hx)
      simpa [add_comm] using this
  intro y hy
  let g : ℝ → ℝ := fun z => z * (Real.exp z + Real.exp (-z)) - (Real.exp z - Real.exp (-z))
  have hg_deriv : ∀ z : ℝ, HasDerivAt g (z * (Real.exp z - Real.exp (-z))) z := by
    intro z
    have hneg : HasDerivAt (fun z : ℝ => Real.exp (-z)) (Real.exp (-z) * -1) z :=
      (Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)
    have h1 : HasDerivAt (fun z : ℝ => z * (Real.exp z + Real.exp (-z)))
        (1 * (Real.exp z + Real.exp (-z)) + z * (Real.exp z + Real.exp (-z) * -1)) z :=
      (hasDerivAt_id z).mul ((Real.hasDerivAt_exp z).add hneg)
    have h2 : HasDerivAt (fun z : ℝ => Real.exp z - Real.exp (-z))
        (Real.exp z - Real.exp (-z) * -1) z :=
      (Real.hasDerivAt_exp z).sub hneg
    have hsub := h1.sub h2
    have hval : (1 * (Real.exp z + Real.exp (-z)) + z * (Real.exp z + Real.exp (-z) * -1)) -
        (Real.exp z - Real.exp (-z) * -1) = z * (Real.exp z - Real.exp (-z)) := by ring
    rwa [hval] at hsub
  have hg_nonneg : ∀ z ∈ Set.Ici (0 : ℝ), 0 ≤ g z := by
    have hcont : Continuous g := continuous_iff_continuousAt.mpr fun z => (hg_deriv z).continuousAt
    have hdiff : Differentiable ℝ g := fun z => (hg_deriv z).differentiableAt
    have hmono : MonotoneOn g (Set.Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont.continuousOn hdiff.differentiableOn ?_
      intro z hz
      rw [interior_Ici] at hz
      rw [(hg_deriv z).deriv]
      have hexp : Real.exp (-z) ≤ Real.exp z := Real.exp_le_exp.mpr (by linarith [hz.out])
      exact mul_nonneg (le_of_lt hz.out) (sub_nonneg.mpr hexp)
    intro z hz
    have h0 : g 0 = 0 := by simp [g]
    rw [← h0]
    exact hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hz hz
  let f : ℝ → ℝ := fun z => (Real.exp z + Real.exp (-z)) * Real.exp (-(z ^ 2 / 2))
  have hf_deriv : ∀ z : ℝ, HasDerivAt f (-g z * Real.exp (-(z ^ 2 / 2))) z := by
    intro z
    have hneg : HasDerivAt (fun z : ℝ => Real.exp (-z)) (Real.exp (-z) * -1) z :=
      (Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)
    have h1 : HasDerivAt (fun z : ℝ => Real.exp z + Real.exp (-z)) (Real.exp z + Real.exp (-z) * -1) z :=
      (Real.hasDerivAt_exp z).add hneg
    have hp : HasDerivAt (fun z : ℝ => -(z ^ 2 / 2)) (-(2 * z ^ (2 - 1) / 2)) z :=
      ((hasDerivAt_pow 2 z).div_const 2).neg
    have h2 : HasDerivAt (fun z : ℝ => Real.exp (-(z ^ 2 / 2)))
        (Real.exp (-(z ^ 2 / 2)) * -(2 * z ^ (2 - 1) / 2)) z :=
      (Real.hasDerivAt_exp _).comp z hp
    have hmul := h1.mul h2
    have hval : (Real.exp z + Real.exp (-z) * -1) * Real.exp (-(z ^ 2 / 2)) +
        (Real.exp z + Real.exp (-z)) * (Real.exp (-(z ^ 2 / 2)) * -(2 * z ^ (2 - 1) / 2)) =
        -g z * Real.exp (-(z ^ 2 / 2)) := by
      simp only [g]
      norm_num
      ring
    rwa [hval] at hmul
  have hf_anti : AntitoneOn f (Set.Ici (0 : ℝ)) := by
    have hcont : Continuous f := continuous_iff_continuousAt.mpr fun z => (hf_deriv z).continuousAt
    have hdiff : Differentiable ℝ f := fun z => (hf_deriv z).differentiableAt
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont.continuousOn hdiff.differentiableOn ?_
    intro z hz
    rw [interior_Ici] at hz
    rw [(hf_deriv z).deriv]
    have hgz := hg_nonneg z (Set.mem_Ici.mpr (le_of_lt hz))
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hgz) (Real.exp_pos _).le
  have hf_le : f y ≤ f 0 := hf_anti (by simp : (0 : ℝ) ∈ Set.Ici 0) (Set.mem_Ici.mpr hy) hy
  have hf0 : f 0 = 2 := by simp [f]; norm_num
  rw [hf0] at hf_le
  have hpos : 0 < Real.exp (y ^ 2 / 2) := Real.exp_pos _
  have hdiv : (Real.exp y + Real.exp (-y)) / Real.exp (y ^ 2 / 2) ≤ 2 := by
    simpa [f, Real.exp_neg, div_eq_mul_inv] using hf_le
  rw [div_le_iff₀ hpos] at hdiv
  linarith

private lemma avg_exp_score (t : ℕ) (lam : ℝ) :
    avg (fun w : Fin t → Bool => Real.exp (lam * score w)) =
      ((Real.exp lam + Real.exp (-lam)) / 2) ^ t := by
  induction t with
  | zero =>
    have : Nonempty (Fin 0 → Bool) := ⟨Fin.elim0⟩
    simp [score, avg_const]
  | succ t ih =>
    let e : (Fin t → Bool) × Bool ≃ (Fin (t + 1) → Bool) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun w => (Fin.init w, w (Fin.last t))
        left_inv := fun p => by
          ext1
          · ext i; simp
          · simp
        right_inv := fun w => Fin.snoc_init_self w }
    rw [← avg_equiv e]
    have hsnoc : ∀ (u : Fin t → Bool) (b : Bool),
        score (Fin.snoc u b) = score u + (if b then 1 else -1) := by
      intro u b
      simp only [score, Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp [Fin.snoc_castSucc]
      · simp [Fin.snoc_last]
    have hexp : ∀ p : (Fin t → Bool) × Bool,
        Real.exp (lam * score (e p)) =
          Real.exp (lam * score p.1) * Real.exp (lam * (if p.2 then 1 else -1)) := by
      intro p
      change Real.exp (lam * score (Fin.snoc p.1 p.2)) = _
      rw [hsnoc, mul_add, Real.exp_add]
    simp_rw [hexp]
    rw [avg_prod]
    have hinner : ∀ u : Fin t → Bool,
        avg (fun b : Bool => Real.exp (lam * score u) * Real.exp (lam * (if b then 1 else -1))) =
          Real.exp (lam * score u) * ((Real.exp lam + Real.exp (-lam)) / 2) := by
      intro u
      simp only [avg, Fintype.card_bool, Nat.cast_ofNat, Fintype.sum_bool, ↓reduceIte,
        Bool.false_eq_true, mul_one, mul_neg]
      ring
    simp_rw [hinner, avg_mul_const, ih, pow_succ]

private lemma M_le_min_upper (k t : ℕ) (hk : 0 < k) (ht : 0 < t) :
    M k t ≤ min (t : ℝ) (Real.sqrt (2 * t * Real.log k)) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : Nonempty (Fin k → Fin t → Bool) := ⟨fun _ _ => false⟩
  refine le_min ?_ ?_
  · rw [← avg_const (Ω := Fin k → Fin t → Bool) (t : ℝ)]
    refine avg_le_avg fun a => ?_
    rw [best_le_iff]
    intro i
    exact score_le (a i)
  · rcases Nat.eq_or_lt_of_le hk with rfl | hk2
    · rw [M_one]
      exact Real.sqrt_nonneg _
    · have hk_real : (1 : ℝ) < k := Nat.one_lt_cast.mpr hk2
      have hlog_pos : 0 < Real.log k := Real.log_pos hk_real
      have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
      let lam : ℝ := Real.sqrt (2 * Real.log k / t)
      have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos (mul_pos two_pos hlog_pos) ht_pos)
      have hlam_sq : lam ^ 2 = 2 * Real.log k / t := Real.sq_sqrt (div_pos (mul_pos two_pos hlog_pos) ht_pos).le
      have hjensen : Real.exp (lam * M k t) ≤
          avg (fun a : Fin k → Fin t → Bool => Real.exp (lam * best (fun i => score (a i)))) := by
        have hcvx := convexOn_exp.map_sum_le
          (t := (Finset.univ : Finset (Fin k → Fin t → Bool)))
          (w := fun _ => (Fintype.card (Fin k → Fin t → Bool) : ℝ)⁻¹)
          (p := fun a => lam * best (fun i => score (a i)))
          (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
          (by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have hne : (Fintype.card (Fin k → Fin t → Bool) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr Fintype.card_ne_zero
            field_simp [hne])
          (fun _ _ => Set.mem_univ _)
        simp only [smul_eq_mul] at hcvx
        have h1 : lam * M k t = ∑ x : Fin k → Fin t → Bool,
            (Fintype.card (Fin k → Fin t → Bool) : ℝ)⁻¹ * (lam * best fun i => score (x i)) := by
          simp only [M, avg, div_eq_inv_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          ring
        have h2 : avg (fun a : Fin k → Fin t → Bool => Real.exp (lam * best (fun i => score (a i)))) =
            ∑ x : Fin k → Fin t → Bool,
              (Fintype.card (Fin k → Fin t → Bool) : ℝ)⁻¹ * Real.exp (lam * best fun i => score (x i)) := by
          simp only [avg, div_eq_inv_mul, Finset.mul_sum]
        rw [h1, h2]
        exact hcvx
      have hsum_bound :
          avg (fun a : Fin k → Fin t → Bool => Real.exp (lam * best (fun i => score (a i)))) ≤
            avg (fun a : Fin k → Fin t → Bool => ∑ i : Fin k, Real.exp (lam * score (a i))) := by
        refine avg_le_avg fun a => ?_
        obtain ⟨i₀, hi₀⟩ := exists_best_eq (fun i => score (a i))
        rw [← hi₀]
        exact Finset.single_le_sum (f := fun i : Fin k => Real.exp (lam * score (a i)))
          (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i₀)
      have havg_sum :
          avg (fun a : Fin k → Fin t → Bool => ∑ i : Fin k, Real.exp (lam * score (a i))) =
            (k : ℝ) * ((Real.exp lam + Real.exp (-lam)) / 2) ^ t := by
        simp only [avg, Finset.sum_comm (s := (Finset.univ : Finset (Fin k → Fin t → Bool)))]
        rw [Finset.sum_div]
        have hrow : ∀ i : Fin k,
            (∑ a : Fin k → Fin t → Bool, Real.exp (lam * score (a i))) /
              (Fintype.card (Fin k → Fin t → Bool) : ℝ) =
              ((Real.exp lam + Real.exp (-lam)) / 2) ^ t := by
          intro i
          let eRow : (Fin t → Bool) × ({j : Fin k // j ≠ i} → Fin t → Bool) ≃
              (Fin k → Fin t → Bool) :=
            { toFun := fun p j => if h : j = i then p.1 else p.2 ⟨j, h⟩
              invFun := fun a => (a i, fun j => a j.1)
              left_inv := fun p => by
                ext1
                · simp
                · ext j u; simp [j.2]
              right_inv := fun a => funext fun j => by
                by_cases h : j = i <;> simp [h] }
          have h1 := avg_equiv eRow (fun a => Real.exp (lam * score (a i)))
          have hfun : (fun p : (Fin t → Bool) × ({j : Fin k // j ≠ i} → Fin t → Bool) =>
              Real.exp (lam * score (eRow p i))) =
              (fun p => Real.exp (lam * score p.1)) := by
            ext p; simp [eRow]
          rw [hfun] at h1
          have h2 := avg_fst (Ω₂ := {j : Fin k // j ≠ i} → Fin t → Bool)
            (fun w : Fin t → Bool => Real.exp (lam * score w))
          rw [h2, avg_exp_score] at h1
          exact h1.symm
        simp_rw [hrow]
        simp
      have hexp_bound :
          (k : ℝ) * ((Real.exp lam + Real.exp (-lam)) / 2) ^ t ≤
            Real.exp (Real.log k + t * (lam ^ 2 / 2)) := by
        have hpow : ((Real.exp lam + Real.exp (-lam)) / 2) ^ t ≤ (Real.exp (lam ^ 2 / 2)) ^ t := by
          refine pow_le_pow_left₀ ?_ (cosh_le_exp_half_sq lam) t
          positivity
        calc
          (k : ℝ) * ((Real.exp lam + Real.exp (-lam)) / 2) ^ t
              ≤ (k : ℝ) * (Real.exp (lam ^ 2 / 2)) ^ t :=
            mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
          _ = Real.exp (Real.log k) * Real.exp (t * (lam ^ 2 / 2)) := by
            rw [Real.exp_log (Nat.cast_pos.mpr hk), ← Real.exp_nat_mul]
          _ = Real.exp (Real.log k + t * (lam ^ 2 / 2)) := (Real.exp_add _ _).symm
      have htot := hjensen.trans (hsum_bound.trans (havg_sum.le.trans hexp_bound))
      have hlog_le : lam * M k t ≤ Real.log k + t * (lam ^ 2 / 2) := by
        have h := Real.log_le_log (Real.exp_pos _) htot
        simpa [Real.log_exp] using h
      rw [hlam_sq] at hlog_le
      have hsimp : Real.log k + t * (2 * Real.log k / t / 2) = 2 * Real.log k := by
        field_simp [ht_pos.ne']
        ring
      rw [hsimp] at hlog_le
      have hdiv : M k t ≤ (2 * Real.log k) / lam := by
        rw [le_div_iff₀ hlam_pos]
        linarith
      have heq_sqrt : (2 * Real.log k) / lam = Real.sqrt (2 * t * Real.log k) := by
        symm
        apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).mpr
        rw [div_mul_div_comm, ← pow_two, ← pow_two, hlam_sq]
        field_simp [ht_pos.ne', hlog_pos.ne']
      rwa [heq_sqrt] at hdiv

/-! ### Lower bounds -/

private lemma centralBinom_succ_rel (q : ℕ) :
    (q + 1) * Nat.centralBinom (q + 1) = 2 * (2 * q + 1) * Nat.centralBinom q := by
  simp only [Nat.centralBinom_eq_two_mul_choose]
  have hsymm : (2 * q + 1).choose (q + 1) = (2 * q + 1).choose q := by
    have h := Nat.choose_symm (by omega : q + 1 ≤ 2 * q + 1)
    rw [show 2 * q + 1 - (q + 1) = q by omega] at h
    exact h.symm
  have h1 : (2 * (q + 1)).choose (q + 1) = 2 * (2 * q + 1).choose q := by
    rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega, Nat.choose_succ_succ, hsymm]
    omega
  have h2 : (2 * q + 1).choose q * (q + 1) = (2 * q + 1) * (2 * q).choose q := by
    have ha : (2 * q + 1).choose (q + 1) = (2 * q).choose q + (2 * q).choose (q + 1) :=
      Nat.choose_succ_succ (2 * q) q
    have hb : (2 * q).choose (q + 1) * (q + 1) = (2 * q).choose q * q := by
      simpa [show 2 * q - q = q by omega] using Nat.choose_succ_right_eq (2 * q) q
    rw [← hsymm, ha]
    nlinarith
  rw [h1]
  nlinarith

private lemma M_two_sq_div_mono (q : ℕ) (hq : 1 ≤ q) :
    (M 2 q) ^ 2 / q ≤ (M 2 (q + 1)) ^ 2 / (q + 1 : ℕ) := by
  rw [M_two_eq q, M_two_eq (q + 1)]
  have hcb : ((q + 1 : ℕ) : ℝ) * (Nat.centralBinom (q + 1) : ℝ) =
      2 * (2 * q + 1) * (Nat.centralBinom q : ℝ) := by
    exact_mod_cast centralBinom_succ_rel q
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hq1_pos : (0 : ℝ) < (q + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos q)
  have hrel : ((q + 1 : ℕ) : ℝ) * (Nat.centralBinom (q + 1) : ℝ) / 4 ^ (q + 1) =
      ((2 * q + 1 : ℝ) / (2 * q)) * ((q : ℝ) * (Nat.centralBinom q : ℝ) / 4 ^ q) := by
    rw [pow_succ, hcb]
    field_simp [hq_pos.ne']
    ring
  rw [hrel]
  have hratio : 1 ≤ ((2 * (q : ℝ) + 1) ^ 2) / (4 * q * (q + 1)) := by
    rw [one_le_div (by positivity)]
    nlinarith
  have hnn : 0 ≤ (((q : ℝ) * (Nat.centralBinom q : ℝ) / 4 ^ q) ^ 2 / q) := by positivity
  calc
    ((q : ℝ) * (Nat.centralBinom q : ℝ) / 4 ^ q) ^ 2 / q
        = (((q : ℝ) * (Nat.centralBinom q : ℝ) / 4 ^ q) ^ 2 / q) * 1 := (mul_one _).symm
    _ ≤ (((q : ℝ) * (Nat.centralBinom q : ℝ) / 4 ^ q) ^ 2 / q) *
          (((2 * (q : ℝ) + 1) ^ 2) / (4 * q * (q + 1))) := mul_le_mul_of_nonneg_left hratio hnn
    _ = (((2 * (q : ℝ) + 1) / (2 * q)) *
          ((q : ℝ) * (Nat.centralBinom q : ℝ) / 4 ^ q)) ^ 2 / ((q + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp [hq_pos.ne', hq1_pos.ne']
      ring

private lemma M_two_lower_two (q : ℕ) (hq : 2 ≤ q) :
    Real.sqrt (9 / 32 * q) ≤ M 2 q := by
  have hmono : ∀ n : ℕ, 2 ≤ n → (9 / 32 : ℝ) ≤ (M 2 n) ^ 2 / n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have hm2 : M 2 2 = 3 / 4 := by
        rw [M_two_eq 2]
        norm_num [Nat.centralBinom, Nat.choose]
      rw [hm2]
      norm_num
    | succ k hk ih =>
      exact ih.trans (M_two_sq_div_mono k (by omega))
  have h := hmono q hq
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hsq : (Real.sqrt (9 / 32 * q)) ^ 2 ≤ (M 2 q) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    rw [le_div_iff₀ hq_pos] at h
    linarith
  have hm_nn : 0 ≤ M 2 q := by
    rw [M_two_eq q]
    positivity
  exact my_le_of_sq_le_sq hsq hm_nn

private lemma M_two_interp (q : ℕ) (hq : 1 ≤ q) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Real.sqrt (q + θ) / 2 ≤ (1 - θ) * M 2 q + θ * M 2 (q + 1) := by
  have hm1 : 0 ≤ M 2 q := by rw [M_two_eq]; positivity
  have hm2 : 0 ≤ M 2 (q + 1) := by rw [M_two_eq]; positivity
  have hrhs_nn : 0 ≤ (1 - θ) * M 2 q + θ * M 2 (q + 1) :=
    add_nonneg (mul_nonneg (by linarith) hm1) (mul_nonneg hθ0 hm2)
  refine my_le_of_sq_le_sq ?_ hrhs_nn
  rw [div_pow, Real.sq_sqrt (by positivity)]
  rcases eq_or_lt_of_le hq with rfl | hq2
  · have hm1' : M 2 1 = 1 / 2 := by rw [M_two_eq 1]; norm_num [Nat.centralBinom]
    have hm2' : M 2 2 = 3 / 4 := by
      rw [M_two_eq 2]; norm_num [Nat.centralBinom, Nat.choose]
    rw [hm1', hm2']
    push_cast
    nlinarith [sq_nonneg θ]
  · have hq2' : 2 ≤ q := hq2
    have ha := M_two_lower_two q hq2'
    have hb := M_two_lower_two (q + 1) (by omega)
    have hlow : (1 - θ) * Real.sqrt (9 / 32 * q) + θ * Real.sqrt (9 / 32 * (q + 1 : ℕ)) ≤
        (1 - θ) * M 2 q + θ * M 2 (q + 1) :=
      add_le_add (mul_le_mul_of_nonneg_left ha (by linarith))
        (mul_le_mul_of_nonneg_left hb hθ0)
    have hlow_nn : 0 ≤ (1 - θ) * Real.sqrt (9 / 32 * q) + θ * Real.sqrt (9 / 32 * (q + 1 : ℕ)) :=
      add_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
        (mul_nonneg hθ0 (Real.sqrt_nonneg _))
    refine le_trans ?_ (pow_le_pow_left₀ hlow_nn hlow 2)
    have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq2'
    have hcross : (9 / 32 : ℝ) * q ≤
        Real.sqrt (9 / 32 * q) * Real.sqrt (9 / 32 * (q + 1 : ℕ)) := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.le_sqrt_of_sq_le ?_
      push_cast
      nlinarith
    have hsq1 : (Real.sqrt (9 / 32 * q)) ^ 2 = 9 / 32 * q := Real.sq_sqrt (by positivity)
    have hsq2 : (Real.sqrt (9 / 32 * (q + 1 : ℕ))) ^ 2 = 9 / 32 * (q + 1 : ℕ) :=
      Real.sq_sqrt (by positivity)
    have hexpand : ((1 - θ) * Real.sqrt (9 / 32 * q) +
        θ * Real.sqrt (9 / 32 * (q + 1 : ℕ))) ^ 2 =
        (1 - θ) ^ 2 * (9 / 32 * q) + θ ^ 2 * (9 / 32 * (q + 1 : ℕ)) +
          2 * (1 - θ) * θ * (Real.sqrt (9 / 32 * q) * Real.sqrt (9 / 32 * (q + 1 : ℕ))) := by
      calc
        ((1 - θ) * Real.sqrt (9 / 32 * q) + θ * Real.sqrt (9 / 32 * (q + 1 : ℕ))) ^ 2
            = (1 - θ) ^ 2 * (Real.sqrt (9 / 32 * q)) ^ 2 +
                θ ^ 2 * (Real.sqrt (9 / 32 * (q + 1 : ℕ))) ^ 2 +
                2 * (1 - θ) * θ * (Real.sqrt (9 / 32 * q) * Real.sqrt (9 / 32 * (q + 1 : ℕ))) := by
              ring
        _ = (1 - θ) ^ 2 * (9 / 32 * q) + θ ^ 2 * (9 / 32 * (q + 1 : ℕ)) +
              2 * (1 - θ) * θ * (Real.sqrt (9 / 32 * q) * Real.sqrt (9 / 32 * (q + 1 : ℕ))) := by
              rw [hsq1, hsq2]
    rw [hexpand]
    have h2ab : 2 * (1 - θ) * θ * (9 / 32 * q) ≤
        2 * (1 - θ) * θ * (Real.sqrt (9 / 32 * q) * Real.sqrt (9 / 32 * (q + 1 : ℕ))) :=
      mul_le_mul_of_nonneg_left hcross (mul_nonneg (mul_nonneg two_pos.le (by linarith)) hθ0)
    have hquad : ((q : ℝ) + θ) / 4 ≤
        (1 - θ) ^ 2 * (9 / 32 * q) + θ ^ 2 * (9 / 32 * (q + 1 : ℕ)) +
          2 * (1 - θ) * θ * (9 / 32 * q) := by
      push_cast
      have h98 : 0 ≤ (q : ℝ) - 2 + (3 * θ - 4 / 3) ^ 2 := by
        linarith [sq_nonneg (3 * θ - 4 / 3)]
      nlinarith
    linarith

private lemma M_two_pow_ge_sqrt (m t : ℕ) (hm : 1 ≤ m) (hmt : m ≤ t) :
    Real.sqrt ((m : ℝ) * t) / 2 ≤ M (2 ^ m) t := by
  let q := t / m
  let r := t % m
  have hdiv : r + m * q = t := Nat.mod_add_div t m
  have hq : 1 ≤ q := Nat.div_pos hmt hm
  have hr : r < m := Nat.mod_lt t hm
  have hlin := M_two_pow_linear r q m hr.le
  have hidx : r * (q + 1) + (m - r) * q = t := by
    have : r * (q + 1) + (m - r) * q = r + (r + (m - r)) * q := by ring
    rw [this, Nat.add_sub_cancel' hr.le, hdiv]
  rw [hidx] at hlin
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let θ : ℝ := (r : ℝ) / m
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by
    rw [div_le_one hm_pos]
    exact Nat.cast_le.mpr hr.le
  have hint := M_two_interp q hq θ hθ0 hθ1
  have hscale : Real.sqrt ((m : ℝ) * t) / 2 = m * (Real.sqrt (q + θ) / 2) := by
    have hqt : (q : ℝ) + θ = (t : ℝ) / m := by
      have hdivR : (r : ℝ) + m * q = t := by exact_mod_cast hdiv
      simp only [θ]
      field_simp [hm_pos.ne']
      linarith
    rw [hqt]
    have hsq_eq : (Real.sqrt ((m : ℝ) * t) / 2) ^ 2 = ((m : ℝ) * (Real.sqrt ((t : ℝ) / m) / 2)) ^ 2 := by
      rw [div_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hm_pos.ne']
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq_eq
  have hrhs : (m : ℝ) * ((1 - θ) * M 2 q + θ * M 2 (q + 1)) =
      (r : ℝ) * M 2 (q + 1) + ((m - r : ℕ) : ℝ) * M 2 q := by
    simp only [θ, Nat.cast_sub hr.le]
    field_simp [hm_pos.ne']
    ring
  rw [hscale]
  calc
    (m : ℝ) * (Real.sqrt (q + θ) / 2) ≤ (m : ℝ) * ((1 - θ) * M 2 q + θ * M 2 (q + 1)) :=
      mul_le_mul_of_nonneg_left hint hm_pos.le
    _ = (r : ℝ) * M 2 (q + 1) + ((m - r : ℕ) : ℝ) * M 2 q := hrhs
    _ ≤ M (2 ^ m) t := hlin

private lemma log_two_le : Real.log 2 ≤ 7 / 10 := by
  rw [Real.log_le_iff_le_exp two_pos]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma log_three_le : Real.log 3 ≤ 9 / 8 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 8) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma log_seven_le : Real.log 7 ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma M_ge_sqrt_of_lt_three_pow (k t : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t) (hk3 : k < 3 ^ t) :
    Real.sqrt ((t : ℝ) * Real.log k) / 2 ≤ M k t := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp [M_one]
  by_cases hk2_eq : k = 2
  · subst hk2_eq
    have hlog : Real.log 2 ≤ 1 := log_two_le.trans (by norm_num)
    have hsq : Real.sqrt ((t : ℝ) * Real.log 2) / 2 ≤ Real.sqrt ((1 : ℕ) * t) / 2 := by
      refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (by norm_num)
      push_cast
      nlinarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
    have h2 : M (2 ^ 1) t = M 2 t := by simp
    exact hsq.trans ((M_two_pow_ge_sqrt 1 t le_rfl ht).trans (by rw [h2]))
  by_cases hk3_eq : k = 3
  · subst hk3_eq
    have ht2 : 2 ≤ t := by
      by_contra hlt
      have : t = 1 := by omega
      subst this
      omega
    have hm2 := M_two_lower_two t ht2
    have hm3 := hm2.trans (M_mono t (by norm_num : 0 < 2) (by norm_num : 2 ≤ 3))
    have h932 : Real.sqrt ((t : ℝ) * Real.log 3) / 2 ≤ Real.sqrt (9 / 32 * t) := by
      refine my_le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
      rw [div_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg t) (Real.log_nonneg (by norm_num))),
        Real.sq_sqrt (by positivity)]
      nlinarith [log_three_le, (Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
    exact h932.trans hm3
  have hk4 : 4 ≤ k := by omega
  by_cases hpow2 : k < 2 ^ t
  · let m := Nat.log 2 k
    have hm2 : 2 ≤ m := by
      rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]
      norm_num
      exact hk4
    have hm_le : 2 ^ m ≤ k := Nat.pow_log_le_self 2 (by omega)
    have hmt : m ≤ t := by
      by_contra htm
      have h1 : t < m := by omega
      have h2 : 2 ^ t ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) h1.le
      omega
    have hlog_le_m : Real.log k ≤ m := by
      by_cases hm_eq2 : m = 2
      · have hk7 : k ≤ 7 := by
          have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) k
          change k < 2 ^ (m + 1) at this
          rw [hm_eq2] at this
          omega
        rw [hm_eq2]
        exact (Real.log_le_log (by positivity) (Nat.cast_le.mpr hk7)).trans log_seven_le
      · have hm3 : 3 ≤ m := by omega
        have hk_lt : (k : ℝ) < (2 : ℝ) ^ (m + 1) := by
          exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) k
        have h1 : Real.log k ≤ (m + 1) * Real.log 2 := by
          calc
            Real.log k ≤ Real.log ((2 : ℝ) ^ (m + 1)) :=
              Real.log_le_log (by positivity) hk_lt.le
            _ = (m + 1 : ℕ) * Real.log 2 := Real.log_pow 2 (m + 1)
            _ = (m + 1 : ℝ) * Real.log 2 := by push_cast; rfl
        have hm3R : (3 : ℝ) ≤ m := by exact_mod_cast hm3
        nlinarith [log_two_le]
    have hsq : Real.sqrt ((t : ℝ) * Real.log k) / 2 ≤ Real.sqrt ((m : ℝ) * t) / 2 := by
      refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (by norm_num)
      nlinarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
    exact hsq.trans ((M_two_pow_ge_sqrt m t (by omega) hmt).trans (M_mono t (pow_pos (by norm_num) m) hm_le))
  · have h2t_le : 2 ^ t ≤ k := by omega
    let S := (Finset.range t).filter (fun b => 2 ^ (t - b) * 3 ^ b ≤ k)
    have h0S : 0 ∈ S := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨ht, by simpa using h2t_le⟩
    have hSne : S.Nonempty := ⟨0, h0S⟩
    let b := S.max' hSne
    have hbS : b ∈ S := Finset.max'_mem S hSne
    rw [Finset.mem_filter, Finset.mem_range] at hbS
    have hbt : b < t := hbS.1
    have hbk : 2 ^ (t - b) * 3 ^ b ≤ k := hbS.2
    have hnext : k < 2 ^ (t - (b + 1)) * 3 ^ (b + 1) := by
      by_cases hb1 : b + 1 = t
      · rw [hb1, Nat.sub_self, pow_zero, one_mul]
        exact hk3
      · have hnot : b + 1 ∉ S := by
          intro hmem
          have := Finset.le_max' S (b + 1) hmem
          change b + 1 ≤ b at this
          omega
        rw [Finset.mem_filter, Finset.mem_range] at hnot
        have hlt : b + 1 < t := by omega
        by_contra hle
        exact hnot ⟨hlt, by omega⟩
    have ht2 : 2 ≤ t := by
      by_contra ht1
      have : t = 1 := by omega
      subst this
      omega
    have hlog_k : Real.log k ≤ (7 / 10 : ℝ) * t + (1 / 2 : ℝ) * (b + 1) := by
      have hk_ltR : (k : ℝ) < (2 : ℝ) ^ (t - (b + 1)) * (3 : ℝ) ^ (b + 1) := by
        exact_mod_cast hnext
      have hdiv_eq : (2 : ℝ) ^ (t - (b + 1)) * (3 : ℝ) ^ (b + 1) =
          (2 : ℝ) ^ t * (3 / 2 : ℝ) ^ (b + 1) := by
        have hb1_le : b + 1 ≤ t := hbt
        have h2pow : (2 : ℝ) ^ t = (2 : ℝ) ^ (t - (b + 1)) * (2 : ℝ) ^ (b + 1) := by
          rw [← pow_add, Nat.sub_add_cancel hb1_le]
        rw [h2pow, div_pow]
        field_simp
      have hlog1 : Real.log k ≤ Real.log ((2 : ℝ) ^ t * (3 / 2 : ℝ) ^ (b + 1)) := by
        rw [← hdiv_eq]
        exact Real.log_le_log (by positivity) hk_ltR.le
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog1
      have hlog32 : Real.log (3 / 2 : ℝ) ≤ 1 / 2 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
        linarith
      push_cast at hlog1
      nlinarith [log_two_le]
    have hM_lower : (2 * (t : ℝ) + b) / 4 ≤ M k t := by
      have h1 := M_pow_mul_le (by norm_num : 0 < 2) 1 (t - b)
      have h2 := M_pow_mul_le (by norm_num : 0 < 3) 1 b
      have hsup := M_superadditive (2 ^ (t - b)) (3 ^ b) (t - b) b
        (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
      have hm21 : M 2 1 = 1 / 2 := by rw [M_two_eq 1]; norm_num [Nat.centralBinom]
      have hm31 : M 3 1 = 3 / 4 := M_three_one
      rw [hm21, mul_one] at h1
      rw [hm31, mul_one] at h2
      have hsum_exp : (t - b) + b = t := Nat.sub_add_cancel hbt.le
      rw [hsum_exp] at hsup
      have hmono := M_mono t (mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)) hbk
      have htbR : ((t - b : ℕ) : ℝ) = t - b := Nat.cast_sub hbt.le
      rw [htbR] at h1
      linarith
    have hsq_cmp : Real.sqrt ((t : ℝ) * Real.log k) / 2 ≤ (2 * (t : ℝ) + b) / 4 := by
      refine my_le_of_sq_le_sq ?_ (by positivity)
      rw [div_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg t) (Real.log_nonneg (Nat.one_le_cast.mpr hk)))]
      have ht2R : (2 : ℝ) ≤ t := by exact_mod_cast ht2
      have hbR : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      have hmul : (t : ℝ) * Real.log k ≤ (t : ℝ) * ((7 / 10 : ℝ) * t + (1 / 2 : ℝ) * (b + 1)) :=
        mul_le_mul_of_nonneg_left hlog_k (Nat.cast_nonneg t)
      nlinarith [sq_nonneg (b : ℝ)]
    exact hsq_cmp.trans hM_lower

private lemma M_ge_min_lower (k t : ℕ) (hk : 0 < k) (ht : 0 < t) :
    min (Real.sqrt ((t : ℝ) * Real.log k) / 2) (Real.sqrt 2 / 2 * t) ≤ M k t := by
  by_cases h : k < 3 ^ t
  · exact (min_le_left _ _).trans (M_ge_sqrt_of_lt_three_pow k t hk ht h)
  · have hk3 : 3 ^ t ≤ k := by omega
    have hm1 := M_pow_mul_le (by norm_num : 0 < 3) 1 t
    rw [M_three_one, mul_one] at hm1
    have hm2 := hm1.trans (M_mono t (pow_pos (by norm_num) t) hk3)
    have hsqrt2 : Real.sqrt 2 / 2 * t ≤ (t : ℝ) * (3 / 4) := by
      have h34 : Real.sqrt 2 / 2 ≤ 3 / 4 := by
        refine my_le_of_sq_le_sq ?_ (by norm_num)
        rw [div_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
    exact (min_le_right _ _).trans (hsqrt2.trans hm2)

private lemma M_ge_sqrt_of_log_le (k t : ℕ) (hk : 0 < k) (ht : 0 < t)
    (hlog : Real.log (k : ℝ) ≤ 2 * t) :
    Real.sqrt ((t : ℝ) * Real.log k) / 2 ≤ M k t := by
  have h1 : Real.sqrt ((t : ℝ) * Real.log k) / 2 ≤ Real.sqrt 2 / 2 * t := by
    refine my_le_of_sq_le_sq ?_ (by positivity)
    rw [div_pow, mul_pow, div_pow,
      Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg t) (Real.log_nonneg (Nat.one_le_cast.mpr hk))),
      Real.sq_sqrt (by norm_num)]
    nlinarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have h2 := M_ge_min_lower k t hk ht
  rw [min_eq_left h1] at h2
  exact h2

end OMA.P_mo_157736

theorem OMA.solution : type_of% @OMA.S_mo_157736.main := by
  open OMA.S_mo_157736 OMA.P_mo_157736 in
  refine ⟨?_, ?_, ?_⟩
  · intro k t hk ht
    exact ⟨M_ge_min_lower k t hk ht, M_ge_sqrt_of_log_le k t hk ht, M_le_min_upper k t hk ht⟩
  · exact M_two_eq
  · exact M_superadditive
