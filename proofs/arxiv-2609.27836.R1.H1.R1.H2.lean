import OMAReductions.R_arxiv_2609_27836_R1_H1_R1

-- Step arxiv-2609.27836.R1.H1.R1.H2 (reduction arxiv-2609.27836.R1.H1.R1 of step arxiv-2609.27836.R1.H1).
-- Credit: @mjkang-estrella

open OMA.S_arxiv_2609_27836

-- ===== part Kernel =====
open scoped BigOperators

namespace OM32

open OMA.S_arxiv_2609_27836

/-- Birth–death transition probabilities on levels `0..d` (root `0`).
`a` = down probability, `e` = up probability inside the rare levels, `h` = entrance probability. -/
def Pn (d : ℕ) (a e h : ℝ) (i j : ℕ) : ℝ :=
  if i = 0 then (if j = 0 then 1 - h else if j = 1 then h else 0)
  else if j + 1 = i then a
  else if j = i then (if i < d then 1 - a - e else 1 - a)
  else if j = i + 1 then (if i < d then e else 0)
  else 0

/-- Unnormalized reversible measure. -/
noncomputable def nu (a e h : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => h * e ^ k / a ^ (k + 1)

def PM (d : ℕ) (a e h : ℝ) : StateKernel (d + 1) := fun i j => Pn d a e h i j

noncomputable def Zs (d : ℕ) (a e h : ℝ) : ℝ := ∑ i : Fin (d + 1), nu a e h i

noncomputable def piv (d : ℕ) (a e h : ℝ) : Fin (d + 1) → ℝ := fun i => nu a e h i / Zs d a e h

section params

variable {d : ℕ} {a e h : ℝ}

lemma Pn_zero_zero : Pn d a e h 0 0 = 1 - h := by simp [Pn]
lemma Pn_zero_one : Pn d a e h 0 1 = h := by simp [Pn]
lemma Pn_zero_ge2 {j : ℕ} (hj : 2 ≤ j) : Pn d a e h 0 j = 0 := by
  unfold Pn; split_ifs <;> first | rfl | (exfalso; omega)
lemma Pn_down {i : ℕ} : Pn d a e h (i + 1) i = a := by simp [Pn]
lemma Pn_diag_lt {i : ℕ} (hi : 1 ≤ i) (hid : i < d) : Pn d a e h i i = 1 - a - e := by
  unfold Pn; split_ifs <;> first | rfl | (exfalso; omega)
lemma Pn_diag_d (hd : 1 ≤ d) : Pn d a e h d d = 1 - a := by
  unfold Pn; split_ifs <;> first | rfl | (exfalso; omega)
lemma Pn_up {i : ℕ} (hi : 1 ≤ i) (hid : i < d) : Pn d a e h i (i + 1) = e := by
  unfold Pn; split_ifs <;> first | rfl | (exfalso; omega)
lemma Pn_far {i j : ℕ} (hi : 1 ≤ i) (h1 : j + 1 ≠ i) (h2 : j ≠ i) (h3 : j ≠ i + 1) :
    Pn d a e h i j = 0 := by
  unfold Pn; split_ifs <;> first | rfl | (exfalso; omega)
lemma Pn_up_d {i : ℕ} (hid : d ≤ i) (hi : 1 ≤ i) : Pn d a e h i (i + 1) = 0 := by
  unfold Pn; split_ifs <;> first | rfl | (exfalso; omega)

/-- Pointwise decomposition of a rare row. -/
lemma Pn_rare_eq {i : ℕ} (hi : 1 ≤ i) (j : ℕ) :
    Pn d a e h i j = (if j = i - 1 then a else 0) +
      (if j = i then (if i < d then 1 - a - e else 1 - a) else 0) +
      (if j = i + 1 then (if i < d then e else 0) else 0) := by
  unfold Pn; split_ifs <;> first | (exfalso; omega) | ring

lemma Pn_row_sum (hd : 1 ≤ d) (i : ℕ) (hi : i ≤ d) :
    ∑ j ∈ Finset.range (d + 1), Pn d a e h i j = 1 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · have : ∀ j, Pn d a e h 0 j = (if j = 0 then 1 - h else 0) + (if j = 1 then h else 0) := by
      intro j; unfold Pn; split_ifs <;> first | (exfalso; omega) | ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs <;> first | (exfalso; omega) | ring
  · simp only [Pn_rare_eq (d := d) (a := a) (e := e) (h := h) hi0, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_range]
    split_ifs <;> first | (exfalso; omega) | ring

lemma PM_row_sum (hd : 1 ≤ d) (i : Fin (d + 1)) : ∑ j, PM d a e h i j = 1 := by
  have := Pn_row_sum (d := d) (a := a) (e := e) (h := h) hd i.val (by omega)
  rw [← this, ← Fin.sum_univ_eq_sum_range (fun j => Pn d a e h i j)]
  rfl

lemma Pn_nonneg (ha : 0 ≤ a) (he : 0 ≤ e) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hae : a + e ≤ 1)
    (i j : ℕ) : 0 ≤ Pn d a e h i j := by
  unfold Pn
  split_ifs <;> linarith

lemma Pn_le_one (ha : 0 ≤ a) (he : 0 ≤ e) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hae : a + e ≤ 1)
    (i j : ℕ) : Pn d a e h i j ≤ 1 := by
  unfold Pn
  split_ifs <;> linarith

lemma nu_pos (ha : 0 < a) (he : 0 < e) (hh : 0 < h) (i : ℕ) : 0 < nu a e h i := by
  cases i with
  | zero => simp [nu]
  | succ k => simp only [nu]; positivity

lemma nu_succ_succ (ha : 0 < a) (k : ℕ) :
    nu a e h (k + 2) = nu a e h (k + 1) * e / a := by
  simp only [nu]; field_simp; ring

lemma nu_one : nu a e h 1 = h / a := by simp [nu]

/-- Detailed balance on levels `≤ d`. -/
lemma nu_balance (ha : 0 < a) (i j : ℕ) (hi : i ≤ d) (hj : j ≤ d) :
    nu a e h i * Pn d a e h i j = nu a e h j * Pn d a e h j i := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · -- i < j
    by_cases hj1 : j = i + 1
    · subst hj1
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [Pn_zero_one, Pn_down, nu_one]; simp [nu]; field_simp
      · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        rw [Pn_up (by omega) (by omega), Pn_down, nu_succ_succ ha]; field_simp
    · have h1 : Pn d a e h i j = 0 := by
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · exact Pn_zero_ge2 (by omega)
        · exact Pn_far hi0 (by omega) (by omega) hj1
      have h2 : Pn d a e h j i = 0 := Pn_far (by omega) (by omega) (by omega) (by omega)
      rw [h1, h2]; ring
  · ring
  · by_cases hi1 : i = j + 1
    · subst hi1
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [Pn_zero_one, Pn_down, nu_one]; simp [nu]; field_simp
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        rw [Pn_up (by omega) (by omega), Pn_down, nu_succ_succ ha]; field_simp
    · have h1 : Pn d a e h j i = 0 := by
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · exact Pn_zero_ge2 (by omega)
        · exact Pn_far hj0 (by omega) (by omega) hi1
      have h2 : Pn d a e h i j = 0 := Pn_far (by omega) (by omega) (by omega) (by omega)
      rw [h1, h2]; ring

lemma Zs_pos (ha : 0 < a) (he : 0 < e) (hh : 0 < h) : 0 < Zs d a e h :=
  Finset.sum_pos (fun i _ => nu_pos ha he hh i) Finset.univ_nonempty

lemma piv_pos (ha : 0 < a) (he : 0 < e) (hh : 0 < h) (i : Fin (d + 1)) : 0 < piv d a e h i :=
  div_pos (nu_pos ha he hh i) (Zs_pos ha he hh)

lemma piv_sum (ha : 0 < a) (he : 0 < e) (hh : 0 < h) : ∑ i, piv d a e h i = 1 := by
  unfold piv; rw [← Finset.sum_div]; exact div_self (Zs_pos ha he hh).ne'

lemma piv_balance (ha : 0 < a) (i j : Fin (d + 1)) :
    piv d a e h i * PM d a e h i j = piv d a e h j * PM d a e h j i := by
  unfold piv PM
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, nu_balance ha i j (by omega) (by omega)]

/-! ### Irreducibility -/

lemma PM_nonneg (ha : 0 ≤ a) (he : 0 ≤ e) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hae : a + e ≤ 1)
    (i j : Fin (d + 1)) : 0 ≤ PM d a e h i j := Pn_nonneg ha he hh hh1 hae _ _

lemma mat_pow_nonneg {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : ∀ i j, 0 ≤ M i j) (k : ℕ) :
    ∀ i j, 0 ≤ (M ^ k) i j := by
  induction k with
  | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    intro i j; rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg (fun l _ => mul_nonneg (ih i l) (hM l j))

lemma mat_pow_trans {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {i l j : Fin m} {k1 k2 : ℕ} (h1 : 0 < (M ^ k1) i l) (h2 : 0 < (M ^ k2) l j) :
    0 < (M ^ (k1 + k2)) i j := by
  rw [pow_add, Matrix.mul_apply]
  refine lt_of_lt_of_le (mul_pos h1 h2) ?_
  exact Finset.single_le_sum (f := fun x => (M ^ k1) i x * (M ^ k2) x j)
    (fun x _ => mul_nonneg (mat_pow_nonneg hM k1 i x) (mat_pow_nonneg hM k2 x j))
    (Finset.mem_univ l)

lemma mat_reach_step {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {i l j : Fin m} (h1 : ∃ k, 0 < (M ^ k) i l) (h2 : 0 < M l j) : ∃ k, 0 < (M ^ k) i j := by
  obtain ⟨k, hk⟩ := h1
  exact ⟨k + 1, mat_pow_trans hM hk (by rwa [pow_one])⟩

lemma PM_irred (hd : 1 ≤ d) (ha : 0 < a) (he : 0 < e) (hh : 0 < h) (hh1 : h ≤ 1)
    (hae : a + e ≤ 1) (i j : Fin (d + 1)) : ∃ k, 0 < (PM d a e h ^ k) i j := by
  have hM := PM_nonneg (d := d) ha.le he.le hh.le hh1 hae
  -- every state reaches the root
  have down : ∀ t : ℕ, ∀ ht : t < d + 1, ∃ k, 0 < (PM d a e h ^ k) ⟨t, ht⟩ 0 := by
    intro t
    induction t with
    | zero => intro ht; exact ⟨0, by simp⟩
    | succ t ih =>
      intro ht
      obtain ⟨k, hk⟩ := ih (by omega)
      refine ⟨1 + k, mat_pow_trans hM (l := ⟨t, by omega⟩) ?_ hk⟩
      rw [pow_one]; show 0 < Pn d a e h (t + 1) t; rw [Pn_down]; exact ha
  have up : ∀ t : ℕ, ∀ ht : t < d + 1, ∃ k, 0 < (PM d a e h ^ k) 0 ⟨t, ht⟩ := by
    intro t
    induction t with
    | zero => intro ht; exact ⟨0, by simp⟩
    | succ t ih =>
      intro ht
      refine mat_reach_step hM (ih (by omega)) ?_
      show 0 < Pn d a e h t (t + 1)
      rcases Nat.eq_zero_or_pos t with rfl | ht0
      · rw [Pn_zero_one]; exact hh
      · rw [Pn_up ht0 (by omega)]; exact he
  obtain ⟨k1, h1⟩ := down i.val i.isLt
  obtain ⟨k2, h2⟩ := up j.val j.isLt
  exact ⟨k1 + k2, mat_pow_trans hM h1 h2⟩

theorem reversible (hd : 1 ≤ d) (ha : 0 < a) (he : 0 < e) (hh : 0 < h) (hh1 : h ≤ 1)
    (hae : a + e ≤ 1) : ReversibleKernel (PM d a e h) (piv d a e h) :=
  ⟨piv_pos ha he hh, piv_sum ha he hh, PM_nonneg ha.le he.le hh.le hh1 hae,
    PM_row_sum hd, piv_balance ha, PM_irred hd ha he hh hh1 hae⟩

end params

end OM32

-- ===== part BaseGap =====
open scoped BigOperators

namespace OM32

open OMA.S_arxiv_2609_27836

/-- Variance is at most the second moment about any point. -/
lemma variance_le_moment {α : Type*} [Fintype α] (p f : α → ℝ) (hp1 : ∑ i, p i = 1) (c : ℝ) :
    variance p f ≤ ∑ i, p i * (f i - c) ^ 2 := by
  unfold variance
  set μ := ∑ i, p i * f i with hμ
  have hexp : ∀ i, p i * (f i - c) ^ 2 =
      p i * (f i - μ) ^ 2 + 2 * (μ - c) * (p i * f i) - 2 * (μ - c) * μ * p i + (μ - c) ^ 2 * p i := by
    intro i; ring
  have : ∑ i, p i * (f i - c) ^ 2 = ∑ i, p i * (f i - μ) ^ 2 + (μ - c) ^ 2 := by
    rw [Finset.sum_congr rfl (fun i _ => hexp i)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp1, ← hμ]
    ring
  rw [this]; nlinarith [sq_nonneg (μ - c)]

section params

variable {d : ℕ} {a e h : ℝ}

lemma piv_succ (ha : 0 < a) (i j : Fin (d + 1)) (hi : 1 ≤ i.val) (hj : j.val = i.val + 1) :
    piv d a e h j = piv d a e h i * e / a := by
  unfold piv
  obtain ⟨k, hk⟩ : ∃ k, i.val = k + 1 := ⟨i.val - 1, by omega⟩
  have hj' : j.val = k + 2 := by omega
  rw [hj', hk, nu_succ_succ ha]; ring

lemma amgm_w {w p q δ x y : ℝ} (hp : 0 < p) (hδ : 0 < δ) (hw : w ^ 2 ≤ δ ^ 2 * (p * q)) :
    w * (x * y) ≤ δ / 2 * (p * x ^ 2 + q * y ^ 2) := by
  have h1 : 0 ≤ δ * p * (δ * (p * x ^ 2 + q * y ^ 2) - 2 * (w * (x * y))) := by
    nlinarith [sq_nonneg (δ * p * x - w * y), mul_nonneg (sub_nonneg.mpr hw) (sq_nonneg y)]
  have h2 : 0 ≤ δ * (p * x ^ 2 + q * y ^ 2) - 2 * (w * (x * y)) := by
    by_contra hc; push_neg at hc
    have := mul_neg_of_pos_of_neg (mul_pos hδ hp) hc; linarith
  linarith

/-- The pairwise estimate behind the base-gap bound. -/
lemma pair_bound (hd : 1 ≤ d) (ha : 0 < a) (ha1 : a ≤ 1) (he : 0 < e) (hh : 0 < h)
    (hh1 : h ≤ 1) (hae : a + e ≤ 1)
    (δ : ℝ) (hδ : 0 < δ) (heδ : e = δ ^ 2) (g : Fin (d + 1) → ℝ) (hg0 : g 0 = 0)
    (i j : Fin (d + 1)) :
    piv d a e h i * PM d a e h i j * (g i * g j) ≤
      (if i = j then (1 - a) * (piv d a e h i * g i ^ 2) else 0) +
        δ / 2 * (piv d a e h i * g i ^ 2 + piv d a e h j * g j ^ 2) := by
  have hpi : ∀ k, 0 < piv d a e h k := piv_pos ha he hh
  have hnn : 0 ≤ δ / 2 * (piv d a e h i * g i ^ 2 + piv d a e h j * g j ^ 2) := by
    have := hpi i; have := hpi j; positivity
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    by_cases hi0 : i = 0
    · subst hi0; rw [hg0] at hnn ⊢; nlinarith [hnn]
    · have hiv : 1 ≤ i.val := Nat.pos_of_ne_zero (fun h0 => hi0 (Fin.ext h0))
      have hP : PM d a e h i i ≤ 1 - a := by
        show Pn d a e h i i ≤ 1 - a
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp i.isLt) with hlt | heq
        · rw [Pn_diag_lt hiv hlt]; linarith
        · rw [heq, Pn_diag_d hd]
      have : piv d a e h i * PM d a e h i i * (g i * g i) ≤ (1 - a) * (piv d a e h i * g i ^ 2) := by
        have := hpi i
        have hsq : 0 ≤ g i * g i := mul_self_nonneg _
        calc piv d a e h i * PM d a e h i i * (g i * g i)
            ≤ piv d a e h i * (1 - a) * (g i * g i) := by gcongr
          _ = (1 - a) * (piv d a e h i * g i ^ 2) := by ring
      linarith
  · rw [if_neg hij, zero_add]
    by_cases hz : i = 0 ∨ j = 0
    · rcases hz with hz | hz <;> (subst hz; rw [hg0] at hnn ⊢; nlinarith [hnn])
    push_neg at hz
    have hiv : 1 ≤ i.val := Nat.pos_of_ne_zero (fun h0 => hz.1 (Fin.ext h0))
    have hjv : 1 ≤ j.val := Nat.pos_of_ne_zero (fun h0 => hz.2 (Fin.ext h0))
    have hpii := hpi i
    have hpij := hpi j
    have key : (piv d a e h i * PM d a e h i j) ^ 2 ≤ δ ^ 2 * (piv d a e h i * piv d a e h j) := by
      by_cases hup : j.val = i.val + 1
      · have hid : i.val < d := by omega
        have hP : PM d a e h i j = e := by
          show Pn d a e h i j = e; rw [hup, Pn_up hiv hid]
        rw [hP, piv_succ ha i j hiv hup, ← heδ]
        have hrw : e * (piv d a e h i * (piv d a e h i * e / a)) = (piv d a e h i * e) ^ 2 / a := by
          field_simp
        rw [hrw, le_div_iff₀ ha]
        nlinarith [sq_nonneg (piv d a e h i * e)]
      · by_cases hdn : i.val = j.val + 1
        · have hP : PM d a e h i j = a := by
            show Pn d a e h i j = a; rw [hdn, Pn_down]
          rw [hP, piv_succ ha j i hjv hdn, ← heδ]
          have hrw1 : piv d a e h j * e / a * a = piv d a e h j * e := by field_simp
          have hrw2 : e * (piv d a e h j * e / a * piv d a e h j) = (piv d a e h j * e) ^ 2 / a := by
            field_simp
          rw [hrw1, hrw2, le_div_iff₀ ha]
          nlinarith [sq_nonneg (piv d a e h j * e)]
        · have hP : PM d a e h i j = 0 := by
            show Pn d a e h i j = 0
            exact Pn_far hiv (by omega) (by intro h'; exact hij (Fin.ext h'.symm)) hup
          rw [hP, mul_zero, zero_pow two_ne_zero]; have := mul_pos hpii hpij; positivity
    exact amgm_w hpii hδ key

lemma pair_sum (hd : 1 ≤ d) (ha : 0 < a) (ha1 : a ≤ 1) (he : 0 < e) (hh : 0 < h)
    (hh1 : h ≤ 1) (hae : a + e ≤ 1)
    (δ : ℝ) (hδ : 0 < δ) (heδ : e = δ ^ 2) (g : Fin (d + 1) → ℝ) (hg0 : g 0 = 0) :
    ∑ i, ∑ j, piv d a e h i * PM d a e h i j * (g i * g j) ≤
      (1 - a + (d + 1) * δ) * ∑ i, piv d a e h i * g i ^ 2 := by
  set A : Fin (d + 1) → ℝ := fun i => piv d a e h i * g i ^ 2 with hA
  have h2 : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), δ / 2 * (A i + A j) = (d + 1) * δ * ∑ i, A i := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    push_cast; ring
  calc ∑ i, ∑ j, piv d a e h i * PM d a e h i j * (g i * g j)
      ≤ ∑ i, ∑ j, ((if i = j then (1 - a) * A i else 0) + δ / 2 * (A i + A j)) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
          pair_bound hd ha ha1 he hh hh1 hae δ hδ heδ g hg0 i j))
    _ = (1 - a + (d + 1) * δ) * ∑ i, A i := by
        rw [Finset.sum_congr rfl (fun i _ => Finset.sum_add_distrib), Finset.sum_add_distrib, h2]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.mul_sum]
        ring

lemma dirichlet_eq (hd : 1 ≤ d) (ha : 0 < a) (he : 0 < e) (hh : 0 < h) (hh1 : h ≤ 1)
    (hae : a + e ≤ 1) (g : Fin (d + 1) → ℝ) :
    ∑ i, ∑ j, piv d a e h i * PM d a e h i j * (g i - g j) ^ 2 =
      2 * ∑ i, piv d a e h i * g i ^ 2 -
        2 * ∑ i, ∑ j, piv d a e h i * PM d a e h i j * (g i * g j) := by
  have hrow := PM_row_sum (a := a) (e := e) (h := h) hd
  have hbal := piv_balance (d := d) (e := e) (h := h) ha
  have e1 : ∑ i, ∑ j, piv d a e h i * PM d a e h i j * g i ^ 2 = ∑ i, piv d a e h i * g i ^ 2 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_mul, ← Finset.mul_sum, hrow i, mul_one]
  have e2 : ∑ i, ∑ j, piv d a e h i * PM d a e h i j * g j ^ 2 = ∑ i, piv d a e h i * g i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_congr rfl (fun i _ => by rw [hbal i j])]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hrow j, mul_one]
  have hexp : ∀ i j, piv d a e h i * PM d a e h i j * (g i - g j) ^ 2 =
      piv d a e h i * PM d a e h i j * g i ^ 2 + piv d a e h i * PM d a e h i j * g j ^ 2 -
        2 * (piv d a e h i * PM d a e h i j * (g i * g j)) := by intro i j; ring
  simp only [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, e1, e2]
  ring

theorem baseGap_ge (hd : 1 ≤ d) (ha : 0 < a) (ha1 : a ≤ 1) (he : 0 < e) (hh : 0 < h)
    (hh1 : h ≤ 1) (hae : a + e ≤ 1)
    (δ : ℝ) (hδ : 0 < δ) (heδ : e = δ ^ 2) (hγ : 0 ≤ a - (d + 1) * δ) :
    a - (d + 1) * δ ≤ baseGap (PM d a e h) (piv d a e h) := by
  unfold baseGap
  have hpi : ∀ k, 0 < piv d a e h k := piv_pos ha he hh
  have hsum : ∑ i, piv d a e h i = 1 := piv_sum ha he hh
  apply le_csInf
  · -- nonempty: indicator of the root
    set f : Fin (d + 1) → ℝ := fun i => if i = 0 then 1 else 0 with hf
    have hV : 0 < variance (piv d a e h) f := by
      unfold variance
      have hmean : ∑ i, piv d a e h i * f i = piv d a e h 0 := by
        simp [hf]
      simp only [hmean]
      have h1 : (1 : Fin (d + 1)) ≠ 0 := by
        intro h'; have := congrArg Fin.val h'; simp at this; omega
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun i =>
        piv d a e h i * (f i - piv d a e h 0) ^ 2) (fun i _ => by
          have := hpi i; positivity) (Finset.mem_univ (1 : Fin (d + 1))))
      simp only [hf, if_neg h1, zero_sub, neg_sq]
      exact mul_pos (hpi 1) (pow_pos (hpi 0) 2)
    exact ⟨_, f, hV, rfl⟩
  · rintro b ⟨f, hV, rfl⟩
    rw [le_div_iff₀ (by linarith)]
    set g : Fin (d + 1) → ℝ := fun i => f i - f 0 with hg
    have hg0 : g 0 = 0 := by simp [hg]
    have hfg : ∀ i j, f i - f j = g i - g j := by intro i j; simp [hg]
    have hVle : variance (piv d a e h) f ≤ ∑ i, piv d a e h i * g i ^ 2 :=
      variance_le_moment _ _ hsum (f 0)
    simp only [hfg]
    rw [dirichlet_eq hd ha he hh hh1 hae g]
    have hps := pair_sum hd ha ha1 he hh hh1 hae δ hδ heδ g hg0
    have hS : 0 ≤ ∑ i, piv d a e h i * g i ^ 2 :=
      Finset.sum_nonneg (fun i _ => by have := hpi i; positivity)
    nlinarith

end params

end OM32

-- ===== part Paths =====
open scoped BigOperators

namespace OM32

open OMA.S_arxiv_2609_27836

/-! ## Paths as lists of levels -/

/-- Chain weight of a list, entered from the previous letter `p`. -/
def cw (P : ℕ → ℕ → ℝ) : ℕ → List ℕ → ℝ
  | _, [] => 1
  | p, x :: l => P p x * cw P x l

@[simp] lemma cw_nil (P : ℕ → ℕ → ℝ) (p : ℕ) : cw P p [] = 1 := rfl
@[simp] lemma cw_cons (P : ℕ → ℕ → ℝ) (p x : ℕ) (l : List ℕ) :
    cw P p (x :: l) = P p x * cw P x l := rfl

lemma cw_append (P : ℕ → ℕ → ℝ) : ∀ (p : ℕ) (l₁ l₂ : List ℕ),
    cw P p (l₁ ++ l₂) = cw P p l₁ * cw P (l₁.getLastD p) l₂
  | p, [], l₂ => by simp
  | p, x :: l, l₂ => by
    rw [List.cons_append, cw_cons, cw_cons, cw_append P x l l₂, List.getLastD_cons]; ring

lemma cw_replicate (P : ℕ → ℕ → ℝ) (p x : ℕ) : ∀ k : ℕ,
    cw P p (List.replicate (k + 1) x) = P p x * P x x ^ k
  | 0 => by simp
  | k + 1 => by
    rw [List.replicate_succ, cw_cons, cw_replicate P x x k]; ring

lemma cw_nonneg {P : ℕ → ℕ → ℝ} (hP : ∀ i j, 0 ≤ P i j) : ∀ (p : ℕ) (l : List ℕ), 0 ≤ cw P p l
  | p, [] => by simp
  | p, x :: l => by rw [cw_cons]; exact mul_nonneg (hP p x) (cw_nonneg hP x l)

lemma cw_le_one {P : ℕ → ℕ → ℝ} (hP : ∀ i j, 0 ≤ P i j) (hP1 : ∀ i j, P i j ≤ 1) :
    ∀ (p : ℕ) (l : List ℕ), cw P p l ≤ 1
  | p, [] => by simp
  | p, x :: l => by
    rw [cw_cons]
    exact mul_le_one₀ (hP1 p x) (cw_nonneg hP x l) (cw_le_one hP hP1 x l)

/-- Product along a path as a chain weight. -/
lemma prod_path_eq_cw (P : ℕ → ℕ → ℝ) : ∀ (n : ℕ) (v : Fin (n + 1) → ℕ),
    ∏ i : Fin n, P (v i.castSucc) (v i.succ) = cw P (v 0) (List.ofFn fun i : Fin n => v i.succ)
  | 0, v => by simp
  | n + 1, v => by
    rw [Fin.prod_univ_succ, List.ofFn_succ, cw_cons]
    have := prod_path_eq_cw P n (fun i => v i.succ)
    simp only [Fin.succ_castSucc, Fin.succ_zero_eq_one] at this
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one]
    rw [this]

/-! ## Lists of a given length over `{0,…,m-1}` -/

def Lst (m : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | ℓ + 1 => (Finset.range m ×ˢ Lst m ℓ).image (fun p => p.1 :: p.2)

lemma mem_Lst (m : ℕ) : ∀ (ℓ : ℕ) (l : List ℕ), l ∈ Lst m ℓ ↔ l.length = ℓ ∧ ∀ x ∈ l, x < m
  | 0, l => by
    simp only [Lst, Finset.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; simp
    · exact fun h => h.1
  | ℓ + 1, l => by
    simp only [Lst, Finset.mem_image, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨x, r⟩, ⟨hx, hr⟩, rfl⟩
      rw [mem_Lst m ℓ r] at hr
      refine ⟨by simp [hr.1], ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact hr.2 y hy
    · intro ⟨hl, hm⟩
      cases l with
      | nil => simp at hl
      | cons x r =>
        refine ⟨⟨x, r⟩, ⟨hm x (by simp), ?_⟩, rfl⟩
        rw [mem_Lst m ℓ r]
        exact ⟨by simpa using hl, fun y hy => hm y (by simp [hy])⟩

lemma sum_Lst_succ {β : Type*} [AddCommMonoid β] (m ℓ : ℕ) (G : List ℕ → β) :
    ∑ l ∈ Lst m (ℓ + 1), G l = ∑ x ∈ Finset.range m, ∑ r ∈ Lst m ℓ, G (x :: r) := by
  rw [Lst, Finset.sum_image, Finset.sum_product]
  rintro ⟨x, r⟩ _ ⟨y, t⟩ _ h
  simp only [List.cons.injEq] at h
  rw [h.1, h.2]

lemma sum_fun_eq_sum_Lst {β : Type*} [AddCommMonoid β] (m : ℕ) : ∀ (ℓ : ℕ) (G : List ℕ → β),
    ∑ w : Fin ℓ → Fin m, G (List.ofFn fun i => (w i : ℕ)) = ∑ l ∈ Lst m ℓ, G l
  | 0, G => by simp [Lst]
  | ℓ + 1, G => by
    rw [sum_Lst_succ, ← (Fin.consEquiv (fun _ : Fin (ℓ + 1) => Fin m)).sum_comp]
    simp only [Fin.consEquiv_apply, Fintype.sum_prod_type]
    rw [← Fin.sum_univ_eq_sum_range (fun x => ∑ r ∈ Lst m ℓ, G (x :: r))]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← sum_fun_eq_sum_Lst m ℓ (fun r => G ((x : ℕ) :: r))]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [List.ofFn_succ]
    simp [Fin.cons_zero, Fin.cons_succ]

lemma sum_cw_Lst {m : ℕ} {P : ℕ → ℕ → ℝ} (hrow : ∀ p < m, ∑ x ∈ Finset.range m, P p x = 1) :
    ∀ (ℓ : ℕ) (p : ℕ), p < m → ∑ l ∈ Lst m ℓ, cw P p l = 1
  | 0, p, _ => by simp [Lst]
  | ℓ + 1, p, hp => by
    rw [sum_Lst_succ]
    simp only [cw_cons, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun x hx => by
      rw [sum_cw_Lst hrow ℓ x (Finset.mem_range.mp hx), mul_one])]
    exact hrow p hp

/-! ## Weighted lists and reversal -/

/-- Unnormalized path weight of a list. -/
noncomputable def Wt (ν : ℕ → ℝ) (P : ℕ → ℕ → ℝ) : List ℕ → ℝ
  | [] => 0
  | x :: r => ν x * cw P x r

lemma Wt_append_single (ν : ℕ → ℝ) (P : ℕ → ℕ → ℝ) (x : ℕ) (r : List ℕ) (y : ℕ) :
    Wt ν P ((x :: r) ++ [y]) = Wt ν P (x :: r) * P ((x :: r).getLastD x) y := by
  simp only [List.cons_append, Wt, cw_append, cw_cons, cw_nil, mul_one]
  rw [List.getLastD_cons]
  ring

lemma Wt_reverse {ν : ℕ → ℝ} {P : ℕ → ℕ → ℝ} {d : ℕ}
    (hbal : ∀ i j, i ≤ d → j ≤ d → ν i * P i j = ν j * P j i) :
    ∀ (l : List ℕ), (∀ x ∈ l, x ≤ d) → Wt ν P l.reverse = Wt ν P l
  | [], _ => rfl
  | [x], _ => rfl
  | x :: y :: r, hl => by
    have ih := Wt_reverse hbal (y :: r) (fun z hz => hl z (List.mem_cons_of_mem _ hz))
    rw [List.reverse_cons]
    obtain ⟨z, t, hzt⟩ : ∃ z t, (y :: r).reverse = z :: t := by
      cases h : (y :: r).reverse with
      | nil => simp at h
      | cons z t => exact ⟨z, t, rfl⟩
    rw [hzt, Wt_append_single, ← hzt, ih]
    have hlast : ((y :: r).reverse).getLastD z = y := by
      rw [List.getLastD_eq_getLast?, List.getLast?_reverse]; simp
    rw [hlast]
    simp only [Wt, cw_cons]
    rw [show ν y * cw P y r * P y x = (ν y * P y x) * cw P y r by ring,
      ← hbal x y (hl x (by simp)) (hl y (by simp))]
    ring

lemma sum_Lst_reverse {β : Type*} [AddCommMonoid β] (m ℓ : ℕ) (G : List ℕ → β) :
    ∑ l ∈ Lst m ℓ, G l.reverse = ∑ l ∈ Lst m ℓ, G l := by
  refine Finset.sum_nbij' List.reverse List.reverse ?_ ?_ ?_ ?_ ?_
  · intro l hl
    rw [mem_Lst] at hl ⊢
    exact ⟨by simp [hl.1], fun x hx => hl.2 x (List.mem_reverse.mp hx)⟩
  · intro l hl
    rw [mem_Lst] at hl ⊢
    exact ⟨by simp [hl.1], fun x hx => hl.2 x (List.mem_reverse.mp hx)⟩
  · intro l _; simp
  · intro l _; simp
  · intro l _; rfl

/-! ## Occupation counts -/

lemma occupation_eq_count {m : ℕ} : ∀ {n : ℕ} (v : Fin n → Fin m) (j : Fin m),
    occupation v j = (List.ofFn fun i => (v i : ℕ)).count (j : ℕ)
  | 0, v, j => by simp [occupation]
  | n + 1, v, j => by
    have ih := occupation_eq_count (fun i : Fin n => v i.succ) j
    unfold occupation at ih ⊢
    rw [List.ofFn_succ, List.count_cons, ← ih]
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    by_cases h0 : v 0 = j
    · have h0' : (v 0 : ℕ) = (j : ℕ) := by rw [h0]
      simp [h0, h0', add_comm]
    · have h0' : ¬ ((v 0 : ℕ) = (j : ℕ)) := fun h => h0 (Fin.ext h)
      simp [h0, h0']

lemma toL_dropLast {m n : ℕ} (w : Fin (n + 1) → Fin m) :
    (List.ofFn fun i => (w i : ℕ)).dropLast = List.ofFn fun i : Fin n => (w i.castSucc : ℕ) := by
  rw [List.ofFn_succ', List.concat_eq_append, List.dropLast_concat]

lemma toL_tail {m n : ℕ} (w : Fin (n + 1) → Fin m) :
    (List.ofFn fun i => (w i : ℕ)).tail = List.ofFn fun i : Fin n => (w i.succ : ℕ) := by
  rw [List.ofFn_succ, List.tail_cons]

end OM32

-- ===== part ListLemmas =====
open scoped BigOperators

namespace OM32

/-! ## Combinatorics of level lists -/

/-- Number of entrances `0 → nonzero` along consecutive pairs. -/
def ent : List ℕ → ℕ
  | x :: y :: r => (if x = 0 ∧ y ≠ 0 then 1 else 0) + ent (y :: r)
  | _ => 0

/-- Number of up-steps `x → x+1` along consecutive pairs. -/
def ups : List ℕ → ℕ
  | x :: y :: r => (if y = x + 1 then 1 else 0) + ups (y :: r)
  | _ => 0

@[simp] lemma ent_nil : ent [] = 0 := rfl
@[simp] lemma ent_single (x : ℕ) : ent [x] = 0 := rfl
lemma ent_cons_cons (x y : ℕ) (r : List ℕ) :
    ent (x :: y :: r) = (if x = 0 ∧ y ≠ 0 then 1 else 0) + ent (y :: r) := rfl
@[simp] lemma ups_nil : ups [] = 0 := rfl
@[simp] lemma ups_single (x : ℕ) : ups [x] = 0 := rfl
lemma ups_cons_cons (x y : ℕ) (r : List ℕ) :
    ups (x :: y :: r) = (if y = x + 1 then 1 else 0) + ups (y :: r) := rfl

/-- With no entrance and a nonzero last letter, every letter is nonzero. -/
lemma all_ne_zero_of_ent_zero : ∀ (l : List ℕ), ent l = 0 → l.getLastD 0 ≠ 0 → ∀ x ∈ l, x ≠ 0
  | [], _, h, _, hx => by simp at hx
  | [x], _, h, y, hy => by simp at hy h; rw [hy]; exact h
  | x :: y :: r, he, hl, z, hz => by
    rw [ent_cons_cons] at he
    have he2 : ent (y :: r) = 0 := by omega
    have hl2 : (y :: r).getLastD 0 ≠ 0 := by
      rwa [List.getLastD_cons] at hl
    have ih := all_ne_zero_of_ent_zero (y :: r) he2 hl2
    rcases List.mem_cons.mp hz with rfl | hz
    · have hy : y ≠ 0 := ih y (by simp)
      by_contra hz0
      have : (if z = 0 ∧ y ≠ 0 then 1 else 0) = 1 := if_pos ⟨hz0, hy⟩
      omega
    · exact ih z hz

/-- A list starting with `0`, ending with a nonzero letter and with one entrance is `0^k ++ u`. -/
lemma single_run : ∀ (r : List ℕ), ent (0 :: r) = 1 → (0 :: r).getLastD 0 ≠ 0 →
    ∃ k u, 0 :: r = List.replicate (k + 1) 0 ++ u ∧ u ≠ [] ∧ ∀ y ∈ u, y ≠ 0
  | [], _, h => by simp at h
  | y :: r, he, hl => by
    rw [ent_cons_cons] at he
    by_cases hy : y = 0
    · subst hy
      rw [if_neg (by simp)] at he
      have hl2 : (0 :: r).getLastD 0 ≠ 0 := by rwa [List.getLastD_cons] at hl
      obtain ⟨k, u, hku, hu, hu0⟩ := single_run r (by omega) hl2
      refine ⟨k + 1, u, ?_, hu, hu0⟩
      rw [hku]; simp [List.replicate_succ]
    · rw [if_pos ⟨rfl, hy⟩] at he
      have hl2 : (y :: r).getLastD 0 ≠ 0 := by rwa [List.getLastD_cons] at hl
      exact ⟨0, y :: r, by simp, by simp, all_ne_zero_of_ent_zero (y :: r) (by omega) hl2⟩

/-- Leading block cancellation. -/
lemma replicate_append_inj {x : ℕ} : ∀ {k k' : ℕ} {s s' : List ℕ}, s.head? ≠ some x →
    s'.head? ≠ some x → List.replicate k x ++ s = List.replicate k' x ++ s' → k = k' ∧ s = s'
  | 0, 0, s, s', _, _, h => ⟨rfl, by simpa using h⟩
  | 0, k' + 1, s, s', hs, _, h => by
    exfalso; apply hs; rw [List.replicate_succ] at h; simp at h; rw [h]; simp
  | k + 1, 0, s, s', _, hs', h => by
    exfalso; apply hs'; rw [List.replicate_succ] at h; simp at h; rw [← h]; simp
  | k + 1, k' + 1, s, s', hs, hs', h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨h1, h2⟩ := replicate_append_inj hs hs' h
    exact ⟨by rw [h1], h2⟩

lemma count_replicate_append_of_ne {x i : ℕ} (hi : i ≠ x) (k : ℕ) (s : List ℕ) :
    (List.replicate k x ++ s).count i = s.count i := by
  rw [List.count_append, List.count_replicate]; simp [Ne.symm hi]

/-- Valid steps: each consecutive pair rises by at most one. -/
def stepOK : List ℕ → Prop
  | x :: y :: r => y ≤ x + 1 ∧ stepOK (y :: r)
  | _ => True

/-- Reaching level `t` from the head needs at least `t - head` up-steps. -/
lemma ups_ge_of_mem : ∀ (x : ℕ) (r : List ℕ), stepOK (x :: r) → ∀ t ∈ x :: r, t - x ≤ ups (x :: r)
  | x, [], _, t, ht => by simp at ht; subst ht; simp
  | x, y :: r, hs, t, ht => by
    rw [ups_cons_cons]
    have hs2 : stepOK (y :: r) := hs.2
    have hxy : y ≤ x + 1 := hs.1
    rcases List.mem_cons.mp ht with rfl | ht
    · omega
    · have := ups_ge_of_mem y r hs2 t ht
      split_ifs <;> omega

end OM32

-- ===== part Window =====
open scoped BigOperators

namespace OM32

open OMA.S_arxiv_2609_27836

/-- Standing parameter conditions for the birth–death kernel. -/
structure Prm (a e h : ℝ) : Prop where
  ha : 0 < a
  he : 0 < e
  hh : 0 < h
  hh1 : h ≤ 1
  hae : a + e ≤ 1

section window

variable {d : ℕ} {a e h : ℝ}

lemma Prm.ha1 (hp : Prm a e h) : a ≤ 1 := by linarith [hp.he, hp.hae]
lemma Prm.he1 (hp : Prm a e h) : e ≤ 1 := by linarith [hp.ha, hp.hae]
lemma Prm.P0 (hp : Prm a e h) (i j : ℕ) : 0 ≤ Pn d a e h i j :=
  Pn_nonneg hp.ha.le hp.he.le hp.hh.le hp.hh1 hp.hae i j
lemma Prm.P1 (hp : Prm a e h) (i j : ℕ) : Pn d a e h i j ≤ 1 :=
  Pn_le_one hp.ha.le hp.he.le hp.hh.le hp.hh1 hp.hae i j

/-! ## Paths as lists -/

/-- Normalized weight of a list of levels. -/
noncomputable def pw (d : ℕ) (a e h : ℝ) (l : List ℕ) : ℝ :=
  Wt (nu a e h) (Pn d a e h) l / Zs d a e h

lemma pathWeight_eq {n : ℕ} (w : Fin (n + 1) → Fin (d + 1)) :
    pathWeight (PM d a e h) (piv d a e h) w = pw d a e h (List.ofFn fun i => (w i : ℕ)) := by
  unfold pathWeight pw piv
  have := prod_path_eq_cw (Pn d a e h) n (fun i => (w i : ℕ))
  have h2 : ∏ i : Fin n, PM d a e h (w i.castSucc) (w i.succ) =
      ∏ i : Fin n, Pn d a e h (w i.castSucc) (w i.succ) := rfl
  rw [h2, this, List.ofFn_succ]
  simp only [Wt]
  ring

lemma Zs_ge_one (hp : Prm a e h) : 1 ≤ Zs d a e h := by
  unfold Zs
  have h0 : nu a e h ((0 : Fin (d + 1)) : ℕ) = 1 := by simp [nu]
  calc (1 : ℝ) = nu a e h ((0 : Fin (d + 1)) : ℕ) := h0.symm
    _ ≤ ∑ i : Fin (d + 1), nu a e h i :=
      Finset.single_le_sum (f := fun i : Fin (d + 1) => nu a e h i)
        (fun i _ => (nu_pos hp.ha hp.he hp.hh i).le) (Finset.mem_univ _)

lemma sum_Wt_Lst (hd : 1 ≤ d) (n : ℕ) :
    ∑ l ∈ Lst (d + 1) (n + 1), Wt (nu a e h) (Pn d a e h) l = Zs d a e h := by
  rw [sum_Lst_succ]
  simp only [Wt]
  rw [Finset.sum_congr rfl (fun x hx => by
    rw [← Finset.mul_sum, sum_cw_Lst (fun p hp => Pn_row_sum hd p (by omega)) n x
      (Finset.mem_range.mp hx), mul_one])]
  unfold Zs
  rw [Fin.sum_univ_eq_sum_range (fun i => nu a e h i)]

lemma sum_pw (hp : Prm a e h) (hd : 1 ≤ d) (n : ℕ) :
    ∑ l ∈ Lst (d + 1) (n + 1), pw d a e h l = 1 := by
  unfold pw
  rw [← Finset.sum_div, sum_Wt_Lst hd n]
  exact div_self (Zs_pos hp.ha hp.he hp.hh).ne'

lemma Wt_nonneg (hp : Prm a e h) (l : List ℕ) : 0 ≤ Wt (nu a e h) (Pn d a e h) l := by
  cases l with
  | nil => simp [Wt]
  | cons x r => exact mul_nonneg (nu_pos hp.ha hp.he hp.hh x).le (cw_nonneg hp.P0 x r)

lemma pw_nonneg (hp : Prm a e h) (l : List ℕ) : 0 ≤ pw d a e h l :=
  div_nonneg (Wt_nonneg hp l) (Zs_pos hp.ha hp.he hp.hh).le

lemma pw_le_Wt (hp : Prm a e h) (l : List ℕ) : pw d a e h l ≤ Wt (nu a e h) (Pn d a e h) l :=
  div_le_self (Wt_nonneg hp l) (Zs_ge_one hp)

lemma card_Lst (m : ℕ) : ∀ ℓ, (Lst m ℓ).card ≤ m ^ ℓ
  | 0 => by simp [Lst]
  | ℓ + 1 => by
    rw [Lst]
    calc ((Finset.range m ×ˢ Lst m ℓ).image (fun p => p.1 :: p.2)).card
        ≤ (Finset.range m ×ˢ Lst m ℓ).card := Finset.card_image_le
      _ = m * (Lst m ℓ).card := by rw [Finset.card_product, Finset.card_range]
      _ ≤ m * m ^ ℓ := Nat.mul_le_mul_left _ (card_Lst m ℓ)
      _ = m ^ (ℓ + 1) := by ring

/-! ## The test function -/

open Classical in
/-- Test function on lists of levels: product of `xs` over the letters, cut off outside the box. -/
noncomputable def fL (d N : ℕ) (xs : ℕ → ℝ) (l : List ℕ) : ℝ :=
  if (∀ i ∈ Finset.Icc 1 d, l.count i ≤ N) ∧ d ∈ l then (l.map xs).prod else 0

/-- The same test function on occupation counts. -/
noncomputable def fC (d N : ℕ) (xs : ℕ → ℝ) (k : Counts (d + 1)) : ℝ :=
  if (∀ i : Fin (d + 1), 1 ≤ (i : ℕ) → k i ≤ N) ∧ 1 ≤ k (Fin.last d) then
    ∏ i : Fin (d + 1), xs i ^ k i else 0

/-- Box bound for the test function. -/
noncomputable def Xb (d N : ℕ) (xs : ℕ → ℝ) : ℝ := ∏ i ∈ Finset.range (d + 1), xs i ^ N

lemma prod_map_eq_prod_range (xs : ℕ → ℝ) (l : List ℕ) (hl : ∀ x ∈ l, x ≤ d) :
    (l.map xs).prod = ∏ i ∈ Finset.range (d + 1), xs i ^ l.count i := by
  rw [Finset.prod_list_map_count]
  apply Finset.prod_subset
  · intro x hx
    rw [List.mem_toFinset] at hx
    rw [Finset.mem_range]
    have := hl x hx
    omega
  · intro x _ hx
    rw [List.mem_toFinset] at hx
    rw [List.count_eq_zero.mpr hx, pow_zero]

lemma fC_count (N : ℕ) (xs : ℕ → ℝ) (l : List ℕ) (hl : ∀ x ∈ l, x ≤ d) :
    fC d N xs (fun j => l.count (j : ℕ)) = fL d N xs l := by
  have hc : ((∀ i : Fin (d + 1), 1 ≤ (i : ℕ) → l.count (i : ℕ) ≤ N) ∧
      1 ≤ l.count ((Fin.last d : Fin (d + 1)) : ℕ)) ↔
      ((∀ i ∈ Finset.Icc 1 d, l.count i ≤ N) ∧ d ∈ l) := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [Finset.mem_Icc] at hi
        exact h1 ⟨i, by omega⟩ hi.1
      · rw [Fin.val_last] at h2
        exact List.count_pos_iff.mp h2
    · rintro ⟨h1, h2⟩
      refine ⟨fun i hi => h1 i (Finset.mem_Icc.mpr ⟨hi, by omega⟩), ?_⟩
      rw [Fin.val_last]
      exact List.count_pos_iff.mpr h2
  unfold fC fL
  by_cases H : (∀ i ∈ Finset.Icc 1 d, l.count i ≤ N) ∧ d ∈ l
  · rw [if_pos (hc.mpr H), if_pos H, prod_map_eq_prod_range xs l hl,
      ← Fin.prod_univ_eq_prod_range (fun i => xs i ^ l.count i)]
  · rw [if_neg (fun h' => H (hc.mp h')), if_neg H]

lemma toL_le {k : ℕ} (v : Fin k → Fin (d + 1)) : ∀ x ∈ List.ofFn (fun i => (v i : ℕ)), x ≤ d := by
  intro x hx
  rw [List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  exact Nat.lt_succ_iff.mp (v i).isLt

lemma F_window {k : ℕ} (N : ℕ) (xs : ℕ → ℝ) (v : Fin k → Fin (d + 1)) :
    fC d N xs (occupation v) = fL d N xs (List.ofFn fun i => (v i : ℕ)) := by
  rw [← fC_count N xs _ (toL_le v)]
  congr 1
  funext j
  exact occupation_eq_count v j

lemma F0_window {n : ℕ} (N : ℕ) (xs : ℕ → ℝ) (w : Fin (n + 1) → Fin (d + 1)) :
    fC d N xs (occupation fun i : Fin n => w i.castSucc) =
      fL d N xs (List.ofFn fun i => (w i : ℕ)).dropLast := by
  rw [F_window, toL_dropLast]

lemma F1_window {n : ℕ} (N : ℕ) (xs : ℕ → ℝ) (w : Fin (n + 1) → Fin (d + 1)) :
    fC d N xs (occupation fun i : Fin n => w i.succ) =
      fL d N xs (List.ofFn fun i => (w i : ℕ)).tail := by
  rw [F_window, toL_tail]

/-- Variance of `F` under weights `p` over a finite set of lists. -/
noncomputable def lvar (S : Finset (List ℕ)) (p F : List ℕ → ℝ) : ℝ :=
  ∑ l ∈ S, p l * (F l - ∑ l' ∈ S, p l' * F l') ^ 2

lemma wvar_eq (n N : ℕ) (xs : ℕ → ℝ) :
    windowVariance n (PM d a e h) (piv d a e h) (fC d N xs) =
      lvar (Lst (d + 1) (n + 1)) (pw d a e h) (fun l => fL d N xs l.dropLast) := by
  unfold windowVariance variance lvar
  simp only [pathWeight_eq, F0_window]
  rw [sum_fun_eq_sum_Lst (d + 1) (n + 1) (fun l => pw d a e h l * fL d N xs l.dropLast)]
  exact sum_fun_eq_sum_Lst (d + 1) (n + 1) (fun l => pw d a e h l * (fL d N xs l.dropLast -
    ∑ l' ∈ Lst (d + 1) (n + 1), pw d a e h l' * fL d N xs l'.dropLast) ^ 2)

lemma wen_eq (n N : ℕ) (xs : ℕ → ℝ) :
    windowEnergy n (PM d a e h) (piv d a e h) (fC d N xs) =
      (∑ l ∈ Lst (d + 1) (n + 1),
        pw d a e h l * (fL d N xs l.dropLast - fL d N xs l.tail) ^ 2) / 2 := by
  unfold windowEnergy
  simp only [pathWeight_eq, F0_window, F1_window]
  rw [sum_fun_eq_sum_Lst (d + 1) (n + 1)
    (fun l => pw d a e h l * (fL d N xs l.dropLast - fL d N xs l.tail) ^ 2)]

lemma lvar_eq {S : Finset (List ℕ)} {p F : List ℕ → ℝ} (hp : ∑ l ∈ S, p l = 1) :
    lvar S p F = ∑ l ∈ S, p l * F l ^ 2 - (∑ l ∈ S, p l * F l) ^ 2 := by
  unfold lvar
  set μ := ∑ l ∈ S, p l * F l
  have : ∀ l ∈ S, p l * (F l - μ) ^ 2 = p l * F l ^ 2 - 2 * μ * (p l * F l) + μ ^ 2 * p l :=
    fun l _ => by ring
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hp]
  ring

end window

end OM32

-- ===== part Crude =====
open scoped BigOperators

namespace OM32

open OMA.S_arxiv_2609_27836

/-! ## Head/last bookkeeping and invariance of the test function -/

section lists

lemma eq_dropLast_append {l : List ℕ} (hl : l ≠ []) : l = l.dropLast ++ [l.getLastD 0] := by
  obtain ⟨r, z, rfl⟩ : ∃ r z, l = r ++ [z] := by
    rcases List.eq_nil_or_concat l with h | ⟨r, z, h⟩
    · exact absurd h hl
    · exact ⟨r, z, by simpa using h⟩
  simp

lemma eq_cons_tail {l : List ℕ} (hl : l ≠ []) : l = l.headD 0 :: l.tail := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x r => rfl

lemma count_dropLast_of_ne {l : List ℕ} (hl : l ≠ []) {i : ℕ} (hi : l.getLastD 0 ≠ i) :
    l.count i = l.dropLast.count i := by
  conv_lhs => rw [eq_dropLast_append hl]
  have hi' : ¬ (l.getLast?.getD 0 = i) := by simpa using hi
  simp [hi']

lemma count_tail_of_ne {l : List ℕ} (hl : l ≠ []) {i : ℕ} (hi : l.headD 0 ≠ i) :
    l.count i = l.tail.count i := by
  conv_lhs => rw [eq_cons_tail hl]
  have hi' : ¬ (l.head?.getD 0 = i) := by simpa using hi
  simp [hi']

lemma prod_dropLast (xs : ℕ → ℝ) {l : List ℕ} (hl : l ≠ []) :
    (l.map xs).prod = (l.dropLast.map xs).prod * xs (l.getLastD 0) := by
  conv_lhs => rw [eq_dropLast_append hl]
  rw [List.map_append, List.prod_append]
  simp

lemma prod_tail (xs : ℕ → ℝ) {l : List ℕ} (hl : l ≠ []) :
    (l.map xs).prod = xs (l.headD 0) * (l.tail.map xs).prod := by
  conv_lhs => rw [eq_cons_tail hl]
  rw [List.map_cons, List.prod_cons]

lemma headD_reverse (l : List ℕ) : l.reverse.headD 0 = l.getLastD 0 := by simp

lemma getLastD_reverse (l : List ℕ) : l.reverse.getLastD 0 = l.headD 0 := by simp

lemma getLastD_rep_zero (k : ℕ) : (List.replicate k 0).getLastD 0 = 0 := by
  cases k with
  | zero => rfl
  | succ k => simp [List.getLast?_replicate]

end lists

section fLprops

variable {d N : ℕ} {xs : ℕ → ℝ}

lemma fL_congr (hd : 1 ≤ d) {l l' : List ℕ} (hc : ∀ i, 1 ≤ i → l.count i = l'.count i)
    (hpr : (l.map xs).prod = (l'.map xs).prod) : fL d N xs l = fL d N xs l' := by
  have h1 : (∀ i ∈ Finset.Icc 1 d, l.count i ≤ N) ↔ (∀ i ∈ Finset.Icc 1 d, l'.count i ≤ N) := by
    refine forall₂_congr (fun i hi => ?_)
    rw [hc i (Finset.mem_Icc.mp hi).1]
  have h2 : d ∈ l ↔ d ∈ l' := by
    rw [← List.count_pos_iff, ← List.count_pos_iff, hc d hd]
  unfold fL
  rw [hpr]
  by_cases H : (∀ i ∈ Finset.Icc 1 d, l.count i ≤ N) ∧ d ∈ l
  · rw [if_pos H, if_pos (by rwa [← h1, ← h2])]
  · rw [if_neg H, if_neg (by rwa [← h1, ← h2])]

lemma fL_dropLast_of_last_zero (hd : 1 ≤ d) (hxs0 : xs 0 = 1) {l : List ℕ} (hl : l ≠ [])
    (h0 : l.getLastD 0 = 0) : fL d N xs l.dropLast = fL d N xs l := by
  apply fL_congr hd
  · intro i hi
    exact (count_dropLast_of_ne hl (by omega)).symm
  · rw [prod_dropLast xs hl, h0, hxs0, mul_one]

lemma fL_tail_of_head_zero (hd : 1 ≤ d) (hxs0 : xs 0 = 1) {l : List ℕ} (hl : l ≠ [])
    (h0 : l.headD 0 = 0) : fL d N xs l.tail = fL d N xs l := by
  apply fL_congr hd
  · intro i hi
    exact (count_tail_of_ne hl (by omega)).symm
  · rw [prod_tail xs hl, h0, hxs0, one_mul]

lemma fL_reverse (hd : 1 ≤ d) (l : List ℕ) : fL d N xs l.reverse = fL d N xs l := by
  apply fL_congr hd
  · intro i _; exact List.count_reverse
  · rw [List.map_reverse, List.prod_reverse]

lemma fL_rep_append (hd : 1 ≤ d) (hxs0 : xs 0 = 1) (k : ℕ) (l : List ℕ) :
    fL d N xs (List.replicate k 0 ++ l) = fL d N xs l := by
  apply fL_congr hd
  · intro i hi
    exact count_replicate_append_of_ne (by omega) k l
  · rw [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate, hxs0,
      one_pow, one_mul]

lemma fL_append_rep (hd : 1 ≤ d) (hxs0 : xs 0 = 1) (k : ℕ) (l : List ℕ) :
    fL d N xs (l ++ List.replicate k 0) = fL d N xs l := by
  rw [← fL_reverse hd, List.reverse_append, List.reverse_replicate, fL_rep_append hd hxs0,
    fL_reverse hd]

lemma fL_zero_of_not_mem {l : List ℕ} (hl : d ∉ l) : fL d N xs l = 0 := by
  unfold fL
  rw [if_neg (fun h => hl h.2)]

lemma fL_nonneg (hxs : ∀ i, 1 ≤ xs i) (l : List ℕ) : 0 ≤ fL d N xs l := by
  unfold fL
  split_ifs
  · apply List.prod_nonneg
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨x, _, rfl⟩ := hy
    linarith [hxs x]
  · exact le_refl 0

lemma Xb_nonneg (hxs : ∀ i, 1 ≤ xs i) : 0 ≤ Xb d N xs :=
  Finset.prod_nonneg (fun i _ => pow_nonneg (by linarith [hxs i]) N)

lemma fL_le (hxs0 : xs 0 = 1) (hxs : ∀ i, 1 ≤ xs i) {l : List ℕ} (hl : ∀ x ∈ l, x ≤ d) :
    fL d N xs l ≤ Xb d N xs := by
  unfold fL
  split_ifs with H
  · rw [prod_map_eq_prod_range xs l hl]
    unfold Xb
    apply Finset.prod_le_prod
    · intro i _; exact pow_nonneg (by linarith [hxs i]) _
    · intro i hi
      rw [Finset.mem_range] at hi
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [hxs0, one_pow, one_pow]
      · exact pow_le_pow_right₀ (hxs i) (H.1 i (Finset.mem_Icc.mpr ⟨hi0, by omega⟩))
  · exact Xb_nonneg hxs

lemma sq_sub_le_Xb (hxs0 : xs 0 = 1) (hxs : ∀ i, 1 ≤ xs i) {l l' : List ℕ} (hl : ∀ x ∈ l, x ≤ d)
    (hl' : ∀ x ∈ l', x ≤ d) : (fL d N xs l - fL d N xs l') ^ 2 ≤ Xb d N xs ^ 2 := by
  have h1 := fL_nonneg (d := d) (N := N) hxs l
  have h2 := fL_nonneg (d := d) (N := N) hxs l'
  have h3 := fL_le (N := N) hxs0 hxs hl
  have h4 := fL_le (N := N) hxs0 hxs hl'
  exact sq_le_sq' (by linarith) (by linarith)

/-- Too many rare letters force a count beyond the box. -/
lemma fL_zero_of_long {l : List ℕ} (hl : ∀ x ∈ l, 1 ≤ x ∧ x ≤ d) (hlen : d * N < l.length) :
    fL d N xs l = 0 := by
  unfold fL
  rw [if_neg]
  rintro ⟨hc, _⟩
  have hsum : l.length = ∑ i ∈ Finset.Icc 1 d, l.count i := by
    rw [← List.sum_toFinset_count_eq_length]
    apply Finset.sum_subset
    · intro x hx
      rw [List.mem_toFinset] at hx
      exact Finset.mem_Icc.mpr (hl x hx)
    · intro x _ hx
      rw [List.mem_toFinset] at hx
      exact List.count_eq_zero.mpr hx
  have : ∑ i ∈ Finset.Icc 1 d, l.count i ≤ ∑ _i ∈ Finset.Icc 1 d, N := Finset.sum_le_sum hc
  rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul] at this
  have : d + 1 - 1 = d := by omega
  nlinarith

end fLprops

/-! ## Crude bounds on chain weights -/

section crude

variable {d : ℕ} {a e h : ℝ}

/-- Valid steps of the birth–death chain. -/
def vstep : List ℕ → Prop
  | x :: y :: r => (y ≤ x + 1 ∧ x ≤ y + 1) ∧ vstep (y :: r)
  | _ => True

lemma Pn_zero_le (hp : Prm a e h) {y : ℕ} (hy : y ≠ 0) : Pn d a e h 0 y ≤ h := by
  rcases Nat.lt_or_ge y 2 with h2 | h2
  · have : y = 1 := by omega
    rw [this, Pn_zero_one]
  · rw [Pn_zero_ge2 h2]; exact hp.hh.le

lemma Pn_eq_zero_of_jump {x y : ℕ} (hxy : ¬ (y ≤ x + 1 ∧ x ≤ y + 1)) : Pn d a e h x y = 0 := by
  unfold Pn
  split_ifs <;> first | rfl | (exfalso; omega)

lemma cw_eq_zero_of_not_vstep : ∀ (p : ℕ) (u : List ℕ), ¬ vstep (p :: u) →
    cw (Pn d a e h) p u = 0
  | p, [], hv => absurd trivial hv
  | p, y :: r, hv => by
    rw [cw_cons]
    by_cases h1 : y ≤ p + 1 ∧ p ≤ y + 1
    · have : ¬ vstep (y :: r) := fun h' => hv ⟨h1, h'⟩
      rw [cw_eq_zero_of_not_vstep y r this, mul_zero]
    · rw [Pn_eq_zero_of_jump h1, zero_mul]

lemma cw_le_ent (hp : Prm a e h) : ∀ (p : ℕ) (r : List ℕ), cw (Pn d a e h) p r ≤ h ^ ent (p :: r)
  | p, [] => by simp
  | p, y :: r => by
    rw [cw_cons, ent_cons_cons]
    have ih := cw_le_ent hp y r
    have hc := cw_nonneg (hp.P0 (d := d)) y r
    split_ifs with hpy
    · obtain ⟨rfl, hy⟩ := hpy
      calc Pn d a e h 0 y * cw (Pn d a e h) y r ≤ h * h ^ ent (y :: r) :=
            mul_le_mul (Pn_zero_le hp hy) ih hc hp.hh.le
        _ = h ^ (1 + ent (y :: r)) := by ring
    · calc Pn d a e h p y * cw (Pn d a e h) y r ≤ 1 * h ^ ent (y :: r) :=
            mul_le_mul (hp.P1 p y) ih hc zero_le_one
        _ = h ^ (0 + ent (y :: r)) := by ring

lemma cw_le_ups (hp : Prm a e h) : ∀ (p : ℕ) (r : List ℕ), 1 ≤ p → (∀ y ∈ r, 1 ≤ y) →
    cw (Pn d a e h) p r ≤ e ^ ups (p :: r)
  | p, [], _, _ => by simp
  | p, y :: r, hp1, hr => by
    rw [cw_cons, ups_cons_cons]
    have hy : 1 ≤ y := hr y (by simp)
    have ih := cw_le_ups hp y r hy (fun z hz => hr z (by simp [hz]))
    have hc := cw_nonneg (hp.P0 (d := d)) y r
    split_ifs with hpy
    · have hP : Pn d a e h p y ≤ e := by
        subst hpy
        rcases Nat.lt_or_ge p d with hpd | hpd
        · rw [Pn_up hp1 hpd]
        · rw [Pn_up_d hpd hp1]; exact hp.he.le
      calc Pn d a e h p y * cw (Pn d a e h) y r ≤ e * e ^ ups (y :: r) :=
            mul_le_mul hP ih hc hp.he.le
        _ = e ^ (1 + ups (y :: r)) := by ring
    · calc Pn d a e h p y * cw (Pn d a e h) y r ≤ 1 * e ^ ups (y :: r) :=
            mul_le_mul (hp.P1 p y) ih hc zero_le_one
        _ = e ^ (0 + ups (y :: r)) := by ring

lemma cw_zero_le_h (hp : Prm a e h) : ∀ (r : List ℕ), (∃ y ∈ r, y ≠ 0) →
    cw (Pn d a e h) 0 r ≤ h
  | [], ⟨y, hy, _⟩ => by simp at hy
  | y :: r, hex => by
    rw [cw_cons]
    have hc := cw_nonneg (hp.P0 (d := d)) y r
    by_cases hy : y = 0
    · subst hy
      have : ∃ z ∈ r, z ≠ 0 := by
        obtain ⟨z, hz, hz0⟩ := hex
        rcases List.mem_cons.mp hz with rfl | hz
        · exact absurd rfl hz0
        · exact ⟨z, hz, hz0⟩
      calc Pn d a e h 0 0 * cw (Pn d a e h) 0 r ≤ 1 * h :=
            mul_le_mul (hp.P1 0 0) (cw_zero_le_h hp r this) hc zero_le_one
        _ = h := one_mul h
    · calc Pn d a e h 0 y * cw (Pn d a e h) y r ≤ h * 1 :=
            mul_le_mul (Pn_zero_le hp hy) (cw_le_one hp.P0 hp.P1 y r) hc hp.hh.le
        _ = h := mul_one h

lemma nu_le (hp : Prm a e h) {x : ℕ} (hx1 : 1 ≤ x) (hx : x ≤ d) : nu a e h x ≤ h / a ^ d := by
  obtain ⟨k, rfl⟩ : ∃ k, x = k + 1 := ⟨x - 1, by omega⟩
  simp only [nu]
  have hak : 0 < a ^ (k + 1) := pow_pos hp.ha _
  calc h * e ^ k / a ^ (k + 1) ≤ h / a ^ (k + 1) := by
        apply div_le_div_of_nonneg_right _ hak.le
        calc h * e ^ k ≤ h * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ hp.he.le hp.he1) hp.hh.le
          _ = h := mul_one h
    _ ≤ h / a ^ d := by
        apply div_le_div_of_nonneg_left hp.hh.le (pow_pos hp.ha _)
        exact pow_le_pow_of_le_one hp.ha.le hp.ha1 (by omega)

lemma h_le_div (hp : Prm a e h) : h ≤ h / a ^ d :=
  le_div_self hp.hh.le (pow_pos hp.ha _) (pow_le_one₀ hp.ha.le hp.ha1)

/-- A list visiting a rare level has weight at most `h / a^d`. -/
lemma Wt_le_rare (hp : Prm a e h) {l : List ℕ} (hl : ∀ x ∈ l, x ≤ d) (hne : ∃ y ∈ l, y ≠ 0) :
    Wt (nu a e h) (Pn d a e h) l ≤ h / a ^ d := by
  cases l with
  | nil => obtain ⟨y, hy, _⟩ := hne; simp at hy
  | cons x r =>
    simp only [Wt]
    have hc := cw_nonneg (hp.P0 (d := d)) x r
    by_cases hx : x = 0
    · subst hx
      have : ∃ z ∈ r, z ≠ 0 := by
        obtain ⟨z, hz, hz0⟩ := hne
        rcases List.mem_cons.mp hz with rfl | hz
        · exact absurd rfl hz0
        · exact ⟨z, hz, hz0⟩
      calc nu a e h 0 * cw (Pn d a e h) 0 r = cw (Pn d a e h) 0 r := by simp [nu]
        _ ≤ h := cw_zero_le_h hp r this
        _ ≤ h / a ^ d := h_le_div hp
    · calc nu a e h x * cw (Pn d a e h) x r ≤ h / a ^ d * 1 :=
            mul_le_mul (nu_le hp (by omega) (hl x (by simp))) (cw_le_one hp.P0 hp.P1 x r) hc
              (div_nonneg hp.hh.le (pow_pos hp.ha _).le)
        _ = h / a ^ d := mul_one _

lemma one_le_ent : ∀ (l : List ℕ), 0 ∈ l → l.getLastD 0 ≠ 0 → 1 ≤ ent l
  | [], h0, _ => by simp at h0
  | [x], h0, hl => by simp at h0 hl; omega
  | x :: y :: r, h0, hl => by
    rw [ent_cons_cons]
    have hl' : (y :: r).getLastD 0 ≠ 0 := by
      intro h'; apply hl; simpa using h'
    by_cases hx : x = 0 ∧ y ≠ 0
    · rw [if_pos hx]; omega
    · rw [if_neg hx]
      have : 0 ∈ y :: r := by
        rcases List.mem_cons.mp h0 with h | h
        · have : y = 0 := by
            by_contra hy
            exact hx ⟨h.symm, hy⟩
          rw [this]; simp
        · exact h
      have := one_le_ent (y :: r) this hl'
      omega

lemma cw_rep_self (P : ℕ → ℕ → ℝ) (x : ℕ) : ∀ k : ℕ, cw P x (List.replicate k x) = P x x ^ k
  | 0 => by simp
  | k + 1 => by rw [List.replicate_succ, cw_cons, cw_rep_self P x k]; ring

lemma cw_zero_rep_append (P : ℕ → ℕ → ℝ) (k : ℕ) (u : List ℕ) :
    cw P 0 (List.replicate k 0 ++ u) = P 0 0 ^ k * cw P 0 u := by
  rw [cw_append, cw_rep_self, getLastD_rep_zero]

end crude

end OM32

-- ===== part VarEn =====
open scoped BigOperators

namespace OM32

open OMA.S_arxiv_2609_27836

section varen

variable {d N : ℕ} {a e h : ℝ} {xs : ℕ → ℝ}

/-- Strip the leading zeros. -/
def uf (l : List ℕ) : List ℕ := l.dropWhile (fun x => decide (x = 0))

lemma uf_rep_append : ∀ (k : ℕ) (u : List ℕ), u.head? ≠ some 0 →
    uf (List.replicate k 0 ++ u) = u
  | 0, [], _ => rfl
  | 0, y :: r, hu => by
    have hy : y ≠ 0 := fun h' => hu (by rw [h']; rfl)
    simp [uf, List.dropWhile_cons, hy]
  | k + 1, u, hu => by
    rw [List.replicate_succ, List.cons_append]
    unfold uf
    rw [List.dropWhile_cons_of_pos (by simp)]
    exact uf_rep_append k u hu

lemma run_decomp {l : List ℕ} (hl : l ≠ []) (h0 : l.headD 0 = 0) (hlast : l.getLastD 0 ≠ 0)
    (he : ent l = 1) :
    ∃ k, l = List.replicate (k + 1) 0 ++ uf l ∧ uf l ≠ [] ∧ ∀ y ∈ uf l, y ≠ 0 := by
  have hl' := eq_cons_tail hl
  rw [h0] at hl'
  rw [hl'] at he hlast
  obtain ⟨k, u, hku, hu, hu0⟩ := single_run l.tail he hlast
  have huf : uf l = u := by
    rw [hl', hku]
    apply uf_rep_append
    cases u with
    | nil => exact absurd rfl hu
    | cons y r =>
      intro h'
      simp only [List.head?_cons, Option.some.injEq] at h'
      exact hu0 y (by simp) h'
  refine ⟨k, ?_, ?_, ?_⟩
  · rw [huf, ← hku]; exact hl'
  · rw [huf]; exact hu
  · rw [huf]; exact hu0

/-- Energy integrand. -/
noncomputable def Tl (d N : ℕ) (a e h : ℝ) (xs : ℕ → ℝ) (l : List ℕ) : ℝ :=
  pw d a e h l * (fL d N xs l.dropLast - fL d N xs l.tail) ^ 2

/-- Single-excursion energy term. -/
noncomputable def Gu (d N : ℕ) (a e h : ℝ) (xs : ℕ → ℝ) (u : List ℕ) : ℝ :=
  cw (Pn d a e h) 0 u * (fL d N xs u.dropLast - fL d N xs u) ^ 2

noncomputable def Aa (d N : ℕ) (a e h : ℝ) (xs : ℕ → ℝ) (l : List ℕ) : ℝ :=
  if l.headD 0 = 0 ∧ l.getLastD 0 ≠ 0 then Tl d N a e h xs l else 0

noncomputable def Cc (d N : ℕ) (a e h : ℝ) (xs : ℕ → ℝ) (l : List ℕ) : ℝ :=
  if l.headD 0 ≠ 0 ∧ l.getLastD 0 ≠ 0 then Tl d N a e h xs l else 0

noncomputable def A1 (d N : ℕ) (a e h : ℝ) (xs : ℕ → ℝ) (l : List ℕ) : ℝ :=
  if l.headD 0 = 0 ∧ l.getLastD 0 ≠ 0 ∧ ent l = 1 then Gu d N a e h xs (uf l) else 0

lemma Tl_nonneg (hp : Prm a e h) (l : List ℕ) : 0 ≤ Tl d N a e h xs l :=
  mul_nonneg (pw_nonneg hp l) (sq_nonneg _)

lemma Gu_nonneg (hp : Prm a e h) (u : List ℕ) : 0 ≤ Gu d N a e h xs u :=
  mul_nonneg (cw_nonneg hp.P0 0 u) (sq_nonneg _)

lemma Aa_nonneg (hp : Prm a e h) (l : List ℕ) : 0 ≤ Aa d N a e h xs l := by
  unfold Aa; split_ifs
  · exact Tl_nonneg hp l
  · exact le_refl 0

lemma Cc_nonneg (hp : Prm a e h) (l : List ℕ) : 0 ≤ Cc d N a e h xs l := by
  unfold Cc; split_ifs
  · exact Tl_nonneg hp l
  · exact le_refl 0

lemma A1_nonneg (hp : Prm a e h) (l : List ℕ) : 0 ≤ A1 d N a e h xs l := by
  unfold A1; split_ifs
  · exact Gu_nonneg hp _
  · exact le_refl 0

lemma Tl_reverse (hp : Prm a e h) (hd : 1 ≤ d) {l : List ℕ} (hl : ∀ x ∈ l, x ≤ d) :
    Tl d N a e h xs l.reverse = Tl d N a e h xs l := by
  unfold Tl pw
  rw [Wt_reverse (fun i j hi hj => nu_balance hp.ha i j hi hj) l hl, List.dropLast_reverse,
    List.tail_reverse, fL_reverse hd, fL_reverse hd]
  ring

lemma Tl_split (hp : Prm a e h) (hd : 1 ≤ d) (hxs0 : xs 0 = 1) {l : List ℕ}
    (hl : ∀ x ∈ l, x ≤ d) (hne : l ≠ []) :
    Tl d N a e h xs l ≤ Aa d N a e h xs l + Aa d N a e h xs l.reverse + Cc d N a e h xs l := by
  have hA := Aa_nonneg (d := d) (N := N) (xs := xs) hp l
  have hAr := Aa_nonneg (d := d) (N := N) (xs := xs) hp l.reverse
  have hC := Cc_nonneg (d := d) (N := N) (xs := xs) hp l
  by_cases h0 : l.headD 0 = 0 <;> by_cases h1 : l.getLastD 0 = 0
  · have : Tl d N a e h xs l = 0 := by
      unfold Tl
      rw [fL_dropLast_of_last_zero hd hxs0 hne h1, fL_tail_of_head_zero hd hxs0 hne h0]
      ring
    linarith
  · have : Aa d N a e h xs l = Tl d N a e h xs l := by unfold Aa; rw [if_pos ⟨h0, h1⟩]
    linarith
  · have : Aa d N a e h xs l.reverse = Tl d N a e h xs l := by
      unfold Aa
      rw [headD_reverse, getLastD_reverse, if_pos ⟨h1, h0⟩, Tl_reverse hp hd hl]
    linarith
  · have : Cc d N a e h xs l = Tl d N a e h xs l := by unfold Cc; rw [if_pos ⟨h0, h1⟩]
    linarith

lemma Aa_le (hp : Prm a e h) (hd : 1 ≤ d) (hxs0 : xs 0 = 1) (hxs : ∀ i, 1 ≤ xs i) {l : List ℕ}
    (hl : ∀ x ∈ l, x ≤ d) (hne : l ≠ []) :
    Aa d N a e h xs l ≤ h ^ 2 * Xb d N xs ^ 2 + A1 d N a e h xs l := by
  have hX := Xb_nonneg (d := d) (N := N) hxs
  have hA1 := A1_nonneg (d := d) (N := N) (xs := xs) hp l
  have hK : 0 ≤ h ^ 2 * Xb d N xs ^ 2 := by positivity
  unfold Aa
  split_ifs with hc
  swap
  · linarith
  obtain ⟨h0, hlast⟩ := hc
  have hcons := eq_cons_tail hne
  rw [h0] at hcons
  have hD : (fL d N xs l.dropLast - fL d N xs l.tail) ^ 2 ≤ Xb d N xs ^ 2 :=
    sq_sub_le_Xb hxs0 hxs (fun x hx => hl x (List.mem_of_mem_dropLast hx))
      (fun x hx => hl x (List.mem_of_mem_tail hx))
  have hent : 1 ≤ ent l := one_le_ent l (by rw [hcons]; simp) hlast
  have hWt : Wt (nu a e h) (Pn d a e h) l = cw (Pn d a e h) 0 l.tail := by
    conv_lhs => rw [hcons]
    simp [Wt, nu]
  rcases Nat.lt_or_ge 1 (ent l) with h2 | h1
  · have hcw : cw (Pn d a e h) 0 l.tail ≤ h ^ 2 := by
      have := cw_le_ent (d := d) hp 0 l.tail
      rw [← hcons] at this
      exact this.trans (pow_le_pow_of_le_one hp.hh.le hp.hh1 h2)
    have hpw : pw d a e h l ≤ h ^ 2 := (pw_le_Wt hp l).trans (by rw [hWt]; exact hcw)
    have : Tl d N a e h xs l ≤ h ^ 2 * Xb d N xs ^ 2 :=
      mul_le_mul hpw hD (sq_nonneg _) (by positivity)
    linarith
  · have he1 : ent l = 1 := by omega
    obtain ⟨k, hk, hu, _⟩ := run_decomp hne h0 hlast he1
    have hA1eq : A1 d N a e h xs l = Gu d N a e h xs (uf l) := by
      unfold A1; rw [if_pos ⟨h0, hlast, he1⟩]
    rw [hA1eq]
    have hdl : fL d N xs l.dropLast = fL d N xs (uf l).dropLast := by
      conv_lhs => rw [hk]
      rw [List.dropLast_append_of_ne_nil hu, fL_rep_append hd hxs0]
    have htl : fL d N xs l.tail = fL d N xs (uf l) := by
      rw [fL_tail_of_head_zero hd hxs0 hne h0]
      conv_lhs => rw [hk]
      rw [fL_rep_append hd hxs0]
    have hpw : pw d a e h l ≤ cw (Pn d a e h) 0 (uf l) := by
      calc pw d a e h l ≤ Wt (nu a e h) (Pn d a e h) l := pw_le_Wt hp l
        _ = cw (Pn d a e h) 0 (List.replicate k 0 ++ uf l) := by
            conv_lhs => rw [hk]
            rw [List.replicate_succ, List.cons_append]
            simp [Wt, nu]
        _ = Pn d a e h 0 0 ^ k * cw (Pn d a e h) 0 (uf l) := cw_zero_rep_append _ k _
        _ ≤ 1 * cw (Pn d a e h) 0 (uf l) := mul_le_mul_of_nonneg_right
              (pow_le_one₀ (hp.P0 0 0) (hp.P1 0 0)) (cw_nonneg hp.P0 0 _)
        _ = cw (Pn d a e h) 0 (uf l) := one_mul _
    have hT : Tl d N a e h xs l ≤ Gu d N a e h xs (uf l) := by
      unfold Tl Gu
      rw [hdl, htl]
      exact mul_le_mul_of_nonneg_right hpw (sq_nonneg _)
    linarith

lemma sum_A1_le (hp : Prm a e h) (hd : 1 ≤ d) (hxs0 : xs 0 = 1) (hxs : ∀ i, 1 ≤ xs i) {n : ℕ}
    (S : Finset (List ℕ))
    (hcov : ∀ u : List ℕ, u ≠ [] → (∀ y ∈ u, y ≠ 0 ∧ y ≤ d) → u.length ≤ n → vstep (0 :: u) →
      d ∈ u → ups (0 :: u) ≤ d → u ∈ S) :
    ∑ l ∈ Lst (d + 1) (n + 1), A1 d N a e h xs l ≤
      ∑ u ∈ S, Gu d N a e h xs u +
        ((Lst (d + 1) (n + 1)).card : ℝ) * (h * e ^ d * Xb d N xs ^ 2) := by
  set c := h * e ^ d * Xb d N xs ^ 2 with hc_def
  have hX := Xb_nonneg (d := d) (N := N) hxs
  have hc0 : 0 ≤ c := by have := hp.hh; have := hp.he; positivity
  set F := (Lst (d + 1) (n + 1)).filter
    (fun l => l.headD 0 = 0 ∧ l.getLastD 0 ≠ 0 ∧ ent l = 1) with hF
  have h1 : ∑ l ∈ Lst (d + 1) (n + 1), A1 d N a e h xs l = ∑ l ∈ F, Gu d N a e h xs (uf l) := by
    rw [hF, Finset.sum_filter]; rfl
  have hinj : Set.InjOn uf (F : Set (List ℕ)) := by
    intro l1 hl1 l2 hl2 heq
    rw [Finset.mem_coe, hF, Finset.mem_filter] at hl1 hl2
    obtain ⟨hl1m, h01, hla1, he1⟩ := hl1
    obtain ⟨hl2m, h02, hla2, he2⟩ := hl2
    have hlen1 := ((mem_Lst _ _ _).mp hl1m).1
    have hlen2 := ((mem_Lst _ _ _).mp hl2m).1
    have hne1 : l1 ≠ [] := by intro h'; rw [h'] at hlen1; simp at hlen1
    have hne2 : l2 ≠ [] := by intro h'; rw [h'] at hlen2; simp at hlen2
    obtain ⟨k1, hk1, -, -⟩ := run_decomp hne1 h01 hla1 he1
    obtain ⟨k2, hk2, -, -⟩ := run_decomp hne2 h02 hla2 he2
    have hkk : k1 = k2 := by
      have e1 := congrArg List.length hk1
      have e2 := congrArg List.length hk2
      simp only [List.length_append, List.length_replicate] at e1 e2
      rw [heq] at e1
      omega
    rw [hk1, hk2, heq, hkk]
  have hbound : ∀ u ∈ F.image uf, Gu d N a e h xs u ≤ if u ∈ S then Gu d N a e h xs u else c := by
    intro u hu
    split_ifs with huS
    · exact le_refl _
    rw [Finset.mem_image] at hu
    obtain ⟨l, hlF, rfl⟩ := hu
    rw [hF, Finset.mem_filter] at hlF
    obtain ⟨hlm, h0, hla, he1⟩ := hlF
    have hlen := ((mem_Lst _ _ _).mp hlm).1
    have hlet := ((mem_Lst _ _ _).mp hlm).2
    have hne : l ≠ [] := by intro h'; rw [h'] at hlen; simp at hlen
    obtain ⟨k, hk, hu, hu0⟩ := run_decomp hne h0 hla he1
    have hmem : ∀ y ∈ uf l, y ∈ l := fun y hy => by rw [hk]; exact List.mem_append_right _ hy
    have hlet' : ∀ y ∈ uf l, y ≠ 0 ∧ y ≤ d := fun y hy =>
      ⟨hu0 y hy, by have := hlet y (hmem y hy); omega⟩
    have hlen' : (uf l).length ≤ n := by
      have := congrArg List.length hk
      simp only [List.length_append, List.length_replicate] at this
      omega
    by_cases hv : vstep (0 :: uf l)
    swap
    · unfold Gu; rw [cw_eq_zero_of_not_vstep 0 _ hv, zero_mul]; exact hc0
    by_cases hdu : d ∈ uf l
    swap
    · unfold Gu
      rw [fL_zero_of_not_mem hdu, fL_zero_of_not_mem (fun h' => hdu (List.mem_of_mem_dropLast h'))]
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      exact hc0
    have hups : d < ups (0 :: uf l) := by
      by_contra hcon
      exact huS (hcov _ hu hlet' hlen' hv hdu (by omega))
    obtain ⟨y, r, hyr⟩ : ∃ y r, uf l = y :: r := by
      cases h' : uf l with
      | nil => exact absurd h' hu
      | cons y r => exact ⟨y, r, rfl⟩
    unfold Gu
    rw [hyr] at hups hlet' ⊢
    have hy1 : 1 ≤ y := by have := (hlet' y (by simp)).1; omega
    have hr1 : ∀ z ∈ r, 1 ≤ z := fun z hz => by have := (hlet' z (by simp [hz])).1; omega
    rw [ups_cons_cons] at hups
    have hups' : d ≤ ups (y :: r) := by split_ifs at hups <;> omega
    have hcw : cw (Pn d a e h) 0 (y :: r) ≤ h * e ^ d := by
      rw [cw_cons]
      calc Pn d a e h 0 y * cw (Pn d a e h) y r ≤ h * e ^ ups (y :: r) :=
            mul_le_mul (Pn_zero_le hp (by omega)) (cw_le_ups hp y r hy1 hr1)
              (cw_nonneg hp.P0 y r) hp.hh.le
        _ ≤ h * e ^ d := mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one hp.he.le hp.he1 hups') hp.hh.le
    have hD : (fL d N xs (y :: r).dropLast - fL d N xs (y :: r)) ^ 2 ≤ Xb d N xs ^ 2 :=
      sq_sub_le_Xb hxs0 hxs (fun x hx => (hlet' x (List.mem_of_mem_dropLast hx)).2)
        (fun x hx => (hlet' x hx).2)
    calc cw (Pn d a e h) 0 (y :: r) * (fL d N xs (y :: r).dropLast - fL d N xs (y :: r)) ^ 2
        ≤ (h * e ^ d) * Xb d N xs ^ 2 :=
          mul_le_mul hcw hD (sq_nonneg _) (by have := hp.hh; have := hp.he; positivity)
      _ = c := by rw [hc_def]
  rw [h1, ← Finset.sum_image hinj]
  calc ∑ u ∈ F.image uf, Gu d N a e h xs u
      ≤ ∑ u ∈ F.image uf, (if u ∈ S then Gu d N a e h xs u else c) := Finset.sum_le_sum hbound
    _ = ∑ u ∈ (F.image uf).filter (fun u => u ∈ S), Gu d N a e h xs u +
          ∑ u ∈ (F.image uf).filter (fun u => u ∉ S), c := Finset.sum_ite _ _
    _ ≤ ∑ u ∈ S, Gu d N a e h xs u + ((Lst (d + 1) (n + 1)).card : ℝ) * c := by
        apply add_le_add
        · apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro u hu; exact (Finset.mem_filter.mp hu).2
          · intro u _ _; exact Gu_nonneg hp u
        · rw [Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ hc0
          exact_mod_cast (Finset.card_filter_le _ _).trans
            (Finset.card_image_le.trans (Finset.card_filter_le _ _))

lemma Cc_le (hp : Prm a e h) (hd : 1 ≤ d) (hxs0 : xs 0 = 1) (hxs : ∀ i, 1 ≤ xs i) {n : ℕ}
    (hn : d * N < n) {l : List ℕ} (hl : l ∈ Lst (d + 1) (n + 1)) :
    Cc d N a e h xs l ≤ h / a ^ d * h * Xb d N xs ^ 2 := by
  have hlen := ((mem_Lst _ _ _).mp hl).1
  have hlet : ∀ x ∈ l, x ≤ d := fun x hx => by have := ((mem_Lst _ _ _).mp hl).2 x hx; omega
  have hX := Xb_nonneg (d := d) (N := N) hxs
  have hb : 0 ≤ h / a ^ d * h * Xb d N xs ^ 2 := by
    have := pow_pos hp.ha d; have := hp.hh; positivity
  unfold Cc
  split_ifs with hc
  swap
  · exact hb
  obtain ⟨h0, hlast⟩ := hc
  unfold Tl
  by_cases hz : 0 ∈ l
  · have hent := one_le_ent l hz hlast
    have hD := sq_sub_le_Xb (N := N) hxs0 hxs (fun x hx => hlet x (List.mem_of_mem_dropLast hx))
      (fun x hx => hlet x (List.mem_of_mem_tail hx))
    have hWt : Wt (nu a e h) (Pn d a e h) l ≤ h / a ^ d * h := by
      cases l with
      | nil => simp at hz
      | cons x r =>
        simp only [Wt]
        have hx0 : x ≠ 0 := by simpa using h0
        have hcw : cw (Pn d a e h) x r ≤ h := by
          have := cw_le_ent (d := d) hp x r
          exact this.trans ((pow_le_pow_of_le_one hp.hh.le hp.hh1 hent).trans (by rw [pow_one]))
        exact mul_le_mul (nu_le hp (by omega) (hlet x (by simp))) hcw (cw_nonneg hp.P0 x r)
          (div_nonneg hp.hh.le (pow_pos hp.ha _).le)
    exact mul_le_mul ((pw_le_Wt hp l).trans hWt) hD (sq_nonneg _)
      (by have := pow_pos hp.ha d; have := hp.hh; positivity)
  · have hrare : ∀ x ∈ l, 1 ≤ x ∧ x ≤ d := fun x hx =>
      ⟨by rcases Nat.eq_zero_or_pos x with h' | h'
          · rw [h'] at hx; exact absurd hx hz
          · exact h', hlet x hx⟩
    rw [fL_zero_of_long (fun x hx => hrare x (List.mem_of_mem_dropLast hx))
        (by rw [List.length_dropLast, hlen]; omega),
      fL_zero_of_long (fun x hx => hrare x (List.mem_of_mem_tail hx))
        (by rw [List.length_tail, hlen]; omega)]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact hb

/-- Energy upper bound: main single-excursion part over `S` plus crude remainders. -/
theorem energy_upper (hp : Prm a e h) (hd : 1 ≤ d) {n : ℕ} (hn : d * N < n)
    (hxs0 : xs 0 = 1) (hxs : ∀ i, 1 ≤ xs i) (S : Finset (List ℕ))
    (hcov : ∀ u : List ℕ, u ≠ [] → (∀ y ∈ u, y ≠ 0 ∧ y ≤ d) → u.length ≤ n → vstep (0 :: u) →
      d ∈ u → ups (0 :: u) ≤ d → u ∈ S) :
    (∑ l ∈ Lst (d + 1) (n + 1), pw d a e h l * (fL d N xs l.dropLast - fL d N xs l.tail) ^ 2) / 2 ≤
      ∑ u ∈ S, Gu d N a e h xs u +
        (d + 1 : ℝ) ^ (n + 1) * (h ^ 2 + h * e ^ d + h ^ 2 / a ^ d) * Xb d N xs ^ 2 := by
  set L := Lst (d + 1) (n + 1) with hL
  have hX := Xb_nonneg (d := d) (N := N) hxs
  have hmem : ∀ l ∈ L, (∀ x ∈ l, x ≤ d) ∧ l ≠ [] := by
    intro l hl
    have hlen := ((mem_Lst _ _ _).mp hl).1
    refine ⟨fun x hx => by have := ((mem_Lst _ _ _).mp hl).2 x hx; omega, ?_⟩
    intro h'; rw [h'] at hlen; simp at hlen
  have hsumT : ∑ l ∈ L, Tl d N a e h xs l ≤
      2 * ∑ l ∈ L, Aa d N a e h xs l + ∑ l ∈ L, Cc d N a e h xs l := by
    calc ∑ l ∈ L, Tl d N a e h xs l
        ≤ ∑ l ∈ L, (Aa d N a e h xs l + Aa d N a e h xs l.reverse + Cc d N a e h xs l) :=
          Finset.sum_le_sum (fun l hl => Tl_split hp hd hxs0 (hmem l hl).1 (hmem l hl).2)
      _ = ∑ l ∈ L, Aa d N a e h xs l + ∑ l ∈ L, Aa d N a e h xs l.reverse +
            ∑ l ∈ L, Cc d N a e h xs l := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = 2 * ∑ l ∈ L, Aa d N a e h xs l + ∑ l ∈ L, Cc d N a e h xs l := by
          rw [hL, sum_Lst_reverse (d + 1) (n + 1) (Aa d N a e h xs)]; ring
  have hA : ∑ l ∈ L, Aa d N a e h xs l ≤
      (L.card : ℝ) * (h ^ 2 * Xb d N xs ^ 2) + ∑ l ∈ L, A1 d N a e h xs l := by
    calc ∑ l ∈ L, Aa d N a e h xs l ≤ ∑ l ∈ L, (h ^ 2 * Xb d N xs ^ 2 + A1 d N a e h xs l) :=
          Finset.sum_le_sum (fun l hl => Aa_le hp hd hxs0 hxs (hmem l hl).1 (hmem l hl).2)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hA1 := sum_A1_le (N := N) hp hd hxs0 hxs S hcov
  have hC : ∑ l ∈ L, Cc d N a e h xs l ≤ (L.card : ℝ) * (h / a ^ d * h * Xb d N xs ^ 2) := by
    calc ∑ l ∈ L, Cc d N a e h xs l ≤ ∑ _l ∈ L, h / a ^ d * h * Xb d N xs ^ 2 :=
          Finset.sum_le_sum (fun l hl => Cc_le hp hd hxs0 hxs hn hl)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hC0 : 0 ≤ ∑ l ∈ L, Cc d N a e h xs l := Finset.sum_nonneg (fun l _ => Cc_nonneg hp l)
  have hcard : (L.card : ℝ) ≤ (d + 1 : ℝ) ^ (n + 1) := by
    rw [hL]; exact_mod_cast card_Lst (d + 1) (n + 1)
  have hK : 0 ≤ (h ^ 2 + h * e ^ d + h ^ 2 / a ^ d) * Xb d N xs ^ 2 := by
    have := pow_pos hp.ha d; have := hp.hh; have := hp.he; positivity
  have hfin : (L.card : ℝ) * (h ^ 2 * Xb d N xs ^ 2) + (L.card : ℝ) * (h * e ^ d * Xb d N xs ^ 2) +
      (L.card : ℝ) * (h / a ^ d * h * Xb d N xs ^ 2) ≤
      (d + 1 : ℝ) ^ (n + 1) * (h ^ 2 + h * e ^ d + h ^ 2 / a ^ d) * Xb d N xs ^ 2 := by
    have e1 : (L.card : ℝ) * (h ^ 2 * Xb d N xs ^ 2) + (L.card : ℝ) * (h * e ^ d * Xb d N xs ^ 2) +
        (L.card : ℝ) * (h / a ^ d * h * Xb d N xs ^ 2) =
        (L.card : ℝ) * ((h ^ 2 + h * e ^ d + h ^ 2 / a ^ d) * Xb d N xs ^ 2) := by ring
    rw [e1, mul_assoc]
    exact mul_le_mul_of_nonneg_right hcard hK
  have hT : (∑ l ∈ L, pw d a e h l * (fL d N xs l.dropLast - fL d N xs l.tail) ^ 2) =
      ∑ l ∈ L, Tl d N a e h xs l := rfl
  rw [hT]
  linarith

/-- Embedding of a rare excursion `u` into a path `0^a' u 0^b` of length `n+1`. -/
def emb (n : ℕ) (x : (_ : List ℕ) × ℕ) : List ℕ :=
  List.replicate x.2 0 ++ (x.1 ++ List.replicate (n + 1 - x.2 - x.1.length) 0)

lemma emb_split (n : ℕ) (u : List ℕ) (a1 b1 : ℕ) (hab : a1 + 1 + u.length + (b1 + 1) = n + 1) :
    emb n ⟨u, a1 + 1⟩ = List.replicate (a1 + 1) 0 ++ (u ++ List.replicate (b1 + 1) 0) := by
  unfold emb
  simp only
  rw [show n + 1 - (a1 + 1) - u.length = b1 + 1 by omega]

lemma Wt_emb (hd : 1 ≤ d) (u : List ℕ) (hlast : u.getLastD 0 = 1) (a1 b1 : ℕ) :
    Wt (nu a e h) (Pn d a e h) (List.replicate (a1 + 1) 0 ++ (u ++ List.replicate (b1 + 1) 0)) =
      (1 - h) ^ (a1 + b1) * a * cw (Pn d a e h) 0 u := by
  rw [List.replicate_succ, List.cons_append]
  simp only [Wt]
  rw [cw_zero_rep_append, cw_append, hlast, cw_replicate, Pn_zero_zero]
  have : Pn d a e h 1 0 = a := Pn_down
  rw [this]
  simp [nu]
  ring

lemma fL_emb (hd : 1 ≤ d) (hxs0 : xs 0 = 1) (u : List ℕ) (a1 b1 : ℕ) :
    fL d N xs (List.replicate (a1 + 1) 0 ++ (u ++ List.replicate (b1 + 1) 0)).dropLast =
      fL d N xs u := by
  rw [List.replicate_succ' (n := b1), ← List.append_assoc u, ← List.append_assoc,
    List.dropLast_concat, fL_rep_append hd hxs0, fL_append_rep hd hxs0]

/-- Variance lower bound from the single-excursion paths `0^a' u 0^b`, `u ∈ U`. -/
theorem variance_lower (hp : Prm a e h) (hd : 1 ≤ d) {n L : ℕ} (hLn : L ≤ n)
    (hxs0 : xs 0 = 1) (hxs : ∀ i, 1 ≤ xs i) (U : Finset (List ℕ))
    (hU : ∀ u ∈ U, u ≠ [] ∧ (∀ y ∈ u, y ≠ 0 ∧ y ≤ d) ∧ u.getLastD 0 = 1 ∧ u.length ≤ L) :
    ((n : ℝ) - L) * ((1 - h) ^ n * a / Zs d a e h) *
        ∑ u ∈ U, cw (Pn d a e h) 0 u * fL d N xs u ^ 2 -
      ((d + 1 : ℝ) ^ (n + 1) * (h / a ^ d) * Xb d N xs) ^ 2 ≤
    lvar (Lst (d + 1) (n + 1)) (pw d a e h) (fun l => fL d N xs l.dropLast) := by
  rw [lvar_eq (sum_pw hp hd n)]
  have hX := Xb_nonneg (d := d) (N := N) hxs
  have had : 0 < a ^ d := pow_pos hp.ha d
  have hμ0 : 0 ≤ ∑ l ∈ Lst (d + 1) (n + 1), pw d a e h l * fL d N xs l.dropLast :=
    Finset.sum_nonneg (fun l _ => mul_nonneg (pw_nonneg hp l) (fL_nonneg hxs _))
  have hμ : ∑ l ∈ Lst (d + 1) (n + 1), pw d a e h l * fL d N xs l.dropLast ≤
      (d + 1 : ℝ) ^ (n + 1) * (h / a ^ d) * Xb d N xs := by
    calc _ ≤ ∑ _l ∈ Lst (d + 1) (n + 1), h / a ^ d * Xb d N xs := by
          apply Finset.sum_le_sum
          intro l hl
          have hlet : ∀ x ∈ l, x ≤ d := fun x hx => by
            have := ((mem_Lst _ _ _).mp hl).2 x hx; omega
          by_cases hdl : d ∈ l.dropLast
          · apply mul_le_mul _ (fL_le hxs0 hxs (fun x hx => hlet x (List.mem_of_mem_dropLast hx)))
              (fL_nonneg hxs _) (div_nonneg hp.hh.le had.le)
            exact (pw_le_Wt hp l).trans
              (Wt_le_rare hp hlet ⟨d, List.mem_of_mem_dropLast hdl, by omega⟩)
          · rw [fL_zero_of_not_mem hdl, mul_zero]
            have := hp.hh; positivity
      _ = (Lst (d + 1) (n + 1)).card * (h / a ^ d * Xb d N xs) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d + 1 : ℝ) ^ (n + 1) * (h / a ^ d * Xb d N xs) := by
          apply mul_le_mul_of_nonneg_right _ (by have := hp.hh; positivity)
          exact_mod_cast card_Lst (d + 1) (n + 1)
      _ = _ := by ring
  have hμ2 := pow_le_pow_left₀ hμ0 hμ 2
  -- second moment
  set c := (1 - h) ^ n * a / Zs d a e h with hc_def
  have hZ := Zs_pos (d := d) hp.ha hp.he hp.hh
  have h1h : 0 ≤ 1 - h := by linarith [hp.hh1]
  have hc0 : 0 ≤ c := by have := hp.ha; positivity
  set V := U.sigma (fun u => Finset.Icc 1 (n - u.length)) with hV
  have hsub : V.image (emb n) ⊆ Lst (d + 1) (n + 1) := by
    intro l hl
    rw [Finset.mem_image] at hl
    obtain ⟨⟨u, a'⟩, hx, rfl⟩ := hl
    rw [hV, Finset.mem_sigma, Finset.mem_Icc] at hx
    obtain ⟨huU, ha1, ha2⟩ := hx
    dsimp only at huU ha1 ha2
    obtain ⟨_, hlet, _, hlen⟩ := hU u huU
    rw [mem_Lst]
    dsimp only [emb]
    constructor
    · simp only [List.length_append, List.length_replicate]; omega
    · intro x hx
      simp only [List.mem_append, List.mem_replicate] at hx
      rcases hx with ⟨_, rfl⟩ | hx | ⟨_, rfl⟩
      · omega
      · have := (hlet x hx).2; omega
      · omega
  have hinj : Set.InjOn (emb n) (V : Set ((_ : List ℕ) × ℕ)) := by
    rintro ⟨u1, a1⟩ hx1 ⟨u2, a2⟩ hx2 heq
    rw [Finset.mem_coe, hV, Finset.mem_sigma] at hx1 hx2
    obtain ⟨hne1, hlet1, hl1, _⟩ := hU u1 hx1.1
    obtain ⟨hne2, hlet2, hl2, _⟩ := hU u2 hx2.1
    dsimp only [emb] at heq
    have hh1 : ∀ (u : List ℕ) (s : List ℕ), u ≠ [] → (∀ y ∈ u, y ≠ 0 ∧ y ≤ d) →
        (u ++ s).head? ≠ some 0 := by
      intro u s hu hl h'
      cases u with
      | nil => exact hu rfl
      | cons y r =>
        simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h'
        exact (hl y (by simp)).1 h'
    obtain ⟨ha, hrest⟩ := replicate_append_inj (hh1 u1 _ hne1 hlet1) (hh1 u2 _ hne2 hlet2) heq
    have hrev := congrArg List.reverse hrest
    simp only [List.reverse_append, List.reverse_replicate] at hrev
    have hh2 : ∀ (u : List ℕ), u.getLastD 0 = 1 → u.reverse.head? ≠ some 0 := by
      intro u hu h'
      rw [List.head?_reverse] at h'
      rw [List.getLastD_eq_getLast?, h'] at hu
      simp at hu
    obtain ⟨_, hu⟩ := replicate_append_inj (hh2 u1 hl1) (hh2 u2 hl2) hrev
    have hu' : u1 = u2 := List.reverse_inj.mp hu
    subst hu'
    rw [ha]
  have hstep : ∀ u ∈ U, ((n : ℝ) - L) * c * (cw (Pn d a e h) 0 u * fL d N xs u ^ 2) ≤
      ∑ a' ∈ Finset.Icc 1 (n - u.length),
        pw d a e h (emb n ⟨u, a'⟩) * fL d N xs (emb n ⟨u, a'⟩).dropLast ^ 2 := by
    intro u hu
    obtain ⟨_, _, hlast, hlen⟩ := hU u hu
    have hterm : ∀ a' ∈ Finset.Icc 1 (n - u.length), c * (cw (Pn d a e h) 0 u * fL d N xs u ^ 2) ≤
        pw d a e h (emb n ⟨u, a'⟩) * fL d N xs (emb n ⟨u, a'⟩).dropLast ^ 2 := by
      intro a' ha'
      rw [Finset.mem_Icc] at ha'
      obtain ⟨a1, rfl⟩ : ∃ a1, a' = a1 + 1 := ⟨a' - 1, by omega⟩
      obtain ⟨b1, hb1⟩ : ∃ b1, a1 + 1 + u.length + (b1 + 1) = n + 1 :=
        ⟨n - 1 - a1 - u.length, by omega⟩
      rw [emb_split n u a1 b1 hb1, fL_emb hd hxs0]
      unfold pw
      rw [Wt_emb hd u hlast a1 b1, hc_def]
      have hpow : (1 - h) ^ n ≤ (1 - h) ^ (a1 + b1) :=
        pow_le_pow_of_le_one h1h (by linarith [hp.hh]) (by omega)
      have hcw := cw_nonneg (hp.P0 (d := d) (a := a) (e := e) (h := h)) 0 u
      have hf := sq_nonneg (fL d N xs u)
      have : (1 - h) ^ n * a / Zs d a e h * (cw (Pn d a e h) 0 u * fL d N xs u ^ 2) =
          ((1 - h) ^ n * a * cw (Pn d a e h) 0 u / Zs d a e h) * fL d N xs u ^ 2 := by ring
      rw [this]
      apply mul_le_mul_of_nonneg_right _ hf
      apply div_le_div_of_nonneg_right _ hZ.le
      have := hp.ha
      apply mul_le_mul_of_nonneg_right _ hcw
      exact mul_le_mul_of_nonneg_right hpow hp.ha.le
    calc ((n : ℝ) - L) * c * (cw (Pn d a e h) 0 u * fL d N xs u ^ 2)
        ≤ ((n - u.length : ℕ) : ℝ) * (c * (cw (Pn d a e h) 0 u * fL d N xs u ^ 2)) := by
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hc0
            (mul_nonneg (cw_nonneg hp.P0 0 u) (sq_nonneg _)))
          rw [Nat.cast_sub (by omega)]
          have : (u.length : ℝ) ≤ L := by exact_mod_cast hlen
          linarith
      _ = ∑ _a' ∈ Finset.Icc 1 (n - u.length), c * (cw (Pn d a e h) 0 u * fL d N xs u ^ 2) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          congr 2
      _ ≤ _ := Finset.sum_le_sum hterm
  calc ((n : ℝ) - L) * c * ∑ u ∈ U, cw (Pn d a e h) 0 u * fL d N xs u ^ 2 -
        ((d + 1 : ℝ) ^ (n + 1) * (h / a ^ d) * Xb d N xs) ^ 2
      ≤ ∑ u ∈ U, ∑ a' ∈ Finset.Icc 1 (n - u.length),
          pw d a e h (emb n ⟨u, a'⟩) * fL d N xs (emb n ⟨u, a'⟩).dropLast ^ 2 -
        (∑ l ∈ Lst (d + 1) (n + 1), pw d a e h l * fL d N xs l.dropLast) ^ 2 := by
        rw [Finset.mul_sum]
        have := Finset.sum_le_sum hstep
        linarith
    _ = ∑ x ∈ V, pw d a e h (emb n x) * fL d N xs (emb n x).dropLast ^ 2 -
        (∑ l ∈ Lst (d + 1) (n + 1), pw d a e h l * fL d N xs l.dropLast) ^ 2 := by
        rw [hV, Finset.sum_sigma]
    _ = ∑ l ∈ V.image (emb n), pw d a e h l * fL d N xs l.dropLast ^ 2 -
        (∑ l ∈ Lst (d + 1) (n + 1), pw d a e h l * fL d N xs l.dropLast) ^ 2 := by
        rw [Finset.sum_image hinj]
    _ ≤ _ := by
        have : ∑ l ∈ V.image (emb n), pw d a e h l * fL d N xs l.dropLast ^ 2 ≤
            ∑ l ∈ Lst (d + 1) (n + 1), pw d a e h l * fL d N xs l.dropLast ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun l _ _ => mul_nonneg (pw_nonneg hp l) (sq_nonneg (fL d N xs l.dropLast)))
        linarith

end varen

end OM32

-- ===== part Words =====
open scoped BigOperators

namespace OM32

/-! ## Mountain words and their prefixes

Level `d - k` mountains: `i^h ++ w ++ i^g` with `w` a level `i+1` mountain (top level `d`: `d^c`).
Prefixes containing `d`: `i^h ++ w` (`w` a level `i+1` prefix) or a complete mountain. -/

def mt (d B : ℕ) : ℕ → Finset (List ℕ)
  | 0 => (Finset.Icc 1 B).image (fun c => List.replicate c d)
  | k + 1 => ((Finset.Icc 1 B ×ˢ mt d B k) ×ˢ Finset.Icc 1 B).image
      (fun x => List.replicate x.1.1 (d - (k + 1)) ++ x.1.2 ++ List.replicate x.2 (d - (k + 1)))

def pr (d B : ℕ) : ℕ → Finset (List ℕ)
  | 0 => (Finset.Icc 1 B).image (fun c => List.replicate c d)
  | k + 1 => (Finset.Icc 1 B ×ˢ pr d B k).image (fun x => List.replicate x.1 (d - (k + 1)) ++ x.2) ∪
      mt d B (k + 1)

section words

variable {d B : ℕ}

lemma getLast?_rep_append {i : ℕ} (h g : ℕ) (w : List ℕ) (hg : 1 ≤ g) :
    (List.replicate h i ++ w ++ List.replicate g i).getLast? = some i := by
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  rw [List.replicate_succ', ← List.append_assoc, List.getLast?_concat]

lemma head?_rep_append {i : ℕ} (h : ℕ) (w : List ℕ) (hh : 1 ≤ h) :
    (List.replicate h i ++ w).head? = some i := by
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  rw [List.replicate_succ, List.cons_append, List.head?_cons]

lemma mt_props : ∀ k, k < d → ∀ u ∈ mt d B k,
    u ≠ [] ∧ (∀ y ∈ u, d - k ≤ y ∧ y ≤ d) ∧ u.head? = some (d - k) ∧
      u.getLast? = some (d - k) ∧ d ∈ u ∧ u.length ≤ (2 * k + 1) * B ∧ ∀ j, u.count j ≤ 2 * B
  | 0, _, u, hu => by
    simp only [mt, Finset.mem_image, Finset.mem_Icc] at hu
    obtain ⟨c, ⟨hc1, hcB⟩, rfl⟩ := hu
    refine ⟨by simp; omega, fun y hy => ?_, ?_, ?_, ?_, ?_, fun j => ?_⟩
    · rw [List.mem_replicate] at hy; omega
    · rw [List.head?_replicate]; simp; omega
    · rw [List.getLast?_replicate]; simp; omega
    · rw [List.mem_replicate]; omega
    · simp; omega
    · have := List.count_le_length (a := j) (l := List.replicate c d)
      simp only [List.length_replicate] at this; omega
  | k + 1, hk, u, hu => by
    simp only [mt, Finset.mem_image, Finset.mem_product, Finset.mem_Icc] at hu
    obtain ⟨⟨⟨hh, w⟩, g⟩, ⟨⟨⟨hh1, hhB⟩, hw⟩, hg1, hgB⟩, rfl⟩ := hu
    obtain ⟨hwne, hwl, hwh, hwt, hwd, hwlen, hwc⟩ := mt_props k (by omega) w hw
    dsimp only at hh1 hhB hg1 hgB ⊢
    refine ⟨?_, fun y hy => ?_, ?_, ?_, ?_, ?_, fun j => ?_⟩
    · intro h'; simp at h'; omega
    · simp only [List.mem_append, List.mem_replicate] at hy
      rcases hy with (⟨_, rfl⟩ | hy) | ⟨_, rfl⟩
      · omega
      · have := hwl y hy; omega
      · omega
    · rw [List.append_assoc]; exact head?_rep_append hh _ hh1
    · exact getLast?_rep_append hh g w hg1
    · simp [hwd]
    · simp only [List.length_append, List.length_replicate]
      have : (2 * (k + 1) + 1) * B = B + (2 * k + 1) * B + B := by ring
      rw [this]
      omega
    · simp only [List.count_append, List.count_replicate]
      by_cases hj : j = d - (k + 1)
      · subst hj
        have : List.count (d - (k + 1)) w = 0 := by
          rw [List.count_eq_zero]
          intro h'; have := hwl _ h'; omega
        simp [this]; omega
      · have h1 : (d - (k + 1) == j) = false := by simp; omega
        simp only [h1]
        have := hwc j
        simp; omega

lemma pr_ne_nil : ∀ k, k < d → ∀ u ∈ pr d B k, u ≠ []
  | 0, _, u, hu => by
    simp only [pr, Finset.mem_image, Finset.mem_Icc] at hu
    obtain ⟨c, ⟨hc1, _⟩, rfl⟩ := hu
    simp; omega
  | k + 1, hk, u, hu => by
    simp only [pr, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_Icc] at hu
    rcases hu with ⟨⟨hh, w⟩, ⟨⟨hh1, _⟩, hw⟩, rfl⟩ | hu
    · have := pr_ne_nil k (by omega) w hw
      simp [this]
    · exact (mt_props (k + 1) hk u hu).1

/-! ## Sums of chain weights over mountains -/

/-- Truncated geometric sum `∑_{j<B} r^j`. -/
noncomputable def Gs (r : ℝ) (B : ℕ) : ℝ := ∑ j ∈ Finset.range B, r ^ j

lemma sum_Icc_pow (r : ℝ) (B : ℕ) : ∑ c ∈ Finset.Icc 1 B, r ^ (c - 1) = Gs r B := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  unfold Gs
  refine Finset.sum_congr (by simp) (fun j _ => ?_)
  congr 1
  omega

lemma cw_block (Q : ℕ → ℕ → ℝ) (p x c : ℕ) (hc : 1 ≤ c) :
    cw Q p (List.replicate c x) = Q p x * Q x x ^ (c - 1) := by
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  rw [cw_replicate]
  simp

lemma getLastD_rep {x : ℕ} (c p : ℕ) (hc : 1 ≤ c) : (List.replicate c x).getLastD p = x := by
  rw [List.getLastD_eq_getLast?, List.getLast?_replicate, if_neg (by omega)]
  rfl

lemma getLastD_of_getLast? {u : List ℕ} {x : ℕ} (h : u.getLast? = some x) (p : ℕ) :
    u.getLastD p = x := by
  rw [List.getLastD_eq_getLast?, h]; rfl

/-- Chain weight of a mountain `i^h ++ w ++ i^g` with `w` ending at `j`. -/
lemma cw_mountain (Q : ℕ → ℕ → ℝ) (p i j : ℕ) (h g : ℕ) (w : List ℕ) (hh : 1 ≤ h) (hg : 1 ≤ g)
    (hw : w.getLast? = some j) :
    cw Q p (List.replicate h i ++ w ++ List.replicate g i) =
      Q p i * Q i i ^ (h - 1) * cw Q i w * (Q j i * Q i i ^ (g - 1)) := by
  have hwne : w ≠ [] := by intro h'; rw [h'] at hw; simp at hw
  rw [cw_append, cw_append, getLastD_rep h p hh, cw_block Q p i h hh, cw_block Q _ i g hg]
  have : (List.replicate h i ++ w).getLastD p = j := by
    rw [List.getLastD_eq_getLast?, List.getLast?_append_of_ne_nil _ hwne, hw]; rfl
  rw [this]

/-- Interior part of a mountain sum. -/
noncomputable def Mbar (Q : ℕ → ℕ → ℝ) (d B : ℕ) : ℕ → ℝ
  | 0 => Gs (Q d d) B
  | k + 1 => Q (d - k) (d - (k + 1)) * Q (d - (k + 1)) (d - k) *
      Gs (Q (d - (k + 1)) (d - (k + 1))) B ^ 2 * Mbar Q d B k

lemma rep_inj_on {x : ℕ} : Set.InjOn (fun c => List.replicate c x) (Finset.Icc 1 B : Set ℕ) := by
  intro c1 _ c2 _ h
  have := congrArg List.length h
  simpa using this

lemma mt_inj (k : ℕ) (hk : k + 1 < d) :
    Set.InjOn (fun x : (ℕ × List ℕ) × ℕ => List.replicate x.1.1 (d - (k + 1)) ++ x.1.2 ++
      List.replicate x.2 (d - (k + 1)))
      (((Finset.Icc 1 B ×ˢ mt d B k) ×ˢ Finset.Icc 1 B : Finset ((ℕ × List ℕ) × ℕ)) :
        Set ((ℕ × List ℕ) × ℕ)) := by
  rintro ⟨⟨h1, w1⟩, g1⟩ hx1 ⟨⟨h2, w2⟩, g2⟩ hx2 heq
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_product] at hx1 hx2
  obtain ⟨hw1ne, hw1l, hw1h, hw1t, -⟩ := mt_props k (by omega) w1 hx1.1.2
  obtain ⟨hw2ne, hw2l, hw2h, hw2t, -⟩ := mt_props k (by omega) w2 hx2.1.2
  simp only [List.append_assoc] at heq
  have hhd : ∀ (w : List ℕ) (s : List ℕ), w.head? = some (d - k) →
      (w ++ s).head? ≠ some (d - (k + 1)) := by
    intro w s hw h'
    cases w with
    | nil => simp at hw
    | cons y r =>
      simp only [List.head?_cons, Option.some.injEq] at hw
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h'
      omega
  obtain ⟨hh, hrest⟩ := replicate_append_inj (hhd w1 _ hw1h) (hhd w2 _ hw2h) heq
  have hrev := congrArg List.reverse hrest
  simp only [List.reverse_append, List.reverse_replicate] at hrev
  have hlt : ∀ (w : List ℕ), w.getLast? = some (d - k) → w.reverse.head? ≠ some (d - (k + 1)) := by
    intro w hw h'
    rw [List.head?_reverse, hw] at h'
    simp only [Option.some.injEq] at h'
    omega
  obtain ⟨hg, hw⟩ := replicate_append_inj (hlt w1 hw1t) (hlt w2 hw2t) hrev
  rw [List.reverse_inj] at hw
  rw [hh, hw, hg]

/-- Exact mountain sums. -/
lemma sum_mt (Q : ℕ → ℕ → ℝ) : ∀ k, k < d → ∀ p,
    ∑ u ∈ mt d B k, cw Q p u = Q p (d - k) * Mbar Q d B k
  | 0, _, p => by
    simp only [mt]
    rw [Finset.sum_image rep_inj_on]
    calc ∑ c ∈ Finset.Icc 1 B, cw Q p (List.replicate c d)
        = ∑ c ∈ Finset.Icc 1 B, Q p d * Q d d ^ (c - 1) :=
          Finset.sum_congr rfl (fun c hc => cw_block Q p d c (Finset.mem_Icc.mp hc).1)
      _ = Q p (d - 0) * Mbar Q d B 0 := by
          rw [← Finset.mul_sum, sum_Icc_pow, Nat.sub_zero]; rfl
  | k + 1, hk, p => by
    simp only [mt]
    rw [Finset.sum_image (mt_inj k hk), Finset.sum_product, Finset.sum_product]
    set i := d - (k + 1) with hi
    have hi1 : d - k = i + 1 := by omega
    have key : ∀ hh ∈ Finset.Icc 1 B, ∀ w ∈ mt d B k, ∀ g ∈ Finset.Icc 1 B,
        cw Q p (List.replicate hh i ++ w ++ List.replicate g i) =
          (Q p i * Q i i ^ (hh - 1)) * cw Q i w * (Q (d - k) i * Q i i ^ (g - 1)) := by
      intro hh hhm w hw g hgm
      rw [cw_mountain Q p i (d - k) hh g w (Finset.mem_Icc.mp hhm).1 (Finset.mem_Icc.mp hgm).1
        (mt_props k (by omega) w hw).2.2.2.1]
    have e1 : ∑ x ∈ Finset.Icc 1 B, Q p i * Q i i ^ (x - 1) = Q p i * Gs (Q i i) B := by
      rw [← Finset.mul_sum, sum_Icc_pow]
    have e2 : ∑ x ∈ Finset.Icc 1 B, Q (d - k) i * Q i i ^ (x - 1) = Q (d - k) i * Gs (Q i i) B := by
      rw [← Finset.mul_sum, sum_Icc_pow]
    calc ∑ x ∈ Finset.Icc 1 B, ∑ y ∈ mt d B k, ∑ z ∈ Finset.Icc 1 B,
          cw Q p (List.replicate x i ++ y ++ List.replicate z i)
        = ∑ x ∈ Finset.Icc 1 B, ∑ y ∈ mt d B k, ∑ z ∈ Finset.Icc 1 B,
          (Q p i * Q i i ^ (x - 1)) * cw Q i y * (Q (d - k) i * Q i i ^ (z - 1)) :=
          Finset.sum_congr rfl (fun hh hhm => Finset.sum_congr rfl (fun w hw =>
            Finset.sum_congr rfl (fun g hgm => key hh hhm w hw g hgm)))
      _ = (∑ x ∈ Finset.Icc 1 B, Q p i * Q i i ^ (x - 1)) * (∑ y ∈ mt d B k, cw Q i y) *
          (∑ z ∈ Finset.Icc 1 B, Q (d - k) i * Q i i ^ (z - 1)) := by
          simp only [← Finset.mul_sum, ← Finset.sum_mul]
      _ = Q p i * Mbar Q d B (k + 1) := by
          rw [e1, e2, sum_mt Q k (by omega) i]
          show _ = Q p i * (Q (d - k) i * Q i (d - k) * Gs (Q i i) B ^ 2 * Mbar Q d B k)
          ring

/-! ## Prefix sums with a last-letter weight -/

/-- Weight of the last step: `cl (last letter)` once `d` has been seen before it, `c0` otherwise. -/
noncomputable def kap (d : ℕ) (c0 : ℝ) (cl : ℕ → ℝ) (u : List ℕ) : ℝ :=
  if d ∈ u.dropLast then cl (u.getLastD 0) else c0

noncomputable def Pbar (Q : ℕ → ℕ → ℝ) (d B : ℕ) (c0 : ℝ) (cl : ℕ → ℝ) : ℕ → ℝ
  | 0 => c0 + cl d * (Q d d * Gs (Q d d) B)
  | k + 1 => Gs (Q (d - (k + 1)) (d - (k + 1))) B * Q (d - (k + 1)) (d - k) * Pbar Q d B c0 cl k +
      cl (d - (k + 1)) * Mbar Q d B (k + 1)

lemma kap_nonneg {c0 : ℝ} {cl : ℕ → ℝ} (hc0 : 0 ≤ c0) (hcl : ∀ j, 0 ≤ cl j) (u : List ℕ) :
    0 ≤ kap d c0 cl u := by
  unfold kap; split_ifs
  · exact hcl _
  · exact hc0

lemma kap_rep_append {c0 : ℝ} {cl : ℕ → ℝ} {i : ℕ} (hid : i ≠ d) (h : ℕ) {w : List ℕ}
    (hw : w ≠ []) : kap d c0 cl (List.replicate h i ++ w) = kap d c0 cl w := by
  unfold kap
  rw [List.dropLast_append_of_ne_nil hw]
  have h1 : d ∈ List.replicate h i ++ w.dropLast ↔ d ∈ w.dropLast := by
    rw [List.mem_append, List.mem_replicate]
    constructor
    · rintro (⟨_, h'⟩ | h')
      · exact absurd h'.symm hid
      · exact h'
    · exact fun h' => Or.inr h'
  have h2 : (List.replicate h i ++ w).getLastD 0 = w.getLastD 0 := by
    rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, List.getLast?_append_of_ne_nil _ hw]
  simp only [h1, h2]

lemma kap_rep (c0 : ℝ) (cl : ℕ → ℝ) (c : ℕ) (hc : 2 ≤ c) :
    kap d c0 cl (List.replicate c d) = cl d := by
  unfold kap
  have : d ∈ (List.replicate c d).dropLast := by
    rw [List.dropLast_replicate, List.mem_replicate]; omega
  rw [if_pos this, getLastD_rep c 0 (by omega)]

lemma kap_single (c0 : ℝ) (cl : ℕ → ℝ) : kap d c0 cl (List.replicate 1 d) = c0 := by
  unfold kap; simp

lemma sum_Icc_split (f : ℕ → ℝ) (hB : 1 ≤ B) :
    ∑ c ∈ Finset.Icc 1 B, f c = f 1 + ∑ c ∈ Finset.Icc 2 B, f c := by
  have : Finset.Icc 1 B = insert 1 (Finset.Icc 2 B) := by
    ext c; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [this, Finset.sum_insert (by simp)]

lemma sum_Icc2_pow_le {r : ℝ} (hr : 0 ≤ r) (B : ℕ) :
    ∑ c ∈ Finset.Icc 2 B, r ^ (c - 1) ≤ r * Gs r B := by
  unfold Gs
  rw [Finset.mul_sum]
  have : ∑ c ∈ Finset.Icc 2 B, r ^ (c - 1) = ∑ j ∈ Finset.range (B - 1), r * r ^ j := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr (by congr 1) (fun j _ => ?_)
    rw [← pow_succ']
    congr 1
    omega
  rw [this]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j; simp only [Finset.mem_range]; omega
  · intro j _ _; exact mul_nonneg hr (pow_nonneg hr j)

lemma cw_nonneg' {Q : ℕ → ℕ → ℝ} (hQ : ∀ i j, 0 ≤ Q i j) (p : ℕ) (u : List ℕ) : 0 ≤ cw Q p u :=
  cw_nonneg hQ p u

lemma sum_pr (Q : ℕ → ℕ → ℝ) (hQ : ∀ i j, 0 ≤ Q i j) {c0 : ℝ} {cl : ℕ → ℝ} (hc0 : 0 ≤ c0)
    (hcl : ∀ j, 0 ≤ cl j) : ∀ k, k < d → ∀ p,
    ∑ u ∈ pr d B k, cw Q p u * kap d c0 cl u ≤ Q p (d - k) * Pbar Q d B c0 cl k
  | 0, _, p => by
    simp only [pr]
    rw [Finset.sum_image rep_inj_on]
    have hP0 : Pbar Q d B c0 cl 0 = c0 + cl d * (Q d d * Gs (Q d d) B) := rfl
    rw [hP0, Nat.sub_zero]
    rcases Nat.eq_zero_or_pos B with hB | hB
    · subst hB
      have hI : Finset.Icc 1 0 = (∅ : Finset ℕ) := by simp
      rw [hI, Finset.sum_empty]
      have : Gs (Q d d) 0 = 0 := by simp [Gs]
      rw [this, mul_zero, mul_zero, add_zero]
      exact mul_nonneg (hQ p d) hc0
    have h2 : ∑ c ∈ Finset.Icc 2 B, cw Q p (List.replicate c d) * kap d c0 cl (List.replicate c d) =
        Q p d * cl d * ∑ c ∈ Finset.Icc 2 B, Q d d ^ (c - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun c hc => ?_)
      rw [Finset.mem_Icc] at hc
      rw [cw_block Q p d c (by omega), kap_rep c0 cl c hc.1]
      ring
    have h1 : cw Q p (List.replicate 1 d) * kap d c0 cl (List.replicate 1 d) = Q p d * c0 := by
      rw [kap_single, cw_block Q p d 1 le_rfl]; simp
    rw [sum_Icc_split _ hB, h1, h2]
    have := sum_Icc2_pow_le (hQ d d) B
    have h3 : 0 ≤ Q p d * cl d := mul_nonneg (hQ p d) (hcl d)
    have h4 := mul_le_mul_of_nonneg_left this h3
    have e : Q p d * (c0 + cl d * (Q d d * Gs (Q d d) B)) =
        Q p d * c0 + Q p d * cl d * (Q d d * Gs (Q d d) B) := by ring
    rw [e]
    linarith
  | k + 1, hk, p => by
    set i := d - (k + 1) with hi
    have hF0 : ∀ u, 0 ≤ cw Q p u * kap d c0 cl u :=
      fun u => mul_nonneg (cw_nonneg hQ p u) (kap_nonneg hc0 hcl u)
    have hG : 0 ≤ Gs (Q i i) B := Finset.sum_nonneg (fun j _ => pow_nonneg (hQ i i) j)
    have hmt : ∑ u ∈ mt d B (k + 1), cw Q p u * kap d c0 cl u =
        cl i * (Q p i * Mbar Q d B (k + 1)) := by
      rw [← sum_mt Q (k + 1) hk p, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun u hu => ?_)
      obtain ⟨-, -, -, hlast, -⟩ := mt_props (k + 1) hk u hu
      have hdu : d ∈ u.dropLast := by
        simp only [mt, Finset.mem_image, Finset.mem_product, Finset.mem_Icc] at hu
        obtain ⟨⟨⟨hh, w⟩, g⟩, ⟨⟨_, hw⟩, hg1, _⟩, rfl⟩ := hu
        dsimp only at hg1 hw ⊢
        obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
        rw [List.replicate_succ', ← List.append_assoc, List.dropLast_concat]
        have := (mt_props k (by omega) w hw).2.2.2.2.1
        simp [this]
      unfold kap
      rw [if_pos hdu, getLastD_of_getLast? hlast]
      ring
    have himg : ∑ u ∈ (Finset.Icc 1 B ×ˢ pr d B k).image
          (fun x => List.replicate x.1 (d - (k + 1)) ++ x.2), cw Q p u * kap d c0 cl u ≤
        Q p i * Gs (Q i i) B * ∑ w ∈ pr d B k, cw Q i w * kap d c0 cl w := by
      refine (Finset.sum_image_le_of_nonneg (fun u _ => hF0 u)).trans (le_of_eq ?_)
      rw [Finset.sum_product]
      rw [show Q p i * Gs (Q i i) B = ∑ x ∈ Finset.Icc 1 B, Q p i * Q i i ^ (x - 1) by
        rw [← Finset.mul_sum, sum_Icc_pow], Finset.sum_mul]
      refine Finset.sum_congr rfl (fun hh hhm => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun w hw => ?_)
      have hwne := pr_ne_nil k (by omega) w hw
      dsimp only
      rw [kap_rep_append (by omega) hh hwne, cw_append, getLastD_rep hh p
        (Finset.mem_Icc.mp hhm).1, cw_block Q p i hh (Finset.mem_Icc.mp hhm).1]
      ring
    have hIH := sum_pr Q hQ hc0 hcl k (by omega) i
    have h0 : 0 ≤ Q p i * Gs (Q i i) B := mul_nonneg (hQ p i) hG
    have hunion : ∑ u ∈ pr d B (k + 1), cw Q p u * kap d c0 cl u ≤
        ∑ u ∈ (Finset.Icc 1 B ×ˢ pr d B k).image
          (fun x => List.replicate x.1 (d - (k + 1)) ++ x.2), cw Q p u * kap d c0 cl u +
        ∑ u ∈ mt d B (k + 1), cw Q p u * kap d c0 cl u := by
      simp only [pr]
      rw [← Finset.sum_union_inter]
      have : 0 ≤ ∑ u ∈ (Finset.Icc 1 B ×ˢ pr d B k).image
          (fun x => List.replicate x.1 (d - (k + 1)) ++ x.2) ∩ mt d B (k + 1),
          cw Q p u * kap d c0 cl u := Finset.sum_nonneg (fun u _ => hF0 u)
      linarith
    have hfin : Q p i * Gs (Q i i) B * ∑ w ∈ pr d B k, cw Q i w * kap d c0 cl w +
        cl i * (Q p i * Mbar Q d B (k + 1)) ≤ Q p i * Pbar Q d B c0 cl (k + 1) := by
      have e : Q p i * Pbar Q d B c0 cl (k + 1) = Q p i * Gs (Q i i) B *
          (Q i (d - k) * Pbar Q d B c0 cl k) + cl i * (Q p i * Mbar Q d B (k + 1)) := by
        show Q p i * (Gs (Q i i) B * Q i (d - k) * Pbar Q d B c0 cl k +
          cl i * Mbar Q d B (k + 1)) = _
        ring
      rw [e]
      have := mul_le_mul_of_nonneg_left hIH h0
      linarith
    linarith

end words

end OM32

-- ===== part Cover =====
open scoped BigOperators

namespace OM32

/-! ## Coverage: every relevant excursion is a mountain prefix -/

lemma vstep_stepOK : ∀ l : List ℕ, vstep l → stepOK l
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: y :: r, h => ⟨h.1.1, vstep_stepOK (y :: r) h.2⟩

lemma vstep_right : ∀ (l1 l2 : List ℕ), vstep (l1 ++ l2) → vstep l2
  | [], _, h => h
  | [_], [], _ => trivial
  | [_], _ :: _, h => h.2
  | _ :: y :: r, l2, h => vstep_right (y :: r) l2 h.2

lemma vstep_left : ∀ (l1 l2 : List ℕ), vstep (l1 ++ l2) → vstep l1
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | _ :: y :: r, l2, h => ⟨h.1, vstep_left (y :: r) l2 h.2⟩

lemma vstep_join : ∀ (l1 : List ℕ) (x : ℕ) (l2 : List ℕ), l1 ≠ [] → vstep (l1 ++ x :: l2) →
    x ≤ l1.getLastD 0 + 1 ∧ l1.getLastD 0 ≤ x + 1
  | [], _, _, h, _ => absurd rfl h
  | [y], x, l2, _, h => by
    have := h.1
    simpa using this
  | y :: z :: r, x, l2, _, h => by
    have := vstep_join (z :: r) x l2 (by simp) h.2
    have e : (y :: z :: r).getLastD 0 = (z :: r).getLastD 0 := by simp
    rw [e]; exact this

lemma ups_append_ge : ∀ (l1 l2 : List ℕ), ups l1 + ups l2 ≤ ups (l1 ++ l2)
  | [], l2 => by simp
  | [_], [] => by simp
  | [x], y :: r => by
    show 0 + ups (y :: r) ≤ ups (x :: y :: r)
    rw [ups_cons_cons]; omega
  | x :: y :: r, l2 => by
    have := ups_append_ge (y :: r) l2
    show ups (x :: y :: r) + ups l2 ≤ ups (x :: y :: (r ++ l2))
    rw [ups_cons_cons, ups_cons_cons]
    simp only [List.cons_append] at this
    omega

lemma ups_rep_append (x y : ℕ) (t : List ℕ) : ∀ h : ℕ,
    ups (List.replicate (h + 1) x ++ y :: t) = (if y = x + 1 then 1 else 0) + ups (y :: t)
  | 0 => by simp [ups_cons_cons]
  | h + 1 => by
    have e2 : List.replicate (h + 1 + 1) x ++ y :: t = x :: (List.replicate (h + 1) x ++ y :: t) := by
      rw [List.replicate_succ]; rfl
    have e3 : List.replicate (h + 1) x ++ y :: t = x :: (List.replicate h x ++ y :: t) := by
      rw [List.replicate_succ]; rfl
    rw [e2, e3, ups_cons_cons, ← e3, ups_rep_append x y t h]
    simp

lemma split_head (x : ℕ) : ∀ u : List ℕ, u.head? = some x →
    ∃ h r, u = List.replicate (h + 1) x ++ r ∧ r.head? ≠ some x
  | [], hu => by simp at hu
  | y :: t, hu => by
    simp only [List.head?_cons, Option.some.injEq] at hu
    subst hu
    by_cases ht : t.head? = some y
    · obtain ⟨h, r, rfl, hr⟩ := split_head y t ht
      exact ⟨h + 1, r, by simp [List.replicate_succ], hr⟩
    · exact ⟨0, t, by simp, ht⟩

lemma first_split (x : ℕ) : ∀ r : List ℕ, x ∈ r → ∃ w t, r = w ++ x :: t ∧ x ∉ w
  | [], h => by simp at h
  | y :: s, h => by
    by_cases hy : y = x
    · exact ⟨[], s, by simp [hy], by simp⟩
    · have hs : x ∈ s := by
        rcases List.mem_cons.mp h with h' | h'
        · exact absurd h'.symm hy
        · exact h'
      obtain ⟨w, t, rfl, hw⟩ := first_split x s hs
      exact ⟨y :: w, t, by simp, by simp [hw, Ne.symm hy]⟩

lemma getLast?_eq_getLastD {w : List ℕ} (hw : w ≠ []) : w.getLast? = some (w.getLastD 0) := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hw]; rfl

lemma getLastD_mem {w : List ℕ} (hw : w ≠ []) : w.getLastD 0 ∈ w :=
  List.mem_of_getLast? (getLast?_eq_getLastD hw)

theorem coverage {d B : ℕ} : ∀ k, k < d → ∀ u : List ℕ, u ≠ [] →
    (∀ y ∈ u, d - k ≤ y ∧ y ≤ d) → u.head? = some (d - k) → vstep u → d ∈ u → ups u ≤ k →
    u.length ≤ B → u ∈ pr d B k ∧ (u.getLast? = some (d - k) → u ∈ mt d B k)
  | 0, _, u, hne, hlet, _, _, _, _, hlen => by
    have hrep : u = List.replicate u.length d :=
      List.eq_replicate_iff.mpr ⟨rfl, fun y hy => by have := hlet y hy; omega⟩
    have hmem : u ∈ mt d B 0 := by
      simp only [mt, Finset.mem_image, Finset.mem_Icc]
      refine ⟨u.length, ⟨?_, hlen⟩, hrep.symm⟩
      cases u with
      | nil => exact absurd rfl hne
      | cons _ _ => simp
    exact ⟨hmem, fun _ => hmem⟩
  | k + 1, hk, u, hne, hlet, hhead, hv, hdu, hups, hlen => by
    set i := d - (k + 1) with hi
    have hi1 : d - k = i + 1 := by omega
    obtain ⟨h, r, hur, hr⟩ := split_head i u hhead
    have hrne : r ≠ [] := by
      intro h'
      rw [h', List.append_nil] at hur
      rw [hur, List.mem_replicate] at hdu
      omega
    obtain ⟨y, t, rfl⟩ : ∃ y t, r = y :: t := by
      cases r with
      | nil => exact absurd rfl hrne
      | cons y t => exact ⟨y, t, rfl⟩
    have hrlet : ∀ z ∈ y :: t, z ∈ u := fun z hz => by rw [hur]; exact List.mem_append_right _ hz
    have hy1 := hlet y (hrlet y (by simp))
    have hyi : y ≠ i := fun h' => hr (by rw [h']; rfl)
    have hv' : vstep (List.replicate (h + 1) i ++ y :: t) := hur ▸ hv
    have hjoin := vstep_join (List.replicate (h + 1) i) y t (by simp) hv'
    rw [getLastD_rep (h + 1) 0 (by omega)] at hjoin
    have hy : y = i + 1 := by omega
    have hupsu : ups u = 1 + ups (y :: t) := by rw [hur, ups_rep_append, if_pos hy]
    have hvr : vstep (y :: t) := vstep_right _ _ hv'
    have hdr : d ∈ y :: t := by
      rw [hur, List.mem_append, List.mem_replicate] at hdu
      rcases hdu with ⟨_, h'⟩ | h'
      · omega
      · exact h'
    have hlu := congrArg List.length hur
    simp only [List.length_append, List.length_replicate, List.length_cons] at hlu
    have hhB : h + 1 ≤ B := by omega
    by_cases hir : i ∈ y :: t
    · obtain ⟨w, t', hwt, hiw⟩ := first_split i (y :: t) hir
      have hwne : w ≠ [] := by
        intro h'
        rw [h', List.nil_append] at hwt
        simp only [List.cons.injEq] at hwt
        omega
      have hlwt := congrArg List.length hwt
      simp only [List.length_append, List.length_cons] at hlwt
      have hwlet : ∀ z ∈ w, d - k ≤ z ∧ z ≤ d := by
        intro z hz
        have := hlet z (hrlet z (by rw [hwt]; exact List.mem_append_left _ hz))
        have hzi : z ≠ i := fun h' => hiw (h' ▸ hz)
        omega
      have hwhead : w.head? = some (d - k) := by
        cases w with
        | nil => exact absurd rfl hwne
        | cons w0 w' =>
          simp only [List.cons_append, List.cons.injEq] at hwt
          rw [List.head?_cons, ← hwt.1, hy, hi1]
      have hvwt : vstep (w ++ i :: t') := hwt ▸ hvr
      have hvw : vstep w := vstep_left w (i :: t') hvwt
      have hwj := vstep_join w i t' hwne hvwt
      have hwlast : w.getLast? = some (d - k) := by
        rw [getLast?_eq_getLastD hwne]
        have := hwlet _ (getLastD_mem hwne)
        congr 1
        omega
      have hups_split : ups w + ups (i :: t') ≤ ups (y :: t) := by
        rw [hwt]; exact ups_append_ge w (i :: t')
      have hsit : stepOK (i :: t') := vstep_stepOK _ (vstep_right w _ hvwt)
      have hdw : d ∈ w := by
        by_contra hdw
        have hd2 : d ∈ i :: t' := by
          rw [hwt, List.mem_append] at hdr
          rcases hdr with h' | h'
          · exact absurd h' hdw
          · exact h'
        have := ups_ge_of_mem i t' hsit d hd2
        omega
      have hupsw : k ≤ ups w := by
        obtain ⟨w0, w', rfl⟩ : ∃ w0 w', w = w0 :: w' := by
          cases w with
          | nil => exact absurd rfl hwne
          | cons w0 w' => exact ⟨w0, w', rfl⟩
        have hw0 : w0 = d - k := by simpa using hwhead
        have := ups_ge_of_mem w0 w' (vstep_stepOK _ hvw) d hdw
        omega
      have ht' : t' = List.replicate t'.length i := by
        rw [List.eq_replicate_iff]
        refine ⟨rfl, fun z hz => ?_⟩
        have h1 := ups_ge_of_mem i t' hsit z (by simp [hz])
        have h2 := hlet z (hrlet z (by rw [hwt]; simp [hz]))
        omega
      have hIH := coverage (B := B) k (by omega) w hwne hwlet hwhead hvw hdw (by omega) (by omega)
      have hwm : w ∈ mt d B k := hIH.2 hwlast
      have hum : u ∈ mt d B (k + 1) := by
        simp only [mt, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
        refine ⟨⟨⟨h + 1, w⟩, t'.length + 1⟩, ⟨⟨⟨show 1 ≤ h + 1 by omega, hhB⟩, hwm⟩,
          show 1 ≤ t'.length + 1 by omega, show t'.length + 1 ≤ B by omega⟩, ?_⟩
        rw [← hi]
        conv_rhs => rw [hur, hwt, ht']
        simp [List.replicate_succ, List.append_assoc]
      exact ⟨by simp only [pr, Finset.mem_union]; exact Or.inr hum, fun _ => hum⟩
    · have hrlet' : ∀ z ∈ y :: t, d - k ≤ z ∧ z ≤ d := by
        intro z hz
        have := hlet z (hrlet z hz)
        have hzi : z ≠ i := fun h' => hir (h' ▸ hz)
        omega
      have hIH := coverage (B := B) k (by omega) (y :: t) (by simp) hrlet' (by simp [hy, hi1]) hvr hdr
        (by omega) (by simp only [List.length_cons]; omega)
      refine ⟨?_, fun hlast => ?_⟩
      · simp only [pr, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
        refine Or.inl ⟨⟨h + 1, y :: t⟩, ⟨⟨show 1 ≤ h + 1 by omega, hhB⟩, hIH.1⟩, ?_⟩
        rw [← hi]; exact hur.symm
      · exfalso
        rw [hur, List.getLast?_append_of_ne_nil _ (by simp)] at hlast
        exact hir (List.mem_of_getLast? hlast)

/-- The excursions reaching `d` with the minimal number of up-steps are mountain prefixes. -/
theorem cover_S {d n : ℕ} (hd : 1 ≤ d) (u : List ℕ) (hne : u ≠ []) (hlet : ∀ y ∈ u, y ≠ 0 ∧ y ≤ d)
    (hlen : u.length ≤ n) (hv : vstep (0 :: u)) (hdu : d ∈ u) (hups : ups (0 :: u) ≤ d) :
    u ∈ pr d n (d - 1) := by
  obtain ⟨y, t, rfl⟩ : ∃ y t, u = y :: t := by
    cases u with
    | nil => exact absurd rfl hne
    | cons y t => exact ⟨y, t, rfl⟩
  have hy1 : y = 1 := by
    have := hv.1.1
    have := (hlet y (by simp)).1
    omega
  subst hy1
  rw [ups_cons_cons, if_pos rfl] at hups
  exact (coverage (d - 1) (by omega) (1 :: t) (by simp)
    (fun z hz => by have := hlet z hz; omega) (by simp; omega) hv.2 hdu (by omega) hlen).1

end OM32

-- ===== part Sums =====
open scoped BigOperators

namespace OM32

open OMA.S_arxiv_2609_27836

/-- Kernel tilted by a weight on the target letter. -/
def tk (P : ℕ → ℕ → ℝ) (φ : ℕ → ℝ) : ℕ → ℕ → ℝ := fun x y => P x y * φ y

lemma cw_tilt (P : ℕ → ℕ → ℝ) (φ : ℕ → ℝ) : ∀ (p : ℕ) (u : List ℕ),
    cw P p u * (u.map φ).prod = cw (tk P φ) p u
  | p, [] => by simp
  | p, y :: r => by
    rw [cw_cons, cw_cons, List.map_cons, List.prod_cons, ← cw_tilt P φ y r]
    simp only [tk]
    ring

lemma prod_map_sq (xs : ℕ → ℝ) : ∀ u : List ℕ,
    (u.map (fun y => xs y ^ 2)).prod = (u.map xs).prod ^ 2
  | [] => by simp
  | y :: r => by
    rw [List.map_cons, List.prod_cons, prod_map_sq xs r, List.map_cons, List.prod_cons]; ring

lemma prod_map_smul (ϑ : ℝ) (φ : ℕ → ℝ) : ∀ u : List ℕ,
    (u.map (fun y => ϑ * φ y)).prod = ϑ ^ u.length * (u.map φ).prod
  | [] => by simp
  | y :: r => by
    rw [List.map_cons, List.prod_cons, prod_map_smul ϑ φ r, List.map_cons, List.prod_cons,
      List.length_cons, pow_succ]
    ring

section sums

variable {d N : ℕ} {a e h : ℝ} {xs : ℕ → ℝ}

/-- Last-letter weights of the energy bound. -/
noncomputable def clx (xs : ℕ → ℝ) (j : ℕ) : ℝ := (xs j - 1) ^ 2 / xs j ^ 2

lemma clx_nonneg (xs : ℕ → ℝ) (j : ℕ) : 0 ≤ clx xs j := by unfold clx; positivity

lemma Dsq_le (hxs : ∀ i, 1 ≤ xs i) {ϑ : ℝ} (hϑ : 1 ≤ ϑ) {u : List ℕ} (hu : u ≠ []) :
    (fL d N xs u.dropLast - fL d N xs u) ^ 2 ≤
      kap d 1 (clx xs) u * (u.map (fun y => xs y ^ 2)).prod +
      (ϑ ^ (N + 1))⁻¹ * (u.map (fun y => ϑ * xs y ^ 2)).prod := by
  have hprod : (u.map xs).prod = (u.dropLast.map xs).prod * xs (u.getLastD 0) := prod_dropLast xs hu
  set u' := u.dropLast with hu'
  set j := u.getLastD 0 with hj
  have hX' : 0 < (u'.map xs).prod := List.prod_pos (fun x hx => by
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; linarith [hxs y])
  have hxj : 1 ≤ xs j := hxs j
  set X := (u'.map xs).prod with hX
  have hz : (u.map (fun y => xs y ^ 2)).prod = (X * xs j) ^ 2 := by rw [prod_map_sq, hprod]
  have hϑ0 : 0 < ϑ := by linarith
  have hθprod : (u.map (fun y => ϑ * xs y ^ 2)).prod = ϑ ^ u.length * (X * xs j) ^ 2 := by
    rw [prod_map_smul, hz]
  have hsecond : 0 ≤ (ϑ ^ (N + 1))⁻¹ * (u.map (fun y => ϑ * xs y ^ 2)).prod := by
    rw [hθprod]; positivity
  have hfu : fL d N xs u = 0 ∨ fL d N xs u = X * xs j := by
    unfold fL; split_ifs
    · right; exact hprod
    · left; rfl
  by_cases hdu' : d ∈ u'
  · have hk : kap d 1 (clx xs) u = (xs j - 1) ^ 2 / xs j ^ 2 := by
      unfold kap clx; rw [if_pos hdu']
    rw [hk, hz]
    have hxj0 : 0 < xs j := by linarith
    by_cases hbox : ∀ i ∈ Finset.Icc 1 d, u.count i ≤ N
    · have hbox' : ∀ i ∈ Finset.Icc 1 d, u'.count i ≤ N := fun i hi =>
        le_trans ((List.dropLast_sublist u).count_le i) (hbox i hi)
      have e1 : fL d N xs u = X * xs j := by
        unfold fL; rw [if_pos ⟨hbox, List.mem_of_mem_dropLast hdu'⟩, hprod]
      have e2 : fL d N xs u' = X := by unfold fL; rw [if_pos ⟨hbox', hdu'⟩]
      rw [e1, e2]
      have : (X - X * xs j) ^ 2 = (xs j - 1) ^ 2 / xs j ^ 2 * (X * xs j) ^ 2 := by
        field_simp; ring
      rw [this]; linarith
    · have e1 : fL d N xs u = 0 := by unfold fL; rw [if_neg (fun h' => hbox h'.1)]
      rw [e1, sub_zero]
      push_neg at hbox
      obtain ⟨i, _, hcnt⟩ := hbox
      have hlen : N + 1 ≤ u.length := le_trans hcnt List.count_le_length
      have hfu' : fL d N xs u' = 0 ∨ fL d N xs u' = X := by
        unfold fL; split_ifs
        · right; rfl
        · left; rfl
      have hfirst : 0 ≤ (xs j - 1) ^ 2 / xs j ^ 2 * (X * xs j) ^ 2 := by positivity
      rcases hfu' with h0 | h1
      · rw [h0]
        have : (0 : ℝ) ^ 2 = 0 := by norm_num
        rw [this]; linarith
      · rw [h1, hθprod]
        have hϑ1 : 1 ≤ (ϑ ^ (N + 1))⁻¹ * ϑ ^ u.length := by
          rw [inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
          exact pow_le_pow_right₀ hϑ hlen
        have hx2 : X ^ 2 ≤ (X * xs j) ^ 2 := by
          have : X ^ 2 * 1 ≤ X ^ 2 * xs j ^ 2 :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hxj) (sq_nonneg X)
          nlinarith
        have : (X * xs j) ^ 2 ≤ (ϑ ^ (N + 1))⁻¹ * (ϑ ^ u.length * (X * xs j) ^ 2) := by
          rw [← mul_assoc]
          have := mul_le_mul_of_nonneg_right hϑ1 (sq_nonneg (X * xs j))
          linarith
        linarith
  · have hk : kap d 1 (clx xs) u = 1 := by unfold kap; rw [if_neg hdu']
    rw [hk, hz, fL_zero_of_not_mem hdu', zero_sub, neg_sq, one_mul]
    rcases hfu with h0 | h1
    · rw [h0]
      have : (0 : ℝ) ^ 2 = 0 := by norm_num
      rw [this]; positivity
    · rw [h1]; linarith

lemma Pn_tk_nonneg (hp : Prm a e h) {φ : ℕ → ℝ} (hφ : ∀ i, 0 ≤ φ i) (i j : ℕ) :
    0 ≤ tk (Pn d a e h) φ i j := mul_nonneg (hp.P0 i j) (hφ j)

/-- Main energy term, bounded by the prefix recursions. -/
theorem energy_main (hp : Prm a e h) (hd : 1 ≤ d) (hxs : ∀ i, 1 ≤ xs i) {ϑ : ℝ} (hϑ : 1 ≤ ϑ)
    (n : ℕ) :
    ∑ u ∈ pr d n (d - 1), Gu d N a e h xs u ≤
      tk (Pn d a e h) (fun y => xs y ^ 2) 0 1 *
          Pbar (tk (Pn d a e h) (fun y => xs y ^ 2)) d n 1 (clx xs) (d - 1) +
        (ϑ ^ (N + 1))⁻¹ * (tk (Pn d a e h) (fun y => ϑ * xs y ^ 2) 0 1 *
          Pbar (tk (Pn d a e h) (fun y => ϑ * xs y ^ 2)) d n 1 (fun _ => 1) (d - 1)) := by
  set Q := tk (Pn d a e h) (fun y => xs y ^ 2) with hQ
  set Q' := tk (Pn d a e h) (fun y => ϑ * xs y ^ 2) with hQ'
  have hz0 : ∀ i, 0 ≤ xs i ^ 2 := fun i => sq_nonneg _
  have hϑz0 : ∀ i, 0 ≤ ϑ * xs i ^ 2 := fun i => mul_nonneg (by linarith) (sq_nonneg _)
  have hQ0 : ∀ i j, 0 ≤ Q i j := Pn_tk_nonneg hp hz0
  have hQ'0 : ∀ i j, 0 ≤ Q' i j := Pn_tk_nonneg hp hϑz0
  have hd1 : d - (d - 1) = 1 := by omega
  have hS1 := sum_pr (d := d) (B := n) Q hQ0 zero_le_one (clx_nonneg xs) (d - 1) (by omega) 0
  have hS2 := sum_pr (d := d) (B := n) Q' hQ'0 zero_le_one (fun _ => zero_le_one) (d - 1) (by omega) 0
  rw [hd1] at hS1 hS2
  have hk1 : ∀ u, kap d 1 (fun _ => (1 : ℝ)) u = 1 := by
    intro u; unfold kap; split_ifs <;> rfl
  simp only [hk1, mul_one] at hS2
  have hpt : ∀ u ∈ pr d n (d - 1), Gu d N a e h xs u ≤
      cw Q 0 u * kap d 1 (clx xs) u + (ϑ ^ (N + 1))⁻¹ * cw Q' 0 u := by
    intro u hu
    have hne := pr_ne_nil (d - 1) (by omega) u hu
    have hD := Dsq_le (d := d) (N := N) hxs hϑ hne
    have hc := cw_nonneg (hp.P0 (d := d) (a := a) (e := e) (h := h)) 0 u
    unfold Gu
    calc cw (Pn d a e h) 0 u * (fL d N xs u.dropLast - fL d N xs u) ^ 2
        ≤ cw (Pn d a e h) 0 u * (kap d 1 (clx xs) u * (u.map (fun y => xs y ^ 2)).prod +
            (ϑ ^ (N + 1))⁻¹ * (u.map (fun y => ϑ * xs y ^ 2)).prod) :=
          mul_le_mul_of_nonneg_left hD hc
      _ = (cw (Pn d a e h) 0 u * (u.map (fun y => xs y ^ 2)).prod) * kap d 1 (clx xs) u +
            (ϑ ^ (N + 1))⁻¹ * (cw (Pn d a e h) 0 u * (u.map (fun y => ϑ * xs y ^ 2)).prod) := by
          ring
      _ = cw Q 0 u * kap d 1 (clx xs) u + (ϑ ^ (N + 1))⁻¹ * cw Q' 0 u := by
          rw [cw_tilt, cw_tilt]
  calc ∑ u ∈ pr d n (d - 1), Gu d N a e h xs u
      ≤ ∑ u ∈ pr d n (d - 1), (cw Q 0 u * kap d 1 (clx xs) u + (ϑ ^ (N + 1))⁻¹ * cw Q' 0 u) :=
        Finset.sum_le_sum hpt
    _ = ∑ u ∈ pr d n (d - 1), cw Q 0 u * kap d 1 (clx xs) u +
          (ϑ ^ (N + 1))⁻¹ * ∑ u ∈ pr d n (d - 1), cw Q' 0 u := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
        have hinv : 0 ≤ (ϑ ^ (N + 1))⁻¹ := by positivity
        have := mul_le_mul_of_nonneg_left hS2 hinv
        linarith

/-- Main variance term equals the mountain recursion. -/
theorem var_main (hd : 1 ≤ d) (hxs0 : xs 0 = 1) {B : ℕ} (hBN : 2 * B ≤ N) :
    ∑ u ∈ mt d B (d - 1), cw (Pn d a e h) 0 u * fL d N xs u ^ 2 =
      tk (Pn d a e h) (fun y => xs y ^ 2) 0 1 * Mbar (tk (Pn d a e h) (fun y => xs y ^ 2)) d B (d - 1) := by
  have hd1 : d - (d - 1) = 1 := by omega
  have hs := sum_mt (d := d) (B := B) (tk (Pn d a e h) (fun y => xs y ^ 2)) (d - 1) (by omega) 0
  rw [hd1] at hs
  rw [← hs]
  refine Finset.sum_congr rfl (fun u hu => ?_)
  obtain ⟨_, _, _, _, hdu, _, hcnt⟩ := mt_props (d - 1) (by omega) u hu
  have hf : fL d N xs u = (u.map xs).prod := by
    unfold fL
    rw [if_pos ⟨fun i _ => le_trans (hcnt i) hBN, hdu⟩]
  rw [hf, ← prod_map_sq, cw_tilt]

/-- The windowed ratio is bounded by any energy upper bound over any variance lower bound. -/
theorem ratio_le (hp : Prm a e h) (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) (heδ : e = δ ^ 2)
    (hgap : 0 < a - (d + 1) * δ) {n : ℕ} (f : Counts (d + 1) → ℝ) {Ve Ee : ℝ} (hV : 0 < Ve)
    (hVle : Ve ≤ windowVariance n (PM d a e h) (piv d a e h) f)
    (hEle : windowEnergy n (PM d a e h) (piv d a e h) f ≤ Ee) :
    (n : ℝ) * projectedGap n (PM d a e h) (piv d a e h) / baseGap (PM d a e h) (piv d a e h) ≤
      n * Ee / (Ve * (a - (d + 1) * δ)) := by
  have hVpos : 0 < windowVariance n (PM d a e h) (piv d a e h) f := lt_of_lt_of_le hV hVle
  have hpw : ∀ w : Fin (n + 1) → Fin (d + 1), 0 ≤ pathWeight (PM d a e h) (piv d a e h) w := by
    intro w
    unfold pathWeight
    exact mul_nonneg (piv_pos hp.ha hp.he hp.hh _).le
      (Finset.prod_nonneg (fun i _ => hp.P0 _ _))
  have hEn : ∀ g : Counts (d + 1) → ℝ, 0 ≤ windowEnergy n (PM d a e h) (piv d a e h) g := by
    intro g
    unfold windowEnergy
    exact div_nonneg (Finset.sum_nonneg (fun w _ => mul_nonneg (hpw w) (sq_nonneg _))) two_pos.le
  have hpg : projectedGap n (PM d a e h) (piv d a e h) ≤
      windowEnergy n (PM d a e h) (piv d a e h) f / windowVariance n (PM d a e h) (piv d a e h) f := by
    unfold projectedGap
    rw [if_pos ⟨f, hVpos⟩]
    apply csInf_le
    · refine ⟨0, fun r hr => ?_⟩
      obtain ⟨g, hg, rfl⟩ := hr
      exact div_nonneg (hEn g) hg.le
    · exact ⟨f, hVpos, rfl⟩
  have hpg0 : 0 ≤ projectedGap n (PM d a e h) (piv d a e h) := by
    unfold projectedGap
    rw [if_pos ⟨f, hVpos⟩]
    refine le_csInf ?_ ?_
    · exact ⟨_, f, hVpos, rfl⟩
    rintro r ⟨g, hg, rfl⟩
    exact div_nonneg (hEn g) hg.le
  have hbg := baseGap_ge hd hp.ha hp.ha1 hp.he hp.hh hp.hh1 hp.hae δ hδ heδ hgap.le
  have hEe : 0 ≤ Ee := le_trans (hEn f) hEle
  have hq : windowEnergy n (PM d a e h) (piv d a e h) f / windowVariance n (PM d a e h) (piv d a e h) f ≤
      Ee / Ve := div_le_div₀ hEe hEle hV hVle
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc (n : ℝ) * projectedGap n (PM d a e h) (piv d a e h) / baseGap (PM d a e h) (piv d a e h)
      ≤ (n : ℝ) * projectedGap n (PM d a e h) (piv d a e h) / (a - (d + 1) * δ) :=
        div_le_div_of_nonneg_left (mul_nonneg hn0 hpg0) hgap hbg
    _ ≤ (n : ℝ) * (Ee / Ve) / (a - (d + 1) * δ) := by
        apply div_le_div_of_nonneg_right _ hgap.le
        exact mul_le_mul_of_nonneg_left (hpg.trans hq) hn0
    _ = n * Ee / (Ve * (a - (d + 1) * δ)) := by
        field_simp

end sums

end OM32

-- ===== part Analysis =====
open scoped BigOperators Topology

namespace OM32

open OMA.S_arxiv_2609_27836 Filter

/-! ### Closed recursions for the word sums -/

noncomputable def MM (a : ℝ) (z G : ℕ → ℝ) (d : ℕ) : ℕ → ℝ
  | 0 => G d
  | k + 1 => a * z (d - (k + 1)) * z (d - k) * G (d - (k + 1)) ^ 2 * MM a z G d k

noncomputable def PP (a : ℝ) (z G cl : ℕ → ℝ) (d : ℕ) : ℕ → ℝ
  | 0 => 1 + cl d * ((1 - a) * z d * G d)
  | k + 1 => G (d - (k + 1)) * z (d - k) * PP a z G cl d k + cl (d - (k + 1)) * MM a z G d (k + 1)

/-- Geometric sums of the diagonal holding weights. -/
noncomputable def Ge (a e : ℝ) (z : ℕ → ℝ) (d B : ℕ) (i : ℕ) : ℝ :=
  Gs ((1 - a - (if i = d then 0 else e)) * z i) B

/-- Their limits. -/
noncomputable def Ginf (a : ℝ) (z : ℕ → ℝ) (i : ℕ) : ℝ := (1 - (1 - a) * z i)⁻¹

section rec

variable {d : ℕ} {a e h : ℝ}

lemma Mbar_eq (hd : 1 ≤ d) (z : ℕ → ℝ) (B : ℕ) : ∀ k, k < d →
    Mbar (tk (Pn d a e h) z) d B k = e ^ k * MM a z (Ge a e z d B) d k
  | 0, _ => by
    rw [Mbar, MM]
    unfold Ge tk
    rw [if_pos rfl, Pn_diag_d hd, pow_zero, one_mul, sub_zero]
  | k + 1, hk => by
    have ih := Mbar_eq hd z B k (by omega)
    rw [Mbar, MM, ih]
    obtain ⟨i, hi⟩ : ∃ i, i = d - (k + 1) := ⟨_, rfl⟩
    have hdk : d - k = i + 1 := by omega
    have hi1 : 1 ≤ i := by omega
    have hid : i < d := by omega
    have hne : i ≠ d := by omega
    rw [← hi, hdk]
    unfold tk Ge
    rw [if_neg hne, Pn_down, Pn_up hi1 hid, Pn_diag_lt hi1 hid]
    ring

lemma Pbar_eq (hd : 1 ≤ d) (z cl : ℕ → ℝ) (B : ℕ) : ∀ k, k < d →
    Pbar (tk (Pn d a e h) z) d B 1 cl k = e ^ k * PP a z (Ge a e z d B) cl d k
  | 0, _ => by
    rw [Pbar, PP]
    unfold Ge tk
    rw [if_pos rfl, Pn_diag_d hd, pow_zero, one_mul, sub_zero]
  | k + 1, hk => by
    have ih := Pbar_eq hd z cl B k (by omega)
    have hm := Mbar_eq (a := a) (e := e) (h := h) hd z B (k + 1) hk
    rw [Pbar, PP, ih, hm]
    obtain ⟨i, hi⟩ : ∃ i, i = d - (k + 1) := ⟨_, rfl⟩
    have hdk : d - k = i + 1 := by omega
    have hi1 : 1 ≤ i := by omega
    have hid : i < d := by omega
    have hne : i ≠ d := by omega
    rw [← hi, hdk]
    unfold tk Ge
    rw [if_neg hne, Pn_up hi1 hid, Pn_diag_lt hi1 hid]
    ring

end rec

section mono

variable {d : ℕ} {a : ℝ} {z G G' cl : ℕ → ℝ}

lemma MM_nonneg (ha : 0 ≤ a) (hz : ∀ i, 0 ≤ z i) (hG : ∀ i, 0 ≤ G i) :
    ∀ k, 0 ≤ MM a z G d k
  | 0 => hG d
  | k + 1 => by
    rw [MM]
    have := MM_nonneg ha hz hG k
    have := hz (d - (k + 1)); have := hz (d - k)
    positivity

lemma MM_pos (ha : 0 < a) (hz : ∀ i, 0 < z i) (hG : ∀ i, 0 < G i) :
    ∀ k, 0 < MM a z G d k
  | 0 => hG d
  | k + 1 => by
    rw [MM]
    have := MM_pos ha hz hG k
    have := hz (d - (k + 1)); have := hz (d - k); have := hG (d - (k + 1))
    positivity

lemma MM_mono (ha : 0 ≤ a) (hz : ∀ i, 0 ≤ z i) (hG : ∀ i, 0 ≤ G i) (hGG : ∀ i, G i ≤ G' i) :
    ∀ k, MM a z G d k ≤ MM a z G' d k
  | 0 => hGG d
  | k + 1 => by
    rw [MM, MM]
    have ih := MM_mono ha hz hG hGG k
    have h0 := MM_nonneg (d := d) ha hz hG k
    have hc : 0 ≤ a * z (d - (k + 1)) * z (d - k) :=
      mul_nonneg (mul_nonneg ha (hz _)) (hz _)
    have hsq : G (d - (k + 1)) ^ 2 ≤ G' (d - (k + 1)) ^ 2 :=
      pow_le_pow_left₀ (hG _) (hGG _) 2
    have h1 : a * z (d - (k + 1)) * z (d - k) * G (d - (k + 1)) ^ 2 ≤
        a * z (d - (k + 1)) * z (d - k) * G' (d - (k + 1)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq hc
    exact mul_le_mul h1 ih h0 (le_trans (mul_nonneg hc (sq_nonneg _)) h1)

lemma PP_nonneg (ha : 0 ≤ a) (ha1 : a ≤ 1) (hz : ∀ i, 0 ≤ z i) (hG : ∀ i, 0 ≤ G i)
    (hcl : ∀ i, 0 ≤ cl i) : ∀ k, 0 ≤ PP a z G cl d k
  | 0 => by
    rw [PP]
    have : 0 ≤ cl d * ((1 - a) * z d * G d) :=
      mul_nonneg (hcl d) (mul_nonneg (mul_nonneg (by linarith) (hz d)) (hG d))
    linarith
  | k + 1 => by
    rw [PP]
    have := PP_nonneg ha ha1 hz hG hcl k
    have := MM_nonneg (d := d) ha hz hG (k + 1)
    have := hcl (d - (k + 1)); have := hz (d - k); have := hG (d - (k + 1))
    positivity

lemma PP_mono (ha : 0 ≤ a) (ha1 : a ≤ 1) (hz : ∀ i, 0 ≤ z i) (hG : ∀ i, 0 ≤ G i)
    (hGG : ∀ i, G i ≤ G' i) (hcl : ∀ i, 0 ≤ cl i) : ∀ k, PP a z G cl d k ≤ PP a z G' cl d k
  | 0 => by
    rw [PP, PP]
    have : 0 ≤ cl d * ((1 - a) * z d) := mul_nonneg (hcl d) (mul_nonneg (by linarith) (hz d))
    have := mul_le_mul_of_nonneg_left (hGG d) this
    nlinarith
  | k + 1 => by
    rw [PP, PP]
    have ih := PP_mono ha ha1 hz hG hGG hcl k
    have hP0 := PP_nonneg (d := d) ha ha1 hz hG hcl k
    have hM := MM_mono (d := d) ha hz hG hGG (k + 1)
    have h1 : G (d - (k + 1)) * z (d - k) ≤ G' (d - (k + 1)) * z (d - k) :=
      mul_le_mul_of_nonneg_right (hGG _) (hz _)
    have h2 : G (d - (k + 1)) * z (d - k) * PP a z G cl d k ≤
        G' (d - (k + 1)) * z (d - k) * PP a z G' cl d k :=
      mul_le_mul h1 ih hP0 (le_trans (mul_nonneg (hG _) (hz _)) h1)
    have h3 := mul_le_mul_of_nonneg_left hM (hcl (d - (k + 1)))
    linarith

end mono

/-! ### Geometric sums -/

lemma Gs_nonneg {r : ℝ} (hr : 0 ≤ r) (B : ℕ) : 0 ≤ Gs r B :=
  Finset.sum_nonneg (fun j _ => pow_nonneg hr j)

lemma one_le_Gs {r : ℝ} (hr : 0 ≤ r) {B : ℕ} (hB : 1 ≤ B) : 1 ≤ Gs r B := by
  unfold Gs
  obtain ⟨c, rfl⟩ : ∃ c, B = c + 1 := ⟨B - 1, by omega⟩
  rw [Finset.sum_range_succ']
  have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.range c) => pow_nonneg hr (j + 1))
  simp only [pow_zero]
  linarith

lemma Gs_mono {r r' : ℝ} (hr : 0 ≤ r) (hrr : r ≤ r') (B : ℕ) : Gs r B ≤ Gs r' B :=
  Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ hr hrr j)

lemma Gs_le_inv {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (B : ℕ) : Gs r B ≤ (1 - r)⁻¹ :=
  sum_le_hasSum (Finset.range B) (fun j _ => pow_nonneg hr j) (hasSum_geometric_of_lt_one hr hr1)

lemma Gs_tendsto {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun B => Gs r B) atTop (𝓝 (1 - r)⁻¹) :=
  (hasSum_geometric_of_lt_one hr hr1).tendsto_sum_nat

lemma Gs_cont (B : ℕ) : Continuous (fun r : ℝ => Gs r B) := by
  unfold Gs
  exact continuous_finsetSum _ (fun j _ => continuous_pow j)

lemma Ge_nonneg {a e : ℝ} {z : ℕ → ℝ} (hz : ∀ i, 0 ≤ z i) (hae : a + e ≤ 1) (he : 0 ≤ e)
    (d B i : ℕ) : 0 ≤ Ge a e z d B i := by
  unfold Ge
  apply Gs_nonneg
  apply mul_nonneg _ (hz i)
  split_ifs <;> linarith

lemma Ge_le_Ginf {a e : ℝ} {z : ℕ → ℝ} (hz : ∀ i, 0 ≤ z i) (hae : a + e ≤ 1) (he : 0 ≤ e)
    (hr : ∀ i, (1 - a) * z i < 1) (d B i : ℕ) : Ge a e z d B i ≤ Ginf a z i := by
  unfold Ge Ginf
  have h0 : 0 ≤ (1 - a - (if i = d then 0 else e)) * z i := by
    apply mul_nonneg _ (hz i); split_ifs <;> linarith
  have h1 : (1 - a - (if i = d then 0 else e)) * z i ≤ (1 - a) * z i := by
    apply mul_le_mul_of_nonneg_right _ (hz i); split_ifs <;> linarith
  exact (Gs_mono h0 h1 B).trans (Gs_le_inv (h0.trans h1) (hr i) B)

lemma Ginf_pos {a : ℝ} {z : ℕ → ℝ} (hr : ∀ i, (1 - a) * z i < 1) (i : ℕ) : 0 < Ginf a z i := by
  unfold Ginf; have := hr i; apply inv_pos.mpr; linarith

lemma Ge_tendsto {a : ℝ} {z : ℕ → ℝ} (hz : ∀ i, 0 ≤ z i) (ha1 : a ≤ 1)
    (hr : ∀ i, (1 - a) * z i < 1) (d i : ℕ) :
    Tendsto (fun B => Ge a 0 z d B i) atTop (𝓝 (Ginf a z i)) := by
  unfold Ge Ginf
  have : (1 - a - (if i = d then (0 : ℝ) else 0)) = 1 - a := by split_ifs <;> ring
  rw [this]
  exact Gs_tendsto (mul_nonneg (by linarith) (hz i)) (hr i)

lemma Ge_cont {a : ℝ} {z : ℕ → ℝ} (d B i : ℕ) :
    Continuous (fun t : ℝ => Ge a (t ^ 2) z d B i) := by
  by_cases hi : i = d
  · simp only [Ge, if_pos hi]; exact continuous_const
  · simp only [Ge, if_neg hi]; exact (Gs_cont B).comp (by fun_prop)

section lim

variable {d : ℕ} {a : ℝ} {z : ℕ → ℝ}

lemma MM_tendsto {β : Type*} {l : Filter β} {G : β → ℕ → ℝ} {G0 : ℕ → ℝ}
    (hG : ∀ i, Tendsto (fun b => G b i) l (𝓝 (G0 i))) :
    ∀ k, Tendsto (fun b => MM a z (G b) d k) l (𝓝 (MM a z G0 d k))
  | 0 => hG d
  | k + 1 => by
    simp only [MM]
    exact (tendsto_const_nhds.mul ((hG _).pow 2)).mul (MM_tendsto hG k)

lemma MM_cont {G : ℝ → ℕ → ℝ} (hG : ∀ i, Continuous (fun t => G t i)) :
    ∀ k, Continuous (fun t => MM a z (G t) d k)
  | 0 => hG d
  | k + 1 => by
    simp only [MM]
    exact (continuous_const.mul ((hG _).pow 2)).mul (MM_cont hG k)

end lim

/-! ### The scalar recursion -/

noncomputable def gg (ρ θ : ℝ) : ℕ → ℝ
  | 0 => 1 / (1 + ρ) ^ 2 + 2 * ρ ^ 2 * θ
  | k + 1 => (gg ρ θ k * (1 - 2 * ρ ^ 2 * upperBound k - ρ ^ 2 * (1 - ρ ^ 2) * upperBound k ^ 2) +
      upperBound k ^ 2) / (1 + (1 - ρ ^ 2) * upperBound k) ^ 2

lemma upperBound_succ (k : ℕ) : upperBound (k + 1) = upperBound k * (1 - upperBound k) := rfl

lemma upperBound_bounds : ∀ k, 0 ≤ upperBound k ∧ upperBound k ≤ 1 / 4
  | 0 => by
    have : upperBound 0 = 1 / 4 := rfl
    rw [this]; norm_num
  | k + 1 => by
    obtain ⟨h0, h1⟩ := upperBound_bounds k
    rw [upperBound_succ]
    constructor
    · apply mul_nonneg h0; linarith
    · nlinarith [sq_nonneg (upperBound k - 1 / 2)]

/-- Level values of the test function. -/
noncomputable def xv (ρ θ : ℝ) (d i : ℕ) : ℝ :=
  if i = 0 then 1 else if i = d then 1 / ρ - θ * (1 - ρ ^ 2) ^ 2
  else 1 + (1 - ρ ^ 2) * upperBound (d - 1 - i)

lemma gg_cont (θ : ℝ) : ∀ k, ContinuousAt (fun ρ => gg ρ θ k) 1
  | 0 => by
    simp only [gg]
    have h1 : ContinuousAt (fun ρ : ℝ => (1 + ρ) ^ 2) 1 := by fun_prop
    have h2 : ContinuousAt (fun ρ : ℝ => 1 / (1 + ρ) ^ 2) 1 :=
      continuousAt_const.div h1 (by norm_num)
    exact h2.add (by fun_prop)
  | k + 1 => by
    simp only [gg]
    have ih := gg_cont θ k
    have hn : ContinuousAt (fun ρ : ℝ => gg ρ θ k * (1 - 2 * ρ ^ 2 * upperBound k -
        ρ ^ 2 * (1 - ρ ^ 2) * upperBound k ^ 2) + upperBound k ^ 2) 1 :=
      (ih.mul (by fun_prop)).add continuousAt_const
    have hd : ContinuousAt (fun ρ : ℝ => (1 + (1 - ρ ^ 2) * upperBound k) ^ 2) 1 := by fun_prop
    exact hn.div hd (by norm_num)

lemma gg_one {θ : ℝ} (hθ : 0 ≤ θ) : ∀ k, gg 1 θ k ≤ upperBound k + 2 * θ
  | 0 => by
    have : upperBound 0 = 1 / 4 := rfl
    simp only [gg, this]; norm_num
  | k + 1 => by
    have ih := gg_one hθ k
    obtain ⟨h0, h1⟩ := upperBound_bounds k
    have e : gg 1 θ (k + 1) = gg 1 θ k * (1 - 2 * upperBound k) + upperBound k ^ 2 := by
      simp only [gg]; ring
    rw [e, upperBound_succ]
    have hy : 0 ≤ 1 - 2 * upperBound k := by linarith
    have := mul_le_mul_of_nonneg_right ih hy
    nlinarith

lemma exists_rho {θ : ℝ} (hθ : 0 < θ) (k : ℕ) :
    ∃ ρ : ℝ, 1 / 2 ≤ ρ ∧ ρ < 1 ∧ gg ρ θ k < upperBound k + 3 * θ := by
  have h1 := gg_one hθ.le k
  have hev : ∀ᶠ ρ in 𝓝 (1 : ℝ), gg ρ θ k < upperBound k + 3 * θ :=
    (gg_cont θ k).eventually (Iio_mem_nhds (by linarith))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨max (1 / 2) (1 - ε / 2), le_max_left _ _, ?_, hball ?_⟩
  · apply max_lt (by norm_num); linarith
  · rw [Real.dist_eq, abs_lt]
    constructor
    · have := le_max_right (1 / 2 : ℝ) (1 - ε / 2); linarith
    · have : max (1 / 2 : ℝ) (1 - ε / 2) < 1 := max_lt (by norm_num) (by linarith)
      linarith

lemma exists_small {f : ℝ → ℝ} (hf : ContinuousAt f 0) (h0 : 0 < f 0) {η : ℝ} (hη : 0 < η) :
    ∃ t, 0 < t ∧ t < η ∧ 0 < f t := by
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < f t := hf.eventually (Ioi_mem_nhds h0)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min η ε / 2, by positivity, ?_, hball ?_⟩
  · have := min_le_left η ε; linarith
  · rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    have := min_le_right η ε; linarith

/-! ### The identity linking the recursions -/

section ident

variable {d : ℕ} {ρ θ : ℝ} {xs : ℕ → ℝ}

lemma PP_eq (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hd : 1 ≤ d)
    (hxd : xs d = 1 / ρ - θ * (1 - ρ ^ 2) ^ 2)
    (hxi : ∀ i, 1 ≤ i → i < d → xs i = 1 + (1 - ρ ^ 2) * upperBound (d - 1 - i))
    (hx0 : ∀ i, xs i ≠ 0) (hr : ∀ i, (1 - (1 - ρ ^ 2)) * xs i ^ 2 ≠ 1) :
    ∀ k, k < d →
      PP (1 - ρ ^ 2) (fun i => xs i ^ 2) (Ginf (1 - ρ ^ 2) (fun i => xs i ^ 2)) (clx xs) d k =
        (1 - ρ ^ 2) ^ 2 * gg ρ θ k * MM (1 - ρ ^ 2) (fun i => xs i ^ 2)
          (Ginf (1 - ρ ^ 2) (fun i => xs i ^ 2)) d k
  | 0, _ => by
    rw [PP, MM, gg]
    beta_reduce
    have hne : 1 - (1 - (1 - ρ ^ 2)) * xs d ^ 2 ≠ 0 := fun h0 => hr d (by linarith)
    have hG : Ginf (1 - ρ ^ 2) (fun i => xs i ^ 2) d * (1 - (1 - (1 - ρ ^ 2)) * xs d ^ 2) = 1 :=
      inv_mul_cancel₀ hne
    have hcl : clx xs d * xs d ^ 2 = (xs d - 1) ^ 2 := by
      unfold clx; rw [div_mul_cancel₀ _ (pow_ne_zero 2 (hx0 d))]
    have key : 1 - (1 - (1 - ρ ^ 2)) * xs d ^ 2 + (1 - (1 - ρ ^ 2)) * (xs d - 1) ^ 2 =
        (1 - ρ ^ 2) ^ 2 * (1 / (1 + ρ) ^ 2 + 2 * ρ ^ 2 * θ) := by
      rw [hxd]
      have h1 : (1 + ρ) ≠ 0 := by linarith
      have h2 : ρ ≠ 0 := hρ.ne'
      field_simp
      ring
    linear_combination (-1 : ℝ) * hG +
      (1 - (1 - ρ ^ 2)) * Ginf (1 - ρ ^ 2) (fun i => xs i ^ 2) d * hcl +
      Ginf (1 - ρ ^ 2) (fun i => xs i ^ 2) d * key
  | k + 1, hk => by
    have ih := PP_eq hρ hρ1 hd hxd hxi hx0 hr k (by omega)
    rw [PP, ih, MM, gg]
    beta_reduce
    obtain ⟨i, hi⟩ : ∃ i, i = d - (k + 1) := ⟨_, rfl⟩
    rw [← hi]
    have hi1 : 1 ≤ i := by omega
    have hid : i < d := by omega
    have hdi : d - 1 - i = k := by omega
    obtain ⟨hy0, hy1⟩ := upperBound_bounds k
    have hx : xs i = 1 + (1 - ρ ^ 2) * upperBound k := by rw [hxi i hi1 hid, hdi]
    have ha0 : 0 ≤ 1 - ρ ^ 2 := by nlinarith
    have hpos : 0 < 1 + (1 - ρ ^ 2) * upperBound k := by
      have := mul_nonneg ha0 hy0; linarith
    have hne : 1 - (1 - (1 - ρ ^ 2)) * xs i ^ 2 ≠ 0 := fun h0 => hr i (by linarith)
    have hG : Ginf (1 - ρ ^ 2) (fun i => xs i ^ 2) i *
        (1 - (1 - (1 - ρ ^ 2)) * (1 + (1 - ρ ^ 2) * upperBound k) ^ 2) = 1 := by
      rw [← hx]; exact inv_mul_cancel₀ hne
    have hcl : clx xs i * (1 + (1 - ρ ^ 2) * upperBound k) ^ 2 =
        ((1 - ρ ^ 2) * upperBound k) ^ 2 := by
      unfold clx; rw [← hx, div_mul_cancel₀ _ (pow_ne_zero 2 (hx0 i)), hx]; ring
    have hg' : (gg ρ θ k * (1 - 2 * ρ ^ 2 * upperBound k - ρ ^ 2 * (1 - ρ ^ 2) * upperBound k ^ 2) +
        upperBound k ^ 2) / (1 + (1 - ρ ^ 2) * upperBound k) ^ 2 *
          (1 + (1 - ρ ^ 2) * upperBound k) ^ 2 =
        gg ρ θ k * (1 - 2 * ρ ^ 2 * upperBound k - ρ ^ 2 * (1 - ρ ^ 2) * upperBound k ^ 2) +
          upperBound k ^ 2 :=
      div_mul_cancel₀ _ (pow_ne_zero 2 hpos.ne')
    rw [hx]
    linear_combination (-(1 - ρ ^ 2) ^ 2 * xs (d - k) ^ 2 * Ginf (1 - ρ ^ 2) (fun i => xs i ^ 2) i *
        MM (1 - ρ ^ 2) (fun i => xs i ^ 2) (Ginf (1 - ρ ^ 2) (fun i => xs i ^ 2)) d k * gg ρ θ k) * hG +
      ((1 - ρ ^ 2) * xs (d - k) ^ 2 * Ginf (1 - ρ ^ 2) (fun i => xs i ^ 2) i ^ 2 *
        MM (1 - ρ ^ 2) (fun i => xs i ^ 2) (Ginf (1 - ρ ^ 2) (fun i => xs i ^ 2)) d k) * hcl -
      ((1 - ρ ^ 2) ^ 3 * xs (d - k) ^ 2 * Ginf (1 - ρ ^ 2) (fun i => xs i ^ 2) i ^ 2 *
        MM (1 - ρ ^ 2) (fun i => xs i ^ 2) (Ginf (1 - ρ ^ 2) (fun i => xs i ^ 2)) d k) * hg'

end ident

end OM32

-- ===== part Final =====
open scoped BigOperators Topology

namespace OM32

open OMA.S_arxiv_2609_27836 Filter

section cert

variable {d : ℕ} {a e h : ℝ}

lemma Zs_le (hp : Prm a e h) : Zs d a e h ≤ 1 + d * (h / a ^ d) := by
  unfold Zs
  rw [Fin.sum_univ_succ]
  have h1 : ∀ i : Fin d, nu a e h ((i.succ : Fin (d + 1)) : ℕ) ≤ h / a ^ d := fun i =>
    nu_le hp (by simp) (by simp [Fin.val_succ])
  have h2 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h1 i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have h0 : nu a e h ((0 : Fin (d + 1)) : ℕ) = 1 := by simp [nu]
  rw [h0]
  linarith

lemma inv_Zs_ge (hp : Prm a e h) : 1 - d * (h / a ^ d) ≤ 1 / Zs d a e h := by
  have hZ := Zs_le (d := d) hp
  have hZ1 := Zs_ge_one (d := d) hp
  have hx : 0 ≤ (d : ℝ) * (h / a ^ d) := by
    have := hp.hh.le; have := hp.ha.le; positivity
  rw [le_div_iff₀ (by linarith)]
  rcases le_or_gt 0 (1 - d * (h / a ^ d)) with h1 | h1
  · have := mul_le_mul_of_nonneg_left hZ h1
    nlinarith [sq_nonneg ((d : ℝ) * (h / a ^ d))]
  · have := mul_neg_of_neg_of_pos h1 (by linarith : (0 : ℝ) < Zs d a e h)
    linarith

/-- Variance lower bound used in the certificate. -/
noncomputable def Vb (d : ℕ) (a e h : ℝ) (xs : ℕ → ℝ) (B n : ℕ) : ℝ :=
  ((n : ℝ) - (((2 * d - 1) * B : ℕ) : ℝ)) * ((1 - h) ^ n * a * (1 - d * (h / a ^ d))) *
      (h * xs 1 ^ 2 * (e ^ (d - 1) * MM a (fun i => xs i ^ 2) (Ge a e (fun i => xs i ^ 2) d B) d (d - 1))) -
    ((d + 1 : ℝ) ^ (n + 1) * (h / a ^ d) * Xb d (2 * B) xs) ^ 2

/-- Limit constant of the main energy term. -/
noncomputable def CB (d : ℕ) (a : ℝ) (xs : ℕ → ℝ) (ϑ : ℝ) (B : ℕ) : ℝ :=
  PP a (fun i => xs i ^ 2) (Ginf a (fun i => xs i ^ 2)) (clx xs) d (d - 1) +
    (ϑ ^ (2 * B + 1))⁻¹ * ϑ *
      PP a (fun i => ϑ * xs i ^ 2) (Ginf a (fun i => ϑ * xs i ^ 2)) (fun _ => 1) d (d - 1)

/-- Energy upper bound used in the certificate. -/
noncomputable def Eb (d : ℕ) (a e h : ℝ) (xs : ℕ → ℝ) (ϑ : ℝ) (B n : ℕ) : ℝ :=
  h * xs 1 ^ 2 * (e ^ (d - 1) * CB d a xs ϑ B) +
    (d + 1 : ℝ) ^ (n + 1) * (h ^ 2 + h * e ^ d + h ^ 2 / a ^ d) * Xb d (2 * B) xs ^ 2

theorem ratio_cert (hp : Prm a e h) (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) (heδ : e = δ ^ 2)
    (hgap : 0 < a - (d + 1) * δ) {B n : ℕ} (hLn : (2 * d - 1) * B ≤ n) (hdN : d * (2 * B) < n)
    {xs : ℕ → ℝ} (hxs0 : xs 0 = 1) (hxs : ∀ i, 1 ≤ xs i) {ϑ : ℝ} (hϑ : 1 ≤ ϑ)
    (hr : ∀ i, (1 - a) * xs i ^ 2 < 1) (hr' : ∀ i, (1 - a) * (ϑ * xs i ^ 2) < 1)
    (hV : 0 < Vb d a e h xs B n) :
    (n : ℝ) * projectedGap n (PM d a e h) (piv d a e h) / baseGap (PM d a e h) (piv d a e h) ≤
      n * Eb d a e h xs ϑ B n / (Vb d a e h xs B n * (a - (d + 1) * δ)) := by
  have hz0 : ∀ i, 0 ≤ xs i ^ 2 := fun i => sq_nonneg _
  have hϑz0 : ∀ i, 0 ≤ ϑ * xs i ^ 2 := fun i => mul_nonneg (by linarith) (sq_nonneg _)
  have he0 : 0 ≤ e := hp.he.le
  have ha0 : 0 ≤ a := hp.ha.le
  refine ratio_le hp hd hδ heδ hgap (fC d (2 * B) xs) hV ?_ ?_
  · rw [wvar_eq]
    have hU : ∀ u ∈ mt d B (d - 1), u ≠ [] ∧ (∀ y ∈ u, y ≠ 0 ∧ y ≤ d) ∧ u.getLastD 0 = 1 ∧
        u.length ≤ (2 * d - 1) * B := by
      intro u hu
      obtain ⟨hne, hlet, _, hlast, _, hlen, _⟩ := mt_props (d - 1) (by omega) u hu
      have h1 : d - (d - 1) = 1 := by omega
      rw [h1] at hlet hlast
      refine ⟨hne, fun y hy => ⟨by have := (hlet y hy).1; omega, (hlet y hy).2⟩,
        getLastD_of_getLast? hlast 0, ?_⟩
      have h2 : 2 * (d - 1) + 1 = 2 * d - 1 := by omega
      rw [h2] at hlen; exact hlen
    have hvl := variance_lower (N := 2 * B) hp hd hLn hxs0 hxs (mt d B (d - 1)) hU
    rw [var_main hd hxs0 (le_refl _), Mbar_eq hd _ B (d - 1) (by omega)] at hvl
    refine le_trans ?_ hvl
    have htk : tk (Pn d a e h) (fun y => xs y ^ 2) 0 1 = h * xs 1 ^ 2 := by
      unfold tk; rw [Pn_zero_one]
    rw [htk]
    unfold Vb
    have hM : 0 ≤ h * xs 1 ^ 2 *
        (e ^ (d - 1) * MM a (fun i => xs i ^ 2) (Ge a e (fun i => xs i ^ 2) d B) d (d - 1)) := by
      have := MM_nonneg (d := d) ha0 hz0 (Ge_nonneg hz0 hp.hae he0 d B) (d - 1)
      have := hp.hh.le
      positivity
    have hL0 : (0 : ℝ) ≤ (n : ℝ) - (((2 * d - 1) * B : ℕ) : ℝ) := by
      have : (((2 * d - 1) * B : ℕ) : ℝ) ≤ n := by exact_mod_cast hLn
      linarith
    have hfac : (1 - h) ^ n * a * (1 - d * (h / a ^ d)) ≤ (1 - h) ^ n * a / Zs d a e h := by
      rw [div_eq_mul_one_div ((1 - h) ^ n * a)]
      apply mul_le_mul_of_nonneg_left (inv_Zs_ge (d := d) hp)
      exact mul_nonneg (pow_nonneg (by linarith [hp.hh1]) n) ha0
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hL0) hM
    linarith
  · rw [wen_eq]
    have hE := energy_upper (N := 2 * B) hp hd hdN hxs0 hxs (pr d n (d - 1))
      (fun u hne hlet hlen hv hdu hups => cover_S hd u hne hlet hlen hv hdu hups)
    have hM := energy_main (N := 2 * B) hp hd hxs hϑ n
    rw [Pbar_eq hd _ _ n (d - 1) (by omega), Pbar_eq hd _ _ n (d - 1) (by omega)] at hM
    have htk : tk (Pn d a e h) (fun y => xs y ^ 2) 0 1 = h * xs 1 ^ 2 := by
      unfold tk; rw [Pn_zero_one]
    have htk' : tk (Pn d a e h) (fun y => ϑ * xs y ^ 2) 0 1 = h * (ϑ * xs 1 ^ 2) := by
      unfold tk; rw [Pn_zero_one]
    rw [htk, htk'] at hM
    have hP1 : PP a (fun y => xs y ^ 2) (Ge a e (fun y => xs y ^ 2) d n) (clx xs) d (d - 1) ≤
        PP a (fun i => xs i ^ 2) (Ginf a (fun i => xs i ^ 2)) (clx xs) d (d - 1) :=
      PP_mono ha0 hp.ha1 hz0 (Ge_nonneg hz0 hp.hae he0 d n) (Ge_le_Ginf hz0 hp.hae he0 hr d n)
        (clx_nonneg xs) _
    have hP2 : PP a (fun y => ϑ * xs y ^ 2) (Ge a e (fun y => ϑ * xs y ^ 2) d n) (fun _ => 1) d (d - 1) ≤
        PP a (fun i => ϑ * xs i ^ 2) (Ginf a (fun i => ϑ * xs i ^ 2)) (fun _ => 1) d (d - 1) :=
      PP_mono ha0 hp.ha1 hϑz0 (Ge_nonneg hϑz0 hp.hae he0 d n)
        (Ge_le_Ginf hϑz0 hp.hae he0 hr' d n) (fun _ => zero_le_one) _
    unfold Eb CB
    have hc1 : 0 ≤ h * xs 1 ^ 2 * e ^ (d - 1) := by have := hp.hh.le; positivity
    have hϑ0 : 0 < ϑ := by linarith
    have hinv : 0 ≤ (ϑ ^ (2 * B + 1))⁻¹ := by positivity
    have k1 := mul_le_mul_of_nonneg_left hP1 hc1
    have k2 := mul_le_mul_of_nonneg_left hP2 (mul_nonneg (mul_nonneg hinv hϑ0.le) hc1)
    linarith

end cert

/-! ### Elementary estimates for the level values -/

lemma r1_lt {ρ : ℝ} (hρ : 1 / 2 ≤ ρ) (hρ1 : ρ < 1) : ρ ^ 2 * (1 + (1 - ρ ^ 2) / 4) ^ 2 < 1 := by
  have h0 : 0 < ρ := by linarith
  have hw : ρ * (1 + (1 - ρ ^ 2) / 4) < 1 := by
    have : 0 < (1 - ρ) * (4 - ρ - ρ ^ 2) := mul_pos (by linarith) (by nlinarith)
    nlinarith
  have hw0 : 0 ≤ ρ * (1 + (1 - ρ ^ 2) / 4) := mul_nonneg h0.le (by nlinarith)
  calc ρ ^ 2 * (1 + (1 - ρ ^ 2) / 4) ^ 2 = (ρ * (1 + (1 - ρ ^ 2) / 4)) ^ 2 := by ring
    _ < 1 := by nlinarith

lemma r2_lt {ρ θ : ℝ} (hρ : 1 / 2 ≤ ρ) (hρ1 : ρ < 1) (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 4) :
    (1 - ρ * θ * (1 - ρ ^ 2) ^ 2) ^ 2 < 1 := by
  have ha : 0 < 1 - ρ ^ 2 := by nlinarith
  have ht0 : 0 < ρ * θ * (1 - ρ ^ 2) ^ 2 := mul_pos (mul_pos (by linarith) hθ0) (pow_pos ha 2)
  have ht1 : ρ * θ * (1 - ρ ^ 2) ^ 2 < 2 := by
    have h1 : (1 - ρ ^ 2) ^ 2 ≤ 1 := by nlinarith
    have h2 : ρ * θ ≤ 1 := by nlinarith
    calc ρ * θ * (1 - ρ ^ 2) ^ 2 ≤ 1 * 1 := mul_le_mul h2 h1 (by positivity) (by norm_num)
      _ < 2 := by norm_num
  nlinarith

lemma xv_props {ρ θ : ℝ} (hρ : 1 / 2 ≤ ρ) (hρ1 : ρ < 1) (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 4) (d i : ℕ) :
    1 ≤ xv ρ θ d i ∧ ρ ^ 2 * xv ρ θ d i ^ 2 ≤
      max (ρ ^ 2 * (1 + (1 - ρ ^ 2) / 4) ^ 2) ((1 - ρ * θ * (1 - ρ ^ 2) ^ 2) ^ 2) := by
  have hρ0 : 0 < ρ := by linarith
  have ha0 : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  unfold xv
  split_ifs with h0 hdd
  · refine ⟨le_refl _, le_max_of_le_left ?_⟩
    have : 1 ≤ (1 + (1 - ρ ^ 2) / 4) ^ 2 := one_le_pow₀ (by linarith)
    nlinarith
  · constructor
    · have h1 : θ * (1 - ρ) ≤ 1 / 8 := by nlinarith
      have h2 : (1 + ρ) ^ 2 * ρ ≤ 4 := by nlinarith
      have h3 : θ * (1 - ρ) * ((1 + ρ) ^ 2 * ρ) ≤ 1 / 2 := by
        have := mul_le_mul h1 h2 (by positivity) (by norm_num)
        linarith
      rw [le_sub_iff_add_le, le_div_iff₀ hρ0]
      have e1 : θ * (1 - ρ ^ 2) ^ 2 * ρ = (1 - ρ) * (θ * (1 - ρ) * ((1 + ρ) ^ 2 * ρ)) := by ring
      have := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 1 - ρ)
      nlinarith
    · apply le_max_of_le_right
      have : ρ ^ 2 * (1 / ρ - θ * (1 - ρ ^ 2) ^ 2) ^ 2 = (1 - ρ * θ * (1 - ρ ^ 2) ^ 2) ^ 2 := by
        field_simp
      rw [this]
  · have hy := upperBound_bounds (d - 1 - i)
    constructor
    · have := mul_nonneg ha0 hy.1; linarith
    · apply le_max_of_le_left
      have h1 : 1 + (1 - ρ ^ 2) * upperBound (d - 1 - i) ≤ 1 + (1 - ρ ^ 2) / 4 := by
        have := mul_le_mul_of_nonneg_left hy.2 ha0; linarith
      have h0 : 0 ≤ 1 + (1 - ρ ^ 2) * upperBound (d - 1 - i) := by
        have := mul_nonneg ha0 hy.1; linarith
      have := pow_le_pow_left₀ h0 h1 2
      exact mul_le_mul_of_nonneg_left this (sq_nonneg ρ)

lemma PP_eq' {d : ℕ} {ρ θ a : ℝ} {xs : ℕ → ℝ} (ha : a = 1 - ρ ^ 2) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hd : 1 ≤ d) (hxd : xs d = 1 / ρ - θ * a ^ 2)
    (hxi : ∀ i, 1 ≤ i → i < d → xs i = 1 + a * upperBound (d - 1 - i))
    (hx0 : ∀ i, xs i ≠ 0) (hr : ∀ i, (1 - a) * xs i ^ 2 < 1) :
    PP a (fun i => xs i ^ 2) (Ginf a (fun i => xs i ^ 2)) (clx xs) d (d - 1) =
      a ^ 2 * gg ρ θ (d - 1) * MM a (fun i => xs i ^ 2) (Ginf a (fun i => xs i ^ 2)) d (d - 1) := by
  subst ha
  exact PP_eq hρ hρ1 hd hxd hxi hx0 (fun i => (hr i).ne) (d - 1) (by omega)

/-! ### Choice of the entrance probability -/

lemma h_step {n d : ℕ} (hd : 1 ≤ d) {T g LR a e x1 Me C K X : ℝ}
    (ha : 0 < a) (he : 0 < e) (hg : 0 < g) (hT : 0 < T) (hC : 0 ≤ C) (hx1 : 0 ≤ x1) (hK : 0 ≤ K)
    (_hX : 0 ≤ X)
    (hF : 0 < T * ((n : ℝ) - LR) * a * x1 * Me * g - n * (x1 * C + K * X ^ 2 * e)) :
    ∃ h : ℝ, 0 < h ∧ h < 1 / 2 ∧
      0 < ((n : ℝ) - LR) * ((1 - h) ^ n * a * (1 - d * (h / a ^ d))) * (h * x1 * (e ^ (d - 1) * Me)) -
        (K * (h / a ^ d) * X) ^ 2 ∧
      n * (h * x1 * (e ^ (d - 1) * C) + K * (h ^ 2 + h * e ^ d + h ^ 2 / a ^ d) * X ^ 2) <
        T * ((((n : ℝ) - LR) * ((1 - h) ^ n * a * (1 - d * (h / a ^ d))) *
          (h * x1 * (e ^ (d - 1) * Me)) - (K * (h / a ^ d) * X) ^ 2) * g) := by
  have hc : ContinuousAt (fun t : ℝ => T * g * (((n : ℝ) - LR) * ((1 - t) ^ n * a *
      (1 - d * (t / a ^ d))) * (x1 * Me) - K ^ 2 * t * X ^ 2 / ((a ^ d) ^ 2 * e ^ (d - 1))) -
      n * (x1 * C + K * (t / e ^ (d - 1) + e + t / (a ^ d * e ^ (d - 1))) * X ^ 2)) 0 := by
    fun_prop
  have h0 : 0 < (fun t : ℝ => T * g * (((n : ℝ) - LR) * ((1 - t) ^ n * a *
      (1 - d * (t / a ^ d))) * (x1 * Me) - K ^ 2 * t * X ^ 2 / ((a ^ d) ^ 2 * e ^ (d - 1))) -
      n * (x1 * C + K * (t / e ^ (d - 1) + e + t / (a ^ d * e ^ (d - 1))) * X ^ 2)) 0 := by
    beta_reduce
    convert hF using 1
    simp only [sub_zero, one_pow, zero_div, mul_zero, zero_mul, add_zero, zero_add, mul_one]
    ring
  obtain ⟨h, hh0, hh1, hH⟩ := exists_small hc h0 (by norm_num : (0 : ℝ) < 1 / 2)
  beta_reduce at hH
  set v := ((n : ℝ) - LR) * ((1 - h) ^ n * a * (1 - d * (h / a ^ d))) * (x1 * Me) -
    K ^ 2 * h * X ^ 2 / ((a ^ d) ^ 2 * e ^ (d - 1)) with hv
  set w := x1 * C + K * (h / e ^ (d - 1) + e + h / (a ^ d * e ^ (d - 1))) * X ^ 2 with hw
  have hw0 : 0 ≤ w := by positivity
  have hv0 : 0 < v := by
    by_contra hcon
    push_neg at hcon
    have : T * g * v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hcon
    have : 0 ≤ (n : ℝ) * w := mul_nonneg (Nat.cast_nonneg _) hw0
    linarith
  have hed : 0 < e ^ (d - 1) := pow_pos he _
  have had : 0 < a ^ d := pow_pos ha _
  have hVeq : ((n : ℝ) - LR) * ((1 - h) ^ n * a * (1 - d * (h / a ^ d))) *
      (h * x1 * (e ^ (d - 1) * Me)) - (K * (h / a ^ d) * X) ^ 2 = h * e ^ (d - 1) * v := by
    rw [hv]; field_simp
  have hEeq : h * x1 * (e ^ (d - 1) * C) + K * (h ^ 2 + h * e ^ d + h ^ 2 / a ^ d) * X ^ 2 =
      h * e ^ (d - 1) * w := by
    rw [hw]
    have hpow : e ^ d = e ^ (d - 1) * e := by rw [← pow_succ]; congr 1; omega
    rw [hpow]; field_simp
  refine ⟨h, hh0, hh1, ?_, ?_⟩
  · rw [hVeq]; positivity
  · rw [hVeq, hEeq]
    have hhe : 0 < h * e ^ (d - 1) := by positivity
    have : (n : ℝ) * w < T * g * v := by linarith
    have := mul_lt_mul_of_pos_left this hhe
    nlinarith

/-! ### The theorem -/

theorem H2_main : ∀ m : ℕ, 2 ≤ m → ∀ ε : ℝ, 0 < ε →
    ∃ x ∈ normalizedRatios m, x < upperBound (m - 2) + ε := by
  intro m hm ε hε
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  have hd : 1 ≤ d := by omega
  rw [show d + 1 - 2 = d - 1 by omega]
  obtain ⟨hq0, hq1⟩ := upperBound_bounds (d - 1)
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = upperBound (d - 1) + ε := ⟨_, rfl⟩
  have hT0 : 0 < T := by linarith
  -- the slack θ
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = min (ε / 8) (1 / 4) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθdef]; positivity
  have hθ8 : θ ≤ ε / 8 := by rw [hθdef]; exact min_le_left _ _
  have hθ4 : θ ≤ 1 / 4 := by rw [hθdef]; exact min_le_right _ _
  -- the holding parameter ρ
  obtain ⟨ρ, hρ2, hρ1, hgg⟩ := exists_rho hθ0 (d - 1)
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 - ρ ^ 2 := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; nlinarith
  have ha1 : a ≤ 1 := by rw [ha]; nlinarith
  have h1a : 1 - a = ρ ^ 2 := by rw [ha]; ring
  -- the level values
  obtain ⟨xs, hxsdef⟩ : ∃ xs : ℕ → ℝ, xs = xv ρ θ d := ⟨_, rfl⟩
  have hxp : ∀ i, 1 ≤ xs i ∧ ρ ^ 2 * xs i ^ 2 ≤
      max (ρ ^ 2 * (1 + (1 - ρ ^ 2) / 4) ^ 2) ((1 - ρ * θ * (1 - ρ ^ 2) ^ 2) ^ 2) := fun i => by
    rw [hxsdef]; exact xv_props hρ2 hρ1 hθ0 hθ4 d i
  have hxs : ∀ i, 1 ≤ xs i := fun i => (hxp i).1
  have hxs0 : xs 0 = 1 := by rw [hxsdef]; simp [xv]
  have hxsd : xs d = 1 / ρ - θ * a ^ 2 := by
    rw [hxsdef, ha]; simp [xv, show d ≠ 0 by omega]
  have hxsi : ∀ i, 1 ≤ i → i < d → xs i = 1 + a * upperBound (d - 1 - i) := by
    intro i hi1 hid
    rw [hxsdef, ha]; simp [xv, show i ≠ 0 by omega, show i ≠ d by omega]
  have hx0 : ∀ i, xs i ≠ 0 := fun i => (lt_of_lt_of_le one_pos (hxs i)).ne'
  have hz0 : ∀ i, 0 ≤ xs i ^ 2 := fun i => sq_nonneg _
  have hzp : ∀ i, 0 < xs i ^ 2 := fun i => pow_pos (lt_of_lt_of_le one_pos (hxs i)) 2
  -- the geometric ratios
  obtain ⟨rs, hrsdef⟩ : ∃ rs : ℝ,
      rs = max (ρ ^ 2 * (1 + (1 - ρ ^ 2) / 4) ^ 2) ((1 - ρ * θ * (1 - ρ ^ 2) ^ 2) ^ 2) := ⟨_, rfl⟩
  have hrs1 : rs < 1 := by rw [hrsdef]; exact max_lt (r1_lt hρ2 hρ1) (r2_lt hρ2 hρ1 hθ0 hθ4)
  have hrs0 : 0 ≤ rs := by rw [hrsdef]; exact le_max_of_le_right (sq_nonneg _)
  have hsz : ∀ i, (1 - a) * xs i ^ 2 ≤ rs := fun i => by rw [h1a, hrsdef]; exact (hxp i).2
  obtain ⟨ϑ, hϑdef⟩ : ∃ ϑ : ℝ, ϑ = 2 / (1 + rs) := ⟨_, rfl⟩
  have hϑ1 : 1 < ϑ := by rw [hϑdef, lt_div_iff₀ (by linarith)]; linarith
  have hϑ0 : 0 < ϑ := by linarith
  have hϑr : ϑ * rs < 1 := by
    rw [hϑdef, div_mul_eq_mul_div, div_lt_one (by linarith)]; linarith
  have hr : ∀ i, (1 - a) * xs i ^ 2 < 1 := fun i => lt_of_le_of_lt (hsz i) hrs1
  have hr' : ∀ i, (1 - a) * (ϑ * xs i ^ 2) < 1 := fun i => by
    have := mul_le_mul_of_nonneg_left (hsz i) hϑ0.le
    calc (1 - a) * (ϑ * xs i ^ 2) = ϑ * ((1 - a) * xs i ^ 2) := by ring
      _ ≤ ϑ * rs := this
      _ < 1 := hϑr
  have hϑz0 : ∀ i, 0 ≤ ϑ * xs i ^ 2 := fun i => mul_nonneg hϑ0.le (sq_nonneg _)
  -- the limit identity
  have hPI := PP_eq' ha hρ0 hρ1.le hd hxsd hxsi hx0 hr
  have hMIpos : 0 < MM a (fun i => xs i ^ 2) (Ginf a (fun i => xs i ^ 2)) d (d - 1) :=
    MM_pos ha0 hzp (Ginf_pos hr) _
  have hgT : gg ρ θ (d - 1) < T - θ := by linarith
  have hPIlt : PP a (fun i => xs i ^ 2) (Ginf a (fun i => xs i ^ 2)) (clx xs) d (d - 1) <
      (T - θ) * a ^ 2 * MM a (fun i => xs i ^ 2) (Ginf a (fun i => xs i ^ 2)) d (d - 1) := by
    rw [hPI]
    have := mul_lt_mul_of_pos_right hgT (mul_pos (pow_pos ha0 2) hMIpos)
    linarith
  -- the block length B
  have hlimB : Tendsto (fun B : ℕ => CB d a xs ϑ B) atTop
      (𝓝 (PP a (fun i => xs i ^ 2) (Ginf a (fun i => xs i ^ 2)) (clx xs) d (d - 1))) := by
    have h1 : Tendsto (fun B : ℕ => (ϑ ^ (2 * B + 1))⁻¹) atTop (𝓝 0) := by
      have hlt : ϑ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hϑ1
      have h0 : 0 ≤ ϑ⁻¹ := inv_nonneg.mpr hϑ0.le
      have hg : Tendsto (fun B : ℕ => 2 * B + 1) atTop atTop :=
        tendsto_atTop_mono (fun B => by show B ≤ 2 * B + 1; omega) tendsto_id
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 hlt).comp hg
      refine this.congr (fun B => ?_)
      simp [Function.comp_apply, inv_pow]
    have h2 := tendsto_const_nhds (x := PP a (fun i => xs i ^ 2) (Ginf a (fun i => xs i ^ 2))
      (clx xs) d (d - 1)) |>.add ((h1.mul_const ϑ).mul_const (PP a (fun i => ϑ * xs i ^ 2)
        (Ginf a (fun i => ϑ * xs i ^ 2)) (fun _ => 1) d (d - 1)))
    rw [zero_mul, zero_mul, add_zero] at h2
    exact h2
  have hlimM : Tendsto (fun B : ℕ => (T - θ) * a ^ 2 *
      MM a (fun i => xs i ^ 2) (Ge a 0 (fun i => xs i ^ 2) d B) d (d - 1)) atTop
      (𝓝 ((T - θ) * a ^ 2 * MM a (fun i => xs i ^ 2) (Ginf a (fun i => xs i ^ 2)) d (d - 1))) :=
    (MM_tendsto (G := fun B => Ge a 0 (fun i => xs i ^ 2) d B)
      (fun i => Ge_tendsto hz0 ha1 hr d i) (d - 1)).const_mul _
  obtain ⟨B, hBlt, hB1⟩ := ((hlimB.eventually_lt hlimM hPIlt).and (eventually_ge_atTop 1)).exists
  beta_reduce at hBlt
  -- the window length n
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = ⌈T / θ⌉₊ := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 * d * B + 1 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = K * (c + 1) := ⟨_, rfl⟩
  have hLK : (2 * d - 1) * B ≤ K := by
    have : (2 * d - 1) * B ≤ 2 * d * B := Nat.mul_le_mul_right B (by omega)
    omega
  have hKn : K ≤ n := by rw [hn]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hLn : (2 * d - 1) * B ≤ n := le_trans hLK hKn
  have hdN : d * (2 * B) < n := by
    have : d * (2 * B) = 2 * d * B := by ring
    omega
  have hn2 : 2 ≤ n := by
    have : 1 ≤ d * B := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have : 2 * d * B = 2 * (d * B) := by ring
    omega
  have hnL : (n : ℝ) * (T - θ) ≤ T * ((n : ℝ) - (((2 * d - 1) * B : ℕ) : ℝ)) := by
    have hTθ : T ≤ θ * c := by
      have := Nat.le_ceil (T / θ)
      rw [← hc, div_le_iff₀ hθ0] at this
      linarith
    have hLK' : (((2 * d - 1) * B : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hLK
    have hnc : (n : ℝ) = (K : ℝ) * ((c : ℝ) + 1) := by rw [hn]; push_cast; ring
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    have h1 : T * (((2 * d - 1) * B : ℕ) : ℝ) ≤ T * K := mul_le_mul_of_nonneg_left hLK' hT0.le
    have h2 : T * K ≤ θ * c * K := mul_le_mul_of_nonneg_right hTθ hK0
    have h3 : 0 ≤ θ * K := mul_nonneg hθ0.le hK0
    rw [hnc]
    linarith
  -- the up probability δ
  have hCB0 : 0 ≤ CB d a xs ϑ B := by
    unfold CB
    have := PP_nonneg (d := d) ha0.le ha1 hz0 (fun i => (Ginf_pos hr i).le) (clx_nonneg xs) (d - 1)
    have := PP_nonneg (d := d) ha0.le ha1 hϑz0 (fun i => (Ginf_pos hr' i).le)
      (fun _ => zero_le_one) (d - 1)
    positivity
  have hFc : ContinuousAt (fun t : ℝ => T * ((n : ℝ) - (((2 * d - 1) * B : ℕ) : ℝ)) * a * xs 1 ^ 2 *
      MM a (fun i => xs i ^ 2) (Ge a (t ^ 2) (fun i => xs i ^ 2) d B) d (d - 1) *
        (a - (d + 1) * t) -
      n * (xs 1 ^ 2 * CB d a xs ϑ B + (d + 1 : ℝ) ^ (n + 1) * Xb d (2 * B) xs ^ 2 * t ^ 2)) 0 := by
    have hM : Continuous (fun t : ℝ =>
        MM a (fun i => xs i ^ 2) (Ge a (t ^ 2) (fun i => xs i ^ 2) d B) d (d - 1)) :=
      MM_cont (G := fun t => Ge a (t ^ 2) (fun i => xs i ^ 2) d B) (fun i => Ge_cont d B i) (d - 1)
    apply Continuous.continuousAt
    exact ((continuous_const.mul hM).mul (by fun_prop)).sub (by fun_prop)
  have hF0 : 0 < (fun t : ℝ => T * ((n : ℝ) - (((2 * d - 1) * B : ℕ) : ℝ)) * a * xs 1 ^ 2 *
      MM a (fun i => xs i ^ 2) (Ge a (t ^ 2) (fun i => xs i ^ 2) d B) d (d - 1) *
        (a - (d + 1) * t) -
      n * (xs 1 ^ 2 * CB d a xs ϑ B + (d + 1 : ℝ) ^ (n + 1) * Xb d (2 * B) xs ^ 2 * t ^ 2)) 0 := by
    have e0 : (0 : ℝ) ^ 2 = 0 := by norm_num
    simp only [e0, mul_zero, sub_zero, add_zero]
    have hMB0 : 0 ≤ MM a (fun i => xs i ^ 2) (Ge a 0 (fun i => xs i ^ 2) d B) d (d - 1) :=
      MM_nonneg ha0.le hz0 (Ge_nonneg hz0 (by linarith : a + 0 ≤ 1) le_rfl d B) _
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h1 := mul_lt_mul_of_pos_left hBlt (mul_pos hn0 (hzp 1))
    have h2 := mul_le_mul_of_nonneg_right hnL
      (by positivity : (0 : ℝ) ≤ xs 1 ^ 2 * a ^ 2 *
        MM a (fun i => xs i ^ 2) (Ge a 0 (fun i => xs i ^ 2) d B) d (d - 1))
    linarith
  have hη : 0 < min (a / (2 * (d + 1))) (ρ / 2) := by positivity
  obtain ⟨δ, hδ0, hδη, hFδ⟩ := exists_small hFc hF0 hη
  beta_reduce at hFδ
  have hδa : (d + 1) * δ < a / 2 := by
    have := lt_of_lt_of_le hδη (min_le_left _ _)
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  have hgap : 0 < a - (d + 1) * δ := by linarith
  have hδρ : δ < ρ / 2 := lt_of_lt_of_le hδη (min_le_right _ _)
  have hae : a + δ ^ 2 ≤ 1 := by
    have : δ ^ 2 < ρ ^ 2 := pow_lt_pow_left₀ (by linarith) hδ0.le two_ne_zero
    linarith
  -- the entrance probability h
  obtain ⟨h, hh0, hh1, hVpos, hlt⟩ := h_step (n := n) hd ha0 (by positivity) hgap hT0 hCB0 (hz0 1)
    (by positivity) (Xb_nonneg hxs) hFδ
  have hp : Prm a (δ ^ 2) h := ⟨ha0, by positivity, hh0, by linarith, hae⟩
  have hcert := ratio_cert hp hd hδ0 rfl hgap hLn hdN hxs0 hxs hϑ1.le hr hr' hVpos
  refine ⟨_, ⟨n, PM d a (δ ^ 2) h, piv d a (δ ^ 2) h, hn2,
    reversible hd ha0 (by positivity) hh0 (by linarith) hae, rfl⟩, ?_⟩
  rw [← hT]
  refine lt_of_le_of_lt hcert ?_
  have hVb : 0 < Vb d a (δ ^ 2) h xs B n := hVpos
  rw [div_lt_iff₀ (mul_pos hVb hgap)]
  exact hlt

end OM32

theorem OMA.solution : OMA.R_arxiv_2609_27836_R1_H1_R1.H2 := OM32.H2_main
