import OMAStatements.S_mo_424601

namespace MO424601

open Polynomial Finset

noncomputable def qc : ℕ → ℕ → ℂ[X]
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => qc n (k + 1) + X ^ (n - k) * qc n k

lemma qc_zero_right (n : ℕ) : qc n 0 = 1 := by cases n <;> rfl

lemma qc_succ (n k : ℕ) : qc (n + 1) (k + 1) = qc n (k + 1) + X ^ (n - k) * qc n k := rfl

lemma qc_eq_zero : ∀ n k : ℕ, n < k → qc n k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => rw [qc_succ, ih (k + 1) (by omega), ih k (by omega)]; simp

lemma qc_absorb : ∀ N k : ℕ,
    qc N (k + 1) * (X ^ (k + 1) - 1) = qc N k * (X ^ (N - k) - 1) := by
  intro N
  induction N with
  | zero =>
    intro k
    have h : qc 0 (k + 1) = 0 := rfl
    rw [h]; simp
  | succ N ih =>
    intro k
    cases k with
    | zero =>
      have h := ih 0
      rw [qc_zero_right] at h
      rw [qc_succ, qc_zero_right, qc_zero_right]
      simp only [Nat.sub_zero, zero_add, pow_one, one_mul, mul_one] at h ⊢
      linear_combination h
    | succ j =>
      rcases Nat.lt_or_ge j N with hj | hj
      · have h1 := ih (j + 1)
        have h2 := ih j
        rw [qc_succ N (j + 1), qc_succ N j]
        obtain ⟨m, rfl⟩ : ∃ m, N = m + j + 1 := ⟨N - j - 1, by omega⟩
        have e1 : m + j + 1 - (j + 1) = m := by omega
        have e2 : m + j + 1 - j = m + 1 := by omega
        have e3 : m + j + 1 + 1 - (j + 1) = m + 1 := by omega
        rw [e1] at h1
        rw [e2] at h2
        rw [e1, e2, e3]
        linear_combination h1 + X ^ (m + 1) * h2
      · rw [qc_eq_zero (N + 1) (j + 1 + 1) (by omega)]
        have e : N + 1 - (j + 1) = 0 := by omega
        rw [e]; simp

lemma qc_succ' (N k : ℕ) :
    qc (N + 1) (k + 1) = qc N k + X ^ (k + 1) * qc N (k + 1) := by
  rw [qc_succ]; linear_combination -(qc_absorb N k)

noncomputable def qc2 : ℕ → ℕ → ℂ[X]
  | _, 0 => 0
  | _, 1 => 0
  | N, k + 2 => qc N k

lemma qc2_zero (N : ℕ) : qc2 N 0 = 0 := rfl
lemma qc2_one (N : ℕ) : qc2 N 1 = 0 := rfl
lemma qc2_add_two (N k : ℕ) : qc2 N (k + 2) = qc N k := rfl

lemma qc2_succ (N k : ℕ) :
    qc2 (N + 1) (k + 1) = qc2 N (k + 1) + X ^ (N + 2 - k) * qc2 N k := by
  cases k with
  | zero => simp [qc2_zero, qc2_one]
  | succ k =>
    cases k with
    | zero => simp [qc2_one, qc2_add_two, qc_zero_right]
    | succ j =>
      have e : N + 2 - (j + 1 + 1) = N - j := by omega
      rw [qc2_add_two, qc2_add_two, qc2_add_two, qc_succ, e]

lemma qc2_succ' (N k : ℕ) :
    X * qc2 (N + 1) (k + 1) = X * qc2 N k + X ^ k * qc2 N (k + 1) := by
  cases k with
  | zero => simp [qc2_zero, qc2_one]
  | succ k =>
    cases k with
    | zero => simp [qc2_one, qc2_add_two, qc_zero_right]
    | succ j =>
      rw [qc2_add_two, qc2_add_two, qc2_add_two, qc_succ']
      ring

lemma qc2_absorb (N j : ℕ) :
    qc2 N (j + 1) * (X ^ (N + 1 - j) - 1) = qc N j * (X ^ j - 1) := by
  cases j with
  | zero => simp [qc2_one]
  | succ i =>
    have e : N + 1 - (i + 1) = N - i := by omega
    rw [qc2_add_two, e]
    exact (qc_absorb N i).symm

lemma X_pow_sub_one_ne (k : ℕ) : (X ^ (k + 1) - 1 : ℂ[X]) ≠ 0 := by
  have h := (monic_X_pow_sub_C (1 : ℂ) (Nat.succ_ne_zero k)).ne_zero
  simpa using h

lemma qc_diag (k : ℕ) : qc (2 * k) (k + 1) = qc2 (2 * k) (k + 1) := by
  cases k with
  | zero => rfl
  | succ j =>
    rw [qc2_add_two]
    have h1 := qc_absorb (2 * (j + 1)) (j + 1)
    have h2 := qc_absorb (2 * (j + 1)) j
    have e1 : 2 * (j + 1) - (j + 1) = j + 1 := by omega
    have e2 : 2 * (j + 1) - j = j + 1 + 1 := by omega
    rw [e1] at h1
    rw [e2] at h2
    exact mul_right_cancel₀ (X_pow_sub_one_ne (j + 1)) (h1.trans h2)

lemma closed_form (W V : ℕ → ℕ → ℂ[X])
    (hW0 : ∀ b, W 0 b = if b = 0 then 1 else 0)
    (hV0 : ∀ b, V 0 b = if b = 1 then 1 else 0)
    (hW : ∀ N b, W (N + 1) b = W N b + V N b)
    (hVz : ∀ N, V N 0 = 0)
    (hV : ∀ N b, V (N + 1) (b + 1) =
      if 2 * b ≤ N + 1 then X ^ (N + 1) * W N b + V N b else 0) :
    ∀ N b, (2 * b ≤ N + 1 → W N b = qc N b - qc2 N b) ∧ (N + 2 ≤ 2 * b → W N b = 0) ∧
      (2 * b ≤ N → V N (b + 1) = X ^ (N - b) * qc N b - X ^ (N + 2 - b) * qc2 N b) ∧
      (N + 3 ≤ 2 * b → V N b = 0) := by
  intro N
  induction N with
  | zero =>
    intro b
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · obtain rfl : b = 0 := by omega
      rw [hW0]; simp [qc_zero_right, qc2_zero]
    · rw [hW0, if_neg (by omega)]
    · obtain rfl : b = 0 := by omega
      rw [hV0]; simp [qc_zero_right, qc2_zero]
    · rw [hV0, if_neg (by omega)]
  | succ N ih =>
    intro b
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [hW]
      rcases Nat.lt_or_ge (N + 1) (2 * b) with hb | hb
      · -- boundary 2 b = N + 2
        obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
        obtain rfl : N = 2 * k := by omega
        rw [(ih (k + 1)).2.1 (by omega), (ih k).2.2.1 (by omega), qc_succ, qc2_succ,
          qc_diag k]
        have e1 : 2 * k - k = k := by omega
        have e2 : 2 * k + 2 - k = k + 2 := by omega
        rw [e1, e2]; ring
      · rw [(ih b).1 hb]
        cases b with
        | zero => rw [hVz]; simp [qc_zero_right, qc2_zero]
        | succ k => rw [(ih k).2.2.1 (by omega), qc_succ, qc2_succ]; ring
    · rw [hW, (ih b).2.1 (by omega), (ih b).2.2.2 (by omega)]; simp
    · rw [hV, if_pos h, (ih b).1 h]
      cases b with
      | zero => rw [hVz]; simp [qc_zero_right, qc2_zero]
      | succ k =>
        rw [(ih k).2.2.1 (by omega)]
        have P2 := qc_succ' N k
        have P2' := qc2_succ' N k
        obtain ⟨d, rfl⟩ : ∃ d, N = k + 1 + d := ⟨N - (k + 1), by omega⟩
        have e1 : k + 1 + d - k = d + 1 := by omega
        have e2 : k + 1 + d + 2 - k = d + 3 := by omega
        have e3 : k + 1 + d + 1 - (k + 1) = d + 1 := by omega
        have e4 : k + 1 + d + 1 + 2 - (k + 1) = d + 3 := by omega
        rw [e1, e2, e3, e4]
        linear_combination (-X ^ (d + 1)) * P2 + X ^ (d + 2) * P2'
    · obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
      rw [hV, if_neg (by omega)]

def G (S : Finset ℕ) : Prop := ∀ j ∈ S, 2 * (S.filter (· < j)).card ≤ j

instance (S : Finset ℕ) : Decidable (G S) := by unfold G; infer_instance

def majN (S : Finset ℕ) : ℕ := ∑ i ∈ S, if i - 1 ∈ S then 0 else i

noncomputable def Wsum (N b : ℕ) : ℂ[X] :=
  ∑ t ∈ (range N).powerset, if t.card = b ∧ G t then X ^ majN t else 0

noncomputable def Vsum (N b : ℕ) : ℂ[X] :=
  ∑ t ∈ (range N).powerset,
    if (insert N t).card = b ∧ G (insert N t) then X ^ majN (insert N t) else 0

lemma G_insert {M : ℕ} {u : Finset ℕ} (hu : ∀ x ∈ u, x < M) :
    G (insert M u) ↔ G u ∧ 2 * u.card ≤ M := by
  have h1 : (insert M u).filter (· < M) = u := by
    rw [Finset.filter_insert, if_neg (lt_irrefl M), Finset.filter_true_of_mem hu]
  have h2 : ∀ j ∈ u, (insert M u).filter (· < j) = u.filter (· < j) := by
    intro j hj
    rw [Finset.filter_insert, if_neg (not_lt.2 (hu j hj).le)]
  unfold G
  rw [Finset.forall_mem_insert, h1]
  constructor
  · rintro ⟨a, b⟩
    exact ⟨fun j hj => by rw [← h2 j hj]; exact b j hj, a⟩
  · rintro ⟨a, b⟩
    exact ⟨b, fun j hj => by rw [h2 j hj]; exact a j hj⟩

lemma majN_insert {M : ℕ} {u : Finset ℕ} (hu : ∀ x ∈ u, x < M) :
    majN (insert M u) = majN u + (if M - 1 ∈ u then 0 else M) := by
  have hM : M ∉ u := fun h => lt_irrefl M (hu M h)
  unfold majN
  rw [Finset.sum_insert hM, add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have : i - 1 ≠ M := by have := hu i hi; omega
    simp [this]
  · rcases Nat.eq_zero_or_pos M with rfl | hpos
    · simp
    · have : M - 1 ≠ M := by omega
      simp [this]

lemma card_insert' {M : ℕ} {u : Finset ℕ} (hu : ∀ x ∈ u, x < M) :
    (insert M u).card = u.card + 1 :=
  Finset.card_insert_of_notMem (fun h => lt_irrefl M (hu M h))

lemma Wsum_zero (b : ℕ) : Wsum 0 b = if b = 0 then 1 else 0 := by
  unfold Wsum
  by_cases hb : b = 0
  · subst hb; simp [G, majN]
  · have : ¬ (0 = b) := fun h => hb h.symm
    simp [hb, this]

lemma Vsum_zero (b : ℕ) : Vsum 0 b = if b = 1 then 1 else 0 := by
  unfold Vsum
  by_cases hb : b = 1
  · subst hb; simp [G, majN]
  · have : ¬ (1 = b) := fun h => hb h.symm
    simp [hb, this]

lemma Wsum_succ (N b : ℕ) : Wsum (N + 1) b = Wsum N b + Vsum N b := by
  unfold Wsum Vsum
  rw [Finset.range_add_one, Finset.sum_powerset_insert Finset.notMem_range_self]

lemma Vsum_zero_right (N : ℕ) : Vsum N 0 = 0 := by
  unfold Vsum
  apply Finset.sum_eq_zero
  intro t ht
  rw [if_neg]
  rintro ⟨h, -⟩
  simp at h

lemma Vsum_term {M : ℕ} {u : Finset ℕ} (hu : ∀ x ∈ u, x < M) (b : ℕ) :
    (if (insert M u).card = b + 1 ∧ G (insert M u) then
      (X : ℂ[X]) ^ majN (insert M u) else 0) =
    if u.card = b ∧ G u ∧ 2 * b ≤ M then
      X ^ (majN u + if M - 1 ∈ u then 0 else M) else 0 := by
  simp only [card_insert' hu, G_insert hu, majN_insert hu]
  by_cases hc : u.card = b
  · subst hc; simp
  · have : ¬ (u.card + 1 = b + 1) := by omega
    simp [hc]

lemma Vsum_succ (N b : ℕ) :
    Vsum (N + 1) (b + 1) =
      if 2 * b ≤ N + 1 then X ^ (N + 1) * Wsum N b + Vsum N b else 0 := by
  have step1 : Vsum (N + 1) (b + 1) = ∑ t ∈ (range (N + 1)).powerset,
      if t.card = b ∧ G t ∧ 2 * b ≤ N + 1 then
        (X : ℂ[X]) ^ (majN t + if N ∈ t then 0 else N + 1) else 0 := by
    unfold Vsum
    apply Finset.sum_congr rfl
    intro t ht
    have hu : ∀ x ∈ t, x < N + 1 :=
      fun x hx => Finset.mem_range.1 (Finset.mem_powerset.1 ht hx)
    rw [Vsum_term hu b]
    simp
  rw [step1, Finset.range_add_one, Finset.sum_powerset_insert Finset.notMem_range_self]
  by_cases h : 2 * b ≤ N + 1
  · rw [if_pos h]
    unfold Wsum Vsum
    rw [Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro t ht
      have hN : N ∉ t := fun hmem => by
        have := Finset.mem_range.1 (Finset.mem_powerset.1 ht hmem)
        omega
      by_cases hc : t.card = b ∧ G t
      · rw [if_pos hc, if_pos ⟨hc.1, hc.2, h⟩, if_neg hN, pow_add, mul_comm]
      · rw [if_neg hc, if_neg (fun h' => hc ⟨h'.1, h'.2.1⟩), mul_zero]
    · apply Finset.sum_congr rfl
      intro t ht
      simp [h]
  · rw [if_neg h]
    simp [h]

abbrev Cells (n : ℕ) :=
  {p : Fin 2 × Fin (2 * n + 1) //
    (p.1.val = 0 ∧ 0 < p.2.val) ∨ (p.1.val = 1 ∧ p.2.val < n)}

def isStandard {n : ℕ} (T : Cells n ≃ Fin (3 * n)) : Prop :=
  ∀ a b : Cells n,
    ((a.val.1 = b.val.1 ∧ a.val.2 < b.val.2) ∨
      (a.val.2 = b.val.2 ∧ a.val.1 < b.val.1)) → T a < T b

def majorIndex {n : ℕ} (T : Cells n ≃ Fin (3 * n)) : ℕ :=
  ∑ i : Fin (3 * n),
    if 0 < i.val ∧
      (T.symm ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩).val.1 <
        (T.symm i).val.1 then i.val else 0

open Classical in
noncomputable def tableauPolynomial (n : ℕ) : Polynomial ℂ :=
  ∑ T ∈ Finset.univ.filter isStandard, X ^ majorIndex (n := n) T

section bij

variable {n : ℕ}

def cell1 (c : Fin n) : Cells n :=
  ⟨(1, ⟨c.val, by have := c.isLt; omega⟩), Or.inr ⟨rfl, c.isLt⟩⟩

def cell0 (c : Fin (2 * n)) : Cells n :=
  ⟨(0, ⟨c.val + 1, by have := c.isLt; omega⟩), Or.inl ⟨rfl, Nat.succ_pos _⟩⟩

lemma cell_cases (x : Cells n) : (∃ c, x = cell0 c) ∨ (∃ c, x = cell1 c) := by
  obtain ⟨⟨r, c⟩, h⟩ := x
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ⟨⟨c.val - 1, by have := c.isLt; omega⟩, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · exact Fin.ext h1
    · apply Fin.ext
      show c.val = c.val - 1 + 1
      have h2' : 0 < c.val := h2
      omega
  · right
    refine ⟨⟨c.val, h2⟩, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · exact Fin.ext h1
    · rfl

lemma card_cells (n : ℕ) : Fintype.card (Cells n) = 3 * n := by
  have hbij : Function.Bijective (Sum.elim (cell0 (n := n)) (cell1 (n := n))) := by
    constructor
    · rintro (a | a) (b | b) h
      · have h' : a.val + 1 = b.val + 1 := congrArg (fun x : Cells n => x.val.2.val) h
        exact congrArg Sum.inl (Fin.ext (by omega))
      · have h' : (0 : Fin 2) = 1 := congrArg (fun x : Cells n => x.val.1) h
        exact absurd h' (by decide)
      · have h' : (1 : Fin 2) = 0 := congrArg (fun x : Cells n => x.val.1) h
        exact absurd h' (by decide)
      · have h' : a.val = b.val := congrArg (fun x : Cells n => x.val.2.val) h
        exact congrArg Sum.inr (Fin.ext h')
    · intro x
      rcases cell_cases x with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · exact ⟨Sum.inl c, rfl⟩
      · exact ⟨Sum.inr c, rfl⟩
  rw [← Fintype.card_of_bijective hbij]
  simp
  omega

def rowSet (T : Cells n ≃ Fin (3 * n)) : Finset ℕ :=
  Finset.univ.image (fun c : Fin n => (T (cell1 c)).val)

lemma mem_rowSet (T : Cells n ≃ Fin (3 * n)) (i : Fin (3 * n)) :
    i.val ∈ rowSet T ↔ (T.symm i).val.1 = 1 := by
  unfold rowSet
  rw [Finset.mem_image]
  constructor
  · rintro ⟨c, -, hc⟩
    have : T (cell1 c) = i := Fin.ext hc
    rw [← this, Equiv.symm_apply_apply]
    rfl
  · intro h
    rcases cell_cases (T.symm i) with ⟨c, hc⟩ | ⟨c, hc⟩
    · rw [hc] at h
      exact absurd h (show ¬ ((0 : Fin 2) = 1) by decide)
    · refine ⟨c, Finset.mem_univ _, ?_⟩
      rw [← hc, Equiv.apply_symm_apply]

lemma rowSet_subset (T : Cells n ≃ Fin (3 * n)) : rowSet T ⊆ range (3 * n) := by
  intro j hj
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hj
  exact Finset.mem_range.2 (T (cell1 c)).isLt

lemma rowSet_compl (T : Cells n ≃ Fin (3 * n)) :
    range (3 * n) \ rowSet T = Finset.univ.image (fun c : Fin (2 * n) => (T (cell0 c)).val) := by
  ext j
  simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hj, hn⟩
    rcases cell_cases (T.symm ⟨j, hj⟩) with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact ⟨c, by rw [← hc, Equiv.apply_symm_apply]⟩
    · refine absurd ?_ hn
      exact Finset.mem_image.2 ⟨c, Finset.mem_univ _, by rw [← hc, Equiv.apply_symm_apply]⟩
  · rintro ⟨c, rfl⟩
    refine ⟨(T (cell0 c)).isLt, fun hmem => ?_⟩
    have h := (mem_rowSet T (T (cell0 c))).1 hmem
    rw [Equiv.symm_apply_apply] at h
    exact absurd h (show ¬ ((0 : Fin 2) = 1) by decide)

lemma majorIndex_eq (T : Cells n ≃ Fin (3 * n)) : majorIndex T = majN (rowSet T) := by
  have h3 : ∀ a b : Fin 2, a < b ↔ (¬ a = 1 ∧ b = 1) := by decide
  have hF : ∀ i : Fin (3 * n),
      (if 0 < i.val ∧
        (T.symm ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩).val.1 <
          (T.symm i).val.1 then i.val else 0) =
      (fun j : ℕ => if 0 < j ∧ j - 1 ∉ rowSet T ∧ j ∈ rowSet T then j else 0) i.val := by
    intro i
    have h1 := mem_rowSet T i
    have h2 := mem_rowSet T ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
    simp only [h3, h1, h2]
  unfold majorIndex
  rw [Finset.sum_congr rfl (fun i _ => hF i),
    Fin.sum_univ_eq_sum_range
      (fun j : ℕ => if 0 < j ∧ j - 1 ∉ rowSet T ∧ j ∈ rowSet T then j else 0) (3 * n)]
  unfold majN
  rw [← Finset.sum_subset (rowSet_subset T) (by intro i _ hi; simp [hi])]
  apply Finset.sum_congr rfl
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl | h
  · simp
  · by_cases hm : i - 1 ∈ rowSet T
    · simp [hm]
    · simp [hm, hi, h]

lemma std_row1 {T : Cells n ≃ Fin (3 * n)} (hT : isStandard T) :
    StrictMono (fun c : Fin n => (T (cell1 c)).val) := by
  intro c c' h
  exact Fin.lt_def.1 (hT (cell1 c) (cell1 c') (Or.inl ⟨rfl, Fin.lt_def.2 (Fin.lt_def.1 h)⟩))

lemma std_row0 {T : Cells n ≃ Fin (3 * n)} (hT : isStandard T) :
    StrictMono (fun c : Fin (2 * n) => (T (cell0 c)).val) := by
  intro c c' h
  exact Fin.lt_def.1 (hT (cell0 c) (cell0 c')
    (Or.inl ⟨rfl, Fin.lt_def.2 (Nat.succ_lt_succ (Fin.lt_def.1 h))⟩))

lemma std_col {T : Cells n ≃ Fin (3 * n)} (hT : isStandard T) (c0 : Fin (2 * n)) (c : Fin n)
    (h : c0.val + 1 = c.val) : T (cell0 c0) < T (cell1 c) :=
  hT (cell0 c0) (cell1 c) (Or.inr ⟨Fin.ext h, show (0 : Fin 2) < 1 by decide⟩)

lemma cnt_lt_iff {m : ℕ} (f : Fin m → ℕ) (hf : StrictMono f) (c : Fin m) (j : ℕ) :
    f c < j ↔ c.val < ((Finset.univ.image f).filter (· < j)).card := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ hf.injective]
  constructor
  · intro h
    have hsub : Finset.Iic c ⊆ Finset.univ.filter (fun k => f k < j) := by
      intro k hk
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, lt_of_le_of_lt (hf.monotone (Finset.mem_Iic.1 hk)) h⟩
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega
  · intro h
    by_contra hcon
    have hsub : Finset.univ.filter (fun k => f k < j) ⊆ Finset.Iio c := by
      intro k hk
      rw [Finset.mem_filter] at hk
      rw [Finset.mem_Iio]
      by_contra hk'
      exact hcon (lt_of_le_of_lt (hf.monotone (not_lt.1 hk')) hk.2)
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega

lemma split_count (S : Finset ℕ) (N j : ℕ) (hS : S ⊆ range N) (hj : j ≤ N) :
    (S.filter (· < j)).card + ((range N \ S).filter (· < j)).card = j := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter Finset.disjoint_sdiff),
    ← Finset.filter_union, Finset.union_sdiff_of_subset hS]
  have : (range N).filter (· < j) = range j := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this, Finset.card_range]

lemma forward (T : Cells n ≃ Fin (3 * n)) (hT : isStandard T) :
    (rowSet T).card = n ∧ G (rowSet T) := by
  have h1 := std_row1 hT
  have h0 := std_row0 hT
  constructor
  · unfold rowSet
    rw [Finset.card_image_of_injective _ h1.injective, Finset.card_univ, Fintype.card_fin]
  · intro j hj
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hj
    have hK : ((rowSet T).filter (· < (T (cell1 c)).val)).card ≤ c.val :=
      not_lt.1 ((cnt_lt_iff _ h1 c (T (cell1 c)).val).not.1 (lt_irrefl _))
    have hZ : c.val ≤ ((range (3 * n) \ rowSet T).filter (· < (T (cell1 c)).val)).card := by
      rw [rowSet_compl]
      rcases Nat.eq_zero_or_pos c.val with h | h
      · omega
      · have hc0 : c.val - 1 < 2 * n := by have := c.isLt; omega
        have hlt := std_col hT ⟨c.val - 1, hc0⟩ c (by show c.val - 1 + 1 = c.val; omega)
        have h4 := (cnt_lt_iff _ h0 ⟨c.val - 1, hc0⟩ (T (cell1 c)).val).1 (Fin.lt_def.1 hlt)
        have h5 : c.val - 1 <
            ((Finset.univ.image (fun c : Fin (2 * n) => (T (cell0 c)).val)).filter
              (· < (T (cell1 c)).val)).card := h4
        omega
    have hs := split_count (rowSet T) (3 * n) (T (cell1 c)).val (rowSet_subset T)
      (T (cell1 c)).isLt.le
    show 2 * ((rowSet T).filter (· < (T (cell1 c)).val)).card ≤ (T (cell1 c)).val
    omega

lemma inj_key (T T' : Cells n ≃ Fin (3 * n)) (hT' : isStandard T') (i : Fin (3 * n))
    (hrow : (T.symm i).val.1 = (T'.symm i).val.1)
    (ih : ∀ j : Fin (3 * n), j < i → T.symm j = T'.symm j) :
    ¬ ((T.symm i).val.2 < (T'.symm i).val.2) := by
  intro hlt
  have h1 : T' (T.symm i) < T' (T'.symm i) := hT' _ _ (Or.inl ⟨hrow, hlt⟩)
  rw [Equiv.apply_symm_apply] at h1
  have h2 := ih _ h1
  rw [Equiv.symm_apply_apply] at h2
  have h3 := T.symm.injective h2
  rw [h3] at h1
  exact lt_irrefl _ h1

lemma inj (T T' : Cells n ≃ Fin (3 * n)) (hT : isStandard T) (hT' : isStandard T')
    (h : rowSet T = rowSet T') : T = T' := by
  have key : ∀ k : ℕ, ∀ i : Fin (3 * n), i.val = k → T.symm i = T'.symm i := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hi
      have ih' : ∀ j : Fin (3 * n), j < i → T.symm j = T'.symm j :=
        fun j hj => ih j.val (by rw [← hi]; exact Fin.lt_def.1 hj) j rfl
      have hrow : (T.symm i).val.1 = (T'.symm i).val.1 := by
        have a := mem_rowSet T i
        have b := mem_rowSet T' i
        rw [h] at a
        have hiff : (T.symm i).val.1 = 1 ↔ (T'.symm i).val.1 = 1 := a.symm.trans b
        revert hiff
        generalize (T.symm i).val.1 = r
        generalize (T'.symm i).val.1 = r'
        revert r r'
        decide
      have c1 := inj_key T T' hT' i hrow ih'
      have c2 := inj_key T' T hT i hrow.symm (fun j hj => (ih' j hj).symm)
      apply Subtype.ext
      apply Prod.ext hrow
      exact le_antisymm (not_lt.1 c2) (not_lt.1 c1)
  have hs : T.symm = T'.symm := Equiv.ext (fun i => key i.val i rfl)
  rw [← Equiv.symm_symm T, hs, Equiv.symm_symm]

lemma cnt_mono (A : Finset ℕ) {a b : ℕ} (hab : a ≤ b) :
    (A.filter (· < a)).card ≤ (A.filter (· < b)).card := by
  apply Finset.card_le_card
  intro x hx
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, lt_of_lt_of_le hx.2 hab⟩

lemma cnt_strict (A : Finset ℕ) {a b : ℕ} (ha : a ∈ A) (hab : a < b) :
    (A.filter (· < a)).card < (A.filter (· < b)).card := by
  apply Finset.card_lt_card
  have hsub : A.filter (· < a) ⊆ A.filter (· < b) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, lt_trans hx.2 hab⟩
  rw [Finset.ssubset_iff_of_subset hsub]
  refine ⟨a, Finset.mem_filter.2 ⟨ha, hab⟩, fun h => ?_⟩
  exact lt_irrefl a (Finset.mem_filter.1 h).2

lemma backward (S : Finset ℕ) (hS : S ⊆ range (3 * n)) (hc : S.card = n) (hG : G S) :
    ∃ T : Cells n ≃ Fin (3 * n), isStandard T ∧ rowSet T = S := by
  have hc' : (range (3 * n) \ S).card = 2 * n := by
    rw [Finset.card_sdiff_of_subset hS, hc, Finset.card_range]
    omega
  have hlt1 : ∀ i ∈ S, (S.filter (· < i)).card < n := fun i hi => by
    rw [← hc]
    exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨i, hi, lt_irrefl i⟩)
  have hlt0 : ∀ i ∈ range (3 * n) \ S, ((range (3 * n) \ S).filter (· < i)).card < 2 * n :=
    fun i hi => by
      rw [← hc']
      exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨i, hi, lt_irrefl i⟩)
  have hout : ∀ i : Fin (3 * n), i.val ∉ S → i.val ∈ range (3 * n) \ S :=
    fun i h => Finset.mem_sdiff.2 ⟨Finset.mem_range.2 i.isLt, h⟩
  obtain ⟨g, g_in, g_out⟩ : ∃ g : Fin (3 * n) → Cells n,
      (∀ i : Fin (3 * n), ∀ h : i.val ∈ S,
        g i = cell1 ⟨(S.filter (· < i.val)).card, hlt1 _ h⟩) ∧
      (∀ i : Fin (3 * n), ∀ h : i.val ∉ S,
        g i = cell0 ⟨((range (3 * n) \ S).filter (· < i.val)).card, hlt0 _ (hout i h)⟩) :=
    ⟨fun i => if h : i.val ∈ S then cell1 ⟨(S.filter (· < i.val)).card, hlt1 _ h⟩
      else cell0 ⟨((range (3 * n) \ S).filter (· < i.val)).card, hlt0 _ (hout i h)⟩,
      fun i h => dif_pos h, fun i h => dif_neg h⟩
  have g_row : ∀ i : Fin (3 * n), (g i).val.1 = 1 ↔ i.val ∈ S := by
    intro i
    by_cases h : i.val ∈ S
    · rw [g_in i h]
      exact ⟨fun _ => h, fun _ => rfl⟩
    · rw [g_out i h]
      exact ⟨fun h' => absurd h' (show ¬ ((0 : Fin 2) = 1) by decide), fun h' => absurd h' h⟩
  have g_colin : ∀ i : Fin (3 * n), i.val ∈ S →
      (g i).val.2.val = (S.filter (· < i.val)).card := by
    intro i h
    rw [g_in i h]
    rfl
  have g_colout : ∀ i : Fin (3 * n), i.val ∉ S →
      (g i).val.2.val = ((range (3 * n) \ S).filter (· < i.val)).card + 1 := by
    intro i h
    rw [g_out i h]
    rfl
  have g_ne : ∀ i i' : Fin (3 * n), i.val < i'.val → g i ≠ g i' := by
    intro i i' hlt heq
    have hrow : (g i).val.1 = (g i').val.1 := congrArg (fun x : Cells n => x.val.1) heq
    have hcol : (g i).val.2.val = (g i').val.2.val :=
      congrArg (fun x : Cells n => x.val.2.val) heq
    by_cases hi : i.val ∈ S
    · have hi' : i'.val ∈ S := (g_row i').1 (hrow ▸ (g_row i).2 hi)
      rw [g_colin i hi, g_colin i' hi'] at hcol
      have := cnt_strict S hi hlt
      omega
    · have hi' : i'.val ∉ S := fun h' => hi ((g_row i).1 (hrow.symm ▸ (g_row i').2 h'))
      rw [g_colout i hi, g_colout i' hi'] at hcol
      have := cnt_strict (range (3 * n) \ S) (hout i hi) hlt
      omega
  have g_inj : Function.Injective g := by
    intro i i' heq
    rcases lt_trichotomy i.val i'.val with h | h | h
    · exact absurd heq (g_ne i i' h)
    · exact Fin.ext h
    · exact absurd heq.symm (g_ne i' i h)
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).2 ⟨g_inj, by rw [card_cells, Fintype.card_fin]⟩
  have hTa : ∀ a : Cells n, g ((Equiv.ofBijective g hbij).symm a) = a :=
    fun a => (Equiv.ofBijective g hbij).apply_symm_apply a
  refine ⟨(Equiv.ofBijective g hbij).symm, ?_, ?_⟩
  · intro a b hab
    by_contra hnot
    have hle := Fin.le_def.1 (not_lt.1 hnot)
    rw [← hTa a, ← hTa b] at hab
    generalize (Equiv.ofBijective g hbij).symm a = i at hab hle
    generalize (Equiv.ofBijective g hbij).symm b = i' at hab hle
    rcases hab with ⟨hr, hcol⟩ | ⟨hcol, hr⟩
    · have hcol' := Fin.lt_def.1 hcol
      by_cases hi : i.val ∈ S
      · have hi' : i'.val ∈ S := (g_row i').1 (hr ▸ (g_row i).2 hi)
        rw [g_colin i hi, g_colin i' hi'] at hcol'
        have := cnt_mono S hle
        omega
      · have hi' : i'.val ∉ S := fun h' => hi ((g_row i).1 (hr.symm ▸ (g_row i').2 h'))
        rw [g_colout i hi, g_colout i' hi'] at hcol'
        have := cnt_mono (range (3 * n) \ S) hle
        omega
    · have h3 : ∀ a b : Fin 2, a < b → (¬ a = 1 ∧ b = 1) := by decide
      obtain ⟨hr1, hr2⟩ := h3 _ _ hr
      have hi : i.val ∉ S := fun h => hr1 ((g_row i).2 h)
      have hi' : i'.val ∈ S := (g_row i').1 hr2
      have hcol' := congrArg Fin.val hcol
      rw [g_colout i hi, g_colin i' hi'] at hcol'
      have hne : i'.val ≠ i.val := fun h => hi (h ▸ hi')
      have hg := hG i'.val hi'
      have hsp := split_count S (3 * n) i'.val hS i'.isLt.le
      have hm := cnt_mono (range (3 * n) \ S) hle
      omega
  · ext j
    constructor
    · intro hj
      have hj' := Finset.mem_range.1 (rowSet_subset _ hj)
      have h1 := (mem_rowSet (Equiv.ofBijective g hbij).symm ⟨j, hj'⟩).1 hj
      exact (g_row ⟨j, hj'⟩).1 h1
    · intro hj
      have hj' := Finset.mem_range.1 (hS hj)
      exact (mem_rowSet (Equiv.ofBijective g hbij).symm ⟨j, hj'⟩).2 ((g_row ⟨j, hj'⟩).2 hj)

open Classical in
lemma tab_eq (n : ℕ) : tableauPolynomial n = Wsum (3 * n) n := by
  unfold tableauPolynomial Wsum
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun T _ => rowSet T)
  · intro T hT
    have hT' := (Finset.mem_filter.1 hT).2
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨rowSet_subset T, forward T hT'⟩
  · intro T hT T' hT' h
    exact inj T T' (Finset.mem_filter.1 hT).2 (Finset.mem_filter.1 hT').2 h
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    obtain ⟨T, hstd, hrow⟩ := backward S hS.1 hS.2.1 hS.2.2
    exact ⟨T, Finset.mem_filter.2 ⟨Finset.mem_univ _, hstd⟩, hrow⟩
  · intro T hT
    rw [majorIndex_eq]

end bij

theorem bridge (qI : ℕ → ℂ[X]) (qC : ℕ → ℕ → ℂ[X]) (tab : ℕ → ℂ[X])
    (hqI : ∀ n, qI n = ∑ j ∈ Finset.range n, X ^ j)
    (hqC : qC 0 0 = 1 ∧ (∀ k, qC 0 (k + 1) = 0) ∧ (∀ n, qC (n + 1) 0 = 1) ∧
      ∀ n k, qC (n + 1) (k + 1) = qC n (k + 1) + X ^ (n - k) * qC n k)
    (htab : ∀ n, tab n = tableauPolynomial n) :
    ∀ n : ℕ, 0 < n →
      ∃ forest : Polynomial ℂ,
        qI (2 * n + 2) * forest = qI (n + 2) * qC (3 * n + 1) n ∧
        ∀ z : ℂ, (z ^ n = 1 ∨ z ^ (n + 2) = 1) →
          (tab n).eval z = forest.eval z := by
  have hqc : ∀ N k, qC N k = qc N k := by
    intro N
    induction N with
    | zero =>
      intro k
      cases k with
      | zero => rw [hqC.1]; rfl
      | succ k => rw [hqC.2.1]; rfl
    | succ N ih =>
      intro k
      cases k with
      | zero => rw [hqC.2.2.1]; rfl
      | succ k => rw [hqC.2.2.2, ih, ih, qc_succ]
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e3 : 3 * (m + 1) = 3 * m + 3 := by ring
  have hcf := (closed_form Wsum Vsum Wsum_zero Vsum_zero Wsum_succ Vsum_zero_right Vsum_succ
    (3 * (m + 1)) (m + 1)).1 (by omega)
  have htabeq : tab (m + 1) = qc (3 * m + 3) (m + 1) - qc2 (3 * m + 3) (m + 1) := by
    rw [htab, tab_eq, hcf, e3]
  have ab1 := qc_absorb (3 * m + 3) m
  have ab2 := qc2_absorb (3 * m + 3) m
  have ex1 : 3 * m + 3 - m = 2 * m + 3 := by omega
  have ex2 : 3 * m + 3 + 1 - m = 2 * m + 4 := by omega
  rw [ex1] at ab1
  rw [ex2] at ab2
  refine ⟨qc (3 * m + 3) (m + 1) - X ^ (m + 3) * qc2 (3 * m + 3) (m + 1), ?_, ?_⟩
  · have hq : qC (3 * (m + 1) + 1) (m + 1) =
        qc (3 * m + 3) (m + 1) + X ^ (2 * m + 3) * qc (3 * m + 3) m := by
      rw [hqc, e3, qc_succ, ex1]
    rw [hq, hqI, hqI]
    have h1 := mul_geom_sum (X : ℂ[X]) (2 * (m + 1) + 2)
    have h2 := mul_geom_sum (X : ℂ[X]) (m + 1 + 2)
    have hX : (X - 1 : ℂ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℂ)
    apply mul_left_cancel₀ hX
    have e5 : (X : ℂ[X]) ^ (2 * (m + 1) + 2) = X ^ (2 * m + 4) := by ring
    have e6 : (X : ℂ[X]) ^ (m + 1 + 2) = X ^ (m + 3) := by ring
    rw [e5] at h1
    rw [e6] at h2
    linear_combination (qc (3 * m + 3) (m + 1) - X ^ (m + 3) * qc2 (3 * m + 3) (m + 1)) * h1 -
      (qc (3 * m + 3) (m + 1) + X ^ (2 * m + 3) * qc (3 * m + 3) m) * h2 +
      X ^ (m + 3) * ab1 - X ^ (m + 3) * ab2
  · intro z hz
    rw [htabeq]
    simp only [eval_sub, eval_mul, eval_pow, eval_X]
    have key : (z ^ (m + 3) - 1) * (qc2 (3 * m + 3) (m + 1)).eval z = 0 := by
      rcases hz with hz | hz
      · by_cases h2 : z ^ 2 = 1
        · have : z ^ (m + 3) = 1 := by
            rw [show m + 3 = (m + 1) + 2 by ring, pow_add, hz, h2, one_mul]
          rw [this]; ring
        · have hz1 : z ≠ 1 := fun h => h2 (by rw [h]; ring)
          have E1 := congrArg (eval z) ab1
          have E2 := congrArg (eval z) ab2
          simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one] at E1 E2
          have p1 : z ^ (2 * m + 3) = z := by
            rw [show 2 * m + 3 = (m + 1) + (m + 1) + 1 by ring, pow_add, pow_add, hz]; ring
          have p2 : z ^ (2 * m + 4) = z ^ 2 := by
            rw [show 2 * m + 4 = (m + 1) + (m + 1) + 2 by ring, pow_add, pow_add, hz]; ring
          rw [hz, p1] at E1
          rw [p2] at E2
          have hc1 : (qc (3 * m + 3) m).eval z = 0 := by
            have h0 : (qc (3 * m + 3) m).eval z * (z - 1) = 0 := by rw [← E1]; ring
            exact (mul_eq_zero.1 h0).resolve_right (sub_ne_zero.2 hz1)
          rw [hc1, zero_mul] at E2
          have hc2 : (qc2 (3 * m + 3) (m + 1)).eval z = 0 :=
            (mul_eq_zero.1 E2).resolve_right (sub_ne_zero.2 h2)
          rw [hc2, mul_zero]
      · have : z ^ (m + 3) = 1 := by
          rw [show m + 3 = m + 1 + 2 by ring]; exact hz
        rw [this]; ring
    linear_combination key

end MO424601

theorem OMA.solution : type_of% @OMA.S_mo_424601.main := by
  exact MO424601.bridge _ _ _ (fun n => rfl) ⟨rfl, fun k => rfl, fun n => rfl, fun n k => rfl⟩
    (fun n => rfl)
