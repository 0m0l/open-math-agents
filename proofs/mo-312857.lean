import OMAStatements.S_mo_312857

open OMA.S_mo_312857

namespace OMA.P_mo_312857

open Finset

def P {n : ℕ} (I J : Interval n) : Prop :=
  left J ≤ left I ∧ left I ≤ right J ∧ right J ≤ right I

instance {n : ℕ} (I J : Interval n) : Decidable (P I J) :=
  inferInstanceAs (Decidable (_ ∧ _))

def Q (a b c d : ℕ) : Prop := (a ≤ d ∧ d ≤ b) ∧ (c ≤ a ∧ ¬(c = a ∧ d = b))

instance (a b c d : ℕ) : Decidable (Q a b c d) :=
  inferInstanceAs (Decidable (_ ∧ _))

def hgen (k : Type*) [Field k] {n : ℕ} (I J : Interval n) (t : ℕ) : k :=
  if P I J then canonical k I J t else 0

lemma left_le_right {n : ℕ} (I : Interval n) : left I ≤ right I :=
  Nat.lt_succ_iff.mp I.2.isLt

lemma P_self {n : ℕ} (I : Interval n) : P I I :=
  ⟨le_rfl, left_le_right I, le_rfl⟩

lemma isMap_iff {k : Type*} [Field k] {n : ℕ} (I J : Interval n) (f : ℕ → k) :
    IsMap k I J f ↔ Line k (hgen k I J) f := by
  simp only [IsMap, Line, hgen, canonical, transition]
  have hab : left I ≤ right I := left_le_right I
  constructor
  · rintro ⟨hs, hn⟩
    refine ⟨f (left I), funext fun t => ?_⟩
    by_cases ht : Contains I t ∧ Contains J t
    · have ht' : (left I ≤ t ∧ t ≤ right I) ∧ (left J ≤ t ∧ t ≤ right J) := ht
      by_cases hP : P I J
      · have hP' : left J ≤ left I ∧ left I ≤ right J ∧ right J ≤ right I := hP
        rw [if_pos hP, if_pos ht, mul_one]
        have h := hn (left I) t (by omega)
        rw [if_pos (show Contains J (left I) ∧ Contains J t by unfold Contains; omega),
          if_pos (show Contains I (left I) ∧ Contains I t by unfold Contains; omega),
          one_mul, mul_one] at h
        exact h.symm
      · have hP' : ¬(left J ≤ left I ∧ left I ≤ right J ∧ right J ≤ right I) := hP
        rw [if_neg hP, mul_zero]
        by_cases hc : left J ≤ left I
        · have h := hn t (right J) (by omega)
          rw [if_pos (show Contains J t ∧ Contains J (right J) by unfold Contains; omega),
            if_neg (show ¬(Contains I t ∧ Contains I (right J)) by unfold Contains; omega),
            one_mul, mul_zero] at h
          exact h
        · have h := hn (left I) t (by omega)
          rw [if_neg (show ¬(Contains J (left I) ∧ Contains J t) by unfold Contains; omega),
            if_pos (show Contains I (left I) ∧ Contains I t by unfold Contains; omega),
            zero_mul, mul_one] at h
          exact h.symm
    · rw [hs t ht]
      by_cases hP : P I J
      · rw [if_pos hP, if_neg ht, mul_zero]
      · rw [if_neg hP, mul_zero]
  · rintro ⟨c0, rfl⟩
    beta_reduce
    constructor
    · intro t ht
      split_ifs <;> first | (exfalso; simp only [Contains, P] at *; omega) | (simp only [Contains, P] at *; done) | simp
    · intro s t hst
      split_ifs <;> first | (exfalso; simp only [Contains, P] at *; omega) | (simp only [Contains, P] at *; done) | simp

lemma hgen_ne {k : Type*} [Field k] {n : ℕ} (I J : Interval n) (hP : P I J) :
    hgen k I J ≠ 0 := by
  intro h
  have hP' := hP
  simp only [P] at hP'
  have hab := left_le_right I
  have h0 := congrFun h (left I)
  simp only [hgen, Pi.zero_apply] at h0
  rw [if_pos hP] at h0
  have hc : Contains I (left I) ∧ Contains J (left I) := by
    unfold Contains; omega
  rw [canonical, if_pos hc] at h0
  exact one_ne_zero h0

lemma hgen_self {k : Type*} [Field k] {n : ℕ} (I : Interval n) :
    hgen k I I = canonical k I I := by
  funext t
  simp only [hgen]
  rw [if_pos (P_self I)]

lemma diag {k : Type*} [Field k] {n : ℕ} (I : Interval n) :
    ∀ f, IsMap k I I f ↔ Line k (canonical k I I) f := by
  intro f
  rw [isMap_iff, hgen_self]

lemma corner_iff {k : Type*} [Field k] {n : ℕ} (I J : Interval n) :
    (∃ g : ℕ → k, g ≠ 0 ∧ ∀ f, IsMap k I J f ↔ Line k g f) ↔ P I J := by
  constructor
  · rintro ⟨g, hg, h⟩
    by_contra hP
    have hm : IsMap k I J g := (h g).2 ⟨1, funext fun t => (one_mul (g t)).symm⟩
    obtain ⟨c, hc⟩ := (isMap_iff I J g).1 hm
    apply hg
    rw [hc]
    funext t
    simp [hgen, hP]
  · intro hP
    exact ⟨hgen k I J, hgen_ne I J hP, fun f => isMap_iff I J f⟩

lemma zero_iff {k : Type*} [Field k] {n : ℕ} (I J : Interval n) :
    (∀ f, IsMap k J I f ↔ f = 0) ↔ ¬ P J I := by
  constructor
  · intro h hP
    apply hgen_ne (k := k) J I hP
    exact (h _).1 ((isMap_iff J I _).2 ⟨1, funext fun t => (one_mul _).symm⟩)
  · intro hP f
    rw [isMap_iff]
    constructor
    · rintro ⟨c, rfl⟩
      funext t
      simp [hgen, hP]
    · rintro rfl
      exact ⟨0, funext fun t => by simp⟩

lemma oneArrow_iff {k : Type*} [Field k] {n : ℕ} (I J : Interval n) :
    (I ≠ J ∧ OneArrowEnd k I J) ↔ (P I J ∧ ¬ P J I) := by
  unfold OneArrowEnd
  constructor
  · rintro ⟨-, -, -, h3, h4⟩
    exact ⟨(corner_iff I J).1 h3, (zero_iff I J).1 h4⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, diag I, diag J, (corner_iff I J).2 h1, (zero_iff I J).2 h2⟩
    rintro rfl
    exact h2 h1

lemma PQ_iff {n : ℕ} (I J : Interval n) :
    (P I J ∧ ¬ P J I) ↔ Q (left I) (right I) (left J) (right J) := by
  simp only [P, Q]
  constructor
  · intro h; omega
  · intro h; omega

lemma sumI (n : ℕ) (F : ℕ → ℕ → ℕ) :
    ∑ I : Interval n, F (left I) (right I) = ∑ b ∈ range n, ∑ a ∈ range (b+1), F a b := by
  rw [Fintype.sum_sigma]
  refine Eq.trans ?_ (Fin.sum_univ_eq_sum_range (fun b => ∑ a ∈ range (b+1), F a b) n)
  apply Finset.sum_congr rfl
  intro b _
  exact Fin.sum_univ_eq_sum_range (fun a => F a b.val) (b.val+1)

lemma sum4 (n : ℕ) :
    ∑ p : Interval n × Interval n,
      (if Q (left p.1) (right p.1) (left p.2) (right p.2) then 1 else 0) =
    ∑ b ∈ range n, ∑ a ∈ range (b+1), ∑ d ∈ range n, ∑ c ∈ range (d+1),
      (if Q a b c d then 1 else 0) := by
  rw [Fintype.sum_prod_type]
  refine (sumI n (fun a b => ∑ J : Interval n,
    if Q a b (left J) (right J) then 1 else 0)).trans ?_
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  exact sumI n (fun c d => if Q a b c d then 1 else 0)

def q (a b d N : ℕ) : ℕ :=
  if a ≤ d ∧ d ≤ b then min N (a+1) - (if d = b ∧ a < N then 1 else 0) else 0

lemma E1 (a b d N : ℕ) :
    ∑ c ∈ range N, (if Q a b c d then 1 else 0) = q a b d N := by
  induction N with
  | zero => simp only [Finset.sum_range_zero, q]; split_ifs <;> omega
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    unfold q
    split_ifs <;> (try simp only [Q] at *) <;> omega

lemma E2a (a b N : ℕ) (hN : N ≤ b) :
    ∑ d ∈ range N, q a b d (d+1) = (N - a) * (a+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    simp only [q]
    by_cases h : a ≤ N
    · rw [if_pos (by omega), if_neg (by omega),
        show min (N+1) (a+1) = a+1 by omega, Nat.sub_zero,
        show N + 1 - a = (N - a) + 1 by omega]
      ring
    · rw [if_neg (by omega), show N + 1 - a = 0 by omega, show N - a = 0 by omega]
      simp

lemma E2 (a b N : ℕ) (hab : a ≤ b) (hbN : b < N) :
    ∑ d ∈ range N, q a b d (d+1) = (b - a) * (a+1) + a := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [Finset.sum_range_succ]
    by_cases hb : b < N
    · rw [ih hb]
      simp only [q]
      rw [if_neg (by omega), Nat.add_zero]
    · have hNb : N = b := by omega
      rw [E2a a b N (by omega)]
      simp only [q]
      rw [if_pos (show a ≤ N ∧ N ≤ b by omega), if_pos (show N = b ∧ a < N + 1 by omega),
        show min (N+1) (a+1) = a+1 by omega, Nat.add_sub_cancel, hNb]

lemma gauss (b : ℕ) : 2 * ∑ a ∈ range (b+1), (a+1) = (b+1)*(b+2) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

lemma E3 (b : ℕ) : 6 * ∑ a ∈ range (b+1), ((b - a) * (a+1) + a) = b*(b+1)*(b+5) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h1 : ∑ a ∈ range (b+1), ((b + 1 - a) * (a+1) + a) =
        ∑ a ∈ range (b+1), ((b - a) * (a+1) + a) + ∑ a ∈ range (b+1), (a+1) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mem_range] at ha
      rw [show b + 1 - a = (b - a) + 1 by omega]
      ring
    rw [Finset.sum_range_succ, h1, Nat.sub_self, zero_mul, zero_add]
    have h2 := gauss b
    nlinarith [ih, h2]

lemma E4 (m : ℕ) :
    24 * ∑ b ∈ range (m+1), ∑ a ∈ range (b+1), ((b - a) * (a+1) + a) =
      m * (m+1) * (m+2) * (m+7) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add]
    have h := E3 (m+1)
    nlinarith [ih, h]

end OMA.P_mo_312857

open OMA.P_mo_312857 Finset
theorem OMA.solution : type_of% @OMA.S_mo_312857.main := by
  intro k _ m
  have key : ∀ p : Interval (m+1) × Interval (m+1),
      (p.1 ≠ p.2 ∧ OneArrowEnd k p.1 p.2) ↔
        Q (left p.1) (right p.1) (left p.2) (right p.2) :=
    fun p => (oneArrow_iff p.1 p.2).trans (PQ_iff p.1 p.2)
  rw [Nat.card_congr (Equiv.subtypeEquivRight key), Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter, sum4]
  have hsum : ∑ b ∈ range (m+1), ∑ a ∈ range (b+1), ∑ d ∈ range (m+1),
      ∑ c ∈ range (d+1), (if Q a b c d then 1 else 0) =
      ∑ b ∈ range (m+1), ∑ a ∈ range (b+1), ((b - a) * (a+1) + a) := by
    apply Finset.sum_congr rfl
    intro b hb
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mem_range] at hb ha
    simp only [E1]
    exact E2 a b (m+1) (by omega) hb
  rw [hsum, E4]
