import OMAStatements.S_mo_426513

namespace OMA.P_mo_426513

open OMA.S_mo_426513
open Classical

/-! ### 1. Ordered Field Arithmetic, Order, and Finite Extremum Lemmas -/

private theorem of_add_zero (K : OrderedField) (a : K.R) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem of_add_right_neg (K : OrderedField) (a : K.R) : K.add a (K.neg a) = K.zero := by
  rw [K.add_comm, K.add_left_neg]

private theorem of_neg_neg (K : OrderedField) (a : K.R) : K.neg (K.neg a) = a := by
  have h := congrArg (K.add a) (K.add_left_neg (K.neg a))
  rw [of_add_zero, ← K.add_assoc, K.add_comm a (K.neg (K.neg a)), K.add_assoc,
      of_add_right_neg, of_add_zero] at h
  exact h

private theorem of_neg_zero (K : OrderedField) : K.neg K.zero = K.zero := by
  have h := K.add_left_neg K.zero
  rw [of_add_zero] at h
  exact h

private theorem of_neg_add (K : OrderedField) (a b : K.R) :
    K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  have h0 : K.add (K.add (K.neg a) (K.neg b)) (K.add a b) = K.zero := by
    rw [K.add_assoc, ← K.add_assoc (K.neg b) a b, K.add_comm (K.neg b) a, K.add_assoc,
        K.add_left_neg, of_add_zero, K.add_left_neg]
  have h := congrArg (fun t => K.add t (K.neg (K.add a b))) h0
  rw [K.zero_add, K.add_assoc, of_add_right_neg, of_add_zero] at h
  exact h.symm

private theorem of_sub_self (K : OrderedField) (a : K.R) : ofSub K a a = K.zero :=
  of_add_right_neg K a

private theorem of_sub_zero (K : OrderedField) (a : K.R) : ofSub K a K.zero = a := by
  dsimp [ofSub]
  rw [of_neg_zero, of_add_zero]

private theorem of_neg_sub (K : OrderedField) (a b : K.R) :
    K.neg (ofSub K a b) = ofSub K b a := by
  dsimp [ofSub]
  rw [of_neg_add, of_neg_neg, K.add_comm]

private theorem of_sub_add_sub (K : OrderedField) (a b c : K.R) :
    K.add (ofSub K a b) (ofSub K b c) = ofSub K a c := by
  dsimp [ofSub]
  rw [K.add_assoc, ← K.add_assoc (K.neg b) b (K.neg c), K.add_left_neg, K.zero_add]

private theorem of_sub_add_cancel (K : OrderedField) (a b : K.R) :
    K.add (ofSub K a b) b = a := by
  dsimp [ofSub]
  rw [K.add_assoc, K.add_left_neg, of_add_zero]

private theorem of_mul_zero (K : OrderedField) (a : K.R) : K.mul a K.zero = K.zero := by
  have h0 : K.add (K.mul a K.zero) (K.mul a K.zero) = K.mul a K.zero := by
    rw [← K.left_distrib, K.zero_add]
  have h := congrArg (K.add (K.neg (K.mul a K.zero))) h0
  rw [← K.add_assoc, K.add_left_neg, K.zero_add] at h
  exact h

private theorem of_zero_mul (K : OrderedField) (a : K.R) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, of_mul_zero]

private theorem of_mul_one (K : OrderedField) (a : K.R) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem of_right_distrib (K : OrderedField) (a b c : K.R) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private theorem of_mul_neg (K : OrderedField) (a b : K.R) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  have h0 : K.add (K.mul a (K.neg b)) (K.mul a b) = K.zero := by
    rw [← K.left_distrib, K.add_left_neg, of_mul_zero]
  have h := congrArg (fun t => K.add t (K.neg (K.mul a b))) h0
  rw [K.zero_add, K.add_assoc, of_add_right_neg, of_add_zero] at h
  exact h

private theorem of_neg_mul (K : OrderedField) (a b : K.R) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, of_mul_neg, K.mul_comm]

private theorem of_mul_sub (K : OrderedField) (a b c : K.R) :
    K.mul a (ofSub K b c) = ofSub K (K.mul a b) (K.mul a c) := by
  dsimp [ofSub]
  rw [K.left_distrib, of_mul_neg]

private theorem of_sub_mul (K : OrderedField) (a b c : K.R) :
    K.mul (ofSub K a b) c = ofSub K (K.mul a c) (K.mul b c) := by
  dsimp [ofSub]
  rw [of_right_distrib, of_neg_mul]

private theorem of_inv_mul_cancel (K : OrderedField) {a : K.R} (ha : a ≠ K.zero) :
    K.mul (K.inv a) a = K.one := by
  rw [K.mul_comm, K.mul_inv_cancel a ha]

private theorem of_lt_trans (K : OrderedField) {a b c : K.R}
    (h1 : ofLt K a b) (h2 : ofLt K b c) : ofLt K a c :=
  ⟨K.le_trans a b c h1.1 h2.1, fun heq => h1.2 (K.le_antisymm a b h1.1 (heq ▸ h2.1))⟩

private theorem of_lt_of_lt_of_le (K : OrderedField) {a b c : K.R}
    (h1 : ofLt K a b) (h2 : K.le b c) : ofLt K a c :=
  ⟨K.le_trans a b c h1.1 h2, fun heq => h1.2 (K.le_antisymm a b h1.1 (heq ▸ h2))⟩

private theorem of_lt_of_le_of_lt (K : OrderedField) {a b c : K.R}
    (h1 : K.le a b) (h2 : ofLt K b c) : ofLt K a c :=
  ⟨K.le_trans a b c h1 h2.1, fun heq => h2.2 (K.le_antisymm b c h2.1 (heq ▸ h1))⟩

private theorem of_add_le_add_right (K : OrderedField) {a b : K.R} (c : K.R)
    (h : K.le a b) : K.le (K.add a c) (K.add b c) := by
  rw [K.add_comm a c, K.add_comm b c]
  exact K.add_le_add_left a b c h

private theorem of_add_le_add (K : OrderedField) {a b c d : K.R}
    (h1 : K.le a b) (h2 : K.le c d) : K.le (K.add a c) (K.add b d) :=
  K.le_trans _ _ _ (of_add_le_add_right K c h1) (K.add_le_add_left c d b h2)

private theorem of_add_lt_add_left (K : OrderedField) {a b : K.R} (c : K.R)
    (h : ofLt K a b) : ofLt K (K.add c a) (K.add c b) := by
  refine ⟨K.add_le_add_left a b c h.1, fun heq => h.2 ?_⟩
  have h' := congrArg (K.add (K.neg c)) heq
  rw [← K.add_assoc, ← K.add_assoc, K.add_left_neg, K.zero_add, K.zero_add] at h'
  exact h'

private theorem of_add_lt_add_right (K : OrderedField) {a b : K.R} (c : K.R)
    (h : ofLt K a b) : ofLt K (K.add a c) (K.add b c) := by
  rw [K.add_comm a c, K.add_comm b c]
  exact of_add_lt_add_left K c h

private theorem of_add_lt_add (K : OrderedField) {a b c d : K.R}
    (h1 : ofLt K a b) (h2 : ofLt K c d) : ofLt K (K.add a c) (K.add b d) :=
  of_lt_trans K (of_add_lt_add_right K c h1) (of_add_lt_add_left K b h2)

private theorem of_add_lt_add_of_le_of_lt (K : OrderedField) {a b c d : K.R}
    (h1 : K.le a b) (h2 : ofLt K c d) : ofLt K (K.add a c) (K.add b d) :=
  of_lt_of_le_of_lt K (of_add_le_add_right K c h1) (of_add_lt_add_left K b h2)

private theorem of_neg_le_neg (K : OrderedField) {a b : K.R} (h : K.le a b) :
    K.le (K.neg b) (K.neg a) := by
  have h1 := K.add_le_add_left a b (K.add (K.neg a) (K.neg b)) h
  rw [K.add_comm (K.neg a) (K.neg b), K.add_assoc, K.add_left_neg, of_add_zero] at h1
  rw [K.add_assoc, K.add_comm (K.neg a) b, ← K.add_assoc, K.add_left_neg, K.zero_add] at h1
  exact h1

private theorem of_sub_pos (K : OrderedField) {a b : K.R} (h : ofLt K a b) :
    ofLt K K.zero (ofSub K b a) := by
  have h1 := of_add_lt_add_right K (K.neg a) h
  rw [of_add_right_neg] at h1
  exact h1

private theorem of_zero_lt_one (K : OrderedField) : ofLt K K.zero K.one := by
  refine ⟨?_, K.zero_ne_one⟩
  rcases K.le_total K.zero K.one with h | h
  · exact h
  · exfalso
    have hneg : K.le K.zero (K.neg K.one) := by
      have h1 := of_neg_le_neg K h
      rw [of_neg_zero] at h1
      exact h1
    have hsq := K.mul_nonneg (K.neg K.one) (K.neg K.one) hneg hneg
    rw [of_mul_neg, of_neg_mul, of_neg_neg, K.one_mul] at hsq
    exact K.zero_ne_one (K.le_antisymm K.zero K.one hsq h)

private theorem of_mul_pos (K : OrderedField) {a b : K.R}
    (ha : ofLt K K.zero a) (hb : ofLt K K.zero b) : ofLt K K.zero (K.mul a b) := by
  refine ⟨K.mul_nonneg a b ha.1 hb.1, fun heq => ?_⟩
  have ha0 : a ≠ K.zero := fun h => ha.2 h.symm
  have h1 := congrArg (K.mul (K.inv a)) heq
  rw [of_mul_zero, ← K.mul_assoc, of_inv_mul_cancel K ha0, K.one_mul] at h1
  exact hb.2 h1

private theorem of_mul_le_mul_of_nonneg_left (K : OrderedField) {a b c : K.R}
    (hc : K.le K.zero c) (h : K.le a b) : K.le (K.mul c a) (K.mul c b) := by
  have hsub : K.le K.zero (ofSub K b a) := by
    have h1 := of_add_le_add_right K (K.neg a) h
    rw [of_add_right_neg] at h1
    exact h1
  have hm := K.mul_nonneg c (ofSub K b a) hc hsub
  rw [of_mul_sub] at hm
  have h2 := of_add_le_add_right K (K.mul c a) hm
  rw [K.zero_add, of_sub_add_cancel] at h2
  exact h2

private theorem of_mul_lt_mul_of_pos_left (K : OrderedField) {a b c : K.R}
    (hc : ofLt K K.zero c) (h : ofLt K a b) : ofLt K (K.mul c a) (K.mul c b) := by
  have hm := of_mul_pos K hc (of_sub_pos K h)
  rw [of_mul_sub] at hm
  have h2 := of_add_lt_add_right K (K.mul c a) hm
  rw [K.zero_add, of_sub_add_cancel] at h2
  exact h2

private theorem of_mul_lt_mul_of_pos_right (K : OrderedField) {a b c : K.R}
    (hc : ofLt K K.zero c) (h : ofLt K a b) : ofLt K (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm a c, K.mul_comm b c]
  exact of_mul_lt_mul_of_pos_left K hc h

private theorem of_inv_pos (K : OrderedField) {a : K.R} (ha : ofLt K K.zero a) :
    ofLt K K.zero (K.inv a) := by
  have ha0 : a ≠ K.zero := fun h => ha.2 h.symm
  rcases K.le_total K.zero (K.inv a) with hle | hle
  · refine ⟨hle, fun heq => ?_⟩
    have hm := K.mul_inv_cancel a ha0
    rw [← heq, of_mul_zero] at hm
    exact K.zero_ne_one hm
  · exfalso
    have hneg : K.le K.zero (K.neg (K.inv a)) := by
      have h1 := of_neg_le_neg K hle
      rw [of_neg_zero] at h1
      exact h1
    have hm := K.mul_nonneg a (K.neg (K.inv a)) ha.1 hneg
    rw [of_mul_neg, K.mul_inv_cancel a ha0] at hm
    have h1 := of_neg_le_neg K hm
    rw [of_neg_neg, of_neg_zero] at h1
    exact (of_zero_lt_one K).2 (K.le_antisymm K.zero K.one (of_zero_lt_one K).1 h1)

private def ofTwo (K : OrderedField) : K.R := K.add K.one K.one

private def ofThree (K : OrderedField) : K.R := K.add (ofTwo K) K.one

private theorem of_zero_lt_two (K : OrderedField) : ofLt K K.zero (ofTwo K) := by
  have h1 := of_zero_lt_one K
  have h := of_add_lt_add K h1 h1
  rw [K.zero_add] at h
  exact h

private theorem of_zero_lt_three (K : OrderedField) : ofLt K K.zero (ofThree K) := by
  have h := of_add_lt_add K (of_zero_lt_two K) (of_zero_lt_one K)
  rw [K.zero_add] at h
  exact h

private def ofHalf (K : OrderedField) : K.R := K.inv (ofTwo K)

private def ofThird (K : OrderedField) : K.R := K.inv (ofThree K)

private theorem of_zero_lt_half (K : OrderedField) : ofLt K K.zero (ofHalf K) :=
  of_inv_pos K (of_zero_lt_two K)

private theorem of_zero_lt_third (K : OrderedField) : ofLt K K.zero (ofThird K) :=
  of_inv_pos K (of_zero_lt_three K)

private theorem of_half_add_half (K : OrderedField) (a : K.R) :
    K.add (K.mul (ofHalf K) a) (K.mul (ofHalf K) a) = a := by
  rw [← of_right_distrib]
  have h2 : K.add (ofHalf K) (ofHalf K) = K.one := by
    have h := of_inv_mul_cancel K (fun heq => (of_zero_lt_two K).2 heq.symm)
    dsimp [ofTwo] at h
    rw [K.left_distrib, of_mul_one] at h
    exact h
  rw [h2, K.one_mul]

private theorem of_third_add_third_add_third (K : OrderedField) (a : K.R) :
    K.add (K.add (K.mul (ofThird K) a) (K.mul (ofThird K) a)) (K.mul (ofThird K) a) = a := by
  rw [← of_right_distrib, ← of_right_distrib]
  have h3 : K.add (K.add (ofThird K) (ofThird K)) (ofThird K) = K.one := by
    have h := of_inv_mul_cancel K (fun heq => (of_zero_lt_three K).2 heq.symm)
    dsimp [ofThree, ofTwo] at h
    rw [K.left_distrib, K.left_distrib, of_mul_one] at h
    exact h
  rw [h3, K.one_mul]

private noncomputable def ofMin (K : OrderedField) (a b : K.R) : K.R :=
  if K.le a b then a else b

private theorem ofMin_le_left (K : OrderedField) (a b : K.R) : K.le (ofMin K a b) a := by
  dsimp [ofMin]
  split
  · exact K.le_refl a
  · next h =>
    rcases K.le_total a b with h1 | h2
    · exact False.elim (h h1)
    · exact h2

private theorem ofMin_le_right (K : OrderedField) (a b : K.R) : K.le (ofMin K a b) b := by
  dsimp [ofMin]
  split
  · next h => exact h
  · exact K.le_refl b

private theorem ofMin_pos (K : OrderedField) {a b : K.R}
    (ha : ofLt K K.zero a) (hb : ofLt K K.zero b) : ofLt K K.zero (ofMin K a b) := by
  dsimp [ofMin]
  split
  · exact ha
  · exact hb

private noncomputable def ofMax (K : OrderedField) (a b : K.R) : K.R :=
  if K.le a b then b else a

private theorem le_ofMax_left (K : OrderedField) (a b : K.R) : K.le a (ofMax K a b) := by
  dsimp [ofMax]
  split
  · next h => exact h
  · exact K.le_refl a

private theorem le_ofMax_right (K : OrderedField) (a b : K.R) : K.le b (ofMax K a b) := by
  dsimp [ofMax]
  split
  · exact K.le_refl b
  · next h =>
    rcases K.le_total a b with h1 | h2
    · exact False.elim (h h1)
    · exact h2

private noncomputable def ofAbs (K : OrderedField) (a : K.R) : K.R :=
  ofMax K a (K.neg a)

private theorem le_ofAbs (K : OrderedField) (a : K.R) : K.le a (ofAbs K a) :=
  le_ofMax_left K a (K.neg a)

private theorem neg_le_ofAbs (K : OrderedField) (a : K.R) : K.le (K.neg a) (ofAbs K a) :=
  le_ofMax_right K a (K.neg a)

private theorem ofAbs_nonneg (K : OrderedField) (a : K.R) : K.le K.zero (ofAbs K a) := by
  rcases K.le_total K.zero a with h | h
  · exact K.le_trans _ _ _ h (le_ofAbs K a)
  · have h1 := of_neg_le_neg K h
    rw [of_neg_zero] at h1
    exact K.le_trans _ _ _ h1 (neg_le_ofAbs K a)

private theorem ofAbs_zero (K : OrderedField) : ofAbs K K.zero = K.zero := by
  dsimp [ofAbs, ofMax]
  rw [of_neg_zero]
  split <;> rfl

private theorem ofAbs_add_le (K : OrderedField) (a b : K.R) :
    K.le (ofAbs K (K.add a b)) (K.add (ofAbs K a) (ofAbs K b)) := by
  dsimp [ofAbs, ofMax]
  split
  · rw [of_neg_add]
    exact of_add_le_add K (neg_le_ofAbs K a) (neg_le_ofAbs K b)
  · exact of_add_le_add K (le_ofAbs K a) (le_ofAbs K b)

private theorem ofAbs_pos_of_ne_zero (K : OrderedField) {a : K.R} (ha : a ≠ K.zero) :
    ofLt K K.zero (ofAbs K a) := by
  refine ⟨ofAbs_nonneg K a, fun heq => ha ?_⟩
  have h1 : K.le a K.zero := heq ▸ le_ofAbs K a
  have h2 : K.le (K.neg a) K.zero := heq ▸ neg_le_ofAbs K a
  have h3 : K.le K.zero a := by
    have := of_neg_le_neg K h2
    rw [of_neg_neg, of_neg_zero] at this
    exact this
  exact K.le_antisymm a K.zero h1 h3

private theorem absLt_iff_ofAbs_lt (K : OrderedField) (a eps : K.R) :
    absLt K a eps ↔ ofLt K (ofAbs K a) eps := by
  constructor
  · intro ⟨h1, h2⟩
    dsimp [ofAbs, ofMax]
    split
    · exact h2
    · exact h1
  · intro h
    exact ⟨of_lt_of_le_of_lt K (le_ofAbs K a) h, of_lt_of_le_of_lt K (neg_le_ofAbs K a) h⟩

private theorem absLt_zero (K : OrderedField) {eps : K.R} (h : ofLt K K.zero eps) :
    absLt K K.zero eps :=
  ⟨h, by rw [of_neg_zero]; exact h⟩

private theorem absLt_neg (K : OrderedField) {a eps : K.R} (h : absLt K a eps) :
    absLt K (K.neg a) eps :=
  ⟨h.2, by rw [of_neg_neg]; exact h.1⟩

private theorem absLt_mono (K : OrderedField) {a e1 e2 : K.R}
    (h : absLt K a e1) (hle : K.le e1 e2) : absLt K a e2 :=
  ⟨of_lt_of_lt_of_le K h.1 hle, of_lt_of_lt_of_le K h.2 hle⟩

private theorem absLt_add (K : OrderedField) {a b e1 e2 : K.R}
    (ha : absLt K a e1) (hb : absLt K b e2) : absLt K (K.add a b) (K.add e1 e2) := by
  refine ⟨of_add_lt_add K ha.1 hb.1, ?_⟩
  rw [of_neg_add]
  exact of_add_lt_add K ha.2 hb.2

private theorem absLt_add_of_le (K : OrderedField) {a b ea eb : K.R}
    (ha : absLt K a ea) (hb : K.le (ofAbs K b) eb) : absLt K (K.add a b) (K.add ea eb) := by
  refine ⟨?_, ?_⟩
  · have h := of_add_lt_add_of_le_of_lt K (K.le_trans _ _ _ (le_ofAbs K b) hb) ha.1
    rw [K.add_comm b a, K.add_comm eb ea] at h
    exact h
  · rw [of_neg_add]
    have h := of_add_lt_add_of_le_of_lt K (K.le_trans _ _ _ (neg_le_ofAbs K b) hb) ha.2
    rw [K.add_comm (K.neg b) (K.neg a), K.add_comm eb ea] at h
    exact h

private theorem absLt_mul_pos (K : OrderedField) {c a eps : K.R}
    (hc : ofLt K K.zero c) (ha : absLt K a eps) : absLt K (K.mul c a) (K.mul c eps) := by
  refine ⟨of_mul_lt_mul_of_pos_left K hc ha.1, ?_⟩
  rw [← of_mul_neg]
  exact of_mul_lt_mul_of_pos_left K hc ha.2

private theorem mul_le_mul_abs (K : OrderedField) (a b : K.R) :
    K.le (K.mul a b) (K.mul (ofAbs K a) (ofAbs K b)) := by
  rcases K.le_total K.zero a with ha0 | ha0
  · rcases K.le_total K.zero b with hb0 | hb0
    · exact K.le_trans _ _ _
        (of_mul_le_mul_of_nonneg_left K ha0 (le_ofAbs K b))
        (by rw [K.mul_comm a, K.mul_comm (ofAbs K a)]
            exact of_mul_le_mul_of_nonneg_left K (ofAbs_nonneg K b) (le_ofAbs K a))
    · have hnb : K.le K.zero (K.neg b) := by
        have := of_neg_le_neg K hb0; rw [of_neg_zero] at this; exact this
      have hneg_ab : K.le (K.mul a b) K.zero := by
        have h0 := K.mul_nonneg a (K.neg b) ha0 hnb
        rw [of_mul_neg] at h0
        have h1' := of_neg_le_neg K h0
        rw [of_neg_neg, of_neg_zero] at h1'
        exact h1'
      exact K.le_trans _ _ _ hneg_ab
        (K.mul_nonneg _ _ (ofAbs_nonneg K a) (ofAbs_nonneg K b))
  · have hna : K.le K.zero (K.neg a) := by
      have := of_neg_le_neg K ha0; rw [of_neg_zero] at this; exact this
    rcases K.le_total K.zero b with hb0 | hb0
    · have hneg_ab : K.le (K.mul a b) K.zero := by
        have h0 := K.mul_nonneg (K.neg a) b hna hb0
        rw [of_neg_mul] at h0
        have h1' := of_neg_le_neg K h0
        rw [of_neg_neg, of_neg_zero] at h1'
        exact h1'
      exact K.le_trans _ _ _ hneg_ab
        (K.mul_nonneg _ _ (ofAbs_nonneg K a) (ofAbs_nonneg K b))
    · have hnb : K.le K.zero (K.neg b) := by
        have := of_neg_le_neg K hb0; rw [of_neg_zero] at this; exact this
      have heq : K.mul a b = K.mul (K.neg a) (K.neg b) := by
        rw [of_mul_neg, of_neg_mul, of_neg_neg]
      rw [heq]
      exact K.le_trans _ _ _
        (of_mul_le_mul_of_nonneg_left K hna (neg_le_ofAbs K b))
        (by rw [K.mul_comm (K.neg a), K.mul_comm (ofAbs K a)]
            exact of_mul_le_mul_of_nonneg_left K (ofAbs_nonneg K b) (neg_le_ofAbs K a))

private theorem ofAbs_neg (K : OrderedField) (a : K.R) : ofAbs K (K.neg a) = ofAbs K a := by
  apply K.le_antisymm
  · dsimp [ofAbs, ofMax]
    rw [of_neg_neg]
    split
    · exact le_ofAbs K a
    · exact neg_le_ofAbs K a
  · dsimp [ofAbs, ofMax]
    rw [of_neg_neg]
    split
    · exact le_ofMax_left K (K.neg a) a
    · exact le_ofMax_right K (K.neg a) a

private theorem absLt_mul (K : OrderedField) {a b ea eb : K.R}
    (ha : absLt K a ea) (hb : absLt K b eb) : absLt K (K.mul a b) (K.mul ea eb) := by
  have hea : ofLt K K.zero ea :=
    of_lt_of_le_of_lt K (ofAbs_nonneg K a) ((absLt_iff_ofAbs_lt K a ea).mp ha)
  have h1 : K.le (K.mul (ofAbs K a) (ofAbs K b)) (K.mul ea (ofAbs K b)) := by
    rw [K.mul_comm (ofAbs K a), K.mul_comm ea]
    exact of_mul_le_mul_of_nonneg_left K (ofAbs_nonneg K b)
      ((absLt_iff_ofAbs_lt K a ea).mp ha).1
  have h2 : ofLt K (K.mul ea (ofAbs K b)) (K.mul ea eb) :=
    of_mul_lt_mul_of_pos_left K hea ((absLt_iff_ofAbs_lt K b eb).mp hb)
  have hmul : ofLt K (K.mul (ofAbs K a) (ofAbs K b)) (K.mul ea eb) :=
    of_lt_of_le_of_lt K h1 h2
  refine ⟨of_lt_of_le_of_lt K (mul_le_mul_abs K a b) hmul, ?_⟩
  rw [← of_neg_mul]
  have hle := mul_le_mul_abs K (K.neg a) b
  rw [ofAbs_neg] at hle
  exact of_lt_of_le_of_lt K hle hmul

private theorem listMinPos {α : Type} (K : OrderedField) (L : List α) (f : α → K.R)
    (eps : K.R) (heps : ofLt K K.zero eps) (hf : ∀ x, x ∈ L → ofLt K K.zero (f x)) :
    ∃ d : K.R, ofLt K K.zero d ∧ K.le d eps ∧ ∀ x, x ∈ L → K.le d (f x) := by
  induction L with
  | nil => exact ⟨eps, heps, K.le_refl eps, fun _ hx => False.elim (List.not_mem_nil hx)⟩
  | cons a t ih =>
    rcases ih (fun x hx => hf x (List.mem_cons_of_mem a hx)) with ⟨d, hd, hdeps, hdt⟩
    have ha : ofLt K K.zero (f a) := hf a List.mem_cons_self
    refine ⟨ofMin K d (f a), ofMin_pos K hd ha,
      K.le_trans _ _ _ (ofMin_le_left K d (f a)) hdeps, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact ofMin_le_right K d (f x)
    · exact K.le_trans _ _ _ (ofMin_le_left K d (f a)) (hdt x hxt)

private theorem listMaxNonneg {α : Type} (K : OrderedField) (L : List α) (f : α → K.R) :
    ∃ M : K.R, K.le K.zero M ∧ ∀ x, x ∈ L → K.le (f x) M := by
  induction L with
  | nil => exact ⟨K.zero, K.le_refl K.zero, fun _ hx => False.elim (List.not_mem_nil hx)⟩
  | cons a t ih =>
    rcases ih with ⟨M, hM0, hMt⟩
    refine ⟨ofMax K M (f a), K.le_trans _ _ _ hM0 (le_ofMax_left K M (f a)), fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact le_ofMax_right K M (f x)
    · exact K.le_trans _ _ _ (hMt x hxt) (le_ofMax_left K M (f a))

/-! ### 2. Transport, Topology, Compactness, and TVS Infrastructure -/

private theorem cast_cast_symm {X Y : Type} (h : X = Y) (y : Y) :
    cast h (cast h.symm y) = y := by
  subst h; rfl

private theorem cast_symm_cast {X Y : Type} (h : X = Y) (x : X) :
    cast h.symm (cast h x) = x := by
  subst h; rfl

private theorem top_transport_isOpen {X Y : Type} {TX : TopSpace X} {TY : TopSpace Y}
    (h : X = Y) (ht : h ▸ TX = TY) (U : Y → Prop) :
    TY.IsOpen U ↔ TX.IsOpen (fun x => U (cast h x)) := by
  subst h; subst ht; exact Iff.rfl

private theorem topSpace_ext {X : Type} {T₁ T₂ : TopSpace X}
    (h : ∀ U, T₁.IsOpen U ↔ T₂.IsOpen U) : T₁ = T₂ := by
  cases T₁; cases T₂
  congr
  funext U
  exact propext (h U)

private theorem isOpen_of_nhds {X : Type} (T : TopSpace X) (U : X → Prop)
    (h : ∀ x, U x → ∃ N, T.IsOpen N ∧ N x ∧ ∀ y, N y → U y) : T.IsOpen U := by
  have heq : U = fun x => ∃ N, (T.IsOpen N ∧ ∀ y, N y → U y) ∧ N x := by
    funext x
    apply propext
    constructor
    · intro hx
      rcases h x hx with ⟨N, hN, hNx, hsub⟩
      exact ⟨N, ⟨hN, hsub⟩, hNx⟩
    · rintro ⟨N, ⟨_, hsub⟩, hNx⟩
      exact hsub x hNx
  rw [heq]
  exact T.isOpen_sUnion _ (fun _ hS => hS.1)

private theorem cont_id {X : Type} (T : TopSpace X) : Continuous T T (fun x => x) :=
  fun _ hU => hU

private theorem cont_comp {X Y Z : Type} {TX : TopSpace X} {TY : TopSpace Y} {TZ : TopSpace Z}
    {f : X → Y} {g : Y → Z} (hg : Continuous TY TZ g) (hf : Continuous TX TY f) :
    Continuous TX TZ (fun x => g (f x)) :=
  fun U hU => hf (fun y => U (g y)) (hg U hU)

private theorem isCompact_image {X Y : Type} {TX : TopSpace X} {TY : TopSpace Y}
    {f : X → Y} (hf : Continuous TX TY f) {C : X → Prop} (hC : IsCompact TX C) :
    IsCompact TY (fun y => ∃ x, C x ∧ f x = y) := by
  intro I U hU hcov
  have hU' : ∀ i, TX.IsOpen (fun x => U i (f x)) := fun i => hf (U i) (hU i)
  have hcov' : ∀ x, C x → ∃ i, U i (f x) := fun x hx => hcov (f x) ⟨x, hx, rfl⟩
  rcases hC I (fun i x => U i (f x)) hU' hcov' with ⟨F, hF⟩
  refine ⟨F, fun y ⟨x, hx, hfx⟩ => ?_⟩
  subst hfx
  exact hF x hx

private theorem isCompact_singleton {X : Type} (T : TopSpace X) (x₀ : X) :
    IsCompact T (fun x => x = x₀) := by
  intro I U _ hcov
  rcases hcov x₀ rfl with ⟨i, hi⟩
  exact ⟨[i], fun x hx => ⟨i, List.mem_cons_self, hx ▸ hi⟩⟩

private theorem isCompact_list {X : Type} (T : TopSpace X) (L : List X) :
    IsCompact T (fun x => x ∈ L) := by
  intro I U _ hcov
  induction L with
  | nil => exact ⟨[], fun _ hx => False.elim (List.not_mem_nil hx)⟩
  | cons a t ih =>
    rcases hcov a List.mem_cons_self with ⟨i, hi⟩
    rcases ih (fun x hx => hcov x (List.mem_cons_of_mem a hx)) with ⟨F, hF⟩
    refine ⟨i :: F, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact ⟨i, List.mem_cons_self, hi⟩
    · rcases hF x hxt with ⟨j, hj, hjx⟩
      exact ⟨j, List.mem_cons_of_mem i hj, hjx⟩

private theorem field_ball_isOpen (K : OrderedField) (x₀ eps : K.R) :
    (fieldTop K).IsOpen (fun y => absLt K (ofSub K y x₀) eps) := by
  intro y hy
  have hpos : ofLt K K.zero (ofSub K eps (ofAbs K (ofSub K y x₀))) :=
    of_sub_pos K ((absLt_iff_ofAbs_lt K (ofSub K y x₀) eps).mp hy)
  refine ⟨ofSub K eps (ofAbs K (ofSub K y x₀)), hpos, fun z hz => ?_⟩
  have heq : ofSub K z x₀ = K.add (ofSub K z y) (ofSub K y x₀) :=
    (of_sub_add_sub K z y x₀).symm
  dsimp
  rw [heq]
  have htri := absLt_add_of_le K hz (K.le_refl (ofAbs K (ofSub K y x₀)))
  rw [of_sub_add_cancel] at htri
  exact htri

private theorem tvs_add_zero {K : OrderedField} (V : TVS K) (x : V.V) :
    V.add x V.zero = x := by
  rw [V.add_comm, V.zero_add]

private theorem tvs_add_right_neg {K : OrderedField} (V : TVS K) (x : V.V) :
    V.add x (V.neg x) = V.zero := by
  rw [V.add_comm, V.add_left_neg]

private theorem tvs_zero_smul {K : OrderedField} (V : TVS K) (x : V.V) :
    V.smul K.zero x = V.zero := by
  have h0 : V.add (V.smul K.zero x) (V.smul K.zero x) = V.smul K.zero x := by
    rw [← V.add_smul, K.zero_add]
  have h := congrArg (V.add (V.neg (V.smul K.zero x))) h0
  rw [← V.add_assoc, V.add_left_neg, V.zero_add] at h
  exact h

private theorem tvs_smul_zero {K : OrderedField} (V : TVS K) (c : K.R) :
    V.smul c V.zero = V.zero := by
  have h0 : V.add (V.smul c V.zero) (V.smul c V.zero) = V.smul c V.zero := by
    rw [← V.smul_add, V.zero_add]
  have h := congrArg (V.add (V.neg (V.smul c V.zero))) h0
  rw [← V.add_assoc, V.add_left_neg, V.zero_add] at h
  exact h

private theorem tvs_neg_one_smul {K : OrderedField} (V : TVS K) (x : V.V) :
    V.smul (K.neg K.one) x = V.neg x := by
  have h0 : V.add (V.smul (K.neg K.one) x) x = V.zero := by
    have : V.add (V.smul (K.neg K.one) x) (V.smul K.one x) = V.zero := by
      rw [← V.add_smul, K.add_left_neg, tvs_zero_smul]
    rw [V.one_smul] at this
    exact this
  have h := congrArg (fun t => V.add t (V.neg x)) h0
  rw [V.zero_add, V.add_assoc, tvs_add_right_neg, tvs_add_zero] at h
  exact h

private theorem tvs_cont_add_right {K : OrderedField} (V : TVS K) (a : V.V) :
    Continuous V.top V.top (fun x => V.add x a) := by
  intro U hU
  apply isOpen_of_nhds
  intro x hx
  rcases V.cont_add U hU (x, a) hx with ⟨A, B, hA, _, hxA, haB, hsub⟩
  exact ⟨A, hA, hxA, fun y hy => hsub y a hy haB⟩

private theorem contDual_ext {K : OrderedField} {V : TVS K} {φ ψ : ContDual V}
    (h : ∀ x, φ.fn x = ψ.fn x) : φ = ψ := by
  cases φ; cases ψ
  congr
  funext x
  exact h x

private theorem contDual_map_zero {K : OrderedField} {V : TVS K} (φ : ContDual V) :
    φ.fn V.zero = K.zero := by
  have h := φ.map_smul K.zero V.zero
  rw [tvs_zero_smul, of_zero_mul] at h
  exact h

private theorem contDual_map_neg {K : OrderedField} {V : TVS K} (φ : ContDual V) (x : V.V) :
    φ.fn (V.neg x) = K.neg (φ.fn x) := by
  rw [← tvs_neg_one_smul, φ.map_smul, of_neg_mul, K.one_mul]

private theorem contDual_map_sub {K : OrderedField} {V : TVS K} (φ : ContDual V) (x y : V.V) :
    φ.fn (V.add x (V.neg y)) = ofSub K (φ.fn x) (φ.fn y) := by
  rw [φ.map_add, contDual_map_neg]
  rfl

private theorem cont_bounded_on_compact {K : OrderedField} {X : Type} {T : TopSpace X}
    {f : X → K.R} (hf : Continuous T (fieldTop K) f)
    {C : X → Prop} (hC : IsCompact T C) :
    ∃ M : K.R, ofLt K K.zero M ∧ ∀ x : X, C x → absLt K (f x) M := by
  let U : X → X → Prop := fun y x => absLt K (ofSub K (f x) (f y)) K.one
  have hU : ∀ y, T.IsOpen (U y) := fun y =>
    hf (fun z => absLt K (ofSub K z (f y)) K.one) (field_ball_isOpen K (f y) K.one)
  have hcov : ∀ x, C x → ∃ y, U y x := fun x _ =>
    ⟨x, by dsimp [U]; rw [of_sub_self]; exact absLt_zero K (of_zero_lt_one K)⟩
  rcases hC X U hU hcov with ⟨F, hF⟩
  rcases listMaxNonneg K F (fun y => ofAbs K (f y)) with ⟨M₀, hM0, hMle⟩
  refine ⟨K.add K.one M₀, by
    have h := of_add_lt_add_of_le_of_lt K hM0 (of_zero_lt_one K)
    rw [K.zero_add] at h
    rw [K.add_comm]; exact h, fun x hx => ?_⟩
  rcases hF x hx with ⟨y, hyF, hyx⟩
  have heq : f x = K.add (ofSub K (f x) (f y)) (f y) := (of_sub_add_cancel K (f x) (f y)).symm
  rw [heq]
  exact absLt_add_of_le K hyx (hMle y hyF)

private theorem compactOpen_ball_isOpen {K : OrderedField} (V : TVS K)
    {C : V.V → Prop} (hC : IsCompact V.top C) (φ₀ : ContDual V) {eps : K.R} :
    (compactOpenTop V).IsOpen
      (fun φ => ∀ x : V.V, C x → absLt K (ofSub K (φ.fn x) (φ₀.fn x)) eps) := by
  intro φ₁ hφ₁
  let r : V.V → K.R := fun y => ofSub K eps (ofAbs K (ofSub K (φ₁.fn y) (φ₀.fn y)))
  have hr_pos : ∀ y, C y → ofLt K K.zero (r y) := fun y hy =>
    of_sub_pos K ((absLt_iff_ofAbs_lt K _ eps).mp (hφ₁ y hy))
  let U : { y : V.V // C y } → V.V → Prop := fun y x =>
    absLt K (ofSub K (φ₁.fn x) (φ₁.fn y.1)) (K.mul (ofHalf K) (K.mul (ofHalf K) (r y.1))) ∧
    absLt K (ofSub K (φ₀.fn x) (φ₀.fn y.1)) (K.mul (ofHalf K) (K.mul (ofHalf K) (r y.1)))
  have hU : ∀ y : { y : V.V // C y }, V.top.IsOpen (U y) := fun y =>
    V.top.isOpen_inter _ _
      (φ₁.cont _ (field_ball_isOpen K (φ₁.fn y.1) _))
      (φ₀.cont _ (field_ball_isOpen K (φ₀.fn y.1) _))
  have hcov : ∀ x, C x → ∃ y : { y : V.V // C y }, U y x := by
    intro x hx
    have hpos : ofLt K K.zero (K.mul (ofHalf K) (K.mul (ofHalf K) (r x))) :=
      of_mul_pos K (of_zero_lt_half K) (of_mul_pos K (of_zero_lt_half K) (hr_pos x hx))
    exact ⟨⟨x, hx⟩, by
      dsimp [U]; rw [of_sub_self, of_sub_self]; exact ⟨absLt_zero K hpos, absLt_zero K hpos⟩⟩
  rcases hC { y : V.V // C y } U hU hcov with ⟨F, hF⟩
  rcases listMinPos K F (fun y => K.mul (ofHalf K) (r y.1)) K.one (of_zero_lt_one K)
    (fun y _ => of_mul_pos K (of_zero_lt_half K) (hr_pos y.1 y.2)) with ⟨d, hd, _, hdle⟩
  refine ⟨C, d, hC, hd, fun φ hφ x hx => ?_⟩
  rcases hF x hx with ⟨y, hyF, hy1, hy0⟩
  have hdiff_y : absLt K (ofSub K (ofSub K (φ₁.fn x) (φ₀.fn x)) (ofSub K (φ₁.fn y.1) (φ₀.fn y.1)))
      (K.mul (ofHalf K) (r y.1)) := by
    have heq : ofSub K (ofSub K (φ₁.fn x) (φ₀.fn x)) (ofSub K (φ₁.fn y.1) (φ₀.fn y.1)) =
        K.add (ofSub K (φ₁.fn x) (φ₁.fn y.1)) (K.neg (ofSub K (φ₀.fn x) (φ₀.fn y.1))) := by
      dsimp [ofSub]
      rw [of_neg_add, of_neg_neg, of_neg_add, of_neg_neg]
      rw [K.add_assoc, K.add_comm (K.neg (φ₀.fn x)) (K.add (K.neg (φ₁.fn y.1)) (φ₀.fn y.1)),
          K.add_assoc (K.neg (φ₁.fn y.1)), ← K.add_assoc (φ₁.fn x),
          K.add_comm (φ₀.fn y.1) (K.neg (φ₀.fn x))]
    rw [heq]
    have hsum := absLt_add K hy1 (absLt_neg K hy0)
    rw [of_half_add_half] at hsum
    exact hsum
  have hstep1 : absLt K (ofSub K (φ.fn x) (φ₁.fn x)) (K.mul (ofHalf K) (r y.1)) :=
    absLt_mono K (hφ x hx) (hdle y hyF)
  have hstep2 : absLt K (ofSub K (φ.fn x) (φ₀.fn x))
      (K.add (K.add (K.mul (ofHalf K) (r y.1)) (K.mul (ofHalf K) (r y.1)))
        (ofAbs K (ofSub K (φ₁.fn y.1) (φ₀.fn y.1)))) := by
    have heq : ofSub K (φ.fn x) (φ₀.fn x) =
        K.add (K.add (ofSub K (φ.fn x) (φ₁.fn x))
          (ofSub K (ofSub K (φ₁.fn x) (φ₀.fn x)) (ofSub K (φ₁.fn y.1) (φ₀.fn y.1))))
          (ofSub K (φ₁.fn y.1) (φ₀.fn y.1)) := by
      rw [K.add_assoc, of_sub_add_cancel, of_sub_add_sub]
    rw [heq]
    exact absLt_add_of_le K (absLt_add K hstep1 hdiff_y) (K.le_refl _)
  rw [of_half_add_half, of_sub_add_cancel] at hstep2
  exact hstep2

private theorem weakStar_ball_isOpen {K : OrderedField} (V : TVS K)
    (F : List V.V) (φ₀ : ContDual V) {eps : K.R} :
    (weakStarTop V).IsOpen
      (fun φ => ∀ x : V.V, x ∈ F → absLt K (ofSub K (φ.fn x) (φ₀.fn x)) eps) := by
  intro φ₁ hφ₁
  rcases listMinPos K F (fun x => ofSub K eps (ofAbs K (ofSub K (φ₁.fn x) (φ₀.fn x))))
    K.one (of_zero_lt_one K)
    (fun x hx => of_sub_pos K ((absLt_iff_ofAbs_lt K _ eps).mp (hφ₁ x hx))) with ⟨d, hd, _, hdle⟩
  refine ⟨F, d, hd, fun φ hφ x hx => ?_⟩
  have heq : ofSub K (φ.fn x) (φ₀.fn x) =
      K.add (ofSub K (φ.fn x) (φ₁.fn x)) (ofSub K (φ₁.fn x) (φ₀.fn x)) :=
    (of_sub_add_sub K (φ.fn x) (φ₁.fn x) (φ₀.fn x)).symm
  rw [heq]
  have h1 := absLt_mono K (hφ x hx) (hdle x hx)
  have h2 := absLt_add_of_le K h1 (K.le_refl (ofAbs K (ofSub K (φ₁.fn x) (φ₀.fn x))))
  rw [of_sub_add_cancel] at h2
  exact h2

/-! ### 3. Compact-Open Dual TVS Construction and Functoriality -/

private def dualZero {K : OrderedField} (V : TVS K) : ContDual V where
  fn _ := K.zero
  map_add _ _ := (K.zero_add K.zero).symm
  map_smul c _ := (of_mul_zero K c).symm
  cont _ _ := by
    apply isOpen_of_nhds
    intro _ hx
    exact ⟨fun _ => True, V.top.isOpen_univ, trivial, fun _ _ => hx⟩

private def dualAdd {K : OrderedField} {V : TVS K} (φ ψ : ContDual V) : ContDual V where
  fn x := K.add (φ.fn x) (ψ.fn x)
  map_add x y := by
    rw [φ.map_add, ψ.map_add, K.add_assoc, ← K.add_assoc (φ.fn y) (ψ.fn x) (ψ.fn y),
        K.add_comm (φ.fn y) (ψ.fn x), K.add_assoc, ← K.add_assoc]
  map_smul c x := by
    rw [φ.map_smul, ψ.map_smul, K.left_distrib]
  cont U hU := by
    apply isOpen_of_nhds
    intro x hx
    rcases hU (K.add (φ.fn x) (ψ.fn x)) hx with ⟨eps, heps, hsub⟩
    have h2 : ofLt K K.zero (K.mul (ofHalf K) eps) := of_mul_pos K (of_zero_lt_half K) heps
    refine ⟨fun y => absLt K (ofSub K (φ.fn y) (φ.fn x)) (K.mul (ofHalf K) eps) ∧
                     absLt K (ofSub K (ψ.fn y) (ψ.fn x)) (K.mul (ofHalf K) eps),
      V.top.isOpen_inter _ _
        (φ.cont _ (field_ball_isOpen K (φ.fn x) _))
        (ψ.cont _ (field_ball_isOpen K (ψ.fn x) _)),
      ⟨by rw [of_sub_self]; exact absLt_zero K h2,
       by rw [of_sub_self]; exact absLt_zero K h2⟩,
      fun y ⟨hy1, hy2⟩ => hsub _ ?_⟩
    have heq : ofSub K (K.add (φ.fn y) (ψ.fn y)) (K.add (φ.fn x) (ψ.fn x)) =
        K.add (ofSub K (φ.fn y) (φ.fn x)) (ofSub K (ψ.fn y) (ψ.fn x)) := by
      dsimp [ofSub]
      rw [of_neg_add, K.add_assoc, ← K.add_assoc (ψ.fn y) (K.neg (φ.fn x)),
          K.add_comm (ψ.fn y) (K.neg (φ.fn x)), K.add_assoc, ← K.add_assoc]
    rw [heq]
    have hsum := absLt_add K hy1 hy2
    rw [of_half_add_half] at hsum
    exact hsum

private def dualNeg {K : OrderedField} {V : TVS K} (φ : ContDual V) : ContDual V where
  fn x := K.neg (φ.fn x)
  map_add x y := by rw [φ.map_add, of_neg_add]
  map_smul c x := by rw [φ.map_smul, of_mul_neg]
  cont U hU := by
    apply isOpen_of_nhds
    intro x hx
    rcases hU (K.neg (φ.fn x)) hx with ⟨eps, heps, hsub⟩
    refine ⟨fun y => absLt K (ofSub K (φ.fn y) (φ.fn x)) eps,
      φ.cont _ (field_ball_isOpen K (φ.fn x) eps),
      by dsimp; rw [of_sub_self]; exact absLt_zero K heps,
      fun y hy => hsub _ ?_⟩
    have heq : ofSub K (K.neg (φ.fn y)) (K.neg (φ.fn x)) = K.neg (ofSub K (φ.fn y) (φ.fn x)) := by
      dsimp [ofSub]; rw [of_neg_add]
    rw [heq]
    exact absLt_neg K hy

private def dualSmul {K : OrderedField} {V : TVS K} (c : K.R) (φ : ContDual V) : ContDual V where
  fn x := K.mul c (φ.fn x)
  map_add x y := by rw [φ.map_add, K.left_distrib]
  map_smul a x := by rw [φ.map_smul, ← K.mul_assoc, K.mul_comm c a, K.mul_assoc]
  cont U hU := by
    apply isOpen_of_nhds
    intro x hx
    rcases hU (K.mul c (φ.fn x)) hx with ⟨eps, heps, hsub⟩
    have hc1 : ofLt K K.zero (K.add (ofAbs K c) K.one) := by
      have h := of_add_lt_add_of_le_of_lt K (ofAbs_nonneg K c) (of_zero_lt_one K)
      rw [K.zero_add] at h
      exact h
    let d : K.R := K.mul eps (K.inv (K.add (ofAbs K c) K.one))
    have hd : ofLt K K.zero d := of_mul_pos K heps (of_inv_pos K hc1)
    refine ⟨fun y => absLt K (ofSub K (φ.fn y) (φ.fn x)) d,
      φ.cont _ (field_ball_isOpen K (φ.fn x) d),
      by dsimp; rw [of_sub_self]; exact absLt_zero K hd,
      fun y hy => hsub _ ?_⟩
    rw [← of_mul_sub]
    have hc_lt : absLt K c (K.add (ofAbs K c) K.one) := by
      rw [absLt_iff_ofAbs_lt]
      have h := of_add_lt_add_left K (ofAbs K c) (of_zero_lt_one K)
      rw [of_add_zero] at h
      exact h
    have hm := absLt_mul K hc_lt hy
    have heq : K.mul (K.add (ofAbs K c) K.one) d = eps := by
      dsimp [d]
      rw [K.mul_comm eps, ← K.mul_assoc,
          K.mul_inv_cancel _ (fun h => hc1.2 h.symm), K.one_mul]
    rw [heq] at hm
    exact hm

private theorem of_mul_diff_decomp (K : OrderedField) (c c0 y y0 : K.R) :
    ofSub K (K.mul c y) (K.mul c0 y0) =
      K.add (K.add (K.mul (ofSub K c c0) y0) (K.mul c0 (ofSub K y y0)))
        (K.mul (ofSub K c c0) (ofSub K y y0)) := by
  rw [of_sub_mul, of_mul_sub, of_sub_mul, of_mul_sub, of_mul_sub]
  dsimp [ofSub]
  rw [of_neg_add, of_neg_neg]
  let A := K.mul c y0
  let B := K.mul c0 y0
  let D := K.mul c0 y
  let E := K.mul c y
  change K.add E (K.neg B) =
    K.add (K.add (K.add A (K.neg B)) (K.add D (K.neg B)))
      (K.add (K.add E (K.neg A)) (K.add (K.neg D) B))
  have h1 : K.add (K.add A (K.neg B)) (K.add E (K.neg A)) = K.add E (K.neg B) := by
    rw [K.add_assoc, ← K.add_assoc (K.neg B) E (K.neg A), K.add_comm (K.neg B) E,
        K.add_assoc E (K.neg B) (K.neg A), K.add_comm (K.neg B) (K.neg A),
        ← K.add_assoc A E, K.add_comm A E, K.add_assoc E A,
        ← K.add_assoc A (K.neg A), of_add_right_neg, K.zero_add]
  have h2 : K.add (K.add D (K.neg B)) (K.add (K.neg D) B) = K.zero := by
    rw [K.add_assoc, ← K.add_assoc (K.neg B) (K.neg D) B, K.add_comm (K.neg B) (K.neg D),
        K.add_assoc (K.neg D) (K.neg B) B, K.add_left_neg, of_add_zero, of_add_right_neg]
  rw [K.add_assoc (K.add A (K.neg B)),
      ← K.add_assoc (K.add D (K.neg B)) (K.add E (K.neg A)),
      K.add_comm (K.add D (K.neg B)) (K.add E (K.neg A)),
      K.add_assoc (K.add E (K.neg A)), h2, of_add_zero, h1]

private def dualTVS {K : OrderedField} (V : TVS K) : TVS K where
  V := ContDual V
  zero := dualZero V
  add := dualAdd
  neg := dualNeg
  smul := dualSmul
  top := compactOpenTop V
  add_assoc φ ψ θ := contDual_ext (fun x => K.add_assoc (φ.fn x) (ψ.fn x) (θ.fn x))
  zero_add φ := contDual_ext (fun x => K.zero_add (φ.fn x))
  add_comm φ ψ := contDual_ext (fun x => K.add_comm (φ.fn x) (ψ.fn x))
  add_left_neg φ := contDual_ext (fun x => K.add_left_neg (φ.fn x))
  one_smul φ := contDual_ext (fun x => K.one_mul (φ.fn x))
  mul_smul a b φ := contDual_ext (fun x => K.mul_assoc a b (φ.fn x))
  smul_add a φ ψ := contDual_ext (fun x => K.left_distrib a (φ.fn x) (ψ.fn x))
  add_smul a b φ := contDual_ext (fun x => of_right_distrib K a b (φ.fn x))
  cont_add W hW pq hpq := by
    rcases hW (dualAdd pq.1 pq.2) hpq with ⟨C, eps, hC, heps, hsub⟩
    let e2 : K.R := K.mul (ofHalf K) eps
    have he2 : ofLt K K.zero e2 := of_mul_pos K (of_zero_lt_half K) heps
    refine ⟨fun φ => ∀ x, C x → absLt K (ofSub K (φ.fn x) (pq.1.fn x)) e2,
      fun ψ => ∀ x, C x → absLt K (ofSub K (ψ.fn x) (pq.2.fn x)) e2,
      compactOpen_ball_isOpen V hC pq.1,
      compactOpen_ball_isOpen V hC pq.2,
      fun _ _ => by rw [of_sub_self]; exact absLt_zero K he2,
      fun _ _ => by rw [of_sub_self]; exact absLt_zero K he2,
      fun φ ψ hφ hψ => hsub (dualAdd φ ψ) (fun x hx => ?_)⟩
    have heq : ofSub K (K.add (φ.fn x) (ψ.fn x)) (K.add (pq.1.fn x) (pq.2.fn x)) =
        K.add (ofSub K (φ.fn x) (pq.1.fn x)) (ofSub K (ψ.fn x) (pq.2.fn x)) := by
      dsimp [ofSub]
      rw [of_neg_add, K.add_assoc, ← K.add_assoc (ψ.fn x) (K.neg (pq.1.fn x)),
          K.add_comm (ψ.fn x) (K.neg (pq.1.fn x)), K.add_assoc, ← K.add_assoc]
    dsimp [dualAdd]
    rw [heq]
    have hsum := absLt_add K (hφ x hx) (hψ x hx)
    rw [of_half_add_half] at hsum
    exact hsum
  cont_smul W hW cp hcp := by
    rcases hW (dualSmul cp.1 cp.2) hcp with ⟨C, eps, hC, heps, hsub⟩
    rcases cont_bounded_on_compact cp.2.cont hC with ⟨M, hM, hMbound⟩
    let e3 : K.R := K.mul (ofThird K) eps
    have he3 : ofLt K K.zero e3 := of_mul_pos K (of_zero_lt_third K) heps
    let d1 : K.R := ofMin K K.one (K.mul e3 (K.inv M))
    have hd1 : ofLt K K.zero d1 :=
      ofMin_pos K (of_zero_lt_one K) (of_mul_pos K he3 (of_inv_pos K hM))
    have hc1 : ofLt K K.zero (K.add (ofAbs K cp.1) K.one) := by
      have h := of_add_lt_add_of_le_of_lt K (ofAbs_nonneg K cp.1) (of_zero_lt_one K)
      rw [K.zero_add] at h
      exact h
    let d2 : K.R := ofMin K e3 (K.mul e3 (K.inv (K.add (ofAbs K cp.1) K.one)))
    have hd2 : ofLt K K.zero d2 :=
      ofMin_pos K he3 (of_mul_pos K he3 (of_inv_pos K hc1))
    refine ⟨fun c => absLt K (ofSub K c cp.1) d1,
      fun φ => ∀ x, C x → absLt K (ofSub K (φ.fn x) (cp.2.fn x)) d2,
      field_ball_isOpen K cp.1 d1,
      compactOpen_ball_isOpen V hC cp.2,
      by dsimp; rw [of_sub_self]; exact absLt_zero K hd1,
      fun _ _ => by rw [of_sub_self]; exact absLt_zero K hd2,
      fun c φ hc hφ => hsub (dualSmul c φ) (fun x hx => ?_)⟩
    dsimp [dualSmul]
    rw [of_mul_diff_decomp]
    have ht1 : absLt K (K.mul (ofSub K c cp.1) (cp.2.fn x)) e3 := by
      have hm := absLt_mul K (absLt_mono K hc (ofMin_le_right K _ _)) (hMbound x hx)
      rw [K.mul_assoc, of_inv_mul_cancel K (fun h => hM.2 h.symm), of_mul_one] at hm
      exact hm
    have ht2 : absLt K (K.mul cp.1 (ofSub K (φ.fn x) (cp.2.fn x))) e3 := by
      have hc_lt : absLt K cp.1 (K.add (ofAbs K cp.1) K.one) := by
        rw [absLt_iff_ofAbs_lt]
        have h := of_add_lt_add_left K (ofAbs K cp.1) (of_zero_lt_one K)
        rw [of_add_zero] at h
        exact h
      have hm := absLt_mul K hc_lt (absLt_mono K (hφ x hx) (ofMin_le_right K _ _))
      have heq' : K.mul (K.add (ofAbs K cp.1) K.one)
          (K.mul e3 (K.inv (K.add (ofAbs K cp.1) K.one))) = e3 := by
        rw [K.mul_comm e3, ← K.mul_assoc,
            K.mul_inv_cancel _ (fun h => hc1.2 h.symm), K.one_mul]
      rw [heq'] at hm
      exact hm
    have ht3 : absLt K (K.mul (ofSub K c cp.1) (ofSub K (φ.fn x) (cp.2.fn x))) e3 := by
      have hm := absLt_mul K (absLt_mono K hc (ofMin_le_left K _ _))
        (absLt_mono K (hφ x hx) (ofMin_le_left K _ _))
      rw [K.one_mul] at hm
      exact hm
    have hsum := absLt_add K (absLt_add K ht1 ht2) ht3
    rw [of_third_add_third_add_third] at hsum
    exact hsum

private def linearHomeo_symm {K : OrderedField} {V W : TVS K} (e : LinearHomeo V W) :
    LinearHomeo W V where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv
  map_add x y := by
    have h := congrArg e.invFun (e.map_add (e.invFun x) (e.invFun y))
    rw [e.left_inv, e.right_inv, e.right_inv] at h
    exact h.symm
  map_smul c x := by
    have h := congrArg e.invFun (e.map_smul c (e.invFun x))
    rw [e.left_inv, e.right_inv] at h
    exact h.symm
  cont_toFun := e.cont_invFun
  cont_invFun := e.cont_toFun

private def linearHomeo_trans {K : OrderedField} {U V W : TVS K}
    (e1 : LinearHomeo U V) (e2 : LinearHomeo V W) : LinearHomeo U W where
  toFun x := e2.toFun (e1.toFun x)
  invFun z := e1.invFun (e2.invFun z)
  left_inv x := by rw [e2.left_inv, e1.left_inv]
  right_inv z := by rw [e1.right_inv, e2.right_inv]
  map_add x y := by rw [e1.map_add, e2.map_add]
  map_smul c x := by rw [e1.map_smul, e2.map_smul]
  cont_toFun := cont_comp e2.cont_toFun e1.cont_toFun
  cont_invFun := cont_comp e1.cont_invFun e2.cont_invFun

private def dualPullback {K : OrderedField} {V W : TVS K}
    (f : V.V → W.V) (hadd : ∀ x y, f (V.add x y) = W.add (f x) (f y))
    (hsmul : ∀ c x, f (V.smul c x) = W.smul c (f x))
    (hcont : Continuous V.top W.top f) (ψ : ContDual W) : ContDual V where
  fn x := ψ.fn (f x)
  map_add x y := by rw [hadd, ψ.map_add]
  map_smul c x := by rw [hsmul, ψ.map_smul]
  cont := cont_comp ψ.cont hcont

private theorem dualPullback_cont {K : OrderedField} {V W : TVS K}
    (f : V.V → W.V) (hadd : ∀ x y, f (V.add x y) = W.add (f x) (f y))
    (hsmul : ∀ c x, f (V.smul c x) = W.smul c (f x))
    (hcont : Continuous V.top W.top f) :
    Continuous (compactOpenTop W) (compactOpenTop V) (dualPullback f hadd hsmul hcont) := by
  intro U hU ψ₀ hψ₀
  rcases hU (dualPullback f hadd hsmul hcont ψ₀) hψ₀ with ⟨C, eps, hC, heps, hsub⟩
  refine ⟨fun y => ∃ x, C x ∧ f x = y, eps, isCompact_image hcont hC, heps, fun ψ hψ => ?_⟩
  exact hsub (dualPullback f hadd hsmul hcont ψ) (fun x hx => hψ (f x) ⟨x, hx, rfl⟩)

private def dualHomeo {K : OrderedField} {V W : TVS K} (e : LinearHomeo V W) :
    LinearHomeo (dualTVS W) (dualTVS V) where
  toFun := dualPullback e.toFun e.map_add e.map_smul e.cont_toFun
  invFun := dualPullback e.invFun (linearHomeo_symm e).map_add
    (linearHomeo_symm e).map_smul e.cont_invFun
  left_inv ψ := contDual_ext (fun y => congrArg ψ.fn (e.right_inv y))
  right_inv φ := contDual_ext (fun x => congrArg φ.fn (e.left_inv x))
  map_add _ _ := contDual_ext (fun _ => rfl)
  map_smul _ _ := contDual_ext (fun _ => rfl)
  cont_toFun := dualPullback_cont e.toFun e.map_add e.map_smul e.cont_toFun
  cont_invFun := dualPullback_cont e.invFun (linearHomeo_symm e).map_add
    (linearHomeo_symm e).map_smul e.cont_invFun

private def isDualTVS_homeo {K : OrderedField} {V D : TVS K}
    (h : D.V = ContDual V) (htop : h ▸ D.top = compactOpenTop V)
    (hadd : ∀ (φ ψ : ContDual V) (x : V.V),
      (cast h (D.add (cast h.symm φ) (cast h.symm ψ))).fn x = K.add (φ.fn x) (ψ.fn x))
    (hsmul : ∀ (c : K.R) (φ : ContDual V) (x : V.V),
      (cast h (D.smul c (cast h.symm φ))).fn x = K.mul c (φ.fn x)) :
    LinearHomeo D (dualTVS V) where
  toFun := cast h
  invFun := cast h.symm
  left_inv x := cast_symm_cast h x
  right_inv y := cast_cast_symm h y
  map_add x y := contDual_ext (fun v => by
    have h' := hadd (cast h x) (cast h y) v
    rw [cast_symm_cast, cast_symm_cast] at h'
    exact h')
  map_smul c x := contDual_ext (fun v => by
    have h' := hsmul c (cast h x) v
    rw [cast_symm_cast] at h'
    exact h')
  cont_toFun U hU := (top_transport_isOpen h htop U).mp hU
  cont_invFun U hU := by
    refine (top_transport_isOpen h htop (fun y : ContDual V => U (cast h.symm y))).mpr ?_
    have heq : (fun x => U (cast h.symm (cast h x))) = U := by
      funext x; rw [cast_symm_cast]
    rw [heq]
    exact hU

private theorem isCompactOpenReflexive_iff_dualTVS {K : OrderedField} (V : TVS K) :
    IsCompactOpenReflexive V ↔
      ∃ e : LinearHomeo V (dualTVS (dualTVS V)),
        ∀ (x : V.V) (φ : ContDual V), (e.toFun x).fn φ = φ.fn x := by
  constructor
  · rintro ⟨D₁, D₂, h₁, h₂, htop1, htop2, hadd1, hsmul1, e, hev⟩
    let iso1 : LinearHomeo D₁ (dualTVS V) := isDualTVS_homeo h₁ htop1 hadd1 hsmul1
    let iso2 : LinearHomeo D₂ (dualTVS (dualTVS V)) :=
      { toFun := fun z => dualPullback iso1.invFun (linearHomeo_symm iso1).map_add
          (linearHomeo_symm iso1).map_smul iso1.cont_invFun (cast h₂ z)
        invFun := fun Ψ => cast h₂.symm (dualPullback iso1.toFun iso1.map_add
          iso1.map_smul iso1.cont_toFun Ψ)
        left_inv := fun z => by
          have heq : dualPullback iso1.toFun iso1.map_add iso1.map_smul iso1.cont_toFun
              (dualPullback iso1.invFun (linearHomeo_symm iso1).map_add
                (linearHomeo_symm iso1).map_smul iso1.cont_invFun (cast h₂ z)) = cast h₂ z :=
            contDual_ext (fun y => congrArg (cast h₂ z).fn (iso1.left_inv y))
          rw [heq, cast_symm_cast]
        right_inv := fun Ψ => contDual_ext (fun φ => by
          dsimp [dualPullback]
          rw [cast_cast_symm]
          exact congrArg Ψ.fn (iso1.right_inv φ))
        map_add := fun z₁ z₂ => by
          have hadd2 : ∀ x y, (cast h₂ (D₂.add x y)).fn =
              fun u => K.add ((cast h₂ x).fn u) ((cast h₂ y).fn u) := by
            intro x y
            have hx := e.right_inv x
            have hy := e.right_inv y
            funext u
            rw [← hx, ← hy, ← e.map_add]
            have hu : u = cast h₁.symm (cast h₁ u) := (cast_symm_cast h₁ u).symm
            rw [hu, hev, hev, hev, (cast h₁ u).map_add]
          exact contDual_ext (fun φ => by
            dsimp [dualPullback, dualTVS, dualAdd]
            exact congrFun (hadd2 z₁ z₂) (iso1.invFun φ))
        map_smul := fun c z => by
          have hsmul2 : ∀ a x, (cast h₂ (D₂.smul a x)).fn =
              fun u => K.mul a ((cast h₂ x).fn u) := by
            intro a x
            have hx := e.right_inv x
            funext u
            rw [← hx, ← e.map_smul]
            have hu : u = cast h₁.symm (cast h₁ u) := (cast_symm_cast h₁ u).symm
            rw [hu, hev, hev, (cast h₁ u).map_smul]
          exact contDual_ext (fun φ => by
            dsimp [dualPullback, dualTVS, dualSmul]
            exact congrFun (hsmul2 c z) (iso1.invFun φ))
        cont_toFun := fun U hU => by
          have hU' : (compactOpenTop D₁).IsOpen
              (fun ψ => U (dualPullback iso1.invFun (linearHomeo_symm iso1).map_add
                (linearHomeo_symm iso1).map_smul iso1.cont_invFun ψ)) :=
            dualPullback_cont iso1.invFun (linearHomeo_symm iso1).map_add
              (linearHomeo_symm iso1).map_smul iso1.cont_invFun U hU
          exact (top_transport_isOpen h₂ htop2 _).mp hU'
        cont_invFun := fun U hU => by
          have hU' : (compactOpenTop D₁).IsOpen (fun ψ => U (cast h₂.symm ψ)) := by
            rw [top_transport_isOpen h₂ htop2]
            have heq : (fun x => U (cast h₂.symm (cast h₂ x))) = U := by
              funext x; rw [cast_symm_cast]
            rw [heq]; exact hU
          exact dualPullback_cont iso1.toFun iso1.map_add iso1.map_smul iso1.cont_toFun _ hU' }
    refine ⟨linearHomeo_trans e iso2, fun x φ => ?_⟩
    exact hev x φ
  · rintro ⟨e, hev⟩
    refine ⟨dualTVS V, dualTVS (dualTVS V), rfl, rfl, rfl, rfl,
      fun _ _ _ => rfl, fun _ _ _ => rfl, e, fun x φ => hev x φ⟩

private theorem isCompactOpenReflexive_of_homeo {K : OrderedField} {V W : TVS K}
    (f : LinearHomeo V W) (hV : IsCompactOpenReflexive V) : IsCompactOpenReflexive W := by
  rcases (isCompactOpenReflexive_iff_dualTVS V).mp hV with ⟨evV, hevV⟩
  rw [isCompactOpenReflexive_iff_dualTVS]
  let evW : LinearHomeo W (dualTVS (dualTVS W)) :=
    linearHomeo_trans (linearHomeo_trans (linearHomeo_symm f) evV) (dualHomeo (dualHomeo f))
  refine ⟨evW, fun y ψ => ?_⟩
  change (evV.toFun (f.invFun y)).fn (dualPullback f.toFun f.map_add f.map_smul f.cont_toFun ψ) = ψ.fn y
  rw [hevV]
  exact congrArg ψ.fn (f.right_inv y)

/-! ### 4. Part 1: Smith–Akbarov Evaluation Continuity Criterion -/

private theorem part1_eval_cont_iff_compact_equicont
    (K : OrderedField) (V D₁ D₂ : TVS K)
    (h₁ : D₁.V = ContDual V) (h₂ : D₂.V = ContDual D₁)
    (htop1 : h₁ ▸ D₁.top = compactOpenTop V)
    (htop2 : h₂ ▸ D₂.top = compactOpenTop D₁)
    (ev : V.V → D₂.V)
    (hev : ∀ x (φ : ContDual V), (cast h₂ (ev x)).fn (cast h₁.symm φ) = φ.fn x) :
    Continuous V.top D₂.top ev ↔
      ∀ (C : ContDual V → Prop), IsCompact (compactOpenTop V) C → IsEquicontinuous V C := by
  have hC_trans : ∀ (C : ContDual V → Prop),
      IsCompact (compactOpenTop V) C ↔ IsCompact D₁.top (fun y => C (cast h₁ y)) := by
    intro C
    constructor
    · intro hC I U hU hcov
      have hU' : ∀ i, (compactOpenTop V).IsOpen (fun φ => U i (cast h₁.symm φ)) := fun i => by
        rw [top_transport_isOpen h₁ htop1]
        have heq : (fun y => U i (cast h₁.symm (cast h₁ y))) = U i := by
          funext y; rw [cast_symm_cast]
        rw [heq]; exact hU i
      have hcov' : ∀ φ, C φ → ∃ i, U i (cast h₁.symm φ) := fun φ hφ =>
        hcov (cast h₁.symm φ) (by dsimp; rw [cast_cast_symm]; exact hφ)
      rcases hC I _ hU' hcov' with ⟨F, hF⟩
      refine ⟨F, fun y hy => ?_⟩
      rcases hF (cast h₁ y) hy with ⟨i, hi, hui⟩
      rw [cast_symm_cast] at hui
      exact ⟨i, hi, hui⟩
    · intro hC I U hU hcov
      have hU' : ∀ i, D₁.top.IsOpen (fun y => U i (cast h₁ y)) := fun i =>
        (top_transport_isOpen h₁ htop1 (U i)).mp (hU i)
      have hcov' : ∀ y, C (cast h₁ y) → ∃ i, U i (cast h₁ y) := fun y hy => hcov (cast h₁ y) hy
      rcases hC I _ hU' hcov' with ⟨F, hF⟩
      refine ⟨F, fun φ hφ => ?_⟩
      rcases hF (cast h₁.symm φ) (by dsimp; rw [cast_cast_symm]; exact hφ) with ⟨i, hi, hui⟩
      rw [cast_cast_symm] at hui
      exact ⟨i, hi, hui⟩
  constructor
  · intro hcont C hC eps heps
    let C' : D₁.V → Prop := fun y => C (cast h₁ y)
    have hC' : IsCompact D₁.top C' := (hC_trans C).mp hC
    let W' : ContDual D₁ → Prop :=
      fun Ψ => ∀ y, C' y → absLt K (ofSub K (Ψ.fn y) ((cast h₂ (ev V.zero)).fn y)) eps
    have hW'_open : (compactOpenTop D₁).IsOpen W' :=
      compactOpen_ball_isOpen D₁ hC' (cast h₂ (ev V.zero))
    let W : D₂.V → Prop := fun z => W' (cast h₂ z)
    have hW_open : D₂.top.IsOpen W := (top_transport_isOpen h₂ htop2 W').mp hW'_open
    have hU_open : V.top.IsOpen (fun x => W (ev x)) := hcont W hW_open
    refine ⟨fun x => W (ev x), hU_open, ?_, ?_⟩
    · intro y _
      rw [of_sub_self]
      exact absLt_zero K heps
    · intro φ hφ x hx
      have hx' := hx (cast h₁.symm φ) (by dsimp [C']; rw [cast_cast_symm]; exact hφ)
      rw [hev x φ, hev V.zero φ, contDual_map_zero, of_sub_zero] at hx'
      exact hx'
  · intro hequi W hW
    apply isOpen_of_nhds
    intro x₀ hx₀
    have hW' : (compactOpenTop D₁).IsOpen (fun Ψ => W (cast h₂.symm Ψ)) := by
      rw [top_transport_isOpen h₂ htop2]
      have heq : (fun z => W (cast h₂.symm (cast h₂ z))) = W := by
        funext z; rw [cast_symm_cast]
      rw [heq]; exact hW
    rcases hW' (cast h₂ (ev x₀)) (by dsimp; rw [cast_symm_cast]; exact hx₀) with
      ⟨C', eps, hC', heps, hsub⟩
    let C : ContDual V → Prop := fun φ => C' (cast h₁.symm φ)
    have hC : IsCompact (compactOpenTop V) C := by
      rw [hC_trans]
      have heq : (fun y => C (cast h₁ y)) = C' := by
        funext y; dsimp [C]; rw [cast_symm_cast]
      rw [heq]; exact hC'
    rcases hequi C hC eps heps with ⟨U, hU, hU0, hUbound⟩
    let N : V.V → Prop := fun x => U (V.add x (V.neg x₀))
    have hN : V.top.IsOpen N := tvs_cont_add_right V (V.neg x₀) U hU
    refine ⟨N, hN, by dsimp [N]; rw [tvs_add_right_neg]; exact hU0, fun x hx => ?_⟩
    have hball : ∀ y : D₁.V, C' y →
        absLt K (ofSub K ((cast h₂ (ev x)).fn y) ((cast h₂ (ev x₀)).fn y)) eps := by
      intro y hy
      let φ : ContDual V := cast h₁ y
      have hy_eq : y = cast h₁.symm φ := (cast_symm_cast h₁ y).symm
      rw [hy_eq, hev x φ, hev x₀ φ, ← contDual_map_sub]
      exact hUbound φ (by dsimp [C, φ]; rw [cast_symm_cast]; exact hy) _ hx
    have hres := hsub (cast h₂ (ev x)) hball
    dsimp at hres
    rw [cast_symm_cast] at hres
    exact hres

/-! ### 5. Part 2: Ascoli–Smith Equicontinuity Theorem -/

private theorem part2_equicont_top_eq
    (K : OrderedField) (V : TVS K) (E : ContDual V → Prop)
    (hE : IsEquicontinuous V E) :
    subspaceTop (compactOpenTop V) E = subspaceTop (weakStarTop V) E := by
  apply topSpace_ext
  intro W
  constructor
  · rintro ⟨U, hU, hiff⟩
    let U' : ContDual V → Prop := fun ψ =>
      ∃ (φ₀ : ContDual V) (F : List V.V) (eps : K.R),
        E φ₀ ∧ U φ₀ ∧ ofLt K K.zero eps ∧
        (∀ x, x ∈ F → absLt K (ofSub K (ψ.fn x) (φ₀.fn x)) eps) ∧
        (∀ φ : ContDual V, E φ →
          (∀ x, x ∈ F → absLt K (ofSub K (φ.fn x) (φ₀.fn x)) eps) → U φ)
    have hU'_open : (weakStarTop V).IsOpen U' := by
      apply isOpen_of_nhds
      intro ψ ⟨φ₀, F, eps, hφ0E, hφ0U, heps, hball, hsub⟩
      refine ⟨fun θ => ∀ x, x ∈ F → absLt K (ofSub K (θ.fn x) (φ₀.fn x)) eps,
        weakStar_ball_isOpen V F φ₀, hball,
        fun θ hθ => ⟨φ₀, F, eps, hφ0E, hφ0U, heps, hθ, hsub⟩⟩
    refine ⟨U', hU'_open, fun φ => ?_⟩
    rw [hiff φ]
    constructor
    · intro hφU
      rcases hU φ.1 hφU with ⟨C, eps, hC, heps, hsub⟩
      let e3 : K.R := K.mul (ofThird K) eps
      have he3 : ofLt K K.zero e3 := of_mul_pos K (of_zero_lt_third K) heps
      rcases hE e3 he3 with ⟨N, hN, hN0, hNbound⟩
      let cov : V.V → V.V → Prop := fun y x => N (V.add x (V.neg y))
      have hcov_open : ∀ y, V.top.IsOpen (cov y) := fun y =>
        tvs_cont_add_right V (V.neg y) N hN
      have hcov : ∀ x, C x → ∃ y, cov y x := fun x _ =>
        ⟨x, by dsimp [cov]; rw [tvs_add_right_neg]; exact hN0⟩
      rcases hC V.V cov hcov_open hcov with ⟨F, hF⟩
      refine ⟨φ.1, F, e3, φ.2, hφU, he3,
        fun _ _ => by rw [of_sub_self]; exact absLt_zero K he3,
        fun ψ hψE hψF => hsub ψ (fun x hx => ?_)⟩
      rcases hF x hx with ⟨y, hyF, hyx⟩
      let u : V.V := V.add x (V.neg y)
      have h1 : absLt K (ψ.fn u) e3 := hNbound ψ hψE u hyx
      have h2 : absLt K (ofSub K (ψ.fn y) (φ.1.fn y)) e3 := hψF y hyF
      have h3 : absLt K (K.neg (φ.1.fn u)) e3 := absLt_neg K (hNbound φ.1 φ.2 u hyx)
      have heq : ofSub K (ψ.fn x) (φ.1.fn x) =
          K.add (K.add (ψ.fn u) (ofSub K (ψ.fn y) (φ.1.fn y))) (K.neg (φ.1.fn u)) := by
        dsimp [u]
        rw [contDual_map_sub, contDual_map_sub]
        dsimp [ofSub]
        rw [of_neg_add, of_neg_neg, K.add_assoc (ψ.fn x), ← K.add_assoc (K.neg (ψ.fn y)) (ψ.fn y),
            K.add_left_neg, K.zero_add, K.add_assoc, K.add_comm (K.neg (φ.1.fn y)),
            K.add_assoc (K.neg (φ.1.fn x)), of_add_right_neg, of_add_zero]
      rw [heq]
      have hsum := absLt_add K (absLt_add K h1 h2) h3
      rw [of_third_add_third_add_third] at hsum
      exact hsum
    · rintro ⟨φ₀, F, eps, _, _, _, hball, hsub⟩
      exact hsub φ.1 φ.2 hball
  · rintro ⟨U, hU, hiff⟩
    refine ⟨U, fun φ₀ hφ₀ => ?_, hiff⟩
    rcases hU φ₀ hφ₀ with ⟨F, eps, heps, hsub⟩
    exact ⟨fun x => x ∈ F, eps, isCompact_list V.top F, heps, hsub⟩

/-! ### 6. Part 3: Closure Under Finite Products -/

private def prodInl {K : OrderedField} (V₁ V₂ : TVS K) (x : V₁.V) : (prodTVS V₁ V₂).V :=
  (x, V₂.zero)

private def prodInr {K : OrderedField} (V₁ V₂ : TVS K) (y : V₂.V) : (prodTVS V₁ V₂).V :=
  (V₁.zero, y)

private theorem prodInl_cont {K : OrderedField} (V₁ V₂ : TVS K) :
    Continuous V₁.top (prodTVS V₁ V₂).top (prodInl V₁ V₂) := by
  intro W hW
  apply isOpen_of_nhds
  intro x hx
  rcases hW (x, V₂.zero) hx with ⟨U₁, U₂, hU1, _, hx1, h02, hsub⟩
  exact ⟨U₁, hU1, hx1, fun x' hx' => hsub x' V₂.zero hx' h02⟩

private theorem prodInr_cont {K : OrderedField} (V₁ V₂ : TVS K) :
    Continuous V₂.top (prodTVS V₁ V₂).top (prodInr V₁ V₂) := by
  intro W hW
  apply isOpen_of_nhds
  intro y hy
  rcases hW (V₁.zero, y) hy with ⟨U₁, U₂, _, hU2, h01, hy2, hsub⟩
  exact ⟨U₂, hU2, hy2, fun y' hy' => hsub V₁.zero y' h01 hy'⟩

private theorem prodFst_cont {K : OrderedField} (V₁ V₂ : TVS K) :
    Continuous (prodTVS V₁ V₂).top V₁.top Prod.fst :=
  fun U hU _ hp => ⟨U, fun _ => True, hU, V₂.top.isOpen_univ, hp, trivial, fun _ _ hx _ => hx⟩

private theorem prodSnd_cont {K : OrderedField} (V₁ V₂ : TVS K) :
    Continuous (prodTVS V₁ V₂).top V₂.top Prod.snd :=
  fun U hU _ hp => ⟨fun _ => True, U, V₁.top.isOpen_univ, hU, trivial, hp, fun _ _ _ hy => hy⟩

private def prodDualLeft {K : OrderedField} {V₁ V₂ : TVS K} (φ : ContDual (prodTVS V₁ V₂)) :
    ContDual V₁ :=
  dualPullback (prodInl V₁ V₂)
    (fun _ _ => Prod.ext rfl (V₂.zero_add V₂.zero).symm)
    (fun c _ => Prod.ext rfl (tvs_smul_zero V₂ c).symm)
    (prodInl_cont V₁ V₂) φ

private def prodDualRight {K : OrderedField} {V₁ V₂ : TVS K} (φ : ContDual (prodTVS V₁ V₂)) :
    ContDual V₂ :=
  dualPullback (prodInr V₁ V₂)
    (fun _ _ => Prod.ext (V₁.zero_add V₁.zero).symm rfl)
    (fun c _ => Prod.ext (tvs_smul_zero V₁ c).symm rfl)
    (prodInr_cont V₁ V₂) φ

private def prodDualMerge {K : OrderedField} {V₁ V₂ : TVS K}
    (p : ContDual V₁ × ContDual V₂) : ContDual (prodTVS V₁ V₂) :=
  dualAdd
    (dualPullback Prod.fst (fun _ _ => rfl) (fun _ _ => rfl) (prodFst_cont V₁ V₂) p.1)
    (dualPullback Prod.snd (fun _ _ => rfl) (fun _ _ => rfl) (prodSnd_cont V₁ V₂) p.2)

private def prodDualHomeo {K : OrderedField} (V₁ V₂ : TVS K) :
    LinearHomeo (dualTVS (prodTVS V₁ V₂)) (prodTVS (dualTVS V₁) (dualTVS V₂)) where
  toFun φ := (prodDualLeft φ, prodDualRight φ)
  invFun := prodDualMerge
  left_inv φ := contDual_ext (fun p => by
    let φ' : ContDual (prodTVS V₁ V₂) := φ
    let p' : V₁.V × V₂.V := p
    exact (φ'.map_add (prodInl V₁ V₂ p'.1) (prodInr V₁ V₂ p'.2)).symm.trans
      (congrArg φ'.fn (Prod.ext (tvs_add_zero V₁ p'.1) (V₂.zero_add p'.2))))
  right_inv p := Prod.ext
    (contDual_ext (fun x => by
      let p1 : ContDual V₁ := p.1
      let p2 : ContDual V₂ := p.2
      change K.add (p1.fn x) (p2.fn V₂.zero) = p1.fn x
      rw [contDual_map_zero p2, of_add_zero]))
    (contDual_ext (fun y => by
      let p1 : ContDual V₁ := p.1
      let p2 : ContDual V₂ := p.2
      change K.add (p1.fn V₁.zero) (p2.fn y) = p2.fn y
      rw [contDual_map_zero p1, K.zero_add]))
  map_add _ _ := Prod.ext (contDual_ext (fun _ => rfl)) (contDual_ext (fun _ => rfl))
  map_smul _ _ := Prod.ext (contDual_ext (fun _ => rfl)) (contDual_ext (fun _ => rfl))
  cont_toFun W hW := by
    apply isOpen_of_nhds
    intro φ₀ hφ₀
    rcases hW (prodDualLeft φ₀, prodDualRight φ₀) hφ₀ with ⟨U₁, U₂, hU1, hU2, h1, h2, hsub⟩
    have hV1 : (compactOpenTop (prodTVS V₁ V₂)).IsOpen (fun φ => U₁ (prodDualLeft φ)) :=
      dualPullback_cont (prodInl V₁ V₂) _ _ (prodInl_cont V₁ V₂) U₁ hU1
    have hV2 : (compactOpenTop (prodTVS V₁ V₂)).IsOpen (fun φ => U₂ (prodDualRight φ)) :=
      dualPullback_cont (prodInr V₁ V₂) _ _ (prodInr_cont V₁ V₂) U₂ hU2
    exact ⟨fun φ => U₁ (prodDualLeft φ) ∧ U₂ (prodDualRight φ),
      (compactOpenTop (prodTVS V₁ V₂)).isOpen_inter _ _ hV1 hV2,
      ⟨h1, h2⟩, fun φ ⟨ha, hb⟩ => hsub _ _ ha hb⟩
  cont_invFun W hW p hp := by
    rcases hW (prodDualMerge p) hp with ⟨C, eps, hC, heps, hsub⟩
    let C₁ : V₁.V → Prop := fun x => ∃ q, C q ∧ q.1 = x
    let C₂ : V₂.V → Prop := fun y => ∃ q, C q ∧ q.2 = y
    have hC1 : IsCompact V₁.top C₁ := isCompact_image (prodFst_cont V₁ V₂) hC
    have hC2 : IsCompact V₂.top C₂ := isCompact_image (prodSnd_cont V₁ V₂) hC
    let e2 : K.R := K.mul (ofHalf K) eps
    have he2 : ofLt K K.zero e2 := of_mul_pos K (of_zero_lt_half K) heps
    refine ⟨fun φ₁ => ∀ x, C₁ x → absLt K (ofSub K (φ₁.fn x) (p.1.fn x)) e2,
      fun φ₂ => ∀ y, C₂ y → absLt K (ofSub K (φ₂.fn y) (p.2.fn y)) e2,
      compactOpen_ball_isOpen V₁ hC1 p.1,
      compactOpen_ball_isOpen V₂ hC2 p.2,
      fun _ _ => by rw [of_sub_self]; exact absLt_zero K he2,
      fun _ _ => by rw [of_sub_self]; exact absLt_zero K he2,
      fun φ₁ φ₂ h1 h2 => hsub (prodDualMerge (φ₁, φ₂)) (fun q hq => ?_)⟩
    change absLt K (ofSub K (K.add (φ₁.fn q.1) (φ₂.fn q.2)) (K.add (p.1.fn q.1) (p.2.fn q.2))) eps
    have heq : ofSub K (K.add (φ₁.fn q.1) (φ₂.fn q.2)) (K.add (p.1.fn q.1) (p.2.fn q.2)) =
        K.add (ofSub K (φ₁.fn q.1) (p.1.fn q.1)) (ofSub K (φ₂.fn q.2) (p.2.fn q.2)) := by
      dsimp [ofSub]
      rw [of_neg_add, K.add_assoc, ← K.add_assoc (φ₂.fn q.2) (K.neg (p.1.fn q.1)),
          K.add_comm (φ₂.fn q.2) (K.neg (p.1.fn q.1)), K.add_assoc, ← K.add_assoc]
    rw [heq]
    have hsum := absLt_add K (h1 q.1 ⟨q, hq, rfl⟩) (h2 q.2 ⟨q, hq, rfl⟩)
    rw [of_half_add_half] at hsum
    exact hsum

private def prodHomeo {K : OrderedField} {V₁ V₂ W₁ W₂ : TVS K}
    (e₁ : LinearHomeo V₁ W₁) (e₂ : LinearHomeo V₂ W₂) :
    LinearHomeo (prodTVS V₁ V₂) (prodTVS W₁ W₂) where
  toFun p := (e₁.toFun p.1, e₂.toFun p.2)
  invFun q := (e₁.invFun q.1, e₂.invFun q.2)
  left_inv p := Prod.ext (e₁.left_inv p.1) (e₂.left_inv p.2)
  right_inv q := Prod.ext (e₁.right_inv q.1) (e₂.right_inv q.2)
  map_add p q := Prod.ext (e₁.map_add p.1 q.1) (e₂.map_add p.2 q.2)
  map_smul c p := Prod.ext (e₁.map_smul c p.1) (e₂.map_smul c p.2)
  cont_toFun W hW p hp := by
    rcases hW (e₁.toFun p.1, e₂.toFun p.2) hp with ⟨U₁, U₂, hU1, hU2, h1, h2, hsub⟩
    exact ⟨fun x => U₁ (e₁.toFun x), fun y => U₂ (e₂.toFun y),
      e₁.cont_toFun U₁ hU1, e₂.cont_toFun U₂ hU2, h1, h2, fun x y hx hy => hsub _ _ hx hy⟩
  cont_invFun W hW q hq := by
    rcases hW (e₁.invFun q.1, e₂.invFun q.2) hq with ⟨U₁, U₂, hU1, hU2, h1, h2, hsub⟩
    exact ⟨fun x => U₁ (e₁.invFun x), fun y => U₂ (e₂.invFun y),
      e₁.cont_invFun U₁ hU1, e₂.cont_invFun U₂ hU2, h1, h2, fun x y hx hy => hsub _ _ hx hy⟩

private theorem part3_prod_reflexive (K : OrderedField) (V₁ V₂ : TVS K)
    (h1 : IsCompactOpenReflexive V₁) (h2 : IsCompactOpenReflexive V₂) :
    IsCompactOpenReflexive (prodTVS V₁ V₂) := by
  rcases (isCompactOpenReflexive_iff_dualTVS V₁).mp h1 with ⟨ev1, hev1⟩
  rcases (isCompactOpenReflexive_iff_dualTVS V₂).mp h2 with ⟨ev2, hev2⟩
  rw [isCompactOpenReflexive_iff_dualTVS]
  let step1 : LinearHomeo (prodTVS V₁ V₂) (prodTVS (dualTVS (dualTVS V₁)) (dualTVS (dualTVS V₂))) :=
    prodHomeo ev1 ev2
  let step2 : LinearHomeo (prodTVS (dualTVS (dualTVS V₁)) (dualTVS (dualTVS V₂)))
      (dualTVS (prodTVS (dualTVS V₁) (dualTVS V₂))) :=
    linearHomeo_symm (prodDualHomeo (dualTVS V₁) (dualTVS V₂))
  let step3 : LinearHomeo (dualTVS (prodTVS (dualTVS V₁) (dualTVS V₂)))
      (dualTVS (dualTVS (prodTVS V₁ V₂))) :=
    dualHomeo (prodDualHomeo V₁ V₂)
  refine ⟨linearHomeo_trans (linearHomeo_trans step1 step2) step3, fun p φ => ?_⟩
  change K.add ((ev1.toFun p.1).fn (prodDualLeft φ)) ((ev2.toFun p.2).fn (prodDualRight φ)) = φ.fn p
  rw [hev1, hev2]
  let p' : V₁.V × V₂.V := p
  exact (φ.map_add (prodInl V₁ V₂ p'.1) (prodInr V₁ V₂ p'.2)).symm.trans
    (congrArg φ.fn (Prod.ext (tvs_add_zero V₁ p'.1) (V₂.zero_add p'.2)))

/-! ### 7. Part 4: Closure Under Compact-Open Duality -/

private theorem part4_dual_reflexive (K : OrderedField) (V D₁ : TVS K)
    (hD : IsDualTVS V D₁) (hV : IsCompactOpenReflexive V) : IsCompactOpenReflexive D₁ := by
  rcases hD with ⟨h, htop, hadd, hsmul⟩
  rcases (isCompactOpenReflexive_iff_dualTVS V).mp hV with ⟨evV, hevV⟩
  have hdual_ref : IsCompactOpenReflexive (dualTVS V) := by
    rw [isCompactOpenReflexive_iff_dualTVS]
    let e := linearHomeo_symm (dualHomeo evV)
    refine ⟨e, fun φ Ψ => ?_⟩
    let x : V.V := evV.invFun Ψ
    have hΨ : Ψ = evV.toFun x := (evV.right_inv Ψ).symm
    rw [hΨ]
    have hcancel := congrArg (fun θ : ContDual V => θ.fn x) ((dualHomeo evV).right_inv φ)
    change (e.toFun φ).fn (evV.toFun x) = (evV.toFun x).fn φ
    rw [hevV x φ]
    exact hcancel
  exact isCompactOpenReflexive_of_homeo
    (linearHomeo_symm (isDualTVS_homeo h htop hadd hsmul)) hdual_ref

/-! ### 8. Part 5: Finite-Dimensional Reflexivity -/

private def scalarTVS (K : OrderedField) : TVS K where
  V := K.R
  zero := K.zero
  add := K.add
  neg := K.neg
  smul := K.mul
  top := fieldTop K
  add_assoc := K.add_assoc
  zero_add := K.zero_add
  add_comm := K.add_comm
  add_left_neg := K.add_left_neg
  one_smul := K.one_mul
  mul_smul := K.mul_assoc
  smul_add := K.left_distrib
  add_smul := of_right_distrib K
  cont_add W hW ab hab := by
    rcases hW (K.add ab.1 ab.2) hab with ⟨eps, heps, hsub⟩
    let e2 := K.mul (ofHalf K) eps
    have he2 : ofLt K K.zero e2 := of_mul_pos K (of_zero_lt_half K) heps
    refine ⟨fun x => absLt K (ofSub K x ab.1) e2, fun y => absLt K (ofSub K y ab.2) e2,
      field_ball_isOpen K ab.1 e2, field_ball_isOpen K ab.2 e2,
      by dsimp; rw [of_sub_self]; exact absLt_zero K he2,
      by dsimp; rw [of_sub_self]; exact absLt_zero K he2,
      fun x y hx hy => hsub _ ?_⟩
    have heq : ofSub K (K.add x y) (K.add ab.1 ab.2) =
        K.add (ofSub K x ab.1) (ofSub K y ab.2) := by
      dsimp [ofSub]
      rw [of_neg_add, K.add_assoc, ← K.add_assoc y (K.neg ab.1),
          K.add_comm y (K.neg ab.1), K.add_assoc, ← K.add_assoc]
    rw [heq]
    have hsum := absLt_add K hx hy
    rw [of_half_add_half] at hsum
    exact hsum
  cont_smul W hW ab hab := by
    rcases hW (K.mul ab.1 ab.2) hab with ⟨eps, heps, hsub⟩
    let e3 := K.mul (ofThird K) eps
    have he3 : ofLt K K.zero e3 := of_mul_pos K (of_zero_lt_third K) heps
    have hb1 : ofLt K K.zero (K.add (ofAbs K ab.2) K.one) := by
      have h := of_add_lt_add_of_le_of_lt K (ofAbs_nonneg K ab.2) (of_zero_lt_one K)
      rw [K.zero_add] at h; exact h
    have ha1 : ofLt K K.zero (K.add (ofAbs K ab.1) K.one) := by
      have h := of_add_lt_add_of_le_of_lt K (ofAbs_nonneg K ab.1) (of_zero_lt_one K)
      rw [K.zero_add] at h; exact h
    let d1 := ofMin K K.one (K.mul e3 (K.inv (K.add (ofAbs K ab.2) K.one)))
    let d2 := ofMin K e3 (K.mul e3 (K.inv (K.add (ofAbs K ab.1) K.one)))
    have hd1 : ofLt K K.zero d1 :=
      ofMin_pos K (of_zero_lt_one K) (of_mul_pos K he3 (of_inv_pos K hb1))
    have hd2 : ofLt K K.zero d2 :=
      ofMin_pos K he3 (of_mul_pos K he3 (of_inv_pos K ha1))
    refine ⟨fun x => absLt K (ofSub K x ab.1) d1, fun y => absLt K (ofSub K y ab.2) d2,
      field_ball_isOpen K ab.1 d1, field_ball_isOpen K ab.2 d2,
      by dsimp; rw [of_sub_self]; exact absLt_zero K hd1,
      by dsimp; rw [of_sub_self]; exact absLt_zero K hd2,
      fun x y hx hy => hsub _ ?_⟩
    rw [of_mul_diff_decomp]
    have ht1 : absLt K (K.mul (ofSub K x ab.1) ab.2) e3 := by
      have hb_lt : absLt K ab.2 (K.add (ofAbs K ab.2) K.one) := by
        rw [absLt_iff_ofAbs_lt]
        have h := of_add_lt_add_left K (ofAbs K ab.2) (of_zero_lt_one K)
        rw [of_add_zero] at h; exact h
      have hm := absLt_mul K (absLt_mono K hx (ofMin_le_right K _ _)) hb_lt
      rw [K.mul_assoc, of_inv_mul_cancel K (fun h => hb1.2 h.symm), of_mul_one] at hm
      exact hm
    have ht2 : absLt K (K.mul ab.1 (ofSub K y ab.2)) e3 := by
      have ha_lt : absLt K ab.1 (K.add (ofAbs K ab.1) K.one) := by
        rw [absLt_iff_ofAbs_lt]
        have h := of_add_lt_add_left K (ofAbs K ab.1) (of_zero_lt_one K)
        rw [of_add_zero] at h; exact h
      have hm := absLt_mul K ha_lt (absLt_mono K hy (ofMin_le_right K _ _))
      have heq' : K.mul (K.add (ofAbs K ab.1) K.one)
          (K.mul e3 (K.inv (K.add (ofAbs K ab.1) K.one))) = e3 := by
        rw [K.mul_comm e3, ← K.mul_assoc,
            K.mul_inv_cancel _ (fun h => ha1.2 h.symm), K.one_mul]
      rw [heq'] at hm
      exact hm
    have ht3 : absLt K (K.mul (ofSub K x ab.1) (ofSub K y ab.2)) e3 := by
      have hm := absLt_mul K (absLt_mono K hx (ofMin_le_left K _ _))
        (absLt_mono K hy (ofMin_le_left K _ _))
      rw [K.one_mul] at hm
      exact hm
    have hsum := absLt_add K (absLt_add K ht1 ht2) ht3
    rw [of_third_add_third_add_third] at hsum
    exact hsum

private def scalarMulDual (K : OrderedField) (a : K.R) : ContDual (scalarTVS K) where
  fn x := K.mul x a
  map_add x y := of_right_distrib K x y a
  map_smul c x := K.mul_assoc c x a
  cont U hU := by
    apply isOpen_of_nhds
    intro x hx
    rcases (scalarTVS K).cont_smul U hU (x, a) hx with ⟨A, _, hA, _, hxA, haB, hsub⟩
    exact ⟨A, hA, hxA, fun y hy => hsub y a hy haB⟩

private def scalarDualHomeo (K : OrderedField) :
    LinearHomeo (dualTVS (scalarTVS K)) (scalarTVS K) where
  toFun φ := φ.fn K.one
  invFun a := scalarMulDual K a
  left_inv φ := contDual_ext (fun x => by
    let φ' : ContDual (scalarTVS K) := φ
    let x' : K.R := x
    change K.mul x' (φ'.fn K.one) = φ'.fn x'
    rw [← φ'.map_smul x' K.one]
    exact congrArg φ'.fn (of_mul_one K x'))
  right_inv a := K.one_mul a
  map_add _ _ := rfl
  map_smul _ _ := rfl
  cont_toFun U hU φ₀ hφ₀ := by
    rcases hU (φ₀.fn K.one) hφ₀ with ⟨eps, heps, hsub⟩
    exact ⟨fun x => x = K.one, eps, isCompact_singleton (fieldTop K) K.one, heps,
      fun φ hφ => hsub (φ.fn K.one) (hφ K.one rfl)⟩
  cont_invFun W hW a₀ ha₀ := by
    rcases hW (scalarMulDual K a₀) ha₀ with ⟨C, eps, hC, heps, hsub⟩
    rcases cont_bounded_on_compact (cont_id (fieldTop K)) hC with ⟨M, hM, hMbound⟩
    refine ⟨K.mul eps (K.inv M), of_mul_pos K heps (of_inv_pos K hM), fun a ha => ?_⟩
    refine hsub (scalarMulDual K a) (fun x hx => ?_)
    let x' : K.R := x
    change absLt K (ofSub K (K.mul x' a) (K.mul x' a₀)) eps
    rw [← of_mul_sub]
    have hm := absLt_mul K (hMbound x hx) ha
    have heq : K.mul M (K.mul eps (K.inv M)) = eps := by
      rw [K.mul_comm eps, ← K.mul_assoc, K.mul_inv_cancel M (fun h => hM.2 h.symm), K.one_mul]
    rw [heq] at hm
    exact hm

private theorem scalar_reflexive (K : OrderedField) : IsCompactOpenReflexive (scalarTVS K) := by
  rw [isCompactOpenReflexive_iff_dualTVS]
  let e : LinearHomeo (scalarTVS K) (dualTVS (dualTVS (scalarTVS K))) :=
    linearHomeo_trans (linearHomeo_symm (scalarDualHomeo K)) (dualHomeo (scalarDualHomeo K))
  refine ⟨e, fun a φ => ?_⟩
  let a' : K.R := a
  change K.mul (φ.fn K.one) a' = φ.fn a'
  rw [K.mul_comm, ← φ.map_smul a' K.one]
  exact congrArg φ.fn (of_mul_one K a')

private theorem zero_reflexive (K : OrderedField) : IsCompactOpenReflexive (zeroTVS K) := by
  rw [isCompactOpenReflexive_iff_dualTVS]
  refine ⟨{
    toFun := fun _ => dualZero (dualTVS (zeroTVS K))
    invFun := fun _ => ()
    left_inv := fun _ => rfl
    right_inv := fun Ψ => contDual_ext (fun φ => by
      have hφ : φ = dualZero (zeroTVS K) := contDual_ext (fun u => by
        cases u; exact contDual_map_zero φ)
      rw [hφ]
      exact (contDual_map_zero Ψ).symm)
    map_add := fun _ _ => contDual_ext (fun _ => (K.zero_add K.zero).symm)
    map_smul := fun c _ => contDual_ext (fun _ => (of_mul_zero K c).symm)
    cont_toFun := fun _ _ => trivial
    cont_invFun := fun _ _ => by
      apply isOpen_of_nhds
      intro _ hΨ
      exact ⟨fun _ => True, (compactOpenTop (dualTVS (zeroTVS K))).isOpen_univ, trivial,
        fun _ _ => hΨ⟩ },
    fun u φ => by
      cases u
      exact (contDual_map_zero φ).symm⟩

private theorem part5_fin_dim_reflexive (K : OrderedField) :
    ∃ S : TVS K, S.V = K.R ∧ (∀ h : S.V = K.R, h ▸ S.top = fieldTop K) ∧
      ∀ n : Nat, IsCompactOpenReflexive (powTVS S n) := by
  refine ⟨scalarTVS K, rfl, fun _ => rfl, fun n => ?_⟩
  induction n with
  | zero => exact zero_reflexive K
  | succ m ih =>
      exact part3_prod_reflexive K (scalarTVS K) (powTVS (scalarTVS K) m) (scalar_reflexive K) ih

/-! ### 9. Part 6: Sharp Hausdorff Non-Reflexive Boundary ($K^{(\mathbb{N})}$) -/

private def FinSupp (K : OrderedField) : Type :=
  { f : Nat → K.R // ∃ N : Nat, ∀ k : Nat, N ≤ k → f k = K.zero }

private theorem finSupp_ext {K : OrderedField} {x y : FinSupp K}
    (h : ∀ k, x.1 k = y.1 k) : x = y :=
  Subtype.ext (funext h)

private def finSuppTop (K : OrderedField) : TopSpace (FinSupp K) where
  IsOpen U := ∀ x : FinSupp K, U x →
    ∃ (F : List Nat) (eps : K.R), ofLt K K.zero eps ∧
      ∀ y : FinSupp K, (∀ k, k ∈ F → absLt K (ofSub K (y.1 k) (x.1 k)) eps) → U y
  isOpen_univ := fun _ _ => ⟨[], K.one, of_zero_lt_one K, fun _ _ => trivial⟩
  isOpen_inter := fun U V hU hV x ⟨hxU, hxV⟩ => by
    rcases hU x hxU with ⟨F₁, e1, he1, hsub1⟩
    rcases hV x hxV with ⟨F₂, e2, he2, hsub2⟩
    refine ⟨F₁ ++ F₂, ofMin K e1 e2, ofMin_pos K he1 he2, fun y hy => ⟨?_, ?_⟩⟩
    · exact hsub1 y (fun k hk =>
        absLt_mono K (hy k (List.mem_append_left F₂ hk)) (ofMin_le_left K e1 e2))
    · exact hsub2 y (fun k hk =>
        absLt_mono K (hy k (List.mem_append_right F₁ hk)) (ofMin_le_right K e1 e2))
  isOpen_sUnion := fun S hS x ⟨U, hUS, hxU⟩ => by
    rcases hS U hUS x hxU with ⟨F, eps, heps, hsub⟩
    exact ⟨F, eps, heps, fun y hy => ⟨U, hUS, hsub y hy⟩⟩

private theorem finSupp_ball_isOpen (K : OrderedField) (F : List Nat)
    (x₀ : FinSupp K) (eps : K.R) :
    (finSuppTop K).IsOpen
      (fun y => ∀ k, k ∈ F → absLt K (ofSub K (y.1 k) (x₀.1 k)) eps) := by
  intro x₁ hx₁
  rcases listMinPos K F (fun k => ofSub K eps (ofAbs K (ofSub K (x₁.1 k) (x₀.1 k))))
    K.one (of_zero_lt_one K)
    (fun k hk => of_sub_pos K ((absLt_iff_ofAbs_lt K _ eps).mp (hx₁ k hk))) with ⟨d, hd, _, hdle⟩
  refine ⟨F, d, hd, fun y hy k hk => ?_⟩
  have heq : ofSub K (y.1 k) (x₀.1 k) =
      K.add (ofSub K (y.1 k) (x₁.1 k)) (ofSub K (x₁.1 k) (x₀.1 k)) :=
    (of_sub_add_sub K _ _ _).symm
  rw [heq]
  have h1 := absLt_mono K (hy k hk) (hdle k hk)
  have h2 := absLt_add_of_le K h1 (K.le_refl (ofAbs K (ofSub K (x₁.1 k) (x₀.1 k))))
  rw [of_sub_add_cancel] at h2
  exact h2

private def finSuppTVS (K : OrderedField) : TVS K where
  V := FinSupp K
  zero := ⟨fun _ => K.zero, ⟨0, fun _ _ => rfl⟩⟩
  add x y := ⟨fun k => K.add (x.1 k) (y.1 k), by
    rcases x.2 with ⟨Nx, hNx⟩
    rcases y.2 with ⟨Ny, hNy⟩
    refine ⟨Nat.max Nx Ny, fun k hk => ?_⟩
    dsimp
    rw [hNx k (Nat.le_trans (Nat.le_max_left Nx Ny) hk),
        hNy k (Nat.le_trans (Nat.le_max_right Nx Ny) hk), K.zero_add]⟩
  neg x := ⟨fun k => K.neg (x.1 k), by
    rcases x.2 with ⟨Nx, hNx⟩
    exact ⟨Nx, fun k hk => by dsimp; rw [hNx k hk, of_neg_zero]⟩⟩
  smul c x := ⟨fun k => K.mul c (x.1 k), by
    rcases x.2 with ⟨Nx, hNx⟩
    exact ⟨Nx, fun k hk => by dsimp; rw [hNx k hk, of_mul_zero]⟩⟩
  top := finSuppTop K
  add_assoc x y z := finSupp_ext (fun k => K.add_assoc (x.1 k) (y.1 k) (z.1 k))
  zero_add x := finSupp_ext (fun k => K.zero_add (x.1 k))
  add_comm x y := finSupp_ext (fun k => K.add_comm (x.1 k) (y.1 k))
  add_left_neg x := finSupp_ext (fun k => K.add_left_neg (x.1 k))
  one_smul x := finSupp_ext (fun k => K.one_mul (x.1 k))
  mul_smul a b x := finSupp_ext (fun k => K.mul_assoc a b (x.1 k))
  smul_add a x y := finSupp_ext (fun k => K.left_distrib a (x.1 k) (y.1 k))
  add_smul a b x := finSupp_ext (fun k => of_right_distrib K a b (x.1 k))
  cont_add W hW pq hpq := by
    rcases hW _ hpq with ⟨F, eps, heps, hsub⟩
    let e2 := K.mul (ofHalf K) eps
    have he2 : ofLt K K.zero e2 := of_mul_pos K (of_zero_lt_half K) heps
    refine ⟨fun x => ∀ k, k ∈ F → absLt K (ofSub K (x.1 k) (pq.1.1 k)) e2,
      fun y => ∀ k, k ∈ F → absLt K (ofSub K (y.1 k) (pq.2.1 k)) e2,
      finSupp_ball_isOpen K F pq.1 e2,
      finSupp_ball_isOpen K F pq.2 e2,
      fun _ _ => by rw [of_sub_self]; exact absLt_zero K he2,
      fun _ _ => by rw [of_sub_self]; exact absLt_zero K he2,
      fun x y hx hy => hsub _ (fun k hk => ?_)⟩
    change absLt K (ofSub K (K.add (x.1 k) (y.1 k)) (K.add (pq.1.1 k) (pq.2.1 k))) eps
    have heq : ofSub K (K.add (x.1 k) (y.1 k)) (K.add (pq.1.1 k) (pq.2.1 k)) =
        K.add (ofSub K (x.1 k) (pq.1.1 k)) (ofSub K (y.1 k) (pq.2.1 k)) := by
      dsimp [ofSub]
      rw [of_neg_add, K.add_assoc, ← K.add_assoc (y.1 k) (K.neg (pq.1.1 k)),
          K.add_comm (y.1 k) (K.neg (pq.1.1 k)), K.add_assoc, ← K.add_assoc]
    rw [heq]
    have hsum := absLt_add K (hx k hk) (hy k hk)
    rw [of_half_add_half] at hsum
    exact hsum
  cont_smul W hW cp hcp := by
    rcases hW _ hcp with ⟨F, eps, heps, hsub⟩
    rcases listMaxNonneg K F (fun k => ofAbs K (cp.2.1 k)) with ⟨M₀, hM0, hMle⟩
    let M := K.add K.one M₀
    have hM : ofLt K K.zero M := by
      have h := of_add_lt_add_of_le_of_lt K hM0 (of_zero_lt_one K)
      rw [K.zero_add] at h; dsimp [M]; rw [K.add_comm]; exact h
    let e3 := K.mul (ofThird K) eps
    have he3 : ofLt K K.zero e3 := of_mul_pos K (of_zero_lt_third K) heps
    have hc1 : ofLt K K.zero (K.add (ofAbs K cp.1) K.one) := by
      have h := of_add_lt_add_of_le_of_lt K (ofAbs_nonneg K cp.1) (of_zero_lt_one K)
      rw [K.zero_add] at h; exact h
    let d1 := ofMin K K.one (K.mul e3 (K.inv M))
    let d2 := ofMin K e3 (K.mul e3 (K.inv (K.add (ofAbs K cp.1) K.one)))
    have hd1 : ofLt K K.zero d1 :=
      ofMin_pos K (of_zero_lt_one K) (of_mul_pos K he3 (of_inv_pos K hM))
    have hd2 : ofLt K K.zero d2 :=
      ofMin_pos K he3 (of_mul_pos K he3 (of_inv_pos K hc1))
    refine ⟨fun c => absLt K (ofSub K c cp.1) d1,
      fun y => ∀ k, k ∈ F → absLt K (ofSub K (y.1 k) (cp.2.1 k)) d2,
      field_ball_isOpen K cp.1 d1,
      finSupp_ball_isOpen K F cp.2 d2,
      by dsimp; rw [of_sub_self]; exact absLt_zero K hd1,
      fun _ _ => by rw [of_sub_self]; exact absLt_zero K hd2,
      fun c y hc hy => hsub _ (fun k hk => ?_)⟩
    change absLt K (ofSub K (K.mul c (y.1 k)) (K.mul cp.1 (cp.2.1 k))) eps
    rw [of_mul_diff_decomp]
    have ht1 : absLt K (K.mul (ofSub K c cp.1) (cp.2.1 k)) e3 := by
      have hbk : absLt K (cp.2.1 k) M := by
        rw [absLt_iff_ofAbs_lt]
        have h := of_add_lt_add_of_le_of_lt K (hMle k hk) (of_zero_lt_one K)
        rw [of_add_zero, K.add_comm] at h
        exact h
      have hm := absLt_mul K (absLt_mono K hc (ofMin_le_right K _ _)) hbk
      rw [K.mul_assoc, of_inv_mul_cancel K (fun h => hM.2 h.symm), of_mul_one] at hm
      exact hm
    have ht2 : absLt K (K.mul cp.1 (ofSub K (y.1 k) (cp.2.1 k))) e3 := by
      have hc_lt : absLt K cp.1 (K.add (ofAbs K cp.1) K.one) := by
        rw [absLt_iff_ofAbs_lt]
        have h := of_add_lt_add_left K (ofAbs K cp.1) (of_zero_lt_one K)
        rw [of_add_zero] at h; exact h
      have hm := absLt_mul K hc_lt (absLt_mono K (hy k hk) (ofMin_le_right K _ _))
      have heq' : K.mul (K.add (ofAbs K cp.1) K.one)
          (K.mul e3 (K.inv (K.add (ofAbs K cp.1) K.one))) = e3 := by
        rw [K.mul_comm e3, ← K.mul_assoc,
            K.mul_inv_cancel _ (fun h => hc1.2 h.symm), K.one_mul]
      rw [heq'] at hm
      exact hm
    have ht3 : absLt K (K.mul (ofSub K c cp.1) (ofSub K (y.1 k) (cp.2.1 k))) e3 := by
      have hm := absLt_mul K (absLt_mono K hc (ofMin_le_left K _ _))
        (absLt_mono K (hy k hk) (ofMin_le_left K _ _))
      rw [K.one_mul] at hm
      exact hm
    have hsum := absLt_add K (absLt_add K ht1 ht2) ht3
    rw [of_third_add_third_add_third] at hsum
    exact hsum

private def stdBasis (K : OrderedField) (n : Nat) : (finSuppTVS K).V :=
  ⟨fun k => if k = n then K.one else K.zero,
   ⟨n + 1, fun _ hk => if_neg (Nat.ne_of_gt hk)⟩⟩

private def coordProj (K : OrderedField) (n : Nat) : ContDual (finSuppTVS K) where
  fn x := x.1 n
  map_add _ _ := rfl
  map_smul _ _ := rfl
  cont U hU x hx := by
    rcases hU (x.1 n) hx with ⟨eps, heps, hsub⟩
    exact ⟨[n], eps, heps, fun y hy => hsub (y.1 n) (hy n List.mem_cons_self)⟩

private theorem finSupp_hausdorff (K : OrderedField) : IsHausdorff (finSuppTVS K).top := by
  intro x y hne
  have hex : ∃ k : Nat, x.1 k ≠ y.1 k :=
    Classical.byContradiction (fun h => hne (finSupp_ext (fun k =>
      Classical.byContradiction (fun hk => h ⟨k, hk⟩))))
  rcases hex with ⟨k, hk⟩
  have hdiff : ofSub K (x.1 k) (y.1 k) ≠ K.zero := by
    intro h0
    apply hk
    have h1 := congrArg (fun t => K.add t (y.1 k)) h0
    rw [of_sub_add_cancel, K.zero_add] at h1
    exact h1
  let d := ofAbs K (ofSub K (x.1 k) (y.1 k))
  have hd : ofLt K K.zero d := ofAbs_pos_of_ne_zero K hdiff
  let r := K.mul (ofHalf K) d
  have hr : ofLt K K.zero r := of_mul_pos K (of_zero_lt_half K) hd
  refine ⟨fun z => ∀ j, j ∈ [k] → absLt K (ofSub K (z.1 j) (x.1 j)) r,
    fun z => ∀ j, j ∈ [k] → absLt K (ofSub K (z.1 j) (y.1 j)) r,
    finSupp_ball_isOpen K [k] x r,
    finSupp_ball_isOpen K [k] y r,
    fun _ _ => by rw [of_sub_self]; exact absLt_zero K hr,
    fun _ _ => by rw [of_sub_self]; exact absLt_zero K hr,
    fun z ⟨hzx, hzy⟩ => ?_⟩
  have h1 : absLt K (ofSub K (x.1 k) (z.1 k)) r := by
    rw [← of_neg_sub]; exact absLt_neg K (hzx k List.mem_cons_self)
  have h2 : absLt K (ofSub K (z.1 k) (y.1 k)) r := hzy k List.mem_cons_self
  have hsum := absLt_add K h1 h2
  rw [of_sub_add_sub, of_half_add_half] at hsum
  have hlt := (absLt_iff_ofAbs_lt K _ d).mp hsum
  exact hlt.2 rfl

private theorem finSupp_dualSeparates (K : OrderedField) : DualSeparatesPoints (finSuppTVS K) := by
  intro x y hne
  have hex : ∃ k : Nat, x.1 k ≠ y.1 k :=
    Classical.byContradiction (fun h => hne (finSupp_ext (fun k =>
      Classical.byContradiction (fun hk => h ⟨k, hk⟩))))
  rcases hex with ⟨k, hk⟩
  exact ⟨coordProj K k, hk⟩

private def listMaxNat : List Nat → Nat
  | [] => 0
  | a :: t => Nat.max a (listMaxNat t)

private theorem le_listMaxNat (L : List Nat) (k : Nat) (hk : k ∈ L) : k ≤ listMaxNat L := by
  induction L with
  | nil => exact False.elim (List.not_mem_nil hk)
  | cons a t ih =>
    rcases List.mem_cons.mp hk with rfl | hkt
    · exact Nat.le_max_left k (listMaxNat t)
    · exact Nat.le_trans (ih hkt) (Nat.le_max_right a (listMaxNat t))

private theorem contDual_finSupp_support (K : OrderedField) (φ : ContDual (finSuppTVS K)) :
    ∃ N : Nat, ∀ k : Nat, N ≤ k → φ.fn (stdBasis K k) = K.zero := by
  have h0open : (finSuppTVS K).top.IsOpen (fun x => absLt K (ofSub K (φ.fn x) K.zero) K.one) :=
    φ.cont _ (field_ball_isOpen K K.zero K.one)
  have h0in : absLt K (ofSub K (φ.fn (finSuppTVS K).zero) K.zero) K.one := by
    rw [contDual_map_zero, of_sub_self]
    exact absLt_zero K (of_zero_lt_one K)
  rcases h0open (finSuppTVS K).zero h0in with ⟨F, eps, heps, hsub⟩
  refine ⟨listMaxNat F + 1, fun k hk => Classical.byContradiction fun hne => ?_⟩
  let c : K.R := K.inv (φ.fn (stdBasis K k))
  let v : (finSuppTVS K).V := (finSuppTVS K).smul c (stdBasis K k)
  have hv_in : ∀ j, j ∈ F → absLt K (ofSub K (v.1 j) ((finSuppTVS K).zero.1 j)) eps := by
    intro j hj
    have hjne : j ≠ k := Nat.ne_of_lt (Nat.lt_of_le_of_lt (le_listMaxNat F j hj) hk)
    change absLt K (ofSub K (K.mul c (if j = k then K.one else K.zero)) K.zero) eps
    rw [if_neg hjne, of_mul_zero, of_sub_self]
    exact absLt_zero K heps
  have hbound := hsub v hv_in
  dsimp at hbound
  rw [of_sub_zero, φ.map_smul, of_inv_mul_cancel K hne] at hbound
  exact hbound.1.2 rfl

private def pow2Inv (K : OrderedField) : Nat → K.R
  | 0 => K.one
  | n + 1 => K.mul (ofHalf K) (pow2Inv K n)

private theorem pow2Inv_pos (K : OrderedField) (n : Nat) : ofLt K K.zero (pow2Inv K n) := by
  induction n with
  | zero => exact of_zero_lt_one K
  | succ m ih => exact of_mul_pos K (of_zero_lt_half K) ih

private def sumFin (K : OrderedField) (f : Nat → K.R) : Nat → K.R
  | 0 => K.zero
  | n + 1 => K.add (sumFin K f n) (f n)

private theorem sumFin_eq_of_zero_ge (K : OrderedField) (f : Nat → K.R)
    {M N : Nat} (hMN : M ≤ N) (h0 : ∀ k, M ≤ k → f k = K.zero) :
    sumFin K f N = sumFin K f M := by
  induction N with
  | zero =>
    have hM0 : M = 0 := Nat.eq_zero_of_le_zero hMN
    subst hM0; rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hMN with rfl | hlt
    · rfl
    · have hle : M ≤ n := Nat.le_of_lt_succ hlt
      dsimp [sumFin]
      rw [h0 n hle, of_add_zero, ih hle]

private theorem sumFin_add (K : OrderedField) (f g : Nat → K.R) (N : Nat) :
    sumFin K (fun k => K.add (f k) (g k)) N = K.add (sumFin K f N) (sumFin K g N) := by
  induction N with
  | zero => exact (K.zero_add K.zero).symm
  | succ n ih =>
    dsimp [sumFin]
    rw [ih, K.add_assoc, ← K.add_assoc (sumFin K g n) (f n),
        K.add_comm (sumFin K g n) (f n), K.add_assoc, ← K.add_assoc]

private theorem sumFin_sub (K : OrderedField) (f g : Nat → K.R) (N : Nat) :
    sumFin K (fun k => ofSub K (f k) (g k)) N = ofSub K (sumFin K f N) (sumFin K g N) := by
  induction N with
  | zero => exact (of_sub_self K K.zero).symm
  | succ n ih =>
    dsimp [sumFin]
    rw [ih]
    dsimp [ofSub]
    rw [of_neg_add, K.add_assoc, ← K.add_assoc (K.neg (sumFin K g n)) (f n),
        K.add_comm (K.neg (sumFin K g n)) (f n), K.add_assoc, ← K.add_assoc]

private theorem sumFin_smul (K : OrderedField) (c : K.R) (f : Nat → K.R) (N : Nat) :
    sumFin K (fun k => K.mul c (f k)) N = K.mul c (sumFin K f N) := by
  induction N with
  | zero => exact (of_mul_zero K c).symm
  | succ n ih =>
    dsimp [sumFin]
    rw [ih, K.left_distrib]

private theorem sumFin_single (K : OrderedField) (f : Nat → K.R) (k₀ N : Nat)
    (hk0 : k₀ < N) (h0 : ∀ k, k ≠ k₀ → f k = K.zero) :
    sumFin K f N = f k₀ := by
  induction N with
  | zero => exact False.elim (Nat.not_lt_zero k₀ hk0)
  | succ n ih =>
    dsimp [sumFin]
    by_cases h : n = k₀
    · subst h
      have hzero : sumFin K f n = K.zero := by
        have hstep : ∀ m, m ≤ n → sumFin K f m = K.zero := by
          intro m hm
          induction m with
          | zero => rfl
          | succ j ihj =>
            dsimp [sumFin]
            rw [ihj (Nat.le_of_succ_le hm), h0 j (Nat.ne_of_lt hm), K.zero_add]
        exact hstep n (Nat.le_refl n)
      rw [hzero, K.zero_add]
    · have hlt : k₀ < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk0) (fun heq => h heq.symm)
      rw [h0 n h, of_add_zero, ih hlt]

private theorem sumFin_pow2Inv_eq (K : OrderedField) (N : Nat) :
    K.add (sumFin K (pow2Inv K) N) (K.mul (ofTwo K) (pow2Inv K N)) = ofTwo K := by
  induction N with
  | zero =>
    dsimp [sumFin, pow2Inv]
    rw [K.zero_add, of_mul_one]
  | succ m ih =>
    dsimp [sumFin, pow2Inv]
    have h2half : K.mul (ofTwo K) (K.mul (ofHalf K) (pow2Inv K m)) = pow2Inv K m := by
      dsimp [ofHalf]
      rw [← K.mul_assoc, K.mul_inv_cancel (ofTwo K) (fun h => (of_zero_lt_two K).2 h.symm), K.one_mul]
    rw [h2half, K.add_assoc]
    have h2 : K.add (pow2Inv K m) (pow2Inv K m) = K.mul (ofTwo K) (pow2Inv K m) := by
      dsimp [ofTwo]
      rw [of_right_distrib, K.one_mul]
    rw [h2, ih]

private theorem sumFin_pow2Inv_lt_two (K : OrderedField) (N : Nat) :
    ofLt K (sumFin K (pow2Inv K) N) (ofTwo K) := by
  have hpos : ofLt K K.zero (K.mul (ofTwo K) (pow2Inv K N)) :=
    of_mul_pos K (of_zero_lt_two K) (pow2Inv_pos K N)
  have h := of_add_lt_add_left K (sumFin K (pow2Inv K) N) hpos
  rw [of_add_zero, sumFin_pow2Inv_eq] at h
  exact h

private theorem sumFin_absLt_bound (K : OrderedField) (f : Nat → K.R) (N : Nat) {eps : K.R}
    (heps : ofLt K K.zero eps)
    (hf : ∀ k, absLt K (f k) eps) :
    absLt K (sumFin K (fun k => K.mul (pow2Inv K k) (f k)) N) (K.mul (ofTwo K) eps) := by
  have hle : ∀ n : Nat,
      K.le (ofAbs K (sumFin K (fun k => K.mul (pow2Inv K k) (f k)) n))
        (K.mul (sumFin K (pow2Inv K) n) eps) := by
    intro n
    induction n with
    | zero =>
      dsimp [sumFin]
      rw [ofAbs_zero, of_zero_mul]
      exact K.le_refl K.zero
    | succ m ih =>
      dsimp [sumFin]
      rw [of_right_distrib]
      have hterm : K.le (ofAbs K (K.mul (pow2Inv K m) (f m))) (K.mul (pow2Inv K m) eps) :=
        ((absLt_iff_ofAbs_lt K _ _).mp (absLt_mul_pos K (pow2Inv_pos K m) (hf m))).1
      exact K.le_trans _ _ _ (ofAbs_add_le K _ _) (of_add_le_add K ih hterm)
  rw [absLt_iff_ofAbs_lt]
  exact of_lt_of_le_of_lt K (hle N) (of_mul_lt_mul_of_pos_right K heps (sumFin_pow2Inv_lt_two K N))

private def nullSeqCompact (K : OrderedField) (x : (finSuppTVS K).V) : Prop :=
  x = (finSuppTVS K).zero ∨ ∃ k : Nat, x = stdBasis K k

private theorem nullSeqCompact_isCompact (K : OrderedField) :
    IsCompact (finSuppTVS K).top (nullSeqCompact K) := by
  intro I U hU hcov
  rcases hcov (finSuppTVS K).zero (Or.inl rfl) with ⟨i0, hi0⟩
  rcases hU i0 (finSuppTVS K).zero hi0 with ⟨F, eps, heps, hsub⟩
  have hexL : ∀ G : List Nat, ∃ L : List I, ∀ k, k ∈ G → ∃ i, i ∈ L ∧ U i (stdBasis K k) := by
    intro G
    induction G with
    | nil => exact ⟨[], fun _ hk => False.elim (List.not_mem_nil hk)⟩
    | cons a t ih =>
      rcases hcov (stdBasis K a) (Or.inr ⟨a, rfl⟩) with ⟨ia, hia⟩
      rcases ih with ⟨Lt, hLt⟩
      refine ⟨ia :: Lt, fun k hk => ?_⟩
      rcases List.mem_cons.mp hk with rfl | hkt
      · exact ⟨ia, List.mem_cons_self, hia⟩
      · rcases hLt k hkt with ⟨j, hj, hju⟩
        exact ⟨j, List.mem_cons_of_mem ia hj, hju⟩
  rcases hexL F with ⟨L, hL⟩
  refine ⟨i0 :: L, fun x hx => ?_⟩
  rcases hx with rfl | ⟨k, rfl⟩
  · exact ⟨i0, List.mem_cons_self, hi0⟩
  · by_cases hkF : k ∈ F
    · rcases hL k hkF with ⟨j, hj, hju⟩
      exact ⟨j, List.mem_cons_of_mem i0 hj, hju⟩
    · refine ⟨i0, List.mem_cons_self, hsub (stdBasis K k) (fun j hj => ?_)⟩
      have hjne : j ≠ k := fun heq => hkF (heq ▸ hj)
      change absLt K (ofSub K (if j = k then K.one else K.zero) K.zero) eps
      rw [if_neg hjne, of_sub_self]
      exact absLt_zero K heps

private noncomputable def bidualWitnessFn (K : OrderedField) (φ : ContDual (finSuppTVS K)) : K.R :=
  let N := Classical.choose (contDual_finSupp_support K φ)
  sumFin K (fun k => K.mul (pow2Inv K k) (φ.fn (stdBasis K k))) N

private theorem bidualWitnessFn_eq (K : OrderedField) (φ : ContDual (finSuppTVS K))
    (M : Nat) (hM : ∀ k, M ≤ k → φ.fn (stdBasis K k) = K.zero) :
    bidualWitnessFn K φ = sumFin K (fun k => K.mul (pow2Inv K k) (φ.fn (stdBasis K k))) M := by
  dsimp [bidualWitnessFn]
  let N := Classical.choose (contDual_finSupp_support K φ)
  have hN : ∀ k, N ≤ k → φ.fn (stdBasis K k) = K.zero :=
    Classical.choose_spec (contDual_finSupp_support K φ)
  let Q := Nat.max N M
  have h1 : sumFin K (fun k => K.mul (pow2Inv K k) (φ.fn (stdBasis K k))) Q =
      sumFin K (fun k => K.mul (pow2Inv K k) (φ.fn (stdBasis K k))) N :=
    sumFin_eq_of_zero_ge K _ (Nat.le_max_left N M) (fun k hk => by rw [hN k hk, of_mul_zero])
  have h2 : sumFin K (fun k => K.mul (pow2Inv K k) (φ.fn (stdBasis K k))) Q =
      sumFin K (fun k => K.mul (pow2Inv K k) (φ.fn (stdBasis K k))) M :=
    sumFin_eq_of_zero_ge K _ (Nat.le_max_right N M) (fun k hk => by rw [hM k hk, of_mul_zero])
  rw [← h1, h2]

private noncomputable def bidualWitness (K : OrderedField) :
    ContDual (dualTVS (finSuppTVS K)) where
  fn := bidualWitnessFn K
  map_add φ ψ := by
    rcases contDual_finSupp_support K φ with ⟨N1, hN1⟩
    rcases contDual_finSupp_support K ψ with ⟨N2, hN2⟩
    let M := Nat.max N1 N2
    have hM1 : ∀ k, M ≤ k → φ.fn (stdBasis K k) = K.zero :=
      fun k hk => hN1 k (Nat.le_trans (Nat.le_max_left N1 N2) hk)
    have hM2 : ∀ k, M ≤ k → ψ.fn (stdBasis K k) = K.zero :=
      fun k hk => hN2 k (Nat.le_trans (Nat.le_max_right N1 N2) hk)
    have hM12 : ∀ k, M ≤ k → (dualAdd φ ψ).fn (stdBasis K k) = K.zero :=
      fun k hk => by change K.add (φ.fn _) (ψ.fn _) = K.zero; rw [hM1 k hk, hM2 k hk, K.zero_add]
    change bidualWitnessFn K (dualAdd φ ψ) = K.add (bidualWitnessFn K φ) (bidualWitnessFn K ψ)
    rw [bidualWitnessFn_eq K (dualAdd φ ψ) M hM12,
        bidualWitnessFn_eq K φ M hM1, bidualWitnessFn_eq K ψ M hM2, ← sumFin_add]
    congr
    funext k
    exact K.left_distrib (pow2Inv K k) (φ.fn (stdBasis K k)) (ψ.fn (stdBasis K k))
  map_smul c φ := by
    rcases contDual_finSupp_support K φ with ⟨N, hN⟩
    have hNc : ∀ k, N ≤ k → (dualSmul c φ).fn (stdBasis K k) = K.zero :=
      fun k hk => by change K.mul c (φ.fn _) = K.zero; rw [hN k hk, of_mul_zero]
    change bidualWitnessFn K (dualSmul c φ) = K.mul c (bidualWitnessFn K φ)
    rw [bidualWitnessFn_eq K (dualSmul c φ) N hNc,
        bidualWitnessFn_eq K φ N hN, ← sumFin_smul]
    congr
    funext k
    change K.mul (pow2Inv K k) (K.mul c (φ.fn (stdBasis K k))) =
      K.mul c (K.mul (pow2Inv K k) (φ.fn (stdBasis K k)))
    rw [← K.mul_assoc, K.mul_comm (pow2Inv K k) c, K.mul_assoc]
  cont U hU φ₀ hφ₀ := by
    rcases hU (bidualWitnessFn K φ₀) hφ₀ with ⟨eps, heps, hsub⟩
    let e2 := K.mul (ofHalf K) eps
    have he2 : ofLt K K.zero e2 := of_mul_pos K (of_zero_lt_half K) heps
    refine ⟨nullSeqCompact K, e2, nullSeqCompact_isCompact K, he2, fun φ hφ => ?_⟩
    rcases contDual_finSupp_support K φ with ⟨N1, hN1⟩
    rcases contDual_finSupp_support K φ₀ with ⟨N2, hN2⟩
    let M := Nat.max N1 N2
    have hM1 : ∀ k, M ≤ k → φ.fn (stdBasis K k) = K.zero :=
      fun k hk => hN1 k (Nat.le_trans (Nat.le_max_left N1 N2) hk)
    have hM2 : ∀ k, M ≤ k → φ₀.fn (stdBasis K k) = K.zero :=
      fun k hk => hN2 k (Nat.le_trans (Nat.le_max_right N1 N2) hk)
    refine hsub (bidualWitnessFn K φ) ?_
    rw [bidualWitnessFn_eq K φ M hM1, bidualWitnessFn_eq K φ₀ M hM2, ← sumFin_sub]
    have hrew : (fun k => ofSub K (K.mul (pow2Inv K k) (φ.fn (stdBasis K k)))
        (K.mul (pow2Inv K k) (φ₀.fn (stdBasis K k)))) =
      (fun k => K.mul (pow2Inv K k) (ofSub K (φ.fn (stdBasis K k)) (φ₀.fn (stdBasis K k)))) := by
      funext k
      exact (of_mul_sub K (pow2Inv K k) _ _).symm
    rw [hrew]
    have hbound := sumFin_absLt_bound K
      (fun k => ofSub K (φ.fn (stdBasis K k)) (φ₀.fn (stdBasis K k))) M he2
      (fun k => hφ (stdBasis K k) (Or.inr ⟨k, rfl⟩))
    have h2e2 : K.mul (ofTwo K) e2 = eps := by
      dsimp [e2, ofHalf]
      rw [← K.mul_assoc, K.mul_inv_cancel (ofTwo K) (fun h => (of_zero_lt_two K).2 h.symm),
          K.one_mul]
    rw [h2e2] at hbound
    exact hbound

private theorem finSupp_not_reflexive (K : OrderedField) :
    ¬ IsCompactOpenReflexive (finSuppTVS K) := by
  intro href
  rcases (isCompactOpenReflexive_iff_dualTVS (finSuppTVS K)).mp href with ⟨e, hev⟩
  let x : (finSuppTVS K).V := e.invFun (bidualWitness K)
  rcases x.2 with ⟨N, hN⟩
  have hval : (coordProj K N).fn x = (bidualWitness K).fn (coordProj K N) := by
    rw [← hev x (coordProj K N)]
    exact congrArg (fun Ψ : ContDual (dualTVS (finSuppTVS K)) => Ψ.fn (coordProj K N)) (e.right_inv (bidualWitness K))
  have hleft : (coordProj K N).fn x = K.zero := hN N (Nat.le_refl N)
  have hright : (bidualWitness K).fn (coordProj K N) = pow2Inv K N := by
    change bidualWitnessFn K (coordProj K N) = pow2Inv K N
    rw [bidualWitnessFn_eq K (coordProj K N) (N + 1) (fun k hk => by
      change (if N = k then K.one else K.zero) = K.zero
      exact if_neg (Nat.ne_of_lt hk))]
    rw [sumFin_single K _ N (N + 1) (Nat.lt_succ_self N) (fun k hk => by
      change K.mul (pow2Inv K k) (if N = k then K.one else K.zero) = K.zero
      rw [if_neg (fun heq => hk heq.symm), of_mul_zero])]
    change K.mul (pow2Inv K N) (if N = N then K.one else K.zero) = pow2Inv K N
    rw [if_pos rfl, of_mul_one]
  rw [hleft, hright] at hval
  exact (pow2Inv_pos K N).2 hval

private theorem part6_non_reflexive_hausdorff (K : OrderedField) :
    ∃ V : TVS K, IsHausdorff V.top ∧ DualSeparatesPoints V ∧ ¬ IsCompactOpenReflexive V :=
  ⟨finSuppTVS K, finSupp_hausdorff K, finSupp_dualSeparates K, finSupp_not_reflexive K⟩

/-! ### 10. Part 7: Constructive Witness `Nonempty OrderedField` via $\mathbb{Q}$ -/

private def ratDen (n : Nat) : Int := (n : Int) + 1

private theorem ratDen_pos (n : Nat) : (0 : Int) < ratDen n := by
  dsimp [ratDen]; omega

private theorem ratDen_ne_zero (n : Nat) : ratDen n ≠ 0 := by
  have := ratDen_pos n; omega

private theorem int_mul_right_cancel {a b c : Int} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have hsub : (a - b) * c = 0 := by
    rw [Int.sub_mul, h, Int.sub_self]
  rcases Int.mul_eq_zero.mp hsub with h0 | hc0
  · omega
  · exact False.elim (hc hc0)

private theorem int_le_of_mul_le_mul_right {a b c : Int} (hc : 0 < c) (h : a * c ≤ b * c) :
    a ≤ b := by
  apply Classical.byContradiction
  intro hlt
  have hba : 0 < a - b := by omega
  have hprod : 0 < (a - b) * c := Int.mul_pos hba hc
  rw [Int.sub_mul] at hprod
  omega

private def ratRel (p q : Int × Nat) : Prop :=
  p.1 * ratDen q.2 = q.1 * ratDen p.2

private theorem ratRel_refl (p : Int × Nat) : ratRel p p := rfl

private theorem ratRel_symm {p q : Int × Nat} (h : ratRel p q) : ratRel q p := h.symm

private theorem ratRel_trans {p q r : Int × Nat} (h1 : ratRel p q) (h2 : ratRel q r) :
    ratRel p r := by
  dsimp [ratRel] at *
  apply int_mul_right_cancel (ratDen_ne_zero q.2)
  calc p.1 * ratDen r.2 * ratDen q.2
      = p.1 * ratDen q.2 * ratDen r.2 := by rw [Int.mul_assoc, Int.mul_comm (ratDen r.2), ← Int.mul_assoc]
    _ = q.1 * ratDen p.2 * ratDen r.2 := by rw [h1]
    _ = q.1 * ratDen r.2 * ratDen p.2 := by rw [Int.mul_assoc, Int.mul_comm (ratDen p.2), ← Int.mul_assoc]
    _ = r.1 * ratDen q.2 * ratDen p.2 := by rw [h2]
    _ = r.1 * ratDen p.2 * ratDen q.2 := by rw [Int.mul_assoc, Int.mul_comm (ratDen q.2), ← Int.mul_assoc]

private def ratSetoid : Setoid (Int × Nat) where
  r := ratRel
  iseqv := ⟨ratRel_refl, ratRel_symm, ratRel_trans⟩

private def RatQ : Type := Quotient ratSetoid

private def ratMk (p : Int × Nat) : RatQ := Quotient.mk ratSetoid p

private def ratMulDen (b d : Nat) : Nat := b * d + b + d

private theorem ratDen_mulDen (b d : Nat) : ratDen (ratMulDen b d) = ratDen b * ratDen d := by
  dsimp [ratDen, ratMulDen]
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

private def ratAddRaw (p q : Int × Nat) : Int × Nat :=
  (p.1 * ratDen q.2 + q.1 * ratDen p.2, ratMulDen p.2 q.2)

private def ratNegRaw (p : Int × Nat) : Int × Nat :=
  (-p.1, p.2)

private def ratMulRaw (p q : Int × Nat) : Int × Nat :=
  (p.1 * q.1, ratMulDen p.2 q.2)

private def ratInvRaw (p : Int × Nat) : Int × Nat :=
  if 0 < p.1 then (ratDen p.2, Int.toNat p.1 - 1)
  else if p.1 < 0 then (-ratDen p.2, Int.toNat (-p.1) - 1)
  else (0, 0)

private def ratLeRaw (p q : Int × Nat) : Prop :=
  p.1 * ratDen q.2 ≤ q.1 * ratDen p.2

private theorem ratAdd_resp (p1 p2 q1 q2 : Int × Nat)
    (hp : ratRel p1 p2) (hq : ratRel q1 q2) : ratRel (ratAddRaw p1 q1) (ratAddRaw p2 q2) := by
  dsimp [ratRel, ratAddRaw] at *
  rw [ratDen_mulDen, ratDen_mulDen, Int.add_mul, Int.add_mul]
  have h1 : p1.1 * ratDen q1.2 * (ratDen p2.2 * ratDen q2.2) =
      p2.1 * ratDen q2.2 * (ratDen p1.2 * ratDen q1.2) := by
    calc p1.1 * ratDen q1.2 * (ratDen p2.2 * ratDen q2.2)
        = (p1.1 * ratDen p2.2) * (ratDen q1.2 * ratDen q2.2) := by
            rw [Int.mul_assoc, ← Int.mul_assoc (ratDen q1.2), Int.mul_comm (ratDen q1.2) (ratDen p2.2),
                Int.mul_assoc (ratDen p2.2), ← Int.mul_assoc]
      _ = (p2.1 * ratDen p1.2) * (ratDen q1.2 * ratDen q2.2) := by rw [hp]
      _ = p2.1 * ratDen q2.2 * (ratDen p1.2 * ratDen q1.2) := by
            rw [Int.mul_assoc, Int.mul_comm (ratDen q1.2) (ratDen q2.2),
                ← Int.mul_assoc (ratDen p1.2), Int.mul_comm (ratDen p1.2) (ratDen q2.2),
                Int.mul_assoc (ratDen q2.2), ← Int.mul_assoc]
  have h2 : q1.1 * ratDen p1.2 * (ratDen p2.2 * ratDen q2.2) =
      q2.1 * ratDen p2.2 * (ratDen p1.2 * ratDen q1.2) := by
    calc q1.1 * ratDen p1.2 * (ratDen p2.2 * ratDen q2.2)
        = (q1.1 * ratDen q2.2) * (ratDen p1.2 * ratDen p2.2) := by
            rw [Int.mul_assoc, Int.mul_comm (ratDen p2.2) (ratDen q2.2),
                ← Int.mul_assoc (ratDen p1.2), Int.mul_comm (ratDen p1.2) (ratDen q2.2),
                Int.mul_assoc (ratDen q2.2), ← Int.mul_assoc]
      _ = (q2.1 * ratDen q1.2) * (ratDen p1.2 * ratDen p2.2) := by rw [hq]
      _ = q2.1 * ratDen p2.2 * (ratDen p1.2 * ratDen q1.2) := by
            rw [Int.mul_assoc, Int.mul_comm (ratDen p1.2) (ratDen p2.2),
                ← Int.mul_assoc (ratDen q1.2), Int.mul_comm (ratDen q1.2) (ratDen p2.2),
                Int.mul_assoc (ratDen p2.2), Int.mul_comm (ratDen q1.2) (ratDen p1.2), ← Int.mul_assoc]
  rw [h1, h2]

private theorem ratNeg_resp (p1 p2 : Int × Nat) (hp : ratRel p1 p2) :
    ratRel (ratNegRaw p1) (ratNegRaw p2) := by
  dsimp [ratRel, ratNegRaw] at *
  rw [Int.neg_mul, Int.neg_mul, hp]

private theorem ratMul_resp (p1 p2 q1 q2 : Int × Nat)
    (hp : ratRel p1 p2) (hq : ratRel q1 q2) : ratRel (ratMulRaw p1 q1) (ratMulRaw p2 q2) := by
  dsimp [ratRel, ratMulRaw] at *
  rw [ratDen_mulDen, ratDen_mulDen]
  calc p1.1 * q1.1 * (ratDen p2.2 * ratDen q2.2)
      = (p1.1 * ratDen p2.2) * (q1.1 * ratDen q2.2) := by
          rw [Int.mul_assoc, ← Int.mul_assoc q1.1, Int.mul_comm q1.1 (ratDen p2.2),
              Int.mul_assoc (ratDen p2.2), ← Int.mul_assoc]
    _ = (p2.1 * ratDen p1.2) * (q2.1 * ratDen q1.2) := by rw [hp, hq]
    _ = p2.1 * q2.1 * (ratDen p1.2 * ratDen q1.2) := by
          rw [Int.mul_assoc, ← Int.mul_assoc (ratDen p1.2), Int.mul_comm (ratDen p1.2) q2.1,
              Int.mul_assoc q2.1, ← Int.mul_assoc]

private theorem ratInv_resp (p1 p2 : Int × Nat) (hp : ratRel p1 p2) :
    ratRel (ratInvRaw p1) (ratInvRaw p2) := by
  dsimp [ratRel] at hp
  have hd1 := ratDen_pos p1.2
  have hd2 := ratDen_pos p2.2
  have hsame_pos : 0 < p1.1 ↔ 0 < p2.1 := by
    constructor
    · intro h1
      have hm : 0 < p2.1 * ratDen p1.2 := hp ▸ Int.mul_pos h1 hd2
      apply Classical.byContradiction
      intro h2
      have hle : p2.1 ≤ 0 := by omega
      have hprod : p2.1 * ratDen p1.2 ≤ 0 := by
        have := Int.mul_nonneg (show 0 ≤ -p2.1 by omega) (show 0 ≤ ratDen p1.2 by omega)
        rw [Int.neg_mul] at this; omega
      omega
    · intro h2
      have hm : 0 < p1.1 * ratDen p2.2 := hp.symm ▸ Int.mul_pos h2 hd1
      apply Classical.byContradiction
      intro h1
      have hle : p1.1 ≤ 0 := by omega
      have hprod : p1.1 * ratDen p2.2 ≤ 0 := by
        have := Int.mul_nonneg (show 0 ≤ -p1.1 by omega) (show 0 ≤ ratDen p2.2 by omega)
        rw [Int.neg_mul] at this; omega
      omega
  have hsame_neg : p1.1 < 0 ↔ p2.1 < 0 := by
    constructor
    · intro h1
      have hm : p2.1 * ratDen p1.2 < 0 := by
        have := Int.mul_pos (show 0 < -p1.1 by omega) hd2
        rw [Int.neg_mul] at this; omega
      apply Classical.byContradiction
      intro h2
      have hprod : 0 ≤ p2.1 * ratDen p1.2 := Int.mul_nonneg (by omega) (by omega)
      omega
    · intro h2
      have hm : p1.1 * ratDen p2.2 < 0 := by
        have := Int.mul_pos (show 0 < -p2.1 by omega) hd1
        rw [Int.neg_mul] at this; omega
      apply Classical.byContradiction
      intro h1
      have hprod : 0 ≤ p1.1 * ratDen p2.2 := Int.mul_nonneg (by omega) (by omega)
      omega
  dsimp [ratRel, ratInvRaw]
  by_cases h1 : 0 < p1.1
  · have h2 : 0 < p2.1 := hsame_pos.mp h1
    rw [if_pos h1, if_pos h2]
    dsimp [ratDen]
    have ha : ((Int.toNat p2.1 - 1 : Nat) : Int) + 1 = p2.1 := by omega
    have hb : ((Int.toNat p1.1 - 1 : Nat) : Int) + 1 = p1.1 := by omega
    rw [ha, hb, Int.mul_comm _ p2.1, Int.mul_comm _ p1.1]
    exact hp.symm
  · have h2 : ¬ 0 < p2.1 := fun h => h1 (hsame_pos.mpr h)
    rw [if_neg h1, if_neg h2]
    by_cases h1' : p1.1 < 0
    · have h2' : p2.1 < 0 := hsame_neg.mp h1'
      rw [if_pos h1', if_pos h2']
      dsimp [ratDen]
      have ha : ((Int.toNat (-p2.1) - 1 : Nat) : Int) + 1 = -p2.1 := by omega
      have hb : ((Int.toNat (-p1.1) - 1 : Nat) : Int) + 1 = -p1.1 := by omega
      rw [ha, hb, Int.neg_mul, Int.mul_neg, Int.neg_neg,
          Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_comm _ p2.1, Int.mul_comm _ p1.1]
      exact hp.symm
    · have h2' : ¬ p2.1 < 0 := fun h => h1' (hsame_neg.mpr h)
      rw [if_neg h1', if_neg h2']

private theorem ratLe_resp (p1 p2 q1 q2 : Int × Nat)
    (hp : ratRel p1 p2) (hq : ratRel q1 q2) : ratLeRaw p1 q1 = ratLeRaw p2 q2 := by
  dsimp [ratRel, ratLeRaw] at *
  apply propext
  have hmul : ∀ a1 a2 b1 b2 : Int × Nat,
      a1.1 * ratDen a2.2 = a2.1 * ratDen a1.2 →
      b1.1 * ratDen b2.2 = b2.1 * ratDen b1.2 →
      a1.1 * ratDen b1.2 ≤ b1.1 * ratDen a1.2 →
      a2.1 * ratDen b2.2 ≤ b2.1 * ratDen a2.2 := by
    intro a1 a2 b1 b2 ha hb hle
    have hpos : 0 < ratDen a1.2 * ratDen b1.2 := Int.mul_pos (ratDen_pos a1.2) (ratDen_pos b1.2)
    apply int_le_of_mul_le_mul_right hpos
    have hl : a2.1 * ratDen b2.2 * (ratDen a1.2 * ratDen b1.2) =
        a1.1 * ratDen b1.2 * (ratDen a2.2 * ratDen b2.2) := by
      calc a2.1 * ratDen b2.2 * (ratDen a1.2 * ratDen b1.2)
          = (a2.1 * ratDen a1.2) * (ratDen b2.2 * ratDen b1.2) := by
              rw [Int.mul_assoc, ← Int.mul_assoc (ratDen b2.2), Int.mul_comm (ratDen b2.2) (ratDen a1.2),
                  Int.mul_assoc (ratDen a1.2), ← Int.mul_assoc]
        _ = (a1.1 * ratDen a2.2) * (ratDen b2.2 * ratDen b1.2) := by rw [← ha]
        _ = a1.1 * ratDen b1.2 * (ratDen a2.2 * ratDen b2.2) := by
              rw [Int.mul_assoc, Int.mul_comm (ratDen b2.2) (ratDen b1.2),
                  ← Int.mul_assoc (ratDen a2.2), Int.mul_comm (ratDen a2.2) (ratDen b1.2),
                  Int.mul_assoc (ratDen b1.2), ← Int.mul_assoc]
    have hr : b2.1 * ratDen a2.2 * (ratDen a1.2 * ratDen b1.2) =
        b1.1 * ratDen a1.2 * (ratDen a2.2 * ratDen b2.2) := by
      calc b2.1 * ratDen a2.2 * (ratDen a1.2 * ratDen b1.2)
          = (b2.1 * ratDen b1.2) * (ratDen a2.2 * ratDen a1.2) := by
              rw [Int.mul_assoc, Int.mul_comm (ratDen a1.2) (ratDen b1.2),
                  ← Int.mul_assoc (ratDen a2.2), Int.mul_comm (ratDen a2.2) (ratDen b1.2),
                  Int.mul_assoc (ratDen b1.2), ← Int.mul_assoc]
        _ = (b1.1 * ratDen b2.2) * (ratDen a2.2 * ratDen a1.2) := by rw [← hb]
        _ = b1.1 * ratDen a1.2 * (ratDen a2.2 * ratDen b2.2) := by
              rw [Int.mul_assoc, Int.mul_comm (ratDen a2.2) (ratDen a1.2),
                  ← Int.mul_assoc (ratDen b2.2), Int.mul_comm (ratDen b2.2) (ratDen a1.2),
                  Int.mul_assoc (ratDen a1.2), Int.mul_comm (ratDen b2.2) (ratDen a2.2), ← Int.mul_assoc]
    rw [hl, hr]
    have hc : 0 ≤ ratDen a2.2 * ratDen b2.2 :=
      Int.le_of_lt (Int.mul_pos (ratDen_pos a2.2) (ratDen_pos b2.2))
    have hdiff := Int.mul_nonneg (show 0 ≤ b1.1 * ratDen a1.2 - a1.1 * ratDen b1.2 by omega) hc
    rw [Int.sub_mul] at hdiff
    omega
  exact ⟨hmul p1 p2 q1 q2 hp hq, hmul p2 p1 q2 q1 hp.symm hq.symm⟩

private def ratAdd : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun p q => ratMk (ratAddRaw p q))
    (fun p1 q1 p2 q2 hp hq => Quotient.sound (ratAdd_resp p1 p2 q1 q2 hp hq))

private def ratNeg : RatQ → RatQ :=
  Quotient.lift (fun p => ratMk (ratNegRaw p))
    (fun p1 p2 hp => Quotient.sound (ratNeg_resp p1 p2 hp))

private def ratMul : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun p q => ratMk (ratMulRaw p q))
    (fun p1 q1 p2 q2 hp hq => Quotient.sound (ratMul_resp p1 p2 q1 q2 hp hq))

private def ratInv : RatQ → RatQ :=
  Quotient.lift (fun p => ratMk (ratInvRaw p))
    (fun p1 p2 hp => Quotient.sound (ratInv_resp p1 p2 hp))

private def ratLe : RatQ → RatQ → Prop :=
  Quotient.lift₂ ratLeRaw (fun p1 q1 p2 q2 hp hq => ratLe_resp p1 p2 q1 q2 hp hq)

private def ratOrderedField : OrderedField where
  R := RatQ
  zero := ratMk (0, 0)
  one := ratMk (1, 0)
  add := ratAdd
  neg := ratNeg
  mul := ratMul
  inv := ratInv
  le := ratLe
  zero_ne_one := by
    intro h
    have hrel : ratRel (0, 0) (1, 0) := Quotient.exact h
    dsimp [ratRel, ratDen] at hrel
    omega
  add_assoc a b c := by
    refine Quotient.inductionOn₃ a b c (fun p q r => Quotient.sound ?_)
    change ratRel _ _
    dsimp [ratRel, ratAddRaw]
    simp only [ratDen_mulDen, Int.add_mul, Int.mul_assoc]
    have h2 : ratDen p.2 * (ratDen r.2 * (ratDen p.2 * (ratDen q.2 * ratDen r.2))) =
        ratDen r.2 * (ratDen p.2 * (ratDen p.2 * (ratDen q.2 * ratDen r.2))) := by
      rw [← Int.mul_assoc (ratDen p.2) (ratDen r.2), Int.mul_comm (ratDen p.2) (ratDen r.2),
          Int.mul_assoc]
    have h3 : ratDen p.2 * (ratDen q.2 * (ratDen p.2 * (ratDen q.2 * ratDen r.2))) =
        ratDen q.2 * (ratDen p.2 * (ratDen p.2 * (ratDen q.2 * ratDen r.2))) := by
      rw [← Int.mul_assoc (ratDen p.2) (ratDen q.2), Int.mul_comm (ratDen p.2) (ratDen q.2),
          Int.mul_assoc]
    rw [Int.add_assoc, h2, h3]
  zero_add a := by
    refine Quotient.inductionOn a (fun p => Quotient.sound ?_)
    change ratRel _ _
    dsimp [ratRel, ratAddRaw]
    rw [ratDen_mulDen]
    dsimp [ratDen]
    rw [Int.zero_mul, Int.zero_add, Int.mul_one, Int.one_mul]
  add_comm a b := by
    refine Quotient.inductionOn₂ a b (fun p q => Quotient.sound ?_)
    change ratRel _ _
    dsimp [ratRel, ratAddRaw]
    rw [ratDen_mulDen, ratDen_mulDen, Int.add_comm (p.1 * ratDen q.2), Int.mul_comm (ratDen q.2)]
  add_left_neg a := by
    refine Quotient.inductionOn a (fun p => Quotient.sound ?_)
    change ratRel _ _
    dsimp [ratRel, ratAddRaw, ratNegRaw]
    rw [Int.neg_mul, Int.add_comm (- (p.1 * ratDen p.2)), ← Int.sub_eq_add_neg, Int.sub_self,
        Int.zero_mul, Int.zero_mul]
  mul_assoc a b c := by
    refine Quotient.inductionOn₃ a b c (fun p q r => Quotient.sound ?_)
    change ratRel _ _
    dsimp [ratRel, ratMulRaw]
    simp only [ratDen_mulDen, Int.mul_assoc]
  one_mul a := by
    refine Quotient.inductionOn a (fun p => Quotient.sound ?_)
    change ratRel _ _
    dsimp [ratRel, ratMulRaw]
    rw [ratDen_mulDen]
    dsimp [ratDen]
    rw [Int.one_mul, Int.one_mul]
  mul_comm a b := by
    refine Quotient.inductionOn₂ a b (fun p q => Quotient.sound ?_)
    change ratRel _ _
    dsimp [ratRel, ratMulRaw]
    rw [ratDen_mulDen, ratDen_mulDen, Int.mul_comm p.1 q.1, Int.mul_comm (ratDen q.2)]
  left_distrib a b c := by
    refine Quotient.inductionOn₃ a b c (fun p q r => Quotient.sound ?_)
    change ratRel _ _
    dsimp [ratRel, ratMulRaw, ratAddRaw]
    rw [ratDen_mulDen, ratDen_mulDen, ratDen_mulDen, ratDen_mulDen, ratDen_mulDen,
        Int.mul_add, Int.add_mul, Int.add_mul]
    have h1 : p.1 * (q.1 * ratDen r.2) * (ratDen p.2 * ratDen q.2 * (ratDen p.2 * ratDen r.2)) =
        p.1 * q.1 * (ratDen p.2 * ratDen r.2) * (ratDen p.2 * (ratDen q.2 * ratDen r.2)) := by
      have ha : p.1 * (q.1 * ratDen r.2) = p.1 * q.1 * ratDen r.2 := (Int.mul_assoc _ _ _).symm
      rw [ha, Int.mul_assoc (p.1 * q.1), Int.mul_assoc (p.1 * q.1)]
      congr 1
      calc ratDen r.2 * (ratDen p.2 * ratDen q.2 * (ratDen p.2 * ratDen r.2))
          = ratDen p.2 * ratDen q.2 * (ratDen p.2 * ratDen r.2) * ratDen r.2 :=
              Int.mul_comm _ _
        _ = ratDen p.2 * ratDen r.2 * (ratDen p.2 * ratDen q.2) * ratDen r.2 := by
              rw [Int.mul_comm (ratDen p.2 * ratDen q.2)]
        _ = ratDen p.2 * ratDen r.2 * (ratDen p.2 * ratDen q.2 * ratDen r.2) :=
              Int.mul_assoc _ _ _
        _ = ratDen p.2 * ratDen r.2 * (ratDen p.2 * (ratDen q.2 * ratDen r.2)) := by
              rw [Int.mul_assoc (ratDen p.2) (ratDen q.2) (ratDen r.2)]
    have h2 : p.1 * (r.1 * ratDen q.2) * (ratDen p.2 * ratDen q.2 * (ratDen p.2 * ratDen r.2)) =
        p.1 * r.1 * (ratDen p.2 * ratDen q.2) * (ratDen p.2 * (ratDen q.2 * ratDen r.2)) := by
      have ha : p.1 * (r.1 * ratDen q.2) = p.1 * r.1 * ratDen q.2 := (Int.mul_assoc _ _ _).symm
      rw [ha, Int.mul_assoc (p.1 * r.1), Int.mul_assoc (p.1 * r.1)]
      congr 1
      calc ratDen q.2 * (ratDen p.2 * ratDen q.2 * (ratDen p.2 * ratDen r.2))
          = ratDen p.2 * ratDen q.2 * (ratDen p.2 * ratDen r.2) * ratDen q.2 :=
              Int.mul_comm _ _
        _ = ratDen p.2 * ratDen q.2 * (ratDen p.2 * ratDen r.2 * ratDen q.2) :=
              Int.mul_assoc _ _ _
        _ = ratDen p.2 * ratDen q.2 * (ratDen p.2 * (ratDen q.2 * ratDen r.2)) := by
              rw [Int.mul_assoc (ratDen p.2) (ratDen r.2) (ratDen q.2), Int.mul_comm (ratDen r.2) (ratDen q.2)]
    rw [h1, h2]
  mul_inv_cancel a ha := by
    refine Quotient.inductionOn a (fun p hp => Quotient.sound ?_) ha
    have hp0 : p.1 ≠ 0 := by
      intro h0
      apply hp
      apply Quotient.sound
      change ratRel _ _
      dsimp [ratRel]
      rw [h0, Int.zero_mul, Int.zero_mul]
    change ratRel _ _
    dsimp [ratRel, ratMulRaw, ratInvRaw]
    by_cases hpos : 0 < p.1
    · rw [if_pos hpos, ratDen_mulDen]
      dsimp [ratDen]
      have htn : ((Int.toNat p.1 - 1 : Nat) : Int) + 1 = p.1 := by omega
      rw [htn, Int.mul_one, Int.one_mul, Int.mul_comm]
    · have hneg : p.1 < 0 := by omega
      rw [if_neg hpos, if_pos hneg, ratDen_mulDen]
      dsimp [ratDen]
      have htn : ((Int.toNat (-p.1) - 1 : Nat) : Int) + 1 = -p.1 := by omega
      rw [htn, Int.mul_neg, Int.mul_neg, Int.mul_one, Int.one_mul, Int.mul_comm]
  le_refl a := Quotient.inductionOn a (fun _ => Int.le_refl _)
  le_trans a b c := by
    refine Quotient.inductionOn₃ a b c (fun p q r h1 h2 => ?_)
    change ratLeRaw p q at h1
    change ratLeRaw q r at h2
    change ratLeRaw p r
    dsimp [ratLeRaw] at h1 h2 ⊢
    apply int_le_of_mul_le_mul_right (ratDen_pos q.2)
    have hm1 : p.1 * ratDen r.2 * ratDen q.2 ≤ q.1 * ratDen p.2 * ratDen r.2 := by
      have hmul : (p.1 * ratDen q.2) * ratDen r.2 ≤ (q.1 * ratDen p.2) * ratDen r.2 := by
        have hd := Int.mul_nonneg (show 0 ≤ q.1 * ratDen p.2 - p.1 * ratDen q.2 by omega)
          (Int.le_of_lt (ratDen_pos r.2))
        rw [Int.sub_mul] at hd; omega
      have hcomm : p.1 * ratDen r.2 * ratDen q.2 = p.1 * ratDen q.2 * ratDen r.2 := by
        rw [Int.mul_assoc, Int.mul_comm (ratDen r.2), ← Int.mul_assoc]
      rw [hcomm]; exact hmul
    have hm2 : q.1 * ratDen p.2 * ratDen r.2 ≤ r.1 * ratDen p.2 * ratDen q.2 := by
      have hmul : (q.1 * ratDen r.2) * ratDen p.2 ≤ (r.1 * ratDen q.2) * ratDen p.2 := by
        have hd := Int.mul_nonneg (show 0 ≤ r.1 * ratDen q.2 - q.1 * ratDen r.2 by omega)
          (Int.le_of_lt (ratDen_pos p.2))
        rw [Int.sub_mul] at hd; omega
      have hcomm1 : q.1 * ratDen p.2 * ratDen r.2 = q.1 * ratDen r.2 * ratDen p.2 := by
        rw [Int.mul_assoc, Int.mul_comm (ratDen p.2), ← Int.mul_assoc]
      have hcomm2 : r.1 * ratDen p.2 * ratDen q.2 = r.1 * ratDen q.2 * ratDen p.2 := by
        rw [Int.mul_assoc, Int.mul_comm (ratDen p.2), ← Int.mul_assoc]
      rw [hcomm1, hcomm2]; exact hmul
    exact Int.le_trans hm1 hm2
  le_antisymm a b := by
    refine Quotient.inductionOn₂ a b (fun p q h1 h2 => Quotient.sound ?_)
    change ratLeRaw p q at h1
    change ratLeRaw q p at h2
    change ratRel p q
    dsimp [ratRel, ratLeRaw] at h1 h2 ⊢
    omega
  le_total a b := by
    refine Quotient.inductionOn₂ a b (fun p q => ?_)
    change ratLeRaw p q ∨ ratLeRaw q p
    dsimp [ratLeRaw]
    omega
  add_le_add_left a b c := by
    refine Quotient.inductionOn₃ a b c (fun p q r h => ?_)
    change ratLeRaw p q at h
    change ratLeRaw (ratAddRaw r p) (ratAddRaw r q)
    dsimp [ratLeRaw, ratAddRaw] at h ⊢
    rw [ratDen_mulDen, ratDen_mulDen, Int.add_mul, Int.add_mul]
    have h1 : r.1 * ratDen p.2 * (ratDen r.2 * ratDen q.2) =
        r.1 * ratDen q.2 * (ratDen r.2 * ratDen p.2) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (ratDen p.2), Int.mul_comm (ratDen p.2) (ratDen r.2),
          Int.mul_assoc (ratDen r.2), Int.mul_comm (ratDen p.2) (ratDen q.2),
          ← Int.mul_assoc (ratDen r.2), Int.mul_comm (ratDen r.2) (ratDen q.2),
          Int.mul_assoc (ratDen q.2), ← Int.mul_assoc]
    have h2 : p.1 * ratDen r.2 * (ratDen r.2 * ratDen q.2) ≤
        q.1 * ratDen r.2 * (ratDen r.2 * ratDen p.2) := by
      have hpos : 0 ≤ ratDen r.2 * ratDen r.2 :=
        Int.le_of_lt (Int.mul_pos (ratDen_pos r.2) (ratDen_pos r.2))
      have hd := Int.mul_nonneg (show 0 ≤ q.1 * ratDen p.2 - p.1 * ratDen q.2 by omega) hpos
      rw [Int.sub_mul] at hd
      have hl : p.1 * ratDen r.2 * (ratDen r.2 * ratDen q.2) =
          p.1 * ratDen q.2 * (ratDen r.2 * ratDen r.2) := by
        rw [Int.mul_assoc, Int.mul_comm (ratDen r.2) (ratDen q.2),
            ← Int.mul_assoc (ratDen r.2), Int.mul_comm (ratDen r.2) (ratDen q.2),
            Int.mul_assoc (ratDen q.2), ← Int.mul_assoc]
      have hr : q.1 * ratDen r.2 * (ratDen r.2 * ratDen p.2) =
          q.1 * ratDen p.2 * (ratDen r.2 * ratDen r.2) := by
        rw [Int.mul_assoc, Int.mul_comm (ratDen r.2) (ratDen p.2),
            ← Int.mul_assoc (ratDen r.2), Int.mul_comm (ratDen r.2) (ratDen p.2),
            Int.mul_assoc (ratDen p.2), ← Int.mul_assoc]
      rw [hl, hr]; omega
    omega
  mul_nonneg a b := by
    refine Quotient.inductionOn₂ a b (fun p q hp hq => ?_)
    change ratLeRaw (0, 0) p at hp
    change ratLeRaw (0, 0) q at hq
    change ratLeRaw (0, 0) (ratMulRaw p q)
    dsimp [ratLeRaw, ratMulRaw, ratDen] at hp hq ⊢
    rw [Int.zero_mul, Int.mul_one] at *
    have hmul := Int.mul_nonneg hp hq
    omega

private theorem part7_nonempty_orderedField : Nonempty OrderedField :=
  ⟨ratOrderedField⟩

/-! ### 11. Main Theorem Assembly -/

private theorem main_proof :
    (∀ (K : OrderedField) (V D₁ D₂ : TVS K)
       (h₁ : D₁.V = ContDual V) (h₂ : D₂.V = ContDual D₁),
       (h₁ ▸ D₁.top = compactOpenTop V) →
       (h₂ ▸ D₂.top = compactOpenTop D₁) →
       ∀ (ev : V.V → D₂.V),
         (∀ x (φ : ContDual V), (cast h₂ (ev x)).fn (cast h₁.symm φ) = φ.fn x) →
         (Continuous V.top D₂.top ev ↔
           ∀ (C : ContDual V → Prop), IsCompact (compactOpenTop V) C → IsEquicontinuous V C)) ∧
    (∀ (K : OrderedField) (V : TVS K) (E : ContDual V → Prop),
       IsEquicontinuous V E →
       subspaceTop (compactOpenTop V) E = subspaceTop (weakStarTop V) E) ∧
    (∀ (K : OrderedField) (V₁ V₂ : TVS K),
       IsCompactOpenReflexive V₁ → IsCompactOpenReflexive V₂ →
       IsCompactOpenReflexive (prodTVS V₁ V₂)) ∧
    (∀ (K : OrderedField) (V D₁ : TVS K),
       IsDualTVS V D₁ → IsCompactOpenReflexive V → IsCompactOpenReflexive D₁) ∧
    (∀ (K : OrderedField),
       ∃ S : TVS K, S.V = K.R ∧ (∀ h : S.V = K.R, h ▸ S.top = fieldTop K) ∧
         ∀ n : Nat, IsCompactOpenReflexive (powTVS S n)) ∧
    (∀ (K : OrderedField),
       ∃ V : TVS K, IsHausdorff V.top ∧ DualSeparatesPoints V ∧ ¬ IsCompactOpenReflexive V) ∧
    Nonempty OrderedField :=
  ⟨part1_eval_cont_iff_compact_equicont,
   part2_equicont_top_eq,
   part3_prod_reflexive,
   part4_dual_reflexive,
   part5_fin_dim_reflexive,
   part6_non_reflexive_hausdorff,
   part7_nonempty_orderedField⟩

end OMA.P_mo_426513

theorem OMA.solution : type_of% @OMA.S_mo_426513.main :=
  OMA.P_mo_426513.main_proof
