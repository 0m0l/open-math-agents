import OMAStatements.S_mo_406598

/-!
# Proof of mo-406598: Minimum Degree of Algebraic Hypersurfaces with Coxeter Symmetry Groups
-/

open OMA.S_mo_406598

/-! ### Section 1: Ordered Field Arithmetic -/

private theorem k_add_zero (K : OrderedFieldK) (a : K.Carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem k_add_right_neg (K : OrderedFieldK) (a : K.Carrier) : K.add a (K.neg a) = K.zero := by
  rw [K.add_comm, K.add_left_neg]

private theorem k_mul_one (K : OrderedFieldK) (a : K.Carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem k_right_distrib (K : OrderedFieldK) (a b c : K.Carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private theorem k_add_left_cancel (K : OrderedFieldK) {a b c : K.Carrier}
    (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, K.add_left_neg, K.zero_add, K.zero_add] at h1
  exact h1

private theorem k_add_right_cancel (K : OrderedFieldK) {a b c : K.Carrier}
    (h : K.add a c = K.add b c) : a = b := by
  rw [K.add_comm a c, K.add_comm b c] at h
  exact k_add_left_cancel K h

private theorem k_mul_zero (K : OrderedFieldK) (a : K.Carrier) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.left_distrib, K.zero_add, k_add_zero]
  exact k_add_left_cancel K h

private theorem k_zero_mul (K : OrderedFieldK) (a : K.Carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, k_mul_zero]

private theorem k_neg_eq_of_add_eq_zero (K : OrderedFieldK) {a b : K.Carrier}
    (h : K.add a b = K.zero) : b = K.neg a := by
  apply k_add_left_cancel K (a := a)
  rw [h, k_add_right_neg]

private theorem k_neg_zero (K : OrderedFieldK) : K.neg K.zero = K.zero :=
  (k_neg_eq_of_add_eq_zero K (K.zero_add K.zero)).symm

private theorem k_neg_neg (K : OrderedFieldK) (a : K.Carrier) : K.neg (K.neg a) = a :=
  (k_neg_eq_of_add_eq_zero K (K.add_left_neg a)).symm

private theorem k_neg_add (K : OrderedFieldK) (a b : K.Carrier) :
    K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  symm
  apply k_neg_eq_of_add_eq_zero K
  rw [K.add_assoc, ← K.add_assoc b (K.neg a) (K.neg b), K.add_comm b (K.neg a),
      K.add_assoc (K.neg a) b (K.neg b), k_add_right_neg, k_add_zero, k_add_right_neg]

private theorem k_mul_neg (K : OrderedFieldK) (a b : K.Carrier) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  apply k_neg_eq_of_add_eq_zero K
  rw [← K.left_distrib, k_add_right_neg, k_mul_zero]

private theorem k_neg_mul (K : OrderedFieldK) (a b : K.Carrier) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, k_mul_neg, K.mul_comm]

private theorem k_neg_mul_neg (K : OrderedFieldK) (a b : K.Carrier) :
    K.mul (K.neg a) (K.neg b) = K.mul a b := by
  rw [k_neg_mul, k_mul_neg, k_neg_neg]

private theorem k_neg_one_mul (K : OrderedFieldK) (a : K.Carrier) :
    K.mul (K.neg K.one) a = K.neg a := by
  rw [k_neg_mul, K.one_mul]

private theorem k_inv_mul_cancel (K : OrderedFieldK) {a : K.Carrier} (ha : a ≠ K.zero) :
    K.mul (K.inv a) a = K.one := by
  rw [K.mul_comm, K.mul_inv_cancel a ha]

private theorem k_mul_eq_zero (K : OrderedFieldK) {a b : K.Carrier}
    (h : K.mul a b = K.zero) : a = K.zero ∨ b = K.zero := by
  by_cases ha : a = K.zero
  · exact Or.inl ha
  · right
    have h1 := congrArg (K.mul (K.inv a)) h
    rw [← K.mul_assoc, k_inv_mul_cancel K ha, K.one_mul, k_mul_zero] at h1
    exact h1

private theorem k_mul_left_cancel (K : OrderedFieldK) {a b c : K.Carrier}
    (ha : a ≠ K.zero) (h : K.mul a b = K.mul a c) : b = c := by
  have h1 := congrArg (K.mul (K.inv a)) h
  rw [← K.mul_assoc, ← K.mul_assoc, k_inv_mul_cancel K ha, K.one_mul, K.one_mul] at h1
  exact h1

private theorem k_add_le_add_right (K : OrderedFieldK) {a b : K.Carrier} (c : K.Carrier)
    (h : K.le a b) : K.le (K.add a c) (K.add b c) := by
  rw [K.add_comm a c, K.add_comm b c]
  exact K.add_le_add_left a b c h

private theorem k_add_le_add (K : OrderedFieldK) {a b c d : K.Carrier}
    (h1 : K.le a b) (h2 : K.le c d) : K.le (K.add a c) (K.add b d) :=
  K.le_trans _ _ _ (k_add_le_add_right K c h1) (K.add_le_add_left c d b h2)

private theorem k_neg_le_neg (K : OrderedFieldK) {a b : K.Carrier} (h : K.le a b) :
    K.le (K.neg b) (K.neg a) := by
  have h1 := K.add_le_add_left a b (K.add (K.neg a) (K.neg b)) h
  have hl : K.add (K.add (K.neg a) (K.neg b)) a = K.neg b := by
    rw [K.add_comm (K.neg a) (K.neg b), K.add_assoc, K.add_left_neg, k_add_zero]
  have hr : K.add (K.add (K.neg a) (K.neg b)) b = K.neg a := by
    rw [K.add_assoc, K.add_left_neg, k_add_zero]
  rw [hl, hr] at h1
  exact h1

private theorem k_zero_le_neg (K : OrderedFieldK) {a : K.Carrier} (h : K.le a K.zero) :
    K.le K.zero (K.neg a) := by
  have := k_neg_le_neg K h
  rwa [k_neg_zero] at this

private theorem k_zero_le_mul_self (K : OrderedFieldK) (a : K.Carrier) :
    K.le K.zero (K.mul a a) := by
  cases K.le_total K.zero a with
  | inl h => exact K.mul_nonneg a a h h
  | inr h =>
    have hn := k_zero_le_neg K h
    have hm := K.mul_nonneg (K.neg a) (K.neg a) hn hn
    rwa [k_neg_mul_neg] at hm

private theorem k_zero_le_one (K : OrderedFieldK) : K.le K.zero K.one := by
  have := k_zero_le_mul_self K K.one
  rwa [K.one_mul] at this

private theorem k_add_nonneg_eq_zero (K : OrderedFieldK) {a b : K.Carrier}
    (ha : K.le K.zero a) (hb : K.le K.zero b) (hab : K.add a b = K.zero) :
    a = K.zero ∧ b = K.zero := by
  have ha0 : K.le a K.zero := by
    have h1 := K.add_le_add_left K.zero b a hb
    rw [k_add_zero, hab] at h1
    exact h1
  have hae : a = K.zero := K.le_antisymm a K.zero ha0 ha
  rw [hae, K.zero_add] at hab
  exact ⟨hae, hab⟩

private theorem k_sum_sq_eq_zero (K : OrderedFieldK) {a b : K.Carrier}
    (h : K.add (K.mul a a) (K.mul b b) = K.zero) : a = K.zero ∧ b = K.zero := by
  rcases k_add_nonneg_eq_zero K (k_zero_le_mul_self K a) (k_zero_le_mul_self K b) h with ⟨ha, hb⟩
  exact ⟨(k_mul_eq_zero K ha).elim id id, (k_mul_eq_zero K hb).elim id id⟩

private def kNatCast (K : OrderedFieldK) : Nat → K.Carrier
  | 0 => K.zero
  | m + 1 => K.add (kNatCast K m) K.one

private theorem k_natCast_pos (K : OrderedFieldK) (m : Nat) (hm : 0 < m) :
    K.le K.zero (kNatCast K m) ∧ kNatCast K m ≠ K.zero := by
  cases m with
  | zero => omega
  | succ m =>
    clear hm
    induction m with
    | zero =>
      dsimp only [kNatCast]
      rw [K.zero_add]
      exact ⟨k_zero_le_one K, K.one_ne_zero⟩
    | succ m ih =>
      dsimp only [kNatCast] at ih ⊢
      have hle : K.le K.zero (K.add (K.add (kNatCast K m) K.one) K.one) := by
        have := k_add_le_add K ih.1 (k_zero_le_one K)
        rwa [K.zero_add] at this
      refine ⟨hle, fun hz => ?_⟩
      have h := k_add_nonneg_eq_zero K ih.1 (k_zero_le_one K) hz
      exact K.one_ne_zero h.2

private theorem k_two_ne_zero (K : OrderedFieldK) : K.add K.one K.one ≠ K.zero := by
  have h := (k_natCast_pos K 2 (by omega)).2
  dsimp only [kNatCast] at h
  rwa [K.zero_add] at h

private theorem k_neg_one_ne_one (K : OrderedFieldK) : K.neg K.one ≠ K.one := by
  intro h
  have h1 := congrArg (K.add K.one) h
  rw [k_add_right_neg] at h1
  exact k_two_ne_zero K h1.symm

private theorem k_le_one_of_sq_le_one (K : OrderedFieldK) {a : K.Carrier}
    (h : K.le (K.mul a a) K.one) : K.le a K.one := by
  cases K.le_total a K.one with
  | inl hle => exact hle
  | inr hge =>
    have h0a : K.le K.zero a := K.le_trans _ _ _ (k_zero_le_one K) hge
    have h1 : K.le (K.mul K.one a) (K.mul a a) := by
      have hdiff : K.le K.zero (K.add a (K.neg K.one)) := by
        have := k_add_le_add_right K (K.neg K.one) hge
        rwa [k_add_right_neg] at this
      have hmul := K.mul_nonneg _ _ hdiff h0a
      rw [k_right_distrib, k_neg_mul, K.one_mul] at hmul
      have := k_add_le_add_right K a hmul
      rw [K.zero_add, K.add_assoc, K.add_left_neg, k_add_zero] at this
      rwa [K.one_mul]
    rw [K.one_mul] at h1
    exact K.le_trans _ _ _ h1 h

private theorem k_sq_eq_one_iff (K : OrderedFieldK) (a : K.Carrier) :
    K.mul a a = K.one ↔ a = K.one ∨ a = K.neg K.one := by
  constructor
  · intro h
    have hprod : K.mul (K.add a (K.neg K.one)) (K.add a K.one) = K.zero := by
      rw [K.left_distrib, k_right_distrib, k_right_distrib, k_neg_one_mul, k_mul_one,
          k_neg_mul, K.one_mul, K.add_assoc, ← K.add_assoc (K.neg a) a, K.add_left_neg,
          K.zero_add, h, k_add_right_neg]
    cases k_mul_eq_zero K hprod with
    | inl h1 =>
      left
      have h2 := congrArg (fun x => K.add x K.one) h1
      rw [K.add_assoc, K.add_left_neg, k_add_zero, K.zero_add] at h2
      exact h2
    | inr h2 =>
      right
      exact (k_neg_eq_of_add_eq_zero K (by rw [K.add_comm]; exact h2))
  · rintro (rfl | rfl)
    · exact K.one_mul K.one
    · rw [k_neg_mul_neg, K.one_mul]

private theorem k_fPow_add (K : OrderedFieldK) (a : K.Carrier) (m n : Nat) :
    fPow K a (m + n) = K.mul (fPow K a m) (fPow K a n) := by
  induction m with
  | zero => simp only [Nat.zero_add, fPow, K.one_mul]
  | succ m ih => simp only [Nat.succ_add, fPow, ih, K.mul_assoc]

private theorem k_fPow_mul (K : OrderedFieldK) (a b : K.Carrier) (m : Nat) :
    fPow K (K.mul a b) m = K.mul (fPow K a m) (fPow K b m) := by
  induction m with
  | zero => simp only [fPow, K.one_mul]
  | succ m ih =>
    simp only [fPow, ih]
    rw [K.mul_assoc a b, ← K.mul_assoc b (fPow K a m), K.mul_comm b (fPow K a m),
        K.mul_assoc (fPow K a m) b, ← K.mul_assoc]

private theorem k_fPow_one (K : OrderedFieldK) (m : Nat) : fPow K K.one m = K.one := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [fPow, K.one_mul, ih]

private theorem k_fPow_neg_one_even (K : OrderedFieldK) (m : Nat) (hm : m % 2 = 0) :
    fPow K (K.neg K.one) m = K.one := by
  have h2 : ∀ k : Nat, fPow K (K.neg K.one) (2 * k) = K.one := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have : 2 * (k + 1) = (2 * k) + 2 := by omega
      rw [this, k_fPow_add, ih, K.one_mul]
      simp only [fPow, k_mul_one, k_neg_mul_neg, K.one_mul]
  have : m = 2 * (m / 2) := by omega
  rw [this]; exact h2 (m / 2)

private theorem k_fPow_neg_one_odd (K : OrderedFieldK) (m : Nat) (hm : m % 2 = 1) :
    fPow K (K.neg K.one) m = K.neg K.one := by
  have : m = (m - 1) + 1 := by omega
  rw [this, k_fPow_add, k_fPow_neg_one_even K (m - 1) (by omega), K.one_mul]
  simp only [fPow, k_mul_one]

private theorem k_fPow_zero_pos (K : OrderedFieldK) (m : Nat) (hm : 0 < m) :
    fPow K K.zero m = K.zero := by
  cases m with
  | zero => omega
  | succ m => simp only [fPow, k_zero_mul]

private theorem k_fSum_map_congr {α : Type} (K : OrderedFieldK) (l : List α)
    (f g : α → K.Carrier) (h : ∀ x ∈ l, f x = g x) :
    fSum K (l.map f) = fSum K (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, fSum, h x List.mem_cons_self]
    rw [ih fun y hy => h y (List.mem_cons_of_mem x hy)]

private theorem k_fSum_map_zero {α : Type} (K : OrderedFieldK) (l : List α)
    (f : α → K.Carrier) (h : ∀ x ∈ l, f x = K.zero) :
    fSum K (l.map f) = K.zero := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, fSum, h x List.mem_cons_self, K.zero_add]
    exact ih fun y hy => h y (List.mem_cons_of_mem x hy)

private theorem k_fSum_map_add {α : Type} (K : OrderedFieldK) (l : List α)
    (f g : α → K.Carrier) :
    fSum K (l.map fun x => K.add (f x) (g x)) =
      K.add (fSum K (l.map f)) (fSum K (l.map g)) := by
  induction l with
  | nil => simp only [List.map_nil, fSum, K.zero_add]
  | cons x xs ih =>
    simp only [List.map_cons, fSum, ih]
    rw [K.add_assoc, ← K.add_assoc (g x), K.add_comm (g x) (fSum K (xs.map f)),
        K.add_assoc (fSum K (xs.map f)), ← K.add_assoc]

private theorem k_fSum_map_neg {α : Type} (K : OrderedFieldK) (l : List α)
    (f : α → K.Carrier) :
    fSum K (l.map fun x => K.neg (f x)) = K.neg (fSum K (l.map f)) := by
  induction l with
  | nil => simp only [List.map_nil, fSum, k_neg_zero]
  | cons x xs ih => simp only [List.map_cons, fSum, ih, k_neg_add]

private theorem k_fSum_map_mul_left {α : Type} (K : OrderedFieldK) (l : List α)
    (c : K.Carrier) (f : α → K.Carrier) :
    fSum K (l.map fun x => K.mul c (f x)) = K.mul c (fSum K (l.map f)) := by
  induction l with
  | nil => simp only [List.map_nil, fSum, k_mul_zero]
  | cons x xs ih => simp only [List.map_cons, fSum, ih, K.left_distrib]

private theorem k_fSum_map_mul_right {α : Type} (K : OrderedFieldK) (l : List α)
    (f : α → K.Carrier) (c : K.Carrier) :
    fSum K (l.map fun x => K.mul (f x) c) = K.mul (fSum K (l.map f)) c := by
  induction l with
  | nil => simp only [List.map_nil, fSum, k_zero_mul]
  | cons x xs ih => simp only [List.map_cons, fSum, ih, k_right_distrib]

private theorem k_fSum_swap {α β : Type} (K : OrderedFieldK)
    (la : List α) (lb : List β) (f : α → β → K.Carrier) :
    fSum K (la.map fun a => fSum K (lb.map fun b => f a b)) =
      fSum K (lb.map fun b => fSum K (la.map fun a => f a b)) := by
  induction la with
  | nil =>
    simp only [List.map_nil, fSum]
    exact (k_fSum_map_zero K lb _ fun _ _ => rfl).symm
  | cons a as ih =>
    simp only [List.map_cons, fSum, ih]
    exact (k_fSum_map_add K lb (fun b => f a b) (fun b => fSum K (as.map fun a' => f a' b))).symm

private theorem k_fSum_nonneg {α : Type} (K : OrderedFieldK) (l : List α)
    (f : α → K.Carrier) (h : ∀ x ∈ l, K.le K.zero (f x)) :
    K.le K.zero (fSum K (l.map f)) := by
  induction l with
  | nil => exact K.le_refl K.zero
  | cons x xs ih =>
    simp only [List.map_cons, fSum]
    have h1 := h x List.mem_cons_self
    have h2 := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    have := k_add_le_add K h1 h2
    rwa [K.zero_add] at this

private theorem k_fSum_nonneg_eq_zero {α : Type} (K : OrderedFieldK) (l : List α)
    (f : α → K.Carrier) (h : ∀ x ∈ l, K.le K.zero (f x))
    (hsum : fSum K (l.map f) = K.zero) : ∀ x ∈ l, f x = K.zero := by
  induction l with
  | nil => intro x hx; exact absurd hx List.not_mem_nil
  | cons x xs ih =>
    simp only [List.map_cons, fSum] at hsum
    have hx0 := h x List.mem_cons_self
    have hxs0 := k_fSum_nonneg K xs f fun y hy => h y (List.mem_cons_of_mem x hy)
    rcases k_add_nonneg_eq_zero K hx0 hxs0 hsum with ⟨hfx, hsum_xs⟩
    intro y hy
    cases List.mem_cons.mp hy with
    | inl hyx => subst hyx; exact hfx
    | inr hyxs => exact ih (fun z hz => h z (List.mem_cons_of_mem x hz)) hsum_xs y hyxs

private theorem k_fSum_le_sum {α : Type} (K : OrderedFieldK) (l : List α)
    (f g : α → K.Carrier) (h : ∀ x ∈ l, K.le (f x) (g x)) :
    K.le (fSum K (l.map f)) (fSum K (l.map g)) := by
  induction l with
  | nil => exact K.le_refl K.zero
  | cons x xs ih =>
    simp only [List.map_cons, fSum]
    exact k_add_le_add K (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem k_fSum_single {α : Type} (K : OrderedFieldK) (l : List α) (hnd : l.Nodup)
    (a : α) (ha : a ∈ l) (f : α → K.Carrier) (h0 : ∀ x ∈ l, x ≠ a → f x = K.zero) :
    fSum K (l.map f) = f a := by
  induction l with
  | nil => exact absurd ha List.not_mem_nil
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hx_not, hnd_xs⟩
    simp only [List.map_cons, fSum]
    cases List.mem_cons.mp ha with
    | inl hax =>
      subst hax
      have hrest : fSum K (xs.map f) = K.zero :=
        k_fSum_map_zero K xs f fun y hy => h0 y (List.mem_cons_of_mem a hy) (fun h => hx_not (h ▸ hy))
      rw [hrest, k_add_zero]
    | inr haxs =>
      have hxa : x ≠ a := fun h => hx_not (h ▸ haxs)
      rw [h0 x List.mem_cons_self hxa, K.zero_add]
      exact ih hnd_xs haxs fun y hy hya => h0 y (List.mem_cons_of_mem x hy) hya

private theorem k_fSum_const {α : Type} (K : OrderedFieldK) (l : List α) (c : K.Carrier) :
    fSum K (l.map fun _ => c) = K.mul (kNatCast K l.length) c := by
  induction l with
  | nil => simp only [List.map_nil, fSum, List.length_nil, kNatCast, k_zero_mul]
  | cons _ xs ih =>
    simp only [List.map_cons, fSum, ih, List.length_cons, kNatCast]
    rw [k_right_distrib, K.one_mul, K.add_comm]

private theorem k_fSum_nodup_eq {α : Type} (K : OrderedFieldK)
    (l1 l2 : List α) (hnd1 : l1.Nodup) (hnd2 : l2.Nodup)
    (f : α → K.Carrier)
    (h1 : ∀ x, f x ≠ K.zero → x ∈ l1)
    (h2 : ∀ x, f x ≠ K.zero → x ∈ l2) :
    fSum K (l1.map f) = fSum K (l2.map f) := by
  induction l1 generalizing l2 f with
  | nil =>
    simp only [List.map_nil, fSum]
    symm
    apply k_fSum_map_zero
    intro x _
    apply Classical.byContradiction; intro hne
    exact List.not_mem_nil (h1 x hne)
  | cons a as ih =>
    rcases List.nodup_cons.mp hnd1 with ⟨ha_not, hnd_as⟩
    simp only [List.map_cons, fSum]
    by_cases hfa : f a = K.zero
    · rw [hfa, K.zero_add]
      apply ih l2 hnd_as hnd2 f
      · intro x hfx
        cases List.mem_cons.mp (h1 x hfx) with
        | inl h => subst h; exact absurd hfa hfx
        | inr h => exact h
      · exact h2
    · have ha_mem2 : a ∈ l2 := h2 a hfa
      have hsplit : ∀ (m : List α), m.Nodup → a ∈ m →
          ∃ m' : List α, m'.Nodup ∧ (∀ y, y ∈ m' ↔ y ∈ m ∧ y ≠ a) ∧
            fSum K (m.map f) = K.add (f a) (fSum K (m'.map f)) := by
        intro m
        induction m with
        | nil => intro _ hm; exact absurd hm List.not_mem_nil
        | cons b bs ihm =>
          intro hndm hm
          rcases List.nodup_cons.mp hndm with ⟨hb_not, hnd_bs⟩
          cases List.mem_cons.mp hm with
          | inl hab =>
            subst hab
            refine ⟨bs, hnd_bs, ?_, rfl⟩
            intro y
            constructor
            · intro hy; exact ⟨List.mem_cons_of_mem a hy, fun hya => hb_not (hya ▸ hy)⟩
            · rintro ⟨hy, hne⟩; exact (List.mem_cons.mp hy).resolve_left hne
          | inr habs =>
            rcases ihm hnd_bs habs with ⟨m', hnd_m', hm'_iff, hsum_m'⟩
            have hba : b ≠ a := fun h => hb_not (h ▸ habs)
            refine ⟨b :: m',
              List.nodup_cons.mpr ⟨fun hbm' => hb_not ((hm'_iff b).mp hbm').1, hnd_m'⟩,
              ?_, ?_⟩
            · intro y
              constructor
              · intro hy
                cases List.mem_cons.mp hy with
                | inl h => subst h; exact ⟨List.mem_cons_self, hba⟩
                | inr h =>
                  rcases (hm'_iff y).mp h with ⟨hybs, hya⟩
                  exact ⟨List.mem_cons_of_mem b hybs, hya⟩
              · rintro ⟨hy, hya⟩
                cases List.mem_cons.mp hy with
                | inl h => subst h; exact List.mem_cons_self
                | inr h => exact List.mem_cons_of_mem b ((hm'_iff y).mpr ⟨h, hya⟩)
            · simp only [List.map_cons, fSum, hsum_m']
              rw [← K.add_assoc, K.add_comm (f b) (f a), K.add_assoc]
      rcases hsplit l2 hnd2 ha_mem2 with ⟨l2', hnd2', hl2'_iff, hsum2⟩
      rw [hsum2]
      apply congrArg (K.add (f a))
      classical
      have heq1 : fSum K (as.map f) = fSum K (as.map fun x => if x = a then K.zero else f x) :=
        k_fSum_map_congr K as _ _ fun x hx => (if_neg fun h => ha_not (by rw [← h]; exact hx)).symm
      have heq2 : fSum K (l2'.map f) = fSum K (l2'.map fun x => if x = a then K.zero else f x) :=
        k_fSum_map_congr K l2' _ _ fun x hx => (if_neg ((hl2'_iff x).mp hx).2).symm
      rw [heq1, heq2]
      apply ih l2' hnd_as hnd2' _
      · intro x hfx
        by_cases hxa : x = a
        · rw [if_pos hxa] at hfx; exact absurd rfl hfx
        · rw [if_neg hxa] at hfx
          exact (List.mem_cons.mp (h1 x hfx)).resolve_left hxa
      · intro x hfx
        by_cases hxa : x = a
        · rw [if_pos hxa] at hfx; exact absurd rfl hfx
        · rw [if_neg hxa] at hfx
          exact (hl2'_iff x).mpr ⟨h2 x hfx, hxa⟩

private theorem k_fSum_perm_fin {n : Nat} (K : OrderedFieldK)
    (σ : Fin n → Fin n) (σ_inv : Fin n → Fin n)
    (hL : ∀ i, σ_inv (σ i) = i) (hR : ∀ i, σ (σ_inv i) = i)
    (f : Fin n → K.Carrier) :
    fSum K ((List.finRange n).map fun i => f (σ i)) =
      fSum K ((List.finRange n).map f) := by
  have hmap : fSum K ((List.finRange n).map fun i => f (σ i)) =
      fSum K (((List.finRange n).map σ).map f) := by
    rw [List.map_map]; rfl
  rw [hmap]
  have hnd : ((List.finRange n).map σ).Nodup := by
    have hinj : ∀ a b : Fin n, σ a = σ b → a = b := fun a b h => by
      have := congrArg σ_inv h; rwa [hL, hL] at this
    have hgen : ∀ l : List (Fin n), l.Nodup → (l.map σ).Nodup := by
      intro l
      induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a as ih =>
        intro hnd
        rcases List.nodup_cons.mp hnd with ⟨ha, has⟩
        refine List.nodup_cons.mpr ⟨?_, ih has⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨b, hb, hba⟩
        exact ha ((hinj b a hba) ▸ hb)
    exact hgen (List.finRange n) (List.nodup_finRange n)
  exact k_fSum_nodup_eq K ((List.finRange n).map σ) (List.finRange n) hnd (List.nodup_finRange n) f
    (fun x _ => List.mem_map.mpr ⟨σ_inv x, List.mem_finRange _, hR x⟩)
    (fun x _ => List.mem_finRange x)

private theorem k_fProd_map_congr {α : Type} (K : OrderedFieldK) (l : List α)
    (f g : α → K.Carrier) (h : ∀ x ∈ l, f x = g x) :
    fProd K (l.map f) = fProd K (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, fProd, h x List.mem_cons_self]
    rw [ih fun y hy => h y (List.mem_cons_of_mem x hy)]

private theorem k_fProd_map_one {α : Type} (K : OrderedFieldK) (l : List α)
    (f : α → K.Carrier) (h : ∀ x ∈ l, f x = K.one) :
    fProd K (l.map f) = K.one := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, fProd, h x List.mem_cons_self, K.one_mul]
    exact ih fun y hy => h y (List.mem_cons_of_mem x hy)

private theorem k_fProd_map_mul {α : Type} (K : OrderedFieldK) (l : List α)
    (f g : α → K.Carrier) :
    fProd K (l.map fun x => K.mul (f x) (g x)) =
      K.mul (fProd K (l.map f)) (fProd K (l.map g)) := by
  induction l with
  | nil => simp only [List.map_nil, fProd, K.one_mul]
  | cons x xs ih =>
    simp only [List.map_cons, fProd, ih]
    rw [K.mul_assoc, ← K.mul_assoc (g x), K.mul_comm (g x) (fProd K (xs.map f)),
        K.mul_assoc (fProd K (xs.map f)), ← K.mul_assoc]

private theorem k_fProd_eq_zero_iff {α : Type} (K : OrderedFieldK) (l : List α)
    (f : α → K.Carrier) :
    fProd K (l.map f) = K.zero ↔ ∃ x ∈ l, f x = K.zero := by
  induction l with
  | nil =>
    simp only [List.map_nil, fProd]
    exact ⟨fun h => absurd h K.one_ne_zero, fun ⟨_, h, _⟩ => absurd h List.not_mem_nil⟩
  | cons x xs ih =>
    simp only [List.map_cons, fProd]
    constructor
    · intro h
      cases k_mul_eq_zero K h with
      | inl hx => exact ⟨x, List.mem_cons_self, hx⟩
      | inr hxs =>
        rcases ih.mp hxs with ⟨y, hy, hfy⟩
        exact ⟨y, List.mem_cons_of_mem x hy, hfy⟩
    · rintro ⟨y, hy, hfy⟩
      cases List.mem_cons.mp hy with
      | inl h => subst h; rw [hfy, k_zero_mul]
      | inr h => rw [ih.mpr ⟨y, h, hfy⟩, k_mul_zero]

private theorem k_fProd_single {α : Type} (K : OrderedFieldK) (l : List α) (hnd : l.Nodup)
    (a : α) (ha : a ∈ l) (f : α → K.Carrier) (h1 : ∀ x ∈ l, x ≠ a → f x = K.one) :
    fProd K (l.map f) = f a := by
  induction l with
  | nil => exact absurd ha List.not_mem_nil
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hx_not, hnd_xs⟩
    simp only [List.map_cons, fProd]
    cases List.mem_cons.mp ha with
    | inl hax =>
      subst hax
      have hrest : fProd K (xs.map f) = K.one :=
        k_fProd_map_one K xs f fun y hy => h1 y (List.mem_cons_of_mem a hy) (fun h => hx_not (h ▸ hy))
      rw [hrest, k_mul_one]
    | inr haxs =>
      have hxa : x ≠ a := fun h => hx_not (h ▸ haxs)
      rw [h1 x List.mem_cons_self hxa, K.one_mul]
      exact ih hnd_xs haxs fun y hy hya => h1 y (List.mem_cons_of_mem x hy) hya

private theorem k_fProd_perm_fin {n : Nat} (K : OrderedFieldK)
    (σ : Fin n → Fin n) (σ_inv : Fin n → Fin n)
    (hL : ∀ i, σ_inv (σ i) = i) (hR : ∀ i, σ (σ_inv i) = i)
    (f : Fin n → K.Carrier) :
    fProd K ((List.finRange n).map fun i => f (σ i)) =
      fProd K ((List.finRange n).map f) := by
  have hgen : ∀ (l1 l2 : List (Fin n)), l1.Nodup → l2.Nodup →
      (∀ x, x ∈ l1 ↔ x ∈ l2) → fProd K (l1.map f) = fProd K (l2.map f) := by
    intro l1
    induction l1 with
    | nil =>
      intro l2 _ _ hiff
      cases l2 with
      | nil => rfl
      | cons b bs => exact absurd ((hiff b).mpr List.mem_cons_self) List.not_mem_nil
    | cons a as ih =>
      intro l2 hnd1 hnd2 hiff
      rcases List.nodup_cons.mp hnd1 with ⟨ha_not, hnd_as⟩
      have ha2 : a ∈ l2 := (hiff a).mp List.mem_cons_self
      have hsplit : ∀ m : List (Fin n), m.Nodup → a ∈ m →
          ∃ m' : List (Fin n), m'.Nodup ∧ (∀ y, y ∈ m' ↔ y ∈ m ∧ y ≠ a) ∧
            fProd K (m.map f) = K.mul (f a) (fProd K (m'.map f)) := by
        intro m
        induction m with
        | nil => intro _ hm; exact absurd hm List.not_mem_nil
        | cons b bs ihm =>
          intro hndm hm
          rcases List.nodup_cons.mp hndm with ⟨hb_not, hnd_bs⟩
          cases List.mem_cons.mp hm with
          | inl hab =>
            subst hab
            refine ⟨bs, hnd_bs, fun y => ⟨fun hy => ⟨List.mem_cons_of_mem a hy, fun h => hb_not (h ▸ hy)⟩,
              fun ⟨hy, hne⟩ => (List.mem_cons.mp hy).resolve_left hne⟩, rfl⟩
          | inr habs =>
            rcases ihm hnd_bs habs with ⟨m', hnd_m', hm'_iff, hprod_m'⟩
            have hba : b ≠ a := fun h => hb_not (h ▸ habs)
            refine ⟨b :: m', List.nodup_cons.mpr ⟨fun hbm' => hb_not ((hm'_iff b).mp hbm').1, hnd_m'⟩,
              fun y => ?_, ?_⟩
            · constructor
              · intro hy
                cases List.mem_cons.mp hy with
                | inl h => subst h; exact ⟨List.mem_cons_self, hba⟩
                | inr h =>
                  rcases (hm'_iff y).mp h with ⟨hybs, hya⟩
                  exact ⟨List.mem_cons_of_mem b hybs, hya⟩
              · rintro ⟨hy, hya⟩
                cases List.mem_cons.mp hy with
                | inl h => subst h; exact List.mem_cons_self
                | inr h => exact List.mem_cons_of_mem b ((hm'_iff y).mpr ⟨h, hya⟩)
            · simp only [List.map_cons, fProd, hprod_m']
              rw [← K.mul_assoc, K.mul_comm (f b) (f a), K.mul_assoc]
      rcases hsplit l2 hnd2 ha2 with ⟨l2', hnd2', hl2'_iff, hprod2⟩
      simp only [List.map_cons, fProd]
      rw [hprod2]
      apply congrArg (K.mul (f a))
      apply ih l2' hnd_as hnd2'
      intro y
      rw [hl2'_iff, ← hiff y]
      constructor
      · intro hy; exact ⟨List.mem_cons_of_mem a hy, fun h => ha_not (h ▸ hy)⟩
      · rintro ⟨hy, hne⟩; exact (List.mem_cons.mp hy).resolve_left hne
  have hmap : fProd K ((List.finRange n).map fun i => f (σ i)) =
      fProd K (((List.finRange n).map σ).map f) := by rw [List.map_map]; rfl
  rw [hmap]
  have hnd : ((List.finRange n).map σ).Nodup := by
    have hinj : ∀ a b : Fin n, σ a = σ b → a = b := fun a b h => by
      have := congrArg σ_inv h; rwa [hL, hL] at this
    have hgen_nd : ∀ l : List (Fin n), l.Nodup → (l.map σ).Nodup := by
      intro l
      induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a as ih =>
        intro hnd
        rcases List.nodup_cons.mp hnd with ⟨ha, has⟩
        refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih has⟩
        rcases List.mem_map.mp hmem with ⟨b, hb, hba⟩
        exact ha ((hinj b a hba) ▸ hb)
    exact hgen_nd (List.finRange n) (List.nodup_finRange n)
  exact hgen ((List.finRange n).map σ) (List.finRange n) hnd (List.nodup_finRange n) fun x =>
    ⟨fun _ => List.mem_finRange x, fun _ => List.mem_map.mpr ⟨σ_inv x, List.mem_finRange _, hR x⟩⟩

/-! ### Section 2: Matrices, Orthogonal Group, and Elementary Coxeter Generators -/

private theorem matVecMul_id (K : OrderedFieldK) {n : Nat} (x : Vec K n) :
    matVecMul K (matId K n) x = x := by
  funext i
  dsimp only [matVecMul, matId]
  rw [k_fSum_single K (List.finRange n) (List.nodup_finRange n) i (List.mem_finRange i)]
  · simp only [↓reduceIte, K.one_mul]
  · intro j _ hji
    rw [if_neg (Ne.symm hji), k_zero_mul]

private theorem matVecMul_mul (K : OrderedFieldK) {n : Nat} (A B : Mat K n) (x : Vec K n) :
    matVecMul K (matMul K A B) x = matVecMul K A (matVecMul K B x) := by
  funext i
  dsimp only [matVecMul, matMul]
  apply Eq.trans (b := fSum K ((List.finRange n).map fun j =>
    fSum K ((List.finRange n).map fun k => K.mul (K.mul (A i k) (B k j)) (x j))))
  · apply k_fSum_map_congr; intro j _
    exact (k_fSum_map_mul_right K (List.finRange n) (fun k => K.mul (A i k) (B k j)) (x j)).symm
  · rw [k_fSum_swap]
    apply k_fSum_map_congr; intro k _
    rw [← k_fSum_map_mul_left]
    apply k_fSum_map_congr; intro j _
    exact K.mul_assoc (A i k) (B k j) (x j)

private theorem matMul_id_right (K : OrderedFieldK) {n : Nat} (A : Mat K n) :
    matMul K A (matId K n) = A := by
  funext i j
  dsimp only [matMul, matId]
  rw [k_fSum_single K (List.finRange n) (List.nodup_finRange n) j (List.mem_finRange j)]
  · simp only [↓reduceIte, k_mul_one]
  · intro k _ hkj
    rw [if_neg hkj, k_mul_zero]

private theorem matMul_id_left (K : OrderedFieldK) {n : Nat} (A : Mat K n) :
    matMul K (matId K n) A = A := by
  funext i j
  dsimp only [matMul, matId]
  rw [k_fSum_single K (List.finRange n) (List.nodup_finRange n) i (List.mem_finRange i)]
  · simp only [↓reduceIte, K.one_mul]
  · intro k _ hki
    rw [if_neg (Ne.symm hki), k_zero_mul]

private theorem matMul_assoc (K : OrderedFieldK) {n : Nat} (A B C : Mat K n) :
    matMul K (matMul K A B) C = matMul K A (matMul K B C) := by
  funext i j
  dsimp only [matMul]
  apply Eq.trans (b := fSum K ((List.finRange n).map fun k =>
    fSum K ((List.finRange n).map fun m => K.mul (K.mul (A i m) (B m k)) (C k j))))
  · apply k_fSum_map_congr; intro k _
    exact (k_fSum_map_mul_right K (List.finRange n) (fun m => K.mul (A i m) (B m k)) (C k j)).symm
  · rw [k_fSum_swap]
    apply k_fSum_map_congr; intro m _
    rw [← k_fSum_map_mul_left]
    apply k_fSum_map_congr; intro k _
    exact K.mul_assoc (A i m) (B m k) (C k j)

private theorem orthog_trans (K : OrderedFieldK) {n : Nat} {A : Mat K n}
    (hA : IsOrthogonal K A) : IsOrthogonal K (matTrans A) :=
  ⟨hA.2, hA.1⟩

private theorem orthog_col_normSq (K : OrderedFieldK) {n : Nat} {A : Mat K n}
    (hA : IsOrthogonal K A) (j : Fin n) :
    fSum K ((List.finRange n).map fun i => K.mul (A i j) (A i j)) = K.one := by
  have h := congrFun (congrFun hA.1 j) j
  dsimp only [matMul, matTrans, matId] at h
  rwa [if_pos rfl] at h

private theorem orthog_row_normSq (K : OrderedFieldK) {n : Nat} {A : Mat K n}
    (hA : IsOrthogonal K A) (i : Fin n) :
    fSum K ((List.finRange n).map fun j => K.mul (A i j) (A i j)) = K.one :=
  orthog_col_normSq K (orthog_trans K hA) i

private theorem orthog_preserves_normSq (K : OrderedFieldK) {n : Nat} {A : Mat K n}
    (hA : IsOrthogonal K A) (x : Vec K n) :
    fSum K ((List.finRange n).map fun i => K.mul (matVecMul K A x i) (matVecMul K A x i)) =
      fSum K ((List.finRange n).map fun j => K.mul (x j) (x j)) := by
  apply Eq.trans (b := fSum K ((List.finRange n).map fun i =>
    fSum K ((List.finRange n).map fun j =>
      fSum K ((List.finRange n).map fun k =>
        K.mul (K.mul (A i j) (A i k)) (K.mul (x j) (x k))))))
  · apply k_fSum_map_congr; intro i _
    dsimp only [matVecMul]
    rw [← k_fSum_map_mul_right]
    apply k_fSum_map_congr; intro j _
    rw [← k_fSum_map_mul_left]
    apply k_fSum_map_congr; intro k _
    rw [K.mul_assoc (A i j) (x j), ← K.mul_assoc (x j) (A i k), K.mul_comm (x j) (A i k),
        K.mul_assoc (A i k) (x j), ← K.mul_assoc]
  · rw [k_fSum_swap]
    apply k_fSum_map_congr; intro j _
    rw [k_fSum_swap]
    rw [k_fSum_single K (List.finRange n) (List.nodup_finRange n) j (List.mem_finRange j)]
    · rw [k_fSum_map_mul_right]
      have hjj := orthog_col_normSq K hA j
      rw [hjj, K.one_mul]
    · intro k _ hkj
      rw [k_fSum_map_mul_right]
      have hjk := congrFun (congrFun hA.1 j) k
      dsimp only [matMul, matTrans, matId] at hjk
      rw [if_neg (Ne.symm hkj)] at hjk
      rw [hjk, k_zero_mul]

private theorem orthog_entry_sq_le_one (K : OrderedFieldK) {n : Nat} {A : Mat K n}
    (hA : IsOrthogonal K A) (i j : Fin n) :
    K.le (K.mul (A i j) (A i j)) K.one := by
  have hcol := orthog_col_normSq K hA j
  rw [← hcol]
  have hsingle : K.mul (A i j) (A i j) =
      fSum K ((List.finRange n).map fun k => if k = i then K.mul (A i j) (A i j) else K.zero) := by
    rw [k_fSum_single K (List.finRange n) (List.nodup_finRange n) i (List.mem_finRange i)]
    · simp only [↓reduceIte]
    · intro k _ hki; rw [if_neg hki]
  rw [hsingle]
  apply k_fSum_le_sum
  intro k _
  by_cases hki : k = i
  · subst hki; rw [if_pos rfl]; exact K.le_refl _
  · rw [if_neg hki]; exact k_zero_le_mul_self K (A k j)

private def basisVec (K : OrderedFieldK) {n : Nat} (j : Fin n) : Vec K n :=
  fun k => if k = j then K.one else K.zero

private theorem matVecMul_basis (K : OrderedFieldK) {n : Nat} (A : Mat K n) (j : Fin n) (i : Fin n) :
    matVecMul K A (basisVec K j) i = A i j := by
  dsimp only [matVecMul, basisVec]
  rw [k_fSum_single K (List.finRange n) (List.nodup_finRange n) j (List.mem_finRange j)]
  · simp only [↓reduceIte, k_mul_one]
  · intro k _ hkj; rw [if_neg hkj, k_mul_zero]

private theorem bn_row_unique (K : OrderedFieldK) {n : Nat} {A : Mat K n}
    (hA : IsBnMatrix K A) (i : Fin n) :
    ∃ j : Fin n, (A i j = K.one ∨ A i j = K.neg K.one) ∧ ∀ k : Fin n, k ≠ j → A i k = K.zero := by
  have hrow := orthog_row_normSq K hA.1 i
  have hex : ∃ j : Fin n, A i j ≠ K.zero := by
    apply Classical.byContradiction
    intro hall
    have h0 : fSum K ((List.finRange n).map fun j => K.mul (A i j) (A i j)) = K.zero :=
      k_fSum_map_zero K (List.finRange n) _ fun j _ => by
        have hj : A i j = K.zero := Classical.byContradiction fun h => hall ⟨j, h⟩
        rw [hj, k_mul_zero]
    rw [h0] at hrow
    exact K.one_ne_zero hrow.symm
  rcases hex with ⟨j, hj_ne⟩
  have hj_pm : A i j = K.one ∨ A i j = K.neg K.one := by
    rcases hA.2 i j with h0 | h1 | hm1
    · exact absurd h0 hj_ne
    · exact Or.inl h1
    · exact Or.inr hm1
  have hjsq : K.mul (A i j) (A i j) = K.one := (k_sq_eq_one_iff K (A i j)).mpr hj_pm
  refine ⟨j, hj_pm, fun k hkj => ?_⟩
  have hrest_zero : fSum K ((List.finRange n).map fun m =>
      if m = j then K.zero else K.mul (A i m) (A i m)) = K.zero := by
    have hsplit : fSum K ((List.finRange n).map fun m => K.mul (A i m) (A i m)) =
        K.add (K.mul (A i j) (A i j))
          (fSum K ((List.finRange n).map fun m => if m = j then K.zero else K.mul (A i m) (A i m))) := by
      have hsingle : K.mul (A i j) (A i j) =
          fSum K ((List.finRange n).map fun m => if m = j then K.mul (A i m) (A i m) else K.zero) := by
        rw [k_fSum_single K (List.finRange n) (List.nodup_finRange n) j (List.mem_finRange j)]
        · simp only [↓reduceIte]
        · intro m _ hmj; rw [if_neg hmj]
      rw [hsingle, ← k_fSum_map_add]
      apply k_fSum_map_congr; intro m _
      by_cases hmj : m = j
      · rw [if_pos hmj, if_pos hmj, k_add_zero]
      · rw [if_neg hmj, if_neg hmj, K.zero_add]
    rw [hsplit, hjsq] at hrow
    have h0 := congrArg (K.add (K.neg K.one)) hrow
    rw [← K.add_assoc, K.add_left_neg, K.zero_add] at h0
    exact h0
  have hnonneg : ∀ m ∈ List.finRange n,
      K.le K.zero (if m = j then K.zero else K.mul (A i m) (A i m)) := by
    intro m _
    by_cases hmj : m = j
    · rw [if_pos hmj]; exact K.le_refl K.zero
    · rw [if_neg hmj]; exact k_zero_le_mul_self K (A i m)
  have hk0 := k_fSum_nonneg_eq_zero K (List.finRange n) _ hnonneg hrest_zero k (List.mem_finRange k)
  rw [if_neg hkj] at hk0
  exact (k_mul_eq_zero K hk0).elim id id

private theorem bn_col_unique (K : OrderedFieldK) {n : Nat} {A : Mat K n}
    (hA : IsBnMatrix K A) (j : Fin n) :
    ∃ i : Fin n, (A i j = K.one ∨ A i j = K.neg K.one) ∧ ∀ k : Fin n, k ≠ i → A k j = K.zero :=
  bn_row_unique K ⟨orthog_trans K hA.1, fun i k => hA.2 k i⟩ j

private theorem bn_as_perm (K : OrderedFieldK) {n : Nat} {A : Mat K n}
    (hA : IsBnMatrix K A) :
    ∃ (σ σ_inv : Fin n → Fin n),
      (∀ i, σ_inv (σ i) = i) ∧ (∀ j, σ (σ_inv j) = j) ∧
      (∀ i, (rowSign K A i = K.one ∨ rowSign K A i = K.neg K.one) ∧
        ∀ x : Vec K n, matVecMul K A x i = K.mul (rowSign K A i) (x (σ i))) := by
  have hrow := fun i => bn_row_unique K hA i
  have hcol := fun j => bn_col_unique K hA j
  let σ : Fin n → Fin n := fun i => Classical.choose (hrow i)
  let σ_inv : Fin n → Fin n := fun j => Classical.choose (hcol j)
  have hσ_spec : ∀ i, (A i (σ i) = K.one ∨ A i (σ i) = K.neg K.one) ∧
      ∀ k, k ≠ σ i → A i k = K.zero := fun i => Classical.choose_spec (hrow i)
  have hσ_inv_spec : ∀ j, (A (σ_inv j) j = K.one ∨ A (σ_inv j) j = K.neg K.one) ∧
      ∀ k, k ≠ σ_inv j → A k j = K.zero := fun j => Classical.choose_spec (hcol j)
  have hpm_ne0 : ∀ c : K.Carrier, (c = K.one ∨ c = K.neg K.one) → c ≠ K.zero := by
    rintro c (rfl | rfl)
    · exact K.one_ne_zero
    · intro h
      have h1 := congrArg K.neg h
      rw [k_neg_neg, k_neg_zero] at h1
      exact K.one_ne_zero h1
  have hL : ∀ i, σ_inv (σ i) = i := fun i => by
    apply Classical.byContradiction; intro hne
    have h0 := (hσ_inv_spec (σ i)).2 i (Ne.symm hne)
    exact hpm_ne0 _ (hσ_spec i).1 h0
  have hR : ∀ j, σ (σ_inv j) = j := fun j => by
    apply Classical.byContradiction; intro hne
    have h0 := (hσ_spec (σ_inv j)).2 j (Ne.symm hne)
    exact hpm_ne0 _ (hσ_inv_spec j).1 h0
  refine ⟨σ, σ_inv, hL, hR, fun i => ?_⟩
  have hrs : rowSign K A i = A i (σ i) := by
    dsimp only [rowSign]
    exact k_fSum_single K (List.finRange n) (List.nodup_finRange n) (σ i) (List.mem_finRange _)
      (fun j => A i j) fun k _ hk => (hσ_spec i).2 k hk
  refine ⟨hrs ▸ (hσ_spec i).1, fun x => ?_⟩
  dsimp only [matVecMul]
  rw [k_fSum_single K (List.finRange n) (List.nodup_finRange n) (σ i) (List.mem_finRange _)]
  · rw [hrs]
  · intro k _ hk; rw [(hσ_spec i).2 k hk, k_zero_mul]

private theorem bn_rowSign_prod_pm (K : OrderedFieldK) {n : Nat} {A : Mat K n}
    (hA : IsBnMatrix K A) :
    fProd K ((List.finRange n).map fun i => rowSign K A i) = K.one ∨
    fProd K ((List.finRange n).map fun i => rowSign K A i) = K.neg K.one := by
  rcases bn_as_perm K hA with ⟨_, _, _, _, hspec⟩
  have hgen : ∀ l : List (Fin n),
      fProd K (l.map fun i => rowSign K A i) = K.one ∨
      fProd K (l.map fun i => rowSign K A i) = K.neg K.one := by
    intro l
    induction l with
    | nil => exact Or.inl rfl
    | cons i is ih =>
      simp only [List.map_cons, fProd]
      rcases (hspec i).1 with h1 | hm1 <;> rcases ih with h2 | hm2
      · left; rw [h1, h2, K.one_mul]
      · right; rw [h1, hm2, K.one_mul]
      · right; rw [hm1, h2, k_mul_one]
      · left; rw [hm1, hm2, k_neg_mul_neg, K.one_mul]
  exact hgen (List.finRange n)

private def signFlipMat (K : OrderedFieldK) (n : Nat) (i0 : Fin n) : Mat K n :=
  fun i j => if i = j then (if i = i0 then K.neg K.one else K.one) else K.zero

private theorem signFlipMat_mul_vec (K : OrderedFieldK) {n : Nat} (i0 : Fin n) (x : Vec K n) (i : Fin n) :
    matVecMul K (signFlipMat K n i0) x i = if i = i0 then K.neg (x i) else x i := by
  dsimp only [matVecMul, signFlipMat]
  rw [k_fSum_single K (List.finRange n) (List.nodup_finRange n) i (List.mem_finRange i)]
  · rw [if_pos rfl]
    by_cases hi : i = i0
    · rw [if_pos hi, if_pos hi, k_neg_one_mul]
    · rw [if_neg hi, if_neg hi, K.one_mul]
  · intro j _ hji; rw [if_neg (Ne.symm hji), k_zero_mul]

private theorem signFlipMat_isBn (K : OrderedFieldK) {n : Nat} (i0 : Fin n) :
    IsBnMatrix K (signFlipMat K n i0) := by
  have htrans : matTrans (signFlipMat K n i0) = signFlipMat K n i0 := by
    funext i j; dsimp only [matTrans, signFlipMat]
    by_cases h : i = j
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]
  have hsq : matMul K (signFlipMat K n i0) (signFlipMat K n i0) = matId K n := by
    funext i j; dsimp only [matMul, signFlipMat, matId]
    rw [k_fSum_single K (List.finRange n) (List.nodup_finRange n) i (List.mem_finRange i)]
    · rw [if_pos rfl]
      by_cases hij : i = j
      · rw [if_pos hij, if_pos hij]
        by_cases hi : i = i0
        · rw [if_pos hi, k_neg_mul_neg, K.one_mul]
        · rw [if_neg hi, K.one_mul]
      · rw [if_neg hij, if_neg hij, k_mul_zero]
    · intro k _ hki; rw [if_neg (Ne.symm hki), k_zero_mul]
  refine ⟨⟨by rw [htrans]; exact hsq, by rw [htrans]; exact hsq⟩, fun i j => ?_⟩
  dsimp only [signFlipMat]
  by_cases hij : i = j
  · rw [if_pos hij]
    by_cases hi : i = i0
    · rw [if_pos hi]; exact Or.inr (Or.inr rfl)
    · rw [if_neg hi]; exact Or.inr (Or.inl rfl)
  · rw [if_neg hij]; exact Or.inl rfl

private theorem signFlipMat_not_isDn (K : OrderedFieldK) {n : Nat} (i0 : Fin n) :
    ¬ IsDnMatrix K (signFlipMat K n i0) := by
  intro hdn
  have hprod : fProd K ((List.finRange n).map fun i => rowSign K (signFlipMat K n i0) i) = K.neg K.one := by
    rw [k_fProd_single K (List.finRange n) (List.nodup_finRange n) i0 (List.mem_finRange i0)]
    · dsimp only [rowSign, signFlipMat]
      rw [k_fSum_single K (List.finRange n) (List.nodup_finRange n) i0 (List.mem_finRange i0)]
      · simp only [↓reduceIte]
      · intro j _ hji; rw [if_neg (Ne.symm hji)]
    · intro i _ hi0
      dsimp only [rowSign, signFlipMat]
      rw [k_fSum_single K (List.finRange n) (List.nodup_finRange n) i (List.mem_finRange i)]
      · rw [if_pos rfl, if_neg hi0]
      · intro j _ hji; rw [if_neg (Ne.symm hji)]
  exact k_neg_one_ne_one K (hprod.symm.trans hdn.2)

private def swapMat (K : OrderedFieldK) (n : Nat) (a b : Fin n) : Mat K n :=
  fun i j =>
    let target := if i = a then b else if i = b then a else i
    if j = target then K.one else K.zero

private theorem swapMat_mul_vec (K : OrderedFieldK) {n : Nat} (a b : Fin n) (x : Vec K n) (i : Fin n) :
    matVecMul K (swapMat K n a b) x i = x (if i = a then b else if i = b then a else i) := by
  dsimp only [matVecMul, swapMat]
  rw [k_fSum_single K (List.finRange n) (List.nodup_finRange n)
      (if i = a then b else if i = b then a else i) (List.mem_finRange _)]
  · rw [if_pos rfl, K.one_mul]
  · intro j _ hj; rw [if_neg hj, k_zero_mul]

private theorem swapMat_isSn (K : OrderedFieldK) {n : Nat} (a b : Fin n) :
    IsSnMatrix K (swapMat K n a b) := by
  let sw : Fin n → Fin n := fun i => if i = a then b else if i = b then a else i
  have hsw_inv : ∀ i, sw (sw i) = i := fun i => by
    dsimp only [sw]
    by_cases hia : i = a
    · subst hia
      by_cases hab : b = i
      · subst hab; simp
      · rw [if_pos rfl, if_neg hab, if_pos rfl]
    · by_cases hib : i = b
      · subst hib; rw [if_neg hia, if_pos rfl, if_pos rfl]
      · rw [if_neg hia, if_neg hib, if_neg hia, if_neg hib]
  have htrans : matTrans (swapMat K n a b) = swapMat K n a b := by
    funext i j; dsimp only [matTrans, swapMat]
    change (if i = sw j then K.one else K.zero) = (if j = sw i then K.one else K.zero)
    by_cases h : i = sw j
    · rw [if_pos h]
      have h' : j = sw i := by rw [h, hsw_inv]
      rw [if_pos h']
    · rw [if_neg h]
      have h' : j ≠ sw i := fun heq => h (by rw [heq, hsw_inv])
      rw [if_neg h']
  have hsq : matMul K (swapMat K n a b) (swapMat K n a b) = matId K n := by
    funext i j; dsimp only [matMul, swapMat, matId]
    change fSum K ((List.finRange n).map fun k =>
      K.mul (if k = sw i then K.one else K.zero) (if j = sw k then K.one else K.zero)) =
      if i = j then K.one else K.zero
    rw [k_fSum_single K (List.finRange n) (List.nodup_finRange n) (sw i) (List.mem_finRange _)]
    · rw [if_pos rfl, K.one_mul, hsw_inv]
      by_cases hij : i = j
      · rw [if_pos hij.symm, if_pos hij]
      · rw [if_neg (Ne.symm hij), if_neg hij]
    · intro k _ hk; rw [if_neg hk, k_zero_mul]
  refine ⟨⟨by rw [htrans]; exact hsq, by rw [htrans]; exact hsq⟩, fun i j => ?_⟩
  dsimp only [swapMat]
  by_cases h : j = (if i = a then b else if i = b then a else i)
  · rw [if_pos h]; exact Or.inr rfl
  · rw [if_neg h]; exact Or.inl rfl

private theorem sn_isDn (K : OrderedFieldK) {n : Nat} {A : Mat K n}
    (hA : IsSnMatrix K A) : IsDnMatrix K A := by
  have hBn : IsBnMatrix K A := ⟨hA.1, fun i j => (hA.2 i j).elim Or.inl (fun h => Or.inr (Or.inl h))⟩
  refine ⟨hBn, ?_⟩
  rcases bn_as_perm K hBn with ⟨σ, _, _, _, hspec⟩
  apply k_fProd_map_one
  intro i _
  have hrs : rowSign K A i = K.one ∨ rowSign K A i = K.neg K.one := (hspec i).1
  have hnn : K.le K.zero (rowSign K A i) := by
    dsimp only [rowSign]
    apply k_fSum_nonneg
    intro j _
    cases hA.2 i j with
    | inl h0 => rw [h0]; exact K.le_refl K.zero
    | inr h1 => rw [h1]; exact k_zero_le_one K
  cases hrs with
  | inl h1 => exact h1
  | inr hm1 =>
    rw [hm1] at hnn
    have h1 := k_add_le_add_right K K.one hnn
    rw [K.zero_add, K.add_left_neg] at h1
    exact absurd (K.le_antisymm K.one K.zero h1 (k_zero_le_one K)) K.one_ne_zero

private theorem matMul_isBn (K : OrderedFieldK) {n : Nat} {A B : Mat K n}
    (hA : IsBnMatrix K A) (hB : IsBnMatrix K B) : IsBnMatrix K (matMul K A B) := by
  have htr : matTrans (matMul K A B) = matMul K (matTrans B) (matTrans A) := by
    funext i j; dsimp only [matTrans, matMul]
    apply k_fSum_map_congr; intro k _; exact K.mul_comm _ _
  have horth : IsOrthogonal K (matMul K A B) := by
    constructor
    · rw [htr, matMul_assoc, ← matMul_assoc K (matTrans A) A B, hA.1.1, matMul_id_left, hB.1.1]
    · rw [htr, matMul_assoc, ← matMul_assoc K B (matTrans B), hB.1.2, matMul_id_left, hA.1.2]
  refine ⟨horth, fun i j => ?_⟩
  rcases bn_row_unique K hA i with ⟨k0, hk0_pm, hk0_zero⟩
  dsimp only [matMul]
  rw [k_fSum_single K (List.finRange n) (List.nodup_finRange n) k0 (List.mem_finRange k0)]
  · rcases hk0_pm with h1 | hm1 <;> rcases hB.2 k0 j with hb0 | hb1 | hbm1
    · rw [h1, hb0, k_mul_zero]; exact Or.inl rfl
    · rw [h1, hb1, K.one_mul]; exact Or.inr (Or.inl rfl)
    · rw [h1, hbm1, K.one_mul]; exact Or.inr (Or.inr rfl)
    · rw [hm1, hb0, k_mul_zero]; exact Or.inl rfl
    · rw [hm1, hb1, k_mul_one]; exact Or.inr (Or.inr rfl)
    · rw [hm1, hbm1, k_neg_mul_neg, K.one_mul]; exact Or.inr (Or.inl rfl)
  · intro k _ hk; rw [hk0_zero k hk, k_zero_mul]

private theorem bn_decomp_dn (K : OrderedFieldK) {n : Nat} (hn : 1 ≤ n) {A : Mat K n}
    (hA : IsBnMatrix K A) :
    IsDnMatrix K A ∨
      ∃ B : Mat K n, IsDnMatrix K B ∧ A = matMul K (signFlipMat K n ⟨0, by omega⟩) B := by
  cases bn_rowSign_prod_pm K hA with
  | inl h1 => exact Or.inl ⟨hA, h1⟩
  | inr hm1 =>
    right
    let i0 : Fin n := ⟨0, by omega⟩
    let S := signFlipMat K n i0
    let B := matMul K S A
    have hS : IsBnMatrix K S := signFlipMat_isBn K i0
    have hB_bn : IsBnMatrix K B := matMul_isBn K hS hA
    have hS_sq : matMul K S S = matId K n := by
      have ht : matTrans S = S := by
        funext i j; dsimp only [matTrans, S, signFlipMat]
        by_cases h : i = j
        · subst h; rfl
        · rw [if_neg h, if_neg (Ne.symm h)]
      calc matMul K S S = matMul K (matTrans S) S := by rw [ht]
        _ = matId K n := hS.1.1
    have hAB : A = matMul K S B := by
      dsimp only [B]
      rw [← matMul_assoc, hS_sq, matMul_id_left]
    have hrowB : ∀ i : Fin n, rowSign K B i =
        if i = i0 then K.neg (rowSign K A i) else rowSign K A i := by
      intro i
      dsimp only [rowSign, B, matMul, S, signFlipMat]
      have hinner : ∀ j : Fin n,
          fSum K ((List.finRange n).map fun k =>
            K.mul (if i = k then (if i = i0 then K.neg K.one else K.one) else K.zero) (A k j)) =
          if i = i0 then K.neg (A i j) else A i j := by
        intro j
        rw [k_fSum_single K (List.finRange n) (List.nodup_finRange n) i (List.mem_finRange i)]
        · rw [if_pos rfl]
          by_cases hi : i = i0
          · rw [if_pos hi, if_pos hi, k_neg_one_mul]
          · rw [if_neg hi, if_neg hi, K.one_mul]
        · intro k _ hki; rw [if_neg (Ne.symm hki), k_zero_mul]
      rw [k_fSum_map_congr K (List.finRange n) _ _ (fun j _ => hinner j)]
      by_cases hi : i = i0
      · rw [if_pos hi]
        have := k_fSum_map_congr K (List.finRange n) (fun j => if i = i0 then K.neg (A i j) else A i j)
          (fun j => K.neg (A i j)) (fun j _ => if_pos hi)
        rw [this, k_fSum_map_neg]
      · rw [if_neg hi]
        exact k_fSum_map_congr K (List.finRange n) _ _ fun j _ => if_neg hi
    have hprodB : fProd K ((List.finRange n).map fun i => rowSign K B i) = K.one := by
      rw [k_fProd_map_congr K (List.finRange n) _ _ fun i _ => hrowB i]
      have hmul : ∀ i : Fin n, (if i = i0 then K.neg (rowSign K A i) else rowSign K A i) =
          K.mul (if i = i0 then K.neg K.one else K.one) (rowSign K A i) := by
        intro i
        by_cases hi : i = i0
        · rw [if_pos hi, if_pos hi, k_neg_one_mul]
        · rw [if_neg hi, if_neg hi, K.one_mul]
      rw [k_fProd_map_congr K (List.finRange n) _ _ (fun i _ => hmul i), k_fProd_map_mul]
      rw [k_fProd_single K (List.finRange n) (List.nodup_finRange n) i0 (List.mem_finRange i0)]
      · rw [if_pos rfl, hm1, k_neg_mul_neg, K.one_mul]
      · intro i _ hi; rw [if_neg hi]
    exact ⟨B, ⟨hB_bn, hprodB⟩, hAB⟩

private theorem pythag_orthog_not_bn (K : OrderedFieldK) {n : Nat} (hn : 2 ≤ n) :
    ∃ A0 : Mat K n, IsOrthogonal K A0 ∧ ¬ IsBnMatrix K A0 := by
  let c3 := kNatCast K 3
  let c4 := kNatCast K 4
  let c5 := kNatCast K 5
  have h5_ne : c5 ≠ K.zero := (k_natCast_pos K 5 (by omega)).2
  let a := K.mul c3 (K.inv c5)
  let b := K.mul c4 (K.inv c5)
  have h25 : K.add (K.mul c3 c3) (K.mul c4 c4) = K.mul c5 c5 := by
    dsimp only [c3, c4, c5, kNatCast]
    simp only [K.zero_add, K.left_distrib, k_right_distrib, K.one_mul, K.add_assoc]
  have hab : K.add (K.mul a a) (K.mul b b) = K.one := by
    dsimp only [a, b]
    have hmul1 : K.mul (K.mul c3 (K.inv c5)) (K.mul c3 (K.inv c5)) =
        K.mul (K.mul c3 c3) (K.mul (K.inv c5) (K.inv c5)) := by
      rw [K.mul_assoc c3 (K.inv c5), ← K.mul_assoc (K.inv c5) c3, K.mul_comm (K.inv c5) c3,
          K.mul_assoc c3 (K.inv c5), ← K.mul_assoc]
    have hmul2 : K.mul (K.mul c4 (K.inv c5)) (K.mul c4 (K.inv c5)) =
        K.mul (K.mul c4 c4) (K.mul (K.inv c5) (K.inv c5)) := by
      rw [K.mul_assoc c4 (K.inv c5), ← K.mul_assoc (K.inv c5) c4, K.mul_comm (K.inv c5) c4,
          K.mul_assoc c4 (K.inv c5), ← K.mul_assoc]
    rw [hmul1, hmul2, ← k_right_distrib, h25]
    rw [K.mul_assoc c5 c5, ← K.mul_assoc c5 (K.inv c5), K.mul_inv_cancel c5 h5_ne,
        K.one_mul, K.mul_inv_cancel c5 h5_ne]
  let A0 : Mat K n := fun i j =>
    if i.val = 0 then
      if j.val = 0 then a else if j.val = 1 then K.neg b else K.zero
    else if i.val = 1 then
      if j.val = 0 then b else if j.val = 1 then a else K.zero
    else if i = j then K.one else K.zero
  have horth1 : matMul K (matTrans A0) A0 = matId K n := by
    funext i j
    dsimp only [matMul, matTrans, matId]
    by_cases hi0 : i.val = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi]
      have hsum_01 : ∀ f : Fin n → K.Carrier,
          (∀ k : Fin n, k.val ≠ 0 → k.val ≠ 1 → f k = K.zero) →
          fSum K ((List.finRange n).map f) = K.add (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) := by
        intro f hf0
        have hnd : ([⟨0, by omega⟩, ⟨1, by omega⟩] : List (Fin n)).Nodup :=
          List.nodup_cons.mpr ⟨fun h => by
            cases List.mem_cons.mp h with
            | inl h01 => have := congrArg Fin.val h01; dsimp only at this; omega
            | inr hnil => exact List.not_mem_nil hnil,
            List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩
        rw [k_fSum_nodup_eq K (List.finRange n) [⟨0, by omega⟩, ⟨1, by omega⟩]
            (List.nodup_finRange n) hnd f (fun x _ => List.mem_finRange x)
            (fun x hfx => by
              by_cases h0 : x.val = 0
              · exact List.mem_cons.mpr (Or.inl (Fin.ext h0))
              · by_cases h1 : x.val = 1
                · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (Fin.ext h1))))
                · exact absurd (hf0 x h0 h1) hfx)]
        simp only [List.map_cons, List.map_nil, fSum, k_add_zero]
      rw [hsum_01]
      · dsimp only [A0]
        by_cases hj0 : j.val = 0
        · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [hj]
          simp [hab]
        · by_cases hj1 : j.val = 1
          · have hj : j = ⟨1, by omega⟩ := Fin.ext hj1; rw [hj]
            have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h => by
              have := congrArg Fin.val h; omega
            simp [hne, k_mul_neg, K.mul_comm b a, K.add_left_neg]
          · have hne : (⟨0, by omega⟩ : Fin n) ≠ j := fun h => hj0 (by rw [← h])
            simp [hj0, hj1, hne, k_mul_zero, K.zero_add]
      · intro k hk0 hk1
        dsimp only [A0]
        have hkne : k ≠ ⟨0, by omega⟩ := fun h => hk0 (by rw [h])
        simp only [hk0, hk1, hkne, ↓reduceIte, k_zero_mul]
    · by_cases hi1 : i.val = 1
      · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1; rw [hi]
        have hsum_01 : ∀ f : Fin n → K.Carrier,
            (∀ k : Fin n, k.val ≠ 0 → k.val ≠ 1 → f k = K.zero) →
            fSum K ((List.finRange n).map f) = K.add (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) := by
          intro f hf0
          have hnd : ([⟨0, by omega⟩, ⟨1, by omega⟩] : List (Fin n)).Nodup :=
            List.nodup_cons.mpr ⟨fun h => by
              cases List.mem_cons.mp h with
              | inl h01 => have := congrArg Fin.val h01; dsimp only at this; omega
              | inr hnil => exact List.not_mem_nil hnil,
              List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩
          rw [k_fSum_nodup_eq K (List.finRange n) [⟨0, by omega⟩, ⟨1, by omega⟩]
              (List.nodup_finRange n) hnd f (fun x _ => List.mem_finRange x)
              (fun x hfx => by
                by_cases h0 : x.val = 0
                · exact List.mem_cons.mpr (Or.inl (Fin.ext h0))
                · by_cases h1 : x.val = 1
                  · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (Fin.ext h1))))
                  · exact absurd (hf0 x h0 h1) hfx)]
          simp only [List.map_cons, List.map_nil, fSum, k_add_zero]
        rw [hsum_01]
        · dsimp only [A0]
          by_cases hj0 : j.val = 0
          · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [hj]
            have hne : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := fun h => by
              have := congrArg Fin.val h; omega
            simp [hne, k_neg_mul, K.mul_comm a b, K.add_left_neg]
          · by_cases hj1 : j.val = 1
            · have hj : j = ⟨1, by omega⟩ := Fin.ext hj1; rw [hj]
              simp [k_neg_mul_neg, K.add_comm (K.mul b b) (K.mul a a), hab]
            · have hne : (⟨1, by omega⟩ : Fin n) ≠ j := fun h => hj1 (by rw [← h])
              simp [hj0, hj1, hne, k_mul_zero, K.zero_add]
        · intro k hk0 hk1
          dsimp only [A0]
          have hkne : k ≠ ⟨1, by omega⟩ := fun h => hk1 (by rw [h])
          simp only [hk0, hk1, hkne, ↓reduceIte, k_zero_mul]
      · rw [k_fSum_single K (List.finRange n) (List.nodup_finRange n) i (List.mem_finRange i)]
        · dsimp only [A0]
          simp only [hi0, hi1, ↓reduceIte, K.one_mul]
        · intro k _ hki
          dsimp only [A0]
          by_cases hk0 : k.val = 0
          · simp only [hk0, hi0, hi1, ↓reduceIte, k_zero_mul]
          · by_cases hk1 : k.val = 1
            · simp [hk1, hi0, hi1, k_zero_mul]
            · simp only [hk0, hk1, hki, ↓reduceIte, k_zero_mul]
  have horth2 : matMul K A0 (matTrans A0) = matId K n := by
    funext i j
    dsimp only [matMul, matTrans, matId]
    by_cases hi0 : i.val = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [hi]
      have hsum_01 : ∀ f : Fin n → K.Carrier,
          (∀ k : Fin n, k.val ≠ 0 → k.val ≠ 1 → f k = K.zero) →
          fSum K ((List.finRange n).map f) = K.add (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) := by
        intro f hf0
        have hnd : ([⟨0, by omega⟩, ⟨1, by omega⟩] : List (Fin n)).Nodup :=
          List.nodup_cons.mpr ⟨fun h => by
            cases List.mem_cons.mp h with
            | inl h01 => have := congrArg Fin.val h01; dsimp only at this; omega
            | inr hnil => exact List.not_mem_nil hnil,
            List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩
        rw [k_fSum_nodup_eq K (List.finRange n) [⟨0, by omega⟩, ⟨1, by omega⟩]
            (List.nodup_finRange n) hnd f (fun x _ => List.mem_finRange x)
            (fun x hfx => by
              by_cases h0 : x.val = 0
              · exact List.mem_cons.mpr (Or.inl (Fin.ext h0))
              · by_cases h1 : x.val = 1
                · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (Fin.ext h1))))
                · exact absurd (hf0 x h0 h1) hfx)]
        simp only [List.map_cons, List.map_nil, fSum, k_add_zero]
      rw [hsum_01]
      · dsimp only [A0]
        by_cases hj0 : j.val = 0
        · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [hj]
          simp [k_neg_mul_neg, hab]
        · by_cases hj1 : j.val = 1
          · have hj : j = ⟨1, by omega⟩ := Fin.ext hj1; rw [hj]
            have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h => by
              have := congrArg Fin.val h; omega
            simp [hne, k_neg_mul, K.mul_comm b a, k_add_right_neg]
          · have hne : (⟨0, by omega⟩ : Fin n) ≠ j := fun h => hj0 (by rw [← h])
            have hne0 : j ≠ ⟨0, by omega⟩ := Ne.symm hne
            have hne1 : j ≠ ⟨1, by omega⟩ := fun h => hj1 (by rw [h])
            simp [hj0, hj1, hne, hne0, hne1, k_mul_zero, K.zero_add]
      · intro k hk0 hk1; dsimp only [A0]; simp only [hk0, hk1, ↓reduceIte, k_zero_mul]
    · by_cases hi1 : i.val = 1
      · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1; rw [hi]
        have hsum_01 : ∀ f : Fin n → K.Carrier,
            (∀ k : Fin n, k.val ≠ 0 → k.val ≠ 1 → f k = K.zero) →
            fSum K ((List.finRange n).map f) = K.add (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) := by
          intro f hf0
          have hnd : ([⟨0, by omega⟩, ⟨1, by omega⟩] : List (Fin n)).Nodup :=
            List.nodup_cons.mpr ⟨fun h => by
              cases List.mem_cons.mp h with
              | inl h01 => have := congrArg Fin.val h01; dsimp only at this; omega
              | inr hnil => exact List.not_mem_nil hnil,
              List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩
          rw [k_fSum_nodup_eq K (List.finRange n) [⟨0, by omega⟩, ⟨1, by omega⟩]
              (List.nodup_finRange n) hnd f (fun x _ => List.mem_finRange x)
              (fun x hfx => by
                by_cases h0 : x.val = 0
                · exact List.mem_cons.mpr (Or.inl (Fin.ext h0))
                · by_cases h1 : x.val = 1
                  · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (Fin.ext h1))))
                  · exact absurd (hf0 x h0 h1) hfx)]
          simp only [List.map_cons, List.map_nil, fSum, k_add_zero]
        rw [hsum_01]
        · dsimp only [A0]
          by_cases hj0 : j.val = 0
          · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [hj]
            have hne : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := fun h => by
              have := congrArg Fin.val h; omega
            simp [hne, k_mul_neg, K.mul_comm a b, k_add_right_neg]
          · by_cases hj1 : j.val = 1
            · have hj : j = ⟨1, by omega⟩ := Fin.ext hj1; rw [hj]
              simp [K.add_comm (K.mul b b) (K.mul a a), hab]
            · have hne : (⟨1, by omega⟩ : Fin n) ≠ j := fun h => hj1 (by rw [← h])
              have hne0 : j ≠ ⟨0, by omega⟩ := fun h => hj0 (by rw [h])
              have hne1 : j ≠ ⟨1, by omega⟩ := Ne.symm hne
              simp [hj0, hj1, hne, hne0, hne1, k_mul_zero, K.zero_add]
        · intro k hk0 hk1; dsimp only [A0]; simp [hk0, hk1, k_zero_mul]
      · rw [k_fSum_single K (List.finRange n) (List.nodup_finRange n) i (List.mem_finRange i)]
        · dsimp only [A0]
          by_cases hj0 : j.val = 0
          · have hne : i ≠ j := fun h => hi0 (by rw [h, hj0])
            simp only [hi0, hi1, hj0, hne, ↓reduceIte, k_mul_zero]
          · by_cases hj1 : j.val = 1
            · have hne : i ≠ j := fun h => hi1 (by rw [h, hj1])
              simp [hi0, hi1, hj1, hne, k_mul_zero]
            · by_cases hij : i = j
              · subst hij; simp only [hi0, hi1, ↓reduceIte, K.one_mul]
              · have hji : j ≠ i := Ne.symm hij
                simp only [hi0, hi1, hj0, hj1, hij, hji, ↓reduceIte, k_mul_zero]
        · intro k _ hki
          dsimp only [A0]
          have hik : i ≠ k := Ne.symm hki
          simp only [hi0, hi1, hik, ↓reduceIte, k_zero_mul]
  refine ⟨A0, ⟨horth1, horth2⟩, fun hbn => ?_⟩
  have h00 := hbn.2 ⟨0, by omega⟩ ⟨0, by omega⟩
  dsimp only [A0] at h00
  simp only [↓reduceIte] at h00
  rcases h00 with ha0 | ha1 | ham1
  · have h := congrArg (fun x => K.mul x c5) ha0
    rw [K.mul_assoc, k_inv_mul_cancel K h5_ne, k_mul_one, k_zero_mul] at h
    exact (k_natCast_pos K 3 (by omega)).2 h
  · have h := congrArg (fun x => K.mul x c5) ha1
    rw [K.mul_assoc, k_inv_mul_cancel K h5_ne, k_mul_one, K.one_mul] at h
    have hdiff : K.add c3 (kNatCast K 2) = c5 := by
      dsimp only [c3, c5, kNatCast]; simp only [K.zero_add, K.add_assoc]
    rw [← hdiff] at h
    have h2 : kNatCast K 2 = K.zero := by
      apply k_add_left_cancel K (a := c3)
      rw [k_add_zero]; exact h.symm
    exact (k_natCast_pos K 2 (by omega)).2 h2
  · have h := congrArg (fun x => K.mul x c5) ham1
    rw [K.mul_assoc, k_inv_mul_cancel K h5_ne, k_mul_one, k_neg_one_mul] at h
    have h8 : K.add c3 c5 = K.zero := by rw [h, K.add_left_neg]
    have h8eq : K.add c3 c5 = kNatCast K 8 := by
      dsimp only [c3, c5, kNatCast]; simp only [K.zero_add, K.add_assoc]
    rw [h8eq] at h8
    exact (k_natCast_pos K 8 (by omega)).2 h8

/-! ### Section 3: Multivariate Polynomial Evaluation and Homogeneity -/

private theorem multiIdxEqBool_iff_p {n : Nat} (a b : MultiIdx n) :
    multiIdxEqBool a b = true ↔ a = b := by
  constructor
  · intro h; funext i; exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))
  · intro h; subst h; exact List.all_eq_true.mpr fun i _ => decide_eq_true rfl

private theorem monEval_zero (K : OrderedFieldK) {n : Nat} (x : Vec K n) :
    fProd K ((List.finRange n).map fun i => fPow K (x i) (multiZero n i)) = K.one :=
  k_fProd_map_one K (List.finRange n) _ fun _ _ => rfl

private theorem monEval_unit (K : OrderedFieldK) {n : Nat} (j : Fin n) (x : Vec K n) :
    fProd K ((List.finRange n).map fun i => fPow K (x i) (multiUnit j i)) = x j := by
  rw [k_fProd_single K (List.finRange n) (List.nodup_finRange n) j (List.mem_finRange j)]
  · dsimp only [multiUnit]; rw [if_pos rfl]; simp only [fPow, k_mul_one]
  · intro i _ hij; dsimp only [multiUnit]; rw [if_neg hij]; rfl

private theorem monEval_scale (K : OrderedFieldK) {n : Nat} (k : Nat) (j : Fin n) (x : Vec K n) :
    fProd K ((List.finRange n).map fun i => fPow K (x i) (multiScale k (multiUnit j) i)) =
      fPow K (x j) k := by
  rw [k_fProd_single K (List.finRange n) (List.nodup_finRange n) j (List.mem_finRange j)]
  · dsimp only [multiScale, multiUnit]; rw [if_pos rfl, Nat.mul_one]
  · intro i _ hij; dsimp only [multiScale, multiUnit]; rw [if_neg hij, Nat.mul_zero]; rfl

private theorem monEval_add (K : OrderedFieldK) {n : Nat} (a b : MultiIdx n) (x : Vec K n) :
    fProd K ((List.finRange n).map fun i => fPow K (x i) (multiAdd a b i)) =
      K.mul (fProd K ((List.finRange n).map fun i => fPow K (x i) (a i)))
            (fProd K ((List.finRange n).map fun i => fPow K (x i) (b i))) := by
  rw [← k_fProd_map_mul]
  apply k_fProd_map_congr; intro i _
  exact k_fPow_add K (x i) (a i) (b i)

private theorem mpolyEval_superset (K : OrderedFieldK) {n : Nat} (P : MPoly K n)
    (L : List (MultiIdx n)) (hnd : L.Nodup) (hsub : ∀ a, P.coeff a ≠ K.zero → a ∈ L)
    (x : Vec K n) :
    mpolyEval K P x =
      fSum K (L.map fun a =>
        K.mul (P.coeff a) (fProd K ((List.finRange n).map fun i => fPow K (x i) (a i)))) :=
  k_fSum_nodup_eq K P.supp L P.supp_nodup hnd _
    (fun a ha => P.supp_spec a fun hc => ha (by rw [hc, k_zero_mul]))
    (fun a ha => hsub a fun hc => ha (by rw [hc, k_zero_mul]))

private theorem mpolyEval_const (K : OrderedFieldK) {n : Nat} (c : K.Carrier) (x : Vec K n) :
    mpolyEval K (mpolyConst K n c) x = c := by
  dsimp only [mpolyEval, mpolyConst]
  simp only [List.map_cons, List.map_nil, fSum, k_add_zero]
  rw [(multiIdxEqBool_iff_p _ _).mpr rfl, if_pos rfl, monEval_zero, k_mul_one]

private theorem mpolyEval_var (K : OrderedFieldK) {n : Nat} (i : Fin n) (x : Vec K n) :
    mpolyEval K (mpolyVar K i) x = x i := by
  dsimp only [mpolyEval, mpolyVar]
  simp only [List.map_cons, List.map_nil, fSum, k_add_zero]
  rw [(multiIdxEqBool_iff_p _ _).mpr rfl, if_pos rfl, monEval_unit, K.one_mul]

private theorem mpolyEval_add (K : OrderedFieldK) {n : Nat} (P Q : MPoly K n) (x : Vec K n) :
    mpolyEval K (mpolyAdd P Q) x = K.add (mpolyEval K P x) (mpolyEval K Q x) := by
  let L := (mpolyAdd P Q).supp
  have hP := mpolyEval_superset K P L (mpolyAdd P Q).supp_nodup
    (fun a ha => ((dedupIdxWithSpec _).property.2 a).mpr (List.mem_append.mpr (Or.inl (P.supp_spec a ha)))) x
  have hQ := mpolyEval_superset K Q L (mpolyAdd P Q).supp_nodup
    (fun a ha => ((dedupIdxWithSpec _).property.2 a).mpr (List.mem_append.mpr (Or.inr (Q.supp_spec a ha)))) x
  rw [hP, hQ, ← k_fSum_map_add]
  dsimp only [mpolyEval, mpolyAdd]
  apply k_fSum_map_congr; intro a _
  exact k_right_distrib K (P.coeff a) (Q.coeff a) _

private theorem mpolyEval_neg (K : OrderedFieldK) {n : Nat} (P : MPoly K n) (x : Vec K n) :
    mpolyEval K (mpolyNeg P) x = K.neg (mpolyEval K P x) := by
  dsimp only [mpolyEval, mpolyNeg]
  rw [← k_fSum_map_neg]
  apply k_fSum_map_congr; intro a _
  exact k_neg_mul K (P.coeff a) _

private theorem mpolyEval_sub (K : OrderedFieldK) {n : Nat} (P Q : MPoly K n) (x : Vec K n) :
    mpolyEval K (mpolySub P Q) x = K.add (mpolyEval K P x) (K.neg (mpolyEval K Q x)) := by
  dsimp only [mpolySub]
  rw [mpolyEval_add, mpolyEval_neg]

private theorem mpolyEval_mul (K : OrderedFieldK) {n : Nat} (P Q : MPoly K n) (x : Vec K n) :
    mpolyEval K (mpolyMul P Q) x = K.mul (mpolyEval K P x) (mpolyEval K Q x) := by
  dsimp only [mpolyEval, mpolyMul]
  apply Eq.trans (b := fSum K (((dedupIdxWithSpec (P.supp.flatMap fun a => Q.supp.map fun b => multiAdd a b)).val).map fun c =>
    fSum K (P.supp.map fun a =>
      fSum K (Q.supp.map fun b =>
        if multiIdxEqBool (multiAdd a b) c then
          K.mul (K.mul (P.coeff a) (Q.coeff b))
            (fProd K ((List.finRange n).map fun i => fPow K (x i) (c i)))
        else K.zero))))
  · apply k_fSum_map_congr; intro c _
    rw [← k_fSum_map_mul_right]
    apply k_fSum_map_congr; intro a _
    rw [← k_fSum_map_mul_right]
    apply k_fSum_map_congr; intro b _
    cases multiIdxEqBool (multiAdd a b) c <;> simp only [Bool.false_eq_true, ↓reduceIte, k_zero_mul]
  · rw [k_fSum_swap]
    rw [← k_fSum_map_mul_right]
    apply k_fSum_map_congr; intro a ha
    rw [k_fSum_swap]
    rw [← k_fSum_map_mul_left]
    apply k_fSum_map_congr; intro b hb
    have hmem : multiAdd a b ∈
        (dedupIdxWithSpec (P.supp.flatMap fun a' => Q.supp.map fun b' => multiAdd a' b')).val :=
      ((dedupIdxWithSpec _).property.2 _).mpr
        (List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩)
    rw [k_fSum_single K _ (dedupIdxWithSpec _).property.1 (multiAdd a b) hmem]
    · rw [(multiIdxEqBool_iff_p _ _).mpr rfl, if_pos rfl, monEval_add]
      rw [K.mul_assoc (P.coeff a) (Q.coeff b), ← K.mul_assoc (Q.coeff b),
          K.mul_comm (Q.coeff b) (fProd K ((List.finRange n).map fun i => fPow K (x i) (a i))),
          K.mul_assoc (fProd K ((List.finRange n).map fun i => fPow K (x i) (a i))) (Q.coeff b),
          ← K.mul_assoc]
    · intro c _ hc
      have hbf : multiIdxEqBool (multiAdd a b) c = false :=
        Bool.eq_false_iff.mpr fun h => hc ((multiIdxEqBool_iff_p _ _).mp h).symm
      rw [hbf]; rfl

private theorem mpolyEval_pow (K : OrderedFieldK) {n : Nat} (P : MPoly K n) (m : Nat) (x : Vec K n) :
    mpolyEval K (mpolyPow P m) x = fPow K (mpolyEval K P x) m := by
  induction m with
  | zero => exact mpolyEval_const K K.one x
  | succ m ih => simp only [mpolyPow, mpolyEval_mul, ih, fPow]

private theorem mpolyEval_powerSum (K : OrderedFieldK) {n k : Nat} (hk : 1 ≤ k) (x : Vec K n) :
    mpolyEval K (powerSumPoly K n k) x =
      fSum K ((List.finRange n).map fun i => fPow K (x i) k) := by
  have hinj : ∀ i j : Fin n, multiScale k (multiUnit i) = multiScale k (multiUnit j) → i = j := by
    intro i j h
    have hi := congrFun h i
    dsimp only [multiScale, multiUnit] at hi
    rw [if_pos rfl, Nat.mul_one] at hi
    by_cases hij : i = j
    · exact hij
    · rw [if_neg hij, Nat.mul_zero] at hi; omega
  let L := (List.finRange n).map fun i => multiScale k (multiUnit i)
  have hndL : L.Nodup := by
    have hgen : ∀ l : List (Fin n), l.Nodup → (l.map fun i => multiScale k (multiUnit i)).Nodup := by
      intro l
      induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a as ih =>
        intro hnd
        rcases List.nodup_cons.mp hnd with ⟨ha, has⟩
        refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih has⟩
        rcases List.mem_map.mp hmem with ⟨b, hb, hba⟩
        exact ha ((hinj b a hba) ▸ hb)
    exact hgen (List.finRange n) (List.nodup_finRange n)
  rw [mpolyEval_superset K (powerSumPoly K n k) L hndL
      (fun a ha => ((dedupIdxWithSpec _).property.2 a).mp ((powerSumPoly K n k).supp_spec a ha)) x]
  dsimp only [L]
  rw [List.map_map]
  apply k_fSum_map_congr; intro i _
  dsimp only [Function.comp_def, powerSumPoly]
  have hany : ((List.finRange n).any fun j =>
      multiIdxEqBool (multiScale k (multiUnit i)) (multiScale k (multiUnit j))) = true :=
    List.any_eq_true.mpr ⟨i, List.mem_finRange i, (multiIdxEqBool_iff_p _ _).mpr rfl⟩
  rw [hany, if_pos rfl, K.one_mul, monEval_scale]

private theorem mpolyEval_coordProd (K : OrderedFieldK) {n : Nat} (x : Vec K n) :
    mpolyEval K (coordProdPoly K n) x = fProd K ((List.finRange n).map x) := by
  dsimp only [mpolyEval, coordProdPoly]
  simp only [List.map_cons, List.map_nil, fSum, k_add_zero]
  rw [(multiIdxEqBool_iff_p _ _).mpr rfl, if_pos rfl, K.one_mul]
  apply k_fProd_map_congr; intro i _
  simp only [fPow, k_mul_one]

private theorem nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl

private theorem natFoldAdd_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map fun x => f x + g x).foldr Nat.add 0 =
      (l.map f).foldr Nat.add 0 + (l.map g).foldr Nat.add 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.foldr_cons, nat_add_eq, ih]; omega

private theorem natFoldAdd_single {α : Type} (l : List α) (hnd : l.Nodup) (a : α) (ha : a ∈ l)
    (f : α → Nat) (h0 : ∀ x ∈ l, x ≠ a → f x = 0) :
    (l.map f).foldr Nat.add 0 = f a := by
  induction l with
  | nil => exact absurd ha List.not_mem_nil
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hx_not, hnd_xs⟩
    simp only [List.map_cons, List.foldr_cons, nat_add_eq]
    cases List.mem_cons.mp ha with
    | inl hax =>
      subst hax
      have hrest : (xs.map f).foldr Nat.add 0 = 0 := by
        have hgen : ∀ m : List α, (∀ y ∈ m, f y = 0) → (m.map f).foldr Nat.add 0 = 0 := by
          intro m
          induction m with
          | nil => intro _; rfl
          | cons y ys ihy =>
            intro hm
            simp only [List.map_cons, List.foldr_cons, nat_add_eq,
              hm y List.mem_cons_self, ihy fun z hz => hm z (List.mem_cons_of_mem y hz)]
        exact hgen xs fun y hy => h0 y (List.mem_cons_of_mem a hy) (fun h => hx_not (h ▸ hy))
      omega
    | inr haxs =>
      have hxa : x ≠ a := fun h => hx_not (h ▸ haxs)
      rw [h0 x List.mem_cons_self hxa, Nat.zero_add]
      exact ih hnd_xs haxs fun y hy hya => h0 y (List.mem_cons_of_mem x hy) hya

private theorem multiDeg_add {n : Nat} (a b : MultiIdx n) :
    multiDeg (multiAdd a b) = multiDeg a + multiDeg b :=
  natFoldAdd_map_add (List.finRange n) a b

private theorem multiDeg_zero (n : Nat) : multiDeg (multiZero n) = 0 := by
  dsimp only [multiDeg, multiZero]
  have hgen : ∀ l : List (Fin n), (l.map fun _ => 0).foldr Nat.add 0 = 0 := by
    intro l; induction l with | nil => rfl | cons _ _ ih => simp only [List.map_cons, List.foldr_cons, nat_add_eq, ih]
  exact hgen (List.finRange n)

private theorem multiDeg_scale_unit {n : Nat} (k : Nat) (i : Fin n) :
    multiDeg (multiScale k (multiUnit i)) = k := by
  dsimp only [multiDeg]
  rw [natFoldAdd_single (List.finRange n) (List.nodup_finRange n) i (List.mem_finRange i)]
  · dsimp only [multiScale, multiUnit]; rw [if_pos rfl, Nat.mul_one]
  · intro j _ hji; dsimp only [multiScale, multiUnit]; rw [if_neg hji, Nat.mul_zero]

private theorem multiDeg_ones (n : Nat) : multiDeg (fun _ : Fin n => 1) = n := by
  dsimp only [multiDeg]
  have hgen : ∀ l : List (Fin n), (l.map fun _ => 1).foldr Nat.add 0 = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.foldr_cons, nat_add_eq, ih, List.length_cons]; omega
  rw [hgen, List.length_finRange]

private theorem homog_powerSum (K : OrderedFieldK) (n k : Nat) :
    IsHomogOfDeg K (powerSumPoly K n k) k := by
  intro a hne
  dsimp only [powerSumPoly] at hne
  cases h : (List.finRange n).any (fun i => multiIdxEqBool a (multiScale k (multiUnit i))) with
  | false => rw [h] at hne; exact absurd rfl hne
  | true =>
    rcases List.any_eq_true.mp h with ⟨i, _, hi⟩
    rw [(multiIdxEqBool_iff_p _ _).mp hi]
    exact multiDeg_scale_unit k i

private theorem homog_coordProd (K : OrderedFieldK) (n : Nat) :
    IsHomogOfDeg K (coordProdPoly K n) n := by
  intro a hne
  dsimp only [coordProdPoly] at hne
  cases h : multiIdxEqBool a (fun _ => 1) with
  | false => rw [h] at hne; exact absurd rfl hne
  | true =>
    rw [(multiIdxEqBool_iff_p _ _).mp h]
    exact multiDeg_ones n

private theorem homog_const (K : OrderedFieldK) (n : Nat) (c : K.Carrier) :
    IsHomogOfDeg K (mpolyConst K n c) 0 := by
  intro a hne
  dsimp only [mpolyConst] at hne
  cases h : multiIdxEqBool a (multiZero n) with
  | false => rw [h] at hne; exact absurd rfl hne
  | true =>
    rw [(multiIdxEqBool_iff_p _ _).mp h]
    exact multiDeg_zero n

private theorem homog_var (K : OrderedFieldK) {n : Nat} (i : Fin n) :
    IsHomogOfDeg K (mpolyVar K i) 1 := by
  intro a hne
  dsimp only [mpolyVar] at hne
  cases h : multiIdxEqBool a (multiUnit i) with
  | false => rw [h] at hne; exact absurd rfl hne
  | true =>
    rw [(multiIdxEqBool_iff_p _ _).mp h]
    have : multiUnit i = multiScale 1 (multiUnit i) := by
      funext j; dsimp only [multiScale]; omega
    rw [this]; exact multiDeg_scale_unit 1 i

private theorem homog_add {K : OrderedFieldK} {n d : Nat} {P Q : MPoly K n}
    (hP : IsHomogOfDeg K P d) (hQ : IsHomogOfDeg K Q d) :
    IsHomogOfDeg K (mpolyAdd P Q) d := by
  intro a hne
  dsimp only [mpolyAdd] at hne
  by_cases hp : P.coeff a = K.zero
  · rw [hp, K.zero_add] at hne; exact hQ a hne
  · exact hP a hp

private theorem homog_neg {K : OrderedFieldK} {n d : Nat} {P : MPoly K n}
    (hP : IsHomogOfDeg K P d) : IsHomogOfDeg K (mpolyNeg P) d := by
  intro a hne
  dsimp only [mpolyNeg] at hne
  apply hP a
  intro h0; rw [h0, k_neg_zero] at hne; exact hne rfl

private theorem homog_sub {K : OrderedFieldK} {n d : Nat} {P Q : MPoly K n}
    (hP : IsHomogOfDeg K P d) (hQ : IsHomogOfDeg K Q d) :
    IsHomogOfDeg K (mpolySub P Q) d :=
  homog_add hP (homog_neg hQ)

private theorem homog_mul {K : OrderedFieldK} {n d1 d2 : Nat} {P Q : MPoly K n}
    (hP : IsHomogOfDeg K P d1) (hQ : IsHomogOfDeg K Q d2) :
    IsHomogOfDeg K (mpolyMul P Q) (d1 + d2) := by
  intro c hne
  dsimp only [mpolyMul] at hne
  have hex : ∀ (l : List (MultiIdx n)) (g : MultiIdx n → K.Carrier),
      fSum K (l.map g) ≠ K.zero → ∃ x ∈ l, g x ≠ K.zero := by
    intro l g
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons x xs ih =>
      intro h
      simp only [List.map_cons, fSum] at h
      by_cases hx : g x = K.zero
      · rw [hx, K.zero_add] at h
        rcases ih h with ⟨y, hy, hgy⟩
        exact ⟨y, List.mem_cons_of_mem x hy, hgy⟩
      · exact ⟨x, List.mem_cons_self, hx⟩
  rcases hex P.supp _ hne with ⟨a, _, ha_ne⟩
  rcases hex Q.supp _ ha_ne with ⟨b, _, hb_ne⟩
  cases h : multiIdxEqBool (multiAdd a b) c with
  | false => rw [h] at hb_ne; exact absurd rfl hb_ne
  | true =>
    rw [h, if_pos rfl] at hb_ne
    have hPa : P.coeff a ≠ K.zero := fun h0 => hb_ne (by rw [h0, k_zero_mul])
    have hQb : Q.coeff b ≠ K.zero := fun h0 => hb_ne (by rw [h0, k_mul_zero])
    rw [← (multiIdxEqBool_iff_p _ _).mp h, multiDeg_add, hP a hPa, hQ b hQb]

private theorem homog_pow {K : OrderedFieldK} {n d : Nat} {P : MPoly K n}
    (hP : IsHomogOfDeg K P d) (m : Nat) :
    IsHomogOfDeg K (mpolyPow P m) (m * d) := by
  induction m with
  | zero => simp only [Nat.zero_mul, mpolyPow]; exact homog_const K n K.one
  | succ m ih =>
    have : (m + 1) * d = d + m * d := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [this]; exact homog_mul hP ih

/-! ### Section 4: Part 1 — Type `B_n` (`n ≥ 2`) -/

private theorem bn_degLe3_isOrthog (K : OrderedFieldK) {n : Nat}
    (P : MPoly K n) (hdeg : HasDegLe K P 3)
    (hBn : ∀ A : Mat K n, IsBnMatrix K A → IsPolySym K P A) :
    ∀ A : Mat K n, IsOrthogonal K A → IsPolySym K P A := by
  have h2_ne : K.add K.one K.one ≠ K.zero := k_two_ne_zero K
  let half := K.inv (K.add K.one K.one)
  have h2half : K.mul half (K.add K.one K.one) = K.one := k_inv_mul_cancel K h2_ne
  -- Sequentially average over sign flips at indices 0, ..., m-1
  have havg : ∀ (m : Nat), m ≤ n → ∀ x : Vec K n,
      mpolyEval K P x =
        fSum K (P.supp.map fun a =>
          if (List.finRange n).all (fun i => decide (i.val < m → a i % 2 = 0)) then
            K.mul (P.coeff a) (fProd K ((List.finRange n).map fun i => fPow K (x i) (a i)))
          else K.zero) := by
    intro m
    induction m with
    | zero =>
      intro _ x
      dsimp only [mpolyEval]
      apply k_fSum_map_congr; intro a _
      have hall : ((List.finRange n).all fun i => decide (i.val < 0 → a i % 2 = 0)) = true :=
        List.all_eq_true.mpr fun i _ => decide_eq_true fun h => absurd h (Nat.not_lt_zero _)
      rw [hall, if_pos rfl]
    | succ m ih =>
      intro hm x
      let i0 : Fin n := ⟨m, by omega⟩
      have hsym : mpolyEval K P (matVecMul K (signFlipMat K n i0) x) = mpolyEval K P x :=
        hBn (signFlipMat K n i0) (signFlipMat_isBn K i0) x
      have hhalf_eq : mpolyEval K P x =
          K.mul half (K.add (mpolyEval K P x) (mpolyEval K P (matVecMul K (signFlipMat K n i0) x))) := by
        rw [hsym]
        have : K.add (mpolyEval K P x) (mpolyEval K P x) =
            K.mul (K.add K.one K.one) (mpolyEval K P x) := by
          rw [k_right_distrib, K.one_mul]
        rw [this, ← K.mul_assoc, h2half, K.one_mul]
      rw [hhalf_eq, ih (by omega) x, ih (by omega) (matVecMul K (signFlipMat K n i0) x),
          ← k_fSum_map_add, ← k_fSum_map_mul_left]
      apply k_fSum_map_congr; intro a _
      have hprod_flip : fProd K ((List.finRange n).map fun i =>
            fPow K (matVecMul K (signFlipMat K n i0) x i) (a i)) =
          K.mul (fPow K (K.neg K.one) (a i0))
            (fProd K ((List.finRange n).map fun i => fPow K (x i) (a i))) := by
        have hstep : ∀ i : Fin n, fPow K (matVecMul K (signFlipMat K n i0) x i) (a i) =
            K.mul (if i = i0 then fPow K (K.neg K.one) (a i0) else K.one) (fPow K (x i) (a i)) := by
          intro i
          rw [signFlipMat_mul_vec]
          by_cases hi : i = i0
          · subst hi; rw [if_pos rfl, if_pos rfl, ← k_fPow_mul, k_neg_one_mul]
          · rw [if_neg hi, if_neg hi, K.one_mul]
        rw [k_fProd_map_congr K (List.finRange n) _ _ (fun i _ => hstep i), k_fProd_map_mul]
        rw [k_fProd_single K (List.finRange n) (List.nodup_finRange n) i0 (List.mem_finRange i0)]
        · rw [if_pos rfl]
        · intro i _ hi; rw [if_neg hi]
      cases hm_all : (List.finRange n).all (fun i => decide (i.val < m → a i % 2 = 0)) with
      | false =>
        have hsucc_f : ((List.finRange n).all fun i => decide (i.val < m + 1 → a i % 2 = 0)) = false := by
          apply Bool.eq_false_iff.mpr; intro ht
          have hmt : ((List.finRange n).all fun i => decide (i.val < m → a i % 2 = 0)) = true :=
            List.all_eq_true.mpr fun i hi =>
              decide_eq_true fun hlt => of_decide_eq_true (List.all_eq_true.mp ht i hi) (by omega)
          rw [hm_all] at hmt; exact Bool.false_ne_true hmt
        rw [hsucc_f]; simp only [Bool.false_eq_true, ↓reduceIte, K.zero_add, k_mul_zero]
      | true =>
        rw [if_pos rfl, if_pos rfl, hprod_flip]
        by_cases hpar : a i0 % 2 = 0
        · have hsucc_t : ((List.finRange n).all fun i => decide (i.val < m + 1 → a i % 2 = 0)) = true := by
            apply List.all_eq_true.mpr; intro i hi
            apply decide_eq_true; intro hlt
            by_cases him : i.val < m
            · exact of_decide_eq_true (List.all_eq_true.mp hm_all i hi) him
            · have hieq : i = i0 := Fin.ext (by dsimp only [i0]; omega)
              rw [hieq]; exact hpar
          rw [hsucc_t, if_pos rfl, k_fPow_neg_one_even K (a i0) hpar, K.one_mul]
          have hdouble : ∀ t : K.Carrier, K.mul half (K.add t t) = t := fun t => by
            have : K.add t t = K.mul (K.add K.one K.one) t := by rw [k_right_distrib, K.one_mul]
            rw [this, ← K.mul_assoc, h2half, K.one_mul]
          exact hdouble _
        · have hodd : a i0 % 2 = 1 := by omega
          have hsucc_f : ((List.finRange n).all fun i => decide (i.val < m + 1 → a i % 2 = 0)) = false := by
            apply Bool.eq_false_iff.mpr; intro ht
            have := of_decide_eq_true (List.all_eq_true.mp ht i0 (List.mem_finRange i0)) (by dsimp only [i0]; omega)
            exact hpar this
          rw [hsucc_f, if_neg Bool.false_ne_true, k_fPow_neg_one_odd K (a i0) hodd,
              k_neg_one_mul, k_mul_neg, k_add_right_neg, k_mul_zero]
  -- Every even multi-index of degree ≤ 3 is either 0 or 2 e_i
  have heven_class : ∀ a : MultiIdx n, P.coeff a ≠ K.zero → (∀ i : Fin n, a i % 2 = 0) →
      a = multiZero n ∨ ∃ i : Fin n, a = multiScale 2 (multiUnit i) := by
    intro a hne hev
    have hd3 := hdeg a hne
    by_cases hz : ∀ i : Fin n, a i = 0
    · exact Or.inl (funext hz)
    · right
      have hex : ∃ i : Fin n, a i ≠ 0 := Classical.byContradiction fun h =>
        hz fun i => Classical.byContradiction fun hi => h ⟨i, hi⟩
      rcases hex with ⟨i, hi_ne⟩
      have hi_ge2 : 2 ≤ a i := by have := hev i; omega
      have hge : a i ≤ multiDeg a := by
        dsimp only [multiDeg]
        have hgen : ∀ l : List (Fin n), i ∈ l → a i ≤ (l.map a).foldr Nat.add 0 := by
          intro l
          induction l with
          | nil => intro h; exact absurd h List.not_mem_nil
          | cons y ys ihl =>
            intro hy
            simp only [List.map_cons, List.foldr_cons, nat_add_eq]
            cases List.mem_cons.mp hy with
            | inl h => subst h; omega
            | inr h => have := ihl h; omega
        exact hgen (List.finRange n) (List.mem_finRange i)
      have hai2 : a i = 2 := by have := hev i; omega
      have hother : ∀ j : Fin n, j ≠ i → a j = 0 := by
        intro j hji
        by_cases hj0 : a j = 0
        · exact hj0
        · have hj2 : 2 ≤ a j := by have := hev j; omega
          have hpair : a i + a j ≤ multiDeg a := by
            dsimp only [multiDeg]
            have hgen : ∀ l : List (Fin n), l.Nodup → i ∈ l → j ∈ l →
                a i + a j ≤ (l.map a).foldr Nat.add 0 := by
              intro l
              induction l with
              | nil => intro _ hi _; exact absurd hi List.not_mem_nil
              | cons y ys ihl =>
                intro hnd hyi hyj
                rcases List.nodup_cons.mp hnd with ⟨hynot, hndys⟩
                simp only [List.map_cons, List.foldr_cons, nat_add_eq]
                have hmem_le : ∀ (l : List (Fin n)) (z : Fin n), z ∈ l → a z ≤ (l.map a).foldr Nat.add 0 := by
                  intro l; induction l with
                  | nil => intro z hz; exact absurd hz List.not_mem_nil
                  | cons u us ihu =>
                    intro z hz; simp only [List.map_cons, List.foldr_cons, nat_add_eq]
                    cases List.mem_cons.mp hz with
                    | inl h => subst h; omega
                    | inr h => have := ihu z h; omega
                have hmem_le := hmem_le ys
                cases List.mem_cons.mp hyi with
                | inl h1 =>
                  subst h1
                  have hjys : j ∈ ys := (List.mem_cons.mp hyj).resolve_left hji
                  have := hmem_le j hjys; omega
                | inr h1 =>
                  cases List.mem_cons.mp hyj with
                  | inl h2 => subst h2; have := hmem_le i h1; omega
                  | inr h2 => have := ihl hndys h1 h2; omega
            exact hgen (List.finRange n) (List.nodup_finRange n) (List.mem_finRange i) (List.mem_finRange j)
          omega
      refine ⟨i, funext fun j => ?_⟩
      dsimp only [multiScale, multiUnit]
      by_cases hji : j = i
      · subst hji; rw [if_pos rfl, hai2]
      · rw [if_neg hji, hother j hji]
  -- Rewrite P(x) = P.coeff 0 + ∑_i P.coeff (2 e_i) * x_i^2
  let c0 := P.coeff (multiZero n)
  let c2 : Fin n → K.Carrier := fun i => P.coeff (multiScale 2 (multiUnit i))
  have hform : ∀ x : Vec K n, mpolyEval K P x =
      K.add c0 (fSum K ((List.finRange n).map fun i => K.mul (c2 i) (K.mul (x i) (x i)))) := by
    intro x
    rw [havg n (Nat.le_refl n) x]
    let L := multiZero n :: (List.finRange n).map fun i => multiScale 2 (multiUnit i)
    have hinj2 : ∀ i j : Fin n, multiScale 2 (multiUnit i) = multiScale 2 (multiUnit j) → i = j := by
      intro i j h
      have hi := congrFun h i; dsimp only [multiScale, multiUnit] at hi
      rw [if_pos rfl] at hi
      by_cases hij : i = j
      · exact hij
      · rw [if_neg hij] at hi; omega
    have hndL : L.Nodup := by
      refine List.nodup_cons.mpr ⟨?_, ?_⟩
      · intro hmem
        rcases List.mem_map.mp hmem with ⟨i, _, hi⟩
        have := congrFun hi i; dsimp only [multiScale, multiUnit, multiZero] at this
        rw [if_pos rfl] at this; omega
      · have hgen : ∀ l : List (Fin n), l.Nodup → (l.map fun i => multiScale 2 (multiUnit i)).Nodup := by
          intro l
          induction l with
          | nil => intro _; exact List.nodup_nil
          | cons a as ihl =>
            intro hnd
            rcases List.nodup_cons.mp hnd with ⟨ha, has⟩
            refine List.nodup_cons.mpr ⟨fun hm => ?_, ihl has⟩
            rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
            exact ha ((hinj2 b a hba) ▸ hb)
        exact hgen (List.finRange n) (List.nodup_finRange n)
    rw [k_fSum_nodup_eq K P.supp L P.supp_nodup hndL _
      (fun a ha => by
        by_cases hcond : ((List.finRange n).all fun i => decide (i.val < n → a i % 2 = 0)) = true
        · rw [if_pos hcond] at ha
          exact P.supp_spec a fun h0 => ha (by rw [h0, k_zero_mul])
        · rw [if_neg hcond] at ha; exact absurd rfl ha)
      (fun a ha => by
        by_cases hcond : ((List.finRange n).all fun i => decide (i.val < n → a i % 2 = 0)) = true
        · rw [if_pos hcond] at ha
          have hPne : P.coeff a ≠ K.zero := fun h0 => ha (by rw [h0, k_zero_mul])
          have hev : ∀ i : Fin n, a i % 2 = 0 := fun i =>
            of_decide_eq_true (List.all_eq_true.mp hcond i (List.mem_finRange i)) i.isLt
          cases heven_class a hPne hev with
          | inl hz => rw [hz]; exact List.mem_cons_self
          | inr hi =>
            rcases hi with ⟨i, rfl⟩
            exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
        · rw [if_neg hcond] at ha; exact absurd rfl ha)]
    dsimp only [L]
    simp only [List.map_cons, fSum]
    have hall0 : ((List.finRange n).all fun i => decide (i.val < n → multiZero n i % 2 = 0)) = true :=
      List.all_eq_true.mpr fun _ _ => decide_eq_true fun _ => rfl
    rw [if_pos hall0, monEval_zero, k_mul_one]
    apply congrArg (K.add c0)
    rw [List.map_map]
    apply k_fSum_map_congr; intro i _
    dsimp only [Function.comp_def]
    have halli : ((List.finRange n).all fun j =>
        decide (j.val < n → multiScale 2 (multiUnit i) j % 2 = 0)) = true :=
      List.all_eq_true.mpr fun j _ => decide_eq_true fun _ => by
        dsimp only [multiScale, multiUnit]; by_cases h : j = i <;> simp [h]
    rw [if_pos halli, monEval_scale]
    simp only [fPow, k_mul_one]; rfl
  -- All c2 i are equal via swapMat
  intro A hA x
  cases n with
  | zero =>
    rw [hform (matVecMul K A x), hform x]
    rfl
  | succ m =>
    let i0 : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
    have hc2_eq : ∀ i : Fin (m + 1), c2 i = c2 i0 := by
      intro i
      have hswap_bn : IsBnMatrix K (swapMat K (m + 1) i0 i) :=
        (sn_isDn K (swapMat_isSn K i0 i)).1
      have hsym := hBn (swapMat K (m + 1) i0 i) hswap_bn (basisVec K i0)
      have hvec : matVecMul K (swapMat K (m + 1) i0 i) (basisVec K i0) = basisVec K i := by
        funext j
        rw [swapMat_mul_vec]
        dsimp only [basisVec]
        by_cases hj : j = i0
        · subst hj
          by_cases hi : i0 = i
          · subst hi; simp only [↓reduceIte]
          · rw [if_pos rfl, if_neg (Ne.symm hi), if_neg hi]
        · by_cases hji : j = i
          · subst hji; rw [if_neg hj, if_pos rfl, if_pos rfl, if_pos rfl]
          · rw [if_neg hj, if_neg hji, if_neg hj, if_neg hji]
      rw [hvec, hform (basisVec K i), hform (basisVec K i0)] at hsym
      have heval_b : ∀ k : Fin (m + 1),
          fSum K ((List.finRange (m + 1)).map fun j =>
            K.mul (c2 j) (K.mul (basisVec K k j) (basisVec K k j))) = c2 k := by
        intro k
        rw [k_fSum_single K (List.finRange (m + 1)) (List.nodup_finRange _) k (List.mem_finRange k)]
        · dsimp only [basisVec]; rw [if_pos rfl, K.one_mul, k_mul_one]
        · intro j _ hjk; dsimp only [basisVec]; rw [if_neg hjk, k_mul_zero, k_mul_zero]
      rw [heval_b i, heval_b i0] at hsym
      exact k_add_left_cancel K hsym
    rw [hform (matVecMul K A x), hform x]
    apply congrArg (K.add c0)
    have hL : fSum K ((List.finRange (m + 1)).map fun i => K.mul (c2 i) (K.mul (matVecMul K A x i) (matVecMul K A x i))) =
        K.mul (c2 i0) (fSum K ((List.finRange (m + 1)).map fun i => K.mul (matVecMul K A x i) (matVecMul K A x i))) := by
      rw [k_fSum_map_congr K (List.finRange (m + 1)) _ (fun i => K.mul (c2 i0) (K.mul (matVecMul K A x i) (matVecMul K A x i)))
          (fun i _ => by rw [hc2_eq i]), k_fSum_map_mul_left]
    have hR : fSum K ((List.finRange (m + 1)).map fun i => K.mul (c2 i) (K.mul (x i) (x i))) =
        K.mul (c2 i0) (fSum K ((List.finRange (m + 1)).map fun i => K.mul (x i) (x i))) := by
      rw [k_fSum_map_congr K (List.finRange (m + 1)) _ (fun i => K.mul (c2 i0) (K.mul (x i) (x i)))
          (fun i _ => by rw [hc2_eq i]), k_fSum_map_mul_left]
    rw [hL, hR, orthog_preserves_normSq K hA x]

private theorem fermatQuartic_sym_iff (K : OrderedFieldK) {n : Nat} (hn : 1 ≤ n)
    {A : Mat K n} (hA : IsOrthogonal K A) :
    (IsPolySym K (fermatQuartic K n) A ↔ IsBnMatrix K A) ∧
    (IsHypersurfSym K (fermatQuartic K n) A ↔ IsBnMatrix K A) := by
  have heval : ∀ x : Vec K n, mpolyEval K (fermatQuartic K n) x =
      fSum K ((List.finRange n).map fun i => fPow K (x i) 4) :=
    fun x => mpolyEval_powerSum K (by omega) x
  have hbn_to_poly : IsBnMatrix K A → IsPolySym K (fermatQuartic K n) A := by
    intro hbn x
    rw [heval, heval]
    rcases bn_as_perm K hbn with ⟨σ, σ_inv, hL, hR, hspec⟩
    have h4 : ∀ i : Fin n, fPow K (matVecMul K A x i) 4 = fPow K (x (σ i)) 4 := by
      intro i
      rw [(hspec i).2 x, k_fPow_mul]
      rcases (hspec i).1 with h1 | hm1
      · rw [h1, k_fPow_one, K.one_mul]
      · rw [hm1, k_fPow_neg_one_even K 4 rfl, K.one_mul]
    rw [k_fSum_map_congr K (List.finRange n) _ _ (fun i _ => h4 i)]
    exact k_fSum_perm_fin K σ σ_inv hL hR fun j => fPow K (x j) 4
  have hhyp_to_bn : IsHypersurfSym K (fermatQuartic K n) A → IsBnMatrix K A := by
    rintro ⟨c, hc_ne, hsym⟩
    have h4_le_2 : ∀ u : K.Carrier, K.le (K.mul u u) K.one →
        K.le (fPow K u 4) (K.mul u u) := by
      intro u hu
      have hsq : fPow K u 4 = K.mul (K.mul u u) (K.mul u u) := by
        simp only [fPow, k_mul_one, K.mul_assoc]
      rw [hsq]
      have hdiff : K.le K.zero (K.add K.one (K.neg (K.mul u u))) := by
        have := k_add_le_add_right K (K.neg (K.mul u u)) hu
        rwa [k_add_right_neg] at this
      have hmul := K.mul_nonneg _ _ (k_zero_le_mul_self K u) hdiff
      rw [K.left_distrib, k_mul_one, k_mul_neg] at hmul
      have := k_add_le_add_right K (K.mul (K.mul u u) (K.mul u u)) hmul
      rw [K.zero_add, K.add_assoc, K.add_left_neg, k_add_zero] at this
      exact this
    have hc_col : ∀ j : Fin n, fSum K ((List.finRange n).map fun i => fPow K (A i j) 4) = c := by
      intro j
      have hj := hsym (basisVec K j)
      rw [heval, heval] at hj
      have hl : fSum K ((List.finRange n).map fun i => fPow K (matVecMul K A (basisVec K j) i) 4) =
          fSum K ((List.finRange n).map fun i => fPow K (A i j) 4) :=
        k_fSum_map_congr K (List.finRange n) _ _ fun i _ => by rw [matVecMul_basis]
      have hr : fSum K ((List.finRange n).map fun i => fPow K (basisVec K j i) 4) = K.one := by
        rw [k_fSum_single K (List.finRange n) (List.nodup_finRange n) j (List.mem_finRange j)]
        · dsimp only [basisVec]; rw [if_pos rfl, k_fPow_one]
        · intro i _ hij; dsimp only [basisVec]; rw [if_neg hij]; exact k_fPow_zero_pos K 4 (by omega)
      rw [hl, hr, k_mul_one] at hj
      exact hj
    let j0 : Fin n := ⟨0, by omega⟩
    have hc_le1 : K.le c K.one := by
      rw [← hc_col j0, ← orthog_col_normSq K hA j0]
      exact k_fSum_le_sum K (List.finRange n) _ _ fun i _ =>
        h4_le_2 (A i j0) (orthog_entry_sq_le_one K hA i j0)
    have hc_pos : K.le K.zero c := by
      rw [← hc_col j0]
      apply k_fSum_nonneg; intro i _
      have : fPow K (A i j0) 4 = K.mul (K.mul (A i j0) (A i j0)) (K.mul (A i j0) (A i j0)) := by
        simp only [fPow, k_mul_one, K.mul_assoc]
      rw [this]; exact k_zero_le_mul_self K _
    have hcinv_sym : ∀ y : Vec K n,
        mpolyEval K (fermatQuartic K n) (matVecMul K (matTrans A) y) =
          K.mul (K.inv c) (mpolyEval K (fermatQuartic K n) y) := by
      intro y
      have h1 := hsym (matVecMul K (matTrans A) y)
      rw [← matVecMul_mul, hA.2, matVecMul_id] at h1
      have h2 := congrArg (K.mul (K.inv c)) h1
      rw [← K.mul_assoc, k_inv_mul_cancel K hc_ne, K.one_mul] at h2
      exact h2.symm
    have hcinv_le1 : K.le (K.inv c) K.one := by
      have hj := hcinv_sym (basisVec K j0)
      rw [heval, heval] at hj
      have hl : fSum K ((List.finRange n).map fun i => fPow K (matVecMul K (matTrans A) (basisVec K j0) i) 4) =
          fSum K ((List.finRange n).map fun i => fPow K (matTrans A i j0) 4) :=
        k_fSum_map_congr K (List.finRange n) _ _ fun i _ => by rw [matVecMul_basis]
      have hr : fSum K ((List.finRange n).map fun i => fPow K (basisVec K j0 i) 4) = K.one := by
        rw [k_fSum_single K (List.finRange n) (List.nodup_finRange n) j0 (List.mem_finRange j0)]
        · dsimp only [basisVec]; rw [if_pos rfl, k_fPow_one]
        · intro i _ hij; dsimp only [basisVec]; rw [if_neg hij]; exact k_fPow_zero_pos K 4 (by omega)
      rw [hl, hr, k_mul_one] at hj
      rw [← hj, ← orthog_col_normSq K (orthog_trans K hA) j0]
      exact k_fSum_le_sum K (List.finRange n) _ _ fun i _ =>
        h4_le_2 (matTrans A i j0) (orthog_entry_sq_le_one K (orthog_trans K hA) i j0)
    have hc_eq1 : c = K.one := by
      have h1_le_c : K.le K.one c := by
        have hdiff : K.le K.zero (K.add K.one (K.neg (K.inv c))) := by
          have := k_add_le_add_right K (K.neg (K.inv c)) hcinv_le1
          rwa [k_add_right_neg] at this
        have hmul := K.mul_nonneg _ _ hc_pos hdiff
        rw [K.left_distrib, k_mul_one, k_mul_neg, K.mul_inv_cancel c hc_ne] at hmul
        have := k_add_le_add_right K K.one hmul
        rw [K.zero_add, K.add_assoc, K.add_left_neg, k_add_zero] at this
        exact this
      exact K.le_antisymm c K.one hc_le1 h1_le_c
    refine ⟨hA, fun i j => ?_⟩
    have hdiff_sum : fSum K ((List.finRange n).map fun k =>
        K.add (K.mul (A k j) (A k j)) (K.neg (fPow K (A k j) 4))) = K.zero := by
      rw [k_fSum_map_add, k_fSum_map_neg, orthog_col_normSq K hA j, hc_col j, hc_eq1, k_add_right_neg]
    have hnn : ∀ k ∈ List.finRange n,
        K.le K.zero (K.add (K.mul (A k j) (A k j)) (K.neg (fPow K (A k j) 4))) := by
      intro k _
      have := k_add_le_add_right K (K.neg (fPow K (A k j) 4)) (h4_le_2 (A k j) (orthog_entry_sq_le_one K hA k j))
      rwa [k_add_right_neg] at this
    have hi0 := k_fSum_nonneg_eq_zero K (List.finRange n) _ hnn hdiff_sum i (List.mem_finRange i)
    have hfact : K.mul (K.mul (A i j) (A i j)) (K.add K.one (K.neg (K.mul (A i j) (A i j)))) = K.zero := by
      rw [K.left_distrib, k_mul_one, k_mul_neg]
      have h4 : fPow K (A i j) 4 = K.mul (K.mul (A i j) (A i j)) (K.mul (A i j) (A i j)) := by
        simp only [fPow, k_mul_one, K.mul_assoc]
      rw [← h4]; exact hi0
    cases k_mul_eq_zero K hfact with
    | inl hsq0 => exact Or.inl ((k_mul_eq_zero K hsq0).elim id id)
    | inr hsq1 =>
      have h1 : K.mul (A i j) (A i j) = K.one := by
        have := congrArg (fun u => K.add u (K.mul (A i j) (A i j))) hsq1
        rw [K.add_assoc, K.add_left_neg, k_add_zero, K.zero_add] at this
        exact this.symm
      exact Or.inr ((k_sq_eq_one_iff K (A i j)).mp h1)
  exact ⟨⟨fun hp => hhyp_to_bn ⟨K.one, K.one_ne_zero, fun x => by rw [K.one_mul]; exact hp x⟩,
          hbn_to_poly⟩,
         ⟨hhyp_to_bn, fun hbn => ⟨K.one, K.one_ne_zero, fun x => by rw [K.one_mul]; exact hbn_to_poly hbn x⟩⟩⟩

private theorem coordProd_hypSym_iff (K : OrderedFieldK) {n : Nat}
    {A : Mat K n} (hA : IsOrthogonal K A) :
    IsHypersurfSym K (coordProdPoly K n) A ↔ IsBnMatrix K A := by
  constructor
  · rintro ⟨c, hc_ne, hsym⟩
    refine ⟨hA, fun i j => ?_⟩
    -- Every row has at most one nonzero entry
    have hatmost1 : ∀ j1 j2 : Fin n, j1 ≠ j2 → A i j1 ≠ K.zero → A i j2 ≠ K.zero → False := by
      intro j1 j2 hne h1 h2
      let S := fSum K ((List.finRange n).map fun k => if k = j1 ∨ k = j2 then K.zero else A i k)
      have hv2_ex : ∃ v2 : K.Carrier, v2 ≠ K.zero ∧ K.add (K.mul (A i j2) v2) S ≠ K.zero := by
        by_cases htest : K.add (K.mul (A i j2) K.one) S = K.zero
        · refine ⟨K.add K.one K.one, k_two_ne_zero K, fun htwo => ?_⟩
          rw [K.left_distrib, K.add_assoc, htest, k_add_zero, k_mul_one] at htwo
          exact h2 htwo
        · exact ⟨K.one, K.one_ne_zero, htest⟩
      rcases hv2_ex with ⟨v2, hv2_ne, hv2_sum_ne⟩
      let v1 := K.neg (K.mul (K.inv (A i j1)) (K.add (K.mul (A i j2) v2) S))
      have hv1_ne : v1 ≠ K.zero := by
        intro hz
        have hz' := congrArg K.neg hz
        rw [k_neg_neg, k_neg_zero] at hz'
        cases k_mul_eq_zero K hz' with
        | inl hinv0 =>
          have := K.mul_inv_cancel (A i j1) h1
          rw [hinv0, k_mul_zero] at this
          exact K.one_ne_zero this.symm
        | inr hs0 => exact hv2_sum_ne hs0
      let v : Vec K n := fun k => if k = j1 then v1 else if k = j2 then v2 else K.one
      have hv_nz : ∀ k : Fin n, v k ≠ K.zero := fun k => by
        dsimp only [v]
        by_cases hk1 : k = j1
        · rw [if_pos hk1]; exact hv1_ne
        · by_cases hk2 : k = j2
          · rw [if_neg hk1, if_pos hk2]; exact hv2_ne
          · rw [if_neg hk1, if_neg hk2]; exact K.one_ne_zero
      have hAv_i0 : matVecMul K A v i = K.zero := by
        dsimp only [matVecMul]
        have hsplit : fSum K ((List.finRange n).map fun k => K.mul (A i k) (v k)) =
            K.add (K.mul (A i j1) v1) (K.add (K.mul (A i j2) v2) S) := by
          have h1s : K.mul (A i j1) v1 =
              fSum K ((List.finRange n).map fun k => if k = j1 then K.mul (A i k) (v k) else K.zero) := by
            rw [k_fSum_single K (List.finRange n) (List.nodup_finRange n) j1 (List.mem_finRange j1)]
            · simp only [↓reduceIte, v]
            · intro k _ hk; rw [if_neg hk]
          have h2s : K.mul (A i j2) v2 =
              fSum K ((List.finRange n).map fun k => if k = j2 then K.mul (A i k) (v k) else K.zero) := by
            rw [k_fSum_single K (List.finRange n) (List.nodup_finRange n) j2 (List.mem_finRange j2)]
            · simp only [↓reduceIte, v, Ne.symm hne]
            · intro k _ hk; rw [if_neg hk]
          rw [h1s, h2s, ← k_fSum_map_add, ← k_fSum_map_add]
          apply k_fSum_map_congr; intro k _
          by_cases hk1 : k = j1
          · subst hk1
            simp only [↓reduceIte, hne, true_or, k_add_zero]
          · by_cases hk2 : k = j2
            · subst hk2
              simp only [↓reduceIte, Ne.symm hne, or_true, K.zero_add, k_add_zero]
            · simp only [hk1, hk2, or_self, ↓reduceIte, K.zero_add, v, k_mul_one]
        rw [hsplit]
        dsimp only [v1]
        rw [k_mul_neg, ← K.mul_assoc, K.mul_inv_cancel (A i j1) h1, K.one_mul, K.add_left_neg]
      have heval_v := hsym v
      rw [mpolyEval_coordProd, mpolyEval_coordProd] at heval_v
      have hl0 : fProd K ((List.finRange n).map (matVecMul K A v)) = K.zero :=
        (k_fProd_eq_zero_iff K (List.finRange n) _).mpr ⟨i, List.mem_finRange i, hAv_i0⟩
      rw [hl0] at heval_v
      cases k_mul_eq_zero K heval_v.symm with
      | inl hc0 => exact hc_ne hc0
      | inr hp0 =>
        rcases (k_fProd_eq_zero_iff K (List.finRange n) v).mp hp0 with ⟨k, _, hk0⟩
        exact hv_nz k hk0
    by_cases hij : A i j = K.zero
    · exact Or.inl hij
    · right
      have hrow := orthog_row_normSq K hA i
      rw [k_fSum_single K (List.finRange n) (List.nodup_finRange n) j (List.mem_finRange j)] at hrow
      · exact (k_sq_eq_one_iff K (A i j)).mp hrow
      · intro k _ hkj
        by_cases hk0 : A i k = K.zero
        · rw [hk0, k_mul_zero]
        · exact absurd (hatmost1 j k (Ne.symm hkj) hij hk0) False.elim
  · intro hbn
    rcases bn_as_perm K hbn with ⟨σ, σ_inv, hL, hR, hspec⟩
    let c := fProd K ((List.finRange n).map fun i => rowSign K A i)
    have hc_ne : c ≠ K.zero := by
      cases bn_rowSign_prod_pm K hbn with
      | inl h1 => dsimp only [c]; rw [h1]; exact K.one_ne_zero
      | inr hm1 =>
        dsimp only [c]; rw [hm1]; intro h0
        have := congrArg K.neg h0; rw [k_neg_neg, k_neg_zero] at this
        exact K.one_ne_zero this
    refine ⟨c, hc_ne, fun x => ?_⟩
    rw [mpolyEval_coordProd, mpolyEval_coordProd]
    rw [k_fProd_map_congr K (List.finRange n) _ _ (fun i _ => (hspec i).2 x), k_fProd_map_mul]
    rw [k_fProd_perm_fin K σ σ_inv hL hR x]

private theorem bn_no_deg1_semiInv (K : OrderedFieldK) {n : Nat} (hn : 2 ≤ n)
    (P : MPoly K n) (hdeg1 : IsHomogOfDeg K P 1) (hnz : IsNonzeroPoly K P) :
    ¬ ∀ A : Mat K n, IsBnMatrix K A → IsHypersurfSym K P A := by
  intro hall
  -- Every nonzero multi-index of degree 1 is multiUnit i
  have hunit_of_deg1 : ∀ a : MultiIdx n, P.coeff a ≠ K.zero → ∃ i : Fin n, a = multiUnit i := by
    intro a ha
    have hd1 := hdeg1 a ha
    have hex : ∃ i : Fin n, a i ≠ 0 := by
      apply Classical.byContradiction; intro h0
      have hza : a = multiZero n := funext fun i => Classical.byContradiction fun hi => h0 ⟨i, hi⟩
      rw [hza, multiDeg_zero] at hd1; omega
    rcases hex with ⟨i, hi_ne⟩
    have hle : a i ≤ multiDeg a := by
      dsimp only [multiDeg]
      have hgen : ∀ l : List (Fin n), i ∈ l → a i ≤ (l.map a).foldr Nat.add 0 := by
        intro l; induction l with
        | nil => intro h; exact absurd h List.not_mem_nil
        | cons y ys ih =>
          intro h; simp only [List.map_cons, List.foldr_cons, nat_add_eq]
          cases List.mem_cons.mp h with | inl h1 => subst h1; omega | inr h2 => have := ih h2; omega
      exact hgen (List.finRange n) (List.mem_finRange i)
    have hai1 : a i = 1 := by omega
    refine ⟨i, funext fun j => ?_⟩
    dsimp only [multiUnit]
    by_cases hji : j = i
    · subst hji; rw [if_pos rfl, hai1]
    · rw [if_neg hji]
      by_cases hj0 : a j = 0
      · exact hj0
      · have hpair : a i + a j ≤ multiDeg a := by
          dsimp only [multiDeg]
          have hgen : ∀ l : List (Fin n), l.Nodup → i ∈ l → j ∈ l →
              a i + a j ≤ (l.map a).foldr Nat.add 0 := by
            intro l; induction l with
            | nil => intro _ hi _; exact absurd hi List.not_mem_nil
            | cons y ys ih =>
              intro hnd hyi hyj
              rcases List.nodup_cons.mp hnd with ⟨_, hndys⟩
              simp only [List.map_cons, List.foldr_cons, nat_add_eq]
              have hmem_le : ∀ (l : List (Fin n)) (z : Fin n), z ∈ l → a z ≤ (l.map a).foldr Nat.add 0 := by
                intro l; induction l with
                | nil => intro z hz; exact absurd hz List.not_mem_nil
                | cons u us ihu =>
                  intro z hz; simp only [List.map_cons, List.foldr_cons, nat_add_eq]
                  cases List.mem_cons.mp hz with | inl h => subst h; omega | inr h => have := ihu z h; omega
              have hmem_le := hmem_le ys
              cases List.mem_cons.mp hyi with
              | inl h1 => subst h1; have := hmem_le j ((List.mem_cons.mp hyj).resolve_left hji); omega
              | inr h1 =>
                cases List.mem_cons.mp hyj with
                | inl h2 => subst h2; have := hmem_le i h1; omega
                | inr h2 => have := ih hndys h1 h2; omega
          exact hgen (List.finRange n) (List.nodup_finRange n) (List.mem_finRange i) (List.mem_finRange j)
        omega
  have heval_lin : ∀ x : Vec K n, mpolyEval K P x =
      fSum K ((List.finRange n).map fun i => K.mul (P.coeff (multiUnit i)) (x i)) := by
    intro x
    let L := (List.finRange n).map fun i => multiUnit i
    have hinj : ∀ i j : Fin n, multiUnit i = multiUnit j → i = j := by
      intro i j h
      have hi := congrFun h i; dsimp only [multiUnit] at hi
      rw [if_pos rfl] at hi
      by_cases hij : i = j
      · exact hij
      · rw [if_neg hij] at hi; omega
    have hndL : L.Nodup := by
      have hgen : ∀ l : List (Fin n), l.Nodup → (l.map fun i => multiUnit i).Nodup := by
        intro l; induction l with
        | nil => intro _; exact List.nodup_nil
        | cons a as ih =>
          intro hnd; rcases List.nodup_cons.mp hnd with ⟨ha, has⟩
          refine List.nodup_cons.mpr ⟨fun hm => ?_, ih has⟩
          rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
          exact ha ((hinj b a hba) ▸ hb)
      exact hgen (List.finRange n) (List.nodup_finRange n)
    rw [mpolyEval_superset K P L hndL (fun a ha => by
      rcases hunit_of_deg1 a ha with ⟨i, rfl⟩
      exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩) x]
    dsimp only [L]
    rw [List.map_map]
    apply k_fSum_map_congr; intro i _
    dsimp only [Function.comp_def]
    rw [monEval_unit]
  have heval_b : ∀ j : Fin n, mpolyEval K P (basisVec K j) = P.coeff (multiUnit j) := by
    intro j
    rw [heval_lin]
    rw [k_fSum_single K (List.finRange n) (List.nodup_finRange n) j (List.mem_finRange j)]
    · dsimp only [basisVec]; rw [if_pos rfl, k_mul_one]
    · intro k _ hkj; dsimp only [basisVec]; rw [if_neg hkj, k_mul_zero]
  rcases hnz with ⟨a0, ha0⟩
  rcases hunit_of_deg1 a0 ha0 with ⟨i, rfl⟩
  let j : Fin n := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hij : i ≠ j := by
    dsimp only [j]
    by_cases h0 : i.val = 0
    · rw [if_pos h0]; intro h; have := congrArg Fin.val h; dsimp only at this; omega
    · rw [if_neg h0]; intro h; have := congrArg Fin.val h; dsimp only at this; omega
  rcases hall (signFlipMat K n i) (signFlipMat_isBn K i) with ⟨cs, _, hcs⟩
  have hsi : mpolyEval K P (matVecMul K (signFlipMat K n i) (basisVec K i)) =
      K.neg (P.coeff (multiUnit i)) := by
    rw [heval_lin]
    rw [k_fSum_single K (List.finRange n) (List.nodup_finRange n) i (List.mem_finRange i)]
    · rw [signFlipMat_mul_vec, if_pos rfl]; dsimp only [basisVec]; rw [if_pos rfl, k_mul_neg, k_mul_one]
    · intro k _ hki
      rw [signFlipMat_mul_vec, if_neg hki]; dsimp only [basisVec]; rw [if_neg hki, k_mul_zero]
  have hcs_eq : cs = K.neg K.one := by
    have h1 := hcs (basisVec K i)
    rw [hsi, heval_b i] at h1
    apply k_mul_left_cancel K ha0
    rw [K.mul_comm, ← h1, k_mul_neg, k_mul_one]
  have hsj : mpolyEval K P (matVecMul K (signFlipMat K n i) (basisVec K j)) =
      P.coeff (multiUnit j) := by
    rw [heval_lin]
    rw [k_fSum_single K (List.finRange n) (List.nodup_finRange n) j (List.mem_finRange j)]
    · rw [signFlipMat_mul_vec, if_neg (Ne.symm hij)]; dsimp only [basisVec]; rw [if_pos rfl, k_mul_one]
    · intro k _ hkj
      rw [signFlipMat_mul_vec]
      dsimp only [basisVec]
      by_cases hki : k = i
      · rw [if_pos hki, if_neg hkj, k_neg_zero, k_mul_zero]
      · rw [if_neg hki, if_neg hkj, k_mul_zero]
  have hcj0 : P.coeff (multiUnit j) = K.zero := by
    have h2 := hcs (basisVec K j)
    rw [hsj, heval_b j, hcs_eq, k_neg_one_mul] at h2
    have h3 := congrArg (K.add (P.coeff (multiUnit j))) h2
    rw [k_add_right_neg] at h3
    have h4 : K.mul (K.add K.one K.one) (P.coeff (multiUnit j)) = K.zero := by
      rw [k_right_distrib, K.one_mul]; exact h3
    exact (k_mul_eq_zero K h4).resolve_left (k_two_ne_zero K)
  rcases hall (swapMat K n i j) (sn_isDn K (swapMat_isSn K i j)).1 with ⟨ct, hct_ne, hct⟩
  have hsw_i : matVecMul K (swapMat K n i j) (basisVec K i) = basisVec K j := by
    funext k; rw [swapMat_mul_vec]; dsimp only [basisVec]
    by_cases hki : k = i
    · subst hki; rw [if_pos rfl, if_neg (Ne.symm hij), if_neg hij]
    · by_cases hkj : k = j
      · subst hkj; rw [if_neg hki, if_pos rfl, if_pos rfl, if_pos rfl]
      · rw [if_neg hki, if_neg hkj, if_neg hki, if_neg hkj]
  have hsw_eq := hct (basisVec K i)
  rw [hsw_i, heval_b j, heval_b i, hcj0] at hsw_eq
  cases k_mul_eq_zero K hsw_eq.symm with
  | inl h0 => exact hct_ne h0
  | inr h0 => exact ha0 h0

/-! ### Section 5: Part 2 — Type `D_n` (`n ≥ 4`, Affine Realization, and Parity Dichotomy) -/

private def doubleSignFlipMat (K : OrderedFieldK) (n : Nat) (i0 j0 : Fin n) : Mat K n :=
  fun i j =>
    if i = j then (if i = i0 ∨ i = j0 then K.neg K.one else K.one) else K.zero

private theorem doubleSignFlipMat_mul_vec (K : OrderedFieldK) {n : Nat} (i0 j0 : Fin n)
    (x : Vec K n) (i : Fin n) :
    matVecMul K (doubleSignFlipMat K n i0 j0) x i =
      if i = i0 ∨ i = j0 then K.neg (x i) else x i := by
  dsimp only [matVecMul, doubleSignFlipMat]
  rw [k_fSum_single K (List.finRange n) (List.nodup_finRange n) i (List.mem_finRange i)]
  · rw [if_pos rfl]
    by_cases h : i = i0 ∨ i = j0
    · rw [if_pos h, if_pos h, k_neg_one_mul]
    · rw [if_neg h, if_neg h, K.one_mul]
  · intro j _ hji; rw [if_neg (Ne.symm hji), k_zero_mul]

private theorem doubleSignFlipMat_isDn (K : OrderedFieldK) {n : Nat} {i0 j0 : Fin n}
    (hne : i0 ≠ j0) : IsDnMatrix K (doubleSignFlipMat K n i0 j0) := by
  have htrans : matTrans (doubleSignFlipMat K n i0 j0) = doubleSignFlipMat K n i0 j0 := by
    funext i j; dsimp only [matTrans, doubleSignFlipMat]
    by_cases h : i = j
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]
  have hsq : matMul K (doubleSignFlipMat K n i0 j0) (doubleSignFlipMat K n i0 j0) = matId K n := by
    funext i j; dsimp only [matMul, doubleSignFlipMat, matId]
    rw [k_fSum_single K (List.finRange n) (List.nodup_finRange n) i (List.mem_finRange i)]
    · rw [if_pos rfl]
      by_cases hij : i = j
      · rw [if_pos hij, if_pos hij]
        by_cases h : i = i0 ∨ i = j0
        · rw [if_pos h, k_neg_mul_neg, K.one_mul]
        · rw [if_neg h, K.one_mul]
      · rw [if_neg hij, if_neg hij, k_mul_zero]
    · intro k _ hki; rw [if_neg (Ne.symm hki), k_zero_mul]
  have hbn : IsBnMatrix K (doubleSignFlipMat K n i0 j0) := by
    refine ⟨⟨by rw [htrans]; exact hsq, by rw [htrans]; exact hsq⟩, fun i j => ?_⟩
    dsimp only [doubleSignFlipMat]
    by_cases hij : i = j
    · rw [if_pos hij]
      by_cases h : i = i0 ∨ i = j0
      · rw [if_pos h]; exact Or.inr (Or.inr rfl)
      · rw [if_neg h]; exact Or.inr (Or.inl rfl)
    · rw [if_neg hij]; exact Or.inl rfl
  refine ⟨hbn, ?_⟩
  have hrow : ∀ i : Fin n, rowSign K (doubleSignFlipMat K n i0 j0) i =
      if i = i0 ∨ i = j0 then K.neg K.one else K.one := by
    intro i; dsimp only [rowSign, doubleSignFlipMat]
    rw [k_fSum_single K (List.finRange n) (List.nodup_finRange n) i (List.mem_finRange i)]
    · rw [if_pos rfl]
    · intro j _ hji; rw [if_neg (Ne.symm hji)]
  rw [k_fProd_map_congr K (List.finRange n) _ _ fun i _ => hrow i]
  have hfact : ∀ i : Fin n, (if i = i0 ∨ i = j0 then K.neg K.one else K.one) =
      K.mul (if i = i0 then K.neg K.one else K.one) (if i = j0 then K.neg K.one else K.one) := by
    intro i
    by_cases hi : i = i0
    · subst hi; rw [if_pos (Or.inl rfl), if_pos rfl, if_neg hne, k_mul_one]
    · by_cases hj : i = j0
      · subst hj; rw [if_pos (Or.inr rfl), if_neg hi, if_pos rfl, K.one_mul]
      · rw [if_neg (by intro h; cases h with | inl h1 => exact hi h1 | inr h2 => exact hj h2),
            if_neg hi, if_neg hj, K.one_mul]
  rw [k_fProd_map_congr K (List.finRange n) _ _ (fun i _ => hfact i), k_fProd_map_mul]
  rw [k_fProd_single K (List.finRange n) (List.nodup_finRange n) i0 (List.mem_finRange i0) _
      (fun i _ hi => if_neg hi),
      k_fProd_single K (List.finRange n) (List.nodup_finRange n) j0 (List.mem_finRange j0) _
      (fun i _ hj => if_neg hj)]
  rw [if_pos rfl, if_pos rfl, k_neg_mul_neg, K.one_mul]

private theorem dn_even_odd_decomp_aux (K : OrderedFieldK) {n : Nat} (hn : 2 ≤ n)
    (P : MPoly K n) (hDn : ∀ A : Mat K n, IsDnMatrix K A → IsPolySym K P A) :
    ∀ (m : Nat), 1 ≤ m → m ≤ n → ∀ x : Vec K n,
      mpolyEval K P x =
        fSum K (P.supp.map fun a =>
          if (List.finRange n).all (fun i => decide (i.val < m → a i % 2 = a ⟨0, by omega⟩ % 2)) then
            K.mul (P.coeff a) (fProd K ((List.finRange n).map fun i => fPow K (x i) (a i)))
          else K.zero) := by
  let i0 : Fin n := ⟨0, by omega⟩
  have h2_ne : K.add K.one K.one ≠ K.zero := k_two_ne_zero K
  let half := K.inv (K.add K.one K.one)
  have h2half : K.mul half (K.add K.one K.one) = K.one := k_inv_mul_cancel K h2_ne
  intro m hm1
  induction m with
  | zero => omega
  | succ m ih =>
    intro hmn x
    by_cases hm0 : m = 0
    · subst hm0
      dsimp only [mpolyEval]
      apply k_fSum_map_congr; intro a _
      have hall : ((List.finRange n).all fun i => decide (i.val < 1 → a i % 2 = a i0 % 2)) = true :=
        List.all_eq_true.mpr fun i _ => decide_eq_true fun hlt => by
          have hieq : i = i0 := Fin.ext (by dsimp only [i0]; omega)
          rw [hieq]
      rw [hall, if_pos rfl]
    · let j0 : Fin n := ⟨m, by omega⟩
      have hne0j : i0 ≠ j0 := fun h => by have := congrArg Fin.val h; dsimp only [i0, j0] at this; omega
      have hsym : mpolyEval K P (matVecMul K (doubleSignFlipMat K n i0 j0) x) = mpolyEval K P x :=
        hDn (doubleSignFlipMat K n i0 j0) (doubleSignFlipMat_isDn K hne0j) x
      have hhalf_eq : mpolyEval K P x =
          K.mul half (K.add (mpolyEval K P x)
            (mpolyEval K P (matVecMul K (doubleSignFlipMat K n i0 j0) x))) := by
        rw [hsym]
        have : K.add (mpolyEval K P x) (mpolyEval K P x) =
            K.mul (K.add K.one K.one) (mpolyEval K P x) := by rw [k_right_distrib, K.one_mul]
        rw [this, ← K.mul_assoc, h2half, K.one_mul]
      rw [hhalf_eq, ih (by omega) (by omega) x, ih (by omega) (by omega) (matVecMul K (doubleSignFlipMat K n i0 j0) x),
          ← k_fSum_map_add, ← k_fSum_map_mul_left]
      apply k_fSum_map_congr; intro a _
      have hprod_flip : fProd K ((List.finRange n).map fun i =>
            fPow K (matVecMul K (doubleSignFlipMat K n i0 j0) x i) (a i)) =
          K.mul (fPow K (K.neg K.one) (a i0 + a j0))
            (fProd K ((List.finRange n).map fun i => fPow K (x i) (a i))) := by
        have hstep : ∀ i : Fin n, fPow K (matVecMul K (doubleSignFlipMat K n i0 j0) x i) (a i) =
            K.mul (K.mul (if i = i0 then fPow K (K.neg K.one) (a i0) else K.one)
                         (if i = j0 then fPow K (K.neg K.one) (a j0) else K.one))
                  (fPow K (x i) (a i)) := by
          intro i
          rw [doubleSignFlipMat_mul_vec]
          by_cases hi : i = i0
          · subst hi; rw [if_pos (Or.inl rfl), if_pos rfl, if_neg hne0j, k_mul_one, ← k_fPow_mul, k_neg_one_mul]
          · by_cases hj : i = j0
            · subst hj; rw [if_pos (Or.inr rfl), if_neg hi, if_pos rfl, K.one_mul, ← k_fPow_mul, k_neg_one_mul]
            · rw [if_neg (by intro h; cases h with | inl h1 => exact hi h1 | inr h2 => exact hj h2),
                  if_neg hi, if_neg hj, K.one_mul, K.one_mul]
        rw [k_fProd_map_congr K (List.finRange n) _ _ (fun i _ => hstep i), k_fProd_map_mul, k_fProd_map_mul]
        rw [k_fProd_single K (List.finRange n) (List.nodup_finRange n) i0 (List.mem_finRange i0) _
              (fun i _ hi => if_neg hi),
            k_fProd_single K (List.finRange n) (List.nodup_finRange n) j0 (List.mem_finRange j0) _
              (fun i _ hj => if_neg hj)]
        rw [if_pos rfl, if_pos rfl, ← k_fPow_add]
      cases hm_all : (List.finRange n).all (fun i => decide (i.val < m → a i % 2 = a i0 % 2)) with
      | false =>
        have hsucc_f : ((List.finRange n).all fun i => decide (i.val < m + 1 → a i % 2 = a i0 % 2)) = false := by
          apply Bool.eq_false_iff.mpr; intro ht
          have hmt : ((List.finRange n).all fun i => decide (i.val < m → a i % 2 = a i0 % 2)) = true :=
            List.all_eq_true.mpr fun i hi =>
              decide_eq_true fun hlt => of_decide_eq_true (List.all_eq_true.mp ht i hi) (by omega)
          rw [hm_all] at hmt; exact Bool.false_ne_true hmt
        rw [hsucc_f]; simp only [Bool.false_eq_true, ↓reduceIte, K.zero_add, k_mul_zero]
      | true =>
        rw [if_pos rfl, if_pos rfl, hprod_flip]
        by_cases hpar : a j0 % 2 = a i0 % 2
        · have hsucc_t : ((List.finRange n).all fun i => decide (i.val < m + 1 → a i % 2 = a i0 % 2)) = true := by
            apply List.all_eq_true.mpr; intro i hi
            apply decide_eq_true; intro hlt
            by_cases him : i.val < m
            · exact of_decide_eq_true (List.all_eq_true.mp hm_all i hi) him
            · have hieq : i = j0 := Fin.ext (by dsimp only [j0]; omega)
              rw [hieq]; exact hpar
          rw [hsucc_t, if_pos rfl, k_fPow_neg_one_even K (a i0 + a j0) (by omega), K.one_mul]
          have hdouble : ∀ t : K.Carrier, K.mul half (K.add t t) = t := fun t => by
            have : K.add t t = K.mul (K.add K.one K.one) t := by rw [k_right_distrib, K.one_mul]
            rw [this, ← K.mul_assoc, h2half, K.one_mul]
          exact hdouble _
        · have hodd : (a i0 + a j0) % 2 = 1 := by omega
          have hsucc_f : ((List.finRange n).all fun i => decide (i.val < m + 1 → a i % 2 = a i0 % 2)) = false := by
            apply Bool.eq_false_iff.mpr; intro ht
            have := of_decide_eq_true (List.all_eq_true.mp ht j0 (List.mem_finRange j0)) (by dsimp only [j0]; omega)
            exact hpar this
          rw [hsucc_f, if_neg Bool.false_ne_true, k_fPow_neg_one_odd K (a i0 + a j0) hodd,
              k_neg_one_mul, k_mul_neg, k_add_right_neg, k_mul_zero]

private theorem dn_degLtN_isBn (K : OrderedFieldK) {n : Nat} (hn : 4 ≤ n)
    (P : MPoly K n) (hdeg : HasDegLe K P (n - 1))
    (hDn : ∀ A : Mat K n, IsDnMatrix K A → IsPolySym K P A) :
    ∀ A : Mat K n, IsBnMatrix K A → IsPolySym K P A := by
  let i0 : Fin n := ⟨0, by omega⟩
  have hall_even : ∀ x : Vec K n, mpolyEval K P (matVecMul K (signFlipMat K n i0) x) = mpolyEval K P x := by
    intro x
    rw [dn_even_odd_decomp_aux K (by omega) P hDn n (by omega) (Nat.le_refl n) (matVecMul K (signFlipMat K n i0) x),
        dn_even_odd_decomp_aux K (by omega) P hDn n (by omega) (Nat.le_refl n) x]
    apply k_fSum_map_congr; intro a _
    cases hc : (List.finRange n).all (fun i => decide (i.val < n → a i % 2 = a i0 % 2)) with
    | false => rfl
    | true =>
      rw [if_pos rfl, if_pos rfl]
      by_cases hP0 : P.coeff a = K.zero
      · rw [hP0, k_zero_mul, k_zero_mul]
      · have hd := hdeg a hP0
        have hai0_even : a i0 % 2 = 0 := by
          by_cases hodd : a i0 % 2 = 1
          · have hall_ge1 : ∀ i : Fin n, 1 ≤ a i := fun i => by
              have := of_decide_eq_true (List.all_eq_true.mp hc i (List.mem_finRange i)) i.isLt
              omega
            have hsum_ge : n ≤ multiDeg a := by
              dsimp only [multiDeg]
              have hgen : ∀ l : List (Fin n), l.length ≤ (l.map a).foldr Nat.add 0 := by
                intro l; induction l with
                | nil => exact Nat.zero_le 0
                | cons y ys ih =>
                  simp only [List.map_cons, List.foldr_cons, nat_add_eq, List.length_cons]
                  have := hall_ge1 y; omega
              have := hgen (List.finRange n); rwa [List.length_finRange] at this
            omega
          · omega
        apply congrArg (K.mul (P.coeff a))
        apply k_fProd_map_congr; intro i _
        rw [signFlipMat_mul_vec]
        by_cases hi : i = i0
        · subst hi; rw [if_pos rfl, ← k_neg_one_mul, k_fPow_mul,
            k_fPow_neg_one_even K (a i0) hai0_even, K.one_mul]
        · rw [if_neg hi]
  intro A hA x
  cases bn_decomp_dn K (by omega) hA with
  | inl hdn => exact hDn A hdn x
  | inr hex =>
    rcases hex with ⟨B, hB, rfl⟩
    rw [matVecMul_mul, hall_even, hDn B hB x]

private theorem dnAffine_sym_iff (K : OrderedFieldK) {n : Nat} (hn : 1 ≤ n)
    {A : Mat K n} (hA : IsOrthogonal K A) :
    (IsPolySym K (dnAffinePoly K n) A ↔ IsDnMatrix K A) ∧
    (IsHypersurfSym K (dnAffinePoly K n) A ↔ IsDnMatrix K A) := by
  have heval : ∀ x : Vec K n, mpolyEval K (dnAffinePoly K n) x =
      K.add (fProd K ((List.finRange n).map x)) (K.neg K.one) := fun x => by
    dsimp only [dnAffinePoly]
    rw [mpolyEval_sub, mpolyEval_coordProd, mpolyEval_const]
  have hdn_to_poly : IsDnMatrix K A → IsPolySym K (dnAffinePoly K n) A := by
    rintro ⟨hbn, hprod1⟩ x
    rw [heval, heval]
    rcases bn_as_perm K hbn with ⟨σ, σ_inv, hL, hR, hspec⟩
    rw [k_fProd_map_congr K (List.finRange n) _ _ (fun i _ => (hspec i).2 x),
        k_fProd_map_mul, hprod1, K.one_mul, k_fProd_perm_fin K σ σ_inv hL hR x]
  have hhyp_to_dn : IsHypersurfSym K (dnAffinePoly K n) A → IsDnMatrix K A := by
    rintro ⟨c, hc_ne, hsym⟩
    have h0 := hsym (fun _ => K.zero)
    have hA0 : matVecMul K A (fun _ => K.zero) = fun _ => K.zero := by
      funext i; dsimp only [matVecMul]
      exact k_fSum_map_zero K (List.finRange n) _ fun j _ => k_mul_zero K (A i j)
    have hprod0 : fProd K ((List.finRange n).map fun _ : Fin n => K.zero) = K.zero :=
      (k_fProd_eq_zero_iff K (List.finRange n) _).mpr ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩
    rw [hA0, heval, hprod0, K.zero_add] at h0
    have hc1 : c = K.one := by
      have h1 := congrArg K.neg h0
      rw [k_mul_neg, k_neg_neg, k_neg_neg, k_mul_one] at h1
      exact h1.symm
    have hprod_eq : ∀ x : Vec K n,
        fProd K ((List.finRange n).map (matVecMul K A x)) = fProd K ((List.finRange n).map x) := by
      intro x
      have hx := hsym x
      rw [heval, heval, hc1, K.one_mul] at hx
      exact k_add_right_cancel K hx
    have hbn : IsBnMatrix K A := (coordProd_hypSym_iff K hA).mp
      ⟨K.one, K.one_ne_zero, fun x => by rw [mpolyEval_coordProd, mpolyEval_coordProd, K.one_mul]; exact hprod_eq x⟩
    refine ⟨hbn, ?_⟩
    have hones := hprod_eq (fun _ => K.one)
    have hr1 : fProd K ((List.finRange n).map fun _ : Fin n => K.one) = K.one :=
      k_fProd_map_one K (List.finRange n) _ fun _ _ => rfl
    have hl1 : ∀ i : Fin n, matVecMul K A (fun _ => K.one) i = rowSign K A i := fun i => by
      dsimp only [matVecMul, rowSign]
      exact k_fSum_map_congr K (List.finRange n) _ _ fun j _ => k_mul_one K (A i j)
    rw [k_fProd_map_congr K (List.finRange n) _ _ (fun i _ => hl1 i), hr1] at hones
    exact hones
  exact ⟨⟨fun hp => hhyp_to_dn ⟨K.one, K.one_ne_zero, fun x => by rw [K.one_mul]; exact hp x⟩, hdn_to_poly⟩,
         ⟨hhyp_to_dn, fun hdn => ⟨K.one, K.one_ne_zero, fun x => by rw [K.one_mul]; exact hdn_to_poly hdn x⟩⟩⟩

private theorem dnHomog_even_sym_iff (K : OrderedFieldK) {m : Nat} (hm : 2 ≤ m)
    {A : Mat K (2 * m)} (hA : IsOrthogonal K A) :
    IsPolySym K (dnHomogPoly K m) A ↔ IsDnMatrix K A := by
  have heval : ∀ x : Vec K (2 * m), mpolyEval K (dnHomogPoly K m) x =
      K.add (fPow K (fSum K ((List.finRange (2 * m)).map fun i => K.mul (x i) (x i))) m)
            (fProd K ((List.finRange (2 * m)).map x)) := fun x => by
    dsimp only [dnHomogPoly]
    rw [mpolyEval_add, mpolyEval_pow, mpolyEval_powerSum K (by omega), mpolyEval_coordProd]
    apply congrArg (fun u => K.add (fPow K u m) _)
    apply k_fSum_map_congr; intro i _; simp only [fPow, k_mul_one]
  constructor
  · intro hsym
    have hprod_eq : ∀ x : Vec K (2 * m),
        fProd K ((List.finRange (2 * m)).map (matVecMul K A x)) =
          fProd K ((List.finRange (2 * m)).map x) := by
      intro x
      have hx := hsym x
      rw [heval, heval, orthog_preserves_normSq K hA x] at hx
      exact k_add_left_cancel K hx
    exact (dnAffine_sym_iff K (by omega) hA).1.mp fun x => by
      dsimp only [dnAffinePoly]
      rw [mpolyEval_sub, mpolyEval_sub, mpolyEval_coordProd, mpolyEval_coordProd,
          mpolyEval_const, mpolyEval_const, hprod_eq x]
  · intro hdn x
    rw [heval, heval, orthog_preserves_normSq K hA x]
    apply congrArg (K.add _)
    have haff := (dnAffine_sym_iff K (by omega) hA).1.mpr hdn x
    dsimp only [dnAffinePoly] at haff
    rw [mpolyEval_sub, mpolyEval_sub, mpolyEval_coordProd, mpolyEval_coordProd,
        mpolyEval_const, mpolyEval_const] at haff
    exact k_add_right_cancel K haff

private theorem dn_odd_homog_isBnSemiInv (K : OrderedFieldK) {m d : Nat} (hm : 2 ≤ m)
    (P : MPoly K (2 * m + 1)) (hhom : IsHomogOfDeg K P d)
    (hDn : ∀ A : Mat K (2 * m + 1), IsDnMatrix K A → IsPolySym K P A) :
    ∀ A : Mat K (2 * m + 1), IsBnMatrix K A → IsHypersurfSym K P A := by
  let n := 2 * m + 1
  let i0 : Fin n := ⟨0, by omega⟩
  have hsum_parity : ∀ (a : MultiIdx n) (p : Nat), (∀ i : Fin n, a i % 2 = p) →
      multiDeg a % 2 = (n * p) % 2 := by
    intro a p hp
    dsimp only [multiDeg]
    have hgen : ∀ l : List (Fin n), ((l.map a).foldr Nat.add 0) % 2 = (l.length * p) % 2 := by
      intro l
      induction l with
      | nil => simp only [List.map_nil, List.foldr_nil, List.length_nil, Nat.zero_mul]
      | cons y ys ih =>
        simp only [List.map_cons, List.foldr_cons, nat_add_eq, List.length_cons]
        have hy := hp y
        have hmul : (ys.length + 1) * p = ys.length * p + p := by rw [Nat.add_mul, Nat.one_mul]
        rw [hmul]; omega
    have := hgen (List.finRange n); rwa [List.length_finRange] at this
  have hflip : ∃ eps : K.Carrier, (eps = K.one ∨ eps = K.neg K.one) ∧
      ∀ x : Vec K n, mpolyEval K P (matVecMul K (signFlipMat K n i0) x) = K.mul eps (mpolyEval K P x) := by
    by_cases hd_even : d % 2 = 0
    · refine ⟨K.one, Or.inl rfl, fun x => ?_⟩
      rw [K.one_mul,
          dn_even_odd_decomp_aux K (by omega) P hDn n (by omega) (Nat.le_refl n) (matVecMul K (signFlipMat K n i0) x),
          dn_even_odd_decomp_aux K (by omega) P hDn n (by omega) (Nat.le_refl n) x]
      apply k_fSum_map_congr; intro a _
      cases hc : (List.finRange n).all (fun i => decide (i.val < n → a i % 2 = a i0 % 2)) with
      | false => rfl
      | true =>
        rw [if_pos rfl, if_pos rfl]
        by_cases hP0 : P.coeff a = K.zero
        · rw [hP0, k_zero_mul, k_zero_mul]
        · have hall_p : ∀ i : Fin n, a i % 2 = a i0 % 2 := fun i =>
            of_decide_eq_true (List.all_eq_true.mp hc i (List.mem_finRange i)) i.isLt
          have hpar := hsum_parity a (a i0 % 2) hall_p
          rw [hhom a hP0] at hpar
          have hai0_even : a i0 % 2 = 0 := by
            have hn_odd : n % 2 = 1 := by dsimp only [n]; omega
            by_cases h1 : a i0 % 2 = 1
            · rw [h1, Nat.mul_one] at hpar; omega
            · omega
          apply congrArg (K.mul (P.coeff a))
          apply k_fProd_map_congr; intro i _
          rw [signFlipMat_mul_vec]
          by_cases hi : i = i0
          · subst hi; rw [if_pos rfl, ← k_neg_one_mul, k_fPow_mul,
              k_fPow_neg_one_even K (a i0) hai0_even, K.one_mul]
          · rw [if_neg hi]
    · refine ⟨K.neg K.one, Or.inr rfl, fun x => ?_⟩
      rw [dn_even_odd_decomp_aux K (by omega) P hDn n (by omega) (Nat.le_refl n) (matVecMul K (signFlipMat K n i0) x),
          dn_even_odd_decomp_aux K (by omega) P hDn n (by omega) (Nat.le_refl n) x,
          ← k_fSum_map_mul_left]
      apply k_fSum_map_congr; intro a _
      cases hc : (List.finRange n).all (fun i => decide (i.val < n → a i % 2 = a i0 % 2)) with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, k_mul_zero]
      | true =>
        rw [if_pos rfl, if_pos rfl]
        by_cases hP0 : P.coeff a = K.zero
        · rw [hP0, k_zero_mul, k_zero_mul, k_mul_zero]
        · have hall_p : ∀ i : Fin n, a i % 2 = a i0 % 2 := fun i =>
            of_decide_eq_true (List.all_eq_true.mp hc i (List.mem_finRange i)) i.isLt
          have hpar := hsum_parity a (a i0 % 2) hall_p
          rw [hhom a hP0] at hpar
          have hai0_odd : a i0 % 2 = 1 := by
            by_cases h0 : a i0 % 2 = 0
            · rw [h0, Nat.mul_zero] at hpar; omega
            · omega
          rw [K.mul_comm (K.neg K.one), K.mul_assoc]
          apply congrArg (K.mul (P.coeff a))
          rw [K.mul_comm _ (K.neg K.one)]
          have hstep : ∀ i : Fin n, fPow K (matVecMul K (signFlipMat K n i0) x i) (a i) =
              K.mul (if i = i0 then K.neg K.one else K.one) (fPow K (x i) (a i)) := by
            intro i
            rw [signFlipMat_mul_vec]
            by_cases hi : i = i0
            · subst hi; rw [if_pos rfl, if_pos rfl, ← k_neg_one_mul, k_fPow_mul,
                k_fPow_neg_one_odd K (a i0) hai0_odd]
            · rw [if_neg hi, if_neg hi, K.one_mul]
          rw [k_fProd_map_congr K (List.finRange n) _ _ (fun i _ => hstep i), k_fProd_map_mul]
          rw [k_fProd_single K (List.finRange n) (List.nodup_finRange n) i0 (List.mem_finRange i0) _
              (fun i _ hi => if_neg hi), if_pos rfl]
  rcases hflip with ⟨eps, heps_pm, hflip_eq⟩
  have heps_ne : eps ≠ K.zero := by
    rcases heps_pm with rfl | rfl
    · exact K.one_ne_zero
    · intro h0; have := congrArg K.neg h0; rw [k_neg_neg, k_neg_zero] at this; exact K.one_ne_zero this
  intro A hA
  cases bn_decomp_dn K (by omega) hA with
  | inl hdn => exact ⟨K.one, K.one_ne_zero, fun x => by rw [K.one_mul]; exact hDn A hdn x⟩
  | inr hex =>
    rcases hex with ⟨B, hB, rfl⟩
    exact ⟨eps, heps_ne, fun x => by rw [matVecMul_mul, hflip_eq, hDn B hB x]⟩

/-! ### Section 6: Part 3 — Type `A_{n-1} = S_n` (`n ≥ 3`) -/

private theorem sn_degLe2_on_hyperplane (K : OrderedFieldK) {n : Nat} (hn : 3 ≤ n)
    (P : MPoly K n) (hdeg : HasDegLe K P 2)
    (hSn : ∀ A : Mat K n, IsSnMatrix K A → IsPolySym K P A)
    (A : Mat K n) (hA : IsOrthogonal K A)
    (hH : ∀ x : Vec K n, OnReflectionHyperplane K x → OnReflectionHyperplane K (matVecMul K A x))
    (x : Vec K n) (hx : OnReflectionHyperplane K x) :
    mpolyEval K P (matVecMul K A x) = mpolyEval K P x := by
  -- Classify all multi-indices of degree ≤ 2
  have hclass2 : ∀ a : MultiIdx n, P.coeff a ≠ K.zero →
      a = multiZero n ∨
      (∃ i : Fin n, a = multiUnit i) ∨
      (∃ i : Fin n, a = multiScale 2 (multiUnit i)) ∨
      (∃ i j : Fin n, i.val < j.val ∧ a = multiAdd (multiUnit i) (multiUnit j)) := by
    intro a ha
    have hd2 := hdeg a ha
    by_cases hz : ∀ i : Fin n, a i = 0
    · exact Or.inl (funext hz)
    · have hex : ∃ i : Fin n, a i ≠ 0 := Classical.byContradiction fun h =>
        hz fun i => Classical.byContradiction fun hi => h ⟨i, hi⟩
      rcases hex with ⟨i, hi_ne⟩
      have hge1 : ∀ k : Fin n, a k ≤ multiDeg a := fun k => by
        dsimp only [multiDeg]
        have hgen : ∀ l : List (Fin n), k ∈ l → a k ≤ (l.map a).foldr Nat.add 0 := by
          intro l; induction l with
          | nil => intro h; exact absurd h List.not_mem_nil
          | cons y ys ih =>
            intro h; simp only [List.map_cons, List.foldr_cons, nat_add_eq]
            cases List.mem_cons.mp h with | inl h1 => subst h1; omega | inr h2 => have := ih h2; omega
        exact hgen (List.finRange n) (List.mem_finRange k)
      have hpair_le : ∀ u v : Fin n, u ≠ v → a u + a v ≤ multiDeg a := fun u v huv => by
        dsimp only [multiDeg]
        have hgen : ∀ l : List (Fin n), l.Nodup → u ∈ l → v ∈ l →
            a u + a v ≤ (l.map a).foldr Nat.add 0 := by
          intro l; induction l with
          | nil => intro _ hu _; exact absurd hu List.not_mem_nil
          | cons y ys ih =>
            intro hnd hyu hyv; rcases List.nodup_cons.mp hnd with ⟨_, hndys⟩
            simp only [List.map_cons, List.foldr_cons, nat_add_eq]
            have hmem_le : ∀ (l : List (Fin n)) (z : Fin n), z ∈ l → a z ≤ (l.map a).foldr Nat.add 0 := by
              intro l; induction l with
              | nil => intro z hz; exact absurd hz List.not_mem_nil
              | cons w ws ihw =>
                intro z hz; simp only [List.map_cons, List.foldr_cons, nat_add_eq]
                cases List.mem_cons.mp hz with | inl h => subst h; omega | inr h => have := ihw z h; omega
            have hmem_le := hmem_le ys
            cases List.mem_cons.mp hyu with
            | inl h1 => subst h1; have := hmem_le v ((List.mem_cons.mp hyv).resolve_left (Ne.symm huv)); omega
            | inr h1 =>
              cases List.mem_cons.mp hyv with
              | inl h2 => subst h2; have := hmem_le u h1; omega
              | inr h2 => have := ih hndys h1 h2; omega
        exact hgen (List.finRange n) (List.nodup_finRange n) (List.mem_finRange u) (List.mem_finRange v)
      have hai_le2 := hge1 i
      by_cases hai2 : a i = 2
      · right; right; left
        refine ⟨i, funext fun j => ?_⟩
        dsimp only [multiScale, multiUnit]
        by_cases hji : j = i
        · subst hji; rw [if_pos rfl, hai2]
        · rw [if_neg hji]
          have := hpair_le i j (Ne.symm hji); omega
      · have hai1 : a i = 1 := by omega
        by_cases hother0 : ∀ j : Fin n, j ≠ i → a j = 0
        · right; left
          refine ⟨i, funext fun j => ?_⟩
          dsimp only [multiUnit]
          by_cases hji : j = i
          · subst hji; rw [if_pos rfl, hai1]
          · rw [if_neg hji, hother0 j hji]
        · right; right; right
          have hexj : ∃ j : Fin n, j ≠ i ∧ a j ≠ 0 := Classical.byContradiction fun h =>
            hother0 fun j hji => Classical.byContradiction fun hj0 => h ⟨j, hji, hj0⟩
          rcases hexj with ⟨j, hji, hj_ne⟩
          have haj1 : a j = 1 := by have := hpair_le i j (Ne.symm hji); omega
          have hother3 : ∀ k : Fin n, k ≠ i → k ≠ j → a k = 0 := by
            intro k hki hkj
            by_cases hk0 : a k = 0
            · exact hk0
            · have htriple : a i + a j + a k ≤ multiDeg a := by
                dsimp only [multiDeg]
                have hgen : ∀ l : List (Fin n), l.Nodup → i ∈ l → j ∈ l → k ∈ l →
                    a i + a j + a k ≤ (l.map a).foldr Nat.add 0 := by
                  intro l; induction l with
                  | nil => intro _ hi _ _; exact absurd hi List.not_mem_nil
                  | cons y ys ih =>
                    intro hnd hyi hyj hyk; rcases List.nodup_cons.mp hnd with ⟨_, hndys⟩
                    simp only [List.map_cons, List.foldr_cons, nat_add_eq]
                    have hp2 : ∀ (l : List (Fin n)), l.Nodup → ∀ u v : Fin n, u ≠ v → u ∈ l → v ∈ l →
                        a u + a v ≤ (l.map a).foldr Nat.add 0 := by
                      intro l; induction l with
                      | nil => intro _ _ _ _ hu; exact absurd hu List.not_mem_nil
                      | cons w ws ihw =>
                        intro hndw u v huv hu hv
                        rcases List.nodup_cons.mp hndw with ⟨_, hndws⟩
                        simp only [List.map_cons, List.foldr_cons, nat_add_eq]
                        have hm1 : ∀ (ls : List (Fin n)) (z : Fin n), z ∈ ls → a z ≤ (ls.map a).foldr Nat.add 0 := by
                          intro ls; induction ls with
                          | nil => intro z hz; exact absurd hz List.not_mem_nil
                          | cons q qs ihq =>
                            intro z hz; simp only [List.map_cons, List.foldr_cons, nat_add_eq]
                            cases List.mem_cons.mp hz with | inl h => subst h; omega | inr h => have := ihq z h; omega
                        cases List.mem_cons.mp hu with
                        | inl h1 => subst h1; have := hm1 ws v ((List.mem_cons.mp hv).resolve_left (Ne.symm huv)); omega
                        | inr h1 =>
                          cases List.mem_cons.mp hv with
                          | inl h2 => subst h2; have := hm1 ws u h1; omega
                          | inr h2 => have := ihw hndws u v huv h1 h2; omega
                    have hp2 := hp2 ys hndys
                    cases List.mem_cons.mp hyi with
                    | inl h1 =>
                      subst h1
                      have := hp2 j k (Ne.symm hkj) ((List.mem_cons.mp hyj).resolve_left hji)
                        ((List.mem_cons.mp hyk).resolve_left hki); omega
                    | inr h1 =>
                      cases List.mem_cons.mp hyj with
                      | inl h2 =>
                        subst h2
                        have := hp2 i k (Ne.symm hki) h1 ((List.mem_cons.mp hyk).resolve_left hkj); omega
                      | inr h2 =>
                        cases List.mem_cons.mp hyk with
                        | inl h3 => subst h3; have := hp2 i j (Ne.symm hji) h1 h2; omega
                        | inr h3 => have := ih hndys h1 h2 h3; omega
                exact hgen (List.finRange n) (List.nodup_finRange n)
                  (List.mem_finRange i) (List.mem_finRange j) (List.mem_finRange k)
              omega
          by_cases hlt : i.val < j.val
          · refine ⟨i, j, hlt, funext fun k => ?_⟩
            dsimp only [multiAdd, multiUnit]
            by_cases hki : k = i
            · subst hki; rw [if_pos rfl, if_neg (Ne.symm hji), hai1]
            · by_cases hkj : k = j
              · subst hkj; rw [if_neg hki, if_pos rfl, haj1]
              · rw [if_neg hki, if_neg hkj, hother3 k hki hkj]
          · have hlt' : j.val < i.val := by
              have hvalne : j.val ≠ i.val := fun h => hji (Fin.ext h)
              omega
            refine ⟨j, i, hlt', funext fun k => ?_⟩
            dsimp only [multiAdd, multiUnit]
            by_cases hkj : k = j
            · subst hkj; rw [if_pos rfl, if_neg hji, haj1]
            · by_cases hki : k = i
              · subst hki; rw [if_neg hkj, if_pos rfl, hai1]
              · rw [if_neg hkj, if_neg hki, hother3 k hki hkj]
  -- Explicit expansion of P(v) for any v
  let c0 := P.coeff (multiZero n)
  let c1 : Fin n → K.Carrier := fun i => P.coeff (multiUnit i)
  let c2 : Fin n → K.Carrier := fun i => P.coeff (multiScale 2 (multiUnit i))
  let c11 : Fin n → Fin n → K.Carrier := fun i j => P.coeff (multiAdd (multiUnit i) (multiUnit j))
  let pairs : List (Fin n × Fin n) :=
    (List.finRange n).flatMap fun i =>
      ((List.finRange n).filter fun j => decide (i.val < j.val)).map fun j => (i, j)
  let L : List (MultiIdx n) :=
    multiZero n ::
      (((List.finRange n).map fun i => multiUnit i) ++
       (((List.finRange n).map fun i => multiScale 2 (multiUnit i)) ++
        (pairs.map fun p => multiAdd (multiUnit p.1) (multiUnit p.2))))
  have hL_eval : ∀ v : Vec K n, mpolyEval K P v =
      K.add c0
        (K.add (fSum K ((List.finRange n).map fun i => K.mul (c1 i) (v i)))
          (K.add (fSum K ((List.finRange n).map fun i => K.mul (c2 i) (K.mul (v i) (v i))))
            (fSum K (pairs.map fun p => K.mul (c11 p.1 p.2) (K.mul (v p.1) (v p.2)))))) := by
    intro v
    have hL_nodup : L.Nodup := by
      -- Prove via pairwise disjointness by multiDeg and injectivity within each block
      have hnd_app : ∀ {α : Type} (l1 l2 : List α), l1.Nodup → l2.Nodup →
          (∀ x ∈ l1, x ∉ l2) → (l1 ++ l2).Nodup := by
        intro α l1 l2 h1 h2 hdisj
        induction l1 with
        | nil => exact h2
        | cons a as ih =>
          rcases List.nodup_cons.mp h1 with ⟨ha, has⟩
          refine List.nodup_cons.mpr ⟨fun hm => ?_, ih has fun x hx => hdisj x (List.mem_cons_of_mem a hx)⟩
          cases List.mem_append.mp hm with
          | inl h => exact ha h
          | inr h => exact hdisj a List.mem_cons_self h
      have hnd_map : ∀ {α β : Type} (f : α → β) (l : List α), l.Nodup →
          (∀ a b, a ∈ l → b ∈ l → f a = f b → a = b) → (l.map f).Nodup := by
        intro α β f l hnd hinj
        induction l with
        | nil => exact List.nodup_nil
        | cons a as ih =>
          rcases List.nodup_cons.mp hnd with ⟨ha, has⟩
          refine List.nodup_cons.mpr ⟨fun hm => ?_,
            ih has fun x y hx hy => hinj x y (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy)⟩
          rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
          exact ha ((hinj b a (List.mem_cons_of_mem a hb) List.mem_cons_self hba) ▸ hb)
      have hnd_u : ((List.finRange n).map fun i => multiUnit i).Nodup :=
        hnd_map _ _ (List.nodup_finRange n) fun i j _ _ h => by
          have := congrFun h i; dsimp only [multiUnit] at this; rw [if_pos rfl] at this
          by_cases hij : i = j; · exact hij
          · rw [if_neg hij] at this; omega
      have hnd_s : ((List.finRange n).map fun i => multiScale 2 (multiUnit i)).Nodup :=
        hnd_map _ _ (List.nodup_finRange n) fun i j _ _ h => by
          have := congrFun h i; dsimp only [multiScale, multiUnit] at this; rw [if_pos rfl] at this
          by_cases hij : i = j; · exact hij
          · rw [if_neg hij] at this; omega
      have hnd_pairs : pairs.Nodup := by
        dsimp only [pairs]
        have hgen : ∀ l : List (Fin n), l.Nodup →
            (l.flatMap fun i => ((List.finRange n).filter fun j => decide (i.val < j.val)).map fun j => (i, j)).Nodup := by
          intro l hnd
          induction l with
          | nil => exact List.nodup_nil
          | cons a as ih =>
            rcases List.nodup_cons.mp hnd with ⟨ha, has⟩
            rw [List.flatMap_cons]
            apply hnd_app
            · exact hnd_map _ _ (List.Pairwise.filter _ (List.nodup_finRange n)) fun x y _ _ h => (Prod.mk.inj h).2
            · exact ih has
            · intro p hp hm
              rcases List.mem_map.mp hp with ⟨j1, _, rfl⟩
              rcases List.mem_flatMap.mp hm with ⟨b, hb, hmb⟩
              rcases List.mem_map.mp hmb with ⟨j2, _, hpeq⟩
              exact ha ((Prod.mk.inj hpeq).1 ▸ hb)
        exact hgen (List.finRange n) (List.nodup_finRange n)
      have hnd_p : (pairs.map fun p => multiAdd (multiUnit p.1) (multiUnit p.2)).Nodup :=
        hnd_map _ _ hnd_pairs fun p q hp hq h => by
          have hp_lt : p.1.val < p.2.val := by
            dsimp only [pairs] at hp
            rcases List.mem_flatMap.mp hp with ⟨i, _, hm⟩
            rcases List.mem_map.mp hm with ⟨j, hj, hpq⟩
            rcases List.mem_filter.mp hj with ⟨_, hlt⟩
            rw [← hpq]; exact of_decide_eq_true hlt
          have hq_lt : q.1.val < q.2.val := by
            dsimp only [pairs] at hq
            rcases List.mem_flatMap.mp hq with ⟨i, _, hm⟩
            rcases List.mem_map.mp hm with ⟨j, hj, hpq⟩
            rcases List.mem_filter.mp hj with ⟨_, hlt⟩
            rw [← hpq]; exact of_decide_eq_true hlt
          have hp1_ne : p.1 ≠ p.2 := fun he => by have := congrArg Fin.val he; omega
          have hq1_ne : q.1 ≠ q.2 := fun he => by have := congrArg Fin.val he; omega
          have hval : ∀ k : Fin n, (multiAdd (multiUnit p.1) (multiUnit p.2) k ≠ 0) ↔ (k = p.1 ∨ k = p.2) := by
            intro k; dsimp only [multiAdd, multiUnit]
            by_cases h1 : k = p.1
            · subst h1; simp [hp1_ne]
            · by_cases h2 : k = p.2
              · subst h2; simp [h1]
              · simp [h1, h2]
          have hvalq : ∀ k : Fin n, (multiAdd (multiUnit q.1) (multiUnit q.2) k ≠ 0) ↔ (k = q.1 ∨ k = q.2) := by
            intro k; dsimp only [multiAdd, multiUnit]
            by_cases h1 : k = q.1
            · subst h1; simp [hq1_ne]
            · by_cases h2 : k = q.2
              · subst h2; simp [h1]
              · simp [h1, h2]
          have h1m : p.1 = q.1 ∨ p.1 = q.2 := (hvalq p.1).mp (by rw [← h]; exact (hval p.1).mpr (Or.inl rfl))
          have h2m : p.2 = q.1 ∨ p.2 = q.2 := (hvalq p.2).mp (by rw [← h]; exact (hval p.2).mpr (Or.inr rfl))
          cases h1m with
          | inl h11 =>
            cases h2m with
            | inl h21 => exact absurd (h11.trans h21.symm) hp1_ne
            | inr h22 => exact Prod.ext h11 h22
          | inr h12 =>
            cases h2m with
            | inl h21 =>
              have h1v := congrArg Fin.val h12
              have h2v := congrArg Fin.val h21
              omega
            | inr h22 => exact absurd (h12.trans h22.symm) hp1_ne
      have hnd_sp : (((List.finRange n).map fun i => multiScale 2 (multiUnit i)) ++
          (pairs.map fun p => multiAdd (multiUnit p.1) (multiUnit p.2))).Nodup := by
        apply hnd_app _ _ hnd_s hnd_p
        intro a ha hm
        rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
        rcases List.mem_map.mp hm with ⟨p, hp, hpeq⟩
        have hp_lt : p.1.val < p.2.val := by
          dsimp only [pairs] at hp
          rcases List.mem_flatMap.mp hp with ⟨u, _, hmu⟩
          rcases List.mem_map.mp hmu with ⟨w, hw, hpq⟩
          rw [← hpq]; exact of_decide_eq_true (List.mem_filter.mp hw).2
        have hp12 : p.1 ≠ p.2 := fun he => by have := congrArg Fin.val he; omega
        have hi := congrFun hpeq i
        dsimp only [multiScale, multiAdd, multiUnit] at hi
        rw [if_pos rfl] at hi
        by_cases h1 : i = p.1
        · subst h1; rw [if_pos rfl, if_neg hp12] at hi; omega
        · by_cases h2 : i = p.2
          · subst h2; rw [if_neg h1, if_pos rfl] at hi; omega
          · rw [if_neg h1, if_neg h2] at hi; omega
      have hnd_usp : (((List.finRange n).map fun i => multiUnit i) ++
          (((List.finRange n).map fun i => multiScale 2 (multiUnit i)) ++
           (pairs.map fun p => multiAdd (multiUnit p.1) (multiUnit p.2)))).Nodup := by
        apply hnd_app _ _ hnd_u hnd_sp
        intro a ha hm
        rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
        have hd1 : multiDeg (multiUnit i) = 1 := by
          have : multiUnit i = multiScale 1 (multiUnit i) := funext fun j => by dsimp only [multiScale]; omega
          rw [this]; exact multiDeg_scale_unit 1 i
        cases List.mem_append.mp hm with
        | inl hs =>
          rcases List.mem_map.mp hs with ⟨j, _, hj⟩
          rw [← hj, multiDeg_scale_unit] at hd1; omega
        | inr hp =>
          rcases List.mem_map.mp hp with ⟨p, _, hpq⟩
          have hd2 : multiDeg (multiAdd (multiUnit p.1) (multiUnit p.2)) = 2 := by
            rw [multiDeg_add]
            have h1 : multiDeg (multiUnit p.1) = 1 := by
              have : multiUnit p.1 = multiScale 1 (multiUnit p.1) := funext fun j => by dsimp only [multiScale]; omega
              rw [this]; exact multiDeg_scale_unit 1 p.1
            have h2 : multiDeg (multiUnit p.2) = 1 := by
              have : multiUnit p.2 = multiScale 1 (multiUnit p.2) := funext fun j => by dsimp only [multiScale]; omega
              rw [this]; exact multiDeg_scale_unit 1 p.2
            omega
          rw [← hpq, hd2] at hd1; omega
      refine List.nodup_cons.mpr ⟨fun hm => ?_, hnd_usp⟩
      have hd0 : multiDeg (multiZero n) = 0 := multiDeg_zero n
      cases List.mem_append.mp hm with
      | inl hu =>
        rcases List.mem_map.mp hu with ⟨i, _, hi⟩
        have : multiUnit i = multiScale 1 (multiUnit i) := funext fun j => by dsimp only [multiScale]; omega
        rw [← hi, this, multiDeg_scale_unit] at hd0; omega
      | inr hsp =>
        cases List.mem_append.mp hsp with
        | inl hs =>
          rcases List.mem_map.mp hs with ⟨i, _, hi⟩
          rw [← hi, multiDeg_scale_unit] at hd0; omega
        | inr hp =>
          rcases List.mem_map.mp hp with ⟨p, _, hpq⟩
          rw [← hpq, multiDeg_add] at hd0
          have h1 : multiDeg (multiUnit p.1) = 1 := by
            have : multiUnit p.1 = multiScale 1 (multiUnit p.1) := funext fun j => by dsimp only [multiScale]; omega
            rw [this]; exact multiDeg_scale_unit 1 p.1
          omega
    have hL_sub : ∀ a : MultiIdx n, P.coeff a ≠ K.zero → a ∈ L := by
      intro a ha
      dsimp only [L]
      rcases hclass2 a ha with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)))
      · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl
          (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)))))
      · refine List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr ?_))))
        refine List.mem_map.mpr ⟨(i, j), ?_, rfl⟩
        dsimp only [pairs]
        exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
          List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hij⟩, rfl⟩⟩
    have hfSum_app : ∀ {α : Type} (l1 l2 : List α) (f : α → K.Carrier),
        fSum K ((l1 ++ l2).map f) = K.add (fSum K (l1.map f)) (fSum K (l2.map f)) := by
      intro α l1 l2 f
      induction l1 with
      | nil => simp only [List.nil_append, List.map_nil, fSum, K.zero_add]
      | cons a as ih => simp only [List.cons_append, List.map_cons, fSum, ih, K.add_assoc]
    rw [mpolyEval_superset K P L hL_nodup hL_sub v]
    dsimp only [L]
    simp only [List.map_cons, fSum]
    rw [monEval_zero, k_mul_one, hfSum_app, hfSum_app, List.map_map, List.map_map, List.map_map]
    apply congrArg (K.add c0)
    congr 1
    · apply k_fSum_map_congr; intro i _; dsimp only [Function.comp_def]; rw [monEval_unit]
    · congr 1
      · apply k_fSum_map_congr; intro i _; dsimp only [Function.comp_def]
        rw [monEval_scale]; simp only [fPow, k_mul_one]; rfl
      · apply k_fSum_map_congr; intro p _; dsimp only [Function.comp_def]
        rw [monEval_add, monEval_unit, monEval_unit]
  -- Extract coefficients using 0, e_i, -e_i, e_i + e_j
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have heval_zero : mpolyEval K P (fun _ => K.zero) = c0 := by
    rw [hL_eval]
    have h1 : fSum K ((List.finRange n).map fun i => K.mul (c1 i) K.zero) = K.zero :=
      k_fSum_map_zero K _ _ fun _ _ => k_mul_zero K _
    have h2 : fSum K ((List.finRange n).map fun i => K.mul (c2 i) (K.mul K.zero K.zero)) = K.zero :=
      k_fSum_map_zero K _ _ fun _ _ => by rw [k_mul_zero, k_mul_zero]
    have h3 : fSum K (pairs.map fun p => K.mul (c11 p.1 p.2) (K.mul K.zero K.zero)) = K.zero :=
      k_fSum_map_zero K _ _ fun _ _ => by rw [k_mul_zero, k_mul_zero]
    rw [h1, h2, h3, K.zero_add, K.zero_add, k_add_zero]
  have heval_eb : ∀ (i : Fin n) (s : K.Carrier),
      mpolyEval K P (fun k => if k = i then s else K.zero) =
        K.add c0 (K.add (K.mul (c1 i) s) (K.mul (c2 i) (K.mul s s))) := by
    intro i s
    rw [hL_eval]
    have h1 : fSum K ((List.finRange n).map fun k => K.mul (c1 k) (if k = i then s else K.zero)) =
        K.mul (c1 i) s := by
      rw [k_fSum_single K (List.finRange n) (List.nodup_finRange n) i (List.mem_finRange i)]
      · rw [if_pos rfl]
      · intro k _ hki; rw [if_neg hki, k_mul_zero]
    have h2 : fSum K ((List.finRange n).map fun k =>
          K.mul (c2 k) (K.mul (if k = i then s else K.zero) (if k = i then s else K.zero))) =
        K.mul (c2 i) (K.mul s s) := by
      rw [k_fSum_single K (List.finRange n) (List.nodup_finRange n) i (List.mem_finRange i)]
      · rw [if_pos rfl]
      · intro k _ hki; rw [if_neg hki, k_mul_zero, k_mul_zero]
    have h3 : fSum K (pairs.map fun p =>
          K.mul (c11 p.1 p.2) (K.mul (if p.1 = i then s else K.zero) (if p.2 = i then s else K.zero))) = K.zero := by
      apply k_fSum_map_zero; intro p hp
      have hp_lt : p.1.val < p.2.val := by
        dsimp only [pairs] at hp
        rcases List.mem_flatMap.mp hp with ⟨u, _, hmu⟩
        rcases List.mem_map.mp hmu with ⟨w, hw, hpq⟩
        rw [← hpq]; exact of_decide_eq_true (List.mem_filter.mp hw).2
      by_cases h1 : p.1 = i
      · have h2 : p.2 ≠ i := fun h => by have := congrArg Fin.val (h1.trans h.symm); omega
        rw [if_pos h1, if_neg h2, k_mul_zero, k_mul_zero]
      · rw [if_neg h1, k_zero_mul, k_mul_zero]
    rw [h1, h2, h3, k_add_zero]
  have hswap_eb : ∀ (i : Fin n) (s : K.Carrier),
      mpolyEval K P (fun k => if k = i then s else K.zero) =
      mpolyEval K P (fun k => if k = i0 then s else K.zero) := by
    intro i s
    have hvec : matVecMul K (swapMat K n i0 i) (fun k => if k = i0 then s else K.zero) =
        (fun k => if k = i then s else K.zero) := by
      funext k; rw [swapMat_mul_vec]
      by_cases hk0 : k = i0
      · subst hk0
        by_cases hi : i0 = i
        · subst hi; simp only [↓reduceIte]
        · rw [if_pos rfl, if_neg (Ne.symm hi), if_neg hi]
      · by_cases hki : k = i
        · subst hki; rw [if_neg hk0, if_pos rfl, if_pos rfl, if_pos rfl]
        · rw [if_neg hk0, if_neg hki, if_neg hk0, if_neg hki]
    rw [← hvec]
    exact hSn (swapMat K n i0 i) (swapMat_isSn K i0 i) _
  have hc1_eq : ∀ i : Fin n, c1 i = c1 i0 := by
    intro i
    have hp := hswap_eb i K.one
    have hm := hswap_eb i (K.neg K.one)
    rw [heval_eb i K.one, heval_eb i0 K.one, k_mul_one, k_mul_one, k_mul_one, k_mul_one, k_mul_one] at hp
    rw [heval_eb i (K.neg K.one), heval_eb i0 (K.neg K.one),
        k_mul_neg, k_mul_one, k_mul_neg, k_mul_one,
        k_neg_neg, k_mul_one, k_mul_one] at hm
    have hp' := k_add_left_cancel K hp
    have hm' := k_add_left_cancel K hm
    have hdiff : K.add (K.add (c1 i) (c2 i)) (K.neg (K.add (K.neg (c1 i)) (c2 i))) = K.add (K.add (c1 i0) (c2 i0)) (K.neg (K.add (K.neg (c1 i0)) (c2 i0))) := by rw [hp', hm', k_mul_neg, k_mul_one]
    have hsimp : ∀ a b : K.Carrier,
        K.add (K.add a b) (K.neg (K.add (K.neg a) b)) = K.mul (K.add K.one K.one) a := by
      intro a b
      rw [k_neg_add, k_neg_neg, K.add_assoc a b, ← K.add_assoc b a, K.add_comm b a,
          K.add_assoc a b, k_add_right_neg, k_add_zero,
          k_right_distrib, K.one_mul]
    rw [hsimp, hsimp] at hdiff
    exact k_mul_left_cancel K (k_two_ne_zero K) hdiff
  have hc2_eq : ∀ i : Fin n, c2 i = c2 i0 := by
    intro i
    have hp := hswap_eb i K.one
    rw [heval_eb i K.one, heval_eb i0 K.one, k_mul_one, k_mul_one, k_mul_one, k_mul_one, k_mul_one,
        hc1_eq i] at hp
    exact k_add_left_cancel K (k_add_left_cancel K hp)
  have heval_pair : ∀ u w : Fin n, u.val < w.val →
      mpolyEval K P (fun k => if k = u ∨ k = w then K.one else K.zero) =
        K.add c0 (K.add (K.add (c1 i0) (c1 i0)) (K.add (K.add (c2 i0) (c2 i0)) (c11 u w))) := by
    intro u w huw
    have huw_ne : u ≠ w := fun h => by have := congrArg Fin.val h; omega
    rw [hL_eval]
    have h1 : fSum K ((List.finRange n).map fun k =>
          K.mul (c1 k) (if k = u ∨ k = w then K.one else K.zero)) = K.add (c1 i0) (c1 i0) := by
      have hsplit : ∀ k : Fin n, K.mul (c1 k) (if k = u ∨ k = w then K.one else K.zero) =
          K.add (if k = u then c1 i0 else K.zero) (if k = w then c1 i0 else K.zero) := by
        intro k; rw [hc1_eq k]
        by_cases hku : k = u
        · subst hku; rw [if_pos (Or.inl rfl), if_pos rfl, if_neg huw_ne, k_mul_one, k_add_zero]
        · by_cases hkw : k = w
          · subst hkw; rw [if_pos (Or.inr rfl), if_neg hku, if_pos rfl, k_mul_one, K.zero_add]
          · rw [if_neg (by intro h; cases h with | inl h1 => exact hku h1 | inr h2 => exact hkw h2),
                if_neg hku, if_neg hkw, k_mul_zero, K.zero_add]
      rw [k_fSum_map_congr K _ _ _ (fun k _ => hsplit k), k_fSum_map_add]
      rw [k_fSum_single K (List.finRange n) (List.nodup_finRange n) u (List.mem_finRange u) _ (fun k _ h => if_neg h),
          k_fSum_single K (List.finRange n) (List.nodup_finRange n) w (List.mem_finRange w) _ (fun k _ h => if_neg h)]
      rw [if_pos rfl, if_pos rfl]
    have h2 : fSum K ((List.finRange n).map fun k =>
          K.mul (c2 k) (K.mul (if k = u ∨ k = w then K.one else K.zero) (if k = u ∨ k = w then K.one else K.zero))) =
        K.add (c2 i0) (c2 i0) := by
      have hsplit : ∀ k : Fin n,
          K.mul (c2 k) (K.mul (if k = u ∨ k = w then K.one else K.zero) (if k = u ∨ k = w then K.one else K.zero)) =
          K.add (if k = u then c2 i0 else K.zero) (if k = w then c2 i0 else K.zero) := by
        intro k; rw [hc2_eq k]
        by_cases hku : k = u
        · subst hku; rw [if_pos (Or.inl rfl), if_pos rfl, if_neg huw_ne, K.one_mul, k_mul_one, k_add_zero]
        · by_cases hkw : k = w
          · subst hkw; rw [if_pos (Or.inr rfl), if_neg hku, if_pos rfl, K.one_mul, k_mul_one, K.zero_add]
          · rw [if_neg (by intro h; cases h with | inl h1 => exact hku h1 | inr h2 => exact hkw h2),
                if_neg hku, if_neg hkw, k_mul_zero, k_mul_zero, K.zero_add]
      rw [k_fSum_map_congr K _ _ _ (fun k _ => hsplit k), k_fSum_map_add]
      rw [k_fSum_single K (List.finRange n) (List.nodup_finRange n) u (List.mem_finRange u) _ (fun k _ h => if_neg h),
          k_fSum_single K (List.finRange n) (List.nodup_finRange n) w (List.mem_finRange w) _ (fun k _ h => if_neg h)]
      rw [if_pos rfl, if_pos rfl]
    have hnd_pairs : pairs.Nodup := by
      dsimp only [pairs]
      have hnd_app : ∀ {α : Type} (l1 l2 : List α), l1.Nodup → l2.Nodup →
          (∀ y ∈ l1, y ∉ l2) → (l1 ++ l2).Nodup := by
        intro α l1 l2 h1 h2 hdisj; induction l1 with
        | nil => exact h2
        | cons a as ih =>
          rcases List.nodup_cons.mp h1 with ⟨ha, has⟩
          refine List.nodup_cons.mpr ⟨fun hm => (List.mem_append.mp hm).elim ha (hdisj a List.mem_cons_self),
            ih has fun y hy => hdisj y (List.mem_cons_of_mem a hy)⟩
      have hnd_map : ∀ {α β : Type} (f : α → β) (l : List α), l.Nodup →
          (∀ a b, f a = f b → a = b) → (l.map f).Nodup := by
        intro α β f l hnd hinj; induction l with
        | nil => exact List.nodup_nil
        | cons a as ih =>
          rcases List.nodup_cons.mp hnd with ⟨ha, has⟩
          refine List.nodup_cons.mpr ⟨fun hm => ?_, ih has⟩
          rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
          exact ha ((hinj b a hba) ▸ hb)
      have hgen : ∀ l : List (Fin n), l.Nodup →
          (l.flatMap fun i => ((List.finRange n).filter fun j => decide (i.val < j.val)).map fun j => (i, j)).Nodup := by
        intro l hnd; induction l with
        | nil => exact List.nodup_nil
        | cons a as ih =>
          rcases List.nodup_cons.mp hnd with ⟨ha, has⟩
          rw [List.flatMap_cons]
          apply hnd_app
          · exact hnd_map _ _ (List.Pairwise.filter _ (List.nodup_finRange n)) fun _ _ h => (Prod.mk.inj h).2
          · exact ih has
          · intro p hp hm
            rcases List.mem_map.mp hp with ⟨_, _, rfl⟩
            rcases List.mem_flatMap.mp hm with ⟨b, hb, hmb⟩
            rcases List.mem_map.mp hmb with ⟨_, _, hpeq⟩
            exact ha ((Prod.mk.inj hpeq).1 ▸ hb)
      exact hgen (List.finRange n) (List.nodup_finRange n)
    have huw_mem : (u, w) ∈ pairs := by
      dsimp only [pairs]
      exact List.mem_flatMap.mpr ⟨u, List.mem_finRange u,
        List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨List.mem_finRange w, decide_eq_true huw⟩, rfl⟩⟩
    have h3 : fSum K (pairs.map fun p =>
          K.mul (c11 p.1 p.2) (K.mul (if p.1 = u ∨ p.1 = w then K.one else K.zero)
                                     (if p.2 = u ∨ p.2 = w then K.one else K.zero))) = c11 u w := by
      rw [k_fSum_single K pairs hnd_pairs (u, w) huw_mem]
      · rw [if_pos (Or.inl rfl), if_pos (Or.inr rfl), K.one_mul, k_mul_one]
      · intro p hp hpne
        have hp_lt : p.1.val < p.2.val := by
          dsimp only [pairs] at hp
          rcases List.mem_flatMap.mp hp with ⟨a, _, hma⟩
          rcases List.mem_map.mp hma with ⟨b, hb, hpq⟩
          rw [← hpq]; exact of_decide_eq_true (List.mem_filter.mp hb).2
        by_cases h1 : p.1 = u ∨ p.1 = w
        · by_cases h2 : p.2 = u ∨ p.2 = w
          · rcases h1 with h1u | h1w <;> rcases h2 with h2u | h2w
            · have := congrArg Fin.val (h1u.trans h2u.symm); omega
            · exact absurd (Prod.ext h1u h2w) hpne
            · have h1v := congrArg Fin.val h1w; have h2v := congrArg Fin.val h2u; omega
            · have := congrArg Fin.val (h1w.trans h2w.symm); omega
          · rw [if_neg h2, k_mul_zero, k_mul_zero]
        · rw [if_neg h1, k_zero_mul, k_mul_zero]
    rw [h1, h2, h3]
  have hc11_eq : ∀ u w : Fin n, u.val < w.val → c11 u w = c11 i0 i1 := by
    intro u w huw
    -- Move {i0, i1} to {u, w} using at most 2 transpositions
    have hstep_swap : ∀ (a b p q : Fin n),
        p ≠ q →
        (let sw : Fin n → Fin n := fun k => if k = a then b else if k = b then a else k
         mpolyEval K P (fun k => if k = sw p ∨ k = sw q then K.one else K.zero) =
         mpolyEval K P (fun k => if k = p ∨ k = q then K.one else K.zero)) := by
      intro a b p q _
      let sw : Fin n → Fin n := fun k => if k = a then b else if k = b then a else k
      have hsw_inv : ∀ k, sw (sw k) = k := fun k => by
        dsimp only [sw]
        by_cases hka : k = a
        · subst hka; by_cases hab : b = k
          · subst hab; simp
          · rw [if_pos rfl, if_neg hab, if_pos rfl]
        · by_cases hkb : k = b
          · subst hkb; rw [if_neg hka, if_pos rfl, if_pos rfl]
          · rw [if_neg hka, if_neg hkb, if_neg hka, if_neg hkb]
      have hvec : matVecMul K (swapMat K n a b) (fun k => if k = p ∨ k = q then K.one else K.zero) =
          (fun k => if k = sw p ∨ k = sw q then K.one else K.zero) := by
        funext k; rw [swapMat_mul_vec]
        change (if sw k = p ∨ sw k = q then K.one else K.zero) = _
        have hiff : (sw k = p ∨ sw k = q) ↔ (k = sw p ∨ k = sw q) := by
          constructor
          · rintro (h | h)
            · left; rw [← h, hsw_inv]
            · right; rw [← h, hsw_inv]
          · rintro (h | h)
            · left; rw [h, hsw_inv]
            · right; rw [h, hsw_inv]
        by_cases h : k = sw p ∨ k = sw q
        · rw [if_pos (hiff.mpr h), if_pos h]
        · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
      dsimp only [sw]; rw [← hvec]
      exact hSn (swapMat K n a b) (swapMat_isSn K a b) _
    have huw_ne : u ≠ w := fun h => by have := congrArg Fin.val h; omega
    have h01_ne : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp only [i0, i1] at this; omega
    have heq_eval : mpolyEval K P (fun k => if k = u ∨ k = w then K.one else K.zero) =
        mpolyEval K P (fun k => if k = i0 ∨ k = i1 then K.one else K.zero) := by
      by_cases hu0 : u = i0
      · subst hu0
        have h1 := hstep_swap i1 w i0 i1 h01_ne
        dsimp only at h1
        have hw0 : w ≠ i0 := Ne.symm huw_ne
        simp only [h01_ne, Ne.symm hw0, ↓reduceIte] at h1
        exact h1
      · by_cases hu1 : u = i1
        · subst hu1
          have h1 := hstep_swap i0 w i0 i1 h01_ne
          dsimp only at h1
          have hw1 : w ≠ i1 := Ne.symm huw_ne
          simp only [Ne.symm h01_ne, Ne.symm hw1, ↓reduceIte] at h1
          have hcomm : (fun k : Fin n => if k = w ∨ k = i1 then K.one else K.zero) =
              (fun k : Fin n => if k = i1 ∨ k = w then K.one else K.zero) := by
            funext k; by_cases hkw : k = w <;> by_cases hk1 : k = i1 <;> simp [hkw, hk1]
          rw [hcomm] at h1; exact h1
        · -- u ∉ {i0, i1}: first swap i0 <-> u, giving {u, i1}; then swap i1 <-> w (note w ≠ u and w ≠ i0 since i0.val = 0 < u.val < w.val)
          have hw0 : w ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp only [i0] at this; omega
          have h1 := hstep_swap i0 u i0 i1 h01_ne
          dsimp only at h1
          simp only [Ne.symm h01_ne, Ne.symm hu1, ↓reduceIte] at h1
          have h2 := hstep_swap i1 w u i1 hu1
          dsimp only at h2
          simp only [hu1, huw_ne, ↓reduceIte] at h2
          exact h2.trans h1
    rw [heval_pair u w huw, heval_pair i0 i1 (by dsimp only [i0, i1]; omega)] at heq_eval
    exact k_add_left_cancel K (k_add_left_cancel K (k_add_left_cancel K heq_eval))
  -- Now on H_{n-1}: ∑ v_i = 0 and 2 * ∑_{i<j} v_i v_j = - ∑ v_i^2
  have h2pairs : ∀ v : Vec K n, OnReflectionHyperplane K v →
      K.mul (K.add K.one K.one) (fSum K (pairs.map fun p => K.mul (v p.1) (v p.2))) =
        K.neg (fSum K ((List.finRange n).map fun i => K.mul (v i) (v i))) := by
    intro v hv
    have hsq0 : K.mul (fSum K ((List.finRange n).map v)) (fSum K ((List.finRange n).map v)) = K.zero := by
      rw [hv, k_zero_mul]
    have hexpand : K.mul (fSum K ((List.finRange n).map v)) (fSum K ((List.finRange n).map v)) =
        fSum K ((List.finRange n).map fun i => fSum K ((List.finRange n).map fun j => K.mul (v i) (v j))) := by
      rw [← k_fSum_map_mul_right]
      apply k_fSum_map_congr; intro i _
      exact (k_fSum_map_mul_left K (List.finRange n) (v i) v).symm
    have hsplit_ij : ∀ i : Fin n, fSum K ((List.finRange n).map fun j => K.mul (v i) (v j)) =
        K.add (K.mul (v i) (v i))
          (K.add (fSum K ((List.finRange n).map fun j => if i.val < j.val then K.mul (v i) (v j) else K.zero))
                 (fSum K ((List.finRange n).map fun j => if j.val < i.val then K.mul (v i) (v j) else K.zero))) := by
      intro i
      have hdiag : K.mul (v i) (v i) =
          fSum K ((List.finRange n).map fun j => if j = i then K.mul (v i) (v j) else K.zero) := by
        rw [k_fSum_single K (List.finRange n) (List.nodup_finRange n) i (List.mem_finRange i)]
        · rw [if_pos rfl]
        · intro j _ hji; rw [if_neg hji]
      rw [hdiag, ← k_fSum_map_add, ← k_fSum_map_add]
      apply k_fSum_map_congr; intro j _
      by_cases hji : j = i
      · subst hji; rw [if_pos rfl, if_neg (Nat.lt_irrefl _), K.zero_add, k_add_zero]
      · by_cases hlt : i.val < j.val
        · have hnotgt : ¬(j.val < i.val) := by omega
          rw [if_neg hji, if_pos hlt, if_neg hnotgt, k_add_zero, K.zero_add]
        · have hgt : j.val < i.val := by have : j.val ≠ i.val := fun h => hji (Fin.ext h); omega
          rw [if_neg hji, if_neg hlt, if_pos hgt, K.zero_add, K.zero_add]
    have hupper_eq : fSum K ((List.finRange n).map fun i =>
          fSum K ((List.finRange n).map fun j => if i.val < j.val then K.mul (v i) (v j) else K.zero)) =
        fSum K (pairs.map fun p => K.mul (v p.1) (v p.2)) := by
      dsimp only [pairs]
      have hfSum_flat : ∀ {α β : Type} (la : List α) (g : α → List β) (f : β → K.Carrier),
          fSum K ((la.flatMap g).map f) = fSum K (la.map fun a => fSum K ((g a).map f)) := by
        intro α β la g f
        induction la with
        | nil => rfl
        | cons a as ih =>
          rw [List.flatMap_cons, List.map_append]
          have happ : ∀ (l1 l2 : List K.Carrier), fSum K (l1 ++ l2) = K.add (fSum K l1) (fSum K l2) := by
            intro l1 l2; induction l1 with
            | nil => simp only [List.nil_append, fSum, K.zero_add]
            | cons x xs ih1 => simp only [List.cons_append, fSum, ih1, K.add_assoc]
          rw [happ, ih]; rfl
      rw [hfSum_flat]
      apply k_fSum_map_congr; intro i _
      rw [List.map_map]
      have hfilt : ∀ (l : List (Fin n)),
          fSum K ((l.filter fun j => decide (i.val < j.val)).map fun j => K.mul (v i) (v j)) =
          fSum K (l.map fun j => if i.val < j.val then K.mul (v i) (v j) else K.zero) := by
        intro l; induction l with
        | nil => rfl
        | cons j js ih =>
          rw [List.filter_cons]
          by_cases hlt : i.val < j.val
          · rw [decide_eq_true hlt, if_pos rfl, List.map_cons, List.map_cons, fSum, fSum, if_pos hlt, ih]
          · rw [decide_eq_false hlt, if_neg Bool.false_ne_true, List.map_cons, fSum, if_neg hlt, K.zero_add, ih]
      exact (hfilt (List.finRange n)).symm
    have hlower_eq : fSum K ((List.finRange n).map fun i =>
          fSum K ((List.finRange n).map fun j => if j.val < i.val then K.mul (v i) (v j) else K.zero)) =
        fSum K (pairs.map fun p => K.mul (v p.1) (v p.2)) := by
      rw [k_fSum_swap, ← hupper_eq]
      apply k_fSum_map_congr; intro j _
      apply k_fSum_map_congr; intro i _
      by_cases hlt : j.val < i.val
      · rw [if_pos hlt, if_pos hlt, K.mul_comm]
      · rw [if_neg hlt, if_neg hlt]
    rw [hexpand, k_fSum_map_congr K _ _ _ (fun i _ => hsplit_ij i),
        k_fSum_map_add, k_fSum_map_add, hupper_eq, hlower_eq] at hsq0
    have h2eq : K.add (fSum K (pairs.map fun p => K.mul (v p.1) (v p.2)))
        (fSum K (pairs.map fun p => K.mul (v p.1) (v p.2))) =
        K.mul (K.add K.one K.one) (fSum K (pairs.map fun p => K.mul (v p.1) (v p.2))) := by
      rw [k_right_distrib, K.one_mul]
    rw [h2eq] at hsq0
    exact k_neg_eq_of_add_eq_zero K hsq0
  have hH_eval : ∀ v : Vec K n, OnReflectionHyperplane K v →
      mpolyEval K P v =
        K.add c0
          (K.mul (K.add (c2 i0) (K.neg (K.mul (c11 i0 i1) (K.inv (K.add K.one K.one)))))
                 (fSum K ((List.finRange n).map fun i => K.mul (v i) (v i)))) := by
    intro v hv
    rw [hL_eval v]
    have h1 : fSum K ((List.finRange n).map fun i => K.mul (c1 i) (v i)) = K.zero := by
      rw [k_fSum_map_congr K _ _ (fun i => K.mul (c1 i0) (v i)) (fun i _ => by rw [hc1_eq i]),
          k_fSum_map_mul_left, hv, k_mul_zero]
    have h2 : fSum K ((List.finRange n).map fun i => K.mul (c2 i) (K.mul (v i) (v i))) =
        K.mul (c2 i0) (fSum K ((List.finRange n).map fun i => K.mul (v i) (v i))) := by
      rw [k_fSum_map_congr K _ _ (fun i => K.mul (c2 i0) (K.mul (v i) (v i))) (fun i _ => by rw [hc2_eq i]),
          k_fSum_map_mul_left]
    have h3 : fSum K (pairs.map fun p => K.mul (c11 p.1 p.2) (K.mul (v p.1) (v p.2))) =
        K.mul (c11 i0 i1) (fSum K (pairs.map fun p => K.mul (v p.1) (v p.2))) := by
      rw [k_fSum_map_congr K pairs _ (fun p => K.mul (c11 i0 i1) (K.mul (v p.1) (v p.2))) (fun p hp => by
        have hp_lt : p.1.val < p.2.val := by
          dsimp only [pairs] at hp
          rcases List.mem_flatMap.mp hp with ⟨a, _, hma⟩
          rcases List.mem_map.mp hma with ⟨b, hb, hpq⟩
          rw [← hpq]; exact of_decide_eq_true (List.mem_filter.mp hb).2
        rw [hc11_eq p.1 p.2 hp_lt]), k_fSum_map_mul_left]
    have hp_val : fSum K (pairs.map fun p => K.mul (v p.1) (v p.2)) =
        K.neg (K.mul (K.inv (K.add K.one K.one)) (fSum K ((List.finRange n).map fun i => K.mul (v i) (v i)))) := by
      have h := congrArg (K.mul (K.inv (K.add K.one K.one))) (h2pairs v hv)
      rw [← K.mul_assoc, k_inv_mul_cancel K (k_two_ne_zero K), K.one_mul, k_mul_neg] at h
      exact h
    rw [h1, K.zero_add, h2, h3, hp_val, k_mul_neg, ← K.mul_assoc,
        k_right_distrib, k_neg_mul]
  rw [hH_eval (matVecMul K A x) (hH x hx), hH_eval x hx, orthog_preserves_normSq K hA x]

private theorem matNegId_witness (K : OrderedFieldK) {n : Nat} (hn : 1 ≤ n) :
    IsOrthogonal K (matNegId K n) ∧
    (∀ x : Vec K n, OnReflectionHyperplane K x → OnReflectionHyperplane K (matVecMul K (matNegId K n) x)) ∧
    ¬ IsSnMatrix K (matNegId K n) := by
  have htr : matTrans (matNegId K n) = matNegId K n := by
    funext i j; dsimp only [matTrans, matNegId]
    by_cases h : i = j
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]
  have hsq : matMul K (matNegId K n) (matNegId K n) = matId K n := by
    funext i j; dsimp only [matMul, matNegId, matId]
    rw [k_fSum_single K (List.finRange n) (List.nodup_finRange n) i (List.mem_finRange i)]
    · rw [if_pos rfl]
      by_cases hij : i = j
      · rw [if_pos hij, if_pos hij, k_neg_mul_neg, K.one_mul]
      · rw [if_neg hij, if_neg hij, k_mul_zero]
    · intro k _ hki; rw [if_neg (Ne.symm hki), k_zero_mul]
  refine ⟨⟨by rw [htr]; exact hsq, by rw [htr]; exact hsq⟩, ?_, ?_⟩
  · intro x hx
    dsimp only [OnReflectionHyperplane] at hx ⊢
    have hnegx : ∀ i : Fin n, matVecMul K (matNegId K n) x i = K.neg (x i) := fun i => by
      dsimp only [matVecMul, matNegId]
      rw [k_fSum_single K (List.finRange n) (List.nodup_finRange n) i (List.mem_finRange i)]
      · rw [if_pos rfl, k_neg_one_mul]
      · intro j _ hji; rw [if_neg (Ne.symm hji), k_zero_mul]
    rw [k_fSum_map_congr K _ _ _ (fun i _ => hnegx i), k_fSum_map_neg, hx, k_neg_zero]
  · intro hsn
    have h00 := hsn.2 ⟨0, by omega⟩ ⟨0, by omega⟩
    dsimp only [matNegId] at h00
    rw [if_pos rfl] at h00
    cases h00 with
    | inl h0 =>
      have := congrArg K.neg h0; rw [k_neg_neg, k_neg_zero] at this
      exact K.one_ne_zero this
    | inr h1 => exact k_neg_one_ne_one K h1

private theorem fermatCubic_sym_iff (K : OrderedFieldK) {n : Nat}
    {A : Mat K n} (hA : IsOrthogonal K A) :
    IsPolySym K (fermatCubic K n) A ↔ IsSnMatrix K A := by
  have heval : ∀ x : Vec K n, mpolyEval K (fermatCubic K n) x =
      fSum K ((List.finRange n).map fun i => fPow K (x i) 3) :=
    fun x => mpolyEval_powerSum K (by omega) x
  constructor
  · intro hsym
    refine ⟨hA, fun i j => ?_⟩
    have hj := hsym (basisVec K j)
    rw [heval, heval] at hj
    have hl : fSum K ((List.finRange n).map fun k => fPow K (matVecMul K A (basisVec K j) k) 3) =
        fSum K ((List.finRange n).map fun k => fPow K (A k j) 3) :=
      k_fSum_map_congr K _ _ _ fun k _ => by rw [matVecMul_basis]
    have hr : fSum K ((List.finRange n).map fun k => fPow K (basisVec K j k) 3) = K.one := by
      rw [k_fSum_single K (List.finRange n) (List.nodup_finRange n) j (List.mem_finRange j)]
      · dsimp only [basisVec]; rw [if_pos rfl, k_fPow_one]
      · intro k _ hkj; dsimp only [basisVec]; rw [if_neg hkj]; exact k_fPow_zero_pos K 3 (by omega)
    rw [hl, hr] at hj
    have hdiff_sum : fSum K ((List.finRange n).map fun k =>
        K.add (K.mul (A k j) (A k j)) (K.neg (fPow K (A k j) 3))) = K.zero := by
      rw [k_fSum_map_add, k_fSum_map_neg, orthog_col_normSq K hA j, hj, k_add_right_neg]
    have hnn : ∀ k ∈ List.finRange n,
        K.le K.zero (K.add (K.mul (A k j) (A k j)) (K.neg (fPow K (A k j) 3))) := by
      intro k _
      have hle1 : K.le (A k j) K.one := k_le_one_of_sq_le_one K (orthog_entry_sq_le_one K hA k j)
      have h1m : K.le K.zero (K.add K.one (K.neg (A k j))) := by
        have := k_add_le_add_right K (K.neg (A k j)) hle1
        rwa [k_add_right_neg] at this
      have hmul := K.mul_nonneg _ _ (k_zero_le_mul_self K (A k j)) h1m
      rw [K.left_distrib, k_mul_one, k_mul_neg] at hmul
      have h3 : K.mul (K.mul (A k j) (A k j)) (A k j) = fPow K (A k j) 3 := by
        simp only [fPow, k_mul_one, K.mul_assoc]
      rwa [h3] at hmul
    have hi0 := k_fSum_nonneg_eq_zero K (List.finRange n) _ hnn hdiff_sum i (List.mem_finRange i)
    have hfact : K.mul (K.mul (A i j) (A i j)) (K.add K.one (K.neg (A i j))) = K.zero := by
      rw [K.left_distrib, k_mul_one, k_mul_neg]
      have h3 : K.mul (K.mul (A i j) (A i j)) (A i j) = fPow K (A i j) 3 := by
        simp only [fPow, k_mul_one, K.mul_assoc]
      rw [h3]; exact hi0
    cases k_mul_eq_zero K hfact with
    | inl hsq0 => exact Or.inl ((k_mul_eq_zero K hsq0).elim id id)
    | inr h1m0 =>
      right
      have h := congrArg (fun u => K.add u (A i j)) h1m0
      rw [K.add_assoc, K.add_left_neg, k_add_zero, K.zero_add] at h
      exact h.symm
  · intro hsn x
    rw [heval, heval]
    have hbn : IsBnMatrix K A := (sn_isDn K hsn).1
    rcases bn_as_perm K hbn with ⟨σ, σ_inv, hL, hR, hspec⟩
    have hrs1 : ∀ i : Fin n, rowSign K A i = K.one := fun i => by
      have hnn : K.le K.zero (rowSign K A i) := by
        dsimp only [rowSign]
        apply k_fSum_nonneg; intro j _
        cases hsn.2 i j with
        | inl h0 => rw [h0]; exact K.le_refl K.zero
        | inr h1 => rw [h1]; exact k_zero_le_one K
      cases (hspec i).1 with
      | inl h1 => exact h1
      | inr hm1 =>
        rw [hm1] at hnn
        have h1 := k_add_le_add_right K K.one hnn
        rw [K.zero_add, K.add_left_neg] at h1
        exact absurd (K.le_antisymm K.one K.zero h1 (k_zero_le_one K)) K.one_ne_zero
    have h3 : ∀ i : Fin n, fPow K (matVecMul K A x i) 3 = fPow K (x (σ i)) 3 := fun i => by
      rw [(hspec i).2 x, hrs1 i, K.one_mul]
    rw [k_fSum_map_congr K _ _ _ (fun i _ => h3 i)]
    exact k_fSum_perm_fin K σ σ_inv hL hR fun j => fPow K (x j) 3

/-! ### Section 7: Part 4 — Type `I_2(m)` (`m ≥ 3`) via Complex Extension `K[i]` -/

private structure Cplx (K : OrderedFieldK) where
  re : K.Carrier
  im : K.Carrier

private def cZero (K : OrderedFieldK) : Cplx K := ⟨K.zero, K.zero⟩

private instance (K : OrderedFieldK) : Inhabited (Cplx K) := ⟨cZero K⟩
private def cOne (K : OrderedFieldK) : Cplx K := ⟨K.one, K.zero⟩
private def cAdd {K : OrderedFieldK} (z w : Cplx K) : Cplx K := ⟨K.add z.re w.re, K.add z.im w.im⟩
private def cNeg {K : OrderedFieldK} (z : Cplx K) : Cplx K := ⟨K.neg z.re, K.neg z.im⟩
private def cMul {K : OrderedFieldK} (z w : Cplx K) : Cplx K :=
  ⟨K.add (K.mul z.re w.re) (K.neg (K.mul z.im w.im)),
   K.add (K.mul z.re w.im) (K.mul z.im w.re)⟩
private def cConj {K : OrderedFieldK} (z : Cplx K) : Cplx K := ⟨z.re, K.neg z.im⟩
private def cNormSq {K : OrderedFieldK} (z : Cplx K) : K.Carrier :=
  K.add (K.mul z.re z.re) (K.mul z.im z.im)
private def cInv {K : OrderedFieldK} (z : Cplx K) : Cplx K :=
  let d := K.inv (cNormSq z)
  ⟨K.mul z.re d, K.neg (K.mul z.im d)⟩
private def cPow (K : OrderedFieldK) (z : Cplx K) : Nat → Cplx K
  | 0 => cOne K
  | m + 1 => cMul z (cPow K z m)
private def cSum (K : OrderedFieldK) : List (Cplx K) → Cplx K
  | [] => cZero K
  | z :: zs => cAdd z (cSum K zs)

private theorem cExt {K : OrderedFieldK} {z w : Cplx K} (h1 : z.re = w.re) (h2 : z.im = w.im) : z = w := by
  cases z; cases w; dsimp only at h1 h2; rw [h1, h2]

private theorem cAdd_assoc {K : OrderedFieldK} (a b c : Cplx K) : cAdd (cAdd a b) c = cAdd a (cAdd b c) :=
  cExt (K.add_assoc _ _ _) (K.add_assoc _ _ _)

private theorem cAdd_comm {K : OrderedFieldK} (a b : Cplx K) : cAdd a b = cAdd b a :=
  cExt (K.add_comm _ _) (K.add_comm _ _)

private theorem cZero_add {K : OrderedFieldK} (a : Cplx K) : cAdd (cZero K) a = a :=
  cExt (K.zero_add _) (K.zero_add _)

private theorem cAdd_zero {K : OrderedFieldK} (a : Cplx K) : cAdd a (cZero K) = a :=
  cExt (k_add_zero K _) (k_add_zero K _)

private theorem cAdd_left_neg {K : OrderedFieldK} (a : Cplx K) : cAdd (cNeg a) a = cZero K :=
  cExt (K.add_left_neg _) (K.add_left_neg _)

private theorem cAdd_right_neg {K : OrderedFieldK} (a : Cplx K) : cAdd a (cNeg a) = cZero K :=
  cExt (k_add_right_neg K _) (k_add_right_neg K _)

private theorem cMul_comm {K : OrderedFieldK} (a b : Cplx K) : cMul a b = cMul b a := by
  apply cExt
  · dsimp only [cMul]; rw [K.mul_comm a.re b.re, K.mul_comm a.im b.im]
  · dsimp only [cMul]; rw [K.add_comm, K.mul_comm a.im b.re, K.mul_comm a.re b.im]

private theorem cOne_mul {K : OrderedFieldK} (a : Cplx K) : cMul (cOne K) a = a := by
  apply cExt <;> dsimp only [cMul, cOne]
  · rw [K.one_mul, k_zero_mul, k_neg_zero, k_add_zero]
  · rw [K.one_mul, k_zero_mul, k_add_zero]

private theorem cMul_one {K : OrderedFieldK} (a : Cplx K) : cMul a (cOne K) = a := by
  rw [cMul_comm, cOne_mul]

private theorem cMul_zero {K : OrderedFieldK} (a : Cplx K) : cMul a (cZero K) = cZero K := by
  apply cExt <;> dsimp only [cMul, cZero]
  · rw [k_mul_zero, k_mul_zero, k_neg_zero, K.zero_add]
  · rw [k_mul_zero, k_mul_zero, K.zero_add]

private theorem cZero_mul {K : OrderedFieldK} (a : Cplx K) : cMul (cZero K) a = cZero K := by
  rw [cMul_comm, cMul_zero]

private theorem cLeft_distrib {K : OrderedFieldK} (a b c : Cplx K) :
    cMul a (cAdd b c) = cAdd (cMul a b) (cMul a c) := by
  apply cExt <;> dsimp only [cMul, cAdd]
  · rw [K.left_distrib, K.left_distrib, k_neg_add,
        K.add_assoc, ← K.add_assoc (K.mul a.re c.re), K.add_comm (K.mul a.re c.re),
        K.add_assoc (K.neg (K.mul a.im b.im)), ← K.add_assoc]
  · rw [K.left_distrib, K.left_distrib,
        K.add_assoc, ← K.add_assoc (K.mul a.re c.im), K.add_comm (K.mul a.re c.im),
        K.add_assoc (K.mul a.im b.re), ← K.add_assoc]

private theorem cRight_distrib {K : OrderedFieldK} (a b c : Cplx K) :
    cMul (cAdd a b) c = cAdd (cMul a c) (cMul b c) := by
  rw [cMul_comm, cLeft_distrib, cMul_comm c a, cMul_comm c b]

private theorem cMul_assoc {K : OrderedFieldK} (a b c : Cplx K) :
    cMul (cMul a b) c = cMul a (cMul b c) := by
  have h4 : ∀ x1 x2 x3 x4 : K.Carrier,
      K.add (K.add x1 x2) (K.add x3 x4) = K.add (K.add x1 x3) (K.add x2 x4) := fun x1 x2 x3 x4 => by
    rw [K.add_assoc, ← K.add_assoc x2 x3 x4, K.add_comm x2 x3, K.add_assoc x3 x2 x4, ← K.add_assoc]
  apply cExt <;> dsimp only [cMul]
  · rw [k_right_distrib, k_right_distrib, K.left_distrib, K.left_distrib,
        k_neg_mul, k_mul_neg, k_neg_add, k_neg_add,
        K.mul_assoc, K.mul_assoc, K.mul_assoc, K.mul_assoc]
    rw [K.add_comm (K.neg (K.mul a.im (K.mul b.re c.im))) (K.neg (K.mul a.im (K.mul b.im c.re)))]
    exact h4 _ _ _ _
  · rw [k_right_distrib, k_right_distrib, K.left_distrib, K.left_distrib,
        k_neg_mul, k_mul_neg,
        K.mul_assoc, K.mul_assoc, K.mul_assoc, K.mul_assoc]
    rw [h4 (K.mul a.re (K.mul b.re c.im)) (K.neg (K.mul a.im (K.mul b.im c.im))) (K.mul a.re (K.mul b.im c.re)) (K.mul a.im (K.mul b.re c.re))]
    rw [K.add_comm (K.neg (K.mul a.im (K.mul b.im c.im))) (K.mul a.im (K.mul b.re c.re))]

private theorem cMul_neg {K : OrderedFieldK} (a b : Cplx K) : cMul a (cNeg b) = cNeg (cMul a b) := by
  apply cExt <;> dsimp only [cMul, cNeg]
  · rw [k_mul_neg, k_mul_neg, k_neg_add]
  · rw [k_mul_neg, k_mul_neg, k_neg_add]

private theorem cNeg_mul {K : OrderedFieldK} (a b : Cplx K) : cMul (cNeg a) b = cNeg (cMul a b) := by
  rw [cMul_comm, cMul_neg, cMul_comm]

private theorem cMul_inv_cancel {K : OrderedFieldK} {z : Cplx K} (hz : z ≠ cZero K) :
    cMul z (cInv z) = cOne K := by
  have hd_ne : cNormSq z ≠ K.zero := by
    intro h0
    rcases k_sum_sq_eq_zero K h0 with ⟨h1, h2⟩
    exact hz (cExt h1 h2)
  apply cExt <;> dsimp only [cMul, cInv, cOne]
  · rw [k_mul_neg, k_neg_neg, ← K.mul_assoc, ← K.mul_assoc, ← k_right_distrib]
    exact K.mul_inv_cancel (cNormSq z) hd_ne
  · rw [k_mul_neg, ← K.mul_assoc, ← K.mul_assoc, K.mul_comm z.im z.re, K.add_left_neg]

private theorem cMul_eq_zero {K : OrderedFieldK} {a b : Cplx K}
    (h : cMul a b = cZero K) : a = cZero K ∨ b = cZero K := by
  by_cases ha : a = cZero K
  · exact Or.inl ha
  · right
    have h1 := congrArg (cMul (cInv a)) h
    rw [← cMul_assoc, cMul_comm (cInv a) a, cMul_inv_cancel ha, cOne_mul, cMul_zero] at h1
    exact h1

private theorem cConj_mul {K : OrderedFieldK} (a b : Cplx K) :
    cConj (cMul a b) = cMul (cConj a) (cConj b) := by
  apply cExt <;> dsimp only [cConj, cMul]
  · rw [k_neg_mul_neg]
  · rw [k_mul_neg, k_neg_mul, k_neg_add]

private theorem cConj_pow {K : OrderedFieldK} (z : Cplx K) (m : Nat) :
    cConj (cPow K z m) = cPow K (cConj z) m := by
  induction m with
  | zero => apply cExt
            · rfl
            · exact k_neg_zero K
  | succ m ih => simp only [cPow, cConj_mul, ih]

private theorem cPow_add {K : OrderedFieldK} (z : Cplx K) (a b : Nat) :
    cPow K z (a + b) = cMul (cPow K z a) (cPow K z b) := by
  induction a with
  | zero => simp only [Nat.zero_add, cPow, cOne_mul]
  | succ a ih => simp only [Nat.succ_add, cPow, ih, cMul_assoc]

private theorem cPow_mul_base {K : OrderedFieldK} (z w : Cplx K) (m : Nat) :
    cPow K (cMul z w) m = cMul (cPow K z m) (cPow K w m) := by
  induction m with
  | zero => simp only [cPow, cOne_mul]
  | succ m ih =>
    simp only [cPow, ih]
    rw [cMul_assoc z w, ← cMul_assoc w (cPow K z m), cMul_comm w (cPow K z m),
        cMul_assoc (cPow K z m) w, ← cMul_assoc]

private theorem cPow_one {K : OrderedFieldK} (m : Nat) : cPow K (cOne K) m = cOne K := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [cPow, cOne_mul, ih]

private theorem cPow_pow {K : OrderedFieldK} (z : Cplx K) (a b : Nat) :
    cPow K (cPow K z a) b = cPow K z (a * b) := by
  induction b with
  | zero => simp only [Nat.mul_zero, cPow]
  | succ b ih =>
    dsimp only [cPow]
    rw [ih, ← cPow_add, Nat.mul_add, Nat.mul_one, Nat.add_comm]

private theorem cMul_conj_self {K : OrderedFieldK} (z : Cplx K) :
    cMul z (cConj z) = ⟨cNormSq z, K.zero⟩ := by
  apply cExt <;> dsimp only [cMul, cConj, cNormSq]
  · rw [k_mul_neg, k_neg_neg]
  · rw [k_mul_neg, K.mul_comm z.im z.re, K.add_left_neg]

private theorem cSum_map_add {α : Type} {K : OrderedFieldK} (l : List α) (f g : α → Cplx K) :
    cSum K (l.map fun x => cAdd (f x) (g x)) = cAdd (cSum K (l.map f)) (cSum K (l.map g)) := by
  induction l with
  | nil => simp only [List.map_nil, cSum, cZero_add]
  | cons x xs ih =>
    simp only [List.map_cons, cSum, ih]
    rw [cAdd_assoc, ← cAdd_assoc (g x), cAdd_comm (g x) (cSum K (xs.map f)),
        cAdd_assoc (cSum K (xs.map f)), ← cAdd_assoc]

private theorem cSum_map_mul_left {α : Type} {K : OrderedFieldK} (l : List α)
    (c : Cplx K) (f : α → Cplx K) :
    cSum K (l.map fun x => cMul c (f x)) = cMul c (cSum K (l.map f)) := by
  induction l with
  | nil => simp only [List.map_nil, cSum, cMul_zero]
  | cons x xs ih => simp only [List.map_cons, cSum, ih, cLeft_distrib]

private theorem cSum_map_congr {α : Type} {K : OrderedFieldK} (l : List α) (f g : α → Cplx K)
    (h : ∀ x ∈ l, f x = g x) : cSum K (l.map f) = cSum K (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, cSum, h x List.mem_cons_self]
    rw [ih fun y hy => h y (List.mem_cons_of_mem x hy)]

private theorem cSum_swap {α β : Type} {K : OrderedFieldK}
    (la : List α) (lb : List β) (f : α → β → Cplx K) :
    cSum K (la.map fun a => cSum K (lb.map fun b => f a b)) =
      cSum K (lb.map fun b => cSum K (la.map fun a => f a b)) := by
  induction la with
  | nil =>
    simp only [List.map_nil, cSum]
    have hz : ∀ l : List β, cSum K (l.map fun _ => cZero K) = cZero K := by
      intro l; induction l with | nil => rfl | cons _ _ ih => simp only [List.map_cons, cSum, cZero_add, ih]
    exact (hz lb).symm
  | cons a as ih =>
    simp only [List.map_cons, cSum, ih]
    exact (cSum_map_add lb (fun b => f a b) (fun b => cSum K (as.map fun a' => f a' b))).symm

private theorem cSum_re {K : OrderedFieldK} (l : List (Cplx K)) :
    (cSum K l).re = fSum K (l.map Cplx.re) := by
  induction l with
  | nil => rfl
  | cons z zs ih => simp only [List.map_cons, cSum, cAdd, fSum, ih]

private theorem cGeomSum_zero {K : OrderedFieldK} (w : Cplx K) (m : Nat)
    (hm : cPow K w m = cOne K) (hne : w ≠ cOne K) :
    cSum K ((List.range m).map fun k => cPow K w k) = cZero K := by
  have hmul : cMul (cAdd w (cNeg (cOne K))) (cSum K ((List.range m).map fun k => cPow K w k)) = cZero K := by
    have htele : ∀ r : Nat,
        cMul (cAdd w (cNeg (cOne K))) (cSum K ((List.range r).map fun k => cPow K w k)) =
          cAdd (cPow K w r) (cNeg (cOne K)) := by
      intro r
      induction r with
      | zero => simp only [List.range_zero, List.map_nil, cSum, cMul_zero, cPow, cAdd_right_neg]
      | succ r ih =>
        rw [List.range_succ, List.map_append]
        have happ : ∀ l1 l2 : List (Cplx K), cSum K (l1 ++ l2) = cAdd (cSum K l1) (cSum K l2) := by
          intro l1 l2; induction l1 with
          | nil => simp only [List.nil_append, cSum, cZero_add]
          | cons x xs ih1 => simp only [List.cons_append, cSum, ih1, cAdd_assoc]
        rw [happ, cLeft_distrib, ih]
        simp only [List.map_cons, List.map_nil, cSum, cAdd_zero]
        rw [cRight_distrib, cNeg_mul, cOne_mul]
        change cAdd (cAdd (cPow K w r) (cNeg (cOne K))) (cAdd (cPow K w (r + 1)) (cNeg (cPow K w r))) = _
        rw [cAdd_comm (cPow K w r) (cNeg (cOne K)), cAdd_assoc,
            cAdd_comm (cPow K w (r + 1)) (cNeg (cPow K w r)), ← cAdd_assoc (cPow K w r),
            cAdd_right_neg, cZero_add, cAdd_comm]
    rw [htele m, hm, cAdd_right_neg]
  have hne0 : cAdd w (cNeg (cOne K)) ≠ cZero K := fun h => by
    have h1 := congrArg (fun u => cAdd u (cOne K)) h
    rw [cAdd_assoc, cAdd_left_neg, cAdd_zero, cZero_add] at h1
    exact hne h1
  exact (cMul_eq_zero hmul).resolve_left hne0

private theorem rotMat2_mul_rotMat2 (K : OrderedFieldK) (a b c d : K.Carrier) :
    matMul K (rotMat2 K a b) (rotMat2 K c d) =
      rotMat2 K (K.add (K.mul a c) (K.neg (K.mul b d))) (K.add (K.mul a d) (K.mul b c)) := by
  have hfr2 : List.finRange 2 = [⟨0, by omega⟩, ⟨1, by omega⟩] := rfl
  funext i j
  dsimp only [matMul, rotMat2]
  rw [hfr2]; simp only [List.map_cons, List.map_nil, fSum, k_add_zero]
  have hi : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
    have := i.isLt; by_cases h : i.val = 0
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (show i.val = 1 by omega))
  have hj : j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ := by
    have := j.isLt; by_cases h : j.val = 0
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (show j.val = 1 by omega))
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · simp [k_neg_mul]
  · simp [k_mul_neg, k_neg_mul, k_neg_add]
  · simp [K.add_comm, K.mul_comm b c, K.mul_comm a d]
  · simp [k_mul_neg, K.add_comm, K.mul_comm b d, K.mul_comm a c]

private theorem matPow_rotMat2 (K : OrderedFieldK) (c s : K.Carrier) (k : Nat) :
    matPow K (rotMat2 K c s) k = rotMat2 K (cPow K ⟨c, s⟩ k).re (cPow K ⟨c, s⟩ k).im := by
  induction k with
  | zero =>
    funext i j; dsimp only [matPow, matId, rotMat2, cPow, cOne]
    have hi : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
      have := i.isLt; by_cases h : i.val = 0
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (show i.val = 1 by omega))
    have hj : j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ := by
      have := j.isLt; by_cases h : j.val = 0
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (show j.val = 1 by omega))
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp [k_neg_zero]
  | succ k ih =>
    dsimp only [matPow]
    rw [ih, rotMat2_mul_rotMat2]; rfl

private theorem rotMat2_vec_cplx (K : OrderedFieldK) (c s : K.Carrier) (v : Vec K 2) :
    (⟨matVecMul K (rotMat2 K c s) v ⟨0, by omega⟩,
      matVecMul K (rotMat2 K c s) v ⟨1, by omega⟩⟩ : Cplx K) =
      cMul ⟨c, s⟩ ⟨v ⟨0, by omega⟩, v ⟨1, by omega⟩⟩ := by
  have hfr2 : List.finRange 2 = [⟨0, by omega⟩, ⟨1, by omega⟩] := rfl
  apply cExt <;> dsimp only [matVecMul, rotMat2, cMul]
  · rw [hfr2]; simp [fSum, k_add_zero, k_neg_mul]
  · rw [hfr2]; simp [fSum, K.zero_add, K.add_comm]

private theorem orthog2_classify (K : OrderedFieldK) {A : Mat K 2} (hA : IsOrthogonal K A) :
    ∃ a b : K.Carrier, K.add (K.mul a a) (K.mul b b) = K.one ∧
      (A = rotMat2 K a b ∨ A = matMul K (rotMat2 K a b) (reflMat2 K)) := by
  have hfr2 : List.finRange 2 = [⟨0, by omega⟩, ⟨1, by omega⟩] := rfl
  let a := A ⟨0, by omega⟩ ⟨0, by omega⟩
  let b := A ⟨1, by omega⟩ ⟨0, by omega⟩
  let c := A ⟨0, by omega⟩ ⟨1, by omega⟩
  let d := A ⟨1, by omega⟩ ⟨1, by omega⟩
  have hcol0 : K.add (K.mul a a) (K.mul b b) = K.one := by
    have := orthog_col_normSq K hA ⟨0, by omega⟩
    rw [hfr2] at this; simp only [List.map_cons, List.map_nil, fSum, k_add_zero] at this; exact this
  have hcol1 : K.add (K.mul c c) (K.mul d d) = K.one := by
    have := orthog_col_normSq K hA ⟨1, by omega⟩
    rw [hfr2] at this; simp only [List.map_cons, List.map_nil, fSum, k_add_zero] at this; exact this
  have hrow0 : K.add (K.mul a a) (K.mul c c) = K.one := by
    have := orthog_row_normSq K hA ⟨0, by omega⟩
    rw [hfr2] at this; simp only [List.map_cons, List.map_nil, fSum, k_add_zero] at this; exact this
  have hdot : K.add (K.mul a c) (K.mul b d) = K.zero := by
    have := congrFun (congrFun hA.1 ⟨0, by omega⟩) ⟨1, by omega⟩
    dsimp only [matMul, matTrans, matId] at this
    rw [hfr2] at this; simp only [List.map_cons, List.map_nil, fSum, k_add_zero] at this
    have hne : (⟨0, by omega⟩ : Fin 2) ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
    rwa [if_neg hne] at this
  have hcc_eq_bb : K.mul c c = K.mul b b := by
    apply k_add_left_cancel K (a := K.mul a a); rw [hrow0, hcol0]
  have hdd_eq_aa : K.mul d d = K.mul a a := by
    apply k_add_left_cancel K (a := K.mul c c); rw [hcol1, hcc_eq_bb, K.add_comm, hcol0]
  have hsq_eq : ∀ u v : K.Carrier, K.mul u u = K.mul v v → u = v ∨ u = K.neg v := by
    intro u v huv
    have hprod : K.mul (K.add u (K.neg v)) (K.add u v) = K.zero := by
      rw [K.left_distrib, k_right_distrib, k_right_distrib, k_neg_mul, k_neg_mul, K.mul_comm v u,
          K.add_assoc, ← K.add_assoc (K.neg (K.mul u v)), K.add_left_neg, K.zero_add, huv, k_add_right_neg]
    cases k_mul_eq_zero K hprod with
    | inl h1 =>
      left; have h2 := congrArg (fun x => K.add x v) h1
      rw [K.add_assoc, K.add_left_neg, k_add_zero, K.zero_add] at h2; exact h2
    | inr h2 =>
      right; exact k_neg_eq_of_add_eq_zero K (by rw [K.add_comm]; exact h2)
  have hfinish : (c = K.neg b ∧ d = a) ∨ (c = b ∧ d = K.neg a) := by
    cases hsq_eq c b hcc_eq_bb with
    | inl hcb =>
      cases hsq_eq d a hdd_eq_aa with
      | inl hda =>
        rw [hcb, hda, K.mul_comm b a] at hdot
        have h2ab : K.mul (K.add K.one K.one) (K.mul a b) = K.zero := by rw [k_right_distrib, K.one_mul]; exact hdot
        cases k_mul_eq_zero K ((k_mul_eq_zero K h2ab).resolve_left (k_two_ne_zero K)) with
        | inl ha0 => right; rw [ha0, k_neg_zero]; exact ⟨hcb, hda.trans ha0⟩
        | inr hb0 => left; rw [hb0, k_neg_zero]; exact ⟨hcb.trans hb0, hda⟩
      | inr hdna => exact Or.inr ⟨hcb, hdna⟩
    | inr hcnb =>
      cases hsq_eq d a hdd_eq_aa with
      | inl hda => exact Or.inl ⟨hcnb, hda⟩
      | inr hdna =>
        rw [hcnb, hdna, k_mul_neg, k_mul_neg, K.mul_comm b a] at hdot
        have h2ab : K.mul (K.add K.one K.one) (K.neg (K.mul a b)) = K.zero := by rw [k_right_distrib, K.one_mul]; exact hdot
        have hab0 : K.mul a b = K.zero := by
          have := (k_mul_eq_zero K h2ab).resolve_left (k_two_ne_zero K)
          have h1 := congrArg K.neg this; rwa [k_neg_neg, k_neg_zero] at h1
        cases k_mul_eq_zero K hab0 with
        | inl ha0 => left; rw [ha0] at hdna ⊢; rw [k_neg_zero] at hdna; exact ⟨hcnb, hdna⟩
        | inr hb0 => right; rw [hb0] at hcnb ⊢; rw [k_neg_zero] at hcnb; exact ⟨hcnb, hdna⟩
  refine ⟨a, b, hcol0, ?_⟩
  cases hfinish with
  | inl hrot =>
    left; funext i j
    have hi : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
      have := i.isLt; by_cases h : i.val = 0
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (show i.val = 1 by omega))
    have hj : j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ := by
      have := j.isLt; by_cases h : j.val = 0
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (show j.val = 1 by omega))
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> dsimp only [rotMat2]
    · rfl
    · exact hrot.1
    · rfl
    · exact hrot.2
  | inr href =>
    right; funext i j
    dsimp only [matMul, rotMat2, reflMat2]
    rw [hfr2]; simp only [List.map_cons, List.map_nil, fSum, k_add_zero]
    have hi : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
      have := i.isLt; by_cases h : i.val = 0
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (show i.val = 1 by omega))
    have hj : j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ := by
      have := j.isLt; by_cases h : j.val = 0
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (show j.val = 1 by omega))
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · simp [k_mul_one, k_mul_zero, k_add_zero]; rfl
    · simp [k_mul_zero, K.zero_add, k_neg_mul_neg, k_mul_one]; exact href.1
    · simp [k_mul_one, k_mul_zero, k_add_zero]; rfl
    · simp [k_mul_zero, K.zero_add, k_mul_neg, k_mul_one]; exact href.2

/-- Finite-root bound for univariate polynomials over `Cplx K`: a monic degree-`d` polynomial
`X^d - 1` has at most `d` distinct roots; hence `m` distinct `m`-th roots of unity exhaust all of them. -/
private theorem cplx_roots_of_unity_exhaustive {K : OrderedFieldK} {m : Nat} (hm : 1 ≤ m) (ζ : Cplx K)
    (hζm : cPow K ζ m = cOne K) (hζ_ord : ∀ k : Nat, 0 < k → k < m → cPow K ζ k ≠ cOne K)
    (w : Cplx K) (hwm : cPow K w m = cOne K) :
    ∃ k : Nat, k < m ∧ w = cPow K ζ k := by
  -- Univariate polynomial over Cplx K as list of coefficients (head = constant term)
  let peval : List (Cplx K) → Cplx K → Cplx K := fun cs z =>
    cs.foldr (fun c acc => cAdd c (cMul z acc)) (cZero K)
  have hpeval_cons : ∀ c cs z, peval (c :: cs) z = cAdd c (cMul z (peval cs z)) := fun _ _ _ => rfl
  -- Division by (X - r): if peval cs r = 0, then cs = (X - r) * q with q.length + 1 = cs.length
  -- and top coefficient preserved
  have hdiv : ∀ (cs : List (Cplx K)) (r : Cplx K), 1 ≤ cs.length → peval cs r = cZero K →
      ∃ q : List (Cplx K), q.length + 1 = cs.length ∧
        (∀ z, peval cs z = cMul (cAdd z (cNeg r)) (peval q z)) ∧
        (cs.getLast! = q.getLast! ∨ q = []) := by
    intro cs
    induction cs with
    | nil => intro _ h; simp at h
    | cons c0 cs ih =>
      intro r _ hr0
      cases cs with
      | nil =>
        refine ⟨[], rfl, fun z => ?_, Or.inr rfl⟩
        rw [hpeval_cons] at hr0 ⊢
        change cAdd c0 (cMul r (cZero K)) = cZero K at hr0
        rw [cMul_zero, cAdd_zero] at hr0
        change cAdd c0 (cMul z (cZero K)) = cMul (cAdd z (cNeg r)) (cZero K)
        rw [hr0, cMul_zero, cMul_zero, cZero_add]
      | cons c1 cs' =>
        -- Synthetic division: (c0 :: c1 :: cs') = (X - r) * (q0 :: q')
        -- Let's construct q by induction on (c1 :: cs')!
        have hsynth : ∀ (ds : List (Cplx K)) (a : Cplx K), 1 ≤ ds.length →
            ∃ (q : List (Cplx K)) (rem : Cplx K),
              q.length = ds.length ∧
              (∀ z, peval (a :: ds) z = cAdd rem (cMul (cAdd z (cNeg r)) (peval q z))) ∧
              q.getLast! = ds.getLast! := by
          intro ds
          induction ds with
          | nil => intro _ h; simp at h
          | cons d0 ds2 ihd =>
            intro a _
            cases ds2 with
            | nil =>
              refine ⟨[d0], cAdd a (cMul r d0), rfl, fun z => ?_, rfl⟩
              change cAdd a (cMul z (cAdd d0 (cMul z (cZero K)))) =
                cAdd (cAdd a (cMul r d0)) (cMul (cAdd z (cNeg r)) (cAdd d0 (cMul z (cZero K))))
              rw [cMul_zero, cAdd_zero, cRight_distrib, cNeg_mul, cAdd_assoc a (cMul r d0),
                  cAdd_comm (cMul z d0) (cNeg (cMul r d0)), ← cAdd_assoc (cMul r d0),
                  cAdd_right_neg, cZero_add]
            | cons d1 ds3 =>
              rcases ihd d0 (by simp) with ⟨q', rem', hqlen, hqeval, hqlast⟩
              refine ⟨rem' :: q', cAdd a (cMul r rem'), by simp [hqlen], fun z => ?_, ?_⟩
              · rw [hpeval_cons a (d0 :: d1 :: ds3) z, hqeval z, hpeval_cons rem' q' z]
                rw [cLeft_distrib z rem', cLeft_distrib (cAdd z (cNeg r)) rem',
                    cRight_distrib z (cNeg r) rem', cNeg_mul]
                rw [← cMul_assoc z (cAdd z (cNeg r)) (peval q' z),
                    cMul_comm z (cAdd z (cNeg r)), cMul_assoc (cAdd z (cNeg r)) z (peval q' z)]
                -- Rearrange: a + (z*rem' + (z-r)*(z*peval q')) = (a + r*rem') + ((z*rem' + -(r*rem')) + (z-r)*(z*peval q'))
                rw [← cAdd_assoc (cAdd a (cMul r rem')), cAdd_assoc a (cMul r rem'),
                    cAdd_comm (cMul z rem') (cNeg (cMul r rem')), ← cAdd_assoc (cMul r rem'),
                    cAdd_right_neg, cZero_add, cAdd_assoc]
              · cases q' with
                | nil => simp at hqlen
                | cons _ _ => exact hqlast
        rcases hsynth (c1 :: cs') c0 (by simp) with ⟨q, rem, hqlen, hqeval, hqlast⟩
        have hrem0 : rem = cZero K := by
          have := hqeval r
          rw [hr0, cAdd_right_neg, cZero_mul, cAdd_zero] at this
          exact this.symm
        refine ⟨q, by simp [hqlen], fun z => by rw [hqeval z, hrem0, cZero_add], Or.inl hqlast.symm⟩
  -- Any list of distinct roots of a nonzero polynomial of length ≤ d + 1 has length ≤ d
  have hroot_bound : ∀ (roots : List (Cplx K)) (cs : List (Cplx K)),
      roots.Nodup → 1 ≤ cs.length → cs.getLast! ≠ cZero K →
      (∀ r ∈ roots, peval cs r = cZero K) → roots.length < cs.length := by
    intro roots
    induction roots with
    | nil => intro cs _ hlen _ _; simp only [List.length_nil]; omega
    | cons r rs ih =>
      intro cs hnd hlen hlast hroots
      rcases List.nodup_cons.mp hnd with ⟨hr_not, hnd_rs⟩
      rcases hdiv cs r hlen (hroots r List.mem_cons_self) with ⟨q, hqlen, hqeval, hqlast⟩
      cases hqlast with
      | inr hqnil =>
        subst hqnil
        have hcs1 : cs.length = 1 := by simp at hqlen; omega
        cases cs with
        | nil => simp at hcs1
        | cons c0 cs' =>
          cases cs' with
          | nil =>
            have hr0 := hroots r List.mem_cons_self
            change cAdd c0 (cMul r (cZero K)) = cZero K at hr0
            rw [cMul_zero, cAdd_zero] at hr0
            exact absurd hr0 hlast
          | cons _ _ => simp at hcs1
      | inl hlast_eq =>
        have hqlen_pos : 1 ≤ q.length := by
          cases q with
          | nil =>
            have hcs1 : cs.length = 1 := by simp at hqlen; omega
            cases cs with
            | nil => simp at hcs1
            | cons c0 cs' =>
              cases cs' with
              | nil =>
                have hr0 := hroots r List.mem_cons_self
                change cAdd c0 (cMul r (cZero K)) = cZero K at hr0
                rw [cMul_zero, cAdd_zero] at hr0
                exact absurd hr0 hlast
              | cons _ _ => simp at hcs1
          | cons _ _ => simp
        have hqroots : ∀ s ∈ rs, peval q s = cZero K := by
          intro s hs
          have hs0 := hroots s (List.mem_cons_of_mem r hs)
          rw [hqeval s] at hs0
          have hsne : cAdd s (cNeg r) ≠ cZero K := fun h => by
            have h1 := congrArg (fun u => cAdd u r) h
            rw [cAdd_assoc, cAdd_left_neg, cAdd_zero, cZero_add] at h1
            exact hr_not (h1 ▸ hs)
          exact (cMul_eq_zero hs0).resolve_left hsne
        have hlt := ih q hnd_rs hqlen_pos (hlast_eq ▸ hlast) hqroots
        simp only [List.length_cons]; omega
  -- Construct cs for X^m - 1 (length m + 1, last coeff = 1 ≠ 0)
  let cs : List (Cplx K) := cNeg (cOne K) :: (List.replicate (m - 1) (cZero K) ++ [cOne K])
  cases m with
  | zero => omega
  | succ m' =>
    have hcs_eval : ∀ z : Cplx K, peval cs z = cAdd (cPow K z (m' + 1)) (cNeg (cOne K)) := by
      intro z
      dsimp only [cs]
      rw [hpeval_cons]
      have hrep : ∀ r : Nat, peval (List.replicate r (cZero K) ++ [cOne K]) z = cPow K z r := by
        intro r
        induction r with
        | zero =>
          change cAdd (cOne K) (cMul z (cZero K)) = cOne K
          rw [cMul_zero, cAdd_zero]
        | succ r ih =>
          rw [List.replicate_succ, List.cons_append, hpeval_cons, ih, cZero_add]; rfl
      have hsub : m' + 1 - 1 = m' := by omega
      rw [hsub, hrep m', cAdd_comm]; rfl
    have hcs_len : cs.length = m' + 2 := by
      dsimp only [cs]; simp [List.length_append, List.length_replicate]
    have hcs_last : cs.getLast! = cOne K := by
      dsimp only [cs]
      have hlast_app : ∀ (l : List (Cplx K)), (l ++ [cOne K]).getLast! = cOne K := by
        intro l; induction l with
        | nil => rfl
        | cons a as ih =>
          rw [List.cons_append]
          cases h : as ++ [cOne K] with
          | nil => exact absurd (congrArg List.length h) (by simp)
          | cons b bs =>
            show (b :: bs).getLast! = cOne K
            rw [← h]; exact ih
      have hne : (List.replicate (m' + 1 - 1) (cZero K) ++ [cOne K]) ≠ [] := by simp
      cases h : List.replicate (m' + 1 - 1) (cZero K) ++ [cOne K] with
      | nil => exact absurd h hne
      | cons b bs =>
        show (b :: bs).getLast! = cOne K
        rw [← h]; exact hlast_app _
    have hcone_ne : cOne K ≠ cZero K := fun h => K.one_ne_zero (congrArg Cplx.re h)
    let zs := (List.range (m' + 1)).map fun k => cPow K ζ k
    have hzs_nd : zs.Nodup := by
      have hinj : ∀ a b : Nat, a < m' + 1 → b < m' + 1 → cPow K ζ a = cPow K ζ b → a = b := by
        intro a b ha hb heq
        by_cases hab : a = b
        · exact hab
        · by_cases hlt : a < b
          · have hba : cPow K ζ (b - a) = cOne K := by
              have h1 : b = a + (b - a) := by omega
              rw [h1, cPow_add] at heq
              have hza_ne : cPow K ζ a ≠ cZero K := by
                intro h0
                have h2 : cPow K ζ (m' + 1) = cZero K := by
                  have hm1 : m' + 1 = a + (m' + 1 - a) := by omega
                  rw [hm1, cPow_add, h0, cZero_mul]
                rw [hζm] at h2; exact hcone_ne h2
              have h2 := congrArg (cMul (cInv (cPow K ζ a))) heq
              rw [cMul_comm (cInv _) (cPow K ζ a), cMul_inv_cancel hza_ne,
                  ← cMul_assoc, cMul_comm (cInv _) (cPow K ζ a), cMul_inv_cancel hza_ne, cOne_mul] at h2
              exact h2.symm
            exact absurd hba (hζ_ord (b - a) (by omega) (by omega))
          · have hlt' : b < a := by omega
            have hab' : cPow K ζ (a - b) = cOne K := by
              have h1 : a = b + (a - b) := by omega
              rw [h1, cPow_add] at heq
              have hzb_ne : cPow K ζ b ≠ cZero K := by
                intro h0
                have h2 : cPow K ζ (m' + 1) = cZero K := by
                  have hm1 : m' + 1 = b + (m' + 1 - b) := by omega
                  rw [hm1, cPow_add, h0, cZero_mul]
                rw [hζm] at h2; exact hcone_ne h2
              have h2 := congrArg (cMul (cInv (cPow K ζ b))) heq
              rw [← cMul_assoc, cMul_comm (cInv _) (cPow K ζ b), cMul_inv_cancel hzb_ne, cOne_mul] at h2
              exact h2
            exact absurd hab' (hζ_ord (a - b) (by omega) (by omega))
      have hgen : ∀ l : List Nat, l.Nodup → (∀ k ∈ l, k < m' + 1) → (l.map fun k => cPow K ζ k).Nodup := by
        intro l hnd hlt
        induction l with
        | nil => exact List.nodup_nil
        | cons a as ih =>
          rcases List.nodup_cons.mp hnd with ⟨ha, has⟩
          refine List.nodup_cons.mpr ⟨fun hm => ?_, ih has fun k hk => hlt k (List.mem_cons_of_mem a hk)⟩
          rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
          exact ha ((hinj b a (hlt b (List.mem_cons_of_mem a hb)) (hlt a List.mem_cons_self) hba) ▸ hb)
      exact hgen (List.range (m' + 1)) List.nodup_range fun k hk => List.mem_range.mp hk
    have hw_mem : w ∈ zs := by
      apply Classical.byContradiction; intro hnot
      have hnd2 : (w :: zs).Nodup := List.nodup_cons.mpr ⟨hnot, hzs_nd⟩
      have hroots2 : ∀ r ∈ w :: zs, peval cs r = cZero K := by
        intro r hr
        rw [hcs_eval r]
        cases List.mem_cons.mp hr with
        | inl hrw => subst hrw; rw [hwm, cAdd_right_neg]
        | inr hrzs =>
          rcases List.mem_map.mp hrzs with ⟨k, _, rfl⟩
          rw [cPow_pow, Nat.mul_comm, ← cPow_pow, hζm, cPow_one, cAdd_right_neg]
      have hlt := hroot_bound (w :: zs) cs hnd2 (by omega) (hcs_last ▸ hcone_ne) hroots2
      have hlen2 : (w :: zs).length = m' + 2 := by dsimp only [zs]; simp [List.length_map, List.length_range]
      omega
    rcases List.mem_map.mp hw_mem with ⟨k, hk, hkw⟩
    exact ⟨k, List.mem_range.mp hk, hkw.symm⟩

private theorem dihedralPair_eval_homog (K : OrderedFieldK) (m : Nat) :
    (IsHomogOfDeg K (dihedralPair K m).1 m ∧ IsHomogOfDeg K (dihedralPair K m).2 m) ∧
    ∀ v : Vec K 2,
      (⟨mpolyEval K (dihedralPair K m).1 v, mpolyEval K (dihedralPair K m).2 v⟩ : Cplx K) =
        cPow K ⟨v ⟨0, by omega⟩, v ⟨1, by omega⟩⟩ m := by
  induction m with
  | zero =>
    refine ⟨⟨homog_const K 2 K.one, homog_const K 2 K.zero⟩, fun v => ?_⟩
    apply cExt <;> dsimp only [dihedralPair, cPow, cOne]
    · exact mpolyEval_const K K.one v
    · exact mpolyEval_const K K.zero v
  | succ m ih =>
    rcases ih with ⟨⟨hP, hQ⟩, heval⟩
    dsimp only [dihedralPair]
    have h1 : 1 + m = m + 1 := Nat.add_comm 1 m
    refine ⟨⟨h1 ▸ homog_sub (homog_mul (homog_var K ⟨0, by omega⟩) hP) (homog_mul (homog_var K ⟨1, by omega⟩) hQ),
             h1 ▸ homog_add (homog_mul (homog_var K ⟨1, by omega⟩) hP) (homog_mul (homog_var K ⟨0, by omega⟩) hQ)⟩,
            fun v => ?_⟩
    have hv := heval v
    have hre : mpolyEval K (dihedralPair K m).1 v = (cPow K ⟨v ⟨0, by omega⟩, v ⟨1, by omega⟩⟩ m).re :=
      congrArg Cplx.re hv
    have him : mpolyEval K (dihedralPair K m).2 v = (cPow K ⟨v ⟨0, by omega⟩, v ⟨1, by omega⟩⟩ m).im :=
      congrArg Cplx.im hv
    apply cExt
    · rw [mpolyEval_sub, mpolyEval_mul, mpolyEval_mul, mpolyEval_var, mpolyEval_var, hre, him]; rfl
    · rw [mpolyEval_add, mpolyEval_mul, mpolyEval_mul, mpolyEval_var, mpolyEval_var, hre, him]
      dsimp only [cPow, cMul]; exact K.add_comm _ _

private theorem i2m_harmonic_sym_iff (K : OrderedFieldK) {m : Nat} {c s : K.Carrier}
    (hgen : IsDihedralGen K m c s) {A : Mat K 2} (hA : IsOrthogonal K A) :
    IsPolySym K (dihedralHarmonicPoly K m) A ↔ IsI2mMatrix K m c s A := by
  rcases hgen with ⟨hm3, hcs1, hRm, hRord⟩
  let ζ : Cplx K := ⟨c, s⟩
  have hζm : cPow K ζ m = cOne K := by
    have h := matPow_rotMat2 K c s m
    rw [hRm] at h
    have h00 := congrFun (congrFun h ⟨0, by omega⟩) ⟨0, by omega⟩
    have h10 := congrFun (congrFun h ⟨1, by omega⟩) ⟨0, by omega⟩
    dsimp only [matId, rotMat2] at h00 h10
    have hne : (⟨1, by omega⟩ : Fin 2) ≠ ⟨0, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
    rw [if_pos rfl] at h00; rw [if_neg hne] at h10
    exact cExt h00.symm h10.symm
  have hζ_ord : ∀ k : Nat, 0 < k → k < m → cPow K ζ k ≠ cOne K := by
    intro k hk0 hkm heq
    apply hRord k hk0 hkm
    rw [matPow_rotMat2, heq]
    funext i j; dsimp only [rotMat2, matId, cOne]
    have hi : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
      have := i.isLt; by_cases h : i.val = 0
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (show i.val = 1 by omega))
    have hj : j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ := by
      have := j.isLt; by_cases h : j.val = 0
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (show j.val = 1 by omega))
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [k_neg_zero]
  have heval_H : ∀ v : Vec K 2, mpolyEval K (dihedralHarmonicPoly K m) v =
      (cPow K ⟨v ⟨0, by omega⟩, v ⟨1, by omega⟩⟩ m).re := fun v =>
    congrArg Cplx.re ((dihedralPair_eval_homog K m).2 v)
  have hrefl_sym : IsPolySym K (dihedralHarmonicPoly K m) (reflMat2 K) := by
    intro v
    rw [heval_H, heval_H]
    have hfr2 : List.finRange 2 = [⟨0, by omega⟩, ⟨1, by omega⟩] := rfl
    have hv0 : matVecMul K (reflMat2 K) v ⟨0, by omega⟩ = v ⟨0, by omega⟩ := by
      dsimp only [matVecMul, reflMat2]; rw [hfr2]
      simp [fSum, K.one_mul, k_zero_mul, k_add_zero]
    have hv1 : matVecMul K (reflMat2 K) v ⟨1, by omega⟩ = K.neg (v ⟨1, by omega⟩) := by
      dsimp only [matVecMul, reflMat2]; rw [hfr2]
      simp [fSum, k_zero_mul, K.zero_add, k_neg_one_mul, k_add_zero]
    rw [hv0, hv1]
    change (cPow K (cConj ⟨v ⟨0, by omega⟩, v ⟨1, by omega⟩⟩) m).re = _
    rw [← cConj_pow]; rfl
  have hrot_sym : ∀ a b : K.Carrier, cPow K ⟨a, b⟩ m = cOne K →
      IsPolySym K (dihedralHarmonicPoly K m) (rotMat2 K a b) := by
    intro a b hab v
    rw [heval_H, heval_H, rotMat2_vec_cplx, cPow_mul_base, hab, cOne_mul]
  constructor
  · intro hsym
    rcases orthog2_classify K hA with ⟨a, b, hab1, rfl | rfl⟩
    · have hzm : cPow K ⟨a, b⟩ m = cOne K := by
        have h1 := hsym (fun i => if i.val = 0 then K.one else K.zero)
        rw [heval_H, heval_H, rotMat2_vec_cplx] at h1
        have h10 : (⟨if (⟨0, by omega⟩ : Fin 2).val = 0 then K.one else K.zero,
                     if (⟨1, by omega⟩ : Fin 2).val = 0 then K.one else K.zero⟩ : Cplx K) = cOne K := rfl
        rw [h10, cMul_one, cPow_one] at h1
        have hnorm : cNormSq (cPow K ⟨a, b⟩ m) = K.one := by
          have hgen_n : ∀ r : Nat, cNormSq (cPow K ⟨a, b⟩ r) = K.one := by
            intro r; induction r with
            | zero => dsimp only [cPow, cOne, cNormSq]; rw [K.one_mul, k_mul_zero, k_add_zero]
            | succ r ih =>
              have hnmul : ∀ u w : Cplx K, cNormSq (cMul u w) = K.mul (cNormSq u) (cNormSq w) := by
                intro u w
                have h := cMul_conj_self (cMul u w)
                rw [cConj_mul, cMul_assoc u w, ← cMul_assoc w (cConj u), cMul_comm w (cConj u),
                    cMul_assoc (cConj u) w, ← cMul_assoc, cMul_conj_self u, cMul_conj_self w] at h
                have hre := congrArg Cplx.re h
                dsimp only [cMul] at hre
                rw [k_mul_zero, k_neg_zero, k_add_zero] at hre; exact hre.symm
              dsimp only [cPow]; rw [hnmul, ih, k_mul_one]; exact hab1
          exact hgen_n m
        dsimp only [cNormSq] at hnorm
        rw [h1] at hnorm; dsimp only [cOne] at hnorm; rw [K.one_mul] at hnorm
        have him2 : K.mul (cPow K ⟨a, b⟩ m).im (cPow K ⟨a, b⟩ m).im = K.zero := by
          have := congrArg (K.add (K.neg K.one)) hnorm
          rwa [← K.add_assoc, K.add_left_neg, K.zero_add] at this
        have him0 : (cPow K ⟨a, b⟩ m).im = K.zero := (k_mul_eq_zero K him2).elim id id
        exact cExt h1 him0
      rcases cplx_roots_of_unity_exhaustive (by omega) ζ hζm hζ_ord ⟨a, b⟩ hzm with ⟨k, hkm, hkeq⟩
      refine ⟨k, hkm, Or.inl ?_⟩
      rw [matPow_rotMat2, ← hkeq]
    · have hrot_pres : IsPolySym K (dihedralHarmonicPoly K m) (rotMat2 K a b) := by
        intro v
        have h1 := hsym (matVecMul K (reflMat2 K) v)
        rw [← matVecMul_mul, matMul_assoc] at h1
        have hsq : matMul K (reflMat2 K) (reflMat2 K) = matId K 2 := by
          have hfr2 : List.finRange 2 = [⟨0, by omega⟩, ⟨1, by omega⟩] := rfl
          funext i j; dsimp only [matMul, reflMat2, matId]; rw [hfr2]
          simp only [List.map_cons, List.map_nil, fSum, k_add_zero]
          have hi : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
            have := i.isLt; by_cases h : i.val = 0
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext (show i.val = 1 by omega))
          have hj : j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ := by
            have := j.isLt; by_cases h : j.val = 0
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext (show j.val = 1 by omega))
          rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
            simp [K.one_mul, k_mul_zero, k_zero_mul, k_add_zero, K.zero_add, k_neg_mul_neg]
        rw [hsq, matMul_id_right, hrefl_sym v] at h1
        exact h1
      have hzm : cPow K ⟨a, b⟩ m = cOne K := by
        have h1 := hrot_pres (fun i => if i.val = 0 then K.one else K.zero)
        rw [heval_H, heval_H, rotMat2_vec_cplx] at h1
        have h10 : (⟨if (⟨0, by omega⟩ : Fin 2).val = 0 then K.one else K.zero,
                     if (⟨1, by omega⟩ : Fin 2).val = 0 then K.one else K.zero⟩ : Cplx K) = cOne K := rfl
        rw [h10, cMul_one, cPow_one] at h1
        have hnorm : cNormSq (cPow K ⟨a, b⟩ m) = K.one := by
          have hgen_n : ∀ r : Nat, cNormSq (cPow K ⟨a, b⟩ r) = K.one := by
            intro r; induction r with
            | zero => dsimp only [cPow, cOne, cNormSq]; rw [K.one_mul, k_mul_zero, k_add_zero]
            | succ r ih =>
              have hnmul : ∀ u w : Cplx K, cNormSq (cMul u w) = K.mul (cNormSq u) (cNormSq w) := by
                intro u w
                have h := cMul_conj_self (cMul u w)
                rw [cConj_mul, cMul_assoc u w, ← cMul_assoc w (cConj u), cMul_comm w (cConj u),
                    cMul_assoc (cConj u) w, ← cMul_assoc, cMul_conj_self u, cMul_conj_self w] at h
                have hre := congrArg Cplx.re h
                dsimp only [cMul] at hre
                rw [k_mul_zero, k_neg_zero, k_add_zero] at hre; exact hre.symm
              dsimp only [cPow]; rw [hnmul, ih, k_mul_one]; exact hab1
          exact hgen_n m
        dsimp only [cNormSq] at hnorm
        rw [h1] at hnorm; dsimp only [cOne] at hnorm; rw [K.one_mul] at hnorm
        have him2 : K.mul (cPow K ⟨a, b⟩ m).im (cPow K ⟨a, b⟩ m).im = K.zero := by
          have := congrArg (K.add (K.neg K.one)) hnorm
          rwa [← K.add_assoc, K.add_left_neg, K.zero_add] at this
        have him0 : (cPow K ⟨a, b⟩ m).im = K.zero := (k_mul_eq_zero K him2).elim id id
        exact cExt h1 him0
      rcases cplx_roots_of_unity_exhaustive (by omega) ζ hζm hζ_ord ⟨a, b⟩ hzm with ⟨k, hkm, hkeq⟩
      refine ⟨k, hkm, Or.inr ?_⟩
      rw [matPow_rotMat2, ← hkeq]
  · rintro ⟨k, _, rfl | rfl⟩
    · rw [matPow_rotMat2]
      exact hrot_sym _ _ (by rw [cPow_pow, Nat.mul_comm, ← cPow_pow, hζm, cPow_one])
    · intro v
      rw [matVecMul_mul, matPow_rotMat2]
      rw [hrot_sym _ _ (by rw [cPow_pow, Nat.mul_comm, ← cPow_pow, hζm, cPow_one]), hrefl_sym v]

private theorem i2m_degLtM_isOrthog (K : OrderedFieldK) {m : Nat} {c s : K.Carrier}
    (hgen : IsDihedralGen K m c s)
    (P : MPoly K 2) (hdeg : HasDegLe K P (m - 1))
    (hI2m : ∀ A : Mat K 2, IsI2mMatrix K m c s A → IsPolySym K P A) :
    ∀ A : Mat K 2, IsOrthogonal K A → IsPolySym K P A := by
  rcases hgen with ⟨hm3, hcs1, hRm, hRord⟩
  let ζ : Cplx K := ⟨c, s⟩
  have hζm : cPow K ζ m = cOne K := by
    have h := matPow_rotMat2 K c s m; rw [hRm] at h
    have h00 := congrFun (congrFun h ⟨0, by omega⟩) ⟨0, by omega⟩
    have h10 := congrFun (congrFun h ⟨1, by omega⟩) ⟨0, by omega⟩
    dsimp only [matId, rotMat2] at h00 h10
    have hne : (⟨1, by omega⟩ : Fin 2) ≠ ⟨0, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
    rw [if_pos rfl] at h00; rw [if_neg hne] at h10
    exact cExt h00.symm h10.symm
  have hζ_ord : ∀ k : Nat, 0 < k → k < m → cPow K ζ k ≠ cOne K := by
    intro k hk0 hkm heq
    apply hRord k hk0 hkm
    rw [matPow_rotMat2, heq]
    funext i j; dsimp only [rotMat2, matId, cOne]
    have hi : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
      have := i.isLt; by_cases h : i.val = 0
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (show i.val = 1 by omega))
    have hj : j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ := by
      have := j.isLt; by_cases h : j.val = 0
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (show j.val = 1 by omega))
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [k_neg_zero]
  have hζ_conj : cConj ζ = cInv ζ := by
    apply cExt <;> dsimp only [cConj, cInv, cNormSq, ζ]
    · rw [hcs1]
      have hinv1 : K.inv K.one = K.one := by
        have := K.mul_inv_cancel K.one K.one_ne_zero; rwa [K.one_mul] at this
      rw [hinv1, k_mul_one]
    · rw [hcs1]
      have hinv1 : K.inv K.one = K.one := by
        have := K.mul_inv_cancel K.one K.one_ne_zero; rwa [K.one_mul] at this
      rw [hinv1, k_mul_one]
  have hζ_mul_conj : cMul ζ (cConj ζ) = cOne K := by
    rw [cMul_conj_self]; exact cExt hcs1 rfl
  -- Expand x^p * y^q in Cplx K as a sum of terms c * z^a * conj(z)^b with a + b = p + q
  let half : K.Carrier := K.inv (K.add K.one K.one)
  have h2half : K.mul (K.add K.one K.one) half = K.one := K.mul_inv_cancel _ (k_two_ne_zero K)
  let cX : Cplx K := ⟨half, K.zero⟩
  let cY : Cplx K := ⟨K.zero, K.neg half⟩
  have hx_eq : ∀ z : Cplx K, (⟨z.re, K.zero⟩ : Cplx K) = cAdd (cMul cX z) (cMul cX (cConj z)) := by
    intro z; apply cExt <;> dsimp only [cAdd, cMul, cConj, cX]
    · rw [k_zero_mul, k_neg_zero, k_add_zero, k_zero_mul, k_neg_zero, k_add_zero]
      have h1 : K.add (K.mul half z.re) (K.mul half z.re) = K.mul (K.add half half) z.re :=
        (k_right_distrib K half half z.re).symm
      have h2 : K.add half half = K.mul (K.add K.one K.one) half := by rw [k_right_distrib, K.one_mul]
      rw [h1, h2, h2half, K.one_mul]
    · rw [k_zero_mul, k_add_zero, k_add_zero, k_mul_neg, k_add_right_neg]
  have hy_eq : ∀ z : Cplx K, (⟨z.im, K.zero⟩ : Cplx K) = cAdd (cMul cY z) (cMul (cNeg cY) (cConj z)) := by
    intro z; apply cExt <;> dsimp only [cAdd, cMul, cConj, cY, cNeg]
    · rw [k_zero_mul, k_neg_zero, k_zero_mul, K.zero_add, K.zero_add,
          k_neg_neg, k_neg_mul, k_neg_neg, k_mul_neg, k_neg_neg]
      have h1 : K.add (K.mul half z.im) (K.mul half z.im) = K.mul (K.add half half) z.im :=
        (k_right_distrib K half half z.im).symm
      have h2 : K.add half half = K.mul (K.add K.one K.one) half := by rw [k_right_distrib, K.one_mul]
      rw [h1, h2, h2half, K.one_mul]
    · rw [k_zero_mul, k_neg_zero, k_zero_mul, K.zero_add, K.zero_add, k_neg_neg, k_neg_mul, K.add_left_neg]
  -- Expand any monomial (z.re)^p * (z.im)^q into a list of (coeff, a, b) with a + b = p + q
  let mulBin : List (Cplx K × Nat × Nat) → Cplx K → Cplx K → List (Cplx K × Nat × Nat) :=
    fun ts u1 u2 =>
      (ts.map fun t => (cMul u1 t.1, t.2.1 + 1, t.2.2)) ++
      (ts.map fun t => (cMul u2 t.1, t.2.1, t.2.2 + 1))
  have hmulBin_eval : ∀ ts u1 u2 (z : Cplx K),
      cSum K ((mulBin ts u1 u2).map fun t => cMul t.1 (cMul (cPow K z t.2.1) (cPow K (cConj z) t.2.2))) =
        cMul (cAdd (cMul u1 z) (cMul u2 (cConj z)))
             (cSum K (ts.map fun t => cMul t.1 (cMul (cPow K z t.2.1) (cPow K (cConj z) t.2.2)))) := by
    intro ts u1 u2 z
    dsimp only [mulBin]
    have happ : ∀ l1 l2 : List (Cplx K), cSum K (l1 ++ l2) = cAdd (cSum K l1) (cSum K l2) := by
      intro l1 l2; induction l1 with
      | nil => simp only [List.nil_append, cSum, cZero_add]
      | cons x xs ih => simp only [List.cons_append, cSum, ih, cAdd_assoc]
    rw [List.map_append, happ, List.map_map, List.map_map, cRight_distrib,
        ← cSum_map_mul_left, ← cSum_map_mul_left]
    congr 1
    · apply cSum_map_congr; intro t _; dsimp only [Function.comp_def, cPow]
      rw [cMul_assoc u1 t.1, cMul_assoc u1 z]
      apply congrArg (cMul u1)
      rw [← cMul_assoc t.1 (cMul z _), ← cMul_assoc t.1 z, cMul_comm t.1 z,
          cMul_assoc z, cMul_assoc z, cMul_assoc t.1]
    · apply cSum_map_congr; intro t _; dsimp only [Function.comp_def, cPow]
      rw [cMul_assoc u2 t.1, cMul_assoc u2 (cConj z)]
      apply congrArg (cMul u2)
      rw [← cMul_assoc (cPow K z t.2.1) (cConj z), cMul_comm (cPow K z t.2.1) (cConj z),
          cMul_assoc (cConj z) (cPow K z t.2.1),
          ← cMul_assoc t.1 (cConj z), cMul_comm t.1 (cConj z),
          cMul_assoc (cConj z) t.1]
  have hmulBin_deg : ∀ ts u1 u2 d,
      (∀ t ∈ ts, t.2.1 + t.2.2 = d) → ∀ t ∈ mulBin ts u1 u2, t.2.1 + t.2.2 = d + 1 := by
    intro ts u1 u2 d hd t ht
    cases List.mem_append.mp ht with
    | inl h1 => rcases List.mem_map.mp h1 with ⟨s, hs, rfl⟩; have := hd s hs; dsimp only at this ⊢; omega
    | inr h2 => rcases List.mem_map.mp h2 with ⟨s, hs, rfl⟩; have := hd s hs; dsimp only at this ⊢; omega
  -- Build expansion for any (p, q)
  have hexpand_mon : ∀ (p q : Nat), ∃ ts : List (Cplx K × Nat × Nat),
      (∀ t ∈ ts, t.2.1 + t.2.2 = p + q) ∧
      ∀ z : Cplx K, (⟨K.mul (fPow K z.re p) (fPow K z.im q), K.zero⟩ : Cplx K) =
        cSum K (ts.map fun t => cMul t.1 (cMul (cPow K z t.2.1) (cPow K (cConj z) t.2.2))) := by
    intro p
    induction p with
    | zero =>
      intro q
      induction q with
      | zero =>
        refine ⟨[(cOne K, 0, 0)], fun t ht => by
          cases List.mem_cons.mp ht with | inl h => subst h; rfl | inr h => exact absurd h List.not_mem_nil,
          fun z => ?_⟩
        simp only [List.map_cons, List.map_nil, cSum, cAdd_zero, cPow, cOne_mul, fPow, K.one_mul]; rfl
      | succ q ihq =>
        rcases ihq with ⟨ts, hdeg_ts, heval_ts⟩
        refine ⟨mulBin ts cY (cNeg cY), hmulBin_deg ts cY (cNeg cY) (0 + q) hdeg_ts, fun z => ?_⟩
        rw [hmulBin_eval, ← heval_ts z, ← hy_eq z]
        apply cExt <;> dsimp only [cMul, fPow]
        · rw [k_zero_mul, k_neg_zero, k_add_zero, K.one_mul, K.one_mul]
        · rw [k_mul_zero, k_zero_mul, K.zero_add]
    | succ p ihp =>
      intro q
      rcases ihp q with ⟨ts, hdeg_ts, heval_ts⟩
      have hdeg' : ∀ t ∈ mulBin ts cX cX, t.2.1 + t.2.2 = (p + 1) + q := by
        intro t ht; have := hmulBin_deg ts cX cX (p + q) hdeg_ts t ht; omega
      refine ⟨mulBin ts cX cX, hdeg', fun z => ?_⟩
      rw [hmulBin_eval, ← heval_ts z, ← hx_eq z]
      apply cExt <;> dsimp only [cMul, fPow]
      · rw [k_zero_mul, k_neg_zero, k_add_zero, K.mul_assoc]
      · rw [k_mul_zero, k_zero_mul, K.zero_add]
  -- Averaging a single term c * z^a * conj(z)^b over R^k (k = 0..m-1) depends only on |z|^2 when a+b < m
  have hterm_avg : ∀ (coef : Cplx K) (a b : Nat), a + b < m →
      ∀ (v w : Vec K 2),
        K.add (K.mul (v ⟨0, by omega⟩) (v ⟨0, by omega⟩)) (K.mul (v ⟨1, by omega⟩) (v ⟨1, by omega⟩)) =
        K.add (K.mul (w ⟨0, by omega⟩) (w ⟨0, by omega⟩)) (K.mul (w ⟨1, by omega⟩) (w ⟨1, by omega⟩)) →
        cSum K ((List.range m).map fun k =>
          let zk := cMul (cPow K ζ k) ⟨v ⟨0, by omega⟩, v ⟨1, by omega⟩⟩
          cMul coef (cMul (cPow K zk a) (cPow K (cConj zk) b))) =
        cSum K ((List.range m).map fun k =>
          let zk := cMul (cPow K ζ k) ⟨w ⟨0, by omega⟩, w ⟨1, by omega⟩⟩
          cMul coef (cMul (cPow K zk a) (cPow K (cConj zk) b))) := by
    intro coef a b hab v w hnorm_eq
    let zv : Cplx K := ⟨v ⟨0, by omega⟩, v ⟨1, by omega⟩⟩
    let zw : Cplx K := ⟨w ⟨0, by omega⟩, w ⟨1, by omega⟩⟩
    have hfactor : ∀ (z : Cplx K) (k : Nat),
        cMul coef (cMul (cPow K (cMul (cPow K ζ k) z) a) (cPow K (cConj (cMul (cPow K ζ k) z)) b)) =
        cMul (cMul coef (cMul (cPow K z a) (cPow K (cConj z) b)))
             (cMul (cPow K (cPow K ζ a) k) (cPow K (cPow K (cConj ζ) b) k)) := by
      intro z k
      rw [cConj_mul, cConj_pow, cPow_mul_base, cPow_mul_base,
          cPow_pow ζ k a, cPow_pow (cConj ζ) k b,
          Nat.mul_comm k a, Nat.mul_comm k b, ← cPow_pow ζ a k, ← cPow_pow (cConj ζ) b k]
      -- Rearrange products
      rw [cMul_assoc (cPow K (cPow K ζ a) k) (cPow K z a),
          ← cMul_assoc (cPow K z a) (cPow K (cPow K (cConj ζ) b) k),
          cMul_comm (cPow K z a) (cPow K (cPow K (cConj ζ) b) k),
          cMul_assoc (cPow K (cPow K (cConj ζ) b) k) (cPow K z a),
          ← cMul_assoc (cPow K (cPow K ζ a) k),
          cMul_comm (cMul (cPow K (cPow K ζ a) k) (cPow K (cPow K (cConj ζ) b) k)),
          ← cMul_assoc]
    have hsimp_pow : ∀ (k : Nat),
        cMul (cPow K (cPow K ζ a) k) (cPow K (cPow K (cConj ζ) b) k) =
        cPow K (cMul (cPow K ζ a) (cPow K (cConj ζ) b)) k := fun k =>
      (cPow_mul_base _ _ k).symm
    have hstep_sum : ∀ z : Cplx K,
        cSum K ((List.range m).map fun k =>
          cMul coef (cMul (cPow K (cMul (cPow K ζ k) z) a) (cPow K (cConj (cMul (cPow K ζ k) z)) b))) =
        cMul (cMul coef (cMul (cPow K z a) (cPow K (cConj z) b)))
             (cSum K ((List.range m).map fun k => cPow K (cMul (cPow K ζ a) (cPow K (cConj ζ) b)) k)) := by
      intro z
      rw [cSum_map_congr (List.range m) _ _ (fun k _ => by rw [hfactor z k, hsimp_pow k]),
          cSum_map_mul_left]
    rw [hstep_sum zv, hstep_sum zw]
    by_cases h_eq : a = b
    · subst h_eq
      have hprod_z : ∀ z : Cplx K, cMul (cPow K z a) (cPow K (cConj z) a) =
          cPow K ⟨cNormSq z, K.zero⟩ a := fun z => by
        rw [← cPow_mul_base, cMul_conj_self]
      rw [hprod_z zv, hprod_z zw]
      have hns : cNormSq zv = cNormSq zw := hnorm_eq
      rw [hns]
    · have hbase_m : cPow K (cMul (cPow K ζ a) (cPow K (cConj ζ) b)) m = cOne K := by
        rw [cPow_mul_base, cPow_pow, Nat.mul_comm a m, ← cPow_pow, hζm, cPow_one,
            cPow_pow, Nat.mul_comm b m, ← cPow_pow, ← cConj_pow, hζm]
        have hc1 : cConj (cOne K) = cOne K := cExt rfl (k_neg_zero K)
        rw [hc1, cPow_one, cOne_mul]
      have hbase_ne1 : cMul (cPow K ζ a) (cPow K (cConj ζ) b) ≠ cOne K := by
        by_cases hlt : b < a
        · have hred : cMul (cPow K ζ a) (cPow K (cConj ζ) b) = cPow K ζ (a - b) := by
            have ha := cPow_add ζ (a - b) b
            rw [show (a - b) + b = a by omega] at ha
            rw [ha, cMul_assoc, ← cPow_mul_base, hζ_mul_conj, cPow_one, cMul_one]
          rw [hred]; exact hζ_ord (a - b) (by omega) (by omega)
        · have hlt' : a < b := by omega
          have hred : cMul (cPow K ζ a) (cPow K (cConj ζ) b) = cPow K (cConj ζ) (b - a) := by
            have hb := cPow_add (cConj ζ) a (b - a)
            rw [show a + (b - a) = b by omega] at hb
            rw [hb, ← cMul_assoc, ← cPow_mul_base, hζ_mul_conj, cPow_one, cOne_mul]
          rw [hred, ← cConj_pow]
          intro h1
          have h2 := congrArg cConj h1
          have hcc : ∀ z : Cplx K, cConj (cConj z) = z := fun z => cExt rfl (k_neg_neg K z.im)
          have hc1 : cConj (cOne K) = cOne K := cExt rfl (k_neg_zero K)
          rw [hcc, hc1] at h2
          exact hζ_ord (b - a) (by omega) (by omega) h2
      rw [cGeomSum_zero _ m hbase_m hbase_ne1, cMul_zero, cMul_zero]
  -- Now average P(R^k v) over k = 0..m-1
  intro A hA v
  have hnorm_eq :
      K.add (K.mul (matVecMul K A v ⟨0, by omega⟩) (matVecMul K A v ⟨0, by omega⟩))
            (K.mul (matVecMul K A v ⟨1, by omega⟩) (matVecMul K A v ⟨1, by omega⟩)) =
      K.add (K.mul (v ⟨0, by omega⟩) (v ⟨0, by omega⟩))
            (K.mul (v ⟨1, by omega⟩) (v ⟨1, by omega⟩)) := by
    have h := orthog_preserves_normSq K hA v
    have hfr2 : List.finRange 2 = [⟨0, by omega⟩, ⟨1, by omega⟩] := rfl
    rw [hfr2] at h; simp only [List.map_cons, List.map_nil, fSum, k_add_zero] at h
    exact h
  have havg_eq : ∀ w : Vec K 2,
      K.mul (kNatCast K m) (mpolyEval K P w) =
        fSum K ((List.range m).map fun k => mpolyEval K P (matVecMul K (matPow K (rotMat2 K c s) k) w)) := by
    intro w
    have hconst : ∀ k ∈ List.range m,
        mpolyEval K P (matVecMul K (matPow K (rotMat2 K c s) k) w) = mpolyEval K P w := by
      intro k hk
      exact hI2m (matPow K (rotMat2 K c s) k) ⟨k, List.mem_range.mp hk, Or.inl rfl⟩ w
    rw [k_fSum_map_congr K (List.range m) _ _ hconst, k_fSum_const, List.length_range]
  have hsum_eq :
      fSum K ((List.range m).map fun k => mpolyEval K P (matVecMul K (matPow K (rotMat2 K c s) k) (matVecMul K A v))) =
      fSum K ((List.range m).map fun k => mpolyEval K P (matVecMul K (matPow K (rotMat2 K c s) k) v)) := by
    dsimp only [mpolyEval]
    rw [k_fSum_swap K (List.range m) P.supp, k_fSum_swap K (List.range m) P.supp]
    apply k_fSum_map_congr; intro a _
    by_cases hP0 : P.coeff a = K.zero
    · rw [k_fSum_map_zero K _ _ (fun _ _ => by rw [hP0, k_zero_mul]),
          k_fSum_map_zero K _ _ (fun _ _ => by rw [hP0, k_zero_mul])]
    · have hda : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ < m := by
        have h := hdeg a hP0
        dsimp only [multiDeg] at h
        have hfr2 : List.finRange 2 = [⟨0, by omega⟩, ⟨1, by omega⟩] := rfl
        rw [hfr2] at h; simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, nat_add_eq] at h
        omega
      rcases hexpand_mon (a ⟨0, by omega⟩) (a ⟨1, by omega⟩) with ⟨ts, hts_deg, hts_eval⟩
      have hterm_re : ∀ w : Vec K 2,
          fSum K ((List.range m).map fun k =>
            K.mul (P.coeff a)
              (fProd K ((List.finRange 2).map fun i => fPow K (matVecMul K (matPow K (rotMat2 K c s) k) w i) (a i)))) =
          (cSum K (ts.map fun t =>
            cSum K ((List.range m).map fun k =>
              let zk := cMul (cPow K ζ k) ⟨w ⟨0, by omega⟩, w ⟨1, by omega⟩⟩
              cMul (cMul ⟨P.coeff a, K.zero⟩ t.1) (cMul (cPow K zk t.2.1) (cPow K (cConj zk) t.2.2))))).re := by
        intro w
        rw [cSum_swap, cSum_re, List.map_map]
        apply k_fSum_map_congr; intro k _
        dsimp only [Function.comp_def]
        have hfr2 : List.finRange 2 = [⟨0, by omega⟩, ⟨1, by omega⟩] := rfl
        rw [hfr2]; simp only [List.map_cons, List.map_nil, fProd, k_mul_one]
        have hzk : (⟨matVecMul K (matPow K (rotMat2 K c s) k) w ⟨0, by omega⟩,
                     matVecMul K (matPow K (rotMat2 K c s) k) w ⟨1, by omega⟩⟩ : Cplx K) =
            cMul (cPow K ζ k) ⟨w ⟨0, by omega⟩, w ⟨1, by omega⟩⟩ := by
          rw [matPow_rotMat2, rotMat2_vec_cplx]
        have hmon := hts_eval (cMul (cPow K ζ k) ⟨w ⟨0, by omega⟩, w ⟨1, by omega⟩⟩)
        have hre0 : (cMul (cPow K ζ k) ⟨w ⟨0, by omega⟩, w ⟨1, by omega⟩⟩).re =
            matVecMul K (matPow K (rotMat2 K c s) k) w ⟨0, by omega⟩ := (congrArg Cplx.re hzk).symm
        have him0 : (cMul (cPow K ζ k) ⟨w ⟨0, by omega⟩, w ⟨1, by omega⟩⟩).im =
            matVecMul K (matPow K (rotMat2 K c s) k) w ⟨1, by omega⟩ := (congrArg Cplx.im hzk).symm
        rw [hre0, him0] at hmon
        have hmul_c : cSum K (ts.map fun t =>
            cMul (cMul ⟨P.coeff a, K.zero⟩ t.1)
              (cMul (cPow K (cMul (cPow K ζ k) ⟨w ⟨0, by omega⟩, w ⟨1, by omega⟩⟩) t.2.1)
                    (cPow K (cConj (cMul (cPow K ζ k) ⟨w ⟨0, by omega⟩, w ⟨1, by omega⟩⟩)) t.2.2))) =
            cMul ⟨P.coeff a, K.zero⟩
              ⟨K.mul (fPow K (matVecMul K (matPow K (rotMat2 K c s) k) w ⟨0, by omega⟩) (a ⟨0, by omega⟩))
                     (fPow K (matVecMul K (matPow K (rotMat2 K c s) k) w ⟨1, by omega⟩) (a ⟨1, by omega⟩)),
               K.zero⟩ := by
          rw [hmon, ← cSum_map_mul_left]
          apply cSum_map_congr; intro t _
          exact cMul_assoc _ _ _
        rw [hmul_c]
        dsimp only [cMul]
        rw [k_zero_mul, k_neg_zero, k_add_zero]
      rw [hterm_re (matVecMul K A v), hterm_re v]
      apply congrArg Cplx.re
      apply cSum_map_congr; intro t ht
      exact hterm_avg (cMul ⟨P.coeff a, K.zero⟩ t.1) t.2.1 t.2.2 (by have := hts_deg t ht; omega)
        (matVecMul K A v) v hnorm_eq
  apply k_mul_left_cancel K (k_natCast_pos K m (by omega)).2
  rw [havg_eq (matVecMul K A v), havg_eq v, hsum_eq]

/-! ### Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_406598.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Type B_n (n ≥ 2)
    intro K n hn
    refine ⟨fun P hdeg hBn => bn_degLe3_isOrthog K P hdeg hBn,
            pythag_orthog_not_bn K hn,
            homog_powerSum K n 4,
            fun A hA => fermatQuartic_sym_iff K (by omega) hA,
            homog_coordProd K n,
            fun A hA => coordProd_hypSym_iff K hA,
            fun P hdeg1 hnz => bn_no_deg1_semiInv K hn P hdeg1 hnz⟩
  · -- Part 2a: Type D_n (n ≥ 4)
    intro K n hn
    refine ⟨fun P hdeg hDn => dn_degLtN_isBn K hn P hdeg hDn,
            ⟨signFlipMat K n ⟨0, by omega⟩, signFlipMat_isBn K ⟨0, by omega⟩, signFlipMat_not_isDn K ⟨0, by omega⟩⟩,
            ?_,
            fun A hA => dnAffine_sym_iff K (by omega) hA⟩
    -- HasDegLe K (dnAffinePoly K n) n
    intro a hne
    dsimp only [dnAffinePoly, mpolySub, mpolyAdd, mpolyNeg] at hne
    by_cases h1 : (coordProdPoly K n).coeff a = K.zero
    · rw [h1, K.zero_add] at hne
      have h2 : (mpolyConst K n K.one).coeff a ≠ K.zero := fun h0 => by
        rw [h0, k_neg_zero] at hne; exact hne rfl
      rw [homog_const K n K.one a h2]; omega
    · rw [homog_coordProd K n a h1]; exact Nat.le_refl n
  · -- Part 2b: Type D_{2m} even homogeneous realization
    intro K m hm
    refine ⟨?_, fun A hA => dnHomog_even_sym_iff K hm hA⟩
    dsimp only [dnHomogPoly]
    have hm2 : m * 2 = 2 * m := Nat.mul_comm m 2
    exact homog_add (hm2 ▸ homog_pow (homog_powerSum K (2 * m) 2) m) (homog_coordProd K (2 * m))
  · -- Part 2c: Type D_{2m+1} odd homogeneous obstruction
    intro K m d P hm hhom hDn
    exact dn_odd_homog_isBnSemiInv K hm P hhom hDn
  · -- Part 3: Type A_{n-1} = S_n (n ≥ 3)
    intro K n hn
    refine ⟨fun P hdeg hSn A hA hH x hx => sn_degLe2_on_hyperplane K hn P hdeg hSn A hA hH x hx,
            matNegId_witness K (by omega),
            homog_powerSum K n 3,
            fun A hA => fermatCubic_sym_iff K hA⟩
  · -- Part 4: Type I_2(m) (m ≥ 3)
    intro K m c s hgen
    refine ⟨fun P hdeg hI2m => i2m_degLtM_isOrthog K hgen P hdeg hI2m,
            (dihedralPair_eval_homog K m).1.1,
            fun A hA => i2m_harmonic_sym_iff K hgen hA⟩
