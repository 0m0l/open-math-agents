import OMAStatements.S_mo_488782
import Mathlib

open OMA.S_mo_488782

namespace OMA.P_mo_488782

lemma pow_eq (n : Nat) : intPow2 n = (2 : Int)^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [intPow2, ih, pow_succ, mul_comm]

def q (a : OMA.S_mo_488782.Dyadic) : ℚ := (a.1 : ℚ) / 2^a.2

lemma lt_q (a b : OMA.S_mo_488782.Dyadic) : dyadicLt a b ↔ q a < q b := by
  unfold q dyadicLt
  rw [div_lt_div_iff₀ (by positivity) (by positivity), pow_eq, pow_eq]
  exact_mod_cast Iff.rfl

lemma qadd (a b : OMA.S_mo_488782.Dyadic) : q (dyadicAdd a b) = q a + q b := by
  simp [q, dyadicAdd, pow_eq, pow_add]
  field_simp
  <;> ring

lemma qneg (a : OMA.S_mo_488782.Dyadic) : q (dyadicNeg a) = -q a := by
  simp [q, dyadicNeg, neg_div]

lemma qsub (a b : OMA.S_mo_488782.Dyadic) : q (dyadicSub a b) = q a - q b := by
  simp [dyadicSub, qadd, qneg, sub_eq_add_neg]

lemma qmul (a b : OMA.S_mo_488782.Dyadic) : q (dyadicMul a b) = q a * q b := by
  simp [q, dyadicMul, pow_add, mul_div_mul_comm]

def T (s : SignSeq) := q (evalTail s)
def P (s : SignSeq) := q (evalPos s)
def N (s : SignSeq) := q (evalNeg s)

@[simp] lemma T_nil : T [] = 0 := by norm_num [T, q, evalTail]
@[simp] lemma P_nil : P [] = 1 := by norm_num [P, q, evalPos]
@[simp] lemma N_nil : N [] = -1 := by norm_num [N, q, evalNeg]

lemma q_plus_half (a : OMA.S_mo_488782.Dyadic) : q (intPow2 a.2 + a.1, a.2 + 1) = (1 + q a)/2 := by
  simp [q, pow_eq, pow_succ]
  field_simp <;> ring

lemma q_minus_half (a : OMA.S_mo_488782.Dyadic) : q (-intPow2 a.2 + a.1, a.2 + 1) = (-1 + q a)/2 := by
  simp [q, pow_eq, pow_succ]
  field_simp <;> ring

lemma q_plus (a : OMA.S_mo_488782.Dyadic) : q (a.1 + intPow2 a.2, a.2) = q a + 1 := by
  simp [q, pow_eq]
  field_simp <;> ring

lemma q_minus (a : OMA.S_mo_488782.Dyadic) : q (a.1 - intPow2 a.2, a.2) = q a - 1 := by
  simp [q, pow_eq]
  field_simp <;> ring

@[simp] lemma T_true (r : SignSeq) : T (true::r) = (1 + T r)/2 := q_plus_half (evalTail r)
@[simp] lemma T_false (r : SignSeq) : T (false::r) = (-1 + T r)/2 := q_minus_half (evalTail r)
@[simp] lemma P_true (r : SignSeq) : P (true::r) = P r + 1 := q_plus (evalPos r)
@[simp] lemma P_false (r : SignSeq) : P (false::r) = (1 + T r)/2 := q_plus_half (evalTail r)
@[simp] lemma N_false (r : SignSeq) : N (false::r) = N r - 1 := q_minus (evalNeg r)
@[simp] lemma N_true (r : SignSeq) : N (true::r) = (-1 + T r)/2 := q_minus_half (evalTail r)

lemma T_bounds (s : SignSeq) : -1 < T s ∧ T s < 1 := by
  induction s with
  | nil => simp
  | cons a s ih => cases a <;> simp <;> constructor <;> linarith

lemma P_pos (s : SignSeq) : 0 < P s := by
  induction s with
  | nil => simp
  | cons a s ih =>
    have h := T_bounds s
    cases a <;> simp <;> linarith

lemma N_neg (s : SignSeq) : N s < 0 := by
  induction s with
  | nil => simp
  | cons a s ih =>
    have h := T_bounds s
    cases a <;> simp <;> linarith

lemma T_order (s t : SignSeq) : signLt s t ↔ T s < T t := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => simp [signLt]
    | cons b t =>
      have h := T_bounds t
      cases b <;> simp [signLt] <;> linarith
  | cons a s ih =>
    have hs := T_bounds s
    cases t with
    | nil => cases a <;> simp [signLt] <;> linarith
    | cons b t =>
      have ht := T_bounds t
      cases a <;> cases b
      · simp only [signLt, T_false, ih]
        constructor <;> intro h <;> linarith
      · simp [signLt]; linarith
      · simp [signLt]; linarith
      · simp only [signLt, T_true, ih]
        constructor <;> intro h <;> linarith

lemma P_order (s t : SignSeq) : signLt s t ↔ P s < P t := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => simp [signLt]
    | cons b t =>
      have h := T_bounds t
      have hp := P_pos t
      cases b <;> simp [signLt] <;> linarith
  | cons a s ih =>
    have hs := T_bounds s
    have hp := P_pos s
    cases t with
    | nil => cases a <;> simp [signLt] <;> linarith
    | cons b t =>
      have ht := T_bounds t
      have hpt := P_pos t
      cases a <;> cases b
      · simp only [signLt, P_false, T_order]
        constructor <;> intro h <;> linarith
      · simp [signLt]; linarith
      · simp [signLt]; linarith
      · simp [signLt, ih]

lemma N_order (s t : SignSeq) : signLt s t ↔ N s < N t := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => simp [signLt]
    | cons b t =>
      have h := T_bounds t
      have hn := N_neg t
      cases b <;> simp [signLt] <;> linarith
  | cons a s ih =>
    have hs := T_bounds s
    have hn := N_neg s
    cases t with
    | nil => cases a <;> simp [signLt] <;> linarith
    | cons b t =>
      have ht := T_bounds t
      have hnt := N_neg t
      cases a <;> cases b
      · simp [signLt, ih]
      · simp [signLt]; linarith
      · simp [signLt]; linarith
      · simp only [signLt, N_true, T_order]
        constructor <;> intro h <;> linarith

lemma order (s t : SignSeq) : signLt s t ↔ q (evalSignSeq s) < q (evalSignSeq t) := by
  have hz : q (evalSignSeq []) = 0 := T_nil
  cases s with
  | nil =>
    cases t with
    | nil => simp [signLt]
    | cons b t =>
      cases b
      · change False ↔ q (evalSignSeq []) < N t
        rw [hz]
        exact iff_of_false (by simp) (not_lt_of_gt (N_neg t))
      · change True ↔ q (evalSignSeq []) < P t
        rw [hz]
        exact iff_of_true trivial (P_pos t)
  | cons a s =>
    cases t with
    | nil =>
      cases a
      · change True ↔ N s < q (evalSignSeq [])
        rw [hz]
        exact iff_of_true trivial (N_neg s)
      · change False ↔ P s < q (evalSignSeq [])
        rw [hz]
        exact iff_of_false (by simp) (not_lt_of_gt (P_pos s))
    | cons b t =>
      cases a <;> cases b
      · exact N_order s t
      · exact iff_of_true trivial (lt_trans (N_neg s) (P_pos t))
      · exact iff_of_false (by simp [signLt]) (not_lt_of_gt (lt_trans (N_neg t) (P_pos s)))
      · exact P_order s t

lemma self_not (s : SignSeq) : ¬ signLt s s := by
  rw [order]; exact lt_irrefl _

lemma opt_short (p s : SignSeq) (h : IsLeftOpt p s ∨ IsRightOpt p s) :
    p.length < s.length := by
  have hp : IsPrefix p s := h.elim And.left And.left
  obtain ⟨r, rfl⟩ := hp
  cases r with
  | nil =>
    simp only [List.append_nil] at h
    exact False.elim (h.elim (fun h => self_not _ h.2) (fun h => self_not _ h.2))
  | cons a r => simp

lemma max_eq (M : BirthdayMonoid) {a b : M.O} (h : M.lt a b) :
    M.max a b = b := by
  rcases M.max_le (Or.inr h) (Or.inl rfl) with he | hl
  · exact he
  · rcases M.le_max_right a b with he | hl'
    · rw [← he] at hl
      exact False.elim (M.lt_irrefl b hl)
    · exact False.elim (M.lt_irrefl b (M.lt_trans hl' hl))

lemma max_eq' (M : BirthdayMonoid) {a b : M.O} (h : M.lt b a) :
    M.max a b = a := by
  rcases M.max_le (Or.inl rfl) (Or.inr h) with he | hl
  · exact he
  · rcases M.le_max_left a b with he | hl'
    · rw [← he] at hl
      exact False.elim (M.lt_irrefl a hl)
    · exact False.elim (M.lt_irrefl a (M.lt_trans hl' hl))

lemma add_lt (M : BirthdayMonoid) {a b c : M.O} (h : M.lt a b) :
    M.lt (M.nadd c a) (M.nadd c b) := by
  rw [M.nadd_comm c a, M.nadd_comm c b]
  exact M.nadd_lt_left c h

lemma mutual_ind (M : BirthdayMonoid) (α : Type) (b : α → M.O)
    (A : α → α → Prop) (B : α → α → α → α → Prop)
    (ha : ∀ x y, (∀ u v, M.lt (pairMeasure M b u v) (pairMeasure M b x y) → A u v) →
      (∀ u v s t, M.lt (quadMax M b u v s t) (pairMeasure M b x y) → B u v s t) → A x y)
    (hb : ∀ x y z w, (∀ u v, bmLe M (pairMeasure M b u v) (quadMax M b x y z w) → A u v) →
      (∀ u v s t, quadLt M b u v s t x y z w → B u v s t) → B x y z w) :
    (∀ x y, A x y) ∧ (∀ x y z w, B x y z w) := by
  have H : ∀ k : M.O, (∀ x y, pairMeasure M b x y = k → A x y) ∧
      (∀ x y z w, quadMax M b x y z w = k → B x y z w) := by
    intro k
    induction k using M.wf.induction with
    | h k ih =>
      have H₁ : ∀ x y, pairMeasure M b x y = k → A x y := by
        intro x y he
        apply ha
        · intro u v hl
          exact (ih _ (he ▸ hl)).1 u v rfl
        · intro u v s t hl
          exact (ih _ (he ▸ hl)).2 u v s t rfl
      refine ⟨H₁, ?_⟩
      have H₂ : ∀ l : M.O, ∀ x y z w, quadMax M b x y z w = k →
          quadSum M b x y z w = l → B x y z w := by
        intro l
        induction l using M.wf.induction with
        | h l il =>
          intro x y z w he hs
          apply hb
          · intro u v hle
            rcases hle with h | h
            · exact H₁ u v (h.trans he)
            · exact (ih _ (he ▸ h)).1 u v rfl
          · intro u v s t hlt
            rcases hlt with h | ⟨h, h'⟩
            · exact (ih _ (he ▸ h)).2 u v s t rfl
            · exact il _ (hs ▸ h') u v s t (h.trans he) rfl
      intro x y z w he
      exact H₂ _ x y z w he rfl
  exact ⟨fun x y => (H _).1 x y rfl, fun x y z w => (H _).2 x y z w rfl⟩

end OMA.P_mo_488782

open OMA.P_mo_488782

theorem OMA.solution : type_of% @OMA.S_mo_488782.main := by
  refine ⟨?_, mutual_ind, ?_, ?_, opt_short, ?_, ?_⟩
  · refine ⟨[true,true], [true,true], [], [], [true], [true], ?_, ?_, by decide, by decide, by decide⟩
    all_goals exact ⟨⟨[true], rfl⟩, trivial⟩
  · intro M α b x y xL xR yL yR hx hx' hy hy'
    simp only [quadMax, pairMeasure, max_eq M hx, max_eq M hy, max_eq' M hx', max_eq' M hy']
    exact ⟨add_lt M (M.max_lt hy hy'), M.nadd_lt_left _ (M.max_lt hx hx'),
      M.nadd_lt_left _ (M.max_lt hx hx'), add_lt M (M.max_lt hy hy')⟩
  · intro s t
    rw [lt_q]
    exact order s t
  · intro x y xL xR yL yR hx hx' hy hy'
    have h₁ := (order _ _).mp hx.2
    have h₂ := (order _ _).mp hx'.2
    have h₃ := (order _ _).mp hy.2
    have h₄ := (order _ _).mp hy'.2
    simp only [lt_q, multOpt, qsub, qadd, qmul]
    constructor
    · nlinarith [mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₃), mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₄)]
    constructor
    · nlinarith [mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₃), mul_pos (sub_pos.mpr h₂) (sub_pos.mpr h₃)]
    constructor
    · nlinarith [mul_pos (sub_pos.mpr h₂) (sub_pos.mpr h₄), mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₄)]
    · nlinarith [mul_pos (sub_pos.mpr h₂) (sub_pos.mpr h₃), mul_pos (sub_pos.mpr h₂) (sub_pos.mpr h₄)]
  · intro x y z w hx hy
    have h₁ := (order _ _).mp hx
    have h₂ := (order _ _).mp hy
    rw [lt_q]
    simp only [qsub, qmul]
    nlinarith [mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)]
