import OMAStatements.S_mo_512391

namespace OMA.S_mo_512391


@[simp] theorem cons_2 {α : Type} {k : ℕ} (x : α) (f : Fin (k+2) → α) :
    (Fin.cons x f : Fin (k+3) → α) 2 = f 1 := rfl
@[simp] theorem cons_3 {α : Type} {k : ℕ} (x : α) (f : Fin (k+3) → α) :
    (Fin.cons x f : Fin (k+4) → α) 3 = f 2 := rfl
@[simp] theorem cons_4 {α : Type} {k : ℕ} (x : α) (f : Fin (k+4) → α) :
    (Fin.cons x f : Fin (k+5) → α) 4 = f 3 := rfl
@[simp] theorem cons_5 {α : Type} {k : ℕ} (x : α) (f : Fin (k+5) → α) :
    (Fin.cons x f : Fin (k+6) → α) 5 = f 4 := rfl
@[simp] theorem cons_6 {α : Type} {k : ℕ} (x : α) (f : Fin (k+6) → α) :
    (Fin.cons x f : Fin (k+7) → α) 6 = f 5 := rfl
@[simp] theorem cons_7 {α : Type} {k : ℕ} (x : α) (f : Fin (k+7) → α) :
    (Fin.cons x f : Fin (k+8) → α) 7 = f 6 := rfl
@[simp] theorem cons_8 {α : Type} {k : ℕ} (x : α) (f : Fin (k+8) → α) :
    (Fin.cons x f : Fin (k+9) → α) 8 = f 7 := rfl
@[simp] theorem cons_9 {α : Type} {k : ℕ} (x : α) (f : Fin (k+9) → α) :
    (Fin.cons x f : Fin (k+10) → α) 9 = f 8 := rfl
@[simp] theorem cons_10 {α : Type} {k : ℕ} (x : α) (f : Fin (k+10) → α) :
    (Fin.cons x f : Fin (k+11) → α) 10 = f 9 := rfl
@[simp] theorem cons_11 {α : Type} {k : ℕ} (x : α) (f : Fin (k+11) → α) :
    (Fin.cons x f : Fin (k+12) → α) 11 = f 10 := rfl
@[simp] theorem cons_12 {α : Type} {k : ℕ} (x : α) (f : Fin (k+12) → α) :
    (Fin.cons x f : Fin (k+13) → α) 12 = f 11 := rfl
@[simp] theorem cons_13 {α : Type} {k : ℕ} (x : α) (f : Fin (k+13) → α) :
    (Fin.cons x f : Fin (k+14) → α) 13 = f 12 := rfl
@[simp] theorem cons_14 {α : Type} {k : ℕ} (x : α) (f : Fin (k+14) → α) :
    (Fin.cons x f : Fin (k+15) → α) 14 = f 13 := rfl
@[simp] theorem cons_15 {α : Type} {k : ℕ} (x : α) (f : Fin (k+15) → α) :
    (Fin.cons x f : Fin (k+16) → α) 15 = f 14 := rfl

def Term.lift {n : ℕ} : Term n → Term (n+1)
  | .var i => .var i.succ
  | .succ t => .succ t.lift
  | .val₂ t => .val₂ t.lift

@[simp] theorem Term.eval_var {n} (v : Fin n → ℕ) (i : Fin n) : (Term.var i).eval v = v i := rfl
@[simp] theorem Term.eval_succ {n} (v : Fin n → ℕ) (t : Term n) :
    (Term.succ t).eval v = t.eval v + 1 := rfl
@[simp] theorem Term.eval_val₂ {n} (v : Fin n → ℕ) (t : Term n) :
    (Term.val₂ t).eval v = V₂ (t.eval v) := rfl

@[simp] theorem Term.eval_lift {n} (t : Term n) (x : ℕ) (v : Fin n → ℕ) :
    t.lift.eval (Fin.cons x v) = t.eval v := by
  induction t with
  | var i => simp [Term.lift]
  | succ t ih => simp [Term.lift, ih]
  | val₂ t ih => simp [Term.lift, ih]

section
variable {n s : ℕ}
@[simp] theorem h_equal (t u : Term n) v (V : Fin s → Finset ℕ) :
    (Formula.equal t u : Formula n s).holds v V ↔ t.eval v = u.eval v := Iff.rfl
@[simp] theorem h_member (t : Term n) (j : Fin s) v V :
    (Formula.member t j : Formula n s).holds v V ↔ t.eval v ∈ V j := Iff.rfl
@[simp] theorem h_neg (φ : Formula n s) v V : (Formula.neg φ).holds v V ↔ ¬ φ.holds v V := Iff.rfl
@[simp] theorem h_conj (φ ψ : Formula n s) v V :
    (Formula.conj φ ψ).holds v V ↔ φ.holds v V ∧ ψ.holds v V := Iff.rfl
@[simp] theorem h_exNat (φ : Formula (n+1) s) v V :
    (Formula.exNat φ).holds v V ↔ ∃ x, φ.holds (Fin.cons x v) V := Iff.rfl
@[simp] theorem h_exSet (φ : Formula n (s+1)) v V :
    (Formula.exSet φ).holds v V ↔ ∃ X, φ.holds v (Fin.cons X V) := Iff.rfl

def Or' (φ ψ : Formula n s) : Formula n s := .neg (.conj (.neg φ) (.neg ψ))
def Imp (φ ψ : Formula n s) : Formula n s := .neg (.conj φ (.neg ψ))
def All (φ : Formula (n+1) s) : Formula n s := .neg (.exNat (.neg φ))
def Iff' (φ ψ : Formula n s) : Formula n s := .conj (Imp φ ψ) (Imp ψ φ)

@[simp] theorem h_or (φ ψ : Formula n s) v V :
    (Or' φ ψ).holds v V ↔ φ.holds v V ∨ ψ.holds v V := by simp [Or']; tauto
@[simp] theorem h_imp (φ ψ : Formula n s) v V :
    (Imp φ ψ).holds v V ↔ (φ.holds v V → ψ.holds v V) := by simp [Imp]
@[simp] theorem h_all (φ : Formula (n+1) s) v V :
    (All φ).holds v V ↔ ∀ x, φ.holds (Fin.cons x v) V := by simp [All]
@[simp] theorem h_iff (φ ψ : Formula n s) v V :
    (Iff' φ ψ).holds v V ↔ (φ.holds v V ↔ ψ.holds v V) := by simp [Iff']; tauto

/-- x ≤ y -/
def Le (t u : Term n) : Formula n s :=
  .exSet (.conj (.member u 0) (All (Imp (.member (.var 0) 0)
    (Or' (.equal (.var 0) t.lift) (.exNat (.conj (.equal (.succ (.var 0)) (.var 1))
      (.member (.var 0) 0)))))))

theorem le_iff_aux (x y : ℕ) : (∃ X : Finset ℕ, y ∈ X ∧ ∀ w ∈ X, w = x ∨ ∃ w', w' + 1 = w ∧ w' ∈ X)
    ↔ x ≤ y := by
  constructor
  · rintro ⟨X, hy, hX⟩
    have : ∀ u, u ∈ X → x ≤ u := by
      intro u
      induction u with
      | zero => intro hu; rcases hX 0 hu with h | ⟨w, hw, _⟩ <;> omega
      | succ k ih =>
        intro hu; rcases hX _ hu with h | ⟨w, hw, hw2⟩
        · omega
        · have : w = k := by omega
          subst this; have := ih hw2; omega
    exact this y hy
  · intro h
    refine ⟨Finset.Icc x y, by simp [h], ?_⟩
    intro w hw
    simp only [Finset.mem_Icc] at hw
    by_cases hwx : w = x
    · exact Or.inl hwx
    · right; exact ⟨w - 1, by omega, by simp; omega⟩

@[simp] theorem h_le (t u : Term n) v (V : Fin s → Finset ℕ) :
    (Le t u).holds v V ↔ t.eval v ≤ u.eval v := by
  rw [← le_iff_aux]
  simp [Le]

def Lt (t u : Term n) : Formula n s := Le (.succ t) u
@[simp] theorem h_lt (t u : Term n) v (V : Fin s → Finset ℕ) :
    (Lt t u).holds v V ↔ t.eval v < u.eval v := by simp [Lt]

def IsZero (t : Term n) : Formula n s := .neg (.exNat (.equal (.succ (.var 0)) t.lift))
@[simp] theorem h_isZero (t : Term n) v (V : Fin s → Finset ℕ) :
    (IsZero t).holds v V ↔ t.eval v = 0 := by
  simp [IsZero]

end
theorem V₂_self_iff (x : ℕ) : (V₂ x = x ∧ x ≠ 0) ↔ ∃ k, x = 2 ^ k := by
  constructor
  · rintro ⟨h1, h2⟩
    unfold V₂ at h1; rw [if_neg h2] at h1
    exact ⟨_, h1.symm⟩
  · rintro ⟨k, rfl⟩
    refine ⟨?_, by positivity⟩
    unfold V₂; rw [if_neg (by positivity), Nat.factorization_pow_self Nat.prime_two]

theorem dvd_iff_V₂ (k t : ℕ) : (t = 0 ∨ 2 ^ k ≤ V₂ t) ↔ 2 ^ k ∣ t := by
  by_cases ht : t = 0
  · simp [ht]
  · unfold V₂; rw [if_neg ht, Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ht,
      Nat.pow_le_pow_iff_right (by norm_num)]
    simp [ht]

section
variable {n s : ℕ}

def Pow2 (t : Term n) : Formula n s := .conj (.equal (.val₂ t) t) (.neg (IsZero t))
@[simp] theorem h_pow2 (t : Term n) v (V : Fin s → Finset ℕ) :
    (Pow2 t).holds v V ↔ ∃ k, t.eval v = 2 ^ k := by
  rw [← V₂_self_iff]; simp [Pow2]

def DvdP (p t : Term n) : Formula n s := Or' (IsZero t) (Le p (.val₂ t))
@[simp] theorem h_dvdP_raw (p t : Term n) v (V : Fin s → Finset ℕ) :
    (DvdP p t).holds v V ↔ (t.eval v = 0 ∨ p.eval v ≤ V₂ (t.eval v)) := by simp [DvdP]
theorem h_dvdP (p t : Term n) v (V : Fin s → Finset ℕ) (k : ℕ) (hp : p.eval v = 2 ^ k) :
    (DvdP p t).holds v V ↔ 2 ^ k ∣ t.eval v := by
  rw [← dvd_iff_V₂]; simp [DvdP, hp]

def NextPow (p q : Term n) : Formula n s :=
  .conj (Pow2 q) (.conj (Lt p q) (All (Imp (Pow2 (.var 0)) (Imp (Lt p.lift (.var 0)) (Le q.lift (.var 0))))))

theorem h_nextPow (p q : Term n) v (V : Fin s → Finset ℕ) (k : ℕ) (hp : p.eval v = 2 ^ k) :
    (NextPow p q).holds v V ↔ q.eval v = 2 ^ (k+1) := by
  simp only [NextPow, h_conj, h_pow2, h_lt, h_all, h_imp, Term.eval_var, Fin.cons_zero,
    Term.eval_lift, h_le, hp]
  constructor
  · rintro ⟨⟨j, hj⟩, h1, h2⟩
    rw [hj] at h1 ⊢
    have h3 := h2 (2 ^ (k+1)) ⟨k+1, rfl⟩ (Nat.pow_lt_pow_right (by norm_num) (by omega))
    rw [hj] at h3
    have a := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h1
    have b := (Nat.pow_le_pow_iff_right (by norm_num)).1 h3
    rw [show j = k + 1 by omega]
  · intro h
    refine ⟨⟨k+1, h⟩, by rw [h]; exact Nat.pow_lt_pow_right (by norm_num) (by omega), ?_⟩
    rintro x ⟨j, rfl⟩ hx
    rw [h]
    have a := (Nat.pow_lt_pow_iff_right (by norm_num)).1 hx
    exact Nat.pow_le_pow_right (by norm_num) (by omega)

def Bit (p q x : Term n) : Formula n s :=
  .exNat (.conj (Le (.var 0) x.lift) (.conj (DvdP p.lift (.var 0)) (.conj (.neg (DvdP q.lift (.var 0)))
    (All (Imp (Lt (.var 1) (.var 0)) (Imp (Le (.var 0) x.lift.lift) (.neg (DvdP q.lift.lift (.var 0)))))))))

theorem bit_aux (P x : ℕ) (hP : 0 < P) :
    (∃ t, t ≤ x ∧ P ∣ t ∧ ¬ 2 * P ∣ t ∧ ∀ w, t < w → w ≤ x → ¬ 2 * P ∣ w) ↔ x / P % 2 = 1 := by
  constructor
  · rintro ⟨t, htx, ⟨a, rfl⟩, h2, h3⟩
    have ha : a % 2 = 1 := by
      by_contra h; apply h2
      refine ⟨a / 2, ?_⟩
      have e : a = 2 * (a/2) := by omega
      conv_lhs => rw [e]
      ring
    have hxa : a ≤ x / P := (Nat.le_div_iff_mul_le hP).2 (by rw [mul_comm]; exact htx)
    have : x / P < a + 1 := by
      by_contra hc
      have e : a + 1 = 2 * ((a+1)/2) := by omega
      apply h3 (P * (a+1)) (by nlinarith) _ ⟨(a+1)/2, by conv_lhs => rw [e]
                                                         ring⟩
      have := Nat.div_mul_le_self x P
      nlinarith
    rw [show x / P = a by omega]; exact ha
  · intro h
    refine ⟨P * (x / P), Nat.mul_div_le x P, dvd_mul_right _ _, ?_, ?_⟩
    · rintro ⟨b, hb⟩
      have := Nat.eq_of_mul_eq_mul_left hP (show P * (x / P) = P * (2 * b) by rw [hb]; ring)
      omega
    · rintro w hw1 hw2 ⟨b, rfl⟩
      have h4 := Nat.lt_div_mul_add (a := x) hP
      have h5 : x / P < 2 * b := by
        by_contra hc; push Not at hc; nlinarith
      have h6 : 2 * b < x / P + 1 := by
        by_contra hc; push Not at hc; nlinarith
      omega

theorem h_bit (p q x : Term n) v (V : Fin s → Finset ℕ) (k : ℕ) (hp : p.eval v = 2 ^ k)
    (hq : q.eval v = 2 ^ (k+1)) :
    (Bit p q x).holds v V ↔ x.eval v / 2 ^ k % 2 = 1 := by
  rw [← bit_aux _ _ (by positivity)]
  simp only [Bit, h_exNat, h_conj, h_le, h_neg, h_all, h_imp, h_lt, Term.eval_var,
    Fin.cons_zero, Fin.cons_succ, Term.eval_lift, h_dvdP_raw, hp, hq, dvd_iff_V₂, Fin.cons_one]
  simp only [pow_succ, mul_comm (2 ^ k) 2]

end

def B (x k : ℕ) : Prop := x / 2 ^ k % 2 = 1

theorem B_zero (x : ℕ) : B x 0 ↔ x % 2 = 1 := by simp [B]
theorem B_succ (x k : ℕ) : B x (k+1) ↔ B (x / 2) k := by
  simp [B, Nat.div_div_eq_div_mul, pow_succ']

def AddSpec (x y z : ℕ) (κ : ℕ → Prop) : Prop :=
  ∀ k, (B z k ↔ (B x k ↔ (B y k ↔ κ k))) ∧ (κ (k+1) ↔ (B x k ∧ B y k) ∨ (κ k ∧ (B x k ∨ B y k)))

theorem addSpec_fwd : ∀ N x y z (κ : ℕ → Prop), x + y + z < N → AddSpec x y z κ →
    (κ 0 → x + y + 1 = z) ∧ (¬ κ 0 → x + y = z) := by
  intro N
  induction N with
  | zero => intro x y z κ h; omega
  | succ N ih =>
    intro x y z κ hN h
    have h0 := h 0
    simp only [B_zero] at h0
    by_cases hxyz : x + y + z = 0
    · have : x = 0 ∧ y = 0 ∧ z = 0 := by omega
      obtain ⟨rfl, rfl, rfl⟩ := this
      simp at h0
      simp [h0.1]
    have h' : AddSpec (x/2) (y/2) (z/2) (fun k => κ (k+1)) := by
      intro k; have := h (k+1); simp only [B_succ] at this; exact this
    have := ih (x/2) (y/2) (z/2) _ (by omega) h'
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
    rcases Nat.mod_two_eq_zero_or_one z with hz | hz <;>
    by_cases a : κ 0 <;> by_cases b : κ 1 <;> simp [a, b, hx, hy, hz] at h0 this ⊢ <;> omega

theorem addSpec_bwd : ∀ N x y z c, x + y + z < N → c ≤ 1 → x + y + c = z →
    ∃ κ : ℕ → Prop, (κ 0 ↔ c = 1) ∧ AddSpec x y z κ ∧ ∃ M, ∀ k, M ≤ k → ¬ κ k := by
  intro N
  induction N with
  | zero => intro x y z c h; omega
  | succ N ih =>
    intro x y z c hN hc he
    by_cases hxyz : x + y + z = 0
    · have : x = 0 ∧ y = 0 ∧ z = 0 := by omega
      obtain ⟨rfl, rfl, rfl⟩ := this
      refine ⟨fun _ => False, by simp; omega, ?_, 0, fun _ _ h => h⟩
      intro k; simp [B]
    obtain ⟨κ', h1, h2, M, hM⟩ := ih (x/2) (y/2) (z/2) ((x % 2 + y % 2 + c) / 2) (by omega)
      (by omega) (by omega)
    refine ⟨fun k => Nat.rec (c = 1) (fun j _ => κ' j) k, by simp, ?_, M+1, ?_⟩
    · intro k
      cases k with
      | zero =>
        show (B z 0 ↔ (B x 0 ↔ (B y 0 ↔ c = 1))) ∧ (κ' 0 ↔ _)
        simp only [B_zero, h1]
        rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
        rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
        rcases Nat.mod_two_eq_zero_or_one z with hz | hz <;>
        interval_cases c <;> simp [hx, hy, hz] <;> omega
      | succ k =>
        have := h2 k
        simp only [B_succ]
        exact this
    · intro k hk h
      cases k with
      | zero => omega
      | succ k => exact hM k (by omega) h

section
variable {n s : ℕ}

def Xor3 (a b c : Formula n s) : Formula n s := Iff' a (Iff' b c)
def Maj (a b c : Formula n s) : Formula n s := Or' (.conj a b) (.conj c (Or' a b))

theorem bit_cons (t : Term n) (k : ℕ) (v : Fin n → ℕ) (V : Fin s → Finset ℕ) :
    (Bit (.var 1) (.var 0) t.lift.lift : Formula (n+2) s).holds
      (Fin.cons (2^(k+1)) (Fin.cons (2^k) v)) V ↔ B (t.eval v) k := by
  rw [h_bit _ _ _ _ _ k rfl rfl]; simp [B]

def Add (x y z : Term n) : Formula n s :=
  .exSet (.conj (.exNat (.conj (IsZero (.var 0)) (.neg (.member (.succ (.var 0)) 0))))
    (All (All (Imp (Pow2 (.var 1)) (Imp (NextPow (.var 1) (.var 0))
      (.conj (Iff' (Bit (.var 1) (.var 0) z.lift.lift)
          (Xor3 (Bit (.var 1) (.var 0) x.lift.lift) (Bit (.var 1) (.var 0) y.lift.lift) (.member (.var 1) 0)))
        (Iff' (.member (.var 0) 0)
          (Maj (Bit (.var 1) (.var 0) x.lift.lift) (Bit (.var 1) (.var 0) y.lift.lift) (.member (.var 1) 0)))))))))

theorem h_add_raw (x y z : Term n) v (V : Fin s → Finset ℕ) :
    (Add x y z).holds v V ↔ ∃ C : Finset ℕ, 1 ∉ C ∧
      AddSpec (x.eval v) (y.eval v) (z.eval v) (fun k => 2 ^ k ∈ C) := by
  simp only [Add, h_exSet, h_conj, h_exNat, h_isZero, h_neg, h_member, h_all, h_imp, h_pow2,
    Term.eval_var, Term.eval_succ, Fin.cons_zero, Fin.cons_one]
  apply exists_congr; intro C
  apply and_congr
  · simp
  constructor
  · intro h k
    have := h (2 ^ k) (2 ^ (k+1)) ⟨k, by simp⟩
      ((h_nextPow (.var 1) (.var 0) _ _ k rfl).2 rfl)
    simp only [Xor3, Maj, h_conj, h_iff, h_or, h_member, Term.eval_var, Fin.cons_zero, Fin.cons_one,
      bit_cons] at this
    exact this
  · rintro h p q ⟨k, hk⟩ hn
    try simp only [Term.eval_var, Fin.cons_one, Fin.cons_zero] at hk
    subst hk
    have hq := (h_nextPow (.var 1) (.var 0) _ _ k rfl).1 hn
    try simp only [Term.eval_var, Fin.cons_zero] at hq
    subst hq
    simp only [Xor3, Maj, h_conj, h_iff, h_or, h_member, Term.eval_var, Fin.cons_zero, Fin.cons_one,
      bit_cons]
    exact h k

@[simp] theorem h_add (x y z : Term n) v (V : Fin s → Finset ℕ) :
    (Add x y z).holds v V ↔ x.eval v + y.eval v = z.eval v := by
  rw [h_add_raw]
  constructor
  · rintro ⟨C, h1, h2⟩
    have := addSpec_fwd _ _ _ _ _ (Nat.lt_succ_self _) h2
    exact this.2 (by simpa using h1)
  · intro h
    obtain ⟨κ, h0, hs, M, hM⟩ := addSpec_bwd _ _ _ _ 0 (Nat.lt_succ_self _) (by omega) (by simpa using h)
    classical
    refine ⟨((Finset.range M).filter κ).image (2 ^ ·), ?_, ?_⟩
    · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, not_exists, not_and]
      intro j hj h1
      have : j = 0 := Nat.pow_right_injective (le_refl 2) (by simpa using h1)
      subst this; exact absurd (h0.1 hj.2) (by omega)
    · have key : ∀ k, (2 ^ k ∈ ((Finset.range M).filter κ).image (2 ^ ·)) ↔ κ k := by
        intro k
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨j, ⟨_, hj⟩, he⟩
          have : j = k := Nat.pow_right_injective (le_refl 2) he
          subst this; exact hj
        · intro hk
          refine ⟨k, ⟨?_, hk⟩, rfl⟩
          by_contra hc; exact hM k (by omega) hk
      simp only [key]; exact hs
end

def ConsP (X : Finset ℕ) (u v : ℕ) : Prop := u ∈ X ∧ v ∈ X ∧ u < v ∧ ∀ t ∈ X, ¬ (u < t ∧ t < v)

theorem consP_pred (X : Finset ℕ) (u : ℕ) (h0 : 0 ∈ X) (hu : u ∈ X) (hpos : 0 < u) :
    ∃ t, ConsP X t u := by
  have hne : (X.filter (· < u)).Nonempty := ⟨0, by simp [h0, hpos]⟩
  refine ⟨(X.filter (· < u)).max' hne, ?_⟩
  have hm := Finset.max'_mem _ hne
  simp only [Finset.mem_filter] at hm
  refine ⟨hm.1, hu, hm.2, ?_⟩
  rintro t ht ⟨h1, h2⟩
  have := Finset.le_max' (X.filter (· < u)) t (by simp [ht, h2])
  omega

def SqSpec (x y : ℕ) : Prop :=
  (x = 0 ∧ y = 0) ∨ ∃ X : Finset ℕ, (0 ∈ X ∧ 1 ∈ X) ∧ y ∈ X ∧ (∀ t ∈ X, t ≤ y) ∧
    (∀ u v w, ConsP X u v → ConsP X v w → w + u = v + v + 2) ∧
    (∃ u, ConsP X u y ∧ u + (x + x) = y + 1)

theorem sqSpec_iff (x y : ℕ) : SqSpec x y ↔ y = x * x := by
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨X, ⟨h0, h1⟩, hy, hmax, hstep, u, hu, hux⟩)
    · rfl
    have claim : ∀ u, ∀ v, ConsP X u v → ∃ i, u = i * i ∧ v = (i+1) * (i+1) := by
      intro u
      induction u using Nat.strong_induction_on with
      | _ u ih =>
        intro v huv
        rcases Nat.eq_zero_or_pos u with rfl | hpos
        · refine ⟨0, rfl, ?_⟩
          obtain ⟨_, hv, hlt, hb⟩ := huv
          by_contra hne
          exact hb 1 h1 ⟨by omega, by omega⟩
        · obtain ⟨t, ht⟩ := consP_pred X u h0 huv.1 hpos
          obtain ⟨i, rfl, rfl⟩ := ih t ht.2.2.1 _ ht
          have := hstep _ _ _ ht huv
          refine ⟨i+1, rfl, ?_⟩
          nlinarith
    obtain ⟨i, rfl, rfl⟩ := claim u y hu
    have : x = i + 1 := by nlinarith
    subst this; rfl
  · intro hy
    subst hy
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · left; simp
    right
    refine ⟨(Finset.range (x+1)).image (fun i => i * i), ⟨by simp, ?_⟩, ?_, ?_, ?_, ?_⟩
    · simp only [Finset.mem_image, Finset.mem_range]; exact ⟨1, by omega, rfl⟩
    · simp only [Finset.mem_image, Finset.mem_range]; exact ⟨x, by omega, rfl⟩
    · simp only [Finset.mem_image, Finset.mem_range]
      rintro t ⟨i, hi, rfl⟩
      exact Nat.mul_self_le_mul_self (by omega)
    · have cons_iff : ∀ u v, ConsP ((Finset.range (x+1)).image (fun i => i * i)) u v →
          ∃ i, u = i * i ∧ v = (i+1)*(i+1) := by
        rintro u v ⟨hu, hv, hlt, hb⟩
        simp only [Finset.mem_image, Finset.mem_range] at hu hv
        obtain ⟨i, hi, rfl⟩ := hu
        obtain ⟨j, hj, rfl⟩ := hv
        have hij : i < j := Nat.mul_self_lt_mul_self_iff.1 hlt
        refine ⟨i, rfl, ?_⟩
        by_contra hne
        have hj' : i + 1 < j := by
          rcases Nat.lt_or_ge (i+1) j with h | h
          · exact h
          · exfalso; apply hne; rw [show j = i + 1 by omega]
        apply hb ((i+1)*(i+1)) (by simp; exact ⟨i+1, by omega, rfl⟩)
        exact ⟨Nat.mul_self_lt_mul_self (by omega), Nat.mul_self_lt_mul_self hj'⟩
      intro u v w huv hvw
      obtain ⟨i, rfl, rfl⟩ := cons_iff u v huv
      obtain ⟨j, hj, rfl⟩ := cons_iff _ w hvw
      have : j = i + 1 := by nlinarith
      subst this; ring
    · obtain ⟨m, rfl⟩ : ∃ m, x = m + 1 := ⟨x - 1, by omega⟩
      refine ⟨m * m, ⟨by simp; exact ⟨m, by omega, rfl⟩, by simp; exact ⟨m+1, by omega, rfl⟩,
        Nat.mul_self_lt_mul_self (by omega), ?_⟩, by ring⟩
      simp only [Finset.mem_image, Finset.mem_range]
      rintro t ⟨i, hi, rfl⟩ ⟨h1, h2⟩
      have a := Nat.mul_self_lt_mul_self_iff.1 h1
      have b := Nat.mul_self_lt_mul_self_iff.1 h2
      omega

section
variable {n s : ℕ}

def ConsF (t u : Term n) (j : Fin s) : Formula n s :=
  .conj (.member t j) (.conj (.member u j) (.conj (Lt t u)
    (All (Imp (.member (.var 0) j) (.neg (.conj (Lt t.lift (.var 0)) (Lt (.var 0) u.lift)))))))

@[simp] theorem h_consF (t u : Term n) (j : Fin s) v V :
    (ConsF t u j).holds v V ↔ ConsP (V j) (t.eval v) (u.eval v) := by
  simp [ConsF, ConsP]

def Sq (x y : Term n) : Formula n s :=
  let S1 : Formula n (s+1) := .exNat (.conj (IsZero (.var 0)) (.conj (.member (.var 0) 0) (.member (.succ (.var 0)) 0)))
  let S2 : Formula n (s+1) := .member y 0
  let S3 : Formula n (s+1) := All (Imp (.member (.var 0) 0) (Le (.var 0) y.lift))
  let S4 : Formula n (s+1) := All (All (All (Imp (ConsF (.var 2) (.var 1) 0) (Imp (ConsF (.var 1) (.var 0) 0)
    (.exNat (.conj (Add (.var 2) (.var 2) (.var 0)) (Add (.var 1) (.var 3) (.succ (.succ (.var 0))))))))))
  let S5 : Formula n (s+1) := .exNat (.conj (ConsF (.var 0) y.lift 0)
    (.exNat (.conj (Add x.lift.lift x.lift.lift (.var 0)) (Add (.var 1) (.var 0) (.succ y.lift.lift)))))
  Or' (.conj (IsZero x) (IsZero y)) (.exSet (.conj S1 (.conj S2 (.conj S3 (.conj S4 S5)))))

@[simp] theorem h_sq (x y : Term n) v (V : Fin s → Finset ℕ) :
    (Sq x y).holds v V ↔ y.eval v = x.eval v * x.eval v := by
  rw [← sqSpec_iff, SqSpec]
  simp only [Sq, h_or, h_conj, h_isZero, h_exSet, h_exNat, h_member, h_all, h_imp, h_le, h_consF,
    h_add, Term.eval_var, Term.eval_succ, Term.eval_lift, Fin.cons_zero, Fin.cons_one, cons_2, cons_3]
  apply or_congr Iff.rfl
  apply exists_congr; intro X
  try simp only [Fin.cons_zero]
  constructor
  · rintro ⟨⟨z, rfl, h0, h1⟩, hy, hmax, hstep, u, hu, t, rfl, ht⟩
    refine ⟨⟨h0, h1⟩, hy, hmax, ?_, u, hu, by omega⟩
    intro a b c hab hbc
    obtain ⟨r, hr1, hr2⟩ := hstep a b c hab hbc
    omega
  · rintro ⟨⟨h0, h1⟩, hy, hmax, hstep, u, hu, hux⟩
    refine ⟨⟨0, rfl, h0, h1⟩, hy, hmax, ?_, u, hu, _, rfl, by omega⟩
    intro a b c hab hbc
    exact ⟨b + b, rfl, by have := hstep a b c hab hbc; omega⟩

def PairF (a b z : Term n) : Formula n s :=
  Or' (.conj (Lt a b) (.exNat (.conj (Sq b.lift (.var 0)) (Add (.var 0) a.lift z.lift))))
    (.conj (Le b a) (.exNat (.conj (Sq a.lift (.var 0))
      (.exNat (.conj (Add (.var 1) a.lift.lift (.var 0)) (Add (.var 0) b.lift.lift z.lift.lift))))))

@[simp] theorem h_pairF (a b z : Term n) v (V : Fin s → Finset ℕ) :
    (PairF a b z).holds v V ↔ z.eval v = Nat.pair (a.eval v) (b.eval v) := by
  simp only [PairF, h_or, h_conj, h_lt, h_le, h_exNat, h_sq, h_add, Term.eval_var, Term.eval_lift,
    Fin.cons_zero, Fin.cons_one, Fin.cons_succ]
  unfold Nat.pair
  split_ifs with h
  · constructor
    · rintro (⟨_, _, h1, h2⟩ | ⟨h2, _⟩)
      · rw [← h2, h1]
      · omega
    · intro hz; left; exact ⟨h, _, rfl, by rw [hz]⟩
  · constructor
    · rintro (⟨h2, _⟩ | ⟨_, _, h1, _, h3, h4⟩)
      · omega
      · rw [← h4, ← h3, h1]
    · intro hz; right; exact ⟨by omega, _, rfl, _, rfl, by rw [hz]⟩
end

def T (e a r : ℕ) : ℕ := Nat.pair e (Nat.pair a r)

def Term.succN {n : ℕ} : ℕ → Term n → Term n
  | 0, t => t
  | k+1, t => .succ (Term.succN k t)

@[simp] theorem Term.eval_succN {n} (k : ℕ) (t : Term n) v : (t.succN k).eval v = t.eval v + k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Term.succN, ih]; omega

section
variable {n s : ℕ}

def EqConst (t : Term n) (k : ℕ) : Formula n s :=
  .exNat (.conj (IsZero (.var 0)) (.equal t.lift ((Term.var 0).succN k)))
@[simp] theorem h_eqConst (t : Term n) k v (V : Fin s → Finset ℕ) :
    (EqConst t k).holds v V ↔ t.eval v = k := by simp [EqConst]

def Times4Plus (P e : Term n) (k : ℕ) : Formula n s :=
  .exNat (.conj (Add P.lift P.lift (.var 0)) (.exNat (.conj (Add (.var 1) (.var 1) (.var 0))
    (.equal e.lift.lift ((Term.var 0).succN k)))))
@[simp] theorem h_times4Plus (P e : Term n) k v (V : Fin s → Finset ℕ) :
    (Times4Plus P e k).holds v V ↔ e.eval v = 4 * P.eval v + k := by
  simp [Times4Plus]; omega

def IsPairCode (f g e : Term n) (k : ℕ) : Formula n s :=
  .exNat (.conj (PairF f.lift g.lift (.var 0)) (Times4Plus (.var 0) e.lift k))
@[simp] theorem h_isPairCode (f g e : Term n) k v (V : Fin s → Finset ℕ) :
    (IsPairCode f g e k).holds v V ↔ e.eval v = 4 * Nat.pair (f.eval v) (g.eval v) + k := by
  simp [IsPairCode]

def TF (e a r x : Term n) : Formula n s :=
  .exNat (.conj (PairF a.lift r.lift (.var 0)) (PairF e.lift (.var 0) x.lift))
@[simp] theorem h_TF (e a r x : Term n) v (V : Fin s → Finset ℕ) :
    (TF e a r x).holds v V ↔ x.eval v = T (e.eval v) (a.eval v) (r.eval v) := by
  simp [TF, T]

def MemT (e a r : Term n) (j : Fin s) : Formula n s :=
  .exNat (.conj (TF e.lift a.lift r.lift (.var 0)) (.member (.var 0) j))
@[simp] theorem h_memT (e a r : Term n) j v (V : Fin s → Finset ℕ) :
    (MemT e a r j).holds v V ↔ T (e.eval v) (a.eval v) (r.eval v) ∈ V j := by
  simp [MemT]

def C0 (e a r : Term n) (_j : Fin s) : Formula n s := .conj (EqConst e 0) (EqConst r 0)
def C1 (e a r : Term n) (_j : Fin s) : Formula n s := .conj (EqConst e 1) (.equal r (.succ a))
def C2 (e a r : Term n) (_j : Fin s) : Formula n s :=
  .conj (EqConst e 2) (.exNat (PairF r.lift (.var 0) a.lift))
def C3 (e a r : Term n) (_j : Fin s) : Formula n s :=
  .conj (EqConst e 3) (.exNat (PairF (.var 0) r.lift a.lift))
def C4 (e a r : Term n) (j : Fin s) : Formula n s :=
  .exNat (.exNat (.conj (IsPairCode (.var 1) (.var 0) e.lift.lift 4)
    (.exNat (.exNat (.conj (PairF (.var 1) (.var 0) r.lift.lift.lift.lift)
      (.conj (MemT (.var 3) a.lift.lift.lift.lift (.var 1) j) (MemT (.var 2) a.lift.lift.lift.lift (.var 0) j)))))))
def C5 (e a r : Term n) (j : Fin s) : Formula n s :=
  .exNat (.exNat (.conj (IsPairCode (.var 1) (.var 0) e.lift.lift 6)
    (.exNat (.conj (MemT (.var 1) a.lift.lift.lift (.var 0) j) (MemT (.var 2) (.var 0) r.lift.lift.lift j)))))
def C6 (e a r : Term n) (j : Fin s) : Formula n s :=
  -- context after ∃ f g : g = 0, f = 1
  let base : Formula (n+2) s :=
    .exNat (.exNat (.conj (IsZero (.var 0)) (.conj (PairF (.var 1) (.var 0) a.lift.lift.lift.lift)
      (MemT (.var 3) (.var 1) r.lift.lift.lift.lift j))))
  -- inner context n+8 : p3 p2 p1 t m a' g f
  let s3 : Formula (n+8) s :=
    .conj (PairF (.var 5) (.var 1) (.var 0)) (MemT (.var 6) (.var 0) r.lift.lift.lift.lift.lift.lift.lift.lift j)
  -- context n+7 : p2 p1 t m a' g f
  let s2 : Formula (n+7) s := .conj (PairF (.var 3) (.var 2) (.var 0)) (.exNat s3)
  -- context n+6 : p1 t m a' g f
  let s1 : Formula (n+6) s := .conj (PairF (.var 3) (.var 2) (.var 0))
      (.conj (MemT e.lift.lift.lift.lift.lift.lift (.var 0) (.var 1) j) (.exNat s2))
  -- context n+5 : t m a' g f
  let st : Formula (n+5) s := .conj (PairF (.var 2) (.succ (.var 1)) a.lift.lift.lift.lift.lift) (.exNat s1)
  let step : Formula (n+2) s := .exNat (.exNat (.exNat st))
  .exNat (.exNat (.conj (IsPairCode (.var 1) (.var 0) e.lift.lift 5) (Or' base step)))
def C7 (e a r : Term n) (j : Fin s) : Formula n s :=
  -- context n+3 : m a' f
  let hz : Formula (n+3) s := .exNat (.conj (PairF (.var 2) r.lift.lift.lift.lift (.var 0))
          (.exNat (.conj (IsZero (.var 0)) (MemT (.var 4) (.var 1) (.var 0) j))))
  -- context n+4 : k m a' f
  let body : Formula (n+4) s := .exNat (.exNat (.conj (PairF (.var 4) (.var 2) (.var 0))
            (MemT (.var 5) (.var 0) (.succ (.var 1)) j)))
  let hall : Formula (n+3) s := All (Imp (Le (.var 1) (.var 0)) (Imp (Lt (.var 0) r.lift.lift.lift.lift) body))
  .exNat (.conj (Times4Plus (.var 0) e.lift 7)
    (.exNat (.exNat (.conj (PairF (.var 1) (.var 0) a.lift.lift.lift)
      (.conj (Le (.var 0) r.lift.lift.lift) (.conj hz hall))))))

@[simp] theorem h_C0 (e a r : Term n) j v (V : Fin s → Finset ℕ) :
    (C0 e a r j).holds v V ↔ e.eval v = 0 ∧ r.eval v = 0 := by simp [C0]
@[simp] theorem h_C1 (e a r : Term n) j v (V : Fin s → Finset ℕ) :
    (C1 e a r j).holds v V ↔ e.eval v = 1 ∧ r.eval v = a.eval v + 1 := by simp [C1]
@[simp] theorem h_C2 (e a r : Term n) j v (V : Fin s → Finset ℕ) :
    (C2 e a r j).holds v V ↔ e.eval v = 2 ∧ ∃ b, a.eval v = Nat.pair (r.eval v) b := by simp [C2]
@[simp] theorem h_C3 (e a r : Term n) j v (V : Fin s → Finset ℕ) :
    (C3 e a r j).holds v V ↔ e.eval v = 3 ∧ ∃ b, a.eval v = Nat.pair b (r.eval v) := by simp [C3]
@[simp] theorem h_C4 (e a r : Term n) j v (V : Fin s → Finset ℕ) :
    (C4 e a r j).holds v V ↔ ∃ f g, e.eval v = 4 * Nat.pair f g + 4 ∧ ∃ r1 r2,
      r.eval v = Nat.pair r1 r2 ∧ T f (a.eval v) r1 ∈ V j ∧ T g (a.eval v) r2 ∈ V j := by
  simp [C4]
@[simp] theorem h_C5 (e a r : Term n) j v (V : Fin s → Finset ℕ) :
    (C5 e a r j).holds v V ↔ ∃ f g, e.eval v = 4 * Nat.pair f g + 6 ∧ ∃ b,
      T g (a.eval v) b ∈ V j ∧ T f b (r.eval v) ∈ V j := by
  simp [C5]
@[simp] theorem h_C6 (e a r : Term n) j v (V : Fin s → Finset ℕ) :
    (C6 e a r j).holds v V ↔ ∃ f g, e.eval v = 4 * Nat.pair f g + 5 ∧
      ((∃ a', a.eval v = Nat.pair a' 0 ∧ T f a' (r.eval v) ∈ V j) ∨
       (∃ a' m t, a.eval v = Nat.pair a' (m+1) ∧ T (e.eval v) (Nat.pair a' m) t ∈ V j ∧
          T g (Nat.pair a' (Nat.pair m t)) (r.eval v) ∈ V j)) := by
  simp [C6]
@[simp] theorem h_C7 (e a r : Term n) j v (V : Fin s → Finset ℕ) :
    (C7 e a r j).holds v V ↔ ∃ f, e.eval v = 4 * f + 7 ∧ ∃ a' m, a.eval v = Nat.pair a' m ∧
      m ≤ r.eval v ∧ T f (Nat.pair a' (r.eval v)) 0 ∈ V j ∧
      ∀ k, m ≤ k → k < r.eval v → ∃ u, T f (Nat.pair a' k) (u+1) ∈ V j := by
  simp [C7]
end

def CaseP (S : Finset ℕ) (e a r : ℕ) : Prop :=
  (e = 0 ∧ r = 0) ∨ (e = 1 ∧ r = a + 1) ∨ (e = 2 ∧ ∃ b, a = Nat.pair r b) ∨
  (e = 3 ∧ ∃ b, a = Nat.pair b r) ∨
  (∃ f g, e = 4 * Nat.pair f g + 4 ∧ ∃ r1 r2, r = Nat.pair r1 r2 ∧ T f a r1 ∈ S ∧ T g a r2 ∈ S) ∨
  (∃ f g, e = 4 * Nat.pair f g + 6 ∧ ∃ b, T g a b ∈ S ∧ T f b r ∈ S) ∨
  (∃ f g, e = 4 * Nat.pair f g + 5 ∧
      ((∃ a', a = Nat.pair a' 0 ∧ T f a' r ∈ S) ∨
       (∃ a' m t, a = Nat.pair a' (m+1) ∧ T e (Nat.pair a' m) t ∈ S ∧
          T g (Nat.pair a' (Nat.pair m t)) r ∈ S))) ∨
  (∃ f, e = 4 * f + 7 ∧ ∃ a' m, a = Nat.pair a' m ∧ m ≤ r ∧ T f (Nat.pair a' r) 0 ∈ S ∧
      ∀ k, m ≤ k → k < r → ∃ u, T f (Nat.pair a' k) (u+1) ∈ S)

def ValidP (S : Finset ℕ) (x : ℕ) : Prop := ∃ e a r, x = T e a r ∧ CaseP S e a r

def HaltsP (c : ℕ) : Prop := ∃ S : Finset ℕ, (∃ r, T c 0 r ∈ S) ∧ ∀ x ∈ S, ValidP S x

section
variable {n s : ℕ}
def CaseF (e a r : Term n) (j : Fin s) : Formula n s :=
  Or' (C0 e a r j) (Or' (C1 e a r j) (Or' (C2 e a r j) (Or' (C3 e a r j) (Or' (C4 e a r j)
    (Or' (C5 e a r j) (Or' (C6 e a r j) (C7 e a r j)))))))

@[simp] theorem h_caseF (e a r : Term n) j v (V : Fin s → Finset ℕ) :
    (CaseF e a r j).holds v V ↔ CaseP (V j) (e.eval v) (a.eval v) (r.eval v) := by
  simp only [CaseF, h_or, h_C0, h_C1, h_C2, h_C3, h_C4, h_C5, h_C6, h_C7, CaseP]

def ValidF (x : Term n) (j : Fin s) : Formula n s :=
  .exNat (.exNat (.exNat (.conj (TF (.var 2) (.var 1) (.var 0) x.lift.lift.lift) (CaseF (.var 2) (.var 1) (.var 0) j))))

@[simp] theorem h_validF (x : Term n) j v (V : Fin s → Finset ℕ) :
    (ValidF x j).holds v V ↔ ValidP (V j) (x.eval v) := by
  simp [ValidF, ValidP]

def HaltsF (c : Term n) : Formula n s :=
  .exSet (.conj (.exNat (.exNat (.conj (IsZero (.var 0)) (MemT c.lift.lift (.var 0) (.var 1) 0))))
    (All (Imp (.member (.var 0) 0) (ValidF (.var 0) 0))))

@[simp] theorem h_haltsF (c : Term n) v (V : Fin s → Finset ℕ) :
    (HaltsF c).holds v V ↔ HaltsP (c.eval v) := by
  simp [HaltsF, HaltsP]
end

theorem T_inj {e a r e' a' r' : ℕ} (h : T e a r = T e' a' r') : e = e' ∧ a = a' ∧ r = r' := by
  unfold T at h
  simp only [Nat.pair_eq_pair] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

theorem valid_T {S : Finset ℕ} {e a r : ℕ} (h : ValidP S (T e a r)) : CaseP S e a r := by
  obtain ⟨e', a', r', h1, h2⟩ := h
  obtain ⟨rfl, rfl, rfl⟩ := T_inj h1
  exact h2

open Nat.Partrec Nat.Partrec.Code in
theorem sound (S : Finset ℕ) (hS : ∀ x ∈ S, ValidP S x) :
    ∀ (c : Code) a r, T (encodeCode c) a r ∈ S → r ∈ eval c a := by
  intro c
  induction c with
  | zero =>
    intro a r hm
    rcases valid_T (hS _ hm) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, b, h2⟩ | ⟨h1, b, h2⟩ |
      ⟨f, g, h1, r1, r2, h2, h3, h4⟩ | ⟨f, g, h1, b, h2, h3⟩ | ⟨f, g, h1, _⟩ | ⟨f, h1, _⟩ <;>
      simp only [encodeCode] at h1 <;> try omega
    subst h2; exact Part.mem_some _
  | succ =>
    intro a r hm
    rcases valid_T (hS _ hm) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, b, h2⟩ | ⟨h1, b, h2⟩ |
      ⟨f, g, h1, r1, r2, h2, h3, h4⟩ | ⟨f, g, h1, b, h2, h3⟩ | ⟨f, g, h1, _⟩ | ⟨f, h1, _⟩ <;>
      simp only [encodeCode] at h1 <;> try omega
    subst h2; simp [eval]
  | left =>
    intro a r hm
    rcases valid_T (hS _ hm) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, b, h2⟩ | ⟨h1, b, h2⟩ |
      ⟨f, g, h1, r1, r2, h2, h3, h4⟩ | ⟨f, g, h1, b, h2, h3⟩ | ⟨f, g, h1, _⟩ | ⟨f, h1, _⟩ <;>
      simp only [encodeCode] at h1 <;> try omega
    subst h2; simp [eval]
  | right =>
    intro a r hm
    rcases valid_T (hS _ hm) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, b, h2⟩ | ⟨h1, b, h2⟩ |
      ⟨f, g, h1, r1, r2, h2, h3, h4⟩ | ⟨f, g, h1, b, h2, h3⟩ | ⟨f, g, h1, _⟩ | ⟨f, h1, _⟩ <;>
      simp only [encodeCode] at h1 <;> try omega
    subst h2; simp [eval]
  | pair cf cg ihf ihg =>
    intro a r hm
    rcases valid_T (hS _ hm) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, b, h2⟩ | ⟨h1, b, h2⟩ |
      ⟨f, g, h1, r1, r2, h2, h3, h4⟩ | ⟨f, g, h1, b, h2, h3⟩ | ⟨f, g, h1, _⟩ | ⟨f, h1, _⟩ <;>
      simp only [encodeCode] at h1 <;> try omega
    have : Nat.pair f g = Nat.pair (encodeCode cf) (encodeCode cg) := by omega
    simp only [Nat.pair_eq_pair] at this
    obtain ⟨rfl, rfl⟩ := this
    subst h2
    have := ihf _ _ h3
    have := ihg _ _ h4
    exact Part.mem_bind (Part.mem_map Nat.pair ‹r1 ∈ cf.eval a›) (Part.mem_map _ this)
  | comp cf cg ihf ihg =>
    intro a r hm
    rcases valid_T (hS _ hm) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, b, h2⟩ | ⟨h1, b, h2⟩ |
      ⟨f, g, h1, r1, r2, h2, h3, h4⟩ | ⟨f, g, h1, b, h2, h3⟩ | ⟨f, g, h1, _⟩ | ⟨f, h1, _⟩ <;>
      simp only [encodeCode] at h1 <;> try omega
    have : Nat.pair f g = Nat.pair (encodeCode cf) (encodeCode cg) := by omega
    simp only [Nat.pair_eq_pair] at this
    obtain ⟨rfl, rfl⟩ := this
    have := ihg _ _ h2
    have := ihf _ _ h3
    exact Part.mem_bind ‹b ∈ cg.eval a› this
  | prec cf cg ihf ihg =>
    have inner : ∀ m a' r, T (encodeCode (prec cf cg)) (Nat.pair a' m) r ∈ S →
        r ∈ eval (prec cf cg) (Nat.pair a' m) := by
      intro m
      induction m with
      | zero =>
        intro a' r hm
        rcases valid_T (hS _ hm) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, b, h2⟩ | ⟨h1, b, h2⟩ |
          ⟨f, g, h1, r1, r2, h2, h3, h4⟩ | ⟨f, g, h1, b, h2, h3⟩ | ⟨f, g, h1, h2⟩ | ⟨f, h1, _⟩ <;>
          simp only [encodeCode] at h1 <;> try omega
        have : Nat.pair f g = Nat.pair (encodeCode cf) (encodeCode cg) := by omega
        simp only [Nat.pair_eq_pair] at this
        obtain ⟨rfl, rfl⟩ := this
        rcases h2 with ⟨a'', h2, h3⟩ | ⟨a'', m', t, h2, h3, h4⟩
        · simp only [Nat.pair_eq_pair] at h2
          obtain ⟨rfl, -⟩ := h2
          have := ihf _ _ h3
          simpa [eval] using this
        · simp only [Nat.pair_eq_pair] at h2; omega
      | succ m ih =>
        intro a' r hm
        rcases valid_T (hS _ hm) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, b, h2⟩ | ⟨h1, b, h2⟩ |
          ⟨f, g, h1, r1, r2, h2, h3, h4⟩ | ⟨f, g, h1, b, h2, h3⟩ | ⟨f, g, h1, h2⟩ | ⟨f, h1, _⟩ <;>
          simp only [encodeCode] at h1 <;> try omega
        have : Nat.pair f g = Nat.pair (encodeCode cf) (encodeCode cg) := by omega
        simp only [Nat.pair_eq_pair] at this
        obtain ⟨rfl, rfl⟩ := this
        rcases h2 with ⟨a'', h2, h3⟩ | ⟨a'', m', t, h2, h3, h4⟩
        · simp only [Nat.pair_eq_pair] at h2; omega
        · simp only [Nat.pair_eq_pair] at h2
          obtain ⟨rfl, h2⟩ := h2
          obtain rfl : m' = m := by omega
          have h5 := ih _ _ h3
          have h6 := ihg _ _ h4
          simp only [eval, Nat.unpaired, Nat.unpair_pair] at h5 ⊢
          exact Part.mem_bind h5 h6
    intro a r hm
    rw [← Nat.pair_unpair a] at hm ⊢
    exact inner _ _ _ hm
  | rfind' cf ihf =>
    intro a r hm
    rcases valid_T (hS _ hm) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, b, h2⟩ | ⟨h1, b, h2⟩ |
      ⟨f, g, h1, r1, r2, h2, h3, h4⟩ | ⟨f, g, h1, b, h2, h3⟩ | ⟨f, g, h1, h2⟩ | ⟨f, h1, a', m, h2, h3, h4, h5⟩ <;>
      simp only [encodeCode] at h1 <;> try omega
    obtain rfl : f = encodeCode cf := by omega
    subst h2
    have h6 := ihf _ _ h4
    simp only [eval, Nat.unpaired, Nat.unpair_pair]
    refine (Part.mem_map_iff _).2 ⟨r - m, ?_, by omega⟩
    refine Nat.mem_rfind.2 ⟨?_, ?_⟩
    · rw [show r - m + m = r by omega]
      simpa using Part.mem_map (fun x => decide (x = 0)) h6
    · intro k hk
      obtain ⟨u, hu⟩ := h5 (k + m) (by omega) (by omega)
      have := Part.mem_map (fun x => decide (x = 0)) (ihf _ _ hu)
      simpa using this

def Good (S : Finset ℕ) : Prop := ∀ x ∈ S, ValidP S x

theorem caseP_mono {S S' : Finset ℕ} (hS : S ⊆ S') {e a r : ℕ} (h : CaseP S e a r) : CaseP S' e a r := by
  unfold CaseP at h ⊢
  rcases h with h | h | h | h | ⟨f, g, h1, r1, r2, h2, h3, h4⟩ | ⟨f, g, h1, b, h2, h3⟩ |
    ⟨f, g, h1, ⟨a', h2, h3⟩ | ⟨a', m, t, h2, h3, h4⟩⟩ | ⟨f, h1, a', m, h2, h3, h4, h5⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨f, g, h1, r1, r2, h2, hS h3, hS h4⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨f, g, h1, b, hS h2, hS h3⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨f, g, h1, Or.inl ⟨a', h2, hS h3⟩⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨f, g, h1, Or.inr ⟨a', m, t, h2, hS h3, hS h4⟩⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨f, h1, a', m, h2, h3, hS h4, fun k hk1 hk2 => (h5 k hk1 hk2).imp fun u hu => hS hu⟩))))))

theorem validP_mono {S S' : Finset ℕ} (hS : S ⊆ S') {x : ℕ} (h : ValidP S x) : ValidP S' x := by
  obtain ⟨e, a, r, h1, h2⟩ := h
  exact ⟨e, a, r, h1, caseP_mono hS h2⟩

theorem good_union {S S' : Finset ℕ} (h : Good S) (h' : Good S') : Good (S ∪ S') := by
  intro x hx
  rcases Finset.mem_union.1 hx with hx | hx
  · exact validP_mono Finset.subset_union_left (h x hx)
  · exact validP_mono Finset.subset_union_right (h' x hx)

theorem good_insert {S : Finset ℕ} (h : Good S) {e a r : ℕ} (hc : CaseP S e a r) :
    Good (insert (T e a r) S) := by
  intro x hx
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact ⟨e, a, r, rfl, caseP_mono (Finset.subset_insert _ _) hc⟩
  · exact validP_mono (Finset.subset_insert _ _) (h x hx)

theorem good_empty : Good ∅ := by intro x hx; simp at hx

open Nat.Partrec Nat.Partrec.Code in
theorem complete : ∀ (c : Code) a r, r ∈ eval c a → ∃ S, Good S ∧ T (encodeCode c) a r ∈ S := by
  intro c
  induction c with
  | zero =>
    intro a r h
    have : r = 0 := Part.mem_some_iff.1 h
    subst this
    refine ⟨_, good_insert good_empty (e := 0) (a := a) (r := 0) (Or.inl ⟨rfl, rfl⟩), ?_⟩
    simp [encodeCode]
  | succ =>
    intro a r h
    have : r = a + 1 := by simpa [eval] using h
    subst this
    refine ⟨_, good_insert good_empty (e := 1) (a := a) (r := a+1) (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
    simp [encodeCode]
  | left =>
    intro a r h
    have : r = a.unpair.1 := by simpa [eval] using h
    subst this
    refine ⟨_, good_insert good_empty (e := 2) (a := a) (r := a.unpair.1)
      (Or.inr (Or.inr (Or.inl ⟨rfl, a.unpair.2, by simp⟩))), ?_⟩
    simp [encodeCode]
  | right =>
    intro a r h
    have : r = a.unpair.2 := by simpa [eval] using h
    subst this
    refine ⟨_, good_insert good_empty (e := 3) (a := a) (r := a.unpair.2)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, a.unpair.1, by simp⟩)))), ?_⟩
    simp [encodeCode]
  | pair cf cg ihf ihg =>
    intro a r h
    obtain ⟨g, hg, hr⟩ := Part.mem_bind_iff.1 h
    obtain ⟨r1, h1, rfl⟩ := (Part.mem_map_iff _).1 hg
    obtain ⟨r2, h2, rfl⟩ := (Part.mem_map_iff _).1 hr
    obtain ⟨S1, g1, m1⟩ := ihf _ _ h1
    obtain ⟨S2, g2, m2⟩ := ihg _ _ h2
    refine ⟨_, good_insert (good_union g1 g2) (e := encodeCode (Code.pair cf cg)) (a := a)
      (r := Nat.pair r1 r2) ?_, Finset.mem_insert_self _ _⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨encodeCode cf, encodeCode cg,
      by simp only [encodeCode]; ring, r1, r2, rfl, Finset.mem_union_left _ m1,
      Finset.mem_union_right _ m2⟩))))
  | comp cf cg ihf ihg =>
    intro a r h
    obtain ⟨b, hb, hr⟩ := Part.mem_bind_iff.1 h
    obtain ⟨S1, g1, m1⟩ := ihg _ _ hb
    obtain ⟨S2, g2, m2⟩ := ihf _ _ hr
    refine ⟨_, good_insert (good_union g1 g2) (e := encodeCode (Code.comp cf cg)) (a := a)
      (r := r) ?_, Finset.mem_insert_self _ _⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨encodeCode cf, encodeCode cg,
      by simp only [encodeCode]; ring, b, Finset.mem_union_left _ m1,
      Finset.mem_union_right _ m2⟩)))))
  | prec cf cg ihf ihg =>
    have he : encodeCode (Code.prec cf cg) = 4 * Nat.pair (encodeCode cf) (encodeCode cg) + 5 := by
      simp only [encodeCode]; ring
    have inner : ∀ m a' r, r ∈ eval (Code.prec cf cg) (Nat.pair a' m) →
        ∃ S, Good S ∧ T (encodeCode (Code.prec cf cg)) (Nat.pair a' m) r ∈ S := by
      intro m
      induction m with
      | zero =>
        intro a' r h
        simp only [eval, Nat.unpaired, Nat.unpair_pair] at h
        obtain ⟨S1, g1, m1⟩ := ihf _ _ h
        refine ⟨_, good_insert g1 (e := encodeCode (Code.prec cf cg)) (a := Nat.pair a' 0)
          (r := r) ?_, Finset.mem_insert_self _ _⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨encodeCode cf, encodeCode cg,
          he, Or.inl ⟨a', rfl, m1⟩⟩))))))
      | succ m ih =>
        intro a' r h
        simp only [eval, Nat.unpaired, Nat.unpair_pair] at h
        obtain ⟨t, ht, hr⟩ := Part.mem_bind_iff.1 h
        obtain ⟨S1, g1, m1⟩ := ih a' t (by simp only [eval, Nat.unpaired, Nat.unpair_pair]; exact ht)
        obtain ⟨S2, g2, m2⟩ := ihg _ _ hr
        refine ⟨_, good_insert (good_union g1 g2) (e := encodeCode (Code.prec cf cg))
          (a := Nat.pair a' (m+1)) (r := r) ?_, Finset.mem_insert_self _ _⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨encodeCode cf, encodeCode cg,
          he, Or.inr ⟨a', m, t, rfl, Finset.mem_union_left _ m1, Finset.mem_union_right _ m2⟩⟩))))))
    intro a r h
    rw [← Nat.pair_unpair a] at h ⊢
    exact inner _ _ _ h
  | rfind' cf ihf =>
    have he : encodeCode (Code.rfind' cf) = 4 * encodeCode cf + 7 := by
      simp only [encodeCode]; ring
    intro a r h
    rw [← Nat.pair_unpair a] at h ⊢
    generalize a.unpair.1 = a' at h ⊢
    generalize a.unpair.2 = m at h ⊢
    simp only [eval, Nat.unpaired, Nat.unpair_pair] at h
    obtain ⟨n, hn, rfl⟩ := (Part.mem_map_iff _).1 h
    obtain ⟨h1, h2⟩ := Nat.mem_rfind.1 hn
    obtain ⟨u0, hu0, hu0'⟩ := (Part.mem_map_iff _).1 h1
    have : u0 = 0 := by simpa using hu0'
    subst this
    obtain ⟨S0, g0, m0⟩ := ihf _ _ hu0
    have coll : ∀ N, N ≤ n → ∃ S, Good S ∧ ∀ k < N, ∃ u, T (encodeCode cf) (Nat.pair a' (k+m)) (u+1) ∈ S := by
      intro N
      induction N with
      | zero => intro _; exact ⟨∅, good_empty, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
      | succ N ihN =>
        intro hN
        obtain ⟨S1, g1, m1⟩ := ihN (by omega)
        obtain ⟨u, hu, hu'⟩ := (Part.mem_map_iff _).1 (h2 (m := N) (by omega))
        have hu1 : u ≠ 0 := by simpa using hu'
        obtain ⟨S2, g2, m2⟩ := ihf _ _ hu
        refine ⟨S1 ∪ S2, good_union g1 g2, fun k hk => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
        · obtain ⟨u', hu'⟩ := m1 k hk
          exact ⟨u', Finset.mem_union_left _ hu'⟩
        · refine ⟨u - 1, Finset.mem_union_right _ ?_⟩
          rw [show u - 1 + 1 = u by omega]; exact m2
    obtain ⟨S1, g1, m1⟩ := coll n le_rfl
    refine ⟨_, good_insert (good_union g0 g1) (e := encodeCode (Code.rfind' cf))
      (a := Nat.pair a' m) (r := n + m) ?_, Finset.mem_insert_self _ _⟩
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨encodeCode cf, he, a', m, rfl,
      by omega, Finset.mem_union_left _ m0, fun k hk1 hk2 => ?_⟩))))))
    obtain ⟨u, hu⟩ := m1 (k - m) (by omega)
    rw [show k - m + m = k by omega] at hu
    exact ⟨u, Finset.mem_union_right _ hu⟩

open Nat.Partrec in
theorem haltsP_iff (c : Nat.Partrec.Code) : HaltsP (Encodable.encode c) ↔ (Nat.Partrec.Code.eval c 0).Dom := by
  rw [Nat.Partrec.Code.encodeCode_eq, Part.dom_iff_mem]
  constructor
  · rintro ⟨S, ⟨r, hr⟩, hS⟩
    exact ⟨r, sound S hS c 0 r hr⟩
  · rintro ⟨r, hr⟩
    obtain ⟨S, hS, hm⟩ := complete c 0 r hr
    exact ⟨S, ⟨r, hm⟩, hS⟩

def Phi (c : ℕ) : Formula 0 0 :=
  .exNat (.conj (.exNat (.conj (IsZero (.var 0)) (.equal (.var 1) ((Term.var 0).succN c)))) (HaltsF (.var 0)))

theorem phi_holds (c : ℕ) (v : Fin 0 → ℕ) (V : Fin 0 → Finset ℕ) : (Phi c).holds v V ↔ HaltsP c := by
  simp [Phi]

theorem succN_code {n : ℕ} (k : ℕ) (t : Term n) : (t.succN k).code = (Nat.pair 1)^[k] t.code := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← ih]; rfl

def cA : ℕ := (IsZero (n := 2) (s := 0) (.var 0)).code
def cH : ℕ := (HaltsF (n := 1) (s := 0) (.var 0)).code
def G (c : ℕ) : ℕ :=
  Nat.pair 4 (Nat.pair 3 (Nat.pair (Nat.pair 4 (Nat.pair 3 (Nat.pair cA
    (Nat.pair 0 (Nat.pair (Nat.pair 0 1) ((Nat.pair 1)^[c] (Nat.pair 0 0))))))) cH))

theorem code_exNat {n s} (ψ : Formula (n+1) s) : (Formula.exNat ψ).code = Nat.pair 4 ψ.code := rfl
theorem code_conj {n s} (ψ θ : Formula n s) : (Formula.conj ψ θ).code = Nat.pair 3 (Nat.pair ψ.code θ.code) := rfl
theorem code_equal {n s} (t u : Term n) : (Formula.equal t u : Formula n s).code = Nat.pair 0 (Nat.pair t.code u.code) := rfl
theorem code_var {n} (i : Fin n) : (Term.var i).code = Nat.pair 0 i.val := rfl

theorem phi_code (c : ℕ) : (Phi c).code = G c := by
  simp only [Phi, G, code_exNat, code_conj, code_equal, code_var, succN_code, Fin.val_one, Fin.val_zero, cA, cH]

theorem G_primrec : Primrec G := by
  have hp : ∀ {f g : ℕ → ℕ}, Primrec f → Primrec g → Primrec fun c => Nat.pair (f c) (g c) :=
    fun hf hg => Primrec₂.comp Primrec₂.natPair hf hg
  unfold G
  refine hp (Primrec.const _) (hp (Primrec.const _) (hp ?_ (Primrec.const _)))
  refine hp (Primrec.const _) (hp (Primrec.const _) (hp (Primrec.const _) ?_))
  refine hp (Primrec.const _) (hp (Primrec.const _) ?_)
  exact Primrec.nat_iterate Primrec.id (Primrec.const _)
    ((Primrec₂.comp Primrec₂.natPair (Primrec.const 1) Primrec.id).comp Primrec.snd).to₂

end OMA.S_mo_512391

open Nat.Partrec Nat.Partrec.Code Encodable

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512391.main) := by
  rintro ⟨alg, hc, hspec⟩
  apply ComputablePred.halting_problem 0
  rw [ComputablePred.computable_iff]
  refine ⟨fun c => alg (OMA.S_mo_512391.G (encode c)), ?_, ?_⟩
  · exact hc.comp (OMA.S_mo_512391.G_primrec.to_comp.comp Computable.encode)
  · funext c
    apply propext
    beta_reduce
    rw [← OMA.S_mo_512391.phi_code, hspec, OMA.S_mo_512391.phi_holds, OMA.S_mo_512391.haltsP_iff]
