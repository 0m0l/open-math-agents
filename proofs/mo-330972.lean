import OMAStatements.S_mo_330972

namespace OMA.P_mo_330972

open OMA.S_mo_330972

/-! ## Section 1: Basic `Rat`, `signQ`, `ratPow`, `binom`, and `sumQ` Lemmas -/

private theorem neg_one_mul_neg_one : (-1 : ℚ) * (-1 : ℚ) = 1 := by
  rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.one_mul]

private theorem natCast_zero_q : ((0 : Nat) : ℚ) = 0 := rfl

private theorem rat_ofInt_eq_mkRat (z : Int) : Rat.ofInt z = mkRat z 1 := by
  simp [Rat.ofInt, mkRat, Rat.normalize]

private theorem natCast_add_q (a b : Nat) : ((a + b : Nat) : ℚ) = (a : ℚ) + (b : ℚ) := by
  change Rat.ofInt ((a + b : Nat) : Int) = Rat.ofInt (a : Int) + Rat.ofInt (b : Int)
  rw [Rat.add_def]
  simp [Rat.ofInt, Rat.normalize, Int.natCast_add]

private theorem natCast_mul_q (a b : Nat) : ((a * b : Nat) : ℚ) = (a : ℚ) * (b : ℚ) := by
  change Rat.ofInt ((a * b : Nat) : Int) = Rat.ofInt (a : Int) * Rat.ofInt (b : Int)
  rw [Rat.mul_def]
  simp [Rat.ofInt, Rat.normalize, Int.natCast_mul]

private theorem natCast_ne_zero_q {n : Nat} (h : n ≠ 0) : ((n : Nat) : ℚ) ≠ 0 := by
  intro hq
  have hn : ((n : Nat) : ℚ).num = (0 : ℚ).num := congrArg Rat.num hq
  change (n : Int) = 0 at hn
  exact h (Int.ofNat.inj hn)

private theorem signQ_zero : signQ 0 = 1 := rfl
private theorem signQ_one : signQ 1 = -1 := rfl

private theorem signQ_add (a b : Nat) : signQ (a + b) = signQ a * signQ b := by
  unfold signQ
  rw [Nat.add_mod]
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  simp [ha, hb, neg_one_mul_neg_one]

private theorem signQ_mul_self (a : Nat) : signQ a * signQ a = 1 := by
  unfold signQ
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> simp [ha, neg_one_mul_neg_one]

private theorem signQ_eq_of_mod_eq {a b : Nat} (h : a % 2 = b % 2) : signQ a = signQ b := by
  unfold signQ; rw [h]

private theorem signQ_succ (a : Nat) : signQ (a + 1) = -signQ a := by
  rw [signQ_add, signQ_one, Rat.mul_neg, Rat.mul_one]

private theorem ratPow_add (c : ℚ) (a b : Nat) :
    ratPow c (a + b) = ratPow c a * ratPow c b := by
  induction b with
  | zero => simp [ratPow]
  | succ b ih => rw [← Nat.add_assoc, ratPow, ratPow, ih, Rat.mul_assoc]

private theorem ratPow_one (n : Nat) : ratPow 1 n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ratPow, ih]

private theorem ratPow_mul (a b : ℚ) (n : Nat) :
    ratPow (a * b) n = ratPow a n * ratPow b n := by
  induction n with
  | zero => simp [ratPow]
  | succ n ih =>
    simp only [ratPow, ih]
    rw [Rat.mul_assoc, ← Rat.mul_assoc (ratPow b n) a b, Rat.mul_comm (ratPow b n) a,
        Rat.mul_assoc, ← Rat.mul_assoc]

private theorem sumQ_nil {α : Type} (f : α → ℚ) : sumQ [] f = 0 := rfl
private theorem sumQ_cons {α : Type} (a : α) (l : List α) (f : α → ℚ) :
    sumQ (a :: l) f = f a + sumQ l f := rfl

private theorem sumQ_append {α : Type} (l₁ l₂ : List α) (f : α → ℚ) :
    sumQ (l₁ ++ l₂) f = sumQ l₁ f + sumQ l₂ f := by
  induction l₁ with
  | nil => simp [sumQ]
  | cons a as ih => simp only [List.cons_append, sumQ_cons, ih, Rat.add_assoc]

private theorem sumQ_congr {α : Type} (l : List α) {f g : α → ℚ}
    (h : ∀ a ∈ l, f a = g a) : sumQ l f = sumQ l g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [sumQ_cons]
    rw [h a (List.Mem.head _), ih fun x hx => h x (List.Mem.tail _ hx)]

private theorem sumQ_zero {α : Type} (l : List α) : sumQ l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons _ as ih => simp [sumQ_cons, ih]

private theorem sumQ_add {α : Type} (l : List α) (f g : α → ℚ) :
    sumQ l (fun a => f a + g a) = sumQ l f + sumQ l g := by
  induction l with
  | nil => simp [sumQ]
  | cons a as ih =>
    simp only [sumQ_cons, ih]
    rw [Rat.add_assoc, ← Rat.add_assoc (g a), Rat.add_comm (g a), Rat.add_assoc, ← Rat.add_assoc]

private theorem sumQ_mul_left {α : Type} (c : ℚ) (l : List α) (f : α → ℚ) :
    sumQ l (fun a => c * f a) = c * sumQ l f := by
  induction l with
  | nil => simp [sumQ, Rat.mul_zero]
  | cons a as ih => simp only [sumQ_cons, ih, Rat.mul_add]

private theorem sumQ_mul_right {α : Type} (c : ℚ) (l : List α) (f : α → ℚ) :
    sumQ l (fun a => f a * c) = sumQ l f * c := by
  induction l with
  | nil => simp [sumQ, Rat.zero_mul]
  | cons a as ih => simp only [sumQ_cons, ih, Rat.add_mul]

private theorem sumQ_map {α β : Type} (l : List α) (g : α → β) (f : β → ℚ) :
    sumQ (l.map g) f = sumQ l (fun a => f (g a)) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, sumQ_cons, ih]

private theorem sumQ_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → ℚ) :
    sumQ (l.flatMap g) f = sumQ l (fun a => sumQ (g a) f) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.flatMap_cons, sumQ_append, sumQ_cons, ih]

private theorem sumQ_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → ℚ) :
    sumQ la (fun a => sumQ lb (fun b => f a b)) =
    sumQ lb (fun b => sumQ la (fun a => f a b)) := by
  induction la with
  | nil => simp only [sumQ_nil, sumQ_zero]
  | cons a as ih => simp only [sumQ_cons, sumQ_add, ih]

private theorem sumQ_eq_single {α : Type} [DecidableEq α] (l : List α) (a : α)
    (hnd : l.Nodup) (hmem : a ∈ l) (f : α → ℚ) (hz : ∀ x ∈ l, x ≠ a → f x = 0) :
    sumQ l f = f a := by
  induction l with
  | nil => exact absurd hmem List.not_mem_nil
  | cons x xs ih =>
    have h1 := List.nodup_cons.mp hnd
    simp only [sumQ_cons]
    by_cases hxa : x = a
    · subst hxa
      have hrest : sumQ xs f = 0 := by
        rw [sumQ_congr xs (g := fun _ => 0) fun y hy =>
          hz y (List.Mem.tail _ hy) (fun h => h1.1 (h ▸ hy))]
        exact sumQ_zero xs
      rw [hrest, Rat.add_zero]
    · have ha' : a ∈ xs := by
        rcases List.mem_cons.mp hmem with rfl | h
        · exact absurd rfl hxa
        · exact h
      rw [hz x (List.Mem.head _) hxa, Rat.zero_add]
      exact ih h1.2 ha' fun y hy => hz y (List.Mem.tail _ hy)

private theorem sumQ_range_succ (n : Nat) (f : Nat → ℚ) :
    sumQ (List.range (n + 1)) f = sumQ (List.range n) f + f n := by
  rw [List.range_succ, sumQ_append, sumQ_cons, sumQ_nil, Rat.add_zero]

private theorem sumQ_range_succ_zero (n : Nat) (f : Nat → ℚ) :
    sumQ (List.range (n + 1)) f = f 0 + sumQ (List.range n) (fun k => f (k + 1)) := by
  rw [List.range_succ_eq_map, sumQ_cons, sumQ_map]

private theorem binom_gt {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => simp only [binom, ih (by omega : n < k), ih (by omega : n < k + 1)]

private theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [binom, ih, binom_gt (Nat.lt_succ_self n)]

private theorem binom_symm (n k : Nat) (hk : k ≤ n) : binom n k = binom n (n - k) := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ n ih =>
    cases k with
    | zero => simp [binom, binom_self]
    | succ k =>
      by_cases hkn : k = n
      · subst hkn; simp [binom_self, binom, binom_gt (Nat.lt_succ_self k)]
      · have hsub : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
        have hsub2 : n - k = n - (k + 1) + 1 := by omega
        rw [hsub, binom, binom, ih k (by omega), ih (k + 1) (by omega), hsub2, Nat.add_comm]

private theorem binom_pos (n k : Nat) (hk : k ≤ n) : 1 ≤ binom n k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; exact Nat.le_refl 1
  | succ n ih =>
    cases k with
    | zero => exact Nat.le_refl 1
    | succ k =>
      simp only [binom]
      have h1 := ih k (by omega)
      omega

private theorem binom_alt_sum (e : Nat) (he : 1 ≤ e) :
    sumQ (List.range (e + 1)) (fun a => signQ a * (binom e a : ℚ)) = 0 := by
  induction e with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simp [List.range_succ, sumQ, signQ, binom]
    | succ m =>
      rw [sumQ_range_succ_zero]
      have h0 : signQ 0 * (binom (m + 2) 0 : ℚ) = 1 := by simp [signQ, binom]
      rw [h0]
      have hsplit : sumQ (List.range (m + 2)) (fun k => signQ (k + 1) * (binom (m + 2) (k + 1) : ℚ)) =
          sumQ (List.range (m + 2)) (fun k => signQ (k + 1) * (binom (m + 1) k : ℚ)) +
          sumQ (List.range (m + 2)) (fun k => signQ (k + 1) * (binom (m + 1) (k + 1) : ℚ)) := by
        rw [← sumQ_add]
        apply sumQ_congr
        intro k _
        rw [binom, natCast_add_q, Rat.mul_add]
      rw [hsplit]
      have h1 : sumQ (List.range (m + 2)) (fun k => signQ (k + 1) * (binom (m + 1) k : ℚ)) = 0 := by
        have hcongr : sumQ (List.range (m + 2)) (fun k => signQ (k + 1) * (binom (m + 1) k : ℚ)) =
            (-1 : ℚ) * sumQ (List.range (m + 2)) (fun k => signQ k * (binom (m + 1) k : ℚ)) := by
          rw [← sumQ_mul_left]
          apply sumQ_congr
          intro k _
          rw [signQ_succ, Rat.neg_mul, Rat.neg_mul, Rat.one_mul]
        rw [hcongr, ih (by omega), Rat.mul_zero]
      have h2 : sumQ (List.range (m + 2)) (fun k => signQ (k + 1) * (binom (m + 1) (k + 1) : ℚ)) = -1 := by
        have hstep : (1 : ℚ) + sumQ (List.range (m + 2)) (fun k => signQ (k + 1) * (binom (m + 1) (k + 1) : ℚ)) = 0 := by
          have := ih (by omega : 1 ≤ m + 1)
          rw [sumQ_range_succ_zero] at this
          have h0' : signQ 0 * (binom (m + 1) 0 : ℚ) = 1 := by simp [signQ, binom]
          rw [h0'] at this
          rw [sumQ_range_succ, binom_gt (by omega : m + 1 < m + 2), natCast_zero_q,
              Rat.mul_zero, Rat.add_zero]
          exact this
        have hsub := congrArg (fun x => x + (-1 : ℚ)) hstep
        rw [Rat.zero_add, Rat.add_comm (1 : ℚ), Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at hsub
        exact hsub
      rw [h1, h2, Rat.zero_add, Rat.add_neg_cancel]

private theorem binom_alt_sum_right (e : Nat) (he : 1 ≤ e) :
    sumQ (List.range (e + 1)) (fun a => signQ (e - a) * (binom e a : ℚ)) = 0 := by
  have h : sumQ (List.range (e + 1)) (fun a => signQ (e - a) * (binom e a : ℚ)) =
      signQ e * sumQ (List.range (e + 1)) (fun a => signQ a * (binom e a : ℚ)) := by
    rw [← sumQ_mul_left]
    apply sumQ_congr
    intro a ha
    have hae : a ≤ e := Nat.lt_succ_iff.mp (List.mem_range.mp ha)
    rw [← Rat.mul_assoc, ← signQ_add]
    have hmod : (e + a) % 2 = (e - a) % 2 := by omega
    rw [signQ_eq_of_mod_eq hmod]
  rw [h, binom_alt_sum e he, Rat.mul_zero]

private theorem binom_assoc_mul (a b c : Nat) :
    binom (a + b) a * binom (a + b + c) (a + b) =
    binom (b + c) b * binom (a + (b + c)) a := by
  have h : ∀ n, ∀ a b c, a + b + c = n →
      binom (a + b) a * binom (a + b + c) (a + b) =
      binom (b + c) b * binom (a + (b + c)) a := by
    intro n
    induction n with
    | zero =>
      intro a b c hsum
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      have hc : c = 0 := by omega
      subst ha; subst hb; subst hc; rfl
    | succ n ih =>
      intro a b c hsum
      cases c with
      | zero =>
        simp only [Nat.add_zero, binom_self, Nat.mul_one, Nat.one_mul]
      | succ c =>
        cases a with
        | zero => simp only [Nat.zero_add, binom, Nat.one_mul, Nat.mul_one]
        | succ a =>
          cases b with
          | zero => simp [binom_self, binom, binom_gt (Nat.lt_succ_self a)]
          | succ b =>
            have h1 : a + 1 + (b + 1) + (c + 1) = (a + 1 + (b + 1) + c) + 1 := by omega
            have h2 : a + 1 + (b + 1) = (a + (b + 1)) + 1 := by omega
            have h3 : a + 1 + (b + 1 + (c + 1)) = (a + (b + 1 + (c + 1))) + 1 := by omega
            have h4 : b + 1 + (c + 1) = (b + (c + 1)) + 1 := by omega
            have hp1 : binom (a + 1 + (b + 1)) (a + 1) =
                binom (a + (b + 1)) a + binom (a + (b + 1)) (a + 1) := by rw [h2]; rfl
            have hp2 : binom (b + 1 + (c + 1)) (b + 1) =
                binom (b + (c + 1)) b + binom (b + (c + 1)) (b + 1) := by rw [h4]; rfl
            have hp3 : binom (a + 1 + (b + 1) + (c + 1)) (a + 1 + (b + 1)) =
                binom (a + 1 + (b + 1) + c) (a + (b + 1)) +
                binom (a + 1 + (b + 1) + c) (a + 1 + (b + 1)) := by
              rw [h1, h2]; rfl
            have hp4 : binom (a + 1 + (b + 1 + (c + 1))) (a + 1) =
                binom (a + (b + 1 + (c + 1))) a +
                binom (a + (b + 1 + (c + 1))) (a + 1) := by rw [h3]; rfl
            have ih_a := ih a (b + 1) (c + 1) (by omega)
            have ih_b := ih (a + 1) b (c + 1) (by omega)
            have ih_c := ih (a + 1) (b + 1) c (by omega)
            have e1 : a + (b + 1) + (c + 1) = a + 1 + (b + 1) + c := by omega
            have e2 : a + 1 + b + (c + 1) = a + 1 + (b + 1) + c := by omega
            have e3 : a + 1 + b = a + (b + 1) := by omega
            have e4 : a + (b + 1 + (c + 1)) = a + 1 + (b + (c + 1)) := by omega
            have e5 : a + 1 + (b + (c + 1)) = a + 1 + (b + 1 + c) := by omega
            have e6 : b + (c + 1) = b + 1 + c := by omega
            rw [e1] at ih_a
            rw [e2, e3] at ih_b
            have hL1 : binom (a + 1 + (b + 1)) (a + 1) * binom (a + 1 + (b + 1) + c) (a + (b + 1)) =
                binom (b + 1 + (c + 1)) (b + 1) * binom (a + (b + 1 + (c + 1))) a +
                binom (b + (c + 1)) b * binom (a + 1 + (b + (c + 1))) (a + 1) := by
              rw [hp1, Nat.add_mul, ih_a, ih_b]
            have hR2 : binom (b + 1 + (c + 1)) (b + 1) * binom (a + (b + 1 + (c + 1))) (a + 1) =
                binom (b + (c + 1)) b * binom (a + 1 + (b + (c + 1))) (a + 1) +
                binom (a + 1 + (b + 1)) (a + 1) * binom (a + 1 + (b + 1) + c) (a + 1 + (b + 1)) := by
              rw [hp2, Nat.add_mul, ← e4]
              congr 1
              rw [e4, e5, e6, ← ih_c]
            rw [hp3, hp4, Nat.mul_add, Nat.mul_add, hL1, hR2, Nat.add_assoc]
  exact h (a + b + c) a b c rfl

private theorem vandermonde_basic (e₁ e₂ a : Nat) :
    sumQ (List.range (a + 1)) (fun a₁ => (binom e₁ a₁ : ℚ) * (binom e₂ (a - a₁) : ℚ)) =
    (binom (e₁ + e₂) a : ℚ) := by
  induction e₁ generalizing a with
  | zero =>
    rw [Nat.zero_add]
    rw [sumQ_eq_single (List.range (a + 1)) 0 List.nodup_range (List.mem_range.mpr (Nat.zero_lt_succ a))]
    · simp [binom]
    · intro x _ hx
      cases x with
      | zero => exact absurd rfl hx
      | succ x => simp [binom, Rat.zero_mul]
  | succ e₁ ih =>
    cases a with
    | zero => simp [List.range_succ, sumQ, binom]
    | succ a =>
      have hsum : e₁ + 1 + e₂ = (e₁ + e₂) + 1 := by omega
      rw [hsum, binom, natCast_add_q]
      rw [sumQ_range_succ_zero]
      have h0 : (binom (e₁ + 1) 0 : ℚ) * (binom e₂ (a + 1 - 0) : ℚ) =
          (binom e₁ 0 : ℚ) * (binom e₂ (a + 1 - 0) : ℚ) := by simp [binom]
      rw [h0]
      have hsplit : sumQ (List.range (a + 1)) (fun k =>
          (binom (e₁ + 1) (k + 1) : ℚ) * (binom e₂ (a + 1 - (k + 1)) : ℚ)) =
          sumQ (List.range (a + 1)) (fun k =>
            (binom e₁ k : ℚ) * (binom e₂ (a - k) : ℚ)) +
          sumQ (List.range (a + 1)) (fun k =>
            (binom e₁ (k + 1) : ℚ) * (binom e₂ (a + 1 - (k + 1)) : ℚ)) := by
        rw [← sumQ_add]
        apply sumQ_congr
        intro k _
        have hsub : a + 1 - (k + 1) = a - k := by omega
        rw [binom, natCast_add_q, Rat.add_mul, hsub]
      rw [hsplit]
      have hrest : (binom e₁ 0 : ℚ) * (binom e₂ (a + 1 - 0) : ℚ) +
          sumQ (List.range (a + 1)) (fun k =>
            (binom e₁ (k + 1) : ℚ) * (binom e₂ (a + 1 - (k + 1)) : ℚ)) =
          (binom (e₁ + e₂) (a + 1) : ℚ) := by
        rw [← sumQ_range_succ_zero (a + 1) (fun k => (binom e₁ k : ℚ) * (binom e₂ (a + 1 - k) : ℚ))]
        exact ih (a + 1)
      rw [← Rat.add_assoc, Rat.add_comm ((binom e₁ 0 : ℚ) * (binom e₂ (a + 1 - 0) : ℚ)),
          Rat.add_assoc, hrest, ih a]

private theorem vandermonde (e₁ e₂ a b : Nat) (hab : a + b = e₁ + e₂) :
    sumQ (List.range (a + 1)) (fun a₁ =>
      sumQ (List.range (b + 1)) (fun b₁ =>
        if a₁ + b₁ = e₁ then
          (binom (a₁ + b₁) a₁ : ℚ) * (binom ((a - a₁) + (b - b₁)) (a - a₁) : ℚ)
        else 0)) =
    (binom (a + b) a : ℚ) := by
  have hinner : ∀ a₁ ∈ List.range (a + 1),
      sumQ (List.range (b + 1)) (fun b₁ =>
        if a₁ + b₁ = e₁ then
          (binom (a₁ + b₁) a₁ : ℚ) * (binom ((a - a₁) + (b - b₁)) (a - a₁) : ℚ)
        else 0) =
      (binom e₁ a₁ : ℚ) * (binom e₂ (a - a₁) : ℚ) := by
    intro a₁ ha₁
    have ha₁_le : a₁ ≤ a := Nat.lt_succ_iff.mp (List.mem_range.mp ha₁)
    by_cases h1 : a₁ ≤ e₁ ∧ e₁ - a₁ ≤ b
    · rcases h1 with ⟨hle1, hle2⟩
      rw [sumQ_eq_single (List.range (b + 1)) (e₁ - a₁) List.nodup_range
            (List.mem_range.mpr (by omega))]
      · have hs1 : a₁ + (e₁ - a₁) = e₁ := by omega
        have hs2 : a - a₁ + (b - (e₁ - a₁)) = e₂ := by omega
        simp only [hs1, ↓reduceIte, hs2]
      · intro x _ hx
        have hne : a₁ + x ≠ e₁ := by omega
        simp only [hne, ↓reduceIte]
    · have hzero : sumQ (List.range (b + 1)) (fun b₁ =>
          if a₁ + b₁ = e₁ then
            (binom (a₁ + b₁) a₁ : ℚ) * (binom ((a - a₁) + (b - b₁)) (a - a₁) : ℚ)
          else 0) = 0 := by
        rw [sumQ_congr _ (g := fun _ => 0)]
        · exact sumQ_zero _
        · intro x hx
          have hxb : x ≤ b := Nat.lt_succ_iff.mp (List.mem_range.mp hx)
          have hne : a₁ + x ≠ e₁ := by omega
          simp only [hne, ↓reduceIte]
      rw [hzero]
      by_cases hlt1 : e₁ < a₁
      · rw [binom_gt hlt1]; simp [Rat.zero_mul]
      · have hlt2 : e₂ < a - a₁ := by omega
        rw [binom_gt hlt2]; simp [Rat.mul_zero]
  rw [sumQ_congr _ hinner, vandermonde_basic, hab]

/-! ## Section 2: Canonical Monomials, `evenExp`, `mergeEven`, `mergeOdd`, `invCount`, and Splittings -/

private theorem isCanonEvenB_cons {deg : Nat → Nat} {i e : Nat} {rest : List (Nat × Nat)} :
    isCanonEvenB deg ((i, e) :: rest) = true ↔
      deg i % 2 = 0 ∧ 1 ≤ e ∧ isCanonEvenB deg rest = true ∧ ∀ p ∈ rest, i < p.1 := by
  simp only [isCanonEvenB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

private theorem isCanonOddB_cons {deg : Nat → Nat} {i : Nat} {rest : List Nat} :
    isCanonOddB deg (i :: rest) = true ↔
      deg i % 2 = 1 ∧ isCanonOddB deg rest = true ∧ ∀ j ∈ rest, i < j := by
  simp only [isCanonOddB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

private theorem isCanonMon_iff {deg : Nat → Nat} {m : RawMon} :
    IsCanonMon deg m ↔ isCanonEvenB deg m.even = true ∧ isCanonOddB deg m.odd = true := by
  simp only [IsCanonMon, isCanonMonB, Bool.and_eq_true]

private theorem isCanonMon_empty (deg : Nat → Nat) : IsCanonMon deg emptyMon := by
  simp [IsCanonMon, isCanonMonB, emptyMon, isCanonEvenB, isCanonOddB]

private theorem isCanonMon_gen (deg : Nat → Nat) (i : Nat) : IsCanonMon deg (genMon deg i) := by
  unfold genMon
  by_cases h : deg i % 2 = 0
  · simp [h, IsCanonMon, isCanonMonB, isCanonEvenB, isCanonOddB]
  · have h1 : deg i % 2 = 1 := by omega
    simp [h1, IsCanonMon, isCanonMonB, isCanonEvenB, isCanonOddB]

private def evenExp : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (i, e) :: rest, k => if i = k then e else evenExp rest k

private theorem evenExp_eq_zero_of_lt {deg : Nat → Nat} {xs : List (Nat × Nat)}
    (hx : isCanonEvenB deg xs = true) {k : Nat} (hlt : ∀ p ∈ xs, k < p.1) :
    evenExp xs k = 0 := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨i, e⟩
    rcases isCanonEvenB_cons.mp hx with ⟨_, _, hps, _⟩
    have hki : k < i := hlt (i, e) (List.Mem.head _)
    have hne : i ≠ k := by omega
    simp only [evenExp, hne, ↓reduceIte]
    exact ih hps fun q hq => hlt q (List.Mem.tail _ hq)

private theorem canonEven_ext {deg : Nat → Nat} :
    ∀ {xs ys : List (Nat × Nat)},
      isCanonEvenB deg xs = true → isCanonEvenB deg ys = true →
      (∀ k, evenExp xs k = evenExp ys k) → xs = ys
  | [], [], _, _, _ => rfl
  | [], (j, f) :: ys, _, hy, h => by
    rcases isCanonEvenB_cons.mp hy with ⟨_, hf, _, _⟩
    have := h j; simp [evenExp] at this; omega
  | (i, e) :: xs, [], hx, _, h => by
    rcases isCanonEvenB_cons.mp hx with ⟨_, he, _, _⟩
    have := h i; simp [evenExp] at this; omega
  | (i, e) :: xs, (j, f) :: ys, hx, hy, h => by
    rcases isCanonEvenB_cons.mp hx with ⟨_, he, hxs, hltx⟩
    rcases isCanonEvenB_cons.mp hy with ⟨_, hf, hys, hlty⟩
    have hij : i = j := by
      by_cases h1 : i < j
      · have h0 := evenExp_eq_zero_of_lt hy (fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact h1
          · exact Nat.lt_trans h1 (hlty p hp'))
        have hi := h i; rw [h0] at hi; simp only [evenExp, ↓reduceIte] at hi; omega
      · by_cases h2 : j < i
        · have h0 := evenExp_eq_zero_of_lt hx (fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact h2
            · exact Nat.lt_trans h2 (hltx p hp'))
          have hj := h j; rw [h0] at hj; simp only [evenExp, ↓reduceIte] at hj; omega
        · omega
    subst hij
    have hef : e = f := by have hi := h i; simp only [evenExp, ↓reduceIte] at hi; exact hi
    subst hef
    congr 1
    apply canonEven_ext hxs hys
    intro k
    by_cases hki : i = k
    · subst hki
      rw [evenExp_eq_zero_of_lt hxs hltx, evenExp_eq_zero_of_lt hys hlty]
    · have hk := h k; simp only [evenExp, hki, ↓reduceIte] at hk; exact hk

private theorem mergeEven_nil_left (ys : List (Nat × Nat)) : mergeEven [] ys = ys := by
  cases ys <;> simp [mergeEven]
private theorem mergeEven_nil_right (xs : List (Nat × Nat)) : mergeEven xs [] = xs := by
  cases xs <;> simp [mergeEven]

private theorem mem_mergeEven (xs ys : List (Nat × Nat)) (p : Nat × Nat)
    (hp : p ∈ mergeEven xs ys) :
    (∃ q ∈ xs, q.1 = p.1) ∨ (∃ q ∈ ys, q.1 = p.1) := by
  match xs, ys with
  | [], ys => rw [mergeEven_nil_left] at hp; exact Or.inr ⟨p, hp, rfl⟩
  | x :: xs, [] => rw [mergeEven_nil_right] at hp; exact Or.inl ⟨p, hp, rfl⟩
  | (i, e) :: xs, (j, f) :: ys =>
    simp only [mergeEven] at hp
    split at hp
    · rcases List.mem_cons.mp hp with rfl | h'
      · exact Or.inl ⟨(i, e), List.Mem.head _, rfl⟩
      · rcases mem_mergeEven xs ((j, f) :: ys) p h' with ⟨q, hq, hEq⟩ | h2
        · exact Or.inl ⟨q, List.Mem.tail _ hq, hEq⟩
        · exact Or.inr h2
    · split at hp
      · rcases List.mem_cons.mp hp with rfl | h'
        · exact Or.inr ⟨(j, f), List.Mem.head _, rfl⟩
        · rcases mem_mergeEven ((i, e) :: xs) ys p h' with h1 | ⟨q, hq, hEq⟩
          · exact Or.inl h1
          · exact Or.inr ⟨q, List.Mem.tail _ hq, hEq⟩
      · rcases List.mem_cons.mp hp with rfl | h'
        · exact Or.inl ⟨(i, e), List.Mem.head _, rfl⟩
        · rcases mem_mergeEven xs ys p h' with ⟨q, hq, hEq⟩ | ⟨q, hq, hEq⟩
          · exact Or.inl ⟨q, List.Mem.tail _ hq, hEq⟩
          · exact Or.inr ⟨q, List.Mem.tail _ hq, hEq⟩

private theorem isCanonEvenB_mergeEven (deg : Nat → Nat) :
    ∀ xs ys, isCanonEvenB deg xs = true → isCanonEvenB deg ys = true →
      isCanonEvenB deg (mergeEven xs ys) = true
  | [], ys, _, hy => by rw [mergeEven_nil_left]; exact hy
  | x :: xs, [], hx, _ => by rw [mergeEven_nil_right]; exact hx
  | (i, e) :: xs, (j, f) :: ys, hx, hy => by
    rcases isCanonEvenB_cons.mp hx with ⟨hi, he, hxs, hltx⟩
    rcases isCanonEvenB_cons.mp hy with ⟨hj, hf, hys, hlty⟩
    simp only [mergeEven]
    split
    · rename_i hij
      rw [isCanonEvenB_cons]
      refine ⟨hi, he, isCanonEvenB_mergeEven deg xs ((j, f) :: ys) hxs hy, fun p hp => ?_⟩
      rcases mem_mergeEven xs ((j, f) :: ys) p hp with ⟨q, hq, hEq⟩ | ⟨q, hq, hEq⟩
      · rw [← hEq]; exact hltx q hq
      · rw [← hEq]
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hij
        · exact Nat.lt_trans hij (hlty q hq')
    · split
      · rename_i _ hji
        rw [isCanonEvenB_cons]
        refine ⟨hj, hf, isCanonEvenB_mergeEven deg ((i, e) :: xs) ys hx hys, fun p hp => ?_⟩
        rcases mem_mergeEven ((i, e) :: xs) ys p hp with ⟨q, hq, hEq⟩ | ⟨q, hq, hEq⟩
        · rw [← hEq]
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact hji
          · exact Nat.lt_trans hji (hltx q hq')
        · rw [← hEq]; exact hlty q hq
      · rename_i h1 h2
        have hij : i = j := by omega
        rw [isCanonEvenB_cons]
        refine ⟨hi, by omega, isCanonEvenB_mergeEven deg xs ys hxs hys, fun p hp => ?_⟩
        rcases mem_mergeEven xs ys p hp with ⟨q, hq, hEq⟩ | ⟨q, hq, hEq⟩
        · rw [← hEq]; exact hltx q hq
        · rw [← hEq, hij]; exact hlty q hq

private theorem evenExp_mergeEven {deg : Nat → Nat} :
    ∀ {xs ys : List (Nat × Nat)},
      isCanonEvenB deg xs = true → isCanonEvenB deg ys = true →
      ∀ k, evenExp (mergeEven xs ys) k = evenExp xs k + evenExp ys k
  | [], ys, _, _, k => by rw [mergeEven_nil_left]; simp [evenExp]
  | x :: xs, [], _, _, k => by rw [mergeEven_nil_right]; simp [evenExp]
  | (i, e) :: xs, (j, f) :: ys, hx, hy, k => by
    rcases isCanonEvenB_cons.mp hx with ⟨_, _, hxs, hltx⟩
    rcases isCanonEvenB_cons.mp hy with ⟨_, _, hys, hlty⟩
    simp only [mergeEven]
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte, evenExp]
      by_cases hik : i = k
      · subst hik
        have h0 := evenExp_eq_zero_of_lt hy (fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hij
          · exact Nat.lt_trans hij (hlty p hp'))
        simp only [evenExp] at h0
        have hjne : j ≠ i := by omega
        simp only [hjne, ↓reduceIte] at h0 ⊢
        rw [h0, Nat.add_zero]
      · simp only [hik, ↓reduceIte]
        exact evenExp_mergeEven hxs hy k
    · by_cases hji : j < i
      · simp only [hij, hji, ↓reduceIte, evenExp]
        by_cases hjk : j = k
        · subst hjk
          have h0 := evenExp_eq_zero_of_lt hx (fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact hji
            · exact Nat.lt_trans hji (hltx p hp'))
          simp only [evenExp] at h0
          have hine : i ≠ j := by omega
          simp only [hine, ↓reduceIte] at h0 ⊢
          rw [h0, Nat.zero_add]
        · simp only [hjk, ↓reduceIte]
          exact evenExp_mergeEven hx hys k
      · have hEq : i = j := by omega
        subst hEq
        simp only [hij, ↓reduceIte, evenExp]
        by_cases hik : i = k
        · simp only [hik, ↓reduceIte]
        · simp only [hik, ↓reduceIte]
          exact evenExp_mergeEven hxs hys k

private theorem mergeEven_comm {deg : Nat → Nat} {xs ys : List (Nat × Nat)}
    (hx : isCanonEvenB deg xs = true) (hy : isCanonEvenB deg ys = true) :
    mergeEven xs ys = mergeEven ys xs :=
  canonEven_ext (isCanonEvenB_mergeEven deg xs ys hx hy)
    (isCanonEvenB_mergeEven deg ys xs hy hx) fun k => by
    rw [evenExp_mergeEven hx hy, evenExp_mergeEven hy hx, Nat.add_comm]

private theorem mergeEven_assoc {deg : Nat → Nat} {xs ys zs : List (Nat × Nat)}
    (hx : isCanonEvenB deg xs = true) (hy : isCanonEvenB deg ys = true)
    (hz : isCanonEvenB deg zs = true) :
    mergeEven (mergeEven xs ys) zs = mergeEven xs (mergeEven ys zs) :=
  canonEven_ext
    (isCanonEvenB_mergeEven deg _ _ (isCanonEvenB_mergeEven deg _ _ hx hy) hz)
    (isCanonEvenB_mergeEven deg _ _ hx (isCanonEvenB_mergeEven deg _ _ hy hz)) fun k => by
    rw [evenExp_mergeEven (isCanonEvenB_mergeEven deg _ _ hx hy) hz,
        evenExp_mergeEven hx hy,
        evenExp_mergeEven hx (isCanonEvenB_mergeEven deg _ _ hy hz),
        evenExp_mergeEven hy hz, Nat.add_assoc]

private theorem binomEven_nil_left (ys : List (Nat × Nat)) : binomEven [] ys = 1 := by
  cases ys <;> simp [binomEven]
private theorem binomEven_nil_right (xs : List (Nat × Nat)) : binomEven xs [] = 1 := by
  cases xs <;> simp [binomEven]

private def isSortedKeys : List Nat → Prop
  | [] => True
  | k :: ks => isSortedKeys ks ∧ ∀ x ∈ ks, k < x

private theorem foldr_const_one (ks : List Nat) (f : Nat → Nat) (hf : ∀ k, f k = 1) :
    ks.foldr (fun k acc => f k * acc) 1 = 1 := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp only [List.foldr_cons, hf k, Nat.one_mul, ih]

private theorem binomEven_eq_foldr {deg : Nat → Nat} :
    ∀ (ks : List Nat) (xs ys : List (Nat × Nat)),
      isSortedKeys ks →
      isCanonEvenB deg xs = true → isCanonEvenB deg ys = true →
      (∀ p ∈ xs, p.1 ∈ ks) → (∀ p ∈ ys, p.1 ∈ ks) →
      binomEven xs ys =
        ks.foldr (fun k acc => binom (evenExp xs k + evenExp ys k) (evenExp xs k) * acc) 1
  | [], xs, ys, _, _, _, hsubx, hsuby => by
    cases xs with
    | nil =>
      cases ys with
      | nil => simp [binomEven]
      | cons y _ => exact absurd (hsuby y (List.Mem.head _)) List.not_mem_nil
    | cons x _ => exact absurd (hsubx x (List.Mem.head _)) List.not_mem_nil
  | k :: ks, [], ys, _, _, _, _, _ => by
    rw [binomEven_nil_left]
    symm
    exact foldr_const_one (k :: ks) (fun m => binom (evenExp [] m + evenExp ys m) (evenExp [] m))
      (fun m => by simp [evenExp, binom])
  | k :: ks, (i, e) :: xs', [], _, _, _, _, _ => by
    rw [binomEven_nil_right]
    symm
    exact foldr_const_one (k :: ks) (fun m => binom (evenExp ((i, e) :: xs') m + evenExp [] m)
      (evenExp ((i, e) :: xs') m)) (fun m => by simp [evenExp, binom_self])
  | k :: ks, (i, e) :: xs', (j, f) :: ys', ⟨hks, hlt_k⟩, hx, hy, hsubx, hsuby => by
    simp only [List.foldr_cons]
    rcases isCanonEvenB_cons.mp hx with ⟨_, _, hxs', hltx⟩
    rcases isCanonEvenB_cons.mp hy with ⟨_, _, hys', hlty⟩
    have hcongr_tail : ∀ (a b : List (Nat × Nat)) (ms : List Nat),
        (∀ m ∈ ms, evenExp a m = evenExp ((i, e) :: xs') m) →
        (∀ m ∈ ms, evenExp b m = evenExp ((j, f) :: ys') m) →
        ms.foldr (fun m acc => binom (evenExp a m + evenExp b m) (evenExp a m) * acc) 1 =
        ms.foldr (fun m acc => binom (evenExp ((i, e) :: xs') m + evenExp ((j, f) :: ys') m)
          (evenExp ((i, e) :: xs') m) * acc) 1 := by
      intro a b ms ha hb
      induction ms with
      | nil => rfl
      | cons m ms' ihm =>
        simp only [List.foldr_cons, ha m (List.Mem.head _), hb m (List.Mem.head _)]
        congr 1; exact ihm (fun z hz => ha z (List.Mem.tail _ hz)) (fun z hz => hb z (List.Mem.tail _ hz))
    by_cases hki : i = k
    · subst hki
      by_cases hkj : j = i
      · subst hkj
        have hsubx' : ∀ p ∈ xs', p.1 ∈ ks := fun p hp => by
          rcases List.mem_cons.mp (hsubx p (List.Mem.tail _ hp)) with hEq | hm
          · have := hltx p hp; omega
          · exact hm
        have hsuby' : ∀ p ∈ ys', p.1 ∈ ks := fun p hp => by
          rcases List.mem_cons.mp (hsuby p (List.Mem.tail _ hp)) with hEq | hm
          · have := hlty p hp; omega
          · exact hm
        simp only [binomEven, Nat.lt_irrefl, ↓reduceIte, evenExp]
        rw [binomEven_eq_foldr ks xs' ys' hks hxs' hys' hsubx' hsuby']
        congr 1
        exact hcongr_tail xs' ys' ks
          (fun m hm => by have hne : j ≠ m := by have := hlt_k m hm; omega
                          simp [evenExp, hne])
          (fun m hm => by have hne : j ≠ m := by have := hlt_k m hm; omega
                          simp [evenExp, hne])
      · have hj_in : j ∈ ks := by
          rcases List.mem_cons.mp (hsuby (j, f) (List.Mem.head _)) with hEq | hm
          · exact absurd hEq hkj
          · exact hm
        have hij : i < j := hlt_k j hj_in
        have hsubx' : ∀ p ∈ xs', p.1 ∈ ks := fun p hp => by
          rcases List.mem_cons.mp (hsubx p (List.Mem.tail _ hp)) with hEq | hm
          · have := hltx p hp; omega
          · exact hm
        have hsuby' : ∀ p ∈ (j, f) :: ys', p.1 ∈ ks := fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hj_in
          · rcases List.mem_cons.mp (hsuby p (List.Mem.tail _ hp')) with hEq | hm
            · have := hlty p hp'; omega
            · exact hm
        have h0y : evenExp ((j, f) :: ys') i = 0 := evenExp_eq_zero_of_lt hy fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hij
          · exact Nat.lt_trans hij (hlty p hp')
        simp only [binomEven, hij, ↓reduceIte]
        rw [h0y]
        simp only [evenExp, ↓reduceIte, Nat.add_zero, binom_self, Nat.one_mul]
        rw [binomEven_eq_foldr ks xs' ((j, f) :: ys') hks hxs' hy hsubx' hsuby']
        exact hcongr_tail xs' ((j, f) :: ys') ks
          (fun m hm => by have hne : i ≠ m := by have := hlt_k m hm; omega
                          simp [evenExp, hne])
          (fun _ _ => rfl)
    · have hi_in : i ∈ ks := by
        rcases List.mem_cons.mp (hsubx (i, e) (List.Mem.head _)) with hEq | hm
        · exact absurd hEq hki
        · exact hm
      have hki_lt : k < i := hlt_k i hi_in
      have hsubx' : ∀ p ∈ (i, e) :: xs', p.1 ∈ ks := fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hi_in
        · rcases List.mem_cons.mp (hsubx p (List.Mem.tail _ hp')) with hEq | hm
          · have := hltx p hp'; omega
          · exact hm
      have h0x : evenExp ((i, e) :: xs') k = 0 := evenExp_eq_zero_of_lt hx fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hki_lt
        · exact Nat.lt_trans hki_lt (hltx p hp')
      by_cases hkj : j = k
      · subst hkj
        have hji : j < i := hki_lt
        have hnij : ¬ i < j := by omega
        have hsuby' : ∀ p ∈ ys', p.1 ∈ ks := fun p hp => by
          rcases List.mem_cons.mp (hsuby p (List.Mem.tail _ hp)) with hEq | hm
          · have := hlty p hp; omega
          · exact hm
        simp only [binomEven, hnij, hji, ↓reduceIte]
        rw [h0x]
        simp only [Nat.zero_add, binom, Nat.one_mul]
        rw [binomEven_eq_foldr ks ((i, e) :: xs') ys' hks hx hys' hsubx' hsuby']
        exact hcongr_tail ((i, e) :: xs') ys' ks
          (fun _ _ => rfl)
          (fun m hm => by have hne : j ≠ m := by have := hlt_k m hm; omega
                          simp [evenExp, hne])
      · have hj_in : j ∈ ks := by
          rcases List.mem_cons.mp (hsuby (j, f) (List.Mem.head _)) with hEq | hm
          · exact absurd hEq hkj
          · exact hm
        have hkj_lt : k < j := hlt_k j hj_in
        have hsuby' : ∀ p ∈ (j, f) :: ys', p.1 ∈ ks := fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hj_in
          · rcases List.mem_cons.mp (hsuby p (List.Mem.tail _ hp')) with hEq | hm
            · have := hlty p hp'; omega
            · exact hm
        have h0y : evenExp ((j, f) :: ys') k = 0 := evenExp_eq_zero_of_lt hy fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hkj_lt
          · exact Nat.lt_trans hkj_lt (hlty p hp')
        rw [h0x, h0y]
        simp only [binom, Nat.one_mul]
        exact binomEven_eq_foldr ks ((i, e) :: xs') ((j, f) :: ys') hks hx hy hsubx' hsuby'

private theorem isSortedKeys_map_fst {deg : Nat → Nat} :
    ∀ {xs : List (Nat × Nat)}, isCanonEvenB deg xs = true → isSortedKeys (xs.map Prod.fst)
  | [], _ => trivial
  | (i, e) :: rest, hx => by
    rcases isCanonEvenB_cons.mp hx with ⟨_, _, hrest, hlt⟩
    refine ⟨isSortedKeys_map_fst hrest, fun x hx' => ?_⟩
    rcases List.mem_map.mp hx' with ⟨p, hp, rfl⟩
    exact hlt p hp

private theorem mem_mergeEven_left {deg : Nat → Nat} {xs ys : List (Nat × Nat)}
    (hx : isCanonEvenB deg xs = true) (hy : isCanonEvenB deg ys = true)
    (p : Nat × Nat) (hp : p ∈ xs) : p.1 ∈ (mergeEven xs ys).map Prod.fst := by
  have he : 1 ≤ evenExp xs p.1 := by
    induction xs with
    | nil => exact absurd hp List.not_mem_nil
    | cons q qs ih =>
      rcases q with ⟨i, e⟩
      rcases isCanonEvenB_cons.mp hx with ⟨_, he, hqs, _⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · simp [evenExp]; exact he
      · simp only [evenExp]
        by_cases hip : i = p.1
        · simp only [hip, ↓reduceIte]; exact he
        · simp only [hip, ↓reduceIte]; exact ih hqs hp'
  have hme : 1 ≤ evenExp (mergeEven xs ys) p.1 := by
    rw [evenExp_mergeEven hx hy]; omega
  have hmem_of_pos : ∀ (l : List (Nat × Nat)), 1 ≤ evenExp l p.1 → p.1 ∈ l.map Prod.fst := by
    intro l hl
    induction l with
    | nil => simp [evenExp] at hl
    | cons q qs ih =>
      rcases q with ⟨i, e⟩
      simp only [evenExp] at hl
      by_cases hip : i = p.1
      · subst hip; exact List.Mem.head _
      · simp only [hip, ↓reduceIte] at hl
        exact List.Mem.tail _ (ih hl)
  exact hmem_of_pos _ hme

private theorem binomEven_assoc {deg : Nat → Nat} {xs ys zs : List (Nat × Nat)}
    (hx : isCanonEvenB deg xs = true) (hy : isCanonEvenB deg ys = true)
    (hz : isCanonEvenB deg zs = true) :
    binomEven xs ys * binomEven (mergeEven xs ys) zs =
    binomEven ys zs * binomEven xs (mergeEven ys zs) := by
  have hxy := isCanonEvenB_mergeEven deg xs ys hx hy
  have hyz := isCanonEvenB_mergeEven deg ys zs hy hz
  have hxyz := isCanonEvenB_mergeEven deg (mergeEven xs ys) zs hxy hz
  let keys := (mergeEven (mergeEven xs ys) zs).map Prod.fst
  have hsk : isSortedKeys keys := isSortedKeys_map_fst hxyz
  have hsub_xy : ∀ p ∈ mergeEven xs ys, p.1 ∈ keys := fun p hp => mem_mergeEven_left hxy hz p hp
  have hsub_z : ∀ p ∈ zs, p.1 ∈ keys := fun p hp => by
    have := mem_mergeEven_left hz hxy p hp
    rw [mergeEven_comm hz hxy] at this; exact this
  have hsub_x : ∀ p ∈ xs, p.1 ∈ keys := fun p hp => by
    have h1 := mem_mergeEven_left hx hy p hp
    rcases List.mem_map.mp h1 with ⟨q, hq, hqEq⟩
    rw [← hqEq]; exact hsub_xy q hq
  have hsub_y : ∀ p ∈ ys, p.1 ∈ keys := fun p hp => by
    have h1 := mem_mergeEven_left hy hx p hp
    rw [mergeEven_comm hy hx] at h1
    rcases List.mem_map.mp h1 with ⟨q, hq, hqEq⟩
    rw [← hqEq]; exact hsub_xy q hq
  have hsub_yz : ∀ p ∈ mergeEven ys zs, p.1 ∈ keys := fun p hp => by
    rcases mem_mergeEven ys zs p hp with ⟨q, hq, hqEq⟩ | ⟨q, hq, hqEq⟩
    · rw [← hqEq]; exact hsub_y q hq
    · rw [← hqEq]; exact hsub_z q hq
  rw [binomEven_eq_foldr keys xs ys hsk hx hy hsub_x hsub_y,
      binomEven_eq_foldr keys (mergeEven xs ys) zs hsk hxy hz hsub_xy hsub_z,
      binomEven_eq_foldr keys ys zs hsk hy hz hsub_y hsub_z,
      binomEven_eq_foldr keys xs (mergeEven ys zs) hsk hx hyz hsub_x hsub_yz]
  have hfold_mul : ∀ (ms : List Nat) (f g : Nat → Nat),
      ms.foldr (fun k acc => f k * acc) 1 * ms.foldr (fun k acc => g k * acc) 1 =
      ms.foldr (fun k acc => (f k * g k) * acc) 1 := by
    intro ms f g
    induction ms with
    | nil => rfl
    | cons m ms' ih =>
      simp only [List.foldr_cons, ← ih]
      rw [Nat.mul_assoc, ← Nat.mul_assoc (ms'.foldr (fun k acc => f k * acc) 1),
          Nat.mul_comm (ms'.foldr (fun k acc => f k * acc) 1) (g m),
          Nat.mul_assoc, ← Nat.mul_assoc]
  rw [hfold_mul, hfold_mul]
  have hcongr : ∀ ms : List Nat,
      ms.foldr (fun k acc =>
        (binom (evenExp xs k + evenExp ys k) (evenExp xs k) *
         binom (evenExp (mergeEven xs ys) k + evenExp zs k) (evenExp (mergeEven xs ys) k)) * acc) 1 =
      ms.foldr (fun k acc =>
        (binom (evenExp ys k + evenExp zs k) (evenExp ys k) *
         binom (evenExp xs k + evenExp (mergeEven ys zs) k) (evenExp xs k)) * acc) 1 := by
    intro ms
    induction ms with
    | nil => rfl
    | cons m ms' ih =>
      simp only [List.foldr_cons, ih]
      rw [evenExp_mergeEven hx hy, evenExp_mergeEven hy hz, binom_assoc_mul]
  exact hcongr keys

/-! ### Odd Monomials: `mergeOdd`, `invCount`, and `splitOdd` -/

private theorem mergeOdd_nil_left (ys : List Nat) : mergeOdd [] ys = some ys := by
  cases ys <;> simp [mergeOdd]
private theorem mergeOdd_nil_right (xs : List Nat) : mergeOdd xs [] = some xs := by
  cases xs <;> simp [mergeOdd]

private theorem canonOdd_ext {deg : Nat → Nat} :
    ∀ {xs ys : List Nat},
      isCanonOddB deg xs = true → isCanonOddB deg ys = true →
      (∀ k, k ∈ xs ↔ k ∈ ys) → xs = ys
  | [], [], _, _, _ => rfl
  | [], j :: ys, _, _, h => absurd ((h j).mpr (List.Mem.head _)) List.not_mem_nil
  | i :: xs, [], _, _, h => absurd ((h i).mp (List.Mem.head _)) List.not_mem_nil
  | i :: xs, j :: ys, hx, hy, h => by
    rcases isCanonOddB_cons.mp hx with ⟨_, hxs, hltx⟩
    rcases isCanonOddB_cons.mp hy with ⟨_, hys, hlty⟩
    have hij : i = j := by
      have hi : i ∈ j :: ys := (h i).mp (List.Mem.head _)
      have hj : j ∈ i :: xs := (h j).mpr (List.Mem.head _)
      rcases List.mem_cons.mp hi with rfl | hi'
      · rfl
      · rcases List.mem_cons.mp hj with rfl | hj'
        · rfl
        · have h1 := hlty i hi'; have h2 := hltx j hj'; omega
    subst hij
    congr 1
    apply canonOdd_ext hxs hys
    intro k
    constructor
    · intro hk
      have hne : k ≠ i := by have := hltx k hk; omega
      rcases List.mem_cons.mp ((h k).mp (List.Mem.tail _ hk)) with rfl | h'
      · exact absurd rfl hne
      · exact h'
    · intro hk
      have hne : k ≠ i := by have := hlty k hk; omega
      rcases List.mem_cons.mp ((h k).mpr (List.Mem.tail _ hk)) with rfl | h'
      · exact absurd rfl hne
      · exact h'

private theorem mergeOdd_some_spec {deg : Nat → Nat} :
    ∀ {xs ys zs : List Nat},
      isCanonOddB deg xs = true → isCanonOddB deg ys = true →
      mergeOdd xs ys = some zs →
      isCanonOddB deg zs = true ∧
      (∀ k, ¬(k ∈ xs ∧ k ∈ ys)) ∧
      (∀ k, k ∈ zs ↔ k ∈ xs ∨ k ∈ ys)
  | [], ys, zs, _, hy, h => by
    rw [mergeOdd_nil_left, Option.some.injEq] at h; subst h
    exact ⟨hy, fun _ ⟨h1, _⟩ => List.not_mem_nil h1, fun k => by simp⟩
  | x :: xs, [], zs, hx, _, h => by
    rw [mergeOdd_nil_right, Option.some.injEq] at h; subst h
    exact ⟨hx, fun _ ⟨_, h2⟩ => List.not_mem_nil h2, fun k => by simp⟩
  | i :: xs, j :: ys, zs, hx, hy, h => by
    rcases isCanonOddB_cons.mp hx with ⟨hi, hxs, hltx⟩
    rcases isCanonOddB_cons.mp hy with ⟨hj, hys, hlty⟩
    simp only [mergeOdd] at h
    split at h
    · rename_i hij
      cases hm : mergeOdd xs (j :: ys) with
      | none => rw [hm] at h; cases h
      | some ws =>
        rw [hm] at h; injection h with h'; subst h'
        rcases mergeOdd_some_spec hxs hy hm with ⟨hws, hdisj, hmem⟩
        refine ⟨isCanonOddB_cons.mpr ⟨hi, hws, fun k hk => ?_⟩, fun k ⟨hk1, hk2⟩ => ?_, fun k => ?_⟩
        · rcases (hmem k).mp hk with h1 | h2
          · exact hltx k h1
          · rcases List.mem_cons.mp h2 with rfl | h2'
            · exact hij
            · exact Nat.lt_trans hij (hlty k h2')
        · rcases List.mem_cons.mp hk1 with rfl | hk1'
          · rcases List.mem_cons.mp hk2 with hEq | hk2'
            · omega
            · have := hlty k hk2'; omega
          · exact hdisj k ⟨hk1', hk2⟩
        · simp only [List.mem_cons, hmem k, or_assoc]
    · split at h
      · rename_i _ hji
        cases hm : mergeOdd (i :: xs) ys with
        | none => rw [hm] at h; cases h
        | some ws =>
          rw [hm] at h; injection h with h'; subst h'
          rcases mergeOdd_some_spec hx hys hm with ⟨hws, hdisj, hmem⟩
          refine ⟨isCanonOddB_cons.mpr ⟨hj, hws, fun k hk => ?_⟩, fun k ⟨hk1, hk2⟩ => ?_, fun k => ?_⟩
          · rcases (hmem k).mp hk with h1 | h2
            · rcases List.mem_cons.mp h1 with rfl | h1'
              · exact hji
              · exact Nat.lt_trans hji (hltx k h1')
            · exact hlty k h2
          · rcases List.mem_cons.mp hk2 with rfl | hk2'
            · rcases List.mem_cons.mp hk1 with hEq | hk1'
              · omega
              · have := hltx k hk1'; omega
            · exact hdisj k ⟨hk1, hk2'⟩
          · simp only [List.mem_cons, hmem k]
            constructor
            · rintro (rfl | h1 | h2)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl h1
              · exact Or.inr (Or.inr h2)
            · rintro (h1 | rfl | h2)
              · exact Or.inr (Or.inl h1)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr h2)
      · cases h

private theorem mergeOdd_none_iff {deg : Nat → Nat} :
    ∀ {xs ys : List Nat},
      isCanonOddB deg xs = true → isCanonOddB deg ys = true →
      (mergeOdd xs ys = none ↔ ∃ k, k ∈ xs ∧ k ∈ ys)
  | [], ys, _, _ => by rw [mergeOdd_nil_left]; simp
  | x :: xs, [], _, _ => by rw [mergeOdd_nil_right]; simp
  | i :: xs, j :: ys, hx, hy => by
    rcases isCanonOddB_cons.mp hx with ⟨_, hxs, hltx⟩
    rcases isCanonOddB_cons.mp hy with ⟨_, hys, hlty⟩
    simp only [mergeOdd]
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte, Option.map_eq_none_iff]
      rw [mergeOdd_none_iff hxs hy]
      constructor
      · rintro ⟨k, hk1, hk2⟩; exact ⟨k, List.Mem.tail _ hk1, hk2⟩
      · rintro ⟨k, hk1, hk2⟩
        rcases List.mem_cons.mp hk1 with rfl | hk1'
        · rcases List.mem_cons.mp hk2 with hEq | hk2'
          · omega
          · have := hlty k hk2'; omega
        · exact ⟨k, hk1', hk2⟩
    · by_cases hji : j < i
      · simp only [hij, hji, ↓reduceIte, Option.map_eq_none_iff]
        rw [mergeOdd_none_iff hx hys]
        constructor
        · rintro ⟨k, hk1, hk2⟩; exact ⟨k, hk1, List.Mem.tail _ hk2⟩
        · rintro ⟨k, hk1, hk2⟩
          rcases List.mem_cons.mp hk2 with rfl | hk2'
          · rcases List.mem_cons.mp hk1 with hEq | hk1'
            · omega
            · have := hltx k hk1'; omega
          · exact ⟨k, hk1, hk2'⟩
      · have hEq : i = j := by omega
        subst hEq
        simp only [hij, ↓reduceIte, true_iff]
        exact ⟨i, List.Mem.head _, List.Mem.head _⟩

private theorem mergeOdd_comm {deg : Nat → Nat} {xs ys : List Nat}
    (hx : isCanonOddB deg xs = true) (hy : isCanonOddB deg ys = true) :
    mergeOdd xs ys = mergeOdd ys xs := by
  cases h1 : mergeOdd xs ys with
  | none =>
    rcases (mergeOdd_none_iff hx hy).mp h1 with ⟨k, hk1, hk2⟩
    exact ((mergeOdd_none_iff hy hx).mpr ⟨k, hk2, hk1⟩).symm
  | some zs1 =>
    rcases mergeOdd_some_spec hx hy h1 with ⟨hzs1, hdisj, hmem1⟩
    cases h2 : mergeOdd ys xs with
    | none =>
      rcases (mergeOdd_none_iff hy hx).mp h2 with ⟨k, hk1, hk2⟩
      exact absurd ⟨hk2, hk1⟩ (hdisj k)
    | some zs2 =>
      rcases mergeOdd_some_spec hy hx h2 with ⟨hzs2, _, hmem2⟩
      congr 1
      apply canonOdd_ext hzs1 hzs2
      intro k; rw [hmem1, hmem2, or_comm]

private theorem invCount_nil_left (ys : List Nat) : invCount [] ys = 0 := rfl

private theorem invCount_cons_left (a : Nat) (xs ys : List Nat) :
    invCount (a :: xs) ys = (ys.filter (fun b => decide (b < a))).length + invCount xs ys := rfl

private theorem invCount_nil_right (xs : List Nat) : invCount xs [] = 0 := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => rw [invCount_cons_left, List.filter_nil, List.length_nil, Nat.zero_add, ih]

private theorem invCount_cons_right (xs : List Nat) (b : Nat) (ys : List Nat) :
    invCount xs (b :: ys) = (xs.filter (fun a => decide (b < a))).length + invCount xs ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [invCount_cons_left, List.filter_cons]
    by_cases h : b < a
    · simp only [h, decide_true, ↓reduceIte, List.length_cons, ih]; omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, ih]; omega

private theorem invCount_comm_disjoint : ∀ (xs ys : List Nat),
    (∀ k, ¬(k ∈ xs ∧ k ∈ ys)) →
    invCount xs ys + invCount ys xs = xs.length * ys.length
  | [], ys, _ => by simp [invCount_nil_left, invCount_nil_right]
  | a :: xs, ys, hdisj => by
    rw [invCount_cons_left, invCount_cons_right]
    have hsplit : (ys.filter (fun b => decide (b < a))).length +
        (ys.filter (fun b => decide (a < b))).length = ys.length := by
      have ha_notin : a ∉ ys := fun h => hdisj a ⟨List.Mem.head _, h⟩
      induction ys with
      | nil => rfl
      | cons b bs ihb =>
        have hba : b ≠ a := fun h => ha_notin (h ▸ List.Mem.head _)
        have hrec := ihb (fun k ⟨h1, h2⟩ => hdisj k ⟨h1, List.Mem.tail _ h2⟩)
                         (fun h => ha_notin (List.Mem.tail _ h))
        simp only [List.filter_cons, List.length_cons]
        by_cases hlt : b < a
        · have hgt : ¬ a < b := by omega
          simp only [hlt, hgt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          omega
        · have hgt : a < b := by omega
          simp only [hlt, hgt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          omega
    have ih := invCount_comm_disjoint xs ys (fun k ⟨h1, h2⟩ => hdisj k ⟨List.Mem.tail _ h1, h2⟩)
    simp only [List.length_cons, Nat.succ_mul]
    omega

private theorem filter_length_mergeOdd {deg : Nat → Nat} (p : Nat → Bool) :
    ∀ {xs ys zs : List Nat},
      isCanonOddB deg xs = true → isCanonOddB deg ys = true →
      mergeOdd xs ys = some zs →
      (zs.filter p).length = (xs.filter p).length + (ys.filter p).length
  | [], ys, zs, _, _, h => by
    rw [mergeOdd_nil_left, Option.some.injEq] at h; subst h; simp
  | x :: xs, [], zs, _, _, h => by
    rw [mergeOdd_nil_right, Option.some.injEq] at h; subst h; simp
  | i :: xs, j :: ys, zs, hx, hy, h => by
    rcases isCanonOddB_cons.mp hx with ⟨_, hxs, _⟩
    rcases isCanonOddB_cons.mp hy with ⟨_, hys, _⟩
    simp only [mergeOdd] at h
    split at h
    · cases hm : mergeOdd xs (j :: ys) with
      | none => rw [hm] at h; cases h
      | some ws =>
        rw [hm] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        have ih := filter_length_mergeOdd p hxs hy hm
        rw [List.filter_cons, List.filter_cons]
        cases p i with | false => simp [ih] | true => simp [ih]; omega
    · split at h
      · cases hm : mergeOdd (i :: xs) ys with
        | none => rw [hm] at h; cases h
        | some ws =>
          rw [hm] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          have ih := filter_length_mergeOdd p hx hys hm
          rw [List.filter_cons, show List.filter p (j :: ys) = if p j then j :: List.filter p ys else List.filter p ys from List.filter_cons]
          cases p j with | false => simp [ih] | true => simp [ih]; omega
      · cases h

private theorem invCount_mergeOdd_left {deg : Nat → Nat}
    {xs ys xy : List Nat} (zs : List Nat)
    (hx : isCanonOddB deg xs = true) (hy : isCanonOddB deg ys = true)
    (hm : mergeOdd xs ys = some xy) :
    invCount xy zs = invCount xs zs + invCount ys zs := by
  induction zs with
  | nil => simp [invCount_nil_right]
  | cons c cs ih =>
    rw [invCount_cons_right, invCount_cons_right, invCount_cons_right, ih,
        filter_length_mergeOdd (fun a => decide (c < a)) hx hy hm]
    omega

private theorem invCount_mergeOdd_right {deg : Nat → Nat}
    (xs : List Nat) {ys zs yz : List Nat}
    (hy : isCanonOddB deg ys = true) (hz : isCanonOddB deg zs = true)
    (hm : mergeOdd ys zs = some yz) :
    invCount xs yz = invCount xs ys + invCount xs zs := by
  induction xs with
  | nil => simp [invCount_nil_left]
  | cons a as ih =>
    rw [invCount_cons_left, invCount_cons_left, invCount_cons_left, ih,
        filter_length_mergeOdd (fun b => decide (b < a)) hy hz hm]
    omega

private theorem monDeg_mod_two {deg : Nat → Nat} {m : RawMon}
    (hm : IsCanonMon deg m) : monDeg deg m % 2 = m.odd.length % 2 := by
  rcases isCanonMon_iff.mp hm with ⟨he, ho⟩
  have hev : ∀ xs, isCanonEvenB deg xs = true →
      (xs.foldr (fun p acc => p.2 * deg p.1 + acc) 0) % 2 = 0 := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons p ps ih =>
      rcases p with ⟨i, e⟩
      intro h
      rcases isCanonEvenB_cons.mp h with ⟨hi, _, hps, _⟩
      simp only [List.foldr_cons]
      have h1 := ih hps
      have h2 : (e * deg i) % 2 = 0 := by rw [Nat.mul_mod, hi, Nat.mul_zero]
      omega
  have hod : ∀ xs, isCanonOddB deg xs = true →
      (xs.foldr (fun i acc => deg i + acc) 0) % 2 = xs.length % 2 := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons i is ih =>
      intro h
      rcases isCanonOddB_cons.mp h with ⟨hi, his, _⟩
      simp only [List.foldr_cons, List.length_cons]
      have h1 := ih his
      omega
  unfold monDeg
  have h1 := hev m.even he
  have h2 := hod m.odd ho
  omega


/-! ### Section 2C: Characterization of `splitEvenRaw`, `splitEvenBinom`, and `splitOdd` -/

private theorem sumQ_eq_zero {α : Type} {l : List α} {f : α → ℚ}
    (h : ∀ x ∈ l, f x = 0) : sumQ l f = 0 := by
  rw [sumQ_congr l h, sumQ_zero]

private theorem sumQ_eq_single_of_nodup {α : Type} :
    ∀ {l : List α} {x : α} {f : α → ℚ},
      l.Nodup → x ∈ l → (∀ y ∈ l, y ≠ x → f y = 0) → sumQ l f = f x
  | [], _, _, _, hmem, _ => absurd hmem List.not_mem_nil
  | a :: as, x, f, hnd, hmem, hzero => by
    rw [List.nodup_cons] at hnd
    rw [sumQ_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · have hrest : sumQ as f = 0 := sumQ_eq_zero fun y hy =>
        hzero y (List.Mem.tail _ hy) (fun h => hnd.1 (h ▸ hy))
      rw [hrest, Rat.add_zero]
    · have hne : a ≠ x := fun h => hnd.1 (h ▸ hmem')
      rw [hzero a (List.Mem.head _) hne, Rat.zero_add]
      exact sumQ_eq_single_of_nodup hnd.2 hmem' (fun y hy => hzero y (List.Mem.tail _ hy))

private theorem sumQ_eq_zero_of_all {α : Type} {l : List α} {f : α → ℚ}
    (h : ∀ x ∈ l, f x = 0) : sumQ l f = 0 := sumQ_eq_zero h

private theorem splitEvenRaw_mem_spec {deg : Nat → Nat} :
    ∀ {es : List (Nat × Nat)}, isCanonEvenB deg es = true →
      ∀ {el er}, (el, er) ∈ splitEvenRaw es →
        isCanonEvenB deg el = true ∧
        isCanonEvenB deg er = true ∧
        mergeEven el er = es ∧
        (∀ p ∈ el, ∃ q ∈ es, p.1 = q.1) ∧
        (∀ p ∈ er, ∃ q ∈ es, p.1 = q.1)
  | [], _, el, er, hmem => by
    simp only [splitEvenRaw, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, mergeEven_nil_left [], fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | (i, e) :: rest, hes, el, er, hmem => by
    rcases isCanonEvenB_cons.mp hes with ⟨hdeg, he1, hrest, hlt⟩
    simp only [splitEvenRaw, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq] at hmem
    rcases hmem with ⟨a, ha, ⟨l, r⟩, hlr, rfl, rfl⟩
    rcases splitEvenRaw_mem_spec hrest hlr with ⟨hl, hr, hmerge, hkeyl, hkeyr⟩
    have hlt_l : ∀ p ∈ l, i < p.1 := fun p hp => by
      rcases hkeyl p hp with ⟨q, hq, heq⟩; rw [heq]; exact hlt q hq
    have hlt_r : ∀ p ∈ r, i < p.1 := fun p hp => by
      rcases hkeyr p hp with ⟨q, hq, heq⟩; rw [heq]; exact hlt q hq
    have hcl : isCanonEvenB deg (if a = 0 then l else (i, a) :: l) = true := by
      split
      · exact hl
      · rename_i ha0; exact isCanonEvenB_cons.mpr ⟨hdeg, by omega, hl, hlt_l⟩
    have hcr : isCanonEvenB deg (if e - a = 0 then r else (i, e - a) :: r) = true := by
      split
      · exact hr
      · rename_i hb0; exact isCanonEvenB_cons.mpr ⟨hdeg, by omega, hr, hlt_r⟩
    have hm : mergeEven (if a = 0 then l else (i, a) :: l)
        (if e - a = 0 then r else (i, e - a) :: r) = (i, e) :: rest := by
      by_cases ha0 : a = 0
      · subst ha0
        have he0 : e ≠ 0 := by omega
        simp only [↓reduceIte, Nat.sub_zero, he0]
        cases l with
        | nil => rw [mergeEven_nil_left, ← hmerge, mergeEven_nil_left]
        | cons x l' =>
          rcases x with ⟨ix, ex⟩
          have hix : i < ix := hlt_l (ix, ex) (List.Mem.head _)
          have hnx : ¬ ix < i := by omega
          simp only [mergeEven, hnx, hix, ↓reduceIte, hmerge]
      · by_cases hb0 : e - a = 0
        · have hae : a = e := by omega
          subst hae
          simp only [ha0, hb0, ↓reduceIte]
          cases r with
          | nil => rw [mergeEven_nil_right, ← hmerge, mergeEven_nil_right]
          | cons y r' =>
            rcases y with ⟨iy, ey⟩
            have hiy : i < iy := hlt_r (iy, ey) (List.Mem.head _)
            simp only [mergeEven, hiy, ↓reduceIte, hmerge]
        · simp only [ha0, hb0, ↓reduceIte, mergeEven, Nat.lt_irrefl, hmerge]
          have : a + (e - a) = e := by omega
          rw [this]
    have hkl : ∀ p ∈ (if a = 0 then l else (i, a) :: l), ∃ q ∈ (i, e) :: rest, p.1 = q.1 := by
      intro p hp
      by_cases ha0 : a = 0
      · simp only [ha0, ↓reduceIte] at hp
        rcases hkeyl p hp with ⟨q, hq, heq⟩
        exact ⟨q, List.Mem.tail _ hq, heq⟩
      · simp only [ha0, ↓reduceIte, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact ⟨(i, e), List.Mem.head _, rfl⟩
        · rcases hkeyl p hp' with ⟨q, hq, heq⟩
          exact ⟨q, List.Mem.tail _ hq, heq⟩
    have hkr : ∀ p ∈ (if e - a = 0 then r else (i, e - a) :: r), ∃ q ∈ (i, e) :: rest, p.1 = q.1 := by
      intro p hp
      by_cases hb0 : e - a = 0
      · simp only [hb0, ↓reduceIte] at hp
        rcases hkeyr p hp with ⟨q, hq, heq⟩
        exact ⟨q, List.Mem.tail _ hq, heq⟩
      · simp only [hb0, ↓reduceIte, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact ⟨(i, e), List.Mem.head _, rfl⟩
        · rcases hkeyr p hp' with ⟨q, hq, heq⟩
          exact ⟨q, List.Mem.tail _ hq, heq⟩
    exact ⟨hcl, hcr, hm, hkl, hkr⟩

private theorem nodup_map_of_inj {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (fun x hx y hy => hinj x (List.Mem.tail _ hx) y (List.Mem.tail _ hy)) hnd.2⟩
    intro hm
    rw [List.mem_map] at hm
    rcases hm with ⟨b, hb, hfab⟩
    have := hinj b (List.Mem.tail _ hb) a (List.Mem.head _) hfab
    subst this; exact hnd.1 hb

private theorem nodup_flatMap {α β : Type} {l : List α} {f : α → List β}
    (hnd : l.Nodup)
    (hinner : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ y, y ∈ f a → y ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hinner a (List.Mem.head _),
      ih hnd.2 (fun x hx => hinner x (List.Mem.tail _ hx))
        (fun x hx y hy hxy => hdisj x (List.Mem.tail _ hx) y (List.Mem.tail _ hy) hxy), ?_⟩
    intro y hy1 z hz hEq
    subst hEq
    rw [List.mem_flatMap] at hz
    rcases hz with ⟨b, hb, hyb⟩
    have hab : a ≠ b := fun h => hnd.1 (h ▸ hb)
    exact hdisj a (List.Mem.head _) b (List.Mem.tail _ hb) hab y hy1 hyb

private theorem nodup_range (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [List.range_succ, List.nodup_append]
    refine ⟨ih, (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩), ?_⟩
    intro x hx1 y hy hEq
    subst hEq
    rw [List.mem_range] at hx1
    rw [List.mem_singleton] at hy
    omega

private theorem splitEvenRaw_nodup {deg : Nat → Nat} :
    ∀ {es : List (Nat × Nat)}, isCanonEvenB deg es = true → (splitEvenRaw es).Nodup
  | [], _ => (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
  | (i, e) :: rest, hes => by
    rcases isCanonEvenB_cons.mp hes with ⟨_, _, hrest, hlt⟩
    have hnd_rest := splitEvenRaw_nodup hrest
    have hlt_mem : ∀ p ∈ splitEvenRaw rest,
        (∀ q ∈ p.1, i < q.1) ∧ (∀ q ∈ p.2, i < q.1) := fun ⟨l, r⟩ hlr => by
      rcases splitEvenRaw_mem_spec hrest hlr with ⟨_, _, _, hkl, hkr⟩
      exact ⟨fun q hq => by rcases hkl q hq with ⟨z, hz, heq⟩; rw [heq]; exact hlt z hz,
             fun q hq => by rcases hkr q hq with ⟨z, hz, heq⟩; rw [heq]; exact hlt z hz⟩
    show ((List.range (e + 1)).flatMap fun a =>
      (splitEvenRaw rest).map fun (l, r) =>
        (if a = 0 then l else (i, a) :: l,
         if e - a = 0 then r else (i, e - a) :: r)).Nodup
    apply nodup_flatMap (nodup_range (e + 1))
    · intro a _
      apply nodup_map_of_inj _ hnd_rest
      intro ⟨l₁, r₁⟩ _ ⟨l₂, r₂⟩ _ hEq
      simp only [Prod.mk.injEq] at hEq
      rcases hEq with ⟨h1, h2⟩
      have hl : l₁ = l₂ := by
        by_cases ha : a = 0
        · simp only [ha, ↓reduceIte] at h1; exact h1
        · simp only [ha, ↓reduceIte, List.cons.injEq] at h1; exact h1.2
      have hr : r₁ = r₂ := by
        by_cases hb : e - a = 0
        · simp only [hb, ↓reduceIte] at h2; exact h2
        · simp only [hb, ↓reduceIte, List.cons.injEq] at h2; exact h2.2
      rw [hl, hr]
    · intro a _ b _ hab ⟨el, er⟩ hm1 hm2
      rw [List.mem_map] at hm1 hm2
      rcases hm1 with ⟨⟨l₁, r₁⟩, hlr₁, hEq1⟩
      rcases hm2 with ⟨⟨l₂, r₂⟩, hlr₂, hEq2⟩
      have h1 := (Prod.mk.inj hEq1).1
      have h2 := (Prod.mk.inj hEq2).1
      have hEq := h1.trans h2.symm
      by_cases ha : a = 0
      · have hb : b ≠ 0 := fun h => hab (ha.trans h.symm)
        simp only [ha, hb, ↓reduceIte] at hEq
        have := (hlt_mem (l₁, r₁) hlr₁).1 (i, b) (hEq ▸ List.Mem.head _)
        omega
      · by_cases hb : b = 0
        · simp only [ha, hb, ↓reduceIte] at hEq
          have := (hlt_mem (l₂, r₂) hlr₂).1 (i, a) (hEq.symm ▸ List.Mem.head _)
          omega
        · simp only [ha, hb, ↓reduceIte, List.cons.injEq, Prod.mk.injEq] at hEq
          exact hab hEq.1.2

private theorem splitEvenRaw_complete {deg : Nat → Nat} :
    ∀ {es el er : List (Nat × Nat)},
      isCanonEvenB deg el = true → isCanonEvenB deg er = true →
      mergeEven el er = es →
      (el, er) ∈ splitEvenRaw es
  | [], el, er, hel, her, hm => by
    cases el with
    | nil =>
      cases er with
      | nil => exact List.Mem.head _
      | cons y _ => rw [mergeEven_nil_left] at hm; cases hm
    | cons x _ =>
      cases er with
      | nil => rw [mergeEven_nil_right] at hm; cases hm
      | cons y _ =>
        rcases x with ⟨ix, ex⟩; rcases y with ⟨iy, ey⟩
        simp only [mergeEven] at hm
        split at hm
        · cases hm
        · split at hm <;> cases hm
  | (i, e) :: rest, el, er, hel, her, hm => by
    have hes : isCanonEvenB deg ((i, e) :: rest) = true := hm ▸ isCanonEvenB_mergeEven deg el er hel her
    rcases isCanonEvenB_cons.mp hes with ⟨_, he1, _, _⟩
    simp only [splitEvenRaw, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
    cases el with
    | nil =>
      rw [mergeEven_nil_left] at hm; subst hm
      rcases isCanonEvenB_cons.mp her with ⟨_, _, hrest, _⟩
      refine ⟨0, by omega, ([], rest), splitEvenRaw_complete rfl hrest (mergeEven_nil_left rest), ?_, ?_⟩
      · simp
      · have he0 : e ≠ 0 := by omega
        simp [he0]
    | cons x l' =>
      cases er with
      | nil =>
        rw [mergeEven_nil_right] at hm
        injection hm with hx hrest; subst hx; subst hrest
        rcases isCanonEvenB_cons.mp hel with ⟨_, _, hrest', _⟩
        refine ⟨e, by omega, (l', []), splitEvenRaw_complete hrest' rfl (mergeEven_nil_right l'), ?_, ?_⟩
        · have he0 : e ≠ 0 := by omega
          simp [he0]
        · simp
      | cons y r' =>
        rcases x with ⟨ix, ex⟩; rcases y with ⟨iy, ey⟩
        rcases isCanonEvenB_cons.mp hel with ⟨_, hex1, hl', _⟩
        rcases isCanonEvenB_cons.mp her with ⟨_, hey1, hr', _⟩
        simp only [mergeEven] at hm
        by_cases hxy : ix < iy
        · simp only [hxy, ↓reduceIte, List.cons.injEq, Prod.mk.injEq] at hm
          rcases hm with ⟨⟨rfl, rfl⟩, hrest⟩
          refine ⟨ex, by omega, (l', (iy, ey) :: r'),
            splitEvenRaw_complete hl' her hrest, ?_, ?_⟩
          · have : ex ≠ 0 := by omega
            simp [this]
          · simp
        · by_cases hyx : iy < ix
          · simp only [hxy, hyx, ↓reduceIte, List.cons.injEq, Prod.mk.injEq] at hm
            rcases hm with ⟨⟨rfl, rfl⟩, hrest⟩
            refine ⟨0, by omega, ((ix, ex) :: l', r'),
              splitEvenRaw_complete hel hr' hrest, ?_, ?_⟩
            · simp
            · have hey0 : ey ≠ 0 := by omega
              simp [hey0]
          · have hEq : ix = iy := by omega
            subst hEq
            simp only [hxy, ↓reduceIte, List.cons.injEq, Prod.mk.injEq] at hm
            rcases hm with ⟨⟨rfl, rfl⟩, hrest⟩
            refine ⟨ex, by omega, (l', r'),
              splitEvenRaw_complete hl' hr' hrest, ?_, ?_⟩
            · have : ex ≠ 0 := by omega
              simp [this]
            · have hsub : ex + ey - ex = ey := by omega
              have hne : ey ≠ 0 := by omega
              simp [hsub, hne]

private theorem sumQ_splitEvenBinom {deg : Nat → Nat} :
    ∀ {es : List (Nat × Nat)}, isCanonEvenB deg es = true →
      ∀ (g : List (Nat × Nat) → List (Nat × Nat) → ℚ),
        sumQ (splitEvenBinom es) (fun t => t.2.2 * g t.1 t.2.1) =
        sumQ (splitEvenRaw es) (fun p => (binomEven p.1 p.2 : ℚ) * g p.1 p.2)
  | [], _, g => by simp [splitEvenBinom, splitEvenRaw, sumQ, binomEven]
  | (i, e) :: rest, hes, g => by
    rcases isCanonEvenB_cons.mp hes with ⟨_, he1, hrest, hlt⟩
    simp only [splitEvenBinom, splitEvenRaw, sumQ_flatMap]
    apply sumQ_congr
    intro a ha
    rw [List.mem_range] at ha
    rw [sumQ_map, sumQ_map]
    have hfactor : sumQ (splitEvenBinom rest) (fun t =>
        ((binom e a : ℚ) * t.2.2) *
          g (if a = 0 then t.1 else (i, a) :: t.1) (if e - a = 0 then t.2.1 else (i, e - a) :: t.2.1)) =
        (binom e a : ℚ) * sumQ (splitEvenBinom rest) (fun t =>
          t.2.2 * g (if a = 0 then t.1 else (i, a) :: t.1) (if e - a = 0 then t.2.1 else (i, e - a) :: t.2.1)) := by
      rw [← sumQ_mul_left]
      apply sumQ_congr; intro t _; rw [Rat.mul_assoc]
    rw [hfactor, sumQ_splitEvenBinom hrest (fun l r =>
      g (if a = 0 then l else (i, a) :: l) (if e - a = 0 then r else (i, e - a) :: r)), ← sumQ_mul_left]
    apply sumQ_congr
    intro ⟨l, r⟩ hlr
    rcases splitEvenRaw_mem_spec hrest hlr with ⟨_, _, _, hkl, hkr⟩
    have hlt_l : ∀ p ∈ l, i < p.1 := fun p hp => by
      rcases hkl p hp with ⟨q, hq, heq⟩; rw [heq]; exact hlt q hq
    have hlt_r : ∀ p ∈ r, i < p.1 := fun p hp => by
      rcases hkr p hp with ⟨q, hq, heq⟩; rw [heq]; exact hlt q hq
    rw [← Rat.mul_assoc, ← natCast_mul_q]
    congr 2
    by_cases ha0 : a = 0
    · subst ha0
      have he0 : e ≠ 0 := by omega
      simp only [↓reduceIte, Nat.sub_zero, he0, binom, Nat.one_mul]
      cases l with
      | nil => simp [binomEven]
      | cons x l' =>
        rcases x with ⟨ix, ex⟩
        have hix : i < ix := hlt_l (ix, ex) (List.Mem.head _)
        have hnx : ¬ ix < i := by omega
        simp [binomEven, hnx, hix]
    · by_cases hb0 : e - a = 0
      · have hae : a = e := by omega
        subst hae
        simp only [ha0, hb0, ↓reduceIte, binom_self, Nat.one_mul]
        cases r with
        | nil => rw [binomEven_nil_right, binomEven_nil_right]
        | cons y r' =>
          rcases y with ⟨iy, ey⟩
          have hiy : i < iy := hlt_r (iy, ey) (List.Mem.head _)
          simp [binomEven, hiy]
      · simp only [ha0, hb0, ↓reduceIte, binomEven, Nat.lt_irrefl]
        have : a + (e - a) = e := by omega
        rw [this]

private theorem sumQ_splitEvenRaw_antipode_left {deg : Nat → Nat} :
    ∀ {es : List (Nat × Nat)}, isCanonEvenB deg es = true →
      sumQ (splitEvenRaw es) (fun p =>
        signQ (p.1.foldr (fun q acc => q.2 + acc) 0) * (binomEven p.1 p.2 : ℚ)) =
      if es = [] then 1 else 0
  | [], _ => by simp [splitEvenRaw, sumQ, signQ, binomEven]
  | (i, e) :: rest, hes => by
    rcases isCanonEvenB_cons.mp hes with ⟨_, he1, hrest, _⟩
    rw [sumQ_congr (splitEvenRaw ((i, e) :: rest)) (fun p _ => Rat.mul_comm _ _),
        ← sumQ_splitEvenBinom hes (fun el _ => signQ (el.foldr (fun q acc => q.2 + acc) 0))]
    simp only [splitEvenBinom, sumQ_flatMap, sumQ_map]
    have hsplit : sumQ (List.range (e + 1)) (fun a =>
        sumQ (splitEvenBinom rest) (fun t =>
          ((binom e a : ℚ) * t.2.2) *
            signQ ((if a = 0 then t.1 else (i, a) :: t.1).foldr (fun q acc => q.2 + acc) 0))) =
        (sumQ (List.range (e + 1)) (fun a => signQ a * (binom e a : ℚ))) *
        (sumQ (splitEvenBinom rest) (fun t =>
          t.2.2 * signQ (t.1.foldr (fun q acc => q.2 + acc) 0))) := by
      rw [← sumQ_mul_right]
      apply sumQ_congr; intro a _
      rw [← sumQ_mul_left]
      apply sumQ_congr; intro ⟨l, r, w⟩ _
      have hlen : (if a = 0 then l else (i, a) :: l).foldr (fun q acc => q.2 + acc) 0 =
          a + l.foldr (fun q acc => q.2 + acc) 0 := by
        by_cases ha0 : a = 0
        · simp [ha0]
        · simp [ha0]
      rw [hlen, signQ_add]
      dsimp only
      calc (binom e a : ℚ) * w * (signQ a * signQ (l.foldr (fun q acc => q.2 + acc) 0))
          = ((binom e a : ℚ) * signQ a) * (w * signQ (l.foldr (fun q acc => q.2 + acc) 0)) := by
            rw [Rat.mul_assoc, ← Rat.mul_assoc w, Rat.mul_comm w (signQ a), Rat.mul_assoc, ← Rat.mul_assoc]
        _ = (signQ a * (binom e a : ℚ)) * (w * signQ (l.foldr (fun q acc => q.2 + acc) 0)) := by
            rw [Rat.mul_comm (binom e a : ℚ) (signQ a)]
    have hconv : sumQ (splitEvenBinom ((i, e) :: rest))
        (fun t => t.2.2 * signQ (t.1.foldr (fun q acc => q.2 + acc) 0)) =
        sumQ (List.range (e + 1)) (fun a =>
          sumQ (splitEvenBinom rest) (fun t =>
            ((binom e a : ℚ) * t.2.2) *
              signQ ((if a = 0 then t.1 else (i, a) :: t.1).foldr (fun q acc => q.2 + acc) 0))) := by
      simp only [splitEvenBinom, sumQ_flatMap, sumQ_map]
    have h0 := binom_alt_sum e he1
    have hmain : sumQ (List.range (e + 1)) (fun a =>
        sumQ (splitEvenBinom rest) (fun t =>
          ((binom e a : ℚ) * t.2.2) *
            signQ ((if a = 0 then t.1 else (i, a) :: t.1).foldr (fun q acc => q.2 + acc) 0))) = 0 := by
      rw [hsplit, h0, Rat.zero_mul]
    rw [hmain]
    simp

private theorem sumQ_splitEvenRaw_antipode_right {deg : Nat → Nat} :
    ∀ {es : List (Nat × Nat)}, isCanonEvenB deg es = true →
      sumQ (splitEvenRaw es) (fun p =>
        signQ (p.2.foldr (fun q acc => q.2 + acc) 0) * (binomEven p.1 p.2 : ℚ)) =
      if es = [] then 1 else 0
  | [], _ => by simp [splitEvenRaw, sumQ, signQ, binomEven]
  | (i, e) :: rest, hes => by
    rcases isCanonEvenB_cons.mp hes with ⟨_, he1, hrest, _⟩
    rw [sumQ_congr (splitEvenRaw ((i, e) :: rest)) (fun p _ => Rat.mul_comm _ _),
        ← sumQ_splitEvenBinom hes (fun _ er => signQ (er.foldr (fun q acc => q.2 + acc) 0))]
    simp only [splitEvenBinom, sumQ_flatMap, sumQ_map]
    have hsplit : sumQ (List.range (e + 1)) (fun a =>
        sumQ (splitEvenBinom rest) (fun t =>
          ((binom e a : ℚ) * t.2.2) *
            signQ ((if e - a = 0 then t.2.1 else (i, e - a) :: t.2.1).foldr (fun q acc => q.2 + acc) 0))) =
        (sumQ (List.range (e + 1)) (fun a => signQ (e - a) * (binom e a : ℚ))) *
        (sumQ (splitEvenBinom rest) (fun t =>
          t.2.2 * signQ (t.2.1.foldr (fun q acc => q.2 + acc) 0))) := by
      rw [← sumQ_mul_right]
      apply sumQ_congr; intro a _
      rw [← sumQ_mul_left]
      apply sumQ_congr; intro ⟨l, r, w⟩ _
      have hlen : (if e - a = 0 then r else (i, e - a) :: r).foldr (fun q acc => q.2 + acc) 0 =
          (e - a) + r.foldr (fun q acc => q.2 + acc) 0 := by
        by_cases hb0 : e - a = 0
        · simp [hb0]
        · simp [hb0]
      rw [hlen, signQ_add]
      dsimp only
      calc (binom e a : ℚ) * w * (signQ (e - a) * signQ (r.foldr (fun q acc => q.2 + acc) 0))
          = ((binom e a : ℚ) * signQ (e - a)) * (w * signQ (r.foldr (fun q acc => q.2 + acc) 0)) := by
            rw [Rat.mul_assoc, ← Rat.mul_assoc w, Rat.mul_comm w (signQ (e - a)), Rat.mul_assoc, ← Rat.mul_assoc]
        _ = (signQ (e - a) * (binom e a : ℚ)) * (w * signQ (r.foldr (fun q acc => q.2 + acc) 0)) := by
            rw [Rat.mul_comm (binom e a : ℚ) (signQ (e - a))]
    rw [hsplit, binom_alt_sum_right e he1, Rat.zero_mul]
    simp

private theorem splitOdd_mem_spec {deg : Nat → Nat} :
    ∀ {os : List Nat}, isCanonOddB deg os = true →
      ∀ {ol or_ : List Nat} {w : ℚ}, (ol, or_, w) ∈ splitOdd os →
        isCanonOddB deg ol = true ∧
        isCanonOddB deg or_ = true ∧
        mergeOdd ol or_ = some os ∧
        w = signQ (invCount ol or_) ∧
        (∀ x ∈ ol, x ∈ os) ∧
        (∀ x ∈ or_, x ∈ os)
  | [], _, ol, or_, w, hmem => by
    simp only [splitOdd, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, mergeOdd_nil_left [], rfl, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | i :: rest, hos, ol, or_, w, hmem => by
    rcases isCanonOddB_cons.mp hos with ⟨hdeg, hrest, hlt⟩
    simp only [splitOdd, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨⟨l, r, w'⟩, hlr, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
    · rcases splitOdd_mem_spec hrest hlr with ⟨hl, hr, hmerge, hw, hsubl, hsubr⟩
      have hlt_l : ∀ x ∈ l, i < x := fun x hx => hlt x (hsubl x hx)
      have hlt_r : ∀ x ∈ or_, i < x := fun x hx => hlt x (hsubr x hx)
      have hcl : isCanonOddB deg (i :: l) = true := isCanonOddB_cons.mpr ⟨hdeg, hl, hlt_l⟩
      have hm : mergeOdd (i :: l) or_ = some (i :: rest) := by
        cases or_ with
        | nil => rw [mergeOdd_nil_right]; rw [mergeOdd_nil_right, Option.some.injEq] at hmerge; rw [hmerge]
        | cons y r' =>
          have hiy : i < y := hlt_r y (List.Mem.head _)
          simp only [mergeOdd, hiy, ↓reduceIte, hmerge, Option.map_some]
      have hinv : invCount (i :: l) or_ = invCount l or_ := by
        rw [invCount_cons_left]
        have hf : or_.filter (fun b => decide (b < i)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro b hb; simp only [decide_eq_true_eq]; have := hlt_r b hb; omega
        rw [hf, List.length_nil, Nat.zero_add]
      exact ⟨hcl, hr, hm, by rw [hinv, hw],
        fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact List.Mem.head _; exact List.Mem.tail _ (hsubl x hx'),
        fun x hx => List.Mem.tail _ (hsubr x hx)⟩
    · rcases splitOdd_mem_spec hrest hlr with ⟨hl, hr, hmerge, hw, hsubl, hsubr⟩
      have hlt_l : ∀ x ∈ ol, i < x := fun x hx => hlt x (hsubl x hx)
      have hlt_r : ∀ x ∈ r, i < x := fun x hx => hlt x (hsubr x hx)
      have hcr : isCanonOddB deg (i :: r) = true := isCanonOddB_cons.mpr ⟨hdeg, hr, hlt_r⟩
      have hm : mergeOdd ol (i :: r) = some (i :: rest) := by
        cases ol with
        | nil => rw [mergeOdd_nil_left]; rw [mergeOdd_nil_left, Option.some.injEq] at hmerge; rw [hmerge]
        | cons x l' =>
          have hix : i < x := hlt_l x (List.Mem.head _)
          have hnx : ¬ x < i := by omega
          simp only [mergeOdd, hnx, hix, ↓reduceIte, hmerge, Option.map_some]
      have hinv : invCount ol (i :: r) = ol.length + invCount ol r := by
        rw [invCount_cons_right]
        have hf : ol.filter (fun a => decide (i < a)) = ol := by
          rw [List.filter_eq_self]
          intro a ha; simp only [decide_eq_true_eq]; exact hlt_l a ha
        rw [hf]
      exact ⟨hl, hcr, hm, by rw [hinv, signQ_add, hw],
        fun x hx => List.Mem.tail _ (hsubl x hx),
        fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact List.Mem.head _; exact List.Mem.tail _ (hsubr x hx')⟩

private theorem splitOdd_nodup {deg : Nat → Nat} :
    ∀ {os : List Nat}, isCanonOddB deg os = true → (splitOdd os).Nodup
  | [], _ => (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
  | i :: rest, hos => by
    rcases isCanonOddB_cons.mp hos with ⟨_, hrest, hlt⟩
    have hnd := splitOdd_nodup hrest
    show ((splitOdd rest).flatMap fun (l, r, w) =>
      [(i :: l, r, w), (l, i :: r, signQ l.length * w)]).Nodup
    apply nodup_flatMap hnd
    · intro ⟨l, r, w⟩ hlr
      rw [List.nodup_cons, List.mem_singleton]
      refine ⟨?_, (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)⟩
      intro hEq
      have hl := (Prod.mk.inj hEq).1
      rcases splitOdd_mem_spec hrest hlr with ⟨_, _, _, _, hsubl, _⟩
      have := hlt i (hsubl i (hl ▸ List.Mem.head _))
      omega
    · intro ⟨l₁, r₁, w₁⟩ h1 ⟨l₂, r₂, w₂⟩ h2 hne ⟨ol, or_, w⟩ hm1 hm2
      rcases splitOdd_mem_spec hrest h1 with ⟨_, _, _, _, hsubl1, hsubr1⟩
      rcases splitOdd_mem_spec hrest h2 with ⟨_, _, _, _, hsubl2, hsubr2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm1 hm2
      rcases hm1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rcases hm2 with ⟨hl, hr, hw⟩ | ⟨hl, hr, _⟩
        · injection hl with _ hl'; subst hl'; subst hr; subst hw; exact hne rfl
        · have := hlt i (hsubl2 i (hl ▸ List.Mem.head _)); omega
      · rcases hm2 with ⟨hl, hr, _⟩ | ⟨hl, hr, hw⟩
        · have := hlt i (hsubl1 i (hl.symm ▸ List.Mem.head _)); omega
        · injection hr with _ hr'; subst hl; subst hr'
          have hw' : w₁ = w₂ := by
            have := congrArg (signQ ol.length * ·) hw
            simp only [← Rat.mul_assoc, signQ_mul_self, Rat.one_mul] at this
            exact this
          subst hw'; exact hne rfl

private theorem splitOdd_complete {deg : Nat → Nat} :
    ∀ {os ol or_ : List Nat},
      isCanonOddB deg ol = true → isCanonOddB deg or_ = true →
      mergeOdd ol or_ = some os →
      (ol, or_, signQ (invCount ol or_)) ∈ splitOdd os
  | [], ol, or_, _, _, hm => by
    cases ol with
    | nil =>
      cases or_ with
      | nil => exact List.Mem.head _
      | cons _ _ => rw [mergeOdd_nil_left, Option.some.injEq] at hm; cases hm
    | cons a l' =>
      cases or_ with
      | nil => rw [mergeOdd_nil_right, Option.some.injEq] at hm; cases hm
      | cons b r' =>
        simp only [mergeOdd] at hm
        split at hm
        · cases mergeOdd l' (b :: r') <;> simp at hm
        · split at hm
          · cases mergeOdd (a :: l') r' <;> simp at hm
          · cases hm
  | i :: rest, ol, or_, hol, hor, hm => by
    have hos : isCanonOddB deg (i :: rest) = true := (mergeOdd_some_spec hol hor hm).1
    rcases isCanonOddB_cons.mp hos with ⟨_, hrest, hlt⟩
    simp only [splitOdd, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    cases ol with
    | nil =>
      rw [mergeOdd_nil_left, Option.some.injEq] at hm; subst hm
      refine ⟨([], rest, signQ (invCount [] rest)), splitOdd_complete rfl hrest (mergeOdd_nil_left rest), Or.inr ?_⟩
      simp [invCount_nil_left, signQ]
    | cons x l' =>
      cases or_ with
      | nil =>
        rw [mergeOdd_nil_right, Option.some.injEq] at hm
        injection hm with hx hrest'; subst hx; subst hrest'
        refine ⟨(l', [], signQ (invCount l' [])), splitOdd_complete hrest rfl (mergeOdd_nil_right l'), Or.inl ?_⟩
        simp [invCount_nil_right]
      | cons y r' =>
        rcases isCanonOddB_cons.mp hol with ⟨_, hl', hltl⟩
        rcases isCanonOddB_cons.mp hor with ⟨_, hr', hltr⟩
        simp only [mergeOdd] at hm
        by_cases hxy : x < y
        · simp only [hxy, ↓reduceIte] at hm
          cases hm' : mergeOdd l' (y :: r') with
          | none => rw [hm'] at hm; cases hm
          | some ws =>
            rw [hm'] at hm; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hm
            rcases hm with ⟨rfl, rfl⟩
            have hinv : invCount (x :: l') (y :: r') = invCount l' (y :: r') := by
              rw [invCount_cons_left]
              have hf : (y :: r').filter (fun b => decide (b < x)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro b hb; simp only [decide_eq_true_eq]
                rcases List.mem_cons.mp hb with rfl | hb'
                · omega
                · have := hltr b hb'; omega
              rw [hf, List.length_nil, Nat.zero_add]
            refine ⟨(l', y :: r', signQ (invCount l' (y :: r'))),
              splitOdd_complete hl' hor hm', Or.inl ?_⟩
            rw [hinv]
        · by_cases hyx : y < x
          · simp only [hxy, hyx, ↓reduceIte] at hm
            cases hm' : mergeOdd (x :: l') r' with
            | none => rw [hm'] at hm; cases hm
            | some ws =>
              rw [hm'] at hm; simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hm
              rcases hm with ⟨rfl, rfl⟩
              have hinv : invCount (x :: l') (y :: r') = (x :: l').length + invCount (x :: l') r' := by
                rw [invCount_cons_right]
                have hf : (x :: l').filter (fun a => decide (y < a)) = x :: l' := by
                  rw [List.filter_eq_self]
                  intro a ha; simp only [decide_eq_true_eq]
                  rcases List.mem_cons.mp ha with rfl | ha'
                  · exact hyx
                  · exact Nat.lt_trans hyx (hltl a ha')
                rw [hf]
              refine ⟨(x :: l', r', signQ (invCount (x :: l') r')),
                splitOdd_complete hol hr' hm', Or.inr ?_⟩
              rw [hinv, signQ_add]
          · simp only [hxy, hyx, ↓reduceIte] at hm; cases hm

private theorem splitOdd_weight_sq : ∀ (os : List Nat),
    ∀ t ∈ splitOdd os, t.2.2 * t.2.2 = 1
  | [], t, hm => by
    simp only [splitOdd, List.mem_singleton] at hm; subst hm; simp
  | i :: rest, t, hm => by
    simp only [splitOdd, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨⟨l, r, w⟩, hlr, rfl | rfl⟩
    · exact splitOdd_weight_sq rest (l, r, w) hlr
    · have hw := splitOdd_weight_sq rest (l, r, w) hlr
      show (signQ l.length * w) * (signQ l.length * w) = 1
      calc (signQ l.length * w) * (signQ l.length * w)
          = (signQ l.length * signQ l.length) * (w * w) := by
            rw [Rat.mul_assoc, ← Rat.mul_assoc w, Rat.mul_comm w, Rat.mul_assoc, ← Rat.mul_assoc]
        _ = 1 * 1 := by rw [signQ_mul_self, hw]
        _ = 1 := Rat.one_mul 1

private theorem sumQ_splitOdd_antipode_left : ∀ (os : List Nat),
    sumQ (splitOdd os) (fun t => signQ t.1.length * (t.2.2 * t.2.2)) =
    if os = [] then 1 else 0
  | [] => by simp [splitOdd, sumQ, signQ]
  | i :: rest => by
    simp only [splitOdd, sumQ_flatMap]
    have h0 : sumQ (splitOdd rest) (fun t =>
        sumQ [(i :: t.1, t.2.1, t.2.2), (t.1, i :: t.2.1, signQ t.1.length * t.2.2)]
          (fun u => signQ u.1.length * (u.2.2 * u.2.2))) = 0 := by
      apply sumQ_eq_zero
      intro ⟨l, r, w⟩ hlr
      have hw := splitOdd_weight_sq rest (l, r, w) hlr
      have hw2 : (signQ l.length * w) * (signQ l.length * w) = 1 := by
        calc (signQ l.length * w) * (signQ l.length * w)
            = (signQ l.length * signQ l.length) * (w * w) := by
              rw [Rat.mul_assoc, ← Rat.mul_assoc w, Rat.mul_comm w, Rat.mul_assoc, ← Rat.mul_assoc]
          _ = 1 * 1 := by rw [signQ_mul_self, hw]
          _ = 1 := Rat.one_mul 1
      simp only [sumQ, List.foldr_cons, List.foldr_nil, Rat.add_zero, List.length_cons,
                 hw, hw2, Rat.mul_one, signQ_succ]
      rw [Rat.add_comm, Rat.add_neg_cancel]
    rw [h0]; simp

private theorem sumQ_splitOdd_antipode_right : ∀ (os : List Nat),
    sumQ (splitOdd os) (fun t => signQ t.2.1.length * (t.2.2 * t.2.2)) =
    if os = [] then 1 else 0
  | [] => by simp [splitOdd, sumQ, signQ]
  | i :: rest => by
    simp only [splitOdd, sumQ_flatMap]
    have h0 : sumQ (splitOdd rest) (fun t =>
        sumQ [(i :: t.1, t.2.1, t.2.2), (t.1, i :: t.2.1, signQ t.1.length * t.2.2)]
          (fun u => signQ u.2.1.length * (u.2.2 * u.2.2))) = 0 := by
      apply sumQ_eq_zero
      intro ⟨l, r, w⟩ hlr
      have hw := splitOdd_weight_sq rest (l, r, w) hlr
      have hw2 : (signQ l.length * w) * (signQ l.length * w) = 1 := by
        calc (signQ l.length * w) * (signQ l.length * w)
            = (signQ l.length * signQ l.length) * (w * w) := by
              rw [Rat.mul_assoc, ← Rat.mul_assoc w, Rat.mul_comm w, Rat.mul_assoc, ← Rat.mul_assoc]
          _ = 1 * 1 := by rw [signQ_mul_self, hw]
          _ = 1 := Rat.one_mul 1
      simp only [sumQ, List.foldr_cons, List.foldr_nil, Rat.add_zero, List.length_cons,
                 hw, hw2, Rat.mul_one, signQ_succ]
      exact Rat.add_neg_cancel _
    rw [h0]; simp

/-! ### Section 3A: Basis Expansion, Bilinearity & Hopf Algebra Axioms (9 of 10) -/

private theorem mergeOdd_assoc {deg : Nat → Nat} {xs ys zs : List Nat}
    (hx : isCanonOddB deg xs = true) (hy : isCanonOddB deg ys = true)
    (hz : isCanonOddB deg zs = true) :
    (match mergeOdd xs ys with | none => none | some xy => mergeOdd xy zs) =
    (match mergeOdd ys zs with | none => none | some yz => mergeOdd xs yz) := by
  cases hxy : mergeOdd xs ys with
  | none =>
    dsimp only
    rcases (mergeOdd_none_iff hx hy).mp hxy with ⟨k, hkx, hky⟩
    cases hyz : mergeOdd ys zs with
    | none => rfl
    | some yz =>
      dsimp only
      rcases mergeOdd_some_spec hy hz hyz with ⟨hyz_c, _, hmem⟩
      exact ((mergeOdd_none_iff hx hyz_c).mpr ⟨k, hkx, (hmem k).mpr (Or.inl hky)⟩).symm
  | some xy =>
    dsimp only
    rcases mergeOdd_some_spec hx hy hxy with ⟨hxy_c, hdisj_xy, hmem_xy⟩
    cases hxyz : mergeOdd xy zs with
    | none =>
      rcases (mergeOdd_none_iff hxy_c hz).mp hxyz with ⟨k, hkxy, hkz⟩
      rcases (hmem_xy k).mp hkxy with hkx | hky
      · cases hyz : mergeOdd ys zs with
        | none => rfl
        | some yz =>
          dsimp only
          rcases mergeOdd_some_spec hy hz hyz with ⟨hyz_c, _, hmem_yz⟩
          exact ((mergeOdd_none_iff hx hyz_c).mpr ⟨k, hkx, (hmem_yz k).mpr (Or.inr hkz)⟩).symm
      · rw [(mergeOdd_none_iff hy hz).mpr ⟨k, hky, hkz⟩]
    | some xyz =>
      rcases mergeOdd_some_spec hxy_c hz hxyz with ⟨hxyz_c, hdisj_xyz, hmem_xyz⟩
      cases hyz : mergeOdd ys zs with
      | none =>
        rcases (mergeOdd_none_iff hy hz).mp hyz with ⟨k, hky, hkz⟩
        exact absurd ⟨(hmem_xy k).mpr (Or.inr hky), hkz⟩ (hdisj_xyz k)
      | some yz =>
        dsimp only
        rcases mergeOdd_some_spec hy hz hyz with ⟨hyz_c, _, hmem_yz⟩
        cases hx_yz : mergeOdd xs yz with
        | none =>
          rcases (mergeOdd_none_iff hx hyz_c).mp hx_yz with ⟨k, hkx, hkyz⟩
          rcases (hmem_yz k).mp hkyz with hky | hkz
          · exact absurd ⟨hkx, hky⟩ (hdisj_xy k)
          · exact absurd ⟨(hmem_xy k).mpr (Or.inl hkx), hkz⟩ (hdisj_xyz k)
        | some xyz' =>
          rcases mergeOdd_some_spec hx hyz_c hx_yz with ⟨hxyz'_c, _, hmem_xyz'⟩
          congr 1
          apply canonOdd_ext hxyz_c hxyz'_c
          intro k
          rw [hmem_xyz, hmem_xy, hmem_xyz', hmem_yz, or_assoc]

private theorem isCanonMon_iff_pair (deg : Nat → Nat) (m : RawMon) :
    IsCanonMon deg m ↔ isCanonEvenB deg m.even = true ∧ isCanonOddB deg m.odd = true := by
  simp [IsCanonMon, isCanonMonB]

private def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: as => if a ∈ as then dedupList as else a :: dedupList as

private theorem mem_dedupList {α : Type} [DecidableEq α] :
    ∀ (l : List α) (x : α), x ∈ dedupList l ↔ x ∈ l
  | [], _ => Iff.rfl
  | a :: as, x => by
    simp only [dedupList]
    by_cases h : a ∈ as
    · simp only [h, ↓reduceIte, mem_dedupList as x, List.mem_cons]
      exact ⟨fun hx => Or.inr hx, fun hx => hx.elim (fun heq => heq ▸ h) id⟩
    · rw [if_neg h, List.mem_cons, mem_dedupList as x, List.mem_cons]

private theorem nodup_dedupList {α : Type} [DecidableEq α] :
    ∀ (l : List α), (dedupList l).Nodup
  | [] => List.nodup_nil
  | a :: as => by
    simp only [dedupList]
    by_cases h : a ∈ as
    · rw [if_pos h]; exact nodup_dedupList as
    · rw [if_neg h, List.nodup_cons, mem_dedupList]
      exact ⟨h, nodup_dedupList as⟩

private theorem valid_canon_supp {deg : Nat → Nat} {x : SymGr} (hx : IsValidSym deg x) :
    ∃ supp : List RawMon, supp.Nodup ∧ (∀ m ∈ supp, IsCanonMon deg m) ∧
      x = symSum supp (fun m => symSmul (x m) (symSingle m 1)) := by
  rcases hx with ⟨hcanon, supp0, hsupp0⟩
  let supp := dedupList (supp0.filter (fun m => isCanonMonB deg m))
  refine ⟨supp, nodup_dedupList _, ?_, ?_⟩
  · intro m hm
    rw [mem_dedupList, List.mem_filter] at hm
    exact hm.2
  · funext m'
    unfold symSum symSmul symSingle
    by_cases hm' : m' ∈ supp
    · rw [sumQ_eq_single_of_nodup (nodup_dedupList _) hm']
      · simp
      · intro y _ hne; simp [hne.symm]
    · have hzero : x m' = 0 := by
        by_cases hc : IsCanonMon deg m'
        · apply hsupp0
          intro hmem
          apply hm'
          rw [mem_dedupList, List.mem_filter]
          exact ⟨hmem, hc⟩
        · exact hcanon m' hc
      rw [hzero]
      symm
      apply sumQ_eq_zero
      intro y hy
      have hne : m' ≠ y := fun h => hm' (h ▸ hy)
      simp [hne]

private theorem isValidSym_single {deg : Nat → Nat} {m : RawMon} (hm : IsCanonMon deg m) (c : ℚ) :
    IsValidSym deg (symSingle m c) := by
  refine ⟨fun m' hnc => ?_, [m], fun m' hnm => ?_⟩
  · have hne : m' ≠ m := fun h => hnc (h ▸ hm)
    simp [symSingle, hne]
  · have hne : m' ≠ m := fun h => hnm (h ▸ List.Mem.head _)
    simp [symSingle, hne]

private theorem isValidSym_one (deg : Nat → Nat) : IsValidSym deg symOne :=
  isValidSym_single (isCanonMon_empty deg) 1

private theorem isValidSym_gen (deg : Nat → Nat) (i : Nat) : IsValidSym deg (symGen deg i) :=
  isValidSym_single (isCanonMon_gen deg i) 1

private theorem isValidSym_add {deg : Nat → Nat} {x y : SymGr}
    (hx : IsValidSym deg x) (hy : IsValidSym deg y) : IsValidSym deg (symAdd x y) := by
  rcases hx with ⟨hcx, sx, hsx⟩
  rcases hy with ⟨hcy, sy, hsy⟩
  refine ⟨fun m hnc => by simp [symAdd, hcx m hnc, hcy m hnc], sx ++ sy, fun m hnm => ?_⟩
  rw [List.mem_append, not_or] at hnm
  simp [symAdd, hsx m hnm.1, hsy m hnm.2]

private theorem isValidSym_smul {deg : Nat → Nat} (c : ℚ) {x : SymGr}
    (hx : IsValidSym deg x) : IsValidSym deg (symSmul c x) := by
  rcases hx with ⟨hcx, sx, hsx⟩
  refine ⟨fun m hnc => by simp [symSmul, hcx m hnc], sx, fun m hnm => by simp [symSmul, hsx m hnm]⟩

private theorem isValidSym_sum {α : Type} {deg : Nat → Nat} (l : List α) (f : α → SymGr)
    (hf : ∀ a ∈ l, IsValidSym deg (f a)) : IsValidSym deg (symSum l f) := by
  induction l with
  | nil =>
    refine ⟨fun _ _ => rfl, [], fun _ _ => rfl⟩
  | cons a as ih =>
    have h1 := hf a (List.Mem.head _)
    have h2 := ih (fun b hb => hf b (List.Mem.tail _ hb))
    have hEq : symSum (a :: as) f = symAdd (f a) (symSum as f) := by
      funext m; exact sumQ_cons a as (fun z => f z m)
    rw [hEq]; exact isValidSym_add h1 h2

private theorem symMul_add_left (deg : Nat → Nat) (x₁ x₂ y : SymGr) :
    symMul deg (symAdd x₁ x₂) y = symAdd (symMul deg x₁ y) (symMul deg x₂ y) := by
  funext m
  unfold symMul symAdd
  by_cases hc : isCanonMonB deg m = true
  · simp only [hc, ↓reduceIte]
    rw [← sumQ_add]
    apply sumQ_congr; intro ⟨el, er⟩ _
    rw [← sumQ_add]
    apply sumQ_congr; intro ⟨ol, or_, wo⟩ _
    rw [Rat.mul_add, Rat.add_mul]
  · simp [hc]

private theorem symMul_add_right (deg : Nat → Nat) (x y₁ y₂ : SymGr) :
    symMul deg x (symAdd y₁ y₂) = symAdd (symMul deg x y₁) (symMul deg x y₂) := by
  funext m
  unfold symMul symAdd
  by_cases hc : isCanonMonB deg m = true
  · simp only [hc, ↓reduceIte]
    rw [← sumQ_add]
    apply sumQ_congr; intro ⟨el, er⟩ _
    rw [← sumQ_add]
    apply sumQ_congr; intro ⟨ol, or_, wo⟩ _
    rw [Rat.mul_add]
  · simp [hc]

private theorem symMul_smul_left (deg : Nat → Nat) (c : ℚ) (x y : SymGr) :
    symMul deg (symSmul c x) y = symSmul c (symMul deg x y) := by
  funext m
  unfold symMul symSmul
  by_cases hc : isCanonMonB deg m = true
  · simp only [hc, ↓reduceIte]
    rw [← sumQ_mul_left]
    apply sumQ_congr; intro ⟨el, er⟩ _
    rw [← sumQ_mul_left]
    apply sumQ_congr; intro ⟨ol, or_, wo⟩ _
    calc wo * (c * x ⟨el, ol⟩) * y ⟨er, or_⟩
        = (wo * c * x ⟨el, ol⟩) * y ⟨er, or_⟩ := by rw [← Rat.mul_assoc wo c]
      _ = (c * wo * x ⟨el, ol⟩) * y ⟨er, or_⟩ := by rw [Rat.mul_comm wo c]
      _ = c * (wo * x ⟨el, ol⟩ * y ⟨er, or_⟩) := by rw [Rat.mul_assoc c wo, Rat.mul_assoc c]
  · simp [hc]

private theorem symMul_smul_right (deg : Nat → Nat) (c : ℚ) (x y : SymGr) :
    symMul deg x (symSmul c y) = symSmul c (symMul deg x y) := by
  funext m
  unfold symMul symSmul
  by_cases hc : isCanonMonB deg m = true
  · simp only [hc, ↓reduceIte]
    rw [← sumQ_mul_left]
    apply sumQ_congr; intro ⟨el, er⟩ _
    rw [← sumQ_mul_left]
    apply sumQ_congr; intro ⟨ol, or_, wo⟩ _
    calc wo * x ⟨el, ol⟩ * (c * y ⟨er, or_⟩)
        = (wo * x ⟨el, ol⟩ * c) * y ⟨er, or_⟩ := (Rat.mul_assoc _ _ _).symm
      _ = (c * (wo * x ⟨el, ol⟩)) * y ⟨er, or_⟩ := by rw [Rat.mul_comm (wo * x ⟨el, ol⟩) c]
      _ = c * (wo * x ⟨el, ol⟩ * y ⟨er, or_⟩) := Rat.mul_assoc _ _ _
  · simp [hc]

private theorem symMul_zero_left (deg : Nat → Nat) (y : SymGr) :
    symMul deg (fun _ => 0) y = fun _ => 0 := by
  funext m; unfold symMul
  split
  · apply sumQ_eq_zero; intro ⟨el, er⟩ _
    apply sumQ_eq_zero; intro ⟨ol, or_, wo⟩ _
    simp
  · rfl

private theorem symMul_zero_right (deg : Nat → Nat) (x : SymGr) :
    symMul deg x (fun _ => 0) = fun _ => 0 := by
  funext m; unfold symMul
  split
  · apply sumQ_eq_zero; intro ⟨el, er⟩ _
    apply sumQ_eq_zero; intro ⟨ol, or_, wo⟩ _
    simp
  · rfl

private theorem symMul_sum_left {α : Type} (deg : Nat → Nat) (l : List α) (f : α → SymGr) (y : SymGr) :
    symMul deg (symSum l f) y = symSum l (fun a => symMul deg (f a) y) := by
  induction l with
  | nil => exact symMul_zero_left deg y
  | cons a as ih =>
    have h1 : symSum (a :: as) f = symAdd (f a) (symSum as f) := by
      funext m; exact sumQ_cons a as (fun z => f z m)
    have h2 : symSum (a :: as) (fun z => symMul deg (f z) y) =
        symAdd (symMul deg (f a) y) (symSum as (fun z => symMul deg (f z) y)) := by
      funext m; exact sumQ_cons a as (fun z => symMul deg (f z) y m)
    rw [h1, h2, symMul_add_left, ih]

private theorem symMul_sum_right {α : Type} (deg : Nat → Nat) (x : SymGr) (l : List α) (f : α → SymGr) :
    symMul deg x (symSum l f) = symSum l (fun a => symMul deg x (f a)) := by
  induction l with
  | nil => exact symMul_zero_right deg x
  | cons a as ih =>
    have h1 : symSum (a :: as) f = symAdd (f a) (symSum as f) := by
      funext m; exact sumQ_cons a as (fun z => f z m)
    have h2 : symSum (a :: as) (fun z => symMul deg x (f z)) =
        symAdd (symMul deg x (f a)) (symSum as (fun z => symMul deg x (f z))) := by
      funext m; exact sumQ_cons a as (fun z => symMul deg x (f z) m)
    rw [h1, h2, symMul_add_right, ih]

private theorem symMul_single {deg : Nat → Nat} {m₁ m₂ : RawMon}
    (hm₁ : IsCanonMon deg m₁) (hm₂ : IsCanonMon deg m₂) :
    symMul deg (symSingle m₁ 1) (symSingle m₂ 1) =
      match mergeOdd m₁.odd m₂.odd with
      | none => fun _ => 0
      | some os => symSingle ⟨mergeEven m₁.even m₂.even, os⟩ (signQ (invCount m₁.odd m₂.odd)) := by
  rcases (isCanonMon_iff_pair deg m₁).mp hm₁ with ⟨he₁, ho₁⟩
  rcases (isCanonMon_iff_pair deg m₂).mp hm₂ with ⟨he₂, ho₂⟩
  funext m
  unfold symMul
  by_cases hcm : isCanonMonB deg m = true
  · rw [if_pos hcm]
    rcases (isCanonMon_iff_pair deg m).mp hcm with ⟨hem, hom⟩
    cases hmo : mergeOdd m₁.odd m₂.odd with
    | none =>
      apply sumQ_eq_zero; intro ⟨el, er⟩ _
      apply sumQ_eq_zero; intro ⟨ol, or_, wo⟩ hso
      rcases splitOdd_mem_spec hom hso with ⟨_, _, hmerge, _, _, _⟩
      by_cases h1 : (⟨el, ol⟩ : RawMon) = m₁
      · by_cases h2 : (⟨er, or_⟩ : RawMon) = m₂
        · have hol : ol = m₁.odd := congrArg RawMon.odd h1
          have hor : or_ = m₂.odd := congrArg RawMon.odd h2
          rw [hol, hor, hmo] at hmerge; cases hmerge
        · simp [symSingle, h2]
      · simp [symSingle, h1]
    | some os =>
      by_cases hEq : m = ⟨mergeEven m₁.even m₂.even, os⟩
      · subst hEq
        simp only [symSingle, ↓reduceIte]
        have hmem_e : (m₁.even, m₂.even) ∈ splitEvenRaw (mergeEven m₁.even m₂.even) :=
          splitEvenRaw_complete he₁ he₂ rfl
        have hmem_o : (m₁.odd, m₂.odd, signQ (invCount m₁.odd m₂.odd)) ∈ splitOdd os :=
          splitOdd_complete ho₁ ho₂ hmo
        rw [sumQ_eq_single_of_nodup (splitEvenRaw_nodup hem) hmem_e]
        · rw [sumQ_eq_single_of_nodup (splitOdd_nodup hom) hmem_o]
          · simp
          · intro ⟨ol, or_, wo⟩ hso hne
            rcases splitOdd_mem_spec hom hso with ⟨_, _, _, hwo, _, _⟩
            by_cases h1 : (⟨m₁.even, ol⟩ : RawMon) = m₁
            · by_cases h2 : (⟨m₂.even, or_⟩ : RawMon) = m₂
              · have hol : ol = m₁.odd := congrArg RawMon.odd h1
                have hor : or_ = m₂.odd := congrArg RawMon.odd h2
                subst hol; subst hor; rw [hwo] at hne; exact absurd rfl hne
              · simp [h2]
            · simp [h1]
        · intro ⟨el, er⟩ _ hne
          apply sumQ_eq_zero; intro ⟨ol, or_, wo⟩ _
          by_cases h1 : (⟨el, ol⟩ : RawMon) = m₁
          · by_cases h2 : (⟨er, or_⟩ : RawMon) = m₂
            · have hel : el = m₁.even := congrArg RawMon.even h1
              have her : er = m₂.even := congrArg RawMon.even h2
              exact absurd (Prod.ext hel her) hne
            · simp [h2]
          · simp [h1]
      · simp only [symSingle, hEq, ↓reduceIte]
        apply sumQ_eq_zero; intro ⟨el, er⟩ hse
        rcases splitEvenRaw_mem_spec hem hse with ⟨_, _, hme, _, _⟩
        apply sumQ_eq_zero; intro ⟨ol, or_, wo⟩ hso
        rcases splitOdd_mem_spec hom hso with ⟨_, _, hmo', _, _, _⟩
        by_cases h1 : (⟨el, ol⟩ : RawMon) = m₁
        · by_cases h2 : (⟨er, or_⟩ : RawMon) = m₂
          · have hel : el = m₁.even := congrArg RawMon.even h1
            have her : er = m₂.even := congrArg RawMon.even h2
            have hol : ol = m₁.odd := congrArg RawMon.odd h1
            have hor : or_ = m₂.odd := congrArg RawMon.odd h2
            rw [hel, her] at hme
            rw [hol, hor, hmo, Option.some.injEq] at hmo'
            cases m; exact absurd (by simp [hme, hmo']) hEq
          · simp [h2]
        · simp [h1]
  · rw [if_neg hcm]
    cases hmo : mergeOdd m₁.odd m₂.odd with
    | none => rfl
    | some os =>
      have hcos : IsCanonMon deg ⟨mergeEven m₁.even m₂.even, os⟩ := by
        rw [isCanonMon_iff_pair]
        exact ⟨isCanonEvenB_mergeEven deg m₁.even m₂.even he₁ he₂,
               (mergeOdd_some_spec ho₁ ho₂ hmo).1⟩
      have hne : m ≠ ⟨mergeEven m₁.even m₂.even, os⟩ := fun h => hcm (h ▸ hcos)
      simp [symSingle, hne]

private theorem isValidSym_mul {deg : Nat → Nat} {x y : SymGr}
    (hx : IsValidSym deg x) (hy : IsValidSym deg y) : IsValidSym deg (symMul deg x y) := by
  rcases valid_canon_supp hx with ⟨sx, _, hcx, hxEq⟩
  rcases valid_canon_supp hy with ⟨sy, _, hcy, hyEq⟩
  rw [hxEq, hyEq, symMul_sum_left]
  apply isValidSym_sum
  intro m₁ hm₁
  rw [symMul_smul_left]
  apply isValidSym_smul
  rw [symMul_sum_right]
  apply isValidSym_sum
  intro m₂ hm₂
  rw [symMul_smul_right]
  apply isValidSym_smul
  rw [symMul_single (hcx m₁ hm₁) (hcy m₂ hm₂)]
  cases hmo : mergeOdd m₁.odd m₂.odd with
  | none => exact ⟨fun _ _ => rfl, [], fun _ _ => rfl⟩
  | some os =>
    rcases (isCanonMon_iff_pair deg m₁).mp (hcx m₁ hm₁) with ⟨he₁, ho₁⟩
    rcases (isCanonMon_iff_pair deg m₂).mp (hcy m₂ hm₂) with ⟨he₂, ho₂⟩
    apply isValidSym_single
    rw [isCanonMon_iff_pair]
    exact ⟨isCanonEvenB_mergeEven deg m₁.even m₂.even he₁ he₂,
           (mergeOdd_some_spec ho₁ ho₂ hmo).1⟩

/-! #### Axiom 1: Associativity of `symMul` -/

private theorem symSingle_eq_smul (m : RawMon) (c : ℚ) :
    symSingle m c = symSmul c (symSingle m 1) := by
  funext m'; unfold symSingle symSmul
  by_cases h : m' = m <;> simp [h]

private theorem symMul_assoc_single {deg : Nat → Nat} {m₁ m₂ m₃ : RawMon}
    (h1 : IsCanonMon deg m₁) (h2 : IsCanonMon deg m₂) (h3 : IsCanonMon deg m₃) :
    symMul deg (symMul deg (symSingle m₁ 1) (symSingle m₂ 1)) (symSingle m₃ 1) =
    symMul deg (symSingle m₁ 1) (symMul deg (symSingle m₂ 1) (symSingle m₃ 1)) := by
  rcases (isCanonMon_iff_pair deg m₁).mp h1 with ⟨he₁, ho₁⟩
  rcases (isCanonMon_iff_pair deg m₂).mp h2 with ⟨he₂, ho₂⟩
  rcases (isCanonMon_iff_pair deg m₃).mp h3 with ⟨he₃, ho₃⟩
  rw [symMul_single h1 h2, symMul_single h2 h3]
  have hass := mergeOdd_assoc ho₁ ho₂ ho₃
  cases h12 : mergeOdd m₁.odd m₂.odd with
  | none =>
    rw [h12] at hass; dsimp only at hass ⊢
    rw [symMul_zero_left]
    cases h23 : mergeOdd m₂.odd m₃.odd with
    | none => dsimp only; rw [symMul_zero_right]
    | some o23 =>
      rw [h23] at hass; dsimp only at hass ⊢
      have hc23 : IsCanonMon deg ⟨mergeEven m₂.even m₃.even, o23⟩ :=
        (isCanonMon_iff_pair deg _).mpr ⟨isCanonEvenB_mergeEven deg _ _ he₂ he₃,
          (mergeOdd_some_spec ho₂ ho₃ h23).1⟩
      rw [symSingle_eq_smul ⟨mergeEven m₂.even m₃.even, o23⟩, symMul_smul_right, symMul_single h1 hc23, ← hass]
      funext m; simp [symSmul]
  | some o12 =>
    rw [h12] at hass; dsimp only at hass ⊢
    have hc12 : IsCanonMon deg ⟨mergeEven m₁.even m₂.even, o12⟩ :=
      (isCanonMon_iff_pair deg _).mpr ⟨isCanonEvenB_mergeEven deg _ _ he₁ he₂,
        (mergeOdd_some_spec ho₁ ho₂ h12).1⟩
    rw [symSingle_eq_smul, symMul_smul_left, symMul_single hc12 h3]
    cases h23 : mergeOdd m₂.odd m₃.odd with
    | none =>
      rw [h23] at hass; dsimp only at hass ⊢
      rw [hass, symMul_zero_right]
      funext m; simp [symSmul]
    | some o23 =>
      rw [h23] at hass; dsimp only at hass ⊢
      have hc23 : IsCanonMon deg ⟨mergeEven m₂.even m₃.even, o23⟩ :=
        (isCanonMon_iff_pair deg _).mpr ⟨isCanonEvenB_mergeEven deg _ _ he₂ he₃,
          (mergeOdd_some_spec ho₂ ho₃ h23).1⟩
      rw [symSingle_eq_smul ⟨mergeEven m₂.even m₃.even, o23⟩, symMul_smul_right, symMul_single h1 hc23]
      cases h123 : mergeOdd o12 m₃.odd with
      | none =>
        rw [h123] at hass; rw [← hass]; dsimp only
        funext m; simp [symSmul]
      | some o123 =>
        rw [h123] at hass; rw [← hass]; dsimp only
        funext m
        unfold symSmul symSingle
        rw [mergeEven_assoc he₁ he₂ he₃]
        by_cases hEq : m = ⟨mergeEven m₁.even (mergeEven m₂.even m₃.even), o123⟩
        · simp only [hEq, ↓reduceIte]
          rw [← signQ_add, ← signQ_add,
              invCount_mergeOdd_left m₃.odd ho₁ ho₂ h12,
              invCount_mergeOdd_right m₁.odd ho₂ ho₃ h23]
          have hadd : invCount m₁.odd m₂.odd + (invCount m₁.odd m₃.odd + invCount m₂.odd m₃.odd) =
              invCount m₂.odd m₃.odd + (invCount m₁.odd m₂.odd + invCount m₁.odd m₃.odd) := by omega
          rw [hadd]
        · simp [hEq]

private theorem symMul_assoc_valid (deg : Nat → Nat) (x y z : SymGr)
    (hx : IsValidSym deg x) (hy : IsValidSym deg y) (hz : IsValidSym deg z) :
    symMul deg (symMul deg x y) z = symMul deg x (symMul deg y z) := by
  rcases valid_canon_supp hx with ⟨sx, _, hcx, hxEq⟩
  rcases valid_canon_supp hy with ⟨sy, _, hcy, hyEq⟩
  rcases valid_canon_supp hz with ⟨sz, _, hcz, hzEq⟩
  rw [hxEq, hyEq, hzEq]
  rw [symMul_sum_left, symMul_sum_left, symMul_sum_left]
  funext m
  apply sumQ_congr; intro m₁ hm₁
  dsimp only
  rw [symMul_smul_left, symMul_smul_left, symMul_smul_left]
  change (x m₁) * _ = (x m₁) * _
  congr 1
  conv_lhs => rw [symMul_sum_right deg (symSingle m₁ 1) sy]
  rw [symMul_sum_left, symMul_sum_left, symMul_sum_right]
  apply sumQ_congr; intro m₂ hm₂
  dsimp only
  rw [symMul_smul_right, symMul_smul_left, symMul_smul_left, symMul_smul_right]
  change (y m₂) * _ = (y m₂) * _
  congr 1
  rw [symMul_sum_right, symMul_sum_right, symMul_sum_right]
  apply sumQ_congr; intro m₃ hm₃
  dsimp only
  rw [symMul_smul_right, symMul_smul_right, symMul_smul_right]
  change (z m₃) * _ = (z m₃) * _
  congr 1
  exact congrFun (symMul_assoc_single (hcx m₁ hm₁) (hcy m₂ hm₂) (hcz m₃ hm₃)) m

/-! #### Axiom 2: Left & Right Unit `symOne` -/

private theorem symMul_one_left (deg : Nat → Nat) (x : SymGr) (hx : IsValidSym deg x) :
    symMul deg symOne x = x := by
  funext m
  unfold symMul
  by_cases hcm : isCanonMonB deg m = true
  · rw [if_pos hcm]
    rcases (isCanonMon_iff_pair deg m).mp hcm with ⟨hem, hom⟩
    have hme : ([], m.even) ∈ splitEvenRaw m.even :=
      splitEvenRaw_complete rfl hem (mergeEven_nil_left m.even)
    have hmo : ([], m.odd, signQ (invCount [] m.odd)) ∈ splitOdd m.odd :=
      splitOdd_complete rfl hom (mergeOdd_nil_left m.odd)
    rw [sumQ_eq_single_of_nodup (splitEvenRaw_nodup hem) hme]
    · dsimp only
      rw [sumQ_eq_single_of_nodup (splitOdd_nodup hom) hmo]
      · simp [symOne, symSingle, emptyMon, invCount_nil_left, signQ]
      · intro ⟨ol, or_, wo⟩ hso hne
        rcases splitOdd_mem_spec hom hso with ⟨_, _, hmerge, hwo, _, _⟩
        by_cases h1 : (⟨[], ol⟩ : RawMon) = emptyMon
        · have hol : ol = [] := congrArg RawMon.odd h1
          subst hol
          rw [mergeOdd_nil_left, Option.some.injEq] at hmerge; subst hmerge
          rw [hwo] at hne; exact absurd rfl hne
        · simp [symOne, symSingle, h1]
    · intro ⟨el, er⟩ hse hne
      rcases splitEvenRaw_mem_spec hem hse with ⟨_, _, hmerge, _, _⟩
      apply sumQ_eq_zero; intro ⟨ol, or_, wo⟩ _
      by_cases h1 : (⟨el, ol⟩ : RawMon) = emptyMon
      · have hel : el = [] := congrArg RawMon.even h1
        subst hel
        rw [mergeEven_nil_left] at hmerge; subst hmerge
        exact absurd rfl hne
      · simp [symOne, symSingle, h1]
  · rw [if_neg hcm]
    exact (hx.1 m hcm).symm

private theorem symMul_one_right (deg : Nat → Nat) (x : SymGr) (hx : IsValidSym deg x) :
    symMul deg x symOne = x := by
  funext m
  unfold symMul
  by_cases hcm : isCanonMonB deg m = true
  · rw [if_pos hcm]
    rcases (isCanonMon_iff_pair deg m).mp hcm with ⟨hem, hom⟩
    have hme : (m.even, []) ∈ splitEvenRaw m.even :=
      splitEvenRaw_complete hem rfl (mergeEven_nil_right m.even)
    have hmo : (m.odd, [], signQ (invCount m.odd [])) ∈ splitOdd m.odd :=
      splitOdd_complete hom rfl (mergeOdd_nil_right m.odd)
    rw [sumQ_eq_single_of_nodup (splitEvenRaw_nodup hem) hme]
    · dsimp only
      rw [sumQ_eq_single_of_nodup (splitOdd_nodup hom) hmo]
      · simp [symOne, symSingle, emptyMon, invCount_nil_right, signQ]
      · intro ⟨ol, or_, wo⟩ hso hne
        rcases splitOdd_mem_spec hom hso with ⟨_, _, hmerge, hwo, _, _⟩
        by_cases h2 : (⟨[], or_⟩ : RawMon) = emptyMon
        · have hor : or_ = [] := congrArg RawMon.odd h2
          subst hor
          rw [mergeOdd_nil_right, Option.some.injEq] at hmerge; subst hmerge
          rw [hwo] at hne; exact absurd rfl hne
        · simp [symOne, symSingle, h2]
    · intro ⟨el, er⟩ hse hne
      rcases splitEvenRaw_mem_spec hem hse with ⟨_, _, hmerge, _, _⟩
      apply sumQ_eq_zero; intro ⟨ol, or_, wo⟩ _
      by_cases h2 : (⟨er, or_⟩ : RawMon) = emptyMon
      · have her : er = [] := congrArg RawMon.even h2
        subst her
        rw [mergeEven_nil_right] at hmerge; subst hmerge
        exact absurd rfl hne
      · simp [symOne, symSingle, h2]
  · rw [if_neg hcm]
    exact (hx.1 m hcm).symm

/-! #### Axiom 3: Graded Commutativity on Basis Monomials -/

private theorem symMul_comm_single (deg : Nat → Nat) (m₁ m₂ : RawMon)
    (hm₁ : IsCanonMon deg m₁) (hm₂ : IsCanonMon deg m₂) :
    symMul deg (symSingle m₁ 1) (symSingle m₂ 1) =
      symSmul (signQ (monDeg deg m₁ * monDeg deg m₂))
        (symMul deg (symSingle m₂ 1) (symSingle m₁ 1)) := by
  rcases (isCanonMon_iff_pair deg m₁).mp hm₁ with ⟨he₁, ho₁⟩
  rcases (isCanonMon_iff_pair deg m₂).mp hm₂ with ⟨he₂, ho₂⟩
  rw [symMul_single hm₁ hm₂, symMul_single hm₂ hm₁, mergeOdd_comm ho₂ ho₁]
  cases hmo : mergeOdd m₁.odd m₂.odd with
  | none => funext m; simp [symSmul]
  | some os =>
    rcases mergeOdd_some_spec ho₁ ho₂ hmo with ⟨_, hdisj, _⟩
    have hinv := invCount_comm_disjoint m₁.odd m₂.odd hdisj
    have hd1 := monDeg_mod_two hm₁
    have hd2 := monDeg_mod_two hm₂
    have hmod : (monDeg deg m₁ * monDeg deg m₂) % 2 = (m₁.odd.length * m₂.odd.length) % 2 := by
      rw [Nat.mul_mod, hd1, hd2, ← Nat.mul_mod]
    have hsign : signQ (invCount m₁.odd m₂.odd) =
        signQ (monDeg deg m₁ * monDeg deg m₂) * signQ (invCount m₂.odd m₁.odd) := by
      have h1 : signQ (invCount m₁.odd m₂.odd + invCount m₂.odd m₁.odd) =
          signQ (monDeg deg m₁ * monDeg deg m₂) := by
        rw [hinv]; unfold signQ; rw [hmod]
      rw [signQ_add] at h1
      calc signQ (invCount m₁.odd m₂.odd)
          = signQ (invCount m₁.odd m₂.odd) * (signQ (invCount m₂.odd m₁.odd) * signQ (invCount m₂.odd m₁.odd)) := by
            rw [signQ_mul_self, Rat.mul_one]
        _ = (signQ (invCount m₁.odd m₂.odd) * signQ (invCount m₂.odd m₁.odd)) * signQ (invCount m₂.odd m₁.odd) :=
            (Rat.mul_assoc _ _ _).symm
        _ = signQ (monDeg deg m₁ * monDeg deg m₂) * signQ (invCount m₂.odd m₁.odd) := by rw [h1]
    dsimp only
    funext m
    unfold symSmul symSingle
    rw [mergeEven_comm he₁ he₂]
    split
    · exact hsign
    · simp

/-! #### Axiom 4: Coassociativity `symComulLeft = symComulRight` -/

private theorem symComul_coassoc (deg : Nat → Nat) (x : SymGr) :
    symComulLeft deg x = symComulRight deg x := by
  funext ⟨⟨m₁, m₂⟩, m₃⟩
  unfold symComulLeft symComulRight
  by_cases h1 : isCanonMonB deg m₁ = true
  · by_cases h2 : isCanonMonB deg m₂ = true
    · by_cases h3 : isCanonMonB deg m₃ = true
      · simp only [h1, h2, h3, Bool.and_self, ↓reduceIte]
        rcases (isCanonMon_iff_pair deg m₁).mp h1 with ⟨he₁, ho₁⟩
        rcases (isCanonMon_iff_pair deg m₂).mp h2 with ⟨he₂, ho₂⟩
        rcases (isCanonMon_iff_pair deg m₃).mp h3 with ⟨he₃, ho₃⟩
        have hass := mergeOdd_assoc ho₁ ho₂ ho₃
        cases h12 : mergeOdd m₁.odd m₂.odd with
        | none =>
          rw [h12] at hass; dsimp only at hass ⊢
          cases h23 : mergeOdd m₂.odd m₃.odd with
          | none => rfl
          | some o23 =>
            rw [h23] at hass; dsimp only at hass ⊢
            have hc23 : isCanonMonB deg ⟨mergeEven m₂.even m₃.even, o23⟩ = true :=
              (isCanonMon_iff_pair deg _).mpr ⟨isCanonEvenB_mergeEven deg _ _ he₂ he₃,
                (mergeOdd_some_spec ho₂ ho₃ h23).1⟩
            simp only [symComul, h1, hc23, Bool.and_self, ↓reduceIte, ← hass, Rat.mul_zero]
        | some o12 =>
          rw [h12] at hass; dsimp only at hass ⊢
          have hc12 : isCanonMonB deg ⟨mergeEven m₁.even m₂.even, o12⟩ = true :=
            (isCanonMon_iff_pair deg _).mpr ⟨isCanonEvenB_mergeEven deg _ _ he₁ he₂,
              (mergeOdd_some_spec ho₁ ho₂ h12).1⟩
          simp only [symComul, hc12, h3, Bool.and_self, ↓reduceIte]
          cases h23 : mergeOdd m₂.odd m₃.odd with
          | none =>
            rw [h23] at hass; dsimp only at hass ⊢
            rw [hass, Rat.mul_zero]
          | some o23 =>
            rw [h23] at hass; dsimp only at hass ⊢
            have hc23 : isCanonMonB deg ⟨mergeEven m₂.even m₃.even, o23⟩ = true :=
              (isCanonMon_iff_pair deg _).mpr ⟨isCanonEvenB_mergeEven deg _ _ he₂ he₃,
                (mergeOdd_some_spec ho₂ ho₃ h23).1⟩
            simp only [h1, hc23, Bool.and_self, ↓reduceIte]
            cases h123 : mergeOdd o12 m₃.odd with
            | none => rw [h123] at hass; rw [← hass, Rat.mul_zero, Rat.mul_zero]
            | some o123 =>
              rw [h123] at hass; rw [← hass]
              rw [mergeEven_assoc he₁ he₂ he₃]
              have hbin : (binomEven m₁.even m₂.even : ℚ) * (binomEven (mergeEven m₁.even m₂.even) m₃.even : ℚ) =
                  (binomEven m₂.even m₃.even : ℚ) * (binomEven m₁.even (mergeEven m₂.even m₃.even) : ℚ) := by
                rw [← natCast_mul_q, ← natCast_mul_q, binomEven_assoc he₁ he₂ he₃]
              have hinv : signQ (invCount m₁.odd m₂.odd) * signQ (invCount o12 m₃.odd) =
                  signQ (invCount m₂.odd m₃.odd) * signQ (invCount m₁.odd o23) := by
                rw [← signQ_add, ← signQ_add,
                    invCount_mergeOdd_left m₃.odd ho₁ ho₂ h12,
                    invCount_mergeOdd_right m₁.odd ho₂ ho₃ h23]
                have hadd : invCount m₁.odd m₂.odd + (invCount m₁.odd m₃.odd + invCount m₂.odd m₃.odd) =
                    invCount m₂.odd m₃.odd + (invCount m₁.odd m₂.odd + invCount m₁.odd m₃.odd) := by omega
                rw [hadd]
              have hrearr : ∀ a b c d e : ℚ, a * b * (c * d * e) = (a * c) * (b * d) * e := by
                intro a b c d e
                calc a * b * (c * d * e)
                    = a * (b * (c * (d * e))) := by rw [Rat.mul_assoc, Rat.mul_assoc c]
                  _ = a * ((b * c) * (d * e)) := by rw [← Rat.mul_assoc b c]
                  _ = a * ((c * b) * (d * e)) := by rw [Rat.mul_comm b c]
                  _ = (a * c) * (b * (d * e)) := by rw [Rat.mul_assoc c b, ← Rat.mul_assoc a c]
                  _ = (a * c) * (b * d) * e := by rw [← Rat.mul_assoc b d, ← Rat.mul_assoc (a * c)]
              rw [hrearr, hrearr, hbin, hinv]
      · simp [h1, h2, h3]
    · simp [h1, h2]
  · simp [h1]

/-! #### Axiom 5: Left & Right Counit -/

private theorem symComul_counit_left (deg : Nat → Nat) (x : SymGr) (hx : IsValidSym deg x) :
    (fun m => symComul deg x (emptyMon, m)) = x := by
  funext m
  unfold symComul
  have he : isCanonMonB deg emptyMon = true := rfl
  by_cases hcm : isCanonMonB deg m = true
  · rw [he, hcm, Bool.and_self, if_pos rfl]
    change (match mergeOdd [] m.odd with
      | none => 0
      | some os => (binomEven [] m.even : ℚ) * signQ (invCount [] m.odd) * x ⟨mergeEven [] m.even, os⟩) = x m
    rw [mergeOdd_nil_left, binomEven_nil_left, invCount_nil_left, mergeEven_nil_left]
    simp [signQ]
  · rw [he, Bool.true_and, if_neg hcm]
    exact (hx.1 m hcm).symm

private theorem symComul_counit_right (deg : Nat → Nat) (x : SymGr) (hx : IsValidSym deg x) :
    (fun m => symComul deg x (m, emptyMon)) = x := by
  funext m
  unfold symComul
  have he : isCanonMonB deg emptyMon = true := rfl
  by_cases hcm : isCanonMonB deg m = true
  · rw [he, hcm, Bool.and_self, if_pos rfl]
    change (match mergeOdd m.odd [] with
      | none => 0
      | some os => (binomEven m.even [] : ℚ) * signQ (invCount m.odd []) * x ⟨mergeEven m.even [], os⟩) = x m
    rw [mergeOdd_nil_right, binomEven_nil_right, invCount_nil_right, mergeEven_nil_right]
    simp [signQ]
  · rw [he, Bool.and_true, if_neg hcm]
    exact (hx.1 m hcm).symm

/-! #### Axioms 7, 8, 9: `symComul symOne`, `symCounit` Multiplicativity, `symCounit symOne` -/

private theorem symComul_one (deg : Nat → Nat) :
    symComul deg symOne = symTensor symOne symOne := by
  funext ⟨m₁, m₂⟩
  unfold symComul symTensor symOne symSingle
  by_cases h1 : m₁ = emptyMon
  · by_cases h2 : m₂ = emptyMon
    · subst h1; subst h2
      have he : isCanonMonB deg emptyMon = true := rfl
      rw [he, Bool.and_self, if_pos rfl]
      simp [emptyMon, mergeOdd, binomEven, invCount, signQ, mergeEven]
    · simp only [h1, h2, ↓reduceIte, Rat.mul_zero]
      split
      · cases hmo : mergeOdd emptyMon.odd m₂.odd with
        | none => rfl
        | some os =>
          dsimp only
          change mergeOdd [] m₂.odd = some os at hmo
          rw [mergeOdd_nil_left, Option.some.injEq] at hmo; subst hmo
          change (binomEven [] m₂.even : ℚ) * signQ (invCount [] m₂.odd) *
            (if (⟨mergeEven [] m₂.even, m₂.odd⟩ : RawMon) = emptyMon then 1 else 0) = 0
          rw [mergeEven_nil_left]
          have hne : (⟨m₂.even, m₂.odd⟩ : RawMon) ≠ emptyMon := h2
          simp [hne]
      · rfl
  · simp only [h1, ↓reduceIte, Rat.zero_mul]
    split
    · cases hmo : mergeOdd m₁.odd m₂.odd with
      | none => rfl
      | some os =>
        dsimp only
        have hne : (⟨mergeEven m₁.even m₂.even, os⟩ : RawMon) ≠ emptyMon := by
          intro hEq
          have he0 : mergeEven m₁.even m₂.even = [] := congrArg RawMon.even hEq
          have ho0 : os = [] := congrArg RawMon.odd hEq
          have h1e : m₁.even = [] := by
            cases hm1e : m₁.even with
            | nil => rfl
            | cons x l' =>
              cases hm2e : m₂.even with
              | nil => rw [hm1e, hm2e, mergeEven_nil_right] at he0; cases he0
              | cons y r' =>
                rcases x with ⟨ix, ex⟩; rcases y with ⟨iy, ey⟩
                rw [hm1e, hm2e] at he0; simp only [mergeEven] at he0
                split at he0
                · cases he0
                · split at he0 <;> cases he0
          have h1o : m₁.odd = [] := by
            cases hm1o : m₁.odd with
            | nil => rfl
            | cons a l' =>
              cases hm2o : m₂.odd with
              | nil =>
                rw [hm1o, hm2o, mergeOdd_nil_right, Option.some.injEq] at hmo
                rw [← hmo] at ho0; cases ho0
              | cons b r' =>
                rw [hm1o, hm2o] at hmo; simp only [mergeOdd] at hmo
                split at hmo
                · cases hm' : mergeOdd l' (b :: r') with
                  | none => rw [hm'] at hmo; cases hmo
                  | some ws => rw [hm'] at hmo; simp only [Option.map_some, Option.some.injEq] at hmo; rw [← hmo] at ho0; cases ho0
                · split at hmo
                  · cases hm' : mergeOdd (a :: l') r' with
                    | none => rw [hm'] at hmo; cases hmo
                    | some ws => rw [hm'] at hmo; simp only [Option.map_some, Option.some.injEq] at hmo; rw [← hmo] at ho0; cases ho0
                  · cases hmo
          cases m₁; dsimp only at h1e h1o; subst h1e; subst h1o; exact h1 rfl
        simp [hne]
    · rfl

private theorem symCounit_mul (deg : Nat → Nat) (x y : SymGr) :
    symCounit (symMul deg x y) = symCounit x * symCounit y := by
  unfold symCounit symMul
  have he : isCanonMonB deg emptyMon = true := rfl
  rw [if_pos he]
  simp [emptyMon, splitEvenRaw, splitOdd, sumQ]

/-! #### Axiom 10: Left & Right Antipode Axioms -/

private theorem rat_antipode_rearr (wo se so b xm : ℚ) :
    wo * (se * so * (b * wo * xm)) = (se * b) * (so * (wo * wo) * xm) := by
  rw [← Rat.mul_assoc (se * b)]
  calc wo * (se * so * (b * wo * xm))
      = wo * ((se * so * (b * wo)) * xm) := by rw [← Rat.mul_assoc (se * so)]
    _ = (wo * (se * so * (b * wo))) * xm := (Rat.mul_assoc _ _ _).symm
    _ = ((se * so * (b * wo)) * wo) * xm := by rw [Rat.mul_comm wo (se * so * (b * wo))]
    _ = ((se * so) * (b * (wo * wo))) * xm := by rw [Rat.mul_assoc (se * so), Rat.mul_assoc b]
    _ = (se * (so * (b * (wo * wo)))) * xm := by rw [Rat.mul_assoc se]
    _ = (se * (b * (so * (wo * wo)))) * xm := by
        rw [← Rat.mul_assoc so b, Rat.mul_comm so b, Rat.mul_assoc b]
    _ = (se * b) * (so * (wo * wo)) * xm := by rw [← Rat.mul_assoc se b]

private theorem symAntipode_left (deg : Nat → Nat) (x : SymGr) :
    symMulFromTensor deg (fun p => signQ (monWordLen p.1) * symComul deg x p) =
      symSmul (symCounit x) symOne := by
  funext m
  unfold symMulFromTensor symSmul symCounit symOne symSingle
  by_cases hcm : isCanonMonB deg m = true
  · rw [if_pos hcm]
    rcases (isCanonMon_iff_pair deg m).mp hcm with ⟨hem, hom⟩
    have hfactor : sumQ (splitEvenRaw m.even) (fun p =>
        sumQ (splitOdd m.odd) (fun t =>
          t.2.2 * (signQ (monWordLen ⟨p.1, t.1⟩) * symComul deg x (⟨p.1, t.1⟩, ⟨p.2, t.2.1⟩)))) =
        (sumQ (splitEvenRaw m.even) (fun p =>
          signQ (p.1.foldr (fun q acc => q.2 + acc) 0) * (binomEven p.1 p.2 : ℚ))) *
        (sumQ (splitOdd m.odd) (fun t => signQ t.1.length * (t.2.2 * t.2.2))) * x m := by
      rw [← sumQ_mul_right, ← sumQ_mul_right]
      apply sumQ_congr; intro ⟨el, er⟩ hse
      rcases splitEvenRaw_mem_spec hem hse with ⟨hel, her, hme, _, _⟩
      dsimp only
      rw [Rat.mul_assoc (_ * _), ← sumQ_mul_right, ← sumQ_mul_left]
      apply sumQ_congr; intro ⟨ol, or_, wo⟩ hso
      rcases splitOdd_mem_spec hom hso with ⟨hol, hor, hmo, hwo, _, _⟩
      have hc1 : isCanonMonB deg ⟨el, ol⟩ = true := (isCanonMon_iff_pair deg _).mpr ⟨hel, hol⟩
      have hc2 : isCanonMonB deg ⟨er, or_⟩ = true := (isCanonMon_iff_pair deg _).mpr ⟨her, hor⟩
      dsimp only
      simp only [symComul, hc1, hc2, Bool.and_self, ↓reduceIte, hmo, hme, monWordLen, signQ_add, ← hwo]
      have hm_eq : (⟨m.even, m.odd⟩ : RawMon) = m := by cases m; rfl
      rw [hm_eq]
      exact rat_antipode_rearr wo _ _ _ (x m)
    change (sumQ (splitEvenRaw m.even) fun p =>
      sumQ (splitOdd m.odd) fun t =>
        t.2.2 * (signQ (monWordLen ⟨p.1, t.1⟩) * symComul deg x (⟨p.1, t.1⟩, ⟨p.2, t.2.1⟩))) =
      x emptyMon * if m = emptyMon then 1 else 0
    rw [hfactor, sumQ_splitEvenRaw_antipode_left hem, sumQ_splitOdd_antipode_left]
    by_cases he0 : m.even = []
    · by_cases ho0 : m.odd = []
      · have hm0 : m = emptyMon := by cases m; dsimp only at he0 ho0; subst he0; subst ho0; rfl
        subst hm0; simp [emptyMon]
      · have hm0 : m ≠ emptyMon := fun h => ho0 (congrArg RawMon.odd h)
        simp [he0, ho0, hm0]
    · have hm0 : m ≠ emptyMon := fun h => he0 (congrArg RawMon.even h)
      simp [he0, hm0]
  · rw [if_neg hcm]
    have hne : m ≠ emptyMon := fun h => hcm (h ▸ isCanonMon_empty deg)
    simp [hne]

private theorem symAntipode_right (deg : Nat → Nat) (x : SymGr) :
    symMulFromTensor deg (fun p => signQ (monWordLen p.2) * symComul deg x p) =
      symSmul (symCounit x) symOne := by
  funext m
  unfold symMulFromTensor symSmul symCounit symOne symSingle
  by_cases hcm : isCanonMonB deg m = true
  · rw [if_pos hcm]
    rcases (isCanonMon_iff_pair deg m).mp hcm with ⟨hem, hom⟩
    have hfactor : sumQ (splitEvenRaw m.even) (fun p =>
        sumQ (splitOdd m.odd) (fun t =>
          t.2.2 * (signQ (monWordLen ⟨p.2, t.2.1⟩) * symComul deg x (⟨p.1, t.1⟩, ⟨p.2, t.2.1⟩)))) =
        (sumQ (splitEvenRaw m.even) (fun p =>
          signQ (p.2.foldr (fun q acc => q.2 + acc) 0) * (binomEven p.1 p.2 : ℚ))) *
        (sumQ (splitOdd m.odd) (fun t => signQ t.2.1.length * (t.2.2 * t.2.2))) * x m := by
      rw [← sumQ_mul_right, ← sumQ_mul_right]
      apply sumQ_congr; intro ⟨el, er⟩ hse
      rcases splitEvenRaw_mem_spec hem hse with ⟨hel, her, hme, _, _⟩
      dsimp only
      rw [Rat.mul_assoc (_ * _), ← sumQ_mul_right, ← sumQ_mul_left]
      apply sumQ_congr; intro ⟨ol, or_, wo⟩ hso
      rcases splitOdd_mem_spec hom hso with ⟨hol, hor, hmo, hwo, _, _⟩
      have hc1 : isCanonMonB deg ⟨el, ol⟩ = true := (isCanonMon_iff_pair deg _).mpr ⟨hel, hol⟩
      have hc2 : isCanonMonB deg ⟨er, or_⟩ = true := (isCanonMon_iff_pair deg _).mpr ⟨her, hor⟩
      dsimp only
      simp only [symComul, hc1, hc2, Bool.and_self, ↓reduceIte, hmo, hme, monWordLen, signQ_add, ← hwo]
      have hm_eq : (⟨m.even, m.odd⟩ : RawMon) = m := by cases m; rfl
      rw [hm_eq]
      exact rat_antipode_rearr wo _ _ _ (x m)
    change (sumQ (splitEvenRaw m.even) fun p =>
      sumQ (splitOdd m.odd) fun t =>
        t.2.2 * (signQ (monWordLen ⟨p.2, t.2.1⟩) * symComul deg x (⟨p.1, t.1⟩, ⟨p.2, t.2.1⟩))) =
      x emptyMon * if m = emptyMon then 1 else 0
    rw [hfactor, sumQ_splitEvenRaw_antipode_right hem, sumQ_splitOdd_antipode_right]
    by_cases he0 : m.even = []
    · by_cases ho0 : m.odd = []
      · have hm0 : m = emptyMon := by cases m; dsimp only at he0 ho0; subst he0; subst ho0; rfl
        subst hm0; simp [emptyMon]
      · have hm0 : m ≠ emptyMon := fun h => ho0 (congrArg RawMon.odd h)
        simp [he0, ho0, hm0]
    · have hm0 : m ≠ emptyMon := fun h => he0 (congrArg RawMon.even h)
      simp [he0, hm0]
  · rw [if_neg hcm]
    have hne : m ≠ emptyMon := fun h => hcm (h ▸ isCanonMon_empty deg)
    simp [hne]

/-! ### Section 3B: Graded Bialgebra Axiom (`Δ(x · y) = Δ(x) · Δ(y)`) -/

private def stripKey (i : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (k, e) :: rest => if k = i then rest else (k, e) :: rest

private theorem isCanonEvenB_stripKey {deg : Nat → Nat} (i : Nat) :
    ∀ {xs : List (Nat × Nat)}, isCanonEvenB deg xs = true →
      isCanonEvenB deg (stripKey i xs) = true
  | [], _ => rfl
  | (k, e) :: rest, hx => by
    rcases isCanonEvenB_cons.mp hx with ⟨_, _, hrest, _⟩
    simp only [stripKey]
    by_cases hki : k = i
    · rw [if_pos hki]; exact hrest
    · rw [if_neg hki]; exact hx

private theorem evenExp_stripKey {deg : Nat → Nat} (i : Nat) :
    ∀ {xs : List (Nat × Nat)}, isCanonEvenB deg xs = true → (∀ p ∈ xs, i ≤ p.1) →
      ∀ k, evenExp (stripKey i xs) k = if k = i then 0 else evenExp xs k
  | [], _, _, k => by simp [stripKey, evenExp]
  | (j, e) :: rest, hx, hle, k => by
    rcases isCanonEvenB_cons.mp hx with ⟨_, _, hrest, hlt⟩
    simp only [stripKey]
    by_cases hji : j = i
    · subst hji; rw [if_pos rfl]
      by_cases hkj : k = j
      · subst hkj; rw [if_pos rfl]
        exact evenExp_eq_zero_of_lt hrest hlt
      · rw [if_neg hkj]; simp [evenExp, Ne.symm hkj]
    · rw [if_neg hji]
      by_cases hki : k = i
      · subst hki; rw [if_pos rfl]
        apply evenExp_eq_zero_of_lt hx
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · have := hle (j, e) (List.Mem.head _); omega
        · have h1 := hle (j, e) (List.Mem.head _); have h2 := hlt p hp'; omega
      · rw [if_neg hki]

private theorem consIfPos_canon {deg : Nat → Nat} {i a : Nat} {xs : List (Nat × Nat)}
    (hdeg : deg i % 2 = 0) (hx : isCanonEvenB deg xs = true) (hlt : ∀ p ∈ xs, i < p.1) :
    isCanonEvenB deg (if a = 0 then xs else (i, a) :: xs) = true := by
  by_cases ha : a = 0
  · rw [if_pos ha]; exact hx
  · rw [if_neg ha]; exact isCanonEvenB_cons.mpr ⟨hdeg, by omega, hx, hlt⟩

private theorem evenExp_consIfPos {deg : Nat → Nat} {i a : Nat} {xs : List (Nat × Nat)}
    (hx : isCanonEvenB deg xs = true) (hlt : ∀ p ∈ xs, i < p.1) (k : Nat) :
    evenExp (if a = 0 then xs else (i, a) :: xs) k = if k = i then a else evenExp xs k := by
  by_cases ha : a = 0
  · subst ha; rw [if_pos rfl]
    by_cases hki : k = i
    · subst hki; rw [if_pos rfl]; exact evenExp_eq_zero_of_lt hx hlt
    · rw [if_neg hki]
  · rw [if_neg ha]
    by_cases hki : k = i
    · subst hki; simp [evenExp]
    · simp [evenExp, Ne.symm hki, hki]

private theorem mergeEven_consIfPos_eq_iff {deg : Nat → Nat} {i a b : Nat}
    {el er m : List (Nat × Nat)}
    (hdeg : deg i % 2 = 0)
    (hel : isCanonEvenB deg el = true) (her : isCanonEvenB deg er = true)
    (hm : isCanonEvenB deg m = true)
    (hltl : ∀ p ∈ el, i < p.1) (hltr : ∀ p ∈ er, i < p.1)
    (hlem : ∀ p ∈ m, i ≤ p.1) :
    mergeEven (if a = 0 then el else (i, a) :: el) (if b = 0 then er else (i, b) :: er) = m ↔
    a + b = evenExp m i ∧ mergeEven el er = stripKey i m := by
  have hcl := consIfPos_canon hdeg hel hltl (a := a)
  have hcr := consIfPos_canon hdeg her hltr (a := b)
  have hcm := isCanonEvenB_mergeEven deg _ _ hcl hcr
  have hcm' := isCanonEvenB_mergeEven deg el er hel her
  have hcs := isCanonEvenB_stripKey i hm
  constructor
  · intro hEq
    have hexp : ∀ k, evenExp (mergeEven (if a = 0 then el else (i, a) :: el)
        (if b = 0 then er else (i, b) :: er)) k = evenExp m k := fun k => congrArg (fun z => evenExp z k) hEq
    refine ⟨?_, canonEven_ext hcm' hcs fun k => ?_⟩
    · have := hexp i
      rw [evenExp_mergeEven hcl hcr, evenExp_consIfPos hel hltl, evenExp_consIfPos her hltr] at this
      simpa using this
    · rw [evenExp_mergeEven hel her, evenExp_stripKey i hm hlem]
      by_cases hki : k = i
      · subst hki; rw [if_pos rfl, evenExp_eq_zero_of_lt hel hltl, evenExp_eq_zero_of_lt her hltr]
      · rw [if_neg hki]
        have := hexp k
        rw [evenExp_mergeEven hcl hcr, evenExp_consIfPos hel hltl, evenExp_consIfPos her hltr,
            if_neg hki, if_neg hki] at this
        exact this
  · rintro ⟨hab, hrest⟩
    apply canonEven_ext hcm hm
    intro k
    rw [evenExp_mergeEven hcl hcr, evenExp_consIfPos hel hltl, evenExp_consIfPos her hltr]
    by_cases hki : k = i
    · subst hki; simpa using hab
    · rw [if_neg hki, if_neg hki, ← evenExp_mergeEven hel her, hrest, evenExp_stripKey i hm hlem, if_neg hki]

private theorem binomEven_consIfPos {i a b : Nat} {el er : List (Nat × Nat)}
    (hltl : ∀ p ∈ el, i < p.1) (hltr : ∀ p ∈ er, i < p.1) :
    binomEven (if a = 0 then el else (i, a) :: el) (if b = 0 then er else (i, b) :: er) =
    binom (a + b) a * binomEven el er := by
  by_cases ha : a = 0
  · subst ha; simp only [↓reduceIte, Nat.zero_add, binom, Nat.one_mul]
    by_cases hb : b = 0
    · simp [hb]
    · simp only [hb, ↓reduceIte]
      cases el with
      | nil => simp [binomEven]
      | cons x l' =>
        rcases x with ⟨ix, ex⟩
        have hix : i < ix := hltl (ix, ex) (List.Mem.head _)
        have hnx : ¬ ix < i := by omega
        simp [binomEven, hnx, hix]
  · by_cases hb : b = 0
    · subst hb; simp only [ha, ↓reduceIte, Nat.add_zero, binom_self, Nat.one_mul]
      cases er with
      | nil => rw [binomEven_nil_right, binomEven_nil_right]
      | cons y r' =>
        rcases y with ⟨iy, ey⟩
        have hiy : i < iy := hltr (iy, ey) (List.Mem.head _)
        simp [binomEven, hiy]
    · simp [ha, hb, binomEven]

private theorem vandermonde_inner_sum (e f m₁ m₂ : Nat) (hsum : e + f = m₁ + m₂) :
    sumQ (List.range (e + 1)) (fun a =>
      sumQ (List.range (f + 1)) (fun b =>
        if a + b = m₁ ∧ (e - a) + (f - b) = m₂ then
          (binom (a + b) a : ℚ) * (binom ((e - a) + (f - b)) (e - a) : ℚ)
        else 0)) =
    (binom (e + f) e : ℚ) := by
  have hcongr : sumQ (List.range (e + 1)) (fun a =>
      sumQ (List.range (f + 1)) (fun b =>
        if a + b = m₁ ∧ (e - a) + (f - b) = m₂ then
          (binom (a + b) a : ℚ) * (binom ((e - a) + (f - b)) (e - a) : ℚ)
        else 0)) =
      sumQ (List.range (e + 1)) (fun a =>
        sumQ (List.range (f + 1)) (fun b =>
          if a + b = m₁ then
            (binom (a + b) a : ℚ) * (binom ((e - a) + (f - b)) (e - a) : ℚ)
          else 0)) := by
    apply sumQ_congr; intro a ha; rw [List.mem_range] at ha
    apply sumQ_congr; intro b hb; rw [List.mem_range] at hb
    by_cases h1 : a + b = m₁
    · have h2 : (e - a) + (f - b) = m₂ := by omega
      simp [h1, h2]
    · simp [h1]
  rw [hcongr]
  exact vandermonde m₁ m₂ e f hsum

private def evenBialgSum (p q m₁ m₂ : List (Nat × Nat)) : ℚ :=
  sumQ (splitEvenRaw p) fun (el₁, el₂) =>
    sumQ (splitEvenRaw q) fun (er₁, er₂) =>
      if mergeEven el₁ er₁ = m₁ ∧ mergeEven el₂ er₂ = m₂ then
        (binomEven el₁ er₁ : ℚ) * (binomEven el₂ er₂ : ℚ)
      else 0

private theorem evenBialgSum_eq_aux {deg : Nat → Nat} :
    ∀ (n : Nat) (p q m₁ m₂ : List (Nat × Nat)),
      p.length + q.length = n →
      isCanonEvenB deg p = true → isCanonEvenB deg q = true →
      isCanonEvenB deg m₁ = true → isCanonEvenB deg m₂ = true →
      evenBialgSum p q m₁ m₂ =
        if mergeEven p q = mergeEven m₁ m₂ then (binomEven p q : ℚ) else 0
  | n, [], q, m₁, m₂, _, _, hq, hm₁, hm₂ => by
    unfold evenBialgSum
    rw [show splitEvenRaw [] = [([], [])] from rfl]
    simp only [sumQ_cons, sumQ_nil, Rat.add_zero, mergeEven_nil_left, binomEven_nil_left]
    by_cases hEq : q = mergeEven m₁ m₂
    · rw [if_pos hEq]
      have hmem : (m₁, m₂) ∈ splitEvenRaw q := splitEvenRaw_complete hm₁ hm₂ hEq.symm
      rw [sumQ_eq_single_of_nodup (splitEvenRaw_nodup hq) hmem]
      · simp
      · intro ⟨er₁, er₂⟩ _ hne
        have : ¬ (er₁ = m₁ ∧ er₂ = m₂) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
        simp [this]
    · rw [if_neg hEq]
      apply sumQ_eq_zero; intro ⟨er₁, er₂⟩ hmem
      rcases splitEvenRaw_mem_spec hq hmem with ⟨_, _, hmerge, _, _⟩
      have : ¬ (er₁ = m₁ ∧ er₂ = m₂) := fun ⟨h1, h2⟩ => hEq (h1 ▸ h2 ▸ hmerge.symm)
      simp [this]
  | n, (i, e) :: ps, [], m₁, m₂, _, hp, _, hm₁, hm₂ => by
    unfold evenBialgSum
    rw [show splitEvenRaw [] = [([], [])] from rfl]
    simp only [sumQ_cons, sumQ_nil, Rat.add_zero, mergeEven_nil_right, binomEven_nil_right]
    by_cases hEq : (i, e) :: ps = mergeEven m₁ m₂
    · rw [if_pos hEq]
      have hmem : (m₁, m₂) ∈ splitEvenRaw ((i, e) :: ps) := splitEvenRaw_complete hm₁ hm₂ hEq.symm
      rw [sumQ_eq_single_of_nodup (splitEvenRaw_nodup hp) hmem]
      · simp
      · intro ⟨el₁, el₂⟩ _ hne
        have : ¬ (el₁ = m₁ ∧ el₂ = m₂) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
        simp [this]
    · rw [if_neg hEq]
      apply sumQ_eq_zero; intro ⟨el₁, el₂⟩ hmem
      rcases splitEvenRaw_mem_spec hp hmem with ⟨_, _, hmerge, _, _⟩
      have : ¬ (el₁ = m₁ ∧ el₂ = m₂) := fun ⟨h1, h2⟩ => hEq (h1 ▸ h2 ▸ hmerge.symm)
      simp [this]
  | 0, _ :: _, _ :: _, _, _, hlen, _, _, _, _ => by simp at hlen
  | n + 1, (i, e) :: ps, (j, f) :: qs, m₁, m₂, hlen, hp, hq, hm₁, hm₂ => by
    rcases isCanonEvenB_cons.mp hp with ⟨hdegi, he1, hps, hltp⟩
    rcases isCanonEvenB_cons.mp hq with ⟨hdegj, hf1, hqs, hltq⟩
    have hge_p : ∀ r ∈ (i, e) :: ps, min i j ≤ r.1 := fun r hr => by
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact Nat.min_le_left i j
      · have := hltp r hr'; omega
    have hge_q : ∀ r ∈ (j, f) :: qs, min i j ≤ r.1 := fun r hr => by
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact Nat.min_le_right i j
      · have := hltq r hr'; omega
    -- First handle the case where m₁ or m₂ has a key < min i j: both sides are 0!
    by_cases hlem : (∀ r ∈ m₁, min i j ≤ r.1) ∧ (∀ r ∈ m₂, min i j ≤ r.1)
    · rcases hlem with ⟨hlem1, hlem2⟩
      by_cases hij : i < j
      · have hmin : min i j = i := Nat.min_eq_left (by omega)
        rw [hmin] at hlem1 hlem2
        have hlt_q_all : ∀ r ∈ (j, f) :: qs, i < r.1 := fun r hr => by
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact hij
          · exact Nat.lt_trans hij (hltq r hr')
        unfold evenBialgSum
        rw [show splitEvenRaw ((i, e) :: ps) = (List.range (e + 1)).flatMap (fun a =>
            (splitEvenRaw ps).map (fun (l₁, l₂) =>
              (if a = 0 then l₁ else (i, a) :: l₁, if e - a = 0 then l₂ else (i, e - a) :: l₂))) from rfl]
        simp only [sumQ_flatMap, sumQ_map]
        have hterm : sumQ (List.range (e + 1)) (fun a =>
            sumQ (splitEvenRaw ps) (fun x =>
              sumQ (splitEvenRaw ((j, f) :: qs)) (fun y =>
                if mergeEven (if a = 0 then x.1 else (i, a) :: x.1) y.1 = m₁ ∧
                   mergeEven (if e - a = 0 then x.2 else (i, e - a) :: x.2) y.2 = m₂ then
                  (binomEven (if a = 0 then x.1 else (i, a) :: x.1) y.1 : ℚ) *
                  (binomEven (if e - a = 0 then x.2 else (i, e - a) :: x.2) y.2 : ℚ)
                else 0))) =
            if evenExp m₁ i + evenExp m₂ i = e then
              evenBialgSum ps ((j, f) :: qs) (stripKey i m₁) (stripKey i m₂)
            else 0 := by
          by_cases hsum_e : evenExp m₁ i + evenExp m₂ i = e
          · rw [if_pos hsum_e]
            have ha_in : evenExp m₁ i ∈ List.range (e + 1) := List.mem_range.mpr (by omega)
            rw [sumQ_eq_single_of_nodup (nodup_range (e + 1)) ha_in]
            · unfold evenBialgSum
              apply sumQ_congr; intro ⟨l₁, l₂⟩ hsp
              rcases splitEvenRaw_mem_spec hps hsp with ⟨hl1, hl2, _, hkl1, hkl2⟩
              have hltl1 : ∀ r ∈ l₁, i < r.1 := fun r hr => by
                rcases hkl1 r hr with ⟨z, hz, heq⟩; rw [heq]; exact hltp z hz
              have hltl2 : ∀ r ∈ l₂, i < r.1 := fun r hr => by
                rcases hkl2 r hr with ⟨z, hz, heq⟩; rw [heq]; exact hltp z hz
              apply sumQ_congr; intro ⟨r₁, r₂⟩ hsq
              rcases splitEvenRaw_mem_spec hq hsq with ⟨hr1, hr2, _, hkr1, hkr2⟩
              have hltr1 : ∀ r ∈ r₁, i < r.1 := fun r hr => by
                rcases hkr1 r hr with ⟨z, hz, heq⟩; rw [heq]; exact hlt_q_all z hz
              have hltr2 : ∀ r ∈ r₂, i < r.1 := fun r hr => by
                rcases hkr2 r hr with ⟨z, hz, heq⟩; rw [heq]; exact hlt_q_all z hz
              dsimp only
              have hiff1 := mergeEven_consIfPos_eq_iff hdegi hl1 hr1 hm₁ hltl1 hltr1 hlem1
                (a := evenExp m₁ i) (b := 0)
              have hsub : e - evenExp m₁ i = evenExp m₂ i := by omega
              rw [hsub]
              have hiff2 := mergeEven_consIfPos_eq_iff hdegi hl2 hr2 hm₂ hltl2 hltr2 hlem2
                (a := evenExp m₂ i) (b := 0)
              simp only [↓reduceIte, Nat.add_zero] at hiff1 hiff2
              have hbin1 := binomEven_consIfPos hltl1 hltr1 (a := evenExp m₁ i) (b := 0)
              have hbin2 := binomEven_consIfPos hltl2 hltr2 (a := evenExp m₂ i) (b := 0)
              simp only [↓reduceIte, Nat.add_zero, binom_self, Nat.one_mul] at hbin1 hbin2
              simp [hiff1, hiff2, hbin1, hbin2]
            · intro a ha hne
              rw [List.mem_range] at ha
              apply sumQ_eq_zero; intro ⟨l₁, l₂⟩ hsp
              rcases splitEvenRaw_mem_spec hps hsp with ⟨hl1, hl2, _, hkl1, hkl2⟩
              have hltl1 : ∀ r ∈ l₁, i < r.1 := fun r hr => by
                rcases hkl1 r hr with ⟨z, hz, heq⟩; rw [heq]; exact hltp z hz
              apply sumQ_eq_zero; intro ⟨r₁, r₂⟩ hsq
              rcases splitEvenRaw_mem_spec hq hsq with ⟨hr1, _, _, hkr1, _⟩
              have hltr1 : ∀ r ∈ r₁, i < r.1 := fun r hr => by
                rcases hkr1 r hr with ⟨z, hz, heq⟩; rw [heq]; exact hlt_q_all z hz
              dsimp only
              have hiff1 := mergeEven_consIfPos_eq_iff hdegi hl1 hr1 hm₁ hltl1 hltr1 hlem1 (a := a) (b := 0)
              simp only [↓reduceIte, Nat.add_zero] at hiff1
              simp only [hiff1]
              have : ¬ ((a = evenExp m₁ i ∧ mergeEven l₁ r₁ = stripKey i m₁) ∧
                  mergeEven (if e - a = 0 then l₂ else (i, e - a) :: l₂) r₂ = m₂) :=
                fun ⟨⟨h, _⟩, _⟩ => hne h
              simp [this]
          · rw [if_neg hsum_e]
            apply sumQ_eq_zero; intro a ha
            rw [List.mem_range] at ha
            apply sumQ_eq_zero; intro ⟨l₁, l₂⟩ hsp
            rcases splitEvenRaw_mem_spec hps hsp with ⟨hl1, hl2, _, hkl1, hkl2⟩
            have hltl1 : ∀ r ∈ l₁, i < r.1 := fun r hr => by
              rcases hkl1 r hr with ⟨z, hz, heq⟩; rw [heq]; exact hltp z hz
            have hltl2 : ∀ r ∈ l₂, i < r.1 := fun r hr => by
              rcases hkl2 r hr with ⟨z, hz, heq⟩; rw [heq]; exact hltp z hz
            apply sumQ_eq_zero; intro ⟨r₁, r₂⟩ hsq
            rcases splitEvenRaw_mem_spec hq hsq with ⟨hr1, hr2, _, hkr1, hkr2⟩
            have hltr1 : ∀ r ∈ r₁, i < r.1 := fun r hr => by
              rcases hkr1 r hr with ⟨z, hz, heq⟩; rw [heq]; exact hlt_q_all z hz
            have hltr2 : ∀ r ∈ r₂, i < r.1 := fun r hr => by
              rcases hkr2 r hr with ⟨z, hz, heq⟩; rw [heq]; exact hlt_q_all z hz
            dsimp only
            have hiff1 := mergeEven_consIfPos_eq_iff hdegi hl1 hr1 hm₁ hltl1 hltr1 hlem1 (a := a) (b := 0)
            have hiff2 := mergeEven_consIfPos_eq_iff hdegi hl2 hr2 hm₂ hltl2 hltr2 hlem2 (a := e - a) (b := 0)
            simp only [↓reduceIte, Nat.add_zero] at hiff1 hiff2
            simp only [hiff1, hiff2]
            have : ¬ ((a = evenExp m₁ i ∧ mergeEven l₁ r₁ = stripKey i m₁) ∧
                (e - a = evenExp m₂ i ∧ mergeEven l₂ r₂ = stripKey i m₂)) := fun ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ =>
              hsum_e (by omega)
            simp [this]
        rw [hterm]
        have hih := evenBialgSum_eq_aux n ps ((j, f) :: qs) (stripKey i m₁) (stripKey i m₂)
          (by simp at hlen ⊢; omega) hps hq (isCanonEvenB_stripKey i hm₁) (isCanonEvenB_stripKey i hm₂)
        rw [hih]
        have hmerge_iff : mergeEven ((i, e) :: ps) ((j, f) :: qs) = mergeEven m₁ m₂ ↔
            evenExp m₁ i + evenExp m₂ i = e ∧
            mergeEven ps ((j, f) :: qs) = mergeEven (stripKey i m₁) (stripKey i m₂) := by
          have hcm12 := isCanonEvenB_mergeEven deg m₁ m₂ hm₁ hm₂
          have hcm_pq := isCanonEvenB_mergeEven deg ((i, e) :: ps) ((j, f) :: qs) hp hq
          have hcm_pq' := isCanonEvenB_mergeEven deg ps ((j, f) :: qs) hps hq
          have hcm_s := isCanonEvenB_mergeEven deg (stripKey i m₁) (stripKey i m₂)
            (isCanonEvenB_stripKey i hm₁) (isCanonEvenB_stripKey i hm₂)
          constructor
          · intro hEq
            have hexp := fun k => congrArg (fun z => evenExp z k) hEq
            refine ⟨?_, canonEven_ext hcm_pq' hcm_s fun k => ?_⟩
            · have hi := hexp i
              rw [evenExp_mergeEven hp hq, evenExp_mergeEven hm₁ hm₂] at hi
              have h0q : evenExp ((j, f) :: qs) i = 0 := evenExp_eq_zero_of_lt hq hlt_q_all
              rw [h0q, Nat.add_zero] at hi
              simp only [evenExp, ↓reduceIte] at hi
              exact hi.symm
            · rw [evenExp_mergeEven hps hq, evenExp_mergeEven (isCanonEvenB_stripKey i hm₁) (isCanonEvenB_stripKey i hm₂),
                  evenExp_stripKey i hm₁ hlem1, evenExp_stripKey i hm₂ hlem2]
              by_cases hki : k = i
              · subst hki; rw [if_pos rfl, if_pos rfl, evenExp_eq_zero_of_lt hps hltp, evenExp_eq_zero_of_lt hq hlt_q_all]
              · rw [if_neg hki, if_neg hki]
                have hk := hexp k
                rw [evenExp_mergeEven hp hq, evenExp_mergeEven hm₁ hm₂] at hk
                simp only [evenExp, Ne.symm hki, ↓reduceIte] at hk
                exact hk
          · rintro ⟨hsum_e, hrest⟩
            apply canonEven_ext hcm_pq hcm12
            intro k
            rw [evenExp_mergeEven hp hq, evenExp_mergeEven hm₁ hm₂]
            by_cases hki : k = i
            · subst hki
              have h0q : evenExp ((j, f) :: qs) k = 0 := evenExp_eq_zero_of_lt hq hlt_q_all
              rw [h0q, Nat.add_zero]
              simp only [evenExp, ↓reduceIte]
              exact hsum_e.symm
            · simp only [evenExp, Ne.symm hki, ↓reduceIte]
              have hk := congrArg (fun z => evenExp z k) hrest
              rw [evenExp_mergeEven hps hq, evenExp_mergeEven (isCanonEvenB_stripKey i hm₁) (isCanonEvenB_stripKey i hm₂),
                  evenExp_stripKey i hm₁ hlem1, evenExp_stripKey i hm₂ hlem2, if_neg hki, if_neg hki] at hk
              exact hk
        simp only [binomEven, hij, ↓reduceIte]
        by_cases hsum_e : evenExp m₁ i + evenExp m₂ i = e
        · by_cases hrest : mergeEven ps ((j, f) :: qs) = mergeEven (stripKey i m₁) (stripKey i m₂)
          · have : mergeEven ((i, e) :: ps) ((j, f) :: qs) = mergeEven m₁ m₂ := hmerge_iff.mpr ⟨hsum_e, hrest⟩
            simp [hsum_e, hrest, this]
          · have : mergeEven ((i, e) :: ps) ((j, f) :: qs) ≠ mergeEven m₁ m₂ := fun h => hrest (hmerge_iff.mp h).2
            simp [hsum_e, hrest, this]
        · have : mergeEven ((i, e) :: ps) ((j, f) :: qs) ≠ mergeEven m₁ m₂ := fun h => hsum_e (hmerge_iff.mp h).1
          simp [hsum_e, this]
      · by_cases hji : j < i
        · have hmin : min i j = j := Nat.min_eq_right (by omega)
          rw [hmin] at hlem1 hlem2
          have hlt_p_all : ∀ r ∈ (i, e) :: ps, j < r.1 := fun r hr => by
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact hji
            · exact Nat.lt_trans hji (hltp r hr')
          unfold evenBialgSum
          rw [sumQ_swap]
          rw [show splitEvenRaw ((j, f) :: qs) = (List.range (f + 1)).flatMap (fun b =>
              (splitEvenRaw qs).map (fun (r₁, r₂) =>
                (if b = 0 then r₁ else (j, b) :: r₁, if f - b = 0 then r₂ else (j, f - b) :: r₂))) from rfl]
          simp only [sumQ_flatMap, sumQ_map]
          have hterm : sumQ (List.range (f + 1)) (fun b =>
              sumQ (splitEvenRaw qs) (fun y =>
                sumQ (splitEvenRaw ((i, e) :: ps)) (fun x =>
                  if mergeEven x.1 (if b = 0 then y.1 else (j, b) :: y.1) = m₁ ∧
                     mergeEven x.2 (if f - b = 0 then y.2 else (j, f - b) :: y.2) = m₂ then
                    (binomEven x.1 (if b = 0 then y.1 else (j, b) :: y.1) : ℚ) *
                    (binomEven x.2 (if f - b = 0 then y.2 else (j, f - b) :: y.2) : ℚ)
                  else 0))) =
              if evenExp m₁ j + evenExp m₂ j = f then
                evenBialgSum ((i, e) :: ps) qs (stripKey j m₁) (stripKey j m₂)
              else 0 := by
            by_cases hsum_f : evenExp m₁ j + evenExp m₂ j = f
            · rw [if_pos hsum_f]
              have hb_in : evenExp m₁ j ∈ List.range (f + 1) := List.mem_range.mpr (by omega)
              rw [sumQ_eq_single_of_nodup (nodup_range (f + 1)) hb_in]
              · unfold evenBialgSum; conv_rhs => rw [sumQ_swap]
                apply sumQ_congr; intro ⟨r₁, r₂⟩ hsq
                rcases splitEvenRaw_mem_spec hqs hsq with ⟨hr1, hr2, _, hkr1, hkr2⟩
                have hltr1 : ∀ r ∈ r₁, j < r.1 := fun r hr => by
                  rcases hkr1 r hr with ⟨z, hz, heq⟩; rw [heq]; exact hltq z hz
                have hltr2 : ∀ r ∈ r₂, j < r.1 := fun r hr => by
                  rcases hkr2 r hr with ⟨z, hz, heq⟩; rw [heq]; exact hltq z hz
                apply sumQ_congr; intro ⟨l₁, l₂⟩ hsp
                rcases splitEvenRaw_mem_spec hp hsp with ⟨hl1, hl2, _, hkl1, hkl2⟩
                have hltl1 : ∀ r ∈ l₁, j < r.1 := fun r hr => by
                  rcases hkl1 r hr with ⟨z, hz, heq⟩; rw [heq]; exact hlt_p_all z hz
                have hltl2 : ∀ r ∈ l₂, j < r.1 := fun r hr => by
                  rcases hkl2 r hr with ⟨z, hz, heq⟩; rw [heq]; exact hlt_p_all z hz
                dsimp only
                have hiff1 := mergeEven_consIfPos_eq_iff hdegj hl1 hr1 hm₁ hltl1 hltr1 hlem1
                  (a := 0) (b := evenExp m₁ j)
                have hsub : f - evenExp m₁ j = evenExp m₂ j := by omega
                rw [hsub]
                have hiff2 := mergeEven_consIfPos_eq_iff hdegj hl2 hr2 hm₂ hltl2 hltr2 hlem2
                  (a := 0) (b := evenExp m₂ j)
                simp only [↓reduceIte, Nat.zero_add] at hiff1 hiff2
                have hbin1 := binomEven_consIfPos hltl1 hltr1 (a := 0) (b := evenExp m₁ j)
                have hbin2 := binomEven_consIfPos hltl2 hltr2 (a := 0) (b := evenExp m₂ j)
                simp only [↓reduceIte, Nat.zero_add, binom, Nat.one_mul] at hbin1 hbin2
                simp [hiff1, hiff2, hbin1, hbin2]
              · intro b hb hne
                rw [List.mem_range] at hb
                apply sumQ_eq_zero; intro ⟨r₁, r₂⟩ hsq
                rcases splitEvenRaw_mem_spec hqs hsq with ⟨hr1, _, _, hkr1, _⟩
                have hltr1 : ∀ r ∈ r₁, j < r.1 := fun r hr => by
                  rcases hkr1 r hr with ⟨z, hz, heq⟩; rw [heq]; exact hltq z hz
                apply sumQ_eq_zero; intro ⟨l₁, l₂⟩ hsp
                rcases splitEvenRaw_mem_spec hp hsp with ⟨hl1, _, _, hkl1, _⟩
                have hltl1 : ∀ r ∈ l₁, j < r.1 := fun r hr => by
                  rcases hkl1 r hr with ⟨z, hz, heq⟩; rw [heq]; exact hlt_p_all z hz
                dsimp only
                have hiff1 := mergeEven_consIfPos_eq_iff hdegj hl1 hr1 hm₁ hltl1 hltr1 hlem1 (a := 0) (b := b)
                simp only [↓reduceIte, Nat.zero_add] at hiff1
                simp only [hiff1]
                have : ¬ ((b = evenExp m₁ j ∧ mergeEven l₁ r₁ = stripKey j m₁) ∧
                    mergeEven l₂ (if f - b = 0 then r₂ else (j, f - b) :: r₂) = m₂) :=
                  fun ⟨⟨h, _⟩, _⟩ => hne h
                simp [this]
            · rw [if_neg hsum_f]
              apply sumQ_eq_zero; intro b hb
              rw [List.mem_range] at hb
              apply sumQ_eq_zero; intro ⟨r₁, r₂⟩ hsq
              rcases splitEvenRaw_mem_spec hqs hsq with ⟨hr1, hr2, _, hkr1, hkr2⟩
              have hltr1 : ∀ r ∈ r₁, j < r.1 := fun r hr => by
                rcases hkr1 r hr with ⟨z, hz, heq⟩; rw [heq]; exact hltq z hz
              have hltr2 : ∀ r ∈ r₂, j < r.1 := fun r hr => by
                rcases hkr2 r hr with ⟨z, hz, heq⟩; rw [heq]; exact hltq z hz
              apply sumQ_eq_zero; intro ⟨l₁, l₂⟩ hsp
              rcases splitEvenRaw_mem_spec hp hsp with ⟨hl1, hl2, _, hkl1, hkl2⟩
              have hltl1 : ∀ r ∈ l₁, j < r.1 := fun r hr => by
                rcases hkl1 r hr with ⟨z, hz, heq⟩; rw [heq]; exact hlt_p_all z hz
              have hltl2 : ∀ r ∈ l₂, j < r.1 := fun r hr => by
                rcases hkl2 r hr with ⟨z, hz, heq⟩; rw [heq]; exact hlt_p_all z hz
              dsimp only
              have hiff1 := mergeEven_consIfPos_eq_iff hdegj hl1 hr1 hm₁ hltl1 hltr1 hlem1 (a := 0) (b := b)
              have hiff2 := mergeEven_consIfPos_eq_iff hdegj hl2 hr2 hm₂ hltl2 hltr2 hlem2 (a := 0) (b := f - b)
              simp only [↓reduceIte, Nat.zero_add] at hiff1 hiff2
              simp only [hiff1, hiff2]
              have : ¬ ((b = evenExp m₁ j ∧ mergeEven l₁ r₁ = stripKey j m₁) ∧
                  (f - b = evenExp m₂ j ∧ mergeEven l₂ r₂ = stripKey j m₂)) := fun ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ =>
                hsum_f (by omega)
              simp [this]
          rw [hterm]
          have hih := evenBialgSum_eq_aux n ((i, e) :: ps) qs (stripKey j m₁) (stripKey j m₂)
            (by simp at hlen ⊢; omega) hp hqs (isCanonEvenB_stripKey j hm₁) (isCanonEvenB_stripKey j hm₂)
          rw [hih]
          have hmerge_iff : mergeEven ((i, e) :: ps) ((j, f) :: qs) = mergeEven m₁ m₂ ↔
              evenExp m₁ j + evenExp m₂ j = f ∧
              mergeEven ((i, e) :: ps) qs = mergeEven (stripKey j m₁) (stripKey j m₂) := by
            have hcm12 := isCanonEvenB_mergeEven deg m₁ m₂ hm₁ hm₂
            have hcm_pq := isCanonEvenB_mergeEven deg ((i, e) :: ps) ((j, f) :: qs) hp hq
            have hcm_pq' := isCanonEvenB_mergeEven deg ((i, e) :: ps) qs hp hqs
            have hcm_s := isCanonEvenB_mergeEven deg (stripKey j m₁) (stripKey j m₂)
              (isCanonEvenB_stripKey j hm₁) (isCanonEvenB_stripKey j hm₂)
            constructor
            · intro hEq
              have hexp := fun k => congrArg (fun z => evenExp z k) hEq
              refine ⟨?_, canonEven_ext hcm_pq' hcm_s fun k => ?_⟩
              · have hj := hexp j
                rw [evenExp_mergeEven hp hq, evenExp_mergeEven hm₁ hm₂] at hj
                have h0p : evenExp ((i, e) :: ps) j = 0 := evenExp_eq_zero_of_lt hp hlt_p_all
                rw [h0p, Nat.zero_add] at hj
                simp only [evenExp, ↓reduceIte] at hj
                exact hj.symm
              · rw [evenExp_mergeEven hp hqs, evenExp_mergeEven (isCanonEvenB_stripKey j hm₁) (isCanonEvenB_stripKey j hm₂),
                    evenExp_stripKey j hm₁ hlem1, evenExp_stripKey j hm₂ hlem2]
                by_cases hkj : k = j
                · subst hkj; rw [if_pos rfl, if_pos rfl, evenExp_eq_zero_of_lt hp hlt_p_all, evenExp_eq_zero_of_lt hqs hltq]
                · rw [if_neg hkj, if_neg hkj]
                  have hk := hexp k
                  rw [evenExp_mergeEven hp hq, evenExp_mergeEven hm₁ hm₂] at hk
                  simp only [evenExp, Ne.symm hkj, ↓reduceIte] at hk
                  exact hk
            · rintro ⟨hsum_f, hrest⟩
              apply canonEven_ext hcm_pq hcm12
              intro k
              rw [evenExp_mergeEven hp hq, evenExp_mergeEven hm₁ hm₂]
              by_cases hkj : k = j
              · subst hkj
                have h0p : evenExp ((i, e) :: ps) k = 0 := evenExp_eq_zero_of_lt hp hlt_p_all
                rw [h0p, Nat.zero_add]
                simp only [evenExp, ↓reduceIte]
                exact hsum_f.symm
              · simp only [evenExp, Ne.symm hkj, ↓reduceIte]
                have hk := congrArg (fun z => evenExp z k) hrest
                rw [evenExp_mergeEven hp hqs, evenExp_mergeEven (isCanonEvenB_stripKey j hm₁) (isCanonEvenB_stripKey j hm₂),
                    evenExp_stripKey j hm₁ hlem1, evenExp_stripKey j hm₂ hlem2, if_neg hkj, if_neg hkj] at hk
                exact hk
          simp only [binomEven, hij, hji, ↓reduceIte]
          by_cases hsum_f : evenExp m₁ j + evenExp m₂ j = f
          · by_cases hrest : mergeEven ((i, e) :: ps) qs = mergeEven (stripKey j m₁) (stripKey j m₂)
            · have : mergeEven ((i, e) :: ps) ((j, f) :: qs) = mergeEven m₁ m₂ := hmerge_iff.mpr ⟨hsum_f, hrest⟩
              simp [hsum_f, hrest, this]
            · have : mergeEven ((i, e) :: ps) ((j, f) :: qs) ≠ mergeEven m₁ m₂ := fun h => hrest (hmerge_iff.mp h).2
              simp [hsum_f, hrest, this]
          · have : mergeEven ((i, e) :: ps) ((j, f) :: qs) ≠ mergeEven m₁ m₂ := fun h => hsum_f (hmerge_iff.mp h).1
            simp [hsum_f, this]
        · -- Subcase i = j: Vandermonde!
          have hij_eq : i = j := by omega
          subst hij_eq
          have hmin : min i i = i := Nat.min_self i
          rw [hmin] at hlem1 hlem2
          unfold evenBialgSum
          simp only [splitEvenRaw, sumQ_flatMap, sumQ_map]
          have hfactor : sumQ (List.range (e + 1)) (fun a =>
              sumQ (splitEvenRaw ps) (fun x =>
                sumQ (List.range (f + 1)) (fun b =>
                  sumQ (splitEvenRaw qs) (fun y =>
                    if mergeEven (if a = 0 then x.1 else (i, a) :: x.1) (if b = 0 then y.1 else (i, b) :: y.1) = m₁ ∧
                       mergeEven (if e - a = 0 then x.2 else (i, e - a) :: x.2) (if f - b = 0 then y.2 else (i, f - b) :: y.2) = m₂ then
                      (binomEven (if a = 0 then x.1 else (i, a) :: x.1) (if b = 0 then y.1 else (i, b) :: y.1) : ℚ) *
                      (binomEven (if e - a = 0 then x.2 else (i, e - a) :: x.2) (if f - b = 0 then y.2 else (i, f - b) :: y.2) : ℚ)
                    else 0)))) =
              (sumQ (List.range (e + 1)) (fun a =>
                sumQ (List.range (f + 1)) (fun b =>
                  if a + b = evenExp m₁ i ∧ (e - a) + (f - b) = evenExp m₂ i then
                    (binom (a + b) a : ℚ) * (binom ((e - a) + (f - b)) (e - a) : ℚ)
                  else 0))) *
              evenBialgSum ps qs (stripKey i m₁) (stripKey i m₂) := by
            rw [← sumQ_mul_right]
            apply sumQ_congr; intro a ha
            rw [List.mem_range] at ha
            rw [sumQ_swap, ← sumQ_mul_right]
            apply sumQ_congr; intro b hb
            rw [List.mem_range] at hb
            unfold evenBialgSum
            rw [← sumQ_mul_left]
            apply sumQ_congr; intro ⟨l₁, l₂⟩ hsp
            rcases splitEvenRaw_mem_spec hps hsp with ⟨hl1, hl2, _, hkl1, hkl2⟩
            have hltl1 : ∀ r ∈ l₁, i < r.1 := fun r hr => by
              rcases hkl1 r hr with ⟨z, hz, heq⟩; rw [heq]; exact hltp z hz
            have hltl2 : ∀ r ∈ l₂, i < r.1 := fun r hr => by
              rcases hkl2 r hr with ⟨z, hz, heq⟩; rw [heq]; exact hltp z hz
            rw [← sumQ_mul_left]
            apply sumQ_congr; intro ⟨r₁, r₂⟩ hsq
            rcases splitEvenRaw_mem_spec hqs hsq with ⟨hr1, hr2, _, hkr1, hkr2⟩
            have hltr1 : ∀ r ∈ r₁, i < r.1 := fun r hr => by
              rcases hkr1 r hr with ⟨z, hz, heq⟩; rw [heq]; exact hltq z hz
            have hltr2 : ∀ r ∈ r₂, i < r.1 := fun r hr => by
              rcases hkr2 r hr with ⟨z, hz, heq⟩; rw [heq]; exact hltq z hz
            dsimp only
            have hiff1 := mergeEven_consIfPos_eq_iff hdegi hl1 hr1 hm₁ hltl1 hltr1 hlem1 (a := a) (b := b)
            have hiff2 := mergeEven_consIfPos_eq_iff hdegi hl2 hr2 hm₂ hltl2 hltr2 hlem2 (a := e - a) (b := f - b)
            simp only [hiff1, hiff2]
            have hbin1 := binomEven_consIfPos hltl1 hltr1 (a := a) (b := b)
            have hbin2 := binomEven_consIfPos hltl2 hltr2 (a := e - a) (b := f - b)
            by_cases hc1 : a + b = evenExp m₁ i ∧ (e - a) + (f - b) = evenExp m₂ i
            · by_cases hc2 : mergeEven l₁ r₁ = stripKey i m₁ ∧ mergeEven l₂ r₂ = stripKey i m₂
              · simp only [hc1, hc2, hbin1, hbin2, natCast_mul_q]
                have hrearr : ∀ u v w z : ℚ, (u * v) * (w * z) = (u * w) * (v * z) := by
                  intro u v w z
                  calc (u * v) * (w * z) = u * (v * (w * z)) := Rat.mul_assoc _ _ _
                    _ = u * ((v * w) * z) := by rw [← Rat.mul_assoc v w]
                    _ = u * ((w * v) * z) := by rw [Rat.mul_comm v w]
                    _ = (u * w) * (v * z) := by rw [Rat.mul_assoc w v, ← Rat.mul_assoc u w]
                exact hrearr _ _ _ _
              · have hfalse : ¬ ((a + b = evenExp m₁ i ∧ mergeEven l₁ r₁ = stripKey i m₁) ∧
                    ((e - a) + (f - b) = evenExp m₂ i ∧ mergeEven l₂ r₂ = stripKey i m₂)) :=
                  fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ => hc2 ⟨h1, h2⟩
                simp [hc2, hfalse]
            · have hfalse : ¬ ((a + b = evenExp m₁ i ∧ mergeEven l₁ r₁ = stripKey i m₁) ∧
                  ((e - a) + (f - b) = evenExp m₂ i ∧ mergeEven l₂ r₂ = stripKey i m₂)) :=
                fun ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ => hc1 ⟨h1, h2⟩
              simp [hc1, hfalse]
          rw [hfactor]
          have hih : evenBialgSum ps qs (stripKey i m₁) (stripKey i m₂) =
              if mergeEven ps qs = mergeEven (stripKey i m₁) (stripKey i m₂) then (binomEven ps qs : ℚ) else 0 := by
            cases n with
            | zero => simp at hlen; omega
            | succ m =>
              exact evenBialgSum_eq_aux m ps qs (stripKey i m₁) (stripKey i m₂)
                (by simp at hlen ⊢; omega) hps hqs (isCanonEvenB_stripKey i hm₁) (isCanonEvenB_stripKey i hm₂)
          rw [hih]
          have hmerge_iff : mergeEven ((i, e) :: ps) ((i, f) :: qs) = mergeEven m₁ m₂ ↔
              e + f = evenExp m₁ i + evenExp m₂ i ∧
              mergeEven ps qs = mergeEven (stripKey i m₁) (stripKey i m₂) := by
            have hcm12 := isCanonEvenB_mergeEven deg m₁ m₂ hm₁ hm₂
            have hcm_pq := isCanonEvenB_mergeEven deg ((i, e) :: ps) ((i, f) :: qs) hp hq
            have hcm_pq' := isCanonEvenB_mergeEven deg ps qs hps hqs
            have hcm_s := isCanonEvenB_mergeEven deg (stripKey i m₁) (stripKey i m₂)
              (isCanonEvenB_stripKey i hm₁) (isCanonEvenB_stripKey i hm₂)
            constructor
            · intro hEq
              have hexp := fun k => congrArg (fun z => evenExp z k) hEq
              refine ⟨?_, canonEven_ext hcm_pq' hcm_s fun k => ?_⟩
              · have hi := hexp i
                rw [evenExp_mergeEven hp hq, evenExp_mergeEven hm₁ hm₂] at hi
                simpa [evenExp] using hi
              · rw [evenExp_mergeEven hps hqs, evenExp_mergeEven (isCanonEvenB_stripKey i hm₁) (isCanonEvenB_stripKey i hm₂),
                    evenExp_stripKey i hm₁ hlem1, evenExp_stripKey i hm₂ hlem2]
                by_cases hki : k = i
                · subst hki; rw [if_pos rfl, if_pos rfl, evenExp_eq_zero_of_lt hps hltp, evenExp_eq_zero_of_lt hqs hltq]
                · rw [if_neg hki, if_neg hki]
                  have hk := hexp k
                  rw [evenExp_mergeEven hp hq, evenExp_mergeEven hm₁ hm₂] at hk
                  simp only [evenExp, Ne.symm hki, ↓reduceIte] at hk
                  exact hk
            · rintro ⟨hsum_ef, hrest⟩
              apply canonEven_ext hcm_pq hcm12
              intro k
              rw [evenExp_mergeEven hp hq, evenExp_mergeEven hm₁ hm₂]
              by_cases hki : k = i
              · subst hki; simpa [evenExp] using hsum_ef
              · simp only [evenExp, Ne.symm hki, ↓reduceIte]
                have hk := congrArg (fun z => evenExp z k) hrest
                rw [evenExp_mergeEven hps hqs, evenExp_mergeEven (isCanonEvenB_stripKey i hm₁) (isCanonEvenB_stripKey i hm₂),
                    evenExp_stripKey i hm₁ hlem1, evenExp_stripKey i hm₂ hlem2, if_neg hki, if_neg hki] at hk
                exact hk
          simp only [binomEven, Nat.lt_irrefl, ↓reduceIte, natCast_mul_q]
          by_cases hsum_ef : e + f = evenExp m₁ i + evenExp m₂ i
          · rw [vandermonde_inner_sum e f (evenExp m₁ i) (evenExp m₂ i) hsum_ef]
            by_cases hrest : mergeEven ps qs = mergeEven (stripKey i m₁) (stripKey i m₂)
            · have : mergeEven ((i, e) :: ps) ((i, f) :: qs) = mergeEven m₁ m₂ := hmerge_iff.mpr ⟨hsum_ef, hrest⟩
              simp [hrest, this]
            · have : mergeEven ((i, e) :: ps) ((i, f) :: qs) ≠ mergeEven m₁ m₂ := fun h => hrest (hmerge_iff.mp h).2
              simp [hrest, this]
          · have h0 : sumQ (List.range (e + 1)) (fun a =>
                sumQ (List.range (f + 1)) (fun b =>
                  if a + b = evenExp m₁ i ∧ (e - a) + (f - b) = evenExp m₂ i then
                    (binom (a + b) a : ℚ) * (binom ((e - a) + (f - b)) (e - a) : ℚ)
                  else 0)) = 0 := by
              apply sumQ_eq_zero; intro a ha; rw [List.mem_range] at ha
              apply sumQ_eq_zero; intro b hb; rw [List.mem_range] at hb
              have : ¬ (a + b = evenExp m₁ i ∧ (e - a) + (f - b) = evenExp m₂ i) := by omega
              simp [this]
            have hne : mergeEven ((i, e) :: ps) ((i, f) :: qs) ≠ mergeEven m₁ m₂ :=
              fun h => hsum_ef (hmerge_iff.mp h).1
            rw [h0, Rat.zero_mul, if_neg hne]
    · -- Some key in m₁ or m₂ is < min i j: both sides are 0!
      have hne_merge : mergeEven ((i, e) :: ps) ((j, f) :: qs) ≠ mergeEven m₁ m₂ := by
        intro hEq
        have hall_pq : ∀ r ∈ mergeEven ((i, e) :: ps) ((j, f) :: qs), min i j ≤ r.1 := fun r hr => by
          rcases mem_mergeEven ((i, e) :: ps) ((j, f) :: qs) r hr with ⟨z, hz, heq⟩ | ⟨z, hz, heq⟩
          · rw [← heq]; exact hge_p z hz
          · rw [← heq]; exact hge_q z hz
        apply hlem
        constructor
        · intro r hr
          rcases List.mem_map.mp (mem_mergeEven_left hm₁ hm₂ r hr) with ⟨z, hz, heq⟩
          rw [← heq]; exact hall_pq z (hEq.symm ▸ hz)
        · intro r hr
          rcases List.mem_map.mp (mem_mergeEven_left hm₂ hm₁ r hr) with ⟨z, hz, heq⟩
          rw [← heq]; exact hall_pq z (hEq.symm ▸ (mergeEven_comm hm₂ hm₁ ▸ hz))
      rw [if_neg hne_merge]
      unfold evenBialgSum
      apply sumQ_eq_zero; intro ⟨el₁, el₂⟩ hsp
      rcases splitEvenRaw_mem_spec hp hsp with ⟨_, _, _, hkl1, hkl2⟩
      apply sumQ_eq_zero; intro ⟨er₁, er₂⟩ hsq
      rcases splitEvenRaw_mem_spec hq hsq with ⟨_, _, _, hkr1, hkr2⟩
      have hfalse : ¬ (mergeEven el₁ er₁ = m₁ ∧ mergeEven el₂ er₂ = m₂) := by
        rintro ⟨h1, h2⟩
        apply hlem
        constructor
        · intro r hr
          rw [← h1] at hr
          rcases mem_mergeEven el₁ er₁ r hr with ⟨z, hz, heq⟩ | ⟨z, hz, heq⟩
          · rcases hkl1 z hz with ⟨w, hw, hwq⟩; rw [← heq, hwq]; exact hge_p w hw
          · rcases hkr1 z hz with ⟨w, hw, hwq⟩; rw [← heq, hwq]; exact hge_q w hw
        · intro r hr
          rw [← h2] at hr
          rcases mem_mergeEven el₂ er₂ r hr with ⟨z, hz, heq⟩ | ⟨z, hz, heq⟩
          · rcases hkl2 z hz with ⟨w, hw, hwq⟩; rw [← heq, hwq]; exact hge_p w hw
          · rcases hkr2 z hz with ⟨w, hw, hwq⟩; rw [← heq, hwq]; exact hge_q w hw
      simp [hfalse]

private theorem evenBialgSum_eq {deg : Nat → Nat} {p q m₁ m₂ : List (Nat × Nat)}
    (hp : isCanonEvenB deg p = true) (hq : isCanonEvenB deg q = true)
    (hm₁ : isCanonEvenB deg m₁ = true) (hm₂ : isCanonEvenB deg m₂ = true) :
    evenBialgSum p q m₁ m₂ =
      if mergeEven p q = mergeEven m₁ m₂ then (binomEven p q : ℚ) else 0 :=
  evenBialgSum_eq_aux (p.length + q.length) p q m₁ m₂ rfl hp hq hm₁ hm₂

/-! #### Odd Bialgebra Sum Identity -/

private theorem mergeOdd_length {deg : Nat → Nat} {xs ys zs : List Nat}
    (hx : isCanonOddB deg xs = true) (hy : isCanonOddB deg ys = true)
    (hm : mergeOdd xs ys = some zs) :
    zs.length = xs.length + ys.length := by
  have hf := filter_length_mergeOdd (fun _ => true) hx hy hm
  rw [List.filter_eq_self.mpr (fun _ _ => rfl),
      List.filter_eq_self.mpr (fun _ _ => rfl),
      List.filter_eq_self.mpr (fun _ _ => rfl)] at hf
  exact hf

private theorem mergeOdd_cons_left_lt {i : Nat} {xs ys : List Nat}
    (hlt : ∀ y ∈ ys, i < y) :
    mergeOdd (i :: xs) ys = (mergeOdd xs ys).map (i :: ·) := by
  cases ys with
  | nil => simp [mergeOdd_nil_right]
  | cons y ys' =>
    have hiy : i < y := hlt y (List.Mem.head _)
    simp [mergeOdd, hiy]

private theorem mergeOdd_cons_right_lt {i : Nat} {xs ys : List Nat}
    (hlt : ∀ x ∈ xs, i < x) :
    mergeOdd xs (i :: ys) = (mergeOdd xs ys).map (i :: ·) := by
  cases xs with
  | nil => simp [mergeOdd_nil_left]
  | cons x xs' =>
    have hix : i < x := hlt x (List.Mem.head _)
    have hnx : ¬ x < i := by omega
    simp [mergeOdd, hnx, hix]

private theorem invCount_cons_left_lt {i : Nat} {xs ys : List Nat}
    (hlt : ∀ y ∈ ys, i < y) :
    invCount (i :: xs) ys = invCount xs ys := by
  rw [invCount_cons_left]
  have hf : ys.filter (fun b => decide (b < i)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro b hb; simp only [decide_eq_true_eq]; have := hlt b hb; omega
  rw [hf, List.length_nil, Nat.zero_add]

private theorem invCount_cons_right_lt {i : Nat} {xs ys : List Nat}
    (hlt : ∀ x ∈ xs, i < x) :
    invCount xs (i :: ys) = xs.length + invCount xs ys := by
  rw [invCount_cons_right]
  have hf : xs.filter (fun a => decide (i < a)) = xs := by
    rw [List.filter_eq_self]
    intro a ha; simp only [decide_eq_true_eq]; exact hlt a ha
  rw [hf]

private def oddBialgSum (p q m₁ m₂ : List Nat) : ℚ :=
  sumQ (splitOdd p) fun (ol₁, ol₂, wl) =>
    sumQ (splitOdd q) fun (or₁, or₂, wr) =>
      match mergeOdd ol₁ or₁, mergeOdd ol₂ or₂ with
      | some u₁, some u₂ =>
          if u₁ = m₁ ∧ u₂ = m₂ then
            wl * wr * signQ (or₁.length * ol₂.length) *
            signQ (invCount ol₁ or₁) * signQ (invCount ol₂ or₂)
          else 0
      | _, _ => 0

private theorem oddBialgSum_eq_aux {deg : Nat → Nat} :
    ∀ (n : Nat) (p q m₁ m₂ : List Nat),
      p.length + q.length = n →
      isCanonOddB deg p = true → isCanonOddB deg q = true →
      isCanonOddB deg m₁ = true → isCanonOddB deg m₂ = true →
      oddBialgSum p q m₁ m₂ =
        match mergeOdd p q, mergeOdd m₁ m₂ with
        | some pq, some m12 =>
            if pq = m12 then signQ (invCount p q) * signQ (invCount m₁ m₂) else 0
        | _, _ => 0
  | n, [], q, m₁, m₂, _, _, hq, hm₁, hm₂ => by
    unfold oddBialgSum
    rw [show splitOdd [] = [([], [], 1)] from rfl]
    simp only [sumQ_cons, sumQ_nil, Rat.add_zero, mergeOdd_nil_left,
               invCount_nil_left, signQ, Nat.zero_mod, ↓reduceIte, Rat.one_mul, Rat.mul_one,
               List.length_nil, Nat.mul_zero]
    cases h12 : mergeOdd m₁ m₂ with
    | none =>
      apply sumQ_eq_zero; intro ⟨or₁, or₂, wr⟩ hso
      rcases splitOdd_mem_spec hq hso with ⟨_, _, hmo, _, _, _⟩
      by_cases hEq : or₁ = m₁ ∧ or₂ = m₂
      · rw [hEq.1, hEq.2, h12] at hmo; cases hmo
      · simp [hEq]
    | some m12 =>
      by_cases hqm : q = m12
      · subst q; dsimp only; rw [if_pos rfl]
        have hmem : (m₁, m₂, signQ (invCount m₁ m₂)) ∈ splitOdd m12 :=
          splitOdd_complete hm₁ hm₂ h12
        rw [sumQ_eq_single_of_nodup (splitOdd_nodup hq) hmem]
        · simp [signQ]
        · intro ⟨or₁, or₂, wr⟩ hso hne
          rcases splitOdd_mem_spec hq hso with ⟨_, _, _, hwr, _, _⟩
          by_cases hEq : or₁ = m₁ ∧ or₂ = m₂
          · rcases hEq with ⟨rfl, rfl⟩; rw [hwr] at hne; exact absurd rfl hne
          · simp [hEq]
      · dsimp only; rw [if_neg hqm]
        apply sumQ_eq_zero; intro ⟨or₁, or₂, wr⟩ hso
        rcases splitOdd_mem_spec hq hso with ⟨_, _, hmo, _, _, _⟩
        by_cases hEq : or₁ = m₁ ∧ or₂ = m₂
        · rcases hEq with ⟨rfl, rfl⟩; rw [h12, Option.some.injEq] at hmo; exact absurd hmo.symm hqm
        · simp [hEq]
  | n, i :: ps, [], m₁, m₂, _, hp, _, hm₁, hm₂ => by
    unfold oddBialgSum
    rw [show splitOdd [] = [([], [], 1)] from rfl]
    simp only [sumQ_cons, sumQ_nil, Rat.add_zero, mergeOdd_nil_right,
               invCount_nil_right, signQ, Nat.zero_mod, ↓reduceIte, Rat.one_mul, Rat.mul_one,
               List.length_nil, Nat.zero_mul]
    cases h12 : mergeOdd m₁ m₂ with
    | none =>
      apply sumQ_eq_zero; intro ⟨ol₁, ol₂, wl⟩ hso
      rcases splitOdd_mem_spec hp hso with ⟨_, _, hmo, _, _, _⟩
      by_cases hEq : ol₁ = m₁ ∧ ol₂ = m₂
      · rw [hEq.1, hEq.2, h12] at hmo; cases hmo
      · simp [hEq]
    | some m12 =>
      by_cases hpm : i :: ps = m12
      · subst m12; dsimp only; rw [if_pos rfl]
        have hmem : (m₁, m₂, signQ (invCount m₁ m₂)) ∈ splitOdd (i :: ps) :=
          splitOdd_complete hm₁ hm₂ h12
        rw [sumQ_eq_single_of_nodup (splitOdd_nodup hp) hmem]
        · simp [signQ]
        · intro ⟨ol₁, ol₂, wl⟩ hso hne
          rcases splitOdd_mem_spec hp hso with ⟨_, _, _, hwl, _, _⟩
          by_cases hEq : ol₁ = m₁ ∧ ol₂ = m₂
          · rcases hEq with ⟨rfl, rfl⟩; rw [hwl] at hne; exact absurd rfl hne
          · simp [hEq]
      · dsimp only; rw [if_neg hpm]
        apply sumQ_eq_zero; intro ⟨ol₁, ol₂, wl⟩ hso
        rcases splitOdd_mem_spec hp hso with ⟨_, _, hmo, _, _, _⟩
        by_cases hEq : ol₁ = m₁ ∧ ol₂ = m₂
        · rcases hEq with ⟨rfl, rfl⟩; rw [h12, Option.some.injEq] at hmo; exact absurd hmo.symm hpm
        · simp [hEq]
  | 0, _ :: _, _ :: _, _, _, hlen, _, _, _, _ => by simp at hlen
  | n + 1, i :: ps, j :: qs, m₁, m₂, hlen, hp, hq, hm₁, hm₂ => by
    rcases isCanonOddB_cons.mp hp with ⟨_, hps, hltp⟩
    rcases isCanonOddB_cons.mp hq with ⟨_, hqs, hltq⟩
    by_cases hij : i < j
    · -- Subcase i < j
      have hlt_q_all : ∀ x ∈ j :: qs, i < x := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hij
        · exact Nat.lt_trans hij (hltq x hx')
      unfold oddBialgSum
      rw [show splitOdd (i :: ps) = (splitOdd ps).flatMap (fun (ol₁, ol₂, w) =>
          [(i :: ol₁, ol₂, w), (ol₁, i :: ol₂, signQ ol₁.length * w)]) from rfl]
      simp only [sumQ_flatMap, sumQ_cons, sumQ_nil, Rat.add_zero]
      rw [sumQ_add]
      -- Branch A: i goes to ol₁
      have hA : sumQ (splitOdd ps) (fun t =>
          sumQ (splitOdd (j :: qs)) (fun u =>
            match mergeOdd (i :: t.1) u.1, mergeOdd t.2.1 u.2.1 with
            | some u₁, some u₂ =>
                if u₁ = m₁ ∧ u₂ = m₂ then
                  t.2.2 * u.2.2 * signQ (u.1.length * t.2.1.length) *
                  signQ (invCount (i :: t.1) u.1) * signQ (invCount t.2.1 u.2.1)
                else 0
            | _, _ => 0)) =
          match m₁ with
          | k :: m₁' => if k = i then oddBialgSum ps (j :: qs) m₁' m₂ else 0
          | [] => 0 := by
        cases m₁ with
        | nil =>
          apply sumQ_eq_zero; intro ⟨ol₁, ol₂, wl⟩ hsp
          apply sumQ_eq_zero; intro ⟨or₁, or₂, wr⟩ hsq
          rcases splitOdd_mem_spec hq hsq with ⟨_, _, _, _, hsubr1, _⟩
          have hltr1 : ∀ x ∈ or₁, i < x := fun x hx => hlt_q_all x (hsubr1 x hx)
          rw [mergeOdd_cons_left_lt hltr1]
          cases mergeOdd ol₁ or₁ <;> cases mergeOdd ol₂ or₂ <;> simp
        | cons k m₁' =>
          by_cases hki : k = i
          · subst k; dsimp only; rw [if_pos rfl]
            unfold oddBialgSum
            apply sumQ_congr; intro ⟨ol₁, ol₂, wl⟩ hsp
            apply sumQ_congr; intro ⟨or₁, or₂, wr⟩ hsq
            rcases splitOdd_mem_spec hq hsq with ⟨_, _, _, _, hsubr1, _⟩
            have hltr1 : ∀ x ∈ or₁, i < x := fun x hx => hlt_q_all x (hsubr1 x hx)
            dsimp only
            rw [mergeOdd_cons_left_lt hltr1, invCount_cons_left_lt hltr1]
            cases mergeOdd ol₁ or₁ <;> cases mergeOdd ol₂ or₂ <;> simp
          · dsimp only; rw [if_neg hki]
            apply sumQ_eq_zero; intro ⟨ol₁, ol₂, wl⟩ hsp
            apply sumQ_eq_zero; intro ⟨or₁, or₂, wr⟩ hsq
            rcases splitOdd_mem_spec hq hsq with ⟨_, _, _, _, hsubr1, _⟩
            have hltr1 : ∀ x ∈ or₁, i < x := fun x hx => hlt_q_all x (hsubr1 x hx)
            rw [mergeOdd_cons_left_lt hltr1]
            cases mergeOdd ol₁ or₁ <;> cases mergeOdd ol₂ or₂ <;> simp [Ne.symm hki]
      -- Branch B: i goes to ol₂
      have hB : sumQ (splitOdd ps) (fun t =>
          sumQ (splitOdd (j :: qs)) (fun u =>
            match mergeOdd t.1 u.1, mergeOdd (i :: t.2.1) u.2.1 with
            | some u₁, some u₂ =>
                if u₁ = m₁ ∧ u₂ = m₂ then
                  (signQ t.1.length * t.2.2) * u.2.2 * signQ (u.1.length * (i :: t.2.1).length) *
                  signQ (invCount t.1 u.1) * signQ (invCount (i :: t.2.1) u.2.1)
                else 0
            | _, _ => 0)) =
          match m₂ with
          | k :: m₂' => if k = i then signQ m₁.length * oddBialgSum ps (j :: qs) m₁ m₂' else 0
          | [] => 0 := by
        cases m₂ with
        | nil =>
          apply sumQ_eq_zero; intro ⟨ol₁, ol₂, wl⟩ hsp
          apply sumQ_eq_zero; intro ⟨or₁, or₂, wr⟩ hsq
          rcases splitOdd_mem_spec hq hsq with ⟨_, _, _, _, _, hsubr2⟩
          have hltr2 : ∀ x ∈ or₂, i < x := fun x hx => hlt_q_all x (hsubr2 x hx)
          rw [mergeOdd_cons_left_lt hltr2]
          cases mergeOdd ol₁ or₁ <;> cases mergeOdd ol₂ or₂ <;> simp
        | cons k m₂' =>
          by_cases hki : k = i
          · subst k; dsimp only; rw [if_pos rfl]
            unfold oddBialgSum
            rw [← sumQ_mul_left]
            apply sumQ_congr; intro ⟨ol₁, ol₂, wl⟩ hsp
            rcases splitOdd_mem_spec hps hsp with ⟨hol1, _, _, _, _, _⟩
            rw [← sumQ_mul_left]
            apply sumQ_congr; intro ⟨or₁, or₂, wr⟩ hsq
            rcases splitOdd_mem_spec hq hsq with ⟨hor1, _, _, _, _, hsubr2⟩
            have hltr2 : ∀ x ∈ or₂, i < x := fun x hx => hlt_q_all x (hsubr2 x hx)
            dsimp only
            rw [mergeOdd_cons_left_lt hltr2, invCount_cons_left_lt hltr2]
            cases hmo1 : mergeOdd ol₁ or₁ with
            | none => simp
            | some u₁ =>
              cases hmo2 : mergeOdd ol₂ or₂ with
              | none => simp
              | some u₂ =>
                simp only [Option.map_some, List.cons.injEq, true_and]
                by_cases hEq : u₁ = m₁ ∧ u₂ = m₂'
                · simp only [hEq, and_self, ↓reduceIte]
                  have hlen1 : m₁.length = ol₁.length + or₁.length :=
                    hEq.1 ▸ mergeOdd_length hol1 hor1 hmo1
                  have hmul_s : signQ (or₁.length * (ol₂.length + 1)) =
                      signQ or₁.length * signQ (or₁.length * ol₂.length) := by
                    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm, signQ_add]
                  rw [List.length_cons, hmul_s, hlen1, signQ_add]
                  set s1 := signQ ol₁.length
                  set s2 := signQ or₁.length
                  set base := wl * wr * signQ (or₁.length * ol₂.length) *
                    signQ (invCount ol₁ or₁) * signQ (invCount ol₂ or₂)
                  simp only [base, Rat.mul_assoc]
                  congr 1
                  rw [← Rat.mul_assoc wl wr, ← Rat.mul_assoc (wl * wr) s2,
                      Rat.mul_comm (wl * wr) s2, Rat.mul_assoc s2, Rat.mul_assoc wl]
                · simp [hEq]
          · dsimp only; rw [if_neg hki]
            apply sumQ_eq_zero; intro ⟨ol₁, ol₂, wl⟩ hsp
            apply sumQ_eq_zero; intro ⟨or₁, or₂, wr⟩ hsq
            rcases splitOdd_mem_spec hq hsq with ⟨_, _, _, _, _, hsubr2⟩
            have hltr2 : ∀ x ∈ or₂, i < x := fun x hx => hlt_q_all x (hsubr2 x hx)
            rw [mergeOdd_cons_left_lt hltr2]
            cases mergeOdd ol₁ or₁ <;> cases mergeOdd ol₂ or₂ <;> simp [Ne.symm hki]
      rw [hA, hB]
      -- Now match RHS!
      have hpq_eq : mergeOdd (i :: ps) (j :: qs) = (mergeOdd ps (j :: qs)).map (i :: ·) :=
        mergeOdd_cons_left_lt hlt_q_all
      have hinv_pq : invCount (i :: ps) (j :: qs) = invCount ps (j :: qs) :=
        invCount_cons_left_lt hlt_q_all
      rw [hpq_eq, hinv_pq]
      cases m₁ with
      | nil =>
        cases m₂ with
        | nil =>
          simp only [Rat.zero_add, mergeOdd_nil_left]
          cases mergeOdd ps (j :: qs) <;> simp
        | cons k₂ m₂' =>
          rcases isCanonOddB_cons.mp hm₂ with ⟨_, hm₂', hlt2⟩
          simp only [Rat.zero_add, mergeOdd_nil_left]
          by_cases hk2 : k₂ = i
          · subst k₂; rw [if_pos rfl]
            rw [oddBialgSum_eq_aux n ps (j :: qs) [] m₂' (by simp at hlen ⊢; omega) hps hq rfl hm₂']
            simp only [mergeOdd_nil_left, invCount_nil_left, List.length_nil, signQ, Nat.zero_mod, ↓reduceIte, Rat.one_mul, Rat.mul_one]
            cases mergeOdd ps (j :: qs) <;> simp
          · rw [if_neg hk2]
            cases mergeOdd ps (j :: qs) <;> simp [Ne.symm hk2]
      | cons k₁ m₁' =>
        rcases isCanonOddB_cons.mp hm₁ with ⟨_, hm₁', hlt1⟩
        cases m₂ with
        | nil =>
          simp only [Rat.add_zero, mergeOdd_nil_right]
          by_cases hk1 : k₁ = i
          · subst k₁; rw [if_pos rfl]
            rw [oddBialgSum_eq_aux n ps (j :: qs) m₁' [] (by simp at hlen ⊢; omega) hps hq hm₁' rfl]
            simp only [mergeOdd_nil_right, invCount_nil_right]
            cases mergeOdd ps (j :: qs) <;> simp
          · rw [if_neg hk1]
            cases mergeOdd ps (j :: qs) <;> simp [Ne.symm hk1]
        | cons k₂ m₂' =>
          rcases isCanonOddB_cons.mp hm₂ with ⟨_, hm₂', hlt2⟩
          by_cases hk1 : k₁ = i
          · subst k₁
            by_cases hk2 : k₂ = i
            · subst k₂
              -- Both m₁ and m₂ start with i: mergeOdd m₁ m₂ = none; both A and B are 0 because i ∈ m₂' or m₁' impossible?
              -- Wait: in A, m₂ starts with i, so oddBialgSum ps (j::qs) m₁' (i::m₂') = 0 because i ∉ ps, i ∉ j::qs!
              dsimp only; rw [if_pos rfl, if_pos rfl]
              rw [oddBialgSum_eq_aux n ps (j :: qs) m₁' (i :: m₂') (by simp at hlen ⊢; omega) hps hq hm₁' hm₂,
                  oddBialgSum_eq_aux n ps (j :: qs) (i :: m₁') m₂' (by simp at hlen ⊢; omega) hps hq hm₁ hm₂']
              have hmerge_none : mergeOdd (i :: m₁') (i :: m₂') = none := by simp [mergeOdd]
              rw [hmerge_none]
              have h1_zero : (match mergeOdd ps (j :: qs), mergeOdd m₁' (i :: m₂') with
                  | some pq, some m12 => if pq = m12 then signQ (invCount ps (j :: qs)) * signQ (invCount m₁' (i :: m₂')) else 0
                  | _, _ => 0) = 0 := by
                cases hpq : mergeOdd ps (j :: qs) with
                | none => rfl
                | some pq =>
                  rcases mergeOdd_some_spec hps hq hpq with ⟨_, _, hmem_pq⟩
                  cases hm12 : mergeOdd m₁' (i :: m₂') with
                  | none => rfl
                  | some m12 =>
                    rcases mergeOdd_some_spec hm₁' hm₂ hm12 with ⟨_, _, hmem_12⟩
                    have hne : pq ≠ m12 := by
                      intro hEq
                      have hi_in : i ∈ pq := hEq ▸ (hmem_12 i).mpr (Or.inr (List.Mem.head _))
                      rcases (hmem_pq i).mp hi_in with h1 | h2
                      · have := hltp i h1; omega
                      · have := hlt_q_all i h2; omega
                    simp [hne]
              have h2_zero : (match mergeOdd ps (j :: qs), mergeOdd (i :: m₁') m₂' with
                  | some pq, some m12 => if pq = m12 then signQ (invCount ps (j :: qs)) * signQ (invCount (i :: m₁') m₂') else 0
                  | _, _ => 0) = 0 := by
                cases hpq : mergeOdd ps (j :: qs) with
                | none => rfl
                | some pq =>
                  rcases mergeOdd_some_spec hps hq hpq with ⟨_, _, hmem_pq⟩
                  cases hm12 : mergeOdd (i :: m₁') m₂' with
                  | none => rfl
                  | some m12 =>
                    rcases mergeOdd_some_spec hm₁ hm₂' hm12 with ⟨_, _, hmem_12⟩
                    have hne : pq ≠ m12 := by
                      intro hEq
                      have hi_in : i ∈ pq := hEq ▸ (hmem_12 i).mpr (Or.inl (List.Mem.head _))
                      rcases (hmem_pq i).mp hi_in with h1 | h2
                      · have := hltp i h1; omega
                      · have := hlt_q_all i h2; omega
                    simp [hne]
              rw [h1_zero, h2_zero, Rat.mul_zero, Rat.add_zero]
              cases mergeOdd ps (j :: qs) <;> rfl
            · dsimp only; rw [if_pos rfl, if_neg hk2, Rat.add_zero]
              rw [oddBialgSum_eq_aux n ps (j :: qs) m₁' (k₂ :: m₂') (by simp at hlen ⊢; omega) hps hq hm₁' hm₂]
              by_cases hik2 : i < k₂
              · have hlt2_all : ∀ x ∈ k₂ :: m₂', i < x := fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · exact hik2
                  · exact Nat.lt_trans hik2 (hlt2 x hx')
                rw [mergeOdd_cons_left_lt hlt2_all, invCount_cons_left_lt hlt2_all]
                cases mergeOdd ps (j :: qs) <;> cases mergeOdd m₁' (k₂ :: m₂') <;> simp
              · -- k₂ < i: both sides are 0 because k₂ ∉ ps, k₂ ∉ j::qs
                have hk2i : k₂ < i := by omega
                have hlt_k2 : ∀ x ∈ i :: m₁', k₂ < x := fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · exact hk2i
                  · exact Nat.lt_trans hk2i (hlt1 x hx')
                rw [mergeOdd_cons_right_lt hlt_k2]
                cases hpq : mergeOdd ps (j :: qs) with
                | none => cases mergeOdd m₁' (k₂ :: m₂') <;> cases mergeOdd (i :: m₁') m₂' <;> simp
                | some pq =>
                  rcases mergeOdd_some_spec hps hq hpq with ⟨_, _, hmem_pq⟩
                  have hne_lhs : ∀ m12, mergeOdd m₁' (k₂ :: m₂') = some m12 → pq ≠ m12 := by
                    intro m12 hm12 hEq
                    rcases mergeOdd_some_spec hm₁' hm₂ hm12 with ⟨_, _, hmem_12⟩
                    have hk_in : k₂ ∈ pq := hEq ▸ (hmem_12 k₂).mpr (Or.inr (List.Mem.head _))
                    rcases (hmem_pq k₂).mp hk_in with h1 | h2
                    · have := hltp k₂ h1; omega
                    · have := hlt_q_all k₂ h2; omega
                  cases hm12 : mergeOdd m₁' (k₂ :: m₂') with
                  | none =>
                    cases mergeOdd (i :: m₁') m₂' <;> simp [Ne.symm hk2]
                  | some m12 =>
                    simp only [hne_lhs m12 hm12, ↓reduceIte]
                    cases mergeOdd (i :: m₁') m₂' <;> simp [Ne.symm hk2]
          · by_cases hk2 : k₂ = i
            · subst k₂
              dsimp only; rw [if_neg hk1, if_pos rfl, Rat.zero_add]
              rw [oddBialgSum_eq_aux n ps (j :: qs) (k₁ :: m₁') m₂' (by simp at hlen ⊢; omega) hps hq hm₁ hm₂']
              by_cases hik1 : i < k₁
              · have hlt1_all : ∀ x ∈ k₁ :: m₁', i < x := fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · exact hik1
                  · exact Nat.lt_trans hik1 (hlt1 x hx')
                rw [mergeOdd_cons_right_lt hlt1_all, invCount_cons_right_lt hlt1_all, signQ_add]
                cases mergeOdd ps (j :: qs) with
                | none => simp
                | some pq =>
                  cases mergeOdd (k₁ :: m₁') m₂' with
                  | none => simp
                  | some m12 =>
                    simp only [Option.map_some, List.cons.injEq, true_and]
                    by_cases hEq : pq = m12
                    · simp only [hEq, ↓reduceIte]
                      calc signQ (k₁ :: m₁').length * (signQ (invCount ps (j :: qs)) * signQ (invCount (k₁ :: m₁') m₂'))
                          = (signQ (k₁ :: m₁').length * signQ (invCount ps (j :: qs))) * signQ (invCount (k₁ :: m₁') m₂') :=
                            (Rat.mul_assoc _ _ _).symm
                        _ = (signQ (invCount ps (j :: qs)) * signQ (k₁ :: m₁').length) * signQ (invCount (k₁ :: m₁') m₂') := by
                            rw [Rat.mul_comm (signQ (k₁ :: m₁').length)]
                        _ = signQ (invCount ps (j :: qs)) * (signQ (k₁ :: m₁').length * signQ (invCount (k₁ :: m₁') m₂')) :=
                            Rat.mul_assoc _ _ _
                    · simp [hEq]
              · -- k₁ < i: both sides are 0!
                have hk1i : k₁ < i := by omega
                have hlt_k1 : ∀ x ∈ i :: m₂', k₁ < x := fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · exact hk1i
                  · exact Nat.lt_trans hk1i (hlt2 x hx')
                rw [mergeOdd_cons_left_lt hlt_k1]
                cases hpq : mergeOdd ps (j :: qs) with
                | none => simp
                | some pq =>
                  rcases mergeOdd_some_spec hps hq hpq with ⟨_, _, hmem_pq⟩
                  have hne_lhs : ∀ m12, mergeOdd (k₁ :: m₁') m₂' = some m12 → pq ≠ m12 := by
                    intro m12 hm12 hEq
                    rcases mergeOdd_some_spec hm₁ hm₂' hm12 with ⟨_, _, hmem_12⟩
                    have hk_in : k₁ ∈ pq := hEq ▸ (hmem_12 k₁).mpr (Or.inl (List.Mem.head _))
                    rcases (hmem_pq k₁).mp hk_in with h1 | h2
                    · have := hltp k₁ h1; omega
                    · have := hlt_q_all k₁ h2; omega
                  cases hm12 : mergeOdd (k₁ :: m₁') m₂' with
                  | none =>
                    rw [Rat.mul_zero]; cases mergeOdd m₁' (i :: m₂') <;> simp [Ne.symm hk1]
                  | some m12 =>
                    simp only [hne_lhs m12 hm12, ↓reduceIte, Rat.mul_zero]
                    cases mergeOdd m₁' (i :: m₂') <;> simp [Ne.symm hk1]
            · dsimp only; rw [if_neg hk1, if_neg hk2, Rat.add_zero]
              -- Neither k₁ nor k₂ is i, so mergeOdd (k₁::m₁') (k₂::m₂') never starts with i!
              cases hpq : mergeOdd ps (j :: qs) with
              | none => rfl
              | some pq =>
                cases hm12 : mergeOdd (k₁ :: m₁') (k₂ :: m₂') with
                | none => rfl
                | some m12 =>
                  simp only [Option.map_some]
                  have hne : i :: pq ≠ m12 := by
                    intro hEq
                    rcases mergeOdd_some_spec hm₁ hm₂ hm12 with ⟨_, _, hmem_12⟩
                    have hi_in : i ∈ m12 := hEq ▸ List.Mem.head _
                    rcases (hmem_12 i).mp hi_in with h1 | h2
                    · rcases List.mem_cons.mp h1 with rfl | h1'
                      · exact hk1 rfl
                      · -- k₁ < i implies k₁ ∈ m12 = i :: pq, so k₁ ∈ pq, contradicting i < pq!
                        have hk1_lt : k₁ < i := hlt1 i h1'
                        have hk1_in : k₁ ∈ i :: pq := hEq ▸ (hmem_12 k₁).mpr (Or.inl (List.Mem.head _))
                        rcases List.mem_cons.mp hk1_in with h | hk1_pq
                        · omega
                        · rcases ((mergeOdd_some_spec hps hq hpq).2.2 k₁).mp hk1_pq with hp1 | hq1
                          · have := hltp k₁ hp1; omega
                          · have := hlt_q_all k₁ hq1; omega
                    · rcases List.mem_cons.mp h2 with rfl | h2'
                      · exact hk2 rfl
                      · have hk2_lt : k₂ < i := hlt2 i h2'
                        have hk2_in : k₂ ∈ i :: pq := hEq ▸ (hmem_12 k₂).mpr (Or.inr (List.Mem.head _))
                        rcases List.mem_cons.mp hk2_in with h | hk2_pq
                        · omega
                        · rcases ((mergeOdd_some_spec hps hq hpq).2.2 k₂).mp hk2_pq with hp1 | hq1
                          · have := hltp k₂ hp1; omega
                          · have := hlt_q_all k₂ hq1; omega
                  simp [hne]
    · by_cases hji : j < i
      · -- Subcase j < i
        have hlt_p_all : ∀ x ∈ i :: ps, j < x := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hji
          · exact Nat.lt_trans hji (hltp x hx')
        unfold oddBialgSum
        rw [sumQ_swap]
        rw [show splitOdd (j :: qs) = (splitOdd qs).flatMap (fun (or₁, or₂, w) =>
            [(j :: or₁, or₂, w), (or₁, j :: or₂, signQ or₁.length * w)]) from rfl]
        simp only [sumQ_flatMap, sumQ_cons, sumQ_nil, Rat.add_zero]
        rw [sumQ_add]
        -- Branch A: j goes to or₁
        have hA : sumQ (splitOdd qs) (fun u =>
            sumQ (splitOdd (i :: ps)) (fun t =>
              match mergeOdd t.1 (j :: u.1), mergeOdd t.2.1 u.2.1 with
              | some u₁, some u₂ =>
                  if u₁ = m₁ ∧ u₂ = m₂ then
                    t.2.2 * u.2.2 * signQ ((j :: u.1).length * t.2.1.length) *
                    signQ (invCount t.1 (j :: u.1)) * signQ (invCount t.2.1 u.2.1)
                  else 0
              | _, _ => 0)) =
            match m₁ with
            | k :: m₁' => if k = j then signQ (i :: ps).length * oddBialgSum (i :: ps) qs m₁' m₂ else 0
            | [] => 0 := by
          cases m₁ with
          | nil =>
            apply sumQ_eq_zero; intro ⟨or₁, or₂, wr⟩ hsq
            apply sumQ_eq_zero; intro ⟨ol₁, ol₂, wl⟩ hsp
            rcases splitOdd_mem_spec hp hsp with ⟨_, _, _, _, hsubl1, _⟩
            have hltl1 : ∀ x ∈ ol₁, j < x := fun x hx => hlt_p_all x (hsubl1 x hx)
            rw [mergeOdd_cons_right_lt hltl1]
            cases mergeOdd ol₁ or₁ <;> cases mergeOdd ol₂ or₂ <;> simp
          | cons k m₁' =>
            by_cases hkj : k = j
            · subst k; dsimp only; rw [if_pos rfl]
              unfold oddBialgSum; conv_rhs => rw [sumQ_swap]; rw [← sumQ_mul_left]
              apply sumQ_congr; intro ⟨or₁, or₂, wr⟩ hsq
              rw [← sumQ_mul_left]
              apply sumQ_congr; intro ⟨ol₁, ol₂, wl⟩ hsp
              rcases splitOdd_mem_spec hp hsp with ⟨hol1, hol2, hmp, _, hsubl1, _⟩
              have hltl1 : ∀ x ∈ ol₁, j < x := fun x hx => hlt_p_all x (hsubl1 x hx)
              dsimp only
              rw [mergeOdd_cons_right_lt hltl1, invCount_cons_right_lt hltl1]
              cases hmo1 : mergeOdd ol₁ or₁ with
              | none => simp
              | some u₁ =>
                cases hmo2 : mergeOdd ol₂ or₂ with
                | none => simp
                | some u₂ =>
                  simp only [Option.map_some, List.cons.injEq, true_and]
                  by_cases hEq : u₁ = m₁' ∧ u₂ = m₂
                  · simp only [hEq, and_self, ↓reduceIte]
                    have hlenp : (i :: ps).length = ol₁.length + ol₂.length :=
                      mergeOdd_length hol1 hol2 hmp
                    have hmul_s : signQ ((or₁.length + 1) * ol₂.length) =
                        signQ ol₂.length * signQ (or₁.length * ol₂.length) := by
                      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm, signQ_add]
                    rw [List.length_cons, hmul_s, signQ_add, hlenp, signQ_add]
                    set s1 := signQ ol₁.length
                    set s2 := signQ ol₂.length
                    set w1 := wl * wr
                    set w2 := signQ (or₁.length * ol₂.length)
                    set w3 := signQ (invCount ol₁ or₁)
                    set w4 := signQ (invCount ol₂ or₂)
                    calc w1 * (s2 * w2) * (s1 * w3) * w4
                              = (s2 * (w1 * w2)) * (s1 * w3) * w4 := by
                                rw [← Rat.mul_assoc w1 s2, Rat.mul_comm w1 s2, Rat.mul_assoc s2 w1]
                            _ = (s2 * s1) * ((w1 * w2) * w3) * w4 := by
                                rw [Rat.mul_assoc s2, ← Rat.mul_assoc (w1 * w2) s1, Rat.mul_comm (w1 * w2) s1,
                                    Rat.mul_assoc s1 (w1 * w2), ← Rat.mul_assoc s2 s1]
                            _ = (s1 * s2) * (w1 * w2 * w3 * w4) := by
                                rw [Rat.mul_comm s2 s1, Rat.mul_assoc (s1 * s2)]
                  · simp [hEq]
            · dsimp only; rw [if_neg hkj]
              apply sumQ_eq_zero; intro ⟨or₁, or₂, wr⟩ hsq
              apply sumQ_eq_zero; intro ⟨ol₁, ol₂, wl⟩ hsp
              rcases splitOdd_mem_spec hp hsp with ⟨_, _, _, _, hsubl1, _⟩
              have hltl1 : ∀ x ∈ ol₁, j < x := fun x hx => hlt_p_all x (hsubl1 x hx)
              rw [mergeOdd_cons_right_lt hltl1]
              cases mergeOdd ol₁ or₁ <;> cases mergeOdd ol₂ or₂ <;> simp [Ne.symm hkj]
        -- Branch B: j goes to or₂
        have hB : sumQ (splitOdd qs) (fun u =>
            sumQ (splitOdd (i :: ps)) (fun t =>
              match mergeOdd t.1 u.1, mergeOdd t.2.1 (j :: u.2.1) with
              | some u₁, some u₂ =>
                  if u₁ = m₁ ∧ u₂ = m₂ then
                    t.2.2 * (signQ u.1.length * u.2.2) * signQ (u.1.length * t.2.1.length) *
                    signQ (invCount t.1 u.1) * signQ (invCount t.2.1 (j :: u.2.1))
                  else 0
              | _, _ => 0)) =
            match m₂ with
            | k :: m₂' => if k = j then signQ ((i :: ps).length + m₁.length) * oddBialgSum (i :: ps) qs m₁ m₂' else 0
            | [] => 0 := by
          cases m₂ with
          | nil =>
            apply sumQ_eq_zero; intro ⟨or₁, or₂, wr⟩ hsq
            apply sumQ_eq_zero; intro ⟨ol₁, ol₂, wl⟩ hsp
            rcases splitOdd_mem_spec hp hsp with ⟨_, _, _, _, _, hsubl2⟩
            have hltl2 : ∀ x ∈ ol₂, j < x := fun x hx => hlt_p_all x (hsubl2 x hx)
            rw [mergeOdd_cons_right_lt hltl2]
            cases mergeOdd ol₁ or₁ <;> cases mergeOdd ol₂ or₂ <;> simp
          | cons k m₂' =>
            by_cases hkj : k = j
            · subst k; dsimp only; rw [if_pos rfl]
              unfold oddBialgSum; conv_rhs => rw [sumQ_swap]; rw [← sumQ_mul_left]
              apply sumQ_congr; intro ⟨or₁, or₂, wr⟩ hsq
              rcases splitOdd_mem_spec hqs hsq with ⟨hor1, _, _, _, _, _⟩
              rw [← sumQ_mul_left]
              apply sumQ_congr; intro ⟨ol₁, ol₂, wl⟩ hsp
              rcases splitOdd_mem_spec hp hsp with ⟨hol1, hol2, hmp, _, _, hsubl2⟩
              have hltl2 : ∀ x ∈ ol₂, j < x := fun x hx => hlt_p_all x (hsubl2 x hx)
              dsimp only
              rw [mergeOdd_cons_right_lt hltl2, invCount_cons_right_lt hltl2]
              cases hmo1 : mergeOdd ol₁ or₁ with
              | none => simp
              | some u₁ =>
                cases hmo2 : mergeOdd ol₂ or₂ with
                | none => simp
                | some u₂ =>
                  simp only [Option.map_some, List.cons.injEq, true_and]
                  by_cases hEq : u₁ = m₁ ∧ u₂ = m₂'
                  · simp only [hEq, and_self, ↓reduceIte]
                    have hlenp : (i :: ps).length = ol₁.length + ol₂.length :=
                      mergeOdd_length hol1 hol2 hmp
                    have hlen1 : m₁.length = ol₁.length + or₁.length :=
                      hEq.1 ▸ mergeOdd_length hol1 hor1 hmo1
                    have hsign_eq : signQ ((i :: ps).length + m₁.length) = signQ or₁.length * signQ ol₂.length := by
                      rw [hlenp, hlen1]
                      have hmod : (ol₁.length + ol₂.length + (ol₁.length + or₁.length)) % 2 =
                          (or₁.length + ol₂.length) % 2 := by omega
                      rw [← signQ_add]; unfold signQ; rw [hmod]
                    rw [hsign_eq, signQ_add]
                    set s1 := signQ or₁.length
                    set s2 := signQ ol₂.length
                    set w2 := signQ (or₁.length * ol₂.length)
                    set w3 := signQ (invCount ol₁ or₁)
                    set w4 := signQ (invCount ol₂ or₂)
                    have h1 : wl * (s1 * wr) = s1 * (wl * wr) := by
                      rw [← Rat.mul_assoc, Rat.mul_comm wl s1, Rat.mul_assoc]
                    rw [h1]
                    set a := wl * wr * w2 * w3
                    calc s1 * (wl * wr) * w2 * w3 * (s2 * w4)
                        = (s1 * a) * (s2 * w4) := by simp only [a, Rat.mul_assoc]
                      _ = s1 * (a * (s2 * w4)) := Rat.mul_assoc _ _ _
                      _ = s1 * ((a * s2) * w4) := by rw [← Rat.mul_assoc a s2]
                      _ = s1 * ((s2 * a) * w4) := by rw [Rat.mul_comm a s2]
                      _ = (s1 * s2) * (a * w4) := by rw [Rat.mul_assoc s2 a, ← Rat.mul_assoc s1 s2]
                  · simp [hEq]
            · dsimp only; rw [if_neg hkj]
              apply sumQ_eq_zero; intro ⟨or₁, or₂, wr⟩ hsq
              apply sumQ_eq_zero; intro ⟨ol₁, ol₂, wl⟩ hsp
              rcases splitOdd_mem_spec hp hsp with ⟨_, _, _, _, _, hsubl2⟩
              have hltl2 : ∀ x ∈ ol₂, j < x := fun x hx => hlt_p_all x (hsubl2 x hx)
              rw [mergeOdd_cons_right_lt hltl2]
              cases mergeOdd ol₁ or₁ <;> cases mergeOdd ol₂ or₂ <;> simp [Ne.symm hkj]
        rw [hA, hB]
        have hpq_eq : mergeOdd (i :: ps) (j :: qs) = (mergeOdd (i :: ps) qs).map (j :: ·) :=
          mergeOdd_cons_right_lt hlt_p_all
        have hinv_pq : invCount (i :: ps) (j :: qs) = (i :: ps).length + invCount (i :: ps) qs :=
          invCount_cons_right_lt hlt_p_all
        rw [hpq_eq, hinv_pq, signQ_add]
        cases m₁ with
        | nil =>
          cases m₂ with
          | nil =>
            simp only [Rat.zero_add, mergeOdd_nil_left]
            cases mergeOdd (i :: ps) qs <;> simp
          | cons k₂ m₂' =>
            rcases isCanonOddB_cons.mp hm₂ with ⟨_, hm₂', _⟩
            simp only [Rat.zero_add, mergeOdd_nil_left]
            by_cases hk2 : k₂ = j
            · subst k₂; rw [if_pos rfl]
              rw [oddBialgSum_eq_aux n (i :: ps) qs [] m₂' (by simp at hlen ⊢; omega) hp hqs rfl hm₂']
              simp only [mergeOdd_nil_left, invCount_nil_left, List.length_nil]
              cases mergeOdd (i :: ps) qs with
              | none => simp
              | some pq =>
                simp only [Option.map_some, List.cons.injEq, true_and]
                by_cases hEq : pq = m₂'
                · simp only [hEq, ↓reduceIte]
                  rw [show signQ 0 = 1 from rfl, Rat.mul_one, Rat.mul_one, Rat.mul_one, ← signQ_add]
                · simp [hEq]
            · rw [if_neg hk2]
              cases mergeOdd (i :: ps) qs <;> simp [Ne.symm hk2]
        | cons k₁ m₁' =>
          rcases isCanonOddB_cons.mp hm₁ with ⟨_, hm₁', hlt1⟩
          cases m₂ with
          | nil =>
            simp only [Rat.add_zero, mergeOdd_nil_right]
            by_cases hk1 : k₁ = j
            · subst k₁; rw [if_pos rfl]
              rw [oddBialgSum_eq_aux n (i :: ps) qs m₁' [] (by simp at hlen ⊢; omega) hp hqs hm₁' rfl]
              simp only [mergeOdd_nil_right, invCount_nil_right]
              cases mergeOdd (i :: ps) qs with
              | none => simp
              | some pq =>
                simp only [Option.map_some, List.cons.injEq, true_and]
                by_cases hEq : pq = m₁'
                · simp only [hEq, ↓reduceIte]
                  rw [← Rat.mul_assoc, ← signQ_add]
                · simp [hEq]
            · rw [if_neg hk1]
              cases mergeOdd (i :: ps) qs <;> simp [Ne.symm hk1]
          | cons k₂ m₂' =>
            rcases isCanonOddB_cons.mp hm₂ with ⟨_, hm₂', hlt2⟩
            by_cases hk1 : k₁ = j
            · subst k₁
              by_cases hk2 : k₂ = j
              · subst k₂
                dsimp only; rw [if_pos rfl, if_pos rfl]
                rw [oddBialgSum_eq_aux n (i :: ps) qs m₁' (j :: m₂') (by simp at hlen ⊢; omega) hp hqs hm₁' hm₂,
                    oddBialgSum_eq_aux n (i :: ps) qs (j :: m₁') m₂' (by simp at hlen ⊢; omega) hp hqs hm₁ hm₂']
                have hmerge_none : mergeOdd (j :: m₁') (j :: m₂') = none := by simp [mergeOdd]
                rw [hmerge_none]
                have h1_zero : (match mergeOdd (i :: ps) qs, mergeOdd m₁' (j :: m₂') with
                    | some pq, some m12 => if pq = m12 then signQ (invCount (i :: ps) qs) * signQ (invCount m₁' (j :: m₂')) else 0
                    | _, _ => 0) = 0 := by
                  cases hpq : mergeOdd (i :: ps) qs with
                  | none => rfl
                  | some pq =>
                    rcases mergeOdd_some_spec hp hqs hpq with ⟨_, _, hmem_pq⟩
                    cases hm12 : mergeOdd m₁' (j :: m₂') with
                    | none => rfl
                    | some m12 =>
                      rcases mergeOdd_some_spec hm₁' hm₂ hm12 with ⟨_, _, hmem_12⟩
                      have hne : pq ≠ m12 := by
                        intro hEq
                        have hj_in : j ∈ pq := hEq ▸ (hmem_12 j).mpr (Or.inr (List.Mem.head _))
                        rcases (hmem_pq j).mp hj_in with h1 | h2
                        · have := hlt_p_all j h1; omega
                        · have := hltq j h2; omega
                      simp [hne]
                have h2_zero : (match mergeOdd (i :: ps) qs, mergeOdd (j :: m₁') m₂' with
                    | some pq, some m12 => if pq = m12 then signQ (invCount (i :: ps) qs) * signQ (invCount (j :: m₁') m₂') else 0
                    | _, _ => 0) = 0 := by
                  cases hpq : mergeOdd (i :: ps) qs with
                  | none => rfl
                  | some pq =>
                    rcases mergeOdd_some_spec hp hqs hpq with ⟨_, _, hmem_pq⟩
                    cases hm12 : mergeOdd (j :: m₁') m₂' with
                    | none => rfl
                    | some m12 =>
                      rcases mergeOdd_some_spec hm₁ hm₂' hm12 with ⟨_, _, hmem_12⟩
                      have hne : pq ≠ m12 := by
                        intro hEq
                        have hj_in : j ∈ pq := hEq ▸ (hmem_12 j).mpr (Or.inl (List.Mem.head _))
                        rcases (hmem_pq j).mp hj_in with h1 | h2
                        · have := hlt_p_all j h1; omega
                        · have := hltq j h2; omega
                      simp [hne]
                rw [h1_zero, h2_zero, Rat.mul_zero, Rat.mul_zero, Rat.add_zero]
                cases mergeOdd (i :: ps) qs <;> rfl
              · dsimp only; rw [if_pos rfl, if_neg hk2, Rat.add_zero]
                rw [oddBialgSum_eq_aux n (i :: ps) qs m₁' (k₂ :: m₂') (by simp at hlen ⊢; omega) hp hqs hm₁' hm₂]
                by_cases hjk2 : j < k₂
                · have hlt2_all : ∀ x ∈ k₂ :: m₂', j < x := fun x hx => by
                    rcases List.mem_cons.mp hx with rfl | hx'
                    · exact hjk2
                    · exact Nat.lt_trans hjk2 (hlt2 x hx')
                  rw [mergeOdd_cons_left_lt hlt2_all, invCount_cons_left_lt hlt2_all]
                  cases mergeOdd (i :: ps) qs with
                  | none => simp
                  | some pq =>
                    cases mergeOdd m₁' (k₂ :: m₂') with
                    | none => simp
                    | some m12 =>
                      simp only [Option.map_some, List.cons.injEq, true_and]
                      by_cases hEq : pq = m12
                      · simp only [hEq, ↓reduceIte]; rw [← Rat.mul_assoc, ← signQ_add]
                      · simp [hEq]
                · have hk2j : k₂ < j := by omega
                  have hlt_k2 : ∀ x ∈ j :: m₁', k₂ < x := fun x hx => by
                    rcases List.mem_cons.mp hx with rfl | hx'
                    · exact hk2j
                    · exact Nat.lt_trans hk2j (hlt1 x hx')
                  rw [mergeOdd_cons_right_lt hlt_k2]
                  cases hpq : mergeOdd (i :: ps) qs with
                  | none => simp
                  | some pq =>
                    rcases mergeOdd_some_spec hp hqs hpq with ⟨_, _, hmem_pq⟩
                    have hne_lhs : ∀ m12, mergeOdd m₁' (k₂ :: m₂') = some m12 → pq ≠ m12 := by
                      intro m12 hm12 hEq
                      rcases mergeOdd_some_spec hm₁' hm₂ hm12 with ⟨_, _, hmem_12⟩
                      have hk_in : k₂ ∈ pq := hEq ▸ (hmem_12 k₂).mpr (Or.inr (List.Mem.head _))
                      rcases (hmem_pq k₂).mp hk_in with h1 | h2
                      · have := hlt_p_all k₂ h1; omega
                      · have := hltq k₂ h2; omega
                    cases hm12 : mergeOdd m₁' (k₂ :: m₂') with
                    | none => rw [Rat.mul_zero]; cases mergeOdd (j :: m₁') m₂' <;> simp [Ne.symm hk2]
                    | some m12 =>
                      simp only [hne_lhs m12 hm12, ↓reduceIte, Rat.mul_zero]
                      cases mergeOdd (j :: m₁') m₂' <;> simp [Ne.symm hk2]
            · by_cases hk2 : k₂ = j
              · subst k₂
                dsimp only; rw [if_neg hk1, if_pos rfl, Rat.zero_add]
                rw [oddBialgSum_eq_aux n (i :: ps) qs (k₁ :: m₁') m₂' (by simp at hlen ⊢; omega) hp hqs hm₁ hm₂']
                by_cases hjk1 : j < k₁
                · have hlt1_all : ∀ x ∈ k₁ :: m₁', j < x := fun x hx => by
                    rcases List.mem_cons.mp hx with rfl | hx'
                    · exact hjk1
                    · exact Nat.lt_trans hjk1 (hlt1 x hx')
                  rw [mergeOdd_cons_right_lt hlt1_all, invCount_cons_right_lt hlt1_all, signQ_add, signQ_add]
                  cases mergeOdd (i :: ps) qs with
                  | none => simp
                  | some pq =>
                    cases mergeOdd (k₁ :: m₁') m₂' with
                    | none => simp
                    | some m12 =>
                      simp only [Option.map_some, List.cons.injEq, true_and]
                      by_cases hEq : pq = m12
                      · simp only [hEq, ↓reduceIte]
                        set a := signQ (i :: ps).length
                        set b := signQ (k₁ :: m₁').length
                        set c := signQ (invCount (i :: ps) qs)
                        set d := signQ (invCount (k₁ :: m₁') m₂')
                        calc a * b * (c * d) = a * (b * (c * d)) := Rat.mul_assoc _ _ _
                          _ = a * ((b * c) * d) := by rw [← Rat.mul_assoc b c]
                          _ = a * ((c * b) * d) := by rw [Rat.mul_comm b c]
                          _ = (a * c) * (b * d) := by rw [Rat.mul_assoc c b, ← Rat.mul_assoc a c]
                      · simp [hEq]
                · have hk1j : k₁ < j := by omega
                  have hlt_k1 : ∀ x ∈ j :: m₂', k₁ < x := fun x hx => by
                    rcases List.mem_cons.mp hx with rfl | hx'
                    · exact hk1j
                    · exact Nat.lt_trans hk1j (hlt2 x hx')
                  rw [mergeOdd_cons_left_lt hlt_k1]
                  cases hpq : mergeOdd (i :: ps) qs with
                  | none => simp
                  | some pq =>
                    rcases mergeOdd_some_spec hp hqs hpq with ⟨_, _, hmem_pq⟩
                    have hne_lhs : ∀ m12, mergeOdd (k₁ :: m₁') m₂' = some m12 → pq ≠ m12 := by
                      intro m12 hm12 hEq
                      rcases mergeOdd_some_spec hm₁ hm₂' hm12 with ⟨_, _, hmem_12⟩
                      have hk_in : k₁ ∈ pq := hEq ▸ (hmem_12 k₁).mpr (Or.inl (List.Mem.head _))
                      rcases (hmem_pq k₁).mp hk_in with h1 | h2
                      · have := hlt_p_all k₁ h1; omega
                      · have := hltq k₁ h2; omega
                    cases hm12 : mergeOdd (k₁ :: m₁') m₂' with
                    | none => rw [Rat.mul_zero]; cases mergeOdd m₁' (j :: m₂') <;> simp [Ne.symm hk1]
                    | some m12 =>
                      simp only [hne_lhs m12 hm12, ↓reduceIte, Rat.mul_zero]
                      cases mergeOdd m₁' (j :: m₂') <;> simp [Ne.symm hk1]
              · dsimp only; rw [if_neg hk1, if_neg hk2, Rat.add_zero]
                cases hpq : mergeOdd (i :: ps) qs with
                | none => rfl
                | some pq =>
                  cases hm12 : mergeOdd (k₁ :: m₁') (k₂ :: m₂') with
                  | none => rfl
                  | some m12 =>
                    simp only [Option.map_some]
                    have hne : j :: pq ≠ m12 := by
                      intro hEq
                      rcases mergeOdd_some_spec hm₁ hm₂ hm12 with ⟨_, _, hmem_12⟩
                      have hj_in : j ∈ m12 := hEq ▸ List.Mem.head _
                      rcases (hmem_12 j).mp hj_in with h1 | h2
                      · rcases List.mem_cons.mp h1 with rfl | h1'
                        · exact hk1 rfl
                        · have hk1_lt : k₁ < j := hlt1 j h1'
                          have hk1_in : k₁ ∈ j :: pq := hEq ▸ (hmem_12 k₁).mpr (Or.inl (List.Mem.head _))
                          rcases List.mem_cons.mp hk1_in with h | hk1_pq
                          · omega
                          · rcases ((mergeOdd_some_spec hp hqs hpq).2.2 k₁).mp hk1_pq with hp1 | hq1
                            · have := hlt_p_all k₁ hp1; omega
                            · have := hltq k₁ hq1; omega
                      · rcases List.mem_cons.mp h2 with rfl | h2'
                        · exact hk2 rfl
                        · have hk2_lt : k₂ < j := hlt2 j h2'
                          have hk2_in : k₂ ∈ j :: pq := hEq ▸ (hmem_12 k₂).mpr (Or.inr (List.Mem.head _))
                          rcases List.mem_cons.mp hk2_in with h | hk2_pq
                          · omega
                          · rcases ((mergeOdd_some_spec hp hqs hpq).2.2 k₂).mp hk2_pq with hp1 | hq1
                            · have := hlt_p_all k₂ hp1; omega
                            · have := hltq k₂ hq1; omega
                    simp [hne]
      · -- Subcase i = j: 4-branch term-by-term cancellation!
        have hij_eq : i = j := by omega
        subst hij_eq
        have hnone : mergeOdd (i :: ps) (i :: qs) = none := by simp [mergeOdd]
        rw [hnone]
        unfold oddBialgSum
        simp only [splitOdd, sumQ_flatMap, sumQ_cons, sumQ_nil, Rat.add_zero]
        apply sumQ_eq_zero; intro ⟨ol₁, ol₂, wl⟩ hsp
        rcases splitOdd_mem_spec hps hsp with ⟨_, _, _, _, hsubl1, hsubl2⟩
        have hltl1 : ∀ x ∈ ol₁, i < x := fun x hx => hltp x (hsubl1 x hx)
        have hltl2 : ∀ x ∈ ol₂, i < x := fun x hx => hltp x (hsubl2 x hx)
        rw [← sumQ_add]
        apply sumQ_eq_zero; intro ⟨or₁, or₂, wr⟩ hsq
        rcases splitOdd_mem_spec hqs hsq with ⟨_, _, _, _, hsubr1, hsubr2⟩
        have hltr1 : ∀ x ∈ or₁, i < x := fun x hx => hltq x (hsubr1 x hx)
        have hltr2 : ∀ x ∈ or₂, i < x := fun x hx => hltq x (hsubr2 x hx)
        dsimp only
        have hm11 : mergeOdd (i :: ol₁) (i :: or₁) = none := by simp [mergeOdd]
        have hm22 : mergeOdd (i :: ol₂) (i :: or₂) = none := by simp [mergeOdd]
        rw [hm11, hm22, mergeOdd_cons_left_lt hltr1, mergeOdd_cons_right_lt hltl2,
            mergeOdd_cons_right_lt hltl1, mergeOdd_cons_left_lt hltr2,
            invCount_cons_left_lt hltr1, invCount_cons_right_lt hltl2,
            invCount_cons_right_lt hltl1, invCount_cons_left_lt hltr2]
        simp only [Rat.zero_add]
        cases hmo1 : mergeOdd ol₁ or₁ with
        | none => simp
        | some u₁ =>
          cases hmo2 : mergeOdd ol₂ or₂ with
          | none => simp
          | some u₂ =>
            simp only [Option.map_some]
            by_cases hEq : i :: u₁ = m₁ ∧ i :: u₂ = m₂
            · simp only [hEq, and_self, ↓reduceIte]
              have hlen_mul : signQ ((i :: or₁).length * (i :: ol₂).length) =
                  (-1 : ℚ) * signQ or₁.length * signQ ol₂.length * signQ (or₁.length * ol₂.length) := by
                rw [List.length_cons, List.length_cons]
                have hexp : (or₁.length + 1) * (ol₂.length + 1) =
                    1 + or₁.length + ol₂.length + or₁.length * ol₂.length := by
                  rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
                rw [hexp, signQ_add, signQ_add, signQ_add]
                rfl
              rw [hlen_mul, signQ_add, signQ_add]
              set s_ol1 := signQ ol₁.length
              set s_ol2 := signQ ol₂.length
              set s_or1 := signQ or₁.length
              set s_k := signQ (or₁.length * ol₂.length)
              set s_i1 := signQ (invCount ol₁ or₁)
              set s_i2 := signQ (invCount ol₂ or₂)
              set base := wl * wr * s_k * s_i1 * s_i2
              have hB3 : wl * (s_or1 * wr) * s_k * s_i1 * (s_ol2 * s_i2) = (s_or1 * s_ol2) * base := by
                have h1 : wl * (s_or1 * wr) = s_or1 * (wl * wr) := by
                  rw [← Rat.mul_assoc, Rat.mul_comm wl s_or1, Rat.mul_assoc]
                rw [h1]
                set a := wl * wr * s_k * s_i1
                calc s_or1 * (wl * wr) * s_k * s_i1 * (s_ol2 * s_i2)
                    = (s_or1 * a) * (s_ol2 * s_i2) := by simp only [a, Rat.mul_assoc]
                  _ = (s_or1 * s_ol2) * (a * s_i2) := by
                      calc (s_or1 * a) * (s_ol2 * s_i2) = s_or1 * (a * (s_ol2 * s_i2)) := Rat.mul_assoc _ _ _
                        _ = s_or1 * ((a * s_ol2) * s_i2) := by rw [← Rat.mul_assoc a s_ol2]
                        _ = s_or1 * ((s_ol2 * a) * s_i2) := by rw [Rat.mul_comm a s_ol2]
                        _ = (s_or1 * s_ol2) * (a * s_i2) := by rw [Rat.mul_assoc s_ol2 a, ← Rat.mul_assoc s_or1 s_ol2]
              have hB4 : (s_ol1 * wl) * wr * ((-1 : ℚ) * s_or1 * s_ol2 * s_k) * (s_ol1 * s_i1) * s_i2 =
                  -((s_or1 * s_ol2) * base) := by
                have hsq : s_ol1 * s_ol1 = 1 := signQ_mul_self ol₁.length
                set c := s_or1 * s_ol2
                calc s_ol1 * wl * wr * (-1 * s_or1 * s_ol2 * s_k) * (s_ol1 * s_i1) * s_i2
                    = (s_ol1 * (wl * wr)) * ((-1 * c) * s_k) * (s_ol1 * s_i1) * s_i2 := by
                      simp only [c, Rat.mul_assoc]
                  _ = (-1 * c) * ((s_ol1 * s_ol1) * (wl * wr * s_k * s_i1 * s_i2)) := by
                      set p1 := wl * wr
                      set q1 := -1 * c
                      calc (s_ol1 * p1) * (q1 * s_k) * (s_ol1 * s_i1) * s_i2
                          = (s_ol1 * (p1 * (q1 * s_k))) * (s_ol1 * s_i1) * s_i2 := by rw [Rat.mul_assoc s_ol1 p1]
                        _ = (s_ol1 * (q1 * (p1 * s_k))) * (s_ol1 * s_i1) * s_i2 := by
                            rw [← Rat.mul_assoc p1 q1, Rat.mul_comm p1 q1, Rat.mul_assoc q1 p1]
                        _ = (q1 * (s_ol1 * (p1 * s_k))) * (s_ol1 * s_i1) * s_i2 := by
                            rw [← Rat.mul_assoc s_ol1 q1, Rat.mul_comm s_ol1 q1, Rat.mul_assoc q1 s_ol1]
                        _ = q1 * ((s_ol1 * (p1 * s_k)) * (s_ol1 * s_i1) * s_i2) := by
                            rw [Rat.mul_assoc q1, Rat.mul_assoc q1]
                        _ = q1 * ((s_ol1 * s_ol1) * (p1 * s_k * s_i1 * s_i2)) := by
                            congr 1
                            set r := p1 * s_k
                            calc (s_ol1 * r) * (s_ol1 * s_i1) * s_i2
                                = (s_ol1 * (r * (s_ol1 * s_i1))) * s_i2 := by rw [Rat.mul_assoc s_ol1 r]
                              _ = (s_ol1 * ((r * s_ol1) * s_i1)) * s_i2 := by rw [← Rat.mul_assoc r s_ol1]
                              _ = (s_ol1 * ((s_ol1 * r) * s_i1)) * s_i2 := by rw [Rat.mul_comm r s_ol1]
                              _ = (s_ol1 * s_ol1) * (r * s_i1 * s_i2) := by
                                  rw [Rat.mul_assoc s_ol1 r, ← Rat.mul_assoc s_ol1 s_ol1,
                                      Rat.mul_assoc (s_ol1 * s_ol1), Rat.mul_assoc r s_i1]
                  _ = (-1 * c) * base := by rw [hsq, Rat.one_mul]
                  _ = -(c * base) := by rw [Rat.mul_assoc, Rat.neg_mul, Rat.one_mul]
              rw [hB3, hB4, Rat.add_zero, Rat.add_neg_cancel]
            · simp [hEq]

private theorem oddBialgSum_eq {deg : Nat → Nat} {p q m₁ m₂ : List Nat}
    (hp : isCanonOddB deg p = true) (hq : isCanonOddB deg q = true)
    (hm₁ : isCanonOddB deg m₁ = true) (hm₂ : isCanonOddB deg m₂ = true) :
    oddBialgSum p q m₁ m₂ =
      match mergeOdd p q, mergeOdd m₁ m₂ with
      | some pq, some m12 =>
          if pq = m12 then signQ (invCount p q) * signQ (invCount m₁ m₂) else 0
      | _, _ => 0 :=
  oddBialgSum_eq_aux (p.length + q.length) p q m₁ m₂ rfl hp hq hm₁ hm₂

/-! #### Graded Bialgebra Axiom on Basis Monomials and All Valid Elements -/

private theorem symComul_add (deg : Nat → Nat) (x y : SymGr) :
    symComul deg (symAdd x y) = tensorAdd (symComul deg x) (symComul deg y) := by
  funext ⟨p, q⟩
  unfold symComul tensorAdd symAdd
  dsimp only
  split
  · cases mergeOdd p.odd q.odd with
    | none => simp
    | some os => dsimp only; rw [Rat.mul_add]
  · simp

private theorem symComul_smul (deg : Nat → Nat) (c : ℚ) (x : SymGr) :
    symComul deg (symSmul c x) = tensorSmul c (symComul deg x) := by
  funext ⟨p, q⟩
  unfold symComul tensorSmul symSmul
  dsimp only
  split
  · cases mergeOdd p.odd q.odd with
    | none => simp
    | some os =>
      calc _ * (c * x _) = (_ * c) * x _ := (Rat.mul_assoc _ _ _).symm
        _ = (c * _) * x _ := by rw [Rat.mul_comm _ c]
        _ = c * (_ * x _) := Rat.mul_assoc _ _ _
  · simp

private theorem symComul_zero (deg : Nat → Nat) :
    symComul deg (fun _ => 0) = fun _ => 0 := by
  funext ⟨p, q⟩; unfold symComul
  split
  · cases mergeOdd p.odd q.odd <;> simp
  · rfl

private theorem symComul_sum {α : Type} (deg : Nat → Nat) (l : List α) (f : α → SymGr) :
    symComul deg (symSum l f) = tensorSum l (fun a => symComul deg (f a)) := by
  induction l with
  | nil => exact symComul_zero deg
  | cons a as ih =>
    have h1 : symSum (a :: as) f = symAdd (f a) (symSum as f) := by
      funext m; exact sumQ_cons a as (fun z => f z m)
    have h2 : tensorSum (a :: as) (fun z => symComul deg (f z)) =
        tensorAdd (symComul deg (f a)) (tensorSum as (fun z => symComul deg (f z))) := by
      funext p; exact sumQ_cons a as (fun z => symComul deg (f z) p)
    rw [h1, h2, symComul_add, ih]

private theorem symMulTensor_add_left (deg : Nat → Nat) (t₁ t₂ u : SymGrTensor) :
    symMulTensor deg (tensorAdd t₁ t₂) u =
      tensorAdd (symMulTensor deg t₁ u) (symMulTensor deg t₂ u) := by
  funext ⟨p, q⟩
  unfold symMulTensor tensorAdd
  dsimp only
  by_cases hc : (isCanonMonB deg p && isCanonMonB deg q) = true
  · rw [if_pos hc, if_pos hc, if_pos hc]
    rw [← sumQ_add]; apply sumQ_congr; intro ⟨el₁, el₂⟩ _
    rw [← sumQ_add]; apply sumQ_congr; intro ⟨ol₁, ol₂, wl⟩ _
    rw [← sumQ_add]; apply sumQ_congr; intro ⟨er₁, er₂⟩ _
    rw [← sumQ_add]; apply sumQ_congr; intro ⟨or₁, or₂, wr⟩ _
    dsimp only; rw [Rat.mul_add, Rat.add_mul]
  · simp [hc]

private theorem symMulTensor_add_right (deg : Nat → Nat) (t u₁ u₂ : SymGrTensor) :
    symMulTensor deg t (tensorAdd u₁ u₂) =
      tensorAdd (symMulTensor deg t u₁) (symMulTensor deg t u₂) := by
  funext ⟨p, q⟩
  unfold symMulTensor tensorAdd
  dsimp only
  by_cases hc : (isCanonMonB deg p && isCanonMonB deg q) = true
  · rw [if_pos hc, if_pos hc, if_pos hc]
    rw [← sumQ_add]; apply sumQ_congr; intro ⟨el₁, el₂⟩ _
    rw [← sumQ_add]; apply sumQ_congr; intro ⟨ol₁, ol₂, wl⟩ _
    rw [← sumQ_add]; apply sumQ_congr; intro ⟨er₁, er₂⟩ _
    rw [← sumQ_add]; apply sumQ_congr; intro ⟨or₁, or₂, wr⟩ _
    dsimp only; rw [Rat.mul_add]
  · simp [hc]

private theorem symMulTensor_smul_left (deg : Nat → Nat) (c : ℚ) (t u : SymGrTensor) :
    symMulTensor deg (tensorSmul c t) u = tensorSmul c (symMulTensor deg t u) := by
  funext ⟨p, q⟩
  unfold symMulTensor tensorSmul
  dsimp only
  by_cases hc : (isCanonMonB deg p && isCanonMonB deg q) = true
  · rw [if_pos hc, if_pos hc]
    rw [← sumQ_mul_left]; apply sumQ_congr; intro ⟨el₁, el₂⟩ _
    rw [← sumQ_mul_left]; apply sumQ_congr; intro ⟨ol₁, ol₂, wl⟩ _
    rw [← sumQ_mul_left]; apply sumQ_congr; intro ⟨er₁, er₂⟩ _
    rw [← sumQ_mul_left]; apply sumQ_congr; intro ⟨or₁, or₂, wr⟩ _
    dsimp only
    set k := wl * wr * signQ (monDeg deg ⟨er₁, or₁⟩ * monDeg deg ⟨el₂, ol₂⟩)
    calc k * (c * t _) * u _ = (k * c * t _) * u _ := by rw [← Rat.mul_assoc k c]
      _ = (c * k * t _) * u _ := by rw [Rat.mul_comm k c]
      _ = c * (k * t _ * u _) := by rw [Rat.mul_assoc c k, Rat.mul_assoc c]
  · simp [hc]

private theorem symMulTensor_smul_right (deg : Nat → Nat) (c : ℚ) (t u : SymGrTensor) :
    symMulTensor deg t (tensorSmul c u) = tensorSmul c (symMulTensor deg t u) := by
  funext ⟨p, q⟩
  unfold symMulTensor tensorSmul
  dsimp only
  by_cases hc : (isCanonMonB deg p && isCanonMonB deg q) = true
  · rw [if_pos hc, if_pos hc]
    rw [← sumQ_mul_left]; apply sumQ_congr; intro ⟨el₁, el₂⟩ _
    rw [← sumQ_mul_left]; apply sumQ_congr; intro ⟨ol₁, ol₂, wl⟩ _
    rw [← sumQ_mul_left]; apply sumQ_congr; intro ⟨er₁, er₂⟩ _
    rw [← sumQ_mul_left]; apply sumQ_congr; intro ⟨or₁, or₂, wr⟩ _
    dsimp only
    set k := wl * wr * signQ (monDeg deg ⟨er₁, or₁⟩ * monDeg deg ⟨el₂, ol₂⟩) * t _
    calc k * (c * u _) = (k * c) * u _ := (Rat.mul_assoc _ _ _).symm
      _ = (c * k) * u _ := by rw [Rat.mul_comm k c]
      _ = c * (k * u _) := Rat.mul_assoc _ _ _
  · simp [hc]

private theorem symMulTensor_zero_left (deg : Nat → Nat) (u : SymGrTensor) :
    symMulTensor deg (fun _ => 0) u = fun _ => 0 := by
  funext ⟨p, q⟩; unfold symMulTensor
  split
  · apply sumQ_eq_zero; intro _ _
    apply sumQ_eq_zero; intro _ _
    apply sumQ_eq_zero; intro _ _
    apply sumQ_eq_zero; intro _ _
    simp
  · rfl

private theorem symMulTensor_zero_right (deg : Nat → Nat) (t : SymGrTensor) :
    symMulTensor deg t (fun _ => 0) = fun _ => 0 := by
  funext ⟨p, q⟩; unfold symMulTensor
  split
  · apply sumQ_eq_zero; intro _ _
    apply sumQ_eq_zero; intro _ _
    apply sumQ_eq_zero; intro _ _
    apply sumQ_eq_zero; intro _ _
    simp
  · rfl

private theorem symMulTensor_sum_left {α : Type} (deg : Nat → Nat) (l : List α)
    (f : α → SymGrTensor) (u : SymGrTensor) :
    symMulTensor deg (tensorSum l f) u = tensorSum l (fun a => symMulTensor deg (f a) u) := by
  induction l with
  | nil => exact symMulTensor_zero_left deg u
  | cons a as ih =>
    have h1 : tensorSum (a :: as) f = tensorAdd (f a) (tensorSum as f) := by
      funext p; exact sumQ_cons a as (fun z => f z p)
    have h2 : tensorSum (a :: as) (fun z => symMulTensor deg (f z) u) =
        tensorAdd (symMulTensor deg (f a) u) (tensorSum as (fun z => symMulTensor deg (f z) u)) := by
      funext p; exact sumQ_cons a as (fun z => symMulTensor deg (f z) u p)
    rw [h1, h2, symMulTensor_add_left, ih]

private theorem symMulTensor_sum_right {α : Type} (deg : Nat → Nat) (t : SymGrTensor)
    (l : List α) (f : α → SymGrTensor) :
    symMulTensor deg t (tensorSum l f) = tensorSum l (fun a => symMulTensor deg t (f a)) := by
  induction l with
  | nil => exact symMulTensor_zero_right deg t
  | cons a as ih =>
    have h1 : tensorSum (a :: as) f = tensorAdd (f a) (tensorSum as f) := by
      funext p; exact sumQ_cons a as (fun z => f z p)
    have h2 : tensorSum (a :: as) (fun z => symMulTensor deg t (f z)) =
        tensorAdd (symMulTensor deg t (f a)) (tensorSum as (fun z => symMulTensor deg t (f z))) := by
      funext p; exact sumQ_cons a as (fun z => symMulTensor deg t (f z) p)
    rw [h1, h2, symMulTensor_add_right, ih]

private theorem symComul_mul_single (deg : Nat → Nat) {m₁ m₂ : RawMon}
    (hm₁ : IsCanonMon deg m₁) (hm₂ : IsCanonMon deg m₂) :
    symComul deg (symMul deg (symSingle m₁ 1) (symSingle m₂ 1)) =
      symMulTensor deg (symComul deg (symSingle m₁ 1)) (symComul deg (symSingle m₂ 1)) := by
  rcases (isCanonMon_iff_pair deg m₁).mp hm₁ with ⟨he₁, ho₁⟩
  rcases (isCanonMon_iff_pair deg m₂).mp hm₂ with ⟨he₂, ho₂⟩
  funext ⟨p, q⟩
  by_cases hcpq : (isCanonMonB deg p && isCanonMonB deg q) = true
  · have hcp : IsCanonMon deg p := (Bool.and_eq_true _ _ ▸ hcpq).1
    have hcq : IsCanonMon deg q := (Bool.and_eq_true _ _ ▸ hcpq).2
    rcases (isCanonMon_iff_pair deg p).mp hcp with ⟨hep, hop⟩
    rcases (isCanonMon_iff_pair deg q).mp hcq with ⟨heq, hoq⟩
    -- Compute RHS = evenBialgSum p.even q.even m₁.even m₂.even * oddBialgSum p.odd q.odd m₁.odd m₂.odd
    have hrhs : symMulTensor deg (symComul deg (symSingle m₁ 1)) (symComul deg (symSingle m₂ 1)) (p, q) =
        evenBialgSum p.even q.even m₁.even m₂.even * oddBialgSum p.odd q.odd m₁.odd m₂.odd := by
      unfold symMulTensor
      rw [if_pos hcpq]
      unfold evenBialgSum oddBialgSum
      rw [← sumQ_mul_right]
      apply sumQ_congr; intro ⟨el₁, el₂⟩ hspe
      rcases splitEvenRaw_mem_spec hep hspe with ⟨hel1, hel2, _, _, _⟩
      dsimp only
      rw [sumQ_swap (splitOdd p.odd) (splitEvenRaw q.even), ← sumQ_mul_right]
      apply sumQ_congr; intro ⟨er₁, er₂⟩ hsqe
      rcases splitEvenRaw_mem_spec heq hsqe with ⟨her1, her2, _, _, _⟩
      dsimp only
      rw [← sumQ_mul_left]
      apply sumQ_congr; intro ⟨ol₁, ol₂, wl⟩ hspo
      rcases splitOdd_mem_spec hop hspo with ⟨hol1, hol2, _, _, _, _⟩
      dsimp only
      rw [← sumQ_mul_left]
      apply sumQ_congr; intro ⟨or₁, or₂, wr⟩ hsqo
      rcases splitOdd_mem_spec hoq hsqo with ⟨hor1, hor2, _, _, _, _⟩
      dsimp only
      have hc_a1 : isCanonMonB deg ⟨el₁, ol₁⟩ = true := (isCanonMon_iff_pair deg _).mpr ⟨hel1, hol1⟩
      have hc_b1 : isCanonMonB deg ⟨el₂, ol₂⟩ = true := (isCanonMon_iff_pair deg _).mpr ⟨hel2, hol2⟩
      have hc_a2 : isCanonMonB deg ⟨er₁, or₁⟩ = true := (isCanonMon_iff_pair deg _).mpr ⟨her1, hor1⟩
      have hc_b2 : isCanonMonB deg ⟨er₂, or₂⟩ = true := (isCanonMon_iff_pair deg _).mpr ⟨her2, hor2⟩
      simp only [symComul, hc_a1, hc_b1, hc_a2, hc_b2, Bool.and_self, ↓reduceIte]
      have hdeg_sign : signQ (monDeg deg ⟨er₁, or₁⟩ * monDeg deg ⟨el₂, ol₂⟩) =
          signQ (or₁.length * ol₂.length) := by
        have hd1 := monDeg_mod_two hc_a2
        have hd2 := monDeg_mod_two hc_b1
        unfold signQ
        rw [Nat.mul_mod, hd1, hd2, ← Nat.mul_mod]
      rw [hdeg_sign]
      cases hmo1 : mergeOdd ol₁ or₁ with
      | none => simp
      | some u₁ =>
        cases hmo2 : mergeOdd ol₂ or₂ with
        | none => simp
        | some u₂ =>
          dsimp only
          unfold symSingle
          have heq1 : (⟨mergeEven el₁ er₁, u₁⟩ : RawMon) = m₁ ↔ mergeEven el₁ er₁ = m₁.even ∧ u₁ = m₁.odd := by
            cases m₁; simp
          have heq2 : (⟨mergeEven el₂ er₂, u₂⟩ : RawMon) = m₂ ↔ mergeEven el₂ er₂ = m₂.even ∧ u₂ = m₂.odd := by
            cases m₂; simp
          simp only [heq1, heq2]
          by_cases hE : mergeEven el₁ er₁ = m₁.even ∧ mergeEven el₂ er₂ = m₂.even
          · by_cases hO : u₁ = m₁.odd ∧ u₂ = m₂.odd
            · simp only [hE.1, hE.2, hO.1, hO.2, and_self, ↓reduceIte, Rat.mul_one]
              set w := wl * wr * signQ (or₁.length * ol₂.length)
              set b1 := (binomEven el₁ er₁ : ℚ)
              set b2 := (binomEven el₂ er₂ : ℚ)
              set s1 := signQ (invCount ol₁ or₁)
              set s2 := signQ (invCount ol₂ or₂)
              calc w * (b1 * s1) * (b2 * s2)
                        = ((w * b1) * s1) * (b2 * s2) := by rw [← Rat.mul_assoc w b1]
                      _ = ((b1 * w) * s1) * (b2 * s2) := by rw [Rat.mul_comm w b1]
                      _ = (b1 * (w * s1)) * (b2 * s2) := by rw [Rat.mul_assoc b1 w]
                      _ = b1 * ((w * s1) * (b2 * s2)) := Rat.mul_assoc _ _ _
                      _ = b1 * (((w * s1) * b2) * s2) := by rw [← Rat.mul_assoc (w * s1) b2]
                      _ = b1 * ((b2 * (w * s1)) * s2) := by rw [Rat.mul_comm (w * s1) b2]
                      _ = (b1 * b2) * (w * s1 * s2) := by rw [Rat.mul_assoc b2, ← Rat.mul_assoc b1 b2]
            · have hf : ¬ ((mergeEven el₁ er₁ = m₁.even ∧ u₁ = m₁.odd) ∧
                  (mergeEven el₂ er₂ = m₂.even ∧ u₂ = m₂.odd)) := fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ => hO ⟨h1, h2⟩
              by_cases h1 : mergeEven el₁ er₁ = m₁.even ∧ u₁ = m₁.odd
              · have h2 : ¬ (mergeEven el₂ er₂ = m₂.even ∧ u₂ = m₂.odd) := fun h => hf ⟨h1, h⟩
                rw [if_pos h1, if_neg h2, if_neg hO]; simp
              · rw [if_neg h1, if_neg hO]; simp
          · have hf : ¬ ((mergeEven el₁ er₁ = m₁.even ∧ u₁ = m₁.odd) ∧
                (mergeEven el₂ er₂ = m₂.even ∧ u₂ = m₂.odd)) := fun ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ => hE ⟨h1, h2⟩
            by_cases h1 : mergeEven el₁ er₁ = m₁.even ∧ u₁ = m₁.odd
            · have h2 : ¬ (mergeEven el₂ er₂ = m₂.even ∧ u₂ = m₂.odd) := fun h => hf ⟨h1, h⟩
              rw [if_pos h1, if_neg h2, if_neg hE]; simp
            · rw [if_neg h1, if_neg hE]; simp
    rw [hrhs, evenBialgSum_eq hep heq he₁ he₂, oddBialgSum_eq hop hoq ho₁ ho₂]
    -- Compute LHS
    rw [symMul_single hm₁ hm₂]
    unfold symComul
    rw [if_pos hcpq]
    cases hmo12 : mergeOdd m₁.odd m₂.odd with
    | none =>
      cases mergeOdd p.odd q.odd <;> simp
    | some os12 =>
      cases hmopq : mergeOdd p.odd q.odd with
      | none => simp
      | some opq =>
        dsimp only
        unfold symSingle
        dsimp only
        have hEq_iff : (⟨mergeEven p.even q.even, opq⟩ : RawMon) = ⟨mergeEven m₁.even m₂.even, os12⟩ ↔
            mergeEven p.even q.even = mergeEven m₁.even m₂.even ∧ opq = os12 := by simp
        simp only [hEq_iff]
        by_cases hE : mergeEven p.even q.even = mergeEven m₁.even m₂.even
        · by_cases hO : opq = os12
          · simp [hE, hO, Rat.mul_assoc]
          · simp [hE, hO]
        · simp [hE]
  · unfold symComul symMulTensor
    rw [if_neg hcpq, if_neg hcpq]

private theorem symComul_mul_valid (deg : Nat → Nat) (x y : SymGr)
    (hx : IsValidSym deg x) (hy : IsValidSym deg y) :
    symComul deg (symMul deg x y) = symMulTensor deg (symComul deg x) (symComul deg y) := by
  rcases valid_canon_supp hx with ⟨sx, _, hcx, hxEq⟩
  rcases valid_canon_supp hy with ⟨sy, _, hcy, hyEq⟩
  rw [hxEq, hyEq]
  rw [symMul_sum_left, symComul_sum, symComul_sum, symMulTensor_sum_left]
  funext p
  apply sumQ_congr; intro m₁ hm₁
  dsimp only
  rw [symMul_smul_left, symComul_smul, symComul_smul, symMulTensor_smul_left]
  change (x m₁) * _ = (x m₁) * _
  congr 1
  rw [symMul_sum_right, symComul_sum, symComul_sum, symMulTensor_sum_right]
  apply sumQ_congr; intro m₂ hm₂
  dsimp only
  rw [symMul_smul_right, symComul_smul, symComul_smul, symMulTensor_smul_right]
  change (y m₂) * _ = (y m₂) * _
  congr 1
  exact congrFun (symComul_mul_single deg (hcx m₁ hm₁) (hcy m₂ hm₂)) p



/-! ## Section 4: Part 2 — Exact Characterization of Primitives -/

private theorem monWordLen_eq_zero_iff {deg : Nat → Nat} {m : RawMon}
    (hm : IsCanonMon deg m) : monWordLen m = 0 ↔ m = emptyMon := by
  rcases (isCanonMon_iff_pair deg m).mp hm with ⟨he, ho⟩
  constructor
  · intro h0
    cases m with
    | mk ev od =>
      unfold monWordLen at h0; dsimp only at h0
      have he0 : ev.foldr (fun p acc => p.2 + acc) 0 = 0 := by omega
      have ho0 : od.length = 0 := by omega
      have hod : od = [] := List.eq_nil_of_length_eq_zero ho0
      have hev : ev = [] := by
        cases ev with
        | nil => rfl
        | cons p ps =>
          rcases p with ⟨i, e⟩
          rcases isCanonEvenB_cons.mp he with ⟨_, he1, _, _⟩
          simp only [List.foldr_cons] at he0
          omega
      subst hev; subst hod; rfl
  · rintro rfl; rfl

private theorem monWordLen_eq_one_iff {deg : Nat → Nat} {m : RawMon}
    (hm : IsCanonMon deg m) : monWordLen m = 1 ↔ ∃ i : Nat, m = genMon deg i := by
  rcases (isCanonMon_iff_pair deg m).mp hm with ⟨he, ho⟩
  constructor
  · intro h1
    cases m with
    | mk ev od =>
      unfold monWordLen at h1
      cases ev with
      | nil =>
        simp only [List.foldr_nil, Nat.zero_add] at h1
        cases od with
        | nil => simp at h1
        | cons i os =>
          cases os with
          | nil =>
            rcases isCanonOddB_cons.mp ho with ⟨hdegi, _, _⟩
            refine ⟨i, ?_⟩
            unfold genMon
            have hne : ¬ (deg i % 2 = 0) := by omega
            simp [hne]
          | cons j os' => simp at h1
      | cons p ps =>
        rcases p with ⟨i, e⟩
        rcases isCanonEvenB_cons.mp he with ⟨hdegi, he1, hps, _⟩
        simp only [List.foldr_cons] at h1
        cases ps with
        | nil =>
          simp only [List.foldr_nil, Nat.add_zero] at h1
          cases od with
          | nil =>
            simp only [List.length_nil, Nat.add_zero] at h1
            subst h1
            refine ⟨i, ?_⟩
            unfold genMon
            simp [hdegi]
          | cons _ _ =>
            simp only [List.length_cons] at h1; omega
        | cons q qs =>
          rcases q with ⟨j, f⟩
          rcases isCanonEvenB_cons.mp hps with ⟨_, hf1, _, _⟩
          simp only [List.foldr_cons] at h1; omega
  · rintro ⟨i, rfl⟩
    unfold genMon monWordLen
    split <;> rfl

private theorem monWordLen_mergeEven (p q : List (Nat × Nat)) :
    (mergeEven p q).foldr (fun r acc => r.2 + acc) 0 =
      p.foldr (fun r acc => r.2 + acc) 0 + q.foldr (fun r acc => r.2 + acc) 0 := by
  match p, q with
  | [], q => simp [mergeEven_nil_left]
  | _ :: _, [] => simp [mergeEven_nil_right]
  | (i, e) :: ps, (j, f) :: qs =>
    unfold mergeEven
    split
    · simp only [List.foldr_cons]
      rw [monWordLen_mergeEven ps ((j, f) :: qs)]
      simp only [List.foldr_cons]; omega
    · split
      · simp only [List.foldr_cons]
        rw [monWordLen_mergeEven ((i, e) :: ps) qs]
        simp only [List.foldr_cons]; omega
      · simp only [List.foldr_cons]
        rw [monWordLen_mergeEven ps qs]; omega

private theorem symTensor_add_left (x₁ x₂ y : SymGr) :
    symTensor (symAdd x₁ x₂) y = tensorAdd (symTensor x₁ y) (symTensor x₂ y) := by
  funext ⟨p, q⟩; unfold symTensor symAdd tensorAdd; dsimp only; exact Rat.add_mul _ _ _

private theorem symTensor_add_right (x y₁ y₂ : SymGr) :
    symTensor x (symAdd y₁ y₂) = tensorAdd (symTensor x y₁) (symTensor x y₂) := by
  funext ⟨p, q⟩; unfold symTensor symAdd tensorAdd; dsimp only; exact Rat.mul_add _ _ _

private theorem symTensor_smul_left (c : ℚ) (x y : SymGr) :
    symTensor (symSmul c x) y = tensorSmul c (symTensor x y) := by
  funext ⟨p, q⟩; unfold symTensor symSmul tensorSmul; dsimp only; exact Rat.mul_assoc _ _ _

private theorem symTensor_smul_right (c : ℚ) (x y : SymGr) :
    symTensor x (symSmul c y) = tensorSmul c (symTensor x y) := by
  funext ⟨p, q⟩; unfold symTensor symSmul tensorSmul; dsimp only
  calc x p * (c * y q) = (x p * c) * y q := (Rat.mul_assoc _ _ _).symm
    _ = (c * x p) * y q := by rw [Rat.mul_comm (x p) c]
    _ = c * (x p * y q) := Rat.mul_assoc _ _ _

private theorem symTensor_zero_left (y : SymGr) :
    symTensor (fun _ => 0) y = fun _ => 0 := by
  funext ⟨p, q⟩; unfold symTensor; exact Rat.zero_mul _

private theorem symTensor_zero_right (x : SymGr) :
    symTensor x (fun _ => 0) = fun _ => 0 := by
  funext ⟨p, q⟩; unfold symTensor; exact Rat.mul_zero _

private theorem symComul_gen (deg : Nat → Nat) (i : Nat) :
    IsPrimitive deg (symGen deg i) := by
  unfold IsPrimitive
  funext ⟨p, q⟩
  unfold symComul tensorAdd symTensor symGen symOne symSingle
  dsimp only
  have hcg : IsCanonMon deg (genMon deg i) := isCanonMon_gen deg i
  have hne_ge : genMon deg i ≠ emptyMon := by
    intro h
    have h1 : monWordLen (genMon deg i) = 1 := (monWordLen_eq_one_iff hcg).mpr ⟨i, rfl⟩
    rw [h] at h1; simp [monWordLen, emptyMon] at h1
  by_cases hcpq : (isCanonMonB deg p && isCanonMonB deg q) = true
  · rw [if_pos hcpq]
    have hcp : IsCanonMon deg p := (Bool.and_eq_true _ _ ▸ hcpq).1
    have hcq : IsCanonMon deg q := (Bool.and_eq_true _ _ ▸ hcpq).2
    rcases (isCanonMon_iff_pair deg p).mp hcp with ⟨hep, hop⟩
    rcases (isCanonMon_iff_pair deg q).mp hcq with ⟨heq, hoq⟩
    cases hmo : mergeOdd p.odd q.odd with
    | none =>
      have hne1 : p ≠ genMon deg i ∨ q ≠ emptyMon := by
        by_cases hq0 : q = emptyMon
        · subst hq0; simp [emptyMon, mergeOdd_nil_right] at hmo
        · exact Or.inr hq0
      have hne2 : p ≠ emptyMon ∨ q ≠ genMon deg i := by
        by_cases hp0 : p = emptyMon
        · subst hp0; simp [emptyMon, mergeOdd_nil_left] at hmo
        · exact Or.inl hp0
      have h1 : (if p = genMon deg i then (1 : ℚ) else 0) * (if q = emptyMon then 1 else 0) = 0 := by
        rcases hne1 with h | h <;> simp [h]
      have h2 : (if p = emptyMon then (1 : ℚ) else 0) * (if q = genMon deg i then 1 else 0) = 0 := by
        rcases hne2 with h | h <;> simp [h]
      rw [h1, h2, Rat.add_zero]
    | some os =>
      dsimp only
      have hlen_sum : monWordLen ⟨mergeEven p.even q.even, os⟩ = monWordLen p + monWordLen q := by
        unfold monWordLen
        rw [monWordLen_mergeEven, mergeOdd_length hop hoq hmo]
        omega
      by_cases hEq : (⟨mergeEven p.even q.even, os⟩ : RawMon) = genMon deg i
      · rw [if_pos hEq, Rat.mul_one]
        have hlen1 : monWordLen p + monWordLen q = 1 := by
          rw [← hlen_sum, hEq]; exact (monWordLen_eq_one_iff hcg).mpr ⟨i, rfl⟩
        by_cases hp0 : monWordLen p = 0
        · have hpe : p = emptyMon := (monWordLen_eq_zero_iff hcp).mp hp0
          subst hpe
          have hqe : q = genMon deg i := by
            simp only [emptyMon, mergeOdd_nil_left, Option.some.injEq] at hmo
            simp only [emptyMon, mergeEven_nil_left, ← hmo] at hEq
            cases q; exact hEq
          subst hqe
          rw [if_neg hne_ge.symm, if_pos rfl]; simp [emptyMon, binomEven_nil_left, invCount_nil_left, signQ]
        · have hq0 : monWordLen q = 0 := by omega
          have hqe : q = emptyMon := (monWordLen_eq_zero_iff hcq).mp hq0
          subst hqe
          have hpe : p = genMon deg i := by
            simp only [emptyMon, mergeOdd_nil_right, Option.some.injEq] at hmo
            simp only [emptyMon, mergeEven_nil_right, ← hmo] at hEq
            cases p; exact hEq
          subst hpe
          rw [if_pos rfl, if_neg hne_ge]; simp [emptyMon, binomEven_nil_right, invCount_nil_right, signQ]
      · rw [if_neg hEq, Rat.mul_zero]
        have h1 : (if p = genMon deg i then (1 : ℚ) else 0) * (if q = emptyMon then 1 else 0) = 0 := by
          by_cases hp' : p = genMon deg i
          · by_cases hq' : q = emptyMon
            · subst hp'; subst hq'
              simp [emptyMon, mergeOdd_nil_right] at hmo
              subst hmo
              simp [emptyMon, mergeEven_nil_right] at hEq
            · simp [hq']
          · simp [hp']
        have h2 : (if p = emptyMon then (1 : ℚ) else 0) * (if q = genMon deg i then 1 else 0) = 0 := by
          by_cases hp' : p = emptyMon
          · by_cases hq' : q = genMon deg i
            · subst hp'; subst hq'
              simp [emptyMon, mergeOdd_nil_left] at hmo
              subst hmo
              simp [emptyMon, mergeEven_nil_left] at hEq
            · simp [hq']
          · simp [hp']
        rw [h1, h2, Rat.add_zero]
  · rw [if_neg hcpq]
    have hce : IsCanonMon deg emptyMon := isCanonMon_empty deg
    have h1 : (if p = genMon deg i then (1 : ℚ) else 0) * (if q = emptyMon then 1 else 0) = 0 := by
      by_cases hp' : p = genMon deg i
      · by_cases hq' : q = emptyMon
        · subst hp'; subst hq'
          exfalso; apply hcpq; simp [IsCanonMon] at hcg hce; simp [hcg, hce]
        · simp [hq']
      · simp [hp']
    have h2 : (if p = emptyMon then (1 : ℚ) else 0) * (if q = genMon deg i then 1 else 0) = 0 := by
      by_cases hp' : p = emptyMon
      · by_cases hq' : q = genMon deg i
        · subst hp'; subst hq'
          exfalso; apply hcpq; simp [IsCanonMon] at hcg hce; simp [hcg, hce]
        · simp [hq']
      · simp [hp']
    rw [h1, h2, Rat.add_zero]

private theorem isPrimitive_zero (deg : Nat → Nat) : IsPrimitive deg (fun _ => 0) := by
  unfold IsPrimitive
  rw [symComul_zero, symTensor_zero_left, symTensor_zero_right]
  funext p; unfold tensorAdd; exact (Rat.add_zero 0).symm

private theorem isPrimitive_add {deg : Nat → Nat} {x y : SymGr}
    (hx : IsPrimitive deg x) (hy : IsPrimitive deg y) : IsPrimitive deg (symAdd x y) := by
  unfold IsPrimitive at hx hy ⊢
  rw [symComul_add, hx, hy, symTensor_add_left, symTensor_add_right]
  funext p; unfold tensorAdd
  calc (symTensor x symOne p + symTensor symOne x p) + (symTensor y symOne p + symTensor symOne y p)
      = symTensor x symOne p + (symTensor symOne x p + (symTensor y symOne p + symTensor symOne y p)) := Rat.add_assoc _ _ _
    _ = symTensor x symOne p + ((symTensor symOne x p + symTensor y symOne p) + symTensor symOne y p) := by rw [← Rat.add_assoc (symTensor symOne x p)]
    _ = symTensor x symOne p + ((symTensor y symOne p + symTensor symOne x p) + symTensor symOne y p) := by rw [Rat.add_comm (symTensor symOne x p)]
    _ = (symTensor x symOne p + symTensor y symOne p) + (symTensor symOne x p + symTensor symOne y p) := by rw [Rat.add_assoc (symTensor y symOne p), ← Rat.add_assoc (symTensor x symOne p)]

private theorem isPrimitive_smul {deg : Nat → Nat} (c : ℚ) {x : SymGr}
    (hx : IsPrimitive deg x) : IsPrimitive deg (symSmul c x) := by
  unfold IsPrimitive at hx ⊢
  rw [symComul_smul, hx, symTensor_smul_left, symTensor_smul_right]
  funext p; unfold tensorSmul tensorAdd; exact Rat.mul_add _ _ _

private theorem isPrimitive_sum {α : Type} {deg : Nat → Nat} (l : List α) (f : α → SymGr)
    (hf : ∀ a ∈ l, IsPrimitive deg (f a)) : IsPrimitive deg (symSum l f) := by
  induction l with
  | nil => exact isPrimitive_zero deg
  | cons a as ih =>
    have h1 : symSum (a :: as) f = symAdd (f a) (symSum as f) := by
      funext m; exact sumQ_cons a as (fun z => f z m)
    rw [h1]
    exact isPrimitive_add (hf a (List.Mem.head _)) (ih fun b hb => hf b (List.Mem.tail _ hb))

private theorem binomEven_pos : ∀ (p q : List (Nat × Nat)), 1 ≤ binomEven p q
  | [], _ => by simp [binomEven]
  | _ :: _, [] => by simp [binomEven]
  | (i, e) :: ps, (j, f) :: qs => by
    unfold binomEven
    split
    · exact binomEven_pos ps ((j, f) :: qs)
    · split
      · exact binomEven_pos ((i, e) :: ps) qs
      · have h1 : 1 ≤ binom (e + f) e := binom_pos (e + f) e (Nat.le_add_right e f)
        have h2 : 1 ≤ binomEven ps qs := binomEven_pos ps qs
        exact Nat.mul_pos h1 h2

private theorem signQ_ne_zero (k : Nat) : signQ k ≠ 0 := by
  unfold signQ
  split <;> decide

private theorem natCast_ne_zero_of_pos {n : Nat} (h : 1 ≤ n) : (n : ℚ) ≠ 0 := by
  intro h0
  cases n with
  | zero => omega
  | succ k =>
    have hnum : (((k + 1 : Nat) : ℚ)).num = (0 : ℚ).num := congrArg Rat.num h0
    change ((k + 1 : Nat) : Int) = 0 at hnum
    omega

private theorem isPrimitive_iff (deg : Nat → Nat) (x : SymGr) (hx : IsValidSym deg x) :
    IsPrimitive deg x ↔ ∀ m : RawMon, x m ≠ 0 → monWordLen m = 1 := by
  constructor
  · intro hp m hxm
    have hm : IsCanonMon deg m := by by_contra hnc; exact hxm (hx.1 m hnc)
    rcases (isCanonMon_iff_pair deg m).mp hm with ⟨he, ho⟩
    by_cases h0 : monWordLen m = 0
    · exfalso
      have hme : m = emptyMon := (monWordLen_eq_zero_iff hm).mp h0
      subst hme
      have heval := congrFun hp (emptyMon, emptyMon)
      unfold symComul tensorAdd symTensor symOne symSingle at heval
      have hce : isCanonMonB deg { even := [], odd := [] } = true := isCanonMon_empty deg
      simp only [emptyMon, hce, Bool.and_self, ↓reduceIte, mergeOdd_nil_left, mergeEven_nil_left,
                 binomEven_nil_left, invCount_nil_left, signQ, Nat.zero_mod, Rat.mul_one] at heval
      have hxeq : x { even := [], odd := [] } = x { even := [], odd := [] } + x { even := [], odd := [] } := by
        simpa using heval
      have hz : x { even := [], odd := [] } = 0 := by
        have hsub : x { even := [], odd := [] } + -x { even := [], odd := [] } =
            (x { even := [], odd := [] } + x { even := [], odd := [] }) + -x { even := [], odd := [] } :=
          congrArg (· + -x { even := [], odd := [] }) hxeq
        rw [Rat.add_neg_cancel, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at hsub
        exact hsub.symm
      exact hxm hz
    · by_cases h1 : monWordLen m = 1
      · exact h1
      · exfalso
        have hge2 : 2 ≤ monWordLen m := by omega
        -- Construct an explicit nontrivial canonical split (m₁, m₂) of m
        have hsplit : ∃ m₁ m₂ : RawMon,
            IsCanonMon deg m₁ ∧ IsCanonMon deg m₂ ∧
            m₁ ≠ emptyMon ∧ m₂ ≠ emptyMon ∧
            mergeEven m₁.even m₂.even = m.even ∧
            mergeOdd m₁.odd m₂.odd = some m.odd := by
          cases m with
          | mk ev od =>
            cases ev with
            | nil =>
              cases od with
              | nil => simp [monWordLen] at hge2
              | cons i os =>
                cases os with
                | nil => simp [monWordLen] at hge2
                | cons j os' =>
                  rcases isCanonOddB_cons.mp ho with ⟨hdegi, hos, hlti⟩
                  refine ⟨⟨[], [i]⟩, ⟨[], j :: os'⟩, ?_, ?_, (by intro h; cases h), (by intro h; cases h), mergeEven_nil_left [], ?_⟩
                  · exact (isCanonMon_iff_pair deg _).mpr ⟨rfl, isCanonOddB_cons.mpr ⟨hdegi, rfl, fun _ h => nomatch h⟩⟩
                  · exact (isCanonMon_iff_pair deg _).mpr ⟨rfl, hos⟩
                  · have hij : i < j := hlti j (List.Mem.head _)
                    simp [mergeOdd, hij]
            | cons p ps =>
              rcases p with ⟨i, e⟩
              rcases isCanonEvenB_cons.mp he with ⟨hdegi, he1, hps, hlti⟩
              by_cases he2 : 2 ≤ e
              · refine ⟨⟨[(i, 1)], []⟩, ⟨(i, e - 1) :: ps, od⟩, ?_, ?_, (by intro h; cases h), (by intro h; cases h), ?_, ?_⟩
                · exact (isCanonMon_iff_pair deg _).mpr ⟨isCanonEvenB_cons.mpr ⟨hdegi, Nat.le_refl 1, rfl, fun _ h => nomatch h⟩, rfl⟩
                · exact (isCanonMon_iff_pair deg _).mpr ⟨isCanonEvenB_cons.mpr ⟨hdegi, by omega, hps, hlti⟩, ho⟩
                · simp only [mergeEven, Nat.lt_irrefl, ↓reduceIte, mergeEven_nil_left]
                  congr 1; congr 1; omega
                · exact mergeOdd_nil_left od
              · have heq1 : e = 1 := by omega
                subst heq1
                have hne2 : (⟨ps, od⟩ : RawMon) ≠ emptyMon := by
                  intro hEq
                  have hps_nil : ps = [] := congrArg RawMon.even hEq
                  have hod_nil : od = [] := congrArg RawMon.odd hEq
                  subst hps_nil; subst hod_nil
                  simp [monWordLen] at hge2
                refine ⟨⟨[(i, 1)], []⟩, ⟨ps, od⟩, ?_, ?_, (by intro h; cases h), hne2, ?_, mergeOdd_nil_left od⟩
                · exact (isCanonMon_iff_pair deg _).mpr ⟨isCanonEvenB_cons.mpr ⟨hdegi, Nat.le_refl 1, rfl, fun _ h => nomatch h⟩, rfl⟩
                · exact (isCanonMon_iff_pair deg _).mpr ⟨hps, ho⟩
                · cases ps with
                  | nil => exact mergeEven_nil_right [(i, 1)]
                  | cons q qs =>
                    rcases q with ⟨j, f⟩
                    have hij : i < j := hlti (j, f) (List.Mem.head _)
                    simp [mergeEven, hij, mergeEven_nil_left]
        rcases hsplit with ⟨m₁, m₂, hm₁, hm₂, hne1, hne2, hme, hmo⟩
        have heval := congrFun hp (m₁, m₂)
        unfold symComul tensorAdd symTensor symOne symSingle at heval
        have hc12 : (isCanonMonB deg m₁ && isCanonMonB deg m₂) = true := by
          simp [IsCanonMon] at hm₁ hm₂; simp [hm₁, hm₂]
        simp only [hc12, ↓reduceIte, hmo, hme, hne1, hne2, Rat.mul_zero, Rat.zero_mul, Rat.add_zero] at heval
        have hmeq : (⟨m.even, m.odd⟩ : RawMon) = m := by cases m; rfl
        rw [hmeq] at heval
        have hb_ne : (binomEven m₁.even m₂.even : ℚ) ≠ 0 :=
          natCast_ne_zero_of_pos (binomEven_pos m₁.even m₂.even)
        have hs_ne : signQ (invCount m₁.odd m₂.odd) ≠ 0 := signQ_ne_zero _
        have hcoeff_ne : (binomEven m₁.even m₂.even : ℚ) * signQ (invCount m₁.odd m₂.odd) ≠ 0 := by
          intro hc0
          rcases (Rat.mul_eq_zero.mp hc0) with h | h
          · exact hb_ne h
          · exact hs_ne h
        rcases Rat.mul_eq_zero.mp heval with h | h
        · exact hcoeff_ne h
        · exact hxm h
  · intro h1
    rcases valid_canon_supp hx with ⟨s, _, hcs, hxEq⟩
    rw [hxEq]
    apply isPrimitive_sum
    intro m hm
    by_cases hxm : x m = 0
    · have hz : symSmul (x m) (symSingle m 1) = fun _ => 0 := by
        funext m'; unfold symSmul; rw [hxm, Rat.zero_mul]
      rw [hz]; exact isPrimitive_zero deg
    · rcases (monWordLen_eq_one_iff (hcs m hm)).mp (h1 m hxm) with ⟨i, rfl⟩
      exact isPrimitive_smul (x (genMon deg i)) (symComul_gen deg i)

/-! ## Section 5A: Part 4 — `scaleWeight` Hopf Endomorphism & Eigenvalue Formula -/


private theorem evenWeight_mergeEven (wt : Nat → Nat) (p q : List (Nat × Nat)) :
    (mergeEven p q).foldr (fun r acc => r.2 * wt r.1 + acc) 0 =
      p.foldr (fun r acc => r.2 * wt r.1 + acc) 0 + q.foldr (fun r acc => r.2 * wt r.1 + acc) 0 := by
  match p, q with
  | [], q => simp [mergeEven_nil_left]
  | _ :: _, [] => simp [mergeEven_nil_right]
  | (i, e) :: ps, (j, f) :: qs =>
    unfold mergeEven
    split
    · simp only [List.foldr_cons]
      rw [evenWeight_mergeEven wt ps ((j, f) :: qs)]
      simp only [List.foldr_cons]; omega
    · split
      · simp only [List.foldr_cons]
        rw [evenWeight_mergeEven wt ((i, e) :: ps) qs]
        simp only [List.foldr_cons]; omega
      · have hij : i = j := by omega
        subst hij
        simp only [List.foldr_cons]
        rw [evenWeight_mergeEven wt ps qs]
        have hmul : (e + f) * wt i = e * wt i + f * wt i := Nat.add_mul e f (wt i)
        omega

private theorem oddWeight_mergeOdd (wt : Nat → Nat) :
    ∀ (p q r : List Nat), mergeOdd p q = some r →
      r.foldr (fun i acc => wt i + acc) 0 =
        p.foldr (fun i acc => wt i + acc) 0 + q.foldr (fun i acc => wt i + acc) 0
  | [], q, r, hm => by
    rw [mergeOdd_nil_left, Option.some.injEq] at hm; subst hm; simp
  | i :: ps, [], r, hm => by
    rw [mergeOdd_nil_right, Option.some.injEq] at hm; subst hm; simp
  | i :: ps, j :: qs, r, hm => by
    unfold mergeOdd at hm
    split at hm
    · cases h1 : mergeOdd ps (j :: qs) with
      | none => rw [h1] at hm; cases hm
      | some rs =>
        rw [h1, Option.map_some, Option.some.injEq] at hm; subst hm
        simp only [List.foldr_cons]
        rw [oddWeight_mergeOdd wt ps (j :: qs) rs h1]
        simp only [List.foldr_cons]; omega
    · split at hm
      · cases h1 : mergeOdd (i :: ps) qs with
        | none => rw [h1] at hm; cases hm
        | some rs =>
          rw [h1, Option.map_some, Option.some.injEq] at hm; subst hm
          simp only [List.foldr_cons]
          rw [oddWeight_mergeOdd wt (i :: ps) qs rs h1]
          simp only [List.foldr_cons]; omega
      · cases hm

private theorem monWeight_merge {wt : Nat → Nat} {m₁ m₂ m : RawMon}
    (hme : mergeEven m₁.even m₂.even = m.even)
    (hmo : mergeOdd m₁.odd m₂.odd = some m.odd) :
    monWeight wt m = monWeight wt m₁ + monWeight wt m₂ := by
  unfold monWeight
  have he := evenWeight_mergeEven wt m₁.even m₂.even
  rw [hme] at he
  have ho := oddWeight_mergeOdd wt m₁.odd m₂.odd m.odd hmo
  rw [he, ho]; omega

private theorem monWeight_gen (deg wt : Nat → Nat) (i : Nat) :
    monWeight wt (genMon deg i) = wt i := by
  unfold genMon monWeight
  split <;> simp

private theorem scaleWeight_single (wt : Nat → Nat) (c : ℚ) (m : RawMon) :
    scaleWeight wt c (symSingle m 1) = symSmul (ratPow c (monWeight wt m)) (symSingle m 1) := by
  funext m'
  unfold scaleWeight symSmul symSingle
  by_cases h : m' = m
  · subst h; simp
  · simp [h]

private theorem scaleWeight_gen (deg wt : Nat → Nat) (c : ℚ) (i : Nat) :
    scaleWeight wt c (symGen deg i) = symSmul (ratPow c (wt i)) (symGen deg i) := by
  unfold symGen
  rw [scaleWeight_single, monWeight_gen]

private theorem symComul_single_eq_tensorSum (deg : Nat → Nat) {m : RawMon}
    (hm : IsCanonMon deg m) :
    symComul deg (symSingle m 1) =
      tensorSum (splitEvenBinom m.even) fun (el, er, we) =>
        tensorSum (splitOdd m.odd) fun (ol, or_, wo) =>
          tensorSmul (we * wo) (symTensor (symSingle ⟨el, ol⟩ 1) (symSingle ⟨er, or_⟩ 1)) := by
  rcases (isCanonMon_iff_pair deg m).mp hm with ⟨hem, hom⟩
  funext ⟨p, q⟩
  unfold tensorSum tensorSmul symTensor
  have hpull : (sumQ (splitEvenBinom m.even) fun x =>
      sumQ (splitOdd m.odd) fun y =>
        x.2.2 * y.2.2 * (symSingle { even := x.1, odd := y.1 } 1 p * symSingle { even := x.2.1, odd := y.2.1 } 1 q)) =
      sumQ (splitEvenBinom m.even) fun x =>
        x.2.2 * sumQ (splitOdd m.odd) fun y =>
          y.2.2 * (symSingle { even := x.1, odd := y.1 } 1 p * symSingle { even := x.2.1, odd := y.2.1 } 1 q) := by
    apply sumQ_congr; intro ⟨el, er, we⟩ _
    rw [← sumQ_mul_left]
    apply sumQ_congr; intro ⟨ol, or_, wo⟩ _
    dsimp only; exact Rat.mul_assoc _ _ _
  rw [hpull]
  rw [sumQ_splitEvenBinom hem (fun el er =>
    sumQ (splitOdd m.odd) fun y =>
      y.2.2 * (symSingle { even := el, odd := y.1 } 1 p * symSingle { even := er, odd := y.2.1 } 1 q))]
  have hpush : (sumQ (splitEvenRaw m.even) fun x =>
      (binomEven x.1 x.2 : ℚ) * sumQ (splitOdd m.odd) fun y =>
        y.2.2 * (symSingle { even := x.1, odd := y.1 } 1 p * symSingle { even := x.2, odd := y.2.1 } 1 q)) =
      sumQ (splitEvenRaw m.even) fun x =>
        sumQ (splitOdd m.odd) fun y =>
          (binomEven x.1 x.2 : ℚ) * y.2.2 *
            (symSingle { even := x.1, odd := y.1 } 1 p * symSingle { even := x.2, odd := y.2.1 } 1 q) := by
    apply sumQ_congr; intro ⟨el, er⟩ _
    rw [← sumQ_mul_left]
    apply sumQ_congr; intro ⟨ol, or_, wo⟩ _
    dsimp only; exact (Rat.mul_assoc _ _ _).symm
  rw [hpush]
  unfold symComul symSingle
  dsimp only
  by_cases hcpq : (isCanonMonB deg p && isCanonMonB deg q) = true
  · rw [if_pos hcpq]
    have hcp : IsCanonMon deg p := (Bool.and_eq_true _ _ ▸ hcpq).1
    have hcq : IsCanonMon deg q := (Bool.and_eq_true _ _ ▸ hcpq).2
    rcases (isCanonMon_iff_pair deg p).mp hcp with ⟨hep, hop⟩
    rcases (isCanonMon_iff_pair deg q).mp hcq with ⟨heq, hoq⟩
    cases hmo : mergeOdd p.odd q.odd with
    | none =>
      symm
      apply sumQ_eq_zero; intro ⟨el, er⟩ hse
      apply sumQ_eq_zero; intro ⟨ol, or_, wo⟩ hso
      rcases splitOdd_mem_spec hom hso with ⟨_, _, hm_o, _, _, _⟩
      by_cases hpq : (⟨el, ol⟩ : RawMon) = p ∧ (⟨er, or_⟩ : RawMon) = q
      · rcases hpq with ⟨h1, h2⟩
        have ho1 : ol = p.odd := congrArg RawMon.odd h1
        have ho2 : or_ = q.odd := congrArg RawMon.odd h2
        rw [ho1, ho2, hmo] at hm_o; cases hm_o
      · by_cases h1 : (⟨el, ol⟩ : RawMon) = p
        · have h2 : (⟨er, or_⟩ : RawMon) ≠ q := fun h => hpq ⟨h1, h⟩
          simp [Ne.symm h2]
        · simp [Ne.symm h1]
    | some os =>
      dsimp only
      by_cases hEq : (⟨mergeEven p.even q.even, os⟩ : RawMon) = m
      · rw [if_pos hEq, Rat.mul_one]
        have hme : mergeEven p.even q.even = m.even := congrArg RawMon.even hEq
        have hos : os = m.odd := congrArg RawMon.odd hEq
        subst hos
        have hmem_e : (p.even, q.even) ∈ splitEvenRaw m.even := splitEvenRaw_complete hep heq hme
        have hmem_o : (p.odd, q.odd, signQ (invCount p.odd q.odd)) ∈ splitOdd m.odd :=
          splitOdd_complete hop hoq hmo
        symm
        rw [sumQ_eq_single_of_nodup (splitEvenRaw_nodup hem) hmem_e]
        · rw [sumQ_eq_single_of_nodup (splitOdd_nodup hom) hmem_o]
          · simp
          · intro ⟨ol, or_, wo⟩ hso hne
            rcases splitOdd_mem_spec hom hso with ⟨_, _, _, hwo, _, _⟩
            by_cases ho12 : ol = p.odd ∧ or_ = q.odd
            · rcases ho12 with ⟨rfl, rfl⟩; rw [hwo] at hne; exact absurd rfl hne
            · have : ¬ ((⟨p.even, ol⟩ : RawMon) = p ∧ (⟨q.even, or_⟩ : RawMon) = q) := fun ⟨h1, h2⟩ =>
                ho12 ⟨congrArg RawMon.odd h1, congrArg RawMon.odd h2⟩
              by_cases h1 : (⟨p.even, ol⟩ : RawMon) = p
              · have h2 : (⟨q.even, or_⟩ : RawMon) ≠ q := fun h => this ⟨h1, h⟩
                simp [Ne.symm h2]
              · simp [Ne.symm h1]
        · intro ⟨el, er⟩ _ hne
          apply sumQ_eq_zero; intro ⟨ol, or_, wo⟩ _
          have : ¬ ((⟨el, ol⟩ : RawMon) = p ∧ (⟨er, or_⟩ : RawMon) = q) := fun ⟨h1, h2⟩ =>
            hne (Prod.ext (congrArg RawMon.even h1) (congrArg RawMon.even h2))
          by_cases h1 : (⟨el, ol⟩ : RawMon) = p
          · have h2 : (⟨er, or_⟩ : RawMon) ≠ q := fun h => this ⟨h1, h⟩
            simp [Ne.symm h2]
          · simp [Ne.symm h1]
      · rw [if_neg hEq, Rat.mul_zero]
        symm
        apply sumQ_eq_zero; intro ⟨el, er⟩ hse
        rcases splitEvenRaw_mem_spec hem hse with ⟨_, _, hme, _, _⟩
        apply sumQ_eq_zero; intro ⟨ol, or_, wo⟩ hso
        rcases splitOdd_mem_spec hom hso with ⟨_, _, hm_o, _, _, _⟩
        have hfalse : ¬ ((⟨el, ol⟩ : RawMon) = p ∧ (⟨er, or_⟩ : RawMon) = q) := by
          rintro ⟨h1, h2⟩
          have he1 : el = p.even := congrArg RawMon.even h1
          have he2 : er = q.even := congrArg RawMon.even h2
          have ho1 : ol = p.odd := congrArg RawMon.odd h1
          have ho2 : or_ = q.odd := congrArg RawMon.odd h2
          rw [ho1, ho2, hmo, Option.some.injEq] at hm_o
          apply hEq
          cases m; simp only [RawMon.mk.injEq] at hme hm_o ⊢
          exact ⟨he1 ▸ he2 ▸ hme, hm_o⟩
        by_cases h1 : (⟨el, ol⟩ : RawMon) = p
        · have h2 : (⟨er, or_⟩ : RawMon) ≠ q := fun h => hfalse ⟨h1, h⟩
          simp [Ne.symm h2]
        · simp [Ne.symm h1]
  · rw [if_neg hcpq]
    symm
    apply sumQ_eq_zero; intro ⟨el, er⟩ hse
    rcases splitEvenRaw_mem_spec hem hse with ⟨hel, her, _, _, _⟩
    apply sumQ_eq_zero; intro ⟨ol, or_, wo⟩ hso
    rcases splitOdd_mem_spec hom hso with ⟨hol, hor, _, _, _, _⟩
    have hfalse : ¬ ((⟨el, ol⟩ : RawMon) = p ∧ (⟨er, or_⟩ : RawMon) = q) := by
      rintro ⟨h1, h2⟩
      apply hcpq
      have hcp : isCanonMonB deg p = true := h1 ▸ (isCanonMon_iff_pair deg _).mpr ⟨hel, hol⟩
      have hcq : isCanonMonB deg q = true := h2 ▸ (isCanonMon_iff_pair deg _).mpr ⟨her, hor⟩
      simp [hcp, hcq]
    by_cases h1 : (⟨el, ol⟩ : RawMon) = p
    · have h2 : (⟨er, or_⟩ : RawMon) ≠ q := fun h => hfalse ⟨h1, h⟩
      simp [Ne.symm h2]
    · simp [Ne.symm h1]

private theorem scaleWeight_isHopfEndo (deg wt : Nat → Nat) (c : ℚ) :
    IsHopfEndo deg (scaleWeight wt c) := by
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · -- IsValidSym
    intro x ⟨hcan, s, hsupp⟩
    refine ⟨fun m hnc => by unfold scaleWeight; rw [hcan m hnc, Rat.mul_zero],
            s, fun m hns => by unfold scaleWeight; rw [hsupp m hns, Rat.mul_zero]⟩
  · -- add
    intro x y _ _
    funext m; unfold scaleWeight symAdd; exact Rat.mul_add _ _ _
  · -- smul
    intro a x _
    funext m; unfold scaleWeight symSmul
    calc ratPow c (monWeight wt m) * (a * x m)
        = (ratPow c (monWeight wt m) * a) * x m := (Rat.mul_assoc _ _ _).symm
      _ = (a * ratPow c (monWeight wt m)) * x m := by rw [Rat.mul_comm _ a]
      _ = a * (ratPow c (monWeight wt m) * x m) := Rat.mul_assoc _ _ _
  · -- one
    funext m; unfold scaleWeight symOne symSingle
    by_cases h : m = emptyMon
    · subst h; simp [monWeight, emptyMon, ratPow]
    · simp [h]
  · -- mul
    intro x y _ _
    funext m
    unfold scaleWeight symMul
    by_cases hc : isCanonMonB deg m = true
    · rw [if_pos hc, if_pos hc]
      rcases (isCanonMon_iff_pair deg m).mp hc with ⟨hem, hom⟩
      rw [← sumQ_mul_left]
      apply sumQ_congr; intro ⟨el, er⟩ hse
      rcases splitEvenRaw_mem_spec hem hse with ⟨_, _, hme, _, _⟩
      rw [← sumQ_mul_left]
      apply sumQ_congr; intro ⟨ol, or_, wo⟩ hso
      rcases splitOdd_mem_spec hom hso with ⟨_, _, hmo, _, _, _⟩
      dsimp only
      have hw : monWeight wt m = monWeight wt ⟨el, ol⟩ + monWeight wt ⟨er, or_⟩ :=
        monWeight_merge hme hmo
      rw [hw, ratPow_add]
      set a := ratPow c (monWeight wt ⟨el, ol⟩)
      set b := ratPow c (monWeight wt ⟨er, or_⟩)
      calc a * b * (wo * x ⟨el, ol⟩ * y ⟨er, or_⟩)
          = ((a * b) * (wo * x ⟨el, ol⟩)) * y ⟨er, or_⟩ := (Rat.mul_assoc _ _ _).symm
        _ = (((a * b) * wo) * x ⟨el, ol⟩) * y ⟨er, or_⟩ := by rw [← Rat.mul_assoc (a * b)]
        _ = ((wo * (a * b)) * x ⟨el, ol⟩) * y ⟨er, or_⟩ := by rw [Rat.mul_comm (a * b) wo]
        _ = ((wo * a * b) * x ⟨el, ol⟩) * y ⟨er, or_⟩ := by rw [← Rat.mul_assoc wo a b]
        _ = ((wo * a) * (b * x ⟨el, ol⟩)) * y ⟨er, or_⟩ := by rw [Rat.mul_assoc (wo * a) b]
        _ = ((wo * a) * (x ⟨el, ol⟩ * b)) * y ⟨er, or_⟩ := by rw [Rat.mul_comm b]
        _ = ((wo * (a * x ⟨el, ol⟩)) * b) * y ⟨er, or_⟩ := by rw [← Rat.mul_assoc (wo * a), Rat.mul_assoc wo a]
        _ = wo * (a * x ⟨el, ol⟩) * (b * y ⟨er, or_⟩) := Rat.mul_assoc _ _ _
    · rw [if_neg hc, if_neg hc, Rat.mul_zero]
  · -- IsComulEndo
    intro m hm
    rcases (isCanonMon_iff_pair deg m).mp hm with ⟨hem, hom⟩
    rw [scaleWeight_single, symComul_smul, symComul_single_eq_tensorSum deg hm]
    funext ⟨p, q⟩
    unfold tensorSmul tensorSum
    rw [← sumQ_mul_left]
    apply sumQ_congr; intro ⟨el, er, we⟩ hse
    have hse_raw : (el, er) ∈ splitEvenRaw m.even := by
      -- extract membership from splitEvenBinom
      have : ∀ (l : List (Nat × Nat)) (el er : List (Nat × Nat)) (we : ℚ),
          (el, er, we) ∈ splitEvenBinom l → (el, er) ∈ splitEvenRaw l := by
        intro l
        induction l with
        | nil => intro el er we h; simp [splitEvenBinom, splitEvenRaw] at h ⊢; exact ⟨h.1, h.2.1⟩
        | cons r rs ih =>
          rcases r with ⟨i, e⟩
          intro el er we h
          simp only [splitEvenBinom, List.mem_flatMap, List.mem_map] at h
          rcases h with ⟨a, ha, ⟨l₁, l₂, w'⟩, hmem, hEq⟩
          simp only [Prod.mk.injEq] at hEq
          rcases hEq with ⟨rfl, rfl, _⟩
          simp only [splitEvenRaw, List.mem_flatMap, List.mem_map]
          exact ⟨a, ha, (l₁, l₂), ih l₁ l₂ w' hmem, rfl⟩
      exact this m.even el er we hse
    rcases splitEvenRaw_mem_spec hem hse_raw with ⟨_, _, hme, _, _⟩
    rw [← sumQ_mul_left]
    apply sumQ_congr; intro ⟨ol, or_, wo⟩ hso
    rcases splitOdd_mem_spec hom hso with ⟨_, _, hmo, _, _, _⟩
    dsimp only
    rw [scaleWeight_single, scaleWeight_single, symTensor_smul_left, symTensor_smul_right]
    unfold tensorSmul
    have hw : monWeight wt m = monWeight wt ⟨el, ol⟩ + monWeight wt ⟨er, or_⟩ :=
      monWeight_merge hme hmo
    rw [hw, ratPow_add]
    set a := ratPow c (monWeight wt ⟨el, ol⟩)
    set b := ratPow c (monWeight wt ⟨er, or_⟩)
    set t := symTensor (symSingle ⟨el, ol⟩ 1) (symSingle ⟨er, or_⟩ 1) (p, q)
    rw [← Rat.mul_assoc (a * b) (we * wo), Rat.mul_comm (a * b) (we * wo),
        Rat.mul_assoc (we * wo), Rat.mul_assoc a b]
  · -- counit
    intro x _
    unfold symCounit scaleWeight
    simp [monWeight, emptyMon, ratPow]
  · -- antipode
    intro x _
    funext m; unfold scaleWeight symAntipode
    calc ratPow c (monWeight wt m) * (signQ (monWordLen m) * x m)
        = (ratPow c (monWeight wt m) * signQ (monWordLen m)) * x m := (Rat.mul_assoc _ _ _).symm
      _ = (signQ (monWordLen m) * ratPow c (monWeight wt m)) * x m := by rw [Rat.mul_comm _ (signQ _)]
      _ = signQ (monWordLen m) * (ratPow c (monWeight wt m) * x m) := Rat.mul_assoc _ _ _



/-! ## Section 6: Part 5 — Concrete `H_*(BU; ℚ)` Witness on Non-Primitive `buChern n` -/

private theorem buDeg_mod_two (i : Nat) : buDeg i % 2 = 0 := by
  unfold buDeg; omega

private theorem buChern_valid : ∀ n : Nat, IsValidSym buDeg (buChern n)
  | 0 => by unfold buChern; exact isValidSym_one buDeg
  | n + 1 => by
    unfold buChern
    apply isValidSym_smul
    apply isValidSym_sum
    intro j _
    exact isValidSym_mul (isValidSym_gen buDeg j) (buChern_valid (n - j))
termination_by n => n

private theorem monDeg_buDeg_mod_two {m : RawMon} (hm : IsCanonMon buDeg m) :
    monDeg buDeg m % 2 = 0 := by
  rcases (isCanonMon_iff_pair buDeg m).mp hm with ⟨_, ho⟩
  have hnil : m.odd = [] := by
    cases h : m.odd with
    | nil => rfl
    | cons i os =>
      rw [h] at ho
      rcases isCanonOddB_cons.mp ho with ⟨hodd, _, _⟩
      have heven := buDeg_mod_two i
      omega
  rw [monDeg_mod_two hm, hnil]; rfl

private theorem symMulTensor_tensor_buDeg (a₁ a₂ b₁ b₂ : SymGr) :
    symMulTensor buDeg (symTensor a₁ a₂) (symTensor b₁ b₂) =
      symTensor (symMul buDeg a₁ b₁) (symMul buDeg a₂ b₂) := by
  funext ⟨p, q⟩
  unfold symMulTensor symTensor symMul
  dsimp only
  by_cases hcpq : (isCanonMonB buDeg p && isCanonMonB buDeg q) = true
  · have hcp : isCanonMonB buDeg p = true := (Bool.and_eq_true _ _ ▸ hcpq).1
    have hcq : isCanonMonB buDeg q = true := (Bool.and_eq_true _ _ ▸ hcpq).2
    rw [if_pos hcpq, if_pos hcp, if_pos hcq]
    rcases (isCanonMon_iff_pair buDeg p).mp hcp with ⟨hep, hop⟩
    rcases (isCanonMon_iff_pair buDeg q).mp hcq with ⟨heq, hoq⟩
    rw [← sumQ_mul_right]
    apply sumQ_congr; intro ⟨el₁, el₂⟩ hspe
    rcases splitEvenRaw_mem_spec hep hspe with ⟨hel1, hel2, _, _, _⟩
    rw [← sumQ_mul_right]
    apply sumQ_congr; intro ⟨ol₁, ol₂, wl⟩ hspo
    rcases splitOdd_mem_spec hop hspo with ⟨hol1, hol2, _, _, _, _⟩
    rw [← sumQ_mul_left]
    apply sumQ_congr; intro ⟨er₁, er₂⟩ hsqe
    rcases splitEvenRaw_mem_spec heq hsqe with ⟨her1, her2, _, _, _⟩
    rw [← sumQ_mul_left]
    apply sumQ_congr; intro ⟨or₁, or₂, wr⟩ hsqo
    rcases splitOdd_mem_spec hoq hsqo with ⟨hor1, hor2, _, _, _, _⟩
    dsimp only
    have hca2 : IsCanonMon buDeg ⟨er₁, or₁⟩ := (isCanonMon_iff_pair buDeg _).mpr ⟨her1, hor1⟩
    have hdeg_s : signQ (monDeg buDeg ⟨er₁, or₁⟩ * monDeg buDeg ⟨el₂, ol₂⟩) = 1 := by
      unfold signQ
      rw [Nat.mul_mod, monDeg_buDeg_mod_two hca2, Nat.zero_mul, Nat.zero_mod]
      rfl
    rw [hdeg_s, Rat.mul_one]
    set x1 := a₁ ⟨el₁, ol₁⟩
    set x2 := a₂ ⟨er₁, or₁⟩
    set y1 := b₁ ⟨el₂, ol₂⟩
    set y2 := b₂ ⟨er₂, or₂⟩
    calc wl * wr * (x1 * x2) * (y1 * y2)
        = ((wl * wr) * x1) * x2 * (y1 * y2) := by rw [← Rat.mul_assoc (wl * wr) x1]
      _ = ((wl * x1) * wr) * x2 * (y1 * y2) := by rw [Rat.mul_assoc wl wr x1, Rat.mul_comm wr x1, ← Rat.mul_assoc wl x1 wr]
      _ = (wl * x1) * (wr * x2) * (y1 * y2) := by rw [Rat.mul_assoc (wl * x1) wr x2]
      _ = ((wl * x1) * ((wr * x2) * y1)) * y2 := by rw [← Rat.mul_assoc, Rat.mul_assoc (wl * x1)]
      _ = ((wl * x1) * (y1 * (wr * x2))) * y2 := by rw [Rat.mul_comm (wr * x2) y1]
      _ = (wl * x1 * y1) * (wr * x2 * y2) := by rw [← Rat.mul_assoc (wl * x1) y1, Rat.mul_assoc (wl * x1 * y1)]
  · rw [if_neg hcpq]
    by_cases hcp : isCanonMonB buDeg p = true
    · have hcq : isCanonMonB buDeg q = false := by
        cases h : isCanonMonB buDeg q
        · rfl
        · exfalso; apply hcpq; simp [hcp, h]
      simp [hcp, hcq]
    · simp [hcp]

private theorem buChern_succ_mul (n : Nat) (m : RawMon) :
    ((n + 1 : Nat) : ℚ) * buChern (n + 1) m =
      sumQ (List.range (n + 1)) (fun j => symMul buDeg (symGen buDeg j) (buChern (n - j)) m) := by
  have hdef : buChern (n + 1) =
      symSmul (((n + 1 : Nat) : ℚ)⁻¹)
        (symSum (List.range (n + 1)) fun j =>
          symMul buDeg (symGen buDeg j) (buChern (n - j))) := by
    conv_lhs => unfold buChern
  rw [hdef]
  unfold symSmul symSum
  dsimp only
  have hne : ((n + 1 : Nat) : ℚ) ≠ 0 := natCast_ne_zero_of_pos (Nat.succ_pos n)
  rw [← Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.one_mul]


private theorem sumQ_range_succ_shift (n : Nat) (f : Nat → ℚ) :
    sumQ (List.range (n + 1)) f = f 0 + sumQ (List.range n) (fun k => f (k + 1)) := by
  induction n with
  | zero => simp [List.range_succ, sumQ]
  | succ m ih =>
    rw [sumQ_range_succ (m + 1), ih, sumQ_range_succ m, Rat.add_assoc]

private theorem sumQ_triangle_reindex_left (n : Nat) (g : Nat → Nat → ℚ) :
    sumQ (List.range (n + 1)) (fun j =>
      sumQ (List.range (n - j + 1)) (fun r => g j r)) =
    sumQ (List.range (n + 1)) (fun k =>
      sumQ (List.range (k + 1)) (fun j => g j (k - j))) := by
  induction n with
  | zero => simp [List.range_succ, sumQ]
  | succ m ih =>
    have hsplit : sumQ (List.range (m + 2)) (fun j =>
        sumQ (List.range (m + 1 - j + 1)) (fun r => g j r)) =
      sumQ (List.range (m + 1)) (fun j =>
        sumQ (List.range (m - j + 1)) (fun r => g j r) + g j (m + 1 - j)) + g (m + 1) 0 := by
      rw [sumQ_range_succ (m + 1)]
      congr 1
      · apply sumQ_congr; intro j hj
        rw [List.mem_range] at hj
        have hsub : m + 1 - j = (m - j) + 1 := by omega
        rw [hsub, sumQ_range_succ]
      · simp [List.range_succ, sumQ]
    rw [hsplit, sumQ_add, ih, sumQ_range_succ (m + 1), Rat.add_assoc]
    congr 1
    rw [sumQ_range_succ (m + 1)]
    simp [Nat.sub_self]

private theorem sumQ_triangle_reindex_right (n : Nat) (g : Nat → Nat → ℚ) :
    sumQ (List.range (n + 1)) (fun j =>
      sumQ (List.range (n - j + 1)) (fun r => g j r)) =
    sumQ (List.range (n + 1)) (fun r =>
      sumQ (List.range (n - r + 1)) (fun j => g j r)) := by
  induction n with
  | zero => simp [List.range_succ, sumQ]
  | succ m ih =>
    have h1 : sumQ (List.range (m + 2)) (fun j =>
        sumQ (List.range (m + 1 - j + 1)) (fun r => g j r)) =
      sumQ (List.range (m + 1)) (fun j =>
        sumQ (List.range (m - j + 1)) (fun r => g j r) + g j (m + 1 - j)) + g (m + 1) 0 := by
      rw [sumQ_range_succ (m + 1)]
      congr 1
      · apply sumQ_congr; intro j hj
        rw [List.mem_range] at hj
        have hsub : m + 1 - j = (m - j) + 1 := by omega
        rw [hsub, sumQ_range_succ]
      · simp [List.range_succ, sumQ]
    have h2 : sumQ (List.range (m + 2)) (fun r =>
        sumQ (List.range (m + 1 - r + 1)) (fun j => g j r)) =
      sumQ (List.range (m + 1)) (fun r =>
        sumQ (List.range (m - r + 1)) (fun j => g j r) + g (m + 1 - r) r) + g 0 (m + 1) := by
      rw [sumQ_range_succ (m + 1)]
      congr 1
      · apply sumQ_congr; intro r hr
        rw [List.mem_range] at hr
        have hsub : m + 1 - r = (m - r) + 1 := by omega
        rw [hsub, sumQ_range_succ]
      · simp [List.range_succ, sumQ]
    rw [h1, h2, sumQ_add, sumQ_add, ih, Rat.add_assoc, Rat.add_assoc]
    congr 1
    -- Show ∑_{j=0}^m g j (m+1-j) + g (m+1) 0 = ∑_{r=0}^m g (m+1-r) r + g 0 (m+1)
    have hrev : ∀ k : Nat, ∀ h : Nat → ℚ,
        sumQ (List.range (k + 1)) (fun i => h i) =
        sumQ (List.range (k + 1)) (fun i => h (k - i)) := by
      intro k
      induction k with
      | zero => intro h; simp [List.range_succ, sumQ]
      | succ k' ihk =>
        intro h
        rw [sumQ_range_succ (k' + 1), sumQ_range_succ_shift (k' + 1)]
        rw [Nat.sub_zero, Rat.add_comm]
        congr 1
        have hshift := ihk h
        rw [hshift]
        apply sumQ_congr; intro i hi
        rw [List.mem_range] at hi
        congr 1; omega
    have hL : sumQ (List.range (m + 1)) (fun j => g j (m + 1 - j)) + g (m + 1) 0 =
        sumQ (List.range (m + 2)) (fun j => g j (m + 1 - j)) := by
      rw [sumQ_range_succ (m + 1), Nat.sub_self]
    have hR : sumQ (List.range (m + 1)) (fun r => g (m + 1 - r) r) + g 0 (m + 1) =
        sumQ (List.range (m + 2)) (fun r => g (m + 1 - r) r) := by
      rw [sumQ_range_succ (m + 1), Nat.sub_self]
    rw [hL, hR]
    have hr := hrev (m + 1) (fun j => g j (m + 1 - j))
    rw [hr]
    apply sumQ_congr; intro r hr'
    rw [List.mem_range] at hr'
    have hsub : m + 1 - (m + 1 - r) = r := by omega
    rw [hsub]

private theorem buChern_comul_aux :
    ∀ n : Nat, ∀ k ≤ n,
      symComul buDeg (buChern k) =
        tensorSum (List.range (k + 1)) (fun j =>
          symTensor (buChern j) (buChern (k - j)))
  | 0, k, hk => by
    have hk0 : k = 0 := by omega
    subst hk0
    unfold buChern
    rw [symComul_one]
    funext p; unfold tensorSum; simp [List.range_succ, sumQ]
  | n + 1, k, hk => by
    by_cases hkn : k ≤ n
    · exact buChern_comul_aux n k hkn
    · have hkeq : k = n + 1 := by omega
      subst hkeq
      -- Unfold buChern (n + 1)
      have hdef : buChern (n + 1) =
          symSmul (((n + 1 : Nat) : ℚ)⁻¹)
            (symSum (List.range (n + 1)) fun j =>
              symMul buDeg (symGen buDeg j) (buChern (n - j))) := by
        conv_lhs => unfold buChern
      rw [hdef, symComul_smul, symComul_sum]
      funext ⟨p, q⟩
      unfold tensorSmul tensorSum
      have hne : ((n + 1 : Nat) : ℚ) ≠ 0 := natCast_ne_zero_of_pos (Nat.succ_pos n)
      -- Rewrite each summand using symComul_mul_valid, symComul_gen, and IH
      have hinner : sumQ (List.range (n + 1)) (fun j =>
          symComul buDeg (symMul buDeg (symGen buDeg j) (buChern (n - j))) (p, q)) =
          sumQ (List.range (n + 1)) (fun j =>
            sumQ (List.range (n - j + 1)) (fun r =>
              symMul buDeg (symGen buDeg j) (buChern r) p * buChern (n - j - r) q)) +
          sumQ (List.range (n + 1)) (fun j =>
            sumQ (List.range (n - j + 1)) (fun r =>
              buChern r p * symMul buDeg (symGen buDeg j) (buChern (n - j - r)) q)) := by
        rw [← sumQ_add]
        apply sumQ_congr; intro j hj
        rw [List.mem_range] at hj
        rw [symComul_mul_valid buDeg (symGen buDeg j) (buChern (n - j))
              (isValidSym_gen buDeg j) (buChern_valid (n - j))]
        have hpg : symComul buDeg (symGen buDeg j) =
            tensorAdd (symTensor (symGen buDeg j) symOne) (symTensor symOne (symGen buDeg j)) :=
          symComul_gen buDeg j
        have hih : symComul buDeg (buChern (n - j)) =
            tensorSum (List.range (n - j + 1)) (fun r =>
              symTensor (buChern r) (buChern (n - j - r))) :=
          buChern_comul_aux n (n - j) (by omega)
        rw [hpg, hih, symMulTensor_add_left, symMulTensor_sum_right, symMulTensor_sum_right]
        unfold tensorAdd tensorSum
        dsimp only
        congr 1
        · apply sumQ_congr; intro r _
          rw [symMulTensor_tensor_buDeg,
              symMul_one_left buDeg _ (buChern_valid (n - j - r))]
          rfl
        · apply sumQ_congr; intro r _
          rw [symMulTensor_tensor_buDeg,
              symMul_one_left buDeg _ (buChern_valid r)]
          rfl
      rw [hinner]
      -- Reindex Sum 1
      have hS1 : sumQ (List.range (n + 1)) (fun j =>
            sumQ (List.range (n - j + 1)) (fun r =>
              symMul buDeg (symGen buDeg j) (buChern r) p * buChern (n - j - r) q)) =
          sumQ (List.range (n + 2)) (fun m =>
            (m : ℚ) * (buChern m p * buChern (n + 1 - m) q)) := by
        rw [sumQ_triangle_reindex_left n (fun j r =>
              symMul buDeg (symGen buDeg j) (buChern r) p * buChern (n - j - r) q)]
        rw [sumQ_range_succ_shift (n + 1)]
        have h0 : ((0 : Nat) : ℚ) * (buChern 0 p * buChern (n + 1 - 0) q) = 0 := by
          rw [natCast_zero_q, Rat.zero_mul]
        rw [h0, Rat.zero_add]
        apply sumQ_congr; intro k hk
        rw [List.mem_range] at hk
        have hpull : sumQ (List.range (k + 1)) (fun j =>
              symMul buDeg (symGen buDeg j) (buChern (k - j)) p * buChern (n - j - (k - j)) q) =
            (sumQ (List.range (k + 1)) (fun j =>
              symMul buDeg (symGen buDeg j) (buChern (k - j)) p)) * buChern (n + 1 - (k + 1)) q := by
          rw [← sumQ_mul_right]
          apply sumQ_congr; intro j hj
          rw [List.mem_range] at hj
          have hsub : n - j - (k - j) = n + 1 - (k + 1) := by omega
          rw [hsub]
        rw [hpull, ← buChern_succ_mul k p, Rat.mul_assoc]
      -- Reindex Sum 2
      have hS2 : sumQ (List.range (n + 1)) (fun j =>
            sumQ (List.range (n - j + 1)) (fun r =>
              buChern r p * symMul buDeg (symGen buDeg j) (buChern (n - j - r)) q)) =
          sumQ (List.range (n + 2)) (fun r =>
            ((n + 1 - r : Nat) : ℚ) * (buChern r p * buChern (n + 1 - r) q)) := by
        rw [sumQ_triangle_reindex_right n (fun j r =>
              buChern r p * symMul buDeg (symGen buDeg j) (buChern (n - j - r)) q)]
        rw [sumQ_range_succ (n + 1)]
        have hlast : ((n + 1 - (n + 1) : Nat) : ℚ) * (buChern (n + 1) p * buChern (n + 1 - (n + 1)) q) = 0 := by
          rw [Nat.sub_self, natCast_zero_q, Rat.zero_mul]
        rw [hlast, Rat.add_zero]
        apply sumQ_congr; intro r hr
        rw [List.mem_range] at hr
        have hpull : sumQ (List.range (n - r + 1)) (fun j =>
              buChern r p * symMul buDeg (symGen buDeg j) (buChern (n - j - r)) q) =
            buChern r p * sumQ (List.range (n - r + 1)) (fun j =>
              symMul buDeg (symGen buDeg j) (buChern (n - r - j)) q) := by
          rw [← sumQ_mul_left]
          apply sumQ_congr; intro j hj
          rw [List.mem_range] at hj
          have hsub : n - j - r = n - r - j := by omega
          rw [hsub]
        rw [hpull, ← buChern_succ_mul (n - r) q]
        have hsub : n - r + 1 = n + 1 - r := by omega
        rw [hsub]
        calc buChern r p * (((n + 1 - r : Nat) : ℚ) * buChern (n + 1 - r) q)
            = (buChern r p * ((n + 1 - r : Nat) : ℚ)) * buChern (n + 1 - r) q := (Rat.mul_assoc _ _ _).symm
          _ = (((n + 1 - r : Nat) : ℚ) * buChern r p) * buChern (n + 1 - r) q := by rw [Rat.mul_comm (buChern r p)]
          _ = ((n + 1 - r : Nat) : ℚ) * (buChern r p * buChern (n + 1 - r) q) := Rat.mul_assoc _ _ _
      rw [hS1, hS2, ← sumQ_add]
      have hcomb : sumQ (List.range (n + 2)) (fun m =>
            (m : ℚ) * (buChern m p * buChern (n + 1 - m) q) +
            ((n + 1 - m : Nat) : ℚ) * (buChern m p * buChern (n + 1 - m) q)) =
          ((n + 1 : Nat) : ℚ) * sumQ (List.range (n + 2)) (fun m =>
            symTensor (buChern m) (buChern (n + 1 - m)) (p, q)) := by
        rw [← sumQ_mul_left]
        apply sumQ_congr; intro m hm
        rw [List.mem_range] at hm
        rw [← Rat.add_mul, ← natCast_add_q]
        have hadd : m + (n + 1 - m) = n + 1 := by omega
        rw [hadd]; rfl
      rw [hcomb, ← Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.one_mul]

private theorem buChern_comul (n : Nat) :
    symComul buDeg (buChern n) =
      tensorSum (List.range (n + 1)) (fun j =>
        symTensor (buChern j) (buChern (n - j))) :=
  buChern_comul_aux n n (Nat.le_refl n)

private theorem buAdams_buChern_aux (k : Int) :
    ∀ n : Nat, ∀ m ≤ n,
      buAdams k (buChern m) = symSmul (ratPow (k : ℚ) m) (buChern m)
  | 0, m, hm => by
    have hm0 : m = 0 := by omega
    subst hm0
    unfold buAdams buChern
    rw [(scaleWeight_isHopfEndo buDeg buWt (k : ℚ)).1.2.1]
    funext x; unfold symSmul ratPow; exact (Rat.one_mul _).symm
  | n + 1, m, hm => by
    by_cases hmn : m ≤ n
    · exact buAdams_buChern_aux k n m hmn
    · have hmeq : m = n + 1 := by omega
      subst hmeq
      have hHopf := scaleWeight_isHopfEndo buDeg buWt (k : ℚ)
      have hLin := hHopf.1.1
      have hMul := hHopf.1.2.2
      have hdef : buChern (n + 1) =
          symSmul (((n + 1 : Nat) : ℚ)⁻¹)
            (symSum (List.range (n + 1)) fun j =>
              symMul buDeg (symGen buDeg j) (buChern (n - j))) := by
        conv_lhs => unfold buChern
      rw [hdef]
      unfold buAdams
      have hvalid_sum : IsValidSym buDeg (symSum (List.range (n + 1)) fun j =>
          symMul buDeg (symGen buDeg j) (buChern (n - j))) :=
        isValidSym_sum _ _ fun j _ => isValidSym_mul (isValidSym_gen buDeg j) (buChern_valid (n - j))
      rw [hLin.2.2 _ _ hvalid_sum]
      -- Push scaleWeight inside symSum
      have hsum : scaleWeight buWt (k : ℚ) (symSum (List.range (n + 1)) fun j =>
            symMul buDeg (symGen buDeg j) (buChern (n - j))) =
          symSmul (ratPow (k : ℚ) (n + 1)) (symSum (List.range (n + 1)) fun j =>
            symMul buDeg (symGen buDeg j) (buChern (n - j))) := by
        have hstep : ∀ l : List Nat, (∀ j ∈ l, j ≤ n) →
            scaleWeight buWt (k : ℚ) (symSum l fun j =>
              symMul buDeg (symGen buDeg j) (buChern (n - j))) =
            symSum l fun j =>
              symSmul (ratPow (k : ℚ) (n + 1)) (symMul buDeg (symGen buDeg j) (buChern (n - j))) := by
          intro l
          induction l with
          | nil =>
            intro _
            funext m'; unfold scaleWeight symSum sumQ; exact Rat.mul_zero _
          | cons a as ih =>
            intro hall
            have h1 : symSum (a :: as) (fun j => symMul buDeg (symGen buDeg j) (buChern (n - j))) =
                symAdd (symMul buDeg (symGen buDeg a) (buChern (n - a)))
                       (symSum as (fun j => symMul buDeg (symGen buDeg j) (buChern (n - j)))) := by
              funext m'; exact sumQ_cons a as _
            have h2 : symSum (a :: as) (fun j => symSmul (ratPow (k : ℚ) (n + 1)) (symMul buDeg (symGen buDeg j) (buChern (n - j)))) =
                symAdd (symSmul (ratPow (k : ℚ) (n + 1)) (symMul buDeg (symGen buDeg a) (buChern (n - a))))
                       (symSum as (fun j => symSmul (ratPow (k : ℚ) (n + 1)) (symMul buDeg (symGen buDeg j) (buChern (n - j))))) := by
              funext m'; exact sumQ_cons a as _
            rw [h1, h2]
            have hva := isValidSym_mul (isValidSym_gen buDeg a) (buChern_valid (n - a))
            have hvas := isValidSym_sum as _ fun j _ => isValidSym_mul (isValidSym_gen buDeg j) (buChern_valid (n - j))
            rw [hLin.2.1 _ _ hva hvas, ih (fun j hj => hall j (List.Mem.tail _ hj))]
            congr 1
            rw [hMul _ _ (isValidSym_gen buDeg a) (buChern_valid (n - a)),
                scaleWeight_gen buDeg buWt (k : ℚ) a]
            have ha_le : a ≤ n := hall a (List.Mem.head _)
            have hih_a : scaleWeight buWt (k : ℚ) (buChern (n - a)) =
                symSmul (ratPow (k : ℚ) (n - a)) (buChern (n - a)) :=
              buAdams_buChern_aux k n (n - a) (by omega)
            rw [hih_a, symMul_smul_left, symMul_smul_right]
            funext m'; unfold symSmul
            rw [← Rat.mul_assoc, ← ratPow_add]
            unfold buWt
            have hadd : (a + 1) + (n - a) = n + 1 := by omega
            rw [hadd]
        rw [hstep (List.range (n + 1)) (fun j hj => by rw [List.mem_range] at hj; omega)]
        funext m'; unfold symSmul symSum
        rw [← sumQ_mul_left]
      rw [hsum]
      funext m'; unfold symSmul
      calc (((n + 1 : Nat) : ℚ)⁻¹) * (ratPow (k : ℚ) (n + 1) * _)
          = ((((n + 1 : Nat) : ℚ)⁻¹) * ratPow (k : ℚ) (n + 1)) * _ := (Rat.mul_assoc _ _ _).symm
        _ = (ratPow (k : ℚ) (n + 1) * (((n + 1 : Nat) : ℚ)⁻¹)) * _ := by rw [Rat.mul_comm (((n + 1 : Nat) : ℚ)⁻¹)]
        _ = ratPow (k : ℚ) (n + 1) * ((((n + 1 : Nat) : ℚ)⁻¹) * _) := Rat.mul_assoc _ _ _

private theorem buAdams_buChern (k : Int) (n : Nat) :
    buAdams k (buChern n) = symSmul (ratPow (k : ℚ) n) (buChern n) :=
  buAdams_buChern_aux k n n (Nat.le_refl n)

private theorem buAdams_mul (k l : Int) (x : SymGr) :
    buAdams (k * l) x = buAdams k (buAdams l x) := by
  funext m
  unfold buAdams scaleWeight
  rw [Rat.intCast_mul, ratPow_mul, Rat.mul_assoc]

private theorem buAdams_one (x : SymGr) :
    buAdams 1 x = x := by
  funext m
  unfold buAdams scaleWeight
  rw [show ((1 : Int) : ℚ) = 1 from rfl, ratPow_one, Rat.one_mul]

private theorem buChern_one_eq : buChern 1 = symGen buDeg 0 := by
  have hdef : buChern 1 =
      symSmul (((1 : Nat) : ℚ)⁻¹)
        (symSum (List.range 1) fun j =>
          symMul buDeg (symGen buDeg j) (buChern (0 - j))) := by
    conv_lhs => unfold buChern
  rw [hdef]
  have h1 : symSum (List.range 1) (fun j => symMul buDeg (symGen buDeg j) (buChern (0 - j))) =
      symMul buDeg (symGen buDeg 0) symOne := by
    funext m
    have hr : List.range 1 = [0] := rfl
    rw [hr]
    unfold symSum; simp only [sumQ_cons, sumQ_nil, Rat.add_zero, Nat.sub_zero]
    have h0 : buChern 0 = symOne := by unfold buChern; rfl
    rw [h0]
  rw [h1, symMul_one_right buDeg _ (isValidSym_gen buDeg 0)]
  funext m; unfold symSmul
  have hinv : (((1 : Nat) : ℚ)⁻¹) = 1 := by
    rw [show ((1 : Nat) : ℚ) = 1 from rfl]
    calc (1 : ℚ)⁻¹ = (1 : ℚ)⁻¹ * 1 := (Rat.mul_one _).symm
      _ = 1 := Rat.inv_mul_cancel 1 (by decide)
  rw [hinv, Rat.one_mul]

private theorem buChern_two_not_primitive : ¬ IsPrimitive buDeg (buChern 2) := by
  intro hp
  have heval := congrFun hp (genMon buDeg 0, genMon buDeg 0)
  rw [buChern_comul 2] at heval
  unfold tensorSum tensorAdd symTensor at heval
  have hne : genMon buDeg 0 ≠ emptyMon := by
    intro h; unfold genMon buDeg emptyMon at h; simp at h
  have h0 : buChern 0 (genMon buDeg 0) = 0 := by
    unfold buChern symOne symSingle; simp [hne]
  have h1 : buChern 1 (genMon buDeg 0) = 1 := by
    rw [buChern_one_eq]; unfold symGen symSingle; simp
  have hone : symOne (genMon buDeg 0) = 0 := by
    unfold symOne symSingle; simp [hne]
  have hrange : List.range 3 = [0, 1, 2] := rfl
  rw [hrange] at heval
  simp only [sumQ_cons, sumQ_nil, Rat.add_zero, Nat.sub_zero, h0, h1, hone,
             Rat.zero_mul, Rat.mul_zero, Rat.zero_add, Rat.mul_one] at heval
  exact absurd heval (by decide)

/-! ### Section 5B: Part 3 — Identity, Composition, Adams Extension & Uniqueness -/

private theorem isLinearEndo_zero {deg : Nat → Nat} {f : SymGr → SymGr}
    (hf : IsLinearEndo deg f) : f (fun _ => 0) = (fun _ => 0) := by
  have h0 : (fun _ : RawMon => (0 : ℚ)) = symSmul 0 symOne := by
    funext m; unfold symSmul; exact (Rat.zero_mul _).symm
  conv_lhs => rw [h0]
  rw [hf.2.2 0 symOne (isValidSym_one deg)]
  funext m; unfold symSmul; exact Rat.zero_mul _

private theorem isLinearEndo_sum {α : Type} {deg : Nat → Nat} {f : SymGr → SymGr}
    (hf : IsLinearEndo deg f) :
    ∀ (l : List α) (g : α → SymGr),
      (∀ a ∈ l, IsValidSym deg (g a)) →
      f (symSum l g) = symSum l (fun a => f (g a))
  | [], g, _ => by
    have h0 : symSum ([] : List α) g = (fun _ => 0) := rfl
    have h1 : symSum ([] : List α) (fun a => f (g a)) = (fun _ => 0) := rfl
    rw [h0, h1, isLinearEndo_zero hf]
  | a :: as, g, hval => by
    have hcons : symSum (a :: as) g = symAdd (g a) (symSum as g) := by
      funext m; unfold symSum symAdd; exact sumQ_cons a as _
    have hcons2 : symSum (a :: as) (fun x => f (g x)) =
        symAdd (f (g a)) (symSum as (fun x => f (g x))) := by
      funext m; unfold symSum symAdd; exact sumQ_cons a as _
    rw [hcons, hcons2,
        hf.2.1 _ _ (hval a (List.Mem.head _)) (isValidSym_sum as g (fun b hb => hval b (List.Mem.tail _ hb))),
        isLinearEndo_sum hf as g (fun b hb => hval b (List.Mem.tail _ hb))]

private theorem sym_eq_sum_of_nodup_supp {x : SymGr} {s : List RawMon}
    (hnd : s.Nodup) (hsupp : ∀ m, m ∉ s → x m = 0) :
    x = symSum s (fun m => symSmul (x m) (symSingle m 1)) := by
  funext m
  unfold symSum
  by_cases hm : m ∈ s
  · rw [sumQ_eq_single_of_nodup hnd hm]
    · unfold symSmul symSingle; simp
    · intro m' _ hne; unfold symSmul symSingle; simp [Ne.symm hne]
  · rw [hsupp m hm]
    symm
    apply sumQ_eq_zero; intro m' hm'
    have hne : m' ≠ m := fun h => hm (h ▸ hm')
    unfold symSmul symSingle; simp [Ne.symm hne]

private theorem isHopfEndo_id (deg : Nat → Nat) : IsHopfEndo deg (fun x => x) := by
  refine ⟨⟨⟨fun _ hx => hx, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, rfl, fun _ _ _ _ => rfl⟩,
          fun m hm => symComul_single_eq_tensorSum deg hm,
          fun _ _ => rfl, fun _ _ => rfl⟩

private def tensorApply (f : SymGr → SymGr) (s₁ s₂ : List RawMon) (t : SymGrTensor) : SymGrTensor :=
  tensorSum s₁ fun p =>
    tensorSum s₂ fun q =>
      tensorSmul (t (p, q)) (symTensor (f (symSingle p 1)) (f (symSingle q 1)))

private theorem tensorApply_add (f : SymGr → SymGr) (s₁ s₂ : List RawMon) (t₁ t₂ : SymGrTensor) :
    tensorApply f s₁ s₂ (tensorAdd t₁ t₂) =
      tensorAdd (tensorApply f s₁ s₂ t₁) (tensorApply f s₁ s₂ t₂) := by
  funext r
  unfold tensorApply tensorAdd tensorSum tensorSmul
  dsimp only
  rw [← sumQ_add]
  apply sumQ_congr; intro p _
  rw [← sumQ_add]
  apply sumQ_congr; intro q _
  exact Rat.add_mul _ _ _

private theorem tensorApply_smul (f : SymGr → SymGr) (s₁ s₂ : List RawMon) (c : ℚ) (t : SymGrTensor) :
    tensorApply f s₁ s₂ (tensorSmul c t) = tensorSmul c (tensorApply f s₁ s₂ t) := by
  funext r
  unfold tensorApply tensorSmul tensorSum
  dsimp only
  rw [← sumQ_mul_left]
  apply sumQ_congr; intro p _
  rw [← sumQ_mul_left]
  apply sumQ_congr; intro q _
  exact Rat.mul_assoc _ _ _

private theorem tensorApply_zero (f : SymGr → SymGr) (s₁ s₂ : List RawMon) :
    tensorApply f s₁ s₂ (fun _ => 0) = (fun _ => 0) := by
  funext r
  unfold tensorApply tensorSum tensorSmul
  dsimp only
  apply sumQ_eq_zero; intro p _
  apply sumQ_eq_zero; intro q _
  exact Rat.zero_mul _

private theorem tensorApply_sum {α : Type} (f : SymGr → SymGr) (s₁ s₂ : List RawMon) :
    ∀ (l : List α) (g : α → SymGrTensor),
      tensorApply f s₁ s₂ (tensorSum l g) = tensorSum l (fun a => tensorApply f s₁ s₂ (g a))
  | [], g => by
    have h0 : tensorSum ([] : List α) g = (fun _ => 0) := rfl
    have h1 : tensorSum ([] : List α) (fun a => tensorApply f s₁ s₂ (g a)) = (fun _ => 0) := rfl
    rw [h0, h1, tensorApply_zero]
  | a :: as, g => by
    have h1 : tensorSum (a :: as) g = tensorAdd (g a) (tensorSum as g) := by
      funext r; unfold tensorSum tensorAdd; exact sumQ_cons a as _
    have h2 : tensorSum (a :: as) (fun x => tensorApply f s₁ s₂ (g x)) =
        tensorAdd (tensorApply f s₁ s₂ (g a)) (tensorSum as (fun x => tensorApply f s₁ s₂ (g x))) := by
      funext r; unfold tensorSum tensorAdd; exact sumQ_cons a as _
    rw [h1, h2, tensorApply_add, tensorApply_sum f s₁ s₂ as g]

private theorem tensorApply_symTensor {deg : Nat → Nat} {f : SymGr → SymGr}
    (hf : IsLinearEndo deg f) {s₁ s₂ : List RawMon}
    (hnd₁ : s₁.Nodup) (hnd₂ : s₂.Nodup)
    (hc₁ : ∀ p ∈ s₁, IsCanonMon deg p) (hc₂ : ∀ q ∈ s₂, IsCanonMon deg q)
    {u v : SymGr} (hu : ∀ p, p ∉ s₁ → u p = 0) (hv : ∀ q, q ∉ s₂ → v q = 0) :
    tensorApply f s₁ s₂ (symTensor u v) = symTensor (f u) (f v) := by
  have huEq : u = symSum s₁ (fun p => symSmul (u p) (symSingle p 1)) :=
    sym_eq_sum_of_nodup_supp hnd₁ hu
  have hvEq : v = symSum s₂ (fun q => symSmul (v q) (symSingle q 1)) :=
    sym_eq_sum_of_nodup_supp hnd₂ hv
  have hfu : f u = symSum s₁ (fun p => symSmul (u p) (f (symSingle p 1))) := by
    conv_lhs => rw [huEq]
    rw [isLinearEndo_sum hf s₁ _ (fun p hp => isValidSym_smul (u p) (isValidSym_single (hc₁ p hp) 1))]
    funext r; unfold symSum
    apply sumQ_congr; intro p hp
    dsimp only
    rw [hf.2.2 (u p) _ (isValidSym_single (hc₁ p hp) 1)]
  have hfv : f v = symSum s₂ (fun q => symSmul (v q) (f (symSingle q 1))) := by
    conv_lhs => rw [hvEq]
    rw [isLinearEndo_sum hf s₂ _ (fun q hq => isValidSym_smul (v q) (isValidSym_single (hc₂ q hq) 1))]
    funext r; unfold symSum
    apply sumQ_congr; intro q hq
    dsimp only
    rw [hf.2.2 (v q) _ (isValidSym_single (hc₂ q hq) 1)]
  funext ⟨r₁, r₂⟩
  rw [hfu, hfv]
  unfold tensorApply tensorSum tensorSmul symTensor symSum symSmul
  dsimp only
  rw [← sumQ_mul_right]
  apply sumQ_congr; intro p _
  rw [← sumQ_mul_left]
  apply sumQ_congr; intro q _
  calc (u p * v q) * (f (symSingle p 1) r₁ * f (symSingle q 1) r₂)
      = u p * (v q * (f (symSingle p 1) r₁ * f (symSingle q 1) r₂)) := Rat.mul_assoc _ _ _
    _ = u p * ((v q * f (symSingle p 1) r₁) * f (symSingle q 1) r₂) := by rw [Rat.mul_assoc (v q)]
    _ = u p * ((f (symSingle p 1) r₁ * v q) * f (symSingle q 1) r₂) := by rw [Rat.mul_comm (v q)]
    _ = u p * (f (symSingle p 1) r₁ * (v q * f (symSingle q 1) r₂)) := by rw [Rat.mul_assoc (f (symSingle p 1) r₁)]
    _ = (u p * f (symSingle p 1) r₁) * (v q * f (symSingle q 1) r₂) := (Rat.mul_assoc _ _ _).symm

private theorem splitEvenBinom_mem_spec {deg : Nat → Nat} :
    ∀ {es : List (Nat × Nat)}, isCanonEvenB deg es = true →
      ∀ {el er : List (Nat × Nat)} {w : ℚ}, (el, er, w) ∈ splitEvenBinom es →
        isCanonEvenB deg el = true ∧ isCanonEvenB deg er = true ∧
        (∀ p ∈ el, ∃ q ∈ es, q.1 = p.1) ∧ (∀ p ∈ er, ∃ q ∈ es, q.1 = p.1)
  | [], _, el, er, w, hmem => by
    unfold splitEvenBinom at hmem
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, _⟩
    exact ⟨rfl, rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | (i, e) :: rest, hcan, el, er, w, hmem => by
    rcases isCanonEvenB_cons.mp hcan with ⟨hdeg, he, hrest, hlt⟩
    unfold splitEvenBinom at hmem
    rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨a, _, hmem⟩
    rw [List.mem_map] at hmem
    rcases hmem with ⟨⟨rl, rr, wr⟩, hrmem, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, _⟩
    rcases splitEvenBinom_mem_spec hrest hrmem with ⟨hrl, hrr, hkl, hkr⟩
    have hcons_canon : ∀ (a' : Nat) (xs : List (Nat × Nat)),
        isCanonEvenB deg xs = true → (∀ p ∈ xs, ∃ q ∈ rest, q.1 = p.1) →
        isCanonEvenB deg (if a' = 0 then xs else (i, a') :: xs) = true := by
      intro a' xs hxs hkx
      by_cases ha' : a' = 0
      · rw [if_pos ha']; exact hxs
      · rw [if_neg ha']
        apply isCanonEvenB_cons.mpr
        refine ⟨hdeg, by omega, hxs, fun p hp => ?_⟩
        rcases hkx p hp with ⟨q, hq, hq1⟩
        rw [← hq1]; exact hlt q hq
    have hcons_keys : ∀ (a' : Nat) (xs : List (Nat × Nat)),
        (∀ p ∈ xs, ∃ q ∈ rest, q.1 = p.1) →
        ∀ p ∈ (if a' = 0 then xs else (i, a') :: xs), ∃ q ∈ (i, e) :: rest, q.1 = p.1 := by
      intro a' xs hkx p hp
      by_cases ha' : a' = 0
      · rw [if_pos ha'] at hp
        rcases hkx p hp with ⟨q, hq, hq1⟩
        exact ⟨q, List.Mem.tail _ hq, hq1⟩
      · rw [if_neg ha'] at hp
        cases hp with
        | head => exact ⟨(i, e), List.Mem.head _, rfl⟩
        | tail _ hpt =>
          rcases hkx p hpt with ⟨q, hq, hq1⟩
          exact ⟨q, List.Mem.tail _ hq, hq1⟩
    exact ⟨hcons_canon a rl hrl hkl, hcons_canon (e - a) rr hrr hkr,
           hcons_keys a rl hkl, hcons_keys (e - a) rr hkr⟩

private theorem exists_common_supp {α : Type} {deg : Nat → Nat} :
    ∀ (l : List α) (g : α → SymGr),
      (∀ a ∈ l, IsValidSym deg (g a)) →
      ∃ s : List RawMon, s.Nodup ∧ (∀ m ∈ s, IsCanonMon deg m) ∧
        (∀ a ∈ l, ∀ m, m ∉ s → g a m = 0)
  | [], _, _ => ⟨[], List.Pairwise.nil, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | a :: as, g, hval => by
    rcases hval a (List.Mem.head _) with ⟨hca, sa, hsa⟩
    rcases exists_common_supp as g (fun b hb => hval b (List.Mem.tail _ hb)) with ⟨sb, _, hcb, hsb⟩
    let s := dedupList ((sa.filter (fun m => isCanonMonB deg m)) ++ sb)
    refine ⟨s, nodup_dedupList _, ?_, ?_⟩
    · intro m hm
      rw [mem_dedupList, List.mem_append] at hm
      cases hm with
      | inl h1 =>
        rw [List.mem_filter] at h1
        exact h1.2
      | inr h2 => exact hcb m h2
    · intro b hb m hms
      cases hb with
      | head =>
        by_cases hc : IsCanonMon deg m
        · apply hsa m
          intro hmsa
          apply hms
          rw [mem_dedupList, List.mem_append]
          left; rw [List.mem_filter]; exact ⟨hmsa, hc⟩
        · exact hca m hc
      | tail _ hbt =>
        apply hsb b hbt m
        intro hmsb
        apply hms
        rw [mem_dedupList, List.mem_append]
        right; exact hmsb

private theorem isHopfEndo_comp (deg : Nat → Nat) (Ψ₁ Ψ₂ : SymGr → SymGr)
    (h₁ : IsHopfEndo deg Ψ₁) (h₂ : IsHopfEndo deg Ψ₂) :
    IsHopfEndo deg (fun x => Ψ₁ (Ψ₂ x)) := by
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x hx; exact h₁.1.1.1 _ (h₂.1.1.1 _ hx)
  · intro x y hx hy; dsimp only
    rw [h₂.1.1.2.1 _ _ hx hy, h₁.1.1.2.1 _ _ (h₂.1.1.1 _ hx) (h₂.1.1.1 _ hy)]
  · intro c x hx; dsimp only
    rw [h₂.1.1.2.2 c _ hx, h₁.1.1.2.2 c _ (h₂.1.1.1 _ hx)]
  · dsimp only; rw [h₂.1.2.1, h₁.1.2.1]
  · intro x y hx hy; dsimp only
    rw [h₂.1.2.2 _ _ hx hy, h₁.1.2.2 _ _ (h₂.1.1.1 _ hx) (h₂.1.1.1 _ hy)]
  · -- IsComulEndo
    intro m hm
    dsimp only
    have hm_val : IsValidSym deg (symSingle m 1) := isValidSym_single hm 1
    have hx_val : IsValidSym deg (Ψ₂ (symSingle m 1)) := h₂.1.1.1 _ hm_val
    rcases valid_canon_supp hx_val with ⟨s₀, _, hs₀_c, hxEq⟩
    let splitPieces (p : RawMon) : List (RawMon × RawMon) :=
      (splitEvenBinom p.even).flatMap fun (el, er, _) =>
        (splitOdd p.odd).map fun (ol, or_, _) => (⟨el, ol⟩, ⟨er, or_⟩)
    let allSplitL : List RawMon := (s₀.flatMap splitPieces).map Prod.fst
    let allSplitR : List RawMon := (s₀.flatMap splitPieces).map Prod.snd
    have hSplitL_c : ∀ q ∈ allSplitL, IsCanonMon deg q := by
      intro q hq
      rw [List.mem_map] at hq
      rcases hq with ⟨⟨a, b⟩, hab, rfl⟩
      rw [List.mem_flatMap] at hab
      rcases hab with ⟨p, hp, hab⟩
      rcases isCanonMon_iff.mp (hs₀_c p hp) with ⟨hpe, hpo⟩
      rw [List.mem_flatMap] at hab
      rcases hab with ⟨⟨el, er, we⟩, hse, hab⟩
      rw [List.mem_map] at hab
      rcases hab with ⟨⟨ol, or_, wo⟩, hso, heq⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact isCanonMon_iff.mpr ⟨(splitEvenBinom_mem_spec hpe hse).1, (splitOdd_mem_spec hpo hso).1⟩
    have hSplitR_c : ∀ q ∈ allSplitR, IsCanonMon deg q := by
      intro q hq
      rw [List.mem_map] at hq
      rcases hq with ⟨⟨a, b⟩, hab, rfl⟩
      rw [List.mem_flatMap] at hab
      rcases hab with ⟨p, hp, hab⟩
      rcases isCanonMon_iff.mp (hs₀_c p hp) with ⟨hpe, hpo⟩
      rw [List.mem_flatMap] at hab
      rcases hab with ⟨⟨el, er, we⟩, hse, hab⟩
      rw [List.mem_map] at hab
      rcases hab with ⟨⟨ol, or_, wo⟩, hso, heq⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact isCanonMon_iff.mpr ⟨(splitEvenBinom_mem_spec hpe hse).2.1, (splitOdd_mem_spec hpo hso).2.1⟩
    let mPieces := splitPieces m
    have hmPieces_c : ∀ ab ∈ mPieces, IsCanonMon deg ab.1 ∧ IsCanonMon deg ab.2 := by
      intro ⟨a, b⟩ hab
      rcases isCanonMon_iff.mp hm with ⟨hme, hmo⟩
      rw [List.mem_flatMap] at hab
      rcases hab with ⟨⟨el, er, we⟩, hse, hab⟩
      rw [List.mem_map] at hab
      rcases hab with ⟨⟨ol, or_, wo⟩, hso, heq⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact ⟨isCanonMon_iff.mpr ⟨(splitEvenBinom_mem_spec hme hse).1, (splitOdd_mem_spec hmo hso).1⟩,
             isCanonMon_iff.mpr ⟨(splitEvenBinom_mem_spec hme hse).2.1, (splitOdd_mem_spec hmo hso).2.1⟩⟩
    rcases exists_common_supp mPieces (fun ab => Ψ₂ (symSingle ab.1 1))
      (fun ab hab => h₂.1.1.1 _ (isValidSym_single (hmPieces_c ab hab).1 1)) with ⟨su, _, hsu_c, hsu⟩
    rcases exists_common_supp mPieces (fun ab => Ψ₂ (symSingle ab.2 1))
      (fun ab hab => h₂.1.1.1 _ (isValidSym_single (hmPieces_c ab hab).2 1)) with ⟨sv, _, hsv_c, hsv⟩
    let s₁ := dedupList (allSplitL ++ su)
    let s₂ := dedupList (allSplitR ++ sv)
    have hs₁_nd : s₁.Nodup := nodup_dedupList _
    have hs₂_nd : s₂.Nodup := nodup_dedupList _
    have hs₁_c : ∀ q ∈ s₁, IsCanonMon deg q := by
      intro q hq; rw [mem_dedupList, List.mem_append] at hq
      cases hq with | inl h => exact hSplitL_c q h | inr h => exact hsu_c q h
    have hs₂_c : ∀ q ∈ s₂, IsCanonMon deg q := by
      intro q hq; rw [mem_dedupList, List.mem_append] at hq
      cases hq with | inl h => exact hSplitR_c q h | inr h => exact hsv_c q h
    have hLHS : symComul deg (Ψ₁ (Ψ₂ (symSingle m 1))) =
        tensorApply Ψ₁ s₁ s₂ (symComul deg (Ψ₂ (symSingle m 1))) := by
      conv_lhs => rw [hxEq]
      conv_rhs => rw [hxEq]
      rw [isLinearEndo_sum h₁.1.1 s₀ _ (fun p hp => isValidSym_smul _ (isValidSym_single (hs₀_c p hp) 1)),
          symComul_sum, symComul_sum, tensorApply_sum]
      funext r; unfold tensorSum
      apply sumQ_congr; intro p hp
      dsimp only
      rw [h₁.1.1.2.2 _ _ (isValidSym_single (hs₀_c p hp) 1),
          symComul_smul, symComul_smul, tensorApply_smul]
      congr 1
      have hpc := hs₀_c p hp
      rw [h₁.2.1 p hpc, symComul_single_eq_tensorSum deg hpc, tensorApply_sum]
      funext r'; unfold tensorSum
      apply sumQ_congr; intro ⟨el, er, we⟩ hse
      dsimp only
      change tensorSum (splitOdd p.odd) _ r' = tensorApply Ψ₁ s₁ s₂ (tensorSum (splitOdd p.odd) _) r'
      rw [tensorApply_sum]
      unfold tensorSum
      apply sumQ_congr; intro ⟨ol, or_, wo⟩ hso
      dsimp only
      rw [tensorApply_smul]
      have hmem_pair : ((⟨el, ol⟩ : RawMon), (⟨er, or_⟩ : RawMon)) ∈ splitPieces p := by
        rw [List.mem_flatMap]; refine ⟨(el, er, we), hse, ?_⟩
        rw [List.mem_map]; exact ⟨(ol, or_, wo), hso, rfl⟩
      have hmem1 : (⟨el, ol⟩ : RawMon) ∈ s₁ := by
        rw [mem_dedupList, List.mem_append]; left
        rw [List.mem_map]; refine ⟨(⟨el, ol⟩, ⟨er, or_⟩), ?_, rfl⟩
        rw [List.mem_flatMap]; exact ⟨p, hp, hmem_pair⟩
      have hmem2 : (⟨er, or_⟩ : RawMon) ∈ s₂ := by
        rw [mem_dedupList, List.mem_append]; left
        rw [List.mem_map]; refine ⟨(⟨el, ol⟩, ⟨er, or_⟩), ?_, rfl⟩
        rw [List.mem_flatMap]; exact ⟨p, hp, hmem_pair⟩
      have hten := tensorApply_symTensor h₁.1.1 hs₁_nd hs₂_nd hs₁_c hs₂_c
        (u := symSingle ⟨el, ol⟩ 1) (v := symSingle ⟨er, or_⟩ 1)
        (fun q hq => by unfold symSingle; simp [show q ≠ ⟨el, ol⟩ from fun h => hq (h ▸ hmem1)])
        (fun q hq => by unfold symSingle; simp [show q ≠ ⟨er, or_⟩ from fun h => hq (h ▸ hmem2)])
      rw [hten]
    rw [hLHS, h₂.2.1 m hm, tensorApply_sum]
    funext r; unfold tensorSum
    apply sumQ_congr; intro ⟨el, er, we⟩ hse
    dsimp only
    change tensorApply Ψ₁ s₁ s₂ (tensorSum (splitOdd m.odd) _) r = tensorSum (splitOdd m.odd) _ r
    rw [tensorApply_sum]
    unfold tensorSum
    apply sumQ_congr; intro ⟨ol, or_, wo⟩ hso
    dsimp only
    rw [tensorApply_smul]
    have hmem_m : ((⟨el, ol⟩ : RawMon), (⟨er, or_⟩ : RawMon)) ∈ mPieces := by
      rw [List.mem_flatMap]; refine ⟨(el, er, we), hse, ?_⟩
      rw [List.mem_map]; exact ⟨(ol, or_, wo), hso, rfl⟩
    have hten := tensorApply_symTensor h₁.1.1 hs₁_nd hs₂_nd hs₁_c hs₂_c
      (u := Ψ₂ (symSingle ⟨el, ol⟩ 1)) (v := Ψ₂ (symSingle ⟨er, or_⟩ 1))
      (fun q hq => hsu _ hmem_m q (fun h => hq (by rw [mem_dedupList, List.mem_append]; right; exact h)))
      (fun q hq => hsv _ hmem_m q (fun h => hq (by rw [mem_dedupList, List.mem_append]; right; exact h)))
    rw [hten]
  · intro x hx; dsimp only
    rw [h₁.2.2.1 _ (h₂.1.1.1 _ hx), h₂.2.2.1 _ hx]
  · intro x hx; dsimp only
    rw [h₂.2.2.2 _ hx, h₁.2.2.2 _ (h₂.1.1.1 _ hx)]

/-! ### Part 3B: Parity, Word Length, `evalMon` and Adams Extension -/

private def IsHomogParity (deg : Nat → Nat) (p : Nat) (x : SymGr) : Prop :=
  ∀ m, x m ≠ 0 → monDeg deg m % 2 = p % 2

private def IsHomogWordLen (n : Nat) (x : SymGr) : Prop :=
  ∀ m, x m ≠ 0 → monWordLen m = n

private theorem isHomogParity_one (deg : Nat → Nat) : IsHomogParity deg 0 symOne := by
  intro m hm
  by_cases h : m = emptyMon
  · subst h; rfl
  · exfalso; unfold symOne symSingle at hm; simp [h] at hm

private theorem isHomogParity_mul {deg : Nat → Nat} {p q : Nat} {x y : SymGr}
    (hx : IsHomogParity deg p x) (hy : IsHomogParity deg q y) :
    IsHomogParity deg (p + q) (symMul deg x y) := by
  intro m hm
  unfold symMul at hm
  by_cases hcm : isCanonMonB deg m = true
  · rw [if_pos hcm] at hm
    rcases isCanonMon_iff.mp hcm with ⟨hem, hom⟩
    have hne : ∃ ep ∈ splitEvenRaw m.even, ∃ ot ∈ splitOdd m.odd,
        x ⟨ep.1, ot.1⟩ ≠ 0 ∧ y ⟨ep.2, ot.2.1⟩ ≠ 0 := by
      by_contra hall
      apply hm
      apply sumQ_eq_zero; intro ⟨el, er⟩ hep
      apply sumQ_eq_zero; intro ⟨ol, or_, wo⟩ hot
      dsimp only
      by_cases hx0 : x ⟨el, ol⟩ = 0
      · rw [hx0, Rat.mul_zero, Rat.zero_mul]
      · have hy0 : y ⟨er, or_⟩ = 0 := by
          by_contra hy0; exact hall ⟨(el, er), hep, (ol, or_, wo), hot, hx0, hy0⟩
        rw [hy0, Rat.mul_zero]
    rcases hne with ⟨⟨el, er⟩, hse, ⟨ol, or_, wo⟩, hso, hxn, hyn⟩
    rcases splitEvenRaw_mem_spec hem hse with ⟨hel, her, _, _, _⟩
    rcases splitOdd_mem_spec hom hso with ⟨hol, hor, hmo, _, _, _⟩
    have hlen : m.odd.length = ol.length + or_.length := mergeOdd_length hol hor hmo
    have h1 := hx ⟨el, ol⟩ hxn
    have h2 := hy ⟨er, or_⟩ hyn
    rw [monDeg_mod_two hcm, hlen]
    rw [monDeg_mod_two (isCanonMon_iff.mpr ⟨hel, hol⟩)] at h1
    rw [monDeg_mod_two (isCanonMon_iff.mpr ⟨her, hor⟩)] at h2
    dsimp only at h1 h2
    omega
  · rw [if_neg hcm] at hm; exact absurd rfl hm

private theorem isHomogWordLen_one : IsHomogWordLen 0 symOne := by
  intro m hm
  by_cases h : m = emptyMon
  · subst h; rfl
  · exfalso; unfold symOne symSingle at hm; simp [h] at hm

private theorem isHomogWordLen_mul {deg : Nat → Nat} {n₁ n₂ : Nat} {x y : SymGr}
    (hx : IsHomogWordLen n₁ x) (hy : IsHomogWordLen n₂ y) :
    IsHomogWordLen (n₁ + n₂) (symMul deg x y) := by
  intro m hm
  unfold symMul at hm
  by_cases hcm : isCanonMonB deg m = true
  · rw [if_pos hcm] at hm
    rcases isCanonMon_iff.mp hcm with ⟨hem, hom⟩
    have hne : ∃ ep ∈ splitEvenRaw m.even, ∃ ot ∈ splitOdd m.odd,
        x ⟨ep.1, ot.1⟩ ≠ 0 ∧ y ⟨ep.2, ot.2.1⟩ ≠ 0 := by
      by_contra hall
      apply hm
      apply sumQ_eq_zero; intro ⟨el, er⟩ hep
      apply sumQ_eq_zero; intro ⟨ol, or_, wo⟩ hot
      dsimp only
      by_cases hx0 : x ⟨el, ol⟩ = 0
      · rw [hx0, Rat.mul_zero, Rat.zero_mul]
      · have hy0 : y ⟨er, or_⟩ = 0 := by
          by_contra hy0; exact hall ⟨(el, er), hep, (ol, or_, wo), hot, hx0, hy0⟩
        rw [hy0, Rat.mul_zero]
    rcases hne with ⟨⟨el, er⟩, hse, ⟨ol, or_, wo⟩, hso, hxn, hyn⟩
    rcases splitEvenRaw_mem_spec hem hse with ⟨_, _, hme, _, _⟩
    rcases splitOdd_mem_spec hom hso with ⟨hol, hor, hmo, _, _, _⟩
    have h1 := hx ⟨el, ol⟩ hxn
    have h2 := hy ⟨er, or_⟩ hyn
    unfold monWordLen at h1 h2 ⊢
    dsimp only at h1 h2
    rw [← hme, monWordLen_mergeEven, mergeOdd_length hol hor hmo]
    omega
  · rw [if_neg hcm] at hm; exact absurd rfl hm

private theorem symAntipode_of_homogWordLen {n : Nat} {x : SymGr}
    (hx : IsHomogWordLen n x) :
    symAntipode x = symSmul (signQ n) x := by
  funext m
  unfold symAntipode symSmul
  by_cases hm : x m = 0
  · rw [hm, Rat.mul_zero, Rat.mul_zero]
  · rw [hx m hm]

private theorem symMul_comm_parity {deg : Nat → Nat} {p q : Nat} {x y : SymGr}
    (hvx : IsValidSym deg x) (hvy : IsValidSym deg y)
    (hpx : IsHomogParity deg p x) (hpy : IsHomogParity deg q y) :
    symMul deg x y = symSmul (signQ (p * q)) (symMul deg y x) := by
  rcases valid_canon_supp hvx with ⟨sx, _, hcx, hxEq⟩
  rcases valid_canon_supp hvy with ⟨sy, _, hcy, hyEq⟩
  conv_lhs => rw [hxEq, hyEq]
  conv_rhs => rw [hxEq, hyEq]
  rw [symMul_sum_left, symMul_sum_left]
  funext m
  have h1 : symSum sx (fun m₁ => symMul deg (symSmul (x m₁) (symSingle m₁ 1))
      (symSum sy fun m₂ => symSmul (y m₂) (symSingle m₂ 1))) m =
      sumQ sx fun m₁ => sumQ sy fun m₂ =>
        symMul deg (symSmul (x m₁) (symSingle m₁ 1)) (symSmul (y m₂) (symSingle m₂ 1)) m := by
    change sumQ sx (fun m₁ => symMul deg (symSmul (x m₁) (symSingle m₁ 1)) (symSum sy fun m₂ => symSmul (y m₂) (symSingle m₂ 1)) m) = _
    apply sumQ_congr; intro m₁ _; rw [symMul_sum_right]; rfl
  have h2 : symSmul (signQ (p * q)) (symSum sy (fun m₂ => symMul deg (symSmul (y m₂) (symSingle m₂ 1))
      (symSum sx fun m₁ => symSmul (x m₁) (symSingle m₁ 1)))) m =
      sumQ sy fun m₂ => sumQ sx fun m₁ =>
        signQ (p * q) * symMul deg (symSmul (y m₂) (symSingle m₂ 1)) (symSmul (x m₁) (symSingle m₁ 1)) m := by
    change signQ (p * q) * sumQ sy (fun m₂ => symMul deg (symSmul (y m₂) (symSingle m₂ 1)) (symSum sx fun m₁ => symSmul (x m₁) (symSingle m₁ 1)) m) = _
    rw [← sumQ_mul_left]
    apply sumQ_congr; intro m₂ _; rw [symMul_sum_right]; unfold symSum; exact (sumQ_mul_left _ _ _).symm
  rw [h1, h2, sumQ_swap sy sx]
  apply sumQ_congr; intro m₁ hm₁
  apply sumQ_congr; intro m₂ hm₂
  rw [symMul_smul_left, symMul_smul_right, symMul_smul_left, symMul_smul_right]
  by_cases hx0 : x m₁ = 0
  · unfold symSmul; rw [hx0, Rat.zero_mul, Rat.zero_mul, Rat.mul_zero, Rat.mul_zero]
  · by_cases hy0 : y m₂ = 0
    · unfold symSmul; rw [hy0, Rat.zero_mul, Rat.mul_zero, Rat.zero_mul, Rat.mul_zero]
    · rw [symMul_comm_single deg m₁ m₂ (hcx m₁ hm₁) (hcy m₂ hm₂)]
      have hmod : (monDeg deg m₁ * monDeg deg m₂) % 2 = (p * q) % 2 := by
        have ha := hpx m₁ hx0
        have hb := hpy m₂ hy0
        rw [Nat.mul_mod, ha, hb, ← Nat.mul_mod]
      rw [signQ_eq_of_mod_eq hmod]
      unfold symSmul
      calc x m₁ * (y m₂ * (signQ (p * q) * symMul deg (symSingle m₂ 1) (symSingle m₁ 1) m))
          = (x m₁ * y m₂) * (signQ (p * q) * symMul deg (symSingle m₂ 1) (symSingle m₁ 1) m) := (Rat.mul_assoc _ _ _).symm
        _ = (y m₂ * x m₁) * (signQ (p * q) * symMul deg (symSingle m₂ 1) (symSingle m₁ 1) m) := by rw [Rat.mul_comm (x m₁)]
        _ = ((y m₂ * x m₁) * signQ (p * q)) * symMul deg (symSingle m₂ 1) (symSingle m₁ 1) m := (Rat.mul_assoc _ _ _).symm
        _ = (signQ (p * q) * (y m₂ * x m₁)) * symMul deg (symSingle m₂ 1) (symSingle m₁ 1) m := by rw [Rat.mul_comm _ (signQ (p * q))]
        _ = signQ (p * q) * ((y m₂ * x m₁) * symMul deg (symSingle m₂ 1) (symSingle m₁ 1) m) := Rat.mul_assoc _ _ _
        _ = signQ (p * q) * (y m₂ * (x m₁ * symMul deg (symSingle m₂ 1) (symSingle m₁ 1) m)) := by rw [Rat.mul_assoc (y m₂)]

private theorem symMul_self_odd {deg : Nat → Nat} {x : SymGr}
    (hvx : IsValidSym deg x) (hpx : IsHomogParity deg 1 x) :
    symMul deg x x = (fun _ => 0) := by
  have hcomm := symMul_comm_parity hvx hvx hpx hpx
  funext m
  have hm := congrFun hcomm m
  unfold symSmul at hm
  have hs : signQ (1 * 1) = -1 := rfl
  rw [hs] at hm
  set v := symMul deg x x m
  have hneg : (-1 : ℚ) + 1 = 0 := by rw [Rat.add_comm]; exact Rat.add_neg_cancel 1
  have h2eq : (2 : ℚ) = (1 : ℚ) + 1 := natCast_add_q 1 1
  have h2 : (2 : ℚ) * v = 0 := by
    calc (2 : ℚ) * v
        = ((1 : ℚ) + 1) * v := by rw [h2eq]
      _ = 1 * v + 1 * v := Rat.add_mul 1 1 v
      _ = v + 1 * v := by rw [Rat.one_mul]
      _ = (-1) * v + 1 * v := congrArg (· + 1 * v) hm
      _ = (-1 + 1) * v := (Rat.add_mul (-1) 1 v).symm
      _ = 0 * v := by rw [hneg]
      _ = 0 := Rat.zero_mul v
  have hne : (2 : ℚ) ≠ 0 := by decide
  calc v
      = 1 * v := (Rat.one_mul v).symm
    _ = ((2 : ℚ)⁻¹ * 2) * v := by rw [Rat.inv_mul_cancel _ hne]
    _ = (2 : ℚ)⁻¹ * ((2 : ℚ) * v) := Rat.mul_assoc _ _ _
    _ = (2 : ℚ)⁻¹ * 0 := by rw [h2]
    _ = 0 := Rat.mul_zero _

private theorem symMulTensor_tensor_parity {deg : Nat → Nat} {p q : Nat}
    {a₁ a₂ b₁ b₂ : SymGr}
    (ha₂ : IsHomogParity deg p a₂) (hb₁ : IsHomogParity deg q b₁) :
    symMulTensor deg (symTensor a₁ a₂) (symTensor b₁ b₂) =
      tensorSmul (signQ (p * q)) (symTensor (symMul deg a₁ b₁) (symMul deg a₂ b₂)) := by
  funext ⟨m₁, m₂⟩
  unfold symMulTensor tensorSmul symTensor symMul
  dsimp only
  by_cases h12 : isCanonMonB deg m₁ = true ∧ isCanonMonB deg m₂ = true
  · rcases h12 with ⟨h1, h2⟩
    have h12b : (isCanonMonB deg m₁ && isCanonMonB deg m₂) = true := by simp [h1, h2]
    rw [if_pos h12b, if_pos h1, if_pos h2]
    rw [← sumQ_mul_right, ← sumQ_mul_left]
    apply sumQ_congr; intro ⟨el₁, el₂⟩ _
    dsimp only
    rw [← sumQ_mul_right, ← sumQ_mul_left]
    apply sumQ_congr; intro ⟨ol₁, ol₂, wl⟩ _
    dsimp only
    rw [← sumQ_mul_left, ← sumQ_mul_left]
    apply sumQ_congr; intro ⟨er₁, er₂⟩ _
    dsimp only
    rw [← sumQ_mul_left, ← sumQ_mul_left]
    apply sumQ_congr; intro ⟨or₁, or₂, wr⟩ _
    dsimp only
    by_cases hza2 : a₂ ⟨er₁, or₁⟩ = 0
    · simp only [hza2, Rat.mul_zero, Rat.zero_mul]
    · by_cases hzb1 : b₁ ⟨el₂, ol₂⟩ = 0
      · simp only [hzb1, Rat.mul_zero, Rat.zero_mul]
      · have hmod : (monDeg deg ⟨er₁, or₁⟩ * monDeg deg ⟨el₂, ol₂⟩) % 2 = (p * q) % 2 := by
          rw [Nat.mul_mod, ha₂ _ hza2, hb₁ _ hzb1, ← Nat.mul_mod]
        rw [signQ_eq_of_mod_eq hmod]
        calc wl * wr * signQ (p * q) * (a₁ ⟨el₁, ol₁⟩ * a₂ ⟨er₁, or₁⟩) * (b₁ ⟨el₂, ol₂⟩ * b₂ ⟨er₂, or₂⟩)
            = signQ (p * q) * (wl * wr * (a₁ ⟨el₁, ol₁⟩ * a₂ ⟨er₁, or₁⟩) * (b₁ ⟨el₂, ol₂⟩ * b₂ ⟨er₂, or₂⟩)) := by
              rw [Rat.mul_comm (wl * wr) (signQ (p * q)), Rat.mul_assoc (signQ (p * q)), Rat.mul_assoc (signQ (p * q))]
          _ = signQ (p * q) * ((wl * a₁ ⟨el₁, ol₁⟩ * b₁ ⟨el₂, ol₂⟩) * (wr * a₂ ⟨er₁, or₁⟩ * b₂ ⟨er₂, or₂⟩)) := by
              congr 1
              calc wl * wr * (a₁ ⟨el₁, ol₁⟩ * a₂ ⟨er₁, or₁⟩) * (b₁ ⟨el₂, ol₂⟩ * b₂ ⟨er₂, or₂⟩)
                  = ((wl * a₁ ⟨el₁, ol₁⟩) * (wr * a₂ ⟨er₁, or₁⟩)) * (b₁ ⟨el₂, ol₂⟩ * b₂ ⟨er₂, or₂⟩) := by
                    congr 1
                    calc wl * wr * (a₁ ⟨el₁, ol₁⟩ * a₂ ⟨er₁, or₁⟩)
                        = wl * (wr * (a₁ ⟨el₁, ol₁⟩ * a₂ ⟨er₁, or₁⟩)) := Rat.mul_assoc _ _ _
                      _ = wl * ((wr * a₁ ⟨el₁, ol₁⟩) * a₂ ⟨er₁, or₁⟩) := by rw [Rat.mul_assoc wr]
                      _ = wl * ((a₁ ⟨el₁, ol₁⟩ * wr) * a₂ ⟨er₁, or₁⟩) := by rw [Rat.mul_comm wr]
                      _ = wl * (a₁ ⟨el₁, ol₁⟩ * (wr * a₂ ⟨er₁, or₁⟩)) := by rw [Rat.mul_assoc (a₁ _)]
                      _ = (wl * a₁ ⟨el₁, ol₁⟩) * (wr * a₂ ⟨er₁, or₁⟩) := (Rat.mul_assoc _ _ _).symm
                _ = (wl * a₁ ⟨el₁, ol₁⟩ * b₁ ⟨el₂, ol₂⟩) * (wr * a₂ ⟨er₁, or₁⟩ * b₂ ⟨er₂, or₂⟩) := by
                    calc ((wl * a₁ ⟨el₁, ol₁⟩) * (wr * a₂ ⟨er₁, or₁⟩)) * (b₁ ⟨el₂, ol₂⟩ * b₂ ⟨er₂, or₂⟩)
                        = (wl * a₁ ⟨el₁, ol₁⟩) * ((wr * a₂ ⟨er₁, or₁⟩) * (b₁ ⟨el₂, ol₂⟩ * b₂ ⟨er₂, or₂⟩)) := Rat.mul_assoc _ _ _
                      _ = (wl * a₁ ⟨el₁, ol₁⟩) * (((wr * a₂ ⟨er₁, or₁⟩) * b₁ ⟨el₂, ol₂⟩) * b₂ ⟨er₂, or₂⟩) := by rw [Rat.mul_assoc (wr * _)]
                      _ = (wl * a₁ ⟨el₁, ol₁⟩) * ((b₁ ⟨el₂, ol₂⟩ * (wr * a₂ ⟨er₁, or₁⟩)) * b₂ ⟨er₂, or₂⟩) := by rw [Rat.mul_comm (wr * _)]
                      _ = (wl * a₁ ⟨el₁, ol₁⟩) * (b₁ ⟨el₂, ol₂⟩ * ((wr * a₂ ⟨er₁, or₁⟩) * b₂ ⟨er₂, or₂⟩)) := by rw [Rat.mul_assoc (b₁ _)]
                      _ = (wl * a₁ ⟨el₁, ol₁⟩ * b₁ ⟨el₂, ol₂⟩) * (wr * a₂ ⟨er₁, or₁⟩ * b₂ ⟨er₂, or₂⟩) := (Rat.mul_assoc _ _ _).symm
  · have h12f : ¬ (isCanonMonB deg m₁ && isCanonMonB deg m₂) = true := by
      intro h; exact h12 (Bool.and_eq_true _ _ |>.mp h)
    rw [if_neg h12f]
    by_cases h1 : isCanonMonB deg m₁ = true
    · have h2 : ¬ isCanonMonB deg m₂ = true := fun h => h12 ⟨h1, h⟩
      rw [if_neg h2, Rat.mul_zero, Rat.mul_zero]
    · rw [if_neg h1, Rat.zero_mul, Rat.mul_zero]

private def symPow (deg : Nat → Nat) (x : SymGr) : Nat → SymGr
  | 0 => symOne
  | n + 1 => symMul deg x (symPow deg x n)

private def evalEven (deg : Nat → Nat) (φ : Nat → SymGr) : List (Nat × Nat) → SymGr
  | [] => symOne
  | (i, e) :: rest => symMul deg (symPow deg (φ i) e) (evalEven deg φ rest)

private def evalOdd (deg : Nat → Nat) (φ : Nat → SymGr) : List Nat → SymGr
  | [] => symOne
  | i :: rest => symMul deg (φ i) (evalOdd deg φ rest)

private def evalMon (deg : Nat → Nat) (φ : Nat → SymGr) (m : RawMon) : SymGr :=
  symMul deg (evalEven deg φ m.even) (evalOdd deg φ m.odd)

private theorem symPow_valid {deg : Nat → Nat} {x : SymGr} (hx : IsValidSym deg x) :
    ∀ n, IsValidSym deg (symPow deg x n)
  | 0 => isValidSym_one deg
  | n + 1 => isValidSym_mul hx (symPow_valid hx n)

private theorem symPow_parity {deg : Nat → Nat} {x : SymGr} (hx : IsHomogParity deg 0 x) :
    ∀ n, IsHomogParity deg 0 (symPow deg x n)
  | 0 => isHomogParity_one deg
  | n + 1 => isHomogParity_mul hx (symPow_parity hx n)

private theorem symPow_wordLen {deg : Nat → Nat} {x : SymGr} (hx : IsHomogWordLen 1 x) :
    ∀ n, IsHomogWordLen n (symPow deg x n)
  | 0 => isHomogWordLen_one
  | n + 1 => by
    intro m hm
    have h : IsHomogWordLen (1 + n) (symMul deg x (symPow deg x n)) :=
      isHomogWordLen_mul hx (symPow_wordLen hx n)
    have h1 := h m hm
    omega

private theorem symPow_add {deg : Nat → Nat} {x : SymGr} (hx : IsValidSym deg x) :
    ∀ a b, symMul deg (symPow deg x a) (symPow deg x b) = symPow deg x (a + b)
  | 0, b => by
    change symMul deg symOne (symPow deg x b) = symPow deg x (0 + b)
    rw [symMul_one_left deg _ (symPow_valid hx b), Nat.zero_add]
  | a + 1, b => by
    have hadd : (a + 1) + b = (a + b) + 1 := by omega
    rw [hadd]
    change symMul deg (symMul deg x (symPow deg x a)) (symPow deg x b) =
      symMul deg x (symPow deg x (a + b))
    rw [symMul_assoc_valid deg x _ _ hx (symPow_valid hx a) (symPow_valid hx b),
        symPow_add hx a b]

private theorem evalEven_valid {deg : Nat → Nat} {φ : Nat → SymGr} (hv : ∀ i, IsValidSym deg (φ i)) :
    ∀ xs, IsValidSym deg (evalEven deg φ xs)
  | [] => isValidSym_one deg
  | (i, e) :: rest => isValidSym_mul (symPow_valid (hv i) e) (evalEven_valid hv rest)

private theorem evalOdd_valid {deg : Nat → Nat} {φ : Nat → SymGr} (hv : ∀ i, IsValidSym deg (φ i)) :
    ∀ os, IsValidSym deg (evalOdd deg φ os)
  | [] => isValidSym_one deg
  | i :: rest => isValidSym_mul (hv i) (evalOdd_valid hv rest)

private theorem evalMon_valid {deg : Nat → Nat} {φ : Nat → SymGr} (hv : ∀ i, IsValidSym deg (φ i))
    (m : RawMon) : IsValidSym deg (evalMon deg φ m) :=
  isValidSym_mul (evalEven_valid hv m.even) (evalOdd_valid hv m.odd)

private theorem evalEven_parity {deg : Nat → Nat} {φ : Nat → SymGr}
    (hp : ∀ i m, φ i m ≠ 0 → monDeg deg m % 2 = deg i % 2) :
    ∀ {xs}, isCanonEvenB deg xs = true → IsHomogParity deg 0 (evalEven deg φ xs)
  | [], _ => isHomogParity_one deg
  | (i, e) :: rest, hc => by
    rcases isCanonEvenB_cons.mp hc with ⟨hdeg, _, hrest, _⟩
    have hpi : IsHomogParity deg 0 (φ i) := fun m hm => by rw [hp i m hm, hdeg]
    exact isHomogParity_mul (symPow_parity hpi e) (evalEven_parity hp hrest)

private theorem evalOdd_parity {deg : Nat → Nat} {φ : Nat → SymGr}
    (hp : ∀ i m, φ i m ≠ 0 → monDeg deg m % 2 = deg i % 2) :
    ∀ {os}, isCanonOddB deg os = true → IsHomogParity deg os.length (evalOdd deg φ os)
  | [], _ => isHomogParity_one deg
  | i :: rest, hc => by
    rcases isCanonOddB_cons.mp hc with ⟨hdeg, hrest, _⟩
    have hpi : IsHomogParity deg 1 (φ i) := fun m hm => by rw [hp i m hm, hdeg]
    have h := isHomogParity_mul hpi (evalOdd_parity hp hrest)
    intro m hm
    have h1 := h m hm
    have hlen : (i :: rest).length = 1 + rest.length := by simp [Nat.add_comm]
    rw [hlen]; exact h1

private theorem evalEven_wordLen {deg : Nat → Nat} {φ : Nat → SymGr}
    (hw : ∀ i, IsHomogWordLen 1 (φ i)) :
    ∀ xs, IsHomogWordLen (xs.foldr (fun p acc => p.2 + acc) 0) (evalEven deg φ xs)
  | [] => isHomogWordLen_one
  | (i, e) :: rest => isHomogWordLen_mul (symPow_wordLen (hw i) e) (evalEven_wordLen hw rest)

private theorem evalOdd_wordLen {deg : Nat → Nat} {φ : Nat → SymGr}
    (hw : ∀ i, IsHomogWordLen 1 (φ i)) :
    ∀ os, IsHomogWordLen os.length (evalOdd deg φ os)
  | [] => isHomogWordLen_one
  | i :: rest => by
    intro m hm
    have h : IsHomogWordLen (1 + rest.length) (symMul deg (φ i) (evalOdd deg φ rest)) :=
      isHomogWordLen_mul (hw i) (evalOdd_wordLen hw rest)
    have h1 := h m hm
    simp only [List.length_cons]; omega

private theorem evalMon_wordLen {deg : Nat → Nat} {φ : Nat → SymGr}
    (hw : ∀ i, IsHomogWordLen 1 (φ i)) (m : RawMon) :
    IsHomogWordLen (monWordLen m) (evalMon deg φ m) :=
  isHomogWordLen_mul (evalEven_wordLen hw m.even) (evalOdd_wordLen hw m.odd)

private theorem evalEven_mergeEven {deg : Nat → Nat} {φ : Nat → SymGr}
    (hv : ∀ i, IsValidSym deg (φ i))
    (hp : ∀ i m, φ i m ≠ 0 → monDeg deg m % 2 = deg i % 2) :
    ∀ {xs ys}, isCanonEvenB deg xs = true → isCanonEvenB deg ys = true →
      symMul deg (evalEven deg φ xs) (evalEven deg φ ys) = evalEven deg φ (mergeEven xs ys)
  | [], ys, _, _ => by
    change symMul deg symOne (evalEven deg φ ys) = evalEven deg φ (mergeEven [] ys)
    rw [mergeEven_nil_left, symMul_one_left deg _ (evalEven_valid hv ys)]
  | xs, [], _, _ => by
    change symMul deg (evalEven deg φ xs) symOne = evalEven deg φ (mergeEven xs [])
    rw [mergeEven_nil_right, symMul_one_right deg _ (evalEven_valid hv xs)]
  | (i, a) :: xs, (j, b) :: ys, hcx, hcy => by
    rcases isCanonEvenB_cons.mp hcx with ⟨hdi, _, hxs, _⟩
    rcases isCanonEvenB_cons.mp hcy with ⟨hdj, _, hys, _⟩
    have hpi : IsHomogParity deg 0 (φ i) := fun m hm => by rw [hp i m hm, hdi]
    have hpj : IsHomogParity deg 0 (φ j) := fun m hm => by rw [hp j m hm, hdj]
    have hpa := symPow_parity hpi a
    have hpb := symPow_parity hpj b
    have hva := symPow_valid (hv i) a
    have hvb := symPow_valid (hv j) b
    have hvxs := evalEven_valid hv xs
    have hvys := evalEven_valid hv ys
    have hpxs := evalEven_parity hp hxs
    unfold mergeEven
    by_cases hlt : i < j
    · rw [if_pos hlt]
      change symMul deg (symMul deg (symPow deg (φ i) a) (evalEven deg φ xs)) (evalEven deg φ ((j, b) :: ys)) =
        symMul deg (symPow deg (φ i) a) (evalEven deg φ (mergeEven xs ((j, b) :: ys)))
      rw [symMul_assoc_valid deg _ _ _ hva hvxs (evalEven_valid hv ((j, b) :: ys)),
          evalEven_mergeEven hv hp hxs hcy]
    · rw [if_neg hlt]
      by_cases hji : j < i
      · rw [if_pos hji]
        have hcomm : symMul deg (evalEven deg φ ((i, a) :: xs)) (symPow deg (φ j) b) =
            symMul deg (symPow deg (φ j) b) (evalEven deg φ ((i, a) :: xs)) := by
          rw [symMul_comm_parity (evalEven_valid hv ((i, a) :: xs)) hvb (evalEven_parity hp hcx) hpb]
          funext m; unfold symSmul; rw [signQ_zero, Rat.one_mul]
        change symMul deg (evalEven deg φ ((i, a) :: xs)) (symMul deg (symPow deg (φ j) b) (evalEven deg φ ys)) =
          symMul deg (symPow deg (φ j) b) (evalEven deg φ (mergeEven ((i, a) :: xs) ys))
        calc symMul deg (evalEven deg φ ((i, a) :: xs)) (symMul deg (symPow deg (φ j) b) (evalEven deg φ ys))
            = symMul deg (symMul deg (evalEven deg φ ((i, a) :: xs)) (symPow deg (φ j) b))
                (evalEven deg φ ys) :=
              (symMul_assoc_valid deg _ _ _ (evalEven_valid hv ((i, a) :: xs)) hvb hvys).symm
          _ = symMul deg (symMul deg (symPow deg (φ j) b) (evalEven deg φ ((i, a) :: xs)))
                (evalEven deg φ ys) := by rw [hcomm]
          _ = symMul deg (symPow deg (φ j) b)
                (symMul deg (evalEven deg φ ((i, a) :: xs)) (evalEven deg φ ys)) :=
              symMul_assoc_valid deg _ _ _ hvb (evalEven_valid hv ((i, a) :: xs)) hvys
          _ = symMul deg (symPow deg (φ j) b) (evalEven deg φ (mergeEven ((i, a) :: xs) ys)) := by
              rw [evalEven_mergeEven hv hp hcx hys]
      · rw [if_neg hji]
        have heq : i = j := by omega
        subst heq
        have hcomm : symMul deg (evalEven deg φ xs) (symPow deg (φ i) b) =
            symMul deg (symPow deg (φ i) b) (evalEven deg φ xs) := by
          rw [symMul_comm_parity hvxs hvb hpxs hpb]
          funext m; unfold symSmul; rw [signQ_zero, Rat.one_mul]
        change symMul deg (symMul deg (symPow deg (φ i) a) (evalEven deg φ xs))
                          (symMul deg (symPow deg (φ i) b) (evalEven deg φ ys)) =
          symMul deg (symPow deg (φ i) (a + b)) (evalEven deg φ (mergeEven xs ys))
        calc symMul deg (symMul deg (symPow deg (φ i) a) (evalEven deg φ xs))
                        (symMul deg (symPow deg (φ i) b) (evalEven deg φ ys))
            = symMul deg (symPow deg (φ i) a)
                (symMul deg (evalEven deg φ xs) (symMul deg (symPow deg (φ i) b) (evalEven deg φ ys))) :=
              symMul_assoc_valid deg _ _ _ hva hvxs (isValidSym_mul hvb hvys)
          _ = symMul deg (symPow deg (φ i) a)
                (symMul deg (symMul deg (evalEven deg φ xs) (symPow deg (φ i) b)) (evalEven deg φ ys)) := by
              rw [symMul_assoc_valid deg _ _ _ hvxs hvb hvys]
          _ = symMul deg (symPow deg (φ i) a)
                (symMul deg (symMul deg (symPow deg (φ i) b) (evalEven deg φ xs)) (evalEven deg φ ys)) := by
              rw [hcomm]
          _ = symMul deg (symPow deg (φ i) a)
                (symMul deg (symPow deg (φ i) b) (symMul deg (evalEven deg φ xs) (evalEven deg φ ys))) := by
              rw [symMul_assoc_valid deg _ _ _ hvb hvxs hvys]
          _ = symMul deg (symMul deg (symPow deg (φ i) a) (symPow deg (φ i) b))
                (symMul deg (evalEven deg φ xs) (evalEven deg φ ys)) :=
              (symMul_assoc_valid deg _ _ _ hva hvb (isValidSym_mul hvxs hvys)).symm
          _ = symMul deg (symPow deg (φ i) (a + b)) (evalEven deg φ (mergeEven xs ys)) := by
              rw [symPow_add (hv i) a b, evalEven_mergeEven hv hp hxs hys]

private theorem evalOdd_mergeOdd {deg : Nat → Nat} {φ : Nat → SymGr}
    (hv : ∀ i, IsValidSym deg (φ i))
    (hp : ∀ i m, φ i m ≠ 0 → monDeg deg m % 2 = deg i % 2) :
    ∀ {xs ys}, isCanonOddB deg xs = true → isCanonOddB deg ys = true →
      symMul deg (evalOdd deg φ xs) (evalOdd deg φ ys) =
        match mergeOdd xs ys with
        | none => fun _ => 0
        | some zs => symSmul (signQ (invCount xs ys)) (evalOdd deg φ zs)
  | [], ys, _, _ => by
    change symMul deg symOne (evalOdd deg φ ys) = _
    rw [mergeOdd_nil_left, invCount_nil_left, signQ_zero,
        symMul_one_left deg _ (evalOdd_valid hv ys)]
    funext m; dsimp only; unfold symSmul; rw [Rat.one_mul]
  | xs, [], _, _ => by
    change symMul deg (evalOdd deg φ xs) symOne = _
    rw [mergeOdd_nil_right, invCount_nil_right, signQ_zero,
        symMul_one_right deg _ (evalOdd_valid hv xs)]
    funext m; dsimp only; unfold symSmul; rw [Rat.one_mul]
  | i :: xs, j :: ys, hcx, hcy => by
    rcases isCanonOddB_cons.mp hcx with ⟨hdi, hxs, hixs⟩
    rcases isCanonOddB_cons.mp hcy with ⟨hdj, hys, hjys⟩
    have hpi : IsHomogParity deg 1 (φ i) := fun m hm => by rw [hp i m hm, hdi]
    have hpj : IsHomogParity deg 1 (φ j) := fun m hm => by rw [hp j m hm, hdj]
    unfold mergeOdd
    by_cases hlt : i < j
    · rw [if_pos hlt]
      have hinv : invCount (i :: xs) (j :: ys) = invCount xs (j :: ys) := by
        rw [invCount_cons_left]
        have hfilt : (j :: ys).filter (fun y => decide (y < i)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro y hy
          have hiy : i < y := by
            cases hy with
            | head => exact hlt
            | tail _ hyt => exact Nat.lt_trans hlt (hjys y hyt)
          simp [Nat.not_lt.mpr (Nat.le_of_lt hiy)]
        rw [hfilt]; simp
      rw [hinv]
      change symMul deg (symMul deg (φ i) (evalOdd deg φ xs)) (evalOdd deg φ (j :: ys)) = _
      rw [symMul_assoc_valid deg _ _ _ (hv i) (evalOdd_valid hv xs) (evalOdd_valid hv (j :: ys))]
      rw [evalOdd_mergeOdd hv hp hxs hcy]
      cases hmo : mergeOdd xs (j :: ys) with
      | none => exact symMul_zero_right deg (φ i)
      | some zs =>
        simp only [Option.map_some]
        rw [symMul_smul_right]
        rfl
    · rw [if_neg hlt]
      by_cases hji : j < i
      · rw [if_pos hji]
        have hinv : invCount (i :: xs) (j :: ys) = (i :: xs).length + invCount (i :: xs) ys := by
          rw [invCount_cons_right]
          have hfilt : (i :: xs).filter (fun x => decide (j < x)) = i :: xs := by
            apply List.filter_eq_self.mpr
            intro x hx
            have hjx : j < x := by
              cases hx with
              | head => exact hji
              | tail _ hxt => exact Nat.lt_trans hji (hixs x hxt)
            simp [hjx]
          rw [hfilt]
        have hcomm := symMul_comm_parity (evalOdd_valid hv (i :: xs)) (hv j) (evalOdd_parity hp hcx) hpj
        have hstep : symMul deg (evalOdd deg φ (i :: xs)) (evalOdd deg φ (j :: ys)) =
            symSmul (signQ ((i :: xs).length))
              (symMul deg (φ j) (symMul deg (evalOdd deg φ (i :: xs)) (evalOdd deg φ ys))) := by
          calc symMul deg (evalOdd deg φ (i :: xs)) (symMul deg (φ j) (evalOdd deg φ ys))
              = symMul deg (symMul deg (evalOdd deg φ (i :: xs)) (φ j)) (evalOdd deg φ ys) :=
                (symMul_assoc_valid deg _ _ _ (evalOdd_valid hv (i :: xs)) (hv j) (evalOdd_valid hv ys)).symm
            _ = symMul deg (symSmul (signQ ((i :: xs).length * 1)) (symMul deg (φ j) (evalOdd deg φ (i :: xs)))) (evalOdd deg φ ys) := by
                rw [hcomm]
            _ = symSmul (signQ ((i :: xs).length))
                  (symMul deg (φ j) (symMul deg (evalOdd deg φ (i :: xs)) (evalOdd deg φ ys))) := by
                rw [Nat.mul_one, symMul_smul_left,
                    symMul_assoc_valid deg _ _ _ (hv j) (evalOdd_valid hv (i :: xs)) (evalOdd_valid hv ys)]
        rw [hstep, evalOdd_mergeOdd hv hp hcx hys]
        cases hmo : mergeOdd (i :: xs) ys with
        | none =>
          rw [symMul_zero_right]
          funext m; unfold symSmul; exact Rat.mul_zero _
        | some zs =>
          simp only [Option.map_some]
          rw [symMul_smul_right, hinv, signQ_add]
          funext m; unfold symSmul; exact (Rat.mul_assoc _ _ _).symm
      · rw [if_neg hji]
        have heq : i = j := by omega
        subst heq
        have hcomm := symMul_comm_parity (evalOdd_valid hv xs) (hv i) (evalOdd_parity hp hxs) hpi
        change symMul deg (symMul deg (φ i) (evalOdd deg φ xs)) (symMul deg (φ i) (evalOdd deg φ ys)) = fun _ => 0
        calc symMul deg (symMul deg (φ i) (evalOdd deg φ xs)) (symMul deg (φ i) (evalOdd deg φ ys))
            = symMul deg (φ i) (symMul deg (evalOdd deg φ xs) (symMul deg (φ i) (evalOdd deg φ ys))) :=
              symMul_assoc_valid deg _ _ _ (hv i) (evalOdd_valid hv xs) (evalOdd_valid hv (i :: ys))
          _ = symMul deg (φ i) (symMul deg (symMul deg (evalOdd deg φ xs) (φ i)) (evalOdd deg φ ys)) := by
              rw [symMul_assoc_valid deg _ _ _ (evalOdd_valid hv xs) (hv i) (evalOdd_valid hv ys)]
          _ = symMul deg (φ i) (symMul deg (symSmul (signQ (xs.length * 1)) (symMul deg (φ i) (evalOdd deg φ xs))) (evalOdd deg φ ys)) := by
              rw [hcomm]
          _ = symSmul (signQ (xs.length * 1))
                (symMul deg (symMul deg (φ i) (φ i)) (symMul deg (evalOdd deg φ xs) (evalOdd deg φ ys))) := by
              rw [symMul_smul_left, symMul_smul_right,
                  symMul_assoc_valid deg _ _ _ (hv i) (evalOdd_valid hv xs) (evalOdd_valid hv ys),
                  symMul_assoc_valid deg _ _ _ (hv i) (hv i) (isValidSym_mul (evalOdd_valid hv xs) (evalOdd_valid hv ys))]
          _ = fun _ => 0 := by
              rw [symMul_self_odd (hv i) hpi, symMul_zero_left]
              funext m; unfold symSmul; exact Rat.mul_zero _

private theorem evalMon_mul {deg : Nat → Nat} {φ : Nat → SymGr}
    (hv : ∀ i, IsValidSym deg (φ i))
    (hp : ∀ i m, φ i m ≠ 0 → monDeg deg m % 2 = deg i % 2)
    {m₁ m₂ : RawMon} (hm₁ : IsCanonMon deg m₁) (hm₂ : IsCanonMon deg m₂) :
    symMul deg (evalMon deg φ m₁) (evalMon deg φ m₂) =
      match mergeOdd m₁.odd m₂.odd with
      | none => fun _ => 0
      | some os => symSmul (signQ (invCount m₁.odd m₂.odd))
          (evalMon deg φ ⟨mergeEven m₁.even m₂.even, os⟩) := by
  rcases isCanonMon_iff.mp hm₁ with ⟨he₁, ho₁⟩
  rcases isCanonMon_iff.mp hm₂ with ⟨he₂, ho₂⟩
  unfold evalMon
  have hcomm : symMul deg (evalOdd deg φ m₁.odd) (evalEven deg φ m₂.even) =
      symMul deg (evalEven deg φ m₂.even) (evalOdd deg φ m₁.odd) := by
    rw [symMul_comm_parity (evalOdd_valid hv m₁.odd) (evalEven_valid hv m₂.even)
          (evalOdd_parity hp ho₁) (evalEven_parity hp he₂)]
    funext m; unfold symSmul; rw [Nat.mul_zero, signQ_zero, Rat.one_mul]
  have hrearr : symMul deg (symMul deg (evalEven deg φ m₁.even) (evalOdd deg φ m₁.odd))
                           (symMul deg (evalEven deg φ m₂.even) (evalOdd deg φ m₂.odd)) =
      symMul deg (symMul deg (evalEven deg φ m₁.even) (evalEven deg φ m₂.even))
                 (symMul deg (evalOdd deg φ m₁.odd) (evalOdd deg φ m₂.odd)) := by
    calc symMul deg (symMul deg (evalEven deg φ m₁.even) (evalOdd deg φ m₁.odd))
                    (symMul deg (evalEven deg φ m₂.even) (evalOdd deg φ m₂.odd))
        = symMul deg (evalEven deg φ m₁.even)
            (symMul deg (evalOdd deg φ m₁.odd) (symMul deg (evalEven deg φ m₂.even) (evalOdd deg φ m₂.odd))) :=
          symMul_assoc_valid deg _ _ _ (evalEven_valid hv _) (evalOdd_valid hv _)
            (isValidSym_mul (evalEven_valid hv _) (evalOdd_valid hv _))
      _ = symMul deg (evalEven deg φ m₁.even)
            (symMul deg (symMul deg (evalOdd deg φ m₁.odd) (evalEven deg φ m₂.even)) (evalOdd deg φ m₂.odd)) := by
          rw [symMul_assoc_valid deg _ _ _ (evalOdd_valid hv _) (evalEven_valid hv _) (evalOdd_valid hv _)]
      _ = symMul deg (evalEven deg φ m₁.even)
            (symMul deg (symMul deg (evalEven deg φ m₂.even) (evalOdd deg φ m₁.odd)) (evalOdd deg φ m₂.odd)) := by
          rw [hcomm]
      _ = symMul deg (evalEven deg φ m₁.even)
            (symMul deg (evalEven deg φ m₂.even) (symMul deg (evalOdd deg φ m₁.odd) (evalOdd deg φ m₂.odd))) := by
          rw [symMul_assoc_valid deg _ _ _ (evalEven_valid hv _) (evalOdd_valid hv _) (evalOdd_valid hv _)]
      _ = symMul deg (symMul deg (evalEven deg φ m₁.even) (evalEven deg φ m₂.even))
            (symMul deg (evalOdd deg φ m₁.odd) (evalOdd deg φ m₂.odd)) :=
          (symMul_assoc_valid deg _ _ _ (evalEven_valid hv _) (evalEven_valid hv _)
            (isValidSym_mul (evalOdd_valid hv _) (evalOdd_valid hv _))).symm
  rw [hrearr, evalEven_mergeEven hv hp he₁ he₂, evalOdd_mergeOdd hv hp ho₁ ho₂]
  cases mergeOdd m₁.odd m₂.odd with
  | none => exact symMul_zero_right deg _
  | some os => rw [symMul_smul_right]

private theorem symPow_comul {deg : Nat → Nat} {x : SymGr}
    (hv : IsValidSym deg x) (hprim : IsPrimitive deg x) (hp : IsHomogParity deg 0 x) :
    ∀ n, symComul deg (symPow deg x n) =
      tensorSum (List.range (n + 1)) fun k =>
        tensorSmul ((binom n k : ℚ)) (symTensor (symPow deg x k) (symPow deg x (n - k)))
  | 0 => by
    unfold symPow
    rw [symComul_one]
    funext r; unfold tensorSum tensorSmul
    have hr : List.range 1 = [0] := rfl
    rw [hr]; simp only [sumQ_cons, sumQ_nil, Rat.add_zero]
    unfold binom; rw [show ((1 : Nat) : ℚ) = 1 from rfl, Rat.one_mul]; rfl
  | n + 1 => by
    change symComul deg (symMul deg x (symPow deg x n)) = _
    rw [symComul_mul_valid deg x _ hv (symPow_valid hv n),
        hprim, symPow_comul hv hprim hp n,
        symMulTensor_add_left, symMulTensor_sum_right, symMulTensor_sum_right]
    have h1 : tensorSum (List.range (n + 1)) (fun k =>
          symMulTensor deg (symTensor x symOne)
            (tensorSmul ((binom n k : ℚ)) (symTensor (symPow deg x k) (symPow deg x (n - k))))) =
        tensorSum (List.range (n + 1)) (fun k =>
          tensorSmul ((binom n k : ℚ)) (symTensor (symPow deg x (k + 1)) (symPow deg x (n - k)))) := by
      funext r; unfold tensorSum
      apply sumQ_congr; intro k _
      dsimp only
      rw [symMulTensor_smul_right, symMulTensor_tensor_parity (isHomogParity_one deg) (symPow_parity hp k)]
      rw [symMul_one_left deg _ (symPow_valid hv (n - k))]
      unfold tensorSmul; rw [Nat.zero_mul, signQ_zero, Rat.one_mul]; rfl
    have h2 : tensorSum (List.range (n + 1)) (fun k =>
          symMulTensor deg (symTensor symOne x)
            (tensorSmul ((binom n k : ℚ)) (symTensor (symPow deg x k) (symPow deg x (n - k))))) =
        tensorSum (List.range (n + 1)) (fun k =>
          tensorSmul ((binom n k : ℚ)) (symTensor (symPow deg x k) (symPow deg x ((n - k) + 1)))) := by
      funext r; unfold tensorSum
      apply sumQ_congr; intro k _
      dsimp only
      rw [symMulTensor_smul_right, symMulTensor_tensor_parity hp (symPow_parity hp k)]
      rw [symMul_one_left deg _ (symPow_valid hv k)]
      unfold tensorSmul; rw [Nat.zero_mul, signQ_zero, Rat.one_mul]; rfl
    rw [h1, h2]
    funext r
    unfold tensorAdd tensorSum tensorSmul
    dsimp only
    rw [sumQ_range_succ_zero (n + 1)]
    have hfirst : ((binom (n + 1) 0 : Nat) : ℚ) * symTensor (symPow deg x 0) (symPow deg x (n + 1 - 0)) r =
        ((binom n 0 : Nat) : ℚ) * symTensor (symPow deg x 0) (symPow deg x (n - 0 + 1)) r := by
      simp [binom]
    rw [hfirst]
    rw [sumQ_range_succ_zero n (fun k => ((binom n k : Nat) : ℚ) * symTensor (symPow deg x k) (symPow deg x (n - k + 1)) r)]
    rw [sumQ_range_succ n (fun k => ((binom n k : Nat) : ℚ) * symTensor (symPow deg x (k + 1)) (symPow deg x (n - k)) r)]
    rw [sumQ_range_succ n (fun k => ((binom (n + 1) (k + 1) : Nat) : ℚ) * symTensor (symPow deg x (k + 1)) (symPow deg x (n + 1 - (k + 1))) r)]
    have hlast : ((binom (n + 1) (n + 1) : Nat) : ℚ) * symTensor (symPow deg x (n + 1)) (symPow deg x (n + 1 - (n + 1))) r =
        ((binom n n : Nat) : ℚ) * symTensor (symPow deg x (n + 1)) (symPow deg x (n - n)) r := by
      rw [binom_self, binom_self, Nat.sub_self, Nat.sub_self]
    rw [hlast]
    have hmid : sumQ (List.range n) (fun k => ((binom n k : Nat) : ℚ) * symTensor (symPow deg x (k + 1)) (symPow deg x (n - k)) r) +
        sumQ (List.range n) (fun k => ((binom n (k + 1) : Nat) : ℚ) * symTensor (symPow deg x (k + 1)) (symPow deg x (n - (k + 1) + 1)) r) =
        sumQ (List.range n) (fun k => ((binom (n + 1) (k + 1) : Nat) : ℚ) * symTensor (symPow deg x (k + 1)) (symPow deg x (n + 1 - (k + 1))) r) := by
      rw [← sumQ_add]
      apply sumQ_congr; intro k hk
      rw [List.mem_range] at hk
      have hsub1 : n - (k + 1) + 1 = n - k := by omega
      have hsub2 : n + 1 - (k + 1) = n - k := by omega
      rw [hsub1, hsub2, ← Rat.add_mul]
      have hpas : ((binom n k : Nat) : ℚ) + ((binom n (k + 1) : Nat) : ℚ) = ((binom (n + 1) (k + 1) : Nat) : ℚ) := by
        rw [← natCast_add_q]; rfl
      rw [hpas]
    set A := sumQ (List.range n) (fun k => ((binom n k : Nat) : ℚ) * symTensor (symPow deg x (k + 1)) (symPow deg x (n - k)) r)
    set B := ((binom n n : Nat) : ℚ) * symTensor (symPow deg x (n + 1)) (symPow deg x (n - n)) r
    set C := ((binom n 0 : Nat) : ℚ) * symTensor (symPow deg x 0) (symPow deg x (n - 0 + 1)) r
    set D := sumQ (List.range n) (fun k => ((binom n (k + 1) : Nat) : ℚ) * symTensor (symPow deg x (k + 1)) (symPow deg x (n - (k + 1) + 1)) r)
    calc (A + B) + (C + D)
        = (C + (A + D)) + B := by
          calc (A + B) + (C + D)
              = A + (B + (C + D)) := Rat.add_assoc _ _ _
            _ = A + ((C + D) + B) := by rw [Rat.add_comm B (C + D)]
            _ = (A + (C + D)) + B := (Rat.add_assoc _ _ _).symm
            _ = ((A + C) + D) + B := by rw [Rat.add_assoc A C D]
            _ = ((C + A) + D) + B := by rw [Rat.add_comm A C]
            _ = (C + (A + D)) + B := by rw [Rat.add_assoc C A D]
      _ = C + ((A + D) + B) := Rat.add_assoc _ _ _
      _ = C + (sumQ (List.range n) (fun k => ((binom (n + 1) (k + 1) : Nat) : ℚ) * symTensor (symPow deg x (k + 1)) (symPow deg x (n + 1 - (k + 1))) r) + B) := by
          rw [hmid]

private theorem evalEven_consIfPos {deg : Nat → Nat} {φ : Nat → SymGr}
    (hv : ∀ i, IsValidSym deg (φ i)) (i a : Nat) (xs : List (Nat × Nat)) :
    evalEven deg φ (if a = 0 then xs else (i, a) :: xs) =
      symMul deg (symPow deg (φ i) a) (evalEven deg φ xs) := by
  by_cases ha : a = 0
  · rw [if_pos ha, ha]; change evalEven deg φ xs = symMul deg symOne (evalEven deg φ xs)
    rw [symMul_one_left deg _ (evalEven_valid hv xs)]
  · rw [if_neg ha]; rfl

private theorem evalEven_comul {deg : Nat → Nat} {φ : Nat → SymGr}
    (hv : ∀ i, IsValidSym deg (φ i))
    (hprim : ∀ i, IsPrimitive deg (φ i))
    (hp : ∀ i m, φ i m ≠ 0 → monDeg deg m % 2 = deg i % 2) :
    ∀ {xs}, isCanonEvenB deg xs = true →
      symComul deg (evalEven deg φ xs) =
        tensorSum (splitEvenBinom xs) fun (el, er, we) =>
          tensorSmul we (symTensor (evalEven deg φ el) (evalEven deg φ er))
  | [], _ => by
    unfold evalEven splitEvenBinom
    rw [symComul_one]
    funext r; unfold tensorSum tensorSmul
    simp only [sumQ_cons, sumQ_nil, Rat.add_zero, Rat.one_mul]
  | (i, e) :: rest, hc => by
    rcases isCanonEvenB_cons.mp hc with ⟨hdi, _, hrest, _⟩
    have hpi : IsHomogParity deg 0 (φ i) := fun m hm => by rw [hp i m hm, hdi]
    change symComul deg (symMul deg (symPow deg (φ i) e) (evalEven deg φ rest)) = _
    rw [symComul_mul_valid deg _ _ (symPow_valid (hv i) e) (evalEven_valid hv rest),
        symPow_comul (hv i) (hprim i) hpi e, evalEven_comul hv hprim hp hrest,
        symMulTensor_sum_left]
    funext r
    have hsplit : splitEvenBinom ((i, e) :: rest) =
        (List.range (e + 1)).flatMap (fun a =>
          (splitEvenBinom rest).map (fun t =>
            (if a = 0 then t.1 else (i, a) :: t.1,
             if e - a = 0 then t.2.1 else (i, e - a) :: t.2.1,
             ((binom e a : Nat) : ℚ) * t.2.2))) := rfl
    rw [hsplit]
    unfold tensorSum
    rw [sumQ_flatMap]
    apply sumQ_congr; intro a _
    dsimp only
    change symMulTensor deg _ (tensorSum (splitEvenBinom rest) _) r = _
    rw [sumQ_map, symMulTensor_sum_right]
    unfold tensorSum
    apply sumQ_congr; intro ⟨rl, rr, wr⟩ hrmem
    dsimp only
    rcases splitEvenBinom_mem_spec hrest hrmem with ⟨hrl, _, _, _⟩
    rw [symMulTensor_smul_left, symMulTensor_smul_right,
        symMulTensor_tensor_parity (symPow_parity hpi (e - a)) (evalEven_parity hp hrl)]
    rw [evalEven_consIfPos hv i a rl, evalEven_consIfPos hv i (e - a) rr]
    unfold tensorSmul
    rw [Nat.zero_mul, signQ_zero, Rat.one_mul, ← Rat.mul_assoc]

private theorem evalOdd_comul {deg : Nat → Nat} {φ : Nat → SymGr}
    (hv : ∀ i, IsValidSym deg (φ i))
    (hprim : ∀ i, IsPrimitive deg (φ i))
    (hp : ∀ i m, φ i m ≠ 0 → monDeg deg m % 2 = deg i % 2) :
    ∀ {os}, isCanonOddB deg os = true →
      symComul deg (evalOdd deg φ os) =
        tensorSum (splitOdd os) fun (ol, or_, wo) =>
          tensorSmul wo (symTensor (evalOdd deg φ ol) (evalOdd deg φ or_))
  | [], _ => by
    unfold evalOdd splitOdd
    rw [symComul_one]
    funext r; unfold tensorSum tensorSmul
    simp only [sumQ_cons, sumQ_nil, Rat.add_zero, Rat.one_mul]
  | i :: rest, hc => by
    rcases isCanonOddB_cons.mp hc with ⟨hdi, hrest, _⟩
    have hpi : IsHomogParity deg 1 (φ i) := fun m hm => by rw [hp i m hm, hdi]
    change symComul deg (symMul deg (φ i) (evalOdd deg φ rest)) = _
    rw [symComul_mul_valid deg _ _ (hv i) (evalOdd_valid hv rest),
        hprim i, evalOdd_comul hv hprim hp hrest,
        symMulTensor_add_left, symMulTensor_sum_right, symMulTensor_sum_right]
    funext r
    have hsplit : splitOdd (i :: rest) =
        (splitOdd rest).flatMap (fun t =>
          [(i :: t.1, t.2.1, t.2.2), (t.1, i :: t.2.1, signQ t.1.length * t.2.2)]) := rfl
    rw [hsplit]
    unfold tensorAdd tensorSum
    rw [sumQ_flatMap, ← sumQ_add]
    apply sumQ_congr; intro ⟨ol, or_, wo⟩ hmem
    dsimp only
    rcases splitOdd_mem_spec hrest hmem with ⟨hol, _, _, _, _, _⟩
    simp only [sumQ_cons, sumQ_nil, Rat.add_zero]
    rw [symMulTensor_smul_right, symMulTensor_smul_right,
        symMulTensor_tensor_parity (isHomogParity_one deg) (evalOdd_parity hp hol),
        symMulTensor_tensor_parity hpi (evalOdd_parity hp hol),
        symMul_one_left deg _ (evalOdd_valid hv or_),
        symMul_one_left deg _ (evalOdd_valid hv ol)]
    unfold tensorSmul
    rw [Nat.zero_mul, signQ_zero, Rat.one_mul, Nat.one_mul, ← Rat.mul_assoc, Rat.mul_comm wo (signQ ol.length)]
    rfl

private theorem evalMon_comul {deg : Nat → Nat} {φ : Nat → SymGr}
    (hv : ∀ i, IsValidSym deg (φ i))
    (hprim : ∀ i, IsPrimitive deg (φ i))
    (hp : ∀ i m, φ i m ≠ 0 → monDeg deg m % 2 = deg i % 2)
    {m : RawMon} (hm : IsCanonMon deg m) :
    symComul deg (evalMon deg φ m) =
      tensorSum (splitEvenBinom m.even) fun (el, er, we) =>
        tensorSum (splitOdd m.odd) fun (ol, or_, wo) =>
          tensorSmul (we * wo) (symTensor (evalMon deg φ ⟨el, ol⟩) (evalMon deg φ ⟨er, or_⟩)) := by
  rcases isCanonMon_iff.mp hm with ⟨hme, hmo⟩
  unfold evalMon
  rw [symComul_mul_valid deg _ _ (evalEven_valid hv _) (evalOdd_valid hv _),
      evalEven_comul hv hprim hp hme, evalOdd_comul hv hprim hp hmo,
      symMulTensor_sum_left]
  funext r; unfold tensorSum
  apply sumQ_congr; intro ⟨el, er, we⟩ hse
  dsimp only
  rcases splitEvenBinom_mem_spec hme hse with ⟨_, her, _, _⟩
  change symMulTensor deg _ (tensorSum (splitOdd m.odd) _) r = _
  rw [symMulTensor_sum_right]
  unfold tensorSum
  apply sumQ_congr; intro ⟨ol, or_, wo⟩ hso
  dsimp only
  rcases splitOdd_mem_spec hmo hso with ⟨hol, _, _, _, _, _⟩
  rw [symMulTensor_smul_left, symMulTensor_smul_right,
      symMulTensor_tensor_parity (evalEven_parity hp her) (evalOdd_parity hp hol)]
  unfold tensorSmul
  rw [Nat.zero_mul, signQ_zero, Rat.one_mul, ← Rat.mul_assoc]

private theorem evalMon_gen {deg : Nat → Nat} {φ : Nat → SymGr}
    (hv : ∀ i, IsValidSym deg (φ i)) (i : Nat) :
    evalMon deg φ (genMon deg i) = φ i := by
  unfold genMon evalMon
  by_cases h : deg i % 2 = 0
  · rw [if_pos h]
    change symMul deg (symMul deg (symMul deg (φ i) symOne) symOne) symOne = φ i
    rw [symMul_one_right deg _ (hv i),
        symMul_one_right deg _ (hv i),
        symMul_one_right deg _ (hv i)]
  · rw [if_neg h]
    change symMul deg symOne (symMul deg (φ i) symOne) = φ i
    rw [symMul_one_right deg _ (hv i),
        symMul_one_left deg _ (hv i)]

private theorem evalMon_counit {deg : Nat → Nat} {φ : Nat → SymGr}
    (hv : ∀ i, IsValidSym deg (φ i)) (hprim : ∀ i, IsPrimitive deg (φ i))
    {m : RawMon} (hm : IsCanonMon deg m) :
    symCounit (evalMon deg φ m) = symCounit (symSingle m 1) := by
  have hw : ∀ i, IsHomogWordLen 1 (φ i) := fun i => (isPrimitive_iff deg (φ i) (hv i)).mp (hprim i)
  by_cases hempty : m = emptyMon
  · subst hempty
    have hev : evalMon deg φ emptyMon = symOne := by
      change symMul deg symOne symOne = symOne
      exact symMul_one_left deg _ (isValidSym_one deg)
    rw [hev]
    unfold symCounit symOne symSingle
    simp
  · have hpos : monWordLen m ≠ 0 := fun h0 => hempty ((monWordLen_eq_zero_iff hm).mp h0)
    have h0 : evalMon deg φ m emptyMon = 0 := by
      by_contra hne
      have hlen := evalMon_wordLen hw m emptyMon hne
      exact hpos hlen.symm
    unfold symCounit symSingle
    rw [h0, if_neg (Ne.symm hempty)]

/-! ### Part 3C: `adamsExt` Definition, Uniqueness & `IsHopfEndo` -/

private theorem sumQ_erase_of_mem {α : Type} [DecidableEq α] :
    ∀ (l : List α) (a : α) (f : α → ℚ), a ∈ l →
      sumQ l f = f a + sumQ (l.erase a) f
  | [], a, _, h => by cases h
  | x :: xs, a, f, h => by
    by_cases hxa : x = a
    · subst hxa
      simp [List.erase_cons_head, sumQ_cons]
    · have ha_xs : a ∈ xs := by
        cases h with
        | head => exact absurd rfl hxa
        | tail _ h' => exact h'
      have hbeq : (x == a) = false := beq_false_of_ne hxa
      simp only [List.erase_cons, hbeq, sumQ_cons]
      rw [sumQ_erase_of_mem xs a f ha_xs]
      calc f x + (f a + sumQ (xs.erase a) f)
          = (f x + f a) + sumQ (xs.erase a) f := (Rat.add_assoc _ _ _).symm
        _ = (f a + f x) + sumQ (xs.erase a) f := by rw [Rat.add_comm (f x)]
        _ = f a + (f x + sumQ (xs.erase a) f) := Rat.add_assoc _ _ _

private theorem sumQ_eq_of_nodup_subset {α : Type} [DecidableEq α] :
    ∀ (s₁ s₂ : List α) (f : α → ℚ),
      s₁.Nodup → s₂.Nodup →
      (∀ a ∈ s₁, a ∈ s₂) →
      (∀ b ∈ s₂, b ∉ s₁ → f b = 0) →
      sumQ s₁ f = sumQ s₂ f
  | [], s₂, f, _, _, _, hzero => by
    rw [sumQ_nil]; symm
    exact sumQ_eq_zero (fun b hb => hzero b hb (by simp))
  | a :: l₁, s₂, f, hnd₁, hnd₂, hsub, hzero => by
    rw [List.nodup_cons] at hnd₁
    rcases hnd₁ with ⟨ha_not, hnd₁'⟩
    have ha₂ : a ∈ s₂ := hsub a (List.Mem.head _)
    rw [sumQ_cons, sumQ_erase_of_mem s₂ a f ha₂]
    congr 1
    apply sumQ_eq_of_nodup_subset l₁ (s₂.erase a) f hnd₁' (hnd₂.erase a)
    · intro x hx
      have hxa : x ≠ a := fun h => ha_not (h ▸ hx)
      exact (List.mem_erase_of_ne hxa).mpr (hsub x (List.Mem.tail _ hx))
    · intro b hb hbl₁
      have hba : b ≠ a := fun h => by
        subst h; exact (List.Nodup.not_mem_erase hnd₂) hb
      exact hzero b (List.mem_of_mem_erase hb) (by simp [hba, hbl₁])

private theorem sumQ_eq_of_nodup_supp {α : Type} [DecidableEq α]
    {s₁ s₂ : List α} {f : α → ℚ}
    (hnd₁ : s₁.Nodup) (hnd₂ : s₂.Nodup)
    (hs₁ : ∀ a, a ∉ s₁ → f a = 0) (hs₂ : ∀ a, a ∉ s₂ → f a = 0) :
    sumQ s₁ f = sumQ s₂ f := by
  let u := dedupList (s₁ ++ s₂)
  have hndu : u.Nodup := nodup_dedupList _
  have h1 : sumQ s₁ f = sumQ u f :=
    sumQ_eq_of_nodup_subset s₁ u f hnd₁ hndu
      (fun a ha => by rw [mem_dedupList, List.mem_append]; left; exact ha)
      (fun b _ hb => hs₁ b hb)
  have h2 : sumQ s₂ f = sumQ u f :=
    sumQ_eq_of_nodup_subset s₂ u f hnd₂ hndu
      (fun a ha => by rw [mem_dedupList, List.mem_append]; right; exact ha)
      (fun b _ hb => hs₂ b hb)
  rw [h1, h2]

open Classical in
private noncomputable def adamsExt (deg : Nat → Nat) (φ : Nat → SymGr) (x : SymGr) : SymGr :=
  if h : IsValidSym deg x then
    let s := dedupList ((Classical.choose h.2).filter (fun m => isCanonMonB deg m))
    symSum s (fun m => symSmul (x m) (evalMon deg φ m))
  else fun _ => 0

private theorem adamsExt_eq_sum (deg : Nat → Nat) (φ : Nat → SymGr) {x : SymGr}
    (hx : IsValidSym deg x) {s : List RawMon}
    (hnd : s.Nodup) (hsupp : ∀ m, m ∉ s → x m = 0) :
    adamsExt deg φ x = symSum s (fun m => symSmul (x m) (evalMon deg φ m)) := by
  unfold adamsExt
  rw [dif_pos hx]
  let s₀ := dedupList ((Classical.choose hx.2).filter (fun m => isCanonMonB deg m))
  have hs₀_supp : ∀ m, m ∉ s₀ → x m = 0 := by
    intro m hm
    by_cases hc : IsCanonMon deg m
    · apply Classical.choose_spec hx.2 m
      intro hmem
      apply hm
      rw [mem_dedupList, List.mem_filter]
      exact ⟨hmem, hc⟩
    · exact hx.1 m hc
  funext r
  unfold symSum
  exact sumQ_eq_of_nodup_supp (nodup_dedupList _) hnd
    (fun m hm => by dsimp only; unfold symSmul; rw [hs₀_supp m hm, Rat.zero_mul])
    (fun m hm => by dsimp only; unfold symSmul; rw [hsupp m hm, Rat.zero_mul])

private theorem adamsExt_single (deg : Nat → Nat) (φ : Nat → SymGr)
    {m : RawMon} (hm : IsCanonMon deg m) :
    adamsExt deg φ (symSingle m 1) = evalMon deg φ m := by
  rw [adamsExt_eq_sum deg φ (isValidSym_single hm 1) (s := [m]) (List.pairwise_singleton _ m)
      (fun m' hm' => by unfold symSingle; simp [show m' ≠ m from fun h => hm' (h ▸ List.Mem.head _)])]
  funext r; unfold symSum symSmul symSingle
  simp only [sumQ_cons, sumQ_nil, Rat.add_zero]
  rw [if_pos trivial, Rat.one_mul]

private theorem adamsExt_gen {deg : Nat → Nat} {φ : Nat → SymGr}
    (hv : ∀ i, IsValidSym deg (φ i)) (i : Nat) :
    adamsExt deg φ (symGen deg i) = φ i := by
  unfold symGen
  rw [adamsExt_single deg φ (isCanonMon_gen deg i), evalMon_gen hv i]

private theorem adamsExt_isLinearEndo {deg : Nat → Nat} {φ : Nat → SymGr}
    (hv : ∀ i, IsValidSym deg (φ i)) :
    IsLinearEndo deg (adamsExt deg φ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    unfold adamsExt; rw [dif_pos hx]
    exact isValidSym_sum _ _ (fun m _ => isValidSym_smul (x m) (evalMon_valid hv m))
  · intro x y hx hy
    rcases exists_common_supp [0, 1] (fun i => if i = 0 then x else y)
      (fun i hi => by cases hi with | head => exact hx | tail _ h => cases h with | head => exact hy | tail _ h2 => cases h2)
      with ⟨s, hnd, _, hsupp⟩
    have hsx : ∀ m, m ∉ s → x m = 0 := fun m hm => hsupp 0 (List.Mem.head _) m hm
    have hsy : ∀ m, m ∉ s → y m = 0 := fun m hm => hsupp 1 (List.Mem.tail _ (List.Mem.head _)) m hm
    have hsxy : ∀ m, m ∉ s → symAdd x y m = 0 := fun m hm => by
      unfold symAdd; rw [hsx m hm, hsy m hm, Rat.add_zero]
    rw [adamsExt_eq_sum deg φ (isValidSym_add hx hy) hnd hsxy,
        adamsExt_eq_sum deg φ hx hnd hsx,
        adamsExt_eq_sum deg φ hy hnd hsy]
    funext r; unfold symSum symAdd symSmul; dsimp only
    rw [← sumQ_add]
    apply sumQ_congr; intro m _
    exact Rat.add_mul _ _ _
  · intro c x hx
    rcases exists_common_supp [0] (fun _ => x) (fun _ _ => hx) with ⟨s, hnd, _, hsupp⟩
    have hsx : ∀ m, m ∉ s → x m = 0 := fun m hm => hsupp 0 (List.Mem.head _) m hm
    have hscx : ∀ m, m ∉ s → symSmul c x m = 0 := fun m hm => by
      unfold symSmul; rw [hsx m hm, Rat.mul_zero]
    rw [adamsExt_eq_sum deg φ (isValidSym_smul c hx) hnd hscx,
        adamsExt_eq_sum deg φ hx hnd hsx]
    funext r; unfold symSum symSmul; dsimp only
    rw [← sumQ_mul_left]
    apply sumQ_congr; intro m _
    exact Rat.mul_assoc _ _ _

private theorem adamsExt_isHopfEndo {deg : Nat → Nat} {φ : Nat → SymGr}
    (hv : ∀ i, IsValidSym deg (φ i))
    (hprim : ∀ i, IsPrimitive deg (φ i))
    (hp : ∀ i m, φ i m ≠ 0 → monDeg deg m % 2 = deg i % 2) :
    IsHopfEndo deg (adamsExt deg φ) := by
  have hw : ∀ i, IsHomogWordLen 1 (φ i) := fun i => (isPrimitive_iff deg (φ i) (hv i)).mp (hprim i)
  have hlin : IsLinearEndo deg (adamsExt deg φ) := adamsExt_isLinearEndo hv
  refine ⟨⟨hlin, ?_, ?_⟩, ?_, ?_, ?_⟩
  · -- one
    unfold symOne
    rw [adamsExt_single deg φ (isCanonMon_empty deg)]
    change symMul deg symOne symOne = symOne
    exact symMul_one_left deg _ (isValidSym_one deg)
  · -- mul
    intro x y hx hy
    rcases valid_canon_supp hx with ⟨sx, _, hcx, hxEq⟩
    rcases valid_canon_supp hy with ⟨sy, _, hcy, hyEq⟩
    conv_lhs => rw [hxEq, hyEq]
    conv_rhs => rw [hxEq, hyEq]
    rw [symMul_sum_left,
        isLinearEndo_sum hlin sx _ (fun m₁ hm₁ => isValidSym_mul (isValidSym_smul _ (isValidSym_single (hcx m₁ hm₁) 1)) (isValidSym_sum sy _ (fun m₂ hm₂ => isValidSym_smul _ (isValidSym_single (hcy m₂ hm₂) 1)))),
        isLinearEndo_sum hlin sx _ (fun m₁ hm₁ => isValidSym_smul _ (isValidSym_single (hcx m₁ hm₁) 1)),
        isLinearEndo_sum hlin sy _ (fun m₂ hm₂ => isValidSym_smul _ (isValidSym_single (hcy m₂ hm₂) 1)),
        symMul_sum_left]
    funext r; unfold symSum
    apply sumQ_congr; intro m₁ hm₁
    dsimp only
    change adamsExt deg φ (symMul deg _ (symSum sy _)) r = symMul deg _ (symSum sy _) r
    rw [symMul_sum_right,
        isLinearEndo_sum hlin sy _ (fun m₂ hm₂ => isValidSym_mul (isValidSym_smul _ (isValidSym_single (hcx m₁ hm₁) 1)) (isValidSym_smul _ (isValidSym_single (hcy m₂ hm₂) 1))),
        symMul_sum_right]
    unfold symSum
    apply sumQ_congr; intro m₂ hm₂
    dsimp only
    rw [symMul_smul_left, symMul_smul_right,
        hlin.2.2 _ _ (isValidSym_smul _ (isValidSym_mul (isValidSym_single (hcx m₁ hm₁) 1) (isValidSym_single (hcy m₂ hm₂) 1))),
        hlin.2.2 _ _ (isValidSym_mul (isValidSym_single (hcx m₁ hm₁) 1) (isValidSym_single (hcy m₂ hm₂) 1)),
        hlin.2.2 _ _ (isValidSym_single (hcx m₁ hm₁) 1),
        hlin.2.2 _ _ (isValidSym_single (hcy m₂ hm₂) 1),
        symMul_smul_left, symMul_smul_right,
        adamsExt_single deg φ (hcx m₁ hm₁), adamsExt_single deg φ (hcy m₂ hm₂),
        symMul_single (hcx m₁ hm₁) (hcy m₂ hm₂), evalMon_mul hv hp (hcx m₁ hm₁) (hcy m₂ hm₂)]
    rcases isCanonMon_iff.mp (hcx m₁ hm₁) with ⟨he₁, ho₁⟩
    rcases isCanonMon_iff.mp (hcy m₂ hm₂) with ⟨he₂, ho₂⟩
    cases hmo : mergeOdd m₁.odd m₂.odd with
    | none => rw [isLinearEndo_zero hlin]
    | some os =>
      have hos : isCanonOddB deg os = true := (mergeOdd_some_spec ho₁ ho₂ hmo).1
      have hcan_m : IsCanonMon deg ⟨mergeEven m₁.even m₂.even, os⟩ :=
        isCanonMon_iff.mpr ⟨isCanonEvenB_mergeEven deg m₁.even m₂.even he₁ he₂, hos⟩
      dsimp only
      rw [symSingle_eq_smul, hlin.2.2 _ _ (isValidSym_single hcan_m 1),
          adamsExt_single deg φ hcan_m]
  · -- IsComulEndo
    intro m hm
    rcases isCanonMon_iff.mp hm with ⟨hme, hmo⟩
    rw [adamsExt_single deg φ hm, evalMon_comul hv hprim hp hm]
    funext r; unfold tensorSum
    apply sumQ_congr; intro ⟨el, er, we⟩ hse
    dsimp only
    rcases splitEvenBinom_mem_spec hme hse with ⟨hel, her, _, _⟩
    apply sumQ_congr; intro ⟨ol, or_, wo⟩ hso
    dsimp only
    rcases splitOdd_mem_spec hmo hso with ⟨hol, hor, _, _, _, _⟩
    rw [adamsExt_single deg φ (isCanonMon_iff.mpr ⟨hel, hol⟩),
        adamsExt_single deg φ (isCanonMon_iff.mpr ⟨her, hor⟩)]
  · -- counit
    intro x hx
    rcases exists_common_supp [0] (fun _ => x) (fun _ _ => hx) with ⟨s, hnd, hcs, hsupp⟩
    have hsx : ∀ m, m ∉ s → x m = 0 := fun m hm => hsupp 0 (List.Mem.head _) m hm
    rw [adamsExt_eq_sum deg φ hx hnd hsx]
    conv_rhs => rw [sym_eq_sum_of_nodup_supp hnd hsx]
    unfold symCounit symSum symSmul
    apply sumQ_congr; intro m hm
    dsimp only
    have hc := evalMon_counit hv hprim (hcs m hm)
    unfold symCounit at hc
    rw [hc]
  · -- antipode
    intro x hx
    rcases exists_common_supp [0] (fun _ => x) (fun _ _ => hx) with ⟨s, hnd, _, hsupp⟩
    have hsx : ∀ m, m ∉ s → x m = 0 := fun m hm => hsupp 0 (List.Mem.head _) m hm
    have hsax : ∀ m, m ∉ s → symAntipode x m = 0 := fun m hm => by
      unfold symAntipode; rw [hsx m hm, Rat.mul_zero]
    have hax_val : IsValidSym deg (symAntipode x) := by
      refine ⟨fun m hnc => by unfold symAntipode; rw [hx.1 m hnc, Rat.mul_zero], s, hsax⟩
    rw [adamsExt_eq_sum deg φ hax_val hnd hsax,
        adamsExt_eq_sum deg φ hx hnd hsx]
    funext r
    unfold symAntipode symSum symSmul
    dsimp only
    rw [← sumQ_mul_left]
    apply sumQ_congr; intro m _
    have hant := congrFun (symAntipode_of_homogWordLen (evalMon_wordLen (deg := deg) hw m)) r
    unfold symAntipode symSmul at hant
    calc (signQ (monWordLen m) * x m) * evalMon deg φ m r
        = (x m * signQ (monWordLen m)) * evalMon deg φ m r := by rw [Rat.mul_comm (signQ _)]
      _ = x m * (signQ (monWordLen m) * evalMon deg φ m r) := Rat.mul_assoc _ _ _
      _ = x m * (signQ (monWordLen r) * evalMon deg φ m r) := by rw [← hant]
      _ = (x m * signQ (monWordLen r)) * evalMon deg φ m r := (Rat.mul_assoc _ _ _).symm
      _ = (signQ (monWordLen r) * x m) * evalMon deg φ m r := by rw [Rat.mul_comm (x m)]
      _ = signQ (monWordLen r) * (x m * evalMon deg φ m r) := Rat.mul_assoc _ _ _

private theorem symPow_gen_even {deg : Nat → Nat} {i : Nat} (hdeg : deg i % 2 = 0) :
    ∀ e, 1 ≤ e → symPow deg (symGen deg i) e = symSingle ⟨[(i, e)], []⟩ 1
  | 0, h => by omega
  | 1, _ => by
    have hgen : symGen deg i = symSingle ⟨[(i, 1)], []⟩ 1 := by
      unfold symGen genMon; rw [if_pos hdeg]
    change symMul deg (symGen deg i) symOne = symSingle ⟨[(i, 1)], []⟩ 1
    rw [hgen, symMul_one_right deg _ (isValidSym_single (isCanonMon_iff.mpr ⟨by simp [isCanonEvenB, hdeg], rfl⟩) 1)]
  | e + 2, _ => by
    have ih := symPow_gen_even hdeg (e + 1) (by omega)
    have h1 : IsCanonMon deg ⟨[(i, 1)], []⟩ := isCanonMon_iff.mpr ⟨by simp [isCanonEvenB, hdeg], rfl⟩
    have h2 : IsCanonMon deg ⟨[(i, e + 1)], []⟩ := isCanonMon_iff.mpr ⟨by simp [isCanonEvenB, hdeg], rfl⟩
    have hgen : symGen deg i = symSingle ⟨[(i, 1)], []⟩ 1 := by
      unfold symGen genMon; rw [if_pos hdeg]
    change symMul deg (symGen deg i) (symPow deg (symGen deg i) (e + 1)) = _
    rw [ih, hgen, symMul_single h1 h2]
    simp only [mergeOdd_nil_left, invCount_nil_left, signQ_zero]
    have hme : mergeEven [(i, 1)] [(i, e + 1)] = [(i, e + 2)] := by
      unfold mergeEven
      rw [if_neg (Nat.lt_irrefl i), if_neg (Nat.lt_irrefl i), mergeEven_nil_left]
      have h12 : 1 + (e + 1) = e + 2 := by omega
      rw [h12]
    rw [hme]

private theorem algEndo_symPow {deg : Nat → Nat} {Ψ' : SymGr → SymGr}
    (hΨ' : IsAlgEndo deg Ψ') {x : SymGr} (hx : IsValidSym deg x) :
    ∀ e, Ψ' (symPow deg x e) = symPow deg (Ψ' x) e
  | 0 => hΨ'.2.1
  | e + 1 => by
    unfold symPow
    rw [hΨ'.2.2 _ _ hx (symPow_valid hx e), algEndo_symPow hΨ' hx e]

private theorem algEndo_evalEven {deg : Nat → Nat} {φ : Nat → SymGr} {Ψ' : SymGr → SymGr}
    (hΨ' : IsAlgEndo deg Ψ') (hgen : ∀ i, Ψ' (symGen deg i) = φ i) :
    ∀ {xs}, isCanonEvenB deg xs = true → Ψ' (symSingle ⟨xs, []⟩ 1) = evalEven deg φ xs
  | [], _ => hΨ'.2.1
  | (i, e) :: rest, hc => by
    rcases isCanonEvenB_cons.mp hc with ⟨hdi, he, hrest, hlt⟩
    have h1 : IsCanonMon deg ⟨[(i, e)], []⟩ :=
      isCanonMon_iff.mpr ⟨isCanonEvenB_cons.mpr ⟨hdi, he, rfl, fun _ h => by cases h⟩, rfl⟩
    have h2 : IsCanonMon deg ⟨rest, []⟩ := isCanonMon_iff.mpr ⟨hrest, rfl⟩
    have hmerge : mergeEven [(i, e)] rest = (i, e) :: rest := by
      cases rest with
      | nil => exact mergeEven_nil_right [(i, e)]
      | cons hd tl =>
        rcases hd with ⟨j, f⟩
        have hij : i < j := hlt (j, f) (List.Mem.head _)
        unfold mergeEven; rw [if_pos hij, mergeEven_nil_left]
    have hfac : symSingle ⟨(i, e) :: rest, []⟩ 1 =
        symMul deg (symPow deg (symGen deg i) e) (symSingle ⟨rest, []⟩ 1) := by
      rw [symPow_gen_even hdi e he, symMul_single h1 h2]
      simp only [mergeOdd_nil_left, invCount_nil_left, signQ_zero, hmerge]
    rw [hfac, hΨ'.2.2 _ _ (symPow_valid (isValidSym_gen deg i) e) (isValidSym_single h2 1),
        algEndo_symPow hΨ' (isValidSym_gen deg i) e, hgen i,
        algEndo_evalEven hΨ' hgen hrest]
    rfl

private theorem algEndo_evalOdd {deg : Nat → Nat} {φ : Nat → SymGr} {Ψ' : SymGr → SymGr}
    (hΨ' : IsAlgEndo deg Ψ') (hgen : ∀ i, Ψ' (symGen deg i) = φ i) :
    ∀ {os}, isCanonOddB deg os = true → Ψ' (symSingle ⟨[], os⟩ 1) = evalOdd deg φ os
  | [], _ => hΨ'.2.1
  | i :: rest, hc => by
    rcases isCanonOddB_cons.mp hc with ⟨hdi, hrest, hlt⟩
    have h1 : IsCanonMon deg ⟨[], [i]⟩ := isCanonMon_iff.mpr ⟨rfl, by simp [isCanonOddB, hdi]⟩
    have h2 : IsCanonMon deg ⟨[], rest⟩ := isCanonMon_iff.mpr ⟨rfl, hrest⟩
    have hmerge : mergeOdd [i] rest = some (i :: rest) := by
      cases rest with
      | nil => exact mergeOdd_nil_right [i]
      | cons j tl =>
        have hij : i < j := hlt j (List.Mem.head _)
        unfold mergeOdd; rw [if_pos hij, mergeOdd_nil_left]; rfl
    have hinv : invCount [i] rest = 0 := by
      rw [invCount_cons_left, invCount_nil_left, Nat.add_zero]
      have hfilt : rest.filter (fun y => decide (y < i)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        have hiy : i < y := hlt y hy
        simp [Nat.not_lt.mpr (Nat.le_of_lt hiy)]
      rw [hfilt]; rfl
    have hgi : symGen deg i = symSingle ⟨[], [i]⟩ 1 := by
      unfold symGen genMon; rw [if_neg (by omega)]
    have hfac : symSingle ⟨[], i :: rest⟩ 1 =
        symMul deg (symGen deg i) (symSingle ⟨[], rest⟩ 1) := by
      rw [hgi, symMul_single h1 h2]
      simp only [hmerge, hinv, signQ_zero, mergeEven_nil_left]
    rw [hfac, hΨ'.2.2 _ _ (isValidSym_gen deg i) (isValidSym_single h2 1),
        hgen i, algEndo_evalOdd hΨ' hgen hrest]
    rfl

private theorem algEndo_eq_adamsExt {deg : Nat → Nat} {φ : Nat → SymGr} {Ψ' : SymGr → SymGr}
    (hΨ' : IsAlgEndo deg Ψ') (hgen : ∀ i, Ψ' (symGen deg i) = φ i)
    {x : SymGr} (hx : IsValidSym deg x) :
    Ψ' x = adamsExt deg φ x := by
  rcases exists_common_supp [0] (fun _ => x) (fun _ _ => hx) with ⟨s, hnd, hcs, hsupp⟩
  have hsx : ∀ m, m ∉ s → x m = 0 := fun m hm => hsupp 0 (List.Mem.head _) m hm
  rw [adamsExt_eq_sum deg φ hx hnd hsx]
  conv_lhs => rw [sym_eq_sum_of_nodup_supp hnd hsx]
  rw [isLinearEndo_sum hΨ'.1 s _ (fun m hm => isValidSym_smul (x m) (isValidSym_single (hcs m hm) 1))]
  funext r; unfold symSum
  apply sumQ_congr; intro m hm
  dsimp only
  rw [hΨ'.1.2.2 (x m) _ (isValidSym_single (hcs m hm) 1)]
  rcases isCanonMon_iff.mp (hcs m hm) with ⟨hme, hmo⟩
  have h1 : IsCanonMon deg ⟨m.even, []⟩ := isCanonMon_iff.mpr ⟨hme, rfl⟩
  have h2 : IsCanonMon deg ⟨[], m.odd⟩ := isCanonMon_iff.mpr ⟨rfl, hmo⟩
  have hfac : symSingle m 1 = symMul deg (symSingle ⟨m.even, []⟩ 1) (symSingle ⟨[], m.odd⟩ 1) := by
    rw [symMul_single h1 h2]
    simp only [mergeOdd_nil_left, invCount_nil_left, signQ_zero, mergeEven_nil_right]
  rw [hfac, hΨ'.2.2 _ _ (isValidSym_single h1 1) (isValidSym_single h2 1),
      algEndo_evalEven hΨ' hgen hme, algEndo_evalOdd hΨ' hgen hmo]
  rfl

end OMA.P_mo_330972

theorem OMA.solution : type_of% @OMA.S_mo_330972.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Graded-commutative Hopf algebra axioms
    intro deg
    refine ⟨OMA.P_mo_330972.symMul_assoc_valid deg,
            fun x hx => ⟨OMA.P_mo_330972.symMul_one_left deg x hx,
                         OMA.P_mo_330972.symMul_one_right deg x hx⟩,
            OMA.P_mo_330972.symMul_comm_single deg,
            fun x _ => OMA.P_mo_330972.symComul_coassoc deg x,
            fun x hx => ⟨OMA.P_mo_330972.symComul_counit_left deg x hx,
                         OMA.P_mo_330972.symComul_counit_right deg x hx⟩,
            OMA.P_mo_330972.symComul_mul_valid deg,
            OMA.P_mo_330972.symComul_one deg,
            fun x y _ _ => OMA.P_mo_330972.symCounit_mul deg x y,
            rfl,
            fun x _ => ⟨OMA.P_mo_330972.symAntipode_left deg x,
                        OMA.P_mo_330972.symAntipode_right deg x⟩⟩
  · -- Part 2: Exact characterization of primitives
    exact OMA.P_mo_330972.isPrimitive_iff
  · -- Part 3A: Existence, uniqueness & Hopf compatibility of Adams extension
    intro deg φ hv hprim hp
    exact ⟨OMA.P_mo_330972.adamsExt deg φ,
           OMA.P_mo_330972.adamsExt_isHopfEndo hv hprim hp,
           OMA.P_mo_330972.adamsExt_gen hv,
           fun Ψ' hΨ' hgen x hx => OMA.P_mo_330972.algEndo_eq_adamsExt hΨ' hgen hx⟩
  · -- Part 3B: Composition & identity of Hopf endomorphisms
    intro deg Ψ₁ Ψ₂ h₁ h₂
    exact ⟨OMA.P_mo_330972.isHopfEndo_comp deg Ψ₁ Ψ₂ h₁ h₂,
           OMA.P_mo_330972.isHopfEndo_id deg⟩
  · -- Part 4: Weight-eigenvalue formula on arbitrary monomials
    intro deg wt c
    exact ⟨OMA.P_mo_330972.scaleWeight_isHopfEndo deg wt c,
           OMA.P_mo_330972.scaleWeight_gen deg wt c,
           OMA.P_mo_330972.scaleWeight_single wt c⟩
  · -- Part 5: Concrete H_*(BU; ℚ) witness
    exact ⟨OMA.P_mo_330972.buChern_valid,
           OMA.P_mo_330972.buChern_comul,
           OMA.P_mo_330972.buAdams_buChern,
           OMA.P_mo_330972.buAdams_mul,
           OMA.P_mo_330972.buAdams_one,
           OMA.P_mo_330972.buChern_two_not_primitive⟩
