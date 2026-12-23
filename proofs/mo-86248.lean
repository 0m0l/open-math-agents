import OMAStatements.S_mo_86248

open OMA.S_mo_86248

namespace OMA.P_mo_86248

private theorem natCast_mul {k : Type} [Field k] (a b : ℕ) :
    ((a * b : ℕ) : k) = (a : k) * (b : k) := by
  induction b with
  | zero => rw [Nat.mul_zero, Nat.cast_zero, mul_zero]
  | succ b ih =>
    rw [Nat.mul_succ, Nat.cast_add, ih, Nat.cast_succ, mul_add, mul_one]

private theorem natCast_pow {k : Type} [Field k] (a n : ℕ) :
    ((a ^ n : ℕ) : k) = (a : k) ^ n := by
  induction n with
  | zero => rw [Nat.pow_zero, pow_zero, Nat.cast_one]
  | succ n ih => rw [Nat.pow_succ, pow_succ, natCast_mul, ih]

/-! ## Section 1: General Cohomology Injectivity Criteria (Parts 1, 2a, 3) -/

private theorem part1 {k : Type} [Field k]
    (C D : CochainComplex k) (f : CochainMap C D)
    (hinj : ∀ x y : C.obj 0, f.map 0 x = f.map 0 y → x = y) :
    InjectiveOnCohomology f 0 := by
  intro x _ hex
  change f.map 0 x = D.zero 0 at hex
  change x = C.zero 0
  exact hinj x (C.zero 0) (hex.trans (f.map_zero 0).symm)

private theorem part2a {k : Type} [Field k] (hchar : CharZeroK k)
    (C D : CochainComplex k) (f : CochainMap C D) (tr : CochainMap D C) (d : ℕ)
    (hd : 0 < d) (htr : ∀ i x, tr.map i (f.map i x) = C.smul i (d : k) x) :
    ∀ i, InjectiveOnCohomology f i := by
  have hdne : (d : k) ≠ 0 := hchar d (by omega)
  intro i x _ hex
  cases i with
  | zero =>
    change f.map 0 x = D.zero 0 at hex
    change x = C.zero 0
    have h1 : C.smul 0 (d : k) x = C.zero 0 := by
      rw [← htr 0 x, hex, tr.map_zero 0]
    calc x = C.smul 0 1 x := (C.one_smul 0 x).symm
      _ = C.smul 0 ((d : k)⁻¹ * (d : k)) x := by rw [inv_mul_cancel₀ hdne]
      _ = C.smul 0 (d : k)⁻¹ (C.smul 0 (d : k) x) := (C.smul_mul 0 (d : k)⁻¹ (d : k) x).symm
      _ = C.smul 0 (d : k)⁻¹ (C.zero 0) := by rw [h1]
      _ = C.zero 0 := C.smul_zero 0 (d : k)⁻¹
  | succ i =>
    rcases hex with ⟨y, hy⟩
    refine ⟨C.smul i (d : k)⁻¹ (tr.map i y), ?_⟩
    rw [C.d_smul, tr.comm_d i y, hy, htr (i + 1) x, C.smul_mul, inv_mul_cancel₀ hdne, C.one_smul]

private theorem part3 {k : Type} [Field k]
    (C D : CochainComplex k) (f : CochainMap C D) (r : CochainMap D C)
    (hret : ∀ i x, r.map i (f.map i x) = x) :
    ∀ i, InjectiveOnCohomology f i := by
  intro i x _ hex
  cases i with
  | zero =>
    change f.map 0 x = D.zero 0 at hex
    change x = C.zero 0
    calc x = r.map 0 (f.map 0 x) := (hret 0 x).symm
      _ = r.map 0 (D.zero 0) := by rw [hex]
      _ = C.zero 0 := r.map_zero 0
  | succ i =>
    rcases hex with ⟨y, hy⟩
    refine ⟨r.map i y, ?_⟩
    rw [r.comm_d i y, hy, hret (i + 1) x]

/-! ## Section 2: Concrete Finite Étale Covering `φ_d : 𝔾_m → 𝔾_m` (Part 2b) -/

private theorem int_cast_mul_local {k : Type} [Field k] (a b : ℤ) :
    ((a * b : ℤ) : k) = (a : k) * (b : k) := by
  induction a using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [Int.add_mul, Int.one_mul, Int.cast_add, Int.cast_add, Int.cast_one, ih, add_mul, one_mul]
  | pred m ih =>
    rw [Int.sub_mul, Int.one_mul, Int.cast_sub, Int.cast_sub, Int.cast_one, ih, sub_mul, one_mul]

private theorem gmPow_comm_d0 {k : Type} [Field k] (d : ℕ) (hd : 0 < d) (f : LaurentPoly k) :
    LaurentEq (gmD0 k (gmPow0 k d f)) (gmPow1 k d (gmD0 k f)) := by
  intro m
  change ((m + 1 : ℤ) : k) * (if (d : ℤ) ∣ (m + 1) then f.coeff ((m + 1) / (d : ℤ)) else 0) =
    if (d : ℤ) ∣ (m + 1) then (d : k) * ((((m + 1) / (d : ℤ) - 1 + 1 : ℤ) : k) *
      f.coeff ((m + 1) / (d : ℤ) - 1 + 1)) else 0
  split
  · next hdvd =>
    obtain ⟨q, hq⟩ := hdvd
    have hdiv : (m + 1) / (d : ℤ) = q := by
      rw [hq, Int.mul_ediv_cancel_left q (by omega)]
    rw [hdiv, Int.sub_add_cancel, hq, int_cast_mul_local, Int.cast_natCast, mul_assoc]
  · rw [mul_zero]

private theorem gmPow_inj_H0 {k : Type} [Field k] (d : ℕ) (hd : 0 < d) (f : LaurentPoly k)
    (h0 : LaurentEq (gmPow0 k d f) ⟨fun _ => 0, 0, fun _ _ => rfl⟩) :
    LaurentEq f ⟨fun _ => 0, 0, fun _ _ => rfl⟩ := by
  intro n
  have h := h0 ((d : ℤ) * n)
  change (if (d : ℤ) ∣ (d : ℤ) * n then f.coeff ((d : ℤ) * n / (d : ℤ)) else 0) = 0 at h
  have hdvd : (d : ℤ) ∣ (d : ℤ) * n := ⟨n, rfl⟩
  rw [if_pos hdvd, Int.mul_ediv_cancel_left n (by omega)] at h
  exact h

private theorem gmPow_inj_H1 {k : Type} [Field k] (hchar : CharZeroK k) (d : ℕ) (hd : 0 < d)
    (ω : LaurentPoly k)
    (hex : ∃ g : LaurentPoly k, LaurentEq (gmD0 k g) (gmPow1 k d ω)) :
    ∃ f : LaurentPoly k, LaurentEq (gmD0 k f) ω := by
  rcases hex with ⟨g, hg⟩
  have hdne : (d : k) ≠ 0 := hchar d (by omega)
  let f : LaurentPoly k :=
    { coeff := fun n => g.coeff ((d : ℤ) * n)
      bound := g.bound + 1
      zero_of_ge := fun n hn => by
        apply g.zero_of_ge
        rcases hn with h1 | h2
        · left
          have : (g.bound : ℤ) ≤ n := by omega
          have h1le : (1 : ℤ) ≤ (d : ℤ) := by omega
          have hmul : (1 : ℤ) * n ≤ (d : ℤ) * n := Int.mul_le_mul_of_nonneg_right h1le (by omega)
          omega
        · right
          have h1le : (1 : ℤ) ≤ (d : ℤ) := by omega
          have hmul : (1 : ℤ) * (-n) ≤ (d : ℤ) * (-n) := Int.mul_le_mul_of_nonneg_right h1le (by omega)
          rw [Int.one_mul, Int.mul_neg] at hmul
          omega }
  refine ⟨f, fun n => ?_⟩
  have hgn := hg ((d : ℤ) * (n + 1) - 1)
  change (((d : ℤ) * (n + 1) - 1 + 1 : ℤ) : k) * g.coeff ((d : ℤ) * (n + 1) - 1 + 1) =
    (if (d : ℤ) ∣ ((d : ℤ) * (n + 1) - 1 + 1) then
      (d : k) * ω.coeff (((d : ℤ) * (n + 1) - 1 + 1) / (d : ℤ) - 1) else 0) at hgn
  rw [Int.sub_add_cancel] at hgn
  have hdvd : (d : ℤ) ∣ (d : ℤ) * (n + 1) := ⟨n + 1, rfl⟩
  rw [if_pos hdvd, Int.mul_ediv_cancel_left (n + 1) (by omega), Int.add_sub_cancel] at hgn
  rw [int_cast_mul_local, Int.cast_natCast, mul_assoc] at hgn
  exact mul_left_cancel₀ hdne hgn

private theorem gmLogForm_not_exact {k : Type} [Field k] (f : LaurentPoly k) :
    ¬ LaurentEq (gmD0 k f) (gmLogForm k) := by
  intro h
  have h1 := h (-1)
  change ((-1 + 1 : ℤ) : k) * f.coeff (-1 + 1) = (if (-1 : ℤ) = -1 then (1 : k) else 0) at h1
  have hz : ((-1 + 1 : ℤ) : k) = 0 := by
    have : (-1 + 1 : ℤ) = 0 := rfl
    rw [this, Int.cast_zero]
  rw [hz, zero_mul, if_pos rfl] at h1
  exact zero_ne_one h1

private theorem part2b {k : Type} [Field k] (hchar : CharZeroK k) (d : ℕ) (hd : 0 < d) :
    (∀ f : LaurentPoly k, LaurentEq (gmD0 k (gmPow0 k d f)) (gmPow1 k d (gmD0 k f))) ∧
    (∀ f : LaurentPoly k,
      LaurentEq (gmD0 k f) ⟨fun _ => 0, 0, fun _ _ => rfl⟩ →
      LaurentEq (gmPow0 k d f) ⟨fun _ => 0, 0, fun _ _ => rfl⟩ →
      LaurentEq f ⟨fun _ => 0, 0, fun _ _ => rfl⟩) ∧
    (∀ ω : LaurentPoly k,
      (∃ g : LaurentPoly k, LaurentEq (gmD0 k g) (gmPow1 k d ω)) →
      ∃ f : LaurentPoly k, LaurentEq (gmD0 k f) ω) ∧
    (∀ f : LaurentPoly k, ¬ LaurentEq (gmD0 k f) (gmLogForm k)) :=
  ⟨fun f => gmPow_comm_d0 d hd f,
   fun f _ h0 => gmPow_inj_H0 d hd f h0,
   fun ω hex => gmPow_inj_H1 hchar d hd ω hex,
   fun f => gmLogForm_not_exact f⟩

/-! ## Section 3: `fieldSum`, `Poly2`, and `SphereRing` Algebra & Calculus -/

private theorem fieldSum_congr {k : Type} [Field k] {n : ℕ} {f g : ℕ → k}
    (h : ∀ i < n, f i = g i) : fieldSum n f = fieldSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold fieldSum
    rw [ih fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)]

private theorem fieldSum_zero {k : Type} [Field k] (n : ℕ) (f : ℕ → k)
    (h : ∀ i < n, f i = 0) : fieldSum n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold fieldSum
    rw [ih fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n), add_zero]

private theorem fieldSum_add {k : Type} [Field k] (n : ℕ) (f g : ℕ → k) :
    fieldSum n (fun i => f i + g i) = fieldSum n f + fieldSum n g := by
  induction n with
  | zero => simp [fieldSum]
  | succ n ih =>
    unfold fieldSum
    rw [ih, add_assoc, add_assoc, add_left_comm (fieldSum n g)]

private theorem fieldSum_neg {k : Type} [Field k] (n : ℕ) (f : ℕ → k) :
    fieldSum n (fun i => -f i) = -fieldSum n f := by
  induction n with
  | zero => simp [fieldSum]
  | succ n ih =>
    unfold fieldSum
    rw [ih, neg_add]

private theorem fieldSum_sub {k : Type} [Field k] (n : ℕ) (f g : ℕ → k) :
    fieldSum n (fun i => f i - g i) = fieldSum n f - fieldSum n g := by
  induction n with
  | zero => simp [fieldSum]
  | succ n ih =>
    unfold fieldSum
    rw [ih]
    simp only [sub_eq_add_neg, neg_add, add_assoc]
    congr 1
    rw [add_left_comm (-fieldSum n g)]

private theorem fieldSum_mul_left {k : Type} [Field k] (c : k) (n : ℕ) (f : ℕ → k) :
    c * fieldSum n f = fieldSum n (fun i => c * f i) := by
  induction n with
  | zero => simp [fieldSum]
  | succ n ih =>
    unfold fieldSum
    rw [mul_add, ih]

private theorem fieldSum_mul_right {k : Type} [Field k] (n : ℕ) (f : ℕ → k) (c : k) :
    fieldSum n f * c = fieldSum n (fun i => f i * c) := by
  induction n with
  | zero => simp [fieldSum]
  | succ n ih =>
    unfold fieldSum
    rw [add_mul, ih]

private theorem fieldSum_comm {k : Type} [Field k] (m n : ℕ) (f : ℕ → ℕ → k) :
    fieldSum m (fun i => fieldSum n (fun j => f i j)) =
    fieldSum n (fun j => fieldSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    exact (fieldSum_zero n (fun _ => (0 : k)) fun _ _ => rfl).symm
  | succ m ih =>
    conv_lhs => unfold fieldSum
    rw [ih, ← fieldSum_add]
    rfl

private theorem fieldSum_succ_shift {k : Type} [Field k] (n : ℕ) (f : ℕ → k) :
    fieldSum (n + 1) f = f 0 + fieldSum n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [fieldSum]
  | succ n ih =>
    conv_lhs => unfold fieldSum
    rw [ih]
    conv_rhs => unfold fieldSum
    rw [add_assoc]

private theorem fieldSum_eq_single {k : Type} [Field k] (n a : ℕ) (f : ℕ → k)
    (ha : a < n) (h0 : ∀ i < n, i ≠ a → f i = 0) :
    fieldSum n f = f a := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold fieldSum
    rcases Decidable.em (a = n) with rfl | hne
    · rw [fieldSum_zero a f fun i hi => h0 i (Nat.lt_succ_of_lt hi) (by omega), zero_add]
    · rw [ih (by omega) fun i hi hine => h0 i (Nat.lt_succ_of_lt hi) hine,
        h0 n (Nat.lt_succ_self n) (fun h => hne h.symm), add_zero]

private theorem fieldSum_extend {k : Type} [Field k] {m n : ℕ} (hmn : m ≤ n) (f : ℕ → k)
    (h0 : ∀ i, m ≤ i → f i = 0) :
    fieldSum m f = fieldSum n f := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst this; rfl
  | succ n ih =>
    rcases Decidable.em (m = n + 1) with rfl | hne
    · rfl
    · conv_rhs => unfold fieldSum
      rw [← ih (by omega), h0 n (by omega), add_zero]

private theorem poly2Eq_refl {k : Type} [Field k] (p : Poly2 k) : Poly2Eq p p :=
  fun _ _ => rfl

private theorem poly2Eq_symm {k : Type} [Field k] {p q : Poly2 k} (h : Poly2Eq p q) :
    Poly2Eq q p :=
  fun i j => (h i j).symm

private theorem poly2Eq_trans {k : Type} [Field k] {p q r : Poly2 k}
    (h1 : Poly2Eq p q) (h2 : Poly2Eq q r) : Poly2Eq p r :=
  fun i j => (h1 i j).trans (h2 i j)

private theorem poly2Smul_congr {k : Type} [Field k] (c : k) {p₁ p₂ : Poly2 k}
    (hp : Poly2Eq p₁ p₂) :
    Poly2Eq (poly2Smul c p₁) (poly2Smul c p₂) :=
  fun i j => by change c * p₁.coeff i j = c * p₂.coeff i j; rw [hp i j]

private theorem poly2Mul_congr {k : Type} [Field k] {p₁ p₂ q₁ q₂ : Poly2 k}
    (hp : Poly2Eq p₁ p₂) (hq : Poly2Eq q₁ q₂) :
    Poly2Eq (poly2Mul p₁ q₁) (poly2Mul p₂ q₂) := by
  intro i j
  change fieldSum (i + 1) (fun a => fieldSum (j + 1) (fun b => p₁.coeff a b * q₁.coeff (i - a) (j - b))) =
    fieldSum (i + 1) (fun a => fieldSum (j + 1) (fun b => p₂.coeff a b * q₂.coeff (i - a) (j - b)))
  apply fieldSum_congr; intro a _
  apply fieldSum_congr; intro b _
  rw [hp a b, hq (i - a) (j - b)]

private theorem poly2Mul_comm {k : Type} [Field k] (p q : Poly2 k) :
    Poly2Eq (poly2Mul p q) (poly2Mul q p) := by
  intro i j
  have hrev : ∀ (n : ℕ) (f : ℕ → k),
      fieldSum (n + 1) f = fieldSum (n + 1) (fun a => f (n - a)) := by
    intro n
    induction n with
    | zero => intro f; rfl
    | succ n ih =>
      intro f
      conv_lhs => unfold fieldSum
      rw [ih (fun a => f a)]
      conv_rhs => rw [fieldSum_succ_shift]
      have h0 : n + 1 - 0 = n + 1 := rfl
      rw [h0, add_comm]
      congr 1
      apply fieldSum_congr
      intro a ha
      have : n + 1 - (a + 1) = n - a := by omega
      rw [this]
  change fieldSum (i + 1) (fun a => fieldSum (j + 1) (fun b => p.coeff a b * q.coeff (i - a) (j - b))) =
    fieldSum (i + 1) (fun a => fieldSum (j + 1) (fun b => q.coeff a b * p.coeff (i - a) (j - b)))
  rw [hrev i]
  apply fieldSum_congr; intro a ha
  rw [hrev j]
  apply fieldSum_congr; intro b hb
  have hi : i - (i - a) = a := by omega
  have hj : j - (j - b) = b := by omega
  rw [hi, hj, mul_comm]

private theorem poly2Mul_monom_left {k : Type} [Field k] (a b : ℕ) (p : Poly2 k) :
    ∀ i j : ℕ, (poly2Mul (poly2Monom k a b) p).coeff i j =
      if a ≤ i ∧ b ≤ j then p.coeff (i - a) (j - b) else 0 := by
  intro i j
  change fieldSum (i + 1) (fun s => fieldSum (j + 1) (fun t =>
      (if s = a ∧ t = b then (1 : k) else 0) * p.coeff (i - s) (j - t))) =
    if a ≤ i ∧ b ≤ j then p.coeff (i - a) (j - b) else 0
  rcases Decidable.em (a ≤ i ∧ b ≤ j) with ⟨hai, hbj⟩ | hnot
  · rw [if_pos ⟨hai, hbj⟩]
    rw [fieldSum_eq_single (i + 1) a _ (by omega)]
    · rw [fieldSum_eq_single (j + 1) b _ (by omega)]
      · rw [if_pos ⟨rfl, rfl⟩, one_mul]
      · intro t _ htb
        rw [if_neg (fun h => htb h.2), zero_mul]
    · intro s _ hsa
      apply fieldSum_zero
      intro t _
      rw [if_neg (fun h => hsa h.1), zero_mul]
  · rw [if_neg hnot]
    apply fieldSum_zero; intro s hs
    apply fieldSum_zero; intro t ht
    have : ¬ (s = a ∧ t = b) := by omega
    rw [if_neg this, zero_mul]

private theorem poly2Mul_monom_right {k : Type} [Field k] (p : Poly2 k) (a b : ℕ) :
    ∀ i j : ℕ, (poly2Mul p (poly2Monom k a b)).coeff i j =
      if a ≤ i ∧ b ≤ j then p.coeff (i - a) (j - b) else 0 := by
  intro i j
  rw [poly2Mul_comm p (poly2Monom k a b) i j, poly2Mul_monom_left a b p i j]

private theorem poly2Mul_const_left {k : Type} [Field k] (c : k) (p : Poly2 k) :
    Poly2Eq (poly2Mul (poly2Const c) p) (poly2Smul c p) := by
  intro i j
  change fieldSum (i + 1) (fun s => fieldSum (j + 1) (fun t =>
      (if s = 0 ∧ t = 0 then c else 0) * p.coeff (i - s) (j - t))) = c * p.coeff i j
  rw [fieldSum_eq_single (i + 1) 0 _ (Nat.zero_lt_succ i)]
  · rw [fieldSum_eq_single (j + 1) 0 _ (Nat.zero_lt_succ j)]
    · rw [if_pos ⟨rfl, rfl⟩, Nat.sub_zero, Nat.sub_zero]
    · intro t _ ht0
      rw [if_neg (fun h => ht0 h.2), zero_mul]
  · intro s _ hs0
    apply fieldSum_zero; intro t _
    rw [if_neg (fun h => hs0 h.1), zero_mul]

private theorem poly2Mul_one_left {k : Type} [Field k] (p : Poly2 k) :
    Poly2Eq (poly2Mul (poly2Const 1) p) p := by
  intro i j
  rw [poly2Mul_const_left 1 p i j]
  exact one_mul _

private theorem poly2Mul_one_right {k : Type} [Field k] (p : Poly2 k) :
    Poly2Eq (poly2Mul p (poly2Const 1)) p :=
  poly2Eq_trans (poly2Mul_comm p (poly2Const 1)) (poly2Mul_one_left p)

private theorem poly2Dx_dy_comm {k : Type} [Field k] (p : Poly2 k) :
    Poly2Eq (poly2Dx (poly2Dy p)) (poly2Dy (poly2Dx p)) := by
  intro i j
  change ((i + 1 : ℕ) : k) * (((j + 1 : ℕ) : k) * p.coeff (i + 1) (j + 1)) =
    ((j + 1 : ℕ) : k) * (((i + 1 : ℕ) : k) * p.coeff (i + 1) (j + 1))
  rw [mul_left_comm]

private theorem poly2Dx_mul_y {k : Type} [Field k] (p : Poly2 k) :
    ∀ i j : ℕ, (poly2Dx (poly2Mul p (poly2Monom k 0 1))).coeff i j =
      (poly2Mul (poly2Dx p) (poly2Monom k 0 1)).coeff i j := by
  intro i j
  change ((i + 1 : ℕ) : k) * (poly2Mul p (poly2Monom k 0 1)).coeff (i + 1) j =
    (poly2Mul (poly2Dx p) (poly2Monom k 0 1)).coeff i j
  rw [poly2Mul_monom_right p 0 1 (i + 1) j, poly2Mul_monom_right (poly2Dx p) 0 1 i j]
  cases j with
  | zero =>
    rw [if_neg (by omega), if_neg (by omega), mul_zero]
  | succ j =>
    rw [if_pos ⟨Nat.zero_le _, by omega⟩, if_pos ⟨Nat.zero_le _, by omega⟩]
    rfl

private theorem poly2Dy_mul_x {k : Type} [Field k] (p : Poly2 k) :
    ∀ i j : ℕ, (poly2Dy (poly2Mul p (poly2Monom k 1 0))).coeff i j =
      (poly2Mul (poly2Dy p) (poly2Monom k 1 0)).coeff i j := by
  intro i j
  change ((j + 1 : ℕ) : k) * (poly2Mul p (poly2Monom k 1 0)).coeff i (j + 1) =
    (poly2Mul (poly2Dy p) (poly2Monom k 1 0)).coeff i j
  rw [poly2Mul_monom_right p 1 0 i (j + 1), poly2Mul_monom_right (poly2Dy p) 1 0 i j]
  cases i with
  | zero =>
    rw [if_neg (by omega), if_neg (by omega), mul_zero]
  | succ i =>
    rw [if_pos ⟨by omega, Nat.zero_le _⟩, if_pos ⟨by omega, Nat.zero_le _⟩]
    rfl

private theorem poly2Mul_z2_coeff {k : Type} [Field k] (p : Poly2 k) (i j : ℕ) :
    (poly2Mul (sphereZ2 k) p).coeff i j =
      p.coeff i j - (if 2 ≤ i then p.coeff (i - 2) j else 0) -
        (if 2 ≤ j then p.coeff i (j - 2) else 0) := by
  have h1 : Poly2Eq (poly2Mul (sphereZ2 k) p)
      (poly2Sub (poly2Sub (poly2Mul (poly2Const 1) p) (poly2Mul (poly2Monom k 2 0) p))
        (poly2Mul (poly2Monom k 0 2) p)) := by
    intro a b
    have hsub : ∀ u v : Poly2 k,
        Poly2Eq (poly2Mul (poly2Sub u v) p) (poly2Sub (poly2Mul u p) (poly2Mul v p)) := by
      intro u v r s
      change fieldSum (r + 1) (fun c => fieldSum (s + 1) (fun d =>
          (u.coeff c d + -v.coeff c d) * p.coeff (r - c) (s - d))) =
        fieldSum (r + 1) (fun c => fieldSum (s + 1) (fun d => u.coeff c d * p.coeff (r - c) (s - d))) +
        -fieldSum (r + 1) (fun c => fieldSum (s + 1) (fun d => v.coeff c d * p.coeff (r - c) (s - d)))
      rw [← fieldSum_neg, ← fieldSum_add]
      apply fieldSum_congr; intro c _
      rw [← fieldSum_neg, ← fieldSum_add]
      apply fieldSum_congr; intro d _
      rw [add_mul, neg_mul]
    unfold sphereZ2
    have hA := hsub (poly2Sub (poly2Const 1) (poly2Monom k 2 0)) (poly2Monom k 0 2) a b
    have hB := hsub (poly2Const 1) (poly2Monom k 2 0) a b
    change (poly2Mul (poly2Sub (poly2Sub (poly2Const 1) (poly2Monom k 2 0)) (poly2Monom k 0 2)) p).coeff a b =
      ((poly2Mul (poly2Const 1) p).coeff a b + -(poly2Mul (poly2Monom k 2 0) p).coeff a b) +
        -(poly2Mul (poly2Monom k 0 2) p).coeff a b
    rw [hA]
    change (poly2Mul (poly2Sub (poly2Const 1) (poly2Monom k 2 0)) p).coeff a b +
        -(poly2Mul (poly2Monom k 0 2) p).coeff a b = _
    rw [hB]
    rfl
  rw [h1 i j]
  change ((poly2Mul (poly2Const 1) p).coeff i j + -(poly2Mul (poly2Monom k 2 0) p).coeff i j) +
      -(poly2Mul (poly2Monom k 0 2) p).coeff i j = _
  rw [poly2Mul_one_left p i j, poly2Mul_monom_left 2 0 p i j, poly2Mul_monom_left 0 2 p i j]
  simp only [Nat.zero_le, and_true, true_and, Nat.sub_zero, sub_eq_add_neg]

private theorem part4a_d1_d0 {k : Type} [Field k] (a : SphereRing k) :
    SphereEq (sphereD1 (sphereD0 a)) ⟨poly2Zero k, poly2Zero k⟩ := by
  have hsub0 : ∀ p : Poly2 k, Poly2Eq (poly2Sub p p) (poly2Zero k) := fun p i j => by
    change p.coeff i j + -p.coeff i j = 0
    exact add_neg_cancel _
  have h1 : SphereEq (sphereSub (sphereDy (sphereDz a)) (sphereDz (sphereDy a)))
      ⟨poly2Zero k, poly2Zero k⟩ :=
    ⟨hsub0 (poly2Dy a.odd), fun i j => by
       change ((j + 1 : ℕ) : k) * 0 + -(0 : k) = 0
       rw [mul_zero, neg_zero, add_zero]⟩
  have h2 : SphereEq (sphereSub (sphereDz (sphereDx a)) (sphereDx (sphereDz a)))
      ⟨poly2Zero k, poly2Zero k⟩ :=
    ⟨hsub0 (poly2Dx a.odd), fun i j => by
       change (0 : k) + -(((i + 1 : ℕ) : k) * 0) = 0
       rw [mul_zero, neg_zero, add_zero]⟩
  have h3 : SphereEq (sphereSub (sphereDx (sphereDy a)) (sphereDy (sphereDx a)))
      ⟨poly2Zero k, poly2Zero k⟩ :=
    ⟨fun i j => by
       change (poly2Dx (poly2Dy a.even)).coeff i j + -(poly2Dy (poly2Dx a.even)).coeff i j = 0
       rw [poly2Dx_dy_comm a.even i j, add_neg_cancel],
     fun i j => by
       change (poly2Dx (poly2Dy a.odd)).coeff i j + -(poly2Dy (poly2Dx a.odd)).coeff i j = 0
       rw [poly2Dx_dy_comm a.odd i j, add_neg_cancel]⟩
  have hmul0 : ∀ u v : SphereRing k, SphereEq v ⟨poly2Zero k, poly2Zero k⟩ →
      SphereEq (sphereMul u v) ⟨poly2Zero k, poly2Zero k⟩ := by
    intro u v ⟨hve, hvo⟩
    have hp0 : ∀ r s : Poly2 k, Poly2Eq s (poly2Zero k) → Poly2Eq (poly2Mul r s) (poly2Zero k) := by
      intro r s hs i j
      change fieldSum (i + 1) (fun c => fieldSum (j + 1) (fun d => r.coeff c d * s.coeff (i - c) (j - d))) = 0
      apply fieldSum_zero; intro c _
      apply fieldSum_zero; intro d _
      rw [hs (i - c) (j - d)]
      exact mul_zero _
    constructor
    · intro i j
      change (poly2Mul u.even v.even).coeff i j + (poly2Mul (sphereZ2 k) (poly2Mul u.odd v.odd)).coeff i j = 0
      rw [hp0 u.even v.even hve i j, hp0 (sphereZ2 k) (poly2Mul u.odd v.odd) (hp0 u.odd v.odd hvo) i j]
      exact add_zero (0 : k)
    · intro i j
      change (poly2Mul u.even v.odd).coeff i j + (poly2Mul u.odd v.even).coeff i j = 0
      rw [hp0 u.even v.odd hvo i j, hp0 u.odd v.even hve i j]
      exact add_zero (0 : k)
  have hm1 := hmul0 (sphereX k) _ h1
  have hm2 := hmul0 (sphereY k) _ h2
  have hm3 := hmul0 (sphereZ k) _ h3
  unfold sphereD0
  constructor
  · intro i j
    change ((sphereMul (sphereX k) _).even.coeff i j + (sphereMul (sphereY k) _).even.coeff i j) +
      (sphereMul (sphereZ k) _).even.coeff i j = 0
    rw [hm1.1 i j, hm2.1 i j, hm3.1 i j]
    change (0 : k) + 0 + 0 = 0
    rw [add_zero, add_zero]
  · intro i j
    change ((sphereMul (sphereX k) _).odd.coeff i j + (sphereMul (sphereY k) _).odd.coeff i j) +
      (sphereMul (sphereZ k) _).odd.coeff i j = 0
    rw [hm1.2 i j, hm2.2 i j, hm3.2 i j]
    change (0 : k) + 0 + 0 = 0
    rw [add_zero, add_zero]

private theorem part4a_kahler {k : Type} [Field k] (a : SphereRing k) :
    SphereEq (sphereD1 (sphereMul a (sphereX k), sphereMul a (sphereY k), sphereMul a (sphereZ k)))
      ⟨poly2Zero k, poly2Zero k⟩ := by
  have h0mul : ∀ p : Poly2 k, Poly2Eq (poly2Mul p (poly2Zero k)) (poly2Zero k) := by
    intro p i j
    change fieldSum (i + 1) (fun c => fieldSum (j + 1) (fun d => p.coeff c d * 0)) = 0
    apply fieldSum_zero; intro c _
    apply fieldSum_zero; intro d _
    exact mul_zero _
  have hz0 : ∀ i j, (poly2Zero k).coeff i j = 0 := fun _ _ => rfl
  have hmul0l : ∀ p : Poly2 k, Poly2Eq (poly2Mul (poly2Zero k) p) (poly2Zero k) := by
    intro p i j
    rw [poly2Mul_comm, h0mul p i j]
  have hax_e : Poly2Eq (sphereMul a (sphereX k)).even (poly2Mul a.even (poly2Monom k 1 0)) := fun i j => by
    change (poly2Mul a.even (poly2Monom k 1 0)).coeff i j +
      (poly2Mul (sphereZ2 k) (poly2Mul a.odd (poly2Zero k))).coeff i j = _
    have hz : (poly2Mul (sphereZ2 k) (poly2Mul a.odd (poly2Zero k))).coeff i j = 0 := by
      rw [poly2Mul_congr (poly2Eq_refl _) (h0mul a.odd) i j, h0mul (sphereZ2 k) i j, hz0]
    rw [hz, add_zero]
  have hax_o : Poly2Eq (sphereMul a (sphereX k)).odd (poly2Mul a.odd (poly2Monom k 1 0)) := fun i j => by
    change (poly2Mul a.even (poly2Zero k)).coeff i j + (poly2Mul a.odd (poly2Monom k 1 0)).coeff i j = _
    rw [h0mul a.even i j, hz0, zero_add]
  have hay_e : Poly2Eq (sphereMul a (sphereY k)).even (poly2Mul a.even (poly2Monom k 0 1)) := fun i j => by
    change (poly2Mul a.even (poly2Monom k 0 1)).coeff i j +
      (poly2Mul (sphereZ2 k) (poly2Mul a.odd (poly2Zero k))).coeff i j = _
    have hz : (poly2Mul (sphereZ2 k) (poly2Mul a.odd (poly2Zero k))).coeff i j = 0 := by
      rw [poly2Mul_congr (poly2Eq_refl _) (h0mul a.odd) i j, h0mul (sphereZ2 k) i j, hz0]
    rw [hz, add_zero]
  have hay_o : Poly2Eq (sphereMul a (sphereY k)).odd (poly2Mul a.odd (poly2Monom k 0 1)) := fun i j => by
    change (poly2Mul a.even (poly2Zero k)).coeff i j + (poly2Mul a.odd (poly2Monom k 0 1)).coeff i j = _
    rw [h0mul a.even i j, hz0, zero_add]
  have haz_e : Poly2Eq (sphereMul a (sphereZ k)).even (poly2Mul (sphereZ2 k) a.odd) := fun i j => by
    change (poly2Mul a.even (poly2Zero k)).coeff i j +
      (poly2Mul (sphereZ2 k) (poly2Mul a.odd (poly2Const 1))).coeff i j = _
    rw [h0mul a.even i j, hz0, zero_add, poly2Mul_congr (poly2Eq_refl _) (poly2Mul_one_right a.odd) i j]
  have haz_o : Poly2Eq (sphereMul a (sphereZ k)).odd a.even := fun i j => by
    change (poly2Mul a.even (poly2Const 1)).coeff i j + (poly2Mul a.odd (poly2Zero k)).coeff i j = _
    rw [poly2Mul_one_right a.even i j, h0mul a.odd i j, hz0, add_zero]
  have hmulX_e : ∀ u : SphereRing k, Poly2Eq (sphereMul (sphereX k) u).even (poly2Mul (poly2Monom k 1 0) u.even) := by
    intro u i j
    change (poly2Mul (poly2Monom k 1 0) u.even).coeff i j +
      (poly2Mul (sphereZ2 k) (poly2Mul (poly2Zero k) u.odd)).coeff i j = _
    have hz : (poly2Mul (sphereZ2 k) (poly2Mul (poly2Zero k) u.odd)).coeff i j = 0 := by
      rw [poly2Mul_congr (poly2Eq_refl _) (hmul0l u.odd) i j, h0mul (sphereZ2 k) i j, hz0]
    rw [hz, add_zero]
  have hmulX_o : ∀ u : SphereRing k, Poly2Eq (sphereMul (sphereX k) u).odd (poly2Mul (poly2Monom k 1 0) u.odd) := by
    intro u i j
    change (poly2Mul (poly2Monom k 1 0) u.odd).coeff i j + (poly2Mul (poly2Zero k) u.even).coeff i j = _
    rw [hmul0l u.even i j, hz0, add_zero]
  have hmulY_e : ∀ u : SphereRing k, Poly2Eq (sphereMul (sphereY k) u).even (poly2Mul (poly2Monom k 0 1) u.even) := by
    intro u i j
    change (poly2Mul (poly2Monom k 0 1) u.even).coeff i j +
      (poly2Mul (sphereZ2 k) (poly2Mul (poly2Zero k) u.odd)).coeff i j = _
    have hz : (poly2Mul (sphereZ2 k) (poly2Mul (poly2Zero k) u.odd)).coeff i j = 0 := by
      rw [poly2Mul_congr (poly2Eq_refl _) (hmul0l u.odd) i j, h0mul (sphereZ2 k) i j, hz0]
    rw [hz, add_zero]
  have hmulY_o : ∀ u : SphereRing k, Poly2Eq (sphereMul (sphereY k) u).odd (poly2Mul (poly2Monom k 0 1) u.odd) := by
    intro u i j
    change (poly2Mul (poly2Monom k 0 1) u.odd).coeff i j + (poly2Mul (poly2Zero k) u.even).coeff i j = _
    rw [hmul0l u.even i j, hz0, add_zero]
  have hmulZ_e : ∀ u : SphereRing k, Poly2Eq (sphereMul (sphereZ k) u).even (poly2Mul (sphereZ2 k) u.odd) := by
    intro u i j
    change (poly2Mul (poly2Zero k) u.even).coeff i j +
      (poly2Mul (sphereZ2 k) (poly2Mul (poly2Const 1) u.odd)).coeff i j = _
    rw [hmul0l u.even i j, hz0, zero_add, poly2Mul_congr (poly2Eq_refl _) (poly2Mul_one_left u.odd) i j]
  have hmulZ_o : ∀ u : SphereRing k, Poly2Eq (sphereMul (sphereZ k) u).odd u.even := by
    intro u i j
    change (poly2Mul (poly2Zero k) u.odd).coeff i j + (poly2Mul (poly2Const 1) u.even).coeff i j = _
    rw [hmul0l u.odd i j, hz0, zero_add, poly2Mul_one_left u.even i j]
  -- Simplify even and odd parts of sphereD1 (a*x, a*y, a*z) algebraically
  constructor
  · -- Even part: x*(Z*∂_y p - 3*y*p) + y*(3*x*p - Z*∂_x p) + Z*(y*∂_x p - x*∂_y p) = 0
    have hmul_sub : ∀ u p q : Poly2 k,
        Poly2Eq (poly2Mul u (poly2Sub p q)) (poly2Sub (poly2Mul u p) (poly2Mul u q)) := by
      intro u p q r s
      change fieldSum (r + 1) (fun c => fieldSum (s + 1) (fun d =>
          u.coeff c d * (p.coeff (r - c) (s - d) + -q.coeff (r - c) (s - d)))) =
        fieldSum (r + 1) (fun c => fieldSum (s + 1) (fun d => u.coeff c d * p.coeff (r - c) (s - d))) +
        -fieldSum (r + 1) (fun c => fieldSum (s + 1) (fun d => u.coeff c d * q.coeff (r - c) (s - d)))
      rw [← fieldSum_neg, ← fieldSum_add]
      apply fieldSum_congr; intro c _
      rw [← fieldSum_neg, ← fieldSum_add]
      apply fieldSum_congr; intro d _
      rw [mul_add, mul_neg]
    have hxZ : ∀ q : Poly2 k, Poly2Eq (poly2Mul (poly2Monom k 1 0) (poly2Mul (sphereZ2 k) q))
        (poly2Mul (sphereZ2 k) (poly2Mul (poly2Monom k 1 0) q)) := by
      intro q r s
      rw [poly2Mul_monom_left 1 0 _ r s, poly2Mul_z2_coeff _ r s]
      rcases r with _ | r
      · simp [poly2Mul_monom_left]
      · simp only [Nat.zero_le, and_true, Nat.sub_zero, show 1 ≤ r + 1 by omega, ite_true,
          Nat.add_sub_cancel, poly2Mul_z2_coeff, poly2Mul_monom_left]
        rcases Decidable.em (2 ≤ r) with hr2 | hr2 <;>
          rcases Decidable.em (2 ≤ r + 1) with hr1 | hr1 <;>
          rcases Decidable.em (2 ≤ s) with hs2 | hs2 <;>
          simp only [hr2, hr1, hs2, ite_true, ite_false]
        all_goals
          first
          | omega
          | (have h1 : 1 ≤ r + 1 - 2 := by omega
             have h2 : r + 1 - 2 - 1 = r - 2 := by omega
             simp only [h1, ite_true, h2])
          | (have h1 : ¬ (1 ≤ r + 1 - 2) := by omega
             simp only [h1, ite_false])
    have hyZ : ∀ q : Poly2 k, Poly2Eq (poly2Mul (poly2Monom k 0 1) (poly2Mul (sphereZ2 k) q))
        (poly2Mul (sphereZ2 k) (poly2Mul (poly2Monom k 0 1) q)) := by
      intro q r s
      rw [poly2Mul_monom_left 0 1 _ r s, poly2Mul_z2_coeff _ r s]
      rcases s with _ | s
      · simp [poly2Mul_monom_left]
      · simp only [Nat.zero_le, true_and, Nat.sub_zero, show 1 ≤ s + 1 by omega, ite_true,
          Nat.add_sub_cancel, poly2Mul_z2_coeff, poly2Mul_monom_left]
        rcases Decidable.em (2 ≤ r) with hr2 | hr2 <;>
          rcases Decidable.em (2 ≤ s) with hs2 | hs2 <;>
          rcases Decidable.em (2 ≤ s + 1) with hs1 | hs1 <;>
          simp only [hr2, hs2, hs1, ite_true, ite_false]
        all_goals
          first
          | omega
          | (have h1 : 1 ≤ s + 1 - 2 := by omega
             have h2 : s + 1 - 2 - 1 = s - 2 := by omega
             simp only [h1, ite_true, h2])
          | (have h1 : ¬ (1 ≤ s + 1 - 2) := by omega
             simp only [h1, ite_false])
    have hxy : ∀ q : Poly2 k, Poly2Eq (poly2Mul (poly2Monom k 1 0) (poly2Mul (poly2Monom k 0 1) q))
        (poly2Mul (poly2Monom k 0 1) (poly2Mul (poly2Monom k 1 0) q)) := by
      intro q r s
      rw [poly2Mul_monom_left 1 0 _ r s, poly2Mul_monom_left 0 1 _ r s]
      rcases r with _ | r <;> rcases s with _ | s <;> simp [poly2Mul_monom_left]
    have ht1 : Poly2Eq (sphereSub (sphereDy (sphereMul a (sphereZ k)))
        (sphereDz (sphereMul a (sphereY k)))).even
        (poly2Sub (poly2Mul (sphereZ2 k) (poly2Dy a.odd))
          (poly2Smul (3 : k) (poly2Mul (poly2Monom k 0 1) a.odd))) := by
      intro r s
      change ((s + 1 : ℕ) : k) * (sphereMul a (sphereZ k)).even.coeff r (s + 1) +
        -(sphereMul a (sphereY k)).odd.coeff r s =
        (poly2Mul (sphereZ2 k) (poly2Dy a.odd)).coeff r s +
        -(3 * (poly2Mul (poly2Monom k 0 1) a.odd).coeff r s)
      rw [haz_e r (s + 1), hay_o r s, poly2Mul_z2_coeff a.odd r (s + 1),
        poly2Mul_z2_coeff (poly2Dy a.odd) r s, poly2Mul_monom_right a.odd 0 1 r s,
        poly2Mul_monom_left 0 1 a.odd r s]
      change ((s + 1 : ℕ) : k) * (a.odd.coeff r (s + 1) -
          (if 2 ≤ r then a.odd.coeff (r - 2) (s + 1) else 0) -
          (if 2 ≤ s + 1 then a.odd.coeff r (s + 1 - 2) else 0)) +
        -(if 0 ≤ r ∧ 1 ≤ s then a.odd.coeff (r - 0) (s - 1) else 0) =
        (((s + 1 : ℕ) : k) * a.odd.coeff r (s + 1) -
          (if 2 ≤ r then ((s + 1 : ℕ) : k) * a.odd.coeff (r - 2) (s + 1) else 0) -
          (if 2 ≤ s then ((s - 2 + 1 : ℕ) : k) * a.odd.coeff r (s - 2 + 1) else 0)) +
        -(3 * (if 0 ≤ r ∧ 1 ≤ s then a.odd.coeff (r - 0) (s - 1) else 0))
      have h3 : (3 : k) = 1 + 1 + 1 := by
        show ((3 : ℕ) : k) = 1 + 1 + 1
        rw [show (3 : ℕ) = 1 + 1 + 1 by rfl, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      rcases s with _ | _ | s
      · simp only [Nat.zero_le, true_and, Nat.sub_zero,
          show ¬ (1 ≤ 0) by omega, show ¬ (2 ≤ 0) by omega, show ¬ (2 ≤ 1) by omega,
          ite_false, sub_zero, neg_zero, add_zero, mul_zero]
        rcases Decidable.em (2 ≤ r) with hr | hr <;> simp [hr, mul_sub]
      · simp only [Nat.zero_le, true_and, Nat.sub_zero,
          show 1 ≤ 1 by omega, show 2 ≤ 2 by omega, show ¬ (2 ≤ 1) by omega,
          show (2 : ℕ) - 2 = 0 by rfl,
          ite_true, ite_false, sub_zero]
        have h2 : ((2 : ℕ) : k) = 1 + 1 := by
          rw [show (2 : ℕ) = 1 + 1 by rfl, Nat.cast_add, Nat.cast_one]
        rcases Decidable.em (2 ≤ r) with hr | hr
        · simp only [hr, ite_true, h2, h3, sub_eq_add_neg,
            mul_add, add_mul, mul_neg, neg_add, one_mul, add_assoc]
        · simp only [hr, ite_false, h2, h3, sub_eq_add_neg,
            mul_add, add_mul, mul_neg, neg_add, neg_zero, zero_add, one_mul, add_assoc]
      · have hs1 : 1 ≤ s + 2 := by omega
        have hs2 : 2 ≤ s + 2 := by omega
        have hs3 : 2 ≤ s + 2 + 1 := by omega
        have hsub1 : s + 2 + 1 - 2 = s + 1 := by omega
        have hsub2 : s + 2 - 1 = s + 1 := by omega
        have hsub3 : s + 2 - 2 + 1 = s + 1 := by omega
        simp only [Nat.zero_le, true_and, Nat.sub_zero, hs1, hs2, hs3, ite_true,
          hsub1, hsub2, hsub3]
        have hcast : ((s + 2 + 1 : ℕ) : k) = ((s + 1 : ℕ) : k) + 1 + 1 := by
          rw [show s + 2 + 1 = (s + 1) + 1 + 1 by omega, Nat.cast_add, Nat.cast_add, Nat.cast_one]
        rcases Decidable.em (2 ≤ r) with hr | hr
        · simp only [hr, ite_true, h3, sub_eq_add_neg, mul_add, mul_neg, add_assoc]
          congr 1; congr 1
          rw [hcast, add_mul, add_mul, one_mul, neg_add, neg_add, add_mul, add_mul, one_mul,
            neg_add, neg_add, add_assoc, add_assoc]
        · simp only [hr, ite_false, h3, sub_eq_add_neg, mul_add, mul_neg,
            neg_zero, add_zero, add_assoc]
          congr 1
          rw [hcast, add_mul, add_mul, one_mul, neg_add, neg_add, add_mul, add_mul, one_mul,
            neg_add, neg_add, add_assoc, add_assoc]
    have ht2 : Poly2Eq (sphereSub (sphereDz (sphereMul a (sphereX k)))
        (sphereDx (sphereMul a (sphereZ k)))).even
        (poly2Sub (poly2Smul (3 : k) (poly2Mul (poly2Monom k 1 0) a.odd))
          (poly2Mul (sphereZ2 k) (poly2Dx a.odd))) := by
      intro r s
      change (sphereMul a (sphereX k)).odd.coeff r s +
        -(((r + 1 : ℕ) : k) * (sphereMul a (sphereZ k)).even.coeff (r + 1) s) =
        3 * (poly2Mul (poly2Monom k 1 0) a.odd).coeff r s +
        -(poly2Mul (sphereZ2 k) (poly2Dx a.odd)).coeff r s
      rw [hax_o r s, haz_e (r + 1) s, poly2Mul_z2_coeff a.odd (r + 1) s,
        poly2Mul_z2_coeff (poly2Dx a.odd) r s, poly2Mul_monom_right a.odd 1 0 r s,
        poly2Mul_monom_left 1 0 a.odd r s]
      change (if 1 ≤ r ∧ 0 ≤ s then a.odd.coeff (r - 1) (s - 0) else 0) +
        -(((r + 1 : ℕ) : k) * (a.odd.coeff (r + 1) s -
          (if 2 ≤ r + 1 then a.odd.coeff (r + 1 - 2) s else 0) -
          (if 2 ≤ s then a.odd.coeff (r + 1) (s - 2) else 0))) =
        3 * (if 1 ≤ r ∧ 0 ≤ s then a.odd.coeff (r - 1) (s - 0) else 0) +
        -(((r + 1 : ℕ) : k) * a.odd.coeff (r + 1) s -
          (if 2 ≤ r then ((r - 2 + 1 : ℕ) : k) * a.odd.coeff (r - 2 + 1) s else 0) -
          (if 2 ≤ s then ((r + 1 : ℕ) : k) * a.odd.coeff (r + 1) (s - 2) else 0))
      have h3 : (3 : k) = 1 + 1 + 1 := by
        show ((3 : ℕ) : k) = 1 + 1 + 1
        rw [show (3 : ℕ) = 1 + 1 + 1 by rfl, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      rcases r with _ | _ | r
      · simp only [Nat.zero_le, and_true, Nat.sub_zero,
          show ¬ (1 ≤ 0) by omega, show ¬ (2 ≤ 0) by omega, show ¬ (2 ≤ 1) by omega,
          ite_false, sub_zero, zero_add, mul_zero]
        rcases Decidable.em (2 ≤ s) with hs | hs <;> simp [hs, mul_sub]
      · simp only [Nat.zero_le, and_true, Nat.sub_zero,
          show 1 ≤ 1 by omega, show 2 ≤ 2 by omega, show ¬ (2 ≤ 1) by omega,
          show (2 : ℕ) - 2 = 0 by rfl,
          ite_true, ite_false, sub_zero]
        have h2 : ((2 : ℕ) : k) = 1 + 1 := by
          rw [show (2 : ℕ) = 1 + 1 by rfl, Nat.cast_add, Nat.cast_one]
        rcases Decidable.em (2 ≤ s) with hs | hs
        · simp only [hs, ite_true, h2, h3, sub_eq_add_neg,
            mul_add, add_mul, mul_neg, neg_add, neg_neg, one_mul, add_assoc]
          ac_rfl
        · simp only [hs, ite_false, h2, h3, sub_eq_add_neg,
            mul_add, add_mul, mul_neg, neg_add, neg_neg, one_mul, add_assoc]
          ac_rfl
      · have hr1 : 1 ≤ r + 2 := by omega
        have hr2 : 2 ≤ r + 2 := by omega
        have hr3 : 2 ≤ r + 2 + 1 := by omega
        have hsub1 : r + 2 + 1 - 2 = r + 1 := by omega
        have hsub2 : r + 2 - 1 = r + 1 := by omega
        have hsub3 : r + 2 - 2 + 1 = r + 1 := by omega
        simp only [Nat.zero_le, and_true, Nat.sub_zero, hr1, hr2, hr3, ite_true,
          hsub1, hsub2, hsub3]
        have hcast : ((r + 2 + 1 : ℕ) : k) = ((r + 1 : ℕ) : k) + 1 + 1 := by
          rw [show r + 2 + 1 = (r + 1) + 1 + 1 by omega, Nat.cast_add, Nat.cast_add, Nat.cast_one]
        rcases Decidable.em (2 ≤ s) with hs | hs
        · simp only [hs, ite_true, hcast, h3, sub_eq_add_neg,
            mul_add, add_mul, mul_neg, neg_add, neg_neg, one_mul, add_assoc]
          ac_rfl
        · simp only [hs, ite_false, hcast, h3, sub_eq_add_neg,
            mul_add, add_mul, mul_neg, mul_zero, neg_add, neg_neg, neg_zero,
            one_mul, add_assoc]
          ac_rfl
    have ht3 : Poly2Eq (sphereSub (sphereDx (sphereMul a (sphereY k)))
        (sphereDy (sphereMul a (sphereX k)))).odd
        (poly2Sub (poly2Mul (poly2Monom k 0 1) (poly2Dx a.odd))
          (poly2Mul (poly2Monom k 1 0) (poly2Dy a.odd))) := by
      intro r s
      change ((r + 1 : ℕ) : k) * (sphereMul a (sphereY k)).odd.coeff (r + 1) s +
        -(((s + 1 : ℕ) : k) * (sphereMul a (sphereX k)).odd.coeff r (s + 1)) = _
      rw [hay_o (r + 1) s, hax_o r (s + 1)]
      have hdx := poly2Dx_mul_y a.odd r s
      have hdy := poly2Dy_mul_x a.odd r s
      change (poly2Dx (poly2Mul a.odd (poly2Monom k 0 1))).coeff r s +
        -(poly2Dy (poly2Mul a.odd (poly2Monom k 1 0))).coeff r s = _
      rw [hdx, hdy, poly2Mul_comm (poly2Dx a.odd) (poly2Monom k 0 1) r s,
        poly2Mul_comm (poly2Dy a.odd) (poly2Monom k 1 0) r s]
      rfl
    intro i j
    change ((sphereMul (sphereX k) _).even.coeff i j + (sphereMul (sphereY k) _).even.coeff i j) +
      (sphereMul (sphereZ k) _).even.coeff i j = 0
    rw [hmulX_e _ i j, hmulY_e _ i j, hmulZ_e _ i j,
      poly2Mul_congr (poly2Eq_refl _) ht1 i j,
      poly2Mul_congr (poly2Eq_refl _) ht2 i j,
      poly2Mul_congr (poly2Eq_refl _) ht3 i j,
      hmul_sub _ _ _ i j, hmul_sub _ _ _ i j, hmul_sub _ _ _ i j]
    change (((poly2Mul (poly2Monom k 1 0) (poly2Mul (sphereZ2 k) (poly2Dy a.odd))).coeff i j +
        -(poly2Mul (poly2Monom k 1 0) (poly2Smul (3 : k) (poly2Mul (poly2Monom k 0 1) a.odd))).coeff i j) +
      ((poly2Mul (poly2Monom k 0 1) (poly2Smul (3 : k) (poly2Mul (poly2Monom k 1 0) a.odd))).coeff i j +
        -(poly2Mul (poly2Monom k 0 1) (poly2Mul (sphereZ2 k) (poly2Dx a.odd))).coeff i j)) +
      ((poly2Mul (sphereZ2 k) (poly2Mul (poly2Monom k 0 1) (poly2Dx a.odd))).coeff i j +
        -(poly2Mul (sphereZ2 k) (poly2Mul (poly2Monom k 1 0) (poly2Dy a.odd))).coeff i j) = 0
    have hsmul_mul : ∀ (u p : Poly2 k),
        (poly2Mul u (poly2Smul (3 : k) p)).coeff i j = 3 * (poly2Mul u p).coeff i j := by
      intro u p
      change fieldSum (i + 1) (fun c => fieldSum (j + 1) (fun d => u.coeff c d * (3 * p.coeff (i - c) (j - d)))) =
        3 * fieldSum (i + 1) (fun c => fieldSum (j + 1) (fun d => u.coeff c d * p.coeff (i - c) (j - d)))
      rw [fieldSum_mul_left]
      apply fieldSum_congr; intro c _
      rw [fieldSum_mul_left]
      apply fieldSum_congr; intro d _
      rw [mul_left_comm]
    rw [hsmul_mul, hsmul_mul, hxZ (poly2Dy a.odd) i j, hyZ (poly2Dx a.odd) i j, hxy a.odd i j]
    have hcancel : ∀ A B C : k, ((A + -B) + (B + -C)) + (C + -A) = 0 := by
      intro A B C
      simp only [add_assoc]
      rw [← add_assoc (-B) B, neg_add_cancel, zero_add,
        ← add_assoc (-C) C, neg_add_cancel, zero_add, add_neg_cancel]
    exact hcancel _ _ _
  · -- Odd part of sphereD1 (a*x, a*y, a*z) = 0
    intro i j
    change ((sphereMul (sphereX k) _).odd.coeff i j + (sphereMul (sphereY k) _).odd.coeff i j) +
      (sphereMul (sphereZ k) _).odd.coeff i j = 0
    rw [hmulX_o _ i j, hmulY_o _ i j, hmulZ_o _ i j,
      poly2Mul_monom_left 1 0 _ i j, poly2Mul_monom_left 0 1 _ i j]
    -- Simplify the 3 components
    have ho1 : ∀ r s, (sphereSub (sphereDy (sphereMul a (sphereZ k)))
        (sphereDz (sphereMul a (sphereY k)))).odd.coeff r s = (poly2Dy a.even).coeff r s := by
      intro r s
      change ((s + 1 : ℕ) : k) * (sphereMul a (sphereZ k)).odd.coeff r (s + 1) + -(0 : k) = _
      rw [haz_o r (s + 1), neg_zero, add_zero]; rfl
    have ho2 : ∀ r s, (sphereSub (sphereDz (sphereMul a (sphereX k)))
        (sphereDx (sphereMul a (sphereZ k)))).odd.coeff r s = -(poly2Dx a.even).coeff r s := by
      intro r s
      change (0 : k) + -(((r + 1 : ℕ) : k) * (sphereMul a (sphereZ k)).odd.coeff (r + 1) s) = _
      rw [haz_o (r + 1) s, zero_add]; rfl
    have ho3 : (sphereSub (sphereDx (sphereMul a (sphereY k)))
        (sphereDy (sphereMul a (sphereX k)))).even.coeff i j =
        (poly2Mul (poly2Dx a.even) (poly2Monom k 0 1)).coeff i j -
        (poly2Mul (poly2Dy a.even) (poly2Monom k 1 0)).coeff i j := by
      change ((i + 1 : ℕ) : k) * (sphereMul a (sphereY k)).even.coeff (i + 1) j +
        -(((j + 1 : ℕ) : k) * (sphereMul a (sphereX k)).even.coeff i (j + 1)) = _
      rw [hay_e (i + 1) j, hax_e i (j + 1)]
      have hdx := poly2Dx_mul_y a.even i j
      have hdy := poly2Dy_mul_x a.even i j
      change (poly2Dx (poly2Mul a.even (poly2Monom k 0 1))).coeff i j +
        -(poly2Dy (poly2Mul a.even (poly2Monom k 1 0))).coeff i j = _
      rw [hdx, hdy, sub_eq_add_neg]
    rw [ho3, poly2Mul_monom_right (poly2Dx a.even) 0 1 i j,
      poly2Mul_monom_right (poly2Dy a.even) 1 0 i j]
    rcases i with _ | i <;> rcases j with _ | j
    · simp
    · simp only [Nat.zero_le, true_and, Nat.sub_zero,
        show ¬ (1 ≤ 0) by omega, show 1 ≤ j + 1 by omega,
        false_and, ite_true, ite_false, zero_add, sub_zero, Nat.add_sub_cancel]
      rw [ho2, neg_add_cancel]
    · simp only [Nat.zero_le, and_true, Nat.sub_zero,
        show ¬ (1 ≤ 0) by omega, show 1 ≤ i + 1 by omega,
        and_false, ite_true, ite_false, add_zero, zero_sub, Nat.add_sub_cancel]
      rw [ho1, add_neg_cancel]
    · simp only [Nat.zero_le, and_true, Nat.sub_zero,
        show 1 ≤ i + 1 by omega, show 1 ≤ j + 1 by omega,
        ite_true, Nat.add_sub_cancel]
      rw [ho1, ho2, sub_eq_add_neg, add_assoc,
        ← add_assoc (-(poly2Dx a.even).coeff (i + 1) j), neg_add_cancel, zero_add, add_neg_cancel]

/-! ## Section 4: Part 4(b) — Dominance of Stereographic Projection `stereo0` -/

private def poly2Eval {k : Type} [Field k] (p : Poly2 k) (x y : k) : k :=
  fieldSum p.bound fun i => fieldSum p.bound fun j => p.coeff i j * (x ^ i * y ^ j)

private theorem poly2Eval_extend {k : Type} [Field k] (p : Poly2 k) {N : ℕ} (hN : p.bound ≤ N)
    (x y : k) :
    poly2Eval p x y = fieldSum N fun i => fieldSum N fun j => p.coeff i j * (x ^ i * y ^ j) := by
  unfold poly2Eval
  rw [fieldSum_extend hN]
  · apply fieldSum_congr; intro i _
    rw [fieldSum_extend hN]
    intro j hj
    rw [p.zero_of_ge i j (Or.inr (by omega)), zero_mul]
  · intro i hi
    apply fieldSum_zero; intro j _
    rw [p.zero_of_ge i j (Or.inl (by omega)), zero_mul]

private theorem poly2Eval_congr {k : Type} [Field k] {p q : Poly2 k} (h : Poly2Eq p q) (x y : k) :
    poly2Eval p x y = poly2Eval q x y := by
  rw [poly2Eval_extend p (Nat.le_max_left p.bound q.bound) x y,
    poly2Eval_extend q (Nat.le_max_right p.bound q.bound) x y]
  apply fieldSum_congr; intro i _
  apply fieldSum_congr; intro j _
  rw [h i j]

private theorem poly2Eval_zero {k : Type} [Field k] (x y : k) :
    poly2Eval (poly2Zero k) x y = 0 := rfl

private theorem poly2Eval_const {k : Type} [Field k] (c x y : k) :
    poly2Eval (poly2Const c) x y = c := by
  unfold poly2Eval poly2Const
  simp [fieldSum, pow_zero]

private theorem poly2Eval_monom {k : Type} [Field k] (a b : ℕ) (x y : k) :
    poly2Eval (poly2Monom k a b) x y = x ^ a * y ^ b := by
  unfold poly2Eval poly2Monom
  dsimp only
  rw [fieldSum_eq_single (max a b + 1) a _ (by omega)]
  · rw [fieldSum_eq_single (max a b + 1) b _ (by omega)]
    · rw [if_pos ⟨rfl, rfl⟩, one_mul]
    · intro j _ hjb
      rw [if_neg (fun h => hjb h.2), zero_mul]
  · intro i _ hia
    apply fieldSum_zero; intro j _
    rw [if_neg (fun h => hia h.1), zero_mul]

private theorem poly2Eval_add {k : Type} [Field k] (p q : Poly2 k) (x y : k) :
    poly2Eval (poly2Add p q) x y = poly2Eval p x y + poly2Eval q x y := by
  rw [poly2Eval_extend p (Nat.le_max_left p.bound q.bound) x y,
    poly2Eval_extend q (Nat.le_max_right p.bound q.bound) x y]
  unfold poly2Eval poly2Add
  simp only [add_mul, fieldSum_add]

private theorem poly2Eval_neg {k : Type} [Field k] (p : Poly2 k) (x y : k) :
    poly2Eval (poly2Neg p) x y = -poly2Eval p x y := by
  unfold poly2Eval poly2Neg
  simp only [neg_mul, fieldSum_neg]

private theorem poly2Eval_sub {k : Type} [Field k] (p q : Poly2 k) (x y : k) :
    poly2Eval (poly2Sub p q) x y = poly2Eval p x y - poly2Eval q x y := by
  unfold poly2Sub
  rw [poly2Eval_add, poly2Eval_neg, sub_eq_add_neg]

private theorem poly2Eval_smul {k : Type} [Field k] (c : k) (p : Poly2 k) (x y : k) :
    poly2Eval (poly2Smul c p) x y = c * poly2Eval p x y := by
  unfold poly2Eval poly2Smul
  rw [fieldSum_mul_left]
  apply fieldSum_congr; intro i _
  rw [fieldSum_mul_left]
  apply fieldSum_congr; intro j _
  rw [mul_assoc]

private theorem poly2Eval_mul {k : Type} [Field k] (p q : Poly2 k) (x y : k) :
    poly2Eval (poly2Mul p q) x y = poly2Eval p x y * poly2Eval q x y := by
  have h1d : ∀ (M N : ℕ) (f g : ℕ → k) (t : k),
      (∀ i, M ≤ i → f i = 0) → (∀ j, N ≤ j → g j = 0) →
      fieldSum (M + N) (fun s => fieldSum (s + 1) (fun a => f a * g (s - a)) * t ^ s) =
      fieldSum M (fun a => f a * t ^ a) * fieldSum N (fun b => g b * t ^ b) := by
    intro M N f g t hf hg
    rw [fieldSum_mul_right]
    rw [fieldSum_congr fun a _ => fieldSum_mul_left (f a * t ^ a) N (fun b => g b * t ^ b)]
    -- Expand LHS by swapping sums over (s, a) -> (a, b) with s = a + b
    have hpow : ∀ s a, a ≤ s → f a * g (s - a) * t ^ s = (f a * t ^ a) * (g (s - a) * t ^ (s - a)) := by
      intro s a has
      have hsplit : s = a + (s - a) := by omega
      rw [show t ^ s = t ^ a * t ^ (s - a) by rw [← pow_add, ← hsplit]]
      rw [mul_assoc, mul_assoc, mul_left_comm (g (s - a)) (t ^ a)]
    have hlhs : fieldSum (M + N) (fun s => fieldSum (s + 1) (fun a => f a * g (s - a)) * t ^ s) =
        fieldSum (M + N) (fun s => fieldSum (M + N) (fun a =>
          if a ≤ s then (f a * t ^ a) * (g (s - a) * t ^ (s - a)) else 0)) := by
      apply fieldSum_congr; intro s hs
      rw [fieldSum_mul_right]
      rw [← fieldSum_extend (show s + 1 ≤ M + N by omega) (fun a => if a ≤ s then (f a * t ^ a) * (g (s - a) * t ^ (s - a)) else 0)]
      · apply fieldSum_congr; intro a ha
        rw [if_pos (show a ≤ s by omega), ← hpow s a (by omega)]
      · intro a ha
        rw [if_neg (by omega)]
    rw [hlhs, fieldSum_comm]
    rw [← fieldSum_extend (Nat.le_add_right M N)]
    · apply fieldSum_congr; intro a ha
      -- Shift s = a + b
      have hshift : ∀ r,
          fieldSum (a + r) (fun s => if a ≤ s then (f a * t ^ a) * (g (s - a) * t ^ (s - a)) else 0) =
          fieldSum r (fun b => (f a * t ^ a) * (g b * t ^ b)) := by
        intro r
        induction r with
        | zero =>
          rw [Nat.add_zero]
          exact fieldSum_zero a _ fun s hs => if_neg (by omega)
        | succ r ihr =>
          rw [← Nat.add_assoc]
          unfold fieldSum
          dsimp only
          rw [ihr, if_pos (by omega), Nat.add_sub_cancel_left]
      have hMN : M + N = a + (M + N - a) := by omega
      rw [hMN, hshift (M + N - a)]
      rw [← fieldSum_extend (show N ≤ M + N - a by omega)]
      intro b hb
      rw [hg b hb, zero_mul, mul_zero]
    · intro a ha
      apply fieldSum_zero; intro s _
      split
      · rw [hf a ha, zero_mul, zero_mul]
      · rfl
  -- Apply h1d to x first, then to y
  unfold poly2Eval
  change fieldSum (p.bound + q.bound) (fun i => fieldSum (p.bound + q.bound) (fun j =>
      fieldSum (i + 1) (fun a => fieldSum (j + 1) (fun b =>
        p.coeff a b * q.coeff (i - a) (j - b))) * (x ^ i * y ^ j))) = _
  have hinner : ∀ i,
      fieldSum (p.bound + q.bound) (fun j =>
        fieldSum (i + 1) (fun a => fieldSum (j + 1) (fun b =>
          p.coeff a b * q.coeff (i - a) (j - b))) * (x ^ i * y ^ j)) =
      fieldSum (i + 1) (fun a =>
        (fieldSum p.bound (fun b => p.coeff a b * y ^ b)) *
        (fieldSum q.bound (fun d => q.coeff (i - a) d * y ^ d))) * x ^ i := by
    intro i
    have hstep1 : fieldSum (p.bound + q.bound) (fun j =>
        fieldSum (i + 1) (fun a => fieldSum (j + 1) (fun b =>
          p.coeff a b * q.coeff (i - a) (j - b))) * (x ^ i * y ^ j)) =
      fieldSum (i + 1) (fun a =>
        fieldSum (p.bound + q.bound) (fun j =>
          fieldSum (j + 1) (fun b => p.coeff a b * q.coeff (i - a) (j - b)) * y ^ j) * x ^ i) := by
      calc fieldSum (p.bound + q.bound) (fun j =>
              fieldSum (i + 1) (fun a => fieldSum (j + 1) (fun b =>
                p.coeff a b * q.coeff (i - a) (j - b))) * (x ^ i * y ^ j))
          = fieldSum (p.bound + q.bound) (fun j => fieldSum (i + 1) (fun a =>
              fieldSum (j + 1) (fun b => p.coeff a b * q.coeff (i - a) (j - b)) * y ^ j * x ^ i)) := by
            apply fieldSum_congr; intro j _
            rw [fieldSum_mul_right]
            apply fieldSum_congr; intro a _
            rw [mul_comm (x ^ i) (y ^ j), ← mul_assoc]
        _ = fieldSum (i + 1) (fun a => fieldSum (p.bound + q.bound) (fun j =>
              fieldSum (j + 1) (fun b => p.coeff a b * q.coeff (i - a) (j - b)) * y ^ j * x ^ i)) :=
            fieldSum_comm _ _ _
        _ = fieldSum (i + 1) (fun a => fieldSum (p.bound + q.bound) (fun j =>
              fieldSum (j + 1) (fun b => p.coeff a b * q.coeff (i - a) (j - b)) * y ^ j) * x ^ i) := by
            apply fieldSum_congr; intro a _
            rw [fieldSum_mul_right]
    rw [hstep1, fieldSum_mul_right]
    apply fieldSum_congr; intro a _
    congr 1
    exact h1d p.bound q.bound (fun b => p.coeff a b) (fun d => q.coeff (i - a) d) y
      (fun b hb => p.zero_of_ge a b (Or.inr hb))
      (fun d hd => q.zero_of_ge (i - a) d (Or.inr hd))
  rw [fieldSum_congr fun i _ => hinner i]
  rw [h1d p.bound q.bound
    (fun a => fieldSum p.bound (fun b => p.coeff a b * y ^ b))
    (fun c => fieldSum q.bound (fun d => q.coeff c d * y ^ d)) x
    (fun a ha => fieldSum_zero _ _ fun b _ => by rw [p.zero_of_ge a b (Or.inl ha), zero_mul])
    (fun c hc => fieldSum_zero _ _ fun d _ => by rw [q.zero_of_ge c d (Or.inl hc), zero_mul])]
  congr 1
  · apply fieldSum_congr; intro a _
    rw [fieldSum_mul_right]
    apply fieldSum_congr; intro b _
    rw [mul_assoc, mul_comm (y ^ b) (x ^ a)]
  · apply fieldSum_congr; intro c _
    rw [fieldSum_mul_right]
    apply fieldSum_congr; intro d _
    rw [mul_assoc, mul_comm (y ^ d) (x ^ c)]

private theorem poly2Eval_pow {k : Type} [Field k] (p : Poly2 k) (n : ℕ) (x y : k) :
    poly2Eval (poly2Pow p n) x y = (poly2Eval p x y) ^ n := by
  induction n with
  | zero => rw [poly2Pow, pow_zero]; exact poly2Eval_const 1 x y
  | succ n ih =>
    unfold poly2Pow
    rw [poly2Eval_mul, ih, pow_succ]

private theorem poly2Eval_sum {k : Type} [Field k] (n : ℕ) (f : ℕ → Poly2 k) (x y : k) :
    poly2Eval (poly2Sum n f) x y = fieldSum n (fun i => poly2Eval (f i) x y) := by
  induction n with
  | zero => exact poly2Eval_zero x y
  | succ n ih =>
    unfold poly2Sum fieldSum
    rw [poly2Eval_add, ih]

private theorem poly2Eval_polyR {k : Type} [Field k] (u v : k) :
    poly2Eval (polyR k) u v = u ^ 2 + v ^ 2 + 1 := by
  unfold polyR
  rw [poly2Eval_add, poly2Eval_add, poly2Eval_monom, poly2Eval_monom, poly2Eval_const]
  simp only [pow_zero, mul_one, one_mul]

private theorem poly2Eval_stereoPoly2 {k : Type} [Field k] (p : Poly2 k) (u v : k)
    (hR : u ^ 2 + v ^ 2 + 1 ≠ 0) :
    poly2Eval (stereoPoly2 p).num u v / (u ^ 2 + v ^ 2 + 1) ^ (stereoPoly2 p).pow =
    poly2Eval p (2 * u / (u ^ 2 + v ^ 2 + 1)) (2 * v / (u ^ 2 + v ^ 2 + 1)) := by
  let R := u ^ 2 + v ^ 2 + 1
  have hRpow : R ^ (2 * p.bound) ≠ 0 := pow_ne_zero _ hR
  change poly2Eval (stereoPoly2 p).num u v / R ^ (2 * p.bound) = _
  rw [div_eq_iff hRpow]
  unfold stereoPoly2
  dsimp only
  conv_rhs => unfold poly2Eval
  rw [poly2Eval_sum, fieldSum_mul_right]
  apply fieldSum_congr; intro i hi
  rw [poly2Eval_sum, fieldSum_mul_right]
  apply fieldSum_congr; intro j hj
  rw [poly2Eval_smul, poly2Eval_mul, poly2Eval_mul,
    poly2Eval_pow, poly2Eval_pow, poly2Eval_pow,
    poly2Eval_smul, poly2Eval_smul, poly2Eval_monom, poly2Eval_monom,
    poly2Eval_polyR]
  simp only [pow_zero, pow_one, mul_one, one_mul]
  have hsplit : 2 * p.bound = i + j + (2 * p.bound - i - j) := by omega
  rw [div_pow, div_pow, mul_assoc (p.coeff i j)]
  congr 1
  conv_rhs => rw [hsplit, pow_add, pow_add]
  have hRi : R ^ i ≠ 0 := pow_ne_zero _ hR
  have hRj : R ^ j ≠ 0 := pow_ne_zero _ hR
  change (2 * u) ^ i * ((2 * v) ^ j * R ^ (2 * p.bound - i - j)) =
    (2 * u) ^ i / R ^ i * ((2 * v) ^ j / R ^ j) * (R ^ i * R ^ j * R ^ (2 * p.bound - i - j))
  rw [← mul_assoc ((2 * u) ^ i / R ^ i * ((2 * v) ^ j / R ^ j)),
    mul_assoc ((2 * u) ^ i / R ^ i),
    mul_comm (R ^ i) (R ^ j),
    ← mul_assoc ((2 * v) ^ j / R ^ j),
    div_mul_cancel₀ _ hRj,
    mul_comm ((2 * v) ^ j) (R ^ i),
    ← mul_assoc ((2 * u) ^ i / R ^ i),
    div_mul_cancel₀ _ hRi,
    mul_assoc]

private theorem poly2Eval_stereo0 {k : Type} [Field k] (a : SphereRing k) (u v : k)
    (hR : u ^ 2 + v ^ 2 + 1 ≠ 0) :
    poly2Eval (stereo0 a).num u v / (u ^ 2 + v ^ 2 + 1) ^ (stereo0 a).pow =
    poly2Eval a.even (2 * u / (u ^ 2 + v ^ 2 + 1)) (2 * v / (u ^ 2 + v ^ 2 + 1)) +
    ((1 - u ^ 2 - v ^ 2) / (u ^ 2 + v ^ 2 + 1)) *
      poly2Eval a.odd (2 * u / (u ^ 2 + v ^ 2 + 1)) (2 * v / (u ^ 2 + v ^ 2 + 1)) := by
  let R := u ^ 2 + v ^ 2 + 1
  unfold stereo0 fracRAdd fracRMul
  dsimp only
  rw [poly2Eval_add, poly2Eval_mul, poly2Eval_mul, poly2Eval_mul, poly2Eval_pow, poly2Eval_pow,
    poly2Eval_polyR]
  have h1 : ∀ (A B : k) (m n : ℕ), (A * R ^ n + B * R ^ m) / R ^ (m + n) = A / R ^ m + B / R ^ n := by
    intro A B m n
    have hRm : R ^ m ≠ 0 := pow_ne_zero _ hR
    have hRn : R ^ n ≠ 0 := pow_ne_zero _ hR
    rw [pow_add, add_div, mul_div_mul_right _ _ hRn, mul_comm (R ^ m) (R ^ n),
      mul_div_mul_right _ _ hRm]
  rw [h1, poly2Eval_stereoPoly2 a.even u v hR]
  congr 1
  rw [pow_add, mul_div_mul_comm, poly2Eval_stereoPoly2 a.odd u v hR]
  congr 1
  unfold stereoZ
  dsimp only
  rw [poly2Eval_sub, poly2Eval_sub, poly2Eval_const, poly2Eval_monom, poly2Eval_monom]
  simp only [pow_zero, mul_one, one_mul, pow_one]
  rfl

/-- Constructive root-bound lemma: a univariate polynomial over a field `k` vanishing on an
injective sequence `seq : ℕ → k` has all coefficients zero. -/
private theorem poly1_vanish_of_inf_roots {k : Type} [Field k] (N : ℕ) :
    ∀ (c : ℕ → k) (seq : ℕ → k),
      (∀ i j, seq i = seq j → i = j) →
      (∀ t, fieldSum N (fun i => c i * (seq t) ^ i) = 0) →
      ∀ i < N, c i = 0 := by
  induction N with
  | zero => intro _ _ _ _ i hi; omega
  | succ N ih =>
    intro c seq hinj hvan
    let a := seq 0
    -- Write f(X) - f(a) = (X - a) * g(X) where g(X) = ∑_{j < N} g_j X^j
    -- Explicitly: X^{i+1} - a^{i+1} = (X - a) * ∑_{j=0}^i a^{i - j} X^j
    let g : ℕ → k := fun j =>
      fieldSum N (fun i => if j ≤ i then c (i + 1) * a ^ (i - j) else 0)
    have hfactor : ∀ x : k,
        fieldSum (N + 1) (fun i => c i * x ^ i) - fieldSum (N + 1) (fun i => c i * a ^ i) =
        (x - a) * fieldSum N (fun j => g j * x ^ j) := by
      intro x
      rw [fieldSum_succ_shift, fieldSum_succ_shift]
      simp only [pow_zero, mul_one]
      rw [
        show (c 0 + fieldSum N (fun i => c (i + 1) * x ^ (i + 1))) -
          (c 0 + fieldSum N (fun i => c (i + 1) * a ^ (i + 1))) =
          fieldSum N (fun i => c (i + 1) * (x ^ (i + 1) - a ^ (i + 1))) by
            rw [show (c 0 + fieldSum N (fun i => c (i + 1) * x ^ (i + 1))) -
                (c 0 + fieldSum N (fun i => c (i + 1) * a ^ (i + 1))) =
                fieldSum N (fun i => c (i + 1) * x ^ (i + 1)) - fieldSum N (fun i => c (i + 1) * a ^ (i + 1)) by
              simp only [sub_eq_add_neg, neg_add, add_assoc]
              rw [add_left_comm (fieldSum N (fun i => c (i + 1) * x ^ (i + 1))) (-c 0),
                ← add_assoc (c 0), add_neg_cancel, zero_add]]
            rw [← fieldSum_sub]
            apply fieldSum_congr; intro i _; rw [mul_sub]]
      have hgeom : ∀ m : ℕ, x ^ (m + 1) - a ^ (m + 1) =
          (x - a) * fieldSum (m + 1) (fun j => a ^ (m - j) * x ^ j) := by
        intro m
        induction m with
        | zero => simp [fieldSum]
        | succ m ihm =>
          conv_rhs => unfold fieldSum
          dsimp only
          rw [Nat.sub_self, pow_zero, one_mul, mul_add]
          have hshift : fieldSum (m + 1) (fun j => a ^ (m + 1 - j) * x ^ j) =
              a * fieldSum (m + 1) (fun j => a ^ (m - j) * x ^ j) := by
            rw [fieldSum_mul_left]
            apply fieldSum_congr; intro j hj
            have h1 : m + 1 - j = (m - j) + 1 := by omega
            rw [h1, pow_succ, mul_comm (a ^ (m - j)) a, mul_assoc]
          rw [hshift, mul_left_comm (x - a) a, ← ihm]
          rw [pow_succ x (m + 1), pow_succ a (m + 1), sub_mul, mul_sub]
          simp only [sub_eq_add_neg, add_assoc]
          rw [mul_comm a (x ^ (m + 1)), mul_comm (x ^ (m + 1)) x, mul_comm (a ^ (m + 1)) a,
            add_comm (x * x ^ (m + 1)) (-(x ^ (m + 1) * a)),
            add_left_comm (-(a * a ^ (m + 1))) (-(x ^ (m + 1) * a)),
            ← add_assoc (x ^ (m + 1) * a) (-(x ^ (m + 1) * a)),
            add_neg_cancel, zero_add, add_comm]
      rw [fieldSum_mul_left]
      have hcomm : fieldSum N (fun j => (x - a) * (g j * x ^ j)) =
          fieldSum N (fun i => c (i + 1) * ((x - a) * fieldSum (i + 1) (fun j => a ^ (i - j) * x ^ j))) := by
        calc fieldSum N (fun j => (x - a) * (g j * x ^ j))
            = fieldSum N (fun j => fieldSum N (fun i =>
                if j ≤ i then c (i + 1) * ((x - a) * (a ^ (i - j) * x ^ j)) else 0)) := by
              apply fieldSum_congr; intro j _
              dsimp only [g]
              rw [fieldSum_mul_right, fieldSum_mul_left]
              apply fieldSum_congr; intro i _
              split
              · rw [mul_assoc, mul_left_comm (x - a) (c (i + 1))]
              · rw [zero_mul, mul_zero]
          _ = fieldSum N (fun i => fieldSum N (fun j =>
                if j ≤ i then c (i + 1) * ((x - a) * (a ^ (i - j) * x ^ j)) else 0)) :=
              fieldSum_comm N N _
          _ = fieldSum N (fun i => c (i + 1) * ((x - a) * fieldSum (i + 1) (fun j => a ^ (i - j) * x ^ j))) := by
              apply fieldSum_congr; intro i hi
              rw [fieldSum_mul_left, fieldSum_mul_left]
              rw [← fieldSum_extend (show i + 1 ≤ N by omega) (fun j =>
                  if j ≤ i then c (i + 1) * ((x - a) * (a ^ (i - j) * x ^ j)) else 0)]
              · apply fieldSum_congr; intro j hj
                rw [if_pos (by omega)]
              · intro j hj
                rw [if_neg (by omega)]
      rw [hcomm]
      apply fieldSum_congr; intro i _
      rw [hgeom i]
    have hg0 : ∀ t, fieldSum N (fun j => g j * (seq (t + 1)) ^ j) = 0 := by
      intro t
      have hne : seq (t + 1) - a ≠ 0 := by
        intro h
        have heq : seq (t + 1) = seq 0 := sub_eq_zero.mp h
        have := hinj (t + 1) 0 heq
        omega
      have hf := hfactor (seq (t + 1))
      rw [hvan (t + 1), hvan 0, sub_self] at hf
      exact (mul_eq_zero.mp hf.symm).resolve_left hne
    have hg_zero : ∀ j < N, g j = 0 :=
      ih g (fun t => seq (t + 1)) (fun i j h => by have := hinj (i + 1) (j + 1) h; omega) hg0
    -- Back-substitute from j = N - 1 down to 0 to get c (j + 1) = 0 for all j < N
    have hc_succ : ∀ d ≤ N, ∀ j < N, N - d ≤ j → c (j + 1) = 0 := by
      intro d
      induction d with
      | zero => intro _ j hj hge; omega
      | succ d ihd =>
        intro hdN j hj hge
        rcases Decidable.em (N - d ≤ j) with h1 | h1
        · exact ihd (by omega) j hj h1
        · have hj_eq : j = N - (d + 1) := by omega
          have hgj := hg_zero j hj
          dsimp only [g] at hgj
          rw [fieldSum_eq_single N j _ hj] at hgj
          · rw [if_pos (Nat.le_refl j), Nat.sub_self, pow_zero, mul_one] at hgj
            exact hgj
          · intro i hi hij
            rcases Decidable.em (j ≤ i) with hle | hlt
            · rw [if_pos hle, ihd (by omega) i hi (by omega), zero_mul]
            · rw [if_neg hlt]
    have hc_pos : ∀ j < N, c (j + 1) = 0 := fun j hj => hc_succ N (Nat.le_refl N) j hj (by omega)
    have hc0 : c 0 = 0 := by
      have h0 := hvan 0
      rw [fieldSum_succ_shift, pow_zero, mul_one,
        fieldSum_zero N _ fun j hj => by rw [hc_pos j hj, zero_mul], add_zero] at h0
      exact h0
    intro i hi
    cases i with
    | zero => exact hc0
    | succ j => exact hc_pos j (by omega)

private theorem poly2_vanish_of_stereo_vanish {k : Type} [Field k] (hchar : CharZeroK k)
    (p : Poly2 k)
    (hvan : ∀ m s : ℕ, 1 ≤ m → 1 ≤ s →
      poly2Eval p
        (2 * (s : k) / ((s : k) ^ 2 + ((m : k) * (s : k)) ^ 2 + 1))
        (2 * ((m : k) * (s : k)) / ((s : k) ^ 2 + ((m : k) * (s : k)) ^ 2 + 1)) = 0) :
    Poly2Eq p (poly2Zero k) := by
  -- For each m ≥ 1, the univariate polynomial g_m(X) = p(X, m*X) vanishes on the injective sequence
  -- x(s) = 2s / ((1 + m²) s² + 1) for s ≥ 1.
  have hhom : ∀ m : ℕ, 1 ≤ m → ∀ d < 2 * p.bound,
      fieldSum (d + 1) (fun j => (if d - j < p.bound ∧ j < p.bound then p.coeff (d - j) j else 0) *
        (m : k) ^ j) = 0 := by
    intro m hm
    let seq : ℕ → k := fun t =>
      2 * ((t + 1 : ℕ) : k) / (((t + 1 : ℕ) : k) ^ 2 + ((m : k) * ((t + 1 : ℕ) : k)) ^ 2 + 1)
    have hden_ne : ∀ t : ℕ,
        (((t + 1 : ℕ) : k) ^ 2 + ((m : k) * ((t + 1 : ℕ) : k)) ^ 2 + 1) ≠ 0 := by
      intro t
      have hcast : (((t + 1 : ℕ) : k) ^ 2 + ((m : k) * ((t + 1 : ℕ) : k)) ^ 2 + 1) =
          (((t + 1) ^ 2 + (m * (t + 1)) ^ 2 + 1 : ℕ) : k) := by
        simp [Nat.cast_add, natCast_mul, natCast_pow, Nat.cast_one]
      rw [hcast]
      exact hchar _ (by omega)
    have hseq_inj : ∀ t₁ t₂, seq t₁ = seq t₂ → t₁ = t₂ := by
      intro t₁ t₂ heq
      dsimp only [seq] at heq
      rw [div_eq_div_iff (hden_ne t₁) (hden_ne t₂)] at heq
      -- Both sides are natural-number casts; compare as ℕ via CharZeroK
      let s₁ := t₁ + 1
      let s₂ := t₂ + 1
      have hdiff : ((2 * s₁ * (s₂ ^ 2 + (m * s₂) ^ 2 + 1) : ℕ) : k) =
          ((2 * s₂ * (s₁ ^ 2 + (m * s₁) ^ 2 + 1) : ℕ) : k) := by
        simpa [s₁, s₂, Nat.cast_add, natCast_mul, natCast_pow, Nat.cast_one, Nat.cast_ofNat] using heq
      have hnat_eq : 2 * s₁ * (s₂ ^ 2 + (m * s₂) ^ 2 + 1) =
          2 * s₂ * (s₁ ^ 2 + (m * s₁) ^ 2 + 1) := by
        rcases Nat.lt_or_ge (2 * s₁ * (s₂ ^ 2 + (m * s₂) ^ 2 + 1))
            (2 * s₂ * (s₁ ^ 2 + (m * s₁) ^ 2 + 1)) with hlt | hge
        · exfalso
          have hsub : ((2 * s₂ * (s₁ ^ 2 + (m * s₁) ^ 2 + 1) -
              2 * s₁ * (s₂ ^ 2 + (m * s₂) ^ 2 + 1) : ℕ) : k) = 0 := by
            have hadd : 2 * s₁ * (s₂ ^ 2 + (m * s₂) ^ 2 + 1) +
                (2 * s₂ * (s₁ ^ 2 + (m * s₁) ^ 2 + 1) - 2 * s₁ * (s₂ ^ 2 + (m * s₂) ^ 2 + 1)) =
                2 * s₂ * (s₁ ^ 2 + (m * s₁) ^ 2 + 1) := by omega
            have := congrArg (fun n : ℕ => (n : k)) hadd
            rw [Nat.cast_add, hdiff] at this
            exact add_left_cancel (this.trans (add_zero _).symm)
          exact hchar _ (by omega) hsub
        · rcases Nat.lt_or_ge (2 * s₂ * (s₁ ^ 2 + (m * s₁) ^ 2 + 1))
              (2 * s₁ * (s₂ ^ 2 + (m * s₂) ^ 2 + 1)) with hgt | hle
          · exfalso
            have hsub : ((2 * s₁ * (s₂ ^ 2 + (m * s₂) ^ 2 + 1) -
                2 * s₂ * (s₁ ^ 2 + (m * s₁) ^ 2 + 1) : ℕ) : k) = 0 := by
              have hadd : 2 * s₂ * (s₁ ^ 2 + (m * s₁) ^ 2 + 1) +
                  (2 * s₁ * (s₂ ^ 2 + (m * s₂) ^ 2 + 1) - 2 * s₂ * (s₁ ^ 2 + (m * s₁) ^ 2 + 1)) =
                  2 * s₁ * (s₂ ^ 2 + (m * s₂) ^ 2 + 1) := by omega
              have := congrArg (fun n : ℕ => (n : k)) hadd
              rw [Nat.cast_add, ← hdiff] at this
              exact add_left_cancel (this.trans (add_zero _).symm)
            exact hchar _ (by omega) hsub
          · omega
      -- Now 2*s1*(1 + (1+m^2)*s2^2) = 2*s2*(1 + (1+m^2)*s1^2) => s1 = s2
      have hfactor : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a < b →
          2 * a * (b ^ 2 + (m * b) ^ 2 + 1) > 2 * b * (a ^ 2 + (m * a) ^ 2 + 1) := by
        intro a b ha hb hab
        have h1 : (1 + m ^ 2) * a * b ≥ 2 := by
          have : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (by omega)
          have : 2 ≤ 1 + m ^ 2 := by omega
          have : 2 * 1 ≤ (1 + m ^ 2) * a := Nat.mul_le_mul this ha
          have : 2 * 1 ≤ (1 + m ^ 2) * a * b := Nat.mul_le_mul this hb
          omega
        have hexp1 : 2 * a * (b ^ 2 + (m * b) ^ 2 + 1) = 2 * a * b * ((1 + m ^ 2) * b) + 2 * a := by
          have : b ^ 2 + (m * b) ^ 2 = (1 + m ^ 2) * (b * b) := by
            rw [Nat.mul_pow, Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.one_mul]
          rw [Nat.mul_add, this, Nat.mul_one]
          have : 2 * a * ((1 + m ^ 2) * (b * b)) = 2 * a * b * ((1 + m ^ 2) * b) := by
            ac_rfl
          rw [this]
        have hexp2 : 2 * b * (a ^ 2 + (m * a) ^ 2 + 1) = 2 * a * b * ((1 + m ^ 2) * a) + 2 * b := by
          have : a ^ 2 + (m * a) ^ 2 = (1 + m ^ 2) * (a * a) := by
            rw [Nat.mul_pow, Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.one_mul]
          rw [Nat.mul_add, this, Nat.mul_one]
          have : 2 * b * ((1 + m ^ 2) * (a * a)) = 2 * a * b * ((1 + m ^ 2) * a) := by
            ac_rfl
          rw [this]
        rw [hexp1, hexp2]
        have hdiff_ab : b = a + (b - a) := by omega
        have hba : 1 ≤ b - a := by omega
        have hstep : 2 * a * b * ((1 + m ^ 2) * b) =
            2 * a * b * ((1 + m ^ 2) * a) + 2 * ((1 + m ^ 2) * a * b) * (b - a) := by
          calc 2 * a * b * ((1 + m ^ 2) * b)
              = 2 * a * b * ((1 + m ^ 2) * (a + (b - a))) := by rw [← hdiff_ab]
            _ = 2 * a * b * ((1 + m ^ 2) * a) + 2 * ((1 + m ^ 2) * a * b) * (b - a) := by
                rw [Nat.mul_add, Nat.mul_add]; congr 1; ac_rfl
        rw [hstep]
        have hgt : 2 * (b - a) < 2 * ((1 + m ^ 2) * a * b) * (b - a) := by
          have : 2 * 2 ≤ 2 * ((1 + m ^ 2) * a * b) := Nat.mul_le_mul_left 2 h1
          have : 4 * (b - a) ≤ 2 * ((1 + m ^ 2) * a * b) * (b - a) := Nat.mul_le_mul_right (b - a) this
          omega
        omega
      rcases Nat.lt_or_ge s₁ s₂ with hlt | hge
      · have := hfactor s₁ s₂ (by omega) (by omega) hlt; omega
      · rcases Nat.lt_or_ge s₂ s₁ with hgt | hle
        · have := hfactor s₂ s₁ (by omega) (by omega) hgt; omega
        · omega
    -- Now rewrite poly2Eval p (seq t) (m * seq t) as a univariate polynomial of degree < 2 * p.bound
    let c : ℕ → k := fun d =>
      fieldSum (d + 1) (fun j =>
        (if d - j < p.bound ∧ j < p.bound then p.coeff (d - j) j else 0) * (m : k) ^ j)
    have hvan_c : ∀ t, fieldSum (2 * p.bound) (fun d => c d * (seq t) ^ d) = 0 := by
      intro t
      have hpt : poly2Eval p (seq t) ((m : k) * seq t) = 0 := by
        have h := hvan m (t + 1) hm (by omega)
        have hmul : 2 * ((m : k) * ((t + 1 : ℕ) : k)) /
            (((t + 1 : ℕ) : k) ^ 2 + ((m : k) * ((t + 1 : ℕ) : k)) ^ 2 + 1) =
            (m : k) * seq t := by
          dsimp only [seq]
          rw [mul_div_assoc', mul_left_comm (2 : k) (m : k)]
        rw [hmul] at h
        exact h
      rw [← hpt]
      unfold poly2Eval
      -- Group (i, j) by d = i + j < 2 * p.bound
      calc fieldSum (2 * p.bound) (fun d => c d * (seq t) ^ d)
          = fieldSum (2 * p.bound) (fun d => fieldSum p.bound (fun i => fieldSum p.bound (fun j =>
              if i + j = d then p.coeff i j * ((seq t) ^ i * ((m : k) * seq t) ^ j) else 0))) := by
            apply fieldSum_congr; intro d hd
            dsimp only [c]
            rw [fieldSum_mul_right]
            symm
            rw [fieldSum_comm]
            calc fieldSum p.bound (fun j => fieldSum p.bound (fun i =>
                    if i + j = d then p.coeff i j * ((seq t) ^ i * ((m : k) * seq t) ^ j) else 0))
                = fieldSum p.bound (fun j =>
                    if j ≤ d ∧ d - j < p.bound then
                      p.coeff (d - j) j * (m : k) ^ j * (seq t) ^ d else 0) := by
                  apply fieldSum_congr; intro j hj
                  rcases Decidable.em (j ≤ d ∧ d - j < p.bound) with ⟨hjd, hlt⟩ | hnot
                  · rw [if_pos ⟨hjd, hlt⟩]
                    rw [fieldSum_eq_single p.bound (d - j) _ hlt]
                    · rw [if_pos (by omega), mul_pow, ← mul_assoc ((seq t) ^ (d - j)),
                        mul_comm ((seq t) ^ (d - j)) ((m : k) ^ j), mul_assoc ((m : k) ^ j),
                        ← pow_add, show d - j + j = d by omega, mul_assoc]
                    · intro i _ hine
                      rw [if_neg (by omega)]
                  · rw [if_neg hnot]
                    apply fieldSum_zero; intro i hi
                    rw [if_neg (by omega)]
              _ = fieldSum (d + 1) (fun j =>
                    (if d - j < p.bound ∧ j < p.bound then p.coeff (d - j) j else 0) *
                      (m : k) ^ j * (seq t) ^ d) := by
                  rcases Decidable.em (p.bound ≤ d + 1) with hle | hgt
                  · rw [← fieldSum_extend hle (fun j =>
                        (if d - j < p.bound ∧ j < p.bound then p.coeff (d - j) j else 0) *
                          (m : k) ^ j * (seq t) ^ d)]
                    · apply fieldSum_congr; intro j hj
                      rcases Decidable.em (d - j < p.bound) with hlt | hlt
                      · rw [if_pos ⟨by omega, hlt⟩, if_pos ⟨hlt, hj⟩]
                      · rw [if_neg (fun h => hlt h.2), if_neg (fun h => hlt h.1), zero_mul, zero_mul]
                    · intro j hj
                      rw [if_neg (by omega), zero_mul, zero_mul]
                  · rw [← fieldSum_extend (show d + 1 ≤ p.bound by omega)]
                    · apply fieldSum_congr; intro j hj
                      rcases Decidable.em (d - j < p.bound) with hlt | hlt
                      · rw [if_pos ⟨by omega, hlt⟩, if_pos ⟨hlt, by omega⟩]
                      · rw [if_neg (fun h => hlt h.2), if_neg (fun h => hlt h.1), zero_mul, zero_mul]
                    · intro j hj
                      rw [if_neg (by omega)]
        _ = fieldSum p.bound (fun i => fieldSum p.bound (fun j =>
              fieldSum (2 * p.bound) (fun d =>
                if i + j = d then p.coeff i j * ((seq t) ^ i * ((m : k) * seq t) ^ j) else 0))) := by
            rw [fieldSum_comm]
            apply fieldSum_congr; intro i _
            exact fieldSum_comm (2 * p.bound) p.bound _
        _ = fieldSum p.bound (fun i => fieldSum p.bound (fun j =>
              p.coeff i j * ((seq t) ^ i * ((m : k) * seq t) ^ j))) := by
            apply fieldSum_congr; intro i hi
            apply fieldSum_congr; intro j hj
            rw [fieldSum_eq_single (2 * p.bound) (i + j) _ (by omega)]
            · rw [if_pos rfl]
            · intro d _ hne
              rw [if_neg (fun h => hne h.symm)]
    exact poly1_vanish_of_inf_roots (2 * p.bound) c seq hseq_inj hvan_c
  -- Now for each fixed d < 2 * p.bound, the polynomial in m vanishes at m = t + 1 for all t : ℕ!
  have hseqM : ∀ t₁ t₂ : ℕ, ((t₁ + 1 : ℕ) : k) = ((t₂ + 1 : ℕ) : k) → t₁ = t₂ := by
    intro t₁ t₂ heq
    rcases Nat.lt_or_ge t₁ t₂ with hlt | hge
    · exfalso
      have hadd : (t₁ + 1) + (t₂ - t₁) = t₂ + 1 := by omega
      have := congrArg (fun n : ℕ => (n : k)) hadd
      rw [Nat.cast_add, heq] at this
      exact hchar (t₂ - t₁) (by omega) (add_left_cancel (this.trans (add_zero _).symm))
    · rcases Nat.lt_or_ge t₂ t₁ with hgt | hle
      · exfalso
        have hadd : (t₂ + 1) + (t₁ - t₂) = t₁ + 1 := by omega
        have := congrArg (fun n : ℕ => (n : k)) hadd
        rw [Nat.cast_add, ← heq] at this
        exact hchar (t₁ - t₂) (by omega) (add_left_cancel (this.trans (add_zero _).symm))
      · omega
  intro i j
  rcases Decidable.em (i < p.bound ∧ j < p.bound) with ⟨hi, hj⟩ | hnot
  · have hd : i + j < 2 * p.bound := by omega
    have hcoeff0 := poly1_vanish_of_inf_roots (i + j + 1)
      (fun r => if i + j - r < p.bound ∧ r < p.bound then p.coeff (i + j - r) r else 0)
      (fun t => ((t + 1 : ℕ) : k))
      hseqM
      (fun t => hhom (t + 1) (by omega) (i + j) hd)
      j (by omega)
    rw [Nat.add_sub_cancel, if_pos ⟨hi, hj⟩] at hcoeff0
    exact hcoeff0
  · apply p.zero_of_ge
    omega

private theorem part4b_dominant {k : Type} [Field k] (hchar : CharZeroK k)
    (a b : SphereRing k) (h : FracREq (stereo0 a) (stereo0 b)) :
    SphereEq a b := by
  have heval_eq : ∀ u v : k, u ^ 2 + v ^ 2 + 1 ≠ 0 →
      poly2Eval a.even (2 * u / (u ^ 2 + v ^ 2 + 1)) (2 * v / (u ^ 2 + v ^ 2 + 1)) +
        ((1 - u ^ 2 - v ^ 2) / (u ^ 2 + v ^ 2 + 1)) *
          poly2Eval a.odd (2 * u / (u ^ 2 + v ^ 2 + 1)) (2 * v / (u ^ 2 + v ^ 2 + 1)) =
      poly2Eval b.even (2 * u / (u ^ 2 + v ^ 2 + 1)) (2 * v / (u ^ 2 + v ^ 2 + 1)) +
        ((1 - u ^ 2 - v ^ 2) / (u ^ 2 + v ^ 2 + 1)) *
          poly2Eval b.odd (2 * u / (u ^ 2 + v ^ 2 + 1)) (2 * v / (u ^ 2 + v ^ 2 + 1)) := by
    intro u v hR
    rw [← poly2Eval_stereo0 a u v hR, ← poly2Eval_stereo0 b u v hR]
    rw [div_eq_div_iff (pow_ne_zero _ hR) (pow_ne_zero _ hR)]
    have hpe := poly2Eval_congr h u v
    rw [poly2Eval_mul, poly2Eval_mul, poly2Eval_pow, poly2Eval_pow, poly2Eval_polyR] at hpe
    exact hpe
  let pe := poly2Sub a.even b.even
  let po := poly2Sub a.odd b.odd
  have hdiff : ∀ u v : k, u ^ 2 + v ^ 2 + 1 ≠ 0 →
      poly2Eval pe (2 * u / (u ^ 2 + v ^ 2 + 1)) (2 * v / (u ^ 2 + v ^ 2 + 1)) +
        ((1 - u ^ 2 - v ^ 2) / (u ^ 2 + v ^ 2 + 1)) *
          poly2Eval po (2 * u / (u ^ 2 + v ^ 2 + 1)) (2 * v / (u ^ 2 + v ^ 2 + 1)) = 0 := by
    intro u v hR
    dsimp only [pe, po]
    rw [poly2Eval_sub, poly2Eval_sub, mul_sub]
    have h0 := heval_eq u v hR
    have : poly2Eval a.even (2 * u / (u ^ 2 + v ^ 2 + 1)) (2 * v / (u ^ 2 + v ^ 2 + 1)) -
        poly2Eval b.even (2 * u / (u ^ 2 + v ^ 2 + 1)) (2 * v / (u ^ 2 + v ^ 2 + 1)) +
        ((1 - u ^ 2 - v ^ 2) / (u ^ 2 + v ^ 2 + 1) *
          poly2Eval a.odd (2 * u / (u ^ 2 + v ^ 2 + 1)) (2 * v / (u ^ 2 + v ^ 2 + 1)) -
        (1 - u ^ 2 - v ^ 2) / (u ^ 2 + v ^ 2 + 1) *
          poly2Eval b.odd (2 * u / (u ^ 2 + v ^ 2 + 1)) (2 * v / (u ^ 2 + v ^ 2 + 1))) =
      (poly2Eval a.even (2 * u / (u ^ 2 + v ^ 2 + 1)) (2 * v / (u ^ 2 + v ^ 2 + 1)) +
        (1 - u ^ 2 - v ^ 2) / (u ^ 2 + v ^ 2 + 1) *
          poly2Eval a.odd (2 * u / (u ^ 2 + v ^ 2 + 1)) (2 * v / (u ^ 2 + v ^ 2 + 1))) -
      (poly2Eval b.even (2 * u / (u ^ 2 + v ^ 2 + 1)) (2 * v / (u ^ 2 + v ^ 2 + 1)) +
        (1 - u ^ 2 - v ^ 2) / (u ^ 2 + v ^ 2 + 1) *
          poly2Eval b.odd (2 * u / (u ^ 2 + v ^ 2 + 1)) (2 * v / (u ^ 2 + v ^ 2 + 1))) := by
      simp only [sub_eq_add_neg, neg_add, add_assoc]
      rw [add_left_comm (-poly2Eval b.even _ _)]
    rw [this, h0, sub_self]
  -- Evaluate at (u, v) and its inversion (u/(u²+v²), v/(u²+v²)) for u = s, v = m*s (m, s ≥ 1)
  have hboth : ∀ m s : ℕ, 1 ≤ m → 1 ≤ s →
      poly2Eval pe
        (2 * (s : k) / ((s : k) ^ 2 + ((m : k) * (s : k)) ^ 2 + 1))
        (2 * ((m : k) * (s : k)) / ((s : k) ^ 2 + ((m : k) * (s : k)) ^ 2 + 1)) = 0 ∧
      poly2Eval po
        (2 * (s : k) / ((s : k) ^ 2 + ((m : k) * (s : k)) ^ 2 + 1))
        (2 * ((m : k) * (s : k)) / ((s : k) ^ 2 + ((m : k) * (s : k)) ^ 2 + 1)) = 0 := by
    intro m s hm hs
    let u : k := (s : k)
    let v : k := (m : k) * (s : k)
    let S : k := u ^ 2 + v ^ 2
    let R : k := S + 1
    have hS_ne : S ≠ 0 := by
      have hcast : S = ((s ^ 2 + (m * s) ^ 2 : ℕ) : k) := by
        simp [S, u, v, Nat.cast_add, natCast_mul, natCast_pow]
      rw [hcast]
      have : 1 ≤ s ^ 2 := Nat.one_le_pow 2 s (by omega)
      exact hchar _ (by omega)
    have hR_ne : R ≠ 0 := by
      have hcast : R = ((s ^ 2 + (m * s) ^ 2 + 1 : ℕ) : k) := by
        simp [R, S, u, v, Nat.cast_add, natCast_mul, natCast_pow, Nat.cast_one]
      rw [hcast]
      exact hchar _ (by omega)
    have h1 := hdiff u v hR_ne
    -- Inversion point (u', v') = (u/S, v/S)
    let u' : k := u / S
    let v' : k := v / S
    have hR'_eq : u' ^ 2 + v' ^ 2 + 1 = R / S := by
      dsimp only [u', v', R, S]
      rw [div_pow, div_pow, ← add_div, pow_two (u ^ 2 + v ^ 2),
        div_mul_cancel_left₀ hS_ne, add_div, div_self hS_ne, one_div, add_comm]
    have hR'_ne : u' ^ 2 + v' ^ 2 + 1 ≠ 0 := by
      rw [hR'_eq]
      exact div_ne_zero hR_ne hS_ne
    have h2 := hdiff u' v' hR'_ne
    have hx' : 2 * u' / (u' ^ 2 + v' ^ 2 + 1) = 2 * u / R := by
      rw [hR'_eq]
      dsimp only [u']
      rw [mul_div_assoc', div_div_div_cancel_right₀ hS_ne]
    have hy' : 2 * v' / (u' ^ 2 + v' ^ 2 + 1) = 2 * v / R := by
      rw [hR'_eq]
      dsimp only [v']
      rw [mul_div_assoc', div_div_div_cancel_right₀ hS_ne]
    have hz' : (1 - u' ^ 2 - v' ^ 2) / (u' ^ 2 + v' ^ 2 + 1) = -((1 - u ^ 2 - v ^ 2) / R) := by
      rw [hR'_eq]
      have hnum : 1 - u' ^ 2 - v' ^ 2 = (S - 1) / S := by
        dsimp only [u', v', S]
        rw [div_pow, div_pow, sub_sub, ← add_div, pow_two (u ^ 2 + v ^ 2),
          div_mul_cancel_left₀ hS_ne, sub_div, div_self hS_ne, one_div]
      rw [hnum, div_div_div_cancel_right₀ hS_ne, ← neg_div]
      congr 1
      dsimp only [S]
      rw [sub_sub, neg_sub]
    rw [hx', hy', hz', neg_mul] at h2
    have h2ne : (2 : k) ≠ 0 := hchar 2 (by omega)
    have hpe0 : poly2Eval pe (2 * u / R) (2 * v / R) = 0 := by
      have hsum := congrArg₂ (· + ·) h1 h2
      rw [add_zero] at hsum
      have hsimp : ∀ A B : k, (A + B) + (A + -B) = (2 : k) * A := by
        intro A B
        have htwo : (2 : k) = 1 + 1 := by rw [← Nat.cast_one, ← Nat.cast_add]; rfl
        rw [htwo, add_mul, one_mul, add_assoc, add_left_comm B A, ← add_assoc A,
          add_neg_cancel, add_zero]
      rw [hsimp] at hsum
      exact (mul_eq_zero.mp hsum).resolve_left h2ne
    have hpo0 : poly2Eval po (2 * u / R) (2 * v / R) = 0 := by
      rw [hpe0, zero_add] at h1
      have hz_ne : (1 - u ^ 2 - v ^ 2) / R ≠ 0 := by
        apply div_ne_zero _ hR_ne
        intro h0
        have hSeq1 : S = 1 := by
          dsimp only [S]
          rw [sub_sub] at h0
          exact (sub_eq_zero.mp h0).symm
        have hcast : ((s ^ 2 + (m * s) ^ 2 : ℕ) : k) = ((1 : ℕ) : k) := by
          simpa [S, u, v, Nat.cast_add, natCast_mul, natCast_pow, Nat.cast_one] using hSeq1
        have hge2 : 2 ≤ s ^ 2 + (m * s) ^ 2 := by
          have : 1 ≤ s ^ 2 := Nat.one_le_pow 2 s (by omega)
          have : 1 ≤ (m * s) ^ 2 := Nat.one_le_pow 2 (m * s) (by
            have : 1 * 1 ≤ m * s := Nat.mul_le_mul hm hs; omega)
          omega
        have hadd : 1 + (s ^ 2 + (m * s) ^ 2 - 1) = s ^ 2 + (m * s) ^ 2 := by omega
        have := congrArg (fun n : ℕ => (n : k)) hadd
        rw [Nat.cast_add, hcast] at this
        exact hchar _ (by omega) (add_left_cancel (this.trans (add_zero _).symm))
      exact (mul_eq_zero.mp h1).resolve_left hz_ne
    exact ⟨hpe0, hpo0⟩
  have hpe_zero := poly2_vanish_of_stereo_vanish hchar pe fun m s hm hs => (hboth m s hm hs).1
  have hpo_zero := poly2_vanish_of_stereo_vanish hchar po fun m s hm hs => (hboth m s hm hs).2
  constructor
  · intro i j
    have h0 := hpe_zero i j
    change a.even.coeff i j + -b.even.coeff i j = 0 at h0
    rw [← sub_eq_add_neg] at h0
    exact sub_eq_zero.mp h0
  · intro i j
    have h0 := hpo_zero i j
    change a.odd.coeff i j + -b.odd.coeff i j = 0 at h0
    rw [← sub_eq_add_neg] at h0
    exact sub_eq_zero.mp h0

/-! ## Section 5: Part 4(c) — Non-Exactness of `ω` on `S²_aff` & Exactness of `φ*(ω)` on `X` -/

/-- Double factorial `(2n - 1)!!` with `oddFact 0 = 1`, `oddFact (n + 1) = (2n + 1) * oddFact n`. -/
private def oddFact : ℕ → ℕ
  | 0 => 1
  | n + 1 => (2 * n + 1) * oddFact n

private theorem oddFact_pos (n : ℕ) : 0 < oddFact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (by omega) ih

/-- Normalized algebraic sphere integral `μ(x^a y^b) = (1/4π) ∫_{S²} x^a y^b dS ∈ k`. -/
private def sphereIntMonom (k : Type) [Field k] (a b : ℕ) : k :=
  if a % 2 = 0 ∧ b % 2 = 0 then
    ((oddFact (a / 2) * oddFact (b / 2) : ℕ) : k) / ((oddFact ((a + b) / 2 + 1) : ℕ) : k)
  else 0

/-- Algebraic sphere integral `μ : Poly2 k → k`. -/
private def sphereIntPoly2 {k : Type} [Field k] (p : Poly2 k) : k :=
  fieldSum p.bound fun i => fieldSum p.bound fun j => p.coeff i j * sphereIntMonom k i j

private theorem sphereIntPoly2_extend {k : Type} [Field k] (p : Poly2 k) {N : ℕ} (hN : p.bound ≤ N) :
    sphereIntPoly2 p = fieldSum N fun i => fieldSum N fun j => p.coeff i j * sphereIntMonom k i j := by
  unfold sphereIntPoly2
  rw [fieldSum_extend hN]
  · apply fieldSum_congr; intro i _
    rw [fieldSum_extend hN]
    intro j hj
    rw [p.zero_of_ge i j (Or.inr (by omega)), zero_mul]
  · intro i hi
    apply fieldSum_zero; intro j _
    rw [p.zero_of_ge i j (Or.inl (by omega)), zero_mul]

private theorem sphereIntPoly2_congr {k : Type} [Field k] {p q : Poly2 k} (h : Poly2Eq p q) :
    sphereIntPoly2 p = sphereIntPoly2 q := by
  rw [sphereIntPoly2_extend p (Nat.le_max_left p.bound q.bound),
    sphereIntPoly2_extend q (Nat.le_max_right p.bound q.bound)]
  apply fieldSum_congr; intro i _
  apply fieldSum_congr; intro j _
  rw [h i j]

private theorem sphereIntPoly2_add {k : Type} [Field k] (p q : Poly2 k) :
    sphereIntPoly2 (poly2Add p q) = sphereIntPoly2 p + sphereIntPoly2 q := by
  rw [sphereIntPoly2_extend p (Nat.le_max_left p.bound q.bound),
    sphereIntPoly2_extend q (Nat.le_max_right p.bound q.bound)]
  unfold sphereIntPoly2 poly2Add
  simp only [add_mul, fieldSum_add]

private theorem sphereIntPoly2_sub {k : Type} [Field k] (p q : Poly2 k) :
    sphereIntPoly2 (poly2Sub p q) = sphereIntPoly2 p - sphereIntPoly2 q := by
  rw [sphereIntPoly2_extend p (Nat.le_max_left p.bound q.bound),
    sphereIntPoly2_extend q (Nat.le_max_right p.bound q.bound)]
  unfold sphereIntPoly2 poly2Sub poly2Add poly2Neg
  simp only [← sub_eq_add_neg, sub_mul, fieldSum_sub]

/-- First integration-by-parts identity on `S²`: `μ(x ∂_y p - y ∂_x p) = 0`. -/
private theorem sphereInt_rot {k : Type} [Field k] (p : Poly2 k) :
    sphereIntPoly2 (poly2Sub (poly2Mul (poly2Monom k 1 0) (poly2Dy p))
                             (poly2Mul (poly2Monom k 0 1) (poly2Dx p))) = 0 := by
  rw [sphereIntPoly2_sub]
  apply sub_eq_zero.mpr
  let N := p.bound + 2
  rw [sphereIntPoly2_extend _ (show (poly2Mul (poly2Monom k 1 0) (poly2Dy p)).bound ≤ N by
        change max 1 0 + 1 + p.bound ≤ p.bound + 2; omega),
      sphereIntPoly2_extend _ (show (poly2Mul (poly2Monom k 0 1) (poly2Dx p)).bound ≤ N by
        change max 0 1 + 1 + p.bound ≤ p.bound + 2; omega)]
  have hL : fieldSum N (fun i => fieldSum N (fun j =>
      (poly2Mul (poly2Monom k 1 0) (poly2Dy p)).coeff i j * sphereIntMonom k i j)) =
    fieldSum p.bound (fun a => fieldSum p.bound (fun b =>
      p.coeff a b * ((b : k) * sphereIntMonom k (a + 1) (b - 1)))) := by
    calc fieldSum N (fun i => fieldSum N (fun j =>
            (poly2Mul (poly2Monom k 1 0) (poly2Dy p)).coeff i j * sphereIntMonom k i j))
        = fieldSum (p.bound + 1) (fun a => fieldSum N (fun j =>
            ((j + 1 : ℕ) : k) * p.coeff a (j + 1) * sphereIntMonom k (a + 1) j)) := by
          rw [fieldSum_succ_shift]
          have h0 : fieldSum N (fun j => (poly2Mul (poly2Monom k 1 0) (poly2Dy p)).coeff 0 j *
              sphereIntMonom k 0 j) = 0 :=
            fieldSum_zero N _ fun j _ => by
              rw [poly2Mul_monom_left 1 0 _ 0 j, if_neg (by omega), zero_mul]
          rw [h0, zero_add]
          apply fieldSum_congr; intro a _
          apply fieldSum_congr; intro j _
          rw [poly2Mul_monom_left 1 0 _ (a + 1) j, if_pos ⟨by omega, Nat.zero_le j⟩,
            Nat.add_sub_cancel, Nat.sub_zero]
          rfl
      _ = fieldSum p.bound (fun a => fieldSum p.bound (fun b =>
            p.coeff a b * ((b : k) * sphereIntMonom k (a + 1) (b - 1)))) := by
          rw [← fieldSum_extend (Nat.le_succ p.bound)]
          · apply fieldSum_congr; intro a ha
            cases hpb : p.bound with
            | zero => omega
            | succ m =>
              conv_rhs => rw [fieldSum_succ_shift]
              simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
              rw [← fieldSum_extend (show m ≤ N by omega)]
              · apply fieldSum_congr; intro j hj
                rw [Nat.add_sub_cancel, mul_comm (((j + 1 : ℕ) : k)) (p.coeff a (j + 1)), mul_assoc]
              · intro j hj
                rw [p.zero_of_ge a (j + 1) (Or.inr (by omega)), mul_zero, zero_mul]
          · intro a ha
            apply fieldSum_zero; intro j _
            rw [p.zero_of_ge a (j + 1) (Or.inl ha), mul_zero, zero_mul]
  have hR : fieldSum N (fun i => fieldSum N (fun j =>
      (poly2Mul (poly2Monom k 0 1) (poly2Dx p)).coeff i j * sphereIntMonom k i j)) =
    fieldSum p.bound (fun a => fieldSum p.bound (fun b =>
      p.coeff a b * ((a : k) * sphereIntMonom k (a - 1) (b + 1)))) := by
    calc fieldSum N (fun i => fieldSum N (fun j =>
            (poly2Mul (poly2Monom k 0 1) (poly2Dx p)).coeff i j * sphereIntMonom k i j))
        = fieldSum N (fun i => fieldSum (p.bound + 1) (fun b =>
            ((i + 1 : ℕ) : k) * p.coeff (i + 1) b * sphereIntMonom k i (b + 1))) := by
          apply fieldSum_congr; intro i _
          rw [fieldSum_succ_shift]
          have h0 : (poly2Mul (poly2Monom k 0 1) (poly2Dx p)).coeff i 0 * sphereIntMonom k i 0 = 0 := by
            rw [poly2Mul_monom_left 0 1 _ i 0, if_neg (by omega), zero_mul]
          rw [h0, zero_add]
          apply fieldSum_congr; intro b _
          rw [poly2Mul_monom_left 0 1 _ i (b + 1), if_pos ⟨Nat.zero_le i, by omega⟩,
            Nat.sub_zero, Nat.add_sub_cancel]
          rfl
      _ = fieldSum p.bound (fun a => fieldSum p.bound (fun b =>
            p.coeff a b * ((a : k) * sphereIntMonom k (a - 1) (b + 1)))) := by
          cases hpb : p.bound with
          | zero =>
            apply fieldSum_zero; intro i _
            apply fieldSum_zero; intro b _
            rw [p.zero_of_ge (i + 1) b (Or.inl (by omega)), mul_zero, zero_mul]
          | succ m =>
            conv_rhs => rw [fieldSum_succ_shift]
            have hz0' : fieldSum (m + 1) (fun b => p.coeff 0 b * (((0 : ℕ) : k) * sphereIntMonom k (0 - 1) (b + 1))) = 0 :=
              fieldSum_zero _ _ fun b _ => by rw [Nat.cast_zero, zero_mul, mul_zero]
            rw [hz0', zero_add]
            rw [← fieldSum_extend (show m ≤ N by omega)]
            · apply fieldSum_congr; intro i hi
              rw [← fieldSum_extend (show m + 1 ≤ m + 1 + 1 by omega)]
              · apply fieldSum_congr; intro b hb
                rw [Nat.add_sub_cancel, mul_comm (((i + 1 : ℕ) : k)) (p.coeff (i + 1) b), mul_assoc]
              · intro b hb
                rw [p.zero_of_ge (i + 1) b (Or.inr (by omega)), mul_zero, zero_mul]
            · intro i hi
              apply fieldSum_zero; intro b _
              rw [p.zero_of_ge (i + 1) b (Or.inl (by omega)), mul_zero, zero_mul]
  rw [hL, hR]
  apply fieldSum_congr; intro a _
  apply fieldSum_congr; intro b _
  congr 1
  -- Check (b : k) * sphereIntMonom k (a + 1) (b - 1) = (a : k) * sphereIntMonom k (a - 1) (b + 1)
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · unfold sphereIntMonom
    rw [if_neg (by omega), Nat.cast_zero, mul_zero, zero_mul]
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · unfold sphereIntMonom
      rw [Nat.cast_zero, zero_mul, if_neg (by omega), mul_zero]
    · unfold sphereIntMonom
      rcases Decidable.em (a % 2 = 1 ∧ b % 2 = 1) with ⟨ha1, hb1⟩ | hnot
      · rw [if_pos (by omega), if_pos (by omega)]
        have ha2 : (a + 1) / 2 = (a - 1) / 2 + 1 := by omega
        have hb2 : (b + 1) / 2 = (b - 1) / 2 + 1 := by omega
        have hsum : (a + 1 + (b - 1)) / 2 + 1 = (a - 1 + (b + 1)) / 2 + 1 := by omega
        have h2a : 2 * ((a - 1) / 2) + 1 = a := by omega
        have h2b : 2 * ((b - 1) / 2) + 1 = b := by omega
        rw [ha2, hb2, hsum, mul_div_assoc', mul_div_assoc']
        congr 1
        simp only [oddFact, h2a, h2b, natCast_mul]
        ac_rfl
      · rw [if_neg (by omega), if_neg (by omega), mul_zero, mul_zero]

/-- Second integration-by-parts identity on `S²`: `μ(y * p - (1 - x² - y²) * ∂_y p) = 0`. -/
private theorem sphereInt_ibp_y {k : Type} [Field k] (hchar : CharZeroK k) (p : Poly2 k) :
    sphereIntPoly2 (poly2Sub (poly2Mul (poly2Monom k 0 1) p)
                             (poly2Mul (sphereZ2 k) (poly2Dy p))) = 0 := by
  rw [sphereIntPoly2_sub]
  apply sub_eq_zero.mpr
  let N := p.bound + 3
  rw [sphereIntPoly2_extend _ (show (poly2Mul (poly2Monom k 0 1) p).bound ≤ N by
        change max 0 1 + 1 + p.bound ≤ p.bound + 3; omega),
      sphereIntPoly2_extend _ (show (poly2Mul (sphereZ2 k) (poly2Dy p)).bound ≤ N by
        change max (max 1 (max 2 0 + 1)) (max 0 2 + 1) + p.bound ≤ p.bound + 3; omega)]
  -- Express both sides as ∑_{a < p.bound} ∑_{b < p.bound} p.coeff a b * (...)
  have hL : fieldSum N (fun i => fieldSum N (fun j =>
      (poly2Mul (poly2Monom k 0 1) p).coeff i j * sphereIntMonom k i j)) =
    fieldSum p.bound (fun a => fieldSum p.bound (fun b =>
      p.coeff a b * sphereIntMonom k a (b + 1))) := by
    rw [← fieldSum_extend (show p.bound ≤ N by omega)]
    · apply fieldSum_congr; intro a ha
      rw [fieldSum_succ_shift]
      have h0 : (poly2Mul (poly2Monom k 0 1) p).coeff a 0 * sphereIntMonom k a 0 = 0 := by
        rw [poly2Mul_monom_left 0 1 p a 0, if_neg (by omega), zero_mul]
      rw [h0, zero_add]
      rw [← fieldSum_extend (show p.bound ≤ p.bound + 2 by omega)]
      · apply fieldSum_congr; intro b hb
        rw [poly2Mul_monom_left 0 1 p a (b + 1), if_pos ⟨Nat.zero_le a, by omega⟩,
          Nat.sub_zero, Nat.add_sub_cancel]
      · intro b hb
        rw [poly2Mul_monom_left 0 1 p a (b + 1), if_pos ⟨Nat.zero_le a, by omega⟩,
          Nat.sub_zero, Nat.add_sub_cancel, p.zero_of_ge a b (Or.inr hb), zero_mul]
    · intro a ha
      apply fieldSum_zero; intro j _
      rw [poly2Mul_monom_left 0 1 p a j]
      split
      · rw [Nat.sub_zero, p.zero_of_ge a (j - 1) (Or.inl ha), zero_mul]
      · rw [zero_mul]
  have hR : fieldSum N (fun i => fieldSum N (fun j =>
      (poly2Mul (sphereZ2 k) (poly2Dy p)).coeff i j * sphereIntMonom k i j)) =
    fieldSum p.bound (fun a => fieldSum p.bound (fun b =>
      p.coeff a b * ((b : k) * (sphereIntMonom k a (b - 1) -
        sphereIntMonom k (a + 2) (b - 1) - sphereIntMonom k a (b + 1))))) := by
    have hsplit : ∀ i j, (poly2Mul (sphereZ2 k) (poly2Dy p)).coeff i j * sphereIntMonom k i j =
        (poly2Dy p).coeff i j * sphereIntMonom k i j -
        (if 2 ≤ i then (poly2Dy p).coeff (i - 2) j else 0) * sphereIntMonom k i j -
        (if 2 ≤ j then (poly2Dy p).coeff i (j - 2) else 0) * sphereIntMonom k i j := by
      intro i j
      rw [poly2Mul_z2_coeff, sub_mul, sub_mul]
    rw [fieldSum_congr fun i _ => fieldSum_congr fun j _ => hsplit i j]
    simp only [fieldSum_sub]
    -- Compute each of the 3 double sums in terms of (a, b) < p.bound
    have hS1 : fieldSum N (fun i => fieldSum N (fun j => (poly2Dy p).coeff i j * sphereIntMonom k i j)) =
        fieldSum p.bound (fun a => fieldSum p.bound (fun b =>
          p.coeff a b * ((b : k) * sphereIntMonom k a (b - 1)))) := by
      rw [← fieldSum_extend (show p.bound ≤ N by omega)]
      · apply fieldSum_congr; intro a ha
        cases hpb : p.bound with
        | zero => omega
        | succ m =>
          conv_rhs => rw [fieldSum_succ_shift]
          simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
          rw [← fieldSum_extend (show m ≤ N by omega)]
          · apply fieldSum_congr; intro b hb
            rw [Nat.add_sub_cancel]; change ((b + 1 : ℕ) : k) * p.coeff a (b + 1) * _ = _
            rw [mul_comm (((b + 1 : ℕ) : k)) (p.coeff a (b + 1)), mul_assoc]
          · intro b hb
            change ((b + 1 : ℕ) : k) * p.coeff a (b + 1) * _ = 0
            rw [p.zero_of_ge a (b + 1) (Or.inr (by omega)), mul_zero, zero_mul]
      · intro a ha
        apply fieldSum_zero; intro j _
        change ((j + 1 : ℕ) : k) * p.coeff a (j + 1) * _ = 0
        rw [p.zero_of_ge a (j + 1) (Or.inl ha), mul_zero, zero_mul]
    have hS2 : fieldSum N (fun i => fieldSum N (fun j =>
          (if 2 ≤ i then (poly2Dy p).coeff (i - 2) j else 0) * sphereIntMonom k i j)) =
        fieldSum p.bound (fun a => fieldSum p.bound (fun b =>
          p.coeff a b * ((b : k) * sphereIntMonom k (a + 2) (b - 1)))) := by
      rw [fieldSum_succ_shift]
      have hz0 : fieldSum N (fun j => (if 2 ≤ 0 then (poly2Dy p).coeff (0 - 2) j else 0) * sphereIntMonom k 0 j) = 0 :=
        fieldSum_zero N _ fun j _ => by rw [if_neg (by omega), zero_mul]
      rw [hz0, zero_add, fieldSum_succ_shift]
      have hz1 : fieldSum N (fun j => (if 2 ≤ 1 then (poly2Dy p).coeff (1 - 2) j else 0) * sphereIntMonom k 1 j) = 0 :=
        fieldSum_zero N _ fun j _ => by rw [if_neg (by omega), zero_mul]
      rw [hz1, zero_add]
      rw [← fieldSum_extend (show p.bound ≤ p.bound + 1 by omega)]
      · apply fieldSum_congr; intro a ha
        cases hpb : p.bound with
        | zero => omega
        | succ m =>
          conv_rhs => rw [fieldSum_succ_shift]
          simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
          rw [← fieldSum_extend (show m ≤ N by omega)]
          · apply fieldSum_congr; intro b hb
            rw [if_pos (by omega), show a + 1 + 1 - 2 = a by omega, Nat.add_sub_cancel]
            change ((b + 1 : ℕ) : k) * p.coeff a (b + 1) * sphereIntMonom k (a + 2) b = _
            rw [mul_comm (((b + 1 : ℕ) : k)) (p.coeff a (b + 1)), mul_assoc]
          · intro b hb
            rw [if_pos (by omega), show a + 1 + 1 - 2 = a by omega]
            change ((b + 1 : ℕ) : k) * p.coeff a (b + 1) * _ = 0
            rw [p.zero_of_ge a (b + 1) (Or.inr (by omega)), mul_zero, zero_mul]
      · intro a ha
        apply fieldSum_zero; intro j _
        rw [if_pos (by omega), show a + 1 + 1 - 2 = a by omega]
        change ((j + 1 : ℕ) : k) * p.coeff a (j + 1) * _ = 0
        rw [p.zero_of_ge a (j + 1) (Or.inl ha), mul_zero, zero_mul]
    have hS3 : fieldSum N (fun i => fieldSum N (fun j =>
          (if 2 ≤ j then (poly2Dy p).coeff i (j - 2) else 0) * sphereIntMonom k i j)) =
        fieldSum p.bound (fun a => fieldSum p.bound (fun b =>
          p.coeff a b * ((b : k) * sphereIntMonom k a (b + 1)))) := by
      rw [← fieldSum_extend (show p.bound ≤ N by omega)]
      · apply fieldSum_congr; intro a ha
        rw [fieldSum_succ_shift, fieldSum_succ_shift]
        rw [if_neg (by omega), if_neg (by omega), zero_mul, zero_mul, zero_add, zero_add]
        cases hpb : p.bound with
        | zero => omega
        | succ m =>
          conv_rhs => rw [fieldSum_succ_shift]
          simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
          rw [← fieldSum_extend (show m ≤ m + 1 + 1 by omega)]
          · apply fieldSum_congr; intro b hb
            rw [if_pos (by omega), show b + 1 + 1 - 2 = b by omega]
            change ((b + 1 : ℕ) : k) * p.coeff a (b + 1) * sphereIntMonom k a (b + 2) = _
            rw [mul_comm (((b + 1 : ℕ) : k)) (p.coeff a (b + 1)), mul_assoc]
          · intro b hb
            rw [if_pos (by omega), show b + 1 + 1 - 2 = b by omega]
            change ((b + 1 : ℕ) : k) * p.coeff a (b + 1) * _ = 0
            rw [p.zero_of_ge a (b + 1) (Or.inr (by omega)), mul_zero, zero_mul]
      · intro a ha
        apply fieldSum_zero; intro j _
        split
        · change ((j - 2 + 1 : ℕ) : k) * p.coeff a (j - 2 + 1) * _ = 0
          rw [p.zero_of_ge a (j - 2 + 1) (Or.inl ha), mul_zero, zero_mul]
        · rw [zero_mul]
    rw [hS1, hS2, hS3, ← fieldSum_sub, ← fieldSum_sub]
    apply fieldSum_congr; intro a _
    rw [← fieldSum_sub, ← fieldSum_sub]
    apply fieldSum_congr; intro b _
    rw [mul_sub, mul_sub, mul_sub, mul_sub]
  rw [hL, hR]
  apply fieldSum_congr; intro a _
  apply fieldSum_congr; intro b _
  congr 1
  -- Check sphereIntMonom k a (b + 1) = (b : k) * (μ(a, b-1) - μ(a+2, b-1) - μ(a, b+1))
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · unfold sphereIntMonom
    rw [if_neg (by omega), Nat.cast_zero, zero_mul]
  · unfold sphereIntMonom
    rcases Decidable.em (a % 2 = 0 ∧ b % 2 = 1) with ⟨ha0, hb1⟩ | hnot
    · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
      let i := a / 2
      let j := (b - 1) / 2
      have ha_eq : a = 2 * i := by omega
      have hb_eq : b = 2 * j + 1 := by omega
      have h1 : (b + 1) / 2 = j + 1 := by omega
      have h2 : (a + 2) / 2 = i + 1 := by omega
      have h3 : (a + (b + 1)) / 2 + 1 = i + j + 2 := by omega
      have h4 : (a + (b - 1)) / 2 + 1 = i + j + 1 := by omega
      have h5 : (a + 2 + (b - 1)) / 2 + 1 = i + j + 2 := by omega
      rw [h1, h2, h3, h4, h5]
      have hden_ne : ((oddFact (i + j + 2) : ℕ) : k) ≠ 0 := hchar _ (Nat.ne_of_gt (oddFact_pos _))
      have hden1_ne : ((oddFact (i + j + 1) : ℕ) : k) ≠ 0 := hchar _ (Nat.ne_of_gt (oddFact_pos _))
      -- Multiply both sides by oddFact (i + j + 2)
      apply (div_left_inj' hden_ne).mp
      -- Actually simplify directly using oddFact (i + j + 2) = (2*(i+j+1) + 1) * oddFact (i + j + 1)
      have hof_den : ((oddFact (i + j + 2) : ℕ) : k) =
          ((2 * (i + j + 1) + 1 : ℕ) : k) * ((oddFact (i + j + 1) : ℕ) : k) := by
        change ((oddFact ((i + j + 1) + 1) : ℕ) : k) = _
        rw [oddFact, natCast_mul]
      have hof_i : ((oddFact (i + 1) : ℕ) : k) = ((2 * i + 1 : ℕ) : k) * ((oddFact i : ℕ) : k) := by
        rw [oddFact, natCast_mul]
      have hof_j : ((oddFact (j + 1) : ℕ) : k) = ((2 * j + 1 : ℕ) : k) * ((oddFact j : ℕ) : k) := by
        rw [oddFact, natCast_mul]
      have hrewrite : ((oddFact i * oddFact j : ℕ) : k) / ((oddFact (i + j + 1) : ℕ) : k) =
          (((2 * (i + j + 1) + 1 : ℕ) : k) * ((oddFact i * oddFact j : ℕ) : k)) /
            ((oddFact (i + j + 2) : ℕ) : k) := by
        rw [hof_den, mul_div_mul_left _ _ (hchar _ (by omega))]
      have hjb : (2 * j + 1 - 1) / 2 = j := by omega
      rw [hrewrite, ← sub_div, ← sub_div, mul_div_assoc', hb_eq, hjb]
      congr 1
      congr 1
      simp only [natCast_mul, hof_i, hof_j]
      have harith : (((2 * (i + j + 1) + 1 : ℕ) : k) - ((2 * i + 1 : ℕ) : k) - ((2 * j + 1 : ℕ) : k)) = 1 := by
        have hnat : (2 * i + 1) + (2 * j + 1) + 1 = 2 * (i + j + 1) + 1 := by omega
        have := congrArg (fun n : ℕ => (n : k)) hnat
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at this
        rw [← this]
        simp only [sub_eq_add_neg, add_assoc]
        rw [add_left_comm (1 : k), ← add_assoc ((2 * j + 1 : ℕ) : k),
          add_comm ((2 * j + 1 : ℕ) : k), add_assoc (-((2 * i + 1 : ℕ) : k)),
          ← add_assoc ((2 * i + 1 : ℕ) : k), add_neg_cancel, zero_add,
          add_comm (1 : k), ← add_assoc ((2 * j + 1 : ℕ) : k), add_neg_cancel, zero_add]
      calc ((oddFact i : ℕ) : k) * (((2 * j + 1 : ℕ) : k) * ((oddFact j : ℕ) : k))
          = ((2 * j + 1 : ℕ) : k) * (1 * (((oddFact i : ℕ) : k) * ((oddFact j : ℕ) : k))) := by
            rw [one_mul]; ac_rfl
        _ = ((2 * j + 1 : ℕ) : k) *
              ((((2 * (i + j + 1) + 1 : ℕ) : k) - ((2 * i + 1 : ℕ) : k) - ((2 * j + 1 : ℕ) : k)) *
                (((oddFact i : ℕ) : k) * ((oddFact j : ℕ) : k))) := by rw [harith]
        _ = ((2 * j + 1 : ℕ) : k) *
              (((2 * (i + j + 1) + 1 : ℕ) : k) * (((oddFact i : ℕ) : k) * ((oddFact j : ℕ) : k)) -
               ((2 * i + 1 : ℕ) : k) * ((oddFact i : ℕ) : k) * ((oddFact j : ℕ) : k) -
               ((oddFact i : ℕ) : k) * (((2 * j + 1 : ℕ) : k) * ((oddFact j : ℕ) : k))) := by
            congr 1
            rw [sub_mul, sub_mul, mul_assoc ((2 * i + 1 : ℕ) : k),
              mul_left_comm ((2 * j + 1 : ℕ) : k) ((oddFact i : ℕ) : k)]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp only [sub_zero, mul_zero]

/-- Third integration-by-parts identity on `S²` (by `x ↔ y` symmetry): `μ(x * p - (1 - x² - y²) * ∂_x p) = 0`. -/
private theorem sphereInt_ibp_x {k : Type} [Field k] (hchar : CharZeroK k) (p : Poly2 k) :
    sphereIntPoly2 (poly2Sub (poly2Mul (poly2Monom k 1 0) p)
                             (poly2Mul (sphereZ2 k) (poly2Dx p))) = 0 := by
  let swap : Poly2 k → Poly2 k := fun q =>
    { coeff := fun i j => q.coeff j i
      bound := q.bound
      zero_of_ge := fun i j hij => q.zero_of_ge j i (Or.symm hij) }
  have hswap_int : ∀ q : Poly2 k, sphereIntPoly2 (swap q) = sphereIntPoly2 q := by
    intro q
    unfold sphereIntPoly2 swap
    dsimp only
    rw [fieldSum_comm]
    apply fieldSum_congr; intro i _
    apply fieldSum_congr; intro j _
    congr 1
    unfold sphereIntMonom
    have hcomm : j + i = i + j := Nat.add_comm j i
    have hand : (j % 2 = 0 ∧ i % 2 = 0) ↔ (i % 2 = 0 ∧ j % 2 = 0) := And.comm
    rcases Decidable.em (i % 2 = 0 ∧ j % 2 = 0) with h | h
    · rw [if_pos h.symm, if_pos h, hcomm, Nat.mul_comm]
    · rw [if_neg (fun h' => h h'.symm), if_neg h]
  have hswap_eq : Poly2Eq (swap (poly2Sub (poly2Mul (poly2Monom k 1 0) p)
      (poly2Mul (sphereZ2 k) (poly2Dx p))))
      (poly2Sub (poly2Mul (poly2Monom k 0 1) (swap p))
        (poly2Mul (sphereZ2 k) (poly2Dy (swap p)))) := by
    intro i j
    change (poly2Mul (poly2Monom k 1 0) p).coeff j i +
        -(poly2Mul (sphereZ2 k) (poly2Dx p)).coeff j i =
      (poly2Mul (poly2Monom k 0 1) (swap p)).coeff i j +
        -(poly2Mul (sphereZ2 k) (poly2Dy (swap p))).coeff i j
    rw [poly2Mul_monom_left 1 0 p j i, poly2Mul_monom_left 0 1 (swap p) i j,
      poly2Mul_z2_coeff (poly2Dx p) j i, poly2Mul_z2_coeff (poly2Dy (swap p)) i j]
    simp only [Nat.zero_le, and_true, true_and, Nat.sub_zero, swap]
    congr 1
    congr 1
    simp only [sub_eq_add_neg, add_assoc]
    congr 1
    rw [add_comm]
    rfl
  rw [← hswap_int, sphereIntPoly2_congr hswap_eq]
  exact sphereInt_ibp_y hchar (swap p)

private theorem part4c_not_exact {k : Type} [Field k] (hchar : CharZeroK k)
    (α : SphereRing k × SphereRing k × SphereRing k) :
    ¬ SphereEq (sphereD1 α) (sphereOne k) := by
  intro heq
  have hint := sphereIntPoly2_congr heq.1
  -- Compute sphereIntPoly2 (sphereOne k).even = 1
  have hone : sphereIntPoly2 (sphereOne k).even = 1 := by
    unfold sphereOne sphereIntPoly2 poly2Const sphereIntMonom
    simp [fieldSum, oddFact]
  rw [hone] at hint
  -- Express (sphereD1 α).even as the sum of the 3 vanishing IBP terms
  have h0mul : ∀ p : Poly2 k, Poly2Eq (poly2Mul p (poly2Zero k)) (poly2Zero k) := by
    intro p i j
    change fieldSum (i + 1) (fun c => fieldSum (j + 1) (fun d => p.coeff c d * 0)) = 0
    apply fieldSum_zero; intro c _
    apply fieldSum_zero; intro d _
    exact mul_zero _
  have hmul0l : ∀ p : Poly2 k, Poly2Eq (poly2Mul (poly2Zero k) p) (poly2Zero k) := by
    intro p i j
    rw [poly2Mul_comm, h0mul p i j]
  have hdecomp : Poly2Eq (sphereD1 α).even
      (poly2Add
        (poly2Sub (poly2Mul (poly2Monom k 1 0) (poly2Dy α.2.2.even))
                  (poly2Mul (poly2Monom k 0 1) (poly2Dx α.2.2.even)))
        (poly2Sub
          (poly2Sub (poly2Mul (poly2Monom k 0 1) α.1.odd)
                    (poly2Mul (sphereZ2 k) (poly2Dy α.1.odd)))
          (poly2Sub (poly2Mul (poly2Monom k 1 0) α.2.1.odd)
                    (poly2Mul (sphereZ2 k) (poly2Dx α.2.1.odd))))) := by
    intro i j
    change (((poly2Mul (poly2Monom k 1 0) (poly2Sub (poly2Dy α.2.2.even) α.2.1.odd)).coeff i j +
        (poly2Mul (sphereZ2 k) (poly2Mul (poly2Zero k) (poly2Sub (poly2Dy α.2.2.odd) (poly2Zero k)))).coeff i j) +
      ((poly2Mul (poly2Monom k 0 1) (poly2Sub α.1.odd (poly2Dx α.2.2.even))).coeff i j +
        (poly2Mul (sphereZ2 k) (poly2Mul (poly2Zero k) (poly2Sub (poly2Zero k) (poly2Dx α.2.2.odd)))).coeff i j)) +
      ((poly2Mul (poly2Zero k) (poly2Sub (poly2Dx α.2.1.even) (poly2Dy α.1.even))).coeff i j +
        (poly2Mul (sphereZ2 k) (poly2Mul (poly2Const 1) (poly2Sub (poly2Dx α.2.1.odd) (poly2Dy α.1.odd)))).coeff i j) = _
    have hz1 : (poly2Mul (sphereZ2 k) (poly2Mul (poly2Zero k) (poly2Sub (poly2Dy α.2.2.odd) (poly2Zero k)))).coeff i j = 0 := by
      rw [poly2Mul_congr (poly2Eq_refl _) (hmul0l _) i j, h0mul _ i j]; rfl
    have hz2 : (poly2Mul (sphereZ2 k) (poly2Mul (poly2Zero k) (poly2Sub (poly2Zero k) (poly2Dx α.2.2.odd)))).coeff i j = 0 := by
      rw [poly2Mul_congr (poly2Eq_refl _) (hmul0l _) i j, h0mul _ i j]; rfl
    rw [hz1, hz2, add_zero, add_zero, hmul0l _ i j, show (poly2Zero k).coeff i j = 0 from rfl, zero_add,
      poly2Mul_congr (poly2Eq_refl _) (poly2Mul_one_left _) i j,
      poly2Mul_monom_left 1 0 _ i j, poly2Mul_monom_left 0 1 _ i j,
      poly2Mul_z2_coeff _ i j]
    change (((if 1 ≤ i ∧ 0 ≤ j then (poly2Dy α.2.2.even).coeff (i - 1) (j - 0) + -α.2.1.odd.coeff (i - 1) (j - 0) else 0) +
      (if 0 ≤ i ∧ 1 ≤ j then α.1.odd.coeff (i - 0) (j - 1) + -(poly2Dx α.2.2.even).coeff (i - 0) (j - 1) else 0)) +
      (((poly2Dx α.2.1.odd).coeff i j + -(poly2Dy α.1.odd).coeff i j) -
        (if 2 ≤ i then (poly2Dx α.2.1.odd).coeff (i - 2) j + -(poly2Dy α.1.odd).coeff (i - 2) j else 0) -
        (if 2 ≤ j then (poly2Dx α.2.1.odd).coeff i (j - 2) + -(poly2Dy α.1.odd).coeff i (j - 2) else 0))) =
      (((poly2Mul (poly2Monom k 1 0) (poly2Dy α.2.2.even)).coeff i j +
        -(poly2Mul (poly2Monom k 0 1) (poly2Dx α.2.2.even)).coeff i j) +
       (((poly2Mul (poly2Monom k 0 1) α.1.odd).coeff i j +
          -(poly2Mul (sphereZ2 k) (poly2Dy α.1.odd)).coeff i j) +
        -((poly2Mul (poly2Monom k 1 0) α.2.1.odd).coeff i j +
          -(poly2Mul (sphereZ2 k) (poly2Dx α.2.1.odd)).coeff i j)))
    rw [poly2Mul_monom_left 1 0 _ i j, poly2Mul_monom_left 0 1 _ i j,
      poly2Mul_monom_left 0 1 _ i j, poly2Mul_monom_left 1 0 _ i j,
      poly2Mul_z2_coeff (poly2Dy α.1.odd) i j, poly2Mul_z2_coeff (poly2Dx α.2.1.odd) i j]
    have hite : ∀ (P : Prop) [Decidable P] (u v : k),
        (if P then u + -v else 0) = (if P then u else 0) + -(if P then v else 0) := by
      intro P _ u v; split <;> simp
    rw [hite, hite, hite, hite]
    simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
    ac_rfl
  rw [sphereIntPoly2_congr hdecomp, sphereIntPoly2_add, sphereInt_rot α.2.2.even,
    zero_add, sphereIntPoly2_sub, sphereInt_ibp_y hchar α.1.odd,
    sphereInt_ibp_x hchar α.2.1.odd, sub_self] at hint
  exact zero_ne_one hint

private theorem part4c_pullback_exact {k : Type} [Field k] :
    ∃ η : FracR k × FracR k, FracREq (punctD1 η) (stereo2 (sphereOne k)) := by
  let η : FracR k × FracR k :=
    (⟨poly2Smul (-2 : k) (poly2Monom k 0 1), 1⟩, ⟨poly2Smul (2 : k) (poly2Monom k 1 0), 1⟩)
  refine ⟨η, ?_⟩
  -- Both sides represent 4 / R²; check via explicit FracREq!
  -- First compute punctD1 η = ⟨4 * R², 4⟩? Let's compute fracRDu η.2 and fracRDv η.1 cleanly!
  have hDu : Poly2Eq (fracRDu η.2).num
      (poly2Sub (poly2Add (poly2Smul (2 : k) (poly2Monom k 0 2)) (poly2Const (2 : k)))
                (poly2Smul (2 : k) (poly2Monom k 2 0))) := by
    intro i j
    change ((poly2Mul (poly2Dx (poly2Smul (2 : k) (poly2Monom k 1 0))) (polyR k)).coeff i j +
        -(((1 : ℕ) : k) * (poly2Mul (poly2Smul (2 : k) (poly2Monom k 1 0)) (poly2Dx (polyR k))).coeff i j)) = _
    have hdx1 : Poly2Eq (poly2Dx (poly2Smul (2 : k) (poly2Monom k 1 0))) (poly2Const (2 : k)) := by
      intro a b
      change ((a + 1 : ℕ) : k) * ((2 : k) * (if a + 1 = 1 ∧ b = 0 then 1 else 0)) =
        if a = 0 ∧ b = 0 then (2 : k) else 0
      rcases Decidable.em (a = 0 ∧ b = 0) with ⟨rfl, rfl⟩ | hne
      · simp
      · simp [hne]
    have hdxR : Poly2Eq (poly2Dx (polyR k)) (poly2Smul (2 : k) (poly2Monom k 1 0)) := by
      intro a b
      change ((a + 1 : ℕ) : k) * (((if a + 1 = 2 ∧ b = 0 then (1 : k) else 0) +
          (if a + 1 = 0 ∧ b = 2 then (1 : k) else 0)) +
          (if a + 1 = 0 ∧ b = 0 then (1 : k) else 0)) =
        (2 : k) * (if a = 1 ∧ b = 0 then 1 else 0)
      rcases Decidable.em (a = 1 ∧ b = 0) with ⟨rfl, rfl⟩ | hne
      · simp
      · simp [hne]
    rw [poly2Mul_congr hdx1 (poly2Eq_refl _) i j, poly2Mul_const_left (2 : k) (polyR k) i j,
      poly2Mul_congr (poly2Eq_refl _) hdxR i j]
    have h2u2 : Poly2Eq (poly2Mul (poly2Smul (2 : k) (poly2Monom k 1 0)) (poly2Smul (2 : k) (poly2Monom k 1 0)))
        (poly2Smul (4 : k) (poly2Monom k 2 0)) := by
      intro a b
      change fieldSum (a + 1) (fun c => fieldSum (b + 1) (fun d =>
          ((2 : k) * (if c = 1 ∧ d = 0 then 1 else 0)) *
          ((2 : k) * (if a - c = 1 ∧ b - d = 0 then 1 else 0)))) =
        (4 : k) * (if a = 2 ∧ b = 0 then 1 else 0)
      rcases Decidable.em (a = 2 ∧ b = 0) with ⟨rfl, rfl⟩ | hne
      · rw [if_pos ⟨rfl, rfl⟩, mul_one]
        rw [fieldSum_eq_single 3 1 _ (by omega)]
        · rw [fieldSum_eq_single 1 0 _ (by omega)]
          · simp only [show (2 : ℕ) - 1 = 1 by rfl, Nat.sub_zero, and_self, ite_true, mul_one]
            have h4 : (2 : k) * (2 : k) = (4 : k) := by
              rw [← Nat.cast_ofNat (n := 2), ← natCast_mul]; rfl
            exact h4
          · intro d hd hne0; omega
        · intro c hc hne1
          apply fieldSum_zero; intro d _
          rw [if_neg (fun h => hne1 h.1), mul_zero, zero_mul]
      · rw [if_neg hne, mul_zero]
        apply fieldSum_zero; intro c hc
        apply fieldSum_zero; intro d hd
        rcases Decidable.em (c = 1 ∧ d = 0) with ⟨rfl, rfl⟩ | hcd
        · have : ¬ (a - 1 = 1 ∧ b - 0 = 0) := by omega
          rw [if_neg this, mul_zero, mul_zero]
        · rw [if_neg hcd, mul_zero, zero_mul]
    rw [h2u2 i j, Nat.cast_one, one_mul]
    change (2 : k) * (((if i = 2 ∧ j = 0 then (1 : k) else 0) +
        (if i = 0 ∧ j = 2 then (1 : k) else 0)) +
        (if i = 0 ∧ j = 0 then (1 : k) else 0)) +
      -((4 : k) * (if i = 2 ∧ j = 0 then (1 : k) else 0)) =
      ((2 : k) * (if i = 0 ∧ j = 2 then (1 : k) else 0) +
        (if i = 0 ∧ j = 0 then (2 : k) else 0)) +
      -((2 : k) * (if i = 2 ∧ j = 0 then (1 : k) else 0))
    have h24 : (2 : k) + -(4 : k) = -(2 : k) := by
      have h22 : (2 : k) + (2 : k) = (4 : k) := by
        rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_add]; rfl
      rw [← h22, neg_add, ← add_assoc, add_neg_cancel, zero_add]
    rcases Decidable.em (i = 2 ∧ j = 0) with ⟨rfl, rfl⟩ | h1
    · simp [h24]
    · rcases Decidable.em (i = 0 ∧ j = 2) with ⟨rfl, rfl⟩ | h2
      · simp
      · rcases Decidable.em (i = 0 ∧ j = 0) with ⟨rfl, rfl⟩ | h3
        · simp
        · simp [h1, h2, h3]
  have hDv : Poly2Eq (fracRDv η.1).num
      (poly2Sub (poly2Smul (2 : k) (poly2Monom k 0 2))
                (poly2Add (poly2Smul (2 : k) (poly2Monom k 2 0)) (poly2Const (2 : k)))) := by
    intro i j
    change ((poly2Mul (poly2Dy (poly2Smul (-2 : k) (poly2Monom k 0 1))) (polyR k)).coeff i j +
        -(((1 : ℕ) : k) * (poly2Mul (poly2Smul (-2 : k) (poly2Monom k 0 1)) (poly2Dy (polyR k))).coeff i j)) = _
    have hdy1 : Poly2Eq (poly2Dy (poly2Smul (-2 : k) (poly2Monom k 0 1))) (poly2Const (-2 : k)) := by
      intro a b
      change ((b + 1 : ℕ) : k) * ((-2 : k) * (if a = 0 ∧ b + 1 = 1 then 1 else 0)) =
        if a = 0 ∧ b = 0 then (-2 : k) else 0
      rcases Decidable.em (a = 0 ∧ b = 0) with ⟨rfl, rfl⟩ | hne
      · simp
      · simp [hne]
    have hdyR : Poly2Eq (poly2Dy (polyR k)) (poly2Smul (2 : k) (poly2Monom k 0 1)) := by
      intro a b
      change ((b + 1 : ℕ) : k) * (((if a = 2 ∧ b + 1 = 0 then (1 : k) else 0) +
          (if a = 0 ∧ b + 1 = 2 then (1 : k) else 0)) +
          (if a = 0 ∧ b + 1 = 0 then (1 : k) else 0)) =
        (2 : k) * (if a = 0 ∧ b = 1 then 1 else 0)
      rcases Decidable.em (a = 0 ∧ b = 1) with ⟨rfl, rfl⟩ | hne
      · simp
      · simp [hne]
    rw [poly2Mul_congr hdy1 (poly2Eq_refl _) i j, poly2Mul_const_left (-2 : k) (polyR k) i j,
      poly2Mul_congr (poly2Eq_refl _) hdyR i j]
    have h2v2 : Poly2Eq (poly2Mul (poly2Smul (-2 : k) (poly2Monom k 0 1)) (poly2Smul (2 : k) (poly2Monom k 0 1)))
        (poly2Smul (-4 : k) (poly2Monom k 0 2)) := by
      intro a b
      change fieldSum (a + 1) (fun c => fieldSum (b + 1) (fun d =>
          ((-2 : k) * (if c = 0 ∧ d = 1 then 1 else 0)) *
          ((2 : k) * (if a - c = 0 ∧ b - d = 1 then 1 else 0)))) =
        (-4 : k) * (if a = 0 ∧ b = 2 then 1 else 0)
      rcases Decidable.em (a = 0 ∧ b = 2) with ⟨rfl, rfl⟩ | hne
      · rw [if_pos ⟨rfl, rfl⟩, mul_one]
        rw [fieldSum_eq_single 1 0 _ (by omega)]
        · rw [fieldSum_eq_single 3 1 _ (by omega)]
          · simp only [show (2 : ℕ) - 1 = 1 by rfl, Nat.sub_zero, and_self, ite_true, mul_one]
            have h4 : (-2 : k) * (2 : k) = (-4 : k) := by
              rw [neg_mul, ← Nat.cast_ofNat (n := 2), ← natCast_mul]; rfl
            exact h4
          · intro d hd hne1
            rw [if_neg (fun h => hne1 h.2), mul_zero, zero_mul]
        · intro c hc hne0; omega
      · rw [if_neg hne, mul_zero]
        apply fieldSum_zero; intro c hc
        apply fieldSum_zero; intro d hd
        rcases Decidable.em (c = 0 ∧ d = 1) with ⟨rfl, rfl⟩ | hcd
        · have : ¬ (a - 0 = 0 ∧ b - 1 = 1) := by omega
          rw [if_neg this, mul_zero, mul_zero]
        · rw [if_neg hcd, mul_zero, zero_mul]
    rw [h2v2 i j, Nat.cast_one, one_mul]
    change (-2 : k) * (((if i = 2 ∧ j = 0 then (1 : k) else 0) +
        (if i = 0 ∧ j = 2 then (1 : k) else 0)) +
        (if i = 0 ∧ j = 0 then (1 : k) else 0)) +
      -((-4 : k) * (if i = 0 ∧ j = 2 then (1 : k) else 0)) =
      (2 : k) * (if i = 0 ∧ j = 2 then (1 : k) else 0) +
      -((2 : k) * (if i = 2 ∧ j = 0 then (1 : k) else 0) +
        (if i = 0 ∧ j = 0 then (2 : k) else 0))
    have h24 : (-2 : k) + (4 : k) = (2 : k) := by
      have h22 : (2 : k) + (2 : k) = (4 : k) := by
        rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_add]; rfl
      rw [← h22, ← add_assoc, neg_add_cancel, zero_add]
    rcases Decidable.em (i = 2 ∧ j = 0) with ⟨rfl, rfl⟩ | h1
    · simp
    · rcases Decidable.em (i = 0 ∧ j = 2) with ⟨rfl, rfl⟩ | h2
      · simp [h24]
      · rcases Decidable.em (i = 0 ∧ j = 0) with ⟨rfl, rfl⟩ | h3
        · simp
        · simp [h1, h2, h3]
  -- Now punctD1 η has num ≈ 4 * R² and pow = 4!
  have hpunct : Poly2Eq (punctD1 η).num (poly2Mul (poly2Const (4 : k)) (poly2Pow (polyR k) 2)) := by
    have hsub_num : Poly2Eq (poly2Sub (fracRDu η.2).num (fracRDv η.1).num) (poly2Const (4 : k)) := by
      intro i j
      change (fracRDu η.2).num.coeff i j + -(fracRDv η.1).num.coeff i j =
        if i = 0 ∧ j = 0 then (4 : k) else 0
      rw [hDu i j, hDv i j]
      change (((2 : k) * (if i = 0 ∧ j = 2 then (1 : k) else 0) +
          (if i = 0 ∧ j = 0 then (2 : k) else 0)) +
          -((2 : k) * (if i = 2 ∧ j = 0 then (1 : k) else 0))) +
        -((2 : k) * (if i = 0 ∧ j = 2 then (1 : k) else 0) +
          -((2 : k) * (if i = 2 ∧ j = 0 then (1 : k) else 0) +
            (if i = 0 ∧ j = 0 then (2 : k) else 0))) = _
      have h22 : (2 : k) + (2 : k) = (4 : k) := by
        rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_add]; rfl
      rcases Decidable.em (i = 0 ∧ j = 0) with ⟨rfl, rfl⟩ | h0
      · simp [h22]
      · rcases Decidable.em (i = 2 ∧ j = 0) with ⟨rfl, rfl⟩ | h1
        · simp
        · rcases Decidable.em (i = 0 ∧ j = 2) with ⟨rfl, rfl⟩ | h2
          · simp
          · simp [h0, h1, h2]
    intro i j
    have hdist : Poly2Eq (punctD1 η).num
        (poly2Mul (poly2Sub (fracRDu η.2).num (fracRDv η.1).num) (poly2Pow (polyR k) 2)) := by
      intro a b
      change (poly2Mul (fracRDu η.2).num (poly2Pow (polyR k) 2)).coeff a b +
        -(poly2Mul (fracRDv η.1).num (poly2Pow (polyR k) 2)).coeff a b =
        (poly2Mul (poly2Sub (fracRDu η.2).num (fracRDv η.1).num) (poly2Pow (polyR k) 2)).coeff a b
      change fieldSum (a + 1) (fun c => fieldSum (b + 1) (fun d =>
            (fracRDu η.2).num.coeff c d * (poly2Pow (polyR k) 2).coeff (a - c) (b - d))) +
          -fieldSum (a + 1) (fun c => fieldSum (b + 1) (fun d =>
            (fracRDv η.1).num.coeff c d * (poly2Pow (polyR k) 2).coeff (a - c) (b - d))) =
        fieldSum (a + 1) (fun c => fieldSum (b + 1) (fun d =>
          ((fracRDu η.2).num.coeff c d + -(fracRDv η.1).num.coeff c d) *
            (poly2Pow (polyR k) 2).coeff (a - c) (b - d)))
      rw [← fieldSum_neg, ← fieldSum_add]
      apply fieldSum_congr; intro c _
      rw [← fieldSum_neg, ← fieldSum_add]
      apply fieldSum_congr; intro d _
      rw [add_mul, neg_mul]
    rw [hdist i j, poly2Mul_congr hsub_num (poly2Eq_refl _) i j]
  -- Also compute (stereo2 (sphereOne k)).num ≈ 4 * R^3 and pow = 5!
  have hst1 : Poly2Eq (stereo0 (sphereOne k)).num (poly2Pow (polyR k) 3) := by
    have hmul0l : ∀ p : Poly2 k, Poly2Eq (poly2Mul p (poly2Zero k)) (poly2Zero k) := by
      intro p i j
      change fieldSum (i + 1) (fun c => fieldSum (j + 1) (fun d => p.coeff c d * 0)) = 0
      apply fieldSum_zero; intro c _
      apply fieldSum_zero; intro d _
      exact mul_zero _
    have hst_even : Poly2Eq (stereoPoly2 (poly2Const (1 : k))).num (poly2Pow (polyR k) 2) := by
      intro i j
      unfold stereoPoly2 poly2Const poly2Sum poly2Pow
      dsimp only
      change (0 : k) + ((0 : k) + (1 : k) * (poly2Mul (poly2Const 1) (poly2Mul (poly2Const 1)
          (poly2Mul (poly2Mul (poly2Const 1) (polyR k)) (polyR k)))).coeff i j) = _
      rw [zero_add, zero_add, one_mul, poly2Mul_one_left _ i j, poly2Mul_one_left _ i j]
      rfl
    intro i j
    change (poly2Mul (stereoPoly2 (poly2Const (1 : k))).num (poly2Pow (polyR k) 1)).coeff i j +
      (poly2Mul (poly2Mul (stereoZ k).num (poly2Zero k)) (poly2Pow (polyR k) 2)).coeff i j =
      (poly2Pow (polyR k) 3).coeff i j
    have hz : (poly2Mul (poly2Mul (stereoZ k).num (poly2Zero k)) (poly2Pow (polyR k) 2)).coeff i j = 0 := by
      rw [poly2Mul_comm, poly2Mul_congr (poly2Eq_refl _) (hmul0l _) i j, hmul0l _ i j]
      rfl
    rw [hz, add_zero, poly2Mul_congr hst_even (poly2Eq_refl _) i j]
    change (poly2Mul (poly2Pow (polyR k) 2) (poly2Mul (poly2Const 1) (polyR k))).coeff i j =
      (poly2Mul (poly2Pow (polyR k) 2) (polyR k)).coeff i j
    exact poly2Mul_congr (poly2Eq_refl _) (poly2Mul_one_left (polyR k)) i j
  -- Now prove FracREq (punctD1 η) (stereo2 (sphereOne k))!
  -- LHS: (punctD1 η).num * R^5 ≈ (4 * R²) * R^5 = 4 * R^7
  -- RHS: (stereo2 (sphereOne k)).num * R^4 ≈ (R^3 * 4) * R^4 = 4 * R^7
  have hpow_add : ∀ (p : Poly2 k) (m n : ℕ),
      Poly2Eq (poly2Mul (poly2Pow p m) (poly2Pow p n)) (poly2Pow p (m + n)) := by
    intro p m n
    have hassoc : ∀ u v w : Poly2 k,
        Poly2Eq (poly2Mul (poly2Mul u v) w) (poly2Mul u (poly2Mul v w)) := by
      -- Prove via direct associativity of 2D convolution
      intro u v w a b
      change fieldSum (a + 1) (fun c => fieldSum (b + 1) (fun d =>
          fieldSum (c + 1) (fun r => fieldSum (d + 1) (fun s =>
            u.coeff r s * v.coeff (c - r) (d - s))) * w.coeff (a - c) (b - d))) =
        fieldSum (a + 1) (fun r => fieldSum (b + 1) (fun s =>
          u.coeff r s * fieldSum (a - r + 1) (fun c' => fieldSum (b - s + 1) (fun d' =>
            v.coeff c' d' * w.coeff (a - r - c') (b - s - d')))))
      have h1 : ∀ (f : ℕ → ℕ → k),
          fieldSum (a + 1) (fun c => fieldSum (c + 1) (fun r => f c r)) =
          fieldSum (a + 1) (fun r => fieldSum (a - r + 1) (fun c' => f (r + c') r)) := by
        intro f
        calc fieldSum (a + 1) (fun c => fieldSum (c + 1) (fun r => f c r))
            = fieldSum (a + 1) (fun c => fieldSum (a + 1) (fun r => if r ≤ c then f c r else 0)) := by
              apply fieldSum_congr; intro c hc
              rw [← fieldSum_extend (show c + 1 ≤ a + 1 by omega) (fun r => if r ≤ c then f c r else 0)]
              · apply fieldSum_congr; intro r hr; rw [if_pos (by omega)]
              · intro r hr; rw [if_neg (by omega)]
          _ = fieldSum (a + 1) (fun r => fieldSum (a + 1) (fun c => if r ≤ c then f c r else 0)) :=
              fieldSum_comm (a + 1) (a + 1) _
          _ = fieldSum (a + 1) (fun r => fieldSum (a - r + 1) (fun c' => f (r + c') r)) := by
              apply fieldSum_congr; intro r hr
              have hshift : ∀ t, fieldSum (r + t) (fun c => if r ≤ c then f c r else 0) =
                  fieldSum t (fun c' => f (r + c') r) := by
                intro t
                induction t with
                | zero =>
                  rw [Nat.add_zero]
                  exact fieldSum_zero r _ fun c hc => if_neg (by omega)
                | succ t iht =>
                  rw [← Nat.add_assoc]; unfold fieldSum; dsimp only
                  rw [iht, if_pos (by omega)]
              have ha' : a + 1 = r + (a - r + 1) := by omega
              rw [ha', hshift]
      calc fieldSum (a + 1) (fun c => fieldSum (b + 1) (fun d =>
              fieldSum (c + 1) (fun r => fieldSum (d + 1) (fun s =>
                u.coeff r s * v.coeff (c - r) (d - s))) * w.coeff (a - c) (b - d)))
          = fieldSum (a + 1) (fun c => fieldSum (c + 1) (fun r =>
              fieldSum (b + 1) (fun d => fieldSum (d + 1) (fun s =>
                u.coeff r s * v.coeff (c - r) (d - s) * w.coeff (a - c) (b - d))))) := by
            apply fieldSum_congr; intro c _
            rw [← fieldSum_comm]
            apply fieldSum_congr; intro d _
            rw [fieldSum_mul_right]
            apply fieldSum_congr; intro r _
            rw [fieldSum_mul_right]
        _ = fieldSum (a + 1) (fun r => fieldSum (a - r + 1) (fun c' =>
              fieldSum (b + 1) (fun d => fieldSum (d + 1) (fun s =>
                u.coeff r s * v.coeff (r + c' - r) (d - s) * w.coeff (a - (r + c')) (b - d))))) :=
            h1 _
        _ = fieldSum (a + 1) (fun r => fieldSum (b + 1) (fun s =>
              u.coeff r s * fieldSum (a - r + 1) (fun c' => fieldSum (b - s + 1) (fun d' =>
                v.coeff c' d' * w.coeff (a - r - c') (b - s - d'))))) := by
            apply fieldSum_congr; intro r _
            have h2 : ∀ (g : ℕ → ℕ → k),
                fieldSum (b + 1) (fun d => fieldSum (d + 1) (fun s => g d s)) =
                fieldSum (b + 1) (fun s => fieldSum (b - s + 1) (fun d' => g (s + d') s)) := by
              intro g
              calc fieldSum (b + 1) (fun d => fieldSum (d + 1) (fun s => g d s))
                  = fieldSum (b + 1) (fun d => fieldSum (b + 1) (fun s => if s ≤ d then g d s else 0)) := by
                    apply fieldSum_congr; intro d hd
                    rw [← fieldSum_extend (show d + 1 ≤ b + 1 by omega) (fun s => if s ≤ d then g d s else 0)]
                    · apply fieldSum_congr; intro s hs; rw [if_pos (by omega)]
                    · intro s hs; rw [if_neg (by omega)]
                _ = fieldSum (b + 1) (fun s => fieldSum (b + 1) (fun d => if s ≤ d then g d s else 0)) :=
                    fieldSum_comm (b + 1) (b + 1) _
                _ = fieldSum (b + 1) (fun s => fieldSum (b - s + 1) (fun d' => g (s + d') s)) := by
                    apply fieldSum_congr; intro s hs
                    have hshift : ∀ t, fieldSum (s + t) (fun d => if s ≤ d then g d s else 0) =
                        fieldSum t (fun d' => g (s + d') s) := by
                      intro t
                      induction t with
                      | zero =>
                        rw [Nat.add_zero]
                        exact fieldSum_zero s _ fun d hd => if_neg (by omega)
                      | succ t iht =>
                        rw [← Nat.add_assoc]; unfold fieldSum; dsimp only
                        rw [iht, if_pos (by omega)]
                    have hb' : b + 1 = s + (b - s + 1) := by omega
                    rw [hb', hshift]
            rw [fieldSum_congr fun c' _ => h2 _, fieldSum_comm]
            apply fieldSum_congr; intro s _
            rw [fieldSum_mul_left]
            apply fieldSum_congr; intro c' _
            rw [fieldSum_mul_left]
            apply fieldSum_congr; intro d' _
            rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, Nat.sub_add_eq, Nat.sub_add_eq, mul_assoc]
    induction n with
    | zero => exact poly2Mul_one_right (poly2Pow p m)
    | succ n ih =>
      rw [← Nat.add_assoc]
      change Poly2Eq (poly2Mul (poly2Pow p m) (poly2Mul (poly2Pow p n) p)) (poly2Mul (poly2Pow p (m + n)) p)
      exact poly2Eq_trans (poly2Eq_symm (hassoc _ _ _)) (poly2Mul_congr ih (poly2Eq_refl p))
  -- Combine: both sides of FracREq equal 4 • R^7
  have hL_eq : Poly2Eq (poly2Mul (punctD1 η).num (poly2Pow (polyR k) (stereo2 (sphereOne k)).pow))
      (poly2Smul (4 : k) (poly2Pow (polyR k) 7)) := by
    have hpow5 : (stereo2 (sphereOne k)).pow = 5 := rfl
    rw [hpow5]
    intro i j
    rw [poly2Mul_congr hpunct (poly2Eq_refl _) i j]
    have hsm : ∀ (c : k) (u v : Poly2 k),
        Poly2Eq (poly2Mul (poly2Mul (poly2Const c) u) v) (poly2Smul c (poly2Mul u v)) := by
      intro c u v a b
      rw [poly2Mul_congr (poly2Mul_const_left c u) (poly2Eq_refl v) a b]
      change fieldSum (a + 1) (fun r => fieldSum (b + 1) (fun s =>
          (c * u.coeff r s) * v.coeff (a - r) (b - s))) =
        c * fieldSum (a + 1) (fun r => fieldSum (b + 1) (fun s =>
          u.coeff r s * v.coeff (a - r) (b - s)))
      rw [fieldSum_mul_left]
      apply fieldSum_congr; intro r _
      rw [fieldSum_mul_left]
      apply fieldSum_congr; intro s _
      rw [mul_assoc]
    rw [hsm (4 : k) (poly2Pow (polyR k) 2) (poly2Pow (polyR k) 5) i j,
      poly2Smul_congr (4 : k) (hpow_add (polyR k) 2 5) i j]
  have hR_eq : Poly2Eq (poly2Mul (stereo2 (sphereOne k)).num (poly2Pow (polyR k) (punctD1 η).pow))
      (poly2Smul (4 : k) (poly2Pow (polyR k) 7)) := by
    have hpow4 : (punctD1 η).pow = 4 := rfl
    rw [hpow4]
    intro i j
    have hnum : Poly2Eq (stereo2 (sphereOne k)).num (poly2Smul (4 : k) (poly2Pow (polyR k) 3)) := by
      intro a b
      change (poly2Mul (stereo0 (sphereOne k)).num (poly2Const (4 : k))).coeff a b = _
      rw [poly2Mul_comm, poly2Mul_const_left (4 : k) _ a b, poly2Smul_congr (4 : k) hst1 a b]
    rw [poly2Mul_congr hnum (poly2Eq_refl _) i j]
    have hsm : ∀ (c : k) (u v : Poly2 k),
        Poly2Eq (poly2Mul (poly2Smul c u) v) (poly2Smul c (poly2Mul u v)) := by
      intro c u v a b
      change fieldSum (a + 1) (fun r => fieldSum (b + 1) (fun s =>
          (c * u.coeff r s) * v.coeff (a - r) (b - s))) =
        c * fieldSum (a + 1) (fun r => fieldSum (b + 1) (fun s =>
          u.coeff r s * v.coeff (a - r) (b - s)))
      rw [fieldSum_mul_left]
      apply fieldSum_congr; intro r _
      rw [fieldSum_mul_left]
      apply fieldSum_congr; intro s _
      rw [mul_assoc]
    rw [hsm (4 : k) (poly2Pow (polyR k) 3) (poly2Pow (polyR k) 4) i j,
      poly2Smul_congr (4 : k) (hpow_add (polyR k) 3 4) i j]
  exact poly2Eq_trans hL_eq (poly2Eq_symm hR_eq)

private theorem main_proof :
    ∀ (k : Type) [Field k], CharZeroK k →
      (∀ (C D : CochainComplex k) (f : CochainMap C D),
        (∀ x y : C.obj 0, f.map 0 x = f.map 0 y → x = y) →
        InjectiveOnCohomology f 0) ∧
      ((∀ (C D : CochainComplex k) (f : CochainMap C D) (tr : CochainMap D C) (d : ℕ),
          0 < d →
          (∀ i x, tr.map i (f.map i x) = C.smul i (d : k) x) →
          ∀ i, InjectiveOnCohomology f i) ∧
       (∀ d : ℕ, 0 < d →
          (∀ f : LaurentPoly k, LaurentEq (gmD0 k (gmPow0 k d f)) (gmPow1 k d (gmD0 k f))) ∧
          (∀ f : LaurentPoly k,
            LaurentEq (gmD0 k f) ⟨fun _ => 0, 0, fun _ _ => rfl⟩ →
            LaurentEq (gmPow0 k d f) ⟨fun _ => 0, 0, fun _ _ => rfl⟩ →
            LaurentEq f ⟨fun _ => 0, 0, fun _ _ => rfl⟩) ∧
          (∀ ω : LaurentPoly k,
            (∃ g : LaurentPoly k, LaurentEq (gmD0 k g) (gmPow1 k d ω)) →
            ∃ f : LaurentPoly k, LaurentEq (gmD0 k f) ω) ∧
          (∀ f : LaurentPoly k, ¬ LaurentEq (gmD0 k f) (gmLogForm k)))) ∧
      (∀ (C D : CochainComplex k) (f : CochainMap C D) (r : CochainMap D C),
        (∀ i x, r.map i (f.map i x) = x) →
        ∀ i, InjectiveOnCohomology f i) ∧
      ((∀ a : SphereRing k, SphereEq (sphereD1 (sphereD0 a)) ⟨poly2Zero k, poly2Zero k⟩) ∧
       (∀ a : SphereRing k,
          SphereEq (sphereD1 (sphereMul a (sphereX k), sphereMul a (sphereY k), sphereMul a (sphereZ k)))
            ⟨poly2Zero k, poly2Zero k⟩) ∧
       (∀ a b : SphereRing k, FracREq (stereo0 a) (stereo0 b) → SphereEq a b) ∧
       (∀ α : SphereRing k × SphereRing k × SphereRing k, ¬ SphereEq (sphereD1 α) (sphereOne k)) ∧
       (∃ η : FracR k × FracR k, FracREq (punctD1 η) (stereo2 (sphereOne k)))) := by
  intro k _ hchar
  exact ⟨fun C D f hinj => part1 C D f hinj,
         ⟨fun C D f tr d hd htr => part2a hchar C D f tr d hd htr,
          fun d hd => part2b hchar d hd⟩,
         fun C D f r hret => part3 C D f r hret,
         ⟨fun a => part4a_d1_d0 a,
          fun a => part4a_kahler a,
          fun a b h => part4b_dominant hchar a b h,
          fun α => part4c_not_exact hchar α,
          part4c_pullback_exact⟩⟩

end OMA.P_mo_86248

theorem OMA.solution : type_of% @OMA.S_mo_86248.main :=
  OMA.P_mo_86248.main_proof
