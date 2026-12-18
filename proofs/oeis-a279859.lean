import OMAStatements.S_oeis_a279859

namespace A279859

open Finset BigOperators

/-- Generalized harmonic numbers `H_r(n) = ∑_{k=1}^n 1/k^r` over `ℚ`. -/
def H (r n : ℕ) : ℚ :=
  ∑ k ∈ Icc 1 n, (1 : ℚ) / (k : ℚ) ^ r

lemma H_zero (r : ℕ) : H r 0 = 0 := by simp [H]

lemma H_succ (r n : ℕ) : H r (n + 1) = H r n + 1 / ((n + 1 : ℚ) ^ r) := by
  unfold H
  rw [show Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) by ext x; simp; omega]
  rw [sum_insert (by simp)]
  push_cast
  ring

lemma H_one_eq_harmonic (n : ℕ) : H 1 n = harmonic n := by
  induction n with
  | zero => simp [H, harmonic]
  | succ n ih =>
    rw [H_succ, ih, harmonic_succ]
    simp [one_div]

/-- The summand `(3*H(k-1)^2 + 4*H(k-1)/k)/(k^2*binomial(2k,k))` over `ℚ`. -/
def term (k : ℕ) : ℚ :=
  (3 * (harmonic (k - 1)) ^ 2 + 4 * harmonic (k - 1) / k) /
    ((k : ℚ) ^ 2 * (Nat.choose (2 * k) k : ℚ))

/-- Truncated power series `c0 + c1 * a + c2 * a^2` mod `a^3` over `ℚ`. -/
structure Jet3 where
  c0 : ℚ
  c1 : ℚ
  c2 : ℚ

lemma Jet3.ext {x y : Jet3} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) : x = y := by
  cases x; cases y; congr

namespace Jet3

def zero : Jet3 := ⟨0, 0, 0⟩
def one : Jet3 := ⟨1, 0, 0⟩
def add (x y : Jet3) : Jet3 := ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩
def sub (x y : Jet3) : Jet3 := ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2⟩
def neg (x : Jet3) : Jet3 := ⟨-x.c0, -x.c1, -x.c2⟩
def mul (x y : Jet3) : Jet3 :=
  ⟨x.c0 * y.c0, x.c0 * y.c1 + x.c1 * y.c0, x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0⟩

instance : Zero Jet3 := ⟨zero⟩
instance : One Jet3 := ⟨one⟩
instance : Add Jet3 := ⟨add⟩
instance : Sub Jet3 := ⟨sub⟩
instance : Neg Jet3 := ⟨neg⟩
instance : Mul Jet3 := ⟨mul⟩

@[simp] lemma zero_c0 : (0 : Jet3).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : Jet3).c1 = 0 := rfl
@[simp] lemma zero_c2 : (0 : Jet3).c2 = 0 := rfl
@[simp] lemma one_c0 : (1 : Jet3).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : Jet3).c1 = 0 := rfl
@[simp] lemma one_c2 : (1 : Jet3).c2 = 0 := rfl
@[simp] lemma add_c0 (x y : Jet3) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] lemma add_c1 (x y : Jet3) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] lemma add_c2 (x y : Jet3) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] lemma sub_c0 (x y : Jet3) : (x - y).c0 = x.c0 - y.c0 := rfl
@[simp] lemma sub_c1 (x y : Jet3) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] lemma sub_c2 (x y : Jet3) : (x - y).c2 = x.c2 - y.c2 := rfl
@[simp] lemma neg_c0 (x : Jet3) : (-x).c0 = -x.c0 := rfl
@[simp] lemma neg_c1 (x : Jet3) : (-x).c1 = -x.c1 := rfl
@[simp] lemma neg_c2 (x : Jet3) : (-x).c2 = -x.c2 := rfl
@[simp] lemma mul_c0 (x y : Jet3) : (x * y).c0 = x.c0 * y.c0 := rfl
@[simp] lemma mul_c1 (x y : Jet3) : (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 := rfl
@[simp] lemma mul_c2 (x y : Jet3) : (x * y).c2 = x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 := rfl

instance : CommRing Jet3 where
  add_assoc a b c := by apply Jet3.ext <;> simp <;> ring
  zero_add a := by apply Jet3.ext <;> simp
  add_zero a := by apply Jet3.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply Jet3.ext <;> simp
  add_comm a b := by apply Jet3.ext <;> simp <;> ring
  mul_assoc a b c := by apply Jet3.ext <;> simp <;> ring
  one_mul a := by apply Jet3.ext <;> simp
  mul_one a := by apply Jet3.ext <;> simp
  left_distrib a b c := by apply Jet3.ext <;> simp <;> ring
  right_distrib a b c := by apply Jet3.ext <;> simp <;> ring
  zero_mul a := by apply Jet3.ext <;> simp
  mul_zero a := by apply Jet3.ext <;> simp
  mul_comm a b := by apply Jet3.ext <;> simp <;> ring
  sub_eq_add_neg a b := by apply Jet3.ext <;> simp [sub_eq_add_neg]

def ofRat (q : ℚ) : Jet3 := ⟨q, 0, 0⟩
def lin (c0 c1 : ℚ) : Jet3 := ⟨c0, c1, 0⟩

/-- Inverse of `c0 + c1*a + c2*a^2` mod `a^3` (valid when `c0 ≠ 0`). -/
def inv (x : Jet3) : Jet3 :=
  let u := x.c0⁻¹
  ⟨u, -x.c1 * u ^ 2, (x.c1 ^ 2 - x.c0 * x.c2) * u ^ 3⟩

lemma mul_inv_of_c0_ne_zero (x : Jet3) (hx : x.c0 ≠ 0) : x * x.inv = 1 := by
  apply Jet3.ext <;> simp [inv] <;> field_simp <;> ring

lemma inv_mul_of_c0_ne_zero (x : Jet3) (hx : x.c0 ≠ 0) : x.inv * x = 1 := by
  rw [mul_comm]; exact mul_inv_of_c0_ne_zero x hx

lemma sum_c2 {ι : Type*} (s : Finset ι) (f : ι → Jet3) :
    (∑ i ∈ s, f i).c2 = ∑ i ∈ s, (f i).c2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [sum_insert ha, ih]

/-- Product `∏_{m=1}^{n} (m + s*a)` in `Jet3`. -/
lemma prod_add_lin (s : ℚ) (n : ℕ) :
    ∏ m ∈ Icc 1 n, lin (m : ℚ) s =
      ⟨(n.factorial : ℚ),
       (n.factorial : ℚ) * s * H 1 n,
       (n.factorial : ℚ) * s ^ 2 * ((H 1 n) ^ 2 - H 2 n) / 2⟩ := by
  induction n with
  | zero => apply Jet3.ext <;> simp [H_zero]
  | succ n ih =>
    rw [show Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) by ext x; simp; omega]
    rw [prod_insert (by simp), ih]
    have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
    apply Jet3.ext
    · simp [lin, Nat.factorial_succ]
    · simp [lin, Nat.factorial_succ, H_succ]; field_simp; try ring
    · simp [lin, Nat.factorial_succ, H_succ]; field_simp; try ring

end Jet3

open Jet3

/-- The two-parameter WZ kernel `U(n, k; a, s*a)` in `Jet3` (with `b = s*a`). -/
def U (s : ℚ) (n k : ℕ) : Jet3 :=
  (∏ m ∈ Icc 1 (n - 1), lin (m : ℚ) s) *
  (∏ m ∈ Icc 1 (k - 1), lin (m : ℚ) 1) *
  ofRat (1 / ((n + k - 1).factorial : ℚ))

def F (s : ℚ) (n k : ℕ) : Jet3 := U s n k * (lin (n : ℚ) (-1)).inv
def G (s : ℚ) (n k : ℕ) : Jet3 := U s n k * (lin (k : ℚ) (-s)).inv

lemma U_step_k (s : ℚ) (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    U s n (k + 1) = U s n k * lin (k : ℚ) 1 * ofRat (1 / (n + k : ℚ)) := by
  unfold U
  have h1 : Icc 1 k = insert k (Icc 1 (k - 1)) := by ext x; simp; omega
  have h2 : k ∉ Icc 1 (k - 1) := by simp; omega
  have hfac_eq : ((n + (k + 1) - 1).factorial : ℚ) =
      (n + k : ℚ) * ((n + k - 1).factorial : ℚ) := by
    have h3 : n + (k + 1) - 1 = (n + k - 1) + 1 := by omega
    rw [h3, Nat.factorial_succ]
    have h4 : ((n + k - 1 + 1 : ℕ) : ℚ) = (n + k : ℚ) := by
      have : n + k - 1 + 1 = n + k := by omega
      rw [this]; push_cast; ring
    push_cast; rw [show ((n + k - 1 : ℕ) : ℚ) + 1 = (n + k : ℚ) by exact_mod_cast h4]
  simp only [Nat.add_sub_cancel, h1, prod_insert h2, hfac_eq]
  have hfac : (((n + k - 1).factorial : ℕ) : ℚ) ≠ 0 := by positivity
  have hnk : (n + k : ℚ) ≠ 0 := by positivity
  apply Jet3.ext <;> simp [ofRat, lin] <;> field_simp <;> ring

lemma U_step_n (s : ℚ) (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    U s (n + 1) k = U s n k * lin (n : ℚ) s * ofRat (1 / (n + k : ℚ)) := by
  unfold U
  have h1 : Icc 1 n = insert n (Icc 1 (n - 1)) := by ext x; simp; omega
  have h2 : n ∉ Icc 1 (n - 1) := by simp; omega
  have hfac_eq : ((n + 1 + k - 1).factorial : ℚ) =
      (n + k : ℚ) * ((n + k - 1).factorial : ℚ) := by
    have h3 : n + 1 + k - 1 = (n + k - 1) + 1 := by omega
    rw [h3, Nat.factorial_succ]
    have h4 : ((n + k - 1 + 1 : ℕ) : ℚ) = (n + k : ℚ) := by
      have : n + k - 1 + 1 = n + k := by omega
      rw [this]; push_cast; ring
    push_cast; rw [show ((n + k - 1 : ℕ) : ℚ) + 1 = (n + k : ℚ) by exact_mod_cast h4]
  simp only [Nat.add_sub_cancel, h1, prod_insert h2, hfac_eq]
  have hfac : (((n + k - 1).factorial : ℕ) : ℚ) ≠ 0 := by positivity
  have hnk : (n + k : ℚ) ≠ 0 := by positivity
  apply Jet3.ext <;> simp [ofRat, lin] <;> field_simp <;> ring

/-- Lemma 1.1: The 3-line WZ relation `F(n, k) - F(n, k+1) = G(n, k) - G(n+1, k)`. -/
lemma wz_pair (s : ℚ) (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    F s n k - F s n (k + 1) = G s n k - G s (n + 1) k := by
  have hnk : (n + k : ℚ) ≠ 0 := by positivity
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have hk0 : (k : ℚ) ≠ 0 := by positivity
  have hF : F s n k - F s n (k + 1) = U s n k * ofRat (1 / (n + k : ℚ)) := by
    unfold F
    rw [U_step_k s n k hn hk]
    have hlin : (1 : Jet3) - lin (k : ℚ) 1 * ofRat (1 / (n + k : ℚ)) =
        lin (n : ℚ) (-1) * ofRat (1 / (n + k : ℚ)) := by
      apply Jet3.ext <;> simp [ofRat, lin]
      · field_simp; ring
    calc U s n k * (lin (n : ℚ) (-1)).inv -
          U s n k * lin (k : ℚ) 1 * ofRat (1 / (n + k : ℚ)) * (lin (n : ℚ) (-1)).inv
        = U s n k * (lin (n : ℚ) (-1)).inv *
            (1 - lin (k : ℚ) 1 * ofRat (1 / (n + k : ℚ))) := by ring
      _ = U s n k * ((lin (n : ℚ) (-1)).inv * lin (n : ℚ) (-1)) *
            ofRat (1 / (n + k : ℚ)) := by rw [hlin]; ring
      _ = U s n k * ofRat (1 / (n + k : ℚ)) := by
            rw [inv_mul_of_c0_ne_zero _ hn0, mul_one]
  have hG : G s n k - G s (n + 1) k = U s n k * ofRat (1 / (n + k : ℚ)) := by
    unfold G
    rw [U_step_n s n k hn hk]
    have hlin : (1 : Jet3) - lin (n : ℚ) s * ofRat (1 / (n + k : ℚ)) =
        lin (k : ℚ) (-s) * ofRat (1 / (n + k : ℚ)) := by
      apply Jet3.ext <;> simp [ofRat, lin]
      · field_simp; ring
    calc U s n k * (lin (k : ℚ) (-s)).inv -
          U s n k * lin (n : ℚ) s * ofRat (1 / (n + k : ℚ)) * (lin (k : ℚ) (-s)).inv
        = U s n k * (lin (k : ℚ) (-s)).inv *
            (1 - lin (n : ℚ) s * ofRat (1 / (n + k : ℚ))) := by ring
      _ = U s n k * ((lin (k : ℚ) (-s)).inv * lin (k : ℚ) (-s)) *
            ofRat (1 / (n + k : ℚ)) := by rw [hlin]; ring
      _ = U s n k * ofRat (1 / (n + k : ℚ)) := by
            rw [inv_mul_of_c0_ne_zero _ hk0, mul_one]
  rw [hF, hG]

lemma sum_sub_teles {α : Type*} [AddCommGroup α] (f : ℕ → α) (N : ℕ) :
    ∑ k ∈ Icc 1 N, (f k - f (k + 1)) = f 1 - f (N + 1) := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) by ext x; simp; omega]
    rw [sum_insert (by simp), ih]
    abel

/-- Lemma 1.2: Finite triangle telescoping in `Jet3`. -/
lemma wz_triangle (s : ℚ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, F s n 1 =
      ∑ k ∈ Icc 1 N, (F s k k + G s (k + 1) k) - ∑ k ∈ Icc 1 N, G s (N + 1) k := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) := by ext x; simp; omega
    have hnot : N + 1 ∉ Icc 1 N := by simp
    rw [hIcc, sum_insert hnot, sum_insert hnot, sum_insert hnot, ih]
    have hrow : F s (N + 1) 1 - F s (N + 1) (N + 1) =
        ∑ k ∈ Icc 1 N, (G s (N + 1) k - G s (N + 2) k) := by
      rw [← sum_sub_teles (fun k => F s (N + 1) k) N]
      apply sum_congr rfl
      intro k hk
      simp only [mem_Icc] at hk
      exact wz_pair s (N + 1) k (by omega) hk.1
    rw [sum_sub_distrib] at hrow
    have h1 : F s (N + 1) 1 = F s (N + 1) (N + 1) +
        (∑ k ∈ Icc 1 N, G s (N + 1) k - ∑ k ∈ Icc 1 N, G s (N + 2) k) := by
      rw [← hrow]; abel
    rw [h1]
    abel

/-- Factorial / central binomial identities for `k ≥ 1`. -/
lemma fac_sq_div_two_mul_sub_one (k : ℕ) (hk : 1 ≤ k) :
    ((k - 1).factorial : ℚ) * ((k - 1).factorial : ℚ) / ((2 * k - 1).factorial : ℚ) =
      2 / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)) := by
  have hk0 : (k : ℚ) ≠ 0 := by positivity
  have hcb : (Nat.choose (2 * k) k : ℚ) * (k.factorial : ℚ) * (k.factorial : ℚ) =
      ((2 * k).factorial : ℚ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    rw [show 2 * k - k = k by omega] at h
    exact_mod_cast h
  have h2k : ((2 * k).factorial : ℚ) = (2 * k : ℚ) * ((2 * k - 1).factorial : ℚ) := by
    have h : 2 * k = (2 * k - 1) + 1 := by omega
    conv_lhs => rw [h, Nat.factorial_succ]
    push_cast [← h]; ring
  have hkfac : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
    have h : k = (k - 1) + 1 := by omega
    conv_lhs => rw [h, Nat.factorial_succ]
    push_cast [← h]; ring
  have hden1 : ((2 * k - 1).factorial : ℚ) ≠ 0 := by positivity
  have hden2 : (Nat.choose (2 * k) k : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show k ≤ 2 * k by omega)).ne'
  rw [div_eq_div_iff hden1 (mul_ne_zero hk0 hden2)]
  have hmul : (k : ℚ) * (((k - 1).factorial : ℚ) * ((k - 1).factorial : ℚ) *
      ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))) =
      (k : ℚ) * (2 * ((2 * k - 1).factorial : ℚ)) := by
    calc (k : ℚ) * (((k - 1).factorial : ℚ) * ((k - 1).factorial : ℚ) *
            ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)))
        = (Nat.choose (2 * k) k : ℚ) * ((k : ℚ) * ((k - 1).factorial : ℚ)) *
            ((k : ℚ) * ((k - 1).factorial : ℚ)) := by ring
      _ = (Nat.choose (2 * k) k : ℚ) * (k.factorial : ℚ) * (k.factorial : ℚ) := by rw [← hkfac]
      _ = ((2 * k).factorial : ℚ) := hcb
      _ = (k : ℚ) * (2 * ((2 * k - 1).factorial : ℚ)) := by rw [h2k]; ring
  exact mul_left_cancel₀ hk0 hmul

lemma fac_mul_pred_div_two_mul (k : ℕ) (hk : 1 ≤ k) :
    (k.factorial : ℚ) * ((k - 1).factorial : ℚ) / ((2 * k).factorial : ℚ) =
      1 / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)) := by
  have hk0 : (k : ℚ) ≠ 0 := by positivity
  have hcb : (Nat.choose (2 * k) k : ℚ) * (k.factorial : ℚ) * (k.factorial : ℚ) =
      ((2 * k).factorial : ℚ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    rw [show 2 * k - k = k by omega] at h
    exact_mod_cast h
  have hkfac : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
    have h : k = (k - 1) + 1 := by omega
    conv_lhs => rw [h, Nat.factorial_succ]
    push_cast [← h]; ring
  have hden1 : ((2 * k).factorial : ℚ) ≠ 0 := by positivity
  have hden2 : (Nat.choose (2 * k) k : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show k ≤ 2 * k by omega)).ne'
  rw [div_eq_div_iff hden1 (mul_ne_zero hk0 hden2)]
  calc (k.factorial : ℚ) * ((k - 1).factorial : ℚ) * ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))
      = (Nat.choose (2 * k) k : ℚ) * (k.factorial : ℚ) * ((k : ℚ) * ((k - 1).factorial : ℚ)) := by ring
    _ = (Nat.choose (2 * k) k : ℚ) * (k.factorial : ℚ) * (k.factorial : ℚ) := by rw [← hkfac]
    _ = 1 * ((2 * k).factorial : ℚ) := by rw [one_mul, hcb]

lemma prod_one_add_div (N k : ℕ) (hk : 1 ≤ k) :
    ((N.factorial : ℚ) * ((k - 1).factorial : ℚ)) / ((N + k).factorial : ℚ) =
      1 / (((N + 1 : ℚ) * ∏ m ∈ Icc 1 (k - 1), (1 + (N + 1 : ℚ) / (m : ℚ)))) := by
  have hprod : ∏ m ∈ Icc 1 (k - 1), (1 + (N + 1 : ℚ) / (m : ℚ)) =
      ((N + k).factorial : ℚ) / (((N + 1).factorial : ℚ) * ((k - 1).factorial : ℚ)) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    clear hk
    simp only [Nat.add_sub_cancel]
    induction j with
    | zero =>
      have hne : (((N + 1).factorial : ℕ) : ℚ) ≠ 0 := by positivity
      simp [hne]
    | succ j ih =>
      rw [show Icc 1 (j + 1) = insert (j + 1) (Icc 1 j) by ext x; simp; omega]
      rw [prod_insert (by simp), ih]
      have h1 : N + (j + 1 + 1) = (N + (j + 1)) + 1 := by omega
      rw [h1, Nat.factorial_succ (N + (j + 1)), Nat.factorial_succ j]
      push_cast
      have hj1 : ((j : ℚ) + 1) ≠ 0 := by positivity
      have hN1 : (((N + 1).factorial : ℕ) : ℚ) ≠ 0 := by positivity
      have hjf : ((j.factorial : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp
      ring
  rw [hprod]
  have hN1 : ((N + 1).factorial : ℚ) = (N + 1 : ℚ) * (N.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h1 : ((N + 1 : ℚ)) ≠ 0 := by positivity
  have h2 : ((N.factorial : ℕ) : ℚ) ≠ 0 := by positivity
  have h3 : (((k - 1).factorial : ℕ) : ℚ) ≠ 0 := by positivity
  have h4 : (((N + k).factorial : ℕ) : ℚ) ≠ 0 := by positivity
  rw [hN1]
  field_simp

/-- Explicit `c2` for `F s n 1`. -/
lemma F_n_1_c2 (s : ℚ) (n : ℕ) (hn : 1 ≤ n) :
    (F s n 1).c2 =
      1 / (n : ℚ) ^ 4 + s * H 1 (n - 1) / (n : ℚ) ^ 3 +
        s ^ 2 * ((H 1 (n - 1)) ^ 2 - H 2 (n - 1)) / (2 * (n : ℚ) ^ 2) := by
  unfold F U
  rw [show (1 : ℕ) - 1 = 0 by omega, prod_add_lin, show Icc 1 0 = ∅ by simp, prod_empty]
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have hnfac : ((n.factorial : ℕ) : ℚ) = (n : ℚ) * ((n - 1).factorial : ℚ) := by
    have h : n = (n - 1) + 1 := by omega
    conv_lhs => rw [h, Nat.factorial_succ]
    push_cast [← h]; ring
  have hfac0 : (((n - 1).factorial : ℕ) : ℚ) ≠ 0 := by positivity
  rw [show n + 1 - 1 = n by omega, hnfac]
  simp only [Jet3.mul_c0, Jet3.mul_c1, Jet3.mul_c2, Jet3.inv, Jet3.ofRat, Jet3.lin,
    Jet3.one_c0, Jet3.one_c1, Jet3.one_c2]
  field_simp
  ring

/-- Explicit `c2` for `2*(F 0 k k + G 0 (k+1) k) - (F (-1) k k + G (-1) (k+1) k)`. -/
lemma diag_c2_diff (k : ℕ) (hk : 1 ≤ k) :
    2 * (F 0 k k + G 0 (k + 1) k).c2 - (F (-1) k k + G (-1) (k + 1) k).c2 =
      (3 * (H 1 (k - 1)) ^ 2 + 4 * H 1 (k - 1) / (k : ℚ)) /
        ((k : ℚ) ^ 2 * (Nat.choose (2 * k) k : ℚ)) := by
  have hk0 : (k : ℚ) ≠ 0 := by positivity
  have hcb0 : (Nat.choose (2 * k) k : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show k ≤ 2 * k by omega)).ne'
  have hA := fac_sq_div_two_mul_sub_one k hk
  have hB := fac_mul_pred_div_two_mul k hk
  have h1 : k + k - 1 = 2 * k - 1 := by omega
  have h2 : k + 1 + k - 1 = 2 * k := by omega
  have h3 : (k + 1) - 1 = k := by omega
  have hH1 : H 1 k = H 1 (k - 1) + 1 / (k : ℚ) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp [H_succ]
  have hH2 : H 2 k = H 2 (k - 1) + 1 / (k : ℚ) ^ 2 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp [H_succ]
  unfold F G U
  simp only [h1, h2, h3, prod_add_lin]
  simp only [hH1, hH2, Jet3.add_c2,
    Jet3.mul_c0, Jet3.mul_c1, Jet3.mul_c2, Jet3.inv, Jet3.ofRat, Jet3.lin]
  have hden1 : ((2 * k - 1).factorial : ℚ) ≠ 0 := by positivity
  have hden2 : ((2 * k).factorial : ℚ) ≠ 0 := by positivity
  have hA' : ((k - 1).factorial : ℚ) * ((k - 1).factorial : ℚ) =
      2 * ((2 * k - 1).factorial : ℚ) / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)) := by
    rw [eq_div_iff (mul_ne_zero hk0 hcb0)]
    have := (div_eq_div_iff hden1 (mul_ne_zero hk0 hcb0)).mp hA
    linarith
  have hB' : (k.factorial : ℚ) * ((k - 1).factorial : ℚ) =
      ((2 * k).factorial : ℚ) / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)) := by
    rw [eq_div_iff (mul_ne_zero hk0 hcb0)]
    have := (div_eq_div_iff hden2 (mul_ne_zero hk0 hcb0)).mp hB
    linarith
  have hA_sq : ((k - 1).factorial : ℚ) ^ 2 =
      2 * ((2 * k - 1).factorial : ℚ) / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)) := by
    rw [sq]; exact hA'
  -- Substitute hA' and hB' after clearing denominators
  have hA'' : ((k - 1).factorial : ℚ) * ((k - 1).factorial : ℚ) *
      ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)) = 2 * ((2 * k - 1).factorial : ℚ) := by
    have := (div_eq_div_iff hden1 (mul_ne_zero hk0 hcb0)).mp hA; linarith
  have hB'' : (k.factorial : ℚ) * ((k - 1).factorial : ℚ) *
      ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)) = ((2 * k).factorial : ℚ) := by
    have := (div_eq_div_iff hden2 (mul_ne_zero hk0 hcb0)).mp hB; linarith
  have h2k_eq : ((2 * k).factorial : ℚ) = (2 * k : ℚ) * ((2 * k - 1).factorial : ℚ) := by
    have h : 2 * k = (2 * k - 1) + 1 := by omega
    conv_lhs => rw [h, Nat.factorial_succ]
    push_cast [← h]; ring
  have hkfac_eq : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
    have h : k = (k - 1) + 1 := by omega
    conv_lhs => rw [h, Nat.factorial_succ]
    push_cast [← h]; ring
  calc _ = ((k - 1).factorial : ℚ) * ((k - 1).factorial : ℚ) / ((2 * k - 1).factorial : ℚ) *
             (((H 1 (k - 1)) ^ 2 + 2 * H 1 (k - 1) / (k : ℚ)) / (k : ℚ)) +
           (k.factorial : ℚ) * ((k - 1).factorial : ℚ) / ((2 * k).factorial : ℚ) *
             (((H 1 (k - 1)) ^ 2) / (k : ℚ)) := by
        field_simp
        rw [h2k_eq, hkfac_eq]
        ring
    _ = 2 / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)) *
          (((H 1 (k - 1)) ^ 2 + 2 * H 1 (k - 1) / (k : ℚ)) / (k : ℚ)) +
        1 / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)) *
          (((H 1 (k - 1)) ^ 2) / (k : ℚ)) := by rw [hA, hB]
    _ = (3 * (H 1 (k - 1)) ^ 2 + 4 * H 1 (k - 1) / (k : ℚ)) /
          ((k : ℚ) ^ 2 * (Nat.choose (2 * k) k : ℚ)) := by field_simp; ring

/-- Explicit `c2` for `2 * G 0 (N + 1) k - G (-1) (N + 1) k`. -/
lemma tail_c2_diff (N k : ℕ) (hk : 1 ≤ k) :
    2 * (G 0 (N + 1) k).c2 - (G (-1) (N + 1) k).c2 =
      (((H 1 (k - 1)) ^ 2 - H 2 (k - 1)) / 2 - ((H 1 N) ^ 2 - H 2 N) / 2 -
        1 / (k : ℚ) ^ 2 + H 1 (k - 1) / (k : ℚ) + H 1 N * (H 1 (k - 1) - 1 / (k : ℚ))) /
        ((N + 1 : ℚ) * (k : ℚ) * ∏ m ∈ Icc 1 (k - 1), (1 + (N + 1 : ℚ) / (m : ℚ))) := by
  have hk0 : (k : ℚ) ≠ 0 := by positivity
  have hP := prod_one_add_div N k hk
  have h1 : N + 1 + k - 1 = N + k := by omega
  have h2 : (N + 1) - 1 = N := by omega
  unfold G U
  simp only [h1, h2, prod_add_lin]
  simp only [Jet3.mul_c0, Jet3.mul_c1, Jet3.mul_c2, Jet3.inv, Jet3.ofRat, Jet3.lin]
  have hden : ((N + k).factorial : ℚ) ≠ 0 := by positivity
  have hP_pos : (N + 1 : ℚ) * ∏ m ∈ Icc 1 (k - 1), (1 + (N + 1 : ℚ) / (m : ℚ)) ≠ 0 := by
    apply mul_ne_zero (by positivity)
    apply prod_ne_zero_iff.mpr
    intro m hm
    simp only [mem_Icc] at hm
    positivity
  calc _ = ((N.factorial : ℚ) * ((k - 1).factorial : ℚ)) / ((N + k).factorial : ℚ) *
             ((((H 1 (k - 1)) ^ 2 - H 2 (k - 1)) / 2 - ((H 1 N) ^ 2 - H 2 N) / 2 -
               1 / (k : ℚ) ^ 2 + H 1 (k - 1) / (k : ℚ) +
               H 1 N * (H 1 (k - 1) - 1 / (k : ℚ))) / (k : ℚ)) := by field_simp; ring
    _ = 1 / ((N + 1 : ℚ) * ∏ m ∈ Icc 1 (k - 1), (1 + (N + 1 : ℚ) / (m : ℚ))) *
          ((((H 1 (k - 1)) ^ 2 - H 2 (k - 1)) / 2 - ((H 1 N) ^ 2 - H 2 N) / 2 -
            1 / (k : ℚ) ^ 2 + H 1 (k - 1) / (k : ℚ) +
            H 1 N * (H 1 (k - 1) - 1 / (k : ℚ))) / (k : ℚ)) := by rw [hP]
    _ = _ := by field_simp

/-- Theorem 1.3: Exact Binomial-Free Master Identity for every `N : ℕ`. -/
theorem master_identity (N : ℕ) :
    ∑ k ∈ Icc 1 N, term k =
      ∑ n ∈ Icc 1 N, (1 / (n : ℚ) ^ 4 + H 1 (n - 1) / (n : ℚ) ^ 3 -
        ((H 1 (n - 1)) ^ 2 - H 2 (n - 1)) / (2 * (n : ℚ) ^ 2)) +
      (1 / (N + 1 : ℚ)) * ∑ k ∈ Icc 1 N,
        (((H 1 (k - 1)) ^ 2 - H 2 (k - 1)) / 2 - ((H 1 N) ^ 2 - H 2 N) / 2 -
          1 / (k : ℚ) ^ 2 + H 1 (k - 1) / (k : ℚ) + H 1 N * (H 1 (k - 1) - 1 / (k : ℚ))) /
          ((k : ℚ) * ∏ m ∈ Icc 1 (k - 1), (1 + (N + 1 : ℚ) / (m : ℚ))) := by
  have h0 := congrArg Jet3.c2 (wz_triangle 0 N)
  have h1 := congrArg Jet3.c2 (wz_triangle (-1) N)
  simp only [Jet3.sub_c2, Jet3.sum_c2] at h0 h1
  have hcomb : ∑ k ∈ Icc 1 N, (2 * (F 0 k k + G 0 (k + 1) k).c2 - (F (-1) k k + G (-1) (k + 1) k).c2) =
      ∑ n ∈ Icc 1 N, (2 * (F 0 n 1).c2 - (F (-1) n 1).c2) +
      ∑ k ∈ Icc 1 N, (2 * (G 0 (N + 1) k).c2 - (G (-1) (N + 1) k).c2) := by
    simp only [sum_sub_distrib, ← mul_sum]
    linarith
  have hLHS : ∑ k ∈ Icc 1 N, (2 * (F 0 k k + G 0 (k + 1) k).c2 - (F (-1) k k + G (-1) (k + 1) k).c2) =
      ∑ k ∈ Icc 1 N, term k := by
    apply sum_congr rfl
    intro k hk
    simp only [mem_Icc] at hk
    rw [diag_c2_diff k hk.1, term, H_one_eq_harmonic]
  have hMain : ∑ n ∈ Icc 1 N, (2 * (F 0 n 1).c2 - (F (-1) n 1).c2) =
      ∑ n ∈ Icc 1 N, (1 / (n : ℚ) ^ 4 + H 1 (n - 1) / (n : ℚ) ^ 3 -
        ((H 1 (n - 1)) ^ 2 - H 2 (n - 1)) / (2 * (n : ℚ) ^ 2)) := by
    apply sum_congr rfl
    intro n hn
    simp only [mem_Icc] at hn
    rw [F_n_1_c2 0 n hn.1, F_n_1_c2 (-1) n hn.1]
    ring
  have hTail : ∑ k ∈ Icc 1 N, (2 * (G 0 (N + 1) k).c2 - (G (-1) (N + 1) k).c2) =
      (1 / (N + 1 : ℚ)) * ∑ k ∈ Icc 1 N,
        (((H 1 (k - 1)) ^ 2 - H 2 (k - 1)) / 2 - ((H 1 N) ^ 2 - H 2 N) / 2 -
          1 / (k : ℚ) ^ 2 + H 1 (k - 1) / (k : ℚ) + H 1 N * (H 1 (k - 1) - 1 / (k : ℚ))) /
          ((k : ℚ) * ∏ m ∈ Icc 1 (k - 1), (1 + (N + 1 : ℚ) / (m : ℚ))) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    simp only [mem_Icc] at hk
    rw [tail_c2_diff N k hk.1]
    have hN1 : (N + 1 : ℚ) ≠ 0 := by positivity
    have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hP0 : ∏ m ∈ Icc 1 (k - 1), (1 + (N + 1 : ℚ) / (m : ℚ)) ≠ 0 := by
      apply prod_ne_zero_iff.mpr
      intro m hm
      simp only [mem_Icc] at hm
      have hm0 : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
      have hpos : (0 : ℚ) < 1 + (N + 1 : ℚ) / (m : ℚ) := by positivity
      exact hpos.ne'
    field_simp
  rw [← hLHS, hcomb, hMain, hTail]




open Finset BigOperators Filter Topology MeasureTheory

/-! ### Part (i): `HasSum (fun k => ((term (k + 1) : ℚ) : ℝ)) (Real.pi ^ 4 / 360)` -/

lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (N : ℕ) :
    ∑ k ∈ Icc 1 N, f k = ∑ k ∈ range N, f (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) by ext x; simp; omega]
    rw [sum_insert (by simp), ih, sum_range_succ, add_comm]

lemma H_nonneg (r n : ℕ) : (0 : ℚ) ≤ H r n := by
  unfold H
  apply sum_nonneg
  intro k _
  positivity

lemma H_mono (r : ℕ) {m n : ℕ} (h : m ≤ n) : H r m ≤ H r n := by
  unfold H
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx; simp only [mem_Icc] at hx ⊢; omega
  · intro x _ _; positivity

lemma H_one_sq_sub_H_two_nonneg (n : ℕ) : (0 : ℚ) ≤ (H 1 n) ^ 2 - H 2 n := by
  induction n with
  | zero => simp [H_zero]
  | succ n ih =>
    rw [H_succ, H_succ]
    have hH : (0 : ℚ) ≤ H 1 n := H_nonneg 1 n
    have hn : (0 : ℚ) ≤ 1 / ((n : ℚ) + 1) := by positivity
    have hn0 : ((n : ℚ) + 1) ≠ 0 := by positivity
    have hsq : (H 1 n + 1 / ((n : ℚ) + 1) ^ 1) ^ 2 - (H 2 n + 1 / ((n : ℚ) + 1) ^ 2) =
        ((H 1 n) ^ 2 - H 2 n) + 2 * H 1 n * (1 / ((n : ℚ) + 1)) := by
      field_simp; ring
    rw [hsq]
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℚ) ≤ 2) hH) hn]

lemma H_eq_sum_range (r n : ℕ) : H r n = ∑ k ∈ range n, (1 : ℚ) / ((k + 1 : ℚ) ^ r) := by
  induction n with
  | zero => simp [H_zero]
  | succ n ih => rw [H_succ, sum_range_succ, ih]

lemma H_one_le_one_add_log (n : ℕ) (hn : 1 ≤ n) : ((H 1 n : ℚ) : ℝ) ≤ 1 + Real.log (n : ℝ) := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp [H_succ, H_zero]
    · have hm1 : 1 ≤ m := by omega
      have ih' := ih hm1
      rw [H_succ]
      push_cast
      rw [pow_one]
      have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
      have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hlog : 1 / ((m : ℝ) + 1) ≤ Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hmpos hm1pos)
        rw [Real.log_div hmpos.ne' hm1pos.ne'] at h1
        have h2 : (m : ℝ) / ((m : ℝ) + 1) - 1 = -(1 / ((m : ℝ) + 1)) := by field_simp; ring
        linarith
      linarith

lemma H_two_le_two (n : ℕ) : ((H 2 n : ℚ) : ℝ) ≤ 2 := by
  have haux : ∀ m : ℕ, 1 ≤ m → ((H 2 m : ℚ) : ℝ) ≤ 2 - 1 / (m : ℝ) := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; simp [H_succ, H_zero]; norm_num
      · have hk1 : 1 ≤ k := by omega
        have ih' := ih hk1
        rw [H_succ]
        push_cast
        have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
        have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hstep : 1 / ((k : ℝ) + 1) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
          rw [div_sub_div _ _ hkpos.ne' hk1pos.ne']
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
  by_cases hn : n = 0
  · subst hn; simp [H_zero]
  · have := haux n (by omega)
    have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    linarith

/-- The remainder `R N` in `master_identity` tends to `0` as `N → ∞`. -/
lemma tendsto_remainder :
    Tendsto (fun N : ℕ =>
      (1 / ((N : ℝ) + 1)) * ∑ k ∈ Icc 1 N,
        (((((H 1 (k - 1)) ^ 2 - H 2 (k - 1)) / 2 - ((H 1 N) ^ 2 - H 2 N) / 2 -
          1 / (k : ℚ) ^ 2 + H 1 (k - 1) / (k : ℚ) + H 1 N * (H 1 (k - 1) - 1 / (k : ℚ)) : ℚ) : ℝ) /
          ((k : ℝ) * ∏ m ∈ Icc 1 (k - 1), (1 + ((N : ℝ) + 1) / (m : ℝ)))))
      atTop (nhds 0) := by
  have hbound : ∀ N : ℕ, 1 ≤ N →
      |(1 / ((N : ℝ) + 1)) * ∑ k ∈ Icc 1 N,
        (((((H 1 (k - 1)) ^ 2 - H 2 (k - 1)) / 2 - ((H 1 N) ^ 2 - H 2 N) / 2 -
          1 / (k : ℚ) ^ 2 + H 1 (k - 1) / (k : ℚ) + H 1 N * (H 1 (k - 1) - 1 / (k : ℚ)) : ℚ) : ℝ) /
          ((k : ℝ) * ∏ m ∈ Icc 1 (k - 1), (1 + ((N : ℝ) + 1) / (m : ℝ))))| ≤
      (3 * (1 + Real.log (N : ℝ)) ^ 2 + 5) * (1 + Real.log (N : ℝ)) / ((N : ℝ) + 1) := by
    intro N hN
    set L : ℝ := 1 + Real.log (N : ℝ)
    have hL1 : 1 ≤ L := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg this
      linarith
    have hL0 : 0 ≤ L := by linarith
    have hHN : ((H 1 N : ℚ) : ℝ) ≤ L := H_one_le_one_add_log N hN
    have hHN0 : (0 : ℝ) ≤ ((H 1 N : ℚ) : ℝ) := by exact_mod_cast H_nonneg 1 N
    have hH2N0 : (0 : ℝ) ≤ ((H 2 N : ℚ) : ℝ) := by exact_mod_cast H_nonneg 2 N
    have hH2N : ((H 2 N : ℚ) : ℝ) ≤ 2 := H_two_le_two N
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity)]
    have hsum_le : |∑ k ∈ Icc 1 N,
        (((((H 1 (k - 1)) ^ 2 - H 2 (k - 1)) / 2 - ((H 1 N) ^ 2 - H 2 N) / 2 -
          1 / (k : ℚ) ^ 2 + H 1 (k - 1) / (k : ℚ) + H 1 N * (H 1 (k - 1) - 1 / (k : ℚ)) : ℚ) : ℝ) /
          ((k : ℝ) * ∏ m ∈ Icc 1 (k - 1), (1 + ((N : ℝ) + 1) / (m : ℝ))))| ≤
        ∑ k ∈ Icc 1 N, (3 * L ^ 2 + 5) / (k : ℝ) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
      simp only [mem_Icc] at hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
      have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
      have hprod1 : (1 : ℝ) ≤ ∏ m ∈ Icc 1 (k - 1), (1 + ((N : ℝ) + 1) / (m : ℝ)) := by
        apply one_le_prod
        intro m hm; simp only [mem_Icc] at hm
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
        have : (0 : ℝ) ≤ ((N : ℝ) + 1) / (m : ℝ) := by positivity
        linarith
      have hden_pos : 0 < (k : ℝ) * ∏ m ∈ Icc 1 (k - 1), (1 + ((N : ℝ) + 1) / (m : ℝ)) := by
        positivity
      rw [abs_div, abs_of_pos hden_pos]
      have hHk : ((H 1 (k - 1) : ℚ) : ℝ) ≤ L :=
        (show ((H 1 (k - 1) : ℚ) : ℝ) ≤ ((H 1 N : ℚ) : ℝ) by
          exact_mod_cast H_mono 1 (by omega)).trans hHN
      have hHk0 : (0 : ℝ) ≤ ((H 1 (k - 1) : ℚ) : ℝ) := by exact_mod_cast H_nonneg 1 (k - 1)
      have hH2k0 : (0 : ℝ) ≤ ((H 2 (k - 1) : ℚ) : ℝ) := by exact_mod_cast H_nonneg 2 (k - 1)
      have hH2k : ((H 2 (k - 1) : ℚ) : ℝ) ≤ 2 := H_two_le_two (k - 1)
      have hinvk : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one hkpos]; exact hk1
      have hinvk2 : 1 / (k : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      have hnum : |((((H 1 (k - 1)) ^ 2 - H 2 (k - 1)) / 2 - ((H 1 N) ^ 2 - H 2 N) / 2 -
          1 / (k : ℚ) ^ 2 + H 1 (k - 1) / (k : ℚ) +
          H 1 N * (H 1 (k - 1) - 1 / (k : ℚ)) : ℚ) : ℝ)| ≤ 3 * L ^ 2 + 5 := by
        push_cast
        have hsq1_0 : 0 ≤ ((H 1 (k - 1) : ℚ) : ℝ) ^ 2 := sq_nonneg _
        have hsq2_0 : 0 ≤ ((H 1 N : ℚ) : ℝ) ^ 2 := sq_nonneg _
        have hprodH_0 : 0 ≤ ((H 1 N : ℚ) : ℝ) * ((H 1 (k - 1) : ℚ) : ℝ) := by positivity
        have hsq1 : ((H 1 (k - 1) : ℚ) : ℝ) ^ 2 ≤ L ^ 2 := by nlinarith
        have hsq2 : ((H 1 N : ℚ) : ℝ) ^ 2 ≤ L ^ 2 := by nlinarith
        have hprodH : ((H 1 N : ℚ) : ℝ) * ((H 1 (k - 1) : ℚ) : ℝ) ≤ L ^ 2 := by nlinarith
        have hHk_div0 : 0 ≤ ((H 1 (k - 1) : ℚ) : ℝ) / (k : ℝ) := by positivity
        have hHk_div : ((H 1 (k - 1) : ℚ) : ℝ) / (k : ℝ) ≤ L := by
          rw [div_le_iff₀ hkpos]; nlinarith
        have hHN_div0 : 0 ≤ ((H 1 N : ℚ) : ℝ) * (1 / (k : ℝ)) := by positivity
        have hHN_div : ((H 1 N : ℚ) : ℝ) * (1 / (k : ℝ)) ≤ L := by
          calc ((H 1 N : ℚ) : ℝ) * (1 / (k : ℝ)) ≤ L * 1 := by gcongr
            _ = L := mul_one L
        have hL_le : L ≤ L ^ 2 := by nlinarith
        have hinvk2_0 : 0 ≤ 1 / (k : ℝ) ^ 2 := by positivity
        have hexp : ((H 1 N : ℚ) : ℝ) * (((H 1 (k - 1) : ℚ) : ℝ) - 1 / (k : ℝ)) =
            ((H 1 N : ℚ) : ℝ) * ((H 1 (k - 1) : ℚ) : ℝ) - ((H 1 N : ℚ) : ℝ) * (1 / (k : ℝ)) := by ring
        rw [hexp, abs_le]
        constructor <;> linarith
      calc |((((H 1 (k - 1)) ^ 2 - H 2 (k - 1)) / 2 - ((H 1 N) ^ 2 - H 2 N) / 2 -
              1 / (k : ℚ) ^ 2 + H 1 (k - 1) / (k : ℚ) +
              H 1 N * (H 1 (k - 1) - 1 / (k : ℚ)) : ℚ) : ℝ)| /
              ((k : ℝ) * ∏ m ∈ Icc 1 (k - 1), (1 + ((N : ℝ) + 1) / (m : ℝ)))
          ≤ (3 * L ^ 2 + 5) / ((k : ℝ) * 1) := by
              apply div_le_div₀ (by positivity) hnum (by positivity)
              exact mul_le_mul_of_nonneg_left hprod1 hkpos.le
        _ = (3 * L ^ 2 + 5) / (k : ℝ) := by rw [mul_one]
    have hsum_eq : ∑ k ∈ Icc 1 N, (3 * L ^ 2 + 5) / (k : ℝ) =
        (3 * L ^ 2 + 5) * ((H 1 N : ℚ) : ℝ) := by
      unfold H; push_cast; rw [mul_sum]
      apply sum_congr rfl; intro k _; ring
    calc (1 / ((N : ℝ) + 1)) * |∑ k ∈ Icc 1 N, _|
        ≤ (1 / ((N : ℝ) + 1)) * ((3 * L ^ 2 + 5) * ((H 1 N : ℚ) : ℝ)) := by
            rw [← hsum_eq]
            exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ (1 / ((N : ℝ) + 1)) * ((3 * L ^ 2 + 5) * L) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left hHN (by positivity)
      _ = (3 * L ^ 2 + 5) * L / ((N : ℝ) + 1) := by ring
  have htend_log : ∀ m : ℕ, Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ m / ((N : ℝ) + 1))
      atTop (nhds 0) := by
    intro m
    have h := (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) (1 : ℝ) m one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, one_mul] using h
  have htend_rhs : Tendsto (fun N : ℕ =>
      (3 * (1 + Real.log (N : ℝ)) ^ 2 + 5) * (1 + Real.log (N : ℝ)) / ((N : ℝ) + 1))
      atTop (nhds 0) := by
    have h0 := htend_log 0
    have h1 := htend_log 1
    have h2 := htend_log 2
    have h3 := htend_log 3
    have hcomb : Tendsto (fun N : ℕ =>
        8 * ((Real.log (N : ℝ)) ^ 0 / ((N : ℝ) + 1)) +
        14 * ((Real.log (N : ℝ)) ^ 1 / ((N : ℝ) + 1)) +
        9 * ((Real.log (N : ℝ)) ^ 2 / ((N : ℝ) + 1)) +
        3 * ((Real.log (N : ℝ)) ^ 3 / ((N : ℝ) + 1))) atTop (nhds 0) := by
      simpa using (((h0.const_mul 8).add (h1.const_mul 14)).add (h2.const_mul 9)).add (h3.const_mul 3)
    refine hcomb.congr fun N => ?_
    ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero_norm' (eventually_atTop.mpr ⟨1, fun N hN => ?_⟩) htend_rhs
  simpa [Real.norm_eq_abs] using hbound N hN

lemma hasSum_zeta_two_succ : HasSum (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℝ) ^ 2)) (Real.pi ^ 2 / 6) := by
  have h := hasSum_zeta_two
  rw [← hasSum_nat_add_iff' 1] at h
  simpa [Nat.cast_add, Nat.cast_one] using h

lemma hasSum_zeta_four_succ : HasSum (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℝ) ^ 4)) (Real.pi ^ 4 / 90) := by
  have h := hasSum_zeta_four
  rw [← hasSum_nat_add_iff' 1] at h
  simpa [Nat.cast_add, Nat.cast_one] using h

lemma tendsto_H2 : Tendsto (fun N : ℕ => ((H 2 N : ℚ) : ℝ)) atTop (nhds (Real.pi ^ 2 / 6)) := by
  refine hasSum_zeta_two_succ.tendsto_sum_nat.congr fun N => ?_
  rw [H_eq_sum_range]; push_cast; rfl

lemma tendsto_H4 : Tendsto (fun N : ℕ => ((H 4 N : ℚ) : ℝ)) atTop (nhds (Real.pi ^ 4 / 90)) := by
  refine hasSum_zeta_four_succ.tendsto_sum_nat.congr fun N => ?_
  rw [H_eq_sum_range]; push_cast; rfl

/-- Partial-fraction identity for fixed `s ≥ 1`:
`∑_{m=1}^{s-1} 1/(m^2*(s-m)^2) = 2*H_2(s-1)/s^2 + 4*H_1(s-1)/s^3`. -/
lemma sum_inv_sq_mul_sub_sq (s : ℕ) (hs : 1 ≤ s) :
    ∑ m ∈ Icc 1 (s - 1), (1 : ℝ) / ((m : ℝ) ^ 2 * ((s - m : ℕ) : ℝ) ^ 2) =
      2 * ((H 2 (s - 1) : ℚ) : ℝ) / (s : ℝ) ^ 2 +
      4 * ((H 1 (s - 1) : ℚ) : ℝ) / (s : ℝ) ^ 3 := by
  have hs0 : (s : ℝ) ≠ 0 := by positivity
  have hterm' : ∀ m ∈ Icc 1 (s - 1),
      (1 : ℝ) / ((m : ℝ) ^ 2 * ((s - m : ℕ) : ℝ) ^ 2) =
        (1 / ((s : ℝ) ^ 2 * (m : ℝ) ^ 2) + 1 / ((s : ℝ) ^ 2 * ((s - m : ℕ) : ℝ) ^ 2)) +
        (2 / ((s : ℝ) ^ 3 * (m : ℝ)) + 2 / ((s : ℝ) ^ 3 * ((s - m : ℕ) : ℝ))) := by
    intro m hm
    simp only [mem_Icc] at hm
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have hsm0 : ((s - m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show s - m ≠ 0 by omega)
    have hadd : ((s - m : ℕ) : ℝ) = (s : ℝ) - (m : ℝ) := by
      have : (m : ℝ) + ((s - m : ℕ) : ℝ) = (s : ℝ) := by exact_mod_cast (show m + (s - m) = s by omega)
      linarith
    rw [hadd] at hsm0 ⊢
    field_simp
    ring
  rw [sum_congr rfl hterm']
  simp only [sum_add_distrib]
  have hrev : ∀ f : ℕ → ℝ, ∑ m ∈ Icc 1 (s - 1), f (s - m) = ∑ m ∈ Icc 1 (s - 1), f m := by
    intro f
    refine sum_bij (fun m _ => s - m) ?_ ?_ ?_ ?_
    · intro m hm; simp only [mem_Icc] at hm ⊢; omega
    · intro a ha b hb hab; simp only [mem_Icc] at ha hb; omega
    · intro b hb; refine ⟨s - b, ?_, ?_⟩ <;> (simp only [mem_Icc] at hb ⊢; omega)
    · intro m _; rfl
  rw [hrev (fun m => 1 / ((s : ℝ) ^ 2 * (m : ℝ) ^ 2)),
      hrev (fun m => 2 / ((s : ℝ) ^ 3 * (m : ℝ)))]
  unfold H; push_cast
  simp only [div_eq_mul_inv, mul_inv, ← mul_sum]
  ring

/-- Euler sum `∑_{n ≥ 1} H_1(n-1) / n^3 = π^4 / 360`. -/
lemma hasSum_euler_H1_div_cube :
    HasSum (fun n : ℕ => ((H 1 n : ℚ) : ℝ) / ((n + 1 : ℝ) ^ 3)) (Real.pi ^ 4 / 360) := by
  have hz2 := hasSum_zeta_two_succ
  have hH2_summ : Summable (fun n : ℕ => ((H 2 n : ℚ) : ℝ) / ((n + 1 : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun n => by
      have : (0 : ℝ) ≤ ((H 2 n : ℚ) : ℝ) := by exact_mod_cast H_nonneg 2 n
      positivity) (fun n => ?_) (hz2.summable.mul_left 2)
    have h2 := H_two_le_two n
    calc ((H 2 n : ℚ) : ℝ) / ((n + 1 : ℝ) ^ 2) ≤ 2 / ((n + 1 : ℝ) ^ 2) := by gcongr
      _ = 2 * (1 / ((n + 1 : ℝ) ^ 2)) := by ring
  have hH1_summ : Summable (fun n : ℕ => ((H 1 n : ℚ) : ℝ) / ((n + 1 : ℝ) ^ 3)) := by
    refine Summable.of_nonneg_of_le (fun n => by
      have : (0 : ℝ) ≤ ((H 1 n : ℚ) : ℝ) := by exact_mod_cast H_nonneg 1 n
      positivity) (fun n => ?_) hz2.summable
    have hHn : ((H 1 n : ℚ) : ℝ) ≤ (n + 1 : ℝ) := by
      have : H 1 n ≤ (n : ℚ) := by
        unfold H
        calc ∑ k ∈ Icc 1 n, (1 : ℚ) / (k : ℚ) ^ 1
            ≤ ∑ _k ∈ Icc 1 n, (1 : ℚ) := by
              apply sum_le_sum; intro k hk; simp only [mem_Icc] at hk
              rw [pow_one, div_le_one (by exact_mod_cast (show 0 < k by omega))]
              exact_mod_cast hk.1
          _ = (n : ℚ) := by simp
      have : ((H 1 n : ℚ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hfin1 : ∀ N : ℕ, ((H 2 N : ℚ) : ℝ) ^ 2 =
      ((H 4 N : ℚ) : ℝ) + 2 * ∑ n ∈ range N, ((H 2 n : ℚ) : ℝ) / ((n + 1 : ℝ) ^ 2) := by
    intro N
    induction N with
    | zero => simp [H_zero]
    | succ N ih =>
      rw [sum_range_succ, H_succ, H_succ]
      push_cast
      have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
      have hsq : (((H 2 N : ℚ) : ℝ) + 1 / ((N : ℝ) + 1) ^ 2) ^ 2 =
          ((H 2 N : ℚ) : ℝ) ^ 2 + 2 * (((H 2 N : ℚ) : ℝ) / ((N : ℝ) + 1) ^ 2) +
          1 / ((N : ℝ) + 1) ^ 4 := by field_simp; ring
      linarith
  have hid1 : (Real.pi ^ 2 / 6) ^ 2 =
      Real.pi ^ 4 / 90 + 2 * ∑' n : ℕ, ((H 2 n : ℚ) : ℝ) / ((n + 1 : ℝ) ^ 2) := by
    have hL : Tendsto (fun N : ℕ => ((H 2 N : ℚ) : ℝ) ^ 2) atTop (nhds ((Real.pi ^ 2 / 6) ^ 2)) :=
      tendsto_H2.pow 2
    have hR : Tendsto (fun N : ℕ =>
        ((H 4 N : ℚ) : ℝ) + 2 * ∑ n ∈ range N, ((H 2 n : ℚ) : ℝ) / ((n + 1 : ℝ) ^ 2))
        atTop (nhds (Real.pi ^ 4 / 90 + 2 * ∑' n : ℕ, ((H 2 n : ℚ) : ℝ) / ((n + 1 : ℝ) ^ 2))) :=
      tendsto_H4.add (hH2_summ.hasSum.tendsto_sum_nat.const_mul 2)
    exact tendsto_nhds_unique (hL.congr hfin1) hR
  have hdiag : ∀ M : ℕ,
      ((H 2 M : ℚ) : ℝ) ^ 2 ≤
        ∑ s ∈ range (2 * M), (2 * ((H 2 s : ℚ) : ℝ) / ((s + 1 : ℝ) ^ 2) +
          4 * ((H 1 s : ℚ) : ℝ) / ((s + 1 : ℝ) ^ 3)) ∧
      ∑ s ∈ range (2 * M), (2 * ((H 2 s : ℚ) : ℝ) / ((s + 1 : ℝ) ^ 2) +
          4 * ((H 1 s : ℚ) : ℝ) / ((s + 1 : ℝ) ^ 3)) ≤
        ((H 2 (2 * M) : ℚ) : ℝ) ^ 2 := by
    intro M
    let T : Finset (ℕ × ℕ) := (Icc 1 (2 * M) ×ˢ Icc 1 (2 * M)).filter (fun p => p.1 + p.2 ≤ 2 * M)
    have hmid : ∑ s ∈ range (2 * M), (2 * ((H 2 s : ℚ) : ℝ) / ((s + 1 : ℝ) ^ 2) +
        4 * ((H 1 s : ℚ) : ℝ) / ((s + 1 : ℝ) ^ 3)) =
        ∑ p ∈ T, (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) := by
      have h1 : ∑ s ∈ range (2 * M), (2 * ((H 2 s : ℚ) : ℝ) / ((s + 1 : ℝ) ^ 2) +
          4 * ((H 1 s : ℚ) : ℝ) / ((s + 1 : ℝ) ^ 3)) =
          ∑ s ∈ Icc 1 (2 * M), ∑ m ∈ Icc 1 (s - 1),
            (1 : ℝ) / ((m : ℝ) ^ 2 * ((s - m : ℕ) : ℝ) ^ 2) := by
        rw [sum_Icc_one_eq_sum_range]
        apply sum_congr rfl
        intro s _
        have := sum_inv_sq_mul_sub_sq (s + 1) (by omega)
        simpa [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using this.symm
      rw [h1, sum_sigma']
      refine sum_bij (fun p _ => (p.2, p.1 - p.2)) ?_ ?_ ?_ ?_
      · intro ⟨s, m⟩ hp
        simp only [mem_sigma, mem_Icc] at hp
        simp only [T, mem_filter, mem_product, mem_Icc]
        omega
      · intro ⟨s1, m1⟩ h1 ⟨s2, m2⟩ h2 heq
        simp only [mem_sigma, mem_Icc] at h1 h2
        simp only [Prod.mk.injEq] at heq
        have hm : m1 = m2 := heq.1
        have hs : s1 = s2 := by omega
        subst hm; subst hs; rfl
      · intro ⟨m, n⟩ hp
        simp only [T, mem_filter, mem_product, mem_Icc] at hp
        refine ⟨⟨m + n, m⟩, ?_, ?_⟩
        · simp only [mem_sigma, mem_Icc]; omega
        · simp
      · intro ⟨s, m⟩ _; rfl
    have hsq_eq : ∀ K : ℕ, ((H 2 K : ℚ) : ℝ) ^ 2 =
        ∑ p ∈ Icc 1 K ×ˢ Icc 1 K, (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) := by
      intro K
      rw [sum_product, sq]
      unfold H; push_cast
      rw [sum_mul]
      apply sum_congr rfl; intro i _
      rw [mul_sum]
      apply sum_congr rfl; intro j _; ring
    rw [hmid, hsq_eq M, hsq_eq (2 * M)]
    constructor
    · apply sum_le_sum_of_subset_of_nonneg
      · intro ⟨m, n⟩ h; simp only [T, mem_filter, mem_product, mem_Icc] at h ⊢; omega
      · intro _ _ _; positivity
    · apply sum_le_sum_of_subset_of_nonneg
      · intro p hp; exact (mem_filter.mp hp).1
      · intro _ _ _; positivity
  have hid2 : 2 * (∑' n : ℕ, ((H 2 n : ℚ) : ℝ) / ((n + 1 : ℝ) ^ 2)) +
      4 * (∑' n : ℕ, ((H 1 n : ℚ) : ℝ) / ((n + 1 : ℝ) ^ 3)) = (Real.pi ^ 2 / 6) ^ 2 := by
    have hL : Tendsto (fun M : ℕ => ((H 2 M : ℚ) : ℝ) ^ 2) atTop (nhds ((Real.pi ^ 2 / 6) ^ 2)) :=
      tendsto_H2.pow 2
    have hU : Tendsto (fun M : ℕ => ((H 2 (2 * M) : ℚ) : ℝ) ^ 2) atTop (nhds ((Real.pi ^ 2 / 6) ^ 2)) :=
      (tendsto_H2.comp (tendsto_atTop_atTop_of_monotone (fun a b hab => by omega)
        (fun b => ⟨b, by omega⟩))).pow 2
    have hM_sq : Tendsto (fun M : ℕ =>
        ∑ s ∈ range (2 * M), (2 * ((H 2 s : ℚ) : ℝ) / ((s + 1 : ℝ) ^ 2) +
          4 * ((H 1 s : ℚ) : ℝ) / ((s + 1 : ℝ) ^ 3)))
        atTop (nhds ((Real.pi ^ 2 / 6) ^ 2)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hL hU (fun M => (hdiag M).1) (fun M => (hdiag M).2)
    have hM_sum : Tendsto (fun M : ℕ =>
        ∑ s ∈ range (2 * M), (2 * ((H 2 s : ℚ) : ℝ) / ((s + 1 : ℝ) ^ 2) +
          4 * ((H 1 s : ℚ) : ℝ) / ((s + 1 : ℝ) ^ 3)))
        atTop (nhds (2 * (∑' n : ℕ, ((H 2 n : ℚ) : ℝ) / ((n + 1 : ℝ) ^ 2)) +
          4 * (∑' n : ℕ, ((H 1 n : ℚ) : ℝ) / ((n + 1 : ℝ) ^ 3)))) := by
      have hfull : Tendsto (fun N : ℕ =>
          ∑ s ∈ range N, (2 * ((H 2 s : ℚ) : ℝ) / ((s + 1 : ℝ) ^ 2) +
            4 * ((H 1 s : ℚ) : ℝ) / ((s + 1 : ℝ) ^ 3)))
          atTop (nhds (2 * (∑' n : ℕ, ((H 2 n : ℚ) : ℝ) / ((n + 1 : ℝ) ^ 2)) +
            4 * (∑' n : ℕ, ((H 1 n : ℚ) : ℝ) / ((n + 1 : ℝ) ^ 3)))) := by
        have h := ((hH2_summ.hasSum.mul_left 2).add (hH1_summ.hasSum.mul_left 4)).tendsto_sum_nat
        refine h.congr fun N => ?_
        apply sum_congr rfl; intro s _; ring
      exact hfull.comp (tendsto_atTop_atTop_of_monotone (fun a b hab => by omega)
        (fun b => ⟨b, by omega⟩))
    exact tendsto_nhds_unique hM_sum hM_sq
  have htsum : ∑' n : ℕ, ((H 1 n : ℚ) : ℝ) / ((n + 1 : ℝ) ^ 3) = Real.pi ^ 4 / 360 := by
    linarith
  rw [← htsum]
  exact hH1_summ.hasSum

/-- Finite identity for Cauchy product of `(-log(1-x))` with itself. -/
lemma sum_inv_mul_sub (n : ℕ) (hn : 1 ≤ n) :
    ∑ a ∈ range n, (1 : ℝ) / (((a + 1 : ℝ)) * ((n - a : ℕ) : ℝ)) =
      2 * ((H 1 n : ℚ) : ℝ) / ((n + 1 : ℝ)) := by
  have h1 : ∀ a ∈ range n, (1 : ℝ) / (((a + 1 : ℝ)) * ((n - a : ℕ) : ℝ)) =
      (1 / ((n + 1 : ℝ))) * (1 / ((a + 1 : ℝ)) + 1 / ((n - a : ℕ) : ℝ)) := by
    intro a ha; simp only [mem_range] at ha
    have ha0 : (a + 1 : ℝ) ≠ 0 := by positivity
    have hna0 : ((n - a : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - a ≠ 0 by omega)
    have hsum : (a + 1 : ℝ) + ((n - a : ℕ) : ℝ) = (n + 1 : ℝ) := by
      exact_mod_cast (show (a + 1) + (n - a) = n + 1 by omega)
    field_simp
    linarith
  rw [sum_congr rfl h1, ← mul_sum, sum_add_distrib]
  have hrev : ∑ a ∈ range n, (1 : ℝ) / ((n - a : ℕ) : ℝ) =
      ∑ a ∈ range n, (1 : ℝ) / ((a + 1 : ℝ)) := by
    refine sum_bij (fun a _ => n - 1 - a) ?_ ?_ ?_ ?_
    · intro a ha; simp only [mem_range] at ha ⊢; omega
    · intro a ha b hb hab; simp only [mem_range] at ha hb; omega
    · intro b hb; refine ⟨n - 1 - b, ?_, ?_⟩ <;> (simp only [mem_range] at hb ⊢; omega)
    · intro a ha; simp only [mem_range] at ha
      congr 2; exact_mod_cast (show n - a = (n - 1 - a) + 1 by omega)
  rw [hrev, H_eq_sum_range]; push_cast; simp only [pow_one]; ring

/-- Finite identity: `∑_{k=1}^n H_1(k-1) / k = ((H_1(n))^2 - H_2(n)) / 2`. -/
lemma sum_H1_div (n : ℕ) :
    ∑ k ∈ range n, ((H 1 k : ℚ) : ℝ) / ((k + 1 : ℝ)) =
      ((((H 1 n) ^ 2 - H 2 n : ℚ) : ℝ)) / 2 := by
  induction n with
  | zero => simp [H_zero]
  | succ n ih =>
    rw [sum_range_succ, ih, H_succ, H_succ]; push_cast
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp; ring

/-- Finite identity for Cauchy product of `(-log(1-x))^2/2` with `-log(1-x)`. -/
lemma sum_H1_div_mul_sub (n : ℕ) :
    ∑ j ∈ range n, (((H 1 j : ℚ) : ℝ) / ((j + 1 : ℝ))) * (1 / ((n - j : ℕ) : ℝ)) =
      3 * ((((H 1 n) ^ 2 - H 2 n : ℚ) : ℝ)) / (2 * ((n + 1 : ℝ))) := by
  have hsplit : ∀ j ∈ range n,
      (((H 1 j : ℚ) : ℝ) / ((j + 1 : ℝ))) * (1 / ((n - j : ℕ) : ℝ)) =
        (1 / ((n + 1 : ℝ))) * (((H 1 j : ℚ) : ℝ) / ((j + 1 : ℝ)) +
          ((H 1 j : ℚ) : ℝ) / ((n - j : ℕ) : ℝ)) := by
    intro j hj; simp only [mem_range] at hj
    have hj0 : (j + 1 : ℝ) ≠ 0 := by positivity
    have hnj0 : ((n - j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - j ≠ 0 by omega)
    have hsum : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := by
      have : (j : ℝ) + ((n - j : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast (show j + (n - j) = n by omega)
      linarith
    rw [hsum] at hnj0 ⊢
    field_simp; ring
  rw [sum_congr rfl hsplit, ← mul_sum, sum_add_distrib, sum_H1_div]
  have hsecond : ∑ j ∈ range n, ((H 1 j : ℚ) : ℝ) / ((n - j : ℕ) : ℝ) =
      (((H 1 n) ^ 2 - H 2 n : ℚ) : ℝ) := by
    have hexp : ∑ j ∈ range n, ((H 1 j : ℚ) : ℝ) / ((n - j : ℕ) : ℝ) =
        ∑ s ∈ range n, ∑ a ∈ range s, (1 : ℝ) / (((a + 1 : ℝ)) * ((s - a : ℕ) : ℝ)) := by
      have hL : ∑ j ∈ range n, ((H 1 j : ℚ) : ℝ) / ((n - j : ℕ) : ℝ) =
          ∑ p ∈ (range n).sigma (fun j => range j),
            (1 : ℝ) / (((p.2 + 1 : ℝ)) * ((n - p.1 : ℕ) : ℝ)) := by
        rw [← sum_sigma' (range n) (fun j => range j) (fun j a =>
          (1 : ℝ) / (((a + 1 : ℝ)) * ((n - j : ℕ) : ℝ)))]
        apply sum_congr rfl; intro j _
        rw [H_eq_sum_range]; push_cast; simp only [pow_one, sum_div]
        apply sum_congr rfl; intro a _; rw [div_div]
      have hR : ∑ s ∈ range n, ∑ a ∈ range s, (1 : ℝ) / (((a + 1 : ℝ)) * ((s - a : ℕ) : ℝ)) =
          ∑ p ∈ (range n).sigma (fun s => range s),
            (1 : ℝ) / (((p.2 + 1 : ℝ)) * ((p.1 - p.2 : ℕ) : ℝ)) := by
        rw [sum_sigma']
      rw [hL, hR]
      refine sum_bij (fun p _ => ⟨n - 1 - p.1 + p.2 + 1, p.2⟩) ?_ ?_ ?_ ?_
      · intro ⟨j, a⟩ hp; simp only [mem_sigma, mem_range] at hp ⊢; omega
      · intro ⟨j1, a1⟩ h1 ⟨j2, a2⟩ h2 heq
        simp only [mem_sigma, mem_range] at h1 h2
        simp only [Sigma.mk.injEq] at heq
        obtain ⟨h1', h2'⟩ := heq
        have ha : a1 = a2 := eq_of_heq h2'
        subst ha; congr 1; omega
      · intro ⟨s, a⟩ hp; simp only [mem_sigma, mem_range] at hp
        refine ⟨⟨n - 1 - (s - 1 - a), a⟩, ?_, ?_⟩
        · simp only [mem_sigma, mem_range]; omega
        · ext <;> simp; omega
      · intro ⟨j, a⟩ hp; simp only [mem_sigma, mem_range] at hp
        congr 3; exact_mod_cast (show n - j = n - 1 - j + a + 1 - a by omega)
    rw [hexp]
    have hterm : ∀ s ∈ range n,
        ∑ a ∈ range s, (1 : ℝ) / (((a + 1 : ℝ)) * ((s - a : ℕ) : ℝ)) =
          2 * ((H 1 s : ℚ) : ℝ) / ((s + 1 : ℝ)) := by
      intro s _
      by_cases hs : s = 0
      · subst hs; simp [H_zero]
      · exact sum_inv_mul_sub s (by omega)
    rw [sum_congr rfl hterm]
    have h2 : ∑ s ∈ range n, 2 * ((H 1 s : ℚ) : ℝ) / ((s + 1 : ℝ)) =
        2 * ∑ s ∈ range n, ((H 1 s : ℚ) : ℝ) / ((s + 1 : ℝ)) := by
      rw [mul_sum]; apply sum_congr rfl; intro s _; ring
    rw [h2, sum_H1_div]; ring
  rw [hsecond]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp; ring

/-- Cauchy product helper for nonnegative summable real series. -/
lemma hasSum_cauchy_of_nonneg {f g : ℕ → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) (hf0 : ∀ n, 0 ≤ f n) (hg0 : ∀ n, 0 ≤ g n) :
    HasSum (fun n : ℕ => ∑ p ∈ antidiagonal n, f p.1 * g p.2) (a * b) := by
  have hmul : Summable (fun p : ℕ × ℕ => f p.1 * g p.2) :=
    Summable.mul_of_nonneg hf.summable hg.summable hf0 hg0
  have hsumm : Summable (fun n : ℕ => ∑ p ∈ antidiagonal n, f p.1 * g p.2) :=
    summable_sum_mul_antidiagonal_of_summable_mul hmul
  have htsum : ∑' n : ℕ, ∑ p ∈ antidiagonal n, f p.1 * g p.2 = a * b := by
    rw [← hf.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg.summable hmul,
        hf.tsum_eq, hg.tsum_eq]
  rw [← htsum]
  exact hsumm.hasSum

/-- Power series for `(-log(1-x))^3 / (6 * x)` on `(0, 1)`. -/
lemma hasSum_neg_log_cube_div_six_x {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasSum (fun n : ℕ => (((H 1 n) ^ 2 - H 2 n : ℚ) : ℝ) / (2 * ((n + 1 : ℝ))) * x ^ n)
      ((-Real.log (1 - x)) ^ 3 / (6 * x)) := by
  have habs : |x| < 1 := by rw [abs_of_pos hx0]; exact hx1
  have hL1 : HasSum (fun k : ℕ => x ^ (k + 1) / ((k + 1 : ℝ))) (-Real.log (1 - x)) := by
    have h := Real.hasSum_pow_div_log_of_abs_lt_one habs
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hL1_nn : ∀ k : ℕ, 0 ≤ x ^ (k + 1) / ((k + 1 : ℝ)) := fun k => by positivity
  have hL2 : HasSum (fun n : ℕ => ((H 1 n : ℚ) : ℝ) / ((n + 1 : ℝ)) * x ^ (n + 1))
      ((-Real.log (1 - x)) ^ 2 / 2) := by
    have hmul := hasSum_cauchy_of_nonneg hL1 hL1 hL1_nn hL1_nn
    have hcoeff : ∀ n : ℕ,
        ∑ p ∈ antidiagonal n, (x ^ (p.1 + 1) / ((p.1 + 1 : ℝ))) *
          (x ^ (p.2 + 1) / ((p.2 + 1 : ℝ))) =
          2 * (((H 1 (n + 1) : ℚ) : ℝ) / ((n + 2 : ℝ)) * x ^ (n + 2)) := by
      intro n
      rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
        (x ^ (a + 1) / ((a + 1 : ℝ))) * (x ^ (b + 1) / ((b + 1 : ℝ))))]
      have hfact : ∑ a ∈ range n.succ, (x ^ (a + 1) / ((a + 1 : ℝ))) *
          (x ^ (n - a + 1) / (((n - a : ℕ) : ℝ) + 1)) =
          (∑ a ∈ range (n + 1), (1 : ℝ) / (((a + 1 : ℝ)) * (((n + 1 - a : ℕ) : ℝ)))) *
            x ^ (n + 2) := by
        rw [sum_mul]
        apply sum_congr rfl; intro a ha; simp only [mem_range] at ha
        have hpow : x ^ (a + 1) * x ^ (n - a + 1) = x ^ (n + 2) := by
          rw [← pow_add]; congr 1; omega
        have hsub : ((n + 1 - a : ℕ) : ℝ) = ((n - a : ℕ) : ℝ) + 1 := by
          exact_mod_cast (show n + 1 - a = (n - a) + 1 by omega)
        have ha0 : ((a : ℝ) + 1) ≠ 0 := by positivity
        have hna0 : (((n - a : ℕ) : ℝ) + 1) ≠ 0 := by positivity
        rw [hsub, ← hpow]; field_simp
      rw [hfact, sum_inv_mul_sub (n + 1) (by omega)]
      push_cast; ring
    have hdiv := ((hmul.congr_fun (fun n => (hcoeff n).symm)).div_const 2)
    have hdiv' : HasSum (fun n : ℕ => ((H 1 (n + 1) : ℚ) : ℝ) / (((n : ℝ) + 1 + 1)) * x ^ (n + 1 + 1))
        ((-Real.log (1 - x)) ^ 2 / 2) := by
      refine (hdiv.congr_fun fun n => ?_).trans_eq (by ring)
      have : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
      rw [this]; ring
    rw [← hasSum_nat_add_iff' 1]
    simpa [H_zero, Nat.cast_add, Nat.cast_one] using hdiv'
  have hL2_nn : ∀ n : ℕ, 0 ≤ ((H 1 n : ℚ) : ℝ) / ((n + 1 : ℝ)) * x ^ (n + 1) := fun n => by
    have : (0 : ℝ) ≤ ((H 1 n : ℚ) : ℝ) := by exact_mod_cast H_nonneg 1 n
    positivity
  have hL3 : HasSum (fun n : ℕ => (((H 1 n) ^ 2 - H 2 n : ℚ) : ℝ) / (2 * ((n + 1 : ℝ))) * x ^ (n + 1))
      ((-Real.log (1 - x)) ^ 3 / 6) := by
    have hmul := hasSum_cauchy_of_nonneg hL2 hL1 hL2_nn hL1_nn
    have hcoeff : ∀ n : ℕ,
        ∑ p ∈ antidiagonal n, (((H 1 p.1 : ℚ) : ℝ) / ((p.1 + 1 : ℝ)) * x ^ (p.1 + 1)) *
          (x ^ (p.2 + 1) / ((p.2 + 1 : ℝ))) =
          3 * ((((H 1 (n + 1)) ^ 2 - H 2 (n + 1) : ℚ) : ℝ) / (2 * ((n + 2 : ℝ))) * x ^ (n + 2)) := by
      intro n
      rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun j b =>
        (((H 1 j : ℚ) : ℝ) / ((j + 1 : ℝ)) * x ^ (j + 1)) * (x ^ (b + 1) / ((b + 1 : ℝ))))]
      have hfact : ∑ j ∈ range n.succ, (((H 1 j : ℚ) : ℝ) / ((j + 1 : ℝ)) * x ^ (j + 1)) *
          (x ^ (n - j + 1) / (((n - j : ℕ) : ℝ) + 1)) =
          (∑ j ∈ range (n + 1), (((H 1 j : ℚ) : ℝ) / ((j + 1 : ℝ))) *
            (1 / (((n + 1 - j : ℕ) : ℝ)))) * x ^ (n + 2) := by
        rw [sum_mul]
        apply sum_congr rfl; intro j hj; simp only [mem_range] at hj
        have hpow : x ^ (j + 1) * x ^ (n - j + 1) = x ^ (n + 2) := by
          rw [← pow_add]; congr 1; omega
        have hsub : ((n + 1 - j : ℕ) : ℝ) = ((n - j : ℕ) : ℝ) + 1 := by
          exact_mod_cast (show n + 1 - j = (n - j) + 1 by omega)
        have hj0 : ((j : ℝ) + 1) ≠ 0 := by positivity
        have hnj0 : (((n - j : ℕ) : ℝ) + 1) ≠ 0 := by positivity
        rw [hsub, ← hpow]; field_simp
      rw [hfact, sum_H1_div_mul_sub (n + 1)]
      push_cast; ring
    have hdiv := (hmul.congr_fun (fun n => (hcoeff n).symm)).div_const 3
    have hdiv' : HasSum (fun n : ℕ =>
        (((H 1 (n + 1)) ^ 2 - H 2 (n + 1) : ℚ) : ℝ) / (2 * ((n : ℝ) + 1 + 1)) * x ^ (n + 1 + 1))
        ((-Real.log (1 - x)) ^ 3 / 6) := by
      refine (hdiv.congr_fun fun n => ?_).trans_eq (by ring)
      have : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
      rw [this]; ring
    rw [← hasSum_nat_add_iff' 1]
    simpa [H_zero, Nat.cast_add, Nat.cast_one] using hdiv'
  have hdivx := hL3.div_const x
  refine (hdivx.congr_fun fun n => ?_).trans_eq (by ring)
  simp only [pow_succ]; field_simp [hx0.ne']

/-- Integral `∫⁻ u in Ioo 0 1, ENNReal.ofReal ((-log u)^3 / 6 * u^m) = ENNReal.ofReal (1/(m+1)^4)`. -/
lemma lintegral_neg_log_cube_mul_pow (m : ℕ) :
    ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((-Real.log u) ^ 3 / 6 * u ^ m) =
      ENNReal.ofReal (1 / ((m + 1 : ℝ) ^ 4)) := by
  set c : ℝ := (m : ℝ) + 1
  have hc : 0 < c := by positivity
  let F : ℝ → ℝ := fun u =>
    (u ^ (m + 1) / (6 * c)) *
      ((-Real.log u) ^ 3 + 3 * (-Real.log u) ^ 2 / c + 6 * (-Real.log u) / c ^ 2 + 6 / c ^ 3)
  have hderiv : ∀ u : ℝ, 0 < u →
      HasDerivAt F ((-Real.log u) ^ 3 / 6 * u ^ m) u := by
    intro u hu
    have hlog : HasDerivAt (fun t => -Real.log t) (-(u⁻¹)) u := (Real.hasDerivAt_log hu.ne').neg
    have hpow : HasDerivAt (fun t => t ^ (m + 1) / (6 * c))
        (((m + 1 : ℕ) : ℝ) * u ^ m / (6 * c)) u :=
      (hasDerivAt_pow (m + 1) u).div_const (6 * c)
    have hpoly : HasDerivAt (fun t =>
        (-Real.log t) ^ 3 + 3 * (-Real.log t) ^ 2 / c + 6 * (-Real.log t) / c ^ 2 + 6 / c ^ 3)
        (3 * (-Real.log u) ^ 2 * (-(u⁻¹)) +
         3 * (2 * (-Real.log u) ^ 1 * (-(u⁻¹))) / c +
         6 * (-(u⁻¹)) / c ^ 2 + 0) u :=
      (((hlog.pow 3).add (((hlog.pow 2).const_mul 3).div_const c)).add
        ((hlog.const_mul 6).div_const (c ^ 2))).add (hasDerivAt_const u (6 / c ^ 3))
    have hmul : HasDerivAt F _ u := hpow.mul hpoly
    convert hmul using 1
    have hu0 : u ≠ 0 := hu.ne'
    have hc0 : c ≠ 0 := hc.ne'
    have hcm : ((m + 1 : ℕ) : ℝ) = c := by push_cast; rfl
    rw [hcm, pow_succ, pow_one]
    field_simp
    ring
  have hint_a : ∀ a : ℝ, 0 < a → a < 1 →
      ∫ u in Set.Ioo a 1, (-Real.log u) ^ 3 / 6 * u ^ m = F 1 - F a := by
    intro a ha0 ha1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha1.le]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro u hu
      rw [Set.uIcc_of_le ha1.le] at hu
      exact hderiv u (lt_of_lt_of_le ha0 hu.1)
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le ha1.le]
      intro u hu
      have hu0 : 0 < u := lt_of_lt_of_le ha0 hu.1
      exact (((Real.continuousAt_log hu0.ne').neg.pow 3).div_const 6 |>.mul
        (continuous_pow m).continuousAt).continuousWithinAt
  have hF1 : F 1 = 1 / c ^ 4 := by
    simp only [F, Real.log_one, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_div, add_zero, zero_add, one_pow]
    field_simp [hc.ne']
  have hF_lim : Tendsto (fun n : ℕ => F (1 / ((n : ℝ) + 2))) atTop (nhds 0) := by
    have htend : ∀ k : ℕ, Tendsto (fun n : ℕ =>
        (1 / ((n : ℝ) + 2)) ^ (m + 1) * (-Real.log (1 / ((n : ℝ) + 2))) ^ k) atTop (nhds 0) := by
      intro k
      have hlog : ∀ n : ℕ, -Real.log (1 / ((n : ℝ) + 2)) = Real.log ((n : ℝ) + 2) := by
        intro n; rw [one_div, Real.log_inv, neg_neg]
      have h0 : Tendsto (fun n : ℕ => (Real.log ((n : ℝ) + 2)) ^ k / ((n : ℝ) + 2)) atTop (nhds 0) := by
        have h := (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) (0 : ℝ) k one_ne_zero).comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
        simpa [Function.comp_def, one_mul, add_zero] using h
      refine squeeze_zero (fun n => by
        rw [hlog n]
        have : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith
        have : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg this
        positivity) (fun n => ?_) h0
      rw [hlog n]
      have hn2 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith
      have hinv : (1 / ((n : ℝ) + 2)) ^ (m + 1) ≤ 1 / ((n : ℝ) + 2) := by
        rw [pow_succ']
        have hle1 : (1 / ((n : ℝ) + 2)) ^ m ≤ 1 := pow_le_one₀ (by positivity) (by
          rw [div_le_one (by positivity)]; linarith)
        calc (1 / ((n : ℝ) + 2)) * (1 / ((n : ℝ) + 2)) ^ m ≤ (1 / ((n : ℝ) + 2)) * 1 := by gcongr
          _ = 1 / ((n : ℝ) + 2) := mul_one _
      have hlog0 : 0 ≤ (Real.log ((n : ℝ) + 2)) ^ k := pow_nonneg (Real.log_nonneg hn2) k
      calc (1 / ((n : ℝ) + 2)) ^ (m + 1) * (Real.log ((n : ℝ) + 2)) ^ k
          ≤ (1 / ((n : ℝ) + 2)) * (Real.log ((n : ℝ) + 2)) ^ k := by gcongr
        _ = (Real.log ((n : ℝ) + 2)) ^ k / ((n : ℝ) + 2) := by ring
    have hcomb : Tendsto (fun n : ℕ =>
        (1 / (6 * c)) * (1 / ((n : ℝ) + 2)) ^ (m + 1) * (-Real.log (1 / ((n : ℝ) + 2))) ^ 3 +
        (3 / (6 * c ^ 2)) * (1 / ((n : ℝ) + 2)) ^ (m + 1) * (-Real.log (1 / ((n : ℝ) + 2))) ^ 2 +
        (6 / (6 * c ^ 3)) * (1 / ((n : ℝ) + 2)) ^ (m + 1) * (-Real.log (1 / ((n : ℝ) + 2))) ^ 1 +
        (6 / (6 * c ^ 4)) * (1 / ((n : ℝ) + 2)) ^ (m + 1) * (-Real.log (1 / ((n : ℝ) + 2))) ^ 0)
        atTop (nhds 0) := by
      have t3 := (htend 3).const_mul (1 / (6 * c))
      have t2 := (htend 2).const_mul (3 / (6 * c ^ 2))
      have t1 := (htend 1).const_mul (6 / (6 * c ^ 3))
      have t0 := (htend 0).const_mul (6 / (6 * c ^ 4))
      simpa [mul_assoc] using ((t3.add t2).add t1).add t0
    refine hcomb.congr fun n => ?_
    simp only [F, pow_zero, pow_one, mul_one]; field_simp [hc.ne']
  let f : ℝ → ENNReal := fun u => ENNReal.ofReal ((-Real.log u) ^ 3 / 6 * u ^ m)
  have hf_meas : Measurable f :=
    (((Real.measurable_log.neg.pow_const 3).div_const 6).mul (measurable_id.pow_const m)).ennreal_ofReal
  have hlin_lim : Tendsto (fun n : ℕ => ∫⁻ u in Set.Ioo (1 / ((n : ℝ) + 2)) 1, f u)
      atTop (nhds (∫⁻ u in Set.Ioo (0 : ℝ) 1, f u)) := by
    simp_rw [← lintegral_indicator measurableSet_Ioo]
    apply lintegral_tendsto_of_tendsto_of_monotone
    · intro n; exact (hf_meas.indicator measurableSet_Ioo).aemeasurable
    · refine Eventually.of_forall fun u => monotone_nat_of_le_succ fun n => ?_
      apply Set.indicator_le_indicator_of_subset _ (fun _ => bot_le)
      intro t ht; refine ⟨lt_of_le_of_lt ?_ ht.1, ht.2⟩
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by push_cast; linarith)
    · refine Eventually.of_forall fun u => ?_
      by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
      · obtain ⟨N, hN⟩ := exists_nat_gt (1 / u)
        have hev : ∀ᶠ n : ℕ in atTop, Set.indicator (Set.Ioo (1 / ((n : ℝ) + 2)) 1) f u = f u := by
          refine eventually_atTop.mpr ⟨N, fun n hn => Set.indicator_of_mem (show u ∈ Set.Ioo (1 / ((n : ℝ) + 2)) 1 from ⟨?_, hu.2⟩) f⟩
          rw [div_lt_iff₀ (by positivity)]
          have h1 : 1 < u * (N : ℝ) := by
            have := (div_lt_iff₀ hu.1).mp hN; linarith
          have h2 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith [hu.1]
        rw [Set.indicator_of_mem hu]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
      · have hnot : ∀ n : ℕ, u ∉ Set.Ioo (1 / ((n : ℝ) + 2)) 1 := by
          intro n hmem; apply hu; exact ⟨lt_trans (by positivity) hmem.1, hmem.2⟩
        simp_rw [Set.indicator_of_notMem (hnot _), Set.indicator_of_notMem hu]; exact tendsto_const_nhds
  have hlin_eq : ∀ n : ℕ, ∫⁻ u in Set.Ioo (1 / ((n : ℝ) + 2)) 1, f u =
      ENNReal.ofReal (F 1 - F (1 / ((n : ℝ) + 2))) := by
    intro n
    have ha0 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have ha1 : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    rw [← hint_a _ ha0 ha1]
    symm
    apply ofReal_integral_eq_lintegral_ofReal
    · have hcont : ContinuousOn (fun u => (-Real.log u) ^ 3 / 6 * u ^ m) (Set.Icc (1 / ((n : ℝ) + 2)) 1) := by
        intro u hu
        have hu0 : 0 < u := lt_of_lt_of_le ha0 hu.1
        exact (((Real.continuousAt_log hu0.ne').neg.pow 3).div_const 6 |>.mul
          (continuous_pow m).continuousAt).continuousWithinAt
      exact (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hlog : Real.log u ≤ 0 := Real.log_nonpos (lt_trans ha0 hu.1).le hu.2.le
      have hneg : 0 ≤ -Real.log u := neg_nonneg.mpr hlog
      have hu0 : 0 ≤ u := (lt_trans ha0 hu.1).le
      positivity
  have hRHS_lim : Tendsto (fun n : ℕ => ENNReal.ofReal (F 1 - F (1 / ((n : ℝ) + 2))))
      atTop (nhds (ENNReal.ofReal (1 / c ^ 4))) := by
    have hsub : Tendsto (fun n : ℕ => F 1 - F (1 / ((n : ℝ) + 2))) atTop (nhds (1 / c ^ 4)) := by
      simpa [hF1, sub_zero] using tendsto_const_nhds.sub hF_lim
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsub
  exact tendsto_nhds_unique (hlin_lim.congr hlin_eq) hRHS_lim

/-- Integral `∫⁻ x in Ioo 0 1, ENNReal.ofReal (x^n) = ENNReal.ofReal (1/(n+1))`. -/
lemma lintegral_pow_Ioo (n : ℕ) :
    ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ n) = ENNReal.ofReal (1 / ((n + 1 : ℝ))) := by
  have hint : ∫ x in Set.Ioo (0 : ℝ) 1, x ^ n = 1 / ((n + 1 : ℝ)) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [integral_pow]
    simp
  rw [← hint]
  symm
  apply ofReal_integral_eq_lintegral_ofReal
  · exact ((continuous_pow n).continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact pow_nonneg hx.1.le n

/-- Triple harmonic sum `∑_{n ≥ 1} ((H_1(n-1))^2 - H_2(n-1)) / (2 * n^2) = π^4 / 90`. -/
lemma hasSum_triple_harmonic :
    HasSum (fun n : ℕ => (((H 1 n) ^ 2 - H 2 n : ℚ) : ℝ) / (2 * ((n + 1 : ℝ) ^ 2)))
      (Real.pi ^ 4 / 90) := by
  have hLHS : ∑' n : ℕ, ENNReal.ofReal ((((H 1 n) ^ 2 - H 2 n : ℚ) : ℝ) / (2 * ((n + 1 : ℝ) ^ 2))) =
      ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((-Real.log (1 - x)) ^ 3 / (6 * x)) := by
    have hterm : ∀ n : ℕ,
        ENNReal.ofReal ((((H 1 n) ^ 2 - H 2 n : ℚ) : ℝ) / (2 * ((n + 1 : ℝ) ^ 2))) =
        ∫⁻ x in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((((H 1 n) ^ 2 - H 2 n : ℚ) : ℝ) / (2 * ((n + 1 : ℝ))) * x ^ n) := by
      intro n
      have hcn : (0 : ℝ) ≤ (((H 1 n) ^ 2 - H 2 n : ℚ) : ℝ) / (2 * ((n + 1 : ℝ))) := by
        have : (0 : ℝ) ≤ (((H 1 n) ^ 2 - H 2 n : ℚ) : ℝ) := by
          exact_mod_cast H_one_sq_sub_H_two_nonneg n
        positivity
      simp_rw [ENNReal.ofReal_mul hcn]
      rw [lintegral_const_mul _ ((continuous_pow n).measurable.ennreal_ofReal)]
      rw [lintegral_pow_Ioo n, ← ENNReal.ofReal_mul hcn]
      congr 1; have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    simp_rw [hterm]
    rw [← lintegral_tsum (fun n => (((continuous_pow n).const_mul _).measurable.ennreal_ofReal).aemeasurable)]
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro x hx
    dsimp only
    have hsum := hasSum_neg_log_cube_div_six_x hx.1 hx.2
    have hnonneg : ∀ n : ℕ, 0 ≤ (((H 1 n) ^ 2 - H 2 n : ℚ) : ℝ) / (2 * ((n + 1 : ℝ))) * x ^ n := by
      intro n
      have : (0 : ℝ) ≤ (((H 1 n) ^ 2 - H 2 n : ℚ) : ℝ) := by
        exact_mod_cast H_one_sq_sub_H_two_nonneg n
      have : 0 ≤ x := hx.1.le
      positivity
    rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum.summable, hsum.tsum_eq]
  have hcov : ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((-Real.log (1 - x)) ^ 3 / (6 * x)) =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((-Real.log u) ^ 3 / (6 * (1 - u))) := by
    have hmp := Measure.measurePreserving_sub_left (volume : Measure ℝ) (1 : ℝ)
    have himg : (fun x : ℝ => 1 - x) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
      ext x; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have h := hmp.setLIntegral_comp_preimage_emb (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding
      (fun u => ENNReal.ofReal ((-Real.log u) ^ 3 / (6 * (1 - u)))) (Set.Ioo (0 : ℝ) 1)
    rw [himg] at h
    rw [← h]
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro x _; simp [sub_sub_cancel]
  have hRHS : ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((-Real.log u) ^ 3 / (6 * (1 - u))) =
      ∑' m : ℕ, ENNReal.ofReal (1 / ((m + 1 : ℝ) ^ 4)) := by
    symm
    simp_rw [← lintegral_neg_log_cube_mul_pow]
    rw [← lintegral_tsum (f := fun m u => ENNReal.ofReal ((-Real.log u) ^ 3 / 6 * u ^ m)) (fun m =>
      (((Real.measurable_log.neg.pow_const 3).div_const 6).mul (measurable_id.pow_const m)).ennreal_ofReal.aemeasurable)]
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro u hu
    dsimp only
    have hgeom : HasSum (fun m : ℕ => u ^ m) (1 - u)⁻¹ := hasSum_geometric_of_lt_one hu.1.le hu.2
    have hmul := hgeom.mul_left ((-Real.log u) ^ 3 / 6)
    have hnonneg : ∀ m : ℕ, 0 ≤ (-Real.log u) ^ 3 / 6 * u ^ m := by
      intro m
      have hlog : Real.log u ≤ 0 := Real.log_nonpos hu.1.le hu.2.le
      have hneg : 0 ≤ -Real.log u := neg_nonneg.mpr hlog
      have hu0 : 0 ≤ u := hu.1.le
      positivity
    rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hmul.summable, hmul.tsum_eq]
    congr 1; rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc, mul_comm (6 : ℝ)⁻¹]
  have hENN : ∑' n : ℕ, ENNReal.ofReal ((((H 1 n) ^ 2 - H 2 n : ℚ) : ℝ) / (2 * ((n + 1 : ℝ) ^ 2))) =
      ENNReal.ofReal (Real.pi ^ 4 / 90) := by
    rw [hLHS, hcov, hRHS]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hasSum_zeta_four_succ.summable,
        hasSum_zeta_four_succ.tsum_eq]
  have hnonneg : ∀ n : ℕ, 0 ≤ (((H 1 n) ^ 2 - H 2 n : ℚ) : ℝ) / (2 * ((n + 1 : ℝ) ^ 2)) := by
    intro n
    have : (0 : ℝ) ≤ (((H 1 n) ^ 2 - H 2 n : ℚ) : ℝ) := by
      exact_mod_cast H_one_sq_sub_H_two_nonneg n
    positivity
  have hsumm : Summable (fun n : ℕ => (((H 1 n) ^ 2 - H 2 n : ℚ) : ℝ) / (2 * ((n + 1 : ℝ) ^ 2))) := by
    refine summable_of_sum_le (c := Real.pi ^ 4 / 90) hnonneg (fun s => ?_)
    have hle : ENNReal.ofReal (∑ n ∈ s, (((H 1 n) ^ 2 - H 2 n : ℚ) : ℝ) / (2 * ((n + 1 : ℝ) ^ 2))) ≤
        ENNReal.ofReal (Real.pi ^ 4 / 90) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun n _ => hnonneg n), ← hENN]
      exact ENNReal.sum_le_tsum s
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
  have htsum : ∑' n : ℕ, (((H 1 n) ^ 2 - H 2 n : ℚ) : ℝ) / (2 * ((n + 1 : ℝ) ^ 2)) = Real.pi ^ 4 / 90 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsumm] at hENN
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnonneg) (by positivity)).mp hENN
  rw [← htsum]
  exact hsumm.hasSum

/-- Part (i) of `oeis-a279859`: `HasSum (fun k => ((term (k + 1) : ℚ) : ℝ)) (Real.pi ^ 4 / 360)`. -/
theorem part_i :
    HasSum (fun k : ℕ => ((term (k + 1) : ℚ) : ℝ)) (Real.pi ^ 4 / 360) := by
  have hnonneg : ∀ k : ℕ, (0 : ℝ) ≤ ((term (k + 1) : ℚ) : ℝ) := by
    intro k
    have : (0 : ℚ) ≤ term (k + 1) := by
      unfold term
      have hH : (0 : ℚ) ≤ harmonic k := by rw [← H_one_eq_harmonic]; exact H_nonneg 1 k
      simp only [Nat.add_sub_cancel]
      positivity
    exact_mod_cast this
  have hpartial : Tendsto (fun N : ℕ => ∑ k ∈ range N, ((term (k + 1) : ℚ) : ℝ))
      atTop (nhds (Real.pi ^ 4 / 360)) := by
    have hmain : Tendsto (fun N : ℕ =>
        ∑ n ∈ range N, ((1 : ℝ) / ((n + 1 : ℝ) ^ 4) +
          ((H 1 n : ℚ) : ℝ) / ((n + 1 : ℝ) ^ 3) -
          (((H 1 n) ^ 2 - H 2 n : ℚ) : ℝ) / (2 * ((n + 1 : ℝ) ^ 2))))
        atTop (nhds (Real.pi ^ 4 / 90 + Real.pi ^ 4 / 360 - Real.pi ^ 4 / 90)) := by
      have h := ((hasSum_zeta_four_succ.add hasSum_euler_H1_div_cube).sub hasSum_triple_harmonic).tendsto_sum_nat
      simpa using h
    have htot := hmain.add tendsto_remainder
    have hval : (Real.pi ^ 4 / 90 + Real.pi ^ 4 / 360 - Real.pi ^ 4 / 90) + 0 = Real.pi ^ 4 / 360 := by ring
    rw [hval] at htot
    refine htot.congr fun N => ?_
    have hm := congrArg (fun q : ℚ => (q : ℝ)) (master_identity N)
    push_cast at hm
    have hL : ∑ k ∈ range N, ((term (k + 1) : ℚ) : ℝ) = ∑ k ∈ Icc 1 N, ((term k : ℚ) : ℝ) :=
      (sum_Icc_one_eq_sum_range (fun k => ((term k : ℚ) : ℝ)) N).symm
    have hM : ∑ n ∈ range N, ((1 : ℝ) / ((n + 1 : ℝ) ^ 4) +
          ((H 1 n : ℚ) : ℝ) / ((n + 1 : ℝ) ^ 3) -
          (((H 1 n) ^ 2 - H 2 n : ℚ) : ℝ) / (2 * ((n + 1 : ℝ) ^ 2))) =
        ∑ n ∈ Icc 1 N, ((1 : ℝ) / ((n : ℝ) ^ 4) +
          ((H 1 (n - 1) : ℚ) : ℝ) / ((n : ℝ) ^ 3) -
          (((H 1 (n - 1)) ^ 2 - H 2 (n - 1) : ℚ) : ℝ) / (2 * ((n : ℝ) ^ 2))) := by
      rw [sum_Icc_one_eq_sum_range]
      apply sum_congr rfl; intro n _; simp [Nat.cast_add, Nat.cast_one]
    rw [hL, hM]
    simpa only [Rat.cast_sum, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div,
      Rat.cast_pow, Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat, Rat.cast_prod] using hm.symm
  exact (hasSum_iff_tendsto_nat_of_nonneg hnonneg _).mpr hpartial




open Finset BigOperators

/-! ### Module 3A: `p`-adic integrality toolkit, power sums, Bernoulli congruences, and weight-5 harmonic sums mod `p` -/

/-- `q : ℚ` is `p`-integral (`q ∈ ℤ_(p)`). -/
def IsPInt (p : ℕ) (q : ℚ) : Prop := ¬ (p ∣ q.den)

/-- `a ≡ b (mod p^k)` in `ℤ_(p)`. -/
def CongP (p k : ℕ) (a b : ℚ) : Prop :=
  ∃ r : ℚ, IsPInt p r ∧ a - b = (p : ℚ) ^ k * r

section PIntToolkit

variable {p : ℕ}

lemma isPInt_of_int (z : ℤ) (hp : p.Prime) : IsPInt p (z : ℚ) := by
  unfold IsPInt
  simp [hp.not_dvd_one]

lemma isPInt_of_nat (n : ℕ) (hp : p.Prime) : IsPInt p (n : ℚ) := by
  simpa using isPInt_of_int (n : ℤ) hp

lemma isPInt_zero (hp : p.Prime) : IsPInt p 0 := isPInt_of_nat 0 hp
lemma isPInt_one (hp : p.Prime) : IsPInt p 1 := isPInt_of_nat 1 hp

lemma isPInt_iff_exists_div (hp : p.Prime) (q : ℚ) :
    IsPInt p q ↔ ∃ (a : ℤ) (b : ℕ), ¬ (p ∣ b) ∧ q = (a : ℚ) / (b : ℚ) := by
  constructor
  · intro h
    exact ⟨q.num, q.den, h, (Rat.num_div_den q).symm⟩
  · rintro ⟨a, b, hb, hq⟩
    have hb0 : b ≠ 0 := by
      intro h0; subst h0; exact hb (dvd_zero p)
    have hmul : q.num * (b : ℤ) = a * (q.den : ℤ) := by
      have h1 : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := by
        rw [Rat.num_div_den, hq]
      have hd0 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
      have hb0' : (b : ℚ) ≠ 0 := by exact_mod_cast hb0
      exact_mod_cast (div_eq_div_iff hd0 hb0').mp h1
    intro hpd
    have h1 : (p : ℤ) ∣ q.num * (b : ℤ) := by
      rw [hmul]; exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpd) a
    have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hprime.dvd_or_dvd h1 with hpn | hpb
    · have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
      have hpn' : p ∣ q.num.natAbs := Int.natCast_dvd.mp hpn
      have : p ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hpn' hpd
      rw [hcop] at this
      exact hp.not_dvd_one this
    · exact hb (Int.natCast_dvd_natCast.mp hpb)

lemma isPInt_add (hp : p.Prime) {a b : ℚ} (ha : IsPInt p a) (hb : IsPInt p b) :
    IsPInt p (a + b) := by
  rw [isPInt_iff_exists_div hp] at ha hb ⊢
  rcases ha with ⟨a1, b1, hb1, rfl⟩
  rcases hb with ⟨a2, b2, hb2, rfl⟩
  have hb10 : (b1 : ℚ) ≠ 0 := by exact_mod_cast (show b1 ≠ 0 from fun h => hb1 (h ▸ dvd_zero p))
  have hb20 : (b2 : ℚ) ≠ 0 := by exact_mod_cast (show b2 ≠ 0 from fun h => hb2 (h ▸ dvd_zero p))
  refine ⟨a1 * b2 + a2 * b1, b1 * b2, hp.not_dvd_mul hb1 hb2, ?_⟩
  push_cast; field_simp

lemma isPInt_neg {a : ℚ} (ha : IsPInt p a) : IsPInt p (-a) := by
  unfold IsPInt at ha ⊢; simpa using ha

lemma isPInt_sub (hp : p.Prime) {a b : ℚ} (ha : IsPInt p a) (hb : IsPInt p b) :
    IsPInt p (a - b) := by
  rw [sub_eq_add_neg]; exact isPInt_add hp ha (isPInt_neg hb)

lemma isPInt_mul (hp : p.Prime) {a b : ℚ} (ha : IsPInt p a) (hb : IsPInt p b) :
    IsPInt p (a * b) := by
  rw [isPInt_iff_exists_div hp] at ha hb ⊢
  rcases ha with ⟨a1, b1, hb1, rfl⟩
  rcases hb with ⟨a2, b2, hb2, rfl⟩
  refine ⟨a1 * a2, b1 * b2, hp.not_dvd_mul hb1 hb2, ?_⟩
  push_cast; ring

lemma isPInt_pow (hp : p.Prime) {a : ℚ} (ha : IsPInt p a) (k : ℕ) : IsPInt p (a ^ k) := by
  induction k with
  | zero => simp [isPInt_one hp]
  | succ k ih => rw [pow_succ]; exact isPInt_mul hp ih ha

lemma isPInt_sum (hp : p.Prime) {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsPInt p (f i)) : IsPInt p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isPInt_zero hp]
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact isPInt_add hp (hf a (mem_insert_self a s))
      (ih fun i hi => hf i (mem_insert_of_mem hi))

lemma isPInt_prod (hp : p.Prime) {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsPInt p (f i)) : IsPInt p (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isPInt_one hp]
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact isPInt_mul hp (hf a (mem_insert_self a s))
      (ih fun i hi => hf i (mem_insert_of_mem hi))

lemma isPInt_inv_nat (hp : p.Prime) {n : ℕ} (hn : ¬ p ∣ n) : IsPInt p ((n : ℚ)⁻¹) := by
  rw [isPInt_iff_exists_div hp]
  exact ⟨1, n, hn, by simp [one_div]⟩

lemma isPInt_div_nat (hp : p.Prime) {a : ℚ} {n : ℕ} (ha : IsPInt p a) (hn : ¬ p ∣ n) :
    IsPInt p (a / (n : ℚ)) := by
  rw [div_eq_mul_inv]; exact isPInt_mul hp ha (isPInt_inv_nat hp hn)

lemma isPInt_inv_of_cong_one (hp : p.Prime) {a : ℚ} (ha : CongP p 1 a 1) : IsPInt p a⁻¹ := by
  rcases ha with ⟨r, hr, hsub⟩
  rw [isPInt_iff_exists_div hp] at hr ⊢
  rcases hr with ⟨u, v, hv, rfl⟩
  have hv0 : (v : ℚ) ≠ 0 := by exact_mod_cast (show v ≠ 0 from fun h => hv (h ▸ dvd_zero p))
  have ha_eq : a = ((v : ℤ) + (p : ℤ) * u : ℚ) / (v : ℚ) := by
    rw [pow_one] at hsub
    push_cast; field_simp at hsub ⊢; linarith
  -- `a⁻¹ = v / (v + p*u)`. Since `¬ p ∣ v`, `¬ p ∣ (v + p*u).natAbs`.
  set w : ℤ := (v : ℤ) + (p : ℤ) * u
  have hpw : ¬ (p : ℤ) ∣ w := by
    intro h
    have : (p : ℤ) ∣ (v : ℤ) := by
      have h1 : (v : ℤ) = w - (p : ℤ) * u := by ring
      rw [h1]; exact dvd_sub h (dvd_mul_right _ _)
    exact hv (Int.natCast_dvd_natCast.mp this)
  by_cases hw0 : 0 ≤ w
  · refine ⟨v, w.toNat, ?_, ?_⟩
    · intro hd; apply hpw
      have : (w.toNat : ℤ) = w := Int.toNat_of_nonneg hw0
      rw [← this]; exact Int.natCast_dvd_natCast.mpr hd
    · have : ((w.toNat : ℕ) : ℚ) = (w : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg hw0
      rw [this, ha_eq, inv_div]; simp [w]
  · refine ⟨-(v : ℤ), (-w).toNat, ?_, ?_⟩
    · intro hd; apply hpw
      have : ((-w).toNat : ℤ) = -w := Int.toNat_of_nonneg (by omega)
      have h1 : (p : ℤ) ∣ -w := by rw [← this]; exact Int.natCast_dvd_natCast.mpr hd
      exact dvd_neg.mp h1
    · have : (((-w).toNat : ℕ) : ℚ) = -(w : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ -w by omega)
      rw [this, ha_eq, inv_div]; simp only [w]; push_cast; rw [show -((v : ℚ) + (p : ℚ) * (u : ℚ)) = -((v : ℚ) + (p : ℚ) * (u : ℚ)) from rfl, div_neg, neg_div, neg_neg]

lemma isPInt_H (hp : p.Prime) (r n : ℕ) (hn : n < p) : IsPInt p (H r n) := by
  unfold H
  apply isPInt_sum hp
  intro k hk; simp only [mem_Icc] at hk
  rw [one_div, ← inv_pow]
  exact isPInt_pow hp (isPInt_inv_nat hp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))) r

lemma congP_refl (hp : p.Prime) (k : ℕ) (a : ℚ) : CongP p k a a :=
  ⟨0, isPInt_zero hp, by simp⟩

lemma congP_symm {k : ℕ} {a b : ℚ} (h : CongP p k a b) : CongP p k b a := by
  rcases h with ⟨r, hr, heq⟩
  exact ⟨-r, isPInt_neg hr, by linarith⟩

lemma congP_trans (hp : p.Prime) {k : ℕ} {a b c : ℚ}
    (h1 : CongP p k a b) (h2 : CongP p k b c) : CongP p k a c := by
  rcases h1 with ⟨r1, hr1, e1⟩
  rcases h2 with ⟨r2, hr2, e2⟩
  exact ⟨r1 + r2, isPInt_add hp hr1 hr2, by linarith⟩

lemma congP_mono (hp : p.Prime) {k1 k2 : ℕ} (hk : k1 ≤ k2) {a b : ℚ}
    (h : CongP p k2 a b) : CongP p k1 a b := by
  rcases h with ⟨r, hr, heq⟩
  refine ⟨(p : ℚ) ^ (k2 - k1) * r, isPInt_mul hp (isPInt_pow hp (isPInt_of_nat p hp) _) hr, ?_⟩
  rw [heq, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hk]

lemma congP_add (hp : p.Prime) {k : ℕ} {a1 b1 a2 b2 : ℚ}
    (h1 : CongP p k a1 b1) (h2 : CongP p k a2 b2) : CongP p k (a1 + a2) (b1 + b2) := by
  rcases h1 with ⟨r1, hr1, e1⟩
  rcases h2 with ⟨r2, hr2, e2⟩
  exact ⟨r1 + r2, isPInt_add hp hr1 hr2, by linarith⟩

lemma congP_sub (hp : p.Prime) {k : ℕ} {a1 b1 a2 b2 : ℚ}
    (h1 : CongP p k a1 b1) (h2 : CongP p k a2 b2) : CongP p k (a1 - a2) (b1 - b2) := by
  rcases h1 with ⟨r1, hr1, e1⟩
  rcases h2 with ⟨r2, hr2, e2⟩
  exact ⟨r1 - r2, isPInt_sub hp hr1 hr2, by linarith⟩

lemma congP_mul_const (hp : p.Prime) {k : ℕ} {c a b : ℚ}
    (hc : IsPInt p c) (h : CongP p k a b) : CongP p k (c * a) (c * b) := by
  rcases h with ⟨r, hr, heq⟩
  refine ⟨c * r, isPInt_mul hp hc hr, ?_⟩
  linear_combination c * heq

lemma congP_mul (hp : p.Prime) {k : ℕ} {a1 b1 a2 b2 : ℚ}
    (hb1 : IsPInt p b1) (ha2 : IsPInt p a2)
    (h1 : CongP p k a1 b1) (h2 : CongP p k a2 b2) : CongP p k (a1 * a2) (b1 * b2) := by
  rcases h1 with ⟨r1, hr1, e1⟩
  rcases h2 with ⟨r2, hr2, e2⟩
  refine ⟨r1 * a2 + b1 * r2, isPInt_add hp (isPInt_mul hp hr1 ha2) (isPInt_mul hp hb1 hr2), ?_⟩
  linear_combination a2 * e1 + b1 * e2

lemma congP_mul_p_pow {k j : ℕ} {a b : ℚ} (h : CongP p k a b) :
    CongP p (k + j) ((p : ℚ) ^ j * a) ((p : ℚ) ^ j * b) := by
  rcases h with ⟨r, hr, heq⟩
  refine ⟨r, hr, ?_⟩
  rw [pow_add]; linear_combination (p : ℚ) ^ j * heq

lemma congP_div_p_pow (hp : p.Prime) {k j : ℕ} {a b : ℚ} (h : CongP p (k + j) a b) :
    CongP p k (a / (p : ℚ) ^ j) (b / (p : ℚ) ^ j) := by
  rcases h with ⟨r, hr, heq⟩
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨r, hr, ?_⟩
  rw [← sub_div, heq, pow_add]
  field_simp

lemma congP_sum (hp : p.Prime) {ι : Type*} (s : Finset ι) (k : ℕ) (f g : ι → ℚ)
    (h : ∀ i ∈ s, CongP p k (f i) (g i)) : CongP p k (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [congP_refl hp]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact congP_add hp (h a (mem_insert_self a s)) (ih fun i hi => h i (mem_insert_of_mem hi))

lemma congP_of_mul_nat (hp : p.Prime) {k n : ℕ} (hn : ¬ p ∣ n) {a b : ℚ}
    (h : CongP p k ((n : ℚ) * a) ((n : ℚ) * b)) : CongP p k a b := by
  have h1 := congP_mul_const hp (isPInt_inv_nat hp hn) h
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 from fun h0 => hn (h0 ▸ dvd_zero p))
  simpa [← mul_assoc, inv_mul_cancel₀ hn0] using h1

lemma congP_of_zmod_eq (hp : p.Prime) {a b : ℤ} (h : (a : ZMod p) = (b : ZMod p)) :
    CongP p 1 (a : ℚ) (b : ℚ) := by
  have hd : (p : ℤ) ∣ a - b := (ZMod.intCast_eq_intCast_iff_dvd_sub b a p).mp h.symm
  rcases hd with ⟨c, hc⟩
  refine ⟨(c : ℚ), isPInt_of_int c hp, ?_⟩
  have hc' : (a : ℚ) - (b : ℚ) = (p : ℚ) * (c : ℚ) := by exact_mod_cast hc
  simpa [pow_one] using hc'

/-- Bridge from `CongP p 1 x 0` and `x ≠ 0` to `(1 : ℤ) ≤ padicValRat p x`. -/
lemma one_le_padicValRat_of_congP (hp : p.Prime) {x : ℚ} (hx : x ≠ 0) (h : CongP p 1 x 0) :
    (1 : ℤ) ≤ padicValRat p x := by
  have : Fact p.Prime := ⟨hp⟩
  rcases h with ⟨r, hr, heq⟩
  rw [sub_zero, pow_one] at heq
  have hr0 : r ≠ 0 := by intro h0; rw [h0, mul_zero] at heq; exact hx heq
  rw [heq, padicValRat.mul (by exact_mod_cast hp.ne_zero) hr0, padicValRat.self hp.one_lt]
  have hr_nonneg : (0 : ℤ) ≤ padicValRat p r := by
    rw [padicValRat_def]
    have hden : padicValNat p r.den = 0 := padicValNat.eq_zero_of_not_dvd hr
    rw [hden]; simp
  linarith

/-- Map `IsPInt p q` to `ZMod p` via `q.num / q.den`. -/
noncomputable def toZMod (p : ℕ) (q : ℚ) : ZMod p :=
  (q.num : ZMod p) * ((q.den : ZMod p))⁻¹

lemma toZMod_eq_zero_iff (hp : p.Prime) {q : ℚ} (hq : IsPInt p q) :
    toZMod p q = 0 ↔ CongP p 1 q 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hden_ne : (q.den : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hq
  unfold toZMod
  rw [mul_eq_zero, or_iff_left (inv_ne_zero hden_ne)]
  constructor
  · intro hnum
    have hd : (p : ℤ) ∣ q.num := (ZMod.intCast_zmod_eq_zero_iff_dvd q.num p).mp hnum
    rcases hd with ⟨c, hc⟩
    refine ⟨(c : ℚ) / (q.den : ℚ), isPInt_div_nat hp (isPInt_of_int c hp) hq, ?_⟩
    rw [sub_zero, pow_one]
    conv_lhs => rw [← Rat.num_div_den q, hc]
    push_cast; ring
  · rintro ⟨r, hr, heq⟩
    rw [sub_zero, pow_one] at heq
    have hmul : (q.num : ℚ) * (r.den : ℚ) = (p : ℚ) * (r.num : ℚ) * (q.den : ℚ) := by
      have h1 : (q.num : ℚ) / (q.den : ℚ) = (p : ℚ) * ((r.num : ℚ) / (r.den : ℚ)) := by
        rw [Rat.num_div_den, Rat.num_div_den, heq]
      have hd1 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
      have hd2 : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
      field_simp at h1; linarith
    have hmulZ : q.num * (r.den : ℤ) = (p : ℤ) * r.num * (q.den : ℤ) := by exact_mod_cast hmul
    have hd : (p : ℤ) ∣ q.num * (r.den : ℤ) := by
      rw [hmulZ, mul_assoc]; exact dvd_mul_right _ _
    have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hprime.dvd_or_dvd hd with hpn | hpr
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd q.num p).mpr hpn
    · exfalso; exact hr (Int.natCast_dvd_natCast.mp hpr)

lemma toZMod_eq_of_div (hp : p.Prime) {a : ℤ} {b : ℕ} (hb : ¬ p ∣ b) :
    toZMod p ((a : ℚ) / (b : ℚ)) = (a : ZMod p) * ((b : ZMod p))⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  set q : ℚ := (a : ℚ) / (b : ℚ)
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 from fun h => hb (h ▸ dvd_zero p))
  have hd0 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hq : IsPInt p q := (isPInt_iff_exists_div hp q).mpr ⟨a, b, hb, rfl⟩
  have hmul : q.num * (b : ℤ) = a * (q.den : ℤ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := by rw [Rat.num_div_den]
    exact_mod_cast (div_eq_div_iff hd0 hb0).mp h1
  have hmulZ : (q.num : ZMod p) * (b : ZMod p) = (a : ZMod p) * (q.den : ZMod p) := by
    have h := congrArg (Int.cast (R := ZMod p)) hmul
    simpa using h
  have hb_ne : (b : ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hb
  have hd_ne : (q.den : ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hq
  unfold toZMod
  field_simp [hb_ne, hd_ne]; rw [mul_comm (q.den : ZMod p)]; exact hmulZ

lemma toZMod_add (hp : p.Prime) {a b : ℚ} (ha : IsPInt p a) (hb : IsPInt p b) :
    toZMod p (a + b) = toZMod p a + toZMod p b := by
  have : Fact p.Prime := ⟨hp⟩
  rw [isPInt_iff_exists_div hp] at ha hb
  rcases ha with ⟨a1, b1, hb1, rfl⟩
  rcases hb with ⟨a2, b2, hb2, rfl⟩
  have hb10 : (b1 : ℚ) ≠ 0 := by exact_mod_cast (show b1 ≠ 0 from fun h => hb1 (h ▸ dvd_zero p))
  have hb20 : (b2 : ℚ) ≠ 0 := by exact_mod_cast (show b2 ≠ 0 from fun h => hb2 (h ▸ dvd_zero p))
  have hsum : (a1 : ℚ) / (b1 : ℚ) + (a2 : ℚ) / (b2 : ℚ) =
      (((a1 * b2 + a2 * b1 : ℤ) : ℚ)) / (((b1 * b2 : ℕ) : ℚ)) := by push_cast; field_simp
  rw [hsum, toZMod_eq_of_div hp (hp.not_dvd_mul hb1 hb2),
      toZMod_eq_of_div hp hb1, toZMod_eq_of_div hp hb2]
  have hb1z : (b1 : ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hb1
  have hb2z : (b2 : ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hb2
  push_cast; field_simp

lemma toZMod_mul (hp : p.Prime) {a b : ℚ} (ha : IsPInt p a) (hb : IsPInt p b) :
    toZMod p (a * b) = toZMod p a * toZMod p b := by
  have : Fact p.Prime := ⟨hp⟩
  rw [isPInt_iff_exists_div hp] at ha hb
  rcases ha with ⟨a1, b1, hb1, rfl⟩
  rcases hb with ⟨a2, b2, hb2, rfl⟩
  have hmul : (a1 : ℚ) / (b1 : ℚ) * ((a2 : ℚ) / (b2 : ℚ)) =
      (((a1 * a2 : ℤ) : ℚ)) / (((b1 * b2 : ℕ) : ℚ)) := by push_cast; ring
  rw [hmul, toZMod_eq_of_div hp (hp.not_dvd_mul hb1 hb2),
      toZMod_eq_of_div hp hb1, toZMod_eq_of_div hp hb2]
  push_cast; ring

lemma toZMod_sub (hp : p.Prime) {a b : ℚ} (ha : IsPInt p a) (hb : IsPInt p b) :
    toZMod p (a - b) = toZMod p a - toZMod p b := by
  have : Fact p.Prime := ⟨hp⟩
  have hneg : toZMod p (-b) = -toZMod p b := by
    have hm1 : IsPInt p (-1 : ℚ) := by simpa using isPInt_of_int (-1) hp
    rw [show -b = (-1 : ℚ) * b by ring, toZMod_mul hp hm1 hb]
    have : toZMod p (-1 : ℚ) = (-1 : ZMod p) := by
      have h := toZMod_eq_of_div hp (a := -1) (b := 1) hp.not_dvd_one
      simpa using h
    rw [this]; ring
  rw [sub_eq_add_neg, toZMod_add hp ha (isPInt_neg hb), hneg, sub_eq_add_neg]

lemma toZMod_eq_iff (hp : p.Prime) {a b : ℚ} (ha : IsPInt p a) (hb : IsPInt p b) :
    toZMod p a = toZMod p b ↔ CongP p 1 a b := by
  rw [← sub_eq_zero, ← toZMod_sub hp ha hb, toZMod_eq_zero_iff hp (isPInt_sub hp ha hb)]
  unfold CongP; simp

lemma toZMod_nat (hp : p.Prime) (n : ℕ) : toZMod p (n : ℚ) = (n : ZMod p) := by
  have h := toZMod_eq_of_div hp (a := (n : ℤ)) (b := 1) hp.not_dvd_one
  simpa using h

lemma toZMod_inv_nat (hp : p.Prime) {n : ℕ} (hn : ¬ p ∣ n) :
    toZMod p ((n : ℚ)⁻¹) = ((n : ZMod p))⁻¹ := by
  have h := toZMod_eq_of_div hp (a := 1) (b := n) hn
  simpa [one_div] using h

lemma toZMod_sum (hp : p.Prime) {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsPInt p (f i)) : toZMod p (∑ i ∈ s, f i) = ∑ i ∈ s, toZMod p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using toZMod_nat hp 0
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha,
        toZMod_add hp (hf a (mem_insert_self a s)) (isPInt_sum hp s f (fun i hi => hf i (mem_insert_of_mem hi))),
        ih (fun i hi => hf i (mem_insert_of_mem hi))]

lemma toZMod_pow (hp : p.Prime) {a : ℚ} (ha : IsPInt p a) (k : ℕ) :
    toZMod p (a ^ k) = (toZMod p a) ^ k := by
  induction k with
  | zero => simpa using toZMod_nat hp 1
  | succ k ih => rw [pow_succ, pow_succ, toZMod_mul hp (isPInt_pow hp ha k) ha, ih]

end PIntToolkit

/-! ### Step 1: Power-sum & Bernoulli preliminaries for prime `p ≥ 7` -/

/-- Sum of `k^m` over `1 ≤ k ≤ p-1` vanishes in `ZMod p` when `¬ (p - 1) ∣ m`. -/
lemma sum_pow_zmod_eq_zero {p m : ℕ} (hp : p.Prime) (hm : ¬ (p - 1) ∣ m) :
    ∑ k ∈ Icc 1 (p - 1), ((k : ZMod p) ^ m) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  -- Pick a generator `g` of `(ZMod p)ˣ`
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hg_ord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hgm_ne : (g : ZMod p) ^ m ≠ 1 := by
    intro heq
    have h1 : g ^ m = 1 := Units.ext (by simpa using heq)
    exact hm (hg_ord ▸ orderOf_dvd_of_pow_eq_one h1)
  -- Sum over `Icc 1 (p-1)` equals sum over `(ZMod p)ˣ`
  have hbij : ∑ k ∈ Icc 1 (p - 1), ((k : ZMod p) ^ m) = ∑ u : (ZMod p)ˣ, ((u : ZMod p) ^ m) := by
    refine sum_bij (fun k hk => Units.mk0 (k : ZMod p) (by
      simp only [mem_Icc] at hk
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega))) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro a ha b hb hab
      simp only [mem_Icc] at ha hb
      have h1 : (a : ZMod p) = (b : ZMod p) := congrArg Units.val hab
      have h2 := congrArg ZMod.val h1
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h2
      exact h2
    · intro u _
      refine ⟨u.val.val, ?_, ?_⟩
      · simp only [mem_Icc]
        have hu0 : u.val.val ≠ 0 := by
          intro h0; apply u.ne_zero
          rw [← ZMod.natCast_zmod_val u.val, h0]; simp
        have hlt := u.val.val_lt
        omega
      · ext; simp
    · intro _ _; rfl
  rw [hbij]
  have hmul : (g : ZMod p) ^ m * ∑ u : (ZMod p)ˣ, ((u : ZMod p) ^ m) =
      ∑ u : (ZMod p)ˣ, ((u : ZMod p) ^ m) := by
    rw [mul_sum]
    calc ∑ u : (ZMod p)ˣ, (g : ZMod p) ^ m * (u : ZMod p) ^ m
        = ∑ u : (ZMod p)ˣ, ((g * u : (ZMod p)ˣ) : ZMod p) ^ m := by
            apply sum_congr rfl; intro u _; simp [mul_pow]
      _ = ∑ u : (ZMod p)ˣ, ((u : ZMod p) ^ m) :=
            Equiv.sum_comp (Equiv.mulLeft g) (fun u : (ZMod p)ˣ => ((u : ZMod p) ^ m))
  have hsub : ((g : ZMod p) ^ m - 1) * ∑ u : (ZMod p)ˣ, ((u : ZMod p) ^ m) = 0 := by
    linear_combination hmul
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hgm_ne)

/-- Strong induction from Faulhaber (`sum_range_pow`): for every `m < p - 1`,
`bernoulli m` is `p`-integral, and for `1 ≤ m < p - 1`,
`∑_{k=1}^{p-1} k^m ≡ p * bernoulli m (mod p^2)`. -/
lemma bernoulli_isPInt_and_sum_pow_mod_p2 {p : ℕ} (hp : p.Prime) :
    ∀ m : ℕ, m < p - 1 →
      IsPInt p (bernoulli m) ∧
      (1 ≤ m → CongP p 2 (∑ k ∈ Icc 1 (p - 1), (k : ℚ) ^ m) ((p : ℚ) * bernoulli m)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hm0 : m = 0
    · subst hm0; exact ⟨by simp [bernoulli_zero, isPInt_one hp], fun h => by omega⟩
    have hm1 : 1 ≤ m := by omega
    have hfaul := sum_range_pow p m
    -- `∑ k ∈ range p, k^m = ∑ k ∈ Icc 1 (p-1), k^m` since `m ≥ 1` (`0^m = 0`).
    have hrange_eq : ∑ k ∈ range p, (k : ℚ) ^ m = ∑ k ∈ Icc 1 (p - 1), (k : ℚ) ^ m := by
      have hp0 : 0 < p := hp.pos
      rw [show range p = insert 0 (Icc 1 (p - 1)) by ext x; simp; omega]
      rw [sum_insert (by simp), Nat.cast_zero, zero_pow (by omega), zero_add]
    rw [hrange_eq] at hfaul
    -- Split `i = m` from `i ∈ range m` on RHS of `hfaul`
    rw [sum_range_succ] at hfaul
    have hchoose : (m + 1).choose m = m + 1 := by
      rw [Nat.choose_succ_self_right]
    have hm1_ne : ((m : ℚ) + 1) ≠ 0 := by positivity
    have htop : bernoulli m * ((m + 1).choose m : ℚ) * (p : ℚ) ^ (m + 1 - m) / ((m : ℚ) + 1) =
        (p : ℚ) * bernoulli m := by
      rw [hchoose, show m + 1 - m = 1 by omega, pow_one]
      push_cast; field_simp
    rw [htop] at hfaul
    -- Every term `i < m` has `m + 1 - i ≥ 2` and `IsPInt p (bernoulli i)` by IH!
    have hndvd_m1 : ¬ p ∣ (m + 1) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hlow_cong : CongP p 2
        (∑ i ∈ range m, bernoulli i * ((m + 1).choose i : ℚ) * (p : ℚ) ^ (m + 1 - i) / ((m : ℚ) + 1)) 0 := by
      rw [show (0 : ℚ) = ∑ _i ∈ range m, (0 : ℚ) by simp]
      apply congP_sum hp
      intro i hi; simp only [mem_range] at hi
      have hBi : IsPInt p (bernoulli i) := (ih i hi (by omega)).1
      have hexp : m + 1 - i = 2 + (m - 1 - i) := by omega
      refine ⟨bernoulli i * ((m + 1).choose i : ℚ) * (p : ℚ) ^ (m - 1 - i) / ((m : ℚ) + 1), ?_, ?_⟩
      · rw [show ((m : ℚ) + 1) = ((m + 1 : ℕ) : ℚ) by push_cast; rfl]
        exact isPInt_div_nat hp (isPInt_mul hp (isPInt_mul hp hBi (isPInt_of_nat _ hp))
          (isPInt_pow hp (isPInt_of_nat p hp) _)) hndvd_m1
      · rw [sub_zero, hexp, pow_add]; ring
    -- Also `∑ k ∈ Icc 1 (p-1), k^m ≡ 0 (mod p)` since `1 ≤ m < p - 1` so `¬ (p - 1) ∣ m`!
    have hsum_mod_p : CongP p 1 (∑ k ∈ Icc 1 (p - 1), (k : ℚ) ^ m) 0 := by
      have hndvd : ¬ (p - 1) ∣ m := Nat.not_dvd_of_pos_of_lt hm1 hm
      have hZ := sum_pow_zmod_eq_zero hp hndvd
      have h1 : toZMod p (∑ k ∈ Icc 1 (p - 1), (k : ℚ) ^ m) = 0 := by
        rw [toZMod_sum hp _ _ (fun k _ => isPInt_pow hp (isPInt_of_nat k hp) m)]
        simp_rw [toZMod_pow hp (isPInt_of_nat _ hp), toZMod_nat hp]
        exact hZ
      exact (toZMod_eq_zero_iff hp (isPInt_sum hp _ _ (fun k _ => isPInt_pow hp (isPInt_of_nat k hp) m))).mp h1
    -- From `hfaul`, `p * bernoulli m = sum - low`, so `p * bernoulli m ≡ 0 (mod p)` => `IsPInt p (bernoulli m)`!
    have hcong_diff : CongP p 2 (∑ k ∈ Icc 1 (p - 1), (k : ℚ) ^ m) ((p : ℚ) * bernoulli m) := by
      rcases hlow_cong with ⟨r, hr, heq⟩
      rw [sub_zero] at heq
      exact ⟨r, hr, by linarith⟩
    have hBm_int : IsPInt p (bernoulli m) := by
      have h1 : CongP p 1 ((p : ℚ) * bernoulli m) 0 :=
        congP_trans hp (congP_symm (congP_mono hp (by omega) hcong_diff)) hsum_mod_p
      rcases h1 with ⟨r, hr, heq⟩
      rw [sub_zero, pow_one] at heq
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have : bernoulli m = r := mul_left_cancel₀ hp0 heq
      rw [this]; exact hr
    exact ⟨hBm_int, fun _ => hcong_diff⟩

/-- Key 10-line generator proof: for prime `p ≥ 7`, `H 4 (p - 1) ≡ (4/5) * p * B_{p-5} (mod p^2)`. -/
lemma H4_mod_p2 {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    CongP p 2 (H 4 (p - 1)) ((4 / 5 : ℚ) * (p : ℚ) * bernoulli (p - 5)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g_u, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  set g : ℕ := g_u.val.val
  have hg_pos : 1 ≤ g := by
    by_contra h; push Not at h
    have : g = 0 := by omega
    apply g_u.ne_zero
    rw [← ZMod.natCast_zmod_val g_u.val, show g_u.val.val = 0 from this]; simp
  have hg_lt : g < p := g_u.val.val_lt
  have hgp : ¬ p ∣ g := Nat.not_dvd_of_pos_of_lt (by omega) hg_lt
  have hg_ord : orderOf g_u = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  -- `g^(p-5) ≢ 1 (mod p)` because `1 ≤ p - 5 < p - 1`
  have hg_p5_ne : (g_u : ZMod p) ^ (p - 5) ≠ 1 := by
    intro heq
    have h1 : g_u ^ (p - 5) = 1 := Units.ext (by simpa using heq)
    have hd : (p - 1) ∣ (p - 5) := hg_ord ▸ orderOf_dvd_of_pow_eq_one h1
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd
  -- Define `r k = (g * k) % p ∈ Icc 1 (p - 1)` and `q k = (g * k) / p`, so `g * k = r k + p * q k`.
  let r : ℕ → ℕ := fun k => (g * k) % p
  let q : ℕ → ℕ := fun k => (g * k) / p
  have hr_mem : ∀ k ∈ Icc 1 (p - 1), r k ∈ Icc 1 (p - 1) := by
    intro k hk; simp only [mem_Icc] at hk ⊢
    have hnd : ¬ p ∣ g * k := hp.not_dvd_mul hgp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have hpos : 0 < r k := Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0))
    have hlt : r k < p := Nat.mod_lt _ hp.pos
    omega
  have hr_bij : ∀ f : ℕ → ℚ, ∑ k ∈ Icc 1 (p - 1), f (r k) = ∑ k ∈ Icc 1 (p - 1), f k := by
    intro f
    refine sum_bij (fun k _ => r k) hr_mem ?_ ?_ (fun _ _ => rfl)
    · intro a ha b hb hab
      simp only [mem_Icc] at ha hb
      have h1 : ((g : ZMod p) * (a : ZMod p)) = ((g : ZMod p) * (b : ZMod p)) := by
        have hga : ((g * a : ℕ) : ZMod p) = ((r a : ℕ) : ZMod p) := by
          simp [r, ZMod.natCast_mod]
        have hgb : ((g * b : ℕ) : ZMod p) = ((r b : ℕ) : ZMod p) := by
          simp [r, ZMod.natCast_mod]
        push_cast at hga hgb; rw [hga, hgb, hab]
      have hgz : (g : ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hgp
      have h2 := mul_left_cancel₀ hgz h1
      have h3 := congrArg ZMod.val h2
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h3
      exact h3
    · intro b hb; simp only [mem_Icc] at hb
      -- Pick `a` with `g * a ≡ b (mod p)`
      set a_z : ZMod p := (g : ZMod p)⁻¹ * (b : ZMod p)
      have ha_ne : a_z ≠ 0 := by
        apply mul_ne_zero (inv_ne_zero (by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hgp))
        rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      refine ⟨a_z.val, ?_, ?_⟩
      · simp only [mem_Icc]
        have hpos : 0 < a_z.val := Nat.pos_of_ne_zero (fun h0 => ha_ne (by rw [← ZMod.natCast_zmod_val a_z, h0]; simp))
        have hlt := a_z.val_lt
        omega
      · have hmul : ((g * a_z.val : ℕ) : ZMod p) = (b : ZMod p) := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val a_z]
          have hgz : (g : ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hgp
          dsimp only [a_z]
          rw [← mul_assoc, mul_inv_cancel₀ hgz, one_mul]
        have hval := congrArg ZMod.val hmul
        rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega)] at hval
        exact hval
  -- Define `S_aux := ∑ k ∈ Icc 1 (p-1), (q k : ℚ) / (r k : ℚ)^5`
  let S_aux : ℚ := ∑ k ∈ Icc 1 (p - 1), (q k : ℚ) / ((r k : ℚ) ^ 5)
  have hS_aux_int : IsPInt p S_aux := by
    apply isPInt_sum hp; intro k hk
    have hrk := mem_Icc.mp (hr_mem k hk)
    exact isPInt_div_nat hp (isPInt_of_nat (q k) hp) (by
      have hnd : ¬ p ∣ r k := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      exact fun hd => hnd (hp.dvd_of_dvd_pow hd))
  -- Equation (1): `((g : ℚ)^(p-5) - 1) * ∑ k^(p-5) ≡ -5 * p * S_aux (mod p^2)`
  have heq1 : CongP p 2 (((g : ℚ) ^ (p - 5) - 1) * ∑ k ∈ Icc 1 (p - 1), (k : ℚ) ^ (p - 5))
      ((-5 : ℚ) * (p : ℚ) * S_aux) := by
    have hL : ((g : ℚ) ^ (p - 5) - 1) * ∑ k ∈ Icc 1 (p - 1), (k : ℚ) ^ (p - 5) =
        ∑ k ∈ Icc 1 (p - 1), (((r k : ℚ) + (p : ℚ) * (q k : ℚ)) ^ (p - 5) - (r k : ℚ) ^ (p - 5)) := by
      rw [sub_mul, one_mul, mul_sum, ← hr_bij (fun x => (x : ℚ) ^ (p - 5)), ← sum_sub_distrib]
      apply sum_congr rfl; intro k _
      have hdiv : (g * k : ℕ) = r k + p * q k := (Nat.mod_add_div (g * k) p).symm
      have hdivQ : (g : ℚ) * (k : ℚ) = (r k : ℚ) + (p : ℚ) * (q k : ℚ) := by exact_mod_cast hdiv
      rw [← mul_pow, hdivQ]
    rw [hL, show (-5 : ℚ) * (p : ℚ) * S_aux = ∑ k ∈ Icc 1 (p - 1), (-5 : ℚ) * (p : ℚ) * ((q k : ℚ) / (r k : ℚ) ^ 5) by
      unfold S_aux; rw [mul_sum]]
    apply congP_sum hp
    intro k hk
    have hrk := mem_Icc.mp (hr_mem k hk)
    have hnd_r : ¬ p ∣ r k := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    -- Binomial expansion: `(r + p*q)^(p-5) - r^(p-5) ≡ (p-5)*p*q*r^(p-6) ≡ -5*p*q/r^5 (mod p^2)`
    have hbin : CongP p 2 (((r k : ℚ) + (p : ℚ) * (q k : ℚ)) ^ (p - 5) - (r k : ℚ) ^ (p - 5))
        (((p - 5 : ℕ) : ℚ) * (r k : ℚ) ^ (p - 6) * ((p : ℚ) * (q k : ℚ))) := by
      rw [add_pow]
      have hsplit : ∑ j ∈ range (p - 5 + 1), (r k : ℚ) ^ j * ((p : ℚ) * (q k : ℚ)) ^ (p - 5 - j) *
          ((p - 5).choose j : ℚ) =
          (r k : ℚ) ^ (p - 5) +
          ((p - 5 : ℕ) : ℚ) * (r k : ℚ) ^ (p - 6) * ((p : ℚ) * (q k : ℚ)) +
          ∑ j ∈ range (p - 6), (r k : ℚ) ^ j * ((p : ℚ) * (q k : ℚ)) ^ (p - 5 - j) *
            ((p - 5).choose j : ℚ) := by
        have h1 : p - 5 + 1 = (p - 6) + 1 + 1 := by omega
        rw [h1, sum_range_succ, sum_range_succ]
        have h2 : p - 6 + 1 = p - 5 := by omega
        have hch : (p - 5).choose (p - 6) = p - 5 := by
          rw [show p - 5 = (p - 6) + 1 by omega, Nat.choose_succ_self_right]
        rw [h2, show p - 5 - (p - 5) = 0 by omega, show p - 5 - (p - 6) = 1 by omega,
            Nat.choose_self, hch]; simp; ring
      rw [hsplit]
      have hsub : (r k : ℚ) ^ (p - 5) + ((p - 5 : ℕ) : ℚ) * (r k : ℚ) ^ (p - 6) * ((p : ℚ) * (q k : ℚ)) +
          (∑ j ∈ range (p - 6), (r k : ℚ) ^ j * ((p : ℚ) * (q k : ℚ)) ^ (p - 5 - j) *
            ((p - 5).choose j : ℚ)) - (r k : ℚ) ^ (p - 5) -
          ((p - 5 : ℕ) : ℚ) * (r k : ℚ) ^ (p - 6) * ((p : ℚ) * (q k : ℚ)) =
          ∑ j ∈ range (p - 6), (r k : ℚ) ^ j * ((p : ℚ) * (q k : ℚ)) ^ (p - 5 - j) *
            ((p - 5).choose j : ℚ) := by ring
      -- Every `j < p - 6` has `p - 5 - j ≥ 2`!
      have hrem : CongP p 2 (∑ j ∈ range (p - 6), (r k : ℚ) ^ j * ((p : ℚ) * (q k : ℚ)) ^ (p - 5 - j) *
          ((p - 5).choose j : ℚ)) 0 := by
        rw [show (0 : ℚ) = ∑ _j ∈ range (p - 6), (0 : ℚ) by simp]
        apply congP_sum hp; intro j hj; simp only [mem_range] at hj
        have hexp : p - 5 - j = 2 + (p - 7 - j) := by omega
        refine ⟨(r k : ℚ) ^ j * (p : ℚ) ^ (p - 7 - j) * (q k : ℚ) ^ (p - 5 - j) * ((p - 5).choose j : ℚ),
          isPInt_mul hp (isPInt_mul hp (isPInt_mul hp (isPInt_pow hp (isPInt_of_nat _ hp) _)
            (isPInt_pow hp (isPInt_of_nat _ hp) _)) (isPInt_pow hp (isPInt_of_nat _ hp) _))
            (isPInt_of_nat _ hp), ?_⟩
        rw [sub_zero, mul_pow, hexp, pow_add]; ring
      rcases hrem with ⟨t, ht, ht_eq⟩
      exact ⟨t, ht, by rw [hsub]; linarith⟩
    -- Now show `((p - 5 : ℕ) : ℚ) * (r k)^(p-6) * q k ≡ -5 * q k / (r k)^5 (mod p)`
    have hmod1 : CongP p 1 (((p - 5 : ℕ) : ℚ) * (r k : ℚ) ^ (p - 6) * (q k : ℚ))
        ((-5 : ℚ) * ((q k : ℚ) / (r k : ℚ) ^ 5)) := by
      have hr5_nd : ¬ p ∣ (r k) ^ 5 := fun hd => hnd_r (hp.dvd_of_dvd_pow hd)
      have hm5_int : IsPInt p (-5 : ℚ) := by simpa using isPInt_of_int (-5) hp
      have hdiv_int : IsPInt p ((q k : ℚ) / (r k : ℚ) ^ 5) := by
        rw [← Nat.cast_pow]; exact isPInt_div_nat hp (isPInt_of_nat _ hp) hr5_nd
      rw [← toZMod_eq_iff hp
        (isPInt_mul hp (isPInt_mul hp (isPInt_of_nat _ hp) (isPInt_pow hp (isPInt_of_nat _ hp) _)) (isPInt_of_nat _ hp))
        (isPInt_mul hp hm5_int hdiv_int)]
      rw [toZMod_mul hp (isPInt_mul hp (isPInt_of_nat _ hp) (isPInt_pow hp (isPInt_of_nat _ hp) _)) (isPInt_of_nat _ hp),
          toZMod_mul hp (isPInt_of_nat _ hp) (isPInt_pow hp (isPInt_of_nat _ hp) _),
          toZMod_pow hp (isPInt_of_nat _ hp), toZMod_nat hp, toZMod_nat hp, toZMod_nat hp,
          toZMod_mul hp hm5_int hdiv_int]
      have hm5 : toZMod p (-5 : ℚ) = (-5 : ZMod p) := by
        simpa using toZMod_eq_of_div hp (a := -5) (b := 1) hp.not_dvd_one
      have hdiv : toZMod p ((q k : ℚ) / ((r k : ℚ) ^ 5)) = (q k : ZMod p) * ((r k : ZMod p) ^ 5)⁻¹ := by
        have h := toZMod_eq_of_div hp (a := (q k : ℤ)) (b := (r k) ^ 5) hr5_nd
        simpa using h
      rw [hm5, hdiv]
      have hp5z : ((p - 5 : ℕ) : ZMod p) = (-5 : ZMod p) := by
        have h : ((p - 5 : ℕ) : ZMod p) + ((5 : ℕ) : ZMod p) = (p : ZMod p) := by
          rw [← Nat.cast_add, show p - 5 + 5 = p by omega]
        rw [ZMod.natCast_self] at h
        linear_combination h
      have hrz : (r k : ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hnd_r
      have hflt : (r k : ZMod p) ^ (p - 6) = ((r k : ZMod p) ^ 5)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← pow_add, show p - 6 + 5 = p - 1 by omega]
        exact ZMod.pow_card_sub_one_eq_one hrz
      rw [hp5z, hflt]; ring
    have hmul_p := congP_mul_p_pow (j := 1) hmod1
    refine congP_trans hp hbin ?_
    simpa [pow_one, mul_comm, mul_left_comm, mul_assoc] using hmul_p
  -- Equation (2): `((g : ℚ)⁻¹^4 - 1) * H 4 (p-1) ≡ -4 * p * S_aux (mod p^2)`
  have heq2 : CongP p 2 ((((g : ℚ) ^ 4)⁻¹ - 1) * H 4 (p - 1))
      ((-4 : ℚ) * (p : ℚ) * S_aux) := by
    have hL : (((g : ℚ) ^ 4)⁻¹ - 1) * H 4 (p - 1) =
        ∑ k ∈ Icc 1 (p - 1), (1 / ((r k : ℚ) + (p : ℚ) * (q k : ℚ)) ^ 4 - 1 / (r k : ℚ) ^ 4) := by
      unfold H
      rw [sub_mul, one_mul, mul_sum, ← hr_bij (fun x => (1 : ℚ) / (x : ℚ) ^ 4), ← sum_sub_distrib]
      apply sum_congr rfl; intro k _
      have hdiv : (g * k : ℕ) = r k + p * q k := (Nat.mod_add_div (g * k) p).symm
      have hdivQ : (g : ℚ) * (k : ℚ) = (r k : ℚ) + (p : ℚ) * (q k : ℚ) := by exact_mod_cast hdiv
      rw [← hdivQ, mul_pow]; field_simp
    rw [hL, show (-4 : ℚ) * (p : ℚ) * S_aux = ∑ k ∈ Icc 1 (p - 1), (-4 : ℚ) * (p : ℚ) * ((q k : ℚ) / (r k : ℚ) ^ 5) by
      unfold S_aux; rw [mul_sum]]
    apply congP_sum hp
    intro k hk
    have hrk := mem_Icc.mp (hr_mem k hk)
    have hnd_r : ¬ p ∣ r k := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hk_mem := mem_Icc.mp hk
    have hnd_gk : ¬ p ∣ g * k := hp.not_dvd_mul hgp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have hdiv : (g * k : ℕ) = r k + p * q k := (Nat.mod_add_div (g * k) p).symm
    have hdivQ : (g : ℚ) * (k : ℚ) = (r k : ℚ) + (p : ℚ) * (q k : ℚ) := by exact_mod_cast hdiv
    -- Exact algebraic identity:
    -- `1/(r+pq)^4 - 1/r^4 + 4pq/r^5 = p^2 * q^2 * (...) / ((r+pq)^4 * r^5)`!
    set R : ℚ := (r k : ℚ)
    set Q : ℚ := (q k : ℚ)
    have hR0 : R ≠ 0 := by simp only [R]; exact_mod_cast (show r k ≠ 0 by omega)
    have hRP0 : R + (p : ℚ) * Q ≠ 0 := by
      simp only [R, Q]; rw [← hdivQ]
      exact mul_ne_zero (by exact_mod_cast (show g ≠ 0 by omega)) (by exact_mod_cast (show k ≠ 0 by omega))
    have hnum_eq : 1 / (R + (p : ℚ) * Q) ^ 4 - 1 / R ^ 4 - (-4 : ℚ) * (p : ℚ) * (Q / R ^ 5) =
        (p : ℚ) ^ 2 * (Q ^ 2 * (10 * R ^ 3 + 20 * (p : ℚ) * Q * R ^ 2 +
          15 * (p : ℚ) ^ 2 * Q ^ 2 * R + 4 * (p : ℚ) ^ 3 * Q ^ 3) /
          ((R + (p : ℚ) * Q) ^ 4 * R ^ 5)) := by
      field_simp; ring
    refine ⟨Q ^ 2 * (10 * R ^ 3 + 20 * (p : ℚ) * Q * R ^ 2 +
        15 * (p : ℚ) ^ 2 * Q ^ 2 * R + 4 * (p : ℚ) ^ 3 * Q ^ 3) /
        ((R + (p : ℚ) * Q) ^ 4 * R ^ 5), ?_, hnum_eq⟩
    have hden_eq : (R + (p : ℚ) * Q) ^ 4 * R ^ 5 = (((g * k) ^ 4 * (r k) ^ 5 : ℕ) : ℚ) := by
      rw [← hdivQ]; push_cast; ring
    rw [hden_eq]
    apply isPInt_div_nat hp
    · exact isPInt_mul hp (isPInt_pow hp (isPInt_of_nat _ hp) 2)
        (isPInt_add hp (isPInt_add hp (isPInt_add hp
          (isPInt_mul hp (isPInt_of_nat 10 hp) (isPInt_pow hp (isPInt_of_nat _ hp) 3))
          (isPInt_mul hp (isPInt_mul hp (isPInt_mul hp (isPInt_of_nat 20 hp) (isPInt_of_nat p hp))
            (isPInt_of_nat _ hp)) (isPInt_pow hp (isPInt_of_nat _ hp) 2)))
          (isPInt_mul hp (isPInt_mul hp (isPInt_mul hp (isPInt_of_nat 15 hp) (isPInt_pow hp (isPInt_of_nat p hp) 2))
            (isPInt_pow hp (isPInt_of_nat _ hp) 2)) (isPInt_of_nat _ hp)))
          (isPInt_mul hp (isPInt_mul hp (isPInt_of_nat 4 hp) (isPInt_pow hp (isPInt_of_nat p hp) 3))
            (isPInt_pow hp (isPInt_of_nat _ hp) 3)))
    · exact hp.not_dvd_mul (fun h => hnd_gk (hp.dvd_of_dvd_pow h))
        (fun h => hnd_r (hp.dvd_of_dvd_pow h))
  -- Combine (1) and (2): `5 * ((g^4)⁻¹ - 1) * H_4 ≡ 4 * (g^(p-5) - 1) * ∑ k^(p-5) (mod p^2)`
  have hcomb : CongP p 2 (5 * (((g : ℚ) ^ 4)⁻¹ - 1) * H 4 (p - 1))
      (4 * ((g : ℚ) ^ (p - 5) - 1) * ∑ k ∈ Icc 1 (p - 1), (k : ℚ) ^ (p - 5)) := by
    have h1 := congP_mul_const hp (isPInt_of_nat 4 hp) heq1
    have h2 := congP_mul_const hp (isPInt_of_nat 5 hp) heq2
    refine congP_trans hp (b := 5 * (-4 * (p : ℚ) * S_aux)) ?_ (congP_symm ?_)
    · simpa [mul_assoc] using h2
    · convert h1 using 1 <;> ring
  -- Also `(g^4)⁻¹ ≡ g^(p-5) (mod p)` and `∑ k^(p-5) ≡ p * B_{p-5} (mod p^2)`
  have hg_cong : CongP p 1 (((g : ℚ) ^ 4)⁻¹ - 1) ((g : ℚ) ^ (p - 5) - 1) := by
    have hg4_nd : ¬ p ∣ g ^ 4 := fun h => hgp (hp.dvd_of_dvd_pow h)
    rw [← toZMod_eq_iff hp
      (isPInt_sub hp (by rw [← Nat.cast_pow]; exact isPInt_inv_nat hp hg4_nd) (isPInt_one hp))
      (isPInt_sub hp (isPInt_pow hp (isPInt_of_nat g hp) _) (isPInt_one hp))]
    have hg4_int : IsPInt p ((g : ℚ) ^ 4)⁻¹ := by
      rw [← Nat.cast_pow]; exact isPInt_inv_nat hp hg4_nd
    have hgp5_int : IsPInt p ((g : ℚ) ^ (p - 5)) := isPInt_pow hp (isPInt_of_nat g hp) _
    rw [toZMod_sub hp hg4_int (isPInt_one hp), toZMod_sub hp hgp5_int (isPInt_one hp),
        show ((g : ℚ) ^ 4)⁻¹ = ((g ^ 4 : ℕ) : ℚ)⁻¹ by push_cast; rfl,
        toZMod_inv_nat hp hg4_nd, toZMod_pow hp (isPInt_of_nat g hp), toZMod_nat hp]
    congr 1
    have hgz : (g : ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hgp
    push_cast; symm; apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, show p - 5 + 4 = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hgz
  -- And `H 4 (p-1) ≡ 0 (mod p)` (since `1/k^4 ≡ k^(p-5) mod p` and `∑ k^(p-5) ≡ 0 mod p`)!
  have hH4_mod_p : CongP p 1 (H 4 (p - 1)) 0 := by
    rw [← toZMod_eq_zero_iff hp (isPInt_H hp 4 (p - 1) (by omega))]
    unfold H
    rw [toZMod_sum hp _ _ (fun k hk => by
      simp only [mem_Icc] at hk
      rw [one_div, ← inv_pow]
      exact isPInt_pow hp (isPInt_inv_nat hp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))) 4)]
    have hcongr : ∀ k ∈ Icc 1 (p - 1),
        toZMod p ((1 : ℚ) / (k : ℚ) ^ 4) = ((k : ZMod p) ^ (p - 5)) := by
      intro k hk; simp only [mem_Icc] at hk
      have hnd : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      have hnd4 : ¬ p ∣ k ^ 4 := fun h => hnd (hp.dvd_of_dvd_pow h)
      have h := toZMod_eq_of_div hp (a := 1) (b := k ^ 4) hnd4
      simp only [Int.cast_one, Nat.cast_pow, one_mul] at h
      rw [h]
      have hkz : (k : ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hnd
      symm; apply eq_inv_of_mul_eq_one_left
      rw [← pow_add, show p - 5 + 4 = p - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one hkz
    rw [sum_congr rfl hcongr]
    exact sum_pow_zmod_eq_zero hp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  -- Replace `((g^4)⁻¹ - 1)` by `(g^(p-5) - 1)` in `hcomb` (error is `O(p) * O(p) = O(p^2)`)!
  have hswap : CongP p 2 (5 * ((g : ℚ) ^ (p - 5) - 1) * H 4 (p - 1))
      (5 * (((g : ℚ) ^ 4)⁻¹ - 1) * H 4 (p - 1)) := by
    rcases hg_cong with ⟨r1, hr1, e1⟩
    rcases hH4_mod_p with ⟨r2, hr2, e2⟩
    rw [pow_one] at e1; rw [sub_zero, pow_one] at e2
    refine ⟨-5 * r1 * r2, isPInt_mul hp (isPInt_mul hp (isPInt_of_int (-5) hp) hr1) hr2, ?_⟩
    linear_combination -5 * H 4 (p - 1) * e1 - 5 * (p : ℚ) * r1 * e2
  have hfaul := (bernoulli_isPInt_and_sum_pow_mod_p2 hp (p - 5) (by omega)).2 (by omega)
  have hcomb2 : CongP p 2 (5 * ((g : ℚ) ^ (p - 5) - 1) * H 4 (p - 1))
      (4 * ((g : ℚ) ^ (p - 5) - 1) * ((p : ℚ) * bernoulli (p - 5))) :=
    congP_trans hp (congP_trans hp hswap hcomb)
      (congP_mul_const hp (isPInt_mul hp (isPInt_of_nat 4 hp)
        (isPInt_sub hp (isPInt_pow hp (isPInt_of_nat g hp) _) (isPInt_one hp))) hfaul)
  -- Cancel `5 * (g^(p-5) - 1)` (a `p`-unit since `p ≥ 7` and `g^(p-5) ≢ 1 mod p`)!
  have h5_nd : ¬ p ∣ 5 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  -- Express `(g^(p-5) - 1)` as `c : ℕ` with `¬ p ∣ c` (since `g ≥ 1`, `g^(p-5) ≥ 1`)
  have hgp5_ge : 1 ≤ g ^ (p - 5) := Nat.one_le_pow _ _ (by omega)
  have hnd_gp5 : ¬ p ∣ (g ^ (p - 5) - 1) := by
    intro hd
    apply hg_p5_ne
    have h1 : ((g ^ (p - 5) - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_sub hgp5_ge, Nat.cast_pow, Nat.cast_one] at h1
    have h2 : (g : ZMod p) = (g_u : ZMod p) := ZMod.natCast_zmod_val g_u.val
    rw [h2] at h1
    exact sub_eq_zero.mp h1
  have hmul_cancel : CongP p 2 ((((5 * (g ^ (p - 5) - 1) : ℕ) : ℚ)) * H 4 (p - 1))
      ((((5 * (g ^ (p - 5) - 1) : ℕ) : ℚ)) * ((4 / 5 : ℚ) * (p : ℚ) * bernoulli (p - 5))) := by
    convert hcomb2 using 1 <;> (rw [Nat.cast_mul, Nat.cast_sub hgp5_ge]; push_cast; ring)
  exact congP_of_mul_nat hp (hp.not_dvd_mul h5_nd hnd_gp5) hmul_cancel



/-! ### Step 1 continued: `H_r (p - 1)` mod `p`, `p^2`, `p^3`, `p^5` -/

lemma H_mod_p_eq_zero {p r : ℕ} (hp : p.Prime) (hr1 : 1 ≤ r) (hr2 : r ≤ p - 2) :
    CongP p 1 (H r (p - 1)) 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← toZMod_eq_zero_iff hp (isPInt_H hp r (p - 1) (by omega))]
  unfold H
  rw [toZMod_sum hp _ _ (fun k hk => by
    simp only [mem_Icc] at hk
    rw [one_div, ← inv_pow]
    exact isPInt_pow hp (isPInt_inv_nat hp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))) r)]
  have hcongr : ∀ k ∈ Icc 1 (p - 1),
      toZMod p ((1 : ℚ) / (k : ℚ) ^ r) = ((k : ZMod p) ^ (p - 1 - r)) := by
    intro k hk; simp only [mem_Icc] at hk
    have hnd : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hndr : ¬ p ∣ k ^ r := fun h => hnd (hp.dvd_of_dvd_pow h)
    have h := toZMod_eq_of_div hp (a := 1) (b := k ^ r) hndr
    simp only [Int.cast_one, Nat.cast_pow, one_mul] at h
    rw [h]
    have hkz : (k : ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hnd
    symm; apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, show p - 1 - r + r = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hkz
  rw [sum_congr rfl hcongr]
  exact sum_pow_zmod_eq_zero hp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))

lemma sum_Icc_rev {α : Type*} [AddCommMonoid α] (p : ℕ) (f : ℕ → α) :
    ∑ k ∈ Icc 1 (p - 1), f (p - k) = ∑ k ∈ Icc 1 (p - 1), f k := by
  refine sum_bij (fun k _ => p - k) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk; simp only [mem_Icc] at hk ⊢; omega
  · intro a ha b hb hab; simp only [mem_Icc] at ha hb; omega
  · intro b hb; refine ⟨p - b, ?_, ?_⟩ <;> (simp only [mem_Icc] at hb ⊢; omega)

/-- Pairing relation mod `p^5`:
`2 * H_1(p-1) + p * H_2(p-1) + p^2 * H_3(p-1) + p^3 * H_4(p-1) ≡ 0 (mod p^5)`. -/
lemma H1234_pairing_mod_p5 {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    CongP p 5 (2 * H 1 (p - 1) + (p : ℚ) * H 2 (p - 1) +
      (p : ℚ) ^ 2 * H 3 (p - 1) + (p : ℚ) ^ 3 * H 4 (p - 1)) 0 := by
  have hsum : 2 * H 1 (p - 1) + (p : ℚ) * H 2 (p - 1) +
      (p : ℚ) ^ 2 * H 3 (p - 1) + (p : ℚ) ^ 3 * H 4 (p - 1) + (p : ℚ) ^ 4 * H 5 (p - 1) =
      (p : ℚ) ^ 5 * ∑ k ∈ Icc 1 (p - 1), (1 : ℚ) / ((k : ℚ) ^ 5 * ((p - k : ℕ) : ℚ)) := by
    have hH1_rev : H 1 (p - 1) = ∑ k ∈ Icc 1 (p - 1), (1 : ℚ) / ((p - k : ℕ) : ℚ) := by
      unfold H; rw [← sum_Icc_rev p (fun k => (1 : ℚ) / (k : ℚ) ^ 1)]; simp
    rw [show 2 * H 1 (p - 1) = H 1 (p - 1) + H 1 (p - 1) by ring]
    conv_lhs => arg 1; arg 1; arg 1; arg 1; arg 2; rw [hH1_rev]
    unfold H
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro k hk; simp only [mem_Icc] at hk
    have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hpk0 : ((p - k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show p - k ≠ 0 by omega)
    have hpk : ((p - k : ℕ) : ℚ) = (p : ℚ) - (k : ℚ) := by
      have : (k : ℚ) + ((p - k : ℕ) : ℚ) = (p : ℚ) := by exact_mod_cast (show k + (p - k) = p by omega)
      linarith
    rw [hpk] at hpk0 ⊢
    field_simp; ring
  have hR_int : IsPInt p (∑ k ∈ Icc 1 (p - 1), (1 : ℚ) / ((k : ℚ) ^ 5 * ((p - k : ℕ) : ℚ))) := by
    apply isPInt_sum hp; intro k hk; simp only [mem_Icc] at hk
    have hnd1 : ¬ p ∣ k ^ 5 := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
    have hnd2 : ¬ p ∣ (p - k) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    rw [show (1 : ℚ) / ((k : ℚ) ^ 5 * ((p - k : ℕ) : ℚ)) = (1 : ℚ) / (((k ^ 5 * (p - k) : ℕ) : ℚ)) by push_cast; rfl]
    exact isPInt_div_nat hp (isPInt_one hp) (hp.not_dvd_mul hnd1 hnd2)
  have h5 : CongP p 5 ((p : ℚ) ^ 4 * H 5 (p - 1)) 0 := by
    have := congP_mul_p_pow (j := 4) (H_mod_p_eq_zero hp (r := 5) (by omega) (by omega))
    simpa using this
  have htot : CongP p 5 (2 * H 1 (p - 1) + (p : ℚ) * H 2 (p - 1) +
      (p : ℚ) ^ 2 * H 3 (p - 1) + (p : ℚ) ^ 3 * H 4 (p - 1) + (p : ℚ) ^ 4 * H 5 (p - 1)) 0 :=
    ⟨∑ k ∈ Icc 1 (p - 1), (1 : ℚ) / ((k : ℚ) ^ 5 * ((p - k : ℕ) : ℚ)), hR_int, by rw [sub_zero, hsum]⟩
  have hsub := congP_sub hp htot h5
  simpa using hsub

/-- Wolstenholme's theorem: `H 1 (p - 1) ≡ 0 (mod p^2)` for prime `p ≥ 7`. -/
lemma H1_mod_p2 {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) : CongP p 2 (H 1 (p - 1)) 0 := by
  have h1 := congP_mono hp (by omega : 2 ≤ 5) (H1234_pairing_mod_p5 hp hp7)
  have h2 : CongP p 2 ((p : ℚ) * H 2 (p - 1)) 0 := by
    simpa using congP_mul_p_pow (j := 1) (H_mod_p_eq_zero hp (r := 2) (by omega) (by omega))
  have h3 : CongP p 2 ((p : ℚ) ^ 2 * H 3 (p - 1)) 0 :=
    ⟨H 3 (p - 1), isPInt_H hp 3 (p - 1) (by omega), by simp⟩
  have h4 : CongP p 2 ((p : ℚ) ^ 3 * H 4 (p - 1)) 0 :=
    ⟨(p : ℚ) * H 4 (p - 1), isPInt_mul hp (isPInt_of_nat p hp) (isPInt_H hp 4 (p - 1) (by omega)), by ring⟩
  have h2H1 : CongP p 2 (2 * H 1 (p - 1)) 0 := by
    have hsum := congP_add hp (congP_add hp h2 h3) h4
    have hsub := congP_sub hp h1 hsum
    simpa [add_assoc] using hsub
  have h2nd : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  exact congP_of_mul_nat hp h2nd (by simpa using h2H1)

/-- `H 3 (p - 1) ≡ -(6/5) * p^2 * B_{p-5} (mod p^3)` for prime `p ≥ 7`. -/
lemma H3_mod_p3 {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    CongP p 3 (H 3 (p - 1)) (-(6 / 5 : ℚ) * (p : ℚ) ^ 2 * bernoulli (p - 5)) := by
  have hsum : 2 * H 3 (p - 1) + 3 * (p : ℚ) * H 4 (p - 1) + 6 * (p : ℚ) ^ 2 * H 5 (p - 1) =
      (p : ℚ) ^ 3 * ∑ k ∈ Icc 1 (p - 1),
        (10 * (k : ℚ) ^ 2 - 15 * (p : ℚ) * (k : ℚ) + 6 * (p : ℚ) ^ 2) /
          ((k : ℚ) ^ 5 * ((p - k : ℕ) : ℚ) ^ 3) := by
    have hH3_rev : H 3 (p - 1) = ∑ k ∈ Icc 1 (p - 1), (1 : ℚ) / ((p - k : ℕ) : ℚ) ^ 3 := by
      unfold H; rw [← sum_Icc_rev p (fun k => (1 : ℚ) / (k : ℚ) ^ 3)]
    rw [show 2 * H 3 (p - 1) = H 3 (p - 1) + H 3 (p - 1) by ring]
    conv_lhs => arg 1; arg 1; arg 2; rw [hH3_rev]
    unfold H
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro k hk; simp only [mem_Icc] at hk
    have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hpk0 : ((p - k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show p - k ≠ 0 by omega)
    have hpk : ((p - k : ℕ) : ℚ) = (p : ℚ) - (k : ℚ) := by
      have : (k : ℚ) + ((p - k : ℕ) : ℚ) = (p : ℚ) := by exact_mod_cast (show k + (p - k) = p by omega)
      linarith
    rw [hpk] at hpk0 ⊢
    field_simp; ring
  have hR_int : IsPInt p (∑ k ∈ Icc 1 (p - 1),
      (10 * (k : ℚ) ^ 2 - 15 * (p : ℚ) * (k : ℚ) + 6 * (p : ℚ) ^ 2) /
        ((k : ℚ) ^ 5 * ((p - k : ℕ) : ℚ) ^ 3)) := by
    apply isPInt_sum hp; intro k hk; simp only [mem_Icc] at hk
    have hnd1 : ¬ p ∣ k ^ 5 := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
    have hnd2 : ¬ p ∣ (p - k) ^ 3 := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
    rw [show ((k : ℚ) ^ 5 * ((p - k : ℕ) : ℚ) ^ 3) = (((k ^ 5 * (p - k) ^ 3 : ℕ) : ℚ)) by push_cast; rfl]
    apply isPInt_div_nat hp _ (hp.not_dvd_mul hnd1 hnd2)
    exact isPInt_add hp (isPInt_sub hp
      (isPInt_mul hp (isPInt_of_nat 10 hp) (isPInt_pow hp (isPInt_of_nat k hp) 2))
      (isPInt_mul hp (isPInt_mul hp (isPInt_of_nat 15 hp) (isPInt_of_nat p hp)) (isPInt_of_nat k hp)))
      (isPInt_mul hp (isPInt_of_nat 6 hp) (isPInt_pow hp (isPInt_of_nat p hp) 2))
  have htot : CongP p 3 (2 * H 3 (p - 1) + 3 * (p : ℚ) * H 4 (p - 1) + 6 * (p : ℚ) ^ 2 * H 5 (p - 1)) 0 :=
    ⟨_, hR_int, by rw [sub_zero, hsum]⟩
  have h5 : CongP p 3 (6 * (p : ℚ) ^ 2 * H 5 (p - 1)) 0 := by
    have h := congP_mul_const hp (isPInt_of_nat 6 hp)
      (congP_mul_p_pow (j := 2) (H_mod_p_eq_zero hp (r := 5) (by omega) (by omega)))
    simpa [mul_assoc] using h
  have h4 : CongP p 3 (3 * (p : ℚ) * H 4 (p - 1))
      ((12 / 5 : ℚ) * (p : ℚ) ^ 2 * bernoulli (p - 5)) := by
    have h := congP_mul_const hp (isPInt_of_nat 3 hp)
      (congP_mul_p_pow (j := 1) (H4_mod_p2 hp hp7))
    convert h using 1 <;> ring
  have h2H3 : CongP p 3 (2 * H 3 (p - 1)) (-(12 / 5 : ℚ) * (p : ℚ) ^ 2 * bernoulli (p - 5)) := by
    have hsub := congP_sub hp (congP_sub hp htot h5) h4
    convert hsub using 1 <;> ring
  have h2_nd : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  apply congP_of_mul_nat hp h2_nd
  convert h2H3 using 1 <;> ring

/-! ### Step 3: Weight-5 Harmonic Sums Modulo `p` -/

/-- Helper: `H a (k - 1)` in `ZMod p` equals `∑_{j=1}^{k-1} j^(p - 1 - a)`. -/
lemma toZMod_H {p a k : ℕ} (hp : p.Prime) (hk : k < p) :
    toZMod p (H a k) = ∑ j ∈ Icc 1 k, ((j : ZMod p) ^ a)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  unfold H
  rw [toZMod_sum hp _ _ (fun j hj => by
    simp only [mem_Icc] at hj
    rw [one_div, ← inv_pow]
    exact isPInt_pow hp (isPInt_inv_nat hp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))) a)]
  apply sum_congr rfl; intro j hj; simp only [mem_Icc] at hj
  have hnd : ¬ p ∣ j := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hnda : ¬ p ∣ j ^ a := fun h => hnd (hp.dvd_of_dvd_pow h)
  have h := toZMod_eq_of_div hp (a := 1) (b := j ^ a) hnda
  simpa using h

/-- Depth-2 weight-5 sums mod `p`:
For `a + b = 5` (`1 ≤ a, b`), `∑_{k=1}^{p-1} H_a(k-1) / k^b ≡ (-1)^b / 5 * choose 5 a * B_{p-5} (mod p)`. -/
lemma depth2_wt5_mod_p {p a b : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b = 5) :
    CongP p 1 (∑ k ∈ Icc 1 (p - 1), H a (k - 1) / (k : ℚ) ^ b)
      ((-1 : ℚ) ^ b * ((Nat.choose 5 a : ℚ) / 5) * bernoulli (p - 5)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hB_int : IsPInt p (bernoulli (p - 5)) :=
    (bernoulli_isPInt_and_sum_pow_mod_p2 hp (p - 5) (by omega)).1
  have h5_nd : ¬ p ∣ 5 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hLHS_int : IsPInt p (∑ k ∈ Icc 1 (p - 1), H a (k - 1) / (k : ℚ) ^ b) := by
    apply isPInt_sum hp; intro k hk; simp only [mem_Icc] at hk
    have hnd : ¬ p ∣ k ^ b := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
    rw [← Nat.cast_pow]; exact isPInt_div_nat hp (isPInt_H hp a (k - 1) (by omega)) hnd
  have hRHS_int : IsPInt p ((-1 : ℚ) ^ b * ((Nat.choose 5 a : ℚ) / 5) * bernoulli (p - 5)) :=
    isPInt_mul hp (isPInt_mul hp (isPInt_pow hp (by simpa using isPInt_of_int (-1) hp) b)
      (isPInt_div_nat hp (isPInt_of_nat _ hp) h5_nd)) hB_int
  rw [← toZMod_eq_iff hp hLHS_int hRHS_int]
  -- Evaluate LHS in `ZMod p` using Faulhaber `sum_range_pow k (p - 1 - a)`
  have hLHS_eq : toZMod p (∑ k ∈ Icc 1 (p - 1), H a (k - 1) / (k : ℚ) ^ b) =
      ∑ k ∈ Icc 1 (p - 1),
        (∑ r ∈ range (p - a),
          toZMod p (bernoulli r) * (((p - a).choose r : ZMod p) *
            ((k : ZMod p) ^ (p - a - r + (p - 1 - b))) * ((p - a : ℕ) : ZMod p)⁻¹)) := by
    rw [toZMod_sum hp _ _ (fun k hk => by
      simp only [mem_Icc] at hk
      have hnd : ¬ p ∣ k ^ b := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
      rw [← Nat.cast_pow]; exact isPInt_div_nat hp (isPInt_H hp a (k - 1) (by omega)) hnd)]
    apply sum_congr rfl; intro k hk; simp only [mem_Icc] at hk
    have hnd_k : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hnd_kb : ¬ p ∣ k ^ b := fun h => hnd_k (hp.dvd_of_dvd_pow h)
    rw [div_eq_mul_inv, toZMod_mul hp (isPInt_H hp a (k - 1) (by omega))
      (by rw [← Nat.cast_pow]; exact isPInt_inv_nat hp hnd_kb),
      show ((k : ℚ) ^ b)⁻¹ = ((k ^ b : ℕ) : ℚ)⁻¹ by push_cast; rfl,
      toZMod_inv_nat hp hnd_kb, Nat.cast_pow]
    have hkz : (k : ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hnd_k
    have hkb : ((k : ZMod p) ^ b)⁻¹ = (k : ZMod p) ^ (p - 1 - b) := by
      symm; apply eq_inv_of_mul_eq_one_left
      rw [← pow_add, show p - 1 - b + b = p - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one hkz
    rw [hkb, toZMod_H hp (by omega)]
    -- Rewrite `∑ j ∈ Icc 1 (k-1), (j^a)⁻¹` as `∑ j ∈ range k, j^(p-1-a)`
    have hinner : ∑ j ∈ Icc 1 (k - 1), ((j : ZMod p) ^ a)⁻¹ =
        ∑ j ∈ range k, ((j : ZMod p) ^ (p - 1 - a)) := by
      rw [show range k = insert 0 (Icc 1 (k - 1)) by ext x; simp; omega]
      rw [sum_insert (by simp), Nat.cast_zero, zero_pow (by omega), zero_add]
      apply sum_congr rfl; intro j hj; simp only [mem_Icc] at hj
      have hjz : (j : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      symm; apply eq_inv_of_mul_eq_one_left
      rw [← pow_add, show p - 1 - a + a = p - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one hjz
    rw [hinner]
    -- Apply Faulhaber `sum_range_pow k (p - 1 - a)` via `toZMod`!
    have hfaul := congrArg (toZMod p) (sum_range_pow k (p - 1 - a))
    have hfaul_L : toZMod p (∑ j ∈ range k, (j : ℚ) ^ (p - 1 - a)) =
        ∑ j ∈ range k, ((j : ZMod p) ^ (p - 1 - a)) := by
      rw [toZMod_sum hp _ _ (fun j _ => isPInt_pow hp (isPInt_of_nat j hp) _)]
      simp_rw [toZMod_pow hp (isPInt_of_nat _ hp), toZMod_nat hp]
    have hpa_eq : p - 1 - a + 1 = p - a := by omega
    have hpa_nd : ¬ p ∣ (p - a) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hfaul_R : toZMod p (∑ r ∈ range (p - 1 - a + 1),
        bernoulli r * (((p - 1 - a + 1).choose r : ℚ)) * (k : ℚ) ^ (p - 1 - a + 1 - r) /
          (((p - 1 - a : ℕ) : ℚ) + 1)) =
        ∑ r ∈ range (p - a),
          toZMod p (bernoulli r) * (((p - a).choose r : ZMod p) *
            ((k : ZMod p) ^ (p - a - r)) * ((p - a : ℕ) : ZMod p)⁻¹) := by
      rw [show (((p - 1 - a : ℕ) : ℚ) + 1) = ((p - a : ℕ) : ℚ) by
        rw [← Nat.cast_add_one, hpa_eq]]
      rw [hpa_eq, toZMod_sum hp _ _ (fun r hr => by
        simp only [mem_range] at hr
        have hBr := (bernoulli_isPInt_and_sum_pow_mod_p2 hp r (by omega)).1
        exact isPInt_div_nat hp (isPInt_mul hp (isPInt_mul hp hBr (isPInt_of_nat _ hp))
          (isPInt_pow hp (isPInt_of_nat k hp) _)) hpa_nd)]
      apply sum_congr rfl; intro r hr; simp only [mem_range] at hr
      have hBr := (bernoulli_isPInt_and_sum_pow_mod_p2 hp r (by omega)).1
      rw [div_eq_mul_inv, toZMod_mul hp (isPInt_mul hp (isPInt_mul hp hBr (isPInt_of_nat _ hp))
          (isPInt_pow hp (isPInt_of_nat k hp) _)) (isPInt_inv_nat hp hpa_nd),
          toZMod_mul hp (isPInt_mul hp hBr (isPInt_of_nat _ hp)) (isPInt_pow hp (isPInt_of_nat k hp) _),
          toZMod_mul hp hBr (isPInt_of_nat _ hp), toZMod_nat hp, toZMod_pow hp (isPInt_of_nat k hp),
          toZMod_nat hp, toZMod_inv_nat hp hpa_nd]
      ring
    rw [hfaul_L, hfaul_R] at hfaul
    rw [hfaul, sum_mul]
    apply sum_congr rfl; intro r _
    rw [pow_add]; ring
  rw [hLHS_eq, sum_comm]
  -- Only `r = p - 5` survives in `∑ r ∈ range (p - a)`!
  have hmem : p - 5 ∈ range (p - a) := by simp only [mem_range]; omega
  rw [sum_eq_single (p - 5)]
  · -- At `r = p - 5`: exponent is `p - a - (p - 5) + (p - 1 - b) = p - 1`, so `k^(p-1) = 1`!
    have hexp : p - a - (p - 5) + (p - 1 - b) = p - 1 := by omega
    have hsumk : ∑ k ∈ Icc 1 (p - 1),
        toZMod p (bernoulli (p - 5)) * (((p - a).choose (p - 5) : ZMod p) *
          ((k : ZMod p) ^ (p - a - (p - 5) + (p - 1 - b))) * ((p - a : ℕ) : ZMod p)⁻¹) =
        (-1 : ZMod p) * toZMod p (bernoulli (p - 5)) *
          (((p - a).choose (p - 5) : ZMod p) * ((p - a : ℕ) : ZMod p)⁻¹) := by
      have hterm : ∀ k ∈ Icc 1 (p - 1),
          toZMod p (bernoulli (p - 5)) * (((p - a).choose (p - 5) : ZMod p) *
            ((k : ZMod p) ^ (p - a - (p - 5) + (p - 1 - b))) * ((p - a : ℕ) : ZMod p)⁻¹) =
          toZMod p (bernoulli (p - 5)) *
            (((p - a).choose (p - 5) : ZMod p) * ((p - a : ℕ) : ZMod p)⁻¹) := by
        intro k hk; simp only [mem_Icc] at hk
        have hkz : (k : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
        rw [hexp, ZMod.pow_card_sub_one_eq_one hkz]; ring
      rw [sum_congr rfl hterm, sum_const, Nat.card_Icc, show p - 1 + 1 - 1 = p - 1 by omega, nsmul_eq_mul]
      have hp1 : ((p - 1 : ℕ) : ZMod p) = (-1 : ZMod p) := by
        have h : ((p - 1 : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p) = (p : ZMod p) := by
          rw [← Nat.cast_add, show p - 1 + 1 = p by omega]
        rw [ZMod.natCast_self] at h; simp at h; linear_combination h
      rw [hp1]; ring
    rw [hsumk]
    -- Compute RHS in `ZMod p`
    have hRHS_z : toZMod p ((-1 : ℚ) ^ b * ((Nat.choose 5 a : ℚ) / 5) * bernoulli (p - 5)) =
        (-1 : ZMod p) ^ b * ((Nat.choose 5 a : ZMod p) * (5 : ZMod p)⁻¹) * toZMod p (bernoulli (p - 5)) := by
      have hm1 : IsPInt p (-1 : ℚ) := by simpa using isPInt_of_int (-1) hp
      have hdiv5 : IsPInt p ((Nat.choose 5 a : ℚ) / 5) := isPInt_div_nat hp (isPInt_of_nat _ hp) h5_nd
      have hm1_z : toZMod p (-1 : ℚ) = (-1 : ZMod p) := by
        simpa using toZMod_eq_of_div hp (a := -1) (b := 1) hp.not_dvd_one
      rw [toZMod_mul hp (isPInt_mul hp (isPInt_pow hp hm1 b) hdiv5) hB_int,
          toZMod_mul hp (isPInt_pow hp hm1 b) hdiv5,
          toZMod_pow hp hm1 b, hm1_z, div_eq_mul_inv,
          show (5 : ℚ)⁻¹ = ((5 : ℕ) : ℚ)⁻¹ by norm_num,
          toZMod_mul hp (isPInt_of_nat _ hp) (isPInt_inv_nat hp h5_nd),
          toZMod_nat hp, toZMod_inv_nat hp h5_nd]
      simp
    rw [hRHS_z]
    -- Only need `(-1) * choose (p - a) (p - 5) / (p - a) = (-1)^b * choose 5 a / 5` in `ZMod p`!
    -- Since `a ∈ {1, 2, 3, 4}`, case-split on `a`!
    have hcoeff : (-1 : ZMod p) * (((p - a).choose (p - 5) : ZMod p) * ((p - a : ℕ) : ZMod p)⁻¹) =
        (-1 : ZMod p) ^ b * ((Nat.choose 5 a : ZMod p) * (5 : ZMod p)⁻¹) := by
      have hsub_cast : ∀ c : ℕ, c < p → ((p - c : ℕ) : ZMod p) = -(c : ZMod p) := by
        intro c hc
        have h : ((p - c : ℕ) : ZMod p) + (c : ZMod p) = (p : ZMod p) := by
          rw [← Nat.cast_add, show p - c + c = p by omega]
        rw [ZMod.natCast_self] at h; linear_combination h
      have hchoose_sym : (p - a).choose (p - 5) = (p - a).choose (5 - a) := by
        rw [← Nat.choose_symm (show p - 5 ≤ p - a by omega)]
        congr 1; omega
      rw [hchoose_sym]
      have hnat_ne : ∀ c : ℕ, 1 ≤ c → c < p → ((c : ℕ) : ZMod p) ≠ 0 := fun c hc1 hc2 => by
        rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      have h5z : (5 : ZMod p) ≠ 0 := by simpa using hnat_ne 5 (by omega) (by omega)
      have h2z : (2 : ZMod p) ≠ 0 := by simpa using hnat_ne 2 (by omega) (by omega)
      have h3z : (3 : ZMod p) ≠ 0 := by simpa using hnat_ne 3 (by omega) (by omega)
      have h4z : (4 : ZMod p) ≠ 0 := by simpa using hnat_ne 4 (by omega) (by omega)
      have h6z : (6 : ZMod p) ≠ 0 := by simpa using hnat_ne 6 (by omega) (by omega)
      have h24z : (24 : ZMod p) ≠ 0 := by
        rw [show (24 : ZMod p) = 4 * 6 by norm_num]; exact mul_ne_zero h4z h6z
      have ha_cases : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
      rcases ha_cases with rfl | rfl | rfl | rfl
      · -- a = 1, b = 4
        have hb4 : b = 4 := by omega
        subst hb4
        have hch : 24 * ((p - 1).choose 4 : ℕ) = (p - 1) * (p - 2) * (p - 3) * (p - 4) := by
          rw [Nat.choose_eq_descFactorial_div_factorial]
          have h1 := Nat.mul_div_cancel' (Nat.factorial_dvd_descFactorial (p - 1) 4)
          have hfac : Nat.factorial 4 = 24 := by decide
          rw [hfac] at h1 ⊢
          rw [h1]
          simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, Nat.mul_one]
          have e1 : p - 1 - 1 = p - 2 := by omega
          have e2 : p - 1 - 2 = p - 3 := by omega
          have e3 : p - 1 - 3 = p - 4 := by omega
          rw [e1, e2, e3]; ring
        have hchZ : (24 : ZMod p) * ((p - 1).choose 4 : ZMod p) =
            ((p - 1 : ℕ) : ZMod p) * ((p - 2 : ℕ) : ZMod p) * ((p - 3 : ℕ) : ZMod p) * ((p - 4 : ℕ) : ZMod p) := by
          have := congrArg (Nat.cast (R := ZMod p)) hch; simpa [Nat.cast_mul] using this
        rw [hsub_cast 1 (by omega), hsub_cast 2 (by omega), hsub_cast 3 (by omega), hsub_cast 4 (by omega)] at hchZ
        rw [hsub_cast 1 (by omega)]
        have hch_val : ((p - 1).choose 4 : ZMod p) = 1 := by
          apply mul_left_cancel₀ h24z; rw [hchZ]; norm_num
        rw [hch_val]; norm_num [Nat.choose]; field_simp
      · -- a = 2, b = 3
        have hb3 : b = 3 := by omega
        subst hb3
        have hch : 6 * ((p - 2).choose 3 : ℕ) = (p - 2) * (p - 3) * (p - 4) := by
          rw [Nat.choose_eq_descFactorial_div_factorial]
          have h1 := Nat.mul_div_cancel' (Nat.factorial_dvd_descFactorial (p - 2) 3)
          have hfac : Nat.factorial 3 = 6 := by decide
          rw [hfac] at h1 ⊢
          rw [h1]
          simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, Nat.mul_one]
          have e1 : p - 2 - 1 = p - 3 := by omega
          have e2 : p - 2 - 2 = p - 4 := by omega
          rw [e1, e2]; ring
        have hchZ : (6 : ZMod p) * ((p - 2).choose 3 : ZMod p) =
            ((p - 2 : ℕ) : ZMod p) * ((p - 3 : ℕ) : ZMod p) * ((p - 4 : ℕ) : ZMod p) := by
          have := congrArg (Nat.cast (R := ZMod p)) hch; simpa [Nat.cast_mul] using this
        rw [hsub_cast 2 (by omega), hsub_cast 3 (by omega), hsub_cast 4 (by omega)] at hchZ
        rw [hsub_cast 2 (by omega)]
        have hch_val : ((p - 2).choose 3 : ZMod p) = -4 := by
          apply mul_left_cancel₀ h6z; rw [hchZ]; norm_num
        rw [hch_val]; norm_num [Nat.choose]; field_simp; ring
      · -- a = 3, b = 2
        have hb2 : b = 2 := by omega
        subst hb2
        have hch : 2 * ((p - 3).choose 2 : ℕ) = (p - 3) * (p - 4) := by
          rw [Nat.choose_eq_descFactorial_div_factorial]
          have h1 := Nat.mul_div_cancel' (Nat.factorial_dvd_descFactorial (p - 3) 2)
          have hfac : Nat.factorial 2 = 2 := by decide
          rw [hfac] at h1 ⊢
          rw [h1]
          simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, Nat.mul_one]
          have e1 : p - 3 - 1 = p - 4 := by omega
          rw [e1]; ring
        have hchZ : (2 : ZMod p) * ((p - 3).choose 2 : ZMod p) =
            ((p - 3 : ℕ) : ZMod p) * ((p - 4 : ℕ) : ZMod p) := by
          have := congrArg (Nat.cast (R := ZMod p)) hch; simpa [Nat.cast_mul] using this
        rw [hsub_cast 3 (by omega), hsub_cast 4 (by omega)] at hchZ
        rw [hsub_cast 3 (by omega)]
        have hch_val : ((p - 3).choose 2 : ZMod p) = 6 := by
          apply mul_left_cancel₀ h2z; rw [hchZ]; norm_num
        rw [hch_val]; norm_num [Nat.choose]; field_simp; ring
      · -- a = 4, b = 1
        have hb1 : b = 1 := by omega
        subst hb1
        have hch : (p - 4).choose 1 = p - 4 := Nat.choose_one_right _
        rw [hch, hsub_cast 4 (by omega)]
        norm_num [Nat.choose]; field_simp
    calc (-1 : ZMod p) * toZMod p (bernoulli (p - 5)) *
            (((p - a).choose (p - 5) : ZMod p) * ((p - a : ℕ) : ZMod p)⁻¹)
        = ((-1 : ZMod p) * (((p - a).choose (p - 5) : ZMod p) * ((p - a : ℕ) : ZMod p)⁻¹)) *
            toZMod p (bernoulli (p - 5)) := by ring
      _ = (-1 : ZMod p) ^ b * ((Nat.choose 5 a : ZMod p) * (5 : ZMod p)⁻¹) *
            toZMod p (bernoulli (p - 5)) := by rw [hcoeff]
  · intro r hr hne
    simp only [mem_range] at hr
    -- Factor out constants from `∑ k ∈ Icc 1 (p - 1)`
    have hfac : ∑ k ∈ Icc 1 (p - 1),
        toZMod p (bernoulli r) * (((p - a).choose r : ZMod p) *
          ((k : ZMod p) ^ (p - a - r + (p - 1 - b))) * ((p - a : ℕ) : ZMod p)⁻¹) =
        toZMod p (bernoulli r) * ((p - a).choose r : ZMod p) * ((p - a : ℕ) : ZMod p)⁻¹ *
          ∑ k ∈ Icc 1 (p - 1), ((k : ZMod p) ^ (p - a - r + (p - 1 - b))) := by
      rw [mul_sum]; apply sum_congr rfl; intro k _; ring
    rw [hfac]
    have hndvd : ¬ (p - 1) ∣ (p - a - r + (p - 1 - b)) := by
      intro hd
      rcases hd with ⟨m, hm⟩
      -- `p - a - r + (p - 1 - b) = 2*p - 6 - r`, and `0 ≤ r ≤ p - 1 - a ≤ p - 2`
      -- so `p - 4 ≤ 2*p - 6 - r ≤ 2*p - 6 < 2*(p - 1)`.
      -- Since `p ≥ 7`, `p - 4 ≥ 3 > 0`, so `m = 1`, forcing `r = p - 5`, contradiction!
      have hlt2 : p - a - r + (p - 1 - b) < 2 * (p - 1) := by omega
      have hgt0 : 0 < p - a - r + (p - 1 - b) := by omega
      have hm1 : m = 1 := by nlinarith
      subst hm1; omega
    rw [sum_pow_zmod_eq_zero hp hndvd, mul_zero]
  · intro h; exact absurd hmem h

/-- Depth-3 and Depth-4 weight-5 sums mod `p`:
- `F := ∑ H_1(k-1)/k^4 ≡ B_{p-5}`
- `E := ∑ H_2(k-1)/k^3 ≡ -2 B_{p-5}`
- `C := ∑ H_3(k-1)/k^2 ≡ 2 B_{p-5}`
- `D := ∑ H_1(k-1)^2/k^3 ≡ -B_{p-5}`
- `B := ∑ H_1(k-1)*H_2(k-1)/k^2 ≡ (1/2) B_{p-5}`
- `A := ∑ H_1(k-1)^3/k^2 ≡ (7/2) B_{p-5}`. -/
lemma F_mod_p {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    CongP p 1 (∑ k ∈ Icc 1 (p - 1), H 1 (k - 1) / (k : ℚ) ^ 4) (bernoulli (p - 5)) := by
  have h := depth2_wt5_mod_p hp hp7 (a := 1) (b := 4) (by omega) (by omega) (by omega)
  convert h using 1; norm_num [Nat.choose]

lemma E_mod_p {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    CongP p 1 (∑ k ∈ Icc 1 (p - 1), H 2 (k - 1) / (k : ℚ) ^ 3) (-2 * bernoulli (p - 5)) := by
  have h := depth2_wt5_mod_p hp hp7 (a := 2) (b := 3) (by omega) (by omega) (by omega)
  convert h using 1; norm_num [Nat.choose]

lemma C_mod_p {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    CongP p 1 (∑ k ∈ Icc 1 (p - 1), H 3 (k - 1) / (k : ℚ) ^ 2) (2 * bernoulli (p - 5)) := by
  have h := depth2_wt5_mod_p hp hp7 (a := 3) (b := 2) (by omega) (by omega) (by omega)
  convert h using 1; norm_num [Nat.choose]

/-- Symmetry of `H_r(p - k - 1)` mod `p`: `H_r(p - k - 1) ≡ (-1)^(r-1) * H_r(k) (mod p)`. -/
lemma H_rev_mod_p {p r k : ℕ} (hp : p.Prime) (hr1 : 1 ≤ r) (hr2 : r ≤ p - 2)
    (hk1 : 1 ≤ k) (hk2 : k ≤ p - 1) :
    toZMod p (H r (p - k - 1)) = (-1 : ZMod p) ^ (r - 1) * toZMod p (H r k) := by
  have : Fact p.Prime := ⟨hp⟩
  -- `H_r(p - 1) = H_r(p - k - 1) + ∑_{j = p - k}^{p - 1} 1/j^r`
  have hsplit : H r (p - 1) = H r (p - k - 1) + ∑ j ∈ Icc 1 k, (1 : ℚ) / ((p - j : ℕ) : ℚ) ^ r := by
    unfold H
    have hdisj : Disjoint (Icc 1 (p - k - 1)) (Icc (p - k) (p - 1)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_Icc] at hx1 hx2; omega
    have hunion : Icc 1 (p - 1) = Icc 1 (p - k - 1) ∪ Icc (p - k) (p - 1) := by
      ext x; simp only [mem_Icc, mem_union]; omega
    rw [hunion, sum_union hdisj]
    congr 1
    refine sum_bij (fun j _ => p - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_Icc] at hj ⊢; omega
    · intro a ha b hb hab; simp only [mem_Icc] at ha hb; omega
    · intro b hb; refine ⟨p - b, ?_, ?_⟩ <;> (simp only [mem_Icc] at hb ⊢; omega)
    · intro j hj; simp only [mem_Icc] at hj; rw [show p - (p - j) = j by omega]
  have h0 : toZMod p (H r (p - 1)) = 0 :=
    (toZMod_eq_zero_iff hp (isPInt_H hp r (p - 1) (by omega))).mpr (H_mod_p_eq_zero hp hr1 hr2)
  have hsum_int : IsPInt p (∑ j ∈ Icc 1 k, (1 : ℚ) / ((p - j : ℕ) : ℚ) ^ r) := by
    apply isPInt_sum hp; intro j hj; simp only [mem_Icc] at hj
    have hnd : ¬ p ∣ (p - j) ^ r := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
    rw [← Nat.cast_pow]; exact isPInt_div_nat hp (isPInt_one hp) hnd
  have hz := congrArg (toZMod p) hsplit
  rw [h0, toZMod_add hp (isPInt_H hp r (p - k - 1) (by omega)) hsum_int] at hz
  have hrev_val : toZMod p (∑ j ∈ Icc 1 k, (1 : ℚ) / ((p - j : ℕ) : ℚ) ^ r) =
      (-1 : ZMod p) ^ r * toZMod p (H r k) := by
    rw [toZMod_sum hp _ _ (fun j hj => by
      simp only [mem_Icc] at hj
      have hnd : ¬ p ∣ (p - j) ^ r := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
      rw [← Nat.cast_pow]; exact isPInt_div_nat hp (isPInt_one hp) hnd),
      toZMod_H hp (by omega), mul_sum]
    apply sum_congr rfl; intro j hj; simp only [mem_Icc] at hj
    have hnd : ¬ p ∣ (p - j) ^ r := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
    have h1 := toZMod_eq_of_div hp (a := 1) (b := (p - j) ^ r) hnd
    simp only [Int.cast_one, Nat.cast_pow, one_mul] at h1
    rw [h1]
    have hpj : ((p - j : ℕ) : ZMod p) = -(j : ZMod p) := by
      have h : ((p - j : ℕ) : ZMod p) + (j : ZMod p) = (p : ZMod p) := by
        rw [← Nat.cast_add, show p - j + j = p by omega]
      rw [ZMod.natCast_self] at h; linear_combination h
    rw [hpj, neg_eq_neg_one_mul, mul_pow, mul_inv]
    have hm1inv : ((-1 : ZMod p) ^ r)⁻¹ = (-1 : ZMod p) ^ r := by
      apply inv_eq_of_mul_eq_one_left; rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [hm1inv]
  rw [hrev_val] at hz
  have hneg : -((-1 : ZMod p) ^ r) = (-1 : ZMod p) ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
    ring
  linear_combination -hz + hneg * toZMod p (H r k)

/-- `D := ∑ H_1(k-1)^2 / k^3 ≡ -B_{p-5} (mod p)`. -/
lemma D_mod_p {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    CongP p 1 (∑ k ∈ Icc 1 (p - 1), (H 1 (k - 1)) ^ 2 / (k : ℚ) ^ 3) (-bernoulli (p - 5)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hB_int : IsPInt p (bernoulli (p - 5)) :=
    (bernoulli_isPInt_and_sum_pow_mod_p2 hp (p - 5) (by omega)).1
  have hD_int : IsPInt p (∑ k ∈ Icc 1 (p - 1), (H 1 (k - 1)) ^ 2 / (k : ℚ) ^ 3) := by
    apply isPInt_sum hp; intro k hk; simp only [mem_Icc] at hk
    have hnd : ¬ p ∣ k ^ 3 := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
    rw [← Nat.cast_pow]; exact isPInt_div_nat hp (isPInt_pow hp (isPInt_H hp 1 (k - 1) (by omega)) 2) hnd
  rw [← toZMod_eq_iff hp hD_int (isPInt_neg hB_int)]
  -- Work in `ZMod p`: let `Dz = toZMod p D`, `Fz = toZMod p F`, show `2 * Dz = -2 * Fz`!
  set Dz : ZMod p := ∑ k ∈ Icc 1 (p - 1), (toZMod p (H 1 (k - 1))) ^ 2 * ((k : ZMod p) ^ 3)⁻¹
  have hDz : toZMod p (∑ k ∈ Icc 1 (p - 1), (H 1 (k - 1)) ^ 2 / (k : ℚ) ^ 3) = Dz := by
    rw [toZMod_sum hp _ _ (fun k hk => by
      simp only [mem_Icc] at hk
      have hnd : ¬ p ∣ k ^ 3 := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
      rw [← Nat.cast_pow]; exact isPInt_div_nat hp (isPInt_pow hp (isPInt_H hp 1 (k - 1) (by omega)) 2) hnd)]
    apply sum_congr rfl; intro k hk; simp only [mem_Icc] at hk
    have hnd : ¬ p ∣ k ^ 3 := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
    rw [div_eq_mul_inv, toZMod_mul hp (isPInt_pow hp (isPInt_H hp 1 (k - 1) (by omega)) 2)
      (by rw [← Nat.cast_pow]; exact isPInt_inv_nat hp hnd),
      toZMod_pow hp (isPInt_H hp 1 (k - 1) (by omega)) 2,
      show ((k : ℚ) ^ 3)⁻¹ = ((k ^ 3 : ℕ) : ℚ)⁻¹ by push_cast; rfl,
      toZMod_inv_nat hp hnd, Nat.cast_pow]
  rw [hDz]
  have hrev : Dz = -Dz - 2 * toZMod p (∑ k ∈ Icc 1 (p - 1), H 1 (k - 1) / (k : ℚ) ^ 4) -
      toZMod p (H 5 (p - 1)) := by
    -- Substitute `k ↦ p - k` in `Dz`
    have h1 : Dz = ∑ k ∈ Icc 1 (p - 1),
        (toZMod p (H 1 (p - k - 1))) ^ 2 * (((p - k : ℕ) : ZMod p) ^ 3)⁻¹ := by
      unfold Dz; rw [← sum_Icc_rev p (fun k => (toZMod p (H 1 (k - 1))) ^ 2 * ((k : ZMod p) ^ 3)⁻¹)]
    have hF_z : toZMod p (∑ k ∈ Icc 1 (p - 1), H 1 (k - 1) / (k : ℚ) ^ 4) =
        ∑ k ∈ Icc 1 (p - 1), toZMod p (H 1 (k - 1)) * ((k : ZMod p) ^ 4)⁻¹ := by
      rw [toZMod_sum hp _ _ (fun k hk => by
        simp only [mem_Icc] at hk
        have hnd : ¬ p ∣ k ^ 4 := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
        rw [← Nat.cast_pow]; exact isPInt_div_nat hp (isPInt_H hp 1 (k - 1) (by omega)) hnd)]
      apply sum_congr rfl; intro k hk; simp only [mem_Icc] at hk
      have hnd : ¬ p ∣ k ^ 4 := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
      rw [div_eq_mul_inv, toZMod_mul hp (isPInt_H hp 1 (k - 1) (by omega))
        (by rw [← Nat.cast_pow]; exact isPInt_inv_nat hp hnd),
        show ((k : ℚ) ^ 4)⁻¹ = ((k ^ 4 : ℕ) : ℚ)⁻¹ by push_cast; rfl,
        toZMod_inv_nat hp hnd, Nat.cast_pow]
    rw [hF_z, toZMod_H hp (by omega)]
    conv_lhs => rw [h1]
    have hterm : ∀ k ∈ Icc 1 (p - 1),
        (toZMod p (H 1 (p - k - 1))) ^ 2 * (((p - k : ℕ) : ZMod p) ^ 3)⁻¹ =
        -((toZMod p (H 1 (k - 1))) ^ 2 * ((k : ZMod p) ^ 3)⁻¹) -
        2 * (toZMod p (H 1 (k - 1)) * ((k : ZMod p) ^ 4)⁻¹) -
        ((k : ZMod p) ^ 5)⁻¹ := by
      intro k hk; simp only [mem_Icc] at hk
      rw [H_rev_mod_p hp (r := 1) (by omega) (by omega) hk.1 hk.2]
      have hHk : toZMod p (H 1 k) = toZMod p (H 1 (k - 1)) + (k : ZMod p)⁻¹ := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have hnd : ¬ p ∣ (j + 1) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
        rw [Nat.add_sub_cancel, H_succ, pow_one, one_div, ← Nat.cast_add_one,
            toZMod_add hp (isPInt_H hp 1 j (by omega)) (isPInt_inv_nat hp hnd),
            toZMod_inv_nat hp hnd]
      have hpk : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
        have h : ((p - k : ℕ) : ZMod p) + (k : ZMod p) = (p : ZMod p) := by
          rw [← Nat.cast_add, show p - k + k = p by omega]
        rw [ZMod.natCast_self] at h; linear_combination h
      have hkz : (k : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      rw [hHk, hpk]; simp only [Nat.sub_self, pow_zero, one_mul]
      field_simp [hkz]; ring
    rw [sum_congr rfl hterm]
    simp only [sum_sub_distrib, sum_neg_distrib, ← mul_sum]; rfl
  have hF_val : toZMod p (∑ k ∈ Icc 1 (p - 1), H 1 (k - 1) / (k : ℚ) ^ 4) = toZMod p (bernoulli (p - 5)) := by
    have hF_int : IsPInt p (∑ k ∈ Icc 1 (p - 1), H 1 (k - 1) / (k : ℚ) ^ 4) := by
      apply isPInt_sum hp; intro k hk; simp only [mem_Icc] at hk
      have hnd : ¬ p ∣ k ^ 4 := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
      rw [← Nat.cast_pow]; exact isPInt_div_nat hp (isPInt_H hp 1 (k - 1) (by omega)) hnd
    exact (toZMod_eq_iff hp hF_int hB_int).mpr (F_mod_p hp hp7)
  have h5_val : toZMod p (H 5 (p - 1)) = 0 :=
    (toZMod_eq_zero_iff hp (isPInt_H hp 5 (p - 1) (by omega))).mpr (H_mod_p_eq_zero hp (r := 5) (by omega) (by omega))
  rw [hF_val, h5_val] at hrev
  have h2z : (2 : ZMod p) ≠ 0 := by
    have hnd2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have : ((2 : ℕ) : ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hnd2
    simpa using this
  have hnegB : toZMod p (-bernoulli (p - 5)) = -toZMod p (bernoulli (p - 5)) := by
    have h0 : toZMod p 0 = 0 := by simpa using toZMod_nat hp 0
    have := toZMod_sub hp (isPInt_zero hp) hB_int
    simpa [h0] using this
  rw [hnegB]
  apply mul_left_cancel₀ h2z
  linear_combination hrev

/-- `B := ∑ H_1(k-1) * H_2(k-1) / k^2 ≡ (1/2) * B_{p-5} (mod p)`. -/
lemma B_mod_p {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    CongP p 1 (∑ k ∈ Icc 1 (p - 1), H 1 (k - 1) * H 2 (k - 1) / (k : ℚ) ^ 2)
      ((1 / 2 : ℚ) * bernoulli (p - 5)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hB_int : IsPInt p (bernoulli (p - 5)) :=
    (bernoulli_isPInt_and_sum_pow_mod_p2 hp (p - 5) (by omega)).1
  have h2_nd : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hLHS_int : IsPInt p (∑ k ∈ Icc 1 (p - 1), H 1 (k - 1) * H 2 (k - 1) / (k : ℚ) ^ 2) := by
    apply isPInt_sum hp; intro k hk; simp only [mem_Icc] at hk
    have hnd : ¬ p ∣ k ^ 2 := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
    rw [← Nat.cast_pow]
    exact isPInt_div_nat hp (isPInt_mul hp (isPInt_H hp 1 (k - 1) (by omega)) (isPInt_H hp 2 (k - 1) (by omega))) hnd
  have hRHS_int : IsPInt p ((1 / 2 : ℚ) * bernoulli (p - 5)) :=
    isPInt_mul hp (isPInt_div_nat hp (isPInt_one hp) h2_nd) hB_int
  rw [← toZMod_eq_iff hp hLHS_int hRHS_int]
  set Bz : ZMod p := ∑ k ∈ Icc 1 (p - 1),
    toZMod p (H 1 (k - 1)) * toZMod p (H 2 (k - 1)) * ((k : ZMod p) ^ 2)⁻¹
  have hBz : toZMod p (∑ k ∈ Icc 1 (p - 1), H 1 (k - 1) * H 2 (k - 1) / (k : ℚ) ^ 2) = Bz := by
    rw [toZMod_sum hp _ _ (fun k hk => by
      simp only [mem_Icc] at hk
      have hnd : ¬ p ∣ k ^ 2 := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
      rw [← Nat.cast_pow]
      exact isPInt_div_nat hp (isPInt_mul hp (isPInt_H hp 1 (k - 1) (by omega)) (isPInt_H hp 2 (k - 1) (by omega))) hnd)]
    apply sum_congr rfl; intro k hk; simp only [mem_Icc] at hk
    have hnd : ¬ p ∣ k ^ 2 := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
    rw [div_eq_mul_inv, toZMod_mul hp (isPInt_mul hp (isPInt_H hp 1 (k - 1) (by omega)) (isPInt_H hp 2 (k - 1) (by omega)))
      (by rw [← Nat.cast_pow]; exact isPInt_inv_nat hp hnd),
      toZMod_mul hp (isPInt_H hp 1 (k - 1) (by omega)) (isPInt_H hp 2 (k - 1) (by omega)),
      show ((k : ℚ) ^ 2)⁻¹ = ((k ^ 2 : ℕ) : ℚ)⁻¹ by push_cast; rfl,
      toZMod_inv_nat hp hnd, Nat.cast_pow]
  rw [hBz]
  have hrev : Bz = -Bz - toZMod p (∑ k ∈ Icc 1 (p - 1), H 2 (k - 1) / (k : ℚ) ^ 3) -
      toZMod p (∑ k ∈ Icc 1 (p - 1), H 1 (k - 1) / (k : ℚ) ^ 4) - toZMod p (H 5 (p - 1)) := by
    have h1 : Bz = ∑ k ∈ Icc 1 (p - 1),
        toZMod p (H 1 (p - k - 1)) * toZMod p (H 2 (p - k - 1)) * (((p - k : ℕ) : ZMod p) ^ 2)⁻¹ := by
      unfold Bz
      rw [← sum_Icc_rev p (fun k => toZMod p (H 1 (k - 1)) * toZMod p (H 2 (k - 1)) * ((k : ZMod p) ^ 2)⁻¹)]
    have hE_z : toZMod p (∑ k ∈ Icc 1 (p - 1), H 2 (k - 1) / (k : ℚ) ^ 3) =
        ∑ k ∈ Icc 1 (p - 1), toZMod p (H 2 (k - 1)) * ((k : ZMod p) ^ 3)⁻¹ := by
      rw [toZMod_sum hp _ _ (fun k hk => by
        simp only [mem_Icc] at hk
        have hnd : ¬ p ∣ k ^ 3 := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
        rw [← Nat.cast_pow]; exact isPInt_div_nat hp (isPInt_H hp 2 (k - 1) (by omega)) hnd)]
      apply sum_congr rfl; intro k hk; simp only [mem_Icc] at hk
      have hnd : ¬ p ∣ k ^ 3 := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
      rw [div_eq_mul_inv, toZMod_mul hp (isPInt_H hp 2 (k - 1) (by omega))
        (by rw [← Nat.cast_pow]; exact isPInt_inv_nat hp hnd),
        show ((k : ℚ) ^ 3)⁻¹ = ((k ^ 3 : ℕ) : ℚ)⁻¹ by push_cast; rfl,
        toZMod_inv_nat hp hnd, Nat.cast_pow]
    have hF_z : toZMod p (∑ k ∈ Icc 1 (p - 1), H 1 (k - 1) / (k : ℚ) ^ 4) =
        ∑ k ∈ Icc 1 (p - 1), toZMod p (H 1 (k - 1)) * ((k : ZMod p) ^ 4)⁻¹ := by
      rw [toZMod_sum hp _ _ (fun k hk => by
        simp only [mem_Icc] at hk
        have hnd : ¬ p ∣ k ^ 4 := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
        rw [← Nat.cast_pow]; exact isPInt_div_nat hp (isPInt_H hp 1 (k - 1) (by omega)) hnd)]
      apply sum_congr rfl; intro k hk; simp only [mem_Icc] at hk
      have hnd : ¬ p ∣ k ^ 4 := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
      rw [div_eq_mul_inv, toZMod_mul hp (isPInt_H hp 1 (k - 1) (by omega))
        (by rw [← Nat.cast_pow]; exact isPInt_inv_nat hp hnd),
        show ((k : ℚ) ^ 4)⁻¹ = ((k ^ 4 : ℕ) : ℚ)⁻¹ by push_cast; rfl,
        toZMod_inv_nat hp hnd, Nat.cast_pow]
    rw [hE_z, hF_z, toZMod_H hp (by omega)]
    conv_lhs => rw [h1]
    have hterm : ∀ k ∈ Icc 1 (p - 1),
        toZMod p (H 1 (p - k - 1)) * toZMod p (H 2 (p - k - 1)) * (((p - k : ℕ) : ZMod p) ^ 2)⁻¹ =
        -(toZMod p (H 1 (k - 1)) * toZMod p (H 2 (k - 1)) * ((k : ZMod p) ^ 2)⁻¹) -
        toZMod p (H 2 (k - 1)) * ((k : ZMod p) ^ 3)⁻¹ -
        toZMod p (H 1 (k - 1)) * ((k : ZMod p) ^ 4)⁻¹ -
        ((k : ZMod p) ^ 5)⁻¹ := by
      intro k hk; simp only [mem_Icc] at hk
      rw [H_rev_mod_p hp (r := 1) (by omega) (by omega) hk.1 hk.2,
          H_rev_mod_p hp (r := 2) (by omega) (by omega) hk.1 hk.2]
      have hH1k : toZMod p (H 1 k) = toZMod p (H 1 (k - 1)) + (k : ZMod p)⁻¹ := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have hnd : ¬ p ∣ (j + 1) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
        rw [Nat.add_sub_cancel, H_succ, pow_one, one_div, ← Nat.cast_add_one,
            toZMod_add hp (isPInt_H hp 1 j (by omega)) (isPInt_inv_nat hp hnd),
            toZMod_inv_nat hp hnd]
      have hH2k : toZMod p (H 2 k) = toZMod p (H 2 (k - 1)) + ((k : ZMod p) ^ 2)⁻¹ := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have hnd2 : ¬ p ∣ (j + 1) ^ 2 := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
        rw [Nat.add_sub_cancel, H_succ, one_div,
            show (((j : ℚ) + 1) ^ 2)⁻¹ = (((j + 1) ^ 2 : ℕ) : ℚ)⁻¹ by push_cast; rfl,
            toZMod_add hp (isPInt_H hp 2 j (by omega)) (isPInt_inv_nat hp hnd2),
            toZMod_inv_nat hp hnd2, Nat.cast_pow]
      have hpk : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
        have h : ((p - k : ℕ) : ZMod p) + (k : ZMod p) = (p : ZMod p) := by
          rw [← Nat.cast_add, show p - k + k = p by omega]
        rw [ZMod.natCast_self] at h; linear_combination h
      have hkz : (k : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      rw [hH1k, hH2k, hpk]; norm_num
      field_simp [hkz]; ring
    rw [sum_congr rfl hterm]
    simp only [sum_sub_distrib, sum_neg_distrib]; rfl
  have hE_val : toZMod p (∑ k ∈ Icc 1 (p - 1), H 2 (k - 1) / (k : ℚ) ^ 3) = -2 * toZMod p (bernoulli (p - 5)) := by
    have hE_int : IsPInt p (∑ k ∈ Icc 1 (p - 1), H 2 (k - 1) / (k : ℚ) ^ 3) := by
      apply isPInt_sum hp; intro k hk; simp only [mem_Icc] at hk
      have hnd : ¬ p ∣ k ^ 3 := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
      rw [← Nat.cast_pow]; exact isPInt_div_nat hp (isPInt_H hp 2 (k - 1) (by omega)) hnd
    have h2B := (toZMod_eq_iff hp hE_int (isPInt_mul hp (by simpa using isPInt_of_int (-2) hp) hB_int)).mpr (E_mod_p hp hp7)
    rw [h2B, toZMod_mul hp (by simpa using isPInt_of_int (-2) hp) hB_int]
    have : toZMod p (-2 : ℚ) = (-2 : ZMod p) := by
      simpa using toZMod_eq_of_div hp (a := -2) (b := 1) hp.not_dvd_one
    rw [this]
  have hF_val : toZMod p (∑ k ∈ Icc 1 (p - 1), H 1 (k - 1) / (k : ℚ) ^ 4) = toZMod p (bernoulli (p - 5)) := by
    have hF_int : IsPInt p (∑ k ∈ Icc 1 (p - 1), H 1 (k - 1) / (k : ℚ) ^ 4) := by
      apply isPInt_sum hp; intro k hk; simp only [mem_Icc] at hk
      have hnd : ¬ p ∣ k ^ 4 := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
      rw [← Nat.cast_pow]; exact isPInt_div_nat hp (isPInt_H hp 1 (k - 1) (by omega)) hnd
    exact (toZMod_eq_iff hp hF_int hB_int).mpr (F_mod_p hp hp7)
  have h5_val : toZMod p (H 5 (p - 1)) = 0 :=
    (toZMod_eq_zero_iff hp (isPInt_H hp 5 (p - 1) (by omega))).mpr (H_mod_p_eq_zero hp (r := 5) (by omega) (by omega))
  rw [hE_val, hF_val, h5_val] at hrev
  have h2z : (2 : ZMod p) ≠ 0 := by
    have : ((2 : ℕ) : ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact h2_nd
    simpa using this
  have hRHS_z : toZMod p ((1 / 2 : ℚ) * bernoulli (p - 5)) = (2 : ZMod p)⁻¹ * toZMod p (bernoulli (p - 5)) := by
    have hhalf : IsPInt p (1 / 2 : ℚ) := by
      simpa using isPInt_div_nat hp (isPInt_one hp) h2_nd
    rw [toZMod_mul hp hhalf hB_int,
        show (1 / 2 : ℚ) = ((2 : ℕ) : ℚ)⁻¹ by norm_num, toZMod_inv_nat hp h2_nd]
    norm_num
  rw [hRHS_z]
  apply mul_left_cancel₀ h2z
  have : (2 : ZMod p) * ((2 : ZMod p)⁻¹ * toZMod p (bernoulli (p - 5))) = toZMod p (bernoulli (p - 5)) := by
    rw [← mul_assoc, mul_inv_cancel₀ h2z, one_mul]
  rw [this]; linear_combination hrev



/-! ### Step 3 (continued): `A := ∑ H_1(k-1)^3 / k^2 ≡ (7/2) * B_{p-5} (mod p)` -/


/-- Classical Pascal identity: `∑_{k=1}^m (-1)^(k-1) * choose m k / k = H_1(m)`. -/
lemma sum_alternating_choose_div (m : ℕ) :
    ∑ k ∈ Icc 1 m, (-1 : ℚ) ^ (k - 1) * (m.choose k : ℚ) / (k : ℚ) = H 1 m := by
  induction m with
  | zero => simp [H]
  | succ m ih =>
    rw [H_succ, pow_one, ← ih]
    -- Split `((m+1).choose k) = m.choose k + m.choose (k - 1)` for `k ∈ Icc 1 (m + 1)`
    have hsplit : ∑ k ∈ Icc 1 (m + 1), (-1 : ℚ) ^ (k - 1) * ((m + 1).choose k : ℚ) / (k : ℚ) =
        (∑ k ∈ Icc 1 (m + 1), (-1 : ℚ) ^ (k - 1) * (m.choose k : ℚ) / (k : ℚ)) +
        (∑ k ∈ Icc 1 (m + 1), (-1 : ℚ) ^ (k - 1) * (m.choose (k - 1) : ℚ) / (k : ℚ)) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro k hk; simp only [mem_Icc] at hk
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.cast_add]; ring
    rw [hsplit]
    have hfirst : ∑ k ∈ Icc 1 (m + 1), (-1 : ℚ) ^ (k - 1) * (m.choose k : ℚ) / (k : ℚ) =
        ∑ k ∈ Icc 1 m, (-1 : ℚ) ^ (k - 1) * (m.choose k : ℚ) / (k : ℚ) := by
      have hsub : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hsub, sum_insert (by simp only [mem_Icc]; omega)]
      simp
    have hsecond : ∑ k ∈ Icc 1 (m + 1), (-1 : ℚ) ^ (k - 1) * (m.choose (k - 1) : ℚ) / (k : ℚ) =
        1 / ((m : ℚ) + 1) := by
      have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
      have hterm : ∀ k ∈ Icc 1 (m + 1),
          (-1 : ℚ) ^ (k - 1) * (m.choose (k - 1) : ℚ) / (k : ℚ) =
          (1 / ((m : ℚ) + 1)) * ((-1 : ℚ) ^ (k - 1) * ((m + 1).choose k : ℚ)) := by
        intro k hk; simp only [mem_Icc] at hk
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have hj1 : ((j : ℚ) + 1) ≠ 0 := by positivity
        have hch : (m + 1) * m.choose j = (j + 1) * (m + 1).choose (j + 1) := by
          have := Nat.add_one_mul_choose_eq m j
          linarith [this]
        have hchQ : ((m : ℚ) + 1) * (m.choose j : ℚ) = ((j : ℚ) + 1) * ((m + 1).choose (j + 1) : ℚ) := by
          exact_mod_cast hch
        rw [Nat.add_sub_cancel]; push_cast
        field_simp [hm1, hj1]
        linear_combination hchQ
      rw [sum_congr rfl hterm, ← mul_sum]
      have hbinom : ∑ k ∈ Icc 1 (m + 1), (-1 : ℚ) ^ (k - 1) * ((m + 1).choose k : ℚ) = 1 := by
        have h0 : ∑ k ∈ range (m + 2), (-1 : ℚ) ^ k * ((m + 1).choose k : ℚ) = 0 := by
          have := add_pow (-1 : ℚ) 1 (m + 1)
          simp only [neg_add_cancel, zero_pow (Nat.succ_ne_zero m), one_pow, mul_one] at this
          rw [← this]
        rw [Finset.sum_range_succ'] at h0
        simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at h0
        have hshift : ∑ k ∈ range (m + 1), (-1 : ℚ) ^ (k + 1) * ((m + 1).choose (k + 1) : ℚ) =
            -(∑ k ∈ Icc 1 (m + 1), (-1 : ℚ) ^ (k - 1) * ((m + 1).choose k : ℚ)) := by
          rw [← sum_neg_distrib]
          refine sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
          · intro k hk; simp only [mem_range, mem_Icc] at hk ⊢; omega
          · intro a _ b _ h; omega
          · intro b hb; simp only [mem_Icc] at hb; exact ⟨b - 1, mem_range.mpr (by omega), by omega⟩
          · intro k _; simp only [Nat.add_sub_cancel, pow_succ]; ring
        rw [hshift] at h0; linarith
      rw [hbinom, mul_one]
    rw [hfirst, hsecond]

/-- Coefficients 0..3 of `∏_{j=1}^n (1 + a_j * X)` via Newton's identities. -/
lemma prod_one_add_X_coeffs {R : Type*} [CommRing R] (a : ℕ → R) (n : ℕ) :
    let Q : Polynomial R := ∏ j ∈ Icc 1 n, (1 + Polynomial.C (a j) * Polynomial.X)
    let p1 : R := ∑ j ∈ Icc 1 n, a j
    let p2 : R := ∑ j ∈ Icc 1 n, (a j) ^ 2
    let p3 : R := ∑ j ∈ Icc 1 n, (a j) ^ 3
    Q.coeff 0 = 1 ∧
    Q.coeff 1 = p1 ∧
    2 * Q.coeff 2 = p1 ^ 2 - p2 ∧
    6 * Q.coeff 3 = p1 ^ 3 - 3 * p1 * p2 + 2 * p3 := by
  induction n with
  | zero =>
    simp [Polynomial.coeff_one]
  | succ n ih =>
    rcases ih with ⟨h0, h1, h2, h3⟩
    have hins : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : n + 1 ∉ Icc 1 n := by simp only [mem_Icc]; omega
    dsimp only
    rw [hins, Finset.prod_insert hnot, Finset.sum_insert hnot, Finset.sum_insert hnot, Finset.sum_insert hnot]
    set Qn : Polynomial R := ∏ j ∈ Icc 1 n, (1 + Polynomial.C (a j) * Polynomial.X)
    set p1 : R := ∑ j ∈ Icc 1 n, a j
    set p2 : R := ∑ j ∈ Icc 1 n, (a j) ^ 2
    set p3 : R := ∑ j ∈ Icc 1 n, (a j) ^ 3
    have hmul : (1 + Polynomial.C (a (n + 1)) * Polynomial.X) * Qn =
        Qn + Polynomial.C (a (n + 1)) * (Qn * Polynomial.X) := by ring
    rw [hmul]
    have hc0 : (Qn + Polynomial.C (a (n + 1)) * (Qn * Polynomial.X)).coeff 0 = 1 := by
      simp [Polynomial.coeff_add, h0]
    have hc1 : (Qn + Polynomial.C (a (n + 1)) * (Qn * Polynomial.X)).coeff 1 = a (n + 1) + p1 := by
      simp [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X, h0, h1, add_comm]
    have hc2 : 2 * (Qn + Polynomial.C (a (n + 1)) * (Qn * Polynomial.X)).coeff 2 =
        (a (n + 1) + p1) ^ 2 - (a (n + 1) ^ 2 + p2) := by
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X]
      linear_combination h2 + 2 * a (n + 1) * h1
    have hc3 : 6 * (Qn + Polynomial.C (a (n + 1)) * (Qn * Polynomial.X)).coeff 3 =
        (a (n + 1) + p1) ^ 3 - 3 * (a (n + 1) + p1) * (a (n + 1) ^ 2 + p2) + 2 * (a (n + 1) ^ 3 + p3) := by
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X]
      linear_combination h3 + 3 * a (n + 1) * h2
    exact ⟨hc0, hc1, hc2, hc3⟩

/-- `A := ∑ H_1(k-1)^3 / k^2 ≡ (7/2) * B_{p-5} (mod p)`. -/
lemma A_mod_p {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    CongP p 1 (∑ k ∈ Icc 1 (p - 1), (H 1 (k - 1)) ^ 3 / (k : ℚ) ^ 2)
      ((7 / 2 : ℚ) * bernoulli (p - 5)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hB_int : IsPInt p (bernoulli (p - 5)) :=
    (bernoulli_isPInt_and_sum_pow_mod_p2 hp (p - 5) (by omega)).1
  have h2_nd : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hLHS_int : IsPInt p (∑ k ∈ Icc 1 (p - 1), (H 1 (k - 1)) ^ 3 / (k : ℚ) ^ 2) := by
    apply isPInt_sum hp; intro k hk; simp only [mem_Icc] at hk
    have hnd : ¬ p ∣ k ^ 2 := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
    rw [← Nat.cast_pow]
    exact isPInt_div_nat hp (isPInt_pow hp (isPInt_H hp 1 (k - 1) (by omega)) 3) hnd
  have hRHS_int : IsPInt p ((7 / 2 : ℚ) * bernoulli (p - 5)) :=
    isPInt_mul hp (isPInt_div_nat hp (isPInt_of_nat 7 hp) h2_nd) hB_int
  rw [← toZMod_eq_iff hp hLHS_int hRHS_int]
  -- Define `P(X) = ∑_{k=1}^{p-1} k^{-2} ∏_{j=1}^{k-1} (1 + j^{-1} X)` in `(ZMod p)[X]`
  let a : ℕ → ZMod p := fun j => (j : ZMod p)⁻¹
  let Q : ℕ → Polynomial (ZMod p) := fun n => ∏ j ∈ Icc 1 n, (1 + Polynomial.C (a j) * Polynomial.X)
  let P : Polynomial (ZMod p) := ∑ k ∈ Icc 1 (p - 1), Polynomial.C (((k : ZMod p) ^ 2)⁻¹) * Q (k - 1)
  -- Degree bound: `P.coeff d = 0` for `d ≥ p - 1`
  have hQ_deg : ∀ n, (Q n).natDegree ≤ n := by
    intro n
    induction n with
    | zero => simp [Q]
    | succ n ih =>
      have hins : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hnot : n + 1 ∉ Icc 1 n := by simp only [mem_Icc]; omega
      dsimp only [Q] at ih ⊢
      rw [hins, Finset.prod_insert hnot]
      have hlin : (1 + Polynomial.C (a (n + 1)) * Polynomial.X).natDegree ≤ 1 := by
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
        refine le_trans Polynomial.natDegree_mul_le ?_
        simp only [Polynomial.natDegree_C, zero_add]
        exact Polynomial.natDegree_X_le
      calc ((1 + Polynomial.C (a (n + 1)) * Polynomial.X) * ∏ j ∈ Icc 1 n, (1 + Polynomial.C (a j) * Polynomial.X)).natDegree
          ≤ (1 + Polynomial.C (a (n + 1)) * Polynomial.X).natDegree +
              (∏ j ∈ Icc 1 n, (1 + Polynomial.C (a j) * Polynomial.X)).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 1 + n := Nat.add_le_add hlin ih
        _ = n + 1 := Nat.add_comm 1 n
  have hP_deg : P.natDegree < p - 1 := by
    have hle : P.natDegree ≤ p - 2 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
      intro k hk; simp only [mem_Icc] at hk
      calc (Polynomial.C (((k : ZMod p) ^ 2)⁻¹) * Q (k - 1)).natDegree
          ≤ (Polynomial.C (((k : ZMod p) ^ 2)⁻¹)).natDegree + (Q (k - 1)).natDegree := Polynomial.natDegree_mul_le
        _ = (Q (k - 1)).natDegree := by simp
        _ ≤ k - 1 := hQ_deg (k - 1)
        _ ≤ p - 2 := by omega
    omega
  -- Evaluation formula `P.eval x = ∑ d ∈ range (p - 1), P.coeff d * x ^ d`
  have hP_eval_eq : ∀ x : ZMod p, P.eval x = ∑ d ∈ range (p - 1), P.coeff d * x ^ d := by
    intro x
    rw [Polynomial.eval_eq_sum_range' hP_deg]
  -- Evaluate `P(-m)` for `m ∈ Icc 1 (p - 1)`
  have hP_eval_neg : ∀ m ∈ Icc 1 (p - 1), P.eval (-(m : ZMod p)) = toZMod p (H 1 m) * (m : ZMod p)⁻¹ := by
    intro m hm; simp only [mem_Icc] at hm
    have hmz : (m : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    dsimp only [P]
    rw [Polynomial.eval_finsetSum]
    -- Split `Icc 1 (p - 1)` into `Icc 1 m` and `Icc (m + 1) (p - 1)`
    have hsplit : ∑ k ∈ Icc 1 (p - 1), (Polynomial.C (((k : ZMod p) ^ 2)⁻¹) * Q (k - 1)).eval (-(m : ZMod p)) =
        ∑ k ∈ Icc 1 m, (Polynomial.C (((k : ZMod p) ^ 2)⁻¹) * Q (k - 1)).eval (-(m : ZMod p)) := by
      symm
      apply Finset.sum_subset (fun k hk => by simp only [mem_Icc] at hk ⊢; omega)
      intro k hk hnot; simp only [mem_Icc] at hk hnot
      have hm_mem : m ∈ Icc 1 (k - 1) := by simp only [mem_Icc]; omega
      rw [Polynomial.eval_mul, Polynomial.eval_C]
      dsimp only [Q]
      rw [Polynomial.eval_prod]
      have hzero : ∏ j ∈ Icc 1 (k - 1), (1 + Polynomial.C (a j) * Polynomial.X).eval (-(m : ZMod p)) = 0 := by
        apply Finset.prod_eq_zero hm_mem
        simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, a, mul_neg, inv_mul_cancel₀ hmz, add_neg_cancel]
      rw [hzero, mul_zero]
    rw [hsplit]
    -- For `k ∈ Icc 1 m`, evaluate `Q (k - 1) (-m) = (-1)^(k-1) * choose (m-1) (k-1)`
    have hQ_eval : ∀ k ∈ Icc 1 m,
        (Q (k - 1)).eval (-(m : ZMod p)) = (-1 : ZMod p) ^ (k - 1) * (((m - 1).choose (k - 1) : ℕ) : ZMod p) := by
      intro k hk; simp only [mem_Icc] at hk
      dsimp only [Q]
      rw [Polynomial.eval_prod]
      -- Multiply both sides by `((k - 1).factorial : ZMod p) ≠ 0`
      have hfac_ne : (((k - 1).factorial : ℕ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact fun hd => by
          have := hp.dvd_factorial.mp hd; omega
      apply mul_left_cancel₀ hfac_ne
      -- `((k-1)! : ZMod p) = ∏ j ∈ Icc 1 (k-1), (j : ZMod p)`
      have hfac_prod : (((k - 1).factorial : ℕ) : ZMod p) = ∏ j ∈ Icc 1 (k - 1), (j : ZMod p) := by
        have hnat : (k - 1).factorial = ∏ j ∈ Icc 1 (k - 1), j := by
          clear hfac_ne; induction (k - 1) with
          | zero => simp
          | succ r ihr =>
            have hins : Icc 1 (r + 1) = insert (r + 1) (Icc 1 r) := by
              ext x; simp only [mem_Icc, mem_insert]; omega
            rw [hins, Finset.prod_insert (by simp only [mem_Icc]; omega), Nat.factorial_succ, ihr]
        rw [hnat, Nat.cast_prod]
      rw [hfac_prod, ← Finset.prod_mul_distrib]
      have hprod_eq : ∏ j ∈ Icc 1 (k - 1), (j : ZMod p) * (1 + Polynomial.C (a j) * Polynomial.X).eval (-(m : ZMod p)) =
          (-1 : ZMod p) ^ (k - 1) * ∏ j ∈ Icc 1 (k - 1), ((m - j : ℕ) : ZMod p) := by
        have hterm : ∀ j ∈ Icc 1 (k - 1),
            (j : ZMod p) * (1 + Polynomial.C (a j) * Polynomial.X).eval (-(m : ZMod p)) =
            (-1 : ZMod p) * ((m - j : ℕ) : ZMod p) := by
          intro j hj; simp only [mem_Icc] at hj
          have hjz : (j : ZMod p) ≠ 0 := by
            rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
          simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, a]
          have hmj : ((m - j : ℕ) : ZMod p) = (m : ZMod p) - (j : ZMod p) := by
            have h : ((m - j : ℕ) : ZMod p) + (j : ZMod p) = (m : ZMod p) := by
              rw [← Nat.cast_add, show m - j + j = m by omega]
            linear_combination h
          rw [hmj]; field_simp [hjz]; ring
        rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const]
        simp [Nat.card_Icc]
      rw [hprod_eq]
      -- Now `∏ j ∈ Icc 1 (k-1), (m - j) = (m - 1).descFactorial (k - 1) = (k-1)! * (m-1).choose (k-1)`
      have hdesc : ∏ j ∈ Icc 1 (k - 1), (m - j) = (m - 1).descFactorial (k - 1) := by
        have hgen : ∀ r : ℕ, r ≤ m - 1 → ∏ j ∈ Icc 1 r, (m - j) = (m - 1).descFactorial r := by
          intro r hr; induction r with
          | zero => simp
          | succ r ihr =>
            have hins : Icc 1 (r + 1) = insert (r + 1) (Icc 1 r) := by
              ext x; simp only [mem_Icc, mem_insert]; omega
            rw [hins, Finset.prod_insert (by simp only [mem_Icc]; omega), ihr (by omega),
                Nat.descFactorial_succ]
            have : m - (r + 1) = m - 1 - r := by omega
            rw [this]
        exact hgen (k - 1) (by omega)
      have hch_nat : (m - 1).descFactorial (k - 1) = (k - 1).factorial * (m - 1).choose (k - 1) := by
        rw [Nat.choose_eq_descFactorial_div_factorial]
        exact (Nat.mul_div_cancel' (Nat.factorial_dvd_descFactorial (m - 1) (k - 1))).symm
      rw [← Nat.cast_prod, hdesc, hch_nat, Nat.cast_mul, hfac_prod]
      ring
    -- Substitute `hQ_eval` and convert to `toZMod p (H 1 m) * m⁻¹`
    have hsum_eq : ∑ k ∈ Icc 1 m, (Polynomial.C (((k : ZMod p) ^ 2)⁻¹) * Q (k - 1)).eval (-(m : ZMod p)) =
        (∑ k ∈ Icc 1 m, (-1 : ZMod p) ^ (k - 1) * ((m.choose k : ℕ) : ZMod p) * (k : ZMod p)⁻¹) * (m : ZMod p)⁻¹ := by
      rw [sum_mul]
      apply sum_congr rfl; intro k hk; simp only [mem_Icc] at hk
      rw [Polynomial.eval_mul, Polynomial.eval_C, hQ_eval k (mem_Icc.mpr hk)]
      have hkz : (k : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      have hch : m * (m - 1).choose (k - 1) = k * m.choose k := by
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        linarith [Nat.add_one_mul_choose_eq m' k']
      have hchZ : (m : ZMod p) * (((m - 1).choose (k - 1) : ℕ) : ZMod p) = (k : ZMod p) * ((m.choose k : ℕ) : ZMod p) := by
        have := congrArg (Nat.cast (R := ZMod p)) hch; simpa [Nat.cast_mul] using this
      field_simp [hkz, hmz]
      linear_combination hchZ
    rw [hsum_eq]
    congr 1
    -- Show `∑ (-1)^(k-1) * choose m k * k⁻¹ = toZMod p (H 1 m)` from `sum_alternating_choose_div`
    rw [← sum_alternating_choose_div m]
    rw [toZMod_sum hp _ _ (fun k hk => by
      simp only [mem_Icc] at hk
      have hnd : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      exact isPInt_div_nat hp (isPInt_mul hp (isPInt_pow hp (by simpa using isPInt_of_int (-1) hp) _) (isPInt_of_nat _ hp)) hnd)]
    apply sum_congr rfl; intro k hk; simp only [mem_Icc] at hk
    have hnd : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hm1 : IsPInt p (-1 : ℚ) := by simpa using isPInt_of_int (-1) hp
    rw [div_eq_mul_inv,
        toZMod_mul hp (isPInt_mul hp (isPInt_pow hp hm1 _) (isPInt_of_nat _ hp)) (isPInt_inv_nat hp hnd),
        toZMod_mul hp (isPInt_pow hp hm1 _) (isPInt_of_nat _ hp),
        toZMod_pow hp hm1 _, toZMod_nat hp, toZMod_inv_nat hp hnd]
    have : toZMod p (-1 : ℚ) = (-1 : ZMod p) := by
      simpa using toZMod_eq_of_div hp (a := -1) (b := 1) hp.not_dvd_one
    rw [this]
  -- Extract `P.coeff 3` via `∑ m ∈ Icc 1 (p - 1), P.eval (-m) * (-m)^(p - 4)`
  have hP_c3 : P.coeff 3 = toZMod p (bernoulli (p - 5)) := by
    have h1 : ∑ m ∈ Icc 1 (p - 1), P.eval (-(m : ZMod p)) * (-(m : ZMod p)) ^ (p - 4) = -P.coeff 3 := by
      simp_rw [hP_eval_eq, sum_mul]
      rw [Finset.sum_comm]
      have h3mem : 3 ∈ range (p - 1) := mem_range.mpr (by omega)
      rw [Finset.sum_eq_single 3]
      · simp_rw [mul_assoc, ← pow_add, ← mul_sum]
        have hexp : 3 + (p - 4) = p - 1 := by omega
        rw [hexp]
        have hsum_neg : ∑ m ∈ Icc 1 (p - 1), (-(m : ZMod p)) ^ (p - 1) = -1 := by
          have heven : Even (p - 1) := by
            have hodd := hp.odd_of_ne_two (by omega)
            obtain ⟨t, ht⟩ := hodd; exact ⟨t, by omega⟩
          have hcongr : ∀ m ∈ Icc 1 (p - 1), (-(m : ZMod p)) ^ (p - 1) = 1 := by
            intro m hm; simp only [mem_Icc] at hm
            rw [heven.neg_pow]
            exact ZMod.pow_card_sub_one_eq_one (by
              rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
          rw [sum_congr rfl hcongr, sum_const, Nat.card_Icc, show p - 1 + 1 - 1 = p - 1 by omega, nsmul_eq_mul, mul_one]
          have h : ((p - 1 : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p) = (p : ZMod p) := by
            rw [← Nat.cast_add, show p - 1 + 1 = p by omega]
          rw [ZMod.natCast_self] at h; simp at h; linear_combination h
        rw [hsum_neg]; ring
      · intro d hd hne; simp only [mem_range] at hd
        simp_rw [mul_assoc, ← pow_add, ← mul_sum]
        have hneg : ∑ m ∈ Icc 1 (p - 1), (-(m : ZMod p)) ^ (d + (p - 4)) =
            (-1 : ZMod p) ^ (d + (p - 4)) * ∑ m ∈ Icc 1 (p - 1), (m : ZMod p) ^ (d + (p - 4)) := by
          rw [mul_sum]; apply sum_congr rfl; intro m _; rw [neg_eq_neg_one_mul, mul_pow]
        rw [hneg]
        have hndvd : ¬ (p - 1) ∣ (d + (p - 4)) := by
          intro hdv; rcases hdv with ⟨q, hq⟩
          have hlt2 : d + (p - 4) < 2 * (p - 1) := by omega
          have hgt0 : 0 < d + (p - 4) := by omega
          have hq1 : q = 1 := by nlinarith
          subst hq1; omega
        rw [sum_pow_zmod_eq_zero hp hndvd, mul_zero, mul_zero]
      · intro h; exact absurd h3mem h
    have h2 : ∑ m ∈ Icc 1 (p - 1), P.eval (-(m : ZMod p)) * (-(m : ZMod p)) ^ (p - 4) =
        -toZMod p (bernoulli (p - 5)) := by
      have hterm : ∀ m ∈ Icc 1 (p - 1),
          P.eval (-(m : ZMod p)) * (-(m : ZMod p)) ^ (p - 4) =
          -(toZMod p (H 1 (m - 1)) * ((m : ZMod p) ^ 4)⁻¹ + ((m : ZMod p) ^ 5)⁻¹) := by
        intro m hm; simp only [mem_Icc] at hm
        rw [hP_eval_neg m (mem_Icc.mpr hm)]
        have hmz : (m : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
        have hodd : Odd (p - 4) := by
          have ho := hp.odd_of_ne_two (by omega)
          obtain ⟨t, ht⟩ := ho; exact ⟨t - 2, by omega⟩
        rw [hodd.neg_pow]
        have hpow : (m : ZMod p)⁻¹ * (m : ZMod p) ^ (p - 4) = ((m : ZMod p) ^ 4)⁻¹ := by
          have hm4 : (m : ZMod p) ^ 4 ≠ 0 := pow_ne_zero 4 hmz
          apply mul_left_cancel₀ hm4
          rw [mul_inv_cancel₀ hm4]
          calc (m : ZMod p) ^ 4 * ((m : ZMod p)⁻¹ * (m : ZMod p) ^ (p - 4))
              = (m : ZMod p) ^ 3 * ((m : ZMod p) * (m : ZMod p)⁻¹) * (m : ZMod p) ^ (p - 4) := by ring
            _ = (m : ZMod p) ^ (3 + (p - 4)) := by rw [mul_inv_cancel₀ hmz, mul_one, pow_add]
            _ = (m : ZMod p) ^ (p - 1) := by rw [show 3 + (p - 4) = p - 1 by omega]
            _ = 1 := ZMod.pow_card_sub_one_eq_one hmz
        have hHm : toZMod p (H 1 m) = toZMod p (H 1 (m - 1)) + (m : ZMod p)⁻¹ := by
          obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
          have hnd : ¬ p ∣ (j + 1) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
          rw [Nat.add_sub_cancel, H_succ, pow_one, one_div, ← Nat.cast_add_one,
              toZMod_add hp (isPInt_H hp 1 j (by omega)) (isPInt_inv_nat hp hnd),
              toZMod_inv_nat hp hnd]
        calc toZMod p (H 1 m) * (m : ZMod p)⁻¹ * -(m : ZMod p) ^ (p - 4)
            = -(toZMod p (H 1 m) * ((m : ZMod p)⁻¹ * (m : ZMod p) ^ (p - 4))) := by ring
          _ = -((toZMod p (H 1 (m - 1)) + (m : ZMod p)⁻¹) * ((m : ZMod p) ^ 4)⁻¹) := by rw [hpow, hHm]
          _ = -(toZMod p (H 1 (m - 1)) * ((m : ZMod p) ^ 4)⁻¹ + ((m : ZMod p) ^ 5)⁻¹) := by
              field_simp [hmz]
      rw [sum_congr rfl hterm, sum_neg_distrib, sum_add_distrib]
      have hFz : ∑ m ∈ Icc 1 (p - 1), toZMod p (H 1 (m - 1)) * ((m : ZMod p) ^ 4)⁻¹ =
          toZMod p (bernoulli (p - 5)) := by
        have hF_int : IsPInt p (∑ k ∈ Icc 1 (p - 1), H 1 (k - 1) / (k : ℚ) ^ 4) := by
          apply isPInt_sum hp; intro k hk; simp only [mem_Icc] at hk
          have hnd : ¬ p ∣ k ^ 4 := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
          rw [← Nat.cast_pow]; exact isPInt_div_nat hp (isPInt_H hp 1 (k - 1) (by omega)) hnd
        rw [← (toZMod_eq_iff hp hF_int hB_int).mpr (F_mod_p hp hp7)]
        rw [toZMod_sum hp _ _ (fun k hk => by
          simp only [mem_Icc] at hk
          have hnd : ¬ p ∣ k ^ 4 := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
          rw [← Nat.cast_pow]; exact isPInt_div_nat hp (isPInt_H hp 1 (k - 1) (by omega)) hnd)]
        apply sum_congr rfl; intro k hk; simp only [mem_Icc] at hk
        have hnd : ¬ p ∣ k ^ 4 := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
        rw [div_eq_mul_inv, toZMod_mul hp (isPInt_H hp 1 (k - 1) (by omega))
          (by rw [← Nat.cast_pow]; exact isPInt_inv_nat hp hnd),
          show ((k : ℚ) ^ 4)⁻¹ = ((k ^ 4 : ℕ) : ℚ)⁻¹ by push_cast; rfl,
          toZMod_inv_nat hp hnd, Nat.cast_pow]
      have h5z : ∑ m ∈ Icc 1 (p - 1), ((m : ZMod p) ^ 5)⁻¹ = 0 := by
        rw [← toZMod_H hp (by omega)]
        exact (toZMod_eq_zero_iff hp (isPInt_H hp 5 (p - 1) (by omega))).mpr (H_mod_p_eq_zero hp (r := 5) (by omega) (by omega))
      rw [hFz, h5z, add_zero]
    linear_combination h1 - h2
  -- Compute `6 * P.coeff 3 = Az - 3 * Bz + 2 * Cz`
  have h6c3 : 6 * P.coeff 3 =
      toZMod p (∑ k ∈ Icc 1 (p - 1), (H 1 (k - 1)) ^ 3 / (k : ℚ) ^ 2) -
      3 * toZMod p (∑ k ∈ Icc 1 (p - 1), H 1 (k - 1) * H 2 (k - 1) / (k : ℚ) ^ 2) +
      2 * toZMod p (∑ k ∈ Icc 1 (p - 1), H 3 (k - 1) / (k : ℚ) ^ 2) := by
    have hPc3 : 6 * P.coeff 3 = ∑ k ∈ Icc 1 (p - 1), ((k : ZMod p) ^ 2)⁻¹ *
        ((toZMod p (H 1 (k - 1))) ^ 3 - 3 * toZMod p (H 1 (k - 1)) * toZMod p (H 2 (k - 1)) +
          2 * toZMod p (H 3 (k - 1))) := by
      dsimp only [P]
      rw [Polynomial.finsetSum_coeff, mul_sum]
      apply sum_congr rfl; intro k hk; simp only [mem_Icc] at hk
      rw [Polynomial.coeff_C_mul]
      have hnewt := (prod_one_add_X_coeffs a (k - 1)).2.2.2
      have hp1 : ∑ j ∈ Icc 1 (k - 1), a j = toZMod p (H 1 (k - 1)) := by
        rw [toZMod_H hp (by omega)]; simp [a]
      have hp2 : ∑ j ∈ Icc 1 (k - 1), (a j) ^ 2 = toZMod p (H 2 (k - 1)) := by
        rw [toZMod_H hp (by omega)]; simp [a, inv_pow]
      have hp3 : ∑ j ∈ Icc 1 (k - 1), (a j) ^ 3 = toZMod p (H 3 (k - 1)) := by
        rw [toZMod_H hp (by omega)]; simp [a, inv_pow]
      dsimp only [Q]
      rw [hp1, hp2, hp3] at hnewt
      calc (6 : ZMod p) * (((k : ZMod p) ^ 2)⁻¹ * (∏ j ∈ Icc 1 (k - 1), (1 + Polynomial.C (a j) * Polynomial.X)).coeff 3)
          = ((k : ZMod p) ^ 2)⁻¹ * (6 * (∏ j ∈ Icc 1 (k - 1), (1 + Polynomial.C (a j) * Polynomial.X)).coeff 3) := by ring
        _ = _ := by rw [hnewt]
    rw [hPc3]
    have hAz : toZMod p (∑ k ∈ Icc 1 (p - 1), (H 1 (k - 1)) ^ 3 / (k : ℚ) ^ 2) =
        ∑ k ∈ Icc 1 (p - 1), (toZMod p (H 1 (k - 1))) ^ 3 * ((k : ZMod p) ^ 2)⁻¹ := by
      rw [toZMod_sum hp _ _ (fun k hk => by
        simp only [mem_Icc] at hk
        have hnd : ¬ p ∣ k ^ 2 := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
        rw [← Nat.cast_pow]; exact isPInt_div_nat hp (isPInt_pow hp (isPInt_H hp 1 (k - 1) (by omega)) 3) hnd)]
      apply sum_congr rfl; intro k hk; simp only [mem_Icc] at hk
      have hnd : ¬ p ∣ k ^ 2 := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
      rw [div_eq_mul_inv, toZMod_mul hp (isPInt_pow hp (isPInt_H hp 1 (k - 1) (by omega)) 3)
        (by rw [← Nat.cast_pow]; exact isPInt_inv_nat hp hnd),
        toZMod_pow hp (isPInt_H hp 1 (k - 1) (by omega)) 3,
        show ((k : ℚ) ^ 2)⁻¹ = ((k ^ 2 : ℕ) : ℚ)⁻¹ by push_cast; rfl,
        toZMod_inv_nat hp hnd, Nat.cast_pow]
    have hBz : toZMod p (∑ k ∈ Icc 1 (p - 1), H 1 (k - 1) * H 2 (k - 1) / (k : ℚ) ^ 2) =
        ∑ k ∈ Icc 1 (p - 1), toZMod p (H 1 (k - 1)) * toZMod p (H 2 (k - 1)) * ((k : ZMod p) ^ 2)⁻¹ := by
      rw [toZMod_sum hp _ _ (fun k hk => by
        simp only [mem_Icc] at hk
        have hnd : ¬ p ∣ k ^ 2 := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
        rw [← Nat.cast_pow]
        exact isPInt_div_nat hp (isPInt_mul hp (isPInt_H hp 1 (k - 1) (by omega)) (isPInt_H hp 2 (k - 1) (by omega))) hnd)]
      apply sum_congr rfl; intro k hk; simp only [mem_Icc] at hk
      have hnd : ¬ p ∣ k ^ 2 := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
      rw [div_eq_mul_inv, toZMod_mul hp (isPInt_mul hp (isPInt_H hp 1 (k - 1) (by omega)) (isPInt_H hp 2 (k - 1) (by omega)))
        (by rw [← Nat.cast_pow]; exact isPInt_inv_nat hp hnd),
        toZMod_mul hp (isPInt_H hp 1 (k - 1) (by omega)) (isPInt_H hp 2 (k - 1) (by omega)),
        show ((k : ℚ) ^ 2)⁻¹ = ((k ^ 2 : ℕ) : ℚ)⁻¹ by push_cast; rfl,
        toZMod_inv_nat hp hnd, Nat.cast_pow]
    have hCz : toZMod p (∑ k ∈ Icc 1 (p - 1), H 3 (k - 1) / (k : ℚ) ^ 2) =
        ∑ k ∈ Icc 1 (p - 1), toZMod p (H 3 (k - 1)) * ((k : ZMod p) ^ 2)⁻¹ := by
      rw [toZMod_sum hp _ _ (fun k hk => by
        simp only [mem_Icc] at hk
        have hnd : ¬ p ∣ k ^ 2 := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
        rw [← Nat.cast_pow]; exact isPInt_div_nat hp (isPInt_H hp 3 (k - 1) (by omega)) hnd)]
      apply sum_congr rfl; intro k hk; simp only [mem_Icc] at hk
      have hnd : ¬ p ∣ k ^ 2 := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
      rw [div_eq_mul_inv, toZMod_mul hp (isPInt_H hp 3 (k - 1) (by omega))
        (by rw [← Nat.cast_pow]; exact isPInt_inv_nat hp hnd),
        show ((k : ℚ) ^ 2)⁻¹ = ((k ^ 2 : ℕ) : ℚ)⁻¹ by push_cast; rfl,
        toZMod_inv_nat hp hnd, Nat.cast_pow]
    rw [hAz, hBz, hCz, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro k _; ring
  -- Plug in `B_mod_p`, `C_mod_p`, and `hP_c3`
  have hB_val : toZMod p (∑ k ∈ Icc 1 (p - 1), H 1 (k - 1) * H 2 (k - 1) / (k : ℚ) ^ 2) =
      (2 : ZMod p)⁻¹ * toZMod p (bernoulli (p - 5)) := by
    have hB_sum_int : IsPInt p (∑ k ∈ Icc 1 (p - 1), H 1 (k - 1) * H 2 (k - 1) / (k : ℚ) ^ 2) := by
      apply isPInt_sum hp; intro k hk; simp only [mem_Icc] at hk
      have hnd : ¬ p ∣ k ^ 2 := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
      rw [← Nat.cast_pow]
      exact isPInt_div_nat hp (isPInt_mul hp (isPInt_H hp 1 (k - 1) (by omega)) (isPInt_H hp 2 (k - 1) (by omega))) hnd
    have hhalf : IsPInt p (1 / 2 : ℚ) := by simpa using isPInt_div_nat hp (isPInt_one hp) h2_nd
    rw [(toZMod_eq_iff hp hB_sum_int (isPInt_mul hp hhalf hB_int)).mpr (B_mod_p hp hp7),
        toZMod_mul hp hhalf hB_int, show (1 / 2 : ℚ) = ((2 : ℕ) : ℚ)⁻¹ by norm_num,
        toZMod_inv_nat hp h2_nd]
    norm_num
  have hC_val : toZMod p (∑ k ∈ Icc 1 (p - 1), H 3 (k - 1) / (k : ℚ) ^ 2) =
      2 * toZMod p (bernoulli (p - 5)) := by
    have hC_sum_int : IsPInt p (∑ k ∈ Icc 1 (p - 1), H 3 (k - 1) / (k : ℚ) ^ 2) := by
      apply isPInt_sum hp; intro k hk; simp only [mem_Icc] at hk
      have hnd : ¬ p ∣ k ^ 2 := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
      rw [← Nat.cast_pow]; exact isPInt_div_nat hp (isPInt_H hp 3 (k - 1) (by omega)) hnd
    have h2int : IsPInt p (2 : ℚ) := by simpa using isPInt_of_nat 2 hp
    rw [(toZMod_eq_iff hp hC_sum_int (isPInt_mul hp h2int hB_int)).mpr (C_mod_p hp hp7),
        toZMod_mul hp h2int hB_int, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, toZMod_nat hp 2]
    norm_num
  have hRHS_z : toZMod p ((7 / 2 : ℚ) * bernoulli (p - 5)) =
      7 * (2 : ZMod p)⁻¹ * toZMod p (bernoulli (p - 5)) := by
    have h72 : IsPInt p (7 / 2 : ℚ) := isPInt_div_nat hp (isPInt_of_nat 7 hp) h2_nd
    rw [toZMod_mul hp h72 hB_int,
        show (7 / 2 : ℚ) = ((7 : ℕ) : ℚ) * ((2 : ℕ) : ℚ)⁻¹ by norm_num,
        toZMod_mul hp (isPInt_of_nat 7 hp) (isPInt_inv_nat hp h2_nd),
        toZMod_nat hp 7, toZMod_inv_nat hp h2_nd]
    norm_num
  have h2z : (2 : ZMod p) ≠ 0 := by
    have : ((2 : ℕ) : ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact h2_nd
    simpa using this
  rw [hP_c3, hB_val, hC_val] at h6c3
  rw [hRHS_z]
  apply mul_left_cancel₀ h2z
  have hinv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2z
  linear_combination -2 * h6c3 - 4 * hinv * toZMod p (bernoulli (p - 5))



/-! ### Step 4: Four higher-modulus harmonic congruences mod `p^2` and `p^3` -/

/-- Helper: `∑_{k=1}^m (-1)^(k-1) * choose m k = 1` for `m ≥ 1`. -/
lemma sum_alternating_choose_eq_one {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Icc 1 m, (-1 : ℚ) ^ (k - 1) * (m.choose k : ℚ) = 1 := by
  have h0 : ∑ k ∈ range (m + 1), (-1 : ℚ) ^ k * (m.choose k : ℚ) = 0 := by
    have := add_pow (-1 : ℚ) 1 m
    simp only [neg_add_cancel, zero_pow (by omega : m ≠ 0), one_pow, mul_one] at this
    rw [← this]
  rw [Finset.sum_range_succ'] at h0
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at h0
  have hshift : ∑ k ∈ range m, (-1 : ℚ) ^ (k + 1) * (m.choose (k + 1) : ℚ) =
      -(∑ k ∈ Icc 1 m, (-1 : ℚ) ^ (k - 1) * (m.choose k : ℚ)) := by
    rw [← sum_neg_distrib]
    refine sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_range, mem_Icc] at hk ⊢; omega
    · intro a _ b _ h; omega
    · intro b hb; simp only [mem_Icc] at hb; exact ⟨b - 1, mem_range.mpr (by omega), by omega⟩
    · intro k _; simp only [Nat.add_sub_cancel, pow_succ]; ring
  rw [hshift] at h0; linarith

/-- Helper: `∑_{k=1}^{m+1} (-1)^(k-1) * choose (m+1) k * H_1(k) = 1 / (m + 1)`. -/
lemma sum_alternating_choose_mul_H1 (m : ℕ) :
    ∑ k ∈ Icc 1 (m + 1), (-1 : ℚ) ^ (k - 1) * ((m + 1).choose k : ℚ) * H 1 k =
      1 / ((m : ℚ) + 1) := by
  -- Expand `H 1 k = ∑ j ∈ Icc 1 k, 1 / j`, swap sums, telescope `∑_{k=j}^{m+1} (-1)^(k-1) C(m+1, k) = (-1)^(j-1) C(m, j-1)`
  have hexp : ∑ k ∈ Icc 1 (m + 1), (-1 : ℚ) ^ (k - 1) * ((m + 1).choose k : ℚ) * H 1 k =
      ∑ j ∈ Icc 1 (m + 1), (1 / (j : ℚ)) *
        (∑ k ∈ Icc j (m + 1), (-1 : ℚ) ^ (k - 1) * ((m + 1).choose k : ℚ)) := by
    have h1 : ∀ k ∈ Icc 1 (m + 1),
        (-1 : ℚ) ^ (k - 1) * ((m + 1).choose k : ℚ) * H 1 k =
        ∑ j ∈ Icc 1 (m + 1), if j ≤ k then (-1 : ℚ) ^ (k - 1) * ((m + 1).choose k : ℚ) * (1 / (j : ℚ)) else 0 := by
      intro k hk; simp only [mem_Icc] at hk
      unfold H; simp only [pow_one, mul_sum]
      rw [← Finset.sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext j; simp only [mem_Icc, mem_filter]; omega
    rw [sum_congr rfl h1, Finset.sum_comm]
    apply sum_congr rfl; intro j hj; simp only [mem_Icc] at hj
    rw [mul_sum, ← Finset.sum_filter]
    have hfilt : (Icc 1 (m + 1)).filter (fun k => j ≤ k) = Icc j (m + 1) := by
      ext k; simp only [mem_filter, mem_Icc]; omega
    rw [hfilt]
    apply sum_congr rfl; intro k _; ring
  rw [hexp]
  -- Telescope: `∑_{k=j}^{m+1} (-1)^(k-1) C(m+1, k) = (-1)^(j-1) C(m, j-1)`
  have htel : ∀ j ∈ Icc 1 (m + 1),
      ∑ k ∈ Icc j (m + 1), (-1 : ℚ) ^ (k - 1) * ((m + 1).choose k : ℚ) =
      (-1 : ℚ) ^ (j - 1) * (m.choose (j - 1) : ℚ) := by
    intro j hj; simp only [mem_Icc] at hj
    have hsplit : ∑ k ∈ Icc j (m + 1), (-1 : ℚ) ^ (k - 1) * ((m + 1).choose k : ℚ) =
        ∑ k ∈ Icc j (m + 1), ((-1 : ℚ) ^ (k - 1) * (m.choose (k - 1) : ℚ) -
          (-1 : ℚ) ^ k * (m.choose k : ℚ)) := by
      apply sum_congr rfl; intro k hk; simp only [mem_Icc] at hk
      obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.cast_add, pow_succ]; ring
    rw [hsplit]
    -- Standard telescoping on `Icc j (m + 1)`
    have hgen : ∀ a b : ℕ, a ≤ b → ∀ f : ℕ → ℚ,
        ∑ k ∈ Icc a b, (f (k - 1) - f k) = f (a - 1) - f b := by
      intro a b hab f
      induction b with
      | zero =>
        have ha : a = 0 := by omega
        subst ha; simp
      | succ b ihb =>
        by_cases hle : a ≤ b
        · have hins : Icc a (b + 1) = insert (b + 1) (Icc a b) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          rw [hins, sum_insert (by simp only [mem_Icc]; omega), ihb hle, Nat.add_sub_cancel]; ring
        · have hab' : a = b + 1 := by omega
          subst hab'; simp
    rw [hgen j (m + 1) hj.2 (fun k => (-1 : ℚ) ^ k * (m.choose k : ℚ))]
    simp
  rw [sum_congr rfl (fun j hj => by rw [htel j hj])]
  -- Now `∑_{j=1}^{m+1} (1/j) * (-1)^(j-1) * C(m, j-1) = (1/(m+1)) * ∑_{j=1}^{m+1} (-1)^(j-1) C(m+1, j) = 1/(m+1)`
  have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
  have hterm : ∀ j ∈ Icc 1 (m + 1),
      (1 / (j : ℚ)) * ((-1 : ℚ) ^ (j - 1) * (m.choose (j - 1) : ℚ)) =
      (1 / ((m : ℚ) + 1)) * ((-1 : ℚ) ^ (j - 1) * ((m + 1).choose j : ℚ)) := by
    intro j hj; simp only [mem_Icc] at hj
    obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩
    have hr1 : ((r : ℚ) + 1) ≠ 0 := by positivity
    have hch : (m + 1) * m.choose r = (r + 1) * (m + 1).choose (r + 1) := by
      linarith [Nat.add_one_mul_choose_eq m r]
    have hchQ : ((m : ℚ) + 1) * (m.choose r : ℚ) = ((r : ℚ) + 1) * ((m + 1).choose (r + 1) : ℚ) := by
      exact_mod_cast hch
    rw [Nat.add_sub_cancel]; push_cast
    field_simp [hm1, hr1]; linear_combination hchQ
  rw [sum_congr rfl hterm, ← mul_sum, sum_alternating_choose_eq_one (by omega), mul_one]

/-- Pascal identity 2: `∑_{k=1}^n (-1)^(k-1) * choose n k * H_1(k) / k = H_2(n)`. -/
lemma sum_alternating_choose_H1_div (n : ℕ) :
    ∑ k ∈ Icc 1 n, (-1 : ℚ) ^ (k - 1) * (n.choose k : ℚ) * H 1 k / (k : ℚ) = H 2 n := by
  induction n with
  | zero => simp [H]
  | succ m ih =>
    rw [H_succ, ← ih]
    have hsplit : ∑ k ∈ Icc 1 (m + 1), (-1 : ℚ) ^ (k - 1) * ((m + 1).choose k : ℚ) * H 1 k / (k : ℚ) =
        (∑ k ∈ Icc 1 (m + 1), (-1 : ℚ) ^ (k - 1) * (m.choose k : ℚ) * H 1 k / (k : ℚ)) +
        (∑ k ∈ Icc 1 (m + 1), (-1 : ℚ) ^ (k - 1) * (m.choose (k - 1) : ℚ) * H 1 k / (k : ℚ)) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro k hk; simp only [mem_Icc] at hk
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.cast_add]; ring
    rw [hsplit]
    have hfirst : ∑ k ∈ Icc 1 (m + 1), (-1 : ℚ) ^ (k - 1) * (m.choose k : ℚ) * H 1 k / (k : ℚ) =
        ∑ k ∈ Icc 1 m, (-1 : ℚ) ^ (k - 1) * (m.choose k : ℚ) * H 1 k / (k : ℚ) := by
      have hins : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hins, sum_insert (by simp only [mem_Icc]; omega)]; simp
    have hsecond : ∑ k ∈ Icc 1 (m + 1), (-1 : ℚ) ^ (k - 1) * (m.choose (k - 1) : ℚ) * H 1 k / (k : ℚ) =
        1 / ((m : ℚ) + 1) ^ 2 := by
      have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
      have hterm : ∀ k ∈ Icc 1 (m + 1),
          (-1 : ℚ) ^ (k - 1) * (m.choose (k - 1) : ℚ) * H 1 k / (k : ℚ) =
          (1 / ((m : ℚ) + 1)) * ((-1 : ℚ) ^ (k - 1) * ((m + 1).choose k : ℚ) * H 1 k) := by
        intro k hk; simp only [mem_Icc] at hk
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have hj1 : ((j : ℚ) + 1) ≠ 0 := by positivity
        have hch : (m + 1) * m.choose j = (j + 1) * (m + 1).choose (j + 1) := by
          linarith [Nat.add_one_mul_choose_eq m j]
        have hchQ : ((m : ℚ) + 1) * (m.choose j : ℚ) = ((j : ℚ) + 1) * ((m + 1).choose (j + 1) : ℚ) := by
          exact_mod_cast hch
        rw [Nat.add_sub_cancel]; push_cast
        field_simp [hm1, hj1]; linear_combination H 1 (j + 1) * hchQ
      rw [sum_congr rfl hterm, ← mul_sum, sum_alternating_choose_mul_H1 m]; field_simp
    rw [hfirst, hsecond]

/-- Pascal identity 3: `∑_{k=1}^n (-1)^(k-1) * choose n k / k^2 = (H_1(n)^2 + H_2(n)) / 2`. -/
lemma sum_alternating_choose_div_sq (n : ℕ) :
    ∑ k ∈ Icc 1 n, (-1 : ℚ) ^ (k - 1) * (n.choose k : ℚ) / (k : ℚ) ^ 2 =
      ((H 1 n) ^ 2 + H 2 n) / 2 := by
  induction n with
  | zero => simp [H]
  | succ m ih =>
    have hsplit : ∑ k ∈ Icc 1 (m + 1), (-1 : ℚ) ^ (k - 1) * ((m + 1).choose k : ℚ) / (k : ℚ) ^ 2 =
        (∑ k ∈ Icc 1 (m + 1), (-1 : ℚ) ^ (k - 1) * (m.choose k : ℚ) / (k : ℚ) ^ 2) +
        (∑ k ∈ Icc 1 (m + 1), (-1 : ℚ) ^ (k - 1) * (m.choose (k - 1) : ℚ) / (k : ℚ) ^ 2) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro k hk; simp only [mem_Icc] at hk
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.cast_add]; ring
    rw [hsplit]
    have hfirst : ∑ k ∈ Icc 1 (m + 1), (-1 : ℚ) ^ (k - 1) * (m.choose k : ℚ) / (k : ℚ) ^ 2 =
        ((H 1 m) ^ 2 + H 2 m) / 2 := by
      have hins : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hins, sum_insert (by simp only [mem_Icc]; omega)]; simp [ih]
    have hsecond : ∑ k ∈ Icc 1 (m + 1), (-1 : ℚ) ^ (k - 1) * (m.choose (k - 1) : ℚ) / (k : ℚ) ^ 2 =
        H 1 (m + 1) / ((m : ℚ) + 1) := by
      have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
      have hterm : ∀ k ∈ Icc 1 (m + 1),
          (-1 : ℚ) ^ (k - 1) * (m.choose (k - 1) : ℚ) / (k : ℚ) ^ 2 =
          (1 / ((m : ℚ) + 1)) * ((-1 : ℚ) ^ (k - 1) * ((m + 1).choose k : ℚ) / (k : ℚ)) := by
        intro k hk; simp only [mem_Icc] at hk
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have hj1 : ((j : ℚ) + 1) ≠ 0 := by positivity
        have hch : (m + 1) * m.choose j = (j + 1) * (m + 1).choose (j + 1) := by
          linarith [Nat.add_one_mul_choose_eq m j]
        have hchQ : ((m : ℚ) + 1) * (m.choose j : ℚ) = ((j : ℚ) + 1) * ((m + 1).choose (j + 1) : ℚ) := by
          exact_mod_cast hch
        rw [Nat.add_sub_cancel]; push_cast
        field_simp [hm1, hj1]; linear_combination hchQ
      rw [sum_congr rfl hterm, ← mul_sum, sum_alternating_choose_div (m + 1)]; ring
    rw [hfirst, hsecond, H_succ, H_succ, pow_one]; field_simp; ring

/-- Pascal identity 4: `∑_{k=1}^n (-1)^(k-1) * choose n k * H_1(k) / k^2 = ∑_{m=1}^n H_2(m) / m`. -/
lemma sum_alternating_choose_H1_div_sq (n : ℕ) :
    ∑ k ∈ Icc 1 n, (-1 : ℚ) ^ (k - 1) * (n.choose k : ℚ) * H 1 k / (k : ℚ) ^ 2 =
      ∑ m ∈ Icc 1 n, H 2 m / (m : ℚ) := by
  induction n with
  | zero => simp [H]
  | succ m ih =>
    have hsplit : ∑ k ∈ Icc 1 (m + 1), (-1 : ℚ) ^ (k - 1) * ((m + 1).choose k : ℚ) * H 1 k / (k : ℚ) ^ 2 =
        (∑ k ∈ Icc 1 (m + 1), (-1 : ℚ) ^ (k - 1) * (m.choose k : ℚ) * H 1 k / (k : ℚ) ^ 2) +
        (∑ k ∈ Icc 1 (m + 1), (-1 : ℚ) ^ (k - 1) * (m.choose (k - 1) : ℚ) * H 1 k / (k : ℚ) ^ 2) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro k hk; simp only [mem_Icc] at hk
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.cast_add]; ring
    rw [hsplit]
    have hfirst : ∑ k ∈ Icc 1 (m + 1), (-1 : ℚ) ^ (k - 1) * (m.choose k : ℚ) * H 1 k / (k : ℚ) ^ 2 =
        ∑ r ∈ Icc 1 m, H 2 r / (r : ℚ) := by
      have hins : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hins, sum_insert (by simp only [mem_Icc]; omega)]; simp [ih]
    have hsecond : ∑ k ∈ Icc 1 (m + 1), (-1 : ℚ) ^ (k - 1) * (m.choose (k - 1) : ℚ) * H 1 k / (k : ℚ) ^ 2 =
        H 2 (m + 1) / ((m : ℚ) + 1) := by
      have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
      have hterm : ∀ k ∈ Icc 1 (m + 1),
          (-1 : ℚ) ^ (k - 1) * (m.choose (k - 1) : ℚ) * H 1 k / (k : ℚ) ^ 2 =
          (1 / ((m : ℚ) + 1)) * ((-1 : ℚ) ^ (k - 1) * ((m + 1).choose k : ℚ) * H 1 k / (k : ℚ)) := by
        intro k hk; simp only [mem_Icc] at hk
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have hj1 : ((j : ℚ) + 1) ≠ 0 := by positivity
        have hch : (m + 1) * m.choose j = (j + 1) * (m + 1).choose (j + 1) := by
          linarith [Nat.add_one_mul_choose_eq m j]
        have hchQ : ((m : ℚ) + 1) * (m.choose j : ℚ) = ((j : ℚ) + 1) * ((m + 1).choose (j + 1) : ℚ) := by
          exact_mod_cast hch
        rw [Nat.add_sub_cancel]; push_cast
        field_simp [hm1, hj1]; linear_combination H 1 (j + 1) * hchQ
      rw [sum_congr rfl hterm, ← mul_sum, sum_alternating_choose_H1_div (m + 1)]; ring
    have hins : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hfirst, hsecond, hins, sum_insert (by simp only [mem_Icc]; omega)]
    push_cast; ring

/-- Expansion of `(-1)^(k-1) * choose (p - 1) k` modulo `p^4` for `1 ≤ k ≤ p - 1`. -/
lemma choose_p_sub_one_mod_p4 {p k : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (hk1 : 1 ≤ k) (hk2 : k ≤ p - 1) :
    CongP p 4 ((-1 : ℚ) ^ (k - 1) * ((p - 1).choose k : ℚ))
      (-(1 - (p : ℚ) * H 1 k + (p : ℚ) ^ 2 * ((H 1 k) ^ 2 - H 2 k) / 2 -
        (p : ℚ) ^ 3 * ((H 1 k) ^ 3 - 3 * H 1 k * H 2 k + 2 * H 3 k) / 6)) := by
  -- First prove exact identity `(-1)^(k-1) * choose (p - 1) k = -∏_{j=1}^k (1 - p / j)`
  have hexact : (-1 : ℚ) ^ (k - 1) * ((p - 1).choose k : ℚ) =
      -(∏ j ∈ Icc 1 k, (1 - (p : ℚ) / (j : ℚ))) := by
    have hfac_ne : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    apply mul_left_cancel₀ hfac_ne
    have hfac_prod : (k.factorial : ℚ) = ∏ j ∈ Icc 1 k, (j : ℚ) := by
      have hnat : k.factorial = ∏ j ∈ Icc 1 k, j := by
        clear hk1 hk2 hfac_ne; induction k with
        | zero => simp
        | succ r ihr =>
          have hins : Icc 1 (r + 1) = insert (r + 1) (Icc 1 r) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          rw [hins, Finset.prod_insert (by simp only [mem_Icc]; omega), Nat.factorial_succ, ihr]
      rw [hnat, Nat.cast_prod]
    have hch_nat : k.factorial * (p - 1).choose k = (p - 1).descFactorial k := by
      rw [Nat.choose_eq_descFactorial_div_factorial]
      exact Nat.mul_div_cancel' (Nat.factorial_dvd_descFactorial (p - 1) k)
    have hdesc : (p - 1).descFactorial k = ∏ j ∈ Icc 1 k, (p - j) := by
      have hgen : ∀ r : ℕ, r ≤ p - 1 → (p - 1).descFactorial r = ∏ j ∈ Icc 1 r, (p - j) := by
        intro r hr; induction r with
        | zero => simp
        | succ r ihr =>
          have hins : Icc 1 (r + 1) = insert (r + 1) (Icc 1 r) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          rw [hins, Finset.prod_insert (by simp only [mem_Icc]; omega), ← ihr (by omega),
              Nat.descFactorial_succ]
          have : p - (r + 1) = p - 1 - r := by omega
          rw [this]
      exact hgen k hk2
    have hLHS : (k.factorial : ℚ) * ((-1 : ℚ) ^ (k - 1) * ((p - 1).choose k : ℚ)) =
        (-1 : ℚ) ^ (k - 1) * ∏ j ∈ Icc 1 k, ((p - j : ℕ) : ℚ) := by
      have hchQ : (k.factorial : ℚ) * ((p - 1).choose k : ℚ) = ∏ j ∈ Icc 1 k, ((p - j : ℕ) : ℚ) := by
        rw [← Nat.cast_mul, hch_nat, hdesc, Nat.cast_prod]
      linear_combination (-1 : ℚ) ^ (k - 1) * hchQ
    have hRHS : (k.factorial : ℚ) * -(∏ j ∈ Icc 1 k, (1 - (p : ℚ) / (j : ℚ))) =
        (-1 : ℚ) ^ (k - 1) * ∏ j ∈ Icc 1 k, ((p - j : ℕ) : ℚ) := by
      rw [mul_neg, hfac_prod, ← Finset.prod_mul_distrib]
      have hterm : ∀ j ∈ Icc 1 k, (j : ℚ) * (1 - (p : ℚ) / (j : ℚ)) = (-1 : ℚ) * ((p - j : ℕ) : ℚ) := by
        intro j hj; simp only [mem_Icc] at hj
        have hj0 : (j : ℚ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
        have hpj : ((p - j : ℕ) : ℚ) = (p : ℚ) - (j : ℚ) := by
          have : (j : ℚ) + ((p - j : ℕ) : ℚ) = (p : ℚ) := by exact_mod_cast (show j + (p - j) = p by omega)
          linarith
        rw [hpj]; field_simp [hj0]; ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
          show k + 1 - 1 = k by omega]
      obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ]; ring
    rw [hLHS, hRHS]
  rw [hexact]
  -- Define `Q(X) = ∏_{j=1}^k (1 + (-1/j) X) ∈ ℚ[X]`
  let a : ℕ → ℚ := fun j => -(1 / (j : ℚ))
  let Q : Polynomial ℚ := ∏ j ∈ Icc 1 k, (1 + Polynomial.C (a j) * Polynomial.X)
  have hQ_eval : Q.eval (p : ℚ) = ∏ j ∈ Icc 1 k, (1 - (p : ℚ) / (j : ℚ)) := by
    dsimp only [Q]
    rw [Polynomial.eval_prod]
    apply Finset.prod_congr rfl; intro j _
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, a]; ring
  -- Every coefficient of `Q` is `IsPInt p`
  have hQ_int : ∀ d, IsPInt p (Q.coeff d) := by
    have hgen : ∀ n ≤ p - 1, ∀ d, IsPInt p ((∏ j ∈ Icc 1 n, (1 + Polynomial.C (a j) * Polynomial.X)).coeff d) := by
      intro n hn
      induction n with
      | zero =>
        intro d
        simp only [Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.prod_empty, Polynomial.coeff_one]
        split_ifs
        · exact isPInt_one hp
        · exact isPInt_zero hp
      | succ r ihr =>
        intro d
        have hins : Icc 1 (r + 1) = insert (r + 1) (Icc 1 r) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hins, Finset.prod_insert (by simp only [mem_Icc]; omega)]
        set Qr := ∏ j ∈ Icc 1 r, (1 + Polynomial.C (a j) * Polynomial.X)
        have hmul : (1 + Polynomial.C (a (r + 1)) * Polynomial.X) * Qr =
            Qr + Polynomial.C (a (r + 1)) * (Qr * Polynomial.X) := by ring
        rw [hmul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
        have ha_int : IsPInt p (a (r + 1)) := by
          dsimp only [a]; apply isPInt_neg
          exact isPInt_div_nat hp (isPInt_one hp) (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
        cases d with
        | zero =>
          rw [Polynomial.coeff_mul_X_zero, mul_zero, add_zero]
          exact ihr (by omega) 0
        | succ d' =>
          rw [Polynomial.coeff_mul_X]
          exact isPInt_add hp (ihr (by omega) (d' + 1)) (isPInt_mul hp ha_int (ihr (by omega) d'))
    exact hgen k hk2
  -- Compute coefficients 0..3 via `prod_one_add_X_coeffs`
  have hcoeffs := prod_one_add_X_coeffs a k
  have hp1 : ∑ j ∈ Icc 1 k, a j = -H 1 k := by
    unfold H; simp [a, sum_neg_distrib]
  have hp2 : ∑ j ∈ Icc 1 k, (a j) ^ 2 = H 2 k := by
    unfold H; apply sum_congr rfl; intro j _; dsimp only [a]; ring
  have hp3 : ∑ j ∈ Icc 1 k, (a j) ^ 3 = -H 3 k := by
    unfold H; rw [← sum_neg_distrib]; apply sum_congr rfl; intro j _; dsimp only [a]; ring
  have hc0 : Q.coeff 0 = 1 := hcoeffs.1
  have hc1 : Q.coeff 1 = -H 1 k := by rw [hcoeffs.2.1, hp1]
  have hc2 : Q.coeff 2 = ((H 1 k) ^ 2 - H 2 k) / 2 := by
    have h := hcoeffs.2.2.1; rw [hp1, hp2] at h; linarith
  have hc3 : Q.coeff 3 = -((H 1 k) ^ 3 - 3 * H 1 k * H 2 k + 2 * H 3 k) / 6 := by
    have h := hcoeffs.2.2.2; rw [hp1, hp2, hp3] at h; linarith
  -- Expand `Q.eval p` using `range (Q.natDegree + 5)` and split off `d = 0, 1, 2, 3`
  have hsum_eval : Q.eval (p : ℚ) =
      Q.coeff 0 + Q.coeff 1 * (p : ℚ) + Q.coeff 2 * (p : ℚ) ^ 2 + Q.coeff 3 * (p : ℚ) ^ 3 +
      (p : ℚ) ^ 4 * ∑ d ∈ range (Q.natDegree + 1), Q.coeff (d + 4) * (p : ℚ) ^ d := by
    rw [Polynomial.eval_eq_sum_range' (show Q.natDegree < Q.natDegree + 5 by omega)]
    rw [show Q.natDegree + 5 = (Q.natDegree + 1) + 4 by omega]
    -- Split `range (M + 4)` into `0, 1, 2, 3` and `d + 4`
    have hsplit4 : ∀ M : ℕ, ∀ f : ℕ → ℚ,
        ∑ d ∈ range (M + 4), f d = f 0 + f 1 + f 2 + f 3 + ∑ d ∈ range M, f (d + 4) := by
      intro M f
      rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
      ring
    rw [hsplit4 (Q.natDegree + 1) (fun d => Q.coeff d * (p : ℚ) ^ d), mul_sum]
    simp only [pow_zero, mul_one, pow_one]
    congr 1
    apply sum_congr rfl; intro d _; rw [pow_add]; ring
  refine ⟨-(∑ d ∈ range (Q.natDegree + 1), Q.coeff (d + 4) * (p : ℚ) ^ d), ?_, ?_⟩
  · apply isPInt_neg; apply isPInt_sum hp; intro d _
    exact isPInt_mul hp (hQ_int (d + 4)) (isPInt_pow hp (isPInt_of_nat p hp) d)
  · rw [← hQ_eval, hsum_eval, hc0, hc1, hc2, hc3]; ring

/-- Step 4.1: `∑_{k=1}^{p-1} H_1(k-1) / k^3 ≡ -(9/10) * p * B_{p-5} (mod p^2)`. -/
lemma sum_H1_div_cube_mod_p2 {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    CongP p 2 (∑ k ∈ Icc 1 (p - 1), H 1 (k - 1) / (k : ℚ) ^ 3)
      (-(9 / 10 : ℚ) * (p : ℚ) * bernoulli (p - 5)) := by
  have hB_int : IsPInt p (bernoulli (p - 5)) :=
    (bernoulli_isPInt_and_sum_pow_mod_p2 hp (p - 5) (by omega)).1
  -- Reverse `k ↦ p - k` and expand mod `p^2`
  have hH1_rev : ∀ k ∈ Icc 1 (p - 1),
      CongP p 2 (H 1 (p - k - 1)) (H 1 k + (p : ℚ) * H 2 k) := by
    intro k hk; simp only [mem_Icc] at hk
    -- `H 1 (p - 1) = H 1 (p - k - 1) + ∑_{j=1}^k 1 / (p - j)`
    have hsplit : H 1 (p - 1) = H 1 (p - k - 1) + ∑ j ∈ Icc 1 k, (1 : ℚ) / ((p - j : ℕ) : ℚ) := by
      unfold H; simp only [pow_one]
      have hdisj : Disjoint (Icc 1 (p - k - 1)) (Icc (p - k) (p - 1)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_Icc] at hx1 hx2; omega
      have hunion : Icc 1 (p - 1) = Icc 1 (p - k - 1) ∪ Icc (p - k) (p - 1) := by
        ext x; simp only [mem_Icc, mem_union]; omega
      rw [hunion, sum_union hdisj]; congr 1
      refine sum_bij (fun j _ => p - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [mem_Icc] at hj ⊢; omega
      · intro a ha b hb hab; simp only [mem_Icc] at ha hb; omega
      · intro b hb; refine ⟨p - b, ?_, ?_⟩ <;> (simp only [mem_Icc] at hb ⊢; omega)
      · intro j hj; simp only [mem_Icc] at hj; rw [show p - (p - j) = j by omega]
    have hsum_cong : CongP p 2 (∑ j ∈ Icc 1 k, (1 : ℚ) / ((p - j : ℕ) : ℚ))
        (-(H 1 k + (p : ℚ) * H 2 k)) := by
      rw [show -(H 1 k + (p : ℚ) * H 2 k) = ∑ j ∈ Icc 1 k, (-(1 / (j : ℚ)) - (p : ℚ) / (j : ℚ) ^ 2) by
        unfold H; simp only [pow_one, mul_sum, neg_add, ← sum_neg_distrib, ← sum_add_distrib]
        apply sum_congr rfl; intro j _; ring]
      apply congP_sum hp; intro j hj; simp only [mem_Icc] at hj
      have hj0 : (j : ℚ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
      have hpj0 : ((p - j : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show p - j ≠ 0 by omega)
      have hpj : ((p - j : ℕ) : ℚ) = (p : ℚ) - (j : ℚ) := by
        have : (j : ℚ) + ((p - j : ℕ) : ℚ) = (p : ℚ) := by exact_mod_cast (show j + (p - j) = p by omega)
        linarith
      have hnd1 : ¬ p ∣ j ^ 2 := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
      have hnd2 : ¬ p ∣ (p - j) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      refine ⟨(1 : ℚ) / ((j : ℚ) ^ 2 * ((p - j : ℕ) : ℚ)), ?_, ?_⟩
      · rw [show (1 : ℚ) / ((j : ℚ) ^ 2 * ((p - j : ℕ) : ℚ)) = (1 : ℚ) / (((j ^ 2 * (p - j) : ℕ) : ℚ)) by push_cast; rfl]
        exact isPInt_div_nat hp (isPInt_one hp) (hp.not_dvd_mul hnd1 hnd2)
      · rw [hpj] at hpj0 ⊢; field_simp [hj0, hpj0]; ring
    have h0 := H1_mod_p2 hp hp7
    have hsub := congP_sub hp h0 hsum_cong
    convert hsub using 1 <;> linarith
  -- Now expand `H 1 (p - k - 1) / (p - k)^3` mod `p^2`
  have hterm_cong : ∀ k ∈ Icc 1 (p - 1),
      CongP p 2 (H 1 (p - k - 1) / ((p - k : ℕ) : ℚ) ^ 3)
        (-(H 1 (k - 1) / (k : ℚ) ^ 3) - 1 / (k : ℚ) ^ 4 -
          (p : ℚ) * (H 2 (k - 1) / (k : ℚ) ^ 3) - 3 * (p : ℚ) * (H 1 (k - 1) / (k : ℚ) ^ 4) -
          4 * (p : ℚ) / (k : ℚ) ^ 5) := by
    intro k hk; simp only [mem_Icc] at hk
    have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hpk0 : ((p - k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show p - k ≠ 0 by omega)
    have hpk : ((p - k : ℕ) : ℚ) = (p : ℚ) - (k : ℚ) := by
      have : (k : ℚ) + ((p - k : ℕ) : ℚ) = (p : ℚ) := by exact_mod_cast (show k + (p - k) = p by omega)
      linarith
    have hinv3 : CongP p 2 (1 / ((p - k : ℕ) : ℚ) ^ 3) (-(1 / (k : ℚ) ^ 3) - 3 * (p : ℚ) / (k : ℚ) ^ 4) := by
      have hnd1 : ¬ p ∣ k ^ 4 := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
      have hnd2 : ¬ p ∣ (p - k) ^ 3 := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
      refine ⟨(3 * (p : ℚ) ^ 2 - 8 * (p : ℚ) * (k : ℚ) + 6 * (k : ℚ) ^ 2) / ((k : ℚ) ^ 4 * ((p - k : ℕ) : ℚ) ^ 3), ?_, ?_⟩
      · rw [show ((k : ℚ) ^ 4 * ((p - k : ℕ) : ℚ) ^ 3) = (((k ^ 4 * (p - k) ^ 3 : ℕ) : ℚ)) by push_cast; rfl]
        apply isPInt_div_nat hp _ (hp.not_dvd_mul hnd1 hnd2)
        exact isPInt_add hp (isPInt_sub hp
          (isPInt_mul hp (isPInt_of_nat 3 hp) (isPInt_pow hp (isPInt_of_nat p hp) 2))
          (isPInt_mul hp (isPInt_mul hp (isPInt_of_nat 8 hp) (isPInt_of_nat p hp)) (isPInt_of_nat k hp)))
          (isPInt_mul hp (isPInt_of_nat 6 hp) (isPInt_pow hp (isPInt_of_nat k hp) 2))
      · rw [hpk] at hpk0 ⊢; field_simp [hk0, hpk0]; ring
    have hmul := congP_mul hp
      (isPInt_add hp (isPInt_H hp 1 k (by omega)) (isPInt_mul hp (isPInt_of_nat p hp) (isPInt_H hp 2 k (by omega))))
      (by
        have hnd : ¬ p ∣ (p - k) ^ 3 := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
        rw [← Nat.cast_pow]; exact isPInt_div_nat hp (isPInt_one hp) hnd)
      (hH1_rev k (mem_Icc.mpr hk)) hinv3
    have hH1k : H 1 k = H 1 (k - 1) + 1 / (k : ℚ) := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel, H_succ, pow_one]; push_cast; rfl
    have hH2k : H 2 k = H 2 (k - 1) + 1 / (k : ℚ) ^ 2 := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel, H_succ]; push_cast; rfl
    have hdrop : CongP p 2 ((H 1 k + (p : ℚ) * H 2 k) * (-(1 / (k : ℚ) ^ 3) - 3 * (p : ℚ) / (k : ℚ) ^ 4))
        (-(H 1 (k - 1) / (k : ℚ) ^ 3) - 1 / (k : ℚ) ^ 4 -
          (p : ℚ) * (H 2 (k - 1) / (k : ℚ) ^ 3) - 3 * (p : ℚ) * (H 1 (k - 1) / (k : ℚ) ^ 4) -
          4 * (p : ℚ) / (k : ℚ) ^ 5) := by
      have hnd4 : ¬ p ∣ k ^ 4 := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
      refine ⟨-3 * H 2 k / (k : ℚ) ^ 4, ?_, ?_⟩
      · rw [← Nat.cast_pow]
        exact isPInt_div_nat hp (isPInt_mul hp (by simpa using isPInt_of_int (-3) hp) (isPInt_H hp 2 k (by omega))) hnd4
      · rw [hH1k, hH2k]; field_simp [hk0]; ring
    exact congP_trans hp (by convert hmul using 1; ring) hdrop
  -- Sum over `k ∈ Icc 1 (p - 1)`
  have hsum := congP_sum hp (Icc 1 (p - 1)) 2 _ _ hterm_cong
  have hrev_lhs : ∑ k ∈ Icc 1 (p - 1), H 1 (p - k - 1) / ((p - k : ℕ) : ℚ) ^ 3 =
      ∑ k ∈ Icc 1 (p - 1), H 1 (k - 1) / (k : ℚ) ^ 3 :=
    sum_Icc_rev p (fun k => H 1 (k - 1) / (k : ℚ) ^ 3)
  rw [hrev_lhs] at hsum
  set S13 := ∑ k ∈ Icc 1 (p - 1), H 1 (k - 1) / (k : ℚ) ^ 3
  set E_sum := ∑ k ∈ Icc 1 (p - 1), H 2 (k - 1) / (k : ℚ) ^ 3
  set F_sum := ∑ k ∈ Icc 1 (p - 1), H 1 (k - 1) / (k : ℚ) ^ 4
  have hsum_simp : CongP p 2 S13 (-S13 - H 4 (p - 1) - (p : ℚ) * E_sum - 3 * (p : ℚ) * F_sum - 4 * (p : ℚ) * H 5 (p - 1)) := by
    convert hsum using 1
    simp only [sum_sub_distrib, sum_neg_distrib, ← mul_sum]
    have h4 : H 4 (p - 1) = ∑ k ∈ Icc 1 (p - 1), 1 / (k : ℚ) ^ 4 := rfl
    have h5 : H 5 (p - 1) = ∑ k ∈ Icc 1 (p - 1), 1 / (k : ℚ) ^ 5 := rfl
    rw [h4, h5]
    congr 1
    rw [mul_sum]; apply sum_congr rfl; intro k _; ring
  -- Move `-S13` to LHS: `2 * S13 ≡ -H4 - p*E - 3*p*F - 4*p*H5 (mod p^2)`
  have h2S : CongP p 2 (2 * S13) (-H 4 (p - 1) - (p : ℚ) * E_sum - 3 * (p : ℚ) * F_sum - 4 * (p : ℚ) * H 5 (p - 1)) := by
    have := congP_add hp hsum_simp (congP_refl hp 2 S13)
    convert this using 1 <;> ring
  have hH4 := H4_mod_p2 hp hp7
  have hE := congP_mul_p_pow (j := 1) (E_mod_p hp hp7)
  have hF := congP_mul_p_pow (j := 1) (F_mod_p hp hp7)
  have hH5 := congP_mul_p_pow (j := 1) (H_mod_p_eq_zero hp (r := 5) (by omega) (by omega))
  simp only [pow_one, mul_zero] at hE hF hH5
  have hRHS_eval : CongP p 2 (-H 4 (p - 1) - (p : ℚ) * E_sum - 3 * (p : ℚ) * F_sum - 4 * (p : ℚ) * H 5 (p - 1))
      (2 * (-(9 / 10 : ℚ) * (p : ℚ) * bernoulli (p - 5))) := by
    have h1 : CongP p 2 (-H 4 (p - 1)) (-((4 / 5 : ℚ) * (p : ℚ) * bernoulli (p - 5))) := by simpa using congP_sub hp (congP_refl hp 2 0) hH4
    have h2 := congP_sub hp h1 hE
    have h3 := congP_sub hp h2 (congP_mul_const hp (isPInt_of_nat 3 hp) hF)
    have h4 := congP_sub hp h3 (congP_mul_const hp (isPInt_of_nat 4 hp) hH5)
    convert h4 using 1 <;> ring
  have h2nd : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  exact congP_of_mul_nat hp h2nd (by simpa using congP_trans hp h2S hRHS_eval)

/-- Step 4.2: `e_3(p - 1) := ∑_{k=1}^{p-1} (H_1(k-1)^2 - H_2(k-1)) / (2 k) ≡ -(2/5) * p^2 * B_{p-5} (mod p^3)`. -/
lemma e3_mod_p3 {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    CongP p 3 (∑ k ∈ Icc 1 (p - 1), ((H 1 (k - 1)) ^ 2 - H 2 (k - 1)) / (2 * (k : ℚ)))
      (-(2 / 5 : ℚ) * (p : ℚ) ^ 2 * bernoulli (p - 5)) := by
  have hexact : ∀ n : ℕ,
      ∑ k ∈ Icc 1 n, ((H 1 (k - 1)) ^ 2 - H 2 (k - 1)) / (2 * (k : ℚ)) =
      ((H 1 n) ^ 3 - 3 * H 1 n * H 2 n + 2 * H 3 n) / 6 := by
    intro n; induction n with
    | zero => simp [H]
    | succ m ih =>
      have hins : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hins, sum_insert (by simp only [mem_Icc]; omega), ih, Nat.add_sub_cancel,
          H_succ, H_succ, H_succ, pow_one]
      push_cast; field_simp; ring
  rw [hexact (p - 1)]
  have h1 := H1_mod_p2 hp hp7
  have h2 := H_mod_p_eq_zero hp (r := 2) (by omega) (by omega)
  have h3 := H3_mod_p3 hp hp7
  -- `H1^3 ≡ 0 (mod p^3)` and `H1 * H2 ≡ 0 (mod p^3)`
  have h1_3 : CongP p 3 ((H 1 (p - 1)) ^ 3) 0 := by
    rcases h1 with ⟨q1, hq1, hq1_eq⟩
    refine ⟨q1 ^ 3 * (p : ℚ) ^ 3, isPInt_mul hp (isPInt_pow hp hq1 3) (isPInt_pow hp (isPInt_of_nat p hp) 3), ?_⟩
    have hq1' : H 1 (p - 1) = (p : ℚ) ^ 2 * q1 := by linarith
    rw [hq1']; ring
  have h12 : CongP p 3 (H 1 (p - 1) * H 2 (p - 1)) 0 := by
    rcases h1 with ⟨q1, hq1, hq1_eq⟩
    rcases h2 with ⟨q2, hq2, hq2_eq⟩
    refine ⟨q1 * q2, isPInt_mul hp hq1 hq2, ?_⟩
    have hq1' : H 1 (p - 1) = (p : ℚ) ^ 2 * q1 := by linarith
    have hq2' : H 2 (p - 1) = (p : ℚ) * q2 := by linarith
    rw [hq1', hq2']; ring
  have hnum : CongP p 3 ((H 1 (p - 1)) ^ 3 - 3 * H 1 (p - 1) * H 2 (p - 1) + 2 * H 3 (p - 1))
      (2 * (-(6 / 5 : ℚ) * (p : ℚ) ^ 2 * bernoulli (p - 5))) := by
    have ha := congP_sub hp h1_3 (congP_mul_const hp (isPInt_of_nat 3 hp) h12)
    have hb := congP_add hp ha (congP_mul_const hp (isPInt_of_nat 2 hp) h3)
    convert hb using 1 <;> ring
  have h6nd : ¬ p ∣ 6 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hdiv6 := congP_mul_const hp (isPInt_inv_nat hp h6nd) hnum
  convert hdiv6 using 1 <;> ring

/-- Step 4.3: `∑_{k=1}^{p-1} H_1(k-1)^2 / k^2 ≡ (9/5) * p * B_{p-5} (mod p^2)`. -/
lemma sum_H1_sq_div_sq_mod_p2 {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    CongP p 2 (∑ k ∈ Icc 1 (p - 1), (H 1 (k - 1)) ^ 2 / (k : ℚ) ^ 2)
      ((9 / 5 : ℚ) * (p : ℚ) * bernoulli (p - 5)) := by
  have hB_int : IsPInt p (bernoulli (p - 5)) :=
    (bernoulli_isPInt_and_sum_pow_mod_p2 hp (p - 5) (by omega)).1
  -- Start from Pascal identity 4 at `n = p - 1`:
  -- `∑_{k=1}^{p-1} (-1)^(k-1) C(p-1, k) H1(k)/k^2 = ∑_{m=1}^{p-1} H2(m)/m`
  have hid := sum_alternating_choose_H1_div_sq (p - 1)
  -- Summation by parts: `∑_{m=1}^{p-1} H2(m)/m = H1(p-1)*H2(p-1) - ∑_{k=1}^{p-1} H1(k)/k^2 + H3(p-1)`
  have hsbp : ∀ n : ℕ, ∑ m ∈ Icc 1 n, H 2 m / (m : ℚ) =
      H 1 n * H 2 n - (∑ k ∈ Icc 1 n, H 1 k / (k : ℚ) ^ 2) + H 3 n := by
    intro n; induction n with
    | zero => simp [H]
    | succ r ihr =>
      have hins : Icc 1 (r + 1) = insert (r + 1) (Icc 1 r) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hins, sum_insert (by simp only [mem_Icc]; omega),
          sum_insert (by simp only [mem_Icc]; omega), ihr, H_succ, H_succ, H_succ, pow_one]
      push_cast; field_simp; ring
  -- Expand LHS of `hid` mod `p^3` using `choose_p_sub_one_mod_p4`
  set U3 : ℚ := ∑ k ∈ Icc 1 (p - 1), H 1 k * ((H 1 k) ^ 2 - H 2 k) / (2 * (k : ℚ) ^ 2)
  have hLHS_mod : CongP p 3
      (∑ k ∈ Icc 1 (p - 1), (-1 : ℚ) ^ (k - 1) * ((p - 1).choose k : ℚ) * H 1 k / (k : ℚ) ^ 2)
      (-(∑ k ∈ Icc 1 (p - 1), H 1 k / (k : ℚ) ^ 2) +
        (p : ℚ) * (∑ k ∈ Icc 1 (p - 1), (H 1 k) ^ 2 / (k : ℚ) ^ 2) - (p : ℚ) ^ 2 * U3) := by
    have hterm : ∀ k ∈ Icc 1 (p - 1),
        CongP p 3 ((-1 : ℚ) ^ (k - 1) * ((p - 1).choose k : ℚ) * H 1 k / (k : ℚ) ^ 2)
          (-(H 1 k / (k : ℚ) ^ 2) + (p : ℚ) * ((H 1 k) ^ 2 / (k : ℚ) ^ 2) -
            (p : ℚ) ^ 2 * (H 1 k * ((H 1 k) ^ 2 - H 2 k) / (2 * (k : ℚ) ^ 2))) := by
      intro k hk; simp only [mem_Icc] at hk
      have hch := congP_mono hp (by omega : 3 ≤ 4) (choose_p_sub_one_mod_p4 hp hp7 hk.1 hk.2)
      have hnd2 : ¬ p ∣ k ^ 2 := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
      have hfac_int : IsPInt p (H 1 k / (k : ℚ) ^ 2) := by
        rw [← Nat.cast_pow]; exact isPInt_div_nat hp (isPInt_H hp 1 k (by omega)) hnd2
      have hmul := congP_mul_const hp hfac_int hch
      have hdrop : CongP p 3
          ((H 1 k / (k : ℚ) ^ 2) * (-(1 - (p : ℚ) * H 1 k + (p : ℚ) ^ 2 * ((H 1 k) ^ 2 - H 2 k) / 2 -
            (p : ℚ) ^ 3 * ((H 1 k) ^ 3 - 3 * H 1 k * H 2 k + 2 * H 3 k) / 6)))
          (-(H 1 k / (k : ℚ) ^ 2) + (p : ℚ) * ((H 1 k) ^ 2 / (k : ℚ) ^ 2) -
            (p : ℚ) ^ 2 * (H 1 k * ((H 1 k) ^ 2 - H 2 k) / (2 * (k : ℚ) ^ 2))) := by
        have h6nd : ¬ p ∣ 6 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
        refine ⟨(H 1 k / (k : ℚ) ^ 2) * (((H 1 k) ^ 3 - 3 * H 1 k * H 2 k + 2 * H 3 k) / 6), ?_, by ring⟩
        apply isPInt_mul hp hfac_int
        apply isPInt_div_nat hp _ h6nd
        exact isPInt_add hp (isPInt_sub hp (isPInt_pow hp (isPInt_H hp 1 k (by omega)) 3)
          (isPInt_mul hp (isPInt_mul hp (isPInt_of_nat 3 hp) (isPInt_H hp 1 k (by omega))) (isPInt_H hp 2 k (by omega))))
          (isPInt_mul hp (isPInt_of_nat 2 hp) (isPInt_H hp 3 k (by omega)))
      exact congP_trans hp (by convert hmul using 1; ring) hdrop
    have hs := congP_sum hp (Icc 1 (p - 1)) 3 _ _ hterm
    convert hs using 1
    simp only [sum_sub_distrib, sum_add_distrib, sum_neg_distrib, ← mul_sum]; rfl
  -- Combine `hid`, `hsbp`, `hLHS_mod`: `p * ∑ H1(k)^2/k^2 ≡ H1*H2 + H3 + p^2 * U3 (mod p^3)`
  have hp_sum : CongP p 3 ((p : ℚ) * ∑ k ∈ Icc 1 (p - 1), (H 1 k) ^ 2 / (k : ℚ) ^ 2)
      (H 1 (p - 1) * H 2 (p - 1) + H 3 (p - 1) + (p : ℚ) ^ 2 * U3) := by
    rw [hid, hsbp (p - 1)] at hLHS_mod
    have := congP_symm hLHS_mod
    have hadd := congP_add hp this (congP_refl hp 3 ((∑ k ∈ Icc 1 (p - 1), H 1 k / (k : ℚ) ^ 2) + (p : ℚ) ^ 2 * U3))
    convert hadd using 1 <;> ring
  -- Evaluate `U3 ≡ 2 * B_{p-5} (mod p)`
  have hU3 : CongP p 1 U3 (2 * bernoulli (p - 5)) := by
    have hexp : U3 = (1 / 2 : ℚ) * (
        (∑ k ∈ Icc 1 (p - 1), (H 1 (k - 1)) ^ 3 / (k : ℚ) ^ 2) +
        3 * (∑ k ∈ Icc 1 (p - 1), (H 1 (k - 1)) ^ 2 / (k : ℚ) ^ 3) -
        (∑ k ∈ Icc 1 (p - 1), H 1 (k - 1) * H 2 (k - 1) / (k : ℚ) ^ 2) +
        2 * (∑ k ∈ Icc 1 (p - 1), H 1 (k - 1) / (k : ℚ) ^ 4) -
        (∑ k ∈ Icc 1 (p - 1), H 2 (k - 1) / (k : ℚ) ^ 3)) := by
      dsimp only [U3]
      simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      apply sum_congr rfl; intro k hk; simp only [mem_Icc] at hk
      have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      have h1 : H 1 k = H 1 (k - 1) + 1 / (k : ℚ) := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [Nat.add_sub_cancel, H_succ, pow_one]; push_cast; rfl
      have h2 : H 2 k = H 2 (k - 1) + 1 / (k : ℚ) ^ 2 := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [Nat.add_sub_cancel, H_succ]; push_cast; rfl
      rw [h1, h2]; field_simp [hk0]; ring
    rw [hexp]
    have hA := A_mod_p hp hp7
    have hD := congP_mul_const hp (isPInt_of_nat 3 hp) (D_mod_p hp hp7)
    have hB := B_mod_p hp hp7
    have hF := congP_mul_const hp (isPInt_of_nat 2 hp) (F_mod_p hp hp7)
    have hE := E_mod_p hp hp7
    have hcomb := congP_sub hp (congP_add hp (congP_sub hp (congP_add hp hA hD) hB) hF) hE
    have h2nd : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hhalf := congP_mul_const hp (isPInt_div_nat hp (isPInt_one hp) h2nd) hcomb
    convert hhalf using 1 <;> ring
  -- Evaluate `p * ∑ H1(k)^2/k^2 ≡ (4/5) * p^2 * B_{p-5} (mod p^3)`
  have h12 : CongP p 3 (H 1 (p - 1) * H 2 (p - 1)) 0 := by
    rcases H1_mod_p2 hp hp7 with ⟨q1, hq1, hq1_eq⟩
    rcases H_mod_p_eq_zero hp (r := 2) (by omega) (by omega) with ⟨q2, hq2, hq2_eq⟩
    refine ⟨q1 * q2, isPInt_mul hp hq1 hq2, ?_⟩
    have hq1' : H 1 (p - 1) = (p : ℚ) ^ 2 * q1 := by linarith
    have hq2' : H 2 (p - 1) = (p : ℚ) * q2 := by linarith
    rw [hq1', hq2']; ring
  have hp2U3 := congP_mul_p_pow (j := 2) hU3
  have hRHS_mod : CongP p 3 (H 1 (p - 1) * H 2 (p - 1) + H 3 (p - 1) + (p : ℚ) ^ 2 * U3)
      ((p : ℚ) * ((4 / 5 : ℚ) * (p : ℚ) * bernoulli (p - 5))) := by
    have hcomb := congP_add hp (congP_add hp h12 (H3_mod_p3 hp hp7)) hp2U3
    convert hcomb using 1; ring
  have hsum_Hk_sq : CongP p 2 (∑ k ∈ Icc 1 (p - 1), (H 1 k) ^ 2 / (k : ℚ) ^ 2)
      ((4 / 5 : ℚ) * (p : ℚ) * bernoulli (p - 5)) := by
    rcases congP_trans hp hp_sum hRHS_mod with ⟨q, hq, hq_eq⟩
    refine ⟨q, hq, ?_⟩
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    apply mul_left_cancel₀ hp0
    linear_combination hq_eq
  -- Finally relate `∑ H1(k)^2/k^2 = ∑ H1(k-1)^2/k^2 + 2 ∑ H1(k-1)/k^3 + H4(p-1)`
  have hrel : ∑ k ∈ Icc 1 (p - 1), (H 1 k) ^ 2 / (k : ℚ) ^ 2 =
      (∑ k ∈ Icc 1 (p - 1), (H 1 (k - 1)) ^ 2 / (k : ℚ) ^ 2) +
      2 * (∑ k ∈ Icc 1 (p - 1), H 1 (k - 1) / (k : ℚ) ^ 3) + H 4 (p - 1) := by
    have h4 : H 4 (p - 1) = ∑ k ∈ Icc 1 (p - 1), 1 / (k : ℚ) ^ 4 := rfl
    rw [h4]; simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro k hk; simp only [mem_Icc] at hk
    have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have h1 : H 1 k = H 1 (k - 1) + 1 / (k : ℚ) := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel, H_succ, pow_one]; push_cast; rfl
    rw [h1]; field_simp [hk0]; ring
  have hsub := congP_sub hp (congP_sub hp hsum_Hk_sq
    (congP_mul_const hp (isPInt_of_nat 2 hp) (sum_H1_div_cube_mod_p2 hp hp7))) (H4_mod_p2 hp hp7)
  convert hsub using 1
  · linarith [hrel]
  · ring

/-- Step 4.4: `∑_{k=1}^{p-1} H_1(k-1) / k^2 ≡ -3 * H_1(p-1) / p^2 + (1/2) * p^2 * B_{p-5} (mod p^3)`. -/
lemma sum_H1_div_sq_mod_p3 {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    CongP p 3 (∑ k ∈ Icc 1 (p - 1), H 1 (k - 1) / (k : ℚ) ^ 2)
      (-3 * H 1 (p - 1) / (p : ℚ) ^ 2 + (1 / 2 : ℚ) * (p : ℚ) ^ 2 * bernoulli (p - 5)) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  -- Start from Pascal identity 3 at `n = p - 1`:
  -- `∑_{k=1}^{p-1} (-1)^(k-1) C(p-1, k) / k^2 = (H1(p-1)^2 + H2(p-1)) / 2`
  have hid := sum_alternating_choose_div_sq (p - 1)
  set T3 : ℚ := ∑ k ∈ Icc 1 (p - 1), ((H 1 k) ^ 3 - 3 * H 1 k * H 2 k + 2 * H 3 k) / (6 * (k : ℚ) ^ 2)
  -- Expand LHS of `hid` mod `p^4`
  have hLHS_mod : CongP p 4
      (∑ k ∈ Icc 1 (p - 1), (-1 : ℚ) ^ (k - 1) * ((p - 1).choose k : ℚ) / (k : ℚ) ^ 2)
      (-H 2 (p - 1) + (p : ℚ) * (∑ k ∈ Icc 1 (p - 1), H 1 k / (k : ℚ) ^ 2) -
        ((p : ℚ) ^ 2 / 2) * (∑ k ∈ Icc 1 (p - 1), (H 1 k) ^ 2 / (k : ℚ) ^ 2) +
        ((p : ℚ) ^ 2 / 2) * (∑ k ∈ Icc 1 (p - 1), H 2 k / (k : ℚ) ^ 2) + (p : ℚ) ^ 3 * T3) := by
    have hterm : ∀ k ∈ Icc 1 (p - 1),
        CongP p 4 ((-1 : ℚ) ^ (k - 1) * ((p - 1).choose k : ℚ) / (k : ℚ) ^ 2)
          (-(1 / (k : ℚ) ^ 2) + (p : ℚ) * (H 1 k / (k : ℚ) ^ 2) -
            ((p : ℚ) ^ 2 / 2) * ((H 1 k) ^ 2 / (k : ℚ) ^ 2) +
            ((p : ℚ) ^ 2 / 2) * (H 2 k / (k : ℚ) ^ 2) +
            (p : ℚ) ^ 3 * (((H 1 k) ^ 3 - 3 * H 1 k * H 2 k + 2 * H 3 k) / (6 * (k : ℚ) ^ 2))) := by
      intro k hk; simp only [mem_Icc] at hk
      have hnd2 : ¬ p ∣ k ^ 2 := fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)
      have hinv2 : IsPInt p (1 / (k : ℚ) ^ 2) := by
        rw [← Nat.cast_pow]; exact isPInt_div_nat hp (isPInt_one hp) hnd2
      have hmul := congP_mul_const hp hinv2 (choose_p_sub_one_mod_p4 hp hp7 hk.1 hk.2)
      convert hmul using 1 <;> ring
    have hs := congP_sum hp (Icc 1 (p - 1)) 4 _ _ hterm
    convert hs using 1
    have h2 : H 2 (p - 1) = ∑ k ∈ Icc 1 (p - 1), 1 / (k : ℚ) ^ 2 := rfl
    rw [h2]; simp only [sum_add_distrib, sum_sub_distrib, sum_neg_distrib, ← mul_sum]; rfl
  -- Evaluate `T3 ≡ (3/2) * B_{p-5} (mod p)`
  have hT3 : CongP p 1 T3 ((3 / 2 : ℚ) * bernoulli (p - 5)) := by
    have hexp : T3 = (1 / 6 : ℚ) * (
        (∑ k ∈ Icc 1 (p - 1), (H 1 (k - 1)) ^ 3 / (k : ℚ) ^ 2) -
        3 * (∑ k ∈ Icc 1 (p - 1), H 1 (k - 1) * H 2 (k - 1) / (k : ℚ) ^ 2) +
        2 * (∑ k ∈ Icc 1 (p - 1), H 3 (k - 1) / (k : ℚ) ^ 2) +
        3 * (∑ k ∈ Icc 1 (p - 1), (H 1 (k - 1)) ^ 2 / (k : ℚ) ^ 3) -
        3 * (∑ k ∈ Icc 1 (p - 1), H 2 (k - 1) / (k : ℚ) ^ 3)) := by
      dsimp only [T3]
      simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      apply sum_congr rfl; intro k hk; simp only [mem_Icc] at hk
      have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      have h1 : H 1 k = H 1 (k - 1) + 1 / (k : ℚ) := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [Nat.add_sub_cancel, H_succ, pow_one]; push_cast; rfl
      have h2 : H 2 k = H 2 (k - 1) + 1 / (k : ℚ) ^ 2 := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [Nat.add_sub_cancel, H_succ]; push_cast; rfl
      have h3 : H 3 k = H 3 (k - 1) + 1 / (k : ℚ) ^ 3 := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [Nat.add_sub_cancel, H_succ]; push_cast; rfl
      rw [h1, h2, h3]; field_simp [hk0]; ring
    rw [hexp]
    have hcomb := congP_sub hp
      (congP_add hp
        (congP_add hp
          (congP_sub hp (A_mod_p hp hp7) (congP_mul_const hp (isPInt_of_nat 3 hp) (B_mod_p hp hp7)))
          (congP_mul_const hp (isPInt_of_nat 2 hp) (C_mod_p hp hp7)))
        (congP_mul_const hp (isPInt_of_nat 3 hp) (D_mod_p hp hp7)))
      (congP_mul_const hp (isPInt_of_nat 3 hp) (E_mod_p hp hp7))
    have h6nd : ¬ p ∣ 6 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hdiv6 := congP_mul_const hp (isPInt_div_nat hp (isPInt_one hp) h6nd) hcomb
    convert hdiv6 using 1 <;> ring
  -- `∑ H2(k)/k^2 = (H2^2 + H4) / 2 ≡ (2/5) * p * B_{p-5} (mod p^2)`
  have hsum_H2 : CongP p 2 (∑ k ∈ Icc 1 (p - 1), H 2 k / (k : ℚ) ^ 2)
      ((2 / 5 : ℚ) * (p : ℚ) * bernoulli (p - 5)) := by
    have hexact : ∀ n : ℕ, ∑ k ∈ Icc 1 n, H 2 k / (k : ℚ) ^ 2 = ((H 2 n) ^ 2 + H 4 n) / 2 := by
      intro n; induction n with
      | zero => simp [H]
      | succ r ihr =>
        have hins : Icc 1 (r + 1) = insert (r + 1) (Icc 1 r) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hins, sum_insert (by simp only [mem_Icc]; omega), ihr, H_succ, H_succ]
        push_cast; field_simp; ring
    rw [hexact (p - 1)]
    have h2sq : CongP p 2 ((H 2 (p - 1)) ^ 2) 0 := by
      rcases H_mod_p_eq_zero hp (r := 2) (by omega) (by omega) with ⟨q2, hq2, hq2_eq⟩
      refine ⟨q2 ^ 2, isPInt_pow hp hq2 2, ?_⟩
      have hq2' : H 2 (p - 1) = (p : ℚ) * q2 := by linarith
      rw [hq2']; ring
    have h2nd : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hhalf := congP_mul_const hp (isPInt_div_nat hp (isPInt_one hp) h2nd) (congP_add hp h2sq (H4_mod_p2 hp hp7))
    convert hhalf using 1 <;> ring
  -- `∑ H1(k)^2/k^2 ≡ (4/5) * p * B_{p-5} (mod p^2)`
  have hsum_H1sq : CongP p 2 (∑ k ∈ Icc 1 (p - 1), (H 1 k) ^ 2 / (k : ℚ) ^ 2)
      ((4 / 5 : ℚ) * (p : ℚ) * bernoulli (p - 5)) := by
    have hrel : ∑ k ∈ Icc 1 (p - 1), (H 1 k) ^ 2 / (k : ℚ) ^ 2 =
        (∑ k ∈ Icc 1 (p - 1), (H 1 (k - 1)) ^ 2 / (k : ℚ) ^ 2) +
        2 * (∑ k ∈ Icc 1 (p - 1), H 1 (k - 1) / (k : ℚ) ^ 3) + H 4 (p - 1) := by
      have h4 : H 4 (p - 1) = ∑ k ∈ Icc 1 (p - 1), 1 / (k : ℚ) ^ 4 := rfl
      rw [h4]; simp only [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl; intro k hk; simp only [mem_Icc] at hk
      have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      have h1 : H 1 k = H 1 (k - 1) + 1 / (k : ℚ) := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [Nat.add_sub_cancel, H_succ, pow_one]; push_cast; rfl
      rw [h1]; field_simp [hk0]; ring
    rw [hrel]
    have hcomb := congP_add hp (congP_add hp (sum_H1_sq_div_sq_mod_p2 hp hp7)
      (congP_mul_const hp (isPInt_of_nat 2 hp) (sum_H1_div_cube_mod_p2 hp hp7))) (H4_mod_p2 hp hp7)
    convert hcomb using 1 <;> (try push_cast; ring)
  -- `(3/2) * H2(p-1) ≡ -3 * H1(p-1)/p + (3/5) * p^3 * B_{p-5} (mod p^4)` from `H1234_pairing_mod_p5`
  have h32_H2 : CongP p 4 ((3 / 2 : ℚ) * H 2 (p - 1))
      (-3 * H 1 (p - 1) / (p : ℚ) + (3 / 5 : ℚ) * (p : ℚ) ^ 3 * bernoulli (p - 5)) := by
    have hH2_mod4 : CongP p 4 (H 2 (p - 1))
        (-2 * H 1 (p - 1) / (p : ℚ) - (p : ℚ) * H 3 (p - 1) - (p : ℚ) ^ 2 * H 4 (p - 1)) := by
      rcases H1234_pairing_mod_p5 hp hp7 with ⟨q, hq, hq_eq⟩
      refine ⟨q, hq, ?_⟩
      apply mul_left_cancel₀ hp0
      have hdiv : (p : ℚ) * (-2 * H 1 (p - 1) / (p : ℚ)) = -2 * H 1 (p - 1) := by field_simp [hp0]
      calc (p : ℚ) * (H 2 (p - 1) - (-2 * H 1 (p - 1) / (p : ℚ) - (p : ℚ) * H 3 (p - 1) - (p : ℚ) ^ 2 * H 4 (p - 1)))
          = (p : ℚ) * H 2 (p - 1) - (p : ℚ) * (-2 * H 1 (p - 1) / (p : ℚ)) + (p : ℚ) ^ 2 * H 3 (p - 1) + (p : ℚ) ^ 3 * H 4 (p - 1) := by ring
        _ = 2 * H 1 (p - 1) + (p : ℚ) * H 2 (p - 1) + (p : ℚ) ^ 2 * H 3 (p - 1) + (p : ℚ) ^ 3 * H 4 (p - 1) - 0 := by rw [hdiv]; ring
        _ = (p : ℚ) ^ 5 * q := hq_eq
        _ = (p : ℚ) * ((p : ℚ) ^ 4 * q) := by ring
    have hpH3 := congP_mul_p_pow (j := 1) (H3_mod_p3 hp hp7)
    have hp2H4 := congP_mul_p_pow (j := 2) (H4_mod_p2 hp hp7)
    have hH2_eval : CongP p 4 (H 2 (p - 1))
        (-2 * H 1 (p - 1) / (p : ℚ) + (2 / 5 : ℚ) * (p : ℚ) ^ 3 * bernoulli (p - 5)) := by
      have hsub := congP_sub hp (congP_sub hp (congP_refl hp 4 (-2 * H 1 (p - 1) / (p : ℚ))) hpH3) hp2H4
      exact congP_trans hp hH2_mod4 (by convert hsub using 1 <;> ring)
    have h2nd : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have h32 := congP_mul_const hp (isPInt_div_nat hp (isPInt_of_nat 3 hp) h2nd) hH2_eval
    convert h32 using 1 <;> ring
  -- `H1(p-1)^2 / 2 ≡ 0 (mod p^4)`
  have hH1sq_half : CongP p 4 ((H 1 (p - 1)) ^ 2 / 2) 0 := by
    rcases H1_mod_p2 hp hp7 with ⟨q1, hq1, hq1_eq⟩
    have h2nd : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    refine ⟨q1 ^ 2 / 2, isPInt_div_nat hp (isPInt_pow hp hq1 2) h2nd, ?_⟩
    have hq1' : H 1 (p - 1) = (p : ℚ) ^ 2 * q1 := by linarith
    rw [hq1']; ring
  -- Rearrange `hid` + `hLHS_mod` to get `p * ∑ H1(k)/k^2` mod `p^4`
  have hp_sum_Hk : CongP p 4 ((p : ℚ) * ∑ k ∈ Icc 1 (p - 1), H 1 k / (k : ℚ) ^ 2)
      ((H 1 (p - 1)) ^ 2 / 2 + (3 / 2 : ℚ) * H 2 (p - 1) +
        ((p : ℚ) ^ 2 / 2) * (∑ k ∈ Icc 1 (p - 1), (H 1 k) ^ 2 / (k : ℚ) ^ 2) -
        ((p : ℚ) ^ 2 / 2) * (∑ k ∈ Icc 1 (p - 1), H 2 k / (k : ℚ) ^ 2) - (p : ℚ) ^ 3 * T3) := by
    rw [hid] at hLHS_mod
    have hsym := congP_symm hLHS_mod
    have hadd := congP_add hp hsym (congP_refl hp 4 (H 2 (p - 1) + ((p : ℚ) ^ 2 / 2) * (∑ k ∈ Icc 1 (p - 1), (H 1 k) ^ 2 / (k : ℚ) ^ 2) - ((p : ℚ) ^ 2 / 2) * (∑ k ∈ Icc 1 (p - 1), H 2 k / (k : ℚ) ^ 2) - (p : ℚ) ^ 3 * T3))
    convert hadd using 1 <;> ring
  have h2nd : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hhalf_p2_H1sq := congP_mul_const hp (isPInt_div_nat hp (isPInt_one hp) h2nd) (congP_mul_p_pow (j := 2) hsum_H1sq)
  have hhalf_p2_H2 := congP_mul_const hp (isPInt_div_nat hp (isPInt_one hp) h2nd) (congP_mul_p_pow (j := 2) hsum_H2)
  have hp3T3 := congP_mul_p_pow (j := 3) hT3
  have hp_sum_Hk_eval : CongP p 4 ((p : ℚ) * ∑ k ∈ Icc 1 (p - 1), H 1 k / (k : ℚ) ^ 2)
      (-3 * H 1 (p - 1) / (p : ℚ) - (7 / 10 : ℚ) * (p : ℚ) ^ 3 * bernoulli (p - 5)) := by
    have hcomb := congP_sub hp (congP_sub hp (congP_add hp (congP_add hp hH1sq_half h32_H2)
      (by convert hhalf_p2_H1sq using 1))
      (by convert hhalf_p2_H2 using 1)) hp3T3
    exact congP_trans hp hp_sum_Hk (by convert hcomb using 1 <;> ring)
  -- Subtract `p * H3(p-1)` to get `p * ∑ H1(k-1)/k^2 ≡ -3*H1/p + (1/2)*p^3*B_{p-5} (mod p^4)`
  have hrel : ∑ k ∈ Icc 1 (p - 1), H 1 k / (k : ℚ) ^ 2 =
      (∑ k ∈ Icc 1 (p - 1), H 1 (k - 1) / (k : ℚ) ^ 2) + H 3 (p - 1) := by
    have h3 : H 3 (p - 1) = ∑ k ∈ Icc 1 (p - 1), 1 / (k : ℚ) ^ 3 := rfl
    rw [h3, ← sum_add_distrib]
    apply sum_congr rfl; intro k hk; simp only [mem_Icc] at hk
    have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have h1 : H 1 k = H 1 (k - 1) + 1 / (k : ℚ) := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel, H_succ, pow_one]; push_cast; rfl
    rw [h1]; field_simp [hk0]
  have hpH3 := congP_mul_p_pow (j := 1) (H3_mod_p3 hp hp7)
  have hp_final := congP_sub hp hp_sum_Hk_eval hpH3
  have hp_final' : CongP p 4 ((p : ℚ) * ∑ k ∈ Icc 1 (p - 1), H 1 (k - 1) / (k : ℚ) ^ 2)
      ((p : ℚ) * (-3 * H 1 (p - 1) / (p : ℚ) ^ 2 + (1 / 2 : ℚ) * (p : ℚ) ^ 2 * bernoulli (p - 5))) := by
    convert hp_final using 1
    · rw [hrel]; ring
    · field_simp [hp0]; ring
  rcases hp_final' with ⟨q, hq, hq_eq⟩
  refine ⟨q, hq, ?_⟩
  apply mul_left_cancel₀ hp0
  linear_combination hq_eq



/-! ### Step 2 & Step 5: Telescoping `master_identity (p - 1)` mod `p^3` and Nonzeroness -/

/-- The rational function `S p` from the problem statement. -/
def S_rat (p : ℕ) : ℚ :=
  ((p : ℚ) * ∑ k ∈ Icc 1 (p - 1), term k + 3 * harmonic (p - 1) / (p : ℚ) ^ 2) / (p : ℚ) ^ 2

/-- Expansion of `∏_{m=1}^{k-1} (1 + p / m)` mod `p^3`. -/
lemma prod_one_add_p_div_mod_p3 {p k : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (hk1 : 1 ≤ k) (hk2 : k ≤ p - 1) :
    CongP p 3 (∏ m ∈ Icc 1 (k - 1), (1 + (p : ℚ) / (m : ℚ)))
      (1 + (p : ℚ) * H 1 (k - 1) + (p : ℚ) ^ 2 * ((H 1 (k - 1)) ^ 2 - H 2 (k - 1)) / 2) := by
  let a : ℕ → ℚ := fun m => 1 / (m : ℚ)
  let Q : Polynomial ℚ := ∏ m ∈ Icc 1 (k - 1), (1 + Polynomial.C (a m) * Polynomial.X)
  have hQ_eval : Q.eval (p : ℚ) = ∏ m ∈ Icc 1 (k - 1), (1 + (p : ℚ) / (m : ℚ)) := by
    dsimp only [Q]; rw [Polynomial.eval_prod]
    apply Finset.prod_congr rfl; intro m _
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, a]; ring
  have hQ_int : ∀ d, IsPInt p (Q.coeff d) := by
    have hgen : ∀ n ≤ p - 1, ∀ d, IsPInt p ((∏ m ∈ Icc 1 n, (1 + Polynomial.C (a m) * Polynomial.X)).coeff d) := by
      intro n hn
      induction n with
      | zero =>
        intro d
        simp only [Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.prod_empty, Polynomial.coeff_one]
        split_ifs
        · exact isPInt_one hp
        · exact isPInt_zero hp
      | succ r ihr =>
        intro d
        have hins : Icc 1 (r + 1) = insert (r + 1) (Icc 1 r) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hins, Finset.prod_insert (by simp only [mem_Icc]; omega)]
        set Qr := ∏ m ∈ Icc 1 r, (1 + Polynomial.C (a m) * Polynomial.X)
        have hmul : (1 + Polynomial.C (a (r + 1)) * Polynomial.X) * Qr =
            Qr + Polynomial.C (a (r + 1)) * (Qr * Polynomial.X) := by ring
        rw [hmul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
        have ha_int : IsPInt p (a (r + 1)) :=
          isPInt_div_nat hp (isPInt_one hp) (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
        cases d with
        | zero => rw [Polynomial.coeff_mul_X_zero, mul_zero, add_zero]; exact ihr (by omega) 0
        | succ d' =>
          rw [Polynomial.coeff_mul_X]
          exact isPInt_add hp (ihr (by omega) (d' + 1)) (isPInt_mul hp ha_int (ihr (by omega) d'))
    exact hgen (k - 1) (by omega)
  have hcoeffs := prod_one_add_X_coeffs a (k - 1)
  have hp1 : ∑ m ∈ Icc 1 (k - 1), a m = H 1 (k - 1) := by unfold H; simp [a]
  have hp2 : ∑ m ∈ Icc 1 (k - 1), (a m) ^ 2 = H 2 (k - 1) := by
    unfold H; apply sum_congr rfl; intro m _; dsimp only [a]; ring
  have hc0 : Q.coeff 0 = 1 := hcoeffs.1
  have hc1 : Q.coeff 1 = H 1 (k - 1) := by rw [hcoeffs.2.1, hp1]
  have hc2 : Q.coeff 2 = ((H 1 (k - 1)) ^ 2 - H 2 (k - 1)) / 2 := by
    have h := hcoeffs.2.2.1; rw [hp1, hp2] at h; linarith
  have hsum_eval : Q.eval (p : ℚ) =
      Q.coeff 0 + Q.coeff 1 * (p : ℚ) + Q.coeff 2 * (p : ℚ) ^ 2 +
      (p : ℚ) ^ 3 * ∑ d ∈ range (Q.natDegree + 1), Q.coeff (d + 3) * (p : ℚ) ^ d := by
    rw [Polynomial.eval_eq_sum_range' (show Q.natDegree < Q.natDegree + 4 by omega)]
    rw [show Q.natDegree + 4 = (Q.natDegree + 1) + 3 by omega]
    have hsplit3 : ∀ M : ℕ, ∀ f : ℕ → ℚ,
        ∑ d ∈ range (M + 3), f d = f 0 + f 1 + f 2 + ∑ d ∈ range M, f (d + 3) := by
      intro M f
      rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']; ring
    rw [hsplit3 (Q.natDegree + 1) (fun d => Q.coeff d * (p : ℚ) ^ d), mul_sum]
    simp only [pow_zero, mul_one, pow_one]
    congr 1; apply sum_congr rfl; intro d _; rw [pow_add]; ring
  refine ⟨∑ d ∈ range (Q.natDegree + 1), Q.coeff (d + 3) * (p : ℚ) ^ d, ?_, ?_⟩
  · apply isPInt_sum hp; intro d _
    exact isPInt_mul hp (hQ_int (d + 3)) (isPInt_pow hp (isPInt_of_nat p hp) d)
  · rw [← hQ_eval, hsum_eval, hc0, hc1, hc2]; ring

/-- Inverse expansion of `(∏_{m=1}^{k-1} (1 + p / m))⁻¹` mod `p^3`. -/
lemma inv_prod_one_add_p_div_mod_p3 {p k : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (hk1 : 1 ≤ k) (hk2 : k ≤ p - 1) :
    CongP p 3 (1 / (∏ m ∈ Icc 1 (k - 1), (1 + (p : ℚ) / (m : ℚ))))
      (1 - (p : ℚ) * H 1 (k - 1) + (p : ℚ) ^ 2 * ((H 1 (k - 1)) ^ 2 + H 2 (k - 1)) / 2) := by
  set D : ℚ := ∏ m ∈ Icc 1 (k - 1), (1 + (p : ℚ) / (m : ℚ))
  have hD_pos : 0 < D := Finset.prod_pos (fun m hm => by
    simp only [mem_Icc] at hm; positivity)
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have hD_mod3 := prod_one_add_p_div_mod_p3 hp hp7 hk1 hk2
  have hD_mod1 : CongP p 1 D 1 := by
    have h1 := congP_mono hp (by omega : 1 ≤ 3) hD_mod3
    have h2nd : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have h2 : CongP p 1 (1 + (p : ℚ) * H 1 (k - 1) + (p : ℚ) ^ 2 * ((H 1 (k - 1)) ^ 2 - H 2 (k - 1)) / 2) 1 := by
      refine ⟨H 1 (k - 1) + (p : ℚ) * ((H 1 (k - 1)) ^ 2 - H 2 (k - 1)) / 2, ?_, by ring⟩
      exact isPInt_add hp (isPInt_H hp 1 (k - 1) (by omega))
        (isPInt_div_nat hp (isPInt_mul hp (isPInt_of_nat p hp)
          (isPInt_sub hp (isPInt_pow hp (isPInt_H hp 1 (k - 1) (by omega)) 2) (isPInt_H hp 2 (k - 1) (by omega)))) h2nd)
    exact congP_trans hp h1 h2
  have hDinv_int : IsPInt p (1 / D) := by
    rw [one_div]; exact isPInt_inv_of_cong_one hp hD_mod1
  set E : ℚ := 1 - (p : ℚ) * H 1 (k - 1) + (p : ℚ) ^ 2 * ((H 1 (k - 1)) ^ 2 + H 2 (k - 1)) / 2
  have h2nd : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hE_int : IsPInt p E := by
    dsimp only [E]
    exact isPInt_add hp (isPInt_sub hp (isPInt_one hp)
      (isPInt_mul hp (isPInt_of_nat p hp) (isPInt_H hp 1 (k - 1) (by omega))))
      (isPInt_div_nat hp (isPInt_mul hp (isPInt_pow hp (isPInt_of_nat p hp) 2)
        (isPInt_add hp (isPInt_pow hp (isPInt_H hp 1 (k - 1) (by omega)) 2) (isPInt_H hp 2 (k - 1) (by omega)))) h2nd)
  -- `D * E ≡ 1 (mod p^3)`
  have hDE : CongP p 3 (D * E) 1 := by
    have h1 := congP_mul_const hp hE_int hD_mod3
    have h2 : CongP p 3
        ((1 + (p : ℚ) * H 1 (k - 1) + (p : ℚ) ^ 2 * ((H 1 (k - 1)) ^ 2 - H 2 (k - 1)) / 2) * E) 1 := by
      dsimp only [E]
      refine ⟨H 1 (k - 1) * H 2 (k - 1) + (p : ℚ) * ((H 1 (k - 1)) ^ 2 - H 2 (k - 1)) * ((H 1 (k - 1)) ^ 2 + H 2 (k - 1)) / 4, ?_, by ring⟩
      have h4nd : ¬ p ∣ 4 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      exact isPInt_add hp (isPInt_mul hp (isPInt_H hp 1 (k - 1) (by omega)) (isPInt_H hp 2 (k - 1) (by omega)))
        (isPInt_div_nat hp (isPInt_mul hp (isPInt_mul hp (isPInt_of_nat p hp)
          (isPInt_sub hp (isPInt_pow hp (isPInt_H hp 1 (k - 1) (by omega)) 2) (isPInt_H hp 2 (k - 1) (by omega))))
          (isPInt_add hp (isPInt_pow hp (isPInt_H hp 1 (k - 1) (by omega)) 2) (isPInt_H hp 2 (k - 1) (by omega)))) h4nd)
    exact congP_trans hp (by convert h1 using 1 <;> ring) h2
  -- Multiply `1 ≡ D * E (mod p^3)` by `1 / D`
  have hmul := congP_mul_const hp hDinv_int (congP_symm hDE)
  convert hmul using 1
  · ring
  · field_simp [hD_ne]

/-- Step 2 & Step 5 combined: `S_rat p + bernoulli (p - 5) / 5 ≡ 0 (mod p)`. -/
lemma S_add_bernoulli_cong_zero {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    CongP p 1 (S_rat p + bernoulli (p - 5) / 5) 0 := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h2nd : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have h4nd : ¬ p ∣ 4 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have h5nd : ¬ p ∣ 5 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have h8nd : ¬ p ∣ 8 := fun h => h2nd (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from h))
  have h20nd : ¬ p ∣ 20 := hp.not_dvd_mul h4nd h5nd
  -- Apply `master_identity (p - 1)` and multiply by `p`
  have hmaster := master_identity (p - 1)
  have hp_sub_add : ((p - 1 : ℕ) : ℚ) + 1 = (p : ℚ) := by
    have : (p - 1) + 1 = p := by omega
    exact_mod_cast this
  rw [hp_sub_add] at hmaster
  -- Define `P1`, `Q0`, `Qhp`
  let D : ℕ → ℚ := fun k => ∏ m ∈ Icc 1 (k - 1), (1 + (p : ℚ) / (m : ℚ))
  let N : ℕ → ℚ := fun k =>
    (((H 1 (k - 1)) ^ 2 - H 2 (k - 1)) / 2 - 1 / (k : ℚ) ^ 2 + H 1 (k - 1) / (k : ℚ)) / (k : ℚ)
  set P1 : ℚ := (p : ℚ) * ∑ n ∈ Icc 1 (p - 1),
    (1 / (n : ℚ) ^ 4 + H 1 (n - 1) / (n : ℚ) ^ 3 - ((H 1 (n - 1)) ^ 2 - H 2 (n - 1)) / (2 * (n : ℚ) ^ 2))
  set Q0 : ℚ := ∑ k ∈ Icc 1 (p - 1), N k / D k
  set Qhp : ℚ := ∑ k ∈ Icc 1 (p - 1),
    (-(((H 1 (p - 1)) ^ 2 - H 2 (p - 1)) / 2) + H 1 (p - 1) * (H 1 (k - 1) - 1 / (k : ℚ))) / ((k : ℚ) * D k)
  have hdecomp : (p : ℚ) * ∑ k ∈ Icc 1 (p - 1), term k = P1 + Q0 + Qhp := by
    rw [hmaster, mul_add]
    have hmul_cancel : (p : ℚ) * ((1 / (p : ℚ)) * ∑ k ∈ Icc 1 (p - 1),
        (((H 1 (k - 1)) ^ 2 - H 2 (k - 1)) / 2 - ((H 1 (p - 1)) ^ 2 - H 2 (p - 1)) / 2 -
          1 / (k : ℚ) ^ 2 + H 1 (k - 1) / (k : ℚ) + H 1 (p - 1) * (H 1 (k - 1) - 1 / (k : ℚ))) /
          ((k : ℚ) * D k)) = Q0 + Qhp := by
      have hp_inv : (p : ℚ) * (1 / (p : ℚ)) = 1 := by field_simp [hp0]
      rw [← mul_assoc, hp_inv, one_mul]
      dsimp only [Q0, Qhp, N]
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro k _; ring
    rw [hmul_cancel]; ring
  -- Step 2: `Qhp ≡ 0 (mod p^3)`
  have hQhp : CongP p 3 Qhp 0 := by
    have hsplit : Qhp =
        -((H 1 (p - 1)) ^ 2 / 2) * (∑ k ∈ Icc 1 (p - 1), 1 / ((k : ℚ) * D k)) +
        (H 2 (p - 1) / 2) * (∑ k ∈ Icc 1 (p - 1), 1 / ((k : ℚ) * D k)) +
        H 1 (p - 1) * (∑ k ∈ Icc 1 (p - 1), (H 1 (k - 1) - 1 / (k : ℚ)) / ((k : ℚ) * D k)) := by
      dsimp only [Qhp]
      simp only [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl; intro k _; ring
    rw [hsplit]
    -- Helper: `1 / D k` is `IsPInt p`
    have hDinv_int : ∀ k ∈ Icc 1 (p - 1), IsPInt p (1 / D k) := by
      intro k hk; simp only [mem_Icc] at hk
      rcases inv_prod_one_add_p_div_mod_p3 hp hp7 hk.1 hk.2 with ⟨q, hq, hq_eq⟩
      have hE : IsPInt p (1 - (p : ℚ) * H 1 (k - 1) + (p : ℚ) ^ 2 * ((H 1 (k - 1)) ^ 2 + H 2 (k - 1)) / 2) :=
        isPInt_add hp (isPInt_sub hp (isPInt_one hp) (isPInt_mul hp (isPInt_of_nat p hp) (isPInt_H hp 1 (k - 1) (by omega))))
          (isPInt_div_nat hp (isPInt_mul hp (isPInt_pow hp (isPInt_of_nat p hp) 2)
            (isPInt_add hp (isPInt_pow hp (isPInt_H hp 1 (k - 1) (by omega)) 2) (isPInt_H hp 2 (k - 1) (by omega)))) h2nd)
      have heq : 1 / D k = (1 - (p : ℚ) * H 1 (k - 1) + (p : ℚ) ^ 2 * ((H 1 (k - 1)) ^ 2 + H 2 (k - 1)) / 2) + (p : ℚ) ^ 3 * q := by
        linarith
      rw [heq]; exact isPInt_add hp hE (isPInt_mul hp (isPInt_pow hp (isPInt_of_nat p hp) 3) hq)
    -- Term 1: `-(H1^2/2) * ∑ 1/(k*D k) ≡ 0 (mod p^3)`
    have hT1 : CongP p 3 (-((H 1 (p - 1)) ^ 2 / 2) * (∑ k ∈ Icc 1 (p - 1), 1 / ((k : ℚ) * D k))) 0 := by
      rcases H1_mod_p2 hp hp7 with ⟨q1, hq1, hq1_eq⟩
      have hsum_int : IsPInt p (∑ k ∈ Icc 1 (p - 1), 1 / ((k : ℚ) * D k)) := by
        apply isPInt_sum hp; intro k hk; simp only [mem_Icc] at hk
        rw [show 1 / ((k : ℚ) * D k) = (1 / (k : ℚ)) * (1 / D k) by ring]
        exact isPInt_mul hp (isPInt_div_nat hp (isPInt_one hp) (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
          (hDinv_int k (mem_Icc.mpr hk))
      refine ⟨-((p : ℚ) * q1 ^ 2 / 2) * (∑ k ∈ Icc 1 (p - 1), 1 / ((k : ℚ) * D k)), ?_, ?_⟩
      · exact isPInt_mul hp (isPInt_neg (isPInt_div_nat hp (isPInt_mul hp (isPInt_of_nat p hp) (isPInt_pow hp hq1 2)) h2nd)) hsum_int
      · have hq1' : H 1 (p - 1) = (p : ℚ) ^ 2 * q1 := by linarith
        rw [hq1']; ring
    -- Helper: `∑_{k=1}^{p-1} H_1(k-1) / k = (H_1(p-1)^2 - H_2(p-1)) / 2`
    have hsum_H1_k : ∀ n : ℕ, ∑ k ∈ Icc 1 n, H 1 (k - 1) / (k : ℚ) = ((H 1 n) ^ 2 - H 2 n) / 2 := by
      intro n; induction n with
      | zero => simp [H]
      | succ m ih =>
        have hins : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hins, sum_insert (by simp only [mem_Icc]; omega), ih, Nat.add_sub_cancel, H_succ, H_succ, pow_one]
        push_cast; field_simp; ring
    -- Term 2: `(H2/2) * ∑ 1/(k*D k) ≡ 0 (mod p^3)` because `H2 ≡ 0 (mod p)` and `∑ 1/(k*D k) ≡ 0 (mod p^2)`
    have hT2 : CongP p 3 ((H 2 (p - 1) / 2) * (∑ k ∈ Icc 1 (p - 1), 1 / ((k : ℚ) * D k))) 0 := by
      have hsum_mod2 : CongP p 2 (∑ k ∈ Icc 1 (p - 1), 1 / ((k : ℚ) * D k)) 0 := by
        have hterm : ∀ k ∈ Icc 1 (p - 1),
            CongP p 2 (1 / ((k : ℚ) * D k)) (1 / (k : ℚ) - (p : ℚ) * (H 1 (k - 1) / (k : ℚ))) := by
          intro k hk; simp only [mem_Icc] at hk
          have hinv := congP_mono hp (by omega : 2 ≤ 3) (inv_prod_one_add_p_div_mod_p3 hp hp7 hk.1 hk.2)
          have hdrop : CongP p 2 (1 - (p : ℚ) * H 1 (k - 1) + (p : ℚ) ^ 2 * ((H 1 (k - 1)) ^ 2 + H 2 (k - 1)) / 2)
              (1 - (p : ℚ) * H 1 (k - 1)) := by
            refine ⟨((H 1 (k - 1)) ^ 2 + H 2 (k - 1)) / 2, isPInt_div_nat hp
              (isPInt_add hp (isPInt_pow hp (isPInt_H hp 1 (k - 1) (by omega)) 2) (isPInt_H hp 2 (k - 1) (by omega))) h2nd, by ring⟩
          have hnd_k : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
          have hmul := congP_mul_const hp (isPInt_div_nat hp (isPInt_one hp) hnd_k)
            (congP_trans hp hinv hdrop)
          dsimp only [D]; convert hmul using 1 <;> ring
        have hs := congP_sum hp (Icc 1 (p - 1)) 2 _ _ hterm
        have hhs : ∑ k ∈ Icc 1 (p - 1), (1 / (k : ℚ) - (p : ℚ) * (H 1 (k - 1) / (k : ℚ))) =
            H 1 (p - 1) - (p : ℚ) * (((H 1 (p - 1)) ^ 2 - H 2 (p - 1)) / 2) := by
          rw [sum_sub_distrib, ← mul_sum, hsum_H1_k (p - 1)]
          congr 1; unfold H; simp
        rw [hhs] at hs
        have hpart2 : CongP p 2 ((p : ℚ) * (((H 1 (p - 1)) ^ 2 - H 2 (p - 1)) / 2)) 0 := by
          have hH1sq : CongP p 1 ((H 1 (p - 1)) ^ 2) 0 := by
            rcases H1_mod_p2 hp hp7 with ⟨q1, hq1, hq1_eq⟩
            refine ⟨(p : ℚ) ^ 3 * q1 ^ 2, isPInt_mul hp (isPInt_pow hp (isPInt_of_nat p hp) 3) (isPInt_pow hp hq1 2), ?_⟩
            have hq1' : H 1 (p - 1) = (p : ℚ) ^ 2 * q1 := by linarith
            rw [hq1']; ring
          have hdiff := congP_sub hp hH1sq (H_mod_p_eq_zero hp (r := 2) (by omega) (by omega))
          have hhalf := congP_mul_const hp (isPInt_div_nat hp (isPInt_one hp) h2nd) hdiff
          have hmul := congP_mul_p_pow (j := 1) hhalf
          convert hmul using 1 <;> (try push_cast; ring)
        exact congP_trans hp hs (by simpa using congP_sub hp (H1_mod_p2 hp hp7) hpart2)
      rcases H_mod_p_eq_zero hp (r := 2) (by omega) (by omega) with ⟨q2, hq2, hq2_eq⟩
      rcases hsum_mod2 with ⟨qs, hqs, hqs_eq⟩
      refine ⟨(q2 / 2) * qs, isPInt_mul hp (isPInt_div_nat hp hq2 h2nd) hqs, ?_⟩
      have hq2' : H 2 (p - 1) = (p : ℚ) * q2 := by linarith
      have hqs' : ∑ k ∈ Icc 1 (p - 1), 1 / ((k : ℚ) * D k) = (p : ℚ) ^ 2 * qs := by linarith
      rw [hq2', hqs']; ring
    -- Term 3: `H1 * ∑ (H1(k-1) - 1/k)/(k*D k) ≡ 0 (mod p^3)`
    have hT3 : CongP p 3 (H 1 (p - 1) * (∑ k ∈ Icc 1 (p - 1), (H 1 (k - 1) - 1 / (k : ℚ)) / ((k : ℚ) * D k))) 0 := by
      have hsum_mod1 : CongP p 1 (∑ k ∈ Icc 1 (p - 1), (H 1 (k - 1) - 1 / (k : ℚ)) / ((k : ℚ) * D k)) 0 := by
        have hterm : ∀ k ∈ Icc 1 (p - 1),
            CongP p 1 ((H 1 (k - 1) - 1 / (k : ℚ)) / ((k : ℚ) * D k)) (H 1 (k - 1) / (k : ℚ) - 1 / (k : ℚ) ^ 2) := by
          intro k hk; simp only [mem_Icc] at hk
          have hinv := congP_mono hp (by omega : 1 ≤ 3) (inv_prod_one_add_p_div_mod_p3 hp hp7 hk.1 hk.2)
          have hdrop : CongP p 1 (1 - (p : ℚ) * H 1 (k - 1) + (p : ℚ) ^ 2 * ((H 1 (k - 1)) ^ 2 + H 2 (k - 1)) / 2) 1 := by
            refine ⟨-H 1 (k - 1) + (p : ℚ) * ((H 1 (k - 1)) ^ 2 + H 2 (k - 1)) / 2,
              isPInt_add hp (isPInt_neg (isPInt_H hp 1 (k - 1) (by omega)))
                (isPInt_div_nat hp (isPInt_mul hp (isPInt_of_nat p hp)
                  (isPInt_add hp (isPInt_pow hp (isPInt_H hp 1 (k - 1) (by omega)) 2) (isPInt_H hp 2 (k - 1) (by omega)))) h2nd), by ring⟩
          have hnd_k : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
          have hfac : IsPInt p ((H 1 (k - 1) - 1 / (k : ℚ)) / (k : ℚ)) :=
            isPInt_div_nat hp (isPInt_sub hp (isPInt_H hp 1 (k - 1) (by omega))
              (isPInt_div_nat hp (isPInt_one hp) hnd_k)) hnd_k
          have hmul := congP_mul_const hp hfac (congP_trans hp hinv hdrop)
          dsimp only [D]; convert hmul using 1 <;> ring
        have hs := congP_sum hp (Icc 1 (p - 1)) 1 _ _ hterm
        have hhs : ∑ k ∈ Icc 1 (p - 1), (H 1 (k - 1) / (k : ℚ) - 1 / (k : ℚ) ^ 2) =
            ((H 1 (p - 1)) ^ 2 - H 2 (p - 1)) / 2 - H 2 (p - 1) := by
          rw [sum_sub_distrib, hsum_H1_k (p - 1)]; rfl
        rw [hhs] at hs
        have hH1sq : CongP p 1 ((H 1 (p - 1)) ^ 2) 0 := by
          rcases H1_mod_p2 hp hp7 with ⟨q1, hq1, hq1_eq⟩
          refine ⟨(p : ℚ) ^ 3 * q1 ^ 2, isPInt_mul hp (isPInt_pow hp (isPInt_of_nat p hp) 3) (isPInt_pow hp hq1 2), ?_⟩
          have hq1' : H 1 (p - 1) = (p : ℚ) ^ 2 * q1 := by linarith
          rw [hq1']; ring
        have hH2 := H_mod_p_eq_zero hp (r := 2) (by omega) (by omega)
        have hhalf := congP_mul_const hp (isPInt_div_nat hp (isPInt_one hp) h2nd) (congP_sub hp hH1sq hH2)
        have hcomb := congP_sub hp hhalf hH2
        exact congP_trans hp hs (by convert hcomb using 1 <;> ring)
      rcases H1_mod_p2 hp hp7 with ⟨q1, hq1, hq1_eq⟩
      rcases hsum_mod1 with ⟨qs, hqs, hqs_eq⟩
      refine ⟨q1 * qs, isPInt_mul hp hq1 hqs, ?_⟩
      have hq1' : H 1 (p - 1) = (p : ℚ) ^ 2 * q1 := by linarith
      have hqs' : ∑ k ∈ Icc 1 (p - 1), (H 1 (k - 1) - 1 / (k : ℚ)) / ((k : ℚ) * D k) = (p : ℚ) * qs := by linarith
      rw [hq1', hqs']; ring
    have hcomb := congP_add hp (congP_add hp hT1 hT2) hT3
    simpa using hcomb
  -- Step 5: Expand `Q0 ≡ Q00 + p * Q01 + p^2 * Q02 (mod p^3)`
  set Q00 : ℚ := ∑ k ∈ Icc 1 (p - 1), N k
  set Q01 : ℚ := ∑ k ∈ Icc 1 (p - 1), -(H 1 (k - 1)) * N k
  set Q02 : ℚ := ∑ k ∈ Icc 1 (p - 1), (((H 1 (k - 1)) ^ 2 + H 2 (k - 1)) / 2) * N k
  have hQ0_exp : CongP p 3 Q0 (Q00 + (p : ℚ) * Q01 + (p : ℚ) ^ 2 * Q02) := by
    have hterm : ∀ k ∈ Icc 1 (p - 1),
        CongP p 3 (N k / D k)
          (N k + (p : ℚ) * (-(H 1 (k - 1)) * N k) + (p : ℚ) ^ 2 * ((((H 1 (k - 1)) ^ 2 + H 2 (k - 1)) / 2) * N k)) := by
      intro k hk; simp only [mem_Icc] at hk
      have hnd1 : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      have hnd2 : ¬ p ∣ k ^ 2 := fun h => hnd1 (hp.dvd_of_dvd_pow h)
      have hN_int : IsPInt p (N k) := by
        dsimp only [N]
        apply isPInt_div_nat hp _ hnd1
        exact isPInt_add hp (isPInt_sub hp
          (isPInt_div_nat hp (isPInt_sub hp (isPInt_pow hp (isPInt_H hp 1 (k - 1) (by omega)) 2) (isPInt_H hp 2 (k - 1) (by omega))) h2nd)
          (by rw [← Nat.cast_pow]; exact isPInt_div_nat hp (isPInt_one hp) hnd2))
          (isPInt_div_nat hp (isPInt_H hp 1 (k - 1) (by omega)) hnd1)
      have hmul := congP_mul_const hp hN_int (inv_prod_one_add_p_div_mod_p3 hp hp7 hk.1 hk.2)
      dsimp only [D]; convert hmul using 1 <;> ring
    have hs := congP_sum hp (Icc 1 (p - 1)) 3 _ _ hterm
    convert hs using 1
    simp only [sum_add_distrib, ← mul_sum]; rfl
  -- Evaluate `Q00 ≡ -3 * H1 / p^2 + (13/10) * p^2 * B_{p-5} (mod p^3)`
  have hQ00 : CongP p 3 Q00 (-3 * H 1 (p - 1) / (p : ℚ) ^ 2 + (13 / 10 : ℚ) * (p : ℚ) ^ 2 * bernoulli (p - 5)) := by
    have hQ00_eq : Q00 =
        (∑ k ∈ Icc 1 (p - 1), ((H 1 (k - 1)) ^ 2 - H 2 (k - 1)) / (2 * (k : ℚ))) -
        H 3 (p - 1) +
        (∑ k ∈ Icc 1 (p - 1), H 1 (k - 1) / (k : ℚ) ^ 2) := by
      dsimp only [Q00, N]
      have h3 : H 3 (p - 1) = ∑ k ∈ Icc 1 (p - 1), 1 / (k : ℚ) ^ 3 := rfl
      rw [h3, ← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl; intro k _; ring
    rw [hQ00_eq]
    have hcomb := congP_add hp (congP_sub hp (e3_mod_p3 hp hp7) (H3_mod_p3 hp hp7)) (sum_H1_div_sq_mod_p3 hp hp7)
    convert hcomb using 1; ring
  -- Split `P1 = p * H4 + p * P1_rem`, and evaluate `p * H4 ≡ (4/5) * p^2 * B_{p-5} (mod p^3)`
  set P1_rem : ℚ := ∑ n ∈ Icc 1 (p - 1), (H 1 (n - 1) / (n : ℚ) ^ 3 - ((H 1 (n - 1)) ^ 2 - H 2 (n - 1)) / (2 * (n : ℚ) ^ 2))
  have hP1_split : P1 = (p : ℚ) * H 4 (p - 1) + (p : ℚ) * P1_rem := by
    dsimp only [P1, P1_rem]
    have h4 : H 4 (p - 1) = ∑ n ∈ Icc 1 (p - 1), 1 / (n : ℚ) ^ 4 := rfl
    rw [h4, ← mul_add, ← sum_add_distrib]
    congr 1; apply sum_congr rfl; intro n _; ring
  have hpH4 : CongP p 3 ((p : ℚ) * H 4 (p - 1)) ((4 / 5 : ℚ) * (p : ℚ) ^ 2 * bernoulli (p - 5)) := by
    have h := congP_mul_p_pow (j := 1) (H4_mod_p2 hp hp7)
    convert h using 1 <;> ring
  -- Telescope `P1_rem + Q01` mod `p^2`:
  -- `P1_rem + Q01 = (-H1^4/8 + H1^2*H2/4 + H2^2/8) - ∑ H1(k-1)^2/k^2 + 2 ∑ H1(k-1)/k^3 - H4/4`
  have hP1rem_Q01 : CongP p 3 ((p : ℚ) * (P1_rem + Q01)) (-(19 / 5 : ℚ) * (p : ℚ) ^ 2 * bernoulli (p - 5)) := by
    have htel : ∀ n : ℕ,
        ∑ k ∈ Icc 1 n,
          ((H 1 (k - 1) / (k : ℚ) ^ 3 - ((H 1 (k - 1)) ^ 2 - H 2 (k - 1)) / (2 * (k : ℚ) ^ 2)) +
            -(H 1 (k - 1)) * N k) =
        (-(H 1 n) ^ 4 / 8 + (H 1 n) ^ 2 * H 2 n / 4 + (H 2 n) ^ 2 / 8) -
        (∑ k ∈ Icc 1 n, (H 1 (k - 1)) ^ 2 / (k : ℚ) ^ 2) +
        2 * (∑ k ∈ Icc 1 n, H 1 (k - 1) / (k : ℚ) ^ 3) - H 4 n / 4 := by
      intro n; induction n with
      | zero => simp [H]
      | succ m ih =>
        have hins : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hins, sum_insert (by simp only [mem_Icc]; omega),
            sum_insert (by simp only [mem_Icc]; omega),
            sum_insert (by simp only [mem_Icc]; omega), ih, Nat.add_sub_cancel,
            H_succ, H_succ, H_succ, pow_one]
        dsimp only [N]; push_cast
        have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
        field_simp [hm1]; ring
    have hsum_eq : P1_rem + Q01 =
        (-(H 1 (p - 1)) ^ 4 / 8 + (H 1 (p - 1)) ^ 2 * H 2 (p - 1) / 4 + (H 2 (p - 1)) ^ 2 / 8) -
        (∑ k ∈ Icc 1 (p - 1), (H 1 (k - 1)) ^ 2 / (k : ℚ) ^ 2) +
        2 * (∑ k ∈ Icc 1 (p - 1), H 1 (k - 1) / (k : ℚ) ^ 3) - H 4 (p - 1) / 4 := by
      rw [← htel (p - 1)]; dsimp only [P1_rem, Q01]; rw [← sum_add_distrib]
    have hbdry : CongP p 2 (-(H 1 (p - 1)) ^ 4 / 8 + (H 1 (p - 1)) ^ 2 * H 2 (p - 1) / 4 + (H 2 (p - 1)) ^ 2 / 8) 0 := by
      rcases H1_mod_p2 hp hp7 with ⟨q1, hq1, hq1_eq⟩
      rcases H_mod_p_eq_zero hp (r := 2) (by omega) (by omega) with ⟨q2, hq2, hq2_eq⟩
      have hq1' : H 1 (p - 1) = (p : ℚ) ^ 2 * q1 := by linarith
      have hq2' : H 2 (p - 1) = (p : ℚ) * q2 := by linarith
      refine ⟨-(p : ℚ) ^ 6 * q1 ^ 4 / 8 + (p : ℚ) ^ 3 * q1 ^ 2 * q2 / 4 + q2 ^ 2 / 8, ?_, ?_⟩
      · exact isPInt_add hp (isPInt_add hp
          (isPInt_div_nat hp (isPInt_mul hp (isPInt_neg (isPInt_pow hp (isPInt_of_nat p hp) 6)) (isPInt_pow hp hq1 4)) h8nd)
          (isPInt_div_nat hp (isPInt_mul hp (isPInt_mul hp (isPInt_pow hp (isPInt_of_nat p hp) 3) (isPInt_pow hp hq1 2)) hq2) h4nd))
          (isPInt_div_nat hp (isPInt_pow hp hq2 2) h8nd)
      · rw [hq1', hq2']; ring
    have hmod2 : CongP p 2 (P1_rem + Q01) (-(19 / 5 : ℚ) * (p : ℚ) * bernoulli (p - 5)) := by
      rw [hsum_eq]
      have hH4_4 := congP_mul_const hp (isPInt_div_nat hp (isPInt_one hp) h4nd) (H4_mod_p2 hp hp7)
      have hcomb := congP_sub hp (congP_add hp (congP_sub hp hbdry (sum_H1_sq_div_sq_mod_p2 hp hp7))
        (congP_mul_const hp (isPInt_of_nat 2 hp) (sum_H1_div_cube_mod_p2 hp hp7)))
        (by convert hH4_4 using 1 <;> ring)
      convert hcomb using 1 <;> (push_cast; ring)
    have hmul := congP_mul_p_pow (j := 1) hmod2
    convert hmul using 1 <;> ring
  -- Telescope `Q02` mod `p`:
  -- `Q02 = (H1^5/20 - H1*H2^2/4) - D + B + H5/5`
  have hp2Q02 : CongP p 3 ((p : ℚ) ^ 2 * Q02) ((3 / 2 : ℚ) * (p : ℚ) ^ 2 * bernoulli (p - 5)) := by
    have htel : ∀ n : ℕ,
        ∑ k ∈ Icc 1 n, (((H 1 (k - 1)) ^ 2 + H 2 (k - 1)) / 2) * N k =
        ((H 1 n) ^ 5 / 20 - H 1 n * (H 2 n) ^ 2 / 4) -
        (∑ k ∈ Icc 1 n, (H 1 (k - 1)) ^ 2 / (k : ℚ) ^ 3) +
        (∑ k ∈ Icc 1 n, H 1 (k - 1) * H 2 (k - 1) / (k : ℚ) ^ 2) + H 5 n / 5 := by
      intro n; induction n with
      | zero => simp [H]
      | succ m ih =>
        have hins : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hins, sum_insert (by simp only [mem_Icc]; omega),
            sum_insert (by simp only [mem_Icc]; omega),
            sum_insert (by simp only [mem_Icc]; omega), ih, Nat.add_sub_cancel,
            H_succ, H_succ, H_succ, pow_one]
        dsimp only [N]; push_cast
        have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
        field_simp [hm1]; ring
    have hbdry : CongP p 1 ((H 1 (p - 1)) ^ 5 / 20 - H 1 (p - 1) * (H 2 (p - 1)) ^ 2 / 4) 0 := by
      rcases H1_mod_p2 hp hp7 with ⟨q1, hq1, hq1_eq⟩
      rcases H_mod_p_eq_zero hp (r := 2) (by omega) (by omega) with ⟨q2, hq2, hq2_eq⟩
      have hq1' : H 1 (p - 1) = (p : ℚ) ^ 2 * q1 := by linarith
      have hq2' : H 2 (p - 1) = (p : ℚ) * q2 := by linarith
      refine ⟨(p : ℚ) ^ 9 * q1 ^ 5 / 20 - (p : ℚ) ^ 3 * q1 * q2 ^ 2 / 4, ?_, ?_⟩
      · exact isPInt_sub hp
          (isPInt_div_nat hp (isPInt_mul hp (isPInt_pow hp (isPInt_of_nat p hp) 9) (isPInt_pow hp hq1 5)) h20nd)
          (isPInt_div_nat hp (isPInt_mul hp (isPInt_mul hp (isPInt_pow hp (isPInt_of_nat p hp) 3) hq1) (isPInt_pow hp hq2 2)) h4nd)
      · rw [hq1', hq2']; ring
    have hmod1 : CongP p 1 Q02 ((3 / 2 : ℚ) * bernoulli (p - 5)) := by
      dsimp only [Q02]; rw [htel (p - 1)]
      have hH5_5 := congP_mul_const hp (isPInt_div_nat hp (isPInt_one hp) h5nd)
        (H_mod_p_eq_zero hp (r := 5) (by omega) (by omega))
      have hcomb := congP_add hp (congP_add hp (congP_sub hp hbdry (D_mod_p hp hp7)) (B_mod_p hp hp7))
        (by convert hH5_5 using 1 <;> ring)
      convert hcomb using 1 <;> ring
    have hmul := congP_mul_p_pow (j := 2) hmod1
    convert hmul using 1 <;> ring
  -- Combine ALL pieces mod `p^3`!
  -- `p * ∑ term k = p * H4 + Q00 + p * (P1_rem + Q01) + p^2 * Q02 + Qhp`
  -- `≡ (4/5 + 13/10 - 19/5 + 3/2) * p^2 * B_{p-5} - 3 * H1 / p^2`
  -- `= -(1/5) * p^2 * B_{p-5} - 3 * H1 / p^2 (mod p^3)`
  have htot : CongP p 3 ((p : ℚ) * ∑ k ∈ Icc 1 (p - 1), term k)
      (-3 * H 1 (p - 1) / (p : ℚ) ^ 2 - (1 / 5 : ℚ) * (p : ℚ) ^ 2 * bernoulli (p - 5)) := by
    have hstep1 : CongP p 3 (P1 + Q0 + Qhp)
        ((p : ℚ) * H 4 (p - 1) + Q00 + (p : ℚ) * (P1_rem + Q01) + (p : ℚ) ^ 2 * Q02 + 0) := by
      have h1 := congP_add hp (congP_add hp (congP_refl hp 3 P1) hQ0_exp) hQhp
      convert h1 using 1; rw [hP1_split]; ring
    have hstep2 := congP_add hp (congP_add hp (congP_add hp (congP_add hp hpH4 hQ00) hP1rem_Q01) hp2Q02) (congP_refl hp 3 0)
    rw [hdecomp]
    exact congP_trans hp hstep1 (by convert hstep2 using 1; ring)
  -- Divide by `p^2` to get `CongP p 1 (S_rat p + bernoulli (p - 5) / 5) 0`!
  rcases htot with ⟨q, hq, hq_eq⟩
  refine ⟨q, hq, ?_⟩
  unfold S_rat
  rw [← H_one_eq_harmonic (p - 1)]
  have hp2 : (p : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hp0
  apply mul_left_cancel₀ hp2
  calc (p : ℚ) ^ 2 * (((p : ℚ) * ∑ k ∈ Icc 1 (p - 1), term k + 3 * H 1 (p - 1) / (p : ℚ) ^ 2) / (p : ℚ) ^ 2 +
          bernoulli (p - 5) / 5 - 0)
      = (p : ℚ) * ∑ k ∈ Icc 1 (p - 1), term k -
          (-3 * H 1 (p - 1) / (p : ℚ) ^ 2 - (1 / 5 : ℚ) * (p : ℚ) ^ 2 * bernoulli (p - 5)) := by
        field_simp [hp2]; ring
    _ = (p : ℚ) ^ 3 * q := hq_eq
    _ = (p : ℚ) ^ 2 * ((p : ℚ) ^ 1 * q) := by ring

/-! ### Nonzeroness of `S_rat p + bernoulli (p - 5) / 5` and Part (ii) -/

/-- Exact value `bernoulli 8 = -1 / 30`. -/
lemma bernoulli_eight_eq : bernoulli 8 = -(1 / 30 : ℚ) := by
  have h0 : bernoulli 0 = 1 := bernoulli_zero
  have h1 : bernoulli 1 = -(1 / 2 : ℚ) := by rw [bernoulli_one]; norm_num
  have h2 : bernoulli 2 = (1 / 6 : ℚ) := by rw [bernoulli_two]; norm_num
  have h3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have h5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have h7 : bernoulli 7 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have h4 : bernoulli 4 = -(1 / 30 : ℚ) := by
    have hs := sum_bernoulli 5
    norm_num [Finset.sum_range_succ, Nat.choose, h0, h1, h2, h3] at hs
    linarith
  have h6 : bernoulli 6 = (1 / 42 : ℚ) := by
    have hs := sum_bernoulli 7
    norm_num [Finset.sum_range_succ, Nat.choose, h0, h1, h2, h3, h4, h5] at hs
    linarith
  have hs := sum_bernoulli 9
  norm_num [Finset.sum_range_succ, Nat.choose, h0, h1, h2, h3, h4, h5, h6, h7] at hs
  linarith

/-- `S_rat p > 0` for every prime `p ≥ 7`. -/
lemma S_rat_pos {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) : 0 < S_rat p := by
  unfold S_rat
  apply div_pos _ (by positivity)
  have hsum_nn : 0 ≤ ∑ k ∈ Icc 1 (p - 1), term k := by
    apply Finset.sum_nonneg; intro k hk; simp only [mem_Icc] at hk
    unfold term
    have hH_nn : (0 : ℚ) ≤ harmonic (k - 1) := by
      rw [← H_one_eq_harmonic]; unfold H; apply Finset.sum_nonneg; intro j _; positivity
    have hch_pos : 0 < (Nat.choose (2 * k) k : ℚ) := by
      exact_mod_cast Nat.choose_pos (by omega : k ≤ 2 * k)
    positivity
  have hH_pos : 0 < harmonic (p - 1) := by
    rw [← H_one_eq_harmonic]
    unfold H
    have h1mem : 1 ∈ Icc 1 (p - 1) := mem_Icc.mpr ⟨le_refl 1, by omega⟩
    have hle : (1 : ℚ) / (1 : ℚ) ^ 1 ≤ ∑ j ∈ Icc 1 (p - 1), (1 : ℚ) / (j : ℚ) ^ 1 :=
      Finset.single_le_sum (f := fun j : ℕ => (1 : ℚ) / (j : ℚ) ^ 1) (fun j _ => by positivity) h1mem
    linarith
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
  positivity

/-- Lower bound on `|bernoulli (2 * m)|` for `m ≥ 6`: `|bernoulli (2 * m)| > 1 / 4`. -/
lemma abs_bernoulli_gt_quarter {m : ℕ} (hm : 6 ≤ m) :
    (1 / 5 : ℝ) < |(bernoulli (2 * m) : ℝ)| := by
  have hzeta := hasSum_zeta_nat (k := m) (by omega)
  -- `∑ 1 / n^(2m) ≥ 1` (the `n = 1` term alone is `1`, and all terms are `≥ 0`)
  have hsum_ge_one : (1 : ℝ) ≤ (-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m) *
      (bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ) := by
    have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ (2 * m) ≤ _ := le_hasSum hzeta (1 : ℕ) (by intro n _; positivity)
    simpa using h1
  -- Take absolute values: `1 ≤ 2^(2m-1) * π^(2m) * |B_{2m}| / (2m)!`
  have habs : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m) * |(bernoulli (2 * m) : ℝ)| /
      ((2 * m).factorial : ℝ) := by
    calc (1 : ℝ) ≤ |(-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m) *
            (bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ)| :=
          le_trans hsum_ge_one (le_abs_self _)
      _ = (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m) * |(bernoulli (2 * m) : ℝ)| /
            ((2 * m).factorial : ℝ) := by
          rw [abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * m - 1)),
              abs_of_pos (by positivity : (0 : ℝ) < Real.pi ^ (2 * m)),
              abs_of_pos (by positivity : (0 : ℝ) < ((2 * m).factorial : ℝ))]
  -- Since `π < 3.15`, `2 * π < 6.3`, so `2^(2m-1) * π^(2m) < (6.3)^(2m) / 2`
  have hpi : Real.pi < (63 / 20 : ℝ) := by linarith [Real.pi_lt_d2]
  have h2pi : 2 * Real.pi < (63 / 10 : ℝ) := by linarith
  -- Prove by induction on `m ≥ 6` that `(63/10)^(2m) < 8 * (2m)!`
  have hfac_bound : ∀ r : ℕ, 6 ≤ r → ((63 / 10 : ℝ)) ^ (2 * r) < 10 * ((2 * r).factorial : ℝ) := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base =>
      have h12 : (Nat.factorial 12 : ℝ) = 479001600 := by norm_num [Nat.factorial]
      rw [show 2 * 6 = 12 by omega, h12]; norm_num
    | succ r hr ih =>
      rw [show 2 * (r + 1) = 2 * r + 2 by omega, pow_add,
          Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
      have hstep : ((63 / 10 : ℝ)) ^ 2 < ((2 * r + 2 : ℕ) : ℝ) * ((2 * r + 1 : ℕ) : ℝ) := by
        have hr6 : (6 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        push_cast; nlinarith
      have hpos : (0 : ℝ) < ((63 / 10 : ℝ)) ^ (2 * r) := by positivity
      calc ((63 / 10 : ℝ)) ^ (2 * r) * ((63 / 10 : ℝ)) ^ 2
          < (10 * ((2 * r).factorial : ℝ)) * (((2 * r + 2 : ℕ) : ℝ) * ((2 * r + 1 : ℕ) : ℝ)) := by
            exact mul_lt_mul'' ih hstep (by positivity) (by positivity)
        _ = 10 * (((2 * r + 2 : ℕ) : ℝ) * (((2 * r + 1 : ℕ) : ℝ) * ((2 * r).factorial : ℝ))) := by ring
  have hfac := hfac_bound m hm
  have hpow_lt : (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m) < 5 * ((2 * m).factorial : ℝ) := by
    have h1 : (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m) = (2 * Real.pi) ^ (2 * m) / 2 := by
      rw [mul_pow]
      have h2m : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ (2 * m - 1) * 2 := by
        conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ]
      rw [h2m]; ring
    rw [h1]
    have h2 : (2 * Real.pi) ^ (2 * m) < ((63 / 10 : ℝ)) ^ (2 * m) :=
      pow_lt_pow_left₀ h2pi (by positivity) (by omega)
    linarith
  have hfac_pos : (0 : ℝ) < ((2 * m).factorial : ℝ) := by positivity
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m) := by positivity
  rw [le_div_iff₀ hfac_pos] at habs
  nlinarith

/-- Nonzeroness: `S_rat p + bernoulli (p - 5) / 5 ≠ 0` for every prime `p ≥ 7`. -/
lemma S_add_bernoulli_ne_zero {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    S_rat p + bernoulli (p - 5) / 5 ≠ 0 := by
  by_cases hp17 : 17 ≤ p
  · -- Case `p ≥ 17`: `0 < S_rat p < 1/40 < 1/20 < |bernoulli (p - 5)| / 5`
    have hS_pos : (0 : ℝ) < (S_rat p : ℝ) := by exact_mod_cast S_rat_pos hp hp7
    -- Upper bound `∑_{k=1}^{p-1} term k ≤ π^4 / 360 < 0.28` using `part_i`
    have hsum_le : ((∑ k ∈ Icc 1 (p - 1), term k : ℚ) : ℝ) ≤ Real.pi ^ 4 / 360 := by
      have hshift : ((∑ k ∈ Icc 1 (p - 1), term k : ℚ) : ℝ) =
          ∑ k ∈ range (p - 1), ((term (k + 1) : ℚ) : ℝ) := by
        rw [Rat.cast_sum]
        refine sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [mem_Icc, mem_range] at hk ⊢; omega
        · intro a ha b hb hab; simp only [mem_Icc] at ha hb; omega
        · intro b hb; simp only [mem_range] at hb; exact ⟨b + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk; simp only [mem_Icc] at hk; rw [show k - 1 + 1 = k by omega]
      rw [hshift]
      refine sum_le_hasSum (range (p - 1)) (fun k _ => ?_) part_i
      exact_mod_cast (by
        unfold term
        have hH_nn : (0 : ℚ) ≤ harmonic (k + 1 - 1) := by
          rw [← H_one_eq_harmonic]; unfold H; apply Finset.sum_nonneg; intro j _; positivity
        have hch_pos : 0 < (Nat.choose (2 * (k + 1)) (k + 1) : ℚ) := by
          exact_mod_cast Nat.choose_pos (by omega : k + 1 ≤ 2 * (k + 1))
        positivity : (0 : ℚ) ≤ term (k + 1))
    have hpi4 : Real.pi ^ 4 / 360 < (28 / 100 : ℝ) := by
      have hpi : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d2]
      have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
      have hpow : Real.pi ^ 4 < (315 / 100 : ℝ) ^ 4 := pow_lt_pow_left₀ hpi (le_of_lt hpi_pos) (by omega)
      linarith [show (315 / 100 : ℝ) ^ 4 / 360 < (28 / 100 : ℝ) by norm_num]
    have hH_le : ((harmonic (p - 1) : ℚ) : ℝ) ≤ (p : ℝ) := by
      rw [← H_one_eq_harmonic]
      have hle : H 1 (p - 1) ≤ (p - 1 : ℕ) := by
        unfold H
        calc ∑ k ∈ Icc 1 (p - 1), (1 : ℚ) / (k : ℚ) ^ 1
            ≤ ∑ _k ∈ Icc 1 (p - 1), (1 : ℚ) := by
              apply Finset.sum_le_sum; intro k hk; simp only [mem_Icc] at hk
              have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
              rw [pow_one, div_le_one hk_pos]
              exact_mod_cast hk.1
          _ = (p - 1 : ℕ) := by simp [Nat.card_Icc]
      have hleR : ((H 1 (p - 1) : ℚ) : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hle
      have hp1R : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
      linarith
    have hS_lt : (S_rat p : ℝ) < (1 / 40 : ℝ) := by
      have hpR : (17 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp17
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      unfold S_rat
      rw [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat]
      have h1 : ((p : ℝ) * ((∑ k ∈ Icc 1 (p - 1), term k : ℚ) : ℝ) +
          3 * ((harmonic (p - 1) : ℚ) : ℝ) / (p : ℝ) ^ 2) / (p : ℝ) ^ 2 =
          ((∑ k ∈ Icc 1 (p - 1), term k : ℚ) : ℝ) / (p : ℝ) +
          3 * ((harmonic (p - 1) : ℚ) : ℝ) / (p : ℝ) ^ 4 := by
        field_simp [ne_of_gt hp_pos]
      rw [h1]
      have ha : ((∑ k ∈ Icc 1 (p - 1), term k : ℚ) : ℝ) / (p : ℝ) < (28 / 100 : ℝ) / 17 := by
        calc ((∑ k ∈ Icc 1 (p - 1), term k : ℚ) : ℝ) / (p : ℝ)
            < (28 / 100 : ℝ) / (p : ℝ) := div_lt_div_of_pos_right (lt_of_le_of_lt hsum_le hpi4) hp_pos
          _ ≤ (28 / 100 : ℝ) / 17 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpR
      have hb : 3 * ((harmonic (p - 1) : ℚ) : ℝ) / (p : ℝ) ^ 4 ≤ 3 / 17 ^ 3 := by
        calc 3 * ((harmonic (p - 1) : ℚ) : ℝ) / (p : ℝ) ^ 4
            ≤ 3 * (p : ℝ) / (p : ℝ) ^ 4 := by gcongr
          _ = 3 / (p : ℝ) ^ 3 := by field_simp [ne_of_gt hp_pos]
          _ ≤ 3 / 17 ^ 3 := by gcongr
      linarith
    -- Lower bound `|bernoulli (p - 5) / 5| > 1 / 20`
    have heven : ∃ m : ℕ, p - 5 = 2 * m ∧ 6 ≤ m := by
      have ho := hp.odd_of_ne_two (by omega)
      obtain ⟨t, ht⟩ := ho
      exact ⟨t - 2, by omega, by omega⟩
    rcases heven with ⟨m, hm_eq, hm6⟩
    have hB_gt : (1 / 25 : ℝ) < |(bernoulli (p - 5) : ℝ)| / 5 := by
      rw [hm_eq]; linarith [abs_bernoulli_gt_quarter hm6]
    intro hzero
    have hzeroR : (S_rat p : ℝ) + (bernoulli (p - 5) : ℝ) / 5 = 0 := by exact_mod_cast hzero
    have habs_eq : |(bernoulli (p - 5) : ℝ)| / 5 = (S_rat p : ℝ) := by
      have hneg : (bernoulli (p - 5) : ℝ) / 5 = -(S_rat p : ℝ) := by linarith
      have : |(bernoulli (p - 5) : ℝ) / 5| = (S_rat p : ℝ) := by
        rw [hneg, abs_neg, abs_of_pos hS_pos]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5)] at this
      exact this
    linarith
  · -- Small primes `7 ≤ p < 17`: `p ∈ {7, 11, 13}`
    have hp_cases : p = 7 ∨ p = 11 ∨ p = 13 := by
      have hlt : p < 17 := by omega
      interval_cases p <;> (try norm_num at hp) <;> omega
    rcases hp_cases with rfl | rfl | rfl
    · -- `p = 7`: `S_rat 7 > 0` and `bernoulli 2 = 1/6 > 0`
      have hS := S_rat_pos hp hp7
      have hB : (0 : ℚ) < bernoulli (7 - 5) := by rw [show 7 - 5 = 2 by omega, bernoulli_two]; norm_num
      linarith
    · -- `p = 11`: `S_rat 11 > 0` and `bernoulli 6 > 0` (via `hasSum_zeta_nat` at `k = 3`)
      have hS := S_rat_pos hp hp7
      have hB : (0 : ℚ) < bernoulli (11 - 5) := by
        have hzeta := hasSum_zeta_nat (k := 3) (by omega)
        have hpos : (0 : ℝ) < (-1 : ℝ) ^ (3 + 1) * (2 : ℝ) ^ (2 * 3 - 1) * Real.pi ^ (2 * 3) *
            (bernoulli (2 * 3) : ℝ) / ((2 * 3).factorial : ℝ) := by
          have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ (2 * 3) ≤ _ := le_hasSum hzeta (1 : ℕ) (by intro n _; positivity)
          norm_num at h1; linarith
        have hB_R : (0 : ℝ) < (bernoulli 6 : ℝ) := by
          have hfac_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * 3 - 1) * Real.pi ^ (2 * 3) / ((2 * 3).factorial : ℝ) := by positivity
          have : (-1 : ℝ) ^ (3 + 1) * (2 : ℝ) ^ (2 * 3 - 1) * Real.pi ^ (2 * 3) * (bernoulli (2 * 3) : ℝ) /
              ((2 * 3).factorial : ℝ) = ((2 : ℝ) ^ (2 * 3 - 1) * Real.pi ^ (2 * 3) / ((2 * 3).factorial : ℝ)) *
              (bernoulli 6 : ℝ) := by norm_num; ring
          rw [this] at hpos
          exact pos_of_mul_pos_right hpos (le_of_lt hfac_pos)
        exact_mod_cast hB_R
      linarith
    · -- `p = 13`: `S_rat 13 ≥ term 2 / 13 = 5 / 312 > 1 / 150 = -bernoulli 8 / 5`
      have hB : bernoulli (13 - 5) = -(1 / 30 : ℚ) := bernoulli_eight_eq
      have hS_ge : (5 / 312 : ℚ) ≤ S_rat 13 := by
        unfold S_rat
        have h2mem : 2 ∈ Icc 1 (13 - 1) := by decide
        have hterm2 : term 2 = (5 / 24 : ℚ) := by
          unfold term
          have hH1 : harmonic 1 = 1 := by simp [harmonic]
          have hch : Nat.choose 4 2 = 6 := by decide
          norm_num [hH1, hch]
        have hsum_ge : term 2 ≤ ∑ k ∈ Icc 1 (13 - 1), term k :=
          Finset.single_le_sum (fun k hk => by
            simp only [mem_Icc] at hk
            unfold term
            have hH_nn : 0 ≤ harmonic (k - 1) := by
              unfold harmonic; apply Finset.sum_nonneg; intro j _; positivity
            have hch_pos : 0 < (Nat.choose (2 * k) k : ℚ) := by
              exact_mod_cast Nat.choose_pos (by omega : k ≤ 2 * k)
            positivity) h2mem
        have hH_nn : (0 : ℚ) ≤ harmonic (13 - 1) := by
          rw [← H_one_eq_harmonic]; unfold H; apply Finset.sum_nonneg; intro j _; positivity
        rw [hterm2] at hsum_ge
        linarith
      rw [hB]; linarith

/-- Part (ii) of `oeis-a279859`. -/
theorem part_ii :
    ∀ p : ℕ, p.Prime → 7 ≤ p → (1 : ℤ) ≤ padicValRat p (S_rat p + bernoulli (p - 5) / 5) := by
  intro p hp hp7
  exact one_le_padicValRat_of_congP hp (S_add_bernoulli_ne_zero hp hp7) (S_add_bernoulli_cong_zero hp hp7)

end A279859

theorem OMA.solution : type_of% @OMA.S_oeis_a279859.main :=
  ⟨A279859.part_i, A279859.part_ii⟩
