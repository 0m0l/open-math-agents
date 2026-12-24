import OMAStatements.S_mo_473689
import Mathlib.Tactic

namespace OMA.S_mo_473689

private lemma congrArg2 {α β γ : Type*} (f : α → β → γ) {a₁ a₂ : α} {b₁ b₂ : β} (ha : a₁ = a₂) (hb : b₁ = b₂) : f a₁ b₁ = f a₂ b₂ := ha ▸ hb ▸ rfl

/-! ### Section 1: Basic `sumNat`, `sumFinRat`, `Poly3`, and `sumFinPoly` algebra -/

private lemma sumNat_zero_fn (n : Nat) : sumNat n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumNat, ih]

private lemma sumNat_add (n : Nat) (f g : Nat → Rat) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNat, ih]
    rw [Rat.add_assoc, Rat.add_assoc]
    congr 1
    rw [← Rat.add_assoc, ← Rat.add_assoc]
    congr 1
    exact Rat.add_comm _ _

private lemma sumNat_sub (n : Nat) (f g : Nat → Rat) :
    sumNat n (fun i => f i - g i) = sumNat n f - sumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNat, ih]
    ring

private lemma sumNat_mul_left (n : Nat) (c : Rat) (f : Nat → Rat) :
    sumNat n (fun i => c * f i) = c * sumNat n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumNat, ih, Rat.mul_add]

private lemma sumNat_mul_right (n : Nat) (f : Nat → Rat) (c : Rat) :
    sumNat n (fun i => f i * c) = sumNat n f * c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumNat, ih, Rat.add_mul]

private lemma sumNat_congr (n : Nat) {f g : Nat → Rat} (h : ∀ i, i ≤ n → f i = g i) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    simp only [sumNat]
    rw [ih (fun i hi => h i (Nat.le_succ_of_le hi)), h (n + 1) (Nat.le_refl _)]

private lemma sumNat_eq_zero (n : Nat) {f : Nat → Rat} (h : ∀ i, i ≤ n → f i = 0) :
    sumNat n f = 0 := by
  rw [sumNat_congr n h, sumNat_zero_fn]

private lemma sumNat_rev (n : Nat) (f : Nat → Rat) :
    sumNat n (fun i => f (n - i)) = sumNat n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hsplit : ∀ m (g : Nat → Rat),
        sumNat (m + 1) g = g 0 + sumNat m (fun i => g (i + 1)) := by
      intro m g
      induction m with
      | zero => rfl
      | succ m ihm =>
        change sumNat (m + 1) g + g (m + 1 + 1) = g 0 + (sumNat m (fun i => g (i + 1)) + g (m + 1 + 1))
        rw [ihm]
        ring
    rw [hsplit n (fun i => f (n + 1 - i))]
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    rw [ih, sumNat, Rat.add_comm]

private lemma sumNat_swap (m n : Nat) (f : Nat → Nat → Rat) :
    sumNat m (fun i => sumNat n (fun j => f i j)) =
    sumNat n (fun j => sumNat m (fun i => f i j)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumNat, ih, sumNat_add]

private lemma sumNat_tri (n : Nat) (f : Nat → Nat → Nat → Rat) :
    sumNat n (fun a => sumNat (n - a) (fun b => f a b (n - a - b))) =
    sumNat n (fun s => sumNat s (fun a => f a (s - a) (n - s))) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have h1 : sumNat (n + 1) (fun a => sumNat (n + 1 - a) (fun b => f a b (n + 1 - a - b))) =
        sumNat n (fun a => sumNat (n - a) (fun b => f a b (n + 1 - a - b)) + f a (n + 1 - a) 0) +
        f (n + 1) 0 0 := by
      simp only [sumNat, Nat.sub_self]
      congr 1
      apply sumNat_congr n
      intro a ha
      have hsub : n + 1 - a = (n - a) + 1 := by omega
      rw [hsub]
      simp only [sumNat, Nat.sub_self]
    rw [h1, sumNat_add, Rat.add_assoc]
    have h2 : sumNat n (fun a => f a (n + 1 - a) 0) + f (n + 1) 0 0 =
        sumNat (n + 1) (fun a => f a (n + 1 - a) 0) := by
      simp only [sumNat, Nat.sub_self]
    rw [h2]
    have h3 : sumNat n (fun a => sumNat (n - a) (fun b => f a b (n + 1 - a - b))) =
        sumNat n (fun s => sumNat s (fun a => f a (s - a) (n + 1 - s))) := by
      have hcongr : sumNat n (fun a => sumNat (n - a) (fun b => f a b (n + 1 - a - b))) =
          sumNat n (fun a => sumNat (n - a) (fun b => f a b (n - a - b + 1))) := by
        apply sumNat_congr n; intro a ha
        apply sumNat_congr (n - a); intro b hb
        have : n + 1 - a - b = n - a - b + 1 := by omega
        rw [this]
      rw [hcongr, ih (fun a b c => f a b (c + 1))]
      apply sumNat_congr n; intro s hs
      apply sumNat_congr s; intro a _
      have : n - s + 1 = n + 1 - s := by omega
      rw [this]
    rw [h3]
    simp only [sumNat, Nat.sub_self]

/-! ### `Poly3` ring laws -/

private lemma polyAdd_comm (f g : Poly3) : polyAdd f g = polyAdd g f := by
  funext i j k; exact Rat.add_comm _ _

private lemma polyAdd_assoc (f g h : Poly3) : polyAdd (polyAdd f g) h = polyAdd f (polyAdd g h) := by
  funext i j k; exact Rat.add_assoc _ _ _

private lemma polyAdd_zero (f : Poly3) : polyAdd f polyZero = f := by
  funext i j k; exact Rat.add_zero _

private lemma polyZero_add (f : Poly3) : polyAdd polyZero f = f := by
  funext i j k; exact Rat.zero_add _

private lemma polySub_self (f : Poly3) : polySub f f = polyZero := by
  funext i j k; exact Rat.sub_self

private lemma polyMul_zero (f : Poly3) : polyMul f polyZero = polyZero := by
  funext i j k
  simp only [polyMul, polyZero]
  apply sumNat_eq_zero; intro a _
  apply sumNat_eq_zero; intro b _
  apply sumNat_eq_zero; intro c _
  exact Rat.mul_zero _

private lemma polyZero_mul (f : Poly3) : polyMul polyZero f = polyZero := by
  funext i j k
  simp only [polyMul, polyZero]
  apply sumNat_eq_zero; intro a _
  apply sumNat_eq_zero; intro b _
  apply sumNat_eq_zero; intro c _
  exact Rat.zero_mul _

private lemma polyMul_comm (f g : Poly3) : polyMul f g = polyMul g f := by
  funext i j k
  simp only [polyMul]
  rw [← sumNat_rev i]
  apply sumNat_congr i; intro a ha
  rw [← sumNat_rev j]
  apply sumNat_congr j; intro b hb
  rw [← sumNat_rev k]
  apply sumNat_congr k; intro c hc
  have h1 : i - (i - a) = a := by omega
  have h2 : j - (j - b) = b := by omega
  have h3 : k - (k - c) = c := by omega
  rw [h1, h2, h3, Rat.mul_comm]

private lemma polyMul_add (f g h : Poly3) :
    polyMul f (polyAdd g h) = polyAdd (polyMul f g) (polyMul f h) := by
  funext i j k
  simp only [polyMul, polyAdd]
  simp_rw [Rat.mul_add, sumNat_add]

private lemma polyAdd_mul (f g h : Poly3) :
    polyMul (polyAdd f g) h = polyAdd (polyMul f h) (polyMul g h) := by
  rw [polyMul_comm, polyMul_add, polyMul_comm h f, polyMul_comm h g]

private lemma polyMul_sub (f g h : Poly3) :
    polyMul f (polySub g h) = polySub (polyMul f g) (polyMul f h) := by
  funext i j k
  simp only [polyMul, polySub]
  simp_rw [mul_sub, sumNat_sub]

private lemma polySub_mul (f g h : Poly3) :
    polyMul (polySub f g) h = polySub (polyMul f h) (polyMul g h) := by
  rw [polyMul_comm, polyMul_sub, polyMul_comm h f, polyMul_comm h g]

private lemma polySmul_mul (c : Rat) (f g : Poly3) :
    polyMul (polySmul c f) g = polySmul c (polyMul f g) := by
  funext i j k
  simp only [polyMul, polySmul]
  simp_rw [Rat.mul_assoc, sumNat_mul_left]

private lemma polyMul_smul (f : Poly3) (c : Rat) (g : Poly3) :
    polyMul f (polySmul c g) = polySmul c (polyMul f g) := by
  rw [polyMul_comm, polySmul_mul, polyMul_comm]

private lemma polyConst_mul (c : Rat) (f : Poly3) :
    polyMul (polyConst c) f = polySmul c f := by
  funext i j k
  simp only [polyMul, polyConst, polySmul]
  have h0 : ∀ n (g : Nat → Rat), sumNat n (fun a => if a = 0 then g a else 0) = g 0 := by
    intro n g
    induction n with
    | zero => simp [sumNat]
    | succ n ih => simp [sumNat, ih]
  have step1 : ∀ a,
      sumNat j (fun b => sumNat k (fun c1 =>
        (if a = 0 ∧ b = 0 ∧ c1 = 0 then c else 0) * f (i - a) (j - b) (k - c1))) =
      if a = 0 then c * f (i - a) j k else 0 := by
    intro a
    by_cases ha : a = 0
    · subst ha
      simp only [true_and, ↓reduceIte]
      have step2 : ∀ b,
          sumNat k (fun c1 => (if b = 0 ∧ c1 = 0 then c else 0) * f i (j - b) (k - c1)) =
          if b = 0 then c * f i (j - b) k else 0 := by
        intro b
        by_cases hb : b = 0
        · subst hb
          simp only [true_and, ↓reduceIte, Nat.sub_zero]
          have : (fun c1 => (if c1 = 0 then c else 0) * f i j (k - c1)) =
                 (fun c1 => if c1 = 0 then c * f i j (k - c1) else 0) := by
            funext c1; split <;> simp
          rw [this, h0 k]; simp only [Nat.sub_zero]
        · simp only [hb, false_and, ↓reduceIte, Rat.zero_mul]
          exact sumNat_zero_fn k
      simp only [Nat.sub_zero]
      simp_rw [step2]
      rw [h0 j]; simp only [Nat.sub_zero]
    · simp only [ha, false_and, ↓reduceIte, Rat.zero_mul]
      apply sumNat_eq_zero; intro b _; exact sumNat_zero_fn k
  simp_rw [step1]
  rw [h0 i]; simp only [Nat.sub_zero]

private lemma polyMul_const (f : Poly3) (c : Rat) :
    polyMul f (polyConst c) = polySmul c f := by
  rw [polyMul_comm, polyConst_mul]

private lemma polyMul_assoc (f g h : Poly3) : polyMul (polyMul f g) h = polyMul f (polyMul g h) := by
  funext i j k
  simp only [polyMul]
  -- Pull `* h (i-s) (j-t) (k-u)` inside and swap to `(s,a), (t,b), (u,c)`
  have hlhs :
      sumNat i (fun s => sumNat j (fun t => sumNat k (fun u =>
        sumNat s (fun a => sumNat t (fun b => sumNat u (fun c =>
          f a b c * g (s - a) (t - b) (u - c)))) * h (i - s) (j - t) (k - u)))) =
      sumNat i (fun s => sumNat s (fun a =>
        sumNat j (fun t => sumNat t (fun b =>
          sumNat k (fun u => sumNat u (fun c =>
            f a b c * (g (s - a) (t - b) (u - c) * h (i - s) (j - t) (k - u)))))))) := by
    apply sumNat_congr i; intro s _
    have h1 : ∀ t,
        sumNat k (fun u =>
          sumNat s (fun a => sumNat t (fun b => sumNat u (fun c =>
            f a b c * g (s - a) (t - b) (u - c)))) * h (i - s) (j - t) (k - u)) =
        sumNat s (fun a => sumNat t (fun b => sumNat k (fun u => sumNat u (fun c =>
          f a b c * (g (s - a) (t - b) (u - c) * h (i - s) (j - t) (k - u)))))) := by
      intro t
      have h2 : ∀ u,
          sumNat s (fun a => sumNat t (fun b => sumNat u (fun c =>
            f a b c * g (s - a) (t - b) (u - c)))) * h (i - s) (j - t) (k - u) =
          sumNat s (fun a => sumNat t (fun b => sumNat u (fun c =>
            f a b c * (g (s - a) (t - b) (u - c) * h (i - s) (j - t) (k - u))))) := by
        intro u
        simp_rw [← sumNat_mul_right, Rat.mul_assoc]
      simp_rw [h2]
      rw [sumNat_swap k s]
      apply sumNat_congr s; intro a _
      exact sumNat_swap k t _
    simp_rw [h1]
    exact sumNat_swap j s _
  have hrhs :
      sumNat i (fun a => sumNat j (fun b => sumNat k (fun c =>
        f a b c * sumNat (i - a) (fun a' => sumNat (j - b) (fun b' => sumNat (k - c) (fun c' =>
          g a' b' c' * h (i - a - a') (j - b - b') (k - c - c'))))))) =
      sumNat i (fun a => sumNat (i - a) (fun a' =>
        sumNat j (fun b => sumNat (j - b) (fun b' =>
          sumNat k (fun c => sumNat (k - c) (fun c' =>
            f a b c * (g a' b' c' * h (i - a - a') (j - b - b') (k - c - c')))))))) := by
    apply sumNat_congr i; intro a _
    have h1 : ∀ b,
        sumNat k (fun c =>
          f a b c * sumNat (i - a) (fun a' => sumNat (j - b) (fun b' => sumNat (k - c) (fun c' =>
            g a' b' c' * h (i - a - a') (j - b - b') (k - c - c'))))) =
        sumNat (i - a) (fun a' => sumNat (j - b) (fun b' => sumNat k (fun c => sumNat (k - c) (fun c' =>
          f a b c * (g a' b' c' * h (i - a - a') (j - b - b') (k - c - c')))))) := by
      intro b
      have h2 : ∀ c,
          f a b c * sumNat (i - a) (fun a' => sumNat (j - b) (fun b' => sumNat (k - c) (fun c' =>
            g a' b' c' * h (i - a - a') (j - b - b') (k - c - c')))) =
          sumNat (i - a) (fun a' => sumNat (j - b) (fun b' => sumNat (k - c) (fun c' =>
            f a b c * (g a' b' c' * h (i - a - a') (j - b - b') (k - c - c'))))) := by
        intro c
        simp_rw [← sumNat_mul_left]
      simp_rw [h2]
      rw [sumNat_swap k (i - a)]
      apply sumNat_congr (i - a); intro a' _
      exact sumNat_swap k (j - b) _
    simp_rw [h1]
    exact sumNat_swap j (i - a) _
  rw [hlhs, hrhs]
  rw [sumNat_tri i (fun a a' d =>
    sumNat j (fun b => sumNat (j - b) (fun b' =>
      sumNat k (fun c => sumNat (k - c) (fun c' =>
        f a b c * (g a' b' c' * h d (j - b - b') (k - c - c')))))))]
  apply sumNat_congr i; intro s _
  apply sumNat_congr s; intro a _
  rw [sumNat_tri j (fun b b' d =>
    sumNat k (fun c => sumNat (k - c) (fun c' =>
      f a b c * (g (s - a) b' c' * h (i - s) d (k - c - c')))))]
  apply sumNat_congr j; intro t _
  apply sumNat_congr t; intro b _
  exact (sumNat_tri k (fun c c' d =>
    f a b c * (g (s - a) (t - b) c' * h (i - s) (j - t) d))).symm

/-! ### `sumFinPoly` and `matMulPoly` laws -/

private lemma sumFinPoly_zero {n : Nat} : sumFinPoly (fun _ : Fin n => polyZero) = polyZero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFinPoly, ih, polyAdd_zero]

private lemma sumFinPoly_add {n : Nat} (F G : Fin n → Poly3) :
    sumFinPoly (fun i => polyAdd (F i) (G i)) = polyAdd (sumFinPoly F) (sumFinPoly G) := by
  induction n with
  | zero => simp [sumFinPoly, polyAdd_zero]
  | succ n ih =>
    simp only [sumFinPoly, ih]
    funext i j k
    simp only [polyAdd]
    rw [Rat.add_assoc, Rat.add_assoc]
    congr 1
    rw [← Rat.add_assoc, ← Rat.add_assoc]
    congr 1
    exact Rat.add_comm _ _

private lemma sumFinPoly_sub {n : Nat} (F G : Fin n → Poly3) :
    sumFinPoly (fun i => polySub (F i) (G i)) = polySub (sumFinPoly F) (sumFinPoly G) := by
  induction n with
  | zero => funext i j k; simp [sumFinPoly, polySub, polyZero]
  | succ n ih =>
    simp only [sumFinPoly, ih]
    funext i j k
    simp only [polyAdd, polySub, Rat.sub_eq_add_neg, Rat.neg_add]
    rw [Rat.add_assoc, Rat.add_assoc]
    congr 1
    rw [← Rat.add_assoc, ← Rat.add_assoc]
    congr 1
    exact Rat.add_comm _ _

private lemma sumFinPoly_mul_left {n : Nat} (p : Poly3) (F : Fin n → Poly3) :
    sumFinPoly (fun i => polyMul p (F i)) = polyMul p (sumFinPoly F) := by
  induction n with
  | zero => simp [sumFinPoly, polyMul_zero]
  | succ n ih => simp only [sumFinPoly, ih, polyMul_add]

private lemma sumFinPoly_mul_right {n : Nat} (F : Fin n → Poly3) (p : Poly3) :
    sumFinPoly (fun i => polyMul (F i) p) = polyMul (sumFinPoly F) p := by
  induction n with
  | zero => simp [sumFinPoly, polyZero_mul]
  | succ n ih => simp only [sumFinPoly, ih, polyAdd_mul]

private lemma sumFinPoly_smul {n : Nat} (c : Rat) (F : Fin n → Poly3) :
    sumFinPoly (fun i => polySmul c (F i)) = polySmul c (sumFinPoly F) := by
  induction n with
  | zero => funext i j k; simp [sumFinPoly, polySmul, polyZero]
  | succ n ih =>
    simp only [sumFinPoly, ih]
    funext i j k; simp [polyAdd, polySmul, Rat.mul_add]

private lemma sumFinPoly_swap {m n : Nat} (F : Fin m → Fin n → Poly3) :
    sumFinPoly (fun i => sumFinPoly (fun j => F i j)) =
    sumFinPoly (fun j => sumFinPoly (fun i => F i j)) := by
  induction m with
  | zero => simp [sumFinPoly, sumFinPoly_zero]
  | succ m ih =>
    simp only [sumFinPoly, ih, sumFinPoly_add]

private lemma sumFinPoly_eq_zero {n : Nat} {F : Fin n → Poly3} (h : ∀ i, F i = polyZero) :
    sumFinPoly F = polyZero := by
  have : F = fun _ => polyZero := funext h
  rw [this, sumFinPoly_zero]

private lemma sumFinPoly_single {n : Nat} (k : Fin n) (F : Fin n → Poly3)
    (h0 : ∀ i, i ≠ k → F i = polyZero) :
    sumFinPoly F = F k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [sumFinPoly]
    by_cases hkn : k.val = n
    · have hk : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hkn
      subst hk
      rw [sumFinPoly_eq_zero (fun i => h0 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)),
        polyZero_add]
    · have hk' : k.val < n := by omega
      have hlast : F ⟨n, Nat.lt_succ_self n⟩ = polyZero :=
        h0 ⟨n, Nat.lt_succ_self n⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      rw [hlast, polyAdd_zero]
      exact ih ⟨k.val, hk'⟩ (fun i => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i hi => h0 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (fun h => hi (Fin.ext (by simpa using congrArg Fin.val h))))

private lemma sumFinPoly_two_mul {d : Nat} (F : Fin (2 * d) → Poly3) :
    sumFinPoly F =
      polyAdd (sumFinPoly (fun i : Fin d => F ⟨i.val, by omega⟩))
              (sumFinPoly (fun i : Fin d => F ⟨d + i.val, by omega⟩)) := by
  have hsplit : ∀ {n : Nat} (m : Nat) (hn : n = d + m) (G : Fin n → Poly3),
      sumFinPoly G =
        polyAdd (sumFinPoly (fun i : Fin d => G ⟨i.val, by omega⟩))
                (sumFinPoly (fun i : Fin m => G ⟨d + i.val, by omega⟩)) := by
    intro n m hn
    subst hn
    induction m with
    | zero =>
      intro G
      simp only [sumFinPoly, polyAdd_zero]
      rfl
    | succ m ih =>
      intro G
      simp only [sumFinPoly]
      have h' := ih (fun i => G ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      exact (congrArg (polyAdd · (G ⟨d + m, by omega⟩)) h').trans (polyAdd_assoc _ _ _)
  exact hsplit d (by omega) F

private lemma matMulPoly_assoc {m k l n : Nat}
    (A : Mat m k Poly3) (B : Mat k l Poly3) (C : Mat l n Poly3) :
    matMulPoly (matMulPoly A B) C = matMulPoly A (matMulPoly B C) := by
  funext i j
  simp only [matMulPoly]
  simp_rw [← sumFinPoly_mul_right, ← sumFinPoly_mul_left, polyMul_assoc]
  exact sumFinPoly_swap _

/-! ### `polyEps` and `matEps` homomorphism laws -/

private lemma polyEps_zero : polyEps polyZero = 0 := rfl
private lemma polyEps_const (c : Rat) : polyEps (polyConst c) = c := rfl
private lemma polyEps_var (r : Fin 3) : polyEps (polyVar r) = 0 := by
  fin_cases r <;> rfl
private lemma polyEps_add (f g : Poly3) : polyEps (polyAdd f g) = polyEps f + polyEps g := rfl
private lemma polyEps_sub (f g : Poly3) : polyEps (polySub f g) = polyEps f - polyEps g := rfl
private lemma polyEps_smul (c : Rat) (f : Poly3) : polyEps (polySmul c f) = c * polyEps f := rfl
private lemma polyEps_mul (f g : Poly3) : polyEps (polyMul f g) = polyEps f * polyEps g := by
  simp [polyEps, polyMul, sumNat]

private lemma polyEps_sumFinPoly {n : Nat} (F : Fin n → Poly3) :
    polyEps (sumFinPoly F) = sumFinRat (fun i => polyEps (F i)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFinPoly, sumFinRat, polyEps_add, ih]

private lemma matEps_matMulPoly {m k n : Nat} (A : Mat m k Poly3) (B : Mat k n Poly3) :
    matEps (matMulPoly A B) = matMulRat (matEps A) (matEps B) := by
  funext i j
  simp only [matEps, matMulPoly, matMulRat, polyEps_sumFinPoly, polyEps_mul]

/-! ### `IsPoly` closure laws -/

private lemma isPoly_zero : IsPoly polyZero := ⟨0, fun _ _ _ _ => rfl⟩
private lemma isPoly_const (c : Rat) : IsPoly (polyConst c) :=
  ⟨0, fun i j k h => by simp [polyConst]; omega⟩
private lemma isPoly_var (r : Fin 3) : IsPoly (polyVar r) := by
  refine ⟨1, fun i j k h => ?_⟩
  fin_cases r <;> (simp [polyVar]; omega)

private lemma isPoly_add {f g : Poly3} (hf : IsPoly f) (hg : IsPoly g) : IsPoly (polyAdd f g) := by
  rcases hf with ⟨df, hdf⟩; rcases hg with ⟨dg, hdg⟩
  refine ⟨max df dg, fun i j k h => ?_⟩
  simp only [polyAdd, hdf i j k (by omega), hdg i j k (by omega), Rat.add_zero]

private lemma isPoly_sub {f g : Poly3} (hf : IsPoly f) (hg : IsPoly g) : IsPoly (polySub f g) := by
  rcases hf with ⟨df, hdf⟩; rcases hg with ⟨dg, hdg⟩
  refine ⟨max df dg, fun i j k h => ?_⟩
  simp only [polySub, hdf i j k (by omega), hdg i j k (by omega), Rat.sub_self]

private lemma isPoly_smul (c : Rat) {f : Poly3} (hf : IsPoly f) : IsPoly (polySmul c f) := by
  rcases hf with ⟨df, hdf⟩
  refine ⟨df, fun i j k h => ?_⟩
  simp only [polySmul, hdf i j k h, Rat.mul_zero]

private lemma isPoly_mul {f g : Poly3} (hf : IsPoly f) (hg : IsPoly g) : IsPoly (polyMul f g) := by
  rcases hf with ⟨df, hdf⟩; rcases hg with ⟨dg, hdg⟩
  refine ⟨df + dg, fun i j k h => ?_⟩
  simp only [polyMul]
  apply sumNat_eq_zero; intro a ha
  apply sumNat_eq_zero; intro b hb
  apply sumNat_eq_zero; intro c hc
  by_cases h1 : a + b + c > df
  · rw [hdf a b c h1, Rat.zero_mul]
  · rw [hdg (i - a) (j - b) (k - c) (by omega), Rat.mul_zero]

private lemma isPoly_sumFinPoly {n : Nat} {F : Fin n → Poly3} (hF : ∀ i, IsPoly (F i)) :
    IsPoly (sumFinPoly F) := by
  induction n with
  | zero => exact isPoly_zero
  | succ n ih =>
    exact isPoly_add (ih (fun i => hF ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (hF ⟨n, Nat.lt_succ_self n⟩)

private lemma matIsPoly_matMulPoly {m k n : Nat} {A : Mat m k Poly3} {B : Mat k n Poly3}
    (hA : MatIsPoly A) (hB : MatIsPoly B) : MatIsPoly (matMulPoly A B) :=
  fun i j => isPoly_sumFinPoly (fun t => isPoly_mul (hA i t) (hB t j))

/-! ### Section 2: Part 1 — Bimodule well-definedness & base change -/

private lemma bsStepPoly_comm (C : Fin 3 → Fin 3 → Rat) (s : Fin 3) {d : Nat}
    (M : Fin 3 → Mat d d Poly3)
    (hcomm : ∀ r₁ r₂ : Fin 3, matMulPoly (M r₁) (M r₂) = matMulPoly (M r₂) (M r₁))
    (r₁ r₂ : Fin 3) :
    matMulPoly (bsStepPoly C s M r₁) (bsStepPoly C s M r₂) =
    matMulPoly (bsStepPoly C s M r₂) (bsStepPoly C s M r₁) := by
  -- Define the 2x2 block entries: A r = M r - y_r * M s, B = M s ^ 2
  let y (r : Fin 3) : Rat := C s r / 2
  let A (r : Fin 3) : Mat d d Poly3 := fun a b => polySub (M r a b) (polySmul (y r) (M s a b))
  let B : Mat d d Poly3 := matMulPoly (M s) (M s)
  have hAA : matMulPoly (A r₁) (A r₂) = matMulPoly (A r₂) (A r₁) := by
    have hmul : ∀ u v : Fin 3,
        matMulPoly (A u) (A v) =
        fun a b =>
          polyAdd
            (polySub (matMulPoly (M u) (M v) a b) (polySmul (y v) (matMulPoly (M u) (M s) a b)))
            (polySub (polySmul (y u * y v) (B a b)) (polySmul (y u) (matMulPoly (M s) (M v) a b))) := by
      intro u v
      funext a b
      simp only [matMulPoly, A, B]
      simp_rw [polySub_mul, polyMul_sub, polySmul_mul, polyMul_smul,
        sumFinPoly_sub, sumFinPoly_smul]
      funext i j k
      simp only [polyAdd, polySub, polySmul]
      ring
    rw [hmul r₁ r₂, hmul r₂ r₁]
    funext a b
    rw [hcomm r₁ r₂, hcomm r₁ s, hcomm r₂ s]
    funext i j k
    simp only [polyAdd, polySub, polySmul]
    ring
  have hAB : ∀ r : Fin 3, matMulPoly (A r) B = matMulPoly B (A r) := by
    intro r
    have hMsA : matMulPoly (M s) (A r) = matMulPoly (A r) (M s) := by
      funext a b
      simp only [matMulPoly, A]
      simp_rw [polyMul_sub, polySub_mul, polyMul_smul, polySmul_mul,
        sumFinPoly_sub, sumFinPoly_smul]
      congr 1
      exact congrFun (congrFun (hcomm s r) a) b
    calc matMulPoly (A r) (matMulPoly (M s) (M s))
        = matMulPoly (matMulPoly (A r) (M s)) (M s) := (matMulPoly_assoc _ _ _).symm
      _ = matMulPoly (matMulPoly (M s) (A r)) (M s) := by rw [hMsA]
      _ = matMulPoly (M s) (matMulPoly (A r) (M s)) := matMulPoly_assoc _ _ _
      _ = matMulPoly (M s) (matMulPoly (M s) (A r)) := by rw [hMsA]
      _ = matMulPoly (matMulPoly (M s) (M s)) (A r) := (matMulPoly_assoc _ _ _).symm
  -- Now expand the 2x2 block product
  have hblock : ∀ u v : Fin 3, ∀ i j : Fin (2 * d),
      matMulPoly (bsStepPoly C s M u) (bsStepPoly C s M v) i j =
      if hi : i.val < d then
        if hj : j.val < d then
          polyAdd (matMulPoly (A u) (A v) ⟨i.val, hi⟩ ⟨j.val, hj⟩)
                  (polySmul (y u * y v) (B ⟨i.val, hi⟩ ⟨j.val, hj⟩))
        else
          polyAdd (polySmul (y v) (A u ⟨i.val, hi⟩ ⟨j.val - d, by omega⟩))
                  (polySmul (y u) (A v ⟨i.val, hi⟩ ⟨j.val - d, by omega⟩))
      else
        if hj : j.val < d then
          polyAdd (polySmul (y u) (matMulPoly B (A v) ⟨i.val - d, by omega⟩ ⟨j.val, hj⟩))
                  (polySmul (y v) (matMulPoly (A u) B ⟨i.val - d, by omega⟩ ⟨j.val, hj⟩))
        else
          polyAdd (polySmul (y u * y v) (B ⟨i.val - d, by omega⟩ ⟨j.val - d, by omega⟩))
                  (matMulPoly (A u) (A v) ⟨i.val - d, by omega⟩ ⟨j.val - d, by omega⟩) := by
    intro u v i j
    simp only [matMulPoly, sumFinPoly_two_mul]
    split_ifs with hi hj hj
    · -- Top-left
      congr 1
      · congr 1; funext t
        simp only [bsStepPoly, hi, hj, t.isLt, ↓reduceDIte, A, y]
      · have h2 : (fun t : Fin d =>
            polyMul (bsStepPoly C s M u i ⟨d + t.val, by omega⟩)
                    (bsStepPoly C s M v ⟨d + t.val, by omega⟩ j)) =
            (fun t : Fin d =>
              if i.val = t.val then polySmul (y u * y v) (B t ⟨j.val, hj⟩) else polyZero) := by
          funext t
          have hnot : ¬ (d + t.val < d) := by omega
          have hsub : d + t.val - d = t.val := by omega
          simp only [bsStepPoly, hi, hj, hnot, hsub, ↓reduceDIte]
          split_ifs with heq
          · rw [polyConst_mul]
            funext a b c; simp only [polySmul, B, y]; ring
          · exact polyZero_mul _
        rw [h2, sumFinPoly_single ⟨i.val, hi⟩]
        · simp
        · intro t ht; simp [show i.val ≠ t.val from fun h => ht (Fin.ext h.symm)]
    · -- Top-right
      congr 1
      · have h1 : (fun t : Fin d =>
            polyMul (bsStepPoly C s M u i ⟨t.val, by omega⟩)
                    (bsStepPoly C s M v ⟨t.val, by omega⟩ j)) =
            (fun t : Fin d =>
              if t.val = j.val - d then polySmul (y v) (A u ⟨i.val, hi⟩ t) else polyZero) := by
          funext t
          simp only [bsStepPoly, hi, hj, t.isLt, ↓reduceDIte, A, y]
          split_ifs with heq
          · exact polyMul_const _ _
          · exact polyMul_zero _
        rw [h1, sumFinPoly_single ⟨j.val - d, by omega⟩]
        · simp
        · intro t ht; simp [show t.val ≠ j.val - d from fun h => ht (Fin.ext h)]
      · have h2 : (fun t : Fin d =>
            polyMul (bsStepPoly C s M u i ⟨d + t.val, by omega⟩)
                    (bsStepPoly C s M v ⟨d + t.val, by omega⟩ j)) =
            (fun t : Fin d =>
              if i.val = t.val then polySmul (y u) (A v t ⟨j.val - d, by omega⟩) else polyZero) := by
          funext t
          have hnot : ¬ (d + t.val < d) := by omega
          have hsub : d + t.val - d = t.val := by omega
          simp only [bsStepPoly, hi, hj, hnot, hsub, ↓reduceDIte, A, y]
          split_ifs with heq
          · exact polyConst_mul _ _
          · exact polyZero_mul _
        rw [h2, sumFinPoly_single ⟨i.val, hi⟩]
        · simp
        · intro t ht; simp [show i.val ≠ t.val from fun h => ht (Fin.ext h.symm)]
    · -- Bottom-left
      congr 1
      · rw [← sumFinPoly_smul]
        congr 1; funext t
        simp only [bsStepPoly, hi, hj, t.isLt, ↓reduceDIte, A, B, y, polySmul_mul]
      · rw [← sumFinPoly_smul]
        congr 1; funext t
        have hnot : ¬ (d + t.val < d) := by omega
        have hsub : d + t.val - d = t.val := by omega
        simp only [bsStepPoly, hi, hj, hnot, hsub, ↓reduceDIte, A, B, y, polyMul_smul]
    · -- Bottom-right
      congr 1
      · have h1 : (fun t : Fin d =>
            polyMul (bsStepPoly C s M u i ⟨t.val, by omega⟩)
                    (bsStepPoly C s M v ⟨t.val, by omega⟩ j)) =
            (fun t : Fin d =>
              if t.val = j.val - d then polySmul (y u * y v) (B ⟨i.val - d, by omega⟩ t) else polyZero) := by
          funext t
          simp only [bsStepPoly, hi, hj, t.isLt, ↓reduceDIte]
          split_ifs with heq
          · rw [polyMul_const]
            funext a b c; simp only [polySmul, B, y, Rat.mul_comm (y v), Rat.mul_assoc]
          · exact polyMul_zero _
        rw [h1, sumFinPoly_single ⟨j.val - d, by omega⟩]
        · simp
        · intro t ht; simp [show t.val ≠ j.val - d from fun h => ht (Fin.ext h)]
      · congr 1; funext t
        have hnot : ¬ (d + t.val < d) := by omega
        have hsub : d + t.val - d = t.val := by omega
        simp only [bsStepPoly, hi, hj, hnot, hsub, ↓reduceDIte, A, y]
  funext i j
  rw [hblock r₁ r₂ i j, hblock r₂ r₁ i j]
  split_ifs with hi hj
  · rw [hAA, Rat.mul_comm (y r₁) (y r₂)]
  · exact polyAdd_comm _ _
  · rw [hAB r₁, hAB r₂]; exact polyAdd_comm _ _
  · rw [hAA, Rat.mul_comm (y r₁) (y r₂)]

private lemma part1 (C : Fin 3 → Fin 3 → Rat) (w : List (Fin 3)) :
    (∀ r₁ r₂ : Fin 3,
      matMulPoly (bsMat C w r₁) (bsMat C w r₂) =
      matMulPoly (bsMat C w r₂) (bsMat C w r₁)) ∧
    (∀ r : Fin 3, MatIsPoly (bsMat C w r)) ∧
    (∀ r : Fin 3, matEps (bsMat C w r) = bsBarMat C w r) := by
  induction w with
  | nil =>
    refine ⟨?_, ?_, ?_⟩
    · intro r₁ r₂; funext i j
      simp only [matMulPoly, bsMat, sumFinPoly, polyZero_add, polyMul_comm]
    · intro r i j; exact isPoly_var r
    · intro r; funext i j; exact polyEps_var r
  | cons s w ih =>
    rcases ih with ⟨hcomm, hpoly, heps⟩
    refine ⟨?_, ?_, ?_⟩
    · exact bsStepPoly_comm C s (bsMat C w) hcomm
    · intro r i j
      simp only [bsMat, bsStepPoly]
      split_ifs
      · exact isPoly_sub (hpoly r _ _) (isPoly_smul _ (hpoly s _ _))
      · exact isPoly_const _
      · exact isPoly_zero
      · exact isPoly_smul _ (matIsPoly_matMulPoly (hpoly s) (hpoly s) _ _)
      · exact isPoly_sub (hpoly r _ _) (isPoly_smul _ (hpoly s _ _))
    · intro r; funext i j
      simp only [matEps, bsMat, bsBarMat, bsStepPoly, bsStepRat]
      split_ifs
      · simp only [polyEps_sub, polyEps_smul]
        rw [← heps r, ← heps s]; rfl
      · exact polyEps_const _
      · exact polyEps_zero
      · simp only [polyEps_smul]
        congr 1
        have := congrFun (congrFun (matEps_matMulPoly (bsMat C w s) (bsMat C w s))
          ⟨i.val - bsDim w, by omega⟩) ⟨j.val, by omega⟩
        rw [heps s] at this
        exact this
      · simp only [polyEps_sub, polyEps_smul]
        rw [← heps r, ← heps s]; rfl

/-! ### Section 3: Part 2 — Functoriality & factorization -/

private lemma part2 (C : Fin 3 → Fin 3 → Rat) (w u : List (Fin 3))
    (F : Mat (bsDim w) (bsDim u) Poly3) (hF : IsBimHom C w u F) :
    IsModHom C w u (matEps F) ∧
    (∀ p : Poly3, polyEps p = 0 → ∀ i j, matEps (matSmulPoly p F) i j = 0) := by
  constructor
  · intro r
    have h := congrArg matEps (hF.2 r)
    rw [matEps_matMulPoly, matEps_matMulPoly, (part1 C u).2.2 r, (part1 C w).2.2 r] at h
    exact h
  · intro p hp i j
    simp only [matEps, matSmulPoly, polyEps_mul, hp, Rat.zero_mul]

/-! ### Section 4: Part 3 — Positive base cases -/

private lemma part3 (C : Fin 3 → Fin 3 → Rat) (hC : ∀ s : Fin 3, C s s = 2) :
    (∀ ψ : Mat (bsDim []) (bsDim []) Rat,
      IsModHom C [] [] ψ →
      ∃ F : Mat (bsDim []) (bsDim []) Poly3, IsBimHom C [] [] F ∧ matEps F = ψ) ∧
    (∀ s : Fin 3, ∀ ψ : Mat (bsDim [s]) (bsDim []) Rat,
      IsModHom C [s] [] ψ →
      ∃ F : Mat (bsDim [s]) (bsDim []) Poly3, IsBimHom C [s] [] F ∧ matEps F = ψ) ∧
    (∀ s : Fin 3, ∀ ψ : Mat (bsDim []) (bsDim [s]) Rat,
      IsModHom C [] [s] ψ →
      ∃ F : Mat (bsDim []) (bsDim [s]) Poly3, IsBimHom C [] [s] F ∧ matEps F = ψ) := by
  refine ⟨?_, ?_, ?_⟩
  · -- (R, R)
    intro ψ _
    refine ⟨fun _ _ => polyConst (ψ 0 0), ⟨fun _ _ => isPoly_const _, ?_⟩, ?_⟩
    · intro r; funext i j
      simp only [matMulPoly, sumFinPoly, polyZero_add, bsMat, polyConst_mul, polyMul_const]
    · funext i j
      fin_cases i; fin_cases j; rfl
  · -- (B_s, R)
    intro s ψ hψ
    have hψ10 : ψ 1 0 = 0 := by
      have h := congrFun (congrFun (hψ s) 0) 0
      simp [matMulRat, sumFinRat, bsBarMat, bsStepRat, bsDim, hC s] at h
      exact h.symm
    let F : Mat (bsDim [s]) (bsDim []) Poly3 := fun i _ =>
      if i.val = 0 then polyConst (ψ 0 0) else polySmul (ψ 0 0) (polyVar s)
    refine ⟨F, ⟨?_, ?_⟩, ?_⟩
    · intro i j; simp only [F]; split_ifs
      · exact isPoly_const _
      · exact isPoly_smul _ (isPoly_var s)
    · intro r; funext i j
      have hdim0 : bsDim [] = 1 := rfl
      have hj0 : j = 0 := Fin.ext (by omega)
      subst hj0
      fin_cases i
      · -- Row 0
        simp only [matMulPoly, sumFinPoly, polyZero_add, F, bsMat, bsStepPoly, bsDim]
        simp only [show (0 : Nat) < 1 by omega, show ¬ (1 < 1) by omega, ↓reduceDIte, ↓reduceIte,
          show (1 : Nat) ≠ 0 by omega]
        rw [polyMul_const, polyConst_mul, polyConst_mul]
        funext a b c
        simp only [polyAdd, polySub, polySmul]
        ring
      · -- Row 1
        simp only [matMulPoly, sumFinPoly, polyZero_add, F, bsMat, bsStepPoly, bsDim]
        simp only [show (0 : Nat) < 1 by omega, show ¬ (1 < 1) by omega, ↓reduceDIte, ↓reduceIte,
          show (1 : Nat) ≠ 0 by omega]
        rw [polySmul_mul, polySmul_mul, polyMul_const, polySub_mul, polyMul_smul,
          polySmul_mul, polyMul_smul, polyMul_comm (polyVar r) (polyVar s)]
        funext a b c
        simp only [polyAdd, polySub, polySmul]
        ring
    · funext i j
      fin_cases i <;> fin_cases j
      · exact polyEps_const _
      · simp [matEps, F, polyEps_smul, polyEps_var, hψ10]
  · -- (R, B_s)
    intro s ψ hψ
    have hψ00 : ψ 0 0 = 0 := by
      have h := congrFun (congrFun (hψ s) 0) 1
      simp [matMulRat, sumFinRat, bsBarMat, bsStepRat, bsDim, hC s] at h
      exact h
    let F : Mat (bsDim []) (bsDim [s]) Poly3 := fun _ j =>
      if j.val = 0 then polySmul (ψ 0 1) (polyVar s) else polyConst (ψ 0 1)
    refine ⟨F, ⟨?_, ?_⟩, ?_⟩
    · intro i j; simp only [F]; split_ifs
      · exact isPoly_smul _ (isPoly_var s)
      · exact isPoly_const _
    · intro r; funext i j
      have hdim0 : bsDim [] = 1 := rfl
      have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0
      fin_cases j
      · -- Col 0
        simp only [matMulPoly, sumFinPoly, polyZero_add, F, bsMat, bsStepPoly, bsDim]
        simp only [show (0 : Nat) < 1 by omega, show ¬ (1 < 1) by omega, ↓reduceDIte, ↓reduceIte,
          show (1 : Nat) ≠ 0 by omega]
        rw [polyMul_sub, polySmul_mul, polyMul_smul, polySmul_mul, polyConst_mul,
          polyMul_smul, polyMul_comm (polyVar s) (polyVar r)]
        funext a b c
        simp only [polyAdd, polySub, polySmul]
        ring
      · -- Col 1
        simp only [matMulPoly, sumFinPoly, polyZero_add, F, bsMat, bsStepPoly, bsDim]
        simp only [show (0 : Nat) < 1 by omega, show ¬ (1 < 1) by omega, ↓reduceDIte, ↓reduceIte,
          show (1 : Nat) ≠ 0 by omega]
        rw [polyMul_const, polyConst_mul, polyMul_const]
        funext a b c
        simp only [polyAdd, polySub, polySmul]
        ring
    · funext i j
      fin_cases i <;> fin_cases j
      · simp [matEps, F, polyEps_smul, polyEps_var, hψ00]
      · exact polyEps_const _

/-! ### Section 5: Part 4 — Reflection-faithful universal rank-3 realization -/

private lemma part4 :
    (∀ s : Fin 3, matMulRat (reflMat cartanUniv s) (reflMat cartanUniv s) = idMat3) ∧
    det3 cartanUniv = -32 ∧
    (∀ d : Fin 8, (d.val = 3 ∨ d.val = 5 ∨ d.val = 6 ∨ d.val = 7) →
      ∀ e : Fin 8, wordAct cartanUniv 2 1 0 d ≠ wordAct cartanUniv 0 1 2 e) := by
  refine ⟨?_, by decide +kernel, ?_⟩
  · intro s; funext i j
    revert s i j; decide +kernel
  · have hdec : ∀ d e : Fin 8,
        (d.val = 3 ∨ d.val = 5 ∨ d.val = 6 ∨ d.val = 7) →
        ∃ i j : Fin 3, wordAct cartanUniv 2 1 0 d i j ≠ wordAct cartanUniv 0 1 2 e i j := by
      decide +kernel
    intro d hd e heq
    rcases hdec d e hd with ⟨i, j, hne⟩
    exact hne (congrFun (congrFun heq i) j)

/-! ### Section 6: Part 5 — Failure of the Riche-Soergel isomorphism in general -/

/-- Homogeneous linear polynomial `a * x₀ + b * x₁ + c * x₂`. -/
private def linPoly (a b c : Rat) : Poly3 := fun i j k =>
  if i = 1 ∧ j = 0 ∧ k = 0 then a
  else if i = 0 ∧ j = 1 ∧ k = 0 then b
  else if i = 0 ∧ j = 0 ∧ k = 1 then c
  else 0

private lemma linPoly_eq_comb (a b c : Rat) :
    linPoly a b c = polyAdd (polyAdd (polySmul a (polyVar 0)) (polySmul b (polyVar 1)))
                            (polySmul c (polyVar 2)) := by
  funext i j k
  simp only [linPoly, polyAdd, polySmul, polyVar]
  split_ifs <;> first | omega | simp

/-- Action of a `3 × 3` matrix `A` on variables: `row r` gives `linPoly (A r 0) (A r 1) (A r 2)`. -/
private def matLin (A : Mat 3 3 Rat) (r : Fin 3) : Poly3 :=
  linPoly (A r 0) (A r 1) (A r 2)

private lemma matLin_id (r : Fin 3) : matLin idMat3 r = polyVar r := by
  fin_cases r <;> (funext i j k; simp only [matLin, linPoly, idMat3, polyVar]; split_ifs <;> simp_all)

private lemma matLin_refl (C : Fin 3 → Fin 3 → Rat) (s : Fin 3) (A : Mat 3 3 Rat) (r : Fin 3) :
    matLin (matMulRat (reflMat C s) A) r =
    polySub (matLin A r) (polySmul (C s r) (matLin A s)) := by
  have hrow : ∀ k : Fin 3, matMulRat (reflMat C s) A r k = A r k - C s r * A s k := by
    intro k
    simp only [matMulRat, sumFinRat, reflMat]
    fin_cases s <;> fin_cases r <;> (simp; ring)
  funext i j k
  simp only [matLin, linPoly, polySub, polySmul, hrow 0, hrow 1, hrow 2]
  split_ifs <;> simp

/-- A nonzero homogeneous linear polynomial is not a zero-divisor in `Poly3`. -/
private lemma linPoly_mul_eq_zero {a b c : Rat} (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) {q : Poly3}
    (h : polyMul (linPoly a b c) q = polyZero) : q = polyZero := by
  -- Helper: evaluate `(polyMul (linPoly a b c) q) i j k`
  have heval : ∀ i j k,
      polyMul (linPoly a b c) q i j k =
      (if 1 ≤ i then a * q (i - 1) j k else 0) +
      (if 1 ≤ j then b * q i (j - 1) k else 0) +
      (if 1 ≤ k then c * q i j (k - 1) else 0) := by
    intro i j k
    have h0 : ∀ n (g : Nat → Rat), sumNat n (fun x => if x = 0 then g x else 0) = g 0 := by
      intro n g; induction n with | zero => simp [sumNat] | succ n ih => simp [sumNat, ih]
    have h1 : ∀ n (g : Nat → Rat),
        sumNat n (fun x => if x = 1 then g x else 0) = if 1 ≤ n then g 1 else 0 := by
      intro n g
      induction n with
      | zero => simp [sumNat]
      | succ n ih =>
        simp only [sumNat, ih]
        by_cases hn : n = 0
        · subst hn; simp
        · have hge : 1 ≤ n := by omega
          have hge' : 1 ≤ n + 1 := by omega
          simp [hge, hge', hn]
    rw [linPoly_eq_comb, polyAdd_mul, polyAdd_mul, polySmul_mul, polySmul_mul, polySmul_mul]
    simp only [polyAdd, polySmul, polyMul, polyVar]
    congr 1
    · congr 1
      · -- x_0 * q
        have s1 : ∀ x,
            sumNat j (fun y => sumNat k (fun z =>
              (if x = 1 ∧ y = 0 ∧ z = 0 then 1 else 0) * q (i - x) (j - y) (k - z))) =
            if x = 1 then q (i - x) j k else 0 := by
          intro x
          by_cases hx : x = 1
          · subst hx; simp only [true_and, ↓reduceIte]
            have s2 : ∀ y,
                sumNat k (fun z => (if y = 0 ∧ z = 0 then 1 else 0) * q (i - 1) (j - y) (k - z)) =
                if y = 0 then q (i - 1) (j - y) k else 0 := by
              intro y
              by_cases hy : y = 0
              · subst hy; simp only [true_and, ↓reduceIte, Nat.sub_zero]
                have : (fun z => (if z = 0 then (1 : Rat) else 0) * q (i - 1) j (k - z)) =
                       (fun z => if z = 0 then q (i - 1) j (k - z) else 0) := by
                  funext z; split <;> simp
                rw [this, h0 k]; simp
              · simp only [hy, false_and, ↓reduceIte, Rat.zero_mul]; exact sumNat_zero_fn k
            simp_rw [s2]; rw [h0 j]; simp
          · simp only [hx, false_and, ↓reduceIte, Rat.zero_mul]
            apply sumNat_eq_zero; intro y _; exact sumNat_zero_fn k
        change a * sumNat i (fun x => sumNat j fun y => sumNat k fun z =>
            (if x = 1 ∧ y = 0 ∧ z = 0 then (1 : Rat) else 0) * q (i - x) (j - y) (k - z)) = _
        simp_rw [s1]; rw [h1 i]; split_ifs <;> simp
      · -- x_1 * q
        have s1 : ∀ x,
            sumNat j (fun y => sumNat k (fun z =>
              (if x = 0 ∧ y = 1 ∧ z = 0 then 1 else 0) * q (i - x) (j - y) (k - z))) =
            if x = 0 then (if 1 ≤ j then q (i - x) (j - 1) k else 0) else 0 := by
          intro x
          by_cases hx : x = 0
          · subst hx; simp only [true_and, ↓reduceIte]
            have s2 : ∀ y,
                sumNat k (fun z => (if y = 1 ∧ z = 0 then 1 else 0) * q (i - 0) (j - y) (k - z)) =
                if y = 1 then q (i - 0) (j - y) k else 0 := by
              intro y
              by_cases hy : y = 1
              · subst hy; simp only [true_and, ↓reduceIte]
                have : (fun z => (if z = 0 then (1 : Rat) else 0) * q (i - 0) (j - 1) (k - z)) =
                       (fun z => if z = 0 then q (i - 0) (j - 1) (k - z) else 0) := by
                  funext z; split <;> simp
                rw [this, h0 k]; simp
              · simp only [hy, false_and, ↓reduceIte, Rat.zero_mul]; exact sumNat_zero_fn k
            simp_rw [s2]; rw [h1 j]
          · simp only [hx, false_and, ↓reduceIte, Rat.zero_mul]
            apply sumNat_eq_zero; intro y _; exact sumNat_zero_fn k
        change b * sumNat i (fun x => sumNat j fun y => sumNat k fun z =>
            (if x = 0 ∧ y = 1 ∧ z = 0 then (1 : Rat) else 0) * q (i - x) (j - y) (k - z)) = _
        simp_rw [s1]; rw [h0 i]; simp only [Nat.sub_zero]; split_ifs <;> simp
    · -- x_2 * q
      have s1 : ∀ x,
          sumNat j (fun y => sumNat k (fun z =>
            (if x = 0 ∧ y = 0 ∧ z = 1 then 1 else 0) * q (i - x) (j - y) (k - z))) =
          if x = 0 then (if 1 ≤ k then q (i - x) j (k - 1) else 0) else 0 := by
        intro x
        by_cases hx : x = 0
        · subst hx; simp only [true_and, ↓reduceIte]
          have s2 : ∀ y,
              sumNat k (fun z => (if y = 0 ∧ z = 1 then 1 else 0) * q (i - 0) (j - y) (k - z)) =
              if y = 0 then (if 1 ≤ k then q (i - 0) (j - y) (k - 1) else 0) else 0 := by
            intro y
            by_cases hy : y = 0
            · subst hy; simp only [true_and, ↓reduceIte]
              have : (fun z => (if z = 1 then (1 : Rat) else 0) * q (i - 0) (j - 0) (k - z)) =
                     (fun z => if z = 1 then q (i - 0) (j - 0) (k - z) else 0) := by
                funext z; split <;> simp
              rw [this, h1 k]
            · simp only [hy, false_and, ↓reduceIte, Rat.zero_mul]; exact sumNat_zero_fn k
          simp_rw [s2]; rw [h0 j]; simp
        · simp only [hx, false_and, ↓reduceIte, Rat.zero_mul]
          apply sumNat_eq_zero; intro y _; exact sumNat_zero_fn k
      simp_rw [s1]; rw [h0 i]; simp only [Nat.sub_zero]; split_ifs <;> simp
  have hmul_cancel : ∀ x y : Rat, x ≠ 0 → x * y = 0 → y = 0 := by
    intro x y hx hxy
    have h1 := congrArg (x⁻¹ * ·) hxy
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel x hx, Rat.one_mul, Rat.mul_zero] at h1
    exact h1
  rcases hne with ha | hb | hc
  · -- Induct on `n = j + k`
    have hmain : ∀ n i j k, j + k = n → q i j k = 0 := by
      intro n
      induction n with
      | zero =>
        intro i j k hjk
        have hj : j = 0 := by omega
        have hk : k = 0 := by omega
        subst hj; subst hk
        have h0 := congrFun (congrFun (congrFun h (i + 1)) 0) 0
        rw [heval] at h0
        simp only [show 1 ≤ i + 1 by omega, show ¬ (1 ≤ 0) by omega, ↓reduceIte,
          Nat.add_sub_cancel, Rat.add_zero, polyZero] at h0
        exact hmul_cancel a _ ha h0
      | succ n ih =>
        intro i j k hjk
        have h0 := congrFun (congrFun (congrFun h (i + 1)) j) k
        rw [heval] at h0
        have h2 : (if 1 ≤ j then b * q (i + 1) (j - 1) k else 0) = 0 := by
          split_ifs with hj
          · rw [ih (i + 1) (j - 1) k (by omega), Rat.mul_zero]
          · rfl
        have h3 : (if 1 ≤ k then c * q (i + 1) j (k - 1) else 0) = 0 := by
          split_ifs with hk
          · rw [ih (i + 1) j (k - 1) (by omega), Rat.mul_zero]
          · rfl
        rw [h2, h3] at h0
        simp only [show 1 ≤ i + 1 by omega, ↓reduceIte, Nat.add_sub_cancel,
          Rat.add_zero, polyZero] at h0
        exact hmul_cancel a _ ha h0
    funext i j k; exact hmain (j + k) i j k rfl
  · -- Induct on `n = i + k`
    have hmain : ∀ n i j k, i + k = n → q i j k = 0 := by
      intro n
      induction n with
      | zero =>
        intro i j k hik
        have hi : i = 0 := by omega
        have hk : k = 0 := by omega
        subst hi; subst hk
        have h0 := congrFun (congrFun (congrFun h 0) (j + 1)) 0
        rw [heval] at h0
        simp only [show 1 ≤ j + 1 by omega, show ¬ (1 ≤ 0) by omega, ↓reduceIte,
          Nat.add_sub_cancel, Rat.zero_add, Rat.add_zero, polyZero] at h0
        exact hmul_cancel b _ hb h0
      | succ n ih =>
        intro i j k hik
        have h0 := congrFun (congrFun (congrFun h i) (j + 1)) k
        rw [heval] at h0
        have h1 : (if 1 ≤ i then a * q (i - 1) (j + 1) k else 0) = 0 := by
          split_ifs with hi
          · rw [ih (i - 1) (j + 1) k (by omega), Rat.mul_zero]
          · rfl
        have h3 : (if 1 ≤ k then c * q i (j + 1) (k - 1) else 0) = 0 := by
          split_ifs with hk
          · rw [ih i (j + 1) (k - 1) (by omega), Rat.mul_zero]
          · rfl
        rw [h1, h3] at h0
        simp only [show 1 ≤ j + 1 by omega, ↓reduceIte, Nat.add_sub_cancel,
          Rat.zero_add, Rat.add_zero, polyZero] at h0
        exact hmul_cancel b _ hb h0
    funext i j k; exact hmain (i + k) i j k rfl
  · -- Induct on `n = i + j`
    have hmain : ∀ n i j k, i + j = n → q i j k = 0 := by
      intro n
      induction n with
      | zero =>
        intro i j k hij
        have hi : i = 0 := by omega
        have hj : j = 0 := by omega
        subst hi; subst hj
        have h0 := congrFun (congrFun (congrFun h 0) 0) (k + 1)
        rw [heval] at h0
        simp only [show 1 ≤ k + 1 by omega, show ¬ (1 ≤ 0) by omega, ↓reduceIte,
          Nat.add_sub_cancel, Rat.zero_add, polyZero] at h0
        exact hmul_cancel c _ hc h0
      | succ n ih =>
        intro i j k hij
        have h0 := congrFun (congrFun (congrFun h i) j) (k + 1)
        rw [heval] at h0
        have h1 : (if 1 ≤ i then a * q (i - 1) j (k + 1) else 0) = 0 := by
          split_ifs with hi
          · rw [ih (i - 1) j (k + 1) (by omega), Rat.mul_zero]
          · rfl
        have h2 : (if 1 ≤ j then b * q i (j - 1) (k + 1) else 0) = 0 := by
          split_ifs with hj
          · rw [ih i (j - 1) (k + 1) (by omega), Rat.mul_zero]
          · rfl
        rw [h1, h2] at h0
        simp only [show 1 ≤ k + 1 by omega, ↓reduceIte, Nat.add_sub_cancel,
          Rat.zero_add, polyZero] at h0
        exact hmul_cancel c _ hc h0
    funext i j k; exact hmain (i + j) i j k rfl

/-- Matrix-vector multiplication over `Poly3`. -/
private def matVecPoly {m n : Nat} (A : Mat m n Poly3) (v : Fin n → Poly3) : Fin m → Poly3 :=
  fun i => sumFinPoly (fun j => polyMul (A i j) (v j))

private lemma matVecPoly_matMulPoly {m k n : Nat} (A : Mat m k Poly3) (B : Mat k n Poly3)
    (v : Fin n → Poly3) :
    matVecPoly (matMulPoly A B) v = matVecPoly A (matVecPoly B v) := by
  funext i
  simp only [matVecPoly, matMulPoly]
  simp_rw [← sumFinPoly_mul_right, ← sumFinPoly_mul_left, polyMul_assoc]
  exact sumFinPoly_swap _

private lemma matVecPoly_scale {m n : Nat} (A : Mat m n Poly3) (p : Poly3) (v : Fin n → Poly3) :
    matVecPoly A (fun j => polyMul p (v j)) = fun i => polyMul p (matVecPoly A v i) := by
  funext i
  simp only [matVecPoly, ← sumFinPoly_mul_left]
  congr 1; funext j
  rw [← polyMul_assoc, polyMul_comm (A i j) p, polyMul_assoc]

/-- Right eigenvector of `bsMat C u` for a given bit-list `bs` (same length as `u`),
    with eigenvalue `matLin (subwordMat C u bs) r`. -/
private def subwordMat (C : Fin 3 → Fin 3 → Rat) : (u : List (Fin 3)) → List Bool → Mat 3 3 Rat
  | [], _ => idMat3
  | s :: u, b :: bs =>
    let A := subwordMat C u bs
    if b then matMulRat (reflMat C s) A else A
  | _ :: u, [] => subwordMat C u []

private def eigVec (C : Fin 3 → Fin 3 → Rat) :
    (u : List (Fin 3)) → List Bool → Fin (bsDim u) → Poly3
  | [], _, _ => polyConst 1
  | s :: u, b :: bs, i =>
    let v := eigVec C u bs
    let α := matLin (subwordMat C u bs) s
    have hdim : bsDim (s :: u) = 2 * bsDim u := rfl
    if hi : i.val < bsDim u then
      v ⟨i.val, hi⟩
    else
      if b then polyMul (polySmul (-1) α) (v ⟨i.val - bsDim u, by omega⟩)
      else polyMul α (v ⟨i.val - bsDim u, by omega⟩)
  | _ :: u, [], i =>
    if hi : i.val < bsDim u then eigVec C u [] ⟨i.val, hi⟩ else polyZero

private lemma bsMat_eigVec (C : Fin 3 → Fin 3 → Rat) (u : List (Fin 3)) (bs : List Bool)
    (hlen : bs.length = u.length) (r : Fin 3) :
    matVecPoly (bsMat C u r) (eigVec C u bs) =
    fun i => polyMul (matLin (subwordMat C u bs) r) (eigVec C u bs i) := by
  induction u generalizing bs r with
  | nil =>
    funext i
    simp only [matVecPoly, bsMat, eigVec, subwordMat, sumFinPoly, polyZero_add, matLin_id]
  | cons s u ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have hdim : bsDim (s :: u) = 2 * bsDim u := rfl
      have hlen' : bs.length = u.length := by simpa using hlen
      let v := eigVec C u bs
      let A := subwordMat C u bs
      let α (t : Fin 3) : Poly3 := matLin A t
      have hv : ∀ t, matVecPoly (bsMat C u t) v = fun j => polyMul (α t) (v j) :=
        fun t => ih bs hlen' t
      have hv2 : matVecPoly (matMulPoly (bsMat C u s) (bsMat C u s)) v =
          fun j => polyMul (polyMul (α s) (α s)) (v j) := by
        rw [matVecPoly_matMulPoly, hv s, matVecPoly_scale, hv s]
        funext j; exact (polyMul_assoc _ _ _).symm
      funext i
      simp only [matVecPoly, bsMat, sumFinPoly_two_mul]
      by_cases hi : i.val < bsDim u
      · -- Top half
        have h1 : sumFinPoly (fun t : Fin (bsDim u) =>
            polyMul (bsStepPoly C s (bsMat C u) r i ⟨t.val, by omega⟩)
                    (eigVec C (s :: u) (b :: bs) ⟨t.val, by omega⟩)) =
            polySub (polyMul (α r) (v ⟨i.val, hi⟩))
                    (polySmul (C s r / 2) (polyMul (α s) (v ⟨i.val, hi⟩))) := by
          have eq1 : (fun t : Fin (bsDim u) =>
              polyMul (bsStepPoly C s (bsMat C u) r i ⟨t.val, by omega⟩)
                      (eigVec C (s :: u) (b :: bs) ⟨t.val, by omega⟩)) =
              (fun t : Fin (bsDim u) =>
                polySub (polyMul (bsMat C u r ⟨i.val, hi⟩ t) (v t))
                        (polySmul (C s r / 2) (polyMul (bsMat C u s ⟨i.val, hi⟩ t) (v t)))) := by
            funext t
            simp only [bsStepPoly, eigVec, hi, t.isLt, ↓reduceDIte, polySub_mul, polySmul_mul]
            rfl
          rw [eq1, sumFinPoly_sub, sumFinPoly_smul]
          exact congrArg2 polySub (congrFun (hv r) ⟨i.val, hi⟩)
            (congrArg (polySmul (C s r / 2)) (congrFun (hv s) ⟨i.val, hi⟩))
        have h2 : sumFinPoly (fun t : Fin (bsDim u) =>
            polyMul (bsStepPoly C s (bsMat C u) r i ⟨bsDim u + t.val, by omega⟩)
                    (eigVec C (s :: u) (b :: bs) ⟨bsDim u + t.val, by omega⟩)) =
            polySmul (C s r / 2)
              (if b then polyMul (polySmul (-1) (α s)) (v ⟨i.val, hi⟩)
               else polyMul (α s) (v ⟨i.val, hi⟩)) := by
          have eq2 : (fun t : Fin (bsDim u) =>
              polyMul (bsStepPoly C s (bsMat C u) r i ⟨bsDim u + t.val, by omega⟩)
                      (eigVec C (s :: u) (b :: bs) ⟨bsDim u + t.val, by omega⟩)) =
              (fun t : Fin (bsDim u) =>
                if i.val = t.val then
                  polySmul (C s r / 2)
                    (if b then polyMul (polySmul (-1) (α s)) (v t) else polyMul (α s) (v t))
                else polyZero) := by
            funext t
            have hnot : ¬ (bsDim u + t.val < bsDim u) := by omega
            have hsub : bsDim u + t.val - bsDim u = t.val := by omega
            simp only [bsStepPoly, eigVec, hi, hnot, hsub, ↓reduceDIte]
            split_ifs
            · exact polyConst_mul _ _
            · exact polyConst_mul _ _
            · exact polyZero_mul _
            · exact polyZero_mul _
          rw [eq2, sumFinPoly_single ⟨i.val, hi⟩]
          · simp
          · intro t ht; simp [show i.val ≠ t.val from fun h => ht (Fin.ext h.symm)]
        rw [h1, h2]
        simp only [eigVec, subwordMat, hi, ↓reduceDIte]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          funext a b1 c1
          simp only [polyAdd, polySub, polySmul, α, A, v]
          ring
        · simp only [↓reduceIte, matLin_refl, polySub_mul, polySmul_mul]
          funext a b1 c1
          simp only [polyAdd, polySub, polySmul, α, A, v]
          ring
      · -- Bottom half
        have h1 : sumFinPoly (fun t : Fin (bsDim u) =>
            polyMul (bsStepPoly C s (bsMat C u) r i ⟨t.val, by omega⟩)
                    (eigVec C (s :: u) (b :: bs) ⟨t.val, by omega⟩)) =
            polySmul (C s r / 2) (polyMul (polyMul (α s) (α s)) (v ⟨i.val - bsDim u, by omega⟩)) := by
          have eq1 : (fun t : Fin (bsDim u) =>
              polyMul (bsStepPoly C s (bsMat C u) r i ⟨t.val, by omega⟩)
                      (eigVec C (s :: u) (b :: bs) ⟨t.val, by omega⟩)) =
              (fun t : Fin (bsDim u) =>
                polySmul (C s r / 2) (polyMul (matMulPoly (bsMat C u s) (bsMat C u s) ⟨i.val - bsDim u, by omega⟩ t) (v t))) := by
            funext t
            simp only [bsStepPoly, eigVec, hi, t.isLt, ↓reduceDIte, polySmul_mul]
            rfl
          rw [eq1, sumFinPoly_smul]
          exact congrArg (polySmul (C s r / 2)) (congrFun hv2 ⟨i.val - bsDim u, by omega⟩)
        have h2 : sumFinPoly (fun t : Fin (bsDim u) =>
            polyMul (bsStepPoly C s (bsMat C u) r i ⟨bsDim u + t.val, by omega⟩)
                    (eigVec C (s :: u) (b :: bs) ⟨bsDim u + t.val, by omega⟩)) =
            let p := if b then polySmul (-1) (α s) else α s
            polySub (polyMul p (polyMul (α r) (v ⟨i.val - bsDim u, by omega⟩)))
                    (polySmul (C s r / 2) (polyMul p (polyMul (α s) (v ⟨i.val - bsDim u, by omega⟩)))) := by
          let p := if b then polySmul (-1) (α s) else α s
          have eq2 : (fun t : Fin (bsDim u) =>
              polyMul (bsStepPoly C s (bsMat C u) r i ⟨bsDim u + t.val, by omega⟩)
                      (eigVec C (s :: u) (b :: bs) ⟨bsDim u + t.val, by omega⟩)) =
              (fun t : Fin (bsDim u) =>
                polySub (polyMul (bsMat C u r ⟨i.val - bsDim u, by omega⟩ t) (polyMul p (v t)))
                        (polySmul (C s r / 2) (polyMul (bsMat C u s ⟨i.val - bsDim u, by omega⟩ t) (polyMul p (v t))))) := by
            funext t
            have hnot : ¬ (bsDim u + t.val < bsDim u) := by omega
            have hsub : bsDim u + t.val - bsDim u = t.val := by omega
            simp only [bsStepPoly, eigVec, hi, hnot, hsub, ↓reduceDIte, polySub_mul, polySmul_mul, p]
            split_ifs
            · rw [polySmul_mul]
            · rfl
          rw [eq2, sumFinPoly_sub, sumFinPoly_smul]
          have hr' := congrFun (matVecPoly_scale (bsMat C u r) p v) ⟨i.val - bsDim u, by dsimp [bsDim] at i; omega⟩
          have hs' := congrFun (matVecPoly_scale (bsMat C u s) p v) ⟨i.val - bsDim u, by dsimp [bsDim] at i; omega⟩
          rw [hv r] at hr'; rw [hv s] at hs'
          exact congrArg2 polySub hr' (congrArg (polySmul (C s r / 2)) hs')
        rw [h1, h2]
        simp only [eigVec, subwordMat, hi, ↓reduceDIte]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [← polyMul_assoc (α s) (α r), polyMul_comm (α s) (α r), polyMul_assoc (α r) (α s),
            ← polyMul_assoc (α s) (α s)]
          funext a b1 c1
          simp only [polyAdd, polySub, polySmul, Rat.sub_eq_add_neg, Rat.add_comm (C s r / 2 * _),
            Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
          rfl
        · simp only [↓reduceIte, matLin_refl, polySub_mul, polySmul_mul, polyMul_smul]
          rw [← polyMul_assoc (α s) (α r), polyMul_comm (α s) (α r), polyMul_assoc (α r) (α s),
            ← polyMul_assoc (α s) (α s)]
          funext a b1 c1
          simp only [polyAdd, polySub, polySmul, α, A, v]
          ring

/-- Basic `matMulRat` associativity and identity laws for `3 × 3` matrices. -/
private lemma matMulRat_assoc3 (A B C : Mat 3 3 Rat) :
    matMulRat (matMulRat A B) C = matMulRat A (matMulRat B C) := by
  funext i j
  simp only [matMulRat, sumFinRat]
  ring

private lemma matMulRat_id_left3 (A : Mat 3 3 Rat) : matMulRat idMat3 A = A := by
  funext i j; fin_cases i <;> simp [matMulRat, sumFinRat, idMat3]

private lemma matMulRat_id_right3 (A : Mat 3 3 Rat) : matMulRat A idMat3 = A := by
  funext i j; fin_cases j <;> simp [matMulRat, sumFinRat, idMat3]

/-- Annihilation of eigenvectors of `bsMat C w` whose eigenvalue `A` is not in the support of `w`. -/
private lemma bsMat_eigVec_zero (C : Fin 3 → Fin 3 → Rat) (hC : ∀ s, C s s = 2)
    (w : List (Fin 3)) :
    ∀ (A : Mat 3 3 Rat),
      (∀ bs : List Bool, bs.length = w.length → A ≠ subwordMat C w bs) →
      (∃ B : Mat 3 3 Rat, matMulRat A B = idMat3) →
      ∀ (y : Fin (bsDim w) → Poly3),
        (∀ r : Fin 3, matVecPoly (bsMat C w r) y = fun i => polyMul (matLin A r) (y i)) →
        ∀ i, y i = polyZero := by
  induction w with
  | nil =>
    intro A hA _ y hy i
    have hne : A ≠ idMat3 := hA [] rfl
    have hex : ∃ r k : Fin 3, A r k ≠ idMat3 r k := by
      by_contra hall
      apply hne; funext r k
      by_contra h; exact hall ⟨r, k, h⟩
    rcases hex with ⟨r, k, hrk⟩
    have h0 := congrFun (hy r) 0
    simp only [matVecPoly, bsMat, sumFinPoly, polyZero_add] at h0
    have hdiff : polyMul (polySub (matLin A r) (polyVar r)) (y 0) = polyZero := by
      rw [polySub_mul, ← h0]; exact polySub_self _
    have hlin : polySub (matLin A r) (polyVar r) =
        linPoly (A r 0 - idMat3 r 0) (A r 1 - idMat3 r 1) (A r 2 - idMat3 r 2) := by
      rw [← matLin_id r]
      funext a b c; simp only [matLin, linPoly, polySub]; split_ifs <;> simp
    rw [hlin] at hdiff
    have hnz : (A r 0 - idMat3 r 0 ≠ 0) ∨ (A r 1 - idMat3 r 1 ≠ 0) ∨ (A r 2 - idMat3 r 2 ≠ 0) := by
      have hsub_ne : A r k - idMat3 r k ≠ 0 := by
        intro hsub; apply hrk
        have := congrArg (· + idMat3 r k) hsub
        simpa [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel] using this
      fin_cases k
      · exact Or.inl hsub_ne
      · exact Or.inr (Or.inl hsub_ne)
      · exact Or.inr (Or.inr hsub_ne)
    have hy0 := linPoly_mul_eq_zero hnz hdiff
    have hdim0 : bsDim [] = 1 := rfl
    have hi0 : i = 0 := Fin.ext (by omega)
    subst hi0; exact hy0
  | cons s w ih =>
    intro A hA hAnonzero y hy
    have hdim : bsDim (s :: w) = 2 * bsDim w := rfl
    let y0 : Fin (bsDim w) → Poly3 := fun i => y ⟨i.val, by omega⟩
    let y1 : Fin (bsDim w) → Poly3 := fun i => y ⟨bsDim w + i.val, by omega⟩
    let lam (r : Fin 3) : Poly3 := matLin A r
    -- Extract the two block equations from `hy r`
    have htop : ∀ r i,
        polyAdd
          (polySub (matVecPoly (bsMat C w r) y0 i) (polySmul (C s r / 2) (matVecPoly (bsMat C w s) y0 i)))
          (polySmul (C s r / 2) (y1 i)) =
        polyMul (lam r) (y0 i) := by
      intro r i
      have h := congrFun (hy r) ⟨i.val, by omega⟩
      simp only [matVecPoly, bsMat, sumFinPoly_two_mul] at h
      have h1 : sumFinPoly (fun t : Fin (bsDim w) =>
          polyMul (bsStepPoly C s (bsMat C w) r ⟨i.val, by omega⟩ ⟨t.val, by omega⟩) (y ⟨t.val, by omega⟩)) =
          polySub (matVecPoly (bsMat C w r) y0 i) (polySmul (C s r / 2) (matVecPoly (bsMat C w s) y0 i)) := by
        simp only [matVecPoly, ← sumFinPoly_smul, ← sumFinPoly_sub]
        congr 1; funext t
        simp only [bsStepPoly, i.isLt, t.isLt, ↓reduceDIte, polySub_mul, polySmul_mul, y0]
      have h2 : sumFinPoly (fun t : Fin (bsDim w) =>
          polyMul (bsStepPoly C s (bsMat C w) r ⟨i.val, by omega⟩ ⟨bsDim w + t.val, by omega⟩)
                  (y ⟨bsDim w + t.val, by omega⟩)) =
          polySmul (C s r / 2) (y1 i) := by
        have eq2 : (fun t : Fin (bsDim w) =>
            polyMul (bsStepPoly C s (bsMat C w) r ⟨i.val, by omega⟩ ⟨bsDim w + t.val, by omega⟩)
                    (y ⟨bsDim w + t.val, by omega⟩)) =
            (fun t : Fin (bsDim w) => if i.val = t.val then polySmul (C s r / 2) (y1 t) else polyZero) := by
          funext t
          have hnot : ¬ (bsDim w + t.val < bsDim w) := by omega
          have hsub : bsDim w + t.val - bsDim w = t.val := by omega
          simp only [bsStepPoly, i.isLt, hnot, hsub, ↓reduceDIte, y1]
          split_ifs
          · exact polyConst_mul _ _
          · exact polyZero_mul _
        rw [eq2, sumFinPoly_single i]
        · simp
        · intro t ht; simp [show i.val ≠ t.val from fun h => ht (Fin.ext h.symm)]
      rw [h1, h2] at h
      exact h
    have hbot : ∀ r i,
        polyAdd
          (polySmul (C s r / 2) (matVecPoly (matMulPoly (bsMat C w s) (bsMat C w s)) y0 i))
          (polySub (matVecPoly (bsMat C w r) y1 i) (polySmul (C s r / 2) (matVecPoly (bsMat C w s) y1 i))) =
        polyMul (lam r) (y1 i) := by
      intro r i
      have h := congrFun (hy r) ⟨bsDim w + i.val, by omega⟩
      simp only [matVecPoly, bsMat, sumFinPoly_two_mul] at h
      have hnot : ¬ (bsDim w + i.val < bsDim w) := by omega
      have hsub : bsDim w + i.val - bsDim w = i.val := by omega
      have h1 : sumFinPoly (fun t : Fin (bsDim w) =>
          polyMul (bsStepPoly C s (bsMat C w) r ⟨bsDim w + i.val, by omega⟩ ⟨t.val, by omega⟩)
                  (y ⟨t.val, by omega⟩)) =
          polySmul (C s r / 2) (matVecPoly (matMulPoly (bsMat C w s) (bsMat C w s)) y0 i) := by
        simp only [matVecPoly, ← sumFinPoly_smul]
        congr 1; funext t
        simp only [bsStepPoly, hnot, hsub, t.isLt, ↓reduceDIte, polySmul_mul, y0]
      have h2 : sumFinPoly (fun t : Fin (bsDim w) =>
          polyMul (bsStepPoly C s (bsMat C w) r ⟨bsDim w + i.val, by omega⟩ ⟨bsDim w + t.val, by omega⟩)
                  (y ⟨bsDim w + t.val, by omega⟩)) =
          polySub (matVecPoly (bsMat C w r) y1 i) (polySmul (C s r / 2) (matVecPoly (bsMat C w s) y1 i)) := by
        simp only [matVecPoly, ← sumFinPoly_smul, ← sumFinPoly_sub]
        congr 1; funext t
        have hnot' : ¬ (bsDim w + t.val < bsDim w) := by omega
        have hsub' : bsDim w + t.val - bsDim w = t.val := by omega
        simp only [bsStepPoly, hnot, hsub, hnot', hsub', ↓reduceDIte, polySub_mul, polySmul_mul, y1]
      rw [h1, h2] at h
      exact h
    -- At r = s, C s s / 2 = 1, so y1 = lam s * y0 and Ms^2 y0 = lam s * y1 = (lam s)^2 y0
    have hdiv : C s s / 2 = 1 := by rw [hC s]; decide +kernel
    have hy1_eq : y1 = fun i => polyMul (lam s) (y0 i) := by
      funext i
      have h := htop s i
      rw [hdiv] at h
      have h1 : polySmul 1 (matVecPoly (bsMat C w s) y0 i) = matVecPoly (bsMat C w s) y0 i := by
        funext a b c; exact Rat.one_mul _
      have h2 : polySmul 1 (y1 i) = y1 i := by
        funext a b c; exact Rat.one_mul _
      rw [h1, h2, polySub_self, polyZero_add] at h
      exact h
    have hMs2 : matVecPoly (matMulPoly (bsMat C w s) (bsMat C w s)) y0 =
        fun i => polyMul (lam s) (polyMul (lam s) (y0 i)) := by
      funext i
      have h := hbot s i
      rw [hdiv] at h
      have h1 : polySmul 1 (matVecPoly (matMulPoly (bsMat C w s) (bsMat C w s)) y0 i) =
          matVecPoly (matMulPoly (bsMat C w s) (bsMat C w s)) y0 i := by
        funext a b c; exact Rat.one_mul _
      have h2 : polySmul 1 (matVecPoly (bsMat C w s) y1 i) = matVecPoly (bsMat C w s) y1 i := by
        funext a b c; exact Rat.one_mul _
      rw [h1, h2, polySub_self, polyAdd_zero, hy1_eq] at h
      exact h
    -- Define zPlus = Ms y0 + lam s * y0 and zMinus = Ms y0 - lam s * y0
    let zPlus : Fin (bsDim w) → Poly3 := fun i => polyAdd (matVecPoly (bsMat C w s) y0 i) (polyMul (lam s) (y0 i))
    let zMinus : Fin (bsDim w) → Poly3 := fun i => polySub (matVecPoly (bsMat C w s) y0 i) (polyMul (lam s) (y0 i))
    have hMr_y0 : ∀ r i,
        matVecPoly (bsMat C w r) y0 i =
        polyAdd (polyMul (lam r) (y0 i)) (polySmul (C s r / 2) (zMinus i)) := by
      intro r i
      have h := htop r i
      rw [hy1_eq] at h
      funext a b c
      have h' := congrFun (congrFun (congrFun h a) b) c
      simp only [polyAdd, polySub, polySmul, zMinus] at h' ⊢
      linarith
    have hMs_zPlus : matVecPoly (bsMat C w s) zPlus = fun i => polyMul (lam s) (zPlus i) := by
      funext i
      have h0 : matVecPoly (bsMat C w s) zPlus i =
          polyAdd (matVecPoly (bsMat C w s) (matVecPoly (bsMat C w s) y0) i)
                  (matVecPoly (bsMat C w s) (fun j => polyMul (lam s) (y0 j)) i) := by
        simp only [matVecPoly, zPlus, polyMul_add, sumFinPoly_add]
      have h1 : matVecPoly (bsMat C w s) (matVecPoly (bsMat C w s) y0) i =
          polyMul (lam s) (polyMul (lam s) (y0 i)) := by
        have := congrFun (matVecPoly_matMulPoly (bsMat C w s) (bsMat C w s) y0) i
        rw [hMs2] at this; exact this.symm
      have h2 : matVecPoly (bsMat C w s) (fun j => polyMul (lam s) (y0 j)) i =
          polyMul (lam s) (matVecPoly (bsMat C w s) y0 i) :=
        congrFun (matVecPoly_scale (bsMat C w s) (lam s) y0) i
      rw [h0, h1, h2, polyAdd_comm]
      exact (polyMul_add (lam s) (matVecPoly (bsMat C w s) y0 i) (polyMul (lam s) (y0 i))).symm
    have hMs_zMinus : matVecPoly (bsMat C w s) zMinus = fun i => polyMul (polySmul (-1) (lam s)) (zMinus i) := by
      funext i
      have h1 : matVecPoly (bsMat C w s) (matVecPoly (bsMat C w s) y0) i =
          polyMul (lam s) (polyMul (lam s) (y0 i)) := by
        have := congrFun (matVecPoly_matMulPoly (bsMat C w s) (bsMat C w s) y0) i
        rw [hMs2] at this; exact this.symm
      have h2 : matVecPoly (bsMat C w s) (fun j => polyMul (lam s) (y0 j)) i =
          polyMul (lam s) (matVecPoly (bsMat C w s) y0 i) :=
        congrFun (matVecPoly_scale (bsMat C w s) (lam s) y0) i
      have h0 : matVecPoly (bsMat C w s) zMinus i =
          polySub (matVecPoly (bsMat C w s) (matVecPoly (bsMat C w s) y0) i)
                  (matVecPoly (bsMat C w s) (fun j => polyMul (lam s) (y0 j)) i) := by
        simp only [matVecPoly, zMinus, polyMul_sub, sumFinPoly_sub]
      rw [h0, h1, h2, polySmul_mul]
      change polySub (polyMul (lam s) (polyMul (lam s) (y0 i))) (polyMul (lam s) (matVecPoly (bsMat C w s) y0 i)) =
        polySmul (-1) (polyMul (lam s) (polySub (matVecPoly (bsMat C w s) y0 i) (polyMul (lam s) (y0 i))))
      rw [polyMul_sub]
      funext a b c
      simp only [polySub, polySmul]
      ring
    -- Show zPlus is an eigenvector with eigenvalue A, and zMinus with eigenvalue reflMat C s * A
    have hzPlus_eig : ∀ r, matVecPoly (bsMat C w r) zPlus = fun i => polyMul (matLin A r) (zPlus i) := by
      intro r
      funext i
      -- Mr (Ms y0 + lam s y0) = Ms (Mr y0) + lam s (Mr y0)
      have hcomm := (part1 C w).1 r s
      have h1 : matVecPoly (bsMat C w r) zPlus i =
          polyAdd (matVecPoly (bsMat C w s) (matVecPoly (bsMat C w r) y0) i)
                  (polyMul (lam s) (matVecPoly (bsMat C w r) y0 i)) := by
        simp only [matVecPoly, zPlus, polyMul_add, sumFinPoly_add]
        congr 1
        · calc matVecPoly (bsMat C w r) (matVecPoly (bsMat C w s) y0) i
              = matVecPoly (matMulPoly (bsMat C w r) (bsMat C w s)) y0 i :=
                (congrFun (matVecPoly_matMulPoly (bsMat C w r) (bsMat C w s) y0) i).symm
            _ = matVecPoly (matMulPoly (bsMat C w s) (bsMat C w r)) y0 i := by rw [hcomm]
            _ = matVecPoly (bsMat C w s) (matVecPoly (bsMat C w r) y0) i :=
                congrFun (matVecPoly_matMulPoly (bsMat C w s) (bsMat C w r) y0) i
        · exact congrFun (matVecPoly_scale (bsMat C w r) (lam s) y0) i
      rw [h1]
      have h2 : matVecPoly (bsMat C w r) y0 = fun j =>
          polyAdd (polyMul (lam r) (y0 j)) (polySmul (C s r / 2) (zMinus j)) := funext (hMr_y0 r)
      rw [h2]
      simp only [matVecPoly, polyMul_add, sumFinPoly_add, polyMul_smul, sumFinPoly_smul]
      have ha : sumFinPoly (fun j => polyMul (bsMat C w s i j) (polyMul (lam r) (y0 j))) =
          polyMul (lam r) (matVecPoly (bsMat C w s) y0 i) :=
        congrFun (matVecPoly_scale (bsMat C w s) (lam r) y0) i
      have hb : sumFinPoly (fun j => polyMul (bsMat C w s i j) (zMinus j)) =
          polyMul (polySmul (-1) (lam s)) (zMinus i) := congrFun hMs_zMinus i
      rw [ha, hb, polySmul_mul, ← polyMul_assoc (lam s),
        polyMul_comm (lam s) (lam r), polyMul_assoc]
      change polyAdd
          (polyAdd (polyMul (lam r) (matVecPoly (bsMat C w s) y0 i))
                   (polySmul (C s r / 2) (polySmul (-1) (polyMul (lam s) (zMinus i)))))
          (polyAdd (polyMul (lam r) (polyMul (lam s) (y0 i)))
                   (polySmul (C s r / 2) (polyMul (lam s) (zMinus i)))) =
        polyMul (lam r) (polyAdd (matVecPoly (bsMat C w s) y0 i) (polyMul (lam s) (y0 i)))
      rw [polyMul_add]
      funext a b c
      simp only [polyAdd, polySmul]
      ring
    have hzMinus_eig : ∀ r, matVecPoly (bsMat C w r) zMinus =
        fun i => polyMul (matLin (matMulRat (reflMat C s) A) r) (zMinus i) := by
      intro r
      funext i
      have hcomm := (part1 C w).1 r s
      have h1 : matVecPoly (bsMat C w r) zMinus i =
          polySub (matVecPoly (bsMat C w s) (matVecPoly (bsMat C w r) y0) i)
                  (polyMul (lam s) (matVecPoly (bsMat C w r) y0 i)) := by
        simp only [matVecPoly, zMinus, polyMul_sub, sumFinPoly_sub]
        congr 1
        · have := congrFun (matVecPoly_matMulPoly (bsMat C w r) (bsMat C w s) y0) i
          exact this.symm.trans (by rw [hcomm]; exact congrFun (matVecPoly_matMulPoly (bsMat C w s) (bsMat C w r) y0) i)
        · exact congrFun (matVecPoly_scale (bsMat C w r) (lam s) y0) i
      rw [h1]
      have h2 : matVecPoly (bsMat C w r) y0 = fun j =>
          polyAdd (polyMul (lam r) (y0 j)) (polySmul (C s r / 2) (zMinus j)) := funext (hMr_y0 r)
      rw [h2]
      simp only [matVecPoly, polyMul_add, sumFinPoly_add, polyMul_smul, sumFinPoly_smul]
      have ha : sumFinPoly (fun j => polyMul (bsMat C w s i j) (polyMul (lam r) (y0 j))) =
          polyMul (lam r) (matVecPoly (bsMat C w s) y0 i) :=
        congrFun (matVecPoly_scale (bsMat C w s) (lam r) y0) i
      have hb : sumFinPoly (fun j => polyMul (bsMat C w s i j) (zMinus j)) =
          polyMul (polySmul (-1) (lam s)) (zMinus i) := congrFun hMs_zMinus i
      rw [ha, hb, polySmul_mul, ← polyMul_assoc (lam s),
        polyMul_comm (lam s) (lam r), polyMul_assoc, matLin_refl, polySub_mul, polySmul_mul]
      change polySub
          (polyAdd (polyMul (lam r) (matVecPoly (bsMat C w s) y0 i))
                   (polySmul (C s r / 2) (polySmul (-1) (polyMul (lam s) (zMinus i)))))
          (polyAdd (polyMul (lam r) (polyMul (lam s) (y0 i)))
                   (polySmul (C s r / 2) (polyMul (lam s) (zMinus i)))) =
        polySub (polyMul (lam r) (polySub (matVecPoly (bsMat C w s) y0 i) (polyMul (lam s) (y0 i))))
                (polySmul (C s r) (polyMul (lam s) (zMinus i)))
      rw [polyMul_sub (lam r)]
      funext a b c
      simp only [polyAdd, polySub, polySmul]
      ring
    -- Apply IH to zPlus (with A) and zMinus (with reflMat C s * A)
    have hzPlus_zero : ∀ i, zPlus i = polyZero :=
      ih A (fun bs hbs => hA (false :: bs) (by simpa using hbs)) hAnonzero zPlus hzPlus_eig
    have hRefl_inv : matMulRat (reflMat C s) (reflMat C s) = idMat3 := by
      funext r k
      simp only [matMulRat, sumFinRat, reflMat, idMat3]
      fin_cases s <;> fin_cases r <;> fin_cases k <;>
        (simp [hC]; try ring)
    have hReflA_inv : ∃ B : Mat 3 3 Rat, matMulRat (matMulRat (reflMat C s) A) B = idMat3 := by
      rcases hAnonzero with ⟨B, hAB⟩
      refine ⟨matMulRat B (reflMat C s), ?_⟩
      rw [matMulRat_assoc3, ← matMulRat_assoc3 A B, hAB, matMulRat_id_left3, hRefl_inv]
    have hzMinus_zero : ∀ i, zMinus i = polyZero :=
      ih (matMulRat (reflMat C s) A) (fun bs hbs => by
        intro heq
        apply hA (true :: bs) (by simpa using hbs)
        have hmul := congrArg (matMulRat (reflMat C s)) heq
        rw [← matMulRat_assoc3, hRefl_inv, matMulRat_id_left3] at hmul
        exact hmul) hReflA_inv zMinus hzMinus_eig
    -- From zPlus i = 0 and zMinus i = 0, get 2 * lam s * y0 i = 0, hence y0 i = 0, hence y1 i = 0
    have hy0_zero : ∀ i, y0 i = polyZero := by
      intro i
      have hsub : polyMul (lam s) (y0 i) = polyZero := by
        have hp := hzPlus_zero i
        have hm := hzMinus_zero i
        funext a b c
        have hp' := congrFun (congrFun (congrFun hp a) b) c
        have hm' := congrFun (congrFun (congrFun hm a) b) c
        simp only [zPlus, zMinus, polyAdd, polySub, polyZero] at hp' hm' ⊢
        linarith
      have hnz : A s 0 ≠ 0 ∨ A s 1 ≠ 0 ∨ A s 2 ≠ 0 := by
        rcases hAnonzero with ⟨B, hAB⟩
        by_contra hall
        have h0 : A s 0 = 0 := by by_contra h; exact hall (Or.inl h)
        have h1 : A s 1 = 0 := by by_contra h; exact hall (Or.inr (Or.inl h))
        have h2 : A s 2 = 0 := by by_contra h; exact hall (Or.inr (Or.inr h))
        have hdiag := congrFun (congrFun hAB s) s
        simp only [matMulRat, sumFinRat, idMat3, ↓reduceIte] at hdiag
        have h0' : A s ⟨0, by omega⟩ = 0 := h0
        have h1' : A s ⟨1, by omega⟩ = 0 := h1
        have h2' : A s ⟨2, by omega⟩ = 0 := h2
        rw [h0', h1', h2'] at hdiag
        linarith
      exact linPoly_mul_eq_zero hnz hsub
    intro i
    by_cases hi : i.val < bsDim w
    · exact hy0_zero ⟨i.val, hi⟩
    · have hi_lt : i.val < 2 * bsDim w := i.isLt
      have hi' : i = ⟨bsDim w + (i.val - bsDim w), by change bsDim w + (i.val - bsDim w) < 2 * bsDim w; omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hi']
      change y1 ⟨i.val - bsDim w, by omega⟩ = polyZero
      rw [hy1_eq]; dsimp only; rw [hy0_zero, polyMul_zero]

/-! ### Putting Part 5 together -/

private lemma part5 :
    (∀ F : Mat (bsDim [2, 1, 0]) (bsDim [0, 1, 2]) Poly3,
      IsBimHom cartanUniv [2, 1, 0] [0, 1, 2] F →
      matEps F 0 0 = 0 ∧ matEps F 0 1 = 0 ∧ matEps F 0 2 = 0 ∧ matEps F 0 4 = 0) ∧
    IsModHom cartanUniv [2, 1, 0] [0, 1, 2] psiCounter ∧
    psiCounter 0 2 = 2 ∧
    psiCounter 0 4 = -1 ∧
    ¬ ∃ F : Mat (bsDim [2, 1, 0]) (bsDim [0, 1, 2]) Poly3,
        IsBimHom cartanUniv [2, 1, 0] [0, 1, 2] F ∧ matEps F = psiCounter := by
  have hmod : IsModHom cartanUniv [2, 1, 0] [0, 1, 2] psiCounter := by
    intro r; funext i j; revert r i j; decide +kernel
  have hvanish : ∀ F : Mat (bsDim [2, 1, 0]) (bsDim [0, 1, 2]) Poly3,
      IsBimHom cartanUniv [2, 1, 0] [0, 1, 2] F →
      matEps F 0 0 = 0 ∧ matEps F 0 1 = 0 ∧ matEps F 0 2 = 0 ∧ matEps F 0 4 = 0 := by
    intro F hF
    -- For each of the 4 disjoint subwords bs ∈ {[t,t,f], [t,f,t], [f,t,t], [t,t,t]},
    -- F * eigVec cartanUniv [0, 1, 2] bs = 0.
    have hFv : ∀ bs : List Bool,
        bs = [true, true, false] ∨ bs = [true, false, true] ∨
        bs = [false, true, true] ∨ bs = [true, true, true] →
        matVecPoly F (eigVec cartanUniv [0, 1, 2] bs) 0 = polyZero := by
      intro bs hbs
      have hlen : bs.length = 3 := by rcases hbs with rfl | rfl | rfl | rfl <;> rfl
      have heig : ∀ r : Fin 3,
          matVecPoly (bsMat cartanUniv [2, 1, 0] r) (matVecPoly F (eigVec cartanUniv [0, 1, 2] bs)) =
          fun i => polyMul (matLin (subwordMat cartanUniv [0, 1, 2] bs) r)
                           (matVecPoly F (eigVec cartanUniv [0, 1, 2] bs) i) := by
        intro r
        rw [← matVecPoly_matMulPoly, ← hF.2 r, matVecPoly_matMulPoly,
          bsMat_eigVec cartanUniv [0, 1, 2] bs hlen r, matVecPoly_scale]
      have hdisj : ∀ bs' : List Bool, bs'.length = 3 →
          subwordMat cartanUniv [0, 1, 2] bs ≠ subwordMat cartanUniv [2, 1, 0] bs' := by
        intro bs' hbs' heq
        have hdec : ∀ b0 b1 b2 e0 e1 e2 : Bool,
            ([b0, b1, b2] = [true, true, false] ∨ [b0, b1, b2] = [true, false, true] ∨
             [b0, b1, b2] = [false, true, true] ∨ [b0, b1, b2] = [true, true, true]) →
            ∃ i j : Fin 3,
              subwordMat cartanUniv [0, 1, 2] [b0, b1, b2] i j ≠
              subwordMat cartanUniv [2, 1, 0] [e0, e1, e2] i j := by
          decide +kernel
        rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩⟩ <;> simp at hlen
        rcases bs' with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | _⟩⟩⟩ <;> simp at hbs'
        rcases hdec b0 b1 b2 e0 e1 e2 hbs with ⟨i, j, hne⟩
        exact hne (congrFun (congrFun heq i) j)
      have hinv : ∃ B : Mat 3 3 Rat, matMulRat (subwordMat cartanUniv [0, 1, 2] bs) B = idMat3 := by
        refine ⟨subwordMat cartanUniv [2, 1, 0] bs.reverse, ?_⟩
        funext i j
        rcases hbs with rfl | rfl | rfl | rfl <;> (revert i j; decide +kernel)
      exact bsMat_eigVec_zero cartanUniv (fun s => by fin_cases s <;> rfl) [2, 1, 0]
        (subwordMat cartanUniv [0, 1, 2] bs) hdisj hinv
        (matVecPoly F (eigVec cartanUniv [0, 1, 2] bs)) heig 0
    -- Extract eps(F 0 0) = 0 from bs = [t, t, t] at (0, 0, 0)
    have h00 : matEps F 0 0 = 0 := by
      have h := congrArg polyEps (hFv [true, true, true] (Or.inr (Or.inr (Or.inr rfl))))
      simp only [matVecPoly, polyEps_sumFinPoly, polyEps_mul, polyEps_zero] at h
      have heps_v : ∀ j : Fin 8, polyEps (eigVec cartanUniv [0, 1, 2] [true, true, true] j) =
          if j.val = 0 then 1 else 0 := by
        intro j; fin_cases j <;> decide +kernel
      simp only [sumFinRat, heps_v] at h
      simpa [matEps] using h
    -- Helper: linear coefficients of polyMul p q
    have hmul_100 : ∀ p q : Poly3, polyMul p q 1 0 0 = p 0 0 0 * q 1 0 0 + p 1 0 0 * q 0 0 0 := by
      intro p q; simp [polyMul, sumNat]
    have hmul_010 : ∀ p q : Poly3, polyMul p q 0 1 0 = p 0 0 0 * q 0 1 0 + p 0 1 0 * q 0 0 0 := by
      intro p q; simp [polyMul, sumNat]
    have hmul_001 : ∀ p q : Poly3, polyMul p q 0 0 1 = p 0 0 0 * q 0 0 1 + p 0 0 1 * q 0 0 0 := by
      intro p q; simp [polyMul, sumNat]
    have hmul_cancel2 : ∀ x : Rat, x + x = 0 → x = 0 := by
      intro x hx
      have h2 : (2 : Rat) * x = 0 := by
        rw [show (2 : Rat) = 1 + 1 by decide +kernel, Rat.add_mul, Rat.one_mul]; exact hx
      have h3 := congrArg ((2 : Rat)⁻¹ * ·) h2
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel 2 (by decide +kernel), Rat.one_mul, Rat.mul_zero] at h3
      exact h3
    -- Compare [f,t,t] and [t,t,t] at (1,0,0) to get matEps F 0 4 = 0
    have h04 : matEps F 0 4 = 0 := by
      have hftt := congrFun (congrFun (congrFun (hFv [false, true, true] (Or.inr (Or.inr (Or.inl rfl)))) 1) 0) 0
      have httt := congrFun (congrFun (congrFun (hFv [true, true, true] (Or.inr (Or.inr (Or.inr rfl)))) 1) 0) 0
      simp only [matVecPoly, sumFinPoly, polyAdd, polyZero, hmul_100] at hftt httt
      have hv1 : ∀ j : Fin 8, eigVec cartanUniv [0, 1, 2] [false, true, true] j 0 0 0 = if j.val = 0 then 1 else 0 := by
        intro j; fin_cases j <;> decide +kernel
      have hv2 : ∀ j : Fin 8, eigVec cartanUniv [0, 1, 2] [true, true, true] j 0 0 0 = if j.val = 0 then 1 else 0 := by
        intro j; fin_cases j <;> decide +kernel
      have hv1' : ∀ j : Fin 8, eigVec cartanUniv [0, 1, 2] [false, true, true] j 1 0 0 = if j.val = 4 then 1 else 0 := by
        intro j; fin_cases j <;> decide +kernel
      have hv2' : ∀ j : Fin 8, eigVec cartanUniv [0, 1, 2] [true, true, true] j 1 0 0 = if j.val = 4 then -1 else 0 := by
        intro j; fin_cases j <;> decide +kernel
      simp [hv1, hv1'] at hftt
      simp [hv2, hv2'] at httt
      simp only [matEps, polyEps]
      linarith
    -- Compare [t,f,t] and [t,t,t] at (0,1,0) to get matEps F 0 2 = 0
    have h02 : matEps F 0 2 = 0 := by
      have htft := congrFun (congrFun (congrFun (hFv [true, false, true] (Or.inr (Or.inl rfl))) 0) 1) 0
      have httt := congrFun (congrFun (congrFun (hFv [true, true, true] (Or.inr (Or.inr (Or.inr rfl)))) 0) 1) 0
      simp only [matVecPoly, sumFinPoly, polyAdd, polyZero, hmul_010] at htft httt
      have hv1 : ∀ j : Fin 8, eigVec cartanUniv [0, 1, 2] [true, false, true] j 0 0 0 = if j.val = 0 then 1 else 0 := by
        intro j; fin_cases j <;> decide +kernel
      have hv2 : ∀ j : Fin 8, eigVec cartanUniv [0, 1, 2] [true, true, true] j 0 0 0 = if j.val = 0 then 1 else 0 := by
        intro j; fin_cases j <;> decide +kernel
      have hv1' : ∀ j : Fin 8, eigVec cartanUniv [0, 1, 2] [true, false, true] j 0 1 0 =
          if j.val = 2 then 1 else 0 := by
        intro j; fin_cases j <;> decide +kernel
      have hv2' : ∀ j : Fin 8, eigVec cartanUniv [0, 1, 2] [true, true, true] j 0 1 0 =
          if j.val = 2 then -1 else if j.val = 4 then -2 else 0 := by
        intro j; fin_cases j <;> decide +kernel
      simp [hv1, hv1'] at htft
      simp [hv2, hv2'] at httt
      have h04' : F 0 4 0 0 0 = 0 := h04
      simp only [matEps, polyEps]
      linarith
    -- Compare [t,t,f] and [t,t,t] at (0,0,1) to get matEps F 0 1 = 0
    have h01 : matEps F 0 1 = 0 := by
      have httf := congrFun (congrFun (congrFun (hFv [true, true, false] (Or.inl rfl)) 0) 0) 1
      have httt := congrFun (congrFun (congrFun (hFv [true, true, true] (Or.inr (Or.inr (Or.inr rfl)))) 0) 0) 1
      simp only [matVecPoly, sumFinPoly, polyAdd, polyZero, hmul_001] at httf httt
      have hv1 : ∀ j : Fin 8, eigVec cartanUniv [0, 1, 2] [true, true, false] j 0 0 0 = if j.val = 0 then 1 else 0 := by
        intro j; fin_cases j <;> decide +kernel
      have hv2 : ∀ j : Fin 8, eigVec cartanUniv [0, 1, 2] [true, true, true] j 0 0 0 = if j.val = 0 then 1 else 0 := by
        intro j; fin_cases j <;> decide +kernel
      have hv1' : ∀ j : Fin 8, eigVec cartanUniv [0, 1, 2] [true, true, false] j 0 0 1 =
          if j.val = 1 then 1 else 0 := by
        intro j; fin_cases j <;> decide +kernel
      have hv2' : ∀ j : Fin 8, eigVec cartanUniv [0, 1, 2] [true, true, true] j 0 0 1 =
          if j.val = 1 then -1 else if j.val = 2 then -2 else if j.val = 4 then -6 else 0 := by
        intro j; fin_cases j <;> decide +kernel
      simp [hv1, hv1'] at httf
      simp [hv2, hv2'] at httt
      have h04' : F 0 4 0 0 0 = 0 := h04
      have h02' : F 0 2 0 0 0 = 0 := h02
      simp only [matEps, polyEps]
      linarith
    exact ⟨h00, h01, h02, h04⟩
  refine ⟨hvanish, hmod, rfl, rfl, ?_⟩
  rintro ⟨F, hF, hFeq⟩
  have h02 := (hvanish F hF).2.2.1
  rw [hFeq] at h02
  exact absurd h02 (by decide +kernel)

end OMA.S_mo_473689

theorem OMA.solution : type_of% @OMA.S_mo_473689.main :=
  ⟨OMA.S_mo_473689.part1,
   OMA.S_mo_473689.part2,
   OMA.S_mo_473689.part3,
   OMA.S_mo_473689.part4,
   OMA.S_mo_473689.part5⟩
