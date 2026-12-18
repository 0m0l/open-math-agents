import OMAStatements.S_mo_251944

/-!
# Proof of `mo-251944`: BV Structure on Cyclic / Hochschild Cohomology

Complete first-principles proof of `OMA.S_mo_251944.main`:
1. Non-Frobenius obstruction on `TruncPoly2 k = k[x, y]/(x², xy, y²)`.
2. Positive symmetric Frobenius BV operator on `DualNum k = k[x]/(x²)`.
3. Universal cyclic mixed complex `(b, B)` on `Cochain k A n` in all degrees `n : ℕ`.
-/

namespace OMA.P_mo_251944

open OMA.S_mo_251944

section Part1

variable {k : Type*} [CommRing k]

private lemma derTruncPoly2_ext {D₁ D₂ : DerTruncPoly2 k}
    (h : ∀ w, D₁.toFun w = D₂.toFun w) : D₁ = D₂ := by
  cases D₁
  cases D₂
  congr 1
  funext w
  exact h w

private def derZero : DerTruncPoly2 k where
  toFun _ := TruncPoly2.zero
  map_add _ _ := by
    unfold TruncPoly2.zero TruncPoly2.add
    simp only [add_zero]
  map_smul _ _ := by
    unfold TruncPoly2.zero TruncPoly2.smul
    simp only [mul_zero]
  leibniz _ _ := by
    unfold TruncPoly2.zero TruncPoly2.mul TruncPoly2.add
    simp only [mul_zero, zero_mul, add_zero]

private def derX : DerTruncPoly2 k where
  toFun w := ⟨0, w.c1, 0⟩
  map_add _ _ := by
    unfold TruncPoly2.add
    simp only [add_zero]
  map_smul _ _ := by
    unfold TruncPoly2.smul
    simp only [mul_zero]
  leibniz u v := by
    unfold TruncPoly2.mul TruncPoly2.add
    simp only [mul_zero, zero_mul, add_zero, zero_add]

private lemma truncPoly2_not_frobenius [Nontrivial k] (lam : LinearFormTruncPoly2 k) :
    ∃ v : TruncPoly2 k, v ≠ TruncPoly2.zero ∧ ∀ w : TruncPoly2 k, lam.toFun (v.mul w) = 0 := by
  by_cases hx : lam.toFun ⟨0, 1, 0⟩ = 0
  · refine ⟨⟨0, 1, 0⟩, ?_, ?_⟩
    · intro h
      have h1 : (1 : k) = 0 := congrArg TruncPoly2.c1 h
      exact one_ne_zero h1
    · intro w
      have hmul : (TruncPoly2.mk 0 1 0).mul w = TruncPoly2.smul w.c0 ⟨0, 1, 0⟩ := by
        unfold TruncPoly2.mul TruncPoly2.smul
        simp only [zero_mul, zero_add, one_mul, mul_zero, mul_one]
      rw [hmul, lam.map_smul, hx, mul_zero]
  · let lx := lam.toFun ⟨0, 1, 0⟩
    let ly := lam.toFun ⟨0, 0, 1⟩
    refine ⟨⟨0, ly, -lx⟩, ?_, ?_⟩
    · intro h
      have h2 : -lx = 0 := congrArg TruncPoly2.c2 h
      exact hx (neg_eq_zero.mp h2)
    · intro w
      have hmul : (TruncPoly2.mk 0 ly (-lx)).mul w =
          (TruncPoly2.smul (ly * w.c0) ⟨0, 1, 0⟩).add
            (TruncPoly2.smul ((-lx) * w.c0) ⟨0, 0, 1⟩) := by
        unfold TruncPoly2.mul TruncPoly2.smul TruncPoly2.add
        simp only [zero_mul, zero_add, mul_zero, mul_one, add_zero]
      rw [hmul, lam.map_add, lam.map_smul, lam.map_smul]
      change ly * w.c0 * lx + (-lx) * w.c0 * ly = 0
      rw [neg_mul, neg_mul, mul_comm (lx * w.c0) ly, ← mul_assoc ly lx w.c0,
        mul_right_comm ly w.c0 lx, add_neg_cancel]

private lemma truncPoly2_no_bv [Nontrivial k] :
    ¬ ∃ Delta : DerTruncPoly2 k → TruncPoly2 k,
        (∀ D₁ D₂, Delta (D₁.add D₂) = (Delta D₁).add (Delta D₂)) ∧
        (∀ (z : TruncPoly2 k) (D : DerTruncPoly2 k),
          D.toFun z = (Delta (DerTruncPoly2.act z D)).add (z.mul (Delta D)).neg) := by
  rintro ⟨Delta, hadd, hbv⟩
  have hzz : (derZero (k := k)).add derZero = derZero := by
    apply derTruncPoly2_ext
    intro w
    change (TruncPoly2.zero (k := k)).add TruncPoly2.zero = TruncPoly2.zero
    unfold TruncPoly2.zero TruncPoly2.add
    simp only [add_zero]
  have hd0 : Delta derZero = TruncPoly2.zero := by
    have h := hadd (derZero (k := k)) derZero
    rw [hzz] at h
    cases hd : Delta derZero with
    | mk a b c =>
      rw [hd] at h
      unfold TruncPoly2.add at h
      have cancel (x : k) (hx : x = x + x) : x = 0 := by
        have hsub := congrArg (fun t => t - x) hx
        simpa [add_sub_cancel_right, sub_self] using hsub.symm
      have ha0 := cancel a (congrArg TruncPoly2.c0 h)
      have hb0 := cancel b (congrArg TruncPoly2.c1 h)
      have hc0 := cancel c (congrArg TruncPoly2.c2 h)
      simp [TruncPoly2.zero, ha0, hb0, hc0]
  have hactX : DerTruncPoly2.act ⟨0, 1, 0⟩ (derX (k := k)) = derZero := by
    apply derTruncPoly2_ext
    intro w
    change (TruncPoly2.mk (0 : k) 1 0).mul ⟨0, w.c1, 0⟩ = TruncPoly2.zero
    unfold TruncPoly2.mul TruncPoly2.zero
    simp only [zero_mul, mul_zero, add_zero]
  have hactY : DerTruncPoly2.act ⟨0, 0, 1⟩ (derX (k := k)) = derZero := by
    apply derTruncPoly2_ext
    intro w
    change (TruncPoly2.mk (0 : k) 0 1).mul ⟨0, w.c1, 0⟩ = TruncPoly2.zero
    unfold TruncPoly2.mul TruncPoly2.zero
    simp only [zero_mul, mul_zero, add_zero]
  have h1 := hbv ⟨0, 1, 0⟩ (derX (k := k))
  rw [hactX, hd0] at h1
  have h1c : (1 : k) = -(Delta (derX (k := k))).c0 := by
    have := congrArg TruncPoly2.c1 h1
    simpa [derX, TruncPoly2.zero, TruncPoly2.add, TruncPoly2.mul, TruncPoly2.neg] using this
  have h2 := hbv ⟨0, 0, 1⟩ (derX (k := k))
  rw [hactY, hd0] at h2
  have h2c : (0 : k) = -(Delta (derX (k := k))).c0 := by
    have := congrArg TruncPoly2.c2 h2
    simpa [derX, TruncPoly2.zero, TruncPoly2.add, TruncPoly2.mul, TruncPoly2.neg] using this
  exact one_ne_zero (h1c.trans h2c.symm)

end Part1

section Part2

variable {k : Type*} [CommRing k]

private lemma dualNum_trace_symm (u v : DualNum k) :
    (u.mul v).trace = (v.mul u).trace := by
  unfold DualNum.mul DualNum.trace
  dsimp only
  rw [mul_comm u.c0 v.c1, mul_comm u.c1 v.c0, add_comm]

private lemma dualNum_trace_nondeg (v : DualNum k)
    (h : ∀ w : DualNum k, (v.mul w).trace = 0) : v = ⟨0, 0⟩ := by
  cases v with
  | mk x y =>
    have hx := h ⟨0, 1⟩
    have hy := h ⟨1, 0⟩
    simp [DualNum.mul, DualNum.trace] at hx hy
    simp [hx, hy]

private lemma dualNum_bv (c : k) (z : DualNum k) :
    DualNum.eulerDer c z = (DualNum.mk (-(z.c0 * c)) 0).add (z.mul ⟨-c, 0⟩).neg := by
  unfold DualNum.eulerDer DualNum.add DualNum.mul DualNum.neg
  simp only [mul_zero, mul_neg, neg_neg, zero_add, neg_add_cancel, mul_comm z.c1 c]

end Part2

section Part3Cyclic

variable {k A : Type*} [CommRing k]

private lemma signPow_zero : signPow k 0 = 1 := pow_zero (-1 : k)

private lemma signPow_succ (m : ℕ) : signPow k (m + 1) = -signPow k m := by
  unfold signPow
  rw [pow_succ, mul_neg_one]

private lemma signPow_add (a b : ℕ) : signPow k (a + b) = signPow k a * signPow k b :=
  pow_add (-1 : k) a b

private lemma signPow_even_two (m : ℕ) : signPow k (2 * m) = 1 := by
  unfold signPow
  rw [pow_mul]
  have hsq : (-1 : k) ^ 2 = 1 := by
    rw [sq, neg_mul_neg, one_mul]
  rw [hsq, one_pow]

private lemma signPow_eq_of_even_diff {a b : ℕ} (h : a % 2 = b % 2) :
    signPow k a = signPow k b := by
  have ha : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
  have hb : b = 2 * (b / 2) + b % 2 := (Nat.div_add_mod b 2).symm
  rw [ha, hb, signPow_add, signPow_add, signPow_even_two, signPow_even_two, h]

private lemma signPow_mul_succ (n : ℕ) : signPow k ((n + 1) * n) = 1 := by
  rw [← signPow_zero (k := k)]
  apply signPow_eq_of_even_diff
  rw [Nat.mul_mod, Nat.add_mod]
  have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h with h | h <;> simp [h]

private lemma signPow_neg_of_odd_diff {a b : ℕ} (h : (a + 1) % 2 = b % 2) :
    signPow k a = -signPow k b := by
  have h1 : signPow k (a + 1) = signPow k b := signPow_eq_of_even_diff h
  rw [signPow_succ] at h1
  rw [← h1, neg_neg]

private def cycTuplePow {n : ℕ} : ℕ → (Fin (n + 1) → A) → (Fin (n + 1) → A)
  | 0, a => a
  | r + 1, a => cycTuple (cycTuplePow r a)

private lemma cycTuplePow_add {n : ℕ} (r s : ℕ) (a : Fin (n + 1) → A) :
    cycTuplePow (r + s) a = cycTuplePow r (cycTuplePow s a) := by
  induction r with
  | zero => simp [cycTuplePow]
  | succ r ih =>
    rw [Nat.succ_add, cycTuplePow, cycTuplePow, ih]

private lemma cycTuplePow_cycTuple {n : ℕ} (r : ℕ) (a : Fin (n + 1) → A) :
    cycTuplePow r (cycTuple a) = cycTuple (cycTuplePow r a) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [cycTuplePow, cycTuplePow, ih]

private lemma cycTuple_apply_mod {n : ℕ} (a : Fin (n + 1) → A) (m : Fin (n + 1)) :
    cycTuple a m = a ⟨(m.1 + n) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
  unfold cycTuple
  split_ifs with h0
  · congr 1
    ext
    simp [h0]
  · congr 1
    ext
    dsimp only
    have hm1 : 1 ≤ m.1 := Nat.pos_of_ne_zero h0
    have hlt : m.1 - 1 < n + 1 := by omega
    have heq : m.1 + n = (m.1 - 1) + (n + 1) := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

private lemma cycTuplePow_apply_mod {n : ℕ} (r : ℕ) (a : Fin (n + 1) → A) (m : Fin (n + 1)) :
    cycTuplePow r a m = a ⟨(m.1 + r * n) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
  induction r generalizing m with
  | zero =>
    simp [cycTuplePow, Nat.mod_eq_of_lt m.2]
  | succ r ih =>
    rw [cycTuplePow, cycTuple_apply_mod, ih]
    congr 1
    ext
    dsimp only
    rw [Nat.mod_add_mod]
    have h : m.1 + n + r * n = m.1 + (r + 1) * n := by
      rw [Nat.succ_mul]
      omega
    rw [h]

private lemma cycTuplePow_period {n : ℕ} (a : Fin (n + 1) → A) :
    cycTuplePow (n + 1) a = a := by
  funext m
  rw [cycTuplePow_apply_mod]
  congr 1
  ext
  dsimp only
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt m.2]

private lemma cycOpPow_eq {n : ℕ} (r : ℕ) (f : Cochain k A n) (a : Fin (n + 1) → A) :
    cycOpPow r f a = signPow k (r * n) * f (cycTuplePow r a) := by
  induction r generalizing a with
  | zero =>
    simp [cycOpPow, cycTuplePow, signPow_zero]
  | succ r ih =>
    rw [cycOpPow, cycOp, ih (cycTuple a), cycTuplePow_cycTuple, ← mul_assoc, ← signPow_add]
    have h : n + r * n = (r + 1) * n := by
      rw [Nat.succ_mul, Nat.add_comm]
    rw [h, cycTuplePow]

private lemma cycOpPow_period {n : ℕ} (f : Cochain k A n) (a : Fin (n + 1) → A) :
    cycOpPow (n + 1) f a = f a := by
  rw [cycOpPow_eq, cycTuplePow_period, signPow_mul_succ, one_mul]

private lemma cycOpPow_cycOp {n : ℕ} (r : ℕ) (f : Cochain k A n) (a : Fin (n + 1) → A) :
    cycOpPow r (cycOp f) a = cycOpPow (r + 1) f a := by
  induction r generalizing a with
  | zero => rfl
  | succ r ih =>
    rw [cycOpPow, cycOpPow, cycOp, cycOp, ih]

private lemma cycOpPow_sub {n : ℕ} (r : ℕ) (f g : Cochain k A n) (a : Fin (n + 1) → A) :
    cycOpPow r (fun x => f x - g x) a = cycOpPow r f a - cycOpPow r g a := by
  rw [cycOpPow_eq, cycOpPow_eq, cycOpPow_eq, mul_sub]

private lemma cycOpPow_add {n : ℕ} (r : ℕ) (f g : Cochain k A n) (a : Fin (n + 1) → A) :
    cycOpPow r (fun x => f x + g x) a = cycOpPow r f a + cycOpPow r g a := by
  rw [cycOpPow_eq, cycOpPow_eq, cycOpPow_eq, mul_add]

private lemma normOp_add {n : ℕ} (f g : Cochain k A n) (a : Fin (n + 1) → A) :
    normOp (fun x => f x + g x) a = normOp f a + normOp g a := by
  unfold normOp
  simp only [cycOpPow_add, Finset.sum_add_distrib]

private lemma normOp_zero {n : ℕ} (a : Fin (n + 1) → A) :
    normOp (fun _ : Fin (n + 1) → A => (0 : k)) a = 0 := by
  unfold normOp
  simp only [cycOpPow_eq, mul_zero, Finset.sum_const_zero]

end Part3Cyclic

section Part3Ring

variable {k A : Type*} [CommRing k] [Ring A]

/-! ### Identity 3.1: Contracting homotopy `b' (s f) + s (b' f) = f` -/

private lemma faceTuple_zero_cons {n : ℕ} (a : Fin (n + 2) → A) :
    faceTuple (⟨0, by omega⟩ : Fin (n + 3)) (Fin.cons 1 a) = a := by
  funext m
  unfold faceTuple
  have h0 : 0 ≤ n + 1 := Nat.zero_le _
  dsimp only
  simp only [h0, ↓reduceDIte]
  cases m using Fin.cases with
  | zero =>
    simp [Fin.cons]
    rfl
  | succ m =>
    have h1 : ¬ m.1 + 1 < 0 := Nat.not_lt_zero _
    have h2 : m.1 + 1 ≠ 0 := Nat.succ_ne_zero _
    simp only [Fin.val_succ, h1, h2, ↓reduceIte]
    rfl

private lemma faceTuple_succ_cons {n : ℕ} (j : Fin (n + 1)) (a : Fin (n + 2) → A) :
    faceTuple (⟨j.1 + 1, by omega⟩ : Fin (n + 3)) (Fin.cons 1 a) =
      Fin.cons 1 (faceTuple ⟨j.1, by omega⟩ a) := by
  funext m
  cases m using Fin.cases with
  | zero =>
    unfold faceTuple
    have hle : j.1 + 1 ≤ n + 1 := by omega
    simp [hle, Fin.cons]
  | succ m =>
    unfold faceTuple
    have hle1 : j.1 + 1 ≤ n + 1 := by omega
    have hle2 : j.1 ≤ n := by omega
    simp only [hle1, hle2, ↓reduceDIte, Fin.val_succ, Fin.cons_succ]
    by_cases hlt : m.1 < j.1
    · have hlt' : m.1 + 1 < j.1 + 1 := by omega
      simp only [hlt, hlt', ↓reduceIte]
      rfl
    · by_cases heq : m.1 = j.1
      · simp only [heq, Nat.lt_irrefl, ↓reduceIte]
        rfl
      · have hnlt' : ¬ m.1 + 1 < j.1 + 1 := by omega
        have hneq' : m.1 + 1 ≠ j.1 + 1 := by omega
        simp only [hlt, hnlt', heq, hneq', ↓reduceIte]
        rfl

private lemma bar_extraDeg_homotopy {n : ℕ} (f : Cochain k A (n + 1)) (a : Fin (n + 2) → A) :
    barCoboundary (extraDeg f) a + extraDeg (barCoboundary f) a = f a := by
  have hextra : extraDeg (barCoboundary f) a = f a + -barCoboundary (extraDeg f) a := by
    unfold extraDeg barCoboundary
    rw [Fin.sum_univ_succ]
    congr 1
    · simp only [Fin.val_zero, signPow_zero, one_mul, faceTuple_zero_cons]
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, signPow_succ, neg_mul, faceTuple_succ_cons]
  rw [hextra, add_comm (f a), ← add_assoc, add_neg_cancel, zero_add]

/-! ### Identity 3.2: `(1 - λ) ∘ N = 0` and `N ∘ (1 - λ) = 0` -/

omit [Ring A] in
private lemma one_sub_cyc_norm {n : ℕ} (f : Cochain k A n) (a : Fin (n + 1) → A) :
    normOp f a - cycOp (normOp f) a = 0 := by
  have hcyc : cycOp (normOp f) a = ∑ r : Fin (n + 1), cycOpPow (r.1 + 1) f a := by
    unfold cycOp normOp
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rfl
  rw [hcyc]
  unfold normOp
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
  rw [cycOpPow_period]
  change f a + (∑ i : Fin n, cycOpPow (i.1 + 1) f a) -
      ((∑ i : Fin n, cycOpPow (i.1 + 1) f a) + f a) = 0
  rw [add_comm (∑ i : Fin n, cycOpPow (i.1 + 1) f a) (f a), sub_self]

omit [Ring A] in
private lemma norm_one_sub_cyc {n : ℕ} (f : Cochain k A n) (a : Fin (n + 1) → A) :
    normOp (fun x => f x - cycOp f x) a = 0 := by
  have h : normOp (fun x => f x - cycOp f x) a = normOp f a - cycOp (normOp f) a := by
    unfold normOp
    simp only [cycOpPow_sub, cycOpPow_cycOp, Finset.sum_sub_distrib]
    congr 1
    unfold cycOp
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rfl
  rw [h, one_sub_cyc_norm]

/-! ### Identity 3.3: `(1 - λ) ∘ b = b' ∘ (1 - λ)` and `b ∘ N = N ∘ b'` -/

private lemma faceTuple_zero_cycTuple {n : ℕ} (a : Fin (n + 2) → A) :
    faceTuple (0 : Fin (n + 2)) (cycTuple a) = faceTuple (Fin.last (n + 1)) a := by
  funext m
  unfold faceTuple cycTuple
  have hle : 0 ≤ n := Nat.zero_le n
  have hnle : ¬ (Fin.last (n + 1)).1 ≤ n := by simp
  simp only [Fin.val_zero, hle, hnle, ↓reduceDIte]
  by_cases hm : m.1 = 0
  · simp only [hm, Nat.lt_irrefl, ↓reduceIte]
    rfl
  · have hgt : ¬ m.1 < 0 := Nat.not_lt_zero m.1
    simp only [hgt, hm, ↓reduceIte]
    have hne : m.1 + 1 ≠ 0 := Nat.succ_ne_zero m.1
    simp only [hne, ↓reduceIte, Nat.add_sub_cancel]

private lemma faceTuple_succ_cycTuple {n : ℕ} (j : Fin (n + 1)) (a : Fin (n + 2) → A) :
    faceTuple j.succ (cycTuple a) = cycTuple (faceTuple ⟨j.1, by omega⟩ a) := by
  funext m
  by_cases hjn : j.1 < n
  · unfold faceTuple cycTuple
    have h1 : j.1 + 1 ≤ n := by omega
    have h2 : j.1 ≤ n := by omega
    simp only [Fin.val_succ, h1, h2, ↓reduceDIte]
    by_cases hm0 : m.1 = 0
    · have h0lt : 0 < j.1 + 1 := Nat.succ_pos j.1
      have hnlt : ¬ n < j.1 := by omega
      have hneq : n ≠ j.1 := by omega
      simp only [hm0, h0lt, hnlt, hneq, ↓reduceIte]
    · have hm1 : 1 ≤ m.1 := Nat.pos_of_ne_zero hm0
      simp only [hm0, ↓reduceIte]
      by_cases hlt : m.1 - 1 < j.1
      · have hlt' : m.1 < j.1 + 1 := by omega
        simp only [hlt, hlt', ↓reduceIte]
      · by_cases heq : m.1 - 1 = j.1
        · have heq' : m.1 = j.1 + 1 := by omega
          have hj1 : j.1 + 1 ≠ 0 := Nat.succ_ne_zero j.1
          have hj2 : j.1 + 1 + 1 ≠ 0 := Nat.succ_ne_zero (j.1 + 1)
          simp only [heq', Nat.lt_irrefl, hj1, hj2, ↓reduceIte, Nat.add_sub_cancel]
        · have hnlt' : ¬ m.1 < j.1 + 1 := by omega
          have hneq' : m.1 ≠ j.1 + 1 := by omega
          have hm1ne : m.1 + 1 ≠ 0 := Nat.succ_ne_zero m.1
          simp only [hlt, hnlt', heq, hneq', hm1ne, ↓reduceIte, Nat.add_sub_cancel]
          congr 1
          ext
          dsimp only
          omega
  · have hjeq : j.1 = n := by omega
    unfold faceTuple cycTuple
    have h1 : ¬ j.succ.1 ≤ n := by simp [hjeq]
    have h2 : j.1 ≤ n := by omega
    simp only [h1, h2, ↓reduceDIte]
    by_cases hm0 : m.1 = 0
    · have hne0 : n + 1 ≠ 0 := Nat.succ_ne_zero n
      simp only [hm0, hjeq, Nat.lt_irrefl, hne0, ↓reduceIte, Nat.add_sub_cancel]
    · have hmlt : m.1 - 1 < j.1 := by omega
      simp only [hm0, hmlt, ↓reduceIte]

private lemma one_sub_cyc_hoch {n : ℕ} (f : Cochain k A n) (a : Fin (n + 2) → A) :
    hochCoboundary f a - cycOp (hochCoboundary f) a =
      barCoboundary (fun x => f x - cycOp f x) a := by
  unfold hochCoboundary barCoboundary cycOp
  have hcyc : signPow k (n + 1) * ∑ i : Fin (n + 2), signPow k i.1 * f (faceTuple i (cycTuple a)) =
      signPow k (n + 1) * f (faceTuple (Fin.last (n + 1)) a) +
      ∑ j : Fin (n + 1), signPow k (n + 1) * (signPow k j.succ.1 * f (faceTuple j.succ (cycTuple a))) := by
    rw [Fin.sum_univ_succ, mul_add, Finset.mul_sum]
    simp only [Fin.val_zero, signPow_zero, one_mul, faceTuple_zero_cycTuple]
  rw [Fin.sum_univ_castSucc, hcyc]
  simp only [Fin.val_castSucc, Fin.val_last]
  rw [add_comm (signPow k (n + 1) * f (faceTuple (Fin.last (n + 1)) a)),
    add_sub_add_comm, sub_self, add_zero]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_sub, faceTuple_succ_cycTuple]
  congr 1
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  rw [← signPow_add, ← signPow_add]
  apply signPow_eq_of_even_diff
  simp only [Fin.val_succ]
  omega

private lemma faceTuple_cycTuplePow_add {n : ℕ} :
    ∀ (s i : ℕ) (his : i + s ≤ n + 1) (a : Fin (n + 2) → A),
      faceTuple ⟨i + s, by omega⟩ (cycTuplePow s a) =
        cycTuplePow s (faceTuple ⟨i, by omega⟩ a)
  | 0, i, _, a => by simp [cycTuplePow]
  | s + 1, i, his, a => by
    have hidx : (⟨i + (s + 1), by omega⟩ : Fin (n + 2)) = Fin.succ ⟨i + s, by omega⟩ := by
      ext
      simp only [Fin.val_succ]
      omega
    rw [cycTuplePow, hidx, faceTuple_succ_cycTuple]
    have ih := faceTuple_cycTuplePow_add s i (by omega) a
    rw [ih, cycTuplePow]

private lemma faceTuple_cycTuplePow_wrap {n : ℕ} (s : Fin (n + 2)) (j : Fin (n + 1))
    (hjs : j.1 < s.1) (a : Fin (n + 2) → A) :
    faceTuple ⟨j.1, by omega⟩ (cycTuplePow s.1 a) =
      cycTuplePow (s.1 - 1) (faceTuple ⟨n + 2 + j.1 - s.1, by omega⟩ a) := by
  have hs : s.1 = j.1 + (s.1 - j.1) := by omega
  have h1 := faceTuple_cycTuplePow_add (n := n) j.1 0 (by omega) (cycTuplePow (s.1 - j.1) a)
  simp only [Nat.zero_add] at h1
  rw [← cycTuplePow_add, ← hs] at h1
  rw [h1]
  have hsj : s.1 - j.1 = (s.1 - j.1 - 1) + 1 := by omega
  rw [hsj, cycTuplePow]
  have h0 : (⟨0, by omega⟩ : Fin (n + 2)) = 0 := rfl
  rw [h0, faceTuple_zero_cycTuple]
  have h2 := faceTuple_cycTuplePow_add (n := n) (s.1 - j.1 - 1) (n + 2 + j.1 - s.1) (by omega) a
  have hlast : (Fin.last (n + 1) : Fin (n + 2)) =
      ⟨n + 2 + j.1 - s.1 + (s.1 - j.1 - 1), by omega⟩ := by
    ext
    simp only [Fin.val_last]
    omega
  rw [hlast, h2, ← cycTuplePow_add]
  have hsum : j.1 + (s.1 - j.1 - 1) = s.1 - 1 := by omega
  rw [hsum]

private lemma hoch_norm_eq_norm_bar {n : ℕ} (f : Cochain k A n) (a : Fin (n + 2) → A) :
    hochCoboundary (normOp f) a = normOp (barCoboundary f) a := by
  have hL : hochCoboundary (normOp f) a =
      ∑ p : Fin (n + 2) × Fin (n + 1),
        signPow k (p.1.1 + p.2.1 * n) * f (cycTuplePow p.2.1 (faceTuple p.1 a)) := by
    unfold hochCoboundary normOp
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [cycOpPow_eq, ← mul_assoc, ← signPow_add]
  have hR : normOp (barCoboundary f) a =
      ∑ p : Fin (n + 2) × Fin (n + 1),
        signPow k (p.1.1 * (n + 1) + p.2.1) *
          f (faceTuple ⟨p.2.1, by omega⟩ (cycTuplePow p.1.1 a)) := by
    unfold normOp barCoboundary
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [cycOpPow_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ← signPow_add]
  rw [hL, hR]
  symm
  refine Finset.sum_bij
    (fun p _ =>
      if h : p.1.1 ≤ p.2.1 then
        (⟨p.2.1 - p.1.1, by omega⟩, ⟨p.1.1, by omega⟩)
      else
        (⟨n + 2 + p.2.1 - p.1.1, by omega⟩, ⟨p.1.1 - 1, by omega⟩))
    (fun _ _ => Finset.mem_univ _)
    ?_ ?_ ?_
  · rintro ⟨s₁, j₁⟩ _ ⟨s₂, j₂⟩ _ heq
    dsimp only at heq
    split_ifs at heq with h1 h2 h2
    · have hs : s₁.1 = s₂.1 := congrArg (fun x => x.2.1) heq
      have hi : j₁.1 - s₁.1 = j₂.1 - s₂.1 := congrArg (fun x => x.1.1) heq
      have hs' : s₁ = s₂ := Fin.ext hs
      subst hs'
      have hj' : j₁ = j₂ := Fin.ext (by omega)
      subst hj'
      rfl
    · have hs : s₁.1 = s₂.1 - 1 := congrArg (fun x => x.2.1) heq
      have hi : j₁.1 - s₁.1 = n + 2 + j₂.1 - s₂.1 := congrArg (fun x => x.1.1) heq
      omega
    · have hs : s₁.1 - 1 = s₂.1 := congrArg (fun x => x.2.1) heq
      have hi : n + 2 + j₁.1 - s₁.1 = j₂.1 - s₂.1 := congrArg (fun x => x.1.1) heq
      omega
    · have hs : s₁.1 - 1 = s₂.1 - 1 := congrArg (fun x => x.2.1) heq
      have hi : n + 2 + j₁.1 - s₁.1 = n + 2 + j₂.1 - s₂.1 := congrArg (fun x => x.1.1) heq
      have hs' : s₁ = s₂ := Fin.ext (by omega)
      subst hs'
      have hj' : j₁ = j₂ := Fin.ext (by omega)
      subst hj'
      rfl
  · rintro ⟨i, r⟩ _
    by_cases hir : i.1 + r.1 ≤ n
    · refine ⟨(⟨r.1, by omega⟩, ⟨i.1 + r.1, by omega⟩), Finset.mem_univ _, ?_⟩
      have hle : r.1 ≤ i.1 + r.1 := by omega
      simp only [hle, ↓reduceDIte]
      ext <;> simp
    · refine ⟨(⟨r.1 + 1, by omega⟩, ⟨i.1 + r.1 - (n + 1), by omega⟩), Finset.mem_univ _, ?_⟩
      have hnle : ¬ r.1 + 1 ≤ i.1 + r.1 - (n + 1) := by omega
      simp only [hnle, ↓reduceDIte]
      ext
      · dsimp only; omega
      · dsimp only; omega
  · rintro ⟨s, j⟩ _
    dsimp only
    split_ifs with hle
    · congr 1
      · apply signPow_eq_of_even_diff
        have h1 : s.1 * (n + 1) + j.1 = (j.1 - s.1 + s.1 * n) + 2 * s.1 := by
          rw [Nat.mul_succ]; omega
        rw [h1, Nat.add_mul_mod_self_left]
      · congr 1
        have h := faceTuple_cycTuplePow_add (n := n) s.1 (j.1 - s.1) (by omega) a
        have hidx : (⟨j.1, by omega⟩ : Fin (n + 2)) = ⟨j.1 - s.1 + s.1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx, h]
    · congr 1
      · apply signPow_eq_of_even_diff
        have h1 : s.1 * (n + 1) + j.1 =
            (n + 2 + j.1 - s.1 + (s.1 - 1) * n) + 2 * (s.1 - 1) := by
          have hs1 : 1 ≤ s.1 := by omega
          have hmul : (s.1 - 1) * n + n = s.1 * n := by
            rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hs1]
          rw [Nat.mul_succ]
          omega
        rw [h1, Nat.add_mul_mod_self_left]
      · congr 1
        exact faceTuple_cycTuplePow_wrap s j (by omega) a

/-! ### Identity 3.4: `b (b f) = 0` -/

private lemma faceTuple_faceTuple {n : ℕ} (i : Fin (n + 3)) (j : Fin (n + 2))
    (hij : i.1 ≤ j.1) (a : Fin (n + 3) → A) :
    faceTuple j (faceTuple i a) =
      faceTuple ⟨i.1, by omega⟩ (faceTuple ⟨j.1 + 1, by omega⟩ a) := by
  funext m
  by_cases hjn : j.1 ≤ n
  · unfold faceTuple
    have hi1 : i.1 ≤ n + 1 := by omega
    have hi2 : i.1 ≤ n := by omega
    have hj2 : j.1 + 1 ≤ n + 1 := by omega
    simp only [hjn, hi1, hi2, hj2, ↓reduceDIte]
    by_cases hmi : m.1 < i.1
    · have hmj : m.1 < j.1 := by omega
      have hmj2 : m.1 < j.1 + 1 := by omega
      simp only [hmi, hmj, hmj2, ↓reduceIte]
    · by_cases hmei : m.1 = i.1
      · by_cases heij : i.1 = j.1
        · have hlti : ¬ j.1 < j.1 := Nat.lt_irrefl _
          have hlti2 : ¬ j.1 + 1 < j.1 := by omega
          have hneqi2 : j.1 + 1 ≠ j.1 := by omega
          have hltj : j.1 < j.1 + 1 := Nat.lt_succ_self _
          have hlt1 : ¬ j.1 + 1 < j.1 + 1 := Nat.lt_irrefl _
          simp only [hmei, heij, hlti, hlti2, hneqi2, hltj, hlt1, ↓reduceIte, mul_assoc]
        · have hltj : i.1 < j.1 := by omega
          have hltj1 : i.1 < j.1 + 1 := by omega
          have hltj2 : i.1 + 1 < j.1 + 1 := by omega
          have hlti : ¬ i.1 < i.1 := Nat.lt_irrefl _
          simp only [hmei, hltj, hltj1, hltj2, hlti, ↓reduceIte]
      · by_cases hmj : m.1 < j.1
        · have hmj2 : m.1 + 1 < j.1 + 1 := by omega
          simp only [hmi, hmei, hmj, hmj2, ↓reduceIte]
        · by_cases hmej : m.1 = j.1
          · have hlti : ¬ j.1 < i.1 := by omega
            have hneqi : j.1 ≠ i.1 := by omega
            have hlti2 : ¬ j.1 + 1 < i.1 := by omega
            have hneqi2 : j.1 + 1 ≠ i.1 := by omega
            have hltj : ¬ j.1 < j.1 := Nat.lt_irrefl _
            have hltj2 : ¬ j.1 + 1 < j.1 + 1 := Nat.lt_irrefl _
            simp only [hmej, hlti, hneqi, hlti2, hneqi2, hltj, hltj2, ↓reduceIte]
          · have hlti : ¬ m.1 + 1 < i.1 := by omega
            have hneqi : m.1 + 1 ≠ i.1 := by omega
            have hltj2 : ¬ m.1 + 1 < j.1 + 1 := by omega
            have hneqj2 : m.1 + 1 ≠ j.1 + 1 := by omega
            simp only [hmi, hmei, hmj, hmej, hlti, hneqi, hltj2, hneqj2, ↓reduceIte]
  · have hjeq : j.1 = n + 1 := by omega
    unfold faceTuple
    have hi1 : i.1 ≤ n + 1 := by omega
    have hnj2 : ¬ j.1 + 1 ≤ n + 1 := by omega
    simp only [hjn, hi1, hnj2, ↓reduceDIte]
    by_cases hi0 : i.1 = 0
    · have hi2 : 0 ≤ n := Nat.zero_le n
      simp only [hi0, hi2, ↓reduceDIte]
      by_cases hm0 : m.1 = 0
      · have hne1 : ¬ n + 1 < 0 := Nat.not_lt_zero _
        have hne2 : n + 1 ≠ 0 := Nat.succ_ne_zero n
        have h10 : ¬ (1 : ℕ) = 0 := by omega
        simp only [hm0, Nat.lt_irrefl, hne1, hne2, h10, ↓reduceIte, mul_assoc]
      · have hne0 : ¬ m.1 < 0 := Nat.not_lt_zero _
        have hm1 : m.1 + 1 ≠ 0 := Nat.succ_ne_zero m.1
        simp only [hm0, hne0, hm1, ↓reduceIte]
    · by_cases hin : i.1 ≤ n
      · simp only [hin, ↓reduceDIte]
        by_cases hm0 : m.1 = 0
        · have h0i : 0 < i.1 := by omega
          have hni : ¬ n + 1 < i.1 := by omega
          have hnei : n + 1 ≠ i.1 := by omega
          simp only [hm0, h0i, hni, hnei, ↓reduceIte]
        · by_cases hmi : m.1 < i.1
          · simp only [hm0, hmi, ↓reduceIte]
          · by_cases hmei : m.1 = i.1
            · have hlti : ¬ i.1 < i.1 := Nat.lt_irrefl _
              have hi1ne : i.1 + 1 ≠ 0 := Nat.succ_ne_zero i.1
              simp only [hmei, hlti, hi0, hi1ne, ↓reduceIte]
            · have hm1ne : m.1 + 1 ≠ 0 := Nat.succ_ne_zero m.1
              simp only [hm0, hmi, hmei, hm1ne, ↓reduceIte]
      · have hieq : i.1 = n + 1 := by omega
        have hnn1 : ¬ n + 1 ≤ n := by omega
        simp only [hieq, hnn1, ↓reduceDIte]
        by_cases hm0 : m.1 = 0
        · have h0n : 0 < n + 1 := Nat.succ_pos n
          have hnn : ¬ n + 1 < n + 1 := Nat.lt_irrefl _
          have hn1ne : n + 1 ≠ 0 := Nat.succ_ne_zero n
          simp only [hm0, h0n, hnn, hn1ne, ↓reduceIte, mul_assoc]
        · have hmn : m.1 < n + 1 := by omega
          simp only [hm0, hmn, ↓reduceIte]

private lemma hoch_hoch {n : ℕ} (f : Cochain k A n) (a : Fin (n + 3) → A) :
    hochCoboundary (hochCoboundary f) a = 0 := by
  have hsum : hochCoboundary (hochCoboundary f) a =
      ∑ p : Fin (n + 3) × Fin (n + 2),
        signPow k (p.1.1 + p.2.1) * f (faceTuple p.2 (faceTuple p.1 a)) := by
    unfold hochCoboundary
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ← signPow_add]
  rw [hsum, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun p : Fin (n + 3) × Fin (n + 2) => p.1.1 ≤ p.2.1)]
  have hcancel :
      ∑ p ∈ Finset.univ.filter (fun p : Fin (n + 3) × Fin (n + 2) => ¬ p.1.1 ≤ p.2.1),
        signPow k (p.1.1 + p.2.1) * f (faceTuple p.2 (faceTuple p.1 a)) =
      -(∑ p ∈ Finset.univ.filter (fun p : Fin (n + 3) × Fin (n + 2) => p.1.1 ≤ p.2.1),
        signPow k (p.1.1 + p.2.1) * f (faceTuple p.2 (faceTuple p.1 a))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun p hp =>
        have h : p.2.1 < p.1.1 := Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2
        (⟨p.2.1, by omega⟩, ⟨p.1.1 - 1, by omega⟩))
      ?_ ?_ ?_ ?_
    · intro p hp
      have h : p.2.1 < p.1.1 := Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only
      omega
    · rintro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ heq
      have h₁ : j₁.1 < i₁.1 := Nat.lt_of_not_ge (Finset.mem_filter.mp hp₁).2
      have h₂ : j₂.1 < i₂.1 := Nat.lt_of_not_ge (Finset.mem_filter.mp hp₂).2
      have hj : j₁.1 = j₂.1 := congrArg (fun x => x.1.1) heq
      have hi : i₁.1 - 1 = i₂.1 - 1 := congrArg (fun x => x.2.1) heq
      have hj' : j₁ = j₂ := Fin.ext hj
      have hi' : i₁ = i₂ := Fin.ext (by omega)
      subst hj'
      subst hi'
      rfl
    · rintro ⟨i, j⟩ hp
      have hij : i.1 ≤ j.1 := (Finset.mem_filter.mp hp).2
      refine ⟨(⟨j.1 + 1, by omega⟩, ⟨i.1, by omega⟩), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only
        omega
      · ext <;> simp
    · rintro ⟨i, j⟩ hp
      have hji : j.1 < i.1 := Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2
      dsimp only
      rw [← neg_mul]
      have hsign : signPow k (i.1 + j.1) = -signPow k (j.1 + (i.1 - 1)) := by
        apply signPow_neg_of_odd_diff
        omega
      have hface := faceTuple_faceTuple (⟨j.1, by omega⟩ : Fin (n + 3))
          (⟨i.1 - 1, by omega⟩ : Fin (n + 2)) (by dsimp only; omega) a
      have hj_eq : (⟨j.1, by omega⟩ : Fin (n + 2)) = j := Fin.ext rfl
      have hi_eq : (⟨i.1 - 1 + 1, by omega⟩ : Fin (n + 3)) = i := Fin.ext (by dsimp only; omega)
      rw [hj_eq, hi_eq] at hface
      rw [hsign, hface]
  rw [hcancel, add_neg_cancel]

/-! ### Identity 3.5 & 3.6: `B (B f) = 0` and `b (B f) + B (b f) = 0` -/

private lemma connesB_connesB {n : ℕ} (f : Cochain k A (n + 2)) (a : Fin (n + 1) → A) :
    connesB (connesB f) a = 0 := by
  unfold connesB
  have hzero : (fun x : Fin (n + 2) → A =>
      normOp (extraDeg (fun y => f y - cycOp f y)) x -
        cycOp (normOp (extraDeg (fun y => f y - cycOp f y))) x) =
      (fun _ => (0 : k)) := by
    funext x
    exact one_sub_cyc_norm _ x
  rw [hzero]
  exact normOp_zero a

private lemma hoch_connesB_anticomm {n : ℕ} (f : Cochain k A (n + 1)) (a : Fin (n + 2) → A) :
    hochCoboundary (connesB f) a + connesB (hochCoboundary f) a = 0 := by
  let g : Cochain k A (n + 1) := fun x => f x - cycOp f x
  have h1 : hochCoboundary (connesB f) a = normOp (barCoboundary (extraDeg g)) a :=
    hoch_norm_eq_norm_bar (extraDeg g) a
  have h2 : connesB (hochCoboundary f) a = normOp (extraDeg (barCoboundary g)) a := by
    unfold connesB
    have heq : (fun x : Fin (n + 3) → A =>
        hochCoboundary f x - cycOp (hochCoboundary f) x) = barCoboundary g := by
      funext x
      exact one_sub_cyc_hoch f x
    rw [heq]
  rw [h1, h2, ← normOp_add]
  have hhom : (fun x : Fin (n + 2) → A =>
      barCoboundary (extraDeg g) x + extraDeg (barCoboundary g) x) = g := by
    funext x
    exact bar_extraDeg_homotopy g x
  rw [hhom]
  exact norm_one_sub_cyc f a

end Part3Ring

end OMA.P_mo_251944

/-- Complete proof of `OMA.S_mo_251944.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_251944.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ _
    exact ⟨OMA.P_mo_251944.truncPoly2_not_frobenius, OMA.P_mo_251944.truncPoly2_no_bv⟩
  · intro k _
    exact ⟨OMA.P_mo_251944.dualNum_trace_symm,
      OMA.P_mo_251944.dualNum_trace_nondeg,
      OMA.P_mo_251944.dualNum_bv⟩
  · intro k A _ _ n
    exact ⟨OMA.P_mo_251944.bar_extraDeg_homotopy,
      fun f a => ⟨OMA.P_mo_251944.one_sub_cyc_norm f a, OMA.P_mo_251944.norm_one_sub_cyc f a⟩,
      fun f a => ⟨OMA.P_mo_251944.one_sub_cyc_hoch f a, OMA.P_mo_251944.hoch_norm_eq_norm_bar f a⟩,
      OMA.P_mo_251944.hoch_hoch,
      OMA.P_mo_251944.connesB_connesB,
      OMA.P_mo_251944.hoch_connesB_anticomm⟩
