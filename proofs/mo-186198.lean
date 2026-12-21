import OMAStatements.S_mo_186198
import Mathlib

-- Problem: mo-186198
-- Upstream: https://mathoverflow.net/questions/186198
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_186198

theorem OMA.aux_sum_congr (n : Nat) (f g : Nat → Int) (h : ∀ t, t < n → f t = g t) :
    intSum n f = intSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [intSum]
    rw [ih (fun t ht => h t (by omega)), h n (by omega)]

theorem OMA.aux_sum_zero (n : Nat) (f : Nat → Int) (h : ∀ t, t < n → f t = 0) :
    intSum n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [intSum]
    rw [ih (fun t ht => h t (by omega)), h n (by omega)]; rfl

theorem OMA.aux_sum_single (n k : Nat) (f : Nat → Int) (h : ∀ t, t ≠ k → f t = 0) :
    intSum n f = if k < n then f k else 0 := by
  induction n with
  | zero => simp [intSum]
  | succ n ih =>
    simp only [intSum]
    rw [ih]
    by_cases h1 : k < n
    · rw [if_pos h1, if_pos (by omega), h n (by omega)]; omega
    · by_cases h2 : k = n
      · subst h2; simp
      · rw [if_neg h1, if_neg (by omega), h n (by omega)]; rfl

theorem OMA.aux_sum_low (a n : Nat) (f : Nat → Int) (h : ∀ t, t < a → f t = 0) :
    intSum (n + a) f = intSum n (fun t => f (t + a)) := by
  induction n with
  | zero => rw [Nat.zero_add]; exact OMA.aux_sum_zero a f h
  | succ n ih =>
    rw [show n + 1 + a = (n + a) + 1 by omega]
    simp only [intSum]
    rw [ih]

theorem OMA.aux_sum_high (b n : Nat) (f : Nat → Int) (h : ∀ t, n ≤ t → t < n + b → f t = 0) :
    intSum (n + b) f = intSum n f := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [show n + (b + 1) = (n + b) + 1 by omega]
    simp only [intSum]
    rw [ih (fun t h1 h2 => h t h1 (by omega)), h _ (by omega) (by omega)]; omega

theorem OMA.aux_mul_shift (a b : Nat) (p q : Poly2) (i j : Nat) :
    polyMul (mulXpow a p) (mulXpow b q) (i + (a + b)) j = polyMul p q i j := by
  unfold polyMul
  rw [show i + (a + b) + 1 = ((i + 1) + b) + a by omega]
  rw [OMA.aux_sum_low]
  · rw [OMA.aux_sum_high]
    · apply OMA.aux_sum_congr
      intro t ht
      apply OMA.aux_sum_congr
      intro v _
      simp only [mulXpow]
      rw [if_pos (by omega), if_pos (by omega), show t + a - a = t by omega,
        show i + (a + b) - (t + a) - b = i - t by omega]
    · intro t ht ht2
      apply OMA.aux_sum_zero
      intro v _
      simp only [mulXpow]
      rw [if_neg (show ¬ b ≤ i + (a + b) - (t + a) by omega), Int.mul_zero]
  · intro t ht
    apply OMA.aux_sum_zero
    intro v _
    simp only [mulXpow]
    rw [if_neg (by omega), Int.zero_mul]

theorem OMA.aux_range (n : Nat) (f : Nat → Poly2) (i j : Nat) :
    polySumRange n f i j = intSum n (fun t => f t i j) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [polySumRange, polyAdd, intSum, ih]

theorem OMA.aux_mat_shift {m k n : Nat} (a b : Nat) (A A' : Fin m → Fin k → Poly2)
    (B B' : Fin k → Fin n → Poly2) (C : Fin m → Fin n → Poly2)
    (hA : ∀ i j, mulXpow a (A i j) = A' i j) (hB : ∀ i j, mulXpow b (B i j) = B' i j)
    (h : polyMatMul A' B' = fun i j => mulXpow (a + b) (C i j)) :
    polyMatMul A B = C := by
  funext r s i j
  have h1 := congrFun (congrFun (congrFun (congrFun h r) s) (i + (a + b))) j
  have h2 : mulXpow (a + b) (C r s) (i + (a + b)) j = C r s i j := by
    simp only [mulXpow]
    rw [if_pos (by omega), show i + (a + b) - (a + b) = i by omega]
  rw [← h2, ← h1]
  unfold polyMatMul
  rw [OMA.aux_range, OMA.aux_range]
  apply OMA.aux_sum_congr
  intro t ht
  simp only [dif_pos ht]
  rw [← hA, ← hB, OMA.aux_mul_shift]

theorem OMA.aux_cancel (a : Nat) (p q : Poly2) (h : mulXpow a p = mulXpow a q) : p = q := by
  funext i j
  have h1 := congrFun (congrFun h (i + a)) j
  simp only [mulXpow] at h1
  rw [if_pos (by omega), if_pos (by omega), show i + a - a = i by omega] at h1
  exact h1

theorem OMA.aux_hartogs (p q : Poly2) (a b : Nat) (hp : IsPoly2 p)
    (h : mulYpow b p = mulXpow a q) :
    IsPoly2 (fun i j => p (i + a) j) ∧ mulXpow a (fun i j => p (i + a) j) = p ∧
      mulYpow b (fun i j => p (i + a) j) = q := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨d, hd⟩ := hp
    exact ⟨d, fun i j hij => hd _ _ (by omega)⟩
  · funext i j
    simp only [mulXpow]
    by_cases hi : a ≤ i
    · rw [if_pos hi, show i - a + a = i by omega]
    · rw [if_neg hi]
      have h1 := congrFun (congrFun h i) (j + b)
      simp only [mulXpow, mulYpow] at h1
      rw [if_pos (by omega), if_neg hi, show j + b - b = j by omega] at h1
      exact h1.symm
  · funext i j
    have h1 := congrFun (congrFun h (i + a)) j
    simp only [mulXpow, mulYpow] at h1 ⊢
    rw [if_pos (show a ≤ i + a by omega), show i + a - a = i by omega] at h1
    exact h1

theorem OMA.aux_delta (a b : Nat) (c : Int) (p q : Poly2)
    (hp : ∀ i j, p i j = if i = a ∧ j = b then c else 0) (i j : Nat) :
    polyMul p q i j = if a ≤ i ∧ b ≤ j then c * q (i - a) (j - b) else 0 := by
  unfold polyMul
  rw [OMA.aux_sum_single (i + 1) a]
  · rw [OMA.aux_sum_single (j + 1) b]
    · have h0 : p a b = c := by rw [hp, if_pos ⟨rfl, rfl⟩]
      rw [h0]
      by_cases h1 : a ≤ i
      · by_cases h2 : b ≤ j
        · rw [if_pos (by omega), if_pos (by omega), if_pos ⟨h1, h2⟩]
        · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]
      · rw [if_neg (by omega), if_neg (by omega)]
    · intro t ht
      rw [hp, if_neg (by omega), Int.zero_mul]
  · intro t ht
    apply OMA.aux_sum_zero
    intro v _
    rw [hp, if_neg (by omega), Int.zero_mul]

theorem OMA.aux_X (q : Poly2) (i j : Nat) :
    polyMul polyX q i j = if 1 ≤ i ∧ 0 ≤ j then 1 * q (i - 1) (j - 0) else 0 :=
  OMA.aux_delta 1 0 1 _ q (fun _ _ => rfl) i j
theorem OMA.aux_Y (q : Poly2) (i j : Nat) :
    polyMul polyY q i j = if 0 ≤ i ∧ 1 ≤ j then 1 * q (i - 0) (j - 1) else 0 :=
  OMA.aux_delta 0 1 1 _ q (fun _ _ => rfl) i j
theorem OMA.aux_1 (q : Poly2) (i j : Nat) :
    polyMul polyOne q i j = if 0 ≤ i ∧ 0 ≤ j then 1 * q (i - 0) (j - 0) else 0 :=
  OMA.aux_delta 0 0 1 _ q (fun _ _ => rfl) i j
theorem OMA.aux_0 (q : Poly2) (i j : Nat) :
    polyMul polyZero q i j = if 0 ≤ i ∧ 0 ≤ j then 0 * q (i - 0) (j - 0) else 0 :=
  OMA.aux_delta 0 0 0 _ q (fun _ _ => by simp [polyZero]) i j
theorem OMA.aux_nY (q : Poly2) (i j : Nat) :
    polyMul (polyNeg polyY) q i j = if 0 ≤ i ∧ 1 ≤ j then (-1) * q (i - 0) (j - 1) else 0 :=
  OMA.aux_delta 0 1 (-1) _ q (fun i j => by simp only [polyNeg, polyY]; split <;> rfl) i j
theorem OMA.aux_n1 (q : Poly2) (i j : Nat) :
    polyMul (polyNeg polyOne) q i j = if 0 ≤ i ∧ 0 ≤ j then (-1) * q (i - 0) (j - 0) else 0 :=
  OMA.aux_delta 0 0 (-1) _ q (fun i j => by simp only [polyNeg, polyOne]; split <;> rfl) i j

theorem OMA.aux_mat1 {m n : Nat} (A : Fin m → Fin 1 → Poly2) (B : Fin 1 → Fin n → Poly2)
    (i : Fin m) (j : Fin n) (u v : Nat) :
    polyMatMul A B i j u v = polyMul (A i 0) (B 0 j) u v := by
  show 0 + polyMul (A i 0) (B 0 j) u v = _
  omega

theorem OMA.aux_mat2 {m n : Nat} (A : Fin m → Fin 2 → Poly2) (B : Fin 2 → Fin n → Poly2)
    (i : Fin m) (j : Fin n) (u v : Nat) :
    polyMatMul A B i j u v = polyMul (A i 0) (B 0 j) u v + polyMul (A i 1) (B 1 j) u v := by
  show 0 + polyMul (A i 0) (B 0 j) u v + polyMul (A i 1) (B 1 j) u v = _
  omega

theorem OMA.d2_0 (j : Fin 1) : koszulD2 0 j = polyNeg polyY := rfl
theorem OMA.d2_1 (j : Fin 1) : koszulD2 1 j = polyX := rfl
theorem OMA.d1_0 (j : Fin 1) : koszulD1 j 0 = polyX := rfl
theorem OMA.d1_1 (j : Fin 1) : koszulD1 j 1 = polyY := rfl
theorem OMA.hx0_0 (j : Fin 1) : koszulHx0 0 j = polyOne := rfl
theorem OMA.hx0_1 (j : Fin 1) : koszulHx0 1 j = polyZero := rfl
theorem OMA.hx1_0 (j : Fin 1) : koszulHx1 j 0 = polyZero := rfl
theorem OMA.hx1_1 (j : Fin 1) : koszulHx1 j 1 = polyOne := rfl
theorem OMA.hy0_0 (j : Fin 1) : koszulHy0 0 j = polyZero := rfl
theorem OMA.hy0_1 (j : Fin 1) : koszulHy0 1 j = polyOne := rfl
theorem OMA.hy1_0 (j : Fin 1) : koszulHy1 j 0 = polyNeg polyOne := rfl
theorem OMA.hy1_1 (j : Fin 1) : koszulHy1 j 1 = polyZero := rfl
theorem OMA.id1 (i j : Fin 1) : polyMatId 1 i j = polyOne := by
  have : i = j := by omega
  simp [polyMatId, this]
theorem OMA.id00 : polyMatId 2 0 0 = polyOne := rfl
theorem OMA.id01 : polyMatId 2 0 1 = polyZero := rfl
theorem OMA.id10 : polyMatId 2 1 0 = polyZero := rfl
theorem OMA.id11 : polyMatId 2 1 1 = polyOne := rfl

theorem OMA.aux_dd : polyMatMul koszulD1 koszulD2 = (fun _ _ => polyZero) := by
  funext i j u v
  simp only [OMA.aux_mat2, OMA.d1_0, OMA.d1_1, OMA.d2_0, OMA.d2_1, OMA.aux_X, OMA.aux_Y]
  simp only [polyNeg, polyX, polyY, polyZero]
  grind

theorem OMA.aux_fin2 (P : Fin 2 → Prop) (h0 : P 0) (h1 : P 1) : ∀ i, P i := by
  intro i
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1

theorem OMA.aux_sym (L : Nat) (F : StrictlyPerfectComplex L) : F.d0 = F.d1 := by
  funext k i j
  obtain ⟨a, ha⟩ := F.glue k i j
  exact OMA.aux_cancel a _ _ ha

theorem OMA.aux_fib (L : Nat) (F : StrictlyPerfectComplex L) : fiberAt0_1 F = fiberAt0_2 F := by
  unfold fiberAt0_1 fiberAt0_2
  rw [OMA.aux_sym]

def OMA.kRk : Fin 3 → Nat
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1

def OMA.kD : ∀ k : Fin 2, Fin (OMA.kRk k.succ) → Fin (OMA.kRk k.castSucc) → Poly2
  | ⟨0, _⟩ => koszulD2
  | ⟨1, _⟩ => koszulD1

theorem OMA.kComp : ∀ (k : Fin 2) (hk : k.val + 1 < 2)
    (i : Fin (OMA.kRk ⟨k.val + 2, Nat.succ_lt_succ hk⟩)) (j : Fin (OMA.kRk k.castSucc)),
    polyMatMul (OMA.kD ⟨k.val + 1, hk⟩) (OMA.kD k) i j = polyZero
  | ⟨0, _⟩, _, i, j => congrFun (congrFun OMA.aux_dd i) j
  | ⟨1, _⟩, hk, _, _ => absurd (show 1 + 1 < 2 from hk) (by decide)

def OMA.kF : StrictlyPerfectComplex 2 where
  rk := OMA.kRk
  d0 := OMA.kD
  d1 := OMA.kD
  glue := fun _ _ _ => ⟨0, rfl⟩
  comp0 := OMA.kComp
  comp1 := OMA.kComp

theorem OMA.ev2 : ∀ i j, eval0 (koszulD2 i j) = 0 :=
  OMA.aux_fin2 _ (fun _ => rfl) (fun _ => rfl)
theorem OMA.ev1 : ∀ i j, eval0 (koszulD1 i j) = 0 :=
  fun _ => OMA.aux_fin2 _ rfl rfl

theorem OMA.aux_neg (matRank : ∀ {m n : Nat}, (Fin m → Fin n → Int) → Nat)
    (b1 b2 : Nat × Nat × Nat) (h : RealizesFiberBetti matRank b1 b2) : b1 = b2 := by
  obtain ⟨F, h1, h2⟩ := h
  rw [OMA.aux_fib] at h1
  exact h1.symm.trans h2

theorem OMA.solution : type_of% @OMA.S_mo_186198.main := by
  refine ⟨?_, ?_, ?_, ⟨OMA.aux_dd, ?_, ?_, ?_, ?_, ?_, ?_, OMA.ev2, OMA.ev1⟩, ?_⟩
  · intro p q a b hp _ h
    obtain ⟨h1, h2, h3⟩ := OMA.aux_hartogs p q a b hp h
    exact ⟨_, h1, h2, h3, fun h' h4 _ => OMA.aux_cancel a _ _ (h4.trans h2.symm)⟩
  · intro r B
    have hG := fun i j => OMA.aux_hartogs _ _ _ _ (B.Gx_poly i j) (B.agree i j)
    have hI := fun i j => OMA.aux_hartogs _ _ _ _ (B.invGx_poly i j) (B.invAgree i j)
    exact ⟨fun i j u v => B.Gx i j (u + B.ax) v, fun i j u v => B.invGx i j (u + B.invAx) v,
      fun i j => ⟨(hG i j).1, (hI i j).1⟩, fun i j => (hG i j).2, fun i j => (hI i j).2,
      OMA.aux_mat_shift _ _ _ _ _ _ _ (fun i j => (hG i j).2.1) (fun i j => (hI i j).2.1) B.mulInv,
      OMA.aux_mat_shift _ _ _ _ _ _ _ (fun i j => (hI i j).2.1) (fun i j => (hG i j).2.1) B.invMul⟩
  · intro L F
    exact ⟨OMA.aux_sym L F, OMA.aux_fib L F, fun Φ => congrArg Φ (OMA.aux_fib L F)⟩
  · funext i j u v
    simp only [OMA.aux_mat2, OMA.d1_0, OMA.d1_1, OMA.hx0_0, OMA.hx0_1, OMA.aux_X, OMA.aux_Y, OMA.id1]
    simp only [mulXpow, polyOne, polyZero]
    grind
  · funext i j u v
    revert i j
    refine OMA.aux_fin2 _ (OMA.aux_fin2 _ ?_ ?_) (OMA.aux_fin2 _ ?_ ?_) <;>
    simp only [polyAdd, OMA.aux_mat1, OMA.d1_0, OMA.d1_1, OMA.d2_0, OMA.d2_1, OMA.hx0_0, OMA.hx0_1,
      OMA.hx1_0, OMA.hx1_1, OMA.aux_X, OMA.aux_nY, OMA.aux_1, OMA.aux_0,
      OMA.id00, OMA.id01, OMA.id10, OMA.id11] <;>
    simp only [mulXpow, polyOne, polyZero, polyX, polyY] <;>
    grind
  · funext i j u v
    simp only [OMA.aux_mat2, OMA.d2_0, OMA.d2_1, OMA.hx1_0, OMA.hx1_1, OMA.aux_1, OMA.aux_0, OMA.id1]
    simp only [mulXpow, polyOne, polyX]
    grind
  · funext i j u v
    simp only [OMA.aux_mat2, OMA.d1_0, OMA.d1_1, OMA.hy0_0, OMA.hy0_1, OMA.aux_X, OMA.aux_Y, OMA.id1]
    simp only [mulYpow, polyOne, polyZero]
    grind
  · funext i j u v
    revert i j
    refine OMA.aux_fin2 _ (OMA.aux_fin2 _ ?_ ?_) (OMA.aux_fin2 _ ?_ ?_) <;>
    simp only [polyAdd, OMA.aux_mat1, OMA.d1_0, OMA.d1_1, OMA.d2_0, OMA.d2_1, OMA.hy0_0, OMA.hy0_1,
      OMA.hy1_0, OMA.hy1_1, OMA.aux_X, OMA.aux_nY, OMA.aux_1, OMA.aux_0,
      OMA.id00, OMA.id01, OMA.id10, OMA.id11] <;>
    simp only [mulYpow, polyNeg, polyOne, polyZero, polyX, polyY] <;>
    grind
  · funext i j u v
    simp only [OMA.aux_mat2, OMA.d2_0, OMA.d2_1, OMA.hy1_0, OMA.hy1_1, OMA.aux_n1, OMA.aux_0, OMA.id1]
    simp only [mulYpow, polyNeg, polyOne, polyY]
    grind
  · intro matRank hz
    refine ⟨by decide, fun h => ?_, ?_, fun h => ?_, rfl⟩
    · exact absurd (OMA.aux_neg matRank _ _ h) (by decide)
    · have e0 : matRank (fiberAt0_1 OMA.kF ⟨0, by decide⟩) = 0 := hz _ OMA.ev2
      have e1 : matRank (fiberAt0_1 OMA.kF ⟨1, by decide⟩) = 0 := hz _ OMA.ev1
      have e2 : matRank (fiberAt0_2 OMA.kF ⟨0, by decide⟩) = 0 := hz _ OMA.ev2
      have e3 : matRank (fiberAt0_2 OMA.kF ⟨1, by decide⟩) = 0 := hz _ OMA.ev1
      refine ⟨OMA.kF, ?_, ?_⟩
      · simp only [e0, e1]; rfl
      · simp only [e2, e3]; rfl
    · exact absurd (OMA.aux_neg matRank _ _ h) (by decide)
