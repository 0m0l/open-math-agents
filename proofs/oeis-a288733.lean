import OMAStatements.S_oeis_a288733

-- Credit: @agchua. After four steps each segment splits into two.
namespace Golf288733
open OMA.S_oeis_a288733

def A : ℕ → List Bool
  | 0 => [false, false]
  | m + 1 => true :: true :: false :: A m

def B (m : ℕ) := true :: false :: A m
def C (m : ℕ) := false :: A (m + 1)
def D (m : ℕ) := false :: B (m + 1)

lemma sa (m : ℕ) (r : List Bool) : step (A m ++ r) = B m ++ step r := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change true :: false :: true :: step (A m ++ r) = _
    rw [ih]
    rfl

lemma sb (m : ℕ) (r : List Bool) : step (B m ++ r) = C m ++ step r := by
  change false :: true :: step (A m ++ r) = _
  rw [sa]
  rfl

lemma sc (m : ℕ) (r : List Bool) : step (C m ++ r) = D m ++ step r := by
  change false :: true :: false :: true :: step (A m ++ r) = _
  rw [sa]
  rfl

def dbl : List ℕ → List ℕ
  | [] => []
  | m :: l => 0 :: (m + 2) :: dbl l

lemma sd (m : ℕ) (r : List Bool) :
    step (D m ++ r) = A 0 ++ (A (m + 2) ++ step r) := by
  change false :: false :: true :: true :: false :: true :: step (A m ++ r) = _
  rw [sa]
  rfl

lemma liftStep {f g : ℕ → List Bool}
    (h : ∀ m r, step (f m ++ r) = g m ++ step r) (l : List ℕ) :
    step (l.flatMap f) = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons m l ih => simp only [List.flatMap_cons, h, ih]

lemma splitStep (l : List ℕ) : step (l.flatMap D) = (dbl l).flatMap A := by
  induction l with
  | nil => rfl
  | cons m l ih => simp only [List.flatMap_cons, dbl, sd, ih]

lemma size (l : List ℕ) :
    (l.flatMap B).length = (l.flatMap A).length + 2 * l.length ∧
    (l.flatMap C).length = (l.flatMap B).length + 2 * l.length ∧
    (l.flatMap D).length = (l.flatMap C).length + 2 * l.length ∧
    ((dbl l).flatMap A).length = (l.flatMap D).length + 2 * l.length ∧
    (dbl l).length = 2 * l.length := by
  induction l with
  | nil => decide
  | cons m l ih =>
    simp only [dbl, List.flatMap_cons, List.length_append, List.length_cons, B, C, D,
      A, List.length_nil] at *
    omega

lemma blocks (k : ℕ) : ∃ l : List ℕ, l.length = 2 ^ k ∧ w (4 * k) = l.flatMap A := by
  induction k with
  | zero => exact ⟨[0], rfl, rfl⟩
  | succ k ih =>
    obtain ⟨l, hl, hw⟩ := ih
    refine ⟨dbl l, ?_, ?_⟩
    · rw [(size l).2.2.2.2, hl, pow_succ, Nat.mul_comm]
    · rw [Nat.mul_succ]
      simp only [w, hw, liftStep sa, liftStep sb, liftStep sc, splitStep]

lemma growth (j : ℕ) : (w (j + 1)).length = (w j).length + 2 * 2 ^ (j / 4) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r : ℕ, r < 4 ∧ j = 4 * q + r :=
    ⟨j / 4, j % 4, Nat.mod_lt _ (by decide), (Nat.div_add_mod j 4).symm⟩
  obtain ⟨l, hl, hw⟩ := blocks q
  have hs := size l
  rw [show (4 * q + r) / 4 = q by omega, ← hl]
  interval_cases r <;>
    simp only [Nat.add_zero, w, hw, liftStep sa, liftStep sb, liftStep sc, splitStep] <;> omega

lemma lengths : ∀ n, ((w n).length : ℤ) = A288732 n
  | 0 | 1 | 2 | 3 | 4 => by decide
  | n + 5 => by
    rw [A288732, ← lengths (n + 4), ← lengths (n + 1), ← lengths n]
    have h := growth (n + 4)
    change (w (n + 5)).length = _ at h
    rw [show (n + 4) / 4 = n / 4 + 1 by omega, pow_succ] at h
    have := growth n
    omega

end Golf288733

theorem OMA.solution : type_of% @OMA.S_oeis_a288733.main := Golf288733.lengths
