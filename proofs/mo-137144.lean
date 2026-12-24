import OMAStatements.S_mo_137144
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_137144 Finset

namespace X148A

theorem aux00 (f g : ℕ → ℕ → Bool) : mulTwAux 0 0 f g = f 0 0 * g 0 0 := by
  rw [mulTwAux]; rfl
theorem auxX (m : ℕ) (f g : ℕ → ℕ → Bool) :
    mulTwAux 0 (m+1) f g = mulTwAux 0 m (shiftX f) g + mulTwAux 0 m f (shiftX g) := by
  rw [mulTwAux]; rfl
theorem auxY (n m : ℕ) (f g : ℕ → ℕ → Bool) :
    mulTwAux (n+1) m f g = mulTwAux n m (shiftY f) g + mulTwAux n m f (shiftY g)
      + mulTwAux n m (shiftX f) (shiftX g) := by
  rw [mulTwAux]; rfl

/-- binomial transform -/
def B (N : ℕ) (G : ℕ → ℕ → Bool) : Bool := ∑ i ∈ range (N+1), (N.choose i : Bool) * G i (N - i)

theorem B_add (N : ℕ) (G₁ G₂ : ℕ → ℕ → Bool) :
    B N (fun i k => G₁ i k + G₂ i k) = B N G₁ + B N G₂ := by
  simp [B, mul_add, sum_add_distrib]

theorem B_zero (G : ℕ → ℕ → Bool) : B 0 G = G 0 0 := by simp [B]

theorem B_succ (N : ℕ) (G : ℕ → ℕ → Bool) :
    B (N+1) G = B N (fun i k => G (i+1) k + G i (k+1)) := by
  simp only [B, mul_add, sum_add_distrib]
  rw [sum_range_succ']
  have h1 : ∀ i ∈ range (N+1), ((N+1).choose (i+1) : Bool) * G (i+1) (N + 1 - (i+1))
      = (N.choose i : Bool) * G (i+1) (N - i) + (N.choose (i+1) : Bool) * G (i+1) (N - i) := by
    intro i _
    rw [Nat.choose_succ_succ', Nat.cast_add, add_mul, Nat.add_sub_add_right]
  rw [sum_congr rfl h1, sum_add_distrib]
  have h2 : ∑ i ∈ range (N+1), (N.choose (i+1) : Bool) * G (i+1) (N - i) + G 0 (N+1)
      = ∑ i ∈ range (N+1), (N.choose i : Bool) * G i (N - i + 1) := by
    rw [sum_range_succ, Nat.choose_succ_self, sum_range_succ' (fun i => (N.choose i : Bool) * G i (N - i + 1))]
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
      Nat.sub_zero]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    congr 2
    omega
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
  rw [add_assoc, h2]

def Φ (f g : ℕ → ℕ → Bool) (m n : ℕ) : Bool :=
  B m (fun a b => B n (fun j N => B N (fun j' k => f (a + k) j * g (b + k) j')))

theorem Φ00 (f g : ℕ → ℕ → Bool) : Φ f g 0 0 = f 0 0 * g 0 0 := by
  simp [Φ, B_zero]

theorem ΦX (f g : ℕ → ℕ → Bool) (m : ℕ) :
    Φ f g (m+1) 0 = Φ (shiftX f) g m 0 + Φ f (shiftX g) m 0 := by
  rw [Φ, B_succ, B_add]
  simp only [Φ, B_zero, shiftX]

theorem ΦY (f g : ℕ → ℕ → Bool) (m n : ℕ) :
    Φ f g m (n+1) = Φ (shiftY f) g m n + Φ f (shiftY g) m n + Φ (shiftX f) (shiftX g) m n := by
  simp only [Φ, ← B_add]
  congr 1
  funext a b
  rw [B_succ]
  simp only [B_succ, B_add]
  simp only [shiftX, shiftY, add_assoc]

theorem aux_eq_Φ (n m : ℕ) (f g : ℕ → ℕ → Bool) : mulTwAux n m f g = Φ f g m n := by
  induction n generalizing m f g with
  | zero =>
    induction m generalizing f g with
    | zero => rw [aux00, Φ00]
    | succ m ih => rw [auxX, ΦX, ih, ih]
  | succ n ih => rw [auxY, ΦY, ih, ih, ih]


theorem aux_addL (n m : ℕ) (f₁ f₂ g : ℕ → ℕ → Bool) :
    mulTwAux n m (addH f₁ f₂) g = mulTwAux n m f₁ g + mulTwAux n m f₂ g := by
  induction n generalizing m f₁ f₂ g with
  | zero =>
    induction m generalizing f₁ f₂ g with
    | zero => rw [aux00, aux00, aux00]; show (f₁ 0 0 + f₂ 0 0) * g 0 0 = _; ring
    | succ m ih =>
      rw [auxX, auxX, auxX, show shiftX (addH f₁ f₂) = addH (shiftX f₁) (shiftX f₂) from rfl,
        ih, ih]; ring
  | succ n ih =>
    rw [auxY, auxY, auxY, show shiftX (addH f₁ f₂) = addH (shiftX f₁) (shiftX f₂) from rfl,
      show shiftY (addH f₁ f₂) = addH (shiftY f₁) (shiftY f₂) from rfl, ih, ih, ih]; ring

theorem aux_comm (n m : ℕ) (f g : ℕ → ℕ → Bool) : mulTwAux n m f g = mulTwAux n m g f := by
  induction n generalizing m f g with
  | zero =>
    induction m generalizing f g with
    | zero => rw [aux00, aux00, mul_comm]
    | succ m ih => rw [auxX, auxX, ih (shiftX f) g, ih f (shiftX g)]; ring
  | succ n ih =>
    rw [auxY, auxY, ih m (shiftY f) g, ih m f (shiftY g), ih m (shiftX f) (shiftX g)]; ring

theorem aux_addR (n m : ℕ) (f g₁ g₂ : ℕ → ℕ → Bool) :
    mulTwAux n m f (addH g₁ g₂) = mulTwAux n m f g₁ + mulTwAux n m f g₂ := by
  rw [aux_comm, aux_addL, aux_comm, aux_comm n m g₂]

theorem aux_zeroL (n m : ℕ) (g : ℕ → ℕ → Bool) : mulTwAux n m zeroH g = 0 := by
  have h : zeroH = addH zeroH zeroH := by funext a b; rfl
  have := aux_addL n m zeroH zeroH g
  rw [← h] at this
  revert this
  cases mulTwAux n m zeroH g <;> decide

theorem shiftX_unit : shiftX unitH = zeroH := by funext a b; simp [shiftX, unitH, zeroH]
theorem shiftY_unit : shiftY unitH = zeroH := by funext a b; simp [shiftY, unitH, zeroH]

theorem aux_unit (n m : ℕ) (f : ℕ → ℕ → Bool) : mulTwAux n m unitH f = f m n := by
  induction n generalizing m f with
  | zero =>
    induction m generalizing f with
    | zero => rw [aux00]; show (true && f 0 0) = f 0 0; simp
    | succ m ih => rw [auxX, ih, shiftX_unit, aux_zeroL]; simp [shiftX]
  | succ n ih => rw [auxY, ih, shiftX_unit, shiftY_unit, aux_zeroL, aux_zeroL]; simp [shiftY]

theorem sXY (f : ℕ → ℕ → Bool) : shiftX (shiftY f) = shiftY (shiftX f) := rfl

theorem mulTw_apply (f g : ℕ → ℕ → Bool) (m n : ℕ) : mulTw f g m n = mulTwAux n m f g := rfl

theorem shiftX_mul (f g : ℕ → ℕ → Bool) :
    shiftX (mulTw f g) = addH (mulTw (shiftX f) g) (mulTw f (shiftX g)) := by
  funext m n
  show mulTwAux n (m+1) f g = mulTwAux n m (shiftX f) g + mulTwAux n m f (shiftX g)
  induction n generalizing m f g with
  | zero => rw [auxX]
  | succ n ih =>
    rw [auxY, auxY, auxY, ih, ih, ih, sXY f, sXY g]
    ring

theorem shiftY_mul (f g : ℕ → ℕ → Bool) :
    shiftY (mulTw f g) = addH (addH (mulTw (shiftY f) g) (mulTw f (shiftY g)))
      (mulTw (shiftX f) (shiftX g)) := by
  funext m n
  show mulTwAux (n+1) m f g = _
  rw [auxY]; rfl

theorem aux_assoc (n m : ℕ) (f g h : ℕ → ℕ → Bool) :
    mulTwAux n m (mulTw f g) h = mulTwAux n m f (mulTw g h) := by
  induction n generalizing m f g h with
  | zero =>
    induction m generalizing f g h with
    | zero => rw [aux00, aux00, mulTw_apply, mulTw_apply, aux00, aux00, mul_assoc]
    | succ m ih =>
      simp only [auxX, shiftX_mul, aux_addL, aux_addR, ih]; ring
  | succ n ih =>
    simp only [auxY, shiftX_mul, shiftY_mul, aux_addL, aux_addR, ih]; ring

theorem mulTw_comm (f g : ℕ → ℕ → Bool) : mulTw f g = mulTw g f := by
  funext m n; exact aux_comm n m f g
theorem mulTw_assoc (f g h : ℕ → ℕ → Bool) : mulTw (mulTw f g) h = mulTw f (mulTw g h) := by
  funext m n; exact aux_assoc n m f g h
theorem mulTw_unit (f : ℕ → ℕ → Bool) : mulTw unitH f = f := by
  funext m n; exact aux_unit n m f
theorem mulTw_addL (f₁ f₂ g : ℕ → ℕ → Bool) :
    mulTw (addH f₁ f₂) g = addH (mulTw f₁ g) (mulTw f₂ g) := by
  funext m n; exact aux_addL n m f₁ f₂ g
theorem mulTw_addR (f g₁ g₂ : ℕ → ℕ → Bool) :
    mulTw f (addH g₁ g₂) = addH (mulTw f g₁) (mulTw f g₂) := by
  funext m n; exact aux_addR n m f g₁ g₂
theorem mulTw_zeroL (g : ℕ → ℕ → Bool) : mulTw zeroH g = zeroH := by
  funext m n; exact aux_zeroL n m g
theorem mulTw_zeroR (g : ℕ → ℕ → Bool) : mulTw g zeroH = zeroH := by
  rw [mulTw_comm, mulTw_zeroL]

theorem xorRange_eq (p : ℕ → Bool) (k : ℕ) : xorRange p k = ∑ i ∈ range k, p i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [xorRange, sum_range_succ, ← ih]; rfl

theorem natCast_bool (c : ℕ) : (c : Bool) = decide (c % 2 = 1) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Nat.cast_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one c with h | h
    · have : (c+1) % 2 = 1 := by omega
      simp [h, this]; rfl
    · have : (c+1) % 2 = 0 := by omega
      simp [h, this]; rfl

theorem formula_eq_Φ (f g : ℕ → ℕ → Bool) (m n : ℕ) : mulTwFormula f g m n = Φ f g m n := by
  simp only [mulTwFormula, xorRange_eq, Φ, B, mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [← sum_subset (s₁ := range (n - j + 1)) (s₂ := range (n + 1))]
  · apply sum_congr rfl
    intro x _
    by_cases hx : j + x ≤ n
    · simp only [hx, true_and]
      rw [← natCast_bool]
      push_cast
      generalize (↑(m.choose a) : Bool) = u
      generalize (↑(n.choose j) : Bool) = v
      generalize (↑((n - j).choose x) : Bool) = w
      generalize f (a + (n - j - x)) j = p
      generalize g (m - a + (n - j - x)) x = q
      revert u v w p q; decide
    · have hc : (n - j).choose x = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hx, hc]; rfl
  · intro x hx; simp only [mem_range] at hx ⊢; omega
  · intro x hx hx'
    simp only [mem_range] at hx hx'
    have hc : (n - j).choose x = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hc]; rfl


theorem bool_zero : (0 : Bool) = false := rfl
theorem bool_one : (1 : Bool) = true := rfl

@[simp] theorem bmt (x : Bool) : x * true = x := by cases x <;> rfl
@[simp] theorem btm (x : Bool) : true * x = x := by cases x <;> rfl
@[simp] theorem bmf (x : Bool) : x * false = false := by cases x <;> rfl
@[simp] theorem bfm (x : Bool) : false * x = false := by cases x <;> rfl

theorem bne0 (b : Bool) (h : ¬ b = 0) : b = true := by
  cases b
  · exact absurd rfl h
  · rfl

theorem cpq (c p q : Bool) (h : c * (p * q) ≠ 0) : p = true ∧ q = true := by
  revert c p q; decide

theorem Φ_sum (f g : ℕ → ℕ → Bool) (m n : ℕ) :
    Φ f g m n = ∑ a ∈ range (m+1), ∑ j ∈ range (n+1), ∑ j' ∈ range (n-j+1),
      ((m.choose a * n.choose j * (n-j).choose j' : ℕ) : Bool) *
        (f (a + (n-j-j')) j * g (m - a + (n-j-j')) j') := by
  simp only [Φ, B, mul_sum]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro j' _
  push_cast; ring

theorem tsum_single (m n a₀ j₀ j₁ : ℕ) (T : ℕ → ℕ → ℕ → Bool)
    (hT : ∀ a j j', a < m+1 → j < n+1 → j' < n-j+1 → T a j j' = true →
      a = a₀ ∧ j = j₀ ∧ j' = j₁) :
    (∑ a ∈ range (m+1), ∑ j ∈ range (n+1), ∑ j' ∈ range (n-j+1), T a j j') =
      if a₀ < m+1 ∧ j₀ < n+1 ∧ j₁ < n-j₀+1 then T a₀ j₀ j₁ else 0 := by
  split_ifs with h
  · obtain ⟨h1, h2, h3⟩ := h
    rw [sum_eq_single_of_mem a₀ (mem_range.2 h1)]
    · rw [sum_eq_single_of_mem j₀ (mem_range.2 h2)]
      · rw [sum_eq_single_of_mem j₁ (mem_range.2 h3)]
        intro j' hj' hne
        rw [mem_range] at hj'
        by_contra hc
        have := hT a₀ j₀ j' h1 h2 hj' (bne0 _ hc)
        exact hne this.2.2
      · intro j hj hne
        apply sum_eq_zero; intro j' hj'
        rw [mem_range] at hj hj'
        by_contra hc
        have := hT a₀ j j' h1 hj hj' (bne0 _ hc)
        exact hne this.2.1
    · intro a ha hne
      apply sum_eq_zero; intro j hj
      apply sum_eq_zero; intro j' hj'
      rw [mem_range] at ha hj hj'
      by_contra hc
      have := hT a j j' ha hj hj' (bne0 _ hc)
      exact hne this.1
  · apply sum_eq_zero; intro a ha
    apply sum_eq_zero; intro j hj
    apply sum_eq_zero; intro j' hj'
    rw [mem_range] at ha hj hj'
    by_contra hc
    have := hT a j j' ha hj hj' (bne0 _ hc)
    obtain ⟨rfl, rfl, rfl⟩ := this
    exact h ⟨ha, hj, hj'⟩

theorem mulTw_true {f g : ℕ → ℕ → Bool} {m n : ℕ} (h : mulTw f g m n = true) :
    ∃ a j j', a ≤ m ∧ j + j' ≤ n ∧ f (a + (n-j-j')) j = true ∧
      g (m - a + (n-j-j')) j' = true := by
  rw [mulTw_apply, aux_eq_Φ, Φ_sum] at h
  have h' : (∑ a ∈ range (m+1), ∑ j ∈ range (n+1), ∑ j' ∈ range (n-j+1),
      ((m.choose a * n.choose j * (n-j).choose j' : ℕ) : Bool) *
        (f (a + (n-j-j')) j * g (m - a + (n-j-j')) j')) ≠ 0 := by rw [h]; decide
  obtain ⟨a, ha, h1⟩ := exists_ne_zero_of_sum_ne_zero h'
  obtain ⟨j, hj, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
  obtain ⟨j', hj', h3⟩ := exists_ne_zero_of_sum_ne_zero h2
  rw [mem_range] at ha hj hj'
  exact ⟨a, j, j', by omega, by omega, (cpq _ _ _ h3).1, (cpq _ _ _ h3).2⟩

theorem mul_basis (i₁ j₁ i₂ j₂ m n : ℕ) :
    mulTw (basisH i₁ j₁) (basisH i₂ j₂) m n =
      if j₁ + j₂ ≤ n ∧ n - j₁ - j₂ ≤ i₁ ∧ n - j₁ - j₂ ≤ i₂ ∧ m + 2 * (n - j₁ - j₂) = i₁ + i₂ then
        ((m.choose (i₁ - (n - j₁ - j₂)) * n.choose j₁ * (n - j₁).choose j₂ : ℕ) : Bool) else 0 := by
  rw [mulTw_apply, aux_eq_Φ, Φ_sum,
    tsum_single m n (i₁ - (n - j₁ - j₂)) j₁ j₂]
  · by_cases hc : j₁ + j₂ ≤ n ∧ n - j₁ - j₂ ≤ i₁ ∧ n - j₁ - j₂ ≤ i₂ ∧ m + 2 * (n - j₁ - j₂) = i₁ + i₂
    · rw [if_pos (by omega), if_pos hc]
      have e1 : i₁ - (n - j₁ - j₂) + (n - j₁ - j₂) = i₁ := by omega
      have e2 : m - (i₁ - (n - j₁ - j₂)) + (n - j₁ - j₂) = i₂ := by omega
      simp [basisH, e1, e2]
    · rw [if_neg hc]
      split_ifs with h2
      · rcases Decidable.em (i₁ - (n - j₁ - j₂) + (n - j₁ - j₂) = i₁) with h3 | h3
        · rcases Decidable.em (m - (i₁ - (n - j₁ - j₂)) + (n - j₁ - j₂) = i₂) with h4 | h4
          · exfalso; omega
          · simp [basisH, h4]; rfl
        · simp [basisH, h3]; rfl
      · rfl
  · intro a j j' ha hj hj' hT
    simp only [basisH] at hT
    have hf := (cpq _ _ _ (by rw [hT]; decide)).1
    have hg := (cpq _ _ _ (by rw [hT]; decide)).2
    simp only [decide_eq_true_eq] at hf hg
    omega


theorem cb_even (t : ℕ) (ht : 1 ≤ t) : (((2 * t).choose t : ℕ) : Bool) = 0 := by
  have h := Nat.two_dvd_centralBinom_of_one_le (n := t) (by omega)
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  rw [natCast_bool]
  have : (2 * t).choose t % 2 = 0 := Nat.mod_eq_zero_of_dvd h
  simp [this]; rfl

theorem sq_a (N : ℕ) : mulTw (basisH N 0) (basisH N 0) = basisH 0 N := by
  funext m n
  rw [mul_basis]
  by_cases h : n ≤ N ∧ m + 2 * n = N + N
  · rw [if_pos (by omega)]
    by_cases hn : n = N
    · subst hn
      have hm : m = 0 := by omega
      subst hm
      simp [basisH]; rfl
    · have hm : m = 2 * (N - n) := by omega
      have e : N - (n - 0 - 0) = N - n := by omega
      rw [e, hm, Nat.cast_mul, Nat.cast_mul, cb_even _ (by omega)]
      simp only [basisH, zero_mul]; rw [bool_zero]; symm; simp only [decide_eq_false_iff_not]; omega
  · rw [if_neg (by omega)]
    simp only [basisH]; rw [bool_zero]; symm
    simp only [decide_eq_false_iff_not]; omega

theorem sq_b (N : ℕ) (hN : 1 ≤ N) : mulTw (basisH 0 N) (basisH 0 N) = zeroH := by
  funext m n
  rw [mul_basis]
  split_ifs with h
  · have hn : n = 2 * N := by omega
    have hm : m = 0 := by omega
    subst hn hm
    have e : 2 * N - N = N := by omega
    rw [e, Nat.cast_mul, Nat.cast_mul, cb_even _ hN]
    simp [zeroH]; rfl
  · rfl

theorem mul_ab (N : ℕ) : mulTw (basisH N 0) (basisH 0 N) = basisH N N := by
  funext m n
  rw [mul_basis]
  split_ifs with h
  · have hn : n = N := by omega
    have hm : m = N := by omega
    subst hn hm
    simp [basisH]; rfl
  · simp only [basisH]
    have : ¬ (m = N ∧ n = N) := by omega
    simp [this]; rfl

theorem powTw_succ (f : ℕ → ℕ → Bool) (k : ℕ) : powTw f (k+1) = mulTw f (powTw f k) := rfl

theorem powTw_add (f : ℕ → ℕ → Bool) (d e : ℕ) :
    powTw f (d + e) = mulTw (powTw f d) (powTw f e) := by
  induction d with
  | zero => rw [Nat.zero_add]; exact (mulTw_unit _).symm
  | succ d ih => rw [Nat.add_right_comm, powTw_succ, ih, powTw_succ, mulTw_assoc]

theorem pow1 (f : ℕ → ℕ → Bool) : powTw f 1 = f := by
  rw [powTw_succ]; show mulTw f unitH = f; rw [mulTw_comm, mulTw_unit]

theorem pow2 (N : ℕ) : powTw (basisH N 0) 2 = basisH 0 N := by
  rw [powTw_succ, pow1, sq_a]

theorem pow3 (N : ℕ) : powTw (basisH N 0) 3 = basisH N N := by
  rw [powTw_succ, pow2, mul_ab]

theorem pow4 (N : ℕ) (hN : 1 ≤ N) : powTw (basisH N 0) 4 = zeroH := by
  rw [show 4 = 2 + 2 from rfl, powTw_add, pow2, sq_b N hN]

theorem pow_ge4 (N : ℕ) (hN : 1 ≤ N) (d : ℕ) (hd : 4 ≤ d) : powTw (basisH N 0) d = zeroH := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [powTw_add, pow4 N hN, mulTw_zeroL]

theorem u00 (f g : ℕ → ℕ → Bool) : mulUntwAux 0 0 f g = f 0 0 * g 0 0 := by
  rw [mulUntwAux]; rfl
theorem uX (m : ℕ) (f g : ℕ → ℕ → Bool) :
    mulUntwAux 0 (m+1) f g = mulUntwAux 0 m (shiftX f) g + mulUntwAux 0 m f (shiftX g) := by
  rw [mulUntwAux]; rfl
theorem uY (n m : ℕ) (f g : ℕ → ℕ → Bool) :
    mulUntwAux (n+1) m f g = mulUntwAux n m (shiftY f) g + mulUntwAux n m f (shiftY g) := by
  rw [mulUntwAux]; rfl

theorem u_comm (n m : ℕ) (f g : ℕ → ℕ → Bool) : mulUntwAux n m f g = mulUntwAux n m g f := by
  induction n generalizing m f g with
  | zero =>
    induction m generalizing f g with
    | zero => rw [u00, u00, mul_comm]
    | succ m ih => rw [uX, uX, ih (shiftX f) g, ih f (shiftX g)]; ring
  | succ n ih =>
    rw [uY, uY, ih m (shiftY f) g, ih m f (shiftY g)]; ring

theorem bxx (x : Bool) : x + x = 0 := by cases x <;> rfl

theorem u_sq (u : ℕ → ℕ → Bool) (m n : ℕ) :
    mulUntw u u m n = if m = 0 ∧ n = 0 then u 0 0 else 0 := by
  show mulUntwAux n m u u = _
  cases n with
  | zero =>
    cases m with
    | zero => rw [u00]; simp; cases u 0 0 <;> rfl
    | succ m => rw [uX, u_comm 0 m u, bxx]; simp
  | succ n => rw [uY, u_comm n m u, bxx]; simp

theorem part4 : ¬ ∃ ψ : (ℕ → ℕ → Bool) → (ℕ → ℕ → Bool),
      (∀ f, IsFinSuppH f → IsFinSuppH (ψ f)) ∧
      ψ zeroH = zeroH ∧
      (∀ f g, IsFinSuppH f → IsFinSuppH g → ψ (mulTw f g) = mulUntw (ψ f) (ψ g)) ∧
      (∀ f g, IsFinSuppH f → IsFinSuppH g → ψ f = ψ g → f = g) := by
  rintro ⟨ψ, -, h0, hmul, hinj⟩
  have fe : IsFinSuppH (basisH 1 0) := ⟨2, fun i j h => by simp [basisH]; omega⟩
  have fe2 : IsFinSuppH (basisH 0 1) := ⟨3, fun i j h => by simp [basisH]; omega⟩
  have fz : IsFinSuppH zeroH := ⟨0, fun i j _ => rfl⟩
  have h1 := hmul _ _ fe fe
  rw [sq_a] at h1
  have h2 := hmul _ _ fe2 fe2
  rw [sq_b 1 le_rfl, h0, h1] at h2
  have hu : ψ (basisH 1 0) 0 0 = false := by
    have := congrFun (congrFun h2 0) 0
    rw [u_sq, if_pos ⟨rfl, rfl⟩, u_sq, if_pos ⟨rfl, rfl⟩] at this
    exact this.symm
  have h3 : ψ (basisH 0 1) = ψ zeroH := by
    rw [h1, h0]
    funext m n
    rw [u_sq]
    split_ifs
    · exact hu
    · rfl
  have := congrFun (congrFun (hinj _ _ fe2 fz h3) 0) 1
  simp [basisH, zeroH] at this


/-! ## Part 3 infrastructure -/

def Hom (f : ℕ → ℕ → Bool) (d : ℕ) : Prop := ∀ m n, f m n = true → m + 2 * n = d

def LT (f : ℕ → ℕ → Bool) (i j : ℕ) : Prop :=
  f i j = true ∧ ∀ i' j', f i' j' = true → j < j' ∨ (i' = i ∧ j' = j)

theorem hom_mul {f g : ℕ → ℕ → Bool} {d e : ℕ} (hf : Hom f d) (hg : Hom g e) :
    Hom (mulTw f g) (d + e) := by
  intro m n h
  obtain ⟨a, j, j', h1, h2, h3, h4⟩ := mulTw_true h
  have := hf _ _ h3
  have := hg _ _ h4
  omega

theorem hom_basis (i j : ℕ) : Hom (basisH i j) (i + 2 * j) := by
  intro m n h; simp [basisH] at h; omega

theorem hom_zero (d : ℕ) : Hom zeroH d := by intro m n h; simp [zeroH] at h

theorem lt_basis (i j : ℕ) : LT (basisH i j) i j := by
  refine ⟨by simp [basisH], fun i' j' h => ?_⟩
  simp [basisH] at h; right; exact h

theorem unit_eq : unitH = basisH 0 0 := rfl

theorem lt_mul {f g : ℕ → ℕ → Bool} {i₁ j₁ i₂ j₂ : ℕ} (hf : LT f i₁ j₁) (hg : LT g i₂ j₂)
    (ci : ((i₁ + i₂).choose i₁ : Bool) = 1) (cj : ((j₁ + j₂).choose j₁ : Bool) = 1) :
    LT (mulTw f g) (i₁ + i₂) (j₁ + j₂) := by
  refine ⟨?_, ?_⟩
  · rw [mulTw_apply, aux_eq_Φ, Φ_sum, tsum_single (i₁ + i₂) (j₁ + j₂) i₁ j₁ j₂]
    · rw [if_pos (by omega)]
      have e1 : j₁ + j₂ - j₁ - j₂ = 0 := by omega
      have e2 : i₁ + i₂ - i₁ = i₂ := by omega
      have e3 : j₁ + j₂ - j₁ = j₂ := by omega
      rw [e1, e2, e3, Nat.choose_self, Nat.add_zero, Nat.add_zero, hf.1, hg.1]
      push_cast
      rw [ci, cj]; rfl
    · intro a j j' ha hj hj' hT
      have hh := cpq _ _ _ (by rw [hT]; decide)
      have h1 := hf.2 _ _ hh.1
      have h2 := hg.2 _ _ hh.2
      omega
  · intro m n h
    obtain ⟨a, j, j', h1, h2, h3, h4⟩ := mulTw_true h
    have := hf.2 _ _ h3
    have := hg.2 _ _ h4
    omega

theorem lucas2 (y P : ℕ) : (2 * y).choose (2 * P) % 2 = y.choose P % 2 := by
  have := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * y) (k := 2 * P) (p := 2)
  rw [Nat.mul_mod_right, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by omega),
    Nat.mul_div_cancel_left _ (by omega), Nat.choose_self, one_mul] at this
  exact this

theorem odd2 (r x : ℕ) : (2 ^ r + 2 ^ (r+1) * x).choose (2 ^ r) % 2 = 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 ^ (r+1) + 2 ^ (r+1+1) * x = 2 * (2 ^ r + 2 ^ (r+1) * x) by ring,
      show 2 ^ (r+1) = 2 * 2 ^ r by ring, lucas2]
    rw [show 2 ^ (r+1) = 2 * 2 ^ r by ring] at ih
    exact ih

theorem odd_cast {c : ℕ} (h : c % 2 = 1) : (c : Bool) = 1 := by
  rw [natCast_bool]; simp [h]; rfl

theorem choose_lead (r c x : ℕ) (hc : c < 2) :
    ((2 ^ r * c + 2 ^ (r+1) * x).choose (2 ^ r * c) : Bool) = 1 := by
  interval_cases c
  · simp
  · rw [mul_one]; exact odd_cast (odd2 r x)

theorem pow_basis (N d : ℕ) (hd : d < 4) :
    powTw (basisH N 0) d = basisH (N * (d % 2)) (N * (d / 2)) := by
  interval_cases d
  · simp; rfl
  · simp [pow1]
  · simp [pow2]
  · simp [pow3]

theorem phiAux_succ (F r n : ℕ) : phiBasisAux (F+1) r n =
    mulTw (powTw (basisH (2 ^ r) 0) (n % 4)) (phiBasisAux F (r + 1) (n / 4)) := by
  rw [phiBasisAux]
theorem phiAux_zero (r n : ℕ) : phiBasisAux 0 r n = unitH := by rw [phiBasisAux]

def degF : ℕ → ℕ → ℕ
  | 0, _ => 0
  | F + 1, n => n % 4 + 2 * degF F (n / 4)

def IF : ℕ → ℕ → ℕ
  | 0, _ => 0
  | F + 1, n => n % 4 % 2 + 2 * IF F (n / 4)

def JF : ℕ → ℕ → ℕ
  | 0, _ => 0
  | F + 1, n => n % 4 / 2 + 2 * JF F (n / 4)

theorem hom_aux (F r n : ℕ) : Hom (phiBasisAux F r n) (2 ^ r * degF F n) := by
  induction F generalizing r n with
  | zero => rw [phiAux_zero, degF, unit_eq]; simpa using hom_basis 0 0
  | succ F ih =>
    rw [phiAux_succ, degF, pow_basis _ _ (Nat.mod_lt _ (by omega))]
    have h := hom_mul (hom_basis (2 ^ r * (n % 4 % 2)) (2 ^ r * (n % 4 / 2))) (ih (r+1) (n / 4))
    have e : 2 ^ r * (n % 4 % 2) + 2 * (2 ^ r * (n % 4 / 2)) + 2 ^ (r + 1) * degF F (n / 4)
        = 2 ^ r * (n % 4 + 2 * degF F (n / 4)) := by
      have : n % 4 = n % 4 % 2 + 2 * (n % 4 / 2) := by omega
      conv_rhs => rw [this]
      ring
    rw [e] at h; exact h

theorem lt_aux (F r n : ℕ) : LT (phiBasisAux F r n) (2 ^ r * IF F n) (2 ^ r * JF F n) := by
  induction F generalizing r n with
  | zero => rw [phiAux_zero, IF, JF, unit_eq]; simpa using lt_basis 0 0
  | succ F ih =>
    rw [phiAux_succ, IF, JF, pow_basis _ _ (Nat.mod_lt _ (by omega))]
    have h := lt_mul (lt_basis (2 ^ r * (n % 4 % 2)) (2 ^ r * (n % 4 / 2))) (ih (r+1) (n / 4))
      (choose_lead r _ _ (by omega)) (choose_lead r _ _ (by omega))
    rw [show 2 ^ r * (n % 4 % 2) + 2 ^ (r + 1) * IF F (n / 4) = 2 ^ r * (n % 4 % 2 + 2 * IF F (n / 4))
      by ring, show 2 ^ r * (n % 4 / 2) + 2 ^ (r + 1) * JF F (n / 4) =
        2 ^ r * (n % 4 / 2 + 2 * JF F (n / 4)) by ring] at h
    exact h

theorem mul4 (p q s t : ℕ → ℕ → Bool) :
    mulTw (mulTw p q) (mulTw s t) = mulTw (mulTw p s) (mulTw q t) := by
  rw [mulTw_assoc, mulTw_assoc, ← mulTw_assoc q s t, mulTw_comm q s, mulTw_assoc s q t]

theorem nc_succ (F a b : ℕ) : noBase4CarryAux (F+1) a b =
    (decide (a % 4 + b % 4 < 4) && noBase4CarryAux F (a / 4) (b / 4)) := by
  rw [noBase4CarryAux]
theorem nc_zero (a b : ℕ) : noBase4CarryAux 0 a b = true := by rw [noBase4CarryAux]

theorem mult_aux (F r a b : ℕ) : mulTw (phiBasisAux F r a) (phiBasisAux F r b) =
    if noBase4CarryAux F a b then phiBasisAux F r (a + b) else zeroH := by
  induction F generalizing r a b with
  | zero => rw [phiAux_zero, phiAux_zero, phiAux_zero, nc_zero, mulTw_unit]; rfl
  | succ F ih =>
    rw [phiAux_succ, phiAux_succ, mul4, ← powTw_add, ih, nc_succ]
    by_cases hc : a % 4 + b % 4 < 4
    · have e1 : (a + b) % 4 = a % 4 + b % 4 := by omega
      have e2 : (a + b) / 4 = a / 4 + b / 4 := by omega
      simp only [hc, decide_true, Bool.true_and]
      split_ifs
      · rw [phiAux_succ, e1, e2]
      · rw [mulTw_zeroR]
    · rw [pow_ge4 _ (Nat.one_le_two_pow) _ (by omega), mulTw_zeroL]
      simp [hc]


theorem aux_at_zero (G r : ℕ) : phiBasisAux G r 0 = unitH := by
  induction G generalizing r with
  | zero => rw [phiAux_zero]
  | succ G ih => rw [phiAux_succ, ih]; simp only [Nat.zero_mod]; exact mulTw_unit _

theorem aux_fuel (F : ℕ) : ∀ r n, n < 4 ^ F → ∀ G, F ≤ G → phiBasisAux G r n = phiBasisAux F r n := by
  induction F with
  | zero => intro r n hn G _; simp at hn; subst hn; rw [aux_at_zero, aux_at_zero]
  | succ F ih =>
    intro r n hn G hG
    obtain ⟨G, rfl⟩ : ∃ G', G = G' + 1 := ⟨G - 1, by omega⟩
    rw [phiAux_succ, phiAux_succ, ih (r+1) (n/4) (by rw [pow_succ] at hn; omega) G (by omega)]

theorem degF_zero (G : ℕ) : degF G 0 = 0 := by
  induction G with
  | zero => rfl
  | succ G ih => simp [degF, ih]
theorem IF_zero (G : ℕ) : IF G 0 = 0 := by
  induction G with
  | zero => rfl
  | succ G ih => simp [IF, ih]
theorem JF_zero (G : ℕ) : JF G 0 = 0 := by
  induction G with
  | zero => rfl
  | succ G ih => simp [JF, ih]
theorem nc_at_zero (G : ℕ) : noBase4CarryAux G 0 0 = true := by
  induction G with
  | zero => rw [nc_zero]
  | succ G ih => rw [nc_succ]; simp [ih]

theorem degF_fuel (F : ℕ) : ∀ n, n < 4 ^ F → ∀ G, F ≤ G → degF G n = degF F n := by
  induction F with
  | zero => intro n hn G _; simp at hn; subst hn; rw [degF_zero, degF_zero]
  | succ F ih =>
    intro n hn G hG
    obtain ⟨G, rfl⟩ : ∃ G', G = G' + 1 := ⟨G - 1, by omega⟩
    simp only [degF]; rw [ih (n/4) (by rw [pow_succ] at hn; omega) G (by omega)]

theorem IF_fuel (F : ℕ) : ∀ n, n < 4 ^ F → ∀ G, F ≤ G → IF G n = IF F n := by
  induction F with
  | zero => intro n hn G _; simp at hn; subst hn; rw [IF_zero, IF_zero]
  | succ F ih =>
    intro n hn G hG
    obtain ⟨G, rfl⟩ : ∃ G', G = G' + 1 := ⟨G - 1, by omega⟩
    simp only [IF]; rw [ih (n/4) (by rw [pow_succ] at hn; omega) G (by omega)]

theorem JF_fuel (F : ℕ) : ∀ n, n < 4 ^ F → ∀ G, F ≤ G → JF G n = JF F n := by
  induction F with
  | zero => intro n hn G _; simp at hn; subst hn; rw [JF_zero, JF_zero]
  | succ F ih =>
    intro n hn G hG
    obtain ⟨G, rfl⟩ : ∃ G', G = G' + 1 := ⟨G - 1, by omega⟩
    simp only [JF]; rw [ih (n/4) (by rw [pow_succ] at hn; omega) G (by omega)]

theorem nc_fuel (F : ℕ) : ∀ a b, a < 4 ^ F → b < 4 ^ F → ∀ G, F ≤ G →
    noBase4CarryAux G a b = noBase4CarryAux F a b := by
  induction F with
  | zero =>
    intro a b ha hb G _; simp at ha hb; subst ha hb; rw [nc_at_zero, nc_at_zero]
  | succ F ih =>
    intro a b ha hb G hG
    obtain ⟨G, rfl⟩ : ∃ G', G = G' + 1 := ⟨G - 1, by omega⟩
    rw [nc_succ, nc_succ, ih (a/4) (b/4) (by rw [pow_succ] at ha; omega)
      (by rw [pow_succ] at hb; omega) G (by omega)]

theorem le_degsq (F : ℕ) : ∀ n, n < 4 ^ F → n ≤ degF F n ^ 2 := by
  induction F with
  | zero => intro n hn; simp at hn; subst hn; simp
  | succ F ih =>
    intro n hn
    have h := ih (n/4) (by rw [pow_succ] at hn; omega)
    simp only [degF]
    have h2 := Nat.le_mul_self (n % 4)
    have h3 : n = n % 4 + 4 * (n / 4) := by omega
    conv_lhs => rw [h3]
    clear h3 hn
    generalize n % 4 = d at *
    generalize n / 4 = q at *
    generalize degF F q = D at *
    have : 0 ≤ d * D := Nat.zero_le _
    nlinarith

theorem degF_le (F : ℕ) : ∀ n, degF F n ≤ n := by
  induction F with
  | zero => intro n; simp [degF]
  | succ F ih => intro n; have := ih (n/4); simp only [degF]; omega

theorem lead_inj (G : ℕ) : ∀ n n', n < 4 ^ G → n' < 4 ^ G → IF G n = IF G n' → JF G n = JF G n' →
    n = n' := by
  induction G with
  | zero => intro n n' hn hn' _ _; simp at hn hn'; omega
  | succ G ih =>
    intro n n' hn hn' hI hJ
    simp only [IF, JF] at hI hJ
    have h1 : n % 4 = n' % 4 := by omega
    have h2 : n / 4 = n' / 4 := ih _ _ (by rw [pow_succ] at hn; omega)
      (by rw [pow_succ] at hn'; omega) (by omega) (by omega)
    omega

theorem lead_surj (G : ℕ) : ∀ i j, i < 2 ^ G → j < 2 ^ G → ∃ n, n < 4 ^ G ∧ IF G n = i ∧ JF G n = j := by
  induction G with
  | zero => intro i j hi hj; simp at hi hj; subst hi hj; exact ⟨0, by simp, rfl, rfl⟩
  | succ G ih =>
    intro i j hi hj
    obtain ⟨n, hn, h1, h2⟩ := ih (i/2) (j/2) (by rw [pow_succ] at hi; omega)
      (by rw [pow_succ] at hj; omega)
    refine ⟨i % 2 + 2 * (j % 2) + 4 * n, by rw [pow_succ]; omega, ?_, ?_⟩
    · simp only [IF]
      rw [show (i % 2 + 2 * (j % 2) + 4 * n) / 4 = n by omega, h1]; omega
    · simp only [JF]
      rw [show (i % 2 + 2 * (j % 2) + 4 * n) / 4 = n by omega, h2]; omega


theorem lt4 (n : ℕ) : n < 4 ^ n := Nat.lt_pow_self (by norm_num)

theorem pb_def (n : ℕ) : phiBasis n = phiBasisAux n 0 n := rfl

theorem pb_hom (n : ℕ) : Hom (phiBasis n) (degF n n) := by
  rw [pb_def]; have := hom_aux n 0 n; simpa using this

theorem pb_lt (n : ℕ) : LT (phiBasis n) (IF n n) (JF n n) := by
  rw [pb_def]; have := lt_aux n 0 n; simpa using this

theorem pb_fuel (n G : ℕ) (h : n ≤ G) : phiBasis n = phiBasisAux G 0 n :=
  (aux_fuel n 0 n (lt4 n) G h).symm

theorem pb_supp {n m k : ℕ} (h : phiBasis n m k = true) : n ≤ (m + 2 * k) ^ 2 ∧ m + 2 * k ≤ n := by
  have e := pb_hom n m k h
  rw [e]
  exact ⟨le_degsq n n (lt4 n), degF_le n n⟩

theorem pb_mul (a b : ℕ) : mulTw (phiBasis a) (phiBasis b) =
    (noBase4Carry a b : Bool) • phiBasis (a + b) := by
  rw [pb_fuel a (a+b) (by omega), pb_fuel b (a+b) (by omega), mult_aux, noBase4Carry, pb_def (a+b)]
  split_ifs with h
  · rw [h]; funext m k; exact (btm _).symm
  · rw [Bool.not_eq_true] at h; rw [h]; funext m k; rfl

theorem sum_ext_range (p : ℕ → Bool) (A C : ℕ) (hA : ∀ n, A ≤ n → p n = 0)
    (hC : ∀ n, C ≤ n → p n = 0) : ∑ n ∈ range A, p n = ∑ n ∈ range C, p n := by
  rw [sum_subset (s₁ := range A) (s₂ := range (A + C)) (fun x hx => by simp at hx ⊢; omega)
      (fun x _ hx' => hA x (by simp at hx'; omega)),
    sum_subset (s₁ := range C) (s₂ := range (A + C)) (fun x hx => by simp at hx ⊢; omega)
      (fun x _ hx' => hC x (by simp at hx'; omega))]

def phiS (f : ℕ → Bool) (B : ℕ) : ℕ → ℕ → Bool := ∑ n ∈ range B, f n • phiBasis n

theorem rep (f : ℕ → Bool) (B : ℕ) (hf : ∀ n, B ≤ n → f n = false) : phi f = phiS f B := by
  funext m k
  rw [phi, xorRange_eq, phiS, Finset.sum_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  refine sum_ext_range (fun n => f n * phiBasis n m k) _ _ ?_ ?_
  · intro n hn
    show f n * phiBasis n m k = 0
    have : phiBasis n m k = false := by
      by_contra hc
      have := (pb_supp (Bool.not_eq_false _ ▸ hc)).1
      omega
    rw [this]; simp; rfl
  · intro n hn
    show f n * phiBasis n m k = 0
    rw [hf n hn]; simp; rfl

theorem mulTw_sumL {ι : Type} (s : Finset ι) (F : ι → ℕ → ℕ → Bool) (G : ℕ → ℕ → Bool) :
    mulTw (∑ i ∈ s, F i) G = ∑ i ∈ s, mulTw (F i) G := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact mulTw_zeroL G
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, ← ih]
    exact mulTw_addL _ _ _

theorem mulTw_sumR {ι : Type} (s : Finset ι) (F : ι → ℕ → ℕ → Bool) (G : ℕ → ℕ → Bool) :
    mulTw G (∑ i ∈ s, F i) = ∑ i ∈ s, mulTw G (F i) := by
  rw [mulTw_comm, mulTw_sumL]; simp only [mulTw_comm G]

theorem mulTw_smulL (c : Bool) (X G : ℕ → ℕ → Bool) : mulTw (c • X) G = c • mulTw X G := by
  cases c
  · have : (false • X) = zeroH := by funext m k; rfl
    rw [this, mulTw_zeroL]; funext m k; rfl
  · have : (true • X) = X := by funext m k; exact btm _
    rw [this]; funext m k; exact (btm _).symm

theorem mulTw_smulR (c : Bool) (X G : ℕ → ℕ → Bool) : mulTw G (c • X) = c • mulTw G X := by
  rw [mulTw_comm, mulTw_smulL, mulTw_comm]

theorem mulTP_supp (f g : ℕ → Bool) (Bf Bg : ℕ) (hf : ∀ n, Bf ≤ n → f n = false)
    (hg : ∀ n, Bg ≤ n → g n = false) : ∀ n, Bf + Bg ≤ n → mulTP f g n = false := by
  intro n hn
  rw [mulTP, xorRange_eq]
  apply sum_eq_zero
  intro a ha
  rw [mem_range] at ha
  by_cases h : Bf ≤ a
  · rw [hf a h]; simp; rfl
  · rw [hg (n - a) (by omega)]; simp; rfl

theorem phi_mul (f g : ℕ → Bool) (Bf Bg : ℕ) (hf : ∀ n, Bf ≤ n → f n = false)
    (hg : ∀ n, Bg ≤ n → g n = false) : phi (mulTP f g) = mulTw (phi f) (phi g) := by
  rw [rep f Bf hf, rep g Bg hg, rep _ (Bf + Bg) (mulTP_supp f g Bf Bg hf hg), phiS, phiS, phiS]
  rw [mulTw_sumL]
  simp only [mulTw_sumR, mulTw_smulL, mulTw_smulR, pb_mul, smul_smul]
  simp only [mulTP, xorRange_eq, sum_smul]
  have e : ∀ n ∈ range (Bf + Bg), ∑ i ∈ range (n + 1),
      (noBase4Carry i (n - i) && f i && g (n - i)) • phiBasis n =
      ∑ i ∈ range (n + 1), (fun a b => (noBase4Carry a b * f a * g b) • phiBasis (a + b)) i (n - i) := by
    intro n _
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    simp only
    rw [show i + (n - i) = n by omega]; rfl
  rw [sum_congr rfl e,
    Finset.sum_range_diag_flip (Bf + Bg) (fun a b => (noBase4Carry a b * f a * g b) • phiBasis (a + b))]
  symm
  rw [sum_subset (s₁ := range Bf) (s₂ := range (Bf + Bg)) (fun x hx => by simp at hx ⊢; omega)]
  · apply sum_congr rfl
    intro a ha
    rw [mem_range] at ha
    by_cases haf : Bf ≤ a
    · rw [sum_eq_zero, sum_eq_zero]
      · intro b _; rw [hf a haf]; simp; funext m k; rfl
      · intro b _; rw [hf a haf]; simp; funext m k; rfl
    rw [sum_subset (s₁ := range Bg) (s₂ := range (Bf + Bg - a)) (fun x hx => by simp at hx ⊢; omega)]
    · apply sum_congr rfl
      intro b _
      congr 1
      generalize (noBase4Carry a b : Bool) = c
      generalize f a = p
      generalize g b = q
      revert c p q; decide
    · intro b _ hb
      simp at hb
      rw [hg b hb]; simp; funext m k; rfl
  · intro a _ ha
    simp at ha
    apply sum_eq_zero
    intro b _
    rw [hf a ha]; simp; funext m k; rfl


theorem phi_add (f g : ℕ → Bool) : phi (addTP f g) = addH (phi f) (phi g) := by
  funext m k
  simp only [phi, addH, addTP, xorRange_eq]
  change ∑ n ∈ _, (f n + g n) * phiBasis n m k =
    ∑ n ∈ _, f n * phiBasis n m k + ∑ n ∈ _, g n * phiBasis n m k
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro n _; ring

theorem phi_zero : phi zeroTP = zeroH := by
  funext m k
  rw [phi, xorRange_eq]
  apply sum_eq_zero; intro n _; rfl

theorem phi_unit : phi unitTP = unitH := by
  rw [rep unitTP 1 (fun n hn => by simp [unitTP]; omega), phiS]
  simp [unitTP, pb_def, phiAux_zero]
  funext m k; exact btm _

theorem phi_basis (k : ℕ) : phi (basisTP k) = phiBasis k := by
  rw [rep (basisTP k) (k+1) (fun n hn => by simp [basisTP]; omega), phiS,
    sum_eq_single_of_mem k (by simp)]
  · simp [basisTP]; funext m k; exact btm _
  · intro b _ hb; simp [basisTP, hb]; funext m k; rfl

theorem phi_fs (f : ℕ → Bool) (hf : IsFinSuppTP f) : IsFinSuppH (phi f) := by
  obtain ⟨B, hB⟩ := hf
  refine ⟨B, fun i j hij => ?_⟩
  rw [rep f B hB, phiS, Finset.sum_apply, Finset.sum_apply]
  apply sum_eq_zero
  intro n hn
  rw [mem_range] at hn
  show f n * phiBasis n i j = 0
  have : phiBasis n i j = false := by
    by_contra hc
    have := (pb_supp (Bool.not_eq_false _ ▸ hc)).2
    omega
  rw [this]; simp; rfl

theorem phi_ker (h : ℕ → Bool) (B : ℕ) (hB : ∀ n, B ≤ n → h n = false) (h0 : phi h = zeroH) :
    ∀ n, h n = false := by
  by_contra hc
  push Not at hc
  obtain ⟨n1, hn1⟩ := hc
  have hn1B : n1 < B := by
    by_contra hh; exact hn1 (hB n1 (by omega))
  set S := (range B).filter (fun n => h n = true) with hSdef
  have hS : S.Nonempty := ⟨n1, by simp [S, hn1B]; simpa using hn1⟩
  obtain ⟨n₀, hn₀S, hmin⟩ := S.exists_min_image (fun n => JF B n) hS
  simp only [S, mem_filter, mem_range] at hn₀S
  have hI : ∀ n, n ≤ B → IF B n = IF n n := fun n hn => IF_fuel n n (lt4 n) B hn
  have hJ : ∀ n, n ≤ B → JF B n = JF n n := fun n hn => JF_fuel n n (lt4 n) B hn
  have key := congrFun (congrFun h0 (IF n₀ n₀)) (JF n₀ n₀)
  rw [rep h B hB, phiS, Finset.sum_apply, Finset.sum_apply,
    sum_eq_single_of_mem n₀ (mem_range.2 hn₀S.1)] at key
  · have e : h n₀ * phiBasis n₀ (IF n₀ n₀) (JF n₀ n₀) = false := key
    rw [hn₀S.2, (pb_lt n₀).1] at e
    exact absurd e (by decide)
  · intro n hn hne
    rw [mem_range] at hn
    show h n * phiBasis n (IF n₀ n₀) (JF n₀ n₀) = 0
    cases hhn : h n
    · simp; rfl
    · have : phiBasis n (IF n₀ n₀) (JF n₀ n₀) = false := by
        by_contra hc
        have hl := (pb_lt n).2 _ _ (Bool.not_eq_false _ ▸ hc)
        have hm := hmin n (by simp [S, hn, hhn])
        rw [hJ n (by omega), hJ n₀ (by omega)] at hm
        rcases hl with hl | ⟨hl1, hl2⟩
        · omega
        · apply hne
          apply lead_inj B n n₀ (by have := lt4 B; omega) (by have := lt4 B; omega)
          · rw [hI n (by omega), hI n₀ (by omega)]; exact hl1.symm
          · rw [hJ n (by omega), hJ n₀ (by omega)]; exact hl2.symm
      rw [this]; simp; rfl

theorem phi_inj (f g : ℕ → Bool) (hf : IsFinSuppTP f) (hg : IsFinSuppTP g) (h : phi f = phi g) :
    f = g := by
  obtain ⟨Bf, hBf⟩ := hf
  obtain ⟨Bg, hBg⟩ := hg
  have h0 : phi (addTP f g) = zeroH := by
    rw [phi_add, h]; funext m k; simp [addH, zeroH]
  have := phi_ker (addTP f g) (Bf + Bg) (fun n hn => by
    simp [addTP, hBf n (by omega), hBg n (by omega)]) h0
  funext n
  have := this n
  simp [addTP] at this
  exact this

def InS (h : ℕ → ℕ → Bool) : Prop := ∃ f, IsFinSuppTP f ∧ phi f = h

theorem inS_add {h₁ h₂ : ℕ → ℕ → Bool} (a : InS h₁) (b : InS h₂) : InS (addH h₁ h₂) := by
  obtain ⟨f₁, ⟨B₁, hB₁⟩, rfl⟩ := a
  obtain ⟨f₂, ⟨B₂, hB₂⟩, rfl⟩ := b
  exact ⟨addTP f₁ f₂, ⟨B₁ + B₂, fun n hn => by
    simp [addTP, hB₁ n (by omega), hB₂ n (by omega)]⟩, phi_add _ _⟩

theorem inS_zero : InS zeroH := ⟨zeroTP, ⟨0, fun _ _ => rfl⟩, phi_zero⟩

theorem inS_pb (n : ℕ) : InS (phiBasis n) :=
  ⟨basisTP n, ⟨n+1, fun k hk => by simp [basisTP]; omega⟩, phi_basis n⟩

theorem lead_exists (i j : ℕ) : ∃ n, IF n n = i ∧ JF n n = j := by
  obtain ⟨n, hn, h1, h2⟩ := lead_surj (i + j) i j
    (by have := Nat.lt_two_pow_self (n := i); have := Nat.pow_le_pow_right (n := 2) (by omega)
          (show i ≤ i + j by omega); omega)
    (by have := Nat.lt_two_pow_self (n := j); have := Nat.pow_le_pow_right (n := 2) (by omega)
          (show j ≤ i + j by omega); omega)
  refine ⟨n, ?_, ?_⟩
  · rw [← IF_fuel n n (lt4 n) (max n (i+j)) (le_max_left _ _),
      IF_fuel (i+j) n hn (max n (i+j)) (le_max_right _ _), h1]
  · rw [← JF_fuel n n (lt4 n) (max n (i+j)) (le_max_left _ _),
      JF_fuel (i+j) n hn (max n (i+j)) (le_max_right _ _), h2]

theorem Qind (i : ℕ) : ∀ D (g : ℕ → ℕ → Bool),
    (∀ i' j', g i' j' = true → i' + 2 * j' = D ∧ i' < i) → InS g := by
  induction i with
  | zero =>
    intro D g hg
    have : g = zeroH := by
      funext a b
      by_contra hc
      have := hg a b (Bool.not_eq_false _ ▸ hc)
      omega
    rw [this]; exact inS_zero
  | succ i ih =>
    intro D g hg
    by_cases hc : i + 2 * ((D - i) / 2) = D ∧ g i ((D - i) / 2) = true
    · set j := (D - i) / 2 with hj
      obtain ⟨n, hn1, hn2⟩ := lead_exists i j
      have hl := pb_lt n
      rw [hn1, hn2] at hl
      have hdeg := pb_hom n _ _ hl.1
      have h' : InS (addH g (phiBasis n)) := by
        apply ih D
        intro i' j' hij
        simp only [addH] at hij
        by_cases hp : i' = i ∧ j' = j
        · obtain ⟨rfl, rfl⟩ := hp
          rw [hc.2, hl.1] at hij; exact absurd hij (by decide)
        · cases hgv : g i' j'
          · rw [hgv] at hij
            simp at hij
            have h1 := pb_hom n _ _ hij
            have h2 := hl.2 _ _ hij
            omega
          · have := hg i' j' hgv
            omega
      have e : g = addH (addH g (phiBasis n)) (phiBasis n) := by
        funext a b; simp only [addH]; cases g a b <;> cases phiBasis n a b <;> rfl
      rw [e]; exact inS_add h' (inS_pb n)
    · apply ih D
      intro i' j' hij
      have := hg i' j' hij
      refine ⟨this.1, ?_⟩
      by_contra hne
      have hi : i' = i := by omega
      subst hi
      have : j' = (D - i') / 2 := by omega
      subst this
      exact hc ⟨by omega, hij⟩

theorem phi_surj (h : ℕ → ℕ → Bool) (hh : IsFinSuppH h) : InS h := by
  obtain ⟨B, hB⟩ := hh
  have key : ∀ b, InS (fun m k => h m k && decide (m + 2 * k < b)) := by
    intro b
    induction b with
    | zero =>
      have : (fun m k => h m k && decide (m + 2 * k < 0)) = zeroH := by
        funext m k; simp [zeroH]
      rw [this]; exact inS_zero
    | succ b ih =>
      have e : (fun m k => h m k && decide (m + 2 * k < b + 1)) =
          addH (fun m k => h m k && decide (m + 2 * k < b))
            (fun m k => h m k && decide (m + 2 * k = b)) := by
        funext m k
        simp only [addH]
        by_cases h1 : m + 2 * k < b
        · simp [h1, show m + 2 * k < b + 1 by omega, show m + 2 * k ≠ b by omega]
        · by_cases h2 : m + 2 * k = b
          · simp [h2]
          · simp [h1, h2, show ¬ (m + 2 * k < b + 1) by omega]
      rw [e]
      apply inS_add ih
      apply Qind (b + 1) b
      intro i' j' hij
      simp at hij
      omega
  have e : h = (fun m k => h m k && decide (m + 2 * k < B)) := by
    funext m k
    by_cases h1 : m + 2 * k < B
    · simp [h1]
    · simp [h1, hB m k (by omega)]
  rw [e]; exact key B

end X148A

open X148A in
theorem OMA.solution : type_of% @OMA.S_mo_137144.main := by
  refine ⟨mulTw_comm, mulTw_assoc, mulTw_unit, mulTw_addL, ?_, ?_, ?_, part4⟩
  · intro f g; funext m n; rw [mulTw_apply, aux_eq_Φ, formula_eq_Φ]
  · intro r
    refine ⟨sq_a _, sq_b _ Nat.one_le_two_pow, pow4 _ Nat.one_le_two_pow, ?_⟩
    funext m n
    rw [u_sq]
    split_ifs with h
    · simp only [basisH, zeroH]
      have : (2 : ℕ) ^ r ≠ 0 := by positivity
      simp [Ne.symm this]
    · rfl
  · refine ⟨phi_zero, phi_unit, phi_basis, phi_add, ?_, phi_fs, phi_inj, ?_⟩
    · rintro f g ⟨Bf, hf⟩ ⟨Bg, hg⟩
      exact phi_mul f g Bf Bg hf hg
    · intro h hh
      exact phi_surj h hh
